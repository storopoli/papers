// Enumeration behind the "routes that failed" part of notes/level-inequality-routes.tex.
// For every +-1 walk of length n <= 18 split the times at the first maximum T, and record
//   game A (Alice, Bob):  common = positive times up to T,  V = non-positive times up to T,
//                         U = positive times after T,       N = non-positive times after T;
//   game B (Bob, Carol):  common = negative times up to T,  U = non-negative times up to T,
//                         V = negative times after T,       N = non-negative times after T.
// The first-named player wins exactly when U > V. We print the smallest n at which her net
// count is negative on some class of walks with the listed quantities fixed.
// For n <= 24 we also test whether the net count, as a function of the maximum, changes sign once.
//
//   g++ -O2 -std=c++17 -o /tmp/peak_split_check peak_split_check.cpp && /tmp/peak_split_check
#include <algorithm>
#include <cstdio>
#include <functional>
#include <map>
#include <string>
#include <utility>
#include <vector>
using Key = std::vector<int>;
struct Class { std::string name; std::function<Key(int, int, int, int)> key; };

int main() {
  const std::vector<Class> classes = {
      {"common, min(U,V), max(U,V), N", [](int c, int l, int h, int N) { return Key{c, l, h, N}; }},
      {"common, min(U,V)", [](int c, int l, int, int) { return Key{c, l}; }},
      {"common, max(U,V)", [](int c, int, int h, int) { return Key{c, h}; }},
      {"common, N", [](int c, int, int, int N) { return Key{c, N}; }},
      {"min(U,V), max(U,V)", [](int, int l, int h, int) { return Key{l, h}; }},
      {"min(U,V), N", [](int, int l, int, int N) { return Key{l, N}; }},
      {"max(U,V), N", [](int, int, int h, int N) { return Key{h, N}; }},
      {"common", [](int c, int, int, int) { return Key{c}; }},
      {"min(U,V)", [](int, int l, int, int) { return Key{l}; }},
      {"max(U,V)", [](int, int, int h, int) { return Key{h}; }},
      {"N", [](int, int, int, int N) { return Key{N}; }},
      {"smaller score, |U-V|", [](int c, int l, int h, int) { return Key{c + l, h - l}; }},
      {"smaller score, common", [](int c, int l, int, int) { return Key{c + l, c}; }},
      {"smaller score", [](int c, int l, int, int) { return Key{c + l}; }},
      {"larger score", [](int c, int, int h, int) { return Key{c + h}; }},
  };
  std::vector<std::vector<int>> first(2, std::vector<int>(classes.size(), 0));
  bool single[2] = {true, true};
  for (int n = 3; n <= 24; n++) {
    std::map<Key, long> joint[2];
    std::vector<long> byMax[2] = {std::vector<long>(n + 1), std::vector<long>(n + 1)};
    for (long w = 0; w < (1L << n); w++) {
      int s = 0, m = 0, pos = 0, neg = 0, t = 0, posT = 0, negT = 0;
      for (int k = 1; k <= n; k++) {
        s += (w >> (k - 1) & 1) ? 1 : -1;
        pos += s > 0; neg += s < 0;
        if (s > m) { m = s; t = k; posT = pos; negT = neg; }
      }
      byMax[0][m] += (pos > t) - (pos < t);
      byMax[1][m] += (t > neg) - (t < neg);
      if (n > 18) continue;
      joint[0][{posT, pos - posT, t - posT, (n - t) - (pos - posT)}]++;
      joint[1][{negT, t - negT, neg - negT, (n - t) - (neg - negT)}]++;
    }
    for (int g = 0; g < 2; g++) {
      bool positive = false;
      for (long x : byMax[g]) { if (x > 0) positive = true; if (x < 0 && positive) single[g] = false; }
      for (size_t i = 0; i < classes.size(); i++) {
        std::map<Key, long> net;
        for (auto& [k, count] : joint[g])
          net[classes[i].key(k[0], std::min(k[1], k[2]), std::max(k[1], k[2]), k[3])] +=
              ((k[1] > k[2]) - (k[1] < k[2])) * count;
        for (auto& [k, x] : net) if (x < 0 && !first[g][i]) first[g][i] = n;
      }
    }
  }
  printf("%-32s %8s %8s   (smallest n <= 18 with a negative class, - if none)\n", "fixed", "game A", "game B");
  for (size_t i = 0; i < classes.size(); i++) {
    auto show = [&](int g) { return first[g][i] ? std::to_string(first[g][i]) : std::string("-"); };
    printf("%-32s %8s %8s\n", classes[i].name.c_str(), show(0).c_str(), show(1).c_str());
  }
  printf("net count by height of the maximum changes sign at most once, 3 <= n <= 24: A %s, B %s\n",
         single[0] ? "yes" : "no", single[1] ? "yes" : "no");
}
