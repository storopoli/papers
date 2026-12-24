// Supplement to "Selection explains no more than it rejects": the Lean program
// Compile with:  typst compile supplement.typ
#let title = [The Lean program]
#set document(title: [Supplement: the Lean program], author: "Jose Storopoli")
#set page(paper: "us-letter", margin: (x: 1.3in, y: 1in), numbering: "1")
#set text(font: "New Computer Modern", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.62em, spacing: 0.9em)
#show raw.where(block: true): set text(size: 6.5pt)

// The listing is read from the Lean project, so what is printed here is what Lean checks.
// It is split at the "/-! ### ... -/" headings of the Lean file.
#let parts = read("SelectionBias/SelectionBias.lean").split(regex("/-! ### [^\n]* -/\n"))
#let listing(k) = block(above: 0.8em, below: 1.1em, {
  set par(leading: 0.42em, justify: false)
  raw(parts.at(k).trim(), lang: "lean", block: true)
})
#assert(parts.len() == 8)

#align(center)[
  #text(size: 17pt, weight: "bold")[#title]
  #v(0.5em)
  Supplement to "Selection explains no more than it rejects"
  #v(0.5em)
  #text(size: 12pt)[Jose Storopoli]\
  #link("mailto:jose@storopoli.com")[`jose@storopoli.com`]
  #v(0.3em)
  January 2027
]
#v(1em)

This is the whole program behind the paper, for Lean 4.37.1 and Mathlib v4.37.1. It is the file
`SelectionBias.lean` of the project at
#link("https://github.com/storopoli/papers/tree/main/2026-12-22-selection-bias-rejection-rate-a74241c9/SelectionBias")[`github.com/storopoli/papers`]. Theorems, lemmas and formulas are
numbered as in the paper. The README of the project says how the Lean statements differ from the ones in the
paper and what is not formalized.

First come the setting and the notation: `row` is $a(x)$, `col` is $b(y)$, and `P` is the
law of the admitted. `f₁` and `g₂` stand for $f(X)$ and $g(Y)$.
#listing(0)
#listing(1)
The next part collects small facts about integrals, variances and admission rates, and `unif`, the
uniform distribution on $(0, 1)$.
#listing(2)
For Theorem 1, the lemma `pair` is the computation with two independent copies, `R` is what is lost in
(2) and in the Cauchy--Schwarz step (4), `Q` is what is lost in (3), and `slack` adds up the losses exactly. `Rule.assoc` is
Chebyshev's inequality.
#listing(3)
For Theorem 2, a squared correlation of $1 - alpha$ means that nothing is lost, so `R` and `Q`
vanish. The rest follows the proof in the text.
#listing(4)
For Theorem 3, `cube` is Lemma 4, and `poly` is the inequality for three numbers at the end
of its proof. `W` is $W(f, g)$, and `pq_bound` is the theorem in terms of $p$ and $q$, which `formula6`
translates. `theorem3_attained` says that the bound is attained for every share $alpha$.
#listing(5)
Lemma 6 is `cov_ge`. It needs Hoeffding's formula (`hoeffding`), a nonincreasing function on $(0, 1)$ with
a given law (`quantile`), and the worst pair. The function `V` computes $V$ from $u$ and from a number
in $(0, 1)$ that plays the role of $c W$. The lemmas `worst` and `draws` are (8) and (9), and `model` puts the
worst pair together.
#listing(6)
For Theorem 5, `Assoc` is the definition of associated traits, `Assoc.one` and `Assoc.prod` say that
independent traits are associated, and `theorem5` checks the hypothesis of Lemma 6.
#listing(7)
