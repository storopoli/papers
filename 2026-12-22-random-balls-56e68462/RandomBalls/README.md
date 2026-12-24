# RandomBalls

Lean 4 / Mathlib proofs for the paper "Two random balls meet at least two thirds of the time".

The appendix of the paper prints the five files in `RandomBalls/`. `paper.typ` reads them from
here, so recompile the paper after changing them.

Build with `lake exe cache get && lake build` (about two minutes once the Mathlib cache is
there). `lake env lean Axioms.lean` prints the axioms behind the main statements. They are
`propext`, `Classical.choice` and `Quot.sound` for all of them. There is no `sorry` and no
`native_decide`.

## What is proved

`Geometry.lean`, in any real normed space (`E ≠ 0` where nesting is involved):

- Lemma 2: when two balls given by their diameters are disjoint, nested or crossing
  (`apart_iff`, `nested_iff`, `crossing_iff`), and in dimension at least two, that they cross
  exactly when their spheres meet (`crossing_iff_spheres`);
- Lemma 3, the four-point lemma (`gap_lt_of_apart`, `lt_gap_of_nested`, `at_most_one_apart`,
  `at_most_one_nested`, `exists_crossing`);
- that the open ball and the sphere used in the definitions are the interior and the boundary of
  the closed ball if `E ≠ 0` (`interior_dball`, `frontier_dball`);
- the remark that a disjoint pairing is strictly shorter than the two others
  (`length_lt_of_apart`), which is the argument of Bereg et al.;
- on the line, four distinct points have a disjoint pairing and a nested one (`line_pairings`).

The three pairings are given by permutations of `Fin 4` (`pairing`).

`Probability.lean`, for a separable real normed space with its Borel sets. The results about nested
and crossing balls also need `E ≠ 0`, and the one about spheres needs dimension at least two:

- Theorem 1 for exchangeable points (`prob_apart_le`, `prob_nested_le`, `prob_crossing_ge`,
  `prob_spheres_ge`, `prob_line`);
- Theorem 1 for independent points with a common law (`iid_le`, `iid_line`). On the
  line the hypothesis is that single points have probability zero (`NullSingletonClass`);
- when the bounds are attained: `1/3` for disjoint balls holds exactly when almost surely one of
  the three pairings is disjoint, and the same for nested balls (`prob_apart_eq_iff`,
  `prob_nested_eq_iff`);
- Corollary 7, the expected number of disjoint pairs among `n` balls (`expected_numApart_le`,
  `expected_numApart_line`).

`Equality.lean`: Theorem 4. For independent points with a common law in a finite-dimensional
Euclidean space, the balls are disjoint with probability exactly `1/3` if and only if the law has no
atoms and its support lies on a line (`prob_apart_eq_iff_line`). The same holds for nested balls
(`prob_nested_eq_iff_line`).

`Boxes.lean`: Proposition 5 (a), the probability `(2/3)^d` for boxes (`prob_boxes_meet`). The four
points need a common law with independent coordinates. The coordinates may have different laws.

`SixPoints.lean`: Proposition 8 (a). In a uniformly random order the six points are exchangeable
(`six_points_exchangeable`), and some disc meets the two others with probability `8/15`
(`six_points_prob`). The count behind it is that 384 of the 720 orderings have such a disc
(`six_points`).

## What is not proved

- The remark that the bounds are attained on a line in every normed space, for exchangeable points.
  For independent points with a common law, `line_eq` in `Equality.lean` proves it.
- The example of exchangeable points off a line in Section 1, and the examples for the maximum norm
  at the end of Section 2.
- Proposition 5 (b), that balls cross with probability tending to 1 as the dimension grows.
- Proposition 6, the closed forms for Gaussian points in the plane. The paper has a proof, and
  `../code/gaussian_table.jl` agrees with it. The other values in Table 1 come from numerical
  integration in the same program.
- Proposition 8 (b), the law on 64 points, and the remark about laws with a density after it. The
  proposition rests on the exact integer computation in `../code/one_meets_all.jl`.
- The theorem of Justicz, Scheinerman and Winkler on `n` random intervals, which the paper only
  quotes.

## Toolchain

`lean-toolchain` pins `leanprover/lean4:v4.37.1`, the latest stable release when the project was
started, with the Mathlib tag `v4.37.1`.
