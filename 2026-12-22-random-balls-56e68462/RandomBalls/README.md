# RandomBalls

Lean 4 / Mathlib proofs for the paper "Two random balls meet at least two thirds of the time".

The appendix of the paper prints the four files in `RandomBalls/`. `paper.typ` reads them from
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
- the remark that a disjoint pairing is strictly shorter than the two others
  (`length_lt_of_apart`), which is the argument of Bereg et al.;
- on the line, four distinct points have a disjoint pairing and a nested one (`line_pairings`).

The three pairings are given by permutations of `Fin 4` (`pairing`).

`Probability.lean`, for a separable real normed space with its Borel sets:

- Theorem 1 for exchangeable points (`prob_apart_le`, `prob_nested_le`, `prob_crossing_ge`,
  `prob_spheres_ge`, `prob_line`);
- Theorem 1 for independent points with a common law (`iid_le`, `iid_line`). On the line the hypothesis is that single points have probability zero
  (`NullSingletonClass`);
- when the bounds are attained: `1/3` for disjoint balls holds exactly when almost surely one of
  the three pairings is disjoint, and the same for nested balls (`prob_apart_eq_iff`,
  `prob_nested_eq_iff`);
- Corollary 6, the expected number of disjoint pairs among `n` balls (`expected_numApart_le`,
  `expected_numApart_line`).

`Boxes.lean`: Proposition 4 (a), the probability `(2/3)^d` for boxes (`prob_boxes_meet`). The
coordinates may have different laws.

`SixPoints.lean`: the count behind Proposition 7 (a). Of the 720 orderings of the six points, 384
have a disc that meets the two others (`six_points`), and 384/720 = 8/15.

## What is not proved

- Proposition 4 (b), that balls cross with probability tending to 1 as the dimension grows.
- Proposition 5, the closed forms for Gaussian points in the plane. The paper has a proof, and
  `../code/gaussian_table.jl` agrees with it.
- Proposition 7 (b), the law on 64 points. It rests on the exact integer computation in
  `../code/one_meets_all.jl`.
- The examples of strict inequality in Section 2 (laws with atoms on the line, the equilateral
  triangle with its centre). Only the general criterion for equality is formalised.
- The theorem of Justicz, Scheinerman and Winkler on `n` random intervals, which the paper only
  quotes.

## Toolchain

`lean-toolchain` pins `leanprover/lean4:v4.37.1`, the latest stable release when the project was
started, with the Mathlib tag `v4.37.1`.
