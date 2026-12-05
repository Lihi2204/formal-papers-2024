# Formalization of `arXiv:2403.17966v1`

Lean 4 formalization of Ali Taghavi's review *A review of Pythagorean triples from both classical and modern viewpoints* (`arXiv:2403.17966v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies in `Pythagorean_triples_2024.tex` (`arXiv:2403.17966v1`) were identified during formalization:

1. **Wojtowicz multiplication third coordinate (`Pythagorean_triples_2024.tex`, line 96)**:
   - *Source statement*: For triples `A = (a, (a^2 - n^2)/(2n), (a^2 + n^2)/(2n))` and `B = (b, (b^2 - n^2)/(2n), (b^2 + n^2)/(2n))`, the product `A ⊙ B` is printed as
     `((a - n)(b - n) + n, (((a - n)(b - n) + n)^2 - n^2)/(2n), (((a - n)(b - n))^2 + n^2)/(2n))`.
   - *Discrepancy*: The `+ n` term inside the square in the numerator of the third coordinate was omitted, so `A ⊙ B` neither lies in the parameterized family nor satisfies `x^2 + y^2 = z^2`. For instance, at `n = 1, a = 2, b = 2`, the printed formula gives `(2, 3/2, 1)`, where `2^2 + (3/2)^2 = 25/4 ≠ 1^2`.
   - *Formalization*: Verified by counterexample in `wojtowicz_line96_counterexample`, and formalized with the corrected third-coordinate numerator `((a - n)(b - n) + n)^2 + n^2` in `wojtowiczMul` and `wojtowicz_ring_hom_properties` (`Papers/arxiv-2403.17966/AlgebraicAndModular.lean`).

2. **Parity condition for `SL(2, ℤ)`-invariance of standard Pythagorean triples (`Pythagorean_triples_2024.tex`, line 109)**:
   - *Source statement*: A triple `(a, b, c)` is defined to be a standard triple if `c > 0` and either `(a, b, c)` are relatively prime or `(a/2, b/2, c/2)` are relatively prime with `a/2` odd, and it is stated that the space of standard triples is invariant under the action `A · X = A X A^T` of `SL(2, ℤ)` on `X = [[c + b, a], [a, c - b]]`.
   - *Discrepancy*: When `(a, b, c)` are relatively prime with `a` odd (e.g., `(3, 4, 5)`), `X = [[9, 3], [3, 1]]` does not lie in the spinor image `2 ψ ψ^T` (`ψ ∈ ℤ^2`). Acting by `A = [[1, 1], [0, 1]] ∈ SL(2, ℤ)` yields `A X A^T = [[16, 4], [4, 1]]`, which corresponds to half-integers `(4, 15/2, 17/2)` rather than an integer triple (`2c' = 17`).
   - *Formalization*: Verified by counterexample in `taghavi_standard_pt_sl2_counterexample`, and proved in `sl2_preserves_isSpinorStandardPT` for spinor-standard triples `(2pq, p^2 - q^2, p^2 + q^2)` with `gcd(p, q) = 1` (equivalently requiring `a` to be even in the primitive disjunct; `Papers/arxiv-2403.17966/AlgebraicAndModular.lean`).

3. **Right-angle degeneracy in the Law of Cosines equivalence (`Pythagorean_triples_2024.tex`, Remark 1, line 135)**:
   - *Source statement*: A triangle with side lengths `(x, y, z)` and angle `θ` between `x` and `y` is stated to satisfy `kxy = z^2` if and only if `cos θ = (k / 2) * ((x^2 + y^2 - z^2) / z^2)`.
   - *Discrepancy*: When `θ = π / 2` (`cos θ = 0`), a right triangle satisfies `x^2 + y^2 - z^2 = 0`, so `cos θ = (k / 2) * ((x^2 + y^2 - z^2) / z^2)` reduces to `0 = 0` for every `k`, even when `kxy ≠ z^2` (for example `(x, y, z, θ, k) = (3, 4, 5, π / 2, 1)` gives `12 ≠ 25`).
   - *Formalization*: Verified by counterexample in `law_of_cosines_kxy_counterexample_right_angle` and proved as an equivalence under the non-orthogonality hypothesis `cos θ ≠ 0` in `law_of_cosines_kxy_eq_zsq` (`Papers/arxiv-2403.17966/GeometryAndOperator.lean`).

4. **Coset count of `ℤ^3` in the Promislow group `P` (`Pythagorean_triples_2024.tex`, Remark 2, line 138)**:
   - *Source statement*: Referring to the short exact sequence `0 → ℤ^3 → P → ℤ_2 × ℤ_2 → 0`, the text writes that `P` is the disjoint union of `ℤ^3` and "its two cosets".
   - *Discrepancy*: Since `|ℤ_2 × ℤ_2| = 4`, `ℤ^3` has index 4 in `P`, so `P` is the disjoint union of `ℤ^3` and **three** nontrivial cosets.
   - *Formalization*: Modeled with quotient `ZMod 2 × ZMod 2` (cardinality 4) in `PromislowGroup` and `promislow_exact_sequence` (`Papers/arxiv-2403.17966/AlgebraicAndModular.lean`).

## Source & Attribution

- **Title**: *A review of Pythagorean triples from both classical and modern viewpoints*
- **Author(s)**: Ali Taghavi
- **Copyright**: Copyright © 2024 Ali Taghavi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.17966 (`arXiv:2403.17966v1`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

All declarations live inside `namespace Papers.arxiv_2403_17966` and are proved under standard Lean axioms:

- [`Papers/arxiv-2403.17966.lean`](Papers/arxiv_2403_17966/): Top-level umbrella re-exporting all formalization modules.
- [`ClassicalAndGalois.lean`](Papers/arxiv_2403_17966/ClassicalAndGalois.lean):
  - The Pythagorean equation `a^2 + b^2 = c^2`, scaling, primitivity (`IsPrimitivePT`), and Euclid's parametrization (`euclidTriple`, `euclidTriple_isPrimitivePT`, `exists_euclid_of_isPrimitivePT`).
  - Cyclic and cohomological Hilbert's Theorem 90 (`hilbert90_cyclic`, `hilbert90_h1_trivial`, `hilbert90_h1_subsingleton`) and the derivation of Euclid's parametrization via `ℚ ⊂ ℚ(i)` (`GaussianRat`, `gaussianRat_isGalois`, `gaussianRat_galois_cyclic`, `euclid_parametrization_of_hilbert90`).
  - Odd-square, Fibonacci, and Stifel generators (`sum_odd_eq_sq`, `oddSquareTriple`, `fibonacciTriple`, `stifelTriple`, `stifel_mixed_number_eq`).
  - Gaussian-integer Pythagorean pairs (`IsPythagoreanPair`, `gaussianInt_sq_isPythagoreanPair`, `gaussianInt_mul_pow_two_pow_isPythagoreanPair`).
- [`AlgebraicAndModular.lean`](Papers/arxiv_2403_17966/AlgebraicAndModular.lean):
  - Hardy–Ramanujan taxicab identity `1729 = 1^3 + 12^3 = 9^3 + 10^3` (`hardy_ramanujan_1729`).
  - Integer area of Pythagorean triangles (`even_mul_of_pythagoreanTriple`, `exists_int_area_of_pythagoreanTriple`), Heronian triangles (`IsHeronianTriple`), adjoining two Pythagorean triangles along a common leg (`heronian_of_adjoin_pythagoreanTriples`), and Carlson's rational right-triangle decomposition (`carlson_heronian_decomposition`).
  - Eckert multiplication (`eckertMul`), the Brahmagupta–Fibonacci two-square identity (`brahmagupta_fibonacci_identity`), and Wojtowicz's commutative ring structure on parameterized Pythagorean triples (`wojtowiczTriple`, `wojtowiczAdd`, `wojtowiczMul`, `wojtowicz_ring_hom_properties`), along with a counterexample to the misprinted third coordinate in line 96 (`wojtowicz_line96_counterexample`).
  - Farey mediant relation for consecutive Fibonacci ratios (`fareyMediant`, `fareyMediant_fib`).
  - Symmetric `2 × 2` spinor representation (`spinorMatrix`, `spinorRankOne`), the congruence action of `SL(2, ℤ)` (`sl2_act_spinorRankOne`, `sl2_preserves_isSpinorStandardPT`), a counterexample showing the necessity of parity in standard Pythagorean triples (`taghavi_standard_pt_sl2_counterexample`), and invariance of even-leg primitive Pythagorean triples under the principal congruence subgroup `Γ(2)` (`gamma2_preserves_evenLegPrimitivePT`).
  - Construction of the non-split short exact sequence `1 → ℤ^3 → P → ℤ/2 × ℤ/2 → 1` (`PromislowGroup`, `promislow_exact_sequence`, `promislow_torsionFree`, `promislow_non_split`) and proof that all Pythagorean triples lie in the proper index-2 sublattice `{ v ∈ ℤ^3 | 2 ∣ v_0 + v_1 - v_2 }` (`pt_span_even_linear_form`).
- [`GeometryAndOperator.lean`](Papers/arxiv_2403_17966/GeometryAndOperator.lean):
  - Foote's unified constant-curvature Pythagorean disk-area law `A(z) = A(x) + A(y) - (K / (2π)) A(x) A(y)` across Euclidean (`K = 0`), spherical (`K = 1 / R^2 > 0`), and hyperbolic (`K = -1 / R^2 < 0`) geometries (`diskAreaOfCurvature`, `unified_pythagorean_theorem`, `euclidean_right_triangle_area_law`, `spherical_right_triangle_area_law`, `hyperbolic_right_triangle_area_law`).
  - Law of Cosines reformulation of `kxy = z^2` (`law_of_cosines_kxy_eq_zsq`) and the right-angle counterexample at `θ = π / 2` (`law_of_cosines_kxy_counterexample_right_angle`).
  - Pythagorean triples in unital complex `C*`-algebras (`IsCStarInteger`, `IsCStarPythagoreanTriple`, `IsScalarTriple`), equivalence with classical Pythagorean triples for `ℂ` (`complex_cstar_pt_iff`), nonexistence of non-scalar triples in `C(X, ℂ)` for compact connected `X` (`connected_continuousMap_no_nonscalar_cstar_pt`), and an explicit non-scalar triple in `ℂ × ℂ` (`nonscalar_cstar_pt_exists`).
  - Semicircle area decomposition on a right triangle (`semicircleC_area_eq_add`), exact area formulas for the altitude cut (`altitudeCutAreaC1`, `altitude_sector_triangle_identity`), proof that the altitude bisects semicircle `C` into `(A, B)` if and only if `a = b` (`altitudeCutAreaC1_eq_semicircleA_of_eq`, `altitudeCutAreaC1_gt_semicircleA_of_gt`), and existence and uniqueness of the area-bisecting ray from the right-angle vertex (`existsUnique_area_bisecting_hypotenuse_point`).

Expository literature citations (such as Wiles's proof of Fermat's Last Theorem, Tunnell's congruent-number theorem, the Boolean Pythagorean triples computation up to 7825, and open questions posed in the text) are survey context rather than proved theorems in the source preprint. See `## Formalization Notes` for statement discrepancies identified during formalization.
