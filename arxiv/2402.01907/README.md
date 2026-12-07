# Geometry of Autometrized Lattice Ordered Monoids (`arXiv:2402.01907v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record compiled mathematical statements and proof steps in `main.tex` (`arXiv:2402.01907v1`) that require an additional hypothesis or syntactic correction under the paper's standing definitions, together with compiling Lean 4 counterexamples and verified repairs inside `namespace Papers.arxiv_2402_01907`.

1. **Example 2.6 (`main.tex`, lines 126–128): representability condition on DRl-semigroups**
   - **Compiled statement**: *"Any DRl-semigroup is an AL-monoid if $a \ast b = (a - b) \vee (b - a)$."*
   - **Discrepancy & counterexample**: Under the standard definition of commutative DRl-semigroup (`DRlSemigroup`, matching Swamy 1965), equipping `A` with `a ⋆ b := dsub a b ⊔ dsub b a` produces a `RepresentableAutometrizedAlgebra` satisfying Axiom (2) (`DRlSemigroup.autometric_inf_add_of_eq`), and Axiom (4) holds if and only if Swamy's representability condition `(a - b) ∧ (b - a) ≤ 0` (`DRlSemigroup.IsRepresentable A`) holds (`DRlAutometrized.forall_autometric_sup_inf_eq_zero_iff_isRepresentable`). Without representability, `ClosedsAutometrized ℝ` (the lattice of closed subsets of `ℝ` from Example 2.8) is a commutative `DRlSemigroup`, yet fails Axiom (4) on `[0, 2]` and `[2, 3]` and admits no compatible `ALMonoid` structure (`ClosedsAutometrized.not_isRepresentable_closedsReal`, `ClosedsAutometrized.not_forall_autometric_sup_inf_eq_zero_closedsReal`, `ClosedsAutometrized.not_exists_alMonoid_closedsReal`).
   - **Verified repair**: `DRlAutometrized.instALMonoid` proves that every `DRlSemigroup A` satisfying `[DRlSemigroup.IsRepresentable A]` forms an `ALMonoid`.

2. **Lemma 2.11 (`main.tex`, lines 147–152): missing lower-order hypothesis `c ≤ a`**
   - **Compiled statement**: *"$a \le b$ implies $a \ast c \le b \ast c$, for any $c \in A$."*
   - **Discrepancy & counterexample**: The proof on line 150 substitutes `b ∧ c = c`, `b ∨ c = b`, `a ∧ c = c`, and `a ∨ c = a` into `(x ⋆ (x ⊓ c)) + c = x ⊔ c`, which implicitly assumes `c ≤ a ≤ b` (and also appeals to additive cancellation as in an $\ell$-group). Without `c ≤ a`, the conclusion fails already in the `ALMonoid` `ℤ` on nonnegative integers `a = 0`, `b = 1`, `c = 2`, where `|0 - 2| = 2 > 1 = |1 - 2|` (`ALMonoid.not_forall_autometric_mono_left_nonneg`, `ALMonoid.not_forall_autometric_mono_left`).
   - **Verified repair**: `ALMonoid.autometric_le_autometric_of_le_of_le` (`c ≤ a → a ≤ b → a ⋆ c ≤ b ⋆ c`) and the dual law `ALMonoid.autometric_le_autometric_of_le_of_le'` (`a ≤ b → b ≤ c → b ⋆ c ≤ a ⋆ c`) hold in every `ALMonoid` without additive cancellation via the meet and join contraction axioms.

3. **Lemma 3.8 (`main.tex`, lines 253–258): vertex ordering in the proof of special inner property failure**
   - **Compiled proof step**: The proof assumes `a * b = b * c` (so `b`, rather than `a`, is the apex) and infers `a * c + c * b = a * b + c * b = a * c = a * b`, concluding `(a, b, c)M` and `(a, c, b)M`.
   - **Discrepancy & counterexample**: In the `ALMonoid` `GodelChain (Fin 3)` with `a = ofGodel 0`, `b = ofGodel 2`, and `c = ofGodel 1`, the triple `(a, b, c)` forms an isosceles triangle with `a ⋆ b = b ⋆ c` and `SidesAddEqSup a b c`, yet `¬ MetricBetween a b c` (`not_metricBetween_godelFin3_nonApex`).
   - **Verified repair**: Placing the apex first (`(b, a, c)`) gives `MetricBetween b a c ∧ MetricBetween b c a ∧ a ≠ c` (`metricBetween_and_symm_of_autometric_eq_of_sidesAddEqSup`), so the lemma's conclusion that `{a, b, c}` violates `HasSpecialInnerProperty` holds as stated (`exists_mem_pair_metricBetween_of_isIsoscelesTriangle_of_sidesAddEqSup`, `not_hasSpecialInnerProperty_of_isIsoscelesTriangle_of_sidesAddEqSup`).

4. **Definition 3.18 (`main.tex`, lines 309–314): misprinted third Ptolemaic inequality**
   - **Compiled statement**: Line 312 prints the third inequality as `(a \ast d) \wedge (b \ast c) \le (a \ast c) \wedge c \wedge d \ast b + a \ast b \wedge c \ast d`, containing an extra `\wedge c` factor.
   - **Discrepancy & counterexample**: Taken literally with the extra `⊓ c`, the inequality fails in the `ALMonoid` `ℤ` on nonnegative integers `(2, 2, 0, 3)` (`not_forall_ptolemaic_extra_inf_nonneg`) as well as on pairwise distinct nonnegative integers `(1, 2, 0, 4)` (`not_forall_ptolemaic_extra_inf_distinct_nonneg`).
   - **Verified repair**: Using the intended symmetric third inequality `(a ⋆ d) ⊓ (b ⋆ c) ≤ ((a ⋆ c) ⊓ (d ⋆ b)) + ((a ⋆ b) ⊓ (c ⋆ d))` matching the proof on lines 317–319, `IsPtolemaic` holds in every `LatticeAutometrizedAlgebra` and `ALMonoid` (`LatticeAutometrizedAlgebra.isPtolemaic`, `ALMonoid.isPtolemaic`).

5. **Theorem 3.22, item (3) (`main.tex`, lines 334–349): reversed inequality on line 339**
   - **Compiled statement**: Item (3) on line 339 reads *"$a \le b \vee c$ and $a \ast b \ge a \ast c$ imply $b \le c$"*.
   - **Discrepancy & counterexample**: The proofs on lines 344 and 346 use `$a \ge b \vee c$` (`b ⊔ c ≤ a` and `a ⋆ c ≤ a ⋆ b → b ≤ c`). With the printed `a ≤ b ⊔ c`, specializing `c = a` forces any `ALMonoid` to be a `Subsingleton` (`subsingleton_of_forall_le_of_le_sup`), and fails already on nonnegative integers `(a, b, c) = (0, 2, 1)` (`not_forall_le_of_le_sup_int_nonneg`).
   - **Verified repair**: With the intended condition `b ⊔ c ≤ a → a ⋆ c ≤ a ⋆ b → b ≤ c`, all four conditions of Theorem 3.22 are equivalent in every `ALMonoid` (`latticeBetween_iff_metricBetween_tfae`), verified non-vacuously on the non-chain `ALMonoid` `ℤ × ℤ` (`intProd_four_way_witness`).

## Source & Attribution

- **Title**: *Geometry of Autometrized Lattice Ordered Monoids*
- **Author(s)**: Tekalign Regasa Ashale, Girum Aklilu Abebe, Kolluru Venkateswarlu
- **Copyright**: Copyright © 2024 Tekalign Regasa Ashale, Girum Aklilu Abebe, Kolluru Venkateswarlu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01907 (`arXiv:2402.01907v1`, submitted 2024-02-02); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project formalizes all compiled definitions, examples, lemmas, theorems, and corollaries of Sections 2 and 3 of `main.tex` (`arXiv:2402.01907v1`, lines 59–357; uncompiled `%`-commented draft blocks in the TeX source are excluded). All declarations live strictly inside `namespace Papers.arxiv_2402_01907` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms or external megatheorems.

Five statement/proof discrepancies present in the compiled source are documented with compiling counterexamples and verified repairs in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2402_01907.lean`](Papers/arxiv_2402_01907/): umbrella module re-exporting all six formalization modules.
- [`Defs.lean`](Papers/arxiv_2402_01907/Defs.lean): algebraic hierarchy (`AutometrizedAlgebra`, `LatticeAutometrizedAlgebra`, `RepresentableAutometrizedAlgebra`, `DRlSemigroup`, `ALMonoid`), Birkhoff distributivity criterion, core autometric and lattice calculus, interval monotonicity (`Lemma 2.11` repair + counterexamples), and concrete models (`ℤ`, `ℚ`, `A × B`, `GodelChain L`).
- [`Triangles.lean`](Papers/arxiv_2402_01907/Triangles.lean): subgeometries (`Definition 3.1`), triangles and fixity (`Theorem 3.2`), non-existence of equilateral triangles (`Theorem 3.3`), chain characterizations via fixity and isosceles triangles (`Theorems 3.4–3.5`), side-sum equality `SidesAddEqSup` on `GodelChain`, and the Ptolemaic property with meet as multiplication (`Definition 3.18`, `Theorem 3.19`).
- [`Betweenness.lean`](Papers/arxiv_2402_01907/Betweenness.lean): metric and lattice betweenness (`Definition 3.6`), special inner property $\beta$ (`Definition 3.7`) and its failure on isosceles triangles with side sums equal to joins (`Lemma 3.8`), transitivities $t_1$ and $t_2$ (`Definition 3.9`, `Theorem 3.10`, `Lemma 3.11`), the `inf`/`sup` distance identity and `LatticeBetween → MetricBetween` (`Theorem 3.12`, `Lemma 3.13`, `Corollary 3.14`, `Lemma 3.15`), metric convexity and atoms (`Definition 3.17`), $B$-linearity implies $D$-linearity (`Definition 3.20`, `Theorem 3.21`), and the four-way equivalence between lattice and metric betweenness (`Theorems 3.16 and 3.22`).
- [`Examples.lean`](Papers/arxiv_2402_01907/Examples.lean): autometrized `DRlSemigroup` bridge and Swamy representability characterization (`Example 2.6`), Boolean geometry `BooleanALMonoid` with non-existence of isosceles triangles, and `ALMonoid` structure compatibility helper.
- [`IntExtensions.lean`](Papers/arxiv_2402_01907/IntExtensions.lean): one-point extension `ℤ ∪ {u}` (`WithTop ℤ`, `Example 2.7`) as an `ALMonoid` that cannot support a `DRlSemigroup`, and two-point extension `ℤ ∪ {u, v}` (`TwoPointIntExt`, `Example 2.10`) showing independence of Axiom (2).
- [`ClosedsCounterexample.lean`](Papers/arxiv_2402_01907/ClosedsCounterexample.lean): `ClosedsAutometrized` on closed subsets of a topological space, failure of Axiom (4) and representability on `Closeds ℝ` (`Example 2.8`, `Remark 2.9`), and the strict inclusion `ALMonoid ⊂ RepresentableAutometrizedAlgebra` (`Theorem 3.23`, `Example 3.24`).

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Definition 2.1 (65–76) | `AutometrizedAlgebra` | `Defs.lean` |
| Definition 2.2 (77–88) | `LatticeAutometrizedAlgebra` | `Defs.lean` |
| Definition 2.3 (89–95) | `RepresentableAutometrizedAlgebra` | `Defs.lean` |
| Definition 2.4 (115–122) | `ALMonoid`, `IsAutometricContraction` | `Defs.lean` |
| Example 2.6 (126–128) | `DRlAutometrized`, `DRlAutometrized.forall_autometric_sup_inf_eq_zero_iff_isRepresentable`, `DRlAutometrized.instALMonoid` | `Examples.lean` |
| Example 2.7 (130–132) | `instALMonoidWithTopInt`, `not_exists_isLeast_add_top_withTopInt`, `not_exists_drlSemigroup_withTopInt` | `IntExtensions.lean` |
| Example 2.8 (134–136) & Remark 2.9 (137–139) | `ClosedsAutometrized`, `ClosedsAutometrized.closedIcc02_closedIcc23_sup_inf_ne_zero`, `ClosedsAutometrized.not_isRepresentable_closedsReal` | `ClosedsCounterexample.lean` |
| Example 2.10 (140–143) | `TwoPointIntExt`, `TwoPointIntExt.instRepresentableAutometrizedAlgebra`, `TwoPointIntExt.autometric_sup_inf_eq_zero`, `TwoPointIntExt.not_forall_autometric_inf_add`, `TwoPointIntExt.not_exists_alMonoid` | `IntExtensions.lean` |
| Lemma 2.11 (147–152) | `ALMonoid.autometric_le_autometric_of_le_of_le`, `ALMonoid.autometric_le_autometric_of_le_of_le'`, `ALMonoid.not_forall_autometric_mono_left_nonneg` | `Defs.lean` |
| Boolean geometry remark (61, 218) | `BooleanALMonoid`, `BooleanALMonoid.not_isIsoscelesTriangle` | `Examples.lean` |
| Definition 3.1 (189–191) | `IsSubgeometry` | `Triangles.lean` |
| Theorem 3.2 (193–217) | `hasFixity_tfae`, `hasFixity_iff_sup_eq_and_inf_eq_zero`, `IsTriangle.hasFixity_iff_isTriangle_hasFixity_autometric_and_isSubgeometry` | `Triangles.lean` |
| Theorem 3.3 (219–229) | `IsEquilateralTriangle`, `not_isEquilateralTriangle`, `not_exists_isEquilateralTriangle` | `Triangles.lean` |
| Theorem 3.4 (230–239) | `hasFixity_triangle_of_incomparable`, `isChain_univ_iff_not_exists_hasFixity`, `total_le_iff_not_exists_hasFixity` | `Triangles.lean` |
| Theorem 3.5 (241–246) | `IsIsoscelesTriangle`, `isChain_univ_of_forall_isIsoscelesTriangle`, `total_le_of_forall_isIsoscelesTriangle` | `Triangles.lean` |
| Definition 3.6 (247–249) | `MetricBetween` | `Betweenness.lean` |
| Definition 3.7 (250–252) | `HasSpecialInnerProperty` | `Betweenness.lean` |
| Lemma 3.8 (253–258) | `exists_mem_pair_metricBetween_of_isIsoscelesTriangle_of_sidesAddEqSup`, `not_hasSpecialInnerProperty_of_isIsoscelesTriangle_of_sidesAddEqSup` | `Betweenness.lean` |
| Definition 3.9 (259–262) | `HasTransitivityT1`, `HasTransitivityT2` | `Betweenness.lean` |
| Theorem 3.10 (263–268) | `not_sidesAddEqSup_of_hasTransitivityT1`, `not_exists_isIsoscelesTriangle_sidesAddEqSup_of_hasTransitivityT1` | `Betweenness.lean` |
| Lemma 3.11 (269–275) | `hasTransitivityT2_metricBetween` | `Betweenness.lean` |
| Theorem 3.12 (276–278, 295–296) | `MetricBetween.of_latticeBetween` | `Betweenness.lean` |
| Lemma 3.13 (279–285) | `autometric_add_autometric_eq_inf_sup` | `Betweenness.lean` |
| Corollary 3.14 (286–288) | `metricBetween_iff_inf_sup` | `Betweenness.lean` |
| Lemma 3.15 (289–294) | `metricBetween_of_le_of_le` | `Betweenness.lean` |
| Theorem 3.16 (298–304) | `latticeBetween_iff_metricBetween_iff_hasTransitivityT1` | `Betweenness.lean` |
| Definition 3.17 (306–308) | `IsMetricallyConvex`, `IsAutometricAtom` | `Betweenness.lean` |
| Definition 3.18 (309–314) & Theorem 3.19 (315–320) | `IsPtolemaic`, `LatticeAutometrizedAlgebra.isPtolemaic`, `ALMonoid.isPtolemaic` | `Triangles.lean` |
| Definition 3.20 (321–327) & Theorem 3.21 (328–333) | `IsBLinear`, `IsDLinear`, `IsDLinear.of_isMetricBLinear`, `IsDLinear.of_isLatticeBLinear` | `Betweenness.lean` |
| Theorem 3.22 (334–349) | `latticeBetween_iff_metricBetween_tfae` | `Betweenness.lean` |
| Theorem 3.23 & Example 3.24 (350–357) | `ClosedsAutometrized.isTriangle_closedsReal_witness`, `ClosedsAutometrized.hasFixity_closedsReal_witness`, `ClosedsAutometrized.representableAutometrizedAlgebra_strictly_larger_than_alMonoid` | `ClosedsCounterexample.lean` |
