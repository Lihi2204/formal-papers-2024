module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunwen Chi, Kangquan Li, Longjiang Qu,
   "Constructing rotatable permutations of $\mathbb{F}_{2^m}^3$ with $3$-homogeneous functions",
   arXiv:2401.17094, https://arxiv.org/abs/2401.17094. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_17094/README.md.
-/

public import Papers.arxiv_2401_17094.CubicResultantClass
public import Papers.arxiv_2401_17094.ExponentialSumClass
public import Papers.arxiv_2401_17094.RotationEliminationClasses
public import Papers.arxiv_2401_17094.UnivarElimination

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quasi-Multiplicative Inequivalence, $m = 1$ Boundary Analysis, and Example 1

This module formalizes the univariate permutation polynomial correspondence and quasi-multiplicative
(QM) inequivalence results from Section 3 of Chi, Li, and Qu (`arXiv:2401.17094v1`), proved under
standard Lean axioms:

1. **Template specialization and univariate permutation polynomials for all five classes**: bridges
   `cubicTemplate` and `rotatableTriple` on `class1Coeffs`–`class5Coeffs` to the five concrete
   component polynomials and rotatable maps (`cubicTemplate_class1`–`cubicTemplate_class5`,
   `rotatableTriple_cubicTemplate_class1`–`rotatableTriple_cubicTemplate_class5`), and proves that
   over any finite field $K$ of characteristic $2$ with $[K : \mathbb{F}_2]$ odd, any cubic
   extension $L / K$, and any $K$-power basis $\{1, \omega, \omega^2\}$ of $L$, the reduced
   univariate polynomial `associatedReducedPoly` of each of the five classes is a permutation
   polynomial of $L$
   (`isPermutation_associatedReducedPoly_class1`–`isPermutation_associatedReducedPoly_class5`).
2. **QM-inequivalence to trinomials for $q \ge 4$ ($m \ge 3$ odd)**: defines `IsTrinomial` and
   `IsAtMostTrinomial`, proves that any reduced polynomial of support cardinality $\ge 4$ is
   neither QM-equivalent (`IsQMEquivalent`) nor QM-equivalent modulo $X^{|L|} - X$
   (`IsQMEquivalentMod`) to any polynomial with at most $3$ nonzero terms
   (`not_isQMEquivalent_of_four_le_of_isAtMostTrinomial`,
   `not_isQMEquivalentMod_of_four_le_of_isAtMostTrinomial`), and deduces QM-inequivalence to all
   trinomials for all five classes when $q = |K| \ge 4$ (`not_isQMEquivalent_trinomial_class1`–
   `not_isQMEquivalent_trinomial_class5`), together with specializations to `GaloisField 2 (3 * m)`.
3. **Complete boundary analysis at $m = 1$ ($|K| = 2$, $|L| = 8$)**:
   - Classes 3 and 5 collapse to the monomial $X$ for every basis $\{1, \omega, \omega^2\}$
     (`associatedReducedPoly_class3_card_two`, `associatedReducedPoly_class5_card_two`).
   - Class 2 collapses to the permutation trinomial $X^4 + X^5 + X^6$ whenever
     $1 + \omega^2 + \omega^3 = 0$ (`associatedReducedPoly_class2_card_two_trinomial`,
     `exists_basis_isTrinomial_and_isQMEquivalent_class2_card_two`, and
     `exists_basis_isTrinomial_class2_galoisField_two_three`).
   - Classes 1 and 4 have exact support cardinality $6$ for every basis $\{1, \omega, \omega^2\}$
     (`card_support_class1_card_two`, `card_support_class4_card_two`), and hence remain
     QM-inequivalent to all polynomials with at most $3$ terms even at $m = 1$
     (`not_isQMEquivalent_atMostTrinomial_class1_card_two`,
     `not_isQMEquivalent_atMostTrinomial_class4_card_two`).
4. **Discrepancy and repair in Example 1 (`main.tex`, line 1002)**: formalizes the printed $8$-term
   polynomial `example1PrintedPoly`, proves that it disagrees functionally with the true associated
   polynomial of Class 3 for every $\mathbb{F}_{2^3}$-power basis of $\mathbb{F}_{2^9}$
   (`exists_eval_example1PrintedPoly_ne_associatedReducedPoly`,
   `exists_eval_example1PrintedPoly_ne_galoisField_two_nine`), and proves the repaired Example 1
   conclusion for the true associated permutation polynomial over $\mathbb{F}_{2^9}$
   (`example1_repaired_galoisField_two_nine`).

## Main declarations

- `cubicTemplate_class1`–`cubicTemplate_class5`,
  `rotatableTriple_cubicTemplate_class1`–`rotatableTriple_cubicTemplate_class5`
- `IsTrinomial`, `isTrinomial_def`, `isTrinomial_iff`
- `IsAtMostTrinomial`, `isAtMostTrinomial_def`, `isAtMostTrinomial_iff`,
  `IsTrinomial.isAtMostTrinomial`
- `isPermutation_associatedReducedPoly_class1`, `isPermutation_associatedReducedPoly_class2`,
  `isPermutation_associatedReducedPoly_class3`, `isPermutation_associatedReducedPoly_class4`,
  `isPermutation_associatedReducedPoly_class5`
- `not_isQMEquivalent_of_four_le_of_isAtMostTrinomial`,
  `not_isQMEquivalentMod_of_four_le_of_isAtMostTrinomial`
- `not_isQMEquivalent_trinomial_class1`, `not_isQMEquivalent_trinomial_class2`,
  `not_isQMEquivalent_trinomial_class3`, `not_isQMEquivalent_trinomial_class4`,
  `not_isQMEquivalent_trinomial_class5`
- `not_isQMEquivalent_trinomial_class1_galoisField`,
  `not_isQMEquivalent_trinomial_class2_galoisField`,
  `not_isQMEquivalent_trinomial_class3_galoisField`,
  `not_isQMEquivalent_trinomial_class4_galoisField`,
  `not_isQMEquivalent_trinomial_class5_galoisField`
- `associatedReducedPoly_class3_card_two`, `associatedReducedPoly_class5_card_two`,
  `associatedReducedPoly_class2_card_two_trinomial`,
  `exists_basis_isTrinomial_and_isQMEquivalent_class2_card_two`,
  `exists_basis_isTrinomial_class2_galoisField_two_three`
- `card_support_class1_card_two`, `card_support_class4_card_two`,
  `not_isQMEquivalent_atMostTrinomial_class1_card_two`,
  `not_isQMEquivalent_atMostTrinomial_class4_card_two`
- `example1PrintedPoly`, `example1PrintedPoly_def`,
  `exists_eval_example1PrintedPoly_ne_associatedReducedPoly`,
  `exists_eval_example1PrintedPoly_ne_galoisField_two_nine`,
  `example1_repaired_galoisField_two_nine`

## Source correspondence

- `main.tex`, Section 3, lines 967–1003.

## Formalization Notes

1. Section 3 (`\label{ch3}`, line 999) states without qualification that the associated
   univariate permutation polynomials over $\mathbb{F}_{2^{3m}}$ of the five classes have more
   than three terms and are QM-inequivalent to permutation trinomials. For all odd $m \ge 3$
   ($q = 2^m \ge 4$), this holds for all five classes (`not_isQMEquivalent_trinomial_class1`–
   `not_isQMEquivalent_trinomial_class5`), and at $m = 1$ ($q = 2$) it still holds for Classes 1
   and 4, which have $6$ terms (`card_support_class1_card_two`, `card_support_class4_card_two`).
   However, at $m = 1$ ($\mathbb{F}_8 / \mathbb{F}_2$), Classes 3 and 5 reduce to the monomial $X$
   (`associatedReducedPoly_class3_card_two`, `associatedReducedPoly_class5_card_two`), and Class 2
   reduces to the permutation trinomial $X^4 + X^5 + X^6$ whenever $1 + \omega^2 + \omega^3 = 0$
   (`associatedReducedPoly_class2_card_two_trinomial`,
   `exists_basis_isTrinomial_and_isQMEquivalent_class2_card_two`).
2. Section 3, Example 1 (`\label{ch3}`, lines 1001–1003) states that for Class 3 on
   $\mathbb{F}_{2^3}^3$, the corresponding permutation polynomial over $\mathbb{F}_{2^9}$ is
   $\omega^{31} x^{12} + \omega^{213} x^{10} + \omega^{104} x^9 + \omega^{320} x^8 +
   \omega^{487} x^6 + \omega^{240} x^5 + \omega^{238} x^4 + \omega^{435} x^3$. Every true
   associated reduced polynomial of Class 3 over $\mathbb{F}_{2^9}$ is supported in
   $\{8^i + 2 \cdot 8^j\} = \{3, 10, 17, 24, 66, 80, 129, 136, 192\}$, so the printed polynomial
   (`example1PrintedPoly`) disagrees functionally with the true associated polynomial for every
   $\mathbb{F}_{2^3}$-power basis of $\mathbb{F}_{2^9}$
   (`exists_eval_example1PrintedPoly_ne_associatedReducedPoly`).
-/

public section

namespace Papers.arxiv_2401_17094

open Polynomial

/-! ### 1. Template Specializations, Trinomial Predicates, and Univariate Permutations -/

section TrinomialAndPermutations

/-- Evaluating `cubicTemplate class1Coeffs` recovers `cubicClass1Component`. -/
theorem cubicTemplate_class1 {K : Type*} [CommRing K] (x y z : K) :
    cubicTemplate class1Coeffs x y z = cubicClass1Component x y z := by
  rw [cubicTemplate_apply, cubicClass1Component_def]
  change x ^ 3 + ((1 : ZMod 2).val : K) * y ^ 3 + ((0 : ZMod 2).val : K) * z ^ 3 +
      ((0 : ZMod 2).val : K) * (x ^ 2 * y) + ((1 : ZMod 2).val : K) * (x * y ^ 2) +
      ((1 : ZMod 2).val : K) * (x ^ 2 * z) + ((0 : ZMod 2).val : K) * (x * z ^ 2) +
      ((1 : ZMod 2).val : K) * (y * z ^ 2) + ((0 : ZMod 2).val : K) * (y ^ 2 * z) = _
  simp only [ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
  ring

/-- Specializing `rotatableTriple (cubicTemplate class1Coeffs)` yields `cubicClass1Map K`. -/
theorem rotatableTriple_cubicTemplate_class1 (K : Type*) [CommRing K] :
    rotatableTriple (cubicTemplate (K := K) class1Coeffs) = cubicClass1Map K := by
  funext ⟨x, y, z⟩; simp only [rotatableTriple_apply, cubicClass1Map_apply, cubicTemplate_class1]

/-- Evaluating `cubicTemplate class2Coeffs` recovers `cubicClass2Component`. -/
theorem cubicTemplate_class2 {K : Type*} [CommRing K] (x y z : K) :
    cubicTemplate class2Coeffs x y z = cubicClass2Component x y z := by
  rw [cubicTemplate_apply, cubicClass2Component_def]
  change x ^ 3 + ((0 : ZMod 2).val : K) * y ^ 3 + ((0 : ZMod 2).val : K) * z ^ 3 +
      ((1 : ZMod 2).val : K) * (x ^ 2 * y) + ((1 : ZMod 2).val : K) * (x * y ^ 2) +
      ((1 : ZMod 2).val : K) * (x ^ 2 * z) + ((0 : ZMod 2).val : K) * (x * z ^ 2) +
      ((1 : ZMod 2).val : K) * (y * z ^ 2) + ((0 : ZMod 2).val : K) * (y ^ 2 * z) = _
  simp only [ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]

/-- Specializing `rotatableTriple (cubicTemplate class2Coeffs)` yields `cubicClass2Map K`. -/
theorem rotatableTriple_cubicTemplate_class2 (K : Type*) [CommRing K] :
    rotatableTriple (cubicTemplate (K := K) class2Coeffs) = cubicClass2Map K := by
  funext ⟨x, y, z⟩; simp only [rotatableTriple_apply, cubicClass2Map_apply, cubicTemplate_class2]

/-- Evaluating `cubicTemplate class3Coeffs` recovers `cubicClass3Component`. -/
theorem cubicTemplate_class3 {K : Type*} [CommRing K] (x y z : K) :
    cubicTemplate class3Coeffs x y z = cubicClass3Component x y z := by
  rw [cubicTemplate_apply, cubicClass3Component_def]
  change x ^ 3 + ((0 : ZMod 2).val : K) * y ^ 3 + ((0 : ZMod 2).val : K) * z ^ 3 +
      ((0 : ZMod 2).val : K) * (x ^ 2 * y) + ((0 : ZMod 2).val : K) * (x * y ^ 2) +
      ((0 : ZMod 2).val : K) * (x ^ 2 * z) + ((0 : ZMod 2).val : K) * (x * z ^ 2) +
      ((1 : ZMod 2).val : K) * (y * z ^ 2) + ((1 : ZMod 2).val : K) * (y ^ 2 * z) = _
  simp only [ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]

/-- Specializing `rotatableTriple (cubicTemplate class3Coeffs)` yields `cubicClass3Map K`. -/
theorem rotatableTriple_cubicTemplate_class3 (K : Type*) [CommRing K] :
    rotatableTriple (cubicTemplate (K := K) class3Coeffs) = cubicClass3Map K := by
  funext ⟨x, y, z⟩; simp only [rotatableTriple_apply, cubicClass3Map_apply, cubicTemplate_class3]

/-- Evaluating `cubicTemplate class4Coeffs` recovers `cubicClass4Component`. -/
theorem cubicTemplate_class4 {K : Type*} [CommRing K] (x y z : K) :
    cubicTemplate class4Coeffs x y z = cubicClass4Component x y z := by
  rw [cubicTemplate_apply, cubicClass4Component_def]
  change x ^ 3 + ((1 : ZMod 2).val : K) * y ^ 3 + ((0 : ZMod 2).val : K) * z ^ 3 +
      ((1 : ZMod 2).val : K) * (x ^ 2 * y) + ((0 : ZMod 2).val : K) * (x * y ^ 2) +
      ((1 : ZMod 2).val : K) * (x ^ 2 * z) + ((0 : ZMod 2).val : K) * (x * z ^ 2) +
      ((1 : ZMod 2).val : K) * (y * z ^ 2) + ((0 : ZMod 2).val : K) * (y ^ 2 * z) = _
  simp only [ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]

/-- Specializing `rotatableTriple (cubicTemplate class4Coeffs)` yields `cubicClass4Map K`. -/
theorem rotatableTriple_cubicTemplate_class4 (K : Type*) [CommRing K] :
    rotatableTriple (cubicTemplate (K := K) class4Coeffs) = cubicClass4Map K := by
  funext ⟨x, y, z⟩; simp only [rotatableTriple_apply, cubicClass4Map_apply, cubicTemplate_class4]

/-- Evaluating `cubicTemplate class5Coeffs` recovers `cubicClass5Component`. -/
theorem cubicTemplate_class5 {K : Type*} [CommRing K] (x y z : K) :
    cubicTemplate class5Coeffs x y z = cubicClass5Component x y z := by
  rw [cubicTemplate_apply, cubicClass5Component_def]
  change x ^ 3 + ((0 : ZMod 2).val : K) * y ^ 3 + ((0 : ZMod 2).val : K) * z ^ 3 +
      ((1 : ZMod 2).val : K) * (x ^ 2 * y) + ((1 : ZMod 2).val : K) * (x * y ^ 2) +
      ((1 : ZMod 2).val : K) * (x ^ 2 * z) + ((1 : ZMod 2).val : K) * (x * z ^ 2) +
      ((0 : ZMod 2).val : K) * (y * z ^ 2) + ((0 : ZMod 2).val : K) * (y ^ 2 * z) = _
  simp only [ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]

/-- Specializing `rotatableTriple (cubicTemplate class5Coeffs)` yields `cubicClass5Map K`. -/
theorem rotatableTriple_cubicTemplate_class5 (K : Type*) [CommRing K] :
    rotatableTriple (cubicTemplate (K := K) class5Coeffs) = cubicClass5Map K := by
  funext ⟨x, y, z⟩; simp only [rotatableTriple_apply, cubicClass5Map_apply, cubicTemplate_class5]

/-- Predicate asserting that a univariate polynomial $P \in L[X]$ is a trinomial ($3$ terms). -/
def IsTrinomial {L : Type*} [Field L] (P : L[X]) : Prop := P.support.card = 3

/-- Definitional unfolding of `IsTrinomial`. -/
theorem isTrinomial_def {L : Type*} [Field L] (P : L[X]) : IsTrinomial P = (P.support.card = 3) :=
  by rfl

/-- Equivalence characterization of `IsTrinomial`. -/
@[simp, grind =]
theorem isTrinomial_iff {L : Type*} [Field L] {P : L[X]} : IsTrinomial P ↔ P.support.card = 3 :=
  by rfl

/-- Predicate asserting that $P \in L[X]$ has at most $3$ nonzero terms. -/
def IsAtMostTrinomial {L : Type*} [Field L] (P : L[X]) : Prop := P.support.card ≤ 3

/-- Definitional unfolding of `IsAtMostTrinomial`. -/
theorem isAtMostTrinomial_def {L : Type*} [Field L] (P : L[X]) :
    IsAtMostTrinomial P = (P.support.card ≤ 3) := by rfl

/-- Equivalence characterization of `IsAtMostTrinomial`. -/
@[simp, grind =]
theorem isAtMostTrinomial_iff {L : Type*} [Field L] {P : L[X]} :
    IsAtMostTrinomial P ↔ P.support.card ≤ 3 := by rfl

/-- Every trinomial has at most $3$ nonzero terms. -/
theorem IsTrinomial.isAtMostTrinomial {L : Type*} [Field L] {P : L[X]} (h : IsTrinomial P) :
    IsAtMostTrinomial P := le_of_eq h

private lemma charP_two_of_algebra_zmod2 {K : Type*} [Field K] [Algebra (ZMod 2) K] : CharP K 2 :=
  RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2 |>.mp inferInstance

/-- Over any finite field $K$ of characteristic $2$ with $[K : \mathbb{F}_2]$ odd and any cubic
extension $L / K$, `associatedReducedPoly` of Class 1 is a permutation polynomial of $L$. -/
theorem isPermutation_associatedReducedPoly_class1 {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class1Coeffs).IsPermutation := by
  have _ : CharP K 2 := charP_two_of_algebra_zmod2
  rw [← isPermutation_associatedReducedPoly_iff hfin hli class1Coeffs,
    rotatableTriple_cubicTemplate_class1]
  exact bijective_cubicClass1Map_of_odd_finrank (F := K) hm

/-- Over any finite field $K$ of characteristic $2$ with $[K : \mathbb{F}_2]$ odd and any cubic
extension $L / K$, `associatedReducedPoly` of Class 2 is a permutation polynomial of $L$. -/
theorem isPermutation_associatedReducedPoly_class2 {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class2Coeffs).IsPermutation := by
  rw [← isPermutation_associatedReducedPoly_iff hfin hli class2Coeffs,
    rotatableTriple_cubicTemplate_class2]
  exact bijective_cubicClass2Map_of_odd_finrank (F := K) hm

/-- Over any finite field $K$ of characteristic $2$ with $[K : \mathbb{F}_2]$ odd and any cubic
extension $L / K$, `associatedReducedPoly` of Class 3 is a permutation polynomial of $L$. -/
theorem isPermutation_associatedReducedPoly_class3 {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class3Coeffs).IsPermutation := by
  have _ : CharP K 2 := charP_two_of_algebra_zmod2
  rw [← isPermutation_associatedReducedPoly_iff hfin hli class3Coeffs,
    rotatableTriple_cubicTemplate_class3]
  exact bijective_cubicClass3Map_of_odd_finrank (F := K) hm

/-- Over any finite field $K$ of characteristic $2$ with $[K : \mathbb{F}_2]$ odd and any cubic
extension $L / K$, `associatedReducedPoly` of Class 4 is a permutation polynomial of $L$. -/
theorem isPermutation_associatedReducedPoly_class4 {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class4Coeffs).IsPermutation := by
  have _ : CharP K 2 := charP_two_of_algebra_zmod2
  rw [← isPermutation_associatedReducedPoly_iff hfin hli class4Coeffs,
    rotatableTriple_cubicTemplate_class4]
  exact bijective_cubicClass4Map_of_odd_finrank (F := K) hm

/-- Over any finite field $K$ of characteristic $2$ with $[K : \mathbb{F}_2]$ odd and any cubic
extension $L / K$, `associatedReducedPoly` of Class 5 is a permutation polynomial of $L$. -/
theorem isPermutation_associatedReducedPoly_class5 {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class5Coeffs).IsPermutation := by
  have _ : CharP K 2 := charP_two_of_algebra_zmod2
  rw [← isPermutation_associatedReducedPoly_iff hfin hli class5Coeffs,
    rotatableTriple_cubicTemplate_class5]
  exact bijective_cubicClass5Map_of_odd_finrank (F := K) hm

end TrinomialAndPermutations

/-! ### 2. QM-Inequivalence Against Trinomials for $q \ge 4$ ($m \ge 3$ Odd) -/

section QMInequivalenceSection

private lemma card_support_X_pow_modByMonic_le_one {L : Type*} [Field L] [Finite L] (m : ℕ) :
    ((X ^ m : L[X]) %ₘ (X ^ Nat.card L - X)).support.card ≤ 1 := by
  have hq : 1 < Nat.card L := Finite.one_lt_card
  have hmon : (X ^ Nat.card L - X : L[X]).Monic :=
    Monic.sub_of_left (monic_X_pow _) (by rw [degree_X, degree_X_pow]; exact_mod_cast hq)
  induction m using Nat.strong_induction_on with | ind m ih =>
  by_cases hm : m < Nat.card L
  · have hlt : (X ^ m : L[X]).degree < (X ^ Nat.card L - X : L[X]).degree := by
      rw [degree_X_pow, degree_X_pow_sub_X hq]; exact WithBot.coe_lt_coe.mpr hm
    rw [(modByMonic_eq_self_iff hmon).mpr hlt, Polynomial.support_X_pow]; simp
  · have hm_ge : Nat.card L ≤ m := not_lt.mp hm
    let m' := m - (Nat.card L - 1)
    have hm'_lt : m' < m := by omega
    have hdiff : (X ^ m : L[X]) - X ^ m' = X ^ (m' - 1) * (X ^ Nat.card L - X) := by
      have h1 : m = (m' - 1) + Nat.card L := by omega
      have h2 : m' = (m' - 1) + 1 := by omega
      calc (X ^ m : L[X]) - X ^ m' = X ^ ((m' - 1) + Nat.card L) - X ^ ((m' - 1) + 1) := by
            rw [← h1, ← h2]
        _ = X ^ (m' - 1) * X ^ Nat.card L - X ^ (m' - 1) * X := by rw [pow_add, pow_add, pow_one]
        _ = X ^ (m' - 1) * (X ^ Nat.card L - X) := by rw [← mul_sub]
    have hzero : ((X ^ m : L[X]) - X ^ m') %ₘ (X ^ Nat.card L - X) = 0 := by
      rw [hdiff, mul_self_modByMonic hmon]
    rw [sub_modByMonic, sub_eq_zero] at hzero
    rw [hzero]; exact ih m' hm'_lt

private lemma finset_sum_modByMonic {L : Type*} [Field L] {ι : Type*} (s : Finset ι)
    (f : ι → L[X]) {q : L[X]} : (∑ i ∈ s, f i) %ₘ q = ∑ i ∈ s, (f i %ₘ q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.zero_modByMonic]
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.add_modByMonic, ih]

private lemma support_sum_subset_biUnion {L : Type*} [CommSemiring L] {ι : Type*} (s : Finset ι)
    (f : ι → L[X]) : (∑ i ∈ s, f i).support ⊆ s.biUnion (fun i ↦ (f i).support) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact (Polynomial.support_add).trans (Finset.union_subset_union_right ih)

/-- Any polynomial $F \in L[X]$ with at least $4$ nonzero terms is not QM-equivalent to any
polynomial $G$ with at most $3$ nonzero terms. -/
theorem not_isQMEquivalent_of_four_le_of_isAtMostTrinomial {L : Type*} [Field L] {F G : L[X]}
    (hF : 4 ≤ F.support.card) (hG : IsAtMostTrinomial G) : ¬ IsQMEquivalent F G := by
  refine not_isQMEquivalent_of_card_support_ne ?_; have : G.support.card ≤ 3 := hG; omega

/-- Any reduced polynomial $F \in L[X]$ ($\deg F < |L|$) with at least $4$ nonzero terms is not
QM-equivalent modulo $X^{|L|} - X$ to any polynomial $G$ with at most $3$ nonzero terms. -/
theorem not_isQMEquivalentMod_of_four_le_of_isAtMostTrinomial {L : Type*} [Field L] [Finite L]
    {F G : L[X]} (hdeg : F.natDegree < Nat.card L) (hF : 4 ≤ F.support.card)
    (hG : IsAtMostTrinomial G) : ¬ IsQMEquivalentMod F G := by
  classical
  intro hqm
  rcases isQMEquivalentMod_iff.mp hqm with ⟨d, _, _, _, a, c, hmod⟩
  have hq : 1 < Nat.card L := Finite.one_lt_card
  have hmon : (X ^ Nat.card L - X : L[X]).Monic :=
    Monic.sub_of_left (monic_X_pow _) (by rw [degree_X, degree_X_pow]; exact_mod_cast hq)
  have hF_eq : F %ₘ (X ^ Nat.card L - X) = F := by
    refine (modByMonic_eq_self_iff hmon).mpr ?_
    rw [degree_X_pow_sub_X hq]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg)
  have hcomp : C (a : L) * G.comp (C (c : L) * X ^ d) =
      ∑ k ∈ G.support, C ((a : L) * G.coeff k * (c : L) ^ k) * X ^ (d * k) := by
    conv_lhs => rw [G.as_sum_support_C_mul_X_pow, Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, mul_pow, ← C_pow, ← pow_mul]
    simp only [C_mul, mul_assoc]
  rw [hF_eq, hcomp, finset_sum_modByMonic] at hmod
  have hle : F.support.card ≤ G.support.card := by
    rw [hmod]
    refine (Finset.card_le_card (support_sum_subset_biUnion _ _)).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ k ∈ G.support, (C ((a : L) * G.coeff k * (c : L) ^ k) * X ^ (d * k) %ₘ
            (X ^ Nat.card L - X)).support.card
        ≤ ∑ _ ∈ G.support, 1 := Finset.sum_le_sum fun k _ ↦ by
          rw [← smul_eq_C_mul, smul_modByMonic]
          exact (Finset.card_le_card (Polynomial.support_smul _ _)).trans
            (card_support_X_pow_modByMonic_le_one _)
      _ = G.support.card := by simp
  have : G.support.card ≤ 3 := hG
  omega

private lemma one_lt_natCard_of_finrank_three {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] (hfin : Module.finrank K L = 3) : 1 < Nat.card L := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  rw [card_extension_eq_cube hfin]
  exact Nat.one_lt_pow (by decide) hq

/-- For $q \ge 4$ and $[K : \mathbb{F}_2]$ odd, `associatedReducedPoly` of Class 1 is not
QM-equivalent (nor QM-equivalent mod $X^{q^3} - X$) to any trinomial over $L$. -/
theorem not_isQMEquivalent_trinomial_class1 {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    (hq : 4 ≤ Nat.card K) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) {G : L[X]}
    (hG : IsTrinomial G) :
    ¬ IsQMEquivalent (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class1Coeffs) G ∧
      ¬ IsQMEquivalentMod
        (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class1Coeffs) G :=
  ⟨not_isQMEquivalent_of_four_le_of_isAtMostTrinomial
      (four_le_card_support_class1 hfin hm hq hli) hG.isAtMostTrinomial,
    not_isQMEquivalentMod_of_four_le_of_isAtMostTrinomial
      (natDegree_associatedReducedPoly_lt (Nat.card K) (Nat.card L)
        (one_lt_natCard_of_finrank_three hfin) ω class1Coeffs)
      (four_le_card_support_class1 hfin hm hq hli) hG.isAtMostTrinomial⟩

/-- For $q \ge 4$ and $[K : \mathbb{F}_2]$ odd, `associatedReducedPoly` of Class 2 is not
QM-equivalent (nor QM-equivalent mod $X^{q^3} - X$) to any trinomial over $L$. -/
theorem not_isQMEquivalent_trinomial_class2 {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    (hq : 4 ≤ Nat.card K) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) {G : L[X]}
    (hG : IsTrinomial G) :
    ¬ IsQMEquivalent (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class2Coeffs) G ∧
      ¬ IsQMEquivalentMod
        (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class2Coeffs) G :=
  ⟨not_isQMEquivalent_of_four_le_of_isAtMostTrinomial
      (four_le_card_support_class2 hfin hm hq hli) hG.isAtMostTrinomial,
    not_isQMEquivalentMod_of_four_le_of_isAtMostTrinomial
      (natDegree_associatedReducedPoly_lt (Nat.card K) (Nat.card L)
        (one_lt_natCard_of_finrank_three hfin) ω class2Coeffs)
      (four_le_card_support_class2 hfin hm hq hli) hG.isAtMostTrinomial⟩

/-- For $q \ge 4$ and $[K : \mathbb{F}_2]$ odd, `associatedReducedPoly` of Class 3 is not
QM-equivalent (nor QM-equivalent mod $X^{q^3} - X$) to any trinomial over $L$. -/
theorem not_isQMEquivalent_trinomial_class3 {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    (hq : 4 ≤ Nat.card K) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) {G : L[X]}
    (hG : IsTrinomial G) :
    ¬ IsQMEquivalent (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class3Coeffs) G ∧
      ¬ IsQMEquivalentMod
        (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class3Coeffs) G :=
  ⟨not_isQMEquivalent_of_four_le_of_isAtMostTrinomial
      (four_le_card_support_class3 hfin hm hq hli) hG.isAtMostTrinomial,
    not_isQMEquivalentMod_of_four_le_of_isAtMostTrinomial
      (natDegree_associatedReducedPoly_lt (Nat.card K) (Nat.card L)
        (one_lt_natCard_of_finrank_three hfin) ω class3Coeffs)
      (four_le_card_support_class3 hfin hm hq hli) hG.isAtMostTrinomial⟩

/-- For $q \ge 4$ and $[K : \mathbb{F}_2]$ odd, `associatedReducedPoly` of Class 4 is not
QM-equivalent (nor QM-equivalent mod $X^{q^3} - X$) to any trinomial over $L$. -/
theorem not_isQMEquivalent_trinomial_class4 {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    (hq : 4 ≤ Nat.card K) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) {G : L[X]}
    (hG : IsTrinomial G) :
    ¬ IsQMEquivalent (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class4Coeffs) G ∧
      ¬ IsQMEquivalentMod
        (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class4Coeffs) G :=
  ⟨not_isQMEquivalent_of_four_le_of_isAtMostTrinomial
      (four_le_card_support_class4 hfin hm hq hli) hG.isAtMostTrinomial,
    not_isQMEquivalentMod_of_four_le_of_isAtMostTrinomial
      (natDegree_associatedReducedPoly_lt (Nat.card K) (Nat.card L)
        (one_lt_natCard_of_finrank_three hfin) ω class4Coeffs)
      (four_le_card_support_class4 hfin hm hq hli) hG.isAtMostTrinomial⟩

/-- For $q \ge 4$ and $[K : \mathbb{F}_2]$ odd, `associatedReducedPoly` of Class 5 is not
QM-equivalent (nor QM-equivalent mod $X^{q^3} - X$) to any trinomial over $L$. -/
theorem not_isQMEquivalent_trinomial_class5 {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [Algebra (ZMod 2) K]
    (hfin : Module.finrank K L = 3) (hm : Odd (Module.finrank (ZMod 2) K))
    (hq : 4 ≤ Nat.card K) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) {G : L[X]}
    (hG : IsTrinomial G) :
    ¬ IsQMEquivalent (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class5Coeffs) G ∧
      ¬ IsQMEquivalentMod
        (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class5Coeffs) G :=
  ⟨not_isQMEquivalent_of_four_le_of_isAtMostTrinomial
      (four_le_card_support_class5 hfin hm hq hli) hG.isAtMostTrinomial,
    not_isQMEquivalentMod_of_four_le_of_isAtMostTrinomial
      (natDegree_associatedReducedPoly_lt (Nat.card K) (Nat.card L)
        (one_lt_natCard_of_finrank_three hfin) ω class5Coeffs)
      (four_le_card_support_class5 hfin hm hq hli) hG.isAtMostTrinomial⟩

private lemma frobeniusPow_galoisField_params {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    let K := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (3 * m)) m
    Module.finrank K (GaloisField 2 (3 * m)) = 3 ∧
      Odd (Module.finrank (ZMod 2) K) ∧ 4 ≤ Nat.card K := by
  intro K
  have hm_pos : 0 < m := by omega
  have h3m_pos : 0 < 3 * m := by omega
  have hfinL : Module.finrank (ZMod 2) (GaloisField 2 (3 * m)) = 3 * m :=
    GaloisField.finrank 2 h3m_pos.ne'
  have hdvd : m ∣ Module.finrank (ZMod 2) (GaloisField 2 (3 * m)) := by
    rw [hfinL]; exact dvd_mul_left m 3
  have hfinK : Module.finrank (ZMod 2) K = m :=
    IntermediateField.finrank_frobeniusPow_of_dvd hdvd
  have hfinKL : Module.finrank K (GaloisField 2 (3 * m)) = 3 := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) K (GaloisField 2 (3 * m))
    rw [hfinK, hfinL] at hmul
    exact Nat.eq_of_mul_eq_mul_left hm_pos (hmul.trans (mul_comm 3 m))
  have hcardK : 4 ≤ Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K), Nat.card_zmod 2, hfinK]
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨hfinKL, by rwa [hfinK], hcardK⟩

/-- Specialization of Class 1 QM-inequivalence to the canonical subfield $\mathbb{F}_{2^m}$
(`IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (3 * m)) m`) of
`GaloisField 2 (3 * m)` for odd $m \ge 3$. -/
theorem not_isQMEquivalent_trinomial_class1_galoisField {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    {ω : GaloisField 2 (3 * m)}
    (hli : LinearIndependent
      (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (3 * m)) m) ![1, ω, ω ^ 2])
    {G : (GaloisField 2 (3 * m))[X]} (hG : IsTrinomial G) :
    let K := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (3 * m)) m
    ¬ IsQMEquivalent (associatedReducedPoly (K := K) (Nat.card K)
        (Nat.card (GaloisField 2 (3 * m))) ω class1Coeffs) G ∧
      ¬ IsQMEquivalentMod (associatedReducedPoly (K := K) (Nat.card K)
        (Nat.card (GaloisField 2 (3 * m))) ω class1Coeffs) G := by
  obtain ⟨hfin, hmK, hq⟩ := frobeniusPow_galoisField_params hm hm3
  exact not_isQMEquivalent_trinomial_class1 hfin hmK hq hli hG

/-- Specialization of Class 2 QM-inequivalence to the canonical subfield $\mathbb{F}_{2^m}$ of
`GaloisField 2 (3 * m)` for odd $m \ge 3$. -/
theorem not_isQMEquivalent_trinomial_class2_galoisField {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    {ω : GaloisField 2 (3 * m)}
    (hli : LinearIndependent
      (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (3 * m)) m) ![1, ω, ω ^ 2])
    {G : (GaloisField 2 (3 * m))[X]} (hG : IsTrinomial G) :
    let K := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (3 * m)) m
    ¬ IsQMEquivalent (associatedReducedPoly (K := K) (Nat.card K)
        (Nat.card (GaloisField 2 (3 * m))) ω class2Coeffs) G ∧
      ¬ IsQMEquivalentMod (associatedReducedPoly (K := K) (Nat.card K)
        (Nat.card (GaloisField 2 (3 * m))) ω class2Coeffs) G := by
  obtain ⟨hfin, hmK, hq⟩ := frobeniusPow_galoisField_params hm hm3
  exact not_isQMEquivalent_trinomial_class2 hfin hmK hq hli hG

/-- Specialization of Class 3 QM-inequivalence to the canonical subfield $\mathbb{F}_{2^m}$ of
`GaloisField 2 (3 * m)` for odd $m \ge 3$. -/
theorem not_isQMEquivalent_trinomial_class3_galoisField {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    {ω : GaloisField 2 (3 * m)}
    (hli : LinearIndependent
      (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (3 * m)) m) ![1, ω, ω ^ 2])
    {G : (GaloisField 2 (3 * m))[X]} (hG : IsTrinomial G) :
    let K := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (3 * m)) m
    ¬ IsQMEquivalent (associatedReducedPoly (K := K) (Nat.card K)
        (Nat.card (GaloisField 2 (3 * m))) ω class3Coeffs) G ∧
      ¬ IsQMEquivalentMod (associatedReducedPoly (K := K) (Nat.card K)
        (Nat.card (GaloisField 2 (3 * m))) ω class3Coeffs) G := by
  obtain ⟨hfin, hmK, hq⟩ := frobeniusPow_galoisField_params hm hm3
  exact not_isQMEquivalent_trinomial_class3 hfin hmK hq hli hG

/-- Specialization of Class 4 QM-inequivalence to the canonical subfield $\mathbb{F}_{2^m}$ of
`GaloisField 2 (3 * m)` for odd $m \ge 3$. -/
theorem not_isQMEquivalent_trinomial_class4_galoisField {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    {ω : GaloisField 2 (3 * m)}
    (hli : LinearIndependent
      (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (3 * m)) m) ![1, ω, ω ^ 2])
    {G : (GaloisField 2 (3 * m))[X]} (hG : IsTrinomial G) :
    let K := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (3 * m)) m
    ¬ IsQMEquivalent (associatedReducedPoly (K := K) (Nat.card K)
        (Nat.card (GaloisField 2 (3 * m))) ω class4Coeffs) G ∧
      ¬ IsQMEquivalentMod (associatedReducedPoly (K := K) (Nat.card K)
        (Nat.card (GaloisField 2 (3 * m))) ω class4Coeffs) G := by
  obtain ⟨hfin, hmK, hq⟩ := frobeniusPow_galoisField_params hm hm3
  exact not_isQMEquivalent_trinomial_class4 hfin hmK hq hli hG

/-- Specialization of Class 5 QM-inequivalence to the canonical subfield $\mathbb{F}_{2^m}$ of
`GaloisField 2 (3 * m)` for odd $m \ge 3$. -/
theorem not_isQMEquivalent_trinomial_class5_galoisField {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    {ω : GaloisField 2 (3 * m)}
    (hli : LinearIndependent
      (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (3 * m)) m) ![1, ω, ω ^ 2])
    {G : (GaloisField 2 (3 * m))[X]} (hG : IsTrinomial G) :
    let K := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 (3 * m)) m
    ¬ IsQMEquivalent (associatedReducedPoly (K := K) (Nat.card K)
        (Nat.card (GaloisField 2 (3 * m))) ω class5Coeffs) G ∧
      ¬ IsQMEquivalentMod (associatedReducedPoly (K := K) (Nat.card K)
        (Nat.card (GaloisField 2 (3 * m))) ω class5Coeffs) G := by
  obtain ⟨hfin, hmK, hq⟩ := frobeniusPow_galoisField_params hm hm3
  exact not_isQMEquivalent_trinomial_class5 hfin hmK hq hli hG

end QMInequivalenceSection

/-! ### 3. Complete Boundary Analysis at $m = 1$ ($|K| = 2$, $|L| = 8$) and Example 1 -/

section BoundaryAndExample

private lemma eq_of_degree_lt_card_of_forall_eval_eq {L : Type*} [Field L] [Finite L]
    {P Q : L[X]} (hP : P.degree < (Nat.card L : WithBot ℕ))
    (hQ : Q.degree < (Nat.card L : WithBot ℕ)) (heval : ∀ t : L, P.eval t = Q.eval t) :
    P = Q := by
  classical
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).degree < (Nat.card L : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_sub_le P Q) (max_lt hP hQ)
  rw [Polynomial.degree_eq_natDegree hsub] at hdeg
  have hnat : (P - Q).natDegree < Nat.card L := WithBot.coe_lt_coe.mp hdeg
  let _ : Fintype L := Fintype.ofFinite L
  have hle : (Finset.univ : Finset L).card ≤ (P - Q).roots.toFinset.card :=
    Finset.card_le_card fun t _ ↦
      Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hsub).mpr (by simp [Polynomial.IsRoot, heval t]))
  have hle2 : (Finset.univ : Finset L).card ≤ (P - Q).natDegree :=
    hle.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hle2
  omega

private lemma degree_associatedReducedPoly_lt {K L : Type*} [Field K] [Field L] [Algebra K L]
    (q N : ℕ) (hN : 1 < N) (ω : L) (a : Fin 8 → ZMod 2) :
    (associatedReducedPoly (K := K) q N ω a).degree < (N : WithBot ℕ) := by
  have hmon : (X ^ N - X : L[X]).Monic :=
    Monic.sub_of_left (monic_X_pow N) (by rw [degree_X, degree_X_pow]; exact_mod_cast hN)
  rw [associatedReducedPoly_def, ← degree_X_pow_sub_X (R := L) hN]
  exact Polynomial.degree_modByMonic_lt _ hmon

private lemma card_two_eq_zero_or_one {K : Type*} [Field K] [Finite K] (hK : Nat.card K = 2)
    (x : K) : x = 0 ∨ x = 1 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have huniv : ({0, 1} : Finset K) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_pair (zero_ne_one (α := K)), Finset.card_univ, ← Nat.card_eq_fintype_card, hK]
  have hx : x ∈ ({0, 1} : Finset K) := huniv ▸ Finset.mem_univ x
  simpa using hx

private lemma card_two_charP {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP L 2] :
    CharP K 2 :=
  (RingHom.charP_iff_charP (algebraMap K L) 2).mpr inferInstance

private lemma card_two_finrank_eq_one {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (hK : Nat.card K = 2) : Module.finrank (ZMod 2) K = 1 := by
  have h1 : 2 ^ Module.finrank (ZMod 2) K = 2 ^ 1 := by
    calc 2 ^ Module.finrank (ZMod 2) K
        = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) K := by rw [Nat.card_zmod 2]
      _ = Nat.card K := (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)).symm
      _ = 2 ^ 1 := by rw [hK, pow_one]
  exact Nat.pow_right_injective (by decide) h1

private lemma card_two_root_dichotomy {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3) (hK : Nat.card K = 2) {ω : L}
    (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    1 + ω + ω ^ 3 = 0 ∨ 1 + ω ^ 2 + ω ^ 3 = 0 := by
  have hωq : ω ^ Nat.card K ≠ ω := (linearIndependent_one_sq_iff_pow_natCard_ne hfin ω).mp hli
  have hω0 : ω ≠ 0 := fun h ↦ hωq (by rw [h, zero_pow (Nat.card_pos.ne')])
  have hω1 : ω ≠ 1 := fun h ↦ hωq (by rw [h, one_pow])
  have h1ω : ω + 1 ≠ 0 := mt CharTwo.add_eq_zero.mp hω1
  have hcardL : Nat.card L = 8 := by rw [card_extension_eq_cube hfin, hK]; norm_num
  have h8 : ω ^ 8 + ω = 0 := by
    let _ : Fintype L := Fintype.ofFinite L
    rw [CharTwo.add_eq_zero, ← hcardL, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hfac : ω * (ω + 1) * (1 + ω + ω ^ 3) * (1 + ω ^ 2 + ω ^ 3) = 0 := by
    calc ω * (ω + 1) * (1 + ω + ω ^ 3) * (1 + ω ^ 2 + ω ^ 3) = ω ^ 8 + ω := by
          grind [CharTwo.two_eq_zero]
      _ = 0 := h8
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact absurd h1 hω0
      · exact absurd h2 h1ω
    · exact Or.inl h3
  · exact Or.inr h4

private lemma card_two_linearIndependent_of_root2 {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] [CharP L 2] (hK : Nat.card K = 2) {ω : L} (hω : 1 + ω ^ 2 + ω ^ 3 = 0) :
    LinearIndependent K ![1, ω, ω ^ 2] := by
  have _ : CharP K 2 := card_two_charP (K := K) (L := L)
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue, Algebra.smul_def, mul_one] at hc
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  have hω1 : ω ≠ 1 := by
    rintro rfl
    rw [one_pow, one_pow, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hω
    exact one_ne_zero hω
  rcases card_two_eq_zero_or_one hK (c 0) with h0 | h0 <;>
    rcases card_two_eq_zero_or_one hK (c 1) with h1 | h1 <;>
    rcases card_two_eq_zero_or_one hK (c 2) with h2 | h2
  · fin_cases i <;> simp [h0, h1, h2]
  · exfalso
    rw [h0, h1, h2] at hc
    simp only [map_zero, map_one, zero_mul, one_mul, zero_add] at hc
    exact eq_zero_of_pow_eq_zero hc |> hω0
  · exfalso
    rw [h0, h1, h2] at hc
    simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_zero] at hc
    exact hω0 hc
  · exfalso
    rw [h0, h1, h2] at hc
    simp only [map_zero, map_one, one_mul, zero_add] at hc
    have hmul : ω * (1 + ω) = 0 := by
      calc ω * (1 + ω) = ω + ω ^ 2 := by ring
        _ = 0 := hc
    rcases mul_eq_zero.mp hmul with h | h
    · exact hω0 h
    · exact hω1 (CharTwo.add_eq_zero.mp h).symm
  · exfalso; simp [h0, h1, h2] at hc
  · exfalso
    rw [h0, h1, h2] at hc
    simp only [map_zero, map_one, zero_mul, one_mul, add_zero] at hc
    have hsq : (1 + ω) ^ 2 = 0 := by
      calc (1 + ω) ^ 2 = 1 + ω ^ 2 := by grind [CharTwo.two_eq_zero]
        _ = 0 := hc
    exact hω1 (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
  · exfalso
    rw [h0, h1, h2] at hc
    simp only [map_zero, map_one, zero_mul, one_mul, add_zero] at hc
    exact hω1 (CharTwo.add_eq_zero.mp hc).symm
  · exfalso
    rw [h0, h1, h2] at hc
    simp only [map_one, one_mul] at hc
    have hcub : 1 + ω ^ 3 = 0 := by
      calc 1 + ω ^ 3 = (1 + ω) * (1 + ω + ω ^ 2) := by grind [CharTwo.two_eq_zero]
        _ = 0 := by rw [hc, mul_zero]
    have hw2 : ω ^ 2 = 0 := by
      calc ω ^ 2 = (1 + ω ^ 2 + ω ^ 3) + (1 + ω ^ 3) := by grind [CharTwo.two_eq_zero]
        _ = 0 := by rw [hω, hcub, add_zero]
    exact hω0 (eq_zero_of_pow_eq_zero hw2)

private lemma card_two_eval_eq_of_cubicTemplate {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] (hfin : Module.finrank K L = 3) (hK : Nat.card K = 2)
    {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) (a : Fin 8 → ZMod 2) (Q : L[X])
    (hQ : Q.degree < (8 : WithBot ℕ))
    (heval : ∀ x y z : K,
      algebraMap K L (cubicTemplate a x y z) + algebraMap K L (cubicTemplate a y z x) * ω +
          algebraMap K L (cubicTemplate a z x y) * ω ^ 2 =
        Q.eval (algebraMap K L x + algebraMap K L y * ω + algebraMap K L z * ω ^ 2)) :
    associatedReducedPoly (K := K) 2 8 ω a = Q := by
  have hcardL : Nat.card L = 8 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hfin, hK]; norm_num
  refine eq_of_degree_lt_card_of_forall_eval_eq ?_ (hcardL ▸ hQ) ?_
  · simpa [hcardL] using degree_associatedReducedPoly_lt (K := K) 2 8 (by decide) ω a
  · intro t
    obtain ⟨⟨x, y, z⟩, rfl⟩ := (powerBasisThreeEquiv hfin ω hli).surjective t
    have hev := associatedReducedPoly_eval (K := K) (Nat.card K) ω a
      (powerBasisThreeEquiv hfin ω hli (x, y, z))
    rw [associatedUnivarPoly_eval_basis hfin hli a x y z, rotatableTriple_apply,
      powerBasisThreeEquiv_apply, powerBasisThreeEquiv_apply, hK, hcardL] at hev
    rw [powerBasisThreeEquiv_apply, hev, heval x y z]

/-- Boundary behavior at $m = 1$ ($K = \mathbb{F}_2$, $L = \mathbb{F}_8$): Class 3 collapses to
$X$ for every basis $\{1, \omega, \omega^2\}$. -/
theorem associatedReducedPoly_class3_card_two {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3)
    (hK : Nat.card K = 2) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class3Coeffs = X := by
  rw [hK, show Nat.card L = 8 by rw [card_extension_eq_cube hfin, hK]; norm_num]
  refine card_two_eval_eq_of_cubicTemplate hfin hK hli class3Coeffs X (by simp) fun x y z ↦ ?_
  have _ : CharP K 2 := card_two_charP (K := K) (L := L)
  have hf (u v w : K) : cubicTemplate class3Coeffs u v w = u := by
    rw [cubicTemplate_class3, cubicClass3Component_def]
    rcases card_two_eq_zero_or_one hK u with rfl | rfl <;>
      rcases card_two_eq_zero_or_one hK v with rfl | rfl <;>
      rcases card_two_eq_zero_or_one hK w with rfl | rfl <;> simp [CharTwo.add_self_eq_zero]
  rw [hf x y z, hf y z x, hf z x y]; simp

/-- Boundary behavior at $m = 1$ ($K = \mathbb{F}_2$, $L = \mathbb{F}_8$): Class 5 collapses to
$X$ for every basis $\{1, \omega, \omega^2\}$. -/
theorem associatedReducedPoly_class5_card_two {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3)
    (hK : Nat.card K = 2) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class5Coeffs = X := by
  rw [hK, show Nat.card L = 8 by rw [card_extension_eq_cube hfin, hK]; norm_num]
  refine card_two_eval_eq_of_cubicTemplate hfin hK hli class5Coeffs X (by simp) fun x y z ↦ ?_
  have _ : CharP K 2 := card_two_charP (K := K) (L := L)
  have hf (u v w : K) : cubicTemplate class5Coeffs u v w = u := by
    rw [cubicTemplate_class5, cubicClass5Component_def]
    rcases card_two_eq_zero_or_one hK u with rfl | rfl <;>
      rcases card_two_eq_zero_or_one hK v with rfl | rfl <;>
      rcases card_two_eq_zero_or_one hK w with rfl | rfl <;> simp [CharTwo.add_self_eq_zero]
  rw [hf x y z, hf y z x, hf z x y]; simp

/-- Boundary behavior at $m = 1$ ($K = \mathbb{F}_2$, $L = \mathbb{F}_8$): when
$1 + \omega^2 + \omega^3 = 0$, Class 2 reduces to the trinomial $X^4 + X^5 + X^6$. -/
theorem associatedReducedPoly_class2_card_two_trinomial {K L : Type*} [Field K] [Finite K]
    [Field L] [Finite L] [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3)
    (hK : Nat.card K = 2) {ω : L} (hω : 1 + ω ^ 2 + ω ^ 3 = 0) :
    associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class2Coeffs =
      X ^ 4 + X ^ 5 + X ^ 6 := by
  have hli := card_two_linearIndependent_of_root2 (K := K) hK hω
  rw [hK, show Nat.card L = 8 by rw [card_extension_eq_cube hfin, hK]; norm_num]
  have hQ : (X ^ 4 + X ^ 5 + X ^ 6 : L[X]).degree < (8 : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · rw [degree_X_pow]; norm_num
      · rw [degree_X_pow]; norm_num
    · rw [degree_X_pow]; norm_num
  refine card_two_eval_eq_of_cubicTemplate hfin hK hli class2Coeffs _ hQ fun x y z ↦ ?_
  have h3 : ω ^ 3 = 1 + ω ^ 2 := by
    rw [← CharTwo.add_eq_zero]; calc ω ^ 3 + (1 + ω ^ 2) = 1 + ω ^ 2 + ω ^ 3 := by ring
      _ = 0 := hω
  have h4 : ω ^ 4 = 1 + ω + ω ^ 2 := by
    calc ω ^ 4 = ω * ω ^ 3 := by ring
      _ = ω * (1 + ω ^ 2) := by rw [h3]
      _ = ω + ω ^ 3 := by ring
      _ = ω + (1 + ω ^ 2) := by rw [h3]
      _ = 1 + ω + ω ^ 2 := by ring
  have hsq (a : K) : (algebraMap K L a) ^ 2 = algebraMap K L a := by
    rcases card_two_eq_zero_or_one hK a with rfl | rfl <;> simp
  set X' := algebraMap K L x; set Y' := algebraMap K L y; set Z' := algebraMap K L z
  have hx2 : X' ^ 2 = X' := hsq x; have hy2 : Y' ^ 2 = Y' := hsq y; have hz2 : Z' ^ 2 = Z' := hsq z
  set u := X' + Y' * ω + Z' * ω ^ 2
  have hu2 : u ^ 2 = (X' + Z') + Z' * ω + (Y' + Z') * ω ^ 2 := by
    calc u ^ 2 = X' ^ 2 + Y' ^ 2 * ω ^ 2 + Z' ^ 2 * ω ^ 4 := by
          dsimp only [u]; grind [CharTwo.two_eq_zero]
      _ = X' + Y' * ω ^ 2 + Z' * (1 + ω + ω ^ 2) := by rw [hx2, hy2, hz2, h4]
      _ = (X' + Z') + Z' * ω + (Y' + Z') * ω ^ 2 := by grind [CharTwo.two_eq_zero]
  have hu4 : u ^ 4 = (X' + Y') + (Y' + Z') * ω + Y' * ω ^ 2 := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = ((X' + Z') + Z' * ω + (Y' + Z') * ω ^ 2) ^ 2 := by rw [hu2]
      _ = (X' ^ 2 + Z' ^ 2) + Z' ^ 2 * ω ^ 2 + (Y' ^ 2 + Z' ^ 2) * ω ^ 4 := by
        grind [CharTwo.two_eq_zero]
      _ = (X' + Z') + Z' * ω ^ 2 + (Y' + Z') * (1 + ω + ω ^ 2) := by rw [hx2, hy2, hz2, h4]
      _ = (X' + Y') + (Y' + Z') * ω + Y' * ω ^ 2 := by grind [CharTwo.two_eq_zero]
  have hLHS : algebraMap K L (cubicTemplate class2Coeffs x y z) +
      algebraMap K L (cubicTemplate class2Coeffs y z x) * ω +
      algebraMap K L (cubicTemplate class2Coeffs z x y) * ω ^ 2 =
      (X' + X' * Z' + Y' * Z') + (Y' + X' * Y' + X' * Z') * ω +
        (Z' + Y' * Z' + X' * Y') * ω ^ 2 := by
    simp only [cubicTemplate_class2, cubicClass2Component_def, map_add, map_mul, map_pow]
    change (X' ^ 3 + X' ^ 2 * Y' + X' * Y' ^ 2 + X' ^ 2 * Z' + Y' * Z' ^ 2) +
        (Y' ^ 3 + Y' ^ 2 * Z' + Y' * Z' ^ 2 + Y' ^ 2 * X' + Z' * X' ^ 2) * ω +
        (Z' ^ 3 + Z' ^ 2 * X' + Z' * X' ^ 2 + Z' ^ 2 * Y' + X' * Y' ^ 2) * ω ^ 2 = _
    have hcb (a : L) (ha : a ^ 2 = a) : a ^ 3 = a := by rw [pow_succ, ha, ← pow_two, ha]
    rw [hcb X' hx2, hcb Y' hy2, hcb Z' hz2, hx2, hy2, hz2]; grind [CharTwo.two_eq_zero]
  rw [hLHS]; simp only [eval_add, eval_pow, eval_X]
  calc (X' + X' * Z' + Y' * Z') + (Y' + X' * Y' + X' * Z') * ω +
        (Z' + Y' * Z' + X' * Y') * ω ^ 2
      = ((X' + Y') * (1 + Z') + ((X' + Y') * (Y' + Z') + (Y' + Z') * (1 + Z')) * ω +
          ((X' + Y') * Y' + (Y' + Z') ^ 2 + Y' * (1 + Z')) * ω ^ 2) +
          Y' * (1 + ω + ω ^ 2) := by
        clear hLHS hu2 hu4 hsq hx2 h3 h4 hω; grind [CharTwo.two_eq_zero]
    _ = ((X' + Y') + (Y' + Z') * ω + Y' * ω ^ 2) *
          (1 + (X' + Y' * ω + Z' * ω ^ 2) + ((X' + Z') + Z' * ω + (Y' + Z') * ω ^ 2)) := by
        clear hLHS hu2 hu4 hsq hx2 hz2 h3 hω; grind [CharTwo.two_eq_zero]
    _ = u ^ 4 + u ^ 5 + u ^ 6 := by
        rw [← hu4, ← hu2]; dsimp only [u]; ring

/-- Boundary counterexample at $m = 1$ ($|K| = 2$, $|L| = 8$): there exists a valid $K$-power
basis $\{1, \omega, \omega^2\}$ of $L$ for which `associatedReducedPoly` of Class 2 is a
permutation trinomial ($3$ terms) and hence QM-equivalent to a permutation trinomial. -/
theorem exists_basis_isTrinomial_and_isQMEquivalent_class2_card_two {K L : Type*} [Field K]
    [Finite K] [Field L] [Finite L] [Algebra K L] [CharP L 2]
    (hfin : Module.finrank K L = 3) (hK : Nat.card K = 2) :
    ∃ ω : L, LinearIndependent K ![1, ω, ω ^ 2] ∧
      let P := associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class2Coeffs
      P.IsPermutation ∧ IsTrinomial P ∧ IsQMEquivalent P P ∧ IsQMEquivalentMod P P := by
  have _ : CharP K 2 := card_two_charP (K := K) (L := L)
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  obtain ⟨t, hlit⟩ := exists_powerBasisThree_gen hfin
  have hroot : ∃ ω : L, 1 + ω ^ 2 + ω ^ 3 = 0 := by
    rcases card_two_root_dichotomy hfin hK hlit with h1 | h2
    · refine ⟨t + 1, ?_⟩
      calc 1 + (t + 1) ^ 2 + (t + 1) ^ 3 = 1 + t + t ^ 3 := by grind [CharTwo.two_eq_zero]
        _ = 0 := h1
    · exact ⟨t, h2⟩
  obtain ⟨ω, hω⟩ := hroot
  have hli := card_two_linearIndependent_of_root2 (K := K) hK hω
  have hP_eq := associatedReducedPoly_class2_card_two_trinomial hfin hK hω
  have hmK : Odd (Module.finrank (ZMod 2) K) := by
    rw [card_two_finrank_eq_one hK]; decide
  have hperm := isPermutation_associatedReducedPoly_class2 hfin hmK hli
  have htri : IsTrinomial (X ^ 4 + X ^ 5 + X ^ 6 : L[X]) := by
    rw [isTrinomial_iff]
    have hsupp : (X ^ 4 + X ^ 5 + X ^ 6 : L[X]).support = {4, 5, 6} := by
      refine Finset.ext_iff.mpr fun k ↦ ?_
      simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Finset.mem_insert, Finset.mem_singleton]
      rcases eq_or_ne k 4 with h4 | h4 <;> rcases eq_or_ne k 5 with h5 | h5 <;>
        rcases eq_or_ne k 6 with h6 | h6 <;> simp [h4, h5, h6]
    rw [hsupp]
    decide
  have hqm : IsQMEquivalent (X ^ 4 + X ^ 5 + X ^ 6 : L[X]) (X ^ 4 + X ^ 5 + X ^ 6) :=
    IsQMEquivalent.refl _
  have hqmMod : IsQMEquivalentMod (X ^ 4 + X ^ 5 + X ^ 6 : L[X]) (X ^ 4 + X ^ 5 + X ^ 6) :=
    IsQMEquivalentMod.refl _
  exact ⟨ω, hli, hperm, hP_eq ▸ htri, hP_eq ▸ hqm, hP_eq ▸ hqmMod⟩

/-- Concrete specialization of `exists_basis_isTrinomial_and_isQMEquivalent_class2_card_two` to
`ZMod 2` and `GaloisField 2 3`. -/
theorem exists_basis_isTrinomial_class2_galoisField_two_three :
    ∃ ω : GaloisField 2 3, LinearIndependent (ZMod 2) ![1, ω, ω ^ 2] ∧
      let P := associatedReducedPoly (K := ZMod 2) (Nat.card (ZMod 2))
        (Nat.card (GaloisField 2 3)) ω class2Coeffs
      P.IsPermutation ∧ IsTrinomial P ∧ IsQMEquivalent P P ∧ IsQMEquivalentMod P P :=
  exists_basis_isTrinomial_and_isQMEquivalent_class2_card_two
    (GaloisField.finrank 2 (by decide)) (Nat.card_zmod 2)

private lemma card_support_six_poly_of_coeffs {L : Type*} [Field L] {c₁ c₂ c₃ c₄ c₅ c₆ : L}
    (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0) (h3 : c₃ ≠ 0) (h4 : c₄ ≠ 0) (h5 : c₅ ≠ 0) (h6 : c₆ ≠ 0) :
    (C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4 + C c₅ * X ^ 5 +
      C c₆ * X ^ 6).support.card = 6 := by
  have hsupp : (C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4 + C c₅ * X ^ 5 +
      C c₆ * X ^ 6).support = {1, 2, 3, 4, 5, 6} := by
    refine Finset.ext_iff.mpr fun k ↦ ?_
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, Finset.mem_insert, Finset.mem_singleton]
    rcases eq_or_ne k 1 with hk1 | hk1 <;> rcases eq_or_ne k 2 with hk2 | hk2 <;>
      rcases eq_or_ne k 3 with hk3 | hk3 <;> rcases eq_or_ne k 4 with hk4 | hk4 <;>
      rcases eq_or_ne k 5 with hk5 | hk5 <;> rcases eq_or_ne k 6 with hk6 | hk6 <;>
      simp [h1, h2, h3, h4, h5, h6, hk1, hk2, hk3, hk4, hk5, hk6]
  rw [hsupp]
  decide

private lemma degree_six_poly_lt_eight {L : Type*} [Field L] (c₁ c₂ c₃ c₄ c₅ c₆ : L) :
    (C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4 + C c₅ * X ^ 5 +
      C c₆ * X ^ 6).degree < (8 : WithBot ℕ) := by
  repeat' apply lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt _ _)
  · exact (Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num)
  · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by norm_num)
  · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by norm_num)
  · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by norm_num)
  · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by norm_num)
  · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by norm_num)

private lemma card_two_basis_nonzero_coeffs {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3)
    (hK : Nat.card K = 2) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    ω ≠ 0 ∧ (1 + ω) ≠ 0 ∧ (ω + ω ^ 2) ≠ 0 ∧ (1 + ω + ω ^ 2) ≠ 0 := by
  have hωq : ω ^ Nat.card K ≠ ω := (linearIndependent_one_sq_iff_pow_natCard_ne hfin ω).mp hli
  have hω0 : ω ≠ 0 := fun h ↦ hωq (by rw [h, zero_pow (Nat.card_pos.ne')])
  have hω1 : ω ≠ 1 := fun h ↦ hωq (by rw [h, one_pow])
  have h1ω : 1 + ω ≠ 0 := mt CharTwo.add_eq_zero.mp hω1.symm
  have hω12 : ω + ω ^ 2 ≠ 0 := by
    rw [show ω + ω ^ 2 = ω * (1 + ω) by ring]
    exact mul_ne_zero hω0 h1ω
  have h112 : 1 + ω + ω ^ 2 ≠ 0 := by
    intro h
    have hcub : 1 + ω ^ 3 = 0 := by
      calc 1 + ω ^ 3 = (1 + ω) * (1 + ω + ω ^ 2) := by grind [CharTwo.two_eq_zero]
        _ = 0 := by rw [h, mul_zero]
    rcases card_two_root_dichotomy hfin hK hli with hr1 | hr2
    · exact hω0 (by calc ω = (1 + ω + ω ^ 3) + (1 + ω ^ 3) := by grind [CharTwo.two_eq_zero]
        _ = 0 := by rw [hr1, hcub, add_zero])
    · exact hω0 (eq_zero_of_pow_eq_zero (by
        calc ω ^ 2 = (1 + ω ^ 2 + ω ^ 3) + (1 + ω ^ 3) := by grind [CharTwo.two_eq_zero]
          _ = 0 := by rw [hr2, hcub, add_zero]))
  exact ⟨hω0, h1ω, hω12, h112⟩

private lemma card_two_class1_lhs_eq {K L : Type*} [Field K] [Finite K] [Field L]
    [Algebra K L] [CharP L 2] (hK : Nat.card K = 2) (ω : L) (x y z : K) :
    let X' := algebraMap K L x; let Y' := algebraMap K L y; let Z' := algebraMap K L z
    algebraMap K L (cubicTemplate class1Coeffs x y z) +
        algebraMap K L (cubicTemplate class1Coeffs y z x) * ω +
        algebraMap K L (cubicTemplate class1Coeffs z x y) * ω ^ 2 =
      (X' + Y' + X' * Y' + X' * Z' + Y' * Z') +
        (Y' + Z' + Y' * Z' + X' * Y' + X' * Z') * ω +
        (Z' + X' + X' * Z' + Y' * Z' + X' * Y') * ω ^ 2 := by
  have _ : CharP K 2 := card_two_charP (K := K) (L := L)
  rcases card_two_eq_zero_or_one hK x with rfl | rfl <;>
    rcases card_two_eq_zero_or_one hK y with rfl | rfl <;>
    rcases card_two_eq_zero_or_one hK z with rfl | rfl <;>
    (simp only [cubicTemplate_class1, cubicClass1Component_def, map_add, map_mul, map_pow,
       map_zero, map_one]
     grind [CharTwo.two_eq_zero])

private lemma card_two_class4_eq_class1 {K L : Type*} [Field K] [Finite K] [Field L]
    [Finite L] [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3)
    (hK : Nat.card K = 2) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    associatedReducedPoly (K := K) 2 8 ω class4Coeffs =
      associatedReducedPoly (K := K) 2 8 ω class1Coeffs := by
  have _ : CharP K 2 := card_two_charP (K := K) (L := L)
  have hcomp (u v w : K) : cubicTemplate class4Coeffs u v w = cubicTemplate class1Coeffs u v w := by
    simp only [cubicTemplate_class4, cubicClass4Component_def, cubicTemplate_class1,
      cubicClass1Component_def]
    rcases card_two_eq_zero_or_one hK u with rfl | rfl <;>
      rcases card_two_eq_zero_or_one hK v with rfl | rfl <;>
      rcases card_two_eq_zero_or_one hK w with rfl | rfl <;> grind [CharTwo.two_eq_zero]
  have hcardL : Nat.card L = 8 := by rw [card_extension_eq_cube hfin, hK]; norm_num
  refine eq_of_degree_lt_card_of_forall_eval_eq
    (by simpa [hcardL] using degree_associatedReducedPoly_lt (K := K) 2 8 (by decide) ω _)
    (by simpa [hcardL] using degree_associatedReducedPoly_lt (K := K) 2 8 (by decide) ω _) ?_
  intro t
  obtain ⟨⟨x, y, z⟩, rfl⟩ := (powerBasisThreeEquiv hfin ω hli).surjective t
  have hev4 := associatedReducedPoly_eval (K := K) (Nat.card K) ω class4Coeffs
    (powerBasisThreeEquiv hfin ω hli (x, y, z))
  have hev1 := associatedReducedPoly_eval (K := K) (Nat.card K) ω class1Coeffs
    (powerBasisThreeEquiv hfin ω hli (x, y, z))
  rw [associatedUnivarPoly_eval_basis hfin hli class4Coeffs x y z, hK, hcardL] at hev4
  rw [associatedUnivarPoly_eval_basis hfin hli class1Coeffs x y z, hK, hcardL] at hev1
  rw [hev4, hev1]
  simp only [rotatableTriple_apply, hcomp]

/-- Boundary behavior at $m = 1$ ($K = \mathbb{F}_2$, $L = \mathbb{F}_8$): `associatedReducedPoly`
of Class 1 has exact support cardinality $6$ for every basis $\{1, \omega, \omega^2\}$. -/
theorem card_support_class1_card_two {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3) (hK : Nat.card K = 2)
    {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class1Coeffs).support.card = 6 := by
  obtain ⟨hω0, h1ω, hω12, h112⟩ := card_two_basis_nonzero_coeffs hfin hK hli
  rw [hK, show Nat.card L = 8 by rw [card_extension_eq_cube hfin, hK]; norm_num]
  rcases card_two_root_dichotomy hfin hK hli with hr1 | hr2
  · have hpoly : associatedReducedPoly (K := K) 2 8 ω class1Coeffs =
        C (1 + ω + ω ^ 2) * X + C (1 + ω + ω ^ 2) * X ^ 2 + C (ω + ω ^ 2) * X ^ 3 +
          C ω * X ^ 4 + C ω * X ^ 5 + C (1 + ω) * X ^ 6 := by
      refine card_two_eval_eq_of_cubicTemplate hfin hK hli class1Coeffs _
        (degree_six_poly_lt_eight _ _ _ _ _ _) fun x y z ↦ ?_
      rw [card_two_class1_lhs_eq hK ω x y z]
      have hw3 : ω ^ 3 = 1 + ω := by
        rw [← CharTwo.add_eq_zero]; calc ω ^ 3 + (1 + ω) = 1 + ω + ω ^ 3 := by ring
          _ = 0 := hr1
      have hw4 : ω ^ 4 = ω + ω ^ 2 := by
        calc ω ^ 4 = ω * ω ^ 3 := by ring
          _ = ω * (1 + ω) := by rw [hw3]
          _ = ω + ω ^ 2 := by ring
      have hw5 : ω ^ 5 = 1 + ω + ω ^ 2 := by
        calc ω ^ 5 = ω * ω ^ 4 := by ring
          _ = ω * (ω + ω ^ 2) := by rw [hw4]
          _ = ω ^ 2 + ω ^ 3 := by ring
          _ = ω ^ 2 + (1 + ω) := by rw [hw3]
          _ = 1 + ω + ω ^ 2 := by ring
      have hw6 : ω ^ 6 = 1 + ω ^ 2 := by
        calc ω ^ 6 = (ω ^ 3) ^ 2 := by ring
          _ = (1 + ω) ^ 2 := by rw [hw3]
          _ = 1 + ω ^ 2 := by grind [CharTwo.two_eq_zero]
      have hw7 : ω ^ 7 = 1 := by
        calc ω ^ 7 = ω * ω ^ 6 := by ring
          _ = ω * (1 + ω ^ 2) := by rw [hw6]
          _ = ω + ω ^ 3 := by ring
          _ = ω + (1 + ω) := by rw [hw3]
          _ = 1 := by grind [CharTwo.two_eq_zero]
      have hw8 : ω ^ 8 = ω := by rw [show ω ^ 8 = ω ^ 7 * ω by ring, hw7, one_mul]
      have hw9 : ω ^ 9 = ω ^ 2 := by rw [show ω ^ 9 = ω ^ 7 * ω ^ 2 by ring, hw7, one_mul]
      have hw10 : ω ^ 10 = 1 + ω := by rw [show ω ^ 10 = ω ^ 7 * ω ^ 3 by ring, hw7, one_mul, hw3]
      have hw11 : ω ^ 11 = ω + ω ^ 2 := by
        rw [show ω ^ 11 = ω ^ 7 * ω ^ 4 by ring, hw7, one_mul, hw4]
      have hw12 : ω ^ 12 = 1 + ω + ω ^ 2 := by
        rw [show ω ^ 12 = ω ^ 7 * ω ^ 5 by ring, hw7, one_mul, hw5]
      have hw13 : ω ^ 13 = 1 + ω ^ 2 := by
        rw [show ω ^ 13 = ω ^ 7 * ω ^ 6 by ring, hw7, one_mul, hw6]
      rcases card_two_eq_zero_or_one hK x with rfl | rfl <;>
        rcases card_two_eq_zero_or_one hK y with rfl | rfl <;>
        rcases card_two_eq_zero_or_one hK z with rfl | rfl <;>
        simp only [map_zero, map_one, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      all_goals ring_nf
      all_goals try simp only [hw13, hw12, hw11, hw10, hw9, hw8, hw7, hw6, hw5, hw4, hw3]
      all_goals grind [CharTwo.two_eq_zero]
    rw [hpoly]
    exact card_support_six_poly_of_coeffs h112 h112 hω12 hω0 hω0 h1ω
  · have hpoly : associatedReducedPoly (K := K) 2 8 ω class1Coeffs =
        C ω * X + C (ω + ω ^ 2) * X ^ 2 + C (ω + ω ^ 2) * X ^ 3 +
          C (ω + ω ^ 2) * X ^ 4 + C (1 + ω) * X ^ 5 + C ω * X ^ 6 := by
      refine card_two_eval_eq_of_cubicTemplate hfin hK hli class1Coeffs _
        (degree_six_poly_lt_eight _ _ _ _ _ _) fun x y z ↦ ?_
      rw [card_two_class1_lhs_eq hK ω x y z]
      have hw3 : ω ^ 3 = 1 + ω ^ 2 := by
        rw [← CharTwo.add_eq_zero]; calc ω ^ 3 + (1 + ω ^ 2) = 1 + ω ^ 2 + ω ^ 3 := by ring
          _ = 0 := hr2
      have hw4 : ω ^ 4 = 1 + ω + ω ^ 2 := by
        calc ω ^ 4 = ω * ω ^ 3 := by ring
          _ = ω * (1 + ω ^ 2) := by rw [hw3]
          _ = ω + ω ^ 3 := by ring
          _ = ω + (1 + ω ^ 2) := by rw [hw3]
          _ = 1 + ω + ω ^ 2 := by ring
      have hw5 : ω ^ 5 = 1 + ω := by
        calc ω ^ 5 = ω * ω ^ 4 := by ring
          _ = ω * (1 + ω + ω ^ 2) := by rw [hw4]
          _ = ω + ω ^ 2 + ω ^ 3 := by ring
          _ = ω + ω ^ 2 + (1 + ω ^ 2) := by rw [hw3]
          _ = 1 + ω := by grind [CharTwo.two_eq_zero]
      have hw6 : ω ^ 6 = ω + ω ^ 2 := by
        calc ω ^ 6 = (ω ^ 3) ^ 2 := by ring
          _ = (1 + ω ^ 2) ^ 2 := by rw [hw3]
          _ = 1 + ω ^ 4 := by grind [CharTwo.two_eq_zero]
          _ = 1 + (1 + ω + ω ^ 2) := by rw [hw4]
          _ = ω + ω ^ 2 := by grind [CharTwo.two_eq_zero]
      have hw7 : ω ^ 7 = 1 := by
        calc ω ^ 7 = ω * ω ^ 6 := by ring
          _ = ω * (ω + ω ^ 2) := by rw [hw6]
          _ = ω ^ 2 + ω ^ 3 := by ring
          _ = ω ^ 2 + (1 + ω ^ 2) := by rw [hw3]
          _ = 1 := by grind [CharTwo.two_eq_zero]
      have hw8 : ω ^ 8 = ω := by rw [show ω ^ 8 = ω ^ 7 * ω by ring, hw7, one_mul]
      have hw9 : ω ^ 9 = ω ^ 2 := by rw [show ω ^ 9 = ω ^ 7 * ω ^ 2 by ring, hw7, one_mul]
      have hw10 : ω ^ 10 = 1 + ω ^ 2 := by
        rw [show ω ^ 10 = ω ^ 7 * ω ^ 3 by ring, hw7, one_mul, hw3]
      have hw11 : ω ^ 11 = 1 + ω + ω ^ 2 := by
        rw [show ω ^ 11 = ω ^ 7 * ω ^ 4 by ring, hw7, one_mul, hw4]
      have hw12 : ω ^ 12 = 1 + ω := by rw [show ω ^ 12 = ω ^ 7 * ω ^ 5 by ring, hw7, one_mul, hw5]
      have hw13 : ω ^ 13 = ω + ω ^ 2 := by
        rw [show ω ^ 13 = ω ^ 7 * ω ^ 6 by ring, hw7, one_mul, hw6]
      rcases card_two_eq_zero_or_one hK x with rfl | rfl <;>
        rcases card_two_eq_zero_or_one hK y with rfl | rfl <;>
        rcases card_two_eq_zero_or_one hK z with rfl | rfl <;>
        simp only [map_zero, map_one, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      all_goals ring_nf
      all_goals try simp only [hw13, hw12, hw11, hw10, hw9, hw8, hw7, hw6, hw5, hw4, hw3]
      all_goals grind [CharTwo.two_eq_zero]
    rw [hpoly]
    exact card_support_six_poly_of_coeffs hω0 hω12 hω12 hω12 h1ω hω0

/-- Boundary behavior at $m = 1$ ($K = \mathbb{F}_2$, $L = \mathbb{F}_8$): `associatedReducedPoly`
of Class 4 has exact support cardinality $6$ for every basis $\{1, \omega, \omega^2\}$. -/
theorem card_support_class4_card_two {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3) (hK : Nat.card K = 2)
    {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class4Coeffs).support.card = 6 := by
  have h6 := card_support_class1_card_two hfin hK hli
  rw [hK, show Nat.card L = 8 by rw [card_extension_eq_cube hfin, hK]; norm_num] at h6 ⊢
  rw [card_two_class4_eq_class1 hfin hK hli]
  exact h6

/-- Even at $m = 1$ ($|K| = 2$, $|L| = 8$), `associatedReducedPoly` of Class 1 has $6$ terms and is
not QM-equivalent (nor QM-equivalent mod $X^8 - X$) to any polynomial with at most $3$ terms. -/
theorem not_isQMEquivalent_atMostTrinomial_class1_card_two {K L : Type*} [Field K] [Finite K]
    [Field L] [Finite L] [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3)
    (hK : Nat.card K = 2) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) {G : L[X]}
    (hG : IsAtMostTrinomial G) :
    ¬ IsQMEquivalent (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class1Coeffs) G ∧
      ¬ IsQMEquivalentMod
        (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class1Coeffs) G := by
  have h4 :
      4 ≤ (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class1Coeffs).support.card :=
    by rw [card_support_class1_card_two hfin hK hli]; decide
  exact ⟨not_isQMEquivalent_of_four_le_of_isAtMostTrinomial h4 hG,
    not_isQMEquivalentMod_of_four_le_of_isAtMostTrinomial
      (natDegree_associatedReducedPoly_lt (Nat.card K) (Nat.card L)
        (one_lt_natCard_of_finrank_three hfin) ω class1Coeffs) h4 hG⟩

/-- Even at $m = 1$ ($|K| = 2$, $|L| = 8$), `associatedReducedPoly` of Class 4 has $6$ terms and is
not QM-equivalent (nor QM-equivalent mod $X^8 - X$) to any polynomial with at most $3$ terms. -/
theorem not_isQMEquivalent_atMostTrinomial_class4_card_two {K L : Type*} [Field K] [Finite K]
    [Field L] [Finite L] [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3)
    (hK : Nat.card K = 2) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) {G : L[X]}
    (hG : IsAtMostTrinomial G) :
    ¬ IsQMEquivalent (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class4Coeffs) G ∧
      ¬ IsQMEquivalentMod
        (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class4Coeffs) G := by
  have h4 :
      4 ≤ (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class4Coeffs).support.card :=
    by rw [card_support_class4_card_two hfin hK hli]; decide
  exact ⟨not_isQMEquivalent_of_four_le_of_isAtMostTrinomial h4 hG,
    not_isQMEquivalentMod_of_four_le_of_isAtMostTrinomial
      (natDegree_associatedReducedPoly_lt (Nat.card K) (Nat.card L)
        (one_lt_natCard_of_finrank_three hfin) ω class4Coeffs) h4 hG⟩

/-- The printed $8$-term polynomial from Example 1 of Section 3:
$F'(x) = \omega^{31} x^{12} + \omega^{213} x^{10} + \omega^{104} x^9 + \omega^{320} x^8 +
\omega^{487} x^6 + \omega^{240} x^5 + \omega^{238} x^4 + \omega^{435} x^3$. -/
noncomputable def example1PrintedPoly {L : Type*} [CommRing L] (ω : L) : L[X] :=
  C (ω ^ 31) * X ^ 12 + C (ω ^ 213) * X ^ 10 + C (ω ^ 104) * X ^ 9 + C (ω ^ 320) * X ^ 8 +
    C (ω ^ 487) * X ^ 6 + C (ω ^ 240) * X ^ 5 + C (ω ^ 238) * X ^ 4 + C (ω ^ 435) * X ^ 3

/-- Definitional unfolding of `example1PrintedPoly`. -/
theorem example1PrintedPoly_def {L : Type*} [CommRing L] (ω : L) :
    example1PrintedPoly ω =
      C (ω ^ 31) * X ^ 12 + C (ω ^ 213) * X ^ 10 + C (ω ^ 104) * X ^ 9 + C (ω ^ 320) * X ^ 8 +
        C (ω ^ 487) * X ^ 6 + C (ω ^ 240) * X ^ 5 + C (ω ^ 238) * X ^ 4 + C (ω ^ 435) * X ^ 3 :=
  by rfl

/-- Over any cubic extension $L / K$ with $|K| = 8$ ($|L| = 512$), `example1PrintedPoly ω` differs
functionally from the true associated permutation polynomial of Class 3. -/
theorem exists_eval_example1PrintedPoly_ne_associatedReducedPoly {K L : Type*} [Field K] [Finite K]
    [Field L] [Finite L] [Algebra K L] [CharP L 2] (hfin : Module.finrank K L = 3)
    (hK : Nat.card K = 8) {ω : L} (hli : LinearIndependent K ![1, ω, ω ^ 2]) :
    ∃ t : L, (example1PrintedPoly ω).eval t ≠
      (associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class3Coeffs).eval t := by
  classical
  have hωq : ω ^ Nat.card K ≠ ω := (linearIndependent_one_sq_iff_pow_natCard_ne hfin ω).mp hli
  have hω0 : ω ≠ 0 := fun h ↦ hωq (by rw [h, zero_pow (Nat.card_pos.ne')])
  set P := example1PrintedPoly ω
  set Q := associatedReducedPoly (K := K) (Nat.card K) (Nat.card L) ω class3Coeffs
  have hP12 : P.coeff 12 = ω ^ 31 := by
    simp only [P, example1PrintedPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hQ12 : Q.coeff 12 = 0 := by
    by_contra hne
    have hmem : 12 ∈ Q.support := Polynomial.mem_support_iff.mpr hne
    obtain ⟨i, j, hij⟩ := mem_support_associatedReducedPoly_imp hfin (by omega) ω class3Coeffs hmem
    rw [hK] at hij
    fin_cases i <;> fin_cases j <;> (simp only [univarExp_apply] at hij; norm_num at hij)
  have hPQ_ne : P - Q ≠ 0 := fun h ↦ pow_ne_zero 31 hω0 <| by
    have := congrArg (fun R : L[X] ↦ R.coeff 12) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_zero, hP12, hQ12, sub_zero] at this
    exact this
  have hcardL : Nat.card L = 512 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hfin, hK]; norm_num
  have hP_deg : P.natDegree ≤ 12 := by
    refine Polynomial.natDegree_le_of_degree_le ?_
    repeat' apply le_trans (Polynomial.degree_add_le _ _) (max_le _ _)
    all_goals exact (Polynomial.degree_C_mul_X_pow_le _ _).trans (by norm_num)
  have hQ_deg : Q.natDegree < 512 :=
    hcardL ▸ natDegree_associatedReducedPoly_lt (Nat.card K) (Nat.card L)
      (one_lt_natCard_of_finrank_three hfin) ω class3Coeffs
  have hdeg_lt : (P - Q).natDegree < 512 := by
    have h1 : (P - Q).natDegree ≤ max P.natDegree Q.natDegree := Polynomial.natDegree_sub_le P Q
    omega
  let _ : Fintype L := Fintype.ofFinite L
  have hlt : (P - Q).roots.toFinset.card < (Finset.univ : Finset L).card := by
    calc (P - Q).roots.toFinset.card ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P - Q).natDegree := Polynomial.card_roots' _
      _ < 512 := hdeg_lt
      _ = (Finset.univ : Finset L).card := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcardL]
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, fun heq ↦ ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPQ_ne).mpr ?_))⟩
  simp [Polynomial.IsRoot, heq]

/-- Specialization of `exists_eval_example1PrintedPoly_ne_associatedReducedPoly` to the canonical
subfield $\mathbb{F}_{2^3}$ of `GaloisField 2 9`. -/
theorem exists_eval_example1PrintedPoly_ne_galoisField_two_nine {ω : GaloisField 2 9}
    (hli : LinearIndependent
      (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 9) 3) ![1, ω, ω ^ 2]) :
    let K := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 9) 3
    ∃ t : GaloisField 2 9, (example1PrintedPoly ω).eval t ≠
      (associatedReducedPoly (K := K) (Nat.card K)
        (Nat.card (GaloisField 2 9)) ω class3Coeffs).eval t := by
  obtain ⟨hfin, _, _⟩ := frobeniusPow_galoisField_params (by decide : Odd 3) le_rfl
  have hK : Nat.card (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 9) 3) = 8 := by
    have hfinK : Module.finrank (ZMod 2)
        (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 9) 3) = 3 :=
      IntermediateField.finrank_frobeniusPow_of_dvd
        (by rw [GaloisField.finrank 2 (by decide)]; decide)
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod 2, hfinK]
    decide
  exact exists_eval_example1PrintedPoly_ne_associatedReducedPoly hfin hK hli

/-- Repaired qualitative conclusion of Example 1 on `GaloisField 2 9`: for every $\mathbb{F}_{2^3}$
power basis $\{1, \omega, \omega^2\}$ of $\mathbb{F}_{2^9}$, the true associated reduced polynomial
of Class 3 is a permutation polynomial of $\mathbb{F}_{2^9}$ with at least $4$ nonzero terms, and is
neither QM-equivalent nor QM-equivalent modulo $X^{512} - X$ to any trinomial over
$\mathbb{F}_{2^9}$. -/
theorem example1_repaired_galoisField_two_nine {ω : GaloisField 2 9}
    (hli : LinearIndependent
      (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 9) 3) ![1, ω, ω ^ 2]) :
    let K := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 9) 3
    let P := associatedReducedPoly (K := K) (Nat.card K) (Nat.card (GaloisField 2 9)) ω class3Coeffs
    P.IsPermutation ∧ 4 ≤ P.support.card ∧
      ∀ G : (GaloisField 2 9)[X], IsTrinomial G →
        ¬ IsQMEquivalent P G ∧ ¬ IsQMEquivalentMod P G := by
  obtain ⟨hfin, hmK, hq⟩ := frobeniusPow_galoisField_params (by decide : Odd 3) le_rfl
  exact ⟨isPermutation_associatedReducedPoly_class3 hfin hmK hli,
    four_le_card_support_class3 hfin hmK hq hli,
    fun _ hG ↦ not_isQMEquivalent_trinomial_class3 hfin hmK hq hli hG⟩

end BoundaryAndExample

end Papers.arxiv_2401_17094
