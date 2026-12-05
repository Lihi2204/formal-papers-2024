module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Polynomial Divided Difference
   Operators Satisfying the Braid Relations", arXiv:2404.19395,
   https://arxiv.org/abs/2404.19395, DOI: https://doi.org/10.1007/s10801-026-01552-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19395.NonDegenerate
public import Papers.arxiv_2404_19395.VanishingQ0
public import Papers.arxiv_2404_19395.HeckeAndProduct
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Same-Index and Cross-Index Commutativity (`SameIndexCommuting`)

This module formalizes the same-index and cross-index commutativity results from Section
`\ref{HecandCom}` of *Polynomial Divided Difference Operators Satisfying the Braid Relations*
(`arXiv:2404.19395`), verified under standard Lean axioms:
1. Extended Case (1), Strict Case (2) (rows 3 and 4), and `IsMainOp` (`main.tex`, Section
   `\ref{HecandCom}`), their equivalence with `NonDegMainSpec`, automatic non-degeneracy,
   scalar closure, and explicit `opQ0`, `opR0`, and `divDiff2` formulas.
2. Complete classification of commuting same-index pairs from `IsMainOp` (`\ref{sameindex}`),
   with the repaired `(b - e) * X 1` term in Case (2).
3. Translations, invertibility in Case (2), symmetry of `opQ0`, and characteristic-2 vs
   non-characteristic-2 specializations (`main.tex` Remark after `\ref{sameindex}`).
4. Extended Case (1) factor translations, commutation with factored operators
   `φ ∂(ψ ·)` (`divDiff2 (φ * ψ) = C μ ≠ 0`), and sharp commutation characterizations with
   `opT = 0` operators in all characteristics (`main.tex` Remark after translations).
5. Adjacent-index commutation forcing vanishing `opQ0`, and rigidity of commuting families for
   `n ≥ 4` when all `opQ0 (hπ i) ≠ 0` (`main.tex` final remark).

## Main declarations

* `Papers.arxiv_2404_19395.IsExtendedCase1Op`, `Papers.arxiv_2404_19395.IsStrictCase2Row3Op`,
  `Papers.arxiv_2404_19395.IsStrictCase2Row4Op`, `Papers.arxiv_2404_19395.IsMainOp`.
* `Papers.arxiv_2404_19395.isMainOp_of_nonDegMainSpec`,
  `Papers.arxiv_2404_19395.isNonDegenerateOp_of_isMainOp`,
  `Papers.arxiv_2404_19395.isMainOp_smul`.
* `Papers.arxiv_2404_19395.sameindex`, `Papers.arxiv_2404_19395.sameindex_translations`,
  `Papers.arxiv_2404_19395.sameindex_case2_inv`,
  `Papers.arxiv_2404_19395.isExtendedCase1Op_isSymmetric_opQ0_iff`,
  `Papers.arxiv_2404_19395.sameindex_case1_hecke_params_iff_of_two_ne_zero`,
  `Papers.arxiv_2404_19395.sameindex_charTwo_iff`.
* `Papers.arxiv_2404_19395.extCase1_sub_const_eq`,
  `Papers.arxiv_2404_19395.commute_extCase1_factorOp_iff`,
  `Papers.arxiv_2404_19395.commute_main_degenT_iff`,
  `Papers.arxiv_2404_19395.not_commute_main_degenT_of_two_ne_zero`,
  `Papers.arxiv_2404_19395.commute_extCase1_degenT_charTwo_iff`,
  `Papers.arxiv_2404_19395.commute_strictCase2Row3_degenT_charTwo_iff`,
  `Papers.arxiv_2404_19395.commute_strictCase2Row4_degenT_charTwo_iff`,
  `Papers.arxiv_2404_19395.commute_strictCase2_degenT_charTwo_iff`.
* `Papers.arxiv_2404_19395.opQ0_eq_zero_or_of_commute_adj`,
  `Papers.arxiv_2404_19395.exists_scalar_family_of_commute_of_ngeq4_of_forall_opQ0_ne_zero`.

## Source correspondence (`main.tex`, Section `\ref{HecandCom}`)

* Extended Case (1), Strict Case (2), and Proposition `\ref{sameindex}`: `IsExtendedCase1Op`,
  `IsStrictCase2Row3Op`, `IsStrictCase2Row4Op`, `IsMainOp`, `sameindex`.
* Remark following `\ref{sameindex}`: `sameindex_translations`, `sameindex_case2_inv`,
  `isExtendedCase1Op_isSymmetric_opQ0_iff`, `sameindex_case1_hecke_params_iff_of_two_ne_zero`,
  `sameindex_charTwo_iff`.
* Factored and `T = 0` commutation remark: `extCase1_sub_const_eq`,
  `commute_extCase1_factorOp_iff`, `commute_main_degenT_iff`,
  `not_commute_main_degenT_of_two_ne_zero`, `commute_extCase1_degenT_charTwo_iff`,
  `commute_strictCase2_degenT_charTwo_iff`.
* Adjacent commutation & non-degenerate family remark: `opQ0_eq_zero_or_of_commute_adj`,
  `exists_scalar_family_of_commute_of_ngeq4_of_forall_opQ0_ne_zero`.

## Formalization Notes

* In Proposition `\ref{sameindex}`, Case (2), the source prints `(c+e)x + (b-e)x` in place of
  `(c+e)x + (b-e)y`. `sameindex` formalizes the corrected `(b - e) * X 1` form.
* In the remark after `\ref{sameindex}`, the source writes `\partial Q_0 = b - c - 2e` instead
  of `c - b + 2e` and omits the characteristic 2 exception in the discussion of `T = 0`
  commutativity. `commute_extCase1_factorOp_iff`, `not_commute_main_degenT_of_two_ne_zero`,
  `commute_extCase1_degenT_charTwo_iff`, and `commute_strictCase2_degenT_charTwo_iff` establish
  the exact formulas across all characteristics.
-/

public section

namespace Papers.arxiv_2404_19395

open MvPolynomial TauCeti.BraidGroup

/-! ### 1. Extended Case (1), Strict Case (2), and `IsMainOp` -/

section MainOp

variable {n : ℕ} {R K : Type*}

/-- Extended Case (1) predicate from Section `\ref{HecandCom}`: third canonical form of Case (1)
with unrestricted parameter `e : R` (absorbing rows 1 and 2 of Case (2)). -/
def IsExtendedCase1Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (a b c d e : R) : Prop :=
  (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧
    opPSup hπ = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d ∧
    opQSub hπ = C e * X 0 ∧ opRPlus hπ = 0

/-- Definitional unfolding of `IsExtendedCase1Op`. -/
lemma isExtendedCase1Op_def [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (a b c d e : R) :
    IsExtendedCase1Op hπ a b c d e ↔
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧
        opPSup hπ = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d ∧
        opQSub hπ = C e * X 0 ∧ opRPlus hπ = 0 := Iff.rfl

/-- `IsExtendedCase1Op` characterization. -/
@[simp] theorem isExtendedCase1Op_iff [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (a b c d e : R) :
    IsExtendedCase1Op hπ a b c d e ↔
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧ a * d = b * c ∧
        opPSup hπ = C a * X 0 * X 1 + C (b - e) * X 0 + C c * X 1 + C d ∧
        opQSub hπ = C e * X 0 ∧ opRPlus hπ = 0 := Iff.rfl

/-- Strict Case (2) Row 3 (`y`-quadratic `opQ0`, `a ≠ 0`) from Section `\ref{HecandCom}`. -/
def IsStrictCase2Row3Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (a b c d : R) : Prop :=
  a ≠ 0 ∧ a * d = b * c ∧
    opPSup hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C c * X 1 + C d ∧
    opQSub hπ = C (-c) * X 0 ∧ opRPlus hπ = C (-a) * X 0

/-- Definitional unfolding of `IsStrictCase2Row3Op`. -/
lemma isStrictCase2Row3Op_def [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (a b c d : R) :
    IsStrictCase2Row3Op hπ a b c d ↔
      a ≠ 0 ∧ a * d = b * c ∧
        opPSup hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C c * X 1 + C d ∧
        opQSub hπ = C (-c) * X 0 ∧ opRPlus hπ = C (-a) * X 0 := Iff.rfl

/-- `IsStrictCase2Row3Op` characterization. -/
@[simp] theorem isStrictCase2Row3Op_iff [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (a b c d : R) :
    IsStrictCase2Row3Op hπ a b c d ↔
      a ≠ 0 ∧ a * d = b * c ∧
        opPSup hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C c * X 1 + C d ∧
        opQSub hπ = C (-c) * X 0 ∧ opRPlus hπ = C (-a) * X 0 := Iff.rfl

/-- Strict Case (2) Row 4 (`x`-quadratic `opQ0`, `a ≠ 0`) from Section `\ref{HecandCom}`. -/
def IsStrictCase2Row4Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (a b c d : R) : Prop :=
  a ≠ 0 ∧ a * d = b * c ∧
    opPSup hπ = C c * X 1 + C d ∧
    opQSub hπ = C a * X 0 ^ 2 + C b * X 0 ∧ opRPlus hπ = C (-a) * X 0

/-- Definitional unfolding of `IsStrictCase2Row4Op`. -/
lemma isStrictCase2Row4Op_def [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (a b c d : R) :
    IsStrictCase2Row4Op hπ a b c d ↔
      a ≠ 0 ∧ a * d = b * c ∧
        opPSup hπ = C c * X 1 + C d ∧
        opQSub hπ = C a * X 0 ^ 2 + C b * X 0 ∧ opRPlus hπ = C (-a) * X 0 := Iff.rfl

/-- `IsStrictCase2Row4Op` characterization. -/
@[simp] theorem isStrictCase2Row4Op_iff [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (a b c d : R) :
    IsStrictCase2Row4Op hπ a b c d ↔
      a ≠ 0 ∧ a * d = b * c ∧
        opPSup hπ = C c * X 1 + C d ∧
        opQSub hπ = C a * X 0 ^ 2 + C b * X 0 ∧ opRPlus hπ = C (-a) * X 0 := Iff.rfl

/-- Predicate capturing every operator occurring in Theorem `\ref{main}` and Remark
`\ref{otherforms}`, partitioned into Extended Case (1) and Strict Case (2) rows 3 and 4. -/
def IsMainOp [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) : Prop :=
  (∃ a b c d e, IsExtendedCase1Op hπ a b c d e) ∨
    (∃ a b c d, IsStrictCase2Row3Op hπ a b c d) ∨
    (∃ a b c d, IsStrictCase2Row4Op hπ a b c d)

/-- Definitional unfolding of `IsMainOp`. -/
lemma isMainOp_def [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    IsMainOp hπ ↔
      (∃ a b c d e, IsExtendedCase1Op hπ a b c d e) ∨
        (∃ a b c d, IsStrictCase2Row3Op hπ a b c d) ∨
        (∃ a b c d, IsStrictCase2Row4Op hπ a b c d) := Iff.rfl

/-- `IsMainOp` characterization. -/
@[simp] theorem isMainOp_iff [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    IsMainOp hπ ↔
      (∃ a b c d e, IsExtendedCase1Op hπ a b c d e) ∨
        (∃ a b c d, IsStrictCase2Row3Op hπ a b c d) ∨
        (∃ a b c d, IsStrictCase2Row4Op hπ a b c d) := Iff.rfl

/-- Every operator `π i` in a `NonDegMainSpec` family satisfies `IsMainOp`. -/
theorem isMainOp_of_nonDegMainSpec [CommRing R]
    {π : Fin (n - 1) → Module.End R (MvPolynomial (Fin n) R)}
    {hπ : ∀ i, IsPolDivDiffOp i (π i)} (hspec : NonDegMainSpec hπ) (i : Fin (n - 1)) :
    IsMainOp (hπ i) := by
  rcases (nonDegMainSpec_iff hπ).mp hspec with
    ⟨a, b, c, d, e, hne, hadbc, _, _, hall⟩ | ⟨a, b, c, d, hne, hadbc, hall⟩
  · obtain ⟨hPS, hQS, hRP⟩ := hall i
    exact Or.inl ⟨a, b, c, d, e, hne, hadbc, hPS, hQS, hRP⟩
  · rcases (isCase2ThirdForm_iff a b c d _ _ _).mp (hall i) with
      ⟨hPS, hQS, hRP⟩ | ⟨hPS, hQS, hRP⟩ | ⟨hPS, hQS, hRP⟩ | ⟨hPS, hQS, hRP⟩
    · exact Or.inl ⟨a, b, c, d, 0, hne, hadbc, by simpa using hPS, by simpa using hQS, hRP⟩
    · exact Or.inl ⟨a, b, c, d, b - c, hne, hadbc,
        by rw [sub_sub_cancel]; exact hPS, hQS, hRP⟩
    · by_cases ha : a = 0
      · exact Or.inl ⟨0, b, c, d, -c, ha ▸ hne, by simpa [ha] using hadbc,
          by rw [hPS, ha]; simp only [map_zero, zero_mul, zero_add, sub_neg_eq_add],
          hQS, by rw [hRP, ha, neg_zero, map_zero, zero_mul]⟩
      · exact Or.inr (Or.inl ⟨a, b, c, d, ha, hadbc, hPS, hQS, hRP⟩)
    · by_cases ha : a = 0
      · exact Or.inl ⟨0, b, c, d, b, ha ▸ hne, by simpa [ha] using hadbc,
          by rw [hPS]; simp only [map_zero, zero_mul, sub_self, zero_add],
          by rw [hQS, ha, map_zero, zero_mul, zero_add],
          by rw [hRP, ha, neg_zero, map_zero, zero_mul]⟩
      · exact Or.inr (Or.inr ⟨a, b, c, d, ha, hadbc, hPS, hQS, hRP⟩)

/-- Every `IsMainOp` operator over a field `K` is automatically non-degenerate (in particular,
nonzero). -/
theorem isNonDegenerateOp_of_isMainOp [Field K] {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π)
    (hm : IsMainOp hπ) : IsNonDegenerateOp hπ := by
  rcases hm with ⟨a, b, c, d, e, hne, hadbc, hPS, hQS, hRP⟩ |
      ⟨a, b, c, d, ha, hadbc, hPS, hQS, hRP⟩ |
      ⟨a, b, c, d, ha, hadbc, hPS, hQS, hRP⟩
  · by_cases he0 : e = 0
    · refine isNonDegenerateOp_of_case2 hπ hne hadbc
        ((isCase2ThirdForm_iff _ _ _ _ _ _ _).mpr (Or.inl ⟨?_, ?_, hRP⟩))
      · rw [hPS, he0, sub_zero]
      · rw [hQS, he0, map_zero, zero_mul]
    · by_cases hebc : e = b - c
      · refine isNonDegenerateOp_of_case2 hπ hne hadbc
          ((isCase2ThirdForm_iff _ _ _ _ _ _ _).mpr (Or.inr (Or.inl ⟨?_, ?_, hRP⟩)))
        · rw [hPS, hebc, sub_sub_cancel]
        · rw [hQS, hebc]
      · exact isNonDegenerateOp_of_case1 hπ hne hadbc he0 hebc hPS hQS hRP
  · exact isNonDegenerateOp_of_case2 hπ (Or.inl ha) hadbc
      ((isCase2ThirdForm_iff _ _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨hPS, hQS, hRP⟩))))
  · exact isNonDegenerateOp_of_case2 hπ (Or.inl ha) hadbc
      ((isCase2ThirdForm_iff _ _ _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨hPS, hQS, hRP⟩))))

/-- Any `IsMainOp` operator over a field `K` is nonzero. -/
theorem ne_zero_of_isMainOp [Field K] {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π)
    (hm : IsMainOp hπ) : π ≠ 0 := fun h0 ↦ by
  have hnd := isNonDegenerateOp_of_isMainOp hπ hm
  exact ((isNonDegenerateOp_iff hπ).mp hnd).1
    ((opQ0_eq_zero_and_opT_eq_zero_iff_eq_zero hπ).mpr h0).1

private lemma pairEmbed_C_eq_sm [CommSemiring R] (i : Fin (n - 1)) (c : R) :
    pairEmbed i (C c : MvPolynomial (Fin 2) R) = C c := by
  rw [pairEmbed_def, rename_C]

private lemma smul_polDivDiffMap [CommRing R] (c : R) (i : Fin (n - 1))
    (P Q R₀ S : MvPolynomial (Fin 2) R) :
    c • polDivDiffMap i P Q R₀ S =
      polDivDiffMap i (C c * P) (C c * Q) (C c * R₀) (C c * S) := by
  have hC (x : MvPolynomial (Fin 2) R) :
      pairEmbed i (C c * x) = c • pairEmbed i x := by
    rw [map_mul, pairEmbed_C_eq_sm, smul_eq_C_mul]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.smul_apply, polDivDiffMap_apply, hC, smul_mul_assoc, map_smul, smul_add]

private lemma smul_polDivDiffMap_firstForm [CommRing R] (c : R) (i : Fin (n - 1))
    (Q₀ R₀ : MvPolynomial (Fin 2) R) :
    c • polDivDiffMap i 0 Q₀ R₀ 0 = polDivDiffMap i 0 (C c * Q₀) (C c * R₀) 0 := by
  rw [smul_polDivDiffMap, mul_zero]

private lemma smul_polDivDiffMap_thirdForm [CommRing R] (c : R) (i : Fin (n - 1))
    (P Q R₀ : MvPolynomial (Fin 2) R) :
    c • polDivDiffMap i P Q R₀ 0 =
      polDivDiffMap i (C c * P) (C c * Q) (C c * R₀) 0 := by
  rw [smul_polDivDiffMap, mul_zero]

private lemma isPolDivDiffOp_smul [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) (c : R) :
    IsPolDivDiffOp i (c • π) := by
  rw [polDivDiffMap_opQ0_opR0 hπ, smul_polDivDiffMap_firstForm]
  exact isPolDivDiffOp_polDivDiffMap i _ _ _ _

private lemma thirdForm_smul [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) (c : R) :
    let hc := isPolDivDiffOp_smul hπ c
    opPSup hc = C c * opPSup hπ ∧ opQSub hc = C c * opQSub hπ ∧ opRPlus hc = C c * opRPlus hπ := by
  intro hc
  have heq : polDivDiffMap i (opPSup hc) (opQSub hc) (opRPlus hc) 0 =
      polDivDiffMap i (C c * opPSup hπ) (C c * opQSub hπ) (C c * opRPlus hπ) 0 := by
    rw [← polDivDiffMap_opThird hc, ← smul_polDivDiffMap_thirdForm, ← polDivDiffMap_opThird hπ]
  exact polDivDiffMap_thirdForm_inj (opQSub_isPos2 hc)
    ((isPos2_iff _).mpr (isPairPos_C_mul c ((isPos2_iff _).mp (opQSub_isPos2 hπ))))
    (opRPlus_isPos2 hc)
    ((isPos2_iff _).mpr (isPairPos_C_mul c ((isPos2_iff _).mp (opRPlus_isPos2 hπ)))) heq

/-- Scalar multiples of an `IsMainOp` operator by a nonzero scalar again satisfy `IsMainOp`. -/
theorem isMainOp_smul [Field K] {i : Fin (n - 1)}
    {π : Module.End K (MvPolynomial (Fin n) K)} (hπ : IsPolDivDiffOp i π)
    (hm : IsMainOp hπ) {c : K} (hc0 : c ≠ 0) :
    ∃ hc : IsPolDivDiffOp i (c • π), IsMainOp hc := by
  refine ⟨isPolDivDiffOp_smul hπ c, ?_⟩
  obtain ⟨hPSs, hQSs, hRPs⟩ := thirdForm_smul hπ c
  rcases hm with ⟨a, b, c', d, e, hne, hadbc, hPS, hQS, hRP⟩ |
      ⟨a, b, c', d, ha, hadbc, hPS, hQS, hRP⟩ |
      ⟨a, b, c', d, ha, hadbc, hPS, hQS, hRP⟩
  · refine Or.inl ⟨c * a, c * b, c * c', c * d, c * e, ?_, by linear_combination c ^ 2 * hadbc,
        by rw [hPSs, hPS]; simp only [map_mul, map_sub]; ring,
        by rw [hQSs, hQS]; simp only [map_mul]; ring, by rw [hRPs, hRP, mul_zero]⟩
    rcases hne with h | h | h | h <;> simp [hc0, h]
  · refine Or.inr (Or.inl ⟨c * a, c * b, c * c', c * d, mul_ne_zero hc0 ha,
        by linear_combination c ^ 2 * hadbc,
        by rw [hPSs, hPS]; simp only [map_mul, map_add]; ring,
        by rw [hQSs, hQS]; simp only [map_mul, map_neg]; ring,
        by rw [hRPs, hRP]; simp only [map_mul, map_neg]; ring⟩)
  · refine Or.inr (Or.inr ⟨c * a, c * b, c * c', c * d, mul_ne_zero hc0 ha,
        by linear_combination c ^ 2 * hadbc,
        by rw [hPSs, hPS]; simp only [map_mul]; ring,
        by rw [hQSs, hQS]; simp only [map_mul]; ring,
        by rw [hRPs, hRP]; simp only [map_mul, map_neg]; ring⟩)

/-- Explicit `opQ0`, `opR0`, `divDiff2 (opQ0)`, and `divDiff2 (opR0)` formulas in
Extended Case (1). -/
theorem isExtendedCase1Op_formulas [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d e : R} (hext : IsExtendedCase1Op hπ a b c d e) :
    opQ0 hπ = C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d ∧
    opR0 hπ = C (b - c - e) ∧
    divDiff2 (opQ0 hπ) = C (c - b + 2 * e) ∧
    divDiff2 (opR0 hπ) = 0 := by
  obtain ⟨_, _, hPS, hQS, hRP⟩ := hext
  obtain ⟨_, _, hQ0, hR0, _⟩ := otherforms_case1 hπ hPS hQS hRP
  refine ⟨hQ0, hR0, ?_, by rw [hR0, divDiff2_C]⟩
  rw [hQ0, divDiff2_eq_iff]
  simp only [map_add, map_mul, map_sub, map_ofNat, swap2_C, swap2_X_zero, swap2_X_one]
  ring

/-- Explicit `opQ0` formula for Extended Case (1). -/
theorem opQ0_of_isExtendedCase1Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d e : R} (hext : IsExtendedCase1Op hπ a b c d e) :
    opQ0 hπ = C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d :=
  (isExtendedCase1Op_formulas hext).1

/-- Explicit `opR0` formula for Extended Case (1). -/
theorem opR0_of_isExtendedCase1Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d e : R} (hext : IsExtendedCase1Op hπ a b c d e) :
    opR0 hπ = C (b - c - e) :=
  (isExtendedCase1Op_formulas hext).2.1

/-- Explicit `divDiff2 (opQ0 hπ)` formula for Extended Case (1). -/
theorem divDiff2_opQ0_of_isExtendedCase1Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d e : R} (hext : IsExtendedCase1Op hπ a b c d e) :
    divDiff2 (opQ0 hπ) = C (c - b + 2 * e) :=
  (isExtendedCase1Op_formulas hext).2.2.1

/-- Vanishing of `divDiff2 (opR0 hπ)` in Extended Case (1). -/
theorem divDiff2_opR0_of_isExtendedCase1Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d e : R} (hext : IsExtendedCase1Op hπ a b c d e) :
    divDiff2 (opR0 hπ) = 0 :=
  (isExtendedCase1Op_formulas hext).2.2.2

/-- Explicit `opQ0`, `opR0`, `divDiff2 (opQ0)`, and `divDiff2 (opR0)` formulas in Strict Case (2)
Row 3 (`y`-quadratic `opQ0`). -/
theorem isStrictCase2Row3Op_formulas [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d : R} (hr3 : IsStrictCase2Row3Op hπ a b c d) :
    opQ0 hπ = C a * X 1 ^ 2 + C (b + c) * X 1 + C d ∧
    opR0 hπ = C a * X 1 + C b ∧
    divDiff2 (opQ0 hπ) = -(C a * (X 0 + X 1) + C (b + c)) ∧
    divDiff2 (opR0 hπ) = C (-a) := by
  obtain ⟨_, _, hPS, hQS, hRP⟩ := hr3
  have hQ0 : opQ0 hπ = C a * X 1 ^ 2 + C (b + c) * X 1 + C d := by
    rw [opQ0_eq hπ (polDivDiffMap_opThird hπ), canonQ0_def, hPS, hQS]
    simp only [map_add, map_mul, map_pow, map_neg, swap2_C, swap2_X_zero, swap2_X_one,
      mul_zero, sub_zero]; ring
  have hR0 : opR0 hπ = C a * X 1 + C b := by
    have hd : divDiff2 (opPSup hπ) = C a * (X 0 + X 1) + C b := by
      rw [divDiff2_eq_iff, hPS]
      simp only [map_add, map_mul, map_pow, swap2_C, swap2_X_zero, swap2_X_one]; ring
    rw [opR0_eq hπ (polDivDiffMap_opThird hπ), canonR0_def, add_zero, hRP, hd, map_neg]; ring
  refine ⟨hQ0, hR0, ?_, ?_⟩
  · rw [hQ0, divDiff2_eq_iff]; simp only [map_add, map_mul, map_pow, swap2_C, swap2_X_one]; ring
  · rw [hR0, divDiff2_eq_iff]; simp only [map_add, map_mul, map_neg, swap2_C, swap2_X_one]; ring

/-- Explicit `opQ0` formula for Strict Case (2) Row 3. -/
theorem opQ0_of_isStrictCase2Row3Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d : R} (hr3 : IsStrictCase2Row3Op hπ a b c d) :
    opQ0 hπ = C a * X 1 ^ 2 + C (b + c) * X 1 + C d :=
  (isStrictCase2Row3Op_formulas hr3).1

/-- Explicit `opR0` formula for Strict Case (2) Row 3. -/
theorem opR0_of_isStrictCase2Row3Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d : R} (hr3 : IsStrictCase2Row3Op hπ a b c d) :
    opR0 hπ = C a * X 1 + C b :=
  (isStrictCase2Row3Op_formulas hr3).2.1

/-- Explicit `divDiff2 (opR0 hπ)` formula for Strict Case (2) Row 3. -/
theorem divDiff2_opR0_of_isStrictCase2Row3Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d : R} (hr3 : IsStrictCase2Row3Op hπ a b c d) :
    divDiff2 (opR0 hπ) = C (-a) :=
  (isStrictCase2Row3Op_formulas hr3).2.2.2

/-- Explicit `opQ0`, `opR0`, `divDiff2 (opQ0)`, and `divDiff2 (opR0)` formulas in Strict Case (2)
Row 4 (`x`-quadratic `opQ0`). -/
theorem isStrictCase2Row4Op_formulas [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d : R} (hr4 : IsStrictCase2Row4Op hπ a b c d) :
    opQ0 hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C d ∧
    opR0 hπ = -(C a * X 0 + C c) ∧
    divDiff2 (opQ0 hπ) = C a * (X 0 + X 1) + C (b + c) ∧
    divDiff2 (opR0 hπ) = C (-a) := by
  obtain ⟨_, _, hPS, hQS, hRP⟩ := hr4
  have hQ0 : opQ0 hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C d := by
    rw [opQ0_eq hπ (polDivDiffMap_opThird hπ), canonQ0_def, hPS, hQS]
    simp only [map_add, map_mul, swap2_C, swap2_X_one, mul_zero, sub_zero]; ring
  have hR0 : opR0 hπ = -(C a * X 0 + C c) := by
    have hd : divDiff2 (opPSup hπ) = C (-c) := by
      rw [divDiff2_eq_iff, hPS]; simp only [map_add, map_mul, map_neg, swap2_C, swap2_X_one]; ring
    rw [opR0_eq hπ (polDivDiffMap_opThird hπ), canonR0_def, add_zero, hRP, hd]
    simp only [map_neg]; ring
  refine ⟨hQ0, hR0, ?_, ?_⟩
  · rw [hQ0, divDiff2_eq_iff]; simp only [map_add, map_mul, map_pow, swap2_C, swap2_X_zero]; ring
  · rw [hR0, divDiff2_eq_iff]
    simp only [map_neg, map_add, map_mul, swap2_C, swap2_X_zero]; ring

/-- Explicit `opQ0` formula for Strict Case (2) Row 4. -/
theorem opQ0_of_isStrictCase2Row4Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d : R} (hr4 : IsStrictCase2Row4Op hπ a b c d) :
    opQ0 hπ = C a * X 0 ^ 2 + C (b + c) * X 0 + C d :=
  (isStrictCase2Row4Op_formulas hr4).1

/-- Explicit `opR0` formula for Strict Case (2) Row 4. -/
theorem opR0_of_isStrictCase2Row4Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d : R} (hr4 : IsStrictCase2Row4Op hπ a b c d) :
    opR0 hπ = -(C a * X 0 + C c) :=
  (isStrictCase2Row4Op_formulas hr4).2.1

/-- Explicit `divDiff2 (opR0 hπ)` formula for Strict Case (2) Row 4. -/
theorem divDiff2_opR0_of_isStrictCase2Row4Op [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d : R} (hr4 : IsStrictCase2Row4Op hπ a b c d) :
    divDiff2 (opR0 hπ) = C (-a) :=
  (isStrictCase2Row4Op_formulas hr4).2.2.2

end MainOp

/-! ### 2. Translations, Invertibility, and Characteristic Remarks -/

section TranslationsAndRemarks

variable {n : ℕ} {R K : Type*}

private lemma smul_sub_const_polDivDiffMap [CommRing R] (i : Fin (n - 1))
    (Q₀ R₀ : MvPolynomial (Fin 2) R) (lam κ : R) :
    lam • (polDivDiffMap i 0 Q₀ R₀ 0 - κ • (1 : Module.End R (MvPolynomial (Fin n) R))) =
      lam • polDivDiffMap i 0 Q₀ (R₀ - C κ) 0 := by
  congr 1
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    polDivDiffMap_apply, map_zero, zero_mul, zero_add, add_zero, map_sub, pairEmbed_C_eq_sm,
    smul_eq_C_mul]
  ring

private lemma commute_sub_const_smul [CommRing R]
    (π : Module.End R (MvPolynomial (Fin n) R)) (κ₁ κ₂ : R) :
    π ∘ₗ (κ₂ • (π - κ₁ • 1)) = (κ₂ • (π - κ₁ • 1)) ∘ₗ π := by
  ext f
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    map_smul, map_sub]

/-- **Remark (after Proposition `\ref{sameindex}`, translations and Case (2) inverse)**:
In Cases (2), (3), and (4) of Proposition `\ref{sameindex}`, `ϖ = lam • (π - (b - c) • 1)`.
Moreover, in Case (2) we have `(lam * (e * (e - b + c))) • 1 = ϖ * π` (and `π * ϖ = ...`), so
when `e ≠ 0` and `e ≠ b - c` (with `lam ≠ 0`), `ϖ` is a nonzero scalar multiple of `π⁻¹`. -/
theorem sameindex_translations [CommRing R] {i : Fin (n - 1)} :
    (∀ a b c d e lam : R,
      let Q₀ : MvPolynomial (Fin 2) R :=
        C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d
      let π := polDivDiffMap i 0 Q₀ (C (b - c - e)) 0
      let ϖ := lam • polDivDiffMap i 0 Q₀ (C (-e)) 0
      ϖ = lam • (π - (b - c) • 1) ∧
        (lam * (e * (e - b + c))) • (1 : Module.End R (MvPolynomial (Fin n) R)) = ϖ * π ∧
        π * ϖ = (lam * (e * (e - b + c))) • 1) ∧
    (∀ a b c d lam : R,
      let Q₀ : MvPolynomial (Fin 2) R := C a * X 0 ^ 2 + C (b + c) * X 0 + C d
      let π := polDivDiffMap i 0 Q₀ (-(C a * X 0 + C c)) 0
      let ϖ := lam • polDivDiffMap i 0 Q₀ (-(C a * X 0 + C b)) 0
      ϖ = lam • (π - (b - c) • 1)) ∧
    (∀ a b c d lam : R,
      let Q₀ : MvPolynomial (Fin 2) R := C a * X 1 ^ 2 + C (b + c) * X 1 + C d
      let π := polDivDiffMap i 0 Q₀ (C a * X 1 + C b) 0
      let ϖ := lam • polDivDiffMap i 0 Q₀ (C a * X 1 + C c) 0
      ϖ = lam • (π - (b - c) • 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d e lam Q₀ π ϖ
    have htr : ϖ = lam • (π - (b - c) • 1) := by
      rw [show ϖ = lam • polDivDiffMap i 0 Q₀ (C (b - c - e) - C (b - c)) 0 by
        simp only [ϖ, ← map_sub, show b - c - e - (b - c) = -e by ring]]
      exact (smul_sub_const_polDivDiffMap i Q₀ (C (b - c - e)) lam (b - c)).symm
    have hdivQ : divDiff2 Q₀ = C (c - b + 2 * e) := by
      rw [divDiff2_eq_iff]
      simp only [Q₀, map_add, map_mul, map_sub, map_ofNat, swap2_C, swap2_X_zero, swap2_X_one]
      ring
    have hmul : polDivDiffMap i 0 Q₀ (C (-e)) 0 * π =
        (e * (e - b + c)) • (1 : Module.End R (MvPolynomial (Fin n) R)) := by
      change polDivDiffMap i 0 Q₀ (C (-e)) 0 ∘ₗ polDivDiffMap i 0 Q₀ (C (b - c - e)) 0 = _
      rw [polDivDiffMap_firstForm_comp_eq, hdivQ, divDiff2_C, mul_zero, zero_add, swap2_C]
      have hQ0z : Q₀ * C (c - b + 2 * e) + C (-e) * Q₀ + Q₀ * C (b - c - e) = 0 := by
        rw [show Q₀ * C (c - b + 2 * e) + C (-e) * Q₀ + Q₀ * C (b - c - e) =
            Q₀ * C ((c - b + 2 * e) + (-e) + (b - c - e)) by simp only [map_add]; ring,
          show (c - b + 2 * e) + (-e) + (b - c - e) = 0 by ring, map_zero, mul_zero]
      have hR0c : C (-e) * C (b - c - e) = (C (e * (e - b + c)) : MvPolynomial (Fin 2) R) := by
        rw [← C_mul]; congr 1; ring
      rw [hQ0z, hR0c]
      refine LinearMap.ext fun f ↦ ?_
      simp only [polDivDiffMap_apply, map_zero, zero_mul, zero_add, add_zero,
        pairEmbed_C_eq_sm, LinearMap.smul_apply, one_apply_eq_self, smul_eq_C_mul]
    have hprod1 : ϖ * π = (lam * (e * (e - b + c))) •
        (1 : Module.End R (MvPolynomial (Fin n) R)) := by
      calc ϖ * π = lam • (polDivDiffMap i 0 Q₀ (C (-e)) 0 * π) := smul_mul_assoc lam _ _
        _ = lam • ((e * (e - b + c)) • 1) := by rw [hmul]
        _ = (lam * (e * (e - b + c))) • 1 := smul_smul lam _ _
    have hcomm : π * ϖ = ϖ * π := by
      change π ∘ₗ ϖ = ϖ ∘ₗ π
      rw [htr]
      exact commute_sub_const_smul π (b - c) lam
    exact ⟨htr, hprod1.symm, hcomm.trans hprod1⟩
  · intro a b c d lam Q₀ π ϖ
    rw [show ϖ = lam • polDivDiffMap i 0 Q₀ (-(C a * X 0 + C c) - C (b - c)) 0 by
      simp only [ϖ, map_sub]; congr 3; ring]
    exact (smul_sub_const_polDivDiffMap i Q₀ (-(C a * X 0 + C c)) lam (b - c)).symm
  · intro a b c d lam Q₀ π ϖ
    rw [show ϖ = lam • polDivDiffMap i 0 Q₀ (C a * X 1 + C b - C (b - c)) 0 by
      simp only [ϖ, map_sub]; congr 3; ring]
    exact (smul_sub_const_polDivDiffMap i Q₀ (C a * X 1 + C b) lam (b - c)).symm

/-- In Case (2) of Proposition `\ref{sameindex}` over a field `K`, when `e ≠ 0` and `e ≠ b - c`,
`π` is a unit in `Module.End K (MvPolynomial (Fin n) K)` and `ϖ` is
`(lam * (e * (e - b + c))) • ↑u⁻¹`. -/
theorem sameindex_case2_inv [Field K] {i : Fin (n - 1)} (a b c d e lam : K)
    (he0 : e ≠ 0) (hebc : e ≠ b - c) :
    let Q₀ : MvPolynomial (Fin 2) K :=
      C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d
    let π := polDivDiffMap i 0 Q₀ (C (b - c - e)) 0
    let ϖ := lam • polDivDiffMap i 0 Q₀ (C (-e)) 0
    ∃ u : (Module.End K (MvPolynomial (Fin n) K))ˣ,
      (u : Module.End K (MvPolynomial (Fin n) K)) = π ∧
      ϖ = (lam * (e * (e - b + c))) • (↑u⁻¹ : Module.End K (MvPolynomial (Fin n) K)) := by
  intro Q₀ π ϖ
  have htr := (sameindex_translations (i := i)).1 a b c d e lam
  dsimp only at htr
  have hne : e * (e - b + c) ≠ 0 := mul_ne_zero he0 fun h ↦ hebc (by linear_combination h)
  let invOp : Module.End K (MvPolynomial (Fin n) K) :=
    (e * (e - b + c))⁻¹ • (π - (b - c) • 1)
  have h1 := (sameindex_translations (i := i)).1 a b c d e 1
  dsimp only at h1
  simp only [one_smul, one_mul] at h1
  obtain ⟨h1', h1'', h2''⟩ := h1
  have hl : π * invOp = 1 := by
    calc π * invOp = (e * (e - b + c))⁻¹ • (π * (π - (b - c) • 1)) := mul_smul_comm _ _ _
      _ = (e * (e - b + c))⁻¹ • ((e * (e - b + c)) • 1) := by
          dsimp only [π, Q₀]; rw [← h1', h2'']
      _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hr : invOp * π = 1 := by
    calc invOp * π = (e * (e - b + c))⁻¹ • ((π - (b - c) • 1) * π) := smul_mul_assoc _ _ _
      _ = (e * (e - b + c))⁻¹ • ((e * (e - b + c)) • 1) := by
          dsimp only [π, Q₀]; rw [← h1', ← h1'']
      _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  refine ⟨⟨π, invOp, hl, hr⟩, rfl, ?_⟩
  change ϖ = (lam * (e * (e - b + c))) • invOp
  dsimp only [ϖ, invOp, π, Q₀]
  rw [htr.1, smul_smul, mul_assoc lam, mul_inv_cancel₀ hne, mul_one]

/-- In Extended Case (1), `opQ0 hπ` is symmetric if and only if `c - b + 2 * e = 0`. -/
theorem isExtendedCase1Op_isSymmetric_opQ0_iff [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d e : R} (hext : IsExtendedCase1Op hπ a b c d e) :
    (opQ0 hπ).IsSymmetric ↔ c - b + 2 * e = 0 := by
  rw [isSymmetric_finTwo_iff, ← divDiff2_eq_zero_iff, divDiff2_opQ0_of_isExtendedCase1Op hext]
  exact ⟨fun h ↦ C_injective (Fin 2) R (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩

/-- When `(2 : R) ≠ 0` over an integral domain `R` and `c - b + 2 * e = 0`, the Case (1) Hecke
invertibility conditions `e ≠ 0 ∧ e ≠ b - c` hold if and only if `b ≠ c`. -/
theorem sameindex_case1_hecke_params_iff_of_two_ne_zero [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {b c e : R} (hcbe : c - b + 2 * e = 0) :
    (e ≠ 0 ∧ e ≠ b - c) ↔ b ≠ c := by
  have hbc : b - c = 2 * e := by linear_combination -hcbe
  constructor
  · rintro ⟨he0, _⟩ hbc0
    rw [hbc0, sub_self] at hbc
    exact he0 ((mul_eq_zero.mp hbc.symm).resolve_left h2)
  · intro hne
    have he0 : e ≠ 0 := fun h0 ↦ hne (by linear_combination -hcbe + 2 * h0)
    refine ⟨he0, fun hebc ↦ hne ?_⟩
    have h2e : 2 * e = e := by rw [← hbc, hebc]
    have hez : e = 0 := by linear_combination h2e
    exact absurd hez he0

/-- In characteristic 2 (`(2 : R) = 0`), an Extended Case (1) operator has symmetric `opQ0` (and
`c - b + 2 * e = 0`) if and only if `b = c`, independently of `e`. -/
theorem sameindex_charTwo_iff [CommRing R] (h2 : (2 : R) = 0) {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d e : R} (hext : IsExtendedCase1Op hπ a b c d e) :
    ((opQ0 hπ).IsSymmetric ↔ b = c) ∧ (c - b + 2 * e = 0 ↔ b = c) := by
  have hcb : c - b + 2 * e = 0 ↔ b = c := by
    rw [show c - b + 2 * e = c - b by rw [h2, zero_mul, add_zero], sub_eq_zero, eq_comm]
  exact ⟨(isExtendedCase1Op_isSymmetric_opQ0_iff hext).trans hcb, hcb⟩

end TranslationsAndRemarks

/-! ### 3. Proposition `\ref{sameindex}`: Commuting Same-Index `IsMainOp` Pairs -/

section SameIndexProp

variable {n : ℕ} {R K : Type*}

private lemma coeff_fin2_add [CommSemiring R] (p q : MvPolynomial (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d :=
  AddMonoidAlgebra.coeff_add p q ▸ rfl

private lemma coeff_fin2_C_mul_X_pow [CommRing R] (c : R) (a b i j : ℕ) :
    (C c * X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 i + Finsupp.single 1 j) = if a = i ∧ b = j then c else 0 := by
  have h : (C c * X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
    rw [mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      C_mul_monomial, mul_one]
  have hiff : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 i + Finsupp.single 1 j ↔ a = i ∧ b = j :=
    ⟨fun heq ↦ ⟨by simpa using DFunLike.congr_fun heq 0,
      by simpa using DFunLike.congr_fun heq 1⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  simp only [h, coeff_monomial, hiff]

private lemma bilinear_coeffs_eq [CommRing R] {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R}
    (h : (C a₁ * X 0 * X 1 + C b₁ * X 0 + C c₁ * X 1 + C d₁ : MvPolynomial (Fin 2) R) =
      C a₂ * X 0 * X 1 + C b₂ * X 0 + C c₂ * X 1 + C d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  have hrew : ∀ u v w z : R,
      (C u * X 0 * X 1 + C v * X 0 + C w * X 1 + C z : MvPolynomial (Fin 2) R) =
        C u * X 0 ^ 1 * X 1 ^ 1 + C v * X 0 ^ 1 * X 1 ^ 0 +
          C w * X 0 ^ 0 * X 1 ^ 1 + C z * X 0 ^ 0 * X 1 ^ 0 := fun _ _ _ _ ↦ by simp
  rw [hrew, hrew] at h
  have hc (i j : ℕ) := congrArg (fun p : MvPolynomial (Fin 2) R ↦
    p.coeff (Finsupp.single 0 i + Finsupp.single 1 j)) h
  simp only [coeff_fin2_add, coeff_fin2_C_mul_X_pow] at hc
  exact ⟨by simpa using hc 1 1, by simpa using hc 1 0,
    by simpa using hc 0 1, by simpa using hc 0 0⟩

private lemma quad1_coeffs_eq [CommRing R] {a₁ s₁ d₁ a₂ s₂ d₂ : R}
    (h : (C a₁ * X 1 ^ 2 + C s₁ * X 1 + C d₁ : MvPolynomial (Fin 2) R) =
      C a₂ * X 1 ^ 2 + C s₂ * X 1 + C d₂) :
    a₁ = a₂ ∧ s₁ = s₂ ∧ d₁ = d₂ := by
  have hrew : ∀ u v w : R, (C u * X 1 ^ 2 + C v * X 1 + C w : MvPolynomial (Fin 2) R) =
      C u * X 0 ^ 0 * X 1 ^ 2 + C v * X 0 ^ 0 * X 1 ^ 1 + C w * X 0 ^ 0 * X 1 ^ 0 :=
    fun _ _ _ ↦ by simp
  rw [hrew, hrew] at h
  have hc (j : ℕ) := congrArg (fun p : MvPolynomial (Fin 2) R ↦
    p.coeff (Finsupp.single 0 0 + Finsupp.single 1 j)) h
  simp only [coeff_fin2_add, coeff_fin2_C_mul_X_pow] at hc
  exact ⟨by simpa using hc 2, by simpa using hc 1, by simpa using hc 0⟩

private lemma quad0_coeffs_eq [CommRing R] {a₁ s₁ d₁ a₂ s₂ d₂ : R}
    (h : (C a₁ * X 0 ^ 2 + C s₁ * X 0 + C d₁ : MvPolynomial (Fin 2) R) =
      C a₂ * X 0 ^ 2 + C s₂ * X 0 + C d₂) :
    a₁ = a₂ ∧ s₁ = s₂ ∧ d₁ = d₂ := by
  have hsw := congrArg swap2 h
  simp only [map_add, map_mul, map_pow, swap2_C, swap2_X_zero] at hsw
  exact quad1_coeffs_eq hsw

private lemma quad1_ne_quad0 [CommRing R] {a₁ s₁ d₁ a₂ s₂ d₂ : R} (ha₁ : a₁ ≠ 0) :
    (C a₁ * X 1 ^ 2 + C s₁ * X 1 + C d₁ : MvPolynomial (Fin 2) R) ≠
      C a₂ * X 0 ^ 2 + C s₂ * X 0 + C d₂ := by
  intro h
  have hrew1 : (C a₁ * X 1 ^ 2 + C s₁ * X 1 + C d₁ : MvPolynomial (Fin 2) R) =
      C a₁ * X 0 ^ 0 * X 1 ^ 2 + C s₁ * X 0 ^ 0 * X 1 ^ 1 + C d₁ * X 0 ^ 0 * X 1 ^ 0 := by simp
  have hrew0 : (C a₂ * X 0 ^ 2 + C s₂ * X 0 + C d₂ : MvPolynomial (Fin 2) R) =
      C a₂ * X 0 ^ 2 * X 1 ^ 0 + C s₂ * X 0 ^ 1 * X 1 ^ 0 + C d₂ * X 0 ^ 0 * X 1 ^ 0 := by simp
  rw [hrew1, hrew0] at h
  have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦
    p.coeff (Finsupp.single 0 0 + Finsupp.single 1 2)) h
  simp only [coeff_fin2_add, coeff_fin2_C_mul_X_pow] at hc
  exact ha₁ (by simpa using hc)

private lemma eq_smul_of_canon_eq [Field K] {i : Fin (n - 1)}
    {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp i ϖ) (lam : K)
    (hQ : opQ0 hϖ = C lam * opQ0 hπ) (hR : opR0 hϖ = C lam * opR0 hπ) :
    ϖ = lam • π := by
  rw [polDivDiffMap_opQ0_opR0 hϖ, hQ, hR, ← smul_polDivDiffMap_firstForm,
    ← polDivDiffMap_opQ0_opR0 hπ]

private lemma sameindex_strictCase2_opQ0_eq [Field K] {i : Fin (n - 1)}
    {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp i ϖ)
    {a a' : K} (ha : a ≠ 0) (hdR1 : divDiff2 (opR0 hπ) = C (-a))
    (hdR2 : divDiff2 (opR0 hϖ) = C (-a'))
    (hRcomm : opQ0 hπ * divDiff2 (opR0 hϖ) = opQ0 hϖ * divDiff2 (opR0 hπ)) :
    opQ0 hϖ = C (a' / a) * opQ0 hπ := by
  have ha' : -a' = (a' / a) * (-a) := by rw [mul_neg, div_mul_cancel₀ _ ha]
  rw [hdR1, hdR2, ha', C_mul] at hRcomm
  exact mul_left_cancel₀ (mt C_eq_zero.mp (neg_ne_zero.mpr ha)) (by linear_combination -hRcomm)

private lemma sameindex_quad_param [Field K] {a b c d a' b' c' d' lam : K}
    (hlam0 : lam ≠ 0) (ha : a' = lam * a) (hbc : b' + c' = lam * (b + c))
    (hd : d' = lam * d) (had : a * d = b * c) (had' : a' * d' = b' * c') :
    (b' / lam = b ∧ c' / lam = c) ∨ (b' / lam = c ∧ c' / lam = b) := by
  have hs : b' / lam + c' / lam = b + c := mul_left_cancel₀ hlam0 <| by
    rw [mul_add, mul_div_cancel₀ _ hlam0, mul_div_cancel₀ _ hlam0, hbc]
  have hp : b' / lam * (c' / lam) = b * c := mul_left_cancel₀ (pow_ne_zero 2 hlam0) <| by
    calc lam ^ 2 * (b' / lam * (c' / lam))
        = (lam * (b' / lam)) * (lam * (c' / lam)) := by ring
      _ = b' * c' := by rw [mul_div_cancel₀ _ hlam0, mul_div_cancel₀ _ hlam0]
      _ = a' * d' := had'.symm
      _ = lam ^ 2 * (a * d) := by rw [ha, hd]; ring
      _ = lam ^ 2 * (b * c) := by rw [had]
  have hq : (b' / lam - b) * (b' / lam - c) = 0 := by linear_combination (b' / lam) * hs - hp
  rcases mul_eq_zero.mp hq with h | h
  · left; have hb := sub_eq_zero.mp h; exact ⟨hb, by linear_combination hs - hb⟩
  · right; have hb := sub_eq_zero.mp h; exact ⟨hb, by linear_combination hs - hb⟩

/-- **Proposition (`\ref{sameindex}`, repaired Case (2) with `(b - e) * X 1`)**:
Assuming `π` and `ϖ` are `IsMainOp` operators at the same index `i` and `ϖ` is not a scalar
multiple of `π`, they commute if and only if they lie in one of the four situations:
1. Both lie in Extended Case (1) with `c - b + 2 * e = 0` and `c' - b' + 2 * e' = 0`.
2. Both lie in Extended Case (1) with shared `Q₀`, `b ≠ c`, `b - c ≠ 2 * e`, and `R₀` values
   `b - c - e` and `lam * (-e)`.
3. Both are Strict Case (2) Row 4 (`x`-quadratic `Q₀`), `b ≠ c`, with swapped `b, c` in `R₀`.
4. Both are Strict Case (2) Row 3 (`y`-quadratic `Q₀`), `b ≠ c`, with swapped `b, c` in `R₀`. -/
theorem sameindex [Field K] {i : Fin (n - 1)} {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp i ϖ)
    (hmp : IsMainOp hπ) (hmq : IsMainOp hϖ) (hns : ∀ lam : K, ϖ ≠ lam • π) :
    π ∘ₗ ϖ = ϖ ∘ₗ π ↔
      (∃ a b c d e a' b' c' d' e' : K,
        IsExtendedCase1Op hπ a b c d e ∧ IsExtendedCase1Op hϖ a' b' c' d' e' ∧
          c - b + 2 * e = 0 ∧ c' - b' + 2 * e' = 0) ∨
      (∃ a b c d e lam : K, a * d = b * c ∧ b ≠ c ∧ b - c ≠ 2 * e ∧ lam ≠ 0 ∧
        π = polDivDiffMap i 0 (C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d)
          (C (b - c - e)) 0 ∧
        ϖ = lam • polDivDiffMap i 0
          (C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d) (C (-e)) 0) ∨
      (∃ a b c d lam : K, a ≠ 0 ∧ b ≠ c ∧ a * d = b * c ∧ lam ≠ 0 ∧
        π = polDivDiffMap i 0 (C a * X 0 ^ 2 + C (b + c) * X 0 + C d) (-(C a * X 0 + C c)) 0 ∧
        ϖ = lam • polDivDiffMap i 0 (C a * X 0 ^ 2 + C (b + c) * X 0 + C d)
          (-(C a * X 0 + C b)) 0) ∨
      (∃ a b c d lam : K, a ≠ 0 ∧ b ≠ c ∧ a * d = b * c ∧ lam ≠ 0 ∧
        π = polDivDiffMap i 0 (C a * X 1 ^ 2 + C (b + c) * X 1 + C d) (C a * X 1 + C b) 0 ∧
        ϖ = lam • polDivDiffMap i 0 (C a * X 1 ^ 2 + C (b + c) * X 1 + C d)
          (C a * X 1 + C c) 0) := by
  constructor
  · intro hcomm
    obtain ⟨hQcomm, hRcomm⟩ := (commute_iff_of_isPolDivDiffOp hπ hϖ).mp hcomm
    have hQp0 : opQ0 hπ ≠ 0 :=
      ((isNonDegenerateOp_iff hπ).mp (isNonDegenerateOp_of_isMainOp hπ hmp)).1
    have hQq0 : opQ0 hϖ ≠ 0 :=
      ((isNonDegenerateOp_iff hϖ).mp (isNonDegenerateOp_of_isMainOp hϖ hmq)).1
    have hdivR_eq_zero : divDiff2 (opR0 hπ) = 0 ↔ divDiff2 (opR0 hϖ) = 0 := by
      constructor <;> intro hz <;> rw [hz, mul_zero] at hRcomm
      · exact (mul_eq_zero.mp hRcomm).resolve_left hQp0
      · exact (mul_eq_zero.mp hRcomm.symm).resolve_left hQq0
    rcases hmp with ⟨a, b, c, d, e, hext⟩ | hsc1
    · rcases hmq with ⟨a', b', c', d', e', hext'⟩ | hsc2
      · obtain ⟨hQ1, hR1, hdQ1, _⟩ := isExtendedCase1Op_formulas hext
        obtain ⟨hQ2, hR2, hdQ2, _⟩ := isExtendedCase1Op_formulas hext'
        by_cases hz1 : c - b + 2 * e = 0
        · rw [hdQ1, hdQ2, hz1, C_0, mul_zero] at hQcomm
          have hz2 : c' - b' + 2 * e' = 0 :=
            C_eq_zero.mp ((mul_eq_zero.mp hQcomm).resolve_left hQp0)
          exact Or.inl ⟨a, b, c, d, e, a', b', c', d', e', hext, hext', hz1, hz2⟩
        · right; left
          have hz2 : c' - b' + 2 * e' ≠ 0 := fun h0 ↦ by
            rw [hdQ1, hdQ2, h0, C_0, mul_zero] at hQcomm
            exact hz1 (C_eq_zero.mp ((mul_eq_zero.mp hQcomm.symm).resolve_left hQq0))
          let lam : K := (c' - b' + 2 * e') / (c - b + 2 * e)
          have hlam0 : lam ≠ 0 := div_ne_zero hz2 hz1
          have hQ_eq : opQ0 hϖ = C lam * opQ0 hπ := by
            rw [hdQ1, hdQ2, show c' - b' + 2 * e' = lam * (c - b + 2 * e) from
              (div_mul_cancel₀ _ hz1).symm, C_mul] at hQcomm
            exact mul_left_cancel₀ (mt C_eq_zero.mp hz1) (by linear_combination -hQcomm)
          have hQ_coeff : (C a' * X 0 * X 1 + C (c' + e') * X 0 + C (b' - e') * X 1 + C d' :
              MvPolynomial (Fin 2) K) =
              C (lam * a) * X 0 * X 1 + C (lam * (c + e)) * X 0 +
                C (lam * (b - e)) * X 1 + C (lam * d) := by
            rw [← hQ2, hQ_eq, hQ1]; simp only [map_mul]; ring
          obtain ⟨ha', hce', hbe', hd'⟩ := bilinear_coeffs_eq hQ_coeff
          have hsum_lam : b' + c' = lam * (b + c) := by linear_combination hce' + hbe'
          have hb' : b' = lam * (b' / lam) := (mul_div_cancel₀ _ hlam0).symm
          have hc' : c' = lam * (c' / lam) := (mul_div_cancel₀ _ hlam0).symm
          have he' : e' = lam * (e' / lam) := (mul_div_cancel₀ _ hlam0).symm
          have hce_d : c' / lam + e' / lam = c + e := mul_left_cancel₀ hlam0 <| by
            rw [mul_add, ← hc', ← he', hce']
          rcases sameindex_quad_param hlam0 ha' hsum_lam hd' hext.2.1 hext'.2.1 with
            ⟨hb'', hc''⟩ | ⟨hb'', hc''⟩
          · exfalso
            have he'' : e' / lam = e := by linear_combination hce_d - hc''
            have hR_eq : opR0 hϖ = C lam * opR0 hπ := by
              rw [hR2, hR1, hb', hc', he', hb'', hc'', he'', ← C_mul]; congr 1; ring
            exact hns lam (eq_smul_of_canon_eq hπ hϖ lam hQ_eq hR_eq)
          · have hbc_ne : b ≠ c := fun heq ↦ by
              have he'' : e' / lam = e := by linear_combination hce_d - hc'' - heq
              have hR_eq : opR0 hϖ = C lam * opR0 hπ := by
                rw [hR2, hR1, hb', hc', he', hb'', hc'', he'', heq, ← C_mul]; congr 1; ring
              exact hns lam (eq_smul_of_canon_eq hπ hϖ lam hQ_eq hR_eq)
            have he'' : e' / lam = c - b + e := by linear_combination hce_d - hc''
            have hR_eq : opR0 hϖ = C lam * C (-e) := by
              rw [hR2, hb', hc', he', hb'', hc'', he'', ← C_mul]; congr 1; ring
            refine ⟨a, b, c, d, e, lam, hext.2.1, hbc_ne, fun h ↦ hz1 (by linear_combination -h),
              hlam0, ?_, ?_⟩
            · rw [polDivDiffMap_opQ0_opR0 hπ, hQ1, hR1]
            · rw [polDivDiffMap_opQ0_opR0 hϖ, hQ_eq, hQ1, hR_eq, ← smul_polDivDiffMap_firstForm]
      · exfalso
        have hz1 := hdivR_eq_zero.mp (divDiff2_opR0_of_isExtendedCase1Op hext)
        rcases hsc2 with ⟨a', _, _, _, hr3'⟩ | ⟨a', _, _, _, hr4'⟩
        · exact hr3'.1 (neg_eq_zero.mp (C_eq_zero.mp
            ((divDiff2_opR0_of_isStrictCase2Row3Op hr3').symm.trans hz1)))
        · exact hr4'.1 (neg_eq_zero.mp (C_eq_zero.mp
            ((divDiff2_opR0_of_isStrictCase2Row4Op hr4').symm.trans hz1)))
    · rcases hmq with ⟨a', b', c', d', e', hext'⟩ | hsc2
      · exfalso
        have hz2 := hdivR_eq_zero.mpr (divDiff2_opR0_of_isExtendedCase1Op hext')
        rcases hsc1 with ⟨a, _, _, _, hr3⟩ | ⟨a, _, _, _, hr4⟩
        · exact hr3.1 (neg_eq_zero.mp (C_eq_zero.mp
            ((divDiff2_opR0_of_isStrictCase2Row3Op hr3).symm.trans hz2)))
        · exact hr4.1 (neg_eq_zero.mp (C_eq_zero.mp
            ((divDiff2_opR0_of_isStrictCase2Row4Op hr4).symm.trans hz2)))
      · rcases hsc1 with ⟨a, b, c, d, hr3⟩ | ⟨a, b, c, d, hr4⟩ <;>
          rcases hsc2 with ⟨a', b', c', d', hr3'⟩ | ⟨a', b', c', d', hr4'⟩
        · right; right; right
          obtain ⟨hQ1, hR1, _, hdR1⟩ := isStrictCase2Row3Op_formulas hr3
          obtain ⟨hQ2, hR2, _, hdR2⟩ := isStrictCase2Row3Op_formulas hr3'
          let lam : K := a' / a
          have hlam0 : lam ≠ 0 := div_ne_zero hr3'.1 hr3.1
          have hQ_eq := sameindex_strictCase2_opQ0_eq hπ hϖ hr3.1 hdR1 hdR2 hRcomm
          have hQ_coeff : (C a' * X 1 ^ 2 + C (b' + c') * X 1 + C d' : MvPolynomial (Fin 2) K) =
              C (lam * a) * X 1 ^ 2 + C (lam * (b + c)) * X 1 + C (lam * d) := by
            rw [← hQ2, hQ_eq, hQ1]; simp only [map_mul]; ring
          obtain ⟨ha', hbc', hd'⟩ := quad1_coeffs_eq hQ_coeff
          have hb' : b' = lam * (b' / lam) := (mul_div_cancel₀ _ hlam0).symm
          rcases sameindex_quad_param hlam0 ha' hbc' hd' hr3.2.1 hr3'.2.1 with
            ⟨hb'', _⟩ | ⟨hb'', _⟩
          · exfalso
            have hR_eq : opR0 hϖ = C lam * opR0 hπ := by
              rw [hR2, hR1, ha', hb', hb'']; simp only [map_mul]; ring
            exact hns lam (eq_smul_of_canon_eq hπ hϖ lam hQ_eq hR_eq)
          · have hbc_ne : b ≠ c := fun heq ↦ by
              have hR_eq : opR0 hϖ = C lam * opR0 hπ := by
                rw [hR2, hR1, ha', hb', hb'', heq]; simp only [map_mul]; ring
              exact hns lam (eq_smul_of_canon_eq hπ hϖ lam hQ_eq hR_eq)
            have hR_eq : opR0 hϖ = C lam * (C a * X 1 + C c) := by
              rw [hR2, ha', hb', hb'']; simp only [map_mul]; ring
            refine ⟨a, b, c, d, lam, hr3.1, hbc_ne, hr3.2.1, hlam0, ?_, ?_⟩
            · rw [polDivDiffMap_opQ0_opR0 hπ, hQ1, hR1]
            · rw [polDivDiffMap_opQ0_opR0 hϖ, hQ_eq, hQ1, hR_eq, ← smul_polDivDiffMap_firstForm]
        · exfalso
          obtain ⟨hQ1, _, _, hdR1⟩ := isStrictCase2Row3Op_formulas hr3
          obtain ⟨hQ2, _, _, hdR2⟩ := isStrictCase2Row4Op_formulas hr4'
          have hQ_eq := sameindex_strictCase2_opQ0_eq hπ hϖ hr3.1 hdR1 hdR2 hRcomm
          rw [hQ2, hQ1] at hQ_eq
          exact quad1_ne_quad0 (a₁ := a' / a * a) (s₁ := a' / a * (b + c)) (d₁ := a' / a * d)
            (a₂ := a') (s₂ := b' + c') (d₂ := d')
            (mul_ne_zero (div_ne_zero hr4'.1 hr3.1) hr3.1) <| by
              rw [hQ_eq]; simp only [map_mul]; ring
        · exfalso
          obtain ⟨hQ1, _, _, hdR1⟩ := isStrictCase2Row4Op_formulas hr4
          obtain ⟨hQ2, _, _, hdR2⟩ := isStrictCase2Row3Op_formulas hr3'
          have hQ_eq := sameindex_strictCase2_opQ0_eq hπ hϖ hr4.1 hdR1 hdR2 hRcomm
          rw [hQ2, hQ1] at hQ_eq
          exact quad1_ne_quad0 (a₁ := a') (s₁ := b' + c') (d₁ := d')
            (a₂ := a' / a * a) (s₂ := a' / a * (b + c)) (d₂ := a' / a * d) hr3'.1 <| by
              rw [hQ_eq]; simp only [map_mul]; ring
        · right; right; left
          obtain ⟨hQ1, hR1, _, hdR1⟩ := isStrictCase2Row4Op_formulas hr4
          obtain ⟨hQ2, hR2, _, hdR2⟩ := isStrictCase2Row4Op_formulas hr4'
          let lam : K := a' / a
          have hlam0 : lam ≠ 0 := div_ne_zero hr4'.1 hr4.1
          have hQ_eq := sameindex_strictCase2_opQ0_eq hπ hϖ hr4.1 hdR1 hdR2 hRcomm
          have hQ_coeff : (C a' * X 0 ^ 2 + C (b' + c') * X 0 + C d' : MvPolynomial (Fin 2) K) =
              C (lam * a) * X 0 ^ 2 + C (lam * (b + c)) * X 0 + C (lam * d) := by
            rw [← hQ2, hQ_eq, hQ1]; simp only [map_mul]; ring
          obtain ⟨ha', hbc', hd'⟩ := quad0_coeffs_eq hQ_coeff
          have hc' : c' = lam * (c' / lam) := (mul_div_cancel₀ _ hlam0).symm
          rcases sameindex_quad_param hlam0 ha' hbc' hd' hr4.2.1 hr4'.2.1 with
            ⟨_, hc''⟩ | ⟨_, hc''⟩
          · exfalso
            have hR_eq : opR0 hϖ = C lam * opR0 hπ := by
              rw [hR2, hR1, ha', hc', hc'']; simp only [map_mul]; ring
            exact hns lam (eq_smul_of_canon_eq hπ hϖ lam hQ_eq hR_eq)
          · have hbc_ne : b ≠ c := fun heq ↦ by
              have hR_eq : opR0 hϖ = C lam * opR0 hπ := by
                rw [hR2, hR1, ha', hc', hc'', heq]; simp only [map_mul]; ring
              exact hns lam (eq_smul_of_canon_eq hπ hϖ lam hQ_eq hR_eq)
            have hR_eq : opR0 hϖ = C lam * -(C a * X 0 + C b) := by
              rw [hR2, ha', hc', hc'']; simp only [map_mul]; ring
            refine ⟨a, b, c, d, lam, hr4.1, hbc_ne, hr4.2.1, hlam0, ?_, ?_⟩
            · rw [polDivDiffMap_opQ0_opR0 hπ, hQ1, hR1]
            · rw [polDivDiffMap_opQ0_opR0 hϖ, hQ_eq, hQ1, hR_eq, ← smul_polDivDiffMap_firstForm]
  · rintro (⟨a, b, c, d, e, a', b', c', d', e', hext, hext', hz1, hz2⟩ |
        ⟨a, b, c, d, e, lam, _, _, _, _, rfl, rfl⟩ |
        ⟨a, b, c, d, lam, _, _, _, _, rfl, rfl⟩ |
        ⟨a, b, c, d, lam, _, _, _, _, rfl, rfl⟩)
    · rw [commute_iff_of_isPolDivDiffOp hπ hϖ,
        divDiff2_opQ0_of_isExtendedCase1Op hext, divDiff2_opQ0_of_isExtendedCase1Op hext',
        divDiff2_opR0_of_isExtendedCase1Op hext, divDiff2_opR0_of_isExtendedCase1Op hext',
        hz1, hz2]
      simp
    · rw [((sameindex_translations (i := i)).1 a b c d e lam).1]; exact commute_sub_const_smul _ _ _
    · rw [(sameindex_translations (i := i)).2.1 a b c d lam]; exact commute_sub_const_smul _ _ _
    · rw [(sameindex_translations (i := i)).2.2 a b c d lam]; exact commute_sub_const_smul _ _ _

end SameIndexProp

/-! ### 4. Factored Operators and `opT = 0` Operators Commuting with `IsMainOp` -/

section FactoredAndDegenT

variable {n : ℕ} {R K : Type*}

/-- In Extended Case (1), `π - (b - c - e) • 1` acts as `f ↦ pairEmbed i (opQ0 hπ) * ∂_i f`
and `π - e • 1` acts as `f ↦ ∂_i (pairEmbed i (swap2 (opQ0 hπ)) * f)`. -/
theorem extCase1_sub_const_eq [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} {hπ : IsPolDivDiffOp i π}
    {a b c d e : R} (hext : IsExtendedCase1Op hπ a b c d e) :
    (∀ f, (π - (b - c - e) • 1) f = pairEmbed i (opQ0 hπ) * adjDividedDiff R i f) ∧
    (∀ f, (π - e • 1) f = adjDividedDiff R i (pairEmbed i (swap2 (opQ0 hπ)) * f)) := by
  obtain ⟨_, hR0, hdQ0, _⟩ := isExtendedCase1Op_formulas hext
  have hπf : ∀ f, π f = pairEmbed i (opQ0 hπ) * adjDividedDiff R i f + C (b - c - e) * f := by
    intro f
    conv_lhs => rw [polDivDiffMap_opQ0_opR0 hπ]
    rw [polDivDiffMap_apply, hR0, pairEmbed_C_eq_sm]
    simp only [map_zero, zero_mul, zero_add, add_zero]
  refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hπf f,
      smul_eq_C_mul]
    ring
  · rw [adjDividedDiff_pairEmbed_mul, divDiff2_swap2, hdQ0, swap2_swap2, map_neg,
      pairEmbed_C_eq_sm]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hπf f,
      smul_eq_C_mul, map_sub, map_add, map_mul, map_ofNat]
    ring

/-- An Extended Case (1) operator `π` commutes with a factored operator
`ϖ f = pairEmbed i φ * adjDividedDiff K i (pairEmbed i ψ * f)` satisfying
`divDiff2 (φ * ψ) = C μ` (`μ ≠ 0`) if and only if `b - c - 2 * e ≠ 0` and `ϖ` is either
`(-(μ / (b - c - 2 * e))) • (π - (b - c - e) • 1)` or `(μ / (b - c - 2 * e)) • (π - e • 1)`. -/
theorem commute_extCase1_factorOp_iff [Field K] {i : Fin (n - 1)}
    {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    {hπ : IsPolDivDiffOp i π} (hϖ : IsPolDivDiffOp i ϖ)
    {a b c d e : K} (hext : IsExtendedCase1Op hπ a b c d e)
    {φ ψ : MvPolynomial (Fin 2) K} {μ : K}
    (hϖf : ∀ f, ϖ f = pairEmbed i φ * adjDividedDiff K i (pairEmbed i ψ * f))
    (hdiv : divDiff2 (φ * ψ) = C μ) (hμ : μ ≠ 0) :
    π ∘ₗ ϖ = ϖ ∘ₗ π ↔
      b - c - 2 * e ≠ 0 ∧
        (ϖ = (-(μ / (b - c - 2 * e))) • (π - (b - c - e) • 1) ∨
         ϖ = (μ / (b - c - 2 * e)) • (π - e • 1)) := by
  constructor
  · intro hcomm
    have hϖ_eq : ϖ = polDivDiffMap i 0 (φ * swap2 ψ) (φ * divDiff2 ψ) 0 := by
      refine LinearMap.ext fun f ↦ ?_
      rw [hϖf f, adjDividedDiff_pairEmbed_mul, polDivDiffMap_apply]
      simp only [map_zero, zero_mul, zero_add, add_zero, map_mul]
      ring
    have hQϖ : opQ0 hϖ = φ * swap2 ψ := by rw [opQ0_eq hϖ hϖ_eq, canonQ0_zero_zero]
    have hRϖ : opR0 hϖ = φ * divDiff2 ψ := by rw [opR0_eq hϖ hϖ_eq, canonR0_zero_zero]
    have hQp0 : opQ0 hπ ≠ 0 :=
      ((isNonDegenerateOp_iff hπ).mp
        (isNonDegenerateOp_of_isMainOp hπ (Or.inl ⟨_, _, _, _, _, hext⟩))).1
    obtain ⟨_, _, hdQπ, hdRπ⟩ := isExtendedCase1Op_formulas hext
    obtain ⟨hQcomm, hRcomm⟩ := (commute_iff_of_isPolDivDiffOp hπ hϖ).mp hcomm
    rw [hdRπ, mul_zero] at hRcomm
    have hdRϖ : divDiff2 (opR0 hϖ) = 0 := (mul_eq_zero.mp hRcomm).resolve_left hQp0
    rw [hRϖ, divDiff2_mul_right_of_isSymmetric φ (isSymmetric_divDiff2 ψ)] at hdRϖ
    have hsub1 : π - (b - c - e) • 1 = polDivDiffMap i 0 (opQ0 hπ) 0 0 := by
      refine LinearMap.ext fun f ↦ ?_
      rw [(extCase1_sub_const_eq hext).1 f, polDivDiffMap_apply]
      simp
    have hsub2 : π - e • 1 = polDivDiffMap i 0 (opQ0 hπ) (C (b - c - 2 * e)) 0 := by
      refine LinearMap.ext fun f ↦ ?_
      rw [(extCase1_sub_const_eq hext).2 f, adjDividedDiff_pairEmbed_mul, divDiff2_swap2,
        hdQπ, swap2_swap2, polDivDiffMap_apply]
      simp only [map_zero, zero_mul, zero_add, add_zero, map_neg, pairEmbed_C_eq_sm]
      rw [show -(C (c - b + 2 * e) : MvPolynomial (Fin n) K) = C (b - c - 2 * e) by
        rw [← map_neg]; congr 1; ring]
      ring
    rcases mul_eq_zero.mp hdRϖ with hφ | hψ
    · have hφsym : φ.IsSymmetric := (isSymmetric_finTwo_iff φ).mpr ((divDiff2_eq_zero_iff φ).mp hφ)
      have hswφ : swap2 φ = φ := (isSymmetric_finTwo_iff φ).mp hφsym
      have hRϖ_eq : opR0 hϖ = C μ := by
        rw [hRϖ, ← divDiff2_mul_of_isSymmetric hφsym ψ, hdiv]
      have hdQϖ : divDiff2 (opQ0 hϖ) = C (-μ) := by
        rw [hQϖ, ← hswφ, ← map_mul swap2, divDiff2_swap2, hdiv, map_neg]
      rw [hdQϖ, hdQπ] at hQcomm
      have hne_c : c - b + 2 * e ≠ 0 := fun hz ↦ by
        rw [hz, C_0, mul_zero] at hQcomm
        exact hQp0 ((mul_eq_zero.mp hQcomm).resolve_right (mt C_eq_zero.mp (neg_ne_zero.mpr hμ)))
      have hne : b - c - 2 * e ≠ 0 := fun hz ↦ hne_c (by linear_combination -hz)
      let κ : K := μ / (b - c - 2 * e)
      have hκ : (C κ * C (c - b + 2 * e) : MvPolynomial (Fin 2) K) = C (-μ) := by
        rw [← C_mul]; congr 1
        calc κ * (c - b + 2 * e) = -(μ / (b - c - 2 * e) * (b - c - 2 * e)) := by ring
          _ = -μ := by rw [div_mul_cancel₀ _ hne]
      have hQϖ_eq : opQ0 hϖ = C κ * opQ0 hπ := by
        refine mul_left_cancel₀ (mt C_eq_zero.mp hne_c) ?_
        rw [mul_comm (C (c - b + 2 * e)), ← hQcomm, ← hκ]; ring
      have hRϖ_eq' : opR0 hϖ = C κ * C (b - c - 2 * e) := by
        rw [hRϖ_eq, ← C_mul]; congr 1; exact (div_mul_cancel₀ _ hne).symm
      refine ⟨hne, Or.inr ?_⟩
      rw [hsub2, smul_polDivDiffMap_firstForm, polDivDiffMap_opQ0_opR0 hϖ, hQϖ_eq, hRϖ_eq']
    · have hψsym : ψ.IsSymmetric := (isSymmetric_finTwo_iff ψ).mpr ((divDiff2_eq_zero_iff ψ).mp hψ)
      have hRϖ_eq : opR0 hϖ = 0 := by rw [hRϖ, hψ, mul_zero]
      have hdQϖ : divDiff2 (opQ0 hϖ) = C μ := by
        rw [hQϖ, (isSymmetric_finTwo_iff ψ).mp hψsym, hdiv]
      rw [hdQϖ, hdQπ] at hQcomm
      have hne_c : c - b + 2 * e ≠ 0 := fun hz ↦ by
        rw [hz, C_0, mul_zero] at hQcomm
        exact hQp0 ((mul_eq_zero.mp hQcomm).resolve_right (mt C_eq_zero.mp hμ))
      have hne : b - c - 2 * e ≠ 0 := fun hz ↦ hne_c (by linear_combination -hz)
      let κ : K := -(μ / (b - c - 2 * e))
      have hκ : (C κ * C (c - b + 2 * e) : MvPolynomial (Fin 2) K) = C μ := by
        rw [← C_mul]; congr 1
        calc κ * (c - b + 2 * e) = μ / (b - c - 2 * e) * (b - c - 2 * e) := by ring
          _ = μ := div_mul_cancel₀ _ hne
      have hQϖ_eq : opQ0 hϖ = C κ * opQ0 hπ := by
        refine mul_left_cancel₀ (mt C_eq_zero.mp hne_c) ?_
        rw [mul_comm (C (c - b + 2 * e)), ← hQcomm, ← hκ]; ring
      refine ⟨hne, Or.inl ?_⟩
      rw [hsub1, smul_polDivDiffMap_firstForm, mul_zero, polDivDiffMap_opQ0_opR0 hϖ,
        hQϖ_eq, hRϖ_eq]
  · rintro ⟨_, rfl | rfl⟩ <;> exact commute_sub_const_smul π _ _

private lemma X_sub_X_fin2_ne_zero' [CommRing R] [IsDomain R] :
    (X 0 - X 1 : MvPolynomial (Fin 2) R) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 0 1)) h
  have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h' ↦ by
    have h0 := DFunLike.congr_fun h' 0
    simp at h0
  simp [coeff_X, hne] at hc

private lemma divDiff2_X_sub_X_mul' [CommRing R] (p : MvPolynomial (Fin 2) R) :
    divDiff2 ((X 0 - X 1) * p) = C 2 * p - (X 0 - X 1) * divDiff2 p := by
  rw [divDiff2_eq_iff, map_mul, map_sub, swap2_X_zero, swap2_X_one, map_ofNat]
  linear_combination -(X 0 - X 1) * mul_divDiff2 p

/-- Exact characterization of when an operator `π` commutes with a nonzero operator `ϖ` having
`opT hϖ = 0` over an integral domain `R`. -/
theorem commute_main_degenT_iff [CommRing R] [IsDomain R] {i : Fin (n - 1)}
    {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp i ϖ)
    (hϖ0 : ϖ ≠ 0) (hTϖ : opT hϖ = 0) :
    π ∘ₗ ϖ = ϖ ∘ₗ π ↔
      C 2 * opQ0 hπ =
        (X 0 - X 1) * (divDiff2 (opQ0 hπ) - (X 0 - X 1) * divDiff2 (opR0 hπ)) ∧
      opQ0 hπ * divDiff2 (opR0 hϖ) = -(X 0 - X 1) * opR0 hϖ * divDiff2 (opR0 hπ) := by
  have hQϖ : opQ0 hϖ = -(X 0 - X 1) * opR0 hϖ := opQ0_eq_of_opT_eq_zero hϖ hTϖ
  have hQϖ_ne : opQ0 hϖ ≠ 0 := opQ0_ne_zero_of_opT_eq_zero_of_ne_zero hϖ hϖ0 hTϖ
  have hRϖ_ne : opR0 hϖ ≠ 0 := fun h0 ↦ hQϖ_ne (by rw [hQϖ, h0, mul_zero])
  have hdQϖ : divDiff2 (opQ0 hϖ) =
      (X 0 - X 1) * divDiff2 (opR0 hϖ) - C 2 * opR0 hϖ := by
    rw [hQϖ, show -(X 0 - X 1 : MvPolynomial (Fin 2) R) * opR0 hϖ =
      -((X 0 - X 1) * opR0 hϖ) by ring, map_neg, divDiff2_X_sub_X_mul']
    ring
  rw [commute_iff_of_isPolDivDiffOp hπ hϖ, hdQϖ, hQϖ]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have hmul : opR0 hϖ * (C 2 * opQ0 hπ -
        (X 0 - X 1) * (divDiff2 (opQ0 hπ) - (X 0 - X 1) * divDiff2 (opR0 hπ))) = 0 := by
      linear_combination -h1 + (X 0 - X 1) * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hRϖ_ne)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    linear_combination -opR0 hϖ * h1 + (X 0 - X 1) * h2

/-- Away from characteristic 2 (`(2 : R) ≠ 0`), an `IsMainOp` operator `π` never commutes with
a nonzero `ϖ` satisfying `opT hϖ = 0`. -/
theorem not_commute_main_degenT_of_two_ne_zero [CommRing R] [IsDomain R] (h2 : (2 : R) ≠ 0)
    {i : Fin (n - 1)} {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp i ϖ)
    (hm : IsMainOp hπ) (hϖ0 : ϖ ≠ 0) (hTϖ : opT hϖ = 0) :
    π ∘ₗ ϖ ≠ ϖ ∘ₗ π := by
  intro hcomm
  have hEq := ((commute_main_degenT_iff hπ hϖ hϖ0 hTϖ).mp hcomm).1
  rcases hm with ⟨a, b, c, d, e, hext⟩ | ⟨a, b, c, d, hr3⟩ | ⟨a, b, c, d, hr4⟩
  · obtain ⟨hQ0, _, hdQ0, hdR0⟩ := isExtendedCase1Op_formulas hext
    rw [hdQ0, hdR0, hQ0, mul_zero, sub_zero] at hEq
    have hEq' : (C (2 * a) * X 0 * X 1 + C (2 * (c + e)) * X 0 +
        C (2 * (b - e)) * X 1 + C (2 * d) : MvPolynomial (Fin 2) R) =
        C 0 * X 0 * X 1 + C (c - b + 2 * e) * X 0 + C (-(c - b + 2 * e)) * X 1 + C 0 := by
      have h1 : (C (2 * a) * X 0 * X 1 + C (2 * (c + e)) * X 0 +
          C (2 * (b - e)) * X 1 + C (2 * d) : MvPolynomial (Fin 2) R) =
          C 2 * (C a * X 0 * X 1 + C (c + e) * X 0 + C (b - e) * X 1 + C d) := by
        simp only [map_mul, map_add, map_sub]; ring
      have h2' : (C 0 * X 0 * X 1 + C (c - b + 2 * e) * X 0 +
          C (-(c - b + 2 * e)) * X 1 + C 0 : MvPolynomial (Fin 2) R) =
          (X 0 - X 1) * C (c - b + 2 * e) := by
        simp only [map_zero, zero_mul, zero_add, add_zero, map_neg]; ring
      rw [h1, h2', hEq]
    obtain ⟨ha2, hce2, _, hd2⟩ := bilinear_coeffs_eq hEq'
    have ha0 : a = 0 := (mul_eq_zero.mp ha2).resolve_left h2
    have hd0 : d = 0 := (mul_eq_zero.mp hd2).resolve_left h2
    have hbc0 : b + c = 0 := by linear_combination hce2
    rcases mul_eq_zero.mp (show b * c = 0 by rw [← hext.2.1, ha0, zero_mul]) with hb0 | hc0
    · have hc0' : c = 0 := by linear_combination hbc0 - hb0
      rcases hext.1 with h | h | h | h <;> contradiction
    · have hb0' : b = 0 := by linear_combination hbc0 - hc0
      rcases hext.1 with h | h | h | h <;> contradiction
  · obtain ⟨hQ0, _, hdQ0, hdR0⟩ := isStrictCase2Row3Op_formulas hr3
    rw [hdQ0, hdR0, hQ0] at hEq
    have hdiff : ((X 0 - X 1) * (-(C a * (X 0 + X 1) + C (b + c)) - (X 0 - X 1) * C (-a)) :
        MvPolynomial (Fin 2) R) =
        C (-(2 * a)) * X 0 ^ 1 * X 1 ^ 1 + C (2 * a) * X 0 ^ 0 * X 1 ^ 2 -
          C (b + c) * X 0 ^ 1 * X 1 ^ 0 + C (b + c) * X 0 ^ 0 * X 1 ^ 1 := by
      simp only [map_neg, map_mul, map_ofNat]; ring
    have hL : C 2 * (C a * X 1 ^ 2 + C (b + c) * X 1 + C d : MvPolynomial (Fin 2) R) =
        C (2 * a) * X 0 ^ 0 * X 1 ^ 2 + C (2 * (b + c)) * X 0 ^ 0 * X 1 ^ 1 +
          C (2 * d) * X 0 ^ 0 * X 1 ^ 0 := by
      simp only [map_mul, map_add]; ring
    rw [hL, hdiff] at hEq
    have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦
      p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hEq
    simp only [sub_eq_add_neg, coeff_fin2_add, coeff_neg, coeff_fin2_C_mul_X_pow] at hc
    have h2a : (0 : R) = -(2 * a) := by simpa using hc
    exact hr3.1 ((mul_eq_zero.mp (neg_eq_zero.mp h2a.symm)).resolve_left h2)
  · obtain ⟨hQ0, _, hdQ0, hdR0⟩ := isStrictCase2Row4Op_formulas hr4
    rw [hdQ0, hdR0, hQ0] at hEq
    have hdiff : ((X 0 - X 1) * ((C a * (X 0 + X 1) + C (b + c)) - (X 0 - X 1) * C (-a)) :
        MvPolynomial (Fin 2) R) =
        C (2 * a) * X 0 ^ 2 * X 1 ^ 0 - C (2 * a) * X 0 ^ 1 * X 1 ^ 1 +
          C (b + c) * X 0 ^ 1 * X 1 ^ 0 - C (b + c) * X 0 ^ 0 * X 1 ^ 1 := by
      simp only [map_neg, map_mul, map_ofNat]; ring
    have hL : C 2 * (C a * X 0 ^ 2 + C (b + c) * X 0 + C d : MvPolynomial (Fin 2) R) =
        C (2 * a) * X 0 ^ 2 * X 1 ^ 0 + C (2 * (b + c)) * X 0 ^ 1 * X 1 ^ 0 +
          C (2 * d) * X 0 ^ 0 * X 1 ^ 0 := by
      simp only [map_mul, map_add]; ring
    rw [hL, hdiff] at hEq
    have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦
      p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hEq
    simp only [sub_eq_add_neg, coeff_fin2_add, coeff_neg, coeff_fin2_C_mul_X_pow] at hc
    have h2a : (0 : R) = -(2 * a) := by simpa using hc
    exact hr4.1 ((mul_eq_zero.mp (neg_eq_zero.mp h2a.symm)).resolve_left h2)

/-- In characteristic 2 (`(2 : K) = 0`), an Extended Case (1) operator `π` commutes with a
nonzero `ϖ` having `opT hϖ = 0` iff both `opQ0 hπ` and `opR0 hϖ` are symmetric. -/
theorem commute_extCase1_degenT_charTwo_iff [Field K] (h2 : (2 : K) = 0) {i : Fin (n - 1)}
    {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp i ϖ)
    (hϖ0 : ϖ ≠ 0) (hTϖ : opT hϖ = 0)
    {a b c d e : K} (hext : IsExtendedCase1Op hπ a b c d e) :
    π ∘ₗ ϖ = ϖ ∘ₗ π ↔ (opQ0 hπ).IsSymmetric ∧ (opR0 hϖ).IsSymmetric := by
  have hQp0 : opQ0 hπ ≠ 0 :=
    ((isNonDegenerateOp_iff hπ).mp
      (isNonDegenerateOp_of_isMainOp hπ (Or.inl ⟨_, _, _, _, _, hext⟩))).1
  have hdRπ := divDiff2_opR0_of_isExtendedCase1Op hext
  rw [commute_main_degenT_iff hπ hϖ hϖ0 hTϖ, hdRπ, h2, C_0, zero_mul, mul_zero, sub_zero,
    mul_zero, eq_comm (a := (0 : MvPolynomial (Fin 2) K)), mul_eq_zero,
    or_iff_right X_sub_X_fin2_ne_zero']
  constructor
  · rintro ⟨hdQ, h2'⟩
    have hdR : divDiff2 (opR0 hϖ) = 0 := (mul_eq_zero.mp h2').resolve_left hQp0
    exact ⟨(isSymmetric_finTwo_iff _).mpr ((divDiff2_eq_zero_iff _).mp hdQ),
      (isSymmetric_finTwo_iff _).mpr ((divDiff2_eq_zero_iff _).mp hdR)⟩
  · rintro ⟨hQsym, hRsym⟩
    refine ⟨(divDiff2_eq_zero_iff _).mpr ((isSymmetric_finTwo_iff _).mp hQsym), ?_⟩
    rw [(divDiff2_eq_zero_iff _).mpr ((isSymmetric_finTwo_iff _).mp hRsym), mul_zero]

private lemma commute_strictCase2_degenT_charTwo_aux [Field K] (h2 : (2 : K) = 0)
    {i : Fin (n - 1)} {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp i ϖ) (hϖ0 : ϖ ≠ 0) (hTϖ : opT hϖ = 0)
    {a b c : K} (hdQ0 : divDiff2 (opQ0 hπ) = C a * (X 0 + X 1) + C (b + c))
    (hdR0 : divDiff2 (opR0 hπ) = C (-a)) :
    π ∘ₗ ϖ = ϖ ∘ₗ π ↔
      b = c ∧ opQ0 hπ * divDiff2 (opR0 hϖ) = C a * (X 0 - X 1) * opR0 hϖ := by
  have hneg : ∀ p : MvPolynomial (Fin 2) K, -p = p := fun p ↦
    neg_eq_iff_add_eq_zero.mpr (by
      rw [← two_mul, ← map_ofNat (C : K →+* MvPolynomial (Fin 2) K) 2, h2, C_0, zero_mul])
  have hneg_r : ∀ r : K, -r = r := fun r ↦
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
  have hdiff : divDiff2 (opQ0 hπ) - (X 0 - X 1) * divDiff2 (opR0 hπ) = C (b + c) := by
    rw [hdQ0, hdR0, hneg_r a]
    have h2a : (C a * (X 0 + X 1) - (X 0 - X 1) * C a : MvPolynomial (Fin 2) K) =
        C (2 * a) * X 1 := by
      simp only [map_mul, map_ofNat]; ring
    calc (C a * (X 0 + X 1) + C (b + c) - (X 0 - X 1) * C a : MvPolynomial (Fin 2) K)
        = (C a * (X 0 + X 1) - (X 0 - X 1) * C a) + C (b + c) := by ring
      _ = C (b + c) := by rw [h2a, h2, zero_mul, C_0, zero_mul, zero_add]
  rw [commute_main_degenT_iff hπ hϖ hϖ0 hTϖ, h2, C_0, zero_mul, hdiff, hdR0, hneg_r a,
    show -(X 0 - X 1) * opR0 hϖ * C a = -((X 0 - X 1) * opR0 hϖ * C a) by ring,
    hneg ((X 0 - X 1) * opR0 hϖ * C a)]
  have h1iff : (0 : MvPolynomial (Fin 2) K) = (X 0 - X 1) * C (b + c) ↔ b = c := by
    rw [eq_comm, mul_eq_zero, or_iff_right X_sub_X_fin2_ne_zero', C_eq_zero,
      show b + c = b - c by rw [sub_eq_add_neg, hneg_r c], sub_eq_zero]
  rw [h1iff, show (X 0 - X 1) * opR0 hϖ * C a = C a * (X 0 - X 1) * opR0 hϖ by ring]

/-- In characteristic 2 (`(2 : K) = 0`), a Strict Case (2) Row 3 operator `π` commutes with a
nonzero `ϖ` having `opT hϖ = 0` iff `b = c` and
`opQ0 hπ * divDiff2 (opR0 hϖ) = C a * (X 0 - X 1) * opR0 hϖ`. -/
theorem commute_strictCase2Row3_degenT_charTwo_iff [Field K] (h2 : (2 : K) = 0) {i : Fin (n - 1)}
    {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp i ϖ)
    (hϖ0 : ϖ ≠ 0) (hTϖ : opT hϖ = 0)
    {a b c d : K} (hr3 : IsStrictCase2Row3Op hπ a b c d) :
    π ∘ₗ ϖ = ϖ ∘ₗ π ↔
      b = c ∧ opQ0 hπ * divDiff2 (opR0 hϖ) = C a * (X 0 - X 1) * opR0 hϖ := by
  obtain ⟨_, _, hdQ0, hdR0⟩ := isStrictCase2Row3Op_formulas hr3
  have hdQ0' : divDiff2 (opQ0 hπ) = C a * (X 0 + X 1) + C (b + c) := by
    rw [hdQ0]
    exact neg_eq_iff_add_eq_zero.mpr (by
      rw [← two_mul, ← map_ofNat (C : K →+* MvPolynomial (Fin 2) K) 2, h2, C_0, zero_mul])
  exact commute_strictCase2_degenT_charTwo_aux h2 hπ hϖ hϖ0 hTϖ hdQ0' hdR0

/-- In characteristic 2 (`(2 : K) = 0`), a Strict Case (2) Row 4 operator `π` commutes with a
nonzero `ϖ` having `opT hϖ = 0` iff `b = c` and
`opQ0 hπ * divDiff2 (opR0 hϖ) = C a * (X 0 - X 1) * opR0 hϖ`. -/
theorem commute_strictCase2Row4_degenT_charTwo_iff [Field K] (h2 : (2 : K) = 0) {i : Fin (n - 1)}
    {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp i ϖ)
    (hϖ0 : ϖ ≠ 0) (hTϖ : opT hϖ = 0)
    {a b c d : K} (hr4 : IsStrictCase2Row4Op hπ a b c d) :
    π ∘ₗ ϖ = ϖ ∘ₗ π ↔
      b = c ∧ opQ0 hπ * divDiff2 (opR0 hϖ) = C a * (X 0 - X 1) * opR0 hϖ := by
  obtain ⟨_, _, hdQ0, hdR0⟩ := isStrictCase2Row4Op_formulas hr4
  exact commute_strictCase2_degenT_charTwo_aux h2 hπ hϖ hϖ0 hTϖ hdQ0 hdR0

/-- Unified characteristic 2 Strict Case (2) characterization (covering both Row 3 and Row 4). -/
theorem commute_strictCase2_degenT_charTwo_iff [Field K] (h2 : (2 : K) = 0) {i : Fin (n - 1)}
    {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp i ϖ)
    (hϖ0 : ϖ ≠ 0) (hTϖ : opT hϖ = 0) {a b c d : K}
    (hr : IsStrictCase2Row3Op hπ a b c d ∨ IsStrictCase2Row4Op hπ a b c d) :
    π ∘ₗ ϖ = ϖ ∘ₗ π ↔
      b = c ∧ opQ0 hπ * divDiff2 (opR0 hϖ) = C a * (X 0 - X 1) * opR0 hϖ :=
  hr.elim (commute_strictCase2Row3_degenT_charTwo_iff h2 hπ hϖ hϖ0 hTϖ)
    (commute_strictCase2Row4_degenT_charTwo_iff h2 hπ hϖ hϖ0 hTϖ)

end FactoredAndDegenT

/-! ### 5. Adjacent-Index Commutativity and Non-Degenerate Commuting Families -/

section AdjacentAndFamilies

variable {n : ℕ} {R K : Type*}

private lemma not_le_add_single_pair_adj {N : ℕ} {a b a' b' : Fin 3}
    (hab' : a' ≠ b') (hne : (a', b') ≠ (a, b))
    {d₀ : Fin 3 →₀ ℕ} (hd₀ : ∀ v : Fin 3, d₀ v < N) :
    ¬(Finsupp.single a' (2 * N) + Finsupp.single b' N ≤
      d₀ + (Finsupp.single a (2 * N) + Finsupp.single b N)) := by
  intro hle
  by_cases ha : a' = a
  · have hbb' : b' ≠ b := fun h ↦ hne (Prod.ext ha h)
    have hba : b' ≠ a := ha ▸ hab'.symm
    exact absurd (by simpa [hab', hba.symm, hbb'.symm] using hle b' : N ≤ d₀ b')
      (Nat.not_le_of_lt (hd₀ b'))
  · have h1 := hle a'
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hab'.symm, Ne.symm ha,
      ↓reduceIte, add_zero, zero_add] at h1
    have hba : (if b = a' then N else 0) ≤ N := by split_ifs <;> omega
    have := hd₀ a'; omega

private lemma pairMonom4_sum_vanish [CommRing R] {p : Fin 4 → Fin 3 × Fin 3}
    (hp_inj : Function.Injective p) (hp_ne : ∀ k, (p k).1 ≠ (p k).2)
    (A : Fin 4 → MvPolynomial (Fin 3) R)
    (hsum : ∀ N : ℕ, ∑ k : Fin 4, A k * (X (p k).1 ^ (2 * N) * X (p k).2 ^ N) = 0) :
    ∀ k, A k = 0 := by
  classical
  intro k; by_contra hAk
  obtain ⟨d₀, hd₀⟩ := support_nonempty.mpr hAk
  let N : ℕ := ∑ v : Fin 3, (A k).degreeOf v + 1
  have hlt : ∀ v : Fin 3, d₀ v < N := fun v ↦ Nat.lt_succ_of_le <| le_trans
    (le_degreeOf_of_mem_support v hd₀) (Finset.single_le_sum
      (f := fun w ↦ (A k).degreeOf w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))
  have hc := congrArg (fun f : MvPolynomial (Fin 3) R ↦
    f.coeff (d₀ + (Finsupp.single (p k).1 (2 * N) + Finsupp.single (p k).2 N))) (hsum N)
  rw [coeff_sum, Finset.sum_eq_single k] at hc
  · rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      coeff_mul_monomial, mul_one] at hc
    exact (mem_support_iff.mp hd₀) (by simpa using hc)
  · intro j _ hjk
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_mul_monomial']
    exact ite_eq_right_iff.mpr fun hle ↦
      absurd hle (not_le_add_single_pair_adj (hp_ne j) (fun heq ↦ hjk (hp_inj heq)) hlt)
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

private lemma mul_adj_comm_sub_eq [CommRing R] (k : Fin (n - 2))
    {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp (leftIdx k) π) (hϖ : IsPolDivDiffOp (rightIdx k) ϖ)
    (f : MvPolynomial (Fin n) R) :
    tripleEmbed k ((X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2)) * (π (ϖ f) - ϖ (π f)) =
      tripleEmbed k (embedXY (opQ0 hπ) * (embedYZ (opT hϖ) * (X 0 - X 2) -
          embedXZ (opT hϖ) * (X 1 - X 2))) * rename (transposition (leftIdx k)) f +
      tripleEmbed k (embedYZ (opQ0 hϖ) * (embedXZ (opT hπ) * (X 0 - X 1) -
          embedXY (opT hπ) * (X 0 - X 2))) * rename (transposition (rightIdx k)) f +
      tripleEmbed k ((X 1 - X 2) * embedXY (opQ0 hπ) * embedXZ (opQ0 hϖ)) *
          rename (transposition (leftIdx k)) (rename (transposition (rightIdx k)) f) -
      tripleEmbed k ((X 0 - X 1) * embedYZ (opQ0 hϖ) * embedXZ (opQ0 hπ)) *
          rename (transposition (rightIdx k)) (rename (transposition (leftIdx k)) f) := by
  let u := tripleEmbed k (X 0 - X 1 : MvPolynomial (Fin 3) R)
  let v := tripleEmbed k (X 1 - X 2 : MvPolynomial (Fin 3) R)
  let w := tripleEmbed k (X 0 - X 2 : MvPolynomial (Fin 3) R)
  let s₁ : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
    rename (transposition (leftIdx k) : Equiv.Perm (Fin n))
  let s₂ : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
    rename (transposition (rightIdx k) : Equiv.Perm (Fin n))
  let T₁ := tripleEmbed k (embedXY (opT hπ))
  let Q₁ := tripleEmbed k (embedXY (opQ0 hπ))
  let T₂ := tripleEmbed k (embedYZ (opT hϖ))
  let Q₂ := tripleEmbed k (embedYZ (opQ0 hϖ))
  have htL := rename_transposition_leftIdx_tripleEmbed (R := R) k
  have htR := rename_transposition_rightIdx_tripleEmbed (R := R) k
  have hs₁v : s₁ v = w := by rw [htL]; congr 1; simp
  have hs₁w : s₁ w = v := by rw [htL]; congr 1; simp
  have hs₂u : s₂ u = w := by rw [htR]; congr 1; simp
  have hs₂w : s₂ w = u := by rw [htR]; congr 1; simp
  have hs₁vw : s₁ (v * w) = v * w := by rw [map_mul, hs₁v, hs₁w, mul_comm]
  have hs₂uw : s₂ (u * w) = u * w := by rw [map_mul, hs₂u, hs₂w, mul_comm]
  have hmul₁ : ∀ g, u * π g = T₁ * g - Q₁ * s₁ g := fun g ↦ by
    simpa [u, T₁, Q₁, s₁, tripleEmbed_embedXY] using mul_apply_eq_opT_sub_opQ0 hπ g
  have hmul₂ : ∀ g, v * ϖ g = T₂ * g - Q₂ * s₂ g := fun g ↦ by
    simpa [v, T₂, Q₂, s₂, tripleEmbed_embedYZ, strand_rightIdx] using
      mul_apply_eq_opT_sub_opQ0 hϖ g
  have hs₁T₂ : s₁ T₂ = tripleEmbed k (embedXZ (opT hϖ)) := by rw [htL]; congr 1; simp
  have hs₁Q₂ : s₁ Q₂ = tripleEmbed k (embedXZ (opQ0 hϖ)) := by rw [htL]; congr 1; simp
  have hs₂T₁ : s₂ T₁ = tripleEmbed k (embedXZ (opT hπ)) := by rw [htR]; congr 1; simp
  have hs₂Q₁ : s₂ Q₁ = tripleEmbed k (embedXZ (opQ0 hπ)) := by rw [htR]; congr 1; simp
  have hL : (u * w * v) * π (ϖ f) =
      w * T₁ * T₂ * f - w * T₁ * Q₂ * s₂ f - v * Q₁ * s₁ T₂ * s₁ f +
        v * Q₁ * s₁ Q₂ * s₁ (s₂ f) := by
    calc (u * w * v) * π (ϖ f) = u * ((v * w) * π (ϖ f)) := by ring
      _ = u * π ((v * w) * ϖ f) := by rw [op_mul_of_rename_transposition_eq hπ hs₁vw]
      _ = u * π (w * (v * ϖ f)) := by ring_nf
      _ = T₁ * (w * (v * ϖ f)) - Q₁ * s₁ (w * (v * ϖ f)) := hmul₁ _
      _ = w * T₁ * (T₂ * f - Q₂ * s₂ f) - v * Q₁ * (s₁ T₂ * s₁ f - s₁ Q₂ * s₁ (s₂ f)) := by
        rw [hmul₂ f, map_mul, hs₁w, map_sub, map_mul, map_mul]; ring
      _ = _ := by ring
  have hR : (u * w * v) * ϖ (π f) =
      w * T₁ * T₂ * f - w * T₂ * Q₁ * s₁ f - u * Q₂ * s₂ T₁ * s₂ f +
        u * Q₂ * s₂ Q₁ * s₂ (s₁ f) := by
    calc (u * w * v) * ϖ (π f) = v * ((u * w) * ϖ (π f)) := by ring
      _ = v * ϖ ((u * w) * π f) := by rw [op_mul_of_rename_transposition_eq hϖ hs₂uw]
      _ = v * ϖ (w * (u * π f)) := by ring_nf
      _ = T₂ * (w * (u * π f)) - Q₂ * s₂ (w * (u * π f)) := hmul₂ _
      _ = w * T₂ * (T₁ * f - Q₁ * s₁ f) - u * Q₂ * (s₂ T₁ * s₂ f - s₂ Q₁ * s₂ (s₁ f)) := by
        rw [hmul₁ f, map_mul, hs₂w, map_sub, map_mul, map_mul]; ring
      _ = _ := by ring
  have hdiff : tripleEmbed k ((X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2)) * (π (ϖ f) - ϖ (π f)) =
      (u * w * v) * π (ϖ f) - (u * w * v) * ϖ (π f) := by
    simp only [u, v, w, map_mul]; ring
  rw [hdiff, hL, hR, hs₁T₂, hs₁Q₂, hs₂T₁, hs₂Q₁]
  simp only [u, v, w, T₁, T₂, Q₁, Q₂, map_mul, map_sub]
  ring

private lemma X_sub_X_fin3_ne_zero'' [CommRing R] [Nontrivial R] {a b : Fin 3} (hab : a ≠ b) :
    (X a - X b : MvPolynomial (Fin 3) R) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : MvPolynomial (Fin 3) R ↦ p.coeff (Finsupp.single a 1)) h
  have hne : Finsupp.single b 1 ≠ Finsupp.single a 1 := fun h' ↦ by
    have ha := DFunLike.congr_fun h' a
    simp [hab.symm] at ha
  simp [coeff_X, hne] at hc

/-- **Remark (final section, adjacent-index commutativity)**: Over any integral domain `R`,
if adjacent operators `π` at index `i` and `ϖ` at index `j` (`(i : ℕ) + 1 = j`) commute, then
either `opQ0 hπ = 0` or `opQ0 hϖ = 0`. -/
theorem opQ0_eq_zero_or_of_commute_adj [CommRing R] [IsDomain R] {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ) (hcomm : π ∘ₗ ϖ = ϖ ∘ₗ π) :
    opQ0 hπ = 0 ∨ opQ0 hϖ = 0 := by
  obtain ⟨iv, hiv⟩ := i; obtain ⟨jv, hjv⟩ := j
  let k : Fin (n - 2) := ⟨iv, by change iv + 1 = jv at hij; omega⟩
  revert hπ hϖ
  rw [show (⟨iv, hiv⟩ : Fin (n - 1)) = leftIdx k from Fin.ext (val_leftIdx k).symm,
    show (⟨jv, hjv⟩ : Fin (n - 1)) = rightIdx k from Fin.ext (hij.symm.trans (val_rightIdx k).symm)]
  intro hπ hϖ
  let p : Fin 4 → Fin 3 × Fin 3 := ![(1, 0), (0, 2), (1, 2), (2, 0)]
  let A : Fin 4 → MvPolynomial (Fin 3) R := ![
    embedXY (opQ0 hπ) * (embedYZ (opT hϖ) * (X 0 - X 2) - embedXZ (opT hϖ) * (X 1 - X 2)),
    embedYZ (opQ0 hϖ) * (embedXZ (opT hπ) * (X 0 - X 1) - embedXY (opT hπ) * (X 0 - X 2)),
    (X 1 - X 2) * embedXY (opQ0 hπ) * embedXZ (opQ0 hϖ),
    -((X 0 - X 1) * embedYZ (opQ0 hϖ) * embedXZ (opQ0 hπ))]
  have hvan := pairMonom4_sum_vanish (p := p) (by decide) (by decide) A fun N ↦ by
    let f₀ : MvPolynomial (Fin 3) R := X 0 ^ (2 * N) * X 1 ^ N
    have hev := mul_adj_comm_sub_eq k hπ hϖ (tripleEmbed k f₀)
    have h0 : π (ϖ (tripleEmbed k f₀)) = ϖ (π (tripleEmbed k f₀)) :=
      LinearMap.congr_fun hcomm (tripleEmbed k f₀)
    rw [sub_eq_zero.mpr h0, mul_zero] at hev
    simp only [f₀, map_mul, map_pow, rename_transposition_leftIdx_tripleEmbed,
      rename_transposition_rightIdx_tripleEmbed, swap3_01_X_zero, swap3_01_X_one,
      swap3_12_X_zero, swap3_12_X_one] at hev
    apply tripleEmbed_injective k; rw [map_zero, hev]; simp [Fin.sum_univ_four, p, A]; ring
  have h12 : (X 1 - X 2 : MvPolynomial (Fin 3) R) ≠ 0 := X_sub_X_fin3_ne_zero'' (by decide)
  have h2' := hvan 2
  simp only [A, Matrix.cons_val_two] at h2'
  rcases mul_eq_zero.mp h2' with hL | hR
  · left; exact embedXY_eq_zero_iff.mp ((mul_eq_zero.mp hL).resolve_left h12)
  · right; exact embedXZ_eq_zero_iff.mp hR

/-- **Remark (final section, rigidity of commuting families for `n ≥ 4`)**: Over a field `K`
with `4 ≤ n`, if a family `π` of `n - 1` operators has `opQ0 (hπ i) ≠ 0` for all `i`, and a
family `ϖ` of nonzero operators satisfying the adjacent cubic braid relations commutes pointwise
with `π` (`∀ i j, π i ∘ₗ ϖ j = ϖ j ∘ₗ π i`), then `ϖ` consists of a single nonzero scalar
multiple of the identity (`∃ μ : K, μ ≠ 0 ∧ ∀ j, ϖ j = μ • 1`). -/
theorem exists_scalar_family_of_commute_of_ngeq4_of_forall_opQ0_ne_zero [Field K] (hn : 4 ≤ n)
    {π ϖ : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hπ : ∀ i, IsPolDivDiffOp i (π i)) (hQπ : ∀ i, opQ0 (hπ i) ≠ 0)
    (hϖ : ∀ j, IsPolDivDiffOp j (ϖ j)) (hϖ0 : ∀ j, ϖ j ≠ 0)
    (hcubic : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → ϖ i ∘ₗ ϖ j ∘ₗ ϖ i = ϖ j ∘ₗ ϖ i ∘ₗ ϖ j)
    (hcomm : ∀ i j : Fin (n - 1), π i ∘ₗ ϖ j = ϖ j ∘ₗ π i) :
    ∃ μ : K, μ ≠ 0 ∧ ∀ j : Fin (n - 1), ϖ j = μ • 1 := by
  have hQϖ : ∀ j : Fin (n - 1), opQ0 (hϖ j) = 0 := fun j ↦ by
    by_cases hj0 : (j : ℕ) = 0
    · let j' : Fin (n - 1) := ⟨1, by omega⟩
      have hadj : (j : ℕ) + 1 = j' := by simp [j', hj0]
      exact (opQ0_eq_zero_or_of_commute_adj hadj (hϖ j) (hπ j') (hcomm j' j).symm).resolve_right
        (hQπ j')
    · let i : Fin (n - 1) := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
      have hadj : (i : ℕ) + 1 = j := by simp [i]; omega
      exact (opQ0_eq_zero_or_of_commute_adj hadj (hπ i) (hϖ j) (hcomm i j)).resolve_left
        (hQπ i)
  let j₀ : Fin (n - 1) := ⟨0, by omega⟩
  obtain ⟨μ, hμ0, hϖ0_eq, _⟩ := ngeq4sc hn hϖ0 hϖ hcubic j₀ (hQϖ j₀)
  refine ⟨μ, hμ0, fun j ↦ ?_⟩
  suffices h : ∀ (m : ℕ) (hm : m < n - 1), ϖ ⟨m, hm⟩ = μ • 1 from h j.1 j.2
  intro m; induction m with
  | zero =>
    intro hm
    refine LinearMap.ext fun f ↦ ?_
    rw [show (⟨0, hm⟩ : Fin (n - 1)) = j₀ from rfl, hϖ0_eq f, LinearMap.smul_apply,
      one_apply_eq_self, smul_eq_C_mul]
  | succ m ih =>
    intro hm
    let im : Fin (n - 1) := ⟨m, by omega⟩
    let jm : Fin (n - 1) := ⟨m + 1, hm⟩
    have him : ϖ im = μ • 1 := ih (by omega)
    obtain ⟨μ', _, hϖm_eq, hadj⟩ := ngeq4sc hn hϖ0 hϖ hcubic im (hQϖ im)
    have hμμ' : μ' = μ := by
      have h1 := hϖm_eq 1
      rw [him, LinearMap.smul_apply, one_apply_eq_self, smul_eq_C_mul, mul_one, mul_one] at h1
      exact C_injective (Fin n) K h1.symm
    subst hμμ'
    rcases hadj jm (Or.inr rfl) with hsc | ⟨φ, ψ, hdiv, hfac⟩
    · refine LinearMap.ext fun f ↦ ?_
      rw [hsc f, LinearMap.smul_apply, one_apply_eq_self, smul_eq_C_mul]
    · exfalso
      have hQ0 : opQ0 (hϖ jm) = φ * swap2 ψ := by
        have heq : ϖ jm = polDivDiffMap jm 0 (φ * swap2 ψ) (φ * divDiff2 ψ) 0 := by
          refine LinearMap.ext fun f ↦ ?_
          rw [hfac f, adjDividedDiff_pairEmbed_mul, polDivDiffMap_apply]
          simp only [map_zero, zero_mul, zero_add, add_zero, map_mul]
          ring
        rw [opQ0_eq (hϖ jm) heq, canonQ0_zero_zero]
      rw [hQϖ jm] at hQ0
      have hφψ0 : φ = 0 ∨ ψ = 0 := by
        rcases mul_eq_zero.mp hQ0.symm with h | h
        · exact Or.inl h
        · right; simpa using congrArg swap2 h
      rcases hφψ0 with rfl | rfl <;>
        [rw [zero_mul, map_zero] at hdiv; rw [mul_zero, map_zero] at hdiv] <;>
        exact hμ0 (C_eq_zero.mp hdiv.symm)

end AdjacentAndFamilies

end Papers.arxiv_2404_19395
