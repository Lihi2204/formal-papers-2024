module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound", arXiv:2411.05047 (v2),
   https://arxiv.org/abs/2411.05047v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.Auerbach
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2411_05047.MetricCode

/-!
# Functional Codes, Examples, and Riesz Representation Equivalence

This module formalizes `(n, θ)`-functional codes in real normed and Banach spaces, the functional
kissing number problem (`θ = π / 3`), the motivating examples in finite-dimensional Banach and
Hilbert spaces (Auerbach systems, equiangular lines, orthonormal bases, unit-vector frames, and
bi-normalized Banach frames), and the Riesz representation equivalence identifying functional codes
in real Hilbert spaces and Euclidean spaces `ℝ^d` with spherical codes, from K. Mahesh Krishna,
*Functional Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound* (`arXiv:2411.05047v2`).

## Main declarations

* `Papers.arxiv_2411_05047.IsFunctionalCode`,
  `Papers.arxiv_2411_05047.AdmitsFunctionalCode`,
  `Papers.arxiv_2411_05047.functionalCodeMax`,
  `Papers.arxiv_2411_05047.functionalKissingNumber`: `(n, θ)`-functional codes in real normed
  spaces `X`, extremal functional code cardinalities, the functional kissing number, and the
  embedding into `(n, θ)`-metric codes on `(X, 0)`.
* `Papers.arxiv_2411_05047.isFunctionalCode_of_isAuerbachSystem`,
  `Papers.arxiv_2411_05047.admitsFunctionalCode_finrank_of_finiteDimensional`,
  `Papers.arxiv_2411_05047.not_isFunctionalCode_auerbach_pi`: Auerbach-system construction of
  `(dim X, θ)`-functional codes for `0 ≤ Real.cos θ` and counterexample at `θ = π`.
* `Papers.arxiv_2411_05047.isSphericalCode_of_equiangular`,
  `Papers.arxiv_2411_05047.isFunctionalCode_of_equiangular`,
  `Papers.arxiv_2411_05047.isSphericalCode_of_orthonormal`,
  `Papers.arxiv_2411_05047.isFunctionalCode_of_orthonormal`: equiangular lines and orthonormal
  bases as spherical and functional codes in real inner product and Hilbert spaces.
* `Papers.arxiv_2411_05047.isSphericalCode_of_unit_vectors`,
  `Papers.arxiv_2411_05047.isFunctionalCode_of_unit_vectors`,
  `Papers.arxiv_2411_05047.isFunctionalCode_of_binormalized`,
  `Papers.arxiv_2411_05047.not_isFunctionalCode_without_diagonal_one`: unit-vector and
  bi-normalized frame constructions, together with a witness showing that omitting `f j (τ j) = 1`
  violates `IsFunctionalCode`.
* `Papers.arxiv_2411_05047.IsFunctionalCode.eq_toDual`,
  `Papers.arxiv_2411_05047.isFunctionalCode_iff_toDual_and_isSphericalCode`,
  `Papers.arxiv_2411_05047.isFunctionalCode_euclidean_iff`,
  `Papers.arxiv_2411_05047.functionalCodeMax_euclidean_eq`,
  `Papers.arxiv_2411_05047.functionalKissingNumber_euclidean_eq`: Riesz representation
  characterization in real Hilbert spaces and Euclidean spaces `EuclideanSpace ℝ (Fin d)`.

## Source correspondence

Read against `CODES.tex` (`arXiv:2411.05047v2`), Section 2:
* Definition 2.2: `IsFunctionalCode`, `AdmitsFunctionalCode`, `functionalCodeMax`,
  `functionalKissingNumber`, and `IsFunctionalCode.isMetricCode`.
* Auerbach-system example (Example 2.3): `isFunctionalCode_of_isAuerbachSystem`,
  `admitsFunctionalCode_finrank_of_finiteDimensional`, and `not_isFunctionalCode_auerbach_pi`.
* Equiangular lines and orthonormal-basis example (Example 2.4): `isSphericalCode_of_equiangular`,
  `isFunctionalCode_of_equiangular`, `isSphericalCode_of_orthonormal`,
  `isFunctionalCode_of_orthonormal`, `isSphericalCode_of_orthonormalBasis`,
  `isFunctionalCode_of_orthonormalBasis`.
* Unit-vector / normalized tight frame example (Example 2.5): `isSphericalCode_of_unit_vectors`,
  `isFunctionalCode_of_unit_vectors`, `isSphericalCode_of_unit_vectors_sup'`,
  `isFunctionalCode_of_unit_vectors_sup'`.
* Bi-normalized / normalized Banach-frame example (Example 2.6):
  `isFunctionalCode_of_binormalized`, `isFunctionalCode_of_binormalized_sup'`, and
  `not_isFunctionalCode_without_diagonal_one`.
* Proposition 2.7: `IsFunctionalCode.eq_toDual`, `IsFunctionalCode.isSphericalCode`,
  `isFunctionalCode_toDual_of_isSphericalCode`,
  `isFunctionalCode_iff_toDual_and_isSphericalCode`, `isFunctionalCode_euclidean_iff`,
  `admitsFunctionalCode_euclidean_iff`, `functionalCodeMax_euclidean_eq`, and
  `functionalKissingNumber_euclidean_eq`.

## Formalization Notes

Two subtle hypothesis omissions appear in the examples of Section 2 of `CODES.tex`
(`arXiv:2411.05047v2`):
1. In the Auerbach-system example immediately following Definition 2.2 (Example 2.3), the source
   asserts that an Auerbach system `({f_j}_{j=1}^d, {\tau_j}_{j=1}^d)` forms a
   `(d, θ)`-functional code "for any `θ`". Because off-diagonal pairings vanish
   (`f_j(\tau_k) = 0` for `j ≠ k`), Definition 2.2(iv) holds if and only if `0 ≤ Real.cos θ` (in
   particular, it fails at `θ = π`, where `Real.cos π = -1 < 0`; see
   `not_isFunctionalCode_auerbach_pi`).
2. In the bi-normalized / finite normalized Banach-frame example preceding Proposition 2.7
   (Example 2.6), the source lists `‖f_j‖ = 1`, `‖\tau_j‖ = 1`, and `\max_{j ≠ k} f_j(\tau_k) ≤
   \cos θ` without stating the diagonal pairing condition `f_j(\tau_j) = 1` required by
   Definition 2.2(iii) (see `not_isFunctionalCode_without_diagonal_one`).
-/

public section

namespace Papers.arxiv_2411_05047

open Finset
open scoped RealInnerProductSpace

/-! ### 1. Functional Codes and the Functional Kissing Number Problem -/

section FunctionalCode

/-- An `(n, θ)`-functional code in a real normed space `X` consists of an `n`-tuple `f` in
`StrongDual ℝ X` and an `n`-tuple `τ` in `X` satisfying `‖f j‖ = 1`, `‖τ j‖ = 1`, `f j (τ j) = 1`
for all `j`, and `f j (τ k) ≤ Real.cos θ` for all `j ≠ k`. -/
@[expose]
def IsFunctionalCode {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} (θ : ℝ)
    (f : Fin n → StrongDual ℝ X) (τ : Fin n → X) : Prop :=
  (∀ j : Fin n, ‖f j‖ = 1) ∧
  (∀ j : Fin n, ‖τ j‖ = 1) ∧
  (∀ j : Fin n, f j (τ j) = 1) ∧
  (∀ j k : Fin n, j ≠ k → f j (τ k) ≤ Real.cos θ)

/-- Definitional unfolding of `IsFunctionalCode`. -/
theorem isFunctionalCode_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} (θ : ℝ)
    (f : Fin n → StrongDual ℝ X) (τ : Fin n → X) :
    IsFunctionalCode θ f τ ↔
      (∀ j : Fin n, ‖f j‖ = 1) ∧
      (∀ j : Fin n, ‖τ j‖ = 1) ∧
      (∀ j : Fin n, f j (τ j) = 1) ∧
      (∀ j k : Fin n, j ≠ k → f j (τ k) ≤ Real.cos θ) :=
  Iff.rfl

@[simp, grind =]
theorem isFunctionalCode_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} (θ : ℝ)
    (f : Fin n → StrongDual ℝ X) (τ : Fin n → X) :
    IsFunctionalCode θ f τ ↔
      (∀ j : Fin n, ‖f j‖ = 1) ∧
      (∀ j : Fin n, ‖τ j‖ = 1) ∧
      (∀ j : Fin n, f j (τ j) = 1) ∧
      (∀ j k : Fin n, j ≠ k → f j (τ k) ≤ Real.cos θ) :=
  Iff.rfl

/-- Every continuous linear functional in an `(n, θ)`-functional code has unit operator norm. -/
theorem IsFunctionalCode.norm_dual_eq_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (j : Fin n) : ‖f j‖ = 1 :=
  hcode.1 j

/-- Every vector in an `(n, θ)`-functional code has unit norm. -/
theorem IsFunctionalCode.norm_vec_eq_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (j : Fin n) : ‖τ j‖ = 1 :=
  hcode.2.1 j

/-- Diagonal pairing `f j (τ j) = 1` in an `(n, θ)`-functional code. -/
theorem IsFunctionalCode.apply_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (j : Fin n) : f j (τ j) = 1 :=
  hcode.2.2.1 j

/-- Off-diagonal pairing bound `f j (τ k) ≤ Real.cos θ` (`j ≠ k`) in an `(n, θ)`-functional code.
-/
theorem IsFunctionalCode.apply_le_cos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) {j k : Fin n} (hjk : j ≠ k) : f j (τ k) ≤ Real.cos θ :=
  hcode.2.2.2 j k hjk

/-- Every `(n, θ)`-functional code in a real normed space `X` induces an `(n, θ)`-metric code in
the pointed metric space `(X, 0)` via `StrongDual.toPointedLipschitzFun`. -/
theorem IsFunctionalCode.isMetricCode {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) :
    IsMetricCode (0 : X) θ (fun j ↦ StrongDual.toPointedLipschitzFun (f j)) τ :=
  ⟨fun j ↦ by rw [StrongDual.norm_toPointedLipschitzFun, hcode.norm_dual_eq_one j],
   fun j ↦ by rw [dist_zero_right, hcode.norm_vec_eq_one j],
   hcode.apply_self, fun _ _ hjk ↦ hcode.apply_le_cos hjk⟩

/-- Every pairing `f j (τ k)` in an `(n, θ)`-functional code has absolute value at most `1`. -/
theorem IsFunctionalCode.abs_apply_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (j k : Fin n) : |f j (τ k)| ≤ 1 := by
  simpa only [Real.norm_eq_abs, hcode.norm_dual_eq_one j, hcode.norm_vec_eq_one k, mul_one] using
    (f j).le_opNorm (τ k)

/-- Every pairing `f j (τ k)` in an `(n, θ)`-functional code lies in `[-1, 1]`. -/
theorem IsFunctionalCode.apply_mem_Icc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (j k : Fin n) : f j (τ k) ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (hcode.abs_apply_le_one j k)

/-- Every off-diagonal pairing `f j (τ k)` (`j ≠ k`) in an `(n, θ)`-functional code lies in
`[-1, Real.cos θ]`. -/
theorem IsFunctionalCode.apply_mem_Icc_cos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) {j k : Fin n} (hjk : j ≠ k) :
    f j (τ k) ∈ Set.Icc (-1 : ℝ) (Real.cos θ) :=
  ⟨(hcode.apply_mem_Icc j k).1, hcode.apply_le_cos hjk⟩

/-- Both `τ` and `f` in an `(n, θ)`-functional code are injective whenever `Real.cos θ < 1`. -/
theorem IsFunctionalCode.injective_of_cos_lt_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (hcos : Real.cos θ < 1) :
    Function.Injective τ ∧ Function.Injective f := by
  obtain ⟨hτ, hf⟩ := hcode.isMetricCode.injective_of_cos_lt_one hcos
  exact ⟨hτ, fun j k hjk ↦ hf (by simp only [hjk])⟩

/-- Reindexing along an equivalence `e : Fin m ≃ Fin n` preserves `IsFunctionalCode`. -/
theorem IsFunctionalCode.comp_equiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (e : Fin m ≃ Fin n) :
    IsFunctionalCode θ (f ∘ e) (τ ∘ e) :=
  ⟨fun j ↦ hcode.norm_dual_eq_one (e j), fun j ↦ hcode.norm_vec_eq_one (e j),
   fun j ↦ hcode.apply_self (e j), fun _ _ hjk ↦ hcode.apply_le_cos (e.injective.ne hjk)⟩

/-- Monotonicity of `IsFunctionalCode` in the threshold `Real.cos θ`. -/
theorem IsFunctionalCode.mono_cos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ₁ θ₂ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ₁ f τ) (hcos : Real.cos θ₁ ≤ Real.cos θ₂) :
    IsFunctionalCode θ₂ f τ :=
  ⟨hcode.norm_dual_eq_one, hcode.norm_vec_eq_one, hcode.apply_self,
   fun _ _ hjk ↦ (hcode.apply_le_cos hjk).trans hcos⟩

/-- Transporting an `(n, θ)`-functional code along a surjective `ℝ`-linear isometry
`T : X ≃ₗᵢ[ℝ] Y` preserves `IsFunctionalCode`. -/
theorem IsFunctionalCode.comp_linearIsometryEquiv {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ X] [NormedSpace ℝ Y] {n : ℕ} {θ : ℝ}
    {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hcode : IsFunctionalCode θ f τ) (T : X ≃ₗᵢ[ℝ] Y) :
    IsFunctionalCode θ
      (fun j ↦ (f j).comp T.symm.toLinearIsometry.toContinuousLinearMap)
      (fun j ↦ T (τ j)) := by
  refine ⟨fun j ↦ ?_, fun j ↦ (T.norm_map (τ j)).trans (hcode.norm_vec_eq_one j),
    fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · let g : StrongDual ℝ Y := (f j).comp T.symm.toLinearIsometry.toContinuousLinearMap
    change ‖g‖ = 1
    apply le_antisymm
    · refine g.opNorm_le_bound zero_le_one fun y ↦ ?_
      calc
        ‖f j (T.symm y)‖ ≤ ‖f j‖ * ‖T.symm y‖ := (f j).le_opNorm (T.symm y)
        _ = 1 * ‖y‖ := by rw [hcode.norm_dual_eq_one j, T.symm.norm_map]
    · rw [← hcode.norm_dual_eq_one j]
      refine (f j).opNorm_le_bound (norm_nonneg g) fun x ↦ ?_
      have hx : f j x = g (T x) := by
        change f j x = f j (T.symm (T x)); rw [T.symm_apply_apply]
      rw [hx]
      exact (g.le_opNorm (T x)).trans_eq (by rw [T.norm_map])
  · change f j (T.symm (T (τ j))) = 1; rw [T.symm_apply_apply, hcode.apply_self j]
  · change f j (T.symm (T (τ k))) ≤ Real.cos θ
    rw [T.symm_apply_apply]
    exact hcode.apply_le_cos hjk

/-- Existence of an `(n, θ)`-functional code in a real normed space `X`. -/
@[expose]
def AdmitsFunctionalCode (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) (θ : ℝ) : Prop :=
  ∃ (f : Fin n → StrongDual ℝ X) (τ : Fin n → X), IsFunctionalCode θ f τ

/-- Definitional unfolding of `AdmitsFunctionalCode`. -/
theorem admitsFunctionalCode_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) (θ : ℝ) :
    AdmitsFunctionalCode X n θ ↔
      ∃ (f : Fin n → StrongDual ℝ X) (τ : Fin n → X), IsFunctionalCode θ f τ :=
  Iff.rfl

@[simp, grind =]
theorem admitsFunctionalCode_iff (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) (θ : ℝ) :
    AdmitsFunctionalCode X n θ ↔
      ∃ (f : Fin n → StrongDual ℝ X) (τ : Fin n → X), IsFunctionalCode θ f τ :=
  Iff.rfl

/-- Every real normed space `X` admits the empty `0`-point functional code. -/
theorem admitsFunctionalCode_zero (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (θ : ℝ) :
    AdmitsFunctionalCode X 0 θ :=
  ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩

/-- Every admissible functional code size in `X` is an admissible metric code size in `(X, 0)`. -/
theorem AdmitsFunctionalCode.admitsMetricCode {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} (hadm : AdmitsFunctionalCode X n θ) :
    AdmitsMetricCode X 0 n θ := by
  obtain ⟨f, τ, hcode⟩ := hadm
  exact ⟨fun j ↦ StrongDual.toPointedLipschitzFun (f j), τ, hcode.isMetricCode⟩

/-- Supremum of cardinalities `n` for which `X` admits an `(n, θ)`-functional code. -/
@[expose]
noncomputable def functionalCodeMax (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (θ : ℝ) : ℕ :=
  sSup {n : ℕ | AdmitsFunctionalCode X n θ}

/-- Definitional formula for `functionalCodeMax`. -/
theorem functionalCodeMax_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (θ : ℝ) :
    functionalCodeMax X θ = sSup {n : ℕ | AdmitsFunctionalCode X n θ} := rfl

/-- Upper-bound elimination principle for `functionalCodeMax`. -/
theorem functionalCodeMax_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : ℕ} {θ : ℝ} (hB : ∀ n : ℕ, AdmitsFunctionalCode X n θ → n ≤ B) :
    functionalCodeMax X θ ≤ B :=
  csSup_le ⟨0, admitsFunctionalCode_zero X θ⟩ hB

/-- Any admissible functional code size gives a lower bound on `functionalCodeMax` whenever the set
of admissible code sizes is bounded above. -/
theorem le_functionalCodeMax {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} (hbdd : BddAbove {k : ℕ | AdmitsFunctionalCode X k θ})
    (hadm : AdmitsFunctionalCode X n θ) :
    n ≤ functionalCodeMax X θ :=
  le_csSup hbdd hadm

/-- The functional kissing number of a real normed space `X`, corresponding to the functional code
problem at `θ = π / 3`. -/
@[expose]
noncomputable def functionalKissingNumber (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ℕ :=
  functionalCodeMax X (Real.pi / 3)

/-- Definitional formula for `functionalKissingNumber`. -/
theorem functionalKissingNumber_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    functionalKissingNumber X = functionalCodeMax X (Real.pi / 3) := rfl

/-- The functional kissing number equals `functionalCodeMax X (Real.pi / 3)`. -/
theorem functionalKissingNumber_eq_functionalCodeMax (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    functionalKissingNumber X = functionalCodeMax X (Real.pi / 3) := rfl

end FunctionalCode

/-! ### 2. Examples in Finite-Dimensional Banach and Hilbert Spaces -/

section Examples

/-- Any Auerbach system `(τ, f)` in a real normed space `X` defines an `(n, θ)`-functional code
whenever `0 ≤ Real.cos θ` (in particular, for `θ ∈ [0, π / 2]`). -/
theorem isFunctionalCode_of_isAuerbachSystem {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hauer : NormedSpace.IsAuerbachSystem ℝ τ f) (hcos : 0 ≤ Real.cos θ) :
    IsFunctionalCode θ f τ :=
  ⟨hauer.norm_dual, hauer.norm_vec, hauer.apply_self,
   fun _ _ hjk ↦ (hauer.apply_ne hjk).trans_le hcos⟩

/-- By the Auerbach-Taylor theorem (`NormedSpace.exists_isAuerbachSystem`), every
finite-dimensional real normed space `X` admits a `(Module.finrank ℝ X, θ)`-functional code
whenever `0 ≤ Real.cos θ`. -/
theorem admitsFunctionalCode_finrank_of_finiteDimensional (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {θ : ℝ} (hcos : 0 ≤ Real.cos θ) :
    AdmitsFunctionalCode X (Module.finrank ℝ X) θ := by
  obtain ⟨b, f, hbf⟩ := NormedSpace.exists_isAuerbachSystem ℝ X
  exact ⟨f, b, isFunctionalCode_of_isAuerbachSystem hbf hcos⟩

/-- Every finite-dimensional real normed space `X` admits a kissing configuration of cardinality
`Module.finrank ℝ X`. -/
theorem admitsFunctionalCode_finrank_kissing_of_finiteDimensional (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    AdmitsFunctionalCode X (Module.finrank ℝ X) (Real.pi / 3) :=
  admitsFunctionalCode_finrank_of_finiteDimensional X (by rw [Real.cos_pi_div_three]; norm_num)

/-- Standard Auerbach basis on `EuclideanSpace ℝ (Fin 2)` used as a concrete counterexample at
`θ = π`. -/
theorem isAuerbachSystem_euclidean_single_two :
    NormedSpace.IsAuerbachSystem ℝ
      (fun j : Fin 2 ↦ EuclideanSpace.single j (1 : ℝ))
      (fun j : Fin 2 ↦
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single j 1)) := by
  rw [NormedSpace.isAuerbachSystem_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · simp
  · simp
  · simp [InnerProductSpace.toDual_apply_apply]
  · rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    simp [hjk.symm]

/-- Counterexample showing that the `0 ≤ Real.cos θ` condition is necessary in the Auerbach-system
example: the standard Auerbach basis on `EuclideanSpace ℝ (Fin 2)` satisfies
`NormedSpace.IsAuerbachSystem` with `π ∈ [0, 2π)`, yet fails to be a `(2, π)`-functional code
because off-diagonal pairings equal `0 > -1 = Real.cos π`. -/
theorem not_isFunctionalCode_auerbach_pi :
    let τ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
    let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun j ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (τ j)
    NormedSpace.IsAuerbachSystem ℝ τ f ∧
    Real.pi ∈ Set.Ico 0 (2 * Real.pi) ∧
    ¬ IsFunctionalCode Real.pi f τ := by
  dsimp only
  refine ⟨isAuerbachSystem_euclidean_single_two, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
    fun hcode ↦ ?_⟩
  have hle := hcode.apply_le_cos (j := (0 : Fin 2)) (k := 1) (by decide)
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left] at hle
  simp at hle
  linarith

/-- Any equiangular family of unit vectors in a real inner product space `H` with off-diagonal
inner product magnitude `γ ≤ Real.cos θ` forms an `(n, θ)`-spherical code. -/
theorem isSphericalCode_of_equiangular {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {θ : ℝ} {τ : Fin n → H}
    (hunit : ∀ j : Fin n, ‖τ j‖ = 1)
    (hequi : ∃ γ : ℝ, 0 ≤ γ ∧ (∀ j k : Fin n, j ≠ k → |⟪τ j, τ k⟫| = γ) ∧ γ ≤ Real.cos θ) :
    InnerProductGeometry.IsSphericalCode θ τ := by
  obtain ⟨γ, _, hγ, hcos⟩ := hequi
  exact ⟨hunit, fun j k hjk ↦ (le_abs_self _).trans ((hγ j k hjk).trans_le hcos)⟩

/-- Any equiangular family of unit vectors in a real Hilbert space `H` with off-diagonal inner
product magnitude `γ ≤ Real.cos θ` induces an `(n, θ)`-functional code via
`InnerProductSpace.toDual ℝ H`. -/
theorem isFunctionalCode_of_equiangular {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} {θ : ℝ} {τ : Fin n → H}
    (hunit : ∀ j : Fin n, ‖τ j‖ = 1)
    (hequi : ∃ γ : ℝ, 0 ≤ γ ∧ (∀ j k : Fin n, j ≠ k → |⟪τ j, τ k⟫| = γ) ∧ γ ≤ Real.cos θ) :
    IsFunctionalCode θ (fun j ↦ InnerProductSpace.toDual ℝ H (τ j)) τ := by
  have hs := isSphericalCode_of_equiangular hunit hequi
  exact ⟨fun j ↦ by rw [LinearIsometryEquiv.norm_map, hunit j], hunit,
    fun j ↦ by rw [InnerProductSpace.toDual_apply_apply, hs.inner_self_eq_one j],
    fun j k hjk ↦ by rw [InnerProductSpace.toDual_apply_apply]; exact hs.inner_le_cos hjk⟩

/-- Any orthonormal family `τ : Fin n → H` in a real inner product space `H` forms an
`(n, π / 2)`-spherical code. -/
theorem isSphericalCode_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {τ : Fin n → H} (hortho : Orthonormal ℝ τ) :
    InnerProductGeometry.IsSphericalCode (Real.pi / 2) τ :=
  isSphericalCode_of_equiangular hortho.1
    ⟨0, le_rfl, fun _ _ hjk ↦ by simp [hortho.2 hjk], by simp⟩

/-- Any orthonormal family `τ : Fin n → H` in a real Hilbert space `H` induces an
`(n, π / 2)`-functional code via `InnerProductSpace.toDual ℝ H`. -/
theorem isFunctionalCode_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} {τ : Fin n → H} (hortho : Orthonormal ℝ τ) :
    IsFunctionalCode (Real.pi / 2) (fun j ↦ InnerProductSpace.toDual ℝ H (τ j)) τ :=
  isFunctionalCode_of_equiangular hortho.1
    ⟨0, le_rfl, fun _ _ hjk ↦ by simp [hortho.2 hjk], by simp⟩

/-- Any `OrthonormalBasis (Fin d) ℝ H` of a real inner product space `H` forms a
`(d, π / 2)`-spherical code. -/
theorem isSphericalCode_of_orthonormalBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ H) :
    InnerProductGeometry.IsSphericalCode (Real.pi / 2) b :=
  isSphericalCode_of_orthonormal b.orthonormal

/-- Any `OrthonormalBasis (Fin d) ℝ H` of a real Hilbert space `H` induces a
`(d, π / 2)`-functional code via `InnerProductSpace.toDual ℝ H`. -/
theorem isFunctionalCode_of_orthonormalBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ H) :
    IsFunctionalCode (Real.pi / 2) (fun j ↦ InnerProductSpace.toDual ℝ H (b j)) b :=
  isFunctionalCode_of_orthonormal b.orthonormal

/-- Any family of unit vectors in a real inner product space `H` (in particular, any finite
normalized tight frame) whose off-diagonal inner products are at most `Real.cos θ` forms an
`(n, θ)`-spherical code. -/
theorem isSphericalCode_of_unit_vectors {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {θ : ℝ} {τ : Fin n → H}
    (hunit : ∀ j : Fin n, ‖τ j‖ = 1)
    (hoff : ∀ j k : Fin n, j ≠ k → ⟪τ j, τ k⟫ ≤ Real.cos θ) :
    InnerProductGeometry.IsSphericalCode θ τ :=
  ⟨hunit, hoff⟩

/-- Any family of unit vectors in a real Hilbert space `H` whose off-diagonal inner products are at
most `Real.cos θ` induces an `(n, θ)`-functional code via `InnerProductSpace.toDual ℝ H`. -/
theorem isFunctionalCode_of_unit_vectors {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} {θ : ℝ} {τ : Fin n → H}
    (hunit : ∀ j : Fin n, ‖τ j‖ = 1)
    (hoff : ∀ j k : Fin n, j ≠ k → ⟪τ j, τ k⟫ ≤ Real.cos θ) :
    IsFunctionalCode θ (fun j ↦ InnerProductSpace.toDual ℝ H (τ j)) τ := by
  have hs := isSphericalCode_of_unit_vectors hunit hoff
  exact ⟨fun j ↦ by rw [LinearIsometryEquiv.norm_map, hunit j], hunit,
    fun j ↦ by rw [InnerProductSpace.toDual_apply_apply, hs.inner_self_eq_one j],
    fun j k hjk ↦ by rw [InnerProductSpace.toDual_apply_apply]; exact hs.inner_le_cos hjk⟩

private lemma offDiag_pair_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩

/-- Finite-maximum form of the unit-vector spherical code construction for `2 ≤ n` using
`Finset.sup'` over all off-diagonal index pairs `(j, k)` with `j ≠ k`. -/
theorem isSphericalCode_of_unit_vectors_sup' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} {τ : Fin n → H}
    (hunit : ∀ j : Fin n, ‖τ j‖ = 1)
    (hmax : ∀ hne : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).Nonempty,
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).sup' hne (fun p ↦ ⟪τ p.1, τ p.2⟫) ≤
        Real.cos θ) :
    InnerProductGeometry.IsSphericalCode θ τ := by
  refine isSphericalCode_of_unit_vectors hunit fun j k hjk ↦ ?_
  have hmem : (j, k) ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2 := by simp [hjk]
  exact (Finset.le_sup' (fun p : Fin n × Fin n ↦ ⟪τ p.1, τ p.2⟫) hmem).trans
    (hmax (offDiag_pair_nonempty hn))

/-- Finite-maximum form of the unit-vector functional code construction for `2 ≤ n` using
`Finset.sup'` over all off-diagonal index pairs `(j, k)` with `j ≠ k`. -/
theorem isFunctionalCode_of_unit_vectors_sup' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} {τ : Fin n → H}
    (hunit : ∀ j : Fin n, ‖τ j‖ = 1)
    (hmax : ∀ hne : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).Nonempty,
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).sup' hne (fun p ↦ ⟪τ p.1, τ p.2⟫) ≤
        Real.cos θ) :
    IsFunctionalCode θ (fun j ↦ InnerProductSpace.toDual ℝ H (τ j)) τ := by
  have hs := isSphericalCode_of_unit_vectors_sup' hn hunit hmax
  exact isFunctionalCode_of_unit_vectors hs.norm_eq_one fun _ _ hjk ↦ hs.inner_le_cos hjk

/-- Any bi-normalized family `f : Fin n → StrongDual ℝ X` and `τ : Fin n → X` (`‖f j‖ = 1`,
`‖τ j‖ = 1`, `f j (τ j) = 1`) whose off-diagonal pairings satisfy `f j (τ k) ≤ Real.cos θ` forms
an `(n, θ)`-functional code. -/
theorem isFunctionalCode_of_binormalized {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hf : ∀ j : Fin n, ‖f j‖ = 1) (hτ : ∀ j : Fin n, ‖τ j‖ = 1)
    (hdiag : ∀ j : Fin n, f j (τ j) = 1)
    (hoff : ∀ j k : Fin n, j ≠ k → f j (τ k) ≤ Real.cos θ) :
    IsFunctionalCode θ f τ :=
  ⟨hf, hτ, hdiag, hoff⟩

/-- Finite-maximum form of the bi-normalized functional code construction for `2 ≤ n` using
`Finset.sup'` over all off-diagonal index pairs `(j, k)` with `j ≠ k`. -/
theorem isFunctionalCode_of_binormalized_sup' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} {f : Fin n → StrongDual ℝ X} {τ : Fin n → X}
    (hf : ∀ j : Fin n, ‖f j‖ = 1) (hτ : ∀ j : Fin n, ‖τ j‖ = 1)
    (hdiag : ∀ j : Fin n, f j (τ j) = 1)
    (hmax : ∀ hne : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).Nonempty,
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).sup' hne (fun p ↦ f p.1 (τ p.2)) ≤
        Real.cos θ) :
    IsFunctionalCode θ f τ := by
  refine isFunctionalCode_of_binormalized hf hτ hdiag fun j k hjk ↦ ?_
  have hmem : (j, k) ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2 := by simp [hjk]
  exact (Finset.le_sup' (fun p : Fin n × Fin n ↦ f p.1 (τ p.2)) hmem).trans
    (hmax (offDiag_pair_nonempty hn))

/-- Counterexample showing that normalization `‖f j‖ = 1`, `‖τ j‖ = 1` together with the
off-diagonal inequality `f j (τ k) ≤ Real.cos θ` (`j ≠ k`) does not suffice for
`IsFunctionalCode` without the diagonal condition `f j (τ j) = 1`: negating the dual
functionals of the standard orthonormal basis on `EuclideanSpace ℝ (Fin 2)` at `θ = π / 2`
satisfies all three other conditions while `f 0 (τ 0) = -1 ≠ 1`. -/
theorem not_isFunctionalCode_without_diagonal_one :
    let τ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
    let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun j ↦ -(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (τ j))
    (∀ j : Fin 2, ‖f j‖ = 1) ∧
    (∀ j : Fin 2, ‖τ j‖ = 1) ∧
    (∀ j k : Fin 2, j ≠ k → f j (τ k) ≤ Real.cos (Real.pi / 2)) ∧
    ¬ IsFunctionalCode (Real.pi / 2) f τ := by
  dsimp only
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_, fun hcode ↦ ?_⟩
  · simp [norm_neg]
  · simp
  · simp only [neg_apply, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_left]
    simp [hjk.symm]
  · have hself := hcode.apply_self (0 : Fin 2)
    simp only [neg_apply, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_left] at hself
    norm_num at hself

end Examples

/-! ### 3. Riesz Representation Equivalence in Real Hilbert Spaces and `ℝ^d` -/

section RieszEquivalence

/-- **Riesz uniqueness in real Hilbert spaces**: in any `(n, θ)`-functional code `(f, τ)` in a
real Hilbert space `H`, each dual functional `f j` is uniquely determined as the Riesz dual of
`τ j`. -/
theorem IsFunctionalCode.eq_toDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n : ℕ} {θ : ℝ} {f : Fin n → StrongDual ℝ H} {τ : Fin n → H}
    (hcode : IsFunctionalCode θ f τ) (j : Fin n) :
    f j = InnerProductSpace.toDual ℝ H (τ j) := by
  let w : H := (InnerProductSpace.toDual ℝ H).symm (f j)
  have hw_norm : ‖w‖ = 1 := by
    simp only [w, LinearIsometryEquiv.norm_map, hcode.norm_dual_eq_one j]
  have hinner : ⟪τ j, w⟫ = 1 := by
    calc
      ⟪τ j, w⟫ = ⟪w, τ j⟫ := real_inner_comm _ _
      _ = InnerProductSpace.toDual ℝ H w (τ j) :=
        (InnerProductSpace.toDual_apply_apply (x := w) (y := τ j)).symm
      _ = f j (τ j) := by simp [w]
      _ = 1 := hcode.apply_self j
  have hsub_sq : ‖τ j - w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hcode.norm_vec_eq_one j, hw_norm, hinner]; ring
  have hsub : τ j = w := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))
  calc
    f j = InnerProductSpace.toDual ℝ H w := by simp [w]
    _ = InnerProductSpace.toDual ℝ H (τ j) := by rw [← hsub]

/-- Every `(n, θ)`-functional code `(f, τ)` in a real Hilbert space `H` yields an
`(n, θ)`-spherical code `τ`. -/
theorem IsFunctionalCode.isSphericalCode {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} {θ : ℝ}
    {f : Fin n → StrongDual ℝ H} {τ : Fin n → H}
    (hcode : IsFunctionalCode θ f τ) :
    InnerProductGeometry.IsSphericalCode θ τ := by
  refine ⟨hcode.norm_vec_eq_one, fun j k hjk ↦ ?_⟩
  have hle := hcode.apply_le_cos hjk
  rwa [hcode.eq_toDual j, InnerProductSpace.toDual_apply_apply] at hle

/-- Every `(n, θ)`-spherical code `τ` in a real Hilbert space `H` induces an `(n, θ)`-functional
code `(fun j ↦ InnerProductSpace.toDual ℝ H (τ j), τ)`. -/
theorem isFunctionalCode_toDual_of_isSphericalCode {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} {θ : ℝ} {τ : Fin n → H}
    (hcode : InnerProductGeometry.IsSphericalCode θ τ) :
    IsFunctionalCode θ (fun j ↦ InnerProductSpace.toDual ℝ H (τ j)) τ :=
  ⟨fun j ↦ by rw [LinearIsometryEquiv.norm_map, hcode.norm_eq_one j], hcode.norm_eq_one,
   fun j ↦ by rw [InnerProductSpace.toDual_apply_apply, hcode.inner_self_eq_one j],
   fun j k hjk ↦ by rw [InnerProductSpace.toDual_apply_apply]; exact hcode.inner_le_cos hjk⟩

/-- Full Riesz characterization of `(n, θ)`-functional codes in any real Hilbert space `H`:
`(f, τ)` is an `(n, θ)`-functional code if and only if `f j = InnerProductSpace.toDual ℝ H (τ j)`
for every `j` and `τ` is an `(n, θ)`-spherical code. -/
theorem isFunctionalCode_iff_toDual_and_isSphericalCode {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} {θ : ℝ}
    {f : Fin n → StrongDual ℝ H} {τ : Fin n → H} :
    IsFunctionalCode θ f τ ↔
      (∀ j : Fin n, f j = InnerProductSpace.toDual ℝ H (τ j)) ∧
        InnerProductGeometry.IsSphericalCode θ τ := by
  refine ⟨fun h ↦ ⟨h.eq_toDual, h.isSphericalCode⟩, ?_⟩
  rintro ⟨hf, hs⟩
  obtain rfl : f = fun j ↦ InnerProductSpace.toDual ℝ H (τ j) := funext hf
  exact isFunctionalCode_toDual_of_isSphericalCode hs

/-- In Euclidean space `EuclideanSpace ℝ (Fin d)`, `(f, τ)` is an `(n, θ)`-functional code if and
only if `f j` is the Euclidean Riesz dual of `τ j` for every `j` and `τ` is a
`(d, n, θ)`-spherical code. -/
theorem isFunctionalCode_euclidean_iff (d n : ℕ) (θ : ℝ)
    (f : Fin n → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (τ : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsFunctionalCode θ f τ ↔
      (∀ j : Fin n, f j = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (τ j)) ∧
        IsEuclideanSphericalCode d n θ τ :=
  isFunctionalCode_iff_toDual_and_isSphericalCode (H := EuclideanSpace ℝ (Fin d))

/-- Existence of an `(n, θ)`-functional code in `EuclideanSpace ℝ (Fin d)` is equivalent to
existence of a `(d, n, θ)`-spherical code. -/
theorem admitsFunctionalCode_euclidean_iff (d n : ℕ) (θ : ℝ) :
    AdmitsFunctionalCode (EuclideanSpace ℝ (Fin d)) n θ ↔
      InnerProductGeometry.AdmitsSphericalCode d n θ := by
  constructor
  · rintro ⟨f, τ, hcode⟩
    exact ⟨τ, hcode.isSphericalCode⟩
  · rintro ⟨τ, hcode⟩
    exact ⟨fun j ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (τ j), τ,
      isFunctionalCode_toDual_of_isSphericalCode (H := EuclideanSpace ℝ (Fin d)) hcode⟩

/-- In Euclidean space `EuclideanSpace ℝ (Fin d)`, the maximum functional code size equals the
classical maximum spherical code size `A(d, θ)`. -/
theorem functionalCodeMax_euclidean_eq (d : ℕ) (θ : ℝ) :
    functionalCodeMax (EuclideanSpace ℝ (Fin d)) θ = euclideanSphericalCodeMax d θ := by
  simp only [functionalCodeMax_def, euclideanSphericalCodeMax_def,
    InnerProductGeometry.sphericalCodeMax_def, admitsFunctionalCode_euclidean_iff]

/-- In Euclidean space `EuclideanSpace ℝ (Fin d)`, the functional kissing number equals the
classical Euclidean kissing number `K(d)`. -/
theorem functionalKissingNumber_euclidean_eq (d : ℕ) :
    functionalKissingNumber (EuclideanSpace ℝ (Fin d)) = euclideanKissingNumber d :=
  functionalCodeMax_euclidean_eq d (Real.pi / 3)

end RieszEquivalence

end Papers.arxiv_2411_05047
