module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Agliari, Domenico Luongo, Alberto
   Fachechi, "A spectral approach to Hebbian-like neural networks", arXiv:2401.16114,
   https://arxiv.org/abs/2401.16114, DOI: https://doi.org/10.1016/j.amc.2024.128689. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Topology.Instances.Matrix
public import Papers.arxiv_2401_16114.Defs

/-!
# Dreaming Coupling Evolution, Eigenvalue Streaming, and Projector Limit

Finite-`N` algebraic, differential, spectral, and large-time properties of `dreamingCouplingMatrix`
from Elena Agliari, Alberto Fachechi, and Domenico Luongo, *A spectral approach to Hebbian-like
neural networks* (`arXiv:2401.16114v1`), formalized under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2401_16114.dreamingCouplingMatrix_eq_hebbian_mul_inv`,
  `Papers.arxiv_2401_16114.dreamingCouplingMatrix_eq_inv_mul_hebbian`,
  `Papers.arxiv_2401_16114.posSemidef_dreamingCouplingMatrix`,
  `Papers.arxiv_2401_16114.commute_dreamingCouplingMatrix`
* `Papers.arxiv_2401_16114.hasDerivAt_dreamingCouplingMatrix`,
  `Papers.arxiv_2401_16114.hasDerivAt_basicCouplingMatrix`,
  `Papers.arxiv_2401_16114.hasDerivAt_supervisedCouplingMatrix`,
  `Papers.arxiv_2401_16114.hasDerivAt_unsupervisedCouplingMatrix`
* `Papers.arxiv_2401_16114.hasDerivAt_eigenvalueStream`,
  `Papers.arxiv_2401_16114.hasDerivAt_eigenvalue_of_eigenpair`,
  `Papers.arxiv_2401_16114.eigenspace_dreamingCouplingMatrix`,
  `Papers.arxiv_2401_16114.span_eq_eigenspace_dreamingCouplingMatrix`,
  `Papers.arxiv_2401_16114.bijOn_spectrum_dreamingCouplingMatrix`,
  `Papers.arxiv_2401_16114.eigenvalues₀_dreamingCouplingMatrix`,
  `Papers.arxiv_2401_16114.spectralMeasure_dreamingCouplingMatrix`
* `Papers.arxiv_2401_16114.tendsto_dreamingCouplingMatrix_atTop_projector`,
  `Papers.arxiv_2401_16114.abs_basicCouplingMatrix_entry_le_one`

## Source correspondence
* `AFL_RMT_2023_AMC.tex` (`arXiv:2401.16114v1`): lines 132 & 343
  (projector limit), Lemma 1 (`\label{lem:1}`,
  lines 200–211), Remark 2 (lines 221–223), Appendix A0 (`\label{app:A0}`, lines 581–642), and
  Remark 8 (line 807).

## Formalization Notes
None in the results formalized in this module.
-/

public section

namespace Papers.arxiv_2401_16114

open MeasureTheory ProbabilityTheory Filter Topology Unitary TauCeti.Probability
open scoped Matrix Matrix.Norms.Elementwise

/-! ### Analytic and differential properties of the eigenvalue streaming map -/

/-- For `0 ≤ t` and `0 ≤ x`, the streamed eigenvalue `eigenvalueStream t x` is nonnegative. -/
theorem eigenvalueStream_nonneg {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ eigenvalueStream t x := by rw [eigenvalueStream_def]; positivity

/-- Denominator identity `1 + t * (1 - eigenvalueStream t x) = (1 + t) / (1 + t * x)`. -/
theorem one_add_mul_one_sub_eigenvalueStream {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    1 + t * (1 - eigenvalueStream t x) = (1 + t) / (1 + t * x) := by
  have hden : 0 < 1 + t * x := by positivity
  rw [eigenvalueStream_def]; field_simp [hden.ne']; ring

/-- `eigenvalueStream t` is strictly increasing on `[0, ∞)` for `0 ≤ t`. -/
theorem strictMonoOn_eigenvalueStream {t : ℝ} (ht : 0 ≤ t) :
    StrictMonoOn (eigenvalueStream t) (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  have hdx : 0 < 1 + t * x := by positivity
  have hdy : 0 < 1 + t * y := by positivity
  have hdiff : eigenvalueStream t y - eigenvalueStream t x =
      (1 + t) * (y - x) / ((1 + t * x) * (1 + t * y)) := by
    rw [eigenvalueStream_def, eigenvalueStream_def]; field_simp [hdx.ne', hdy.ne']; ring
  have hsub : 0 < y - x := sub_pos.mpr hxy
  have hpos : 0 < (1 + t) * (y - x) / ((1 + t * x) * (1 + t * y)) := by positivity
  linarith

/-- Continuity of `eigenvalueStream t` on `[0, ∞)` for `0 ≤ t`. -/
theorem continuousOn_eigenvalueStream {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (eigenvalueStream t) (Set.Ici 0) := by
  rw [funext (eigenvalueStream_def t)]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x (hx : 0 ≤ x) ↦ by positivity

private theorem measurable_eigenvalueStream_aux (t : ℝ) : Measurable (eigenvalueStream t) := by
  rw [funext (eigenvalueStream_def t)]; fun_prop

/-- Scalar Riccati ODE for `s ↦ eigenvalueStream s lam0` when `0 ≤ t` and `0 ≤ lam0`. -/
theorem hasDerivAt_eigenvalueStream {t lam0 : ℝ} (ht : 0 ≤ t) (hlam0 : 0 ≤ lam0) :
    HasDerivAt (fun s ↦ eigenvalueStream s lam0)
      ((eigenvalueStream t lam0 - eigenvalueStream t lam0 ^ 2) / (1 + t)) t := by
  have ht1 : (0 : ℝ) < 1 + t := by positivity
  have hden : (0 : ℝ) < 1 + t * lam0 := by positivity
  have hnum : HasDerivAt (fun s : ℝ ↦ (1 + s) * lam0) lam0 t := by
    simpa using ((hasDerivAt_id t).const_add 1).mul_const lam0
  have hden' : HasDerivAt (fun s : ℝ ↦ 1 + s * lam0) lam0 t := by
    simpa using ((hasDerivAt_id t).mul_const lam0).const_add 1
  rw [funext fun s ↦ eigenvalueStream_def s lam0]
  convert hnum.div hden' hden.ne' using 1; rw [eigenvalueStream_def]; field_simp [ht1.ne', hden.ne']
private theorem eigenvalueStream_le_tangent {t x m : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hm : 0 ≤ m) :
    eigenvalueStream t x ≤ eigenvalueStream t m + ((1 + t) / (1 + t * m) ^ 2) * (x - m) := by
  have hdx : 0 < 1 + t * x := by positivity
  have hdm : 0 < 1 + t * m := by positivity
  have hdiff : eigenvalueStream t m + ((1 + t) / (1 + t * m) ^ 2) * (x - m) -
      eigenvalueStream t x = t * (1 + t) * (x - m) ^ 2 / ((1 + t * x) * (1 + t * m) ^ 2) := by
    rw [eigenvalueStream_def, eigenvalueStream_def]; field_simp [hdx.ne', hdm.ne']; ring
  have hnonneg : 0 ≤ t * (1 + t) * (x - m) ^ 2 / ((1 + t * x) * (1 + t * m) ^ 2) := by positivity
  linarith

/-! ### Internal rational functional calculus for positive semidefinite matrices -/

private noncomputable def rationalDreamingMap {N : ℕ} (t : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ := (1 + t) • A * (1 + t • A)⁻¹
private theorem posDef_one_add_smul_of_posSemidef {κ : Type*} [Finite κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : (1 + t • A).PosDef := by
  cases nonempty_fintype κ; exact Matrix.PosDef.one.add_posSemidef (hA.smul ht)
private theorem eventually_posDef_one_add_smul_of_posSemidef {κ : Type*} [Finite κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ s : ℝ in 𝓝 t, (1 + s • A).PosDef := by
  cases nonempty_fintype κ
  have hopen : IsOpen {s : ℝ | ∀ i : κ, 0 < 1 + s * hA.isHermitian.eigenvalues i} := by
    rw [show {s : ℝ | ∀ i : κ, 0 < 1 + s * hA.isHermitian.eigenvalues i} =
      ⋂ i : κ, {s : ℝ | 0 < 1 + s * hA.isHermitian.eigenvalues i} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  have hmem : t ∈ {s : ℝ | ∀ i : κ, 0 < 1 + s * hA.isHermitian.eigenvalues i} := fun i ↦ by
    have := hA.eigenvalues_nonneg i; positivity
  filter_upwards [hopen.mem_nhds hmem] with s hs
  rw [show (1 : Matrix κ κ ℝ) + s • A = 1 - (-s) • A by simp [sub_eq_add_neg],
    hA.isHermitian.posDef_one_sub_smul_iff (-s)]; intro i; linarith [hs i]
private theorem rationalDreamingMap_eq_inv_mul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {s : ℝ}
    (hPos : (1 + s • A).PosDef) : rationalDreamingMap s A = (1 + s) • (1 + s • A)⁻¹ * A := by
  set B := (1 : Matrix (Fin N) (Fin N) ℝ) + s • A; let _ : Invertible B := hPos.isUnit.invertible
  have hBA : B * A = A * B := by
    simp only [B, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hcomm : A * B⁻¹ = B⁻¹ * A := by
    calc A * B⁻¹ = B⁻¹ * (B * A) * B⁻¹ := by
          rw [← Matrix.mul_assoc B⁻¹, Matrix.inv_mul_of_invertible, Matrix.one_mul]
      _ = B⁻¹ * A := by
          rw [hBA, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  change (1 + s) • A * B⁻¹ = (1 + s) • B⁻¹ * A; rw [smul_mul_assoc, smul_mul_assoc, hcomm]
private theorem rationalDreamingMap_eq_conjStarAlgAut {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) {s : ℝ} (hs : ∀ i : Fin N, 1 + s * hA.eigenvalues i ≠ 0) :
    rationalDreamingMap s A = conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ eigenvalueStream s (hA.eigenvalues i)) := by
  set U := hA.eigenvectorUnitary; set d := hA.eigenvalues
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) + s • A =
      conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ 1 + s * d i) := by
    rw [show (1 : Matrix (Fin N) (Fin N) ℝ) + s • A = 1 - (-s) • A by simp [sub_eq_add_neg]]
    simpa [d, neg_mul, sub_eq_add_neg] using hA.one_sub_smul_eq_conjStarAlgAut_diagonal (-s)
  set D := Matrix.diagonal fun i : Fin N ↦ 1 + s * d i
  set Dinv := Matrix.diagonal fun i : Fin N ↦ (1 + s * d i)⁻¹
  have hDDinv : D * Dinv = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D, Dinv, mul_inv_cancel₀ (hs i)]
    · simp [D, Dinv, hij]
  rw [rationalDreamingMap, h1, show (conjStarAlgAut ℝ _ U D)⁻¹ = conjStarAlgAut ℝ _ U Dinv from
    Matrix.inv_eq_right_inv (by rw [← map_mul, hDDinv, map_one])]
  conv_lhs => rw [show A = conjStarAlgAut ℝ _ U (Matrix.diagonal d) by
    simpa [d] using hA.spectral_theorem]
  rw [← map_smul, ← map_mul]; congr 1; ext i j
  by_cases hij : i = j <;> simp [Dinv, hij, eigenvalueStream_def, div_eq_mul_inv, mul_assoc]
private theorem posSemidef_rationalDreamingMap {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : (rationalDreamingMap t A).PosSemidef := by
  have hden : ∀ i : Fin N, 1 + t * hA.isHermitian.eigenvalues i ≠ 0 := fun i ↦ by
    have := hA.eigenvalues_nonneg i; positivity
  rw [rationalDreamingMap_eq_conjStarAlgAut hA.isHermitian hden, conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    eigenvalueStream_nonneg ht (hA.eigenvalues_nonneg i)).mul_mul_conjTranspose_same _
private theorem commute_rationalDreamingMap {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Commute (rationalDreamingMap t A) (rationalDreamingMap s A) := by
  have hdent : ∀ i : Fin N, 1 + t * hA.isHermitian.eigenvalues i ≠ 0 := fun i ↦ by
    have := hA.eigenvalues_nonneg i; positivity
  have hdens : ∀ i : Fin N, 1 + s * hA.isHermitian.eigenvalues i ≠ 0 := fun i ↦ by
    have := hA.eigenvalues_nonneg i; positivity
  rw [Commute, SemiconjBy, rationalDreamingMap_eq_conjStarAlgAut hA.isHermitian hdent,
    rationalDreamingMap_eq_conjStarAlgAut hA.isHermitian hdens, ← map_mul, ← map_mul]
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]
private theorem hasDerivAt_rationalDreamingMap {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun s ↦ rationalDreamingMap s A)
      ((1 / (1 + t)) • (rationalDreamingMap t A - rationalDreamingMap t A ^ 2)) t := by
  set hH := hA.isHermitian
  let L : (Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    ({ toFun := fun d ↦ conjStarAlgAut ℝ _ hH.eigenvectorUnitary (Matrix.diagonal d)
       map_add' := fun x y ↦ by
         rw [← map_add]; congr 1; exact (Matrix.diagonalLinearMap (Fin N) ℝ ℝ).map_add x y
       map_smul' := fun c x ↦ by
         have hd := (Matrix.diagonalLinearMap (Fin N) ℝ ℝ).map_smul c x
         exact (congrArg (conjStarAlgAut ℝ _ hH.eigenvectorUnitary) hd).trans (map_smul _ c _) } :
      (Fin N → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ).toContinuousLinearMap
  have heq_ev : (fun s ↦ rationalDreamingMap s A) =ᶠ[𝓝 t]
      (L ∘ fun s k ↦ eigenvalueStream s (hH.eigenvalues k)) := by
    filter_upwards [eventually_posDef_one_add_smul_of_posSemidef hA ht] with s hs
    refine rationalDreamingMap_eq_conjStarAlgAut hH fun k ↦ ?_
    rw [show (1 : Matrix (Fin N) (Fin N) ℝ) + s • A = 1 - (-s) • A by simp [sub_eq_add_neg],
      hH.posDef_one_sub_smul_iff (-s)] at hs; linarith [hs k]
  have hdent : ∀ k : Fin N, 1 + t * hH.eigenvalues k ≠ 0 := fun k ↦ by
    have := hA.eigenvalues_nonneg k; positivity
  have hJt := rationalDreamingMap_eq_conjStarAlgAut hH hdent
  have hJtsq : rationalDreamingMap t A ^ 2 = conjStarAlgAut ℝ _ hH.eigenvectorUnitary
      (Matrix.diagonal fun k ↦ eigenvalueStream t (hH.eigenvalues k) ^ 2) := by
    rw [sq, hJt, ← map_mul]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij, sq]
  have hrhs : (1 / (1 + t)) • (rationalDreamingMap t A - rationalDreamingMap t A ^ 2) =
      L (fun k ↦ (eigenvalueStream t (hH.eigenvalues k) -
        eigenvalueStream t (hH.eigenvalues k) ^ 2) / (1 + t)) := by
    change _ = conjStarAlgAut ℝ _ hH.eigenvectorUnitary _
    rw [hJtsq, hJt, ← map_sub, ← map_smul]; congr 1; ext i j
    by_cases hij : i = j <;> simp [hij, div_eq_inv_mul]
  rw [hrhs]
  have hd := hasDerivAt_pi.mpr fun k ↦ hasDerivAt_eigenvalueStream ht (hA.eigenvalues_nonneg k)
  exact (L.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq heq_ev
private theorem mulVec_rationalDreamingMap_eq_smul_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) {t lam0 : ℝ} (ht : 0 ≤ t) (hlam0 : 0 ≤ lam0) (v : Fin N → ℝ) :
    rationalDreamingMap t A *ᵥ v = eigenvalueStream t lam0 • v ↔ A *ᵥ v = lam0 • v := by
  set M := (1 : Matrix (Fin N) (Fin N) ℝ) + t • A
  let _ : Invertible M := (posDef_one_add_smul_of_posSemidef hA ht).isUnit.invertible
  have hMB : M * rationalDreamingMap t A = (1 + t) • A := by
    rw [rationalDreamingMap_eq_inv_mul (posDef_one_add_smul_of_posSemidef hA ht), smul_mul_assoc,
      mul_smul_comm, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have ht1 : 0 < 1 + t := by positivity
  have hden : 0 < 1 + t * lam0 := by positivity
  set c := (1 + t) / (1 + t * lam0); have hc : c ≠ 0 := div_ne_zero ht1.ne' hden.ne'
  have hc1 : 1 + t - eigenvalueStream t lam0 * t = c := by
    rw [eigenvalueStream_def]; dsimp [c]; field_simp [hden.ne']; ring
  have hc2 : eigenvalueStream t lam0 = c * lam0 := by rw [eigenvalueStream_def]; dsimp [c]; ring
  have hMv : M *ᵥ v = v + t • (A *ᵥ v) := by simp [M, Matrix.add_mulVec, Matrix.smul_mulVec]
  constructor <;> intro hv
  · have h1 := congrArg (M *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, hMB, Matrix.smul_mulVec, Matrix.mulVec_smul, hMv, smul_add,
      smul_smul] at h1
    have h3 : (1 + t - eigenvalueStream t lam0 * t) • (A *ᵥ v) = eigenvalueStream t lam0 • v := by
      rw [sub_smul, h1]; abel
    rw [hc1, hc2, mul_smul] at h3; exact (smul_right_inj hc).mp h3
  · have h3 : (1 + t - eigenvalueStream t lam0 * t) • (A *ᵥ v) = eigenvalueStream t lam0 • v := by
      rw [hc1, hc2, hv, mul_smul]
    have h4 : M *ᵥ (rationalDreamingMap t A *ᵥ v) = M *ᵥ (eigenvalueStream t lam0 • v) := by
      rw [Matrix.mulVec_mulVec, hMB, Matrix.smul_mulVec, Matrix.mulVec_smul, hMv, smul_add,
        smul_smul, ← h3, sub_smul]; abel
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible,
      Matrix.one_mul, Matrix.one_mulVec] using congrArg (M⁻¹ *ᵥ ·) h4
private theorem spectrum_rationalDreamingMap {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    spectrum ℝ (rationalDreamingMap t A) = eigenvalueStream t '' spectrum ℝ A := by
  set hH := hA.isHermitian
  have hden : ∀ i : Fin N, 1 + t * hH.eigenvalues i ≠ 0 := fun i ↦ by
    have := hA.eigenvalues_nonneg i; positivity
  rw [rationalDreamingMap_eq_conjStarAlgAut hH hden,
    AlgEquiv.spectrum_eq (conjStarAlgAut ℝ _ hH.eigenvectorUnitary),
    spectrum_diagonal, hH.spectrum_real_eq_range_eigenvalues, ← Set.range_comp]; rfl
private theorem bijOn_spectrum_rationalDreamingMap {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    Set.BijOn (eigenvalueStream t) (spectrum ℝ A) (spectrum ℝ (rationalDreamingMap t A)) := by
  rw [spectrum_rationalDreamingMap hA ht]
  refine ((strictMonoOn_eigenvalueStream ht).injOn.mono ?_).bijOn_image
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]; rintro _ ⟨i, rfl⟩
  exact hA.eigenvalues_nonneg i
private theorem eigenvalues₀_of_eq_rationalDreamingMap {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (hEq : B = rationalDreamingMap t A)
    (hB : B.IsHermitian) (i : Fin (Fintype.card (Fin N))) :
    hB.eigenvalues₀ i = eigenvalueStream t (hA.isHermitian.eigenvalues₀ i) := by
  subst hEq; set hH := hA.isHermitian
  have hden : ∀ j : Fin N, 1 + t * hH.eigenvalues j ≠ 0 := fun j ↦ by
    have := hA.eigenvalues_nonneg j; positivity
  have hchar : (rationalDreamingMap t A).charpoly =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (eigenvalueStream t (hH.eigenvalues j))) := by
    rw [rationalDreamingMap_eq_conjStarAlgAut hH hden, conjStarAlgAut_apply,
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]; simp [Matrix.charpoly_diagonal]
  have hroots : (rationalDreamingMap t A).charpoly.roots =
      Multiset.map (eigenvalueStream t ∘ hH.eigenvalues₀) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      rw [show (fun j : Fin N ↦ eigenvalueStream t (hH.eigenvalues j)) =
        (eigenvalueStream t ∘ hH.eigenvalues₀) ∘
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm by ext; rfl,
        ← Multiset.map_map]; congr 1; simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hanti : Antitone (eigenvalueStream t ∘ hH.eigenvalues₀) := fun a b hab ↦
    (strictMonoOn_eigenvalueStream ht).monotoneOn
      (hA.eigenvalues₀_nonneg b) (hA.eigenvalues₀_nonneg a) (hH.eigenvalues₀_antitone hab)
  have hsort : List.ofFn hB.eigenvalues₀ = List.ofFn (eigenvalueStream t ∘ hH.eigenvalues₀) := by
    rw [← hB.sort_roots_charpoly_eq_eigenvalues₀, show
      (rationalDreamingMap t A).charpoly.roots.map RCLike.re =
        (rationalDreamingMap t A).charpoly.roots by simp, hroots, Fin.univ_val_map,
      Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn
  exact congrFun (List.ofFn_inj.mp hsort) i
private theorem spectralMeasure_of_eq_rationalDreamingMap {N : ℕ} [NeZero N]
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (hEq : B = rationalDreamingMap t A) (hB : B.IsHermitian) : (B.spectralMeasure hB : Measure ℝ) =
      (A.spectralMeasure hA.isHermitian : Measure ℝ).map (eigenvalueStream t) := by
  have heig : hB.eigenvalues₀ = eigenvalueStream t ∘ hA.isHermitian.eigenvalues₀ :=
    funext (eigenvalues₀_of_eq_rationalDreamingMap hA ht hEq hB)
  rw [show B.spectralMeasure hB = (A.spectralMeasure hA.isHermitian).map (eigenvalueStream t) by
    rw [Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
      Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀, heig,
      ← map_empiricalMeasureOfFintype (measurable_eigenvalueStream_aux t)],
    MeasureTheory.ProbabilityMeasure.toMeasure_map]

/-! ### Positivity, invertibility, and push-through identity -/

section PushThrough
/-- Positive definiteness of `1 + t • correlationMatrix D X` for `0 < D` and `0 ≤ t`. -/
theorem posDef_one_add_smul_correlationMatrix {κ : Type*} {N : ℕ} [Finite κ] [DecidableEq κ]
    {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t) (X : Matrix κ (Fin N) ℝ) :
    (1 + t • correlationMatrix D X).PosDef :=
  posDef_one_add_smul_of_posSemidef (posSemidef_correlationMatrix hD.le X) ht
variable {κ : Type*} {N : ℕ} [Fintype κ]
/-- Invertibility (`IsUnit`) of `1 + t • correlationMatrix D X` for `0 < D` and `0 ≤ t`. -/
theorem isUnit_one_add_smul_correlationMatrix [DecidableEq κ] {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (X : Matrix κ (Fin N) ℝ) : IsUnit (1 + t • correlationMatrix D X) :=
  (posDef_one_add_smul_correlationMatrix hD ht X).isUnit
/-- Positive definiteness of `1 + t • hebbianCouplingMatrix D X` for `0 < D` and `0 ≤ t`. -/
theorem posDef_one_add_smul_hebbianCouplingMatrix {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (X : Matrix κ (Fin N) ℝ) : (1 + t • hebbianCouplingMatrix D X).PosDef :=
  posDef_one_add_smul_of_posSemidef (posSemidef_hebbianCouplingMatrix hD.le X) ht
/-- Invertibility (`IsUnit`) of `1 + t • hebbianCouplingMatrix D X` for `0 < D` and `0 ≤ t`. -/
theorem isUnit_one_add_smul_hebbianCouplingMatrix {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (X : Matrix κ (Fin N) ℝ) : IsUnit (1 + t • hebbianCouplingMatrix D X) :=
  (posDef_one_add_smul_hebbianCouplingMatrix hD ht X).isUnit
private theorem dreamingCouplingMatrix_eq_rationalDreamingMap_of_posDef [DecidableEq κ] {D s : ℝ}
    (X : Matrix κ (Fin N) ℝ) (hC : (1 + s • correlationMatrix D X).PosDef)
    (hJ0 : (1 + s • hebbianCouplingMatrix D X).PosDef) :
    dreamingCouplingMatrix D X s = rationalDreamingMap s (hebbianCouplingMatrix D X) := by
  set C := correlationMatrix D X; set J0 := hebbianCouplingMatrix D X
  let _ : Invertible (1 + s • C) := hC.isUnit.invertible
  let _ : Invertible (1 + s • J0) := hJ0.isUnit.invertible
  have hinter : J0 * Xᵀ = Xᵀ * C := by
    dsimp [J0, C]; rw [hebbianCouplingMatrix_def, correlationMatrix_def, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
  have hshift : (1 + s • J0) * Xᵀ = Xᵀ * (1 + s • C) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hinter]
  have hleft : (1 + s • J0) * dreamingCouplingMatrix D X s = (1 + s) • J0 := by
    rw [dreamingCouplingMatrix_def, Matrix.mul_smul]
    have hmul : (1 + s • J0) * (Xᵀ * ((1 + s) • (1 + s • C)⁻¹) * X) = (1 + s) • (Xᵀ * X) := by
      calc (1 + s • J0) * (Xᵀ * ((1 + s) • (1 + s • C)⁻¹) * X)
          = ((1 + s • J0) * Xᵀ) * ((1 + s) • (1 + s • C)⁻¹) * X := by simp only [Matrix.mul_assoc]
        _ = (1 + s) • (Xᵀ * ((1 + s • C) * (1 + s • C)⁻¹) * X) := by
            rw [hshift]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = (1 + s) • (Xᵀ * X) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
    rw [hmul, smul_comm, ← hebbianCouplingMatrix_def]
  rw [rationalDreamingMap_eq_inv_mul hJ0]
  calc dreamingCouplingMatrix D X s
      = (1 + s • J0)⁻¹ * ((1 + s • J0) * dreamingCouplingMatrix D X s) := by
        rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    _ = (1 + s) • (1 + s • J0)⁻¹ * J0 := by rw [hleft, mul_smul_comm, smul_mul_assoc]
/-- Push-through (Woodbury) identity for `dreamingCouplingMatrix D X t` (`0 < D`, `0 ≤ t`). -/
theorem dreamingCouplingMatrix_eq_hebbian_mul_inv [DecidableEq κ] {D t : ℝ} (hD : 0 < D)
    (ht : 0 ≤ t) (X : Matrix κ (Fin N) ℝ) : dreamingCouplingMatrix D X t =
      (1 + t) • hebbianCouplingMatrix D X * (1 + t • hebbianCouplingMatrix D X)⁻¹ :=
  dreamingCouplingMatrix_eq_rationalDreamingMap_of_posDef X
    (posDef_one_add_smul_correlationMatrix hD ht X)
    (posDef_one_add_smul_hebbianCouplingMatrix hD ht X)
/-- Commuted push-through identity `J(t) = (1 + t) • (1 + t • J^0)⁻¹ * J^0` (`0 < D`, `0 ≤ t`). -/
theorem dreamingCouplingMatrix_eq_inv_mul_hebbian [DecidableEq κ] {D t : ℝ} (hD : 0 < D)
    (ht : 0 ≤ t) (X : Matrix κ (Fin N) ℝ) : dreamingCouplingMatrix D X t =
      (1 + t) • (1 + t • hebbianCouplingMatrix D X)⁻¹ * hebbianCouplingMatrix D X := by
  rw [dreamingCouplingMatrix_eq_hebbian_mul_inv hD ht X]
  exact rationalDreamingMap_eq_inv_mul (posDef_one_add_smul_hebbianCouplingMatrix hD ht X)
/-- Positive semidefiniteness of `dreamingCouplingMatrix D X t` for `0 < D` and `0 ≤ t`. -/
theorem posSemidef_dreamingCouplingMatrix [DecidableEq κ] {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (X : Matrix κ (Fin N) ℝ) : (dreamingCouplingMatrix D X t).PosSemidef := by
  rw [dreamingCouplingMatrix_eq_hebbian_mul_inv hD ht X]
  exact posSemidef_rationalDreamingMap (posSemidef_hebbianCouplingMatrix hD.le X) ht
/-- Pairwise commutativity of `dreamingCouplingMatrix D X t` and `dreamingCouplingMatrix D X s`. -/
theorem commute_dreamingCouplingMatrix [DecidableEq κ] {D t s : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (X : Matrix κ (Fin N) ℝ) :
    Commute (dreamingCouplingMatrix D X t) (dreamingCouplingMatrix D X s) := by
  rw [dreamingCouplingMatrix_eq_hebbian_mul_inv hD ht X,
    dreamingCouplingMatrix_eq_hebbian_mul_inv hD hs X]
  exact commute_rationalDreamingMap (posSemidef_hebbianCouplingMatrix hD.le X) ht hs
/-- Commutativity of `dreamingCouplingMatrix D X t` with `hebbianCouplingMatrix D X`. -/
theorem commute_dreamingCouplingMatrix_hebbianCouplingMatrix [DecidableEq κ] {D t : ℝ} (hD : 0 < D)
    (ht : 0 ≤ t) (X : Matrix κ (Fin N) ℝ) :
    Commute (dreamingCouplingMatrix D X t) (hebbianCouplingMatrix D X) := by
  simpa only [dreamingCouplingMatrix_zero] using commute_dreamingCouplingMatrix hD ht le_rfl X
end PushThrough

/-- Rational functional representation of `supervisedLimitCouplingMatrix r ζ t`. -/
theorem supervisedLimitCouplingMatrix_eq {P N : ℕ} (hN : 0 < N) (r : ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    supervisedLimitCouplingMatrix r ζ t = (1 + t) • supervisedLimitHebbianMatrix r ζ *
      (1 + t • supervisedLimitHebbianMatrix r ζ)⁻¹ := by
  rw [supervisedLimitCouplingMatrix_def,
    dreamingCouplingMatrix_eq_hebbian_mul_inv (Nat.cast_pos.mpr hN) ht (r • ζ),
    ← dreamingCouplingMatrix_zero, ← supervisedLimitCouplingMatrix_def,
    supervisedLimitCouplingMatrix_zero]
/-- Positive semidefiniteness of `unsupervisedLimitCouplingMatrix r ζ t` for `r ∈ [-1, 1]`. -/
theorem posSemidef_unsupervisedLimitCouplingMatrix {P N : ℕ} {r : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ζ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (unsupervisedLimitCouplingMatrix r ζ t).PosSemidef := by
  rw [unsupervisedLimitCouplingMatrix_def]
  exact posSemidef_rationalDreamingMap (posSemidef_unsupervisedLimitHebbianMatrix hr ζ) ht

/-! ### Riccati differential equation for the dreaming coupling matrix -/

/-- Matrix Riccati ODE `d/dt J(t) = (1 / (1 + t)) • (J(t) - J(t)^2)` for `0 < D` and `0 ≤ t`. -/
theorem hasDerivAt_dreamingCouplingMatrix {κ : Type*} {N : ℕ} [Fintype κ] [DecidableEq κ]
    {D : ℝ} (hD : 0 < D) (X : Matrix κ (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (dreamingCouplingMatrix D X)
      ((1 / (1 + t)) • (dreamingCouplingMatrix D X t - dreamingCouplingMatrix D X t ^ 2)) t := by
  have heq_ev : dreamingCouplingMatrix D X =ᶠ[𝓝 t]
      fun s ↦ rationalDreamingMap s (hebbianCouplingMatrix D X) := by
    filter_upwards [
      eventually_posDef_one_add_smul_of_posSemidef (posSemidef_correlationMatrix hD.le X) ht,
      eventually_posDef_one_add_smul_of_posSemidef (posSemidef_hebbianCouplingMatrix hD.le X) ht
    ] with s hsC hsJ0 using dreamingCouplingMatrix_eq_rationalDreamingMap_of_posDef X hsC hsJ0
  rw [show dreamingCouplingMatrix D X t = rationalDreamingMap t (hebbianCouplingMatrix D X) from
    dreamingCouplingMatrix_eq_hebbian_mul_inv hD ht X]
  exact (hasDerivAt_rationalDreamingMap (posSemidef_hebbianCouplingMatrix hD.le X)
    ht).congr_of_eventuallyEq heq_ev
/-- Entrywise Riccati ODE for `dreamingCouplingMatrix D X` when `0 < D` and `0 ≤ t`. -/
theorem hasDerivAt_dreamingCouplingMatrix_apply {κ : Type*} {N : ℕ} [Fintype κ] [DecidableEq κ]
    {D : ℝ} (hD : 0 < D) (X : Matrix κ (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    HasDerivAt (fun s ↦ dreamingCouplingMatrix D X s i j) (((1 / (1 + t)) •
      (dreamingCouplingMatrix D X t - dreamingCouplingMatrix D X t ^ 2)) i j) t := by
  let proj : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
    ({ toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  exact proj.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_dreamingCouplingMatrix hD X ht)
/-- Matrix Riccati ODE for `basicCouplingMatrix ξ` when `0 < N` and `0 ≤ t`. -/
theorem hasDerivAt_basicCouplingMatrix {P N : ℕ} (hN : 0 < N) (ξ : Matrix (Fin P) (Fin N) ℝ)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (basicCouplingMatrix ξ)
      ((1 / (1 + t)) • (basicCouplingMatrix ξ t - basicCouplingMatrix ξ t ^ 2)) t := by
  rw [funext (basicCouplingMatrix_def ξ)]
  exact hasDerivAt_dreamingCouplingMatrix (Nat.cast_pos.mpr hN) ξ ht
/-- Matrix Riccati ODE for `supervisedCouplingMatrix ζ χ` when `0 < N` and `0 ≤ t`. -/
theorem hasDerivAt_supervisedCouplingMatrix {P M N : ℕ} (hN : 0 < N)
    (ζ : Matrix (Fin P) (Fin N) ℝ) (χ : Fin P → Fin M → Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (supervisedCouplingMatrix ζ χ) ((1 / (1 + t)) •
      (supervisedCouplingMatrix ζ χ t - supervisedCouplingMatrix ζ χ t ^ 2)) t := by
  rw [funext (supervisedCouplingMatrix_def ζ χ)]
  exact hasDerivAt_dreamingCouplingMatrix (Nat.cast_pos.mpr hN) (empiricalClassMean ζ χ) ht
/-- Matrix Riccati ODE for `unsupervisedCouplingMatrix ζ χ` when `0 < N`, `0 < M`, and `0 ≤ t`. -/
theorem hasDerivAt_unsupervisedCouplingMatrix {P M N : ℕ} (hN : 0 < N) (hM : 0 < M)
    (ζ : Matrix (Fin P) (Fin N) ℝ) (χ : Fin P → Fin M → Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (unsupervisedCouplingMatrix ζ χ) ((1 / (1 + t)) •
      (unsupervisedCouplingMatrix ζ χ t - unsupervisedCouplingMatrix ζ χ t ^ 2)) t := by
  rw [funext (unsupervisedCouplingMatrix_def ζ χ)]
  exact hasDerivAt_dreamingCouplingMatrix
    (mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hM)) (unsupervisedInfoMatrix ζ χ) ht

/-! ### Eigenpair ODE, eigenspace stability, and spectral streaming -/

section SpectralStreaming
variable {κ : Type*} {N : ℕ} [Fintype κ] [DecidableEq κ]
private theorem eigenpair_deriv_identity {D : ℝ} (hD : 0 < D) (X : Matrix κ (Fin N) ℝ) {t : ℝ}
    (ht : 0 ≤ t) {v : ℝ → Fin N → ℝ} {v' : Fin N → ℝ} {lam : ℝ → ℝ} {lam' : ℝ}
    (heig : ∀ᶠ s in 𝓝 t, dreamingCouplingMatrix D X s *ᵥ v s = lam s • v s)
    (hv' : HasDerivAt v v' t) (hlam' : HasDerivAt lam lam' t) :
    (lam' - (1 / (1 + t)) * lam t + (1 / (1 + t)) * lam t ^ 2) • v t =
      dreamingCouplingMatrix D X t *ᵥ v' - lam t • v' := by
  set J := dreamingCouplingMatrix D X; have heig_t : J t *ᵥ v t = lam t • v t := heig.self_of_nhds
  have hJsq_v : (J t ^ 2) *ᵥ v t = (lam t ^ 2) • v t := by
    rw [sq, ← Matrix.mulVec_mulVec, heig_t, Matrix.mulVec_smul, heig_t, smul_smul, ← sq]
  ext i
  have hlhs : HasDerivAt (fun s ↦ (J s *ᵥ v s) i)
      ((((1 / (1 + t)) • (J t - J t ^ 2)) *ᵥ v t) i + (J t *ᵥ v') i) t := by
    simpa only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (hasDerivAt_dreamingCouplingMatrix_apply hD X ht i j).fun_mul (hasDerivAt_pi.mp hv' j)
  have hi := ((hlam'.mul (hasDerivAt_pi.mp hv' i)).congr_of_eventuallyEq
    (heig.mono fun s hs ↦ congrFun hs i)).unique hlhs
  have hdiff : (((1 / (1 + t)) • (J t - J t ^ 2)) *ᵥ v t) i =
      (1 / (1 + t)) * (lam t - lam t ^ 2) * v t i := by
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, heig_t, hJsq_v]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [hdiff] at hi; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; linarith
/-- Scalar Riccati ODE `lam' - (1 / (1 + t)) * lam t + (1 / (1 + t)) * lam t ^ 2 = 0` along any
differentiable eigenpair `(lam, v)` of `dreamingCouplingMatrix D X` near `t ≥ 0` with `v t ≠ 0`. -/
theorem hasDerivAt_eigenvalue_of_eigenpair {D : ℝ} (hD : 0 < D) (X : Matrix κ (Fin N) ℝ) {t : ℝ}
    (ht : 0 ≤ t) {v : ℝ → Fin N → ℝ} {v' : Fin N → ℝ} {lam : ℝ → ℝ} {lam' : ℝ}
    (heig : ∀ᶠ s in 𝓝 t, dreamingCouplingMatrix D X s *ᵥ v s = lam s • v s)
    (hv' : HasDerivAt v v' t) (hlam' : HasDerivAt lam lam' t) (hv0 : v t ≠ 0) :
    lam' - (1 / (1 + t)) * lam t + (1 / (1 + t)) * lam t ^ 2 = 0 := by
  have hvec := eigenpair_deriv_identity hD X ht heig hv' hlam'
  have hsym : v t ⬝ᵥ (dreamingCouplingMatrix D X t *ᵥ v') = lam t * (v t ⬝ᵥ v') := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_dreamingCouplingMatrix D X t).eq, heig.self_of_nhds, smul_dotProduct, smul_eq_mul]
  have hdot : (lam' - (1 / (1 + t)) * lam t + (1 / (1 + t)) * lam t ^ 2) * (v t ⬝ᵥ v t) = 0 := by
    rw [← smul_eq_mul, ← dotProduct_smul, hvec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hsym, sub_self]
  exact (mul_eq_zero.mp hdot).resolve_right (mt dotProduct_self_eq_zero.mp hv0)
/-- Eigenvector derivative alignment `J(t) *ᵥ v' = lam t • v'` along a differentiable eigenpair. -/
theorem mulVec_deriv_eigenvector_of_eigenpair {D : ℝ} (hD : 0 < D) (X : Matrix κ (Fin N) ℝ) {t : ℝ}
    (ht : 0 ≤ t) {v : ℝ → Fin N → ℝ} {v' : Fin N → ℝ} {lam : ℝ → ℝ} {lam' : ℝ}
    (heig : ∀ᶠ s in 𝓝 t, dreamingCouplingMatrix D X s *ᵥ v s = lam s • v s)
    (hv' : HasDerivAt v v' t) (hlam' : HasDerivAt lam lam' t) (hv0 : v t ≠ 0) :
    dreamingCouplingMatrix D X t *ᵥ v' = lam t • v' := by
  have hvec := eigenpair_deriv_identity hD X ht heig hv' hlam'
  rw [hasDerivAt_eigenvalue_of_eigenpair hD X ht heig hv' hlam' hv0, zero_smul] at hvec
  exact sub_eq_zero.mp hvec.symm
/-- Eigenvector equivalence `J(t) *ᵥ v = eigenvalueStream t lam0 • v ↔ J^0 *ᵥ v = lam0 • v`. -/
theorem mulVec_dreamingCouplingMatrix_eq_smul_iff {D t lam0 : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (hlam0 : 0 ≤ lam0) (X : Matrix κ (Fin N) ℝ) (v : Fin N → ℝ) :
    dreamingCouplingMatrix D X t *ᵥ v = eigenvalueStream t lam0 • v ↔
      hebbianCouplingMatrix D X *ᵥ v = lam0 • v := by
  rw [dreamingCouplingMatrix_eq_hebbian_mul_inv hD ht X]
  exact mulVec_rationalDreamingMap_eq_smul_iff (posSemidef_hebbianCouplingMatrix hD.le X) ht hlam0 v
/-- Equality of the `eigenvalueStream t lam0`-eigenspace of `J(t)` and the `lam0`-eigenspace. -/
theorem eigenspace_dreamingCouplingMatrix {D t lam0 : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (hlam0 : 0 ≤ lam0) (X : Matrix κ (Fin N) ℝ) :
    Module.End.eigenspace (Matrix.toLin' (dreamingCouplingMatrix D X t))
        (eigenvalueStream t lam0) =
      Module.End.eigenspace (Matrix.toLin' (hebbianCouplingMatrix D X)) lam0 := by
  ext v; simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact mulVec_dreamingCouplingMatrix_eq_smul_iff hD ht hlam0 X v
/-- Preservation of spanning sets of eigenspaces along `t ≥ 0` for `0 < D` and `0 ≤ lam0`. -/
theorem span_eq_eigenspace_dreamingCouplingMatrix {D t lam0 : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (hlam0 : 0 ≤ lam0) (X : Matrix κ (Fin N) ℝ) {S : Set (Fin N → ℝ)}
    (hS : Submodule.span ℝ S =
      Module.End.eigenspace (Matrix.toLin' (hebbianCouplingMatrix D X)) lam0) :
    Submodule.span ℝ S = Module.End.eigenspace
      (Matrix.toLin' (dreamingCouplingMatrix D X t)) (eigenvalueStream t lam0) := by
  rw [eigenspace_dreamingCouplingMatrix hD ht hlam0 X, hS]
/-- Image characterization of `spectrum ℝ (dreamingCouplingMatrix D X t)` (`0 < D`, `0 ≤ t`). -/
theorem spectrum_dreamingCouplingMatrix {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (X : Matrix κ (Fin N) ℝ) : spectrum ℝ (dreamingCouplingMatrix D X t) =
      eigenvalueStream t '' spectrum ℝ (hebbianCouplingMatrix D X) := by
  rw [dreamingCouplingMatrix_eq_hebbian_mul_inv hD ht X]
  exact spectrum_rationalDreamingMap (posSemidef_hebbianCouplingMatrix hD.le X) ht
/-- Bijection of `eigenvalueStream t` between `spectrum ℝ J^0` and `spectrum ℝ J(t)`. -/
theorem bijOn_spectrum_dreamingCouplingMatrix {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (X : Matrix κ (Fin N) ℝ) : Set.BijOn (eigenvalueStream t)
      (spectrum ℝ (hebbianCouplingMatrix D X)) (spectrum ℝ (dreamingCouplingMatrix D X t)) := by
  rw [dreamingCouplingMatrix_eq_hebbian_mul_inv hD ht X]
  exact bijOn_spectrum_rationalDreamingMap (posSemidef_hebbianCouplingMatrix hD.le X) ht
/-- Sorted-eigenvalue streaming identity for `dreamingCouplingMatrix D X t` (`0 < D`, `0 ≤ t`). -/
theorem eigenvalues₀_dreamingCouplingMatrix {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (X : Matrix κ (Fin N) ℝ) (i : Fin (Fintype.card (Fin N))) :
    (isHermitian_dreamingCouplingMatrix D X t).eigenvalues₀ i =
      eigenvalueStream t ((isHermitian_hebbianCouplingMatrix D X).eigenvalues₀ i) :=
  eigenvalues₀_of_eq_rationalDreamingMap (posSemidef_hebbianCouplingMatrix hD.le X) ht
    (dreamingCouplingMatrix_eq_hebbian_mul_inv hD ht X) (isHermitian_dreamingCouplingMatrix D X t) i
/-- Empirical spectral measure pushforward along `eigenvalueStream t` (`[NeZero N]`, `0 < D`). -/
theorem spectralMeasure_dreamingCouplingMatrix [NeZero N] {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (X : Matrix κ (Fin N) ℝ) :
    ((dreamingCouplingMatrix D X t).spectralMeasure
      (isHermitian_dreamingCouplingMatrix D X t) : Measure ℝ) =
      ((hebbianCouplingMatrix D X).spectralMeasure
        (isHermitian_hebbianCouplingMatrix D X) : Measure ℝ).map (eigenvalueStream t) :=
  spectralMeasure_of_eq_rationalDreamingMap (posSemidef_hebbianCouplingMatrix hD.le X) ht
    (dreamingCouplingMatrix_eq_hebbian_mul_inv hD ht X) (isHermitian_dreamingCouplingMatrix D X t)
end SpectralStreaming

/-! ### Spectral streaming for the infinite-sample unsupervised coupling matrix -/

/-- Eigenspace stability for `unsupervisedLimitCouplingMatrix r ζ t`. -/
theorem eigenspace_unsupervisedLimitCouplingMatrix {P N : ℕ} {r t lam0 : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) (hlam0 : 0 ≤ lam0) (ζ : Matrix (Fin P) (Fin N) ℝ) :
    Module.End.eigenspace (Matrix.toLin' (unsupervisedLimitCouplingMatrix r ζ t))
        (eigenvalueStream t lam0) =
      Module.End.eigenspace (Matrix.toLin' (unsupervisedLimitHebbianMatrix r ζ)) lam0 := by
  ext v; simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
    unsupervisedLimitCouplingMatrix_def]
  exact mulVec_rationalDreamingMap_eq_smul_iff
    (posSemidef_unsupervisedLimitHebbianMatrix hr ζ) ht hlam0 v
/-- Bijective correspondence on spectra for `unsupervisedLimitCouplingMatrix r ζ t`. -/
theorem bijOn_spectrum_unsupervisedLimitCouplingMatrix {P N : ℕ} {r t : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) (ζ : Matrix (Fin P) (Fin N) ℝ) :
    Set.BijOn (eigenvalueStream t) (spectrum ℝ (unsupervisedLimitHebbianMatrix r ζ))
      (spectrum ℝ (unsupervisedLimitCouplingMatrix r ζ t)) := by
  rw [unsupervisedLimitCouplingMatrix_def]
  exact bijOn_spectrum_rationalDreamingMap (posSemidef_unsupervisedLimitHebbianMatrix hr ζ) ht
/-- Sorted-eigenvalue streaming identity for `unsupervisedLimitCouplingMatrix r ζ t`. -/
theorem eigenvalues₀_unsupervisedLimitCouplingMatrix {P N : ℕ} {r t : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ζ : Matrix (Fin P) (Fin N) ℝ) (ht : 0 ≤ t)
    (i : Fin (Fintype.card (Fin N))) :
    (isHermitian_unsupervisedLimitCouplingMatrix hr ζ ht).eigenvalues₀ i =
      eigenvalueStream t ((isHermitian_unsupervisedLimitHebbianMatrix r ζ).eigenvalues₀ i) :=
  eigenvalues₀_of_eq_rationalDreamingMap (posSemidef_unsupervisedLimitHebbianMatrix hr ζ) ht
    (unsupervisedLimitCouplingMatrix_def r ζ t)
    (isHermitian_unsupervisedLimitCouplingMatrix hr ζ ht) i
/-- Empirical spectral measure pushforward for `unsupervisedLimitCouplingMatrix r ζ t`. -/
theorem spectralMeasure_unsupervisedLimitCouplingMatrix {P N : ℕ} [NeZero N] {r t : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ζ : Matrix (Fin P) (Fin N) ℝ) (ht : 0 ≤ t) :
    ((unsupervisedLimitCouplingMatrix r ζ t).spectralMeasure
      (isHermitian_unsupervisedLimitCouplingMatrix hr ζ ht) : Measure ℝ) =
      ((unsupervisedLimitHebbianMatrix r ζ).spectralMeasure
        (isHermitian_unsupervisedLimitHebbianMatrix r ζ) : Measure ℝ).map (eigenvalueStream t) :=
  spectralMeasure_of_eq_rationalDreamingMap (posSemidef_unsupervisedLimitHebbianMatrix hr ζ) ht
    (unsupervisedLimitCouplingMatrix_def r ζ t)
    (isHermitian_unsupervisedLimitCouplingMatrix hr ζ ht)

/-! ### Orthogonal projector limit (`t → ∞`) and entrywise coupling bound -/

section ProjectorAndEntryBound
/-- Symmetry of the orthogonal projector `Xᵀ * (X * Xᵀ)⁻¹ * X`. -/
theorem isSymm_projector_mul_inv_mul {κ : Type*} {N : ℕ} [Fintype κ] [DecidableEq κ]
    (X : Matrix κ (Fin N) ℝ) : (Xᵀ * (X * Xᵀ)⁻¹ * X).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]
/-- Idempotency `(Xᵀ * (X * Xᵀ)⁻¹ * X)^2 = Xᵀ * (X * Xᵀ)⁻¹ * X` when `IsUnit (X * Xᵀ)`. -/
theorem sq_projector_mul_inv_mul {κ : Type*} {N : ℕ} [Fintype κ] [DecidableEq κ]
    {X : Matrix κ (Fin N) ℝ} (hXX : IsUnit (X * Xᵀ)) :
    (Xᵀ * (X * Xᵀ)⁻¹ * X) ^ 2 = Xᵀ * (X * Xᵀ)⁻¹ * X := by
  let _ : Invertible (X * Xᵀ) := hXX.invertible
  calc (Xᵀ * (X * Xᵀ)⁻¹ * X) ^ 2
      = Xᵀ * (X * Xᵀ)⁻¹ * ((X * Xᵀ) * (X * Xᵀ)⁻¹) * X := by rw [sq]; simp only [Matrix.mul_assoc]
    _ = Xᵀ * (X * Xᵀ)⁻¹ * X := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
/-- Every stored pattern row `X μ` is fixed by `Xᵀ * (X * Xᵀ)⁻¹ * X` when `IsUnit (X * Xᵀ)`. -/
theorem mulVec_projector_mul_inv_mul_row {κ : Type*} {N : ℕ} [Fintype κ] [DecidableEq κ]
    {X : Matrix κ (Fin N) ℝ} (hXX : IsUnit (X * Xᵀ)) (μ : κ) :
    (Xᵀ * (X * Xᵀ)⁻¹ * X) *ᵥ X μ = X μ := by
  let _ : Invertible (X * Xᵀ) := hXX.invertible
  have hrow : Xᵀ *ᵥ Pi.single μ (1 : ℝ) = X μ := Matrix.mulVec_single_one Xᵀ μ
  calc (Xᵀ * (X * Xᵀ)⁻¹ * X) *ᵥ X μ
      = (Xᵀ * ((X * Xᵀ)⁻¹ * (X * Xᵀ))) *ᵥ Pi.single μ 1 := by
        rw [← hrow, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
    _ = X μ := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one, hrow]
/-- Convergence `dreamingCouplingMatrix D X t → Xᵀ * (X * Xᵀ)⁻¹ * X` as `t → ∞` (`0 < D`). -/
theorem tendsto_dreamingCouplingMatrix_atTop_projector {κ : Type*} {N : ℕ} [Fintype κ]
    [DecidableEq κ] {D : ℝ} (hD : 0 < D) {X : Matrix κ (Fin N) ℝ} (hXX : IsUnit (X * Xᵀ)) :
    Tendsto (dreamingCouplingMatrix D X) atTop (𝓝 (Xᵀ * (X * Xᵀ)⁻¹ * X)) := by
  set C := correlationMatrix D X; let _ : Invertible (X * Xᵀ) := hXX.invertible
  have hC_right : C * (D • (X * Xᵀ)⁻¹) = 1 := by
    dsimp [C]; rw [correlationMatrix_def, smul_mul_assoc, mul_smul_comm, smul_smul,
      one_div_mul_cancel hD.ne', one_smul, Matrix.mul_inv_of_invertible]
  have hCinv : C⁻¹ = D • (X * Xᵀ)⁻¹ := Matrix.inv_eq_right_inv hC_right
  have hCdet : C.det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det C).mp (isUnit_iff_exists_inv.mpr ⟨_, hC_right⟩) |>.ne_zero
  have heq : dreamingCouplingMatrix D X =ᶠ[atTop]
      fun t : ℝ ↦ (1 / D) • (Xᵀ * ((t⁻¹ + 1) • (t⁻¹ • (1 : Matrix κ κ ℝ) + C)⁻¹) * X) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [dreamingCouplingMatrix_def]; congr 2
    let _ : Invertible (t⁻¹ • (1 : Matrix κ κ ℝ) + C) :=
      ((Matrix.PosDef.one.smul (inv_pos.mpr ht)).add_posSemidef
        (posSemidef_correlationMatrix hD.le X)).isUnit.invertible
    have hscale : (1 + t • C)⁻¹ = t⁻¹ • (t⁻¹ • (1 : Matrix κ κ ℝ) + C)⁻¹ :=
      Matrix.inv_eq_right_inv (by
        rw [show (1 : Matrix κ κ ℝ) + t • C = t • (t⁻¹ • (1 : Matrix κ κ ℝ) + C) by
          rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul],
          smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
          Matrix.mul_inv_of_invertible])
    rw [hscale, smul_smul]; congr 1; field_simp [ht.ne']
  have ht_inv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have ht_mat : Tendsto (fun t : ℝ ↦ t⁻¹ • (1 : Matrix κ κ ℝ) + C) atTop (𝓝 C) := by
    simpa only [zero_smul, zero_add] using
      (ht_inv.smul_const (1 : Matrix κ κ ℝ)).add tendsto_const_nhds
  have ht_mat_inv : Tendsto (fun t : ℝ ↦ (t⁻¹ • (1 : Matrix κ κ ℝ) + C)⁻¹) atTop (𝓝 C⁻¹) :=
    (continuousAt_id.matrix_inv hCdet).tendsto.comp ht_mat
  have ht_sc : Tendsto (fun t : ℝ ↦ t⁻¹ + 1) atTop (𝓝 (1 : ℝ)) := by
    simpa using ht_inv.add tendsto_const_nhds
  have ht_mid : Tendsto (fun t : ℝ ↦ (t⁻¹ + 1) • (t⁻¹ • (1 : Matrix κ κ ℝ) + C)⁻¹)
      atTop (𝓝 C⁻¹) := by simpa only [one_smul] using ht_sc.smul ht_mat_inv
  have hcont : Continuous (fun M : Matrix κ κ ℝ ↦ (1 / D) • (Xᵀ * M * X)) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul (1 / D)
  rw [← show (1 / D) • (Xᵀ * C⁻¹ * X) = Xᵀ * (X * Xᵀ)⁻¹ * X by
    rw [hCinv, Matrix.mul_smul, Matrix.smul_mul, smul_smul, one_div_mul_cancel hD.ne', one_smul]]
  exact (hcont.continuousAt.tendsto.comp ht_mid).congr' heq.symm
/-- Diagonal entry bound `basicCouplingMatrix ξ t i i ≤ eigenvalueStream t (P / N)`. -/
theorem basicCouplingMatrix_diag_le {P N : ℕ} (hN : 0 < N) {ξ : Matrix (Fin P) (Fin N) ℝ}
    (hξ : ∀ μ, IsBinarySpin (ξ μ)) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    basicCouplingMatrix ξ t i i ≤ eigenvalueStream t ((P : ℝ) / (N : ℝ)) := by
  have hD : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set J0 := hebbianCouplingMatrix (N : ℝ) ξ
  have hPSD0 : J0.PosSemidef := posSemidef_hebbianCouplingMatrix hD.le ξ
  set hH0 := hPSD0.isHermitian; set U := (hH0.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hden : ∀ k : Fin N, 1 + t * hH0.eigenvalues k ≠ 0 := fun k ↦ by
    have := hPSD0.eigenvalues_nonneg k; positivity
  have hJ_eq : basicCouplingMatrix ξ t =
      U * Matrix.diagonal (fun k ↦ eigenvalueStream t (hH0.eigenvalues k)) * star U := by
    rw [basicCouplingMatrix_def, dreamingCouplingMatrix_eq_hebbian_mul_inv hD ht ξ]
    change rationalDreamingMap t J0 = _
    rw [rationalDreamingMap_eq_conjStarAlgAut hH0 hden, conjStarAlgAut_apply]
  have hJ_ii : basicCouplingMatrix ξ t i i =
      ∑ k : Fin N, eigenvalueStream t (hH0.eigenvalues k) * U i k ^ 2 := by
    have h1 := congrArg (fun M ↦ M i i) hJ_eq
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.star_apply, star_trivial] at h1
    rw [h1]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hU_sum : ∑ k : Fin N, U i k ^ 2 = 1 := by
    have hUU : (U * star U) i i = (1 : Matrix (Fin N) (Fin N) ℝ) i i :=
      congrArg (fun M ↦ M i i) (coe_mul_star_self hH0.eigenvectorUnitary)
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply_eq, sq]
      using hUU
  have hJ0_diag : J0 i i = (P : ℝ) / (N : ℝ) := by
    simp only [J0, hebbianCouplingMatrix_apply, (hξ · |>.mul_self_eq_one i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  have hJ0_sum : ∑ k : Fin N, hH0.eigenvalues k * U i k ^ 2 = (P : ℝ) / (N : ℝ) := by
    rw [← hJ0_diag]
    simpa only [U, RCLike.ofReal_real_eq_id, id_eq, star_trivial, sq, mul_assoc]
      using (hH0.apply_eq_sum_eigenvalues i i).symm
  set m := (P : ℝ) / (N : ℝ); set slope := (1 + t) / (1 + t * m) ^ 2
  have hsum_le : ∑ k : Fin N, eigenvalueStream t (hH0.eigenvalues k) * U i k ^ 2 ≤
      ∑ k : Fin N, (eigenvalueStream t m + slope * (hH0.eigenvalues k - m)) * U i k ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (eigenvalueStream_le_tangent ht (hPSD0.eigenvalues_nonneg k) (by positivity)) (sq_nonneg _)
  have hrhs_eq :
      ∑ k : Fin N, (eigenvalueStream t m + slope * (hH0.eigenvalues k - m)) * U i k ^ 2 =
        eigenvalueStream t m := by
    simp_rw [show ∀ k : Fin N,
      (eigenvalueStream t m + slope * (hH0.eigenvalues k - m)) * U i k ^ 2 =
        eigenvalueStream t m * U i k ^ 2 + slope * (hH0.eigenvalues k * U i k ^ 2) -
          slope * m * U i k ^ 2 from fun _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hU_sum, hJ0_sum]; ring
  linarith
/-- Entrywise bound `|basicCouplingMatrix ξ t i j| ≤ 1` for binary spin patterns (`P ≤ N`). -/
theorem abs_basicCouplingMatrix_entry_le_one {P N : ℕ} (hN : 0 < N) (hPN : P ≤ N)
    {ξ : Matrix (Fin P) (Fin N) ℝ} (hξ : ∀ μ, IsBinarySpin (ξ μ)) {t : ℝ} (ht : 0 ≤ t)
    (i j : Fin N) : |basicCouplingMatrix ξ t i j| ≤ 1 := by
  have hD : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hPSD : (basicCouplingMatrix ξ t).PosSemidef := by
    rw [basicCouplingMatrix_def]; exact posSemidef_dreamingCouplingMatrix hD ht ξ
  have hSymm : (basicCouplingMatrix ξ t).IsSymm := by
    rw [basicCouplingMatrix_def]; exact isSymm_dreamingCouplingMatrix (N : ℝ) ξ t
  have hstream_le_one : eigenvalueStream t ((P : ℝ) / (N : ℝ)) ≤ 1 := by
    rw [← eigenvalueStream_one_right (by linarith)]
    exact (strictMonoOn_eigenvalueStream ht).monotoneOn (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr zero_le_one) ((div_le_one hD).mpr (Nat.cast_le.mpr hPN))
  have hdiag_i := (basicCouplingMatrix_diag_le hN hξ ht i).trans hstream_le_one
  have hdiag_j := (basicCouplingMatrix_diag_le hN hξ ht j).trans hstream_le_one
  set J := basicCouplingMatrix ξ t
  have hsingle : ∀ a b : Fin N, (Pi.single a (1 : ℝ)) ⬝ᵥ (J *ᵥ Pi.single b (1 : ℝ)) = J a b := by
    intro a b; rw [Matrix.mulVec_single_one, dotProduct_comm, dotProduct_single_one]; rfl
  have hquad_pos : 0 ≤ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⬝ᵥ
      (J *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) := by
    simpa only [star_trivial, RCLike.re_to_real] using
      hPSD.re_dotProduct_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have hquad_neg : 0 ≤ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) ⬝ᵥ
      (J *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) := by
    simpa only [star_trivial, RCLike.re_to_real] using
      hPSD.re_dotProduct_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  have hji : J j i = J i j := hSymm.apply i j
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hsingle i i, hsingle i j, hsingle j i, hsingle j j, hji] at hquad_pos
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hsingle i i, hsingle i j, hsingle j i, hsingle j j, hji] at hquad_neg
  rw [abs_le]; constructor <;> linarith
end ProjectorAndEntryBound
end Papers.arxiv_2401_16114
