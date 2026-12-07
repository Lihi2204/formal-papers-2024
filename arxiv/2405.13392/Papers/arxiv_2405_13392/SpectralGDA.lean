module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixin Zhang, "Local convergence of
   simultaneous min-max algorithms to differential equilibrium on Riemannian manifold",
   arXiv:2405.13392 (v3), https://arxiv.org/abs/2405.13392v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!; # Hurwitz Stability and Spectral Convergence Rates for `τ`-GDA

Finite-dimensional spectral radius (`gammaDot`, Hurwitz stability, similarity invariance) and
`τ`-GDA spectral analysis (Sec. 2.3, Apps. H, J of `arXiv:2405.13392v3`): `matSpectralRadius`,
`IsHurwitzStable`, `gammaDot`, `AssumptionWorking`, `gdaMatrix`, `gdaL`, `gdaMu`, `dneMuBar`,
`re_lt_zero_of_assumptionWorking`, `spectralRadius_gda_rate_dse` (`Li et al. 2022, Lem 5.3`),
`re_le_eigenvalues₀_zero_symmPart`, `dneMatrix_similar`, `re_lt_zero_of_dne`, and
`spectralRadius_gda_rate_dne` (`Zhang et al. 2022, Thm 4`).

## Formalization Notes; None.
-/

@[expose] public section
noncomputable section
open Complex Matrix
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
namespace Papers.arxiv_2405_13392

/-! ### 1. Matrix Spectral Radius, Hurwitz Stability, `gammaDot`, and Similarity -/
section SpectralCore
private lemma map_algebraMap_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map (algebraMap ℝ ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
private lemma map_algebraMap_mul {l m n : Type*} [Fintype m] (M : Matrix l m ℝ) (N : Matrix m n ℝ) :
    (M * N).map (algebraMap ℝ ℂ) = M.map (algebraMap ℝ ℂ) * N.map (algebraMap ℝ ℂ) := by
  ext i j; simp [Matrix.mul_apply]
private lemma map_algebraMap_transpose {m n : Type*} (M : Matrix m n ℝ) :
    (Mᵀ).map (algebraMap ℝ ℂ) = (M.map (algebraMap ℝ ℂ))ᵀ := rfl
/-- The spectral radius `ρ(M)` of a real square matrix `M`. -/
def matSpectralRadius {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ :=
  (spectralRadius ℂ (M.map (algebraMap ℝ ℂ))).toReal
theorem matSpectralRadius_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    matSpectralRadius M = (spectralRadius ℂ (M.map (algebraMap ℝ ℂ))).toReal := rfl
theorem matSpectralRadius_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    0 ≤ matSpectralRadius M := ENNReal.toReal_nonneg
theorem ennreal_ofReal_matSpectralRadius {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    ENNReal.ofReal (matSpectralRadius M) = spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) := by
  classical
  let _ : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  exact ENNReal.ofReal_toReal ((spectralRadius_le_nnNorm _).trans_lt ENNReal.coe_lt_top).ne
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Characterization `matSpectralRadius M ≤ r` for `0 ≤ r`. -/
theorem matSpectralRadius_le_iff {M : Matrix ι ι ℝ} {r : ℝ} (hr : 0 ≤ r) :
    matSpectralRadius M ≤ r ↔ ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ r := by
  rw [← ENNReal.ofReal_le_ofReal_iff hr, ennreal_ofReal_matSpectralRadius,
    spectralRadius_eq_of_unital]; refine ⟨fun h μ hμ ↦ ?_, fun h ↦ iSup₂_le fun μ hμ ↦ ?_⟩
  · simpa [ENNReal.toReal_ofReal hr] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((le_iSup₂ μ hμ).trans h)
  · have h1 := ENNReal.ofReal_le_ofReal (h μ hμ)
    rwa [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg μ)] at h1
/-- Characterization `matSpectralRadius M < r` for `0 < r` on nonempty index types. -/
theorem matSpectralRadius_lt_iff [Nonempty ι] {M : Matrix ι ι ℝ} {r : ℝ} (hr : 0 < r) :
    matSpectralRadius M < r ↔ ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ‖μ‖ < r := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  rw [← ENNReal.ofReal_lt_ofReal_iff hr, ennreal_ofReal_matSpectralRadius]
  refine ⟨fun h μ hμ ↦ ?_, fun h ↦ ?_⟩
  · simpa [ENNReal.toReal_ofReal hr.le] using ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top
      ((le_trans (le_iSup₂ μ hμ) (spectralRadius_eq_of_unital _).symm.le).trans_lt h)
  · rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
    exact spectrum.spectralRadius_lt_of_forall_lt _ fun μ hμ ↦ NNReal.coe_lt_coe.mp (h μ hμ)
/-- Spectral mapping for `1 + γ • M`. -/
theorem spectrum_one_add_smul [Nonempty ι] (M : Matrix ι ι ℝ) (γ : ℝ) :
    spectrum ℂ ((1 + γ • M).map (algebraMap ℝ ℂ)) =
      (fun μ : ℂ ↦ 1 + (γ : ℂ) * μ) '' spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  rw [show (1 + γ • M).map (algebraMap ℝ ℂ) = Polynomial.aeval (M.map (algebraMap ℝ ℂ))
      (1 + Polynomial.C (γ : ℂ) * Polynomial.X) by
    simp only [map_add, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    ext i j; by_cases h : i = j <;> simp [h], spectrum.map_polynomial_aeval]; congr 1 with μ; simp
/-- A real square matrix `M` is Hurwitz stable if every complex eigenvalue has `μ.re < 0`. -/
def IsHurwitzStable (M : Matrix ι ι ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ.re < 0
theorem isHurwitzStable_def (M : Matrix ι ι ℝ) :
    IsHurwitzStable M ↔ ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ.re < 0 := Iff.rfl
@[simp] theorem isHurwitzStable_iff (M : Matrix ι ι ℝ) :
    IsHurwitzStable M ↔ ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ.re < 0 := Iff.rfl
theorem IsHurwitzStable.eigenvalue_re_lt_zero {M : Matrix ι ι ℝ} (hM : IsHurwitzStable M)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) : μ.re < 0 := hM μ hμ
/-- Complex spectrum membership characterized by existence of a nonzero complex eigenvector. -/
theorem mem_spectrum_complex_iff_exists_eigenvector (M : Matrix ι ι ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔
      ∃ v : ι → ℂ, v ≠ 0 ∧ M.map (algebraMap ℝ ℂ) *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact ⟨fun h ↦ let ⟨v, hv⟩ := h.exists_hasEigenvector; ⟨v, hv.2, by
    simpa [Matrix.toLin'_apply] using hv.apply_eq_smul⟩, fun ⟨v, hv0, he⟩ ↦
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using he), hv0⟩⟩
/-- Eigenvector characterization of Hurwitz stability. -/
theorem isHurwitzStable_iff_forall_eigenvector (M : Matrix ι ι ℝ) :
    IsHurwitzStable M ↔
      ∀ (μ : ℂ) (v : ι → ℂ), v ≠ 0 → M.map (algebraMap ℝ ℂ) *ᵥ v = μ • v → μ.re < 0 := by
  simp only [IsHurwitzStable, mem_spectrum_complex_iff_exists_eigenvector]
  exact ⟨fun h μ v hv0 he ↦ h μ ⟨v, hv0, he⟩, fun h μ ⟨v, hv0, he⟩ ↦ h μ v hv0 he⟩
/-- Step-size threshold `dotr{γ}(M) = -2 * max_k Re(λ_k(M)) / |λ_k(M)|^2` (line 610). -/
def gammaDot (M : Matrix ι ι ℝ) : ℝ :=
  -2 * sSup ((fun μ : ℂ ↦ μ.re / Complex.normSq μ) '' spectrum ℂ (M.map (algebraMap ℝ ℂ)))
theorem gammaDot_def (M : Matrix ι ι ℝ) : gammaDot M =
    -2 * sSup ((fun μ : ℂ ↦ μ.re / Complex.normSq μ) '' spectrum ℂ (M.map (algebraMap ℝ ℂ))) := rfl
private lemma normSq_pos_of_isHurwitzStable {M : Matrix ι ι ℝ} (hM : IsHurwitzStable M)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) : 0 < Complex.normSq μ :=
  Complex.normSq_pos.mpr fun h0 ↦ by have hre := hM μ hμ; simp [h0] at hre
private lemma continuousOn_re_div_normSq_spectrum {M : Matrix ι ι ℝ} (hM : IsHurwitzStable M) :
    ContinuousOn (fun μ : ℂ ↦ μ.re / Complex.normSq μ) (spectrum ℂ (M.map (algebraMap ℝ ℂ))) :=
  Complex.continuous_re.continuousOn.div Complex.continuous_normSq.continuousOn
    fun _ hμ ↦ (normSq_pos_of_isHurwitzStable hM hμ).ne'
/-- For any Hurwitz-stable matrix on a nonempty index type, `0 < gammaDot M`. -/
theorem gammaDot_pos [Nonempty ι] {M : Matrix ι ι ℝ} (hM : IsHurwitzStable M) : 0 < gammaDot M := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  obtain ⟨μ₀, hμ₀, hmax⟩ := (spectrum.isCompact _).exists_isMaxOn (spectrum.nonempty _)
    (continuousOn_re_div_normSq_spectrum hM)
  rw [gammaDot_def]; linarith [csSup_le ((spectrum.nonempty (M.map (algebraMap ℝ ℂ))).image
    fun μ : ℂ ↦ μ.re / Complex.normSq μ) fun _ ⟨μ, hμ, hEq⟩ ↦ by rw [← hEq]; exact hmax hμ,
    div_neg_of_neg_of_pos (hM μ₀ hμ₀) (normSq_pos_of_isHurwitzStable hM hμ₀)]
private lemma norm_one_add_mul_sq (γ : ℝ) (μ : ℂ) :
    ‖1 + (γ : ℂ) * μ‖ ^ 2 = 1 + γ * (2 * μ.re + γ * Complex.normSq μ) := by
  simp [Complex.sq_norm, Complex.normSq_apply]; ring
/-- If `M` is Hurwitz stable and `0 < γ < gammaDot M`, `matSpectralRadius (1 + γ • M) < 1`. -/
theorem matSpectralRadius_one_add_smul_lt_one_of_isHurwitzStable [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : IsHurwitzStable M) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < gammaDot M) :
    matSpectralRadius (1 + γ • M) < 1 := by
  let _ : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  rw [matSpectralRadius_lt_iff one_pos, spectrum_one_add_smul]; rintro _ ⟨μ, hμ, rfl⟩
  have hle := le_csSup ((spectrum.isCompact _).image_of_continuousOn
    (continuousOn_re_div_normSq_spectrum hM)).bddAbove ⟨μ, hμ, rfl⟩
  have hnsq := normSq_pos_of_isHurwitzStable hM hμ; rw [gammaDot_def] at hγ; dsimp only at hle
  have : μ.re < -(γ / 2) * Complex.normSq μ :=
    (div_mul_cancel₀ μ.re hnsq.ne').symm ▸ mul_lt_mul_of_pos_right (by linarith) hnsq
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow, norm_one_add_mul_sq]; nlinarith)
private lemma spectrum_subset_of_conj_inv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (X : Matrix α α ℝ) (Y : Matrix β β ℝ) (L : Matrix α β ℝ) (R : Matrix β α ℝ)
    (hLR : L * R = 1) (hRL : R * L = 1) (hconj : X = L * Y * R) :
    spectrum ℂ (X.map (algebraMap ℝ ℂ)) ⊆ spectrum ℂ (Y.map (algebraMap ℝ ℂ)) := by
  set Lℂ := L.map (algebraMap ℝ ℂ); set Rℂ := R.map (algebraMap ℝ ℂ)
  have hLRC : Lℂ * Rℂ = 1 := by rw [← map_algebraMap_mul, hLR, map_algebraMap_one]
  have hRLC : Rℂ * Lℂ = 1 := by rw [← map_algebraMap_mul, hRL, map_algebraMap_one]
  intro μ hμ; rw [mem_spectrum_complex_iff_exists_eigenvector] at hμ ⊢; obtain ⟨w, hw0, hw⟩ := hμ
  refine ⟨Rℂ *ᵥ w, fun h0 ↦ hw0 (by rw [← one_mulVec w, ← hLRC, ← mulVec_mulVec, h0, mulVec_zero]),
    by rw [← mulVec_smul, ← hw, hconj, map_algebraMap_mul, map_algebraMap_mul, mulVec_mulVec,
      mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRLC, Matrix.one_mul]⟩
/-- Complex spectrum invariance under equivalence `M' = P * M * Q`, `P * Q = 1`, `Q * P = 1`. -/
theorem spectrum_eq_of_conj_inv {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℝ)
    (M' : Matrix κ κ ℝ) (P : Matrix κ ι ℝ) (Q : Matrix ι κ ℝ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hconj : M' = P * M * Q) :
    spectrum ℂ (M'.map (algebraMap ℝ ℂ)) = spectrum ℂ (M.map (algebraMap ℝ ℂ)) :=
  Set.Subset.antisymm (spectrum_subset_of_conj_inv M' M P Q hPQ hQP hconj)
    (spectrum_subset_of_conj_inv M M' Q P hQP hPQ <| by rw [hconj, Matrix.mul_assoc,
      Matrix.mul_assoc, hQP, Matrix.mul_one, ← Matrix.mul_assoc, hQP, Matrix.one_mul])
/-- Spectrum, spectral radius, Hurwitz stability, and `gammaDot` invariance under `P * M * P⁻¹`. -/
theorem spectrum_conj (M : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : IsUnit P) :
    spectrum ℂ ((P * M * P⁻¹).map (algebraMap ℝ ℂ)) = spectrum ℂ (M.map (algebraMap ℝ ℂ)) :=
  have hd := (isUnit_iff_isUnit_det P).mp hP
  spectrum_eq_of_conj_inv M _ P P⁻¹ (mul_nonsing_inv P hd) (nonsing_inv_mul P hd) rfl
theorem matSpectralRadius_conj (M : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : IsUnit P) :
    matSpectralRadius (P * M * P⁻¹) = matSpectralRadius M := by
  simp only [matSpectralRadius_def, spectralRadius_eq_of_unital, spectrum_conj M hP]
theorem isHurwitzStable_conj (M : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : IsUnit P) :
    IsHurwitzStable (P * M * P⁻¹) ↔ IsHurwitzStable M := by
  simp only [isHurwitzStable_def, spectrum_conj M hP]
theorem gammaDot_conj (M : Matrix ι ι ℝ) {P : Matrix ι ι ℝ} (hP : IsUnit P) :
    gammaDot (P * M * P⁻¹) = gammaDot M := by simp only [gammaDot_def, spectrum_conj M hP]
end SpectralCore

/-! ### 2. Working Assumption, `τ`-GDA Block Matrix, and Spectral Parameters -/
section GDASetup
section
variable {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
/-- Working assumption (`assum:working`, Appendix H): `A` and `C + B * A⁻¹ * Bᵀ` are p.d. -/
def AssumptionWorking (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) : Prop :=
  A.PosDef ∧ (C + B * A⁻¹ * Bᵀ).PosDef
theorem assumptionWorking_def (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) :
    AssumptionWorking A B C ↔ A.PosDef ∧ (C + B * A⁻¹ * Bᵀ).PosDef := Iff.rfl
@[simp] theorem assumptionWorking_iff (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ)
    (C : Matrix ι₁ ι₁ ℝ) : AssumptionWorking A B C ↔ A.PosDef ∧ (C + B * A⁻¹ * Bᵀ).PosDef := Iff.rfl
theorem AssumptionWorking.posDef_A {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ}
    (h : AssumptionWorking A B C) : A.PosDef := h.1
theorem AssumptionWorking.posDef_schur {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ}
    {C : Matrix ι₁ ι₁ ℝ} (h : AssumptionWorking A B C) : (C + B * A⁻¹ * Bᵀ).PosDef := h.2
/-- Under `AssumptionWorking A B C`, `C` is automatically symmetric (`IsHermitian`). -/
theorem AssumptionWorking.isHermitian_C {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ}
    {C : Matrix ι₁ ι₁ ℝ} (h : AssumptionWorking A B C) : C.IsHermitian := by
  have hB : (B * A⁻¹ * Bᵀ).IsHermitian := by
    simp [Matrix.IsHermitian, show (A⁻¹)ᵀ = A⁻¹ by simpa using h.posDef_A.inv.isHermitian.eq,
      Matrix.mul_assoc]
  simpa only [add_sub_cancel_right] using h.posDef_schur.isHermitian.sub hB
theorem AssumptionWorking.isSymm_C {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ}
    (h : AssumptionWorking A B C) : C.IsSymm := isHermitian_iff_isSymm.mp h.isHermitian_C
end
section
variable {ι₁ ι₂ : Type*} (τ : ℝ) (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ)
/-- The `τ`-GDA Jacobian matrix `M_g = [[-C, -B], [τ Bᵀ, -τ A]]`. -/
def gdaMatrix : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.fromBlocks (-C) (-B) (τ • Bᵀ) (-τ • A)
theorem gdaMatrix_def : gdaMatrix τ A B C = Matrix.fromBlocks (-C) (-B) (τ • Bᵀ) (-τ • A) := rfl
@[simp] theorem gdaMatrix_apply₁₁ (i j : ι₁) :
    gdaMatrix τ A B C (Sum.inl i) (Sum.inl j) = -C i j := rfl
@[simp] theorem gdaMatrix_apply₁₂ (i : ι₁) (j : ι₂) :
    gdaMatrix τ A B C (Sum.inl i) (Sum.inr j) = -B i j := rfl
@[simp] theorem gdaMatrix_apply₂₁ (i : ι₂) (j : ι₁) :
    gdaMatrix τ A B C (Sum.inr i) (Sum.inl j) = τ * B j i := rfl
@[simp] theorem gdaMatrix_apply₂₂ (i j : ι₂) :
    gdaMatrix τ A B C (Sum.inr i) (Sum.inr j) = -(τ * A i j) := by simp [gdaMatrix, neg_smul]
end
/-- Operator-norm Lipschitz constant `L_g = max (‖A‖, max (‖B‖, ‖C‖))` (lines 613, 2215). -/
def gdaL {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) : ℝ := max ‖A‖ (max ‖B‖ ‖C‖)
theorem gdaL_def {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) :
    gdaL A B C = max ‖A‖ (max ‖B‖ ‖C‖) := rfl
section
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂]
/-- Strong-convexity-concavity DSE parameter `μ_g = min (L_g, λ_min(C + B A⁻¹ Bᵀ))`. -/
def gdaMu (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ)
    (hS : (C + B * A⁻¹ * Bᵀ).IsHermitian) : ℝ := min (gdaL A B C)
  (hS.eigenvalues₀ ⟨Fintype.card ι₁ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
theorem gdaMu_def (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ)
    (hS : (C + B * A⁻¹ * Bᵀ).IsHermitian) : gdaMu A B C hS = min (gdaL A B C)
      (hS.eigenvalues₀ ⟨Fintype.card ι₁ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := rfl
theorem gdaMu_le_gdaL (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ)
    (hS : (C + B * A⁻¹ * Bᵀ).IsHermitian) : gdaMu A B C hS ≤ gdaL A B C := min_le_left _ _
end
section
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
/-- DNE strong-monotonicity parameter `μ̄_g = min (λ_min(A), λ_min(C))` (line 651). -/
def dneMuBar (A : Matrix ι₂ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) (hA : A.IsHermitian) (hC : C.IsHermitian) :
    ℝ := min (hA.eigenvalues₀ ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
  (hC.eigenvalues₀ ⟨Fintype.card ι₁ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
theorem dneMuBar_def (A : Matrix ι₂ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ)
    (hA : A.IsHermitian) (hC : C.IsHermitian) : dneMuBar A C hA hC =
      min (hA.eigenvalues₀ ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
        (hC.eigenvalues₀ ⟨Fintype.card ι₁ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := rfl
end
private lemma eigenvalues₀_last_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) : 0 < hM.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [← hM.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hM.eigenvalues_pos _
private lemma eigenvalues₀_last_le_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (k : ι) :
    hM.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      hM.eigenvalues k := by
  rw [← (Fintype.equivOfCardEq (Fintype.card_fin _)).apply_symm_apply k,
    IsHermitian.eigenvalues_apply_equivOfCardEq]
  exact hM.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; omega)
private lemma eigenvalues₀_last_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    hM.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ ‖M‖ := by
  let idx : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let B := (isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace
  have hn : ‖B idx‖ = 1 := B.orthonormal.1 idx
  simpa [hn] using (hM.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (B idx)).trans
    ((real_inner_le_norm (B idx) (M.toEuclideanLin (B idx))).trans (by
      simpa [l2_opNorm_toEuclideanCLM, hn] using
        (toEuclideanCLM (n := ι) (𝕜 := ℝ) M).le_opNorm (B idx)))
theorem gdaL_pos {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Nonempty ι₂] {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (B : Matrix ι₁ ι₂ ℝ)
    (C : Matrix ι₁ ι₁ ℝ) : 0 < gdaL A B C := ((eigenvalues₀_last_pos_of_posDef hA).trans_le
  (eigenvalues₀_last_le_l2_opNorm hA.isHermitian)).trans_le (le_max_left _ _)
section
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
theorem gdaMu_pos {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ}
    (hW : AssumptionWorking A B C) : 0 < gdaMu A B C hW.posDef_schur.isHermitian :=
  lt_min (gdaL_pos hW.posDef_A B C) (eigenvalues₀_last_pos_of_posDef hW.posDef_schur)
theorem dneMuBar_pos {A : Matrix ι₂ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    0 < dneMuBar A C hA.isHermitian hC.isHermitian :=
  lt_min (eigenvalues₀_last_pos_of_posDef hA) (eigenvalues₀_last_pos_of_posDef hC)
theorem dneMuBar_le_gdaL (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ)
    (hA : A.IsHermitian) (hC : C.IsHermitian) : dneMuBar A C hA hC ≤ gdaL A B C :=
  (min_le_left _ _).trans ((eigenvalues₀_last_le_l2_opNorm hA).trans (le_max_left _ _))
end
end GDASetup

/-! ### 3. Complex Quadratic Forms and Orthogonal Eigenbasis Helpers -/
section ComplexHelpers
section
variable {ι : Type*} [Fintype ι]
private lemma sum_normSq_nonneg (v : ι → ℂ) : 0 ≤ ∑ i, normSq (v i) :=
  Finset.sum_nonneg fun i _ ↦ normSq_nonneg (v i)
private lemma sum_normSq_pos_iff (v : ι → ℂ) : 0 < ∑ i, normSq (v i) ↔ v ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h, fun hv ↦ let ⟨i, hi⟩ := Function.ne_iff.mp hv
    (normSq_pos.mpr hi).trans_le (Finset.single_le_sum (fun _ _ ↦ normSq_nonneg _)
      (Finset.mem_univ i))⟩
private lemma star_dotProduct_self_eq_sum_normSq (u : ι → ℂ) :
    star u ⬝ᵥ u = ((∑ i, normSq (u i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [conj_mul', normSq_eq_norm_sq]; norm_cast
private lemma euclideanSpace_norm_sq_re_add_im (u : ι → ℂ) :
    ‖WithLp.toLp 2 (fun i ↦ (u i).re)‖ ^ 2 + ‖WithLp.toLp 2 (fun i ↦ (u i).im)‖ ^ 2 =
      ∑ i, normSq (u i) := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, normSq_apply,
    ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma im_star_dotProduct_map_mulVec_self {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (u : ι → ℂ) : (star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ u)).im = 0 := by
  simp only [dotProduct, mulVec, im_sum, Finset.mul_sum, map_apply, Pi.star_apply,
    Complex.star_def, coe_algebraMap, mul_im, mul_re, conj_re, conj_im, ofReal_re, ofReal_im,
    sub_zero, zero_mul, add_zero, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    add_neg_eq_zero]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show M j i = M i j by simpa only [star_trivial] using hM.apply i j]; ring
end
private lemma sum_normSq_block_pos {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {z : ι₁ ⊕ ι₂ → ℂ}
    (hz0 : z ≠ 0) : 0 < (∑ i, normSq ((z ∘ Sum.inl) i)) + ∑ j, normSq ((z ∘ Sum.inr) j) := by
  simpa only [Fintype.sum_sum_type, Function.comp_apply] using (sum_normSq_pos_iff z).mpr hz0
private lemma re_star_dotProduct_map_mulVec {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (u : m → ℂ) (v : n → ℂ) : (star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)).re =
      (fun i ↦ (u i).re) ⬝ᵥ (M *ᵥ fun j ↦ (v j).re) +
      (fun i ↦ (u i).im) ⬝ᵥ (M *ᵥ fun j ↦ (v j).im) := by
  simp only [dotProduct, mulVec, re_sum, Finset.mul_sum, map_apply, Pi.star_apply,
    Complex.star_def, coe_algebraMap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_re]
section
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
private lemma sum_normSq_mulVec_le (M : Matrix m n ℝ) (v : n → ℂ) :
    ∑ i, normSq ((M.map (algebraMap ℝ ℂ) *ᵥ v) i) ≤ ‖M‖ ^ 2 * ∑ j, normSq (v j) := by
  set vr : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ (v j).re
  set vi : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ (v j).im
  have hpart (x : EuclideanSpace ℝ n) : ∑ i, ((M *ᵥ x.ofLp) i) ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq] using
      pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec x) 2
  simp_rw [show ∀ i : m, normSq ((M.map (algebraMap ℝ ℂ) *ᵥ v) i) = ((M *ᵥ vr.ofLp) i) ^ 2 +
      ((M *ᵥ vi.ofLp) i) ^ 2 from fun i ↦ by
    simp [normSq_apply, mulVec, dotProduct, vr, vi, re_sum, im_sum, ← sq], Finset.sum_add_distrib]
  have := add_le_add (hpart vr) (hpart vi); rw [← euclideanSpace_norm_sq_re_add_im v]; linarith
private lemma two_mul_norm_star_dotProduct_map_mulVec_le (M : Matrix m n ℝ) (u : m → ℂ)
    (v : n → ℂ) : 2 * ‖star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)‖ ≤
      ‖M‖ * (∑ i, normSq (u i) + ∑ j, normSq (v j)) := by
  set eu := WithLp.toLp 2 u; set ev := WithLp.toLp 2 v
  set ew := WithLp.toLp 2 (M.map (algebraMap ℝ ℂ) *ᵥ v)
  have heu : ‖eu‖ ^ 2 = ∑ i, normSq (u i) := by
    simp [eu, EuclideanSpace.norm_sq_eq, Complex.sq_norm]
  have hev : ‖ev‖ ^ 2 = ∑ j, normSq (v j) := by
    simp [ev, EuclideanSpace.norm_sq_eq, Complex.sq_norm]
  have hew : ‖ew‖ ≤ ‖M‖ * ‖ev‖ := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
    simpa [ew, hev, mul_pow, EuclideanSpace.norm_sq_eq, Complex.sq_norm] using
      sum_normSq_mulVec_le M v
  have hin : ‖star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)‖ ≤ ‖eu‖ * ‖ew‖ := by
    simpa [eu, ew, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
      @norm_inner_le_norm ℂ _ _ _ _ eu ew
  nlinarith [mul_le_mul_of_nonneg_left hew (norm_nonneg eu), sq_nonneg (‖eu‖ - ‖ev‖), norm_nonneg M]
end
private lemma abs_re_star_dotProduct_map_mulVec_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u : ι → ℂ) :
    |(star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ u)).re| ≤ ‖M‖ * ∑ i, normSq (u i) := by
  linarith [two_mul_norm_star_dotProduct_map_mulVec_le M u u,
    abs_re_le_norm (star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ u))]
private lemma eigenvalues₀_last_mul_le_re_star_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u : ι → ℂ) :
    hM.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        ∑ i, normSq (u i) ≤ (star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ u)).re := by
  have hdot (x : ι → ℝ) : x ⬝ᵥ M *ᵥ x = ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ :=
    by simp only [← toEuclideanCLM_apply, inner_toEuclideanCLM]
  rw [re_star_dotProduct_map_mulVec, hdot, hdot, ← euclideanSpace_norm_sq_re_add_im u, mul_add]
  exact add_le_add (hM.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin _)
    (hM.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin _)
private lemma l2_opNorm_transpose_real {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : Matrix m n ℝ) : ‖Bᵀ‖ = ‖B‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose B
private lemma posDef_eigenvectorUnitary_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    let hAh := hA.isHermitian; let U := (hAh.eigenvectorUnitary : Matrix ι ι ℝ)
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ Uᵀ * A * U = diagonal hAh.eigenvalues := by
  dsimp only; set hAh := hA.isHermitian; set U := (hAh.eigenvectorUnitary : Matrix ι ι ℝ)
  refine ⟨?_, ?_, ?_⟩
  · simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hAh.eigenvectorUnitary
  · simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  · simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hAh.conjStarAlgAut_star_eigenvectorUnitary
private lemma star_vecMul_map_ofReal {m n : Type*} [Fintype m] (M : Matrix m n ℝ) (u : m → ℂ) :
    star u ᵥ* M.map (algebraMap ℝ ℂ) = star ((M.map (algebraMap ℝ ℂ))ᵀ *ᵥ u) := by
  ext j; simp [vecMul, mulVec, dotProduct, mul_comm]
private lemma diagonal_map_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ)
    (x : ι → ℂ) : (diagonal d).map (algebraMap ℝ ℂ) *ᵥ x = fun k ↦ (d k : ℂ) * x k := by
  ext k; simp [mulVec, dotProduct, diagonal_apply, apply_ite]
private lemma gdaMatrix_eigen_rows {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {τ : ℝ}
    {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ} {μ : ℂ} {z : ι₁ ⊕ ι₂ → ℂ}
    (hz : (gdaMatrix τ A B C).map (algebraMap ℝ ℂ) *ᵥ z = μ • z) :
    (C.map (algebraMap ℝ ℂ) *ᵥ (z ∘ Sum.inl) + B.map (algebraMap ℝ ℂ) *ᵥ (z ∘ Sum.inr) =
      -(μ • (z ∘ Sum.inl))) ∧ (((τ : ℂ) • (B.map (algebraMap ℝ ℂ))ᵀ) *ᵥ (z ∘ Sum.inl) +
      (-((τ : ℂ) • A.map (algebraMap ℝ ℂ))) *ᵥ (z ∘ Sum.inr) = μ • (z ∘ Sum.inr)) := by
  rw [show (gdaMatrix τ A B C).map (algebraMap ℝ ℂ) = fromBlocks (-(C.map (algebraMap ℝ ℂ)))
      (-(B.map (algebraMap ℝ ℂ))) ((τ : ℂ) • (B.map (algebraMap ℝ ℂ))ᵀ)
      (-((τ : ℂ) • A.map (algebraMap ℝ ℂ))) by
    rw [gdaMatrix]; ext (i | i) (j | j) <;> simp [neg_smul], fromBlocks_mulVec] at hz
  have h1 := congrArg (· ∘ Sum.inl) hz; rw [neg_mulVec, neg_mulVec, ← neg_add] at h1
  exact ⟨neg_eq_iff_eq_neg.mp h1, congrArg (· ∘ Sum.inr) hz⟩
private def dseDenom {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] (τ : ℝ) (A : Matrix ι₂ ι₂ ℝ)
    (hA : A.PosDef) (μ : ℂ) (k : ι₂) : ℝ :=
  (μ.re / τ + hA.isHermitian.eigenvalues k) ^ 2 + (μ.im / τ) ^ 2
section
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
private def dseW (A : Matrix ι₂ ι₂ ℝ) (hA : A.PosDef) (B : Matrix ι₁ ι₂ ℝ) (u : ι₁ → ℂ) :
    ι₂ → ℂ := ((hA.isHermitian.eigenvectorUnitary : Matrix ι₂ ι₂ ℝ).map (algebraMap ℝ ℂ))ᵀ *ᵥ
  ((B.map (algebraMap ℝ ℂ))ᵀ *ᵥ u)
private lemma gda_wtilde_schur_and_bound {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (B : Matrix ι₁ ι₂ ℝ)
    (u : ι₁ → ℂ) : (∑ k, normSq (dseW A hA B u k) ≤ ‖B‖ ^ 2 * ∑ i, normSq (u i)) ∧
    (star u ⬝ᵥ ((B * A⁻¹ * Bᵀ).map (algebraMap ℝ ℂ) *ᵥ u) =
      ((∑ k, (hA.isHermitian.eigenvalues k)⁻¹ * normSq (dseW A hA B u k) : ℝ) : ℂ)) := by
  classical
  set hAh := hA.isHermitian; set d := hAh.eigenvalues
  set U := (hAh.eigenvectorUnitary : Matrix ι₂ ι₂ ℝ)
  obtain ⟨hUUt, hUtU, hUtAU⟩ := posDef_eigenvectorUnitary_props hA
  have hdiag : diagonal d * diagonal (fun k ↦ (d k)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq, one_apply_eq, mul_inv_cancel₀ (hA.eigenvalues_pos i).ne']
    · simp [hij]
  have hinv : A⁻¹ = U * diagonal (fun k ↦ (d k)⁻¹) * Uᵀ := inv_eq_right_inv <| by
    have hspec : A = U * diagonal d * Uᵀ := by
      rw [← hUtAU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUUt, one_mul, Matrix.mul_assoc,
        hUUt, mul_one]
    rw [hspec]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ, hUtU, one_mul, ← Matrix.mul_assoc (diagonal d), hdiag, one_mul, hUUt]
  refine ⟨?_, ?_⟩
  · set x := (B.map (algebraMap ℝ ℂ))ᵀ *ᵥ u
    have h1 : star ((U.map (algebraMap ℝ ℂ))ᵀ *ᵥ x) ⬝ᵥ ((U.map (algebraMap ℝ ℂ))ᵀ *ᵥ x) =
        star x ⬝ᵥ x := by rw [← star_vecMul_map_ofReal U x, ← dotProduct_mulVec, mulVec_mulVec,
      ← map_algebraMap_transpose, ← map_algebraMap_mul, hUUt, map_algebraMap_one, one_mulVec]
    rw [star_dotProduct_self_eq_sum_normSq, star_dotProduct_self_eq_sum_normSq] at h1
    rw [dseW, ofReal_injective h1]; dsimp only [x]
    rw [← map_algebraMap_transpose B, ← l2_opNorm_transpose_real B]; exact sum_normSq_mulVec_le Bᵀ u
  · rw [show B * A⁻¹ * Bᵀ = (Uᵀ * Bᵀ)ᵀ * diagonal (fun k ↦ (d k)⁻¹) * (Uᵀ * Bᵀ) by
        rw [hinv]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc],
      map_algebraMap_mul, map_algebraMap_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      star_vecMul_map_ofReal, map_algebraMap_transpose, transpose_transpose]
    simp_rw [map_algebraMap_mul, map_algebraMap_transpose, ← mulVec_mulVec]
    rw [diagonal_map_mulVec]
    simp only [dseW, U, dotProduct, Pi.star_apply, Complex.star_def, ofReal_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_left_comm, conj_mul', normSq_eq_norm_sq]; push_cast; ring
private lemma gda_eigen_complex_balance {τ : ℝ} (hτ : 0 < τ) {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef)
    (B : Matrix ι₁ ι₂ ℝ) {C : Matrix ι₁ ι₁ ℝ} (hC : C.IsHermitian) {μ : ℂ} {z : ι₁ ⊕ ι₂ → ℂ}
    (hz : (gdaMatrix τ A B C).map (algebraMap ℝ ℂ) *ᵥ z = μ • z)
    (htau_ne : ∀ k : ι₂, (τ * hA.isHermitian.eigenvalues k : ℝ) + μ ≠ 0) :
    (∀ k, 0 < dseDenom τ A hA μ k) ∧ ((0 : ℝ) = μ.re * ∑ i, normSq ((z ∘ Sum.inl) i) +
      (star (z ∘ Sum.inl) ⬝ᵥ (C.map (algebraMap ℝ ℂ) *ᵥ (z ∘ Sum.inl))).re +
      ∑ k, ((μ.re / τ + hA.isHermitian.eigenvalues k) / dseDenom τ A hA μ k) *
        normSq (dseW A hA B (z ∘ Sum.inl) k)) ∧
    (μ.im ≠ 0 → ∑ k, (1 / dseDenom τ A hA μ k) * normSq (dseW A hA B (z ∘ Sum.inl) k) =
      τ * ∑ i, normSq ((z ∘ Sum.inl) i)) := by
  classical
  set hAh := hA.isHermitian; set U := (hAh.eigenvectorUnitary : Matrix ι₂ ι₂ ℝ)
  set d := hAh.eigenvalues; set u := z ∘ Sum.inl; set v := z ∘ Sum.inr
  set Uℂ := U.map (algebraMap ℝ ℂ); set Bℂ := B.map (algebraMap ℝ ℂ); set wtilde := dseW A hA B u
  set vtilde := Uℂᵀ *ᵥ v; set α : ι₂ → ℝ := fun k ↦ μ.re / τ + d k; set β := μ.im / τ
  set D := dseDenom τ A hA μ; obtain ⟨hUUt, _, hUtAU⟩ := posDef_eigenvectorUnitary_props hA
  obtain ⟨heq1, h2⟩ := gdaMatrix_eigen_rows hz
  have heq2 (k : ι₂) : (τ : ℂ) * wtilde k = ((τ * d k : ℝ) + μ) * vtilde k := by
    rw [neg_mulVec, smul_mulVec, smul_mulVec] at h2
    have hmul := congrArg (Uℂᵀ *ᵥ ·) (eq_add_of_sub_eq' h2)
    rw [mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec,
      ← map_algebraMap_transpose U, ← map_algebraMap_mul Uᵀ A,
      show Uᵀ * A = diagonal d * Uᵀ by rw [← mul_one (Uᵀ * A), ← hUUt, ← Matrix.mul_assoc, hUtAU],
      map_algebraMap_mul, map_algebraMap_transpose U, ← mulVec_mulVec, ← mulVec_mulVec,
      diagonal_map_mulVec] at hmul
    have hk := congrFun hmul k; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk
    rw [show (τ : ℂ) * wtilde k = (τ : ℂ) * ((d k : ℂ) * vtilde k) + μ * vtilde k from hk]
    push_cast; ring
  have hBuv : star u ⬝ᵥ (Bℂ *ᵥ v) = ∑ k, star (wtilde k) * vtilde k := by
    rw [← one_mulVec v, ← show Uℂ * Uℂᵀ = 1 from by rw [← map_algebraMap_transpose,
        ← map_algebraMap_mul, hUUt, map_algebraMap_one], show (Uℂ * Uℂᵀ) *ᵥ v = Uℂ *ᵥ vtilde from
      (mulVec_mulVec _ _ _).symm, mulVec_mulVec, dotProduct_mulVec, ← vecMul_vecMul,
      star_vecMul_map_ofReal B u, star_vecMul_map_ofReal U (Bℂᵀ *ᵥ u)]; rfl
  have hdenom_pos (k : ι₂) : 0 < D k := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
    fun h0 ↦ htau_ne k (by
      have hsq := (add_eq_zero_iff_of_nonneg (sq_nonneg (α k)) (sq_nonneg β)).mp h0.symm
      refine Complex.ext ?_ ?_
      · have hα := sq_eq_zero_iff.mp hsq.1; dsimp [α] at hα
        simp only [add_re, ofReal_re, zero_re]; field_simp [hτ.ne'] at hα; linarith
      · simp only [add_im, ofReal_im, zero_add, zero_im]
        exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq.2)).resolve_right hτ.ne')
  set q : ι₂ → ℂ := fun k ↦ (((α k / D k : ℝ) : ℂ) - ((β / D k : ℝ) : ℂ) * I)
  have hquot (k : ι₂) : (τ : ℂ) / ((τ * d k : ℝ) + μ) = q k := by
    rw [div_eq_iff (htau_ne k)]; apply Complex.ext <;>
    · simp [q]; field_simp [(hdenom_pos k).ne']; dsimp [D, dseDenom, α, β, d]
      field_simp [hτ.ne']; ring
  have hdot1 : star u ⬝ᵥ (C.map (algebraMap ℝ ℂ) *ᵥ u) +
      ∑ k, q k * ((normSq (wtilde k) : ℝ) : ℂ) = -(μ * ((∑ i, normSq (u i) : ℝ) : ℂ)) := by
    rw [← star_dotProduct_self_eq_sum_normSq, ← show star u ⬝ᵥ (C.map (algebraMap ℝ ℂ) *ᵥ u) +
      ∑ k, star (wtilde k) * vtilde k = -(μ * (star u ⬝ᵥ u)) by
        rw [← hBuv, ← dotProduct_add, heq1, dotProduct_neg, dotProduct_smul, smul_eq_mul]]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [show vtilde k = ((τ : ℂ) / ((τ * d k : ℝ) + μ)) * wtilde k by rw [div_mul_eq_mul_div,
      heq2 k, mul_div_cancel_left₀ _ (htau_ne k)], hquot k, mul_left_comm,
      show star (wtilde k) * wtilde k = ((normSq (wtilde k) : ℝ) : ℂ) by
        rw [Complex.star_def, conj_mul', normSq_eq_norm_sq]; push_cast; rfl]
  refine ⟨hdenom_pos, by have h := congrArg re hdot1; simp only [add_re, neg_re, mul_re, ofReal_re,
    ofReal_im, mul_zero, sub_zero, re_sum, q, sub_re, I_re, I_im, mul_one] at h; linarith,
    fun hμ1 ↦ ?_⟩
  have him := congrArg im hdot1; simp only [add_im, neg_im, mul_im, ofReal_re, ofReal_im, mul_zero,
    add_zero, im_star_dotProduct_map_mulVec_self hC u, im_sum, q, sub_im, sub_re, I_re, I_im,
    mul_one, zero_sub, neg_mul, zero_add, Finset.sum_neg_distrib] at him
  refine (inv_mul_eq_iff_eq_mul₀ hτ.ne').mp (mul_left_cancel₀ hμ1 ?_)
  rw [Finset.mul_sum, Finset.mul_sum]; simpa only [show ∀ k, μ.im * (τ⁻¹ * ((1 / D k) *
    normSq (wtilde k))) = (β / D k) * normSq (wtilde k) from fun _ ↦ by dsimp [β]; ring]
    using neg_inj.mp him
end
end ComplexHelpers

/-! ### 4. DSE Stability and Rate (`prop:spectralradiusLI`, `Li et al. 2022 Lem 5.3`) -/
section DSEAnalysis
private lemma schur_quadratic_lb {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (B : Matrix ι₁ ι₂ ℝ)
    {C : Matrix ι₁ ι₁ ℝ} (hS : (C + B * A⁻¹ * Bᵀ).IsHermitian) (u : ι₁ → ℂ) :
    hS.eigenvalues₀ ⟨Fintype.card ι₁ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        ∑ i, normSq (u i) ≤ (star u ⬝ᵥ (C.map (algebraMap ℝ ℂ) *ᵥ u)).re +
      ∑ k, (hA.isHermitian.eigenvalues k)⁻¹ * normSq (dseW A hA B u k) := by
  simpa only [show (C + B * A⁻¹ * Bᵀ).map (algebraMap ℝ ℂ) = C.map (algebraMap ℝ ℂ) +
    (B * A⁻¹ * Bᵀ).map (algebraMap ℝ ℂ) by ext; simp, add_mulVec, dotProduct_add, add_re,
    (gda_wtilde_schur_and_bound hA B u).2, ofReal_re] using
      eigenvalues₀_last_mul_le_re_star_dotProduct hS u
private lemma gda_eigenvector_u_zero_re_im {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Nonempty ι₂] {τ : ℝ} (hτ : 0 < τ) {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef)
    (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) {μ : ℂ} {z : ι₁ ⊕ ι₂ → ℂ} (hz0 : z ≠ 0)
    (hz : (gdaMatrix τ A B C).map (algebraMap ℝ ℂ) *ᵥ z = μ • z) (hu0 : z ∘ Sum.inl = 0) :
    μ.im = 0 ∧ μ.re ≤ -(τ * hA.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  set v := z ∘ Sum.inr; set Sv := ∑ j, normSq (v j)
  have hSv : 0 < Sv := (sum_normSq_pos_iff v).mpr fun hv ↦
    hz0 (by ext (i | j); exacts [congrFun hu0 i, congrFun hv j])
  have hdot : star v ⬝ᵥ ((-((τ : ℂ) • A.map (algebraMap ℝ ℂ))) *ᵥ v) = star v ⬝ᵥ (μ • v) :=
    congrArg (star v ⬝ᵥ ·) (by simpa [hu0] using (gdaMatrix_eigen_rows hz).2)
  rw [neg_mulVec, smul_mulVec, dotProduct_neg, dotProduct_smul, dotProduct_smul,
    star_dotProduct_self_eq_sum_normSq, smul_eq_mul, smul_eq_mul] at hdot
  have him := congrArg im hdot; have hre := congrArg re hdot
  simp only [neg_im, mul_im, ofReal_re, ofReal_im, im_star_dotProduct_map_mulVec_self
    hA.isHermitian v, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at him
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, zero_mul, sub_zero] at hre
  exact ⟨(mul_eq_zero.mp him.symm).resolve_right hSv.ne', le_of_mul_le_mul_right (by
    linarith [mul_le_mul_of_nonneg_left
      (eigenvalues₀_last_mul_le_re_star_dotProduct hA.isHermitian v) hτ.le]) hSv⟩
private lemma gda_dse_im_ne_zero_bounds {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Nonempty ι₂] {τ : ℝ} (hτ : 0 < τ) {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef)
    (B : Matrix ι₁ ι₂ ℝ) {C : Matrix ι₁ ι₁ ℝ} (hC : C.IsHermitian) {μ : ℂ} {z : ι₁ ⊕ ι₂ → ℂ}
    (hz : (gdaMatrix τ A B C).map (algebraMap ℝ ℂ) *ᵥ z = μ • z) (hu0 : z ∘ Sum.inl ≠ 0)
    (hμ1 : μ.im ≠ 0) : μ.im ^ 2 ≤ τ * ‖B‖ ^ 2 ∧
      2 * μ.re + τ * hA.isHermitian.eigenvalues₀
        ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ - ‖C‖ ≤ 0 := by
  classical
  set hAh := hA.isHermitian; set u := z ∘ Sum.inl; set Su := ∑ i, normSq (u i)
  set lamA := hAh.eigenvalues₀ ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hu_pos : 0 < Su := (sum_normSq_pos_iff u).mpr hu0
  obtain ⟨hdenom_pos, hre_eq, him_sum⟩ := gda_eigen_complex_balance hτ hA B hC hz
    fun k h0 ↦ hμ1 (by simpa using congrArg im h0); have him_eq := him_sum hμ1
  have hle : (μ.im ^ 2 / τ) * Su ≤ ‖B‖ ^ 2 * Su := by
    rw [show μ.im ^ 2 / τ * Su = (μ.im / τ) ^ 2 * (τ * Su) by field_simp [hτ.ne'], ← him_eq,
      Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (gda_wtilde_schur_and_bound hA B u).1
    rw [← mul_assoc, mul_one_div]; simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (div_le_one_of_le₀ (by rw [dseDenom]; linarith [sq_nonneg (μ.re / τ + hAh.eigenvalues k)])
        (hdenom_pos k).le) (normSq_nonneg _)
  have hα_sum_ge : (μ.re + τ * lamA) * Su ≤ ∑ k, ((μ.re / τ + hAh.eigenvalues k) /
      dseDenom τ A hA μ k) * normSq (dseW A hA B u k) := by
    rw [show (μ.re + τ * lamA) * Su = (μ.re / τ + lamA) * (τ * Su) by field_simp [hτ.ne'],
      ← him_eq, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ by
      rw [← mul_assoc, mul_one_div]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by linarith [eigenvalues₀_last_le_eigenvalues hAh k]) (hdenom_pos k).le) (normSq_nonneg _)
  exact ⟨((div_le_iff₀ hτ).mp (le_of_mul_le_mul_right hle hu_pos)).trans_eq (mul_comm _ _),
    nonpos_of_mul_nonpos_left
      (by linarith [(abs_le.mp (abs_re_star_dotProduct_map_mulVec_le_norm C u)).1]) hu_pos⟩
private lemma gda_dse_real_eigen_balance {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Nonempty ι₂] {τ : ℝ} (hτ : 0 < τ) {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef)
    (B : Matrix ι₁ ι₂ ℝ) {C : Matrix ι₁ ι₁ ℝ} (hC : C.IsHermitian) {μ : ℂ} {z : ι₁ ⊕ ι₂ → ℂ}
    (hz : (gdaMatrix τ A B C).map (algebraMap ℝ ℂ) *ᵥ z = μ • z) (hμ1 : μ.im = 0)
    (hμ_small : -(τ * hA.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) < μ.re) :
    (∀ k : ι₂, 0 < μ.re / τ + hA.isHermitian.eigenvalues k) ∧
    ((0 : ℝ) = μ.re * ∑ i, normSq ((z ∘ Sum.inl) i) +
      (star (z ∘ Sum.inl) ⬝ᵥ (C.map (algebraMap ℝ ℂ) *ᵥ (z ∘ Sum.inl))).re +
      ∑ k, (μ.re / τ + hA.isHermitian.eigenvalues k)⁻¹ * normSq (dseW A hA B (z ∘ Sum.inl) k)) := by
  classical
  set hAh := hA.isHermitian
  have hα_pos (k : ι₂) : 0 < μ.re / τ + hAh.eigenvalues k := by
    rw [show μ.re / τ + hAh.eigenvalues k = (μ.re + τ * hAh.eigenvalues k) / τ by
      field_simp [hτ.ne']]; exact div_pos (by nlinarith [eigenvalues₀_last_le_eigenvalues hAh k]) hτ
  have htau_ne (k : ι₂) : (τ * hAh.eigenvalues k : ℝ) + μ ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0; simp only [add_re, ofReal_re, zero_re] at hre
    have := mul_pos hτ (hα_pos k); rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at this; linarith
  obtain ⟨_, hre_eq, _⟩ := gda_eigen_complex_balance hτ hA B hC hz htau_ne
  simp_rw [show ∀ k : ι₂, (μ.re / τ + hAh.eigenvalues k) / dseDenom τ A hA μ k =
    (μ.re / τ + hAh.eigenvalues k)⁻¹ from fun k ↦ by rw [dseDenom, hμ1, zero_div,
      zero_pow two_ne_zero, add_zero, sq, div_mul_cancel_left₀ (hα_pos k).ne']] at hre_eq
  exact ⟨hα_pos, hre_eq⟩
private lemma block_row_normSq_le {l m n : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M₁ : Matrix l m ℝ} {M₂ : Matrix l n ℝ} {u : m → ℂ} {v : n → ℂ}
    {w : l → ℂ} {μ : ℂ} {R : ℝ} (h₁ : ‖M₁‖ ≤ R) (h₂ : ‖M₂‖ ≤ R)
    (heq : M₁.map (algebraMap ℝ ℂ) *ᵥ u + M₂.map (algebraMap ℝ ℂ) *ᵥ v = μ • w) :
    ‖μ‖ ^ 2 * ∑ k, normSq (w k) ≤ 2 * R ^ 2 * (∑ i, normSq (u i) + ∑ j, normSq (v j)) := by
  have hs : ‖μ‖ ^ 2 * ∑ k, normSq (w k) =
      ∑ k, normSq ((M₁.map (algebraMap ℝ ℂ) *ᵥ u + M₂.map (algebraMap ℝ ℂ) *ᵥ v) k) := by
    rw [heq]; simp_rw [Pi.smul_apply, smul_eq_mul, normSq_mul, ← Finset.mul_sum, normSq_eq_norm_sq]
  have hadd (x y : l → ℂ) : ∑ i, normSq ((x + y) i) ≤ 2 * (∑ i, normSq (x i) + ∑ i, normSq (y i)) :=
    by rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
       simp only [Pi.add_apply, normSq_apply, add_re, add_im]
       linarith [sq_nonneg ((x i).re - (y i).re), sq_nonneg ((x i).im - (y i).im)]
  linarith [hs.le.trans ((hadd _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (sum_normSq_mulVec_le M₁ u) (sum_normSq_mulVec_le M₂ v)) zero_le_two)),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg M₁) h₁ 2) (sum_normSq_nonneg u),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg M₂) h₂ 2) (sum_normSq_nonneg v)]
private lemma gda_dse_eigenvalue_norm_le {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {τ L : ℝ} (hτ : 2 ≤ τ) (hL : 0 ≤ L)
    {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ} (hAL : ‖A‖ ≤ L)
    (hBL : ‖B‖ ≤ L) (hCL : ‖C‖ ≤ L) {μ : ℂ} {z : ι₁ ⊕ ι₂ → ℂ} (hz0 : z ≠ 0)
    (hz : (gdaMatrix τ A B C).map (algebraMap ℝ ℂ) *ᵥ z = μ • z) : ‖μ‖ ≤ 2 * τ * L := by
  set Su := ∑ i, normSq (z (Sum.inl i)); set Sv := ∑ j, normSq (z (Sum.inr j))
  have hτ0 : 0 ≤ τ := by linarith
  have hS_pos : 0 < Su + Sv := by simpa [Su, Sv] using sum_normSq_block_pos hz0
  rw [gdaMatrix, fromBlocks_map, fromBlocks_mulVec] at hz
  have hbound₁ : ‖μ‖ ^ 2 * Su ≤ 2 * L ^ 2 * (Su + Sv) := by
    simpa [Su, Sv] using
      block_row_normSq_le (norm_neg C ▸ hCL) (norm_neg B ▸ hBL) (congrArg (· ∘ Sum.inl) hz)
  have hbound₂ : ‖μ‖ ^ 2 * Sv ≤ 2 * (τ * L) ^ 2 * (Su + Sv) := by
    simpa [Su, Sv] using block_row_normSq_le
      (by rw [norm_smul, Real.norm_of_nonneg hτ0, l2_opNorm_transpose_real]; gcongr)
      (by rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hτ0]; gcongr)
      (congrArg (· ∘ Sum.inr) hz)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_of_mul_le_mul_right
    (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ τ ^ 2 - 1 by nlinarith) (sq_nonneg L), hS_pos.le])
    hS_pos)
section
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
/-- **Proposition `prop:spectralradiusLI` (`Li et al. 2022, Lemma 5.2`, Appendix H.1)**:
under `AssumptionWorking A B C` and `τ > ‖C‖ / λ_min(A)`, `gdaMatrix τ A B C` is Hurwitz stable. -/
theorem re_lt_zero_of_assumptionWorking {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ}
    {C : Matrix ι₁ ι₁ ℝ} {τ : ℝ} (hW : AssumptionWorking A B C)
    (hτ : ‖C‖ / (hW.posDef_A.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) < τ) :
    IsHurwitzStable (gdaMatrix τ A B C) := by
  rw [isHurwitzStable_iff_forall_eigenvector]; intro μ z hz0 hz
  set hA := hW.posDef_A; set hAh := hA.isHermitian; set hS := hW.posDef_schur
  set lamA := hAh.eigenvalues₀ ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlamA := eigenvalues₀_last_pos_of_posDef hA
  have hτm : ‖C‖ < τ * lamA := (div_lt_iff₀ hlamA).mp hτ
  have hτ0 : 0 < τ := by nlinarith [norm_nonneg C]
  by_contra! hμ0; by_cases hu0 : z ∘ Sum.inl = 0
  · linarith [(gda_eigenvector_u_zero_re_im hτ0 hA B C hz0 hz hu0).2, mul_pos hτ0 hlamA]
  · by_cases hμ1 : μ.im = 0
    · set u := z ∘ Sum.inl; have hu_pos := (sum_normSq_pos_iff u).mpr hu0
      obtain ⟨hα_pos, hre_eq⟩ := gda_dse_real_eigen_balance hτ0 hA B hW.isHermitian_C hz hμ1
        (by linarith [mul_pos hτ0 hlamA])
      have hCu := (abs_le.mp (abs_re_star_dotProduct_map_mulVec_le_norm C u)).1
      by_cases hμC : ‖C‖ < μ.re
      · linarith [mul_pos (by linarith : 0 < μ.re - ‖C‖) hu_pos,
          Finset.sum_nonneg (s := Finset.univ) fun k _ ↦
            mul_nonneg (inv_nonneg.mpr (hα_pos k).le) (normSq_nonneg (dseW A hA B u k))]
      · push Not at hμC; set θ := (μ.re / τ) / lamA
        have hθ0 : 0 ≤ θ := div_nonneg (div_nonneg hμ0 hτ0.le) hlamA.le
        have hθ1 : θ < 1 := by rw [div_lt_one hlamA, div_lt_iff₀ hτ0]; linarith
        have hsum_ge : (1 - θ) * ∑ k, (hAh.eigenvalues k)⁻¹ * normSq (dseW A hA B u k) ≤
            ∑ k, (μ.re / τ + hAh.eigenvalues k)⁻¹ * normSq (dseW A hA B u k) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk := eigenvalues₀_last_le_eigenvalues hAh k; rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right (by
            rw [← div_eq_mul_inv, ← one_div,
              div_le_div_iff₀ (hlamA.trans_le hk) (hα_pos k), one_mul]
            nlinarith [div_mul_cancel₀ (μ.re / τ) hlamA.ne', mul_le_mul_of_nonneg_left hk hθ0,
              mul_nonneg hθ0 (div_nonneg hμ0 hτ0.le)]) (normSq_nonneg _)
        have hS_pos : 0 < (star u ⬝ᵥ (C.map (algebraMap ℝ ℂ) *ᵥ u)).re +
            ∑ k, (hAh.eigenvalues k)⁻¹ * normSq (dseW A hA B u k) :=
          (mul_pos (eigenvalues₀_last_pos_of_posDef hS) hu_pos).trans_le
            (schur_quadratic_lb hA B hS.isHermitian u); have hmul_C : θ * ‖C‖ ≤ μ.re := by
          dsimp [θ]; rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hτ0 hlamA)]
          exact mul_le_mul_of_nonneg_left hτm.le hμ0
        linarith [mul_le_mul_of_nonneg_left hCu hθ0, mul_nonneg (sub_nonneg.mpr hmul_C) hu_pos.le,
          mul_pos (sub_pos.mpr hθ1) hS_pos]
    · linarith [(gda_dse_im_ne_zero_bounds hτ0 hA B hW.isHermitian_C hz hu0 hμ1).2]
/-- For `AssumptionWorking A B C`, `τ > ‖C‖ / λ_min(A)`, and `0 < γ < gammaDot (gdaMatrix τ A B C)`,
`matSpectralRadius (1 + γ • gdaMatrix τ A B C) < 1`. -/
theorem gda_stabilizes_of_dse {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ}
    {C : Matrix ι₁ ι₁ ℝ} {τ γ : ℝ} (hW : AssumptionWorking A B C)
    (hτ : ‖C‖ / (hW.posDef_A.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) < τ)
    (hγ0 : 0 < γ) (hγ : γ < gammaDot (gdaMatrix τ A B C)) :
    matSpectralRadius (1 + γ • gdaMatrix τ A B C) < 1 :=
  matSpectralRadius_one_add_smul_lt_one_of_isHurwitzStable (re_lt_zero_of_assumptionWorking hW hτ)
    hγ0 hγ
/-- **Proposition `prop:spectralradiusLIrate` (`Li et al. 2022, Lemma 5.3`, Appendix H.2)**:
under `AssumptionWorking A B C`, `τ ≥ 2 * L_g / λ_min(A)`, and `γ = 1 / (4 * τ * L_g)`,
`matSpectralRadius (1 + γ • gdaMatrix τ A B C) ≤ 1 - μ_g / (16 * τ * L_g)`. -/
theorem spectralRadius_gda_rate_dse {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ}
    {C : Matrix ι₁ ι₁ ℝ} {τ : ℝ} (hW : AssumptionWorking A B C)
    (hτ : 2 * gdaL A B C / (hW.posDef_A.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ≤ τ) :
    let L := gdaL A B C; let μg := gdaMu A B C hW.posDef_schur.isHermitian; let γ := 1 / (4 * τ * L)
    matSpectralRadius (1 + γ • gdaMatrix τ A B C) ≤ 1 - μg / (16 * τ * L) := by
  dsimp only; set L := gdaL A B C; set μg := gdaMu A B C hW.posDef_schur.isHermitian
  set γ := 1 / (4 * τ * L); set hA := hW.posDef_A; set hAh := hA.isHermitian
  set hS := hW.posDef_schur
  set lamA := hAh.eigenvalues₀ ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlamA := eigenvalues₀_last_pos_of_posDef hA; have hL_pos := gdaL_pos hA B C
  have hL_ne : L ≠ 0 := hL_pos.ne'; have hμg_pos := gdaMu_pos hW
  have hμg_le_L := gdaMu_le_gdaL A B C hS.isHermitian; have hA_le : ‖A‖ ≤ L := le_max_left _ _
  have hB_le : ‖B‖ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hC_le : ‖C‖ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hτ_mul : 2 * L ≤ τ * lamA := (div_le_iff₀ hlamA).mp hτ; have hτ_ge_two : 2 ≤ τ := by
    have := (eigenvalues₀_last_le_l2_opNorm hAh).trans hA_le; by_contra! h; nlinarith
  have hτ_pos : 0 < τ := by linarith
  have hhurw := re_lt_zero_of_assumptionWorking hW
    ((div_lt_iff₀ hlamA).mpr (show ‖C‖ < τ * lamA by linarith))
  have hr_nonneg : 0 ≤ 1 - μg / (16 * τ * L) := sub_nonneg.mpr (div_le_one_of_le₀
    (by linarith [mul_le_mul_of_nonneg_right hτ_ge_two hL_pos.le]) (by positivity))
  rw [matSpectralRadius_le_iff hr_nonneg, spectrum_one_add_smul]; rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨z, hz0, hz⟩ := (mem_spectrum_complex_iff_exists_eigenvector _ _).mp hμ
  have hμ_neg : μ.re < 0 := hhurw μ hμ
  have hμ_bound := gda_dse_eigenvalue_norm_le hτ_ge_two hL_pos.le hA_le hB_le hC_le hz0 hz
  have h1g_lower : (1 / 2 : ℝ) ≤ 1 + γ * μ.re := by
    nlinarith [(abs_le.mp (abs_re_le_norm μ)).1, show 0 ≤ γ by positivity,
      show γ * (2 * τ * L) = 1 / 2 by dsimp [γ]; field_simp [hτ_pos.ne', hL_ne]; ring]
  have finish_real (hμim : μ.im = 0) (hμre : μ.re ≤ -μg) :
      ‖1 + (γ : ℂ) * μ‖ ≤ 1 - μg / (16 * τ * L) := by
    rw [show μ = (μ.re : ℂ) from Complex.ext rfl (by simp [hμim]), show (1 : ℂ) + (γ : ℂ) *
      (μ.re : ℂ) = ((1 + γ * μ.re : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    have : μg / (16 * τ * L) ≤ γ * μg := by
      rw [show γ * μg = μg / (4 * τ * L) by dsimp [γ]; ring]
      exact div_le_div_of_nonneg_left hμg_pos.le (by positivity) (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left hμre (by positivity : 0 ≤ γ)]
  by_cases hu0 : z ∘ Sum.inl = 0
  · have hu := gda_eigenvector_u_zero_re_im hτ_pos hA B C hz0 hz hu0
    exact finish_real hu.1 (by linarith [hu.2])
  · by_cases hμ1 : μ.im = 0
    · by_cases hμ_small : μ.re ≤ -(τ * lamA)
      · exact finish_real hμ1 (by linarith)
      · push Not at hμ_small; set u := z ∘ Sum.inl; have hu_pos := (sum_normSq_pos_iff u).mpr hu0
        obtain ⟨hα_pos, hre_eq⟩ :=
          gda_dse_real_eigen_balance hτ_pos hA B hW.isHermitian_C hz hμ1 hμ_small
        have hsum_ge : ∑ k, (hAh.eigenvalues k)⁻¹ * normSq (dseW A hA B u k) ≤
            ∑ k, (μ.re / τ + hAh.eigenvalues k)⁻¹ * normSq (dseW A hA B u k) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (inv_anti₀ (hα_pos k)
            (by linarith [div_neg_of_neg_of_pos hμ_neg hτ_pos])) (normSq_nonneg _)
        have hμg_le_S : μg ≤ hS.isHermitian.eigenvalues₀ ⟨Fintype.card ι₁ - 1,
            Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
          dsimp [μg]; rw [gdaMu_def]; exact min_le_right _ _
        have hle_zero : (μ.re + μg) * ∑ i, normSq (u i) ≤ 0 := by
          linarith [schur_quadratic_lb hA B hS.isHermitian u,
            mul_le_mul_of_nonneg_right hμg_le_S hu_pos.le]
        exact finish_real hμ1 (by linarith [nonpos_of_mul_nonpos_left hle_zero hu_pos])
    · obtain ⟨hμim_sq, h2μ_le⟩ := gda_dse_im_ne_zero_bounds hτ_pos hA B hW.isHermitian_C hz hu0 hμ1
      have hterm1 : μ.re + γ * μ.re ^ 2 ≤ -(L / 4) := by nlinarith
      have hterm2 : γ * μ.im ^ 2 ≤ L / 4 := (mul_le_mul_of_nonneg_left (hμim_sq.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg B) hB_le 2) hτ_pos.le))
        (by positivity)).trans_eq (by dsimp [γ]; field_simp [hτ_pos.ne', hL_ne])
      have hbr : 2 * μ.re + γ * normSq μ ≤ -μg / 2 := by rw [normSq_apply, ← sq, ← sq]; linarith
      refine le_of_pow_le_pow_left₀ two_ne_zero hr_nonneg ?_
      rw [norm_one_add_mul_sq, show (1 - μg / (16 * τ * L)) ^ 2 =
        1 - μg / (8 * τ * L) + (μg / (16 * τ * L)) ^ 2 by ring]
      have h1 : γ * (2 * μ.re + γ * normSq μ) ≤ -(μg / (8 * τ * L)) :=
        (mul_le_mul_of_nonneg_left hbr (by positivity)).trans_eq (by dsimp [γ]; ring)
      linarith [h1, sq_nonneg (μg / (16 * τ * L))]
end
end DSEAnalysis

/-! ### 5. Ky Fan Inequality, DNE Similarity, and `Zhang et al. 2022, Theorem 4` (Appendix J) -/
section DNEAnalysis
/-- The symmetric part `(1 / 2) • (M + Mᵀ)` of any real square matrix `M` is Hermitian. -/
theorem isHermitian_symmPart {ι : Type*} (M : Matrix ι ι ℝ) :
    ((1 / 2 : ℝ) • (M + Mᵀ)).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]; ring
/-- **Ky Fan / Bendixson real-part inequality**: for any real square matrix `M`, every complex
eigenvalue `μ` of `M` satisfies `μ.re ≤ λ_max ((1 / 2) • (M + Mᵀ))`. -/
theorem re_le_eigenvalues₀_zero_symmPart {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))) :
    μ.re ≤ (isHermitian_symmPart M).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  obtain ⟨z, hz0, hz⟩ := (mem_spectrum_complex_iff_exists_eigenvector M μ).mp hμ
  set hS := isHermitian_symmPart M
  have hsym (x : EuclideanSpace ℝ ι) : ⟪x, ((1 / 2 : ℝ) • (M + Mᵀ)).toEuclideanLin x⟫_ℝ =
      ⟪x, M.toEuclideanLin x⟫_ℝ := by
    simp only [← toEuclideanCLM_apply, inner_toEuclideanCLM, smul_mulVec, add_mulVec,
      dotProduct_smul, dotProduct_add, smul_eq_mul]
    rw [dotProduct_mulVec x.ofLp Mᵀ, vecMul_transpose, dotProduct_comm (M *ᵥ x.ofLp)]; ring
  have hle := add_le_add (hS.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
    (WithLp.toLp 2 fun i ↦ (z i).re)) (hS.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
    (WithLp.toLp 2 fun i ↦ (z i).im))
  rw [← mul_add, euclideanSpace_norm_sq_re_add_im z, hsym, hsym] at hle
  simp only [← toEuclideanCLM_apply, inner_toEuclideanCLM] at hle
  rw [← re_star_dotProduct_map_mulVec, hz, dotProduct_smul, smul_eq_mul,
    star_dotProduct_self_eq_sum_normSq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hle
  exact le_of_mul_le_mul_right hle ((sum_normSq_pos_iff z).mpr hz0)
/-- Symmetrized similarity matrix `M̃_g = [[-τ A, √τ Bᵀ], [-√τ B, -C]]` on `ι₂ ⊕ ι₁`. -/
def dneTiltedMatrix {ι₁ ι₂ : Type*} (τ : ℝ) (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ)
    (C : Matrix ι₁ ι₁ ℝ) : Matrix (ι₂ ⊕ ι₁) (ι₂ ⊕ ι₁) ℝ :=
  Matrix.fromBlocks (-τ • A) (Real.sqrt τ • Bᵀ) (-Real.sqrt τ • B) (-C)
theorem dneTiltedMatrix_def {ι₁ ι₂ : Type*} (τ : ℝ) (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ)
    (C : Matrix ι₁ ι₁ ℝ) : dneTiltedMatrix τ A B C =
      Matrix.fromBlocks (-τ • A) (Real.sqrt τ • Bᵀ) (-Real.sqrt τ • B) (-C) := rfl
/-- Similarity identity in Appendix J (lines 2260–2290): for `τ > 0`, `gdaMatrix τ A B C` and
`dneTiltedMatrix τ A B C` are conjugate via explicit mutually inverse block transformations. -/
theorem dneMatrix_similar {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {τ : ℝ} (hτ : 0 < τ) (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ)
    (C : Matrix ι₁ ι₁ ℝ) :
    let P : Matrix (ι₂ ⊕ ι₁) (ι₁ ⊕ ι₂) ℝ :=
      Matrix.fromBlocks 0 ((Real.sqrt τ)⁻¹ • (1 : Matrix ι₂ ι₂ ℝ)) (1 : Matrix ι₁ ι₁ ℝ) 0
    let Q : Matrix (ι₁ ⊕ ι₂) (ι₂ ⊕ ι₁) ℝ :=
      Matrix.fromBlocks 0 (1 : Matrix ι₁ ι₁ ℝ) (Real.sqrt τ • (1 : Matrix ι₂ ι₂ ℝ)) 0
    P * Q = 1 ∧ Q * P = 1 ∧ P * gdaMatrix τ A B C * Q = dneTiltedMatrix τ A B C := by
  dsimp only; have hs : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  refine ⟨by ext (i | i) (j | j) <;> simp [fromBlocks_multiply, smul_smul, mul_inv_cancel₀ hs,
      Matrix.one_apply], by ext (i | i) (j | j) <;> simp [fromBlocks_multiply, smul_smul,
      inv_mul_cancel₀ hs, Matrix.one_apply], ?_⟩
  rw [gdaMatrix_def, dneTiltedMatrix_def, fromBlocks_multiply, fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.smul_apply, neg_smul]
  · field_simp [hs]
  · field_simp [hs]; rw [Real.sq_sqrt hτ.le]
/-- Spectrum invariance between `gdaMatrix τ A B C` and `dneTiltedMatrix τ A B C` for `τ > 0`. -/
theorem spectrum_dneTiltedMatrix {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {τ : ℝ} (hτ : 0 < τ) (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ)
    (C : Matrix ι₁ ι₁ ℝ) : spectrum ℂ ((dneTiltedMatrix τ A B C).map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((gdaMatrix τ A B C).map (algebraMap ℝ ℂ)) :=
  let ⟨hPQ, hQP, hconj⟩ := dneMatrix_similar hτ A B C
  spectrum_eq_of_conj_inv (gdaMatrix τ A B C) (dneTiltedMatrix τ A B C) _ _ hPQ hQP hconj.symm
/-- **DNE Hurwitz stability (Appendix J, `Proposition 26` of `jin2020local`)**: if `A.PosDef`,
`C.PosDef`, and `τ > 0`, then `gdaMatrix τ A B C` is Hurwitz stable. -/
theorem re_lt_zero_of_dne {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ}
    {C : Matrix ι₁ ι₁ ℝ} {τ : ℝ} (hA : A.PosDef) (hC : C.PosDef) (hτ : 0 < τ) :
    IsHurwitzStable (gdaMatrix τ A B C) := by
  intro μ hμ; rw [← spectrum_dneTiltedMatrix hτ A B C] at hμ; set M := dneTiltedMatrix τ A B C
  have hky := re_le_eigenvalues₀_zero_symmPart M hμ
  set S := (1 / 2 : ℝ) • (M + Mᵀ); set hS := isHermitian_symmPart M
  have hS_blocks : S = fromBlocks (-τ • A) 0 0 (-C) := by
    ext (i | i) (j | j) <;> simp [S, M, dneTiltedMatrix, neg_smul,
      show ∀ i j, A j i = A i j from fun i j ↦ by simpa using hA.isHermitian.apply i j,
      show ∀ i j, C j i = C i j from fun i j ↦ by simpa using hC.isHermitian.apply i j] <;> ring
  set hT := isSymmetric_toEuclideanLin_iff.mpr hS
  set idx : Fin (Fintype.card (ι₂ ⊕ ι₁)) := ⟨0, Fintype.card_pos⟩
  set v₀ := (hT.eigenvectorBasis finrank_euclideanSpace) idx
  have hnorm : ‖v₀‖ = 1 := (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 idx
  have heig : hS.eigenvalues₀ idx = v₀.ofLp ⬝ᵥ (S *ᵥ v₀.ofLp) := by
    rw [← inner_toEuclideanCLM, toEuclideanCLM_apply, show S.toEuclideanLin v₀ =
      hS.eigenvalues₀ idx • v₀ by simpa only [IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id,
        id_eq] using hT.apply_eigenvectorBasis finrank_euclideanSpace idx,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
  set x₁ := v₀.ofLp ∘ Sum.inl; set x₂ := v₀.ofLp ∘ Sum.inr
  rw [hS_blocks] at heig; simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
    dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, smul_mulVec,
    dotProduct_neg, dotProduct_smul, smul_eq_mul] at heig
  have hpos : 0 < τ * (x₁ ⬝ᵥ (A *ᵥ x₁)) + (x₂ ⬝ᵥ (C *ᵥ x₂)) := by
    by_cases hx₁ : x₁ = 0
    · simpa [hx₁] using hC.dotProduct_mulVec_pos fun h0 ↦ zero_ne_one <| by
        rw [← hnorm, show v₀ = 0 from PiLp.ext fun x ↦ match x with
          | Sum.inl i => congrFun hx₁ i | Sum.inr j => congrFun h0 j, norm_zero]
    · have := hA.dotProduct_mulVec_pos hx₁; have := hC.posSemidef.dotProduct_mulVec_nonneg x₂
      simp only [star_trivial] at *; nlinarith
  dsimp only [x₁, x₂] at hpos; linarith
section
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
/-- Under `A.PosDef`, `C.PosDef`, `τ > 0`, and `0 < γ < gammaDot (gdaMatrix τ A B C)`,
`matSpectralRadius (1 + γ • gdaMatrix τ A B C) < 1`. -/
theorem gda_stabilizes_of_dne {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ}
    {τ γ : ℝ} (hA : A.PosDef) (hC : C.PosDef) (hτ : 0 < τ) (hγ0 : 0 < γ)
    (hγ : γ < gammaDot (gdaMatrix τ A B C)) :
    matSpectralRadius (1 + γ • gdaMatrix τ A B C) < 1 :=
  matSpectralRadius_one_add_smul_lt_one_of_isHurwitzStable (re_lt_zero_of_dne hA hC hτ) hγ0 hγ
/-- Strict `τ = 1` DNE rate (`Zhang et al. 2022, Theorem 4`, Appendix J line 2321):
`matSpectralRadius (1 + γ • gdaMatrix 1 A B C) < 1 - μ̄_g ^ 2 / (4 L_g ^ 2)`. -/
theorem spectralRadius_gda_rate_dne_lt {A : Matrix ι₂ ι₂ ℝ} (B : Matrix ι₁ ι₂ ℝ)
    {C : Matrix ι₁ ι₁ ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    let L := gdaL A B C; let μbar := dneMuBar A C hA.isHermitian hC.isHermitian
    let γ := μbar / (2 * L ^ 2)
    matSpectralRadius (1 + γ • gdaMatrix 1 A B C) < 1 - μbar ^ 2 / (4 * L ^ 2) := by
  dsimp only; set L := gdaL A B C; set μbar := dneMuBar A C hA.isHermitian hC.isHermitian
  set γ := μbar / (2 * L ^ 2); set hAh := hA.isHermitian; set hCh := hC.isHermitian
  have hL_pos := gdaL_pos hA B C; have hμbar_pos := dneMuBar_pos hA hC
  have hAL : ‖A‖ ≤ L := le_max_left _ _
  have hBL : ‖B‖ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hCL : ‖C‖ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hr_pos : 0 < 1 - μbar ^ 2 / (4 * L ^ 2) := sub_pos.mpr ((div_lt_one (by positivity)).mpr <|
    by nlinarith [pow_le_pow_left₀ hμbar_pos.le (dneMuBar_le_gdaL A B C hAh hCh) 2,
      sq_pos_of_pos hL_pos])
  rw [matSpectralRadius_lt_iff hr_pos, spectrum_one_add_smul]; rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨z, hz0, hz⟩ := (mem_spectrum_complex_iff_exists_eigenvector _ _).mp hμ
  set u := z ∘ Sum.inl; set v := z ∘ Sum.inr; set Aℂ := A.map (algebraMap ℝ ℂ)
  set Bℂ := B.map (algebraMap ℝ ℂ); set Cℂ := C.map (algebraMap ℝ ℂ)
  obtain ⟨heq1, h2⟩ := gdaMatrix_eigen_rows hz; simp only [ofReal_one, one_smul] at h2
  have hdot : star u ⬝ᵥ (Cℂ *ᵥ u) + star v ⬝ᵥ (Aℂ *ᵥ v) + (star u ⬝ᵥ (Bℂ *ᵥ v) -
      star v ⬝ᵥ (Bℂᵀ *ᵥ u)) = -(μ * (star u ⬝ᵥ u + star v ⬝ᵥ v)) := by
    have hd1 := congrArg (star u ⬝ᵥ ·) heq1
    have hd2 := congrArg (star v ⬝ᵥ ·) (show -(Bℂᵀ *ᵥ u) + Aℂ *ᵥ v = -(μ • v) by
      simpa only [neg_add_rev, neg_neg, neg_mulVec, add_comm] using congrArg Neg.neg h2)
    simp only [dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul] at hd1 hd2
    linear_combination hd1 + hd2
  rw [star_dotProduct_self_eq_sum_normSq, star_dotProduct_self_eq_sum_normSq] at hdot
  set Su := ∑ i, normSq (u i); set Sv := ∑ j, normSq (v j)
  have hS_pos : 0 < Su + Sv := sum_normSq_block_pos hz0
  have hBconj : star v ⬝ᵥ (Bℂᵀ *ᵥ u) = star (star u ⬝ᵥ (Bℂ *ᵥ v)) := by
    dsimp only [Bℂ]; rw [dotProduct_mulVec (star u), star_vecMul_map_ofReal]
    simp [dotProduct, mul_comm]
  have hdot_re : (star u ⬝ᵥ (Cℂ *ᵥ u)).re + (star v ⬝ᵥ (Aℂ *ᵥ v)).re = -(μ.re * (Su + Sv)) := by
    simpa only [add_re, hBconj, sub_re, Complex.star_def, conj_re, sub_self, add_zero, neg_re,
      mul_re, ← ofReal_add, ofReal_re, ofReal_im, mul_zero, sub_zero] using congrArg re hdot
  have hdot_im : (star u ⬝ᵥ (Bℂ *ᵥ v) - star v ⬝ᵥ (Bℂᵀ *ᵥ u)).im = -(μ.im * (Su + Sv)) := by
    simpa only [add_im, Aℂ, Cℂ, im_star_dotProduct_map_mulVec_self hCh u,
      im_star_dotProduct_map_mulVec_self hAh v, zero_add, neg_im, mul_im, ← ofReal_add, ofReal_re,
      ofReal_im, mul_zero, add_zero] using congrArg im hdot
  have hSu_nn := sum_normSq_nonneg u; have hSv_nn := sum_normSq_nonneg v
  have hμre_upper : μ.re ≤ -μbar := le_of_mul_le_mul_right (by
    have h1 := (mul_le_mul_of_nonneg_right (min_le_right _ _ : μbar ≤ hCh.eigenvalues₀ _)
      hSu_nn).trans (eigenvalues₀_last_mul_le_re_star_dotProduct hCh u)
    have h2 := (mul_le_mul_of_nonneg_right (min_le_left _ _ : μbar ≤ hAh.eigenvalues₀ _)
      hSv_nn).trans (eigenvalues₀_last_mul_le_re_star_dotProduct hAh v)
    dsimp only [μbar, Su, Sv] at h1 h2 ⊢; rw [dneMuBar_def]; linarith) hS_pos
  have hμre_abs : |μ.re| ≤ L := le_of_mul_le_mul_right (by
    rw [show |μ.re| * (Su + Sv) = |(star u ⬝ᵥ (Cℂ *ᵥ u)).re + (star v ⬝ᵥ (Aℂ *ᵥ v)).re| by
      rw [hdot_re, abs_neg, abs_mul, abs_of_pos hS_pos]]
    exact (abs_add_le _ _).trans ((add_le_add (abs_re_star_dotProduct_map_mulVec_le_norm C u)
      (abs_re_star_dotProduct_map_mulVec_le_norm A v)).trans (by nlinarith))) hS_pos
  have hμim_abs : |μ.im| ≤ L := le_of_mul_le_mul_right (by
    rw [show |μ.im| * (Su + Sv) = 2 * |(star u ⬝ᵥ (Bℂ *ᵥ v)).im| by
      rw [← abs_of_pos hS_pos, ← abs_mul, ← abs_neg, ← hdot_im, show (star u ⬝ᵥ (Bℂ *ᵥ v) -
        star v ⬝ᵥ (Bℂᵀ *ᵥ u)).im = 2 * (star u ⬝ᵥ (Bℂ *ᵥ v)).im by
        rw [hBconj, sub_im, Complex.star_def, conj_im]; ring, abs_mul, abs_of_pos two_pos]]
    exact ((mul_le_mul_of_nonneg_left (abs_im_le_norm _) zero_le_two).trans
      (two_mul_norm_star_dotProduct_map_mulVec_le B u v)).trans (by nlinarith)) hS_pos
  have hnormSq_le : normSq μ ≤ 2 * L ^ 2 := by
    rw [normSq_apply, ← sq, ← sq]
    nlinarith [sq_abs μ.re, sq_abs μ.im, abs_nonneg μ.re, abs_nonneg μ.im]
  have hbr : 2 * μ.re + γ * normSq μ ≤ -μbar := by
    nlinarith [div_mul_cancel₀ μbar (by positivity : 2 * L ^ 2 ≠ 0), show 0 ≤ γ by positivity]
  refine lt_of_pow_lt_pow_left₀ 2 hr_pos.le ?_
  rw [norm_one_add_mul_sq, show (1 - μbar ^ 2 / (4 * L ^ 2)) ^ 2 =
    1 - μbar ^ 2 / (2 * L ^ 2) + (μbar ^ 2 / (4 * L ^ 2)) ^ 2 by ring]
  have h1 : γ * (2 * μ.re + γ * normSq μ) ≤ -(μbar ^ 2 / (2 * L ^ 2)) :=
    (mul_le_mul_of_nonneg_left hbr (by positivity)).trans_eq (by dsimp only [γ]; ring)
  linarith [h1, show 0 < (μbar ^ 2 / (4 * L ^ 2)) ^ 2 by positivity]
/-- `τ = 1` DNE rate (`Theorem thm:gdaloccvgDNE`, line 657):
`matSpectralRadius (1 + γ • gdaMatrix 1 A B C) ≤ 1 - μ̄_g ^ 2 / (4 L_g ^ 2)`. -/
theorem spectralRadius_gda_rate_dne {A : Matrix ι₂ ι₂ ℝ} (B : Matrix ι₁ ι₂ ℝ) {C : Matrix ι₁ ι₁ ℝ}
    (hA : A.PosDef) (hC : C.PosDef) :
    let L := gdaL A B C; let μbar := dneMuBar A C hA.isHermitian hC.isHermitian
    let γ := μbar / (2 * L ^ 2)
    matSpectralRadius (1 + γ • gdaMatrix 1 A B C) ≤ 1 - μbar ^ 2 / (4 * L ^ 2) :=
  (spectralRadius_gda_rate_dne_lt B hA hC).le
end
end DNEAnalysis

end Papers.arxiv_2405_13392
