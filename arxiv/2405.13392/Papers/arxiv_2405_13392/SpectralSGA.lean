module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixin Zhang, "Local convergence of
   simultaneous min-max algorithms to differential equilibrium on Riemannian manifold",
   arXiv:2405.13392 (v1), https://arxiv.org/abs/2405.13392v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13392.SpectralGDA
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
/-! # Hurwitz Stability and Spectral Convergence Rates for Asymptotic `τ`-SGA
Spectral analysis of `M_s` (Sec. 3.3, App. K.2–K.4 of `arXiv:2405.13392v1`): `sgaAsympMatrix`,
`sgaL`, `sgaMu`, `re_lt_zero_sga_of_assumptionWorking`, `sga_eigenvalue_bounds`,
`spectralRadius_sga_rate_dse`, `sga_tau_threshold_lt_gda`, and `sga_rate_lt_gda_rate`.
## Formalization Notes
None. -/
@[expose] public section
noncomputable section
open Complex Matrix
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
namespace Papers.arxiv_2405_13392
/-! ### 1. Asymptotic `τ`-SGA Block Matrix and Spectral Parameters -/
section SGAParameters
private abbrev minIdx (ι : Type*) [Fintype ι] [Nonempty ι] : Fin (Fintype.card ι) :=
  ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
private abbrev maxIdx (ι : Type*) [Fintype ι] [Nonempty ι] : Fin (Fintype.card ι) :=
  ⟨0, Fintype.card_pos⟩
section
variable {ι₁ ι₂ : Type*} [Fintype ι₂] (τ θ : ℝ)
  (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ)
/-- Asymptotic `τ`-SGA Jacobian matrix `M_s` (`eq:lintransformAsympSGA`, line 758). -/
def sgaAsympMatrix : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ :=
  gdaMatrix τ A B C + θ • Matrix.fromBlocks (-(B * Bᵀ)) (B * Aᵀ) 0 0
theorem sgaAsympMatrix_def : sgaAsympMatrix τ θ A B C =
    gdaMatrix τ A B C + θ • Matrix.fromBlocks (-(B * Bᵀ)) (B * Aᵀ) 0 0 := rfl
@[simp] theorem sgaAsympMatrix_zero_theta : sgaAsympMatrix τ 0 A B C = gdaMatrix τ A B C := by
  simp [sgaAsympMatrix]
@[simp] theorem sgaAsympMatrix_apply₁₁ (i j : ι₁) :
    sgaAsympMatrix τ θ A B C (Sum.inl i) (Sum.inl j) = -C i j - θ * (B * Bᵀ) i j := by
  simp [sgaAsympMatrix, sub_eq_add_neg]
@[simp] theorem sgaAsympMatrix_apply₁₂ (i : ι₁) (j : ι₂) :
    sgaAsympMatrix τ θ A B C (Sum.inl i) (Sum.inr j) = -B i j + θ * (B * Aᵀ) i j := by
  simp [sgaAsympMatrix]
@[simp] theorem sgaAsympMatrix_apply₂₁ (i : ι₂) (j : ι₁) :
    sgaAsympMatrix τ θ A B C (Sum.inr i) (Sum.inl j) = τ * B j i := by simp [sgaAsympMatrix]
@[simp] theorem sgaAsympMatrix_apply₂₂ (i j : ι₂) :
    sgaAsympMatrix τ θ A B C (Sum.inr i) (Sum.inr j) = -(τ * A i j) := by simp [sgaAsympMatrix]
/-- When `A.IsHermitian`, `B * Aᵀ = B * A` (`eq:lintransformAsympSGA` vs. Appendix K). -/
theorem sgaAsympMatrix_eq_of_isHermitian {A : Matrix ι₂ ι₂ ℝ} (hA : A.IsHermitian) :
    sgaAsympMatrix τ θ A B C =
      gdaMatrix τ A B C + θ • Matrix.fromBlocks (-(B * Bᵀ)) (B * A) 0 0 := by
  rw [sgaAsympMatrix_def, show Aᵀ = A by simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq]
/-- Reparameterization `μ = θ * (2 / (τ * (τ + 1)))` (`prop:spectralradiusLisga`). -/
theorem sgaAsympMatrix_reparam {τ θ μ : ℝ} (hτ0 : τ ≠ 0) (hτ1 : τ + 1 ≠ 0)
    (hμ : μ = θ * (2 / (τ * (τ + 1)))) :
    gdaMatrix τ A B C + (μ * ((τ + 1) * τ / 2)) • Matrix.fromBlocks (-(B * Bᵀ)) (B * Aᵀ) 0 0 =
      sgaAsympMatrix τ θ A B C := by
  rw [show μ * ((τ + 1) * τ / 2) = θ by rw [hμ]; field_simp [hτ0, hτ1], sgaAsympMatrix_def]
end
section
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
/-- Operator-norm Lipschitz constant `L_s = max ‖A‖ (max ‖B‖ ‖C + θ • (B * Bᵀ)‖)` (line 772). -/
def sgaL (θ : ℝ) (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) : ℝ :=
  max ‖A‖ (max ‖B‖ ‖C + θ • (B * Bᵀ)‖)
theorem sgaL_def (θ : ℝ) (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) :
    sgaL θ A B C = max ‖A‖ (max ‖B‖ ‖C + θ • (B * Bᵀ)‖) := rfl
@[simp] theorem sgaL_zero (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) :
    sgaL 0 A B C = gdaL A B C := by simp [sgaL, gdaL_def]
end
section
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂]
/-- Strong-convexity-concavity DSE parameter `μ_s = min (L_s, λ_min(C + B A⁻¹ Bᵀ))` (line 773). -/
def sgaMu (θ : ℝ) (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ)
    (hS : (C + B * A⁻¹ * Bᵀ).IsHermitian) : ℝ := min (sgaL θ A B C)
  (hS.eigenvalues₀ ⟨Fintype.card ι₁ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
theorem sgaMu_def (θ : ℝ) (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ)
    (hS : (C + B * A⁻¹ * Bᵀ).IsHermitian) : sgaMu θ A B C hS = min (sgaL θ A B C)
      (hS.eigenvalues₀ ⟨Fintype.card ι₁ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := rfl
@[simp] theorem sgaMu_zero (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ)
    (hS : (C + B * A⁻¹ * Bᵀ).IsHermitian) : sgaMu 0 A B C hS = gdaMu A B C hS := by
  simp [sgaMu, gdaMu_def]
theorem sgaMu_le_sgaL (θ : ℝ) (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ)
    (hS : (C + B * A⁻¹ * Bᵀ).IsHermitian) : sgaMu θ A B C hS ≤ sgaL θ A B C := min_le_left _ _
end
private lemma eigenvalues₀_last_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : 0 < hM.isHermitian.eigenvalues₀ (minIdx ι) := by
  rw [← hM.isHermitian.eigenvalues_apply_equivOfCardEq]; exact hM.eigenvalues_pos _
private lemma eigenvalues₀_last_le_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (k : ι) :
    hM.eigenvalues₀ (minIdx ι) ≤ hM.eigenvalues k := by
  rw [← (Fintype.equivOfCardEq (Fintype.card_fin _)).apply_symm_apply k,
    IsHermitian.eigenvalues_apply_equivOfCardEq]
  exact hM.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp; omega)
private lemma eigenvalues_le_eigenvalues₀_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (k : ι) :
    hM.eigenvalues k ≤ hM.eigenvalues₀ (maxIdx ι) := by
  rw [← (Fintype.equivOfCardEq (Fintype.card_fin _)).apply_symm_apply k,
    IsHermitian.eigenvalues_apply_equivOfCardEq]; exact hM.eigenvalues₀_antitone (Fin.zero_le _)
/-- For positive-definite `A` on nonempty `ι₂`, `λ_max(A) = ‖A‖`. -/
theorem eigenvalues₀_zero_eq_l2_opNorm_of_posDef {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    [Nonempty ι₂] {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) :
    hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = ‖A‖ := by
  set hAh := hA.isHermitian; set idx := maxIdx ι₂; have hT := isSymmetric_toEuclideanLin_iff.mpr hAh
  set b := hT.eigenvectorBasis finrank_euclideanSpace; have hn : ‖b idx‖ = 1 := b.orthonormal.1 idx
  refine le_antisymm ?_ ?_
  · have heig : A.toEuclideanLin (b idx) = hAh.eigenvalues₀ idx • b idx := by
      simpa only [IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
        hT.apply_eigenvectorBasis finrank_euclideanSpace idx
    rw [show hAh.eigenvalues₀ idx = ⟪b idx, A.toEuclideanLin (b idx)⟫_ℝ by
      rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]]
    exact (real_inner_le_norm (b idx) (A.toEuclideanLin (b idx))).trans (by
      simpa [l2_opNorm_toEuclideanCLM, hn] using
        (toEuclideanCLM (n := ι₂) (𝕜 := ℝ) A).le_opNorm (b idx))
  · rw [← l2_opNorm_toEuclideanCLM]
    exact (toEuclideanCLM (n := ι₂) (𝕜 := ℝ) A).opNorm_le_bound
      (hA.posSemidef.eigenvalues₀_nonneg idx)
      fun x ↦ hA.posSemidef.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm x
/-- Positivity of `sgaL θ A B C` when `A.PosDef` on a nonempty index type `ι₂`. -/
theorem sgaL_pos {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Nonempty ι₂] (θ : ℝ) {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (B : Matrix ι₁ ι₂ ℝ)
    (C : Matrix ι₁ ι₁ ℝ) : 0 < sgaL θ A B C :=
  (((eigenvalues₀_last_pos_of_posDef hA).trans_le
    (hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))).trans_eq
    (eigenvalues₀_zero_eq_l2_opNorm_of_posDef hA)).trans_le (le_max_left _ _)
/-- Positivity of `sgaMu θ A B C` under `AssumptionWorking A B C` on nonempty index types. -/
theorem sgaMu_pos {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Nonempty ι₂] (θ : ℝ) {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ}
    {C : Matrix ι₁ ι₁ ℝ} (hW : AssumptionWorking A B C) :
    0 < sgaMu θ A B C hW.posDef_schur.isHermitian :=
  lt_min (sgaL_pos θ hW.posDef_A B C) (eigenvalues₀_last_pos_of_posDef hW.posDef_schur)
end SGAParameters
/-! ### 2. Complex Quadratic Forms and Orthogonal Eigenbasis Schur Balance for `M_s` -/
section ComplexHelpersSGA
private lemma map_algebraMap_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map (algebraMap ℝ ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
private lemma map_algebraMap_mul {l m n : Type*} [Fintype m] (M : Matrix l m ℝ) (N : Matrix m n ℝ) :
    (M * N).map (algebraMap ℝ ℂ) = M.map (algebraMap ℝ ℂ) * N.map (algebraMap ℝ ℂ) := by
  ext i j; simp [Matrix.mul_apply]
private lemma map_algebraMap_transpose {m n : Type*} (M : Matrix m n ℝ) :
    (Mᵀ).map (algebraMap ℝ ℂ) = (M.map (algebraMap ℝ ℂ))ᵀ := rfl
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
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [conj_mul', normSq_eq_norm_sq]; norm_cast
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
    add_neg_eq_zero]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show M j i = M i j by simpa only [star_trivial] using hM.apply i j]; ring
end
private lemma re_star_dotProduct_map_mulVec {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    (u : m → ℂ) (v : n → ℂ) : (star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)).re =
      (fun i ↦ (u i).re) ⬝ᵥ (M *ᵥ fun j ↦ (v j).re) +
      (fun i ↦ (u i).im) ⬝ᵥ (M *ᵥ fun j ↦ (v j).im) := by
  simp only [dotProduct, mulVec, re_sum, Finset.mul_sum, map_apply, Pi.star_apply,
    Complex.star_def, coe_algebraMap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_re]
private lemma sum_mulVec_sq_le_opNorm_sq {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
    (N : Matrix κ ν ℝ) {R : ℝ} (hN : ‖N‖ ≤ R) (v : ν → ℝ) :
    ∑ i, ((N *ᵥ v) i) ^ 2 ≤ R ^ 2 * ∑ j, (v j) ^ 2 := by
  let ev : EuclideanSpace ℝ ν := WithLp.toLp 2 v
  have hev : ‖ev‖ ^ 2 = ∑ j, (v j) ^ 2 := by simp [ev, EuclideanSpace.norm_sq_eq]
  have h1 : ∑ i, ((N *ᵥ ev.ofLp) i) ^ 2 ≤ (‖N‖ * ‖ev‖) ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq] using
      pow_le_pow_left₀ (norm_nonneg _) (N.l2_opNorm_mulVec ev) 2
  have h2 : (‖N‖ * ‖ev‖) ^ 2 ≤ R ^ 2 * ‖ev‖ ^ 2 := (mul_pow ‖N‖ ‖ev‖ 2).trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hN 2) (sq_nonneg _))
  exact h1.trans (h2.trans_eq (by rw [hev]))
private lemma sum_normSq_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : n → ℂ) :
    ∑ i, normSq ((M.map (algebraMap ℝ ℂ) *ᵥ v) i) ≤ ‖M‖ ^ 2 * ∑ j, normSq (v j) := by
  simp_rw [show ∀ i : m, normSq ((M.map (algebraMap ℝ ℂ) *ᵥ v) i) =
      ((M *ᵥ fun j ↦ (v j).re) i) ^ 2 + ((M *ᵥ fun j ↦ (v j).im) i) ^ 2 from fun _ ↦ by
    simp [normSq_apply, mulVec, dotProduct, re_sum, im_sum, ← sq], Finset.sum_add_distrib,
    show ∀ j : n, normSq (v j) = (v j).re ^ 2 + (v j).im ^ 2 from fun _ ↦ by
      simp [normSq_apply, ← sq], Finset.sum_add_distrib, mul_add]
  exact add_le_add (sum_mulVec_sq_le_opNorm_sq M le_rfl _) (sum_mulVec_sq_le_opNorm_sq M le_rfl _)
private lemma abs_re_star_dotProduct_map_mulVec_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u : ι → ℂ) :
    |(star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ u)).re| ≤ ‖M‖ * ∑ i, normSq (u i) := by
  set eu := WithLp.toLp 2 u; set ew := WithLp.toLp 2 (M.map (algebraMap ℝ ℂ) *ᵥ u)
  have heu : ‖eu‖ ^ 2 = ∑ i, normSq (u i) := by
    simp [eu, EuclideanSpace.norm_sq_eq, Complex.sq_norm]
  have hew : ‖ew‖ ≤ ‖M‖ * ‖eu‖ := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
    simpa [ew, heu, mul_pow, EuclideanSpace.norm_sq_eq, Complex.sq_norm] using
      sum_normSq_mulVec_le M u
  have hin : ‖star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ u)‖ ≤ ‖eu‖ * ‖ew‖ := by
    simpa [eu, ew, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
      @norm_inner_le_norm ℂ _ _ _ _ eu ew
  rw [← heu, sq]; nlinarith [abs_re_le_norm (star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ u)), hin,
    mul_le_mul_of_nonneg_left hew (norm_nonneg eu)]
private lemma eigenvalues₀_last_mul_le_re_star_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u : ι → ℂ) :
    hM.eigenvalues₀ (minIdx ι) * ∑ i, normSq (u i) ≤
      (star u ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ u)).re := by
  have hdot (x : ι → ℝ) : x ⬝ᵥ M *ᵥ x = ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ :=
    by simp only [← toEuclideanCLM_apply, inner_toEuclideanCLM]
  rw [re_star_dotProduct_map_mulVec, hdot, hdot, ← euclideanSpace_norm_sq_re_add_im u, mul_add]
  exact add_le_add (hM.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin _)
    (hM.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin _)
private lemma l2_opNorm_transpose_real {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (B : Matrix m n ℝ) : ‖Bᵀ‖ = ‖B‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose B
private lemma posDef_eigenvectorUnitary_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    let hAh := hA.isHermitian; let U := (hAh.eigenvectorUnitary : Matrix ι ι ℝ)
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ Uᵀ * A * U = diagonal hAh.eigenvalues := by
  dsimp only; set hAh := hA.isHermitian; set U := (hAh.eigenvectorUnitary : Matrix ι ι ℝ)
  exact ⟨by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hAh.eigenvectorUnitary,
    by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hAh.eigenvectorUnitary,
    by simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hAh.conjStarAlgAut_star_eigenvectorUnitary⟩
private lemma star_vecMul_map_ofReal {m n : Type*} [Fintype m] (M : Matrix m n ℝ) (u : m → ℂ) :
    star u ᵥ* M.map (algebraMap ℝ ℂ) = star ((M.map (algebraMap ℝ ℂ))ᵀ *ᵥ u) := by
  ext j; simp [vecMul, mulVec, dotProduct, mul_comm]
private lemma diagonal_map_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (x : ι → ℂ) :
    (diagonal d).map (algebraMap ℝ ℂ) *ᵥ x = fun k ↦ (d k : ℂ) * x k := by
  ext k; simp [mulVec, dotProduct, diagonal_apply, apply_ite]
private lemma sgaAsympMatrix_eq_fromBlocks {ι₁ ι₂ : Type*} [Fintype ι₂] (τ θ : ℝ)
    (A : Matrix ι₂ ι₂ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) : sgaAsympMatrix τ θ A B C =
      Matrix.fromBlocks (-(C + θ • (B * Bᵀ))) (-(B - θ • (B * Aᵀ))) (τ • Bᵀ) (-τ • A) := by
  ext (i | i) (j | j) <;> simp <;> ring
private lemma sgaAsympMatrix_eigen_rows {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {τ θ : ℝ}
    {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ} {μ : ℂ} {z : ι₁ ⊕ ι₂ → ℂ}
    (hz : (sgaAsympMatrix τ θ A B C).map (algebraMap ℝ ℂ) *ᵥ z = μ • z) :
    ((C + θ • (B * Bᵀ)).map (algebraMap ℝ ℂ) *ᵥ (z ∘ Sum.inl) +
      (B - θ • (B * Aᵀ)).map (algebraMap ℝ ℂ) *ᵥ (z ∘ Sum.inr) = -(μ • (z ∘ Sum.inl))) ∧
    (((τ : ℂ) • (B.map (algebraMap ℝ ℂ))ᵀ) *ᵥ (z ∘ Sum.inl) +
      (-((τ : ℂ) • A.map (algebraMap ℝ ℂ))) *ᵥ (z ∘ Sum.inr) = μ • (z ∘ Sum.inr)) := by
  rw [show (sgaAsympMatrix τ θ A B C).map (algebraMap ℝ ℂ) =
      fromBlocks (-((C + θ • (B * Bᵀ)).map (algebraMap ℝ ℂ)))
        (-((B - θ • (B * Aᵀ)).map (algebraMap ℝ ℂ))) ((τ : ℂ) • (B.map (algebraMap ℝ ℂ))ᵀ)
        (-((τ : ℂ) • A.map (algebraMap ℝ ℂ))) by
    rw [sgaAsympMatrix_eq_fromBlocks]; ext (i | i) (j | j) <;> simp [neg_smul], fromBlocks_mulVec]
    at hz
  have h1 := congrArg (· ∘ Sum.inl) hz; rw [neg_mulVec, neg_mulVec, ← neg_add] at h1
  exact ⟨neg_eq_iff_eq_neg.mp h1, congrArg (· ∘ Sum.inr) hz⟩
private def sgaDenom {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] (τ : ℝ) (A : Matrix ι₂ ι₂ ℝ)
    (hA : A.PosDef) (μ : ℂ) (k : ι₂) : ℝ :=
  (μ.re / τ + hA.isHermitian.eigenvalues k) ^ 2 + (μ.im / τ) ^ 2
private lemma neg_min_norm_mul_le_re_C_theta {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] {θ : ℝ} (hθ0 : 0 ≤ θ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) (u : ι₁ → ℂ) :
    -(min ‖C‖ ‖C + θ • (B * Bᵀ)‖) * ∑ i, normSq (u i) ≤
      (star u ⬝ᵥ ((C + θ • (B * Bᵀ)).map (algebraMap ℝ ℂ) *ᵥ u)).re := by
  rcases le_total ‖C‖ ‖C + θ • (B * Bᵀ)‖ with hle | hle
  · have hBB : 0 ≤ (star u ⬝ᵥ ((B * Bᵀ).map (algebraMap ℝ ℂ) *ᵥ u)).re := by
      rw [map_algebraMap_mul, map_algebraMap_transpose, ← mulVec_mulVec, dotProduct_mulVec,
        star_vecMul_map_ofReal, star_dotProduct_self_eq_sum_normSq, ofReal_re]
      exact sum_normSq_nonneg _
    rw [min_eq_left hle, neg_mul, show (C + θ • (B * Bᵀ)).map (algebraMap ℝ ℂ) =
      C.map (algebraMap ℝ ℂ) + (θ : ℂ) • (B * Bᵀ).map (algebraMap ℝ ℂ) by ext; simp,
      add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    linarith [(abs_le.mp (abs_re_star_dotProduct_map_mulVec_le_norm C u)).1, mul_nonneg hθ0 hBB]
  · rw [min_eq_right hle, neg_mul]
    exact (abs_le.mp (abs_re_star_dotProduct_map_mulVec_le_norm (C + θ • (B * Bᵀ)) u)).1
section
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
private def sgaW (A : Matrix ι₂ ι₂ ℝ) (hA : A.PosDef) (B : Matrix ι₁ ι₂ ℝ) (u : ι₁ → ℂ) : ι₂ → ℂ :=
  ((hA.isHermitian.eigenvectorUnitary : Matrix ι₂ ι₂ ℝ).map (algebraMap ℝ ℂ))ᵀ *ᵥ
    ((B.map (algebraMap ℝ ℂ))ᵀ *ᵥ u)
private lemma sga_wtilde_props {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (B : Matrix ι₁ ι₂ ℝ)
    (u : ι₁ → ℂ) : (∑ k, normSq (sgaW A hA B u k) ≤ ‖B‖ ^ 2 * ∑ i, normSq (u i)) ∧
    (star u ⬝ᵥ ((B * Bᵀ).map (algebraMap ℝ ℂ) *ᵥ u) = ((∑ k, normSq (sgaW A hA B u k) : ℝ) : ℂ)) ∧
    (star u ⬝ᵥ ((B * A⁻¹ * Bᵀ).map (algebraMap ℝ ℂ) *ᵥ u) =
      ((∑ k, (hA.isHermitian.eigenvalues k)⁻¹ * normSq (sgaW A hA B u k) : ℝ) : ℂ)) := by
  classical
  set hAh := hA.isHermitian; set d := hAh.eigenvalues
  set U := (hAh.eigenvectorUnitary : Matrix ι₂ ι₂ ℝ); set x := (B.map (algebraMap ℝ ℂ))ᵀ *ᵥ u
  obtain ⟨hUUt, hUtU, hUtAU⟩ := posDef_eigenvectorUnitary_props hA
  have hnorm_eq : ∑ k, normSq (sgaW A hA B u k) = ∑ k, normSq (x k) := ofReal_injective <| by
    rw [← star_dotProduct_self_eq_sum_normSq, ← star_dotProduct_self_eq_sum_normSq, sgaW,
      ← star_vecMul_map_ofReal U x, ← dotProduct_mulVec, mulVec_mulVec,
      ← map_algebraMap_transpose, ← map_algebraMap_mul, hUUt, map_algebraMap_one, one_mulVec]
  have hdiag : diagonal d * diagonal (fun k ↦ (d k)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; rw [diagonal_apply_eq, one_apply_eq, mul_inv_cancel₀ (hA.eigenvalues_pos i).ne']
    · simp [hij]
  have hinv : A⁻¹ = U * diagonal (fun k ↦ (d k)⁻¹) * Uᵀ := inv_eq_right_inv <| by
    rw [show A = U * diagonal d * Uᵀ by rw [← hUtAU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUUt,
      one_mul, Matrix.mul_assoc, hUUt, mul_one]]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ, hUtU, one_mul, ← Matrix.mul_assoc (diagonal d), hdiag, one_mul, hUUt]
  refine ⟨by rw [hnorm_eq]; dsimp only [x]; rw [← map_algebraMap_transpose B,
    ← l2_opNorm_transpose_real B]; exact sum_normSq_mulVec_le Bᵀ u,
    by rw [map_algebraMap_mul, map_algebraMap_transpose, ← mulVec_mulVec, dotProduct_mulVec,
      star_vecMul_map_ofReal, star_dotProduct_self_eq_sum_normSq, ← hnorm_eq], ?_⟩
  rw [show B * A⁻¹ * Bᵀ = (Uᵀ * Bᵀ)ᵀ * diagonal (fun k ↦ (d k)⁻¹) * (Uᵀ * Bᵀ) by
        rw [hinv]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc],
      map_algebraMap_mul, map_algebraMap_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      star_vecMul_map_ofReal, map_algebraMap_transpose, transpose_transpose]
  simp_rw [map_algebraMap_mul, map_algebraMap_transpose, ← mulVec_mulVec]; rw [diagonal_map_mulVec]
  simp only [sgaW, U, dotProduct, Pi.star_apply, Complex.star_def, ofReal_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [mul_left_comm, conj_mul', normSq_eq_norm_sq]; push_cast; ring
private lemma re_star_dotProduct_C_theta {θ : ℝ} {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef)
    (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) (u : ι₁ → ℂ) :
    (star u ⬝ᵥ ((C + θ • (B * Bᵀ)).map (algebraMap ℝ ℂ) *ᵥ u)).re =
      (star u ⬝ᵥ (C.map (algebraMap ℝ ℂ) *ᵥ u)).re + θ * ∑ k, normSq (sgaW A hA B u k) := by
  rw [show (C + θ • (B * Bᵀ)).map (algebraMap ℝ ℂ) = C.map (algebraMap ℝ ℂ) +
    (θ : ℂ) • (B * Bᵀ).map (algebraMap ℝ ℂ) by ext; simp, add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, (sga_wtilde_props hA B u).2.1]; simp
private lemma schur_quadratic_lb_sga [DecidableEq ι₁] [Nonempty ι₁] {A : Matrix ι₂ ι₂ ℝ}
    (hA : A.PosDef) (B : Matrix ι₁ ι₂ ℝ) {C : Matrix ι₁ ι₁ ℝ} (hS : (C + B * A⁻¹ * Bᵀ).IsHermitian)
    (u : ι₁ → ℂ) : hS.eigenvalues₀ (minIdx ι₁) * ∑ i, normSq (u i) ≤
      (star u ⬝ᵥ (C.map (algebraMap ℝ ℂ) *ᵥ u)).re +
      ∑ k, (hA.isHermitian.eigenvalues k)⁻¹ * normSq (sgaW A hA B u k) := by
  simpa only [show (C + B * A⁻¹ * Bᵀ).map (algebraMap ℝ ℂ) = C.map (algebraMap ℝ ℂ) +
    (B * A⁻¹ * Bᵀ).map (algebraMap ℝ ℂ) by ext; simp, add_mulVec, dotProduct_add, add_re,
    (sga_wtilde_props hA B u).2.2, ofReal_re] using eigenvalues₀_last_mul_le_re_star_dotProduct hS u
private lemma one_sub_theta_eigenvalues_bounds [Nonempty ι₂] {θ : ℝ} {A : Matrix ι₂ ι₂ ℝ}
    (hA : A.PosDef) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / (hA.isHermitian.eigenvalues₀ (maxIdx ι₂)))
    (k : ι₂) : 0 ≤ 1 - θ * hA.isHermitian.eigenvalues k ∧
      1 - θ * hA.isHermitian.eigenvalues k ≤ 1 - θ * hA.isHermitian.eigenvalues₀ (minIdx ι₂) ∧
      1 - θ * hA.isHermitian.eigenvalues₀ (minIdx ι₂) ≤ 1 := by
  set hAh := hA.isHermitian; have hle_max := eigenvalues_le_eigenvalues₀_zero hAh k
  have hθ_max := (le_div_iff₀ ((hA.eigenvalues_pos k).trans_le hle_max)).mp hθ1
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hle_max hθ0],
    by linarith [mul_le_mul_of_nonneg_left (eigenvalues₀_last_le_eigenvalues hAh k) hθ0],
    by linarith [mul_nonneg hθ0 (eigenvalues₀_last_pos_of_posDef hA).le]⟩
private lemma sga_eigen_complex_balance {τ θ : ℝ} (hτ : 0 < τ) {A : Matrix ι₂ ι₂ ℝ}
    (hA : A.PosDef) (B : Matrix ι₁ ι₂ ℝ) {C : Matrix ι₁ ι₁ ℝ} (hC : C.IsHermitian)
    {μ : ℂ} {z : ι₁ ⊕ ι₂ → ℂ} (hz : (sgaAsympMatrix τ θ A B C).map (algebraMap ℝ ℂ) *ᵥ z = μ • z)
    (htau_ne : ∀ k : ι₂, (τ * hA.isHermitian.eigenvalues k : ℝ) + μ ≠ 0) :
    (∀ k, 0 < sgaDenom τ A hA μ k) ∧
    ((0 : ℝ) = μ.re * ∑ i, normSq ((z ∘ Sum.inl) i) +
      (star (z ∘ Sum.inl) ⬝ᵥ ((C + θ • (B * Bᵀ)).map (algebraMap ℝ ℂ) *ᵥ (z ∘ Sum.inl))).re +
      ∑ k, (1 - θ * hA.isHermitian.eigenvalues k) *
        ((μ.re / τ + hA.isHermitian.eigenvalues k) / sgaDenom τ A hA μ k) *
        normSq (sgaW A hA B (z ∘ Sum.inl) k)) ∧
    (μ.im ≠ 0 → ∑ k, ((1 - θ * hA.isHermitian.eigenvalues k) / sgaDenom τ A hA μ k) *
      normSq (sgaW A hA B (z ∘ Sum.inl) k) = τ * ∑ i, normSq ((z ∘ Sum.inl) i)) := by
  set hAh := hA.isHermitian; set U := (hAh.eigenvectorUnitary : Matrix ι₂ ι₂ ℝ)
  set d := hAh.eigenvalues; set u := z ∘ Sum.inl; set v := z ∘ Sum.inr
  set Uℂ := U.map (algebraMap ℝ ℂ); set Bℂ := B.map (algebraMap ℝ ℂ); set vtilde := Uℂᵀ *ᵥ v
  set wtilde := sgaW A hA B u; set α : ι₂ → ℝ := fun k ↦ μ.re / τ + d k; set β := μ.im / τ
  set D := sgaDenom τ A hA μ; obtain ⟨hUUt, _, hUtAU⟩ := posDef_eigenvectorUnitary_props hA
  obtain ⟨heq1, h2⟩ := sgaAsympMatrix_eigen_rows hz
  have hAt : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hAh.eq
  have hBU_theta : (B - θ • (B * Aᵀ)) * U = B * U * diagonal (fun k ↦ 1 - θ * d k) := by
    rw [hAt, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc B A U, show A * U = U * diagonal d by
      rw [← hUtAU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUUt, one_mul],
      ← Matrix.mul_assoc B U (diagonal d)]
    ext i k; simp only [Matrix.sub_apply, Matrix.smul_apply, mul_diagonal, smul_eq_mul]; ring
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
  have hBuv : star u ⬝ᵥ ((B - θ • (B * Aᵀ)).map (algebraMap ℝ ℂ) *ᵥ v) =
      ∑ k, ((1 - θ * d k : ℝ) : ℂ) * (star (wtilde k) * vtilde k) := by
    rw [show B - θ • (B * Aᵀ) = B * U * diagonal (fun k ↦ 1 - θ * d k) * Uᵀ by
      rw [← Matrix.mul_one (B - θ • (B * Aᵀ)), ← hUUt, ← Matrix.mul_assoc, hBU_theta],
      map_algebraMap_mul, map_algebraMap_mul, map_algebraMap_mul, map_algebraMap_transpose,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, diagonal_map_mulVec, dotProduct_mulVec,
      star_vecMul_map_ofReal B u, dotProduct_mulVec, star_vecMul_map_ofReal U (Bℂᵀ *ᵥ u)]
    simp only [dotProduct, Pi.star_apply, wtilde, sgaW, vtilde, Uℂ, U, Bℂ]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdenom_pos (k : ι₂) : 0 < D k := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _))
    fun h0 ↦ htau_ne k (by
      have hsq := (add_eq_zero_iff_of_nonneg (sq_nonneg (α k)) (sq_nonneg β)).mp h0.symm
      refine Complex.ext ?_ (by simp only [add_im, ofReal_im, zero_add, zero_im]; exact
        (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq.2)).resolve_right hτ.ne')
      have hα := sq_eq_zero_iff.mp hsq.1; dsimp [α] at hα
      simp only [add_re, ofReal_re, zero_re]; field_simp [hτ.ne'] at hα; linarith)
  set q : ι₂ → ℂ := fun k ↦ (((α k / D k : ℝ) : ℂ) - ((β / D k : ℝ) : ℂ) * I)
  have hquot (k : ι₂) : (τ : ℂ) / ((τ * d k : ℝ) + μ) = q k := by
    rw [div_eq_iff (htau_ne k)]; apply Complex.ext <;>
    · simp [q]; field_simp [(hdenom_pos k).ne']; dsimp [D, sgaDenom, α, β, d]
      field_simp [hτ.ne']; ring
  set Cθ := (C + θ • (B * Bᵀ)).map (algebraMap ℝ ℂ)
  have hdot1 : star u ⬝ᵥ (Cθ *ᵥ u) +
      ∑ k, ((1 - θ * d k : ℝ) : ℂ) * q k * ((normSq (wtilde k) : ℝ) : ℂ) =
      -(μ * ((∑ i, normSq (u i) : ℝ) : ℂ)) := by
    rw [← star_dotProduct_self_eq_sum_normSq, ← show star u ⬝ᵥ (Cθ *ᵥ u) +
      ∑ k, ((1 - θ * d k : ℝ) : ℂ) * (star (wtilde k) * vtilde k) = -(μ * (star u ⬝ᵥ u)) by
        rw [← hBuv, ← dotProduct_add, heq1, dotProduct_neg, dotProduct_smul, smul_eq_mul]]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [show vtilde k = ((τ : ℂ) / ((τ * d k : ℝ) + μ)) * wtilde k by
          rw [div_mul_eq_mul_div, heq2 k, mul_div_cancel_left₀ _ (htau_ne k)],
      hquot k, mul_left_comm (star (wtilde k)) (q k) (wtilde k), ← mul_assoc,
      show star (wtilde k) * wtilde k = ((normSq (wtilde k) : ℝ) : ℂ) by
        rw [Complex.star_def, conj_mul', normSq_eq_norm_sq]; push_cast; rfl]
  refine ⟨hdenom_pos, ?_, fun hμ1 ↦ ?_⟩
  · have h := congrArg re hdot1
    simp only [add_re, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_mul,
      re_sum, q, sub_re, sub_im, I_re, I_im, mul_one] at h; linarith
  · have him := congrArg im hdot1
    have hCθh : (C + θ • (B * Bᵀ)).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul, star_trivial, hC.eq]; simp
    simp only [Cθ, add_im, neg_im, mul_im, ofReal_re, ofReal_im, mul_zero, add_zero, zero_mul,
      im_star_dotProduct_map_mulVec_self hCθh u, im_sum, q, sub_im, sub_re, I_re, I_im, mul_one,
      zero_sub, zero_add] at him
    simp_rw [mul_neg, neg_mul, Finset.sum_neg_distrib] at him
    refine (inv_mul_eq_iff_eq_mul₀ hτ.ne').mp (mul_left_cancel₀ hμ1 ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    simpa only [show ∀ k, μ.im * (τ⁻¹ * (((1 - θ * d k) / D k) * normSq (wtilde k))) =
      (1 - θ * d k) * (β / D k) * normSq (wtilde k) from fun _ ↦ by dsimp [β]; ring]
      using neg_inj.mp him
private lemma sga_eigenvector_u_zero_re_im [Nonempty ι₂] {τ θ : ℝ} (hτ : 0 < τ)
    {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₁ ι₁ ℝ) {μ : ℂ}
    {z : ι₁ ⊕ ι₂ → ℂ} (hz0 : z ≠ 0)
    (hz : (sgaAsympMatrix τ θ A B C).map (algebraMap ℝ ℂ) *ᵥ z = μ • z) (hu0 : z ∘ Sum.inl = 0) :
    μ.im = 0 ∧ μ.re ≤ -(τ * hA.isHermitian.eigenvalues₀ (minIdx ι₂)) := by
  set v := z ∘ Sum.inr; set Sv := ∑ j, normSq (v j); have hSv : 0 < Sv := (sum_normSq_pos_iff v).mpr
    fun hv ↦ hz0 (by ext (i | j); exacts [congrFun hu0 i, congrFun hv j])
  have hdot : star v ⬝ᵥ ((-((τ : ℂ) • A.map (algebraMap ℝ ℂ))) *ᵥ v) = star v ⬝ᵥ (μ • v) :=
    congrArg (star v ⬝ᵥ ·) (by simpa [hu0] using (sgaAsympMatrix_eigen_rows hz).2)
  rw [neg_mulVec, smul_mulVec, dotProduct_neg, dotProduct_smul, dotProduct_smul,
    star_dotProduct_self_eq_sum_normSq, smul_eq_mul, smul_eq_mul] at hdot
  have him := congrArg im hdot; have hre := congrArg re hdot
  simp only [neg_im, mul_im, ofReal_re, ofReal_im, im_star_dotProduct_map_mulVec_self
    hA.isHermitian v, mul_zero, zero_mul, add_zero, zero_add, neg_zero] at him
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, zero_mul, sub_zero] at hre
  exact ⟨(mul_eq_zero.mp him.symm).resolve_right hSv.ne', le_of_mul_le_mul_right (by
    linarith [mul_le_mul_of_nonneg_left
      (eigenvalues₀_last_mul_le_re_star_dotProduct hA.isHermitian v) hτ.le]) hSv⟩
private lemma sga_real_eigen_balance [Nonempty ι₂] {τ θ : ℝ} (hτ : 0 < τ) {A : Matrix ι₂ ι₂ ℝ}
    (hA : A.PosDef) (B : Matrix ι₁ ι₂ ℝ) {C : Matrix ι₁ ι₁ ℝ} (hC : C.IsHermitian) {μ : ℂ}
    {z : ι₁ ⊕ ι₂ → ℂ} (hz : (sgaAsympMatrix τ θ A B C).map (algebraMap ℝ ℂ) *ᵥ z = μ • z)
    (hμ1 : μ.im = 0) (hμ_small : -(τ * hA.isHermitian.eigenvalues₀ (minIdx ι₂)) < μ.re) :
    (∀ k : ι₂, 0 < μ.re / τ + hA.isHermitian.eigenvalues k) ∧
    ((0 : ℝ) = μ.re * ∑ i, normSq ((z ∘ Sum.inl) i) +
      (star (z ∘ Sum.inl) ⬝ᵥ ((C + θ • (B * Bᵀ)).map (algebraMap ℝ ℂ) *ᵥ (z ∘ Sum.inl))).re +
      ∑ k, (1 - θ * hA.isHermitian.eigenvalues k) * (μ.re / τ + hA.isHermitian.eigenvalues k)⁻¹ *
        normSq (sgaW A hA B (z ∘ Sum.inl) k)) := by
  set hAh := hA.isHermitian; have hα_pos (k : ι₂) : 0 < μ.re / τ + hAh.eigenvalues k := by
    rw [show μ.re / τ + hAh.eigenvalues k = (μ.re + τ * hAh.eigenvalues k) / τ by
      field_simp [hτ.ne']]; exact div_pos (by nlinarith [eigenvalues₀_last_le_eigenvalues hAh k]) hτ
  have htau_ne (k : ι₂) : (τ * hAh.eigenvalues k : ℝ) + μ ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0; simp only [add_re, ofReal_re, zero_re] at hre
    have := mul_pos hτ (hα_pos k); rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at this; linarith
  obtain ⟨_, hre_eq, _⟩ := sga_eigen_complex_balance hτ hA B hC hz htau_ne
  simp_rw [show ∀ k : ι₂, (μ.re / τ + hAh.eigenvalues k) / sgaDenom τ A hA μ k =
    (μ.re / τ + hAh.eigenvalues k)⁻¹ from fun k ↦ by rw [sgaDenom, hμ1, zero_div,
      zero_pow two_ne_zero, add_zero, sq, div_mul_cancel_left₀ (hα_pos k).ne']] at hre_eq
  exact ⟨hα_pos, hre_eq⟩
private lemma sga_im_ne_zero_bounds [DecidableEq ι₁] [Nonempty ι₂] {τ θ : ℝ} (hτ : 0 < τ)
    {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) (B : Matrix ι₁ ι₂ ℝ) {C : Matrix ι₁ ι₁ ℝ}
    (hC : C.IsHermitian) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / (hA.isHermitian.eigenvalues₀ (maxIdx ι₂)))
    {μ : ℂ} {z : ι₁ ⊕ ι₂ → ℂ} (hz : (sgaAsympMatrix τ θ A B C).map (algebraMap ℝ ℂ) *ᵥ z = μ • z)
    (hu0 : z ∘ Sum.inl ≠ 0) (hμ1 : μ.im ≠ 0) :
    μ.im ^ 2 ≤ τ * (1 - θ * hA.isHermitian.eigenvalues₀ (minIdx ι₂)) * ‖B‖ ^ 2 ∧
      2 * μ.re + τ * hA.isHermitian.eigenvalues₀ (minIdx ι₂) - min ‖C‖ ‖C + θ • (B * Bᵀ)‖ ≤ 0 := by
  set hAh := hA.isHermitian; set u := z ∘ Sum.inl; set Su := ∑ i, normSq (u i)
  set lamMinA := hAh.eigenvalues₀ (minIdx ι₂)
  obtain ⟨k₀⟩ := ‹Nonempty ι₂›; have hu_pos : 0 < Su := (sum_normSq_pos_iff u).mpr hu0
  obtain ⟨hdenom_pos, hre_eq, him_sum⟩ := sga_eigen_complex_balance hτ hA B hC hz
    fun k h0 ↦ hμ1 (by simpa using congrArg im h0); have him_eq := him_sum hμ1
  have h1_min_nn : 0 ≤ 1 - θ * lamMinA := (one_sub_theta_eigenvalues_bounds hA hθ0 hθ1 k₀).1.trans
    (one_sub_theta_eigenvalues_bounds hA hθ0 hθ1 k₀).2.1
  have hle_im : (μ.im ^ 2 / τ) * Su ≤ (1 - θ * lamMinA) * (‖B‖ ^ 2 * Su) := by
    rw [show μ.im ^ 2 / τ * Su = (μ.im / τ) ^ 2 * (τ * Su) by field_simp [hτ.ne'], ← him_eq,
      Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sga_wtilde_props hA B u).1 h1_min_nn)
    obtain ⟨h1_nn, h1_le, _⟩ := one_sub_theta_eigenvalues_bounds hA hθ0 hθ1 k
    have hdiv_le : (μ.im / τ) ^ 2 / sgaDenom τ A hA μ k ≤ 1 := div_le_one_of_le₀
      (by rw [sgaDenom]; linarith [sq_nonneg (μ.re / τ + hAh.eigenvalues k)]) (hdenom_pos k).le
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (normSq_nonneg _)
    rw [show (μ.im / τ) ^ 2 * ((1 - θ * hAh.eigenvalues k) / sgaDenom τ A hA μ k) =
      (1 - θ * hAh.eigenvalues k) * ((μ.im / τ) ^ 2 / sgaDenom τ A hA μ k) by ring]
    exact (mul_le_of_le_one_right h1_nn hdiv_le).trans h1_le
  have hα_sum_ge : (μ.re + τ * lamMinA) * Su ≤ ∑ k, (1 - θ * hAh.eigenvalues k) *
      ((μ.re / τ + hAh.eigenvalues k) / sgaDenom τ A hA μ k) * normSq (sgaW A hA B u k) := by
    rw [show (μ.re + τ * lamMinA) * Su = (μ.re / τ + lamMinA) * (τ * Su) by field_simp [hτ.ne'],
      ← him_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (normSq_nonneg _)
    rw [show (μ.re / τ + lamMinA) * ((1 - θ * hAh.eigenvalues k) / sgaDenom τ A hA μ k) =
      (1 - θ * hAh.eigenvalues k) * ((μ.re / τ + lamMinA) / sgaDenom τ A hA μ k) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by linarith [eigenvalues₀_last_le_eigenvalues hAh k]) (hdenom_pos k).le)
      (one_sub_theta_eigenvalues_bounds hA hθ0 hθ1 k).1
  rw [← mul_assoc] at hle_im
  exact ⟨((div_le_iff₀ hτ).mp (le_of_mul_le_mul_right hle_im hu_pos)).trans_eq (by ring),
    nonpos_of_mul_nonpos_left (by linarith [neg_min_norm_mul_le_re_C_theta hθ0 B C u]) hu_pos⟩
end
end ComplexHelpersSGA
/-! ### 3. Hurwitz Stability of `M_s` (`prop:spectralradiusLisga`, Appendix K.2) -/
section SGADSEStability
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
/-- **Proposition `prop:spectralradiusLisga` (Appendix K.2, lines 2548–2644)**. -/
theorem re_lt_zero_sga_of_assumptionWorking {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ}
    {C : Matrix ι₁ ι₁ ℝ} {τ θ : ℝ} (hW : AssumptionWorking A B C)
    (hτ : min ‖C‖ ‖C + θ • (B * Bᵀ)‖ / (hW.posDef_A.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) < τ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / (hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) :
    IsHurwitzStable (sgaAsympMatrix τ θ A B C) := by
  rw [isHurwitzStable_iff_forall_eigenvector]; intro μ z hz0 hz
  set hA := hW.posDef_A; set hAh := hA.isHermitian; set hS := hW.posDef_schur
  set lamMinA := hAh.eigenvalues₀ (minIdx ι₂); set minC := min ‖C‖ ‖C + θ • (B * Bᵀ)‖
  have hlamA := eigenvalues₀_last_pos_of_posDef hA; have hminC_nn : 0 ≤ minC := by positivity
  have hτm : minC < τ * lamMinA := (div_lt_iff₀ hlamA).mp hτ; have hτ0 : 0 < τ := by nlinarith
  by_contra! hμ0; by_cases hu0 : z ∘ Sum.inl = 0
  · linarith [(sga_eigenvector_u_zero_re_im hτ0 hA B C hz0 hz hu0).2, mul_pos hτ0 hlamA]
  · by_cases hμ1 : μ.im = 0
    · set u := z ∘ Sum.inl; have hu_pos := (sum_normSq_pos_iff u).mpr hu0
      obtain ⟨hα_pos, hre_eq⟩ := sga_real_eigen_balance hτ0 hA B hW.isHermitian_C hz hμ1
        (by linarith [mul_pos hτ0 hlamA])
      have hCθ_lb := neg_min_norm_mul_le_re_C_theta hθ0 B C u
      by_cases hμC : minC < μ.re
      · have hsum_nn := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ mul_nonneg (mul_nonneg
          (one_sub_theta_eigenvalues_bounds hA hθ0 hθ1 k).1 (inv_nonneg.mpr (hα_pos k).le))
          (normSq_nonneg (sgaW A hA B u k))
        linarith [mul_pos (sub_pos.mpr hμC) hu_pos]
      · push Not at hμC; set r := (μ.re / τ) / lamMinA
        have hr0 : 0 ≤ r := div_nonneg (div_nonneg hμ0 hτ0.le) hlamA.le; have hr1 : r < 1 := by
          rw [div_lt_one hlamA, div_lt_iff₀ hτ0]; linarith
        have hsum_ge : ∑ k, ((1 - r) * (hAh.eigenvalues k)⁻¹ - (1 - r) * θ) *
              normSq (sgaW A hA B u k) ≤
            ∑ k, (1 - θ * hAh.eigenvalues k) * (μ.re / τ + hAh.eigenvalues k)⁻¹ *
              normSq (sgaW A hA B u k) := Finset.sum_le_sum fun k _ ↦ by
          have hk := eigenvalues₀_last_le_eigenvalues hAh k; have hdk_pos := hlamA.trans_le hk
          have hinv_ge : (1 - r) * (hAh.eigenvalues k)⁻¹ ≤ (μ.re / τ + hAh.eigenvalues k)⁻¹ := by
            rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hdk_pos (hα_pos k), one_mul]
            nlinarith [div_mul_cancel₀ (μ.re / τ) hlamA.ne', mul_le_mul_of_nonneg_left hk hr0,
              mul_nonneg hr0 (div_nonneg hμ0 hτ0.le)]
          have hident : (1 - r) * (hAh.eigenvalues k)⁻¹ - (1 - r) * θ =
              (1 - θ * hAh.eigenvalues k) * ((1 - r) * (hAh.eigenvalues k)⁻¹) := by
            field_simp [hdk_pos.ne']
          exact mul_le_mul_of_nonneg_right (hident ▸ mul_le_mul_of_nonneg_left hinv_ge
            (one_sub_theta_eigenvalues_bounds hA hθ0 hθ1 k).1) (normSq_nonneg _)
        have hsplit : (star u ⬝ᵥ ((C + θ • (B * Bᵀ)).map (algebraMap ℝ ℂ) *ᵥ u)).re +
              ∑ k, ((1 - r) * (hAh.eigenvalues k)⁻¹ - (1 - r) * θ) * normSq (sgaW A hA B u k) =
            (1 - r) * ((star u ⬝ᵥ (C.map (algebraMap ℝ ℂ) *ᵥ u)).re +
              ∑ k, (hAh.eigenvalues k)⁻¹ * normSq (sgaW A hA B u k)) +
            r * (star u ⬝ᵥ ((C + θ • (B * Bᵀ)).map (algebraMap ℝ ℂ) *ᵥ u)).re := by
          rw [re_star_dotProduct_C_theta hA B C u]
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; ring
        have hS_pos := (mul_pos (eigenvalues₀_last_pos_of_posDef hS) hu_pos).trans_le
          (schur_quadratic_lb_sga hA B hS.isHermitian u)
        have hmul_C : r * minC ≤ μ.re := by
          dsimp [r]; rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hτ0 hlamA)]
          exact mul_le_mul_of_nonneg_left hτm.le hμ0
        linarith [mul_le_mul_of_nonneg_left hCθ_lb hr0,
          mul_nonneg (sub_nonneg.mpr hmul_C) hu_pos.le, mul_pos (sub_pos.mpr hr1) hS_pos]
    · linarith [(sga_im_ne_zero_bounds hτ0 hA B hW.isHermitian_C hθ0 hθ1 hz hu0 hμ1).2]
/-- Reparameterized `μ = θ * (2 / (τ * (τ + 1)))` form of `prop:spectralradiusLisga`. -/
theorem re_lt_zero_sga_reparam {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ}
    {τ θ μ : ℝ} (hW : AssumptionWorking A B C)
    (hτ : min ‖C‖ ‖C + θ • (B * Bᵀ)‖ / (hW.posDef_A.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) < τ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / (hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩))
    (hμ : μ = θ * (2 / (τ * (τ + 1)))) : IsHurwitzStable (gdaMatrix τ A B C +
      (μ * ((τ + 1) * τ / 2)) • Matrix.fromBlocks (-(B * Bᵀ)) (B * Aᵀ) 0 0) := by
  have hlamA := eigenvalues₀_last_pos_of_posDef hW.posDef_A; have hτ_pos : 0 < τ := by
    nlinarith [(div_lt_iff₀ hlamA).mp hτ, le_min (norm_nonneg C) (norm_nonneg (C + θ • (B * Bᵀ)))]
  exact sgaAsympMatrix_reparam A B C hτ_pos.ne' (by linarith) hμ ▸
    re_lt_zero_sga_of_assumptionWorking hW hτ hθ0 hθ1
/-- Contraction `ρ(I + γ M_s) < 1` for `0 < γ < γ̇(M_s)` (`thm:gdaloccvgSGA`, line 778). -/
theorem sga_stabilizes_of_dse {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ}
    {τ θ γ : ℝ} (hW : AssumptionWorking A B C)
    (hτ : min ‖C‖ ‖C + θ • (B * Bᵀ)‖ / (hW.posDef_A.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) < τ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / (hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩))
    (hγ0 : 0 < γ) (hγ : γ < gammaDot (sgaAsympMatrix τ θ A B C)) :
    matSpectralRadius (1 + γ • sgaAsympMatrix τ θ A B C) < 1 :=
  matSpectralRadius_one_add_smul_lt_one_of_isHurwitzStable
    (re_lt_zero_sga_of_assumptionWorking hW hτ hθ0 hθ1) hγ0 hγ
end SGADSEStability
/-! ### 4. Quantitative Eigenvalue and Norm Bounds (`lemma:spectralradiusLSGA`, Appendix K.3) -/
section SGAEigenvalueBounds
private lemma l2_opNorm_one_sub_smul_le_one {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {A : Matrix ι₂ ι₂ ℝ} (hA : A.PosDef) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / (hA.isHermitian.eigenvalues₀ (maxIdx ι₂))) :
    ‖(1 : Matrix ι₂ ι₂ ℝ) - θ • A‖ ≤ 1 := by
  set hAh := hA.isHermitian; have hT := isSymmetric_toEuclideanLin_iff.mpr hAh
  have hθ_max := (le_div_iff₀ ((eigenvalues₀_last_pos_of_posDef hA).trans_le
    (hAh.eigenvalues₀_antitone (Fin.zero_le _)))).mp hθ1
  set b := hT.eigenvectorBasis finrank_euclideanSpace; rw [← l2_opNorm_toEuclideanCLM]
  refine (toEuclideanCLM (n := ι₂) (𝕜 := ℝ) (1 - θ • A)).opNorm_le_bound zero_le_one fun x ↦ ?_
  have heig (k : Fin (Fintype.card ι₂)) :
      (1 - θ • A).toEuclideanLin (b k) = (1 - θ * hAh.eigenvalues₀ k) • b k := by
    rw [map_sub, map_smul, show (1 : Matrix ι₂ ι₂ ℝ).toEuclideanLin = LinearMap.id by
      ext y i; simp [toEuclideanLin], LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      show A.toEuclideanLin (b k) = hAh.eigenvalues₀ k • b k by
        simpa only [IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
          hT.apply_eigenvectorBasis finrank_euclideanSpace k, smul_smul, sub_smul, one_smul]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [one_mul, toEuclideanCLM_apply, ← show ∑ k : Fin (Fintype.card ι₂), ‖b.repr x k‖ ^ 2 = ‖x‖ ^ 2
    by simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right x,
    show ‖(1 - θ • A).toEuclideanLin x‖ ^ 2 = ∑ k : Fin (Fintype.card ι₂),
      (1 - θ * hAh.eigenvalues₀ k) ^ 2 * ‖b.repr x k‖ ^ 2 by simpa only [Real.norm_eq_abs,
        sq_abs] using LinearMap.sq_norm_apply_eq_sum_of_eigenbasis _ b heig x]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsq1 : (1 - θ * hAh.eigenvalues₀ k) ^ 2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (hAh.eigenvalues₀_antitone (Fin.zero_le k)) hθ0,
      mul_nonneg hθ0 (hA.posSemidef.eigenvalues₀_nonneg k)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
private lemma matrix_l2_opNorm_le_of_mulVec_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ z : ι → ℝ, ∑ i, ((M *ᵥ z) i) ^ 2 ≤ K ^ 2 * ∑ i, (z i) ^ 2) : ‖M‖ ≤ K := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine (toEuclideanCLM (n := ι) (𝕜 := ℝ) M).opNorm_le_bound hK fun z ↦ ?_
  have hw : (toEuclideanCLM (n := ι) (𝕜 := ℝ) M z).ofLp = M *ᵥ z.ofLp := ofLp_toEuclideanCLM M z
  generalize toEuclideanCLM (n := ι) (𝕜 := ℝ) M z = w at hw ⊢
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hK (norm_nonneg z)) ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs, show ∀ i, w i = w.ofLp i from fun _ ↦ rfl, hw,
    show ∀ i, z i = z.ofLp i from fun _ ↦ rfl] using h z.ofLp
private lemma row_mulVec_sq_le {κ ι₁ ι₂ : Type*} [Fintype κ] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (N₁ : Matrix κ ι₁ ℝ) (N₂ : Matrix κ ι₂ ℝ) {R : ℝ}
    (h₁ : ‖N₁‖ ≤ R) (h₂ : ‖N₂‖ ≤ R) (z : ι₁ ⊕ ι₂ → ℝ) :
    ∑ i, ((N₁ *ᵥ (z ∘ Sum.inl) + N₂ *ᵥ (z ∘ Sum.inr)) i) ^ 2 ≤
      2 * R ^ 2 * (∑ i, (z (Sum.inl i)) ^ 2 + ∑ j, (z (Sum.inr j)) ^ 2) := by
  have h1 : ∑ i, ((N₁ *ᵥ (z ∘ Sum.inl) + N₂ *ᵥ (z ∘ Sum.inr)) i) ^ 2 ≤
      2 * (∑ i, ((N₁ *ᵥ (z ∘ Sum.inl)) i) ^ 2 + ∑ i, ((N₂ *ᵥ (z ∘ Sum.inr)) i) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      dsimp; linarith [sq_nonneg ((N₁ *ᵥ (z ∘ Sum.inl)) i - (N₂ *ᵥ (z ∘ Sum.inr)) i)]
  have h2 := add_le_add (sum_mulVec_sq_le_opNorm_sq N₁ h₁ (z ∘ Sum.inl))
    (sum_mulVec_sq_le_opNorm_sq N₂ h₂ (z ∘ Sum.inr))
  simp only [Function.comp_apply] at h2; rw [← mul_add] at h2; rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)
private lemma fromBlocks_l2_opNorm_le {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (M₁₁ : Matrix ι₁ ι₁ ℝ) (M₁₂ : Matrix ι₁ ι₂ ℝ)
    (M₂₁ : Matrix ι₂ ι₁ ℝ) (M₂₂ : Matrix ι₂ ι₂ ℝ) (R₁ R₂ K : ℝ) (hK : 0 ≤ K)
    (h11 : ‖M₁₁‖ ≤ R₁) (h12 : ‖M₁₂‖ ≤ R₁) (h21 : ‖M₂₁‖ ≤ R₂) (h22 : ‖M₂₂‖ ≤ R₂)
    (hRK : 2 * (R₁ ^ 2 + R₂ ^ 2) ≤ K ^ 2) : ‖Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂‖ ≤ K := by
  refine matrix_l2_opNorm_le_of_mulVec_sq _ hK fun z ↦ ?_
  rw [fromBlocks_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h12' := add_le_add (row_mulVec_sq_le M₁₁ M₁₂ h11 h12 z) (row_mulVec_sq_le M₂₁ M₂₂ h21 h22 z)
  rw [← add_mul, ← mul_add] at h12'
  exact h12'.trans (mul_le_mul_of_nonneg_right hRK (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
section
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
/-- **Lemma `lemma:spectralradiusLSGA`(a) (Appendix K.3, line 2683)**. -/
theorem sga_eigenvalue_im_le {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ}
    {τ θ : ℝ} (hW : AssumptionWorking A B C) (hτ : 0 < τ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / (hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((sgaAsympMatrix τ θ A B C).map (algebraMap ℝ ℂ))) :
    |μ.im| ≤ Real.sqrt τ * Real.sqrt (1 - θ * hW.posDef_A.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) * ‖B‖ := by
  obtain ⟨z, hz0, hz⟩ := (mem_spectrum_complex_iff_exists_eigenvector _ _).mp hμ
  set hA := hW.posDef_A; obtain ⟨k₀⟩ := ‹Nonempty ι₂›
  set lamMinA := hA.isHermitian.eigenvalues₀ (minIdx ι₂)
  have h1_nn : 0 ≤ 1 - θ * lamMinA := (one_sub_theta_eigenvalues_bounds hA hθ0 hθ1 k₀).1.trans
    (one_sub_theta_eigenvalues_bounds hA hθ0 hθ1 k₀).2.1
  have hR_nn : 0 ≤ Real.sqrt τ * Real.sqrt (1 - θ * lamMinA) * ‖B‖ := by positivity
  by_cases hμ_im : μ.im = 0
  · simpa [hμ_im] using hR_nn
  · refine le_of_pow_le_pow_left₀ two_ne_zero hR_nn ?_
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt h1_nn]
    exact (sga_im_ne_zero_bounds hτ hA B hW.isHermitian_C hθ0 hθ1 hz
      (fun hu ↦ hμ_im (sga_eigenvector_u_zero_re_im hτ hA B C hz0 hz hu).1) hμ_im).1
/-- **Lemma `lemma:spectralradiusLSGA`(b) (Appendix K.3, line 2684)**. -/
theorem sga_eigenvalue_re_le_of_im_ne_zero {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ}
    {C : Matrix ι₁ ι₁ ℝ} {τ θ : ℝ} (hW : AssumptionWorking A B C) (hτ : 0 < τ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / (hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((sgaAsympMatrix τ θ A B C).map (algebraMap ℝ ℂ))) (hμ_im : μ.im ≠ 0) :
    μ.re ≤ -(1 / 2) * (hW.posDef_A.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * τ -
      min ‖C‖ ‖C + θ • (B * Bᵀ)‖) := by
  obtain ⟨z, hz0, hz⟩ := (mem_spectrum_complex_iff_exists_eigenvector _ _).mp hμ
  linarith [(sga_im_ne_zero_bounds hτ hW.posDef_A B hW.isHermitian_C hθ0 hθ1 hz
    (fun hu ↦ hμ_im (sga_eigenvector_u_zero_re_im hτ hW.posDef_A B C hz0 hz hu).1) hμ_im).2]
/-- **Lemma `lemma:spectralradiusLSGA`(d), operator-norm part (Appendix K.3, lines 2686–2794)**. -/
theorem sga_opNorm_le {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ} {τ θ : ℝ}
    (hW : AssumptionWorking A B C) (hτ1 : 1 ≤ τ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / (hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) :
    ‖sgaAsympMatrix τ θ A B C‖ ≤ 2 * τ * sgaL θ A B C ∧
      ‖sgaAsympMatrix τ θ A B C‖ ^ 2 ≤ 4 * τ ^ 2 * (sgaL θ A B C) ^ 2 := by
  set hA := hW.posDef_A; set L := sgaL θ A B C; have hL_pos : 0 < L := sgaL_pos θ hA B C
  have hτ0 : 0 ≤ τ := zero_le_one.trans hτ1; have hAL : ‖A‖ ≤ L := le_max_left _ _
  have hBL : ‖B‖ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hCθL : ‖C + θ • (B * Bᵀ)‖ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hAt : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hBA : ‖B - θ • (B * Aᵀ)‖ ≤ L := by
    rw [show B - θ • (B * Aᵀ) = B * ((1 : Matrix ι₂ ι₂ ℝ) - θ • A) by
      rw [hAt, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]]
    exact (l2_opNorm_mul B _).trans ((mul_le_mul hBL (l2_opNorm_one_sub_smul_le_one hA hθ0 hθ1)
      (norm_nonneg _) hL_pos.le).trans_eq (mul_one L))
  have hnorm_le : ‖sgaAsympMatrix τ θ A B C‖ ≤ 2 * τ * L := by
    rw [sgaAsympMatrix_eq_fromBlocks]
    exact fromBlocks_l2_opNorm_le _ _ _ _ L (τ * L) (2 * τ * L) (by positivity)
      (by rw [norm_neg]; exact hCθL) (by rw [norm_neg]; exact hBA)
      (by rw [norm_smul, Real.norm_of_nonneg hτ0, l2_opNorm_transpose_real]; gcongr)
      (by rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hτ0]; gcongr)
      (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ τ ^ 2 - 1 by nlinarith) (sq_nonneg L)])
  exact ⟨hnorm_le, (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (by ring)⟩
/-- **Lemma `lemma:spectralradiusLSGA`(d), eigenvalue part (Appendix K.3, line 2686)**. -/
theorem sga_eigenvalue_normSq_le {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ}
    {τ θ : ℝ} (hW : AssumptionWorking A B C) (hτ1 : 1 ≤ τ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / (hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((sgaAsympMatrix τ θ A B C).map (algebraMap ℝ ℂ))) :
    Complex.normSq μ ≤ ‖sgaAsympMatrix τ θ A B C‖ ^ 2 ∧
      μ.re ^ 2 + μ.im ^ 2 ≤ ‖sgaAsympMatrix τ θ A B C‖ ^ 2 ∧
      μ.re ^ 2 + μ.im ^ 2 ≤ 4 * τ ^ 2 * (sgaL θ A B C) ^ 2 := by
  set M := sgaAsympMatrix τ θ A B C; have hre_im : μ.re ^ 2 + μ.im ^ 2 = normSq μ := by
    rw [normSq_apply]; ring
  obtain ⟨z, hz0, hz⟩ := (mem_spectrum_complex_iff_exists_eigenvector M μ).mp hμ
  have heq : normSq μ * ∑ i, normSq (z i) = ∑ i, normSq ((M.map (algebraMap ℝ ℂ) *ᵥ z) i) := by
    rw [hz]; simp_rw [Pi.smul_apply, smul_eq_mul, normSq_mul, ← Finset.mul_sum]
  have hnsq : normSq μ ≤ ‖M‖ ^ 2 := le_of_mul_le_mul_right
    (heq.trans_le (sum_normSq_mulVec_le M z)) ((sum_normSq_pos_iff z).mpr hz0)
  exact ⟨hnsq, hre_im.trans_le hnsq, (hre_im.trans_le hnsq).trans (sga_opNorm_le hW hτ1 hθ0 hθ1).2⟩
end
section
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
/-- **Lemma `lemma:spectralradiusLSGA`(c) (Appendix K.3, line 2685)**. -/
theorem sga_eigenvalue_re_le_of_im_eq_zero {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ}
    {C : Matrix ι₁ ι₁ ℝ} {τ θ α : ℝ} (hW : AssumptionWorking A B C) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / (hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) (hα : 0 < α)
    (hτ_eq : τ = (min ‖C‖ ‖C + θ • (B * Bᵀ)‖ + α) / (hW.posDef_A.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((sgaAsympMatrix τ θ A B C).map (algebraMap ℝ ℂ))) (hμ_im : μ.im = 0) :
    μ.re ≤ -min (hW.posDef_schur.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₁ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
      (min ‖C‖ ‖C + θ • (B * Bᵀ)‖ + α) := by
  set hA := hW.posDef_A; set hAh := hA.isHermitian; set minC := min ‖C‖ ‖C + θ • (B * Bᵀ)‖
  have hlamA := eigenvalues₀_last_pos_of_posDef hA; have hminC_nn : 0 ≤ minC := by positivity
  have hτ_mul : τ * hAh.eigenvalues₀ (minIdx ι₂) = minC + α :=
    hτ_eq ▸ div_mul_cancel₀ _ hlamA.ne'
  have hτ_pos : 0 < τ := by rw [hτ_eq]; exact div_pos (by linarith) hlamA
  have hμ_neg : μ.re < 0 := re_lt_zero_sga_of_assumptionWorking hW
    ((div_lt_iff₀ hlamA).mpr (by linarith)) hθ0 hθ1 μ hμ
  obtain ⟨z, hz0, hz⟩ := (mem_spectrum_complex_iff_exists_eigenvector _ _).mp hμ
  have hlamP_le_S := min_le_left (hW.posDef_schur.isHermitian.eigenvalues₀ (minIdx ι₁)) (minC + α)
  have hlamP_le_tau := (min_le_right (hW.posDef_schur.isHermitian.eigenvalues₀ (minIdx ι₁))
    (minC + α)).trans_eq hτ_mul.symm
  by_contra! hgt; by_cases hu0 : z ∘ Sum.inl = 0
  · linarith [(sga_eigenvector_u_zero_re_im hτ_pos hA B C hz0 hz hu0).2]
  · set u := z ∘ Sum.inl; have hu_pos : 0 < ∑ i, normSq (u i) := (sum_normSq_pos_iff u).mpr hu0
    obtain ⟨hα_pos, hre_eq⟩ := sga_real_eigen_balance hτ_pos hA B hW.isHermitian_C hz hμ_im
      (by linarith)
    have hsplit_C := re_star_dotProduct_C_theta (θ := θ) hA B C u
    have hsum_ge : ∑ k, (hAh.eigenvalues k)⁻¹ * normSq (sgaW A hA B u k) ≤
          θ * ∑ k, normSq (sgaW A hA B u k) +
          ∑ k, (1 - θ * hAh.eigenvalues k) * (μ.re / τ + hAh.eigenvalues k)⁻¹ *
            normSq (sgaW A hA B u k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hinv_le : (hAh.eigenvalues k)⁻¹ ≤ (μ.re / τ + hAh.eigenvalues k)⁻¹ :=
        inv_anti₀ (hα_pos k) (by linarith [div_neg_of_neg_of_pos hμ_neg hτ_pos])
      have hcoeff : (hAh.eigenvalues k)⁻¹ ≤
          θ + (1 - θ * hAh.eigenvalues k) * (μ.re / τ + hAh.eigenvalues k)⁻¹ := by
        rw [show (hAh.eigenvalues k)⁻¹ = θ + (1 - θ * hAh.eigenvalues k) * (hAh.eigenvalues k)⁻¹ by
          field_simp [(hA.eigenvalues_pos k).ne']; ring]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hinv_le
          (one_sub_theta_eigenvalues_bounds hA hθ0 hθ1 k).1) _
      simpa only [add_mul] using mul_le_mul_of_nonneg_right hcoeff (normSq_nonneg _)
    have hschur := schur_quadratic_lb_sga hA B hW.posDef_schur.isHermitian u
    have hpos_prod : 0 < (μ.re + hW.posDef_schur.isHermitian.eigenvalues₀ (minIdx ι₁)) *
        ∑ i, normSq (u i) := mul_pos (by linarith) hu_pos
    dsimp only [u] at hsplit_C hsum_ge hschur hpos_prod; linarith
/-- **Combined Lemma `lemma:spectralradiusLSGA` (Appendix K.3, lines 2664–2688)**. -/
theorem sga_eigenvalue_bounds {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ}
    {τ θ : ℝ} (hW : AssumptionWorking A B C) (hτ : 0 < τ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / (hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((sgaAsympMatrix τ θ A B C).map (algebraMap ℝ ℂ))) :
    (|μ.im| ≤ Real.sqrt τ * Real.sqrt (1 - θ * hW.posDef_A.isHermitian.eigenvalues₀
        ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) * ‖B‖) ∧
      (μ.im ≠ 0 → μ.re ≤ -(1 / 2) * (hW.posDef_A.isHermitian.eigenvalues₀
        ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * τ -
        min ‖C‖ ‖C + θ • (B * Bᵀ)‖)) ∧
      (∀ α : ℝ, 0 < α → τ = (min ‖C‖ ‖C + θ • (B * Bᵀ)‖ + α) / (hW.posDef_A.isHermitian.eigenvalues₀
          ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) → μ.im = 0 →
        μ.re ≤ -min (hW.posDef_schur.isHermitian.eigenvalues₀
          ⟨Fintype.card ι₁ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
          (min ‖C‖ ‖C + θ • (B * Bᵀ)‖ + α)) ∧
      (1 ≤ τ → μ.re ^ 2 + μ.im ^ 2 ≤ ‖sgaAsympMatrix τ θ A B C‖ ^ 2 ∧
        ‖sgaAsympMatrix τ θ A B C‖ ^ 2 ≤ 4 * τ ^ 2 * (sgaL θ A B C) ^ 2) :=
  ⟨sga_eigenvalue_im_le hW hτ hθ0 hθ1 hμ, sga_eigenvalue_re_le_of_im_ne_zero hW hτ hθ0 hθ1 hμ,
    fun _ hα hτ_eq hμ_im ↦ sga_eigenvalue_re_le_of_im_eq_zero hW hθ0 hθ1 hα hτ_eq hμ hμ_im,
    fun hτ1 ↦ ⟨(sga_eigenvalue_normSq_le hW hτ1 hθ0 hθ1 hμ).2.1, (sga_opNorm_le hW hτ1 hθ0 hθ1).2⟩⟩
end
end SGAEigenvalueBounds
/-! ### 5. Explicit Contraction Rate (`prop:spectralradiusSGArate`, Appendix K.4) -/
section SGARate
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
/-- **Proposition `prop:spectralradiusSGArate` (Appendix K.4, lines 2803–2838)**. -/
theorem spectralRadius_sga_rate_dse {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ}
    {τ θ : ℝ} (hW : AssumptionWorking A B C) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / (hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩))
    (hτ : 2 * sgaL θ A B C / (hW.posDef_A.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ≤ τ) :
    let L := sgaL θ A B C; let μs := sgaMu θ A B C hW.posDef_schur.isHermitian
    let γ := 1 / (4 * τ * L)
    matSpectralRadius (1 + γ • sgaAsympMatrix τ θ A B C) ≤ 1 - μs / (16 * τ * L) := by
  dsimp only; set L := sgaL θ A B C; set μs := sgaMu θ A B C hW.posDef_schur.isHermitian
  set γ := 1 / (4 * τ * L); set minC := min ‖C‖ ‖C + θ • (B * Bᵀ)‖
  set lamMinA := hW.posDef_A.isHermitian.eigenvalues₀ (minIdx ι₂)
  have hlamA := eigenvalues₀_last_pos_of_posDef hW.posDef_A; have hμs_pos : 0 < μs := sgaMu_pos θ hW
  have hL_pos : 0 < L := sgaL_pos θ hW.posDef_A B C; have hL_ne : L ≠ 0 := hL_pos.ne'
  have hμs_le_L : μs ≤ L := sgaMu_le_sgaL θ A B C hW.posDef_schur.isHermitian
  have hBL : ‖B‖ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hminC_le_L : minC ≤ L :=
    (min_le_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hlamA_le_L : lamMinA ≤ L :=
    ((hW.posDef_A.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)).trans_eq
      (eigenvalues₀_zero_eq_l2_opNorm_of_posDef hW.posDef_A)).trans (le_max_left _ _)
  have hτ_mul : 2 * L ≤ τ * lamMinA := (div_le_iff₀ hlamA).mp hτ
  have hτ_ge_two : 2 ≤ τ := by by_contra! h; nlinarith
  have hτ_ge_one := one_le_two.trans hτ_ge_two; have hτ_pos := zero_lt_two.trans_le hτ_ge_two
  have hr_nonneg : 0 ≤ 1 - μs / (16 * τ * L) := sub_nonneg.mpr (div_le_one_of_le₀
    (by linarith [mul_le_mul_of_nonneg_right hτ_ge_two hL_pos.le]) (by positivity))
  rw [matSpectralRadius_le_iff hr_nonneg, spectrum_one_add_smul]; rintro _ ⟨μ, hμ, rfl⟩; dsimp only
  have hnormSq := (sga_eigenvalue_normSq_le hW hτ_ge_one hθ0 hθ1 hμ).2.2
  have hre_ge : -(2 * τ * L) ≤ μ.re := neg_le_of_abs_le (le_of_pow_le_pow_left₀ two_ne_zero
    (by positivity) (by rw [sq_abs]; nlinarith [sq_nonneg μ.im]))
  have h1g_lower : (1 / 2 : ℝ) ≤ 1 + γ * μ.re := by
    have : γ * (2 * τ * L) = 1 / 2 := by dsimp [γ]; field_simp [hτ_pos.ne', hL_ne]; ring
    nlinarith [show 0 ≤ γ by positivity]
  set α := τ * lamMinA - minC; have hα_ge : τ * lamMinA / 2 ≤ α := by dsimp [α]; linarith
  have hα_pos : 0 < α := by linarith [mul_pos hτ_pos hlamA]
  have hτ_eq : τ = (minC + α) / lamMinA := by
    dsimp [α]; rw [add_sub_cancel, mul_div_cancel_right₀ _ hlamA.ne']
  by_cases hμ_im : μ.im = 0
  · have hre_le := sga_eigenvalue_re_le_of_im_eq_zero hW hθ0 hθ1 hα_pos hτ_eq hμ hμ_im
    have hμs_le_lamP : μs ≤ min (hW.posDef_schur.isHermitian.eigenvalues₀ (minIdx ι₁))
        (minC + α) := le_min (min_le_right _ _) (by dsimp [α]; linarith)
    rw [show μ = (μ.re : ℂ) from Complex.ext rfl (by simp [hμ_im]),
      show (1 : ℂ) + (γ : ℂ) * (μ.re : ℂ) = ((1 + γ * μ.re : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hγ_μs : μs / (16 * τ * L) ≤ γ * μs := by
      rw [show γ * μs = μs / (4 * τ * L) by dsimp [γ]; ring]
      exact div_le_div_of_nonneg_left hμs_pos.le (by positivity) (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left (show μ.re ≤ -μs by linarith) (by positivity : 0 ≤ γ)]
  · have hre_le := sga_eigenvalue_re_le_of_im_ne_zero hW hτ_pos hθ0 hθ1 hμ hμ_im
    have hre_alpha : μ.re ≤ -(τ * lamMinA / 4) := by
      linarith [show lamMinA * τ - minC = α by dsimp [α]; ring]
    set t := lamMinA / (16 * L); set s := μs / (16 * τ * L); have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 / 16 := (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * L)).mpr (by linarith)
    have h1g_upper : 1 + γ * μ.re ≤ 1 - t := by
      have : γ * (-(τ * lamMinA / 4)) = -t := by dsimp [γ, t]; field_simp [hτ_pos.ne', hL_ne]; ring
      linarith [mul_le_mul_of_nonneg_left hre_alpha (by positivity : 0 ≤ γ)]
    have hre_sq : (1 + γ * μ.re) ^ 2 ≤ (1 - t) ^ 2 := pow_le_pow_left₀ (by linarith) h1g_upper 2
    have him_abs := sga_eigenvalue_im_le hW hτ_pos hθ0 hθ1 hμ; obtain ⟨k₀⟩ := ‹Nonempty ι₂›
    have h1_bnds := one_sub_theta_eigenvalues_bounds hW.posDef_A hθ0 hθ1 k₀
    have him_sq : μ.im ^ 2 ≤ τ * L ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg μ.im) him_abs 2
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hτ_pos.le,
        Real.sq_sqrt (h1_bnds.1.trans h1_bnds.2.1)] at h2
      refine h2.trans ?_; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (sq_nonneg _) h1_bnds.2.2).trans
        (pow_le_pow_left₀ (norm_nonneg B) hBL 2)) hτ_pos.le
    have hγ_im_sq : γ ^ 2 * μ.im ^ 2 ≤ t / 2 := by
      have h1 : γ ^ 2 * μ.im ^ 2 ≤ 1 / (16 * τ) := by
        refine (mul_le_mul_of_nonneg_left him_sq (sq_nonneg γ)).trans_eq ?_
        dsimp [γ]; field_simp [hτ_pos.ne', hL_ne]; ring
      refine h1.trans ?_; dsimp [t]
      rw [show lamMinA / (16 * L) / 2 = lamMinA / (32 * L) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hs_le : 2 * s ≤ t := by
      dsimp [s, t]; rw [show 2 * (μs / (16 * τ * L)) = μs / (8 * τ * L) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hμs_le_L (show (0 : ℝ) ≤ 16 * L by positivity),
        mul_le_mul_of_nonneg_right hτ_mul (show (0 : ℝ) ≤ 8 * L by positivity)]
    refine le_of_pow_le_pow_left₀ two_ne_zero hr_nonneg ?_
    rw [show ‖1 + (γ : ℂ) * μ‖ ^ 2 = (1 + γ * μ.re) ^ 2 + γ ^ 2 * μ.im ^ 2 by
      simp [Complex.sq_norm, Complex.normSq_apply]; ring]
    exact (add_le_add hre_sq hγ_im_sq).trans (by nlinarith [sq_nonneg s])
end SGARate
/-! ### 6. Range and Rate Comparison with `τ`-GDA (Section 3.3, lines 788–804) -/
section ComparisonWithGDA
/-- **Section 3.3 `τ`-threshold improvement (lines 789–794)** over `τ`-GDA. -/
theorem sga_tau_threshold_lt_gda {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Nonempty ι₂] {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ} {C : Matrix ι₁ ι₁ ℝ}
    {θ : ℝ} (hA : A.IsHermitian)
    (hlam : 0 < hA.eigenvalues₀ ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (hCθ : ‖C + θ • (B * Bᵀ)‖ < ‖C‖) :
    min ‖C‖ ‖C + θ • (B * Bᵀ)‖ /
      (hA.eigenvalues₀ ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) <
      ‖C‖ / (hA.eigenvalues₀ ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  rw [min_eq_right hCθ.le]; exact div_lt_div_of_pos_right hCθ hlam
/-- **Section 3.3 step-size and contraction-rate improvement over `τ`-GDA (lines 796–804)**. -/
theorem sga_rate_lt_gda_rate {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] {A : Matrix ι₂ ι₂ ℝ} {B : Matrix ι₁ ι₂ ℝ}
    {C : Matrix ι₁ ι₁ ℝ} {θ : ℝ} (hW : AssumptionWorking A B C) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1 / (hW.posDef_A.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩))
    (hμs : sgaL θ A B C = sgaMu θ A B C hW.posDef_schur.isHermitian)
    (hμg : gdaL A B C = gdaMu A B C hW.posDef_schur.isHermitian)
    (hLs_lt_Lg : sgaL θ A B C < gdaL A B C) :
    let lamMinA := hW.posDef_A.isHermitian.eigenvalues₀
      ⟨Fintype.card ι₂ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let Ls := sgaL θ A B C; let Lg := gdaL A B C
    let μs := sgaMu θ A B C hW.posDef_schur.isHermitian
    let μg := gdaMu A B C hW.posDef_schur.isHermitian
    let τs := 2 * Ls / lamMinA; let τg := 2 * Lg / lamMinA
    let γs := 1 / (4 * τs * Ls); let γg := 1 / (4 * τg * Lg)
    τs < τg ∧ γs = lamMinA / (8 * Ls ^ 2) ∧ γg < γs ∧
      1 - μs / (16 * τs * Ls) = 1 - 1 / (16 * τs) ∧
      1 - μg / (16 * τg * Lg) = 1 - 1 / (16 * τg) ∧
      1 - 1 / (16 * τs) < 1 - 1 / (16 * τg) ∧
      matSpectralRadius (1 + γs • sgaAsympMatrix τs θ A B C) ≤ 1 - 1 / (16 * τs) ∧
      matSpectralRadius (1 + γg • gdaMatrix τg A B C) ≤ 1 - 1 / (16 * τg) := by
  dsimp only; have hlamA := eigenvalues₀_last_pos_of_posDef hW.posDef_A
  set lamMinA := hW.posDef_A.isHermitian.eigenvalues₀ (minIdx ι₂)
  set Ls := sgaL θ A B C; set Lg := gdaL A B C; set τs := 2 * Ls / lamMinA
  set τg := 2 * Lg / lamMinA; set γs := 1 / (4 * τs * Ls); set γg := 1 / (4 * τg * Lg)
  set μs := sgaMu θ A B C hW.posDef_schur.isHermitian
  set μg := gdaMu A B C hW.posDef_schur.isHermitian
  have hLs_pos : 0 < Ls := sgaL_pos θ hW.posDef_A B C
  have hτ_lt : τs < τg := div_lt_div_of_pos_right (by linarith) hlamA
  have hτs_pos : 0 < τs := div_pos (mul_pos zero_lt_two hLs_pos) hlamA
  have hLg_pos : 0 < Lg := gdaL_pos hW.posDef_A B C; have hτg_pos : 0 < τg := hτs_pos.trans hτ_lt
  have hγs_eq : γs = lamMinA / (8 * Ls ^ 2) := by
    dsimp [γs, τs]; field_simp [hlamA.ne', hLs_pos.ne']; ring
  have hγg_eq : γg = lamMinA / (8 * Lg ^ 2) := by
    dsimp [γg, τg]; field_simp [hlamA.ne', hLg_pos.ne']; ring
  have hγ_lt : γg < γs := hγg_eq ▸ hγs_eq ▸ div_lt_div_of_pos_left hlamA (by positivity)
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hLs_lt_Lg hLs_pos.le two_ne_zero) (by positivity))
  have hr_s : 1 - μs / (16 * τs * Ls) = 1 - 1 / (16 * τs) := by
    rw [← hμs]; congr 1; field_simp [hτs_pos.ne', hLs_pos.ne']
  have hr_g : 1 - μg / (16 * τg * Lg) = 1 - 1 / (16 * τg) := by
    rw [← hμg]; congr 1; field_simp [hτg_pos.ne', hLg_pos.ne']
  have hrate_lt : 1 - 1 / (16 * τs) < 1 - 1 / (16 * τg) :=
    sub_lt_sub_left (div_lt_div_of_pos_left one_pos (by positivity) (by linarith)) 1
  exact ⟨hτ_lt, hγs_eq, hγ_lt, hr_s, hr_g, hrate_lt,
    hr_s ▸ spectralRadius_sga_rate_dse hW hθ0 hθ1 le_rfl,
    hr_g ▸ spectralRadius_gda_rate_dse hW le_rfl⟩
end ComparisonWithGDA
end Papers.arxiv_2405_13392
