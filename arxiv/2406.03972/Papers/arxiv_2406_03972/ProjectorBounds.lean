module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2406_03972.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic

/-!
# Riesz Projector Regularity and Derivative Bounds (Lemma 3 / Appendix A)

This module formalizes Lemma 3 (`\label{lemma:projectorDerivativeBounds}`, `main.tex:205-211`)
and its Riesz contour-integral proof in Appendix A (`\label{appendix:projectorBounds}`,
`main.tex:456-481`) of Cunningham and Roland (`arXiv:2406.03972`).

## Main results

* `eigenprojector_eq_riesz_circleIntegral`: the Riesz representation
  `P = (2πi)⁻¹ • ∮_{C(ω, r)} (z I - H)⁻¹ dz`.
* `SpectralAssumptions.projector_hasDerivWithinAt_riesz`: `P` is twice differentiable on `[0, 1]`
  with explicit Riesz integral formulas for `P'` and `P''`.
* `SpectralAssumptions.projector_deriv_norm_le_sharp`: sharp bound `‖P'(s)‖ ≤ ‖H'(s)‖ / Δ(s)` via
  the reduced resolvent.
* `lemma_projectorDerivativeBounds`: Lemma 3 of `arXiv:2406.03972`, establishing
  `‖P'(s)‖ ≤ 2 ‖H'(s)‖ / Δ(s)` and `‖P''(s)‖ ≤ 8 ‖H'(s)‖² / Δ(s)² + 2 ‖H''(s)‖ / Δ(s)`.
-/

public section

namespace Papers.arxiv_2406_03972

open Matrix Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Real Topology

section ResolventAndRiesz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealProj : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- The matrix resolvent `R_H(z) = (z I - H)⁻¹` (using `Ring.inverse`). -/
noncomputable def matResolvent (H : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  Ring.inverse (z • (1 : Matrix ι ι ℂ) - H)

/-- Spectral diagonalization of `z I - H` for a Hermitian matrix `H`. -/
theorem z_smul_one_sub_hermitian_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ℂ) :
    z • (1 : Matrix ι ι ℂ) - H =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => z - (hH.eigenvalues i : ℂ)) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hspec : H = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
  have hdiagz : diagonal (fun _ : ι => z) = z • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have h1 : z • (1 : Matrix ι ι ℂ) = U * diagonal (fun _ : ι => z) * Uᴴ := by
    rw [hdiagz, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUU']
  conv_lhs => rw [h1, hspec]
  rw [← sub_mul, ← mul_sub]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- If `z` is not an eigenvalue of a Hermitian matrix `H`, then `z I - H` is a unit and its
resolvent diagonalizes with entries `(z - λᵢ)⁻¹`. -/
theorem isUnit_and_matResolvent_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ}
    (hz : ∀ i, z ≠ (hH.eigenvalues i : ℂ)) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - H) ∧
      matResolvent H z =
        (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
          diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹) *
          (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  let R : Matrix ι ι ℂ := U * diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹) * Uᴴ
  have hmul_right : (z • (1 : Matrix ι ι ℂ) - H) * R = 1 := by
    rw [z_smul_one_sub_hermitian_eq hH z]
    change U * diagonal (fun i => z - (hH.eigenvalues i : ℂ)) * Uᴴ *
      (U * diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹) * Uᴴ) = 1
    calc
      U * diagonal (fun i => z - (hH.eigenvalues i : ℂ)) * Uᴴ *
          (U * diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹) * Uᴴ)
        = U * (diagonal (fun i => z - (hH.eigenvalues i : ℂ)) *
            diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU'U, one_mul]
      _ = U * (1 : Matrix ι ι ℂ) * Uᴴ := by
          rw [diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [mul_inv_cancel₀ (sub_ne_zero.mpr (hz i))]
          · simp [hij]
      _ = 1 := by rw [mul_one, hUU']
  have hmul_left : R * (z • (1 : Matrix ι ι ℂ) - H) = 1 := by
    rw [z_smul_one_sub_hermitian_eq hH z]
    change U * diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹) * Uᴴ *
      (U * diagonal (fun i => z - (hH.eigenvalues i : ℂ)) * Uᴴ) = 1
    calc
      U * diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹) * Uᴴ *
          (U * diagonal (fun i => z - (hH.eigenvalues i : ℂ)) * Uᴴ)
        = U * (diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹) *
            diagonal (fun i => z - (hH.eigenvalues i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU'U, one_mul]
      _ = U * (1 : Matrix ι ι ℂ) * Uᴴ := by
          rw [diagonal_mul_diagonal]
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [inv_mul_cancel₀ (sub_ne_zero.mpr (hz i))]
          · simp [hij]
      _ = 1 := by rw [mul_one, hUU']
  let u : (Matrix ι ι ℂ)ˣ := ⟨z • (1 : Matrix ι ι ℂ) - H, R, hmul_right, hmul_left⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  unfold matResolvent
  exact Ring.inverse_unit u

/-- Norm bound on the resolvent of a Hermitian matrix: if `0 < r` and every eigenvalue `λᵢ`
satisfies `r ≤ ‖z - λᵢ‖`, then `‖R_H(z)‖ ≤ r⁻¹`. -/
theorem norm_matResolvent_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hdist : ∀ i, r ≤ ‖z - (hH.eigenvalues i : ℂ)‖) :
    ‖matResolvent H z‖ ≤ r⁻¹ := by
  have hz : ∀ i, z ≠ (hH.eigenvalues i : ℂ) := fun i h => by
    have h0 := hdist i
    rw [h, sub_self, norm_zero] at h0
    linarith
  rw [(isUnit_and_matResolvent_eq hH hz).2]
  have hU : (hH.eigenvectorUnitary : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  rw [l2_opNorm_conj_unitary _ hU, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hr.le)]
  intro i
  rw [norm_inv]
  exact inv_anti₀ hr (hdist i)

/-- Every eigenvalue of a Hermitian matrix `H₂` lies within `‖H₁ - H₂‖` of some eigenvalue of a
Hermitian matrix `H₁` (Weyl spectral perturbation bound). -/
theorem exists_eigenvalue_dist_le {H₁ H₂ : Matrix ι ι ℂ} (hH₁ : H₁.IsHermitian)
    (hH₂ : H₂.IsHermitian) (j : ι) :
    ∃ i : ι, |hH₁.eigenvalues i - hH₂.eigenvalues j| ≤ ‖H₁ - H₂‖ := by
  by_contra hcontra
  push Not at hcontra
  let μ : ℝ := hH₂.eigenvalues j
  let v : EuclideanSpace ℂ ι := hH₂.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hH₂.eigenvectorBasis.orthonormal.1 j
  have hv_eig : H₂ *ᵥ v.ofLp = (μ : ℂ) • v.ofLp := by
    simpa [v, μ] using hH₂.mulVec_eigenvectorBasis j
  have hne : ∀ i, (μ : ℂ) ≠ (hH₁.eigenvalues i : ℂ) := by
    intro i heq
    have h1 : hH₁.eigenvalues i = μ := by exact_mod_cast heq.symm
    have h2 := hcontra i
    rw [h1, sub_self, abs_zero] at h2
    linarith [norm_nonneg (H₁ - H₂)]
  let hne_univ : (Finset.univ : Finset ι).Nonempty := ⟨j, Finset.mem_univ j⟩
  let M : ℝ := Finset.univ.inf' hne_univ (fun i => |hH₁.eigenvalues i - μ|)
  have hM_gt : ‖H₁ - H₂‖ < M := by
    dsimp [M]
    exact (Finset.lt_inf'_iff hne_univ).mpr fun i _ => hcontra i
  have hM_pos : 0 < M := lt_of_le_of_lt (norm_nonneg _) hM_gt
  have hdist : ∀ i, M ≤ ‖(μ : ℂ) - (hH₁.eigenvalues i : ℂ)‖ := by
    intro i
    have hnorm : ‖(μ : ℂ) - (hH₁.eigenvalues i : ℂ)‖ = |hH₁.eigenvalues i - μ| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    rw [hnorm]
    exact Finset.inf'_le (fun k => |hH₁.eigenvalues k - μ|) (Finset.mem_univ i)
  have hR_norm : ‖matResolvent H₁ (μ : ℂ)‖ ≤ M⁻¹ := norm_matResolvent_le hH₁ hM_pos hdist
  have hunit := (isUnit_and_matResolvent_eq hH₁ hne).1
  have hinv_mul : matResolvent H₁ (μ : ℂ) * ((μ : ℂ) • (1 : Matrix ι ι ℂ) - H₁) = 1 := by
    unfold matResolvent
    exact Ring.inverse_mul_cancel _ hunit
  have hdiff : ((μ : ℂ) • (1 : Matrix ι ι ℂ) - H₁) *ᵥ v.ofLp = (H₂ - H₁) *ᵥ v.ofLp := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_mulVec, hv_eig]
  have hv_eq : v.ofLp = (matResolvent H₁ (μ : ℂ) * (H₂ - H₁)) *ᵥ v.ofLp := by
    calc
      v.ofLp = (1 : Matrix ι ι ℂ) *ᵥ v.ofLp := (one_mulVec _).symm
      _ = (matResolvent H₁ (μ : ℂ) * ((μ : ℂ) • (1 : Matrix ι ι ℂ) - H₁)) *ᵥ v.ofLp := by
            rw [hinv_mul]
      _ = matResolvent H₁ (μ : ℂ) *ᵥ (((μ : ℂ) • (1 : Matrix ι ι ℂ) - H₁) *ᵥ v.ofLp) := by
            rw [Matrix.mulVec_mulVec]
      _ = matResolvent H₁ (μ : ℂ) *ᵥ ((H₂ - H₁) *ᵥ v.ofLp) := by rw [hdiff]
      _ = (matResolvent H₁ (μ : ℂ) * (H₂ - H₁)) *ᵥ v.ofLp := by rw [Matrix.mulVec_mulVec]
  have hle : ‖v‖ ≤ ‖matResolvent H₁ (μ : ℂ) * (H₂ - H₁)‖ * ‖v‖ := by
    have hmul := (matResolvent H₁ (μ : ℂ) * (H₂ - H₁)).l2_opNorm_mulVec v
    have heq_vec : (EuclideanSpace.equiv ι ℂ).symm
        ((matResolvent H₁ (μ : ℂ) * (H₂ - H₁)) *ᵥ v.ofLp) = v := by
      ext k
      exact congrFun hv_eq.symm k
    simpa [heq_vec] using hmul
  rw [hv_norm, mul_one] at hle
  have hlt : ‖matResolvent H₁ (μ : ℂ) * (H₂ - H₁)‖ < 1 := by
    calc
      ‖matResolvent H₁ (μ : ℂ) * (H₂ - H₁)‖
          ≤ ‖matResolvent H₁ (μ : ℂ)‖ * ‖H₂ - H₁‖ := norm_mul_le _ _
      _ = ‖matResolvent H₁ (μ : ℂ)‖ * ‖H₁ - H₂‖ := by rw [norm_sub_rev]
      _ ≤ M⁻¹ * ‖H₁ - H₂‖ := mul_le_mul_of_nonneg_right hR_norm (norm_nonneg _)
      _ < M⁻¹ * M := mul_lt_mul_of_pos_left hM_gt (inv_pos.mpr hM_pos)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  linarith

/-- A continuous `ℂ`-linear map commutes with `circleIntegral` for continuous integrands. -/
private theorem clm_circleIntegral_comp_comm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : ℂ → E} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Metric.sphere c r)) :
    L (∮ z in C(c, r), f z) = ∮ z in C(c, r), L (f z) := by
  unfold circleIntegral
  have hcm_deriv_cont : Continuous (fun θ : ℝ => deriv (circleMap c r) θ) := by
    have h : (fun θ : ℝ => deriv (circleMap c r) θ) = fun θ => circleMap 0 r θ * Complex.I := by
      ext θ; exact deriv_circleMap c r θ
    rw [h]
    exact (continuous_circleMap 0 r).mul continuous_const
  have hf_cm : Continuous (fun θ : ℝ => f (circleMap c r θ)) :=
    hf.comp_continuous (continuous_circleMap c r) (fun θ => circleMap_mem_sphere c hr.le θ)
  have hint : IntervalIntegrable (fun θ => deriv (circleMap c r) θ • f (circleMap c r θ))
      volume 0 (2 * Real.pi) :=
    (hcm_deriv_cont.smul hf_cm).intervalIntegrable _ _
  have hcomm := (L.restrictScalars ℝ).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hcomm
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  exact L.map_smul (deriv (circleMap c r) θ) (f (circleMap c r θ))

/-- Riesz contour integral formula for the `ω`-eigenprojector of a Hermitian matrix `H`:
for any circle `C(c, r)` (`r > 0`) enclosing `ω` and excluding all other eigenvalues of `H`,
`P = (2πi)⁻¹ • ∮_{C(c, r)} (z I - H)⁻¹ dz`. -/
theorem eigenprojector_eq_riesz_circleIntegral {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ω : ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h_in : ‖(ω : ℂ) - c‖ < r)
    (h_out : ∀ i, hH.eigenvalues i ≠ ω → r < ‖(hH.eigenvalues i : ℂ) - c‖) :
    eigenprojector H hH ω =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), matResolvent H z := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hne_sphere : ∀ z ∈ Metric.sphere c r, ∀ i, z ≠ (hH.eigenvalues i : ℂ) := by
    intro z hz i heq
    have hzr : ‖z - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [heq] at hzr
    by_cases hi : hH.eigenvalues i = ω
    · rw [hi] at hzr; linarith
    · linarith [h_out i hi]
  have hcongr : (∮ z in C(c, r), matResolvent H z) =
      ∮ z in C(c, r), U * diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹) * Uᴴ := by
    refine circleIntegral.integral_congr hr.le ?_
    intro z hz
    exact (isUnit_and_matResolvent_eq hH (hne_sphere z hz)).2
  rw [hcongr]
  have hcont_entry : ∀ i : ι,
      ContinuousOn (fun z : ℂ => (z - (hH.eigenvalues i : ℂ))⁻¹) (Metric.sphere c r) := by
    intro i
    refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_
    intro z hz
    exact sub_ne_zero.mpr (hne_sphere z hz i)
  have hcont_diag : ContinuousOn
      (fun z : ℂ => diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹)) (Metric.sphere c r) := by
    have hsum : (fun z : ℂ => diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹)) =
        fun z => ∑ i : ι, (z - (hH.eigenvalues i : ℂ))⁻¹ • Matrix.single i i (1 : ℂ) := by
      ext z a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
        Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab
        simp [Finset.sum_ite_eq']
      · simp only [hab, ↓reduceIte]
        symm
        exact Finset.sum_eq_zero fun x _ => by
          split_ifs with hx
          · exact absurd (hx.1.symm.trans hx.2) hab
          · simp
    rw [hsum]
    refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
    · simpa using (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : Matrix ι ι ℂ)) _)
    · intro i s hi ih
      have hadd : (fun z : ℂ => ∑ x ∈ insert i s,
            (z - (hH.eigenvalues x : ℂ))⁻¹ • Matrix.single x x (1 : ℂ)) =
          fun z => (z - (hH.eigenvalues i : ℂ))⁻¹ • Matrix.single i i (1 : ℂ) +
            ∑ x ∈ s, (z - (hH.eigenvalues x : ℂ))⁻¹ • Matrix.single x x (1 : ℂ) := by
        ext z a b; simp [Finset.sum_insert hi]
      rw [hadd]
      exact ((hcont_entry i).smul continuousOn_const).add ih
  let conjCLM : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
    (LinearMap.mulLeft ℂ U).toContinuousLinearMap.comp
      (LinearMap.mulRight ℂ Uᴴ).toContinuousLinearMap
  have hconj_apply : ∀ M : Matrix ι ι ℂ, conjCLM M = U * M * Uᴴ := fun M => by
    simp [conjCLM, Matrix.mul_assoc]
  have hpull : (∮ z in C(c, r), U * diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹) * Uᴴ) =
      U * (∮ z in C(c, r), diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹)) * Uᴴ := by
    have h1 : (fun z => U * diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹) * Uᴴ) =
        fun z => conjCLM (diagonal (fun i => (z - (hH.eigenvalues i : ℂ))⁻¹)) := by
      ext z; simp [hconj_apply]
    rw [h1, ← hconj_apply]
    exact (clm_circleIntegral_comp_comm conjCLM hr hcont_diag).symm
  rw [hpull, ← Matrix.smul_mul, ← Matrix.mul_smul, eigenprojector_eq_conj_diagonal]
  congr 2
  ext i j
  let evalCLM : Matrix ι ι ℂ →L[ℂ] ℂ :=
    (LinearMap.proj j).toContinuousLinearMap.comp (LinearMap.proj i).toContinuousLinearMap
  have heval_apply : ∀ M : Matrix ι ι ℂ, evalCLM M = M i j := fun M => rfl
  have heval : evalCLM (∮ z in C(c, r), diagonal (fun k => (z - (hH.eigenvalues k : ℂ))⁻¹)) =
      ∮ z in C(c, r), evalCLM (diagonal (fun k => (z - (hH.eigenvalues k : ℂ))⁻¹)) :=
    clm_circleIntegral_comp_comm evalCLM hr hcont_diag
  simp only [Matrix.smul_apply, smul_eq_mul]
  change (if i = j then if hH.eigenvalues i = ω then (1 : ℂ) else 0 else 0) =
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      evalCLM (∮ z in C(c, r), diagonal (fun k => (z - (hH.eigenvalues k : ℂ))⁻¹))
  rw [heval]
  by_cases hij : i = j
  · subst hij
    have hdiag_i : (fun z : ℂ => evalCLM (diagonal (fun k => (z - (hH.eigenvalues k : ℂ))⁻¹))) =
        fun z : ℂ => (z - (hH.eigenvalues i : ℂ))⁻¹ := by
      ext z; rw [heval_apply]; simp
    rw [hdiag_i]
    by_cases hi : hH.eigenvalues i = ω
    · simp only [↓reduceIte, hi]
      have hball : (ω : ℂ) ∈ Metric.ball c r := by
        simpa [Metric.mem_ball, dist_eq_norm] using h_in
      have hcauchy :=
        (diffContOnCl_const (c := (1 : ℂ)) (s := Metric.ball c r))
          |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hball
      simpa [smul_eq_mul] using hcauchy.symm
    · simp only [↓reduceIte, hi]
      have hdist : r < dist (hH.eigenvalues i : ℂ) c := by
        rw [dist_eq_norm]; exact h_out i hi
      have hzero := TauCeti.Contour.circleIntegral_sub_inv_eq_zero_of_lt_dist hr.le hdist
      simp [hzero]
  · simp only [hij, ↓reduceIte]
    have hdiag_0 : (fun z : ℂ => evalCLM (diagonal (fun k => (z - (hH.eigenvalues k : ℂ))⁻¹))) =
        fun _ => (0 : ℂ) := by
      ext z; rw [heval_apply]; simp [hij]
    rw [hdiag_0]
    unfold circleIntegral
    simp

end ResolventAndRiesz

section ParametricIntegralOnCompact

/-- Differentiation under an interval integral within a closed interval `[a₀, b₀]` (covering both
interior points and endpoints `a₀`, `b₀`), when the partial derivative is jointly continuous on
`[a₀, b₀] × [u, v]`. -/
theorem hasDerivWithinAt_intervalIntegral_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a₀ b₀ u v : ℝ} (huv : u ≤ v)
    {F F' : ℝ → ℝ → E}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc a₀ b₀ ×ˢ Set.Icc u v))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Set.Icc a₀ b₀ ×ˢ Set.Icc u v))
    (hderiv : ∀ θ ∈ Set.Icc u v, ∀ s ∈ Set.Icc a₀ b₀,
      HasDerivWithinAt (fun t => F t θ) (F' s θ) (Set.Icc a₀ b₀) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc a₀ b₀) :
    HasDerivWithinAt (fun s => ∫ θ in u..v, F s θ) (∫ θ in u..v, F' s₀ θ) (Set.Icc a₀ b₀) s₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hcomp : IsCompact (Set.Icc a₀ b₀ ×ˢ Set.Icc u v) := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Set.Icc a₀ b₀ ×ˢ Set.Icc u v) :=
    hcomp.uniformContinuousOn_of_continuous hF'_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  let L : ℝ := v - u + 1
  have hL_pos : 0 < L := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / L) (div_pos hε hL_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun s hdist hs => ?_⟩
  have hs_mem : s ∈ Set.Icc a₀ b₀ := hs.1
  have hs_ne : s ≠ s₀ := hs.2
  have hF_int : ∀ t ∈ Set.Icc a₀ b₀, IntervalIntegrable (F t) volume u v := fun t ht => by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact hF_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨ht, hθ⟩)
  have hF'_int : ∀ t ∈ Set.Icc a₀ b₀, IntervalIntegrable (F' t) volume u v := fun t ht => by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨ht, hθ⟩)
  have hslope_eq : slope (fun t => ∫ θ in u..v, F t θ) s₀ s - ∫ θ in u..v, F' s₀ θ =
      ∫ θ in u..v, ((s - s₀)⁻¹ • (F s θ - F s₀ θ) - F' s₀ θ) := by
    have h1 : IntervalIntegrable (fun θ => (s - s₀)⁻¹ • (F s θ - F s₀ θ)) volume u v :=
      ((hF_int s hs_mem).sub (hF_int s₀ hs₀)).smul (s - s₀)⁻¹
    rw [slope_def_module, ← intervalIntegral.integral_sub (hF_int s hs_mem) (hF_int s₀ hs₀),
      ← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub h1 (hF'_int s₀ hs₀)]
  rw [dist_eq_norm, hslope_eq]
  have hpt : ∀ θ ∈ Set.uIoc u v,
      ‖(s - s₀)⁻¹ • (F s θ - F s₀ θ) - F' s₀ θ‖ ≤ ε / L := by
    intro θ hθ
    have hθ_mem : θ ∈ Set.Icc u v := Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le huv] at hθ)
    have hsub_Icc : Set.uIcc s₀ s ⊆ Set.Icc a₀ b₀ := Set.uIcc_subset_Icc hs₀ hs_mem
    have hF_t_cont : ContinuousOn (fun t => F t θ) (Set.uIcc s₀ s) :=
      hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht => ⟨hsub_Icc ht, hθ_mem⟩)
    have hF'_t_int : IntervalIntegrable (fun t => F' t θ) volume s₀ s := by
      apply ContinuousOn.intervalIntegrable
      exact hF'_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht => ⟨hsub_Icc ht, hθ_mem⟩)
    have hftc : ∫ t in s₀..s, F' t θ = F s θ - F s₀ θ := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hF_t_cont ?_ hF'_t_int
      intro t ht
      have ht_mem : t ∈ Set.Icc a₀ b₀ := hsub_Icc ⟨ht.1.le, ht.2.le⟩
      have hsub_oi : Set.Icc a₀ b₀ ∈ 𝓝[Set.Ioi t] t := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Iio (max s₀ s), isOpen_Iio, ht.2, fun y hy => ?_⟩
        exact hsub_Icc ⟨le_trans ht.1.le hy.2.le, hy.1.le⟩
      exact (hderiv θ hθ_mem t ht_mem).mono_of_mem_nhdsWithin hsub_oi
    have hconst : ∫ _t in s₀..s, F' s₀ θ = (s - s₀) • F' s₀ θ := by simp
    have hdiff_eq : (s - s₀)⁻¹ • (F s θ - F s₀ θ) - F' s₀ θ =
        (s - s₀)⁻¹ • ∫ t in s₀..s, (F' t θ - F' s₀ θ) := by
      rw [intervalIntegral.integral_sub hF'_t_int intervalIntegrable_const, hftc, hconst,
        smul_sub (s - s₀)⁻¹ (F s θ - F s₀ θ), inv_smul_smul₀ (sub_ne_zero.mpr hs_ne)]
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_inv]
    have hbound_t : ∀ t ∈ Set.uIoc s₀ s, ‖F' t θ - F' s₀ θ‖ ≤ ε / L := by
      intro t ht
      have ht_uIcc : t ∈ Set.uIcc s₀ s := Set.uIoc_subset_uIcc ht
      have ht_Icc : t ∈ Set.Icc a₀ b₀ := hsub_Icc ht_uIcc
      have htdist : dist (t, θ) (s₀, θ) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        have hle_dist : dist t s₀ ≤ dist s s₀ := by
          rw [Real.dist_eq, Real.dist_eq]
          rcases le_total s₀ s with hss | hss
          · rw [Set.uIcc_of_le hss] at ht_uIcc
            rw [abs_of_nonneg (sub_nonneg.mpr ht_uIcc.1), abs_of_nonneg (sub_nonneg.mpr hss)]
            linarith [ht_uIcc.2]
          · rw [Set.uIcc_of_ge hss] at ht_uIcc
            rw [abs_of_nonpos (sub_nonpos.mpr ht_uIcc.2), abs_of_nonpos (sub_nonpos.mpr hss)]
            linarith [ht_uIcc.1]
        exact lt_of_le_of_lt hle_dist hdist
      have hval := hδ (t, θ) ⟨ht_Icc, hθ_mem⟩ (s₀, θ) ⟨hs₀, hθ_mem⟩ htdist
      rw [dist_eq_norm] at hval
      exact hval.le
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_t
    calc
      |s - s₀|⁻¹ * ‖∫ t in s₀..s, (F' t θ - F' s₀ θ)‖
          ≤ |s - s₀|⁻¹ * (ε / L * |s - s₀|) := by gcongr
      _ = ε / L := by
          have hne : |s - s₀| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hs_ne)
          field_simp [hne]
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have habs_uv : |v - u| = v - u := abs_of_nonneg (sub_nonneg.mpr huv)
  rw [habs_uv] at hint_norm
  calc
    ‖∫ θ in u..v, ((s - s₀)⁻¹ • (F s θ - F s₀ θ) - F' s₀ θ)‖
        ≤ ε / L * (v - u) := hint_norm
    _ < ε / L * L := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hL_pos)
    _ = ε := div_mul_cancel₀ ε hL_pos.ne'

end ParametricIntegralOnCompact

section ProjectorRegularityAndBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealBounds : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- First derivative of `s ↦ (z I - H(s))⁻¹` is `R(s) H'(s) R(s)`. -/
private theorem hasDerivWithinAt_matResolvent
    {H : ℝ → Matrix ι ι ℂ} {s₀ : ℝ} {U : Set ℝ} {H' : Matrix ι ι ℂ} {z : ℂ}
    (hH : HasDerivWithinAt H H' U s₀)
    (hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - H s₀)) :
    HasDerivWithinAt (fun s => matResolvent (H s) z)
      (matResolvent (H s₀) z * H' * matResolvent (H s₀) z) U s₀ := by
  obtain ⟨u, hu⟩ := hunit
  have hsub : HasDerivWithinAt (fun s => z • (1 : Matrix ι ι ℂ) - H s) (-H') U s₀ :=
    hH.const_sub (z • (1 : Matrix ι ι ℂ))
  have hinv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℂ) (↑u⁻¹) (↑u⁻¹))
      (z • (1 : Matrix ι ι ℂ) - H s₀) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hcomp := hinv.comp_hasDerivWithinAt s₀ hsub
  have hR_eq : (↑u⁻¹ : Matrix ι ι ℂ) = matResolvent (H s₀) z := by
    unfold matResolvent
    rw [← hu, Ring.inverse_unit]
  have hval : (-ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℂ) (↑u⁻¹) (↑u⁻¹)) (-H') =
      matResolvent (H s₀) z * H' * matResolvent (H s₀) z := by
    simp [hR_eq]
  rw [hval] at hcomp
  exact hcomp

/-- Second derivative of `s ↦ (z I - H(s))⁻¹` is `2 R H' R H' R + R H'' R`. -/
private theorem hasDerivWithinAt_matResolvent_deriv
    {H H' : ℝ → Matrix ι ι ℂ} {s₀ : ℝ} {U : Set ℝ} {H'' : Matrix ι ι ℂ} {z : ℂ}
    (hH : HasDerivWithinAt H (H' s₀) U s₀)
    (hH' : HasDerivWithinAt H' H'' U s₀)
    (hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - H s₀)) :
    HasDerivWithinAt (fun s => matResolvent (H s) z * H' s * matResolvent (H s) z)
      ((2 : ℂ) • (matResolvent (H s₀) z * H' s₀ * matResolvent (H s₀) z * H' s₀ *
        matResolvent (H s₀) z) + matResolvent (H s₀) z * H'' * matResolvent (H s₀) z) U s₀ := by
  have hR := hasDerivWithinAt_matResolvent hH hunit
  have h1 := (hR.mul hH').mul hR
  convert h1 using 1
  dsimp only [Pi.mul_apply]
  rw [two_smul]
  simp only [add_mul, Matrix.mul_assoc]
  abel

/-- On a closed neighborhood `[max 0 (s₀ - δ), min 1 (s₀ + δ)]` of any `s₀ ∈ [0, 1]` inside
`[0, 1]`, the fixed circle `C(ω₀(s₀), Δ(s₀)/2)` represents `P(s)` via the Riesz integral. -/
private theorem exists_local_riesz_nbhd {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧
      let a := max 0 (s₀ - δ)
      let b := min 1 (s₀ + δ)
      (∀ s ∈ Set.Icc a b, ∀ z ∈ Metric.sphere (ω₀ s₀ : ℂ) (Δ s₀ / 2),
        IsUnit (z • (1 : Matrix ι ι ℂ) - H s)) ∧
      (∀ s ∈ Set.Icc a b,
        hA.projector s =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ •
            ∮ z in C((ω₀ s₀ : ℂ), Δ s₀ / 2), matResolvent (H s) z) := by
  have hΔ₀ : 0 < Δ s₀ := hA.Δ_pos hs₀
  have hΔm_le : Δ_m ≤ Δ s₀ := hA.Δ_ge s₀ hs₀
  have hr_pos : 0 < Δ s₀ / 2 := by linarith
  have hcont_H : ContinuousOn H (Set.Icc (0 : ℝ) 1) := hA.contDiff_H.continuousOn
  have hcont_ω := hA.continuous_ω₀
  have hε : 0 < Δ_m / 4 := by linarith [hA.Δ_m_pos]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp hcont_H s₀ hs₀ (Δ_m / 4) hε
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp hcont_ω s₀ hs₀ (Δ_m / 4) hε
  let δ : ℝ := min (min δ₁ δ₂) (1 / 2) / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have : 0 < min (min δ₁ δ₂) (1 / 2 : ℝ) := lt_min (lt_min hδ₁_pos hδ₂_pos) (by norm_num)
    linarith
  let a : ℝ := max 0 (s₀ - δ)
  let b : ℝ := min 1 (s₀ + δ)
  have hab_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun s hs =>
    ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩
  have hclose : ∀ s ∈ Set.Icc a b, ‖H s - H s₀‖ < Δ_m / 4 ∧ |ω₀ s - ω₀ s₀| < Δ_m / 4 := by
    intro s hs
    have hdist : dist s s₀ < min (min δ₁ δ₂) (1 / 2 : ℝ) := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have ha : s₀ - δ ≤ s := le_trans (le_max_right _ _) hs.1
      have hb : s ≤ s₀ + δ := le_trans hs.2 (min_le_right _ _)
      dsimp [δ] at ha hb
      have hpos : 0 < min (min δ₁ δ₂) (1 / 2 : ℝ) := lt_min (lt_min hδ₁_pos hδ₂_pos) (by norm_num)
      constructor <;> linarith
    have hd1 : dist s s₀ < δ₁ := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
    have hd2 : dist s s₀ < δ₂ :=
      lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
    exact ⟨by simpa [dist_eq_norm] using hδ₁ s (hab_sub hs) hd1,
      by simpa [Real.dist_eq] using hδ₂ s (hab_sub hs) hd2⟩
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · intro s hs z hz
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := hab_sub hs
    obtain ⟨hHclose, _⟩ := hclose s hs
    have hzr : ‖z - (ω₀ s₀ : ℂ)‖ = Δ s₀ / 2 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have heig_dist : ∀ j, Δ_m / 4 ≤ ‖z - ((hA.hermitian s hsI).eigenvalues j : ℂ)‖ := by
      intro j
      obtain ⟨i, hi⟩ := exists_eigenvalue_dist_le (hA.hermitian s₀ hs₀) (hA.hermitian s hsI) j
      have hdiff_lt : |(hA.hermitian s₀ hs₀).eigenvalues i - (hA.hermitian s hsI).eigenvalues j| <
          Δ_m / 4 := lt_of_le_of_lt hi (by rwa [norm_sub_rev])
      by_cases hi0 : (hA.hermitian s₀ hs₀).eigenvalues i = ω₀ s₀
      · rw [hi0] at hdiff_lt
        have htri : ‖z - (ω₀ s₀ : ℂ)‖ ≤
            ‖z - ((hA.hermitian s hsI).eigenvalues j : ℂ)‖ +
              ‖((hA.hermitian s hsI).eigenvalues j : ℂ) - (ω₀ s₀ : ℂ)‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le
            (z - ((hA.hermitian s hsI).eigenvalues j : ℂ))
            (((hA.hermitian s hsI).eigenvalues j : ℂ) - (ω₀ s₀ : ℂ))
        have h2 : ‖((hA.hermitian s hsI).eigenvalues j : ℂ) - (ω₀ s₀ : ℂ)‖ < Δ_m / 4 := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact hdiff_lt
        linarith
      · have hiso : Δ s₀ ≤ |(hA.hermitian s₀ hs₀).eigenvalues i - ω₀ s₀| := by
          by_contra hlt
          push Not at hlt
          exact hi0 (hA.gap_isolated s₀ hs₀ i hlt)
        have htri1 : |(hA.hermitian s₀ hs₀).eigenvalues i - ω₀ s₀| ≤
            |(hA.hermitian s₀ hs₀).eigenvalues i - (hA.hermitian s hsI).eigenvalues j| +
            |(hA.hermitian s hsI).eigenvalues j - ω₀ s₀| := by
          simpa [sub_add_sub_cancel] using abs_add_le
            ((hA.hermitian s₀ hs₀).eigenvalues i - (hA.hermitian s hsI).eigenvalues j)
            ((hA.hermitian s hsI).eigenvalues j - ω₀ s₀)
        have htri2 : ‖((hA.hermitian s hsI).eigenvalues j : ℂ) - (ω₀ s₀ : ℂ)‖ ≤
            ‖((hA.hermitian s hsI).eigenvalues j : ℂ) - z‖ + ‖z - (ω₀ s₀ : ℂ)‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le
            (((hA.hermitian s hsI).eigenvalues j : ℂ) - z) (z - (ω₀ s₀ : ℂ))
        have h2 : ‖((hA.hermitian s hsI).eigenvalues j : ℂ) - (ω₀ s₀ : ℂ)‖ =
            |(hA.hermitian s hsI).eigenvalues j - ω₀ s₀| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [h2, norm_sub_rev] at htri2
        linarith
    have hne : ∀ j, z ≠ ((hA.hermitian s hsI).eigenvalues j : ℂ) := fun j heq => by
      have h0 := heig_dist j
      rw [heq, sub_self, norm_zero] at h0
      linarith
    exact (isUnit_and_matResolvent_eq (hA.hermitian s hsI) hne).1
  · intro s hs
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := hab_sub hs
    obtain ⟨hHclose, hωclose⟩ := hclose s hs
    rw [hA.projector_of_mem hsI]
    refine eigenprojector_eq_riesz_circleIntegral (hA.hermitian s hsI) hr_pos ?_ ?_
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith
    · intro j hj
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      obtain ⟨i, hi⟩ := exists_eigenvalue_dist_le (hA.hermitian s₀ hs₀) (hA.hermitian s hsI) j
      have hdiff_lt : |(hA.hermitian s₀ hs₀).eigenvalues i - (hA.hermitian s hsI).eigenvalues j| <
          Δ_m / 4 := lt_of_le_of_lt hi (by rwa [norm_sub_rev])
      by_cases hi0 : (hA.hermitian s₀ hs₀).eigenvalues i = ω₀ s₀
      · rw [hi0] at hdiff_lt
        have hnear : |(hA.hermitian s hsI).eigenvalues j - ω₀ s| < Δ s := by
          have htri : |(hA.hermitian s hsI).eigenvalues j - ω₀ s| ≤
              |(hA.hermitian s hsI).eigenvalues j - ω₀ s₀| + |ω₀ s₀ - ω₀ s| := by
            simpa [sub_add_sub_cancel] using abs_add_le
              ((hA.hermitian s hsI).eigenvalues j - ω₀ s₀) (ω₀ s₀ - ω₀ s)
          rw [abs_sub_comm (ω₀ s₀) (ω₀ s), abs_sub_comm _ (ω₀ s₀)] at htri
          linarith [hA.Δ_ge s hsI]
        exact absurd (hA.gap_isolated s hsI j hnear) hj
      · have hiso : Δ s₀ ≤ |(hA.hermitian s₀ hs₀).eigenvalues i - ω₀ s₀| := by
          by_contra hlt
          push Not at hlt
          exact hi0 (hA.gap_isolated s₀ hs₀ i hlt)
        have htri : |(hA.hermitian s₀ hs₀).eigenvalues i - ω₀ s₀| ≤
            |(hA.hermitian s₀ hs₀).eigenvalues i - (hA.hermitian s hsI).eigenvalues j| +
            |(hA.hermitian s hsI).eigenvalues j - ω₀ s₀| := by
          simpa [sub_add_sub_cancel] using abs_add_le
            ((hA.hermitian s₀ hs₀).eigenvalues i - (hA.hermitian s hsI).eigenvalues j)
            ((hA.hermitian s hsI).eigenvalues j - ω₀ s₀)
        linarith

/-- Continuity of `(s, θ) ↦ matResolvent (H s) (circleMap c r θ)` on `[a, b] × [0, 2π]` when
`z I - H s` is invertible throughout. -/
private theorem continuousOn_matResolvent_circleMap
    {H : ℝ → Matrix ι ι ℂ} {a b : ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hH_cont : ContinuousOn H (Set.Icc a b))
    (hunit : ∀ s ∈ Set.Icc a b, ∀ z ∈ Metric.sphere c r,
      IsUnit (z • (1 : Matrix ι ι ℂ) - H s)) :
    ContinuousOn (fun p : ℝ × ℝ => matResolvent (H p.1) (circleMap c r p.2))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  intro p hp
  have hz_mem : circleMap c r p.2 ∈ Metric.sphere c r := circleMap_mem_sphere c hr.le p.2
  obtain ⟨u, hu⟩ := hunit p.1 hp.1 (circleMap c r p.2) hz_mem
  have hinv_cont : ContinuousAt Ring.inverse (circleMap c r p.2 • (1 : Matrix ι ι ℂ) - H p.1) := by
    rw [← hu]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) u).continuousAt
  have harg_cont : ContinuousWithinAt
      (fun q : ℝ × ℝ => circleMap c r q.2 • (1 : Matrix ι ι ℂ) - H q.1)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) p := by
    have h1 : ContinuousWithinAt (fun q : ℝ × ℝ => circleMap c r q.2 • (1 : Matrix ι ι ℂ))
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) p :=
      (((continuous_circleMap c r).comp continuous_snd).smul continuous_const).continuousWithinAt
    have h2 : ContinuousWithinAt (fun q : ℝ × ℝ => H q.1)
        (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) p :=
      (hH_cont p.1 hp.1).comp continuousWithinAt_fst (fun q hq => hq.1)
    exact h1.sub h2
  exact hinv_cont.comp_continuousWithinAt
    (f := fun q : ℝ × ℝ => circleMap c r q.2 • (1 : Matrix ι ι ℂ) - H q.1) harg_cont

/-- `SpectralAssumptions` implies `P` is twice differentiable on `[0, 1]`, with explicit Riesz
contour-integral formulas for `P'(s₀)` and `P''(s₀)` at every `s₀ ∈ [0, 1]`. -/
theorem SpectralAssumptions.projector_hasDerivWithinAt_riesz
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt hA.projector
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C((ω₀ s₀ : ℂ), Δ s₀ / 2),
          matResolvent (H s₀) z * pathDeriv H s₀ * matResolvent (H s₀) z)
      (Set.Icc (0 : ℝ) 1) s₀ ∧
    HasDerivWithinAt (pathDeriv hA.projector)
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C((ω₀ s₀ : ℂ), Δ s₀ / 2),
          ((2 : ℂ) • (matResolvent (H s₀) z * pathDeriv H s₀ * matResolvent (H s₀) z *
            pathDeriv H s₀ * matResolvent (H s₀) z) +
          matResolvent (H s₀) z * pathDeriv₂ H s₀ * matResolvent (H s₀) z))
      (Set.Icc (0 : ℝ) 1) s₀ := by
  have hIcc_ud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hH_c2 := hA.contDiff_H
  have hH_diff1 : DifferentiableOn ℝ H (Set.Icc (0 : ℝ) 1) :=
    hH_c2.differentiableOn (by norm_num)
  have hH'_c1 : ContDiffOn ℝ 1 (pathDeriv H) (Set.Icc (0 : ℝ) 1) :=
    hH_c2.derivWithin hIcc_ud (m := 1) (by norm_num)
  have hH'_cont : ContinuousOn (pathDeriv H) (Set.Icc (0 : ℝ) 1) := hH'_c1.continuousOn
  have hH'_diff : DifferentiableOn ℝ (pathDeriv H) (Set.Icc (0 : ℝ) 1) :=
    hH'_c1.differentiableOn (by norm_num)
  have hH''_cont : ContinuousOn (pathDeriv₂ H) (Set.Icc (0 : ℝ) 1) :=
    (hH'_c1.derivWithin hIcc_ud (m := 0) (by norm_num)).continuousOn
  obtain ⟨δ, hδ_pos, hunit_ab, hriesz_ab⟩ := exists_local_riesz_nbhd hA hs₀
  let a : ℝ := max 0 (s₀ - δ)
  let b : ℝ := min 1 (s₀ + δ)
  have hab_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun s hs =>
    ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩
  have hs₀_ab : s₀ ∈ Set.Icc a b := ⟨max_le hs₀.1 (by linarith), le_min hs₀.2 (by linarith)⟩
  let c : ℂ := (ω₀ s₀ : ℂ)
  let r : ℝ := Δ s₀ / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [hA.Δ_pos hs₀]
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hR_cont : ContinuousOn (fun p : ℝ × ℝ => matResolvent (H p.1) (circleMap c r p.2)) K :=
    continuousOn_matResolvent_circleMap hr_pos (hH_c2.continuousOn.mono hab_sub) hunit_ab
  have hcm_deriv_cont : Continuous (fun θ : ℝ => deriv (circleMap c r) θ) := by
    have h : (fun θ : ℝ => deriv (circleMap c r) θ) = fun θ => circleMap 0 r θ * Complex.I := by
      ext θ; exact deriv_circleMap c r θ
    rw [h]
    exact (continuous_circleMap 0 r).mul continuous_const
  let w : ℝ → ℂ := fun θ => deriv (circleMap c r) θ
  have hw_cont : ContinuousOn (fun p : ℝ × ℝ => w p.2) K :=
    (hcm_deriv_cont.comp continuous_snd).continuousOn
  have hH'_K : ContinuousOn (fun p : ℝ × ℝ => pathDeriv H p.1) K :=
    (hH'_cont.mono hab_sub).comp continuousOn_fst (fun p hp => hp.1)
  have hH''_K : ContinuousOn (fun p : ℝ × ℝ => pathDeriv₂ H p.1) K :=
    (hH''_cont.mono hab_sub).comp continuousOn_fst (fun p hp => hp.1)
  let F₀ : ℝ → ℝ → Matrix ι ι ℂ := fun s θ => w θ • matResolvent (H s) (circleMap c r θ)
  let F₁ : ℝ → ℝ → Matrix ι ι ℂ := fun s θ =>
    w θ • (matResolvent (H s) (circleMap c r θ) * pathDeriv H s *
      matResolvent (H s) (circleMap c r θ))
  let F₂ : ℝ → ℝ → Matrix ι ι ℂ := fun s θ =>
    w θ • ((2 : ℂ) • (matResolvent (H s) (circleMap c r θ) * pathDeriv H s *
      matResolvent (H s) (circleMap c r θ) * pathDeriv H s *
      matResolvent (H s) (circleMap c r θ)) +
      matResolvent (H s) (circleMap c r θ) * pathDeriv₂ H s *
      matResolvent (H s) (circleMap c r θ))
  have hF₀_cont : ContinuousOn (fun p : ℝ × ℝ => F₀ p.1 p.2) K := hw_cont.smul hR_cont
  have hF₁_cont : ContinuousOn (fun p : ℝ × ℝ => F₁ p.1 p.2) K :=
    hw_cont.smul ((hR_cont.mul hH'_K).mul hR_cont)
  have hF₂_cont : ContinuousOn (fun p : ℝ × ℝ => F₂ p.1 p.2) K := by
    refine hw_cont.smul (ContinuousOn.add ?_ ?_)
    · exact ((((hR_cont.mul hH'_K).mul hR_cont).mul hH'_K).mul hR_cont).const_smul (2 : ℂ)
    · exact (hR_cont.mul hH''_K).mul hR_cont
  have h0_2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let k : ℂ := (2 * Real.pi * Complex.I : ℂ)⁻¹
  have hderiv1_ab : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt (fun t => k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₀ t θ)
        (k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₁ s θ) (Set.Icc a b) s := by
    intro s hs
    have h := hasDerivWithinAt_intervalIntegral_of_continuousOn h0_2pi hF₀_cont hF₁_cont ?_ hs
    · exact h.const_smul k
    · intro θ _ t ht
      have hH_t : HasDerivWithinAt H (pathDeriv H t) (Set.Icc a b) t :=
        ((hH_diff1 t (hab_sub ht)).hasDerivWithinAt).mono hab_sub
      have hunit_t := hunit_ab t ht (circleMap c r θ) (circleMap_mem_sphere c hr_pos.le θ)
      exact (hasDerivWithinAt_matResolvent hH_t hunit_t).const_smul (w θ)
  have hderiv2_ab : HasDerivWithinAt (fun t => k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₁ t θ)
      (k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₂ s₀ θ) (Set.Icc a b) s₀ := by
    have h := hasDerivWithinAt_intervalIntegral_of_continuousOn h0_2pi hF₁_cont hF₂_cont ?_ hs₀_ab
    · exact h.const_smul k
    · intro θ _ t ht
      have hH_t : HasDerivWithinAt H (pathDeriv H t) (Set.Icc a b) t :=
        ((hH_diff1 t (hab_sub ht)).hasDerivWithinAt).mono hab_sub
      have hH'_t : HasDerivWithinAt (pathDeriv H) (pathDeriv₂ H t) (Set.Icc a b) t :=
        ((hH'_diff t (hab_sub ht)).hasDerivWithinAt).mono hab_sub
      have hunit_t := hunit_ab t ht (circleMap c r θ) (circleMap_mem_sphere c hr_pos.le θ)
      exact (hasDerivWithinAt_matResolvent_deriv hH_t hH'_t hunit_t).const_smul (w θ)
  -- For any s ∈ (s₀ - δ, s₀ + δ) ∩ [0, 1], [a, b] ∈ 𝓝[[0, 1]] s
  have hnhds_Ioo : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ) ∩ Set.Icc (0 : ℝ) 1,
      Set.Icc a b ∈ 𝓝[Set.Icc (0 : ℝ) 1] s := by
    intro s hs
    have hopen : Set.Ioo (s₀ - δ) (s₀ + δ) ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs.1
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioo (s₀ - δ) (s₀ + δ), isOpen_Ioo, hs.1, ?_⟩
    intro t ht
    exact ⟨max_le ht.2.1 ht.1.1.le, le_min ht.2.2 ht.1.2.le⟩
  have hs₀_Ioo : s₀ ∈ Set.Ioo (s₀ - δ) (s₀ + δ) ∩ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨by linarith, by linarith⟩, hs₀⟩
  -- Transfer first derivative from [a, b] to [0, 1] for all s ∈ (s₀ - δ, s₀ + δ) ∩ [0, 1]
  have hP_deriv_local : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ) ∩ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt hA.projector (k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₁ s θ)
        (Set.Icc (0 : ℝ) 1) s := by
    intro s hs
    have hs_ab : s ∈ Set.Icc a b := ⟨max_le hs.2.1 hs.1.1.le, le_min hs.2.2 hs.1.2.le⟩
    have hd_ab := hderiv1_ab s hs_ab
    have hd_Icc : HasDerivWithinAt (fun t => k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₀ t θ)
        (k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₁ s θ) (Set.Icc (0 : ℝ) 1) s :=
      hd_ab.mono_of_mem_nhdsWithin (hnhds_Ioo s hs)
    have heq_ev : hA.projector =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] s]
        fun t => k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₀ t θ := by
      filter_upwards [hnhds_Ioo s hs] with t ht
      exact hriesz_ab t ht
    exact hd_Icc.congr_of_eventuallyEq heq_ev (hriesz_ab s hs_ab)
  have hP_deriv_s₀ := hP_deriv_local s₀ hs₀_Ioo
  have hP'_eq_local : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ) ∩ Set.Icc (0 : ℝ) 1,
      pathDeriv hA.projector s = k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₁ s θ := by
    intro s hs
    exact (hP_deriv_local s hs).derivWithin (hIcc_ud s hs.2)
  have hP'_deriv_s₀ : HasDerivWithinAt (pathDeriv hA.projector)
      (k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₂ s₀ θ) (Set.Icc (0 : ℝ) 1) s₀ := by
    have hd2_Icc : HasDerivWithinAt (fun t => k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₁ t θ)
        (k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₂ s₀ θ) (Set.Icc (0 : ℝ) 1) s₀ :=
      hderiv2_ab.mono_of_mem_nhdsWithin (hnhds_Ioo s₀ hs₀_Ioo)
    have hmem : Set.Ioo (s₀ - δ) (s₀ + δ) ∩ Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Icc (0 : ℝ) 1] s₀ := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Ioo (s₀ - δ) (s₀ + δ), isOpen_Ioo, hs₀_Ioo.1, fun t ht => ht⟩
    have heq_ev : pathDeriv hA.projector =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] s₀]
        fun t => k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₁ t θ := by
      filter_upwards [hmem] with t ht
      exact hP'_eq_local t ht
    exact hd2_Icc.congr_of_eventuallyEq heq_ev (hP'_eq_local s₀ hs₀_Ioo)
  exact ⟨hP_deriv_s₀, hP'_deriv_s₀⟩

/-- `P`, `P'`, and `P''` are differentiable / continuous along `[0, 1]` under
`SpectralAssumptions`. -/
theorem SpectralAssumptions.projector_regularity
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) :
    DifferentiableOn ℝ hA.projector (Set.Icc (0 : ℝ) 1) ∧
    DifferentiableOn ℝ (pathDeriv hA.projector) (Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn hA.projector (Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn (pathDeriv hA.projector) (Set.Icc (0 : ℝ) 1) := by
  have hd1 : DifferentiableOn ℝ hA.projector (Set.Icc (0 : ℝ) 1) := fun s hs =>
    (hA.projector_hasDerivWithinAt_riesz hs).1.differentiableWithinAt
  have hd2 : DifferentiableOn ℝ (pathDeriv hA.projector) (Set.Icc (0 : ℝ) 1) := fun s hs =>
    (hA.projector_hasDerivWithinAt_riesz hs).2.differentiableWithinAt
  exact ⟨hd1, hd2, hd1.continuousOn, hd2.continuousOn⟩

/-- Continuity of `P''` on `[0, 1]` under `SpectralAssumptions`. -/
theorem SpectralAssumptions.projector_second_deriv_continuousOn
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) :
    ContinuousOn (pathDeriv₂ hA.projector) (Set.Icc (0 : ℝ) 1) := by
  have hIcc_ud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hH_c2 := hA.contDiff_H
  have hH'_c1 : ContDiffOn ℝ 1 (pathDeriv H) (Set.Icc (0 : ℝ) 1) :=
    hH_c2.derivWithin hIcc_ud (m := 1) (by norm_num)
  have hH'_cont : ContinuousOn (pathDeriv H) (Set.Icc (0 : ℝ) 1) := hH'_c1.continuousOn
  have hH''_cont : ContinuousOn (pathDeriv₂ H) (Set.Icc (0 : ℝ) 1) :=
    (hH'_c1.derivWithin hIcc_ud (m := 0) (by norm_num)).continuousOn
  intro s₀ hs₀
  obtain ⟨δ, hδ_pos, hunit_ab, hriesz_ab⟩ := exists_local_riesz_nbhd hA hs₀
  let a : ℝ := max 0 (s₀ - δ)
  let b : ℝ := min 1 (s₀ + δ)
  have hab_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun s hs =>
    ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩
  let c : ℂ := (ω₀ s₀ : ℂ)
  let r : ℝ := Δ s₀ / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [hA.Δ_pos hs₀]
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hR_cont : ContinuousOn (fun p : ℝ × ℝ => matResolvent (H p.1) (circleMap c r p.2)) K :=
    continuousOn_matResolvent_circleMap hr_pos (hH_c2.continuousOn.mono hab_sub) hunit_ab
  have hcm_deriv_cont : Continuous (fun θ : ℝ => deriv (circleMap c r) θ) := by
    have h : (fun θ : ℝ => deriv (circleMap c r) θ) = fun θ => circleMap 0 r θ * Complex.I := by
      ext θ; exact deriv_circleMap c r θ
    rw [h]
    exact (continuous_circleMap 0 r).mul continuous_const
  let w : ℝ → ℂ := fun θ => deriv (circleMap c r) θ
  have hw_cont : ContinuousOn (fun p : ℝ × ℝ => w p.2) K :=
    (hcm_deriv_cont.comp continuous_snd).continuousOn
  have hH'_K : ContinuousOn (fun p : ℝ × ℝ => pathDeriv H p.1) K :=
    (hH'_cont.mono hab_sub).comp continuousOn_fst (fun p hp => hp.1)
  have hH''_K : ContinuousOn (fun p : ℝ × ℝ => pathDeriv₂ H p.1) K :=
    (hH''_cont.mono hab_sub).comp continuousOn_fst (fun p hp => hp.1)
  let F₀ : ℝ → ℝ → Matrix ι ι ℂ := fun s θ => w θ • matResolvent (H s) (circleMap c r θ)
  let F₁ : ℝ → ℝ → Matrix ι ι ℂ := fun s θ =>
    w θ • (matResolvent (H s) (circleMap c r θ) * pathDeriv H s *
      matResolvent (H s) (circleMap c r θ))
  let F₂ : ℝ → ℝ → Matrix ι ι ℂ := fun s θ =>
    w θ • ((2 : ℂ) • (matResolvent (H s) (circleMap c r θ) * pathDeriv H s *
      matResolvent (H s) (circleMap c r θ) * pathDeriv H s *
      matResolvent (H s) (circleMap c r θ)) +
      matResolvent (H s) (circleMap c r θ) * pathDeriv₂ H s *
      matResolvent (H s) (circleMap c r θ))
  have hF₀_cont : ContinuousOn (fun p : ℝ × ℝ => F₀ p.1 p.2) K := hw_cont.smul hR_cont
  have hF₁_cont : ContinuousOn (fun p : ℝ × ℝ => F₁ p.1 p.2) K :=
    hw_cont.smul ((hR_cont.mul hH'_K).mul hR_cont)
  have hF₂_cont : ContinuousOn (fun p : ℝ × ℝ => F₂ p.1 p.2) K := by
    refine hw_cont.smul (ContinuousOn.add ?_ ?_)
    · exact ((((hR_cont.mul hH'_K).mul hR_cont).mul hH'_K).mul hR_cont).const_smul (2 : ℂ)
    · exact (hR_cont.mul hH''_K).mul hR_cont
  have h0_2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let k : ℂ := (2 * Real.pi * Complex.I : ℂ)⁻¹
  have hH_diff1 : DifferentiableOn ℝ H (Set.Icc (0 : ℝ) 1) :=
    hH_c2.differentiableOn (by norm_num)
  have hH'_diff : DifferentiableOn ℝ (pathDeriv H) (Set.Icc (0 : ℝ) 1) :=
    hH'_c1.differentiableOn (by norm_num)
  have hnhds_Ioo : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ) ∩ Set.Icc (0 : ℝ) 1,
      Set.Icc a b ∈ 𝓝[Set.Icc (0 : ℝ) 1] s := by
    intro s hs
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioo (s₀ - δ) (s₀ + δ), isOpen_Ioo, hs.1, ?_⟩
    intro t ht
    exact ⟨max_le ht.2.1 ht.1.1.le, le_min ht.2.2 ht.1.2.le⟩
  have hP'_eq_local : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ) ∩ Set.Icc (0 : ℝ) 1,
      pathDeriv hA.projector s = k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₁ s θ := by
    intro s hs
    have hs_ab : s ∈ Set.Icc a b := ⟨max_le hs.2.1 hs.1.1.le, le_min hs.2.2 hs.1.2.le⟩
    have hd1 : HasDerivWithinAt (fun t => k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₀ t θ)
        (k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₁ s θ) (Set.Icc a b) s := by
      refine (hasDerivWithinAt_intervalIntegral_of_continuousOn h0_2pi hF₀_cont hF₁_cont ?_
        hs_ab).const_smul k
      intro θ _ t ht
      have hH_t : HasDerivWithinAt H (pathDeriv H t) (Set.Icc a b) t :=
        ((hH_diff1 t (hab_sub ht)).hasDerivWithinAt).mono hab_sub
      have hunit_t := hunit_ab t ht (circleMap c r θ) (circleMap_mem_sphere c hr_pos.le θ)
      exact (hasDerivWithinAt_matResolvent hH_t hunit_t).const_smul (w θ)
    have hd1_Icc := hd1.mono_of_mem_nhdsWithin (hnhds_Ioo s hs)
    have heq_ev : hA.projector =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] s]
        fun t => k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₀ t θ := by
      filter_upwards [hnhds_Ioo s hs] with t ht
      exact hriesz_ab t ht
    exact (hd1_Icc.congr_of_eventuallyEq heq_ev (hriesz_ab s hs_ab)).derivWithin (hIcc_ud s hs.2)
  have hP''_eq_local : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ) ∩ Set.Icc (0 : ℝ) 1,
      pathDeriv₂ hA.projector s = k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₂ s θ := by
    intro s hs
    have hs_ab : s ∈ Set.Icc a b := ⟨max_le hs.2.1 hs.1.1.le, le_min hs.2.2 hs.1.2.le⟩
    have hd2 : HasDerivWithinAt (fun t => k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₁ t θ)
        (k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₂ s θ) (Set.Icc a b) s := by
      refine (hasDerivWithinAt_intervalIntegral_of_continuousOn h0_2pi hF₁_cont hF₂_cont ?_
        hs_ab).const_smul k
      intro θ _ t ht
      have hH_t : HasDerivWithinAt H (pathDeriv H t) (Set.Icc a b) t :=
        ((hH_diff1 t (hab_sub ht)).hasDerivWithinAt).mono hab_sub
      have hH'_t : HasDerivWithinAt (pathDeriv H) (pathDeriv₂ H t) (Set.Icc a b) t :=
        ((hH'_diff t (hab_sub ht)).hasDerivWithinAt).mono hab_sub
      have hunit_t := hunit_ab t ht (circleMap c r θ) (circleMap_mem_sphere c hr_pos.le θ)
      exact (hasDerivWithinAt_matResolvent_deriv hH_t hH'_t hunit_t).const_smul (w θ)
    have hd2_Icc := hd2.mono_of_mem_nhdsWithin (hnhds_Ioo s hs)
    have hmem : Set.Ioo (s₀ - δ) (s₀ + δ) ∩ Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Icc (0 : ℝ) 1] s := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Ioo (s₀ - δ) (s₀ + δ), isOpen_Ioo, hs.1, fun t ht => ht⟩
    have heq_ev : pathDeriv hA.projector =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] s]
        fun t => k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₁ t θ := by
      filter_upwards [hmem] with t ht
      exact hP'_eq_local t ht
    exact (hd2_Icc.congr_of_eventuallyEq heq_ev (hP'_eq_local s hs)).derivWithin (hIcc_ud s hs.2)
  -- Show s ↦ k • ∫ θ in 0..2π, F₂ s θ is continuous at s₀ within [0, 1]
  have hs₀_Ioo : s₀ ∈ Set.Ioo (s₀ - δ) (s₀ + δ) ∩ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨by linarith, by linarith⟩, hs₀⟩
  have hcont_F2_int : ContinuousWithinAt (fun s => k • ∫ θ in (0 : ℝ)..2 * Real.pi, F₂ s θ)
      (Set.Icc (0 : ℝ) 1) s₀ := by
    have hcont_ab : ContinuousWithinAt (fun s => ∫ θ in (0 : ℝ)..2 * Real.pi, F₂ s θ)
        (Set.Icc a b) s₀ := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have huc := hcomp.uniformContinuousOn_of_continuous hF₂_cont
      rw [Metric.uniformContinuousOn_iff] at huc
      have hL : (0 : ℝ) < 2 * Real.pi + 1 := by positivity
      obtain ⟨η, hη_pos, hη⟩ := huc (ε / (2 * Real.pi + 1)) (div_pos hε hL)
      refine ⟨η, hη_pos, fun s hs hdist => ?_⟩
      have hs₀_ab : s₀ ∈ Set.Icc a b := ⟨max_le hs₀.1 (by linarith), le_min hs₀.2 (by linarith)⟩
      have hint_s : IntervalIntegrable (F₂ s) volume 0 (2 * Real.pi) :=
        (hF₂_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ => ⟨hs, by rwa [Set.uIcc_of_le h0_2pi] at hθ⟩)).intervalIntegrable
      have hint_s₀ : IntervalIntegrable (F₂ s₀) volume 0 (2 * Real.pi) :=
        (hF₂_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ => ⟨hs₀_ab, by rwa [Set.uIcc_of_le h0_2pi] at hθ⟩)).intervalIntegrable
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_s hint_s₀]
      have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
          ‖F₂ s θ - F₂ s₀ θ‖ ≤ ε / (2 * Real.pi + 1) := by
        intro θ hθ
        have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
          Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le h0_2pi] at hθ)
        have hd : dist (s, θ) (s₀, θ) < η := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
        have hlt := hη (s, θ) ⟨hs, hθ_mem⟩ (s₀, θ) ⟨hs₀_ab, hθ_mem⟩ hd
        rw [dist_eq_norm] at hlt
        exact hlt.le
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have habs : |2 * Real.pi - 0| = 2 * Real.pi := by
        rw [sub_zero, abs_of_nonneg h0_2pi]
      rw [habs] at hle
      calc
        ‖∫ θ in (0 : ℝ)..2 * Real.pi, (F₂ s θ - F₂ s₀ θ)‖
            ≤ ε / (2 * Real.pi + 1) * (2 * Real.pi) := hle
        _ < ε / (2 * Real.pi + 1) * (2 * Real.pi + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε hL)
        _ = ε := div_mul_cancel₀ ε hL.ne'
    exact (hcont_ab.const_smul k).mono_of_mem_nhdsWithin (hnhds_Ioo s₀ hs₀_Ioo)
  have hmem : Set.Ioo (s₀ - δ) (s₀ + δ) ∩ Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Icc (0 : ℝ) 1] s₀ := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Ioo (s₀ - δ) (s₀ + δ), isOpen_Ioo, hs₀_Ioo.1, fun t ht => ht⟩
  refine hcont_F2_int.congr_of_eventuallyEq ?_ (hP''_eq_local s₀ hs₀_Ioo)
  filter_upwards [hmem] with t ht
  exact hP''_eq_local t ht

/-- **Lemma 3** (`\label{lemma:projectorDerivativeBounds}`, `main.tex:205-211` and Appendix A,
`main.tex:456-481`): under the technical assumptions on the spectrum,
1. `‖P'(s)‖ ≤ 2 ‖H'(s)‖ / Δ(s)`, and
2. `‖P''(s)‖ ≤ 8 ‖H'(s)‖² / Δ(s)² + 2 ‖H''(s)‖ / Δ(s)`. -/
theorem lemma_projectorDerivativeBounds {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖pathDeriv hA.projector s‖ ≤ 2 * ‖pathDeriv H s‖ / Δ s ∧
    ‖pathDeriv₂ hA.projector s‖ ≤
      8 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 + 2 * ‖pathDeriv₂ H s‖ / Δ s := by
  have hIcc_ud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  obtain ⟨hd1, hd2⟩ := hA.projector_hasDerivWithinAt_riesz hs
  have hP'_eq : pathDeriv hA.projector s =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C((ω₀ s : ℂ), Δ s / 2),
          matResolvent (H s) z * pathDeriv H s * matResolvent (H s) z :=
    hd1.derivWithin (hIcc_ud s hs)
  have hP''_eq : pathDeriv₂ hA.projector s =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C((ω₀ s : ℂ), Δ s / 2),
          ((2 : ℂ) • (matResolvent (H s) z * pathDeriv H s * matResolvent (H s) z *
            pathDeriv H s * matResolvent (H s) z) +
          matResolvent (H s) z * pathDeriv₂ H s * matResolvent (H s) z) :=
    hd2.derivWithin (hIcc_ud s hs)
  have hΔ : 0 < Δ s := hA.Δ_pos hs
  have hr : 0 < Δ s / 2 := by linarith
  -- Resolvent bound ‖R_H(z)‖ ≤ 2 / Δ(s) everywhere on the circle C(ω₀(s), Δ(s)/2)
  have hR_bound : ∀ z ∈ Metric.sphere (ω₀ s : ℂ) (Δ s / 2),
      ‖matResolvent (H s) z‖ ≤ 2 / Δ s := by
    intro z hz
    have hzr : ‖z - (ω₀ s : ℂ)‖ = Δ s / 2 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hdist : ∀ i, Δ s / 2 ≤ ‖z - ((hA.hermitian s hs).eigenvalues i : ℂ)‖ := by
      intro i
      by_cases hi : (hA.hermitian s hs).eigenvalues i = ω₀ s
      · rw [hi, hzr]
      · have hiso : Δ s ≤ |(hA.hermitian s hs).eigenvalues i - ω₀ s| := by
          by_contra hlt; push Not at hlt
          exact hi (hA.gap_isolated s hs i hlt)
        have htri : ‖((hA.hermitian s hs).eigenvalues i : ℂ) - (ω₀ s : ℂ)‖ ≤
            ‖((hA.hermitian s hs).eigenvalues i : ℂ) - z‖ + ‖z - (ω₀ s : ℂ)‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le
            (((hA.hermitian s hs).eigenvalues i : ℂ) - z) (z - (ω₀ s : ℂ))
        have h1 : ‖((hA.hermitian s hs).eigenvalues i : ℂ) - (ω₀ s : ℂ)‖ =
            |(hA.hermitian s hs).eigenvalues i - ω₀ s| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [h1, norm_sub_rev] at htri
        linarith
    have hb := norm_matResolvent_le (hA.hermitian s hs) hr hdist
    have hinv : (Δ s / 2)⁻¹ = 2 / Δ s := by field_simp
    rwa [hinv] at hb
  have h2piI_norm : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  constructor
  · rw [hP'_eq, norm_smul, h2piI_norm]
    have hint_le : ‖∮ z in C((ω₀ s : ℂ), Δ s / 2),
        matResolvent (H s) z * pathDeriv H s * matResolvent (H s) z‖ ≤
        2 * Real.pi * (Δ s / 2) * ((2 / Δ s) ^ 2 * ‖pathDeriv H s‖) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hr.le ?_
      intro z hz
      have hRz := hR_bound z hz
      calc
        ‖matResolvent (H s) z * pathDeriv H s * matResolvent (H s) z‖
            ≤ ‖matResolvent (H s) z * pathDeriv H s‖ * ‖matResolvent (H s) z‖ := norm_mul_le _ _
        _ ≤ (‖matResolvent (H s) z‖ * ‖pathDeriv H s‖) * ‖matResolvent (H s) z‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ((2 / Δ s) * ‖pathDeriv H s‖) * (2 / Δ s) := by gcongr
        _ = (2 / Δ s) ^ 2 * ‖pathDeriv H s‖ := by ring
    calc
      (2 * Real.pi)⁻¹ * ‖∮ z in C((ω₀ s : ℂ), Δ s / 2),
          matResolvent (H s) z * pathDeriv H s * matResolvent (H s) z‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (Δ s / 2) * ((2 / Δ s) ^ 2 * ‖pathDeriv H s‖)) := by
            gcongr
      _ = 2 * ‖pathDeriv H s‖ / Δ s := by
            have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
            have hΔne : Δ s ≠ 0 := hΔ.ne'
            field_simp [hpi, hΔne]
  · rw [hP''_eq, norm_smul, h2piI_norm]
    let M₂ : ℝ := 2 * (2 / Δ s) ^ 3 * ‖pathDeriv H s‖ ^ 2 + (2 / Δ s) ^ 2 * ‖pathDeriv₂ H s‖
    have hint_le : ‖∮ z in C((ω₀ s : ℂ), Δ s / 2),
        ((2 : ℂ) • (matResolvent (H s) z * pathDeriv H s * matResolvent (H s) z *
          pathDeriv H s * matResolvent (H s) z) +
        matResolvent (H s) z * pathDeriv₂ H s * matResolvent (H s) z)‖ ≤
        2 * Real.pi * (Δ s / 2) * M₂ := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hr.le ?_
      intro z hz
      have hRz := hR_bound z hz
      have hterm1 : ‖(2 : ℂ) • (matResolvent (H s) z * pathDeriv H s * matResolvent (H s) z *
          pathDeriv H s * matResolvent (H s) z)‖ ≤ 2 * (2 / Δ s) ^ 3 * ‖pathDeriv H s‖ ^ 2 := by
        rw [norm_smul]
        have h2c : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2c]
        have hm : ‖matResolvent (H s) z * pathDeriv H s * matResolvent (H s) z *
            pathDeriv H s * matResolvent (H s) z‖ ≤ (2 / Δ s) ^ 3 * ‖pathDeriv H s‖ ^ 2 := by
          calc
            ‖matResolvent (H s) z * pathDeriv H s * matResolvent (H s) z *
                pathDeriv H s * matResolvent (H s) z‖
                ≤ ‖matResolvent (H s) z * pathDeriv H s * matResolvent (H s) z *
                    pathDeriv H s‖ * ‖matResolvent (H s) z‖ := norm_mul_le _ _
            _ ≤ (‖matResolvent (H s) z * pathDeriv H s * matResolvent (H s) z‖ *
                  ‖pathDeriv H s‖) * ‖matResolvent (H s) z‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
            _ ≤ ((‖matResolvent (H s) z * pathDeriv H s‖ * ‖matResolvent (H s) z‖) *
                  ‖pathDeriv H s‖) * ‖matResolvent (H s) z‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
            _ ≤ (((‖matResolvent (H s) z‖ * ‖pathDeriv H s‖) * ‖matResolvent (H s) z‖) *
                  ‖pathDeriv H s‖) * ‖matResolvent (H s) z‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _))
                  (norm_nonneg _)
            _ ≤ ((((2 / Δ s) * ‖pathDeriv H s‖) * (2 / Δ s)) * ‖pathDeriv H s‖) * (2 / Δ s) := by
                gcongr
            _ = (2 / Δ s) ^ 3 * ‖pathDeriv H s‖ ^ 2 := by ring
        nlinarith
      have hterm2 : ‖matResolvent (H s) z * pathDeriv₂ H s * matResolvent (H s) z‖ ≤
          (2 / Δ s) ^ 2 * ‖pathDeriv₂ H s‖ := by
        calc
          ‖matResolvent (H s) z * pathDeriv₂ H s * matResolvent (H s) z‖
              ≤ ‖matResolvent (H s) z * pathDeriv₂ H s‖ * ‖matResolvent (H s) z‖ := norm_mul_le _ _
          _ ≤ (‖matResolvent (H s) z‖ * ‖pathDeriv₂ H s‖) * ‖matResolvent (H s) z‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ ((2 / Δ s) * ‖pathDeriv₂ H s‖) * (2 / Δ s) := by gcongr
          _ = (2 / Δ s) ^ 2 * ‖pathDeriv₂ H s‖ := by ring
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    calc
      (2 * Real.pi)⁻¹ * ‖∮ z in C((ω₀ s : ℂ), Δ s / 2),
          ((2 : ℂ) • (matResolvent (H s) z * pathDeriv H s * matResolvent (H s) z *
            pathDeriv H s * matResolvent (H s) z) +
          matResolvent (H s) z * pathDeriv₂ H s * matResolvent (H s) z)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (Δ s / 2) * M₂) := by gcongr
      _ = 8 * ‖pathDeriv H s‖ ^ 2 / Δ s ^ 2 + 2 * ‖pathDeriv₂ H s‖ / Δ s := by
            dsimp [M₂]
            have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
            have hΔne : Δ s ≠ 0 := hΔ.ne'
            field_simp [hpi, hΔne]
            ring

/-- Sharp first-derivative bound `‖P'(s)‖ ≤ ‖H'(s)‖ / Δ(s)` (improving Lemma 3(1) by a factor
of `2`), proved via the reduced resolvent `S = Q (H - ω₀ I)⁻¹ Q`. -/
theorem SpectralAssumptions.projector_deriv_norm_le_sharp
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖pathDeriv hA.projector s‖ ≤ ‖pathDeriv H s‖ / Δ s := by
  have hIcc_ud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hΔ : 0 < Δ s := hA.Δ_pos hs
  have hH_s : (H s).IsHermitian := hA.hermitian s hs
  let P := hA.projector s
  let Q := hA.complProjector s
  have hP_proj : IsOrthogonalProjector P := hA.isOrthogonalProjector hs
  have hQ_proj : IsOrthogonalProjector Q := hA.isOrthogonalProjector_compl hs
  have hP_def : P = eigenprojector (H s) hH_s (ω₀ s) := hA.projector_of_mem hs
  have hQ_def : Q = eigenprojectorCompl (H s) hH_s (ω₀ s) := by
    rw [show Q = 1 - P from hA.complProjector_eq_one_sub s, hP_def,
      eigenprojectorCompl_eq_one_sub]
  have hP_diff : DifferentiableOn ℝ hA.projector (Set.Icc (0 : ℝ) 1) :=
    hA.projector_regularity.1
  have hH_diff : DifferentiableOn ℝ H (Set.Icc (0 : ℝ) 1) :=
    hA.contDiff_H.differentiableOn (by norm_num)
  have hcomm : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t * hA.projector t = hA.projector t * H t := by
    intro t ht
    rw [hA.projector_of_mem ht, mul_eigenprojector, eigenprojector_mul]
  have hd_lhs : HasDerivWithinAt (fun t => H t * hA.projector t)
      (pathDeriv H s * P + H s * pathDeriv hA.projector s) (Set.Icc (0 : ℝ) 1) s :=
    (hH_diff s hs).hasDerivWithinAt.mul (hP_diff s hs).hasDerivWithinAt
  have hd_rhs : HasDerivWithinAt (fun t => hA.projector t * H t)
      (pathDeriv hA.projector s * H s + P * pathDeriv H s) (Set.Icc (0 : ℝ) 1) s :=
    (hP_diff s hs).hasDerivWithinAt.mul (hH_diff s hs).hasDerivWithinAt
  have hd_eq : pathDeriv H s * P + H s * pathDeriv hA.projector s =
      pathDeriv hA.projector s * H s + P * pathDeriv H s :=
    ((hd_lhs.congr (fun t ht => (hcomm t ht).symm) (hcomm s hs).symm).derivWithin
      (hIcc_ud s hs)).symm.trans (hd_rhs.derivWithin (hIcc_ud s hs))
  -- Also P' is Hermitian (since P(t) is Hermitian on [0, 1]) and P' = P' P + P P'
  have hP_idem : ∀ t ∈ Set.Icc (0 : ℝ) 1, hA.projector t * hA.projector t = hA.projector t :=
    fun t ht => (hA.isOrthogonalProjector ht).mul_self
  have hPP'P : P * pathDeriv hA.projector s * P = 0 :=
    projector_mul_deriv_mul_projector hP_idem hs (hP_diff s hs)
  have hQP'Q : Q * pathDeriv hA.projector s * Q = 0 := by
    rw [show Q = 1 - hA.projector s from hA.complProjector_eq_one_sub s]
    exact complProjector_mul_deriv_mul_complProjector hP_idem hs (hP_diff s hs)
  have hP'_split : pathDeriv hA.projector s =
      Q * pathDeriv hA.projector s * P + P * pathDeriv hA.projector s * Q := by
    have hPQ : P + Q = 1 := hA.projector_add_complProjector s
    calc
      pathDeriv hA.projector s = (P + Q) * pathDeriv hA.projector s * (P + Q) := by
        rw [hPQ, one_mul, mul_one]
      _ = P * pathDeriv hA.projector s * P + P * pathDeriv hA.projector s * Q +
          Q * pathDeriv hA.projector s * P + Q * pathDeriv hA.projector s * Q := by
        simp only [add_mul, mul_add]
        abel
      _ = Q * pathDeriv hA.projector s * P + P * pathDeriv hA.projector s * Q := by
        rw [hPP'P, hQP'Q]; abel
  -- Construct the reduced resolvent S = U * diag(if λᵢ = ω₀ then 0 else (λᵢ - ω₀)⁻¹) * Uᴴ
  let U : Matrix ι ι ℂ := hH_s.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hH_s.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hU)
  let S : Matrix ι ι ℂ := U *
    diagonal (fun i => if hH_s.eigenvalues i = ω₀ s then (0 : ℂ) else
      ((hH_s.eigenvalues i : ℂ) - (ω₀ s : ℂ))⁻¹) * Uᴴ
  have hS_herm : S.IsHermitian := by
    change (U * Matrix.diagonal _ * Uᴴ)ᴴ = U * Matrix.diagonal _ * Uᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2
    rw [Matrix.diagonal_conjTranspose]
    congr 1; ext i
    by_cases hi : hH_s.eigenvalues i = ω₀ s <;> simp [hi]
  have hS_norm : ‖S‖ ≤ (Δ s)⁻¹ := by
    rw [l2_opNorm_conj_unitary U hU, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hΔ.le)]
    intro i
    by_cases hi : hH_s.eigenvalues i = ω₀ s
    · simp [hi, inv_nonneg.mpr hΔ.le]
    · simp only [hi, ↓reduceIte, norm_inv]
      have hiso : Δ s ≤ |(hH_s.eigenvalues i) - ω₀ s| := by
        by_contra hlt; push Not at hlt
        exact hi (hA.gap_isolated s hs i hlt)
      have hnorm : ‖(hH_s.eigenvalues i : ℂ) - (ω₀ s : ℂ)‖ = |hH_s.eigenvalues i - ω₀ s| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm]
      exact inv_anti₀ hΔ hiso
  have hS_mul_H : S * (H s - (ω₀ s : ℂ) • (1 : Matrix ι ι ℂ)) = Q := by
    have hH_sub : H s - (ω₀ s : ℂ) • (1 : Matrix ι ι ℂ) =
        U * Matrix.diagonal (fun i => (hH_s.eigenvalues i : ℂ) - (ω₀ s : ℂ)) * Uᴴ := by
      have h := z_smul_one_sub_hermitian_eq hH_s (ω₀ s : ℂ)
      calc
        H s - (ω₀ s : ℂ) • (1 : Matrix ι ι ℂ) = -((ω₀ s : ℂ) • (1 : Matrix ι ι ℂ) - H s) :=
          (neg_sub _ _).symm
        _ = -(U * Matrix.diagonal (fun i => (ω₀ s : ℂ) - (hH_s.eigenvalues i : ℂ)) * Uᴴ) := by
            rw [h]
        _ = U * (-Matrix.diagonal (fun i => (ω₀ s : ℂ) - (hH_s.eigenvalues i : ℂ))) * Uᴴ := by
            rw [← Matrix.neg_mul, ← Matrix.mul_neg]
        _ = U * Matrix.diagonal (fun i => (hH_s.eigenvalues i : ℂ) - (ω₀ s : ℂ)) * Uᴴ := by
            congr 2; rw [Matrix.diagonal_neg]; apply congrArg Matrix.diagonal; ext i; ring
    rw [hH_sub, hQ_def, eigenprojectorCompl_eq_conj_diagonal]
    change U * Matrix.diagonal _ * Uᴴ * (U * Matrix.diagonal _ * Uᴴ) = U * Matrix.diagonal _ * Uᴴ
    calc
      U * Matrix.diagonal _ * Uᴴ * (U * Matrix.diagonal _ * Uᴴ)
          = U * (Matrix.diagonal _ * Matrix.diagonal _) * Uᴴ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU'U, one_mul]
      _ = U * Matrix.diagonal (fun i => if hH_s.eigenvalues i = ω₀ s then (0 : ℂ) else 1) * Uᴴ := by
            rw [diagonal_mul_diagonal]
            congr 2; apply congrArg Matrix.diagonal; ext i
            by_cases hi : hH_s.eigenvalues i = ω₀ s
            · simp [hi]
            · have hne : (hH_s.eigenvalues i : ℂ) - (ω₀ s : ℂ) ≠ 0 := by
                intro h0; apply hi; exact_mod_cast sub_eq_zero.mp h0
              simp [hi, inv_mul_cancel₀ hne]
  have hS_mul_P : S * P = 0 := by
    rw [hP_def, eigenprojector_eq_conj_diagonal]
    change U * Matrix.diagonal _ * Uᴴ * (U * Matrix.diagonal _ * Uᴴ) = 0
    calc
      U * Matrix.diagonal _ * Uᴴ * (U * Matrix.diagonal _ * Uᴴ)
          = U * (Matrix.diagonal _ * Matrix.diagonal _) * Uᴴ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU'U, one_mul]
      _ = U * (0 : Matrix ι ι ℂ) * Uᴴ := by
            rw [diagonal_mul_diagonal]
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij; by_cases hi : hH_s.eigenvalues i = ω₀ s <;> simp [hi]
            · simp [hij]
      _ = 0 := by simp
  have hQP'P : Q * pathDeriv hA.projector s * P = -(S * pathDeriv H s * P) := by
    have h1 := congrArg (fun M => S * M * P) hd_eq
    simp only [mul_add, add_mul, Matrix.mul_assoc] at h1
    have hHP : H s * P = (ω₀ s : ℂ) • P := by
      rw [hP_def]; exact mul_eigenprojector (H s) hH_s (ω₀ s)
    have hSP : S * P = 0 := hS_mul_P
    have hlhs : S * (H s * (pathDeriv hA.projector s * P)) -
        S * (pathDeriv hA.projector s * (H s * P)) = Q * pathDeriv hA.projector s * P := by
      rw [hHP, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc S (H s), ← Matrix.smul_mul]
      have hsub : S * H s - (ω₀ s : ℂ) • S = Q := by
        simpa [mul_sub, Matrix.mul_smul, mul_one] using hS_mul_H
      calc
        S * H s * (pathDeriv hA.projector s * P) -
            (ω₀ s : ℂ) • S * (pathDeriv hA.projector s * P)
          = (S * H s - (ω₀ s : ℂ) • S) * (pathDeriv hA.projector s * P) := (sub_mul _ _ _).symm
        _ = Q * (pathDeriv hA.projector s * P) := by rw [hsub]
        _ = Q * pathDeriv hA.projector s * P := (Matrix.mul_assoc _ _ _).symm
    have hsub1 : S * (H s * (pathDeriv hA.projector s * P)) -
        S * (pathDeriv hA.projector s * (H s * P)) =
        S * (P * (pathDeriv H s * P)) - S * (pathDeriv H s * P) := by
      rw [hP_proj.mul_self] at h1
      have htmp := congrArg (fun M => M - S * (pathDeriv hA.projector s * (H s * P)) -
        S * (pathDeriv H s * P)) h1
      abel_nf at htmp ⊢
      exact htmp
    rw [hlhs, ← Matrix.mul_assoc S P, hSP, zero_mul, zero_sub, ← Matrix.mul_assoc] at hsub1
    exact hsub1
  have hP'_herm : (pathDeriv hA.projector s).IsHermitian := by
    let adjCLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
      { toFun := fun M => Mᴴ
        map_add' := conjTranspose_add
        map_smul' := fun r M => by
          simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), conjTranspose_smul]
          simp
        cont := continuous_star }
    have hd_adj : HasDerivWithinAt (fun t => adjCLM (hA.projector t))
        (adjCLM (pathDeriv hA.projector s)) (Set.Icc (0 : ℝ) 1) s :=
      adjCLM.hasFDerivAt.comp_hasDerivWithinAt s (hP_diff s hs).hasDerivWithinAt
    have hcongr : ∀ t ∈ Set.Icc (0 : ℝ) 1, adjCLM (hA.projector t) = hA.projector t :=
      fun t ht => (hA.isOrthogonalProjector ht).isHermitian.eq
    have hd_P := (hP_diff s hs).hasDerivWithinAt
    exact ((hd_adj.congr (fun t ht => (hcongr t ht).symm) (hcongr s hs).symm).derivWithin
      (hIcc_ud s hs)).symm.trans (hd_P.derivWithin (hIcc_ud s hs))
  have hH'_herm : (pathDeriv H s).IsHermitian := by
    let adjCLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
      { toFun := fun M => Mᴴ
        map_add' := conjTranspose_add
        map_smul' := fun r M => by
          simp only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), conjTranspose_smul]
          simp
        cont := continuous_star }
    have hd_adj : HasDerivWithinAt (fun t => adjCLM (H t))
        (adjCLM (pathDeriv H s)) (Set.Icc (0 : ℝ) 1) s :=
      adjCLM.hasFDerivAt.comp_hasDerivWithinAt s (hH_diff s hs).hasDerivWithinAt
    have hcongr : ∀ t ∈ Set.Icc (0 : ℝ) 1, adjCLM (H t) = H t := fun t ht => (hA.hermitian t ht).eq
    have hd_H := (hH_diff s hs).hasDerivWithinAt
    exact ((hd_adj.congr (fun t ht => (hcongr t ht).symm) (hcongr s hs).symm).derivWithin
      (hIcc_ud s hs)).symm.trans (hd_H.derivWithin (hIcc_ud s hs))
  have hPP'Q : P * pathDeriv hA.projector s * Q = -(P * pathDeriv H s * S) := by
    have h := congrArg Matrix.conjTranspose hQP'P
    rw [conjTranspose_mul, conjTranspose_mul, hP_proj.isHermitian.eq, hP'_herm.eq,
      hQ_proj.isHermitian.eq, Matrix.mul_assoc, conjTranspose_neg, conjTranspose_mul,
      conjTranspose_mul, hP_proj.isHermitian.eq, hH'_herm.eq, hS_herm.eq, Matrix.mul_assoc] at h
    simpa only [Matrix.mul_assoc] using h
  have hP'_formula : pathDeriv hA.projector s =
      -(S * pathDeriv H s * P) - P * pathDeriv H s * S := by
    rw [hP'_split, hQP'P, hPP'Q, ← sub_eq_add_neg]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hΔ.le) ?_
  intro x
  have hS_Q : Q * S = S := by
    rw [hQ_def, eigenprojectorCompl_eq_conj_diagonal]
    change U * Matrix.diagonal _ * Uᴴ * (U * Matrix.diagonal _ * Uᴴ) = U * Matrix.diagonal _ * Uᴴ
    calc
      U * Matrix.diagonal _ * Uᴴ * (U * Matrix.diagonal _ * Uᴴ)
          = U * (Matrix.diagonal _ * Matrix.diagonal _) * Uᴴ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU'U, one_mul]
      _ = U * Matrix.diagonal _ * Uᴴ := by
            rw [diagonal_mul_diagonal]
            congr 2; apply congrArg Matrix.diagonal; ext i
            by_cases hi : hH_s.eigenvalues i = ω₀ s <;> simp [hi]
  have hSQ : S * Q = S := by
    have h := congrArg Matrix.conjTranspose hS_Q
    rwa [conjTranspose_mul, hS_herm.eq, hQ_proj.isHermitian.eq] at h
  let toCLM := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  let y₁ : EuclideanSpace ℂ ι := toCLM (-(S * pathDeriv H s * P)) x
  let y₂ : EuclideanSpace ℂ ι := toCLM (-(P * pathDeriv H s * S)) x
  have hy_add : toCLM (pathDeriv hA.projector s) x = y₁ + y₂ := by
    rw [hP'_formula, sub_eq_add_neg, map_add]
    rfl
  have horth : @inner ℂ _ _ y₁ y₂ = 0 := by
    have hy1Q : toCLM Q y₁ = y₁ := by
      dsimp only [y₁]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS_Q]
    have hy2P : toCLM P y₂ = y₂ := by
      dsimp only [y₂]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]
      congr 2
      rw [mul_neg]
      congr 1
      rw [← Matrix.mul_assoc P (P * pathDeriv H s) S, ← Matrix.mul_assoc P P (pathDeriv H s),
        hP_proj.mul_self]
    have hinner : @inner ℂ _ _ y₁ y₂ = @inner ℂ _ _ (toCLM Q y₁) (toCLM P y₂) := by
      rw [hy1Q, hy2P]
    rw [hinner]
    have hdot : ∀ u v : EuclideanSpace ℂ ι,
        @inner ℂ _ _ u v = dotProduct (star u.ofLp) v.ofLp := fun u v => by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hdot]
    have hQv : (toCLM Q y₁).ofLp = Q *ᵥ y₁.ofLp := rfl
    have hPv : (toCLM P y₂).ofLp = P *ᵥ y₂.ofLp := rfl
    rw [hQv, hPv, Matrix.star_mulVec, dotProduct_mulVec, vecMul_vecMul, hQ_proj.isHermitian.eq,
      show Q = 1 - P from hA.complProjector_eq_one_sub s, hP_proj.complement_mul]
    simp
  have hpyth : ‖toCLM (pathDeriv hA.projector s) x‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
    rw [hy_add, norm_add_sq (𝕜 := ℂ), horth, map_zero]
    ring
  let xP : EuclideanSpace ℂ ι := toCLM P x
  let xQ : EuclideanSpace ℂ ι := toCLM Q x
  have hx_add : x = xP + xQ := by
    have hPQ : P + Q = 1 := hA.projector_add_complProjector s
    have h1 : toCLM (P + Q) x = x := by rw [hPQ]; simp [toCLM]
    rw [map_add] at h1
    exact h1.symm
  have hx_orth : @inner ℂ _ _ xP xQ = 0 := by
    have hdot : ∀ u v : EuclideanSpace ℂ ι,
        @inner ℂ _ _ u v = dotProduct (star u.ofLp) v.ofLp := fun u v => by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hdot]
    have hPv : xP.ofLp = P *ᵥ x.ofLp := rfl
    have hQv : xQ.ofLp = Q *ᵥ x.ofLp := rfl
    rw [hPv, hQv, Matrix.star_mulVec, dotProduct_mulVec, vecMul_vecMul, hP_proj.isHermitian.eq,
      show Q = 1 - P from hA.complProjector_eq_one_sub s, hP_proj.mul_complement]
    simp
  have hx_pyth : ‖x‖ ^ 2 = ‖xP‖ ^ 2 + ‖xQ‖ ^ 2 := by
    conv_lhs => rw [hx_add]
    rw [norm_add_sq (𝕜 := ℂ), hx_orth, map_zero]
    ring
  have hy1_le : ‖y₁‖ ≤ (‖pathDeriv H s‖ / Δ s) * ‖xP‖ := by
    have hy1_eq : y₁ = toCLM (-(S * pathDeriv H s)) xP := by
      dsimp only [y₁, xP]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, neg_mul]
    rw [hy1_eq]
    have hle := (-(S * pathDeriv H s)).l2_opNorm_mulVec xP
    have h1 : ‖-(S * pathDeriv H s)‖ ≤ ‖pathDeriv H s‖ / Δ s := by
      rw [norm_neg, div_eq_inv_mul]
      exact (norm_mul_le S (pathDeriv H s)).trans
        (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _))
    exact hle.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hy2_le : ‖y₂‖ ≤ (‖pathDeriv H s‖ / Δ s) * ‖xQ‖ := by
    have hy2_eq : y₂ = toCLM (-(P * pathDeriv H s * S)) xQ := by
      dsimp only [y₂, xQ]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]
      congr 2
      rw [neg_mul]
      congr 1
      rw [Matrix.mul_assoc P (pathDeriv H s) S, Matrix.mul_assoc P,
        Matrix.mul_assoc (pathDeriv H s), hSQ]
    rw [hy2_eq]
    have hle := (-(P * pathDeriv H s * S)).l2_opNorm_mulVec xQ
    have h1 : ‖-(P * pathDeriv H s * S)‖ ≤ ‖pathDeriv H s‖ / Δ s := by
      rw [norm_neg, div_eq_mul_inv]
      calc
        ‖P * pathDeriv H s * S‖ ≤ ‖P * pathDeriv H s‖ * ‖S‖ := norm_mul_le _ _
        _ ≤ (‖P‖ * ‖pathDeriv H s‖) * ‖S‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * ‖pathDeriv H s‖) * (Δ s)⁻¹ := by
            gcongr
            exact hP_proj.l2_opNorm_le_one
        _ = ‖pathDeriv H s‖ * (Δ s)⁻¹ := by ring
    exact hle.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hsq_le : ‖toCLM (pathDeriv hA.projector s) x‖ ^ 2 ≤
      (‖pathDeriv H s‖ / Δ s * ‖x‖) ^ 2 := by
    rw [hpyth, mul_pow, hx_pyth, mul_add]
    have h1 : ‖y₁‖ ^ 2 ≤ (‖pathDeriv H s‖ / Δ s) ^ 2 * ‖xP‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hy1_le 2
    have h2 : ‖y₂‖ ^ 2 ≤ (‖pathDeriv H s‖ / Δ s) ^ 2 * ‖xQ‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hy2_le 2
    linarith
  change ‖toCLM (pathDeriv hA.projector s) x‖ ≤ ‖pathDeriv H s‖ / Δ s * ‖x‖
  nlinarith [norm_nonneg (toCLM (pathDeriv hA.projector s) x),
    mul_nonneg (div_nonneg (norm_nonneg (pathDeriv H s)) hΔ.le) (norm_nonneg x)]

end ProjectorRegularityAndBounds

end Papers.arxiv_2406_03972
