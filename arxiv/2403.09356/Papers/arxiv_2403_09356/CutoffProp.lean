module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09356.CutoffStepZero

import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# Section 4 Stage-Zero Cut-off Approximation

Completes the stage-zero cut-off approximation `(V₀, W₀)` starting from `(v^b, 0)`, smoothly
gluing the initial corrugation perturbation to `(v^b, 0)` near `\partial \Omega` where `\psi` is
small while reducing the interior deficit to `\sigma \delta_1`.

## Main declarations

* `Papers.«arxiv-2403.09356».exists_cutoff_stage_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09356`), Section 4, Step 2
(`lines 916–1037`, `\label{z0001}`–`\label{z0005}`).

-/

public section
noncomputable section
namespace Papers.arxiv_2403_09356

open InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

section StageZeroCompletion

private lemma cutoffStageZero_c1_c2 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb V₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {W₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ δ₀ δ₁ lam0 Mb K B₁ B₂ C_pow N_exp : ℝ}
    (hσ_le1 : σ ≤ 1) (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hδ₁_le1 : δ₁ ≤ 1) (hlam0 : 0 < lam0)
    (h_freq : δ₁ ^ (-N_exp) ≤ δ₀ ^ (1 / 2 : ℝ) * lam0) (hMb_pos : 0 < Mb)
    (hB1_nonneg : 0 ≤ B₁) (hB2_nonneg : 0 ≤ B₂) (hMb_le_B2 : Mb ≤ B₂) (hC_pow : 0 < C_pow)
    (h1_le_RN : 1 ≤ C_pow * δ₁ ^ (-N_exp)) (hB1_le : (2 * (Mb + 1 + B₁)) ^ 2 ≤ K)
    (hB2_le : B₂ * C_pow ≤ K)
    (hvb_bnd : ∀ x ∈ Ω, |vb x| ≤ Mb ∧ ‖fderiv ℝ vb x‖ ≤ Mb ∧ ‖iteratedFDeriv ℝ 2 vb x‖ ≤ Mb)
    (hcl_bnd : ∀ x ∈ Ω, |V₀ x - vb x| ≤ σ * δ₁ ∧ ‖W₀ x‖ ≤ σ * δ₁)
    (hnh_zero : ∀ x ∈ Ω, ψ x ≤ (5 / 4 : ℝ) * δ₁ → V₀ =ᶠ[𝓝 x] vb ∧ W₀ =ᶠ[𝓝 x] 0)
    (h_gt_bnds : ∀ x ∈ Ω, (5 / 4 : ℝ) * δ₁ < ψ x →
      ‖fderiv ℝ V₀ x‖ ≤ B₁ ∧ ‖fderiv ℝ W₀ x‖ ≤ B₁ ∧
      ‖iteratedFDeriv ℝ 2 V₀ x‖ ≤ B₂ * (C_pow * δ₁ ^ (-N_exp)) ∧
      ‖iteratedFDeriv ℝ 2 W₀ x‖ ≤ B₂ * (C_pow * δ₁ ^ (-N_exp))) :
    (∀ x ∈ Ω, |V₀ x| ≤ Real.sqrt K / 2 ∧ ‖fderiv ℝ V₀ x‖ ≤ Real.sqrt K / 2 ∧
      ‖W₀ x‖ ≤ Real.sqrt K / 2 ∧ ‖fderiv ℝ W₀ x‖ ≤ Real.sqrt K / 2) ∧
    (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 V₀ x‖ ≤ K * δ₀ ^ (1 / 2 : ℝ) * lam0 ∧
      ‖iteratedFDeriv ℝ 2 W₀ x‖ ≤ K * δ₀ ^ (1 / 2 : ℝ) * lam0) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsqrt_ge := Real.le_sqrt_of_sq_le hB1_le
    have h1 : |V₀ x - vb x| ≤ 1 :=
      (hcl_bnd x hx).1.trans ((mul_le_of_le_one_left hδ₁.le hσ_le1).trans hδ₁_le1)
    have hV0_bnd : |V₀ x| ≤ Real.sqrt K / 2 :=
      (by simpa [add_sub_cancel] using abs_add_le (vb x) (V₀ x - vb x) :
        |V₀ x| ≤ |vb x| + |V₀ x - vb x|).trans
        ((add_le_add (hvb_bnd x hx).1 h1).trans (by linarith only [hsqrt_ge, hB1_nonneg]))
    have hW0_bnd : ‖W₀ x‖ ≤ Real.sqrt K / 2 := by
      have hw1 : ‖W₀ x‖ ≤ 1 :=
        (hcl_bnd x hx).2.trans ((mul_le_of_le_one_left hδ₁.le hσ_le1).trans hδ₁_le1)
      linarith only [hsqrt_ge, hw1, hMb_pos, hB1_nonneg]
    by_cases hgt : (5 / 4 : ℝ) * δ₁ < ψ x
    · obtain ⟨hv1, hw1', _, _⟩ := h_gt_bnds x hx hgt
      exact ⟨hV0_bnd, hv1.trans (by linarith only [hsqrt_ge, hMb_pos]),
        hW0_bnd, hw1'.trans (by linarith only [hsqrt_ge, hMb_pos])⟩
    · have hnh := hnh_zero x hx (not_lt.mp hgt)
      rw [hnh.1.fderiv_eq, hnh.2.fderiv_eq,
        show fderiv ℝ (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 0 from
          fderiv_const_apply 0, norm_zero]
      exact ⟨hV0_bnd, (hvb_bnd x hx).2.1.trans (by linarith only [hsqrt_ge, hB1_nonneg]),
        hW0_bnd, by positivity⟩
  · have hδ₀_nn : 0 ≤ δ₀ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hδ₀.le _
    have hK_nn : 0 ≤ K := le_trans (sq_nonneg _) hB1_le
    have hR_le_K : C_pow * δ₁ ^ (-N_exp) ≤ C_pow * (δ₀ ^ (1 / 2 : ℝ) * lam0) :=
      mul_le_mul_of_nonneg_left h_freq hC_pow.le
    have hB_le : B₂ * (C_pow * (δ₀ ^ (1 / 2 : ℝ) * lam0)) ≤ K * δ₀ ^ (1 / 2 : ℝ) * lam0 :=
      (by ring : B₂ * (C_pow * (δ₀ ^ (1 / 2 : ℝ) * lam0)) =
        (B₂ * C_pow) * (δ₀ ^ (1 / 2 : ℝ) * lam0)) ▸
        (mul_le_mul_of_nonneg_right hB2_le (mul_nonneg hδ₀_nn hlam0.le)).trans_eq (by ring)
    by_cases hgt : (5 / 4 : ℝ) * δ₁ < ψ x
    · obtain ⟨_, _, hv2, hw2⟩ := h_gt_bnds x hx hgt
      exact ⟨hv2.trans ((mul_le_mul_of_nonneg_left hR_le_K hB2_nonneg).trans hB_le),
        hw2.trans ((mul_le_mul_of_nonneg_left hR_le_K hB2_nonneg).trans hB_le)⟩
    · have hnh := hnh_zero x hx (not_lt.mp hgt)
      rw [(hnh.1.iteratedFDeriv ℝ 2).eq_of_nhds, (hnh.2.iteratedFDeriv ℝ 2).eq_of_nhds,
        show (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun _ ↦ 0 from rfl,
        iteratedFDeriv_const_of_ne (n := 2) (by decide), Pi.zero_apply, norm_zero]
      have h1 : B₂ ≤ B₂ * (C_pow * (δ₀ ^ (1 / 2 : ℝ) * lam0)) := by
        simpa using mul_le_mul_of_nonneg_left (h1_le_RN.trans hR_le_K) hB2_nonneg
      have h_all : Mb ≤ K * δ₀ ^ (1 / 2 : ℝ) * lam0 := (hMb_le_B2.trans h1).trans hB_le
      exact ⟨(hvb_bnd x hx).2.2.trans h_all, mul_nonneg (mul_nonneg hK_nn hδ₀_nn) hlam0.le⟩

private lemma cutoffStageZero_err_bdry {n N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb a₀ : EuclideanSpace ℝ (Fin n) → ℝ} {dstar : Fin N → ℝ}
    {ξ : Fin N → EuclideanSpace ℝ (Fin n)} {hat_μ : Fin N → ℝ} {hat_μ_step : Fin (N + 1) → ℝ}
    {Mψ σ δ₁ A_amp B_v2 C_hat : ℝ}
    (hΩ_open : IsOpen Ω) (hψ_cont : ContinuousOn ψ (closure Ω)) (hψ_cd : ContDiffOn ℝ 1 ψ Ω)
    (hbdry : ∀ z ∈ frontier Ω, ψ z = 0) (hMψ_pos : 0 < Mψ)
    (hψ_bnd : ∀ x ∈ Ω, |ψ x| ≤ Mψ ∧ ‖fderiv ℝ ψ x‖ ≤ Mψ) (hvb_cd3 : ContDiffOn ℝ 3 vb Ω)
    (hσ0 : 0 < σ) (hσ_le1 : σ ≤ 1) (hδ₁ : 0 < δ₁) (hChat : 1 ≤ C_hat) (hAamp : 0 ≤ A_amp)
    (hc_err : 2 * (N : ℝ) * (A_amp * B_v2 + A_amp + A_amp ^ 2) ≤ C_hat)
    (hId_decomp : 1 = ∑ k : Fin N, dstar k ^ 2 • rankOneMat (ξ k))
    (hξ_norm : ∀ k, ‖ξ k‖ = 1) (ha₀_cd : ContDiff ℝ ∞ a₀)
    (ha₀_def : ∀ x, a₀ x = levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₁) (2 * δ₁) Mψ x *
      Real.sqrt (max 0 (mollifyScalar (σ * δ₁ / (8 * Mψ)) (Ω.indicator ψ) x - δ₁)))
    (hzero₀_le : ∀ x ∈ Ω, ψ x ≤ (3 / 2 : ℝ) * δ₁ → a₀ x = 0 ∧ fderiv ℝ a₀ x = 0)
    (hR_ge1 : ∀ i, 1 ≤ hat_μ i) (hμ_inv : ∀ i, (hat_μ i)⁻¹ ≤ σ * δ₁ / C_hat)
    (hμ_div : ∀ i : Fin N, hat_μ_step i.castSucc / hat_μ i = σ * δ₁ / C_hat)
    (hamp : ∀ x ∈ Ω, (5 / 4 : ℝ) * δ₁ < ψ x →
      (11 / 48 : ℝ) * δ₁ ≤ mollifyScalar (σ * δ₁ / (8 * Mψ)) (Ω.indicator ψ) x - δ₁ ∧
      |ψ x - mollifyScalar (σ * δ₁ / (8 * Mψ)) (Ω.indicator ψ) x| ≤ σ * δ₁ / 8 ∧
      ∀ k, |dstar k * a₀ x| ≤ A_amp ∧
        ‖fderiv ℝ (fun y ↦ dstar k * a₀ y) x‖ ≤ A_amp * δ₁ ^ (-(1 / 2 : ℝ)) ∧
        |dstar k * a₀ x| * ‖fderiv ℝ (fun y ↦ dstar k * a₀ y) x‖ ≤ A_amp)
    (hv2_step : ∀ x ∈ Ω, (5 / 4 : ℝ) * δ₁ < ψ x → ∀ i : Fin N,
      ‖iteratedFDeriv ℝ 2
        (corrugationStepPair (fun k y ↦ dstar k * a₀ y) ξ hat_μ vb 0 i.castSucc).1 x‖ ≤
        B_v2 * hat_μ_step i.castSucc) :
    let hat_a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ dstar k * a₀ x
    let step := corrugationStepPair hat_a ξ hat_μ vb 0
    let V₀ := (step (Fin.last N)).1; let W₀ := (step (Fin.last N)).2
    let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
      fun x ↦ ψ x • 1 + (1 / 2 : ℝ) • gradOuter vb x
    let ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
      smoothTrunc (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₁) (2 * δ₁) Mψ) ψ δ₁
    (∀ x ∈ Ω, ∀ i j, |(A x - (1 / 2 : ℝ) • gradOuter V₀ x - symGrad W₀ x -
      ψ₁ x • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * δ₁) ∧
    (∀ x ∈ Ω, ψ x ≤ (3 / 2) * δ₁ → V₀ x = vb x ∧ W₀ x = 0 ∧
      A x - (1 / 2 : ℝ) • gradOuter V₀ x - symGrad W₀ x -
        ψ₁ x • (1 : Matrix (Fin n) (Fin n) ℝ) = 0) := by
  intro hat_a step V₀ W₀ A ψ₁
  let tildeψ := mollifyScalar (σ * δ₁ / (8 * Mψ)) (Ω.indicator ψ)
  let η₁ := levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₁) (2 * δ₁) Mψ
  have ha_cut : 0 < (3 / 2 : ℝ) * δ₁ := by positivity
  have hab_cut : (3 / 2 : ℝ) * δ₁ < 2 * δ₁ := by linarith
  have ha_cd : ∀ k, ContDiff ℝ ∞ (hat_a k) := fun k ↦ contDiff_const.mul ha₀_cd
  have hreg_on := contDiffOn_corrugationStepPair_three_two hΩ_open ξ hat_μ
    (fun k ↦ (ha_cd k).contDiffOn.of_le (by simp)) hvb_cd3 (contDiffOn_const (c := 0)) (Fin.last N)
  have hD_bdry : ∀ x ∈ Ω, ψ x ≤ (3 / 2 : ℝ) * δ₁ → V₀ x = vb x ∧ W₀ x = 0 ∧
      A x - (1 / 2 : ℝ) • gradOuter V₀ x - symGrad W₀ x - ψ₁ x • 1 = 0 := fun x hxΩ hxle ↦ by
    obtain ⟨hz0, hdz0⟩ := hzero₀_le x hxΩ hxle
    have hpres := corrugationStepPair_eq_and_fderiv_of_amp_zero ξ hat_μ vb 0
      (fun k ↦ (ha_cd k).contDiffAt.of_le (by simp))
      ((hvb_cd3.contDiffAt (hΩ_open.mem_nhds hxΩ)).of_le (by decide)) contDiffAt_const
      (fun k ↦ by dsimp only [hat_a]; rw [hz0, mul_zero])
      (fun k ↦ by
        rw [show hat_a k = dstar k • a₀ from rfl,
          fderiv_const_smul ((ha₀_cd.differentiable (by simp)) x), hdz0, smul_zero])
      (Fin.last N)
    have hgrad_eq : gradOuter V₀ x = gradOuter vb x := by
      ext i j; simp only [gradOuter_apply, partialDeriv_apply]; congr 1
      · exact DFunLike.congr_fun (show fderiv ℝ V₀ x = fderiv ℝ vb x from hpres.2.2.1) _
      · exact DFunLike.congr_fun (show fderiv ℝ V₀ x = fderiv ℝ vb x from hpres.2.2.1) _
    have hsym_eq : symGrad W₀ x = 0 := by
      ext i j; simp only [symGrad_apply, Matrix.zero_apply]
      have hcomp : ∀ r : Fin n, fderiv ℝ (fun y ↦ (W₀ y).ofLp r) x = 0 := fun r ↦ by
        have hW_d : DifferentiableAt ℝ W₀ x :=
          (hreg_on.2.contDiffAt (hΩ_open.mem_nhds hxΩ)).differentiableAt (by decide)
        have hfd0 : fderiv ℝ W₀ x = 0 := hpres.2.2.2.trans (fderiv_const_apply _)
        exact (((EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt.comp x hW_d.hasFDerivAt).fderiv).trans
          (by rw [hfd0, ContinuousLinearMap.comp_zero])
      simp [hcomp i, hcomp j]
    have hψ1_eq : ψ₁ x = ψ x := smoothTrunc_eq_psi_of_zero (levelSetCutoff_eq_zero_of_le
      hΩ_open hψ_cont hψ_cd hbdry hMψ_pos (fun z hz ↦ (hψ_bnd z hz).2) ha_cut hab_cut (Or.inr hxle))
    refine ⟨hpres.1, hpres.2.1, ?_⟩; rw [hgrad_eq, hsym_eq, hψ1_eq]; dsimp [A]; ext i j; simp
  refine ⟨fun x hxΩ r s ↦ ?_, hD_bdry⟩
  by_cases hgt : (5 / 4 : ℝ) * δ₁ < ψ x
  · obtain ⟨hs_low, herr, ha_pt⟩ := hamp x hxΩ hgt
    have htel := corrugationStepPair_telescoping_identity (w₀ := 0) ξ
      (fun k ↦ (ha_cd k).contDiffAt.of_le (by simp))
      ((hvb_cd3.contDiffAt (hΩ_open.mem_nhds hxΩ)).of_le (by decide))
      (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin n))))
      (fun i ↦ (zero_lt_one.trans_le (hR_ge1 i)).ne') (x := x)
    have hdecomp_a : ∑ k : Fin N, (hat_a k x) ^ 2 • rankOneMat (ξ k) =
        (η₁ x ^ 2 * (tildeψ x - δ₁)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have hmax : max 0 (tildeψ x - δ₁) = tildeψ x - δ₁ := max_eq_right (by linarith)
      calc ∑ k : Fin N, (hat_a k x) ^ 2 • rankOneMat (ξ k)
          = ∑ k : Fin N, (η₁ x ^ 2 * (tildeψ x - δ₁)) • ((dstar k) ^ 2 • rankOneMat (ξ k)) :=
              Finset.sum_congr rfl fun k _ ↦ by
                rw [smul_smul]; congr 1; dsimp only [hat_a]; rw [ha₀_def x]
                change (dstar k * (η₁ x * Real.sqrt (max 0 (tildeψ x - δ₁)))) ^ 2 = _
                rw [hmax, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
        _ = (η₁ x ^ 2 * (tildeψ x - δ₁)) • ∑ k : Fin N, (dstar k) ^ 2 • rankOneMat (ξ k) :=
            Finset.smul_sum.symm
        _ = _ := by rw [← hId_decomp]
    have hsym0 : symGrad (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 0 := by
      ext i j; simp [symGrad_apply]
    have hD_eq : A x - (1 / 2 : ℝ) • gradOuter V₀ x - symGrad W₀ x -
        ψ₁ x • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (η₁ x ^ 2 * (ψ x - tildeψ x)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ∑ i : Fin N, Matrix.of
          (corrugationError (hat_a i) (ξ i) (hat_μ i) (step i.castSucc).1 x) := by
      rw [hdecomp_a, hsym0, add_zero] at htel
      have h2 : A x - ψ₁ x • (1 : Matrix (Fin n) (Fin n) ℝ) -
          (η₁ x ^ 2 * (tildeψ x - δ₁)) • (1 : Matrix (Fin n) (Fin n) ℝ) =
          (1 / 2 : ℝ) • gradOuter vb x +
          (η₁ x ^ 2 * (ψ x - tildeψ x)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; dsimp [A, ψ₁, η₁]; rw [smoothTrunc_apply]; simp; ring
      ext i j; have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) htel
      have h2ij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) h2
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij h2ij ⊢
      linarith
    have hterm_psi :
        |((η₁ x ^ 2 * (ψ x - tildeψ x)) • (1 : Matrix (Fin n) (Fin n) ℝ)) r s| ≤ σ * δ₁ / 8 := by
      have hη0 := levelSetCutoff_nonneg Ω ψ hMψ_pos ha_cut hab_cut x
      have hη1 := levelSetCutoff_le_one Ω ψ hMψ_pos ha_cut hab_cut x
      have hsq : η₁ x ^ 2 ≤ 1 := by nlinarith
      have h1_le : |(1 : Matrix (Fin n) (Fin n) ℝ) r s| ≤ 1 := by
        by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul (mul_le_mul hsq herr (abs_nonneg _) zero_le_one) h1_le
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have herr_sum : |∑ i : Fin N, (Matrix.of
        (corrugationError (hat_a i) (ξ i) (hat_μ i) (step i.castSucc).1 x)) r s| ≤ σ * δ₁ / 2 := by
      have hstep_err : ∀ i : Fin N,
          |corrugationError (hat_a i) (ξ i) (hat_μ i) (step i.castSucc).1 x r s| ≤
            (A_amp * B_v2 + A_amp + A_amp ^ 2) * (σ * δ₁) / C_hat := fun i ↦ by
        have hμi_pos : 0 < hat_μ i := zero_lt_one.trans_le (hR_ge1 i)
        have hv2_i : (hat_μ i)⁻¹ * |hat_a i x| * ‖iteratedFDeriv ℝ 2 (step i.castSucc).1 x‖ ≤
            A_amp * B_v2 * (σ * δ₁) / C_hat := by
          calc _ ≤ (hat_μ i)⁻¹ * A_amp * (B_v2 * hat_μ_step i.castSucc) := by
                gcongr
                · exact (ha_pt i).1
                · exact hv2_step x hxΩ hgt i
            _ = A_amp * B_v2 * (hat_μ_step i.castSucc / hat_μ i) := by ring
            _ = A_amp * B_v2 * (σ * δ₁) / C_hat := by rw [hμ_div i]; ring
        have ha01_i : (hat_μ i)⁻¹ * |hat_a i x| * ‖fderiv ℝ (hat_a i) x‖ ≤
            A_amp * (σ * δ₁) / C_hat := by
          rw [mul_assoc]; exact (mul_le_mul (hμ_inv i) (ha_pt i).2.2
            (by positivity) (by positivity)).trans_eq (by ring)
        have ha1_sq_i : (hat_μ i)⁻¹ ^ 2 * ‖fderiv ℝ (hat_a i) x‖ ^ 2 ≤
            A_amp ^ 2 * (σ * δ₁) / C_hat := by
          have hsq : (δ₁ ^ (-(1 / 2 : ℝ))) ^ 2 = δ₁⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hδ₁.le]; norm_num; exact Real.rpow_neg_one δ₁
          calc _ ≤ ((σ * δ₁) / C_hat) ^ 2 * (A_amp * δ₁ ^ (-(1 / 2 : ℝ))) ^ 2 :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) (hμ_inv i) 2)
                  (pow_le_pow_left₀ (norm_nonneg _) (ha_pt i).2.1 2) (sq_nonneg _) (by positivity)
            _ = (σ / C_hat) * (A_amp ^ 2 * (σ * δ₁) / C_hat) := by rw [mul_pow, hsq]; field_simp
            _ ≤ 1 * (A_amp ^ 2 * (σ * δ₁) / C_hat) := by
                gcongr; exact (div_le_one (by positivity)).mpr (hσ_le1.trans hChat)
            _ = A_amp ^ 2 * (σ * δ₁) / C_hat := one_mul _
        refine (abs_corrugationError_le (hat_a i) (step i.castSucc).1 x r s
          (hξ_norm i).le hμi_pos).trans ?_
        calc (hat_μ i)⁻¹ * |hat_a i x| * ‖iteratedFDeriv ℝ 2 (step i.castSucc).1 x‖ +
              (hat_μ i)⁻¹ * |hat_a i x| * ‖fderiv ℝ (hat_a i) x‖ +
              (hat_μ i)⁻¹ ^ 2 * ‖fderiv ℝ (hat_a i) x‖ ^ 2
            ≤ A_amp * B_v2 * (σ * δ₁) / C_hat + A_amp * (σ * δ₁) / C_hat +
              A_amp ^ 2 * (σ * δ₁) / C_hat := add_le_add (add_le_add hv2_i ha01_i) ha1_sq_i
          _ = (A_amp * B_v2 + A_amp + A_amp ^ 2) * (σ * δ₁) / C_hat := by ring
      have hc_half : (N : ℝ) * (A_amp * B_v2 + A_amp + A_amp ^ 2) ≤ C_hat / 2 := by
        linarith only [hc_err]
      calc |∑ i : Fin N, (Matrix.of
              (corrugationError (hat_a i) (ξ i) (hat_μ i) (step i.castSucc).1 x)) r s|
          ≤ ∑ i : Fin N, |corrugationError (hat_a i) (ξ i) (hat_μ i) (step i.castSucc).1 x r s| :=
            by simpa only [Matrix.of_apply] using Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, (A_amp * B_v2 + A_amp + A_amp ^ 2) * (σ * δ₁) / C_hat :=
            Finset.sum_le_sum fun i _ ↦ hstep_err i
        _ = (N : ℝ) * (A_amp * B_v2 + A_amp + A_amp ^ 2) * (σ * δ₁) / C_hat := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc, mul_assoc]
        _ ≤ (C_hat / 2) * (σ * δ₁) / C_hat := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc_half (mul_pos hσ0 hδ₁).le) (zero_le_one.trans hChat)
        _ = σ * δ₁ / 2 := by field_simp
    have herr_sum' : |(∑ i : Fin N, Matrix.of
        (corrugationError (hat_a i) (ξ i) (hat_μ i) (step i.castSucc).1 x)) r s| ≤ σ * δ₁ / 2 := by
      simpa only [Matrix.sum_apply, Matrix.of_apply] using herr_sum
    rw [hD_eq, Matrix.add_apply]
    exact (abs_add_le _ _).trans
      ((add_le_add hterm_psi herr_sum').trans (by linarith only [mul_pos hσ0 hδ₁]))
  · have hle : ψ x ≤ (5 / 4 : ℝ) * δ₁ := not_lt.mp hgt
    have hM := (hD_bdry x hxΩ (by linarith only [hle, hδ₁])).2.2
    have h0 : _ = (0 : ℝ) := congrFun (congrFun hM r) s; rw [h0, abs_zero]; positivity

/-- Stage-zero cut-off approximation (`main.tex`, Section 4, Step 2,
lines 916–1037): given `σ ∈ (0, 1/6]`, `K₀ > 1`, `Mψ ≥ 1`, `Mb ≥ 1`, there exists `K ≥ K₀`
depending only on `(n, σ, K₀, Mψ, Mb)` such that for every admissible `(Ω, ψ, vb)` and any
`(δ₀, δ₁, lam0)` with `0 < δ₁ ≤ σ` and `δ₁ ^ (-(symDim n : ℝ)) ≤ δ₀ ^ (1 / 2 : ℝ) * lam0`, there
exist `(V₀, W₀)` satisfying all `C^0`, `C^1`, `C^2`, deficit, and cut-off bounds. -/
theorem exists_cutoff_stage_zero {n : ℕ} (hn : 0 < n) {σ K₀ Mψ Mb : ℝ}
    (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 6) (hK₀ : 1 < K₀) (hMψ : 1 ≤ Mψ) (hMb : 1 ≤ Mb) :
    ∃ K : ℝ, K₀ ≤ K ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))} {ψ vb : EuclideanSpace ℝ (Fin n) → ℝ},
        IsOpen Ω → ContinuousOn ψ (closure Ω) → ContDiffOn ℝ 1 ψ Ω →
        (∀ z ∈ frontier Ω, ψ z = 0) → (∀ x ∈ Ω, |ψ x| ≤ Mψ ∧ ‖fderiv ℝ ψ x‖ ≤ Mψ) →
        ContinuousOn vb (closure Ω) → HarmonicOnNhd vb Ω →
        (∀ x ∈ Ω, |vb x| ≤ Mb ∧ ‖fderiv ℝ vb x‖ ≤ Mb ∧ ‖iteratedFDeriv ℝ 2 vb x‖ ≤ Mb) →
      ∀ {δ₀ δ₁ lam0 : ℝ}, 0 < δ₀ → 0 < δ₁ → δ₁ ≤ σ → 0 < lam0 →
        δ₁ ^ (-(symDim n : ℝ)) ≤ δ₀ ^ (1 / 2 : ℝ) * lam0 →
      ∃ (V₀ : EuclideanSpace ℝ (Fin n) → ℝ)
        (W₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        ContinuousOn V₀ (closure Ω) ∧ ContDiffOn ℝ 3 V₀ Ω ∧
        ContinuousOn W₀ (closure Ω) ∧ ContDiffOn ℝ 2 W₀ Ω ∧
        (∀ x ∈ closure Ω, |V₀ x - vb x| ≤ σ * δ₁ ∧ ‖W₀ x‖ ≤ σ * δ₁) ∧
        (∀ x ∈ Ω, |V₀ x - vb x| ≤ σ * δ₁ ∧ ‖W₀ x‖ ≤ σ * δ₁) ∧
        (∀ x ∈ Ω, |V₀ x| ≤ Real.sqrt K / 2 ∧ ‖fderiv ℝ V₀ x‖ ≤ Real.sqrt K / 2 ∧
          ‖W₀ x‖ ≤ Real.sqrt K / 2 ∧ ‖fderiv ℝ W₀ x‖ ≤ Real.sqrt K / 2) ∧
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 V₀ x‖ ≤ K * δ₀ ^ (1 / 2 : ℝ) * lam0 ∧
          ‖iteratedFDeriv ℝ 2 W₀ x‖ ≤ K * δ₀ ^ (1 / 2 : ℝ) * lam0) ∧
        (let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
          fun x ↦ ψ x • 1 + (1 / 2 : ℝ) • gradOuter vb x
         let ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
          smoothTrunc (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₁) (2 * δ₁) Mψ) ψ δ₁
         (∀ x ∈ Ω, ∀ i j, |(A x - (1 / 2 : ℝ) • gradOuter V₀ x - symGrad W₀ x -
           ψ₁ x • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ σ * δ₁) ∧
         (∀ x ∈ Ω, ψ x ≤ (3 / 2) * δ₁ → V₀ x = vb x ∧ W₀ x = 0 ∧
           A x - (1 / 2 : ℝ) • gradOuter V₀ x - symGrad W₀ x -
             ψ₁ x • (1 : Matrix (Fin n) (Fin n) ℝ) = 0)) := by
  obtain ⟨σstar, _, Cstar, ξ, d, hσstar0, _, hcstar0, _, hξ_norm, _, hdecomp⟩ :=
    exists_local_rankOne_decomp hn
  obtain ⟨hdk_bnd, hId_decomp⟩ := hdecomp (1 : Matrix (Fin n) (Fin n) ℝ) Matrix.isSymm_one
    fun i j ↦ by simp only [Matrix.one_apply]; split_ifs <;> simp [hσstar0.le]
  let N := symDim n; let dstar : Fin N → ℝ := fun k ↦ d k (toEntryFun 1)
  have hd_nn : ∀ k, 0 ≤ dstar k := fun k ↦ hcstar0.le.trans (hdk_bnd k).1
  obtain ⟨A₀, hA₀, hamp_props⟩ := cutoffStageZero_amp_props hMψ
  let C_amp := max 1 Cstar; have hCamp1 : 1 ≤ C_amp := le_max_left _ _
  have hd_le_Camp : ∀ k, dstar k ≤ C_amp := fun k ↦ (hdk_bnd k).2.trans (le_max_right _ _)
  let A_amp := C_amp ^ 2 * A₀
  have hAamp : 1 ≤ A_amp := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCamp1) hA₀
  obtain ⟨C_harm, _, hharm_d3⟩ := exists_harm_d3_bound_const n; let C_harm3 := 2 * C_harm * Mb * Mψ
  let B_v1 := Mb + 4 * (N : ℝ) * A_amp; let B_v2 := Mb + 48 * (N : ℝ) * A_amp
  let B_w0s := A_amp * B_v1 + A_amp ^ 2
  let B_w1s := 2 * (2 * A_amp * B_v1 + A_amp * B_v2 + 2 * A_amp ^ 2)
  let B_w2s := 16 * (3 * A_amp * B_v1 + 2 * A_amp * B_v2 +
    A_amp * ((N : ℝ) * (512 * A_amp) + C_harm3) + 4 * A_amp ^ 2)
  let C_hat := max 1 (max ((N : ℝ) * A_amp) (max ((N : ℝ) * B_w0s)
    (2 * (N : ℝ) * (A_amp * B_v2 + A_amp + A_amp ^ 2))))
  have hChat : 1 ≤ C_hat := le_max_left _ _
  let B_K := max 1 (max ((2 * (Mb + 1 + B_v1 + (N : ℝ) * B_w1s)) ^ 2)
    ((B_v2 + (N : ℝ) * B_w2s) * (C_hat / σ) ^ N))
  refine ⟨K₀ * B_K, le_mul_of_one_le_right (zero_le_one.trans hK₀.le) (le_max_left _ _), ?_⟩
  intro Ω ψ vb hΩ_open hψ_cont hψ_cd hbdry hψ_bnd hvb_cont hvb_harm hvb_bnd
    δ₀ δ₁ lam0 hδ₀ hδ₁ hδ₁_le hlam0 h_freq
  have hσ_le1 : σ ≤ 1 := hσ.trans (by norm_num); have hδ₁_le1 : δ₁ ≤ 1 := hδ₁_le.trans hσ_le1
  have hMψ_pos : 0 < Mψ := zero_lt_one.trans_le hMψ
  have hMb_pos : 0 < Mb := zero_lt_one.trans_le hMb; have hN_pos : 0 < N := symDim_pos hn
  let l₀ := σ * δ₁ / (8 * Mψ); let tildeψ := mollifyScalar l₀ (Ω.indicator ψ)
  let η₁ := levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₁) (2 * δ₁) Mψ
  let a₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ η₁ x * Real.sqrt (max 0 (tildeψ x - δ₁))
  let hat_a : Fin N → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ dstar k * a₀ x
  obtain ⟨ha₀_cd, hsupp₀, hzero₀_lt, hzero₀_le, hamp₀⟩ :=
    hamp_props hΩ_open hψ_cont hψ_cd hbdry hψ_bnd hσ0 hσ hδ₁ hδ₁_le
  have ha_cd : ∀ k, ContDiff ℝ ∞ (hat_a k) := fun k ↦ contDiff_const.mul ha₀_cd
  have hzero_lt : ∀ x ∈ Ω, ψ x ≤ (5 / 4 : ℝ) * δ₁ → ∀ k, hat_a k =ᶠ[𝓝 x] 0 := fun x hxΩ hx k ↦
    (hzero₀_lt x hxΩ hx).mono fun y hy ↦ by
      have hy' : a₀ y = 0 := hy; dsimp only [hat_a]; rw [hy', mul_zero]; rfl
  have hsupp : ∀ k, ∃ K_supp ⊆ Ω, IsClosed K_supp ∧ ∀ x ∈ closure Ω \ K_supp, hat_a k x = 0 :=
    fun k ↦ by
      rcases hsupp₀ with ⟨K_supp, hK_sub, hK_cl, hK_z⟩
      exact ⟨K_supp, hK_sub, hK_cl, fun x hx ↦ by
        have hz' : a₀ x = 0 := hK_z x hx; dsimp only [hat_a]; rw [hz', mul_zero]⟩
  let R := C_hat / (σ * δ₁); let hat_μ : Fin N → ℝ := fun i ↦ R ^ (i.1 + 1)
  let hat_μ_step : Fin (N + 1) → ℝ := fun j ↦ R ^ j.1
  let step := corrugationStepPair hat_a ξ hat_μ vb 0
  let V₀ := (step (Fin.last N)).1; let W₀ := (step (Fin.last N)).2
  have hvb_cd3 : ContDiffOn ℝ 3 vb Ω :=
    (hvb_harm.analyticOnNhd.contDiffOn_of_completeSpace).of_le le_top
  have hreg_on := contDiffOn_corrugationStepPair_three_two hΩ_open ξ hat_μ
    (fun k ↦ (ha_cd k).contDiffOn.of_le (by simp)) hvb_cd3 (contDiffOn_const (c := 0)) (Fin.last N)
  have hcont_on := continuousOn_corrugationStepPair_of_support_subset hΩ_open ξ hat_μ
    (fun k ↦ (ha_cd k).continuous.continuousOn) (fun k ↦ (ha_cd k).contDiffOn.of_le (by simp))
    hvb_cont (hvb_cd3.of_le (by decide))
    (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin n)))) hsupp (Fin.last N)
  have hR_ge1 : 1 ≤ R := (one_le_div (mul_pos hσ0 hδ₁)).mpr
    (((mul_le_of_le_one_left hδ₁.le hσ_le1).trans hδ₁_le1).trans hChat)
  have hμ_inv : ∀ i : Fin N, (hat_μ i)⁻¹ ≤ σ * δ₁ / C_hat := fun i ↦
    (inv_anti₀ (by positivity) (le_self_pow₀ hR_ge1 (Nat.succ_ne_zero i.1))).trans_eq
      (inv_div C_hat (σ * δ₁))
  have hμ_ge_inv : ∀ i : Fin N, (σ * δ₁)⁻¹ ≤ hat_μ i := fun i ↦
    ((div_le_div_of_nonneg_right hChat (mul_pos hσ0 hδ₁).le).trans_eq' (one_div _)).trans
      (le_self_pow₀ hR_ge1 (Nat.succ_ne_zero i.1))
  have hR_N_eq : R ^ N = (C_hat / σ) ^ N * δ₁ ^ (-(N : ℝ)) := by
    rw [show R = (C_hat / σ) * δ₁⁻¹ by dsimp [R]; ring, mul_pow, inv_pow, ← Real.rpow_natCast δ₁,
      ← Real.rpow_neg hδ₁.le]
  have hder_a : ∀ m k x, ‖iteratedFDeriv ℝ m (hat_a k) x‖ = dstar k * ‖iteratedFDeriv ℝ m a₀ x‖ :=
    fun m k x ↦ by
      dsimp [hat_a]; rw [show (fun x ↦ dstar k * a₀ x) = fun x ↦ dstar k • a₀ x from rfl,
        iteratedFDeriv_const_smul_apply' (f := a₀)
          (ha₀_cd.contDiffAt.of_le (by simp : (m : WithTop ℕ∞) ≤ ∞)),
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (hd_nn k)]
  have hamp : ∀ x ∈ Ω, (5 / 4 : ℝ) * δ₁ < ψ x →
      (11 / 48 : ℝ) * δ₁ ≤ tildeψ x - δ₁ ∧ |ψ x - tildeψ x| ≤ σ * δ₁ / 8 ∧
      ∀ k, |hat_a k x| ≤ A_amp ∧ ‖fderiv ℝ (hat_a k) x‖ ≤ A_amp * δ₁ ^ (-(1 / 2 : ℝ)) ∧
        |hat_a k x| * ‖fderiv ℝ (hat_a k) x‖ ≤ A_amp ∧
        ‖iteratedFDeriv ℝ 2 (hat_a k) x‖ ≤ A_amp * (σ * δ₁)⁻¹ ^ 2 ∧
        ‖iteratedFDeriv ℝ 3 (hat_a k) x‖ ≤ A_amp * (σ * δ₁)⁻¹ ^ 3 := fun x hxΩ hxgt ↦ by
    obtain ⟨_, hs_low, herr, ha0, ha1, ha01, ha2, ha3⟩ := hamp₀ x hxΩ hxgt
    refine ⟨hs_low, herr, fun k ↦ ?_⟩
    have hc1 : C_amp ≤ C_amp ^ 2 := le_self_pow₀ hCamp1 (n := 2) (by decide)
    have hsc : ∀ {T : ℝ}, 0 ≤ T → dstar k * (A₀ * T) ≤ A_amp * T := fun hT ↦ by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hd_le_Camp k).trans hc1) (zero_le_one.trans hA₀)) hT
    refine ⟨(by dsimp [hat_a]; rw [abs_mul, abs_of_nonneg (hd_nn k)] :
        |hat_a k x| = dstar k * |a₀ x|) ▸
        (mul_le_mul (hd_le_Camp k) ha0 (abs_nonneg _) (by positivity)).trans
          (by dsimp [A_amp]; gcongr),
      ?_, ?_, ?_, ?_⟩
    · rw [← norm_iteratedFDeriv_one, hder_a, norm_iteratedFDeriv_one]
      exact (mul_le_mul_of_nonneg_left ha1 (hd_nn k)).trans (hsc (by positivity))
    · rw [show |hat_a k x| * ‖fderiv ℝ (hat_a k) x‖ = dstar k ^ 2 * (|a₀ x| * ‖fderiv ℝ a₀ x‖) by
        dsimp [hat_a]; rw [abs_mul, abs_of_nonneg (hd_nn k), ← norm_iteratedFDeriv_one, hder_a,
          norm_iteratedFDeriv_one]; ring]
      exact mul_le_mul (pow_le_pow_left₀ (hd_nn k) (hd_le_Camp k) 2) ha01
        (by positivity) (by positivity)
    · rw [hder_a]; exact (mul_le_mul_of_nonneg_left ha2 (hd_nn k)).trans (hsc (by positivity))
    · rw [hder_a]; exact (mul_le_mul_of_nonneg_left ha3 (hd_nn k)).trans (hsc (by positivity))
  have hiter_on : ∀ x ∈ Ω, (5 / 4 : ℝ) * δ₁ < ψ x → ∀ k,
      ContDiffAt ℝ 3 (step k).1 x ∧ ContDiffAt ℝ 2 (step k).2 x ∧
      |(step k).1 x - vb x| ≤ (k.1 : ℝ) * A_amp * (σ * δ₁) / C_hat ∧
      ‖fderiv ℝ (step k).1 x‖ ≤ Mb + (k.1 : ℝ) * (4 * A_amp) ∧
      ‖iteratedFDeriv ℝ 2 (step k).1 x‖ ≤ (Mb + (k.1 : ℝ) * (48 * A_amp)) * hat_μ_step k ∧
      ‖(step k).2 x‖ ≤ (k.1 : ℝ) * B_w0s * (σ * δ₁) / C_hat ∧
      ‖fderiv ℝ (step k).2 x‖ ≤ (k.1 : ℝ) * B_w1s ∧
      ‖iteratedFDeriv ℝ 2 (step k).2 x‖ ≤ (k.1 : ℝ) * B_w2s * hat_μ_step k := fun x hxΩ hxgt k ↦ by
    obtain ⟨_, _, ha_pt⟩ := hamp x hxΩ hxgt
    have hball_vb := (ball_subset_of_pos_on_and_zero_frontier hΩ_open hψ_cont hψ_cd hbdry hMψ_pos
      (fun z hz ↦ (hψ_bnd z hz).2) hxΩ (by positivity : 0 < (5 / 4 : ℝ) * δ₁) hxgt.le).1
    have hδ_inv : δ₁⁻¹ ≤ (σ * δ₁)⁻¹ :=
      inv_anti₀ (mul_pos hσ0 hδ₁) (mul_le_of_le_one_left hδ₁.le hσ_le1)
    have hvb3 : ‖iteratedFDeriv ℝ 3 vb x‖ ≤ C_harm3 * (σ * δ₁)⁻¹ := by
      have hd3 := hharm_d3 hΩ_open hvb_harm hMb_pos.le (fun y hy ↦ (hvb_bnd y hy).2.2)
        (by positivity : 0 < (5 / 8 : ℝ) * δ₁ / Mψ)
        (by simpa [show 2 * ((5 / 8 : ℝ) * δ₁ / Mψ) = (5 / 4 : ℝ) * δ₁ / Mψ by ring]
          using hball_vb)
      exact (hd3.trans_eq (by field_simp :
        C_harm * Mb / ((5 / 8 : ℝ) * δ₁ / Mψ) = (8 / 5 : ℝ) * C_harm * Mb * Mψ * δ₁⁻¹)).trans
        (by dsimp [C_harm3]; gcongr; norm_num)
    have hrpow_inv : δ₁ ^ (-(1 / 2 : ℝ)) ≤ (σ * δ₁)⁻¹ :=
      ((Real.rpow_le_rpow_of_exponent_ge hδ₁ hδ₁_le1 (by norm_num : -(1 : ℝ) ≤ -(1 / 2 : ℝ))).trans
        (Real.rpow_neg_one δ₁).le).trans hδ_inv
    have hvb_cdx : ContDiffAt ℝ 3 vb x := hvb_cd3.contDiffAt (hΩ_open.mem_nhds hxΩ)
    obtain ⟨hv_cd, hw_cd, hv0, hv1_sub, hv2, _, hw0, hw1, hw2⟩ :=
      cutoff_corrugation_iter_bounds (a := hat_a) (ξ := ξ) (μ := hat_μ) (μ_step := hat_μ_step)
        (v₀ := vb) (w₀ := 0) (x := x) (α₀ := A_amp) (R := (σ * δ₁)⁻¹) (q := C_hat⁻¹)
        (Mv1 := Mb) (Mv2 := Mb) (Mv3_lin := C_harm3) (Mw2 := 0)
        (by positivity) (by positivity) (inv_le_one_of_one_le₀ hChat) hMb_pos.le hMb_pos.le
        (by positivity) le_rfl (fun j ↦ (hξ_norm j).le)
        (fun i ↦ hR_ge1.trans (le_self_pow₀ hR_ge1 (Nat.succ_ne_zero i.1)))
        (fun i ↦ (hμ_inv i).trans_eq (by rw [inv_inv, div_eq_mul_inv]; ring)) hμ_ge_inv
        (by simp [hat_μ_step]) (fun _ ↦ rfl)
        (fun i ↦ pow_le_pow_right₀ hR_ge1 (Nat.le_succ i.1))
        (fun j ↦ (ha_cd j).contDiffAt.of_le (by simp)) hvb_cdx contDiffAt_const
        (hvb_bnd x hxΩ).2.1 (by simpa [hat_μ_step] using (hvb_bnd x hxΩ).2.2)
        (fun i ↦ hvb3.trans (mul_le_mul_of_nonneg_left (hμ_ge_inv i) (by positivity)))
        (by rw [show (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun _ ↦ 0 from rfl,
          iteratedFDeriv_const_of_ne (n := 2) (by decide), Pi.zero_apply, norm_zero, zero_mul])
        (fun j ↦ (ha_pt j).1)
        (fun j ↦ ((ha_pt j).2.1).trans (mul_le_mul_of_nonneg_left hrpow_inv (by positivity)))
        (fun j ↦ (ha_pt j).2.2.2.1) (fun j ↦ (ha_pt j).2.2.2.2) k
    have hv1 : ‖fderiv ℝ (step k).1 x‖ ≤ Mb + (k.1 : ℝ) * (4 * A_amp) := by
      rw [show (step k).1 = vb + fun y ↦ (step k).1 y - vb y from funext fun _ ↦ by dsimp; ring,
        fderiv_add (hvb_cdx.differentiableAt (by decide))
          ((hv_cd.sub hvb_cdx).differentiableAt (by decide))]
      exact (norm_add_le _ _).trans (add_le_add (hvb_bnd x hxΩ).2.1 hv1_sub)
    refine ⟨hv_cd, hw_cd,
      hv0.trans_eq (by rw [inv_inv, div_eq_mul_inv]; ring), hv1, hv2,
      (by simpa using hw0 : ‖(step k).2 x‖ ≤ _).trans_eq
        (by dsimp [B_w0s, B_v1]; rw [div_eq_mul_inv]; ring),
      by simpa [show (fun y ↦ (step k).2 y - (0 : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)) y) = (step k).2 from funext fun _ ↦ sub_zero _] using hw1,
      by simpa [B_w2s, B_v1, B_v2] using hw2⟩
  have hcl_bnd : ∀ x ∈ closure Ω, |V₀ x - vb x| ≤ σ * δ₁ ∧ ‖W₀ x‖ ≤ σ * δ₁ := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · by_cases hgt : (5 / 4 : ℝ) * δ₁ < ψ x
      · rcases hiter_on x hxΩ hgt (Fin.last N) with ⟨_, _, hv0, _, _, hw0, _, _⟩
        have hc1 : (N : ℝ) * A_amp ≤ C_hat := (le_max_left _ _).trans (le_max_right _ _)
        have hc2 : (N : ℝ) * B_w0s ≤ C_hat :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        simp only [Fin.val_last] at hv0 hw0
        exact ⟨hv0.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_pos hσ0 hδ₁])),
          hw0.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_pos hσ0 hδ₁]))⟩
      · push Not at hgt
        have heq := corrugationStepPair_eq_of_amp_zero ξ hat_μ vb 0
          (fun k ↦ (hzero_lt x hxΩ hgt k).self_of_nhds) (Fin.last N)
        dsimp only [V₀, W₀, step]; rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
        simp only [Pi.zero_apply, sub_self, abs_zero, norm_zero]
        exact ⟨by positivity, by positivity⟩
    · have heq := corrugationStepPair_eq_of_amp_zero ξ hat_μ vb 0 (fun k ↦ by
        rcases hsupp k with ⟨K_supp, hK_sub, _, hK_zero⟩
        exact hK_zero x ⟨hx, fun hmem ↦ hxΩ (hK_sub hmem)⟩) (Fin.last N)
      dsimp only [V₀, W₀, step]; rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
      simp only [Pi.zero_apply, sub_self, abs_zero, norm_zero]; exact ⟨by positivity, by positivity⟩
  have hB1_le : (2 * (Mb + 1 + B_v1 + (N : ℝ) * B_w1s)) ^ 2 ≤ K₀ * B_K :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_left (by positivity) hK₀.le)
  have hB2_le : (B_v2 + (N : ℝ) * B_w2s) * (C_hat / σ) ^ N ≤ K₀ * B_K :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_left (by positivity) hK₀.le)
  have hc12 := cutoffStageZero_c1_c2 (V₀ := V₀) (W₀ := W₀)
    (B₁ := B_v1 + (N : ℝ) * B_w1s) (B₂ := B_v2 + (N : ℝ) * B_w2s)
    (C_pow := (C_hat / σ) ^ N) (N_exp := (N : ℝ))
    (h_freq := by simpa [N] using h_freq) hσ_le1 hδ₀ hδ₁ hδ₁_le1 hlam0 hMb_pos
    (by positivity) (by positivity) (by
      dsimp [B_v2]; linarith only [show 0 ≤ 48 * (N : ℝ) * A_amp by positivity,
        show 0 ≤ (N : ℝ) * B_w2s by positivity])
    (by positivity) (by rw [← hR_N_eq]; exact one_le_pow₀ hR_ge1)
    (by simpa [add_assoc] using hB1_le) hB2_le hvb_bnd (fun x hx ↦ hcl_bnd x (subset_closure hx))
    (fun x hx hle ↦
      corrugationStepPair_congr_nhds_of_amp_zero ξ hat_μ vb 0 (hzero_lt x hx hle) (Fin.last N))
    fun x hx hgt ↦ by
      rcases hiter_on x hx hgt (Fin.last N) with ⟨_, _, _, hv1, hv2, _, hw1', hw2⟩
      simp only [Fin.val_last, hat_μ_step] at hv1 hv2 hw1' hw2; rw [hR_N_eq] at hv2 hw2
      have hpos_rn : 0 ≤ (C_hat / σ) ^ N * δ₁ ^ (-(N : ℝ)) := by positivity
      exact ⟨hv1.trans ((by dsimp [B_v1]; ring : Mb + (N : ℝ) * (4 * A_amp) = B_v1).le.trans
          (le_add_of_nonneg_right (by positivity))),
        hw1'.trans (le_add_of_nonneg_left (by positivity)),
        hv2.trans (mul_le_mul_of_nonneg_right
          ((by dsimp [B_v2]; ring : Mb + (N : ℝ) * (48 * A_amp) = B_v2).le.trans
            (le_add_of_nonneg_right (by positivity))) hpos_rn),
        hw2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hpos_rn)⟩
  refine ⟨V₀, W₀, hcont_on.1, hreg_on.1, hcont_on.2, hreg_on.2, hcl_bnd,
    fun x hx ↦ hcl_bnd x (subset_closure hx), hc12.1, hc12.2, ?_⟩
  exact cutoffStageZero_err_bdry hΩ_open hψ_cont hψ_cd hbdry hMψ_pos hψ_bnd hvb_cd3 hσ0 hσ_le1
    hδ₁ hChat (by positivity)
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    hId_decomp hξ_norm ha₀_cd (fun _ ↦ rfl) hzero₀_le
    (fun i ↦ hR_ge1.trans (le_self_pow₀ hR_ge1 (Nat.succ_ne_zero i.1))) hμ_inv
    (fun i ↦ by dsimp [hat_μ_step, hat_μ, R]; rw [pow_succ]; field_simp)
    (fun x hxΩ hxgt ↦ ⟨(hamp x hxΩ hxgt).1, (hamp x hxΩ hxgt).2.1, fun k ↦
      ⟨((hamp x hxΩ hxgt).2.2 k).1, ((hamp x hxΩ hxgt).2.2 k).2.1,
        ((hamp x hxΩ hxgt).2.2 k).2.2.1⟩⟩)
    fun x hxΩ hxgt i ↦ (hiter_on x hxΩ hxgt i.castSucc).2.2.2.2.1.trans
      (mul_le_mul_of_nonneg_right (by
        have hi : (i.1 : ℝ) ≤ N := by exact_mod_cast i.isLt.le
        simp only [Fin.val_castSucc]; dsimp [B_v2]
        exact add_le_add_right ((mul_le_mul_of_nonneg_right hi
          (by positivity : 0 ≤ 48 * A_amp)).trans_eq (by dsimp [N]; ring)) Mb)
        (pow_nonneg (zero_le_one.trans hR_ge1) _))

end StageZeroCompletion

end Papers.arxiv_2403_09356
end
end
