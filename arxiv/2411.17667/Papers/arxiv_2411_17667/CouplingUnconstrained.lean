module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.ModelDerivatives
public import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.Probability.Distributions.Gaussian.Pi

import Mathlib.Analysis.Convex.Deriv

/-!
# Unconstrained Forward Gaussian Coupling and Theorem 2

Formalizes the second-derivative concavity helpers, the unconstrained Gaussian forward coupling
`ξ_{i,k} | w ~ Normal(⟪w_k, x_i⟫, 1/ρ)`, the unconstrained Bayes densities, and **Theorem 2
(`\label{rev_coup_thm_1}`, eq. 365)** in Section 4.2 of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 345--399).

## Main declarations

- `Papers.«arxiv-2411.17667».concaveOn_of_fderiv2_nonpos` and
  `Papers.«arxiv-2411.17667».concaveOn_of_interior`.
- `Papers.«arxiv-2411.17667».forwardGaussianDensity` and
  `Papers.«arxiv-2411.17667».forwardGaussianMeasure`.
- `Papers.«arxiv-2411.17667».unconstrainedJointDensity`,
  `Papers.«arxiv-2411.17667».unconstrainedMarginalDensity`,
  `Papers.«arxiv-2411.17667».unconstrainedReverseDensity`,
  `Papers.«arxiv-2411.17667».unconstrainedReverseMeasure`.
- `Papers.«arxiv-2411.17667».isLogConcaveDensity_unconstrainedReverseDensity`: **Theorem 2**.

## Source correspondence

- Equations (347)--(360) and Theorem 2 (`\label{rev_coup_thm_1}`, eq. 365).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

/-! ### 1. Second-Derivative Concavity Helpers -/

section SecondDerivConcavity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g : E → ℝ` is `C²` on an open convex set `U` and `D²g(x)(u, u) ≤ 0` for all `x ∈ U` and
`u : E`, then `g` is `ConcaveOn ℝ U`. -/
theorem concaveOn_of_fderiv2_nonpos {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {g : E → ℝ} (hg : ContDiffOn ℝ 2 g U)
    (hd2 : ∀ x ∈ U, ∀ u : E, fderiv ℝ (fderiv ℝ g) x u u ≤ 0) :
    ConcaveOn ℝ U g := by
  refine ⟨hU_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  let v : E := y - x
  let γ : ℝ → E := fun t ↦ x + t • v
  have hγ_eq (t : ℝ) : γ t = (1 - t) • x + t • y := by
    dsimp only [γ, v]; module
  have hγ_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ U := by
    rw [hγ_eq]; exact hU_conv hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hγ_c2 : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_d1 (t : ℝ) : HasDerivAt γ v t := by
    convert ((hasDerivAt_id t).smul_const v).const_add x using 1
    · ext s; simp [γ]
    · exact (one_smul ℝ v).symm
  have hφ_c2 : ContDiffOn ℝ 2 (g ∘ γ) (Set.Icc 0 1) :=
    hg.comp hγ_c2.contDiffOn (fun t ht ↦ hγ_mem ht)
  have hφ_d2 {t : ℝ} (ht : t ∈ interior (Set.Icc (0 : ℝ) 1)) :
      deriv (deriv (g ∘ γ)) t ≤ 0 := by
    have ht_mem : γ t ∈ U := hγ_mem (interior_subset ht)
    have hg_at : ContDiffAt ℝ 2 g (γ t) := hg.contDiffAt (hU_open.mem_nhds ht_mem)
    have hd1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (g ∘ γ) (fderiv ℝ g (γ s) v) s := fun s hs ↦ by
      have hs_mem : γ s ∈ U := hγ_mem (Set.Ioo_subset_Icc_self hs)
      have hg_at_s : HasFDerivAt g (fderiv ℝ g (γ s)) (γ s) :=
        ((hg.contDiffAt (hU_open.mem_nhds hs_mem)).differentiableAt (by norm_num)).hasFDerivAt
      exact hg_at_s.comp_hasDerivAt s (hγ_d1 s)
    have hd2_at : HasDerivAt (fun s ↦ fderiv ℝ g (γ s) v)
        (fderiv ℝ (fderiv ℝ g) (γ t) v v) t :=
      (hg_at.hasFDerivAt_fderiv_apply le_rfl v).comp_hasDerivAt t (hγ_d1 t)
    have hev : deriv (g ∘ γ) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ g (γ s) v := by
      rw [interior_Icc] at ht
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hd1 s hs).deriv
    rw [hev.deriv_eq, hd2_at.deriv]
    exact hd2 (γ t) ht_mem v
  have hconc := concaveOn_of_deriv2_nonpos (convex_Icc 0 1)
    hφ_c2.continuousOn
    (hφ_c2.differentiableOn (by norm_num) |>.mono interior_subset)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      have ht_mem : γ t ∈ U := hγ_mem (Set.Ioo_subset_Icc_self ht)
      have hg_at : ContDiffAt ℝ 2 g (γ t) := hg.contDiffAt (hU_open.mem_nhds ht_mem)
      have hd1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt (g ∘ γ) (fderiv ℝ g (γ s) v) s := fun s hs ↦ by
        have hs_mem : γ s ∈ U := hγ_mem (Set.Ioo_subset_Icc_self hs)
        exact ((hg.contDiffAt (hU_open.mem_nhds hs_mem)).differentiableAt
          (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hγ_d1 s)
      have hd2_at : HasDerivAt (fun s ↦ fderiv ℝ g (γ s) v)
          (fderiv ℝ (fderiv ℝ g) (γ t) v v) t :=
        (hg_at.hasFDerivAt_fderiv_apply le_rfl v).comp_hasDerivAt t (hγ_d1 t)
      have hev : deriv (g ∘ γ) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ g (γ s) v := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hd1 s hs).deriv
      exact (hev.differentiableAt_iff.mpr hd2_at.differentiableAt).differentiableWithinAt)
    (fun t ht ↦ hφ_d2 ht)
  have hc := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha_pos.le (by linarith : 0 ≤ 1 - a) (by ring)
  simp only [Function.comp_apply, γ, zero_smul, add_zero, one_smul, smul_eq_mul] at hc
  have hxy : x + (y - x) = y := add_sub_cancel x y
  have harg : x + (a * 0 + (1 - a) * 1) • v = γ (1 - a) := by
    dsimp only [γ]; congr 1; simp
  rw [hxy, harg, hγ_eq] at hc
  have h1a : 1 - (1 - a) = a := by ring
  rw [h1a] at hc
  simpa only [smul_eq_mul] using hc

/-- Extending `ConcaveOn ℝ (interior S) g` to `ConcaveOn ℝ S g` when `S` is convex with nonempty
interior and `g` is continuous on `S`. -/
theorem concaveOn_of_interior {S : Set E} (hS_conv : Convex ℝ S)
    (hint : (interior S).Nonempty) {g : E → ℝ} (hg_cont : ContinuousOn g S)
    (hg_conc : ConcaveOn ℝ (interior S) g) :
    ConcaveOn ℝ S g := by
  obtain ⟨z₀, hz₀⟩ := hint
  refine ⟨hS_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let xSeq : ℕ → E := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) • x + (1 / ((n : ℝ) + 2)) • z₀
  let ySeq : ℕ → E := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) • y + (1 / ((n : ℝ) + 2)) • z₀
  have hpos2 (n : ℕ) : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hxSeq_mem (n : ℕ) : xSeq n ∈ interior S :=
    hS_conv.combo_self_interior_mem_interior hx hz₀
      (sub_nonneg.mpr ((div_le_one (hpos2 n)).mpr (by linarith))) (by positivity) (by ring)
  have hySeq_mem (n : ℕ) : ySeq n ∈ interior S :=
    hS_conv.combo_self_interior_mem_interior hy hz₀
      (sub_nonneg.mpr ((div_le_one (hpos2 n)).mpr (by linarith))) (by positivity) (by ring)
  have hlim_r : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    convert h1.comp (tendsto_add_atTop_nat 1) using 1
    ext n; simp [Nat.cast_add]; ring
  have hlim_x : Tendsto xSeq atTop (𝓝 x) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_r).smul
      (tendsto_const_nhds (x := x))).add (hlim_r.smul (tendsto_const_nhds (x := z₀)))
    simpa [xSeq] using h
  have hlim_y : Tendsto ySeq atTop (𝓝 y) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_r).smul
      (tendsto_const_nhds (x := y))).add (hlim_r.smul (tendsto_const_nhds (x := z₀)))
    simpa [ySeq] using h
  have hlim_c : Tendsto (fun n : ℕ ↦ a • xSeq n + b • ySeq n) atTop (𝓝 (a • x + b • y)) :=
    (tendsto_const_nhds.smul hlim_x).add (tendsto_const_nhds.smul hlim_y)
  have hgx : Tendsto (fun n ↦ g (xSeq n)) atTop (𝓝 (g x)) :=
    (hg_cont x hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_x
        (Filter.Eventually.of_forall fun n ↦ interior_subset (hxSeq_mem n)))
  have hgy : Tendsto (fun n ↦ g (ySeq n)) atTop (𝓝 (g y)) :=
    (hg_cont y hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_y
        (Filter.Eventually.of_forall fun n ↦ interior_subset (hySeq_mem n)))
  have hgc : Tendsto (fun n ↦ g (a • xSeq n + b • ySeq n)) atTop (𝓝 (g (a • x + b • y))) :=
    (hg_cont (a • x + b • y) (hS_conv hx hy ha hb hab)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_c
        (Filter.Eventually.of_forall fun n ↦
          interior_subset (hg_conc.1 (hxSeq_mem n) (hySeq_mem n) ha hb hab)))
  exact le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.mul hgx).add (tendsto_const_nhds.mul hgy)) hgc
    (Filter.Eventually.of_forall fun n ↦ hg_conc.2 (hxSeq_mem n) (hySeq_mem n) ha hb hab)

end SecondDerivConcavity

/-! ### 2. Unconstrained Gaussian Forward Coupling and Theorem 2 (`\label{rev_coup_thm_1}`) -/

section UnconstrainedCoupling

/-- Unconstrained Gaussian forward density `p(ξ | w)` (`eqs. 347--351`): conditionally independent
`Normal(⟪w_k, x_i⟫, 1/ρ)` across `(i, k) ∈ Fin N × Fin K`. -/
def forwardGaussianDensity {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (ξ : EuclideanSpace ℝ (Fin N × Fin K)) : ℝ :=
  ∏ i : Fin N, ∏ k : Fin K,
    gaussianPDFReal ⟪neuronBlock k w, x i⟫ (Real.toNNReal (1 / ρ)) (ξ (i, k))

theorem forwardGaussianDensity_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    forwardGaussianDensity x ρ w ξ = ∏ i : Fin N, ∏ k : Fin K,
      gaussianPDFReal ⟪neuronBlock k w, x i⟫ (Real.toNNReal (1 / ρ)) (ξ (i, k)) := rfl

theorem forwardGaussianDensity_nonneg {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    0 ≤ forwardGaussianDensity x ρ w ξ :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _

theorem forwardGaussianDensity_pos {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) (w : EuclideanSpace ℝ (Fin K × Fin d))
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    0 < forwardGaussianDensity x ρ w ξ := by
  have hv : Real.toNNReal (1 / ρ) ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  exact Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ gaussianPDFReal_pos _ _ _ hv

/-- Closed-form exponential representation of `forwardGaussianDensity` (`eq. 351`). -/
theorem forwardGaussianDensity_eq_rpow_exp {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) (w : EuclideanSpace ℝ (Fin K × Fin d))
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    forwardGaussianDensity x ρ w ξ =
      (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
        Real.exp (-(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hv_coe : (Real.toNNReal (1 / ρ) : ℝ) = ρ⁻¹ := by
    rw [Real.coe_toNNReal _ (by positivity), one_div]
  have hterm (i : Fin N) (k : Fin K) :
      gaussianPDFReal ⟪neuronBlock k w, x i⟫ (Real.toNNReal (1 / ρ)) (ξ (i, k)) =
        (ρ / (2 * π)) ^ ((1 : ℝ) / 2) *
          Real.exp (-(ρ / 2) * (ξ (i, k) - ⟪neuronBlock k w, x i⟫) ^ 2) := by
    rw [gaussianPDFReal, hv_coe]
    have hsqrt : (√(2 * π * ρ⁻¹))⁻¹ = (ρ / (2 * π)) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hρ.le, Real.sqrt_mul hpi.le,
        Real.sqrt_inv, div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
    have hexp : -(ξ (i, k) - ⟪neuronBlock k w, x i⟫) ^ 2 / (2 * ρ⁻¹) =
        -(ρ / 2) * (ξ (i, k) - ⟪neuronBlock k w, x i⟫) ^ 2 := by
      field_simp [hρ.ne']
    rw [hsqrt, hexp]
  rw [forwardGaussianDensity_def]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum]
  have hpow : (((ρ / (2 * π)) ^ ((1 : ℝ) / 2)) ^ K) ^ N =
      (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hnorm : ‖ξ - dataLinearMap x w‖ ^ 2 =
      ∑ i : Fin N, ∑ k : Fin K, (ξ (i, k) - ⟪neuronBlock k w, x i⟫) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.sub_apply, dataLinearMap_apply]
    exact Fintype.sum_prod_type _
  rw [hpow, hnorm]

theorem continuous_forwardGaussianDensity_left {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    Continuous (fun w ↦ forwardGaussianDensity x ρ w ξ) := by
  simp_rw [fun w ↦ forwardGaussianDensity_eq_rpow_exp x hρ w ξ]
  fun_prop

theorem continuous_forwardGaussianDensity_right {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    Continuous (forwardGaussianDensity x ρ w) := by
  rw [show forwardGaussianDensity x ρ w = fun ξ ↦
    (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
      Real.exp (-(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2) from
    funext (forwardGaussianDensity_eq_rpow_exp x hρ w)]
  fun_prop

/-- Unconstrained forward Gaussian probability measure `P(· | w)` on
`EuclideanSpace ℝ (Fin N × Fin K)`. -/
def forwardGaussianMeasure {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) : Measure (EuclideanSpace ℝ (Fin N × Fin K)) :=
  (Measure.pi fun p : Fin N × Fin K ↦
    gaussianReal ⟪neuronBlock p.2 w, x p.1⟫ (Real.toNNReal (1 / ρ))).map (WithLp.toLp 2)

instance instIsProbabilityMeasureForwardGaussianMeasure {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    IsProbabilityMeasure (forwardGaussianMeasure x ρ w) := by
  dsimp only [forwardGaussianMeasure]
  infer_instance

theorem forwardGaussianMeasure_eq_withDensity {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    forwardGaussianMeasure x ρ w =
      volume.withDensity (fun ξ ↦ ENNReal.ofReal (forwardGaussianDensity x ρ w ξ)) := by
  have hv : Real.toNNReal (1 / ρ) ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hfac (p : Fin N × Fin K) :
      gaussianReal ⟪neuronBlock p.2 w, x p.1⟫ (Real.toNNReal (1 / ρ)) =
        volume.withDensity (fun t ↦ ENNReal.ofReal
          (gaussianPDFReal ⟪neuronBlock p.2 w, x p.1⟫ (Real.toNNReal (1 / ρ)) t)) := by
    rw [gaussianReal_of_var_ne_zero _ hv, gaussianPDF_def]
  have hpi : (Measure.pi fun p : Fin N × Fin K ↦
      gaussianReal ⟪neuronBlock p.2 w, x p.1⟫ (Real.toNNReal (1 / ρ))) =
      (Measure.pi fun _ : Fin N × Fin K ↦ (volume : Measure ℝ)).withDensity
        (fun f ↦ ENNReal.ofReal (∏ p : Fin N × Fin K,
          gaussianPDFReal ⟪neuronBlock p.2 w, x p.1⟫ (Real.toNNReal (1 / ρ)) (f p))) := by
    simp_rw [hfac]
    rw [TauCeti.pi_withDensity (fun _ : Fin N × Fin K ↦ (volume : Measure ℝ)) fun p ↦
      (measurable_gaussianPDFReal _ _).ennreal_ofReal]
    exact withDensity_congr_ae (ae_of_all _ fun f ↦
      (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _).symm)
  let e := MeasurableEquiv.toLp 2 (Fin N × Fin K → ℝ)
  have hvol : (Measure.pi fun _ : Fin N × Fin K ↦ (volume : Measure ℝ)).map e = volume :=
    (PiLp.volume_preserving_toLp (Fin N × Fin K)).map_eq
  have he_coe : (WithLp.toLp 2 : (Fin N × Fin K → ℝ) → EuclideanSpace ℝ (Fin N × Fin K)) = ⇑e := rfl
  rw [forwardGaussianMeasure, hpi, he_coe]
  ext s hs
  have hm : Measurable (forwardGaussianDensity x ρ w) :=
    (continuous_forwardGaussianDensity_right x hρ w).measurable
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← hvol,
    setLIntegral_map hs hm.ennreal_ofReal e.measurable]
  refine setLIntegral_congr_fun (e.measurable hs) fun f _ ↦ ?_
  congr 1
  simp only [e, MeasurableEquiv.coe_toLp, forwardGaussianDensity_def]
  exact Fintype.prod_prod_type fun p : Fin N × Fin K ↦
    gaussianPDFReal ⟪neuronBlock p.2 w, x p.1⟫ (Real.toNNReal (1 / ρ)) (f p)

theorem integral_forwardGaussianDensity_eq_one {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    ∫ ξ, forwardGaussianDensity x ρ w ξ = 1 := by
  have huniv := (instIsProbabilityMeasureForwardGaussianMeasure x ρ w).measure_univ
  rw [forwardGaussianMeasure_eq_withDensity x hρ w, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  have hnn := forwardGaussianDensity_nonneg x ρ w
  have hint : Integrable (forwardGaussianDensity x ρ w) volume := by
    refine ⟨(continuous_forwardGaussianDensity_right x hρ w).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hl : (∫⁻ ξ, ‖forwardGaussianDensity x ρ w ξ‖ₑ) = 1 := by
      simpa only [Real.eNorm_eq_ofReal (hnn _)] using huniv
    rw [hl]; exact ENNReal.one_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)
  rw [huniv, ← ENNReal.ofReal_one] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp hof

/-- Unconstrained joint density `p(w, ξ) = p(w) * p(ξ | w)` (`eq. 355`). -/
def unconstrainedJointDensity {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ : ℝ) (w : EuclideanSpace ℝ (Fin K × Fin d))
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) : ℝ :=
  posteriorDensity x y c ψ β w * forwardGaussianDensity x ρ w ξ

/-- Unconstrained marginal density `p(ξ) = ∫ p(w, ξ) dw` (`eq. 359`). -/
def unconstrainedMarginalDensity {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) : ℝ :=
  ∫ w, unconstrainedJointDensity x y c ψ β ρ w ξ

/-- Unconstrained reverse conditional density `p(w | ξ) = p(w, ξ) / p(ξ)` (`eq. 359`). -/
def unconstrainedReverseDensity {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (w : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  unconstrainedJointDensity x y c ψ β ρ w ξ / unconstrainedMarginalDensity x y c ψ β ρ ξ

/-- Unconstrained reverse conditional probability measure `P(· | ξ)`. -/
def unconstrainedReverseMeasure {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) : Measure (EuclideanSpace ℝ (Fin K × Fin d)) :=
  (posteriorMeasure x y c ψ β).tilted (fun w ↦ -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2)

theorem unconstrainedJointDensity_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    unconstrainedJointDensity x y c ψ β ρ w ξ =
      posteriorDensity x y c ψ β w * forwardGaussianDensity x ρ w ξ := rfl

theorem unconstrainedMarginalDensity_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    unconstrainedMarginalDensity x y c ψ β ρ ξ =
      ∫ w, unconstrainedJointDensity x y c ψ β ρ w ξ := rfl

theorem unconstrainedReverseDensity_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    unconstrainedReverseDensity x y c ψ β ρ ξ w =
      unconstrainedJointDensity x y c ψ β ρ w ξ /
        unconstrainedMarginalDensity x y c ψ β ρ ξ := rfl

theorem unconstrainedReverseMeasure_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    unconstrainedReverseMeasure x y c ψ β ρ ξ =
      (posteriorMeasure x y c ψ β).tilted
        (fun w ↦ -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2) := rfl

/-- Second Fréchet derivative quadratic form of `w ↦ -(ρ / 2) * ‖ξ - X w‖ ^ 2` (`eq. 377`). -/
theorem fderiv_fderiv_neg_half_mul_norm_sq_apply {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (w u : EuclideanSpace ℝ (Fin K × Fin d)) :
    fderiv ℝ (fderiv ℝ (fun v ↦ -(ρ / 2) * ‖ξ - dataLinearMap x v‖ ^ 2)) w u u =
      -ρ * ∑ k : Fin K, ∑ i : Fin N, ⟪neuronBlock k u, x i⟫ ^ 2 := by
  let A : EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin K) :=
    dataLinearMap x
  have hc2 : ContDiff ℝ 2 (fun z ↦ -(ρ / 2) * ‖ξ - A z‖ ^ 2) :=
    contDiff_const.mul ((contDiff_const.sub A.contDiff).norm_sq ℝ)
  have h1 (v : EuclideanSpace ℝ (Fin K × Fin d)) :
      HasFDerivAt (fun z ↦ -(ρ / 2) * ‖ξ - A z‖ ^ 2)
        (((-ρ) • (innerSL ℝ (ξ - A v)).comp (-A))) v := by
    have hsub : HasFDerivAt (fun z ↦ ξ - A z) (-A) v := A.hasFDerivAt.const_sub ξ
    have hnorm := hsub.norm_sq
    refine (hnorm.const_mul (-(ρ / 2))).congr_fderiv ?_
    ext z
    simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun v ↦ fderiv ℝ (fun z ↦ -(ρ / 2) * ‖ξ - A z‖ ^ 2) v u)
      ((-ρ) • ((innerSL ℝ (A u)).comp A)) w := by
    have heq : (fun v ↦ fderiv ℝ (fun z ↦ -(ρ / 2) * ‖ξ - A z‖ ^ 2) v u) =
        fun v ↦ (-ρ) * ⟪ξ, -A u⟫ + (-ρ) * ⟪A v, A u⟫ := by
      ext v
      rw [(h1 v).fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
        innerSL_apply_apply, smul_eq_mul, inner_sub_left, inner_neg_right]
      ring
    rw [heq]
    have hlin_eq : (fun v ↦ (-ρ) * ⟪ξ, -A u⟫ + (-ρ) * ⟪A v, A u⟫) =
        fun v ↦ (-ρ) * ⟪ξ, -A u⟫ + (((-ρ) • ((innerSL ℝ (A u)).comp A)) v) := by
      ext v; simp [real_inner_comm]
    rw [hlin_eq]
    exact (((innerSL ℝ (A u)).comp A).hasFDerivAt.const_mul (-ρ)).const_add ((-ρ) * ⟪ξ, -A u⟫)
  have h2_eval : HasFDerivAt (fun v ↦ fderiv ℝ (fun z ↦ -(ρ / 2) * ‖ξ - A z‖ ^ 2) v u)
      (fderiv ℝ (fun z ↦ -(ρ / 2) * ‖ξ - A z‖ ^ 2) w ∘L 0 +
        (fderiv ℝ (fderiv ℝ (fun z ↦ -(ρ / 2) * ‖ξ - A z‖ ^ 2)) w).flip u) w :=
    (hc2.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt.hasFDerivAt.clm_apply
      (hasFDerivAt_const u w)
  have h2_eq := h2_eval.unique h2
  have h2_eval_u := congr_arg (fun L : EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ ↦ L u) h2_eq
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply] at h2_eval_u
  change ((fderiv ℝ (fderiv ℝ (fun z ↦ -(ρ / 2) * ‖ξ - A z‖ ^ 2)) w) u) u = _
  rw [h2_eval_u]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq, A, norm_sq_dataLinearMap]
  rw [Finset.sum_comm]

/-- **Theorem 2 (`\label{rev_coup_thm_1}`, eq. 365)**: For `ρ ≥ ρ_0 = a₂ β C_N V / K`, the
unconstrained reverse conditional density `p(w | ξ)` is log-concave for every `ξ ∈ ℝ^{NK}`. -/
theorem isLogConcaveDensity_unconstrainedReverseDensity {N K d : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {y : Fin N → ℝ} {c : Fin K → ℝ}
    {ψ : ℝ → ℝ} {a₀ a₂ β V ρ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 ≤ V) (hρ : 0 < ρ)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₂ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 2 ψ t| ≤ a₂)
    (hρ_ge : rhoBase a₂ β (residualBound y a₀ V) V K ≤ ρ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    IsLogConcaveDensity (unconstrainedReverseDensity x y c ψ β ρ ξ) := by
  classical
  have hψ_cont : Continuous ψ := hψ.continuous
  have := isProbabilityMeasure_posteriorMeasure x y c hψ_cont β
  let g : EuclideanSpace ℝ (Fin K × Fin d) → ℝ :=
    fun w ↦ -β * sqLoss x y c ψ w - (ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2
  have hg_c2 : ContDiff ℝ 2 g :=
    (contDiff_const.mul (contDiff_sqLoss x y c hψ)).sub
      (contDiff_const.mul ((contDiff_const.sub (dataLinearMap x).contDiff).norm_sq ℝ))
  let q : EuclideanSpace ℝ (Fin K × Fin d) → ℝ :=
    fun w ↦ -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2
  have hq_cont : Continuous q := by fun_prop
  have hq_int : Integrable (fun w ↦ Real.exp (q w)) (posteriorMeasure x y c ψ β) := by
    obtain ⟨M, hM⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn
      (Real.continuous_exp.comp hq_cont).continuousOn
    refine Integrable.of_mem_Icc (-M) M
      (Real.continuous_exp.comp hq_cont).measurable.aemeasurable ?_
    filter_upwards [ae_mem_productL1Ball_posteriorMeasure x y c ψ β] with w hw
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM w hw)
  let Zξ : ℝ := ∫ w, Real.exp (q w) ∂posteriorMeasure x y c ψ β
  have hZξ_pos : 0 < Zξ := integral_exp_pos hq_int
  have hZξ_eq : unconstrainedMarginalDensity x y c ψ β ρ ξ =
      (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) * Zξ := by
    dsimp only [Zξ, unconstrainedMarginalDensity, unconstrainedJointDensity]
    simp_rw [posteriorDensity_def]
    rw [posteriorMeasure_def, integral_tilted]
    simp_rw [smul_eq_mul, ← posteriorNormConst_eq_integral_prior]
    rw [continuousPriorMeasure_def, Convex.integral_uniformBodyMeasure_eq, smul_eq_mul,
      ← integral_const_mul, ← integral_indicator (measurableSet_productL1Ball K d),
      ← integral_const_mul]
    congr 1; ext w
    by_cases hw : w ∈ productL1Ball K d
    · rw [Set.indicator_of_mem hw, posteriorUnnormDensity_of_mem x y c ψ β hw,
        forwardGaussianDensity_eq_rpow_exp x hρ w ξ]
      dsimp only [q]
      ring
    · rw [Set.indicator_of_notMem hw,
        posteriorUnnormDensity_of_notMem x y c ψ β hw, zero_div, zero_mul, mul_zero]
  have hm_pos : 0 < unconstrainedMarginalDensity x y c ψ β ρ ξ := by
    rw [hZξ_eq]; positivity
  have hrev_eq (w : EuclideanSpace ℝ (Fin K × Fin d)) :
      unconstrainedReverseDensity x y c ψ β ρ ξ w =
        if w ∈ productL1Ball K d then
          ((volume.real (productL1Ball K d))⁻¹ / (posteriorNormConst x y c ψ β * Zξ)) *
            Real.exp (g w)
        else 0 := by
    dsimp only [unconstrainedReverseDensity, unconstrainedJointDensity]
    rw [hZξ_eq]
    by_cases hw : w ∈ productL1Ball K d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, posteriorDensity_of_mem x y c ψ β hw,
        forwardGaussianDensity_eq_rpow_exp x hρ w ξ]
      dsimp only [g]
      rw [Real.exp_sub]
      have hpow_ne : (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) ≠ 0 := by positivity
      field_simp [hpow_ne, (posteriorNormConst_pos x y c hψ_cont β).ne', hZξ_pos.ne']
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, posteriorDensity_of_notMem x y c ψ β hw,
        zero_mul, zero_div]
  have hprob_dens : InformationTheory.IsProbabilityDensity
      (unconstrainedReverseDensity x y c ψ β ρ ξ) := by
    refine ⟨fun w ↦ div_nonneg (mul_nonneg (posteriorDensity_nonneg x y c ψ β w)
      (forwardGaussianDensity_nonneg x ρ w ξ)) hm_pos.le, ?_, ?_⟩
    · have hind : unconstrainedReverseDensity x y c ψ β ρ ξ =
          (productL1Ball K d).indicator (fun w ↦
            ((volume.real (productL1Ball K d))⁻¹ / (posteriorNormConst x y c ψ β * Zξ)) *
              Real.exp (g w)) := by
        ext w; rw [hrev_eq]; by_cases hw : w ∈ productL1Ball K d <;> simp [hw]
      rw [hind, integrable_indicator_iff (measurableSet_productL1Ball K d)]
      exact (continuous_const.mul (Real.continuous_exp.comp
        hg_c2.continuous)).continuousOn.integrableOn_compact
        (isCompact_productL1Ball K d)
    · rw [show unconstrainedReverseDensity x y c ψ β ρ ξ = fun w ↦
          unconstrainedJointDensity x y c ψ β ρ w ξ /
            unconstrainedMarginalDensity x y c ψ β ρ ξ from
        funext fun w ↦ rfl, integral_div, ← unconstrainedMarginalDensity]
      exact div_self hm_pos.ne'
  rw [isLogConcaveDensity_iff_concaveOn_log]
  have hsupp : Function.support (unconstrainedReverseDensity x y c ψ β ρ ξ) =
    productL1Ball K d := by
    ext w
    rw [Function.mem_support, hrev_eq]
    by_cases hw : w ∈ productL1Ball K d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      simp only [ne_eq, mul_eq_zero, div_eq_zero_iff, inv_eq_zero,
        (volume_real_pos_productL1Ball K d).ne', (posteriorNormConst_pos x y c hψ_cont β).ne',
        hZξ_pos.ne', (Real.exp_pos _).ne', or_self, not_false_eq_true, true_iff]
      exact hw
    · simp [hw]
  refine ⟨hprob_dens, hsupp ▸ convex_productL1Ball K d, ?_⟩
  rw [hsupp]
  have hd2_int : ∀ w ∈ interior (productL1Ball K d), ∀ u : EuclideanSpace ℝ (Fin K × Fin d),
      fderiv ℝ (fderiv ℝ g) w u u ≤ 0 := by
    intro w hw u
    have hw_ball : w ∈ productL1Ball K d := interior_subset hw
    have hg_split : g = (fun v ↦ -β * sqLoss x y c ψ v) +
        (fun v ↦ -(ρ / 2) * ‖ξ - dataLinearMap x v‖ ^ 2) := by
      ext v; simp [g, sub_eq_add_neg]
    have hc2_1 : ContDiff ℝ 2 (fun v ↦ -β * sqLoss x y c ψ v) :=
      contDiff_const.mul (contDiff_sqLoss x y c hψ)
    have hc2_2 : ContDiff ℝ 2 (fun v ↦ -(ρ / 2) * ‖ξ - dataLinearMap x v‖ ^ 2) :=
      contDiff_const.mul ((contDiff_const.sub (dataLinearMap x).contDiff).norm_sq ℝ)
    have hev_d1 : fderiv ℝ g =ᶠ[𝓝 w]
        fun v ↦ fderiv ℝ (fun z ↦ -β * sqLoss x y c ψ z) v +
          fderiv ℝ (fun z ↦ -(ρ / 2) * ‖ξ - dataLinearMap x z‖ ^ 2) v :=
      Filter.Eventually.of_forall fun v ↦ by
        rw [hg_split]
        exact fderiv_add (hc2_1.differentiable (by norm_num) v)
          (hc2_2.differentiable (by norm_num) v)
    have hd2_add : fderiv ℝ (fderiv ℝ g) w u u =
        fderiv ℝ (fderiv ℝ (fun z ↦ -β * sqLoss x y c ψ z)) w u u +
          fderiv ℝ (fderiv ℝ (fun z ↦ -(ρ / 2) * ‖ξ - dataLinearMap x z‖ ^ 2)) w u u := by
      have hsum_fn : (fun v ↦ fderiv ℝ (fun z ↦ -β * sqLoss x y c ψ z) v +
          fderiv ℝ (fun z ↦ -(ρ / 2) * ‖ξ - dataLinearMap x z‖ ^ 2) v) =
          (fderiv ℝ fun z ↦ -β * sqLoss x y c ψ z) +
            (fderiv ℝ fun z ↦ -(ρ / 2) * ‖ξ - dataLinearMap x z‖ ^ 2) := rfl
      rw [hev_d1.fderiv_eq, hsum_fn,
        fderiv_add (hc2_1.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt
          (hc2_2.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt]
      simp
    rw [hd2_add, fderiv_fderiv_neg_mul_sqLoss_apply x y c hψ β w u,
      fderiv_fderiv_neg_half_mul_norm_sq_apply x ρ ξ w u]
    have hterm1 : -β * ∑ i : Fin N,
        (∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k w, x i⟫ * ⟪neuronBlock k u, x i⟫) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hterm2 : β * ∑ i : Fin N, residual x y c ψ w i *
        ∑ k : Fin K, c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫ * ⟪neuronBlock k u, x i⟫ ^ 2 +
        -ρ * ∑ k : Fin K, ∑ i : Fin N, ⟪neuronBlock k u, x i⟫ ^ 2 ≤ 0 := by
      have hswap : ∑ i : Fin N, residual x y c ψ w i *
          ∑ k : Fin K, c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫ * ⟪neuronBlock k u, x i⟫ ^ 2 =
          ∑ k : Fin K, ∑ i : Fin N,
            residual x y c ψ w i * c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫ *
              ⟪neuronBlock k u, x i⟫ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_nonpos fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hinner_mem : ⟪neuronBlock k w, x i⟫ ∈ Set.Icc (-1 : ℝ) 1 :=
        abs_le.mp (abs_inner_le_one_of_mem_productL1Ball hw_ball k (hx i))
      have hVN : 0 ≤ residualBound y a₀ V :=
        residualBound_nonneg y ((abs_nonneg _).trans (hψ₀ _ hinner_mem)) hV
      have hres : |residual x y c ψ w i| ≤ residualBound y a₀ V :=
        abs_residual_le_residualBound y hw_ball hx hV hc hψ₀ i
      have hd2_bound : |iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫| ≤ a₂ := hψ₂ _ hinner_mem
      have ha₂ : 0 ≤ a₂ := (abs_nonneg _).trans hd2_bound
      have hprod_le : β * (residual x y c ψ w i * c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫) ≤
          rhoBase a₂ β (residualBound y a₀ V) V K := by
        have habs : |residual x y c ψ w i * c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫| ≤
            residualBound y a₀ V * (V / (K : ℝ)) * a₂ := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul hres (hc k) (abs_nonneg _) hVN)
            hd2_bound (abs_nonneg _) (by positivity)
        calc β * (residual x y c ψ w i * c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫)
            ≤ β * |residual x y c ψ w i * c k * iteratedDeriv 2 ψ ⟪neuronBlock k w, x i⟫| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hβ.le
          _ ≤ β * (residualBound y a₀ V * (V / (K : ℝ)) * a₂) :=
              mul_le_mul_of_nonneg_left habs hβ.le
          _ = rhoBase a₂ β (residualBound y a₀ V) V K := by rw [rhoBase_def]; ring
      nlinarith [sq_nonneg ⟪neuronBlock k u, x i⟫]
    linarith
  have hg_conc : ConcaveOn ℝ (productL1Ball K d) g :=
    concaveOn_of_interior (convex_productL1Ball K d) ⟨0, zero_mem_interior_productL1Ball K d⟩
      hg_c2.continuous.continuousOn
      (concaveOn_of_fderiv2_nonpos isOpen_interior (convex_productL1Ball K d).interior
        hg_c2.contDiffOn hd2_int)
  let C₀ : ℝ :=
    Real.log ((volume.real (productL1Ball K d))⁻¹ / (posteriorNormConst x y c ψ β * Zξ))
  have hlog_eq : Set.EqOn (Real.log ∘ unconstrainedReverseDensity x y c ψ β ρ ξ)
      (fun w ↦ g w + C₀) (productL1Ball K d) := fun w hw ↦ by
    rw [Function.comp_apply, hrev_eq w, ite_eq_left_iff.mpr fun h ↦ absurd hw h]
    have hpos_c : 0 < (volume.real (productL1Ball K d))⁻¹ / (posteriorNormConst x y c ψ β * Zξ) :=
      div_pos (inv_pos.mpr (volume_real_pos_productL1Ball K d))
        (mul_pos (posteriorNormConst_pos x y c hψ_cont β) hZξ_pos)
    rw [Real.log_mul hpos_c.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]
  exact (hg_conc.add (concaveOn_const C₀ (convex_productL1Ball K d))).congr hlog_eq.symm

end UnconstrainedCoupling

end Papers.arxiv_2411_17667

end
