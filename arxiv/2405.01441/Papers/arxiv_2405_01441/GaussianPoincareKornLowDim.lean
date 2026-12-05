module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.GaussianConvolutionApprox

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Low-Dimensional Gaussian Poincaré--Korn Inequality and Sharp Constants

Triviality of $\mathcal{A}$ in dimensions $\le 1$, scalar Gaussian Poincaré inequality for
$H^1(\gamma)$ functions via bump-function convolution and radial cutoff, and the exact
low-dimensional Gaussian Poincaré--Korn constants $C_{PK}(\gamma) = 1/2$ ($\dim E = 1$) and
$C_{PK}(\gamma) = 0$ ($\dim E = 0$), establishing sharpness of the threshold $\dim E \ge 2$ in
Thomas A. Courtade and Max Fathi, *Stability of the Poincaré--Korn inequality*
(`arXiv:2405.01441v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2405_01441.antisymCLMSubmodule_eq_bot_of_finrank_le_one`:
  `antisymCLMSubmodule E = ⊥` when `Module.finrank ℝ E ≤ 1`.
- `Papers.arxiv_2405_01441.poincareKornInequality_stdGaussian_of_finrank_le_one`:
  `PoincareKornInequality (stdGaussian E) (1 / 2)` when `Module.finrank ℝ E ≤ 1`.
- `Papers.arxiv_2405_01441.poincareKornConstant_stdGaussian_of_finrank_eq_one`:
  `poincareKornConstant (stdGaussian E) = ENNReal.ofReal (1 / 2)` when `Module.finrank ℝ E = 1`.
- `Papers.arxiv_2405_01441.poincareKornConstant_stdGaussian_of_finrank_eq_zero`:
  `poincareKornConstant (stdGaussian E) = 0` when `Module.finrank ℝ E = 0`.

## Source correspondence

- Section 1 (`main.tex` lines 105--110, Proposition 1 Part A): contrast with $n \le 1$ showing why
  $n \ge 2$ is necessary for $C_{PK}(\gamma) = 1$.

## Formalization Notes

See `Papers/arxiv_2405_01441/PoincareKorn.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Convolution ENNReal InnerProductSpace NNReal RealInnerProductSpace

section LowDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Low-dimensional triviality of $\mathcal{A}$**: when $\dim E \le 1$, every antisymmetric
continuous linear endomorphism of $E$ vanishes ($\mathcal{A} = \{0\}$). -/
theorem antisymCLMSubmodule_eq_bot_of_finrank_le_one (hfin : Module.finrank ℝ E ≤ 1) :
    antisymCLMSubmodule E = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  rw [Submodule.mem_bot]
  let b := stdOrthonormalBasis ℝ E
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [zero_apply, ← b.sum_repr v, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul]
  suffices h0 : A (b j) = 0 by simp [h0]
  have hcoeff : ∀ k : Fin (Module.finrank ℝ E), ⟪b k, A (b j)⟫_ℝ = 0 := by
    intro k
    have hjk : k = j := Fin.ext (by omega)
    subst hjk
    rw [real_inner_comm]
    exact inner_self_eq_zero_of_mem_antisymCLMSubmodule hA (b k)
  rw [← b.sum_repr' (A (b j))]
  simp [hcoeff]

private lemma fderiv_convolution_scalar {ρ g : E → ℝ}
    (hρ_cd : ContDiff ℝ 1 ρ) (hρ_cs : HasCompactSupport ρ)
    (hg_diff : Differentiable ℝ g) (_hg_cs : HasCompactSupport g)
    (hdg_vol : Integrable (fderiv ℝ g) volume) (x₀ : E) :
    fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀ =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ g) x₀ := by
  have hg_loc : LocallyIntegrable g volume := hg_diff.continuous.locallyIntegrable
  have hfd_left :=
    (hρ_cs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hρ_cd.of_le (by simp)) hg_loc x₀).fderiv
  obtain ⟨Bρ, hBρ⟩ := hρ_cs.exists_bound_of_continuous hρ_cd.continuous
  have hrhs_conv :
      ConvolutionExistsAt ρ (fderiv ℝ g) x₀ (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    hρ_cs.convolutionExists_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hρ_cd.continuous
      hdg_vol.locallyIntegrable x₀
  have hrhs_int_conv : Integrable (fun t ↦ ρ t • fderiv ℝ g (x₀ - t)) volume := by
    simpa [ContinuousLinearMap.lsmul_apply] using hrhs_conv.integrable
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hlhs_v :
      fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x₀ v =
        ∫ y, (fderiv ℝ ρ (x₀ - y) v) * g y ∂volume := by
    have hflip_eq : (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)).precompL E).flip =
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip.precompR E := by
      ext; rfl
    rw [hfd_left, ← convolution_flip, hflip_eq,
      convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip
        hg_loc (hρ_cs.fderiv ℝ) (hρ_cd.continuous_fderiv one_ne_zero) x₀ v,
      convolution_def]
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      mul_comm]
  have hrhs_v :
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ g) x₀ v =
        ∫ y, ρ (x₀ - y) * (fderiv ℝ g y v) ∂volume := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [ContinuousLinearMap.integral_apply hrhs_int_conv v]
    simpa [sub_sub_cancel, smul_eq_mul] using
      (integral_sub_left_eq_self (fun t ↦ ρ t • fderiv ℝ g (x₀ - t) v) volume x₀).symm
  rw [hlhs_v, hrhs_v]
  by_cases hv : v = 0
  · subst hv; simp
  · let G : E → E := fun y ↦ g y • v
    have hG_diff : Differentiable ℝ G := hg_diff.smul_const v
    have hG_fd (y : E) : fderiv ℝ G y = (fderiv ℝ g y).smulRight v :=
      ((hg_diff y).hasFDerivAt.smul_const v).fderiv
    have hsym_G_loc : LocallyIntegrable (symGrad G) volume := by
      have hsym_int : Integrable (symGrad G) volume := by
        refine (hdg_vol.norm.const_mul ‖v‖).mono' (measurable_symGrad G).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        calc ‖symGrad G y‖ ≤ ‖fderiv ℝ G y‖ := by
              rw [symGrad_def, TauCeti.PDE.symPartL_apply, norm_smul,
                Real.norm_of_nonneg (by positivity)]
              have h1 : ‖fderiv ℝ G y + ContinuousLinearMap.adjoint (fderiv ℝ G y)‖ ≤
                  2 * ‖fderiv ℝ G y‖ := by
                calc ‖fderiv ℝ G y + ContinuousLinearMap.adjoint (fderiv ℝ G y)‖
                    ≤ ‖fderiv ℝ G y‖ + ‖ContinuousLinearMap.adjoint (fderiv ℝ G y)‖ :=
                      norm_add_le _ _
                  _ = 2 * ‖fderiv ℝ G y‖ := by rw [LinearIsometryEquiv.norm_map]; ring
              linarith
          _ = ‖(fderiv ℝ g y).smulRight v‖ := by rw [hG_fd]
          _ ≤ ‖fderiv ℝ g y‖ * ‖v‖ := (ContinuousLinearMap.norm_smulRight_apply _ _).le
          _ = ‖v‖ * ‖fderiv ℝ g y‖ := mul_comm _ _
      exact hsym_int.locallyIntegrable
    let θ : E → ℝ := fun y ↦ ρ (x₀ - y)
    have hθ_cd : ContDiff ℝ 1 θ := (hρ_cd.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
    have hθ_cs : HasCompactSupport θ := hρ_cs.comp_homeomorph (Homeomorph.subLeft x₀)
    have hθ_fd (y : E) : fderiv ℝ θ y v = -fderiv ℝ ρ (x₀ - y) v := by
      have hd : HasFDerivAt θ (-(fderiv ℝ ρ (x₀ - y))) y := by
        refine ((hρ_cd.differentiable (by simp) (x₀ - y)).hasFDerivAt.comp y
          ((hasFDerivAt_const x₀ y).sub (hasFDerivAt_id y))).congr_fderiv ?_
        ext w; simp
      rw [hd.fderiv]; simp
    have hibp := integral_inner_fderiv_eq_neg_integral_symGrad hG_diff hsym_G_loc hθ_cd hθ_cs v
    simp_rw [inner_symGrad_self] at hibp
    have hibp' :
        -∫ y, ⟪G y, v⟫_ℝ * fderiv ℝ θ y v ∂volume =
          ∫ y, ⟪fderiv ℝ G y v, v⟫_ℝ * θ y ∂volume := by
      simpa [neg_neg] using congrArg Neg.neg hibp
    have hl_eq :
        (∫ y, ⟪fderiv ℝ G y v, v⟫_ℝ * θ y ∂volume) =
          (∫ y, ρ (x₀ - y) * fderiv ℝ g y v ∂volume) * ⟪v, v⟫_ℝ := by
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [hG_fd, ContinuousLinearMap.smulRight_apply, inner_smul_left, RCLike.conj_to_real]
      dsimp only [θ]; ring
    have hr_eq :
        (-∫ y, ⟪G y, v⟫_ℝ * fderiv ℝ θ y v ∂volume) =
          (∫ y, fderiv ℝ ρ (x₀ - y) v * g y ∂volume) * ⟪v, v⟫_ℝ := by
      rw [← integral_mul_const, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [G]
      rw [inner_smul_left, RCLike.conj_to_real, hθ_fd y]; ring
    rw [hr_eq, hl_eq] at hibp'
    exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv) hibp'

private lemma integral_sq_le_integral_fderiv_sq_stdGaussian {f : E → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_lp : MemLp f 2 (stdGaussian E))
    (hdf_lp : MemLp (fderiv ℝ f) 2 (stdGaussian E)) (hf_mean : ∫ x, f x ∂stdGaussian E = 0) :
    ∫ x, f x ^ 2 ∂stdGaussian E ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
  let γ := stdGaussian E
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hcomp_step (g : E → ℝ) (hg_diff : Differentiable ℝ g) (hg_supp : HasCompactSupport g)
      (hg_lp : MemLp g 2 γ) (hdg_lp : MemLp (fderiv ℝ g) 2 γ) :
      variance g γ ≤ ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂γ := by
    obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : E)
    have hg_out (x : E) (hx : x ∉ Metric.closedBall (0 : E) R) : g x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hR hts)
    have hdg_out (x : E) (hx : x ∉ Metric.closedBall (0 : E) R) : fderiv ℝ g x = 0 :=
      (hasFDerivAt_zero_of_eventually_const (0 : ℝ) (by
        filter_upwards [hg_supp.isClosed.isOpen_compl.mem_nhds fun hts ↦ hx (hR hts)] with y hy
        exact image_eq_zero_of_notMem_tsupport hy)).fderiv
    have hg_vol : MemLp g 2 volume := memLp_volume_of_memLp_stdGaussian_of_supported hg_lp hg_out
    have hdg_vol : MemLp (fderiv ℝ g) 2 volume :=
      memLp_volume_of_memLp_stdGaussian_of_supported hdg_lp hdg_out
    have hdg_int_vol : Integrable (fderiv ℝ g) volume := by
      let ψ : ContDiffBump (0 : E) :=
        { rIn := max R 0 + 1
          rOut := max R 0 + 2
          rIn_pos := by linarith [le_max_right R 0]
          rIn_lt_rOut := by linarith }
      have hψ_int : Integrable (fun x ↦ ψ x) volume :=
        ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
      have hsq_int : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm hdg_vol.aestronglyMeasurable).mp hdg_vol
      refine (hψ_int.add hsq_int).mono' hdg_vol.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply]
      by_cases hx : x ∈ Metric.closedBall (0 : E) R
      · have hψ1 : ψ x = 1 := ψ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
          exact hx.trans (by linarith [le_max_left R 0]))
        rw [hψ1]
        nlinarith [sq_nonneg (‖fderiv ℝ g x‖ - 1), norm_nonneg (fderiv ℝ g x)]
      · rw [hdg_out x hx, norm_zero]
        have hψ0 : 0 ≤ ψ x := ψ.nonneg
        linarith
    let φ : ℕ → ContDiffBump (0 : E) := fun k ↦
      { rIn := ((k : ℝ) + 1)⁻¹ / 2
        rOut := ((k : ℝ) + 1)⁻¹
        rIn_pos := by positivity
        rIn_lt_rOut := half_lt_self (by positivity) }
    have hφ_rOut : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    let gk : ℕ → E → ℝ := fun k ↦ (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
    have hgk_cd (k : ℕ) : ContDiff ℝ ∞ (gk k) :=
      (φ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ k).contDiff_normed hg_diff.continuous.locallyIntegrable
    have hdgk_eq (k : ℕ) :
        fderiv ℝ (gk k) =
          (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ g :=
      funext fun x ↦ fderiv_convolution_scalar (φ k).contDiff_normed
        (φ k).hasCompactSupport_normed hg_diff hg_supp hdg_int_vol x
    have hgk_lp (k : ℕ) : MemLp (gk k) 2 γ :=
      (Lp.memLp (TauCeti.normedBumpLp h2ne (φ k) volume (hg_vol.toLp g))).ae_eq
        (TauCeti.normedBumpLp_ae_eq_convolution h2ne (φ k) hg_vol) |>.mono_measure
        stdGaussian_le_volume
    have hdgk_lp (k : ℕ) : MemLp (fderiv ℝ (gk k)) 2 γ := by
      rw [hdgk_eq]
      exact (Lp.memLp (TauCeti.normedBumpLp h2ne (φ k) volume
        (hdg_vol.toLp (fderiv ℝ g)))).ae_eq
        (TauCeti.normedBumpLp_ae_eq_convolution h2ne (φ k) hdg_vol) |>.mono_measure
        stdGaussian_le_volume
    have hgk_tend : Tendsto (fun k ↦ eLpNorm (gk k - g) 2 γ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (TauCeti.tendsto_eLpNorm_normed_convolution_sub h2ne hφ_rOut hg_vol)
        (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun k ↦ eLpNorm_mono_measure _ stdGaussian_le_volume)
    have hdgk_tend : Tendsto (fun k ↦ eLpNorm (fderiv ℝ (gk k) - fderiv ℝ g) 2 γ) atTop (𝓝 0) := by
      simp_rw [hdgk_eq]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (TauCeti.tendsto_eLpNorm_normed_convolution_sub h2ne hφ_rOut hdg_vol)
        (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun k ↦ eLpNorm_mono_measure _ stdGaussian_le_volume)
    have hvar := tendsto_variance_of_tendsto_eLpNorm_sub hg_lp hgk_lp hgk_tend
    have hen := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hdg_lp hdgk_lp hdgk_tend
    exact le_of_tendsto_of_tendsto' hvar hen fun k ↦ by
      simpa using
        (TauCeti.Probability.poincareInequality_stdGaussian E).apply (gk k) (hgk_cd k)
          (hgk_lp k) (hdgk_lp k).norm
  let χ : ContDiffBump (0 : E) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  have hχ_cd : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨Bχ, hBχ⟩ :=
    (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (hχ_cd.continuous_fderiv one_ne_zero)
  let Bχ' : ℝ := max Bχ 0
  have hBχ'_nn : 0 ≤ Bχ' := le_max_right _ _
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hr_pos (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hr_le_one (n : ℕ) : r n ≤ 1 := by
    dsimp only [r]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    simpa [r, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let χn : ℕ → E → ℝ := fun n x ↦ χ (r n • x)
  let fn : ℕ → E → ℝ := fun n x ↦ χn n x * f x
  have hχn_cd (n : ℕ) : ContDiff ℝ 1 (χn n) := hχ_cd.comp (contDiff_const.smul contDiff_id)
  have hχn_bd (n : ℕ) (x : E) : ‖χn n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (χ.nonneg' _)]
    exact χ.le_one
  have hdχn_bd (n : ℕ) (x : E) : ‖fderiv ℝ (χn n) x‖ ≤ Bχ' * r n := by
    have hd : HasFDerivAt (χn n) (r n • fderiv ℝ χ (r n • x)) x := by
      have h1 : HasFDerivAt (fun y : E ↦ r n • y) (r n • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_smul (r n)
      refine ((hχ_cd.differentiable one_ne_zero (r n • x)).hasFDerivAt.comp x h1).congr_fderiv ?_
      ext v; simp
    rw [hd.fderiv, norm_smul, Real.norm_of_nonneg (hr_pos n).le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hBχ (r n • x)).trans (le_max_left _ _)) (hr_pos n).le
  have hfn_diff (n : ℕ) : Differentiable ℝ (fn n) :=
    ((hχn_cd n).differentiable one_ne_zero).mul hf_diff
  have hfn_supp (n : ℕ) : HasCompactSupport (fn n) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (2 * ((n : ℝ) + 1))) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hdist : χ.rOut ≤ dist (r n • x) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hr_pos n).le]
      dsimp only [χ, r]
      have : 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 2 := by
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      nlinarith [hr_pos n]
    have h0 : χn n x = 0 := χ.zero_of_le_dist hdist
    exact hx (by simp [fn, h0])
  have hfn_lp (n : ℕ) : MemLp (fn n) 2 γ :=
    hf_lp.mono (hfn_diff n).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [norm_mul]
        calc ‖χn n x‖ * ‖f x‖ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right (hχn_bd n x) (norm_nonneg _)
          _ = ‖f x‖ := one_mul _)
  have hdfn (n : ℕ) (x : E) :
      fderiv ℝ (fn n) x = χn n x • fderiv ℝ f x + f x • fderiv ℝ (χn n) x := by
    have hd : HasFDerivAt (fn n) (χn n x • fderiv ℝ f x + f x • fderiv ℝ (χn n) x) x :=
      ((hχn_cd n).differentiable one_ne_zero x).hasFDerivAt.mul (hf_diff x).hasFDerivAt
    exact hd.fderiv
  have hdfn_lp (n : ℕ) : MemLp (fderiv ℝ (fn n)) 2 γ := by
    have h1 : MemLp (fun x ↦ χn n x • fderiv ℝ f x) 2 γ :=
      hdf_lp.mono
        (((hχn_cd n).continuous).aestronglyMeasurable.smul hdf_lp.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_smul]
          calc ‖χn n x‖ * ‖fderiv ℝ f x‖ ≤ 1 * ‖fderiv ℝ f x‖ :=
                mul_le_mul_of_nonneg_right (hχn_bd n x) (norm_nonneg _)
            _ = ‖fderiv ℝ f x‖ := one_mul _)
    have h2 : MemLp (fun x ↦ f x • fderiv ℝ (χn n) x) 2 γ :=
      (hf_lp.norm.const_mul (Bχ' * r n)).mono'
        (hf_diff.continuous.aestronglyMeasurable.smul
          ((hχn_cd n).continuous_fderiv one_ne_zero).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_smul]
          calc ‖f x‖ * ‖fderiv ℝ (χn n) x‖ ≤ ‖f x‖ * (Bχ' * r n) :=
                mul_le_mul_of_nonneg_left (hdχn_bd n x) (norm_nonneg _)
            _ = Bχ' * r n * ‖f x‖ := mul_comm _ _)
    exact (h1.add h2).ae_eq (ae_of_all _ fun x ↦ by dsimp; rw [hdfn n x])
  have hfn_tend : Tendsto (fun n ↦ eLpNorm (fn n - f) 2 γ) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto h2ne
      (Eventually.of_forall fun n ↦ (hfn_lp n).aestronglyMeasurable) hf_lp (C := 2)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · have h1 : ‖fn n x - f x‖ ≤ 2 * ‖f x‖ := by
        calc ‖χn n x * f x - f x‖ ≤ ‖χn n x * f x‖ + ‖f x‖ := norm_sub_le _ _
          _ ≤ 1 * ‖f x‖ + ‖f x‖ := by
              rw [norm_mul]
              exact add_le_add (mul_le_mul_of_nonneg_right (hχn_bd n x) (norm_nonneg (f x))) le_rfl
          _ = 2 * ‖f x‖ := by ring
      calc ‖fn n x - f x‖ₑ = ENNReal.ofReal ‖fn n x - f x‖ := (ofReal_norm (fn n x - f x)).symm
        _ ≤ ENNReal.ofReal (2 * ‖f x‖) := ENNReal.ofReal_le_ofReal h1
        _ = ↑(2 : ℝ≥0) * ‖f x‖ₑ := by
            rw [ENNReal.ofReal_mul zero_le_two, ofReal_norm (f x)]; norm_num
    · have h0 : Tendsto (fun n ↦ r n • x) atTop (𝓝 0) := by
        simpa using hr_tend.smul_const x
      have hev : ∀ᶠ n in atTop, fn n x = f x := by
        filter_upwards [Metric.tendsto_nhds.mp h0 1 zero_lt_one] with n hn
        rw [dist_zero_right] at hn
        have h1 : χn n x = 1 := χ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hn.le)
        simp [fn, h1]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hdfn_tend : Tendsto (fun n ↦ eLpNorm (fderiv ℝ (fn n) - fderiv ℝ f) 2 γ) atTop (𝓝 0) := by
    let bound : E → ℝ := fun x ↦ 2 * ‖fderiv ℝ f x‖ + Bχ' * ‖f x‖
    have hbound_lp : MemLp bound 2 γ :=
      (hdf_lp.norm.const_mul 2).add (hf_lp.norm.const_mul Bχ')
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto h2ne
      (Eventually.of_forall fun n ↦ (hdfn_lp n).aestronglyMeasurable) hbound_lp (C := 1)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le]
      have hnonneg : 0 ≤ bound x := by dsimp only [bound]; positivity
      rw [Real.norm_of_nonneg hnonneg, hdfn n x]
      have hrew :
          χn n x • fderiv ℝ f x + f x • fderiv ℝ (χn n) x - fderiv ℝ f x =
            (χn n x - 1) • fderiv ℝ f x + f x • fderiv ℝ (χn n) x := by
        rw [sub_smul, one_smul]; abel
      rw [hrew]
      calc ‖(χn n x - 1) • fderiv ℝ f x + f x • fderiv ℝ (χn n) x‖
          ≤ ‖(χn n x - 1) • fderiv ℝ f x‖ + ‖f x • fderiv ℝ (χn n) x‖ := norm_add_le _ _
        _ ≤ 2 * ‖fderiv ℝ f x‖ + (Bχ' * r n) * ‖f x‖ := by
            refine add_le_add ?_ ?_
            · rw [norm_smul]
              have hχ1 : ‖χn n x - 1‖ ≤ 2 :=
                (norm_sub_le _ _).trans (by linarith [hχn_bd n x, norm_one (α := ℝ)])
              exact mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)
            · rw [norm_smul, mul_comm (Bχ' * r n)]
              exact mul_le_mul_of_nonneg_left (hdχn_bd n x) (norm_nonneg _)
        _ ≤ 2 * ‖fderiv ℝ f x‖ + Bχ' * ‖f x‖ := by
            have hr1 := hr_le_one n
            have hbr : (Bχ' * r n) * ‖f x‖ ≤ Bχ' * ‖f x‖ := by
              calc (Bχ' * r n) * ‖f x‖ ≤ (Bχ' * 1) * ‖f x‖ := by gcongr
                _ = Bχ' * ‖f x‖ := by ring
            linarith
    · have h0 : Tendsto (fun n ↦ r n • x) atTop (𝓝 0) := by
        simpa using hr_tend.smul_const x
      have hev : ∀ᶠ n in atTop, fderiv ℝ (fn n) x = fderiv ℝ f x := by
        filter_upwards [Metric.tendsto_nhds.mp h0 1 zero_lt_one] with n hn
        rw [dist_zero_right] at hn
        have h1 : χn n x = 1 := χ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hn.le)
        have hd0 : fderiv ℝ (χn n) x = 0 := by
          refine (hasFDerivAt_zero_of_eventually_const (1 : ℝ) ?_).fderiv
          have hopen : IsOpen {y : E | ‖r n • y‖ < 1} :=
            isOpen_lt (continuous_const.smul continuous_id).norm continuous_const
          filter_upwards [hopen.mem_nhds hn] with y hy
          exact χ.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hy.le)
        simp [hdfn n x, h1, hd0]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hvar := tendsto_variance_of_tendsto_eLpNorm_sub hf_lp hfn_lp hfn_tend
  have hen := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hdf_lp hdfn_lp hdfn_tend
  have hle := le_of_tendsto_of_tendsto' hvar hen fun n ↦
    hcomp_step (fn n) (hfn_diff n) (hfn_supp n) (hfn_lp n) (hdfn_lp n)
  rw [variance_eq_sub hf_lp, hf_mean] at hle
  simpa using hle

/-- **Low-dimensional Gaussian Poincaré--Korn inequality ($\dim E \le 1$)**: when $\dim E \le 1$,
$\mathcal{A} = \{0\}$ and the standard Gaussian Poincaré inequality yields
`PoincareKornInequality (stdGaussian E) (1 / 2)`. -/
theorem poincareKornInequality_stdGaussian_of_finrank_le_one (hfin : Module.finrank ℝ E ≤ 1) :
    PoincareKornInequality (stdGaussian E) (1 / 2) := by
  let γ := stdGaussian E
  have hbot : antisymCLMSubmodule E = ⊥ := antisymCLMSubmodule_eq_bot_of_finrank_le_one hfin
  rw [poincareKornInequality_iff_of_memLp_id
    (isProbIsotropicMeasure_stdGaussian E).memLp_two_id]
  intro u hu
  have hiInf :
      (⨅ A : antisymCLMSubmodule E, ∫ x, ‖u x - A.1 x‖ ^ 2 ∂γ) = ∫ x, ‖u x‖ ^ 2 ∂γ := by
    have hconst : ∀ A : antisymCLMSubmodule E,
        (∫ x, ‖u x - A.1 x‖ ^ 2 ∂γ) = ∫ x, ‖u x‖ ^ 2 ∂γ := fun A ↦ by
      have hA0 : A = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp (hbot ▸ A.2))
      simp [hA0]
    simp_rw [hconst]
    exact ciInf_const
  rw [hiInf]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hpos
  · have : Subsingleton E := Module.finrank_zero_iff.mp h0
    have hu0 : u 0 = 0 := by
      have hint_eq : ∫ x, u x ∂γ = u 0 := by
        rw [show u = fun _ ↦ u 0 from funext fun y ↦ congrArg u (Subsingleton.elim y 0),
          integral_const]
        simp [γ]
      exact hint_eq.symm.trans hu.integral_eq_zero
    have hu_zero : ∀ x : E, u x = 0 := fun x ↦ by rw [Subsingleton.elim x 0, hu0]
    simp only [hu_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun x ↦ TauCeti.PDE.eucHsSq_nonneg _)
  · let b := stdOrthonormalBasis ℝ E
    let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hpos⟩
    let e₀ : E := b i₀
    have he₀_norm : ‖e₀‖ = 1 := b.orthonormal.1 i₀
    let f : E → ℝ := fun x ↦ ⟪u x, e₀⟫_ℝ
    have hf_diff : Differentiable ℝ f :=
      fun x ↦ ((hu.differentiable x).hasFDerivAt.inner (𝕜 := ℝ)
        (hasFDerivAt_const e₀ x)).differentiableAt
    have hf_lp : MemLp f 2 γ :=
      (hu.memLp.norm).mono' hf_diff.continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          simpa [f, he₀_norm] using abs_real_inner_le_norm (u x) e₀)
    have hf_mean : ∫ x, f x ∂γ = 0 := by
      have h1 := (innerSL ℝ e₀).integral_comp_comm hu.integrable
      simp only [innerSL_apply_apply] at h1
      have h2 : ∫ x, ⟪u x, e₀⟫_ℝ ∂γ = ∫ x, ⟪e₀, u x⟫_ℝ ∂γ :=
        integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
      rw [h2, h1, hu.integral_eq_zero, inner_zero_right]
    have hnorm_u (x : E) : ‖u x‖ ^ 2 = (f x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (u x) (u x),
        Finset.sum_eq_single i₀]
      · dsimp only [f, e₀]; rw [real_inner_comm (b i₀) (u x)]; ring
      · intro j _ hj; exact (hj (Fin.ext (by omega))).elim
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    have hsym_eq (x : E) : TauCeti.PDE.eucHsSq (symGrad u x) = ‖symGrad u x e₀‖ ^ 2 := by
      rw [TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b, Finset.sum_eq_single i₀]
      · intro j _ hj; exact (hj (Fin.ext (by omega))).elim
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    have hgrad_f (x : E) : ‖fderiv ℝ f x‖ ^ 2 ≤ TauCeti.PDE.eucHsSq (symGrad u x) := by
      have hop : ‖fderiv ℝ f x‖ ≤ |⟪symGrad u x e₀, e₀⟫_ℝ| := by
        refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
        have hv : v = ⟪e₀, v⟫_ℝ • e₀ := by
          conv_lhs => rw [← b.sum_repr' v]
          rw [Finset.sum_eq_single i₀]
          · intro j _ hj; exact (hj (Fin.ext (by omega))).elim
          · intro hi; exact (hi (Finset.mem_univ i₀)).elim
        have hfd : fderiv ℝ f x e₀ = ⟪symGrad u x e₀, e₀⟫_ℝ := by
          have hd := (hu.differentiable x).hasFDerivAt.inner (𝕜 := ℝ) (hasFDerivAt_const e₀ x)
          rw [hd.fderiv]
          simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
            ContinuousLinearMap.prod_apply, zero_apply, inner_zero_right, zero_add,
            inner_symGrad_self]
        calc ‖fderiv ℝ f x v‖ = |⟪e₀, v⟫_ℝ| * |⟪symGrad u x e₀, e₀⟫_ℝ| := by
              conv_lhs => rw [hv]
              rw [map_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul, hfd]
          _ ≤ ‖v‖ * |⟪symGrad u x e₀, e₀⟫_ℝ| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              simpa [he₀_norm] using abs_real_inner_le_norm e₀ v
          _ = |⟪symGrad u x e₀, e₀⟫_ℝ| * ‖v‖ := mul_comm _ _
      calc ‖fderiv ℝ f x‖ ^ 2 ≤ |⟪symGrad u x e₀, e₀⟫_ℝ| ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hop 2
        _ ≤ ‖symGrad u x e₀‖ ^ 2 := by
            rw [sq_abs]
            have h1 := abs_real_inner_le_norm (symGrad u x e₀) e₀
            rw [he₀_norm, mul_one] at h1
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = TauCeti.PDE.eucHsSq (symGrad u x) := (hsym_eq x).symm
    have hdf_lp : MemLp (fderiv ℝ f) 2 γ :=
      (hu.memLp_symGrad.norm).mono' (measurable_fderiv ℝ f).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          calc ‖fderiv ℝ f x‖ ≤ Real.sqrt (TauCeti.PDE.eucHsSq (symGrad u x)) :=
                Real.le_sqrt_of_sq_le (hgrad_f x)
            _ = ‖symGrad u x e₀‖ := by rw [hsym_eq, Real.sqrt_sq (norm_nonneg _)]
            _ ≤ ‖symGrad u x‖ * ‖e₀‖ := (symGrad u x).le_opNorm e₀
            _ = ‖symGrad u x‖ := by rw [he₀_norm, mul_one])
    have hp := integral_sq_le_integral_fderiv_sq_stdGaussian hf_diff hf_lp hdf_lp hf_mean
    have hg_hs : Integrable (fun x ↦ TauCeti.PDE.eucHsSq (symGrad u x)) γ :=
      (memLp_symGrad_two_iff_integrable_eucHsSq u).mp hu.memLp_symGrad
    have hdf_sq : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) γ :=
      (memLp_two_iff_integrable_sq_norm hdf_lp.aestronglyMeasurable).mp hdf_lp
    simp_rw [hnorm_u]
    have hmul : 2 * (1 / 2 : ℝ) * ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂γ =
        ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂γ := by ring
    rw [hmul]
    exact hp.trans (integral_mono hdf_sq hg_hs hgrad_f)

/-- **One-dimensional sharp Gaussian Poincaré--Korn constant**: when $\dim E = 1$,
$C_{PK}(\gamma) = 1 / 2$ (showing the threshold $2 \le n$ in Proposition 1 Part A is sharp). -/
theorem poincareKornConstant_stdGaussian_of_finrank_eq_one (hfin : Module.finrank ℝ E = 1) :
    poincareKornConstant (stdGaussian E) = ENNReal.ofReal (1 / 2) := by
  refine le_antisymm ?_ ?_
  · have hle := (poincareKornInequality_stdGaussian_of_finrank_le_one (E := E)
      (by omega)).poincareKornConstant_le (C := ⟨1 / 2, by norm_num⟩)
    exact (ENNReal.ofReal_coe_nnreal (p := ⟨1 / 2, by norm_num⟩)).symm ▸ hle
  · let γ := stdGaussian E
    let b := stdOrthonormalBasis ℝ E
    let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
    let u : E → E := fun x ↦ x
    have hu_adm : IsAdmissiblePKField γ u := by
      rw [isAdmissiblePKField_iff]
      refine ⟨differentiable_id, (isProbIsotropicMeasure_stdGaussian E).memLp_two_id,
        (isCenteredMeasure_stdGaussian E).integral_id, ?_⟩
      rw [memLp_symGrad_two_iff_integrable_eucHsSq u]
      have hsym : ∀ x : E, symGrad u x = ContinuousLinearMap.id ℝ E := fun x ↦ by
        dsimp only [u]
        rw [symGrad_def, fderiv_fun_id, TauCeti.PDE.symPartL_apply,
          ContinuousLinearMap.adjoint_id]
        ext v; simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply]
        rw [← two_smul ℝ, smul_smul]; norm_num
      simp_rw [hsym]
      exact integrable_const _
    have hid_sq : ∫ x : E, ‖x‖ ^ 2 ∂γ = 1 := by
      have hpt : ∀ x : E, ‖x‖ ^ 2 = ⟪x, b i₀⟫_ℝ ^ 2 := fun x ↦ by
        rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x, Finset.sum_eq_single i₀]
        · rw [real_inner_comm x (b i₀), sq]
        · intro j _ hj; exact (hj (Fin.ext (by omega))).elim
        · intro hi; exact (hi (Finset.mem_univ i₀)).elim
      simp_rw [hpt]
      have hiso := (isProbIsotropicMeasure_stdGaussian E).2.2 (b i₀)
      simpa [real_inner_self_eq_norm_sq, b.orthonormal.1 i₀] using hiso
    have hid_hs : TauCeti.PDE.eucHsSq (ContinuousLinearMap.id ℝ E) = 1 := by
      rw [TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b, Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; exact (hj (Fin.ext (by omega))).elim
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    refine le_poincareKornConstant fun C hC ↦ ?_
    have hpk := (poincareKornInequality_iff_of_memLp_id
      (isProbIsotropicMeasure_stdGaussian E).memLp_two_id).mp hC u hu_adm
    have hbot : antisymCLMSubmodule E = ⊥ :=
      antisymCLMSubmodule_eq_bot_of_finrank_le_one (by omega)
    have hiInf : (⨅ A : antisymCLMSubmodule E, ∫ x, ‖u x - A.1 x‖ ^ 2 ∂γ) = 1 := by
      have hconst : ∀ A : antisymCLMSubmodule E,
          (∫ x, ‖u x - A.1 x‖ ^ 2 ∂γ) = 1 := fun A ↦ by
        have hA0 : A = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp (hbot ▸ A.2))
        simpa [u, hA0] using hid_sq
      simp_rw [hconst]
      exact ciInf_const
    have hsym_int : ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂γ = 1 := by
      have hsym : ∀ x : E, symGrad u x = ContinuousLinearMap.id ℝ E := fun x ↦ by
        dsimp only [u]
        rw [symGrad_def, fderiv_fun_id, TauCeti.PDE.symPartL_apply,
          ContinuousLinearMap.adjoint_id]
        ext v; simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply]
        rw [← two_smul ℝ, smul_smul]; norm_num
      simp_rw [hsym, hid_hs, integral_const]
      simp [γ]
    rw [hiInf, hsym_int] at hpk
    have hC_half : (1 / 2 : ℝ) ≤ (C : ℝ) := by linarith
    calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (C : ℝ) := ENNReal.ofReal_le_ofReal hC_half
      _ = (C : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- **Zero-dimensional Gaussian Poincaré--Korn constant**: when $\dim E = 0$, $E$ is trivial
and $C_{PK}(\gamma) = 0$. -/
theorem poincareKornConstant_stdGaussian_of_finrank_eq_zero (hfin : Module.finrank ℝ E = 0) :
    poincareKornConstant (stdGaussian E) = 0 := by
  have : Subsingleton E := Module.finrank_zero_iff.mp hfin
  have h0 : PoincareKornInequality (stdGaussian E) (0 : ℝ≥0) := by
    rw [poincareKornInequality_iff_of_memLp_id
      (isProbIsotropicMeasure_stdGaussian E).memLp_two_id]
    intro u hu
    have hu0 : ∀ x : E, u x = 0 := fun x ↦ by
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx
      have hint_eq : ∫ y, u y ∂stdGaussian E = u 0 := by
        rw [show u = fun _ ↦ u 0 from funext fun y ↦ congrArg u (Subsingleton.elim y 0),
          integral_const]
        simp
      exact hint_eq.symm.trans hu.integral_eq_zero
    have hA0 : ∀ (A : antisymCLMSubmodule E) (x : E), A.1 x = 0 := fun A x ↦ Subsingleton.elim _ _
    simp [hu0, hA0]
  exact le_antisymm (by simpa using h0.poincareKornConstant_le) (by positivity)

end LowDim

end Papers.arxiv_2405_01441
