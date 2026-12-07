module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v2),
   https://arxiv.org/abs/2407.12225v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Papers.arxiv_2407_12225.ProbabilisticReachability

import PaperLib.Analysis.ODE.Contraction
import PaperLib.Analysis.ODE.LogarithmicNorm
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Time-Varying Contraction & Unicycle Reachability (`arXiv:2407.12225v2`, Sec. VII-A, VIII-C)

Formalizes the time-varying contraction generalization (`main.tex:1015-1017`) of Assumption 2 and
Proposition 2, and the Section VIII-C Nonlinear Unicycle case study
(`\eqref{eq:unicycle}`–`\eqref{eq:polar-controller-unicycle}`, `main.tex:971-1037`):
1. `HasTimeVaryingContractionBounds`, `timeVaryingContractionRadius`,
   `norm_sub_traj_timeVaryingContraction_le`, and `prop_timeVaryingContraction_reachability`
   (plus the Euclidean-norm specialization `prop_timeVaryingContraction_reachability_euclidean`).
2. Open-loop unicycle dynamics `unicycleDrift` and `unicycleDiffusion` (`\eqref{eq:unicycle}`–
   `\eqref{eq:unicycle-d}`), exact Jacobians, sharp matrix-measure / contraction bound `|v_t| / 2`,
   `HasBoundedSystemRates`, `HasTimeVaryingContractionBounds`, deterministic well-posedness, and a
   strong `MultiWienerSpace (Fin 3)` stochastic trajectory witness via Picard iteration.
3. Polar tracking controller (`\eqref{eq:polar-controller-unicycle}`), radial inner-product
   identity, gain-sign erratum counterexample (`main.tex:1004` vs `main.tex:1007`), dissipative
   repair for `K_r ≤ 0`, obstacle-avoidance safety, and Section VIII-C non-vacuity.

## Source correspondence & errata

* `main.tex` (`arXiv:2407.12225v2`, Sec. VII-A & Sec. VIII-C,
  lines 971–1037).
* Erratum (`main.tex:1004` vs `main.tex:1007`): `unicycle_gain_sign_mismatch_counterexample`
  shows that `K_r > 0, K_α ≥ 0` causes exponential radial divergence along an exact trajectory
  `(exp (K_r t), 0, 0)`, whereas `K_r ≤ 0` (such as `K_r = -0.8, K_α = -1.5` at `main.tex:1007`)
  makes the radial velocity inner product non-positive (`unicycleTracking_radial_dissipative`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise Topology

namespace Papers.arxiv_2407_12225

private abbrev Euc1 := EuclideanSpace ℝ (Fin 1)
private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

private lemma continuous_toLp_fin (n : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous

private lemma continuous_ofLp_coord {n : ℕ} (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-! ### 1. Section VII-A: Time-Varying Contraction Generalization (`main.tex:1015-1017`) -/

section TimeVaryingContraction

/-- Time-varying generalization (`main.tex:1015-1017`) of `HasContractionInputBounds` with
locally integrable state logarithmic-norm bound
`\mu_{\mathbb{X}}(D_x f(x, u, t)) \le c_t` and uniform input operator-norm bound
`‖D_u f(x, u, t)‖_{\mathbb{X}, \mathbb{U}} \le \rho`. -/
structure HasTimeVaryingContractionBounds {n p : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (𝒰 : Set (EuclideanSpace ℝ (Fin p))) (c : ℝ≥0 → ℝ) (ρ : ℝ) : Prop where
  /-- Spatial differentiability of `x ↦ f(x, u, t)`. -/
  diff_x : ∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z u t) x
  /-- Input differentiability of `u ↦ f(x, u, t)`. -/
  diff_u : ∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun v ↦ f x v t) u
  /-- Local integrability of `c` on every compact horizon `[0, T]`. -/
  integrable_c : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume
  /-- Time-varying state logarithmic-norm bound `\mu_{\mathbb{X}}(D_x f(x, u, t)) \le c_t`. -/
  logNorm_x_le : ∀ t : ℝ≥0, ∀ x, ∀ u ∈ 𝒰, (eX.toContinuousLinearMap ∘L
    fderiv ℝ (fun z ↦ f z u t) x ∘L eX.symm.toContinuousLinearMap).logNorm ≤ c t
  /-- Uniform input operator-norm bound `‖D_u f(x, u, t)‖_{\mathbb{X}, \mathbb{U}} \le \rho`. -/
  opNorm_u_le : ∀ t : ℝ≥0, ∀ x, ∀ u ∈ 𝒰, ‖eX.toContinuousLinearMap ∘L
    fderiv ℝ (fun v ↦ f x v t) u ∘L eU.symm.toContinuousLinearMap‖ ≤ ρ

@[simp, grind =]
theorem hasTimeVaryingContractionBounds_iff {n p : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X} {eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c : ℝ≥0 → ℝ} {ρ : ℝ} :
    HasTimeVaryingContractionBounds eX eU f 𝒰 c ρ ↔
      (∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z u t) x) ∧
      (∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun v ↦ f x v t) u) ∧
      (∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume) ∧
      (∀ t : ℝ≥0, ∀ x, ∀ u ∈ 𝒰, (eX.toContinuousLinearMap ∘L fderiv ℝ (fun z ↦ f z u t) x ∘L
        eX.symm.toContinuousLinearMap).logNorm ≤ c t) ∧
      (∀ t : ℝ≥0, ∀ x, ∀ u ∈ 𝒰, ‖eX.toContinuousLinearMap ∘L fderiv ℝ (fun v ↦ f x v t) u ∘L
        eU.symm.toContinuousLinearMap‖ ≤ ρ) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Definitional unfolding of `HasTimeVaryingContractionBounds`. -/
theorem hasTimeVaryingContractionBounds_def {n p : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (𝒰 : Set (EuclideanSpace ℝ (Fin p))) (c : ℝ≥0 → ℝ) (ρ : ℝ) :
    HasTimeVaryingContractionBounds eX eU f 𝒰 c ρ =
      ((∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z u t) x) ∧
      (∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun v ↦ f x v t) u) ∧
      (∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume) ∧
      (∀ t : ℝ≥0, ∀ x, ∀ u ∈ 𝒰, (eX.toContinuousLinearMap ∘L fderiv ℝ (fun z ↦ f z u t) x ∘L
        eX.symm.toContinuousLinearMap).logNorm ≤ c t) ∧
      (∀ t : ℝ≥0, ∀ x, ∀ u ∈ 𝒰, ‖eX.toContinuousLinearMap ∘L fderiv ℝ (fun v ↦ f x v t) u ∘L
        eU.symm.toContinuousLinearMap‖ ≤ ρ)) :=
  propext hasTimeVaryingContractionBounds_iff

/-- Any time-invariant `HasContractionInputBounds` instance induces a constant-rate
`HasTimeVaryingContractionBounds` instance. -/
theorem HasContractionInputBounds.to_timeVarying {n p : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X} {eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c₀ ρ : ℝ}
    (h : HasContractionInputBounds eX eU f 𝒰 c₀ ρ) :
    HasTimeVaryingContractionBounds eX eU f 𝒰 (fun _ ↦ c₀) ρ :=
  ⟨h.diff_x, h.diff_u, fun T ↦ integrableOn_const (hs := by simp), h.logNorm_x_le, h.opNorm_u_le⟩

/-- Time-varying contraction deterministic reachability radius at time `t`. -/
def timeVaryingContractionRadius (c : ℝ≥0 → ℝ) (ρ r₁ r₂ : ℝ) (t : ℝ≥0) : ℝ :=
  Real.exp (rateIntegral c t) * r₁ +
    (∫ s in Set.Iic t, Real.exp (rateIntegral c t - rateIntegral c s) ∂nnvolume) * ρ * r₂

/-- Definitional unfolding of `timeVaryingContractionRadius`. -/
theorem timeVaryingContractionRadius_def (c : ℝ≥0 → ℝ) (ρ r₁ r₂ : ℝ) (t : ℝ≥0) :
    timeVaryingContractionRadius c ρ r₁ r₂ t =
      Real.exp (rateIntegral c t) * r₁ +
        (∫ s in Set.Iic t, Real.exp (rateIntegral c t - rateIntegral c s) ∂nnvolume) * ρ * r₂ := by
  rfl

@[simp, grind =]
theorem timeVaryingContractionRadius_at_zero (c : ℝ≥0 → ℝ) (ρ r₁ r₂ : ℝ) :
    timeVaryingContractionRadius c ρ r₁ r₂ 0 = r₁ := by
  rw [timeVaryingContractionRadius_def, rateIntegral_zero, Real.exp_zero, one_mul,
    nnvolume_restrict_Iic_eq_Ioc, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]
  ring

/-- For constant rate `c ≡ c₀`, `timeVaryingContractionRadius` recovers `contractionDetRadius`. -/
theorem timeVaryingContractionRadius_const (c₀ ρ r₁ r₂ : ℝ) (t : ℝ≥0) :
    timeVaryingContractionRadius (fun _ ↦ c₀) ρ r₁ r₂ t =
      contractionDetRadius c₀ ρ r₁ r₂ t := by
  rw [timeVaryingContractionRadius_def, contractionDetRadius_def, rateIntegral_const,
    setIntegral_Iic_nnvolume_eq_intervalIntegral]
  congr 3
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le t.coe_nonneg] at hs
  rw [rateIntegral_const, Real.coe_toNNReal s hs.1.le, mul_sub]

/-- Time-varying incremental contraction-input bound (`main.tex:1015-1017`). -/
theorem norm_sub_traj_timeVaryingContraction_le {n p : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X} {eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c : ℝ≥0 → ℝ} {ρ r₁ r₂ : ℝ}
    (hA2 : HasTimeVaryingContractionBounds eX eU f 𝒰 c ρ)
    {u_star u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x_star₀ x₀ : EuclideanSpace ℝ (Fin n)}
    {x_star x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx_star : IsDetTrajectory f u_star x_star₀ x_star) (hx : IsDetTrajectory f u x₀ x)
    (hx₀ : x₀ ∈ normedBall eX r₁ x_star₀) (hu_ball : ∀ τ, u τ ∈ normedBall eU r₂ (u_star τ))
    (hball_sub : ∀ τ, normedBall eU r₂ (u_star τ) ⊆ 𝒰) (t : ℝ≥0) :
    x t ∈ normedBall eX (timeVaryingContractionRadius c ρ r₁ r₂ t) (x_star t) := by
  obtain ⟨hx_ac, hx_d⟩ := hx.absolutelyContinuousOnInterval_and_ae_hasDerivAt t
  obtain ⟨hxs_ac, hxs_d⟩ := hx_star.absolutelyContinuousOnInterval_and_ae_hasDerivAt t
  have hc_ii : IntervalIntegrable (fun r : ℝ ↦ c r.toNNReal) volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).mpr
      ((integrableOn_Iic_nnvolume_iff_Icc_volume t).mp (hA2.integrable_c t))
  let ψ_real : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, c s.toNNReal
  let α_real : ℝ → ℝ := fun r ↦ Real.exp (-ψ_real r)
  let z : ℝ → X := fun r ↦ eX (x r.toNNReal - x_star r.toNNReal)
  let V : ℝ → ℝ := fun r ↦ ‖z r‖
  let W : ℝ → ℝ := fun r ↦ α_real r * V r
  have hψ_ac : AbsolutelyContinuousOnInterval ψ_real 0 (t : ℝ) :=
    hc_ii.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hα_ac : AbsolutelyContinuousOnInterval α_real 0 (t : ℝ) :=
    hψ_ac.neg.comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hV_ac : AbsolutelyContinuousOnInterval V 0 (t : ℝ) :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval <|
      eX.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval (hx_ac.sub hxs_ac)
  have hW_ac : AbsolutelyContinuousOnInterval W 0 (t : ℝ) := hα_ac.mul hV_ac
  have hWd_le : ∀ᵐ r ∂volume.restrict (Icc 0 (t : ℝ)), deriv W r ≤ α_real r * (ρ * r₂) := by
    filter_upwards [hx_d, hxs_d, (ae_restrict_iff' measurableSet_Icc).mpr
      (hV_ac.ae_differentiableAt.mono fun r hr ht ↦ hr (uIcc_of_le t.coe_nonneg ▸ ht)),
      ae_restrict_of_ae hc_ii.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Icc] with
      r hrx hrxs hrV hrψ hr_mem
    let τ := r.toNNReal; have hu_mem : u τ ∈ 𝒰 := hball_sub τ (hu_ball τ)
    have hV_eq := UniqueDiffWithinAt.eq_deriv (Ici r) (uniqueDiffWithinAt_Ici r)
      hrV.hasDerivAt.hasDerivWithinAt (NormedSpace.hasDerivWithinAt_norm_of_hasDerivWithinAt
        (eX.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (hrx.sub hrxs)).hasDerivWithinAt)
    have htan := NormedSpace.normTangentPos_add_le (z r)
      (eX (f (x τ) (u τ) τ - f (x_star τ) (u τ) τ))
      (eX (f (x_star τ) (u τ) τ - f (x_star τ) (u_star τ) τ))
    rw [← map_add, sub_add_sub_cancel] at htan
    have hg : ∀ y : X, HasFDerivAt (fun w ↦ eX (f (eX.symm w) (u τ) τ)) (eX.toContinuousLinearMap
        ∘L fderiv ℝ (fun w ↦ f w (u τ) τ) (eX.symm y) ∘L eX.symm.toContinuousLinearMap) y :=
      fun y ↦ eX.toContinuousLinearMap.hasFDerivAt.comp y ((hA2.diff_x _ (u τ) hu_mem τ
        ).hasFDerivAt.comp y eX.symm.toContinuousLinearMap.hasFDerivAt)
    have hstate : NormedSpace.normTangentPos (z r)
        (eX (f (x τ) (u τ) τ - f (x_star τ) (u τ) τ)) ≤ c τ * V r := by
      simpa only [z, V, τ, map_sub, ContinuousLinearEquiv.symm_apply_apply] using
        ODE.normTangentPos_sub_le_of_fderiv_logNorm_le convex_univ
          (fun y _ ↦ (hg y).differentiableAt)
          (fun y _ ↦ by rw [(hg y).fderiv]; exact hA2.logNorm_x_le τ _ (u τ) hu_mem)
          (mem_univ (eX (x τ))) (mem_univ (eX (x_star τ)))
    have hB : ∀ v ∈ Metric.closedBall (eU (u_star τ)) r₂, eU.symm v ∈ 𝒰 := fun v hv ↦ hball_sub τ
      (by simpa only [mem_normedBall_iff, Metric.mem_closedBall, dist_eq_norm, map_sub,
        ContinuousLinearEquiv.apply_symm_apply] using hv)
    have hh : ∀ v ∈ Metric.closedBall (eU (u_star τ)) r₂, HasFDerivAt
        (fun w : U ↦ eX (f (x_star τ) (eU.symm w) τ)) (eX.toContinuousLinearMap ∘L
          fderiv ℝ (fun w ↦ f (x_star τ) w τ) (eU.symm v) ∘L eU.symm.toContinuousLinearMap) v :=
      fun v hv ↦ eX.toContinuousLinearMap.hasFDerivAt.comp v ((hA2.diff_u _ _ (hB v hv) τ
        ).hasFDerivAt.comp v eU.symm.toContinuousLinearMap.hasFDerivAt)
    have hmv := (convex_closedBall (eU (u_star τ)) r₂).norm_image_sub_le_of_norm_fderiv_le
      (fun v hv ↦ (hh v hv).differentiableAt)
      (fun v hv ↦ by rw [(hh v hv).fderiv]; exact hA2.opNorm_u_le τ _ _ (hB v hv))
      (Metric.mem_closedBall_self ((norm_nonneg _).trans (mem_normedBall_iff.mp (hu_ball τ))))
      (by rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
          exact mem_normedBall_iff.mp (hu_ball τ))
    simp only [ContinuousLinearEquiv.symm_apply_apply, ← map_sub] at hmv
    have hinput := (NormedSpace.normTangentPos_le_norm (z r) _).trans (hmv.trans
      (mul_le_mul_of_nonneg_left (mem_normedBall_iff.mp (hu_ball τ))
        ((norm_nonneg _).trans (hA2.opNorm_u_le τ (x_star τ) (u τ) hu_mem))))
    have hψd : HasDerivAt ψ_real (c τ) r := hrψ (uIcc_of_le t.coe_nonneg ▸ hr_mem) 0 left_mem_uIcc
    have hαd : HasDerivAt α_real (-(c τ) * α_real r) r :=
      hψd.neg.exp.congr_deriv (by simp [α_real, mul_comm])
    have hWd : HasDerivAt W (-(c τ) * α_real r * V r + α_real r * deriv V r) r :=
      (hαd.mul hrV.hasDerivAt).congr_deriv (by ring)
    have hV_le : deriv V r ≤ c τ * V r + ρ * r₂ := by
      have h_eq : deriv V r = NormedSpace.normTangentPos (z r)
          (eX (f (x τ) (u τ) τ - f (x_star τ) (u_star τ) τ)) := hV_eq
      linarith
    rw [hWd.deriv]
    have hmul := mul_le_mul_of_nonneg_left hV_le (Real.exp_nonneg (-ψ_real r))
    change -(c τ) * α_real r * V r + α_real r * deriv V r ≤ α_real r * (ρ * r₂)
    linarith
  have hα_int : IntervalIntegrable (fun r ↦ α_real r * (ρ * r₂)) volume 0 (t : ℝ) :=
    ((hα_ac.continuousOn.mono (uIcc_of_le t.coe_nonneg ▸ Subset.rfl)).mul
      continuousOn_const).intervalIntegrable_of_Icc t.coe_nonneg
  have hmul := mul_le_mul_of_nonneg_left (hW_ac.integral_deriv_eq_sub ▸
    intervalIntegral.integral_mono_ae_restrict t.coe_nonneg hW_ac.intervalIntegrable_deriv
      hα_int hWd_le) (Real.exp_nonneg (rateIntegral c t))
  have hrate_real : ∀ r : ℝ, 0 ≤ r → ψ_real r = rateIntegral c r.toNNReal := fun r hr ↦ by
    dsimp only [ψ_real]
    rw [rateIntegral_def, setIntegral_Iic_nnvolume_eq_intervalIntegral, Real.coe_toNNReal r hr]
  have hWt : Real.exp (rateIntegral c t) * W (t : ℝ) = V (t : ℝ) := by
    dsimp only [W, α_real]
    rw [hrate_real (t : ℝ) t.coe_nonneg, Real.toNNReal_coe, ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  have hint_eq : Real.exp (rateIntegral c t) * (∫ r in (0 : ℝ)..(t : ℝ), α_real r * (ρ * r₂)) =
      (∫ s in Set.Iic t, Real.exp (rateIntegral c t - rateIntegral c s) ∂nnvolume) * ρ * r₂ := by
    rw [intervalIntegral.integral_mul_const, ← mul_assoc, ← intervalIntegral.integral_const_mul]
    have heq : (∫ r in (0 : ℝ)..(t : ℝ), Real.exp (rateIntegral c t) * α_real r) =
        ∫ r in (0 : ℝ)..(t : ℝ), Real.exp (rateIntegral c t - rateIntegral c r.toNNReal) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
      rw [uIoc_of_le t.coe_nonneg] at hr
      dsimp only [α_real]; rw [hrate_real r hr.1.le, ← Real.exp_add, sub_eq_add_neg]
    rw [heq, ← setIntegral_Iic_nnvolume_eq_intervalIntegral
      (fun s ↦ Real.exp (rateIntegral c t - rateIntegral c s)) t]
    ring
  rw [mul_sub, hWt, hint_eq, show W 0 = V 0 by simp [W, α_real, ψ_real]] at hmul
  rw [mem_normedBall_iff, timeVaryingContractionRadius_def]
  linarith [show ‖eX (x t - x_star t)‖ = V (t : ℝ) by simp [V, z], mul_le_mul_of_nonneg_left
    (show V 0 ≤ r₁ by simpa [V, z, hx.init_eq, hx_star.init_eq] using hx₀)
    (Real.exp_nonneg (rateIntegral c t))]

/-- Time-varying contraction deterministic reachable set enclosure. -/
theorem detReachableSet_subset_timeVaryingContractionBall {n p : ℕ} {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X} {eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c : ℝ≥0 → ℝ} {ρ r₁ r₂ : ℝ}
    (hA2 : HasTimeVaryingContractionBounds eX eU f 𝒰 c ρ)
    (u_star₀ : EuclideanSpace ℝ (Fin p)) {x_star₀ : EuclideanSpace ℝ (Fin n)}
    {x_star : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx_star : IsDetTrajectory f (fun _ ↦ u_star₀) x_star₀ x_star)
    (hball_sub : normedBall eU r₂ u_star₀ ⊆ 𝒰) (t : ℝ≥0) :
    detReachableSet f (normedBall eX r₁ x_star₀) (normedBall eU r₂ u_star₀) t ⊆
      normedBall eX (timeVaryingContractionRadius c ρ r₁ r₂ t) (x_star t) := fun _ hy ↦
  let ⟨_, hx₀, _, hu, _, hx, h⟩ := mem_detReachableSet_iff.mp hy
  h ▸ norm_sub_traj_timeVaryingContraction_le hA2 hx_star hx hx₀ hu (fun _ ↦ hball_sub) t

/-- Time-varying contraction-based probabilistic reachability (`main.tex:1015-1017`), generalizing
`prop_contraction_reachability` to time-varying rate `c_t`. -/
theorem prop_timeVaryingContraction_reachability {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X} {eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c_sys σ c_det : ℝ≥0 → ℝ} {ρ r₁ r₂ : ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
      f q.1 q.2.1 q.2.2))
    (hf_fderiv_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
        fderiv ℝ (fun z ↦ f z q.2.1 q.2.2) q.1))
    (hA : HasBoundedSystemRates f g 𝒰 c_sys σ)
    (hA2 : HasTimeVaryingContractionBounds eX eU f 𝒰 c_det ρ)
    (u_star₀ : EuclideanSpace ℝ (Fin p)) {x_star₀ : EuclideanSpace ℝ (Fin n)}
    {x_star : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx_star : IsDetTrajectory f (fun _ ↦ u_star₀) x_star₀ x_star)
    (hball_sub : normedBall eU r₂ u_star₀ ⊆ 𝒰)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    IsProbReachableSet hW f g (normedBall eX r₁ x_star₀) (normedBall eU r₂ u_star₀) δ t
      (normedBall eX (timeVaryingContractionRadius c_det ρ r₁ r₂ t) (x_star t) +
        Metric.closedBall 0 (stochDevBound c_sys σ n δ ε t)) :=
  thm_prob_reachable_set_of_continuous hW hf_cont hf_fderiv_cont
    ⟨fun x u hu t ↦ hA.diff_x x u (hball_sub hu) t, hA.integrable_c, hA.integrable_sigma,
      hA.integrable_sigma_sq, fun t u hu x ↦ hA.matrixMeasure_le t u (hball_sub hu) x,
      hA.diffusion_le⟩
    (detReachableSet_subset_timeVaryingContractionBall hA2 u_star₀ hx_star hball_sub t) hδ hε

/-- Euclidean-norm specialization (`eX = refl, eU = refl`, `main.tex:1017`) of
`prop_timeVaryingContraction_reachability`. -/
theorem prop_timeVaryingContraction_reachability_euclidean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c_sys σ c_det : ℝ≥0 → ℝ} {ρ r₁ r₂ : ℝ}
    (hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
      f q.1 q.2.1 q.2.2))
    (hf_fderiv_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
        fderiv ℝ (fun z ↦ f z q.2.1 q.2.2) q.1))
    (hA : HasBoundedSystemRates f g 𝒰 c_sys σ)
    (hA2 : HasTimeVaryingContractionBounds (ContinuousLinearEquiv.refl ℝ _)
      (ContinuousLinearEquiv.refl ℝ _) f 𝒰 c_det ρ)
    (u_star₀ : EuclideanSpace ℝ (Fin p)) {x_star₀ : EuclideanSpace ℝ (Fin n)}
    {x_star : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx_star : IsDetTrajectory f (fun _ ↦ u_star₀) x_star₀ x_star)
    (hball_sub : Metric.closedBall u_star₀ r₂ ⊆ 𝒰)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    IsProbReachableSet hW f g (Metric.closedBall x_star₀ r₁) (Metric.closedBall u_star₀ r₂) δ t
      (Metric.closedBall (x_star t) (timeVaryingContractionRadius c_det ρ r₁ r₂ t) +
        Metric.closedBall 0 (stochDevBound c_sys σ n δ ε t)) := by
  simpa only [normedBall_refl_eq_closedBall] using
    prop_timeVaryingContraction_reachability hW hf_cont hf_fderiv_cont hA hA2 u_star₀ hx_star
      (by simpa only [normedBall_refl_eq_closedBall] using hball_sub) hδ hε t

end TimeVaryingContraction

/-! ### 2. Open-Loop Unicycle Dynamics, Bounds & `MultiWienerSpace (Fin 3)` Witness -/

section OpenLoopUnicycle

/-- Deterministic unicycle drift `\eqref{eq:unicycle-d}` (`main.tex:982`):
`f(x, u, t) = [v_t cos θ, v_t sin θ, w_t + u_t]^\top`. -/
def unicycleDrift (v w : ℝ≥0 → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![v t * Real.cos (x.ofLp 2), v t * Real.sin (x.ofLp 2), w t + u.ofLp 0]

/-- Definitional unfolding of `unicycleDrift`. -/
theorem unicycleDrift_def (v w : ℝ≥0 → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) :
    unicycleDrift v w x u t =
      WithLp.toLp 2 ![v t * Real.cos (x.ofLp 2), v t * Real.sin (x.ofLp 2), w t + u.ofLp 0] := by
  rfl

@[simp, grind =] theorem unicycleDrift_ofLp_zero (v w : ℝ≥0 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) :
    (unicycleDrift v w x u t).ofLp 0 = v t * Real.cos (x.ofLp 2) := by rfl

@[simp, grind =] theorem unicycleDrift_ofLp_one (v w : ℝ≥0 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) :
    (unicycleDrift v w x u t).ofLp 1 = v t * Real.sin (x.ofLp 2) := by rfl

@[simp, grind =] theorem unicycleDrift_ofLp_two (v w : ℝ≥0 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) :
    (unicycleDrift v w x u t).ofLp 2 = w t + u.ofLp 0 := by rfl

/-- Isotropic 3-dimensional diffusion matrix `g_t(x) = σ I_3` (`\eqref{eq:unicycle}`). -/
def unicycleDiffusion (σ : ℝ) (_ : ℝ≥0) (_ : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  σ • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Definitional unfolding of `unicycleDiffusion`. -/
theorem unicycleDiffusion_def (σ : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 3)) :
    unicycleDiffusion σ t x = σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

@[simp, grind =] theorem unicycleDiffusion_apply (σ : ℝ) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    unicycleDiffusion σ t x i j = if i = j then σ else 0 := by
  simp [unicycleDiffusion_def, Matrix.smul_apply, Matrix.one_apply]

/-- Continuity of `(x, u, t) ↦ unicycleDrift v w x u t` when `v, w` are continuous. -/
theorem continuous_unicycleDrift {v w : ℝ≥0 → ℝ} (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) × ℝ≥0 ↦
      unicycleDrift v w q.1 q.2.1 q.2.2) := by
  have hfun : (fun q : Euc3 × Euc1 × ℝ≥0 ↦ unicycleDrift v w q.1 q.2.1 q.2.2) =
      fun q ↦ WithLp.toLp 2 fun i : Fin 3 ↦
        if i = 0 then v q.2.2 * Real.cos (q.1.ofLp 2)
        else if i = 1 then v q.2.2 * Real.sin (q.1.ofLp 2)
        else w q.2.2 + q.2.1.ofLp 0 := by
    ext q i; fin_cases i <;> simp [unicycleDrift_def]
  rw [hfun]; refine (continuous_toLp_fin 3).comp (continuous_pi_iff.mpr fun i ↦ ?_)
  have hv_q : Continuous (fun q : Euc3 × Euc1 × ℝ≥0 ↦ v q.2.2) := hv.comp continuous_snd.snd
  have hw_q : Continuous (fun q : Euc3 × Euc1 × ℝ≥0 ↦ w q.2.2) := hw.comp continuous_snd.snd
  have hθ : Continuous (fun q : Euc3 × Euc1 × ℝ≥0 ↦ q.1.ofLp 2) :=
    (continuous_ofLp_coord 2).comp continuous_fst
  have hu : Continuous (fun q : Euc3 × Euc1 × ℝ≥0 ↦ q.2.1.ofLp 0) :=
    (continuous_ofLp_coord 0).comp continuous_snd.fst
  fin_cases i
  · exact hv_q.mul (Real.continuous_cos.comp hθ)
  · exact hv_q.mul (Real.continuous_sin.comp hθ)
  · exact hw_q.add hu

private lemma hasFDerivAt_unicycleDrift_x (v w : ℝ≥0 → ℝ) (x : Euc3) (u : Euc1) (t : ℝ≥0) :
    HasFDerivAt (fun z ↦ unicycleDrift v w z u t)
      (Matrix.toLpCLM 2 (Matrix.of ![![(0 : ℝ), 0, -(v t * Real.sin (x.ofLp 2))],
        ![(0 : ℝ), 0, v t * Real.cos (x.ofLp 2)], ![0, 0, 0]])) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]; simp_rw [hasFDerivWithinAt_univ]
  intro i; have hp2 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 3 ↦ ℝ) 2 x 2
  fin_cases i <;> dsimp only
  · refine (((Real.hasDerivAt_cos (x 2)).comp_hasFDerivAt x hp2).const_mul (v t)).congr_fderiv
      ?_
    ext y; simp [Matrix.toLpCLM_apply, dotProduct, Fin.sum_univ_three]; ring
  · refine (((Real.hasDerivAt_sin (x 2)).comp_hasFDerivAt x hp2).const_mul (v t)).congr_fderiv
      ?_
    ext y; simp [Matrix.toLpCLM_apply, dotProduct, Fin.sum_univ_three]; ring
  · refine (hasFDerivAt_const (w t + u.ofLp 0) x).congr_fderiv ?_
    ext y; simp [Matrix.toLpCLM_apply, dotProduct, Fin.sum_univ_three]

private lemma hasFDerivAt_unicycleDrift_u (v w : ℝ≥0 → ℝ) (x : Euc3) (u : Euc1) (t : ℝ≥0) :
    HasFDerivAt (fun q ↦ unicycleDrift v w x q t)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).smulRight (EuclideanSpace.single 2 (1 : ℝ)))
      u := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]; simp_rw [hasFDerivWithinAt_univ]
  intro i; have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 1 ↦ ℝ) 2 u 0
  fin_cases i <;> dsimp only
  · refine (hasFDerivAt_const _ u).congr_fderiv ?_
    ext y; simp [EuclideanSpace.single]
  · refine (hasFDerivAt_const _ u).congr_fderiv ?_
    ext y; simp [EuclideanSpace.single]
  · refine ((hasFDerivAt_const (w t) u).add hp0).congr_fderiv ?_
    ext y; simp [EuclideanSpace.single]

/-- Continuity of `(x, u, t) ↦ fderiv ℝ (fun z ↦ unicycleDrift v w z u t) x`. -/
theorem continuous_fderiv_unicycleDrift {v w : ℝ≥0 → ℝ} (hv : Continuous v) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) × ℝ≥0 ↦
      fderiv ℝ (fun z ↦ unicycleDrift v w z q.2.1 q.2.2) q.1) := by
  let clm0 : Euc3 →L[ℝ] Euc3 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).smulRight (EuclideanSpace.single 0 (1 : ℝ))
  let clm1 : Euc3 →L[ℝ] Euc3 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).smulRight (EuclideanSpace.single 1 (1 : ℝ))
  have heq : (fun q : Euc3 × Euc1 × ℝ≥0 ↦
      fderiv ℝ (fun z ↦ unicycleDrift v w z q.2.1 q.2.2) q.1) =
      fun q ↦ (-(v q.2.2 * Real.sin (q.1.ofLp 2))) • clm0 +
        (v q.2.2 * Real.cos (q.1.ofLp 2)) • clm1 := by
    ext q y i; rw [(hasFDerivAt_unicycleDrift_x v w q.1 q.2.1 q.2.2).fderiv]
    fin_cases i <;> simp [clm0, clm1, Matrix.toLpCLM_apply, dotProduct,
      Fin.sum_univ_three, EuclideanSpace.single]
  rw [heq]
  have hv_q : Continuous (fun q : Euc3 × Euc1 × ℝ≥0 ↦ v q.2.2) := hv.comp continuous_snd.snd
  have hθ : Continuous (fun q : Euc3 × Euc1 × ℝ≥0 ↦ q.1.ofLp 2) :=
    (continuous_ofLp_coord 2).comp continuous_fst
  exact ((hv_q.mul (Real.continuous_sin.comp hθ)).neg.smul continuous_const).add
    ((hv_q.mul (Real.continuous_cos.comp hθ)).smul continuous_const)

private lemma cos_sin_sq_diff_le (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 ≤ (a - b) ^ 2 := by
  have hid : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      4 * (Real.sin ((a - b) / 2)) ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq a; have h2 := Real.cos_sq_add_sin_sq b
    have hcos : Real.cos (a - b) = 1 - 2 * (Real.sin ((a - b) / 2)) ^ 2 := by
      have := Real.cos_two_mul ((a - b) / 2)
      have hsq := Real.cos_sq_add_sin_sq ((a - b) / 2)
      rw [show 2 * ((a - b) / 2) = a - b by ring] at this; linarith
    rw [Real.cos_sub] at hcos; linarith
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have hsq : (Real.sin ((a - b) / 2)) ^ 2 ≤ ((a - b) / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs ((a - b) / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

/-- Spatial Lipschitz constant `|v_t|` for `unicycleDrift v w`. -/
theorem lipschitzWith_unicycleDrift (v w : ℝ≥0 → ℝ) (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) :
    LipschitzWith (|v t|).toNNReal (fun z ↦ unicycleDrift v w z u t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (abs_nonneg _), dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  rw [mul_pow, sq_abs]
  have hn_sq : ‖unicycleDrift v w x u t - unicycleDrift v w y u t‖ ^ 2 =
      (v t) ^ 2 * ((Real.cos (x.ofLp 2) - Real.cos (y.ofLp 2)) ^ 2 +
        (Real.sin (x.ofLp 2) - Real.sin (y.ofLp 2)) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]; ring
  have hd3 : (x.ofLp 2 - y.ofLp 2) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0 - y.ofLp 0), sq_nonneg (x.ofLp 1 - y.ofLp 1)]
  rw [hn_sq]
  exact mul_le_mul_of_nonneg_left ((cos_sin_sq_diff_le _ _).trans hd3) (sq_nonneg _)

/-- Exact one-sided quadratic inner-product bound
`⟪x - y, f(x, u, t) - f(y, u, t)⟫ ≤ (|v_t| / 2) ‖x - y‖²`. -/
theorem inner_sub_unicycleDrift_le (v w : ℝ≥0 → ℝ) (x y : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) :
    ⟪x - y, unicycleDrift v w x u t - unicycleDrift v w y u t⟫_ℝ ≤ (|v t| / 2) * ‖x - y‖ ^ 2 := by
  let d0 := x.ofLp 0 - y.ofLp 0; let d1 := x.ofLp 1 - y.ofLp 1; let d2 := x.ofLp 2 - y.ofLp 2
  let c0 := Real.cos (x.ofLp 2) - Real.cos (y.ofLp 2)
  let c1 := Real.sin (x.ofLp 2) - Real.sin (y.ofLp 2)
  have hinner : ⟪x - y, unicycleDrift v w x u t - unicycleDrift v w y u t⟫_ℝ =
      d0 * (v t * c0) + d1 * (v t * c1) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [d0, d1, c0, c1]; ring
  have hcs : (d0 * c0 + d1 * c1) ^ 2 ≤ (d0 ^ 2 + d1 ^ 2) * d2 ^ 2 := by
    have h1 : (d0 * c0 + d1 * c1) ^ 2 ≤ (d0 ^ 2 + d1 ^ 2) * (c0 ^ 2 + c1 ^ 2) := by
      nlinarith [sq_nonneg (d0 * c1 - d1 * c0)]
    exact h1.trans (mul_le_mul_of_nonneg_left (cos_sin_sq_diff_le _ _) (by positivity))
  have habs_cs : |v t * (d0 * c0 + d1 * c1)| ≤ |v t| * (Real.sqrt (d0 ^ 2 + d1 ^ 2) * |d2|) := by
    rw [abs_mul, ← Real.sqrt_sq_eq_abs (d0 * c0 + d1 * c1), ← Real.sqrt_sq (by positivity :
      0 ≤ Real.sqrt (d0 ^ 2 + d1 ^ 2) * |d2|), mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcs) (abs_nonneg _)
  have hamgm : Real.sqrt (d0 ^ 2 + d1 ^ 2) * |d2| ≤ (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) / 2 := by
    have hsq : (Real.sqrt (d0 ^ 2 + d1 ^ 2) - |d2|) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ d0 ^ 2 + d1 ^ 2), sq_abs d2]
  have hnorm : ‖x - y‖ ^ 2 = d0 ^ 2 + d1 ^ 2 + d2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs, d0, d1, d2]
  rw [hinner, hnorm]
  calc d0 * (v t * c0) + d1 * (v t * c1) = v t * (d0 * c0 + d1 * c1) := by ring
    _ ≤ |v t * (d0 * c0 + d1 * c1)| := le_abs_self _
    _ ≤ |v t| * (Real.sqrt (d0 ^ 2 + d1 ^ 2) * |d2|) := habs_cs
    _ ≤ |v t| * ((d0 ^ 2 + d1 ^ 2 + d2 ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hamgm (abs_nonneg _)
    _ = (|v t| / 2) * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) := by ring

/-- Exact Jacobian matrix-measure bound `\mu(D_x f(x, u, t)) \le |v_t| / 2` for `unicycleDrift`. -/
theorem matrixMeasure_unicycleDrift_le (v w : ℝ≥0 → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) :
    matrixMeasure (jacobianMatrix (fun z ↦ unicycleDrift v w z u t) x) ≤ |v t| / 2 := by
  have hm := (lemma_matrix_measure (n := 3) (p := 1) (𝒰 := Set.univ) (t := t)
    (c_t := |v t| / 2) (fun z _ _ ↦ (hasFDerivAt_unicycleDrift_x v w z u t).differentiableAt)).mpr
      fun z y _ _ ↦ inner_sub_unicycleDrift_le v w z y u t
  exact hm x u (Set.mem_univ u)

/-- `HasBoundedSystemRates` for the open-loop stochastic unicycle with `c_t = |v_t| / 2` and
constant diffusion rate `\sigma`. -/
theorem hasBoundedSystemRates_unicycle (v w : ℝ≥0 → ℝ)
    (hv_int : ∀ T : ℝ≥0, IntegrableOn v (Set.Iic T) nnvolume)
    (σ : ℝ) (𝒰 : Set (EuclideanSpace ℝ (Fin 1))) :
    HasBoundedSystemRates (unicycleDrift v w) (unicycleDiffusion σ) 𝒰
      (fun t ↦ |v t| / 2) (fun _ ↦ σ) := by
  refine ⟨fun x u _ t ↦ (hasFDerivAt_unicycleDrift_x v w x u t).differentiableAt,
    fun T ↦ (hv_int T).norm.div_const 2, fun _ ↦ integrableOn_const (hs := by simp),
    fun _ ↦ integrableOn_const (hs := by simp),
    fun t u _ x ↦ matrixMeasure_unicycleDrift_le v w x u t, fun t x ↦ ?_⟩
  rw [unicycleDiffusion_def, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]

/-- `HasTimeVaryingContractionBounds` (`main.tex:1017`) for `unicycleDrift` under standard
Euclidean norms, with `c_t = |v_t| / 2` and `ρ = 1`. -/
theorem hasTimeVaryingContractionBounds_unicycle (v w : ℝ≥0 → ℝ)
    (hv_int : ∀ T : ℝ≥0, IntegrableOn v (Set.Iic T) nnvolume)
    (𝒰 : Set (EuclideanSpace ℝ (Fin 1))) :
    HasTimeVaryingContractionBounds (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1)))
      (unicycleDrift v w) 𝒰 (fun t ↦ |v t| / 2) 1 := by
  refine ⟨fun x u _ t ↦ (hasFDerivAt_unicycleDrift_x v w x u t).differentiableAt,
    fun x u _ t ↦ (hasFDerivAt_unicycleDrift_u v w x u t).differentiableAt,
    fun T ↦ (hv_int T).norm.div_const 2, fun t x u _ ↦ ?_, fun t x u _ ↦ ?_⟩
  · have hm := matrixMeasure_unicycleDrift_le v w x u t
    rw [matrixMeasure_jacobianMatrix] at hm
    simpa only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using hm
  · simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
      (hasFDerivAt_unicycleDrift_u v w x u t).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul,
      show ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1 by simp [EuclideanSpace.single],
      mul_one, one_mul]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h 0

/-- Unique global deterministic trajectory existence for `unicycleDrift` with continuous `v, w`
and any piecewise-continuous input `u`. -/
theorem existsUnique_unicycle_detTrajectory {v w : ℝ≥0 → ℝ} (hv : Continuous v)
    (hw : Continuous w) (x₀ : EuclideanSpace ℝ (Fin 3)) {u : ℝ≥0 → EuclideanSpace ℝ (Fin 1)}
    (hu_pc : IsPiecewiseContinuous u) :
    ∃! x, IsDetTrajectory (unicycleDrift v w) u x₀ x := by
  refine existsUnique_isDetTrajectory_of_matrixMeasure_le (continuous_unicycleDrift hv hw)
    (fun x _ _ t ↦ (hasFDerivAt_unicycleDrift_x v w x _ t).differentiableAt)
    (continuous_fderiv_unicycleDrift hv) (fun T ↦ ?_)
    (fun t _ _ x ↦ matrixMeasure_unicycleDrift_le v w x _ t) x₀ hu_pc (fun _ ↦ Set.mem_univ _)
  rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn]
  exact ((continuous_abs.comp hv).div_const 2).continuousOn.integrableOn_compact isCompact_Icc

private noncomputable def unicyclePicard (v w : ℝ≥0 → ℝ) (x₀ : Euc3) (u : ℝ≥0 → Euc1)
    (z : ℝ≥0 → Euc3) : ℕ → ℝ≥0 → Euc3
  | 0, _ => x₀
  | n + 1, t => x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
      unicycleDrift v w (unicyclePicard v w x₀ u z n s.toNNReal + z s.toNNReal) (u s.toNNReal)
        s.toNNReal

private lemma continuous_unicyclePicard {v w : ℝ≥0 → ℝ} (hv : Continuous v) (hw : Continuous w)
    (x₀ : Euc3) {u : ℝ≥0 → Euc1} (hu : Continuous u) {z : ℝ≥0 → Euc3} (hz : Continuous z) :
    ∀ n : ℕ, Continuous (unicyclePicard v w x₀ u z n)
  | 0 => continuous_const
  | n + 1 => by
    have hcont : Continuous (fun s : ℝ ↦
        unicycleDrift v w (unicyclePicard v w x₀ u z n s.toNNReal + z s.toNNReal) (u s.toNNReal)
          s.toNNReal) :=
      (continuous_unicycleDrift hv hw).comp <|
        ((((continuous_unicyclePicard hv hw x₀ hu hz n).comp continuous_real_toNNReal).add
          (hz.comp continuous_real_toNNReal)).prodMk
          ((hu.comp continuous_real_toNNReal).prodMk continuous_real_toNNReal))
    have hint : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r,
        unicycleDrift v w (unicyclePicard v w x₀ u z n s.toNNReal + z s.toNNReal) (u s.toNNReal)
          s.toNNReal) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0
    exact continuous_const.add (hint.comp continuous_subtype_val)

private lemma unicyclePicard_step_bound {v w : ℝ≥0 → ℝ} (hv : Continuous v) (hw : Continuous w)
    (x₀ : Euc3) {u : ℝ≥0 → Euc1} (hu : Continuous u) {z : ℝ≥0 → Euc3} (hz : Continuous z)
    (T : ℝ≥0) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 < L ∧ (∀ s ≤ T, |v s| ≤ L) ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      ‖unicyclePicard v w x₀ u z (n + 1) t - unicyclePicard v w x₀ u z n t‖ ≤
        M * L ^ n * (t : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_unicycleDrift hv hw).comp (((continuous_const.add hz).prodMk
      (hu.prodMk continuous_id)))).continuousOn
  obtain ⟨Kv, hKv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_abs.comp hv).continuousOn
  let M : ℝ := max K₀ 0; let L : ℝ := max Kv 1
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hvL : ∀ s ≤ T, |v s| ≤ L := fun s hs ↦
    (le_abs_self _ |>.trans (hKv s ⟨zero_le, hs⟩)).trans (le_max_left _ _)
  refine ⟨M, L, hM, hL, hvL, ?_⟩
  intro n; induction n with
  | zero =>
    intro t ht
    have hcont : Continuous (fun s : ℝ ↦
        unicycleDrift v w (x₀ + z s.toNNReal) (u s.toNNReal) s.toNNReal) :=
      (continuous_unicycleDrift hv hw).comp ((continuous_const.add
        (hz.comp continuous_real_toNNReal)).prodMk
          ((hu.comp continuous_real_toNNReal).prodMk continuous_real_toNNReal))
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (C := M) fun s hs ↦ by
      rw [uIoc_of_le t.coe_nonneg] at hs
      exact (hK₀ s.toNNReal ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr
        (hs.2.trans (NNReal.coe_le_coe.mpr ht.2))⟩).trans (le_max_left _ _)
    rw [sub_zero, abs_of_nonneg t.coe_nonneg] at hle
    simpa [unicyclePicard, Nat.factorial_one] using hle
  | succ n ih =>
    intro t ht
    have hc1 := continuous_unicyclePicard hv hw x₀ hu hz (n + 1)
    have hc0 := continuous_unicyclePicard hv hw x₀ hu hz n
    have hcomp (k : ℕ) (hk : Continuous (unicyclePicard v w x₀ u z k)) : Continuous (fun s : ℝ ↦
        unicycleDrift v w (unicyclePicard v w x₀ u z k s.toNNReal + z s.toNNReal) (u s.toNNReal)
          s.toNNReal) :=
      (continuous_unicycleDrift hv hw).comp (((hk.comp continuous_real_toNNReal).add
        (hz.comp continuous_real_toNNReal)).prodMk
          ((hu.comp continuous_real_toNNReal).prodMk continuous_real_toNNReal))
    have hi1 := (hcomp _ hc1).intervalIntegrable (μ := volume) 0 (t : ℝ)
    have hi0 := (hcomp _ hc0).intervalIntegrable (μ := volume) 0 (t : ℝ)
    have hdiff_eq : unicyclePicard v w x₀ u z (n + 2) t - unicyclePicard v w x₀ u z (n + 1) t =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (unicycleDrift v w (unicyclePicard v w x₀ u z (n + 1) s.toNNReal + z s.toNNReal)
            (u s.toNNReal) s.toNNReal -
          unicycleDrift v w (unicyclePicard v w x₀ u z n s.toNNReal + z s.toNNReal)
            (u s.toNNReal) s.toNNReal) := by
      change (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), _) - (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), _) = _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi0]
    rw [hdiff_eq]
    have hC : ∫ s in (0 : ℝ)..(t : ℝ),
        (M * L ^ (n + 1) / ((n + 1).factorial : ℝ)) * s ^ (n + 1) =
        M * L ^ (n + 1) * (t : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
        sub_zero, show ((n + 2).factorial : ℝ) = (n + 2 : ℝ) * ((n + 1).factorial : ℝ) by
          rw [Nat.factorial_succ]; push_cast; ring]
      simp only [div_eq_mul_inv, mul_inv]; push_cast; ring
    refine (intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg).trans
      ((intervalIntegral.integral_mono_on t.coe_nonneg
        (((hcomp _ hc1).sub (hcomp _ hc0)).norm.intervalIntegrable 0 (t : ℝ))
        ((continuous_const.mul (continuous_pow (n + 1))).intervalIntegrable 0 (t : ℝ))
        fun s hs ↦ ?_).trans_eq hC)
    have hsT : s.toNNReal ≤ T :=
      Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr ht.2))
    have hlip := (lipschitzWith_unicycleDrift v w (u s.toNNReal) s.toNNReal).dist_le_mul
      (unicyclePicard v w x₀ u z (n + 1) s.toNNReal + z s.toNNReal)
      (unicyclePicard v w x₀ u z n s.toNNReal + z s.toNNReal)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub,
      Real.coe_toNNReal _ (abs_nonneg _)] at hlip
    have hih := ih s.toNNReal ⟨zero_le, hsT⟩
    rw [Real.coe_toNNReal s hs.1] at hih
    refine hlip.trans ((mul_le_mul (hvL s.toNNReal hsT) hih (norm_nonneg _) hL.le).trans_eq ?_)
    simp only [Pi.mul_apply, pow_succ]; ring

private noncomputable def unicyclePathwiseSol (v w : ℝ≥0 → ℝ) (x₀ : Euc3) (u : ℝ≥0 → Euc1)
    (z : ℝ≥0 → Euc3) (t : ℝ≥0) : Euc3 :=
  limUnder atTop (fun n ↦ unicyclePicard v w x₀ u z n t)

private lemma tendstoUniformlyOn_unicyclePicard {v w : ℝ≥0 → ℝ} (hv : Continuous v)
    (hw : Continuous w) (x₀ : Euc3) {u : ℝ≥0 → Euc1} (hu : Continuous u) {z : ℝ≥0 → Euc3}
    (hz : Continuous z) (T : ℝ≥0) :
    TendstoUniformlyOn (unicyclePicard v w x₀ u z) (unicyclePathwiseSol v w x₀ u z) atTop
      (Set.Icc 0 T) := by
  obtain ⟨M, L, hM, hL, -, hstep⟩ := unicyclePicard_step_bound hv hw x₀ hu hz T
  let a : ℕ → ℝ := fun n ↦ (M / L) * ((L * (T : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ))
  have hdist : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      dist (unicyclePicard v w x₀ u z n t) (unicyclePicard v w x₀ u z (n + 1) t) ≤ a n :=
    fun n t ht ↦ by
      rw [dist_comm, dist_eq_norm]
      refine (hstep n t ht).trans ?_
      have htT : (t : ℝ) ^ (n + 1) ≤ (T : ℝ) ^ (n + 1) :=
        pow_le_pow_left₀ t.coe_nonneg (NNReal.coe_le_coe.mpr ht.2) (n + 1)
      have hle : M * L ^ n * (t : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
          M * L ^ n * (T : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) := by gcongr
      refine hle.trans_eq ?_; dsimp only [a]; rw [mul_pow, pow_succ L n]; field_simp [hL.ne']
  have ha_sum : Summable a :=
    ((Real.summable_pow_div_factorial (L * (T : ℝ))).comp_injective Nat.succ_injective).mul_left
      (M / L)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      Tendsto (fun n ↦ unicyclePicard v w x₀ u z n t) atTop
        (𝓝 (unicyclePathwiseSol v w x₀ u z t)) := fun t ht ↦
    (cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun n ↦ hdist n t ht) ha_sum)).tendsto_limUnder
  have htri : ∀ {n m : ℕ}, n ≤ m → ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      dist (unicyclePicard v w x₀ u z n t) (unicyclePicard v w x₀ u z m t) ≤
        ∑ k ∈ Finset.Ico n m, a k := fun {n m} hnm t ht ↦ by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      rw [Finset.sum_Ico_succ_top hnm]
      exact (dist_triangle _ (unicyclePicard v w x₀ u z m t) _).trans (add_le_add ih (hdist m t ht))
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hlim_tail : Tendsto (fun N ↦ ∑' k, a k - ∑ k ∈ Finset.range N, a k) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k, a k)).sub ha_sum.hasSum.tendsto_sum_nat
  filter_upwards [hlim_tail.eventually (gt_mem_nhds hε)] with N hN t ht
  have hbound : ∀ m ≥ N, dist (unicyclePicard v w x₀ u z N t) (unicyclePicard v w x₀ u z m t) ≤
      ∑' k, a k - ∑ k ∈ Finset.range N, a k := fun m hm ↦ by
    refine (htri hm t ht).trans ?_; rw [Finset.sum_Ico_eq_sub _ hm]
    exact sub_le_sub_right
      (ha_sum.sum_le_tsum (Finset.range m) fun k _ ↦ by dsimp [a]; positivity) _
  rw [dist_comm]
  exact (le_of_tendsto (tendsto_const_nhds.dist (hpt t ht))
    (eventually_atTop.mpr ⟨N, hbound⟩)).trans_lt hN

private lemma unicyclePathwiseSol_solves {v w : ℝ≥0 → ℝ} (hv : Continuous v) (hw : Continuous w)
    (x₀ : Euc3) {u : ℝ≥0 → Euc1} (hu : Continuous u) {z : ℝ≥0 → Euc3} (hz : Continuous z) :
    Continuous (unicyclePathwiseSol v w x₀ u z) ∧ ∀ t : ℝ≥0,
      unicyclePathwiseSol v w x₀ u z t = x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
        unicycleDrift v w (unicyclePathwiseSol v w x₀ u z s.toNNReal + z s.toNNReal) (u s.toNNReal)
          s.toNNReal := by
  have hY_cont : Continuous (unicyclePathwiseSol v w x₀ u z) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((tendstoUniformlyOn_unicyclePicard hv hw x₀ hu hz (t + 1)).continuousOn
        (Frequently.of_forall fun n ↦
          (continuous_unicyclePicard hv hw x₀ hu hz n).continuousOn)).continuousAt
        (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun _ hs ↦ ⟨zero_le, le_of_lt hs⟩)
  refine ⟨hY_cont, fun t ↦ ?_⟩
  obtain ⟨M, L, -, hL, hvL, -⟩ := unicyclePicard_step_bound hv hw x₀ hu hz t
  have hunif := tendstoUniformlyOn_unicyclePicard hv hw x₀ hu hz t
  have hcomp (φ : ℝ≥0 → Euc3) (hφ : Continuous φ) : Continuous (fun s : ℝ ↦
      unicycleDrift v w (φ s.toNNReal + z s.toNNReal) (u s.toNNReal) s.toNNReal) :=
    (continuous_unicycleDrift hv hw).comp (((hφ.comp continuous_real_toNNReal).add
      (hz.comp continuous_real_toNNReal)).prodMk
        ((hu.comp continuous_real_toNNReal).prodMk continuous_real_toNNReal))
  have hint_conv : Tendsto
      (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ), unicycleDrift v w
        (unicyclePicard v w x₀ u z n s.toNNReal + z s.toNNReal) (u s.toNNReal) s.toNNReal) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), unicycleDrift v w
        (unicyclePathwiseSol v w x₀ u z s.toNNReal + z s.toNNReal) (u s.toNNReal) s.toNNReal)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hpos : 0 < L * ((t : ℝ) + 1) := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    filter_upwards [hunif (ε / (L * ((t : ℝ) + 1))) (div_pos hε hpos)] with n hn
    have hin := (hcomp _ (continuous_unicyclePicard hv hw x₀ hu hz n)).intervalIntegrable
      (μ := volume) 0 (t : ℝ)
    have hiY := (hcomp _ hY_cont).intervalIntegrable (μ := volume) 0 (t : ℝ)
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hin hiY]
    have hnorm_le :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (C := L * (ε / (L * ((t : ℝ) + 1)))) fun s hs ↦ by
      rw [uIoc_of_le t.coe_nonneg] at hs
      have hsT : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hlip := (lipschitzWith_unicycleDrift v w (u s.toNNReal) s.toNNReal).dist_le_mul
        (unicyclePicard v w x₀ u z n s.toNNReal + z s.toNNReal)
        (unicyclePathwiseSol v w x₀ u z s.toNNReal + z s.toNNReal)
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub,
        Real.coe_toNNReal _ (abs_nonneg _)] at hlip
      have hdist_s : ‖unicyclePicard v w x₀ u z n s.toNNReal -
          unicyclePathwiseSol v w x₀ u z s.toNNReal‖ ≤ ε / (L * ((t : ℝ) + 1)) := by
        rw [norm_sub_rev, ← dist_eq_norm]; exact (hn s.toNNReal ⟨zero_le, hsT⟩).le
      exact hlip.trans (mul_le_mul (hvL s.toNNReal hsT) hdist_s (norm_nonneg _) hL.le)
    rw [sub_zero, abs_of_nonneg t.coe_nonneg] at hnorm_le
    exact hnorm_le.trans_lt (by
      calc L * (ε / (L * ((t : ℝ) + 1))) * (t : ℝ)
          = ε * ((L * (t : ℝ)) / (L * ((t : ℝ) + 1))) := by field_simp [hL.ne']
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr (by linarith)) hε
        _ = ε := mul_one ε)
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hunif.tendsto_at ⟨zero_le, le_rfl⟩))
    (tendsto_const_nhds.add hint_conv)

/-- Genuine strong continuous `IsStochTrajectory` witness for the stochastic unicycle
`\eqref{eq:unicycle}` on `MultiWienerSpace (Fin 3)` for any continuous `v, w, u` and initial
state `x₀`. -/
theorem exists_unicycle_stochTrajectory {v w : ℝ≥0 → ℝ} (hv : Continuous v) (hw : Continuous w)
    (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) {u : ℝ≥0 → EuclideanSpace ℝ (Fin 1)}
    (hu : Continuous u) :
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsStochTrajectory (isFilteredIndepPreBrownian_multiWiener (Fin 3))
        (unicycleDrift v w) (unicycleDiffusion σ) u x₀ X := by
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin 3)
  let ℱ := multiWienerFiltration (Fin 3); let P_meas := multiWienerMeasure (Fin 3)
  let Z : ℝ≥0 → MultiWienerSpace (Fin 3) → Euc3 := fun t ω ↦
    σ • WithLp.toLp 2 (fun k : Fin 3 ↦ multiWienerCoord k t ω)
  let Y : ℝ≥0 → MultiWienerSpace (Fin 3) → Euc3 :=
    fun t ω ↦ unicyclePathwiseSol v w x₀ u (fun s ↦ Z s ω) t
  let X : ℝ≥0 → MultiWienerSpace (Fin 3) → Euc3 := fun t ω ↦ Y t ω + Z t ω
  have hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω) := fun ω ↦ (continuous_const (y := σ)).smul
    ((continuous_toLp_fin 3).comp (continuous_pi_iff.mpr fun k ↦ continuous_multiWienerCoord k ω))
  have hZ_adap : StronglyAdapted ℱ Z := fun t ↦ by
    refine StronglyMeasurable.const_smul ?_ σ
    rw [show (fun ω ↦ WithLp.toLp 2 (fun k : Fin 3 ↦ multiWienerCoord k t ω)) =
        fun ω ↦ ∑ k : Fin 3, multiWienerCoord k t ω • EuclideanSpace.single k (1 : ℝ) by
      ext ω i; simp [EuclideanSpace.single, Pi.single_apply]]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (adapted_multiWienerCoord (κ := Fin 3) k t).stronglyMeasurable.smul_const
        (EuclideanSpace.single k (1 : ℝ))
  have hPicard_adap : ∀ n : ℕ, StronglyAdapted ℱ
      (fun t ω ↦ unicyclePicard v w x₀ u (fun s ↦ Z s ω) n t) := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ stronglyMeasurable_const
    | succ n ih =>
      have hadap : StronglyAdapted ℱ (fun s ω ↦
          unicycleDrift v w (unicyclePicard v w x₀ u (fun r ↦ Z r ω) n s + Z s ω) (u s) s) :=
        fun s ↦ ((lipschitzWith_unicycleDrift v w (u s) s).continuous).comp_stronglyMeasurable
          ((ih s).add (hZ_adap s))
      have hprog := StronglyAdapted.isStronglyProgressive_of_isRightContinuous hadap fun ω ↦
        ((continuous_unicycleDrift hv hw).comp
          (((continuous_unicyclePicard hv hw x₀ hu (hZ_cont ω) n).add (hZ_cont ω)).prodMk
            (hu.prodMk continuous_id))).isRightContinuous
      intro t; exact stronglyMeasurable_const.add (hprog.stronglyAdapted_timeIntegral t)
  have hY_sol : ∀ ω, Continuous (fun t ↦ Y t ω) ∧ ∀ t : ℝ≥0, Y t ω = x₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), unicycleDrift v w (X s.toNNReal ω) (u s.toNNReal) s.toNNReal :=
    fun ω ↦ by simpa only [X, Y] using unicyclePathwiseSol_solves hv hw x₀ hu (hZ_cont ω)
  have hY_adap : StronglyAdapted ℱ Y := fun t ↦ by
    let _ : MeasurableSpace (MultiWienerSpace (Fin 3)) := ℱ t
    exact stronglyMeasurable_of_tendsto atTop (fun n ↦ hPicard_adap n t)
      (tendsto_pi_nhds.mpr fun ω ↦
        (tendstoUniformlyOn_unicyclePicard hv hw x₀ hu (hZ_cont ω) t).tendsto_at ⟨zero_le, le_rfl⟩)
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦ (hY_sol ω).1.add (hZ_cont ω)
  have hc_drv : ∀ j : Fin 3, ∀ᵐ ω ∂P_meas, Continuous (fun t ↦ multiWienerCoord j t ω) :=
    fun j ↦ Eventually.of_forall (continuous_multiWienerCoord j)
  have hcoord_lbi (i j : Fin 3) :
      LocallyBrownianIntegrable ℱ P_meas (fun s ω ↦ unicycleDiffusion σ s (X s ω) i j) := by
    rw [show (fun s ω ↦ unicycleDiffusion σ s (X s ω) i j) =
        fun _ _ ↦ unicycleDiffusion σ 0 0 i j from by ext; simp only [unicycleDiffusion_def]]
    exact (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P_meas)
      (ξ := fun _ ↦ unicycleDiffusion σ 0 0 i j)).mpr stronglyMeasurable_const
  have hint_all (ω : MultiWienerSpace (Fin 3)) (T : ℝ≥0) :
      IntegrableOn (fun s ↦ unicycleDrift v w (X s ω) (u s) s) (Set.Iic T) nnvolume := by
    rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn]
    exact ((continuous_unicycleDrift hv hw).comp ((hX_cont ω).prodMk
      (hu.prodMk continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  have hito_eq (i : Fin 3) : ∀ᵐ ω ∂P_meas, ∀ t : ℝ≥0,
      multiLocalItoIntegral hW (fun j s ω' ↦ unicycleDiffusion σ s (X s ω') i j) t ω =
        (Z t ω).ofLp i := by
    have hconst (j : Fin 3) : ∀ᵐ ω ∂P_meas, ∀ t : ℝ≥0,
        (hW.coord_isFilteredPreBrownianReal j).localItoIntegral
          (fun s ω' ↦ unicycleDiffusion σ s (X s ω') i j) t ω =
          (if i = j then σ else 0) * multiWienerCoord j t ω := by
      have hind := (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_const_indist
        (hc_drv j) (stronglyMeasurable_const : StronglyMeasurable[ℱ 0]
          (fun _ ↦ unicycleDiffusion σ 0 0 i j))
      filter_upwards [hind.ae_eq] with ω hω t
      rw [show (fun s ω' ↦ unicycleDiffusion σ s (X s ω') i j) =
          fun _ _ ↦ unicycleDiffusion σ 0 0 i j from by ext; simp only [unicycleDiffusion_def],
        congr_fun hω t, multiWienerCoord_zero, sub_zero, unicycleDiffusion_apply]
    filter_upwards [ae_all_iff.mpr hconst] with ω hω t
    rw [multiLocalItoIntegral_apply]
    simp_rw [hω _ t, Fin.sum_univ_three]
    fin_cases i <;> simp [Z]
  refine ⟨X, hc_drv, (hY_adap.add hZ_adap).isStronglyPredictable_of_continuous hX_cont,
    Eventually.of_forall hX_cont, hcoord_lbi,
    fun T ↦ Eventually.of_forall fun ω ↦ hint_all ω T, ?_⟩
  filter_upwards [ae_all_iff.mpr hito_eq] with ω hω t i
  have hY_int : (Y t ω).ofLp i = x₀.ofLp i +
      ∫ s in Set.Iic t, (unicycleDrift v w (X s ω) (u s) s).ofLp i ∂nnvolume := by
    have h_eq := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) ((hY_sol ω).2 t)
    rw [map_add, ← setIntegral_Iic_nnvolume_eq_intervalIntegral
        (fun s ↦ unicycleDrift v w (X s ω) (u s) s) t,
      ← ContinuousLinearMap.integral_comp_comm _ (hint_all ω t)] at h_eq
    exact h_eq
  rw [show (X t ω).ofLp i = (Y t ω).ofLp i + (Z t ω).ofLp i from rfl, hY_int, hω i t]
  ring

end OpenLoopUnicycle

/-! ### 3. Polar Tracking Feedback, Gain-Sign Erratum & Obstacle Safety -/

section TrackingAndSafety

/-- Planar Euclidean tracking error radius `r_t = √((p_x - p_x*)^2 + (p_y - p_y*)^2)`
(`main.tex:999`). -/
def unicyclePolarRadius (x x_ref : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((x.ofLp 0 - x_ref.ofLp 0) ^ 2 + (x.ofLp 1 - x_ref.ofLp 1) ^ 2)

/-- Definitional unfolding of `unicyclePolarRadius`. -/
theorem unicyclePolarRadius_def (x x_ref : EuclideanSpace ℝ (Fin 3)) :
    unicyclePolarRadius x x_ref =
      Real.sqrt ((x.ofLp 0 - x_ref.ofLp 0) ^ 2 + (x.ofLp 1 - x_ref.ofLp 1) ^ 2) := by rfl

/-- Heading-to-target angle error `\alpha_t = \theta - \mathrm{atan2}(p_y - p_y*, p_x - p_x*)`
(`main.tex:1000`). -/
def unicycleAlpha (x x_ref : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x.ofLp 2 - Real.arctan2 (x.ofLp 1 - x_ref.ofLp 1) (x.ofLp 0 - x_ref.ofLp 0)

/-- Definitional unfolding of `unicycleAlpha`. -/
theorem unicycleAlpha_def (x x_ref : EuclideanSpace ℝ (Fin 3)) :
    unicycleAlpha x x_ref =
      x.ofLp 2 - Real.arctan2 (x.ofLp 1 - x_ref.ofLp 1) (x.ofLp 0 - x_ref.ofLp 0) := by rfl

/-- Line-of-sight angle error `\beta_t = \mathrm{atan2}(p_y - p_y*, p_x - p_x*) - \theta*`
(`main.tex:1001`). -/
def unicycleBeta (x x_ref : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arctan2 (x.ofLp 1 - x_ref.ofLp 1) (x.ofLp 0 - x_ref.ofLp 0) - x_ref.ofLp 2

/-- Definitional unfolding of `unicycleBeta`. -/
theorem unicycleBeta_def (x x_ref : EuclideanSpace ℝ (Fin 3)) :
    unicycleBeta x x_ref =
      Real.arctan2 (x.ofLp 1 - x_ref.ofLp 1) (x.ofLp 0 - x_ref.ofLp 0) - x_ref.ofLp 2 := by rfl

/-- Polar tracking linear velocity `v_t = K_r r_t \cos(\alpha_t)`
(`\eqref{eq:polar-controller-unicycle}`). -/
def unicycleTrackingLinearVel (Kr : ℝ) (x x_ref : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Kr * unicyclePolarRadius x x_ref * Real.cos (unicycleAlpha x x_ref)

/-- Definitional unfolding of `unicycleTrackingLinearVel`. -/
theorem unicycleTrackingLinearVel_def (Kr : ℝ) (x x_ref : EuclideanSpace ℝ (Fin 3)) :
    unicycleTrackingLinearVel Kr x x_ref =
      Kr * unicyclePolarRadius x x_ref * Real.cos (unicycleAlpha x x_ref) := by rfl

/-- Polar tracking angular velocity `w_t` (`\eqref{eq:polar-controller-unicycle}`), matching
`K_\alpha \alpha + K_r \sin(\alpha) \cos(\alpha) (\alpha + \beta) / \alpha` via `Real.sinc` at
`\alpha = 0`. -/
def unicycleTrackingAngularVel (Kr Kα : ℝ) (x x_ref : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let α := unicycleAlpha x x_ref
  let β := unicycleBeta x x_ref
  Kα * α + Kr * (Real.cos α * (Real.sin α + Real.sinc α * β))

/-- Definitional unfolding of `unicycleTrackingAngularVel`. -/
theorem unicycleTrackingAngularVel_def (Kr Kα : ℝ) (x x_ref : EuclideanSpace ℝ (Fin 3)) :
    unicycleTrackingAngularVel Kr Kα x x_ref =
      Kα * unicycleAlpha x x_ref + Kr * (Real.cos (unicycleAlpha x x_ref) *
        (Real.sin (unicycleAlpha x x_ref) +
          Real.sinc (unicycleAlpha x x_ref) * unicycleBeta x x_ref)) := by rfl

/-- Literal agreement of `unicycleTrackingAngularVel` with `\eqref{eq:polar-controller-unicycle}`
whenever `\alpha_t \ne 0`. -/
theorem unicycleTrackingAngularVel_eq_div {Kr Kα : ℝ} {x x_ref : EuclideanSpace ℝ (Fin 3)}
    (hα : unicycleAlpha x x_ref ≠ 0) :
    unicycleTrackingAngularVel Kr Kα x x_ref =
      Kα * unicycleAlpha x x_ref +
        Kr * Real.sin (unicycleAlpha x x_ref) * Real.cos (unicycleAlpha x x_ref) *
          ((unicycleAlpha x x_ref + unicycleBeta x x_ref) / unicycleAlpha x x_ref) := by
  rw [unicycleTrackingAngularVel_def, Real.sinc_of_ne_zero hα]
  field_simp [hα]

/-- Closed-loop unicycle tracking drift along reference trajectory `x_ref`. -/
def unicycleClosedLoopDrift (Kr Kα : ℝ) (x_ref : ℝ≥0 → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) :
    EuclideanSpace ℝ (Fin 3) :=
  unicycleDrift (fun s ↦ unicycleTrackingLinearVel Kr x (x_ref s))
    (fun s ↦ unicycleTrackingAngularVel Kr Kα x (x_ref s)) x u t

/-- Exact radial inner product identity:
`(p_x - p_x*)(v \cos \theta) + (p_y - p_y*)(v \sin \theta) = K_r r^2 \cos^2 \alpha`. -/
theorem unicycleTracking_radial_inner_eq (Kr : ℝ) (x x_ref : EuclideanSpace ℝ (Fin 3)) :
    let dx := x.ofLp 0 - x_ref.ofLp 0
    let dy := x.ofLp 1 - x_ref.ofLp 1
    let v := unicycleTrackingLinearVel Kr x x_ref
    dx * (v * Real.cos (x.ofLp 2)) + dy * (v * Real.sin (x.ofLp 2)) =
      Kr * (unicyclePolarRadius x x_ref) ^ 2 * (Real.cos (unicycleAlpha x x_ref)) ^ 2 := by
  intro dx dy v
  let φ := Real.arctan2 dy dx
  have hdx : dx = unicyclePolarRadius x x_ref * Real.cos φ :=
    (Real.norm_mul_cos_arctan2 dy dx).symm
  have hdy : dy = unicyclePolarRadius x x_ref * Real.sin φ :=
    (Real.norm_mul_sin_arctan2 dy dx).symm
  have hcos_sum : Real.cos φ * Real.cos (x.ofLp 2) + Real.sin φ * Real.sin (x.ofLp 2) =
      Real.cos (unicycleAlpha x x_ref) := by
    rw [unicycleAlpha_def, show x.ofLp 2 - φ = -(φ - x.ofLp 2) by ring, Real.cos_neg, Real.cos_sub]
  calc dx * (v * Real.cos (x.ofLp 2)) + dy * (v * Real.sin (x.ofLp 2))
      = v * (unicyclePolarRadius x x_ref *
          (Real.cos φ * Real.cos (x.ofLp 2) + Real.sin φ * Real.sin (x.ofLp 2))) := by
        rw [hdx, hdy]; ring
    _ = v * (unicyclePolarRadius x x_ref * Real.cos (unicycleAlpha x x_ref)) := by rw [hcos_sum]
    _ = Kr * (unicyclePolarRadius x x_ref) ^ 2 * (Real.cos (unicycleAlpha x x_ref)) ^ 2 := by
        dsimp only [v, unicycleTrackingLinearVel]; ring

/-- Erratum counterexample (`main.tex:1004` vs `main.tex:1007`): choosing positive gains
`K_r > 0, K_\alpha \ge 0` (as stated at `main.tex:1004`) makes `x(t) = (exp(K_r t), 0, 0)` an
exact closed-loop deterministic trajectory tracking `x_ref ≡ 0` whose tracking error diverges
exponentially (`r(t) = exp(K_r t) > 1 = r(0)` for all `t > 0`). -/
theorem unicycle_gain_sign_mismatch_counterexample {Kr Kα : ℝ} (hKr : 0 < Kr) :
    let x_ref : ℝ≥0 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let x : ℝ≥0 → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![Real.exp (Kr * (t : ℝ)), 0, 0]
    IsDetTrajectory (unicycleClosedLoopDrift Kr Kα x_ref) (fun _ ↦ 0) x₀ x ∧
      ∀ t : ℝ≥0, 0 < t → unicyclePolarRadius x₀ 0 < unicyclePolarRadius (x t) 0 := by
  intro x_ref x₀ x
  have hx_eq (t : ℝ≥0) :
      x t = Real.exp (Kr * (t : ℝ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [x, EuclideanSpace.single]
  have hdrift (t : ℝ≥0) : unicycleClosedLoopDrift Kr Kα x_ref (x t) 0 t =
      (Kr * Real.exp (Kr * (t : ℝ))) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    have hx0 : (x t).ofLp 0 = Real.exp (Kr * (t : ℝ)) := rfl
    have hx1 : (x t).ofLp 1 = 0 := rfl
    have hx2 : (x t).ofLp 2 = 0 := rfl
    have hatan : Real.arctan2 ((x t).ofLp 1 - (x_ref t).ofLp 1)
        ((x t).ofLp 0 - (x_ref t).ofLp 0) = 0 := by
      rw [Real.arctan2_eq_zero_iff]
      simp only [x_ref, PiLp.zero_apply, sub_zero, hx0, hx1]
      exact ⟨(Real.exp_pos _).le, trivial⟩
    have hα : unicycleAlpha (x t) (x_ref t) = 0 := by
      rw [unicycleAlpha_def, hx2, hatan, sub_zero]
    have hβ : unicycleBeta (x t) (x_ref t) = 0 := by
      rw [unicycleBeta_def, hatan]; simp [x_ref]
    have hr : unicyclePolarRadius (x t) (x_ref t) = Real.exp (Kr * (t : ℝ)) := by
      rw [unicyclePolarRadius_def]; simp [x_ref, hx0, hx1, Real.sqrt_sq (Real.exp_pos _).le]
    ext i; fin_cases i <;>
      simp [unicycleClosedLoopDrift, unicycleDrift_def, unicycleTrackingLinearVel_def,
        unicycleTrackingAngularVel_def, hα, hβ, hr, hx2, EuclideanSpace.single]
  have hx_cont : Continuous x := by
    rw [show x = fun t : ℝ≥0 ↦
        Real.exp (Kr * (t : ℝ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) from funext hx_eq]
    fun_prop
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [isDetTrajectory_iff]
    refine ⟨by ext i; fin_cases i <;> simp [x, x₀], hx_cont, fun T ↦ ?_, fun t ↦ ?_⟩
    · rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn]
      have hc : Continuous (fun s : ℝ≥0 ↦ unicycleClosedLoopDrift Kr Kα x_ref (x s) 0 s) := by
        rw [show (fun s : ℝ≥0 ↦ unicycleClosedLoopDrift Kr Kα x_ref (x s) 0 s) =
            fun s : ℝ≥0 ↦
              (Kr * Real.exp (Kr * (s : ℝ))) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) from
          funext hdrift]
        fun_prop
      exact hc.continuousOn.integrableOn_compact isCompact_Icc
    · have hderiv : ∀ s : ℝ, HasDerivAt
          (fun r : ℝ ↦ Real.exp (Kr * r) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          ((Kr * Real.exp (Kr * s)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) s := fun s ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (Kr * r)) (Kr * Real.exp (Kr * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul Kr).exp
        exact h1.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      have hint_eq : (∫ s in Set.Iic t, unicycleClosedLoopDrift Kr Kα x_ref (x s) 0 s ∂nnvolume) =
          ∫ r in (0 : ℝ)..(t : ℝ),
            (Kr * Real.exp (Kr * r)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
        rw [setIntegral_Iic_nnvolume_eq_intervalIntegral]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
        rw [uIoc_of_le t.coe_nonneg] at hr
        rw [hdrift r.toNNReal, Real.coe_toNNReal r hr.1.le]
      rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
        (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ))]
      ext i; fin_cases i <;> simp [x, x₀, EuclideanSpace.single]
  · rw [unicyclePolarRadius_def, unicyclePolarRadius_def]
    simp only [x₀, x, PiLp.zero_apply, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)]
    exact Real.one_lt_exp_iff.mpr (mul_pos hKr ht)

/-- Gain-sign repair (`main.tex:1007`, `K_r = -0.8, K_\alpha = -1.5`): for any `K_r \le 0`, the
radial tracking inner product is non-positive everywhere. -/
theorem unicycleTracking_radial_dissipative_of_nonpos {Kr : ℝ} (hKr : Kr ≤ 0)
    (x x_ref : EuclideanSpace ℝ (Fin 3)) :
    (x.ofLp 0 - x_ref.ofLp 0) * (unicycleTrackingLinearVel Kr x x_ref * Real.cos (x.ofLp 2)) +
      (x.ofLp 1 - x_ref.ofLp 1) * (unicycleTrackingLinearVel Kr x x_ref * Real.sin (x.ofLp 2)) ≤
      0 := by
  rw [unicycleTracking_radial_inner_eq]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hKr (sq_nonneg _))
    (sq_nonneg _)

/-- General obstacle-avoidance safety certificate from a `δ`-PRS disjoint from unsafe set `𝒪`. -/
theorem prob_avoid_unsafe_of_disjoint {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin n))} {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    {δ : ℝ} {t : ℝ≥0} {R 𝒪 : Set (EuclideanSpace ℝ (Fin n))}
    (hR : IsProbReachableSet hW f g 𝒳₀ 𝒰 δ t R) (hdisj : Disjoint R 𝒪)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ 𝒳₀) {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    (hu_pc : IsPiecewiseContinuous u) (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsStochTrajectory hW f g u x₀ X) :
    P.real {ω | X t ω ∉ 𝒪} ≥ 1 - δ := by
  have := hW.isProbabilityMeasure
  exact ((isProbReachableSet_iff.mp hR).2 x₀ hx₀ u hu_pc hu_mem X hX).trans (measureReal_mono
    (fun ω hω ↦ Set.disjoint_left.mp hdisj hω) (measure_ne_top P _))

/-- Projection `(p_x, p_y, \theta) \mapsto (p_x, p_y)` onto the planar configuration space. -/
def planarProjection (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1]

@[simp, grind =] theorem planarProjection_ofLp_zero (x : EuclideanSpace ℝ (Fin 3)) :
    (planarProjection x).ofLp 0 = x.ofLp 0 := by rfl

@[simp, grind =] theorem planarProjection_ofLp_one (x : EuclideanSpace ℝ (Fin 3)) :
    (planarProjection x).ofLp 1 = x.ofLp 1 := by rfl

/-- Planar obstacle-avoidance safety certificate (`main.tex:1021-1023`): if the planar image
`planarProjection '' R` of a `\delta`-PRS `R` is disjoint from planar obstacles `𝒪_plane`, then
the vehicle avoids `𝒪_plane` at time `t` with probability at least `1 - \delta`. -/
theorem prob_avoid_plane_unsafe_of_disjoint {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin 3)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin m) ℝ}
    {𝒳₀ : Set (EuclideanSpace ℝ (Fin 3))} {𝒰 : Set (EuclideanSpace ℝ (Fin p))}
    {δ : ℝ} {t : ℝ≥0} {R : Set (EuclideanSpace ℝ (Fin 3))}
    {𝒪_plane : Set (EuclideanSpace ℝ (Fin 2))}
    (hR : IsProbReachableSet hW f g 𝒳₀ 𝒰 δ t R)
    (hdisj : Disjoint (planarProjection '' R) 𝒪_plane)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ 𝒳₀) {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    (hu_pc : IsPiecewiseContinuous u) (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)} (hX : IsStochTrajectory hW f g u x₀ X) :
    P.real {ω | planarProjection (X t ω) ∉ 𝒪_plane} ≥ 1 - δ := by
  have hpre : Disjoint R (planarProjection ⁻¹' 𝒪_plane) :=
    Set.disjoint_left.mpr fun z hzR hzO ↦ Set.disjoint_left.mp hdisj ⟨z, hzR, rfl⟩ hzO
  exact prob_avoid_unsafe_of_disjoint hR hpre hx₀ hu_pc hu_mem hX

/-- Section VIII-C Nonlinear Unicycle time-varying contraction `\delta`-PRS & non-vacuity witness on
`MultiWienerSpace (Fin 3)` (`main.tex:971-1037`), with `x₀ = (5, 5, -2\pi/3)`, `g_t = 0.1`,
`u_t ∈ [-0.03, 0.03]`, `\delta = 10^{-3}`, `\varepsilon = 1/16`, and `99.9%` obstacle safety. -/
theorem unicycle_example_nonvacuity {v w : ℝ≥0 → ℝ} (hv : Continuous v) (hw : Continuous w)
    {x_star : ℝ≥0 → EuclideanSpace ℝ (Fin 3)}
    (hx_star : IsDetTrajectory (unicycleDrift v w) (fun _ ↦ 0)
      (WithLp.toLp 2 ![5, 5, -(2 * Real.pi / 3)]) x_star) (t : ℝ≥0) :
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5, 5, -(2 * Real.pi / 3)]
    let 𝒰 : Set (EuclideanSpace ℝ (Fin 1)) := {u | u.ofLp 0 ∈ Set.Icc (-3 / 100 : ℝ) (3 / 100)}
    let c : ℝ≥0 → ℝ := fun s ↦ |v s| / 2
    let R := Metric.closedBall (x_star t) (timeVaryingContractionRadius c 1 0 (3 / 100) t) +
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3))
        (stochDevBound c (fun _ ↦ 1 / 10) 3 (1 / 1000) (1 / 16) t)
    let hW := isFilteredIndepPreBrownian_multiWiener (Fin 3)
    IsProbReachableSet hW (unicycleDrift v w) (unicycleDiffusion (1 / 10))
      (Metric.closedBall x₀ 0) 𝒰 (1 / 1000) t R ∧
      ∃ X : ℝ≥0 → MultiWienerSpace (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsStochTrajectory hW (unicycleDrift v w) (unicycleDiffusion (1 / 10)) (fun _ ↦ 0) x₀ X ∧
        (multiWienerMeasure (Fin 3)).real {ω | X t ω ∈ R} ≥ 999 / 1000 ∧
        ∀ 𝒪_plane : Set (EuclideanSpace ℝ (Fin 2)),
          Disjoint (planarProjection '' R) 𝒪_plane →
          (multiWienerMeasure (Fin 3)).real {ω | planarProjection (X t ω) ∉ 𝒪_plane} ≥
            999 / 1000 := by
  intro x₀ 𝒰 c R hW
  have hv_int : ∀ T : ℝ≥0, IntegrableOn v (Set.Iic T) nnvolume := fun T ↦ by
    rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn]
    exact hv.continuousOn.integrableOn_compact isCompact_Icc
  have h𝒰_eq : 𝒰 = Metric.closedBall (0 : Euc1) (3 / 100) := by
    ext u; simp [𝒰, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_le, neg_div]
  have hA := hasBoundedSystemRates_unicycle v w hv_int (1 / 10) 𝒰
  have hA2 := hasTimeVaryingContractionBounds_unicycle v w hv_int 𝒰
  have hprs_ball := prop_timeVaryingContraction_reachability_euclidean hW
    (continuous_unicycleDrift hv hw) (continuous_fderiv_unicycleDrift hv) hA hA2
    (0 : Euc1) hx_star h𝒰_eq.symm.subset (r₁ := 0)
    (by norm_num : (1 / 1000 : ℝ) ∈ Set.Ioo 0 1) (by norm_num : (1 / 16 : ℝ) ∈ Set.Ioo 0 1) t
  have hprs : IsProbReachableSet hW (unicycleDrift v w) (unicycleDiffusion (1 / 10))
      (Metric.closedBall x₀ 0) 𝒰 (1 / 1000) t R := by
    rwa [← h𝒰_eq] at hprs_ball
  obtain ⟨X, hX⟩ := exists_unicycle_stochTrajectory hv hw (1 / 10) x₀ (u := fun _ ↦ 0)
    continuous_const
  have hmem0 : (0 : Euc1) ∈ 𝒰 := by simp [𝒰]; constructor <;> norm_num
  have hx₀ : x₀ ∈ Metric.closedBall x₀ 0 := Metric.mem_closedBall_self le_rfl
  refine ⟨hprs, X, hX, ?_, fun 𝒪_plane hdisj ↦ ?_⟩
  · simpa only [show (1 : ℝ) - 1 / 1000 = 999 / 1000 by norm_num] using
      (isProbReachableSet_iff.mp hprs).2 x₀ hx₀ (fun _ ↦ 0) (IsPiecewiseContinuous.const 0)
        (fun _ ↦ hmem0) X hX
  · simpa only [show (1 : ℝ) - 1 / 1000 = 999 / 1000 by norm_num] using
      prob_avoid_plane_unsafe_of_disjoint hprs hdisj hx₀ (IsPiecewiseContinuous.const 0)
        (fun _ ↦ hmem0) hX

end TrackingAndSafety

end Papers.arxiv_2407_12225
end
