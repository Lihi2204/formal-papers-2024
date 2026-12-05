module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v1),
   https://arxiv.org/abs/2407.12225v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12225.Defs
public import Papers.arxiv_2407_12225.Separation

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Dynamics.NonautonomousDichotomy.NormalFormHelpers
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Contraction/Interval Reachability & Inverted Pendulum LMI (`arXiv:2407.12225v1`)
Sections VII–VIII-B (`normedBall`, `HasContractionInputBounds`, `contractionDetRadius`,
`norm_sub_traj_contraction_input_le`, `vecInterval`, `IsInclusionFunction`, `IsEmbeddingTrajectory`,
`mem_vecInterval_of_isEmbeddingTrajectory`, `pendulumDrift`, `weightedLogNorm_le_of_lmi_pair`).
Erratum (`main.tex:958`): `pendulum_transformed_init_counterexample`, repaired in
`pendulum_transformed_init_subset_repaired`.
-/
public section
noncomputable section
open Filter Function MeasureTheory Matrix Set TauCeti
open scoped InnerProductSpace MatrixOrder NNReal Topology
namespace Papers.arxiv_2407_12225
private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M x y
/-! ### 1. Section VII-A: Contraction-Based Deterministic Reachability -/
section ContractionReachability
section NormedBallAPI
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Closed norm ball `{x | ‖e (x - x₀)‖ ≤ r}` on `E` induced by `e : E ≃L[ℝ] F`. -/
def normedBall (e : E ≃L[ℝ] F) (r : ℝ) (x₀ : E) : Set E := {x | ‖e (x - x₀)‖ ≤ r}
/-- Definitional unfolding of `normedBall`. -/
theorem normedBall_def (e : E ≃L[ℝ] F) (r : ℝ) (x₀ : E) :
    normedBall e r x₀ = {x | ‖e (x - x₀)‖ ≤ r} := by rfl
@[simp, grind =] theorem mem_normedBall_iff {e : E ≃L[ℝ] F} {r : ℝ} {x₀ x : E} :
    x ∈ normedBall e r x₀ ↔ ‖e (x - x₀)‖ ≤ r := by rfl
/-- The center `x₀` belongs to `normedBall e r x₀` whenever `0 ≤ r`. -/
theorem mem_normedBall_self (e : E ≃L[ℝ] F) {r : ℝ} (hr : 0 ≤ r) (x₀ : E) :
    x₀ ∈ normedBall e r x₀ := by simpa [sub_self] using hr
/-- Every `normedBall e r x₀` is convex. -/
theorem convex_normedBall (e : E ≃L[ℝ] F) (r : ℝ) (x₀ : E) : Convex ℝ (normedBall e r x₀) :=
  (show normedBall e r x₀ = e ⁻¹' Metric.closedBall (e x₀) r by ext x; simp [dist_eq_norm]) ▸
    (convex_closedBall (e x₀) r).linear_preimage e.toLinearMap
@[simp, grind =] theorem normedBall_refl_eq_closedBall (r : ℝ) (x₀ : E) :
    normedBall (ContinuousLinearEquiv.refl ℝ E) r x₀ = Metric.closedBall x₀ r := by
  ext x; simp [dist_eq_norm]
end NormedBallAPI
/-- Under `Matrix.weightedEuclideanEquivLp P`, `normedBall` equals `Matrix.weightedClosedBall P`. -/
theorem normedBall_weightedEuclidean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) [Fact P.PosDef] (r : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    normedBall (Matrix.weightedEuclideanEquivLp P) r x₀ = Matrix.weightedClosedBall P x₀ r := by
  ext x; rw [mem_normedBall_iff, Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_comm,
    Matrix.weightedDist_def, Matrix.weightedNorm_def, Matrix.norm_weightedEuclidean_apply,
    Matrix.ofWeightedEuclidean_weightedEuclideanEquivLp, inner_toEuclideanLin_eq_dotProduct]
section Assumption2
variable {n p : ℕ} {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
/-- Assumption 2: uniform state logarithmic-norm bound
`\mu_{\mathbb{X}}(D_x f) ≤ c` and input bound `‖D_u f‖_{\mathbb{X}, \mathbb{U}} ≤ ρ`. -/
structure HasContractionInputBounds (eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (𝒰 : Set (EuclideanSpace ℝ (Fin p))) (c ρ : ℝ) : Prop where
  /-- Spatial differentiability of `x ↦ f(x, u, t)`. -/
  diff_x : ∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z u t) x
  /-- Input differentiability of `u ↦ f(x, u, t)`. -/
  diff_u : ∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun v ↦ f x v t) u
  /-- Uniform state logarithmic-norm bound `\mu_{\mathbb{X}}(D_x f(x, u, t)) \le c`. -/
  logNorm_x_le : ∀ t : ℝ≥0, ∀ x, ∀ u ∈ 𝒰, (eX.toContinuousLinearMap ∘L
    fderiv ℝ (fun z ↦ f z u t) x ∘L eX.symm.toContinuousLinearMap).logNorm ≤ c
  /-- Uniform input operator-norm bound `\|D_u f(x, u, t)\|_{\mathbb{X}, \mathbb{U}} \le \rho`. -/
  opNorm_u_le : ∀ t : ℝ≥0, ∀ x, ∀ u ∈ 𝒰, ‖eX.toContinuousLinearMap ∘L
    fderiv ℝ (fun v ↦ f x v t) u ∘L eU.symm.toContinuousLinearMap‖ ≤ ρ
@[simp, grind =] theorem hasContractionInputBounds_iff
    {eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X} {eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c ρ : ℝ} : HasContractionInputBounds eX eU f 𝒰 c ρ ↔
      (∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z u t) x) ∧
      (∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun v ↦ f x v t) u) ∧
      (∀ t : ℝ≥0, ∀ x, ∀ u ∈ 𝒰, (eX.toContinuousLinearMap ∘L fderiv ℝ (fun z ↦ f z u t) x ∘L
        eX.symm.toContinuousLinearMap).logNorm ≤ c) ∧
      (∀ t : ℝ≥0, ∀ x, ∀ u ∈ 𝒰, ‖eX.toContinuousLinearMap ∘L fderiv ℝ (fun v ↦ f x v t) u ∘L
        eU.symm.toContinuousLinearMap‖ ≤ ρ) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
/-- Definitional unfolding of `HasContractionInputBounds`. -/
theorem hasContractionInputBounds_def
    (eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (𝒰 : Set (EuclideanSpace ℝ (Fin p))) (c ρ : ℝ) : HasContractionInputBounds eX eU f 𝒰 c ρ =
      ((∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun z ↦ f z u t) x) ∧
      (∀ x, ∀ u ∈ 𝒰, ∀ t : ℝ≥0, DifferentiableAt ℝ (fun v ↦ f x v t) u) ∧
      (∀ t : ℝ≥0, ∀ x, ∀ u ∈ 𝒰, (eX.toContinuousLinearMap ∘L fderiv ℝ (fun z ↦ f z u t) x ∘L
        eX.symm.toContinuousLinearMap).logNorm ≤ c) ∧
      (∀ t : ℝ≥0, ∀ x, ∀ u ∈ 𝒰, ‖eX.toContinuousLinearMap ∘L fderiv ℝ (fun v ↦ f x v t) u ∘L
        eU.symm.toContinuousLinearMap‖ ≤ ρ)) := propext hasContractionInputBounds_iff
end Assumption2
/-- Contraction deterministic radius at time `t`, guarded at `c = 0` via the Duhamel integral. -/
def contractionDetRadius (c ρ r₁ r₂ : ℝ) (t : ℝ≥0) : ℝ := Real.exp (c * (t : ℝ)) * r₁ +
  (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * ((t : ℝ) - s))) * ρ * r₂
/-- Definitional unfolding of `contractionDetRadius`. -/
theorem contractionDetRadius_def (c ρ r₁ r₂ : ℝ) (t : ℝ≥0) : contractionDetRadius c ρ r₁ r₂ t =
    Real.exp (c * (t : ℝ)) * r₁ +
      (∫ s in (0 : ℝ)..(t : ℝ), Real.exp (c * ((t : ℝ) - s))) * ρ * r₂ := by rfl
@[simp, grind =] theorem contractionDetRadius_at_zero (c ρ r₁ r₂ : ℝ) :
    contractionDetRadius c ρ r₁ r₂ 0 = r₁ := by simp [contractionDetRadius_def]
/-- Closed-form `contractionDetRadius` when `c ≠ 0`. -/
theorem contractionDetRadius_of_ne_zero {c : ℝ} (hc : c ≠ 0) (ρ r₁ r₂ : ℝ) (t : ℝ≥0) :
    contractionDetRadius c ρ r₁ r₂ t =
      Real.exp (c * (t : ℝ)) * r₁ + (ρ / c) * (Real.exp (c * (t : ℝ)) - 1) * r₂ := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ -Real.exp (c * ((t : ℝ) - u)) / c)
      (Real.exp (c * ((t : ℝ) - s))) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ c * ((t : ℝ) - u)) (-c) s :=
      (((hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s)).const_mul c).congr_deriv (by ring)
    exact (h1.exp.neg.div_const c).congr_deriv (by field_simp [hc])
  rw [contractionDetRadius_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ))]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; field_simp [hc]; ring
/-- Closed-form `contractionDetRadius` at `c = 0`: `r₁ + ρ * t * r₂`. -/
theorem contractionDetRadius_zero (ρ r₁ r₂ : ℝ) (t : ℝ≥0) :
    contractionDetRadius 0 ρ r₁ r₂ t = r₁ + ρ * (t : ℝ) * r₂ := by
  simp only [contractionDetRadius_def, zero_mul, Real.exp_zero, one_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; ring
section ContractionBounds
variable {n p : ℕ} {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {eX : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X} {eU : EuclideanSpace ℝ (Fin p) ≃L[ℝ] U}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
  {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c ρ r₁ r₂ : ℝ}
/-- Incremental contraction-input bound (`\eqref{eq:approx-contraction}`). -/
theorem norm_sub_traj_contraction_input_le (hA2 : HasContractionInputBounds eX eU f 𝒰 c ρ)
    {u_star u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x_star₀ x₀ : EuclideanSpace ℝ (Fin n)}
    {x_star x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx_star : IsDetTrajectory f u_star x_star₀ x_star) (hx : IsDetTrajectory f u x₀ x)
    (hx₀ : x₀ ∈ normedBall eX r₁ x_star₀) (hu_ball : ∀ τ, u τ ∈ normedBall eU r₂ (u_star τ))
    (hball_sub : ∀ τ, normedBall eU r₂ (u_star τ) ⊆ 𝒰) (t : ℝ≥0) :
    x t ∈ normedBall eX (contractionDetRadius c ρ r₁ r₂ t) (x_star t) := by
  obtain ⟨hx_ac, hx_d⟩ := hx.absolutelyContinuousOnInterval_and_ae_hasDerivAt t
  obtain ⟨hxs_ac, hxs_d⟩ := hx_star.absolutelyContinuousOnInterval_and_ae_hasDerivAt t
  let z : ℝ → X := fun r ↦ eX (x r.toNNReal - x_star r.toNNReal)
  let V : ℝ → ℝ := fun r ↦ ‖z r‖; let W : ℝ → ℝ := fun r ↦ Real.exp (-c * r) * V r
  have hV_ac : AbsolutelyContinuousOnInterval V 0 (t : ℝ) :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval <|
      eX.toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval (hx_ac.sub hxs_ac)
  have hW_ac : AbsolutelyContinuousOnInterval W 0 (t : ℝ) := (Real.contDiff_exp.comp
    (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval.mul hV_ac
  have hWd_le : ∀ᵐ r ∂volume.restrict (Icc 0 (t : ℝ)),
      deriv W r ≤ Real.exp (-c * r) * (ρ * r₂) := by
    filter_upwards [hx_d, hxs_d, (ae_restrict_iff' measurableSet_Icc).mpr
      (hV_ac.ae_differentiableAt.mono fun r hr ht ↦ hr (uIcc_of_le t.coe_nonneg ▸ ht))] with
      r hrx hrxs hrV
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
        (eX (f (x τ) (u τ) τ - f (x_star τ) (u τ) τ)) ≤ c * V r := by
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
      (Metric.mem_closedBall_self ((norm_nonneg _).trans (hu_ball τ)))
      (by rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]; exact hu_ball τ)
    simp only [ContinuousLinearEquiv.symm_apply_apply, ← map_sub] at hmv
    have hinput := (NormedSpace.normTangentPos_le_norm (z r) _).trans (hmv.trans
      (mul_le_mul_of_nonneg_left (hu_ball τ)
        ((norm_nonneg _).trans (hA2.opNorm_u_le τ (x_star τ) (u τ) hu_mem))))
    have hWd : HasDerivAt W (-c * Real.exp (-c * r) * V r + Real.exp (-c * r) * deriv V r) r :=
      ((((hasDerivAt_id r).const_mul (-c)).congr_deriv (mul_one (-c))).exp.mul
        hrV.hasDerivAt).congr_deriv (by simp only [id_eq]; ring)
    have hV_le : deriv V r ≤ c * V r + ρ * r₂ := by
      have h_eq : deriv V r = NormedSpace.normTangentPos (z r)
          (eX (f (x τ) (u τ) τ - f (x_star τ) (u_star τ) τ)) := hV_eq
      linarith
    rw [hWd.deriv]; linarith [mul_le_mul_of_nonneg_left hV_le (Real.exp_nonneg (-c * r))]
  have hmul := mul_le_mul_of_nonneg_left (hW_ac.integral_deriv_eq_sub ▸
    intervalIntegral.integral_mono_ae_restrict t.coe_nonneg hW_ac.intervalIntegrable_deriv
      (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)) hWd_le)
    (Real.exp_nonneg (c * (t : ℝ)))
  rw [mul_sub, show Real.exp (c * (t : ℝ)) * W (t : ℝ) = V (t : ℝ) by
    dsimp only [W]; rw [← mul_assoc, ← Real.exp_add]; simp, show W 0 = V 0 by simp [W],
    show Real.exp (c * (t : ℝ)) * (∫ r in (0 : ℝ)..(t : ℝ), Real.exp (-c * r) * (ρ * r₂)) =
      (∫ r in (0 : ℝ)..(t : ℝ), Real.exp (c * ((t : ℝ) - r))) * ρ * r₂ by
      rw [intervalIntegral.integral_mul_const, ← mul_assoc, ← intervalIntegral.integral_const_mul]
      simp_rw [← Real.exp_add, show ∀ r, c * (t : ℝ) + -c * r = c * ((t : ℝ) - r) by intro r; ring]
      ring] at hmul
  rw [mem_normedBall_iff, contractionDetRadius_def]
  linarith [show ‖eX (x t - x_star t)‖ = V (t : ℝ) by simp [V, z], mul_le_mul_of_nonneg_left
    (show V 0 ≤ r₁ by simpa [V, z, hx.init_eq, hx_star.init_eq] using hx₀)
    (Real.exp_nonneg (c * (t : ℝ)))]
/-- Contraction-based deterministic reachable set enclosure (`\eqref{eq:approx-contraction}`). -/
theorem detReachableSet_subset_contractionBall (hA2 : HasContractionInputBounds eX eU f 𝒰 c ρ)
    (u_star₀ : EuclideanSpace ℝ (Fin p)) {x_star₀ : EuclideanSpace ℝ (Fin n)}
    {x_star : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx_star : IsDetTrajectory f (fun _ ↦ u_star₀) x_star₀ x_star)
    (hball_sub : normedBall eU r₂ u_star₀ ⊆ 𝒰) (t : ℝ≥0) :
    detReachableSet f (normedBall eX r₁ x_star₀) (normedBall eU r₂ u_star₀) t ⊆
      normedBall eX (contractionDetRadius c ρ r₁ r₂ t) (x_star t) := fun _ hy ↦
  let ⟨_, hx₀, _, hu, _, hx, h⟩ := mem_detReachableSet_iff.mp hy
  h ▸ norm_sub_traj_contraction_input_le hA2 hx_star hx hx₀ hu (fun _ ↦ hball_sub) t
/-- Literal `\eqref{eq:approx-contraction}` reachable set enclosure for `c ≠ 0`. -/
theorem detReachableSet_subset_contractionBall_of_ne_zero (hc : c ≠ 0)
    (hA2 : HasContractionInputBounds eX eU f 𝒰 c ρ) (u_star₀ : EuclideanSpace ℝ (Fin p))
    {x_star₀ : EuclideanSpace ℝ (Fin n)} {x_star : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hx_star : IsDetTrajectory f (fun _ ↦ u_star₀) x_star₀ x_star)
    (hball_sub : normedBall eU r₂ u_star₀ ⊆ 𝒰) (t : ℝ≥0) :
    detReachableSet f (normedBall eX r₁ x_star₀) (normedBall eU r₂ u_star₀) t ⊆
      normedBall eX (Real.exp (c * (t : ℝ)) * r₁ +
        (ρ / c) * (Real.exp (c * (t : ℝ)) - 1) * r₂) (x_star t) :=
  contractionDetRadius_of_ne_zero hc ρ r₁ r₂ t ▸
    detReachableSet_subset_contractionBall hA2 u_star₀ hx_star hball_sub t
end ContractionBounds
end ContractionReachability
/-! ### 2. Section VII-B: Interval-Based Deterministic Reachability -/
section IntervalReachability
/-- Coordinatewise vector interval `[low, high]` in `EuclideanSpace ℝ (Fin n)`. -/
def vecInterval {n : ℕ} (low high : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, low.ofLp i ≤ x.ofLp i ∧ x.ofLp i ≤ high.ofLp i}
/-- Definitional unfolding of `vecInterval`. -/
theorem vecInterval_def {n : ℕ} (low high : EuclideanSpace ℝ (Fin n)) : vecInterval low high =
    {x | ∀ i : Fin n, low.ofLp i ≤ x.ofLp i ∧ x.ofLp i ≤ high.ofLp i} := by rfl
@[simp, grind =] theorem mem_vecInterval_iff {n : ℕ} {low high x : EuclideanSpace ℝ (Fin n)} :
    x ∈ vecInterval low high ↔ ∀ i : Fin n, low.ofLp i ≤ x.ofLp i ∧ x.ofLp i ≤ high.ofLp i := by
  rfl
/-- `vecInterval low high` is nonempty iff `low.ofLp i ≤ high.ofLp i` for every `i`. -/
theorem vecInterval_nonempty_iff {n : ℕ} {low high : EuclideanSpace ℝ (Fin n)} :
    (vecInterval low high).Nonempty ↔ ∀ i : Fin n, low.ofLp i ≤ high.ofLp i :=
  ⟨fun ⟨_, hx⟩ i ↦ (hx i).1.trans (hx i).2, fun h ↦ ⟨low, fun i ↦ ⟨le_rfl, h i⟩⟩⟩
section IntervalDefs
variable {n p : ℕ}
/-- Inclusion function `(F_low, F_high)` bounding `f z w t` on `[x_low, x_high] × [u_low, u_high]`.
-/
def IsInclusionFunction
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (F_low F_high : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)
      → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x_low x_high u_low u_high t, ∀ z ∈ vecInterval x_low x_high, ∀ w ∈ vecInterval u_low u_high,
    ∀ i : Fin n, (F_low x_low x_high u_low u_high t).ofLp i ≤ (f z w t).ofLp i ∧
      (f z w t).ofLp i ≤ (F_high x_low x_high u_low u_high t).ofLp i
/-- Definitional unfolding of `IsInclusionFunction`. -/
theorem isInclusionFunction_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (F_low F_high : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)
      → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)) : IsInclusionFunction f F_low
      F_high = (∀ x_low x_high u_low u_high t, ∀ z ∈ vecInterval x_low x_high,
      ∀ w ∈ vecInterval u_low u_high, ∀ i : Fin n, (F_low x_low x_high u_low u_high t).ofLp i ≤
        (f z w t).ofLp i ∧ (f z w t).ofLp i ≤ (F_high x_low x_high u_low u_high t).ofLp i) := by rfl
@[simp, grind =] theorem isInclusionFunction_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {F_low F_high : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)
      → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)} : IsInclusionFunction f F_low
      F_high ↔ ∀ x_low x_high u_low u_high t, ∀ z ∈ vecInterval x_low x_high,
      ∀ w ∈ vecInterval u_low u_high, ∀ i : Fin n, (F_low x_low x_high u_low u_high t).ofLp i ≤
        (f z w t).ofLp i ∧ (f z w t).ofLp i ≤ (F_high x_low x_high u_low u_high t).ofLp i := by rfl
/-- Carathéodory trajectory `(x_low, x_high)` of the embedding system `\eqref{eq:embedding}`. -/
def IsEmbeddingTrajectory
    (F_low F_high : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)
      → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (u_low u_high : EuclideanSpace ℝ (Fin p)) (x₀_low x₀_high : EuclideanSpace ℝ (Fin n))
    (x_low x_high : ℝ≥0 → EuclideanSpace ℝ (Fin n)) : Prop :=
  x_low 0 = x₀_low ∧ x_high 0 = x₀_high ∧ Continuous x_low ∧ Continuous x_high ∧
    (∀ T : ℝ≥0, IntegrableOn (fun s ↦ F_low (x_low s) (x_high s) u_low u_high s) (Iic T) nnvolume
      ∧ IntegrableOn (fun s ↦ F_high (x_low s) (x_high s) u_low u_high s) (Iic T) nnvolume) ∧
    ∀ t : ℝ≥0,
      x_low t = x₀_low + ∫ s in Iic t, F_low (x_low s) (x_high s) u_low u_high s ∂nnvolume ∧
      x_high t = x₀_high + ∫ s in Iic t, F_high (x_low s) (x_high s) u_low u_high s ∂nnvolume
/-- Definitional unfolding of `IsEmbeddingTrajectory`. -/
theorem isEmbeddingTrajectory_def
    (F_low F_high : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)
      → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (u_low u_high : EuclideanSpace ℝ (Fin p)) (x₀_low x₀_high : EuclideanSpace ℝ (Fin n))
    (x_low x_high : ℝ≥0 → EuclideanSpace ℝ (Fin n)) : IsEmbeddingTrajectory F_low F_high u_low
      u_high x₀_low x₀_high x_low x_high = (x_low 0 = x₀_low ∧ x_high 0 = x₀_high ∧ Continuous
      x_low ∧ Continuous x_high ∧ (∀ T : ℝ≥0, IntegrableOn (fun s ↦ F_low (x_low s) (x_high s)
        u_low u_high s) (Iic T) nnvolume ∧ IntegrableOn (fun s ↦ F_high (x_low s) (x_high s) u_low
        u_high s) (Iic T) nnvolume) ∧ ∀ t : ℝ≥0, x_low t = x₀_low + ∫ s in Iic t, F_low (x_low s)
        (x_high s) u_low u_high s ∂nnvolume ∧ x_high t = x₀_high + ∫ s in Iic t, F_high (x_low s)
        (x_high s) u_low u_high s ∂nnvolume) := by rfl
@[simp, grind =] theorem isEmbeddingTrajectory_iff
    {F_low F_high : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)
      → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {u_low u_high : EuclideanSpace ℝ (Fin p)} {x₀_low x₀_high : EuclideanSpace ℝ (Fin n)}
    {x_low x_high : ℝ≥0 → EuclideanSpace ℝ (Fin n)} : IsEmbeddingTrajectory F_low F_high u_low
      u_high x₀_low x₀_high x_low x_high ↔ x_low 0 = x₀_low ∧ x_high 0 = x₀_high ∧ Continuous
      x_low ∧ Continuous x_high ∧ (∀ T : ℝ≥0, IntegrableOn (fun s ↦ F_low (x_low s) (x_high s)
        u_low u_high s) (Iic T) nnvolume ∧ IntegrableOn (fun s ↦ F_high (x_low s) (x_high s) u_low
        u_high s) (Iic T) nnvolume) ∧ ∀ t : ℝ≥0, x_low t = x₀_low + ∫ s in Iic t, F_low (x_low s)
        (x_high s) u_low u_high s ∂nnvolume ∧ x_high t = x₀_high + ∫ s in Iic t, F_high (x_low s)
        (x_high s) u_low u_high s ∂nnvolume := by rfl
end IntervalDefs
private lemma ac_coord_of_eq_add_integral {n : ℕ} {y g : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {y₀}
    (i : Fin n) (T : ℝ≥0) (hy0 : y 0 = y₀) (hgi : IntegrableOn g (Iic T) nnvolume)
    (hye : ∀ t, y t = y₀ + ∫ s in Iic t, g s ∂nnvolume) :
    AbsolutelyContinuousOnInterval (fun r : ℝ ↦ (y r.toNNReal).ofLp i) 0 (T : ℝ) ∧
      ∀ᵐ r ∂volume.restrict (Icc 0 (T : ℝ)),
        HasDerivAt (fun s : ℝ ↦ (y s.toNNReal).ofLp i) ((g r.toNNReal).ofLp i) r := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    T.coe_nonneg ((integrableOn_Iic_nnvolume_iff_Icc_volume T).mp
      (proj.integrable_comp hgi))).mpr fun r hr ↦ ?_
  have h1 := congrArg proj (hye r.toNNReal)
  rw [map_add, ← ContinuousLinearMap.integral_comp_comm proj (hgi.mono_set (Iic_subset_Iic.mpr
    (Real.toNNReal_le_iff_le_coe.mpr hr.2))), setIntegral_Iic_nnvolume_eq_intervalIntegral,
    Real.coe_toNNReal r hr.1, ← hy0] at h1
  rwa [Real.toNNReal_zero]
private lemma posPart_sub_sum_nonpos {ι : Type*} [Fintype ι] {n : ℕ} (coord : ι → Fin n)
    (y₁ g₁ : ι → ℝ≥0 → EuclideanSpace ℝ (Fin n)) (y₁₀ : ι → EuclideanSpace ℝ (Fin n))
    (h10 : ∀ p, y₁ p 0 = y₁₀ p) (hg₁ : ∀ p T, IntegrableOn (g₁ p) (Iic T) nnvolume)
    (heq₁ : ∀ p t, y₁ p t = y₁₀ p + ∫ s in Iic t, g₁ p s ∂nnvolume)
    (y₂ g₂ : ι → ℝ≥0 → EuclideanSpace ℝ (Fin n)) (y₂₀ : ι → EuclideanSpace ℝ (Fin n))
    (h20 : ∀ p, y₂ p 0 = y₂₀ p) (hg₂ : ∀ p T, IntegrableOn (g₂ p) (Iic T) nnvolume)
    (heq₂ : ∀ p t, y₂ p t = y₂₀ p + ∫ s in Iic t, g₂ p s ∂nnvolume)
    (h0_le : ∀ p, (y₁₀ p).ofLp (coord p) ≤ (y₂₀ p).ofLp (coord p)) (T : ℝ≥0) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ s ≤ T, (∑ p, if 0 < (y₁ p s).ofLp (coord p) - (y₂ p s).ofLp (coord p) then
        (g₁ p s).ofLp (coord p) - (g₂ p s).ofLp (coord p) else 0) ≤
      K * ∑ p, max ((y₁ p s).ofLp (coord p) - (y₂ p s).ofLp (coord p)) 0) :
    ∀ p, ∀ s ≤ T, (y₁ p s).ofLp (coord p) ≤ (y₂ p s).ofLp (coord p) := by
  classical
  let φ : ι → ℝ → ℝ :=
    fun p r ↦ max ((y₁ p r.toNNReal).ofLp (coord p) - (y₂ p r.toNNReal).ofLp (coord p)) 0
  have hd : ∀ p, AbsolutelyContinuousOnInterval (φ p) 0 (T : ℝ) ∧
      (∀ᵐ r ∂volume.restrict (Icc 0 (T : ℝ)), DifferentiableAt ℝ (φ p) r) ∧
      ∀ᵐ r ∂volume.restrict (Icc 0 (T : ℝ)), deriv (φ p) r =
        if 0 < (y₁ p r.toNNReal).ofLp (coord p) - (y₂ p r.toNNReal).ofLp (coord p) then
          (g₁ p r.toNNReal).ofLp (coord p) - (g₂ p r.toNNReal).ofLp (coord p) else 0 := fun p ↦ by
    obtain ⟨h1a, h1d⟩ := ac_coord_of_eq_add_integral (coord p) T (h10 p) (hg₁ p T) (heq₁ p)
    obtain ⟨h2a, h2d⟩ := ac_coord_of_eq_add_integral (coord p) T (h20 p) (hg₂ p T) (heq₂ p)
    have hφ := (lipschitzWith_max_sub_const_zero 0).comp_absolutelyContinuousOnInterval
      (h1a.sub h2a)
    simp only [sub_zero] at hφ
    refine ⟨hφ, (ae_restrict_iff' measurableSet_Icc).mpr
      (hφ.ae_differentiableAt.mono fun r hr ht ↦ hr (uIcc_of_le T.coe_nonneg ▸ ht)), ?_⟩
    filter_upwards [h1d, h2d] with r hr1 hr2; have hgd := hr1.sub hr2
    by_cases hp : 0 < (y₁ p r.toNNReal).ofLp (coord p) - (y₂ p r.toNNReal).ofLp (coord p)
    · simp only [hp, ↓reduceIte]; exact (hgd.congr_of_eventuallyEq <| (hgd.continuousAt.eventually
        (Ioi_mem_nhds hp)).mono fun _ (hs : 0 < _) ↦ max_eq_left hs.le).deriv
    · simp only [hp, ↓reduceIte]; exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s ↦ by
        dsimp only [φ]; rw [max_eq_right (not_lt.mp hp)]; exact le_max_right _ _)
  let E : ℝ → ℝ := fun r ↦ ∑ p, φ p r
  have hE : AbsolutelyContinuousOnInterval E 0 (T : ℝ) :=
    Dynamics.absolutelyContinuousOnInterval_finset_sum Finset.univ φ fun p _ ↦ (hd p).1
  have hEc : ContinuousOn E (Icc 0 (T : ℝ)) := (uIcc_of_le T.coe_nonneg) ▸ hE.continuousOn
  have hE0 : E 0 = 0 := Finset.sum_eq_zero fun p _ ↦ by simpa [φ, h10 p, h20 p] using h0_le p
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hEc
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hK)
    fun t ht ↦ by
      have hEt := hE.mono
        (by rw [uIcc_of_le ht.1, uIcc_of_le T.coe_nonneg]; exact Icc_subset_Icc_right ht.2)
      have hEd : ∀ᵐ r ∂volume.restrict (Icc 0 (T : ℝ)), deriv E r ≤ K * E r := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (ae_all_iff.mpr fun p ↦
          (hd p).2.1), (ae_restrict_iff' measurableSet_Icc).mp (ae_all_iff.mpr fun p ↦
          (hd p).2.2)] with r hrd hde hrb
        rw [(HasDerivAt.fun_sum fun p _ ↦ (hrd hrb p).hasDerivAt).deriv]; simp_rw [hde hrb]
        exact hbound r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hrb.2)
      linarith [hEt.integral_deriv_eq_sub, hE0, intervalIntegral.integral_mono_ae_restrict ht.1
        hEt.intervalIntegrable_deriv (((hEc.mono (Icc_subset_Icc_right ht.2)).const_mul
          K).intervalIntegrable_of_Icc ht.1) (ae_restrict_of_ae_restrict_of_subset
            (Icc_subset_Icc_right ht.2) hEd)]
  intro p s hs; have hsp : φ p (s : ℝ) ≤ 0 := (Finset.single_le_sum (f := fun q ↦ φ q (s : ℝ))
    (fun q _ ↦ le_max_right _ 0) (Finset.mem_univ p)).trans ((hgron (s : ℝ)
      ⟨s.coe_nonneg, by exact_mod_cast hs⟩).trans_eq (by change E 0 * _ = 0; rw [hE0, zero_mul]))
  simp only [φ, Real.toNNReal_coe] at hsp
  linarith [le_max_left ((y₁ p s).ofLp (coord p) - (y₂ p s).ofLp (coord p)) 0]
private lemma norm_clamp_le_two_mul {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {a b c : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    (hc : ∀ i, min (a.ofLp i) (b.ofLp i) ≤ c.ofLp i ∧ c.ofLp i ≤ max (a.ofLp i) (b.ofLp i)) :
    ‖c‖ ≤ 2 * R := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : ∀ i, ‖c.ofLp i‖ ^ 2 ≤ (a.ofLp i) ^ 2 + (b.ofLp i) ^ 2 := fun i ↦ by
    rw [Real.norm_eq_abs, sq_abs]; rcases hc i with ⟨hlo, hhi⟩; rcases le_total (c.ofLp i) 0
    · rcases min_cases (a.ofLp i) (b.ofLp i) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        rw [hm] at hlo <;> nlinarith [sq_nonneg (a.ofLp i), sq_nonneg (b.ofLp i)]
    · rcases max_cases (a.ofLp i) (b.ofLp i) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        rw [hm] at hhi <;> nlinarith [sq_nonneg (a.ofLp i), sq_nonneg (b.ofLp i)]
  calc ‖c‖ ^ 2 = ∑ i, ‖c.ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq c
    _ ≤ ∑ i, ((a.ofLp i) ^ 2 + (b.ofLp i) ^ 2) := Finset.sum_le_sum fun i _ ↦ h1 i
    _ = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    _ ≤ (2 * R) ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2, pow_le_pow_left₀ (norm_nonneg _) hb 2]
private lemma norm_euclidean_le_sum_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ i : Fin n, |v.ofLp i| :=
  le_of_sq_le_sq (by rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs]
                     exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
private lemma abs_sub_clamp_eq {x l h : ℝ} (ho : l ≤ h) :
    |x - max l (min x h)| = max (x - h) 0 + max (l - x) 0 := by
  rcases lt_or_ge x l with h1 | h1 <;> rcases lt_or_ge h x with h2 | h2
  · linarith
  · rw [min_eq_left (h1.le.trans ho), max_eq_left h1.le, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h1.le), max_eq_right (sub_nonpos.mpr (h1.le.trans ho)),
      max_eq_left (sub_nonneg.mpr h1.le), zero_add]
  · rw [min_eq_right h2.le, max_eq_right ho, abs_of_nonneg (sub_nonneg.mpr h2.le),
      max_eq_left (sub_nonneg.mpr h2.le), max_eq_right (sub_nonpos.mpr (ho.trans h2.le)), add_zero]
  · rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero,
      max_eq_right (sub_nonpos.mpr h2), max_eq_right (sub_nonpos.mpr h1), add_zero]
private lemma exists_nnreal_norm_bound_Icc {E : Type*} [SeminormedAddCommGroup E] (T : ℝ≥0)
    (g : ℝ≥0 → E) (hg : Continuous g) : ∃ R : ℝ≥0, ∀ s ≤ T, ‖g s‖ ≤ (R : ℝ) :=
  let ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hg.continuousOn
  ⟨(max M 0).toNNReal, fun s hs ↦
    (hM s ⟨zero_le, hs⟩).trans ((le_max_left M 0).trans (Real.le_coe_toNNReal _))⟩
section IntervalEnclosure
variable {n p : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
/-- Joint continuity of `D_x f` implies uniform local Lipschitz regularity on `closedBall 0 R`. -/
theorem lipschitzOnWith_closedBall_of_continuous_fderiv {u_low u_high : EuclideanSpace ℝ (Fin p)}
    (hf_diff : ∀ z, ∀ w ∈ vecInterval u_low u_high, ∀ s : ℝ≥0,
      DifferentiableAt ℝ (fun x ↦ f x w s) z)
    (hf_fderiv_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × ℝ≥0 ↦
        fderiv ℝ (fun x ↦ f x q.2.1 q.2.2) q.1)) :
    ∀ R T : ℝ≥0, ∃ L : ℝ≥0, ∀ s ≤ T, ∀ w ∈ vecInterval u_low u_high,
      LipschitzOnWith L (fun z ↦ f z w s) (Metric.closedBall 0 R) := fun R T ↦ by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (R : ℝ)).prod
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) (2 * max ‖u_low‖ ‖u_high‖)).prod
      isCompact_Icc)).exists_bound_of_continuousOn hf_fderiv_cont.continuousOn
  refine ⟨(max M 0).toNNReal, fun s hs w hw ↦ (convex_closedBall 0 (R : ℝ)
    ).lipschitzOnWith_of_nnNorm_fderiv_le (fun z _ ↦ hf_diff z w hw s) fun z hz ↦ ?_⟩
  have hw_K : w ∈ Metric.closedBall 0 (2 * max ‖u_low‖ ‖u_high‖) :=
    Metric.mem_closedBall.mpr <| (dist_zero_right w).symm ▸ norm_clamp_le_two_mul
      (le_max_of_le_left (norm_nonneg _)) (le_max_left _ _) (le_max_right _ _)
      fun j ↦ ⟨(hw j).1.trans' (min_le_left _ _), (hw j).2.trans (le_max_right _ _)⟩
  change ‖fderiv ℝ (fun x ↦ f x w s) z‖ ≤ ((max M 0).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (le_max_right M 0)]
  exact (hM (z, w, s) ⟨hz, hw_K, zero_le, hs⟩).trans (le_max_left M 0)
variable {F_low F_high : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
  {u_low u_high : EuclideanSpace ℝ (Fin p)} {x₀_low x₀_high : EuclideanSpace ℝ (Fin n)}
private lemma mem_closedBall_zero_two_mul {n : ℕ} {R : ℝ≥0} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ (R : ℝ)) : x ∈ Metric.closedBall 0 ((2 * R : ℝ≥0) : ℝ) :=
  Metric.mem_closedBall.mpr <|
    (dist_zero_right x).symm ▸ hx.trans (by push_cast; linarith [R.coe_nonneg])
private lemma embedding_ordered {x_low x_high : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hF : IsInclusionFunction f F_low F_high)
    (hF_lip : ∀ R T : ℝ≥0, ∃ L : ℝ≥0, ∀ s ≤ T,
      LipschitzOnWith L (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (F_low q.1 q.2 u_low u_high s, F_high q.1 q.2 u_low u_high s)) (Metric.closedBall 0 R))
    (hemb : IsEmbeddingTrajectory F_low F_high u_low u_high x₀_low x₀_high x_low x_high)
    (hx₀ : ∀ i : Fin n, x₀_low.ofLp i ≤ x₀_high.ofLp i)
    (hu_ord : ∀ j : Fin p, u_low.ofLp j ≤ u_high.ofLp j) (T : ℝ≥0) :
    ∀ s ≤ T, ∀ i : Fin n, (x_low s).ofLp i ≤ (x_high s).ofLp i := fun s hs i ↦ by
  obtain ⟨h0_lo, h0_hi, hc_lo, hc_hi, hint, heq⟩ := hemb
  obtain ⟨R, hR⟩ := exists_nnreal_norm_bound_Icc T (fun s ↦ (x_low s, x_high s))
    (hc_lo.prodMk hc_hi)
  obtain ⟨L, hL⟩ := hF_lip (2 * R) T
  refine posPart_sub_sum_nonpos (id : Fin n → Fin n) (fun _ ↦ x_low)
    (fun _ s ↦ F_low (x_low s) (x_high s) u_low u_high s) (fun _ ↦ x₀_low) (fun _ ↦ h0_lo)
    (fun _ S ↦ (hint S).1) (fun _ t ↦ (heq t).1) (fun _ ↦ x_high)
    (fun _ s ↦ F_high (x_low s) (x_high s) u_low u_high s) (fun _ ↦ x₀_high) (fun _ ↦ h0_hi)
    (fun _ S ↦ (hint S).2) (fun _ t ↦ (heq t).2) hx₀ T (K := (n : ℝ) * (2 * (L : ℝ)))
    (by positivity) (fun s hsT ↦ by
      let y_hi : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i ↦ max ((x_low s).ofLp i) ((x_high s).ofLp i)
      have hRl : ‖x_low s‖ ≤ (R : ℝ) := (le_max_left _ _).trans (hR s hsT)
      have hp1 : (x_low s, x_high s) ∈ Metric.closedBall 0 ((2 * R : ℝ≥0) : ℝ) :=
        Metric.mem_closedBall.mpr <| (dist_zero_right (x_low s, x_high s)).symm ▸
          (hR s hsT).trans (by push_cast; linarith [R.coe_nonneg])
      have hp2 : (x_low s, y_hi) ∈ Metric.closedBall 0 ((2 * R : ℝ≥0) : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]; push_cast
        exact max_le (by linarith [hRl, R.coe_nonneg]) (norm_clamp_le_two_mul R.coe_nonneg hRl
          ((le_max_right _ _).trans (hR s hsT)) fun _ ↦ ⟨min_le_max, le_rfl⟩)
      have hdp : dist (x_low s, x_high s) (x_low s, y_hi) ≤
          ∑ i, max ((x_low s).ofLp i - (x_high s).ofLp i) 0 := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
        refine (norm_euclidean_le_sum_abs _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        simp only [PiLp.sub_apply, y_hi]; rcases le_total ((x_low s).ofLp i) ((x_high s).ofLp i)
          with h | h <;> [rw [max_eq_right h, sub_self, abs_zero, max_eq_right (sub_nonpos.mpr h)];
          rw [max_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h),
            max_eq_left (sub_nonneg.mpr h)]]
      have hlip :=
        ((hL s hsT).dist_le_mul _ hp1 _ hp2).trans (mul_le_mul_of_nonneg_left hdp L.coe_nonneg)
      have hinc := hF (x_low s) y_hi u_low u_high s (x_low s) (fun i ↦ ⟨le_rfl, le_max_left _ _⟩)
        u_low (fun j ↦ ⟨le_rfl, hu_ord j⟩)
      simp only [id_eq]; refine (Finset.sum_le_card_nsmul Finset.univ _
        (2 * (L : ℝ) * ∑ i, max ((x_low s).ofLp i - (x_high s).ofLp i) 0) fun i _ ↦ ?_).trans_eq
        (by simp [nsmul_eq_mul]; ring)
      split_ifs with h
      · have h_lo := (PiLp.norm_apply_le (F_low (x_low s) (x_high s) u_low u_high s -
          F_low (x_low s) y_hi u_low u_high s) i).trans ((le_max_left _ _).trans hlip)
        have h_hi := (PiLp.norm_apply_le (F_high (x_low s) (x_high s) u_low u_high s -
          F_high (x_low s) y_hi u_low u_high s) i).trans ((le_max_right _ _).trans hlip)
        rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_le_iff] at h_lo h_hi
        linarith [(hinc i).1, (hinc i).2]
      · positivity) i s hs
/-- Interval-based deterministic trajectory enclosure (`\eqref{eq:interval}`). -/
theorem mem_vecInterval_of_isEmbeddingTrajectory {x₀ : EuclideanSpace ℝ (Fin n)}
    {x_low x_high x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)}
    (hF : IsInclusionFunction f F_low F_high)
    (hf_lip : ∀ R T : ℝ≥0, ∃ L : ℝ≥0, ∀ s ≤ T, ∀ w ∈ vecInterval u_low u_high,
      LipschitzOnWith L (fun z ↦ f z w s) (Metric.closedBall 0 R))
    (hF_lip : ∀ R T : ℝ≥0, ∃ L : ℝ≥0, ∀ s ≤ T,
      LipschitzOnWith L (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (F_low q.1 q.2 u_low u_high s, F_high q.1 q.2 u_low u_high s)) (Metric.closedBall 0 R))
    (hemb : IsEmbeddingTrajectory F_low F_high u_low u_high x₀_low x₀_high x_low x_high)
    (hx₀ : x₀ ∈ vecInterval x₀_low x₀_high) (hu : ∀ τ, u τ ∈ vecInterval u_low u_high)
    (hx : IsDetTrajectory f u x₀ x) (t : ℝ≥0) : (∀ i : Fin n,
      (x_low t).ofLp i ≤ (x_high t).ofLp i) ∧ x t ∈ vecInterval (x_low t) (x_high t) := by
  have hord := embedding_ordered hF hF_lip hemb (fun i ↦ (hx₀ i).1.trans (hx₀ i).2)
    (fun j ↦ ((hu 0) j).1.trans ((hu 0) j).2) t
  refine ⟨hord t le_rfl, ?_⟩
  obtain ⟨h0_lo, h0_hi, hc_lo, hc_hi, hint, heq⟩ := hemb
  obtain ⟨R, hR⟩ := exists_nnreal_norm_bound_Icc t (fun s ↦ (x s, (x_low s, x_high s)))
    (hx.continuous.prodMk (hc_lo.prodMk hc_hi))
  obtain ⟨Lf, hLf⟩ := hf_lip (2 * R) t
  have hres := posPart_sub_sum_nonpos (Sum.elim id id) (Sum.elim (fun _ ↦ x) (fun _ ↦ x_low))
    (Sum.elim (fun _ s ↦ f (x s) (u s) s) (fun _ s ↦ F_low (x_low s) (x_high s) u_low u_high s))
    (Sum.elim (fun _ ↦ x₀) (fun _ ↦ x₀_low)) (fun | .inl _ => hx.init_eq | .inr _ => h0_lo)
    (fun | .inl _ => fun S ↦ hx.integrableOn S | .inr _ => fun S ↦ (hint S).1)
    (fun | .inl _ => fun τ ↦ hx.eq_add_integral τ | .inr _ => fun τ ↦ (heq τ).1)
    (Sum.elim (fun _ ↦ x_high) (fun _ ↦ x))
    (Sum.elim (fun _ s ↦ F_high (x_low s) (x_high s) u_low u_high s) (fun _ s ↦ f (x s) (u s) s))
    (Sum.elim (fun _ ↦ x₀_high) (fun _ ↦ x₀)) (fun | .inl _ => h0_hi | .inr _ => hx.init_eq)
    (fun | .inl _ => fun S ↦ (hint S).2 | .inr _ => fun S ↦ hx.integrableOn S)
    (fun | .inl _ => fun τ ↦ (heq τ).2 | .inr _ => fun τ ↦ hx.eq_add_integral τ)
    (fun | .inl i => (hx₀ i).2 | .inr i => (hx₀ i).1) t (K := 2 * (n : ℝ) * (Lf : ℝ))
    (by positivity) fun s hst ↦ by
      let z_s : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
        max ((x_low s).ofLp i) (min ((x s).ofLp i) ((x_high s).ofLp i))
      have hz_ball : z_s ∈ Metric.closedBall 0 ((2 * R : ℝ≥0) : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]; push_cast
        refine norm_clamp_le_two_mul R.coe_nonneg ((le_max_left _ _).trans ((le_max_right _ _).trans
          (hR s hst))) ((le_max_right _ _).trans ((le_max_right _ _).trans (hR s hst))) fun i ↦ ?_
        have ho := hord s hst i; rw [min_eq_left ho, max_eq_right ho]
        exact ⟨le_max_left _ _, max_le ho (min_le_right _ _)⟩
      have hdist_xz : dist (x s) z_s ≤ ∑ p, max ((Sum.elim (fun _ ↦ x) (fun _ ↦ x_low) p s).ofLp
          (Sum.elim id id p) - (Sum.elim (fun _ ↦ x_high) (fun _ ↦ x) p s).ofLp
          (Sum.elim id id p)) 0 := by
        rw [dist_eq_norm, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
        refine (norm_euclidean_le_sum_abs _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        simpa only [PiLp.sub_apply, z_s, Sum.elim_inl, Sum.elim_inr, id_eq] using
          abs_sub_clamp_eq (hord s hst i)
      have h_fn := ((hLf s hst (u s) (hu s)).dist_le_mul _ (mem_closedBall_zero_two_mul
        ((le_max_left _ _).trans (hR s hst))) _ hz_ball).trans
        (mul_le_mul_of_nonneg_left hdist_xz Lf.coe_nonneg)
      have hinc := hF (x_low s) (x_high s) u_low u_high s z_s
        (fun i ↦ ⟨le_max_left _ _, max_le (hord s hst i) (min_le_right _ _)⟩) (u s) (hu s)
      refine (Finset.sum_le_card_nsmul Finset.univ _ ((Lf : ℝ) * ∑ p : Fin n ⊕ Fin n,
          max ((Sum.elim (fun _ ↦ x) (fun _ ↦ x_low) p s).ofLp (Sum.elim id id p) -
            (Sum.elim (fun _ ↦ x_high) (fun _ ↦ x) p s).ofLp (Sum.elim id id p)) 0)
        fun p _ ↦ ?_).trans_eq (by simp [Fintype.card_sum, nsmul_eq_mul]; ring)
      split_ifs with hp
      · rcases p with i | i <;>
          have hc := (PiLp.norm_apply_le (f (x s) (u s) s - f z_s (u s) s) i).trans h_fn <;>
          rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_le_iff] at hc
        · simp only [Sum.elim_inl, id_eq]; linarith [(hinc i).2, hc.1]
        · simp only [Sum.elim_inr, id_eq]; linarith [(hinc i).1, hc.2]
      · exact mul_nonneg Lf.coe_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0)
  exact fun i ↦ ⟨hres (Sum.inr i) t le_rfl, hres (Sum.inl i) t le_rfl⟩
/-- Interval-based deterministic reachable set over-approximation (`\eqref{eq:interval}`). -/
theorem detReachableSet_subset_vecInterval {x_low x_high : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    (hF : IsInclusionFunction f F_low F_high)
    (hf_lip : ∀ R T : ℝ≥0, ∃ L : ℝ≥0, ∀ s ≤ T, ∀ w ∈ vecInterval u_low u_high,
      LipschitzOnWith L (fun z ↦ f z w s) (Metric.closedBall 0 R))
    (hF_lip : ∀ R T : ℝ≥0, ∃ L : ℝ≥0, ∀ s ≤ T,
      LipschitzOnWith L (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (F_low q.1 q.2 u_low u_high s, F_high q.1 q.2 u_low u_high s)) (Metric.closedBall 0 R))
    (hemb : IsEmbeddingTrajectory F_low F_high u_low u_high x₀_low x₀_high x_low x_high)
    (t : ℝ≥0) : detReachableSet f (vecInterval x₀_low x₀_high) (vecInterval u_low u_high) t ⊆
      vecInterval (x_low t) (x_high t) := fun _ hy ↦
  let ⟨_, hx₀, _, hu, _, hx, h⟩ := mem_detReachableSet_iff.mp hy
  h ▸ (mem_vecInterval_of_isEmbeddingTrajectory hF hf_lip hF_lip hemb hx₀ hu hx t).2
end IntervalEnclosure
end IntervalReachability
/-! ### 3. Section VIII-B: Inverted Pendulum Model, LMI Contraction & Parallelotope Checks -/
section InvertedPendulum
/-- Deterministic drift of the stabilized inverted pendulum (`\eqref{eq:ip-determine}`). -/
def pendulumDrift (x : EuclideanSpace ℝ (Fin 2)) (_ : EuclideanSpace ℝ (Fin 0)) (_ : ℝ≥0) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 1, 10 * Real.sin (x.ofLp 0) - 20 * x.ofLp 0 - 20 * x.ofLp 1]
/-- Definitional unfolding of `pendulumDrift`. -/
theorem pendulumDrift_def (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) :
    pendulumDrift x u t = WithLp.toLp 2
      ![x.ofLp 1, 10 * Real.sin (x.ofLp 0) - 20 * x.ofLp 0 - 20 * x.ofLp 1] := by rfl
@[simp, grind =] theorem pendulumDrift_ofLp_zero (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) : (pendulumDrift x u t).ofLp 0 = x.ofLp 1 := by rfl
@[simp, grind =] theorem pendulumDrift_ofLp_one (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) : (pendulumDrift x u t).ofLp 1 =
      10 * Real.sin (x.ofLp 0) - 20 * x.ofLp 0 - 20 * x.ofLp 1 := by rfl
/-- Constant diffusion matrix `g_t = [0, 0.1]^\top` of the inverted pendulum (`\eqref{sys: SP}`). -/
def pendulumDiffusion (_ : ℝ≥0) (_ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![(0 : ℝ)], ![1 / 10]]
/-- Definitional unfolding of `pendulumDiffusion`. -/
theorem pendulumDiffusion_def (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumDiffusion t x = Matrix.of ![![(0 : ℝ)], ![1 / 10]] := by rfl
@[simp, grind =] theorem pendulumDiffusion_apply_zero (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumDiffusion t x 0 0 = 0 := by rfl
@[simp, grind =] theorem pendulumDiffusion_apply_one (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) :
    pendulumDiffusion t x 1 0 = 1 / 10 := by rfl
/-- First Jacobian vertex `A₁ = [[0, 1], [-10, -20]]` of the inverted pendulum. -/
def pendulumA1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-10, -20]]
/-- Definitional unfolding of `pendulumA1`. -/
theorem pendulumA1_def : pendulumA1 = Matrix.of ![![(0 : ℝ), 1], ![-10, -20]] := by rfl
/-- Second Jacobian vertex `A₂ = [[0, 1], [-30, -20]]` of the inverted pendulum. -/
def pendulumA2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-30, -20]]
/-- Definitional unfolding of `pendulumA2`. -/
theorem pendulumA2_def : pendulumA2 = Matrix.of ![![(0 : ℝ), 1], ![-30, -20]] := by rfl
/-- Weight matrix `P = [[35.68, 2.21], [2.21, 1.27]]` solving `\eqref{eq:optim}` at `c = -1/2`. -/
def pendulumWeightP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(3568 : ℝ) / 100, 221 / 100], ![221 / 100, 127 / 100]]
/-- Definitional unfolding of `pendulumWeightP`. -/
theorem pendulumWeightP_def : pendulumWeightP =
    Matrix.of ![![(3568 : ℝ) / 100, 221 / 100], ![221 / 100, 127 / 100]] := by rfl
private lemma hasFDerivAt_pendulumDrift (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) : HasFDerivAt (fun z ↦ pendulumDrift z u t)
      (Matrix.toLpCLM 2 (Matrix.of ![![(0 : ℝ), 1], ![10 * Real.cos (x.ofLp 0) - 20, -20]])) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]; simp_rw [hasFDerivWithinAt_univ]
  intro i; have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2 x 0
  have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2 x 1; fin_cases i
  · exact hp1.congr_fderiv (by ext v; simp [Matrix.toLpCLM_apply, dotProduct, Fin.sum_univ_two])
  · exact ((((by simpa [smul_smul, mul_assoc] using
      ((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x hp0).const_mul 10 : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ 10 * Real.sin (z 0))
      ((10 * Real.cos (x 0)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x)).sub
      (hp0.const_mul 20)).sub (hp1.const_mul 20)).congr_fderiv
      (by ext v; simp [Matrix.toLpCLM_apply, dotProduct, Fin.sum_univ_two]; ring)
/-- Spatial differentiability of `pendulumDrift` everywhere on `ℝ²`. -/
theorem differentiableAt_pendulumDrift (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) : DifferentiableAt ℝ (fun z ↦ pendulumDrift z u t) x :=
  (hasFDerivAt_pendulumDrift x u t).differentiableAt
/-- Exact Jacobian matrix `D_x f(x)` of `pendulumDrift`. -/
theorem jacobianMatrix_pendulumDrift (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) : jacobianMatrix (fun z ↦ pendulumDrift z u t) x =
      Matrix.of ![![(0 : ℝ), 1], ![10 * Real.cos (x.ofLp 0) - 20, -20]] := by
  have hclm := (toLpCLM_jacobianMatrix _ x).trans (hasFDerivAt_pendulumDrift x u t).fderiv
  ext i j; have hv := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    (T (EuclideanSpace.single j (1 : ℝ))).ofLp i) hclm
  rw [Matrix.toLpCLM_apply, Matrix.toLpCLM_apply] at hv
  fin_cases i <;> fin_cases j <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    EuclideanSpace.single, Pi.single_apply] using hv
/-- Convex combination decomposition of `jacobianMatrix (fun z ↦ pendulumDrift z u t) x`. -/
theorem jacobianMatrix_pendulumDrift_eq_convexCombo (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) : jacobianMatrix (fun z ↦ pendulumDrift z u t) x =
      ((1 + Real.cos (x.ofLp 0)) / 2) • pendulumA1 +
        ((1 - Real.cos (x.ofLp 0)) / 2) • pendulumA2 := by
  rw [jacobianMatrix_pendulumDrift]; ext i j
  fin_cases i <;> fin_cases j <;> simp [pendulumA1_def, pendulumA2_def] <;> ring
/-- Convex-hull containment `D_x f(x) ∈ convexHull ℝ {pendulumA1, pendulumA2}` for all `x : ℝ²`.
-/
theorem jacobianMatrix_pendulumDrift_mem_convexHull (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) : jacobianMatrix (fun z ↦ pendulumDrift z u t) x ∈
      convexHull ℝ ({pendulumA1, pendulumA2} : Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
  (jacobianMatrix_pendulumDrift_eq_convexCombo x u t).symm ▸ convex_convexHull ℝ
    ({pendulumA1, pendulumA2} : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (subset_convexHull _ _ (mem_insert _ _)) (subset_convexHull _ _ (mem_insert_of_mem _ rfl))
    (by linarith [Real.neg_one_le_cos (x.ofLp 0)])
    (by linarith [Real.cos_le_one (x.ofLp 0)]) (by ring)
/-- General LMI convex-hull contraction lemma (`\eqref{eq:optim}`). -/
theorem weightedLogNorm_le_of_lmi_pair {n : Type*} [Fintype n] [Nonempty n]
    {P A₁ A₂ : Matrix n n ℝ} (hP : P.PosDef) {c : ℝ}
    (h₁ : A₁ᵀ * P + P * A₁ ≤ (2 * c) • P) (h₂ : A₂ᵀ * P + P * A₂ ≤ (2 * c) • P) :
    ∀ B ∈ convexHull ℝ ({A₁, A₂} : Set (Matrix n n ℝ)), hP.weightedLogNorm B ≤ c := by
  let _ : Fact P.PosDef := ⟨hP⟩
  have hc1 : hP.weightedLogNorm A₁ ≤ c := by rw [hP.weightedLogNorm_le_iff, add_comm]; exact h₁
  have hc2 : hP.weightedLogNorm A₂ ≤ c := by rw [hP.weightedLogNorm_le_iff, add_comm]; exact h₂
  have hconv : Convex ℝ {B : Matrix n n ℝ | hP.weightedLogNorm B ≤ c} :=
    fun X hX Y hY a b ha hb hab ↦ by
      change hP.weightedLogNorm X ≤ c at hX; change hP.weightedLogNorm Y ≤ c at hY
      change hP.weightedLogNorm (a • X + b • Y) ≤ c
      rw [hP.weightedLogNorm_eq_logNorm, Matrix.toWeightedCLM_add, Matrix.toWeightedCLM_smul,
        Matrix.toWeightedCLM_smul]; rw [hP.weightedLogNorm_eq_logNorm] at hX hY
      exact (ContinuousLinearMap.logNorm_combo_le ha hb _ _).trans ((add_le_add
        (mul_le_mul_of_nonneg_left hX ha) (mul_le_mul_of_nonneg_left hY hb)).trans_eq
        (by rw [← add_mul, hab, one_mul]))
  exact fun B hB ↦ convexHull_min (fun X hX ↦ by rcases hX with rfl | rfl <;> assumption) hconv hB
/-- Positive definiteness of `pendulumWeightP`. -/
theorem posDef_pendulumWeightP : pendulumWeightP.PosDef := by
  rw [(by ext i j; fin_cases i <;> fin_cases j <;> simp [pendulumWeightP_def] :
    pendulumWeightP.IsHermitian).posDef_fin_two_iff_trace_pos_and_det_pos]
  norm_num [pendulumWeightP_def, Matrix.trace, Matrix.det_fin_two]
private lemma posSemidef_fin_two_of_diag_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hSym : M 0 1 = M 1 0) (h00 : 0 < M 0 0) (hdet : 0 ≤ M 0 0 * M 1 1 - M 0 1 * M 1 0) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec,
    and_iff_right (by ext i j; fin_cases i <;> fin_cases j <;> simp [hSym] : M.IsHermitian)]
  intro v; have hmul : M 0 0 * (star v ⬝ᵥ (M *ᵥ v)) =
      (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 1 0) * v 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial]; rw [hSym]; ring
  exact nonneg_of_mul_nonneg_right (hmul ▸ add_nonneg (sq_nonneg _)
    (mul_nonneg hdet (sq_nonneg _))) h00
/-- First pendulum LMI at `c = -1 / 2`. -/
theorem pendulum_lmi_A1 : pendulumA1ᵀ * pendulumWeightP + pendulumWeightP * pendulumA1 ≤
    (2 * (-1 / 2 : ℝ)) • pendulumWeightP := by
  rw [Matrix.le_iff]; refine posSemidef_fin_two_of_diag_pos ?_ ?_ ?_ <;>
    norm_num [pendulumA1_def, pendulumWeightP_def, Matrix.mul_apply, Fin.sum_univ_two]
/-- Second pendulum LMI at `c = -1 / 2`. -/
theorem pendulum_lmi_A2 : pendulumA2ᵀ * pendulumWeightP + pendulumWeightP * pendulumA2 ≤
    (2 * (-1 / 2 : ℝ)) • pendulumWeightP := by
  rw [Matrix.le_iff]; refine posSemidef_fin_two_of_diag_pos ?_ ?_ ?_ <;>
    norm_num [pendulumA2_def, pendulumWeightP_def, Matrix.mul_apply, Fin.sum_univ_two]
/-- Uniform `pendulumWeightP`-weighted contraction rate `≤ -1 / 2` for `pendulumDrift`. -/
theorem weightedLogNorm_pendulumDrift_le (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) : posDef_pendulumWeightP.weightedLogNorm
      (jacobianMatrix (fun z ↦ pendulumDrift z u t) x) ≤ -1 / 2 :=
  weightedLogNorm_le_of_lmi_pair posDef_pendulumWeightP pendulum_lmi_A1 pendulum_lmi_A2 _
    (jacobianMatrix_pendulumDrift_mem_convexHull x u t)
/-- Concrete `HasContractionInputBounds` instance for `pendulumDrift` (`c = -1/2`, `ρ = 0`). -/
theorem hasContractionInputBounds_pendulumDrift :
    let _ : Fact pendulumWeightP.PosDef := ⟨posDef_pendulumWeightP⟩
    HasContractionInputBounds (Matrix.weightedEuclideanEquivLp pendulumWeightP)
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0))) pendulumDrift univ (-1 / 2) 0 := by
  let _ : Fact pendulumWeightP.PosDef := ⟨posDef_pendulumWeightP⟩
  refine ⟨fun x u _ t ↦ differentiableAt_pendulumDrift x u t,
    fun x u _ t ↦ differentiableAt_const (pendulumDrift x u t), fun t x u _ ↦ ?_, by simp⟩
  rw [← toLpCLM_jacobianMatrix, show (Matrix.weightedEuclideanEquivLp pendulumWeightP
      ).toContinuousLinearMap ∘L Matrix.toLpCLM 2 (jacobianMatrix (fun z ↦ pendulumDrift z u t) x)
      ∘L (Matrix.weightedEuclideanEquivLp pendulumWeightP).symm.toContinuousLinearMap =
      Matrix.toWeightedCLM pendulumWeightP (jacobianMatrix (fun z ↦ pendulumDrift z u t) x) by
    ext v i; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Matrix.weightedEuclideanEquivLp_symm_apply, Matrix.toLpCLM_apply,
      Matrix.weightedEuclideanEquivLp_apply, Matrix.toWeightedCLM_apply],
    ← posDef_pendulumWeightP.weightedLogNorm_eq_logNorm]
  exact weightedLogNorm_pendulumDrift_le x u t
/-- Exact weighted diffusion quadratic form `gᵀ * P * g = [[127 / 10000]]` and `σ = 0.113`
comparison `127 / 10000 ≤ (113 / 1000)^2 ≤ 128 / 10000`. -/
theorem pendulum_weighted_diffusion_le (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) :
    (pendulumDiffusion t x)ᵀ * pendulumWeightP * pendulumDiffusion t x =
      Matrix.of ![![(127 : ℝ) / 10000]] ∧
      (127 : ℝ) / 10000 ≤ (113 / 1000) ^ 2 ∧ (113 / 1000 : ℝ) ^ 2 ≤ 128 / 10000 := by
  refine ⟨?_, by norm_num, by norm_num⟩; ext i j; fin_cases i; fin_cases j
  norm_num [pendulumDiffusion_def, pendulumWeightP_def, Matrix.mul_apply, Fin.sum_univ_two]
/-- Loewner diffusion bound `(L * g) * (L * g)ᵀ ≤ (113 / 1000)^2 • 1` when
`Lᵀ * L = pendulumWeightP`. -/
theorem pendulum_factor_diffusion_le {L : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : Lᵀ * L = pendulumWeightP) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) :
    (L * pendulumDiffusion t x) * (L * pendulumDiffusion t x)ᵀ ≤
      ((113 / 1000 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.le_iff]; let w := L * pendulumDiffusion t x
  have hgram : wᵀ * w = Matrix.of ![![(127 : ℝ) / 10000]] := by
    rw [show wᵀ * w = (pendulumDiffusion t x)ᵀ * (Lᵀ * L) * pendulumDiffusion t x by
      simp only [w, Matrix.transpose_mul, Matrix.mul_assoc], hL]
    exact (pendulum_weighted_diffusion_le t x).1
  have hsum_sq : ∑ i : Fin 2, (w i 0) ^ 2 = (127 : ℝ) / 10000 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Fin.sum_univ_two, ← sq] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hgram
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose])]
  intro v
  have hcs : (∑ i : Fin 2, w i 0 * v i) ^ 2 ≤ (∑ i : Fin 2, (w i 0) ^ 2) * (v ⬝ᵥ v) := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2)) (fun i ↦ w i 0) v
  have hq : star v ⬝ᵥ ((((113 / 1000 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - w * wᵀ) *ᵥ v) =
      (113 / 1000 : ℝ) ^ 2 * (v ⬝ᵥ v) - (∑ i : Fin 2, w i 0 * v i) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.isValue]; norm_num; ring
  have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  rw [hq]; rw [hsum_sq] at hcs
  linarith [mul_le_mul_of_nonneg_right (pendulum_weighted_diffusion_le t x).2.1 hv_nn]
/-- Initial box `[-\pi/10, \pi/10] \times [-1/5, 1/5]` lies in the `pendulumWeightP`-ellipsoid. -/
theorem pendulum_init_subset_weightedClosedBall :
    let x_lo : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(Real.pi / 10), -(1 / 5)]
    let x_hi : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 10, 1 / 5]
    vecInterval x_lo x_hi ⊆
      Matrix.weightedClosedBall pendulumWeightP 0 (Matrix.weightedNorm pendulumWeightP x_hi) := by
  intro x_lo x_hi x hx
  rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_comm, Matrix.weightedDist_def,
    sub_zero, Matrix.weightedNorm_def, Matrix.weightedNorm_def,
    inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
  refine Real.sqrt_le_sqrt ?_
  have hx0 : |x.ofLp 0| ≤ Real.pi / 10 := abs_le.mpr (by simpa [x_lo, x_hi] using hx 0)
  have hx1 : |x.ofLp 1| ≤ 1 / 5 := abs_le.mpr (by simpa [x_lo, x_hi] using hx 1)
  have hsq0 : (x.ofLp 0) ^ 2 ≤ (Real.pi / 10) ^ 2 :=
    sq_abs (x.ofLp 0) ▸ pow_le_pow_left₀ (abs_nonneg _) hx0 2
  have hsq1 : (x.ofLp 1) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
    sq_abs (x.ofLp 1) ▸ pow_le_pow_left₀ (abs_nonneg _) hx1 2
  have hcross : x.ofLp 0 * x.ofLp 1 ≤ (Real.pi / 10) * (1 / 5) :=
    (le_abs_self _).trans (abs_mul (x.ofLp 0) (x.ofLp 1) ▸
      mul_le_mul hx0 hx1 (abs_nonneg _) (by positivity))
  simp only [x_hi, dotProduct, mulVec, pendulumWeightP_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two]; nlinarith
/-- Coordinate transformation matrix `T = [[1, 0.2], [1, 0]]`. -/
def pendulumTransformT : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1 / 5], ![1, 0]]
/-- Definitional unfolding of `pendulumTransformT`. -/
theorem pendulumTransformT_def :
    pendulumTransformT = Matrix.of ![![(1 : ℝ), 1 / 5], ![1, 0]] := by rfl
/-- Counterexample to `T \mathcal{X}_0 \subseteq \overline{\mathcal{Y}}_0` (`main.tex:958`): at
`x = (\pi/10, 1/5)^\top`, `(T x)_0 = \pi/10 + 1/25 > (104/100) (\pi/10)`. -/
theorem pendulum_transformed_init_counterexample :
    let x_lo : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(Real.pi / 10), -(1 / 5)]
    let x_hi : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 10, 1 / 5]
    let y_paper_lo : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![-(104 / 100 * (Real.pi / 10)), -(Real.pi / 10)]
    let y_paper_hi : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![104 / 100 * (Real.pi / 10), Real.pi / 10]
    x_hi ∈ vecInterval x_lo x_hi ∧
      (104 / 100 : ℝ) * (Real.pi / 10) < (pendulumTransformT *ᵥ x_hi.ofLp) 0 ∧
      WithLp.toLp 2 (pendulumTransformT *ᵥ x_hi.ofLp) ∉ vecInterval y_paper_lo y_paper_hi := by
  intro x_lo x_hi y_paper_lo y_paper_hi
  have hgt : (104 / 100 : ℝ) * (Real.pi / 10) < (pendulumTransformT *ᵥ x_hi.ofLp) 0 := by
    rw [show (pendulumTransformT *ᵥ x_hi.ofLp) 0 = Real.pi / 10 + 1 / 25 by
      simp [x_hi, pendulumTransformT_def, mulVec, dotProduct, Fin.sum_univ_two]; norm_num]
    linarith [Real.pi_lt_four]
  refine ⟨fun i ↦ by fin_cases i <;> simp [x_lo, x_hi]; linarith [Real.pi_pos], hgt, fun hm ↦ ?_⟩
  have h0 := (hm 0).2; simp [y_paper_hi] at h0; linarith
/-- Repaired transformed initial interval box (`main.tex:958`): for all
`x ∈ [-\pi/10, \pi/10] \times [-1/5, 1/5]`, `T x` lies in
`[-(\pi/10 + 1/25), \pi/10 + 1/25] \times [-\pi/10, \pi/10]`. -/
theorem pendulum_transformed_init_subset_repaired :
    let x_lo : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(Real.pi / 10), -(1 / 5)]
    let x_hi : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 10, 1 / 5]
    let y_rep_lo : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![-(Real.pi / 10 + 1 / 25), -(Real.pi / 10)]
    let y_rep_hi : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.pi / 10 + 1 / 25, Real.pi / 10]
    ∀ x ∈ vecInterval x_lo x_hi,
      WithLp.toLp 2 (pendulumTransformT *ᵥ x.ofLp) ∈ vecInterval y_rep_lo y_rep_hi := by
  intro x_lo x_hi y_rep_lo y_rep_hi x hx i
  have h0 := hx 0; have h1 := hx 1; simp [x_lo, x_hi] at h0 h1
  fin_cases i <;>
    simp [y_rep_lo, y_rep_hi, pendulumTransformT_def, mulVec, dotProduct, Fin.sum_univ_two] <;>
    constructor <;> linarith
end InvertedPendulum
end Papers.arxiv_2407_12225
end
