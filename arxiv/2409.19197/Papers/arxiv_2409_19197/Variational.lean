module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "Smoothness of linearization by mixing parameters of dichotomy, bounded growth and
   perturbation", arXiv:2409.19197, https://arxiv.org/abs/2409.19197, DOI:
   https://doi.org/10.1007/s00030-026-01264-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19197.Perturbation

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Smoothness of Nonlinear Flows and Variational Propagator

First-order variational theory for the nonlinear ODE $\dot{y} = A(t) y + f(t, y)$ on
$[0, \infty)$ over an arbitrary real Banach space `E`:

1. **Continuous state derivative hypothesis**: `HasContinuousStateFDeriv`, requiring joint
   continuity of $f$, everywhere state differentiability for $t \ge 0$, and joint continuity of
   $\partial_2 f$ on $[0, \infty) \times E$, together with the derivative decay bound
   $\lVert \partial_2 f(t, x) \rVert \le L_f e^{-\theta t}$.
2. **$C^1$ smooth dependence of `nonlinFlow` on initial data**: `ContDiff ℝ 1` of
   $\eta \mapsto y(s, t, \eta)$ via `ODE.contDiff_nonautFlow`.
3. **Variational propagator and operator-norm integral identity**: identification of
   $\partial_\eta y(s, t, \eta)$ with the linear ODE propagator `Dynamics.linearODEEvol` for
   $A(s) + \partial_2 f(s, y(s, t, \eta))$, yielding operator-norm continuity and differentiability
   in $s$ and the variation-of-parameters integral equations for $\partial_\eta y(s, t, \eta)$.
4. **Exponential derivative estimate**: uniform operator-norm bound on
   $\partial_\eta y(s, t, \eta)$ under nonuniform bounded growth, exponential Lipschitz decay, and
   continuous state differentiability with $\varepsilon < \theta$.

## Main declarations

- `Papers.arxiv_2409_19197.HasContinuousStateFDeriv`,
  `Papers.arxiv_2409_19197.hasContinuousStateFDeriv_def`,
  `Papers.arxiv_2409_19197.hasContinuousStateFDeriv_iff`,
  `Papers.arxiv_2409_19197.HasContinuousStateFDeriv.continuousOn`,
  `Papers.arxiv_2409_19197.HasContinuousStateFDeriv.differentiable`,
  `Papers.arxiv_2409_19197.HasContinuousStateFDeriv.continuousOn_fderiv`,
  `Papers.arxiv_2409_19197.HasContinuousStateFDeriv.hasFDerivAt`,
  `Papers.arxiv_2409_19197.HasContinuousStateFDeriv.contDiff_state`: continuous state derivative
  condition and API.
- `Papers.arxiv_2409_19197.norm_fderiv_le_of_hasExpDecayLip`,
  `Papers.arxiv_2409_19197.hasFDerivAt_and_norm_fderiv_le_of_P1_P3`: exponential derivative bound
  under exponentially decaying Lipschitz continuity and state differentiability.
- `Papers.arxiv_2409_19197.contDiff_nonlinFlow`,
  `Papers.arxiv_2409_19197.differentiable_nonlinFlow`,
  `Papers.arxiv_2409_19197.hasFDerivAt_nonlinFlow_state`,
  `Papers.arxiv_2409_19197.continuous_fderiv_nonlinFlow_state`:
  $C^1$ dependence of `nonlinFlow` on the initial condition $\eta$.
- `Papers.arxiv_2409_19197.fderiv_nonlinFlow_eq_linearODEEvol`,
  `Papers.arxiv_2409_19197.continuous_fderiv_nonlinFlow_fst`,
  `Papers.arxiv_2409_19197.hasDerivAt_fderiv_nonlinFlow_fst`,
  `Papers.arxiv_2409_19197.fderiv_nonlinFlow_eq_linEvol_add_intervalIntegral`,
  `Papers.arxiv_2409_19197.fderiv_nonlinFlow_eq_linEvol_sub_intervalIntegral`: variational linear
  ODE propagator, operator-norm regularity in $s$, and variation-of-parameters formulas.
- `Papers.arxiv_2409_19197.differentiableAt_and_norm_fderiv_nonlinFlow_le`,
  `Papers.arxiv_2409_19197.norm_fderiv_nonlinFlow_le`: differentiability-guarded exponential
  bound on $\lVert \partial_\eta y(s, t, \eta) \rVert$.

## Source correspondence

Corresponds to `arXiv:2409.19197` (`Version_2025_nuevo.tex`),
Section 4.1:
- Property `(P3)` (`lines 1332–1334`): `HasContinuousStateFDeriv`.
- Remark `\eqref{cotaderivada}` (`lines 1336–1342`): `norm_fderiv_le_of_hasExpDecayLip`,
  `hasFDerivAt_and_norm_fderiv_le_of_P1_P3`.
- Smooth dependence (`lines 1388–1389`): `contDiff_nonlinFlow`, `differentiable_nonlinFlow`,
  `hasFDerivAt_nonlinFlow_state`, `continuous_fderiv_nonlinFlow_state`.
- Variational equation and integral representation (`line 1357`):
  `fderiv_nonlinFlow_eq_linearODEEvol`, `continuous_fderiv_nonlinFlow_fst`,
  `hasDerivAt_fderiv_nonlinFlow_fst`, `fderiv_nonlinFlow_eq_linEvol_add_intervalIntegral`,
  `fderiv_nonlinFlow_eq_linEvol_sub_intervalIntegral`.
- Derivative estimate (`\label{estimacionderivaY}`, `\eqref{yparcial}`, `lines 1346–1352`):
  `differentiableAt_and_norm_fderiv_nonlinFlow_le`, `norm_fderiv_nonlinFlow_le`.

## Formalization Notes

- **Lemma 3 (`\label{estimacionderivaY}`, `\eqref{yparcial}`, `lines 1346–1352`)**:
  The statement omits hypothesis `(P3)` (`HasContinuousStateFDeriv`) even though `(P3)` is
  introduced immediately above for Section 4.1 (`lines 1332–1334`) and the proof (`line 1357`)
  differentiates $y(s, t, \eta)$ with respect to $\eta$ and invokes $\partial_2 f$ and
  `\eqref{cotaderivada}`. Without `(P3)`, $\eta \mapsto y(s, t, \eta)$ need not be differentiable
  even when all stated hypotheses hold. We include `HasContinuousStateFDeriv f` explicitly in
  `differentiableAt_and_norm_fderiv_nonlinFlow_le` and `norm_fderiv_nonlinFlow_le`, and bundle
  `DifferentiableAt` so `fderiv` cannot evaluate to its junk value `0`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2409_19197

open Dynamics

/-! ### 1. Continuous State Derivative Hypothesis and Exponential Bound -/

section PerturbationP3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous state derivative condition on `[0, ∞)`: `f` is jointly continuous on `[0, ∞) × E`,
differentiable in the state variable at every `t ≥ 0`, and `(t, x) ↦ fderiv ℝ (f t) x` is jointly
continuous on `[0, ∞) × E`. -/
def HasContinuousStateFDeriv (f : ℝ → E → E) : Prop :=
  ContinuousOn (uncurry f) (Ici (0 : ℝ) ×ˢ univ) ∧
    (∀ t ≥ 0, Differentiable ℝ (f t)) ∧
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2) (Ici (0 : ℝ) ×ˢ univ)

lemma hasContinuousStateFDeriv_def (f : ℝ → E → E) :
    HasContinuousStateFDeriv f =
      (ContinuousOn (uncurry f) (Ici (0 : ℝ) ×ˢ univ) ∧
        (∀ t ≥ 0, Differentiable ℝ (f t)) ∧
        ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2) (Ici (0 : ℝ) ×ˢ univ)) := rfl

@[simp, grind =]
lemma hasContinuousStateFDeriv_iff {f : ℝ → E → E} :
    HasContinuousStateFDeriv f ↔
      ContinuousOn (uncurry f) (Ici (0 : ℝ) ×ˢ univ) ∧
        (∀ t ≥ 0, Differentiable ℝ (f t)) ∧
        ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2) (Ici (0 : ℝ) ×ˢ univ) := Iff.rfl

lemma HasContinuousStateFDeriv.continuousOn {f : ℝ → E → E} (h : HasContinuousStateFDeriv f) :
    ContinuousOn (uncurry f) (Ici (0 : ℝ) ×ˢ univ) :=
  h.1

lemma HasContinuousStateFDeriv.differentiable {f : ℝ → E → E} (h : HasContinuousStateFDeriv f)
    {t : ℝ} (ht : 0 ≤ t) : Differentiable ℝ (f t) :=
  h.2.1 t ht

lemma HasContinuousStateFDeriv.continuousOn_fderiv {f : ℝ → E → E}
    (h : HasContinuousStateFDeriv f) :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (f p.1) p.2) (Ici (0 : ℝ) ×ˢ univ) :=
  h.2.2

lemma HasContinuousStateFDeriv.hasFDerivAt {f : ℝ → E → E} (h : HasContinuousStateFDeriv f)
    {t : ℝ} (ht : 0 ≤ t) (x : E) : HasFDerivAt (f t) (fderiv ℝ (f t) x) x :=
  (h.differentiable ht x).hasFDerivAt

/-- For every `t ≥ 0`, the time slice `f t` is `C^1` on `E` when `HasContinuousStateFDeriv f`
holds. -/
theorem HasContinuousStateFDeriv.contDiff_state {f : ℝ → E → E} (h : HasContinuousStateFDeriv f)
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ 1 (f t) := by
  refine contDiff_one_iff_fderiv.mpr ⟨h.differentiable ht, ?_⟩
  exact h.continuousOn_fderiv.comp_continuous (continuous_const.prodMk continuous_id)
    fun x ↦ ⟨ht, mem_univ x⟩

/-- Under `HasExpDecayLipOn f L_f θ`, for every `t ≥ 0` and `x : E`,
`‖fderiv ℝ (f t) x‖ ≤ L_f * exp (-θ * t)`. -/
theorem norm_fderiv_le_of_hasExpDecayLip {f : ℝ → E → E} {L_f θ : ℝ}
    (hP1 : HasExpDecayLipOn f L_f θ) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖fderiv ℝ (f t) x‖ ≤ L_f * Real.exp (-θ * t) := by
  have hC : 0 ≤ L_f * Real.exp (-θ * t) := mul_nonneg hP1.L_f_pos.le (Real.exp_pos _).le
  have hlip : LipschitzWith (L_f * Real.exp (-θ * t)).toNNReal (f t) := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.coe_toNNReal _ hC, dist_eq_norm, dist_eq_norm]
    exact hP1.lip ht y₁ y₂
  simpa only [Real.coe_toNNReal _ hC] using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hlip

/-- Under `HasExpDecayLipOn f L_f θ` and `HasContinuousStateFDeriv f`, for `t ≥ 0` and `x : E`,
`f t` is Fréchet differentiable at `x` with derivative norm bounded by `L_f * exp (-θ * t)`. -/
theorem hasFDerivAt_and_norm_fderiv_le_of_P1_P3 {f : ℝ → E → E} {L_f θ : ℝ}
    (hP1 : HasExpDecayLipOn f L_f θ) (hP3 : HasContinuousStateFDeriv f)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    HasFDerivAt (f t) (fderiv ℝ (f t) x) x ∧ ‖fderiv ℝ (f t) x‖ ≤ L_f * Real.exp (-θ * t) :=
  ⟨hP3.hasFDerivAt ht x, norm_fderiv_le_of_hasExpDecayLip hP1 ht x⟩

end PerturbationP3

/-! ### 2. $C^1$ Smooth Dependence of `nonlinFlow` on Initial State -/

section FlowSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasFDerivAt_odeField {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hP3 : HasContinuousStateFDeriv f) (τ : ℝ) (y : E) :
    HasFDerivAt (odeField A f τ) (clampA A τ + fderiv ℝ (f (max τ 0)) y) y := by
  have heq : odeField A f τ = fun u ↦ clampA A τ u + f (max τ 0) u :=
    funext fun u ↦ odeField_def A f τ u
  rw [heq]
  exact (clampA A τ).hasFDerivAt.add (hP3.hasFDerivAt (le_max_right τ 0) y)

private lemma fderiv_odeField {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hP3 : HasContinuousStateFDeriv f) (τ : ℝ) (y : E) :
    fderiv ℝ (odeField A f τ) y = clampA A τ + fderiv ℝ (f (max τ 0)) y :=
  (hasFDerivAt_odeField hP3 τ y).fderiv

private lemma differentiable_odeField {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hP3 : HasContinuousStateFDeriv f) (τ : ℝ) : Differentiable ℝ (odeField A f τ) :=
  fun y ↦ (hasFDerivAt_odeField hP3 τ y).differentiableAt

private lemma continuous_fderiv_odeField {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hA : ContinuousOn A (Ici 0)) (hP3 : HasContinuousStateFDeriv f) :
    Continuous (fun p : ℝ × E ↦ fderiv ℝ (odeField A f p.1) p.2) := by
  have heq : (fun p : ℝ × E ↦ fderiv ℝ (odeField A f p.1) p.2) =
      fun p : ℝ × E ↦ clampA A p.1 + fderiv ℝ (f (max p.1 0)) p.2 :=
    funext fun p ↦ fderiv_odeField hP3 p.1 p.2
  rw [heq]
  have h1 : Continuous fun p : ℝ × E ↦ clampA A p.1 := (continuous_clampA hA).comp continuous_fst
  have h2 : Continuous fun p : ℝ × E ↦ fderiv ℝ (f (max p.1 0)) p.2 :=
    hP3.continuousOn_fderiv.comp_continuous ((continuous_fst.max continuous_const).prodMk
      continuous_snd) fun p ↦ ⟨le_max_right p.1 0, mem_univ p.2⟩
  exact h1.add h2

private lemma contDiff_odeField {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hA : ContinuousOn A (Ici 0)) (hP3 : HasContinuousStateFDeriv f) (τ : ℝ) :
    ContDiff ℝ 1 (odeField A f τ) :=
  contDiff_one_iff_fderiv.mpr ⟨differentiable_odeField hP3 τ,
    (continuous_fderiv_odeField hA hP3).comp (continuous_const.prodMk continuous_id)⟩

private lemma continuous_iteratedFDeriv_odeField {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hA : ContinuousOn A (Ici 0)) (hP3 : HasContinuousStateFDeriv f)
    {k : ℕ} (hk : (k : ℕ∞) ≤ (0 : ℕ∞) + 1) :
    Continuous (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (odeField A f p.1) p.2) := by
  have hk1 : k ≤ 1 := by
    rw [zero_add] at hk
    exact_mod_cast hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
  · have hfun : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (odeField A f p.1) p.2) =
        (continuousMultilinearCurryFin0 ℝ E E).symm ∘ uncurry (odeField A f) := by
      ext p v
      simp [iteratedFDeriv_zero_apply, uncurry]
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp
      (continuous_uncurry_odeField hA hP3.continuousOn)
  · have hfun : (fun p : ℝ × E ↦ iteratedFDeriv ℝ 1 (odeField A f p.1) p.2) =
        (continuousMultilinearCurryFin1 ℝ E E).symm ∘
          (fun p : ℝ × E ↦ fderiv ℝ (odeField A f p.1) p.2) := by
      ext p v
      simp [iteratedFDeriv_one_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ E E).symm.continuous.comp
      (continuous_fderiv_odeField hA hP3)

section Complete

variable [CompleteSpace E]

private lemma contDiff_nonautFlow_odeField {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hA : ContinuousOn A (Ici 0)) (hP3 : HasContinuousStateFDeriv f) {a b K t s : ℝ}
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    (hK : ∀ τ ∈ Icc a b, ∀ y₁ y₂ : E, ‖odeField A f τ y₁ - odeField A f τ y₂‖ ≤ K * ‖y₁ - y₂‖) :
    ContDiff ℝ 1 (fun η : E ↦ ODE.nonautFlow (odeField A f) a b t η s) := by
  have h01 : ((0 : ℕ∞) : WithTop ℕ∞) + 1 = 1 := by simp
  simpa only [h01] using ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ht hs
    (fun τ _ ↦ by simpa only [h01] using contDiff_odeField hA hP3 τ)
    (fun k hk ↦ (continuous_iteratedFDeriv_odeField hA hP3 hk).continuousOn) hK

private lemma contDiff_nonautFlow_path_odeField {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hA : ContinuousOn A (Ici 0)) (hP3 : HasContinuousStateFDeriv f) {a b K t : ℝ}
    (ht : t ∈ Icc a b)
    (hK : ∀ τ ∈ Icc a b, ∀ y₁ y₂ : E, ‖odeField A f τ y₁ - odeField A f τ y₂‖ ≤ K * ‖y₁ - y₂‖) :
    ContDiff ℝ 1 (fun u : E ↦
      (⟨fun σ : Icc a b ↦ ODE.nonautFlow (odeField A f) a b t u σ,
        (ODE.continuousOn_nonautFlow ht
          (continuous_uncurry_odeField hA hP3.continuousOn).continuousOn hK u).comp_continuous
          continuous_subtype_val fun σ ↦ σ.2⟩ : C(Icc a b, E))) := by
  have h01 : ((0 : ℕ∞) : WithTop ℕ∞) + 1 = 1 := by simp
  simpa only [h01] using ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) ht
    (continuous_uncurry_odeField hA hP3.continuousOn).continuousOn
    (fun τ _ ↦ by simpa only [h01] using contDiff_odeField hA hP3 τ)
    (fun k hk ↦ (continuous_iteratedFDeriv_odeField hA hP3 hk).continuousOn) hK

/-- `C^1` smooth dependence of `nonlinFlow A f s t η` on the initial state `η` under
`HasExpDecayLipOn` and `HasContinuousStateFDeriv`. -/
theorem contDiff_nonlinFlow {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f) (s t : ℝ) :
    ContDiff ℝ 1 (fun η : E ↦ nonlinFlow A f s t η) := by
  let a := min s t - 1
  let b := max s t + 1
  have hs : s ∈ Icc a b := ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
  have ht : t ∈ Icc a b := ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  obtain ⟨K, -, hK⟩ := odeField_lipschitzOn_Icc hA hP1.L_f_pos.le hP1.theta_nonneg
    (fun _ hr ↦ hP1.lip hr) a b
  have heq : (fun η : E ↦ nonlinFlow A f s t η) =
      fun η : E ↦ ODE.nonautFlow (odeField A f) a b t η s :=
    funext fun η ↦ nonlinFlow_eq_nonautFlow hA hP3.continuousOn hP1.L_f_pos.le hP1.theta_nonneg
      (fun _ hr ↦ hP1.lip hr) ht hs η
  rw [heq]
  exact contDiff_nonautFlow_odeField hA hP3 ht hs hK

/-- Global Fréchet differentiability of `η ↦ nonlinFlow A f s t η` on `E` under
`HasExpDecayLipOn` and `HasContinuousStateFDeriv`. -/
theorem differentiable_nonlinFlow {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f) (s t : ℝ) :
    Differentiable ℝ (fun η : E ↦ nonlinFlow A f s t η) :=
  (contDiff_nonlinFlow hA hP1 hP3 s t).differentiable one_ne_zero

/-- Pointwise `HasFDerivAt` for `η ↦ nonlinFlow A f s t η` under `HasExpDecayLipOn` and
`HasContinuousStateFDeriv`. -/
theorem hasFDerivAt_nonlinFlow_state {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f) (s t : ℝ) (η : E) :
    HasFDerivAt (fun u ↦ nonlinFlow A f s t u) (fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η) η :=
  (differentiable_nonlinFlow hA hP1 hP3 s t η).hasFDerivAt

/-- Operator-norm continuity of `η ↦ fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η` under
`HasExpDecayLipOn` and `HasContinuousStateFDeriv`. -/
theorem continuous_fderiv_nonlinFlow_state {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f) (s t : ℝ) :
    Continuous (fun η : E ↦ fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η) :=
  (contDiff_one_iff_fderiv.mp (contDiff_nonlinFlow hA hP1 hP3 s t)).2

/-! ### 3. Variational Linear ODE Propagator and Integral Identities -/

private lemma continuous_variationalGen {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f) (t : ℝ) (η : E) :
    Continuous (fun σ : ℝ ↦ clampA A σ + fderiv ℝ (f (max σ 0)) (nonlinFlow A f σ t η)) := by
  have hy : Continuous fun σ : ℝ ↦ nonlinFlow A f σ t η :=
    continuous_nonlinFlow_fst hA hP3.continuousOn hP1.L_f_pos.le hP1.theta_nonneg
      (fun _ hr ↦ hP1.lip hr) t η
  have h1 : Continuous (clampA A) := continuous_clampA hA
  have h2 : Continuous fun σ : ℝ ↦ fderiv ℝ (f (max σ 0)) (nonlinFlow A f σ t η) :=
    hP3.continuousOn_fderiv.comp_continuous ((continuous_id.max continuous_const).prodMk hy)
      fun σ ↦ ⟨le_max_right σ 0, mem_univ _⟩
  exact h1.add h2

private lemma fderiv_nonlinFlow_eq_integral_dir {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f) {a b t r : ℝ} (ht : t ∈ Icc a b) (hr : r ∈ Icc a b)
    (η ζ : E) :
    fderiv ℝ (fun u ↦ nonlinFlow A f r t u) η ζ =
      ζ + ∫ σ in t..r,
        (clampA A σ + fderiv ℝ (f (max σ 0)) (nonlinFlow A f σ t η))
          (fderiv ℝ (fun u ↦ nonlinFlow A f σ t u) η ζ) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hode_cont : ContinuousOn (uncurry (odeField A f)) (Icc a b ×ˢ univ) :=
    (continuous_uncurry_odeField hA hP3.continuousOn).continuousOn
  obtain ⟨K, hK0, hK⟩ := odeField_lipschitzOn_Icc hA hP1.L_f_pos.le hP1.theta_nonneg
    (fun _ hr0 ↦ hP1.lip hr0) a b
  let Φ : E → C(Icc a b, E) := fun u ↦
    ⟨fun σ : Icc a b ↦ ODE.nonautFlow (odeField A f) a b t u σ,
      (ODE.continuousOn_nonautFlow ht hode_cont hK u).comp_continuous continuous_subtype_val
        fun σ ↦ σ.2⟩
  have hΦ : ContDiff ℝ 1 Φ := contDiff_nonautFlow_path_odeField hA hP3 ht hK
  let w : C(Icc a b, E) := fderiv ℝ Φ η ζ
  have hw_eq : ∀ σ ∈ Icc a b,
      fderiv ℝ (fun u ↦ ODE.nonautFlow (odeField A f) a b t u σ) η ζ =
        w (projIcc a b hab σ) := fun σ hσ ↦ by
    have hcomp : (fun u ↦ ODE.nonautFlow (odeField A f) a b t u σ) =
        (ContinuousMap.evalCLM (R := ℝ) (⟨σ, hσ⟩ : Icc a b)) ∘ Φ := rfl
    have hd : HasFDerivAt (fun u ↦ ODE.nonautFlow (odeField A f) a b t u σ)
        ((ContinuousMap.evalCLM (R := ℝ) (⟨σ, hσ⟩ : Icc a b)).comp (fderiv ℝ Φ η)) η := by
      rw [hcomp]
      exact (ContinuousMap.evalCLM (R := ℝ) (⟨σ, hσ⟩ : Icc a b)).hasFDerivAt.comp η
        ((hΦ.differentiable one_ne_zero η).hasFDerivAt)
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
      projIcc_of_mem hab hσ]
  let F_scal : ℝ → ℝ → E := fun τ σ ↦
    odeField A f σ (ODE.nonautFlow (odeField A f) a b t (η + τ • ζ) σ)
  let F'_scal : ℝ → ℝ → E := fun τ σ ↦
    fderiv ℝ (odeField A f σ) (ODE.nonautFlow (odeField A f) a b t (η + τ • ζ) σ)
      (fderiv ℝ (fun u ↦ ODE.nonautFlow (odeField A f) a b t u σ) (η + τ • ζ) ζ)
  have hF_cont : ∀ τ : ℝ, ContinuousOn (F_scal τ) (Icc a b) := fun τ ↦
    (continuous_uncurry_odeField hA hP3.continuousOn).comp_continuousOn
      (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht hode_cont hK (η + τ • ζ)))
  have hsub_uIcc : uIcc t r ⊆ Icc a b := uIcc_subset_Icc ht hr
  have hsub_uIoc : Ι t r ⊆ Icc a b := uIoc_subset_uIcc.trans hsub_uIcc
  have hF'_meas : AEStronglyMeasurable (F'_scal 0) (volume.restrict (Ι t r)) := by
    have hD_cont : ContinuousOn
        (fun σ ↦ fderiv ℝ (odeField A f σ) (ODE.nonautFlow (odeField A f) a b t η σ))
        (Icc a b) :=
      (continuous_fderiv_odeField hA hP3).comp_continuousOn
        (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht hode_cont hK η))
    have hw_cont : Continuous fun σ : ℝ ↦ w (projIcc a b hab σ) :=
      w.continuous.comp (continuous_projIcc (h := hab))
    have hprod : ContinuousOn (fun σ ↦ F'_scal 0 σ) (Icc a b) :=
      (hD_cont.clm_apply hw_cont.continuousOn).congr fun σ hσ ↦ by
        simp only [F'_scal, zero_smul, add_zero, hw_eq σ hσ]
    exact (hprod.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc
  obtain ⟨M_A, hM_A⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (continuous_clampA hA).continuousOn
  let C : ℝ := (max M_A 0 + L_f) * Real.exp (K * (b - a)) * ‖ζ‖
  have hbound : ∀ᵐ σ ∂volume, σ ∈ Ι t r → ∀ τ ∈ (univ : Set ℝ), ‖F'_scal τ σ‖ ≤ C := by
    refine Eventually.of_forall fun σ hσ τ _ ↦ ?_
    have hσ_icc : σ ∈ Icc a b := hsub_uIoc hσ
    have hσ0 : 0 ≤ max σ 0 := le_max_right σ 0
    have hexp1 : Real.exp (-θ * max σ 0) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP1.theta_nonneg) hσ0)
    have hD_bd :
        ‖fderiv ℝ (odeField A f σ) (ODE.nonautFlow (odeField A f) a b t (η + τ • ζ) σ)‖ ≤
          max M_A 0 + L_f := by
      rw [fderiv_odeField hP3]
      have h1 : ‖clampA A σ‖ ≤ max M_A 0 := (hM_A σ hσ_icc).trans (le_max_left M_A 0)
      have h2 : ‖fderiv ℝ (f (max σ 0)) (ODE.nonautFlow (odeField A f) a b t (η + τ • ζ) σ)‖ ≤
          L_f :=
        (norm_fderiv_le_of_hasExpDecayLip hP1 hσ0 _).trans
          (mul_le_of_le_one_right hP1.L_f_pos.le hexp1)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hflow_bd :
        ‖fderiv ℝ (fun u ↦ ODE.nonautFlow (odeField A f) a b t u σ) (η + τ • ζ)‖ ≤
          Real.exp (K * (b - a)) := by
      have h1 := ODE.norm_fderiv_nonautFlow_le ht hσ_icc hode_cont hK (η + τ • ζ)
      have habs : |σ - t| ≤ b - a := by
        rw [abs_le]
        constructor <;> linarith [hσ_icc.1, hσ_icc.2, ht.1, ht.2]
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hK0))
    have hML_nn : 0 ≤ max M_A 0 + L_f := add_nonneg (le_max_right M_A 0) hP1.L_f_pos.le
    calc ‖F'_scal τ σ‖
        ≤ ‖fderiv ℝ (odeField A f σ) (ODE.nonautFlow (odeField A f) a b t (η + τ • ζ) σ)‖ *
            ‖fderiv ℝ (fun u ↦ ODE.nonautFlow (odeField A f) a b t u σ) (η + τ • ζ) ζ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (max M_A 0 + L_f) * (Real.exp (K * (b - a)) * ‖ζ‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hflow_bd (norm_nonneg _))
      _ = C := by ring
  have hdiff : ∀ᵐ σ ∂volume, σ ∈ Ι t r → ∀ τ ∈ (univ : Set ℝ),
      HasDerivAt (fun τ' ↦ F_scal τ' σ) (F'_scal τ σ) τ := by
    refine Eventually.of_forall fun σ hσ τ _ ↦ ?_
    have hσ_icc : σ ∈ Icc a b := hsub_uIoc hσ
    have hline : HasDerivAt (fun τ' : ℝ ↦ η + τ' • ζ) ζ τ := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id τ).smul_const ζ).const_add η
    have hflow_cd := contDiff_nonautFlow_odeField hA hP3 ht hσ_icc hK
    have hd1 : HasFDerivAt (fun u : E ↦ ODE.nonautFlow (odeField A f) a b t u σ)
        (fderiv ℝ (fun u ↦ ODE.nonautFlow (odeField A f) a b t u σ) (η + τ • ζ))
        (η + τ • ζ) :=
      (hflow_cd.differentiable one_ne_zero (η + τ • ζ)).hasFDerivAt
    have hd2 : HasFDerivAt (odeField A f σ)
        (fderiv ℝ (odeField A f σ) (ODE.nonautFlow (odeField A f) a b t (η + τ • ζ) σ))
        (ODE.nonautFlow (odeField A f) a b t (η + τ • ζ) σ) :=
      (differentiable_odeField hP3 σ _).hasFDerivAt
    exact (hd2.comp (η + τ • ζ) hd1).comp_hasDerivAt τ hline
  have hint_deriv :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := F_scal) (F' := F'_scal) (x₀ := (0 : ℝ)) (s := univ) (a := t) (b := r)
      (bound := fun _ ↦ C) univ_mem
      (Eventually.of_forall fun τ ↦ ((hF_cont τ).mono hsub_uIoc).aestronglyMeasurable
        measurableSet_uIoc)
      ((hF_cont 0).mono hsub_uIcc).intervalIntegrable hF'_meas hbound intervalIntegrable_const
      hdiff).2
  have hflow_r_cd := contDiff_nonautFlow_odeField hA hP3 ht hr hK
  have hline0 : HasDerivAt (fun τ : ℝ ↦ η + τ • ζ) ζ 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add η
  have hlhs_deriv : HasDerivAt (fun τ : ℝ ↦ ODE.nonautFlow (odeField A f) a b t (η + τ • ζ) r)
      (fderiv ℝ (fun u ↦ ODE.nonautFlow (odeField A f) a b t u r) η ζ) 0 := by
    have hd_at : HasFDerivAt (fun u : E ↦ ODE.nonautFlow (odeField A f) a b t u r)
        (fderiv ℝ (fun u ↦ ODE.nonautFlow (odeField A f) a b t u r) η) (η + (0 : ℝ) • ζ) := by
      simpa only [zero_smul, add_zero] using (hflow_r_cd.differentiable one_ne_zero η).hasFDerivAt
    exact hd_at.comp_hasDerivAt 0 hline0
  have hrhs_deriv : HasDerivAt (fun τ : ℝ ↦ η + τ • ζ + ∫ σ in t..r, F_scal τ σ)
      (ζ + ∫ σ in t..r, F'_scal 0 σ) 0 :=
    hline0.add hint_deriv
  have hfun_eq : (fun τ : ℝ ↦ ODE.nonautFlow (odeField A f) a b t (η + τ • ζ) r) =
      fun τ : ℝ ↦ η + τ • ζ + ∫ σ in t..r, F_scal τ σ :=
    funext fun τ ↦ ODE.nonautFlow_eq_integral ht hode_cont hK (η + τ • ζ) hr
  rw [hfun_eq] at hlhs_deriv
  have heq_val := hlhs_deriv.unique hrhs_deriv
  have hcongr_lhs : (fun u : E ↦ ODE.nonautFlow (odeField A f) a b t u r) =
      fun u : E ↦ nonlinFlow A f r t u :=
    funext fun u ↦ (nonlinFlow_eq_nonautFlow hA hP3.continuousOn hP1.L_f_pos.le hP1.theta_nonneg
      (fun _ hr0 ↦ hP1.lip hr0) ht hr u).symm
  rw [hcongr_lhs] at heq_val
  refine heq_val.trans (congrArg (ζ + ·) (intervalIntegral.integral_congr fun σ hσ ↦ ?_))
  have hσ_icc : σ ∈ Icc a b := hsub_uIcc hσ
  have hcongr_σ : (fun u : E ↦ ODE.nonautFlow (odeField A f) a b t u σ) =
      fun u : E ↦ nonlinFlow A f σ t u :=
    funext fun u ↦ (nonlinFlow_eq_nonautFlow hA hP3.continuousOn hP1.L_f_pos.le hP1.theta_nonneg
      (fun _ hr0 ↦ hP1.lip hr0) ht hσ_icc u).symm
  simp only [F'_scal, zero_smul, add_zero, hcongr_σ, congrFun hcongr_σ η, fderiv_odeField hP3]

/-- Identification of the state Fréchet derivative `fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η`
with the linear ODE propagator `Dynamics.linearODEEvol` of the variational equation
`v' = (clampA A σ + fderiv ℝ (f (max σ 0)) (nonlinFlow A f σ t η)) v`. -/
theorem fderiv_nonlinFlow_eq_linearODEEvol {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f) (s t : ℝ) (η : E) :
    fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η =
      linearODEEvol
        (fun σ ↦ clampA A σ + fderiv ℝ (f (max σ 0)) (nonlinFlow A f σ t η)) s t := by
  let G_gen : ℝ → E →L[ℝ] E :=
    fun σ ↦ clampA A σ + fderiv ℝ (f (max σ 0)) (nonlinFlow A f σ t η)
  have hG_cont : Continuous G_gen := continuous_variationalGen hA hP1 hP3 t η
  let a := min s t - 1
  let b := max s t + 1
  have hs : s ∈ Icc a b := ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
  have ht : t ∈ Icc a b := ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  have hab : a ≤ b := ht.1.trans ht.2
  have hode_cont : ContinuousOn (uncurry (odeField A f)) (Icc a b ×ˢ univ) :=
    (continuous_uncurry_odeField hA hP3.continuousOn).continuousOn
  obtain ⟨K, -, hK⟩ := odeField_lipschitzOn_Icc hA hP1.L_f_pos.le hP1.theta_nonneg
    (fun _ hr0 ↦ hP1.lip hr0) a b
  let Φ : E → C(Icc a b, E) := fun u ↦
    ⟨fun σ : Icc a b ↦ ODE.nonautFlow (odeField A f) a b t u σ,
      (ODE.continuousOn_nonautFlow ht hode_cont hK u).comp_continuous continuous_subtype_val
        fun σ ↦ σ.2⟩
  have hΦ : ContDiff ℝ 1 Φ := contDiff_nonautFlow_path_odeField hA hP3 ht hK
  let F_lin : ℝ → E → E := fun σ y ↦ G_gen σ y
  have hF_lin_cont : ContinuousOn (uncurry F_lin) (Icc a b ×ˢ univ) :=
    (hG_cont.comp continuous_fst).clm_apply continuous_snd |>.continuousOn
  obtain ⟨M_G, hM_G⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hG_cont.continuousOn
  have hF_lin_lip : ∀ σ ∈ Icc a b, ∀ y₁ y₂ : E, ‖F_lin σ y₁ - F_lin σ y₂‖ ≤ M_G * ‖y₁ - y₂‖ :=
    fun σ hσ y₁ y₂ ↦ by
      simpa only [F_lin, ← map_sub] using ((G_gen σ).le_opNorm (y₁ - y₂)).trans
        (mul_le_mul_of_nonneg_right (hM_G σ hσ) (norm_nonneg _))
  ext ζ
  let v : ℝ → E := fun r ↦ fderiv ℝ (fun u ↦ nonlinFlow A f r t u) η ζ
  let w : ℝ → E := fun r ↦ linearODEEvol G_gen r t ζ
  have hv_cont : ContinuousOn v (Icc a b) := by
    let p : C(Icc a b, E) := fderiv ℝ Φ η ζ
    have hp_cont : Continuous fun σ : ℝ ↦ p (projIcc a b hab σ) :=
      p.continuous.comp (continuous_projIcc (h := hab))
    refine hp_cont.continuousOn.congr fun σ hσ ↦ ?_
    have hcongr : (fun u : E ↦ nonlinFlow A f σ t u) =
        (ContinuousMap.evalCLM (R := ℝ) (⟨σ, hσ⟩ : Icc a b)) ∘ Φ :=
      funext fun u ↦ nonlinFlow_eq_nonautFlow hA hP3.continuousOn hP1.L_f_pos.le hP1.theta_nonneg
        (fun _ hr0 ↦ hP1.lip hr0) ht hσ u
    have hd : HasFDerivAt (fun u ↦ nonlinFlow A f σ t u)
        ((ContinuousMap.evalCLM (R := ℝ) (⟨σ, hσ⟩ : Icc a b)).comp (fderiv ℝ Φ η)) η := by
      rw [hcongr]
      exact (ContinuousMap.evalCLM (R := ℝ) (⟨σ, hσ⟩ : Icc a b)).hasFDerivAt.comp η
        ((hΦ.differentiable one_ne_zero η).hasFDerivAt)
    simp only [v, hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
      projIcc_of_mem hab hσ, p]
  have hv_init : v t = ζ := by
    have hid : (fun u : E ↦ nonlinFlow A f t t u) = fun u ↦ u :=
      funext fun u ↦ nonlinFlow_self A f t u
    simp only [v, hid, fderiv_fun_id, ContinuousLinearMap.id_apply]
  have hv_deriv : ∀ r ∈ Ioo a b, HasDerivAt v (F_lin r (v r)) r := fun r hr ↦ by
    have hr_icc : r ∈ Icc a b := Ioo_subset_Icc_self hr
    let v_ext : ℝ → E := fun σ ↦ v (projIcc a b hab σ)
    have hv_ext_cont : Continuous v_ext :=
      hv_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
        fun σ ↦ (projIcc a b hab σ).2
    have hg_cont : Continuous fun σ : ℝ ↦ G_gen σ (v_ext σ) := hG_cont.clm_apply hv_ext_cont
    have hprim : HasDerivAt (fun ρ ↦ ζ + ∫ σ in t..ρ, G_gen σ (v_ext σ)) (G_gen r (v r)) r := by
      simpa only [v_ext, projIcc_of_mem hab hr_icc] using
        (hg_cont.integral_hasStrictDerivAt t r).hasDerivAt.const_add ζ
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with ρ hρ
    dsimp only [v]
    rw [fderiv_nonlinFlow_eq_integral_dir hA hP1 hP3 ht hρ η ζ]
    refine congrArg (ζ + ·) (intervalIntegral.integral_congr fun σ hσ ↦ ?_)
    simp only [G_gen, v, v_ext, projIcc_of_mem hab (uIcc_subset_Icc ht hρ hσ)]
  have hw_deriv : ∀ r : ℝ, HasDerivAt w (F_lin r (w r)) r := fun r ↦ by
    simpa only [w, F_lin, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      ((isLinearODEEvol_linearODEEvol hG_cont).hasDerivAt_fst r t).clm_apply
        (hasDerivAt_const r ζ)
  have hw_cont : ContinuousOn w (Icc a b) :=
    (continuous_iff_continuousAt.mpr fun r ↦ (hw_deriv r).continuousAt).continuousOn
  have hw_init : w t = ζ := by
    simp only [w, (isLinearODEEvol_linearODEEvol hG_cont).diag t, ContinuousLinearMap.id_apply]
  have hv_eq := ODE.eq_nonautFlow_of_hasDerivAt ht hF_lin_cont hF_lin_lip
    hv_cont hv_init hv_deriv hs
  have hw_eq := ODE.eq_nonautFlow_of_hasDerivAt ht hF_lin_cont hF_lin_lip hw_cont hw_init
    (fun r _ ↦ hw_deriv r) hs
  exact hv_eq.trans hw_eq.symm

/-- Operator-norm continuity of `s ↦ fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η` on `ℝ`. -/
theorem continuous_fderiv_nonlinFlow_fst {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f) (t : ℝ) (η : E) :
    Continuous (fun s : ℝ ↦ fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η) := by
  have hG_cont := continuous_variationalGen hA hP1 hP3 t η
  have heq : (fun s : ℝ ↦ fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η) =
      fun s ↦ linearODEEvol
        (fun σ ↦ clampA A σ + fderiv ℝ (f (max σ 0)) (nonlinFlow A f σ t η)) s t :=
    funext fun s ↦ fderiv_nonlinFlow_eq_linearODEEvol hA hP1 hP3 s t η
  rw [heq]
  exact continuous_iff_continuousAt.mpr fun s ↦
    ((isLinearODEEvol_linearODEEvol hG_cont).hasDerivAt_fst s t).continuousAt

/-- Operator-norm derivative of `s ↦ fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η` for `0 ≤ s`. -/
theorem hasDerivAt_fderiv_nonlinFlow_fst {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (η : E) :
    HasDerivAt (fun r : ℝ ↦ fderiv ℝ (fun u ↦ nonlinFlow A f r t u) η)
      ((A s + fderiv ℝ (f s) (nonlinFlow A f s t η)).comp
        (fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η)) s := by
  let G_gen : ℝ → E →L[ℝ] E :=
    fun σ ↦ clampA A σ + fderiv ℝ (f (max σ 0)) (nonlinFlow A f σ t η)
  have hG_cont := continuous_variationalGen hA hP1 hP3 t η
  have hd := (isLinearODEEvol_linearODEEvol hG_cont).hasDerivAt_fst s t
  have hcongr : (fun r : ℝ ↦ linearODEEvol G_gen r t) =
      fun r : ℝ ↦ fderiv ℝ (fun u ↦ nonlinFlow A f r t u) η :=
    funext fun r ↦ (fderiv_nonlinFlow_eq_linearODEEvol hA hP1 hP3 r t η).symm
  rw [hcongr] at hd
  simpa only [G_gen, clampA_of_nonneg _ hs, max_eq_left hs,
    fderiv_nonlinFlow_eq_linearODEEvol hA hP1 hP3 s t η] using hd

/-- **Variation of parameters for the flow derivative (forward/general form)**: for `0 ≤ s` and
`0 ≤ t`,
`fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η = linEvol A s t + ∫ r in t..s, ...`. -/
theorem fderiv_nonlinFlow_eq_linEvol_add_intervalIntegral
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (η : E) :
    fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η =
      linEvol A s t + ∫ r in t..s,
        (linEvol A s r).comp
          ((fderiv ℝ (f r) (nonlinFlow A f r t η)).comp
            (fderiv ℝ (fun u ↦ nonlinFlow A f r t u) η)) := by
  have hsub : uIcc t s ⊆ Ici 0 := fun r hr ↦ by
    rcases mem_uIcc.mp hr with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ht.trans h1
    · exact hs.trans h1
  let Y : ℝ → E →L[ℝ] E := fun r ↦ fderiv ℝ (fun u ↦ nonlinFlow A f r t u) η
  have hderiv : ∀ r ∈ uIcc t s,
      HasDerivAt (fun σ ↦ (linEvol A s σ).comp (Y σ))
        ((linEvol A s r).comp ((fderiv ℝ (f r) (nonlinFlow A f r t η)).comp (Y r))) r :=
    fun r hr ↦ by
      have hr0 : 0 ≤ r := hsub hr
      have hd1 := hasDerivAt_linEvol_snd hA s hr0
      have hd2 := hasDerivAt_fderiv_nonlinFlow_fst hA hP1 hP3 hr0 t η
      refine ((ContinuousLinearMap.compL ℝ E E E).hasDerivAt_of_bilinear
        (fun _ ↦ hd1) (fun _ ↦ hd2)).congr_deriv ?_
      change (linEvol A s r).comp
            ((A r + fderiv ℝ (f r) (nonlinFlow A f r t η)).comp (Y r)) +
          (-((linEvol A s r).comp (A r))).comp (Y r) =
        (linEvol A s r).comp ((fderiv ℝ (f r) (nonlinFlow A f r t η)).comp (Y r))
      simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc, add_neg_cancel_comm]
  have hint : IntervalIntegrable
      (fun r ↦ (linEvol A s r).comp ((fderiv ℝ (f r) (nonlinFlow A f r t η)).comp (Y r)))
      volume t s := by
    have hcont_y : Continuous fun r ↦ nonlinFlow A f r t η :=
      continuous_nonlinFlow_fst hA hP3.continuousOn hP1.L_f_pos.le hP1.theta_nonneg
        (fun _ hr0 ↦ hP1.lip hr0) t η
    have hcont_df : ContinuousOn (fun r ↦ fderiv ℝ (f r) (nonlinFlow A f r t η)) (uIcc t s) :=
      (hP3.continuousOn_fderiv.comp (continuous_id.prodMk hcont_y).continuousOn
        fun r hr ↦ ⟨hr, mem_univ _⟩).mono hsub
    have hcont_Y : Continuous Y := continuous_fderiv_nonlinFlow_fst hA hP1 hP3 t η
    have hcont_evol : Continuous fun r ↦ linEvol A s r :=
      (continuous_linEvol hA).comp (continuous_const.prodMk continuous_id)
    have hcont_mid : ContinuousOn
        (fun r ↦ (fderiv ℝ (f r) (nonlinFlow A f r t η)).comp (Y r)) (uIcc t s) :=
      (ContinuousLinearMap.compL ℝ E E E).continuous₂.continuousOn.comp
        (hcont_df.prodMk hcont_Y.continuousOn) (fun _ _ ↦ mem_univ _)
    exact ((ContinuousLinearMap.compL ℝ E E E).continuous₂.continuousOn.comp
      (hcont_evol.continuousOn.prodMk hcont_mid) (fun _ _ ↦ mem_univ _)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hYt : Y t = ContinuousLinearMap.id ℝ E := by
    have hid : (fun u : E ↦ nonlinFlow A f t t u) = fun u ↦ u :=
      funext fun u ↦ nonlinFlow_self A f t u
    dsimp only [Y]
    rw [hid, fderiv_fun_id]
  rw [linEvol_diag hA s, ContinuousLinearMap.id_comp, hYt, ContinuousLinearMap.comp_id] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- **Variation of parameters for the flow derivative (backward form for `0 ≤ s ≤ t`)**:
`fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η = linEvol A s t - ∫ r in s..t, ...`. -/
theorem fderiv_nonlinFlow_eq_linEvol_sub_intervalIntegral
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (η : E) :
    fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η =
      linEvol A s t - ∫ r in s..t,
        (linEvol A s r).comp
          ((fderiv ℝ (f r) (nonlinFlow A f r t η)).comp
            (fderiv ℝ (fun u ↦ nonlinFlow A f r t u) η)) := by
  rw [fderiv_nonlinFlow_eq_linEvol_add_intervalIntegral hA hP1 hP3 hs (hs.trans hst) η,
    intervalIntegral.integral_symm, sub_eq_add_neg]

/-! ### 4. Exponential Bound on the Flow Derivative -/

/-- Differentiability-guarded exponential bound on `fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η`
for `s, t ≥ 0` under nonuniform bounded growth, `HasExpDecayLipOn`, and `HasContinuousStateFDeriv`
with `ε < θ`. -/
theorem differentiableAt_and_norm_fderiv_nonlinFlow_le
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {K₀ a ε L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f)
    (hεθ : ε < θ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (η : E) :
    DifferentiableAt ℝ (fun u ↦ nonlinFlow A f s t u) η ∧
      ‖fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η‖ ≤
        K₀ * Real.exp (a * |s - t| + ε * t) * Real.exp (L_f * K₀ / (θ - ε)) := by
  refine ⟨differentiable_nonlinFlow hA hP1 hP3 s t η, ?_⟩
  have hK0 : 0 ≤ K₀ := zero_le_one.trans hNUBG.K0_ge_one
  set C : ℝ := K₀ * Real.exp (a * |s - t| + ε * t) * Real.exp (L_f * K₀ / (θ - ε))
  have hC : 0 ≤ C := by positivity
  have hlip : LipschitzWith C.toNNReal (fun u ↦ nonlinFlow A f s t u) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal _ hC, dist_eq_norm, dist_eq_norm]
    have hbd := norm_nonlinFlow_sub_le hA hP3.continuousOn hNUBG hP1 hεθ hs ht u v
    refine hbd.trans_eq ?_
    rw [abs_sub_comm t s, mul_comm K₀ L_f]
    dsimp only [C]
    ring
  simpa only [Real.coe_toNNReal _ hC] using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := η) hlip

/-- Exponential operator-norm bound on `fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η` for
`s, t ≥ 0` under nonuniform bounded growth, `HasExpDecayLipOn`, and `HasContinuousStateFDeriv`
with `ε < θ`. -/
theorem norm_fderiv_nonlinFlow_le
    {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {K₀ a ε L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0))
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε)
    (hP1 : HasExpDecayLipOn f L_f θ)
    (hP3 : HasContinuousStateFDeriv f)
    (hεθ : ε < θ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (η : E) :
    ‖fderiv ℝ (fun u ↦ nonlinFlow A f s t u) η‖ ≤
      K₀ * Real.exp (a * |s - t| + ε * t) * Real.exp (L_f * K₀ / (θ - ε)) :=
  (differentiableAt_and_norm_fderiv_nonlinFlow_le hA hNUBG hP1 hP3 hεθ hs ht η).2

end Complete

end FlowSmoothness

end Papers.arxiv_2409_19197
