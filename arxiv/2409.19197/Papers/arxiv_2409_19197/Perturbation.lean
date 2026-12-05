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

public import Papers.arxiv_2409_19197.Dichotomy

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Perturbation Hypotheses, Flow Lipschitz Continuity, and Parameter Bounds

Half-line quasilinear perturbation conditions `(P1)`–`(P2)`, worked exponential perturbation
example, Grönwall Lipschitz dependence of `nonlinFlow` on initial conditions, parameter
compatibility remarks, and weighted Green-operator integral bounds on $[0, \infty)$ over an
arbitrary real Banach space `E`:

1. **Perturbation hypotheses `(P1)`–`(P2)` and worked example**: `HasExpDecayLipOn`,
   `HasExpGrowthBoundOn`, and `example_expPert_satisfies_P1_P2`.
2. **Nonlinear flow Lipschitz dependence (`Lemma 2`)**: `norm_nonlinFlow_sub_le`, establishing
   $\lVert y(s, t, \eta) - y(s, t, \eta') \rVert \le K_0 e^{a|t - s| + \varepsilon t}
   \lVert \eta - \eta' \rVert e^{K_0 L_f / (\theta - \varepsilon)}$ for all $s, t \ge 0$.
3. **Parameter compatibility remarks and weighted Green-kernel bounds**: `b_pos_of_cond1`,
   `delta_lt_growth_of_max_eq_mu`, `cond2_iff_theta_bounds`, `cond3_iff_mul_lt`,
   `weighted_integral_norm_greenOp_growth_le`, and `weighted_integral_norm_greenOp_lip_lt_one`.

## Main declarations

- `Papers.arxiv_2409_19197.HasExpDecayLipOn`, `Papers.arxiv_2409_19197.HasExpGrowthBoundOn`,
  `Papers.arxiv_2409_19197.example_expPert_satisfies_P1_P2`: perturbation conditions `(P1)`–`(P2)`
  and explicit exponential perturbation family.
- `Papers.arxiv_2409_19197.norm_nonlinFlow_sub_le`: Grönwall Lipschitz estimate on `nonlinFlow`
  with respect to initial state.
- `Papers.arxiv_2409_19197.b_pos_of_cond1`,
  `Papers.arxiv_2409_19197.delta_lt_growth_of_max_eq_mu`,
  `Papers.arxiv_2409_19197.cond2_iff_theta_bounds`,
  `Papers.arxiv_2409_19197.cond3_iff_mul_lt`,
  `Papers.arxiv_2409_19197.weighted_integral_norm_greenOp_growth_le`,
  `Papers.arxiv_2409_19197.weighted_integral_norm_greenOp_lip_lt_one`: parameter compatibility
  equivalences and weighted Green-operator integral bounds (`\eqref{Green1}`).

## Source correspondence

Corresponds to `arXiv:2409.19197` (`Version_2025_nuevo.tex`):
- Section 2.1 (`lines 427–444`): `HasExpDecayLipOn`, `HasExpGrowthBoundOn`,
  `example_expPert_satisfies_P1_P2`.
- Section 2.1 (`\label{continuidadCIy}`, `\eqref{ydiferencia1}`, `lines 448–498`):
  `norm_nonlinFlow_sub_le`.
- Section 2.2 (`lines 841–870`, `\eqref{Green1}`): `b_pos_of_cond1`,
  `delta_lt_growth_of_max_eq_mu`, `cond2_iff_theta_bounds`, `cond3_iff_mul_lt`,
  `weighted_integral_norm_greenOp_growth_le`, `weighted_integral_norm_greenOp_lip_lt_one`.

## Formalization Notes

1. **Example 1 (`lines 439–444`)**: The compiled display writes
   $f(t, x) = e^{-\theta t} f_0(t, x) + M_0 e^{\delta t}$ for $f_0 : \mathbb{R}_0^+ \times
   \mathbb{R}^n \to \mathbb{R}^n$ and scalar $M_0 > 0$, without specifying a vector direction in
   $\mathbb{R}^n$ or repeating $\theta \ge 0, \delta \ge 0$ from `(P1)`–`(P2)` (for $\theta < 0$,
   `(P1)` fails for all constants $(L_f, \theta')$; see
   `Papers.arxiv_2409_19197.example1_neg_theta_counterexample`). In
   `example_expPert_satisfies_P1_P2`, we multiply $M_0 e^{\delta t}$ by a constant vector
   $v_0 \in E$, assume $0 \le \theta$ and $0 \le \delta$, and use the strictly positive growth
   constant $\max(C_0, 0) + M_0 \lVert v_0 \rVert + 1 > 0$.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2409_19197

open Dynamics

/-! ### 1. Perturbation Properties `(P1)`–`(P2)` and Exponential Perturbation Family -/

section Perturbations

section Basic

variable {E : Type*} [NormedAddCommGroup E]

/-- Perturbation property `(P1)`: `f` is Lipschitz in `y` on `[0, ∞)` with exponentially
decaying rate `L_f * exp (-θ * t)` (`0 < L_f`, `0 ≤ θ`). -/
def HasExpDecayLipOn (f : ℝ → E → E) (L_f θ : ℝ) : Prop :=
  0 < L_f ∧ 0 ≤ θ ∧ ∀ t ≥ 0, ∀ y₁ y₂ : E, ‖f t y₁ - f t y₂‖ ≤ L_f * Real.exp (-θ * t) * ‖y₁ - y₂‖

lemma hasExpDecayLipOn_def (f : ℝ → E → E) (L_f θ : ℝ) :
    HasExpDecayLipOn f L_f θ =
      (0 < L_f ∧ 0 ≤ θ ∧
        ∀ t ≥ 0, ∀ y₁ y₂ : E, ‖f t y₁ - f t y₂‖ ≤ L_f * Real.exp (-θ * t) * ‖y₁ - y₂‖) := rfl

@[simp, grind =]
lemma hasExpDecayLipOn_iff {f : ℝ → E → E} {L_f θ : ℝ} :
    HasExpDecayLipOn f L_f θ ↔
      0 < L_f ∧ 0 ≤ θ ∧
        ∀ t ≥ 0, ∀ y₁ y₂ : E, ‖f t y₁ - f t y₂‖ ≤ L_f * Real.exp (-θ * t) * ‖y₁ - y₂‖ := Iff.rfl

lemma HasExpDecayLipOn.L_f_pos {f : ℝ → E → E} {L_f θ : ℝ} (h : HasExpDecayLipOn f L_f θ) :
    0 < L_f :=
  h.1

lemma HasExpDecayLipOn.theta_nonneg {f : ℝ → E → E} {L_f θ : ℝ} (h : HasExpDecayLipOn f L_f θ) :
    0 ≤ θ :=
  h.2.1

lemma HasExpDecayLipOn.lip {f : ℝ → E → E} {L_f θ : ℝ} (h : HasExpDecayLipOn f L_f θ)
    {t : ℝ} (ht : 0 ≤ t) (y₁ y₂ : E) :
    ‖f t y₁ - f t y₂‖ ≤ L_f * Real.exp (-θ * t) * ‖y₁ - y₂‖ :=
  h.2.2 t ht y₁ y₂

/-- Perturbation property `(P2)`: `‖f t y‖ ≤ M * exp (δ * t)` uniformly in `y : E` for
`t ≥ 0` (`0 < M`, `0 ≤ δ`). -/
def HasExpGrowthBoundOn (f : ℝ → E → E) (M δ : ℝ) : Prop :=
  0 < M ∧ 0 ≤ δ ∧ ∀ t ≥ 0, ∀ y : E, ‖f t y‖ ≤ M * Real.exp (δ * t)

lemma hasExpGrowthBoundOn_def (f : ℝ → E → E) (M δ : ℝ) :
    HasExpGrowthBoundOn f M δ =
      (0 < M ∧ 0 ≤ δ ∧ ∀ t ≥ 0, ∀ y : E, ‖f t y‖ ≤ M * Real.exp (δ * t)) := rfl

@[simp, grind =]
lemma hasExpGrowthBoundOn_iff {f : ℝ → E → E} {M δ : ℝ} :
    HasExpGrowthBoundOn f M δ ↔
      0 < M ∧ 0 ≤ δ ∧ ∀ t ≥ 0, ∀ y : E, ‖f t y‖ ≤ M * Real.exp (δ * t) := Iff.rfl

lemma HasExpGrowthBoundOn.M_pos {f : ℝ → E → E} {M δ : ℝ} (h : HasExpGrowthBoundOn f M δ) :
    0 < M :=
  h.1

lemma HasExpGrowthBoundOn.delta_nonneg {f : ℝ → E → E} {M δ : ℝ} (h : HasExpGrowthBoundOn f M δ) :
    0 ≤ δ :=
  h.2.1

lemma HasExpGrowthBoundOn.bound {f : ℝ → E → E} {M δ : ℝ} (h : HasExpGrowthBoundOn f M δ)
    {t : ℝ} (ht : 0 ≤ t) (y : E) : ‖f t y‖ ≤ M * Real.exp (δ * t) :=
  h.2.2 t ht y

end Basic

/-- Perturbation `f t x = exp (-θ * t) • f₀ t x + (M₀ * exp (δ * t)) • v₀` satisfies both
`HasExpDecayLipOn` and `HasExpGrowthBoundOn` when `0 ≤ θ`, `0 ≤ δ`, and `0 < M₀`. -/
theorem example_expPert_satisfies_P1_P2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : ℝ → E → E} {θ δ M₀ L_f0 C₀ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hM₀ : 0 < M₀)
    (hL : 0 < L_f0) (v₀ : E) (hf₀_bdd : ∀ t ≥ 0, ∀ x : E, ‖f₀ t x‖ ≤ C₀)
    (hf₀_lip : ∀ t ≥ 0, ∀ x₁ x₂ : E, ‖f₀ t x₁ - f₀ t x₂‖ ≤ L_f0 * ‖x₁ - x₂‖) :
    let f : ℝ → E → E := fun t x ↦ Real.exp (-θ * t) • f₀ t x + (M₀ * Real.exp (δ * t)) • v₀
    HasExpDecayLipOn f L_f0 θ ∧ HasExpGrowthBoundOn f (max C₀ 0 + M₀ * ‖v₀‖ + 1) δ := by
  intro f
  refine ⟨⟨hL, hθ, fun t ht y₁ y₂ ↦ ?_⟩, ⟨?_, hδ, fun t ht y ↦ ?_⟩⟩
  · have hsub : f t y₁ - f t y₂ = Real.exp (-θ * t) • (f₀ t y₁ - f₀ t y₂) := by
      simp only [f, add_sub_add_right_eq_sub, smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc Real.exp (-θ * t) * ‖f₀ t y₁ - f₀ t y₂‖
        ≤ Real.exp (-θ * t) * (L_f0 * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left (hf₀_lip t ht y₁ y₂) (Real.exp_nonneg _)
      _ = L_f0 * Real.exp (-θ * t) * ‖y₁ - y₂‖ := by ring
  · have h1 : 0 ≤ M₀ * ‖v₀‖ := mul_nonneg hM₀.le (norm_nonneg _)
    linarith [le_max_right C₀ 0]
  · have h_exp_le : Real.exp (-θ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) ht)
    have h_one_le : 1 ≤ Real.exp (δ * t) := Real.one_le_exp (mul_nonneg hδ ht)
    have h1 : ‖Real.exp (-θ * t) • f₀ t y‖ ≤ max C₀ 0 * Real.exp (δ * t) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-θ * t) * ‖f₀ t y‖
          ≤ 1 * max C₀ 0 :=
            mul_le_mul h_exp_le ((hf₀_bdd t ht y).trans (le_max_left C₀ 0)) (norm_nonneg _)
              zero_le_one
        _ = max C₀ 0 * 1 := mul_comm 1 _
        _ ≤ max C₀ 0 * Real.exp (δ * t) :=
            mul_le_mul_of_nonneg_left h_one_le (le_max_right C₀ 0)
    have h2 : ‖(M₀ * Real.exp (δ * t)) • v₀‖ = (M₀ * ‖v₀‖) * Real.exp (δ * t) := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hM₀.le (Real.exp_nonneg _))]
      ring
    calc ‖f t y‖
        ≤ ‖Real.exp (-θ * t) • f₀ t y‖ + ‖(M₀ * Real.exp (δ * t)) • v₀‖ := norm_add_le _ _
      _ ≤ max C₀ 0 * Real.exp (δ * t) + (M₀ * ‖v₀‖) * Real.exp (δ * t) := by
          rw [h2]; exact add_le_add h1 le_rfl
      _ ≤ max C₀ 0 * Real.exp (δ * t) + (M₀ * ‖v₀‖) * Real.exp (δ * t) + Real.exp (δ * t) :=
          le_add_of_nonneg_right (Real.exp_nonneg _)
      _ = (max C₀ 0 + M₀ * ‖v₀‖ + 1) * Real.exp (δ * t) := by ring

end Perturbations

/-! ### 2. Lipschitz Dependence of `nonlinFlow` on Initial Conditions -/

section FlowLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma intervalIntegral_exp_mul (c r a b : ℝ) (hr : r ≠ 0) :
    ∫ s in a..b, c * Real.exp (r * s) = (c / r) * (Real.exp (r * b) - Real.exp (r * a)) := by
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun u : ℝ ↦ (c / r) * Real.exp (r * u)) (c * Real.exp (r * s)) s :=
    fun s _ ↦ by
      have hl : HasDerivAt (fun u : ℝ ↦ r * u) r s := by
        simpa using (hasDerivAt_id s).const_mul r
      refine ((Real.hasDerivAt_exp _).comp s hl |>.const_mul (c / r)).congr_deriv ?_
      field_simp [hr]
  have hint : IntervalIntegrable (fun s ↦ c * Real.exp (r * s)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  simpa only [mul_sub] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private lemma intervalIntegral_exp_sub_le {a b c ε θ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hεθ : ε < θ) :
    ∫ u in a..b, c * Real.exp ((ε - θ) * u) ≤ c / (θ - ε) := by
  have hne : ε - θ ≠ 0 := sub_ne_zero.mpr hεθ.ne
  have hpos : 0 < θ - ε := sub_pos.mpr hεθ
  rw [intervalIntegral_exp_mul c (ε - θ) a b hne]
  have he1 : Real.exp ((ε - θ) * a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hεθ.le) ha)
  have he2 : 0 ≤ Real.exp ((ε - θ) * b) := (Real.exp_pos _).le
  have hsub_le : Real.exp ((ε - θ) * a) - Real.exp ((ε - θ) * b) ≤ 1 := by linarith
  calc (c / (ε - θ)) * (Real.exp ((ε - θ) * b) - Real.exp ((ε - θ) * a))
      = (c / (θ - ε)) * (Real.exp ((ε - θ) * a) - Real.exp ((ε - θ) * b)) := by
          rw [show ε - θ = -(θ - ε) by ring, div_neg]
          ring
    _ ≤ (c / (θ - ε)) * 1 := mul_le_mul_of_nonneg_left hsub_le (div_nonneg hc hpos.le)
    _ = c / (θ - ε) := mul_one _

private lemma intervalIntegrable_linEvol_f_nonlinFlow {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {L_f θ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ)) (hL : 0 ≤ L_f) (hθ : 0 ≤ θ)
    (hf_lip : ∀ r ≥ 0, ∀ y₁ y₂ : E, ‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖)
    {r t a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (η : E) :
    IntervalIntegrable (fun u ↦ linEvol A r u (f u (nonlinFlow A f u t η))) volume a b := by
  have hsub : uIcc a b ⊆ Ici 0 := by
    rw [uIcc_of_le hab]
    exact fun _ hx ↦ ha.trans hx.1
  have hy : Continuous fun u ↦ nonlinFlow A f u t η :=
    continuous_nonlinFlow_fst hA hf_cont hL hθ hf_lip t η
  have hf_on : ContinuousOn (fun u ↦ f u (nonlinFlow A f u t η)) (uIcc a b) :=
    (hf_cont.comp (continuous_id.prodMk hy).continuousOn fun u hu ↦ ⟨hu, mem_univ _⟩).mono hsub
  have hevol : Continuous fun u ↦ linEvol A r u :=
    (continuous_linEvol hA).comp (continuous_const.prodMk continuous_id)
  exact (hevol.continuousOn.clm_apply hf_on).intervalIntegrable

/-- Lipschitz dependence of `nonlinFlow A f s t η` on `η` under nonuniform bounded growth and
exponentially decaying Lipschitz perturbation `HasExpDecayLipOn` with `ε < θ`. -/
theorem norm_nonlinFlow_sub_le {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {K₀ a ε L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε) (hP1 : HasExpDecayLipOn f L_f θ)
    (hεθ : ε < θ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (η η' : E) :
    ‖nonlinFlow A f s t η - nonlinFlow A f s t η'‖ ≤
      K₀ * Real.exp (a * |t - s| + ε * t) * ‖η - η'‖ * Real.exp (K₀ * L_f / (θ - ε)) := by
  have hK0 : 0 ≤ K₀ := zero_le_one.trans hNUBG.K0_ge_one
  have hL0 : 0 ≤ L_f := hP1.L_f_pos.le
  have hθ0 : 0 ≤ θ := hP1.theta_nonneg
  have hlip_fn : ∀ r ≥ 0, ∀ z₁ z₂ : E, ‖f r z₁ - f r z₂‖ ≤ L_f * Real.exp (-θ * r) * ‖z₁ - z₂‖ :=
    fun _ hr ↦ hP1.lip hr
  let y₁ : ℝ → E := fun r ↦ nonlinFlow A f r t η
  let y₂ : ℝ → E := fun r ↦ nonlinFlow A f r t η'
  let k : ℝ → ℝ := fun u ↦ K₀ * L_f * Real.exp ((ε - θ) * u)
  have hy₁_cont : Continuous y₁ :=
    continuous_nonlinFlow_fst hA hf_cont hL0 hθ0 hlip_fn t η
  have hy₂_cont : Continuous y₂ :=
    continuous_nonlinFlow_fst hA hf_cont hL0 hθ0 hlip_fn t η'
  have hk_cont : Continuous k := by fun_prop
  have hk_nn : ∀ u : ℝ, 0 ≤ k u := fun u ↦ mul_nonneg (mul_nonneg hK0 hL0) (Real.exp_nonneg _)
  rcases le_total s t with hst | hts
  · let φ : ℝ → ℝ := fun r ↦ Real.exp (a * r) * ‖y₁ r - y₂ r‖
    let c : ℝ := K₀ * Real.exp ((a + ε) * t) * ‖η - η'‖
    have hφ_cont : ContinuousOn φ (Icc s t) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hy₁_cont.sub hy₂_cont).norm).continuousOn
    have hφ_le : ∀ r ∈ Icc s t, φ r ≤ c + ∫ u in r..t, k u * φ u := fun r ⟨hsr, hrt⟩ ↦ by
      have hr0 : 0 ≤ r := hs.trans hsr
      have hi1 := intervalIntegrable_linEvol_f_nonlinFlow hA hf_cont hL0 hθ0 hlip_fn hr0 hrt η
        (r := r) (t := t)
      have hi2 := intervalIntegrable_linEvol_f_nonlinFlow hA hf_cont hL0 hθ0 hlip_fn hr0 hrt η'
        (r := r) (t := t)
      have hdiff : y₁ r - y₂ r = linEvol A r t (η - η') -
          ∫ u in r..t, linEvol A r u (f u (y₁ u) - f u (y₂ u)) := by
        dsimp only [y₁, y₂]
        rw [nonlinFlow_eq_linEvol_sub_intervalIntegral hA hf_cont hL0 hθ0 hlip_fn hr0 hrt η,
          nonlinFlow_eq_linEvol_sub_intervalIntegral hA hf_cont hL0 hθ0 hlip_fn hr0 hrt η',
          sub_sub_sub_comm, ← map_sub, ← intervalIntegral.integral_sub hi1 hi2]
        congr 1
        exact intervalIntegral.integral_congr fun u _ ↦ (map_sub _ _ _).symm
      have hlin : ‖linEvol A r t (η - η')‖ ≤ K₀ * Real.exp (a * (t - r) + ε * t) * ‖η - η'‖ := by
        have hb := hNUBG.bound hr0 ht
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrt)] at hb
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      have hint_cont : Continuous fun u ↦ k u * φ u :=
        hk_cont.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hy₁_cont.sub hy₂_cont).norm)
      have hint_le : ‖∫ u in r..t, linEvol A r u (f u (y₁ u) - f u (y₂ u))‖ ≤
          Real.exp (-a * r) * ∫ u in r..t, k u * φ u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.norm_integral_le_of_norm_le hrt ?_
          ((hint_cont.const_mul (Real.exp (-a * r))).intervalIntegrable r t)
        refine Eventually.of_forall fun u ⟨hru, hut⟩ ↦ ?_
        have hu0 : 0 ≤ u := hr0.trans hru.le
        have hb := hNUBG.bound hr0 hu0
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hru.le)] at hb
        have hlip := hP1.lip hu0 (y₁ u) (y₂ u)
        calc ‖linEvol A r u (f u (y₁ u) - f u (y₂ u))‖
            ≤ ‖linEvol A r u‖ * ‖f u (y₁ u) - f u (y₂ u)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K₀ * Real.exp (a * (u - r) + ε * u)) *
                (L_f * Real.exp (-θ * u) * ‖y₁ u - y₂ u‖) :=
              mul_le_mul hb hlip (norm_nonneg _) (mul_nonneg hK0 (Real.exp_nonneg _))
          _ = Real.exp (-a * r) * (k u * φ u) := by
              dsimp only [k, φ]
              calc (K₀ * Real.exp (a * (u - r) + ε * u)) *
                    (L_f * Real.exp (-θ * u) * ‖y₁ u - y₂ u‖)
                  = K₀ * L_f * (Real.exp (a * (u - r) + ε * u) * Real.exp (-θ * u)) *
                      ‖y₁ u - y₂ u‖ := by ring
                _ = K₀ * L_f * (Real.exp (-a * r) * Real.exp ((ε - θ) * u) * Real.exp (a * u)) *
                      ‖y₁ u - y₂ u‖ := by
                    rw [← Real.exp_add,
                      show a * (u - r) + ε * u + -θ * u = -a * r + ((ε - θ) * u + a * u) by ring,
                      Real.exp_add, Real.exp_add]
                    ring
                _ = Real.exp (-a * r) *
                      (K₀ * L_f * Real.exp ((ε - θ) * u) * (Real.exp (a * u) * ‖y₁ u - y₂ u‖)) := by
                    ring
      have hnorm_y : ‖y₁ r - y₂ r‖ ≤ K₀ * Real.exp (a * (t - r) + ε * t) * ‖η - η'‖ +
          Real.exp (-a * r) * ∫ u in r..t, k u * φ u := by
        calc ‖y₁ r - y₂ r‖
            = ‖linEvol A r t (η - η') -
                ∫ u in r..t, linEvol A r u (f u (y₁ u) - f u (y₂ u))‖ := by rw [hdiff]
          _ ≤ ‖linEvol A r t (η - η')‖ +
                ‖∫ u in r..t, linEvol A r u (f u (y₁ u) - f u (y₂ u))‖ := norm_sub_le _ _
          _ ≤ K₀ * Real.exp (a * (t - r) + ε * t) * ‖η - η'‖ +
                Real.exp (-a * r) * ∫ u in r..t, k u * φ u := add_le_add hlin hint_le
      have hmul := mul_le_mul_of_nonneg_left hnorm_y (Real.exp_nonneg (a * r))
      dsimp only [φ] at hmul ⊢
      refine hmul.trans_eq ?_
      calc Real.exp (a * r) * (K₀ * Real.exp (a * (t - r) + ε * t) * ‖η - η'‖ +
            Real.exp (-a * r) * ∫ u in r..t, k u * (Real.exp (a * u) * ‖y₁ u - y₂ u‖))
          = K₀ * (Real.exp (a * r) * Real.exp (a * (t - r) + ε * t)) * ‖η - η'‖ +
              (Real.exp (a * r) * Real.exp (-a * r)) *
                ∫ u in r..t, k u * (Real.exp (a * u) * ‖y₁ u - y₂ u‖) := by ring
        _ = c + ∫ u in r..t, k u * (Real.exp (a * u) * ‖y₁ u - y₂ u‖) := by
            dsimp only [c]
            rw [← Real.exp_add, ← Real.exp_add,
              show a * r + (a * (t - r) + ε * t) = (a + ε) * t by ring,
              show a * r + -a * r = 0 by ring, Real.exp_zero, one_mul]
    have hgr := le_mul_exp_integral_of_le_add_integral_right hst hφ_cont hk_cont.continuousOn
      (fun u _ ↦ hk_nn u) hφ_le s ⟨le_rfl, hst⟩
    have hint_k : ∫ u in s..t, k u ≤ K₀ * L_f / (θ - ε) :=
      intervalIntegral_exp_sub_le hs (mul_nonneg hK0 hL0) hεθ
    have hmul := mul_le_mul_of_nonneg_left hgr (Real.exp_nonneg (-a * s))
    rw [← mul_assoc (Real.exp (-a * s)), ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, one_mul] at hmul
    refine hmul.trans ?_
    have hexp_int : Real.exp (∫ u in s..t, k u) ≤ Real.exp (K₀ * L_f / (θ - ε)) :=
      Real.exp_le_exp.mpr hint_k
    have hc_nn : 0 ≤ Real.exp (-a * s) * c := by
      dsimp only [c]
      positivity
    calc Real.exp (-(a * s)) * (c * Real.exp (∫ u in s..t, k u))
        = (Real.exp (-a * s) * c) * Real.exp (∫ u in s..t, k u) := by rw [neg_mul]; ring
      _ ≤ (Real.exp (-a * s) * c) * Real.exp (K₀ * L_f / (θ - ε)) :=
          mul_le_mul_of_nonneg_left hexp_int hc_nn
      _ = K₀ * (Real.exp ((a + ε) * t) * Real.exp (-a * s)) * ‖η - η'‖ *
            Real.exp (K₀ * L_f / (θ - ε)) := by
          dsimp only [c]; ring
      _ = K₀ * Real.exp (a * |t - s| + ε * t) * ‖η - η'‖ * Real.exp (K₀ * L_f / (θ - ε)) := by
          rw [← Real.exp_add, abs_of_nonneg (sub_nonneg.mpr hst),
            show (a + ε) * t + -a * s = a * (t - s) + ε * t by ring]
  · let φ : ℝ → ℝ := fun r ↦ Real.exp (-a * r) * ‖y₁ r - y₂ r‖
    let c : ℝ := K₀ * Real.exp ((-a + ε) * t) * ‖η - η'‖
    have hφ_cont : ContinuousOn φ (Icc t s) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hy₁_cont.sub hy₂_cont).norm).continuousOn
    have hφ_le : ∀ r ∈ Icc t s, φ r ≤ c + ∫ u in t..r, k u * φ u := fun r ⟨htr, hrs⟩ ↦ by
      have hi1 := intervalIntegrable_linEvol_f_nonlinFlow hA hf_cont hL0 hθ0 hlip_fn ht htr η
        (r := r) (t := t)
      have hi2 := intervalIntegrable_linEvol_f_nonlinFlow hA hf_cont hL0 hθ0 hlip_fn ht htr η'
        (r := r) (t := t)
      have hr0 : 0 ≤ r := ht.trans htr
      have hdiff : y₁ r - y₂ r = linEvol A r t (η - η') +
          ∫ u in t..r, linEvol A r u (f u (y₁ u) - f u (y₂ u)) := by
        dsimp only [y₁, y₂]
        rw [nonlinFlow_eq_linEvol_add_intervalIntegral hA hf_cont hL0 hθ0 hlip_fn hr0 ht η,
          nonlinFlow_eq_linEvol_add_intervalIntegral hA hf_cont hL0 hθ0 hlip_fn hr0 ht η',
          add_sub_add_comm, ← map_sub, ← intervalIntegral.integral_sub hi1 hi2]
        congr 1
        exact intervalIntegral.integral_congr fun u _ ↦ (map_sub _ _ _).symm
      have hlin : ‖linEvol A r t (η - η')‖ ≤ K₀ * Real.exp (a * (r - t) + ε * t) * ‖η - η'‖ := by
        have hb := hNUBG.bound hr0 ht
        rw [abs_of_nonneg (sub_nonneg.mpr htr)] at hb
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      have hint_cont : Continuous fun u ↦ k u * φ u :=
        hk_cont.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hy₁_cont.sub hy₂_cont).norm)
      have hint_le : ‖∫ u in t..r, linEvol A r u (f u (y₁ u) - f u (y₂ u))‖ ≤
          Real.exp (a * r) * ∫ u in t..r, k u * φ u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.norm_integral_le_of_norm_le htr ?_
          ((hint_cont.const_mul (Real.exp (a * r))).intervalIntegrable t r)
        refine Eventually.of_forall fun u ⟨htu, hur⟩ ↦ ?_
        have hu0 : 0 ≤ u := ht.trans htu.le
        have hb := hNUBG.bound hr0 hu0
        rw [abs_of_nonneg (sub_nonneg.mpr hur)] at hb
        have hlip := hP1.lip hu0 (y₁ u) (y₂ u)
        calc ‖linEvol A r u (f u (y₁ u) - f u (y₂ u))‖
            ≤ ‖linEvol A r u‖ * ‖f u (y₁ u) - f u (y₂ u)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K₀ * Real.exp (a * (r - u) + ε * u)) *
                (L_f * Real.exp (-θ * u) * ‖y₁ u - y₂ u‖) :=
              mul_le_mul hb hlip (norm_nonneg _) (mul_nonneg hK0 (Real.exp_nonneg _))
          _ = Real.exp (a * r) * (k u * φ u) := by
              dsimp only [k, φ]
              calc (K₀ * Real.exp (a * (r - u) + ε * u)) *
                    (L_f * Real.exp (-θ * u) * ‖y₁ u - y₂ u‖)
                  = K₀ * L_f * (Real.exp (a * (r - u) + ε * u) * Real.exp (-θ * u)) *
                      ‖y₁ u - y₂ u‖ := by ring
                _ = K₀ * L_f * (Real.exp (a * r) * Real.exp ((ε - θ) * u) * Real.exp (-a * u)) *
                      ‖y₁ u - y₂ u‖ := by
                    rw [← Real.exp_add,
                      show a * (r - u) + ε * u + -θ * u = a * r + ((ε - θ) * u + -a * u) by ring,
                      Real.exp_add, Real.exp_add]
                    ring
                _ = Real.exp (a * r) * (K₀ * L_f * Real.exp ((ε - θ) * u) *
                      (Real.exp (-a * u) * ‖y₁ u - y₂ u‖)) := by ring
      have hnorm_y : ‖y₁ r - y₂ r‖ ≤ K₀ * Real.exp (a * (r - t) + ε * t) * ‖η - η'‖ +
          Real.exp (a * r) * ∫ u in t..r, k u * φ u := by
        calc ‖y₁ r - y₂ r‖
            = ‖linEvol A r t (η - η') +
                ∫ u in t..r, linEvol A r u (f u (y₁ u) - f u (y₂ u))‖ := by rw [hdiff]
          _ ≤ ‖linEvol A r t (η - η')‖ +
                ‖∫ u in t..r, linEvol A r u (f u (y₁ u) - f u (y₂ u))‖ := norm_add_le _ _
          _ ≤ K₀ * Real.exp (a * (r - t) + ε * t) * ‖η - η'‖ +
                Real.exp (a * r) * ∫ u in t..r, k u * φ u := add_le_add hlin hint_le
      have hmul := mul_le_mul_of_nonneg_left hnorm_y (Real.exp_nonneg (-a * r))
      dsimp only [φ] at hmul ⊢
      refine hmul.trans_eq ?_
      calc Real.exp (-a * r) * (K₀ * Real.exp (a * (r - t) + ε * t) * ‖η - η'‖ +
            Real.exp (a * r) * ∫ u in t..r, k u * (Real.exp (-a * u) * ‖y₁ u - y₂ u‖))
          = K₀ * (Real.exp (-a * r) * Real.exp (a * (r - t) + ε * t)) * ‖η - η'‖ +
              (Real.exp (-a * r) * Real.exp (a * r)) *
                ∫ u in t..r, k u * (Real.exp (-a * u) * ‖y₁ u - y₂ u‖) := by ring
        _ = c + ∫ u in t..r, k u * (Real.exp (-a * u) * ‖y₁ u - y₂ u‖) := by
            dsimp only [c]
            rw [← Real.exp_add, ← Real.exp_add,
              show -a * r + (a * (r - t) + ε * t) = (-a + ε) * t by ring,
              show -a * r + a * r = 0 by ring, Real.exp_zero, one_mul]
    have hgr := le_mul_exp_integral_of_le_add_integral hts hφ_cont hk_cont.continuousOn
      (fun u _ ↦ hk_nn u) hφ_le s ⟨hts, le_rfl⟩
    have hint_k : ∫ u in t..s, k u ≤ K₀ * L_f / (θ - ε) :=
      intervalIntegral_exp_sub_le ht (mul_nonneg hK0 hL0) hεθ
    have hmul := mul_le_mul_of_nonneg_left hgr (Real.exp_nonneg (a * s))
    rw [← mul_assoc (Real.exp (a * s)), ← Real.exp_add, neg_mul, add_neg_cancel,
      Real.exp_zero, one_mul] at hmul
    refine hmul.trans ?_
    have hexp_int : Real.exp (∫ u in t..s, k u) ≤ Real.exp (K₀ * L_f / (θ - ε)) :=
      Real.exp_le_exp.mpr hint_k
    have hc_nn : 0 ≤ Real.exp (a * s) * c := by
      dsimp only [c]
      positivity
    calc Real.exp (a * s) * (c * Real.exp (∫ u in t..s, k u))
        = (Real.exp (a * s) * c) * Real.exp (∫ u in t..s, k u) := by ring
      _ ≤ (Real.exp (a * s) * c) * Real.exp (K₀ * L_f / (θ - ε)) :=
          mul_le_mul_of_nonneg_left hexp_int hc_nn
      _ = K₀ * (Real.exp ((-a + ε) * t) * Real.exp (a * s)) * ‖η - η'‖ *
            Real.exp (K₀ * L_f / (θ - ε)) := by
          dsimp only [c]; ring
      _ = K₀ * Real.exp (a * |t - s| + ε * t) * ‖η - η'‖ * Real.exp (K₀ * L_f / (θ - ε)) := by
          rw [← Real.exp_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts),
            show (-a + ε) * t + a * s = a * (s - t) + ε * t by ring]

end FlowLipschitz

/-! ### 3. Parameter Compatibility Remarks and Weighted Green-Operator Bounds -/

section ParameterRemarks

/-- Positivity `0 < b` derived from `0 ≤ μ`, `0 ≤ δ`, and `δ + μ < min b α`. -/
theorem b_pos_of_cond1 {b α μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (hcond : δ + μ < min b α) :
    0 < b := by
  linarith [(lt_min_iff.mp hcond).1]

/-- If `max μ ε = μ`, then dichotomy, bounded growth, and `δ + μ < min b α` imply `δ < a`. -/
theorem delta_lt_growth_of_max_eq_mu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0))
    {K α μ K₀ a ε b δ : ℝ} (hNUED : HasNonuniformExpDichotomyHalfLine A K α μ)
    (hNUBG : HasNonuniformBoundedGrowthHalfLine A K₀ a ε) (hmax : max μ ε = μ)
    (hcond1 : δ + μ < min b α) :
    δ < a := by
  have hrate := growth_add_max_ge_dichotomyRate hA hNUED hNUBG
  rw [hmax] at hrate
  linarith [(lt_min_iff.mp hcond1).2]

/-- Equivalence between the four second-condition inequalities and the two-sided interval for `θ`
above `max (μ + b - α) ε`. -/
theorem cond2_iff_theta_bounds {α μ θ b ε : ℝ} :
    (μ ≤ θ ∧ ε < θ ∧ 0 < α + μ - θ + b ∧ 0 < α - μ + θ - b) ↔
      (μ ≤ θ ∧ max (μ + b - α) ε < θ ∧ θ < μ + b + α) := by
  rw [max_lt_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, ⟨by linarith, h2⟩, by linarith⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨h1, h3, by linarith, by linarith⟩

/-- Equivalence between the contraction condition and the cleared-denominator inequality
`2 * α * K * L_f < (α + μ - θ + b) * (α - μ + θ - b)` when both denominators are positive. -/
theorem cond3_iff_mul_lt {α μ θ b K L_f : ℝ} (h1 : 0 < α + μ - θ + b)
    (h2 : 0 < α - μ + θ - b) :
    (K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1 ↔
      2 * α * K * L_f < (α + μ - θ + b) * (α - μ + θ - b)) := by
  rw [div_add_div _ _ h1.ne' h2.ne', div_lt_one (mul_pos h1 h2)]
  have heq : K * L_f * (α - μ + θ - b) + (α + μ - θ + b) * (K * L_f) = 2 * α * K * L_f := by
    ring
  rw [heq]

/-- Weighted half-line Green-operator growth integral bound (`\eqref{Green1}`, left): under
`HasNonuniformExpDichotomyWith A P K α μ` with `0 ≤ δ`, `δ + μ < α`, and `δ + μ ≤ b`, for every
`t ≥ 0` and `M ≥ 0`, `s ↦ ‖greenOp A P t s‖ * Real.exp (δ * s)` is integrable on `(0, ∞)` and
`e^{-bt} ∫_{0}^{∞} ‖G(t, s)‖ M e^{δ s} ds ≤ K M / (α + δ + μ) + K M / (α - (δ + μ))`. -/
theorem weighted_integral_norm_greenOp_growth_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A P : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0))
    {K α μ M δ b t : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b) (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ ‖greenOp A P t s‖ * Real.exp (δ * s)) (Ioi 0) volume ∧
      Real.exp (-b * t) * ∫ s in Ioi 0, ‖greenOp A P t s‖ * (M * Real.exp (δ * s)) ≤
        K * M / (α + δ + μ) + K * M / (α - (δ + μ)) := by
  have hint := hd.integrableOn_norm_greenOp_mul_exp hA hδμα ht
  refine ⟨hint, ?_⟩
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  have hpos : 0 < α + μ + δ := by linarith [hd.alpha_pos, hd.mu_nonneg]
  have hpos_sub : 0 < α - (δ + μ) := sub_pos.mpr hδμα
  have hfun : (fun s ↦ ‖greenOp A P t s‖ * (M * Real.exp (δ * s))) =
      fun s ↦ M * (‖greenOp A P t s‖ * Real.exp (δ * s)) :=
    funext fun _ ↦ mul_left_comm _ _ _
  rw [hfun, integral_const_mul]
  have hbd := mul_le_mul_of_nonneg_left
    (hd.integral_norm_greenOp_mul_exp_le hA hpos hδμα ht) hM
  have hexp_le : Real.exp ((μ + δ - b) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have hC_nn : 0 ≤ K * M / (α + δ + μ) + K * M / (α - (δ + μ)) := by
    have hpos' : 0 < α + δ + μ := by linarith
    positivity
  calc Real.exp (-b * t) * (M * ∫ s in Ioi 0, ‖greenOp A P t s‖ * Real.exp (δ * s))
      ≤ Real.exp (-b * t) *
          (M * ((K / (α + μ + δ) + K / (α - (δ + μ))) * Real.exp ((μ + δ) * t))) :=
        mul_le_mul_of_nonneg_left hbd (Real.exp_nonneg _)
    _ = (K * M / (α + δ + μ) + K * M / (α - (δ + μ))) * Real.exp ((μ + δ - b) * t) := by
        rw [show α + μ + δ = α + δ + μ by ring]
        calc Real.exp (-b * t) *
              (M * ((K / (α + δ + μ) + K / (α - (δ + μ))) * Real.exp ((μ + δ) * t)))
            = (K * M / (α + δ + μ) + K * M / (α - (δ + μ))) *
                (Real.exp (-b * t) * Real.exp ((μ + δ) * t)) := by ring
          _ = (K * M / (α + δ + μ) + K * M / (α - (δ + μ))) * Real.exp ((μ + δ - b) * t) := by
              rw [← Real.exp_add, show -b * t + (μ + δ) * t = (μ + δ - b) * t by ring]
    _ ≤ (K * M / (α + δ + μ) + K * M / (α - (δ + μ))) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hC_nn
    _ = K * M / (α + δ + μ) + K * M / (α - (δ + μ)) := mul_one _

/-- Weighted half-line Green-operator contraction integral bound (`\eqref{Green1}`, right): under
`HasNonuniformExpDichotomyWith A P K α μ` and `\eqref{conditions2}`–`\eqref{conditions3}`, for
every `t ≥ 0` with `0 ≤ L_f`, `s ↦ ‖greenOp A P t s‖ * (L_f * e^{-θ s} * e^{b s})` is integrable
on `(0, ∞)` and `e^{-bt} ∫_{0}^{∞} ‖G(t, s)‖ (L_f e^{-θ s} e^{b s}) ds < 1`. -/
theorem weighted_integral_norm_greenOp_lip_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A P : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0))
    {K α μ L_f θ b t : ℝ} (hd : HasNonuniformExpDichotomyWith A P K α μ)
    (hL : 0 ≤ L_f) (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b)
    (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1) (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ ‖greenOp A P t s‖ * (L_f * Real.exp (-θ * s) * Real.exp (b * s)))
        (Ioi 0) volume ∧
      Real.exp (-b * t) *
        ∫ s in Ioi 0, ‖greenOp A P t s‖ * (L_f * Real.exp (-θ * s) * Real.exp (b * s)) < 1 := by
  have hγ : (b - θ) + μ < α := by linarith
  have hpos : 0 < α + μ + (b - θ) := by linarith
  have hfun : (fun s ↦ ‖greenOp A P t s‖ * (L_f * Real.exp (-θ * s) * Real.exp (b * s))) =
      fun s ↦ L_f * (‖greenOp A P t s‖ * Real.exp ((b - θ) * s)) := by
    ext s
    rw [mul_assoc L_f, ← Real.exp_add, show -θ * s + b * s = (b - θ) * s by ring]
    ring
  have hint_raw := hd.integrableOn_norm_greenOp_mul_exp hA hγ ht
  refine ⟨hfun ▸ hint_raw.const_mul L_f, ?_⟩
  rw [hfun, integral_const_mul]
  have hK0 : 0 ≤ K := zero_le_one.trans hd.K_ge_one
  have hbd := mul_le_mul_of_nonneg_left
    (hd.integral_norm_greenOp_mul_exp_le hA hpos hγ ht) hL
  have hexp_le : Real.exp ((μ - θ) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hμθ) ht)
  have hq_nn : 0 ≤ K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) := by positivity
  calc Real.exp (-b * t) * (L_f * ∫ s in Ioi 0, ‖greenOp A P t s‖ * Real.exp ((b - θ) * s))
      ≤ Real.exp (-b * t) *
          (L_f * ((K / (α + μ + (b - θ)) + K / (α - ((b - θ) + μ))) *
            Real.exp ((μ + (b - θ)) * t))) :=
        mul_le_mul_of_nonneg_left hbd (Real.exp_nonneg _)
    _ = (K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b)) * Real.exp ((μ - θ) * t) := by
        rw [show α + μ + (b - θ) = α + μ - θ + b by ring,
          show α - ((b - θ) + μ) = α - μ + θ - b by ring]
        calc Real.exp (-b * t) *
              (L_f * ((K / (α + μ - θ + b) + K / (α - μ + θ - b)) *
                Real.exp ((μ + (b - θ)) * t)))
            = (K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b)) *
                (Real.exp (-b * t) * Real.exp ((μ + (b - θ)) * t)) := by ring
          _ = (K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b)) *
                Real.exp ((μ - θ) * t) := by
              rw [← Real.exp_add, show -b * t + (μ + (b - θ)) * t = (μ - θ) * t by ring]
    _ ≤ (K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b)) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hq_nn
    _ = K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) := mul_one _
    _ < 1 := hq

end ParameterRemarks

end Papers.arxiv_2409_19197
