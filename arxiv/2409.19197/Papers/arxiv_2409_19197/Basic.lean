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

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator

/-!
# Foundations for Nonautonomous Linearization on the Half-Line

Foundational analytic and functional-analytic infrastructure for nonautonomous differential
equations on $[0, \infty)$ over an arbitrary real Banach space `E`:

1. **Variable-kernel integral Grönwall inequalities**: forward and backward integral Grönwall
   estimates on compact intervals $[a, b]$ with continuous nonnegative kernel $k \ge 0$.
2. **Clamped half-line linear propagators and nonlinear flows**: extension of a continuous linear
   family $A : [0, \infty) \to \mathcal{L}(E)$ and a nonlinear perturbation
   $f : [0, \infty) \times E \to E$ to $\mathbb{R}$ via `max t 0`, Dyson-series evolution
   operator `linEvol`, global Picard flow `nonlinFlow`, uniqueness on $[0, \infty)$,
   groupoid/inverse laws, and forward/backward variation-of-parameters integral identities.
3. **Half-line exponentially weighted Banach space**: the predicate `MemExpWeightedHalf` and
   bundled Banach space `ExpWeightedHalfLine b E` of continuous functions on $[0, \infty)$ with
   finite weighted norm $|\phi|_{\mathcal{A}} = \sup_{t \ge 0} e^{-bt} \|\phi(t)\|$.

## Main declarations

- `Papers.arxiv_2409_19197.le_mul_exp_integral_of_le_add_integral`,
  `Papers.arxiv_2409_19197.le_mul_exp_integral_of_le_add_integral_right`: forward and backward
  variable-kernel integral Grönwall estimates on $[a, b]$.
- `Papers.arxiv_2409_19197.clampA`, `Papers.arxiv_2409_19197.linEvol`,
  `Papers.arxiv_2409_19197.isLinearODEEvol_linEvol`, `Papers.arxiv_2409_19197.linEvol_diag`,
  `Papers.arxiv_2409_19197.linEvol_comp`, `Papers.arxiv_2409_19197.linEvol_comp_apply`,
  `Papers.arxiv_2409_19197.linEvol_comp_symm`,
  `Papers.arxiv_2409_19197.linEvol_comp_symm_apply`,
  `Papers.arxiv_2409_19197.hasDerivAt_linEvol_fst`,
  `Papers.arxiv_2409_19197.hasDerivAt_linEvol_snd`,
  `Papers.arxiv_2409_19197.continuous_linEvol`,
  `Papers.arxiv_2409_19197.linEvol_hasDerivAt_apply`: clamped half-line linear propagator for
  $\dot{x} = A(t) x$.
- `Papers.arxiv_2409_19197.odeField`, `Papers.arxiv_2409_19197.nonlinFlow`,
  `Papers.arxiv_2409_19197.nonlinFlow_self`,
  `Papers.arxiv_2409_19197.continuous_uncurry_odeField`,
  `Papers.arxiv_2409_19197.odeField_lipschitzOn_Icc`,
  `Papers.arxiv_2409_19197.nonlinFlow_eq_nonautFlow`,
  `Papers.arxiv_2409_19197.continuous_nonlinFlow_fst`,
  `Papers.arxiv_2409_19197.continuousOn_nonlinFlow`,
  `Papers.arxiv_2409_19197.hasDerivAt_nonlinFlow`,
  `Papers.arxiv_2409_19197.eq_nonlinFlow_of_hasDerivWithinAt_Ici`,
  `Papers.arxiv_2409_19197.nonlinFlow_comp`, `Papers.arxiv_2409_19197.nonlinFlow_inv`,
  `Papers.arxiv_2409_19197.nonlinFlow_eq_linEvol_add_intervalIntegral`,
  `Papers.arxiv_2409_19197.nonlinFlow_eq_linEvol_sub_intervalIntegral`: global nonlinear flow for
  $\dot{y} = A(t) y + f(t, y)$ and variation-of-parameters formulas.
- `Papers.arxiv_2409_19197.MemExpWeightedHalf`,
  `Papers.arxiv_2409_19197.ExpWeightedHalfLine`,
  `Papers.arxiv_2409_19197.ExpWeightedHalfLine.toBCFEquiv`,
  `Papers.arxiv_2409_19197.ExpWeightedHalfLine.eval`,
  `Papers.arxiv_2409_19197.ExpWeightedHalfLine.mkOfBound`,
  `Papers.arxiv_2409_19197.ExpWeightedHalfLine.norm_def`,
  `Papers.arxiv_2409_19197.ExpWeightedHalfLine.norm_le`,
  `Papers.arxiv_2409_19197.ExpWeightedHalfLine.dist_le`:
  half-line exponentially weighted Banach space $(\mathcal{A}, |\cdot|_{\mathcal{A}})$.

## Source correspondence

Corresponds to foundational infrastructure for `arXiv:2409.19197`
(`Version_2025_nuevo.tex`):
- Section 1 (`\label{lin1}`, `lines 71–83`): `clampA`, `linEvol`, `odeField`,
  `nonlinFlow`.
- Section 2 (`\label{ysolucion}`, `lines 448–498`;
  `\label{estimacionderivaY}`, `lines 1346–1367`): variable-kernel Grönwall estimates
  (`le_mul_exp_integral_of_le_add_integral`, `le_mul_exp_integral_of_le_add_integral_right`),
  variation-of-parameters formulas (`nonlinFlow_eq_linEvol_add_intervalIntegral`,
  `nonlinFlow_eq_linEvol_sub_intervalIntegral`), and flow properties.
- Section 2.2 (`lines 773–781`): half-line exponentially weighted Banach space
  $(\mathcal{A}, |\cdot|_{\mathcal{A}})$ (`MemExpWeightedHalf`, `ExpWeightedHalfLine`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction Topology

namespace Papers.arxiv_2409_19197

open Dynamics

/-! ### 1. Variable-Kernel Integral Grönwall Estimates -/

section Gronwall

/-- **Forward variable-kernel integral Grönwall estimate** on `[a, b]`: if `φ` and `k` are
continuous on `[a, b]`, `0 ≤ k t` for all `t ∈ [a, b]`, and `φ t ≤ c + ∫ s in a..t, k s * φ s`
for all `t ∈ [a, b]`, then `φ t ≤ c * Real.exp (∫ s in a..t, k s)` for all `t ∈ [a, b]`. -/
theorem le_mul_exp_integral_of_le_add_integral {φ k : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hk_nn : ∀ t ∈ Icc a b, 0 ≤ k t)
    (hφ_le : ∀ t ∈ Icc a b, φ t ≤ c + ∫ s in a..t, k s * φ s) :
    ∀ t ∈ Icc a b, φ t ≤ c * Real.exp (∫ s in a..t, k s) := by
  let k_ext : ℝ → ℝ := fun r ↦ k (projIcc a b hab r)
  let φ_ext : ℝ → ℝ := fun r ↦ φ (projIcc a b hab r)
  have hk_ext : Continuous k_ext :=
    hk.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun r ↦ (projIcc a b hab r).2
  have hφ_ext : Continuous φ_ext :=
    hφ.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun r ↦ (projIcc a b hab r).2
  let K_ext : ℝ → ℝ := fun t ↦ ∫ s in a..t, k_ext s
  let G_ext : ℝ → ℝ := fun t ↦ c + ∫ s in a..t, k_ext s * φ_ext s
  let F : ℝ → ℝ := fun t ↦ G_ext t * Real.exp (-K_ext t)
  have hK_deriv : ∀ t : ℝ, HasDerivAt K_ext (k_ext t) t := fun t ↦
    (hk_ext.integral_hasStrictDerivAt a t).hasDerivAt
  have hG_deriv : ∀ t : ℝ, HasDerivAt G_ext (k_ext t * φ_ext t) t := fun t ↦
    ((hk_ext.mul hφ_ext).integral_hasStrictDerivAt a t).hasDerivAt.const_add c
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F (k_ext t * (φ_ext t - G_ext t) * Real.exp (-K_ext t)) t := fun t ↦ by
    refine ((hG_deriv t).mul (hK_deriv t).neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hF_cont : ContinuousOn F (Icc a b) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hF_deriv t).continuousAt).continuousOn
  have hF_anti : AntitoneOn F (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hF_cont
      (fun t _ ↦ (hF_deriv t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hGt_eq : G_ext t = c + ∫ s in a..t, k s * φ s := by
      simp only [G_ext]
      congr 1
      exact intervalIntegral.integral_congr fun s hs ↦ by
        simp only [k_ext, φ_ext, projIcc_of_mem hab (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht_icc hs)]
    have hle_t : φ_ext t ≤ G_ext t := by
      simpa only [φ_ext, projIcc_of_mem hab ht_icc, hGt_eq] using hφ_le t ht_icc
    have hk_t : 0 ≤ k_ext t := by
      simpa only [k_ext, projIcc_of_mem hab ht_icc] using hk_nn t ht_icc
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hk_t (sub_nonpos.mpr hle_t)) (Real.exp_nonneg _)
  intro t ht
  have hFt : F t ≤ F a := hF_anti ⟨le_rfl, hab⟩ ht ht.1
  have hFa : F a = c := by simp [F, G_ext, K_ext]
  rw [hFa] at hFt
  have hGt_le : G_ext t ≤ c * Real.exp (K_ext t) := by
    have hmul := mul_le_mul_of_nonneg_right hFt (Real.exp_nonneg (K_ext t))
    dsimp only [F] at hmul
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  have hGt_eq : G_ext t = c + ∫ s in a..t, k s * φ s := by
    simp only [G_ext]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      simp only [k_ext, φ_ext, projIcc_of_mem hab (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht hs)]
  have hKt_eq : K_ext t = ∫ s in a..t, k s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      simp only [k_ext, projIcc_of_mem hab (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht hs)]
  rw [hGt_eq, hKt_eq] at hGt_le
  exact (hφ_le t ht).trans hGt_le

/-- **Backward variable-kernel integral Grönwall estimate** on `[a, b]`: if `φ` and `k` are
continuous on `[a, b]`, `0 ≤ k t` for all `t ∈ [a, b]`, and `φ t ≤ c + ∫ s in t..b, k s * φ s`
for all `t ∈ [a, b]`, then `φ t ≤ c * Real.exp (∫ s in t..b, k s)` for all `t ∈ [a, b]`. -/
theorem le_mul_exp_integral_of_le_add_integral_right {φ k : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hk_nn : ∀ t ∈ Icc a b, 0 ≤ k t)
    (hφ_le : ∀ t ∈ Icc a b, φ t ≤ c + ∫ s in t..b, k s * φ s) :
    ∀ t ∈ Icc a b, φ t ≤ c * Real.exp (∫ s in t..b, k s) := by
  have hmap : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hres := le_mul_exp_integral_of_le_add_integral (φ := fun s ↦ φ (-s)) (k := fun s ↦ k (-s))
    (neg_le_neg hab) (hφ.comp continuous_neg.continuousOn hmap)
    (hk.comp continuous_neg.continuousOn hmap) (fun s hs ↦ hk_nn (-s) (hmap hs))
    (fun s hs ↦ by
      have hint : (∫ r in (-b)..s, k (-r) * φ (-r)) = ∫ r in (-s)..b, k r * φ r := by
        simpa only [neg_neg] using
          intervalIntegral.integral_comp_neg (fun r ↦ k r * φ r) (a := -b) (b := s)
      rw [hint]
      exact hφ_le (-s) (hmap hs))
  intro t ht
  have hnt : -t ∈ Icc (-b) (-a) := ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  have hint_k : (∫ r in (-b)..(-t), k (-r)) = ∫ r in t..b, k r := by
    simpa only [neg_neg] using intervalIntegral.integral_comp_neg k (a := -b) (b := -t)
  simpa only [neg_neg, hint_k] using hres (-t) hnt

end Gronwall

/-! ### 2. Clamped Half-Line Linear Propagator and Nonlinear Flow -/

section HalfLineODEBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Clamp a half-line linear generator `A : ℝ → E →L[ℝ] E` to `ℝ` by evaluating at `max t 0`. -/
noncomputable def clampA (A : ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E := A (max t 0)

/-- Definitional expansion of `clampA`. -/
lemma clampA_def (A : ℝ → E →L[ℝ] E) (t : ℝ) : clampA A t = A (max t 0) := rfl

/-- On `[0, ∞)`, `clampA A t` coincides with `A t`. -/
@[simp, grind =]
lemma clampA_of_nonneg (A : ℝ → E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) : clampA A t = A t := by
  rw [clampA_def, max_eq_left ht]

/-- Pointwise application of `clampA`. -/
@[simp, grind =]
lemma clampA_apply (A : ℝ → E →L[ℝ] E) (t : ℝ) (x : E) : clampA A t x = A (max t 0) x := rfl

/-- Continuity of `clampA A` on `ℝ` from continuity of `A` on `[0, ∞)`. -/
theorem continuous_clampA {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) :
    Continuous (clampA A) :=
  hA.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0

/-- Canonical half-line linear ODE evolution operator `Φ(t, s)` of `x' = A(t) x`, defined on all
of `ℝ × ℝ` as `Dynamics.linearODEEvol (clampA A) t s`. -/
noncomputable def linEvol (A : ℝ → E →L[ℝ] E) (t s : ℝ) : E →L[ℝ] E :=
  linearODEEvol (clampA A) t s

/-- Definitional expansion of `linEvol`. -/
lemma linEvol_def (A : ℝ → E →L[ℝ] E) (t s : ℝ) :
    linEvol A t s = linearODEEvol (clampA A) t s := rfl

/-- Pointwise evaluation of `linEvol`. -/
lemma linEvol_apply (A : ℝ → E →L[ℝ] E) (t s : ℝ) (x : E) :
    linEvol A t s x = linearODEEvol (clampA A) t s x := rfl

/-- Clamped vector field `τ, y ↦ clampA A τ y + f (max τ 0) y` on `ℝ × E` extending
`y' = A(t) y + f(t, y)` from `[0, ∞)` to `ℝ`. -/
noncomputable def odeField (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (τ : ℝ) (y : E) : E :=
  clampA A τ y + f (max τ 0) y

/-- Definitional expansion of `odeField`. -/
lemma odeField_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (τ : ℝ) (y : E) :
    odeField A f τ y = clampA A τ y + f (max τ 0) y := rfl

/-- Pointwise evaluation of `odeField`. -/
@[simp, grind =]
lemma odeField_apply (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (τ : ℝ) (y : E) :
    odeField A f τ y = A (max τ 0) y + f (max τ 0) y := rfl

/-- On `[0, ∞)`, `odeField A f τ y` equals `A τ y + f τ y`. -/
lemma odeField_of_nonneg (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) {τ : ℝ} (hτ : 0 ≤ τ) (y : E) :
    odeField A f τ y = A τ y + f τ y := by
  simp only [odeField_apply, max_eq_left hτ]

/-- Joint continuity of `uncurry (odeField A f)` on `ℝ × E` when `A` is continuous on `[0, ∞)`
and `uncurry f` is continuous on `[0, ∞) × E`. -/
theorem continuous_uncurry_odeField {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hA : ContinuousOn A (Ici 0)) (hf : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ)) :
    Continuous (uncurry (odeField A f)) := by
  have h1 : Continuous fun p : ℝ × E ↦ clampA A p.1 p.2 :=
    ((continuous_clampA hA).comp continuous_fst).clm_apply continuous_snd
  have h2 : Continuous fun p : ℝ × E ↦ f (max p.1 0) p.2 :=
    hf.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
      fun p ↦ ⟨le_max_right p.1 0, mem_univ p.2⟩
  exact h1.add h2

/-- On any compact interval `[a, b]`, `odeField A f` is uniformly Lipschitz in the state variable
whenever `A` is continuous on `[0, ∞)` and `f` satisfies the exponential Lipschitz estimate
`‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖` for `r ≥ 0` with `0 ≤ L_f` and `0 ≤ θ`. -/
theorem odeField_lipschitzOn_Icc {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hL : 0 ≤ L_f) (hθ : 0 ≤ θ)
    (hf_lip : ∀ r ≥ 0, ∀ y₁ y₂ : E, ‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖)
    (a b : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Icc a b, ∀ y₁ y₂ : E,
      ‖odeField A f r y₁ - odeField A f r y₂‖ ≤ K * ‖y₁ - y₂‖ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_clampA hA).continuousOn
  refine ⟨max M 0 + L_f, add_nonneg (le_max_right M 0) hL, fun r hr y₁ y₂ ↦ ?_⟩
  have hr0 : 0 ≤ max r 0 := le_max_right r 0
  have hA_bd : ‖clampA A r (y₁ - y₂)‖ ≤ max M 0 * ‖y₁ - y₂‖ :=
    ((clampA A r).le_opNorm (y₁ - y₂)).trans
      (mul_le_mul_of_nonneg_right ((hM r hr).trans (le_max_left M 0)) (norm_nonneg _))
  have hexp_le : Real.exp (-θ * max r 0) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) hr0)
  have hf_bd : ‖f (max r 0) y₁ - f (max r 0) y₂‖ ≤ L_f * ‖y₁ - y₂‖ := by
    refine (hf_lip (max r 0) hr0 y₁ y₂).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hL hexp_le) (norm_nonneg _)
  have hdiff : odeField A f r y₁ - odeField A f r y₂ =
      clampA A r (y₁ - y₂) + (f (max r 0) y₁ - f (max r 0) y₂) := by
    simp only [odeField_def, clampA_apply, map_sub]
    abel
  rw [hdiff]
  calc ‖clampA A r (y₁ - y₂) + (f (max r 0) y₁ - f (max r 0) y₂)‖
      ≤ ‖clampA A r (y₁ - y₂)‖ + ‖f (max r 0) y₁ - f (max r 0) y₂‖ := norm_add_le _ _
    _ ≤ max M 0 * ‖y₁ - y₂‖ + L_f * ‖y₁ - y₂‖ := add_le_add hA_bd hf_bd
    _ = (max M 0 + L_f) * ‖y₁ - y₂‖ := (add_mul _ _ _).symm

/-- Global solution `y(t, τ, η)` of the clamped nonautonomous ODE `y' = A(t) y + f(t, y)` passing
through `η` at time `τ`, defined via `ODE.nonautFlowGlobal (odeField A f) τ η t`. -/
noncomputable def nonlinFlow (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (t τ : ℝ) (η : E) : E :=
  ODE.nonautFlowGlobal (odeField A f) τ η t

/-- Definitional expansion of `nonlinFlow`. -/
lemma nonlinFlow_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (t τ : ℝ) (η : E) :
    nonlinFlow A f t τ η = ODE.nonautFlowGlobal (odeField A f) τ η t := rfl

/-- Initial condition `y(τ, τ, η) = η` for `nonlinFlow`. -/
@[simp, grind =]
lemma nonlinFlow_self (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (τ : ℝ) (η : E) :
    nonlinFlow A f τ τ η = η :=
  ODE.nonautFlowGlobal_init (odeField A f) τ η

end HalfLineODEBasic

section HalfLineODEComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `linEvol A` is a linear ODE propagator for `clampA A`. -/
theorem isLinearODEEvol_linEvol {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) :
    IsLinearODEEvol (clampA A) (linEvol A) :=
  isLinearODEEvol_linearODEEvol (continuous_clampA hA)

/-- Diagonal identity `linEvol A t t = Id`. -/
@[simp, grind =]
lemma linEvol_diag {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) (t : ℝ) :
    linEvol A t t = ContinuousLinearMap.id ℝ E :=
  (isLinearODEEvol_linEvol hA).diag t

/-- Cocycle law `(linEvol A t s).comp (linEvol A s r) = linEvol A t r`. -/
theorem linEvol_comp {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) (t s r : ℝ) :
    (linEvol A t s).comp (linEvol A s r) = linEvol A t r :=
  (isLinearODEEvol_linEvol hA).comp (continuous_clampA hA) t s r

/-- Pointwise cocycle law `linEvol A t s (linEvol A s r x) = linEvol A t r x`. -/
lemma linEvol_comp_apply {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) (t s r : ℝ) (x : E) :
    linEvol A t s (linEvol A s r x) = linEvol A t r x :=
  (isLinearODEEvol_linEvol hA).comp_apply (continuous_clampA hA) t s r x

/-- Invertibility `(linEvol A t s).comp (linEvol A s t) = Id`. -/
theorem linEvol_comp_symm {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) (t s : ℝ) :
    (linEvol A t s).comp (linEvol A s t) = ContinuousLinearMap.id ℝ E :=
  (isLinearODEEvol_linEvol hA).comp_symm (continuous_clampA hA) t s

/-- Pointwise invertibility `linEvol A t s (linEvol A s t x) = x`. -/
lemma linEvol_comp_symm_apply {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) (t s : ℝ)
    (x : E) :
    linEvol A t s (linEvol A s t x) = x :=
  (isLinearODEEvol_linEvol hA).comp_symm_apply (continuous_clampA hA) t s x

/-- First-variable derivative `∂_t linEvol A t s = (A t).comp (linEvol A t s)` for `0 ≤ t`. -/
theorem hasDerivAt_linEvol_fst {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    HasDerivAt (fun τ ↦ linEvol A τ s) ((A t).comp (linEvol A t s)) t := by
  simpa only [clampA_of_nonneg _ ht] using (isLinearODEEvol_linEvol hA).hasDerivAt_fst t s

/-- Second-variable derivative `∂_s linEvol A t s = -((linEvol A t s).comp (A s))` for `0 ≤ s`. -/
theorem hasDerivAt_linEvol_snd {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0))
    (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun σ ↦ linEvol A t σ) (-((linEvol A t s).comp (A s))) s := by
  simpa only [clampA_of_nonneg _ hs] using
    (isLinearODEEvol_linEvol hA).hasDerivAt_snd (continuous_clampA hA) t s

/-- Joint continuity of `(t, s) ↦ linEvol A t s` on `ℝ × ℝ`. -/
theorem continuous_linEvol {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0)) :
    Continuous (fun p : ℝ × ℝ ↦ linEvol A p.1 p.2) := by
  have h1 : Continuous fun t : ℝ ↦ linEvol A t 0 :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((isLinearODEEvol_linEvol hA).hasDerivAt_fst t 0).continuousAt
  have h2 : Continuous fun s : ℝ ↦ linEvol A 0 s :=
    continuous_iff_continuousAt.mpr fun s ↦
      ((isLinearODEEvol_linEvol hA).hasDerivAt_snd (continuous_clampA hA) 0 s).continuousAt
  have heq : (fun p : ℝ × ℝ ↦ linEvol A p.1 p.2) =
      fun p ↦ (linEvol A p.1 0).comp (linEvol A 0 p.2) :=
    funext fun p ↦ (linEvol_comp hA p.1 0 p.2).symm
  rw [heq]
  exact (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
    ((h1.comp continuous_fst).prodMk (h2.comp continuous_snd))

/-- Pointwise first-variable derivative `∂_t (linEvol A t s x) = A t (linEvol A t s x)` for
`0 ≤ t`. -/
theorem linEvol_hasDerivAt_apply {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (x : E) :
    HasDerivAt (fun τ ↦ linEvol A τ s x) (A t (linEvol A t s x)) t := by
  simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
    (hasDerivAt_linEvol_fst hA ht s).clm_apply (hasDerivAt_const t x)

/-- Agreement of `nonlinFlow` with `ODE.nonautFlow (odeField A f)` on any compact interval `[a, b]`
containing `τ` and `t`. -/
theorem nonlinFlow_eq_nonautFlow {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ a b τ t : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hL : 0 ≤ L_f) (hθ : 0 ≤ θ)
    (hf_lip : ∀ r ≥ 0, ∀ y₁ y₂ : E, ‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖)
    (hτ : τ ∈ Icc a b) (ht : t ∈ Icc a b) (η : E) :
    nonlinFlow A f t τ η = ODE.nonautFlow (odeField A f) a b τ η t := by
  obtain ⟨K, -, hK⟩ := odeField_lipschitzOn_Icc hA hL hθ hf_lip a b
  exact ODE.nonautFlowGlobal_eq_nonautFlow hτ ht
    (continuous_uncurry_odeField hA hf_cont).continuousOn hK η

private lemma hasDerivAt_nonlinFlow_clamped {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hL : 0 ≤ L_f) (hθ : 0 ≤ θ)
    (hf_lip : ∀ r ≥ 0, ∀ y₁ y₂ : E, ‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖)
    (τ : ℝ) (η : E) (t : ℝ) :
    HasDerivAt (fun s ↦ nonlinFlow A f s τ η) (odeField A f t (nonlinFlow A f t τ η)) t := by
  let a := min τ t - 1
  let b := max τ t + 1
  have hτ : τ ∈ Icc a b := ⟨by linarith [min_le_left τ t], by linarith [le_max_left τ t]⟩
  have ht : t ∈ Ioo a b := ⟨by linarith [min_le_right τ t], by linarith [le_max_right τ t]⟩
  obtain ⟨K, -, hK⟩ := odeField_lipschitzOn_Icc hA hL hθ hf_lip a b
  have hcont : ContinuousOn (uncurry (odeField A f)) (Icc a b ×ˢ univ) :=
    (continuous_uncurry_odeField hA hf_cont).continuousOn
  rw [nonlinFlow_eq_nonautFlow hA hf_cont hL hθ hf_lip hτ (Ioo_subset_Icc_self ht) η]
  refine (ODE.hasDerivAt_nonautFlow hτ hcont hK η ht).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact nonlinFlow_eq_nonautFlow hA hf_cont hL hθ hf_lip hτ hs η

/-- Global continuity of `t ↦ nonlinFlow A f t τ η` on `ℝ`. -/
theorem continuous_nonlinFlow_fst {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hL : 0 ≤ L_f) (hθ : 0 ≤ θ)
    (hf_lip : ∀ r ≥ 0, ∀ y₁ y₂ : E, ‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖)
    (τ : ℝ) (η : E) :
    Continuous (fun t ↦ nonlinFlow A f t τ η) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_nonlinFlow_clamped hA hf_cont hL hθ hf_lip τ η t).continuousAt

/-- Half-line continuity of `t ↦ nonlinFlow A f t τ η` on `[0, ∞)`. -/
theorem continuousOn_nonlinFlow {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hL : 0 ≤ L_f) (hθ : 0 ≤ θ)
    (hf_lip : ∀ r ≥ 0, ∀ y₁ y₂ : E, ‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖)
    (τ : ℝ) (η : E) :
    ContinuousOn (fun t ↦ nonlinFlow A f t τ η) (Ici 0) :=
  (continuous_nonlinFlow_fst hA hf_cont hL hθ hf_lip τ η).continuousOn

/-- Derivative of `s ↦ nonlinFlow A f s τ η` at any `t ≥ 0`:
`HasDerivAt (fun s ↦ nonlinFlow A f s τ η) (A t (y t) + f t (y t)) t`, where
`y s = nonlinFlow A f s τ η`. -/
theorem hasDerivAt_nonlinFlow {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hL : 0 ≤ L_f) (hθ : 0 ≤ θ)
    (hf_lip : ∀ r ≥ 0, ∀ y₁ y₂ : E, ‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖)
    (τ : ℝ) (η : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ nonlinFlow A f s τ η)
      (A t (nonlinFlow A f t τ η) + f t (nonlinFlow A f t τ η)) t := by
  simpa only [odeField_of_nonneg _ _ ht] using
    hasDerivAt_nonlinFlow_clamped hA hf_cont hL hθ hf_lip τ η t

/-- Half-line uniqueness: any continuous curve `γ` on `[0, ∞)` with `γ τ = η` (`0 ≤ τ`) solving
`HasDerivWithinAt γ (A t (γ t) + f t (γ t)) (Ici 0) t` for all `t ∈ [0, ∞)` agrees with
`nonlinFlow A f t τ η` on `[0, ∞)`. -/
theorem eq_nonlinFlow_of_hasDerivWithinAt_Ici {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ τ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hL : 0 ≤ L_f) (hθ : 0 ≤ θ)
    (hf_lip : ∀ r ≥ 0, ∀ y₁ y₂ : E, ‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖)
    (hτ : 0 ≤ τ) {η : E} {γ : ℝ → E} (hγ_cont : ContinuousOn γ (Ici 0)) (hγ_init : γ τ = η)
    (hγ_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt γ (A t (γ t) + f t (γ t)) (Ici 0) t) :
    ∀ t ∈ Ici 0, γ t = nonlinFlow A f t τ η := by
  intro t ht
  let b := max τ t
  have hsub : Icc 0 b ⊆ Ici 0 := Icc_subset_Ici_self
  have hτb : τ ∈ Icc 0 b := ⟨hτ, le_max_left τ t⟩
  have htb : t ∈ Icc 0 b := ⟨ht, le_max_right τ t⟩
  obtain ⟨K, -, hK⟩ := odeField_lipschitzOn_Icc hA hL hθ hf_lip 0 b
  have hcont : ContinuousOn (uncurry (odeField A f)) (Icc 0 b ×ˢ univ) :=
    (continuous_uncurry_odeField hA hf_cont).continuousOn
  have huniq := ODE.eq_nonautFlow_of_hasDerivWithinAt hτb hcont hK (hγ_cont.mono hsub) hγ_init
    (fun s hs ↦ by
      have hs0 : 0 ≤ s := hs.1
      simpa only [odeField_of_nonneg _ _ hs0] using (hγ_deriv s hs0).mono hsub) htb
  exact huniq.trans (nonlinFlow_eq_nonautFlow hA hf_cont hL hθ hf_lip hτb htb η).symm

/-- Cocycle (groupoid) law `nonlinFlow A f t r (nonlinFlow A f r τ η) = nonlinFlow A f t τ η`. -/
theorem nonlinFlow_comp {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hL : 0 ≤ L_f) (hθ : 0 ≤ θ)
    (hf_lip : ∀ r ≥ 0, ∀ y₁ y₂ : E, ‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖)
    (t r τ : ℝ) (η : E) :
    nonlinFlow A f t r (nonlinFlow A f r τ η) = nonlinFlow A f t τ η := by
  let a := min (min t r) τ
  let b := max (max t r) τ
  have ht : t ∈ Icc a b := ⟨le_trans (min_le_left _ _) (min_le_left t r),
    le_trans (le_max_left t r) (le_max_left _ _)⟩
  have hr : r ∈ Icc a b := ⟨le_trans (min_le_left _ _) (min_le_right t r),
    le_trans (le_max_right t r) (le_max_left _ _)⟩
  have hτ : τ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨K, -, hK⟩ := odeField_lipschitzOn_Icc hA hL hθ hf_lip a b
  have hcont : ContinuousOn (uncurry (odeField A f)) (Icc a b ×ˢ univ) :=
    (continuous_uncurry_odeField hA hf_cont).continuousOn
  rw [nonlinFlow_eq_nonautFlow hA hf_cont hL hθ hf_lip hτ hr η,
    nonlinFlow_eq_nonautFlow hA hf_cont hL hθ hf_lip hr ht _,
    ODE.nonautFlow_comp hτ hr ht hcont hK η,
    ← nonlinFlow_eq_nonautFlow hA hf_cont hL hθ hf_lip hτ ht η]

/-- Inverse flow law `nonlinFlow A f τ t (nonlinFlow A f t τ η) = η`. -/
theorem nonlinFlow_inv {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hL : 0 ≤ L_f) (hθ : 0 ≤ θ)
    (hf_lip : ∀ r ≥ 0, ∀ y₁ y₂ : E, ‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖)
    (t τ : ℝ) (η : E) :
    nonlinFlow A f τ t (nonlinFlow A f t τ η) = η := by
  rw [nonlinFlow_comp hA hf_cont hL hθ hf_lip τ t τ η, nonlinFlow_self]

/-- **Variation of parameters (general half-line form)**: for `0 ≤ s` and `0 ≤ τ`,
`nonlinFlow A f s τ η = linEvol A s τ η + ∫ r in τ..s, ...`. -/
theorem nonlinFlow_eq_linEvol_add_intervalIntegral {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {L_f θ s τ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ)) (hL : 0 ≤ L_f) (hθ : 0 ≤ θ)
    (hf_lip : ∀ r ≥ 0, ∀ y₁ y₂ : E, ‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖)
    (hs : 0 ≤ s) (hτ : 0 ≤ τ) (η : E) :
    nonlinFlow A f s τ η =
      linEvol A s τ η + ∫ r in τ..s, linEvol A s r (f r (nonlinFlow A f r τ η)) := by
  have hsub : uIcc τ s ⊆ Ici 0 := fun r hr ↦ by
    rcases mem_uIcc.mp hr with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hτ.trans h1
    · exact hs.trans h1
  have hderiv : ∀ r ∈ uIcc τ s,
      HasDerivAt (fun σ ↦ linEvol A s σ (nonlinFlow A f σ τ η))
        (linEvol A s r (f r (nonlinFlow A f r τ η))) r := fun r hr ↦ by
    have hr0 : 0 ≤ r := hsub hr
    have hd1 := hasDerivAt_linEvol_snd hA s hr0
    have hd2 := hasDerivAt_nonlinFlow hA hf_cont hL hθ hf_lip τ η hr0
    refine (hd1.clm_apply hd2).congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.comp_apply, map_add,
      neg_add_cancel_left]
  have hint :
      IntervalIntegrable (fun r ↦ linEvol A s r (f r (nonlinFlow A f r τ η))) volume τ s := by
    have hcont_y : Continuous fun r ↦ nonlinFlow A f r τ η :=
      continuous_nonlinFlow_fst hA hf_cont hL hθ hf_lip τ η
    have hcont_f : ContinuousOn (fun r ↦ f r (nonlinFlow A f r τ η)) (uIcc τ s) :=
      (hf_cont.comp (continuous_id.prodMk hcont_y).continuousOn
        fun r hr ↦ ⟨hr, mem_univ _⟩).mono hsub
    have hcont_evol : Continuous fun r ↦ linEvol A s r :=
      (continuous_linEvol hA).comp (continuous_const.prodMk continuous_id)
    exact (hcont_evol.continuousOn.clm_apply hcont_f).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [linEvol_diag hA s, ContinuousLinearMap.id_apply, nonlinFlow_self] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- **Variation of parameters (backward form for `0 ≤ s ≤ τ`)**:
`nonlinFlow A f s τ η = linEvol A s τ η - ∫ r in s..τ, ...`. -/
theorem nonlinFlow_eq_linEvol_sub_intervalIntegral {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {L_f θ s τ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ)) (hL : 0 ≤ L_f) (hθ : 0 ≤ θ)
    (hf_lip : ∀ r ≥ 0, ∀ y₁ y₂ : E, ‖f r y₁ - f r y₂‖ ≤ L_f * Real.exp (-θ * r) * ‖y₁ - y₂‖)
    (hs : 0 ≤ s) (hsτ : s ≤ τ) (η : E) :
    nonlinFlow A f s τ η =
      linEvol A s τ η - ∫ r in s..τ, linEvol A s r (f r (nonlinFlow A f r τ η)) := by
  rw [nonlinFlow_eq_linEvol_add_intervalIntegral hA hf_cont hL hθ hf_lip hs (hs.trans hsτ) η,
    intervalIntegral.integral_symm, sub_eq_add_neg]

end HalfLineODEComplete

/-! ### 3. Half-Line Exponentially Weighted Banach Space `(𝒜, |·|_𝒜)` -/

section MemExpWeightedHalf

variable {E : Type*} [NormedAddCommGroup E]

/-- Predicate that `φ : ℝ → E` is continuous on `[0, ∞)` and satisfies
`sup_{t ≥ 0} e^{-bt} ‖φ t‖ < ∞`. -/
def MemExpWeightedHalf (b : ℝ) (φ : ℝ → E) : Prop :=
  ContinuousOn φ (Ici (0 : ℝ)) ∧ ∃ C : ℝ, ∀ t ≥ 0, Real.exp (-b * t) * ‖φ t‖ ≤ C

/-- Definitional expansion of `MemExpWeightedHalf`. -/
lemma memExpWeightedHalf_def (b : ℝ) (φ : ℝ → E) :
    MemExpWeightedHalf b φ =
      (ContinuousOn φ (Ici (0 : ℝ)) ∧ ∃ C : ℝ, ∀ t ≥ 0, Real.exp (-b * t) * ‖φ t‖ ≤ C) := rfl

/-- Characterization of `MemExpWeightedHalf`. -/
@[simp, grind =]
lemma memExpWeightedHalf_iff {b : ℝ} {φ : ℝ → E} :
    MemExpWeightedHalf b φ ↔
      ContinuousOn φ (Ici (0 : ℝ)) ∧ ∃ C : ℝ, ∀ t ≥ 0, Real.exp (-b * t) * ‖φ t‖ ≤ C :=
  Iff.rfl

/-- Continuity on `[0, ∞)` extracted from `MemExpWeightedHalf`. -/
theorem MemExpWeightedHalf.continuousOn {b : ℝ} {φ : ℝ → E} (hφ : MemExpWeightedHalf b φ) :
    ContinuousOn φ (Ici (0 : ℝ)) :=
  hφ.1

/-- The zero function belongs to `MemExpWeightedHalf b` for every rate `b : ℝ`. -/
theorem MemExpWeightedHalf.zero (b : ℝ) : MemExpWeightedHalf b (0 : ℝ → E) :=
  ⟨continuousOn_const, 0, fun _ _ ↦ by simp⟩

/-- Pointwise sums preserve `MemExpWeightedHalf b`. -/
theorem MemExpWeightedHalf.add {b : ℝ} {φ₁ φ₂ : ℝ → E}
    (h₁ : MemExpWeightedHalf b φ₁) (h₂ : MemExpWeightedHalf b φ₂) :
    MemExpWeightedHalf b (φ₁ + φ₂) := by
  obtain ⟨C₁, hC₁⟩ := h₁.2
  obtain ⟨C₂, hC₂⟩ := h₂.2
  refine ⟨h₁.1.add h₂.1, C₁ + C₂, fun t ht ↦ ?_⟩
  calc Real.exp (-b * t) * ‖(φ₁ + φ₂) t‖
      ≤ Real.exp (-b * t) * (‖φ₁ t‖ + ‖φ₂ t‖) := by gcongr; exact norm_add_le _ _
    _ = Real.exp (-b * t) * ‖φ₁ t‖ + Real.exp (-b * t) * ‖φ₂ t‖ := mul_add _ _ _
    _ ≤ C₁ + C₂ := add_le_add (hC₁ t ht) (hC₂ t ht)

/-- Pointwise negation preserves `MemExpWeightedHalf b`. -/
theorem MemExpWeightedHalf.neg {b : ℝ} {φ : ℝ → E} (h : MemExpWeightedHalf b φ) :
    MemExpWeightedHalf b (-φ) :=
  let ⟨C, hC⟩ := h.2
  ⟨h.1.neg, C, fun t ht ↦ by simpa using hC t ht⟩

/-- Pointwise differences preserve `MemExpWeightedHalf b`. -/
theorem MemExpWeightedHalf.sub {b : ℝ} {φ₁ φ₂ : ℝ → E}
    (h₁ : MemExpWeightedHalf b φ₁) (h₂ : MemExpWeightedHalf b φ₂) :
    MemExpWeightedHalf b (φ₁ - φ₂) :=
  sub_eq_add_neg φ₁ φ₂ ▸ h₁.add h₂.neg

/-- Real scalar multiplication preserves `MemExpWeightedHalf b`. -/
theorem MemExpWeightedHalf.smul [NormedSpace ℝ E] {b : ℝ} (c : ℝ) {φ : ℝ → E}
    (h : MemExpWeightedHalf b φ) : MemExpWeightedHalf b (c • φ) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨continuousOn_const.smul h.1, ‖c‖ * C, fun t ht ↦ ?_⟩
  calc Real.exp (-b * t) * ‖(c • φ) t‖
      = ‖c‖ * (Real.exp (-b * t) * ‖φ t‖) := by rw [Pi.smul_apply, norm_smul]; ring
    _ ≤ ‖c‖ * C := by gcongr; exact hC t ht

/-- Rate monotonicity for `MemExpWeightedHalf`: increasing `b₁` to `b₂ ≥ b₁` preserves
exponentially weighted membership on `[0, ∞)`. -/
theorem MemExpWeightedHalf.mono {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) {φ : ℝ → E}
    (hφ : MemExpWeightedHalf b₁ φ) : MemExpWeightedHalf b₂ φ := by
  obtain ⟨C, hC⟩ := hφ.2
  refine ⟨hφ.1, C, fun t ht ↦ ?_⟩
  have hexp : Real.exp (-b₂ * t) ≤ Real.exp (-b₁ * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb) ht)
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans (hC t ht)

end MemExpWeightedHalf

/-- Half-line exponentially weighted Banach space `(𝒜, |·|_𝒜)` of continuous functions
`φ : [0, ∞) → E` with finite weighted norm `sup_{t ≥ 0} e^{-bt} ‖φ(t)‖`, represented via the
exponentially rescaled bounded continuous function `t ↦ e^{-bt} • φ(t)` on `Set.Ici (0 : ℝ)`. -/
structure ExpWeightedHalfLine (b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying bounded continuous function `t ↦ e^{-bt} • φ(t)` on `[0, ∞)`. -/
  toBCF : Set.Ici (0 : ℝ) →ᵇ E

namespace ExpWeightedHalfLine

section Basic

variable {b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Injectivity of the underlying bounded continuous function projection `toBCF`. -/
theorem toBCF_injective :
    Function.Injective (toBCF : ExpWeightedHalfLine b E → (Set.Ici (0 : ℝ) →ᵇ E)) := by
  intro φ₁ φ₂ h
  cases φ₁
  cases φ₂
  congr

/-- Function coercion from `ExpWeightedHalfLine b E` to `Set.Ici (0 : ℝ) → E` via
`φ t = Real.exp (b * (t : ℝ)) • φ.toBCF t`. -/
noncomputable instance instFunLike : FunLike (ExpWeightedHalfLine b E) (Set.Ici (0 : ℝ)) E where
  coe φ t := Real.exp (b * (t : ℝ)) • φ.toBCF t
  coe_injective φ₁ φ₂ h := toBCF_injective <| by
    ext t
    have ht := congrFun h t
    exact smul_right_injective E (Real.exp_ne_zero (b * (t : ℝ))) ht

/-- Every element of `ExpWeightedHalfLine b E` is continuous on `Set.Ici (0 : ℝ)`. -/
noncomputable instance instContinuousMapClass :
    ContinuousMapClass (ExpWeightedHalfLine b E) (Set.Ici (0 : ℝ)) E where
  map_continuous φ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul φ.toBCF.continuous

/-- Extensionality for `ExpWeightedHalfLine b E`: two elements agree iff they agree pointwise on
`Set.Ici (0 : ℝ)`. -/
@[ext]
theorem ext {φ₁ φ₂ : ExpWeightedHalfLine b E} (h : ∀ t : Set.Ici (0 : ℝ), φ₁ t = φ₂ t) :
    φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

/-- Pointwise evaluation of `ExpWeightedHalfLine.mk ψ`. -/
@[simp, grind =]
lemma coe_mk (ψ : Set.Ici (0 : ℝ) →ᵇ E) (t : Set.Ici (0 : ℝ)) :
    (mk ψ : ExpWeightedHalfLine b E) t = Real.exp (b * (t : ℝ)) • ψ t := rfl

private lemma norm_toBCF_apply (φ : ExpWeightedHalfLine b E) (t : Set.Ici (0 : ℝ)) :
    ‖φ.toBCF t‖ = Real.exp (-b * (t : ℝ)) * ‖φ t‖ := by
  change _ = Real.exp (-b * (t : ℝ)) * ‖Real.exp (b * (t : ℝ)) • φ.toBCF t‖
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add,
    neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-- Continuity of the coerced map `φ : Set.Ici (0 : ℝ) → E`. -/
theorem continuous_coe (φ : ExpWeightedHalfLine b E) : Continuous φ :=
  map_continuous φ

/-- Continuity on `[0, ∞)` of `φ` extended off `Set.Ici 0`. -/
theorem continuousOn (φ : ExpWeightedHalfLine b E) :
    ContinuousOn (fun t : ℝ ↦ if ht : 0 ≤ t then φ ⟨t, ht⟩ else 0) (Ici 0) :=
  continuousOn_iff_continuous_domRestrict.mpr <|
    φ.continuous_coe.congr fun t ↦ by
      change φ t = if ht : 0 ≤ (t : ℝ) then φ ⟨t, ht⟩ else 0
      exact (dite_eq_left (t := fun ht ↦ φ ⟨(t : ℝ), ht⟩) (t.2 : 0 ≤ (t : ℝ))).symm

/-- The zero element of `ExpWeightedHalfLine b E`. -/
instance instZero : Zero (ExpWeightedHalfLine b E) := ⟨⟨0⟩⟩

/-- Pointwise addition in `ExpWeightedHalfLine b E`. -/
instance instAdd : Add (ExpWeightedHalfLine b E) := ⟨fun φ₁ φ₂ ↦ ⟨φ₁.toBCF + φ₂.toBCF⟩⟩

/-- Pointwise negation in `ExpWeightedHalfLine b E`. -/
noncomputable instance instNeg : Neg (ExpWeightedHalfLine b E) := ⟨fun φ ↦ ⟨-φ.toBCF⟩⟩

/-- Pointwise subtraction in `ExpWeightedHalfLine b E`. -/
noncomputable instance instSub : Sub (ExpWeightedHalfLine b E) :=
  ⟨fun φ₁ φ₂ ↦ ⟨φ₁.toBCF - φ₂.toBCF⟩⟩

/-- Pointwise `ℕ`-scalar multiplication in `ExpWeightedHalfLine b E`. -/
instance instSMulNat : SMul ℕ (ExpWeightedHalfLine b E) := ⟨fun n φ ↦ ⟨n • φ.toBCF⟩⟩

/-- Pointwise `ℤ`-scalar multiplication in `ExpWeightedHalfLine b E`. -/
noncomputable instance instSMulInt : SMul ℤ (ExpWeightedHalfLine b E) :=
  ⟨fun z φ ↦ ⟨z • φ.toBCF⟩⟩

/-- Pointwise real scalar multiplication in `ExpWeightedHalfLine b E`. -/
instance instSMulReal : SMul ℝ (ExpWeightedHalfLine b E) := ⟨fun c φ ↦ ⟨c • φ.toBCF⟩⟩

/-- `toBCF` preserves `0`. -/
lemma toBCF_zero : (0 : ExpWeightedHalfLine b E).toBCF = 0 := rfl

/-- `toBCF` preserves `+`. -/
lemma toBCF_add (φ₁ φ₂ : ExpWeightedHalfLine b E) : (φ₁ + φ₂).toBCF = φ₁.toBCF + φ₂.toBCF := rfl

/-- `toBCF` preserves `-`. -/
lemma toBCF_neg (φ : ExpWeightedHalfLine b E) : (-φ).toBCF = -φ.toBCF := rfl

/-- `toBCF` preserves subtraction. -/
lemma toBCF_sub (φ₁ φ₂ : ExpWeightedHalfLine b E) : (φ₁ - φ₂).toBCF = φ₁.toBCF - φ₂.toBCF := rfl

/-- `toBCF` preserves real scalar multiplication. -/
lemma toBCF_smul (c : ℝ) (φ : ExpWeightedHalfLine b E) : (c • φ).toBCF = c • φ.toBCF := rfl

/-- Pointwise evaluation of `0 : ExpWeightedHalfLine b E`. -/
@[simp, grind =]
lemma zero_apply (t : Set.Ici (0 : ℝ)) : (0 : ExpWeightedHalfLine b E) t = 0 := by
  change Real.exp (b * (t : ℝ)) • (0 : Set.Ici (0 : ℝ) →ᵇ E) t = 0
  rw [FunLike.coe_zero, Pi.zero_apply, smul_zero]

/-- Pointwise evaluation of a sum in `ExpWeightedHalfLine b E`. -/
@[simp, grind =]
lemma add_apply (φ₁ φ₂ : ExpWeightedHalfLine b E) (t : Set.Ici (0 : ℝ)) :
    (φ₁ + φ₂) t = φ₁ t + φ₂ t := by
  change Real.exp (b * (t : ℝ)) • (φ₁.toBCF t + φ₂.toBCF t) =
    Real.exp (b * (t : ℝ)) • φ₁.toBCF t + Real.exp (b * (t : ℝ)) • φ₂.toBCF t
  exact smul_add _ _ _

/-- Pointwise evaluation of a negation in `ExpWeightedHalfLine b E`. -/
@[simp, grind =]
lemma neg_apply (φ : ExpWeightedHalfLine b E) (t : Set.Ici (0 : ℝ)) : (-φ) t = -φ t := by
  change Real.exp (b * (t : ℝ)) • (-φ.toBCF t) = -(Real.exp (b * (t : ℝ)) • φ.toBCF t)
  exact smul_neg _ _

/-- Pointwise evaluation of a difference in `ExpWeightedHalfLine b E`. -/
@[simp, grind =]
lemma sub_apply (φ₁ φ₂ : ExpWeightedHalfLine b E) (t : Set.Ici (0 : ℝ)) :
    (φ₁ - φ₂) t = φ₁ t - φ₂ t := by
  change Real.exp (b * (t : ℝ)) • (φ₁.toBCF t - φ₂.toBCF t) =
    Real.exp (b * (t : ℝ)) • φ₁.toBCF t - Real.exp (b * (t : ℝ)) • φ₂.toBCF t
  exact smul_sub _ _ _

/-- Pointwise evaluation of a real scalar multiple in `ExpWeightedHalfLine b E`. -/
@[simp, grind =]
lemma smul_apply (c : ℝ) (φ : ExpWeightedHalfLine b E) (t : Set.Ici (0 : ℝ)) :
    (c • φ) t = c • φ t := by
  change Real.exp (b * (t : ℝ)) • (c • φ.toBCF t) = c • (Real.exp (b * (t : ℝ)) • φ.toBCF t)
  exact smul_comm _ _ _

/-- Additive commutative group structure on `ExpWeightedHalfLine b E` induced via `toBCF`. -/
noncomputable instance instAddCommGroup : AddCommGroup (ExpWeightedHalfLine b E) :=
  toBCF_injective.addCommGroup toBCF toBCF_zero toBCF_add toBCF_neg toBCF_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `ExpWeightedHalfLine b E` induced via `toBCF`. -/
noncomputable instance instModule : Module ℝ (ExpWeightedHalfLine b E) :=
  toBCF_injective.module ℝ ⟨⟨toBCF, toBCF_zero⟩, toBCF_add⟩ toBCF_smul

/-- Normed additive commutative group structure on `ExpWeightedHalfLine b E` induced via
`toBCF_injective` and `toBCF`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ExpWeightedHalfLine b E) :=
  NormedAddCommGroup.induced (ExpWeightedHalfLine b E) (Set.Ici (0 : ℝ) →ᵇ E)
    ({ toFun := toBCF, map_zero' := toBCF_zero, map_add' := toBCF_add } :
      ExpWeightedHalfLine b E →+ (Set.Ici (0 : ℝ) →ᵇ E))
    toBCF_injective

/-- Real normed space structure on `ExpWeightedHalfLine b E`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (ExpWeightedHalfLine b E) where
  norm_smul_le c φ := norm_smul_le c φ.toBCF

end Basic

/-- Linear isometric equivalence `ExpWeightedHalfLine b E ≃ₗᵢ[ℝ] (Set.Ici (0 : ℝ) →ᵇ E)`
sending `φ` to `φ.toBCF`. -/
noncomputable def toBCFEquiv (b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ExpWeightedHalfLine b E ≃ₗᵢ[ℝ] (Set.Ici (0 : ℝ) →ᵇ E) where
  toFun := toBCF
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

section API

variable {b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise evaluation of `ExpWeightedHalfLine.toBCFEquiv`. -/
@[simp, grind =]
lemma toBCFEquiv_apply (φ : ExpWeightedHalfLine b E) (t : Set.Ici (0 : ℝ)) :
    toBCFEquiv b E φ t = Real.exp (-b * (t : ℝ)) • φ t := by
  change φ.toBCF t = Real.exp (-b * (t : ℝ)) • (Real.exp (b * (t : ℝ)) • φ.toBCF t)
  rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

/-- Pointwise evaluation of the inverse of `ExpWeightedHalfLine.toBCFEquiv`. -/
@[simp, grind =]
lemma toBCFEquiv_symm_apply (ψ : Set.Ici (0 : ℝ) →ᵇ E) (t : Set.Ici (0 : ℝ)) :
    (toBCFEquiv b E).symm ψ t = Real.exp (b * (t : ℝ)) • ψ t := rfl

/-- Completeness of `ExpWeightedHalfLine b E` whenever `E` is complete. -/
noncomputable instance instCompleteSpace [CompleteSpace E] :
    CompleteSpace (ExpWeightedHalfLine b E) :=
  (toBCFEquiv b E).toIsometryEquiv.completeSpace

/-- Pointwise evaluation of `φ : ExpWeightedHalfLine b E` at any real time `t`, clamped to
`[0, ∞)` via `max t 0`. -/
noncomputable def eval (φ : ExpWeightedHalfLine b E) (t : ℝ) : E :=
  φ ⟨max t 0, le_max_right _ _⟩

/-- Definitional expansion of `ExpWeightedHalfLine.eval`. -/
lemma eval_def (φ : ExpWeightedHalfLine b E) (t : ℝ) :
    φ.eval t = φ ⟨max t 0, le_max_right _ _⟩ := rfl

/-- On `[0, ∞)`, `φ.eval t` equals `φ ⟨t, ht⟩`. -/
@[simp, grind =]
lemma eval_of_nonneg (φ : ExpWeightedHalfLine b E) {t : ℝ} (ht : 0 ≤ t) :
    φ.eval t = φ ⟨t, ht⟩ := by
  simp only [eval_def, max_eq_left ht]

/-- Continuity of `t ↦ φ.eval t` on `ℝ`. -/
theorem continuous_eval (φ : ExpWeightedHalfLine b E) : Continuous φ.eval :=
  (map_continuous φ).comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)

/-- `ExpWeightedHalfLine.eval` sends `0` to `0`. -/
@[simp, grind =]
lemma eval_zero (t : ℝ) : (0 : ExpWeightedHalfLine b E).eval t = 0 := by
  simp [eval_def]

/-- `ExpWeightedHalfLine.eval` preserves addition. -/
@[simp, grind =]
lemma eval_add (φ₁ φ₂ : ExpWeightedHalfLine b E) (t : ℝ) :
    (φ₁ + φ₂).eval t = φ₁.eval t + φ₂.eval t := by
  simp [eval_def]

/-- `ExpWeightedHalfLine.eval` preserves subtraction. -/
@[simp, grind =]
lemma eval_sub (φ₁ φ₂ : ExpWeightedHalfLine b E) (t : ℝ) :
    (φ₁ - φ₂).eval t = φ₁.eval t - φ₂.eval t := by
  simp [eval_def]

/-- `ExpWeightedHalfLine.eval` preserves negation. -/
@[simp, grind =]
lemma eval_neg (φ : ExpWeightedHalfLine b E) (t : ℝ) : (-φ).eval t = -φ.eval t := by
  simp [eval_def]

/-- `ExpWeightedHalfLine.eval` preserves real scalar multiplication. -/
@[simp, grind =]
lemma eval_smul (c : ℝ) (φ : ExpWeightedHalfLine b E) (t : ℝ) :
    (c • φ).eval t = c • φ.eval t := by
  simp [eval_def]

/-- Exact weighted supremum formula for the norm on `ExpWeightedHalfLine b E`:
`‖φ‖ = sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ Real.exp (-b * (t : ℝ)) * ‖φ t‖)`. -/
theorem norm_def (φ : ExpWeightedHalfLine b E) :
    ‖φ‖ = sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ Real.exp (-b * (t : ℝ)) * ‖φ t‖) := by
  change ‖φ.toBCF‖ = _
  rw [BoundedContinuousFunction.norm_eq_iSup_norm]
  simp only [iSup, norm_toBCF_apply]

/-- Characterization of upper bounds on `‖φ‖` in terms of `φ.eval` on `[0, ∞)`. -/
theorem norm_le {φ : ExpWeightedHalfLine b E} {C : ℝ} :
    ‖φ‖ ≤ C ↔ ∀ t ≥ 0, Real.exp (-b * t) * ‖φ.eval t‖ ≤ C := by
  change ‖φ.toBCF‖ ≤ C ↔ _
  rw [@BoundedContinuousFunction.norm_le_of_nonempty _ _ _ _ ⟨⟨0, le_rfl⟩⟩]
  constructor
  · intro h t ht
    simpa only [eval_of_nonneg φ ht, norm_toBCF_apply] using h ⟨t, ht⟩
  · intro h t
    simpa only [eval_of_nonneg φ t.2, norm_toBCF_apply] using h t t.2

/-- Characterization of upper bounds on `dist φ₁ φ₂` in terms of `φ₁.eval` and `φ₂.eval` on
`[0, ∞)`. -/
theorem dist_le {φ₁ φ₂ : ExpWeightedHalfLine b E} {C : ℝ} :
    dist φ₁ φ₂ ≤ C ↔ ∀ t ≥ 0, Real.exp (-b * t) * dist (φ₁.eval t) (φ₂.eval t) ≤ C := by
  simp_rw [dist_eq_norm, ← eval_sub]
  exact norm_le

/-- Pointwise weighted bound `Real.exp (-b * t) * ‖φ.eval t‖ ≤ ‖φ‖` for `0 ≤ t`. -/
theorem exp_neg_mul_norm_eval_le (φ : ExpWeightedHalfLine b E) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-b * t) * ‖φ.eval t‖ ≤ ‖φ‖ :=
  norm_le.mp le_rfl t ht

/-- Pointwise growth bound `‖φ.eval t‖ ≤ Real.exp (b * t) * ‖φ‖` for `0 ≤ t`. -/
theorem norm_eval_le_exp_mul_norm (φ : ExpWeightedHalfLine b E) {t : ℝ} (ht : 0 ≤ t) :
    ‖φ.eval t‖ ≤ Real.exp (b * t) * ‖φ‖ := by
  have h := mul_le_mul_of_nonneg_left (exp_neg_mul_norm_eval_le φ ht) (Real.exp_nonneg (b * t))
  rwa [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at h

/-- Pointwise distance growth bound `dist (φ₁.eval t) (φ₂.eval t) ≤ Real.exp (b * t) * dist φ₁ φ₂`
for `0 ≤ t`. -/
theorem dist_eval_le_exp_mul_dist (φ₁ φ₂ : ExpWeightedHalfLine b E) {t : ℝ} (ht : 0 ≤ t) :
    dist (φ₁.eval t) (φ₂.eval t) ≤ Real.exp (b * t) * dist φ₁ φ₂ := by
  simpa only [dist_eq_norm, ← eval_sub] using norm_eval_le_exp_mul_norm (φ₁ - φ₂) ht

/-- Construct an element of `ExpWeightedHalfLine b E` from a curve `φ : ℝ → E` that is continuous
on `[0, ∞)` and satisfies `Real.exp (-b * t) * ‖φ t‖ ≤ C` for all `t ≥ 0`. -/
noncomputable def mkOfBound (φ : ℝ → E) (hφ : ContinuousOn φ (Ici 0)) (C : ℝ)
    (hC : ∀ t ≥ 0, Real.exp (-b * t) * ‖φ t‖ ≤ C) : ExpWeightedHalfLine b E :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Ici (0 : ℝ) ↦ Real.exp (-b * (t : ℝ)) • φ t)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
      (continuousOn_iff_continuous_domRestrict.mp hφ))
    C
    (fun t ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hC t t.2)⟩

/-- Pointwise evaluation of `ExpWeightedHalfLine.mkOfBound` on `Set.Ici (0 : ℝ)`. -/
@[simp, grind =]
lemma mkOfBound_apply (φ : ℝ → E) (hφ : ContinuousOn φ (Ici 0)) (C : ℝ)
    (hC : ∀ t ≥ 0, Real.exp (-b * t) * ‖φ t‖ ≤ C) (t : Set.Ici (0 : ℝ)) :
    mkOfBound (b := b) φ hφ C hC t = φ t := by
  change Real.exp (b * (t : ℝ)) • (Real.exp (-b * (t : ℝ)) • φ t) = φ t
  rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]

/-- Pointwise evaluation of `(ExpWeightedHalfLine.mkOfBound φ hφ C hC).eval` on `ℝ`. -/
@[simp, grind =]
lemma eval_mkOfBound (φ : ℝ → E) (hφ : ContinuousOn φ (Ici 0)) (C : ℝ)
    (hC : ∀ t ≥ 0, Real.exp (-b * t) * ‖φ t‖ ≤ C) (t : ℝ) :
    (mkOfBound (b := b) φ hφ C hC).eval t = φ (max t 0) := by
  rw [eval_def, mkOfBound_apply]

/-- Weighted norm bound `‖mkOfBound φ hφ C hC‖ ≤ C`. -/
theorem norm_mkOfBound_le (φ : ℝ → E) (hφ : ContinuousOn φ (Ici 0)) (C : ℝ)
    (hC : ∀ t ≥ 0, Real.exp (-b * t) * ‖φ t‖ ≤ C) :
    ‖mkOfBound (b := b) φ hφ C hC‖ ≤ C :=
  norm_le.2 fun t ht ↦ by rw [eval_mkOfBound, max_eq_left ht]; exact hC t ht

end API

end ExpWeightedHalfLine

end Papers.arxiv_2409_19197
