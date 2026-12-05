module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Imanuvilov, Masahiro Yamamoto,
   "One-dimensional coefficient inverse problems by transformation operators", arXiv:2407.12205,
   https://arxiv.org/abs/2407.12205, DOI: https://doi.org/10.1088/1361-6420/adcf13. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12205.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Iterated Time Integrals and Vandermonde Taylor Decomposition

Constructs the recursive `k`-fold time integral `timeInt`, establishes its `IsC12On` regularity
and derivative commutation with `dt`, `dx`, and `dxx`, and proves `C²([0, ℓ]; E)` spatial
regularity of the Taylor-remainder coefficients of `u` via Vandermonde matrix inversion at `m`
distinct time nodes in `[0, T]`.

## Main declarations

* `Papers.«arxiv-2407.12205».timeInt`: recursive `k`-fold time integral `∫₀^t ... v(τ, x) dτ`.
* `Papers.«arxiv-2407.12205».IsC12On.timeInt`, `dt_timeInt_succ`, `dx_timeInt`, `dxx_timeInt`,
  `iteratedTimeDeriv_timeInt`: regularity and derivative commutation for `timeInt`.
* `Papers.«arxiv-2407.12205».vandermonde_decompose`: Taylor/time-integral decomposition of `u`
  with `C²([0, ℓ]; E)` initial time-derivative slices `∂_t^k u(0, ·)` for `k < m`.

## Source correspondence

* `main.tex` (Section 1, lines 532–562, 621–661; Section 3,
  lines 1134–1172): iterated time integration and Vandermonde regularity argument supporting
  `Moon1` and `Moon3`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12205

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Interval

/-! ### 1. Recursive Iterated Time Integral and `C^{1,2}` Preservation -/

section TimeIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursive `k`-fold time integral `∫₀^t ... v(τ, x) dτ`, with `timeInt 0 v = v`. -/
def timeInt (k : ℕ) (v : ℝ → ℝ → E) (t x : ℝ) : E :=
  match k with
  | 0 => v t x
  | k + 1 => ∫ τ in (0 : ℝ)..t, timeInt k v τ x

@[simp]
theorem timeInt_zero (v : ℝ → ℝ → E) (t x : ℝ) : timeInt 0 v t x = v t x := by rfl

/-- Unfolding lemma for `timeInt (k + 1)`. -/
theorem timeInt_succ (k : ℕ) (v : ℝ → ℝ → E) (t x : ℝ) :
    timeInt (k + 1) v t x = ∫ τ in (0 : ℝ)..t, timeInt k v τ x := by rfl

@[simp]
theorem timeInt_succ_zero (k : ℕ) (v : ℝ → ℝ → E) (x : ℝ) : timeInt (k + 1) v 0 x = 0 := by
  simp [timeInt_succ]

/-- Congruence of `timeInt` on `[0, T] × [0, ℓ]`. -/
theorem timeInt_congr_Icc {T ℓ : ℝ} {v₁ v₂ : ℝ → ℝ → E}
    (h : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, v₁ t x = v₂ t x)
    (k : ℕ) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    timeInt k v₁ t x = timeInt k v₂ t x := by
  induction k generalizing t with
  | zero => simp only [timeInt_zero]; exact h t ht x hx
  | succ k ih =>
      simp only [timeInt_succ]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ih ?_
      rw [uIcc_of_le ht.1] at hτ
      exact ⟨hτ.1, hτ.2.trans ht.2⟩

/-- Congruence of `iteratedTimeDeriv` on `[0, T] × [0, ℓ]`. -/
theorem iteratedTimeDeriv_congr_Icc {T ℓ : ℝ} {u₁ u₂ : ℝ → ℝ → E}
    (h : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, u₁ t x = u₂ t x)
    (j : ℕ) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    iteratedTimeDeriv T j u₁ t x = iteratedTimeDeriv T j u₂ t x := by
  induction j generalizing t x with
  | zero => simp only [iteratedTimeDeriv_zero]; exact h t ht x hx
  | succ j ih =>
      simp only [iteratedTimeDeriv_succ]
      exact dt_congr_Icc (fun τ hτ y hy ↦ ih hτ hy) ht hx

private lemma continuousOn_timeInt_one {T ℓ : ℝ} (hT : 0 < T)
    {w : ℝ → ℝ → E} (hw : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Icc 0 ℓ)) :
    ContinuousOn (Function.uncurry (timeInt 1 w)) (Icc 0 T ×ˢ Icc 0 ℓ) := by
  have hK : IsCompact (Icc 0 T ×ˢ Icc 0 ℓ) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_norm.comp_continuousOn hw)
  let M' : ℝ := max M 0
  have hM' : ∀ τ ∈ Icc 0 T, ∀ y ∈ Icc 0 ℓ, ‖w τ y‖ ≤ M' := fun τ hτ y hy ↦
    (hM (mem_image_of_mem (fun p ↦ ‖Function.uncurry w p‖) (mk_mem_prod hτ hy))).trans
      (le_max_left M 0)
  have hM'0 : 0 ≤ M' := le_max_right M 0
  have hUC : UniformContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hK.uniformContinuousOn_of_continuous hw
  rw [Metric.continuousOn_iff]
  intro p₀ hp₀ ε hε
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε / (2 * (T + 1))) (by positivity)
  refine ⟨min δ₁ (ε / (2 * (M' + 1))), lt_min hδ₁ (by positivity), fun p hp hdist ↦ ?_⟩
  have hint : ∀ (t x : ℝ), t ∈ Icc 0 T → x ∈ Icc 0 ℓ →
      IntervalIntegrable (fun τ ↦ w τ x) volume 0 t := fun t x ht hx ↦
    (hw.comp (Continuous.continuousOn (Continuous.prodMk_left x))
      (fun τ hτ ↦ ⟨Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hτ), hx⟩)).intervalIntegrable
  have hint1 := hint p.1 p.2 hp.1 hp.2
  have hint2 := hint p₀.1 p.2 hp₀.1 hp.2
  have hint3 := hint p₀.1 p₀.2 hp₀.1 hp₀.2
  have heq : Function.uncurry (timeInt 1 w) p - Function.uncurry (timeInt 1 w) p₀ =
      (∫ τ in p₀.1..p.1, w τ p.2) + ∫ τ in (0 : ℝ)..p₀.1, (w τ p.2 - w τ p₀.2) := by
    simp only [Function.uncurry, timeInt_succ, timeInt_zero]
    rw [← intervalIntegral.integral_interval_sub_left hint1 hint2,
      intervalIntegral.integral_sub hint2 hint3]
    abel
  have hb1 : ‖∫ τ in p₀.1..p.1, w τ p.2‖ ≤ M' * |p.1 - p₀.1| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦
      hM' τ (uIcc_subset_Icc hp₀.1 hp.1 (uIoc_subset_uIcc hτ)) p.2 hp.2
  have hb2 : ‖∫ τ in (0 : ℝ)..p₀.1, (w τ p.2 - w τ p₀.2)‖ ≤ (ε / (2 * (T + 1))) * |p₀.1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      have hτIcc : τ ∈ Icc 0 T :=
        Icc_subset_Icc_right hp₀.1.2 (uIcc_of_le hp₀.1.1 ▸ uIoc_subset_uIcc hτ)
      have hdx : dist p.2 p₀.2 < δ₁ :=
        ((le_max_right _ _).trans_lt hdist).trans_le (min_le_left _ _)
      have hdp : dist (τ, p.2) (τ, p₀.2) < δ₁ := by simpa [Prod.dist_eq] using hdx
      simpa [Function.uncurry, dist_eq_norm] using
        (huc (τ, p.2) ⟨hτIcc, hp.2⟩ (τ, p₀.2) ⟨hτIcc, hp₀.2⟩ hdp).le
  have hdt : |p.1 - p₀.1| < ε / (2 * (M' + 1)) := by
    simpa [Real.dist_eq] using ((le_max_left _ _).trans_lt hdist).trans_le (min_le_right _ _)
  have h1lt : M' * |p.1 - p₀.1| < ε / 2 := by
    have : M' / (M' + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc M' * |p.1 - p₀.1| ≤ M' * (ε / (2 * (M' + 1))) := by gcongr
      _ = (M' / (M' + 1)) * (ε / 2) := by field_simp
      _ < 1 * (ε / 2) := by gcongr
      _ = ε / 2 := one_mul _
  have h2lt : (ε / (2 * (T + 1))) * |p₀.1 - 0| < ε / 2 := by
    have ha : |p₀.1 - 0| ≤ T := by rw [sub_zero, abs_of_nonneg hp₀.1.1]; exact hp₀.1.2
    have : T / (T + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc (ε / (2 * (T + 1))) * |p₀.1 - 0| ≤ (ε / (2 * (T + 1))) * T := by gcongr
      _ = (T / (T + 1)) * (ε / 2) := by field_simp
      _ < 1 * (ε / 2) := by gcongr
      _ = ε / 2 := one_mul _
  rw [dist_eq_norm, heq]
  exact ((norm_add_le _ _).trans_lt
    (add_lt_add (hb1.trans_lt h1lt) (hb2.trans_lt h2lt))).trans_eq (add_halves ε)

/-- Joint continuity of `timeInt k v` on `[0, T] × [0, ℓ]`. -/
theorem continuousOn_timeInt {T ℓ : ℝ} (hT : 0 < T) {v : ℝ → ℝ → E}
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Icc 0 ℓ)) (k : ℕ) :
    ContinuousOn (Function.uncurry (timeInt k v)) (Icc 0 T ×ˢ Icc 0 ℓ) := by
  induction k with
  | zero => exact hv
  | succ k ih => exact continuousOn_timeInt_one hT ih

private lemma hasDerivWithinAt_integral_x {T ℓ : ℝ} (hT : 0 < T)
    {g g' : ℝ → ℝ → E}
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc 0 ℓ))
    (hg' : ContinuousOn (Function.uncurry g') (Icc 0 T ×ˢ Icc 0 ℓ))
    (hderiv : ∀ τ ∈ Icc 0 T, ∀ y ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun x ↦ g τ x) (g' τ y) (Icc 0 ℓ) y)
    {t x₀ : ℝ} (ht : t ∈ Icc 0 T) (hx₀ : x₀ ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..t, g τ x)
      (∫ τ in (0 : ℝ)..t, g' τ x₀) (Icc 0 ℓ) x₀ := by
  have hUC : UniformContinuousOn (Function.uncurry g') (Icc 0 T ×ˢ Icc 0 ℓ) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg'
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hUC (c / (T + 1)) (by positivity)
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {x} hx_ball hx_Icc ↦ ?_⟩
  have hs_conv : Convex ℝ (Icc 0 ℓ ∩ Metric.ball x₀ δ) := (convex_Icc 0 ℓ).inter (convex_ball x₀ δ)
  have h_mvt : ∀ τ ∈ Icc 0 T,
      ‖g τ x - g τ x₀ - (x - x₀) • g' τ x₀‖ ≤ (c / (T + 1)) * ‖x - x₀‖ := fun τ hτ ↦ by
    have hf : ∀ y ∈ Icc 0 ℓ ∩ Metric.ball x₀ δ,
        HasFDerivWithinAt (fun z ↦ g τ z) (ContinuousLinearMap.toSpanSingleton ℝ (g' τ y))
          (Icc 0 ℓ ∩ Metric.ball x₀ δ) y := fun y hy ↦
      (hasDerivWithinAt_iff_hasFDerivWithinAt.mp (hderiv τ hτ y hy.1)).mono inter_subset_left
    have hbound : ∀ y ∈ Icc 0 ℓ ∩ Metric.ball x₀ δ,
        ‖ContinuousLinearMap.toSpanSingleton ℝ (g' τ y) -
          ContinuousLinearMap.toSpanSingleton ℝ (g' τ x₀)‖ ≤ c / (T + 1) := fun y hy ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun r ↦ ?_
      rw [sub_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ← smul_sub, norm_smul, mul_comm ‖r‖]
      gcongr
      have hdy : dist (τ, y) (τ, x₀) < δ := by
        simpa [Prod.dist_eq] using Metric.mem_ball.mp hy.2
      simpa [Function.uncurry, dist_eq_norm] using (huc (τ, y) ⟨hτ, hy.1⟩ (τ, x₀) ⟨hτ, hx₀⟩ hdy).le
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using
      hs_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le' hf hbound
        ⟨hx₀, Metric.mem_ball_self hδ⟩ ⟨hx_Icc, hx_ball⟩
  have hint_fn : ∀ (F : ℝ → ℝ → E) (y : ℝ),
      ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 ℓ) → y ∈ Icc 0 ℓ →
      IntervalIntegrable (fun τ ↦ F τ y) volume 0 t := fun F y hF hy ↦
    (hF.comp (Continuous.continuousOn (Continuous.prodMk_left y))
      (fun τ hτ ↦ ⟨Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hτ), hy⟩)).intervalIntegrable
  have hint_x := hint_fn g x hg hx_Icc
  have hint_x₀ := hint_fn g x₀ hg hx₀
  have hint_g' := hint_fn g' x₀ hg' hx₀
  have hsmul : (x - x₀) • ∫ τ in (0 : ℝ)..t, g' τ x₀ =
      ∫ τ in (0 : ℝ)..t, (x - x₀) • g' τ x₀ := (intervalIntegral.integral_smul _ _).symm
  have hint_smul : IntervalIntegrable (fun τ ↦ (x - x₀) • g' τ x₀) volume 0 t :=
    hint_g'.smul (x - x₀)
  have heq : (∫ τ in (0 : ℝ)..t, g τ x) - (∫ τ in (0 : ℝ)..t, g τ x₀) -
        (x - x₀) • ∫ τ in (0 : ℝ)..t, g' τ x₀ =
      ∫ τ in (0 : ℝ)..t, (g τ x - g τ x₀ - (x - x₀) • g' τ x₀) := by
    rw [← intervalIntegral.integral_sub hint_x hint_x₀, hsmul,
      ← intervalIntegral.integral_sub (hint_x.sub hint_x₀) hint_smul]
  rw [heq]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := (c / (T + 1)) * ‖x - x₀‖)
    (f := fun τ ↦ g τ x - g τ x₀ - (x - x₀) • g' τ x₀) fun τ hτ ↦
      h_mvt τ (Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ uIoc_subset_uIcc hτ))
  have ht_le : |t - 0| ≤ T + 1 := by rw [sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  calc ‖∫ τ in (0 : ℝ)..t, (g τ x - g τ x₀ - (x - x₀) • g' τ x₀)‖
      ≤ (c / (T + 1)) * ‖x - x₀‖ * |t - 0| := hnorm
    _ ≤ (c / (T + 1)) * ‖x - x₀‖ * (T + 1) := by gcongr
    _ = c * ‖x - x₀‖ := by field_simp

/-- Finite sum of `IsC12On` functions on `[0, T] × [0, ℓ]` is `IsC12On`. -/
theorem isC12On_finsetSum {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {ι : Type*}
    (s : Finset ι) {f : ι → ℝ → ℝ → E} (hf : ∀ i ∈ s, IsC12On T ℓ (f i)) :
    IsC12On T ℓ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsC12On.zero T ℓ
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add hT hℓ
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section Complete

variable [CompleteSpace E]

/-- Within `[0, T]`, `timeInt (k + 1) v (·, x)` has time derivative `timeInt k v t x`. -/
theorem hasDerivWithinAt_timeInt_succ {T ℓ : ℝ} (hT : 0 < T)
    {v : ℝ → ℝ → E} (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Icc 0 ℓ))
    (k : ℕ) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    HasDerivWithinAt (fun τ ↦ timeInt (k + 1) v τ x) (timeInt k v t x) (Icc 0 T) t := by
  have hk : ContinuousOn (Function.uncurry (timeInt k v)) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    continuousOn_timeInt hT hv k
  have hf : ContinuousOn (fun τ ↦ timeInt k v τ x) (Icc 0 T) :=
    hk.comp (Continuous.continuousOn (Continuous.prodMk_left x)) (fun τ hτ ↦ ⟨hτ, hx⟩)
  let : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hftc := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) (t := Icc 0 T)
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)
  simpa only [timeInt_succ] using hftc

/-- Time derivative of `timeInt (k + 1) v` equals `timeInt k v` on `[0, T] × [0, ℓ]`. -/
theorem dt_timeInt_succ {T ℓ : ℝ} (hT : 0 < T) {v : ℝ → ℝ → E}
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Icc 0 ℓ))
    (k : ℕ) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dt T (timeInt (k + 1) v) t x = timeInt k v t x := by
  rw [dt_def]
  exact (hasDerivWithinAt_timeInt_succ hT hv k ht hx).derivWithin (uniqueDiffOn_Icc hT t ht)

/-- For continuous `v` on `[0, T] × [0, ℓ]`, `timeInt k v (·, x)` is `C^k([0, T]; E)`. -/
theorem contDiffOn_timeInt {T ℓ : ℝ} (hT : 0 < T) {v : ℝ → ℝ → E}
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Icc 0 ℓ))
    (k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    ContDiffOn ℝ k (fun t ↦ timeInt k v t x) (Icc 0 T) := by
  induction k with
  | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact hv.comp (Continuous.continuousOn (Continuous.prodMk_left x)) (fun t ht ↦ ⟨ht, hx⟩)
  | succ k ih =>
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hT)]
      refine ⟨fun t ht ↦ (hasDerivWithinAt_timeInt_succ hT hv k ht hx).differentiableWithinAt,
        fun h ↦ False.elim (by simp at h), ?_⟩
      exact ih.congr fun t ht ↦ by rw [← dt_def, dt_timeInt_succ hT hv k ht hx]

/-- For `j ≤ m`, `iteratedTimeDeriv T j (timeInt m v) = timeInt (m - j) v` on `[0, T] × [0, ℓ]`. -/
theorem iteratedTimeDeriv_timeInt {T ℓ : ℝ} (hT : 0 < T) {v : ℝ → ℝ → E}
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Icc 0 ℓ))
    {j m : ℕ} (hjm : j ≤ m) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    iteratedTimeDeriv T j (timeInt m v) t x = timeInt (m - j) v t x := by
  induction j generalizing m t x with
  | zero => simp
  | succ j ih =>
      have hmj : m - j = (m - (j + 1)) + 1 := by omega
      rw [iteratedTimeDeriv_succ]
      have hcongr : dt T (iteratedTimeDeriv T j (timeInt m v)) t x =
          dt T (timeInt (m - j) v) t x :=
        dt_congr_Icc (fun τ hτ y hy ↦ ih (Nat.le_of_succ_le hjm) hτ hy) ht hx
      rw [hcongr, hmj]
      exact dt_timeInt_succ hT hv (m - (j + 1)) ht hx

private lemma isC12On_timeInt_one {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {w : ℝ → ℝ → E}
    (hw : IsC12On T ℓ w) :
    IsC12On T ℓ (timeInt 1 w) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dx ℓ (timeInt 1 w) t x = timeInt 1 (dx ℓ w) t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, dxx ℓ (timeInt 1 w) t x = timeInt 1 (dxx ℓ w) t x) := by
  have hdx_deriv : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ timeInt 1 w t y) (timeInt 1 (dx ℓ w) t x) (Icc 0 ℓ) x :=
    fun t ht x hx ↦ by
      simpa only [timeInt_succ, timeInt_zero] using
        hasDerivWithinAt_integral_x hT hw.continuousOn hw.continuousOn_dx
          (fun τ hτ y hy ↦ hw.hasDerivWithinAt_x hτ hy) ht hx
  have hdx_eq : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      dx ℓ (timeInt 1 w) t x = timeInt 1 (dx ℓ w) t x := fun t ht x hx ↦ by
    rw [dx_def]; exact (hdx_deriv t ht x hx).derivWithin (uniqueDiffOn_Icc hℓ x hx)
  have hdxx_deriv : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      HasDerivWithinAt (fun y ↦ dx ℓ (timeInt 1 w) t y)
        (timeInt 1 (dxx ℓ w) t x) (Icc 0 ℓ) x := fun t ht x hx ↦ by
    have h0 := hasDerivWithinAt_integral_x hT hw.continuousOn_dx hw.continuousOn_dxx
      (fun τ hτ y hy ↦ hw.hasDerivWithinAt_dx hτ hy) ht hx
    exact h0.congr (fun y hy ↦ (hdx_eq t ht y hy).trans (by simp [timeInt_succ]))
      (hdx_eq t ht x hx)
  have hdxx_eq : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      dxx ℓ (timeInt 1 w) t x = timeInt 1 (dxx ℓ w) t x := fun t ht x hx ↦ by
    rw [dxx_def]; exact (hdxx_deriv t ht x hx).derivWithin (uniqueDiffOn_Icc hℓ x hx)
  refine ⟨?_, hdx_eq, hdxx_eq⟩
  rw [isC12On_iff]
  refine ⟨continuousOn_timeInt_one hT hw.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    exact (hasDerivWithinAt_timeInt_succ hT hw.continuousOn 0 ht hx).differentiableWithinAt
  · intro t ht x hx; exact (hdx_deriv t ht x hx).differentiableWithinAt
  · intro t ht x hx; exact (hdxx_deriv t ht x hx).differentiableWithinAt
  · exact hw.continuousOn.congr fun p hp ↦ by
      simpa only [Function.uncurry, timeInt_zero, zero_add] using
        dt_timeInt_succ hT hw.continuousOn 0 hp.1 hp.2
  · exact (continuousOn_timeInt_one hT hw.continuousOn_dx).congr fun p hp ↦
      hdx_eq p.1 hp.1 p.2 hp.2
  · exact (continuousOn_timeInt_one hT hw.continuousOn_dxx).congr fun p hp ↦
      hdxx_eq p.1 hp.1 p.2 hp.2

/-- `IsC12On` is preserved by `timeInt k`. -/
theorem IsC12On.timeInt {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {v : ℝ → ℝ → E}
    (hv : IsC12On T ℓ v) (k : ℕ) : IsC12On T ℓ (timeInt k v) := by
  induction k with
  | zero => exact hv
  | succ k ih => exact (isC12On_timeInt_one hT hℓ ih).1.of_eqOn fun _ _ _ _ ↦ rfl

/-- Spatial first derivative `dx` commutes with `timeInt k` on `[0, T] × [0, ℓ]`. -/
theorem dx_timeInt {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {v : ℝ → ℝ → E}
    (hv : IsC12On T ℓ v) (k : ℕ) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dx ℓ (timeInt k v) t x = timeInt k (dx ℓ v) t x := by
  induction k generalizing t x with
  | zero => exact dx_congr_Icc (fun τ _ y _ ↦ timeInt_zero v τ y) ht hx
  | succ k ih =>
      have hk := hv.timeInt hT hℓ k
      have h1 := (isC12On_timeInt_one hT hℓ hk).2.1 t ht x hx
      have heq : timeInt 1 (timeInt k v) = timeInt (k + 1) v := by ext τ y; simp [timeInt_succ]
      rw [← heq, h1]
      exact timeInt_congr_Icc (fun τ hτ y hy ↦ ih hτ hy) 1 ht hx

/-- Spatial second derivative `dxx` commutes with `timeInt k` on `[0, T] × [0, ℓ]`. -/
theorem dxx_timeInt {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ) {v : ℝ → ℝ → E}
    (hv : IsC12On T ℓ v) (k : ℕ) {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    dxx ℓ (timeInt k v) t x = timeInt k (dxx ℓ v) t x := by
  induction k generalizing t x with
  | zero => exact dxx_congr_Icc (fun τ _ y _ ↦ timeInt_zero v τ y) ht hx
  | succ k ih =>
      have hk := hv.timeInt hT hℓ k
      have h1 := (isC12On_timeInt_one hT hℓ hk).2.2 t ht x hx
      have heq : timeInt 1 (timeInt k v) = timeInt (k + 1) v := by ext τ y; simp [timeInt_succ]
      rw [← heq, h1]
      exact timeInt_congr_Icc (fun τ hτ y hy ↦ ih hτ hy) 1 ht hx

end Complete

end TimeIntegral

/-! ### 2. Taylor Remainder and Vandermonde Coefficient Regularity -/

section VandermondeDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiffOn_vandermonde_coeffs {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {m : ℕ} {p : ℝ → ℝ → E} {a : ℕ → ℝ → E} (hp : IsC12On T ℓ p)
    (hpoly : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      p t x = ∑ j ∈ Finset.range m, (t ^ j / (j.factorial : ℝ)) • a j x) :
    ∀ j < m, ContDiffOn ℝ 2 (fun x ↦ a j x) (Icc 0 ℓ) := by
  intro j hj
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hj).ne'
  let tNode : Fin m → ℝ := fun k ↦ (k.1 : ℝ) / (m : ℝ) * T
  have ht_mem : ∀ k : Fin m, tNode k ∈ Icc 0 T := fun k ↦ by
    refine ⟨by positivity, ?_⟩
    calc (k.1 : ℝ) / (m : ℝ) * T ≤ 1 * T := by
            gcongr; exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr k.isLt.le)
      _ = T := one_mul T
  have ht_inj : Function.Injective tNode := fun k₁ k₂ h ↦ by
    have h1 : (k₁.1 : ℝ) / (m : ℝ) = (k₂.1 : ℝ) / (m : ℝ) := mul_right_cancel₀ hT.ne' h
    exact Fin.ext (Nat.cast_injective (div_left_inj₀ hm_ne |>.mp h1))
  let V : Matrix (Fin m) (Fin m) ℝ := Matrix.vandermonde tNode
  have hVinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht_inj))
  let jFin : Fin m := ⟨j, hj⟩
  have ha_eq : ∀ x ∈ Icc 0 ℓ,
      a j x = (j.factorial : ℝ) • ∑ k : Fin m, V⁻¹ jFin k • p (tNode k) x := by
    intro x hx
    have hsum : ∑ k : Fin m, V⁻¹ jFin k • p (tNode k) x = ((j.factorial : ℝ)⁻¹) • a j x := by
      have h1 : ∑ k : Fin m, V⁻¹ jFin k • p (tNode k) x =
          ∑ k : Fin m, ∑ l : Fin m,
            (V⁻¹ jFin k * V k l) • ((l.1.factorial : ℝ)⁻¹ • a l.1 x) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hpoly (tNode k) (ht_mem k) x hx, ← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [V, Matrix.vandermonde_apply, div_eq_mul_inv, smul_smul, mul_assoc]
      rw [h1, Finset.sum_comm]
      have h2 : ∑ l : Fin m, ∑ k : Fin m,
            (V⁻¹ jFin k * V k l) • ((l.1.factorial : ℝ)⁻¹ • a l.1 x) =
          ∑ l : Fin m, ((V⁻¹ * V) jFin l) • ((l.1.factorial : ℝ)⁻¹ • a l.1 x) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_smul, Matrix.mul_apply]
      rw [h2, hVinv]
      simp [Matrix.one_apply, jFin]
    rw [hsum, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
      one_smul]
  have hcd : ContDiffOn ℝ 2
      (fun x ↦ (j.factorial : ℝ) • ∑ k : Fin m, V⁻¹ jFin k • p (tNode k) x) (Icc 0 ℓ) :=
    (ContDiffOn.sum fun k _ ↦ (hp.contDiffOn_x hℓ (ht_mem k)).const_smul _).const_smul _
  exact hcd.congr ha_eq

/-- A time-independent function `(t, x) ↦ b x` with `b ∈ C²([0, ℓ]; E)` belongs to
`IsC12On T ℓ`. -/
theorem isC12On_constTime {T ℓ : ℝ} (hℓ : 0 < ℓ) {b : ℝ → E}
    (hb : ContDiffOn ℝ 2 b (Icc 0 ℓ)) : IsC12On T ℓ (fun _ x ↦ b x) := by
  have hudiff := uniqueDiffOn_Icc hℓ
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  have hb1 : ContDiffOn ℝ 1 (derivWithin b (Icc 0 ℓ)) (Icc 0 ℓ) :=
    ((contDiffOn_succ_iff_derivWithin hudiff).mp (h2 ▸ hb)).2.2
  have hb0_diff : DifferentiableOn ℝ b (Icc 0 ℓ) := hb.differentiableOn (by norm_num)
  have hb1_diff : DifferentiableOn ℝ (derivWithin b (Icc 0 ℓ)) (Icc 0 ℓ) :=
    hb1.differentiableOn one_ne_zero
  have hb2_cont : ContinuousOn (derivWithin (derivWithin b (Icc 0 ℓ)) (Icc 0 ℓ)) (Icc 0 ℓ) :=
    ((contDiffOn_one_iff_derivWithin hudiff).mp hb1).2
  have hsnd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    continuous_snd.continuousOn
  rw [isC12On_iff]
  refine ⟨hb.continuousOn.comp hsnd (fun _ hp ↦ hp.2),
    fun _ _ ↦ differentiableOn_const _, fun _ _ ↦ hb0_diff, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact hb1_diff.congr fun x _ ↦ by rw [dx_def]
  · refine (continuousOn_const (c := (0 : E))).congr fun p _ ↦ ?_
    simp [Function.uncurry, dt_def]
  · refine (hb1.continuousOn.comp hsnd (fun _ hp ↦ hp.2)).congr fun p _ ↦ ?_
    simp only [Function.uncurry, Function.comp_apply]; rw [dx_def]
  · refine (hb2_cont.comp hsnd (fun _ hp ↦ hp.2)).congr fun p _ ↦ ?_
    simp only [Function.uncurry, Function.comp_apply, dxx_def]
    exact derivWithin_congr (fun y _ ↦ by rw [dx_def]) (by rw [dx_def])

section Complete

variable [CompleteSpace E]

private lemma eq_taylor_of_iteratedDerivWithin_eq_zero {T : ℝ} (hT : 0 < T)
    {m : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ m f (Icc 0 T))
    (h0 : ∀ t ∈ Icc 0 T, iteratedDerivWithin m f (Icc 0 T) t = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    f t = ∑ j ∈ Finset.range m,
      (t ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Icc 0 T) 0 := by
  induction m generalizing f t with
  | zero => simpa using h0 t ht
  | succ m ih =>
      have hf' : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) f (Icc 0 T) := by simpa using hf
      have hsucc := (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hT)).mp hf'
      let g := derivWithin f (Icc 0 T)
      have hg_cd : ContDiffOn ℝ m g (Icc 0 T) := hsucc.2.2
      have hg_0 : ∀ τ ∈ Icc 0 T, iteratedDerivWithin m g (Icc 0 T) τ = 0 := fun τ hτ ↦ by
        simpa only [iteratedDerivWithin_succ'] using h0 τ hτ
      have hftc : ∫ τ in (0 : ℝ)..t, g τ = f t - f 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
          (hf.continuousOn.mono (Icc_subset_Icc_right ht.2)) ?_
          ((hg_cd.continuousOn.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        intro τ hτ
        have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
        exact (hsucc.1 τ hτT).hasDerivWithinAt.mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT_of_mem ⟨hτ.1.le, hτ.2.trans_le ht.2⟩)
      have hint_poly : ∫ τ in (0 : ℝ)..t, g τ = ∑ j ∈ Finset.range m,
          (t ^ (j + 1) / ((j + 1).factorial : ℝ)) •
            iteratedDerivWithin (j + 1) f (Icc 0 T) 0 := by
        have hcongr : ∀ τ ∈ uIcc (0 : ℝ) t, g τ = ∑ j ∈ Finset.range m,
            (τ ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j g (Icc 0 T) 0 := by
          intro τ hτ; rw [uIcc_of_le ht.1] at hτ
          exact ih hg_cd hg_0 ⟨hτ.1, hτ.2.trans ht.2⟩
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, integral_pow,
            zero_pow (Nat.succ_ne_zero j), sub_zero, div_div, mul_comm (j + 1 : ℝ),
            show (j.factorial : ℝ) * ((j : ℝ) + 1) = ((j + 1).factorial : ℝ) by
              rw [Nat.factorial_succ]; push_cast; ring,
            ← iteratedDerivWithin_succ']
        · intro j _
          exact (((continuousOn_id.pow j).div_const _).smul continuousOn_const).intervalIntegrable
      have hft_eq : f t = f 0 + ∫ τ in (0 : ℝ)..t, g τ := by rw [hftc]; abel
      rw [hft_eq, hint_poly, Finset.sum_range_succ']
      simp [add_comm]

private lemma timeInt_constTime {b : ℝ → E} (k : ℕ) (t x : ℝ) :
    timeInt k (fun _ y ↦ b y) t x = (t ^ k / (k.factorial : ℝ)) • b x := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
      simp only [timeInt_succ, ih]
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, integral_pow,
        zero_pow (Nat.succ_ne_zero k), sub_zero, div_div, mul_comm (k + 1 : ℝ),
        show (k.factorial : ℝ) * ((k : ℝ) + 1) = ((k + 1).factorial : ℝ) by
          rw [Nat.factorial_succ]; push_cast; ring]

/-- Smoothness in time of `timeInt k` applied to a time-independent function `(t, y) ↦ b y`. -/
theorem contDiffOn_timeInt_constTime (T : ℝ) (b : ℝ → E) (k m : ℕ) (x : ℝ) :
    ContDiffOn ℝ m (fun t ↦ timeInt k (fun _ y ↦ b y) t x) (Icc 0 T) := by
  have hfun : (fun t ↦ timeInt k (fun _ y ↦ b y) t x) =
      fun t ↦ (t ^ k / (k.factorial : ℝ)) • b x := funext fun t ↦ timeInt_constTime k t x
  rw [hfun]
  exact (((contDiff_id.pow k).div_const _).smul_const (b x)).contDiffOn

/-- Explicit iterated time derivative of `timeInt k` on a time-independent function. -/
theorem iteratedTimeDeriv_timeInt_constTime {T ℓ : ℝ} (hT : 0 < T)
    {b : ℝ → E} (hb : ContinuousOn b (Icc 0 ℓ)) (k j : ℕ) {t x : ℝ}
    (ht : t ∈ Icc 0 T) (hx : x ∈ Icc 0 ℓ) :
    iteratedTimeDeriv T j (timeInt k (fun _ y ↦ b y)) t x =
      if j ≤ k then timeInt (k - j) (fun _ y ↦ b y) t x else 0 := by
  have hcb : ContinuousOn (Function.uncurry (fun _ y ↦ b y)) (Icc 0 T ×ˢ Icc 0 ℓ) :=
    hb.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  split_ifs with hjk
  · exact iteratedTimeDeriv_timeInt hT hcb hjk ht hx
  · have hkj : k + 1 ≤ j := Nat.lt_of_not_ge hjk
    have heq_all : ∀ r : ℕ, ∀ τ ∈ Icc 0 T, ∀ y ∈ Icc 0 ℓ,
        iteratedTimeDeriv T (k + 1 + r) (timeInt k (fun _ z ↦ b z)) τ y = 0 := by
      intro r
      induction r with
      | zero =>
          intro τ hτ y hy
          rw [Nat.add_zero, iteratedTimeDeriv_succ]
          have hc : dt T (iteratedTimeDeriv T k (timeInt k (fun _ z ↦ b z))) τ y =
              dt T (fun _ z ↦ b z) τ y :=
            dt_congr_Icc (fun s hs z hz ↦ by
              simpa using iteratedTimeDeriv_timeInt hT hcb le_rfl hs hz) hτ hy
          simp [hc, dt_def]
      | succ r ih =>
          intro τ hτ y hy
          rw [← Nat.add_assoc, iteratedTimeDeriv_succ]
          exact (dt_congr_Icc (fun s hs z hz ↦ ih s hs z hz) hτ hy).trans (dt_zero T τ y)
    have hr := heq_all (j - (k + 1)) t ht x hx
    rwa [Nat.add_sub_cancel' hkj] at hr

/-- Taylor/time-integral decomposition of `u` on `[0, T] × [0, ℓ]` with `C²([0, ℓ]; E)` spatial
regularity of the initial time-derivative slices `iteratedTimeDeriv T k u 0` for `k < m`. -/
theorem vandermonde_decompose {T ℓ : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {m : ℕ} {u : ℝ → ℝ → E}
    (hu : IsC12On T ℓ u)
    (hut : ∀ x ∈ Icc 0 ℓ, ContDiffOn ℝ m (fun t ↦ u t x) (Icc 0 T))
    (hum : IsC12On T ℓ (iteratedTimeDeriv T m u)) :
    (∀ k < m, ContDiffOn ℝ 2 (fun x ↦ iteratedTimeDeriv T k u 0 x) (Icc 0 ℓ)) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ, u t x =
      timeInt m (iteratedTimeDeriv T m u) t x +
        ∑ k : Fin m, timeInt k.1 (fun _ y ↦ iteratedTimeDeriv T k.1 u 0 y) t x) := by
  let v := iteratedTimeDeriv T m u
  let p : ℝ → ℝ → E := u - timeInt m v
  have hp_c12 : IsC12On T ℓ p := hu.sub hT hℓ (hum.timeInt hT hℓ m)
  have hp_poly : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc 0 ℓ,
      p t x = ∑ k ∈ Finset.range m,
        (t ^ k / (k.factorial : ℝ)) • iteratedTimeDeriv T k u 0 x := by
    intro t ht x hx
    have h1 : ContDiffOn ℝ m (fun τ ↦ u τ x) (Icc 0 T) := hut x hx
    have h2 : ContDiffOn ℝ m (fun τ ↦ timeInt m v τ x) (Icc 0 T) :=
      contDiffOn_timeInt hT hum.continuousOn m hx
    have hm0 : ∀ τ ∈ Icc 0 T, iteratedDerivWithin m (fun s ↦ p s x) (Icc 0 T) τ = 0 := by
      intro τ hτ
      have heq_sub : (fun s ↦ p s x) = (fun s ↦ u s x) - (fun s ↦ timeInt m v s x) := rfl
      rw [heq_sub, iteratedDerivWithin_sub hτ (uniqueDiffOn_Icc hT) (h1 τ hτ) (h2 τ hτ),
        ← iteratedTimeDeriv_eq_iteratedDerivWithin, ← iteratedTimeDeriv_eq_iteratedDerivWithin,
        iteratedTimeDeriv_timeInt hT hum.continuousOn le_rfl hτ hx]
      simp
    have hp_tay := eq_taylor_of_iteratedDerivWithin_eq_zero hT (h1.sub h2) hm0 ht
    have hp_val : p t x = u t x - timeInt m v t x := rfl
    rw [hp_val, hp_tay]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
    have heq_sub : (fun x_1 ↦ u x_1 x - timeInt m v x_1 x) =
        (fun s ↦ u s x) - (fun s ↦ timeInt m v s x) := rfl
    rw [heq_sub, iteratedDerivWithin_sub h0T (uniqueDiffOn_Icc hT)
      ((h1.of_le (Nat.cast_le.mpr hkm.le)) 0 h0T) ((h2.of_le (Nat.cast_le.mpr hkm.le)) 0 h0T),
      ← iteratedTimeDeriv_eq_iteratedDerivWithin, ← iteratedTimeDeriv_eq_iteratedDerivWithin,
      iteratedTimeDeriv_timeInt hT hum.continuousOn hkm.le h0T hx]
    obtain ⟨r, hr⟩ : ∃ r, m - k = r + 1 := ⟨m - k - 1, by omega⟩
    rw [hr, timeInt_succ_zero, sub_zero]
  refine ⟨contDiffOn_vandermonde_coeffs hT hℓ hp_c12 hp_poly, fun t ht x hx ↦ ?_⟩
  rw [show u t x = timeInt m v t x + p t x by simp [p], hp_poly t ht x hx,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ (timeInt_constTime k.1 t x).symm

end Complete

end VandermondeDecomposition

end Papers.arxiv_2407_12205
