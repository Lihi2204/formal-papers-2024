module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Mo, He Wang, "The distributed
   biased min-consensus protocol revisited: pre-specified finite time control strategies and
   small-gain based analysis", arXiv:2405.08599 (v1), https://arxiv.org/abs/2405.08599. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Carathéodory Solutions and Comparison Lemmas

This module develops global existence, uniqueness, and differential-inequality comparison lemmas
for Carathéodory solutions of non-autonomous ordinary differential equations on `[0, ∞)` in a
Banach space, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2405_08599.IsCaratheodorySol`: Carathéodory integral solution on `[0, ∞)`.

## Main results

* `isCaratheodorySol_of_hasDerivWithinAt`: classical-to-Carathéodory bridge.
* `eqOn_of_isCaratheodorySol`: global uniqueness under a uniform Lipschitz condition.
* `exists_isCaratheodorySol`: global existence via Banach fixed-point stepping and gluing.
* `IsCaratheodorySol.absolutelyContinuousOnInterval`, `IsCaratheodorySol.ae_hasDerivAt`,
  `absolutelyContinuousOnInterval_comp_lipschitz`,
  `absolutelyContinuousOnInterval_ae_hasDerivAt_deriv`,
  `IsCaratheodorySol.ae_hasDerivAt_comp_lipschitz`, `IsCaratheodorySol.eval_const_of_zero`:
  absolute continuity, a.e. differentiability, and coordinate-invariance properties.
* `nonpos_of_ac_ae_deriv_nonpos_when_pos`, `le_mul_exp_add_of_ac_imp`: comparison principles for
  absolutely continuous real-valued functions.
-/

public section

namespace Papers.arxiv_2405_08599

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

/-! ### Carathéodory solution predicate and basic API -/

/-- A function `e : ℝ → E` is a Carathéodory solution on `[0, ∞)` to `e'(t) = F(e(t), u(t))`
with initial value `e₀` if it is continuous on `[0, ∞)`, the vector field `s ↦ F (e s) (u s)`
is interval-integrable on `[0, t]` for every `t ≥ 0`, and `e t = e₀ + ∫ s in 0..t, F (e s) (u s)`
for every `t ≥ 0`. -/
structure IsCaratheodorySol {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → U → E) (u : ℝ → U) (e₀ : E) (e : ℝ → E) : Prop where
  /-- The trajectory is continuous on `[0, ∞)`. -/
  continuousOn : ContinuousOn e (Set.Ici 0)
  /-- The vector field along the trajectory is interval-integrable on `[0, t]` for `t ≥ 0`. -/
  intervalIntegrable : ∀ {t : ℝ}, 0 ≤ t →
    IntervalIntegrable (fun s ↦ F (e s) (u s)) MeasureTheory.volume 0 t
  /-- The trajectory satisfies the Volterra integral equation on `[0, ∞)`. -/
  eq_add_integral : ∀ {t : ℝ}, 0 ≤ t →
    e t = e₀ + ∫ s in (0 : ℝ)..t, F (e s) (u s)

/-- Characterization of `IsCaratheodorySol`. -/
@[grind =]
lemma isCaratheodorySol_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → U → E) (u : ℝ → U) (e₀ : E) (e : ℝ → E) :
    IsCaratheodorySol F u e₀ e ↔
      ContinuousOn e (Set.Ici 0) ∧
      (∀ t ≥ 0, IntervalIntegrable (fun s ↦ F (e s) (u s)) MeasureTheory.volume 0 t) ∧
      (∀ t ≥ 0, e t = e₀ + ∫ s in (0 : ℝ)..t, F (e s) (u s)) :=
  ⟨fun h ↦ ⟨h.continuousOn, fun _ ht ↦ h.intervalIntegrable ht, fun _ ht ↦ h.eq_add_integral ht⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun ht ↦ h2 _ ht, fun ht ↦ h3 _ ht⟩⟩

/-- A Carathéodory solution satisfies the initial condition `e 0 = e₀`. -/
theorem IsCaratheodorySol.init {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → U → E} {u : ℝ → U} {e₀ : E} {e : ℝ → E}
    (h : IsCaratheodorySol F u e₀ e) : e 0 = e₀ := by
  have h0 := h.eq_add_integral le_rfl
  simp only [intervalIntegral.integral_same, add_zero] at h0
  exact h0

/-- Increments of a Carathéodory solution between `a ≥ 0` and `b ≥ 0` equal the interval
integral of the vector field. -/
theorem IsCaratheodorySol.sub_eq_integral {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → U → E} {u : ℝ → U} {e₀ : E} {e : ℝ → E}
    (h : IsCaratheodorySol F u e₀ e) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    e b - e a = ∫ s in a..b, F (e s) (u s) := by
  have hint_ab : IntervalIntegrable (fun s ↦ F (e s) (u s)) volume a b :=
    (h.intervalIntegrable ha).symm.trans (h.intervalIntegrable hb)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable ha) hint_ab
  rw [h.eq_add_integral hb, h.eq_add_integral ha, ← hadj]
  abel

/-! ### Classical-to-Carathéodory bridge -/

/-- A function differentiable within `[0, ∞)` with interval-integrable derivative `F (e t) (u t)`
is a Carathéodory solution with initial condition `e 0`. -/
theorem isCaratheodorySol_of_hasDerivWithinAt {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → U → E} {u : ℝ → U} {e : ℝ → E}
    (he_deriv : ∀ t ≥ 0, HasDerivWithinAt e (F (e t) (u t)) (Set.Ici 0) t)
    (he_int : ∀ t ≥ 0, IntervalIntegrable (fun s ↦ F (e s) (u s)) MeasureTheory.volume 0 t) :
    IsCaratheodorySol F u (e 0) e := by
  have hcont : ContinuousOn e (Set.Ici 0) :=
    fun t ht ↦ (he_deriv t ht).continuousWithinAt
  refine ⟨hcont, fun ht ↦ he_int _ ht, fun ht ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hcont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (he_deriv s (le_of_lt hs.1)).hasDerivAt (Ici_mem_nhds hs.1))
    (he_int _ ht)
  rw [hftc]
  abel

/-! ### Global uniqueness -/

/-- Global uniqueness of Carathéodory solutions on `[0, ∞)` under a uniform Lipschitz bound. -/
theorem eqOn_of_isCaratheodorySol {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → U → E} {u : ℝ → U} {e₀ : E} {e₁ e₂ : ℝ → E} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ t ≥ 0, ∀ x y : E, ‖F x (u t) - F y (u t)‖ ≤ L * ‖x - y‖)
    (he₁ : IsCaratheodorySol F u e₀ e₁) (he₂ : IsCaratheodorySol F u e₀ e₂) :
    Set.EqOn e₁ e₂ (Set.Ici 0) := by
  let δ : ℝ := 1 / (2 * L + 1)
  have hδ_pos : 0 < δ := by positivity
  have hLδ : L * δ ≤ 1 / 2 := by
    rw [show δ = 1 / (2 * L + 1) from rfl, mul_one_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hstep : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * δ), e₁ t = e₂ t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      rw [ht0, he₁.init, he₂.init]
    | succ n ih =>
      intro t ht
      by_cases htn : t ≤ (n : ℝ) * δ
      · exact ih t ⟨ht.1, htn⟩
      · set a : ℝ := (n : ℝ) * δ
        set b : ℝ := ((n + 1 : ℕ) : ℝ) * δ
        have ha : 0 ≤ a := by positivity
        have hab : a ≤ b := by
          have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
          nlinarith
        have hba : b - a = δ := by dsimp only [a, b]; push_cast; ring
        have hcont_norm : ContinuousOn (fun s ↦ ‖e₁ s - e₂ s‖) (Set.Icc a b) :=
          ((he₁.continuousOn.sub he₂.continuousOn).norm).mono
            (fun s hs ↦ ha.trans hs.1)
        obtain ⟨tmax, htmax_mem, htmax⟩ :=
          isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont_norm
        have hEq_a : e₁ a = e₂ a := ih a ⟨ha, le_rfl⟩
        have hbound : ‖e₁ tmax - e₂ tmax‖ ≤ L * δ * ‖e₁ tmax - e₂ tmax‖ := by
          have hsub : e₁ tmax - e₂ tmax =
              ∫ s in a..tmax, (F (e₁ s) (u s) - F (e₂ s) (u s)) := by
            have h1 := he₁.sub_eq_integral ha (ha.trans htmax_mem.1)
            have h2 := he₂.sub_eq_integral ha (ha.trans htmax_mem.1)
            have hi1 := (he₁.intervalIntegrable ha).symm.trans
              (he₁.intervalIntegrable (ha.trans htmax_mem.1))
            have hi2 := (he₂.intervalIntegrable ha).symm.trans
              (he₂.intervalIntegrable (ha.trans htmax_mem.1))
            rw [intervalIntegral.integral_sub hi1 hi2, ← h1, ← h2, hEq_a]
            abel
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
            (C := L * ‖e₁ tmax - e₂ tmax‖)
            (f := fun s ↦ F (e₁ s) (u s) - F (e₂ s) (u s))
            (a := a) (b := tmax) fun s hs ↦ by
              rw [uIoc_of_le htmax_mem.1] at hs
              have hs_mem : s ∈ Set.Icc a b := ⟨le_of_lt hs.1, hs.2.trans htmax_mem.2⟩
              calc ‖F (e₁ s) (u s) - F (e₂ s) (u s)‖
                  ≤ L * ‖e₁ s - e₂ s‖ := hLip s (ha.trans hs_mem.1) _ _
                _ ≤ L * ‖e₁ tmax - e₂ tmax‖ := mul_le_mul_of_nonneg_left (htmax hs_mem) hL
          have habs : |tmax - a| ≤ δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr htmax_mem.1)]
            linarith [htmax_mem.2, hba]
          calc ‖e₁ tmax - e₂ tmax‖
              = ‖∫ s in a..tmax, (F (e₁ s) (u s) - F (e₂ s) (u s))‖ := by rw [hsub]
            _ ≤ L * ‖e₁ tmax - e₂ tmax‖ * |tmax - a| := hnorm
            _ ≤ L * ‖e₁ tmax - e₂ tmax‖ * δ :=
                mul_le_mul_of_nonneg_left habs (by positivity)
            _ = L * δ * ‖e₁ tmax - e₂ tmax‖ := by ring
        have hzero : ‖e₁ tmax - e₂ tmax‖ = 0 := by
          have h1 : ‖e₁ tmax - e₂ tmax‖ ≤ (1 / 2) * ‖e₁ tmax - e₂ tmax‖ :=
            hbound.trans (mul_le_mul_of_nonneg_right hLδ (norm_nonneg _))
          linarith [norm_nonneg (e₁ tmax - e₂ tmax)]
        have ht_mem : t ∈ Set.Icc a b := ⟨le_of_not_ge htn, ht.2⟩
        have hnorm_t : ‖e₁ t - e₂ t‖ ≤ 0 := hzero ▸ htmax ht_mem
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_t)
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  have ht_le : t ≤ (n : ℝ) * δ := by
    have := (div_lt_iff₀ hδ_pos).mp hn
    linarith
  exact hstep n t ⟨ht, ht_le⟩

/-! ### Global existence via Picard stepping and gluing -/

private lemma intervalIntegrable_of_continuousOn_lip {E U : Type*}
    [NormedAddCommGroup E]
    {F : E → U → E} {u : ℝ → U} {L M : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ t ≥ 0, ∀ x y : E, ‖F x (u t) - F y (u t)‖ ≤ L * ‖x - y‖)
    (hZero : ∀ t ≥ 0, ‖F 0 (u t)‖ ≤ M)
    (hMeas : ∀ (f : ℝ → E), ContinuousOn f (Set.Ici 0) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      MeasureTheory.AEStronglyMeasurable (fun s ↦ F (f s) (u s))
        (MeasureTheory.volume.restrict (Set.uIoc a b)))
    {f : ℝ → E} (hf : ContinuousOn f (Set.Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ F (f s) (u s)) MeasureTheory.volume a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono (fun s (hs : s ∈ Set.Icc a b) ↦ ha.trans hs.1))
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hMeas f hf a b ha hab) (L * C + M) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [min_eq_left hab, max_eq_right hab] at hs
  have hs_icc : s ∈ Set.Icc a b := ⟨le_of_lt hs.1, hs.2⟩
  have h1 := hLip s (ha.trans hs_icc.1) (f s) 0
  rw [sub_zero] at h1
  calc ‖F (f s) (u s)‖
      = ‖(F (f s) (u s) - F 0 (u s)) + F 0 (u s)‖ := by rw [sub_add_cancel]
    _ ≤ ‖F (f s) (u s) - F 0 (u s)‖ + ‖F 0 (u s)‖ := norm_add_le _ _
    _ ≤ L * ‖f s‖ + M := add_le_add h1 (hZero s (ha.trans hs_icc.1))
    _ ≤ L * C + M := by gcongr; exact hC s hs_icc

private def clampIcc {a b : ℝ} (hab : a ≤ b) (s : ℝ) : Set.Icc a b :=
  ⟨max a (min b s), le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma continuous_clampIcc {a b : ℝ} (hab : a ≤ b) : Continuous (clampIcc hab) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

private lemma clampIcc_of_mem {a b : ℝ} (hab : a ≤ b) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    (clampIcc hab s : ℝ) = s := by
  simp [clampIcc, min_eq_right hs.2, max_eq_right hs.1]

private lemma exists_caratheodory_step {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → U → E} {u : ℝ → U} {L M : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ t ≥ 0, ∀ x y : E, ‖F x (u t) - F y (u t)‖ ≤ L * ‖x - y‖)
    (hZero : ∀ t ≥ 0, ‖F 0 (u t)‖ ≤ M)
    (hMeas : ∀ (f : ℝ → E), ContinuousOn f (Set.Ici 0) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      MeasureTheory.AEStronglyMeasurable (fun s ↦ F (f s) (u s))
        (MeasureTheory.volume.restrict (Set.uIoc a b)))
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hLδ : L * δ ≤ 1 / 2) (y₀ : E) :
    ∃ g : ℝ → E, Continuous g ∧
      g a = y₀ ∧
      IntervalIntegrable (fun s ↦ F (g s) (u s)) MeasureTheory.volume a (a + δ) ∧
      ∀ t ∈ Set.Icc a (a + δ), g t = y₀ + ∫ s in a..t, F (g s) (u s) := by
  have hab : a ≤ a + δ := by linarith
  let ext : (Set.Icc a (a + δ) →ᵇ E) → (ℝ → E) := fun f s ↦ f (clampIcc hab s)
  have hext_cont : ∀ f : Set.Icc a (a + δ) →ᵇ E, Continuous (ext f) := fun f ↦
    f.continuous.comp (continuous_clampIcc hab)
  have hext_int : ∀ f : Set.Icc a (a + δ) →ᵇ E,
      IntervalIntegrable (fun s ↦ F (ext f s) (u s)) volume a (a + δ) := fun f ↦
    intervalIntegrable_of_continuousOn_lip hL hLip hZero hMeas (hext_cont f).continuousOn ha hab
  let T : (Set.Icc a (a + δ) →ᵇ E) → (Set.Icc a (a + δ) →ᵇ E) := fun f ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ y₀ + ∫ s in a..(t : ℝ), F (ext f s) (u s), by
        have hprim := intervalIntegral.continuousOn_primitive_interval' (hext_int f) left_mem_uIcc
        have hsub :
            Continuous (fun t : Set.Icc a (a + δ) ↦ ∫ s in a..(t : ℝ), F (ext f s) (u s)) :=
          hprim.comp_continuous continuous_subtype_val (fun t ↦ by
            rw [uIcc_of_le hab]; exact t.2)
        exact continuous_const.add hsub⟩
  have hT_contr : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
    rw [show ((1 / 2 : NNReal) : ℝ) = 1 / 2 by norm_num,
      BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    change dist (y₀ + ∫ s in a..(t : ℝ), F (ext f₁ s) (u s))
      (y₀ + ∫ s in a..(t : ℝ), F (ext f₂ s) (u s)) ≤ (1 / 2 : ℝ) * dist f₁ f₂
    rw [dist_add_left, dist_eq_norm]
    have hi1 :=
      (hext_int f₁).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact t.2))
    have hi2 :=
      (hext_int f₂).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact t.2))
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := L * dist f₁ f₂)
      (f := fun s ↦ F (ext f₁ s) (u s) - F (ext f₂ s) (u s)) (a := a) (b := t) fun s hs ↦ by
        rw [uIoc_of_le t.2.1] at hs
        calc ‖F (ext f₁ s) (u s) - F (ext f₂ s) (u s)‖
            ≤ L * ‖ext f₁ s - ext f₂ s‖ := hLip s (ha.trans (le_of_lt hs.1)) _ _
          _ = L * dist (f₁ (clampIcc hab s)) (f₂ (clampIcc hab s)) := by rw [dist_eq_norm]
          _ ≤ L * dist f₁ f₂ := mul_le_mul_of_nonneg_left
              (BoundedContinuousFunction.dist_coe_le_dist _) hL
    have habs : |(t : ℝ) - a| ≤ δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]
      linarith [t.2.2]
    calc ‖∫ s in a..(t : ℝ), (F (ext f₁ s) (u s) - F (ext f₂ s) (u s))‖
        ≤ L * dist f₁ f₂ * |(t : ℝ) - a| := hnorm
      _ ≤ L * dist f₁ f₂ * δ := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = (L * δ) * dist f₁ f₂ := by ring
      _ ≤ (1 / 2 : ℝ) * dist f₁ f₂ := mul_le_mul_of_nonneg_right hLδ dist_nonneg
  let f₀ : Set.Icc a (a + δ) →ᵇ E := BoundedContinuousFunction.const _ y₀
  obtain ⟨f, hf_fix, _, _⟩ := hT_contr.exists_fixedPoint f₀ (edist_ne_top _ _)
  refine ⟨ext f, hext_cont f, ?_, hext_int f, fun t ht ↦ ?_⟩
  · have hfix_a := DFunLike.congr_fun hf_fix ⟨a, le_rfl, hab⟩
    change y₀ + ∫ s in a..a, F (ext f s) (u s) = f ⟨a, le_rfl, hab⟩ at hfix_a
    simp only [intervalIntegral.integral_same, add_zero] at hfix_a
    have hca : clampIcc hab a = ⟨a, le_rfl, hab⟩ :=
      Subtype.ext (clampIcc_of_mem hab ⟨le_rfl, hab⟩)
    simp only [ext, hca, ← hfix_a]
  · have hfix_t := DFunLike.congr_fun hf_fix ⟨t, ht⟩
    change y₀ + ∫ s in a..t, F (ext f s) (u s) = f ⟨t, ht⟩ at hfix_t
    have hct : clampIcc hab t = ⟨t, ht⟩ := Subtype.ext (clampIcc_of_mem hab ht)
    simp only [ext, hct, ← hfix_t]

/-- Global existence of Carathéodory solutions on `[0, ∞)` under uniform Lipschitz, growth,
and measurability hypotheses. -/
theorem exists_isCaratheodorySol {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → U → E) (u : ℝ → U) {L M : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ t ≥ 0, ∀ x y : E, ‖F x (u t) - F y (u t)‖ ≤ L * ‖x - y‖)
    (hZero : ∀ t ≥ 0, ‖F 0 (u t)‖ ≤ M)
    (hMeas : ∀ (f : ℝ → E), ContinuousOn f (Set.Ici 0) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      MeasureTheory.AEStronglyMeasurable (fun s ↦ F (f s) (u s))
        (MeasureTheory.volume.restrict (Set.uIoc a b)))
    (e₀ : E) :
    ∃ e : ℝ → E, IsCaratheodorySol F u e₀ e := by
  let δ : ℝ := 1 / (2 * L + 1)
  have hδ_pos : 0 < δ := by positivity
  have hLδ : L * δ ≤ 1 / 2 := by
    rw [show δ = 1 / (2 * L + 1) from rfl, mul_one_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let StepData (n : ℕ) (y₀ : E) :=
    { g : ℝ → E // Continuous g ∧ g ((n : ℝ) * δ) = y₀ ∧
      IntervalIntegrable (fun s ↦ F (g s) (u s)) volume ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) ∧
      ∀ t ∈ Set.Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
        g t = y₀ + ∫ s in ((n : ℝ) * δ)..t, F (g s) (u s) }
  have mkStep : ∀ (n : ℕ) (y₀ : E), Nonempty (StepData n y₀) := fun n y₀ ↦ by
    have hsucc : ((n + 1 : ℕ) : ℝ) * δ = (n : ℝ) * δ + δ := by push_cast; ring
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ :=
      exists_caratheodory_step hL hLip hZero hMeas (by positivity : 0 ≤ (n : ℝ) * δ)
        hδ_pos hLδ y₀
    exact ⟨⟨g, hg1, hg2, hsucc ▸ hg3, hsucc ▸ hg4⟩⟩
  let seq : ℕ → (ℝ → E) := Nat.rec (motive := fun _ ↦ ℝ → E)
    (Classical.choice (mkStep 0 e₀)).1
    (fun n prev ↦ (Classical.choice (mkStep (n + 1) (prev (((n + 1 : ℕ) : ℝ) * δ)))).1)
  have hseq0 : seq 0 = (Classical.choice (mkStep 0 e₀)).1 := rfl
  have hseqS : ∀ n : ℕ, seq (n + 1) =
      (Classical.choice (mkStep (n + 1) (seq n (((n + 1 : ℕ) : ℝ) * δ)))).1 :=
    fun _ ↦ rfl
  have hseq_cont : ∀ n : ℕ, Continuous (seq n) := fun n ↦ by
    cases n with
    | zero => rw [hseq0]; exact (Classical.choice (mkStep 0 e₀)).2.1
    | succ n =>
      rw [hseqS]
      exact (Classical.choice (mkStep (n + 1) (seq n (((n + 1 : ℕ) : ℝ) * δ)))).2.1
  have hseq_init0 : seq 0 0 = e₀ := by
    rw [hseq0]
    simpa only [Nat.cast_zero, zero_mul] using (Classical.choice (mkStep 0 e₀)).2.2.1
  have hseq_match : ∀ n : ℕ,
      seq (n + 1) (((n + 1 : ℕ) : ℝ) * δ) = seq n (((n + 1 : ℕ) : ℝ) * δ) := by
    intro n
    rw [hseqS]
    exact (Classical.choice (mkStep (n + 1) (seq n (((n + 1 : ℕ) : ℝ) * δ)))).2.2.1
  have hseq_int : ∀ n : ℕ, IntervalIntegrable (fun s ↦ F (seq n s) (u s)) volume
      ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) := fun n ↦ by
    cases n with
    | zero => rw [hseq0]; exact (Classical.choice (mkStep 0 e₀)).2.2.2.1
    | succ n =>
      rw [hseqS]
      exact (Classical.choice (mkStep (n + 1) (seq n (((n + 1 : ℕ) : ℝ) * δ)))).2.2.2.1
  have hseq_eq : ∀ n : ℕ, ∀ t ∈ Set.Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      seq n t = seq n ((n : ℝ) * δ) + ∫ s in ((n : ℝ) * δ)..t, F (seq n s) (u s) :=
    fun n t ht ↦ by
      cases n with
      | zero =>
        rw [hseq0]
        simpa only [Nat.cast_zero, zero_mul, ← hseq0, hseq_init0] using
          (Classical.choice (mkStep 0 e₀)).2.2.2.2 t ht
      | succ n =>
        rw [hseqS]
        have h :=
          (Classical.choice (mkStep (n + 1) (seq n (((n + 1 : ℕ) : ℝ) * δ)))).2.2.2.2 t ht
        rw [← hseqS n] at h
        rwa [← hseq_match n] at h
  let e : ℝ → E := fun t ↦ seq (Nat.floor (t / δ)) t
  have he_on : ∀ n : ℕ, Set.EqOn e (seq n) (Set.Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) := by
    intro n t ht
    by_cases hlt : t < ((n + 1 : ℕ) : ℝ) * δ
    · have hfl : Nat.floor (t / δ) = n := by
        rw [Nat.floor_eq_iff (div_nonneg ((by positivity : (0 : ℝ) ≤ (n : ℝ) * δ).trans ht.1)
          hδ_pos.le)]
        push_cast at hlt
        exact ⟨(le_div_iff₀ hδ_pos).mpr ht.1, (div_lt_iff₀ hδ_pos).mpr hlt⟩
      dsimp only [e]
      rw [hfl]
    · have hteq : t = ((n + 1 : ℕ) : ℝ) * δ := le_antisymm ht.2 (le_of_not_gt hlt)
      have hfl : Nat.floor (t / δ) = n + 1 := by
        rw [hteq, mul_div_cancel_right₀ _ hδ_pos.ne', Nat.floor_natCast]
      dsimp only [e]
      rw [hfl, hteq, hseq_match n]
  have hind : ∀ n : ℕ, ContinuousOn e (Set.Icc 0 ((n : ℝ) * δ)) ∧
      IntervalIntegrable (fun s ↦ F (e s) (u s)) volume 0 ((n : ℝ) * δ) ∧
      e ((n : ℝ) * δ) = e₀ + ∫ s in (0 : ℝ)..((n : ℝ) * δ), F (e s) (u s) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, by simp, ?_⟩
      · intro x hx
        have hx0 : x = 0 := le_antisymm (by simpa using hx.2) hx.1
        subst hx0
        simp
      · simp [e, hseq_init0]
    | succ n ih =>
      have ha : (0 : ℝ) ≤ (n : ℝ) * δ := by positivity
      have hab : (n : ℝ) * δ ≤ ((n + 1 : ℕ) : ℝ) * δ := by
        have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        nlinarith
      have hcont_seg : ContinuousOn e (Set.Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) :=
        (hseq_cont n).continuousOn.congr (he_on n)
      have hunion :
          Set.Icc (0 : ℝ) ((n : ℝ) * δ) ∪ Set.Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) =
            Set.Icc 0 (((n + 1 : ℕ) : ℝ) * δ) :=
        Icc_union_Icc_eq_Icc ha hab
      have hcont_next : ContinuousOn e (Set.Icc 0 (((n + 1 : ℕ) : ℝ) * δ)) := by
        rw [← hunion]
        exact ih.1.union_of_isClosed hcont_seg isClosed_Icc isClosed_Icc
      have hint_seg : IntervalIntegrable (fun s ↦ F (e s) (u s)) volume
          ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) := by
        refine (hseq_int n).congr fun s hs ↦ ?_
        rw [uIoc_of_le hab] at hs
        rw [he_on n ⟨le_of_lt hs.1, hs.2⟩]
      have hint_next :
          IntervalIntegrable (fun s ↦ F (e s) (u s)) volume 0 (((n + 1 : ℕ) : ℝ) * δ) :=
        ih.2.1.trans hint_seg
      have heq_seg : ∫ s in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), F (e s) (u s) =
          ∫ s in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), F (seq n s) (u s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hab] at hs
        rw [he_on n hs]
      have heq_next : e (((n + 1 : ℕ) : ℝ) * δ) =
          e₀ + ∫ s in (0 : ℝ)..(((n + 1 : ℕ) : ℝ) * δ), F (e s) (u s) := by
        rw [he_on n ⟨hab, le_rfl⟩, hseq_eq n _ ⟨hab, le_rfl⟩, ← he_on n ⟨le_rfl, hab⟩,
          ih.2.2, ← heq_seg, add_assoc,
          intervalIntegral.integral_add_adjacent_intervals ih.2.1 hint_seg]
      exact ⟨hcont_next, hint_next, heq_next⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    have ht_lt : t < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn
    have hmem : Set.Icc (0 : ℝ) ((n : ℝ) * δ) ∈ 𝓝[Set.Ici 0] t := by
      refine mem_nhdsWithin.mpr ⟨Set.Iio ((n : ℝ) * δ), isOpen_Iio, ht_lt, ?_⟩
      intro x hx
      exact ⟨hx.2, le_of_lt hx.1⟩
    exact ((hind n).1 t ⟨ht, ht_lt.le⟩).mono_of_mem_nhdsWithin hmem
  · intro t ht
    set n := Nat.floor (t / δ)
    have hnt1 : (n : ℝ) * δ ≤ t := (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg ht hδ_pos.le))
    have hnt2 : t ≤ ((n + 1 : ℕ) : ℝ) * δ := by
      have := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (t / δ))
      push_cast; linarith
    have hint_seg : IntervalIntegrable (fun s ↦ F (e s) (u s)) volume ((n : ℝ) * δ) t := by
      refine ((hseq_int n).mono_set (uIcc_subset_uIcc_left ?_)).congr fun s hs ↦ ?_
      · rw [uIcc_of_le (by push_cast; linarith)]; exact ⟨hnt1, hnt2⟩
      · rw [uIoc_of_le hnt1] at hs
        rw [he_on n ⟨le_of_lt hs.1, hs.2.trans hnt2⟩]
    exact (hind n).2.1.trans hint_seg
  · intro t ht
    set n := Nat.floor (t / δ)
    have hnt1 : (n : ℝ) * δ ≤ t := (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg ht hδ_pos.le))
    have hnt2 : t ≤ ((n + 1 : ℕ) : ℝ) * δ := by
      have := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (t / δ))
      push_cast; linarith
    have hab : (n : ℝ) * δ ≤ ((n + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
    have hint_seg : IntervalIntegrable (fun s ↦ F (e s) (u s)) volume ((n : ℝ) * δ) t := by
      refine ((hseq_int n).mono_set (uIcc_subset_uIcc_left ?_)).congr fun s hs ↦ ?_
      · rw [uIcc_of_le hab]; exact ⟨hnt1, hnt2⟩
      · rw [uIoc_of_le hnt1] at hs
        rw [he_on n ⟨le_of_lt hs.1, hs.2.trans hnt2⟩]
    have heq_seg : ∫ s in ((n : ℝ) * δ)..t, F (e s) (u s) =
        ∫ s in ((n : ℝ) * δ)..t, F (seq n s) (u s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hnt1] at hs
      rw [he_on n ⟨hs.1, hs.2.trans hnt2⟩]
    rw [he_on n ⟨hnt1, hnt2⟩, hseq_eq n t ⟨hnt1, hnt2⟩, ← he_on n ⟨le_rfl, hab⟩,
      (hind n).2.2, ← heq_seg, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (hind n).2.1 hint_seg]

/-! ### Absolute continuity, a.e. differentiability, and comparison lemmas -/

/-- Every Carathéodory solution is absolutely continuous on every compact subinterval `[a, b]`
of `[0, ∞)`. -/
theorem IsCaratheodorySol.absolutelyContinuousOnInterval {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → U → E} {u : ℝ → U} {e₀ : E} {e : ℝ → E}
    (he : IsCaratheodorySol F u e₀ e) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval e a b := by
  have hint : IntervalIntegrable (fun s ↦ F (e s) (u s)) volume a b :=
    (he.intervalIntegrable ha).symm.trans (he.intervalIntegrable (ha.trans hab))
  let g : ℝ → ℝ := fun x ↦ ∫ s in a..x, ‖F (e s) (u s)‖
  have hg_ac : AbsolutelyContinuousOnInterval g a b :=
    hint.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hg_ac ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hg_ac ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
  refine lt_of_le_of_lt ?_ (hbound E hE hlen)
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_mem := hE.1 i hi
  rw [uIcc_of_le hab] at hi_mem
  have hi1 : (E.2 i).1 ∈ Set.Icc a b := hi_mem.1
  have hi2 : (E.2 i).2 ∈ Set.Icc a b := hi_mem.2
  have h1_nn : 0 ≤ (E.2 i).1 := ha.trans hi1.1
  have h2_nn : 0 ≤ (E.2 i).2 := ha.trans hi2.1
  have hg_sub : g (E.2 i).2 - g (E.2 i).1 = ∫ s in (E.2 i).1..(E.2 i).2, ‖F (e s) (u s)‖ := by
    have hia := hint.norm.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact hi1))
    have hi12 := hint.norm.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le hab]; exact hi1) (by rw [uIcc_of_le hab]; exact hi2))
    have hadj := intervalIntegral.integral_add_adjacent_intervals hia hi12
    dsimp [g]
    linarith
  calc dist (e (E.2 i).1) (e (E.2 i).2)
      = ‖e (E.2 i).2 - e (E.2 i).1‖ := by rw [dist_comm, dist_eq_norm]
    _ = ‖∫ s in (E.2 i).1..(E.2 i).2, F (e s) (u s)‖ := by rw [he.sub_eq_integral h1_nn h2_nn]
    _ ≤ |∫ s in (E.2 i).1..(E.2 i).2, ‖F (e s) (u s)‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
    _ = dist (g (E.2 i).1) (g (E.2 i).2) := by
        rw [← hg_sub, dist_comm, Real.dist_eq]

/-- A Carathéodory solution is differentiable almost everywhere on `(0, T)` with derivative
`F (e t) (u t)`. -/
theorem IsCaratheodorySol.ae_hasDerivAt {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → U → E} {u : ℝ → U} {e₀ : E} {e : ℝ → E}
    (he : IsCaratheodorySol F u e₀ e) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo 0 T → HasDerivAt e (F (e t) (u t)) t := by
  filter_upwards [(he.intervalIntegrable hT).ae_hasDerivAt_integral] with t ht ht_mem
  have ht_uIcc : t ∈ uIcc 0 T := by
    rw [uIcc_of_le hT]; exact ⟨le_of_lt ht_mem.1, le_of_lt ht_mem.2⟩
  have hderiv : HasDerivAt (fun x ↦ e₀ + ∫ s in (0 : ℝ)..x, F (e s) (u s))
      (F (e t) (u t)) t :=
    (ht ht_uIcc 0 left_mem_uIcc).const_add e₀
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with x hx
  exact he.eq_add_integral (le_of_lt hx.1)

/-- Post-composition of an absolutely continuous function with a Lipschitz map is absolutely
continuous. -/
theorem absolutelyContinuousOnInterval_comp_lipschitz {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : ℝ → X} {g : X → Y}
    {K : NNReal} {a b : ℝ}
    (hg : LipschitzWith K g) (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (g ∘ f) a b :=
  hg.comp_absolutelyContinuousOnInterval hf

/-- An absolutely continuous real-valued function on `[a, b]` is differentiable almost
everywhere on `Set.Icc a b` with derivative `deriv φ s`. -/
theorem absolutelyContinuousOnInterval_ae_hasDerivAt_deriv {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : AbsolutelyContinuousOnInterval φ a b) :
    ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Icc a b)), HasDerivAt φ (deriv φ s) s := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hφ.ae_differentiableAt] with s hs hs_mem
  exact (hs (Set.Icc_subset_uIcc hs_mem)).hasDerivAt

/-- An absolutely continuous real-valued function on `uIcc a b` has `HasDerivAt φ (deriv φ s) s`
for almost every `s ∈ Set.Ioo a b`. -/
theorem absolutelyContinuousOnInterval_ae_hasDerivAt_deriv_Ioo {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : AbsolutelyContinuousOnInterval φ a b) :
    ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Ioo a b → HasDerivAt φ (deriv φ s) s := by
  filter_upwards [hφ.ae_differentiableAt] with s hs hs_mem
  exact (hs (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hs_mem))).hasDerivAt

/-- Post-composition of a Carathéodory solution with a globally Lipschitz map is absolutely
continuous on every compact subinterval `[a, b]` of `[0, ∞)`. -/
theorem IsCaratheodorySol.absolutelyContinuousOnInterval_comp_lipschitz {E U Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace Y]
    {F : E → U → E} {u : ℝ → U} {e₀ : E} {e : ℝ → E}
    (he : IsCaratheodorySol F u e₀ e) {g : E → Y} {K : NNReal} (hg : LipschitzWith K g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (g ∘ e) a b :=
  hg.comp_absolutelyContinuousOnInterval (he.absolutelyContinuousOnInterval ha hab)

/-- Post-composition of a Carathéodory solution with a globally Lipschitz real-valued map is
differentiable almost everywhere on `(0, T)` with derivative `deriv (g ∘ e) s`. -/
theorem IsCaratheodorySol.ae_hasDerivAt_comp_lipschitz {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → U → E} {u : ℝ → U} {e₀ : E} {e : ℝ → E}
    (he : IsCaratheodorySol F u e₀ e) {g : E → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Ioo 0 T →
      HasDerivAt (g ∘ e) (deriv (g ∘ e) s) s :=
  absolutelyContinuousOnInterval_ae_hasDerivAt_deriv_Ioo
    (he.absolutelyContinuousOnInterval_comp_lipschitz hg le_rfl hT)

/-- If `φ : ℝ → ℝ` is differentiable at `s` and has right-hand derivative `d` on `Set.Ioi s`,
then `deriv φ s = d`. -/
theorem deriv_eq_of_hasDerivAt_of_hasDerivWithinAt_Ioi {φ : ℝ → ℝ} {d s : ℝ}
    (h1 : HasDerivAt φ (deriv φ s) s) (h2 : HasDerivWithinAt φ d (Set.Ioi s) s) :
    deriv φ s = d :=
  (h1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi s)).symm.trans
    (h2.derivWithin (uniqueDiffWithinAt_Ioi s))

/-- If the `i`-th coordinate of the vector field vanishes along a Carathéodory solution, then the
`i`-th coordinate of the solution remains constant on `[0, ∞)`. -/
theorem IsCaratheodorySol.eval_const_of_zero {V U : Type*} [Fintype V]
    {F : (V → ℝ) → U → (V → ℝ)} {u : ℝ → U} {e₀ : V → ℝ} {e : ℝ → (V → ℝ)}
    (he : IsCaratheodorySol F u e₀ e) {i : V}
    (hzero : ∀ t ≥ 0, F (e t) (u t) i = 0) :
    ∀ t ≥ 0, e t i = e₀ i := by
  intro t ht
  have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) i) (he.intervalIntegrable ht)
  have heval := congr_fun (he.eq_add_integral ht) i
  simp only [Pi.add_apply] at heval
  have hcomm : (∫ s in (0 : ℝ)..t, F (e s) (u s)) i = ∫ s in (0 : ℝ)..t, F (e s) (u s) i :=
    hproj.symm
  have hint0 : ∫ s in (0 : ℝ)..t, F (e s) (u s) i = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_]
    · exact intervalIntegral.integral_zero
    · rw [uIcc_of_le ht] at hs
      exact hzero s hs.1
  rw [heval, hcomm, hint0, add_zero]

/-- If an absolutely continuous function `φ` on `[0, ∞)` satisfies `φ 0 ≤ 0` and `φ' ≤ 0` a.e.
on the region where `φ > 0`, then `φ t ≤ 0` for all `t ≥ 0`. -/
theorem nonpos_of_ac_ae_deriv_nonpos_when_pos {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Ici 0)) (h0 : φ 0 ≤ 0)
    (hac : ∀ a b : ℝ, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval φ a b)
    (hderiv : ∀ T ≥ 0, ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Ioo 0 T → 0 < φ s → deriv φ s ≤ 0) :
    ∀ t ≥ 0, φ t ≤ 0 := by
  intro t ht
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := {s ∈ Set.Icc 0 t | φ s ≤ 0}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, h0⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := by
    have hcont_Icc : ContinuousOn φ (Set.Icc 0 t) := hcont.mono Icc_subset_Ici_self
    exact hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set tstar : ℝ := sSup S
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htstar_lt : tstar < t := lt_of_le_of_ne htstar_mem.1.2 fun h ↦ by
    have : φ t ≤ 0 := h ▸ htstar_mem.2
    linarith
  have hpos_on : ∀ s ∈ Set.Ioc tstar t, 0 < φ s := fun s hs ↦ by
    by_contra hle
    push Not at hle
    have hs_mem : s ∈ S := ⟨⟨htstar_mem.1.1.trans (le_of_lt hs.1), hs.2⟩, hle⟩
    have := le_csSup hS_bdd hs_mem
    linarith [hs.1]
  have hftc := (hac tstar t htstar_mem.1.1 htstar_lt.le).integral_deriv_eq_sub
  have hint_nonpos : ∫ s in tstar..t, deriv φ s ≤ 0 := by
    rw [intervalIntegral.integral_of_le htstar_lt.le]
    refine MeasureTheory.setIntegral_nonpos_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ s ∂volume, s ≠ t := by
      rw [ae_iff]; simp
    filter_upwards [hderiv t ht, hne] with s hs hst hs_mem
    have hs_oo : s ∈ Set.Ioo 0 t :=
      ⟨lt_of_le_of_lt htstar_mem.1.1 hs_mem.1, lt_of_le_of_ne hs_mem.2 hst⟩
    exact hs hs_oo (hpos_on s hs_mem)
  linarith [htstar_mem.2]

private lemma le_mul_exp_of_ac_ge {φ : ℝ → ℝ} {κ B a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval φ a b)
    (hge : ∀ s ∈ Set.Ioo a b, B ≤ φ s)
    (himp : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Ioo 0 b → B ≤ φ s → deriv φ s ≤ -κ * φ s) :
    φ b ≤ φ a * Real.exp (-κ * (b - a)) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (κ * s)
  have hg_ac : AbsolutelyContinuousOnInterval g a b :=
    (show ContDiff ℝ 1 g by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hftc := hg_ac.integral_deriv_mul_eq_sub hac
  have hderiv_g : ∀ s, deriv g s = κ * Real.exp (κ * s) := fun s ↦ by
    have hd : HasDerivAt g (Real.exp (κ * s) * κ) s := by
      simpa using ((hasDerivAt_id s).const_mul κ).exp
    rw [hd.deriv]; ring
  have hint_nonpos : ∫ s in a..b, (deriv g s * φ s + g s * deriv φ s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab]
    refine MeasureTheory.setIntegral_nonpos_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ s ∂volume, s ≠ b := by rw [ae_iff]; simp
    filter_upwards [himp, hne] with s hs hsb hs_mem
    have hs_ab : s ∈ Set.Ioo a b := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hsb⟩
    have hs_0b : s ∈ Set.Ioo 0 b := ⟨lt_of_le_of_lt ha hs_ab.1, hs_ab.2⟩
    have hds := hs hs_0b (hge s hs_ab)
    rw [hderiv_g s]
    have hfac : κ * Real.exp (κ * s) * φ s + Real.exp (κ * s) * deriv φ s =
        Real.exp (κ * s) * (κ * φ s + deriv φ s) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hle : Real.exp (κ * b) * φ b ≤ Real.exp (κ * a) * φ a := by
    dsimp [g] at hftc
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-κ * b)).le
  calc φ b
      = Real.exp (-κ * b) * (Real.exp (κ * b) * φ b) := by
        rw [← mul_assoc, ← Real.exp_add, show -κ * b + κ * b = 0 by ring,
          Real.exp_zero, one_mul]
    _ ≤ Real.exp (-κ * b) * (Real.exp (κ * a) * φ a) := hmul
    _ = φ a * Real.exp (-κ * (b - a)) := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf

/-- Exponential-decay plus bias comparison lemma for an absolutely continuous function `φ` on
`[0, ∞)` satisfying `φ' ≤ -κ φ` a.e. wherever `φ ≥ B`. -/
theorem le_mul_exp_add_of_ac_imp {φ : ℝ → ℝ} {κ B : ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B) (h0 : 0 ≤ φ 0)
    (hcont : ContinuousOn φ (Set.Ici 0))
    (hac : ∀ a b : ℝ, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval φ a b)
    (himp : ∀ T ≥ 0, ∀ᵐ s ∂MeasureTheory.volume,
      s ∈ Set.Ioo 0 T → B ≤ φ s → deriv φ s ≤ -κ * φ s) :
    ∀ t ≥ 0, φ t ≤ φ 0 * Real.exp (-κ * t) + B := by
  intro t ht
  have h0_exp : 0 ≤ φ 0 * Real.exp (-κ * t) := mul_nonneg h0 (Real.exp_pos _).le
  by_cases hφt : φ t ≤ B
  · linarith
  · push Not at hφt
    let S : Set ℝ := {s ∈ Set.Icc 0 t | φ s ≤ B}
    by_cases hS : S.Nonempty
    · have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
      have hS_closed : IsClosed S :=
        (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      set tstar : ℝ := sSup S
      have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS hS_bdd
      have hge : ∀ s ∈ Set.Ioo tstar t, B ≤ φ s := fun s hs ↦ by
        by_contra hlt
        push Not at hlt
        have hs_mem : s ∈ S := ⟨⟨htstar_mem.1.1.trans (le_of_lt hs.1), le_of_lt hs.2⟩, hlt.le⟩
        have := le_csSup hS_bdd hs_mem
        linarith [hs.1]
      have hdecay := le_mul_exp_of_ac_ge htstar_mem.1.1 htstar_mem.1.2
        (hac tstar t htstar_mem.1.1 htstar_mem.1.2) hge (himp t ht)
      have hexp_le : Real.exp (-κ * (t - tstar)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [htstar_mem.1.2])
      have h1 : φ tstar * Real.exp (-κ * (t - tstar)) ≤ B * Real.exp (-κ * (t - tstar)) :=
        mul_le_mul_of_nonneg_right htstar_mem.2 (Real.exp_pos _).le
      have h2 : B * Real.exp (-κ * (t - tstar)) ≤ B :=
        (mul_le_mul_of_nonneg_left hexp_le hB).trans_eq (mul_one B)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      have hge : ∀ s ∈ Set.Ioo 0 t, B ≤ φ s := fun s hs ↦ by
        by_contra hlt
        push Not at hlt
        have hs_mem : s ∈ S := ⟨⟨le_of_lt hs.1, le_of_lt hs.2⟩, hlt.le⟩
        rw [hS] at hs_mem
        exact hs_mem
      have hdecay := le_mul_exp_of_ac_ge le_rfl ht (hac 0 t le_rfl ht) hge (himp t ht)
      rw [sub_zero] at hdecay
      linarith

end Papers.arxiv_2405_08599
