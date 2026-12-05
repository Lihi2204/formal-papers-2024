module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.QuasiFejer
import PaperLib.Analysis.SpecificLimits.IntegralKronecker
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Auxiliary Asymptotic and Lyapunov Lemmas for Continuous and Discrete Optimization

This module proves the continuous-time and discrete-time asymptotic convergence lemmas from
Appendix A of Yuan–Zhang (`arXiv:2412.09077v1`), together with perturbed `L¹`-remainder extensions
and Lyapunov dissipation and telescoping helpers used in the continuous ODE and Symplectic Proximal
Point Algorithm (SPPA) rate analyses.

## Main declarations

* Locally absolutely continuous quasi-Fejér limit existence and vanishing:
  `Papers.arxiv_2412_09077.exists_tendsto_of_locallyAC_ae_deriv_le`,
  `Papers.arxiv_2412_09077.tendsto_zero_of_locallyAC_integrableOn_ae_deriv_le`,
  `Papers.arxiv_2412_09077.tendsto_zero_of_hasDerivAt_integrableOn_Ioi`,
  `Papers.arxiv_2412_09077.tendsto_zero_of_hasDerivAt_continuousOn_integrableOn_Ioi`.
* Continuous first-order Euler-type limit lemmas in normed spaces and `L¹`-perturbed variant:
  `Papers.arxiv_2412_09077.tendsto_rpow_neg_mul_integral_rpow_sub_one_mul_of_integrableOn`,
  `Papers.arxiv_2412_09077.tendsto_of_add_div_smul_deriv_eq_add_integrable`,
  `Papers.arxiv_2412_09077.tendsto_of_tendsto_add_div_smul_deriv`,
  `Papers.arxiv_2412_09077.tendsto_of_tendsto_add_div_smul_derivWithin`.
* Discrete first-order Euler-type limit lemma in normed spaces:
  `Papers.arxiv_2412_09077.tendsto_of_tendsto_add_div_sub_succ`,
  `Papers.arxiv_2412_09077.isBounded_range_of_tendsto_add_div_sub_succ`.
* Continuous and discrete Lyapunov dissipation, telescoping, and logarithmic-weight vanishing:
  `Papers.arxiv_2412_09077.antitoneOn_and_integrableOn_of_deriv_le_neg`,
  `Papers.arxiv_2412_09077.eq_zero_of_tendsto_of_integrableOn_div_id`,
  `Papers.arxiv_2412_09077.antitoneFrom_and_summable_of_le_sub_succ`,
  `Papers.arxiv_2412_09077.antitone_and_summable_of_le_sub_succ`,
  `Papers.arxiv_2412_09077.eq_zero_of_tendsto_of_summable_div_natCast`,
  `Papers.arxiv_2412_09077.eq_zero_of_tendsto_of_summable_div_succ`.

## Source correspondence

* Appendix A of `arXiv:2412.09077v1`:
  - `\label{lem:existencelimit}` (Abbas–Attouch–Svaiter):
    `Papers.arxiv_2412_09077.exists_tendsto_of_locallyAC_ae_deriv_le` and vanishing corollaries
    `Papers.arxiv_2412_09077.tendsto_zero_of_locallyAC_integrableOn_ae_deriv_le`,
    `Papers.arxiv_2412_09077.tendsto_zero_of_hasDerivAt_integrableOn_Ioi`,
    `Papers.arxiv_2412_09077.tendsto_zero_of_hasDerivAt_continuousOn_integrableOn_Ioi`.
  - `\label{lem:tlimitexist}` (Attouch–Peypouquet):
    `Papers.arxiv_2412_09077.tendsto_of_tendsto_add_div_smul_derivWithin`,
    `Papers.arxiv_2412_09077.tendsto_of_tendsto_add_div_smul_deriv`, and `L¹`-remainder extension
    `Papers.arxiv_2412_09077.tendsto_of_add_div_smul_deriv_eq_add_integrable`.
  - `\label{lem:klimitexist}` (Boţ–Csetnek–Nguyen):
    `Papers.arxiv_2412_09077.tendsto_of_tendsto_add_div_sub_succ` and
    `Papers.arxiv_2412_09077.isBounded_range_of_tendsto_add_div_sub_succ`.

## Formalization Notes

* Formalization notes on Appendix A:
  - In `\label{lem:existencelimit}`, the positivity condition `ε > 0` is unnecessary; convergence
    holds for every real left endpoint `ε : ℝ`.
  - In `\label{lem:tlimitexist}`, continuous differentiability of `q` is relaxed to
    differentiability on `[t₀, ∞)` (or eventual differentiability at `+∞`) in any real normed
    space, and `Papers.arxiv_2412_09077.tendsto_of_add_div_smul_deriv_eq_add_integrable` extends
    the lemma to allow an `L¹` remainder term as needed in the continuous-time `o(1 / A_t)` proof.
  - In `\label{lem:klimitexist}`, `a ≥ 1` is relaxed to `a > 0` and boundedness of `{q_k}` is
    omitted from the hypotheses since it follows as a consequence of convergence.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2412_09077

/-! ### 1. Locally Absolutely Continuous Limit Existence and Vanishing -/

/-- If `f : ℝ → ℝ` is locally absolutely continuous and bounded below on `[ε, ∞)`, and its
derivative is bounded above almost everywhere on `[ε, ∞)` by an integrable function `g`, then
`f(t)` converges to a finite real limit as `t → ∞`. -/
theorem exists_tendsto_of_locallyAC_ae_deriv_le {ε : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ a b, ε ≤ a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hbdd : BddBelow (f '' Set.Ici ε)) (hg : IntegrableOn g (Set.Ici ε) volume)
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Ici ε), deriv f t ≤ g t) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) :=
  ODE.exists_tendsto_of_ae_deriv_le_integrableOn hf hbdd hg hderiv

/-- If `f : ℝ → ℝ` is nonnegative, integrable, and locally absolutely continuous on `[ε, ∞)`, and
`deriv f t ≤ g t` almost everywhere on `[ε, ∞)` for an integrable function `g`, then `f(t) → 0` as
`t → ∞`. -/
theorem tendsto_zero_of_locallyAC_integrableOn_ae_deriv_le {ε : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ a b, ε ≤ a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (hf_nonneg : ∀ t ≥ ε, 0 ≤ f t) (hf_int : IntegrableOn f (Set.Ici ε) volume)
    (hg : IntegrableOn g (Set.Ici ε) volume)
    (hderiv : ∀ᵐ t ∂volume.restrict (Set.Ici ε), deriv f t ≤ g t) :
    Tendsto f atTop (𝓝 0) :=
  ODE.tendsto_zero_of_memLp_ae_deriv_le_memLp le_rfl ENNReal.one_ne_top le_rfl hf hf_nonneg
    (memLp_one_iff_integrable.mpr hf_int) (memLp_one_iff_integrable.mpr hg) hderiv

/-- If `u : ℝ → ℝ` is nonnegative and integrable on `(t₀, ∞)`, has derivative `u'` everywhere on
`(t₀, ∞)` with `u'` locally integrable on `(t₀, ∞)`, and satisfies `u' t ≤ g t` on `(t₀, ∞)` for an
integrable function `g`, then `u(t) → 0` as `t → ∞`. -/
theorem tendsto_zero_of_hasDerivAt_integrableOn_Ioi {t₀ : ℝ} {u u' g : ℝ → ℝ}
    (hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t)
    (hu'_loc : LocallyIntegrableOn u' (Set.Ioi t₀) volume)
    (hu_nonneg : ∀ t > t₀, 0 ≤ u t)
    (hu_int : IntegrableOn u (Set.Ioi t₀) volume)
    (hg_int : IntegrableOn g (Set.Ioi t₀) volume)
    (hbound : ∀ t > t₀, u' t ≤ g t) :
    Tendsto u atTop (𝓝 0) := by
  set ε : ℝ := t₀ + 1
  have hε : t₀ < ε := lt_add_one t₀
  have hsub : Set.Ici ε ⊆ Set.Ioi t₀ := fun t ht ↦ lt_of_lt_of_le hε ht
  have hu_ac : ∀ a b, ε ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b := fun a b ha hab ↦ by
    have hIcc : Set.Icc a b ⊆ Set.Ioi t₀ := fun t ht ↦ lt_of_lt_of_le hε (ha.trans ht.1)
    have hcont : ContinuousOn u (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact fun t ht ↦ (hu_deriv t (hIcc ht)).continuousAt.continuousWithinAt
    have hint : IntervalIntegrable u' volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hu'_loc.integrableOn_compact_subset hIcc isCompact_Icc)
    exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
      hcont countable_empty
      (fun t ht ↦ hu_deriv t (hIcc ⟨((min_eq_left hab).symm.trans_lt ht.1.1).le,
        (ht.1.2.trans_eq (max_eq_right hab)).le⟩)) hint
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ici ε), deriv u t ≤ g t :=
    (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ by
      rw [(hu_deriv t (hsub ht)).deriv]
      exact hbound t (hsub ht)
  exact tendsto_zero_of_locallyAC_integrableOn_ae_deriv_le hu_ac
    (fun t ht ↦ hu_nonneg t (hsub ht)) (hu_int.mono_set hsub) (hg_int.mono_set hsub) hae

/-- Specialization of `Papers.arxiv_2412_09077.tendsto_zero_of_hasDerivAt_integrableOn_Ioi`
when `u'` is continuous on `(t₀, ∞)`. -/
theorem tendsto_zero_of_hasDerivAt_continuousOn_integrableOn_Ioi {t₀ : ℝ} {u u' g : ℝ → ℝ}
    (hu_deriv : ∀ t > t₀, HasDerivAt u (u' t) t)
    (hu'_cont : ContinuousOn u' (Set.Ioi t₀))
    (hu_nonneg : ∀ t > t₀, 0 ≤ u t)
    (hu_int : IntegrableOn u (Set.Ioi t₀) volume)
    (hg_int : IntegrableOn g (Set.Ioi t₀) volume)
    (hbound : ∀ t > t₀, u' t ≤ g t) :
    Tendsto u atTop (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_integrableOn_Ioi hu_deriv
    (hu'_cont.locallyIntegrableOn measurableSet_Ioi) hu_nonneg hu_int hg_int hbound

/-! ### 2. Continuous Euler-Type Differential Asymptotic Lemmas -/

/-- For `a > 0`, `T > 0`, and `g : ℝ → ℝ` integrable on `(T, ∞)`, the power-weighted integral
`t ^ (-a) * ∫ s in T..t, s ^ (a - 1) * g s` converges to `0` as `t → ∞`. -/
theorem tendsto_rpow_neg_mul_integral_rpow_sub_one_mul_of_integrableOn {a T : ℝ} {g : ℝ → ℝ}
    (ha : 0 < a) (hT : 0 < T) (hg : IntegrableOn g (Set.Ioi T) volume) :
    Tendsto (fun t ↦ t ^ (-a) * ∫ s in T..t, s ^ (a - 1) * g s) atTop (𝓝 0) := by
  have hinv_meas : AEStronglyMeasurable (fun s : ℝ ↦ s⁻¹) (volume.restrict (Set.Ioi T)) :=
    (continuousOn_inv₀.mono fun s hs ↦ (lt_trans hT hs).ne').aestronglyMeasurable measurableSet_Ioi
  have hφ : IntegrableOn (fun s ↦ s⁻¹ * g s) (Set.Ioi T) volume := by
    refine hg.bdd_mul (c := T⁻¹) hinv_meas ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (lt_trans hT hs).le)]
    exact inv_anti₀ hT (le_of_lt hs)
  have hψ_pos : ∀ s ∈ Set.Ici T, 0 < s ^ a := fun s hs ↦
    Real.rpow_pos_of_pos (lt_of_lt_of_le hT hs) a
  have hψ_mono : MonotoneOn (fun s : ℝ ↦ s ^ a) (Set.Ici T) := fun s₁ hs₁ _ _ hle ↦
    Real.rpow_le_rpow (lt_of_lt_of_le hT hs₁).le hle ha.le
  have hkron := Filter.tendsto_inv_mul_integral_kronecker hφ hψ_pos hψ_mono (tendsto_rpow_atTop ha)
  refine hkron.congr' ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT ht
  rw [← Real.rpow_neg ht_pos.le a]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  have hs_pos : 0 < s := lt_of_lt_of_le hT hs.1
  rw [Real.rpow_sub_one hs_pos.ne' a, div_eq_mul_inv, mul_assoc]

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_sub_le_integral_of_hasDerivAt_norm_le {a b : ℝ} {f f' : ℝ → E} {φ : ℝ → ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hφ : IntegrableOn φ (Set.Icc a b) volume)
    (hbound : ∀ x ∈ Set.Ioo a b, ‖f' x‖ ≤ φ x) :
    ‖f b - f a‖ ≤ ∫ x in a..b, φ x := by
  obtain ⟨ψ, hψ_norm, hψ_eq⟩ := exists_dual_vector'' ℝ (f b - f a)
  have hψ_eq' : ψ (f b - f a) = ‖f b - f a‖ := by simpa using hψ_eq
  rw [← hψ_eq', map_sub]
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (fun x hx ↦ (ψ.hasFDerivAt.comp_hasDerivAt x (hf x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (ψ.hasFDerivAt.comp_hasDerivAt x
      (hf x (Set.Ioo_subset_Icc_self hx))).hasDerivWithinAt)
    hφ fun x hx ↦ ?_
  calc
    ψ (f' x) ≤ ‖ψ (f' x)‖ := Real.le_norm_self _
    _ ≤ ‖ψ‖ * ‖f' x‖ := ψ.le_opNorm (f' x)
    _ ≤ 1 * ‖f' x‖ := mul_le_mul_of_nonneg_right hψ_norm (norm_nonneg _)
    _ ≤ φ x := by rw [one_mul]; exact hbound x hx

/-- **Perturbed continuous Euler-type asymptotic limit lemma.** Let `E` be a real normed space and
`a > 0`. Suppose `q : ℝ → E` is eventually differentiable, `q t + (t / a) • deriv q t = h t + r t`
eventually as `t → ∞`, `h t → l`, and `‖r t‖ ≤ g t` eventually for a scalar function `g` integrable
on `(T, ∞)`. Then `q t → l` as `t → ∞`. -/
theorem tendsto_of_add_div_smul_deriv_eq_add_integrable {a T : ℝ} {q h r : ℝ → E} {g : ℝ → ℝ}
    {l : E} (ha : 0 < a) (hq : ∀ᶠ t in atTop, DifferentiableAt ℝ q t)
    (heq : ∀ᶠ t in atTop, q t + (t / a) • deriv q t = h t + r t)
    (hh : Tendsto h atTop (𝓝 l)) (hg : IntegrableOn g (Set.Ioi T) volume)
    (hr : ∀ᶠ t in atTop, ‖r t‖ ≤ g t) :
    Tendsto q atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hh_sub : Tendsto (fun t ↦ h t - l) atTop (𝓝 0) := by
    simpa [sub_self] using hh.sub_const l
  have hh_ev : ∀ᶠ t in atTop, ‖h t - l‖ ≤ ε / 4 :=
    hh_sub.eventually (Metric.closedBall_mem_nhds 0 (div_pos hε (by norm_num : (0 : ℝ) < 4)))
      |>.mono fun t ht ↦ by simpa [dist_zero_right] using ht
  have hall := hq.and (heq.and (hr.and (hh_ev.and (eventually_gt_atTop (max T 1)))))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hall
  have hM₀_gt : max T 1 < M₀ := (hM₀ M₀ le_rfl).2.2.2.2
  have hTM₀ : T < M₀ := lt_of_le_of_lt (le_max_left T 1) hM₀_gt
  have hM₀_pos : 0 < M₀ := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right T 1) hM₀_gt)
  set w : ℝ → E := fun s ↦ q s - l
  set F : ℝ → E := fun s ↦ (s ^ a) • w s
  set F' : ℝ → E := fun s ↦ (a * s ^ (a - 1)) • (h s - l + r s)
  have hF_deriv : ∀ s ≥ M₀, HasDerivAt F (F' s) s := fun s hs ↦ by
    obtain ⟨hqs, heqs, _, _, _⟩ := hM₀ s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hM₀_pos hs
    have hw_deriv : HasDerivAt w (deriv q s) s := by
      have hsub := hqs.hasDerivAt.sub (hasDerivAt_const s l)
      rw [sub_zero] at hsub
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ a) (a * s ^ (a - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')
    convert hrpow.smul hw_deriv using 1
    have hmul : (a * s ^ (a - 1)) * (s / a) = s ^ a := by
      rw [Real.rpow_sub_one hs_pos.ne' a]
      field_simp [hs_pos.ne', ha.ne']
    have hw_eq : w s + (s / a) • deriv q s = h s - l + r s := by
      dsimp only [w]
      calc
        q s - l + (s / a) • deriv q s = q s + (s / a) • deriv q s - l := sub_add_eq_add_sub ..
        _ = h s + r s - l := by rw [heqs]
        _ = h s - l + r s := by abel
    calc
      (a * s ^ (a - 1)) • (h s - l + r s)
          = (a * s ^ (a - 1)) • (w s + (s / a) • deriv q s) := by rw [hw_eq]
      _ = (a * s ^ (a - 1)) • w s + ((a * s ^ (a - 1)) * (s / a)) • deriv q s := by
          rw [smul_add, ← mul_smul (a * s ^ (a - 1)) (s / a)]
      _ = (s ^ a) • deriv q s + (a * s ^ (a - 1)) • w s := by rw [hmul, add_comm]
  have hg_M₀ : IntegrableOn g (Set.Ioi M₀) volume := hg.mono_set (Set.Ioi_subset_Ioi hTM₀.le)
  have hrem_lim :
      Tendsto (fun t ↦ a * (t ^ (-a) * ∫ s in M₀..t, s ^ (a - 1) * g s)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_mul_integral_rpow_sub_one_mul_of_integrableOn
      ha hM₀_pos hg_M₀).const_mul a
  have hhead_lim : Tendsto (fun t : ℝ ↦ t ^ (-a) * ‖F M₀‖) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_rpow_neg_atTop ha).mul_const ‖F M₀‖
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhead_lim) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hrem_lim) (ε / 2) (by positivity)
  refine ⟨max M₀ (max N₁ N₂), fun t ht ↦ ?_⟩
  have hM₀t : M₀ ≤ t := (le_max_left _ _).trans ht
  have hN₁t : N₁ ≤ t := ((le_max_left N₁ N₂).trans (le_max_right _ _)).trans ht
  have hN₂t : N₂ ≤ t := ((le_max_right N₁ N₂).trans (le_max_right _ _)).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le hM₀_pos hM₀t
  have hpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (a - 1)) (Set.Icc M₀ t) := fun s hs ↦
    (Real.continuousAt_rpow_const s (a - 1)
      (Or.inl (lt_of_lt_of_le hM₀_pos hs.1).ne')).continuousWithinAt
  have hpow_int : IntegrableOn (fun s : ℝ ↦ (ε / 4) * (a * s ^ (a - 1))) (Set.Icc M₀ t) volume :=
    ((continuousOn_const.mul (continuousOn_const.mul hpow_cont)).integrableOn_Icc)
  have hwg_int : IntegrableOn (fun s : ℝ ↦ s ^ (a - 1) * g s) (Set.Icc M₀ t) volume := by
    have hg_Icc : IntegrableOn g (Set.Icc M₀ t) volume :=
      hg.mono_set (fun s hs ↦ lt_of_lt_of_le hTM₀ hs.1)
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hpow_cont.norm
    refine hg_Icc.bdd_mul (c := C) (hpow_cont.aestronglyMeasurable measurableSet_Icc) ?_
    exact (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hC ⟨s, hs, rfl⟩
  have hφ_int : IntegrableOn
      (fun s : ℝ ↦ (ε / 4) * (a * s ^ (a - 1)) + a * (s ^ (a - 1) * g s))
      (Set.Icc M₀ t) volume := hpow_int.add (hwg_int.const_mul a)
  have hF_diff_bound : ‖F t - F M₀‖ ≤
      ∫ s in M₀..t, ((ε / 4) * (a * s ^ (a - 1)) + a * (s ^ (a - 1) * g s)) := by
    refine norm_sub_le_integral_of_hasDerivAt_norm_le hM₀t (fun s hs ↦ hF_deriv s hs.1) hφ_int
      fun s hs ↦ ?_
    obtain ⟨_, _, hrs, hhs, _⟩ := hM₀ s hs.1.le
    have hs_pos : 0 < s := lt_trans hM₀_pos hs.1
    have hcoeff_pos : 0 < a * s ^ (a - 1) := mul_pos ha (Real.rpow_pos_of_pos hs_pos _)
    dsimp only [F']
    rw [norm_smul, Real.norm_of_nonneg hcoeff_pos.le]
    calc
      a * s ^ (a - 1) * ‖h s - l + r s‖
          ≤ a * s ^ (a - 1) * (‖h s - l‖ + ‖r s‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hcoeff_pos.le
      _ ≤ a * s ^ (a - 1) * (ε / 4 + g s) :=
        mul_le_mul_of_nonneg_left (add_le_add hhs hrs) hcoeff_pos.le
      _ = (ε / 4) * (a * s ^ (a - 1)) + a * (s ^ (a - 1) * g s) := by ring
  have hint_split : ∫ s in M₀..t, ((ε / 4) * (a * s ^ (a - 1)) + a * (s ^ (a - 1) * g s)) ≤
      (ε / 4) * t ^ a + a * ∫ s in M₀..t, s ^ (a - 1) * g s := by
    have hi₁ : IntervalIntegrable (fun s : ℝ ↦ (ε / 4) * (a * s ^ (a - 1))) volume M₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hM₀t).mpr hpow_int
    have hi₂ : IntervalIntegrable (fun s : ℝ ↦ a * (s ^ (a - 1) * g s)) volume M₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hM₀t).mpr (hwg_int.const_mul a)
    rw [intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith))]
    have ha1 : a - 1 + 1 = a := by ring
    rw [ha1, mul_div_cancel₀ _ ha.ne']
    have hM₀a : 0 ≤ M₀ ^ a := Real.rpow_nonneg hM₀_pos.le a
    nlinarith
  have hFt_norm : ‖F t‖ ≤ ‖F M₀‖ + (ε / 4) * t ^ a + a * ∫ s in M₀..t, s ^ (a - 1) * g s := by
    linarith [norm_sub_norm_le (F t) (F M₀), hF_diff_bound, hint_split]
  have hta_pos : 0 < t ^ a := Real.rpow_pos_of_pos ht_pos a
  have hwt_norm : ‖w t‖ ≤
      t ^ (-a) * ‖F M₀‖ + ε / 4 + a * (t ^ (-a) * ∫ s in M₀..t, s ^ (a - 1) * g s) := by
    have hFt_eq : ‖F t‖ = t ^ a * ‖w t‖ := by
      dsimp only [F]; rw [norm_smul, Real.norm_of_nonneg hta_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hFt_norm (Real.rpow_nonneg ht_pos.le (-a))
    have hlhs : t ^ (-a) * ‖F t‖ = ‖w t‖ := by
      rw [hFt_eq, ← mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hmid : t ^ (-a) * ((ε / 4) * t ^ a) = ε / 4 := by
      rw [mul_left_comm, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    linarith
  have h₁ : t ^ (-a) * ‖F M₀‖ < ε / 4 := by
    have hd := hN₁ t hN₁t
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have h₂ : a * (t ^ (-a) * ∫ s in M₀..t, s ^ (a - 1) * g s) < ε / 2 := by
    have hd := hN₂ t hN₂t
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  rw [dist_eq_norm]
  dsimp only [w] at hwt_norm
  linarith

/-- **Continuous Euler-type asymptotic limit lemma (`deriv` form).** If `a > 0`, `q : ℝ → E` is
eventually differentiable at `+∞`, and `q t + (t / a) • deriv q t → l` as `t → ∞`, then `q t → l`
as `t → ∞`. -/
theorem tendsto_of_tendsto_add_div_smul_deriv {a : ℝ} {q : ℝ → E} {l : E}
    (ha : 0 < a) (hq : ∀ᶠ t in atTop, DifferentiableAt ℝ q t)
    (hlim : Tendsto (fun t ↦ q t + (t / a) • deriv q t) atTop (𝓝 l)) :
    Tendsto q atTop (𝓝 l) :=
  tendsto_of_add_div_smul_deriv_eq_add_integrable (T := 0) (r := fun _ ↦ 0) (g := fun _ ↦ 0) ha hq
    (Eventually.of_forall fun _ ↦ (add_zero _).symm) hlim (integrableOn_zero)
    (Eventually.of_forall fun _ ↦ by simp)

/-- **Continuous Euler-type asymptotic limit lemma (`derivWithin` on `[t₀, ∞)` form).** If `a > 0`,
`q : ℝ → E` is differentiable on `[t₀, ∞)`, and
`q t + (t / a) • derivWithin q (Set.Ici t₀) t → l` as `t → ∞`, then `q t → l` as `t → ∞`. -/
theorem tendsto_of_tendsto_add_div_smul_derivWithin {a t₀ : ℝ} {q : ℝ → E} {l : E}
    (ha : 0 < a) (hq : DifferentiableOn ℝ q (Set.Ici t₀))
    (hlim : Tendsto (fun t ↦ q t + (t / a) • derivWithin q (Set.Ici t₀) t) atTop (𝓝 l)) :
    Tendsto q atTop (𝓝 l) := by
  have hq_ev : ∀ᶠ t in atTop, DifferentiableAt ℝ q t :=
    (eventually_gt_atTop t₀).mono fun t ht ↦ (hq t ht.le).differentiableAt (Ici_mem_nhds ht)
  have hlim' : Tendsto (fun t ↦ q t + (t / a) • deriv q t) atTop (𝓝 l) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop t₀] with t ht
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  exact tendsto_of_tendsto_add_div_smul_deriv ha hq_ev hlim'

/-! ### 3. Discrete Euler-Type Asymptotic Limit Lemma -/

/-- **Discrete Euler-type asymptotic limit lemma.** Let `E` be a real normed space and `a > 0`.
If a sequence `q : ℕ → E` satisfies `q k + ((k : ℝ) / a) • (q (k + 1) - q k) → l` as `k → ∞`,
then `q k → l` as `k → ∞`. -/
theorem tendsto_of_tendsto_add_div_sub_succ {a : ℝ} {q : ℕ → E} {l : E}
    (ha : 0 < a)
    (hlim : Tendsto (fun k : ℕ ↦ q k + ((k : ℝ) / a) • (q (k + 1) - q k)) atTop (𝓝 l)) :
    Tendsto q atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set w : ℕ → E := fun k ↦ q k - l
  set h : ℕ → E := fun k ↦ q k + ((k : ℝ) / a) • (q (k + 1) - q k) - l
  have hh : Tendsto h atTop (𝓝 0) := by simpa [h, sub_self] using hlim.sub_const l
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hh) (ε / 2) (half_pos hε)
  set K₁ : ℕ := max (max K₀ 1) (Nat.floor a + 1)
  have hK₀_le : K₀ ≤ K₁ := (le_max_left K₀ 1).trans (le_max_left _ _)
  have h1_le : 1 ≤ K₁ := (le_max_right K₀ 1).trans (le_max_left _ _)
  have ha_lt_K₁ : a < (K₁ : ℝ) :=
    (Nat.lt_floor_add_one a).trans_le
      (by exact_mod_cast le_max_right (max K₀ 1) (Nat.floor a + 1))
  set u : ℕ → ℝ := fun k ↦ max 0 (‖w k‖ - ε / 2)
  have hu_step : ∀ k ≥ K₁, u (k + 1) ≤ Real.exp (-a / (k : ℝ)) * u k := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans ha (ha_lt_K₁.trans_le (Nat.cast_le.mpr hk))
    have hdiv_pos : 0 < a / (k : ℝ) := div_pos ha hk_pos
    have hdiv_lt : a / (k : ℝ) < 1 :=
      (div_lt_one hk_pos).mpr (ha_lt_K₁.trans_le (Nat.cast_le.mpr hk))
    have h1_sub_nn : 0 ≤ 1 - a / (k : ℝ) := sub_nonneg.mpr hdiv_lt.le
    have hw_rec : w (k + 1) = (1 - a / (k : ℝ)) • w k + (a / (k : ℝ)) • h k := by
      have hw_diff : q (k + 1) - q k = w (k + 1) - w k := (sub_sub_sub_cancel_right ..).symm
      have hk_eq : h k = w k + ((k : ℝ) / a) • (w (k + 1) - w k) := by
        dsimp only [h, w]; rw [hw_diff, sub_add_eq_add_sub]
      have hcancel : (a / (k : ℝ)) * ((k : ℝ) / a) = 1 := by
        field_simp [ha.ne', hk_pos.ne']
      rw [hk_eq, smul_add, ← mul_smul, hcancel, one_smul, ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul, add_sub_cancel]
    have hhk_le : ‖h k‖ ≤ ε / 2 := by
      have hd := hK₀ k (hK₀_le.trans hk)
      rw [dist_zero_right] at hd
      exact hd.le
    have hnorm_step : ‖w (k + 1)‖ - ε / 2 ≤ (1 - a / (k : ℝ)) * u k := by
      have h1 : ‖w (k + 1)‖ ≤ (1 - a / (k : ℝ)) * ‖w k‖ + (a / (k : ℝ)) * (ε / 2) := by
        rw [hw_rec]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1_sub_nn, Real.norm_of_nonneg hdiv_pos.le]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hhk_le hdiv_pos.le)
      have h2 : (1 - a / (k : ℝ)) * (‖w k‖ - ε / 2) ≤ (1 - a / (k : ℝ)) * u k :=
        mul_le_mul_of_nonneg_left (le_max_right 0 _) h1_sub_nn
      linarith
    have hexp_le : (1 - a / (k : ℝ)) * u k ≤ Real.exp (-a / (k : ℝ)) * u k :=
      mul_le_mul_of_nonneg_right
        (by simpa [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-a / (k : ℝ)))
        (le_max_left 0 _)
    exact max_le (mul_nonneg (Real.exp_pos _).le (le_max_left 0 _)) (hnorm_step.trans hexp_le)
  have hu_ind : ∀ m : ℕ,
      u (K₁ + m) ≤ Real.exp (-a * ∑ j ∈ Finset.Ico K₁ (K₁ + m), 1 / (j : ℝ)) * u K₁ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hKm : K₁ ≤ K₁ + m := Nat.le_add_right K₁ m
      calc
        u (K₁ + (m + 1)) = u ((K₁ + m) + 1) := by rw [Nat.add_assoc]
        _ ≤ Real.exp (-a / ((K₁ + m : ℕ) : ℝ)) * u (K₁ + m) := hu_step (K₁ + m) hKm
        _ ≤ Real.exp (-a / ((K₁ + m : ℕ) : ℝ)) *
            (Real.exp (-a * ∑ j ∈ Finset.Ico K₁ (K₁ + m), 1 / (j : ℝ)) * u K₁) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (-a * ∑ j ∈ Finset.Ico K₁ (K₁ + (m + 1)), 1 / (j : ℝ)) * u K₁ := by
          rw [← mul_assoc, ← Real.exp_add, ← Nat.add_assoc, Finset.sum_Ico_succ_top hKm]
          congr 2
          ring
  have hharm_1 : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.Ico 1 k, 1 / (j : ℝ)) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine Real.tendsto_sum_range_one_div_nat_succ_atTop.congr fun n ↦ ?_
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring_nf
  have hharm_K₁ : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.Ico K₁ k, 1 / (j : ℝ)) atTop atTop := by
    refine (by simpa [sub_eq_add_neg] using
      hharm_1.atTop_add (tendsto_const_nhds (x := -∑ j ∈ Finset.Ico 1 K₁, 1 / (j : ℝ))) :
        Tendsto (fun k : ℕ ↦ (∑ j ∈ Finset.Ico 1 k, 1 / (j : ℝ)) -
          ∑ j ∈ Finset.Ico 1 K₁, 1 / (j : ℝ)) atTop atTop).congr' ?_
    filter_upwards [eventually_ge_atTop K₁] with k hk
    linarith [Finset.sum_Ico_consecutive (fun j : ℕ ↦ 1 / (j : ℝ)) h1_le hk]
  have hexp_lim : Tendsto
      (fun k : ℕ ↦ Real.exp (-a * ∑ j ∈ Finset.Ico K₁ k, 1 / (j : ℝ)) * u K₁) atTop (𝓝 0) := by
    have hneg_top :
        Tendsto (fun k : ℕ ↦ -a * ∑ j ∈ Finset.Ico K₁ k, 1 / (j : ℝ)) atTop atBot := by
      refine (tendsto_neg_atTop_atBot.comp (hharm_K₁.const_mul_atTop ha)).congr fun k ↦ ?_
      simp [neg_mul]
    simpa [zero_mul] using (Real.tendsto_exp_atBot.comp hneg_top).mul_const (u K₁)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hexp_lim) (ε / 2) (half_pos hε)
  refine ⟨max K₁ N₀, fun k hk ↦ ?_⟩
  have hK₁k : K₁ ≤ k := (le_max_left K₁ N₀).trans hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK₁k
  have hd := hN₀ (K₁ + m) ((le_max_right K₁ N₀).trans hk)
  rw [Real.dist_eq, sub_zero] at hd
  have hub_lt : Real.exp (-a * ∑ j ∈ Finset.Ico K₁ (K₁ + m), 1 / (j : ℝ)) * u K₁ < ε / 2 :=
    (le_abs_self _).trans_lt hd
  have hw_lt : ‖w (K₁ + m)‖ - ε / 2 < ε / 2 :=
    (le_max_right 0 _).trans_lt ((hu_ind m).trans_lt hub_lt)
  rw [dist_eq_norm]
  dsimp only [w] at hw_lt
  linarith

/-- Boundedness of `{q_k}` follows automatically from the convergence of
`q k + ((k : ℝ) / a) • (q (k + 1) - q k)` for `a > 0`. -/
theorem isBounded_range_of_tendsto_add_div_sub_succ {a : ℝ} {q : ℕ → E} {l : E}
    (ha : 0 < a)
    (hlim : Tendsto (fun k : ℕ ↦ q k + ((k : ℝ) / a) • (q (k + 1) - q k)) atTop (𝓝 l)) :
    Bornology.IsBounded (Set.range q) :=
  Metric.isBounded_range_of_tendsto q (tendsto_of_tendsto_add_div_sub_succ ha hlim)

end NormedSpace

/-! ### 4. Continuous and Discrete Lyapunov Dissipation and Telescoping Helpers -/

/-- **Continuous Lyapunov dissipation and improper integral bound.** Let `E, g : ℝ → ℝ` satisfy
`E` continuous on `[t₀, ∞)`, differentiable on `(t₀, ∞)`, and nonnegative on `[t₀, ∞)`, while `g`
is a.e. strongly measurable and nonnegative on `(t₀, ∞)` with `deriv E t ≤ -g t` for all `t > t₀`.
Then `E` is antitone on `[t₀, ∞)`, converges to a nonnegative finite limit as `t → ∞`, `g` is
integrable on `(t₀, ∞)`, and `∫ t in (t₀, ∞), g t ≤ E t₀`. -/
theorem antitoneOn_and_integrableOn_of_deriv_le_neg {t₀ : ℝ} {E g : ℝ → ℝ}
    (hE_cont : ContinuousOn E (Set.Ici t₀))
    (hE_diff : ∀ t > t₀, DifferentiableAt ℝ E t)
    (hE_nonneg : ∀ t ≥ t₀, 0 ≤ E t)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi t₀)))
    (hg_nonneg : ∀ t > t₀, 0 ≤ g t)
    (hderiv : ∀ t > t₀, deriv E t ≤ -g t) :
    AntitoneOn E (Set.Ici t₀) ∧
      (∃ L : ℝ, 0 ≤ L ∧ Tendsto E atTop (𝓝 L)) ∧
      IntegrableOn g (Set.Ioi t₀) volume ∧
      (∫ t in Set.Ioi t₀, g t) ≤ E t₀ := by
  have hanti : AntitoneOn E (Set.Ici t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) hE_cont ?_ ?_
    · rw [interior_Ici]
      exact fun t ht ↦ (hE_diff t ht).differentiableWithinAt
    · rw [interior_Ici]
      exact fun t ht ↦ by linarith [hderiv t ht, hg_nonneg t ht]
  have hbdd : BddBelow (E '' Set.Ici t₀) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hE_nonneg t ht⟩
  have hne : (E '' Set.Ici t₀).Nonempty := ⟨E t₀, t₀, le_rfl, rfl⟩
  set L : ℝ := sInf (E '' Set.Ici t₀)
  have hL_tendsto : Tendsto E atTop (𝓝 L) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact (eventually_ge_atTop t₀).mono fun t ht ↦ ha.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
    · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
      exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hanti ht₁ (ht₁.trans ht) ht).trans_lt hlt
  have hL_nonneg : 0 ≤ L := ge_of_tendsto hL_tendsto ((eventually_ge_atTop t₀).mono hE_nonneg)
  have hcont_neg : ContinuousWithinAt (fun t ↦ -E t) (Set.Ici t₀) t₀ :=
    (hE_cont t₀ Set.self_mem_Ici).neg
  have hderiv_neg : ∀ t ∈ Set.Ioi t₀, HasDerivAt (fun s ↦ -E s) (-deriv E t) t :=
    fun t ht ↦ (hE_diff t ht).hasDerivAt.neg
  have hpos_neg : ∀ t ∈ Set.Ioi t₀, 0 ≤ -deriv E t :=
    fun t ht ↦ by linarith [hderiv t ht, hg_nonneg t ht]
  have hint_dom : IntegrableOn (fun t ↦ -deriv E t) (Set.Ioi t₀) volume :=
    integrableOn_Ioi_deriv_of_nonneg hcont_neg hderiv_neg hpos_neg hL_tendsto.neg
  have hval_dom : ∫ t in Set.Ioi t₀, -deriv E t = -L - -E t₀ :=
    integral_Ioi_of_hasDerivAt_of_nonneg hcont_neg hderiv_neg hpos_neg hL_tendsto.neg
  have hg_int : IntegrableOn g (Set.Ioi t₀) volume := by
    refine hint_dom.mono' hg_meas ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (hg_nonneg t ht)]
    linarith [hderiv t ht]
  have hg_integral_le : ∫ t in Set.Ioi t₀, g t ≤ E t₀ := by
    have hmono := setIntegral_mono_on hg_int hint_dom measurableSet_Ioi
      fun t ht ↦ by linarith [hderiv t ht]
    linarith
  exact ⟨hanti, ⟨L, hL_nonneg, hL_tendsto⟩, hg_int, hg_integral_le⟩

/-- If `H : ℝ → ℝ` converges to `L` as `t → ∞` and `t ↦ H t / t` is integrable on `(T, ∞)` for
some `T : ℝ`, then `L = 0`. -/
theorem eq_zero_of_tendsto_of_integrableOn_div_id {T : ℝ} {H : ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto H atTop (𝓝 L))
    (hint : IntegrableOn (fun t ↦ H t / t) (Set.Ioi T) volume) :
    L = 0 := by
  by_contra hne
  have hL_pos : 0 < |L| := abs_pos.mpr hne
  obtain ⟨M₀, hM₀⟩ :=
    eventually_atTop.mp (hlim.abs.eventually (Ici_mem_nhds (half_lt_self hL_pos)))
  set M : ℝ := max (max T 1) M₀
  have hTM : T ≤ M := (le_max_left T 1).trans (le_max_left _ _)
  have h1M : 1 ≤ M := (le_max_right T 1).trans (le_max_left _ _)
  have hM₀M : M₀ ≤ M := le_max_right _ _
  have hint_M : IntegrableOn (fun t ↦ H t / t) (Set.Ioi M) volume :=
    hint.mono_set (Set.Ioi_subset_Ioi hTM)
  have hrpow_meas : AEStronglyMeasurable (fun t : ℝ ↦ (|L| / 2) * t ^ (-1 : ℝ))
      (volume.restrict (Set.Ioi M)) := by
    refine (continuousOn_const.mul ?_).aestronglyMeasurable measurableSet_Ioi
    exact fun t ht ↦ (Real.continuousAt_rpow_const t (-1)
      (Or.inl (lt_of_lt_of_le zero_lt_one (h1M.trans ht.le)).ne')).continuousWithinAt
  have hrpow_mul_int : IntegrableOn (fun t : ℝ ↦ (|L| / 2) * t ^ (-1 : ℝ)) (Set.Ioi M) volume := by
    refine hint_M.norm.mono' hrpow_meas ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (h1M.trans ht.le)
    have hHt : |L| / 2 ≤ |H t| := hM₀ t (hM₀M.trans ht.le)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht_pos.le _)),
      Real.rpow_neg_one, ← div_eq_mul_inv, Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
    exact div_le_div_of_nonneg_right hHt ht_pos.le
  have hrpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioi M) volume := by
    have hmul : IntegrableOn (fun t : ℝ ↦ (|L| / 2)⁻¹ * ((|L| / 2) * t ^ (-1 : ℝ)))
        (Set.Ioi M) volume := hrpow_mul_int.const_mul (|L| / 2)⁻¹
    refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (half_pos hL_pos).ne', one_mul]
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := M) le_rfl hrpow_int

/-- **Shifted discrete Lyapunov dissipation and telescoping bound.** Suppose `E, g : ℕ → ℝ`
satisfy `0 ≤ E k`, `0 ≤ g k`, and `g k ≤ E k - E (k + 1)` for all `k ≥ K`. Then `E` is
nonincreasing from `K` onward, converges to a nonnegative finite limit, `g` is summable with
`∑' j, g (K + j) ≤ E K`, and `g k → 0` as `k → ∞`. -/
theorem antitoneFrom_and_summable_of_le_sub_succ {K : ℕ} {E g : ℕ → ℝ}
    (hE_nonneg : ∀ k ≥ K, 0 ≤ E k)
    (hg_nonneg : ∀ k ≥ K, 0 ≤ g k)
    (hstep : ∀ k ≥ K, g k ≤ E k - E (k + 1)) :
    (∀ m n, K ≤ m → m ≤ n → E n ≤ E m) ∧
      (∃ L : ℝ, 0 ≤ L ∧ Tendsto E atTop (𝓝 L)) ∧
      Summable g ∧
      Summable (fun j : ℕ ↦ g (K + j)) ∧
      (∑' j : ℕ, g (K + j)) ≤ E K ∧
      Tendsto g atTop (𝓝 0) := by
  have hanti_shift : Antitone (fun j : ℕ ↦ E (K + j)) :=
    antitone_nat_of_succ_le fun j ↦ by
      have hk : K ≤ K + j := Nat.le_add_right K j
      have hs := hstep (K + j) hk
      rw [Nat.add_assoc] at hs
      linarith [hg_nonneg (K + j) hk]
  have hmono : ∀ m n, K ≤ m → m ≤ n → E n ≤ E m := fun m n hKm hmn ↦ by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hKm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hKm.trans hmn)
    exact hanti_shift (by omega)
  have hbdd_shift : BddBelow (Set.range fun j : ℕ ↦ E (K + j)) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact hE_nonneg (K + j) (Nat.le_add_right K j)⟩
  have hE_shift_lim : Tendsto (fun j : ℕ ↦ E (K + j)) atTop
      (𝓝 (⨅ j : ℕ, E (K + j))) := tendsto_atTop_ciInf hanti_shift hbdd_shift
  set L : ℝ := ⨅ j : ℕ, E (K + j)
  have hE_lim : Tendsto E atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat K]
    exact hE_shift_lim.congr fun j ↦ by rw [Nat.add_comm]
  have hL_nonneg : 0 ≤ L := ge_of_tendsto hE_lim ((eventually_ge_atTop K).mono hE_nonneg)
  have hsum_bound : ∀ N : ℕ, ∑ j ∈ Finset.range N, g (K + j) ≤ E K := fun N ↦ by
    have htele : ∑ j ∈ Finset.range N, g (K + j) ≤ E K - E (K + N) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ← Nat.add_assoc]
        have hk : K ≤ K + N := Nat.le_add_right K N
        linarith [hstep (K + N) hk]
    linarith [hE_nonneg (K + N) (Nat.le_add_right K N)]
  have hg_shift_nn : ∀ j : ℕ, 0 ≤ g (K + j) := fun j ↦ hg_nonneg (K + j) (Nat.le_add_right K j)
  have hg_shift_sum : Summable (fun j : ℕ ↦ g (K + j)) :=
    summable_of_sum_range_le hg_shift_nn hsum_bound
  have hg_tsum_le : (∑' j : ℕ, g (K + j)) ≤ E K :=
    hg_shift_sum.tsum_le_of_sum_range_le hsum_bound
  have hg_sum : Summable g := by
    refine (summable_nat_add_iff K).mp ?_
    exact hg_shift_sum.congr fun j ↦ by rw [Nat.add_comm]
  exact ⟨hmono, ⟨L, hL_nonneg, hE_lim⟩, hg_sum, hg_shift_sum, hg_tsum_le, hg_sum.tendsto_atTop_zero⟩

/-- **Discrete Lyapunov dissipation and telescoping bound from `0`.** Specialization of
`Papers.arxiv_2412_09077.antitoneFrom_and_summable_of_le_sub_succ` at `K = 0`. -/
theorem antitone_and_summable_of_le_sub_succ {E g : ℕ → ℝ}
    (hE_nonneg : ∀ k, 0 ≤ E k)
    (hg_nonneg : ∀ k, 0 ≤ g k)
    (hstep : ∀ k, g k ≤ E k - E (k + 1)) :
    Antitone E ∧
      (∃ L : ℝ, 0 ≤ L ∧ Tendsto E atTop (𝓝 L)) ∧
      Summable g ∧
      (∑' k : ℕ, g k) ≤ E 0 ∧
      Tendsto g atTop (𝓝 0) := by
  obtain ⟨hmono, hL, hg_sum, _, hg_tsum, hg_zero⟩ :=
    antitoneFrom_and_summable_of_le_sub_succ (K := 0)
      (fun k _ ↦ hE_nonneg k) (fun k _ ↦ hg_nonneg k) (fun k _ ↦ hstep k)
  refine ⟨fun m n hmn ↦ hmono m n (Nat.zero_le m) hmn, hL, hg_sum, ?_, hg_zero⟩
  simpa using hg_tsum

/-- If `H : ℕ → ℝ` converges to `L` and `k ↦ H k / (k : ℝ)` is summable, then `L = 0`. -/
theorem eq_zero_of_tendsto_of_summable_div_natCast {H : ℕ → ℝ} {L : ℝ}
    (hlim : Tendsto H atTop (𝓝 L))
    (hsum : Summable (fun k : ℕ ↦ H k / (k : ℝ))) :
    L = 0 := by
  by_contra hne
  have hL_pos : 0 < |L| := abs_pos.mpr hne
  obtain ⟨K₀, hK₀⟩ :=
    eventually_atTop.mp (hlim.abs.eventually (Ici_mem_nhds (half_lt_self hL_pos)))
  set K : ℕ := max K₀ 1
  have hK₀_le : K₀ ≤ K := le_max_left K₀ 1
  have h1_le : 1 ≤ K := le_max_right K₀ 1
  have hshift_norm : Summable (fun j : ℕ ↦ ‖H (j + K) / ((j + K : ℕ) : ℝ)‖) :=
    (summable_nat_add_iff K).mpr hsum.norm
  have hdom : Summable (fun j : ℕ ↦ (|L| / 2) * (1 / ((j + K : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) hshift_norm
    have hk_pos : (0 : ℝ) < ((j + K : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (h1_le.trans (Nat.le_add_left K j))
    have hHK : |L| / 2 ≤ |H (j + K)| := hK₀ (j + K) (hK₀_le.trans (Nat.le_add_left K j))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hk_pos, mul_one_div]
    exact div_le_div_of_nonneg_right hHK hk_pos.le
  have hharm_shift : Summable (fun j : ℕ ↦ 1 / ((j + K : ℕ) : ℝ)) := by
    have hmul := hdom.mul_left (|L| / 2)⁻¹
    refine hmul.congr fun j ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ (half_pos hL_pos).ne', one_mul]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff K).mp hharm_shift)

/-- If `H : ℕ → ℝ` converges to `L` and `k ↦ H k / ((k : ℝ) + 1)` is summable, then `L = 0`. -/
theorem eq_zero_of_tendsto_of_summable_div_succ {H : ℕ → ℝ} {L : ℝ}
    (hlim : Tendsto H atTop (𝓝 L))
    (hsum : Summable (fun k : ℕ ↦ H k / ((k : ℝ) + 1))) :
    L = 0 := by
  let H' : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | k + 1 => H k
  have hlim' : Tendsto H' atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hlim
  have hsum' : Summable (fun n : ℕ ↦ H' n / (n : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    exact hsum.congr fun k ↦ by dsimp [H']; push_cast; rfl
  exact eq_zero_of_tendsto_of_summable_div_natCast hlim' hsum'

end Papers.arxiv_2412_09077
