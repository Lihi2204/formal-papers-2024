module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11526.DiscreteEntropyLimit

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrete Weak Consistency and Kružkov Entropy Residual for Follow-the-Leader

This module establishes the moving-cell calculus, the quantitative $O(1/N)$ discrete weak-form
residual bound, weak-solution limit consistency, and the quantitative discrete Kružkov entropy
inequality on $[t_1, T]$ along Follow-the-Leader trajectories in Ancona, Bentaibi, and Rossi
(`arXiv:2403.11526v1`):

## Main declarations

* `lipschitzOnWith_shiftedKruzkovFlux`: Lipschitz continuity on $[0, 1]$ of the shifted Kružkov
  entropy flux $u \mapsto \mathrm{sign}(u - k)\,(f(u) - f(k)) - f(k)$ with constant
  $L + v_{\max}$.
* `lipschitzOnWith_coord_discreteDensity` and `continuousOn_discreteVelTotalVariation`: regularity
  of discrete cell densities and discrete velocity total variation on $[0, +\infty)$.
* `discrete_weak_lwr_residual_le`: quantitative $O(1/N)$ weak-form residual bound via the empirical
  test functional $t \mapsto \frac{1}{N} \sum_{j=0}^{N-1} \varphi(t, x_j(t))$ (requiring zero
  total-variation bounds).
* `hasDerivAt_cell_integral` and `discrete_kruzkov_entropy_residual_le`: moving-cell Leibniz rule
  and quantitative discrete Kružkov entropy inequality on $[t_1, T]$ with velocity-TV error
  $-\frac{M}{N} \int_{[t_1, T]} \mathrm{TV}(v(\rho^{E,N}(t)); \mathbb{R})\,dt$.

## Source correspondence (`arXiv:2403.11526v1`)

* Step 2 of `\label{thm:micromacrointro}` (`main.tex` lines 2116--2139) and Definitions
  `\label{def:weaksol}`--`\label{def:entsol}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ContDiff NNReal ENNReal Topology

/-! ### Section 1: Regularity Helpers and Moving-Cell Calculus -/

private lemma deriv_fst_eq_fderiv_res {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun s ↦ φ (s, p.2)) p.1 = fderiv ℝ φ p (1, 0) := by
  have harg : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := by
    simpa using ((hasFDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2).hasFDerivAt).hasDerivAt
  exact ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 harg).deriv

private lemma deriv_snd_eq_fderiv_res {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) := by
  have harg : HasDerivAt (fun y : ℝ ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 := by
    simpa using ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk (hasFDerivAt_id p.2)).hasDerivAt
  exact ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 harg).deriv

private lemma hasDerivAt_comp_spacetime {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ)
    {c : ℝ → ℝ} {t c' : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ φ (s, c s))
      (deriv (fun s ↦ φ (s, c t)) t + c' * deriv (fun y ↦ φ (t, y)) (c t)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ (s, c s)) ((1 : ℝ), c') t := by
    simpa using ((hasFDerivAt_id t).prodMk hc.hasFDerivAt).hasDerivAt
  have hd := (h1.differentiable one_ne_zero (t, c t)).hasFDerivAt.comp_hasDerivAt t harg
  refine hd.congr_deriv ?_
  have hvec : ((1 : ℝ), c') = ((1 : ℝ), (0 : ℝ)) + c' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [deriv_fst_eq_fderiv_res h1 (t, c t), deriv_snd_eq_fderiv_res h1 (t, c t), hvec,
    ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, smul_eq_mul]

/-- A continuous function on $\mathbb{R}$ vanishing outside $(-T, T)$ is Lebesgue integrable. -/
theorem integrable_slice_of_vanish {ψ : ℝ → ℝ} (hcont : Continuous ψ) {T : ℝ}
    (hvan : ∀ ξ : ℝ, T ≤ |ξ| → ψ ξ = 0) : Integrable ψ volume := by
  let R : ℝ := max T 0
  have hind : Integrable (indicator (Icc (-R) R) fun _ : ℝ ↦ (1 : ℝ)) volume :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine (hind.const_mul (max B 0)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ Icc (-R) R
  · rw [indicator_of_mem hξ, mul_one]
    exact (hB ξ hξ).trans (le_max_left B 0)
  · have habs : T ≤ |ξ| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hξ
      rcases hξ with hlt | hgt
      · exact (le_max_left T 0).trans ((by linarith : R < -ξ).le.trans (neg_le_abs ξ))
      · exact (le_max_left T 0).trans ((by linarith : R < ξ).le.trans (le_abs_self ξ))
    rw [indicator_of_notMem hξ, mul_zero, hvan ξ habs, norm_zero]

private lemma sum_tele_fin_res {N : ℕ} (y : Fin (N + 1) → ℝ) :
    ∑ j : Fin N, (y j.succ - y j.castSucc) = y (Fin.last N) - y 0 := by
  induction N with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ y i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hprev
    rw [hprev, Fin.succ_last]; ring

private lemma cell_avg_sub_left_le {N : ℕ} {a b : ℝ} (hab : a < b)
    {M : ℝ≥0} {ψ : ℝ → ℝ} (hlip : LipschitzWith M ψ) :
    |((((1 : ℝ) / N) / (b - a)) * ∫ ξ in Ico a b, ψ ξ) - ((1 : ℝ) / N) * ψ a| ≤
      ((M : ℝ) / N) * (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint : IntegrableOn ψ (Ico a b) volume :=
    hlip.continuous.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ ψ a) (Ico a b) volume :=
    integrableOn_const measure_Ico_lt_top.ne
  have hconst_eq : ((1 : ℝ) / N) * ψ a =
      (((1 : ℝ) / N) / (b - a)) * ∫ _ in Ico a b, ψ a := by
    rw [setIntegral_const, Real.volume_real_Ico, max_eq_left hba.le, smul_eq_mul]
    field_simp [hba.ne']
  rw [hconst_eq, ← mul_sub, ← integral_sub hint hconst_int, abs_mul,
    abs_of_nonneg (div_nonneg (by positivity) hba.le)]
  have hpt : ∀ ξ ∈ Ico a b, |ψ ξ - ψ a| ≤ (M : ℝ) * (b - a) := fun ξ hξ ↦ by
    have hd := hlip.dist_le_mul ξ a
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hξ.1)] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hξ.2.le a) M.coe_nonneg)
  have hint_le : |∫ ξ in Ico a b, (ψ ξ - ψ a)| ≤ (b - a) * ((M : ℝ) * (b - a)) := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (setIntegral_mono_on (hint.sub hconst_int).abs
      (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico hpt).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ico, max_eq_left hba.le, smul_eq_mul]
  calc
    (((1 : ℝ) / N) / (b - a)) * |∫ ξ in Ico a b, (ψ ξ - ψ a)|
      ≤ (((1 : ℝ) / N) / (b - a)) * ((b - a) * ((M : ℝ) * (b - a))) :=
        mul_le_mul_of_nonneg_left hint_le (div_nonneg (by positivity) hba.le)
    _ = ((M : ℝ) / N) * (b - a) := by field_simp [hba.ne']

/-- If a space-time integrand vanishes on $(0, t_1] \times \mathbb{R}$ and $(T, +\infty) \times
\mathbb{R}$ for $0 \le t_1$, its integral over $(0, +\infty) \times \mathbb{R}$ equals its integral
over $[t_1, T] \times \mathbb{R}$. -/
theorem setIntegral_Ioi_prod_eq_Icc_prod_of_vanish {t₁ T : ℝ} (ht₁ : 0 ≤ t₁) {F : ℝ × ℝ → ℝ}
    (hvan_lo : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ t₁ → F p = 0)
    (hvan_hi : ∀ p : ℝ × ℝ, T < p.1 → F p = 0) :
    (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), F p) =
      ∫ p in Icc t₁ T ×ˢ (univ : Set ℝ), F p := by
  have hsub_ioi : Ioc t₁ T ×ˢ (univ : Set ℝ) ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
    prod_mono (fun s hs ↦ ht₁.trans_lt hs.1) le_rfl
  have hind : indicator (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) F =
      indicator (Ioc t₁ T ×ˢ (univ : Set ℝ)) F := funext fun p ↦ by
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
    · by_cases hp1 : p.1 ≤ t₁
      · have hnm : p ∉ Ioc t₁ T ×ˢ (univ : Set ℝ) := fun h ↦ not_lt_of_ge hp1 h.1.1
        rw [indicator_of_mem hp, indicator_of_notMem hnm, hvan_lo p hp.1 hp1]
      · by_cases hpT : p.1 ≤ T
        · have hm : p ∈ Ioc t₁ T ×ˢ (univ : Set ℝ) := ⟨⟨not_le.mp hp1, hpT⟩, trivial⟩
          rw [indicator_of_mem hp, indicator_of_mem hm]
        · have hnm : p ∉ Ioc t₁ T ×ˢ (univ : Set ℝ) := fun h ↦ hpT h.1.2
          rw [indicator_of_mem hp, indicator_of_notMem hnm, hvan_hi p (not_le.mp hpT)]
    · have hnm : p ∉ Ioc t₁ T ×ˢ (univ : Set ℝ) := fun h ↦ hp (hsub_ioi h)
      rw [indicator_of_notMem hp, indicator_of_notMem hnm]
  have hae_set : (Ioc t₁ T ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ)) =ᵐ[volume]
      Icc t₁ T ×ˢ (univ : Set ℝ) := by
    have hnull : volume (({t₁} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    refine (ae_eq_set).mpr ⟨measure_mono_null (fun p hp ↦ ?_) hnull,
      measure_mono_null (fun p hp ↦ ?_) hnull⟩
    · exact False.elim (hp.2 ⟨Ioc_subset_Icc_self hp.1.1, trivial⟩)
    · exact ⟨mem_singleton_iff.mpr
        (le_antisymm (not_lt.mp fun hlt ↦ hp.2 ⟨⟨hlt, hp.1.1.2⟩, trivial⟩) hp.1.1.1), trivial⟩
  rw [← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ), hind,
    integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    setIntegral_congr_set hae_set]

/-- Spatial slice measurability $\xi \mapsto \rho^{E,N}(t, \xi)$ for every $N$, $x$, and $t$. -/
theorem measurable_eulerianDensity_slice (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    Measurable (eulerianDensity N x t) := by
  have heq : eulerianDensity N x t = fun ξ ↦ ∑ j : Fin N,
      indicator (Ico (x t j.castSucc) (x t j.succ)) (fun _ ↦ discreteDensity N x t j) ξ :=
    funext (eulerianDensity_apply N x t)
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.indicator measurableSet_Ico

/-- Space-time integrability of $H(\rho^{E,N}(t, \xi)) \, \psi(t, \xi)$ on $(0, +\infty) \times
\mathbb{R}$ and $[t_1, T] \times \mathbb{R}$ for continuous $H : [0, 1] \to \mathbb{R}$ and
compactly supported continuous $\psi$. -/
theorem integrableOn_eulerianDensity_comp_mul {v : ℝ → ℝ}
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Icc 0 1))
    {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ) {t₁ T : ℝ} {M : ℝ≥0} (ht₁ : 0 ≤ t₁)
    (hψ_bd : ∀ p : ℝ × ℝ, |ψ p| ≤ M)
    (hψ_van : ∀ p : ℝ × ℝ, T ≤ |p.1| ∨ T ≤ |p.2| → ψ p = 0) :
    IntegrableOn (fun p : ℝ × ℝ ↦ H (eulerianDensity N x p.1 p.2) * ψ p)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume ∧
    IntegrableOn (fun p : ℝ × ℝ ↦ H (eulerianDensity N x p.1 p.2) * ψ p)
      (Icc t₁ T ×ˢ (univ : Set ℝ)) volume := by
  let Hcl : ℝ → ℝ := fun r ↦ H (max 0 (min 1 r))
  have hHcl_cont : Continuous Hcl :=
    hH_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  obtain ⟨BH, hBH⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hH_cont
  let C_top : ℝ := max BH 0 * (M : ℝ)
  let rect : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc (-T) T
  have hdom : Integrable (rect.indicator fun _ : ℝ × ℝ ↦ C_top) volume :=
    (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  have hmeas_g : Measurable (fun p : ℝ × ℝ ↦ Hcl (eulerianDensity N x (max 0 p.1) p.2) * ψ p) :=
    (hHcl_cont.measurable.comp hx.measurable_eulerianDensity_max_zero).mul hψ_cont.measurable
  have hg_int : Integrable (fun p : ℝ × ℝ ↦ Hcl (eulerianDensity N x (max 0 p.1) p.2) * ψ p)
      volume := by
    refine hdom.mono' hmeas_g.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ rect
    · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
      have hm : max 0 (min 1 (eulerianDensity N x (max 0 p.1) p.2)) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
      have h1' : |Hcl (eulerianDensity N x (max 0 p.1) p.2)| ≤ BH := by
        simpa [Real.norm_eq_abs, Hcl] using hBH _ hm
      have h1 : |Hcl (eulerianDensity N x (max 0 p.1) p.2)| ≤ max BH 0 :=
        h1'.trans (le_max_left BH 0)
      exact mul_le_mul h1 (hψ_bd p) (abs_nonneg _) (le_max_right BH 0)
    · have hout : T ≤ |p.1| ∨ T ≤ |p.2| := by
        by_contra hno; push Not at hno
        exact hp ⟨abs_le.mp hno.1.le, abs_le.mp hno.2.le⟩
      rw [indicator_of_notMem hp, hψ_van p hout, mul_zero, norm_zero]
  have heq_pos : ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      Hcl (eulerianDensity N x (max 0 p.1) p.2) * ψ p =
        H (eulerianDensity N x p.1 p.2) * ψ p := fun p hp1 ↦ by
    have hb := eulerianDensity_mem_Icc hx.pos
      ((isInitialVehicleConfig_iff _ _).mpr (hx.gap_ge hp1)) p.2
    dsimp only [Hcl]
    rw [max_eq_right hp1, min_eq_right hb.2, max_eq_right hb.1]
  exact ⟨hg_int.integrableOn.congr_fun (fun p hp ↦ heq_pos p hp.1.le)
      (measurableSet_Ioi.prod MeasurableSet.univ),
    hg_int.integrableOn.congr_fun (fun p hp ↦ heq_pos p (ht₁.trans hp.1.1))
      (measurableSet_Icc.prod MeasurableSet.univ)⟩

/-- For $k \in [0, 1]$ and `IsVelocityV1 v L`, the shifted Kružkov entropy flux
$u \mapsto \mathrm{sign}(u - k)\,(f(u) - f(k)) - f(k)$ is Lipschitz on $[0, 1]$ with constant
$L + v_{\max}$. -/
theorem lipschitzOnWith_shiftedKruzkovFlux {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) :
    LipschitzOnWith (L + Real.toNNReal (vmax v))
      (fun u ↦ Real.sign (u - k) * (lwrFlux v u - lwrFlux v k) - lwrFlux v k) (Icc 0 1) := by
  have hfl_l := lipschitzOnWith_lwrFlux hv1
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux,
    TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux, sub_sub_sub_cancel_right,
    TauCeti.PDE.kruzkovFlux_apply, TauCeti.PDE.kruzkovFlux_apply]
  by_cases hka : k ≤ a <;> by_cases hkb : k ≤ b
  · rw [ite_eq_left hka, ite_eq_left hkb, sub_sub_sub_cancel_right]
    simpa [Real.dist_eq] using hfl_l.dist_le_mul a ha b hb
  · rw [ite_eq_left hka, ite_eq_right hkb]
    have hd1 := hfl_l.dist_le_mul a ha k hk; have hd2 := hfl_l.dist_le_mul k hk b hb
    rw [Real.dist_eq, Real.dist_eq] at hd1 hd2
    have habs_ab : |a - k| + |k - b| = |a - b| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hka),
        abs_of_nonneg (sub_nonneg.mpr (not_le.mp hkb).le),
        abs_of_nonneg (by linarith [not_le.mp hkb])]; ring
    rw [show (lwrFlux v a - lwrFlux v k) - (lwrFlux v k - lwrFlux v b) =
      (lwrFlux v a - lwrFlux v k) + (lwrFlux v b - lwrFlux v k) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (lwrFlux v b)]
    exact (add_le_add hd1 hd2).trans_eq (by rw [← mul_add, habs_ab])
  · rw [ite_eq_right hka, ite_eq_left hkb]
    have hd1 := hfl_l.dist_le_mul k hk a ha; have hd2 := hfl_l.dist_le_mul b hb k hk
    rw [Real.dist_eq, Real.dist_eq] at hd1 hd2
    have habs_ab : |k - a| + |b - k| = |a - b| := by
      rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp hka).le),
        abs_of_nonneg (sub_nonneg.mpr hkb), abs_sub_comm a b,
        abs_of_nonneg (by linarith [not_le.mp hka])]; ring
    rw [show (lwrFlux v k - lwrFlux v a) - (lwrFlux v b - lwrFlux v k) =
      (lwrFlux v k - lwrFlux v a) + (lwrFlux v k - lwrFlux v b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (lwrFlux v k) (lwrFlux v b)]
    exact (add_le_add hd1 hd2).trans_eq (by rw [← mul_add, habs_ab])
  · rw [ite_eq_right hka, ite_eq_right hkb,
      show (lwrFlux v k - lwrFlux v a) - (lwrFlux v k - lwrFlux v b) =
        -(lwrFlux v a - lwrFlux v b) by ring, abs_neg]
    simpa [Real.dist_eq] using hfl_l.dist_le_mul a ha b hb

/-- Along any Follow-the-Leader trajectory, each discrete cell density $s \mapsto \rho_j(s)$ is
Lipschitz on $[0, +\infty)$ with constant $N v_{\max}$. -/
theorem lipschitzOnWith_coord_discreteDensity {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (j : Fin N) :
    LipschitzOnWith (Real.toNNReal ((N : ℝ) * vmax v))
      (fun s ↦ discreteDensity N x s j) (Ici 0) := by
  let vNode : ℝ → Fin (N + 1) → ℝ := fun s ↦
    Fin.lastCases (vmax v) (fun i ↦ v (discreteDensity N x s i))
  have hd_j : ∀ s ≥ 0, HasDerivWithinAt (fun u ↦ discreteDensity N x u j)
      (-(N : ℝ) * (discreteDensity N x s j) ^ 2 *
        (vNode s j.succ - vNode s j.castSucc)) (Ici 0) s := fun s hs ↦ by
    by_cases hj : j.val + 1 < N
    · let i : Fin (N - 1) := ⟨j.val, by omega⟩
      have hi0 : (⟨i.val, by omega⟩ : Fin N) = j := Fin.ext rfl
      have hi1 : (⟨i.val + 1, by omega⟩ : Fin N) = ⟨j.val + 1, hj⟩ := Fin.ext rfl
      have hsucc_eq : j.succ = (⟨j.val + 1, hj⟩ : Fin N).castSucc := Fin.ext rfl
      have hd := hx.hasDerivWithinAt_discreteDensity_castSucc hs i
      rw [hi0, hi1] at hd
      refine hd.congr_deriv ?_
      dsimp only [vNode]
      rw [hsucc_eq, Fin.lastCases_castSucc, Fin.lastCases_castSucc]; ring
    · have hj_last : (⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩ : Fin N) = j := by
        have := j.isLt; ext; change N - 1 = j.val; omega
      have hsucc_last : j.succ = Fin.last N := by
        have := j.isLt; ext; simp [Fin.last]; omega
      have hd := hx.hasDerivWithinAt_discreteDensity_last hs
      rw [hj_last] at hd
      refine hd.congr_deriv ?_
      dsimp only [vNode]
      rw [hsucc_last, Fin.lastCases_last, Fin.lastCases_castSucc]
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Ici 0) hd_j fun s hs ↦ ?_
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg N) hv.vmax_pos.le)]
  have hρ := hx.discreteDensity_mem_Ioc hs j
  have hρ_sq : (discreteDensity N x s j) ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
  have hv_bds : ∀ i : Fin (N + 1), 0 ≤ vNode s i ∧ vNode s i ≤ vmax v := fun i ↦ by
    refine Fin.lastCases ?_ ?_ i
    · dsimp only [vNode]; rw [Fin.lastCases_last]; exact ⟨hv.vmax_pos.le, le_rfl⟩
    · intro k; dsimp only [vNode]; rw [Fin.lastCases_castSucc]
      exact hv.bounds (Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs k))
  have hv_diff : |vNode s j.succ - vNode s j.castSucc| ≤ vmax v :=
    abs_sub_le_iff.mpr ⟨by linarith [(hv_bds j.succ).2, (hv_bds j.castSucc).1],
      by linarith [(hv_bds j.castSucc).2, (hv_bds j.succ).1]⟩
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg N), abs_of_nonneg (sq_nonneg _)]
  calc
    (N : ℝ) * (discreteDensity N x s j) ^ 2 * |vNode s j.succ - vNode s j.castSucc|
      ≤ (N : ℝ) * 1 * vmax v :=
        mul_le_mul (mul_le_mul_of_nonneg_left hρ_sq (Nat.cast_nonneg N)) hv_diff
          (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg N) zero_le_one)
    _ = (N : ℝ) * vmax v := by ring

/-- Along any Follow-the-Leader trajectory, the discrete velocity total variation
$t \mapsto \mathrm{TV}(v(\rho^{E,N}(t)); \mathbb{R})$ is continuous on $[0, +\infty)$. -/
theorem continuousOn_discreteVelTotalVariation {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) :
    ContinuousOn (fun t ↦ discreteVelTotalVariation v N x t) (Ici 0) := by
  have hN : 0 < N := hx.pos
  rw [funext fun t ↦ discreteVelTotalVariation_of_pos v hN x t]
  have hv_c : ∀ j : Fin N, ContinuousOn (fun t ↦ v (discreteDensity N x t j)) (Ici 0) :=
    fun j ↦ hv1.continuousOn.comp
      (lipschitzOnWith_coord_discreteDensity hv1 hx j).continuousOn
      fun s hs ↦ Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs j)
  have hmid_c : ContinuousOn (fun t ↦ ∑ i : Fin (N - 1),
      |v (discreteDensity N x t ⟨i.val + 1, by omega⟩) -
        v (discreteDensity N x t ⟨i.val, by omega⟩)|) (Ici 0) := by
    have hfn : (fun t ↦ ∑ i : Fin (N - 1),
        |v (discreteDensity N x t ⟨i.val + 1, by omega⟩) -
          v (discreteDensity N x t ⟨i.val, by omega⟩)|) =
        ∑ i : Fin (N - 1), fun t ↦
          |v (discreteDensity N x t ⟨i.val + 1, by omega⟩) -
            v (discreteDensity N x t ⟨i.val, by omega⟩)| :=
      funext fun _ ↦ by simp only [Finset.sum_apply]
    rw [hfn]
    exact Finset.sum_induction _ (fun f ↦ ContinuousOn f (Ici 0)) (fun _ _ hf hg ↦ hf.add hg)
      continuousOn_const fun i _ ↦
        ((hv_c ⟨i.val + 1, by omega⟩).sub (hv_c ⟨i.val, by omega⟩)).abs
  exact (((hv_c ⟨0, hN⟩).sub continuousOn_const).abs.add hmid_c).add
    (((hv_c ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩).sub continuousOn_const).abs)

/-! ### Section 2: Discrete Weak-Form Residual Bound -/

/-- Quantitative $O(1/N)$ discrete weak-form residual bound along any Follow-the-Leader trajectory,
derived by comparing $\rho^{E,N}$ against the empirical test functional
$t \mapsto \frac{1}{N} \sum_{j=0}^{N-1} \varphi(t, x_j(t))$ without total-variation bounds. -/
theorem discrete_weak_lwr_residual_le {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x)
    {φ : ℝ × ℝ → ℝ} (hφ : ScalarConservation.IsSpacetimeTest φ)
    {T : ℝ} {M : ℝ≥0} (hT : 1 ≤ T)
    (hlip_φ : LipschitzWith M φ)
    (hlip_dt : LipschitzWith M (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1))
    (hlip_dx : LipschitzWith M (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2))
    (hb_φ : ∀ p : ℝ × ℝ, |φ p| ≤ M ∧
      |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ M ∧
      |deriv (fun y ↦ φ (p.1, y)) p.2| ≤ M)
    (hvan : ∀ p : ℝ × ℝ, T ≤ |p.1| ∨ T ≤ |p.2| →
      φ p = 0 ∧ deriv (fun s ↦ φ (s, p.2)) p.1 = 0 ∧ deriv (fun y ↦ φ (p.1, y)) p.2 = 0) :
    |((∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        (eulerianDensity N x p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
          lwrFlux v (eulerianDensity N x p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) +
      ∫ ξ : ℝ, eulerianDensity N x 0 ξ * φ (0, ξ))| ≤
      ((M : ℝ) / N) * ((x 0 (Fin.last N) - x 0 0) +
        T * (1 + vmax v) * (x 0 (Fin.last N) - x 0 0 + T * vmax v)) := by
  have hN : 0 < N := hx.pos
  have h0T : 0 ≤ T := by linarith
  have h1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  let dtφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let dxφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ (p.1, y)) p.2
  have hemp_j : ∀ j : Fin N,
      (∫ t in Icc 0 T,
        (dtφ (t, x t j.castSucc) + v (discreteDensity N x t j) * dxφ (t, x t j.castSucc))) +
        φ (0, x 0 j.castSucc) = 0 := fun j ↦ by
    have hc_j : ContinuousOn (fun s ↦ φ (s, x s j.castSucc)) (Icc 0 T) :=
      hφ.contDiff.continuous.continuousOn.comp
        (continuousOn_id.prodMk ((hx.continuousOn_coord j.castSucc).mono Icc_subset_Ici_self))
        (mapsTo_univ _ _)
    have hρ_cont : ContinuousOn (fun s ↦ discreteDensity N x s j) (Icc 0 T) :=
      (lipschitzOnWith_coord_discreteDensity hv1 hx j).continuousOn.mono Icc_subset_Ici_self
    have hd_cont : ContinuousOn
        (fun t ↦ dtφ (t, x t j.castSucc) + v (discreteDensity N x t j) * dxφ (t, x t j.castSucc))
        (Icc 0 T) := by
      have hcoord : ContinuousOn (fun t : ℝ ↦ (t, x t j.castSucc)) (Icc 0 T) :=
        continuousOn_id.prodMk ((hx.continuousOn_coord j.castSucc).mono Icc_subset_Ici_self)
      exact (hlip_dt.continuous.continuousOn.comp hcoord (mapsTo_univ _ _)).add
        ((hv1.continuousOn.comp hρ_cont fun s hs ↦
          Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs.1 j)).mul
          (hlip_dx.continuous.continuousOn.comp hcoord (mapsTo_univ _ _)))
    have hderiv_j : ∀ t ∈ Ioo 0 T,
        HasDerivWithinAt (fun s ↦ φ (s, x s j.castSucc))
          (dtφ (t, x t j.castSucc) + v (discreteDensity N x t j) * dxφ (t, x t j.castSucc))
          (Ioi t) t := fun t ht ↦ by
      have hxd : HasDerivAt (fun s ↦ x s j.castSucc) (v (discreteDensity N x t j)) t := by
        simpa only [discreteDensity_apply] using
          (hx.hasDerivWithinAt_castSucc ht.1.le j).hasDerivAt (Ici_mem_nhds ht.1)
      exact (hasDerivAt_comp_spacetime h1 hxd).hasDerivWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le h0T hc_j hderiv_j
      (hd_cont.intervalIntegrable_of_Icc h0T)
    rw [intervalIntegral.integral_of_le h0T, setIntegral_congr_set Ioc_ae_eq_Icc,
      (hvan (T, x T j.castSucc) (Or.inl (by rw [abs_of_nonneg h0T]))).1, zero_sub] at hftc
    linarith
  let D_emp : ℝ → ℝ := fun t ↦
    ((1 : ℝ) / N) * ∑ j : Fin N,
      (dtφ (t, x t j.castSucc) + v (discreteDensity N x t j) * dxφ (t, x t j.castSucc))
  let J_emp0 : ℝ := ((1 : ℝ) / N) * ∑ j : Fin N, φ (0, x 0 j.castSucc)
  have hD_int_j : ∀ j : Fin N, IntegrableOn
      (fun t ↦ dtφ (t, x t j.castSucc) + v (discreteDensity N x t j) * dxφ (t, x t j.castSucc))
      (Icc 0 T) volume := fun j ↦ by
    have hρ_cont : ContinuousOn (fun s ↦ discreteDensity N x s j) (Icc 0 T) :=
      (lipschitzOnWith_coord_discreteDensity hv1 hx j).continuousOn.mono Icc_subset_Ici_self
    have hcoord : ContinuousOn (fun t : ℝ ↦ (t, x t j.castSucc)) (Icc 0 T) :=
      continuousOn_id.prodMk ((hx.continuousOn_coord j.castSucc).mono Icc_subset_Ici_self)
    exact ((hlip_dt.continuous.continuousOn.comp hcoord (mapsTo_univ _ _)).add
      ((hv1.continuousOn.comp hρ_cont fun s hs ↦
        Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs.1 j)).mul
        (hlip_dx.continuous.continuousOn.comp hcoord (mapsTo_univ _ _)))).integrableOn_Icc
  have hemp_sum : (∫ t in Icc 0 T, D_emp t) + J_emp0 = 0 := by
    dsimp only [D_emp, J_emp0]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hD_int_j j, ← mul_add,
      ← Finset.sum_add_distrib, Finset.sum_eq_zero fun j _ ↦ hemp_j j, mul_zero]
  obtain ⟨_, hi_ρ_icc⟩ := integrableOn_eulerianDensity_comp_mul hx continuousOn_id
    hlip_dt.continuous (t₁ := 0) le_rfl (fun p ↦ (hb_φ p).2.1) (fun p hp ↦ (hvan p hp).2.1)
  obtain ⟨_, hi_f_icc⟩ := integrableOn_eulerianDensity_comp_mul hx
    (lipschitzOnWith_lwrFlux hv1).continuousOn hlip_dx.continuous (t₁ := 0) le_rfl
    (fun p ↦ (hb_φ p).2.2) (fun p hp ↦ (hvan p hp).2.2)
  have hi_sum_icc : IntegrableOn
      (fun p : ℝ × ℝ ↦ eulerianDensity N x p.1 p.2 * dtφ p +
        lwrFlux v (eulerianDensity N x p.1 p.2) * dxφ p)
      (Icc 0 T ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hi_ρ_icc.add hi_f_icc
  have hioi_eq_icc :
      (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        (eulerianDensity N x p.1 p.2 * dtφ p +
          lwrFlux v (eulerianDensity N x p.1 p.2) * dxφ p)) =
      ∫ t in Icc 0 T, ∫ ξ : ℝ,
        (eulerianDensity N x t ξ * dtφ (t, ξ) +
          lwrFlux v (eulerianDensity N x t ξ) * dxφ (t, ξ)) := by
    rw [setIntegral_Ioi_prod_eq_Icc_prod_of_vanish le_rfl
      (fun _ hp1 hp0 ↦ absurd (hp1.trans_le hp0) (lt_irrefl 0))
      (fun p hp ↦ by
        have hv := hvan p (Or.inl (hp.le.trans (le_abs_self p.1)))
        dsimp only [dtφ, dxφ]; rw [hv.2.1, hv.2.2, mul_zero, mul_zero, add_zero])]
    rw [Measure.volume_eq_prod, setIntegral_prod _ hi_sum_icc]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ setIntegral_univ
  have hint_φ0 : Integrable (fun ξ : ℝ ↦ φ (0, ξ)) volume :=
    integrable_slice_of_vanish (hlip_φ.continuous.comp (continuous_const.prodMk continuous_id))
      fun ξ hξ ↦ (hvan (0, ξ) (Or.inr hξ)).1
  have herr_0 : |(∫ ξ : ℝ, eulerianDensity N x 0 ξ * φ (0, ξ)) - J_emp0| ≤
      ((M : ℝ) / N) * (x 0 (Fin.last N) - x 0 0) := by
    have hcell0 := integral_zero_norm_eulerianDensity_mul (hx.strictMono le_rfl)
      (H := id) rfl hint_φ0
    dsimp only [id] at hcell0
    rw [hcell0]; dsimp only [J_emp0]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hlip_0 : LipschitzWith M (fun ξ : ℝ ↦ φ (0, ξ)) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa [Prod.dist_eq] using hlip_φ.dist_le_mul (0, a) (0, b)
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [← Finset.mul_sum, sum_tele_fin_res])
    rw [discreteDensity_apply]
    exact cell_avg_sub_left_le ((hx.strictMono le_rfl) Fin.castSucc_lt_succ) hlip_0
  let F_eul : ℝ → ℝ := fun t ↦ ∫ ξ : ℝ,
    (eulerianDensity N x t ξ * dtφ (t, ξ) + lwrFlux v (eulerianDensity N x t ξ) * dxφ (t, ξ))
  have hF_eul_int : IntegrableOn F_eul (Icc 0 T) volume := by
    have h1_int : Integrable (fun p : ℝ × ℝ ↦ eulerianDensity N x p.1 p.2 * dtφ p +
        lwrFlux v (eulerianDensity N x p.1 p.2) * dxφ p)
        ((volume.restrict (Icc 0 T)).prod (volume.restrict (univ : Set ℝ))) := by
      rwa [Measure.prod_restrict]
    exact IntegrableOn.congr_fun h1_int.integral_prod_left
      (fun t _ ↦ setIntegral_univ) measurableSet_Icc
  have hD_emp_int : IntegrableOn D_emp (Icc 0 T) volume :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hD_int_j j).const_mul ((1 : ℝ) / N)
  have herr_slice : ∀ t ∈ Icc 0 T,
      |F_eul t - D_emp t| ≤
        ((M : ℝ) / N) * (1 + vmax v) * (x 0 (Fin.last N) - x 0 0 + T * vmax v) := by
    intro t ht
    have hmono := hx.strictMono ht.1
    have hdt_m : Measurable (fun ξ : ℝ ↦ dtφ (t, ξ)) :=
      (hlip_dt.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have hdx_m : Measurable (fun ξ : ℝ ↦ dxφ (t, ξ)) :=
      (hlip_dx.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have hint_dt : Integrable (fun ξ : ℝ ↦ dtφ (t, ξ)) volume :=
      integrable_slice_of_vanish
        (hlip_dt.continuous.comp (continuous_const.prodMk continuous_id))
        fun ξ hξ ↦ (hvan (t, ξ) (Or.inr hξ)).2.1
    have hint_dx : Integrable (fun ξ : ℝ ↦ dxφ (t, ξ)) volume :=
      integrable_slice_of_vanish
        (hlip_dx.continuous.comp (continuous_const.prodMk continuous_id))
        fun ξ hξ ↦ (hvan (t, ξ) (Or.inr hξ)).2.2
    have hi1 : Integrable (fun ξ : ℝ ↦ eulerianDensity N x t ξ * dtφ (t, ξ)) volume := by
      refine (hint_dt.const_mul 1).mono
        ((measurable_eulerianDensity_slice N x t).mul hdt_m).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ ?_)
      have hb := eulerianDensity_mem_Icc hN
        ((isInitialVehicleConfig_iff _ _).mpr (hx.gap_ge ht.1)) ξ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul, abs_of_nonneg hb.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hb.2
    have hi2 : Integrable (fun ξ : ℝ ↦ lwrFlux v (eulerianDensity N x t ξ) * dxφ (t, ξ))
        volume := by
      have hfl_cont : Continuous (fun r : ℝ ↦ lwrFlux v (max 0 (min 1 r))) :=
        (lipschitzOnWith_lwrFlux hv1).continuousOn.comp_continuous
          (continuous_const.max (continuous_const.min continuous_id))
          fun _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
      have hm_fl : Measurable (fun ξ : ℝ ↦ lwrFlux v (eulerianDensity N x t ξ)) := by
        have hfn_fl : (fun ξ : ℝ ↦ lwrFlux v (eulerianDensity N x t ξ)) =
            (fun r : ℝ ↦ lwrFlux v (max 0 (min 1 r))) ∘ eulerianDensity N x t := funext fun ξ ↦ by
          have hb := eulerianDensity_mem_Icc hN
            ((isInitialVehicleConfig_iff _ _).mpr (hx.gap_ge ht.1)) ξ
          dsimp only [Function.comp_apply]
          rw [min_eq_right hb.2, max_eq_right hb.1]
        rw [hfn_fl]
        exact hfl_cont.measurable.comp (measurable_eulerianDensity_slice N x t)
      refine (hint_dx.const_mul (vmax v)).mono
        (hm_fl.mul hdx_m).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ ?_)
      have hb := eulerianDensity_mem_Icc hN
        ((isInitialVehicleConfig_iff _ _).mpr (hx.gap_ge ht.1)) ξ
      have hvb := hv1.bounds hb
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, lwrFlux_apply, abs_mul,
        abs_of_nonneg hb.1, abs_of_nonneg hvb.1, abs_of_nonneg hv1.vmax_pos.le]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left hvb.1 hb.2).trans hvb.2) (abs_nonneg _)
    have hc1 := integral_zero_norm_eulerianDensity_mul hmono (H := id) rfl hint_dt
    have hc2 := integral_zero_norm_eulerianDensity_mul hmono (H := lwrFlux v)
      (by rw [lwrFlux_apply, zero_mul]) hint_dx
    dsimp only [id] at hc1
    have hF_sum : F_eul t = ∑ j : Fin N,
        (discreteDensity N x t j * (∫ ξ in Ico (x t j.castSucc) (x t j.succ), dtφ (t, ξ)) +
          lwrFlux v (discreteDensity N x t j) *
            ∫ ξ in Ico (x t j.castSucc) (x t j.succ), dxφ (t, ξ)) := by
      dsimp only [F_eul]
      rw [integral_add hi1 hi2, hc1, hc2, ← Finset.sum_add_distrib]
    rw [hF_sum]; dsimp only [D_emp]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hlip_t1 : LipschitzWith M (fun ξ : ℝ ↦ dtφ (t, ξ)) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa [Prod.dist_eq] using hlip_dt.dist_le_mul (t, a) (t, b)
    have hlip_t2 : LipschitzWith M (fun ξ : ℝ ↦ dxφ (t, ξ)) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa [Prod.dist_eq] using hlip_dx.dist_le_mul (t, a) (t, b)
    have hcell_t : ∀ j : Fin N,
        |(discreteDensity N x t j * (∫ ξ in Ico (x t j.castSucc) (x t j.succ), dtφ (t, ξ)) +
            lwrFlux v (discreteDensity N x t j) *
              ∫ ξ in Ico (x t j.castSucc) (x t j.succ), dxφ (t, ξ)) -
          ((1 : ℝ) / N) *
            (dtφ (t, x t j.castSucc) + v (discreteDensity N x t j) * dxφ (t, x t j.castSucc))| ≤
        ((M : ℝ) / N) * (1 + vmax v) * (x t j.succ - x t j.castSucc) := fun j ↦ by
      have hab : x t j.castSucc < x t j.succ := hmono Fin.castSucc_lt_succ
      have hb_dt := cell_avg_sub_left_le (N := N) hab hlip_t1
      have hb_dx := cell_avg_sub_left_le (N := N) hab hlip_t2
      have hvb := hv1.bounds (Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc ht.1 j))
      have hrew :
          (discreteDensity N x t j * (∫ ξ in Ico (x t j.castSucc) (x t j.succ), dtφ (t, ξ)) +
            lwrFlux v (discreteDensity N x t j) *
              ∫ ξ in Ico (x t j.castSucc) (x t j.succ), dxφ (t, ξ)) -
          ((1 : ℝ) / N) *
            (dtφ (t, x t j.castSucc) + v (discreteDensity N x t j) * dxφ (t, x t j.castSucc)) =
          (((((1 : ℝ) / N) / (x t j.succ - x t j.castSucc)) *
              ∫ ξ in Ico (x t j.castSucc) (x t j.succ), dtφ (t, ξ)) -
            ((1 : ℝ) / N) * dtφ (t, x t j.castSucc)) +
          v (discreteDensity N x t j) *
            (((((1 : ℝ) / N) / (x t j.succ - x t j.castSucc)) *
                ∫ ξ in Ico (x t j.castSucc) (x t j.succ), dxφ (t, ξ)) -
              ((1 : ℝ) / N) * dxφ (t, x t j.castSucc)) := by
        rw [lwrFlux_apply, discreteDensity_apply]; ring
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hvb.1]
      have hm_v : v (discreteDensity N x t j) *
          |((((1 : ℝ) / N) / (x t j.succ - x t j.castSucc)) *
              ∫ ξ in Ico (x t j.castSucc) (x t j.succ), dxφ (t, ξ)) -
            ((1 : ℝ) / N) * dxφ (t, x t j.castSucc)| ≤
          vmax v * (((M : ℝ) / N) * (x t j.succ - x t j.castSucc)) :=
        mul_le_mul hvb.2 hb_dx (abs_nonneg _) hv1.vmax_pos.le
      linarith [show ((M : ℝ) / N) * (x t j.succ - x t j.castSucc) +
          vmax v * (((M : ℝ) / N) * (x t j.succ - x t j.castSucc)) =
          ((M : ℝ) / N) * (1 + vmax v) * (x t j.succ - x t j.castSucc) by ring]
    have hspan_t : x t (Fin.last N) - x t 0 ≤ x 0 (Fin.last N) - x 0 0 + T * vmax v := by
      have hsp := hx.span_le_init_add_mul_vmax hv1 ht.1
      rw [← hx.init (Fin.last N), ← hx.init 0] at hsp
      linarith [mul_le_mul_of_nonneg_right ht.2 hv1.vmax_pos.le]
    calc
      |∑ j : Fin N, _|
        ≤ ∑ j : Fin N, ((M : ℝ) / N) * (1 + vmax v) * (x t j.succ - x t j.castSucc) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hcell_t j)
      _ = ((M : ℝ) / N) * (1 + vmax v) * (x t (Fin.last N) - x t 0) := by
          rw [← Finset.mul_sum, sum_tele_fin_res (x t)]
      _ ≤ ((M : ℝ) / N) * (1 + vmax v) * (x 0 (Fin.last N) - x 0 0 + T * vmax v) :=
          mul_le_mul_of_nonneg_left hspan_t (by positivity [hv1.vmax_pos])
  rw [hioi_eq_icc]
  change |(∫ t in Icc 0 T, F_eul t) + ∫ ξ : ℝ, eulerianDensity N x 0 ξ * φ (0, ξ)| ≤ _
  have hsplit : (∫ t in Icc 0 T, F_eul t) + (∫ ξ : ℝ, eulerianDensity N x 0 ξ * φ (0, ξ)) =
      ((∫ t in Icc 0 T, F_eul t) - ∫ t in Icc 0 T, D_emp t) +
        ((∫ ξ : ℝ, eulerianDensity N x 0 ξ * φ (0, ξ)) - J_emp0) := by linarith [hemp_sum]
  rw [hsplit, ← integral_sub hF_eul_int hD_emp_int]
  have hint_err : |∫ t in Icc 0 T, (F_eul t - D_emp t)| ≤
      T * (((M : ℝ) / N) * (1 + vmax v) * (x 0 (Fin.last N) - x 0 0 + T * vmax v)) := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (setIntegral_mono_on (hF_eul_int.sub hD_emp_int).abs
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc herr_slice).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left h0T, smul_eq_mul]
  exact (abs_add_le _ _).trans ((add_le_add hint_err herr_0).trans_eq (by ring))

/-! ### Section 3: Moving-Cell Leibniz Rule and Discrete Kružkov Entropy Inequality -/

private lemma hasDerivAt_zero_to_coord {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ)
    {M : ℝ≥0} (hlip_φ : LipschitzWith M φ)
    (hlip_dt : LipschitzWith M (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1))
    {c : ℝ → ℝ} {t c' : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ ∫ ξ in (0 : ℝ)..c s, φ (s, ξ))
      ((∫ ξ in (0 : ℝ)..c t, deriv (fun s ↦ φ (s, ξ)) t) + c' * φ (t, c t)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let dtφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  have hcont_s : ∀ s : ℝ, Continuous (fun ξ : ℝ ↦ φ (s, ξ)) :=
    fun s ↦ hlip_φ.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont_dt : Continuous (fun ξ : ℝ ↦ dtφ (t, ξ)) :=
    hlip_dt.continuous.comp (continuous_const.prodMk continuous_id)
  have hp1 : Tendsto
      (fun h : ℝ ↦ h⁻¹ *
        ((∫ ξ in (0 : ℝ)..c t, φ (t + h, ξ)) - ∫ ξ in (0 : ℝ)..c t, φ (t, ξ)))
      (𝓝[≠] 0) (𝓝 (∫ ξ in (0 : ℝ)..c t, dtφ (t, ξ))) := by
    have herr0 : Tendsto (fun h : ℝ ↦ (M : ℝ) * |h| * |c t - 0|) (𝓝[≠] 0) (𝓝 0) := by
      have hc0 : Continuous (fun h : ℝ ↦ (M : ℝ) * |h| * |c t - 0|) :=
        (continuous_const.mul continuous_abs).mul continuous_const
      have ht0 := (hc0.continuousAt (x := (0 : ℝ))).tendsto
      simpa using ht0.mono_left nhdsWithin_le_nhds
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr0
    filter_upwards [eventually_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hdiff_int : IntervalIntegrable (fun ξ : ℝ ↦ h⁻¹ * (φ (t + h, ξ) - φ (t, ξ)))
        volume 0 (c t) :=
      (continuous_const.mul ((hcont_s (t + h)).sub (hcont_s t))).intervalIntegrable 0 (c t)
    rw [← intervalIntegral.integral_sub ((hcont_s (t + h)).intervalIntegrable 0 (c t))
          ((hcont_s t).intervalIntegrable 0 (c t)),
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hdiff_int (hcont_dt.intervalIntegrable 0 (c t))]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ _ ↦ ?_
    rw [Real.norm_eq_abs]
    have hcd_ξ : ContDiff ℝ 1 (fun s : ℝ ↦ φ (s, ξ)) :=
      h1.comp (contDiff_id.prodMk contDiff_const)
    have hd_ξ : ∀ s : ℝ, HasDerivAt (fun u ↦ φ (u, ξ)) (dtφ (s, ξ)) s :=
      fun s ↦ (hcd_ξ.differentiable one_ne_zero s).hasDerivAt
    rcases lt_or_gt_of_ne hh with hneg | hpos
    · have hlt : t + h < t := by linarith
      obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ φ (u, ξ))
        (fun s ↦ dtφ (s, ξ)) hlt hcd_ξ.continuous.continuousOn (fun s _ ↦ hd_ξ s)
      have hq : h⁻¹ * (φ (t + h, ξ) - φ (t, ξ)) = dtφ (θ, ξ) := by
        rw [hslope]; field_simp [hh, sub_ne_zero.mpr hlt.ne']; ring
      rw [hq]
      have hd := hlip_dt.dist_le_mul (θ, ξ) (t, ξ)
      rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left
        (by rw [abs_of_neg hneg, abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1]) M.coe_nonneg)
    · have hlt : t < t + h := by linarith
      obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ φ (u, ξ))
        (fun s ↦ dtφ (s, ξ)) hlt hcd_ξ.continuous.continuousOn (fun s _ ↦ hd_ξ s)
      have hq : h⁻¹ * (φ (t + h, ξ) - φ (t, ξ)) = dtφ (θ, ξ) := by
        rw [hslope]; field_simp [hh, sub_ne_zero.mpr hlt.ne']; ring
      rw [hq]
      have hd := hlip_dt.dist_le_mul (θ, ξ) (t, ξ)
      rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left
        (by rw [abs_of_pos hpos, abs_of_pos (by linarith [hθ.1])]; linarith [hθ.2]) M.coe_nonneg)
  have hp2 : Tendsto
      (fun h : ℝ ↦ h⁻¹ * ∫ ξ in c t..c (t + h), φ (t + h, ξ))
      (𝓝[≠] 0) (𝓝 (c' * φ (t, c t))) := by
    have hmain : Tendsto (fun h : ℝ ↦ (h⁻¹ * (c (t + h) - c t)) * φ (t, c t))
        (𝓝[≠] 0) (𝓝 (c' * φ (t, c t))) := by
      have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hc
      simpa only [smul_eq_mul] using hsl.mul_const (φ (t, c t))
    have hrem : Tendsto
        (fun h : ℝ ↦ h⁻¹ * ∫ ξ in c t..c (t + h), (φ (t + h, ξ) - φ (t, c t)))
        (𝓝[≠] 0) (𝓝 0) := by
      have hc_diff0 : Tendsto (fun h : ℝ ↦ |h| + |c (t + h) - c t|) (𝓝[≠] 0) (𝓝 0) := by
        have hadd_at : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 t) := by
          have hc_add : Continuous (fun h : ℝ ↦ t + h) := continuous_const.add continuous_id
          simpa only [add_zero] using (hc_add.continuousAt (x := (0 : ℝ))).tendsto
        have hc_at : Tendsto (fun h : ℝ ↦ c (t + h)) (𝓝 0) (𝓝 (c t)) :=
          hc.continuousAt.tendsto.comp hadd_at
        have h1_0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 0) (𝓝 0) := by
          simpa only [abs_zero] using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
        have h2_0 : Tendsto (fun h : ℝ ↦ |c (t + h) - c t|) (𝓝 0) (𝓝 0) := by
          simpa only [sub_self, abs_zero] using (hc_at.sub (tendsto_const_nhds (x := c t))).abs
        simpa only [add_zero] using (h1_0.add h2_0).mono_left nhdsWithin_le_nhds
      have hsl_abs : Tendsto (fun h : ℝ ↦ |h⁻¹ * (c (t + h) - c t)|) (𝓝[≠] 0) (𝓝 |c'|) := by
        simpa only [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hc).abs
      have hprod0 : Tendsto
          (fun h : ℝ ↦ (M : ℝ) * (|h| + |c (t + h) - c t|) * |h⁻¹ * (c (t + h) - c t)|)
          (𝓝[≠] 0) (𝓝 0) := by
        simpa using (hc_diff0.const_mul (M : ℝ)).mul hsl_abs
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hprod0
      filter_upwards [eventually_mem_nhdsWithin] with h _
      rw [Real.norm_eq_abs, abs_mul, abs_inv]
      have hint_b : |∫ ξ in c t..c (t + h), (φ (t + h, ξ) - φ (t, c t))| ≤
          (M : ℝ) * (|h| + |c (t + h) - c t|) * |c (t + h) - c t| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le_const
            (a := c t) (b := c (t + h)) (C := (M : ℝ) * (|h| + |c (t + h) - c t|))
            (f := fun ξ ↦ φ (t + h, ξ) - φ (t, c t)) fun ξ hξ ↦ by
              rw [Real.norm_eq_abs]
              have hd := hlip_φ.dist_le_mul (t + h, ξ) (t, c t)
              simp only [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left] at hd
              have hξ_le : |ξ - c t| ≤ |c (t + h) - c t| := by
                rcases le_total (c t) (c (t + h)) with hle | hle
                · rw [uIoc_of_le hle] at hξ
                  rw [abs_of_nonneg (sub_nonneg.mpr hξ.1.le), abs_of_nonneg (sub_nonneg.mpr hle)]
                  exact sub_le_sub_right hξ.2 (c t)
                · rw [Set.uIoc_comm, uIoc_of_le hle] at hξ
                  rw [abs_of_nonpos (sub_nonpos.mpr hξ.2), abs_of_nonpos (sub_nonpos.mpr hle)]
                  linarith [hξ.1]
              have hmax_le : max |h| |ξ - c t| ≤ |h| + |c (t + h) - c t| :=
                max_le (le_add_of_nonneg_right (abs_nonneg _))
                  (hξ_le.trans (le_add_of_nonneg_left (abs_nonneg _)))
              exact hd.trans (mul_le_mul_of_nonneg_left hmax_le M.coe_nonneg)
      calc
        |h|⁻¹ * |∫ ξ in c t..c (t + h), (φ (t + h, ξ) - φ (t, c t))|
          ≤ |h|⁻¹ * ((M : ℝ) * (|h| + |c (t + h) - c t|) * |c (t + h) - c t|) :=
            mul_le_mul_of_nonneg_left hint_b (inv_nonneg.mpr (abs_nonneg h))
        _ = (M : ℝ) * (|h| + |c (t + h) - c t|) * |h⁻¹ * (c (t + h) - c t)| := by
            rw [abs_mul, abs_inv]; ring
    have hm_add := hmain.add hrem
    rw [add_zero] at hm_add
    refine hm_add.congr' (Eventually.of_forall fun h ↦ ?_)
    dsimp only
    have hsplit : (∫ ξ in c t..c (t + h), φ (t + h, ξ)) =
        (c (t + h) - c t) * φ (t, c t) +
          ∫ ξ in c t..c (t + h), (φ (t + h, ξ) - φ (t, c t)) := by
      have hc_int : (∫ _ in c t..c (t + h), φ (t, c t)) = (c (t + h) - c t) * φ (t, c t) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      have hsub_i : IntervalIntegrable (fun ξ : ℝ ↦ φ (t + h, ξ) - φ (t, c t))
          volume (c t) (c (t + h)) :=
        ((hcont_s (t + h)).sub continuous_const).intervalIntegrable _ _
      rw [← hc_int, ← intervalIntegral.integral_add intervalIntegrable_const hsub_i]
      exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
    rw [hsplit]; ring
  refine (hp1.add hp2).congr' (Eventually.of_forall fun h ↦ ?_)
  dsimp only [smul_eq_mul]
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont_s (t + h)).intervalIntegrable 0 (c t))
    ((hcont_s (t + h)).intervalIntegrable (c t) (c (t + h)))
  rw [← hadj]; ring

/-- Moving-cell Leibniz differentiation rule for $\int_{a(s)}^{b(s)} \varphi(s, \xi)\,d\xi$ along
differentiable endpoint curves $a, b : \mathbb{R} \to \mathbb{R}$. -/
theorem hasDerivAt_cell_integral {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ)
    {M : ℝ≥0} (hlip_φ : LipschitzWith M φ)
    (hlip_dt : LipschitzWith M (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1))
    {a b : ℝ → ℝ} {t a' b' : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ ∫ ξ in a s..b s, φ (s, ξ))
      ((∫ ξ in a t..b t, deriv (fun s ↦ φ (s, ξ)) t) + b' * φ (t, b t) - a' * φ (t, a t)) t := by
  have hda := hasDerivAt_zero_to_coord h1 hlip_φ hlip_dt ha
  have hdb := hasDerivAt_zero_to_coord h1 hlip_φ hlip_dt hb
  have hfn : (fun s ↦ ∫ ξ in a s..b s, φ (s, ξ)) =
      fun s ↦ (∫ ξ in (0 : ℝ)..b s, φ (s, ξ)) - ∫ ξ in (0 : ℝ)..a s, φ (s, ξ) := funext fun s ↦ by
    have hc : Continuous (fun ξ : ℝ ↦ φ (s, ξ)) :=
      hlip_φ.continuous.comp (continuous_const.prodMk continuous_id)
    have hadj_s := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 (a s)) (hc.intervalIntegrable (a s) (b s))
    rw [← hadj_s]; ring
  rw [hfn]
  refine (hdb.sub hda).congr_deriv ?_
  have hdt_c : Continuous (fun ξ : ℝ ↦ deriv (fun s ↦ φ (s, ξ)) t) :=
    hlip_dt.continuous.comp (continuous_const.prodMk continuous_id)
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hdt_c.intervalIntegrable 0 (a t)) (hdt_c.intervalIntegrable (a t) (b t))
  rw [← hadj]; ring

private lemma cell_quad_sub_right_le {N : ℕ} (hN : 0 < N) {a b : ℝ} (hab : a < b)
    {M : ℝ≥0} {ψ : ℝ → ℝ} (hlip : LipschitzWith M ψ) :
    |(N : ℝ) * (((1 : ℝ) / N) / (b - a)) ^ 2 * (∫ ξ in a..b, ψ ξ) -
      (((1 : ℝ) / N) / (b - a)) * ψ b| ≤ (M : ℝ) / N := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrew : (N : ℝ) * (((1 : ℝ) / N) / (b - a)) ^ 2 * (∫ ξ in a..b, ψ ξ) -
      (((1 : ℝ) / N) / (b - a)) * ψ b =
      (((1 : ℝ) / N) / (b - a) ^ 2) * ∫ ξ in a..b, (ψ ξ - ψ b) := by
    have hc : (∫ _ in a..b, ψ b) = (b - a) * ψ b := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_sub (hlip.continuous.intervalIntegrable a b)
      intervalIntegrable_const, hc]
    field_simp [hN_ne, hba.ne']
  rw [hrew, abs_mul, abs_of_pos (div_pos (by positivity) (sq_pos_of_pos hba))]
  have hint_le : |∫ ξ in a..b, (ψ ξ - ψ b)| ≤ (M : ℝ) * (b - a) * |b - a| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a) (b := b) (C := (M : ℝ) * (b - a)) (f := fun ξ ↦ ψ ξ - ψ b) fun ξ hξ ↦ by
          rw [uIoc_of_le hab.le] at hξ
          rw [Real.norm_eq_abs]
          have hd := hlip.dist_le_mul ξ b
          rw [Real.dist_eq, Real.dist_eq, abs_sub_comm ξ b,
            abs_of_nonneg (sub_nonneg.mpr hξ.2)] at hd
          exact hd.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hξ.1.le b) M.coe_nonneg)
  rw [abs_of_pos hba] at hint_le
  calc
    (((1 : ℝ) / N) / (b - a) ^ 2) * |∫ ξ in a..b, (ψ ξ - ψ b)|
      ≤ (((1 : ℝ) / N) / (b - a) ^ 2) * ((M : ℝ) * (b - a) * (b - a)) :=
        mul_le_mul_of_nonneg_left hint_le (div_nonneg (by positivity) (sq_nonneg _))
    _ = (M : ℝ) / N := by field_simp [hba.ne']

private lemma abel_nonpos_entropy {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {N : ℕ} (hN : 0 < N) {ρ : Fin N → ℝ} (hρ : ∀ j, ρ j ∈ Icc (0 : ℝ) 1)
    {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) {φ_node : Fin (N + 1) → ℝ}
    (hφ_nn : ∀ i, 0 ≤ φ_node i) :
    let vNode : Fin (N + 1) → ℝ := Fin.lastCases (vmax v) (fun j ↦ v (ρ j))
    let α : Fin N → ℝ := fun j ↦ (1 + Real.sign (ρ j - k)) / 2
    let w : Fin (N + 1) → ℝ := fun i ↦ 2 * k * (vNode i - v k) * φ_node i
    ∑ j : Fin N, α j * (w j.castSucc - w j.succ) ≤ 0 := by
  intro vNode α w
  have hα_bds : ∀ j : Fin N, 0 ≤ α j ∧ α j ≤ 1 := fun j ↦ by
    dsimp only [α]
    rcases lt_trichotomy (ρ j - k) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt]; norm_num
    · rw [heq, Real.sign_zero]; norm_num
    · rw [Real.sign_of_pos hgt]; norm_num
  have habel : ∀ (m : ℕ) (a : Fin (m + 1) → ℝ) (u : Fin (m + 2) → ℝ),
      ∑ j : Fin (m + 1), a j * (u j.castSucc - u j.succ) =
        a 0 * u 0 + (∑ i : Fin m, (a i.succ - a i.castSucc) * u i.succ.castSucc) -
          a (Fin.last m) * u (Fin.last (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro a u; simp [Fin.last]; ring
    | succ m ih =>
      intro a u
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (fun j ↦ a j.castSucc) (fun i ↦ u i.castSucc)
      simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hprev
      have hsum_m : (∑ i : Fin (m + 1),
            (a i.succ - a i.castSucc) * u i.succ.castSucc) =
          (∑ i : Fin m,
            (a i.castSucc.succ - a i.castSucc.castSucc) * u i.castSucc.castSucc.succ) +
          (a (Fin.last (m + 1)) - a (Fin.last m).castSucc) * u (Fin.last (m + 1)).castSucc := by
        rw [Fin.sum_univ_castSucc]; rfl
      rw [hprev, hsum_m, Fin.succ_last]; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [habel m α w]
  have h1_nonpos : α 0 * w 0 ≤ 0 := by
    dsimp only [α, w, vNode]
    have h0_eq : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    rw [h0_eq, Fin.lastCases_castSucc]
    rcases lt_or_ge (ρ 0) k with hlt | hge
    · rw [Real.sign_of_neg (sub_neg.mpr hlt)]; ring_nf; exact le_rfl
    · have hv_le : v (ρ 0) - v k ≤ 0 := sub_nonpos.mpr (hv1.antitoneOn hk (hρ 0) hge)
      have hw0_le : 2 * k * (v (ρ 0) - v k) * φ_node (0 : Fin (m + 1)).castSucc ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith [hk.1]) hv_le) (hφ_nn _)
      exact mul_nonpos_of_nonneg_of_nonpos (hα_bds 0).1 hw0_le
  have h2_nonpos : ∑ i : Fin m, (α i.succ - α i.castSucc) * w i.succ.castSucc ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    dsimp only [w, vNode]
    rw [Fin.lastCases_castSucc]
    have hfac : (α i.succ - α i.castSucc) *
          (2 * k * (v (ρ i.succ) - v k) * φ_node i.succ.castSucc) =
        ((α i.succ - α i.castSucc) * (v (ρ i.succ) - v k)) *
          (2 * k * φ_node i.succ.castSucc) := by ring
    rw [hfac]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg (by linarith [hk.1]) (hφ_nn _))
    rcases lt_trichotomy (ρ i.succ) k with hlt | heq | hgt
    · have hα1 : α i.succ = 0 := by dsimp only [α]; rw [Real.sign_of_neg (sub_neg.mpr hlt)]; ring
      rw [hα1, zero_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hα_bds i.castSucc).1)
        (sub_nonneg.mpr (hv1.antitoneOn (hρ i.succ) hk hlt.le))
    · rw [heq, sub_self, mul_zero]
    · have hα1 : α i.succ = 1 := by dsimp only [α]; rw [Real.sign_of_pos (sub_pos.mpr hgt)]; ring
      rw [hα1]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hα_bds i.castSucc).2)
        (sub_nonpos.mpr (hv1.antitoneOn hk (hρ i.succ) hgt.le))
  have h3_nonneg : 0 ≤ α (Fin.last m) * w (Fin.last (m + 1)) := by
    dsimp only [w, vNode]
    rw [Fin.lastCases_last]
    have hv_ge : 0 ≤ vmax v - v k := by
      rw [vmax_apply]
      exact sub_nonneg.mpr (hv1.antitoneOn ⟨le_rfl, zero_le_one⟩ hk hk.1)
    exact mul_nonneg (hα_bds (Fin.last m)).1
      (mul_nonneg (mul_nonneg (by linarith [hk.1]) hv_ge) (hφ_nn _))
  linarith

/-- Quantitative discrete Kružkov entropy inequality on $[t_1, T]$ along any Follow-the-Leader
trajectory for $k \in [0, 1]$ and any non-negative space-time test function $\varphi$: the shifted
discrete entropy functional is bounded below by
$-\frac{M}{N} \int_{[t_1, T]} \mathrm{TV}(v(\rho^{E,N}(t)); \mathbb{R})\,dt$. -/
theorem discrete_kruzkov_entropy_residual_le {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x)
    {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    {φ : ℝ × ℝ → ℝ} (hφ : ScalarConservation.IsNonnegSpacetimeTest φ)
    {T : ℝ} {M : ℝ≥0} (hT : 1 ≤ T)
    (hlip_φ : LipschitzWith M φ)
    (hlip_dt : LipschitzWith M (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1))
    (hlip_dx : LipschitzWith M (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2))
    (hb_φ : ∀ p : ℝ × ℝ, |φ p| ≤ M ∧
      |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ M ∧
      |deriv (fun y ↦ φ (p.1, y)) p.2| ≤ M)
    (hvan : ∀ p : ℝ × ℝ, T ≤ |p.1| ∨ T ≤ |p.2| →
      φ p = 0 ∧ deriv (fun s ↦ φ (s, p.2)) p.1 = 0 ∧ deriv (fun y ↦ φ (p.1, y)) p.2 = 0)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) :
    let η_k : ℝ → ℝ := fun u ↦ |u - k| - k;
    let q_k : ℝ → ℝ := fun u ↦ Real.sign (u - k) * (lwrFlux v u - lwrFlux v k) - lwrFlux v k;
    -(((M : ℝ) / N) * ∫ t in Icc t₁ T, discreteVelTotalVariation v N x t) ≤
      (∫ p in Icc t₁ T ×ˢ (univ : Set ℝ),
        (η_k (eulerianDensity N x p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          q_k (eulerianDensity N x p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) +
      ∫ ξ : ℝ, η_k (eulerianDensity N x t₁ ξ) * φ (t₁, ξ) := by
  intro η_k q_k
  have hN : 0 < N := hx.pos
  have h0T : 0 ≤ T := by linarith
  have h1 : ContDiff ℝ 1 φ := hφ.isSpacetimeTest.contDiff.of_le (by simp)
  let dtφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let dxφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ (p.1, y)) p.2
  let vNode : ℝ → Fin (N + 1) → ℝ := fun t ↦
    Fin.lastCases (vmax v) (fun j ↦ v (discreteDensity N x t j))
  have hη0 : η_k 0 = 0 := by
    dsimp only [η_k]; rw [zero_sub, abs_neg, abs_of_nonneg hk.1, sub_self]
  have hq0 : q_k 0 = 0 := by
    dsimp only [q_k]; rw [lwrFlux_apply v 0, zero_mul, zero_sub]
    rcases hk.1.eq_or_lt with rfl | hk_pos
    · simp [lwrFlux_apply]
    · rw [Real.sign_of_neg (neg_neg_of_pos hk_pos)]; ring
  let η_j : Fin N → ℝ → ℝ := fun j t ↦ η_k (discreteDensity N x t j)
  let G_j : Fin N → ℝ → ℝ := fun j t ↦ ∫ ξ in x t j.castSucc..x t j.succ, φ (t, ξ)
  let H_j : Fin N → ℝ → ℝ := fun j t ↦ η_j j t * G_j j t
  let X_max : ℝ := max |x 0 0| |x T (Fin.last N)| + 1
  have hX_pos : 0 < X_max := by dsimp only [X_max]; positivity
  have hx_abs_le : ∀ t ∈ Icc t₁ T, ∀ i : Fin (N + 1), |x t i| ≤ X_max := fun t ht i ↦ by
    have hlo : x 0 0 ≤ x t i :=
      (hx.coord_mono_and_lipschitz hv1 le_rfl (ht₁.trans ht.1) 0).1.trans
        ((hx.strictMono (ht₁.trans ht.1)).monotone (Fin.zero_le i))
    have hhi : x t i ≤ x T (Fin.last N) :=
      ((hx.strictMono (ht₁.trans ht.1)).monotone (Fin.le_last i)).trans
        (hx.coord_mono_and_lipschitz hv1 (ht₁.trans ht.1) ht.2 (Fin.last N)).1
    dsimp only [X_max]
    exact abs_le.mpr ⟨by linarith [neg_abs_le (x 0 0), le_max_left |x 0 0| |x T (Fin.last N)|],
      by linarith [le_abs_self (x T (Fin.last N)), le_max_right |x 0 0| |x T (Fin.last N)|]⟩
  have hx_lip : ∀ i : Fin (N + 1),
      LipschitzOnWith (Real.toNNReal (vmax v)) (fun s ↦ x s i) (Icc t₁ T) := fun i ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
    rw [Real.coe_toNNReal (vmax v) hv1.vmax_pos.le, Real.dist_eq, Real.dist_eq]
    rcases le_total s₁ s₂ with hle | hle
    · have hb := hx.coord_mono_and_lipschitz hv1 (ht₁.trans hs₁.1) hle i
      rw [abs_sub_comm (x s₁ i), abs_of_nonneg (sub_nonneg.mpr hb.1),
        abs_sub_comm s₁, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [hb.2]
    · have hb := hx.coord_mono_and_lipschitz hv1 (ht₁.trans hs₂.1) hle i
      rw [abs_of_nonneg (sub_nonneg.mpr hb.1), abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [hb.2]
  have hG_lip : ∀ j : Fin N, ∃ KG : ℝ≥0,
      LipschitzOnWith KG (G_j j) (Icc t₁ T) ∧ ∀ s ∈ Icc t₁ T, |G_j j s| ≤ 2 * X_max * (M : ℝ) :=
    fun j ↦ by
      let KF : ℝ≥0 := Real.toNNReal ((X_max + vmax v) * (M : ℝ))
      have hF_lip : ∀ i : Fin (N + 1),
          LipschitzOnWith KF (fun s ↦ ∫ ξ in (0 : ℝ)..x s i, φ (s, ξ)) (Icc t₁ T) := fun i ↦ by
        refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
        rw [Real.coe_toNNReal _ (by positivity [hv1.vmax_pos]), Real.dist_eq, Real.dist_eq]
        have hc1 : Continuous (fun ξ : ℝ ↦ φ (s₁, ξ)) :=
          hlip_φ.continuous.comp (continuous_const.prodMk continuous_id)
        have hc2 : Continuous (fun ξ : ℝ ↦ φ (s₂, ξ)) :=
          hlip_φ.continuous.comp (continuous_const.prodMk continuous_id)
        have hsp : (∫ ξ in (0 : ℝ)..x s₁ i, φ (s₁, ξ)) - ∫ ξ in (0 : ℝ)..x s₂ i, φ (s₂, ξ) =
            (∫ ξ in (0 : ℝ)..x s₁ i, (φ (s₁, ξ) - φ (s₂, ξ))) +
              ∫ ξ in x s₂ i..x s₁ i, φ (s₂, ξ) := by
          rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 (x s₁ i))
            (hc2.intervalIntegrable 0 (x s₁ i))]
          have hadj_21 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hc2.intervalIntegrable 0 (x s₂ i)) (hc2.intervalIntegrable (x s₂ i) (x s₁ i))
          rw [← hadj_21]; ring
        rw [hsp]
        have hb1 : |∫ ξ in (0 : ℝ)..x s₁ i, (φ (s₁, ξ) - φ (s₂, ξ))| ≤
            (M : ℝ) * |s₁ - s₂| * X_max := by
          have hn := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := (0 : ℝ)) (b := x s₁ i) (C := (M : ℝ) * |s₁ - s₂|)
            (f := fun ξ ↦ φ (s₁, ξ) - φ (s₂, ξ)) fun ξ _ ↦ by
              rw [Real.norm_eq_abs]
              have hd := hlip_φ.dist_le_mul (s₁, ξ) (s₂, ξ)
              simpa [Real.dist_eq, Prod.dist_eq] using hd
          rw [Real.norm_eq_abs, sub_zero] at hn
          exact hn.trans (mul_le_mul_of_nonneg_left (hx_abs_le s₁ hs₁ i) (by positivity))
        have hb2 : |∫ ξ in x s₂ i..x s₁ i, φ (s₂, ξ)| ≤ (M : ℝ) * (vmax v * |s₁ - s₂|) := by
          have hn := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := x s₂ i) (b := x s₁ i) (C := (M : ℝ)) (f := fun ξ ↦ φ (s₂, ξ))
            fun ξ _ ↦ by rw [Real.norm_eq_abs]; exact (hb_φ (s₂, ξ)).1
          rw [Real.norm_eq_abs] at hn
          have hxd := (hx_lip i).dist_le_mul s₁ hs₁ s₂ hs₂
          rw [Real.coe_toNNReal (vmax v) hv1.vmax_pos.le, Real.dist_eq, Real.dist_eq] at hxd
          exact hn.trans (mul_le_mul_of_nonneg_left hxd M.coe_nonneg)
        exact (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring))
      have hG_eq : G_j j = fun s ↦ (∫ ξ in (0 : ℝ)..x s j.succ, φ (s, ξ)) -
          ∫ ξ in (0 : ℝ)..x s j.castSucc, φ (s, ξ) := funext fun s ↦ by
        have hc : Continuous (fun ξ : ℝ ↦ φ (s, ξ)) :=
          hlip_φ.continuous.comp (continuous_const.prodMk continuous_id)
        dsimp only [G_j]
        have hadj_j := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable 0 (x s j.castSucc))
          (hc.intervalIntegrable (x s j.castSucc) (x s j.succ))
        rw [← hadj_j]; ring
      refine ⟨KF + KF, ?_, fun s hs ↦ ?_⟩
      · rw [hG_eq]; exact (hF_lip j.succ).sub (hF_lip j.castSucc)
      · dsimp only [G_j]
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := x s j.castSucc) (b := x s j.succ) (C := (M : ℝ)) (f := fun ξ ↦ φ (s, ξ))
          fun ξ _ ↦ by rw [Real.norm_eq_abs]; exact (hb_φ (s, ξ)).1
        rw [Real.norm_eq_abs] at hn
        have hlen : |x s j.succ - x s j.castSucc| ≤ 2 * X_max :=
          (abs_sub _ _).trans (by linarith [hx_abs_le s hs j.succ, hx_abs_le s hs j.castSucc])
        exact hn.trans ((mul_le_mul_of_nonneg_left hlen M.coe_nonneg).trans_eq (by ring))
  have hηk_lip : LipschitzWith 1 η_k := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    dsimp only [η_k]
    rw [show (|a - k| - k) - (|b - k| - k) = |a - k| - |b - k| by ring]
    exact (abs_abs_sub_abs_le_abs_sub (a - k) (b - k)).trans_eq
      (congrArg abs (by ring : (a - k) - (b - k) = a - b))
  have hη_ac : ∀ j : Fin N, AbsolutelyContinuousOnInterval (η_j j) t₁ T := fun j ↦ by
    have hlip := hηk_lip.comp_lipschitzOnWith
      ((lipschitzOnWith_coord_discreteDensity hv1 hx j).mono
        (fun s hs ↦ ht₁.trans hs.1 : Icc t₁ T ⊆ Ici 0))
    rw [← uIcc_of_le ht₁T] at hlip
    exact hlip.absolutelyContinuousOnInterval
  have hH_ac : ∀ j : Fin N, AbsolutelyContinuousOnInterval (H_j j) t₁ T := fun j ↦ by
    obtain ⟨KG, hGl, hGb⟩ := hG_lip j
    let Kη := Real.toNNReal ((N : ℝ) * vmax v)
    have hηl : LipschitzOnWith Kη (η_j j) (Icc t₁ T) := by
      dsimp only [Kη, η_j]
      have hcomp := hηk_lip.comp_lipschitzOnWith
        ((lipschitzOnWith_coord_discreteDensity hv1 hx j).mono
          (fun s hs ↦ ht₁.trans hs.1 : Icc t₁ T ⊆ Ici 0))
      rwa [one_mul] at hcomp
    have hηb : ∀ s ∈ Icc t₁ T, |η_j j s| ≤ 1 := fun s hs ↦ by
      dsimp only [η_j, η_k]
      have hb := hx.discreteDensity_mem_Ioc (ht₁.trans hs.1) j
      rcases le_total (discreteDensity N x s j) k with hle | hge
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        exact abs_le.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
        exact abs_le.mpr ⟨by linarith [hb.1, hk.2], by linarith [hb.2, hk.1]⟩
    let KH : ℝ≥0 := Real.toNNReal ((KG : ℝ) + 2 * X_max * (M : ℝ) * (Kη : ℝ))
    have hHl : LipschitzOnWith KH (H_j j) (uIcc t₁ T) := by
      rw [uIcc_of_le ht₁T]
      refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
      dsimp only [H_j]
      rw [show η_j j s₁ * G_j j s₁ - η_j j s₂ * G_j j s₂ =
          η_j j s₁ * (G_j j s₁ - G_j j s₂) + G_j j s₂ * (η_j j s₁ - η_j j s₂) by ring]
      have hdG := hGl.dist_le_mul s₁ hs₁ s₂ hs₂
      have hdη := hηl.dist_le_mul s₁ hs₁ s₂ hs₂
      rw [Real.dist_eq, Real.dist_eq] at hdG hdη
      have h1_p : |η_j j s₁ * (G_j j s₁ - G_j j s₂)| ≤ 1 * ((KG : ℝ) * |s₁ - s₂|) := by
        rw [abs_mul]; exact mul_le_mul (hηb s₁ hs₁) hdG (abs_nonneg _) zero_le_one
      have h2_p : |G_j j s₂ * (η_j j s₁ - η_j j s₂)| ≤
          (2 * X_max * (M : ℝ)) * ((Kη : ℝ) * |s₁ - s₂|) := by
        rw [abs_mul]; exact mul_le_mul (hGb s₂ hs₂) hdη (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans ((add_le_add h1_p h2_p).trans_eq (by ring))
    exact hHl.absolutelyContinuousOnInterval
  let F_ent : ℝ → ℝ := fun t ↦ ∫ ξ : ℝ,
    (η_k (eulerianDensity N x t ξ) * dtφ (t, ξ) +
      q_k (eulerianDensity N x t ξ) * dxφ (t, ξ))
  have hae_η : ∀ᵐ t ∂volume, ∀ j : Fin N, t ∈ uIcc t₁ T → DifferentiableAt ℝ (η_j j) t :=
    ae_all_iff.mpr fun j ↦ (hη_ac j).ae_differentiableAt
  have hnot_T : ∀ᵐ t ∂volume, t ≠ T := by rw [ae_iff]; simp
  have hae_pt : ∀ᵐ t ∂volume.restrict (Ioc t₁ T),
      -(((M : ℝ) / N) * discreteVelTotalVariation v N x t) ≤
        F_ent t - ∑ j : Fin N, deriv (H_j j) t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae_η, hnot_T] with t hη_d hne_T ht_ioc
    have ht_ioo : t ∈ Ioo t₁ T := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 hne_T⟩
    have ht_pos : 0 < t := ht₁.trans_lt ht_ioo.1
    have ht_uicc : t ∈ uIcc t₁ T := by rw [uIcc_of_le ht₁T]; exact ⟨ht_ioo.1.le, ht_ioo.2.le⟩
    have hmono := hx.strictMono ht_pos.le
    have hdt_m : Measurable (fun ξ : ℝ ↦ dtφ (t, ξ)) :=
      (hlip_dt.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have hint_dt : Integrable (fun ξ : ℝ ↦ dtφ (t, ξ)) volume :=
      integrable_slice_of_vanish
        (hlip_dt.continuous.comp (continuous_const.prodMk continuous_id))
        fun ξ hξ ↦ (hvan (t, ξ) (Or.inr hξ)).2.1
    have hdx_cd : ContDiff ℝ 1 (fun y : ℝ ↦ φ (t, y)) :=
      h1.comp (contDiff_const.prodMk contDiff_id)
    have hdx_m : Measurable (fun ξ : ℝ ↦ dxφ (t, ξ)) :=
      (hlip_dx.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    have hint_dx : Integrable (fun ξ : ℝ ↦ dxφ (t, ξ)) volume :=
      integrable_slice_of_vanish
        (hdx_cd.continuous_deriv le_rfl)
        fun ξ hξ ↦ (hvan (t, ξ) (Or.inr hξ)).2.2
    have hη_int_t : Integrable (fun ξ : ℝ ↦ η_k (eulerianDensity N x t ξ) * dtφ (t, ξ)) volume := by
      refine (hint_dt.const_mul 1).mono
        (((continuous_id.sub continuous_const).abs.sub continuous_const).measurable.comp
          (measurable_eulerianDensity_slice N x t) |>.mul hdt_m).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ ?_)
      have hb := eulerianDensity_mem_Icc hN
        ((isInitialVehicleConfig_iff _ _).mpr (hx.gap_ge ht_pos.le)) ξ
      have hηb : |η_k (eulerianDensity N x t ξ)| ≤ 1 := by
        dsimp only [η_k]
        rcases le_total (eulerianDensity N x t ξ) k with hle | hge
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          exact abs_le.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          exact abs_le.mpr ⟨by linarith [hb.1, hk.2], by linarith [hb.2, hk.1]⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hηb
    have hq_int_t : Integrable (fun ξ : ℝ ↦ q_k (eulerianDensity N x t ξ) * dxφ (t, ξ)) volume := by
      let q_cl : ℝ → ℝ := fun u ↦ q_k (max 0 (min 1 u))
      have hq_cl_meas : Measurable q_cl :=
        ((lipschitzOnWith_shiftedKruzkovFlux hv1 hk).continuousOn.comp_continuous
          (continuous_const.max (continuous_const.min continuous_id))
          fun _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩).measurable
      have hm_q : Measurable (fun ξ : ℝ ↦ q_k (eulerianDensity N x t ξ)) := by
        have hfn_q : (fun ξ : ℝ ↦ q_k (eulerianDensity N x t ξ)) =
            q_cl ∘ eulerianDensity N x t := funext fun ξ ↦ by
          have hb := eulerianDensity_mem_Icc hN
            ((isInitialVehicleConfig_iff _ _).mpr (hx.gap_ge ht_pos.le)) ξ
          dsimp only [q_cl, Function.comp_apply]
          rw [min_eq_right hb.2, max_eq_right hb.1]
        rw [hfn_q]
        exact hq_cl_meas.comp (measurable_eulerianDensity_slice N x t)
      refine (hint_dx.const_mul (3 * vmax v)).mono
        (hm_q.mul hdx_m).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ ?_)
      have hb := eulerianDensity_mem_Icc hN
        ((isInitialVehicleConfig_iff _ _).mpr (hx.gap_ge ht_pos.le)) ξ
      have hvb := hv1.bounds hb; have hvk := hv1.bounds hk
      have hqb : |q_k (eulerianDensity N x t ξ)| ≤ 3 * vmax v := by
        dsimp only [q_k]; simp only [lwrFlux_apply]
        have hf1 : |eulerianDensity N x t ξ * v (eulerianDensity N x t ξ)| ≤ vmax v := by
          rw [abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hvb.1]
          exact (mul_le_of_le_one_left hvb.1 hb.2).trans hvb.2
        have hf2 : |k * v k| ≤ vmax v := by
          rw [abs_mul, abs_of_nonneg hk.1, abs_of_nonneg hvk.1]
          exact (mul_le_of_le_one_left hvk.1 hk.2).trans hvk.2
        have hs1 : |Real.sign (eulerianDensity N x t ξ - k)| ≤ 1 := by
          rcases lt_trichotomy (eulerianDensity N x t ξ - k) 0 with h1 | h2 | h3
          · rw [Real.sign_of_neg h1]; norm_num
          · rw [h2, Real.sign_zero]; norm_num
          · rw [Real.sign_of_pos h3]; norm_num
        have hprod_le : |Real.sign (eulerianDensity N x t ξ - k) *
              (eulerianDensity N x t ξ * v (eulerianDensity N x t ξ) - k * v k)| ≤
            2 * vmax v := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans
            ((abs_sub _ _).trans (by linarith))
        exact (abs_sub _ _).trans (by linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by positivity [hv1.vmax_pos] : 0 ≤ 3 * vmax v)]
      exact mul_le_mul_of_nonneg_right hqb (abs_nonneg _)
    have hF_cell : F_ent t = ∑ j : Fin N,
        (η_j j t * (∫ ξ in x t j.castSucc..x t j.succ, dtφ (t, ξ)) +
          q_k (discreteDensity N x t j) *
            (φ (t, x t j.succ) - φ (t, x t j.castSucc))) := by
      dsimp only [F_ent]
      rw [integral_add hη_int_t hq_int_t,
        integral_zero_norm_eulerianDensity_mul hmono hη0 hint_dt,
        integral_zero_norm_eulerianDensity_mul hmono hq0 hint_dx,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hab : x t j.castSucc ≤ x t j.succ := (hmono Fin.castSucc_lt_succ).le
      have hico1 : (∫ ξ in Ico (x t j.castSucc) (x t j.succ), dtφ (t, ξ)) =
          ∫ ξ in x t j.castSucc..x t j.succ, dtφ (t, ξ) := by
        rw [setIntegral_congr_set Ico_ae_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
          intervalIntegral.integral_of_le hab]
      have hico2 : (∫ ξ in Ico (x t j.castSucc) (x t j.succ), dxφ (t, ξ)) =
          φ (t, x t j.succ) - φ (t, x t j.castSucc) := by
        rw [setIntegral_congr_set Ico_ae_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
          ← intervalIntegral.integral_of_le hab]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ (hdx_cd.differentiable one_ne_zero y).hasDerivAt)
          ((hdx_cd.continuous_deriv le_rfl).intervalIntegrable _ _)
      rw [hico1, hico2]
    have hx_d : ∀ i : Fin (N + 1), HasDerivAt (fun s ↦ x s i) (vNode t i) t :=
      Fin.lastCases
        (by dsimp only [vNode]; rw [Fin.lastCases_last, vmax_apply]
            exact (hx.hasDerivWithinAt_last ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos))
        (fun j ↦ by
          dsimp only [vNode]; rw [Fin.lastCases_castSucc]
          simpa only [discreteDensity_apply] using
            (hx.hasDerivWithinAt_castSucc ht_pos.le j).hasDerivAt (Ici_mem_nhds ht_pos))
    have hρ_d : ∀ j : Fin N, HasDerivAt (fun s ↦ discreteDensity N x s j)
        (-(N : ℝ) * (discreteDensity N x t j) ^ 2 *
          (vNode t j.succ - vNode t j.castSucc)) t := fun j ↦ by
      by_cases hj : j.val + 1 < N
      · let i : Fin (N - 1) := ⟨j.val, by omega⟩
        have hi0 : (⟨i.val, by omega⟩ : Fin N) = j := Fin.ext rfl
        have hi1 : (⟨i.val + 1, by omega⟩ : Fin N) = ⟨j.val + 1, hj⟩ := Fin.ext rfl
        have hsucc_eq : j.succ = (⟨j.val + 1, hj⟩ : Fin N).castSucc := Fin.ext rfl
        have hd := (hx.hasDerivWithinAt_discreteDensity_castSucc ht_pos.le i).hasDerivAt
          (Ici_mem_nhds ht_pos)
        rw [hi0, hi1] at hd
        refine hd.congr_deriv ?_
        dsimp only [vNode]; rw [hsucc_eq, Fin.lastCases_castSucc, Fin.lastCases_castSucc]; ring
      · have hj_last : (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) = j := by
          have := j.isLt; ext; change N - 1 = j.val; omega
        have hsucc_last : j.succ = Fin.last N := by
          have := j.isLt; ext; simp [Fin.last]; omega
        have hd := (hx.hasDerivWithinAt_discreteDensity_last ht_pos.le).hasDerivAt
          (Ici_mem_nhds ht_pos)
        rw [hj_last] at hd
        refine hd.congr_deriv ?_
        dsimp only [vNode]; rw [hsucc_last, Fin.lastCases_last, Fin.lastCases_castSucc]
    have hη_deriv_eq : ∀ j : Fin N,
        deriv (η_j j) t = Real.sign (discreteDensity N x t j - k) *
          (-(N : ℝ) * (discreteDensity N x t j) ^ 2 *
            (vNode t j.succ - vNode t j.castSucc)) := fun j ↦ by
      rcases lt_trichotomy (discreteDensity N x t j) k with hlt | heq | hgt
      · have hev : η_j j =ᶠ[𝓝 t] fun s ↦ -discreteDensity N x s j := by
          filter_upwards [(hρ_d j).continuousAt.eventually (gt_mem_nhds hlt)] with s hs
          dsimp only [η_j, η_k]; rw [abs_of_neg (sub_neg.mpr hs)]; ring
        rw [hev.deriv_eq, (hρ_d j).fun_neg.deriv, Real.sign_of_neg (sub_neg.mpr hlt)]; ring
      · have hmin : IsLocalMin (η_j j) t := Filter.Eventually.of_forall fun s ↦ by
          dsimp only [η_j, η_k]; rw [heq, sub_self, abs_zero]
          linarith [abs_nonneg (discreteDensity N x s j - k)]
        rw [hmin.deriv_eq_zero, heq, sub_self, Real.sign_zero, zero_mul]
      · have hev : η_j j =ᶠ[𝓝 t] fun s ↦ discreteDensity N x s j - 2 * k := by
          filter_upwards [(hρ_d j).continuousAt.eventually (lt_mem_nhds hgt)] with s hs
          dsimp only [η_j, η_k]; rw [abs_of_pos (sub_pos.mpr hs)]; ring
        rw [hev.deriv_eq, ((hρ_d j).sub_const (2 * k)).deriv,
          Real.sign_of_pos (sub_pos.mpr hgt), one_mul]
    let E_j : Fin N → ℝ := fun j ↦
      -Real.sign (discreteDensity N x t j - k) * (vNode t j.succ - vNode t j.castSucc) *
        ((N : ℝ) * (discreteDensity N x t j) ^ 2 * G_j j t -
          discreteDensity N x t j * φ (t, x t j.succ))
    let α : Fin N → ℝ := fun j ↦ (1 + Real.sign (discreteDensity N x t j - k)) / 2
    let w : Fin (N + 1) → ℝ := fun i ↦ 2 * k * (vNode t i - v k) * φ (t, x t i)
    have hcell_id : ∀ j : Fin N,
        deriv (H_j j) t -
          (η_j j t * (∫ ξ in x t j.castSucc..x t j.succ, dtφ (t, ξ)) +
            q_k (discreteDensity N x t j) * (φ (t, x t j.succ) - φ (t, x t j.castSucc))) =
        E_j j + α j * (w j.castSucc - w j.succ) := fun j ↦ by
      have hd_G := hasDerivAt_cell_integral h1 hlip_φ hlip_dt (hx_d j.castSucc) (hx_d j.succ)
      have hd_H : HasDerivAt (H_j j) (deriv (η_j j) t * G_j j t + η_j j t *
          ((∫ ξ in x t j.castSucc..x t j.succ, dtφ (t, ξ)) +
            vNode t j.succ * φ (t, x t j.succ) -
            vNode t j.castSucc * φ (t, x t j.castSucc))) t :=
        (hη_d j ht_uicc).hasDerivAt.mul hd_G
      rw [hd_H.deriv, hη_deriv_eq j]
      dsimp only [E_j, α, w, η_j, η_k, q_k]
      simp only [lwrFlux_apply]
      have hv0_eq : vNode t j.castSucc = v (discreteDensity N x t j) := by
        dsimp only [vNode]; exact Fin.lastCases_castSucc j
      rw [hv0_eq]
      rcases lt_trichotomy (discreteDensity N x t j) k with hlt | heq | hgt
      · rw [Real.sign_of_neg (sub_neg.mpr hlt), abs_of_neg (sub_neg.mpr hlt)]; ring
      · rw [heq, sub_self, Real.sign_zero, abs_zero]; ring
      · rw [Real.sign_of_pos (sub_pos.mpr hgt), abs_of_pos (sub_pos.mpr hgt)]; ring
    have hsum_E : ∑ j : Fin N, E_j j ≤ ((M : ℝ) / N) * discreteVelTotalVariation v N x t := by
      have hE_abs : ∀ j : Fin N, |E_j j| ≤
          ((M : ℝ) / N) * |vNode t j.succ - vNode t j.castSucc| := fun j ↦ by
        dsimp only [E_j]
        rw [abs_mul, abs_mul, abs_neg]
        have hs1 : |Real.sign (discreteDensity N x t j - k)| ≤ 1 := by
          rcases lt_trichotomy (discreteDensity N x t j - k) 0 with h1 | h2 | h3
          · rw [Real.sign_of_neg h1]; norm_num
          · rw [h2, Real.sign_zero]; norm_num
          · rw [Real.sign_of_pos h3]; norm_num
        have hlip_t : LipschitzWith M (fun ξ : ℝ ↦ φ (t, ξ)) :=
          LipschitzWith.of_dist_le_mul fun a b ↦ by
            simpa [Prod.dist_eq] using hlip_φ.dist_le_mul (t, a) (t, b)
        have hquad : |(N : ℝ) * (discreteDensity N x t j) ^ 2 * G_j j t -
            discreteDensity N x t j * φ (t, x t j.succ)| ≤ (M : ℝ) / N := by
          dsimp only [G_j]; rw [discreteDensity_apply]
          exact cell_quad_sub_right_le hN (hmono Fin.castSucc_lt_succ) hlip_t
        calc
          |Real.sign (discreteDensity N x t j - k)| * |vNode t j.succ - vNode t j.castSucc| *
              |(N : ℝ) * (discreteDensity N x t j) ^ 2 * G_j j t -
                discreteDensity N x t j * φ (t, x t j.succ)|
            ≤ (1 * |vNode t j.succ - vNode t j.castSucc|) * ((M : ℝ) / N) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)) hquad
                (abs_nonneg _) (mul_nonneg zero_le_one (abs_nonneg _))
          _ = ((M : ℝ) / N) * |vNode t j.succ - vNode t j.castSucc| := by ring
      have hv_sum : ∑ j : Fin N, |vNode t j.succ - vNode t j.castSucc| ≤
          discreteVelTotalVariation v N x t := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
        rw [discreteVelTotalVariation_of_pos v hN, Fin.sum_univ_castSucc]
        have hmid : ∑ i : Fin m, |vNode t i.castSucc.succ - vNode t i.castSucc.castSucc| =
            ∑ i : Fin (m + 1 - 1),
              |v (discreteDensity (m + 1) x t ⟨i.val + 1, by omega⟩) -
                v (discreteDensity (m + 1) x t ⟨i.val, by omega⟩)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1_idx : i.castSucc.succ = (⟨i.val + 1, by omega⟩ : Fin (m + 1)).castSucc :=
            Fin.ext rfl
          have h0_idx : i.castSucc.castSucc = (⟨i.val, by omega⟩ : Fin (m + 1)).castSucc :=
            Fin.ext rfl
          dsimp only [vNode]
          rw [h1_idx, h0_idx, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        have hlast_v : |vNode t (Fin.last m).succ - vNode t (Fin.last m).castSucc| =
            |v (discreteDensity (m + 1) x t ⟨m + 1 - 1, Nat.sub_lt hN zero_lt_one⟩) - v 0| := by
          dsimp only [vNode]
          rw [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, vmax_apply, abs_sub_comm]
          rfl
        rw [hmid, hlast_v]
        linarith [abs_nonneg (v (discreteDensity (m + 1) x t ⟨0, hN⟩) - v 0)]
      calc
        ∑ j : Fin N, E_j j
          ≤ ∑ j : Fin N, |E_j j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
        _ ≤ ∑ j : Fin N, ((M : ℝ) / N) * |vNode t j.succ - vNode t j.castSucc| :=
            Finset.sum_le_sum fun j _ ↦ hE_abs j
        _ = ((M : ℝ) / N) * ∑ j : Fin N, |vNode t j.succ - vNode t j.castSucc| := by
            rw [← Finset.mul_sum]
        _ ≤ ((M : ℝ) / N) * discreteVelTotalVariation v N x t :=
            mul_le_mul_of_nonneg_left hv_sum (div_nonneg M.coe_nonneg (Nat.cast_nonneg N))
    have hsum_B : ∑ j : Fin N, α j * (w j.castSucc - w j.succ) ≤ 0 :=
      abel_nonpos_entropy hv1 hN
        (fun j ↦ Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc ht_pos.le j))
        hk (fun i ↦ hφ.nonneg (t, x t i))
    have hsum_diff : ∑ j : Fin N, deriv (H_j j) t - F_ent t =
        (∑ j : Fin N, E_j j) + ∑ j : Fin N, α j * (w j.castSucc - w j.succ) := by
      rw [hF_cell, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ hcell_id j,
        Finset.sum_add_distrib]
    linarith
  have htv_cont : ContinuousOn (fun t ↦ discreteVelTotalVariation v N x t) (Icc t₁ T) :=
    (continuousOn_discreteVelTotalVariation hv1 hx).mono fun s hs ↦ ht₁.trans hs.1
  obtain ⟨_, hi_η_icc⟩ := integrableOn_eulerianDensity_comp_mul hx
    (((continuous_id.sub continuous_const).abs.sub continuous_const).continuousOn)
    hlip_dt.continuous ht₁ (fun p ↦ (hb_φ p).2.1) (fun p hp ↦ (hvan p hp).2.1)
  obtain ⟨_, hi_q_icc⟩ := integrableOn_eulerianDensity_comp_mul hx
    (lipschitzOnWith_shiftedKruzkovFlux hv1 hk).continuousOn hlip_dx.continuous
    ht₁ (fun p ↦ (hb_φ p).2.2) (fun p hp ↦ (hvan p hp).2.2)
  have hi_tot_icc : IntegrableOn
      (fun p : ℝ × ℝ ↦ η_k (eulerianDensity N x p.1 p.2) * dtφ p +
        q_k (eulerianDensity N x p.1 p.2) * dxφ p)
      (Icc t₁ T ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hi_η_icc.add hi_q_icc
  have hF_ent_int : IntegrableOn F_ent (Icc t₁ T) volume := by
    have h1_int : Integrable
        (fun p : ℝ × ℝ ↦ η_k (eulerianDensity N x p.1 p.2) * dtφ p +
          q_k (eulerianDensity N x p.1 p.2) * dxφ p)
        ((volume.restrict (Icc t₁ T)).prod (volume.restrict (univ : Set ℝ))) := by
      rwa [Measure.prod_restrict]
    exact IntegrableOn.congr_fun h1_int.integral_prod_left
      (fun t _ ↦ setIntegral_univ) measurableSet_Icc
  have hderiv_sum_int : IntervalIntegrable (fun t ↦ ∑ j : Fin N, deriv (H_j j) t) volume t₁ T := by
    have hfn_s : (fun t ↦ ∑ j : Fin N, deriv (H_j j) t) = ∑ j : Fin N, deriv (H_j j) :=
      funext fun _ ↦ by simp only [Finset.sum_apply]
    rw [hfn_s]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ (hH_ac j).intervalIntegrable_deriv
  have hF_iv : IntervalIntegrable F_ent volume t₁ T :=
    IntegrableOn.intervalIntegrable (by rwa [uIcc_of_le ht₁T])
  have htv_ioc : IntegrableOn (fun t ↦ -(((M : ℝ) / N) * discreteVelTotalVariation v N x t))
      (Ioc t₁ T) volume :=
    ((htv_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul ((M : ℝ) / N)).fun_neg
  have hrhs_ioc : IntegrableOn (fun t ↦ F_ent t - ∑ j : Fin N, deriv (H_j j) t)
      (Ioc t₁ T) volume := by
    have hiv := hF_iv.sub hderiv_sum_int
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁T] at hiv
  have hint_ineq := integral_mono_ae htv_ioc hrhs_ioc hae_pt
  rw [integral_neg, integral_const_mul, setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le ht₁T,
    intervalIntegral.integral_sub hF_iv hderiv_sum_int] at hint_ineq
  have hftc_sum : (∫ t in t₁..T, ∑ j : Fin N, deriv (H_j j) t) =
      -∫ ξ : ℝ, η_k (eulerianDensity N x t₁ ξ) * φ (t₁, ξ) := by
    have hsum_int : (∫ t in t₁..T, ∑ j : Fin N, deriv (H_j j) t) =
        ∑ j : Fin N, ∫ t in t₁..T, deriv (H_j j) t :=
      intervalIntegral.integral_finsetSum fun j _ ↦ (hH_ac j).intervalIntegrable_deriv
    rw [hsum_int]
    have hterm : ∀ j : Fin N, ∫ t in t₁..T, deriv (H_j j) t = -H_j j t₁ := fun j ↦ by
      rw [(hH_ac j).integral_deriv_eq_sub]
      have hGT : G_j j T = 0 := by
        dsimp only [G_j]
        have h0 : ∀ ξ : ℝ, φ (T, ξ) = 0 := fun ξ ↦
          (hvan (T, ξ) (Or.inl (by rw [abs_of_nonneg h0T]))).1
        simp [h0]
      dsimp only [H_j]; rw [hGT, mul_zero, zero_sub]
    simp_rw [hterm, Finset.sum_neg_distrib, neg_inj]
    have hint_t1 : Integrable (fun ξ : ℝ ↦ φ (t₁, ξ)) volume :=
      integrable_slice_of_vanish
        (hlip_φ.continuous.comp (continuous_const.prodMk continuous_id))
        fun ξ hξ ↦ (hvan (t₁, ξ) (Or.inr hξ)).1
    rw [integral_zero_norm_eulerianDensity_mul (hx.strictMono ht₁) hη0 hint_t1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [H_j, η_j, G_j]
    rw [setIntegral_congr_set Ico_ae_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le ((hx.strictMono ht₁) Fin.castSucc_lt_succ).le]
  have hprod_eq : (∫ t in t₁..T, F_ent t) =
      ∫ p in Icc t₁ T ×ˢ (univ : Set ℝ),
        (η_k (eulerianDensity N x p.1 p.2) * dtφ p +
          q_k (eulerianDensity N x p.1 p.2) * dxφ p) := by
    rw [intervalIntegral.integral_of_le ht₁T, setIntegral_congr_set Ioc_ae_eq_Icc,
      Measure.volume_eq_prod, setIntegral_prod _ hi_tot_icc]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ setIntegral_univ.symm
  rw [hftc_sum, hprod_eq] at hint_ineq
  linarith

end Papers.arxiv_2403_11526
