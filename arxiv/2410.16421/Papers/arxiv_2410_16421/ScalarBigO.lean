/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Emmet Lawless,
   "Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and
   Stochastic Differential Equations: Part I -- ODEs", arXiv:2410.16421,
   https://arxiv.org/abs/2410.16421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.SubexponentialWeight
public import Papers.arxiv_2410_16421.Decomposition

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted $L_\infty$ Big-$O$ Characterisations for the Scalar Unit Equation

Scalar weighted $L_\infty$ big-$O$ and boundedness characterisations for
$y'(t) = -y(t) + f(t)$, $y(0) = 0$ on $[0, \infty)$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.16421».IsNondecWeight.intervalIntegrable`,
  `Papers.«arxiv-2410.16421».norm_isBigO_iff_forall_nonneg_of_nondec`,
  `Papers.«arxiv-2410.16421».norm_isBigO_iff_forall_nonneg_of_subexp`.
- `Papers.«arxiv-2410.16421».fthetay_monotone`,
  `Papers.«arxiv-2410.16421».fthetay_monotone_bdd`,
  `Papers.«arxiv-2410.16421».fthetay_subexponential`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.16421v1`):
- `\label{lemma.fthetaymonotone}`: `fthetay_monotone`, `fthetay_monotone_iff_isBigO`,
  `fthetay_monotone_forall_iff_isBigO`, `fthetay_monotone_iff_forall_nonneg` (generalized by
  omitting continuity of $\gamma$).
- `\label{lemma.fthetaymonotonebdd}`: `fthetay_monotone_bdd`, `fthetay_monotone_bdd_iff`.
- `\label{lemma.fthetaysubexponential}`: `fthetay_subexponential`,
  `fthetay_subexponential_iff_isBigO`, `fthetay_subexponential_forall_iff_isBigO`,
  `fthetay_subexponential_iff_forall_nonneg`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2410_16421

/-! ### 1. Weight Integrability and Global Weighted $L_\infty$ Equivalences -/

/-- A positive non-decreasing weight on $[0, \infty)$ is interval-integrable on $[a, b]$ for any
$a, b \ge 0$, without requiring continuity of $\gamma$. -/
lemma IsNondecWeight.intervalIntegrable {γ : ℝ → ℝ} (hγ : IsNondecWeight γ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable γ volume a b :=
  MonotoneOn.intervalIntegrable fun _ hx _ hy hxy ↦
    hγ.mono ((le_min ha hb).trans hx.1) ((le_min ha hb).trans hy.1) hxy

private lemma norm_isBigO_iff_forall_nonneg_aux {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {γ : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) (hγ_pos : ∀ t ≥ 0, 0 < γ t)
    (hγ_min : ∀ T ≥ 0, ∃ m₀ > 0, ∀ t ∈ Icc 0 T, m₀ ≤ γ t) :
    (g =O[atTop] γ) ↔ ∃ C > 0, ∀ t ≥ 0, ‖g t‖ ≤ C * γ t := by
  constructor
  · intro hgO
    obtain ⟨c, hc, hev⟩ := Asymptotics.isBigO_iff'.mp hgO
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    let T : ℝ := max T₀ 0
    have hT0 : 0 ≤ T := le_max_right _ _
    have hT₀T : T₀ ≤ T := le_max_left _ _
    obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT0⟩
      (hg.norm.mono Icc_subset_Ici_self)
    let M : ℝ := ‖g t₀‖
    have hM : 0 ≤ M := norm_nonneg _
    obtain ⟨m₀, hm₀, hm₀_le⟩ := hγ_min T hT0
    refine ⟨max c (M / m₀), lt_max_of_lt_left hc, fun t ht ↦ ?_⟩
    rcases le_total t T with htT | hTt
    · have hgt : ‖g t‖ ≤ M := ht₀_max ⟨ht, htT⟩
      have hm₀t : m₀ ≤ γ t := hm₀_le t ⟨ht, htT⟩
      have hC_ge : M / m₀ ≤ max c (M / m₀) := le_max_right _ _
      calc ‖g t‖ ≤ M := hgt
        _ = (M / m₀) * m₀ := by field_simp [hm₀.ne']
        _ ≤ max c (M / m₀) * m₀ := mul_le_mul_of_nonneg_right hC_ge hm₀.le
        _ ≤ max c (M / m₀) * γ t :=
            mul_le_mul_of_nonneg_left hm₀t (lt_max_of_lt_left hc).le
    · have hbd := hT₀ t (hT₀T.trans hTt)
      rw [Real.norm_of_nonneg (hγ_pos t ht).le] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hγ_pos t ht).le)
  · rintro ⟨C, hC, hbd⟩
    refine Asymptotics.isBigO_iff'.mpr ⟨C, hC, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_⟩
    rw [Real.norm_of_nonneg (hγ_pos t ht).le]
    exact hbd t ht

/-- Global weighted $L_\infty$ equivalence for continuous normed-space functions against a
non-decreasing weight (no continuity of $\gamma$ required). -/
lemma norm_isBigO_iff_forall_nonneg_of_nondec {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {γ : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) (hγ : IsNondecWeight γ) :
    (g =O[atTop] γ) ↔ ∃ C > 0, ∀ t ≥ 0, ‖g t‖ ≤ C * γ t :=
  norm_isBigO_iff_forall_nonneg_aux hg (fun _ ht ↦ hγ.pos ht)
    fun _ _ ↦ ⟨γ 0, hγ.pos_zero, fun _ ht ↦ hγ.zero_le ht.1⟩

/-- Global weighted $L_\infty$ equivalence for continuous normed-space functions against a
finite-lag subexponential weight. -/
lemma norm_isBigO_iff_forall_nonneg_of_subexp {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {γ : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (g =O[atTop] γ) ↔ ∃ C > 0, ∀ t ≥ 0, ‖g t‖ ≤ C * γ t :=
  norm_isBigO_iff_forall_nonneg_aux hg (fun _ ht ↦ hγ.pos ht) fun T hT ↦ by
    obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT⟩
      (hγ.continuousOn.mono Icc_subset_Ici_self)
    exact ⟨γ m, hγ.pos hm_mem.1, fun _ ht ↦ hm_min ht⟩

/-- Global weighted $L_\infty$ equivalence for continuous real functions against a non-decreasing
weight (no continuity of $\gamma$ required). -/
lemma isBigO_iff_forall_nonneg_of_nondec {g γ : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hγ : IsNondecWeight γ) :
    (g =O[atTop] γ) ↔ ∃ C > 0, ∀ t ≥ 0, |g t| ≤ C * γ t := by
  simpa only [Real.norm_eq_abs] using norm_isBigO_iff_forall_nonneg_of_nondec hg hγ

/-- Global weighted $L_\infty$ equivalence for continuous real functions against a finite-lag
subexponential weight. -/
private lemma isBigO_iff_forall_nonneg_of_subexp {g γ : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (g =O[atTop] γ) ↔ ∃ C > 0, ∀ t ≥ 0, |g t| ≤ C * γ t := by
  simpa only [Real.norm_eq_abs] using norm_isBigO_iff_forall_nonneg_of_subexp hg hγ

/-- Eventual upper boundedness of $|g(t)| / \gamma(t)$ is equivalent to a global bound
$|g(t)| \le C \gamma(t)$ on $[0, \infty)$ when $g$ is continuous on $[0, \infty)$ and $\gamma$
is a non-decreasing weight (no continuity of $\gamma$ required). -/
lemma isBoundedUnder_div_iff_forall_nonneg_of_nondec {g γ : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hγ : IsNondecWeight γ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |g t| / γ t) ↔
      ∃ C > 0, ∀ t ≥ 0, |g t| ≤ C * γ t := by
  have hne : ∀ᶠ t in atTop, γ t ≠ 0 :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (hγ.pos ht).ne'
  have hbigO := Asymptotics.isBigO_iff_isBoundedUnder_le_div (f := g) hne
  have heq : (fun t ↦ ‖g t‖ / ‖γ t‖) =ᶠ[atTop] (fun t ↦ |g t| / γ t) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ by
      dsimp only
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (hγ.pos ht).le]
  have hcongr :
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ‖g t‖ / ‖γ t‖) ↔
        Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |g t| / γ t) :=
    ⟨fun ⟨b, hb⟩ ↦ ⟨b, (heq.and hb).mono fun _ ⟨h1, h2⟩ ↦ h1 ▸ h2⟩,
     fun ⟨b, hb⟩ ↦ ⟨b, (heq.and hb).mono fun _ ⟨h1, h2⟩ ↦ h1.symm ▸ h2⟩⟩
  exact hcongr.symm.trans (hbigO.symm.trans (isBigO_iff_forall_nonneg_of_nondec hg hγ))

/-! ### 2. Auxiliary Exponential and Integral Estimates -/

private lemma integral_exp_neg_sub_le_one (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) ≤ 1 := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ Real.exp (-(t - r))) (Real.exp (-(t - s))) s := fun s _ ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ -(t - r)) 1 s :=
      (((hasDerivAt_const s t).fun_sub (hasDerivAt_id s)).fun_neg).congr_deriv (by ring)
    exact hd.exp.congr_deriv (mul_one _)
  have hcont : Continuous fun s : ℝ ↦ Real.exp (-(t - s)) :=
    Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  simp only [sub_self, neg_zero, Real.exp_zero, sub_zero]
  have hpos : 0 < Real.exp (-t) := Real.exp_pos _
  linarith

private lemma abs_I_le_of_ge_delta {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {Δ t M : ℝ} (hΔ : 0 < Δ) (htΔ : Δ ≤ t)
    (havg : ∀ θ ∈ Icc 0 Δ, |movingAvg f θ t| ≤ M) :
    |∫ s in (0 : ℝ)..t, (f s - movingAvg f Δ s / Δ)| ≤ M := by
  have ht0 : 0 ≤ t := hΔ.le.trans htΔ
  rw [decomposition_I_ge hf hΔ htΔ, abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
  have hint : IntervalIntegrable (fun θ ↦ movingAvg f θ t) volume 0 Δ :=
    ((continuousOn_movingAvg_left hf ht0).mono fun _ (h : _ ∈ uIcc 0 Δ) ↦
      (uIcc_of_le hΔ.le ▸ h).1).intervalIntegrable
  have hmono : |∫ θ in (0 : ℝ)..Δ, movingAvg f θ t| ≤ Δ * M :=
    calc |∫ θ in (0 : ℝ)..Δ, movingAvg f θ t|
      _ ≤ ∫ θ in (0 : ℝ)..Δ, |movingAvg f θ t| :=
          intervalIntegral.abs_integral_le_integral_abs hΔ.le
      _ ≤ ∫ _ in (0 : ℝ)..Δ, M :=
          intervalIntegral.integral_mono_on hΔ.le hint.abs intervalIntegrable_const
            fun θ hθ ↦ havg θ hθ
      _ = Δ * M := by simp [intervalIntegral.integral_const, smul_eq_mul]
  calc Δ⁻¹ * |∫ θ in (0 : ℝ)..Δ, movingAvg f θ t|
    _ ≤ Δ⁻¹ * (Δ * M) := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hΔ.le)
    _ = M := by field_simp [hΔ.ne']

/-! ### 3. Non-Decreasing Weights and Bounded Solutions -/

/-- Characterisation of weighted $O(\gamma)$ bounds for the unit-damping scalar equation
$y'(t) = -y(t) + f(t)$, $y(0) = 0$ with a positive non-decreasing weight $\gamma$. -/
theorem fthetay_monotone {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    List.TFAE
      [∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t,
       ∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t,
       y =O[atTop] γ] := by
  have hAC : (∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) →
      y =O[atTop] γ := by
    rintro ⟨Δ, hΔ, K, hK, havg⟩
    let δ : ℝ → ℝ := fun s ↦ f s - movingAvg f Δ s / Δ
    let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, δ s
    have hδ_cont : ContinuousOn δ (Ici 0) :=
      hf.sub ((continuousOn_movingAvg_right hf hΔ.le).div_const Δ)
    have hI_cont : ContinuousOn I (Ici 0) := continuousOn_primitive_Ici hδ_cont
    have hI_bd : ∀ t ≥ 0, |I t| ≤ 2 * K * γ t := fun t ht ↦ by
      rcases le_total t Δ with htΔ | hΔt
      · rw [show I t = movingAvg f Δ t - Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg f Δ s from
          (decomposition_I_le hf hΔ ht htΔ).2]
        have havg_t : |movingAvg f Δ t| ≤ K * γ t := havg Δ ⟨hΔ.le, le_rfl⟩ t ht
        have hint : IntervalIntegrable (fun s ↦ movingAvg f Δ s) volume 0 t :=
          intervalIntegrable_of_continuousOn_Ici (continuousOn_movingAvg_right hf hΔ.le) le_rfl ht
        have hmono : |∫ s in (0 : ℝ)..t, movingAvg f Δ s| ≤ Δ * (K * γ t) := by
          have h1 : |∫ s in (0 : ℝ)..t, movingAvg f Δ s| ≤
              ∫ s in (0 : ℝ)..t, |movingAvg f Δ s| :=
            intervalIntegral.abs_integral_le_integral_abs ht
          have h2 : ∫ s in (0 : ℝ)..t, |movingAvg f Δ s| ≤ ∫ _ in (0 : ℝ)..t, (K * γ t) :=
            intervalIntegral.integral_mono_on ht hint.abs intervalIntegrable_const fun s hs ↦
              (havg Δ ⟨hΔ.le, le_rfl⟩ s hs.1).trans
                (mul_le_mul_of_nonneg_left (hγ.mono hs.1 ht hs.2) hK.le)
          have h3 : ∫ _ in (0 : ℝ)..t, (K * γ t) = t * (K * γ t) := by
            simp [intervalIntegral.integral_const, smul_eq_mul]; ring
          have h4 : t * (K * γ t) ≤ Δ * (K * γ t) :=
            mul_le_mul_of_nonneg_right htΔ (mul_nonneg hK.le (hγ.pos ht).le)
          linarith
        have hdiv : |Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg f Δ s| ≤ K * γ t := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
          calc Δ⁻¹ * |∫ s in (0 : ℝ)..t, movingAvg f Δ s|
            _ ≤ Δ⁻¹ * (Δ * (K * γ t)) :=
                mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hΔ.le)
            _ = K * γ t := by field_simp [hΔ.ne']
        calc |movingAvg f Δ t - Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg f Δ s|
          _ ≤ |movingAvg f Δ t| + |Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg f Δ s| := abs_sub _ _
          _ ≤ K * γ t + K * γ t := add_le_add havg_t hdiv
          _ = 2 * K * γ t := by ring
      · have hle := abs_I_le_of_ge_delta hf hΔ hΔt fun θ hθ ↦ havg θ hθ t (hΔ.le.trans hΔt)
        have hnn : 0 ≤ K * γ t := mul_nonneg hK.le (hγ.pos (hΔ.le.trans hΔt)).le
        exact hle.trans (by linarith)
    refine (isBigO_iff_forall_nonneg_of_nondec hy.2.continuousOn hγ).mpr
      ⟨K * (4 + Δ⁻¹), by positivity, fun t ht ↦ ?_⟩
    have hrep := decomposition_y_rep_ave hf hy hΔ ht
    dsimp only at hrep
    change y t = Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) +
      I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s at hrep
    have hcont_exp : Continuous fun s : ℝ ↦ Real.exp (-(t - s)) :=
      Real.continuous_exp.comp ((continuous_const.sub continuous_id).neg)
    have hint_γ : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * γ s) volume 0 t :=
      (hγ.intervalIntegrable le_rfl ht).continuousOn_mul hcont_exp.continuousOn
    have hint_exp_γ_le : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * γ s ≤ γ t := by
      have h1 : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * γ s ≤
          ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * γ t :=
        intervalIntegral.integral_mono_on ht hint_γ
          (hcont_exp.intervalIntegrable 0 t |>.mul_const _) fun s hs ↦
            mul_le_mul_of_nonneg_left (hγ.mono hs.1 ht hs.2) (Real.exp_pos _).le
      rw [intervalIntegral.integral_mul_const] at h1
      exact h1.trans (mul_le_of_le_one_left (hγ.pos ht).le (integral_exp_neg_sub_le_one t))
    have hint_fΔ : IntervalIntegrable
        (fun s ↦ Real.exp (-(t - s)) * movingAvg f Δ s) volume 0 t :=
      ((hcont_exp.continuousOn.mul (continuousOn_movingAvg_right hf hΔ.le)).mono
        fun _ (h : _ ∈ uIcc 0 t) ↦ (uIcc_of_le ht ▸ h).1).intervalIntegrable
    have hint_I : IntervalIntegrable (fun s ↦ Real.exp (-(t - s)) * I s) volume 0 t :=
      ((hcont_exp.continuousOn.mul hI_cont).mono
        fun _ (h : _ ∈ uIcc 0 t) ↦ (uIcc_of_le ht ▸ h).1).intervalIntegrable
    have hfΔ_le : |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s| ≤ K * γ t := by
      calc |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s|
        _ ≤ ∫ s in (0 : ℝ)..t, |Real.exp (-(t - s)) * movingAvg f Δ s| :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ ≤ ∫ s in (0 : ℝ)..t, K * (Real.exp (-(t - s)) * γ s) :=
            intervalIntegral.integral_mono_on ht hint_fΔ.abs (hint_γ.const_mul K) fun s hs ↦ by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              calc Real.exp (-(t - s)) * |movingAvg f Δ s|
                _ ≤ Real.exp (-(t - s)) * (K * γ s) :=
                    mul_le_mul_of_nonneg_left (havg Δ ⟨hΔ.le, le_rfl⟩ s hs.1) (Real.exp_pos _).le
                _ = K * (Real.exp (-(t - s)) * γ s) := by ring
        _ = K * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * γ s :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ K * γ t := mul_le_mul_of_nonneg_left hint_exp_γ_le hK.le
    have hI_int_le : |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| ≤ 2 * K * γ t := by
      calc |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s|
        _ ≤ ∫ s in (0 : ℝ)..t, |Real.exp (-(t - s)) * I s| :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ ≤ ∫ s in (0 : ℝ)..t, (2 * K) * (Real.exp (-(t - s)) * γ s) :=
            intervalIntegral.integral_mono_on ht hint_I.abs (hint_γ.const_mul (2 * K))
              fun s hs ↦ by
                rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                calc Real.exp (-(t - s)) * |I s|
                  _ ≤ Real.exp (-(t - s)) * (2 * K * γ s) :=
                      mul_le_mul_of_nonneg_left (hI_bd s hs.1) (Real.exp_pos _).le
                  _ = (2 * K) * (Real.exp (-(t - s)) * γ s) := by ring
        _ = (2 * K) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * γ s :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (2 * K) * γ t := mul_le_mul_of_nonneg_left hint_exp_γ_le (by positivity)
    rw [hrep]
    calc |Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) +
            I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s|
      _ ≤ |Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) + I t| +
            |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| := abs_sub _ _
      _ ≤ (|Δ⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s| + |I t|) +
            |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (Δ⁻¹ * (K * γ t) + 2 * K * γ t) + 2 * K * γ t := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
          gcongr
          exact hI_bd t ht
      _ = K * (4 + Δ⁻¹) * γ t := by ring
  have hBA : (∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) →
      ∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t :=
    fun hB ↦ ⟨1, one_pos, hB 1 one_pos⟩
  have hCB : y =O[atTop] γ →
      ∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t := by
    intro hyO Δ hΔ
    obtain ⟨K, hK, hy_bd⟩ := (isBigO_iff_forall_nonneg_of_nondec hy.2.continuousOn hγ).mp hyO
    refine ⟨K * (2 + Δ), by positivity, fun θ hθ t ht ↦ ?_⟩
    let a : ℝ := max (t - θ) 0
    have ha0 : 0 ≤ a := le_max_right _ _
    have hat : a ≤ t := max_le (sub_le_self t hθ.1) ht
    have hta : t - a ≤ Δ := by linarith [le_max_left (t - θ) 0, hθ.2]
    have hint_y : IntervalIntegrable y volume a t :=
      intervalIntegrable_of_continuousOn_Ici hy.2.continuousOn ha0 ht
    have hint_γ : IntervalIntegrable (fun s ↦ K * γ s) volume a t :=
      (hγ.intervalIntegrable ha0 ht).const_mul K
    have hy_a : |y a| ≤ K * γ t :=
      (hy_bd a ha0).trans (mul_le_mul_of_nonneg_left (hγ.mono ha0 ht hat) hK.le)
    have hint_le : |∫ s in a..t, y s| ≤ Δ * (K * γ t) := by
      calc |∫ s in a..t, y s|
        _ ≤ ∫ s in a..t, |y s| := intervalIntegral.abs_integral_le_integral_abs hat
        _ ≤ ∫ s in a..t, K * γ s :=
            intervalIntegral.integral_mono_on hat hint_y.abs hint_γ fun s hs ↦
              hy_bd s (ha0.trans hs.1)
        _ ≤ ∫ _ in a..t, (K * γ t) :=
            intervalIntegral.integral_mono_on hat hint_γ intervalIntegrable_const fun s hs ↦
              mul_le_mul_of_nonneg_left (hγ.mono (ha0.trans hs.1) ht hs.2) hK.le
        _ = (t - a) * (K * γ t) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ Δ * (K * γ t) := mul_le_mul_of_nonneg_right hta (mul_nonneg hK.le (hγ.pos ht).le)
    rw [hy.movingAvg_eq hθ.1 ht]
    calc |y t - y a + ∫ s in a..t, y s|
      _ ≤ |y t - y a| + |∫ s in a..t, y s| := abs_add_le _ _
      _ ≤ (|y t| + |y a|) + |∫ s in a..t, y s| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ (K * γ t + K * γ t) + Δ * (K * γ t) := add_le_add (add_le_add (hy_bd t ht) hy_a) hint_le
      _ = K * (2 + Δ) * γ t := by ring
  exact List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨fun h ↦ hCB (hAC h),
      List.isChain_cons_cons.mpr ⟨fun h ↦ hAC (hBA h), .singleton _⟩⟩)
    (fun h ↦ hBA (hCB h))

/-- Existential big-$O$ equivalence from `fthetay_monotone`. -/
lemma fthetay_monotone_iff_isBigO {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    (∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) ↔ y =O[atTop] γ :=
  (fthetay_monotone hf hy hγ).out 1 3

/-- Universal big-$O$ equivalence from `fthetay_monotone`. -/
lemma fthetay_monotone_forall_iff_isBigO {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    (∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) ↔ y =O[atTop] γ :=
  (fthetay_monotone hf hy hγ).out 2 3

/-- Fixed-lag big-$O$ equivalence from `fthetay_monotone` for any $\Delta > 0$. -/
lemma fthetay_monotone_of_pos_iff_isBigO {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) ↔ y =O[atTop] γ :=
  ⟨fun h ↦ (fthetay_monotone_iff_isBigO hf hy hγ).mp ⟨Δ, hΔ, h⟩,
   fun h ↦ (fthetay_monotone_forall_iff_isBigO hf hy hγ).mpr h Δ hΔ⟩

/-- Global pointwise weighted bound equivalence from `fthetay_monotone`. -/
lemma fthetay_monotone_iff_forall_nonneg {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) :
    (∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) ↔
      ∃ D > 0, ∀ t ≥ 0, |y t| ≤ D * γ t :=
  (fthetay_monotone_iff_isBigO hf hy hγ).trans
    (isBigO_iff_forall_nonneg_of_nondec hy.2.continuousOn hγ)

/-- Global pointwise weighted bound equivalence from `fthetay_monotone` for any fixed
$\Delta > 0$. -/
lemma fthetay_monotone_of_pos_iff_forall_nonneg {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : IsNondecWeight γ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) ↔
      ∃ D > 0, ∀ t ≥ 0, |y t| ≤ D * γ t :=
  (fthetay_monotone_of_pos_iff_isBigO hf hy hγ hΔ).trans
    (isBigO_iff_forall_nonneg_of_nondec hy.2.continuousOn hγ)

/-- Characterisation of global boundedness of solutions of $y'(t) = -y(t) + f(t)$, $y(0) = 0$. -/
theorem fthetay_monotone_bdd {f y : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) :
    List.TFAE
      [∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C,
       ∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C,
       ∃ D > 0, ∀ t ≥ 0, |y t| ≤ D] := by
  have h1 : IsNondecWeight (fun _ ↦ (1 : ℝ)) := isNondecWeight_const one_pos
  have htfae := fthetay_monotone hf hy h1
  have hC : ((y =O[atTop] fun _ : ℝ ↦ (1 : ℝ)) ↔ ∃ D > 0, ∀ t ≥ 0, |y t| ≤ D) := by
    simpa only [mul_one] using isBigO_iff_forall_nonneg_of_nondec hy.2.continuousOn h1
  have hAB : (∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C) →
      ∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C := by
    intro hA
    have hA' : ∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * 1 := by
      simpa only [mul_one] using hA
    have hB' := (htfae.out 1 2).mp hA'
    simpa only [mul_one] using hB'
  have hBC : (∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C) →
      ∃ D > 0, ∀ t ≥ 0, |y t| ≤ D := by
    intro hB
    have hB' : ∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * 1 := by
      simpa only [mul_one] using hB
    exact hC.mp ((htfae.out 2 3).mp hB')
  have hCA : (∃ D > 0, ∀ t ≥ 0, |y t| ≤ D) →
      ∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C := by
    intro hD
    have hA' := (htfae.out 3 1).mp (hC.mpr hD)
    simpa only [mul_one] using hA'
  exact List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨hAB, List.isChain_cons_cons.mpr ⟨hBC, .singleton _⟩⟩) hCA

/-- Equivalence between uniform moving-average boundedness and global boundedness of $y$. -/
lemma fthetay_monotone_bdd_iff {f y : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) :
    (∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C) ↔
      ∃ D > 0, ∀ t ≥ 0, |y t| ≤ D :=
  (fthetay_monotone_bdd hf hy).out 1 3

/-! ### 4. Finite-Lag Subexponential Weights -/

/-- Characterisation of weighted $O(\gamma)$ bounds for the unit-damping scalar equation
$y'(t) = -y(t) + f(t)$, $y(0) = 0$ with a finite-lag subexponential weight $\gamma$. -/
theorem fthetay_subexponential {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    List.TFAE
      [∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t,
       ∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t,
       y =O[atTop] γ] := by
  have hAC : (∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) →
      y =O[atTop] γ := by
    rintro ⟨Δ, hΔ, K, hK, havg⟩
    let δ : ℝ → ℝ := fun s ↦ f s - movingAvg f Δ s / Δ
    let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, δ s
    have hδ_cont : ContinuousOn δ (Ici 0) :=
      hf.sub ((continuousOn_movingAvg_right hf hΔ.le).div_const Δ)
    have hI_cont : ContinuousOn I (Ici 0) := continuousOn_primitive_Ici hδ_cont
    obtain ⟨m_min, hm_min_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, left_mem_Icc.mpr hΔ.le⟩ (hγ.continuousOn.mono Icc_subset_Ici_self)
    obtain ⟨m_max, hm_max_mem, hm_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, left_mem_Icc.mpr hΔ.le⟩ (hγ.continuousOn.mono Icc_subset_Ici_self)
    have hm_min_pos : 0 < γ m_min := hγ.pos hm_min_mem.1
    have hm_max_pos : 0 < γ m_max := hγ.pos hm_max_mem.1
    let K' : ℝ := K * (1 + γ m_max / γ m_min)
    have hKK' : K ≤ K' := by
      have hratio : 0 ≤ γ m_max / γ m_min := div_nonneg hm_max_pos.le hm_min_pos.le
      nlinarith
    have hK' : 0 < K' := hK.trans_le hKK'
    have hI_bd : ∀ t ≥ 0, |I t| ≤ K' * γ t := fun t ht ↦ by
      rcases le_total t Δ with htΔ | hΔt
      · rw [show I t = movingAvg f Δ t - Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg f Δ s from
          (decomposition_I_le hf hΔ ht htΔ).2]
        have havg_t : |movingAvg f Δ t| ≤ K * γ t := havg Δ ⟨hΔ.le, le_rfl⟩ t ht
        have hint : IntervalIntegrable (fun s ↦ movingAvg f Δ s) volume 0 t :=
          intervalIntegrable_of_continuousOn_Ici (continuousOn_movingAvg_right hf hΔ.le) le_rfl ht
        have hmono : |∫ s in (0 : ℝ)..t, movingAvg f Δ s| ≤ Δ * (K * γ m_max) := by
          have h1 : |∫ s in (0 : ℝ)..t, movingAvg f Δ s| ≤
              ∫ s in (0 : ℝ)..t, |movingAvg f Δ s| :=
            intervalIntegral.abs_integral_le_integral_abs ht
          have h2 : ∫ s in (0 : ℝ)..t, |movingAvg f Δ s| ≤ ∫ _ in (0 : ℝ)..t, (K * γ m_max) :=
            intervalIntegral.integral_mono_on ht hint.abs intervalIntegrable_const fun s hs ↦
              (havg Δ ⟨hΔ.le, le_rfl⟩ s hs.1).trans
                (mul_le_mul_of_nonneg_left (hm_max ⟨hs.1, hs.2.trans htΔ⟩) hK.le)
          have h3 : ∫ _ in (0 : ℝ)..t, (K * γ m_max) = t * (K * γ m_max) := by
            simp [intervalIntegral.integral_const, smul_eq_mul]; ring
          have h4 : t * (K * γ m_max) ≤ Δ * (K * γ m_max) :=
            mul_le_mul_of_nonneg_right htΔ (mul_nonneg hK.le hm_max_pos.le)
          linarith
        have hdiv : |Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg f Δ s| ≤
            K * (γ m_max / γ m_min) * γ t := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
          calc Δ⁻¹ * |∫ s in (0 : ℝ)..t, movingAvg f Δ s|
            _ ≤ Δ⁻¹ * (Δ * (K * γ m_max)) :=
                mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hΔ.le)
            _ = K * (γ m_max / γ m_min) * γ m_min := by
                field_simp [hΔ.ne', hm_min_pos.ne']
            _ ≤ K * (γ m_max / γ m_min) * γ t :=
                mul_le_mul_of_nonneg_left (hm_min ⟨ht, htΔ⟩)
                  (mul_nonneg hK.le (div_nonneg hm_max_pos.le hm_min_pos.le))
        calc |movingAvg f Δ t - Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg f Δ s|
          _ ≤ |movingAvg f Δ t| + |Δ⁻¹ * ∫ s in (0 : ℝ)..t, movingAvg f Δ s| := abs_sub _ _
          _ ≤ K * γ t + K * (γ m_max / γ m_min) * γ t := add_le_add havg_t hdiv
          _ = K' * γ t := by dsimp only [K']; ring
      · have hle := abs_I_le_of_ge_delta hf hΔ hΔt fun θ hθ ↦ havg θ hθ t (hΔ.le.trans hΔt)
        exact hle.trans (mul_le_mul_of_nonneg_right hKK' (hγ.pos (hΔ.le.trans hΔt)).le)
    obtain ⟨C₁, hC₁, hconv_fΔ⟩ := hγ.isBigO_integral_exp_sub one_pos hK.le
      (fun t ht ↦ intervalIntegrable_of_continuousOn_Ici
        (continuousOn_movingAvg_right hf hΔ.le) le_rfl ht)
      (fun t ht ↦ by simpa only [Real.norm_eq_abs] using havg Δ ⟨hΔ.le, le_rfl⟩ t ht)
    obtain ⟨C₂, hC₂, hconv_I⟩ := hγ.isBigO_integral_exp_sub one_pos hK'.le
      (fun t ht ↦ intervalIntegrable_of_continuousOn_Ici hI_cont le_rfl ht)
      (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hI_bd t ht)
    refine (isBigO_iff_forall_nonneg_of_subexp hy.2.continuousOn hγ).mpr
      ⟨Δ⁻¹ * C₁ + K' + C₂, by positivity, fun t ht ↦ ?_⟩
    have hrep := decomposition_y_rep_ave hf hy hΔ ht
    dsimp only at hrep
    change y t = Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) +
      I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s at hrep
    have hfΔ_bd : |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s| ≤ C₁ * γ t := by
      simpa only [neg_one_mul, smul_eq_mul, Real.norm_eq_abs] using hconv_fΔ t ht
    have hI_int_bd : |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| ≤ C₂ * γ t := by
      simpa only [neg_one_mul, smul_eq_mul, Real.norm_eq_abs] using hconv_I t ht
    rw [hrep]
    calc |Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) +
            I t - ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s|
      _ ≤ |Δ⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s) + I t| +
            |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| := abs_sub _ _
      _ ≤ (|Δ⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * movingAvg f Δ s| + |I t|) +
            |∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * I s| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (Δ⁻¹ * (C₁ * γ t) + K' * γ t) + C₂ * γ t := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hΔ)]
          gcongr
          exact hI_bd t ht
      _ = (Δ⁻¹ * C₁ + K' + C₂) * γ t := by ring
  have hBA : (∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) →
      ∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t :=
    fun hB ↦ ⟨1, one_pos, hB 1 one_pos⟩
  have hCB : y =O[atTop] γ →
      ∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t := by
    intro hyO Δ hΔ
    obtain ⟨K, hK, hy_bd⟩ := (isBigO_iff_forall_nonneg_of_subexp hy.2.continuousOn hγ).mp hyO
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hγ.tendstoUniformlyOn_div_sub Δ) 1 one_pos)
    let T : ℝ := max T₀ Δ
    have hTΔ : Δ ≤ T := le_max_right _ _
    have hT0 : 0 ≤ T := hΔ.le.trans hTΔ
    have hT_sub : ∀ t ≥ T, ∀ u ∈ Icc 0 Δ, γ (t - u) ≤ 2 * γ t := fun t ht u hu ↦ by
      have hdist := hT₀ t ((le_max_left _ _).trans ht) u hu
      rw [Real.dist_eq] at hdist
      have hlt : γ (t - u) / γ t < 2 := by linarith [(abs_lt.mp hdist).1]
      exact (div_le_iff₀ (hγ.pos (hT0.trans ht))).mp hlt.le
    let F : ℝ × ℝ → ℝ := fun p ↦ |movingAvg f p.1 p.2| / γ p.2
    have hF_cont : ContinuousOn F (Icc 0 Δ ×ˢ Icc 0 T) := by
      have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ |movingAvg f p.1 p.2|) (Icc 0 Δ ×ˢ Icc 0 T) :=
        ((continuousOn_movingAvg hf).mono
          fun _ (hp : _ ∈ Icc (0 : ℝ) Δ ×ˢ Icc (0 : ℝ) T) ↦ ⟨hp.1.1, hp.2.1⟩).abs
      have hden : ContinuousOn (fun p : ℝ × ℝ ↦ γ p.2) (Icc 0 Δ ×ˢ Icc 0 T) :=
        hγ.continuousOn.comp continuousOn_snd
          fun _ (hp : _ ∈ Icc (0 : ℝ) Δ ×ˢ Icc (0 : ℝ) T) ↦ hp.2.1
      exact hnum.div hden fun _ (hp : _ ∈ Icc (0 : ℝ) Δ ×ˢ Icc (0 : ℝ) T) ↦ hγ.ne_zero hp.2.1
    obtain ⟨p₀, _, hp₀_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ⟨(0, 0), ⟨left_mem_Icc.mpr hΔ.le, left_mem_Icc.mpr hT0⟩⟩ hF_cont
    let M : ℝ := F p₀
    refine ⟨max ((3 + 2 * Δ) * K) M, lt_max_of_lt_left (by positivity), fun θ hθ t ht ↦ ?_⟩
    rcases le_total t T with htT | hTt
    · have hp_mem : (θ, t) ∈ Icc (0 : ℝ) Δ ×ˢ Icc (0 : ℝ) T := ⟨hθ, ⟨ht, htT⟩⟩
      have hdiv : |movingAvg f θ t| / γ t ≤ M := hp₀_max hp_mem
      have hle_M : |movingAvg f θ t| ≤ M * γ t := (div_le_iff₀ (hγ.pos ht)).mp hdiv
      exact hle_M.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hγ.pos ht).le)
    · have htΔ : Δ ≤ t := hTΔ.trans hTt
      have hθt : θ ≤ t := hθ.2.trans htΔ
      have htθ : 0 ≤ t - θ := sub_nonneg.mpr hθt
      have hsub_le : t - θ ≤ t := sub_le_self t hθ.1
      have hy_sub : |y (t - θ)| ≤ 2 * K * γ t :=
        (hy_bd (t - θ) htθ).trans (by
          calc K * γ (t - θ) ≤ K * (2 * γ t) :=
                mul_le_mul_of_nonneg_left (hT_sub t hTt θ hθ) hK.le
            _ = 2 * K * γ t := by ring)
      have hint_y : IntervalIntegrable y volume (t - θ) t :=
        intervalIntegrable_of_continuousOn_Ici hy.2.continuousOn htθ ht
      have hint_le : |∫ s in (t - θ)..t, y s| ≤ 2 * K * Δ * γ t := by
        calc |∫ s in (t - θ)..t, y s|
          _ ≤ ∫ s in (t - θ)..t, |y s| := intervalIntegral.abs_integral_le_integral_abs hsub_le
          _ ≤ ∫ _ in (t - θ)..t, (2 * K * γ t) :=
              intervalIntegral.integral_mono_on hsub_le hint_y.abs intervalIntegrable_const
                fun s hs ↦ by
                  have htu : t - s ∈ Icc 0 Δ :=
                    ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, hθ.2]⟩
                  have hs0 : 0 ≤ s := htθ.trans hs.1
                  calc |y s| ≤ K * γ s := hy_bd s hs0
                    _ = K * γ (t - (t - s)) := by rw [sub_sub_cancel]
                    _ ≤ K * (2 * γ t) := mul_le_mul_of_nonneg_left (hT_sub t hTt (t - s) htu) hK.le
                    _ = 2 * K * γ t := by ring
          _ = θ * (2 * K * γ t) := by
              simp [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]; ring
          _ ≤ Δ * (2 * K * γ t) :=
              mul_le_mul_of_nonneg_right hθ.2 (mul_nonneg (by positivity) (hγ.pos ht).le)
          _ = 2 * K * Δ * γ t := by ring
      have havg_eq : movingAvg f θ t = y t - y (t - θ) + ∫ s in (t - θ)..t, y s := by
        simpa only [max_eq_left htθ] using hy.movingAvg_eq hθ.1 ht
      have hbound : |movingAvg f θ t| ≤ (3 + 2 * Δ) * K * γ t := by
        rw [havg_eq]
        calc |y t - y (t - θ) + ∫ s in (t - θ)..t, y s|
          _ ≤ |y t - y (t - θ)| + |∫ s in (t - θ)..t, y s| := abs_add_le _ _
          _ ≤ (|y t| + |y (t - θ)|) + |∫ s in (t - θ)..t, y s| :=
              add_le_add (abs_sub _ _) le_rfl
          _ ≤ (K * γ t + 2 * K * γ t) + 2 * K * Δ * γ t :=
              add_le_add (add_le_add (hy_bd t ht) hy_sub) hint_le
          _ = (3 + 2 * Δ) * K * γ t := by ring
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hγ.pos ht).le)
  exact List.tfae_of_cycle
    (List.isChain_cons_cons.mpr ⟨fun h ↦ hCB (hAC h),
      List.isChain_cons_cons.mpr ⟨fun h ↦ hAC (hBA h), .singleton _⟩⟩)
    (fun h ↦ hBA (hCB h))

/-- Existential big-$O$ equivalence from `fthetay_subexponential`. -/
lemma fthetay_subexponential_iff_isBigO {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) ↔ y =O[atTop] γ :=
  (fthetay_subexponential hf hy hγ).out 1 3

/-- Universal big-$O$ equivalence from `fthetay_subexponential`. -/
lemma fthetay_subexponential_forall_iff_isBigO {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∀ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) ↔ y =O[atTop] γ :=
  (fthetay_subexponential hf hy hγ).out 2 3

/-- Fixed-lag big-$O$ equivalence from `fthetay_subexponential` for any $\Delta > 0$. -/
lemma fthetay_subexponential_of_pos_iff_isBigO {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    (∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) ↔ y =O[atTop] γ :=
  ⟨fun h ↦ (fthetay_subexponential_iff_isBigO hf hy hγ).mp ⟨Δ, hΔ, h⟩,
   fun h ↦ (fthetay_subexponential_forall_iff_isBigO hf hy hγ).mpr h Δ hΔ⟩

/-- Global pointwise weighted bound equivalence from `fthetay_subexponential`. -/
lemma fthetay_subexponential_iff_forall_nonneg {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ) :
    (∃ Δ > 0, ∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) ↔
      ∃ D > 0, ∀ t ≥ 0, |y t| ≤ D * γ t :=
  (fthetay_subexponential_iff_isBigO hf hy hγ).trans
    (isBigO_iff_forall_nonneg_of_subexp hy.2.continuousOn hγ)

/-- Global pointwise weighted bound equivalence from `fthetay_subexponential` for any fixed
$\Delta > 0$. -/
lemma fthetay_subexponential_of_pos_iff_forall_nonneg {f y γ : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hy : IsScalarUnitSol f y) (hγ : Asymptotics.IsFiniteLagSubexponential γ)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    (∃ C > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, |movingAvg f θ t| ≤ C * γ t) ↔
      ∃ D > 0, ∀ t ≥ 0, |y t| ≤ D * γ t :=
  (fthetay_subexponential_of_pos_iff_isBigO hf hy hγ hΔ).trans
    (isBigO_iff_forall_nonneg_of_subexp hy.2.continuousOn hγ)

end Papers.arxiv_2410_16421
