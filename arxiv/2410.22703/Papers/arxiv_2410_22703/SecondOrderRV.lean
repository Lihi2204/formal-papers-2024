module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22703.Defs

import PaperLib.Analysis.Asymptotics.RegularVariation
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Second-Order Regular Variation, Uniform Convergence, and Potter Bounds

Develops uniform first- and second-order regular variation on compact intervals and the global
Drees–de Haan Potter-type second-order upper bound for tail quantile functions (`\eqref{eq:rv}`,
`\eqref{eq:2rv}` of `arXiv:2410.22703`).

## Main declarations

* `Papers.«arxiv-2410.22703».secondOrderLimit_pos_of_one_lt`
* `Papers.«arxiv-2410.22703».HasSecondOrderRegularVariation.isRegularlyVarying_abs`
* `Papers.«arxiv-2410.22703».HasSecondOrderRegularVariation.tendstoUniformlyOn_abs_div`
* `Papers.«arxiv-2410.22703».HasSecondOrderRegularVariation.tendstoUniformlyOn_Icc`
* `Papers.«arxiv-2410.22703».HasSecondOrderRegularVariation.exists_potter_bound_Ici_one`
* `Papers.«arxiv-2410.22703».HasRegularlyVaryingTailQuantile.tendstoUniformlyOn_div`

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Section 2.2 `\label{sec:scalefree}`, `\eqref{eq:rv}`, `\eqref{eq:2rv}`, and Section 4).
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2410_22703

private lemma measurable_tailQuantile (μ : Measure ℝ) : Measurable (tailQuantile μ) := by
  rw [tailQuantile_def]
  exact μ.measurable_quantile.comp (measurable_const.sub (measurable_const.div measurable_id))

private lemma le_mul_of_div_le {T a x t : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t) (hax : a ≤ x)
    (ht : T / a ≤ t) : T ≤ x * t := by
  rw [mul_comm x t]
  exact ((div_le_iff₀ ha).mp ht).trans (mul_le_mul_of_nonneg_left hax ht0)

private lemma abs_le_two_of_abs_sub_one_lt {z : ℝ} (hz : |z - 1| < 1) : |z| ≤ 2 := by
  have h := abs_sub_abs_le_abs_sub z 1; norm_num at h; linarith

private lemma eventually_ne_zero_of_2rv {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) : ∀ᶠ t in atTop, A t ≠ 0 := by
  rw [hasSecondOrderRegularVariation_def] at h2rv
  exact h2rv.2.2.1.elim (·.mono fun _ h ↦ h.ne') (·.mono fun _ h ↦ h.ne)

/-- Positivity of the second-order limiting kernel `secondOrderLimit γ ρ x` for `ρ ≤ 0` and
`x > 1`. -/
theorem secondOrderLimit_pos_of_one_lt (γ ρ : ℝ) (hρ : ρ ≤ 0) {x : ℝ} (hx : 1 < x) :
    0 < secondOrderLimit γ ρ x := by
  rw [secondOrderLimit_apply]
  refine mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx) γ) ?_
  split_ifs with h0
  · exact Real.log_pos hx
  · have hρ_lt : ρ < 0 := lt_of_le_of_ne hρ h0
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg hx hρ_lt)) hρ_lt

private lemma secondOrderLimit_mul_two_sub (γ ρ : ℝ) {c : ℝ} (hc : 0 < c) :
    secondOrderLimit γ ρ (c * 2) - 2 ^ γ * secondOrderLimit γ ρ c =
      c ^ (γ + ρ) * secondOrderLimit γ ρ 2 := by
  simp only [secondOrderLimit_apply]
  rw [Real.mul_rpow hc.le two_pos.le]
  split_ifs with h0
  · subst h0; rw [Real.log_mul hc.ne' two_ne_zero, add_zero]; ring
  · rw [Real.mul_rpow hc.le two_pos.le, Real.rpow_add hc]; ring

private lemma tendsto_div_of_secondOrderRV {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t ↦ A (c * t) / A t) atTop (𝓝 (c ^ ρ)) := by
  have hrv2 := (hasRegularlyVaryingTailQuantile_iff.mp hrv).2
  have hA_ne := eventually_ne_zero_of_2rv h2rv
  rw [hasSecondOrderRegularVariation_def] at h2rv
  obtain ⟨_, hρ, _, _, hA_lim⟩ := h2rv
  let Q : ℝ → ℝ → ℝ := fun t x ↦ (tailQuantile μ (t * x) / tailQuantile μ t - x ^ α⁻¹) / A t
  let R : ℝ → ℝ := fun t ↦ (tailQuantile μ (t * c) / tailQuantile μ t) * Q (t * c) 2
  have hR : Tendsto R atTop (𝓝 (c ^ α⁻¹ * secondOrderLimit α⁻¹ ρ 2)) :=
    (hrv2.tendsto_div_mul_right hc).mul ((hA_lim 2 two_pos).comp (tendsto_id.atTop_mul_const hc))
  have hR_pos : 0 < c ^ α⁻¹ * secondOrderLimit α⁻¹ ρ 2 :=
    mul_pos (Real.rpow_pos_of_pos hc α⁻¹) (secondOrderLimit_pos_of_one_lt α⁻¹ ρ hρ one_lt_two)
  have h_quot := ((hA_lim (c * 2) (mul_pos hc two_pos)).sub
    ((tendsto_const_nhds (x := 2 ^ α⁻¹)).mul (hA_lim c hc))).div hR hR_pos.ne'
  have h_lim_eq : (secondOrderLimit α⁻¹ ρ (c * 2) - 2 ^ α⁻¹ * secondOrderLimit α⁻¹ ρ c) /
      (c ^ α⁻¹ * secondOrderLimit α⁻¹ ρ 2) = c ^ ρ := by
    have hden := mul_ne_zero (Real.rpow_pos_of_pos hc α⁻¹).ne'
      (secondOrderLimit_pos_of_one_lt α⁻¹ ρ hρ one_lt_two).ne'
    rw [secondOrderLimit_mul_two_sub α⁻¹ ρ hc, Real.rpow_add hc,
      show c ^ α⁻¹ * c ^ ρ * secondOrderLimit α⁻¹ ρ 2 =
        c ^ ρ * (c ^ α⁻¹ * secondOrderLimit α⁻¹ ρ 2) by ring, mul_div_cancel_right₀ _ hden]
  rw [h_lim_eq] at h_quot
  refine h_quot.congr' ?_
  filter_upwards [hrv2.eventually_ne_zero, (tendsto_id.atTop_mul_const hc).eventually
    hrv2.eventually_ne_zero, hA_ne, (tendsto_id.atTop_mul_const hc).eventually hA_ne,
    hR.eventually_ne hR_pos.ne'] with t hUt hUtc hAt hAtc hRt
  dsimp only [Function.comp_apply, id_eq, Pi.div_apply] at hUtc hAtc ⊢
  have h_ident : Q t (c * 2) - 2 ^ α⁻¹ * Q t c = R t * (A (t * c) / A t) := by
    dsimp only [Q, R]; rw [← mul_assoc t c 2, Real.mul_rpow hc.le two_pos.le]
    field_simp [hUt, hUtc, hAt, hAtc]; ring
  rw [h_ident, mul_comm c t, mul_div_cancel_left₀ _ hRt]

/-- Under second-order regular variation of the tail quantile function, `t ↦ |A t|` is
regularly varying of index `ρ`. -/
theorem HasSecondOrderRegularVariation.isRegularlyVarying_abs
    {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) :
    Asymptotics.IsRegularlyVarying (fun t ↦ |A t|) ρ := by
  refine ⟨(eventually_ne_zero_of_2rv h2rv).mono fun _ ↦ abs_pos.mpr, fun c hc ↦ ?_⟩
  have hlim := (tendsto_div_of_secondOrderRV hrv h2rv hc).abs
  rw [abs_of_pos (Real.rpow_pos_of_pos hc ρ)] at hlim
  exact hlim.congr fun t ↦ abs_div (A (c * t)) (A t)

private noncomputable def approxScale (μ : Measure ℝ) (α ρ : ℝ) (t : ℝ) : ℝ :=
  (tailQuantile μ (t * 2) / tailQuantile μ t - 2 ^ α⁻¹) / secondOrderLimit α⁻¹ ρ 2

private lemma measurable_approxScale (μ : Measure ℝ) (α ρ : ℝ) :
    Measurable (approxScale μ α ρ) := by
  unfold approxScale
  have hm := measurable_tailQuantile μ
  exact (((hm.comp (measurable_id.mul_const 2)).div hm).sub measurable_const).div_const _

private lemma tendsto_approxScale_div_self {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) :
    Tendsto (fun t ↦ approxScale μ α ρ t / A t) atTop (𝓝 1) := by
  have hA_ne := eventually_ne_zero_of_2rv h2rv
  rw [hasSecondOrderRegularVariation_def] at h2rv
  obtain ⟨_, hρ, _, _, hA_lim⟩ := h2rv
  have hc2 := secondOrderLimit_pos_of_one_lt α⁻¹ ρ hρ one_lt_two
  have hdiv := (hA_lim 2 two_pos).div_const (secondOrderLimit α⁻¹ ρ 2)
  rw [div_self hc2.ne'] at hdiv
  refine hdiv.congr' (hA_ne.mono fun t ht ↦ ?_)
  dsimp only [approxScale]; rw [div_div, div_div, mul_comm (A t)]

private lemma approxScale_eventually_sign {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) :
    (∀ᶠ t in atTop, 0 < approxScale μ α ρ t) ∨
      (∀ᶠ t in atTop, approxScale μ α ρ t < 0) := by
  have hratio := (tendsto_approxScale_div_self h2rv).eventually (lt_mem_nhds zero_lt_one)
  rw [hasSecondOrderRegularVariation_def] at h2rv
  rcases h2rv.2.2.1 with hpos | hneg
  · exact Or.inl (hpos.and hratio |>.mono fun _ ⟨ht, hr⟩ ↦ by
      simpa [div_mul_cancel₀ _ ht.ne.symm] using mul_pos hr ht)
  · exact Or.inr (hneg.and hratio |>.mono fun _ ⟨ht, hr⟩ ↦ by
      simpa [div_mul_cancel₀ _ ht.ne] using mul_neg_of_pos_of_neg hr ht)

private lemma approxScale_eventually_ne_zero {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) :
    ∀ᶠ t in atTop, approxScale μ α ρ t ≠ 0 :=
  (approxScale_eventually_sign h2rv).elim (·.mono fun _ h ↦ h.ne') (·.mono fun _ h ↦ h.ne)

private lemma isRegularlyVarying_abs_approxScale {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) :
    Asymptotics.IsRegularlyVarying (fun t ↦ |approxScale μ α ρ t|) ρ := by
  have hrvA := h2rv.isRegularlyVarying_abs hrv
  have hratio := (tendsto_approxScale_div_self h2rv).abs
  rw [abs_one] at hratio
  refine hrvA.of_isEquivalent ?_
  rw [Asymptotics.isEquivalent_iff_tendsto_one hrvA.eventually_ne_zero]
  exact hratio.congr fun t ↦ abs_div (approxScale μ α ρ t) (A t)

private lemma div_eq_abs_div_of_eventually_sign {g : ℝ → ℝ}
    (hsign : (∀ᶠ t in atTop, 0 < g t) ∨ (∀ᶠ t in atTop, g t < 0))
    {a b : ℝ} (ha : 0 < a) :
    ∀ᶠ t in atTop, ∀ x ∈ Icc a b, g (x * t) / g t = |g (x * t)| / |g t| := by
  rcases hsign with hpos | hneg
  · obtain ⟨T, hT⟩ := eventually_atTop.mp hpos
    refine eventually_atTop.mpr ⟨max 0 (max T (T / a)), fun t ht x hx ↦ ?_⟩
    have hxt := le_mul_of_div_le ha ((le_max_left _ _).trans ht) hx.1
      (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
    rw [abs_of_pos (hT (x * t) hxt),
      abs_of_pos (hT t (((le_max_left _ _).trans (le_max_right _ _)).trans ht))]
  · obtain ⟨T, hT⟩ := eventually_atTop.mp hneg
    refine eventually_atTop.mpr ⟨max 0 (max T (T / a)), fun t ht x hx ↦ ?_⟩
    have hxt := le_mul_of_div_le ha ((le_max_left _ _).trans ht) hx.1
      (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
    rw [abs_of_neg (hT (x * t) hxt),
      abs_of_neg (hT t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)),
      neg_div_neg_eq]

private lemma tendstoUniformlyOn_congr' {f₁ f₂ : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {s : Set ℝ}
    (hf : TendstoUniformlyOn f₁ F atTop s)
    (h_eq : ∀ᶠ t in atTop, ∀ x ∈ s, f₁ t x = f₂ t x) : TendstoUniformlyOn f₂ F atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢; intro ε hε
  filter_upwards [hf ε hε, h_eq] with t ht heq x hx
  rw [← heq x hx]; exact ht x hx

private lemma tendstoUniformlyOn_const_left {g : ℝ → ℝ} {c : ℝ} {s : Set ℝ}
    (hg : Tendsto g atTop (𝓝 c)) :
    TendstoUniformlyOn (fun t _ ↦ g t) (fun _ ↦ c) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hg.eventually (Metric.ball_mem_nhds c hε)] with t ht _ _
  simpa [dist_comm] using ht

private lemma tendstoUniformlyOn_mul_of_one {f g : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {s : Set ℝ}
    (hf : TendstoUniformlyOn f F atTop s) (hg : TendstoUniformlyOn g (fun _ ↦ 1) atTop s)
    (hF_bdd : ∃ M > 0, ∀ x ∈ s, |F x| ≤ M) :
    TendstoUniformlyOn (fun t x ↦ f t x * g t x) F atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  intro ε hε; obtain ⟨M, hM, hF⟩ := hF_bdd
  filter_upwards [hf (ε / 4) (by positivity),
    hg (min 1 (ε / (2 * M))) (lt_min zero_lt_one (by positivity))] with t ht1 ht2 x hx
  have hd1 : |f t x - F x| < ε / 4 := by simpa [Real.dist_eq, abs_sub_comm] using ht1 x hx
  have hd2 : |g t x - 1| < min 1 (ε / (2 * M)) := by
    simpa [Real.dist_eq, abs_sub_comm] using ht2 x hx
  have hg_bd := abs_le_two_of_abs_sub_one_lt (hd2.trans_le (min_le_left _ _))
  rw [Real.dist_eq, abs_sub_comm,
    show f t x * g t x - F x = (f t x - F x) * g t x + F x * (g t x - 1) by ring]
  have hp1 : |(f t x - F x) * g t x| < ε / 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (f t x - F x)]
  have hp2 : |F x * (g t x - 1)| < ε / 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hF x hx) (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left (hd2.trans_le (min_le_right _ _)) hM).trans_eq
        (by field_simp [hM.ne']))
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma tendstoUniformlyOn_mul_right_const {f : ℝ → ℝ → ℝ} {F h : ℝ → ℝ} {s : Set ℝ}
    (hf : TendstoUniformlyOn f F atTop s) (hh : ∃ M > 0, ∀ x ∈ s, |h x| ≤ M) :
    TendstoUniformlyOn (fun t x ↦ f t x * h x) (fun x ↦ F x * h x) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢
  intro ε hε; obtain ⟨M, hM, hbd⟩ := hh
  filter_upwards [hf (ε / M) (div_pos hε hM)] with t ht x hx
  rw [Real.dist_eq, show F x * h x - f t x * h x = (F x - f t x) * h x by ring, abs_mul]
  have hd : |F x - f t x| < ε / M := by simpa [Real.dist_eq] using ht x hx
  exact (mul_le_mul_of_nonneg_left (hbd x hx) (abs_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_right hd hM).trans_eq (div_mul_cancel₀ ε hM.ne'))

private lemma bddAbove_abs_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ M > 0, ∀ x ∈ Icc a b, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
  exact ⟨max M 1, zero_lt_one.trans_le (le_max_right M 1),
    fun x hx ↦ (hM (mem_image_of_mem _ hx)).trans (le_max_left M 1)⟩

private lemma bddAbove_abs_rpow_Icc {a b : ℝ} (ha : 0 < a) (p : ℝ) :
    ∃ M > 0, ∀ x ∈ Icc a b, |x ^ p| ≤ M :=
  bddAbove_abs_Icc (ContinuousOn.rpow_const continuousOn_id
    fun _ (hx : _ ∈ Icc a b) ↦ Or.inl (ha.trans_le hx.1).ne')

private lemma tendstoUniformlyOn_approxScale_div
    {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun t x ↦ approxScale μ α ρ (x * t) / approxScale μ α ρ t)
      (fun x ↦ x ^ ρ) atTop (Icc a b) := by
  have h_abs := (isRegularlyVarying_abs_approxScale hrv h2rv).tendstoUniformlyOn_div
    (continuous_abs.measurable.comp (measurable_approxScale μ α ρ)) ha (b := b)
  exact tendstoUniformlyOn_congr' h_abs
    ((div_eq_abs_div_of_eventually_sign (approxScale_eventually_sign h2rv) ha).mono
      fun _ ht x hx ↦ (ht x hx).symm)

/-- Uniform convergence `A (x * t) / A t → x ^ ρ` on compact intervals `[a, b] ⊂ (0, ∞)` under
second-order regular variation (without assuming measurability of `A`). -/
theorem HasSecondOrderRegularVariation.tendstoUniformlyOn_abs_div
    {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun t x ↦ A (x * t) / A t) (fun x ↦ x ^ ρ) atTop (Icc a b) := by
  have h_ratio := tendsto_approxScale_div_self h2rv
  have h_inv : Tendsto (fun s ↦ A s / approxScale μ α ρ s) atTop (𝓝 1) := by
    simpa only [inv_one, inv_div] using h_ratio.inv₀ one_ne_zero
  have h_left : TendstoUniformlyOn (fun t x ↦ A (x * t) / approxScale μ α ρ (x * t))
      (fun _ ↦ 1) atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨S, hS⟩ := eventually_atTop.mp (h_inv.eventually (Metric.ball_mem_nhds 1 hε))
    refine eventually_atTop.mpr ⟨max 0 (S / a), fun t ht x hx ↦ ?_⟩
    simpa [dist_comm] using hS (x * t)
      (le_mul_of_div_le ha ((le_max_left _ _).trans ht) hx.1 ((le_max_right _ _).trans ht))
  have h_prod1 := tendstoUniformlyOn_mul_of_one h_left (tendstoUniformlyOn_const_left h_ratio)
    ⟨1, zero_lt_one, fun _ _ ↦ by norm_num⟩
  have h_full := tendstoUniformlyOn_mul_of_one (tendstoUniformlyOn_approxScale_div hrv h2rv ha)
    h_prod1 (bddAbove_abs_rpow_Icc ha ρ)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (approxScale_eventually_ne_zero h2rv)
  refine tendstoUniformlyOn_congr' h_full ?_
  filter_upwards [eventually_ne_zero_of_2rv h2rv, approxScale_eventually_ne_zero h2rv,
    eventually_ge_atTop (max 0 (T₁ / a))] with t hAt hA1t ht x hx
  have hxt_ne := hT₁ (x * t)
    (le_mul_of_div_le ha ((le_max_left _ _).trans ht) hx.1 ((le_max_right _ _).trans ht))
  field_simp [hAt, hA1t, hxt_ne]

private noncomputable def expRatio (μ : Measure ℝ) (γ u s : ℝ) : ℝ :=
  Real.exp (-γ * s) * tailQuantile μ (Real.exp (u + s)) / tailQuantile μ (Real.exp u)

private noncomputable def scaleRatio (μ : Measure ℝ) (α ρ u s : ℝ) : ℝ :=
  approxScale μ α ρ (Real.exp (u + s)) / approxScale μ α ρ (Real.exp u)

private noncomputable def secondOrderExp (μ : Measure ℝ) (α ρ u s : ℝ) : ℝ :=
  (expRatio μ α⁻¹ u s - 1) / approxScale μ α ρ (Real.exp u)

private noncomputable def psiKernel (ρ s : ℝ) : ℝ :=
  if ρ = 0 then s else (Real.exp (ρ * s) - 1) / ρ

private lemma measurable_secondOrderExp_snd (μ : Measure ℝ) (α ρ u : ℝ) :
    Measurable (fun s ↦ secondOrderExp μ α ρ u s) := by
  dsimp only [secondOrderExp, expRatio]
  have hexp := (measurable_tailQuantile μ).comp
    (Real.measurable_exp.comp ((measurable_const (a := u)).add measurable_id))
  have h1 := Real.measurable_exp.comp ((measurable_const (a := -α⁻¹)).mul measurable_id)
  exact (((h1.mul hexp).div_const _).sub measurable_const).div_const _

private lemma continuous_psiKernel (ρ : ℝ) : Continuous (psiKernel ρ) := by
  unfold psiKernel; split_ifs
  · exact continuous_id
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).div_const ρ

private lemma secondOrderExp_zero {μ : Measure ℝ} {α ρ u : ℝ}
    (hU : tailQuantile μ (Real.exp u) ≠ 0) : secondOrderExp μ α ρ u 0 = 0 := by
  dsimp only [secondOrderExp, expRatio]
  simp only [mul_zero, Real.exp_zero, one_mul, add_zero, div_self hU, sub_self, zero_div]

private lemma secondOrderExp_add {μ : Measure ℝ} {α ρ u s z : ℝ}
    (hU_u : tailQuantile μ (Real.exp u) ≠ 0) (hU_us : tailQuantile μ (Real.exp (u + s)) ≠ 0)
    (hA_u : approxScale μ α ρ (Real.exp u) ≠ 0)
    (hA_us : approxScale μ α ρ (Real.exp (u + s)) ≠ 0) :
    secondOrderExp μ α ρ u (s + z) - secondOrderExp μ α ρ u s =
      expRatio μ α⁻¹ u s * scaleRatio μ α ρ u s * secondOrderExp μ α ρ (u + s) z := by
  dsimp only [secondOrderExp, expRatio, scaleRatio]
  rw [mul_add, Real.exp_add, add_assoc u s z]; field_simp [hU_u, hU_us, hA_u, hA_us]; ring

private lemma psiKernel_add (ρ s z : ℝ) :
    psiKernel ρ (s + z) - psiKernel ρ s = Real.exp (ρ * s) * psiKernel ρ z := by
  dsimp only [psiKernel]; split_ifs with h0
  · subst h0; simp
  · rw [mul_add, Real.exp_add]; field_simp [h0]; ring

private lemma psiKernel_log (γ ρ : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ γ * psiKernel ρ (Real.log x) = secondOrderLimit γ ρ x := by
  rw [secondOrderLimit_apply]; dsimp only [psiKernel]; split_ifs with h0
  · rfl
  · rw [mul_comm ρ (Real.log x), ← Real.rpow_def_of_pos hx]

private lemma tendsto_secondOrderExp {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) (s : ℝ) :
    Tendsto (fun u ↦ secondOrderExp μ α ρ u s) atTop (𝓝 (psiKernel ρ s)) := by
  have hA_ne := eventually_ne_zero_of_2rv h2rv
  have hA1_ne := approxScale_eventually_ne_zero h2rv
  have h2rv' := h2rv; rw [hasSecondOrderRegularVariation_def] at h2rv'
  let x : ℝ := Real.exp s; have hx : 0 < x := Real.exp_pos s
  have h_main := (h2rv'.2.2.2.2 x hx).div (tendsto_approxScale_div_self h2rv) one_ne_zero
  rw [div_one] at h_main
  have h_scaled := (tendsto_const_nhds (x := x ^ (-α⁻¹))).mul h_main
  have h_lim_eq : x ^ (-α⁻¹) * secondOrderLimit α⁻¹ ρ x = psiKernel ρ s := by
    rw [← psiKernel_log α⁻¹ ρ hx, ← mul_assoc, ← Real.rpow_add hx, neg_add_cancel,
      Real.rpow_zero, one_mul, Real.log_exp]
  rw [h_lim_eq] at h_scaled
  refine (h_scaled.comp Real.tendsto_exp_atTop).congr' ?_
  filter_upwards [Real.tendsto_exp_atTop.eventually hA_ne,
    Real.tendsto_exp_atTop.eventually hA1_ne] with u hAu hA1u
  dsimp only [Function.comp_apply, Pi.div_apply, secondOrderExp, expRatio]
  rw [Real.exp_add]
  have hxneg : Real.exp (-α⁻¹ * s) = x ^ (-α⁻¹) := by
    dsimp only [x]; rw [Real.rpow_def_of_pos hx, Real.log_exp, mul_comm s]
  have h_inv : x ^ (-α⁻¹) * x ^ α⁻¹ = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  have h_num : x ^ (-α⁻¹) * (tailQuantile μ (Real.exp u * x) / tailQuantile μ (Real.exp u) -
      x ^ α⁻¹) = Real.exp (-α⁻¹ * s) * tailQuantile μ (Real.exp u * Real.exp s) /
        tailQuantile μ (Real.exp u) - 1 := by rw [mul_sub, h_inv, hxneg]; ring
  rw [← h_num]; field_simp [hAu, hA1u]

private lemma tendstoUniformlyOn_expRatio {μ : Measure ℝ} {α : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (B : ℝ) :
    TendstoUniformlyOn (expRatio μ α⁻¹) (fun _ ↦ 1) atTop (Icc (-B) B) := by
  by_cases hB : 0 ≤ B
  · have h_unif := (hasRegularlyVaryingTailQuantile_iff.mp hrv).2.tendstoUniformlyOn_div
      (measurable_tailQuantile μ) (Real.exp_pos (-B)) (b := Real.exp B)
    have h_mul := tendstoUniformlyOn_mul_right_const h_unif
      (bddAbove_abs_rpow_Icc (Real.exp_pos (-B)) (-α⁻¹))
    rw [Metric.tendstoUniformlyOn_iff] at h_mul ⊢; intro ε hε
    filter_upwards [Real.tendsto_exp_atTop.eventually (h_mul ε hε)] with u hu s hs
    have hstep := hu (Real.exp s) ⟨Real.exp_le_exp.mpr hs.1, Real.exp_le_exp.mpr hs.2⟩
    rw [← Real.rpow_add (Real.exp_pos s), add_neg_cancel, Real.rpow_zero] at hstep
    rwa [show (tailQuantile μ (Real.exp s * Real.exp u) / tailQuantile μ (Real.exp u)) *
        (Real.exp s) ^ (-α⁻¹) = expRatio μ α⁻¹ u s by
      dsimp only [expRatio]; rw [Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp,
        mul_comm s (-α⁻¹), add_comm u s, Real.exp_add]; ring] at hstep
  · rw [Icc_eq_empty (by linarith)]; exact tendstoUniformlyOn_empty

private lemma tendstoUniformlyOn_scaleRatio {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) (B : ℝ) :
    TendstoUniformlyOn (scaleRatio μ α ρ) (fun s ↦ Real.exp (ρ * s)) atTop (Icc (-B) B) := by
  by_cases hB : 0 ≤ B
  · have h_unif := tendstoUniformlyOn_approxScale_div hrv h2rv (Real.exp_pos (-B))
      (b := Real.exp B)
    rw [Metric.tendstoUniformlyOn_iff] at h_unif ⊢; intro ε hε
    filter_upwards [Real.tendsto_exp_atTop.eventually (h_unif ε hε)] with u hu s hs
    have hstep := hu (Real.exp s) ⟨Real.exp_le_exp.mpr hs.1, Real.exp_le_exp.mpr hs.2⟩
    rw [Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp, mul_comm s ρ,
      show approxScale μ α ρ (Real.exp s * Real.exp u) / approxScale μ α ρ (Real.exp u) =
        scaleRatio μ α ρ u s by dsimp only [scaleRatio]; rw [add_comm u s, Real.exp_add]] at hstep
    exact hstep
  · rw [Icc_eq_empty (by linarith)]; exact tendstoUniformlyOn_empty

private lemma egorov_secondOrderExp_sub {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {v : ℕ → ℝ}
    (hv : Tendsto v atTop atTop) (c d : ℝ) :
    ∃ t : Set ℝ, volume t ≤ ENNReal.ofReal (1 / 3) ∧
      TendstoUniformlyOn (fun n s ↦ secondOrderExp μ α ρ (v n) s - psiKernel ρ s)
        (fun _ ↦ 0) atTop (Icc c d \ t) := by
  obtain ⟨t, _, _, hle, hunif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    (fun n ↦ ((measurable_secondOrderExp_snd μ α ρ (v n)).sub
      (continuous_psiKernel ρ).measurable).stronglyMeasurable)
    stronglyMeasurable_const (s := Icc c d) measurableSet_Icc measure_Icc_lt_top.ne
    (Eventually.of_forall fun y _ ↦ by
      simpa only [Pi.sub_apply, Function.comp_apply, sub_self] using
        ((tendsto_secondOrderExp h2rv y).comp hv).sub (tendsto_const_nhds (x := psiKernel ρ y)))
    (by positivity : (0 : ENNReal) < ENNReal.ofReal (1 / 3))
  exact ⟨t, hle, hunif⟩

private lemma tendstoUniformlyOn_secondOrderExp_sub_psiKernel
    {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) (B : ℝ) :
    TendstoUniformlyOn (fun u s ↦ secondOrderExp μ α ρ u s - psiKernel ρ s)
      (fun _ ↦ 0) atTop (Icc (-B) B) := by
  by_cases hB : 0 ≤ B
  · by_contra h_not
    rw [Metric.tendstoUniformlyOn_iff] at h_not; push Not at h_not
    obtain ⟨ε, hε, h_bad⟩ := h_not
    have h_seq : ∀ n : ℕ, ∃ p : ℝ × ℝ, (n : ℝ) ≤ p.1 ∧ p.2 ∈ Icc (-B) B ∧
        ε ≤ |secondOrderExp μ α ρ p.1 p.2 - psiKernel ρ p.2| := fun n ↦ by
      obtain ⟨u, hu, s, hs, hd⟩ := Filter.frequently_atTop.mp h_bad n
      exact ⟨(u, s), hu, hs, by simpa [Real.dist_eq, abs_sub_comm] using hd⟩
    choose p hp_ge hp_mem hp_dist using h_seq
    let u : ℕ → ℝ := fun n ↦ (p n).1; let s : ℕ → ℝ := fun n ↦ (p n).2
    have hu_top : Tendsto u atTop atTop := tendsto_atTop_mono hp_ge tendsto_natCast_atTop_atTop
    have hus_top : Tendsto (fun n ↦ u n + s n) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by dsimp only [u, s]; linarith [(hp_mem n).1])
        (hu_top.atTop_add (tendsto_const_nhds (x := -B)))
    obtain ⟨t₁, ht₁_le, ht₁_unif⟩ := egorov_secondOrderExp_sub h2rv hu_top (-B) (B + 1)
    obtain ⟨t₂, ht₂_le, ht₂_unif⟩ := egorov_secondOrderExp_sub h2rv hus_top 0 1
    let K_bd : ℝ := Real.exp (|ρ| * B) + 1
    have hK_pos : 0 < K_bd := by positivity
    obtain ⟨M_Ψ, hM_Ψ_pos, hM_Ψ⟩ := bddAbove_abs_Icc (continuous_psiKernel ρ).continuousOn
      (a := 0) (b := 1)
    have h_exp_bd : ∀ s' ∈ Icc (-B) B, |Real.exp (ρ * s')| ≤ Real.exp (|ρ| * B) := fun s' hs' ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact (le_abs_self (ρ * s')).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hs'.1, hs'.2⟩) (abs_nonneg _))
    have h_unif_prod := tendstoUniformlyOn_mul_of_one (tendstoUniformlyOn_scaleRatio hrv h2rv B)
      (tendstoUniformlyOn_expRatio hrv B) ⟨Real.exp (|ρ| * B), Real.exp_pos _, h_exp_bd⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp ht₁_unif (ε / 4) (by positivity))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp ht₂_unif (ε / (4 * K_bd)) (by positivity))
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hu_top.eventually
      ((Metric.tendstoUniformlyOn_iff.mp h_unif_prod) (min 1 (ε / (4 * M_Ψ)))
        (lt_min zero_lt_one (by positivity))))
    have hU_ne := (hasRegularlyVaryingTailQuantile_iff.mp hrv).2.eventually_ne_zero
    have hA1_ne := approxScale_eventually_ne_zero h2rv
    obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp
      ((hu_top.eventually (Real.tendsto_exp_atTop.eventually hU_ne)).and
        ((hu_top.eventually (Real.tendsto_exp_atTop.eventually hA1_ne)).and
          ((hus_top.eventually (Real.tendsto_exp_atTop.eventually hU_ne)).and
            (hus_top.eventually (Real.tendsto_exp_atTop.eventually hA1_ne)))))
    let n : ℕ := max (max N₁ N₂) (max N₃ N₄)
    let F : Set ℝ := Icc (0 : ℝ) 1 \ t₂; let K : Set ℝ := (fun z ↦ s n + z) '' F
    have hF_vol : ENNReal.ofReal (2 / 3) ≤ volume F := by
      have h_union : ENNReal.ofReal (2 / 3) + ENNReal.ofReal (1 / 3) ≤ volume F + volume t₂ := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, ← sub_zero (1 : ℝ), ← Real.volume_Icc]
        exact (measure_mono fun x hx ↦ (em (x ∈ t₂)).elim Or.inr fun h ↦ Or.inl ⟨hx, h⟩).trans
          (measure_union_le F t₂)
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
        (h_union.trans (add_le_add_right ht₂_le (volume F)))
    have hK_sub : K ⊆ Icc (-B) (B + 1) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨by linarith [(hp_mem n).1, hz.1.1], by linarith [(hp_mem n).2, hz.1.2]⟩
    have hKE : (K ∩ (Icc (-B) (B + 1) \ t₁)).Nonempty := by
      by_contra h_empty; rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have hK_t₁ : K ⊆ t₁ := fun y hyK ↦ by
        by_contra hyt₁; exact h_empty.subset ⟨hyK, hK_sub hyK, hyt₁⟩
      have hK_vol : volume K = volume F := by
        simp only [K, Set.image_add_left, measure_preimage_add]
      have h_real := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
        (hF_vol.trans (hK_vol.symm.trans_le ((measure_mono hK_t₁).trans ht₁_le)))
      norm_num at h_real
    obtain ⟨_, ⟨z, hzF, rfl⟩, hyE⟩ := hKE
    have h1 : |secondOrderExp μ α ρ (u n) (s n + z) - psiKernel ρ (s n + z)| < ε / 4 := by
      simpa [Real.dist_eq, abs_sub_comm] using
        hN₁ n ((le_max_left _ _).trans (le_max_left _ _)) (s n + z) hyE
    have h2 : |secondOrderExp μ α ρ (u n + s n) z - psiKernel ρ z| < ε / (4 * K_bd) := by
      simpa [Real.dist_eq, abs_sub_comm] using
        hN₂ n ((le_max_right _ _).trans (le_max_left _ _)) z hzF
    have h3 : |expRatio μ α⁻¹ (u n) (s n) * scaleRatio μ α ρ (u n) (s n) -
        Real.exp (ρ * s n)| < min 1 (ε / (4 * M_Ψ)) := by
      simpa [Real.dist_eq, abs_sub_comm, mul_comm (expRatio μ α⁻¹ (u n) (s n))] using
        hN₃ n ((le_max_left _ _).trans (le_max_right _ _)) (s n) (hp_mem n)
    obtain ⟨hUu, hA1u, hUus, hA1us⟩ := hN₄ n ((le_max_right _ _).trans (le_max_right _ _))
    let coeff := expRatio μ α⁻¹ (u n) (s n) * scaleRatio μ α ρ (u n) (s n)
    have h_coeff_bd : |coeff| ≤ K_bd := by
      have h1_lt : |coeff - Real.exp (ρ * s n)| < 1 := h3.trans_le (min_le_left _ _)
      linarith [abs_sub_abs_le_abs_sub coeff (Real.exp (ρ * s n)), h_exp_bd (s n) (hp_mem n)]
    have h_diff : (secondOrderExp μ α ρ (u n) (s n + z) - psiKernel ρ (s n + z)) -
          (secondOrderExp μ α ρ (u n) (s n) - psiKernel ρ (s n)) =
        coeff * (secondOrderExp μ α ρ (u n + s n) z - psiKernel ρ z) +
          (coeff - Real.exp (ρ * s n)) * psiKernel ρ z := by
      have hc := secondOrderExp_add hUu hUus hA1u hA1us (z := z)
      have hp := psiKernel_add ρ (s n) z
      rw [show (secondOrderExp μ α ρ (u n) (s n + z) - psiKernel ρ (s n + z)) -
          (secondOrderExp μ α ρ (u n) (s n) - psiKernel ρ (s n)) =
        (secondOrderExp μ α ρ (u n) (s n + z) - secondOrderExp μ α ρ (u n) (s n)) -
          (psiKernel ρ (s n + z) - psiKernel ρ (s n)) by ring, hc, hp]; ring
    have h_term1 : |coeff * (secondOrderExp μ α ρ (u n + s n) z - psiKernel ρ z)| < ε / 4 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right h_coeff_bd (abs_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left h2 hK_pos).trans_eq (by field_simp [hK_pos.ne']))
    have h_term2 : |(coeff - Real.exp (ρ * s n)) * psiKernel ρ z| < ε / 4 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hM_Ψ z hzF.1) (abs_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right (h3.trans_le (min_le_right _ _)) hM_Ψ_pos).trans_eq
          (by field_simp [hM_Ψ_pos.ne']))
    have h_contra : |secondOrderExp μ α ρ (u n) (s n) - psiKernel ρ (s n)| < ε := by
      let d₁ := secondOrderExp μ α ρ (u n) (s n + z) - psiKernel ρ (s n + z)
      let d₂ := secondOrderExp μ α ρ (u n) (s n) - psiKernel ρ (s n)
      rw [show secondOrderExp μ α ρ (u n) (s n) - psiKernel ρ (s n) = d₁ - (d₁ - d₂) by
        dsimp only [d₁, d₂]; ring, h_diff]
      linarith [abs_sub d₁ (coeff * (secondOrderExp μ α ρ (u n + s n) z - psiKernel ρ z) +
          (coeff - Real.exp (ρ * s n)) * psiKernel ρ z),
        abs_add_le (coeff * (secondOrderExp μ α ρ (u n + s n) z - psiKernel ρ z))
          ((coeff - Real.exp (ρ * s n)) * psiKernel ρ z)]
    exact lt_irrefl ε ((hp_dist n).trans_lt h_contra)
  · rw [Icc_eq_empty (by linarith)]; exact tendstoUniformlyOn_empty

/-- Uniform second-order regular variation on compact intervals `[a, b] ⊂ (0, ∞)`. -/
theorem HasSecondOrderRegularVariation.tendstoUniformlyOn_Icc
    {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn
      (fun t x ↦ (tailQuantile μ (t * x) / tailQuantile μ t - x ^ α⁻¹) / A t)
      (secondOrderLimit α⁻¹ ρ) atTop (Icc a b) := by
  by_cases hab : a ≤ b
  · let B : ℝ := max |Real.log a| |Real.log b|
    have h_exp_unif := tendstoUniformlyOn_secondOrderExp_sub_psiKernel hrv h2rv B
    obtain ⟨M, hM, hM_bd⟩ := bddAbove_abs_rpow_Icc ha α⁻¹ (b := b)
    have h_A1_unif : TendstoUniformlyOn
        (fun t x ↦ (tailQuantile μ (t * x) / tailQuantile μ t - x ^ α⁻¹) / approxScale μ α ρ t)
        (secondOrderLimit α⁻¹ ρ) atTop (Icc a b) := by
      rw [Metric.tendstoUniformlyOn_iff] at h_exp_unif ⊢; intro ε hε
      filter_upwards [Real.tendsto_log_atTop.eventually (h_exp_unif (ε / M) (div_pos hε hM)),
        eventually_gt_atTop (0 : ℝ)] with t ht ht0 x hx
      have hx_pos : 0 < x := ha.trans_le hx.1
      have hlog_x : Real.log x ∈ Icc (-B) B :=
        ⟨by linarith [Real.log_le_log ha hx.1, neg_abs_le (Real.log a),
            le_max_left |Real.log a| |Real.log b|],
         by linarith [Real.log_le_log hx_pos hx.2, le_abs_self (Real.log b),
            le_max_right |Real.log a| |Real.log b|]⟩
      have hstep : |secondOrderExp μ α ρ (Real.log t) (Real.log x) -
          psiKernel ρ (Real.log x)| < ε / M := by
        simpa [Real.dist_eq, abs_sub_comm] using ht (Real.log x) hlog_x
      have h_id : secondOrderLimit α⁻¹ ρ x -
            (tailQuantile μ (t * x) / tailQuantile μ t - x ^ α⁻¹) / approxScale μ α ρ t =
          x ^ α⁻¹ * (psiKernel ρ (Real.log x) -
            secondOrderExp μ α ρ (Real.log t) (Real.log x)) := by
        rw [← psiKernel_log α⁻¹ ρ hx_pos]; dsimp only [secondOrderExp, expRatio]
        rw [Real.exp_add, Real.exp_log ht0, Real.exp_log hx_pos, Real.rpow_def_of_pos hx_pos,
          mul_sub, mul_div_assoc', mul_sub, mul_one]
        congr 2; rw [mul_div_assoc', ← mul_assoc _ (Real.exp (-α⁻¹ * Real.log x)),
          ← Real.exp_add, show Real.log x * α⁻¹ + -α⁻¹ * Real.log x = 0 by ring,
          Real.exp_zero, one_mul]
      rw [Real.dist_eq, h_id, abs_mul, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right (hM_bd x hx) (abs_nonneg _)).trans_lt
        (by simpa [mul_div_cancel₀ ε hM.ne'] using mul_lt_mul_of_pos_left hstep hM)
    have h_lim_bd : ∃ K > 0, ∀ x ∈ Icc a b, |secondOrderLimit α⁻¹ ρ x| ≤ K :=
      bddAbove_abs_Icc (((ContinuousOn.rpow_const continuousOn_id fun y (hy : y ∈ Icc a b) ↦
        Or.inl (ha.trans_le hy.1).ne').mul ((continuous_psiKernel ρ).comp_continuousOn
          (continuousOn_id.log fun y hy ↦ (ha.trans_le hy.1).ne'))).congr
        fun y hy ↦ (psiKernel_log α⁻¹ ρ (ha.trans_le hy.1)).symm)
    have h_prod := tendstoUniformlyOn_mul_of_one h_A1_unif
      (tendstoUniformlyOn_const_left (tendsto_approxScale_div_self h2rv)) h_lim_bd
    refine tendstoUniformlyOn_congr' h_prod ?_
    filter_upwards [eventually_ne_zero_of_2rv h2rv,
      approxScale_eventually_ne_zero h2rv] with t hAt hA1t _ _
    field_simp [hAt, hA1t]
  · rw [Icc_eq_empty hab]; exact tendstoUniformlyOn_empty

private lemma secondOrderExp_nat_mul_add {μ : Measure ℝ} {α ρ u d rem : ℝ}
    (N : ℕ) (hU : ∀ j : ℕ, tailQuantile μ (Real.exp (u + j * d)) ≠ 0)
    (hA : ∀ j : ℕ, approxScale μ α ρ (Real.exp (u + j * d)) ≠ 0) :
    secondOrderExp μ α ρ u (N * d + rem) =
      (∑ j ∈ Finset.range N, expRatio μ α⁻¹ u (j * d) * scaleRatio μ α ρ u (j * d) *
        secondOrderExp μ α ρ (u + j * d) d) +
      expRatio μ α⁻¹ u (N * d) * scaleRatio μ α ρ u (N * d) *
        secondOrderExp μ α ρ (u + N * d) rem := by
  have h_nat : ∀ k : ℕ, secondOrderExp μ α ρ u (k * d) =
      ∑ j ∈ Finset.range k, expRatio μ α⁻¹ u (j * d) * scaleRatio μ α ρ u (j * d) *
        secondOrderExp μ α ρ (u + j * d) d := fun k ↦ by
    induction k with
    | zero => simpa using secondOrderExp_zero (by simpa using hU 0)
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_one_mul, Finset.sum_range_succ, ← ih]
      linarith [secondOrderExp_add (by simpa using hU 0) (hU k) (by simpa using hA 0) (hA k)
        (z := d)]
  rw [← h_nat N]; linarith [secondOrderExp_add (by simpa using hU 0) (hU N)
    (by simpa using hA 0) (hA N) (z := rem)]

/-- Global Drees–de Haan Potter-type second-order uniform bound on `[T, ∞) × [1, ∞)`: for any
`δ > 0`, there exist `C > 0` and `T > 1` such that `0 < U t`, `A t ≠ 0`, and
`|U (t * x) / U t - x ^ α⁻¹| ≤ C * |A t| * x ^ (α⁻¹ + δ)` for all `t ≥ T` and `x ≥ 1`. -/
theorem HasSecondOrderRegularVariation.exists_potter_bound_Ici_one
    {μ : Measure ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ T > 1, (∀ t ≥ T, 0 < tailQuantile μ t ∧ A t ≠ 0) ∧
      ∀ t ≥ T, ∀ x ≥ 1,
        |tailQuantile μ (t * x) / tailQuantile μ t - x ^ α⁻¹| ≤ C * |A t| * x ^ (α⁻¹ + δ) := by
  have h2rv' := h2rv; rw [hasSecondOrderRegularVariation_def] at h2rv'
  have hρ := h2rv'.2.1; have hrv2 := (hasRegularlyVaryingTailQuantile_iff.mp hrv).2
  let d : ℝ := Real.log 2; have hd : 0 < d := Real.log_pos one_lt_two
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_secondOrderExp_sub_psiKernel hrv h2rv d) 1 zero_lt_one)
  obtain ⟨M_Ψ, _, hM_Ψ⟩ := bddAbove_abs_Icc (continuous_psiKernel ρ).continuousOn
    (a := 0) (b := d)
  let M₀ : ℝ := 1 + M_Ψ; have hM₀_pos : 0 < M₀ := by positivity
  have hH_bd : ∀ v ≥ U₀, ∀ z ∈ Icc (0 : ℝ) d, |secondOrderExp μ α ρ v z| ≤ M₀ :=
    fun v hv z hz ↦ by
      have h1 : |secondOrderExp μ α ρ v z - psiKernel ρ z| < 1 := by
        simpa [Real.dist_eq, abs_sub_comm] using hU₀ v hv z ⟨by linarith [hz.1, hd], hz.2⟩
      linarith [abs_sub_abs_le_abs_sub (secondOrderExp μ α ρ v z) (psiKernel ρ z), hM_Ψ z hz]
  let L_U : ℝ → ℝ := fun t ↦ t ^ (-α⁻¹) * tailQuantile μ t
  let L_A : ℝ → ℝ := fun t ↦ t ^ (-ρ) * |approxScale μ α ρ t|
  obtain ⟨T_U, _, hLU_pos, hLU_pot⟩ :=
    (Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hrv2).exists_potter_bound
      ((measurable_id.pow_const (-α⁻¹)).mul (measurable_tailQuantile μ)) one_lt_two
      (by positivity : 0 < δ / 3)
  obtain ⟨T_A, _, hLA_pos, hLA_pot⟩ :=
    (Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
      (isRegularlyVarying_abs_approxScale hrv h2rv)).exists_potter_bound
      ((measurable_id.pow_const (-ρ)).mul
        (continuous_abs.measurable.comp (measurable_approxScale μ α ρ))) one_lt_two
      (by positivity : 0 < δ / 3)
  obtain ⟨T_rat, hT_rat⟩ := eventually_atTop.mp
    ((tendsto_approxScale_div_self h2rv).eventually (Metric.ball_mem_nhds 1 zero_lt_one))
  obtain ⟨T_ne, hT_ne⟩ := eventually_atTop.mp (eventually_ne_zero_of_2rv h2rv)
  let T : ℝ := max (max 2 (Real.exp U₀)) (max (max T_U T_A) (max T_rat T_ne))
  have hT_gt1 : 1 < T := lt_of_lt_of_le one_lt_two ((le_max_left _ _).trans (le_max_left _ _))
  have hT_exp : Real.exp U₀ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT_U : T_U ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hT_A : T_A ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hT_rat' : T_rat ≤ T :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hT_ne' : T_ne ≤ T :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h_props : ∀ t ≥ T, 0 < tailQuantile μ t ∧ A t ≠ 0 ∧
      approxScale μ α ρ t ≠ 0 ∧ |approxScale μ α ρ t| ≤ 2 * |A t| := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans (hT_gt1.trans_le ht)
    have h_rat2 := abs_le_two_of_abs_sub_one_lt
      (by simpa [Real.dist_eq] using hT_rat t (hT_rat'.trans ht) :
        |approxScale μ α ρ t / A t - 1| < 1)
    rw [abs_div] at h_rat2
    exact ⟨pos_of_mul_pos_right (hLU_pos t (hT_U.trans ht)) (Real.rpow_nonneg ht_pos.le _),
      hT_ne t (hT_ne'.trans ht),
      abs_pos.mp (pos_of_mul_pos_right (hLA_pos t (hT_A.trans ht))
        (Real.rpow_nonneg ht_pos.le _)),
      (div_le_iff₀ (abs_pos.mpr (hT_ne t (hT_ne'.trans ht)))).mp h_rat2⟩
  let r₀ : ℝ := Real.exp ((2 * δ / 3) * d)
  have hr₀_gt1 : 1 < r₀ := Real.one_lt_exp_iff.mpr (by positivity)
  let C : ℝ := 8 * M₀ * (r₀ / (r₀ - 1))
  refine ⟨C, by have : 0 < r₀ - 1 := sub_pos.mpr hr₀_gt1; positivity, T, hT_gt1,
    fun t ht ↦ ⟨(h_props t ht).1, (h_props t ht).2.1⟩, fun t ht x hx ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans (hT_gt1.trans_le ht)
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog_t : U₀ ≤ Real.log t := by
    rw [← Real.log_exp U₀]; exact Real.log_le_log (Real.exp_pos U₀) (hT_exp.trans ht)
  let u : ℝ := Real.log t; let s : ℝ := Real.log x
  have h_rq_bd : ∀ y ≥ 0, |expRatio μ α⁻¹ u y * scaleRatio μ α ρ u y| ≤
      4 * Real.exp ((2 * δ / 3) * y) := fun y hy ↦ by
    have heu : T ≤ Real.exp u := by dsimp only [u]; rw [Real.exp_log ht_pos]; exact ht
    have heuy : T ≤ Real.exp (u + y) :=
      heu.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hy))
    have h_ey_ge1 : 1 ≤ Real.exp (u + y) / Real.exp u := by
      rw [Real.exp_add, mul_div_cancel_left₀ _ (Real.exp_pos u).ne']; exact Real.one_le_exp hy
    have h_div_eq : (Real.exp (u + y) / Real.exp u) ^ (δ / 3) = Real.exp ((δ / 3) * y) := by
      rw [Real.exp_add, mul_div_cancel_left₀ _ (Real.exp_pos u).ne',
        Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp, mul_comm y]
    have hr_le : |expRatio μ α⁻¹ u y| ≤ 2 * Real.exp ((δ / 3) * y) := by
      have hr_pos : 0 < expRatio μ α⁻¹ u y :=
        div_pos (mul_pos (Real.exp_pos _) (h_props _ heuy).1) (h_props _ heu).1
      rw [abs_of_pos hr_pos, show expRatio μ α⁻¹ u y = L_U (Real.exp (u + y)) / L_U (Real.exp u)
        from by
          dsimp only [expRatio, L_U]
          rw [Real.exp_add, Real.mul_rpow (Real.exp_pos u).le (Real.exp_pos y).le,
            Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp, mul_comm y (-α⁻¹)]
          field_simp [(Real.rpow_pos_of_pos (Real.exp_pos u) (-α⁻¹)).ne',
            (h_props _ heu).1.ne']]
      have hp := hLU_pot _ (hT_U.trans heu) _ (hT_U.trans heuy)
      rwa [Asymptotics.max_rpow_eq_of_one_le h_ey_ge1 (by positivity), h_div_eq] at hp
    have hq_le : |scaleRatio μ α ρ u y| ≤ 2 * Real.exp ((δ / 3) * y) := by
      have hw1 := hT_A.trans heu; have hw2 := hT_A.trans heuy
      have hq_eq : |scaleRatio μ α ρ u y| =
          Real.exp (ρ * y) * (L_A (Real.exp (u + y)) / L_A (Real.exp u)) := by
        dsimp only [scaleRatio, L_A]
        rw [abs_div, Real.exp_add, Real.mul_rpow (Real.exp_pos u).le (Real.exp_pos y).le,
          Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp, mul_comm y (-ρ)]
        field_simp [(Real.rpow_pos_of_pos (Real.exp_pos u) (-ρ)).ne', (hLA_pos _ hw1).ne']
        rw [Real.exp_neg, mul_assoc _ (Real.exp (ρ * y)),
          mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
      rw [hq_eq]
      have hp := hLA_pot _ hw1 _ hw2
      rw [Asymptotics.max_rpow_eq_of_one_le h_ey_ge1 (by positivity), h_div_eq] at hp
      nlinarith [div_nonneg (hLA_pos _ hw2).le (hLA_pos _ hw1).le,
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hρ hy)]
    rw [abs_mul]
    refine (mul_le_mul hr_le hq_le (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [show 2 * Real.exp ((δ / 3) * y) * (2 * Real.exp ((δ / 3) * y)) =
      4 * (Real.exp ((δ / 3) * y) * Real.exp ((δ / 3) * y)) by ring, ← Real.exp_add]
    congr 2; ring
  let N : ℕ := ⌊s / d⌋₊; let rem : ℝ := s - N * d
  have hNd_le : (N : ℝ) * d ≤ s :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hx) hd.le))
  have hrem_mem : rem ∈ Icc (0 : ℝ) d :=
    ⟨sub_nonneg.mpr hNd_le, by linarith [(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (s / d))]⟩
  have hj_ge : ∀ j : ℕ, T ≤ Real.exp (u + j * d) := fun j ↦
    (show T ≤ Real.exp u by dsimp only [u]; rw [Real.exp_log ht_pos]; exact ht).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)))
  have h_decomp := secondOrderExp_nat_mul_add (μ := μ) (α := α) (ρ := ρ) (u := u) (d := d)
    (rem := rem) N (fun j ↦ (h_props _ (hj_ge j)).1.ne') (fun j ↦ (h_props _ (hj_ge j)).2.2.1)
  rw [show (N : ℝ) * d + rem = s by dsimp only [rem]; ring] at h_decomp
  have h_term_bd : ∀ j : ℕ, ∀ z ∈ Icc (0 : ℝ) d,
      |expRatio μ α⁻¹ u (j * d) * scaleRatio μ α ρ u (j * d) *
        secondOrderExp μ α ρ (u + j * d) z| ≤ 4 * M₀ * r₀ ^ j := fun j z hz ↦ by
    have hj_nn : 0 ≤ (j : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd.le
    have h1 := h_rq_bd (j * d) hj_nn
    rw [show Real.exp ((2 * δ / 3) * (j * d)) = r₀ ^ j by
      dsimp only [r₀]; rw [← Real.exp_nat_mul]; congr 1; ring] at h1
    rw [abs_mul]
    exact (mul_le_mul h1 (hH_bd (u + j * d) (hlog_t.trans (le_add_of_nonneg_right hj_nn)) z hz)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hH_le : |secondOrderExp μ α ρ u s| ≤ 4 * M₀ * (r₀ / (r₀ - 1)) * x ^ δ := by
    have h_sum_le : |secondOrderExp μ α ρ u s| ≤
        4 * M₀ * ∑ j ∈ Finset.range (N + 1), r₀ ^ j := by
      rw [h_decomp]
      refine (abs_add_le _ _).trans ((add_le_add (Finset.abs_sum_le_sum_abs _ _)
        (h_term_bd N rem hrem_mem)).trans ?_)
      refine (add_le_add (Finset.sum_le_sum fun j _ ↦ h_term_bd j d ⟨hd.le, le_rfl⟩)
        le_rfl).trans_eq ?_
      rw [Finset.sum_range_succ, mul_add (4 * M₀), Finset.mul_sum]
    have h_geom : ∑ j ∈ Finset.range (N + 1), r₀ ^ j ≤ (r₀ / (r₀ - 1)) * r₀ ^ N := by
      rw [geom_sum_eq hr₀_gt1.ne', pow_succ', ← mul_div_right_comm]
      exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_pos.mpr hr₀_gt1).le
    have hr₀_N_le : r₀ ^ N ≤ x ^ δ := by
      calc r₀ ^ N = Real.exp ((2 * δ / 3) * (N * d)) := by
            dsimp only [r₀]; rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp ((2 * δ / 3) * s) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hNd_le (by positivity))
        _ = x ^ (2 * δ / 3) := by dsimp only [s]; rw [Real.rpow_def_of_pos hx_pos, mul_comm]
        _ ≤ x ^ δ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    exact h_sum_le.trans ((mul_le_mul_of_nonneg_left (h_geom.trans
      (mul_le_mul_of_nonneg_left hr₀_N_le (div_pos (by positivity) (sub_pos.mpr hr₀_gt1)).le))
        (by positivity)).trans_eq (by ring))
  have h_diff_eq : tailQuantile μ (t * x) / tailQuantile μ t - x ^ α⁻¹ =
      x ^ α⁻¹ * approxScale μ α ρ t * secondOrderExp μ α ρ u s := by
    dsimp only [secondOrderExp, expRatio, u, s]
    rw [Real.exp_add, Real.exp_log ht_pos, Real.exp_log hx_pos, Real.rpow_def_of_pos hx_pos]
    field_simp [(h_props t ht).2.2.1]
    rw [mul_sub, mul_one, mul_div_assoc', mul_comm (tailQuantile μ (t * x)), ← mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [h_diff_eq, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h_props t ht).2.2.2
    (Real.rpow_nonneg hx_pos.le _)) hH_le (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show x ^ α⁻¹ * (2 * |A t|) * (4 * M₀ * (r₀ / (r₀ - 1)) * x ^ δ) =
    C * |A t| * (x ^ α⁻¹ * x ^ δ) by dsimp only [C]; ring, ← Real.rpow_add hx_pos]

/-- Karamata's uniform convergence theorem for a regularly varying tail quantile function:
`tailQuantile μ (x * t) / tailQuantile μ t → x ^ α⁻¹` uniformly on `[a, b] ⊂ (0, ∞)`. -/
theorem HasRegularlyVaryingTailQuantile.tendstoUniformlyOn_div
    {μ : Measure ℝ} {α : ℝ} (hrv : HasRegularlyVaryingTailQuantile μ α)
    {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun t x ↦ tailQuantile μ (x * t) / tailQuantile μ t)
      (fun x ↦ x ^ α⁻¹) atTop (Icc a b) :=
  (hasRegularlyVaryingTailQuantile_iff.mp hrv).2.tendstoUniformlyOn_div
    (measurable_tailQuantile μ) ha

end Papers.arxiv_2410_22703
