module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Baiocchi, Asmad Razzaque,
   "Asymptotic analysis of sum-rate under SIC", arXiv:2405.12937 (v2),
   https://arxiv.org/abs/2405.12937. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12937.MomentsAsymptotics
public import Papers.arxiv_2405_12937.Generalization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Decoding Thresholds, Root Continuity, and Exponential Specialization for SIC Sum-Rate

This module formalizes the asymptotic SIC decoding thresholds, smallest-positive-root
characterization, continuity-versus-jump criterion across the bimodal regime, and exact agreement
with the generalized fading threshold under unit-rate exponential fading from Andrea Baiocchi and
Asmad Razzaque, *"Asymptotic analysis of sum-rate under SIC"* (`arXiv:2405.12937v2`), under
standard Lean axioms.

## Main declarations

- Decoding thresholds and asymptotic sum-rate formulas:
  `sicThreshold`, `sicThreshold_def`, `sicStrictThreshold`, `sicStrictThreshold_def`,
  `IsTangentLocalMin`, `isTangentLocalMin_def`, `isTangentLocalMin_iff`,
  `asymptoticSumRateSIC`, `asymptoticSumRateSIC_def`,
  `generalAsymptoticSumRate`, `generalAsymptoticSumRate_def`.
- Reformulation via `gFun`:
  `le_fFun_iff_le_gFun`, `sicThreshold_eq_sSup_gFun`.
- Root existence, interval bounds, root evaluations, least positive root, and tangency split:
  `exists_mem_Ioo_fFun_eq`, `sicStrictThreshold_le_sicThreshold`,
  `sicStrictThreshold_mem_Ioo`, `sicThreshold_mem_Ioo`,
  `lt_fFun_of_lt_sicStrictThreshold`, `le_fFun_of_le_sicThreshold`,
  `fFun_sicStrictThreshold`, `fFun_sicThreshold`, `isLeast_sicStrictThreshold`,
  `exists_mem_Ioo_fFun_lt_of_sicThreshold_lt`, `exists_mem_Ioc_fFun_lt_of_sicThreshold_lt`,
  `sicStrictThreshold_lt_exp_neg_one_lt_sicThreshold`, `sicStrictThreshold_eq_sicThreshold_iff`.
- Continuity versus jump discontinuity of the smallest positive root:
  `continuousOn_sicStrictThreshold_beta_iff`, `continuousOn_sicStrictThreshold_alpha_iff`,
  `outageConst_one_tenth_jump_threshold_bounds`.
- Consistency with generalized fading threshold on `expMeasure 1`:
  `generalXStar_expMeasure_eq_sicThreshold`, `generalAsymptoticSumRate_expMeasure_eq`.

## Source correspondence

- `paper_v2.tex` (`arXiv:2405.12937v2`):
  - Section IV (critical-point discussion following Eq. (22)): root continuity and jump-threshold
    condition $3 - e / (1 - \xi) \le c$, including numerical evaluation at $\varepsilon = 0.1$.
  - Section IV (Theorem 3, Eq. (23), Footnote 4 on the `gFun` equivalence, and Eq. (26)):
    weak-inequality decoding threshold $\zeta$ and asymptotic SIC sum-rate
    $U_\infty = \zeta / (\alpha \log 2)$.
  - Appendix F (Proof of Theorem 3): root existence in $(0, 1)$.
  - Section V (Generalization, Eqs. (48)–(50) and subsequent bounds): exponential specialization of
    the generalized fading threshold $x^* = G(y^*)$ and asymptotic sum-rate.

## Formalization notes

The critical-tangency discrepancy for Theorem 3 is proved in `SumRateAsymptotics.lean` using
`IsTangentLocalMin` and `sicStrictThreshold_eq_sicThreshold_iff`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2405_12937

/-! ### 1. Decoding Thresholds and Asymptotic Sum-Rate Definitions -/

section Definitions

/-- Weak-inequality asymptotic SIC decoding fraction threshold $\zeta(\alpha, \xi, c)$ given by
$\sup \{x \in (0, 1] \mid \forall z \in (0, x),\, c \le f_{\alpha,\xi}(z)\}$. -/
def sicThreshold (α ξ c : ℝ) : ℝ :=
  sSup {x ∈ Set.Ioc (0 : ℝ) 1 | ∀ z ∈ Set.Ioo 0 x, c ≤ fFun α ξ z}

/-- Definitional expansion of `sicThreshold`. -/
theorem sicThreshold_def (α ξ c : ℝ) :
    sicThreshold α ξ c =
      sSup {x ∈ Set.Ioc (0 : ℝ) 1 | ∀ z ∈ Set.Ioo 0 x, c ≤ fFun α ξ z} := by rfl

/-- Strict-inequality asymptotic SIC decoding threshold
$\sup \{x \in (0, 1] \mid \forall z \in (0, x),\, c < f_{\alpha,\xi}(z)\}$, coinciding with the
smallest positive root of $f_{\alpha,\xi}(x) = c$ on $(0, 1]$. -/
def sicStrictThreshold (α ξ c : ℝ) : ℝ :=
  sSup {x ∈ Set.Ioc (0 : ℝ) 1 | ∀ z ∈ Set.Ioo 0 x, c < fFun α ξ z}

/-- Definitional expansion of `sicStrictThreshold`. -/
theorem sicStrictThreshold_def (α ξ c : ℝ) :
    sicStrictThreshold α ξ c =
      sSup {x ∈ Set.Ioc (0 : ℝ) 1 | ∀ z ∈ Set.Ioo 0 x, c < fFun α ξ z} := by rfl

/-- Critical tangency predicate stating that $f_{\alpha,\xi}$ lies in the bimodal regime
$0 < \alpha / (1 - \xi) < e^{-1}$ and its interior local minimum at $x_1(\alpha / (1 - \xi))$
equals the outage threshold $c$. -/
def IsTangentLocalMin (α ξ c : ℝ) : Prop :=
  α / (1 - ξ) ∈ Set.Ioo 0 (Real.exp (-1)) ∧ fFun α ξ (critX1 (α / (1 - ξ))) = c

/-- Definitional expansion of `IsTangentLocalMin`. -/
theorem isTangentLocalMin_def (α ξ c : ℝ) :
    IsTangentLocalMin α ξ c =
      (α / (1 - ξ) ∈ Set.Ioo 0 (Real.exp (-1)) ∧ fFun α ξ (critX1 (α / (1 - ξ))) = c) := by rfl

/-- Logical characterization of `IsTangentLocalMin`. -/
@[simp, grind =]
theorem isTangentLocalMin_iff {α ξ c : ℝ} :
    IsTangentLocalMin α ξ c ↔
      α / (1 - ξ) ∈ Set.Ioo 0 (Real.exp (-1)) ∧ fFun α ξ (critX1 (α / (1 - ξ))) = c := by rfl

/-- Asymptotic SIC sum-rate $U_\infty(\alpha, \xi, c) = \zeta(\alpha, \xi, c) / (\alpha \log 2)$
in bits/s/Hz under target SNIR scaling $\gamma_n = 1 / (\alpha n)$. -/
def asymptoticSumRateSIC (α ξ c : ℝ) : ℝ := sicThreshold α ξ c / (α * Real.log 2)

/-- Definitional expansion of `asymptoticSumRateSIC`. -/
theorem asymptoticSumRateSIC_def (α ξ c : ℝ) :
    asymptoticSumRateSIC α ξ c = sicThreshold α ξ c / (α * Real.log 2) := by rfl

/-- Asymptotic SIC sum-rate $x^*(\mu, \alpha, \varepsilon) / (\alpha \log 2)$ for a general
fading power law $\mu$ at single-user outage probability $\varepsilon$. -/
def generalAsymptoticSumRate (μ : Measure ℝ) (α ε : ℝ) : ℝ :=
  generalXStar μ α ε / (α * Real.log 2)

/-- Definitional expansion of `generalAsymptoticSumRate`. -/
theorem generalAsymptoticSumRate_def (μ : Measure ℝ) (α ε : ℝ) :
    generalAsymptoticSumRate μ α ε = generalXStar μ α ε / (α * Real.log 2) := by rfl

end Definitions

/-! ### 2. Reformulation via `gFun` -/

section GFunReformulation

/-- Equivalence $c \le f_{\alpha,\xi}(z) \iff c + 1 / \alpha \le g_{\alpha/(1-\xi)}(z)$ for
$\alpha \ne 0$ and $\xi \ne 1$. -/
theorem le_fFun_iff_le_gFun {α ξ c z : ℝ} (hα : α ≠ 0) (hξ : ξ ≠ 1) :
    c ≤ fFun α ξ z ↔ c + 1 / α ≤ gFun (α / (1 - ξ)) z := by
  rw [fFun_eq_neg_inv_add_gFun hα hξ]; constructor <;> intro h <;> linarith

/-- Representation of `sicThreshold` in terms of the one-parameter auxiliary curve
$g_{\alpha/(1-\xi)}(z) \ge c + 1 / \alpha$. -/
theorem sicThreshold_eq_sSup_gFun {α ξ c : ℝ} (hα : α ≠ 0) (hξ : ξ ≠ 1) :
    sicThreshold α ξ c =
      sSup {x ∈ Set.Ioc (0 : ℝ) 1 | ∀ z ∈ Set.Ioo 0 x, c + 1 / α ≤ gFun (α / (1 - ξ)) z} := by
  rw [sicThreshold_def]; congr 1; ext x; simp only [Set.mem_ofPred_eq, le_fFun_iff_le_gFun hα hξ]

end GFunReformulation

/-! ### 3. Root Existence, Bounds, Evaluations, and Smallest-Positive-Root Characterization -/

section RootCharacterization

private lemma exists_delta_Ioo_lt_fFun {α ξ : ℝ} (hα : 0 < α) (c : ℝ) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, c < fFun α ξ δ ∧ ∀ z ∈ Set.Ioo 0 δ, c < fFun α ξ z := by
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), c < fFun α ξ z :=
    (tendsto_fFun_nhdsGT_zero hα).eventually (eventually_gt_atTop c)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hmem : ∀ z, 0 < z → z ≤ δ → z ∈ Metric.ball (0 : ℝ) r ∩ Set.Ioi 0 := fun z hz0 hzd ↦
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz0]; exact hzd.trans_lt hδ_lt_r,
      hz0⟩
  exact ⟨δ, ⟨hδ_pos, (min_le_right _ _).trans_lt (by norm_num)⟩, hr (hmem δ hδ_pos le_rfl),
    fun z hz ↦ hr (hmem z hz.1 hz.2.le)⟩

private lemma exists_left_Ioo_fFun_lt {α ξ c x : ℝ} (hx : 0 < x) (hlt : fFun α ξ x < c) :
    ∃ w ∈ Set.Ioo 0 x, fFun α ξ w < c := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    ((continuousAt_fFun hx).eventually (gt_mem_nhds hlt))
  let w : ℝ := x - min (r / 2) (x / 2)
  have hwx : w < x := sub_lt_self x (lt_min (half_pos hr_pos) (half_pos hx))
  refine ⟨w, ⟨by dsimp [w]; linarith [min_le_right (r / 2) (x / 2)], hwx⟩, hr ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hwx), neg_sub]
  dsimp [w]; linarith [min_le_left (r / 2) (x / 2), half_lt_self hr_pos]

private lemma exists_right_Ioc_lt_fFun {α ξ c s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hgt : c < fFun α ξ s) :
    ∃ u ∈ Set.Ioc s 1, ∀ z ∈ Set.Ico s u, c < fFun α ξ z := by
  have hev := (continuousAt_fFun hs.1).eventually (lt_mem_nhds hgt)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  let u : ℝ := s + min (r / 2) ((1 - s) / 2)
  have hsu : s < u :=
    lt_add_of_pos_right s (lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hs.2)))
  refine ⟨u, ⟨hsu, by dsimp [u]; linarith [hs.2, min_le_right (r / 2) ((1 - s) / 2)]⟩,
    fun z hz ↦ hr ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
  have hzu : z < u := hz.2
  dsimp [u] at hzu
  linarith [min_le_left (r / 2) ((1 - s) / 2), half_lt_self hr_pos]

private lemma fFun_one_lt_pos {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) :
    fFun α ξ 1 < c := by
  rw [fFun_one, neg_div]; linarith [div_nonneg hξ.1 hα.le]

/-- For $\alpha > 0$, $\xi \in [0, 1)$, and $c > 0$, the equation $f_{\alpha,\xi}(x) = c$ admits
at least one solution $x \in (0, 1)$. -/
theorem exists_mem_Ioo_fFun_eq {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, fFun α ξ x = c := by
  obtain ⟨δ, hδ_mem, hδ_gt, _⟩ := exists_delta_Ioo_lt_fFun hα c
  have h1_lt : fFun α ξ 1 < c := fFun_one_lt_pos hα hξ hc
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc' hδ_mem.2.le
    ((continuousOn_fFun α ξ).mono fun y hy ↦ hδ_mem.1.trans_le hy.1) ⟨h1_lt.le, hδ_gt.le⟩
  exact ⟨x, ⟨hδ_mem.1.trans_le hx_mem.1,
    lt_of_le_of_ne hx_mem.2 fun h1 ↦ h1_lt.ne (h1 ▸ hfx)⟩, hfx⟩

/-- The strict-inequality threshold never exceeds the weak-inequality threshold:
`sicStrictThreshold α ξ c ≤ sicThreshold α ξ c` for $\alpha > 0$. -/
theorem sicStrictThreshold_le_sicThreshold {α ξ c : ℝ} (hα : 0 < α) :
    sicStrictThreshold α ξ c ≤ sicThreshold α ξ c := by
  obtain ⟨δ, hδ_mem, _, hδ_all⟩ := exists_delta_Ioo_lt_fFun hα c
  exact csSup_le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ ⟨δ, ⟨hδ_mem.1, hδ_mem.2.le⟩, hδ_all⟩
    fun x hx ↦ ⟨hx.1, fun z hz ↦ (hx.2 z hz).le⟩

/-- The weak-inequality decoding threshold `sicThreshold α ξ c` lies strictly in $(0, 1)$ for
$\alpha > 0$, $\xi \in [0, 1)$, and $c > 0$. -/
theorem sicThreshold_mem_Ioo {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) :
    sicThreshold α ξ c ∈ Set.Ioo (0 : ℝ) 1 := by
  let S : Set ℝ := {x ∈ Set.Ioc (0 : ℝ) 1 | ∀ z ∈ Set.Ioo 0 x, c ≤ fFun α ξ z}
  obtain ⟨δ, hδ_mem, _, hδ_all⟩ := exists_delta_Ioo_lt_fFun hα c
  have hδ_S : δ ∈ S := ⟨⟨hδ_mem.1, hδ_mem.2.le⟩, fun z hz ↦ (hδ_all z hz).le⟩
  obtain ⟨y₀, hy₀_mem, hfy₀⟩ := exists_left_Ioo_fFun_lt one_pos (fFun_one_lt_pos hα hξ hc)
  have hub : ∀ x ∈ S, x ≤ y₀ := fun x hx ↦
    le_of_not_gt fun hgt ↦ not_le_of_gt hfy₀ (hx.2 y₀ ⟨hy₀_mem.1, hgt⟩)
  exact ⟨hδ_mem.1.trans_le (le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ hδ_S),
    (csSup_le ⟨δ, hδ_S⟩ hub).trans_lt hy₀_mem.2⟩

/-- The strict-inequality decoding threshold `sicStrictThreshold α ξ c` lies strictly in $(0, 1)$
for $\alpha > 0$, $\xi \in [0, 1)$, and $c > 0$. -/
theorem sicStrictThreshold_mem_Ioo {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) :
    sicStrictThreshold α ξ c ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨δ, hδ_mem, _, hδ_all⟩ := exists_delta_Ioo_lt_fFun hα c
  exact ⟨hδ_mem.1.trans_le (le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ ⟨⟨hδ_mem.1, hδ_mem.2.le⟩, hδ_all⟩),
    (sicStrictThreshold_le_sicThreshold hα).trans_lt (sicThreshold_mem_Ioo hα hξ hc).2⟩

/-- Every normalized index $z \in (0, \mathrm{sicStrictThreshold}(\alpha, \xi, c))$ satisfies the
strict inequality $c < f_{\alpha,\xi}(z)$. -/
theorem lt_fFun_of_lt_sicStrictThreshold {α ξ c z : ℝ} (hα : 0 < α)
    (hz : z ∈ Set.Ioo 0 (sicStrictThreshold α ξ c)) : c < fFun α ξ z := by
  let S : Set ℝ := {x ∈ Set.Ioc (0 : ℝ) 1 | ∀ w ∈ Set.Ioo 0 x, c < fFun α ξ w}
  obtain ⟨δ, hδ_mem, _, hδ_all⟩ := exists_delta_Ioo_lt_fFun hα c
  obtain ⟨x, hx, hzx⟩ := (lt_csSup_iff (s := S) ⟨1, fun y hy ↦ hy.1.2⟩
    ⟨δ, ⟨hδ_mem.1, hδ_mem.2.le⟩, hδ_all⟩).mp (hz.2 : z < sSup S)
  exact hx.2 z ⟨hz.1, hzx⟩

/-- Every normalized index $z \in (0, \mathrm{sicThreshold}(\alpha, \xi, c)]$ satisfies the weak
inequality $c \le f_{\alpha,\xi}(z)$. -/
theorem le_fFun_of_le_sicThreshold {α ξ c z : ℝ} (hα : 0 < α)
    (hz : z ∈ Set.Ioc 0 (sicThreshold α ξ c)) : c ≤ fFun α ξ z := by
  let S : Set ℝ := {x ∈ Set.Ioc (0 : ℝ) 1 | ∀ w ∈ Set.Ioo 0 x, c ≤ fFun α ξ w}
  obtain ⟨δ, hδ_mem, _, hδ_all⟩ := exists_delta_Ioo_lt_fFun hα c
  have hlt_case : ∀ w ∈ Set.Ioo 0 (sicThreshold α ξ c), c ≤ fFun α ξ w := fun w hw ↦ by
    obtain ⟨x, hx, hwx⟩ := (lt_csSup_iff (s := S) ⟨1, fun y hy ↦ hy.1.2⟩
      ⟨δ, ⟨hδ_mem.1, hδ_mem.2.le⟩, fun u hu ↦ (hδ_all u hu).le⟩).mp (hw.2 : w < sSup S)
    exact hx.2 w ⟨hw.1, hwx⟩
  rcases hz.2.eq_or_lt with heq | hlt
  · by_contra hnot
    obtain ⟨w, hw_mem, hfw⟩ := exists_left_Ioo_fFun_lt hz.1 (not_le.mp hnot)
    exact not_le_of_gt hfw (hlt_case w ⟨hw_mem.1, heq ▸ hw_mem.2⟩)
  · exact hlt_case z ⟨hz.1, hlt⟩

/-- For every $u \in (\mathrm{sicThreshold}(\alpha, \xi, c), 1]$, there exists
$x \in (\mathrm{sicThreshold}(\alpha, \xi, c), u)$ where $f_{\alpha,\xi}(x) < c$. -/
theorem exists_mem_Ioo_fFun_lt_of_sicThreshold_lt {α ξ c u : ℝ} (hα : 0 < α)
    (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) (hu : u ∈ Set.Ioc (sicThreshold α ξ c) 1) :
    ∃ x ∈ Set.Ioo (sicThreshold α ξ c) u, fFun α ξ x < c := by
  by_contra! hge
  have hs := sicThreshold_mem_Ioo hα hξ hc
  have hu_mem : u ∈ {x ∈ Set.Ioc (0 : ℝ) 1 | ∀ z ∈ Set.Ioo 0 x, c ≤ fFun α ξ z} :=
    ⟨⟨hs.1.trans hu.1, hu.2⟩, fun z hz ↦ (le_or_gt z (sicThreshold α ξ c)).elim
      (fun hle ↦ le_fFun_of_le_sicThreshold hα ⟨hz.1, hle⟩) (fun hgt ↦ hge z ⟨hgt, hz.2⟩)⟩
  exact not_le_of_gt hu.1 (le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ hu_mem)

/-- Weak-interval corollary: for every $u \in (\mathrm{sicThreshold}(\alpha, \xi, c), 1]$, there
exists $x \in (\mathrm{sicThreshold}(\alpha, \xi, c), u]$ where $f_{\alpha,\xi}(x) < c$. -/
theorem exists_mem_Ioc_fFun_lt_of_sicThreshold_lt {α ξ c u : ℝ} (hα : 0 < α)
    (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) (hu : u ∈ Set.Ioc (sicThreshold α ξ c) 1) :
    ∃ x ∈ Set.Ioc (sicThreshold α ξ c) u, fFun α ξ x < c := by
  obtain ⟨x, hx, hlt⟩ := exists_mem_Ioo_fFun_lt_of_sicThreshold_lt hα hξ hc hu
  exact ⟨x, ⟨hx.1, hx.2.le⟩, hlt⟩

/-- `sicStrictThreshold α ξ c` is a root of $f_{\alpha,\xi}(x) = c$. -/
theorem fFun_sicStrictThreshold {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) :
    fFun α ξ (sicStrictThreshold α ξ c) = c := by
  have hs := sicStrictThreshold_mem_Ioo hα hξ hc
  set s := sicStrictThreshold α ξ c
  refine le_antisymm ?_ ?_
  · by_contra hnot
    obtain ⟨u, hu_mem, hu_gt⟩ := exists_right_Ioc_lt_fFun hs (not_le.mp hnot)
    have hu_S : u ∈ {x ∈ Set.Ioc (0 : ℝ) 1 | ∀ z ∈ Set.Ioo 0 x, c < fFun α ξ z} :=
      ⟨⟨hs.1.trans hu_mem.1, hu_mem.2⟩, fun z hz ↦ (lt_or_ge z s).elim
        (fun hzs ↦ lt_fFun_of_lt_sicStrictThreshold hα ⟨hz.1, hzs⟩)
        (fun hsz ↦ hu_gt z ⟨hsz, hz.2⟩)⟩
    exact not_le_of_gt hu_mem.1 (le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ hu_S)
  · by_contra hnot
    obtain ⟨w, hw_mem, hfw⟩ := exists_left_Ioo_fFun_lt hs.1 (not_le.mp hnot)
    exact (lt_fFun_of_lt_sicStrictThreshold hα hw_mem).not_gt hfw

/-- `sicThreshold α ξ c` is a root of $f_{\alpha,\xi}(x) = c$. -/
theorem fFun_sicThreshold {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) :
    fFun α ξ (sicThreshold α ξ c) = c := by
  have hs := sicThreshold_mem_Ioo hα hξ hc
  refine le_antisymm ?_ (le_fFun_of_le_sicThreshold hα ⟨hs.1, le_rfl⟩)
  by_contra hnot
  obtain ⟨u, hu_mem, hu_gt⟩ := exists_right_Ioc_lt_fFun hs (not_le.mp hnot)
  obtain ⟨x, hx, hfx⟩ := exists_mem_Ioo_fFun_lt_of_sicThreshold_lt hα hξ hc hu_mem
  exact hfx.not_gt (hu_gt x ⟨hx.1.le, hx.2⟩)

/-- `sicStrictThreshold α ξ c` is the least positive root of $f_{\alpha,\xi}(x) = c$ on $(0, 1]$. -/
theorem isLeast_sicStrictThreshold {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) :
    IsLeast {x ∈ Set.Ioc (0 : ℝ) 1 | fFun α ξ x = c} (sicStrictThreshold α ξ c) := by
  have hs := sicStrictThreshold_mem_Ioo hα hξ hc
  refine ⟨⟨⟨hs.1, hs.2.le⟩, fFun_sicStrictThreshold hα hξ hc⟩, fun x hx ↦ ?_⟩
  exact le_of_not_gt fun hlt ↦ (lt_fFun_of_lt_sicStrictThreshold hα ⟨hx.1.1, hlt⟩).ne' hx.2

/-- At a critical tangency (`IsTangentLocalMin α ξ c`), the smallest positive root equals the
local minimum point $x_1(\alpha / (1 - \xi)) < e^{-1}$ while the weak-inequality threshold jumps
strictly past the local maximum point $x_2(\alpha / (1 - \xi)) > e^{-1}$. -/
theorem sicStrictThreshold_lt_exp_neg_one_lt_sicThreshold {α ξ c : ℝ} (hα : 0 < α)
    (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) (htan : IsTangentLocalMin α ξ c) :
    sicStrictThreshold α ξ c = critX1 (α / (1 - ξ)) ∧
      critX2 (α / (1 - ξ)) < sicThreshold α ξ c := by
  obtain ⟨hβ, hmin_eq⟩ := isTangentLocalMin_iff.mp htan
  set β := α / (1 - ξ)
  have hx1 := critX1_mem_Ioo hβ; have hx2 := critX2_mem_Ioo hβ
  have he1_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hanti1 := strictAntiOn_fFun_Ioc_critX1 hα hξ.2 hβ.2
  have hmono := strictMonoOn_fFun_Icc_critX1_critX2 hα hξ.2 hβ.2
  constructor
  · refine le_antisymm ((isLeast_sicStrictThreshold hα hξ hc).2
        ⟨⟨hx1.1, hx1.2.le.trans he1_lt_one.le⟩, hmin_eq⟩) ?_
    refine le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ ⟨⟨hx1.1, hx1.2.le.trans he1_lt_one.le⟩, fun z hz ↦ ?_⟩
    rw [← hmin_eq]; exact hanti1 ⟨hz.1, hz.2.le⟩ ⟨hx1.1, le_rfl⟩ hz.2
  · have hx1_lt_x2 : critX1 β < critX2 β := hx1.2.trans hx2.1
    have hx2_mem : critX2 β ∈ {x ∈ Set.Ioc (0 : ℝ) 1 | ∀ z ∈ Set.Ioo 0 x, c ≤ fFun α ξ z} := by
      refine ⟨⟨(Real.exp_pos (-1)).trans hx2.1, hx2.2.le⟩, fun z hz ↦ ?_⟩
      rw [← hmin_eq]
      exact (le_or_gt z (critX1 β)).elim
        (fun hle ↦ hanti1.antitoneOn ⟨hz.1, hle⟩ ⟨hx1.1, le_rfl⟩ hle)
        (fun hgt ↦ (hmono ⟨le_rfl, hx1_lt_x2.le⟩ ⟨hgt.le, hz.2.le⟩ hgt).le)
    refine lt_of_le_of_ne (le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ hx2_mem) fun heq ↦ ?_
    have hfx2_gt : c < fFun α ξ (critX2 β) := by
      rw [← hmin_eq]; exact hmono ⟨le_rfl, hx1_lt_x2.le⟩ ⟨hx1_lt_x2.le, le_rfl⟩ hx1_lt_x2
    rw [heq, fFun_sicThreshold hα hξ hc] at hfx2_gt; exact lt_irrefl c hfx2_gt

/-- Necessary and sufficient condition for the strict-inequality and weak-inequality decoding
thresholds to coincide: `sicStrictThreshold α ξ c = sicThreshold α ξ c` if and only if
`¬ IsTangentLocalMin α ξ c`. -/
theorem sicStrictThreshold_eq_sicThreshold_iff {α ξ c : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Ico 0 1)
    (hc : 0 < c) :
    sicStrictThreshold α ξ c = sicThreshold α ξ c ↔ ¬ IsTangentLocalMin α ξ c := by
  constructor
  · intro heq htan
    obtain ⟨hs1, hs2⟩ := sicStrictThreshold_lt_exp_neg_one_lt_sicThreshold hα hξ hc htan
    linarith [(critX1_mem_Ioo htan.1).2, (critX2_mem_Ioo htan.1).1]
  · intro hnot_tan
    refine le_antisymm (sicStrictThreshold_le_sicThreshold hα) ?_
    by_contra hlt
    set s₁ := sicStrictThreshold α ξ c; set s₂ := sicThreshold α ξ c
    replace hlt : s₁ < s₂ := not_le.mp hlt
    have hs₁ := sicStrictThreshold_mem_Ioo hα hξ hc; have hs₂ := sicThreshold_mem_Ioo hα hξ hc
    have hfs₁ := fFun_sicStrictThreshold hα hξ hc; have hfs₂ := fFun_sicThreshold hα hξ hc
    set β := α / (1 - ξ)
    rcases le_or_gt (Real.exp (-1)) β with hβ_ge | hβ_lt
    · linarith [strictAntiOn_fFun_of_exp_neg_one_le hα hξ.2 hβ_ge ⟨hs₁.1, hs₁.2.le⟩
        ⟨hs₂.1, hs₂.2.le⟩ hlt]
    · have hβ_mem : β ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨div_pos hα (sub_pos.mpr hξ.2), hβ_lt⟩
      have hx1 := critX1_mem_Ioo hβ_mem; have hx2 := critX2_mem_Ioo hβ_mem
      rcases lt_trichotomy s₁ (critX1 β) with hs₁_lt | hs₁_eq | hs₁_gt
      · let w : ℝ := min s₂ (critX1 β)
        have hs₁_lt_w : s₁ < w := lt_min hlt hs₁_lt
        have hfw_lt := strictAntiOn_fFun_Ioc_critX1 hα hξ.2 hβ_lt ⟨hs₁.1, hs₁_lt.le⟩
          ⟨hs₁.1.trans hs₁_lt_w, min_le_right _ _⟩ hs₁_lt_w
        linarith [le_fFun_of_le_sicThreshold hα ⟨hs₁.1.trans hs₁_lt_w, min_le_left _ _⟩]
      · exact hnot_tan ⟨hβ_mem, hs₁_eq ▸ hfs₁⟩
      · rcases le_or_gt s₁ (critX2 β) with hs₁_le_x2 | hs₁_gt_x2
        · have hfx1_gt := lt_fFun_of_lt_sicStrictThreshold hα ⟨hx1.1, hs₁_gt⟩
          linarith [strictMonoOn_fFun_Icc_critX1_critX2 hα hξ.2 hβ_lt
            ⟨le_rfl, (hx1.2.trans hx2.1).le⟩ ⟨hs₁_gt.le, hs₁_le_x2⟩ hs₁_gt]
        · linarith [strictAntiOn_fFun_Icc_critX2_one hα hξ.2 hβ_lt ⟨hs₁_gt_x2.le, hs₁.2.le⟩
            ⟨(hs₁_gt_x2.trans hlt).le, hs₂.2.le⟩ hlt]

end RootCharacterization

/-! ### 4. Continuity Versus Jump Discontinuity of the Smallest Positive Root -/

section ContinuityCriterion

private lemma continuousAt_fFun_scaled_beta {ξ β₀ : ℝ} (hξ : ξ < 1) (x : ℝ) (hβ₀ : 0 < β₀) :
    ContinuousAt (fun β ↦ fFun ((1 - ξ) * β) ξ x) β₀ := by
  have hden : (1 - ξ) * β₀ ≠ 0 := mul_ne_zero (sub_pos.mpr hξ).ne' hβ₀.ne'
  simp only [fFun_def]; fun_prop (disch := assumption)

private lemma sicStrictThreshold_lt_critX1_of_le {ξ c β : ℝ} (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c)
    (hle : 3 - Real.exp 1 / (1 - ξ) ≤ c) (hβ : β ∈ Set.Ioo 0 (Real.exp (-1))) :
    sicStrictThreshold ((1 - ξ) * β) ξ c < critX1 β := by
  have hα : 0 < (1 - ξ) * β := mul_pos (sub_pos.mpr hξ.2) hβ.1
  have hmin_lt := fFun_critX1_lt_of_le hξ.1 hξ.2 hle β hβ
  by_contra hge
  rcases (not_lt.mp hge).eq_or_lt with heq | hlt
  · rw [heq, fFun_sicStrictThreshold hα hξ hc] at hmin_lt; exact lt_irrefl c hmin_lt
  · exact hmin_lt.not_gt (lt_fFun_of_lt_sicStrictThreshold hα ⟨(critX1_mem_Ioo hβ).1, hlt⟩)

private lemma continuousAt_sicStrictThreshold_beta_of_le {ξ c β₀ : ℝ} (hξ : ξ ∈ Set.Ico 0 1)
    (hc : 0 < c) (hle : 3 - Real.exp 1 / (1 - ξ) ≤ c) (hβ₀ : 0 < β₀) :
    ContinuousAt (fun β ↦ sicStrictThreshold ((1 - ξ) * β) ξ c) β₀ := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2
  have hα₀ : 0 < (1 - ξ) * β₀ := mul_pos h1ξ hβ₀
  have hdiv : ∀ β : ℝ, ((1 - ξ) * β) / (1 - ξ) = β := fun β ↦ mul_div_cancel_left₀ β h1ξ.ne'
  have hx₀ := sicStrictThreshold_mem_Ioo hα₀ hξ hc
  have hfx₀ := fFun_sicStrictThreshold hα₀ hξ hc
  set r : ℝ → ℝ := fun β ↦ sicStrictThreshold ((1 - ξ) * β) ξ c
  set x₀ : ℝ := r β₀
  refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · let a : ℝ := (max l 0 + x₀) / 2
    have ha_pos : 0 < a := by dsimp [a]; linarith [le_max_right l 0, hx₀.1]
    have ha_lt_x₀ : a < x₀ := by dsimp [a]; linarith [max_lt hl hx₀.1]
    have hl_lt_a : l < a := by dsimp [a]; linarith [le_max_left l 0]
    have hev_anti : ∀ᶠ β in 𝓝 β₀,
        0 < β ∧ StrictAntiOn (fFun ((1 - ξ) * β) ξ) (Set.Ioc 0 a) := by
      rcases lt_trichotomy β₀ (Real.exp (-1)) with hlt_e | rfl | hgt_e
      · have hβ₀_mem : β₀ ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨hβ₀, hlt_e⟩
        have ha_lt_x1 : a < critX1 β₀ :=
          ha_lt_x₀.trans (sicStrictThreshold_lt_critX1_of_le hξ hc hle hβ₀_mem)
        have hcont_x1 := continuousOn_critX1.continuousAt (isOpen_Ioo.mem_nhds hβ₀_mem)
        filter_upwards [isOpen_Ioo.mem_nhds hβ₀_mem, hcont_x1.eventually (lt_mem_nhds ha_lt_x1)]
          with β hβ_mem ha_lt
        have hanti := strictAntiOn_fFun_Ioc_critX1 (mul_pos h1ξ hβ_mem.1) hξ.2
          (by rw [hdiv]; exact hβ_mem.2)
        rw [hdiv] at hanti
        exact ⟨hβ_mem.1, hanti.mono fun z hz ↦ ⟨hz.1, hz.2.trans ha_lt.le⟩⟩
      · have hx₀_le_e : x₀ ≤ Real.exp (-1) := le_of_not_gt fun hgt ↦
          (fFun_threshold_Ioc_lt_of_le hξ.2 hle x₀ ⟨hgt, hx₀.2.le⟩).ne hfx₀
        have hev_left : ∀ᶠ β in 𝓝[<] Real.exp (-1), a < critX1 β :=
          tendsto_critX1_nhdsLT.eventually (lt_mem_nhds (ha_lt_x₀.trans_le hx₀_le_e))
        rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_left
        obtain ⟨δ₁, hδ₁, hball⟩ := hev_left
        filter_upwards [Ioi_mem_nhds (Real.exp_pos (-1)),
            Metric.ball_mem_nhds (Real.exp (-1)) hδ₁] with β hβ_pos hβ_ball
        refine ⟨hβ_pos, ?_⟩
        rcases lt_or_ge β (Real.exp (-1)) with hβ_lt | hβ_ge
        · have hanti := strictAntiOn_fFun_Ioc_critX1 (mul_pos h1ξ hβ_pos) hξ.2
            (by rw [hdiv]; exact hβ_lt)
          rw [hdiv] at hanti
          exact hanti.mono fun z hz ↦ ⟨hz.1, hz.2.trans (hball ⟨hβ_ball, hβ_lt⟩).le⟩
        · exact (strictAntiOn_fFun_of_exp_neg_one_le (mul_pos h1ξ hβ_pos) hξ.2
            (by rw [hdiv]; exact hβ_ge)).mono fun z hz ↦
              ⟨hz.1, hz.2.trans (ha_lt_x₀.trans hx₀.2).le⟩
      · filter_upwards [Ioi_mem_nhds hgt_e] with β hβ_gt
        have hβ_pos : 0 < β := (Real.exp_pos (-1)).trans hβ_gt
        exact ⟨hβ_pos, (strictAntiOn_fFun_of_exp_neg_one_le (mul_pos h1ξ hβ_pos) hξ.2
          (by rw [hdiv]; exact hβ_gt.le)).mono fun z hz ↦
            ⟨hz.1, hz.2.trans (ha_lt_x₀.trans hx₀.2).le⟩⟩
    have hfa_gt : c < fFun ((1 - ξ) * β₀) ξ a :=
      lt_fFun_of_lt_sicStrictThreshold hα₀ ⟨ha_pos, ha_lt_x₀⟩
    filter_upwards [hev_anti, (continuousAt_fFun_scaled_beta hξ.2 a hβ₀).eventually
      (lt_mem_nhds hfa_gt)] with β ⟨_, hanti_a⟩ hfa_β
    refine hl_lt_a.trans_le (le_csSup ⟨1, fun x hx ↦ hx.1.2⟩
      ⟨⟨ha_pos, (ha_lt_x₀.trans hx₀.2).le⟩, fun z hz ↦ ?_⟩)
    exact hfa_β.trans (hanti_a ⟨hz.1, hz.2.le⟩ ⟨ha_pos, le_rfl⟩ hz.2)
  · have hb_exists : ∃ b > 0, b < u ∧ fFun ((1 - ξ) * β₀) ξ b < c := by
      rcases lt_or_ge β₀ (Real.exp (-1)) with hlt_e | hge_e
      · have hx₀_lt_x1 := sicStrictThreshold_lt_critX1_of_le hξ hc hle ⟨hβ₀, hlt_e⟩
        let b : ℝ := (x₀ + min u (critX1 β₀)) / 2
        have hx₀_lt_b : x₀ < b := by dsimp [b]; linarith [lt_min hu hx₀_lt_x1]
        have hb_le_x1 : b ≤ critX1 β₀ := by dsimp [b]; linarith [min_le_right u (critX1 β₀)]
        have hanti := strictAntiOn_fFun_Ioc_critX1 hα₀ hξ.2 (by rw [hdiv]; exact hlt_e)
        rw [hdiv] at hanti
        refine ⟨b, hx₀.1.trans hx₀_lt_b, by dsimp [b]; linarith [min_le_left u (critX1 β₀)], ?_⟩
        rw [← hfx₀]; exact hanti ⟨hx₀.1, hx₀_lt_x1.le⟩ ⟨hx₀.1.trans hx₀_lt_b, hb_le_x1⟩ hx₀_lt_b
      · let b : ℝ := (x₀ + min u 1) / 2
        have hx₀_lt_b : x₀ < b := by dsimp [b]; linarith [lt_min hu hx₀.2]
        have hb_le_one : b ≤ 1 := by dsimp [b]; linarith [hx₀.2, min_le_right u 1]
        have hanti := strictAntiOn_fFun_of_exp_neg_one_le hα₀ hξ.2 (by rw [hdiv]; exact hge_e)
        refine ⟨b, hx₀.1.trans hx₀_lt_b, by dsimp [b]; linarith [min_le_left u 1], ?_⟩
        rw [← hfx₀]; exact hanti ⟨hx₀.1, hx₀.2.le⟩ ⟨hx₀.1.trans hx₀_lt_b, hb_le_one⟩ hx₀_lt_b
    obtain ⟨b, hb_pos, hb_lt_u, hfb_lt⟩ := hb_exists
    filter_upwards [Ioi_mem_nhds hβ₀, (continuousAt_fFun_scaled_beta hξ.2 b hβ₀).eventually
      (gt_mem_nhds hfb_lt)] with β hβ_pos hfb_β
    refine lt_of_lt_of_le ?_ hb_lt_u.le
    by_contra hge
    have hα_pos : 0 < (1 - ξ) * β := mul_pos h1ξ hβ_pos
    rcases (not_lt.mp hge).eq_or_lt with heq | hlt'
    · rw [heq, fFun_sicStrictThreshold hα_pos hξ hc] at hfb_β; exact lt_irrefl c hfb_β
    · exact hfb_β.not_gt (lt_fFun_of_lt_sicStrictThreshold hα_pos ⟨hb_pos, hlt'⟩)

/-- The smallest positive root $\beta \mapsto \mathrm{sicStrictThreshold}((1 - \xi)\beta, \xi, c)$
is continuous on $(0, \infty)$ if and only if $3 - e / (1 - \xi) \le c$. -/
theorem continuousOn_sicStrictThreshold_beta_iff {ξ c : ℝ} (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) :
    ContinuousOn (fun β ↦ sicStrictThreshold ((1 - ξ) * β) ξ c) (Set.Ioi 0) ↔
      3 - Real.exp 1 / (1 - ξ) ≤ c := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2
  set r : ℝ → ℝ := fun β ↦ sicStrictThreshold ((1 - ξ) * β) ξ c
  constructor
  · intro hcont
    by_contra hnot
    have hlt : c < 3 - Real.exp 1 / (1 - ξ) := not_le.mp hnot
    have h18_lt_e : (1 / 8 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    have hα_e : 0 < (1 - ξ) * Real.exp (-1) := mul_pos h1ξ (Real.exp_pos (-1))
    have h_re_gt : Real.exp (-1) < r (Real.exp (-1)) := by
      by_contra hle_e
      have hr_e := sicStrictThreshold_mem_Ioo hα_e hξ hc
      have hge := (strictAntiOn_fFun_of_exp_neg_one_le hα_e hξ.2
        (by rw [mul_div_cancel_left₀ _ h1ξ.ne'])).antitoneOn ⟨hr_e.1, hr_e.2.le⟩
        ⟨Real.exp_pos (-1), (Real.exp_lt_one_iff.mpr (by norm_num)).le⟩ (not_lt.mp hle_e)
      rw [fFun_critPoint_threshold hξ.2.ne, fFun_sicStrictThreshold hα_e hξ hc] at hge
      linarith
    have hα_18 : 0 < (1 - ξ) * (1 / 8) := mul_pos h1ξ (by norm_num)
    have hf_18_lt : fFun ((1 - ξ) * (1 / 8)) ξ (Real.exp (-2)) < c := by
      have he1_gt : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2_gt : 4 < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      have he_neg2_lt : Real.exp (-2) < 1 / 4 := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)]; exact he2_gt
      have h_eight_le : 8 ≤ 8 / (1 - ξ) := (le_div_iff₀ h1ξ).mpr (by linarith [hξ.1])
      have hval : fFun ((1 - ξ) * (1 / 8)) ξ (Real.exp (-2)) =
          2 + 24 * Real.exp (-2) - 8 / (1 - ξ) := by
        rw [fFun_def, Real.log_exp]; field_simp [h1ξ.ne']; ring
      linarith
    have h_r18_lt : r (1 / 8) < Real.exp (-1) := by
      refine lt_of_lt_of_le ?_ (Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < -1)).le
      by_contra hge
      rcases (not_lt.mp hge).eq_or_lt with heq | hlt'
      · rw [heq, fFun_sicStrictThreshold hα_18 hξ hc] at hf_18_lt; exact lt_irrefl c hf_18_lt
      · exact hf_18_lt.not_gt (lt_fFun_of_lt_sicStrictThreshold hα_18 ⟨Real.exp_pos (-2), hlt'⟩)
    obtain ⟨β, hβ_mem, hrβ⟩ := intermediate_value_Icc h18_lt_e.le
      (hcont.mono fun β hβ ↦ (by norm_num : (0 : ℝ) < 1 / 8).trans_le hβ.1)
      ⟨h_r18_lt.le, h_re_gt.le⟩
    have hβ_pos : 0 < β := (by norm_num : (0 : ℝ) < 1 / 8).trans_le hβ_mem.1
    have hα_pos : 0 < (1 - ξ) * β := mul_pos h1ξ hβ_pos
    have hfe_eq_c : fFun ((1 - ξ) * β) ξ (Real.exp (-1)) = c :=
      hrβ ▸ fFun_sicStrictThreshold hα_pos hξ hc
    rcases hβ_mem.2.eq_or_lt with rfl | hβ_lt_e
    · rw [fFun_critPoint_threshold hξ.2.ne] at hfe_eq_c; linarith
    · have hβ_Ioo : β ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨hβ_pos, hβ_lt_e⟩
      have hx1 := critX1_mem_Ioo hβ_Ioo; have hx2 := critX2_mem_Ioo hβ_Ioo
      have hfx1_gt : c < fFun ((1 - ξ) * β) ξ (critX1 β) :=
        lt_fFun_of_lt_sicStrictThreshold hα_pos ⟨hx1.1, by
          change critX1 β < r β; rw [hrβ]; exact hx1.2⟩
      have hdiv : ((1 - ξ) * β) / (1 - ξ) = β := mul_div_cancel_left₀ β h1ξ.ne'
      have hmono := strictMonoOn_fFun_Icc_critX1_critX2 hα_pos hξ.2 (by rw [hdiv]; exact hβ_lt_e)
      rw [hdiv] at hmono
      linarith [hmono ⟨le_rfl, (hx1.2.trans hx2.1).le⟩ ⟨hx1.2.le, hx2.1.le⟩ hx1.2]
  · intro hle β hβ
    exact (continuousAt_sicStrictThreshold_beta_of_le hξ hc hle hβ).continuousWithinAt

/-- Equivalent continuity characterization in the scaling parameter $\alpha > 0$:
$\alpha \mapsto \mathrm{sicStrictThreshold}(\alpha, \xi, c)$ is continuous on $(0, \infty)$ if and
only if $3 - e / (1 - \xi) \le c$. -/
theorem continuousOn_sicStrictThreshold_alpha_iff {ξ c : ℝ} (hξ : ξ ∈ Set.Ico 0 1) (hc : 0 < c) :
    ContinuousOn (fun α ↦ sicStrictThreshold α ξ c) (Set.Ioi 0) ↔
      3 - Real.exp 1 / (1 - ξ) ≤ c := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2
  rw [← continuousOn_sicStrictThreshold_beta_iff hξ hc]
  refine ⟨fun hcont ↦ hcont.comp (continuous_const.mul continuous_id).continuousOn
      fun β hβ ↦ mul_pos h1ξ hβ, fun hcont ↦ ?_⟩
  exact (hcont.comp (continuous_id.div_const (1 - ξ)).continuousOn
    fun α hα ↦ div_pos hα h1ξ).congr fun α _ ↦ by
      simp only [Function.comp_apply, id_eq, mul_div_cancel₀ α h1ξ.ne']

/-- Numerical bounds confirming that at single-user outage probability $\varepsilon = 1 / 10$,
the jump-discontinuity threshold $1 - e / (3 - c(1 / 10))$ lies in $(0.0608, 0.0610)$
($\approx 0.0609$). -/
theorem outageConst_one_tenth_jump_threshold_bounds :
    608 / 10000 < 1 - Real.exp 1 / (3 - outageConst (1 / 10)) ∧
      1 - Real.exp 1 / (3 - outageConst (1 / 10)) < 610 / 10000 := by
  have hlog := Real.abs_log_sub_add_sum_range_le (x := (1 / 10 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hlog
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10), abs_le] at hlog
  have hc_def := outageConst_def (1 / 10)
  have hc_lo : (947 / 9000 : ℝ) ≤ outageConst (1 / 10) := by linarith [hlog.2]
  have hc_hi : outageConst (1 / 10) ≤ (949 / 9000 : ℝ) := by linarith [hlog.1]
  have h3c_pos : 0 < 3 - outageConst (1 / 10) := by linarith
  exact ⟨(lt_sub_comm.mp ((div_lt_iff₀ h3c_pos).mpr (by linarith [Real.exp_one_lt_d9]))),
    (sub_lt_comm.mp ((lt_div_iff₀ h3c_pos).mpr (by linarith [Real.exp_one_gt_d9])))⟩

end ContinuityCriterion

/-! ### 5. Consistency with Generalized Fading Threshold on `expMeasure 1` -/

section ExponentialConsistency

private lemma expMeasure_one_setIntegral_identity {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    w - α⁻¹ * (∫ t in Set.Ioo (0 : ℝ) w, t ∂expMeasure 1) = fFun α 0 (Real.exp (-w)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass (expMeasure 1) :=
    TauCeti.Probability.expMeasure_eq_withDensity 1 ▸ inferInstance
  have hnn : ∀ᵐ t ∂expMeasure 1, 0 ≤ t :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le
  have hint : Integrable id (expMeasure 1) :=
    (TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two
  let z : ℝ := Real.exp (-w)
  have hz : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos (-w), Real.exp_lt_one_iff.mpr (by linarith)⟩
  have h1 := generalLimitLHS_eq_setIntegral_Ioo hnn hint α hz
  dsimp only at h1
  rw [generalInvCCDF_expMeasure hz, Real.log_exp, neg_neg] at h1
  have h2 := generalLimitLHS_expMeasure hα.ne' hz
  have hf0 : fFun α 0 z = -(1 + z / α) * Real.log z - (1 - z) / α := by
    simp only [fFun_def, sub_zero, one_mul]
  linarith

/-- On the unit-rate exponential fading law `expMeasure 1`, the generalized decoded packet
fraction threshold `generalXStar (expMeasure 1) α ε` equals the zero-residual-interference SIC
threshold `sicThreshold α 0 (outageConst ε)`. -/
theorem generalXStar_expMeasure_eq_sicThreshold {α ε : ℝ} (hα : 0 < α)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    generalXStar (expMeasure 1) α ε = sicThreshold α 0 (outageConst ε) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hnn : ∀ᵐ t ∂expMeasure 1, 0 ≤ t :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le
  have hint : Integrable id (expMeasure 1) :=
    (TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two
  have hmean : ∫ t, t ∂expMeasure 1 = 1 := by
    simp [TauCeti.Probability.integral_id_expMeasure one_pos]
  set c : ℝ := outageConst ε
  have hc_pos : 0 < c := outageConst_pos hε
  have hc_gen : generalOutageConst (expMeasure 1) ε = c := generalOutageConst_expMeasure hε
  set yStar : ℝ := generalYStar (expMeasure 1) α ε
  obtain ⟨hy_lo, _⟩ := generalYStar_mem_Icc hnn hint hmean hα ε
  rw [hc_gen] at hy_lo
  have hy_nonneg : 0 ≤ yStar := hc_pos.le.trans hy_lo
  rw [generalXStar_def, generalCCDF_def, ProbabilityTheory.cdf_expMeasure_eq one_pos,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hy_nonneg hnot, one_mul, sub_sub_cancel]
  let T : Set ℝ := {y : ℝ | ∀ w, y < w → c + α⁻¹ * (∫ t in Set.Ioo 0 w, t ∂expMeasure 1) ≤ w}
  have hyStar_eq : yStar = sInf T := by simp only [yStar, generalYStar_def, hc_gen, T]
  let S : Set ℝ := {x ∈ Set.Ioc (0 : ℝ) 1 | ∀ z ∈ Set.Ioo 0 x, c ≤ fFun α 0 z}
  have hT_iff_S : ∀ y : ℝ, 0 ≤ y → (y ∈ T ↔ Real.exp (-y) ∈ S) := by
    intro y hy
    constructor
    · intro hyT
      refine ⟨⟨Real.exp_pos (-y), Real.exp_le_one_iff.mpr (by linarith)⟩, fun z hz ↦ ?_⟩
      let w : ℝ := -Real.log z
      have hy_lt_w : y < w := by
        have hlt := Real.log_lt_log hz.1 hz.2; rw [Real.log_exp] at hlt; dsimp [w]; linarith
      have hid := expMeasure_one_setIntegral_identity hα (hy.trans_lt hy_lt_w)
      rw [show Real.exp (-w) = z by dsimp [w]; rw [neg_neg, Real.exp_log hz.1]] at hid
      linarith [hyT w hy_lt_w]
    · intro hexpS w hyw
      have hfz := hexpS.2 (Real.exp (-w)) ⟨Real.exp_pos (-w), Real.exp_lt_exp.mpr (by linarith)⟩
      linarith [expMeasure_one_setIntegral_identity hα (hy.trans_lt hyw)]
  have hT_bdd : BddBelow T := ⟨0, fun y hy ↦ le_of_not_gt fun hlt ↦ by
    have hint_nn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) (c / 2), t ∂expMeasure 1 :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ht.1.le
    linarith [hy (c / 2) (hlt.trans (half_pos hc_pos)),
      mul_nonneg (inv_pos.mpr hα).le hint_nn, half_lt_self hc_pos]⟩
  have hT_ne : T.Nonempty := ⟨c + α⁻¹, fun w _ ↦ by
    have hint_le : ∫ t in Set.Ioo (0 : ℝ) w, t ∂expMeasure 1 ≤ 1 :=
      (setIntegral_le_integral hint hnn).trans_eq hmean
    have hmul_le : α⁻¹ * ∫ t in Set.Ioo (0 : ℝ) w, t ∂expMeasure 1 ≤ α⁻¹ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hα).le
    linarith⟩
  have hζ_mem := sicThreshold_mem_Ioo hα ⟨le_rfl, one_pos⟩ hc_pos
  refine le_antisymm ?_ ?_
  · by_contra hgt
    let y₁ : ℝ := -Real.log (sicThreshold α 0 c)
    have hyStar_lt_y₁ : sInf T < y₁ := by
      rw [← hyStar_eq]
      have hlog := Real.log_lt_log hζ_mem.1 (not_le.mp hgt)
      rw [Real.log_exp] at hlog; dsimp [y₁]; linarith
    obtain ⟨y, hyT, hy_lt⟩ := (csInf_lt_iff hT_bdd hT_ne).mp hyStar_lt_y₁
    have hy_nn : 0 ≤ y := hy_nonneg.trans (hyStar_eq ▸ csInf_le hT_bdd hyT)
    have hexp_le : Real.exp (-y) ≤ sicThreshold α 0 c :=
      le_csSup ⟨1, fun x hx ↦ hx.1.2⟩ ((hT_iff_S y hy_nn).mp hyT)
    have hζ_lt : sicThreshold α 0 c < Real.exp (-y) := by
      have hlt_exp : Real.exp (-y₁) < Real.exp (-y) := Real.exp_lt_exp.mpr (by linarith)
      dsimp [y₁] at hlt_exp; rwa [neg_neg, Real.exp_log hζ_mem.1] at hlt_exp
    exact not_le_of_gt hζ_lt hexp_le
  · obtain ⟨δ, hδ_mem, _, hδ_all⟩ := exists_delta_Ioo_lt_fFun (ξ := 0) hα c
    refine csSup_le ⟨δ, ⟨hδ_mem.1, hδ_mem.2.le⟩, fun z hz ↦ (hδ_all z hz).le⟩ fun x hxS ↦ ?_
    let y : ℝ := -Real.log x
    have hy_nn : 0 ≤ y := neg_nonneg.mpr (Real.log_nonpos hxS.1.1.le hxS.1.2)
    have hexp_y : Real.exp (-y) = x := by dsimp [y]; rw [neg_neg, Real.exp_log hxS.1.1]
    have hyT : y ∈ T := (hT_iff_S y hy_nn).mpr (hexp_y.symm ▸ hxS)
    have hyStar_le : yStar ≤ y := by rw [hyStar_eq]; exact csInf_le hT_bdd hyT
    rw [← hexp_y]
    exact Real.exp_le_exp.mpr (neg_le_neg hyStar_le)

/-- Under unit-rate exponential fading `expMeasure 1`, the generalized asymptotic SIC sum-rate
`generalAsymptoticSumRate (expMeasure 1) α ε` agrees identically with the Rayleigh SIC asymptotic
sum-rate `asymptoticSumRateSIC α 0 (outageConst ε)`. -/
theorem generalAsymptoticSumRate_expMeasure_eq {α ε : ℝ} (hα : 0 < α)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    generalAsymptoticSumRate (expMeasure 1) α ε = asymptoticSumRateSIC α 0 (outageConst ε) := by
  rw [generalAsymptoticSumRate_def, asymptoticSumRateSIC_def,
    generalXStar_expMeasure_eq_sicThreshold hα hε]

end ExponentialConsistency

end Papers.arxiv_2405_12937
