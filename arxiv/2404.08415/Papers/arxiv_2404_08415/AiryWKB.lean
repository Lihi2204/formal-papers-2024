module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics

import Mathlib.Analysis.Calculus.Taylor

/-!
# Airy Largest Root, Riccati WKB Sandwich, Taylor Expansion, and Product Asymptotics

Analytic Airy toolkit for the stretched-exponential asymptotics of relaxed $k$-ary trees
(`arXiv:2404.08415v1`), built on `PaperLib.Analysis.SpecialFunctions.AiryAsymptotics`:

1. **Largest root $a_1$ of $\mathrm{Ai}$ and decaying-ODE uniqueness**: definition and
   characterization of `airyLargestRoot` as the largest real root of `Real.airyAi`, strict
   positivity of `Real.airyAi` on $(a_1, \infty)$ and of `deriv Real.airyAi` at $a_1$, and
   uniqueness up to scale of twice-differentiable solutions to $y''(x) = x y(x)$ tending to $0$ at
   $+\infty$.
2. **Sharp Riccati WKB sandwich on $(0, \infty)$**: for the negated logarithmic derivative
   $r(z) = -\mathrm{Ai}'(z) / \mathrm{Ai}(z)$, the Riccati differential equation
   $r'(z) = r(z)^2 - z$, the two-sided inequality $\sqrt{z} < r(z) < \sqrt{z} + \frac{1}{4z}$ for
   all $z > 0$, and the shifted ratio bound
   $\mathrm{Ai}(z_0 + \delta) \le \exp(2 \sqrt{z_0 + |\delta|} |\delta|) \mathrm{Ai}(z_0)$.
3. **Iterated derivatives and 5th-order Taylor expansion of $\mathrm{Ai}$**: explicit formulas for
   `iteratedDeriv m Real.airyAi` ($0 \le m \le 6$), the 5th-order Taylor coefficient polynomials
   `airyTaylorCos5` and `airyTaylorSin5`, exact Lagrange remainder representation on all
   of `ℝ`, and bounded-argument and large-argument 6th-order remainder bounds.
4. **Scale parameter $B$ and product asymptotics**: `airyScaleB`,
   `tildeS`, `hatS`, and two-sided $\Theta$-bounds for the partial
   products $\prod_{i = i_0}^N \tilde{s}_i$ and $\prod_{i = i_0}^N \hat{s}_i$.

## Main declarations

- `airyLargestRoot`, `airyLargestRoot_neg`, `airyAi_airyLargestRoot`,
  `airyAi_pos_of_gt_airyLargestRoot`, `le_airyLargestRoot_of_airyAi_eq_zero`,
  `deriv_airyAi_airyLargestRoot_pos`, `eq_mul_airyAi_of_deriv_deriv_eq_of_tendsto_zero`.
- `airyLogDerivNeg`, `hasDerivAt_airyLogDerivNeg`, `airyLogDerivNeg_pos`,
  `sqrt_lt_airyLogDerivNeg`, `airyLogDerivNeg_lt_sqrt_add`,
  `airyAi_add_le_exp_mul_airyAi`.
- `iteratedDeriv_zero_airyAi`, `iteratedDeriv_one_airyAi`,
  `iteratedDeriv_two_airyAi`, `iteratedDeriv_three_airyAi`,
  `iteratedDeriv_four_airyAi`, `iteratedDeriv_five_airyAi`,
  `iteratedDeriv_six_airyAi`, `airyTaylorCos5`, `airyTaylorSin5`,
  `exists_airyAi_add_eq_taylor5`, `exists_abs_airyAi_sub_taylor5_le_of_abs_le`,
  `abs_airyAi_sub_taylor5_le_of_two_le`.
- `airyScaleB`, `airyScaleB_pos`,
  `airyScaleB_pow_three_mul`,
  `three_mul_airyLargestRoot_mul_rpow_div_airyScaleB`,
  `tildeS`, `hatS`, `exists_prod_tildeS_hatS_bounds`.

## Source correspondence

* `main.tex`:
  - `\label{theo:relaxedasymptotics}` (line 127): `airyLargestRoot`,
    `le_airyLargestRoot_of_airyAi_eq_zero`,
    `eq_mul_airyAi_of_deriv_deriv_eq_of_tendsto_zero`,
    `three_mul_airyLargestRoot_mul_rpow_div_airyScaleB`.
  - `\label{sec:explicitbounds}`, `\label{lem:RelaxedXUpper}`:
    `airyLogDerivNeg`, `sqrt_lt_airyLogDerivNeg`, `airyLogDerivNeg_lt_sqrt_add`,
    `airyAi_add_le_exp_mul_airyAi`, `airyTaylorCos5`, `airyTaylorSin5`,
    `exists_airyAi_add_eq_taylor5`, `exists_abs_airyAi_sub_taylor5_le_of_abs_le`,
    `abs_airyAi_sub_taylor5_le_of_two_le`, `airyScaleB`,
    `tildeS`, `hatS`.
  - `\label{sec:proofmainresult}`, `\label{eq:dknlowerbound}`:
    `exists_prod_tildeS_hatS_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology BigOperators ContDiff Interval

namespace Papers.arxiv_2404_08415

section AiryToolkit

open Real

/-! ### 1. Largest Root `a₁` of `Real.airyAi` and Decaying-ODE Uniqueness -/

/-- The largest real root $a_1 \approx -2.338$ of the Airy function `Real.airyAi`, defined as
`-Real.airyAiNegZero 1`. -/
def airyLargestRoot : ℝ := -airyAiNegZero 1

/-- Definitional unfolding of `airyLargestRoot`. -/
theorem airyLargestRoot_def : airyLargestRoot = -airyAiNegZero 1 := by rfl

/-- The largest root $a_1$ of `Real.airyAi` is strictly negative. -/
theorem airyLargestRoot_neg : airyLargestRoot < 0 := by
  rw [airyLargestRoot_def]
  exact neg_lt_zero.mpr (airyAiNegZero_pos le_rfl)

/-- `Real.airyAi` vanishes at `airyLargestRoot`. -/
@[simp, grind =]
theorem airyAi_airyLargestRoot : airyAi airyLargestRoot = 0 := by
  rw [airyLargestRoot_def]
  exact airyAi_neg_airyAiNegZero le_rfl

/-- `Real.airyAi x` is strictly positive for every `x > Real.airyLargestRoot`. -/
theorem airyAi_pos_of_gt_airyLargestRoot {x : ℝ} (hx : airyLargestRoot < x) : 0 < airyAi x := by
  rcases le_or_gt 0 x with hx0 | hx0
  · exact airyAi_pos_of_nonneg hx0
  · by_contra! hle
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hx0.le continuous_airyAi.continuousOn
      ⟨hle, (airyAi_pos_of_nonneg le_rfl).le⟩
    have hneg_zero : airyAi (-(-u)) = 0 := by simpa using hu0
    obtain ⟨m, hm, hm_eq⟩ := (airyAi_neg_eq_zero_iff (-u)).mp hneg_zero
    have h1_le : airyAiNegZero 1 ≤ -u := hm_eq ▸ strictMono_airyAiNegZero.monotone hm
    rw [airyLargestRoot_def] at hx
    linarith [hu.1]

/-- Every real zero of `Real.airyAi` is at most `airyLargestRoot`. -/
theorem le_airyLargestRoot_of_airyAi_eq_zero {x : ℝ} (hx : airyAi x = 0) :
    x ≤ airyLargestRoot := by
  by_contra! hgt
  exact (airyAi_pos_of_gt_airyLargestRoot hgt).ne' hx

/-- At the largest root $a_1$, `deriv Real.airyAi` is strictly positive. -/
theorem deriv_airyAi_airyLargestRoot_pos : 0 < deriv airyAi airyLargestRoot := by
  have hslope : Tendsto (slope airyAi airyLargestRoot) (𝓝[>] airyLargestRoot)
      (𝓝 (deriv airyAi airyLargestRoot)) :=
    (hasDerivAt_iff_tendsto_slope.mp (differentiable_airyAi airyLargestRoot).hasDerivAt).mono_left
      (nhdsWithin_mono _ fun _ hy ↦ hy.ne')
  have hd_ge : 0 ≤ deriv airyAi airyLargestRoot := ge_of_tendsto hslope <| by
    filter_upwards [Ioo_mem_nhdsGT airyLargestRoot_neg] with y hy
    rw [slope_def_field, airyAi_airyLargestRoot, sub_zero]
    exact div_nonneg (airyAi_pos_of_gt_airyLargestRoot hy.1).le (sub_nonneg.mpr hy.1.le)
  have hne : deriv airyAi airyLargestRoot ≠ 0 := by
    rw [airyLargestRoot_def]
    exact deriv_airyAi_neg_airyAiNegZero_ne_zero le_rfl
  exact lt_of_le_of_ne hd_ge hne.symm

/-- **Airy ODE uniqueness under decay at $+\infty$**: every twice-differentiable solution
`y : ℝ → ℝ` of $y''(x) = x y(x)$ satisfying $\lim_{x \to +\infty} y(x) = 0$ is a unique scalar
multiple of `Real.airyAi`. -/
theorem eq_mul_airyAi_of_deriv_deriv_eq_of_tendsto_zero {y : ℝ → ℝ}
    (hy : Differentiable ℝ y) (hy' : Differentiable ℝ (deriv y))
    (hode : ∀ x : ℝ, deriv (deriv y) x = x * y x)
    (htend : Tendsto y atTop (nhds 0)) :
    ∃! c : ℝ, ∀ x : ℝ, y x = c * airyAi x := by
  obtain ⟨⟨c₁, c₂⟩, hc, _⟩ := existsUnique_airyAi_airyBi_of_deriv_deriv_eq hy hy' hode
  have hc₂ : c₂ = 0 := by
    by_contra hc₂_ne
    have hsub : Tendsto (fun x : ℝ ↦ y x - c₁ * airyAi x) atTop (nhds 0) := by
      simpa using htend.sub (tendsto_airyAi_atTop.const_mul c₁)
    have hBi_mul : Tendsto (fun x : ℝ ↦ c₂ * airyBi x) atTop (nhds 0) :=
      hsub.congr fun x ↦ by linarith [hc x]
    have hBi_zero : Tendsto airyBi atTop (nhds 0) := by
      simpa [hc₂_ne] using hBi_mul.const_mul c₂⁻¹
    have hBi_le : airyBi 0 ≤ 0 := ge_of_tendsto hBi_zero <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact strictMonoOn_airyBi_Ici.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    linarith [airyBi_pos le_rfl]
  refine ⟨c₁, fun x ↦ by simpa [hc₂] using hc x, fun c hc' ↦ ?_⟩
  have h0 : c * airyAi 0 = c₁ * airyAi 0 := by
    have h1 := hc' 0
    have h2 := hc 0
    simp only [hc₂, zero_mul, add_zero] at h2
    linarith
  exact mul_right_cancel₀ (airyAi_pos_of_nonneg le_rfl).ne' h0

/-! ### 2. Sharp Riccati WKB Sandwich on `(0, ∞)` -/

private lemma hasDerivAt_deriv_airyAi (z : ℝ) : HasDerivAt (deriv airyAi) (z * airyAi z) z := by
  have hd : Differentiable ℝ (deriv airyAi) := by
    simpa only [iteratedDeriv_one] using contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)
  simpa only [deriv_deriv_airyAi] using (hd z).hasDerivAt

private lemma hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  refine ((hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.ne')).congr_of_eventuallyEq
    (Eventually.of_forall Real.sqrt_eq_rpow)).congr_deriv ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  ring

private lemma monotoneOn_Ici_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x ≥ a, HasDerivAt f (f' x) x) (hnn : ∀ x > a, 0 ≤ f' x) :
    MonotoneOn f (Set.Ici a) :=
  monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_Ici (a := a) ▸ hx).le).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd x hx.le).deriv]; exact hnn x hx

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x ≥ a, HasDerivAt f (f' x) x) (hnp : ∀ x > a, f' x ≤ 0) :
    AntitoneOn f (Set.Ici a) :=
  antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_Ici (a := a) ▸ hx).le).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd x hx.le).deriv]; exact hnp x hx

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(hd x ⟨hx.1.le, hx.2.le⟩).deriv]
      exact hnn x hx

/-- The negated logarithmic derivative $r(z) = -\mathrm{Ai}'(z) / \mathrm{Ai}(z)$ of
`Real.airyAi`. -/
def airyLogDerivNeg (z : ℝ) : ℝ := -deriv airyAi z / airyAi z

/-- Definitional unfolding of `airyLogDerivNeg`. -/
theorem airyLogDerivNeg_def (z : ℝ) : airyLogDerivNeg z = -deriv airyAi z / airyAi z := by rfl

/-- At every point `z` where `Real.airyAi z ≠ 0`, `airyLogDerivNeg` satisfies the Riccati
differential equation $r'(z) = r(z)^2 - z$. -/
theorem hasDerivAt_airyLogDerivNeg_of_ne_zero {z : ℝ} (hz : airyAi z ≠ 0) :
    HasDerivAt airyLogDerivNeg (airyLogDerivNeg z ^ 2 - z) z := by
  have hdiv := (hasDerivAt_deriv_airyAi z).neg.div (differentiable_airyAi z).hasDerivAt hz
  refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall airyLogDerivNeg_def)).congr_deriv ?_
  rw [airyLogDerivNeg_def]
  dsimp only [Pi.neg_apply]
  field_simp [hz]
  ring

/-- For every `z ≥ 0`, `airyLogDerivNeg` has derivative `airyLogDerivNeg z ^ 2 - z` at `z`. -/
theorem hasDerivAt_airyLogDerivNeg {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt airyLogDerivNeg (airyLogDerivNeg z ^ 2 - z) z :=
  hasDerivAt_airyLogDerivNeg_of_ne_zero (airyAi_pos_of_nonneg hz).ne'

/-- Strict positivity `0 < Real.airyLogDerivNeg z` for every `z ≥ 0`. -/
theorem airyLogDerivNeg_pos {z : ℝ} (hz : 0 ≤ z) : 0 < airyLogDerivNeg z := by
  rw [airyLogDerivNeg_def]
  exact div_pos (neg_pos.mpr (deriv_airyAi_neg_of_nonneg hz)) (airyAi_pos_of_nonneg hz)

/-- First-order ODE strict barrier lemma on `(z₀, b]`: if `g` is differentiable on `[z₀, b]`,
`0 ≤ g z₀`, and `0 < deriv g t` whenever `t ∈ [z₀, b]` and `g t = 0`, then `0 < g z` on
`(z₀, b]`. -/
private lemma pos_of_deriv_pos_at_zero_Ioc {g : ℝ → ℝ} {z₀ b : ℝ}
    (hg : ∀ z ∈ Set.Icc z₀ b, DifferentiableAt ℝ g z)
    (h0 : 0 ≤ g z₀)
    (hpos : ∀ t ∈ Set.Icc z₀ b, g t = 0 → 0 < deriv g t) :
    ∀ z ∈ Set.Ioc z₀ b, 0 < g z := by
  by_contra! hnot
  obtain ⟨z₁, hz₁, hgz₁⟩ := hnot
  let S : Set ℝ := {z : ℝ | z ∈ Set.Ioc z₀ b ∧ g z ≤ 0}
  have hS : S.Nonempty := ⟨z₁, hz₁, hgz₁⟩
  have hbdd : BddBelow S := ⟨z₀, fun _ hz ↦ hz.1.1.le⟩
  set t : ℝ := sInf S
  have ht_ge : z₀ ≤ t := le_csInf hS fun _ hz ↦ hz.1.1.le
  have ht_mem : t ∈ Set.Icc z₀ b := ⟨ht_ge, (csInf_le hbdd ⟨hz₁, hgz₁⟩).trans hz₁.2⟩
  have hclos : t ∈ closure S := csInf_mem_closure hS hbdd
  have hcont_t : ContinuousAt g t := (hg t ht_mem).continuousAt
  have hgt_le : g t ≤ 0 := by
    by_contra! hgt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont_t.eventually (lt_mem_nhds hgt))
    obtain ⟨y, hyS, hydist⟩ := Metric.mem_closure_iff.mp hclos ε hε
    rw [dist_comm] at hydist
    linarith [hball hydist, hyS.2]
  have hgt_ge : 0 ≤ g t := by
    by_contra! hlt
    have hzt : z₀ < t := lt_of_le_of_ne ht_ge fun heq ↦ by linarith [heq ▸ h0]
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont_t.eventually (gt_mem_nhds hlt))
    set δ : ℝ := min (ε / 2) ((t - z₀) / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
    have hdist : dist (t - δ) t < ε := by
      rw [Real.dist_eq, show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hyS : t - δ ∈ S := ⟨⟨by linarith [min_le_right (ε / 2) ((t - z₀) / 2)],
      by linarith [ht_mem.2]⟩, (hball hdist).le⟩
    linarith [csInf_le hbdd hyS]
  have hgt_eq : g t = 0 := le_antisymm hgt_le hgt_ge
  obtain ⟨ε, hε, hslope⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp (hg t ht_mem).hasDerivAt).eventually
      (lt_mem_nhds (hpos t ht_mem hgt_eq))))
  rcases ht_ge.eq_or_lt with heq | hzt
  · refine (not_le_of_gt (by linarith : t < t + ε)) (le_csInf hS fun y hyS ↦ ?_)
    have hty : t < y := heq ▸ hyS.1.1
    by_contra! hlt
    have hs := hslope (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) hty.ne'
    rw [slope_def_field, hgt_eq, sub_zero, div_pos_iff] at hs
    rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [hyS.2]
  · set δ : ℝ := min (ε / 2) ((t - z₀) / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
    have hdist : dist (t - δ) t < ε := by
      rw [Real.dist_eq, show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hs := hslope hdist (by linarith : t - δ ≠ t)
    rw [slope_def_field, hgt_eq, sub_zero, show t - δ - t = -δ by ring, div_pos_iff] at hs
    have hg_neg : g (t - δ) < 0 := by rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    have hyS : t - δ ∈ S := ⟨⟨by linarith [min_le_right (ε / 2) ((t - z₀) / 2)],
      by linarith [ht_mem.2]⟩, hg_neg.le⟩
    linarith [csInf_le hbdd hyS]

private lemma pos_of_deriv_pos_at_zero_Ioi {g : ℝ → ℝ} {z₀ : ℝ}
    (hg : ∀ z ≥ z₀, DifferentiableAt ℝ g z)
    (h0 : 0 ≤ g z₀)
    (hpos : ∀ t ≥ z₀, g t = 0 → 0 < deriv g t) :
    ∀ z > z₀, 0 < g z := fun z hz ↦
  pos_of_deriv_pos_at_zero_Ioc (fun w hw ↦ hg w hw.1) h0 (fun t ht ↦ hpos t ht.1) z ⟨hz, le_rfl⟩

/-- **Sharp lower Riccati WKB bound**: $\sqrt{z} < -\mathrm{Ai}'(z) / \mathrm{Ai}(z)$ for every
$z > 0$. -/
theorem sqrt_lt_airyLogDerivNeg {z : ℝ} (hz : 0 < z) :
    Real.sqrt z < airyLogDerivNeg z := by
  by_contra! hle
  let g : ℝ → ℝ := fun w ↦ Real.sqrt w - airyLogDerivNeg w
  have hg_deriv : ∀ w ≥ z, HasDerivAt g
      (1 / (2 * Real.sqrt w) - (airyLogDerivNeg w ^ 2 - w)) w := fun w hw ↦
    (hasDerivAt_sqrt_pos (hz.trans_le hw)).sub (hasDerivAt_airyLogDerivNeg (hz.trans_le hw).le)
  have hg_pos : ∀ w > z, 0 < g w :=
    pos_of_deriv_pos_at_zero_Ioi (fun w hw ↦ (hg_deriv w hw).differentiableAt)
      (sub_nonneg.mpr hle) fun t ht hgt ↦ by
        rw [(hg_deriv t ht).deriv]
        have hrt : airyLogDerivNeg t = Real.sqrt t := (sub_eq_zero.mp hgt).symm
        have ht0 : 0 < t := hz.trans_le ht
        rw [hrt, Real.sq_sqrt ht0.le, sub_self, sub_zero]
        positivity
  have hr_le : ∀ w ≥ z, airyLogDerivNeg w ≤ Real.sqrt w := fun w hw ↦ by
    rcases hw.eq_or_lt with rfl | hlt
    · exact hle
    · linarith [hg_pos w hlt]
  have hr_anti : AntitoneOn airyLogDerivNeg (Set.Ici z) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos
      (fun w hw ↦ hasDerivAt_airyLogDerivNeg (hz.trans_le hw).le) fun w hw ↦ by
        have hw0 : 0 < w := hz.trans hw
        have h1 : airyLogDerivNeg w ^ 2 ≤ Real.sqrt w ^ 2 :=
          sq_le_sq' (by linarith [airyLogDerivNeg_pos hw0.le, Real.sqrt_pos.mpr hw0])
            (hr_le w hw.le)
        rw [Real.sq_sqrt hw0.le] at h1
        linarith
  set Z : ℝ := max z (airyLogDerivNeg z ^ 2 + 1)
  have hZ_ge : z ≤ Z := le_max_left _ _
  have hZ_pos : 0 < Z := hz.trans_le hZ_ge
  let ψ : ℝ → ℝ := fun w ↦ airyLogDerivNeg w + w
  have hψ_anti : AntitoneOn ψ (Set.Ici Z) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos
      (fun w hw ↦ (hasDerivAt_airyLogDerivNeg (hZ_pos.trans_le hw).le).add (hasDerivAt_id' w))
      fun w hw ↦ by
        have hrw_le : airyLogDerivNeg w ≤ airyLogDerivNeg z :=
          hr_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hZ_ge.trans hw.le)) (hZ_ge.trans hw.le)
        have hsq : airyLogDerivNeg w ^ 2 ≤ airyLogDerivNeg z ^ 2 :=
          sq_le_sq' (by linarith [airyLogDerivNeg_pos hz.le,
            airyLogDerivNeg_pos (hZ_pos.trans hw).le]) hrw_le
        linarith [le_max_right z (airyLogDerivNeg z ^ 2 + 1)]
  set W : ℝ := Z + airyLogDerivNeg Z + 1
  have hZW : Z ≤ W := by dsimp only [W]; linarith [airyLogDerivNeg_pos hZ_pos.le]
  have hcmp : ψ W ≤ ψ Z := hψ_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hZW) hZW
  dsimp only [ψ, W] at hcmp
  linarith [airyLogDerivNeg_pos (hZ_pos.trans_le hZW).le]

/-- Coarse blow-up barrier $r(z_0) \le \sqrt{z_0 + 1} + 1$ for $z_0 > 0$. -/
private lemma airyLogDerivNeg_le_sqrt_add_one {z₀ : ℝ} (hz₀ : 0 < z₀) :
    airyLogDerivNeg z₀ ≤ Real.sqrt (z₀ + 1) + 1 := by
  by_contra! hgt
  set M : ℝ := Real.sqrt (z₀ + 1)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by linarith)
  have hM_sq : M ^ 2 = z₀ + 1 := Real.sq_sqrt (by linarith)
  let g : ℝ → ℝ := fun z ↦ airyLogDerivNeg z - airyLogDerivNeg z₀
  have hg_deriv : ∀ z ∈ Set.Icc z₀ (z₀ + 1),
      HasDerivAt g (airyLogDerivNeg z ^ 2 - z) z := fun z hz ↦
    (hasDerivAt_airyLogDerivNeg (hz₀.trans_le hz.1).le).sub_const _
  have hg_pos : ∀ z ∈ Set.Ioc z₀ (z₀ + 1), 0 < g z :=
    pos_of_deriv_pos_at_zero_Ioc (fun z hz ↦ (hg_deriv z hz).differentiableAt)
      (by simp [g]) fun t ht hgt_eq ↦ by
        rw [(hg_deriv t ht).deriv]
        have hrt : M + 1 < airyLogDerivNeg t := (sub_eq_zero.mp hgt_eq) ▸ hgt
        nlinarith [ht.2]
  have hv_gt_one : ∀ z ∈ Set.Icc z₀ (z₀ + 1), 1 < airyLogDerivNeg z - M := fun z hz ↦ by
    rcases hz.1.eq_or_lt with rfl | hlt
    · linarith
    · linarith [hg_pos z ⟨hlt, hz.2⟩]
  let ψ : ℝ → ℝ := fun z ↦ -1 / (airyLogDerivNeg z - M) - z
  have hψ_mono : MonotoneOn ψ (Set.Icc z₀ (z₀ + 1)) :=
    monotoneOn_Icc_of_hasDerivAt_nonneg
      (f' := fun z ↦ (airyLogDerivNeg z ^ 2 - z) / (airyLogDerivNeg z - M) ^ 2 - 1)
      (fun z hz ↦ by
        have hv_ne : airyLogDerivNeg z - M ≠ 0 := by linarith [hv_gt_one z hz]
        have hd_v := (hasDerivAt_airyLogDerivNeg (hz₀.trans_le hz.1).le).sub_const M
        exact (((hasDerivAt_const z (-1 : ℝ)).div hd_v hv_ne).sub
          (hasDerivAt_id' z)).congr_deriv (by ring))
      fun z hz ↦ by
        set v : ℝ := airyLogDerivNeg z - M
        have hv1 : 1 < v := hv_gt_one z ⟨hz.1.le, hz.2.le⟩
        have hrz : airyLogDerivNeg z = v + M := by dsimp only [v]; ring
        have hnum : v ^ 2 ≤ airyLogDerivNeg z ^ 2 - z := by
          rw [hrz]; nlinarith [hz.2, hM_sq, mul_pos (by linarith : 0 < v) hM_pos]
        have hdiv : 1 ≤ (airyLogDerivNeg z ^ 2 - z) / v ^ 2 :=
          (le_div_iff₀ (by positivity)).mpr (by linarith)
        linarith
  have hcmp : ψ z₀ ≤ ψ (z₀ + 1) :=
    hψ_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  dsimp only [ψ] at hcmp
  rw [neg_div, neg_div] at hcmp
  have hv0 : 1 < airyLogDerivNeg z₀ - M := hv_gt_one z₀ ⟨le_rfl, by linarith⟩
  have hv1 : 1 < airyLogDerivNeg (z₀ + 1) - M := hv_gt_one (z₀ + 1) ⟨by linarith, le_rfl⟩
  have hlt1 : 1 / (airyLogDerivNeg z₀ - M) < 1 := (div_lt_one (by linarith)).mpr hv0
  have hpos1 : 0 < 1 / (airyLogDerivNeg (z₀ + 1) - M) := by positivity
  linarith

/-- **Sharp upper Riccati WKB bound**: $-\mathrm{Ai}'(z) / \mathrm{Ai}(z) < \sqrt{z} + \frac{1}{4z}$
for every $z > 0$. -/
theorem airyLogDerivNeg_lt_sqrt_add {z : ℝ} (hz : 0 < z) :
    airyLogDerivNeg z < Real.sqrt z + 1 / (4 * z) := by
  by_contra! hge
  let u : ℝ → ℝ := fun x ↦ Real.sqrt x + 1 / (4 * x)
  let w : ℝ → ℝ := fun x ↦ airyLogDerivNeg x - u x
  have hu_deriv : ∀ x > 0, HasDerivAt u (1 / (2 * Real.sqrt x) - 1 / (4 * x ^ 2)) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x :=
      ((hasDerivAt_id' x).const_mul (4 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 / (4 * t)) (-(1 / (4 * x ^ 2))) x :=
      ((hasDerivAt_const x (1 : ℝ)).div h1 (by positivity)).congr_deriv (by ring)
    exact (hasDerivAt_sqrt_pos hx).add h2
  have hw_deriv : ∀ x > 0, HasDerivAt w
      (w x ^ 2 + 2 * u x * w x + 5 / (16 * x ^ 2)) x := fun x hx ↦ by
    refine ((hasDerivAt_airyLogDerivNeg hx.le).sub (hu_deriv x hx)).congr_deriv ?_
    have hsq : w x ^ 2 + 2 * u x * w x = airyLogDerivNeg x ^ 2 - u x ^ 2 := by
      dsimp only [w]; ring
    have hu2 : u x ^ 2 = x + 1 / (2 * Real.sqrt x) + 1 / (16 * x ^ 2) := by
      dsimp only [u]
      have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      have hexp : (Real.sqrt x + 1 / (4 * x)) ^ 2 =
          Real.sqrt x ^ 2 + 2 * Real.sqrt x / (4 * x) + 1 / (16 * x ^ 2) := by ring
      have hmid : 2 * Real.sqrt x / (4 * x) = 1 / (2 * Real.sqrt x) := by
        field_simp [hx.ne', hsq_ne]; rw [Real.sq_sqrt hx.le]; ring
      rw [hexp, Real.sq_sqrt hx.le, hmid]
    rw [hsq, hu2]
    ring
  have hw_pos : ∀ x > z, 0 < w x :=
    pos_of_deriv_pos_at_zero_Ioi
      (fun x hx ↦ (hw_deriv x (hz.trans_le hx)).differentiableAt)
      (sub_nonneg.mpr hge) fun t ht hwt ↦ by
        have ht0 : 0 < t := hz.trans_le ht
        rw [(hw_deriv t ht0).deriv, hwt]
        positivity
  set z₁ : ℝ := z + 1
  have hz₁_gt : z < z₁ := by dsimp only [z₁]; linarith
  have hz₁_gt_one : 1 < z₁ := by dsimp only [z₁]; linarith
  set c : ℝ := w z₁
  have hc : 0 < c := hw_pos z₁ hz₁_gt
  have hw_mono : MonotoneOn w (Set.Ici z₁) :=
    monotoneOn_Ici_of_hasDerivAt_nonneg
      (fun x hx ↦ hw_deriv x (by linarith [hz₁_gt_one]))
      fun x hx ↦ by
        have hx0 : 0 < x := by linarith [hz₁_gt_one]
        have hwx : 0 < w x := hw_pos x (hz₁_gt.trans hx)
        have hux : 0 < u x := by dsimp only [u]; positivity
        positivity
  let ξ : ℝ → ℝ := fun x ↦ w x - 2 * c * x
  have hξ_mono : MonotoneOn ξ (Set.Ici z₁) :=
    monotoneOn_Ici_of_hasDerivAt_nonneg
      (f' := fun x ↦ w x ^ 2 + 2 * u x * w x + 5 / (16 * x ^ 2) - 2 * c)
      (fun x hx ↦ ((hw_deriv x (by linarith [hz₁_gt_one])).sub
        ((hasDerivAt_id' x).const_mul (2 * c))).congr_deriv (by ring))
      fun x hx ↦ by
        have hx1 : 1 < x := hz₁_gt_one.trans hx
        have hwx : c ≤ w x := hw_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx.le
        have hux : 1 ≤ u x := by
          dsimp only [u]
          have hsq1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1.le
          have hinv : 0 ≤ 1 / (4 * x) := by positivity
          linarith
        have hprod : 2 * c ≤ 2 * u x * w x := by nlinarith
        have hrem : 0 ≤ w x ^ 2 + 5 / (16 * x ^ 2) := by positivity
        linarith
  set Z : ℝ := z₁ + (c * (z₁ + 1) + 1 / c + 2) / (3 * c)
  have hZ_ge : z₁ ≤ Z := by
    dsimp only [Z]
    have hnn : 0 ≤ (c * (z₁ + 1) + 1 / c + 2) / (3 * c) := by positivity
    linarith
  have hZ_pos : 0 < Z := by linarith [hz₁_gt_one]
  have hξ_cmp : ξ z₁ ≤ ξ Z := hξ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hZ_ge) hZ_ge
  have hwZ_lower : c + 2 * c * (Z - z₁) ≤ w Z := by dsimp only [ξ, c] at hξ_cmp ⊢; linarith
  have hwZ_upper : w Z ≤ Real.sqrt (Z + 1) + 1 := by
    dsimp only [w, u]
    have hr := airyLogDerivNeg_le_sqrt_add_one hZ_pos
    have hu_pos : 0 < Real.sqrt Z + 1 / (4 * Z) := by positivity
    linarith
  set A : ℝ := c / 2 * (Z + 1) + (2 * c)⁻¹
  have hsqrt_le : Real.sqrt (Z + 1) ≤ A := by
    refine Real.sqrt_le_iff.mpr ⟨by dsimp only [A]; positivity, ?_⟩
    have hdiff : A ^ 2 - (Z + 1) = (c / 2 * (Z + 1) - (2 * c)⁻¹) ^ 2 := by
      dsimp only [A]; field_simp [hc.ne']; ring
    linarith [sq_nonneg (c / 2 * (Z + 1) - (2 * c)⁻¹)]
  have hZ_rel : 3 * c * (Z - z₁) = c * (z₁ + 1) + c⁻¹ + 2 := by
    dsimp only [Z]; field_simp [hc.ne']; ring
  have hcontra : A + 1 < c + 2 * c * (Z - z₁) := by
    have hlin : 2 * (c + 2 * c * (Z - z₁) - (A + 1)) = 2 * c := by
      dsimp only [A]
      rw [show (2 * c)⁻¹ = c⁻¹ / 2 by field_simp [hc.ne'] ]
      linear_combination hZ_rel
    linarith
  linarith

/-- **Shifted Airy WKB ratio bound**: for `1 ≤ z₀` and `|δ| ≤ z₀ / 2`,
$\mathrm{Ai}(z_0 + \delta) \le \exp(2 \sqrt{z_0 + |\delta|} |\delta|) \mathrm{Ai}(z_0)$. -/
theorem airyAi_add_le_exp_mul_airyAi {z₀ δ : ℝ} (hz₀ : 1 ≤ z₀) (hδ : |δ| ≤ z₀ / 2) :
    airyAi (z₀ + δ) ≤ Real.exp (2 * Real.sqrt (z₀ + |δ|) * |δ|) * airyAi z₀ := by
  set K : ℝ := 2 * Real.sqrt (z₀ + |δ|)
  rcases le_or_gt 0 δ with hδ0 | hδ0
  · have hle : airyAi (z₀ + δ) ≤ airyAi z₀ :=
      strictAntiOn_airyAi_Ici.antitoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith))
        (by linarith)
    have hexp : 1 ≤ Real.exp (K * |δ|) := Real.one_le_exp (by dsimp only [K]; positivity)
    exact hle.trans (by nlinarith [airyAi_pos_of_nonneg (by linarith : 0 ≤ z₀)])
  · set z₁ : ℝ := z₀ + δ
    have habs : |δ| = -δ := abs_of_neg hδ0
    have hz₁_half : 1 / 2 ≤ z₁ := by dsimp only [z₁]; linarith [abs_le.mp hδ]
    let h : ℝ → ℝ := fun t ↦ Real.exp (K * t) * airyAi t
    have hh_mono : MonotoneOn h (Set.Icc z₁ z₀) :=
      monotoneOn_Icc_of_hasDerivAt_nonneg
        (f' := fun t ↦ Real.exp (K * t) * (K * airyAi t + deriv airyAi t))
        (fun t _ ↦ (((hasDerivAt_id' t).const_mul K).exp.mul
          (differentiable_airyAi t).hasDerivAt).congr_deriv (by ring))
        fun t ht ↦ by
          have ht_pos : 0 < t := by linarith [hz₁_half, ht.1]
          have hAi_pos : 0 < airyAi t := airyAi_pos_of_nonneg ht_pos.le
          have hr_lt : airyLogDerivNeg t < K := by
            have h1 := airyLogDerivNeg_lt_sqrt_add ht_pos
            have hsq_le : Real.sqrt t ≤ Real.sqrt (z₀ + |δ|) :=
              Real.sqrt_le_sqrt (by linarith [ht.2, abs_nonneg δ])
            have hsq_ge_one : 1 ≤ Real.sqrt (z₀ + |δ|) :=
              Real.one_le_sqrt.mpr (by linarith [abs_nonneg δ])
            have hinv_le : 1 / (4 * t) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity)]
              linarith [hz₁_half, ht.1]
            dsimp only [K]; linarith
          have heq : deriv airyAi t = -airyLogDerivNeg t * airyAi t := by
            rw [airyLogDerivNeg_def]; field_simp [hAi_pos.ne']
          have hsum_pos : 0 < K * airyAi t + deriv airyAi t := by rw [heq]; nlinarith
          exact mul_nonneg (Real.exp_pos _).le hsum_pos.le
    have hz₁_le : z₁ ≤ z₀ := by dsimp only [z₁]; linarith
    have hcmp : h z₁ ≤ h z₀ := hh_mono ⟨le_rfl, hz₁_le⟩ ⟨hz₁_le, le_rfl⟩ hz₁_le
    dsimp only [h] at hcmp
    have hmul := mul_le_mul_of_nonneg_left hcmp (Real.exp_pos (-K * z₁)).le
    have h1 : Real.exp (-K * z₁) * (Real.exp (K * z₁) * airyAi z₁) = airyAi z₁ := by
      rw [← mul_assoc, ← Real.exp_add, show -K * z₁ + K * z₁ = 0 by ring, Real.exp_zero, one_mul]
    have h2 : Real.exp (-K * z₁) * (Real.exp (K * z₀) * airyAi z₀) =
        Real.exp (K * |δ|) * airyAi z₀ := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; dsimp only [z₁]; rw [habs]; ring
    linarith

/-! ### 3. Explicit Iterated Derivatives (`m ≤ 6`) and 5th-Order Taylor Expansion -/

/-- Zeroth iterated derivative of `Real.airyAi`. -/
theorem iteratedDeriv_zero_airyAi (z : ℝ) : iteratedDeriv 0 airyAi z = airyAi z := by rfl

/-- First iterated derivative of `Real.airyAi`. -/
theorem iteratedDeriv_one_airyAi (z : ℝ) : iteratedDeriv 1 airyAi z = deriv airyAi z := by
  rw [iteratedDeriv_one]

/-- Second iterated derivative of `Real.airyAi`: $\mathrm{Ai}''(z) = z \mathrm{Ai}(z)$. -/
theorem iteratedDeriv_two_airyAi (z : ℝ) : iteratedDeriv 2 airyAi z = z * airyAi z := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_airyAi]

/-- Third iterated derivative of `Real.airyAi`:
$\mathrm{Ai}^{(3)}(z) = \mathrm{Ai}(z) + z \mathrm{Ai}'(z)$. -/
theorem iteratedDeriv_three_airyAi (z : ℝ) :
    iteratedDeriv 3 airyAi z = airyAi z + z * deriv airyAi z := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, funext iteratedDeriv_two_airyAi]
  exact (((hasDerivAt_id' z).mul (differentiable_airyAi z).hasDerivAt).congr_deriv (by ring)).deriv

/-- Fourth iterated derivative of `Real.airyAi`:
$\mathrm{Ai}^{(4)}(z) = z^2 \mathrm{Ai}(z) + 2 \mathrm{Ai}'(z)$. -/
theorem iteratedDeriv_four_airyAi (z : ℝ) :
    iteratedDeriv 4 airyAi z = z ^ 2 * airyAi z + 2 * deriv airyAi z := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, iteratedDeriv_succ, funext iteratedDeriv_three_airyAi]
  exact (((differentiable_airyAi z).hasDerivAt.add
    ((hasDerivAt_id' z).mul (hasDerivAt_deriv_airyAi z))).congr_deriv (by ring)).deriv

/-- Fifth iterated derivative of `Real.airyAi`:
$\mathrm{Ai}^{(5)}(z) = 4 z \mathrm{Ai}(z) + z^2 \mathrm{Ai}'(z)$. -/
theorem iteratedDeriv_five_airyAi (z : ℝ) :
    iteratedDeriv 5 airyAi z = 4 * z * airyAi z + z ^ 2 * deriv airyAi z := by
  rw [show (5 : ℕ) = 4 + 1 by rfl, iteratedDeriv_succ, funext iteratedDeriv_four_airyAi]
  exact ((((hasDerivAt_pow 2 z).mul (differentiable_airyAi z).hasDerivAt).add
    ((hasDerivAt_deriv_airyAi z).const_mul 2)).congr_deriv (by ring)).deriv

/-- Sixth iterated derivative of `Real.airyAi`:
$\mathrm{Ai}^{(6)}(z) = (z^3 + 4) \mathrm{Ai}(z) + 6 z \mathrm{Ai}'(z)$. -/
theorem iteratedDeriv_six_airyAi (z : ℝ) :
    iteratedDeriv 6 airyAi z = (z ^ 3 + 4) * airyAi z + 6 * z * deriv airyAi z := by
  rw [show (6 : ℕ) = 5 + 1 by rfl, iteratedDeriv_succ, funext iteratedDeriv_five_airyAi]
  have h1 := ((hasDerivAt_id' z).const_mul (4 : ℝ)).mul (differentiable_airyAi z).hasDerivAt
  have h2 := (hasDerivAt_pow 2 z).mul (hasDerivAt_deriv_airyAi z)
  exact ((h1.add h2).congr_deriv (by ring)).deriv

/-- Coefficient polynomial of `Real.airyAi z₀` in the 5th-order Taylor expansion of
`Real.airyAi (z₀ + δ)`. -/
def airyTaylorCos5 (z₀ δ : ℝ) : ℝ :=
  1 + z₀ / 2 * δ ^ 2 + 1 / 6 * δ ^ 3 + z₀ ^ 2 / 24 * δ ^ 4 + z₀ / 30 * δ ^ 5

/-- Definitional unfolding of `airyTaylorCos5`. -/
theorem airyTaylorCos5_def (z₀ δ : ℝ) :
    airyTaylorCos5 z₀ δ =
      1 + z₀ / 2 * δ ^ 2 + 1 / 6 * δ ^ 3 + z₀ ^ 2 / 24 * δ ^ 4 + z₀ / 30 * δ ^ 5 := by rfl

@[simp, grind =]
theorem airyTaylorCos5_zero (z₀ : ℝ) : airyTaylorCos5 z₀ 0 = 1 := by
  rw [airyTaylorCos5_def]; norm_num

/-- Coefficient polynomial of `deriv Real.airyAi z₀` in the 5th-order Taylor expansion of
`Real.airyAi (z₀ + δ)`. -/
def airyTaylorSin5 (z₀ δ : ℝ) : ℝ :=
  δ + z₀ / 6 * δ ^ 3 + 1 / 12 * δ ^ 4 + z₀ ^ 2 / 120 * δ ^ 5

/-- Definitional unfolding of `airyTaylorSin5`. -/
theorem airyTaylorSin5_def (z₀ δ : ℝ) :
    airyTaylorSin5 z₀ δ = δ + z₀ / 6 * δ ^ 3 + 1 / 12 * δ ^ 4 + z₀ ^ 2 / 120 * δ ^ 5 := by rfl

@[simp, grind =]
theorem airyTaylorSin5_zero (z₀ : ℝ) : airyTaylorSin5 z₀ 0 = 0 := by
  rw [airyTaylorSin5_def]; norm_num

/-- **Exact 5th-order Lagrange Taylor expansion of `Real.airyAi`**: for all `z₀ δ : ℝ`, there
exists `θ ∈ (0, 1)` such that `Ai(z₀ + δ)` equals
`airyTaylorCos5 z₀ δ * Ai(z₀) + airyTaylorSin5 z₀ δ * Ai'(z₀) + δ⁶ / 720 * Ai⁽⁶⁾(z₀ + θ * δ)`. -/
theorem exists_airyAi_add_eq_taylor5 (z₀ δ : ℝ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      airyAi (z₀ + δ) =
        airyTaylorCos5 z₀ δ * airyAi z₀ + airyTaylorSin5 z₀ δ * deriv airyAi z₀ +
          δ ^ 6 / 720 * iteratedDeriv 6 airyAi (z₀ + θ * δ) := by
  by_cases hδ : δ = 0
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [hδ]
  · have hne : z₀ ≠ z₀ + δ := fun heq ↦ hδ (by linarith)
    have hcd : ContDiffOn ℝ ((5 : ℕ) + 1) airyAi (uIcc z₀ (z₀ + δ)) :=
      contDiff_airyAi.contDiffOn.of_le (by simp)
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hcd
    have hu : UniqueDiffOn ℝ (uIcc z₀ (z₀ + δ)) := uniqueDiffOn_uIcc hne
    have hderiv_eq : ∀ k : ℕ,
        iteratedDerivWithin k airyAi (uIcc z₀ (z₀ + δ)) z₀ = iteratedDeriv k airyAi z₀ := fun k ↦ by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv hu
          (contDiff_airyAi.contDiffAt.of_le (by simp)) left_mem_uIcc]
    have htaylor : taylorWithinEval airyAi 5 (uIcc z₀ (z₀ + δ)) z₀ (z₀ + δ) =
        airyTaylorCos5 z₀ δ * airyAi z₀ + airyTaylorSin5 z₀ δ * deriv airyAi z₀ := by
      rw [taylor_within_apply]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        hderiv_eq, add_sub_cancel_left, smul_eq_mul, iteratedDeriv_zero_airyAi,
        iteratedDeriv_one_airyAi, iteratedDeriv_two_airyAi, iteratedDeriv_three_airyAi,
        iteratedDeriv_four_airyAi, iteratedDeriv_five_airyAi, Nat.factorial]
      rw [airyTaylorCos5_def, airyTaylorSin5_def]
      norm_num
      ring
    set θ : ℝ := (x' - z₀) / δ
    have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [θ]
      rcases lt_or_gt_of_ne hδ with hneg | hpos
      · rw [uIoo_of_gt (by linarith : z₀ + δ < z₀)] at hx'
        exact ⟨div_pos_of_neg_of_neg (by linarith [hx'.2]) hneg,
          (div_lt_one_of_neg hneg).mpr (by linarith [hx'.1])⟩
      · rw [uIoo_of_lt (by linarith : z₀ < z₀ + δ)] at hx'
        exact ⟨div_pos (by linarith [hx'.1]) hpos,
          (div_lt_one hpos).mpr (by linarith [hx'.2])⟩
    have hx'_eq : z₀ + θ * δ = x' := by dsimp only [θ]; field_simp [hδ]; ring
    refine ⟨θ, hθ_mem, ?_⟩
    rw [htaylor, add_sub_cancel_left,
      show (Nat.factorial (5 + 1) : ℝ) = 720 by norm_num] at hrem
    rw [hx'_eq]
    linarith

/-- **Bounded-argument 5th-order Taylor remainder bound**: for every `M : ℝ`, there exists `C > 0`
such that whenever `|z₀| ≤ M` and `|δ| ≤ 1`, the 5th-order Taylor remainder of `Real.airyAi` is at
most `C * |δ| ^ 6`. -/
theorem exists_abs_airyAi_sub_taylor5_le_of_abs_le (M : ℝ) :
    ∃ C > 0, ∀ {z₀ δ : ℝ}, |z₀| ≤ M → |δ| ≤ 1 →
      |airyAi (z₀ + δ) -
          (airyTaylorCos5 z₀ δ * airyAi z₀ + airyTaylorSin5 z₀ δ * deriv airyAi z₀)| ≤
        C * |δ| ^ 6 := by
  set R : ℝ := |M| + 1
  have hcont6 : Continuous (iteratedDeriv 6 airyAi) :=
    contDiff_airyAi.continuous_iteratedDeriv 6 (by simp)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := iteratedDeriv 6 airyAi) (s := Set.Icc (-R) R) hcont6.continuousOn
  refine ⟨(|B| + 1) / 720, by positivity, fun {z₀ δ} hz₀ hδ ↦ ?_⟩
  obtain ⟨θ, hθ, heq⟩ := exists_airyAi_add_eq_taylor5 z₀ δ
  have hdiff : airyAi (z₀ + δ) -
      (airyTaylorCos5 z₀ δ * airyAi z₀ + airyTaylorSin5 z₀ δ * deriv airyAi z₀) =
      δ ^ 6 / 720 * iteratedDeriv 6 airyAi (z₀ + θ * δ) := by linarith
  have hmem : z₀ + θ * δ ∈ Set.Icc (-R) R := by
    have hz₀_abs : |z₀| ≤ |M| := hz₀.trans (le_abs_self M)
    have hθδ : |θ * δ| ≤ 1 := by
      rw [abs_mul, abs_of_pos hθ.1]
      exact (mul_le_mul hθ.2.le hδ (abs_nonneg δ) zero_le_one).trans_eq (one_mul 1)
    dsimp only [R]
    exact ⟨by linarith [(abs_le.mp hz₀_abs).1, (abs_le.mp hθδ).1],
      by linarith [(abs_le.mp hz₀_abs).2, (abs_le.mp hθδ).2]⟩
  have h6 : |iteratedDeriv 6 airyAi (z₀ + θ * δ)| ≤ |B| + 1 := by
    have hb := hB (z₀ + θ * δ) hmem
    rw [Real.norm_eq_abs] at hb
    linarith [le_abs_self B]
  rw [hdiff, abs_mul, abs_div, abs_pow, show |(720 : ℝ)| = 720 by norm_num]
  calc
    |δ| ^ 6 / 720 * |iteratedDeriv 6 airyAi (z₀ + θ * δ)|
      ≤ |δ| ^ 6 / 720 * (|B| + 1) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (|B| + 1) / 720 * |δ| ^ 6 := by ring

/-- **Large-argument 5th-order Taylor remainder bound**: for `2 ≤ z₀`, `|δ| ≤ 1`, and
`√(z₀ + 1) * |δ| ≤ 1`, the 5th-order Taylor remainder of `Real.airyAi` is bounded by
`z₀ ^ 3 * |δ| ^ 6 * Real.airyAi z₀`. -/
theorem abs_airyAi_sub_taylor5_le_of_two_le {z₀ δ : ℝ} (hz₀ : 2 ≤ z₀) (hδ : |δ| ≤ 1)
    (hprod : Real.sqrt (z₀ + 1) * |δ| ≤ 1) :
    |airyAi (z₀ + δ) -
        (airyTaylorCos5 z₀ δ * airyAi z₀ + airyTaylorSin5 z₀ δ * deriv airyAi z₀)| ≤
      z₀ ^ 3 * |δ| ^ 6 * airyAi z₀ := by
  obtain ⟨θ, hθ, heq⟩ := exists_airyAi_add_eq_taylor5 z₀ δ
  have hdiff : airyAi (z₀ + δ) -
      (airyTaylorCos5 z₀ δ * airyAi z₀ + airyTaylorSin5 z₀ δ * deriv airyAi z₀) =
      δ ^ 6 / 720 * iteratedDeriv 6 airyAi (z₀ + θ * δ) := by linarith
  set z : ℝ := z₀ + θ * δ
  have hθδ_le : |θ * δ| ≤ |δ| := by
    rw [abs_mul, abs_of_pos hθ.1]
    exact (mul_le_mul_of_nonneg_right hθ.2.le (abs_nonneg δ)).trans_eq (one_mul _)
  have hθδ_one : |θ * δ| ≤ 1 := hθδ_le.trans hδ
  have hz_ge_one : 1 ≤ z := by dsimp only [z]; linarith [(abs_le.mp hθδ_one).1]
  have hz_le : z ≤ 3 / 2 * z₀ := by dsimp only [z]; linarith [(abs_le.mp hθδ_one).2]
  have hAi_z_pos : 0 < airyAi z := airyAi_pos_of_nonneg (by linarith)
  have hsqrt_z : Real.sqrt z ≤ z := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hr_le : airyLogDerivNeg z ≤ 5 / 4 * z := by
    have h1 := (airyLogDerivNeg_lt_sqrt_add (by linarith : 0 < z)).le
    have h2 : 1 / (4 * z) ≤ 1 / 4 * z := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hderiv6_le : |iteratedDeriv 6 airyAi z| ≤ 13 * z₀ ^ 3 * airyAi z := by
    rw [iteratedDeriv_six_airyAi]
    have hder_eq : deriv airyAi z = -airyLogDerivNeg z * airyAi z := by
      rw [airyLogDerivNeg_def]; field_simp [hAi_z_pos.ne']
    rw [hder_eq]
    have htri : |(z ^ 3 + 4) * airyAi z + 6 * z * (-airyLogDerivNeg z * airyAi z)| ≤
        ((z ^ 3 + 4) + 6 * z * airyLogDerivNeg z) * airyAi z := by
      refine (abs_add_le _ _).trans ?_
      have hr_pos : 0 < airyLogDerivNeg z := airyLogDerivNeg_pos (by linarith)
      rw [abs_of_pos (by positivity : 0 < (z ^ 3 + 4) * airyAi z),
        show 6 * z * (-airyLogDerivNeg z * airyAi z) =
          -(6 * z * airyLogDerivNeg z * airyAi z) by ring,
        abs_neg, abs_of_pos (by positivity)]
      linarith
    refine htri.trans (mul_le_mul_of_nonneg_right ?_ hAi_z_pos.le)
    have hz3 : z ^ 3 ≤ 27 / 8 * z₀ ^ 3 := by
      have hp := pow_le_pow_left₀ (by linarith) hz_le 3
      linarith [show (3 / 2 * z₀) ^ 3 = 27 / 8 * z₀ ^ 3 by ring]
    have hz0_3 : 8 ≤ z₀ ^ 3 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hz₀ 3
      linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
    have hz2 : 6 * z * airyLogDerivNeg z ≤ 135 / 16 * z₀ ^ 3 := by
      have h6z : 6 * z * airyLogDerivNeg z ≤ 15 / 2 * z ^ 2 := by nlinarith
      have hsq : z ^ 2 ≤ 9 / 4 * z₀ ^ 2 := by nlinarith
      have h23 : z₀ ^ 2 ≤ 1 / 2 * z₀ ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_right hz₀ (sq_nonneg z₀)
        have heq : z₀ * z₀ ^ 2 = z₀ ^ 3 := by ring
        linarith
      linarith
    linarith
  have hexp2_le : Real.exp 2 ≤ 16 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [add_one_le_exp (-1 / 2 : ℝ)]
    have hpow4 : (1 / 16 : ℝ) ≤ Real.exp (-1 / 2) ^ 4 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf 4
      linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
    have hprod_exp : Real.exp 2 * Real.exp (-1 / 2) ^ 4 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (2 : ℝ)]
  have hAi_ratio : airyAi z ≤ 16 * airyAi z₀ := by
    have hrat := airyAi_add_le_exp_mul_airyAi (z₀ := z₀) (δ := θ * δ) (by linarith)
      (by linarith)
    have hexp_arg : 2 * Real.sqrt (z₀ + |θ * δ|) * |θ * δ| ≤ 2 := by
      have hsq : Real.sqrt (z₀ + |θ * δ|) ≤ Real.sqrt (z₀ + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      have hm := mul_le_mul hsq hθδ_le (abs_nonneg _) (Real.sqrt_nonneg _)
      linarith
    exact hrat.trans (mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr hexp_arg).trans hexp2_le)
      (airyAi_pos_of_nonneg (by linarith : 0 ≤ z₀)).le)
  rw [hdiff, abs_mul, abs_div, abs_pow, show |(720 : ℝ)| = 720 by norm_num]
  have hAi_z0_pos : 0 < airyAi z₀ := airyAi_pos_of_nonneg (by linarith)
  calc
    |δ| ^ 6 / 720 * |iteratedDeriv 6 airyAi z|
      ≤ |δ| ^ 6 / 720 * (13 * z₀ ^ 3 * (16 * airyAi z₀)) :=
        mul_le_mul_of_nonneg_left
          (hderiv6_le.trans (mul_le_mul_of_nonneg_left hAi_ratio (by positivity))) (by positivity)
    _ = (208 / 720 : ℝ) * (z₀ ^ 3 * |δ| ^ 6 * airyAi z₀) := by ring
    _ ≤ z₀ ^ 3 * |δ| ^ 6 * airyAi z₀ := by
        have hpos : 0 ≤ z₀ ^ 3 * |δ| ^ 6 * airyAi z₀ := by positivity
        linarith

end AiryToolkit

/-! ### 4. Scale Parameter `B` and Product Asymptotics (`tildeS` and `hatS`) -/

/-- The Airy spatial scale parameter $B = (2 / (k - 1))^{1/3}$ for $k$-ary relaxed trees. -/
def airyScaleB (k : ℕ) : ℝ := (2 / ((k : ℝ) - 1)) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `airyScaleB`. -/
theorem airyScaleB_def (k : ℕ) : airyScaleB k = (2 / ((k : ℝ) - 1)) ^ (1 / 3 : ℝ) := by rfl

/-- Specialization of `airyScaleB` at `k = 2`: $B = 2^{1/3}$. -/
@[simp, grind =]
theorem airyScaleB_two : airyScaleB 2 = (2 : ℝ) ^ (1 / 3 : ℝ) := by
  rw [airyScaleB_def]; norm_num

/-- Strict positivity `0 < airyScaleB k` for every arity `k ≥ 2`. -/
theorem airyScaleB_pos {k : ℕ} (hk : 2 ≤ k) : 0 < airyScaleB k := by
  rw [airyScaleB_def]
  have hk1 : 0 < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  exact Real.rpow_pos_of_pos (div_pos zero_lt_two hk1) _

/-- Cube identity $B^3 (k - 1) = 2$ for every arity $k \ge 2$. -/
theorem airyScaleB_pow_three_mul {k : ℕ} (hk : 2 ≤ k) :
    airyScaleB k ^ 3 * ((k : ℝ) - 1) = 2 := by
  rw [airyScaleB_def]
  have hk1 : 0 < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
    show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one, div_mul_cancel₀ _ hk1.ne']

/-- Stretched-exponential exponent identity rewriting $3 a_1 (k n)^{1/3} / B$ as
$3 (k (k - 1) / 2)^{1/3} a_1 n^{1/3}$ for $k \ge 2$. -/
theorem three_mul_airyLargestRoot_mul_rpow_div_airyScaleB {k n : ℕ} (hk : 2 ≤ k) :
    3 * airyLargestRoot * ((k * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k =
      3 * ((k : ℝ) * ((k : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) * airyLargestRoot *
        (n : ℝ) ^ (1 / 3 : ℝ) := by
  rw [airyScaleB_def, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg n)]
  have hk1 : 0 < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hdiv : (k : ℝ) ^ (1 / 3 : ℝ) / (2 / ((k : ℝ) - 1)) ^ (1 / 3 : ℝ) =
      ((k : ℝ) * ((k : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) := by
    rw [← Real.div_rpow (Nat.cast_nonneg k) (by positivity)]
    congr 1; field_simp [hk1.ne']
  calc
    3 * airyLargestRoot * ((k : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) /
        (2 / ((k : ℝ) - 1)) ^ (1 / 3 : ℝ)
      = 3 * ((k : ℝ) ^ (1 / 3 : ℝ) / (2 / ((k : ℝ) - 1)) ^ (1 / 3 : ℝ)) *
          airyLargestRoot * (n : ℝ) ^ (1 / 3 : ℝ) := by ring
    _ = 3 * ((k : ℝ) * ((k : ℝ) - 1) / 2) ^ (1 / 3 : ℝ) * airyLargestRoot *
          (n : ℝ) ^ (1 / 3 : ℝ) := by rw [hdiv]

/-- Lower step-multiplier sequence
$\tilde{s}_i = k (1 + a_1 / (B i^{2/3}) + (7k - 6) / (6i) - i^{-7/6})$. -/
def tildeS (k i : ℕ) : ℝ :=
  (k : ℝ) * (1 + airyLargestRoot / (airyScaleB k * (i : ℝ) ^ (2 / 3 : ℝ)) +
    (7 * (k : ℝ) - 6) / (6 * (i : ℝ)) - 1 / (i : ℝ) ^ (7 / 6 : ℝ))

/-- Definitional unfolding of `tildeS`. -/
theorem tildeS_def (k i : ℕ) :
    tildeS k i =
      (k : ℝ) * (1 + airyLargestRoot / (airyScaleB k * (i : ℝ) ^ (2 / 3 : ℝ)) +
        (7 * (k : ℝ) - 6) / (6 * (i : ℝ)) - 1 / (i : ℝ) ^ (7 / 6 : ℝ)) := by rfl

/-- Upper step-multiplier sequence
$\hat{s}_i = k (1 + a_1 / (B i^{2/3}) + (7k - 6) / (6i) + i^{-7/6})$. -/
def hatS (k i : ℕ) : ℝ :=
  (k : ℝ) * (1 + airyLargestRoot / (airyScaleB k * (i : ℝ) ^ (2 / 3 : ℝ)) +
    (7 * (k : ℝ) - 6) / (6 * (i : ℝ)) + 1 / (i : ℝ) ^ (7 / 6 : ℝ))

/-- Definitional unfolding of `hatS`. -/
theorem hatS_def (k i : ℕ) :
    hatS k i =
      (k : ℝ) * (1 + airyLargestRoot / (airyScaleB k * (i : ℝ) ^ (2 / 3 : ℝ)) +
        (7 * (k : ℝ) - 6) / (6 * (i : ℝ)) + 1 / (i : ℝ) ^ (7 / 6 : ℝ)) := by rfl

/-- Pointwise comparison `tildeS k i ≤ hatS k i` for all `k i : ℕ`. -/
theorem tildeS_le_hatS (k i : ℕ) : tildeS k i ≤ hatS k i := by
  rw [tildeS_def, hatS_def]
  have hdiff : hatS k i - tildeS k i = 2 * (k : ℝ) / (i : ℝ) ^ (7 / 6 : ℝ) := by
    rw [tildeS_def, hatS_def]; ring
  have hnn : 0 ≤ 2 * (k : ℝ) / (i : ℝ) ^ (7 / 6 : ℝ) :=
    div_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg i) _)
  linarith [ tildeS_def k i, hatS_def k i, hdiff ]

/-- Mean-value telescoping comparison for sums of an antitone derivative `f = G'` on `(0, ∞)`. -/
private lemma sum_Icc_antitone_bounds {G f : ℝ → ℝ}
    (hG : ∀ x > 0, HasDerivAt G (f x) x)
    (hf : AntitoneOn f (Set.Ioi 0)) {i₀ N : ℕ} (hi₀ : 1 ≤ i₀) (hN : i₀ ≤ N) :
    G (N + 1 : ℕ) - G i₀ ≤ ∑ i ∈ Finset.Icc i₀ N, f i ∧
      ∑ i ∈ Finset.Icc i₀ N, f i ≤ f i₀ + G N - G i₀ := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      f (m + 1 : ℕ) ≤ G (m + 1 : ℕ) - G m ∧ G (m + 1 : ℕ) - G m ≤ f m := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
    have hcont : ContinuousOn G (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
      fun x hx ↦ (hG x (hm_pos.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G f hlt hcont fun x hx ↦
      hG x (hm_pos.trans hx.1)
    rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, div_one] at hslope
    exact ⟨hslope ▸ hf (mem_Ioi.mpr (hm_pos.trans hc.1))
        (mem_Ioi.mpr (hm_pos.trans hlt)) hc.2.le,
      hslope ▸ hf (mem_Ioi.mpr hm_pos) (mem_Ioi.mpr (hm_pos.trans hc.1)) hc.1.le⟩
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    exact ⟨(hstep i₀ hi₀).2, by linarith⟩
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : i₀ ≤ m + 1)]
    exact ⟨by linarith [ih.1, (hstep (m + 1) (by omega)).2],
      by linarith [ih.2, (hstep m (by omega)).1]⟩

/-- Partial-sum asymptotics for `i^(-7/6)`, `i^(-2/3)`, and `i⁻¹` on `Finset.Icc i₀ N`. -/
private lemma sum_Icc_power_approximations {i₀ N : ℕ} (hi₀ : 1 ≤ i₀) (hN : i₀ ≤ N) :
    ∑ i ∈ Finset.Icc i₀ N, (i : ℝ) ^ (-7 / 6 : ℝ) ≤ 7 ∧
      |(∑ i ∈ Finset.Icc i₀ N, (i : ℝ) ^ (-2 / 3 : ℝ)) - 3 * (N : ℝ) ^ (1 / 3 : ℝ)| ≤
        1 + 3 * (i₀ : ℝ) ^ (1 / 3 : ℝ) ∧
      |(∑ i ∈ Finset.Icc i₀ N, (i : ℝ)⁻¹) - Real.log (N : ℝ)| ≤ 1 + Real.log (i₀ : ℝ) := by
  have hi₀_one : 1 ≤ (i₀ : ℝ) := Nat.one_le_cast.mpr hi₀
  have hb76 := sum_Icc_antitone_bounds
    (G := fun x ↦ -6 * x ^ (-1 / 6 : ℝ)) (f := fun x ↦ x ^ (-7 / 6 : ℝ))
    (fun x hx ↦ (((Real.hasDerivAt_rpow_const (p := (-1 / 6 : ℝ))
      (Or.inl hx.ne')).const_mul (-6)).congr_deriv (by norm_num; ring)))
    (fun _ hx _ _ hxy ↦ Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)) hi₀ hN
  have hb23 := sum_Icc_antitone_bounds
    (G := fun x ↦ 3 * x ^ (1 / 3 : ℝ)) (f := fun x ↦ x ^ (-2 / 3 : ℝ))
    (fun x hx ↦ (((Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ))
      (Or.inl hx.ne')).const_mul 3).congr_deriv (by norm_num; ring)))
    (fun _ hx _ _ hxy ↦ Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)) hi₀ hN
  have hbinv := sum_Icc_antitone_bounds (G := Real.log) (f := fun x ↦ x⁻¹)
    (fun x hx ↦ Real.hasDerivAt_log hx.ne') (fun _ hx _ _ hxy ↦ inv_anti₀ hx hxy) hi₀ hN
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Real.rpow_le_one_of_one_le_of_nonpos hi₀_one (by norm_num : (-7 / 6 : ℝ) ≤ 0)
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos hi₀_one (by norm_num : (-1 / 6 : ℝ) ≤ 0)
    have h3 : 0 ≤ (N : ℝ) ^ (-1 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    linarith [hb76.2]
  · have h1 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast Nat.le_succ N) (by norm_num)
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos hi₀_one (by norm_num : (-2 / 3 : ℝ) ≤ 0)
    have h3 : 0 ≤ (i₀ : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg i₀) _
    exact abs_le.mpr ⟨by linarith [hb23.1], by linarith [hb23.2]⟩
  · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (hi₀.trans hN)
    have h1 : Real.log (N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log hN_pos (by exact_mod_cast Nat.le_succ N)
    have h2 : (i₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hi₀_one
    have h3 : 0 ≤ Real.log (i₀ : ℝ) := Real.log_nonneg hi₀_one
    exact abs_le.mpr ⟨by linarith [hbinv.1], by linarith [hbinv.2]⟩

/-- Elementary quadratic bound `|log(1 + u) - u| ≤ 2 * u ^ 2` for `|u| ≤ 1 / 2`. -/
private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hu_bounds := abs_le.mp hu
  have h1u_pos : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) - u ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
  have hlow_inv : Real.log (1 + u)⁻¹ ≤ (1 + u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
  rw [Real.log_inv] at hlow_inv
  have hlow1 : u / (1 + u) ≤ Real.log (1 + u) := by
    have heq : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [h1u_pos.ne']; ring
    linarith
  have hlow2 : u - 2 * u ^ 2 ≤ u / (1 + u) := by
    have hdiff : u / (1 + u) - (u - 2 * u ^ 2) = u ^ 2 * (1 + 2 * u) / (1 + u) := by
      field_simp [h1u_pos.ne']; ring
    have hnn : 0 ≤ u ^ 2 * (1 + 2 * u) / (1 + u) :=
      div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) h1u_pos.le
    linarith
  exact abs_le.mpr ⟨by linarith, hup.trans (by positivity)⟩

/-- Uniform logarithmic sum approximation for sequences of the form
$1 + \alpha i^{-2/3} + \beta i^{-1} + \sigma i^{-7/6}$ with $|\sigma| \le 1$. -/
private lemma abs_sum_log_step_sub_le (α β : ℝ) :
    let M : ℝ := |α| + |β| + 1
    let i₀ : ℕ := (Nat.ceil (2 * M) + 1) ^ 3
    ∃ B ≥ 0, ∀ {σ : ℝ}, |σ| ≤ 1 →
      (∀ i ≥ i₀, |α / (i : ℝ) ^ (2 / 3 : ℝ) + β / (i : ℝ) + σ / (i : ℝ) ^ (7 / 6 : ℝ)| ≤ 1 / 2) ∧
      ∀ N ≥ i₀,
        |(∑ i ∈ Finset.Icc i₀ N,
            Real.log (1 + (α / (i : ℝ) ^ (2 / 3 : ℝ) + β / (i : ℝ) + σ / (i : ℝ) ^ (7 / 6 : ℝ)))) -
          (3 * α * (N : ℝ) ^ (1 / 3 : ℝ) + β * Real.log (N : ℝ))| ≤ B := by
  intro M i₀
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  set m : ℕ := Nat.ceil (2 * M) + 1
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hi₀_ge_one : 1 ≤ i₀ := Nat.one_le_pow 3 m hm_pos
  have hi₀_rpow : (i₀ : ℝ) ^ (-2 / 3 : ℝ) ≤ 1 / (2 * M) := by
    have heq : (i₀ : ℝ) ^ (-2 / 3 : ℝ) = ((m : ℝ) ^ 2)⁻¹ := by
      dsimp only [i₀]
      rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg m),
        show (3 : ℕ) * (-2 / 3 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (Nat.cast_nonneg m),
        Real.rpow_natCast]
    rw [heq, one_div]
    refine inv_anti₀ (by positivity) ?_
    have hm_gt : 2 * M < (m : ℝ) := by dsimp only [m]; push_cast; linarith [Nat.le_ceil (2 * M)]
    have hm1 : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos
    nlinarith
  have hu_le : ∀ {σ : ℝ}, |σ| ≤ 1 → ∀ i ≥ i₀,
      |α / (i : ℝ) ^ (2 / 3 : ℝ) + β / (i : ℝ) + σ / (i : ℝ) ^ (7 / 6 : ℝ)| ≤
        M * (i : ℝ) ^ (-2 / 3 : ℝ) := by
    intro σ hσ i hi
    have hx1 : 1 ≤ (i : ℝ) := Nat.one_le_cast.mpr (hi₀_ge_one.trans hi)
    have hx_pos : 0 < (i : ℝ) := by linarith
    have hr1 : ((i : ℝ) ^ (2 / 3 : ℝ))⁻¹ = (i : ℝ) ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_neg hx_pos.le]; norm_num
    have hr2 : (i : ℝ)⁻¹ ≤ (i : ℝ) ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hr3 : ((i : ℝ) ^ (7 / 6 : ℝ))⁻¹ ≤ (i : ℝ) ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_neg hx_pos.le]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    simp only [abs_div, abs_of_pos (Real.rpow_pos_of_pos hx_pos _), abs_of_pos hx_pos]
    have hα : |α| / (i : ℝ) ^ (2 / 3 : ℝ) = |α| * (i : ℝ) ^ (-2 / 3 : ℝ) := by
      rw [div_eq_mul_inv, hr1]
    have hβ : |β| / (i : ℝ) ≤ |β| * (i : ℝ) ^ (-2 / 3 : ℝ) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hr2 (abs_nonneg β)
    have hσ' : |σ| / (i : ℝ) ^ (7 / 6 : ℝ) ≤ 1 * (i : ℝ) ^ (-2 / 3 : ℝ) := by
      rw [div_eq_mul_inv]; exact mul_le_mul hσ hr3 (by positivity) zero_le_one
    dsimp only [M]; linarith
  set B : ℝ := 14 * M ^ 2 + |α| * (1 + 3 * (i₀ : ℝ) ^ (1 / 3 : ℝ)) +
    |β| * (1 + Real.log (i₀ : ℝ)) + 7
  refine ⟨B, by
    dsimp only [B]
    have hlog0 : 0 ≤ Real.log (i₀ : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hi₀_ge_one)
    positivity, fun {σ} hσ ↦ ?_⟩
  have hu_half : ∀ i ≥ i₀,
      |α / (i : ℝ) ^ (2 / 3 : ℝ) + β / (i : ℝ) + σ / (i : ℝ) ^ (7 / 6 : ℝ)| ≤ 1 / 2 := by
    intro i hi
    have hmono : (i : ℝ) ^ (-2 / 3 : ℝ) ≤ (i₀ : ℝ) ^ (-2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hi₀_ge_one) (Nat.cast_le.mpr hi) (by norm_num)
    have h1 := (hu_le hσ i hi).trans (mul_le_mul_of_nonneg_left (hmono.trans hi₀_rpow) hM_pos.le)
    exact h1.trans_eq (by field_simp [hM_pos.ne'])
  refine ⟨hu_half, fun N hN ↦ ?_⟩
  obtain ⟨hsum76, hsum23, hsum_inv⟩ := sum_Icc_power_approximations hi₀_ge_one hN
  let uTerm : ℕ → ℝ := fun i ↦
    α / (i : ℝ) ^ (2 / 3 : ℝ) + β / (i : ℝ) + σ / (i : ℝ) ^ (7 / 6 : ℝ)
  have hquad : |(∑ i ∈ Finset.Icc i₀ N, (Real.log (1 + uTerm i) - uTerm i))| ≤ 14 * M ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ i ∈ Finset.Icc i₀ N,
        |Real.log (1 + uTerm i) - uTerm i| ≤ 2 * M ^ 2 * (i : ℝ) ^ (-7 / 6 : ℝ) := by
      intro i hi
      have hi_ge : i₀ ≤ i := (Finset.mem_Icc.mp hi).1
      have hx1 : 1 ≤ (i : ℝ) := Nat.one_le_cast.mpr (hi₀_ge_one.trans hi_ge)
      have hlog_le := abs_log_one_add_sub_le (hu_half i hi_ge)
      have hsq : uTerm i ^ 2 ≤ (M * (i : ℝ) ^ (-2 / 3 : ℝ)) ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg (mul_nonneg hM_pos.le (Real.rpow_nonneg (Nat.cast_nonneg i) _))]
        exact hu_le hσ i hi_ge
      have hrpow_sq : ((i : ℝ) ^ (-2 / 3 : ℝ)) ^ 2 = (i : ℝ) ^ (-4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg i)]; norm_num
      have hrpow_le : (i : ℝ) ^ (-4 / 3 : ℝ) ≤ (i : ℝ) ^ (-7 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hu_sq : uTerm i ^ 2 ≤ M ^ 2 * (i : ℝ) ^ (-7 / 6 : ℝ) := by
        calc
          uTerm i ^ 2 ≤ M ^ 2 * ((i : ℝ) ^ (-2 / 3 : ℝ)) ^ 2 := by linarith [hsq]
          _ = M ^ 2 * (i : ℝ) ^ (-4 / 3 : ℝ) := by rw [hrpow_sq]
          _ ≤ M ^ 2 * (i : ℝ) ^ (-7 / 6 : ℝ) := mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg M)
      linarith
    calc
      ∑ i ∈ Finset.Icc i₀ N, |Real.log (1 + uTerm i) - uTerm i|
        ≤ ∑ i ∈ Finset.Icc i₀ N, 2 * M ^ 2 * (i : ℝ) ^ (-7 / 6 : ℝ) := Finset.sum_le_sum hpt
      _ = 2 * M ^ 2 * ∑ i ∈ Finset.Icc i₀ N, (i : ℝ) ^ (-7 / 6 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 14 * M ^ 2 := by nlinarith
  have hsum_u : ∑ i ∈ Finset.Icc i₀ N, uTerm i =
      α * (∑ i ∈ Finset.Icc i₀ N, (i : ℝ) ^ (-2 / 3 : ℝ)) +
        β * (∑ i ∈ Finset.Icc i₀ N, (i : ℝ)⁻¹) +
        σ * (∑ i ∈ Finset.Icc i₀ N, (i : ℝ) ^ (-7 / 6 : ℝ)) := by
    have hcongr : ∑ i ∈ Finset.Icc i₀ N, uTerm i =
        ∑ i ∈ Finset.Icc i₀ N,
          (α * (i : ℝ) ^ (-2 / 3 : ℝ) + β * (i : ℝ)⁻¹ + σ * (i : ℝ) ^ (-7 / 6 : ℝ)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hx_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (hi₀_ge_one.trans (Finset.mem_Icc.mp hi).1)
      dsimp only [uTerm]
      rw [show (-2 / 3 : ℝ) = -(2 / 3) by norm_num, Real.rpow_neg hx_pos.le,
        show (-7 / 6 : ℝ) = -(7 / 6) by norm_num, Real.rpow_neg hx_pos.le]
      ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsplit : (∑ i ∈ Finset.Icc i₀ N, Real.log (1 + uTerm i)) -
      (3 * α * (N : ℝ) ^ (1 / 3 : ℝ) + β * Real.log (N : ℝ)) =
      (∑ i ∈ Finset.Icc i₀ N, (Real.log (1 + uTerm i) - uTerm i)) +
        α * ((∑ i ∈ Finset.Icc i₀ N, (i : ℝ) ^ (-2 / 3 : ℝ)) - 3 * (N : ℝ) ^ (1 / 3 : ℝ)) +
        β * ((∑ i ∈ Finset.Icc i₀ N, (i : ℝ)⁻¹) - Real.log (N : ℝ)) +
        σ * (∑ i ∈ Finset.Icc i₀ N, (i : ℝ) ^ (-7 / 6 : ℝ)) := by
    rw [Finset.sum_sub_distrib, hsum_u]; ring
  rw [hsplit]
  have hsum76_nn : 0 ≤ ∑ i ∈ Finset.Icc i₀ N, (i : ℝ) ^ (-7 / 6 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg i) _
  have h4 : |σ| * |∑ i ∈ Finset.Icc i₀ N, (i : ℝ) ^ (-7 / 6 : ℝ)| ≤ 7 := by
    rw [abs_of_nonneg hsum76_nn]
    exact (mul_le_mul hσ hsum76 hsum76_nn zero_le_one).trans_eq (one_mul 7)
  refine ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
  simp only [abs_mul]
  dsimp only [B]
  linarith [mul_le_mul_of_nonneg_left hsum23 (abs_nonneg α),
    mul_le_mul_of_nonneg_left hsum_inv (abs_nonneg β)]

/-- **Two-sided partial-product asymptotics for `tildeS` and `hatS`**: for every arity `k ≥ 2`,
there exist a cutoff `i₀ ≥ 1` and constants `0 < c₁ ≤ c₂` such that both `tildeS k i` and
`hatS k i` are strictly positive for all `i ≥ i₀` and, for all `N ≥ i₀`, both
`∏ i ∈ Finset.Icc i₀ N, tildeS k i` and `∏ i ∈ Finset.Icc i₀ N, hatS k i` lie in
`[c₁ * F N, c₂ * F N]` where
$F(N) = k^N \exp(3 a_1 N^{1/3} / B) N^{(7k - 6) / 6}$. -/
theorem exists_prod_tildeS_hatS_bounds {k : ℕ} (hk : 2 ≤ k) :
    ∃ i₀ ≥ 1, ∃ c₁ > 0, ∃ c₂ ≥ c₁,
      (∀ i ≥ i₀, 0 < tildeS k i ∧ 0 < hatS k i) ∧
      ∀ N ≥ i₀,
        (∏ i ∈ Finset.Icc i₀ N, tildeS k i) ∈ Set.Icc
          (c₁ * ((k : ℝ) ^ N *
            Real.exp (3 * airyLargestRoot * (N : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
            (N : ℝ) ^ ((7 * (k : ℝ) - 6) / 6)))
          (c₂ * ((k : ℝ) ^ N *
            Real.exp (3 * airyLargestRoot * (N : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
            (N : ℝ) ^ ((7 * (k : ℝ) - 6) / 6))) ∧
        (∏ i ∈ Finset.Icc i₀ N, hatS k i) ∈ Set.Icc
          (c₁ * ((k : ℝ) ^ N *
            Real.exp (3 * airyLargestRoot * (N : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
            (N : ℝ) ^ ((7 * (k : ℝ) - 6) / 6)))
          (c₂ * ((k : ℝ) ^ N *
            Real.exp (3 * airyLargestRoot * (N : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
            (N : ℝ) ^ ((7 * (k : ℝ) - 6) / 6))) := by
  let F : ℕ → ℝ := fun N ↦
    (k : ℝ) ^ N *
      Real.exp (3 * airyLargestRoot * (N : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k) *
      (N : ℝ) ^ ((7 * (k : ℝ) - 6) / 6)
  set α : ℝ := airyLargestRoot / airyScaleB k
  set β : ℝ := (7 * (k : ℝ) - 6) / 6
  set M : ℝ := |α| + |β| + 1
  set i₀ : ℕ := (Nat.ceil (2 * M) + 1) ^ 3
  have hi₀ : 1 ≤ i₀ := Nat.one_le_pow 3 _ (by omega)
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨B, _, hB_spec⟩ := abs_sum_log_step_sub_le α β
  set c₁ : ℝ := Real.exp (-B) / (k : ℝ) ^ (i₀ - 1)
  set c₂ : ℝ := Real.exp B / (k : ℝ) ^ (i₀ - 1)
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₁₂ : c₁ ≤ c₂ := by
    dsimp only [c₁, c₂]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  let stepFn : ℝ → ℕ → ℝ := fun σ i ↦
    (k : ℝ) * (1 + (α / (i : ℝ) ^ (2 / 3 : ℝ) + β / (i : ℝ) + σ / (i : ℝ) ^ (7 / 6 : ℝ)))
  have hmain : ∀ σ : ℝ, |σ| ≤ 1 →
      (∀ i ≥ i₀, 0 < stepFn σ i) ∧
      ∀ N ≥ i₀, (∏ i ∈ Finset.Icc i₀ N, stepFn σ i) ∈ Set.Icc (c₁ * F N) (c₂ * F N) := by
    intro σ hσ
    obtain ⟨hu_half, hsum_bound⟩ := hB_spec hσ
    have hfactor_pos : ∀ i ≥ i₀,
        0 < 1 + (α / (i : ℝ) ^ (2 / 3 : ℝ) + β / (i : ℝ) + σ / (i : ℝ) ^ (7 / 6 : ℝ)) :=
      fun i hi ↦ by linarith [(abs_le.mp (hu_half i hi)).1]
    refine ⟨fun i hi ↦ mul_pos hk_pos (hfactor_pos i hi), fun N hN ↦ ?_⟩
    have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (hi₀.trans hN)
    have hpow_k : (k : ℝ) ^ (N + 1 - i₀) = (k : ℝ) ^ N / (k : ℝ) ^ (i₀ - 1) := by
      rw [eq_div_iff (pow_ne_zero _ hk_pos.ne'), ← pow_add]; congr 1; omega
    have hprod_eq : ∏ i ∈ Finset.Icc i₀ N, stepFn σ i =
        ((k : ℝ) ^ N / (k : ℝ) ^ (i₀ - 1)) *
          Real.exp (∑ i ∈ Finset.Icc i₀ N, Real.log
            (1 + (α / (i : ℝ) ^ (2 / 3 : ℝ) + β / (i : ℝ) + σ / (i : ℝ) ^ (7 / 6 : ℝ)))) := by
      dsimp only [stepFn]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, hpow_k, Real.exp_sum]
      congr 1
      exact Finset.prod_congr rfl fun i hi ↦
        (Real.exp_log (hfactor_pos i (Finset.mem_Icc.mp hi).1)).symm
    have hF_eq : F N = (k : ℝ) ^ N *
        Real.exp (3 * α * (N : ℝ) ^ (1 / 3 : ℝ) + β * Real.log (N : ℝ)) := by
      dsimp only [F, α, β]
      rw [Real.exp_add, mul_comm ((7 * (k : ℝ) - 6) / 6) (Real.log (N : ℝ)),
        ← Real.rpow_def_of_pos hN_pos]
      have hexp_eq : 3 * (airyLargestRoot / airyScaleB k) * (N : ℝ) ^ (1 / 3 : ℝ) =
          3 * airyLargestRoot * (N : ℝ) ^ (1 / 3 : ℝ) / airyScaleB k := by ring
      rw [hexp_eq]
      ring
    have habs_S := abs_le.mp (hsum_bound N hN)
    set S : ℝ := ∑ i ∈ Finset.Icc i₀ N, Real.log
      (1 + (α / (i : ℝ) ^ (2 / 3 : ℝ) + β / (i : ℝ) + σ / (i : ℝ) ^ (7 / 6 : ℝ)))
    set T : ℝ := 3 * α * (N : ℝ) ^ (1 / 3 : ℝ) + β * Real.log (N : ℝ)
    have hexp_lo : Real.exp (-B) * Real.exp T ≤ Real.exp S := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [habs_S.1])
    have hexp_hi : Real.exp S ≤ Real.exp B * Real.exp T := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [habs_S.2])
    rw [hprod_eq, hF_eq]
    dsimp only [c₁, c₂]
    have hscale_nn : 0 ≤ (k : ℝ) ^ N / (k : ℝ) ^ (i₀ - 1) := by positivity
    exact ⟨(by ring : Real.exp (-B) / (k : ℝ) ^ (i₀ - 1) * ((k : ℝ) ^ N * Real.exp T) =
        (k : ℝ) ^ N / (k : ℝ) ^ (i₀ - 1) * (Real.exp (-B) * Real.exp T)).trans_le
        (mul_le_mul_of_nonneg_left hexp_lo hscale_nn),
      (mul_le_mul_of_nonneg_left hexp_hi hscale_nn).trans_eq (by ring)⟩
  obtain ⟨hpos_m, hprod_m⟩ := hmain (-1) (by norm_num)
  obtain ⟨hpos_p, hprod_p⟩ := hmain 1 (by norm_num)
  have heq_m : ∀ i : ℕ, stepFn (-1) i = tildeS k i := fun i ↦ by
    dsimp only [stepFn, α, β]; rw [tildeS_def]; ring
  have heq_p : ∀ i : ℕ, stepFn 1 i = hatS k i := fun i ↦ by
    dsimp only [stepFn, α, β]; rw [hatS_def]; ring
  refine ⟨i₀, hi₀, c₁, hc₁_pos, c₂, hc₁₂, fun i hi ↦ ?_, fun N hN ↦ ?_⟩
  · exact ⟨heq_m i ▸ hpos_m i hi, heq_p i ▸ hpos_p i hi⟩
  · simpa only [heq_m, heq_p] using And.intro (hprod_m N hN) (hprod_p N hN)

end Papers.arxiv_2404_08415

end
