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

public import Papers.arxiv_2405_12937.SystemModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Asymptotic Mean, Variance, Limiting Curve, and Concentration for SIC Sum-Rate

This module formalizes Section IV (Theorem 2 and critical-point analysis), Appendix E (Proof of
Theorem 2), and associated counterexample witnesses of Andrea Baiocchi and Asmad Razzaque,
*"Asymptotic analysis of sum-rate under SIC"* (`arXiv:2405.12937v2`), under standard Lean axioms.
All indices on `Fin n` are 0-based.

## Main declarations

- Limiting functions & calculus: `fFun`, `fFun_def`, `fFun_one`, `gFun`, `gFun_def`,
  `fFun_eq_neg_inv_add_gFun`, `hasDerivAt_fFun`, `continuousOn_fFun`, `continuousAt_fFun`,
  `tendsto_fFun_nhdsGT_zero`, `strictAntiOn_fFun_of_exp_neg_one_le`, `critX1`, `critX2`,
  `strictAntiOn_fFun_Ioc_critX1`, `strictMonoOn_fFun_Icc_critX1_critX2`,
  `strictAntiOn_fFun_Icc_critX2_one`, `strictMonoOn_critX1`, `tendsto_critX1_nhdsLT`,
  `hasDerivAt_critX1`, `fFun_critPoint_threshold`, `threshold_le_iff`.
- Exact mean and variance asymptotics (Theorem 2, Appendix E): `muV`, `muV_def`, `muV_eq`, `varV`,
  `varV_def`, `varV_eq`, `harmonic_sub_bounds`, `abs_muV_sub_fFun_le`,
  `tendsto_inv_mul_sum_abs_muV_sub_fFun`, `tendsto_muV_fixed`, `tendsto_varV_fixed`,
  `tendsto_sqrt_varV_div_muV_fixed`, `tendsto_prob_abs_sicVarV_div_muV_sub_one_gt_fixed`,
  `varV_le`, `tendsto_varV_proportional`, `tendsto_muV_proportional`,
  `tendsto_prob_abs_sicVarV_sub_muV_gt_proportional`,
  `tendsto_sqrt_varV_div_abs_muV_proportional`, `tendsto_sqrt_varV_div_muV_proportional`,
  `tendsto_prob_abs_sicVarV_div_muV_sub_one_gt_proportional`.
- Counterexample witnesses: `erratum_theorem2_weakest_ratio_cov`,
  `erratum_theorem2_root_ratio_cov`, `erratum_line_1433_diagonal_j_eq_n`.

## Source correspondence

- `paper_v2.tex` (`arXiv:2405.12937v2`):
  - Section IV (Eqs. (16), (20)–(22)): `fFun`, `gFun`, monotonicity and bimodal critical points.
  - Section IV (Theorem 2, Eqs. (16)–(19)) and Appendix E (Proof of Theorem 2, Eqs. (88)–(96) and
    variance analysis): harmonic difference bounds, mean deviation bound, Cesàro convergence,
    fixed-index and proportional-index variance limits and Chebyshev concentration.

## Formalization notes

1. Theorem 2 (Eqs. (18)–(19)) states $\sigma_j(n)/\mu_j(n) \to 0$ and
   $\mathcal{P}(|V_j/\mu_j(n) - 1| > \varepsilon) \to 0$ unconditionally for $j = 1, \dots, n$,
   which fails both at the weakest packet $j = n$ (`erratum_theorem2_weakest_ratio_cov`) and
   along proportional indices converging to a zero of $f_{\alpha,\xi}$
   (`erratum_theorem2_root_ratio_cov`).
2. In Appendix E (Proof of Theorem 2), the variance upper bound estimates
   $\sum_{k=j}^n 1/k^2 \le (n - j)/j^2$ in $1$-based indexing instead of $(n - j + 1)/j^2$, so the
   resulting bound $(1 + j/(\alpha n))^2 (n - j)/j^2 + 1/(\alpha^2 n)$ fails at $j = n$ when
   $\alpha$ is large (`erratum_line_1433_diagonal_j_eq_n`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2405_12937

/-! ### 1. Limiting Functions `fFun`, `gFun`, and Critical-Point Calculus -/

section LimitingCurve

/-- Asymptotic limiting mean curve $f_{\alpha,\xi}(x)$ for normalized index $x \in (0, 1]$. -/
def fFun (α ξ x : ℝ) : ℝ :=
  -(1 + ((1 - ξ) * x) / α) * Real.log x - (1 - (1 - ξ) * x) / α

/-- Definitional expansion of `fFun`. -/
theorem fFun_def (α ξ x : ℝ) :
    fFun α ξ x = -(1 + ((1 - ξ) * x) / α) * Real.log x - (1 - (1 - ξ) * x) / α := rfl

/-- Endpoint value $f_{\alpha,\xi}(1) = -\xi / \alpha$. -/
@[simp, grind =]
theorem fFun_one (α ξ : ℝ) : fFun α ξ 1 = -ξ / α := by
  simp only [fFun_def, Real.log_one, mul_zero, zero_sub]; ring

/-- Auxiliary one-parameter function $g_\beta(x) = -(1 + x / \beta) \log x + x / \beta$. -/
def gFun (β x : ℝ) : ℝ := -(1 + x / β) * Real.log x + x / β

/-- Definitional expansion of `gFun`. -/
theorem gFun_def (β x : ℝ) : gFun β x = -(1 + x / β) * Real.log x + x / β := rfl

/-- Reduction $f_{\alpha,\xi}(x) = -1/\alpha + g_{\alpha/(1-\xi)}(x)$. -/
theorem fFun_eq_neg_inv_add_gFun {α ξ x : ℝ} (hα : α ≠ 0) (hξ : ξ ≠ 1) :
    fFun α ξ x = -(1 / α) + gFun (α / (1 - ξ)) x := by
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ.symm
  rw [fFun_def, gFun_def]; field_simp [hα, h1ξ]; ring

/-- Derivative $f'_{\alpha,\xi}(x) = -1/x - ((1-\xi)/\alpha)\log x$ for $\alpha \ne 0$ and
$x \ne 0$. -/
theorem hasDerivAt_fFun {α ξ x : ℝ} (hα : α ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fFun α ξ) (-1 / x - ((1 - ξ) / α) * Real.log x) x := by
  have heq : fFun α ξ =
      fun y ↦ -Real.log y - ((1 - ξ) / α) * (y * Real.log y) - (1 / α - ((1 - ξ) / α) * y) := by
    funext y; rw [fFun_def]; field_simp [hα]; ring
  rw [heq]
  have h1 : HasDerivAt (fun y ↦ -Real.log y) (-(x⁻¹)) x := (Real.hasDerivAt_log hx).neg
  have h2 : HasDerivAt (fun y ↦ ((1 - ξ) / α) * (y * Real.log y))
      (((1 - ξ) / α) * (Real.log x + 1)) x :=
    (Real.hasDerivAt_mul_log hx).const_mul ((1 - ξ) / α)
  have h3 : HasDerivAt (fun y ↦ 1 / α - ((1 - ξ) / α) * y) (-((1 - ξ) / α)) x := by
    simpa using (hasDerivAt_const x (1 / α : ℝ)).fun_sub
      ((hasDerivAt_id x).const_mul ((1 - ξ) / α))
  convert (h1.fun_sub h2).fun_sub h3 using 1; field_simp [hα, hx]; ring

/-- `fFun α ξ` is continuous on $(0, \infty)$. -/
theorem continuousOn_fFun (α ξ : ℝ) : ContinuousOn (fFun α ξ) (Set.Ioi 0) := fun x hx ↦
  (((by fun_prop : ContinuousAt (fun y ↦ -(1 + ((1 - ξ) * y) / α)) x).mul
    (Real.continuousAt_log (ne_of_gt hx))).sub
    (by fun_prop : ContinuousAt (fun y ↦ (1 - (1 - ξ) * y) / α) x)).continuousWithinAt

/-- `fFun α ξ` is continuous at every `x > 0`. -/
theorem continuousAt_fFun {α ξ x : ℝ} (hx : 0 < x) : ContinuousAt (fFun α ξ) x :=
  (continuousOn_fFun α ξ).continuousAt (Ioi_mem_nhds hx)

/-- Right-hand boundary limit $\lim_{x \to 0^+} f_{\alpha,\xi}(x) = +\infty$ for `0 < α`. -/
theorem tendsto_fFun_nhdsGT_zero {α ξ : ℝ} (hα : 0 < α) :
    Tendsto (fFun α ξ) (𝓝[>] 0) atTop := by
  have heq : fFun α ξ = fun x ↦ ((α + (1 - ξ) * x) * (-Real.log x) - (1 - (1 - ξ) * x)) / α := by
    funext x; rw [fFun_def]; field_simp [hα.ne']
  rw [heq]
  have hc1 : Tendsto (fun x : ℝ ↦ α + (1 - ξ) * x) (𝓝[>] 0) (𝓝 α) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (by fun_prop : Continuous fun x : ℝ ↦ α + (1 - ξ) * x).tendsto 0)
  have hc2 : Tendsto (fun x : ℝ ↦ 1 - (1 - ξ) * x) (𝓝[>] 0) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (by fun_prop : Continuous fun x : ℝ ↦ 1 - (1 - ξ) * x).tendsto 0)
  have hneglog : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hprod := Filter.Tendsto.pos_mul_atTop hα hc1 hneglog
  have hsub : Tendsto (fun x : ℝ ↦ (α + (1 - ξ) * x) * (-Real.log x) - (1 - (1 - ξ) * x))
      (𝓝[>] 0) atTop := by simpa only [sub_eq_add_neg] using hprod.atTop_add hc2.neg
  exact hsub.atTop_div_const hα

private lemma exp_neg_one_mem_Ioo : Real.exp (-1) ∈ Set.Ioo 0 1 :=
  ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩

private lemma exp_neg_one_mul_log : Real.exp (-1) * Real.log (Real.exp (-1)) = -Real.exp (-1) := by
  rw [Real.log_exp]; ring

/-- On `[0, ∞)`, $x \log x$ achieves its strict global minimum $-\exp(-1)$ at $x = \exp(-1)$. -/
theorem neg_exp_neg_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) :
    -Real.exp (-1) ≤ x * Real.log x := by
  rw [← exp_neg_one_mul_log]
  rcases le_total x (Real.exp (-1)) with hle | hge
  · exact Real.mul_log_strictAntiOn.antitoneOn ⟨hx, hle⟩ ⟨(Real.exp_pos (-1)).le, le_rfl⟩ hle
  · exact Real.mul_log_strictMonoOn.monotoneOn le_rfl hge hge

/-- Strict lower bound $-\exp(-1) < x \log x$ for $x \ge 0$ with $x \ne \exp(-1)$. -/
theorem neg_exp_neg_one_lt_mul_log {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ Real.exp (-1)) :
    -Real.exp (-1) < x * Real.log x := by
  rw [← exp_neg_one_mul_log]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Real.mul_log_strictAntiOn ⟨hx, hlt.le⟩ ⟨(Real.exp_pos (-1)).le, le_rfl⟩ hlt
  · exact Real.mul_log_strictMonoOn le_rfl hgt.le hgt

private lemma hasDerivAt_fFun_beta {α ξ x : ℝ} (hα : α ≠ 0) (hξ : ξ ≠ 1) (hx : x ≠ 0) :
    HasDerivAt (fFun α ξ) (-(α / (1 - ξ) + x * Real.log x) / ((α / (1 - ξ)) * x)) x := by
  convert hasDerivAt_fFun hα hx using 1; field_simp [hα, sub_ne_zero.mpr hξ.symm, hx]; ring

private lemma strictAntiOn_Ioc_split {f : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (h1 : StrictAntiOn f (Set.Ioc a c)) (h2 : StrictAntiOn f (Set.Icc c b)) :
    StrictAntiOn f (Set.Ioc a b) := by
  intro x hx y hy hxy
  rcases le_or_gt y c with hyc | hcy
  · exact h1 ⟨hx.1, hxy.le.trans hyc⟩ ⟨hy.1, hyc⟩ hxy
  · rcases le_or_gt c x with hcx | hxc
    · exact h2 ⟨hcx, hx.2⟩ ⟨hcy.le, hy.2⟩ hxy
    · exact (h2 ⟨le_rfl, hcb.le⟩ ⟨hcy.le, hy.2⟩ hcy).trans (h1 ⟨hx.1, hxc.le⟩ ⟨hac, le_rfl⟩ hxc)

/-- Monotone regime: when $0 < \alpha$, $\xi < 1$, and $\exp(-1) \le \alpha/(1-\xi)$,
$f_{\alpha,\xi}$ is strictly decreasing on $(0, 1]$. -/
theorem strictAntiOn_fFun_of_exp_neg_one_le {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < 1)
    (hβ : Real.exp (-1) ≤ α / (1 - ξ)) :
    StrictAntiOn (fFun α ξ) (Set.Ioc 0 1) := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ
  have hβ_pos : 0 < α / (1 - ξ) := div_pos hα h1ξ
  have he_mem := exp_neg_one_mem_Ioo
  let f' : ℝ → ℝ := fun x ↦ -(α / (1 - ξ) + x * Real.log x) / ((α / (1 - ξ)) * x)
  have hderiv_neg : ∀ x ∈ Set.Ioi (0 : ℝ), x ≠ Real.exp (-1) → f' x < 0 := fun x hx hne ↦ by
    have hmul := neg_exp_neg_one_lt_mul_log (le_of_lt hx) hne
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by linarith)) (mul_pos hβ_pos hx)
  have hleft : StrictAntiOn (fFun α ξ) (Set.Ioc 0 (Real.exp (-1))) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Ioc 0 (Real.exp (-1)))
      ((continuousOn_fFun α ξ).mono fun _ hz ↦ hz.1) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ioc] at hx; exact (hasDerivAt_fFun_beta hα.ne' hξ.ne hx.1.ne').hasDerivWithinAt
    · rw [interior_Ioc] at hx; exact hderiv_neg x hx.1 hx.2.ne
  have hright : StrictAntiOn (fFun α ξ) (Set.Icc (Real.exp (-1)) 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Icc (Real.exp (-1)) 1)
      ((continuousOn_fFun α ξ).mono fun _ hz ↦ he_mem.1.trans_le hz.1)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (hasDerivAt_fFun_beta hα.ne' hξ.ne (he_mem.1.trans hx.1).ne').hasDerivWithinAt
    · rw [interior_Icc] at hx; exact hderiv_neg x (he_mem.1.trans hx.1) hx.1.ne'
  exact strictAntiOn_Ioc_split he_mem.1 he_mem.2 hleft hright

/-- Unique root of $\beta + x \log x = 0$ in $(0, \exp(-1))$ when $0 < \beta < \exp(-1)$. -/
theorem existsUnique_Ioo_left_add_mul_log {β : ℝ} (hβ : β ∈ Set.Ioo 0 (Real.exp (-1))) :
    ∃! x, x ∈ Set.Ioo 0 (Real.exp (-1)) ∧ β + x * Real.log x = 0 := by
  let g : ℝ → ℝ := fun x ↦ β + x * Real.log x
  have hg_cont : ContinuousOn g (Set.Icc 0 (Real.exp (-1))) :=
    (continuous_const.add Real.continuous_mul_log).continuousOn
  have hg0 : g 0 = β := by simp [g]
  have hge : g (Real.exp (-1)) = β - Real.exp (-1) := by simp only [g, exp_neg_one_mul_log]; ring
  have hmem : (0 : ℝ) ∈ g '' Set.Icc 0 (Real.exp (-1)) :=
    intermediate_value_Icc' (Real.exp_pos (-1)).le hg_cont ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  obtain ⟨x, hx_mem, hxg⟩ := hmem
  have hx_Ioo : x ∈ Set.Ioo 0 (Real.exp (-1)) :=
    ⟨lt_of_le_of_ne hx_mem.1 (fun h0 ↦ by rw [← h0, hg0] at hxg; linarith [hβ.1]),
     lt_of_le_of_ne hx_mem.2 (fun he ↦ by rw [he, hge] at hxg; linarith [hβ.2])⟩
  refine ⟨x, ⟨hx_Ioo, hxg⟩, fun y ⟨hy_Ioo, hyg⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm := Real.mul_log_strictAntiOn ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩ ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩ hlt
    dsimp only at hm; linarith [show β + x * Real.log x = 0 from hxg, hyg]
  · have hm := Real.mul_log_strictAntiOn ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩ ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩ hgt
    dsimp only at hm; linarith [show β + x * Real.log x = 0 from hxg, hyg]

/-- Unique root of $\beta + x \log x = 0$ in $(\exp(-1), 1)$ when $0 < \beta < \exp(-1)$. -/
theorem existsUnique_Ioo_right_add_mul_log {β : ℝ} (hβ : β ∈ Set.Ioo 0 (Real.exp (-1))) :
    ∃! x, x ∈ Set.Ioo (Real.exp (-1)) 1 ∧ β + x * Real.log x = 0 := by
  let g : ℝ → ℝ := fun x ↦ β + x * Real.log x
  have hg_cont : ContinuousOn g (Set.Icc (Real.exp (-1)) 1) :=
    (continuous_const.add Real.continuous_mul_log).continuousOn
  have hge : g (Real.exp (-1)) = β - Real.exp (-1) := by simp only [g, exp_neg_one_mul_log]; ring
  have hg1 : g 1 = β := by simp [g]
  have hmem : (0 : ℝ) ∈ g '' Set.Icc (Real.exp (-1)) 1 :=
    intermediate_value_Icc exp_neg_one_mem_Ioo.2.le hg_cont ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  obtain ⟨x, hx_mem, hxg⟩ := hmem
  have hx_Ioo : x ∈ Set.Ioo (Real.exp (-1)) 1 :=
    ⟨lt_of_le_of_ne hx_mem.1 (fun he ↦ by rw [← he, hge] at hxg; linarith [hβ.2]),
     lt_of_le_of_ne hx_mem.2 (fun h1 ↦ by rw [h1, hg1] at hxg; linarith [hβ.1])⟩
  refine ⟨x, ⟨hx_Ioo, hxg⟩, fun y ⟨hy_Ioo, hyg⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm := Real.mul_log_strictMonoOn hy_Ioo.1.le hx_Ioo.1.le hlt
    dsimp only at hm; linarith [show β + x * Real.log x = 0 from hxg, hyg]
  · have hm := Real.mul_log_strictMonoOn hx_Ioo.1.le hy_Ioo.1.le hgt
    dsimp only at hm; linarith [show β + x * Real.log x = 0 from hxg, hyg]

/-- Smaller critical point $x_1(\beta) \in (0, \exp(-1))$ satisfying
$\beta + x_1(\beta) \log x_1(\beta) = 0$ for $\beta \in (0, \exp(-1))$ (and $0$ outside). -/
def critX1 (β : ℝ) : ℝ :=
  if h : β ∈ Set.Ioo 0 (Real.exp (-1)) then
    Classical.choose (existsUnique_Ioo_left_add_mul_log h)
  else 0

/-- Larger critical point $x_2(\beta) \in (\exp(-1), 1)$ satisfying
$\beta + x_2(\beta) \log x_2(\beta) = 0$ for $\beta \in (0, \exp(-1))$ (and $1$ outside). -/
def critX2 (β : ℝ) : ℝ :=
  if h : β ∈ Set.Ioo 0 (Real.exp (-1)) then
    Classical.choose (existsUnique_Ioo_right_add_mul_log h)
  else 1

/-- Membership `critX1 β ∈ Set.Ioo 0 (Real.exp (-1))` when `β ∈ Set.Ioo 0 (Real.exp (-1))`. -/
theorem critX1_mem_Ioo {β : ℝ} (hβ : β ∈ Set.Ioo 0 (Real.exp (-1))) :
    critX1 β ∈ Set.Ioo 0 (Real.exp (-1)) := by
  rw [critX1, dite_eq_left hβ]
  exact (Classical.choose_spec (existsUnique_Ioo_left_add_mul_log hβ)).1.1

/-- Defining equation $\beta + x_1(\beta) \log x_1(\beta) = 0$ for $\beta \in (0, \exp(-1))$. -/
@[simp, grind =]
theorem critX1_spec {β : ℝ} (hβ : β ∈ Set.Ioo 0 (Real.exp (-1))) :
    β + critX1 β * Real.log (critX1 β) = 0 := by
  rw [critX1, dite_eq_left hβ]
  exact (Classical.choose_spec (existsUnique_Ioo_left_add_mul_log hβ)).1.2

/-- Uniqueness characterization of `critX1 β`. -/
theorem critX1_unique {β x : ℝ} (hβ : β ∈ Set.Ioo 0 (Real.exp (-1)))
    (hx : x ∈ Set.Ioo 0 (Real.exp (-1))) (heq : β + x * Real.log x = 0) :
    x = critX1 β := by
  rw [critX1, dite_eq_left hβ]
  exact (Classical.choose_spec (existsUnique_Ioo_left_add_mul_log hβ)).2 x ⟨hx, heq⟩

/-- Membership `critX2 β ∈ Set.Ioo (Real.exp (-1)) 1` when `β ∈ Set.Ioo 0 (Real.exp (-1))`. -/
theorem critX2_mem_Ioo {β : ℝ} (hβ : β ∈ Set.Ioo 0 (Real.exp (-1))) :
    critX2 β ∈ Set.Ioo (Real.exp (-1)) 1 := by
  rw [critX2, dite_eq_left hβ]
  exact (Classical.choose_spec (existsUnique_Ioo_right_add_mul_log hβ)).1.1

/-- Defining equation $\beta + x_2(\beta) \log x_2(\beta) = 0$ for $\beta \in (0, \exp(-1))$. -/
@[simp, grind =]
theorem critX2_spec {β : ℝ} (hβ : β ∈ Set.Ioo 0 (Real.exp (-1))) :
    β + critX2 β * Real.log (critX2 β) = 0 := by
  rw [critX2, dite_eq_left hβ]
  exact (Classical.choose_spec (existsUnique_Ioo_right_add_mul_log hβ)).1.2

/-- Uniqueness characterization of `critX2 β`. -/
theorem critX2_unique {β x : ℝ} (hβ : β ∈ Set.Ioo 0 (Real.exp (-1)))
    (hx : x ∈ Set.Ioo (Real.exp (-1)) 1) (heq : β + x * Real.log x = 0) :
    x = critX2 β := by
  rw [critX2, dite_eq_left hβ]
  exact (Classical.choose_spec (existsUnique_Ioo_right_add_mul_log hβ)).2 x ⟨hx, heq⟩

/-- In the bimodal regime `0 < α/(1 - ξ) < exp (-1)`, `fFun α ξ` is strictly decreasing on
`(0, critX1 (α/(1 - ξ))]`. -/
theorem strictAntiOn_fFun_Ioc_critX1 {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < 1)
    (hβ : α / (1 - ξ) < Real.exp (-1)) :
    StrictAntiOn (fFun α ξ) (Set.Ioc 0 (critX1 (α / (1 - ξ)))) := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ
  have hβ_mem : α / (1 - ξ) ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨div_pos hα h1ξ, hβ⟩
  have hx1 := critX1_mem_Ioo hβ_mem; have hx1_eq := critX1_spec hβ_mem
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun x ↦ -(α / (1 - ξ) + x * Real.log x) / ((α / (1 - ξ)) * x))
    (convex_Ioc 0 (critX1 (α / (1 - ξ))))
    ((continuousOn_fFun α ξ).mono fun _ hz ↦ hz.1) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ioc] at hx; exact (hasDerivAt_fFun_beta hα.ne' hξ.ne hx.1.ne').hasDerivWithinAt
  · rw [interior_Ioc] at hx
    have hmul := Real.mul_log_strictAntiOn ⟨hx.1.le, (hx.2.trans hx1.2).le⟩
      ⟨hx1.1.le, hx1.2.le⟩ hx.2
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by linarith)) (mul_pos (div_pos hα h1ξ) hx.1)

/-- In the bimodal regime `0 < α/(1 - ξ) < exp (-1)`, `fFun α ξ` is strictly increasing on
`[critX1 (α/(1 - ξ)), critX2 (α/(1 - ξ))]`. -/
theorem strictMonoOn_fFun_Icc_critX1_critX2 {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < 1)
    (hβ : α / (1 - ξ) < Real.exp (-1)) :
    StrictMonoOn (fFun α ξ) (Set.Icc (critX1 (α / (1 - ξ))) (critX2 (α / (1 - ξ)))) := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ
  have hβ_mem : α / (1 - ξ) ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨div_pos hα h1ξ, hβ⟩
  have hx1 := critX1_mem_Ioo hβ_mem; have hx2 := critX2_mem_Ioo hβ_mem
  have hx1_eq := critX1_spec hβ_mem; have hx2_eq := critX2_spec hβ_mem
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun x ↦ -(α / (1 - ξ) + x * Real.log x) / ((α / (1 - ξ)) * x))
    (convex_Icc (critX1 (α / (1 - ξ))) (critX2 (α / (1 - ξ))))
    ((continuousOn_fFun α ξ).mono fun _ hz ↦ hx1.1.trans_le hz.1) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [interior_Icc] at hx
    exact (hasDerivAt_fFun_beta hα.ne' hξ.ne (hx1.1.trans hx.1).ne').hasDerivWithinAt
  · rw [interior_Icc] at hx
    have hnum : α / (1 - ξ) + x * Real.log x < 0 := by
      rcases le_or_gt x (Real.exp (-1)) with hle | hgt
      · have := Real.mul_log_strictAntiOn ⟨hx1.1.le, hx1.2.le⟩ ⟨(hx1.1.trans hx.1).le, hle⟩ hx.1
        linarith
      · have := Real.mul_log_strictMonoOn hgt.le hx2.1.le hx.2; linarith
    exact div_pos (neg_pos.mpr hnum) (mul_pos (div_pos hα h1ξ) (hx1.1.trans hx.1))

/-- In the bimodal regime `0 < α/(1 - ξ) < exp (-1)`, `fFun α ξ` is strictly decreasing on
`[critX2 (α/(1 - ξ)), 1]`. -/
theorem strictAntiOn_fFun_Icc_critX2_one {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < 1)
    (hβ : α / (1 - ξ) < Real.exp (-1)) :
    StrictAntiOn (fFun α ξ) (Set.Icc (critX2 (α / (1 - ξ))) 1) := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ
  have hβ_mem : α / (1 - ξ) ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨div_pos hα h1ξ, hβ⟩
  have hx2 := critX2_mem_Ioo hβ_mem; have hx2_eq := critX2_spec hβ_mem
  have he_pos := Real.exp_pos (-1)
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun x ↦ -(α / (1 - ξ) + x * Real.log x) / ((α / (1 - ξ)) * x))
    (convex_Icc (critX2 (α / (1 - ξ))) 1)
    ((continuousOn_fFun α ξ).mono fun _ hz ↦ (he_pos.trans hx2.1).trans_le hz.1)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Icc] at hx
    exact (hasDerivAt_fFun_beta hα.ne' hξ.ne ((he_pos.trans hx2.1).trans hx.1).ne').hasDerivWithinAt
  · rw [interior_Icc] at hx
    have := Real.mul_log_strictMonoOn hx2.1.le (hx2.1.trans hx.1).le hx.1
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by linarith))
      (mul_pos (div_pos hα h1ξ) (he_pos.trans (hx2.1.trans hx.1)))

/-- `critX1` is strictly increasing on `(0, exp (-1))`. -/
theorem strictMonoOn_critX1 : StrictMonoOn critX1 (Set.Ioo 0 (Real.exp (-1))) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hx1 := critX1_mem_Ioo hβ₁
  have hx2 := critX1_mem_Ioo hβ₂
  have heq1 := critX1_spec hβ₁
  have heq2 := critX1_spec hβ₂
  by_contra hnot
  rcases le_or_gt (critX1 β₂) (critX1 β₁) with hle | _
  · have hmul := Real.mul_log_strictAntiOn.antitoneOn ⟨hx2.1.le, hx2.2.le⟩
      ⟨hx1.1.le, hx1.2.le⟩ hle
    linarith
  · exact absurd ‹_› hnot

/-- Left-hand limit $\lim_{\beta \to e^{-1}-} x_1(\beta) = e^{-1}$. -/
theorem tendsto_critX1_nhdsLT :
    Tendsto critX1 (𝓝[<] Real.exp (-1)) (𝓝 (Real.exp (-1))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set ε' := min (ε / 2) (Real.exp (-1) / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos (Real.exp_pos (-1)))
  set x₀ := Real.exp (-1) - ε'
  have hx₀_pos : 0 < x₀ := by
    simp only [x₀, ε']; linarith [min_le_right (ε / 2) (Real.exp (-1) / 2)]
  have hx₀_lt : x₀ < Real.exp (-1) := by linarith
  have hmul_lt : -Real.exp (-1) < x₀ * Real.log x₀ :=
    neg_exp_neg_one_lt_mul_log hx₀_pos.le hx₀_lt.ne
  refine ⟨Real.exp (-1) + x₀ * Real.log x₀, by linarith, fun β hβ_lt hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hx₀_nonpos : x₀ * Real.log x₀ ≤ 0 :=
    Real.mul_log_nonpos hx₀_pos.le (hx₀_lt.le.trans exp_neg_one_mem_Ioo.2.le)
  have hβ_mem : β ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨by linarith, hβ_lt⟩
  have hx_mem := critX1_mem_Ioo hβ_mem; have hx_eq := critX1_spec hβ_mem
  have hgt_x₀ : x₀ < critX1 β := by
    by_contra hle
    have := Real.mul_log_strictAntiOn.antitoneOn ⟨hx_mem.1.le, hx_mem.2.le⟩
      ⟨hx₀_pos.le, hx₀_lt.le⟩ (not_lt.mp hle)
    linarith
  simp only [x₀, ε'] at hgt_x₀
  exact ⟨by linarith [min_le_left (ε / 2) (Real.exp (-1) / 2)], by linarith [hx_mem.2]⟩

private lemma continuousAt_critX1 {β : ℝ} (hβ : β ∈ Set.Ioo 0 (Real.exp (-1))) :
    ContinuousAt critX1 β := by
  rw [Metric.continuousAt_iff]; intro ε hε
  set x := critX1 β; have hx := critX1_mem_Ioo hβ; have hx_eq := critX1_spec hβ
  set δx := min (ε / 2) (min (x / 2) ((Real.exp (-1) - x) / 2))
  have hδx_pos : 0 < δx :=
    lt_min (half_pos hε) (lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2)))
  have hδx_x : δx ≤ x / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδx_e : δx ≤ (Real.exp (-1) - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set x₁ := x - δx; set x₂ := x + δx
  have hx₁ : x₁ ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx₂ : x₂ ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmul₁ :=
    Real.mul_log_strictAntiOn ⟨hx₁.1.le, hx₁.2.le⟩ ⟨hx.1.le, hx.2.le⟩ (by linarith : x₁ < x)
  have hmul₂ :=
    Real.mul_log_strictAntiOn ⟨hx.1.le, hx.2.le⟩ ⟨hx₂.1.le, hx₂.2.le⟩ (by linarith : x < x₂)
  set β₁ := -(x₁ * Real.log x₁); set β₂ := -(x₂ * Real.log x₂)
  set δ := min (min (β - β₁) (β₂ - β)) (min β (Real.exp (-1) - β))
  refine ⟨δ, lt_min (lt_min (by linarith) (by linarith)) (lt_min hβ.1 (sub_pos.mpr hβ.2)),
    fun {β'} hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hβ'_mem : β' ∈ Set.Ioo 0 (Real.exp (-1)) :=
    ⟨by linarith [((min_le_right _ _).trans (min_le_left _ _) : δ ≤ β)],
     by linarith [((min_le_right _ _).trans (min_le_right _ _) : δ ≤ Real.exp (-1) - β)]⟩
  have hβ₁_lt' : β₁ < β' := by linarith [((min_le_left _ _).trans (min_le_left _ _) : δ ≤ β - β₁)]
  have hβ'_lt₂ : β' < β₂ := by linarith [((min_le_left _ _).trans (min_le_right _ _) : δ ≤ β₂ - β)]
  have hx' := critX1_mem_Ioo hβ'_mem; have hx'_eq := critX1_spec hβ'_mem
  have hgt_x₁ : x₁ < critX1 β' := by
    by_contra hle
    have := Real.mul_log_strictAntiOn.antitoneOn ⟨hx'.1.le, hx'.2.le⟩
      ⟨hx₁.1.le, hx₁.2.le⟩ (not_lt.mp hle)
    linarith [hx'_eq]
  have hlt_x₂ : critX1 β' < x₂ := by
    by_contra hle
    have := Real.mul_log_strictAntiOn.antitoneOn ⟨hx₂.1.le, hx₂.2.le⟩
      ⟨hx'.1.le, hx'.2.le⟩ (not_lt.mp hle)
    linarith [hx'_eq]
  exact ⟨by linarith [min_le_left (ε / 2) (min (x / 2) ((Real.exp (-1) - x) / 2))],
    by linarith [min_le_left (ε / 2) (min (x / 2) ((Real.exp (-1) - x) / 2))]⟩

/-- Continuity of `critX1` on `(0, exp (-1))`. -/
theorem continuousOn_critX1 : ContinuousOn critX1 (Set.Ioo 0 (Real.exp (-1))) :=
  fun _ hβ ↦ (continuousAt_critX1 hβ).continuousWithinAt

/-- Derivative $x_1'(\beta) = -(1 + \log x_1(\beta))^{-1}$ for $\beta \in (0, \exp(-1))$. -/
theorem hasDerivAt_critX1 {β : ℝ} (hβ : β ∈ Set.Ioo 0 (Real.exp (-1))) :
    HasDerivAt critX1 (-(1 + Real.log (critX1 β))⁻¹) β := by
  let F : ℝ → ℝ := fun x ↦ -(x * Real.log x)
  have hx := critX1_mem_Ioo hβ
  have hF : HasDerivAt F (-(Real.log (critX1 β) + 1)) (critX1 β) :=
    (Real.hasDerivAt_mul_log hx.1.ne').neg
  have hlog_lt : Real.log (critX1 β) < -1 := (Real.log_lt_iff_lt_exp hx.1).mpr hx.2
  have hF'_ne : -(Real.log (critX1 β) + 1) ≠ 0 := by linarith
  have hinv : ∀ᶠ y in 𝓝 β, F (critX1 y) = y := by
    filter_upwards [isOpen_Ioo.mem_nhds hβ] with y hy
    simp only [F]; linarith [critX1_spec hy]
  have hder := hF.of_local_left_inverse (continuousAt_critX1 hβ) hF'_ne hinv
  convert hder using 1
  rw [← neg_inv, add_comm]

/-- Positivity $0 < -(1 + \log x_1(\beta))^{-1}$ for $\beta \in (0, \exp(-1))$. -/
theorem pos_neg_inv_one_add_log_critX1 {β : ℝ} (hβ : β ∈ Set.Ioo 0 (Real.exp (-1))) :
    0 < -(1 + Real.log (critX1 β))⁻¹ := by
  have hx := critX1_mem_Ioo hβ
  have hlog_lt : Real.log (critX1 β) < -1 := (Real.log_lt_iff_lt_exp hx.1).mpr hx.2
  exact neg_pos.mpr (inv_lt_zero.mpr (by linarith))

/-- Critical threshold value $f_{(1-\xi)e^{-1}, \xi}(e^{-1}) = 3 - e / (1 - \xi)$
for $\xi \ne 1$. -/
theorem fFun_critPoint_threshold {ξ : ℝ} (hξ : ξ ≠ 1) :
    fFun ((1 - ξ) * Real.exp (-1)) ξ (Real.exp (-1)) = 3 - Real.exp 1 / (1 - ξ) := by
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ.symm
  have he1 : (Real.exp (-1))⁻¹ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
  rw [fFun_def, Real.log_exp]
  have h1 : -(1 + (1 - ξ) * Real.exp (-1) / ((1 - ξ) * Real.exp (-1))) * (-1) -
      (1 - (1 - ξ) * Real.exp (-1)) / ((1 - ξ) * Real.exp (-1)) =
      2 - ((Real.exp (-1))⁻¹ / (1 - ξ) - 1) := by
    field_simp [h1ξ, (Real.exp_pos (-1)).ne']; ring
  rw [h1, he1]; ring

/-- Algebraic equivalence for the threshold condition when `c < 3` and `ξ < 1`:
`3 - exp 1 / (1 - ξ) ≤ c ↔ 1 - exp 1 / (3 - c) ≤ ξ`. -/
theorem threshold_le_iff {c ξ : ℝ} (hc : c < 3) (hξ : ξ < 1) :
    3 - Real.exp 1 / (1 - ξ) ≤ c ↔ 1 - Real.exp 1 / (3 - c) ≤ ξ := by
  have h3c : 0 < 3 - c := sub_pos.mpr hc
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ
  rw [sub_le_comm, le_div_iff₀ h1ξ, mul_comm, ← le_div_iff₀ h3c, sub_le_comm]

/-- Dual algebraic equivalence for the jump-regime condition when `c < 3` and `ξ < 1`:
`c ≤ 3 - exp 1 / (1 - ξ) ↔ ξ ≤ 1 - exp 1 / (3 - c)`. -/
theorem le_threshold_iff {c ξ : ℝ} (hc : c < 3) (hξ : ξ < 1) :
    c ≤ 3 - Real.exp 1 / (1 - ξ) ↔ ξ ≤ 1 - Real.exp 1 / (3 - c) := by
  have h3c : 0 < 3 - c := sub_pos.mpr hc
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ
  rw [le_sub_comm, div_le_iff₀ h1ξ, mul_comm, ← div_le_iff₀ h3c, le_sub_comm]

/-- Limit of the local minimum value $\lim_{\beta \to e^{-1}-} f_{(1-\xi)\beta, \xi}(x_1(\beta)) =
3 - e / (1 - \xi)$ for $\xi \ne 1$. -/
theorem tendsto_fFun_critX1_nhdsLT {ξ : ℝ} (hξ : ξ ≠ 1) :
    Tendsto (fun β ↦ fFun ((1 - ξ) * β) ξ (critX1 β)) (𝓝[<] Real.exp (-1))
      (𝓝 (3 - Real.exp 1 / (1 - ξ))) := by
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ.symm
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hβ : Tendsto (fun β : ℝ ↦ β) (𝓝[<] Real.exp (-1)) (𝓝 (Real.exp (-1))) :=
    continuousWithinAt_id
  have hx := tendsto_critX1_nhdsLT
  have hq1 : Tendsto (fun β ↦ -(1 + ((1 - ξ) * critX1 β) / ((1 - ξ) * β)))
      (𝓝[<] Real.exp (-1))
      (𝓝 (-(1 + ((1 - ξ) * Real.exp (-1)) / ((1 - ξ) * Real.exp (-1))))) :=
    Tendsto.neg (tendsto_const_nhds.add ((tendsto_const_nhds.mul hx).div
      (tendsto_const_nhds.mul hβ) (mul_ne_zero h1ξ he_pos.ne')))
  have hq2 : Tendsto (fun β ↦ (1 - (1 - ξ) * critX1 β) / ((1 - ξ) * β))
      (𝓝[<] Real.exp (-1))
      (𝓝 ((1 - (1 - ξ) * Real.exp (-1)) / ((1 - ξ) * Real.exp (-1)))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hx)).div
      (tendsto_const_nhds.mul hβ) (mul_ne_zero h1ξ he_pos.ne')
  have hlim := (hq1.mul ((Real.continuousAt_log he_pos.ne').tendsto.comp hx)).sub hq2
  change Tendsto (fun β ↦ fFun ((1 - ξ) * β) ξ (critX1 β)) (𝓝[<] Real.exp (-1))
    (𝓝 (fFun ((1 - ξ) * Real.exp (-1)) ξ (Real.exp (-1)))) at hlim
  rwa [fFun_critPoint_threshold hξ] at hlim

/-- Below the threshold $c < 3 - e / (1 - \xi)$, for $\beta$ approaching $e^{-1}$ from below the
local minimum $f_{(1-\xi)\beta,\xi}(x_1(\beta))$ stays strictly above $c$, so every point of
$(0, x_2(\beta)]$ lies strictly above $c$ and any root of $f_{(1-\xi)\beta,\xi}(x) = c$ jumps
past $x_2(\beta) > e^{-1}$. -/
theorem eventually_lt_fFun_on_Ioc_critX2_of_lt {c ξ : ℝ} (hξ : ξ < 1)
    (hc : c < 3 - Real.exp 1 / (1 - ξ)) :
    ∀ᶠ β in 𝓝[<] Real.exp (-1),
      c < fFun ((1 - ξ) * β) ξ (critX1 β) ∧
        ∀ x ∈ Set.Ioc 0 (critX2 β), c < fFun ((1 - ξ) * β) ξ x := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ
  have hev2 : ∀ᶠ β in 𝓝[<] Real.exp (-1), β ∈ Set.Ioo 0 (Real.exp (-1)) :=
    eventually_nhdsWithin_iff.mpr (by
      filter_upwards [Ioi_mem_nhds (Real.exp_pos (-1))] with β hpos hlt; exact ⟨hpos, hlt⟩)
  filter_upwards [(tendsto_fFun_critX1_nhdsLT hξ.ne).eventually (Ioi_mem_nhds hc), hev2] with
      β hmin hβ_mem
  refine ⟨hmin, fun x hx ↦ ?_⟩
  have hα_pos : 0 < (1 - ξ) * β := mul_pos h1ξ hβ_mem.1
  have hβ_eq : ((1 - ξ) * β) / (1 - ξ) = β := by field_simp [h1ξ.ne']
  have hβ_lt : ((1 - ξ) * β) / (1 - ξ) < Real.exp (-1) := by rw [hβ_eq]; exact hβ_mem.2
  have hx1 := critX1_mem_Ioo hβ_mem; have hx2 := critX2_mem_Ioo hβ_mem
  rcases le_or_gt x (critX1 β) with hle | hgt
  · have hanti := strictAntiOn_fFun_Ioc_critX1 hα_pos hξ hβ_lt; rw [hβ_eq] at hanti
    exact hmin.trans_le (hanti.antitoneOn ⟨hx.1, hle⟩ ⟨hx1.1, le_rfl⟩ hle)
  · have hmono := strictMonoOn_fFun_Icc_critX1_critX2 hα_pos hξ hβ_lt; rw [hβ_eq] at hmono
    exact hmin.trans (hmono ⟨le_rfl, hx1.2.le.trans hx2.1.le⟩ ⟨hgt.le, hx.2⟩ hgt)

/-- Above or at the threshold ($0 \le \xi < 1$ and $3 - e / (1 - \xi) \le c$), the local minimum
value $f_{(1-\xi)\beta,\xi}(x_1(\beta))$ stays strictly below $c$ for every $\beta \in (0, e^{-1})$,
and at $\beta = e^{-1}$ every $x \in (e^{-1}, 1]$ satisfies $f_{(1-\xi)e^{-1},\xi}(x) < c$. -/
theorem fFun_critX1_lt_of_le {c ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hc : 3 - Real.exp 1 / (1 - ξ) ≤ c) :
    ∀ β ∈ Set.Ioo 0 (Real.exp (-1)), fFun ((1 - ξ) * β) ξ (critX1 β) < c := by
  let M : ℝ → ℝ := fun β ↦ fFun ((1 - ξ) * β) ξ (critX1 β)
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  have hM_deriv : ∀ β ∈ Set.Ioo 0 (Real.exp (-1)),
      HasDerivAt M ((1 / (1 - ξ) - (β + critX1 β)) / β ^ 2) β := by
    intro β hβ
    have hx := critX1_mem_Ioo hβ; have hx_eq := critX1_spec hβ
    have hlogx : Real.log (critX1 β) = -β / critX1 β := by rw [eq_div_iff hx.1.ne']; linarith
    let x' : ℝ := -(1 + Real.log (critX1 β))⁻¹
    have hx' : HasDerivAt critX1 x' β := hasDerivAt_critX1 hβ
    have hβne : β ≠ 0 := hβ.1.ne'; have hxne : critX1 β ≠ 0 := hx.1.ne'
    have hM_eq : M = fun t ↦ -(1 + critX1 t / t) * Real.log (critX1 t) -
        (1 - (1 - ξ) * critX1 t) / ((1 - ξ) * t) := by
      funext t; simp only [M, fFun_def]; congr 2; congr 2; field_simp [h1ξ.ne']
    have hlog_comp : HasDerivAt (fun t ↦ Real.log (critX1 t)) (x' / critX1 β) β :=
      (Real.hasDerivAt_log hxne).comp β hx' |>.congr_deriv (by ring)
    have hdiv_comp : HasDerivAt (fun t ↦ critX1 t / t) ((x' * β - critX1 β * 1) / β ^ 2) β :=
      hx'.fun_div (hasDerivAt_id β) hβne
    have hterm1 : HasDerivAt (fun t ↦ -(1 + critX1 t / t) * Real.log (critX1 t))
        (-((x' * β - critX1 β * 1) / β ^ 2) * Real.log (critX1 β) +
          -(1 + critX1 β / β) * (x' / critX1 β)) β := by
      convert ((hasDerivAt_const β (1 : ℝ)).fun_add hdiv_comp).fun_neg.fun_mul hlog_comp using 1
      ring
    have hterm2 : HasDerivAt (fun t ↦ (1 - (1 - ξ) * critX1 t) / ((1 - ξ) * t))
        (((-(1 - ξ) * x') * ((1 - ξ) * β) -
          (1 - (1 - ξ) * critX1 β) * (1 - ξ)) / ((1 - ξ) * β) ^ 2) β := by
      have hnum : HasDerivAt (fun t ↦ 1 - (1 - ξ) * critX1 t) (0 - (1 - ξ) * x') β :=
        (hasDerivAt_const β (1 : ℝ)).fun_sub (hx'.const_mul (1 - ξ))
      have hden : HasDerivAt (fun t ↦ (1 - ξ) * t) ((1 - ξ) * 1) β :=
        (hasDerivAt_id β).const_mul (1 - ξ)
      convert hnum.fun_div hden (mul_ne_zero h1ξ.ne' hβne) using 1; ring
    have hM_sub := hterm1.fun_sub hterm2
    have heq : (-((x' * β - critX1 β * 1) / β ^ 2) * Real.log (critX1 β) +
          -(1 + critX1 β / β) * (x' / critX1 β)) -
        (((-(1 - ξ) * x') * ((1 - ξ) * β) -
          (1 - (1 - ξ) * critX1 β) * (1 - ξ)) / ((1 - ξ) * β) ^ 2) =
        (1 / (1 - ξ) - (β + critX1 β)) / β ^ 2 := by
      rw [hlogx]; field_simp [h1ξ.ne', hβne, hxne]; ring
    rw [heq] at hM_sub; rwa [← hM_eq] at hM_sub
  have hM_mono : StrictMonoOn M (Set.Ioo 0 (Real.exp (-1))) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun β ↦ (1 / (1 - ξ) - (β + critX1 β)) / β ^ 2) (convex_Ioo 0 (Real.exp (-1)))
      (fun β hβ ↦ (hM_deriv β hβ).continuousAt.continuousWithinAt)
      (fun β hβ ↦ by rw [interior_Ioo] at hβ; exact (hM_deriv β hβ).hasDerivWithinAt)
      fun β hβ ↦ ?_
    rw [interior_Ioo] at hβ
    have hx := critX1_mem_Ioo hβ
    have he_inv_lt : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9]
    have h1ξ_ge : 1 ≤ 1 / (1 - ξ) := one_le_div h1ξ |>.mpr (by linarith)
    exact div_pos (by linarith [hβ.2, hx.2]) (sq_pos_of_pos hβ.1)
  intro β hβ
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hge_mid : M β < M ((β + Real.exp (-1)) / 2) :=
    hM_mono hβ ⟨by linarith [hβ.1, he_pos], by linarith [hβ.2]⟩ (by linarith [hβ.2])
  have hev : ∀ᶠ β' in 𝓝[<] Real.exp (-1), M ((β + Real.exp (-1)) / 2) ≤ M β' := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Ioi_mem_nhds (show (β + Real.exp (-1)) / 2 < Real.exp (-1) by linarith [hβ.2])]
      with β' hgt hlt
    have hgt' : (β + Real.exp (-1)) / 2 < β' := Set.mem_Ioi.mp hgt
    exact (hM_mono ⟨by linarith [hβ.1, he_pos], by linarith [hβ.2]⟩
      ⟨by linarith [hβ.1, he_pos, hgt'], hlt⟩ hgt').le
  exact hge_mid.trans_le ((ge_of_tendsto (tendsto_fFun_critX1_nhdsLT hξ1.ne) hev).trans hc)

/-- At the threshold $\beta = e^{-1}$ with $3 - e/(1-\xi) \le c$ and $\xi < 1$, every point
$x \in (e^{-1}, 1]$ satisfies $f_{(1-\xi)e^{-1},\xi}(x) < c$. -/
theorem fFun_threshold_Ioc_lt_of_le {c ξ : ℝ} (hξ : ξ < 1)
    (hc : 3 - Real.exp 1 / (1 - ξ) ≤ c) :
    ∀ x ∈ Set.Ioc (Real.exp (-1)) 1,
      fFun ((1 - ξ) * Real.exp (-1)) ξ x < c := by
  intro x hx
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ
  have hα_pos : 0 < (1 - ξ) * Real.exp (-1) := mul_pos h1ξ (Real.exp_pos (-1))
  have hanti := strictAntiOn_fFun_of_exp_neg_one_le hα_pos hξ
    (by rw [mul_div_cancel_left₀ _ h1ξ.ne'])
  have hlt := hanti ⟨exp_neg_one_mem_Ioo.1, exp_neg_one_mem_Ioo.2.le⟩
    ⟨(Real.exp_pos (-1)).trans hx.1, hx.2⟩ hx.1
  rw [fFun_critPoint_threshold hξ.ne] at hlt
  exact hlt.trans_le hc

end LimitingCurve

/-! ### 2. Exact Mean and Variance Asymptotics (Theorem 2, Appendix E) -/

section MomentsAndAsymptotics

/-- Mean $\mu_j(n) = \mathbb{E}[V_j]$ at scaling $\gamma = 1 / (\alpha n)$ (0-based index
`j : Fin n`). -/
def muV (n : ℕ) (α ξ : ℝ) (j : Fin n) : ℝ :=
  ∫ x, sicVarV n (1 / (α * n)) ξ j x ∂(Measure.pi fun _ ↦ expMeasure 1)

/-- Definitional expansion of `muV`. -/
theorem muV_def (n : ℕ) (α ξ : ℝ) (j : Fin n) :
    muV n α ξ j = ∫ x, sicVarV n (1 / (α * n)) ξ j x ∂(Measure.pi fun _ ↦ expMeasure 1) := rfl

/-- Closed form for `muV n α ξ j`. -/
theorem muV_eq (n : ℕ) (α ξ : ℝ) (j : Fin n) :
    muV n α ξ j =
      (1 + ((j : ℝ) + 1) * (1 / (α * n)) - (j : ℝ) * (1 / (α * n)) * ξ) *
          ((harmonic n : ℝ) - harmonic j) -
        (1 / (α * n)) * ((n : ℝ) - (1 - ξ) * (j : ℝ)) :=
  integral_sicVarV_eq n (1 / (α * n)) ξ j

/-- Variance $\sigma^2_j(n) = \mathrm{Var}(V_j)$ at scaling $\gamma = 1 / (\alpha n)$ (0-based
index `j : Fin n`). -/
def varV (n : ℕ) (α ξ : ℝ) (j : Fin n) : ℝ :=
  Var[sicVarV n (1 / (α * n)) ξ j; Measure.pi fun _ ↦ expMeasure 1]

/-- Definitional expansion of `varV`. -/
theorem varV_def (n : ℕ) (α ξ : ℝ) (j : Fin n) :
    varV n α ξ j = Var[sicVarV n (1 / (α * n)) ξ j; Measure.pi fun _ ↦ expMeasure 1] := rfl

/-- Closed form for `varV n α ξ j`. -/
theorem varV_eq (n : ℕ) (α ξ : ℝ) (j : Fin n) :
    varV n α ξ j =
      (1 + ((j : ℝ) + 1) * (1 / (α * n)) - (j : ℝ) * (1 / (α * n)) * ξ) ^ 2 *
          (∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ ^ 2) -
        2 * (1 + ((j : ℝ) + 1) * (1 / (α * n)) - (j : ℝ) * (1 / (α * n)) * ξ) *
            (1 / (α * n)) * ((harmonic n : ℝ) - harmonic j) +
          (1 / (α * n)) ^ 2 * ((n : ℝ) - j + (j : ℝ) * ξ ^ 2) :=
  variance_sicVarV_eq n (1 / (α * n)) ξ j

private lemma harmonic_sub_eq_sum_Ico {j n : ℕ} (hjn : j ≤ n) :
    (harmonic n : ℝ) - harmonic j = ∑ k ∈ Finset.Ico j n, ((k : ℝ) + 1)⁻¹ := by
  have h_eq (m : ℕ) : (harmonic m : ℝ) = ∑ k ∈ Finset.range m, ((k : ℝ) + 1)⁻¹ := by
    rw [harmonic]; push_cast; rfl
  rw [h_eq n, h_eq j, ← Finset.sum_range_add_sum_Ico (fun k ↦ ((k : ℝ) + 1)⁻¹) hjn]; ring

/-- Harmonic difference bounds for 0-based `j : Fin n`:
$\log(n/(j+1)) + 1/n \le H_n - H_j \le \log(n/(j+1)) + 1/(j+1)$. -/
theorem harmonic_sub_bounds {n : ℕ} (j : Fin n) :
    Real.log (n / ((j : ℝ) + 1)) + (n : ℝ)⁻¹ ≤ (harmonic n : ℝ) - harmonic (j : ℕ) ∧
      (harmonic n : ℝ) - harmonic (j : ℕ) ≤ Real.log (n / ((j : ℝ) + 1)) + ((j : ℝ) + 1)⁻¹ := by
  have hj1_le : (j : ℕ) + 1 ≤ n := j.isLt
  have hint_eq : ∫ x in ((j : ℕ) + 1 : ℕ)..(n : ℕ), x⁻¹ = Real.log (n / ((j : ℝ) + 1)) := by
    rw [integral_inv]
    · simp only [Nat.cast_add, Nat.cast_one]
    · rw [Set.uIcc_of_le (by exact_mod_cast hj1_le)]; intro h0
      have h1 : (1 : ℝ) ≤ (((j : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      linarith [h0.1, h1]
  have hanti : AntitoneOn (fun x : ℝ ↦ x⁻¹) (Set.Icc ((j : ℕ) + 1 : ℕ) n) :=
    inv_antitoneOn_Icc_right (by positivity)
  have hcast : ∀ a b : ℕ, ∑ k ∈ Finset.Ico a b, ((k : ℝ) + 1)⁻¹ =
      ∑ k ∈ Finset.Ico (a + 1) (b + 1), (k : ℝ)⁻¹ := fun a b ↦ by
    have h1 : ∑ k ∈ Finset.Ico a b, ((k : ℝ) + 1)⁻¹ =
        ∑ k ∈ Finset.Ico a b, (((k + 1 : ℕ) : ℝ))⁻¹ :=
      Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
    rw [h1, Finset.sum_Ico_add' (fun k : ℕ ↦ (k : ℝ)⁻¹) a b (c := 1)]
  have hsum_eq : (harmonic n : ℝ) - harmonic (j : ℕ) =
      ∑ k ∈ Finset.Ico ((j : ℕ) + 1) (n + 1), (k : ℝ)⁻¹ := by
    rw [harmonic_sub_eq_sum_Ico j.isLt.le, hcast j n]
  refine ⟨?_, ?_⟩
  · have hlow := hanti.integral_le_sum_Ico hj1_le; rw [hint_eq] at hlow
    rw [hsum_eq, Finset.sum_Ico_succ_top hj1_le (fun k : ℕ ↦ (k : ℝ)⁻¹)]; linarith
  · have hup := hanti.sum_le_integral_Ico hj1_le; rw [hint_eq] at hup
    have hup' : ∑ k ∈ Finset.Ico ((j : ℕ) + 1) n, ((k : ℝ) + 1)⁻¹ ≤
        Real.log (n / ((j : ℝ) + 1)) := by simpa only [Nat.cast_add, Nat.cast_one] using hup
    have hsplit : ∑ k ∈ Finset.Ico ((j : ℕ) + 1) (n + 1), (k : ℝ)⁻¹ =
        ((j : ℝ) + 1)⁻¹ + ∑ k ∈ Finset.Ico ((j : ℕ) + 1) n, ((k : ℝ) + 1)⁻¹ := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hj1_le), Nat.succ_eq_add_one,
        hcast ((j : ℕ) + 1) n]; simp only [Nat.cast_add, Nat.cast_one]
    rw [hsum_eq, hsplit]; linarith

/-- Explicit uniform error bound on $|\mu_j(n) - f_{\alpha,\xi}((j+1)/n)|$ for $0 < \alpha$,
$\xi \in [0, 1]$, and $j \in \mathrm{Fin}\,n$. -/
theorem abs_muV_sub_fFun_le {n : ℕ} {α ξ : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Icc 0 1)
    (j : Fin n) :
    |muV n α ξ j - fFun α ξ (((j : ℝ) + 1) / n)| ≤
      ((j : ℝ) + 1)⁻¹ + (Real.log n + 1) / (α * n) := by
  set m : ℝ := (j : ℝ) + 1
  have hm_ge1 : 1 ≤ m := by simp only [m]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hm_pos : 0 < m := by linarith
  have hn_ge_m : m ≤ n := show (j : ℝ) + 1 ≤ n by exact_mod_cast j.isLt
  have hn_pos : (0 : ℝ) < n := by linarith
  have hαn_pos : 0 < α * n := mul_pos hα hn_pos
  set L : ℝ := Real.log (n / m); set r : ℝ := (harmonic n : ℝ) - harmonic (j : ℕ) - L
  have hb := harmonic_sub_bounds j
  have hr_low : (n : ℝ)⁻¹ ≤ r := by simp only [r, L, m]; linarith [hb.1]
  have hr_high : r ≤ m⁻¹ := by simp only [r, L, m]; linarith [hb.2]
  have hlog_eq : Real.log (m / n) = -L := by dsimp only [L]; rw [← Real.log_inv, inv_div]
  have hL_nonneg : 0 ≤ L := Real.log_nonneg ((one_le_div hm_pos).mpr hn_ge_m)
  have hL_le : L ≤ Real.log n :=
    Real.log_le_log (div_pos hn_pos hm_pos) (div_le_self hn_pos.le hm_ge1)
  have hlogn_nonneg : 0 ≤ Real.log n := Real.log_nonneg (hm_ge1.trans hn_ge_m)
  have hm_inv_le : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm_ge1
  have hdiff : muV n α ξ j - fFun α ξ (m / n) =
      (1 + ((1 - ξ) * m + ξ) / (α * n)) * r + (ξ / (α * n)) * L - (1 - ξ) / (α * n) := by
    rw [muV_eq, fFun_def, hlog_eq, show (harmonic n : ℝ) - harmonic (j : ℕ) = L + r by
      simp only [r]; ring, show ((j : ℝ) + 1) = m from rfl, show (j : ℝ) = m - 1 by
      simp only [m]; ring]
    field_simp [hα.ne', hn_pos.ne']; ring
  have hcoeff_nn : 0 ≤ 1 + ((1 - ξ) * m + ξ) / (α * n) :=
    add_nonneg one_pos.le (div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hξ.2) hm_pos.le)
      hξ.1) hαn_pos.le)
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hstep1 : (1 + ((1 - ξ) * m + ξ) / (α * n)) * (n : ℝ)⁻¹ +
        (ξ / (α * n)) * L - (1 - ξ) / (α * n) ≤ muV n α ξ j - fFun α ξ (m / n) := by
      rw [hdiff]; gcongr
    have hpos : 0 ≤ (1 + ((1 - ξ) * m + ξ) / (α * n)) * (n : ℝ)⁻¹ + (ξ / (α * n)) * L :=
      add_nonneg (mul_nonneg hcoeff_nn (inv_nonneg.mpr hn_pos.le))
        (mul_nonneg (div_nonneg hξ.1 hαn_pos.le) hL_nonneg)
    have hdiv_le : (1 - ξ) / (α * n) ≤ (Real.log n + 1) / (α * n) := by
      gcongr; linarith [hξ.1, hlogn_nonneg]
    have hm_nn : (0 : ℝ) ≤ m⁻¹ := by positivity
    linarith
  · have hstep1 : muV n α ξ j - fFun α ξ (m / n) ≤
        (1 + ((1 - ξ) * m + ξ) / (α * n)) * m⁻¹ + (ξ / (α * n)) * L - (1 - ξ) / (α * n) := by
      rw [hdiff]; gcongr
    have halg : (1 + ((1 - ξ) * m + ξ) / (α * n)) * m⁻¹ + (ξ / (α * n)) * L -
        (1 - ξ) / (α * n) = m⁻¹ + (ξ / (α * n)) * (L + m⁻¹) := by
      field_simp [hm_pos.ne', hαn_pos.ne']; ring
    have hterm : (ξ / (α * n)) * (L + m⁻¹) ≤ (Real.log n + 1) / (α * n) := by
      calc (ξ / (α * n)) * (L + m⁻¹) ≤ (1 / (α * n)) * (Real.log n + 1) := by gcongr; exact hξ.2
        _ = (Real.log n + 1) / (α * n) := by ring
    linarith

private lemma tendsto_log_add_one_div_atTop :
    Tendsto (fun n : ℕ ↦ (Real.log n + 1) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ ↦ Real.log n / n + (1 : ℝ) / n) atTop (𝓝 0) := by
    simpa only [add_zero] using hlog.add hinv
  exact hsum.congr fun n ↦ by ring

/-- Mean Cesàro convergence: for $0 < \alpha$ and $\xi \in [0, 1]$,
$\frac{1}{n} \sum_{j=0}^{n-1} |\mu_j(n) - f_{\alpha,\xi}((j+1)/n)| \to 0$ as $n \to \infty$. -/
theorem tendsto_inv_mul_sum_abs_muV_sub_fFun {α ξ : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Icc 0 1) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * ∑ j : Fin n, |muV n α ξ j - fFun α ξ (((j : ℝ) + 1) / n)|)
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ (1 + α⁻¹) * ((Real.log n + 1) / n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_log_add_one_div_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with n
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum_le : ∑ j : Fin n, |muV n α ξ j - fFun α ξ (((j : ℝ) + 1) / n)| ≤
        (harmonic n : ℝ) + (n : ℝ) * ((Real.log n + 1) / (α * n)) := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ ↦
        abs_muV_sub_fFun_le hα hξ j
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun k ↦ ((k : ℝ) + 1)⁻¹) n] at h1
      simpa [harmonic] using h1
    calc (n : ℝ)⁻¹ * ∑ j : Fin n, |muV n α ξ j - fFun α ξ (((j : ℝ) + 1) / n)|
        ≤ (n : ℝ)⁻¹ * ((harmonic n : ℝ) + (n : ℝ) * ((Real.log n + 1) / (α * n))) := by gcongr
      _ ≤ (n : ℝ)⁻¹ * ((1 + Real.log n) + (n : ℝ) * ((Real.log n + 1) / (α * n))) := by
          gcongr; exact harmonic_le_one_add_log n
      _ = (1 + α⁻¹) * ((Real.log n + 1) / n) := by field_simp [hα.ne', hn_pos.ne']; ring

/-- For a fixed 0-based index `j : ℕ` and `0 < α`, $\mu_j(n) \to +\infty$ as $n \to \infty$. -/
theorem tendsto_muV_fixed {α : ℝ} (hα : 0 < α) (ξ : ℝ) (j : ℕ) :
    Tendsto (fun n ↦ if hj : j < n then muV n α ξ ⟨j, hj⟩ else 0) atTop atTop := by
  have hdiv : ∀ c : ℝ, Tendsto (fun n : ℕ ↦ c / (α * n)) atTop (𝓝 0) := fun c ↦
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.pos_mul_atTop hα tendsto_natCast_atTop_atTop)
  have hA : Tendsto (fun n : ℕ ↦ 1 + ((j : ℝ) + 1 - (j : ℝ) * ξ) / (α * n)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (hdiv _)
  have hB : Tendsto (fun n : ℕ ↦ ((n : ℝ) - (1 - ξ) * j) / (α * n)) atTop (𝓝 (1 / α)) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 / α - ((1 - ξ) * j) / (α * n)) atTop (𝓝 (1 / α)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / α)).sub (hdiv _)
    refine hsub.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
    field_simp [hα.ne', (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  have hH_low : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / ((j : ℝ) + 1))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity : (0 : ℝ) < (j : ℝ) + 1))
  have hH : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) - harmonic j) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hH_low
    filter_upwards [eventually_gt_atTop j] with n hn
    linarith [(harmonic_sub_bounds ⟨j, hn⟩).1, (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)]
  have hmain : Tendsto (fun n : ℕ ↦
      (1 + ((j : ℝ) + 1 - (j : ℝ) * ξ) / (α * n)) * ((harmonic n : ℝ) - harmonic j) -
        ((n : ℝ) - (1 - ξ) * j) / (α * n)) atTop atTop := by
    simpa only [sub_eq_add_neg] using (Filter.Tendsto.pos_mul_atTop one_pos hA hH).atTop_add hB.neg
  refine hmain.congr' ?_; filter_upwards [eventually_gt_atTop j] with n hn
  rw [dite_eq_left hn, muV_eq]; ring

/-- Fixed-index variance limit $\mathrm{Var}(V_j) \to \pi^2/6 - \sum_{k < j} (k+1)^{-2}$. -/
theorem tendsto_varV_fixed {α : ℝ} (hα : 0 < α) (ξ : ℝ) (j : ℕ) :
    Tendsto (fun n ↦ if hj : j < n then varV n α ξ ⟨j, hj⟩ else 0) atTop
      (𝓝 (Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range j, ((k : ℝ) + 1)⁻¹ ^ 2)) := by
  have hinv_an : Tendsto (fun n : ℕ ↦ (α * n)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_const_nhds.pos_mul_atTop hα tendsto_natCast_atTop_atTop)
  have ha : Tendsto (fun n : ℕ ↦ 1 + ((j : ℝ) + 1 - (j : ℝ) * ξ) / (α * n)) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero, div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (j : ℝ) + 1 - (j : ℝ) * ξ)).mul hinv_an)
  have hzeta_shift : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) (Real.pi ^ 2 / 6) := by
    have hs := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    rw [show ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2 = 0 by simp, sub_zero] at hs
    exact hs.congr_fun fun k ↦ by push_cast; rw [one_div, inv_pow]
  have hsum_sq : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Ico j n, ((k : ℝ) + 1)⁻¹ ^ 2) atTop
      (𝓝 (Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range j, ((k : ℝ) + 1)⁻¹ ^ 2)) := by
    refine (hzeta_shift.tendsto_sum_nat.sub_const _).congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hjn
    rw [← Finset.sum_range_add_sum_Ico (fun k ↦ ((k : ℝ) + 1)⁻¹ ^ 2) hjn]; ring
  have hH_div : Tendsto (fun n : ℕ ↦ ((harmonic n : ℝ) - harmonic j) / (α * n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using
        (tendsto_const_nhds (x := α⁻¹)).mul tendsto_log_add_one_div_atTop) ?_ ?_
    · filter_upwards [eventually_ge_atTop j] with n hjn
      refine div_nonneg ?_ (by positivity)
      rw [harmonic_sub_eq_sum_Ico hjn]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    · filter_upwards [eventually_ge_atTop (max j 1)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hn)
      have hharm_nn : (0 : ℝ) ≤ harmonic j := by
        rw [harmonic]; push_cast; exact Finset.sum_nonneg fun _ _ ↦ by positivity
      calc ((harmonic n : ℝ) - harmonic j) / (α * n) ≤ (Real.log n + 1) / (α * n) := by
            gcongr; linarith [harmonic_le_one_add_log n]
        _ = α⁻¹ * ((Real.log n + 1) / n) := by ring
  have hmid : Tendsto (fun n : ℕ ↦ 2 * (1 + ((j : ℝ) + 1 - (j : ℝ) * ξ) / (α * n)) *
      (((harmonic n : ℝ) - harmonic j) / (α * n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_const_nhds.mul ha).mul hH_div)
  have hlast : Tendsto (fun n : ℕ ↦ (1 / (α * n)) ^ 2 * ((n : ℝ) - j + (j : ℝ) * ξ ^ 2))
      atTop (𝓝 0) := by
    have hdiv1 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_const_nhds.pos_mul_atTop (sq_pos_of_pos hα) tendsto_natCast_atTop_atTop)
    have hdiv2 : Tendsto (fun n : ℕ ↦ (-(j : ℝ) + (j : ℝ) * ξ ^ 2) * (α * n)⁻¹ ^ 2)
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_pow two_ne_zero] using
        (tendsto_const_nhds (x := -(j : ℝ) + (j : ℝ) * ξ ^ 2)).mul (hinv_an.pow 2)
    have hsum : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (α ^ 2 * n) +
        (-(j : ℝ) + (j : ℝ) * ξ ^ 2) * (α * n)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa only [add_zero] using hdiv1.add hdiv2
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    field_simp [hα.ne', (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]; ring
  have hmain := (((ha.pow 2).mul hsum_sq).sub hmid).add hlast
  simp only [one_pow, one_mul, sub_zero, add_zero] at hmain
  refine hmain.congr' ?_; filter_upwards [eventually_gt_atTop j] with n hn
  rw [dite_eq_left hn, varV_eq]; ring

/-- Fixed-index coefficient of variation limit $\sigma_j(n) / \mu_j(n) \to 0$ for `0 < α`. -/
theorem tendsto_sqrt_varV_div_muV_fixed {α : ℝ} (hα : 0 < α) (ξ : ℝ) (j : ℕ) :
    Tendsto (fun n ↦ if hj : j < n then Real.sqrt (varV n α ξ ⟨j, hj⟩) / muV n α ξ ⟨j, hj⟩
        else 0) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (if hj : j < n then varV n α ξ ⟨j, hj⟩ else 0))
      atTop (𝓝 (Real.sqrt (Real.pi ^ 2 / 6 - ∑ k ∈ Finset.range j, ((k : ℝ) + 1)⁻¹ ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_varV_fixed hα ξ j)
  refine (hsqrt.div_atTop (tendsto_muV_fixed hα ξ j)).congr' ?_
  filter_upwards [eventually_gt_atTop j] with n hn; simp only [dite_eq_left hn]

private lemma prob_abs_sicVarV_sub_muV_ge_le {n : ℕ} (α ξ : ℝ) (j : Fin n) {δ : ℝ}
    (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {y | δ ≤ |sicVarV n (1 / (α * n)) ξ j y - muV n α ξ j|} ≤
      varV n α ξ j / δ ^ 2 := by
  have hcheb := ProbabilityTheory.measureReal_abs_sub_linearComb_ge_le n one_pos
    (fun k : Fin n ↦ bCoeff (1 / (α * n)) ξ j k) hδ
  rw [show (∑ k : Fin n, bCoeff (1 / (α * n)) ξ j k) / 1 = muV n α ξ j by
      rw [div_one, muV_def, integral_sicVarV],
    show (∑ k : Fin n, bCoeff (1 / (α * n)) ξ j k ^ 2) / 1 ^ 2 = varV n α ξ j by
      rw [one_pow, div_one, varV_def, variance_sicVarV]] at hcheb
  simpa only [sicVarV_def] using hcheb

private lemma prob_abs_div_sub_one_gt_le {n : ℕ} (α ξ : ℝ) (j : Fin n) {ε : ℝ} (hε : 0 < ε)
    (hmu : muV n α ξ j ≠ 0) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {y | ε < |sicVarV n (1 / (α * n)) ξ j y / muV n α ξ j - 1|} ≤
      (varV n α ξ j / (muV n α ξ j) ^ 2) / ε ^ 2 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have habs_pos : 0 < |muV n α ξ j| := abs_pos.mpr hmu
  have hevent : {y : Fin n → ℝ | ε < |sicVarV n (1 / (α * n)) ξ j y / muV n α ξ j - 1|} ⊆
      {y : Fin n → ℝ | ε * |muV n α ξ j| ≤ |sicVarV n (1 / (α * n)) ξ j y - muV n α ξ j|} := by
    intro y hy; simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [show sicVarV n (1 / (α * n)) ξ j y / muV n α ξ j - 1 =
      (sicVarV n (1 / (α * n)) ξ j y - muV n α ξ j) / muV n α ξ j by field_simp [hmu],
      abs_div, lt_div_iff₀ habs_pos] at hy
    exact hy.le
  calc (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {y | ε < |sicVarV n (1 / (α * n)) ξ j y / muV n α ξ j - 1|}
      ≤ (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
          {y | ε * |muV n α ξ j| ≤ |sicVarV n (1 / (α * n)) ξ j y - muV n α ξ j|} :=
        measureReal_mono hevent
    _ ≤ varV n α ξ j / (ε * |muV n α ξ j|) ^ 2 :=
        prob_abs_sicVarV_sub_muV_ge_le α ξ j (mul_pos hε habs_pos)
    _ = (varV n α ξ j / (muV n α ξ j) ^ 2) / ε ^ 2 := by rw [mul_pow, sq_abs]; ring

private lemma tendsto_prob_div_one_of_cov {α ξ ε : ℝ} (hε : 0 < ε) {p : ℕ → Prop}
    [DecidablePred p] (idx : ∀ n, p n → Fin n)
    (hcov : Tendsto (fun n ↦ if hn : p n then
        Real.sqrt (varV n α ξ (idx n hn)) / muV n α ξ (idx n hn) else 0) atTop (𝓝 0))
    (hev_ne : ∀ᶠ n in atTop, ∃ hn : p n, muV n α ξ (idx n hn) ≠ 0) :
    Tendsto (fun n ↦ if hn : p n then
        (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
          {y | ε < |sicVarV n (1 / (α * n)) ξ (idx n hn) y / muV n α ξ (idx n hn) - 1|}
      else 0) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n ↦ if hn : p n then
      varV n α ξ (idx n hn) / (muV n α ξ (idx n hn)) ^ 2 else 0) atTop (𝓝 0) := by
    have h2 := hcov.pow 2; rw [zero_pow (by norm_num)] at h2
    refine h2.congr' ?_; filter_upwards [hev_ne] with n ⟨hn, _⟩
    simp only [dite_eq_left hn, div_pow]
    congr 1; exact Real.sq_sqrt (by rw [varV_def]; exact variance_nonneg _ _)
  have hupper : Tendsto (fun n ↦ (if hn : p n then
      varV n α ξ (idx n hn) / (muV n α ξ (idx n hn)) ^ 2 else 0) / ε ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using hsq.div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with n; split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
  · filter_upwards [hev_ne] with n ⟨hn, hmu_ne⟩
    simp only [dite_eq_left hn]; exact prob_abs_div_sub_one_gt_le α ξ (idx n hn) hε hmu_ne

/-- For a fixed 0-based index `j : ℕ`, `0 < α`, and `ε > 0`,
$\mathbb{P}(|V_j / \mu_j(n) - 1| > \varepsilon) \to 0$. -/
theorem tendsto_prob_abs_sicVarV_div_muV_sub_one_gt_fixed {α : ℝ} (hα : 0 < α) (ξ : ℝ)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ if hj : j < n then
        (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
          {y | ε < |sicVarV n (1 / (α * n)) ξ ⟨j, hj⟩ y / muV n α ξ ⟨j, hj⟩ - 1|}
      else 0) atTop (𝓝 0) := by
  refine tendsto_prob_div_one_of_cov hε (fun n hn ↦ ⟨j, hn⟩)
    (tendsto_sqrt_varV_div_muV_fixed hα ξ j) ?_
  filter_upwards [eventually_gt_atTop j,
    (tendsto_muV_fixed hα ξ j).eventually_gt_atTop 0] with n hn hpos
  rw [dite_eq_left hn] at hpos; exact ⟨hn, hpos.ne'⟩

/-- Upper bound on variance $\sigma^2_j(n)$ for $0 < \alpha$, $\xi \in [0, 1]$, and
`j : Fin n`. -/
theorem varV_le {n : ℕ} {α ξ : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Icc 0 1) (j : Fin n) :
    varV n α ξ j ≤
      (1 + ((j : ℝ) + 1) / (α * n)) ^ 2 * ((n - (j : ℕ) : ℕ) : ℝ) / ((j : ℝ) + 1) ^ 2 +
        (α ^ 2 * n)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hαn_pos : 0 < α * n := mul_pos hα hn_pos
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  set a : ℝ := 1 + ((j : ℝ) + 1) * (1 / (α * n)) - (j : ℝ) * (1 / (α * n)) * ξ
  have ha_ge1 : 1 ≤ a := by
    rw [show a = 1 + ((1 - ξ) * (j : ℝ) + 1) / (α * n) by simp only [a]; ring]
    exact le_add_of_nonneg_right (div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hξ.2)
      (Nat.cast_nonneg _)) zero_le_one) hαn_pos.le)
  have ha_le : a ≤ 1 + ((j : ℝ) + 1) / (α * n) := by
    have hnn : 0 ≤ (j : ℝ) * (1 / (α * n)) * ξ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hαn_pos.le)) hξ.1
    have hid : ((j : ℝ) + 1) * (1 / (α * n)) = ((j : ℝ) + 1) / (α * n) := by ring
    simp only [a]; linarith
  have hsum_le : ∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ ^ 2 ≤
      ((n - (j : ℕ) : ℕ) : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    calc ∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ ^ 2
        ≤ ∑ _k ∈ Finset.Ico (j : ℕ) n, ((j : ℝ) + 1)⁻¹ ^ 2 := Finset.sum_le_sum fun k hk ↦ by
          have hjk : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (Finset.mem_Ico.mp hk).1 1
          rw [inv_pow, inv_pow]
          exact inv_anti₀ (sq_pos_of_pos hj1_pos) (sq_le_sq' (by linarith) hjk)
      _ = ((n - (j : ℕ) : ℕ) : ℝ) / ((j : ℝ) + 1) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
  have hmid_nn : 0 ≤ 2 * a * (1 / (α * n)) * ((harmonic n : ℝ) - harmonic j) := by
    have hH : 0 ≤ (harmonic n : ℝ) - harmonic j := by
      rw [harmonic_sub_eq_sum_Ico j.isLt.le]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith))
      (one_div_nonneg.mpr hαn_pos.le)) hH
  have hlast_le : (1 / (α * n)) ^ 2 * ((n : ℝ) - j + (j : ℝ) * ξ ^ 2) ≤ (α ^ 2 * n)⁻¹ := by
    have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith [hξ.1, hξ.2]
    have hnj : (n : ℝ) - j + (j : ℝ) * ξ ^ 2 ≤ n := by nlinarith [hξ2, Nat.cast_nonneg (α := ℝ) j]
    refine (mul_le_mul_of_nonneg_left hnj (sq_nonneg _)).trans_eq ?_
    field_simp [hα.ne', hn_pos.ne']
  rw [varV_eq]
  change a ^ 2 * (∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ ^ 2) -
      2 * a * (1 / (α * n)) * ((harmonic n : ℝ) - harmonic j) +
      (1 / (α * n)) ^ 2 * ((n : ℝ) - j + (j : ℝ) * ξ ^ 2) ≤ _
  have hterm1 : a ^ 2 * (∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ ^ 2) ≤
      (1 + ((j : ℝ) + 1) / (α * n)) ^ 2 * ((n - (j : ℕ) : ℕ) : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    calc a ^ 2 * (∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ ^ 2)
        ≤ (1 + ((j : ℝ) + 1) / (α * n)) ^ 2 * (((n - (j : ℕ) : ℕ) : ℝ) / ((j : ℝ) + 1) ^ 2) :=
          mul_le_mul (sq_le_sq' (by linarith) ha_le) hsum_le
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = _ := by ring
  linarith

private lemma tendsto_nat_inv_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_add_one_div_of_tendsto_div {h : ℕ → ℕ} {x : ℝ}
    (hhx : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ ((h n : ℝ) + 1) / n) atTop (𝓝 x) := by
  have heq : (fun n : ℕ ↦ ((h n : ℝ) + 1) / n) =ᶠ[atTop] fun n : ℕ ↦ (h n : ℝ) / n + (n : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  have hsum : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n + (n : ℝ)⁻¹) atTop (𝓝 x) := by
    simpa only [add_zero] using hhx.add tendsto_nat_inv_atTop
  exact hsum.congr' heq.symm

/-- Proportional-index variance limit $\mathrm{Var}(V_{h(n)}) \to 0$ as $h(n)/n \to x$. -/
theorem tendsto_varV_proportional {α ξ : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Icc 0 1)
    {h : ℕ → ℕ} (hh : ∀ᶠ n in atTop, h n < n) {x : ℝ} (hx : x ∈ Set.Ioc 0 1)
    (hhx : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n ↦ if hn : h n < n then varV n α ξ ⟨h n, hn⟩ else 0) atTop (𝓝 0) := by
  have hhx1 := tendsto_add_one_div_of_tendsto_div hhx
  have hrem : Tendsto (fun n : ℕ ↦ ((n - h n : ℕ) : ℝ) / n) atTop (𝓝 (1 - x)) := by
    refine (tendsto_const_nhds.sub hhx).congr' ?_
    filter_upwards [hh, eventually_ge_atTop 1] with n hn hn1
    rw [Nat.cast_sub hn.le]; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  have hfirst : Tendsto (fun n : ℕ ↦
      (1 + (((h n : ℝ) + 1) / n) / α) ^ 2 * (((n - h n : ℕ) : ℝ) / n) /
        (((h n : ℝ) + 1) / n) ^ 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have hnum := (((tendsto_const_nhds (x := (1 : ℝ))).add (hhx1.div_const α)).pow 2).mul hrem
    simpa only [Pi.div_apply, mul_zero] using
      (hnum.div (hhx1.pow 2) (pow_ne_zero 2 hx.1.ne')).mul tendsto_nat_inv_atTop
  have hsec : Tendsto (fun n : ℕ ↦ (α ^ 2 * n)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_const_nhds.pos_mul_atTop (sq_pos_of_pos hα) tendsto_natCast_atTop_atTop)
  have hupper : Tendsto (fun n : ℕ ↦
      (1 + (((h n : ℝ) + 1) / n) / α) ^ 2 * (((n - h n : ℕ) : ℝ) / n) /
        (((h n : ℝ) + 1) / n) ^ 2 * (n : ℝ)⁻¹ + (α ^ 2 * n)⁻¹) atTop (𝓝 0) := by
    simpa only [add_zero] using hfirst.add hsec
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with n; split_ifs; exacts [by rw [varV_def]; exact variance_nonneg _ _, le_rfl]
  · filter_upwards [hh, eventually_ge_atTop 1] with n hn hn1
    simp only [dite_eq_left hn]
    refine (varV_le hα hξ ⟨h n, hn⟩).trans_eq ?_
    field_simp [hα.ne', (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0),
      ((by positivity : (0 : ℝ) < (h n : ℝ) + 1).ne')]

/-- Proportional-index mean limit $\mu_{h(n)}(n) \to f_{\alpha,\xi}(x)$ as $h(n)/n \to x$. -/
theorem tendsto_muV_proportional {α ξ : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Icc 0 1)
    {h : ℕ → ℕ} (hh : ∀ᶠ n in atTop, h n < n) {x : ℝ} (hx : x ∈ Set.Ioc 0 1)
    (hhx : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n ↦ if hn : h n < n then muV n α ξ ⟨h n, hn⟩ else 0) atTop
      (𝓝 (fFun α ξ x)) := by
  have hhx1 := tendsto_add_one_div_of_tendsto_div hhx
  have h1' : Tendsto (fun n : ℕ ↦ ((h n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have hd := tendsto_nat_inv_atTop.div hhx1 hx.1.ne'; rw [zero_div] at hd
    refine hd.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Pi.div_apply]; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  have h2 : Tendsto (fun n : ℕ ↦ (Real.log n + 1) / (α * n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := α⁻¹)).mul tendsto_log_add_one_div_atTop).congr fun n ↦ by ring
  have herr_lim : Tendsto (fun n : ℕ ↦ ((h n : ℝ) + 1)⁻¹ + (Real.log n + 1) / (α * n))
      atTop (𝓝 0) := by simpa only [add_zero] using h1'.add h2
  have hdiff_lim : Tendsto (fun n ↦
      (if hn : h n < n then muV n α ξ ⟨h n, hn⟩ else 0) - fFun α ξ (((h n : ℝ) + 1) / n))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hh] with n hn
    simp only [dite_eq_left hn, Real.norm_eq_abs]; exact abs_muV_sub_fFun_le hα hξ ⟨h n, hn⟩
  simpa only [zero_add] using
    (hdiff_lim.add ((continuousAt_fFun hx.1).tendsto.comp hhx1)).congr fun n ↦ sub_add_cancel _ _

/-- Proportional-index concentration: for $h(n)/n \to x \in (0, 1]$, $0 < \alpha$, $\xi \in [0, 1]$,
and $\varepsilon > 0$, $\mathbb{P}(|V_{h(n)} - \mu_{h(n)}(n)| > \varepsilon) \to 0$. -/
theorem tendsto_prob_abs_sicVarV_sub_muV_gt_proportional {α ξ : ℝ} (hα : 0 < α)
    (hξ : ξ ∈ Set.Icc 0 1) {h : ℕ → ℕ} (hh : ∀ᶠ n in atTop, h n < n) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 1) (hhx : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop (𝓝 x))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ if hn : h n < n then
        (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
          {y | ε < |sicVarV n (1 / (α * n)) ξ ⟨h n, hn⟩ y - muV n α ξ ⟨h n, hn⟩|}
      else 0) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n ↦
      (if hn : h n < n then varV n α ξ ⟨h n, hn⟩ else 0) / ε ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_varV_proportional hα hξ hh hx hhx).div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n ↦ by split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]) ?_
  filter_upwards [hh] with n hn; simp only [dite_eq_left hn]
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact (measureReal_mono fun _ hy ↦ (Set.mem_ofPred_eq.mp hy).le).trans
    (prob_abs_sicVarV_sub_muV_ge_le α ξ ⟨h n, hn⟩ hε)

private lemma tendsto_sqrt_varV_proportional {α ξ : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Icc 0 1)
    {h : ℕ → ℕ} (hh : ∀ᶠ n in atTop, h n < n) {x : ℝ} (hx : x ∈ Set.Ioc 0 1)
    (hhx : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n ↦ Real.sqrt (if hn : h n < n then varV n α ξ ⟨h n, hn⟩ else 0))
      atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp (tendsto_varV_proportional hα hξ hh hx hhx)

/-- Proportional index, non-zero limiting curve $f_{\alpha,\xi}(x) \ne 0$:
$\sigma_{h(n)}(n) / |\mu_{h(n)}(n)| \to 0$. -/
theorem tendsto_sqrt_varV_div_abs_muV_proportional {α ξ : ℝ} (hα : 0 < α)
    (hξ : ξ ∈ Set.Icc 0 1) {h : ℕ → ℕ} (hh : ∀ᶠ n in atTop, h n < n) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 1) (hhx : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop (𝓝 x))
    (hf : fFun α ξ x ≠ 0) :
    Tendsto (fun n ↦ if hn : h n < n then
        Real.sqrt (varV n α ξ ⟨h n, hn⟩) / |muV n α ξ ⟨h n, hn⟩|
      else 0) atTop (𝓝 0) := by
  have hdiv := (tendsto_sqrt_varV_proportional hα hξ hh hx hhx).div
    (tendsto_muV_proportional hα hξ hh hx hhx).abs (abs_ne_zero.mpr hf)
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_; filter_upwards [hh] with n hn; simp only [Pi.div_apply, dite_eq_left hn]

/-- Proportional index, non-zero limiting curve $f_{\alpha,\xi}(x) \ne 0$:
$\sigma_{h(n)}(n) / \mu_{h(n)}(n) \to 0$. -/
theorem tendsto_sqrt_varV_div_muV_proportional {α ξ : ℝ} (hα : 0 < α) (hξ : ξ ∈ Set.Icc 0 1)
    {h : ℕ → ℕ} (hh : ∀ᶠ n in atTop, h n < n) {x : ℝ} (hx : x ∈ Set.Ioc 0 1)
    (hhx : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop (𝓝 x)) (hf : fFun α ξ x ≠ 0) :
    Tendsto (fun n ↦ if hn : h n < n then
        Real.sqrt (varV n α ξ ⟨h n, hn⟩) / muV n α ξ ⟨h n, hn⟩
      else 0) atTop (𝓝 0) := by
  have hdiv := (tendsto_sqrt_varV_proportional hα hξ hh hx hhx).div
    (tendsto_muV_proportional hα hξ hh hx hhx) hf
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_; filter_upwards [hh] with n hn; simp only [Pi.div_apply, dite_eq_left hn]

/-- Proportional index, non-zero limiting curve $f_{\alpha,\xi}(x) \ne 0$:
$\mathbb{P}(|V_{h(n)} / \mu_{h(n)}(n) - 1| > \varepsilon) \to 0$ for $\varepsilon > 0$. -/
theorem tendsto_prob_abs_sicVarV_div_muV_sub_one_gt_proportional {α ξ : ℝ} (hα : 0 < α)
    (hξ : ξ ∈ Set.Icc 0 1) {h : ℕ → ℕ} (hh : ∀ᶠ n in atTop, h n < n) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 1) (hhx : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop (𝓝 x))
    (hf : fFun α ξ x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ if hn : h n < n then
        (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
          {y | ε < |sicVarV n (1 / (α * n)) ξ ⟨h n, hn⟩ y / muV n α ξ ⟨h n, hn⟩ - 1|}
      else 0) atTop (𝓝 0) := by
  refine tendsto_prob_div_one_of_cov hε (fun n hn ↦ ⟨h n, hn⟩)
    (tendsto_sqrt_varV_div_muV_proportional hα hξ hh hx hhx hf) ?_
  filter_upwards [hh, (tendsto_muV_proportional hα hξ hh hx hhx).abs.eventually
    (Ioi_mem_nhds (abs_pos.mpr hf))] with n hn hpos
  rw [dite_eq_left hn] at hpos; exact ⟨hn, abs_pos.mp hpos⟩

end MomentsAndAsymptotics

/-! ### 3. Explicit Counterexample Witnesses -/

section Errata

private lemma sicVarV_last_zero (n : ℕ) (γ : ℝ) (hn : n - 1 < n) (x : Fin n → ℝ) :
    sicVarV n γ 0 ⟨n - 1, hn⟩ x = (n : ℝ)⁻¹ * x ⟨n - 1, hn⟩ := by
  rw [sicVarV_apply]
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hsum : ∑ k : Fin n, bCoeff γ 0 (n - 1) k * x k =
      bCoeff γ 0 (n - 1) (n - 1) * x ⟨n - 1, hn⟩ :=
    Finset.sum_eq_single (⟨n - 1, hn⟩ : Fin n) (fun k _ hkne ↦ by
      have hk := k.isLt; have hval : (k : ℕ) ≠ n - 1 := fun h ↦ hkne (Fin.ext h)
      simp [bCoeff_apply_lt (by omega : (k : ℕ) < n - 1)]) (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsum, bCoeff_apply_le le_rfl, show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by
      rw [Nat.cast_sub hn_pos]; ring,
    show (1 + (n : ℝ) * γ - ((n - 1 : ℕ) : ℝ) * γ * 0) / (n : ℝ) - γ = (n : ℝ)⁻¹ by
      field_simp [hne]; ring]

/-- Counterexample showing $\sigma_{n-1}(n)/\mu_{n-1}(n) \to 0$ and
$V_{n-1}/\mu_{n-1}(n) \xrightarrow{P} 1$ fail at $j = n - 1$ for perfect SIC ($\xi = 0$):
for every $0 < n$ and $\alpha \in \mathbb{R}$, $\sigma_{n-1}(n)/\mu_{n-1}(n) = 1$ and
$\mathbb{P}(|V_{n-1}/\mu_{n-1}(n) - 1| > 1/2) = 1 - \exp(-1/2) + \exp(-3/2)$. -/
theorem erratum_theorem2_weakest_ratio_cov {n : ℕ} (α : ℝ) (hn : n - 1 < n) :
    Real.sqrt (varV n α 0 ⟨n - 1, hn⟩) / muV n α 0 ⟨n - 1, hn⟩ = 1 ∧
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
          {y | (1 / 2 : ℝ) < |sicVarV n (1 / (α * n)) 0 ⟨n - 1, hn⟩ y /
            muV n α 0 ⟨n - 1, hn⟩ - 1|} =
        1 - Real.exp (-1 / 2) + Real.exp (-3 / 2) := by
  have hn1 : 1 ≤ n := Nat.zero_lt_of_lt hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hIco : Finset.Ico (n - 1) n = {n - 1} := by ext k; simp; omega
  have hharm : (harmonic n : ℝ) - harmonic (n - 1) = (n : ℝ)⁻¹ := by
    rw [harmonic_sub_eq_sum_Ico (Nat.sub_le n 1), hIco, Finset.sum_singleton, Nat.cast_sub hn1]
    ring
  have hsum2 : ∑ k ∈ Finset.Ico (n - 1) n, ((k : ℝ) + 1)⁻¹ ^ 2 = (n : ℝ)⁻¹ ^ 2 := by
    rw [hIco, Finset.sum_singleton, Nat.cast_sub hn1]; ring
  have hmu : muV n α 0 ⟨n - 1, hn⟩ = (n : ℝ)⁻¹ := by
    rw [muV_eq]; simp only [Nat.cast_sub hn1, hharm]
    by_cases hα : α = 0 <;> field_simp [hn_pos.ne', hα] <;> ring
  have hvar : varV n α 0 ⟨n - 1, hn⟩ = (n : ℝ)⁻¹ ^ 2 := by
    rw [varV_eq]; simp only [Nat.cast_sub hn1, hharm, hsum2]
    by_cases hα : α = 0 <;> field_simp [hn_pos.ne', hα] <;> ring
  refine ⟨by rw [hvar, hmu, Real.sqrt_sq (by positivity), div_self (by positivity)], ?_⟩
  rw [hmu]
  have hevent : {y : Fin n → ℝ | (1 / 2 : ℝ) < |sicVarV n (1 / (α * n)) 0 ⟨n - 1, hn⟩ y /
        (n : ℝ)⁻¹ - 1|} =
      (fun y : Fin n → ℝ ↦ y ⟨n - 1, hn⟩) ⁻¹' (Set.Iio (1 / 2) ∪ Set.Ioi (3 / 2)) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      sicVarV_last_zero, mul_div_cancel_left₀ _ (inv_ne_zero hn_pos.ne'), lt_abs]
    constructor <;> intro h <;> rcases h with h | h <;> [right; left; right; left] <;> linarith
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have heval : (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
      ((fun y : Fin n → ℝ ↦ y ⟨n - 1, hn⟩) ⁻¹' (Set.Iio (1 / 2) ∪ Set.Ioi (3 / 2))) =
      (expMeasure 1).real (Set.Iio (1 / 2) ∪ Set.Ioi (3 / 2)) := by
    conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) ⟨n - 1, hn⟩).map_eq]
    exact (map_measureReal_apply (measurable_pi_apply _)
      (measurableSet_Iio.union measurableSet_Ioi)).symm
  have hIio : (expMeasure 1).real (Set.Iio (1 / 2)) = 1 - Real.exp (-1 / 2) := by
    rw [← Set.compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ,
      measureReal_congr (Ioi_ae_eq_Ici (μ := expMeasure 1) (a := 1 / 2)).symm,
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos (1 / 2), ite_eq_left (by norm_num)]
    ring_nf
  have hIoi : (expMeasure 1).real (Set.Ioi (3 / 2)) = Real.exp (-3 / 2) := by
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure one_pos (3 / 2), ite_eq_left (by norm_num)]
    ring_nf
  rw [hevent, heval, measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]) measurableSet_Ioi, hIio, hIoi]

/-- Counterexample showing that at an interior root $f_{\alpha,\xi}(x_0) = 0$ with
$x_0 \in (0, 1)$, $\alpha = 1/10$, $\xi = 0$, and sequence
$h(n) = \lfloor x_0 n \rfloor + \lfloor \sqrt{n} \rfloor$,
relative standard deviation vanishing $\sigma_{h(n)}(n)/|\mu_{h(n)}(n)| \to 0$ fails. -/
theorem erratum_theorem2_root_ratio_cov :
    ∃ (α ξ : ℝ) (_ : 0 < α) (_ : ξ ∈ Set.Icc 0 1)
      (h : ℕ → ℕ) (_ : ∀ᶠ n in atTop, h n < n) (x : ℝ) (_ : x ∈ Set.Ioc 0 1)
      (_ : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop (𝓝 x)),
      ¬ Tendsto (fun n ↦ if hn : h n < n then
          Real.sqrt (varV n α ξ ⟨h n, hn⟩) / |muV n α ξ ⟨h n, hn⟩| else 0)
        atTop (𝓝 0) := by
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he6_lt : Real.exp (-6) < 1 / 64 := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos 6) (by norm_num)]
    rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ < (Real.exp 1) ^ 6 := by gcongr
  have hf10 : 0 < fFun (1 / 10) 0 (Real.exp (-10)) := by
    rw [fFun_def, Real.log_exp]; ring_nf; positivity
  have hf6 : fFun (1 / 10) 0 (Real.exp (-6)) < 0 := by
    rw [fFun_def, Real.log_exp]; linarith [he6_lt]
  obtain ⟨x₀, hx₀_mem, hx₀_root⟩ := intermediate_value_Icc' (Real.exp_le_exp.mpr (by norm_num))
    ((continuousOn_fFun (1 / 10) 0).mono fun _ hz ↦ (Real.exp_pos (-10)).trans_le hz.1)
    ⟨hf6.le, hf10.le⟩
  have hx₀_pos : 0 < x₀ := (Real.exp_pos (-10)).trans_le hx₀_mem.1
  have hx₀_lt_e6 : x₀ < Real.exp (-6) :=
    lt_of_le_of_ne hx₀_mem.2 fun h ↦ by rw [← h, hx₀_root] at hf6; exact lt_irrefl 0 hf6
  have hx₀_lt1 : x₀ < 1 := hx₀_lt_e6.trans (he6_lt.trans (by norm_num))
  let h : ℕ → ℕ := fun n ↦ Nat.floor (x₀ * n) + Nat.sqrt n
  have hsq_inv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hsqrt_div : Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_inv
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
    calc (Nat.sqrt n : ℝ) / n ≤ Real.sqrt n / n := div_le_div_of_nonneg_right hle hn_pos.le
      _ = (Real.sqrt n)⁻¹ := by
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]
  have hfl_div : Tendsto (fun n : ℕ ↦ (Nat.floor (x₀ * n) : ℝ) / n) atTop (𝓝 x₀) := by
    have hlow : Tendsto (fun n : ℕ ↦ x₀ - (n : ℝ)⁻¹) atTop (𝓝 x₀) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := x₀)).sub tendsto_nat_inv_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ (Nat.cast_pos.mpr hn)]
      linarith [Nat.sub_one_lt_floor (x₀ * n)]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (Nat.floor_le (by positivity))
  have hhx : Tendsto (fun n : ℕ ↦ (h n : ℝ) / n) atTop (𝓝 x₀) := by
    simpa only [add_zero] using
      (hfl_div.add hsqrt_div).congr fun n ↦ by simp only [h, Nat.cast_add, add_div]
  have hh : ∀ᶠ n in atTop, h n < n := by
    filter_upwards [hhx.eventually (Iio_mem_nhds hx₀_lt1), eventually_ge_atTop 1] with n hlt hn
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr hn)).mp hlt
  refine ⟨1 / 10, 0, by norm_num, ⟨by norm_num, by norm_num⟩, h, hh, x₀,
    ⟨hx₀_pos, hx₀_lt1.le⟩, hhx, fun htend ↦ ?_⟩
  have hh1 := tendsto_add_one_div_of_tendsto_div hhx
  have hrem_small : Tendsto (fun n : ℕ ↦
      Real.sqrt n * (((h n : ℝ) + 1)⁻¹ + (Real.log n + 1) / ((1 / 10 : ℝ) * n))) atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun n : ℕ ↦ Real.sqrt n * ((h n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have hd := hsq_inv.div hh1 hx₀_pos.ne'; rw [zero_div] at hd
      refine hd.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      simp only [Pi.div_apply]; field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      rw [Real.sq_sqrt hn_pos.le]
    have hlog_sq : Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt n) / Real.sqrt n) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h20 : Tendsto (fun n : ℕ ↦
        20 * (Real.log (Real.sqrt n) / Real.sqrt n) + 10 * (Real.sqrt n)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_const_nhds (x := (20 : ℝ))).mul hlog_sq).add
          ((tendsto_const_nhds (x := (10 : ℝ))).mul hsq_inv)
    have hterm2 : Tendsto (fun n : ℕ ↦ Real.sqrt n * ((Real.log n + 1) / ((1 / 10 : ℝ) * n)))
        atTop (𝓝 0) := by
      refine h20.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlogn : Real.log n = 2 * Real.log (Real.sqrt n) := by
        conv_lhs => rw [← Real.sq_sqrt hn_pos.le]; rw [Real.log_pow]; norm_num
      rw [hlogn]; field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      rw [Real.sq_sqrt hn_pos.le]; ring
    simpa only [mul_add, add_zero] using hterm1.add hterm2
  set c_lb : ℝ := 1 / (Real.sqrt 320 * (2 * Real.exp 10 + 1))
  have hc_pos : 0 < c_lb := by positivity
  have hev_ge : ∀ᶠ n in atTop, c_lb ≤ if hn : h n < n then
      Real.sqrt (varV n (1 / 10) 0 ⟨h n, hn⟩) / |muV n (1 / 10) 0 ⟨h n, hn⟩| else 0 := by
    filter_upwards [hh, hhx.eventually (Iio_mem_nhds (by linarith [he6_lt] : x₀ < 1 / 2)),
      hh1.eventually (Iio_mem_nhds hx₀_lt_e6),
      hrem_small.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64)),
      eventually_ge_atTop 80] with n hn hhalf he6 hrem hn80
    simp only [dite_eq_left hn]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hvar_lb : 1 / (320 * n) ≤ varV n (1 / 10) 0 ⟨h n, hn⟩ := by
      have h2hN : 2 * h n < n :=
        by exact_mod_cast (by linarith [(div_lt_iff₀ hn_pos).mp hhalf] : 2 * (h n : ℝ) < n)
      have h40 : h n + n / 40 < n := by omega
      rw [varV_def, variance_sicVarV,
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ bCoeff (1 / ((1 / 10 : ℝ) * n)) 0 (h n) k ^ 2) n]
      have hpt : ∀ k ∈ Finset.Ico (h n) (h n + n / 40),
          1 / (4 * (n : ℝ) ^ 2) ≤ bCoeff (1 / ((1 / 10 : ℝ) * n)) 0 (h n) k ^ 2 := by
        intro k hk; rw [Finset.mem_Ico] at hk; rw [bCoeff_apply_le hk.1]
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk1_le : (k : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
        have h1 : ((k - h n : ℕ) : ℝ) ≤ (n / 40 : ℕ) :=
          by exact_mod_cast (by omega : k - h n ≤ n / 40)
        have h2 : ((n / 40 : ℕ) : ℝ) ≤ (n : ℝ) / 40 :=
          (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self n 40)
        rw [Nat.cast_sub hk.1] at h1
        rw [show (1 + ((h n : ℝ) + 1) * (1 / ((1 / 10 : ℝ) * n)) -
              (h n : ℝ) * (1 / ((1 / 10 : ℝ) * n)) * 0) / ((k : ℝ) + 1) -
              1 / ((1 / 10 : ℝ) * n) = (1 - 10 * ((k : ℝ) - h n) / n) / ((k : ℝ) + 1) by
          field_simp [hn_pos.ne', hk1_pos.ne']; ring]
        have h10 : 10 * ((k : ℝ) - h n) / n ≤ 1 / 4 := (div_le_iff₀ hn_pos).mpr (by linarith)
        have hnum_ge : 1 / 2 ≤ 1 - 10 * ((k : ℝ) - h n) / n := by linarith
        have hge : 1 / (2 * (n : ℝ)) ≤ (1 - 10 * ((k : ℝ) - h n) / n) / ((k : ℝ) + 1) := by
          calc 1 / (2 * (n : ℝ)) = (1 / 2) / n := by ring
            _ ≤ (1 - 10 * ((k : ℝ) - h n) / n) / ((k : ℝ) + 1) := by gcongr
        rw [show 1 / (4 * (n : ℝ) ^ 2) = (1 / (2 * (n : ℝ))) ^ 2 by ring]
        exact sq_le_sq' (by linarith [show (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) by positivity]) hge
      have hcard : ((n : ℝ) / 80) ≤ ((n / 40 : ℕ) : ℝ) :=
        (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : n ≤ n / 40 * 80))
      calc 1 / (320 * (n : ℝ)) = ((n : ℝ) / 80) * (1 / (4 * (n : ℝ) ^ 2)) := by
            field_simp [hn_pos.ne']; ring
        _ ≤ ∑ _k ∈ Finset.Ico (h n) (h n + n / 40), (1 / (4 * (n : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]; gcongr
        _ ≤ ∑ k ∈ Finset.Ico (h n) (h n + n / 40),
              bCoeff (1 / ((1 / 10 : ℝ) * n)) 0 (h n) k ^ 2 := Finset.sum_le_sum hpt
        _ ≤ ∑ k ∈ Finset.range n, bCoeff (1 / ((1 / 10 : ℝ) * n)) 0 (h n) k ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
              (by rw [Finset.mem_Ico] at hk; omega)) fun _ _ _ ↦ sq_nonneg _
    have hsqrt_var :
        1 / (Real.sqrt 320 * Real.sqrt n) ≤ Real.sqrt (varV n (1 / 10) 0 ⟨h n, hn⟩) := by
      rw [show 1 / (Real.sqrt 320 * Real.sqrt n) = Real.sqrt (1 / (320 * n)) by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num)]]
      exact Real.sqrt_le_sqrt hvar_lb
    set y : ℝ := ((h n : ℝ) + 1) / n
    have hy_gt : x₀ < y := (lt_div_iff₀ hn_pos).mpr (by
      simp only [h, Nat.cast_add]
      linarith [Nat.lt_floor_add_one (x₀ * n), Nat.cast_nonneg (α := ℝ) (Nat.sqrt n)])
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fFun (1 / 10) 0)
      (fun t ↦ -1 / t - 10 * Real.log t) hy_gt
      ((continuousOn_fFun (1 / 10) 0).mono fun _ hz ↦ hx₀_pos.trans_le hz.1)
      (fun t ht ↦ by
        simpa using hasDerivAt_fFun (α := 1 / 10) (ξ := 0) (by norm_num) (hx₀_pos.trans ht.1).ne')
    have hc_e6 : c ≤ Real.exp (-6) := hc_mem.2.le.trans he6.le
    have hc_pos : 0 < c := hx₀_pos.trans hc_mem.1
    have hc_lt1 : c < 1 := hc_e6.trans_lt (he6_lt.trans (by norm_num))
    have hc_mul_log : -6 * Real.exp (-6) ≤ c * Real.log c := by
      simpa [Real.log_exp, mul_comm] using Real.mul_log_strictAntiOn.antitoneOn
        ⟨hc_pos.le, hc_e6.trans (Real.exp_le_exp.mpr (by norm_num))⟩
        ⟨(Real.exp_pos (-6)).le, Real.exp_le_exp.mpr (by norm_num)⟩ hc_e6
    have hderiv_ub : -1 / c - 10 * Real.log c ≤ -(1 / 16) := by
      have hnum : 1 / 16 ≤ 1 + 10 * (c * Real.log c) := by linarith [hc_mul_log, he6_lt]
      rw [show -1 / c - 10 * Real.log c = -(1 + 10 * (c * Real.log c)) / c by
        field_simp [hc_pos.ne']; ring, neg_div, neg_le_neg_iff, le_div_iff₀ hc_pos]
      nlinarith [hc_lt1]
    have hderiv_lb : -Real.exp 10 ≤ -1 / c - 10 * Real.log c := by
      have h10 : 0 ≤ -10 * Real.log c := by
        rw [neg_mul]; exact neg_nonneg.mpr
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos hc_pos.le hc_lt1.le))
      have hinv_le : 1 / c ≤ Real.exp 10 := (div_le_iff₀ hc_pos).mpr (by
        calc (1 : ℝ) = Real.exp 10 * Real.exp (-10) := by rw [← Real.exp_add]; simp
          _ ≤ Real.exp 10 * c := by gcongr; exact hx₀_mem.1.trans hc_mem.1.le)
      rw [show -1 / c = -(1 / c) by ring]; linarith
    have hfy_eq : fFun (1 / 10) 0 y = (-1 / c - 10 * Real.log c) * (y - x₀) := by
      rw [hc_eq, hx₀_root, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hy_gt.ne')]
    have hsn1 : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 :=
      (Real.sqrt_lt' (by positivity)).mpr (by rw [sq]; exact_mod_cast Nat.lt_succ_sqrt n)
    have hsn2 : (2 : ℝ) ≤ Real.sqrt n :=
      (Real.le_sqrt' (by norm_num)).mpr (by exact_mod_cast (by omega : 4 ≤ n))
    have hsn_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
    have hdiff_lb : Real.sqrt n / (2 * n) ≤ y - x₀ := by
      calc Real.sqrt n / (2 * n) = (Real.sqrt n / 2) / n := by ring
        _ ≤ (Nat.sqrt n : ℝ) / n := div_le_div_of_nonneg_right (by linarith) hn_pos.le
        _ ≤ (((Nat.floor (x₀ * n) : ℝ) + Nat.sqrt n + 1) - x₀ * n) / n := by
            rw [show (Nat.sqrt n : ℝ) / n = ((x₀ * n + Nat.sqrt n) - x₀ * n) / n by
              field_simp [hn_pos.ne']; ring]
            exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (x₀ * n)]) hn_pos.le
        _ = y - x₀ := by simp only [y, h, Nat.cast_add]; field_simp [hn_pos.ne']
    have hdiff_ub : y - x₀ ≤ 2 / Real.sqrt n := by
      have hfl_le : (Nat.floor (x₀ * n) : ℝ) ≤ x₀ * n := Nat.floor_le (by positivity)
      calc y - x₀ ≤ ((Nat.sqrt n : ℝ) + 1) / n := by
            simp only [y, h, Nat.cast_add]; rw [le_div_iff₀ hn_pos]
            field_simp [hn_pos.ne']; linarith
        _ ≤ (Real.sqrt n + Real.sqrt n) / n := by gcongr; linarith
        _ = 2 / Real.sqrt n := by
            field_simp [hn_pos.ne', hsn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    have hfy_ub : fFun (1 / 10) 0 y ≤ -(1 / 32) / Real.sqrt n := by
      calc fFun (1 / 10) 0 y = (-1 / c - 10 * Real.log c) * (y - x₀) := hfy_eq
        _ ≤ -(1 / 16) * (Real.sqrt n / (2 * n)) := by nlinarith [hderiv_ub, hdiff_lb]
        _ = -(1 / 32) / Real.sqrt n := by
            field_simp [hn_pos.ne', hsn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    have hfy_lb : -(2 * Real.exp 10 / Real.sqrt n) ≤ fFun (1 / 10) 0 y := by
      have hneg := neg_le_neg (mul_le_mul_of_nonneg_left hdiff_ub (Real.exp_pos 10).le)
      nlinarith [hderiv_lb, hy_gt, hfy_eq,
        show -(2 * Real.exp 10 / Real.sqrt n) = -(Real.exp 10 * (2 / Real.sqrt n)) by ring]
    have herr_ub : |muV n (1 / 10) 0 ⟨h n, hn⟩ - fFun (1 / 10) 0 y| ≤ (1 / 64) / Real.sqrt n :=
      (abs_muV_sub_fFun_le (n := n) (α := 1 / 10) (ξ := 0) (by norm_num)
        ⟨by norm_num, by norm_num⟩ ⟨h n, hn⟩).trans (by
          rw [Fin.val_mk]; exact (le_div_iff₀' hsn_pos).mpr hrem.le)
    have hmu_neg : muV n (1 / 10) 0 ⟨h n, hn⟩ ≤ -(1 / 64) / Real.sqrt n := by
      linarith [(abs_le.mp herr_ub).2, hfy_ub,
        show -(1 / 32 : ℝ) / Real.sqrt n + (1 / 64) / Real.sqrt n = -(1 / 64) / Real.sqrt n by ring]
    have hmu_lt0 : muV n (1 / 10) 0 ⟨h n, hn⟩ < 0 :=
      lt_of_le_of_lt hmu_neg (div_neg_of_neg_of_pos (by norm_num) hsn_pos)
    have habs_mu_ub : |muV n (1 / 10) 0 ⟨h n, hn⟩| ≤ (2 * Real.exp 10 + 1) / Real.sqrt n := by
      rw [abs_of_neg hmu_lt0]
      have hid : (2 * Real.exp 10) / Real.sqrt n + (1 / 64) / Real.sqrt n ≤
          (2 * Real.exp 10 + 1) / Real.sqrt n := by rw [← add_div]; gcongr; norm_num
      linarith [(abs_le.mp herr_ub).1, hfy_lb, hid,
        show (2 * Real.exp 10 / Real.sqrt n) = (2 * Real.exp 10) / Real.sqrt n by ring]
    have hc_eq' : c_lb = (1 / (Real.sqrt 320 * Real.sqrt n)) /
        ((2 * Real.exp 10 + 1) / Real.sqrt n) := by simp only [c_lb]; field_simp [hsn_pos.ne']
    exact hc_eq'.trans_le
      (div_le_div₀ (by positivity) hsqrt_var (abs_pos.mpr hmu_lt0.ne) habs_mu_ub)
  exact not_le_of_gt hc_pos (ge_of_tendsto htend hev_ge)

/-- Counterexample at $n = 2, \alpha = 10, \xi = 0$, $j_{\text{1-based}} = 2$ ($0$-based `j = 1`)
refuting $\sum_{k=2}^2 1/k^2 \le 0$ and
$(1 + 2/(10 \cdot 2))^2 (2 - 2)/2^2 + 1/(10^2 \cdot 2) \ge \mathrm{Var}(V_2)$. -/
theorem erratum_line_1433_diagonal_j_eq_n :
    (((2 : ℝ) - 2) / 2 ^ 2 < ∑ k ∈ Finset.Ico (1 : ℕ) 2, ((k : ℝ) + 1)⁻¹ ^ 2) ∧
      (1 + (2 : ℝ) / (10 * 2)) ^ 2 * ((2 - 2) / 2 ^ 2) + 1 / ((10 : ℝ) ^ 2 * 2) <
        varV 2 10 0 ⟨1, by omega⟩ := by
  have hsum2 : ∑ k ∈ Finset.Ico (1 : ℕ) 2, ((k : ℝ) + 1)⁻¹ ^ 2 = 1 / 4 := by
    rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide, Finset.sum_singleton]; norm_num
  have hvar : varV 2 10 0 ⟨1, by omega⟩ = 1 / 4 := by
    rw [varV_eq, show (harmonic 2 : ℝ) - harmonic 1 = 1 / 2 by
      norm_num [harmonic, Finset.sum_range_succ], hsum2]; norm_num
  rw [hsum2, hvar]; norm_num

end Errata

end Papers.arxiv_2405_12937
