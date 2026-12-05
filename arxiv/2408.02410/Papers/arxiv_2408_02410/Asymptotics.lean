module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hana Krakovská, Rudolf Hanel, and Mark Broom,
"Fairness in Multi-Proposer-Multi-Responder Ultimatum Game", arXiv:2408.02410 (v1, 2024-08-05),
https://arxiv.org/abs/2408.02410. Original paper copyright (c) 2024 Hana Krakovská, Rudolf Hanel,
and Mark Broom, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic
public import Papers.arxiv_2408_02410.EquilibriumFormula

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymptotics and Fairness Benchmarks for the MPMR Ultimatum Game

Asymptotic limit formulas as `K, L → ∞` with `K / L → c > 0`, monotonicity and boundary behavior in
`c`, rigorous convergence theorems, and Discussion fairness thresholds (`c = 1`, the unique equity
ratio `equityRatio ≈ 0.872`, and proposer-cost shifts) for the Multi-Proposer-Multi-Responder
Ultimatum Game (`arXiv:2408.02410v1`).

## Main declarations

- **Asymptotic limit formulas and convergence**:
  `Papers.arxiv_2408_02410.limitOffer`,
  `Papers.arxiv_2408_02410.limitProposerPayoff`,
  `Papers.arxiv_2408_02410.limitResponderPayoff`,
  `Papers.arxiv_2408_02410.limit_surplus_eq`,
  `Papers.arxiv_2408_02410.limitOffer_strictMonoOn`,
  `Papers.arxiv_2408_02410.limitResponderPayoff_strictMonoOn`,
  `Papers.arxiv_2408_02410.limitProposerPayoff_strictAntiOn`,
  `Papers.arxiv_2408_02410.tendsto_equilibriumOffer`,
  `Papers.arxiv_2408_02410.tendsto_equilibriumProposerPayoff`,
  `Papers.arxiv_2408_02410.tendsto_equilibriumResponderPayoff`,
  `Papers.arxiv_2408_02410.tendsto_equilibriumOffer_floor`,
  `Papers.arxiv_2408_02410.tendsto_equilibriumProposerPayoff_floor`,
  `Papers.arxiv_2408_02410.tendsto_equilibriumResponderPayoff_floor`.
- **Fairness benchmarks at `c = 1`, the equity ratio, and proposer-cost shifts**:
  `Papers.arxiv_2408_02410.limitOffer_one_bounds`,
  `Papers.arxiv_2408_02410.limitResponderPayoff_one_bounds`,
  `Papers.arxiv_2408_02410.limitProposerPayoff_one_bounds`,
  `Papers.arxiv_2408_02410.limitProposerPayoff_one_lt_limitResponderPayoff_one`,
  `Papers.arxiv_2408_02410.existsUnique_equityRatio`,
  `Papers.arxiv_2408_02410.equityRatio`,
  `Papers.arxiv_2408_02410.equityRatio_bounds`,
  `Papers.arxiv_2408_02410.limitResponderPayoff_equityRatio_bounds`,
  `Papers.arxiv_2408_02410.limitOffer_equityRatio_bounds`,
  `Papers.arxiv_2408_02410.existsUnique_costAdjustedEquityRatio`,
  `Papers.arxiv_2408_02410.costAdjustedEquityRatio_lt_equityRatio`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2408.02410v1`):
- Asymptotic formulas `eq:limit_offer` and `eq:limit_payoffs` (`lines 366–381`):
  `limitOffer`, `limitProposerPayoff`, `limitResponderPayoff`, monotonicity/boundary limits in `c`,
  general `Tendsto` convergence for `K n / L n → c`, and `⌊c * L⌋₊` specialization.
- Discussion fairness benchmarks (`lines 397–403`): `c = 1` bounds and
  `limitProposerPayoff 1 < limitResponderPayoff 1`, existence, uniqueness, and tight numerical
  bounds for `equityRatio` (`≈ 0.872`), common payoff (`≈ 0.318`), and offer (`≈ 0.534`), plus
  proposer entry-cost shift (`costAdjustedEquityRatio_lt_equityRatio`).

## Formalization Notes

- In `main.tex` line 397, the Discussion mentions both `≈ 0.368`
  and `36.87%` for the balanced (`c = 1`) responder payoff `e⁻¹`; since `e⁻¹ ∈ (0.36787, 0.36788)`,
  it rounds to `0.368` (`36.79%`) rather than `36.87%`.
-/

@[expose] public section

namespace Papers.arxiv_2408_02410

open Filter Topology

/-! ### Asymptotic Limit Formulas and Properties in `c > 0` -/

/-- The asymptotic equilibrium offer `s*_c = 1 / (c * (exp (1 / c) - 1))` as `K, L → ∞` with
proposer-to-responder ratio `K / L → c > 0`. -/
noncomputable def limitOffer (c : ℝ) : ℝ :=
  1 / (c * (Real.exp (1 / c) - 1))

/-- Definitional equality for `limitOffer`. -/
theorem limitOffer_def (c : ℝ) : limitOffer c = 1 / (c * (Real.exp (1 / c) - 1)) :=
  rfl

/-- The asymptotic expected proposer payoff `1 - (c + 1) / (exp (1 / c) * c)` as `K, L → ∞` with
proposer-to-responder ratio `K / L → c > 0`. -/
noncomputable def limitProposerPayoff (c : ℝ) : ℝ :=
  1 - (c + 1) / (Real.exp (1 / c) * c)

/-- Definitional equality for `limitProposerPayoff`. -/
theorem limitProposerPayoff_def (c : ℝ) :
    limitProposerPayoff c = 1 - (c + 1) / (Real.exp (1 / c) * c) :=
  rfl

/-- The asymptotic expected responder payoff `1 / exp (1 / c)` as `K, L → ∞` with
proposer-to-responder ratio `K / L → c > 0`. -/
noncomputable def limitResponderPayoff (c : ℝ) : ℝ :=
  1 / Real.exp (1 / c)

/-- Definitional equality for `limitResponderPayoff`. -/
theorem limitResponderPayoff_def (c : ℝ) : limitResponderPayoff c = 1 / Real.exp (1 / c) :=
  rfl

@[simp, grind =]
theorem limitResponderPayoff_eq_exp_neg (c : ℝ) :
    limitResponderPayoff c = Real.exp (-(1 / c)) := by
  rw [limitResponderPayoff_def, Real.exp_neg, one_div]

theorem limitOffer_eq_exp_neg {c : ℝ} (hc : 0 < c) :
    limitOffer c = Real.exp (-(1 / c)) / (c * (1 - Real.exp (-(1 / c)))) := by
  rw [limitOffer_def, Real.exp_neg]
  have hexp : Real.exp (1 / c) ≠ 0 := (Real.exp_pos _).ne'
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hexp, hc0]

theorem limitProposerPayoff_eq_factor {c : ℝ} (hc : 0 < c) :
    limitProposerPayoff c = (1 - limitOffer c) * (1 - Real.exp (-(1 / c))) := by
  rw [limitProposerPayoff_def, limitOffer_def, Real.exp_neg]
  have hexp : Real.exp (1 / c) ≠ 0 := (Real.exp_pos _).ne'
  have hsub : Real.exp (1 / c) - 1 ≠ 0 := by
    have : 1 < Real.exp (1 / c) := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hc)
    linarith
  field_simp [hc.ne', hexp, hsub]
  ring

theorem limitResponderPayoff_eq_factor {c : ℝ} (hc : 0 < c) :
    limitResponderPayoff c = limitOffer c * c * (1 - Real.exp (-(1 / c))) := by
  rw [limitResponderPayoff_eq_exp_neg, limitOffer_eq_exp_neg hc]
  have hsub : 1 - Real.exp (-(1 / c)) ≠ 0 := by
    have : Real.exp (-(1 / c)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr hc))
    linarith
  field_simp [hc.ne', hsub]

/-- Asymptotic total surplus identity for `0 < c`:
`c * limitProposerPayoff c + limitResponderPayoff c = c * (1 - exp (-(1 / c)))`. -/
theorem limit_surplus_eq {c : ℝ} (hc : 0 < c) :
    c * limitProposerPayoff c + limitResponderPayoff c = c * (1 - Real.exp (-(1 / c))) := by
  rw [limitProposerPayoff_def, limitResponderPayoff_eq_exp_neg, Real.exp_neg]
  have hexp : Real.exp (1 / c) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hc.ne', hexp]
  ring

/-- For `c > 0`, the asymptotic equilibrium offer `limitOffer c` lies strictly in `(0, 1)`. -/
theorem limitOffer_mem_Ioo {c : ℝ} (hc : 0 < c) : limitOffer c ∈ Set.Ioo 0 1 := by
  have hx : 0 < 1 / c := one_div_pos.mpr hc
  have hexp_gt : 1 / c + 1 < Real.exp (1 / c) := Real.add_one_lt_exp hx.ne'
  have hden_gt : 1 < c * (Real.exp (1 / c) - 1) := by
    calc
      1 = c * (1 / c) := by field_simp [hc.ne']
      _ < c * (Real.exp (1 / c) - 1) := mul_lt_mul_of_pos_left (by linarith) hc
  rw [limitOffer_def]
  have hden_pos : 0 < c * (Real.exp (1 / c) - 1) := zero_lt_one.trans hden_gt
  exact ⟨one_div_pos.mpr hden_pos, (div_lt_one hden_pos).mpr hden_gt⟩

/-- For `c > 0`, the asymptotic expected proposer payoff lies strictly in `(0, 1)`. -/
theorem limitProposerPayoff_mem_Ioo {c : ℝ} (hc : 0 < c) :
    limitProposerPayoff c ∈ Set.Ioo 0 1 := by
  have hx : 0 < 1 / c := one_div_pos.mpr hc
  have hexp_gt : 1 / c + 1 < Real.exp (1 / c) := Real.add_one_lt_exp hx.ne'
  have hmul_gt : c + 1 < Real.exp (1 / c) * c := by
    calc
      c + 1 = (1 / c + 1) * c := by field_simp [hc.ne']; ring
      _ < Real.exp (1 / c) * c := mul_lt_mul_of_pos_right hexp_gt hc
  have hden_pos : 0 < Real.exp (1 / c) * c := mul_pos (Real.exp_pos _) hc
  have hnum_pos : 0 < c + 1 := by linarith
  rw [limitProposerPayoff_def]
  refine ⟨sub_pos.mpr ((div_lt_one hden_pos).mpr hmul_gt), ?_⟩
  linarith [div_pos hnum_pos hden_pos]

/-- For `c > 0`, the asymptotic expected responder payoff lies strictly in `(0, 1)`. -/
theorem limitResponderPayoff_mem_Ioo {c : ℝ} (hc : 0 < c) :
    limitResponderPayoff c ∈ Set.Ioo 0 1 := by
  rw [limitResponderPayoff_eq_exp_neg]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr hc))⟩

theorem continuousOn_limitOffer : ContinuousOn limitOffer (Set.Ioi 0) := by
  refine continuousOn_const.div ?_ fun c hc ↦ ?_
  · refine continuousOn_id.mul ?_
    refine (Real.continuous_exp.comp_continuousOn ?_).sub continuousOn_const
    exact continuousOn_const.div continuousOn_id fun c hc ↦ (Set.mem_Ioi.mp hc).ne'
  · have hc0 : 0 < c := Set.mem_Ioi.mp hc
    have hgt : 1 < Real.exp (1 / c) := Real.one_lt_exp_iff.mpr (one_div_pos.mpr hc0)
    exact (mul_pos hc0 (sub_pos.mpr hgt)).ne'

theorem continuousOn_limitProposerPayoff : ContinuousOn limitProposerPayoff (Set.Ioi 0) := by
  refine continuousOn_const.sub (ContinuousOn.div (continuousOn_id.add continuousOn_const) ?_ ?_)
  · refine (Real.continuous_exp.comp_continuousOn ?_).mul continuousOn_id
    exact continuousOn_const.div continuousOn_id fun c hc ↦ (Set.mem_Ioi.mp hc).ne'
  · intro c hc
    exact (mul_pos (Real.exp_pos _) (Set.mem_Ioi.mp hc)).ne'

theorem continuousOn_limitResponderPayoff : ContinuousOn limitResponderPayoff (Set.Ioi 0) := by
  refine continuousOn_const.div (Real.continuous_exp.comp_continuousOn ?_) fun c _ ↦
    (Real.exp_pos _).ne'
  exact continuousOn_const.div continuousOn_id fun c hc ↦ (Set.mem_Ioi.mp hc).ne'

/-- On `(0, ∞)`, `limitOffer` is strictly increasing in the proposer-to-responder ratio `c`. -/
theorem limitOffer_strictMonoOn : StrictMonoOn limitOffer (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hc₁_pos : 0 < c₁ := Set.mem_Ioi.mp hc₁
  have hc₂_pos : 0 < c₂ := Set.mem_Ioi.mp hc₂
  set x₁ : ℝ := 1 / c₁
  set x₂ : ℝ := 1 / c₂
  have hx₂_pos : 0 < x₂ := one_div_pos.mpr hc₂_pos
  have hx_lt : x₂ < x₁ := one_div_lt_one_div_of_lt hc₁_pos hlt
  have hconv : Real.exp x₂ < (x₂ / x₁) * Real.exp x₁ + (1 - x₂ / x₁) * Real.exp 0 := by
    have hsec := strictConvexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ x₁) (by linarith)
    have ha : 0 < 1 - x₂ / x₁ := sub_pos.mpr ((div_lt_one (hx₂_pos.trans hx_lt)).mpr hx_lt)
    have hb : 0 < x₂ / x₁ := div_pos hx₂_pos (hx₂_pos.trans hx_lt)
    have hab : (1 - x₂ / x₁) + (x₂ / x₁) = 1 := by ring
    have hpt : (1 - x₂ / x₁) • (0 : ℝ) + (x₂ / x₁) • x₁ = x₂ := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      field_simp [(hx₂_pos.trans hx_lt).ne']
    have hres := hsec ha hb hab
    rw [hpt] at hres
    simp only [smul_eq_mul] at hres
    linarith
  rw [Real.exp_zero, mul_one] at hconv
  have hslopes : (Real.exp x₂ - 1) / x₂ < (Real.exp x₁ - 1) / x₁ := by
    have hx₁_pos : 0 < x₁ := hx₂_pos.trans hx_lt
    rw [div_lt_div_iff₀ hx₂_pos hx₁_pos]
    have hmul : x₁ * Real.exp x₂ < x₂ * Real.exp x₁ + (x₁ - x₂) * 1 := by
      have h1 := mul_lt_mul_of_pos_left hconv hx₁_pos
      have hx₁_ne : x₁ ≠ 0 := hx₁_pos.ne'
      calc
        x₁ * Real.exp x₂ < x₁ * (x₂ / x₁ * Real.exp x₁ + (1 - x₂ / x₁)) := h1
        _ = x₂ * Real.exp x₁ + (x₁ - x₂) * 1 := by
            field_simp [hx₁_ne]
    linarith
  have heq₁ : limitOffer c₁ = ((Real.exp x₁ - 1) / x₁)⁻¹ := by
    rw [limitOffer_def, one_div]
    congr 1
    simp only [x₁]
    field_simp [hc₁_pos.ne']
  have heq₂ : limitOffer c₂ = ((Real.exp x₂ - 1) / x₂)⁻¹ := by
    rw [limitOffer_def, one_div]
    congr 1
    simp only [x₂]
    field_simp [hc₂_pos.ne']
  rw [heq₁, heq₂]
  have hpos₂ : 0 < (Real.exp x₂ - 1) / x₂ :=
    div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx₂_pos)) hx₂_pos
  exact inv_lt_inv₀ (hpos₂.trans hslopes) hpos₂ |>.mpr hslopes

/-- On `(0, ∞)`, `limitResponderPayoff` is strictly increasing in the ratio `c`. -/
theorem limitResponderPayoff_strictMonoOn : StrictMonoOn limitResponderPayoff (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hc₁_pos : 0 < c₁ := Set.mem_Ioi.mp hc₁
  rw [limitResponderPayoff_eq_exp_neg, limitResponderPayoff_eq_exp_neg, Real.exp_lt_exp]
  exact neg_lt_neg (one_div_lt_one_div_of_lt hc₁_pos hlt)

/-- On `(0, ∞)`, `limitProposerPayoff` is strictly decreasing in the ratio `c`. -/
theorem limitProposerPayoff_strictAntiOn : StrictAntiOn limitProposerPayoff (Set.Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hc₁_pos : 0 < c₁ := Set.mem_Ioi.mp hc₁
  have hc₂_pos : 0 < c₂ := Set.mem_Ioi.mp hc₂
  set x₁ : ℝ := 1 / c₁
  set x₂ : ℝ := 1 / c₂
  have hx_lt : x₂ < x₁ := one_div_lt_one_div_of_lt hc₁_pos hlt
  have hx₂_pos : 0 < x₂ := one_div_pos.mpr hc₂_pos
  have hx₁_pos : 0 < x₁ := hx₂_pos.trans hx_lt
  have hdiff : x₁ - x₂ ≠ 0 := (sub_pos.mpr hx_lt).ne'
  have hexp_ineq : 1 + (x₁ - x₂) / (1 + x₂) < Real.exp (x₁ - x₂) := by
    have h1 : 1 + (x₁ - x₂) < Real.exp (x₁ - x₂) := by
      linarith [Real.add_one_lt_exp hdiff]
    have hdiv : (x₁ - x₂) / (1 + x₂) < x₁ - x₂ :=
      div_lt_self (sub_pos.mpr hx_lt) (by linarith)
    linarith
  have hmul : (1 + x₁) / Real.exp x₁ < (1 + x₂) / Real.exp x₂ := by
    rw [div_lt_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
    have hkey : 1 + x₁ < (1 + x₂) * Real.exp (x₁ - x₂) := by
      have h1 : (1 + x₂) * (1 + (x₁ - x₂) / (1 + x₂)) = 1 + x₁ := by
        field_simp [(by linarith : 1 + x₂ ≠ 0)]
        ring
      calc
        1 + x₁ = (1 + x₂) * (1 + (x₁ - x₂) / (1 + x₂)) := h1.symm
        _ < (1 + x₂) * Real.exp (x₁ - x₂) := mul_lt_mul_of_pos_left hexp_ineq (by linarith)
    calc
      (1 + x₁) * Real.exp x₂
        < (1 + x₂) * Real.exp (x₁ - x₂) * Real.exp x₂ :=
          mul_lt_mul_of_pos_right hkey (Real.exp_pos _)
      _ = (1 + x₂) * (Real.exp (x₁ - x₂) * Real.exp x₂) := by ring
      _ = (1 + x₂) * Real.exp x₁ := by rw [← Real.exp_add, sub_add_cancel]
  have hp₁ : limitProposerPayoff c₁ = 1 - (1 + x₁) / Real.exp x₁ := by
    rw [limitProposerPayoff_def]
    simp only [x₁]
    field_simp [hc₁_pos.ne']
  have hp₂ : limitProposerPayoff c₂ = 1 - (1 + x₂) / Real.exp x₂ := by
    rw [limitProposerPayoff_def]
    simp only [x₂]
    field_simp [hc₂_pos.ne']
  rw [hp₁, hp₂]
  linarith

private lemma tendsto_inv_nhdsGT_zero_atTop :
    Tendsto (fun c : ℝ ↦ 1 / c) (𝓝[>] 0) atTop := by
  simpa only [one_div] using tendsto_inv_nhdsGT_zero

private lemma tendsto_inv_atTop_nhds_zero :
    Tendsto (fun c : ℝ ↦ 1 / c) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_inv_atTop_zero

/-- As `c → 0⁺` (extreme responder competition), `limitOffer c → 0`. -/
theorem tendsto_limitOffer_nhdsGT_zero : Tendsto limitOffer (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ Real.exp u / u - 1 / u) atTop atTop := by
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp u / u) atTop atTop := by
      simpa using Real.tendsto_exp_div_pow_atTop 1
    have hneg : Tendsto (fun u : ℝ ↦ -(1 / u)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_nhds_zero.neg
    simpa [sub_eq_add_neg] using Tendsto.atTop_add hexp hneg
  have h2 : Tendsto (fun c : ℝ ↦ c * (Real.exp (1 / c) - 1)) (𝓝[>] 0) atTop := by
    refine (h1.comp tendsto_inv_nhdsGT_zero_atTop).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    dsimp
    field_simp [hc.ne']
  have hinv : Tendsto (fun c : ℝ ↦ (c * (Real.exp (1 / c) - 1))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h2
  refine hinv.congr fun c ↦ ?_
  simp only [limitOffer_def, one_div]

/-- As `c → +∞` (extreme proposer competition), `limitOffer c → 1`. -/
theorem tendsto_limitOffer_atTop : Tendsto limitOffer atTop (𝓝 1) := by
  have hslope : Tendsto (fun u : ℝ ↦ (Real.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
    have hd := (Real.hasDerivAt_exp 0).tendsto_slope
    rw [Real.exp_zero] at hd
    refine hd.congr fun u ↦ ?_
    simp [slope_def_field, Real.exp_zero]
  have hinv_ne : Tendsto (fun c : ℝ ↦ 1 / c) atTop (𝓝[≠] 0) := by
    refine tendsto_inf.2 ⟨tendsto_inv_atTop_nhds_zero, tendsto_principal.2 ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    exact (one_div_pos.mpr hc).ne'
  have hden : Tendsto (fun c : ℝ ↦ c * (Real.exp (1 / c) - 1)) atTop (𝓝 1) := by
    refine (hslope.comp hinv_ne).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    dsimp
    field_simp [hc.ne']
  have hlim : Tendsto (fun c : ℝ ↦ 1 / (c * (Real.exp (1 / c) - 1))) atTop (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div hden one_ne_zero
  rw [div_one] at hlim
  exact hlim

/-- As `c → 0⁺`, `limitProposerPayoff c → 1`. -/
theorem tendsto_limitProposerPayoff_nhdsGT_zero :
    Tendsto limitProposerPayoff (𝓝[>] 0) (𝓝 1) := by
  have h_inv_exp : Tendsto (fun u : ℝ ↦ 1 / Real.exp u) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop
    refine h.congr fun u ↦ ?_
    simp [one_div]
  have h_u_exp : Tendsto (fun u : ℝ ↦ u / Real.exp u) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      ((Real.tendsto_exp_div_pow_atTop 1).congr fun u ↦ by rw [pow_one])
    refine h.congr fun u ↦ ?_
    simp [inv_div]
  have h_sum : Tendsto (fun u : ℝ ↦ (1 + u) / Real.exp u) atTop (𝓝 (0 + 0)) := by
    simpa only [add_div] using h_inv_exp.add h_u_exp
  have h_sum' : Tendsto (fun u : ℝ ↦ (1 + u) / Real.exp u) atTop (𝓝 0) := by
    simpa using h_sum
  have hcomp : Tendsto (fun c : ℝ ↦ 1 - (1 + 1 / c) / Real.exp (1 / c)) (𝓝[>] 0) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (h_sum'.comp tendsto_inv_nhdsGT_zero_atTop)
  refine (hcomp.congr' ?_).trans (by simp)
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  rw [limitProposerPayoff_def]
  field_simp [hc.ne', (Real.exp_pos _).ne']

/-- As `c → +∞`, `limitProposerPayoff c → 0`. -/
theorem tendsto_limitProposerPayoff_atTop : Tendsto limitProposerPayoff atTop (𝓝 0) := by
  have hexp : Tendsto (fun c : ℝ ↦ Real.exp (1 / c)) atTop (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp tendsto_inv_atTop_nhds_zero
  have hfrac : Tendsto (fun c : ℝ ↦ (1 + 1 / c) / Real.exp (1 / c)) atTop (𝓝 ((1 + 0) / 1)) := by
    rw [Real.exp_zero] at hexp
    exact (tendsto_const_nhds.add tendsto_inv_atTop_nhds_zero).div hexp one_ne_zero
  have hlim : Tendsto (fun c : ℝ ↦ 1 - (1 + 1 / c) / Real.exp (1 / c)) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (by simpa using hfrac)
  refine (hlim.congr' ?_).trans (by simp)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  rw [limitProposerPayoff_def]
  field_simp [hc.ne', (Real.exp_pos _).ne']

/-- As `c → 0⁺`, `limitResponderPayoff c → 0`. -/
theorem tendsto_limitResponderPayoff_nhdsGT_zero :
    Tendsto limitResponderPayoff (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun c : ℝ ↦ (Real.exp (1 / c))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop).comp tendsto_inv_nhdsGT_zero_atTop
  refine h.congr fun c ↦ ?_
  simp only [limitResponderPayoff_def, one_div]

/-- As `c → +∞`, `limitResponderPayoff c → 1`. -/
theorem tendsto_limitResponderPayoff_atTop : Tendsto limitResponderPayoff atTop (𝓝 1) := by
  have hexp : Tendsto (fun c : ℝ ↦ Real.exp (1 / c)) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp tendsto_inv_atTop_nhds_zero
    rw [Real.exp_zero] at h
    exact h
  have hlim : Tendsto (fun c : ℝ ↦ 1 / Real.exp (1 / c)) atTop (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div hexp one_ne_zero
  rw [div_one] at hlim
  exact hlim

/-! ### Rigorous Asymptotic Convergence as `K, L → ∞` with `K / L → c > 0` -/

private lemma tendsto_one_sub_inv_pow_exp {K L : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hL : Tendsto L atTop atTop)
    (hKL : Tendsto (fun n ↦ (K n : ℝ) / (L n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (1 - 1 / (K n : ℝ)) ^ L n) atTop (𝓝 (Real.exp (-(1 / c)))) := by
  have hL_real : Tendsto (fun n ↦ (L n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hL
  have hK_real : Tendsto (fun n ↦ (K n : ℝ)) atTop atTop := by
    have hmul := hKL.pos_mul_atTop hc hL_real
    refine hmul.congr' ?_
    filter_upwards [hL_real.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hinvK : Tendsto (fun n ↦ 1 / (K n : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp hK_real
    refine h.congr fun n ↦ ?_
    simp [one_div]
  have h_log_arg : Tendsto (fun n ↦ 1 - 1 / (K n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hinvK
  have hslope : Tendsto (fun x : ℝ ↦ (Real.log x - Real.log 1) / (x - 1)) (𝓝[≠] 1) (𝓝 1) := by
    have hd := (Real.hasDerivAt_log one_ne_zero).tendsto_slope
    rw [inv_one] at hd
    refine hd.congr fun x ↦ ?_
    simp [slope_def_field]
  have h_arg_ne : Tendsto (fun n ↦ 1 - 1 / (K n : ℝ)) atTop (𝓝[≠] 1) := by
    refine tendsto_inf.2 ⟨by simpa using h_log_arg, tendsto_principal.2 ?_⟩
    filter_upwards [hK_real.eventually_gt_atTop 0] with n hn
    have hpos : 0 < 1 / (K n : ℝ) := one_div_pos.mpr hn
    exact ne_of_lt (by linarith)
  have h_ratio :
      Tendsto (fun n ↦ Real.log (1 - 1 / (K n : ℝ)) / (-(1 / (K n : ℝ)))) atTop (𝓝 1) := by
    refine (hslope.comp h_arg_ne).congr' ?_
    filter_upwards with n
    simp [Real.log_one]
  have h_LK : Tendsto (fun n ↦ (L n : ℝ) / (K n : ℝ)) atTop (𝓝 (1 / c)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div hKL hc.ne'
    refine h.congr fun n ↦ ?_
    simp [one_div]
  have h_prod : Tendsto (fun n ↦ (L n : ℝ) * Real.log (1 - 1 / (K n : ℝ))) atTop
      (𝓝 (1 * -(1 / c))) := by
    have hmul := h_ratio.mul h_LK.neg
    refine hmul.congr' ?_
    filter_upwards [hK_real.eventually_gt_atTop 0] with n hn
    have hKne : (K n : ℝ) ≠ 0 := hn.ne'
    have hneg_ne : -(1 / (K n : ℝ)) ≠ 0 := neg_ne_zero.mpr (one_div_pos.mpr hn).ne'
    field_simp [hKne, hneg_ne]
  have hexp : Tendsto (fun n ↦ Real.exp ((L n : ℝ) * Real.log (1 - 1 / (K n : ℝ)))) atTop
      (𝓝 (Real.exp (-(1 / c)))) :=
    (Real.continuous_exp.tendsto _).comp (by simpa using h_prod)
  refine hexp.congr' ?_
  filter_upwards [hK_real.eventually_gt_atTop 1] with n hn
  have hpos : 0 < 1 - 1 / (K n : ℝ) := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hn)).mpr hn)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]

private lemma equilibriumOffer_eq_div_pow_K {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    equilibriumOffer K L =
      (1 - 1 / (K : ℝ)) ^ L /
        ((K : ℝ) / (L : ℝ) -
          (1 - 1 / (K : ℝ)) ^ (L - 1) * (((K : ℝ) - 1) / (L : ℝ) + 1 / (K : ℝ))) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : L = (L - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ L)).symm
  rw [equilibriumOffer_def, equilibriumOfferDenom_def]
  have hu : 1 - 1 / (K : ℝ) = ((K : ℝ) - 1) / (K : ℝ) := by
    field_simp [hKpos.ne']
  rw [hu]
  rw [hL1]
  simp only [Nat.add_sub_cancel]
  rw [div_pow, div_pow]
  field_simp [hKpos.ne', hLpos.ne']
  ring

/-- General asymptotic convergence of `equilibriumOffer` when `L n → ∞` and `K n / L n → c > 0`. -/
theorem tendsto_equilibriumOffer {K L : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hL : Tendsto L atTop atTop)
    (hKL : Tendsto (fun n ↦ (K n : ℝ) / (L n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ equilibriumOffer (K n) (L n)) atTop (𝓝 (limitOffer c)) := by
  have hL_real : Tendsto (fun n ↦ (L n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hL
  have hK_real : Tendsto (fun n ↦ (K n : ℝ)) atTop atTop := by
    have hmul := hKL.pos_mul_atTop hc hL_real
    refine hmul.congr' ?_
    filter_upwards [hL_real.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hpowL : Tendsto (fun n ↦ (1 - 1 / (K n : ℝ)) ^ L n) atTop
      (𝓝 (Real.exp (-(1 / c)))) :=
    tendsto_one_sub_inv_pow_exp hc hL hKL
  have hinvK : Tendsto (fun n ↦ 1 / (K n : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp hK_real
    refine h.congr fun n ↦ ?_
    simp [one_div]
  have h_one_sub : Tendsto (fun n ↦ 1 - 1 / (K n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinvK
  have hpowL1 : Tendsto (fun n ↦ (1 - 1 / (K n : ℝ)) ^ (L n - 1)) atTop
      (𝓝 (Real.exp (-(1 / c)))) := by
    have hdiv := hpowL.div h_one_sub one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hL.eventually_ge_atTop 1, hK_real.eventually_gt_atTop 1] with n hnL hnK
    have hL1 : L n = (L n - 1) + 1 := (Nat.sub_add_cancel hnL).symm
    have hne : 1 - 1 / (K n : ℝ) ≠ 0 :=
      (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hnK)).mpr hnK)).ne'
    dsimp only [Pi.div_apply]
    nth_rw 1 [hL1]
    rw [pow_succ]
    field_simp [hne]
  have hinvL : Tendsto (fun n ↦ 1 / (L n : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp hL_real
    refine h.congr fun n ↦ ?_
    simp [one_div]
  have h_Km1_L : Tendsto (fun n ↦ ((K n : ℝ) - 1) / (L n : ℝ)) atTop (𝓝 c) := by
    have hsub : Tendsto (fun n ↦ (K n : ℝ) / (L n : ℝ) - 1 / (L n : ℝ)) atTop (𝓝 (c - 0)) :=
      hKL.sub hinvL
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    ring
  have hden : Tendsto (fun n ↦ (K n : ℝ) / (L n : ℝ) -
      (1 - 1 / (K n : ℝ)) ^ (L n - 1) * (((K n : ℝ) - 1) / (L n : ℝ) + 1 / (K n : ℝ))) atTop
      (𝓝 (c - Real.exp (-(1 / c)) * (c + 0))) :=
    hKL.sub (hpowL1.mul (h_Km1_L.add hinvK))
  have hden_ne : c - Real.exp (-(1 / c)) * (c + 0) ≠ 0 := by
    have hexp_lt : Real.exp (-(1 / c)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr hc))
    nlinarith
  have hfrac := hpowL.div hden hden_ne
  rw [show Real.exp (-(1 / c)) / (c - Real.exp (-(1 / c)) * (c + 0)) = limitOffer c by
    rw [limitOffer_eq_exp_neg hc]
    ring] at hfrac
  refine hfrac.congr' ?_
  have hK_ev : ∀ᶠ n in atTop, 2 ≤ K n := by
    filter_upwards [hK_real.eventually_ge_atTop 2] with n hn
    exact_mod_cast hn
  filter_upwards [hK_ev, hL.eventually_ge_atTop 2] with n hnK hnL
  exact (equilibriumOffer_eq_div_pow_K hnK hnL).symm

/-- General asymptotic convergence of `equilibriumProposerPayoff` when `L n → ∞` and
`K n / L n → c > 0`. -/
theorem tendsto_equilibriumProposerPayoff {K L : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hL : Tendsto L atTop atTop)
    (hKL : Tendsto (fun n ↦ (K n : ℝ) / (L n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ equilibriumProposerPayoff (K n) (L n)) atTop
      (𝓝 (limitProposerPayoff c)) := by
  have hs := tendsto_equilibriumOffer hc hL hKL
  have hpow := tendsto_one_sub_inv_pow_exp hc hL hKL
  have hlim : Tendsto (fun n ↦ (1 - equilibriumOffer (K n) (L n)) *
      (1 - (1 - 1 / (K n : ℝ)) ^ L n)) atTop
      (𝓝 ((1 - limitOffer c) * (1 - Real.exp (-(1 / c))))) :=
    (tendsto_const_nhds.sub hs).mul (tendsto_const_nhds.sub hpow)
  rw [← limitProposerPayoff_eq_factor hc] at hlim
  simpa only [equilibriumProposerPayoff_def] using hlim

/-- General asymptotic convergence of `equilibriumResponderPayoff` when `L n → ∞` and
`K n / L n → c > 0`. -/
theorem tendsto_equilibriumResponderPayoff {K L : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hL : Tendsto L atTop atTop)
    (hKL : Tendsto (fun n ↦ (K n : ℝ) / (L n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ equilibriumResponderPayoff (K n) (L n)) atTop
      (𝓝 (limitResponderPayoff c)) := by
  have hs := tendsto_equilibriumOffer hc hL hKL
  have hpow := tendsto_one_sub_inv_pow_exp hc hL hKL
  have hlim : Tendsto (fun n ↦ equilibriumOffer (K n) (L n) * ((K n : ℝ) / (L n : ℝ)) *
      (1 - (1 - 1 / (K n : ℝ)) ^ L n)) atTop
      (𝓝 (limitOffer c * c * (1 - Real.exp (-(1 / c))))) :=
    (hs.mul hKL).mul (tendsto_const_nhds.sub hpow)
  rw [← limitResponderPayoff_eq_factor hc] at hlim
  simpa only [equilibriumResponderPayoff_def] using hlim

private lemma tendsto_floor_mul_div_self {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℕ ↦ (⌊c * (L : ℝ)⌋₊ : ℝ) / (L : ℝ)) atTop (𝓝 c) := by
  have hL : Tendsto (fun L : ℕ ↦ (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinvL : Tendsto (fun L : ℕ ↦ 1 / (L : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp hL
    refine h.congr fun L ↦ ?_
    simp [one_div]
  have hlo : Tendsto (fun L : ℕ ↦ c - 1 / (L : ℝ)) atTop (𝓝 (c - 0)) :=
    tendsto_const_nhds.sub hinvL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlo) tendsto_const_nhds ?_ ?_
  · filter_upwards [hL.eventually_gt_atTop 0] with L hLpos
    have hnn : 0 ≤ c * (L : ℝ) := mul_nonneg hc.le hLpos.le
    have hlt : c * (L : ℝ) - 1 < (⌊c * (L : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (c * (L : ℝ))]
    have hdiv := div_lt_div_of_pos_right hlt hLpos
    have heq : (c * (L : ℝ) - 1) / (L : ℝ) = c - 1 / (L : ℝ) := by
      field_simp [hLpos.ne']
    rw [heq] at hdiv
    simpa only [one_div] using hdiv.le
  · filter_upwards [hL.eventually_gt_atTop 0] with L hLpos
    have hnn : 0 ≤ c * (L : ℝ) := mul_nonneg hc.le hLpos.le
    exact (div_le_iff₀ hLpos).mpr (Nat.floor_le hnn)

/-- Concrete `K = ⌊c * L⌋₊` specialization of asymptotic offer convergence for any `c > 0`. -/
theorem tendsto_equilibriumOffer_floor {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℕ ↦ equilibriumOffer ⌊c * (L : ℝ)⌋₊ L) atTop (𝓝 (limitOffer c)) :=
  tendsto_equilibriumOffer hc tendsto_id (tendsto_floor_mul_div_self hc)

/-- Concrete `K = ⌊c * L⌋₊` specialization of asymptotic proposer payoff convergence for any
`c > 0`. -/
theorem tendsto_equilibriumProposerPayoff_floor {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℕ ↦ equilibriumProposerPayoff ⌊c * (L : ℝ)⌋₊ L) atTop
      (𝓝 (limitProposerPayoff c)) :=
  tendsto_equilibriumProposerPayoff hc tendsto_id (tendsto_floor_mul_div_self hc)

/-- Concrete `K = ⌊c * L⌋₊` specialization of asymptotic responder payoff convergence for any
`c > 0`. -/
theorem tendsto_equilibriumResponderPayoff_floor {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℕ ↦ equilibriumResponderPayoff ⌊c * (L : ℝ)⌋₊ L) atTop
      (𝓝 (limitResponderPayoff c)) :=
  tendsto_equilibriumResponderPayoff hc tendsto_id (tendsto_floor_mul_div_self hc)

/-! ### Discussion Fairness Thresholds (`c = 1`, Equity Ratio, and Proposer-Cost Shifts) -/

/-- Numerical bounds in the balanced asymptotic regime `c = 1`: `0.581 < limitOffer 1 < 0.583`
(in particular `1 / 2 < limitOffer 1`). -/
theorem limitOffer_one_bounds :
    (0.581 : ℝ) < limitOffer 1 ∧ limitOffer 1 < (0.583 : ℝ) := by
  have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  rw [limitOffer_def, div_one, one_mul]
  have hden_pos : 0 < Real.exp 1 - 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_one_div (by norm_num) hden_pos]
    linarith
  · rw [one_div_lt hden_pos (by norm_num)]
    linarith

/-- Numerical bounds in the balanced asymptotic regime `c = 1`:
`0.3678 < limitResponderPayoff 1 < 0.3679` (in particular `0.367 < limitResponderPayoff 1 < 0.369`,
showing the responder share rounds to `36.79%`, i.e., `0.368`). -/
theorem limitResponderPayoff_one_bounds :
    (0.3678 : ℝ) < limitResponderPayoff 1 ∧ limitResponderPayoff 1 < (0.3679 : ℝ) := by
  rw [limitResponderPayoff_eq_exp_neg, div_one]
  exact ⟨lt_trans (by norm_num) Real.exp_neg_one_gt_d9,
    lt_trans Real.exp_neg_one_lt_d9 (by norm_num)⟩

/-- Numerical bounds in the balanced asymptotic regime `c = 1`:
`0.263 < limitProposerPayoff 1 < 0.265`. -/
theorem limitProposerPayoff_one_bounds :
    (0.263 : ℝ) < limitProposerPayoff 1 ∧ limitProposerPayoff 1 < (0.265 : ℝ) := by
  have heq : limitProposerPayoff 1 = 1 - 2 * Real.exp (-1) := by
    rw [limitProposerPayoff_def, mul_one, div_one, Real.exp_neg]
    ring
  rw [heq]
  exact ⟨by linarith [Real.exp_neg_one_lt_d9], by linarith [Real.exp_neg_one_gt_d9]⟩

/-- Tight numerical bounds $0.36787 < e^{-1} < 0.36788$ and counterexample witness
$e^{-1} \ne 0.3687$ (`main.tex` line 397 rounding check). -/
theorem exp_neg_one_bounds_and_not_3687 :
    (0.36787 : ℝ) < Real.exp (-1) ∧
      Real.exp (-1) < (0.36788 : ℝ) ∧
      Real.exp (-1) ≠ (0.3687 : ℝ) := by
  have hlo : (0.36787 : ℝ) < Real.exp (-1) := lt_trans (by norm_num) Real.exp_neg_one_gt_d9
  have hhi : Real.exp (-1) < (0.36788 : ℝ) := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  exact ⟨hlo, hhi, by linarith⟩

/-- Exact $c = 1$ ($K = L \to \infty$) balanced equal-competition benchmark payoffs:
$\lim_{L \to \infty} \Pi_P(L, L) = 1 - 2 e^{-1}$ and $\lim_{L \to \infty} \Pi_R(L, L) = e^{-1}$. -/
theorem balanced_equal_competition_benchmark :
    Tendsto (fun L : ℕ ↦ equilibriumProposerPayoff L L) atTop (𝓝 (1 - 2 * Real.exp (-1))) ∧
      Tendsto (fun L : ℕ ↦ equilibriumResponderPayoff L L) atTop (𝓝 (Real.exp (-1))) := by
  have hP : limitProposerPayoff 1 = 1 - 2 * Real.exp (-1) := by
    rw [limitProposerPayoff_def, mul_one, div_one, Real.exp_neg]
    ring
  have hR : limitResponderPayoff 1 = Real.exp (-1) := by
    rw [limitResponderPayoff_eq_exp_neg, div_one]
  have hfloor : ∀ L : ℕ, ⌊(1 : ℝ) * (L : ℝ)⌋₊ = L := fun L ↦ by
    rw [one_mul, Nat.floor_natCast]
  refine ⟨?_, ?_⟩
  · have h := tendsto_equilibriumProposerPayoff_floor zero_lt_one
    simp_rw [hfloor, hP] at h
    exact h
  · have h := tendsto_equilibriumResponderPayoff_floor zero_lt_one
    simp_rw [hfloor, hR] at h
    exact h

/-- In the balanced asymptotic regime `c = 1`, proposers earn strictly less than responders. -/
theorem limitProposerPayoff_one_lt_limitResponderPayoff_one :
    limitProposerPayoff 1 < limitResponderPayoff 1 := by
  have hP := limitProposerPayoff_one_bounds.2
  have hR := limitResponderPayoff_one_bounds.1
  linarith

private lemma exp_bounds_half_taylor {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (∑ m ∈ Finset.range 6, y ^ m / (m.factorial : ℝ)) ^ 2 ≤ Real.exp (2 * y) ∧
      Real.exp (2 * y) ≤
        ((∑ m ∈ Finset.range 6, y ^ m / (m.factorial : ℝ)) +
          y ^ 6 * (7 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) ^ 2 := by
  have hlo : ∑ m ∈ Finset.range 6, y ^ m / (m.factorial : ℝ) ≤ Real.exp y :=
    Real.sum_le_exp_of_nonneg hy0 6
  have hhi : Real.exp y ≤
      (∑ m ∈ Finset.range 6, y ^ m / (m.factorial : ℝ)) +
        y ^ 6 * ((6 : ℝ) + 1) / ((Nat.factorial 6 : ℝ) * 6) := by
    simpa using Real.exp_bound' hy0 hy1 (n := 6) (by decide)
  have hhi' : Real.exp y ≤
      (∑ m ∈ Finset.range 6, y ^ m / (m.factorial : ℝ)) +
        y ^ 6 * (7 : ℝ) / ((Nat.factorial 6 : ℝ) * 6) := by
    linarith
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range 6, y ^ m / (m.factorial : ℝ) :=
    Finset.sum_nonneg fun m _ ↦ div_nonneg (pow_nonneg hy0 m) (Nat.cast_nonneg _)
  have hexp_eq : Real.exp (2 * y) = Real.exp y ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [hexp_eq]
  exact ⟨pow_le_pow_left₀ hsum_nn hlo 2, pow_le_pow_left₀ (Real.exp_pos _).le hhi' 2⟩

private lemma exp_inv_0871_bounds :
    (3.152 : ℝ) < Real.exp (1 / 0.871) ∧ Real.exp (1 / 0.871) < (3.153 : ℝ) := by
  have h := exp_bounds_half_taylor (y := 1 / (2 * (0.871 : ℝ))) (by norm_num) (by norm_num)
  have h2y : 2 * (1 / (2 * (0.871 : ℝ))) = 1 / 0.871 := by ring
  rw [h2y] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  exact ⟨by linarith, by linarith⟩

private lemma exp_inv_0873_bounds :
    (3.143 : ℝ) < Real.exp (1 / 0.873) ∧ Real.exp (1 / 0.873) < (3.144 : ℝ) := by
  have h := exp_bounds_half_taylor (y := 1 / (2 * (0.873 : ℝ))) (by norm_num) (by norm_num)
  have h2y : 2 * (1 / (2 * (0.873 : ℝ))) = 1 / 0.873 := by ring
  rw [h2y] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  exact ⟨by linarith, by linarith⟩

private lemma limitProposerPayoff_gt_limitResponderPayoff_0871 :
    limitResponderPayoff 0.871 < limitProposerPayoff 0.871 := by
  obtain ⟨hlo, hhi⟩ := exp_inv_0871_bounds
  rw [limitResponderPayoff_def, limitProposerPayoff_def]
  have hR : 1 / Real.exp (1 / 0.871) < (0.3173 : ℝ) := by
    rw [div_lt_iff₀ (Real.exp_pos _)]
    linarith
  have hP : (0.3183 : ℝ) < 1 - (0.871 + 1) / (Real.exp (1 / 0.871) * 0.871) := by
    have hdiv : (0.871 + 1) / (Real.exp (1 / 0.871) * 0.871) < (0.6817 : ℝ) := by
      rw [div_lt_iff₀ (mul_pos (Real.exp_pos _) (by norm_num))]
      linarith
    linarith
  linarith

private lemma limitProposerPayoff_lt_limitResponderPayoff_0873 :
    limitProposerPayoff 0.873 < limitResponderPayoff 0.873 := by
  obtain ⟨hlo, hhi⟩ := exp_inv_0873_bounds
  rw [limitResponderPayoff_def, limitProposerPayoff_def]
  have hR : (0.3180 : ℝ) < 1 / Real.exp (1 / 0.873) := by
    rw [lt_div_iff₀ (Real.exp_pos _)]
    linarith
  have hP : 1 - (0.873 + 1) / (Real.exp (1 / 0.873) * 0.873) < (0.3178 : ℝ) := by
    have hdiv : (0.6822 : ℝ) < (0.873 + 1) / (Real.exp (1 / 0.873) * 0.873) := by
      rw [lt_div_iff₀ (mul_pos (Real.exp_pos _) (by norm_num))]
      linarith
    linarith
  linarith

/-- There exists a unique proposer-to-responder ratio `c > 0` at which asymptotic proposers and
responders receive equal expected payoffs (`limitProposerPayoff c = limitResponderPayoff c`). -/
theorem existsUnique_equityRatio :
    ∃! c : ℝ, 0 < c ∧ limitProposerPayoff c = limitResponderPayoff c := by
  have hcont : ContinuousOn (fun c ↦ limitProposerPayoff c - limitResponderPayoff c)
      (Set.Icc (0.871 : ℝ) 0.873) := by
    refine (continuousOn_limitProposerPayoff.sub continuousOn_limitResponderPayoff).mono ?_
    intro c hc
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le (by norm_num) hc.1)
  have h0871 : 0 ≤ limitProposerPayoff 0.871 - limitResponderPayoff 0.871 :=
    sub_nonneg.mpr limitProposerPayoff_gt_limitResponderPayoff_0871.le
  have h0873 : limitProposerPayoff 0.873 - limitResponderPayoff 0.873 ≤ 0 :=
    sub_nonpos.mpr limitProposerPayoff_lt_limitResponderPayoff_0873.le
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' (by norm_num : (0.871 : ℝ) ≤ 0.873) hcont
    ⟨h0873, h0871⟩
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) hc_mem.1
  have hc_bal : limitProposerPayoff c = limitResponderPayoff c := sub_eq_zero.mp hc_eq
  refine ⟨c, ⟨hc_pos, hc_bal⟩, fun c' ⟨hc'_pos, hc'_bal⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := limitProposerPayoff_strictAntiOn hc'_pos hc_pos hlt
    have h2 := limitResponderPayoff_strictMonoOn hc'_pos hc_pos hlt
    linarith
  · have h1 := limitProposerPayoff_strictAntiOn hc_pos hc'_pos hgt
    have h2 := limitResponderPayoff_strictMonoOn hc_pos hc'_pos hgt
    linarith

/-- The unique positive asymptotic proposer-to-responder equity ratio `c > 0` where
`limitProposerPayoff c = limitResponderPayoff c`. -/
noncomputable def equityRatio : ℝ :=
  Classical.choose existsUnique_equityRatio

theorem equityRatio_pos : 0 < equityRatio :=
  (Classical.choose_spec existsUnique_equityRatio).1.1

theorem equityRatio_spec : limitProposerPayoff equityRatio = limitResponderPayoff equityRatio :=
  (Classical.choose_spec existsUnique_equityRatio).1.2

theorem eq_equityRatio_iff {c : ℝ} (hc : 0 < c) :
    c = equityRatio ↔ limitProposerPayoff c = limitResponderPayoff c := by
  constructor
  · rintro rfl
    exact equityRatio_spec
  · intro hbal
    exact (Classical.choose_spec existsUnique_equityRatio).2 c ⟨hc, hbal⟩

/-- The unique equity ratio satisfies `0.871 < equityRatio < 0.873` (hence `equityRatio < 1`, i.e.,
fewer proposers than responders). -/
theorem equityRatio_bounds : (0.871 : ℝ) < equityRatio ∧ equityRatio < (0.873 : ℝ) := by
  have h1 : limitResponderPayoff 0.871 < limitProposerPayoff 0.871 :=
    limitProposerPayoff_gt_limitResponderPayoff_0871
  have h2 : limitProposerPayoff 0.873 < limitResponderPayoff 0.873 :=
    limitProposerPayoff_lt_limitResponderPayoff_0873
  have heq := equityRatio_spec
  have hpos := equityRatio_pos
  constructor
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [h] at heq
      linarith
    · have hp := limitProposerPayoff_strictAntiOn hpos (by norm_num : (0 : ℝ) < 0.871) h
      have hr := limitResponderPayoff_strictMonoOn hpos (by norm_num : (0 : ℝ) < 0.871) h
      linarith
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [← h] at heq
      linarith
    · have hp := limitProposerPayoff_strictAntiOn (by norm_num : (0 : ℝ) < 0.873) hpos h
      have hr := limitResponderPayoff_strictMonoOn (by norm_num : (0 : ℝ) < 0.873) hpos h
      linarith

/-- At the equity ratio, the common asymptotic payoff of proposers and responders lies in
`(0.317, 0.319)`. -/
theorem limitResponderPayoff_equityRatio_bounds :
    (0.317 : ℝ) < limitResponderPayoff equityRatio ∧
      limitResponderPayoff equityRatio < (0.319 : ℝ) := by
  obtain ⟨hc_lo, hc_hi⟩ := equityRatio_bounds
  have hR_lo : limitResponderPayoff 0.871 < limitResponderPayoff equityRatio :=
    limitResponderPayoff_strictMonoOn (by norm_num) equityRatio_pos hc_lo
  have hR_hi : limitResponderPayoff equityRatio < limitResponderPayoff 0.873 :=
    limitResponderPayoff_strictMonoOn equityRatio_pos (by norm_num) hc_hi
  have hexp1 : (0.317 : ℝ) < limitResponderPayoff 0.871 := by
    rw [limitResponderPayoff_def, lt_div_iff₀ (Real.exp_pos _)]
    linarith [exp_inv_0871_bounds.2]
  have hexp2 : limitResponderPayoff 0.873 < (0.319 : ℝ) := by
    rw [limitResponderPayoff_def, div_lt_iff₀ (Real.exp_pos _)]
    linarith [exp_inv_0873_bounds.1]
  exact ⟨hexp1.trans hR_lo, hR_hi.trans hexp2⟩

/-- At the equity ratio, the asymptotic proposer payoff also lies in `(0.317, 0.319)`. -/
theorem limitProposerPayoff_equityRatio_bounds :
    (0.317 : ℝ) < limitProposerPayoff equityRatio ∧
      limitProposerPayoff equityRatio < (0.319 : ℝ) := by
  rw [equityRatio_spec]
  exact limitResponderPayoff_equityRatio_bounds

/-- At the equity ratio, the asymptotic equilibrium offer `limitOffer equityRatio` lies in
`(0.533, 0.535)`. -/
theorem limitOffer_equityRatio_bounds :
    (0.533 : ℝ) < limitOffer equityRatio ∧ limitOffer equityRatio < (0.535 : ℝ) := by
  obtain ⟨hc_lo, hc_hi⟩ := equityRatio_bounds
  have hs_lo : limitOffer 0.871 < limitOffer equityRatio :=
    limitOffer_strictMonoOn (by norm_num) equityRatio_pos hc_lo
  have hs_hi : limitOffer equityRatio < limitOffer 0.873 :=
    limitOffer_strictMonoOn equityRatio_pos (by norm_num) hc_hi
  have hlo : (0.533 : ℝ) < limitOffer 0.871 := by
    rw [limitOffer_def, lt_one_div (by norm_num) (mul_pos (by norm_num)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))))]
    linarith [exp_inv_0871_bounds.2]
  have hhi : limitOffer 0.873 < (0.535 : ℝ) := by
    rw [limitOffer_def, one_div_lt (mul_pos (by norm_num)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))) (by norm_num)]
    linarith [exp_inv_0873_bounds.1]
  exact ⟨hlo.trans hs_lo, hs_hi.trans hhi⟩

/-- **Proposer entry-cost shift of the equity ratio**: if proposers incur a skill/opportunity cost
`k ∈ (0, 1)` so their net asymptotic payoff is `limitProposerPayoff c - k`, there is a unique
cost-adjusted equity ratio `c(k) > 0` satisfying
`limitProposerPayoff c(k) - k = limitResponderPayoff c(k)`, and `c(k) < equityRatio` (yielding a
lower responder payoff in the equity state). -/
theorem existsUnique_costAdjustedEquityRatio {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃! c : ℝ, 0 < c ∧ limitProposerPayoff c - k = limitResponderPayoff c := by
  have h_lo_tendsto : Tendsto (fun c : ℝ ↦ limitProposerPayoff c - k - limitResponderPayoff c)
      (𝓝[>] 0) (𝓝 (1 - k - 0)) :=
    (tendsto_limitProposerPayoff_nhdsGT_zero.sub tendsto_const_nhds).sub
      tendsto_limitResponderPayoff_nhdsGT_zero
  have h_lo_pos : 0 < 1 - k - 0 := by linarith
  obtain ⟨c_lo, hc_lo_val, hc_lo_pos⟩ :=
    ((tendsto_order.mp h_lo_tendsto).1 0 h_lo_pos).and self_mem_nhdsWithin |>.exists
  have h_hi_neg : limitProposerPayoff equityRatio - k - limitResponderPayoff equityRatio < 0 := by
    linarith [equityRatio_spec]
  have hle : c_lo ≤ equityRatio := by
    by_contra hgt
    push Not at hgt
    have hp := limitProposerPayoff_strictAntiOn equityRatio_pos hc_lo_pos hgt
    have hr := limitResponderPayoff_strictMonoOn equityRatio_pos hc_lo_pos hgt
    linarith [equityRatio_spec]
  have hcont : ContinuousOn (fun c ↦ limitProposerPayoff c - k - limitResponderPayoff c)
      (Set.Icc c_lo equityRatio) := by
    refine ((continuousOn_limitProposerPayoff.sub continuousOn_const).sub
      continuousOn_limitResponderPayoff).mono fun c hc ↦ ?_
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le hc_lo_pos hc.1)
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hle hcont ⟨h_hi_neg.le, hc_lo_val.le⟩
  have hc_pos : 0 < c := lt_of_lt_of_le hc_lo_pos hc_mem.1
  have hc_bal : limitProposerPayoff c - k = limitResponderPayoff c := sub_eq_zero.mp hc_eq
  refine ⟨c, ⟨hc_pos, hc_bal⟩, fun c' ⟨hc'_pos, hc'_bal⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := limitProposerPayoff_strictAntiOn hc'_pos hc_pos hlt
    have h2 := limitResponderPayoff_strictMonoOn hc'_pos hc_pos hlt
    linarith
  · have h1 := limitProposerPayoff_strictAntiOn hc_pos hc'_pos hgt
    have h2 := limitResponderPayoff_strictMonoOn hc_pos hc'_pos hgt
    linarith

/-- Any cost-adjusted equity ratio `c` (`k > 0`) lies strictly below `equityRatio`, and yields a
strictly smaller responder equilibrium payoff than at `equityRatio`. -/
theorem costAdjustedEquityRatio_lt_equityRatio {k c : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hbal : limitProposerPayoff c - k = limitResponderPayoff c) :
    c < equityRatio ∧ limitResponderPayoff c < limitResponderPayoff equityRatio := by
  have hlt : c < equityRatio := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith [equityRatio_spec]
    · have hp := limitProposerPayoff_strictAntiOn equityRatio_pos hc hgt
      have hr := limitResponderPayoff_strictMonoOn equityRatio_pos hc hgt
      linarith [equityRatio_spec]
  exact ⟨hlt, limitResponderPayoff_strictMonoOn hc equityRatio_pos hlt⟩

end Papers.arxiv_2408_02410
