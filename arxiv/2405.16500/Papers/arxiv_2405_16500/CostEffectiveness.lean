module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushil Chhetri, Krishna Kiran Vamsi Dasu, K
   N Kavya, Sharath B N, Uma Shankar S, Somashekar N, Vineet Kumar Chadda, "Optimal Intervention
   Strategies and Cost-effectiveness Analysis study of Tuberculosis with reference to TPT,
   Malnutrition and Diabetes Management", arXiv:2405.16500, https://arxiv.org/abs/2405.16500.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16500.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Cost-Effectiveness Analysis and Epidemiological Indices for Tuberculosis Control

This module formalizes the epidemiological indices (pseudo-prevalence and annual incidence)
and the cost-effectiveness analysis framework for tuberculosis control interventions targeting
Tuberculosis Preventive Treatment (TPT), Malnutrition (MN), and Diabetes (D) management.

## Main declarations

* Epidemiological indices: `pseudoPrevalence`, `annualIncidence`, and positivity,
  nonnegativity, and monotonicity lemmas.
* Cost-effectiveness ratios: `acer`, `air`, `icer`, `icerOrigin`, and cross-multiplication
  comparison equivalences.
* Cost-effectiveness analysis (CEA) plane: `CEAQuadrant`, `ceaQuadrantOf`, and quadrant
  characterizations.
* Cost-effectiveness threshold (CET) geometry and policy rule: `frontierSlope`,
  `icer_le_cet_iff_frontier_shallower`, and `exists_max_icer_le_cet`.
* Column-scaling invariance: `scaleCost`, `scaleEffect`, `icer_scale`, order-preservation,
  and North-East quadrant preservation.
* Exact rational verification of the 2025 strategy data and scaled tables: `TBStrategy`,
  `tbStrategyCost`, `tbStrategyAverted`, `tbStrategyScaledCost`, `tbStrategyScaledAverted`,
  `tbStrategyScaledICER`, and exact bounds comparing unrounded vs. rounded table entries.

## Source correspondence

Formalizes Section 4 (Pseudo-Prevalence and Incidence) and Section 5 (Cost-Effectiveness
Analysis) of `main.tex` (`arXiv:2405.16500v1`), including Tables 11–13 (2025 intervention totals
from Tables 7 and 10).
-/

public section

namespace Papers.arxiv_2405_16500

/-! ### Epidemiological Indices: Pseudo-Prevalence and Incidence -/

/-- Pseudo-prevalence at a state vector `x = (U, T_l, T_d, T_t, R)` relative to initial
population `N0`: the ratio `(T_l + T_d + T_t) / N0`. -/
@[expose] noncomputable def pseudoPrevalence (N0 : ℝ) (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (x 1 + x 2 + x 3) / N0

theorem pseudoPrevalence_def :
    pseudoPrevalence = fun N0 x ↦ (x 1 + x 2 + x 3) / N0 := rfl

theorem pseudoPrevalence_apply (N0 : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    pseudoPrevalence N0 x = (x 1 + x 2 + x 3) / N0 := rfl

/-- Pseudo-prevalence is nonnegative when `N0 > 0` and all compartment counts are
nonnegative. -/
theorem pseudoPrevalence_nonneg {N0 : ℝ} {x : EuclideanSpace ℝ (Fin 5)}
    (hN0 : 0 < N0) (hx : ∀ i, 0 ≤ x i) : 0 ≤ pseudoPrevalence N0 x := by
  rw [pseudoPrevalence_apply]
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  positivity

/-- Pseudo-prevalence is positive when `N0 > 0`, all compartment counts are nonnegative, and
at least one infected compartment is strictly positive. -/
theorem pseudoPrevalence_pos {N0 : ℝ} {x : EuclideanSpace ℝ (Fin 5)}
    (hN0 : 0 < N0) (hx : ∀ i, 0 ≤ x i)
    (hpos : 0 < x 1 ∨ 0 < x 2 ∨ 0 < x 3) : 0 < pseudoPrevalence N0 x := by
  rw [pseudoPrevalence_apply]
  have hsum : 0 < x 1 + x 2 + x 3 := by
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    rcases hpos with h | h | h <;> linarith
  exact div_pos hsum hN0

/-- Pseudo-prevalence is positive when `N0 > 0` and all compartment counts are strictly
positive. -/
theorem pseudoPrevalence_pos_of_pos {N0 : ℝ} {x : EuclideanSpace ℝ (Fin 5)}
    (hN0 : 0 < N0) (hx : ∀ i, 0 < x i) : 0 < pseudoPrevalence N0 x :=
  pseudoPrevalence_pos hN0 (fun i ↦ (hx i).le) (Or.inl (hx 1))

/-- Pseudo-prevalence is at most `1` whenever the infected compartment sum does not exceed
the positive reference population `N0`. -/
theorem pseudoPrevalence_le_one {N0 : ℝ} {x : EuclideanSpace ℝ (Fin 5)}
    (hN0 : 0 < N0) (hsum : x 1 + x 2 + x 3 ≤ N0) :
    pseudoPrevalence N0 x ≤ 1 := by
  rw [pseudoPrevalence_apply, div_le_one hN0]
  exact hsum

/-- Pseudo-prevalence is monotone in the state compartments for `N0 > 0`. -/
theorem pseudoPrevalence_mono {N0 : ℝ} {x y : EuclideanSpace ℝ (Fin 5)}
    (hN0 : 0 < N0) (hxy : ∀ i, x i ≤ y i) :
    pseudoPrevalence N0 x ≤ pseudoPrevalence N0 y := by
  simp only [pseudoPrevalence_apply]
  gcongr
  · exact hxy 1
  · exact hxy 2
  · exact hxy 3

/-- Pseudo-prevalence is antitone in the reference population `N0` when the infected sum is
nonnegative. -/
theorem pseudoPrevalence_antitone_N0 {N0₁ N0₂ : ℝ} {x : EuclideanSpace ℝ (Fin 5)}
    (hN1 : 0 < N0₁) (hN : N0₁ ≤ N0₂) (hx : ∀ i, 0 ≤ x i) :
    pseudoPrevalence N0₂ x ≤ pseudoPrevalence N0₁ x := by
  simp only [pseudoPrevalence_apply]
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  gcongr

/-- Annual incidence per day relative to initial population `N0`: `newCases / (N0 * 365)`. -/
@[expose] noncomputable def annualIncidence (N0 newCases : ℝ) : ℝ :=
  newCases / (N0 * 365)

theorem annualIncidence_def :
    annualIncidence = fun N0 newCases ↦ newCases / (N0 * 365) := rfl

theorem annualIncidence_apply (N0 newCases : ℝ) :
    annualIncidence N0 newCases = newCases / (N0 * 365) := rfl

/-- Annual incidence is nonnegative when `N0 > 0` and `newCases ≥ 0`. -/
theorem annualIncidence_nonneg {N0 newCases : ℝ}
    (hN0 : 0 < N0) (hnew : 0 ≤ newCases) : 0 ≤ annualIncidence N0 newCases := by
  rw [annualIncidence_apply]
  positivity

/-- Annual incidence is strictly positive when `N0 > 0` and `newCases > 0`. -/
theorem annualIncidence_pos {N0 newCases : ℝ}
    (hN0 : 0 < N0) (hnew : 0 < newCases) : 0 < annualIncidence N0 newCases := by
  rw [annualIncidence_apply]
  positivity

/-- Annual incidence is monotone in `newCases` for `N0 > 0`. -/
theorem annualIncidence_mono {N0 c₁ c₂ : ℝ}
    (hN0 : 0 < N0) (hc : c₁ ≤ c₂) :
    annualIncidence N0 c₁ ≤ annualIncidence N0 c₂ := by
  simp only [annualIncidence_apply]
  gcongr

/-- Annual incidence is antitone in the reference population `N0` for `newCases ≥ 0`. -/
theorem annualIncidence_antitone_N0 {N0₁ N0₂ newCases : ℝ}
    (hN1 : 0 < N0₁) (hN : N0₁ ≤ N0₂) (hnew : 0 ≤ newCases) :
    annualIncidence N0₂ newCases ≤ annualIncidence N0₁ newCases := by
  simp only [annualIncidence_apply]
  gcongr

/-- When `newCases` equals the infected compartment sum `x 1 + x 2 + x 3`, annual incidence
equals `pseudoPrevalence N0 x / 365`. -/
theorem annualIncidence_eq_pseudoPrevalence_div (N0 : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    annualIncidence N0 (x 1 + x 2 + x 3) = pseudoPrevalence N0 x / 365 := by
  simp only [annualIncidence_apply, pseudoPrevalence_apply, div_div]

/-! ### Cost-Effectiveness Ratios: ACER, AIR, and ICER -/

/-- Average Cost-Effectiveness Ratio (ACER): total cost incurred divided by total cases
averted. -/
@[expose] noncomputable def acer (cost averted : ℝ) : ℝ :=
  cost / averted

theorem acer_def : acer = fun cost averted ↦ cost / averted := rfl

theorem acer_apply (cost averted : ℝ) : acer cost averted = cost / averted := rfl

/-- ACER is nonnegative when `cost ≥ 0` and `averted > 0`. -/
theorem acer_nonneg {cost averted : ℝ} (hc : 0 ≤ cost) (ha : 0 < averted) :
    0 ≤ acer cost averted := by
  rw [acer_apply]
  exact div_nonneg hc ha.le

/-- ACER is strictly positive when `cost > 0` and `averted > 0`. -/
theorem acer_pos {cost averted : ℝ} (hc : 0 < cost) (ha : 0 < averted) :
    0 < acer cost averted := by
  rw [acer_apply]
  exact div_pos hc ha

/-- Cross-multiplication characterization of `acer c₁ a₁ ≤ acer c₂ a₂` for positive cases
averted. -/
theorem acer_le_acer_iff {c₁ a₁ c₂ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    acer c₁ a₁ ≤ acer c₂ a₂ ↔ c₁ * a₂ ≤ c₂ * a₁ := by
  simp only [acer_apply]
  exact div_le_div_iff₀ ha₁ ha₂

/-- Cross-multiplication characterization of `acer c₁ a₁ < acer c₂ a₂` for positive cases
averted. -/
theorem acer_lt_acer_iff {c₁ a₁ c₂ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    acer c₁ a₁ < acer c₂ a₂ ↔ c₁ * a₂ < c₂ * a₁ := by
  simp only [acer_apply]
  exact div_lt_div_iff₀ ha₁ ha₂

/-- Averted Infections Ratio (AIR): total cases averted divided by total cases recovered. -/
@[expose] noncomputable def air (averted recovered : ℝ) : ℝ :=
  averted / recovered

theorem air_def : air = fun averted recovered ↦ averted / recovered := rfl

theorem air_apply (averted recovered : ℝ) : air averted recovered = averted / recovered := rfl

/-- AIR is nonnegative when `averted ≥ 0` and `recovered > 0`. -/
theorem air_nonneg {averted recovered : ℝ} (ha : 0 ≤ averted) (hr : 0 < recovered) :
    0 ≤ air averted recovered := by
  rw [air_apply]
  exact div_nonneg ha hr.le

/-- AIR is strictly positive when `averted > 0` and `recovered > 0`. -/
theorem air_pos {averted recovered : ℝ} (ha : 0 < averted) (hr : 0 < recovered) :
    0 < air averted recovered := by
  rw [air_apply]
  exact div_pos ha hr

/-- Cross-multiplication characterization of `air a₁ r₁ ≤ air a₂ r₂` for positive recovered
counts. -/
theorem air_le_air_iff {a₁ r₁ a₂ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    air a₁ r₁ ≤ air a₂ r₂ ↔ a₁ * r₂ ≤ a₂ * r₁ := by
  simp only [air_apply]
  exact div_le_div_iff₀ hr₁ hr₂

/-- Cross-multiplication characterization of `air a₁ r₁ < air a₂ r₂` for positive recovered
counts. -/
theorem air_lt_air_iff {a₁ r₁ a₂ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    air a₁ r₁ < air a₂ r₂ ↔ a₁ * r₂ < a₂ * r₁ := by
  simp only [air_apply]
  exact div_lt_div_iff₀ hr₁ hr₂

/-- Incremental Cost-Effectiveness Ratio (ICER) comparing strategy `(c₂, e₂)` against baseline
`(c₁, e₁)`: `(c₂ - c₁) / (e₂ - e₁)`. -/
@[expose] noncomputable def icer (c₁ e₁ c₂ e₂ : ℝ) : ℝ :=
  (c₂ - c₁) / (e₂ - e₁)

theorem icer_def : icer = fun c₁ e₁ c₂ e₂ ↦ (c₂ - c₁) / (e₂ - e₁) := rfl

theorem icer_apply (c₁ e₁ c₂ e₂ : ℝ) : icer c₁ e₁ c₂ e₂ = (c₂ - c₁) / (e₂ - e₁) := rfl

/-- ICER relative to the zero-cost, zero-effect baseline: `c / e`. -/
@[expose] noncomputable def icerOrigin (c e : ℝ) : ℝ :=
  c / e

theorem icerOrigin_def : icerOrigin = fun c e ↦ c / e := rfl

theorem icerOrigin_apply (c e : ℝ) : icerOrigin c e = c / e := rfl

/-- Comparing against `(0, 0)` with `icer` agrees with `icerOrigin`. -/
theorem icer_zero_left (c e : ℝ) : icer 0 0 c e = icerOrigin c e := by
  simp only [icer_apply, icerOrigin_apply, sub_zero]

/-- `icerOrigin` coincides algebraically with `acer`. -/
theorem icerOrigin_eq_acer (c e : ℝ) : icerOrigin c e = acer c e := rfl

/-! ### Four Quadrants of the Cost-Effectiveness Analysis (CEA) Plane -/

/-- Quadrant classification of incremental cost `dc` and incremental effectiveness `de` in
the CEA plane (`NE`: `dc > 0, de > 0`; `NW`: `dc > 0, de ≤ 0`; `SW`: `dc ≤ 0, de ≤ 0`;
`SE`: `dc ≤ 0, de > 0`). -/
@[expose] noncomputable def ceaQuadrantOf (dc de : ℝ) : CEAQuadrant :=
  @ite _ (0 < dc) (Classical.dec _)
    (@ite _ (0 < de) (Classical.dec _) .NE .NW)
    (@ite _ (0 < de) (Classical.dec _) .SE .SW)

theorem ceaQuadrantOf_def :
    ceaQuadrantOf = fun dc de ↦
      @ite _ (0 < dc) (Classical.dec _)
        (@ite _ (0 < de) (Classical.dec _) .NE .NW)
        (@ite _ (0 < de) (Classical.dec _) .SE .SW) := rfl

theorem ceaQuadrantOf_apply (dc de : ℝ) :
    ceaQuadrantOf dc de =
      @ite _ (0 < dc) (Classical.dec _)
        (@ite _ (0 < de) (Classical.dec _) .NE .NW)
        (@ite _ (0 < de) (Classical.dec _) .SE .SW) := rfl

/-- Positive incremental cost and positive incremental effectiveness lie in the North-East
(`NE`) quadrant. -/
theorem ceaQuadrantOf_ne {dc de : ℝ} (hdc : 0 < dc) (hde : 0 < de) :
    ceaQuadrantOf dc de = .NE := by
  simp [ceaQuadrantOf_apply, hdc, hde]

/-- Positive incremental cost and negative incremental effectiveness lie in the North-West
(`NW`) quadrant. -/
theorem ceaQuadrantOf_nw {dc de : ℝ} (hdc : 0 < dc) (hde : de < 0) :
    ceaQuadrantOf dc de = .NW := by
  simp [ceaQuadrantOf_apply, hdc, not_lt_of_gt hde]

/-- Negative incremental cost and negative incremental effectiveness lie in the South-West
(`SW`) quadrant. -/
theorem ceaQuadrantOf_sw {dc de : ℝ} (hdc : dc < 0) (hde : de < 0) :
    ceaQuadrantOf dc de = .SW := by
  simp [ceaQuadrantOf_apply, not_lt_of_gt hdc, not_lt_of_gt hde]

/-- Negative incremental cost and positive incremental effectiveness lie in the South-East
(`SE`) quadrant. -/
theorem ceaQuadrantOf_se {dc de : ℝ} (hdc : dc < 0) (hde : 0 < de) :
    ceaQuadrantOf dc de = .SE := by
  simp [ceaQuadrantOf_apply, not_lt_of_gt hdc, hde]

/-- Exact characterization of the North-East (`NE`) quadrant. -/
theorem ceaQuadrantOf_eq_ne_iff {dc de : ℝ} :
    ceaQuadrantOf dc de = .NE ↔ 0 < dc ∧ 0 < de := by
  by_cases hdc : 0 < dc <;> by_cases hde : 0 < de <;>
    simp [ceaQuadrantOf_apply, hdc, hde]

/-- Any pair with strictly positive cost and strictly positive effectiveness lies in the
North-East (`NE`) quadrant. -/
theorem ceaQuadrantOf_pos {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ceaQuadrantOf c e = .NE :=
  ceaQuadrantOf_ne hc he

/-- In the North-East quadrant (`c₁ < c₂`, `e₁ < e₂`), ICER is strictly positive. -/
theorem icer_pos_of_ne {c₁ e₁ c₂ e₂ : ℝ} (hc : c₁ < c₂) (he : e₁ < e₂) :
    0 < icer c₁ e₁ c₂ e₂ := by
  rw [icer_apply]
  exact div_pos (sub_pos.mpr hc) (sub_pos.mpr he)

/-- In the South-East quadrant (`c₂ < c₁`, `e₁ < e₂`), ICER is strictly negative (the second
intervention dominates). -/
theorem icer_neg_of_se {c₁ e₁ c₂ e₂ : ℝ} (hc : c₂ < c₁) (he : e₁ < e₂) :
    icer c₁ e₁ c₂ e₂ < 0 := by
  rw [icer_apply]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hc) (sub_pos.mpr he)

/-! ### Cost-Effectiveness Threshold (CET) vs. Frontier Slope and Policy Rule -/

/-- Slope of the cost-effectiveness frontier segment joining `(e₁, c₁)` to `(e₂, c₂)`. -/
@[expose] noncomputable def frontierSlope (c₁ e₁ c₂ e₂ : ℝ) : ℝ :=
  (c₂ - c₁) / (e₂ - e₁)

theorem frontierSlope_def :
    frontierSlope = fun c₁ e₁ c₂ e₂ ↦ (c₂ - c₁) / (e₂ - e₁) := rfl

theorem frontierSlope_apply (c₁ e₁ c₂ e₂ : ℝ) :
    frontierSlope c₁ e₁ c₂ e₂ = (c₂ - c₁) / (e₂ - e₁) := rfl

/-- The frontier slope equals the ICER between the two adjacent strategies. -/
theorem frontierSlope_eq_icer (c₁ e₁ c₂ e₂ : ℝ) :
    frontierSlope c₁ e₁ c₂ e₂ = icer c₁ e₁ c₂ e₂ := rfl

/-- When `e₁ < e₂`, `icer c₁ e₁ c₂ e₂ ≤ cet` holds if and only if the frontier segment is
no steeper than the cost-effectiveness threshold `cet`: `c₂ - c₁ ≤ cet * (e₂ - e₁)`. -/
theorem icer_le_cet_iff_frontier_shallower {c₁ e₁ c₂ e₂ cet : ℝ} (he : e₁ < e₂) :
    icer c₁ e₁ c₂ e₂ ≤ cet ↔ c₂ - c₁ ≤ cet * (e₂ - e₁) := by
  rw [icer_apply]
  exact div_le_iff₀ (sub_pos.mpr he)

/-- When `e₁ < e₂`, `icer c₁ e₁ c₂ e₂ < cet` holds if and only if the frontier segment is
strictly shallower than the CET line: `c₂ - c₁ < cet * (e₂ - e₁)`. -/
theorem icer_lt_cet_iff_frontier_strictly_shallower {c₁ e₁ c₂ e₂ cet : ℝ} (he : e₁ < e₂) :
    icer c₁ e₁ c₂ e₂ < cet ↔ c₂ - c₁ < cet * (e₂ - e₁) := by
  rw [icer_apply]
  exact div_lt_iff₀ (sub_pos.mpr he)

/-- When `e₁ < e₂`, `cet < icer c₁ e₁ c₂ e₂` holds if and only if the frontier segment is
strictly steeper than the CET line: `cet * (e₂ - e₁) < c₂ - c₁`. -/
theorem cet_lt_icer_iff_frontier_steeper {c₁ e₁ c₂ e₂ cet : ℝ} (he : e₁ < e₂) :
    cet < icer c₁ e₁ c₂ e₂ ↔ cet * (e₂ - e₁) < c₂ - c₁ := by
  rw [icer_apply]
  exact lt_div_iff₀ (sub_pos.mpr he)

/-- Origin frontier threshold characterization: for `0 < e`, `icerOrigin c e ≤ cet` holds
if and only if `c ≤ cet * e`. -/
theorem icerOrigin_le_cet_iff {c e cet : ℝ} (he : 0 < e) :
    icerOrigin c e ≤ cet ↔ c ≤ cet * e := by
  rw [icerOrigin_apply]
  exact div_le_iff₀ he

/-- Origin frontier steepness characterization: for `0 < e`, `cet < icerOrigin c e` holds
if and only if `cet * e < c`. -/
theorem cet_lt_icerOrigin_iff {c e cet : ℝ} (he : 0 < e) :
    cet < icerOrigin c e ↔ cet * e < c := by
  rw [icerOrigin_apply]
  exact lt_div_iff₀ he

/-- Policy-maker recommendation existence theorem: for any finite set of strategies
containing at least one strategy with `icerVal s ≤ cet`, there exists an admissible strategy
achieving the maximum ICER among all strategies with `icerVal ≤ cet`. -/
theorem exists_max_icer_le_cet {α : Type*} (S : Finset α) (icerVal : α → ℝ) (cet : ℝ)
    (hEx : ∃ s ∈ S, icerVal s ≤ cet) :
    ∃ s ∈ S, icerVal s ≤ cet ∧ ∀ t ∈ S, icerVal t ≤ cet → icerVal t ≤ icerVal s := by
  classical
  let T : Finset α := S.filter (fun s ↦ icerVal s ≤ cet)
  have hT : T.Nonempty := by
    rcases hEx with ⟨s, hsS, hscet⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨hsS, hscet⟩⟩
  obtain ⟨s, hsT, hmax⟩ := T.exists_max_image icerVal hT
  have hsMem := Finset.mem_filter.mp hsT
  exact ⟨s, hsMem.1, hsMem.2, fun t htS htcet ↦ hmax t (Finset.mem_filter.mpr ⟨htS, htcet⟩)⟩

/-! ### Column-Scaling Transformation Law -/

/-- Column-scaling of cost by factor `alpha`: `c / alpha`. -/
@[expose] noncomputable def scaleCost (alpha c : ℝ) : ℝ :=
  c / alpha

theorem scaleCost_def : scaleCost = fun alpha c ↦ c / alpha := rfl

theorem scaleCost_apply (alpha c : ℝ) : scaleCost alpha c = c / alpha := rfl

/-- Column-scaling of effectiveness by factor `beta`: `e / beta`. -/
@[expose] noncomputable def scaleEffect (beta e : ℝ) : ℝ :=
  e / beta

theorem scaleEffect_def : scaleEffect = fun beta e ↦ e / beta := rfl

theorem scaleEffect_apply (beta e : ℝ) : scaleEffect beta e = e / beta := rfl

/-- Column-scaling transformation law for ICER: scaling cost by `alpha > 0` and
effectiveness by `beta > 0` multiplies ICER by `beta / alpha`. -/
theorem icer_scale {alpha beta : ℝ} (c₁ e₁ c₂ e₂ : ℝ) (ha : 0 < alpha) (hb : 0 < beta) :
    icer (c₁ / alpha) (e₁ / beta) (c₂ / alpha) (e₂ / beta) =
      (beta / alpha) * icer c₁ e₁ c₂ e₂ := by
  have ha0 : alpha ≠ 0 := ha.ne'
  have hb0 : beta ≠ 0 := hb.ne'
  simp only [icer_apply]
  field_simp

/-- Column-scaling transformation law expressed via `scaleCost` and `scaleEffect`. -/
theorem icer_scaleCost_scaleEffect {alpha beta : ℝ} (c₁ e₁ c₂ e₂ : ℝ)
    (ha : 0 < alpha) (hb : 0 < beta) :
    icer (scaleCost alpha c₁) (scaleEffect beta e₁)
        (scaleCost alpha c₂) (scaleEffect beta e₂) =
      (beta / alpha) * icer c₁ e₁ c₂ e₂ := by
  simp only [scaleCost_apply, scaleEffect_apply]
  exact icer_scale c₁ e₁ c₂ e₂ ha hb

/-- Column-scaling transformation law for `icerOrigin`. -/
theorem icerOrigin_scale {alpha beta : ℝ} (c e : ℝ) (ha : 0 < alpha) (hb : 0 < beta) :
    icerOrigin (c / alpha) (e / beta) = (beta / alpha) * icerOrigin c e := by
  rw [← icer_zero_left, ← icer_zero_left]
  simpa only [zero_div] using icer_scale 0 0 c e ha hb

/-- Positive column scaling (`alpha > 0`, `beta > 0`) preserves the `≤` order between ICERs. -/
theorem icer_scale_le_iff {alpha beta : ℝ} (c₁ e₁ c₂ e₂ c₃ e₃ c₄ e₄ : ℝ)
    (ha : 0 < alpha) (hb : 0 < beta) :
    icer c₁ e₁ c₂ e₂ ≤ icer c₃ e₃ c₄ e₄ ↔
      icer (c₁ / alpha) (e₁ / beta) (c₂ / alpha) (e₂ / beta) ≤
        icer (c₃ / alpha) (e₃ / beta) (c₄ / alpha) (e₄ / beta) := by
  rw [icer_scale c₁ e₁ c₂ e₂ ha hb, icer_scale c₃ e₃ c₄ e₄ ha hb]
  have hfac : 0 < beta / alpha := div_pos hb ha
  exact (mul_le_mul_iff_right₀ hfac).symm

/-- Positive column scaling (`alpha > 0`, `beta > 0`) preserves the strict `<` order between
ICERs. -/
theorem icer_scale_lt_iff {alpha beta : ℝ} (c₁ e₁ c₂ e₂ c₃ e₃ c₄ e₄ : ℝ)
    (ha : 0 < alpha) (hb : 0 < beta) :
    icer c₁ e₁ c₂ e₂ < icer c₃ e₃ c₄ e₄ ↔
      icer (c₁ / alpha) (e₁ / beta) (c₂ / alpha) (e₂ / beta) <
        icer (c₃ / alpha) (e₃ / beta) (c₄ / alpha) (e₄ / beta) := by
  rw [icer_scale c₁ e₁ c₂ e₂ ha hb, icer_scale c₃ e₃ c₄ e₄ ha hb]
  have hfac : 0 < beta / alpha := div_pos hb ha
  exact (mul_lt_mul_iff_right₀ hfac).symm

/-- Positive column scaling preserves every CEA plane quadrant. -/
theorem ceaQuadrantOf_scale {alpha beta dc de : ℝ} (ha : 0 < alpha) (hb : 0 < beta) :
    ceaQuadrantOf (dc / alpha) (de / beta) = ceaQuadrantOf dc de := by
  by_cases hdc : 0 < dc <;> by_cases hde : 0 < de <;>
    simp [ceaQuadrantOf_apply, hdc, hde, div_pos_iff_of_pos_right ha,
      div_pos_iff_of_pos_right hb]

/-- Positive column scaling preserves membership in the North-East (`NE`) quadrant. -/
theorem ceaQuadrantOf_scale_ne_iff {alpha beta dc de : ℝ} (ha : 0 < alpha) (hb : 0 < beta) :
    ceaQuadrantOf (dc / alpha) (de / beta) = .NE ↔ ceaQuadrantOf dc de = .NE := by
  rw [ceaQuadrantOf_scale ha hb]

/-! ### Exact Verification of 2025 Intervention Tables -/

/-- Exact 2025 total cost incurred by each intervention strategy as an exact rational value. -/
@[expose] noncomputable def tbStrategyCost : TBStrategy → ℝ
  | .D => 4405105514 / 100
  | .TPT => 3956562305 / 100
  | .TPT_D => 3741526088 / 100
  | .MN => 3699636219 / 100
  | .MN_D => 3692863828 / 100
  | .TPT_MN => 3734757758 / 100
  | .TPT_MN_D => 3824596554 / 100

theorem tbStrategyCost_def :
    tbStrategyCost = fun s ↦ match s with
      | .D => 4405105514 / 100
      | .TPT => 3956562305 / 100
      | .TPT_D => 3741526088 / 100
      | .MN => 3699636219 / 100
      | .MN_D => 3692863828 / 100
      | .TPT_MN => 3734757758 / 100
      | .TPT_MN_D => 3824596554 / 100 := rfl

theorem tbStrategyCost_apply (s : TBStrategy) :
    tbStrategyCost s = match s with
      | .D => 4405105514 / 100
      | .TPT => 3956562305 / 100
      | .TPT_D => 3741526088 / 100
      | .MN => 3699636219 / 100
      | .MN_D => 3692863828 / 100
      | .TPT_MN => 3734757758 / 100
      | .TPT_MN_D => 3824596554 / 100 := rfl

/-- Exact 2025 total cases averted by each intervention strategy as an exact rational value. -/
@[expose] noncomputable def tbStrategyAverted : TBStrategy → ℝ
  | .D => 7705652 / 100
  | .TPT => 8768668 / 100
  | .TPT_D => 9380188 / 100
  | .MN => 9578654 / 100
  | .MN_D => 9852416 / 100
  | .TPT_MN => 10010545 / 100
  | .TPT_MN_D => 10174350 / 100

theorem tbStrategyAverted_def :
    tbStrategyAverted = fun s ↦ match s with
      | .D => 7705652 / 100
      | .TPT => 8768668 / 100
      | .TPT_D => 9380188 / 100
      | .MN => 9578654 / 100
      | .MN_D => 9852416 / 100
      | .TPT_MN => 10010545 / 100
      | .TPT_MN_D => 10174350 / 100 := rfl

theorem tbStrategyAverted_apply (s : TBStrategy) :
    tbStrategyAverted s = match s with
      | .D => 7705652 / 100
      | .TPT => 8768668 / 100
      | .TPT_D => 9380188 / 100
      | .MN => 9578654 / 100
      | .MN_D => 9852416 / 100
      | .TPT_MN => 10010545 / 100
      | .TPT_MN_D => 10174350 / 100 := rfl

/-- Position of each intervention strategy in the ascending order of cases averted. -/
@[expose] def tbStrategyRank : TBStrategy → Fin 7
  | .D => 0
  | .TPT => 1
  | .TPT_D => 2
  | .MN => 3
  | .MN_D => 4
  | .TPT_MN => 5
  | .TPT_MN_D => 6

theorem tbStrategyRank_def :
    tbStrategyRank = fun s ↦ match s with
      | .D => 0
      | .TPT => 1
      | .TPT_D => 2
      | .MN => 3
      | .MN_D => 4
      | .TPT_MN => 5
      | .TPT_MN_D => 6 := rfl

theorem tbStrategyRank_apply (s : TBStrategy) :
    tbStrategyRank s = match s with
      | .D => 0
      | .TPT => 1
      | .TPT_D => 2
      | .MN => 3
      | .MN_D => 4
      | .TPT_MN => 5
      | .TPT_MN_D => 6 := rfl

/-- Finite set of all seven 2025 intervention strategies. -/
@[expose] def tbStrategySet : Finset TBStrategy :=
  {.D, .TPT, .TPT_D, .MN, .MN_D, .TPT_MN, .TPT_MN_D}

theorem tbStrategySet_def :
    tbStrategySet = {.D, .TPT, .TPT_D, .MN, .MN_D, .TPT_MN, .TPT_MN_D} := rfl

theorem tbStrategySet_apply :
    tbStrategySet = {.D, .TPT, .TPT_D, .MN, .MN_D, .TPT_MN, .TPT_MN_D} := rfl

/-- Every `TBStrategy` belongs to `tbStrategySet`. -/
theorem mem_tbStrategySet (s : TBStrategy) : s ∈ tbStrategySet := by
  cases s <;> simp [tbStrategySet_apply]

/-- Minimum 2025 cost scale factor (`36928638.28`, attained by `MN_D`). -/
@[expose] noncomputable def tbCostScale : ℝ :=
  3692863828 / 100

theorem tbCostScale_def : tbCostScale = tbStrategyCost .MN_D := rfl

theorem tbCostScale_apply : tbCostScale = 3692863828 / 100 := rfl

/-- Minimum 2025 averted-cases scale factor (`77056.52`, attained by `D`). -/
@[expose] noncomputable def tbAvertedScale : ℝ :=
  7705652 / 100

theorem tbAvertedScale_def : tbAvertedScale = tbStrategyAverted .D := rfl

theorem tbAvertedScale_apply : tbAvertedScale = 7705652 / 100 := rfl

/-- Unrounded scaled 2025 cost for strategy `s`. -/
@[expose] noncomputable def tbStrategyScaledCost (s : TBStrategy) : ℝ :=
  scaleCost tbCostScale (tbStrategyCost s)

theorem tbStrategyScaledCost_def :
    tbStrategyScaledCost = fun s ↦ scaleCost tbCostScale (tbStrategyCost s) := rfl

theorem tbStrategyScaledCost_apply (s : TBStrategy) :
    tbStrategyScaledCost s = scaleCost tbCostScale (tbStrategyCost s) := rfl

/-- Unrounded scaled 2025 averted cases for strategy `s`. -/
@[expose] noncomputable def tbStrategyScaledAverted (s : TBStrategy) : ℝ :=
  scaleEffect tbAvertedScale (tbStrategyAverted s)

theorem tbStrategyScaledAverted_def :
    tbStrategyScaledAverted = fun s ↦ scaleEffect tbAvertedScale (tbStrategyAverted s) := rfl

theorem tbStrategyScaledAverted_apply (s : TBStrategy) :
    tbStrategyScaledAverted s = scaleEffect tbAvertedScale (tbStrategyAverted s) := rfl

/-- Exact unrounded scaled ICER of each 2025 strategy relative to its predecessor in the
averted-cases ordering (and relative to the origin for `D`). -/
@[expose] noncomputable def tbStrategyScaledICER : TBStrategy → ℝ
  | .D => icerOrigin (tbStrategyScaledCost .D) (tbStrategyScaledAverted .D)
  | .TPT => icer (tbStrategyScaledCost .D) (tbStrategyScaledAverted .D)
      (tbStrategyScaledCost .TPT) (tbStrategyScaledAverted .TPT)
  | .TPT_D => icer (tbStrategyScaledCost .TPT) (tbStrategyScaledAverted .TPT)
      (tbStrategyScaledCost .TPT_D) (tbStrategyScaledAverted .TPT_D)
  | .MN => icer (tbStrategyScaledCost .TPT_D) (tbStrategyScaledAverted .TPT_D)
      (tbStrategyScaledCost .MN) (tbStrategyScaledAverted .MN)
  | .MN_D => icer (tbStrategyScaledCost .MN) (tbStrategyScaledAverted .MN)
      (tbStrategyScaledCost .MN_D) (tbStrategyScaledAverted .MN_D)
  | .TPT_MN => icer (tbStrategyScaledCost .MN_D) (tbStrategyScaledAverted .MN_D)
      (tbStrategyScaledCost .TPT_MN) (tbStrategyScaledAverted .TPT_MN)
  | .TPT_MN_D => icer (tbStrategyScaledCost .TPT_MN) (tbStrategyScaledAverted .TPT_MN)
      (tbStrategyScaledCost .TPT_MN_D) (tbStrategyScaledAverted .TPT_MN_D)

theorem tbStrategyScaledICER_def :
    tbStrategyScaledICER = fun s ↦ match s with
      | .D => icerOrigin (tbStrategyScaledCost .D) (tbStrategyScaledAverted .D)
      | .TPT => icer (tbStrategyScaledCost .D) (tbStrategyScaledAverted .D)
          (tbStrategyScaledCost .TPT) (tbStrategyScaledAverted .TPT)
      | .TPT_D => icer (tbStrategyScaledCost .TPT) (tbStrategyScaledAverted .TPT)
          (tbStrategyScaledCost .TPT_D) (tbStrategyScaledAverted .TPT_D)
      | .MN => icer (tbStrategyScaledCost .TPT_D) (tbStrategyScaledAverted .TPT_D)
          (tbStrategyScaledCost .MN) (tbStrategyScaledAverted .MN)
      | .MN_D => icer (tbStrategyScaledCost .MN) (tbStrategyScaledAverted .MN)
          (tbStrategyScaledCost .MN_D) (tbStrategyScaledAverted .MN_D)
      | .TPT_MN => icer (tbStrategyScaledCost .MN_D) (tbStrategyScaledAverted .MN_D)
          (tbStrategyScaledCost .TPT_MN) (tbStrategyScaledAverted .TPT_MN)
      | .TPT_MN_D => icer (tbStrategyScaledCost .TPT_MN) (tbStrategyScaledAverted .TPT_MN)
          (tbStrategyScaledCost .TPT_MN_D) (tbStrategyScaledAverted .TPT_MN_D) := rfl

theorem tbStrategyScaledICER_apply (s : TBStrategy) :
    tbStrategyScaledICER s = match s with
      | .D => icerOrigin (tbStrategyScaledCost .D) (tbStrategyScaledAverted .D)
      | .TPT => icer (tbStrategyScaledCost .D) (tbStrategyScaledAverted .D)
          (tbStrategyScaledCost .TPT) (tbStrategyScaledAverted .TPT)
      | .TPT_D => icer (tbStrategyScaledCost .TPT) (tbStrategyScaledAverted .TPT)
          (tbStrategyScaledCost .TPT_D) (tbStrategyScaledAverted .TPT_D)
      | .MN => icer (tbStrategyScaledCost .TPT_D) (tbStrategyScaledAverted .TPT_D)
          (tbStrategyScaledCost .MN) (tbStrategyScaledAverted .MN)
      | .MN_D => icer (tbStrategyScaledCost .MN) (tbStrategyScaledAverted .MN)
          (tbStrategyScaledCost .MN_D) (tbStrategyScaledAverted .MN_D)
      | .TPT_MN => icer (tbStrategyScaledCost .MN_D) (tbStrategyScaledAverted .MN_D)
          (tbStrategyScaledCost .TPT_MN) (tbStrategyScaledAverted .TPT_MN)
      | .TPT_MN_D => icer (tbStrategyScaledCost .TPT_MN) (tbStrategyScaledAverted .TPT_MN)
          (tbStrategyScaledCost .TPT_MN_D) (tbStrategyScaledAverted .TPT_MN_D) := rfl

/-- All seven 2025 intervention costs are strictly positive. -/
theorem tbStrategyCost_pos (s : TBStrategy) : 0 < tbStrategyCost s := by
  cases s <;> simp only [tbStrategyCost_apply] <;> norm_num

/-- All seven 2025 averted case counts are strictly positive. -/
theorem tbStrategyAverted_pos (s : TBStrategy) : 0 < tbStrategyAverted s := by
  cases s <;> simp only [tbStrategyAverted_apply] <;> norm_num

/-- Every unscaled 2025 intervention point lies in the North-East (`NE`) quadrant. -/
theorem tbStrategy_in_ne_quadrant (s : TBStrategy) :
    ceaQuadrantOf (tbStrategyCost s) (tbStrategyAverted s) = .NE :=
  ceaQuadrantOf_pos (tbStrategyCost_pos s) (tbStrategyAverted_pos s)

/-- Every scaled 2025 intervention point remains in the North-East (`NE`) quadrant. -/
theorem tbStrategy_scaled_in_ne_quadrant (s : TBStrategy) :
    ceaQuadrantOf (tbStrategyScaledCost s) (tbStrategyScaledAverted s) = .NE := by
  simp only [tbStrategyScaledCost_apply, tbStrategyScaledAverted_apply,
    scaleCost_apply, scaleEffect_apply]
  have ha : 0 < tbCostScale := by rw [tbCostScale_apply]; norm_num
  have hb : 0 < tbAvertedScale := by rw [tbAvertedScale_apply]; norm_num
  rw [ceaQuadrantOf_scale ha hb]
  exact tbStrategy_in_ne_quadrant s

/-- Strict chain of averted cases across the ordered 2025 strategies:
`D < TPT < TPT_D < MN < MN_D < TPT_MN < TPT_MN_D`. -/
theorem tbStrategyAverted_chain :
    tbStrategyAverted .D < tbStrategyAverted .TPT ∧
      tbStrategyAverted .TPT < tbStrategyAverted .TPT_D ∧
      tbStrategyAverted .TPT_D < tbStrategyAverted .MN ∧
      tbStrategyAverted .MN < tbStrategyAverted .MN_D ∧
      tbStrategyAverted .MN_D < tbStrategyAverted .TPT_MN ∧
      tbStrategyAverted .TPT_MN < tbStrategyAverted .TPT_MN_D := by
  simp only [tbStrategyAverted_apply]
  norm_num

/-- Cases averted are strictly increasing with `tbStrategyRank`. -/
theorem tbStrategyAverted_strictMono {s₁ s₂ : TBStrategy}
    (h : tbStrategyRank s₁ < tbStrategyRank s₂) :
    tbStrategyAverted s₁ < tbStrategyAverted s₂ := by
  cases s₁ <;> cases s₂ <;> simp only [tbStrategyRank_apply] at h <;>
    try (exfalso; revert h; decide)
  all_goals (simp only [tbStrategyAverted_apply]; norm_num)

/-- `MN_D` achieves the minimum 2025 cost (`3692863828 / 100`) across all seven strategies. -/
theorem tbStrategyCost_mn_d_min (s : TBStrategy) :
    tbStrategyCost .MN_D ≤ tbStrategyCost s := by
  cases s <;> simp only [tbStrategyCost_apply] <;> norm_num

/-- `D` has the maximum 2025 cost across all seven strategies. -/
theorem tbStrategyCost_d_max (s : TBStrategy) :
    tbStrategyCost s ≤ tbStrategyCost .D := by
  cases s <;> simp only [tbStrategyCost_apply] <;> norm_num

/-- `D` achieves the minimum 2025 averted cases (`7705652 / 100`) across all seven
strategies. -/
theorem tbStrategyAverted_d_min (s : TBStrategy) :
    tbStrategyAverted .D ≤ tbStrategyAverted s := by
  cases s <;> simp only [tbStrategyAverted_apply] <;> norm_num

/-- `TPT_MN_D` achieves the maximum 2025 averted cases across all seven strategies. -/
theorem tbStrategyAverted_tpt_mn_d_max (s : TBStrategy) :
    tbStrategyAverted s ≤ tbStrategyAverted .TPT_MN_D := by
  cases s <;> simp only [tbStrategyAverted_apply] <;> norm_num

/-- Exact rational value of the unrounded scaled ICER of `D` relative to the origin. -/
theorem tbStrategyScaledICER_d_eq :
    tbStrategyScaledICER .D = 2202552757 / 1846431914 := by
  simp only [tbStrategyScaledICER_apply, icerOrigin_apply, tbStrategyScaledCost_apply,
    tbStrategyScaledAverted_apply, scaleCost_apply, scaleEffect_apply, tbCostScale_apply,
    tbAvertedScale_apply, tbStrategyCost_apply, tbStrategyAverted_apply]
  norm_num

/-- Exact rational value of the unrounded scaled ICER of `TPT_MN_D` vs. `TPT_MN`. -/
theorem tbStrategyScaledICER_tpt_mn_d_eq :
    tbStrategyScaledICER .TPT_MN_D = 173066624518748 / 151227389836385 := by
  simp only [tbStrategyScaledICER_apply, icer_apply, tbStrategyScaledCost_apply,
    tbStrategyScaledAverted_apply, scaleCost_apply, scaleEffect_apply, tbCostScale_apply,
    tbAvertedScale_apply, tbStrategyCost_apply, tbStrategyAverted_apply]
  norm_num

/-- The exact unrounded scaled ICER of `TPT_MN_D` vs. `TPT_MN` is strictly below `119 / 100`. -/
theorem tbStrategyScaledICER_tpt_mn_d_lt_cet :
    icer (tbStrategyScaledCost .TPT_MN) (tbStrategyScaledAverted .TPT_MN)
      (tbStrategyScaledCost .TPT_MN_D) (tbStrategyScaledAverted .TPT_MN_D) < 119 / 100 := by
  change tbStrategyScaledICER .TPT_MN_D < 119 / 100
  rw [tbStrategyScaledICER_tpt_mn_d_eq]
  norm_num

/-- The exact unrounded scaled ICER of `D` relative to the origin exceeds `119 / 100`. -/
theorem cet_lt_tbStrategyScaledICER_d :
    119 / 100 < icerOrigin (tbStrategyScaledCost .D) (tbStrategyScaledAverted .D) := by
  change 119 / 100 < tbStrategyScaledICER .D
  rw [tbStrategyScaledICER_d_eq]
  norm_num

/-- Every strategy other than `D` has unrounded scaled ICER `≤ 119 / 100`. -/
theorem tbStrategyScaledICER_le_cet_of_ne_d {s : TBStrategy} (hs : s ≠ .D) :
    tbStrategyScaledICER s ≤ 119 / 100 := by
  cases s
  · exact False.elim (hs rfl)
  all_goals
    simp only [tbStrategyScaledICER_apply, icer_apply, tbStrategyScaledCost_apply,
      tbStrategyScaledAverted_apply, scaleCost_apply, scaleEffect_apply, tbCostScale_apply,
      tbAvertedScale_apply, tbStrategyCost_apply, tbStrategyAverted_apply]
    norm_num

/-- Among all 2025 strategies with unrounded scaled ICER `≤ 119 / 100`, `TPT_MN_D` achieves the
maximum scaled ICER (instantiating the policy-maker recommendation rule). -/
theorem tbStrategyScaledICER_tpt_mn_d_maximizes (s : TBStrategy)
    (hs : tbStrategyScaledICER s ≤ 119 / 100) :
    tbStrategyScaledICER s ≤ tbStrategyScaledICER .TPT_MN_D := by
  cases s
  · exfalso
    have hD : 119 / 100 < tbStrategyScaledICER .D := cet_lt_tbStrategyScaledICER_d
    linarith
  all_goals
    simp only [tbStrategyScaledICER_apply, icer_apply, tbStrategyScaledCost_apply,
      tbStrategyScaledAverted_apply, scaleCost_apply, scaleEffect_apply, tbCostScale_apply,
      tbAvertedScale_apply, tbStrategyCost_apply, tbStrategyAverted_apply]
    norm_num

/-- Exact value of the ICER computed directly from the rounded 4-decimal entries `(1.0113, 1.2999)`
and `(1.0356, 1.3203)` reported in the scaled table: `81 / 68`. -/
theorem rounded_table_tpt_mn_d_icer_eq :
    icer (10113 / 10000) (12999 / 10000) (10356 / 10000) (13203 / 10000) = 81 / 68 := by
  rw [icer_apply]
  norm_num

/-- Using the printed rounded entries `(1.0113, 1.2999)` and `(1.0356, 1.3203)` yields `81 / 68`,
which is strictly greater than the threshold `119 / 100`. -/
theorem cet_lt_rounded_table_tpt_mn_d_icer :
    (119 : ℝ) / 100 < (81 : ℝ) / 68 ∧
      (119 : ℝ) / 100 <
        icer (10113 / 10000) (12999 / 10000) (10356 / 10000) (13203 / 10000) := by
  rw [rounded_table_tpt_mn_d_icer_eq]
  norm_num

/-- Exact unrounded scaled averted cases for `TPT_MN` is strictly below `1.2992`, explaining the
discrepancy with the printed entry `1.2999`. -/
theorem tbStrategyScaledAverted_tpt_mn_lt_printed :
    tbStrategyScaledAverted .TPT_MN < 12992 / 10000 := by
  simp only [tbStrategyScaledAverted_apply, scaleEffect_apply, tbAvertedScale_apply,
    tbStrategyAverted_apply]
  norm_num

attribute [nolint defsWithUnderscore]
  pseudoPrevalence annualIncidence acer air icer icerOrigin ceaQuadrantOf frontierSlope
  scaleCost scaleEffect tbStrategyCost tbStrategyAverted tbStrategyRank tbStrategySet
  tbCostScale tbAvertedScale tbStrategyScaledCost tbStrategyScaledAverted tbStrategyScaledICER

end Papers.arxiv_2405_16500

end
