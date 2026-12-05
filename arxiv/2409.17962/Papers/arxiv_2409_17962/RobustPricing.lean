module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Kleer, Johan S. H. van Leeuwaarden,
   Bas Verseveldt, "Distribution-free expectation operators for robust pricing and stocking with
   heavy-tailed demand", arXiv:2409.17962, https://arxiv.org/abs/2409.17962. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17962.ConditionalTailBounds

import Mathlib.Analysis.Convex.Between

/-!
# Robust Monopoly Pricing Application (Section 4.2)

Formalizes Section 4.2 of Kleer, van Leeuwaarden, and Verseveldt (`arXiv:2409.17962`), covering
distribution-free robust monopoly pricing under the competitive approximation ratio
`OPT(P) / REV(r, P)`:

- Monopoly revenue `revenue`, optimal hindsight revenue `optRevenue`, and competitive ratio
  `pricingRatio`.
- Proposition 4.1 (`prop:robustpricing`, repaired): exact two-point worst-case characterization
  `max ((v₂ - r) / (μ - r)) (v₂ / r)` for `0 < r < μ`, plus counterexample to the printed first
  term `(μ - r) / (v₂ - r)`.
- Giannakopoulos et al. (2023) Corollary: under mean-variance ambiguity (`p = 2`), the optimal
  robust price `r₁` is uniquely located at the intersection `1 / w₂ = v₂ / r` and lies strictly
  below the minimizer `r₂` of `v₂ / r`.
- Mean-MAD (`p = 1`) Optimal Pricing Theorem (repaired): closed-form optimal scaled price `ρ` and
  optimal ratio for `0 < δ < 2` with transition at `δ = 2 * (√5 - 2)`, plus counterexample to the
  spurious factor `4` in the first branch of the printed ratio.
- Conjecture 4.2 (`con:ratio`): formal `Prop` statement `RatioTransitionConjecture`, together with
  unconditional verification of the `p = 1` and `p = 2` boundary cases.

## Main declarations

- `Papers.arxiv_2409_17962.revenue`,
  `Papers.arxiv_2409_17962.optRevenue`,
  `Papers.arxiv_2409_17962.pricingRatio`
- `Papers.arxiv_2409_17962.pricingRatio_le_max`,
  `Papers.arxiv_2409_17962.sSup_pricingRatio_eq_max_twoPoint`,
  `Papers.arxiv_2409_17962.sSup_pricingRatio_eq_max_tail_cond`,
  `Papers.arxiv_2409_17962.sSup_pricingRatio_nonneg_support_eq`,
  `Papers.arxiv_2409_17962.prop_robustpricing_erratum_counterexample`
- `Papers.arxiv_2409_17962.existsUnique_variance_pricing_intersection`,
  `Papers.arxiv_2409_17962.isMinOn_variance_pricing_intersection`,
  `Papers.arxiv_2409_17962.variance_pricing_intersection_lt_right_minimizer`,
  `Papers.arxiv_2409_17962.variance_pricing_ratio_transition_at_p_two`
- `Papers.arxiv_2409_17962.mad_sSup_pricingRatio_eq`,
  `Papers.arxiv_2409_17962.mad_optimal_pricing_at_zero`,
  `Papers.arxiv_2409_17962.mad_optimal_pricing_of_le`,
  `Papers.arxiv_2409_17962.mad_optimal_pricing_of_ge`,
  `Papers.arxiv_2409_17962.not_bddAbove_pricingRatio_mad_of_ge`,
  `Papers.arxiv_2409_17962.mad_pricing_erratum_counterexample`
- `Papers.arxiv_2409_17962.RatioTransitionConjecture`,
  `Papers.arxiv_2409_17962.mad_pricing_ratio_transition_at_p_one`,
  `Papers.arxiv_2409_17962.mad_pricing_ratio_transition_at_p_one_conj`

## Source correspondence

- `Applications.tex`: Monopoly pricing (`L114-128`), Proposition `\ref{prop:robustpricing}`
  (`L132-183`), Giannakopoulos Corollary (`L195-197`), Mean-MAD Optimal Pricing Theorem
  (`L198-230`), and Conjecture `\ref{con:ratio}` (`L240-249`).

## Formalization Notes

1. `Applications.tex:139` (`prop:robustpricing`) prints `(μ - r) / (v₂ - r)` (which is `w₂ < 1`)
   for `1 / w₂ = (v₂ - r) / (μ - r)`, and `L133` omits the positivity assumption `0 < r`.
   Refuted in `prop_robustpricing_erratum_counterexample` and repaired in
   `sSup_pricingRatio_eq_max_twoPoint`.
2. `Applications.tex:209` prints `1 + 2δ / (4 √(δ² + 8δ) - 3δ)` for `0 ≤ δ ≤ 2(√5 - 2)`,
   introducing a spurious factor `4` before `√(δ² + 8δ)` (true formula for `0 < δ ≤ 2(√5 - 2)` is
   `1 + 2δ / (√(δ² + 8δ) - 3δ)`, and `1` at `δ = 0`); also `L223` prints `δ` for `d`. Refuted in
   `mad_pricing_erratum_counterexample` and repaired in `mad_optimal_pricing_of_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2409_17962

/-! ### Revenue definitions, bounds, and Proposition 4.1 (`prop:robustpricing`) -/

/-- Expected monopoly revenue `REV(r, P) = r * P(X ≥ r)` at posted price `r`. -/
def revenue (r : ℝ) (P : Measure ℝ) : ℝ :=
  r * P.real (Set.Ici r)

theorem revenue_def (r : ℝ) (P : Measure ℝ) :
    revenue r P = r * P.real (Set.Ici r) := by rfl

@[simp]
theorem revenue_apply (r : ℝ) (P : Measure ℝ) :
    revenue r P = r * P.real (Set.Ici r) := by rfl

/-- Optimal hindsight monopoly revenue `OPT(P) = sSup {REV(r', P) | r' : ℝ}`. -/
def optRevenue (P : Measure ℝ) : ℝ :=
  sSup {revenue r' P | r' : ℝ}

theorem optRevenue_def (P : Measure ℝ) :
    optRevenue P = sSup {revenue r' P | r' : ℝ} := by rfl

/-- Competitive monopoly pricing ratio `OPT(P) / REV(r, P)`. -/
def pricingRatio (r : ℝ) (P : Measure ℝ) : ℝ :=
  optRevenue P / revenue r P

theorem pricingRatio_def (r : ℝ) (P : Measure ℝ) :
    pricingRatio r P = optRevenue P / revenue r P := by rfl

@[simp]
theorem pricingRatio_apply (r : ℝ) (P : Measure ℝ) :
    pricingRatio r P = optRevenue P / revenue r P := by rfl

/-- Boundedness and nonnegativity of `{revenue r' P | r' : ℝ}` when `Integrable id P`. -/
theorem bddAbove_revenue {P : Measure ℝ} [IsFiniteMeasure P] (hid : Integrable id P) :
    BddAbove {revenue r' P | r' : ℝ} := by
  refine ⟨∫ x, |x| ∂P, ?_⟩
  rintro _ ⟨r', rfl⟩
  rw [revenue_apply]
  rcases le_or_gt r' 0 with hr' | hr'
  · exact (mul_nonpos_of_nonpos_of_nonneg hr' measureReal_nonneg).trans
      (integral_nonneg fun _ ↦ abs_nonneg _)
  · have hpt : ∀ x : ℝ, (Set.Ici r').indicator (fun _ ↦ r') x ≤ |x| := fun x ↦ by
      by_cases hx : r' ≤ x
      · rw [Set.indicator_of_mem hx]
        exact hx.trans (le_abs_self x)
      · rw [Set.indicator_of_notMem hx]
        exact abs_nonneg x
    calc r' * P.real (Set.Ici r')
        = ∫ x, (Set.Ici r').indicator (fun _ ↦ r') x ∂P := by
            rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]
      _ ≤ ∫ x, |x| ∂P := integral_mono ((integrable_const r').indicator measurableSet_Ici)
            hid.abs hpt

/-- Explicit `OPT` for a two-point law `twoPointLaw μ v₁ v₂` with `0 ≤ v₁ ≤ μ ≤ v₂`, `v₁ < v₂`. -/
theorem optRevenue_twoPointLaw {μ v₁ v₂ : ℝ} (hv₀ : 0 ≤ v₁) (hv₁ : v₁ ≤ μ) (hv₂ : μ ≤ v₂)
    (h₁₂ : v₁ < v₂) :
    optRevenue (twoPointLaw μ v₁ v₂) = max v₁ (twoPointWeight₂ μ v₁ v₂ * v₂) := by
  set P := twoPointLaw μ v₁ v₂
  have : IsProbabilityMeasure P := instIsProbabilityMeasureTwoPointLaw μ v₁ v₂
  have hw₂_nn : 0 ≤ twoPointWeight₂ μ v₁ v₂ := twoPointWeight₂_nonneg hv₁ h₁₂
  have hw₂_le : twoPointWeight₂ μ v₁ v₂ ≤ 1 := by
    rw [← one_sub_twoPointWeight₁ h₁₂.ne]
    linarith [twoPointWeight₁_nonneg hv₂ h₁₂]
  have hP_v₁ : P.real (Set.Ici v₁) = 1 := by
    dsimp only [P]
    rw [twoPointLaw_def, bernoulliMeasure_real_apply_of_mem_of_mem _ measurableSet_Ici
      le_rfl h₁₂.le]
  have hP_v₂ : P.real (Set.Ici v₂) = twoPointWeight₂ μ v₁ v₂ :=
    twoPointLaw_real_Ici hv₁ hv₂ h₁₂ h₁₂ le_rfl
  have hup : ∀ y ∈ {revenue r' P | r' : ℝ}, y ≤ max v₁ (twoPointWeight₂ μ v₁ v₂ * v₂) := by
    rintro _ ⟨r', rfl⟩
    rw [revenue_apply]
    rcases le_or_gt r' v₁ with hr₁ | hr₁
    · rcases le_or_gt r' 0 with hr₀ | hr₀
      · exact (mul_nonpos_of_nonpos_of_nonneg hr₀ measureReal_nonneg).trans
          (le_trans hv₀ (le_max_left _ _))
      · exact ((mul_le_mul_of_nonneg_left
          (measureReal_mono (Set.subset_univ _) (measure_ne_top P Set.univ)) hr₀.le).trans_eq
          (by rw [probReal_univ, mul_one])).trans (hr₁.trans (le_max_left _ _))
    · rcases le_or_gt r' v₂ with hr₂ | hr₂
      · rw [twoPointLaw_real_Ici hv₁ hv₂ h₁₂ hr₁ hr₂]
        exact (mul_le_mul_of_nonneg_right hr₂ hw₂_nn).trans
          (by rw [mul_comm]; exact le_max_right _ _)
      · have h0 : P.real (Set.Ici r') = 0 := by
          dsimp only [P]
          rw [twoPointLaw_def, bernoulliMeasure_real_apply_of_notMem_of_notMem _ measurableSet_Ici
            (not_le.mpr hr₁) (not_le.mpr hr₂)]
        rw [h0, mul_zero]
        exact le_trans hv₀ (le_max_left _ _)
  have hbdd := bddAbove_revenue (P := P) (integrable_twoPointLaw μ v₁ v₂ id)
  refine le_antisymm (csSup_le ⟨0, 0, by simp⟩ hup) (max_le ?_ ?_)
  · exact le_csSup hbdd ⟨v₁, by rw [revenue_apply, hP_v₁, mul_one]⟩
  · exact le_csSup hbdd ⟨v₂, by rw [revenue_apply, hP_v₂, mul_comm]⟩

/-- Pointwise upper bound on `OPT(P) / REV(r, P)` for `0 < r < μ`. -/
theorem pricingRatio_le_max {μ r : ℝ} (hr : 0 < r) (hrμ : r < μ) {P : Measure ℝ}
    [IsProbabilityMeasure P] (hid : Integrable id P) (hmean : (∫ x, x ∂P) = μ) :
    pricingRatio r P ≤ max (1 / P.real (Set.Ici r)) ((∫ x, x ∂P[|Set.Ici r]) / r) := by
  obtain ⟨hw_pos, hPne⟩ := pos_probReal_Ici_of_lt_mean hid hmean hrμ
  have hrev_pos : 0 < revenue r P := mul_pos hr hw_pos
  set M := max (1 / P.real (Set.Ici r)) ((∫ x, x ∂P[|Set.Ici r]) / r)
  have h_le : ∀ r' : ℝ, revenue r' P ≤ revenue r P * M := fun r' ↦ by
    rw [revenue_apply]
    rcases le_or_gt r' r with hle | hgt
    · have h1 : r' * P.real (Set.Ici r') ≤ r := by
        rcases le_or_gt r' 0 with hr₀ | hr₀
        · exact (mul_nonpos_of_nonpos_of_nonneg hr₀ measureReal_nonneg).trans hr.le
        · exact (mul_le_mul_of_nonneg_left
            ((measureReal_mono (Set.subset_univ _) (measure_ne_top P Set.univ)).trans_eq
              probReal_univ) hr₀.le).trans (by linarith)
      have h2 : r = revenue r P * (1 / P.real (Set.Ici r)) := by
        rw [revenue_apply]; field_simp [hw_pos.ne']
      exact h1.trans (calc r = revenue r P * (1 / P.real (Set.Ici r)) := h2
        _ ≤ revenue r P * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hrev_pos.le)
    · have hpt : ∀ x : ℝ,
          (Set.Ici r').indicator (fun _ ↦ r') x ≤ (Set.Ici r).indicator (fun y ↦ y) x :=
        fun x ↦ by
          by_cases hx' : r' ≤ x
          · rw [Set.indicator_of_mem hx', Set.indicator_of_mem (hgt.le.trans hx')]; exact hx'
          · rw [Set.indicator_of_notMem hx']
            by_cases hx : r ≤ x
            · rw [Set.indicator_of_mem hx]; exact hr.le.trans hx
            · rw [Set.indicator_of_notMem hx]
      have hint₁ : Integrable ((Set.Ici r').indicator (fun _ ↦ r')) P :=
        (integrable_const r').indicator measurableSet_Ici
      have hint₂ : Integrable ((Set.Ici r).indicator (fun y : ℝ ↦ y)) P :=
        (hid : Integrable (fun y : ℝ ↦ y) P).indicator measurableSet_Ici
      have h1 : r' * P.real (Set.Ici r') ≤ P.real (Set.Ici r) * ∫ x, x ∂P[|Set.Ici r] := by
        calc r' * P.real (Set.Ici r')
            = ∫ x, (Set.Ici r').indicator (fun _ ↦ r') x ∂P := by
                rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]
          _ ≤ ∫ x, (Set.Ici r).indicator (fun y ↦ y) x ∂P := integral_mono hint₁ hint₂ hpt
          _ = P.real (Set.Ici r) * ∫ x, x ∂P[|Set.Ici r] := by
                rw [integral_indicator measurableSet_Ici, ProbabilityTheory.cond,
                  integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def,
                  ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
      have h2 : P.real (Set.Ici r) * ∫ x, x ∂P[|Set.Ici r] =
          revenue r P * ((∫ x, x ∂P[|Set.Ici r]) / r) := by
        rw [revenue_apply]; field_simp [hr.ne']
      exact h1.trans ((le_of_eq h2).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hrev_pos.le))
  rw [pricingRatio_apply, optRevenue_def, div_le_iff₀ hrev_pos]
  exact csSup_le ⟨0, 0, by simp⟩ fun y ⟨r', hr'⟩ ↦ hr' ▸ (h_le r').trans_eq (mul_comm _ _)

private lemma max_div_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  simp only [div_eq_mul_inv]
  exact max_mul_of_nonneg a b (inv_nonneg.mpr hc)

/-- **Proposition 4.1 (`prop:robustpricing`, general convex dispersion, repaired)**:
for `0 < r < μ`, `IsAssPhi μ φ`, and `φ μ < s`, setting `v₂ := twoPointRight μ s φ r`, the
worst-case pricing ratio equals `max ((v₂ - r) / (μ - r)) (v₂ / r)`. -/
theorem sSup_pricingRatio_eq_max_twoPoint {μ s r : ℝ} {φ : ℝ → ℝ}
    (hr : 0 < r) (hrμ : r < μ) (hφ : IsAssPhi μ φ) (hs : φ μ < s) :
    sSup {pricingRatio r P | P ∈ meanDispersionAmbiguity μ s φ} =
      max ((twoPointRight μ s φ r - r) / (μ - r)) (twoPointRight μ s φ r / r) := by
  set v₂ := twoPointRight μ s φ r
  have hv₂_gt : μ < v₂ := twoPointRight_gt_mu hφ hs hrμ
  set M := max ((v₂ - r) / (μ - r)) (v₂ / r)
  have hup : ∀ y ∈ {pricingRatio r P | P ∈ meanDispersionAmbiguity μ s φ}, y ≤ M := by
    rintro _ ⟨P, hP, rfl⟩
    have hP' := mem_meanDispersionAmbiguity_iff.mp hP
    have := hP'.1
    refine (pricingRatio_le_max hr hrμ hP'.2.1 hP'.2.2.1).trans (max_le ?_ ?_)
    · have htail := probReal_Ici_ge hrμ hφ hs hP
      have hpos : 0 < (μ - r) / (v₂ - r) :=
        div_pos (sub_pos.mpr hrμ) (sub_pos.mpr (hrμ.trans hv₂_gt))
      calc 1 / P.real (Set.Ici r) ≤ 1 / ((μ - r) / (v₂ - r)) := one_div_le_one_div_of_le hpos htail
        _ = (v₂ - r) / (μ - r) := one_div_div _ _
        _ ≤ M := le_max_left _ _
    · have hcond := integral_cond_Ici_le hrμ hφ hs (concaveOn_id convex_univ) monotone_id hP
      exact (div_le_div_of_nonneg_right hcond hr.le).trans (le_max_right _ _)
  have hlim_ratio : Tendsto (fun v₁ ↦ pricingRatio r (twoPointLaw μ v₁ (twoPointRight μ s φ v₁)))
      (𝓝[<] r) (𝓝 M) := by
    have hcont_v2 := (twoPointRight_continuousOn hφ hs).continuousAt (isOpen_Iio.mem_nhds hrμ)
    have h_w2 : Tendsto (fun v₁ ↦ twoPointWeight₂ μ v₁ (twoPointRight μ s φ v₁)) (𝓝[<] r)
        (𝓝 ((μ - r) / (v₂ - r))) := by
      have hden : v₂ - r ≠ 0 := (sub_pos.mpr (hrμ.trans hv₂_gt)).ne'
      have hc : ContinuousAt (fun v₁ ↦ (μ - v₁) / (twoPointRight μ s φ v₁ - v₁)) r :=
        (continuousAt_const.sub continuousAt_id).div (hcont_v2.sub continuousAt_id) hden
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr fun _ ↦
        (twoPointWeight₂_apply _ _ _).symm
    have hw2_pos : 0 < (μ - r) / (v₂ - r) :=
      div_pos (sub_pos.mpr hrμ) (sub_pos.mpr (hrμ.trans hv₂_gt))
    have h_term1 : Tendsto (fun v₁ ↦
        v₁ / (r * twoPointWeight₂ μ v₁ (twoPointRight μ s φ v₁))) (𝓝[<] r)
        (𝓝 ((v₂ - r) / (μ - r))) := by
      have hlim := ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).div
        (h_w2.const_mul r) (mul_pos hr hw2_pos).ne')
      dsimp only [id_eq] at hlim
      rwa [show r / (r * ((μ - r) / (v₂ - r))) = (v₂ - r) / (μ - r) by
        field_simp [hr.ne', (sub_pos.mpr hrμ).ne']] at hlim
    have h_term2 : Tendsto (fun v₁ ↦ twoPointRight μ s φ v₁ / r) (𝓝[<] r) (𝓝 (v₂ / r)) :=
      (hcont_v2.div_const r).tendsto.mono_left nhdsWithin_le_nhds
    refine (h_term1.max h_term2).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr, self_mem_nhdsWithin] with v₁ hv₁_pos (hv₁_r : v₁ < r)
    have hv₁_mu : v₁ < μ := hv₁_r.trans hrμ
    have hv₂_v₁ : μ < twoPointRight μ s φ v₁ := twoPointRight_gt_mu hφ hs hv₁_mu
    have h₁₂ : v₁ < twoPointRight μ s φ v₁ := hv₁_mu.trans hv₂_v₁
    rw [pricingRatio_apply, optRevenue_twoPointLaw hv₁_pos.1.le hv₁_mu.le hv₂_v₁.le h₁₂,
      revenue_apply, twoPointLaw_real_Ici hv₁_mu.le hv₂_v₁.le h₁₂ hv₁_r (hrμ.trans hv₂_v₁).le,
      max_div_of_nonneg (mul_pos hr (twoPointWeight₂_pos hv₁_mu h₁₂)).le]
    congr 1
    rw [mul_comm r, mul_div_mul_left _ _ (twoPointWeight₂_pos hv₁_mu h₁₂).ne']
  have hne : {pricingRatio r P | P ∈ meanDispersionAmbiguity μ s φ}.Nonempty :=
    ⟨_, twoPointLaw μ (r - 1) (twoPointRight μ s φ (r - 1)),
      twoPointLaw_twoPointRight_mem hφ hs (by linarith), rfl⟩
  refine le_antisymm (csSup_le hne hup) (le_of_tendsto hlim_ratio ?_)
  filter_upwards [self_mem_nhdsWithin] with v₁ (hv₁ : v₁ < r)
  exact le_csSup ⟨M, hup⟩ ⟨_, twoPointLaw_twoPointRight_mem hφ hs (hv₁.trans hrμ), rfl⟩

/-- **Proposition 4.1 (`prop:robustpricing`, first equality `Applications.tex:135`)**:
`sSup {OPT(P) / REV(r, P)}` equals the maximum of the reciprocal minimum tail probability
`1 / sInf {P(X ≥ r)}` and the normalized maximum conditional expectation `sSup E[X | X ≥ r] / r`. -/
theorem sSup_pricingRatio_eq_max_tail_cond {μ s r : ℝ} {φ : ℝ → ℝ}
    (hr : 0 < r) (hrμ : r < μ) (hφ : IsAssPhi μ φ) (hs : φ μ < s) :
    sSup {pricingRatio r P | P ∈ meanDispersionAmbiguity μ s φ} =
      max (1 / sInf {P.real (Set.Ici r) | P ∈ meanDispersionAmbiguity μ s φ})
        (sSup {∫ x, x ∂P[|Set.Ici r] | P ∈ meanDispersionAmbiguity μ s φ} / r) := by
  rw [sSup_pricingRatio_eq_max_twoPoint hr hrμ hφ hs,
    sInf_probReal_Ici_eq hrμ hφ hs,
    sSup_integral_cond_Ici_eq (ψ := fun x : ℝ ↦ x) hrμ hφ hs
      (concaveOn_id convex_univ) monotone_id,
    one_div_div]

/-- Nonnegative-support invariance (`Applications.tex:129`, `Introduction.tex:113`): for
`0 < r < μ`, restricting `meanDispersionAmbiguity μ s φ` to measures supported on `[0, ∞)`
leaves the worst-case pricing ratio unchanged. -/
theorem sSup_pricingRatio_nonneg_support_eq {μ s r : ℝ} {φ : ℝ → ℝ}
    (hr : 0 < r) (hrμ : r < μ) (hφ : IsAssPhi μ φ) (hs : φ μ < s) :
    sSup {pricingRatio r P |
        P ∈ meanDispersionAmbiguity μ s φ ∩ {P : Measure ℝ | P (Set.Iio 0) = 0}} =
      max ((twoPointRight μ s φ r - r) / (μ - r)) (twoPointRight μ s φ r / r) := by
  set A₀ : Set (Measure ℝ) := meanDispersionAmbiguity μ s φ ∩ {P : Measure ℝ | P (Set.Iio 0) = 0}
  have htwo_mem : ∀ v₁ ∈ Set.Ioo 0 r,
      twoPointLaw μ v₁ (twoPointRight μ s φ v₁) ∈ A₀ := by
    intro v₁ hv₁
    have hv₁_mu : v₁ < μ := hv₁.2.trans hrμ
    have hv₂_gt : μ < twoPointRight μ s φ v₁ := twoPointRight_gt_mu hφ hs hv₁_mu
    refine ⟨twoPointLaw_twoPointRight_mem hφ hs hv₁_mu, ?_⟩
    have hv₁_n : v₁ ∉ Set.Iio (0 : ℝ) := by simp [hv₁.1.le]
    have hv₂_n : twoPointRight μ s φ v₁ ∉ Set.Iio (0 : ℝ) := by
      simp [(hr.trans (hrμ.trans hv₂_gt)).le]
    rw [twoPointLaw_def]
    have hreal : (bernoulliMeasure v₁ (twoPointRight μ s φ v₁)
        (twoPointUnitWeight μ v₁ (twoPointRight μ s φ v₁))).real (Set.Iio 0) = 0 := by
      rw [bernoulliMeasure_real_apply_of_notMem_of_notMem _ measurableSet_Iio hv₁_n hv₂_n]
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top _ _)
  have hne : {pricingRatio r P | P ∈ A₀}.Nonempty :=
    ⟨_, twoPointLaw μ (r / 2) (twoPointRight μ s φ (r / 2)),
      htwo_mem (r / 2) ⟨by linarith, by linarith⟩, rfl⟩
  have hsub_le : sSup {pricingRatio r P | P ∈ A₀} ≤
      sSup {pricingRatio r P | P ∈ meanDispersionAmbiguity μ s φ} := by
    refine csSup_le hne ?_
    rintro _ ⟨P, hP, rfl⟩
    refine le_csSup ?_ ⟨P, hP.1, rfl⟩
    have hv₂_gt : μ < twoPointRight μ s φ r := twoPointRight_gt_mu hφ hs hrμ
    refine ⟨max ((twoPointRight μ s φ r - r) / (μ - r)) (twoPointRight μ s φ r / r), ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have hQ' := mem_meanDispersionAmbiguity_iff.mp hQ
    have := hQ'.1
    refine (pricingRatio_le_max hr hrμ hQ'.2.1 hQ'.2.2.1).trans (max_le ?_ ?_)
    · have htail := probReal_Ici_ge hrμ hφ hs hQ
      have hpos : 0 < (μ - r) / (twoPointRight μ s φ r - r) :=
        div_pos (sub_pos.mpr hrμ) (sub_pos.mpr (hrμ.trans hv₂_gt))
      calc 1 / Q.real (Set.Ici r)
          ≤ 1 / ((μ - r) / (twoPointRight μ s φ r - r)) := one_div_le_one_div_of_le hpos htail
        _ = (twoPointRight μ s φ r - r) / (μ - r) := one_div_div _ _
        _ ≤ _ := le_max_left _ _
    · exact (div_le_div_of_nonneg_right
        (integral_cond_Ici_le hrμ hφ hs (concaveOn_id convex_univ) monotone_id hQ) hr.le).trans
        (le_max_right _ _)
  rw [← sSup_pricingRatio_eq_max_twoPoint hr hrμ hφ hs]
  refine le_antisymm hsub_le ?_
  set v₂ := twoPointRight μ s φ r
  have hv₂_gt : μ < v₂ := twoPointRight_gt_mu hφ hs hrμ
  set M := max ((v₂ - r) / (μ - r)) (v₂ / r)
  have hcont_v2 := (twoPointRight_continuousOn hφ hs).continuousAt (isOpen_Iio.mem_nhds hrμ)
  have h_w2 : Tendsto (fun v₁ ↦ twoPointWeight₂ μ v₁ (twoPointRight μ s φ v₁)) (𝓝[<] r)
      (𝓝 ((μ - r) / (v₂ - r))) := by
    have hden : v₂ - r ≠ 0 := (sub_pos.mpr (hrμ.trans hv₂_gt)).ne'
    have hc : ContinuousAt (fun v₁ ↦ (μ - v₁) / (twoPointRight μ s φ v₁ - v₁)) r :=
      (continuousAt_const.sub continuousAt_id).div (hcont_v2.sub continuousAt_id) hden
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr fun _ ↦ (twoPointWeight₂_apply _ _ _).symm
  have hw2_pos : 0 < (μ - r) / (v₂ - r) :=
    div_pos (sub_pos.mpr hrμ) (sub_pos.mpr (hrμ.trans hv₂_gt))
  have h_term1 : Tendsto (fun v₁ ↦
      v₁ / (r * twoPointWeight₂ μ v₁ (twoPointRight μ s φ v₁))) (𝓝[<] r)
      (𝓝 ((v₂ - r) / (μ - r))) := by
    have hlim := ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).div
      (h_w2.const_mul r) (mul_pos hr hw2_pos).ne')
    dsimp only [id_eq] at hlim
    rwa [show r / (r * ((μ - r) / (v₂ - r))) = (v₂ - r) / (μ - r) by
      field_simp [hr.ne', (sub_pos.mpr hrμ).ne']] at hlim
  have h_term2 : Tendsto (fun v₁ ↦ twoPointRight μ s φ v₁ / r) (𝓝[<] r) (𝓝 (v₂ / r)) :=
    (hcont_v2.div_const r).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_ratio : Tendsto (fun v₁ ↦ pricingRatio r (twoPointLaw μ v₁ (twoPointRight μ s φ v₁)))
      (𝓝[<] r) (𝓝 M) := by
    refine (h_term1.max h_term2).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr, self_mem_nhdsWithin] with v₁ hv₁_pos (hv₁_r : v₁ < r)
    have hv₁_mu : v₁ < μ := hv₁_r.trans hrμ
    have hv₂_v₁ : μ < twoPointRight μ s φ v₁ := twoPointRight_gt_mu hφ hs hv₁_mu
    have h₁₂ : v₁ < twoPointRight μ s φ v₁ := hv₁_mu.trans hv₂_v₁
    rw [pricingRatio_apply, optRevenue_twoPointLaw hv₁_pos.1.le hv₁_mu.le hv₂_v₁.le h₁₂,
      revenue_apply, twoPointLaw_real_Ici hv₁_mu.le hv₂_v₁.le h₁₂ hv₁_r (hrμ.trans hv₂_v₁).le,
      max_div_of_nonneg (mul_pos hr (twoPointWeight₂_pos hv₁_mu h₁₂)).le]
    congr 1
    rw [mul_comm r, mul_div_mul_left _ _ (twoPointWeight₂_pos hv₁_mu h₁₂).ne']
  rw [sSup_pricingRatio_eq_max_twoPoint hr hrμ hφ hs]
  refine le_of_tendsto hlim_ratio ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with v₁ hv₁
  refine le_csSup ?_ ⟨_, htwo_mem v₁ hv₁, rfl⟩
  refine ⟨M, fun y hy ↦ ?_⟩
  rcases hy with ⟨P, hP, rfl⟩
  have hP' := mem_meanDispersionAmbiguity_iff.mp hP.1
  have := hP'.1
  refine (pricingRatio_le_max hr hrμ hP'.2.1 hP'.2.2.1).trans (max_le ?_ ?_)
  · have htail := probReal_Ici_ge hrμ hφ hs hP.1
    calc 1 / P.real (Set.Ici r) ≤ 1 / ((μ - r) / (v₂ - r)) :=
          one_div_le_one_div_of_le hw2_pos htail
      _ = (v₂ - r) / (μ - r) := one_div_div _ _
      _ ≤ M := le_max_left _ _
  · exact (div_le_div_of_nonneg_right
      (integral_cond_Ici_le hrμ hφ hs (concaveOn_id convex_univ) monotone_id hP.1) hr.le).trans
      (le_max_right _ _)

/-- **Erratum #2 counterexample (`Applications.tex:139`)**: for `μ = 1, s = 1/100, φ x = (x-1)^2,
r = 9/10`, `twoPointRight = 11/10`, the true worst-case ratio is `2`, whereas the printed
`max ((μ - r)/(v₂ - r)) (v₂/r)` equals `11/9`. -/
theorem prop_robustpricing_erratum_counterexample :
    let v₂ := twoPointRight 1 (1 / 100) (fun x : ℝ ↦ (x - 1) ^ 2) (9 / 10)
    v₂ = 11 / 10 ∧
      sSup {pricingRatio (9 / 10) P |
        P ∈ meanDispersionAmbiguity 1 (1 / 100) (fun x : ℝ ↦ (x - 1) ^ 2)} = 2 ∧
      max ((1 - 9 / 10 : ℝ) / (v₂ - 9 / 10)) (v₂ / (9 / 10)) = 11 / 9 ∧
      sSup {pricingRatio (9 / 10) P |
        P ∈ meanDispersionAmbiguity 1 (1 / 100) (fun x : ℝ ↦ (x - 1) ^ 2)} ≠
        max ((1 - 9 / 10 : ℝ) / (v₂ - 9 / 10)) (v₂ / (9 / 10)) := by
  have hφ : IsAssPhi 1 (fun x : ℝ ↦ (x - 1) ^ 2) := by
    have heq : (fun x : ℝ ↦ (x - 1) ^ 2) = fun x : ℝ ↦ |x - 1| ^ (2 : ℝ) := by
      ext x; rw [← sq_abs (x - 1), ← Real.rpow_natCast]; norm_num
    exact heq ▸ isAssPhi_rpow_sub 1 one_lt_two
  have hv₂ : twoPointRight 1 (1 / 100) (fun x : ℝ ↦ (x - 1) ^ 2) (9 / 10) = 11 / 10 := by
    refine twoPointRight_eq_of_eq hφ (by norm_num) (by norm_num) (by norm_num) ?_
    rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply]
    norm_num
  have hsup := sSup_pricingRatio_eq_max_twoPoint (μ := 1) (s := 1 / 100) (r := 9 / 10)
    (φ := fun x : ℝ ↦ (x - 1) ^ 2) (by norm_num) (by norm_num) hφ (by norm_num)
  dsimp only
  rw [hv₂] at hsup ⊢
  refine ⟨rfl, ?_, by norm_num, ?_⟩
  · rw [hsup]; norm_num
  · rw [hsup]; norm_num

/-! ### Giannakopoulos et al. Corollary (`p = 2` mean-variance pricing) -/

/-- Worst-case mean-variance (`p = 2`) pricing ratio as a function of `r ∈ (0, μ)`. -/
theorem variance_sSup_pricingRatio_eq {μ σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (hrμ : r < μ) :
    sSup {pricingRatio r P | P ∈ varianceAmbiguity μ σ} =
      max (1 + σ ^ 2 / (μ - r) ^ 2) ((μ + σ ^ 2 / (μ - r)) / r) := by
  have hφ : IsAssPhi μ (fun x : ℝ ↦ (x - μ) ^ 2) := by
    have heq : (fun x : ℝ ↦ (x - μ) ^ 2) = fun x : ℝ ↦ |x - μ| ^ (2 : ℝ) := by
      ext x; rw [← sq_abs (x - μ), ← Real.rpow_natCast]; norm_num
    exact heq ▸ isAssPhi_rpow_sub μ one_lt_two
  have hv₂ : twoPointRight μ (σ ^ 2) (fun x : ℝ ↦ (x - μ) ^ 2) r = μ + σ ^ 2 / (μ - r) := by
    refine twoPointRight_eq_of_eq hφ (by simpa using sq_pos_of_pos hσ) hrμ
      (by linarith [div_pos (sq_pos_of_pos hσ) (sub_pos.mpr hrμ)]) ?_
    set v₂ := μ + σ ^ 2 / (μ - r)
    have h1 : μ - r ≠ 0 := (sub_pos.mpr hrμ).ne'
    have hv₂_sub_μ : v₂ - μ = σ ^ 2 / (μ - r) := by dsimp [v₂]; ring
    have hv₂_sub_r : v₂ - r = ((μ - r) ^ 2 + σ ^ 2) / (μ - r) := by
      dsimp [v₂]; field_simp [h1]; ring
    have hden : (μ - r) ^ 2 + σ ^ 2 ≠ 0 := by positivity
    rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply,
      hv₂_sub_μ, hv₂_sub_r]
    field_simp [h1, hden]; ring
  rw [varianceAmbiguity_def, sSup_pricingRatio_eq_max_twoPoint hr hrμ hφ
    (by simpa using sq_pos_of_pos hσ), hv₂]
  congr 1
  field_simp [(sub_pos.mpr hrμ).ne']; ring

/-- Existence and uniqueness of the mean-variance intersection price `r₁ ∈ (μ / 2, μ)`. -/
theorem existsUnique_variance_pricing_intersection {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    ∃! r₁ : ℝ, 0 < r₁ ∧ r₁ < μ ∧
      1 + σ ^ 2 / (μ - r₁) ^ 2 = (μ + σ ^ 2 / (μ - r₁)) / r₁ := by
  let h : ℝ → ℝ := fun r ↦ σ ^ 2 * (2 * r - μ) - (μ - r) ^ 3
  have heq_iff : ∀ r, 0 < r → r < μ →
      (1 + σ ^ 2 / (μ - r) ^ 2 = (μ + σ ^ 2 / (μ - r)) / r ↔ h r = 0) := fun r hr hrμ ↦ by
    have hr0 : r ≠ 0 := hr.ne'
    have hμr : μ - r ≠ 0 := (sub_pos.mpr hrμ).ne'
    rw [← sub_eq_zero]
    have halg : 1 + σ ^ 2 / (μ - r) ^ 2 - (μ + σ ^ 2 / (μ - r)) / r =
        h r / (r * (μ - r) ^ 2) := by
      dsimp [h]; field_simp [hr0, hμr]; ring
    rw [halg, div_eq_zero_iff]
    exact ⟨fun hor ↦ hor.resolve_right (mul_ne_zero hr0 (pow_ne_zero 2 hμr)), fun hh ↦ Or.inl hh⟩
  have hcont : Continuous h := by fun_prop
  have hstrict : StrictMono h := fun a b hab ↦ by
    dsimp [h]
    have h1 : σ ^ 2 * (2 * a - μ) < σ ^ 2 * (2 * b - μ) :=
      mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hσ)
    have h2 : (μ - b) ^ 3 < (μ - a) ^ 3 :=
      (Odd.strictMono_pow (by decide : Odd 3)) (by linarith)
    linarith
  have hm0 : h (μ / 2) < 0 := by
    dsimp [h]; rw [show 2 * (μ / 2) - μ = 0 by ring, mul_zero, zero_sub, neg_lt_zero]
    exact pow_pos (by linarith) 3
  have hmu : 0 < h μ := by
    dsimp [h]; rw [sub_self, zero_pow (by norm_num), sub_zero]
    exact mul_pos (sq_pos_of_pos hσ) (by linarith)
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc (by linarith : μ / 2 ≤ μ)
    hcont.continuousOn ⟨hm0.le, hmu.le⟩
  have hr₁_gt : μ / 2 < r₁ := by
    rcases eq_or_lt_of_le hr₁_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hr₁_lt : r₁ < μ := by
    rcases eq_or_lt_of_le hr₁_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨r₁, ⟨by linarith, hr₁_lt, (heq_iff r₁ (by linarith) hr₁_lt).mpr hr₁_eq⟩, ?_⟩
  rintro r' ⟨hr', hr'μ, hr'_eq⟩
  have hr'_zero : h r' = 0 := (heq_iff r' hr' hr'μ).mp hr'_eq
  rcases lt_trichotomy r' r₁ with hlt | rfl | hgt
  · linarith [hstrict hlt]
  · rfl
  · linarith [hstrict hgt]

/-- **Giannakopoulos et al. Corollary (`Applications.tex:195-197`)**: the unique intersection
point `r₁` globally and uniquely minimizes `sSup {pricingRatio r P | P ∈ varianceAmbiguity μ σ}`
on `Set.Ioo 0 μ`, and lies strictly below every minimizer of `v₂(r) / r` on `Set.Ioo 0 μ`. -/
theorem isMinOn_variance_pricing_intersection {μ σ r₁ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < μ)
    (hint : 1 + σ ^ 2 / (μ - r₁) ^ 2 = (μ + σ ^ 2 / (μ - r₁)) / r₁) :
    IsMinOn (fun r ↦ sSup {pricingRatio r P | P ∈ varianceAmbiguity μ σ}) (Set.Ioo 0 μ) r₁ ∧
      (∀ r ∈ Set.Ioo 0 μ, r ≠ r₁ →
        sSup {pricingRatio r₁ P | P ∈ varianceAmbiguity μ σ} <
          sSup {pricingRatio r P | P ∈ varianceAmbiguity μ σ}) := by
  have hσ2 : σ ^ 2 * (2 * r₁ - μ) = (μ - r₁) ^ 3 := by
    have hdiff : 1 + σ ^ 2 / (μ - r₁) ^ 2 - (μ + σ ^ 2 / (μ - r₁)) / r₁ = 0 := sub_eq_zero.mpr hint
    have hr0 : r₁ ≠ 0 := hr₁_pos.ne'
    have hμr : μ - r₁ ≠ 0 := (sub_pos.mpr hr₁_lt).ne'
    field_simp [hr0, hμr] at hdiff
    linarith
  have hr₁_half : μ / 2 < r₁ := by
    by_contra hle; push Not at hle
    have hleft : σ ^ 2 * (2 * r₁ - μ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg σ) (by linarith)
    linarith [pow_pos (sub_pos.mpr hr₁_lt) 3]
  have hdiff_v2 : ∀ r ∈ Set.Ioo 0 μ, r < r₁ →
      (μ + σ ^ 2 / (μ - r₁)) / r₁ < (μ + σ ^ 2 / (μ - r)) / r := fun r hr hrr₁ ↦ by
    set a := μ - r
    set a₁ := μ - r₁
    have ha₁_pos : 0 < a₁ := sub_pos.mpr hr₁_lt
    have ha_gt : a₁ < a := by dsimp [a, a₁]; linarith
    have hnum_pos : 0 < μ * a * a₁ + σ ^ 2 * (a - r₁) := by
      have hlin : (μ * a₁ + σ ^ 2) * (a - a₁) > 0 :=
        mul_pos (by positivity) (sub_pos.mpr ha_gt)
      have heq_at_a1 : μ * a₁ * a₁ + σ ^ 2 * (a₁ - r₁) = r₁ * a₁ ^ 2 := by
        have : a₁ - r₁ = -(2 * r₁ - μ) := by dsimp [a₁]; ring
        rw [this, mul_neg, hσ2]
        dsimp [a₁]; ring
      have heq_diff : μ * a * a₁ + σ ^ 2 * (a - r₁) - (μ * a₁ * a₁ + σ ^ 2 * (a₁ - r₁)) =
          (μ * a₁ + σ ^ 2) * (a - a₁) := by ring
      linarith [mul_pos hr₁_pos (sq_pos_of_pos ha₁_pos)]
    have halg : (μ + σ ^ 2 / (μ - r)) / r - (μ + σ ^ 2 / (μ - r₁)) / r₁ =
        (r₁ - r) * (μ * a * a₁ + σ ^ 2 * (a - r₁)) / (r * r₁ * a * a₁) := by
      have hr0 : r ≠ 0 := hr.1.ne'
      have hμr : μ - r ≠ 0 := (sub_pos.mpr hr.2).ne'
      dsimp only [a, a₁]
      field_simp [hr0, hr₁_pos.ne', hμr, (sub_pos.mpr hr₁_lt).ne']
      ring
    linarith [div_pos (mul_pos (sub_pos.mpr hrr₁) hnum_pos)
      (mul_pos (mul_pos (mul_pos hr.1 hr₁_pos) (ha₁_pos.trans ha_gt)) ha₁_pos)]
  have hval_r₁ : sSup {pricingRatio r₁ P | P ∈ varianceAmbiguity μ σ} =
      1 + σ ^ 2 / (μ - r₁) ^ 2 := by
    rw [variance_sSup_pricingRatio_eq hσ hr₁_pos hr₁_lt, ← hint, max_self]
  refine ⟨fun r hr ↦ ?_, fun r hr hne ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq]
    rw [variance_sSup_pricingRatio_eq hσ hr.1 hr.2, hval_r₁]
    rcases le_or_gt r₁ r with hle | hlt
    · exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg σ)
        (sq_pos_of_pos (sub_pos.mpr hr.2))
        (pow_le_pow_left₀ (sub_pos.mpr hr.2).le (by linarith : μ - r ≤ μ - r₁) 2)))
        (le_max_left _ _)
    · exact le_trans (by rw [hint]; exact (hdiff_v2 r hr hlt).le) (le_max_right _ _)
  · rw [variance_sSup_pricingRatio_eq hσ hr.1 hr.2, hval_r₁]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_of_lt_of_le (by rw [hint]; exact hdiff_v2 r hr hlt) (le_max_right _ _)
    · exact lt_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_left
        (sq_pos_of_pos hσ) (sq_pos_of_pos (sub_pos.mpr hr.2))
        (pow_lt_pow_left₀ (by linarith : μ - r < μ - r₁) (sub_pos.mpr hr.2).le two_ne_zero)))
        (le_max_left _ _)

/-- For mean-variance ambiguity (`p = 2`), the intersection point `r₁` satisfies `r₁ < r₂` for
every minimizer `r₂ ∈ (0, μ)` of `r ↦ (μ + σ ^ 2 / (μ - r)) / r`. -/
theorem variance_pricing_intersection_lt_right_minimizer {μ σ r₁ r₂ : ℝ} (hμ : 0 < μ)
    (hσ : 0 < σ) (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < μ)
    (hint : 1 + σ ^ 2 / (μ - r₁) ^ 2 = (μ + σ ^ 2 / (μ - r₁)) / r₁)
    (hmin : IsMinOn (fun r ↦ (μ + σ ^ 2 / (μ - r)) / r) (Set.Ioo 0 μ) r₂)
    (hr₂_mem : r₂ ∈ Set.Ioo 0 μ) :
    r₁ < r₂ := by
  have hσ2 : σ ^ 2 * (2 * r₁ - μ) = (μ - r₁) ^ 3 := by
    have hdiff := sub_eq_zero.mpr hint
    field_simp [hr₁_pos.ne', (sub_pos.mpr hr₁_lt).ne'] at hdiff
    linarith
  have hex_lt : ∃ r ∈ Set.Ioo 0 μ, (μ + σ ^ 2 / (μ - r)) / r < (μ + σ ^ 2 / (μ - r₁)) / r₁ := by
    let δ := min ((μ - r₁) / 2) ((r₁ * (μ - r₁) ^ 2) / (2 * (μ * (μ - r₁) + σ ^ 2)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (mul_pos hr₁_pos (sq_pos_of_pos
      (sub_pos.mpr hr₁_lt))) (by positivity))
    let r := r₁ + δ
    have hδ_le_half : δ ≤ (μ - r₁) / 2 := min_le_left _ _
    have hr_mem : r ∈ Set.Ioo 0 μ := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    refine ⟨r, hr_mem, ?_⟩
    set a := μ - r
    set a₁ := μ - r₁
    have ha_pos : 0 < a := sub_pos.mpr hr_mem.2
    have ha₁_pos : 0 < a₁ := sub_pos.mpr hr₁_lt
    have hnum_pos : 0 < μ * a * a₁ + σ ^ 2 * (a - r₁) := by
      have heq_at_a1 : μ * a₁ * a₁ + σ ^ 2 * (a₁ - r₁) = r₁ * a₁ ^ 2 := by
        have : a₁ - r₁ = -(2 * r₁ - μ) := by dsimp [a₁]; ring
        rw [this, mul_neg, hσ2]; dsimp [a₁]; ring
      have hδ_le : δ ≤ (r₁ * a₁ ^ 2) / (2 * (μ * a₁ + σ ^ 2)) := min_le_right _ _
      have hmul : (μ * a₁ + σ ^ 2) * δ ≤ r₁ * a₁ ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ μ * a₁ + σ ^ 2)
        have hden : 2 * (μ * a₁ + σ ^ 2) ≠ 0 := by positivity
        rw [show (μ * a₁ + σ ^ 2) * (r₁ * a₁ ^ 2 / (2 * (μ * a₁ + σ ^ 2))) = r₁ * a₁ ^ 2 / 2 by
          field_simp [hden]] at this
        exact this
      have ha_diff : a₁ - a = δ := by dsimp [a, a₁, r]; ring
      have hid : μ * a * a₁ + σ ^ 2 * (a - r₁) = r₁ * a₁ ^ 2 - (μ * a₁ + σ ^ 2) * δ := by
        rw [← heq_at_a1, ← ha_diff]; ring
      linarith [mul_pos hr₁_pos (sq_pos_of_pos ha₁_pos)]
    have halg : (μ + σ ^ 2 / (μ - r₁)) / r₁ - (μ + σ ^ 2 / (μ - r)) / r =
        (r - r₁) * (μ * a * a₁ + σ ^ 2 * (a - r₁)) / (r * r₁ * a * a₁) := by
      have hr0 : r ≠ 0 := hr_mem.1.ne'
      have hμr : μ - r ≠ 0 := (sub_pos.mpr hr_mem.2).ne'
      dsimp only [a, a₁]
      field_simp [hr0, hr₁_pos.ne', hμr, (sub_pos.mpr hr₁_lt).ne']
      ring
    have hgt : 0 < (μ + σ ^ 2 / (μ - r₁)) / r₁ - (μ + σ ^ 2 / (μ - r)) / r := by
      rw [halg]
      exact div_pos (mul_pos (by dsimp [r]; linarith) hnum_pos)
        (mul_pos (mul_pos (mul_pos hr_mem.1 hr₁_pos) ha_pos) ha₁_pos)
    linarith
  obtain ⟨r_star, hr_star_mem, hr_star_lt⟩ := hex_lt
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hr_star_lt.not_ge (hmin hr_star_mem)
  · have := (isMinOn_variance_pricing_intersection hμ hσ hr₁_pos hr₁_lt hint).1
    have h_v2_lt : (μ + σ ^ 2 / (μ - r₁)) / r₁ < (μ + σ ^ 2 / (μ - r₂)) / r₂ := by
      have ha₁_pos : 0 < μ - r₁ := sub_pos.mpr hr₁_lt
      have ha_gt : μ - r₁ < μ - r₂ := by linarith
      have hnum_pos : 0 < μ * (μ - r₂) * (μ - r₁) + σ ^ 2 * ((μ - r₂) - r₁) := by
        have heq : μ * (μ - r₁) * (μ - r₁) + σ ^ 2 * ((μ - r₁) - r₁) = r₁ * (μ - r₁) ^ 2 := by
          rw [show (μ - r₁) - r₁ = -(2 * r₁ - μ) by ring, mul_neg, hσ2]; ring
        have hlin : 0 < (μ * (μ - r₁) + σ ^ 2) * ((μ - r₂) - (μ - r₁)) :=
          mul_pos (by positivity) (sub_pos.mpr ha_gt)
        have hdiff : μ * (μ - r₂) * (μ - r₁) + σ ^ 2 * ((μ - r₂) - r₁) -
            (μ * (μ - r₁) * (μ - r₁) + σ ^ 2 * ((μ - r₁) - r₁)) =
            (μ * (μ - r₁) + σ ^ 2) * ((μ - r₂) - (μ - r₁)) := by ring
        linarith [mul_pos hr₁_pos (sq_pos_of_pos ha₁_pos)]
      have halg : (μ + σ ^ 2 / (μ - r₂)) / r₂ - (μ + σ ^ 2 / (μ - r₁)) / r₁ =
          (r₁ - r₂) * (μ * (μ - r₂) * (μ - r₁) + σ ^ 2 * ((μ - r₂) - r₁)) /
            (r₂ * r₁ * (μ - r₂) * (μ - r₁)) := by
        field_simp [hr₂_mem.1.ne', hr₁_pos.ne', (sub_pos.mpr hr₂_mem.2).ne',
          (sub_pos.mpr hr₁_lt).ne']
        ring
      have hpos : 0 < (μ + σ ^ 2 / (μ - r₂)) / r₂ - (μ + σ ^ 2 / (μ - r₁)) / r₁ := by
        rw [halg]
        exact div_pos (mul_pos (sub_pos.mpr hlt) hnum_pos)
          (mul_pos (mul_pos (mul_pos hr₂_mem.1 hr₁_pos) (sub_pos.mpr hr₂_mem.2)) ha₁_pos)
      linarith
    exact (hr_star_lt.trans h_v2_lt).not_ge (hmin hr_star_mem)

/-! ### Mean-MAD (`p = 1`) optimal robust pricing theorem and Erratum #3 -/

/-- Closed-form worst-case mean-MAD pricing ratio for `0 ≤ δ < 2` and `0 < ρ < 1 - δ / 2`. -/
theorem mad_sSup_pricingRatio_eq {μ δ ρ : ℝ} (hμ : 0 < μ) (hδ0 : 0 ≤ δ) (hρ0 : 0 < ρ)
    (hρ : ρ < 1 - δ / 2) :
    sSup {pricingRatio (ρ * μ) P | P ∈ madAmbiguity μ (δ * μ)} =
      max (2 * (1 - ρ) / (2 * (1 - ρ) - δ))
        ((2 * (1 - ρ) - δ * ρ) / (ρ * (2 * (1 - ρ) - δ))) := by
  set r := ρ * μ
  set d := δ * μ
  have hr : 0 < r := mul_pos hρ0 hμ
  have hr_mad : r < μ - d / 2 := by dsimp [r, d]; nlinarith
  have hd : 0 ≤ d := mul_nonneg hδ0 hμ.le
  have hrμ : r < μ := by linarith
  have h2ρ_pos : 0 < 2 * (1 - ρ) - δ := by linarith
  have hw2_pos : 0 < 1 - d / (2 * (μ - r)) := by
    have : 2 * (μ - r) = 2 * (1 - ρ) * μ := by dsimp [r]; ring
    rw [this, show d / (2 * (1 - ρ) * μ) = δ / (2 * (1 - ρ)) by
      dsimp [d]; field_simp [hμ.ne']]
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hw2_eq : (1 - d / (2 * (μ - r)))⁻¹ = 2 * (1 - ρ) / (2 * (1 - ρ) - δ) := by
    have h1 : 1 - d / (2 * (μ - r)) = (2 * (1 - ρ) - δ) / (2 * (1 - ρ)) := by
      dsimp [r, d]; field_simp [hμ.ne', (by linarith : 1 - ρ ≠ 0)]
    rw [h1, inv_div]
  have h2rd' : 2 * (μ - r) - d = (2 * (1 - ρ) - δ) * μ := by dsimp [r, d]; ring
  have hv2_eq : (μ + (μ - r) * d / (2 * (μ - r) - d)) / r =
      (2 * (1 - ρ) - δ * ρ) / (ρ * (2 * (1 - ρ) - δ)) := by
    rw [h2rd']; dsimp [r, d]
    have h1 : (μ - ρ * μ) * (δ * μ) / ((2 * (1 - ρ) - δ) * μ) =
        μ * ((1 - ρ) * δ / (2 * (1 - ρ) - δ)) := by
      rw [show (μ - ρ * μ) * (δ * μ) = (μ * ((1 - ρ) * δ)) * μ by ring,
        mul_div_mul_right _ _ hμ.ne', mul_div_assoc]
    rw [h1, ← mul_one_add, mul_comm μ (1 + _), mul_div_mul_right _ _ hμ.ne',
      one_add_div h2ρ_pos.ne', div_div, mul_comm (2 * (1 - ρ) - δ) ρ,
      show (2 * (1 - ρ) - δ) + (1 - ρ) * δ = 2 * (1 - ρ) - δ * ρ by ring]
  set M := max (2 * (1 - ρ) / (2 * (1 - ρ) - δ))
    ((2 * (1 - ρ) - δ * ρ) / (ρ * (2 * (1 - ρ) - δ)))
  have hup : ∀ y ∈ {pricingRatio r P | P ∈ madAmbiguity μ d}, y ≤ M := by
    rintro _ ⟨P, hP, rfl⟩
    have hP' := mem_madAmbiguity_iff.mp hP
    have := hP'.1
    refine (pricingRatio_le_max hr hrμ hP'.2.1 hP'.2.2.1).trans (max_le ?_ ?_)
    · have htail := probReal_Ici_mad_ge hd hr_mad hP
      have h1 : 1 / P.real (Set.Ici r) ≤ (1 - d / (2 * (μ - r)))⁻¹ := by
        rw [one_div]; exact inv_anti₀ hw2_pos htail
      exact (h1.trans_eq hw2_eq).trans (le_max_left _ _)
    · have hcond := integral_cond_Ici_mad_le hd hr_mad hP
      exact ((div_le_div_of_nonneg_right hcond hr.le).trans_eq hv2_eq).trans (le_max_right _ _)
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · have hdirac : Measure.dirac μ ∈ madAmbiguity μ (0 * μ) := by
      rw [zero_mul, madAmbiguity_def]
      exact mem_meanDispersionAmbiguity_iff.mpr ⟨Measure.dirac.isProbabilityMeasure,
        integrable_dirac (by simp), by simp, integrable_dirac (by simp), by simp⟩
    have hopt_dirac : optRevenue (Measure.dirac μ) = μ := by
      refine le_antisymm (csSup_le ⟨0, 0, by simp⟩ ?_)
        (le_csSup (bddAbove_revenue (integrable_dirac (by simp)))
          ⟨μ, by simp [revenue_apply]⟩)
      rintro _ ⟨r', rfl⟩
      rw [revenue_apply, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
      by_cases hrm : r' ≤ μ
      · rw [Set.indicator_of_mem hrm, Pi.one_apply, ENNReal.toReal_one, mul_one]; exact hrm
      · rw [Set.indicator_of_notMem hrm, ENNReal.toReal_zero, mul_zero]; exact hμ.le
    have hdirac_val : pricingRatio r (Measure.dirac μ) = 1 / ρ := by
      rw [pricingRatio_apply, hopt_dirac, revenue_apply, measureReal_def,
        Measure.dirac_apply' _ measurableSet_Ici, Set.indicator_of_mem (by linarith : r ≤ μ),
        Pi.one_apply, ENNReal.toReal_one, mul_one]
      dsimp [r]; field_simp [hμ.ne', hρ0.ne']
    have hM_eq : M = 1 / ρ := by
      have h21 : 2 * (1 - ρ) ≠ 0 := by linarith
      dsimp [M]
      simp only [zero_mul, sub_zero, div_self h21]
      have h1_le : (1 : ℝ) ≤ 1 / ρ := (one_le_div hρ0).mpr (by linarith)
      rw [show 2 * (1 - ρ) / (ρ * (2 * (1 - ρ))) = 1 / ρ by
        rw [mul_comm ρ, div_mul_eq_div_div, div_self h21]]
      exact max_eq_right h1_le
    rw [hM_eq]
    exact le_antisymm (hM_eq ▸ csSup_le ⟨_, Measure.dirac μ, hdirac, rfl⟩ hup)
      (le_csSup ⟨M, hup⟩ ⟨Measure.dirac μ, hdirac, hdirac_val⟩)
  · have hd_pos : 0 < d := mul_pos hδ_pos hμ
    have hne : {pricingRatio r P | P ∈ madAmbiguity μ d}.Nonempty :=
      ⟨_, twoPointLaw μ (r - 1) (madTwoPointRight μ d (r - 1)),
        twoPointLaw_madTwoPointRight_mem hd_pos (by linarith), rfl⟩
    have hlim_ratio : Tendsto (fun v₁ ↦ pricingRatio r (twoPointLaw μ v₁ (madTwoPointRight μ d v₁)))
        (𝓝[<] r) (𝓝 M) := by
      have hcont_v2 : ContinuousAt (madTwoPointRight μ d) r := by
        rw [show madTwoPointRight μ d = fun v₁ ↦ μ + d / 2 + d ^ 2 / (4 * μ - 4 * v₁ - 2 * d) from
          funext (madTwoPointRight_apply μ d)]
        exact continuousAt_const.add (continuousAt_const.div
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sub continuousAt_const)
          (by linarith [hr_mad]))
      have h_w2 : Tendsto (fun v₁ ↦ 1 - d / (2 * (μ - v₁))) (𝓝[<] r)
          (𝓝 (1 - d / (2 * (μ - r)))) :=
        (continuousAt_const.sub (continuousAt_const.div
          (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
          (by simp only [Pi.mul_apply, Pi.sub_apply, id_eq]; have : r < μ := hrμ
              linarith))).tendsto.mono_left nhdsWithin_le_nhds
      have h_term1 : Tendsto (fun v₁ ↦ v₁ / (r * (1 - d / (2 * (μ - v₁))))) (𝓝[<] r)
          (𝓝 (2 * (1 - ρ) / (2 * (1 - ρ) - δ))) := by
        have hlim := ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).div
          (h_w2.const_mul r) (mul_pos hr hw2_pos).ne')
        dsimp only [id_eq] at hlim
        rwa [show r / (r * (1 - d / (2 * (μ - r)))) = 2 * (1 - ρ) / (2 * (1 - ρ) - δ) by
          rw [div_mul_cancel_left₀ hr.ne', hw2_eq]] at hlim
      have h_term2 : Tendsto (fun v₁ ↦ madTwoPointRight μ d v₁ / r) (𝓝[<] r)
          (𝓝 ((2 * (1 - ρ) - δ * ρ) / (ρ * (2 * (1 - ρ) - δ)))) := by
        have hlim := (hcont_v2.div_const r).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio r))
        rwa [madTwoPointRight_eq_add_div hr_mad, hv2_eq] at hlim
      refine (h_term1.max h_term2).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hr, self_mem_nhdsWithin] with v₁ hv₁_pos (hv₁_r : v₁ < r)
      have hv₁_mad : v₁ < μ - d / 2 := hv₁_r.trans hr_mad
      have hv₁_mu : v₁ < μ := hv₁_r.trans hrμ
      have hv₂_gt : μ < madTwoPointRight μ d v₁ := madTwoPointRight_gt_mu hd_pos hv₁_mad
      have h₁₂ : v₁ < madTwoPointRight μ d v₁ := hv₁_mu.trans hv₂_gt
      have hw2p : 0 < 1 - d / (2 * (μ - v₁)) := by
        simpa only [madTwoPointWeight₂_apply] using (madTwoPointWeight_pos hd_pos hv₁_mad).2.2.1
      rw [pricingRatio_apply, optRevenue_twoPointLaw hv₁_pos.1.le hv₁_mu.le hv₂_gt.le h₁₂,
        revenue_apply, twoPointLaw_real_Ici hv₁_mu.le hv₂_gt.le h₁₂ hv₁_r (hrμ.trans hv₂_gt).le,
        twoPointWeight₂_madTwoPointRight hd_pos hv₁_mad, madTwoPointWeight₂_apply,
        max_div_of_nonneg (mul_pos hr hw2p).le]
      congr 1
      rw [mul_comm r, mul_div_mul_left _ _ hw2p.ne']
    refine le_antisymm (csSup_le hne hup) (le_of_tendsto hlim_ratio ?_)
    filter_upwards [self_mem_nhdsWithin] with v₁ (hv₁ : v₁ < r)
    exact le_csSup ⟨M, hup⟩ ⟨_, twoPointLaw_madTwoPointRight_mem hd_pos (hv₁.trans hr_mad), rfl⟩

private lemma mad_rho_sq_identity {δ : ℝ} (hδ : 0 < δ) :
    let ρ₁ := (4 + δ - √(δ ^ 2 + 8 * δ)) / 4
    2 * ρ₁ ^ 2 - (4 + δ) * ρ₁ + 2 = 0 ∧
      0 < ρ₁ ∧ ρ₁ < 1 := by
  intro ρ₁
  have hsq : (√(δ ^ 2 + 8 * δ)) ^ 2 = δ ^ 2 + 8 * δ := Real.sq_sqrt (by positivity)
  have hlt1 : δ < √(δ ^ 2 + 8 * δ) := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg δ) (by linarith : δ ^ 2 < δ ^ 2 + 8 * δ)
    rwa [Real.sqrt_sq hδ.le] at h1
  have hlt2 : √(δ ^ 2 + 8 * δ) < 4 + δ := by
    have h1 := Real.sqrt_lt_sqrt (by positivity) (by linarith : δ ^ 2 + 8 * δ < (4 + δ) ^ 2)
    rwa [Real.sqrt_sq (by linarith : 0 ≤ 4 + δ)] at h1
  refine ⟨?_, ?_, ?_⟩
  · dsimp [ρ₁]; nlinarith [hsq]
  · dsimp [ρ₁]; linarith
  · dsimp [ρ₁]; linarith

/-- **Mean-MAD Optimal Pricing (`0 < δ ≤ 2 * (√5 - 2)`, repaired)**: `ρ₁ = (4 + δ - √(δ^2 + 8δ))/4`
is the unique optimal scaled price on `Ioo 0 (1 - δ / 2)`, achieving ratio
`1 + 2δ / (√(δ^2 + 8δ) - 3δ)`. -/
theorem mad_optimal_pricing_of_le {μ δ : ℝ} (hμ : 0 < μ) (hδ0 : 0 < δ)
    (hδ_le : δ ≤ 2 * (√5 - 2)) :
    let ρ₁ := (4 + δ - √(δ ^ 2 + 8 * δ)) / 4
    ρ₁ ∈ Set.Ioo 0 (1 - δ / 2) ∧
      sSup {pricingRatio (ρ₁ * μ) P | P ∈ madAmbiguity μ (δ * μ)} =
        1 + 2 * δ / (√(δ ^ 2 + 8 * δ) - 3 * δ) ∧
      IsMinOn (fun ρ ↦ sSup {pricingRatio (ρ * μ) P | P ∈ madAmbiguity μ (δ * μ)})
        (Set.Ioo 0 (1 - δ / 2)) ρ₁ := by
  intro ρ₁
  obtain ⟨hquad, hρ₁_pos, _⟩ := mad_rho_sq_identity hδ0
  change 2 * ρ₁ ^ 2 - (4 + δ) * ρ₁ + 2 = 0 at hquad
  change 0 < ρ₁ at hρ₁_pos
  have hδ_lt1 : δ < 1 := by
    have : √5 < 5 / 2 := by
      have h1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) < (5 / 2) ^ 2)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)] at h1
    linarith
  have hδ2_le : δ ^ 2 + 8 * δ ≤ 4 := by
    have : (δ + 4) ^ 2 ≤ 20 := by
      have h1 : δ + 4 ≤ 2 * √5 := by linarith
      calc (δ + 4) ^ 2 ≤ (2 * √5) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
        _ = 4 * (√5) ^ 2 := by ring
        _ = 20 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have h3δ_lt_sqrt : 3 * δ < √(δ ^ 2 + 8 * δ) := by
    have h1 := Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hδ0, hδ_lt1] :
      (3 * δ) ^ 2 < δ ^ 2 + 8 * δ)
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hρ₁_lt : ρ₁ < 1 - δ / 2 := by dsimp [ρ₁]; linarith
  have hcross : 2 * (1 - ρ₁) * ρ₁ = 2 * (1 - ρ₁) - δ * ρ₁ := by
    have hdiff : 2 * (1 - ρ₁) * ρ₁ - (2 * (1 - ρ₁) - δ * ρ₁) =
        -(2 * ρ₁ ^ 2 - (4 + δ) * ρ₁ + 2) := by ring
    linarith
  have h2ρ_pos : 0 < 2 * (1 - ρ₁) - δ := by linarith
  have heq_curves : 2 * (1 - ρ₁) / (2 * (1 - ρ₁) - δ) =
      (2 * (1 - ρ₁) - δ * ρ₁) / (ρ₁ * (2 * (1 - ρ₁) - δ)) := by
    field_simp [hρ₁_pos.ne', h2ρ_pos.ne']
    linarith [hcross]
  have hval : sSup {pricingRatio (ρ₁ * μ) P | P ∈ madAmbiguity μ (δ * μ)} =
      1 + 2 * δ / (√(δ ^ 2 + 8 * δ) - 3 * δ) := by
    rw [mad_sSup_pricingRatio_eq hμ hδ0.le hρ₁_pos hρ₁_lt, ← heq_curves, max_self]
    have hden_eq : 2 * (1 - ρ₁) - δ = (√(δ ^ 2 + 8 * δ) - 3 * δ) / 2 := by
      dsimp [ρ₁]; ring
    have hnum_eq : 2 * (1 - ρ₁) = (√(δ ^ 2 + 8 * δ) - δ) / 2 := by
      dsimp [ρ₁]; ring
    have hden_pos : 0 < √(δ ^ 2 + 8 * δ) - 3 * δ := sub_pos.mpr h3δ_lt_sqrt
    rw [hden_eq, hnum_eq, div_div_div_cancel_right₀ two_ne_zero]
    calc (√(δ ^ 2 + 8 * δ) - δ) / (√(δ ^ 2 + 8 * δ) - 3 * δ)
        = ((√(δ ^ 2 + 8 * δ) - 3 * δ) + 2 * δ) / (√(δ ^ 2 + 8 * δ) - 3 * δ) := by ring_nf
      _ = 1 + 2 * δ / (√(δ ^ 2 + 8 * δ) - 3 * δ) := by
            rw [add_div, div_self hden_pos.ne']
  refine ⟨⟨hρ₁_pos, hρ₁_lt⟩, hval, fun ρ hρ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [mad_sSup_pricingRatio_eq hμ hδ0.le hρ.1 hρ.2,
    mad_sSup_pricingRatio_eq hμ hδ0.le hρ₁_pos hρ₁_lt, ← heq_curves, max_self]
  rcases le_or_gt ρ₁ ρ with hle | hlt
  · refine le_trans ?_ (le_max_left _ _)
    have hden1 : 0 < 2 * (1 - ρ) - δ := by linarith [hρ.2]
    have h_inv : 1 / (2 * (1 - ρ₁) - δ) ≤ 1 / (2 * (1 - ρ) - δ) :=
      one_div_le_one_div_of_le hden1 (by linarith)
    have hmul := mul_le_mul_of_nonneg_left h_inv hδ0.le
    rw [show 2 * (1 - ρ₁) / (2 * (1 - ρ₁) - δ) = 1 + δ * (1 / (2 * (1 - ρ₁) - δ)) by
      field_simp [h2ρ_pos.ne']; ring,
      show 2 * (1 - ρ) / (2 * (1 - ρ) - δ) = 1 + δ * (1 / (2 * (1 - ρ) - δ)) by
      field_simp [hden1.ne']; ring]
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have hden : 0 < 2 * (1 - ρ) - δ := by linarith [hρ.2]
    have hquad_pos : 0 ≤ (6 + δ) * ρ₁ - 4 := by
      have h1 : 16 ≤ (6 + δ) * (4 + δ - √(δ ^ 2 + 8 * δ)) := by
        have h_lhs : 0 ≤ (6 + δ) * (4 + δ) - 16 := by nlinarith [hδ0]
        have h_sq_ge : (6 + δ) ^ 2 * (δ ^ 2 + 8 * δ) ≤ ((6 + δ) * (4 + δ) - 16) ^ 2 := by
          have : ((6 + δ) * (4 + δ) - 16) ^ 2 - (6 + δ) ^ 2 * (δ ^ 2 + 8 * δ) =
              16 * (4 - (δ ^ 2 + 8 * δ)) := by ring
          linarith
        have hsqrt_le : (6 + δ) * √(δ ^ 2 + 8 * δ) ≤ (6 + δ) * (4 + δ) - 16 := by
          rw [← abs_of_nonneg h_lhs,
            ← abs_of_nonneg (by positivity : 0 ≤ (6 + δ) * √(δ ^ 2 + 8 * δ))]
          exact sq_le_sq.mp (by rw [mul_pow, Real.sq_sqrt (by positivity)]; exact h_sq_ge)
        linarith
      dsimp [ρ₁]; linarith
    have h_at_0 : 0 < 2 * (2 - δ) - 4 * ρ₁ := by linarith [hρ₁_lt]
    have h_at_ρ₁ : 0 ≤ 2 * (2 - δ) - 8 * ρ₁ + 2 * (2 + δ) * ρ₁ ^ 2 := by
      have hsub : 2 * (2 - δ) - 8 * ρ₁ + 2 * (2 + δ) * ρ₁ ^ 2 = δ * ((6 + δ) * ρ₁ - 4) := by
        have hsq' : 2 * ρ₁ ^ 2 = (4 + δ) * ρ₁ - 2 := by linarith [hquad]
        calc 2 * (2 - δ) - 8 * ρ₁ + 2 * (2 + δ) * ρ₁ ^ 2
            = 2 * (2 - δ) - 8 * ρ₁ + (2 + δ) * (2 * ρ₁ ^ 2) := by ring
          _ = 2 * (2 - δ) - 8 * ρ₁ + (2 + δ) * ((4 + δ) * ρ₁ - 2) := by rw [hsq']
          _ = δ * ((6 + δ) * ρ₁ - 4) := by ring
      rw [hsub]; exact mul_nonneg hδ0.le hquad_pos
    have h_aff : 0 ≤ 2 * (2 - δ) - 4 * (ρ₁ + ρ) + 2 * (2 + δ) * ρ * ρ₁ := by
      nlinarith [h_at_0, h_at_ρ₁, hρ.1, hlt, hρ₁_pos]
    have hnum_nn : (2 * (1 - ρ₁) - δ * ρ₁) * (ρ * (2 * (1 - ρ) - δ)) ≤
        (2 * (1 - ρ) - δ * ρ) * (ρ₁ * (2 * (1 - ρ₁) - δ)) := by
      have heq : (2 * (1 - ρ) - δ * ρ) * (ρ₁ * (2 * (1 - ρ₁) - δ)) -
          (2 * (1 - ρ₁) - δ * ρ₁) * (ρ * (2 * (1 - ρ) - δ)) =
          (ρ₁ - ρ) * (2 * (2 - δ) - 4 * (ρ₁ + ρ) + 2 * (2 + δ) * ρ * ρ₁) := by ring
      linarith [mul_nonneg (by linarith : 0 ≤ ρ₁ - ρ) h_aff]
    rw [heq_curves]
    exact (div_le_div_iff₀ (mul_pos hρ₁_pos h2ρ_pos) (mul_pos hρ.1 hden)).mpr hnum_nn

/-- **Mean-MAD Optimal Pricing (`2 * (√5 - 2) ≤ δ < 2`)**: `ρ₂ = (2 - δ) / (2 + δ)` minimizes the
worst-case pricing ratio on `Ioo 0 (1 - δ / 2)`, achieving `1 + 8 * δ / (2 - δ) ^ 2`. -/
theorem mad_optimal_pricing_of_ge {μ δ : ℝ} (hμ : 0 < μ) (hδ_ge : 2 * (√5 - 2) ≤ δ)
    (hδ_lt : δ < 2) :
    let ρ₂ := (2 - δ) / (2 + δ)
    ρ₂ ∈ Set.Ioo 0 (1 - δ / 2) ∧
      sSup {pricingRatio (ρ₂ * μ) P | P ∈ madAmbiguity μ (δ * μ)} =
        1 + 8 * δ / (2 - δ) ^ 2 ∧
      IsMinOn (fun ρ ↦ sSup {pricingRatio (ρ * μ) P | P ∈ madAmbiguity μ (δ * μ)})
        (Set.Ioo 0 (1 - δ / 2)) ρ₂ := by
  intro ρ₂
  have hδ_pos : 0 < δ := by
    have h1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) ^ 2 < 5)
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h1
    linarith
  have h2m_pos : 0 < 2 - δ := by linarith
  have h2p_pos : 0 < 2 + δ := by linarith
  have hρ₂_pos : 0 < ρ₂ := div_pos h2m_pos h2p_pos
  have hρ₂_lt : ρ₂ < 1 - δ / 2 := by
    rw [show 1 - δ / 2 = (2 - δ) / 2 by ring]
    exact div_lt_div_of_pos_left h2m_pos two_pos (by linarith)
  have hg_val : ∀ ρ ∈ Set.Ioo 0 (1 - δ / 2),
      (2 * (1 - ρ) - δ * ρ) / (ρ * (2 * (1 - ρ) - δ)) - (1 + 8 * δ / (2 - δ) ^ 2) =
        2 * ((2 + δ) * ρ - (2 - δ)) ^ 2 / (ρ * (2 * (1 - ρ) - δ) * (2 - δ) ^ 2) := by
    intro ρ hρ
    have hρ0 : ρ ≠ 0 := hρ.1.ne'
    have h2ρ : 2 * (1 - ρ) - δ ≠ 0 := by linarith [hρ.2]
    field_simp [hρ0, h2ρ, h2m_pos.ne']; ring
  have h_inv_le_g_at_ρ₂ : 2 * (1 - ρ₂) / (2 * (1 - ρ₂) - δ) ≤ 1 + 8 * δ / (2 - δ) ^ 2 := by
    have h_diff_le : 2 * (1 - ρ₂) / (2 * (1 - ρ₂) - δ) - (1 + 8 * δ / (2 - δ) ^ 2) =
        (4 - (δ ^ 2 + 8 * δ)) / (2 - δ) ^ 2 := by
      dsimp [ρ₂]
      have hnum : 2 * (1 - (2 - δ) / (2 + δ)) = 4 * δ / (2 + δ) := by
        field_simp [h2p_pos.ne']; ring
      have hden : 2 * (1 - (2 - δ) / (2 + δ)) - δ = δ * (2 - δ) / (2 + δ) := by
        field_simp [h2p_pos.ne']; ring
      rw [hden, hnum, div_div_div_cancel_right₀ h2p_pos.ne', mul_comm 4 δ,
        mul_div_mul_left _ _ hδ_pos.ne']
      field_simp [h2m_pos.ne']; ring
    have h4_le : 4 ≤ δ ^ 2 + 8 * δ := by
      have h1 : 2 * √5 ≤ δ + 4 := by linarith
      have h2 : (2 * √5) ^ 2 ≤ (δ + 4) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at h2
      linarith
    have hnum_np : 4 - (δ ^ 2 + 8 * δ) ≤ 0 := by linarith
    have hden_pos : 0 < (2 - δ) ^ 2 := sq_pos_of_pos h2m_pos
    linarith [div_nonpos_of_nonpos_of_nonneg hnum_np hden_pos.le]
  have h_at_ρ₂ : (2 * (1 - ρ₂) - δ * ρ₂) / (ρ₂ * (2 * (1 - ρ₂) - δ)) =
      1 + 8 * δ / (2 - δ) ^ 2 := by
    have h0 := hg_val ρ₂ ⟨hρ₂_pos, hρ₂_lt⟩
    rw [show (2 + δ) * ρ₂ - (2 - δ) = 0 by
      dsimp [ρ₂]; rw [mul_div_cancel₀ _ h2p_pos.ne', sub_self], zero_pow two_ne_zero,
      mul_zero, zero_div] at h0
    linarith
  have hval : sSup {pricingRatio (ρ₂ * μ) P | P ∈ madAmbiguity μ (δ * μ)} =
      1 + 8 * δ / (2 - δ) ^ 2 := by
    rw [mad_sSup_pricingRatio_eq hμ hδ_pos.le hρ₂_pos hρ₂_lt, h_at_ρ₂,
      max_eq_right h_inv_le_g_at_ρ₂]
  refine ⟨⟨hρ₂_pos, hρ₂_lt⟩, hval, fun ρ hρ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [mad_sSup_pricingRatio_eq hμ hδ_pos.le hρ.1 hρ.2, hval]
  have hden : 0 < ρ * (2 * (1 - ρ) - δ) * (2 - δ) ^ 2 :=
    mul_pos (mul_pos hρ.1 (by linarith [hρ.2])) (sq_pos_of_pos h2m_pos)
  have hge : 1 + 8 * δ / (2 - δ) ^ 2 ≤
      (2 * (1 - ρ) - δ * ρ) / (ρ * (2 * (1 - ρ) - δ)) := by
    have hρeq := hg_val ρ hρ
    have hnn : 0 ≤ 2 * ((2 + δ) * ρ - (2 - δ)) ^ 2 / (ρ * (2 * (1 - ρ) - δ) * (2 - δ) ^ 2) :=
      div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hden.le
    linarith
  exact hge.trans (le_max_right _ _)

/-- **Mean-MAD Optimal Pricing at `δ = 0`**: when `d = 0`, `madAmbiguity μ 0` is
`{Measure.dirac μ}`, so `ρ = 1` achieves the optimal ratio `1` on `(0, 1]`, while every
`ρ ∈ (0, 1)` yields `1 / ρ > 1`. -/
theorem mad_optimal_pricing_at_zero {μ : ℝ} (hμ : 0 < μ) :
    (∀ P ∈ madAmbiguity μ 0, P = Measure.dirac μ) ∧
      sSup {pricingRatio (1 * μ) P | P ∈ madAmbiguity μ 0} = 1 ∧
      IsMinOn (fun ρ ↦ sSup {pricingRatio (ρ * μ) P | P ∈ madAmbiguity μ 0}) (Set.Ioc 0 1) 1 := by
  have huniq : ∀ P ∈ madAmbiguity μ 0, P = Measure.dirac μ := by
    intro P hP
    rcases mem_madAmbiguity_iff.mp hP with ⟨_, _, _, hint, h0⟩
    have hae : (fun x : ℝ ↦ |x - μ|) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ abs_nonneg _) hint).mp h0
    have hcompl : P ({μ}ᶜ) = 0 := ae_iff.mp (hae.mono fun x hx ↦ by
      simpa [sub_eq_zero] using hx)
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.dirac_apply' _ hs]
    by_cases hμs : μ ∈ s
    · rw [Set.indicator_of_mem hμs, Pi.one_apply]
      have hc : sᶜ ⊆ {μ}ᶜ := fun x hx hxm ↦
        hx (by simp only [Set.mem_singleton_iff] at hxm; exact hxm ▸ hμs)
      rw [← measure_univ (μ := P), ← Set.union_compl_self s,
        measure_union disjoint_compl_right hs.compl, measure_mono_null hc hcompl, add_zero]
    · rw [Set.indicator_of_notMem hμs]
      have hs' : s ⊆ {μ}ᶜ := fun x hx hxm ↦
        hμs (by simp only [Set.mem_singleton_iff] at hxm; exact hxm ▸ hx)
      exact measure_mono_null hs' hcompl
  have hdirac_mem : Measure.dirac μ ∈ madAmbiguity μ 0 :=
    mem_madAmbiguity_iff.mpr ⟨Measure.dirac.isProbabilityMeasure, integrable_dirac (by simp),
      by simp, integrable_dirac (by simp), by simp⟩
  have hopt : optRevenue (Measure.dirac μ) = μ := by
    refine le_antisymm (csSup_le ⟨0, 0, by simp⟩ ?_)
      (le_csSup (bddAbove_revenue (integrable_dirac (by simp)))
        ⟨μ, by simp [revenue_apply]⟩)
    rintro _ ⟨r', rfl⟩
    rw [revenue_apply, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
    by_cases hrm : r' ≤ μ
    · rw [Set.indicator_of_mem hrm, Pi.one_apply, ENNReal.toReal_one, mul_one]; exact hrm
    · rw [Set.indicator_of_notMem hrm, ENNReal.toReal_zero, mul_zero]; exact hμ.le
  have hratio_one : pricingRatio (1 * μ) (Measure.dirac μ) = 1 := by
    rw [one_mul, pricingRatio_apply, hopt, revenue_apply, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Ici, Set.indicator_of_mem le_rfl, Pi.one_apply,
      ENNReal.toReal_one, mul_one, div_self hμ.ne']
  have hset_one : {pricingRatio (1 * μ) P | P ∈ madAmbiguity μ 0} = {1} := by
    ext y
    constructor
    · rintro ⟨P, hP, rfl⟩
      rw [huniq P hP, hratio_one, Set.mem_singleton_iff]
    · intro hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨Measure.dirac μ, hdirac_mem, hratio_one⟩
  have hsup_one : sSup {pricingRatio (1 * μ) P | P ∈ madAmbiguity μ 0} = 1 := by
    rw [hset_one, csSup_singleton]
  refine ⟨huniq, hsup_one, ?_⟩
  rw [isMinOn_iff]
  intro ρ hρ
  rw [hsup_one]
  rcases eq_or_lt_of_le hρ.2 with rfl | hρ_lt
  · exact hsup_one.symm.le
  · have hm := mad_sSup_pricingRatio_eq (μ := μ) (δ := 0) (ρ := ρ) hμ le_rfl hρ.1 (by linarith)
    rw [zero_mul] at hm
    rw [hm, zero_mul, sub_zero, div_self (by linarith : 2 * (1 - ρ) ≠ 0),
      show 2 * (1 - ρ) / (ρ * (2 * (1 - ρ))) = 1 / ρ by
        have h21 : 2 * (1 - ρ) ≠ 0 := by linarith
        rw [mul_comm ρ, div_mul_eq_div_div, div_self h21]]
    exact le_max_left _ _

/-- **Mean-MAD Unboundedness above `1 - δ / 2`**: for `0 < μ`, `0 < δ < 2`, and
`1 - δ / 2 ≤ ρ < 1`, the worst-case competitive ratio over `madAmbiguity μ (δ * μ)` is unbounded
above. -/
theorem not_bddAbove_pricingRatio_mad_of_ge {μ δ ρ : ℝ} (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hρ_ge : 1 - δ / 2 ≤ ρ) (hρ_lt : ρ < 1) :
    ¬ BddAbove {pricingRatio (ρ * μ) P | P ∈ madAmbiguity μ (δ * μ)} := by
  rintro ⟨M, hM⟩
  set r := ρ * μ
  set d := δ * μ
  have hd_pos : 0 < d := mul_pos hδ0 hμ
  have hρ_pos : 0 < ρ := by linarith
  have hr_pos : 0 < r := mul_pos hρ_pos hμ
  have hr_ge : μ - d / 2 ≤ r := by dsimp [r, d]; nlinarith
  have hlim : Tendsto (fun v₁ ↦ madTwoPointRight μ d v₁ / r) (𝓝[<] (μ - d / 2)) atTop :=
    Filter.Tendsto.atTop_div_const hr_pos (tendsto_madTwoPointRight_nhdsLT hd_pos)
  have hev : ∀ᶠ v₁ in 𝓝[<] (μ - d / 2), M < madTwoPointRight μ d v₁ / r :=
    hlim.eventually (eventually_gt_atTop M)
  have hev2 : ∀ᶠ v₁ in 𝓝[<] (μ - d / 2), v₁ < μ - d / 2 := self_mem_nhdsWithin
  obtain ⟨v₁, hv₁_gt, hv₁_lt⟩ := (hev.and hev2).exists
  set v₂ := madTwoPointRight μ d v₁
  have hv₂_gt : μ < v₂ := madTwoPointRight_gt_mu hd_pos hv₁_lt
  have hv₁_mu : v₁ < μ := by linarith
  have h₁₂ : v₁ < v₂ := hv₁_mu.trans hv₂_gt
  set P := twoPointLaw μ v₁ v₂
  have hP_mem : P ∈ madAmbiguity μ d := twoPointLaw_madTwoPointRight_mem hd_pos hv₁_lt
  have hw₂_pos : 0 < twoPointWeight₂ μ v₁ v₂ := twoPointWeight₂_pos hv₁_mu h₁₂
  have hopt_ge : v₂ * twoPointWeight₂ μ v₁ v₂ ≤ optRevenue P := by
    have hv₂_rev : revenue v₂ P = v₂ * twoPointWeight₂ μ v₁ v₂ := by
      rw [revenue_apply, twoPointLaw_real_Ici hv₁_mu.le hv₂_gt.le h₁₂ h₁₂ le_rfl]
    rw [optRevenue_def, ← hv₂_rev]
    exact le_csSup (bddAbove_revenue (integrable_twoPointLaw μ v₁ v₂ id)) ⟨v₂, rfl⟩
  have hrev_eq : revenue r P = r * twoPointWeight₂ μ v₁ v₂ := by
    have hrμ : r ≤ v₂ := (mul_lt_of_lt_one_left hμ hρ_lt).le.trans hv₂_gt.le
    rw [revenue_apply, twoPointLaw_real_Ici hv₁_mu.le hv₂_gt.le h₁₂ (hv₁_lt.trans_le hr_ge) hrμ]
  have hratio_ge : v₂ / r ≤ pricingRatio r P := by
    rw [pricingRatio_apply, hrev_eq, div_le_div_iff₀ hr_pos (mul_pos hr_pos hw₂_pos)]
    calc v₂ * (r * twoPointWeight₂ μ v₁ v₂) = (v₂ * twoPointWeight₂ μ v₁ v₂) * r := by ring
      _ ≤ optRevenue P * r := mul_le_mul_of_nonneg_right hopt_ge hr_pos.le
  exact hv₁_gt.not_ge (hratio_ge.trans (hM ⟨P, hP_mem, rfl⟩))

/-- **Erratum #3 counterexample (`Applications.tex:209`)**: for `μ = 1, δ = 1/3`, optimal price is
`ρ₁ = 2/3` with true optimal ratio `2`, whereas the printed `1 + 2δ / (4√(δ² + 8δ) - 3δ)`
equals `19/17`. -/
theorem mad_pricing_erratum_counterexample :
    let δ : ℝ := 1 / 3
    let ρ₁ : ℝ := (4 + δ - √(δ ^ 2 + 8 * δ)) / 4
    δ ≤ 2 * (√5 - 2) ∧
      ρ₁ = 2 / 3 ∧
      sSup {pricingRatio (ρ₁ * 1) P | P ∈ madAmbiguity 1 (δ * 1)} = 2 ∧
      (1 + 2 * δ / (4 * √(δ ^ 2 + 8 * δ) - 3 * δ) = 19 / 17) ∧
      sSup {pricingRatio (ρ₁ * 1) P | P ∈ madAmbiguity 1 (δ * 1)} ≠
        1 + 2 * δ / (4 * √(δ ^ 2 + 8 * δ) - 3 * δ) := by
  intro δ ρ₁
  have hsqrt5 : 13 / 6 < √5 := by
    have h1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (13 / 6 : ℝ) ^ 2 < 5)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 6)] at h1
  have hδ_le : δ ≤ 2 * (√5 - 2) := by dsimp [δ]; linarith
  have hsq : √(δ ^ 2 + 8 * δ) = 5 / 3 := by
    dsimp [δ]
    rw [show (1 / 3 : ℝ) ^ 2 + 8 * (1 / 3) = (5 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hρ₁_eq : ρ₁ = 2 / 3 := by dsimp [ρ₁]; rw [hsq]; dsimp [δ]; norm_num
  have ⟨_, hsup, _⟩ := mad_optimal_pricing_of_le (μ := 1) one_pos (by dsimp [δ]; norm_num) hδ_le
  change sSup {pricingRatio (ρ₁ * 1) P | P ∈ madAmbiguity 1 (δ * 1)} =
    1 + 2 * δ / (√(δ ^ 2 + 8 * δ) - 3 * δ) at hsup
  have hsup' : sSup {pricingRatio (ρ₁ * 1) P | P ∈ madAmbiguity 1 (δ * 1)} = 2 := by
    rw [hsup, hsq]; dsimp [δ]; norm_num
  have hprinted : 1 + 2 * δ / (4 * √(δ ^ 2 + 8 * δ) - 3 * δ) = 19 / 17 := by
    rw [hsq]; dsimp [δ]; norm_num
  refine ⟨hδ_le, hρ₁_eq, hsup', hprinted, ?_⟩
  rw [hsup', hprinted]; norm_num

/-! ### Conjecture 4.2 (`con:ratio`) and unconditional `p = 1, 2` verifications -/

/-- Scale-free `p`-th power dispersion inverse-tail-weight branch `1 / w₂` for `1 ≤ p`,
`0 < δ`, and `0 < ρ < 1` (feasible `ρ < 1 - δ / 2` when `p = 1`). -/
def pricingPowerInvW2 (p δ ρ : ℝ) : ℝ :=
  if p = 1 then 2 * (1 - ρ) / (2 * (1 - ρ) - δ)
  else (twoPointRight 1 (δ ^ p) (fun x : ℝ ↦ |x - 1| ^ p) ρ - ρ) / (1 - ρ)

/-- Scale-free `p`-th power dispersion conditional-expectation ratio branch `v₂ / r` for `1 ≤ p`,
`0 < δ`, and `0 < ρ < 1` (feasible `ρ < 1 - δ / 2` when `p = 1`). -/
def pricingPowerCondRatio (p δ ρ : ℝ) : ℝ :=
  if p = 1 then (2 * (1 - ρ) - δ * ρ) / (ρ * (2 * (1 - ρ) - δ))
  else twoPointRight 1 (δ ^ p) (fun x : ℝ ↦ |x - 1| ^ p) ρ / ρ

/-- **Conjecture 4.2 (`con:ratio`)**: structural transition conjecture between the intersection
price `ρ₁` (`1/w₂ = v₂/r`) and the conditional-expectation ratio minimizer `ρ₂` (`min v₂/r`) across
`1 ≤ p < 2` (with `δ < 2` and feasible domain `(0, 1 - δ / 2)` in the `p = 1` MAD boundary case,
where `ρ₁` satisfies the algebraic intersection equation on `(0, 1)` and lies in `(0, 1 - δ / 2)`
whenever `δ < 1`) and `2 ≤ p`. -/
def RatioTransitionConjecture : Prop :=
  (∀ p, 1 ≤ p → p < 2 → ∃ t > 0, (p = 1 → t < 2) ∧
    (∀ δ, 0 < δ → δ < t → ∃ ρ₁ ρ₂,
      ρ₁ ∈ Set.Ioo 0 (if p = 1 then 1 - δ / 2 else 1) ∧
      ρ₂ ∈ Set.Ioo 0 (if p = 1 then 1 - δ / 2 else 1) ∧
      pricingPowerInvW2 p δ ρ₁ = pricingPowerCondRatio p δ ρ₁ ∧
      IsMinOn (pricingPowerCondRatio p δ)
        (Set.Ioo 0 (if p = 1 then 1 - δ / 2 else 1)) ρ₂ ∧
      ρ₁ < ρ₂ ∧
      IsMinOn (fun ρ ↦ max (pricingPowerInvW2 p δ ρ) (pricingPowerCondRatio p δ ρ))
        (Set.Ioo 0 (if p = 1 then 1 - δ / 2 else 1)) ρ₁) ∧
    (∀ δ, t < δ → (p = 1 → δ < 2) → ∃ ρ₁ ρ₂,
      ρ₁ ∈ Set.Ioo 0 1 ∧
      ρ₂ ∈ Set.Ioo 0 (if p = 1 then 1 - δ / 2 else 1) ∧
      (p = 1 → 2 * ρ₁ * (1 - ρ₁) = 2 * (1 - ρ₁) - δ * ρ₁) ∧
      ((p ≠ 1 ∨ δ < 1) →
        ρ₁ ∈ Set.Ioo 0 (if p = 1 then 1 - δ / 2 else 1) ∧
        pricingPowerInvW2 p δ ρ₁ = pricingPowerCondRatio p δ ρ₁) ∧
      IsMinOn (pricingPowerCondRatio p δ)
        (Set.Ioo 0 (if p = 1 then 1 - δ / 2 else 1)) ρ₂ ∧
      ρ₂ < ρ₁ ∧
      IsMinOn (fun ρ ↦ max (pricingPowerInvW2 p δ ρ) (pricingPowerCondRatio p δ ρ))
        (Set.Ioo 0 (if p = 1 then 1 - δ / 2 else 1)) ρ₂)) ∧
  (∀ p, 2 ≤ p → ∀ δ, 0 < δ → ∃ ρ₁ ρ₂, ρ₁ ∈ Set.Ioo 0 1 ∧ ρ₂ ∈ Set.Ioo 0 1 ∧
    pricingPowerInvW2 p δ ρ₁ = pricingPowerCondRatio p δ ρ₁ ∧
    IsMinOn (pricingPowerCondRatio p δ) (Set.Ioo 0 1) ρ₂ ∧
    ρ₁ < ρ₂ ∧
    IsMinOn (fun ρ ↦ max (pricingPowerInvW2 p δ ρ) (pricingPowerCondRatio p δ ρ))
      (Set.Ioo 0 1) ρ₁)

/-- When `1 ≤ δ < 2` in the `p = 1` MAD case,
`pricingPowerInvW2 1 δ ρ < pricingPowerCondRatio 1 δ ρ` on the entire feasible interval
`(0, 1 - δ / 2)` (no feasible intersection point exists). -/
theorem mad_no_intersection_of_one_le {δ ρ : ℝ} (hδ1 : 1 ≤ δ)
    (hρ : ρ ∈ Set.Ioo 0 (1 - δ / 2)) :
    pricingPowerInvW2 1 δ ρ < pricingPowerCondRatio 1 δ ρ := by
  simp only [pricingPowerInvW2, pricingPowerCondRatio, ↓reduceIte]
  have h2ρ : 0 < 2 * (1 - ρ) - δ := by linarith [hρ.2]
  have hnum : 2 * ρ * (1 - ρ) < 2 * (1 - ρ) - δ * ρ := by
    have hdiff : (2 * (1 - ρ) - δ * ρ) - 2 * ρ * (1 - ρ) =
        2 * (1 - δ / 2 - ρ) ^ 2 + 3 * δ * (1 - δ / 2 - ρ) + δ * (δ - 1) := by ring
    have hpos : 0 < 2 * (1 - δ / 2 - ρ) ^ 2 + 3 * δ * (1 - δ / 2 - ρ) + δ * (δ - 1) := by
      have h1 : 0 < 2 * (1 - δ / 2 - ρ) ^ 2 := by positivity [sub_pos.mpr hρ.2]
      have h2 : 0 ≤ 3 * δ * (1 - δ / 2 - ρ) := by nlinarith [hδ1, hρ.2]
      have h3 : 0 ≤ δ * (δ - 1) := by nlinarith [hδ1]
      linarith
    linarith
  have hdiff : 2 * (1 - ρ) / (2 * (1 - ρ) - δ) =
      (2 * ρ * (1 - ρ)) / (ρ * (2 * (1 - ρ) - δ)) := by
    rw [show 2 * ρ * (1 - ρ) = ρ * (2 * (1 - ρ)) by ring, mul_div_mul_left _ _ hρ.1.ne']
  rw [hdiff]
  exact div_lt_div_of_pos_right hnum (mul_pos hρ.1 h2ρ)

/-- Unconditional verification of the `p = 1` transition in `con:ratio` at `t(1) = 2 * (√5 - 2)`
for feasible MAD regimes (`0 < δ < 2`). -/
theorem mad_pricing_ratio_transition_at_p_one {δ : ℝ} (hδ0 : 0 < δ) :
    let ρ₁ := (4 + δ - √(δ ^ 2 + 8 * δ)) / 4
    let ρ₂ := (2 - δ) / (2 + δ)
    (δ < 2 * (√5 - 2) → ρ₁ < ρ₂) ∧ (2 * (√5 - 2) < δ → ρ₂ < ρ₁) := by
  intro ρ₁ ρ₂
  have h2p : 0 < 2 + δ := by linarith
  have h_equiv : (4 + δ - √(δ ^ 2 + 8 * δ)) / 4 - (2 - δ) / (2 + δ) =
      ((δ ^ 2 + 10 * δ) - (2 + δ) * √(δ ^ 2 + 8 * δ)) / (4 * (2 + δ)) := by
    field_simp [h2p.ne']; ring
  have h_id : (δ ^ 2 + 10 * δ) ^ 2 - ((2 + δ) * √(δ ^ 2 + 8 * δ)) ^ 2 =
      8 * δ * (δ ^ 2 + 8 * δ - 4) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h4_diff :
      (δ ^ 2 + 8 * δ < 4 ↔ δ < 2 * (√5 - 2)) ∧
      (4 < δ ^ 2 + 8 * δ ↔ 2 * (√5 - 2) < δ) := by
    have hsq20 : (δ + 4) ^ 2 - 20 = δ ^ 2 + 8 * δ - 4 := by ring
    constructor
    · rw [show δ < 2 * (√5 - 2) ↔ δ + 4 < 2 * √5 by constructor <;> intro h <;> linarith]
      constructor <;> intro h
      · have hsq : (δ + 4) ^ 2 < (2 * √5) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
        exact (sq_lt_sq₀ (by linarith) (by positivity)).mp hsq
      · have hsq := pow_lt_pow_left₀ h (by linarith) two_ne_zero
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
    · rw [show 2 * (√5 - 2) < δ ↔ 2 * √5 < δ + 4 by constructor <;> intro h <;> linarith]
      constructor <;> intro h
      · have hsq : (2 * √5) ^ 2 < (δ + 4) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
        exact (sq_lt_sq₀ (by positivity) (by linarith)).mp hsq
      · have hsq := pow_lt_pow_left₀ h (by positivity) two_ne_zero
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
  have hpos_left : 0 < δ ^ 2 + 10 * δ := by positivity
  constructor
  · intro hlt
    have hlt4 : δ ^ 2 + 8 * δ < 4 := h4_diff.1.mpr hlt
    have hsq_lt : (δ ^ 2 + 10 * δ) ^ 2 < ((2 + δ) * √(δ ^ 2 + 8 * δ)) ^ 2 := by
      have hneg : 8 * δ * (δ ^ 2 + 8 * δ - 4) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith [h_id]
    have hlt_num := (sq_lt_sq₀ hpos_left.le (by positivity)).mp hsq_lt
    have hneg_num : δ ^ 2 + 10 * δ - (2 + δ) * √(δ ^ 2 + 8 * δ) < 0 := by linarith
    have : ρ₁ - ρ₂ < 0 := by
      dsimp [ρ₁, ρ₂]; rw [h_equiv]
      exact div_neg_of_neg_of_pos hneg_num (by positivity)
    linarith
  · intro hgt
    have hgt4 : 4 < δ ^ 2 + 8 * δ := h4_diff.2.mpr hgt
    have hlt_sq : ((2 + δ) * √(δ ^ 2 + 8 * δ)) ^ 2 < (δ ^ 2 + 10 * δ) ^ 2 := by
      have hpos : 0 < 8 * δ * (δ ^ 2 + 8 * δ - 4) :=
        mul_pos (by positivity) (by linarith)
      linarith [h_id]
    have hgt_num : 0 < δ ^ 2 + 10 * δ - (2 + δ) * √(δ ^ 2 + 8 * δ) := by
      have h1 := (sq_lt_sq₀ (by positivity) hpos_left.le).mp hlt_sq
      linarith
    have : 0 < ρ₁ - ρ₂ := by
      dsimp [ρ₁, ρ₂]; rw [h_equiv]
      exact div_pos hgt_num (by positivity)
    linarith

private lemma mad_candidates_props {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    let ρ₁ := (4 + δ - √(δ ^ 2 + 8 * δ)) / 4
    let ρ₂ := (2 - δ) / (2 + δ)
    ρ₁ ∈ Set.Ioo 0 1 ∧
      ρ₂ ∈ Set.Ioo 0 (1 - δ / 2) ∧
      2 * ρ₁ * (1 - ρ₁) = 2 * (1 - ρ₁) - δ * ρ₁ ∧
      (δ < 1 → ρ₁ ∈ Set.Ioo 0 (1 - δ / 2) ∧
        pricingPowerInvW2 1 δ ρ₁ = pricingPowerCondRatio 1 δ ρ₁) ∧
      IsMinOn (pricingPowerCondRatio 1 δ) (Set.Ioo 0 (1 - δ / 2)) ρ₂ := by
  intro ρ₁ ρ₂
  obtain ⟨hquad, hρ₁_pos, hρ₁_lt1⟩ := mad_rho_sq_identity hδ0
  change 2 * ρ₁ ^ 2 - (4 + δ) * ρ₁ + 2 = 0 at hquad
  change 0 < ρ₁ at hρ₁_pos
  change ρ₁ < 1 at hρ₁_lt1
  have hcross : 2 * ρ₁ * (1 - ρ₁) = 2 * (1 - ρ₁) - δ * ρ₁ := by
    have hdiff : 2 * ρ₁ * (1 - ρ₁) - (2 * (1 - ρ₁) - δ * ρ₁) =
        -(2 * ρ₁ ^ 2 - (4 + δ) * ρ₁ + 2) := by ring
    linarith
  have h2m_pos : 0 < 2 - δ := by linarith
  have h2p_pos : 0 < 2 + δ := by linarith
  have hρ₂_pos : 0 < ρ₂ := div_pos h2m_pos h2p_pos
  have hρ₂_lt : ρ₂ < 1 - δ / 2 := by
    rw [show 1 - δ / 2 = (2 - δ) / 2 by ring]
    exact div_lt_div_of_pos_left h2m_pos two_pos (by linarith)
  have hinter_lt1 : δ < 1 → ρ₁ ∈ Set.Ioo 0 (1 - δ / 2) ∧
      pricingPowerInvW2 1 δ ρ₁ = pricingPowerCondRatio 1 δ ρ₁ := by
    intro hδ1
    have h3δ_lt_sqrt : 3 * δ < √(δ ^ 2 + 8 * δ) := by
      have h1 := Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hδ0, hδ1] :
        (3 * δ) ^ 2 < δ ^ 2 + 8 * δ)
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hρ₁_lt : ρ₁ < 1 - δ / 2 := by dsimp [ρ₁]; linarith
    have h2ρ_pos : 0 < 2 * (1 - ρ₁) - δ := by linarith
    refine ⟨⟨hρ₁_pos, hρ₁_lt⟩, ?_⟩
    simp only [pricingPowerInvW2, pricingPowerCondRatio, ↓reduceIte]
    field_simp [hρ₁_pos.ne', h2ρ_pos.ne']
    linarith [hcross]
  have hmin2 : IsMinOn (pricingPowerCondRatio 1 δ) (Set.Ioo 0 (1 - δ / 2)) ρ₂ := by
    have hg_val : ∀ ρ ∈ Set.Ioo 0 (1 - δ / 2),
        (2 * (1 - ρ) - δ * ρ) / (ρ * (2 * (1 - ρ) - δ)) - (1 + 8 * δ / (2 - δ) ^ 2) =
          2 * ((2 + δ) * ρ - (2 - δ)) ^ 2 / (ρ * (2 * (1 - ρ) - δ) * (2 - δ) ^ 2) := by
      intro ρ hρ
      have hρ0 : ρ ≠ 0 := hρ.1.ne'
      have h2ρ : 2 * (1 - ρ) - δ ≠ 0 := by linarith [hρ.2]
      field_simp [hρ0, h2ρ, h2m_pos.ne']; ring
    rw [isMinOn_iff]
    intro ρ hρ
    simp only [pricingPowerCondRatio, ↓reduceIte]
    have h0 := hg_val ρ₂ ⟨hρ₂_pos, hρ₂_lt⟩
    rw [show (2 + δ) * ρ₂ - (2 - δ) = 0 by
      dsimp [ρ₂]; rw [mul_div_cancel₀ _ h2p_pos.ne', sub_self], zero_pow two_ne_zero,
      mul_zero, zero_div] at h0
    have hden : 0 < ρ * (2 * (1 - ρ) - δ) * (2 - δ) ^ 2 :=
      mul_pos (mul_pos hρ.1 (by linarith [hρ.2])) (sq_pos_of_pos h2m_pos)
    have hnn : 0 ≤ 2 * ((2 + δ) * ρ - (2 - δ)) ^ 2 / (ρ * (2 * (1 - ρ) - δ) * (2 - δ) ^ 2) :=
      div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hden.le
    linarith [hg_val ρ hρ]
  exact ⟨⟨hρ₁_pos, hρ₁_lt1⟩, ⟨hρ₂_pos, hρ₂_lt⟩, hcross, hinter_lt1, hmin2⟩

/-- Full unconditional verification of the `p = 1` branch of `RatioTransitionConjecture`. -/
theorem mad_pricing_ratio_transition_at_p_one_conj :
    ∃ t > 0, t < 2 ∧
      (∀ δ, 0 < δ → δ < t → ∃ ρ₁ ρ₂,
        ρ₁ ∈ Set.Ioo 0 (1 - δ / 2) ∧ ρ₂ ∈ Set.Ioo 0 (1 - δ / 2) ∧
        pricingPowerInvW2 1 δ ρ₁ = pricingPowerCondRatio 1 δ ρ₁ ∧
        IsMinOn (pricingPowerCondRatio 1 δ) (Set.Ioo 0 (1 - δ / 2)) ρ₂ ∧
        ρ₁ < ρ₂ ∧
        IsMinOn (fun ρ ↦ max (pricingPowerInvW2 1 δ ρ) (pricingPowerCondRatio 1 δ ρ))
          (Set.Ioo 0 (1 - δ / 2)) ρ₁) ∧
      (∀ δ, t < δ → δ < 2 → ∃ ρ₁ ρ₂,
        ρ₁ ∈ Set.Ioo 0 1 ∧ ρ₂ ∈ Set.Ioo 0 (1 - δ / 2) ∧
        2 * ρ₁ * (1 - ρ₁) = 2 * (1 - ρ₁) - δ * ρ₁ ∧
        (δ < 1 → ρ₁ ∈ Set.Ioo 0 (1 - δ / 2) ∧
          pricingPowerInvW2 1 δ ρ₁ = pricingPowerCondRatio 1 δ ρ₁) ∧
        IsMinOn (pricingPowerCondRatio 1 δ) (Set.Ioo 0 (1 - δ / 2)) ρ₂ ∧
        ρ₂ < ρ₁ ∧
        IsMinOn (fun ρ ↦ max (pricingPowerInvW2 1 δ ρ) (pricingPowerCondRatio 1 δ ρ))
          (Set.Ioo 0 (1 - δ / 2)) ρ₂) := by
  have ht_pos : 0 < 2 * (√5 - 2) := by
    have h1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) ^ 2 < 5)
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h1
    linarith
  have ht_lt : 2 * (√5 - 2) < 2 := by
    have h1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) < 3 ^ 2)
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at h1
    linarith
  have ht_lt1 : 2 * (√5 - 2) < 1 := by
    have h1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) < (5 / 2) ^ 2)
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)] at h1
    linarith
  have hmax_eq : ∀ δ ρ, 0 ≤ δ → ρ ∈ Set.Ioo 0 (1 - δ / 2) →
      max (pricingPowerInvW2 1 δ ρ) (pricingPowerCondRatio 1 δ ρ) =
        sSup {pricingRatio (ρ * 1) P | P ∈ madAmbiguity 1 (δ * 1)} := by
    intro δ ρ hδ0 hρ
    simp only [pricingPowerInvW2, pricingPowerCondRatio, ↓reduceIte]
    exact (mad_sSup_pricingRatio_eq one_pos hδ0 hρ.1 hρ.2).symm
  refine ⟨2 * (√5 - 2), ht_pos, ht_lt, ?_, ?_⟩
  · intro δ hδ0 hδ_lt
    have hδ2 : δ < 2 := hδ_lt.trans ht_lt
    have hδ1 : δ < 1 := hδ_lt.trans ht_lt1
    obtain ⟨_, hρ₂_mem, _, hinter_lt1, hmin2⟩ := mad_candidates_props hδ0 hδ2
    obtain ⟨hρ₁_mem, hinter⟩ := hinter_lt1 hδ1
    obtain ⟨_, _, hmin1⟩ := mad_optimal_pricing_of_le (μ := 1) one_pos hδ0 hδ_lt.le
    rw [isMinOn_iff] at hmin1
    refine ⟨_, _, hρ₁_mem, hρ₂_mem, hinter, hmin2,
      (mad_pricing_ratio_transition_at_p_one hδ0).1 hδ_lt, ?_⟩
    rw [isMinOn_iff]
    intro ρ hρ
    rw [hmax_eq δ _ hδ0.le hρ₁_mem, hmax_eq δ ρ hδ0.le hρ]
    exact hmin1 ρ hρ
  · intro δ hδ_gt hδ2
    have hδ0 : 0 < δ := ht_pos.trans hδ_gt
    obtain ⟨hρ₁_mem1, hρ₂_mem, hcross, hinter_lt1, hmin2⟩ := mad_candidates_props hδ0 hδ2
    obtain ⟨_, _, hmin2'⟩ := mad_optimal_pricing_of_ge (μ := 1) one_pos hδ_gt.le hδ2
    rw [isMinOn_iff] at hmin2'
    refine ⟨_, _, hρ₁_mem1, hρ₂_mem, hcross, hinter_lt1, hmin2,
      (mad_pricing_ratio_transition_at_p_one hδ0).2 hδ_gt, ?_⟩
    rw [isMinOn_iff]
    intro ρ hρ
    rw [hmax_eq δ _ hδ0.le hρ₂_mem, hmax_eq δ ρ hδ0.le hρ]
    exact hmin2' ρ hρ

/-- Full unconditional verification of the `p = 2` (mean-variance) specialization of
`RatioTransitionConjecture`: for every `δ > 0`, `ρ₁ < ρ₂` unconditionally on `(0, 1)`. -/
theorem variance_pricing_ratio_transition_at_p_two {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₁ ρ₂, ρ₁ ∈ Set.Ioo 0 1 ∧ ρ₂ ∈ Set.Ioo 0 1 ∧
      pricingPowerInvW2 2 δ ρ₁ = pricingPowerCondRatio 2 δ ρ₁ ∧
      IsMinOn (pricingPowerCondRatio 2 δ) (Set.Ioo 0 1) ρ₂ ∧
      ρ₁ < ρ₂ ∧
      IsMinOn (fun ρ ↦ max (pricingPowerInvW2 2 δ ρ) (pricingPowerCondRatio 2 δ ρ))
        (Set.Ioo 0 1) ρ₁ := by
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  have hφ : IsAssPhi 1 (fun x : ℝ ↦ (x - 1) ^ 2) := by
    have heq : (fun x : ℝ ↦ (x - 1) ^ 2) = fun x : ℝ ↦ |x - 1| ^ (2 : ℝ) := by
      ext x; rw [← sq_abs (x - 1), ← Real.rpow_natCast]; norm_num
    exact heq ▸ isAssPhi_rpow_sub 1 one_lt_two
  have h_rpow_eq : (fun x : ℝ ↦ |x - 1| ^ (2 : ℝ)) = fun x : ℝ ↦ (x - 1) ^ 2 := by
    ext x; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hv₂_eq : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      twoPointRight 1 (δ ^ (2 : ℝ)) (fun x : ℝ ↦ |x - 1| ^ (2 : ℝ)) ρ = 1 + δ ^ 2 / (1 - ρ) := by
    intro ρ hρ
    rw [h_rpow_eq]
    have hpow2 : (δ ^ (2 : ℝ) : ℝ) = δ ^ 2 := by norm_cast
    rw [hpow2]
    refine twoPointRight_eq_of_eq hφ (by simpa using sq_pos_of_pos hδ) hρ.2
      (by linarith [div_pos (sq_pos_of_pos hδ) (sub_pos.mpr hρ.2)]) ?_
    set v₂ := 1 + δ ^ 2 / (1 - ρ)
    have h1 : 1 - ρ ≠ 0 := (sub_pos.mpr hρ.2).ne'
    have hv₂_sub_1 : v₂ - 1 = δ ^ 2 / (1 - ρ) := by dsimp [v₂]; ring
    have hv₂_sub_r : v₂ - ρ = ((1 - ρ) ^ 2 + δ ^ 2) / (1 - ρ) := by
      dsimp [v₂]; field_simp [h1]; ring
    have hden : (1 - ρ) ^ 2 + δ ^ 2 ≠ 0 := by positivity
    rw [twoPointDispersion_apply, twoPointWeight₁_apply, twoPointWeight₂_apply,
      hv₂_sub_1, hv₂_sub_r]
    field_simp [h1, hden]; ring
  have h_invW2_eq : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      pricingPowerInvW2 2 δ ρ = 1 + δ ^ 2 / (1 - ρ) ^ 2 := by
    intro ρ hρ
    simp only [pricingPowerInvW2, h2ne1, ↓reduceIte]
    rw [hv₂_eq ρ hρ]
    field_simp [(sub_pos.mpr hρ.2).ne']; ring
  have h_cond_eq : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      pricingPowerCondRatio 2 δ ρ = (1 + δ ^ 2 / (1 - ρ)) / ρ := by
    intro ρ hρ
    simp only [pricingPowerCondRatio, h2ne1, ↓reduceIte]
    rw [hv₂_eq ρ hρ]
  obtain ⟨ρ₁, ⟨hρ₁_pos, hρ₁_lt, hρ₁_int⟩, _⟩ :=
    existsUnique_variance_pricing_intersection one_pos hδ
  have hρ₁_mem : ρ₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ₁_pos, hρ₁_lt⟩
  let s := √(δ ^ 2 + 1) + δ
  let ρ₂ := 1 + δ ^ 2 - δ * √(δ ^ 2 + 1)
  have hsq : (√(δ ^ 2 + 1)) ^ 2 = δ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hρ₂_pos : 0 < ρ₂ := by
    dsimp [ρ₂]
    have hsq_lt : (δ * √(δ ^ 2 + 1)) ^ 2 < (1 + δ ^ 2) ^ 2 := by
      rw [mul_pow, hsq]; nlinarith [sq_nonneg δ]
    have h1 := sq_lt_sq.mp hsq_lt
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h1
    linarith
  have hρ₂_lt : ρ₂ < 1 := by
    dsimp [ρ₂]
    have hlt : δ < √(δ ^ 2 + 1) := by
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg δ) (by linarith : δ ^ 2 < δ ^ 2 + 1)
      rwa [Real.sqrt_sq hδ.le] at h1
    nlinarith [hδ]
  have hρ₂_mem : ρ₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ₂_pos, hρ₂_lt⟩
  have hdiff_id : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      (1 + δ ^ 2 / (1 - ρ)) / ρ - s ^ 2 = (s * (1 - ρ) - δ) ^ 2 / (ρ * (1 - ρ)) := by
    intro ρ hρ
    have hs2 : s ^ 2 - 1 = 2 * δ * s := by
      dsimp [s]; nlinarith [hsq]
    field_simp [hρ.1.ne', (sub_pos.mpr hρ.2).ne']
    ring_nf
    rw [show s ^ 2 = 1 + 2 * δ * s by linarith [hs2]]
    ring
  have hs_at_ρ₂ : s * (1 - ρ₂) - δ = 0 := by
    dsimp [s, ρ₂]; nlinarith [hsq]
  have hmin_right : IsMinOn (fun r ↦ (1 + δ ^ 2 / (1 - r)) / r) (Set.Ioo 0 1) ρ₂ := by
    rw [isMinOn_iff]
    intro ρ hρ
    have h0 := hdiff_id ρ₂ hρ₂_mem
    rw [hs_at_ρ₂, zero_pow two_ne_zero, zero_div] at h0
    have h1 := hdiff_id ρ hρ
    have hnn : 0 ≤ (s * (1 - ρ) - δ) ^ 2 / (ρ * (1 - ρ)) :=
      div_nonneg (sq_nonneg _) (mul_pos hρ.1 (sub_pos.mpr hρ.2)).le
    linarith
  have hmin_cond : IsMinOn (pricingPowerCondRatio 2 δ) (Set.Ioo 0 1) ρ₂ := by
    rw [isMinOn_iff] at hmin_right ⊢
    intro ρ hρ
    rw [h_cond_eq ρ₂ hρ₂_mem, h_cond_eq ρ hρ]
    exact hmin_right ρ hρ
  have hlt12 : ρ₁ < ρ₂ :=
    variance_pricing_intersection_lt_right_minimizer one_pos hδ hρ₁_pos hρ₁_lt hρ₁_int
      hmin_right hρ₂_mem
  have ⟨hmin_var, _⟩ := isMinOn_variance_pricing_intersection one_pos hδ hρ₁_pos hρ₁_lt hρ₁_int
  rw [isMinOn_iff] at hmin_var
  refine ⟨ρ₁, ρ₂, hρ₁_mem, hρ₂_mem, ?_, hmin_cond, hlt12, ?_⟩
  · rw [h_invW2_eq ρ₁ hρ₁_mem, h_cond_eq ρ₁ hρ₁_mem]; exact hρ₁_int
  · rw [isMinOn_iff]
    intro ρ hρ
    rw [h_invW2_eq ρ₁ hρ₁_mem, h_cond_eq ρ₁ hρ₁_mem,
      h_invW2_eq ρ hρ, h_cond_eq ρ hρ,
      ← variance_sSup_pricingRatio_eq hδ hρ₁_pos hρ₁_lt,
      ← variance_sSup_pricingRatio_eq hδ hρ.1 hρ.2]
    exact hmin_var ρ hρ

end Papers.arxiv_2409_17962
