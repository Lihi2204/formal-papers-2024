module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14723.OneDimLongRangeLower
public import Papers.arxiv_2405_14723.Theorem1Part1AndRedWins

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Competing 1D Long-Range Growth: Upper Bound (`thm:1d long-range`) & Three-Phase Corollary

Formalizes the stochastic monotonicity inequalities, deterministic two-wall blocking barrier,
upper bound of Theorem `thm:1d long-range`, and three-phase classification `thm:1d three phases`
from `arxiv-2405.14723` (*Competing deterministic growth models in two dimensions*, Janko Gravner
and David Sivakoff) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Two-color stochastic monotonicity (`TwoColorStochasticMonotonicity`)**:
   - `growthMeasure_real_eventuallyRed_mono_right`,
     `growthMeasure_real_eventuallyBlue_anti_right`,
     `growthMeasure_real_eventuallyBlue_mono_left`,
     `growthMeasure_real_eventuallyRed_anti_left`: monotone coupling of `(p, q)` via
     `blueFirstCombine`, independent sprinkling, and color-swap duality.
   - `growthMeasure_real_eventuallyBlue_erase_zero_left`,
     `growthMeasure_real_eventuallyBlue_erase_zero_right`,
     `growthMeasure_real_eventuallyRed_erase_zero_left`,
     `growthMeasure_real_eventuallyRed_erase_zero_right`: `(0, 0)` neighborhood invariance.
2. **Deterministic two-wall upper barrier (`OneDimUpperBarrier`)**:
   - `not_eventuallyBlue_of_oneDim_walls`: `τ`-column red walls in `[xPlusLo, xPlusLo + τ - 1]`
     and `[xMinusLo, xMinusLo + τ - 1]` protected from `ρ` consecutive blue rows and an initial
     blue-free axis segment `[-M_G, M_G] × {0}` prevent `(0, 0)` from becoming blue.
3. **Probabilistic upper bound and main theorems (`OneDimLongRangeUpperAndThreePhases`)**:
   - `oneDimLongRange_upper_lt_one`, `oneDimLongRange_upper_tendsto_zero`: upper bound of
     `thm:1d long-range` for arbitrary `1 ≤ ρ`, `1 ≤ τ`, and `r > 0`.
   - `thm_1d_long_range`: full bundled statement of `thm:1d long-range`.
   - `thm_1d_three_phases`: full three-phase classification (`q ≪ p ^ γ`,
     `p ^ γ ≪ q ≪ p ^ (1 / γ')`, and `p ^ (1 / γ') ≪ q`) for `F ≤ nhdsWithin 0 (Ioi 0)`.
   - `exists_oneDimLongRangeUpper_nonvacuity_witness`: explicit non-vacuity and sharpness witness.

## Source correspondence

Corresponds to `main.tex` (Section 1, lines 276-300; Section 4,
lines 1147-1213), generalized from `r = 1` to arbitrary `r > 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14723

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

section TwoColorStochasticMonotonicity

private lemma measurable_or_boolConfig :
    Measurable (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ fun z ↦ u.1 z || u.2 z) := by
  let f : Bool × Bool → Bool := fun b ↦ b.1 || b.2
  change Measurable (fun u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) ↦ fun z ↦ f (u.1 z, u.2 z))
  exact measurable_pi_iff.mpr fun z ↦ (measurable_of_countable f).comp
    (((measurable_pi_apply z).comp measurable_fst).prodMk
      ((measurable_pi_apply z).comp measurable_snd))

private lemma growthMeasure_real_le_of_blueFirst_mono {p q₁ q₂ : ℝ} (hp : 0 ≤ p) (hq₁ : 0 ≤ q₁)
    (hq₁₂ : q₁ ≤ q₂) (hpq₂ : p + q₂ ≤ 1)
    (S : Set ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool))) (hmS : MeasurableSet S)
    (hmono : ∀ (βB βR₁ βR₂ coin : ℤ × ℤ → Bool), (∀ z, βR₁ z ≤ βR₂ z) →
      (blueFirstCombine βB βR₁, coin) ∈ S → (blueFirstCombine βB βR₂, coin) ∈ S) :
    (growthMeasure p q₁).real S ≤ (growthMeasure p q₂).real S := by
  rcases eq_or_lt_of_le (by linarith : p ≤ 1) with rfl | hp1
  · have hq10 : q₁ = 0 := by linarith
    have hq20 : q₂ = 0 := by linarith
    rw [hq10, hq20]
  · have h1p : 0 < 1 - p := sub_pos.mpr hp1
    let pU : unitInterval := ⟨p, hp, hp1.le⟩
    let q₁'U : unitInterval := ⟨q₁ / (1 - p), div_nonneg hq₁ h1p.le,
      (div_le_one h1p).mpr (by linarith)⟩
    let q₂'U : unitInterval := ⟨q₂ / (1 - p), div_nonneg (hq₁.trans hq₁₂) h1p.le,
      (div_le_one h1p).mpr (by linarith)⟩
    have hq'le : q₁'U ≤ q₂'U := div_le_div_of_nonneg_right hq₁₂ h1p.le
    rcases eq_or_lt_of_le (q₁'U.2.2) with hq1'_eq | hq1'_lt
    · have hq1_eq : q₁ = 1 - p := (div_eq_one_iff_eq h1p.ne').mp hq1'_eq
      have hq2_eq : q₁ = q₂ := le_antisymm hq₁₂ (by linarith)
      rw [hq2_eq]
    · let μB := bernoulliHomMeasure (ℤ × ℤ) pU
      let μR₁ := bernoulliHomMeasure (ℤ × ℤ) q₁'U
      let μR₂ := bernoulliHomMeasure (ℤ × ℤ) q₂'U
      let μS := bernoulliHomMeasure (ℤ × ℤ) (sprinklingProb q₁'U q₂'U)
      let M := (μB.prod (μR₁.prod μS)).prod fairCoinMeasure
      let orFn : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) → ℤ × ℤ → Bool := fun u z ↦ u.1 z || u.2 z
      let comb : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) →
          (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) := fun v ↦ (blueFirstCombine v.1.1 v.1.2, v.2)
      let π₁ : ((ℤ × ℤ → Bool) × ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool))) × (ℤ × ℤ → Bool) →
          ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) :=
        Prod.map (Prod.map id Prod.fst) id
      let π₂ : ((ℤ × ℤ → Bool) × ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool))) × (ℤ × ℤ → Bool) →
          ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) :=
        Prod.map (Prod.map id orFn) id
      have hm_comb : Measurable comb :=
        (measurable_blueFirstCombine.comp measurable_fst).prodMk measurable_snd
      have hm_or : Measurable orFn := measurable_or_boolConfig
      have hm_π₁ : Measurable π₁ :=
        (measurable_id.prodMap measurable_fst).prodMap measurable_id
      have hm_π₂ : Measurable π₂ := (measurable_id.prodMap hm_or).prodMap measurable_id
      have hmap₁ : M.map (comb ∘ π₁) = growthMeasure p q₁ := by
        have hfst : (μR₁.prod μS).map Prod.fst = μR₁ := by simp [Measure.map_fst_prod]
        have hπ₁ : M.map π₁ = (μB.prod μR₁).prod fairCoinMeasure := by
          dsimp only [M, π₁]
          rw [← Measure.map_prod_map _ _ (measurable_id.prodMap measurable_fst) measurable_id,
            ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
            Measure.map_id, hfst]
        rw [← Measure.map_map hm_comb hm_π₁, hπ₁]
        exact map_blueFirstCombine_prod_eq_growthMeasure hp1 rfl rfl
      have hmap₂ : M.map (comb ∘ π₂) = growthMeasure p q₂ := by
        have hspr : (μR₁.prod μS).map orFn = μR₂ := by
          dsimp only [μR₁, μS, μR₂, orFn]
          rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def]
          exact map_snd_sprinklingMap_bernoulliProdMeasure fun _ ↦
            add_one_sub_mul_sprinklingProb hq'le hq1'_lt
        have hπ₂ : M.map π₂ = (μB.prod μR₂).prod fairCoinMeasure := by
          dsimp only [M, π₂]
          rw [← Measure.map_prod_map _ _ (measurable_id.prodMap hm_or) measurable_id,
            ← Measure.map_prod_map _ _ measurable_id hm_or, Measure.map_id, Measure.map_id, hspr]
        rw [← Measure.map_map hm_comb hm_π₂, hπ₂]
        exact map_blueFirstCombine_prod_eq_growthMeasure hp1 rfl rfl
      rw [← hmap₁, map_measureReal_apply (hm_comb.comp hm_π₁) hmS,
        ← hmap₂, map_measureReal_apply (hm_comb.comp hm_π₂) hmS]
      refine measureReal_mono (fun w hw ↦ ?_) (measure_ne_top M _)
      exact hmono w.1.1 w.1.2.1 (orFn w.1.2) w.2
        (fun z ↦ by cases h1 : w.1.2.1 z <;> cases h2 : w.1.2.2 z <;> simp [orFn, h1, h2]) hw

/-- Monotonicity of `eventuallyRed` probability in the red density `q` for fixed blue density `p`:
if `0 ≤ p`, `0 ≤ q₁ ≤ q₂`, and `p + q₂ ≤ 1`, then increasing `q` increases
`(growthMeasure p q).real {u | eventuallyRed B R r u.1 u.2 x}`. -/
theorem growthMeasure_real_eventuallyRed_mono_right (B R : Finset (ℤ × ℤ)) {r p q₁ q₂ : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq₁ : 0 ≤ q₁) (hq₁₂ : q₁ ≤ q₂) (hpq₂ : p + q₂ ≤ 1)
    (x : ℤ × ℤ) :
    (growthMeasure p q₁).real {u | eventuallyRed B R r u.1 u.2 x} ≤
      (growthMeasure p q₂).real {u | eventuallyRed B R r u.1 u.2 x} :=
  growthMeasure_real_le_of_blueFirst_mono hp hq₁ hq₁₂ hpq₂ _
    (measurableSet_eventuallyRed B R hr x) fun βB _ _ _ hle hw ↦
      eventuallyRed_mono_config (blueFirstCombine_mono_right βB hle) hw

/-- Antitonicity of `eventuallyBlue` probability in `q` for fixed blue density `p`:
if `0 ≤ p`, `0 ≤ q₁ ≤ q₂`, and `p + q₂ ≤ 1`, then increasing `q` decreases
`(growthMeasure p q).real {u | eventuallyBlue B R r u.1 u.2 x}`. -/
theorem growthMeasure_real_eventuallyBlue_anti_right (B R : Finset (ℤ × ℤ)) {r p q₁ q₂ : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hq₁ : 0 ≤ q₁) (hq₁₂ : q₁ ≤ q₂) (hpq₂ : p + q₂ ≤ 1)
    (x : ℤ × ℤ) :
    (growthMeasure p q₂).real {u | eventuallyBlue B R r u.1 u.2 x} ≤
      (growthMeasure p q₁).real {u | eventuallyBlue B R r u.1 u.2 x} := by
  let EB : Set ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) := {u | eventuallyBlue B R r u.1 u.2 x}
  have hm_EB : MeasurableSet EB := measurableSet_eventuallyBlue B R hr x
  have hc : (growthMeasure p q₁).real EBᶜ ≤ (growthMeasure p q₂).real EBᶜ :=
    growthMeasure_real_le_of_blueFirst_mono hp hq₁ hq₁₂ hpq₂ EBᶜ hm_EB.compl
      fun βB _ _ _ hle hnot h2 ↦
        hnot (eventuallyBlue_anti_config (blueFirstCombine_mono_right βB hle) h2)
  have := isProbabilityMeasure_growthMeasure hp hq₁ (by linarith)
  have := isProbabilityMeasure_growthMeasure hp (hq₁.trans hq₁₂) hpq₂
  rw [probReal_compl_eq_one_sub hm_EB, probReal_compl_eq_one_sub hm_EB] at hc
  linarith

/-- Monotonicity of `eventuallyBlue` probability in `p` for fixed red density `q`:
if `0 ≤ p₁ ≤ p₂`, `0 ≤ q`, and `p₂ + q ≤ 1`, then increasing `p` increases
`(growthMeasure p q).real {u | eventuallyBlue B R r u.1 u.2 x}`. -/
theorem growthMeasure_real_eventuallyBlue_mono_left (B R : Finset (ℤ × ℤ)) {r p₁ p₂ q : ℝ}
    (hr : 0 < r) (hp₁ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hq : 0 ≤ q) (hpq₂ : p₂ + q ≤ 1)
    (x : ℤ × ℤ) :
    (growthMeasure p₁ q).real {u | eventuallyBlue B R r u.1 u.2 x} ≤
      (growthMeasure p₂ q).real {u | eventuallyBlue B R r u.1 u.2 x} := by
  rw [growthMeasure_real_eventuallyBlue_eq_colorSwap B R hr hp₁ hq (by linarith) x,
    growthMeasure_real_eventuallyBlue_eq_colorSwap B R hr (hp₁.trans hp₁₂) hq (by linarith) x]
  exact growthMeasure_real_eventuallyRed_mono_right (R.image Prod.swap) (B.image Prod.swap)
    (one_div_pos.mpr hr) hq hp₁ hp₁₂ (by linarith) x.swap

/-- Antitonicity of `eventuallyRed` probability in the blue density `p` for fixed red density `q`:
if `0 ≤ p₁ ≤ p₂`, `0 ≤ q`, and `p₂ + q ≤ 1`, then increasing `p` decreases
`(growthMeasure p q).real {u | eventuallyRed B R r u.1 u.2 x}`. -/
theorem growthMeasure_real_eventuallyRed_anti_left (B R : Finset (ℤ × ℤ)) {r p₁ p₂ q : ℝ}
    (hr : 0 < r) (hp₁ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hq : 0 ≤ q) (hpq₂ : p₂ + q ≤ 1)
    (x : ℤ × ℤ) :
    (growthMeasure p₂ q).real {u | eventuallyRed B R r u.1 u.2 x} ≤
      (growthMeasure p₁ q).real {u | eventuallyRed B R r u.1 u.2 x} := by
  rw [growthMeasure_real_eventuallyRed_eq_colorSwap B R hr hp₁ hq (by linarith) x,
    growthMeasure_real_eventuallyRed_eq_colorSwap B R hr (hp₁.trans hp₁₂) hq (by linarith) x]
  exact growthMeasure_real_eventuallyBlue_anti_right (R.image Prod.swap) (B.image Prod.swap)
    (one_div_pos.mpr hr) hq hp₁ hp₁₂ (by linarith) x.swap

/-- Erasing `(0, 0)` from `B` preserves the `growthMeasure` probability of `eventuallyBlue`. -/
theorem growthMeasure_real_eventuallyBlue_erase_zero_left (B R : Finset (ℤ × ℤ))
    (r p q : ℝ) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | eventuallyBlue (B.erase (0, 0)) R r u.1 u.2 x} =
      (growthMeasure p q).real {u | eventuallyBlue B R r u.1 u.2 x} := by
  congr 2; ext u; simp only [eventuallyBlue_def, stateAt_erase_zero_left]

/-- Erasing `(0, 0)` from `R` preserves the `growthMeasure` probability of `eventuallyBlue`. -/
theorem growthMeasure_real_eventuallyBlue_erase_zero_right (B R : Finset (ℤ × ℤ))
    (r p q : ℝ) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | eventuallyBlue B (R.erase (0, 0)) r u.1 u.2 x} =
      (growthMeasure p q).real {u | eventuallyBlue B R r u.1 u.2 x} := by
  congr 2; ext u; simp only [eventuallyBlue_def, stateAt_erase_zero_right]

/-- Erasing `(0, 0)` from `B` preserves the `growthMeasure` probability of `eventuallyRed`. -/
theorem growthMeasure_real_eventuallyRed_erase_zero_left (B R : Finset (ℤ × ℤ))
    (r p q : ℝ) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | eventuallyRed (B.erase (0, 0)) R r u.1 u.2 x} =
      (growthMeasure p q).real {u | eventuallyRed B R r u.1 u.2 x} := by
  congr 2; ext u; simp only [eventuallyRed_def, stateAt_erase_zero_left]

/-- Erasing `(0, 0)` from `R` preserves the `growthMeasure` probability of `eventuallyRed`. -/
theorem growthMeasure_real_eventuallyRed_erase_zero_right (B R : Finset (ℤ × ℤ))
    (r p q : ℝ) (x : ℤ × ℤ) :
    (growthMeasure p q).real {u | eventuallyRed B (R.erase (0, 0)) r u.1 u.2 x} =
      (growthMeasure p q).real {u | eventuallyRed B R r u.1 u.2 x} := by
  congr 2; ext u; simp only [eventuallyRed_def, stateAt_erase_zero_right]

end TwoColorStochasticMonotonicity

section OneDimUpperBarrier

private lemma isChain_horizNbhd_bounds' (τ : ℕ) :
    ∀ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
      γ.IsChain (fun a b ↦ a - b ∈ horizNbhd τ) →
      (∀ z ∈ γ, z.2 = (γ.getLast hγ).2) ∧
        |(γ.head hγ).1 - (γ.getLast hγ).1| ≤ ((γ.length - 1 : ℕ) : ℤ) * (τ : ℤ)
  | [], hγ, _ => absurd rfl hγ
  | [a], _, _ => by
    refine ⟨fun z hz ↦ ?_, by simp⟩
    rw [List.mem_singleton] at hz; subst hz; simp
  | a :: b :: rest, _, hch => by
    rw [List.isChain_cons_cons] at hch
    have hstep := mem_horizNbhd_iff.mp hch.1
    have ih := isChain_horizNbhd_bounds' τ (b :: rest) (List.cons_ne_nil b rest) hch.2
    have hlast : (a :: b :: rest).getLast (List.cons_ne_nil a _) =
        (b :: rest).getLast (List.cons_ne_nil b rest) := rfl
    have hhead_b : (b :: rest).head (List.cons_ne_nil b rest) = b := rfl
    rw [hhead_b] at ih
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · rw [hlast]
      rcases List.mem_cons.mp hz with rfl | hz'
      · have hb_snd := ih.1 b List.mem_cons_self
        simp only [Prod.snd_sub] at hstep; omega
      · exact ih.1 z hz'
    · rw [List.head_cons, hlast]
      simp only [Prod.fst_sub] at hstep
      have h1 : |a.1 - b.1| ≤ (τ : ℤ) := abs_le.mpr ⟨hstep.1, hstep.2.1⟩
      have htri : |a.1 - ((b :: rest).getLast (List.cons_ne_nil b rest)).1| ≤
          |a.1 - b.1| + |b.1 - ((b :: rest).getLast (List.cons_ne_nil b rest)).1| := by
        simpa [sub_eq_add_neg, add_assoc] using
          abs_sub_le a.1 b.1 (((b :: rest).getLast (List.cons_ne_nil b rest)).1)
      have hcast : (((a :: b :: rest).length - 1 : ℕ) : ℤ) * (τ : ℤ) =
          (((b :: rest).length - 1 : ℕ) : ℤ) * (τ : ℤ) + (τ : ℤ) := by
        rw [show (a :: b :: rest).length - 1 = (b :: rest).length - 1 + 1 by simp]
        push_cast; ring
      rw [hcast]; linarith [ih.2]

private lemma no_blue_in_horizNbhd_of_row_safe {R : Finset (ℤ × ℤ)} {τ T : ℕ} {r : ℝ}
    (hr : 0 < r) {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {u v : ℤ}
    (hrow : ∀ u₀ : ℤ, |u₀ - u| ≤ ((T + 1 : ℕ) : ℤ) * (τ : ℤ) → ω (u₀, v) ≠ .blue)
    {s : ℝ} (hs0 : 0 ≤ s) (hsT : ⌊s⌋₊ ≤ T) {b : ℤ × ℤ} (hb : b ∈ horizNbhd τ) :
    stateAt (horizNbhd τ) R r ω coin s ((u, v) + b) ≠ .blue := fun hblue ↦ by
  obtain ⟨γ, hγ, hhead, hlast, hch, hlen, _⟩ :=
    exists_blue_chain_of_stateAt_eq_blue hr hs0 hblue
  obtain ⟨h2, h1⟩ := isChain_horizNbhd_bounds' τ γ hγ hch
  have hbm := mem_horizNbhd_iff.mp hb
  have hz2 : (γ.head hγ).2 = v := by rw [h2 _ (List.head_mem hγ), hlast]; simp [hbm.2.2]
  have hz1 : |(γ.head hγ).1 - (u + b.1)| ≤ ((T : ℕ) : ℤ) * (τ : ℤ) := by
    rw [hlast] at h1; simp only [Prod.fst_add] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_trans hlen hsT) (Nat.cast_nonneg τ))
  have hb1 : |b.1| ≤ (τ : ℤ) := abs_le.mpr ⟨hbm.1, hbm.2.1⟩
  have htri : |(γ.head hγ).1 - u| ≤ |(γ.head hγ).1 - (u + b.1)| + |b.1| := by
    rw [show (γ.head hγ).1 - u = ((γ.head hγ).1 - (u + b.1)) + b.1 by ring]; exact abs_add_le _ _
  have hbd : |(γ.head hγ).1 - u| ≤ ((T + 1 : ℕ) : ℤ) * (τ : ℤ) := by push_cast; linarith
  exact hrow ((γ.head hγ).1) hbd
    ((Prod.ext rfl hz2.symm : ((γ.head hγ).1, v) = γ.head hγ) ▸ hhead)

private lemma vert_red_reach_in_nbhd {ρ τ Y W : ℕ} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool) {x : ℤ} {y : ℕ} (hy : y ≤ Y)
    (hW : (⌊(Y : ℝ) * r⌋₊ + 1) * τ ≤ W) (hred : ω (x, (y : ℤ)) = .red)
    (hrow0 : ∀ u : ℤ, |u - x| ≤ (W : ℤ) → ω (u, 0) ≠ .blue)
    (hnoStrip : ∀ k : ℕ, k + ρ ≤ Y + 1 → ¬ ∀ i ∈ Finset.range ρ,
      ∃ u : ℤ, |u - x| ≤ (W : ℤ) ∧ ω (u, ((k + i : ℕ) : ℤ)) = .blue) :
    ∃ m : ℕ, m ≤ Y ∧
      stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin ((m : ℝ) * r) (x, 0) = .red := by
  let hasBlue : ℕ → Prop := fun v ↦ ∃ u : ℤ, |u - x| ≤ (W : ℤ) ∧ ω (u, (v : ℤ)) = .blue
  have haux : ∀ d v : ℕ, v ≤ y → y - v = d → (v = y ∨ ¬ hasBlue v) →
      ∃ m : ℕ, m ≤ d ∧
        stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin ((m : ℝ) * r) (x, (v : ℤ)) = .red := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro v hv _ hv_ok
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · exact ⟨0, le_rfl, by rw [show v = y by omega]; simpa [stateAt_zero] using hred⟩
      · have hv_lt : v < y := by omega
        have hnbv : ¬ hasBlue v := hv_ok.resolve_left hv_lt.ne
        have hnext : ∃ v' : ℕ, v < v' ∧ v' ≤ y ∧ v' - v ≤ ρ ∧
            (v' = y ∨ ¬ hasBlue v') := by
          by_cases hyρ : y ≤ v + ρ
          · exact ⟨y, hv_lt, le_rfl, by omega, Or.inl rfl⟩
          · have hns := hnoStrip (v + 1) (by omega)
            push Not at hns; rcases hns with ⟨i, hi, hnbi⟩
            rw [Finset.mem_range] at hi
            exact ⟨v + 1 + i, by omega, by omega, by omega,
              Or.inr fun ⟨u, hu, hbu⟩ ↦ hnbi u hu hbu⟩
        rcases hnext with ⟨v', _, hv'_y, hstep_le, hv'_ok⟩
        obtain ⟨m', hm'_le, hm'_red⟩ := ih (y - v') (by omega) v' hv'_y rfl hv'_ok
        refine ⟨m' + 1, by omega, ?_⟩
        have hs_lt : (m' : ℝ) * r < ((m' + 1 : ℕ) : ℝ) * r :=
          (mul_lt_mul_iff_left₀ hr).mpr (by exact_mod_cast Nat.lt_succ_self m')
        let dy : ℤ × ℤ := (0, (v' : ℤ) - (v : ℤ))
        have hdy_mem : dy ∈ vertNbhd ρ := by
          rw [mem_vertNbhd_iff]
          exact ⟨rfl, show -(ρ : ℤ) ≤ (v' : ℤ) - (v : ℤ) by omega,
            show (v' : ℤ) - (v : ℤ) ≤ (ρ : ℤ) by omega⟩
        have hxy_eq : (x, (v : ℤ)) + dy = (x, (v' : ℤ)) := by ext <;> simp [dy]
        refine stateAt_eq_red_of_no_blue_step hr (Nat.succ_pos m') hs_lt le_rfl hdy_mem
          (hxy_eq ▸ hm'_red) (fun hb ↦ hnbv ⟨x, by simp, hb⟩) fun b hb s' hs0 hs' ↦ ?_
        have hs'_le : s' ≤ (Y : ℝ) * r := le_trans hs'.le (mul_le_mul_of_nonneg_right
          (by exact_mod_cast show m' + 1 ≤ Y by omega) hr.le)
        exact no_blue_in_horizNbhd_of_row_safe hr (T := ⌊(Y : ℝ) * r⌋₊)
          (fun u₀ hu₀ hbu ↦ hnbv ⟨u₀, le_trans hu₀ (by exact_mod_cast hW), hbu⟩)
          hs0 (Nat.floor_mono hs'_le) hb
  obtain ⟨m, hm_le, hm_red⟩ := haux y 0 (Nat.zero_le y) (Nat.sub_zero y)
    (Or.inr fun ⟨u, hu, hbu⟩ ↦ hrow0 u hu hbu)
  exact ⟨m, hm_le.trans hy, hm_red⟩

private lemma oneDim_wall_cols_red {ρ τ Y M_G : ℕ} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool) (xLo : ℤ)
    (hxLo_G : -(M_G : ℤ) ≤ xLo - (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ))
    (hxHi_G : xLo + (τ : ℤ) - 1 + (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ) ≤ (M_G : ℤ))
    (hG : ∀ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ), ω (u, 0) ≠ .blue)
    (hH : (∀ j ∈ Finset.range τ, ∃ y ≤ Y, ω (xLo + (j : ℤ), (y : ℤ)) = .red) ∧
      ∀ k : ℕ, k + ρ ≤ Y + 1 → ¬ ∀ i ∈ Finset.range ρ,
        ∃ u ∈ Finset.Icc (xLo - (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ))
          (xLo + (τ : ℤ) - 1 + (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ)),
          ω (u, ((k + i : ℕ) : ℤ)) = .blue) :
    ∀ j ∈ Finset.range τ, ∃ m ≤ Y,
      stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin ((m : ℝ) * r) (xLo + (j : ℤ), 0) = .red := by
  let W : ℕ := (⌊(Y : ℝ) * r⌋₊ + 1) * τ
  intro j hj
  obtain ⟨y, hy, hred⟩ := hH.1 j hj
  have hj_lt : (j : ℤ) < (τ : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
  have hsub : ∀ u : ℤ, |u - (xLo + (j : ℤ))| ≤ (W : ℤ) →
      u ∈ Finset.Icc (xLo - (W : ℤ)) (xLo + (τ : ℤ) - 1 + (W : ℤ)) := fun u hu ↦ by
    rw [abs_le] at hu; rw [Finset.mem_Icc]; omega
  refine vert_red_reach_in_nbhd hr coin hy (le_rfl : W ≤ W) hred
    (fun u hu ↦ hG u (Finset.Icc_subset_Icc hxLo_G hxHi_G (hsub u hu))) fun k hk hstrip ↦ ?_
  exact hH.2 k hk fun i hi ↦ let ⟨u, hu, hbu⟩ := hstrip i hi; ⟨u, hsub u hu, hbu⟩

private lemma isChain_trapped_between_walls {τ : ℕ} {xMinusLo xPlusLo : ℤ}
    (hxPlus : 1 ≤ xPlusLo) (hxMinus : xMinusLo + (τ : ℤ) ≤ 0) :
    ∀ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
      γ.IsChain (fun a b ↦ |a.1 - b.1| ≤ (τ : ℤ)) →
      γ.getLast hγ = (0, 0) →
      (∀ z ∈ γ, ¬ (xPlusLo ≤ z.1 ∧ z.1 ≤ xPlusLo + (τ : ℤ) - 1)) →
      (∀ z ∈ γ, ¬ (xMinusLo ≤ z.1 ∧ z.1 ≤ xMinusLo + (τ : ℤ) - 1)) →
      xMinusLo + (τ : ℤ) ≤ (γ.head hγ).1 ∧ (γ.head hγ).1 ≤ xPlusLo - 1
  | [], hγ, _, _, _, _ => absurd rfl hγ
  | [a], _, _, hlast, _, _ => by
    rw [List.getLast_singleton] at hlast; rw [List.head_singleton, hlast]; omega
  | a :: b :: rest, _, hch, hlast, hnoP, hnoM => by
    rw [List.isChain_cons_cons] at hch
    have ih := isChain_trapped_between_walls hxPlus hxMinus (b :: rest)
      (List.cons_ne_nil b rest) hch.2 hlast
      (fun z hz ↦ hnoP z (List.mem_cons_of_mem a hz))
      (fun z hz ↦ hnoM z (List.mem_cons_of_mem a hz))
    rw [List.head_cons] at ih ⊢
    have hstep := abs_le.mp hch.1
    have hP := hnoP a List.mem_cons_self
    have hM := hnoM a List.mem_cons_self
    omega

/-- Deterministic 1D two-wall upper barrier (`main.tex`, lines 1148-1172): if `[-M_G, M_G] × {0}`
has no initial `.blue` sites, and both `[xPlusLo, xPlusLo + τ - 1]` (to the right of `0`) and
`[xMinusLo, xMinusLo + τ - 1]` (to the left of `0`) contain an initial `.red` site in each of the
`τ` columns below height `Y` with no `ρ` consecutive `.blue` rows across width `W` on `[0, Y]`,
then `(0, 0)` is never eventually `.blue`. -/
theorem not_eventuallyBlue_of_oneDim_walls {ρ τ Y M_G xPlusLo : ℕ}
    {r : ℝ} (hr : 0 < r) {xMinusLo : ℤ} (hxPlus : 1 ≤ xPlusLo)
    (hxMinus : xMinusLo + (τ : ℤ) ≤ 0)
    (hxPlusMG : xPlusLo + τ - 1 + (⌊(Y : ℝ) * r⌋₊ + 1) * τ ≤ M_G)
    (hxMinusMG : -(M_G : ℤ) ≤ xMinusLo - (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ))
    (hWMG : (⌊(Y : ℝ) * r⌋₊ + 1) * τ ≤ M_G)
    {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool)
    (hG : ∀ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ), ω (u, 0) ≠ .blue)
    (hHPlus : (∀ j ∈ Finset.range τ,
        ∃ y ≤ Y, ω ((xPlusLo : ℤ) + (j : ℤ), (y : ℤ)) = .red) ∧
      ∀ k : ℕ, k + ρ ≤ Y + 1 → ¬ ∀ i ∈ Finset.range ρ,
        ∃ u ∈ Finset.Icc ((xPlusLo : ℤ) - (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ))
          ((xPlusLo : ℤ) + (τ : ℤ) - 1 + (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ)),
          ω (u, ((k + i : ℕ) : ℤ)) = .blue)
    (hHMinus : (∀ j ∈ Finset.range τ,
        ∃ y ≤ Y, ω (xMinusLo + (j : ℤ), (y : ℤ)) = .red) ∧
      ∀ k : ℕ, k + ρ ≤ Y + 1 → ¬ ∀ i ∈ Finset.range ρ,
        ∃ u ∈ Finset.Icc (xMinusLo - (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ))
          (xMinusLo + (τ : ℤ) - 1 + (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ)),
          ω (u, ((k + i : ℕ) : ℤ)) = .blue) :
    ¬ eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r ω coin (0, 0) := by
  let W : ℕ := (⌊(Y : ℝ) * r⌋₊ + 1) * τ
  have hW_int : (W : ℤ) ≤ (M_G : ℤ) := by exact_mod_cast hWMG
  have hPlus_int : ((xPlusLo + τ - 1 + W : ℕ) : ℤ) ≤ (M_G : ℤ) := by exact_mod_cast hxPlusMG
  have hPlus_ge1 : 1 ≤ xPlusLo + τ := le_add_of_le_of_nonneg hxPlus (Nat.zero_le _)
  have hPlusRed := oneDim_wall_cols_red (ρ := ρ) hr coin (xPlusLo : ℤ)
    (by dsimp only [W] at hW_int; omega)
    (by dsimp only [W] at hPlus_int; rw [Nat.cast_add, Nat.cast_sub hPlus_ge1] at hPlus_int
        push_cast at hPlus_int; exact hPlus_int) hG hHPlus
  have hMinusRed := oneDim_wall_cols_red (ρ := ρ) hr coin xMinusLo
    hxMinusMG (by dsimp only [W] at hW_int; omega) hG hHMinus
  intro ⟨t, ht, hblue⟩
  obtain ⟨γ, hγ, hhead, hlast, hch, _, _, _, _, _, _, hnoRed⟩ :=
    exists_blue_chain_of_stateAt_eq_blue hr ht hblue
  have hrow0 : ∀ z ∈ γ, z.2 = 0 := fun z hz ↦ by
    rw [(isChain_horizNbhd_bounds' τ γ hγ hch).1 z hz, hlast]
  have hnoWall (xLo : ℤ) (hRed : ∀ j ∈ Finset.range τ, ∃ m ≤ Y,
      stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin ((m : ℝ) * r) (xLo + (j : ℤ), 0) = .red) :
      ∀ z ∈ γ, ¬ (xLo ≤ z.1 ∧ z.1 ≤ xLo + (τ : ℤ) - 1) := fun z hz ⟨h1, h2⟩ ↦ by
    let j : ℕ := (z.1 - xLo).toNat
    obtain ⟨m, _, hm⟩ := hRed j (Finset.mem_range.mpr (by omega))
    have hz_eq : (xLo + (j : ℤ), 0) = z := by
      ext <;> [dsimp only [j]; skip] <;> [omega; exact (hrow0 z hz).symm]
    exact hnoRed.2 z hz ((m : ℝ) * r) (hz_eq ▸ hm)
  have htrap := isChain_trapped_between_walls (by exact_mod_cast hxPlus) hxMinus γ hγ
    (hch.imp fun _ _ huv ↦ by
      have hm := mem_horizNbhd_iff.mp huv; simp only [Prod.fst_sub] at hm; exact abs_le.mpr
        ⟨hm.1, hm.2.1⟩) hlast (hnoWall (xPlusLo : ℤ) hPlusRed) (hnoWall xMinusLo hMinusRed)
  have hhead_G : (γ.head hγ).1 ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ) := Finset.mem_Icc.mpr
    ⟨by have : (0 : ℤ) ≤ (τ : ℤ) := Int.natCast_nonneg τ; omega,
     by exact_mod_cast show (γ.head hγ).1 ≤ (M_G : ℤ) by omega⟩
  exact hG (γ.head hγ).1 hhead_G
    ((Prod.ext rfl (hrow0 (γ.head hγ) (List.head_mem hγ)) :
      γ.head hγ = ((γ.head hγ).1, 0)) ▸ hhead)

end OneDimUpperBarrier

section OneDimLongRangeUpperAndThreePhases

private lemma half_le_floor_of_one_le {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  by_cases hlt : x < 2
  · exact le_trans (by linarith) (by exact_mod_cast Nat.floor_pos.mpr hx : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ))
  · linarith [(Nat.lt_floor_add_one x).le]

private lemma one_sub_half_mul_le_one_sub_pow' (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hnp : (n : ℝ) * p ≤ 1) : (n : ℝ) * p / 2 ≤ 1 - (1 - p) ^ n := by
  have hquad : (1 - p) ^ n ≤ 1 - (n : ℝ) * p + ((n : ℝ) * p) ^ 2 / 2 := by
    clear hnp; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp1),
        show 0 ≤ p ^ 2 / 2 + p * ((n : ℝ) * p) ^ 2 / 2 by positivity,
        show (1 - ((n + 1 : ℕ) : ℝ) * p + (((n + 1 : ℕ) : ℝ) * p) ^ 2 / 2) - (1 - p) *
            (1 - (n : ℝ) * p + ((n : ℝ) * p) ^ 2 / 2) =
          p ^ 2 / 2 + p * ((n : ℝ) * p) ^ 2 / 2 by push_cast; ring]
  have hsq : ((n : ℝ) * p) ^ 2 ≤ (n : ℝ) * p := by nlinarith [mul_nonneg (Nat.cast_nonneg n) hp0]
  linarith

private abbrev uBSigma (S : Set (ℤ × ℤ)) : MeasurableSpace (ℤ × ℤ → Bool) :=
  TauCeti.Probability.blockSigma (fun z (β : ℤ × ℤ → Bool) ↦ β z) S

private lemma uMeasurableSet_coord_true {S : Set (ℤ × ℤ)} {z : ℤ × ℤ} (hz : z ∈ S) :
    MeasurableSet[uBSigma S] ((fun β : ℤ × ℤ → Bool ↦ β z) ⁻¹' {true}) :=
  (measurableSet_singleton true).preimage
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun w (β : ℤ × ℤ → Bool) ↦ β w) hz)

private lemma uMeasurableSet_bSigma_row (xLo xHi y : ℤ) :
    MeasurableSet[uBSigma {z : ℤ × ℤ | z.2 = y}]
      {β : ℤ × ℤ → Bool | ∃ x ∈ Finset.Icc xLo xHi, β (x, y) = false} :=
  (show {β : ℤ × ℤ → Bool | ∃ x ∈ Finset.Icc xLo xHi, β (x, y) = false} =
      ⋃ x ∈ Finset.Icc xLo xHi,
        (fun β : ℤ × ℤ → Bool ↦ β (x, y)) ⁻¹' {false} by ext; simp) ▸
    @Finset.measurableSet_biUnion _ _ (uBSigma {z : ℤ × ℤ | z.2 = y}) _ _ fun x _ ↦
      (measurableSet_singleton false).preimage
        (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun w (β : ℤ × ℤ → Bool) ↦ β w) (show (x, y) ∈ {z : ℤ × ℤ | z.2 = y} from rfl))

private noncomputable def noBlueStripRect (xLo xHi : ℤ) (Y ρ : ℕ) : Set (ℤ × ℤ → Bool) :=
  (⋃ k ∈ Finset.range (Y + 2 - ρ), ⋂ row ∈ Finset.Ico k (k + ρ),
    {ηB | ∃ u ∈ Finset.Icc xLo xHi, ηB (u, (row : ℤ)) = false})ᶜ

private lemma measurableSet_noBlueStripRect (xLo xHi : ℤ) (Y ρ : ℕ) :
    MeasurableSet (noBlueStripRect xLo xHi Y ρ) := by
  refine (Finset.measurableSet_biUnion _ fun _ _ ↦
    Finset.measurableSet_biInter _ fun row _ ↦ ?_).compl
  rw [show {ηB : ℤ × ℤ → Bool | ∃ u ∈ Finset.Icc xLo xHi, ηB (u, (row : ℤ)) = false} =
      ⋃ u ∈ Finset.Icc xLo xHi,
        (fun ηB : ℤ × ℤ → Bool ↦ ηB (u, (row : ℤ))) ⁻¹' {false} by ext; simp]
  exact Finset.measurableSet_biUnion _ fun u _ ↦
    (measurableSet_singleton false).preimage (measurable_pi_apply (u, (row : ℤ)))

private lemma bernoulliHomMeasure_noBlueStripRect_compl_le (p'U : unitInterval)
    {xLo xHi : ℤ} {L Y ρ : ℕ} (hρ : 1 ≤ ρ) (hcard_le : (Finset.Icc xLo xHi).card ≤ L) :
    (bernoulliHomMeasure (ℤ × ℤ) p'U).real (noBlueStripRect xLo xHi Y ρ)ᶜ ≤
      ((Y + 1 : ℕ) : ℝ) * ((L : ℝ) * (1 - (p'U : ℝ))) ^ ρ := by
  let μ := bernoulliHomMeasure (ℤ × ℤ) p'U
  let rowEv : ℕ → Set (ℤ × ℤ → Bool) := fun row ↦
    {ηB | ∃ u ∈ Finset.Icc xLo xHi, ηB (u, (row : ℤ)) = false}
  have hrow_le (row : ℕ) : μ.real (rowEv row) ≤ (L : ℝ) * (1 - (p'U : ℝ)) := by
    rw [show rowEv row = ⋃ u ∈ Finset.Icc xLo xHi,
        {ηB : ℤ × ℤ → Bool | ηB (u, (row : ℤ)) = false} by ext; simp [rowEv]]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    dsimp only [μ]; simp_rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false]
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sub_nonneg.mpr p'U.2.2)
  have hind := bernoulliHomMeasure_iIndepSet_of_disjoint p'U
    (fun row : ℕ ↦ {z : ℤ × ℤ | z.2 = (row : ℤ)})
    (fun i j hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (Int.ofNat.inj (hi.symm.trans hj)))
    rowEv (fun row ↦ uMeasurableSet_bSigma_row xLo xHi row)
  have hstrip_le (k : ℕ) :
      μ.real (⋂ row ∈ Finset.Ico k (k + ρ), rowEv row) ≤ ((L : ℝ) * (1 - (p'U : ℝ))) ^ ρ := by
    rw [measureReal_def, hind.meas_biInter (Finset.Ico k (k + ρ)), ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    exact (Finset.prod_le_prod₀ (s := Finset.Ico k (k + ρ)) (fun _ _ ↦ measureReal_nonneg)
      fun row _ ↦ hrow_le row).trans_eq (by rw [Finset.prod_const, Nat.card_Ico,
        Nat.add_sub_cancel_left])
  rw [show (noBlueStripRect xLo xHi Y ρ)ᶜ =
      ⋃ k ∈ Finset.range (Y + 2 - ρ), ⋂ row ∈ Finset.Ico k (k + ρ), rowEv row by
    simp [noBlueStripRect, rowEv]]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ ↦
    hstrip_le k).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast show Y + 2 - ρ ≤ Y + 1 by omega)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg L) (sub_nonneg.mpr p'U.2.2)) ρ)

private noncomputable def redWallBool (xLo : ℤ) (Y τ : ℕ) : Set (ℤ × ℤ → Bool) :=
  {βR | ∀ j ∈ Finset.range τ, ∃ y ∈ Finset.range (Y + 1), βR (xLo + (j : ℤ), (y : ℤ)) = true}

private lemma measurableSet_blockSigma_redWallBool (xLo : ℤ) (Y τ : ℕ) :
    MeasurableSet[uBSigma {z : ℤ × ℤ | xLo ≤ z.1 ∧ z.1 < xLo + (τ : ℤ)}]
      (redWallBool xLo Y τ) := by
  rw [show redWallBool xLo Y τ = ⋂ j ∈ Finset.range τ, ⋃ y ∈ Finset.range (Y + 1),
      (fun βR : ℤ × ℤ → Bool ↦ βR (xLo + (j : ℤ), (y : ℤ))) ⁻¹' {true} by
    ext βR; simp [redWallBool]]
  exact @Finset.measurableSet_biInter _ _ (uBSigma _) _ _ fun j hj ↦
    @Finset.measurableSet_biUnion _ _ (uBSigma _) _ _ fun y _ ↦
      uMeasurableSet_coord_true (by rw [Finset.mem_range] at hj; rw [Set.mem_ofPred_eq]; omega)

private lemma measurableSet_redWallBool (xLo : ℤ) (Y τ : ℕ) :
    MeasurableSet (redWallBool xLo Y τ) :=
  TauCeti.Probability.blockSigma_le _ (fun _ _ ↦ measurable_pi_apply _) _
    (measurableSet_blockSigma_redWallBool xLo Y τ)

private lemma bernoulliHomMeasure_redWallBool_eq (qU : unitInterval) (xLo : ℤ) (Y τ : ℕ) :
    (bernoulliHomMeasure (ℤ × ℤ) qU).real (redWallBool xLo Y τ) =
      (1 - (1 - (qU : ℝ)) ^ (Y + 1)) ^ τ := by
  let colEv : ℕ → Set (ℤ × ℤ → Bool) := fun j ↦
    {βR | ∃ y ∈ Finset.range (Y + 1), βR (xLo + (j : ℤ), (y : ℤ)) = true}
  have hind := bernoulliHomMeasure_iIndepSet_of_disjoint qU
    (fun j : ℕ ↦ {z : ℤ × ℤ | z.1 = xLo + (j : ℤ)})
    (fun i j hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (by
      rw [Set.mem_ofPred_eq] at hi hj; omega))
    colEv fun j ↦ by
      rw [show colEv j = ⋃ y ∈ Finset.range (Y + 1),
          (fun βR : ℤ × ℤ → Bool ↦ βR (xLo + (j : ℤ), (y : ℤ))) ⁻¹' {true} by ext; simp [colEv]]
      exact @Finset.measurableSet_biUnion _ _ (uBSigma _) _ _ fun y _ ↦
        uMeasurableSet_coord_true (show (xLo + (j : ℤ), (y : ℤ)) ∈ {z : ℤ × ℤ | z.1 = xLo + j}
          from rfl)
  have hcol_eq (j : ℕ) :
      (bernoulliHomMeasure (ℤ × ℤ) qU).real (colEv j) = 1 - (1 - (qU : ℝ)) ^ (Y + 1) := by
    let F := (Finset.range (Y + 1)).image fun y : ℕ ↦ (xLo + (j : ℤ), (y : ℤ))
    have hcard : F.card = Y + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
        have := (Prod.mk.inj h).2; omega), Finset.card_range]
    rw [show colEv j = {βR : ℤ × ℤ → Bool | ∃ z ∈ F, βR z = true} by ext; simp [colEv, F],
      bernoulliHomMeasure_real_exists_true, hcard]
  rw [show redWallBool xLo Y τ = ⋂ j ∈ Finset.range τ, colEv j by ext; simp [redWallBool, colEv],
    measureReal_def, hind.meas_biInter (Finset.range τ), ENNReal.toReal_prod]
  simp_rw [← measureReal_def, hcol_eq, Finset.prod_const, Finset.card_range]

private lemma bernoulliHomMeasure_exists_redWall_ge (qU : unitInterval) (Y τ X_blk : ℕ)
    (xLo : ℕ → ℤ) (hdisj : Pairwise fun k₁ k₂ ↦
      Disjoint {z : ℤ × ℤ | xLo k₁ ≤ z.1 ∧ z.1 < xLo k₁ + (τ : ℤ)}
        {z : ℤ × ℤ | xLo k₂ ≤ z.1 ∧ z.1 < xLo k₂ + (τ : ℤ)}) :
    1 - Real.exp (-((1 - (1 - (qU : ℝ)) ^ (Y + 1)) ^ τ) * (X_blk : ℝ)) ≤
      (bernoulliHomMeasure (ℤ × ℤ) qU).real
        (⋃ k ∈ Finset.range X_blk, redWallBool (xLo k) Y τ) := by
  let q_blk : ℝ := (1 - (1 - (qU : ℝ)) ^ (Y + 1)) ^ τ
  have hqb1 : q_blk ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr qU.2.2)
    (sub_le_self _ qU.2.1))) (sub_le_self _ (pow_nonneg (sub_nonneg.mpr qU.2.2) _))
  have hind := bernoulliHomMeasure_iIndepSet_of_disjoint qU
    (fun k : ℕ ↦ {z : ℤ × ℤ | xLo k ≤ z.1 ∧ z.1 < xLo k + (τ : ℤ)}) hdisj
    (fun k ↦ (redWallBool (xLo k) Y τ)ᶜ)
    (fun k ↦ (measurableSet_blockSigma_redWallBool (xLo k) Y τ).compl)
  rw [← sub_sub_cancel 1 ((bernoulliHomMeasure (ℤ × ℤ) qU).real _),
    ← probReal_compl_eq_one_sub (Finset.measurableSet_biUnion _ fun k _ ↦
      measurableSet_redWallBool (xLo k) Y τ)]
  refine sub_le_sub_left ?_ 1
  rw [show (⋃ k ∈ Finset.range X_blk, redWallBool (xLo k) Y τ)ᶜ =
      ⋂ k ∈ Finset.range X_blk, (redWallBool (xLo k) Y τ)ᶜ by ext; simp,
    measureReal_def, hind.meas_biInter (Finset.range X_blk), ENNReal.toReal_prod]
  simp_rw [← measureReal_def]
  rw [Finset.prod_congr rfl fun k _ ↦ (probReal_compl_eq_one_sub
    (measurableSet_redWallBool (xLo k) Y τ)).trans (by rw [bernoulliHomMeasure_redWallBool_eq]),
    Finset.prod_const, Finset.card_range]
  exact one_sub_pow_le_exp_neg hqb1 X_blk

private noncomputable def uCG (τ : ℕ) (r : ℝ) : ℝ := 6 * (1 + (τ : ℝ) * r)
private noncomputable def uCH (ρ τ : ℕ) (r : ℝ) : ℝ := 2 * (2 * (2 * (τ : ℝ) * r + 1)) ^ ρ
private noncomputable def uEps (ρ τ : ℕ) (r δ : ℝ) : ℝ := min 1 (δ / (uCG τ r + 2 * uCH ρ τ r))
private lemma uEps_pos {ρ τ : ℕ} {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) : 0 < uEps ρ τ r δ := by
  dsimp only [uEps, uCG, uCH]; positivity

private lemma oneDimLongRange_fixed_p_upper {ρ τ X_blk Y M_G : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r δ ε a p q : ℝ} (hr : 0 < r) (hp : 0 < p) (hq0 : 0 ≤ q) (hq1 : q < 1) (hpq1 : p + q ≤ 1)
    (hδ1 : δ < 1) (hε0 : 0 ≤ ε) (ha0 : 0 ≤ a)
    (hMG_bound : X_blk * τ + (⌊(Y : ℝ) * r⌋₊ + 1) * τ ≤ M_G)
    (hErr : ((2 * M_G + 1 : ℕ) : ℝ) * (p / (1 - q)) +
        2 * ((Y + 1 : ℕ) : ℝ) *
          (((2 * ((⌊(Y : ℝ) * r⌋₊ + 1) * τ) + τ : ℕ) : ℝ) * (p / (1 - q))) ^ ρ ≤ δ)
    (hX_qblk : (ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ ≤
        (1 - (1 - q) ^ (Y + 1)) ^ τ * (X_blk : ℝ)) :
    (growthMeasure p q).real
        {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} ≤
      1 - (1 - δ) * (1 - Real.exp (-(ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ)) ^ 2 := by
  let W : ℕ := (⌊(Y : ℝ) * r⌋₊ + 1) * τ
  let qU : unitInterval := ⟨q, hq0, hq1.le⟩
  let p'U : unitInterval := ⟨p / (1 - q), div_nonneg hp.le (sub_pos.mpr hq1).le,
    (div_le_one (sub_pos.mpr hq1)).mpr (by linarith)⟩
  let xPlus : ℕ → ℤ := fun k ↦ 1 + ((k * τ : ℕ) : ℤ)
  let xMinus : ℕ → ℤ := fun k ↦ -(((k + 1) * τ : ℕ) : ℤ)
  let μR := bernoulliHomMeasure (ℤ × ℤ) qU
  let μB := bernoulliHomMeasure (ℤ × ℤ) (unitInterval.symm p'U)
  let G_ηB : Set (ℤ × ℤ → Bool) :=
    {ηB | ∀ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ), ηB (u, 0) = true}
  let goodηB : ℕ × ℕ → Set (ℤ × ℤ → Bool) := fun k ↦
    G_ηB ∩ noBlueStripRect (xPlus k.1 - (W : ℤ)) (xPlus k.1 + (τ : ℤ) - 1 + (W : ℤ)) Y ρ ∩
      noBlueStripRect (xMinus k.2 - (W : ℤ)) (xMinus k.2 + (τ : ℤ) - 1 + (W : ℤ)) Y ρ
  have hmG : MeasurableSet G_ηB := by
    rw [show G_ηB = ⋂ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ),
        (fun ηB : ℤ × ℤ → Bool ↦ ηB (u, 0)) ⁻¹' {true} by ext; simp [G_ηB]]
    exact Finset.measurableSet_biInter _ fun u _ ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply (u, 0))
  have hm_good (k : ℕ × ℕ) : MeasurableSet (goodηB k) :=
    (hmG.inter (measurableSet_noBlueStripRect _ _ Y ρ)).inter
      (measurableSet_noBlueStripRect _ _ Y ρ)
  have hμB_good (k : ℕ × ℕ) : 1 - δ ≤ μB.real (goodηB k) := by
    have hGc : μB.real G_ηBᶜ ≤ ((2 * M_G + 1 : ℕ) : ℝ) * (p / (1 - q)) := by
      have hcard : (Finset.Icc (-(M_G : ℤ)) (M_G : ℤ)).card = 2 * M_G + 1 := by
        rw [Int.card_Icc]; omega
      rw [show G_ηBᶜ = ⋃ u ∈ Finset.Icc (-(M_G : ℤ)) (M_G : ℤ),
          {ηB : ℤ × ℤ → Bool | ηB (u, 0) = false} by ext; simp [G_ηB, and_assoc]]
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      dsimp only [μB]; simp_rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false,
        unitInterval.coe_symm_eq, sub_sub_cancel]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hstrip_bd (xLo : ℤ) : μB.real
        (noBlueStripRect (xLo - (W : ℤ)) (xLo + (τ : ℤ) - 1 + (W : ℤ)) Y ρ)ᶜ ≤
        ((Y + 1 : ℕ) : ℝ) * (((2 * W + τ : ℕ) : ℝ) * (p / (1 - q))) ^ ρ := by
      have hcard :
          (Finset.Icc (xLo - (W : ℤ)) (xLo + (τ : ℤ) - 1 + (W : ℤ))).card ≤ 2 * W + τ := by
        rw [Int.card_Icc]; omega
      simpa only [unitInterval.coe_symm_eq, sub_sub_cancel] using
        bernoulliHomMeasure_noBlueStripRect_compl_le (unitInterval.symm p'U) (Y := Y) hρ hcard
    have hsub : (goodηB k)ᶜ ⊆ G_ηBᶜ ∪
        (noBlueStripRect (xPlus k.1 - (W : ℤ)) (xPlus k.1 + (τ : ℤ) - 1 + (W : ℤ)) Y ρ)ᶜ ∪
        (noBlueStripRect (xMinus k.2 - (W : ℤ)) (xMinus k.2 + (τ : ℤ) - 1 + (W : ℤ)) Y ρ)ᶜ :=
      fun _ h ↦ by simp only [goodηB, Set.mem_compl_iff, Set.mem_inter_iff,
        Set.mem_union] at h ⊢; tauto
    have hcompl : μB.real (goodηB k)ᶜ ≤ δ := (measureReal_mono hsub).trans (by
      linarith [hstrip_bd (xPlus k.1), hstrip_bd (xMinus k.2),
        measureReal_union_le (μ := μB)
          (G_ηBᶜ ∪ (noBlueStripRect (xPlus k.1 - (W : ℤ))
            (xPlus k.1 + (τ : ℤ) - 1 + (W : ℤ)) Y ρ)ᶜ)
          (noBlueStripRect (xMinus k.2 - (W : ℤ)) (xMinus k.2 + (τ : ℤ) - 1 + (W : ℤ)) Y ρ)ᶜ,
        measureReal_union_le (μ := μB) G_ηBᶜ
          (noBlueStripRect (xPlus k.1 - (W : ℤ)) (xPlus k.1 + (τ : ℤ) - 1 + (W : ℤ)) Y ρ)ᶜ])
    rw [probReal_compl_eq_one_sub (hm_good k)] at hcompl; linarith
  let L : List (ℕ × ℕ) := (Finset.range X_blk ×ˢ Finset.range X_blk).toList
  let F_red : ℕ × ℕ → Set (ℤ × ℤ → Bool) := fun k ↦
    redWallBool (xPlus k.1) Y τ ∩ redWallBool (xMinus k.2) Y τ
  have hprod := prod_measureReal_exists_mem_ge μR μB F_red goodηB (sub_nonneg.mpr hδ1.le) L
    Set.univ MeasurableSet.univ
    (fun k _ ↦ (measurableSet_redWallBool _ Y τ).inter (measurableSet_redWallBool _ Y τ))
    (fun k _ ↦ hm_good k) (fun k _ ↦ hμB_good k)
  let E_P : Set (ℤ × ℤ → Bool) := ⋃ k ∈ Finset.range X_blk, redWallBool (xPlus k) Y τ
  let E_M : Set (ℤ × ℤ → Bool) := ⋃ k ∈ Finset.range X_blk, redWallBool (xMinus k) Y τ
  have hUnion_eq : Set.univ ∩ ⋃ k ∈ L, F_red k = E_P ∩ E_M := by
    ext βR; simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_iUnion, L,
      Finset.mem_toList, Finset.mem_product, Finset.mem_range, F_red, E_P, E_M, exists_prop]
    exact ⟨fun ⟨⟨k₁, k₂⟩, ⟨hk₁, hk₂⟩, h1, h2⟩ ↦ ⟨⟨k₁, hk₁, h1⟩, ⟨k₂, hk₂, h2⟩⟩,
      fun ⟨⟨k₁, hk₁, h1⟩, ⟨k₂, hk₂, h2⟩⟩ ↦ ⟨(k₁, k₂), ⟨hk₁, hk₂⟩, h1, h2⟩⟩
  have hEP_m : MeasurableSet[uBSigma {z : ℤ × ℤ | 1 ≤ z.1}] E_P :=
    @Finset.measurableSet_biUnion _ _ (uBSigma _) _ _ fun k _ ↦
      TauCeti.Probability.blockSigma_mono (fun z hz ↦ by
        rw [Set.mem_ofPred_eq] at hz ⊢; dsimp only [xPlus] at hz; omega) _
        (measurableSet_blockSigma_redWallBool (xPlus k) Y τ)
  have hEM_m : MeasurableSet[uBSigma {z : ℤ × ℤ | z.1 ≤ -1}] E_M :=
    @Finset.measurableSet_biUnion _ _ (uBSigma _) _ _ fun k _ ↦
      TauCeti.Probability.blockSigma_mono (fun z hz ↦ by
        rw [Set.mem_ofPred_eq] at hz ⊢; dsimp only [xMinus] at hz
        have : τ ≤ (k + 1) * τ := Nat.le_mul_of_pos_left τ (Nat.succ_pos k)
        omega) _ (measurableSet_blockSigma_redWallBool (xMinus k) Y τ)
  have hInd_PM : μR.real (E_P ∩ E_M) = μR.real E_P * μR.real E_M := by
    have hZ : iIndepFun (fun z (βR : ℤ × ℤ → Bool) ↦ βR z) μR := by
      dsimp only [μR]; rw [bernoulliHomMeasure_def]
      exact iIndepFun_eval_bernoulliProdMeasure (fun _ ↦ qU)
    have hind := (TauCeti.Probability.indep_blockSigma_of_disjoint hZ
      (fun z ↦ measurable_pi_apply z) (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Set.mem_ofPred_eq] at h1 h2; omega)).indepSet_of_measurableSet hEP_m hEM_m
    rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  have hdisj_of (xLo : ℕ → ℤ) (hsep : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
      xLo k₁ + (τ : ℤ) ≤ xLo k₂ ∨ xLo k₂ + (τ : ℤ) ≤ xLo k₁) :
      Pairwise fun k₁ k₂ ↦
        Disjoint {z : ℤ × ℤ | xLo k₁ ≤ z.1 ∧ z.1 < xLo k₁ + (τ : ℤ)}
          {z : ℤ × ℤ | xLo k₂ ≤ z.1 ∧ z.1 < xLo k₂ + (τ : ℤ)} := fun k₁ k₂ hne ↦
    Set.disjoint_left.mpr fun z h1 h2 ↦ by
      rw [Set.mem_ofPred_eq] at h1 h2
      rcases lt_or_gt_of_ne hne with h | h
      · rcases hsep k₁ k₂ h with hs | hs <;> omega
      · rcases hsep k₂ k₁ h with hs | hs <;> omega
  have hdisjP := hdisj_of xPlus fun k₁ k₂ h ↦ Or.inl (by
    dsimp only [xPlus]; push_cast; nlinarith [show (1 : ℤ) ≤ τ by omega])
  have hdisjM := hdisj_of xMinus fun k₁ k₂ h ↦ Or.inr (by
    dsimp only [xMinus]; push_cast; nlinarith [show (1 : ℤ) ≤ τ by omega])
  have hExp_le : Real.exp (-((1 - (1 - (qU : ℝ)) ^ (Y + 1)) ^ τ) * (X_blk : ℝ)) ≤
      Real.exp (-(ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ) :=
    Real.exp_le_exp.mpr (by dsimp only [qU]; linarith)
  have hEP_ge : 1 - Real.exp (-(ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ) ≤ μR.real E_P :=
    (sub_le_sub_left hExp_le 1).trans (bernoulliHomMeasure_exists_redWall_ge qU Y τ X_blk xPlus
      hdisjP)
  have hEM_ge : 1 - Real.exp (-(ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ) ≤ μR.real E_M :=
    (sub_le_sub_left hExp_le 1).trans (bernoulliHomMeasure_exists_redWall_ge qU Y τ X_blk xMinus
      hdisjM)
  have h01 : 0 ≤ 1 - Real.exp (-(ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)))
  have hE_prod_ge : (1 - δ) * (1 - Real.exp (-(ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ)) ^ 2 ≤
      (μR.prod μB).real {u | u.1 ∈ Set.univ ∧ ∃ k ∈ L, u.1 ∈ F_red k ∧ u.2 ∈ goodηB k} := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hδ1.le)) hprod
    rw [hUnion_eq, hInd_PM, sq]; exact mul_le_mul hEP_ge hEM_ge h01 measureReal_nonneg
  let comb : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) →
      (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) := fun w ↦ (redFirstNoBlueCombine w.1.1 w.1.2, w.2)
  let BlueEv : Set ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) :=
    {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}
  have hBlue_eq : (growthMeasure p q).real BlueEvᶜ =
      ((μR.prod μB).prod fairCoinMeasure).real (comb ⁻¹' BlueEvᶜ) := by
    rw [← map_redFirstNoBlueCombine_prod_eq_growthMeasure (qU := qU) (p'U := p'U) hq1 rfl rfl]
    exact map_measureReal_apply ((measurable_redFirstNoBlueCombine.comp measurable_fst).prodMk
      measurable_snd) (measurableSet_eventuallyBlue _ _ hr (0, 0)).compl
  have hsub_compl : {u : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) |
      u.1 ∈ Set.univ ∧ ∃ k ∈ L, u.1 ∈ F_red k ∧ u.2 ∈ goodηB k} ×ˢ Set.univ ⊆
      comb ⁻¹' BlueEvᶜ := by
    rintro ⟨⟨βR, ηB⟩, coin⟩ ⟨⟨_, k, hkL, ⟨hwallP, hwallM⟩, ⟨⟨hG', hnoBP⟩, hnoBM⟩⟩, _⟩
    obtain ⟨hk1, hk2⟩ := Finset.mem_product.mp (Finset.mem_toList.mp hkL)
    rw [Finset.mem_range] at hk1 hk2
    let xPlusNat : ℕ → ℕ := fun m ↦ 1 + m * τ
    have hxPlus_eq : (xPlusNat k.1 : ℤ) = xPlus k.1 := by
      dsimp only [xPlusNat, xPlus]; push_cast; rfl
    have hk1_mul : (k.1 + 1) * τ ≤ X_blk * τ := Nat.mul_le_mul_right τ hk1
    have hk2_mul : (k.2 + 1) * τ ≤ X_blk * τ := Nat.mul_le_mul_right τ hk2
    have hMG1 : xPlusNat k.1 + τ - 1 + W ≤ M_G := by
      have h1 : xPlusNat k.1 + τ - 1 = (k.1 + 1) * τ := by
        dsimp only [xPlusNat]; rw [Nat.add_mul, one_mul]; omega
      omega
    have hMG2 : -(M_G : ℤ) ≤ xMinus k.2 - (W : ℤ) := by
      have hbd : (((k.2 + 1) * τ : ℕ) : ℤ) + (W : ℤ) ≤ (M_G : ℤ) := by
        exact_mod_cast (by omega : (k.2 + 1) * τ + W ≤ M_G)
      dsimp only [xMinus]; omega
    have hxMinus_le : xMinus k.2 + (τ : ℤ) ≤ 0 := by
      have hτ_le : (τ : ℤ) ≤ (((k.2 + 1) * τ : ℕ) : ℤ) := by
        exact_mod_cast Nat.le_mul_of_pos_left τ (Nat.succ_pos k.2)
      dsimp only [xMinus]; omega
    have hwall_of : ∀ {xLo xLo' : ℤ}, xLo = xLo' →
        βR ∈ redWallBool xLo' Y τ →
        ηB ∈ noBlueStripRect (xLo' - (W : ℤ)) (xLo' + (τ : ℤ) - 1 + (W : ℤ)) Y ρ →
        (∀ j ∈ Finset.range τ, ∃ y ≤ Y,
          (comb ((βR, ηB), coin)).1 (xLo + (j : ℤ), (y : ℤ)) = .red) ∧
        ∀ k₀ : ℕ, k₀ + ρ ≤ Y + 1 → ¬ ∀ i ∈ Finset.range ρ,
          ∃ u ∈ Finset.Icc (xLo - (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ))
            (xLo + (τ : ℤ) - 1 + (((⌊(Y : ℝ) * r⌋₊ + 1) * τ : ℕ) : ℤ)),
            (comb ((βR, ηB), coin)).1 (u, ((k₀ + i : ℕ) : ℤ)) = .blue := by
      rintro xLo xLo' rfl hw hn
      refine ⟨fun j hj ↦ let ⟨y, hy, hry⟩ := hw j hj;
          ⟨y, Nat.lt_succ_iff.mp (Finset.mem_range.mp hy), by
            change redFirstNoBlueCombine βR ηB (xLo + (j : ℤ), (y : ℤ)) = .red
            rw [redFirstNoBlueCombine_apply, hry]; rfl⟩,
        fun k₀ hk₀ hstrip ↦ hn (Set.mem_iUnion₂.mpr ⟨k₀, Finset.mem_range.mpr (by omega),
          Set.mem_iInter₂.mpr fun row hrow ↦ by
            rw [Finset.mem_Ico] at hrow
            obtain ⟨u, hu, hbu⟩ := hstrip (row - k₀) (Finset.mem_range.mpr (by omega))
            change redFirstNoBlueCombine βR ηB (u, ((k₀ + (row - k₀) : ℕ) : ℤ)) = .blue at hbu
            rw [show k₀ + (row - k₀) = row by omega, redFirstNoBlueCombine_apply] at hbu
            exact ⟨u, by simpa [W] using hu, by
              cases hbR : βR (u, (row : ℤ)) <;> cases hηB : ηB (u, (row : ℤ)) <;> simp_all⟩⟩)⟩
    refine not_eventuallyBlue_of_oneDim_walls hr (by dsimp only [xPlusNat]; omega)
      hxMinus_le hMG1 hMG2 (by omega) coin
      (fun u hu hbu ↦ by
        have ht : ηB (u, 0) = true := hG' u hu
        change redFirstNoBlueCombine βR ηB (u, 0) = .blue at hbu
        rw [redFirstNoBlueCombine_apply, ht] at hbu
        by_cases hbr : βR (u, 0) = true <;> simp [hbr] at hbu)
      (hwall_of hxPlus_eq hwallP hnoBP) (hwall_of rfl hwallM hnoBM)
  have hprod_eq : (μR.prod μB).real {u | u.1 ∈ Set.univ ∧ ∃ k ∈ L, u.1 ∈ F_red k ∧
      u.2 ∈ goodηB k} =
      ((μR.prod μB).prod fairCoinMeasure).real ({u | u.1 ∈ Set.univ ∧ ∃ k ∈ L,
        u.1 ∈ F_red k ∧ u.2 ∈ goodηB k} ×ˢ Set.univ) := by
    simp only [measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  have hcompl_ge : (1 - δ) * (1 - Real.exp (-(ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ)) ^ 2 ≤
      (growthMeasure p q).real BlueEvᶜ :=
    hE_prod_ge.trans (hprod_eq ▸ hBlue_eq ▸ measureReal_mono hsub_compl (measure_ne_top _ _))
  have := isProbabilityMeasure_growthMeasure hp.le hq0 hpq1
  rw [probReal_compl_eq_one_sub (measurableSet_eventuallyBlue _ _ hr (0, 0))] at hcompl_ge
  linarith

private lemma oneDimLongRange_eventually_upper_bound {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ a : ℝ, 0 < a → ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (growthMeasure p (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
          {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} ≤
        1 - (1 - δ) *
          (1 - Real.exp (-(uEps ρ τ r δ / (4 * (τ : ℝ))) * (a * uEps ρ τ r δ / 2) ^ τ)) ^ 2 := by
  let C_G : ℝ := uCG τ r; let C_H : ℝ := uCH ρ τ r; let ε : ℝ := uEps ρ τ r δ
  have hε_pos : 0 < ε := uEps_pos hr hδ0
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hCG_pos : 0 < C_G := by dsimp only [C_G, uCG]; positivity
  have hCH_pos : 0 < C_H := by dsimp only [C_H, uCH]; positivity
  have hε_δ : (C_G + 2 * C_H) * ε ≤ δ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ δ (by positivity))
  intro a ha
  let γ : ℝ := 1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)
  let F := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) F (nhds 0) := nhdsWithin_le_nhds
  have ht_r1 := ht_id.rpow_const_nhds_zero (by positivity : 0 < 1 / ((ρ : ℝ) + 1))
  have ht_r2 := ht_id.rpow_const_nhds_zero (by positivity : 0 < (ρ : ℝ) / ((ρ : ℝ) + 1))
  have ht_r3 := ht_id.rpow_const_nhds_zero (by positivity : 0 < 1 / (τ : ℝ))
  have ht_q : Filter.Tendsto (fun p : ℝ ↦ a * p ^ γ) F (nhds 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul
      (ht_id.rpow_const_nhds_zero (by positivity : 0 < γ))
  filter_upwards [eventually_mem_nhdsWithin,
    ht_id.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    ht_q.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    ht_r1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    ht_id.eventually_le_const (by positivity : 0 < ε / (2 * (τ : ℝ))),
    ht_id.eventually_le_const (by positivity : 0 < ε * (1 + (τ : ℝ) * r) / (2 * (τ : ℝ) + 1)),
    ht_r2.eventually_le_const hε_pos,
    ht_r2.eventually_le_const (by positivity : 0 < ε / (3 * (τ : ℝ))),
    ht_r3.eventually_le_const (by positivity : 0 < 1 / (2 * a * ε))]
    with p hp_mem hp_half hq_half hr1_half hp_X hp_G hr2_ε hr2_W hr3_q
  have hp : 0 < p := Set.mem_Ioi.mp hp_mem
  let q : ℝ := a * p ^ γ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := lt_of_le_of_lt hq_half (by norm_num)
  have hp'_le : p / (1 - q) ≤ 2 * p :=
    (div_le_div_of_nonneg_left hp.le (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans_eq
      (by ring)
  let X_blk : ℕ := ⌊ε / (2 * (τ : ℝ) * p)⌋₊
  let Y : ℕ := ⌊ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))⌋₊
  let W : ℕ := (⌊(Y : ℝ) * r⌋₊ + 1) * τ
  let M_G : ℕ := ⌊ε * (1 + (τ : ℝ) * r) / p⌋₊ + τ
  have hX_ge : ε / (4 * (τ : ℝ) * p) ≤ (X_blk : ℝ) :=
    (half_le_floor_of_one_le ((one_le_div (by positivity)).mpr
      (by have := (le_div_iff₀ (by positivity : 0 < 2 * (τ : ℝ))).mp hp_X; linarith))).trans'
      (le_of_eq (by ring))
  have h2p_rpow : 2 * p ≤ p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
    have hsum : p ^ (1 / ((ρ : ℝ) + 1)) * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) = p := by
      rw [← Real.rpow_add hp, show 1 / ((ρ : ℝ) + 1) + (ρ : ℝ) / ((ρ : ℝ) + 1) = 1 by
        field_simp [show (ρ : ℝ) + 1 ≠ 0 by positivity]; ring, Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos hp ((ρ : ℝ) / ((ρ : ℝ) + 1))]
  have hY_le_2p : (Y : ℝ) ≤ ε / (2 * p) :=
    (Nat.floor_le (by positivity)).trans
      (div_le_div_of_nonneg_left hε_pos.le (by positivity) h2p_rpow)
  have hMG_bound : X_blk * τ + W ≤ M_G := by
    have hX_le : (X_blk : ℝ) * (τ : ℝ) ≤ ε / (2 * p) :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg τ)).trans_eq
        (by field_simp [show (τ : ℝ) ≠ 0 by positivity])
    have hYr_le : (⌊(Y : ℝ) * r⌋₊ : ℝ) * (τ : ℝ) ≤ ε * ((τ : ℝ) * r) / (2 * p) :=
      (mul_le_mul_of_nonneg_right ((Nat.floor_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right hY_le_2p hr.le)) (Nat.cast_nonneg τ)).trans_eq (by ring)
    have hdiv_le : ε * (1 + (τ : ℝ) * r) / (2 * p) ≤ ε * (1 + (τ : ℝ) * r) / p :=
      div_le_div_of_nonneg_left (by positivity) hp (by linarith)
    have hnat := Nat.le_floor (show ((X_blk * τ + ⌊(Y : ℝ) * r⌋₊ * τ : ℕ) : ℝ) ≤
        ε * (1 + (τ : ℝ) * r) / p by
      push_cast; linarith [show ε / (2 * p) + ε * ((τ : ℝ) * r) / (2 * p) =
        ε * (1 + (τ : ℝ) * r) / (2 * p) by ring])
    dsimp only [M_G, W]; rw [Nat.add_mul]; omega
  have hG_err : ((2 * M_G + 1 : ℕ) : ℝ) * (p / (1 - q)) ≤ C_G * ε := by
    have h1 : (2 * (τ : ℝ) + 1) * p ≤ ε * (1 + (τ : ℝ) * r) :=
      (le_div_iff₀ (by positivity : 0 < 2 * (τ : ℝ) + 1)).mp hp_G |>.trans'
        (le_of_eq (mul_comm _ _))
    have h2 : ((2 * M_G + 1 : ℕ) : ℝ) ≤ 3 * (ε * (1 + (τ : ℝ) * r) / p) := by
      have hfl := Nat.floor_le (by positivity : 0 ≤ ε * (1 + (τ : ℝ) * r) / p)
      have hdiv : 2 * (τ : ℝ) + 1 ≤ ε * (1 + (τ : ℝ) * r) / p := (le_div_iff₀ hp).mpr h1
      push_cast [M_G]; linarith
    exact (mul_le_mul h2 hp'_le (div_nonneg hp.le (sub_pos.mpr hq1).le) (by positivity)).trans_eq
      (by dsimp only [C_G, uCG]; field_simp [hp.ne']; ring)
  have hH_err : ((Y + 1 : ℕ) : ℝ) * (((2 * W + τ : ℕ) : ℝ) * (p / (1 - q))) ^ ρ ≤
      C_H * ε ^ (ρ + 1) := by
    have hpα_pos : 0 < p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := Real.rpow_pos_of_pos hp _
    have hY1 : ((Y + 1 : ℕ) : ℝ) ≤ 2 * ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
      have h1 : 1 ≤ ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := (one_le_div hpα_pos).mpr hr2_ε
      have hfl := Nat.floor_le (by positivity : 0 ≤ ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)))
      push_cast [Y]; linarith [show 2 * ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) =
        ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) + ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) by ring]
    have h3τ : 3 * (τ : ℝ) ≤ ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) :=
      (le_div_iff₀ hpα_pos).mpr
        ((le_div_iff₀ (by positivity : 0 < 3 * (τ : ℝ))).mp hr2_W |>.trans'
          (le_of_eq (mul_comm _ _)))
    have hW_bd : ((2 * W + τ : ℕ) : ℝ) ≤
        (2 * (τ : ℝ) * r + 1) * ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
      have hYr : (⌊(Y : ℝ) * r⌋₊ : ℝ) ≤ ε * r / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) :=
        (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right
          (Nat.floor_le (by positivity)) hr.le |>.trans_eq (by ring))
      have hW_eq : ((2 * W + τ : ℕ) : ℝ) = 2 * (⌊(Y : ℝ) * r⌋₊ : ℝ) * (τ : ℝ) + 3 * (τ : ℝ) := by
        push_cast [W]; ring
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hYr (by norm_num : (0 : ℝ) ≤ 2)) (Nat.cast_nonneg τ)
      linarith [show 2 * (ε * r / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) * (τ : ℝ) +
          ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) =
        (2 * (τ : ℝ) * r + 1) * ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) by ring]
    have hpow_fac : ((2 * W + τ : ℕ) : ℝ) * (p / (1 - q)) ≤
        2 * (2 * (τ : ℝ) * r + 1) * ε * p ^ (1 / ((ρ : ℝ) + 1)) := by
      have hp_eq : p / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) = p ^ (1 / ((ρ : ℝ) + 1)) := by
        nth_rw 1 [← Real.rpow_one p]; rw [← Real.rpow_sub hp]
        congr 1; field_simp [show (ρ : ℝ) + 1 ≠ 0 by positivity]; ring
      exact (mul_le_mul hW_bd hp'_le (div_nonneg hp.le (sub_pos.mpr hq1).le)
        (by positivity)).trans_eq (by rw [← hp_eq]; ring)
    have hpow_le : (((2 * W + τ : ℕ) : ℝ) * (p / (1 - q))) ^ ρ ≤
        (2 * (2 * (τ : ℝ) * r + 1) * ε) ^ ρ * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
      have hp_pow : (p ^ (1 / ((ρ : ℝ) + 1))) ^ ρ = p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
        rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul hp.le]; congr 1; ring
      exact (pow_le_pow_left₀ (by positivity) hpow_fac ρ).trans_eq (by rw [mul_pow, hp_pow])
    exact (mul_le_mul hY1 hpow_le (by positivity) (by positivity)).trans_eq (by
      dsimp only [C_H, uCH]; rw [mul_pow, pow_succ]; field_simp [hpα_pos.ne'])
  have hδ_err : C_G * ε + 2 * C_H * ε ^ (ρ + 1) ≤ δ := by
    have hpow_le : ε ^ (ρ + 1) ≤ ε := pow_le_of_le_one hε_pos.le hε1 (Nat.succ_ne_zero ρ)
    nlinarith [hε_δ]
  have hYq_le1 : ((Y + 1 : ℕ) : ℝ) * q ≤ 1 := by
    have hY_q : (Y : ℝ) * q ≤ a * ε * p ^ (1 / (τ : ℝ)) :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hq0).trans_eq (by
        rw [show q = a * p ^ γ from rfl, show (ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) * (a * p ^ γ) =
          a * ε * (p ^ γ / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) by ring, ← Real.rpow_sub hp,
          show γ - (ρ : ℝ) / ((ρ : ℝ) + 1) = 1 / (τ : ℝ) by dsimp only [γ]; ring])
    have hae_le : a * ε * p ^ (1 / (τ : ℝ)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hr3_q (by positivity)).trans_eq
        (by field_simp [ha.ne', hε_pos.ne'])
    push_cast; linarith
  have hqblk_ge : (a * ε / 2) ^ τ * p ≤ (1 - (1 - q) ^ (Y + 1)) ^ τ := by
    have hY1_q : a * ε * p ^ (1 / (τ : ℝ)) ≤ ((Y + 1 : ℕ) : ℝ) * q :=
      (mul_le_mul_of_nonneg_right (show ε / p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) ≤
        ((Y + 1 : ℕ) : ℝ) by push_cast [Y]; exact (Nat.lt_floor_add_one _).le) hq0).trans_eq' (by
        dsimp only [q, γ]; rw [Real.rpow_add hp]; field_simp [(Real.rpow_pos_of_pos hp _).ne'])
    have hcol : (a * ε / 2) * p ^ (1 / (τ : ℝ)) ≤ 1 - (1 - q) ^ (Y + 1) :=
      (by linarith : (a * ε / 2) * p ^ (1 / (τ : ℝ)) ≤ ((Y + 1 : ℕ) : ℝ) * q / 2).trans
        (one_sub_half_mul_le_one_sub_pow' (Y + 1) hq0 hq1.le hYq_le1)
    have hpow_p : (p ^ (1 / (τ : ℝ))) ^ τ = p := by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul hp.le,
        one_div_mul_cancel (by positivity), Real.rpow_one]
    exact (pow_le_pow_left₀ (by positivity) hcol τ).trans_eq' (by rw [mul_pow, hpow_p])
  have hX_qblk : (ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ ≤
      (1 - (1 - q) ^ (Y + 1)) ^ τ * (X_blk : ℝ) :=
    (mul_le_mul hqblk_ge hX_ge (by positivity) (le_trans (by positivity) hqblk_ge)).trans'
      (le_of_eq (by field_simp [hp.ne']))
  exact oneDimLongRange_fixed_p_upper hρ hτ hr hp hq0 hq1 (by linarith) hδ1 hε_pos.le ha.le
    hMG_bound (by dsimp only [W] at hH_err; linarith) hX_qblk

private lemma nhdsWithin_Ioi_zero_neBot'' : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)

private lemma growthMeasure_real_eventuallyBlue_le_one' {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r a : ℝ} (ha : 0 < a) :
    ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (growthMeasure p (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
        {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} ≤ 1 := by
  have ht : Filter.Tendsto (fun p : ℝ ↦ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    nhdsWithin_le_nhds
  have hγ : 0 < 1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1) := by positivity
  have hq : Filter.Tendsto (fun p : ℝ ↦ a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul (ht.rpow_const_nhds_zero hγ)
  filter_upwards [eventually_mem_nhdsWithin, ht.eventually_le_const (by norm_num :
      (0 : ℝ) < 1 / 2), hq.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with p hp _ _
  have := isProbabilityMeasure_growthMeasure (Set.mem_Ioi.mp hp).le
    (mul_nonneg ha.le (Real.rpow_nonneg (Set.mem_Ioi.mp hp).le _)) (by linarith)
  exact measureReal_le_one

/-- Upper bound for `thm:1d long-range`: for `1 ≤ ρ`, `1 ≤ τ`, `r > 0`, `a > 0`, and
`γ = 1 / τ + ρ / (ρ + 1)`, `limsup_{p → 0⁺} P_{p, a p^γ}(0 is eventually blue) < 1`. -/
theorem oneDimLongRange_upper_lt_one {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    Filter.limsup (fun p ↦ (growthMeasure p
        (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0)) < 1 := by
  have := nhdsWithin_Ioi_zero_neBot''
  have hbound := oneDimLongRange_eventually_upper_bound hρ hτ hr
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) a ha
  let ε := uEps ρ τ r (1 / 4)
  have hε : 0 < ε := uEps_pos hr (by norm_num)
  have hexp_lt : Real.exp (-(ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ) < 1 :=
    Real.exp_lt_one_iff.mpr (by
      have : 0 < (ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ := by positivity
      linarith)
  have hcb : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).IsCoboundedUnder (· ≤ ·)
      (fun p ↦ (growthMeasure p (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
        {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}) :=
    (Filter.isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)).isCoboundedUnder_le
  have hlim := Filter.limsup_le_of_le hcb hbound
  have hpos : 0 < (1 - (1 / 4 : ℝ)) *
      (1 - Real.exp (-(ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ)) ^ 2 := by positivity
  linarith

/-- Convergence of the `limsup` in `thm:1d long-range`: for `1 ≤ ρ`, `1 ≤ τ`, and `r > 0`,
`limsup_{p → 0⁺} P_{p, a p^γ}(0 is eventually blue) → 0` as `a → ∞`. -/
theorem oneDimLongRange_upper_tendsto_zero {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun a ↦ Filter.limsup (fun p ↦ (growthMeasure p
        (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0))) Filter.atTop (nhds 0) := by
  have := nhdsWithin_Ioi_zero_neBot''
  rw [Metric.tendsto_atTop]; intro η hη
  let δ : ℝ := min (η / 4) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hbound := oneDimLongRange_eventually_upper_bound hρ hτ hr hδ0 hδ1
  let ε := uEps ρ τ r δ
  have hε : 0 < ε := uEps_pos hr hδ0
  have h_exp : ∀ᶠ a : ℝ in Filter.atTop,
      0 < a ∧ Real.exp (-(ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ) ≤ δ := by
    have hcoeff : 0 < (ε / (4 * (τ : ℝ))) * (ε / 2) ^ τ := by positivity
    have ht_pow := Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hcoeff)
      (Filter.tendsto_pow_atTop (Nat.ne_of_gt hτ))
    have ht_eq : (fun a : ℝ ↦ -(ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ) =
        fun a ↦ -((ε / (4 * (τ : ℝ))) * (ε / 2) ^ τ) * a ^ τ := by
      ext a; rw [show a * ε / 2 = a * (ε / 2) by ring, mul_pow]; ring
    exact (Filter.eventually_gt_atTop 0).and
      ((ht_eq ▸ Real.tendsto_exp_atBot.comp ht_pow).eventually_le_const hδ0)
  rcases Filter.eventually_atTop.mp h_exp with ⟨A, hA⟩
  refine ⟨A, fun a haA ↦ ?_⟩
  rcases hA a haA with ⟨ha, hexp_le⟩
  let f : ℝ → ℝ := fun p ↦ (growthMeasure p
      (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
    {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}
  have hbdd_le : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).IsBoundedUnder (· ≤ ·) f :=
    Filter.isBoundedUnder_of_eventually_le (growthMeasure_real_eventuallyBlue_le_one' hρ hτ ha)
  have hcb_le : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).IsCoboundedUnder (· ≤ ·) f :=
    (Filter.isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)).isCoboundedUnder_le
  have hlim_ge0 : 0 ≤ Filter.limsup f (nhdsWithin 0 (Set.Ioi 0)) :=
    Filter.le_limsup_of_frequently_le
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg).frequently hbdd_le
  have hlim_le := Filter.limsup_le_of_le hcb_le (hbound a ha)
  have hsq : (1 - δ) ^ 3 ≤ (1 - δ) *
      (1 - Real.exp (-(ε / (4 * (τ : ℝ))) * (a * ε / 2) ^ τ)) ^ 2 :=
    (show (1 - δ) ^ 3 = (1 - δ) * (1 - δ) ^ 2 by ring).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith))
  have hcube : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg δ) (by linarith : 0 ≤ 3 - δ),
      show (1 - δ) ^ 3 - (1 - 3 * δ) = δ ^ 2 * (3 - δ) by ring]
  have h3δ : 3 * δ < η := by linarith [min_le_left (η / 4) (1 / 2)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlim_ge0]; linarith

/-- Complete `thm:1d long-range` (`main.tex`, lines 276-282): for `1 ≤ ρ`, `1 ≤ τ`, `r > 0`, and
`γ = 1 / τ + ρ / (ρ + 1)`, at `q = a * p ^ γ`:
- for all `a > 0`, `0 < liminf_{p → 0⁺} P(0 is eventually blue) ≤ limsup < 1`;
- `limsup_{p → 0⁺} P(0 is eventually blue) → 0` as `a → ∞`;
- `liminf_{p → 0⁺} P(0 is eventually blue) → 1` as `a → 0⁺`. -/
theorem thm_1d_long_range {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ) {r : ℝ} (hr : 0 < r) :
    (∀ {a : ℝ}, 0 < a →
      0 < Filter.liminf (fun p ↦ (growthMeasure p
          (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
        {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0)) ∧
      Filter.liminf (fun p ↦ (growthMeasure p
          (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
        {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0)) ≤
      Filter.limsup (fun p ↦ (growthMeasure p
          (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
        {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0)) ∧
      Filter.limsup (fun p ↦ (growthMeasure p
          (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
        {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0)) < 1) ∧
    Filter.Tendsto (fun a ↦ Filter.limsup (fun p ↦ (growthMeasure p
        (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0))) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun a ↦ Filter.liminf (fun p ↦ (growthMeasure p
        (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have := nhdsWithin_Ioi_zero_neBot''
  refine ⟨fun {a} ha ↦ ⟨oneDimLongRange_lower_pos hρ hτ hr ha, ?_,
      oneDimLongRange_upper_lt_one hρ hτ hr ha⟩,
    oneDimLongRange_upper_tendsto_zero hρ hτ hr, oneDimLongRange_lower_tendsto_one hρ hτ hr⟩
  exact Filter.liminf_le_limsup
    (Filter.isBoundedUnder_of_eventually_le (growthMeasure_real_eventuallyBlue_le_one' hρ hτ ha))
    (Filter.isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg))

private lemma oneDim_eventually_lower_gt {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < p ∧ p + a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)) ≤ 1 ∧
      1 - η < (growthMeasure p (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
        {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} := by
  let γ : ℝ := 1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)
  obtain ⟨a₀, ha₀, ha_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (oneDimLongRange_lower_tendsto_one hρ hτ hr) η hη
  let a : ℝ := a₀ / 2
  have ha : 0 < a := half_pos ha₀
  have hlim_gt : 1 - η < Filter.liminf (fun p ↦ (growthMeasure p (a * p ^ γ)).real
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0)) := by
    have hd := ha_spec (Set.mem_Ioi.mpr ha) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ha]; dsimp only [a]; linarith)
    rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1]
  have hev_lim := Filter.eventually_lt_of_lt_liminf hlim_gt
    (Filter.isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg))
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    nhdsWithin_le_nhds
  have ht_aq : Filter.Tendsto (fun p : ℝ ↦ a * p ^ γ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul (ht_id.rpow_const_nhds_zero (by positivity))
  refine ⟨a, ha, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin,
    ht_id.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    ht_aq.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2), hev_lim] with p hp _ _ hlim
  exact ⟨Set.mem_Ioi.mp hp, by linarith, hlim⟩

private lemma oneDim_eventually_upper_lt {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (growthMeasure p (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
        {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} < η := by
  let γ : ℝ := 1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp (oneDimLongRange_upper_tendsto_zero hρ hτ hr) η hη
  let a : ℝ := max A 1
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hlim_lt : Filter.limsup (fun p ↦ (growthMeasure p (a * p ^ γ)).real
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0)) < η := by
    have := nhdsWithin_Ioi_zero_neBot''
    have hd := hA a (le_max_left A 1)
    have hnonneg : 0 ≤ Filter.limsup (fun p ↦ (growthMeasure p (a * p ^ γ)).real
        {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
        (nhdsWithin 0 (Set.Ioi 0)) :=
      Filter.le_limsup_of_frequently_le
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg).frequently
        (Filter.isBoundedUnder_of_eventually_le
          (growthMeasure_real_eventuallyBlue_le_one' hρ hτ ha))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hd; exact hd
  exact ⟨a, ha, Filter.eventually_lt_of_limsup_lt hlim_lt
    (Filter.isBoundedUnder_of_eventually_le (growthMeasure_real_eventuallyBlue_le_one' hρ hτ ha))⟩

private lemma phase1_eventuallyBlue_tendsto_one {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r : ℝ} (hr : 0 < r) {q : ℝ → ℝ} {F : Filter ℝ} (hF : F ≤ nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (hq0 : ∀ᶠ p in F, 0 ≤ q p ∧ p + q p ≤ 1)
    (hq_small : Filter.Tendsto (fun p ↦ q p / p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))
      F (nhds 0)) :
    Filter.Tendsto (fun p ↦ (growthMeasure p (q p)).real
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}) F (nhds 1) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨a, ha, hev⟩ := oneDim_eventually_lower_gt hρ hτ hr (half_pos hη)
  filter_upwards [hev.filter_mono hF, hq0, hq_small.eventually_le_const ha] with
    p ⟨hp_pos, hpa_le1, hlim⟩ ⟨hq_nn, hpq_le1⟩ hq_div
  have hq_le := (div_le_iff₀ (Real.rpow_pos_of_pos hp_pos _)).mp hq_div
  have hmono := growthMeasure_real_eventuallyBlue_anti_right (horizNbhd τ) (vertNbhd ρ) hr
    hp_pos.le hq_nn hq_le hpa_le1 (0, 0)
  have := isProbabilityMeasure_growthMeasure hp_pos.le hq_nn hpq_le1
  have hle1 : (growthMeasure p (q p)).real
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma phase2_eventuallyBlue_tendsto_zero {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r : ℝ} (hr : 0 < r) {q : ℝ → ℝ} {F : Filter ℝ} (hF : F ≤ nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (hq0 : ∀ᶠ p in F, 0 < q p ∧ p + q p ≤ 1)
    (hq_lo : Filter.Tendsto (fun p ↦ p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)) / q p)
      F (nhds 0)) :
    Filter.Tendsto (fun p ↦ (growthMeasure p (q p)).real
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}) F (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨a, ha, hev⟩ := oneDim_eventually_upper_lt hρ hτ hr hη
  have hev_p : ∀ᶠ p in F, 0 < p :=
    (eventually_mem_nhdsWithin :
      ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), p ∈ Set.Ioi 0).filter_mono hF
  have ha_inv : 0 < 1 / a := by positivity
  filter_upwards [hev.filter_mono hF, hev_p, hq0, hq_lo.eventually_le_const ha_inv] with
    p hlim hp_pos ⟨hq_pos, hpq_le1⟩ hdiv
  have hle_q : a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)) ≤ q p :=
    calc a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1))
      _ ≤ a * ((1 / a) * q p) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hq_pos).mp hdiv) ha.le
      _ = q p := by field_simp [ha.ne']
  have hanti := growthMeasure_real_eventuallyBlue_anti_right (horizNbhd τ) (vertNbhd ρ) hr
    hp_pos.le (by positivity) hle_q hpq_le1 (0, 0)
  have hnn : 0 ≤ (growthMeasure p (q p)).real
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

private lemma phase2_eventuallyRed_tendsto_zero {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r : ℝ} (hr : 0 < r) {q : ℝ → ℝ} {F : Filter ℝ} (hF : F ≤ nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (hq0 : ∀ᶠ p in F, 0 < q p ∧ p + q p ≤ 1)
    (hq_hi : Filter.Tendsto (fun p ↦ q p / p ^ (1 / (1 / (ρ : ℝ) + (τ : ℝ) / ((τ : ℝ) + 1))))
      F (nhds 0)) :
    Filter.Tendsto (fun p ↦ (growthMeasure p (q p)).real
      {u | eventuallyRed (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}) F (nhds 0) := by
  let γ' : ℝ := 1 / (ρ : ℝ) + (τ : ℝ) / ((τ : ℝ) + 1)
  change Filter.Tendsto (fun p ↦ q p / p ^ (1 / γ')) F (nhds 0) at hq_hi
  have hγ'_pos : 0 < γ' := by positivity
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) F (nhds 0) := hF.trans nhdsWithin_le_nhds
  have hev_p : ∀ᶠ p in F, 0 < p :=
    (eventually_mem_nhdsWithin :
      ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), p ∈ Set.Ioi 0).filter_mono hF
  have hq_t0 : Filter.Tendsto q F (nhds 0) := by
    have hmul := hq_hi.mul (ht_id.rpow_const_nhds_zero (by positivity : 0 < 1 / γ'))
    rw [mul_zero] at hmul
    refine hmul.congr' (hev_p.mono fun p hp_pos ↦
      div_mul_cancel₀ (q p) (Real.rpow_pos_of_pos hp_pos (1 / γ')).ne')
  have hq_nw : Filter.Tendsto q F (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq_t0, hq0.mono fun _ h ↦ Set.mem_Ioi.mpr h.1⟩
  have hq_pow_div : Filter.Tendsto (fun p ↦ q p ^ γ' / p) F (nhds 0) := by
    refine (hq_hi.rpow_const_nhds_zero hγ'_pos).congr' ?_
    filter_upwards [hev_p, hq0] with p hp_pos ⟨hq_pos, _⟩
    rw [Real.div_rpow hq_pos.le (Real.rpow_pos_of_pos hp_pos _).le γ',
      ← Real.rpow_mul hp_pos.le, one_div_mul_cancel hγ'_pos.ne', Real.rpow_one]
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨a, ha, hev⟩ := oneDim_eventually_upper_lt hτ hρ (one_div_pos.mpr hr) hη
  have ha_inv : 0 < 1 / a := by positivity
  filter_upwards [hq_nw.eventually hev, hev_p, hq0, hq_pow_div.eventually_le_const ha_inv] with
    p hlim hp_pos ⟨hq_pos, hpq⟩ hdiv
  have haq_le : a * q p ^ γ' ≤ p :=
    calc a * q p ^ γ'
      _ ≤ a * ((1 / a) * p) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp_pos).mp hdiv) ha.le
      _ = p := by field_simp [ha.ne']
  dsimp only [γ'] at haq_le
  have hswap : (growthMeasure p (q p)).real
      {u | eventuallyRed (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} =
      (growthMeasure (q p) p).real
      {u | eventuallyBlue (horizNbhd ρ) (vertNbhd τ) (1 / r) u.1 u.2 (0, 0)} := by
    simpa [image_swap_vertNbhd, image_swap_horizNbhd] using
      growthMeasure_real_eventuallyRed_eq_colorSwap (horizNbhd τ) (vertNbhd ρ) hr
        hp_pos.le hq_pos.le hpq (0, 0)
  have hanti := growthMeasure_real_eventuallyBlue_anti_right (horizNbhd ρ) (vertNbhd τ)
    (one_div_pos.mpr hr) hq_pos.le (by positivity) haq_le (by linarith) (0, 0)
  have hnn : 0 ≤ (growthMeasure p (q p)).real
      {u | eventuallyRed (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

private lemma phase3_eventuallyRed_tendsto_one {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r : ℝ} (hr : 0 < r) {q : ℝ → ℝ} {F : Filter ℝ} (hF : F ≤ nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (hq0 : ∀ᶠ p in F, 0 < q p ∧ p + q p ≤ 1)
    (hq_hi : Filter.Tendsto (fun p ↦ p ^ (1 / (1 / (ρ : ℝ) + (τ : ℝ) / ((τ : ℝ) + 1))) / q p)
      F (nhds 0)) :
    Filter.Tendsto (fun p ↦ (growthMeasure p (q p)).real
      {u | eventuallyRed (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}) F (nhds 1) := by
  let γ' : ℝ := 1 / (ρ : ℝ) + (τ : ℝ) / ((τ : ℝ) + 1)
  change Filter.Tendsto (fun p ↦ p ^ (1 / γ') / q p) F (nhds 0) at hq_hi
  have hγ'_pos : 0 < γ' := by positivity
  let q₀ : ℝ → ℝ := fun p ↦ min (q p) (p ^ (1 / (2 * γ')))
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) F (nhds 0) := hF.trans nhdsWithin_le_nhds
  have hev_p : ∀ᶠ p in F, 0 < p :=
    (eventually_mem_nhdsWithin :
      ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), p ∈ Set.Ioi 0).filter_mono hF
  have ht_half := ht_id.rpow_const_nhds_zero (by positivity : 0 < 1 / (2 * γ'))
  have hq₀_t0 : Filter.Tendsto q₀ F (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_half
      (by filter_upwards [hev_p, hq0] with p hp_pos ⟨hq_pos, _⟩
          exact le_min hq_pos.le (Real.rpow_pos_of_pos hp_pos _).le)
      (Filter.Eventually.of_forall fun p ↦ min_le_right _ _)
  have hq₀_nw : Filter.Tendsto q₀ F (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq₀_t0, by
      filter_upwards [hev_p, hq0] with p hp_pos ⟨hq_pos, _⟩
      exact Set.mem_Ioi.mpr (lt_min hq_pos (Real.rpow_pos_of_pos hp_pos _))⟩
  have hp_div_q₀ : Filter.Tendsto (fun p ↦ p / q₀ p ^ γ') F (nhds 0) := by
    have hmax : Filter.Tendsto (fun p ↦ max ((p ^ (1 / γ') / q p) ^ γ') (p ^ (1 / 2 : ℝ)))
        F (nhds 0) := by
      simpa using (hq_hi.rpow_const_nhds_zero hγ'_pos).max
        (ht_id.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax ?_ ?_
    · filter_upwards [hev_p, hq0] with p hp_pos ⟨hq_pos, _⟩
      exact div_nonneg hp_pos.le (Real.rpow_nonneg (lt_min hq_pos
        (Real.rpow_pos_of_pos hp_pos _)).le _)
    · filter_upwards [hev_p, hq0] with p hp_pos ⟨hq_pos, _⟩
      dsimp only [q₀]
      rcases min_cases (q p) (p ^ (1 / (2 * γ'))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]
        refine le_max_of_le_left (le_of_eq ?_)
        rw [Real.div_rpow (Real.rpow_pos_of_pos hp_pos _).le hq_pos.le γ',
          ← Real.rpow_mul hp_pos.le, one_div_mul_cancel hγ'_pos.ne', Real.rpow_one]
      · rw [hmin]
        refine le_max_of_le_right (le_of_eq ?_)
        rw [← Real.rpow_mul hp_pos.le, show (1 / (2 * γ')) * γ' = 1 / 2 by
          field_simp [hγ'_pos.ne']]
        nth_rw 1 [← Real.rpow_one p]
        rw [← Real.rpow_sub hp_pos, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨a, ha, hev⟩ := oneDim_eventually_lower_gt hτ hρ (one_div_pos.mpr hr) (half_pos hη)
  filter_upwards [hq₀_nw.eventually hev, hev_p, hq0, hp_div_q₀.eventually_le_const ha] with
    p ⟨hq₀_pos, hq₀a_le1, hlim⟩ hp_pos ⟨hq_pos, hpq⟩ hdiv
  have hp_le : p ≤ a * q₀ p ^ γ' := (div_le_iff₀ (Real.rpow_pos_of_pos hq₀_pos γ')).mp hdiv
  dsimp only [γ'] at hp_le
  have hmono := growthMeasure_real_eventuallyRed_mono_right (horizNbhd τ) (vertNbhd ρ) hr
    hp_pos.le hq₀_pos.le (min_le_left _ _) hpq (0, 0)
  have hswap : (growthMeasure p (q₀ p)).real
      {u | eventuallyRed (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} =
      (growthMeasure (q₀ p) p).real
      {u | eventuallyBlue (horizNbhd ρ) (vertNbhd τ) (1 / r) u.1 u.2 (0, 0)} := by
    simpa [image_swap_vertNbhd, image_swap_horizNbhd] using
      growthMeasure_real_eventuallyRed_eq_colorSwap (horizNbhd τ) (vertNbhd ρ) hr
        hp_pos.le hq₀_pos.le (by linarith) (0, 0)
  have hanti := growthMeasure_real_eventuallyBlue_anti_right (horizNbhd ρ) (vertNbhd τ)
    (one_div_pos.mpr hr) hq₀_pos.le hp_pos.le hp_le hq₀a_le1 (0, 0)
  have := isProbabilityMeasure_growthMeasure hp_pos.le hq_pos.le hpq
  have hle1 : (growthMeasure p (q p)).real
      {u | eventuallyRed (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Corollary `thm:1d three phases` (`main.tex`, lines 292-300, 1204-1213): for `1 ≤ ρ`, `1 ≤ τ`,
`r > 0`, `γ = 1 / τ + ρ / (ρ + 1)`, and `γ' = 1 / ρ + τ / (τ + 1)`:
- `γ * γ' = 1 + 1 / (ρ * τ) + 1 / ((ρ + 1) * (τ + 1))` and `1 < γ * γ'` (so `1 / γ' < γ`);
- along any filter `F ≤ nhdsWithin 0 (Set.Ioi 0)`:
  1. if `q ≪ p ^ γ`, `P_{p, q}(0 is eventually blue) → 1`;
  2. if `p ^ γ ≪ q ≪ p ^ (1 / γ')`, `P_{p, q}(0 remains forever empty) → 1`;
  3. if `p ^ (1 / γ') ≪ q`, `P_{p, q}(0 is eventually red) → 1`. -/
theorem thm_1d_three_phases {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ) {r : ℝ} (hr : 0 < r) :
    let γ : ℝ := 1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)
    let γ' : ℝ := 1 / (ρ : ℝ) + (τ : ℝ) / ((τ : ℝ) + 1)
    (γ * γ' = 1 + 1 / ((ρ : ℝ) * (τ : ℝ)) + 1 / (((ρ : ℝ) + 1) * ((τ : ℝ) + 1)) ∧
      1 < γ * γ' ∧ 1 / γ' < γ) ∧
    (∀ {q : ℝ → ℝ} {F : Filter ℝ}, F ≤ nhdsWithin (0 : ℝ) (Set.Ioi 0) →
      (∀ᶠ p in F, 0 ≤ q p ∧ p + q p ≤ 1) →
      Filter.Tendsto (fun p ↦ q p / p ^ γ) F (nhds 0) →
      Filter.Tendsto (fun p ↦ (growthMeasure p (q p)).real
        {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}) F (nhds 1)) ∧
    (∀ {q : ℝ → ℝ} {F : Filter ℝ}, F ≤ nhdsWithin (0 : ℝ) (Set.Ioi 0) →
      (∀ᶠ p in F, 0 < q p ∧ p + q p ≤ 1) →
      Filter.Tendsto (fun p ↦ p ^ γ / q p) F (nhds 0) →
      Filter.Tendsto (fun p ↦ q p / p ^ (1 / γ')) F (nhds 0) →
      Filter.Tendsto (fun p ↦ (growthMeasure p (q p)).real
        {u | foreverEmpty (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}) F (nhds 1)) ∧
    (∀ {q : ℝ → ℝ} {F : Filter ℝ}, F ≤ nhdsWithin (0 : ℝ) (Set.Ioi 0) →
      (∀ᶠ p in F, 0 < q p ∧ p + q p ≤ 1) →
      Filter.Tendsto (fun p ↦ p ^ (1 / γ') / q p) F (nhds 0) →
      Filter.Tendsto (fun p ↦ (growthMeasure p (q p)).real
        {u | eventuallyRed (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}) F (nhds 1)) := by
  intro γ γ'
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hγ'_pos : 0 < γ' := by dsimp only [γ']; positivity
  have hprod_eq : γ * γ' =
      1 + 1 / ((ρ : ℝ) * (τ : ℝ)) + 1 / (((ρ : ℝ) + 1) * ((τ : ℝ) + 1)) := by
    dsimp only [γ, γ']; field_simp; ring
  have hprod_gt : 1 < γ * γ' := by
    rw [hprod_eq]; linarith [show 0 < 1 / ((ρ : ℝ) * (τ : ℝ)) +
      1 / (((ρ : ℝ) + 1) * ((τ : ℝ) + 1)) by positivity]
  have hinv_lt : 1 / γ' < γ := (div_lt_iff₀ hγ'_pos).mpr hprod_gt
  refine ⟨⟨hprod_eq, hprod_gt, hinv_lt⟩,
    fun hF hq0 hq_small ↦ phase1_eventuallyBlue_tendsto_one hρ hτ hr hF hq0 hq_small, ?_,
    fun hF hq0 hq_hi ↦ phase3_eventuallyRed_tendsto_one hρ hτ hr hF hq0 hq_hi⟩
  intro q F hF hq0 hq_lo hq_hi
  have hsub_t1 : Filter.Tendsto (fun p ↦ 1 -
      ((growthMeasure p (q p)).real
          {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} +
        (growthMeasure p (q p)).real
          {u | eventuallyRed (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})) F (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((phase2_eventuallyBlue_tendsto_zero hρ hτ hr hF hq0 hq_lo).add
        (phase2_eventuallyRed_tendsto_zero hρ hτ hr hF hq0 hq_hi))
  have hev_p : ∀ᶠ p in F, 0 < p :=
    (eventually_mem_nhdsWithin :
      ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0), p ∈ Set.Ioi 0).filter_mono hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_t1 tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_p, hq0] with p hp_pos ⟨hq_pos, hpq⟩
    have := isProbabilityMeasure_growthMeasure hp_pos.le hq_pos.le hpq
    have hset : {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
          foreverEmpty (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} =
        ({u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} ∪
          {u | eventuallyRed (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})ᶜ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union,
        foreverEmpty_iff_not_eventuallyNonempty,
        eventuallyNonempty_iff_eventuallyBlue_or_eventuallyRed]
    rw [hset, probReal_compl_eq_one_sub ((measurableSet_eventuallyBlue _ _ hr (0, 0)).union
      (measurableSet_eventuallyRed _ _ hr (0, 0)))]
    linarith [measureReal_union_le (μ := growthMeasure p (q p))
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}
      {u | eventuallyRed (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}]
  · filter_upwards [hev_p, hq0] with p hp_pos ⟨hq_pos, hpq⟩
    have := isProbabilityMeasure_growthMeasure hp_pos.le hq_pos.le hpq
    exact measureReal_le_one

/-- Concrete non-vacuity witness for `OneDimLongRangeUpper`:
1. With `ρ = 1`, `τ = 1`, `r = 1`, `Y = 1`, `M_G = 3`, `xPlusLo = 1`, `xMinusLo = -1`, an explicit
   initial configuration `ω` with red seeds at `(±1, 1)` and a distant blue seed at `(10, 0)`
   satisfies all hypotheses of `not_eventuallyBlue_of_oneDim_walls` so `(0, 0)` is never blue
   while `(10, 0)` is initially blue.
2. Under `growthMeasure (1 / 4) (1 / 4)`, `0 < P(0 is eventually blue) < 1`. -/
theorem exists_oneDimLongRangeUpper_nonvacuity_witness :
    ∃ (ω : ℤ × ℤ → SiteColor),
      ω (1, 1) = .red ∧ ω (-1, 1) = .red ∧ ω (10, 0) = .blue ∧
      (∀ coin : ℤ × ℤ → Bool,
        ¬ eventuallyBlue (horizNbhd 1) (vertNbhd 1) 1 ω coin (0, 0) ∧
        eventuallyBlue (horizNbhd 1) (vertNbhd 1) 1 ω coin (10, 0)) ∧
      (growthMeasure (1 / 4) (1 / 4)).real
        {u | eventuallyBlue (horizNbhd 1) (vertNbhd 1) 1 u.1 u.2 (0, 0)} ∈ Set.Ioo 0 1 := by
  let ω : ℤ × ℤ → SiteColor :=
    fun z ↦ if z = (1, 1) ∨ z = (-1, 1) then .red else if z = (10, 0) then .blue else .empty
  have hfl : ⌊((1 : ℕ) : ℝ) * 1⌋₊ = 1 := by norm_num [Nat.floor_one]
  refine ⟨ω, by simp [ω], by simp [ω], by simp [ω], fun coin ↦ ⟨?_, ?_⟩, ?_⟩
  · have hnoStrip (xLo : ℤ) (hx : xLo ≤ 1) : ∀ k : ℕ, k + 1 ≤ 1 + 1 →
        ¬ ∀ i ∈ Finset.range 1, ∃ u ∈ Finset.Icc
          (xLo - (((⌊((1 : ℕ) : ℝ) * 1⌋₊ + 1) * 1 : ℕ) : ℤ))
          (xLo + ((1 : ℕ) : ℤ) - 1 + (((⌊((1 : ℕ) : ℝ) * 1⌋₊ + 1) * 1 : ℕ) : ℤ)),
          ω (u, ((k + i : ℕ) : ℤ)) = .blue := by
      intro k _ hstrip
      obtain ⟨u, hu, hbu⟩ := hstrip 0 (Finset.mem_range.mpr zero_lt_one)
      rw [Finset.mem_Icc, hfl] at hu
      have hbu_eq : (u, ((k + 0 : ℕ) : ℤ)) = (10, 0) := by
        dsimp only [ω] at hbu; split_ifs at hbu; simp_all
      have := (Prod.mk.inj hbu_eq).1; omega
    have hred1 (xLo : ℤ) (hx : xLo = ((1 : ℕ) : ℤ) ∨ xLo = -1) : ∀ j ∈ Finset.range 1,
        ∃ y ≤ (1 : ℕ), ω (xLo + (j : ℤ), (y : ℤ)) = .red := by
      intro j hj; have hj0 : j = 0 := by rw [Finset.mem_range] at hj; omega
      subst hj0; refine ⟨1, le_rfl, ?_⟩; rcases hx with rfl | rfl <;> decide
    refine not_eventuallyBlue_of_oneDim_walls (ρ := 1) (τ := 1) (Y := 1) (M_G := 3)
      (xPlusLo := 1) (xMinusLo := -1) one_pos le_rfl (by omega)
      (by norm_num [Nat.floor_one]) (by norm_num [Nat.floor_one])
      (by norm_num [Nat.floor_one]) coin
      (fun u hu hbu ↦ by
        rw [Finset.mem_Icc] at hu
        have hbu_eq : (u, (0 : ℤ)) = (10, 0) := by
          dsimp only [ω] at hbu; split_ifs at hbu; simp_all
        have := (Prod.mk.inj hbu_eq).1; omega)
      ⟨hred1 ((1 : ℕ) : ℤ) (Or.inl rfl), hnoStrip ((1 : ℕ) : ℤ) (by omega)⟩
      ⟨hred1 (-1) (Or.inr rfl), hnoStrip (-1) (by omega)⟩
  · exact eventuallyBlue_of_init (by simp [ω])
  · have := isProbabilityMeasure_growthMeasure
      (p := (1 / 4 : ℝ)) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    have := isProbabilityMeasure_siteColorLaw
      (p := (1 / 4 : ℝ)) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    let μ := growthMeasure (1 / 4 : ℝ) (1 / 4)
    have hm_eval : Measurable fun ω : ℤ × ℤ → SiteColor ↦ ω (0, 0) := measurable_pi_apply (0, 0)
    have hpt (c : SiteColor) :
        μ.real {u | u.1 (0, 0) = c} = (siteColorLaw (1 / 4) (1 / 4) {c}).toReal := by
      rw [show {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | u.1 (0, 0) = c} =
          {ω : ℤ × ℤ → SiteColor | ω (0, 0) = c} ×ˢ Set.univ by ext; simp,
        measureReal_def, show μ = (initConfigMeasure (1 / 4) (1 / 4)).prod fairCoinMeasure from
          growthMeasure_def _ _,
        Measure.prod_prod, measure_univ, mul_one,
        show {ω : ℤ × ℤ → SiteColor | ω (0, 0) = c} = (fun ω ↦ ω (0, 0)) ⁻¹' {c} from rfl,
        ← Measure.map_apply hm_eval (measurableSet_singleton c),
        initConfigMeasure_def, Measure.infinitePi_map_eval]
    have hb_le : (1 / 4 : ℝ) ≤ μ.real
        {u | eventuallyBlue (horizNbhd 1) (vertNbhd 1) 1 u.1 u.2 (0, 0)} := by
      have hb_eq : μ.real {u | u.1 (0, 0) = .blue} = 1 / 4 := by
        rw [hpt .blue, siteColorLaw_blue]; norm_num
      exact hb_eq ▸ measureReal_mono (fun _ h ↦ eventuallyBlue_of_init h) (measure_ne_top _ _)
    have hr_le : μ.real {u | eventuallyBlue (horizNbhd 1) (vertNbhd 1) 1 u.1 u.2 (0, 0)} ≤
        3 / 4 := by
      have hr_eq : μ.real {u | u.1 (0, 0) = .red} = 1 / 4 := by
        rw [hpt .red, siteColorLaw_red]; norm_num
      have hmeas_r : MeasurableSet
          {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | u.1 (0, 0) = .red} :=
        ((measurableSet_singleton SiteColor.red).preimage hm_eval).preimage measurable_fst
      have hsub : {u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
            eventuallyBlue (horizNbhd 1) (vertNbhd 1) 1 u.1 u.2 (0, 0)} ⊆
          {u | u.1 (0, 0) = .red}ᶜ := fun _ hb hred ↦
        not_eventuallyBlue_and_eventuallyRed one_pos ⟨hb, eventuallyRed_of_init hred⟩
      have hm := (measureReal_mono hsub (measure_ne_top μ _)).trans_eq
        (probReal_compl_eq_one_sub hmeas_r)
      linarith
    exact ⟨by linarith, by linarith⟩

end OneDimLongRangeUpperAndThreePhases

end Papers.arxiv_2405_14723
