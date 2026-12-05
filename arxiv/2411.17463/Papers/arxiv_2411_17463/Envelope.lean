module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eléa Prat, Richard M. Lusby, Juan Miguel
   Morales, Salvador Pineda, Pierre Pinson, "How long is long enough? Finite-horizon
   approximation of energy storage scheduling problems", arXiv:2411.17463,
   https://arxiv.org/abs/2411.17463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.EnergyStorage.Basic
public import PaperLib.Optimization.Control.EnergyStorage.Reachability
public import Papers.arxiv_2411_17463.Defs
public import Papers.arxiv_2411_17463.PerturbationStep

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Fixed-Endpoint State Envelopes (Lemma 1, Corollary 1, Lemma 2)

Formalizes the lexicographic well-founded induction proving fixed-endpoint upper, lower, and
sandwiched optimal state envelopes (`lemma1_upper`, `lemma1_lower`, `lemma1`, `corol1`), prefix
coincidence and suffix ordering from an equal intermediate state (`lemma2`), and the explicit
negative-price counterexample (`negPrice_counterexample_lemma1_and_corol1`) from Appendix A
(`sections/appendix.tex`, L10--358) of Prat, Lusby, Morales, Pineda, and Pinson
(`arXiv:2411.17463`), under standard Lean axioms.

## Main declarations

- **General fixed-endpoint state envelope theorems**:
  `Papers.arxiv_2411_17463.exists_isMaxOn_fixedEnd_le`,
  `Papers.arxiv_2411_17463.exists_isMaxOn_fixedEnd_ge`,
  `Papers.arxiv_2411_17463.exists_isMaxOn_fixedEnd_sandwiched`,
  `Papers.arxiv_2411_17463.exists_isMaxOn_fixedEnd_sandwiched_of_optimal`, together with
  lossless round-trip counterparts (`*_of_roundTripEff_eq_one`).
- **Paper Lemma 1, Corollary 1, and Lemma 2 (`lemma1`, `corol1`, `lemma2`)**:
  `Papers.arxiv_2411_17463.lemma1_upper`, `Papers.arxiv_2411_17463.lemma1_lower`,
  `Papers.arxiv_2411_17463.lemma1`, `Papers.arxiv_2411_17463.corol1`,
  `Papers.arxiv_2411_17463.lemma2`.
- **Negative-price counterexample**:
  `Papers.arxiv_2411_17463.negPrice_counterexample_lemma1_and_corol1`.

## Source correspondence

- `sections/appendix.tex` (`lemma1` at L10--325, `corol1` at
  L328--343, `lemma2` at L347--358).

## Formalization Notes

See `README.md#formalization-notes` regarding the necessity of nonnegative prices or lossless
round-trip conversion (`dev.roundTripEff = 1`) for `lemma1` and `corol1`.
-/

public section

namespace Papers.arxiv_2411_17463

open EnergyStorage

/-! ### Lexicographic well-founded induction and optimal state envelope theorems -/

private noncomputable def excursionPair {T : ℕ} (A : Finset (Fin (T + 1))) :
    Option (Fin T × Fin T) :=
  if h : ∃ p : Fin T × Fin T, p.1 < p.2 ∧ p.1.castSucc ∉ A ∧
      (∀ s : Fin (T + 1), p.1.1 < s.1 → s.1 ≤ p.2.1 → s ∈ A) ∧ p.2.succ ∉ A
  then some (Classical.choose h) else none

private lemma excursionPair_spec {T : ℕ} {A : Finset (Fin (T + 1))} {t₁ t₂ : Fin T}
    (h : excursionPair A = some (t₁, t₂)) :
    t₁ < t₂ ∧ t₁.castSucc ∉ A ∧ (∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 → s ∈ A) ∧
      t₂.succ ∉ A := by
  classical
  dsimp [excursionPair] at h
  split_ifs at h with hex
  have hp : Classical.choose hex = (t₁, t₂) := Option.some.inj h
  have hspec := Classical.choose_spec hex
  rwa [hp] at hspec

private lemma excursionPair_some_of_exists {T : ℕ} {A : Finset (Fin (T + 1))}
    (hex : ∃ t₁ t₂ : Fin T, t₁ < t₂ ∧ t₁.castSucc ∉ A ∧
      (∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 → s ∈ A) ∧ t₂.succ ∉ A) :
    ∃ t₁ t₂ : Fin T, excursionPair A = some (t₁, t₂) := by
  classical
  obtain ⟨t₁₀, t₂₀, h⟩ := hex
  have hex' : ∃ p : Fin T × Fin T, p.1 < p.2 ∧ p.1.castSucc ∉ A ∧
      (∀ s : Fin (T + 1), p.1.1 < s.1 → s.1 ≤ p.2.1 → s ∈ A) ∧ p.2.succ ∉ A :=
    ⟨(t₁₀, t₂₀), h⟩
  refine ⟨(Classical.choose hex').1, (Classical.choose hex').2, ?_⟩
  simp only [excursionPair, hex', ↓reduceDIte]

/-- General tube-bounded upper-envelope theorem: given a fixed-endpoint maximizer `xHigh` at
terminal state `sHigh ≥ sEnd`, an initial fixed-endpoint maximizer `x₀` at `sEnd`, and a lower
barrier `low` lying between `dev.sMin` and both `xHigh` and `x₀`, there exists a maximizer
`xStar` at `sEnd` satisfying
`∀ t : Fin (T + 1), low t ≤ xStar.state t ∧ xStar.state t ≤ xHigh.state t`. -/
theorem exists_isMaxOn_fixedEnd_le_and_ge_bound (dev : Device) (hdev : dev.Valid) (s0 : ℝ)
    (T : ℕ) (price : Fin T → ℝ)
    (hprice : (∀ t : Fin T, 0 ≤ price t) ∨ dev.roundTripEff = 1)
    {sEnd sHigh : ℝ} (hle : sEnd ≤ sHigh) {xHigh x₀ : Schedule T}
    (hxHigh_feas : IsFeasibleFrom dev s0 T xHigh)
    (hxHigh_end : xHigh.state (Fin.last T) = sHigh)
    (hxHigh_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sHigh} xHigh)
    (hx₀_feas : IsFeasibleFrom dev s0 T x₀)
    (hx₀_end : x₀.state (Fin.last T) = sEnd)
    (hx₀_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} x₀)
    (low : Fin (T + 1) → ℝ) (hlow_min : ∀ t : Fin T, dev.sMin ≤ low t.succ)
    (hlow_le : ∀ t : Fin (T + 1), low t ≤ xHigh.state t)
    (hlow_x₀ : ∀ t : Fin (T + 1), low t ≤ x₀.state t) :
    ∃ xStar : Schedule T, IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
      (∀ t : Fin (T + 1), low t ≤ xStar.state t) ∧
      (∀ t : Fin (T + 1), xStar.state t ≤ xHigh.state t) := by
  classical
  let Aof : Schedule T → Finset (Fin (T + 1)) := fun x ↦
    Finset.univ.filter (fun s : Fin (T + 1) ↦ xHigh.state s < x.state s)
  let m₂ : Schedule T → ℕ := fun x ↦
    match excursionPair (Aof x) with
    | some (t₁, t₂) => (if 0 < x.pCharge t₁ then 1 else 0) + (if 0 < x.pDischarge t₂ then 1 else 0)
    | none => 0
  have hm₂_le : ∀ x : Schedule T, m₂ x ≤ 2 := by
    intro x; dsimp [m₂]
    cases h : excursionPair (Aof x) with
    | none => simp
    | some p => simp; split_ifs <;> omega
  let measure : Schedule T → ℕ := fun x ↦ 3 * (Aof x).card + m₂ x
  have hind : ∀ n : ℕ, ∀ x : Schedule T, measure x = n →
      IsFeasibleFrom dev s0 T x → x.state (Fin.last T) = sEnd →
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} x →
      (∀ t : Fin (T + 1), low t ≤ x.state t) →
      ∃ xStar : Schedule T, IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
        IsMaxOn (objective dev T price)
          {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
        (∀ t : Fin (T + 1), low t ≤ xStar.state t) ∧
        (∀ t : Fin (T + 1), xStar.state t ≤ xHigh.state t) := by
    intro n
    refine Nat.strongRecOn n fun k ih x hk hx_feas hx_end hx_max hx_low ↦ ?_
    by_cases hall : ∀ t : Fin (T + 1), x.state t ≤ xHigh.state t
    · exact ⟨x, hx_feas, hx_end, hx_max, hx_low, hall⟩
    · have h0 : x.state 0 ≤ xHigh.state 0 := by rw [hx_feas.state_zero, hxHigh_feas.state_zero]
      have hT : x.state (Fin.last T) ≤ xHigh.state (Fin.last T) := by
        rw [hx_end, hxHigh_end]; exact hle
      obtain ⟨t₁₀, t₂₀, ht₀, h1₀, hseg₀, h2₀⟩ :=
        exists_excursion_of_not_le x xHigh h0 hT hall
      obtain ⟨t₁, t₂, hex_eq⟩ := excursionPair_some_of_exists (A := Aof x)
        ⟨t₁₀, t₂₀, ht₀, by simp [Aof, not_lt.mpr h1₀],
          fun s hs1 hs2 ↦ by simp [Aof, hseg₀ s hs1 hs2], by simp [Aof, not_lt.mpr h2₀]⟩
      obtain ⟨ht, h1_mem, hseg_mem, h2_mem⟩ := excursionPair_spec hex_eq
      have h1_pre : x.state t₁.castSucc ≤ xHigh.state t₁.castSucc := by simpa [Aof] using h1_mem
      have hseg : ∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 → xHigh.state s < x.state s :=
        fun s hs1 hs2 ↦ by simpa [Aof] using hseg_mem s hs1 hs2
      have h2_post : x.state t₂.succ ≤ xHigh.state t₂.succ := by simpa [Aof] using h2_mem
      obtain ⟨ε, hε_pos, hx'_feas, hx'_end, hx'_low, hdrop⟩ :=
        decreaseSegment_step_exists hdev hx_feas hxHigh_feas ht h1_pre hseg h2_post
          low hlow_min hlow_le
      set x' := decreaseSegment dev x t₁ t₂ ε
      have hobj_eq : objective dev T price x' = objective dev T price x :=
        (segment_objective_eq_of_optimal hdev price hprice hx_feas (hx_end ▸ hx_max)
          hxHigh_feas (hxHigh_end ▸ hxHigh_max) ht h1_pre hseg h2_post ε).1
      have hx'_max : IsMaxOn (objective dev T price)
          {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} x' := by
        intro y hy; rw [hobj_eq]; exact hx_max hy
      have hm_lt : measure x' < k := by
        rw [← hk]
        rcases hdrop with hcard | ⟨hAeq, hm2_lt⟩
        · have h2 := hm₂_le x'
          change 3 * (Aof x').card + m₂ x' < 3 * (Aof x).card + m₂ x
          change (Aof x').card < (Aof x).card at hcard
          omega
        · have hAeq' : Aof x' = Aof x := hAeq
          change 3 * (Aof x').card + m₂ x' < 3 * (Aof x).card + m₂ x
          simp only [m₂, hAeq', hex_eq]
          omega
      exact ih (measure x') hm_lt x' rfl hx'_feas (hx'_end.trans hx_end) hx'_max (hx'_low hx_low)
  exact hind (measure x₀) x₀ rfl hx₀_feas hx₀_end hx₀_max hlow_x₀

/-- General tube-bounded lower-envelope theorem: given a fixed-endpoint maximizer `xLow` at
terminal state `sLow ≤ sEnd`, an initial fixed-endpoint maximizer `x₀` at `sEnd`, and an upper
barrier `high` lying between both `xLow`, `x₀` and `dev.sMax`, there exists a maximizer
`xStar` at `sEnd` satisfying
`∀ t : Fin (T + 1), xLow.state t ≤ xStar.state t ∧ xStar.state t ≤ high t`. -/
theorem exists_isMaxOn_fixedEnd_ge_and_le_bound (dev : Device) (hdev : dev.Valid) (s0 : ℝ)
    (T : ℕ) (price : Fin T → ℝ)
    (hprice : (∀ t : Fin T, 0 ≤ price t) ∨ dev.roundTripEff = 1)
    {sLow sEnd : ℝ} (hle : sLow ≤ sEnd) {xLow x₀ : Schedule T}
    (hxLow_feas : IsFeasibleFrom dev s0 T xLow)
    (hxLow_end : xLow.state (Fin.last T) = sLow)
    (hxLow_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sLow} xLow)
    (hx₀_feas : IsFeasibleFrom dev s0 T x₀)
    (hx₀_end : x₀.state (Fin.last T) = sEnd)
    (hx₀_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} x₀)
    (high : Fin (T + 1) → ℝ) (hhigh_max : ∀ t : Fin T, high t.succ ≤ dev.sMax)
    (hle_high : ∀ t : Fin (T + 1), xLow.state t ≤ high t)
    (hx₀_high : ∀ t : Fin (T + 1), x₀.state t ≤ high t) :
    ∃ xStar : Schedule T, IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
      (∀ t : Fin (T + 1), xLow.state t ≤ xStar.state t) ∧
      (∀ t : Fin (T + 1), xStar.state t ≤ high t) := by
  classical
  let Aof : Schedule T → Finset (Fin (T + 1)) := fun x ↦
    Finset.univ.filter (fun s : Fin (T + 1) ↦ x.state s < xLow.state s)
  let m₂ : Schedule T → ℕ := fun x ↦
    match excursionPair (Aof x) with
    | some (t₁, t₂) => (if 0 < x.pDischarge t₁ then 1 else 0) + (if 0 < x.pCharge t₂ then 1 else 0)
    | none => 0
  have hm₂_le : ∀ x : Schedule T, m₂ x ≤ 2 := by
    intro x; dsimp [m₂]
    cases h : excursionPair (Aof x) with
    | none => simp
    | some p => simp; split_ifs <;> omega
  let measure : Schedule T → ℕ := fun x ↦ 3 * (Aof x).card + m₂ x
  have hind : ∀ n : ℕ, ∀ x : Schedule T, measure x = n →
      IsFeasibleFrom dev s0 T x → x.state (Fin.last T) = sEnd →
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} x →
      (∀ t : Fin (T + 1), x.state t ≤ high t) →
      ∃ xStar : Schedule T, IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
        IsMaxOn (objective dev T price)
          {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
        (∀ t : Fin (T + 1), xLow.state t ≤ xStar.state t) ∧
        (∀ t : Fin (T + 1), xStar.state t ≤ high t) := by
    intro n
    refine Nat.strongRecOn n fun k ih x hk hx_feas hx_end hx_max hx_high ↦ ?_
    by_cases hall : ∀ t : Fin (T + 1), xLow.state t ≤ x.state t
    · exact ⟨x, hx_feas, hx_end, hx_max, hall, hx_high⟩
    · have h0 : xLow.state 0 ≤ x.state 0 := by rw [hxLow_feas.state_zero, hx_feas.state_zero]
      have hT : xLow.state (Fin.last T) ≤ x.state (Fin.last T) := by
        rw [hxLow_end, hx_end]; exact hle
      obtain ⟨t₁₀, t₂₀, ht₀, h1₀, hseg₀, h2₀⟩ :=
        exists_excursion_of_not_le xLow x h0 hT hall
      obtain ⟨t₁, t₂, hex_eq⟩ := excursionPair_some_of_exists (A := Aof x)
        ⟨t₁₀, t₂₀, ht₀, by simp [Aof, not_lt.mpr h1₀],
          fun s hs1 hs2 ↦ by simp [Aof, hseg₀ s hs1 hs2], by simp [Aof, not_lt.mpr h2₀]⟩
      obtain ⟨ht, h1_mem, hseg_mem, h2_mem⟩ := excursionPair_spec hex_eq
      have h1_pre : xLow.state t₁.castSucc ≤ x.state t₁.castSucc := by simpa [Aof] using h1_mem
      have hseg : ∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 → x.state s < xLow.state s :=
        fun s hs1 hs2 ↦ by simpa [Aof] using hseg_mem s hs1 hs2
      have h2_post : xLow.state t₂.succ ≤ x.state t₂.succ := by simpa [Aof] using h2_mem
      obtain ⟨ε, hε_pos, hx'_feas, hx'_end, hx'_high, hdrop⟩ :=
        increaseSegment_step_exists hdev hxLow_feas hx_feas ht h1_pre hseg h2_post
          high hhigh_max hle_high
      set x' := increaseSegment dev x t₁ t₂ ε
      have hobj_eq : objective dev T price x' = objective dev T price x :=
        (segment_objective_eq_of_optimal hdev price hprice hxLow_feas (hxLow_end ▸ hxLow_max)
          hx_feas (hx_end ▸ hx_max) ht h1_pre hseg h2_post ε).2
      have hx'_max : IsMaxOn (objective dev T price)
          {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} x' := by
        intro y hy; rw [hobj_eq]; exact hx_max hy
      have hm_lt : measure x' < k := by
        rw [← hk]
        rcases hdrop with hcard | ⟨hAeq, hm2_lt⟩
        · have h2 := hm₂_le x'
          change 3 * (Aof x').card + m₂ x' < 3 * (Aof x).card + m₂ x
          change (Aof x').card < (Aof x).card at hcard
          omega
        · have hAeq' : Aof x' = Aof x := hAeq
          change 3 * (Aof x').card + m₂ x' < 3 * (Aof x).card + m₂ x
          simp only [m₂, hAeq', hex_eq]
          omega
      exact ih (measure x') hm_lt x' rfl hx'_feas (hx'_end.trans hx_end) hx'_max (hx'_high hx_high)
  exact hind (measure x₀) x₀ rfl hx₀_feas hx₀_end hx₀_max hx₀_high

private lemma exists_isMaxOn_fixedEnd_le_aux (dev : Device) (hdev : dev.Valid) (s0 : ℝ)
    (T : ℕ) (price : Fin T → ℝ)
    (hprice : (∀ t : Fin T, 0 ≤ price t) ∨ dev.roundTripEff = 1)
    {sEnd sHigh : ℝ} (hle : sEnd ≤ sHigh) {xHigh : Schedule T}
    (hxHigh_feas : IsFeasibleFrom dev s0 T xHigh)
    (hxHigh_end : xHigh.state (Fin.last T) = sHigh)
    (hxHigh_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sHigh} xHigh)
    (hne : {y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd}.Nonempty) :
    ∃ xStar : Schedule T, IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
      ∀ t : Fin (T + 1), xStar.state t ≤ xHigh.state t := by
  obtain ⟨x₀, ⟨hx₀_feas, hx₀_end⟩, hx₀_max⟩ :=
    IsCompact.exists_isMaxOn
      (isCompact_feasibleFromSet_fixedEnd hdev.etaCharge_pos hdev.etaDischarge_pos s0 sEnd T)
      hne (continuous_objective dev T price).continuousOn
  let low : Fin (T + 1) → ℝ := Fin.cases (xHigh.state 0) (fun _ ↦ dev.sMin)
  have hlow_min : ∀ t : Fin T, dev.sMin ≤ low t.succ := fun t ↦ by simp [low]
  have hlow_le : ∀ t : Fin (T + 1), low t ≤ xHigh.state t :=
    Fin.cases le_rfl (fun t ↦ hxHigh_feas.sMin_le_state t)
  have hlow_x₀ : ∀ t : Fin (T + 1), low t ≤ x₀.state t :=
    Fin.cases (by simp [low, hxHigh_feas.state_zero, hx₀_feas.state_zero])
      (fun t ↦ hx₀_feas.sMin_le_state t)
  obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, _, hle_star⟩ :=
    exists_isMaxOn_fixedEnd_le_and_ge_bound dev hdev s0 T price hprice hle
      hxHigh_feas hxHigh_end hxHigh_max hx₀_feas hx₀_end hx₀_max low hlow_min hlow_le hlow_x₀
  exact ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hle_star⟩

private lemma exists_isMaxOn_fixedEnd_ge_aux (dev : Device) (hdev : dev.Valid) (s0 : ℝ)
    (T : ℕ) (price : Fin T → ℝ)
    (hprice : (∀ t : Fin T, 0 ≤ price t) ∨ dev.roundTripEff = 1)
    {sLow sEnd : ℝ} (hle : sLow ≤ sEnd) {xLow : Schedule T}
    (hxLow_feas : IsFeasibleFrom dev s0 T xLow)
    (hxLow_end : xLow.state (Fin.last T) = sLow)
    (hxLow_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sLow} xLow)
    (hne : {y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd}.Nonempty) :
    ∃ xStar : Schedule T, IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
      ∀ t : Fin (T + 1), xLow.state t ≤ xStar.state t := by
  obtain ⟨x₀, ⟨hx₀_feas, hx₀_end⟩, hx₀_max⟩ :=
    IsCompact.exists_isMaxOn
      (isCompact_feasibleFromSet_fixedEnd hdev.etaCharge_pos hdev.etaDischarge_pos s0 sEnd T)
      hne (continuous_objective dev T price).continuousOn
  let high : Fin (T + 1) → ℝ := Fin.cases (xLow.state 0) (fun _ ↦ dev.sMax)
  have hhigh_max : ∀ t : Fin T, high t.succ ≤ dev.sMax := fun t ↦ by simp [high]
  have hle_high : ∀ t : Fin (T + 1), xLow.state t ≤ high t :=
    Fin.cases le_rfl (fun t ↦ hxLow_feas.state_le_sMax t)
  have hx₀_high : ∀ t : Fin (T + 1), x₀.state t ≤ high t :=
    Fin.cases (by simp [high, hx₀_feas.state_zero, hxLow_feas.state_zero])
      (fun t ↦ hx₀_feas.state_le_sMax t)
  obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hge_star, _⟩ :=
    exists_isMaxOn_fixedEnd_ge_and_le_bound dev hdev s0 T price hprice hle
      hxLow_feas hxLow_end hxLow_max hx₀_feas hx₀_end hx₀_max high hhigh_max hle_high hx₀_high
  exact ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hge_star⟩

/-- Upper state envelope theorem for fixed-endpoint optimal schedules under nonnegative prices. -/
theorem exists_isMaxOn_fixedEnd_le (dev : Device) (hdev : dev.Valid) (s0 : ℝ)
    (T : ℕ) (price : Fin T → ℝ) (hprice : ∀ t : Fin T, 0 ≤ price t)
    {sEnd sHigh : ℝ} (hle : sEnd ≤ sHigh) {xHigh : Schedule T}
    (hxHigh_feas : IsFeasibleFrom dev s0 T xHigh)
    (hxHigh_end : xHigh.state (Fin.last T) = sHigh)
    (hxHigh_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sHigh} xHigh)
    (hne : {y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd}.Nonempty) :
    ∃ xStar : Schedule T, IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
      ∀ t : Fin (T + 1), xStar.state t ≤ xHigh.state t :=
  exists_isMaxOn_fixedEnd_le_aux dev hdev s0 T price (Or.inl hprice) hle
    hxHigh_feas hxHigh_end hxHigh_max hne

/-- Upper state envelope theorem for fixed-endpoint optimal schedules under lossless conversion. -/
theorem exists_isMaxOn_fixedEnd_le_of_roundTripEff_eq_one (dev : Device) (hdev : dev.Valid)
    (s0 : ℝ) (T : ℕ) (price : Fin T → ℝ) (hη : dev.roundTripEff = 1)
    {sEnd sHigh : ℝ} (hle : sEnd ≤ sHigh) {xHigh : Schedule T}
    (hxHigh_feas : IsFeasibleFrom dev s0 T xHigh)
    (hxHigh_end : xHigh.state (Fin.last T) = sHigh)
    (hxHigh_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sHigh} xHigh)
    (hne : {y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd}.Nonempty) :
    ∃ xStar : Schedule T, IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
      ∀ t : Fin (T + 1), xStar.state t ≤ xHigh.state t :=
  exists_isMaxOn_fixedEnd_le_aux dev hdev s0 T price (Or.inr hη) hle
    hxHigh_feas hxHigh_end hxHigh_max hne

/-- Lower state envelope theorem for fixed-endpoint optimal schedules under nonnegative prices. -/
theorem exists_isMaxOn_fixedEnd_ge (dev : Device) (hdev : dev.Valid) (s0 : ℝ)
    (T : ℕ) (price : Fin T → ℝ) (hprice : ∀ t : Fin T, 0 ≤ price t)
    {sLow sEnd : ℝ} (hle : sLow ≤ sEnd) {xLow : Schedule T}
    (hxLow_feas : IsFeasibleFrom dev s0 T xLow)
    (hxLow_end : xLow.state (Fin.last T) = sLow)
    (hxLow_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sLow} xLow)
    (hne : {y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd}.Nonempty) :
    ∃ xStar : Schedule T, IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
      ∀ t : Fin (T + 1), xLow.state t ≤ xStar.state t :=
  exists_isMaxOn_fixedEnd_ge_aux dev hdev s0 T price (Or.inl hprice) hle
    hxLow_feas hxLow_end hxLow_max hne

/-- Lower state envelope theorem for fixed-endpoint optimal schedules under lossless conversion. -/
theorem exists_isMaxOn_fixedEnd_ge_of_roundTripEff_eq_one (dev : Device) (hdev : dev.Valid)
    (s0 : ℝ) (T : ℕ) (price : Fin T → ℝ) (hη : dev.roundTripEff = 1)
    {sLow sEnd : ℝ} (hle : sLow ≤ sEnd) {xLow : Schedule T}
    (hxLow_feas : IsFeasibleFrom dev s0 T xLow)
    (hxLow_end : xLow.state (Fin.last T) = sLow)
    (hxLow_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sLow} xLow)
    (hne : {y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd}.Nonempty) :
    ∃ xStar : Schedule T, IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
      ∀ t : Fin (T + 1), xLow.state t ≤ xStar.state t :=
  exists_isMaxOn_fixedEnd_ge_aux dev hdev s0 T price (Or.inr hη) hle
    hxLow_feas hxLow_end hxLow_max hne

/-- Sandwiched state envelope theorem for ordered optimal schedules under nonnegative prices. -/
theorem exists_isMaxOn_fixedEnd_sandwiched (dev : Device) (hdev : dev.Valid) (s0 : ℝ)
    (T : ℕ) (price : Fin T → ℝ) (hprice : ∀ t : Fin T, 0 ≤ price t)
    {sLow sEnd sHigh : ℝ} (hLowEnd : sLow ≤ sEnd) (hEndHigh : sEnd ≤ sHigh)
    {xLow xHigh : Schedule T}
    (hxLow_feas : IsFeasibleFrom dev s0 T xLow)
    (hxLow_end : xLow.state (Fin.last T) = sLow)
    (hxLow_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sLow} xLow)
    (hxHigh_feas : IsFeasibleFrom dev s0 T xHigh)
    (hxHigh_end : xHigh.state (Fin.last T) = sHigh)
    (hxHigh_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sHigh} xHigh)
    (hLowHigh : ∀ t : Fin (T + 1), xLow.state t ≤ xHigh.state t)
    (hne : {y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd}.Nonempty) :
    ∃ xStar : Schedule T, IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
      ∀ t : Fin (T + 1), xLow.state t ≤ xStar.state t ∧ xStar.state t ≤ xHigh.state t := by
  obtain ⟨x₀, hx₀_feas, hx₀_end, hx₀_max, hx₀_ge⟩ :=
    exists_isMaxOn_fixedEnd_ge dev hdev s0 T price hprice hLowEnd hxLow_feas hxLow_end hxLow_max hne
  obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hge_star, hle_star⟩ :=
    exists_isMaxOn_fixedEnd_le_and_ge_bound dev hdev s0 T price (Or.inl hprice) hEndHigh
      hxHigh_feas hxHigh_end hxHigh_max hx₀_feas hx₀_end hx₀_max
      xLow.state hxLow_feas.sMin_le_state hLowHigh hx₀_ge
  exact ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, fun t ↦ ⟨hge_star t, hle_star t⟩⟩

/-- Sandwiched state envelope theorem for ordered optimal schedules under lossless conversion. -/
theorem exists_isMaxOn_fixedEnd_sandwiched_of_roundTripEff_eq_one (dev : Device) (hdev : dev.Valid)
    (s0 : ℝ) (T : ℕ) (price : Fin T → ℝ) (hη : dev.roundTripEff = 1)
    {sLow sEnd sHigh : ℝ} (hLowEnd : sLow ≤ sEnd) (hEndHigh : sEnd ≤ sHigh)
    {xLow xHigh : Schedule T}
    (hxLow_feas : IsFeasibleFrom dev s0 T xLow)
    (hxLow_end : xLow.state (Fin.last T) = sLow)
    (hxLow_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sLow} xLow)
    (hxHigh_feas : IsFeasibleFrom dev s0 T xHigh)
    (hxHigh_end : xHigh.state (Fin.last T) = sHigh)
    (hxHigh_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sHigh} xHigh)
    (hLowHigh : ∀ t : Fin (T + 1), xLow.state t ≤ xHigh.state t)
    (hne : {y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd}.Nonempty) :
    ∃ xStar : Schedule T, IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
      ∀ t : Fin (T + 1), xLow.state t ≤ xStar.state t ∧ xStar.state t ≤ xHigh.state t := by
  obtain ⟨x₀, hx₀_feas, hx₀_end, hx₀_max, hx₀_ge⟩ :=
    exists_isMaxOn_fixedEnd_ge_of_roundTripEff_eq_one dev hdev s0 T price hη hLowEnd
      hxLow_feas hxLow_end hxLow_max hne
  obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hge_star, hle_star⟩ :=
    exists_isMaxOn_fixedEnd_le_and_ge_bound dev hdev s0 T price (Or.inr hη) hEndHigh
      hxHigh_feas hxHigh_end hxHigh_max hx₀_feas hx₀_end hx₀_max
      xLow.state hxLow_feas.sMin_le_state hLowHigh hx₀_ge
  exact ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, fun t ↦ ⟨hge_star t, hle_star t⟩⟩

/-- Unordered sandwiching theorem: from a fixed-endpoint maximizer `xHigh` at `sHigh` and
nonempty fixed-endpoint feasible sets at `sLow ≤ sEnd ≤ sHigh` under nonnegative prices, there exist
ordered maximizers `xLow'`, `xStar`, `xHigh` with
`∀ t : Fin (T + 1), xLow'.state t ≤ xStar.state t ∧ xStar.state t ≤ xHigh.state t`. -/
theorem exists_isMaxOn_fixedEnd_sandwiched_of_optimal (dev : Device) (hdev : dev.Valid) (s0 : ℝ)
    (T : ℕ) (price : Fin T → ℝ) (hprice : ∀ t : Fin T, 0 ≤ price t)
    {sLow sEnd sHigh : ℝ} (hLowEnd : sLow ≤ sEnd) (hEndHigh : sEnd ≤ sHigh)
    (hneLow : {y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sLow}.Nonempty)
    {xHigh : Schedule T}
    (hxHigh_feas : IsFeasibleFrom dev s0 T xHigh)
    (hxHigh_end : xHigh.state (Fin.last T) = sHigh)
    (hxHigh_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sHigh} xHigh)
    (hne : {y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd}.Nonempty) :
    ∃ xLow' xStar : Schedule T,
      IsFeasibleFrom dev s0 T xLow' ∧ xLow'.state (Fin.last T) = sLow ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sLow} xLow' ∧
      IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
      ∀ t : Fin (T + 1), xLow'.state t ≤ xStar.state t ∧ xStar.state t ≤ xHigh.state t := by
  obtain ⟨xLow', hxLow'_feas, hxLow'_end, hxLow'_max, hLowHigh⟩ :=
    exists_isMaxOn_fixedEnd_le dev hdev s0 T price hprice (hLowEnd.trans hEndHigh)
      hxHigh_feas hxHigh_end hxHigh_max hneLow
  obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hsand⟩ :=
    exists_isMaxOn_fixedEnd_sandwiched dev hdev s0 T price hprice hLowEnd hEndHigh
      hxLow'_feas hxLow'_end hxLow'_max hxHigh_feas hxHigh_end hxHigh_max hLowHigh hne
  exact ⟨xLow', xStar, hxLow'_feas, hxLow'_end, hxLow'_max,
    hxStar_feas, hxStar_end, hxStar_max, hsand⟩

/-- Unordered sandwiching theorem under lossless round-trip conversion `dev.roundTripEff = 1`. -/
theorem exists_isMaxOn_fixedEnd_sandwiched_of_optimal_of_roundTripEff_eq_one (dev : Device)
    (hdev : dev.Valid) (s0 : ℝ) (T : ℕ) (price : Fin T → ℝ) (hη : dev.roundTripEff = 1)
    {sLow sEnd sHigh : ℝ} (hLowEnd : sLow ≤ sEnd) (hEndHigh : sEnd ≤ sHigh)
    (hneLow : {y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sLow}.Nonempty)
    {xHigh : Schedule T}
    (hxHigh_feas : IsFeasibleFrom dev s0 T xHigh)
    (hxHigh_end : xHigh.state (Fin.last T) = sHigh)
    (hxHigh_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sHigh} xHigh)
    (hne : {y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd}.Nonempty) :
    ∃ xLow' xStar : Schedule T,
      IsFeasibleFrom dev s0 T xLow' ∧ xLow'.state (Fin.last T) = sLow ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sLow} xLow' ∧
      IsFeasibleFrom dev s0 T xStar ∧ xStar.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} xStar ∧
      ∀ t : Fin (T + 1), xLow'.state t ≤ xStar.state t ∧ xStar.state t ≤ xHigh.state t := by
  obtain ⟨xLow', hxLow'_feas, hxLow'_end, hxLow'_max, hLowHigh⟩ :=
    exists_isMaxOn_fixedEnd_le_of_roundTripEff_eq_one dev hdev s0 T price hη
      (hLowEnd.trans hEndHigh) hxHigh_feas hxHigh_end hxHigh_max hneLow
  obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hsand⟩ :=
    exists_isMaxOn_fixedEnd_sandwiched_of_roundTripEff_eq_one dev hdev s0 T price hη
      hLowEnd hEndHigh hxLow'_feas hxLow'_end hxLow'_max hxHigh_feas hxHigh_end hxHigh_max
      hLowHigh hne
  exact ⟨xLow', xStar, hxLow'_feas, hxLow'_end, hxLow'_max,
    hxStar_feas, hxStar_end, hxStar_max, hsand⟩


/-! ### Lemma 1: Upper and lower fixed-endpoint state envelopes -/

private lemma nonempty_fixedEndSet_of_mem_Icc {dev : Device} (hdev : dev.Valid) (T : ℕ)
    {sEnd : ℝ} (hsEnd : sEnd ∈ Set.Icc (minReachable dev T) (maxReachable dev T)) :
    {y : Schedule T |
      IsFeasibleFrom dev dev.sInit T y ∧ y.state (Fin.last T) = sEnd}.Nonempty :=
  let ⟨x₀, hx₀_feas, hx₀_end⟩ := exists_isFeasible_state_eq_of_mem_Icc hdev T hsEnd
  ⟨x₀, hx₀_feas, hx₀_end⟩

/-- Fixed-endpoint upper state envelope: under nonnegative prices or lossless conversion, for any
`xHigh ∈ maxEndOptSet dev T price` and any `sEnd ∈ [minReachable dev T, maxReachable dev T]`, there
exists `xStar ∈ fixedEndOptSet dev T price sEnd` with `xStar.state t ≤ xHigh.state t` for all
`t : Fin (T + 1)`. -/
theorem lemma1_upper {dev : Device} (hdev : dev.Valid) {T : ℕ} {price : Fin T → ℝ}
    (hprice : (∀ t : Fin T, 0 ≤ price t) ∨ dev.roundTripEff = 1)
    {xHigh : Schedule T} (hxHigh : xHigh ∈ maxEndOptSet dev T price)
    {sEnd : ℝ} (hsEnd : sEnd ∈ Set.Icc (minReachable dev T) (maxReachable dev T)) :
    ∃ xStar ∈ fixedEndOptSet dev T price sEnd,
      ∀ t : Fin (T + 1), xStar.state t ≤ xHigh.state t := by
  rw [mem_maxEndOptSet_iff, mem_fixedEndOptSet_iff] at hxHigh
  rcases hxHigh with ⟨hxHigh_feas, hxHigh_end, hxHigh_max⟩
  have hne := nonempty_fixedEndSet_of_mem_Icc hdev T hsEnd
  rcases hprice with hp | hη
  · obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hle⟩ :=
      exists_isMaxOn_fixedEnd_le dev hdev dev.sInit T price hp hsEnd.2
        hxHigh_feas hxHigh_end hxHigh_max hne
    exact ⟨xStar, mem_fixedEndOptSet_iff.mpr ⟨hxStar_feas, hxStar_end, hxStar_max⟩, hle⟩
  · obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hle⟩ :=
      exists_isMaxOn_fixedEnd_le_of_roundTripEff_eq_one dev hdev dev.sInit T price hη hsEnd.2
        hxHigh_feas hxHigh_end hxHigh_max hne
    exact ⟨xStar, mem_fixedEndOptSet_iff.mpr ⟨hxStar_feas, hxStar_end, hxStar_max⟩, hle⟩

/-- Fixed-endpoint lower state envelope: under nonnegative prices or lossless conversion, for any
`xLow ∈ minEndOptSet dev T price` and any `sEnd ∈ [minReachable dev T, maxReachable dev T]`, there
exists `xStar ∈ fixedEndOptSet dev T price sEnd` with `xLow.state t ≤ xStar.state t` for all
`t : Fin (T + 1)`. -/
theorem lemma1_lower {dev : Device} (hdev : dev.Valid) {T : ℕ} {price : Fin T → ℝ}
    (hprice : (∀ t : Fin T, 0 ≤ price t) ∨ dev.roundTripEff = 1)
    {xLow : Schedule T} (hxLow : xLow ∈ minEndOptSet dev T price)
    {sEnd : ℝ} (hsEnd : sEnd ∈ Set.Icc (minReachable dev T) (maxReachable dev T)) :
    ∃ xStar ∈ fixedEndOptSet dev T price sEnd,
      ∀ t : Fin (T + 1), xLow.state t ≤ xStar.state t := by
  rw [mem_minEndOptSet_iff, mem_fixedEndOptSet_iff] at hxLow
  rcases hxLow with ⟨hxLow_feas, hxLow_end, hxLow_max⟩
  have hne := nonempty_fixedEndSet_of_mem_Icc hdev T hsEnd
  rcases hprice with hp | hη
  · obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hge⟩ :=
      exists_isMaxOn_fixedEnd_ge dev hdev dev.sInit T price hp hsEnd.1
        hxLow_feas hxLow_end hxLow_max hne
    exact ⟨xStar, mem_fixedEndOptSet_iff.mpr ⟨hxStar_feas, hxStar_end, hxStar_max⟩, hge⟩
  · obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hge⟩ :=
      exists_isMaxOn_fixedEnd_ge_of_roundTripEff_eq_one dev hdev dev.sInit T price hη hsEnd.1
        hxLow_feas hxLow_end hxLow_max hne
    exact ⟨xStar, mem_fixedEndOptSet_iff.mpr ⟨hxStar_feas, hxStar_end, hxStar_max⟩, hge⟩

/-- Combined upper and lower fixed-endpoint state envelopes: under nonnegative prices or lossless
conversion, every `xHigh ∈ maxEndOptSet dev T price` upper-bounds some `xStar ∈ fixedEndOptSet dev
T price sEnd` and every `xLow ∈ minEndOptSet dev T price` lower-bounds some `xStar ∈ fixedEndOptSet
dev T price sEnd` for any `sEnd ∈ [minReachable dev T, maxReachable dev T]`. -/
theorem lemma1 {dev : Device} (hdev : dev.Valid) {T : ℕ} {price : Fin T → ℝ}
    (hprice : (∀ t : Fin T, 0 ≤ price t) ∨ dev.roundTripEff = 1) :
    (∀ xHigh ∈ maxEndOptSet dev T price,
      ∀ sEnd ∈ Set.Icc (minReachable dev T) (maxReachable dev T),
      ∃ xStar ∈ fixedEndOptSet dev T price sEnd,
        ∀ t : Fin (T + 1), xStar.state t ≤ xHigh.state t) ∧
    (∀ xLow ∈ minEndOptSet dev T price,
      ∀ sEnd ∈ Set.Icc (minReachable dev T) (maxReachable dev T),
      ∃ xStar ∈ fixedEndOptSet dev T price sEnd,
        ∀ t : Fin (T + 1), xLow.state t ≤ xStar.state t) :=
  ⟨fun _ hxHigh _ hsEnd ↦ lemma1_upper hdev hprice hxHigh hsEnd,
    fun _ hxLow _ hsEnd ↦ lemma1_lower hdev hprice hxLow hsEnd⟩

/-! ### Corollary 1: Sandwiched fixed-endpoint envelope -/

/-- Sandwiched state envelope (`corol1`): under nonnegative prices or lossless conversion, given
ordered extreme-endpoint optimal schedules `xLow ∈ minEndOptSet dev T price` and
`xHigh ∈ maxEndOptSet dev T price` with `∀ t, xLow.state t ≤ xHigh.state t`, and any
`sEnd ∈ [minReachable dev T, maxReachable dev T]`, there exists
`xStar ∈ fixedEndOptSet dev T price sEnd` satisfying `xLow.state t ≤ xStar.state t ≤ xHigh.state t`
for all `t : Fin (T + 1)`. -/
theorem corol1 {dev : Device} (hdev : dev.Valid) {T : ℕ} {price : Fin T → ℝ}
    (hprice : (∀ t : Fin T, 0 ≤ price t) ∨ dev.roundTripEff = 1)
    {xLow : Schedule T} (hxLow : xLow ∈ minEndOptSet dev T price)
    {xHigh : Schedule T} (hxHigh : xHigh ∈ maxEndOptSet dev T price)
    (hord : ∀ t : Fin (T + 1), xLow.state t ≤ xHigh.state t)
    {sEnd : ℝ} (hsEnd : sEnd ∈ Set.Icc (minReachable dev T) (maxReachable dev T)) :
    ∃ xStar ∈ fixedEndOptSet dev T price sEnd,
      ∀ t : Fin (T + 1), xLow.state t ≤ xStar.state t ∧ xStar.state t ≤ xHigh.state t := by
  rw [mem_minEndOptSet_iff, mem_fixedEndOptSet_iff] at hxLow
  rw [mem_maxEndOptSet_iff, mem_fixedEndOptSet_iff] at hxHigh
  rcases hxLow with ⟨hxLow_feas, hxLow_end, hxLow_max⟩
  rcases hxHigh with ⟨hxHigh_feas, hxHigh_end, hxHigh_max⟩
  have hne := nonempty_fixedEndSet_of_mem_Icc hdev T hsEnd
  rcases hprice with hp | hη
  · obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hsand⟩ :=
      exists_isMaxOn_fixedEnd_sandwiched dev hdev dev.sInit T price hp hsEnd.1 hsEnd.2
        hxLow_feas hxLow_end hxLow_max hxHigh_feas hxHigh_end hxHigh_max hord hne
    exact ⟨xStar, mem_fixedEndOptSet_iff.mpr ⟨hxStar_feas, hxStar_end, hxStar_max⟩, hsand⟩
  · obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_max, hsand⟩ :=
      exists_isMaxOn_fixedEnd_sandwiched_of_roundTripEff_eq_one dev hdev dev.sInit T price hη
        hsEnd.1 hsEnd.2 hxLow_feas hxLow_end hxLow_max hxHigh_feas hxHigh_end hxHigh_max hord hne
    exact ⟨xStar, mem_fixedEndOptSet_iff.mpr ⟨hxStar_feas, hxStar_end, hxStar_max⟩, hsand⟩

/-! ### Lemma 2: Prefix coincidence and suffix ordering from an equal intermediate state -/

private theorem lemma2_add {dev : Device} (hdev : dev.Valid) {T₁ T₂ : ℕ}
    {price : Fin (T₁ + T₂) → ℝ}
    (hprice : (∀ t : Fin (T₁ + T₂), 0 ≤ price t) ∨ dev.roundTripEff = 1)
    {xLow₀ : Schedule (T₁ + T₂)} (hxLow₀ : xLow₀ ∈ minEndOptSet dev (T₁ + T₂) price)
    {xHigh₀ : Schedule (T₁ + T₂)} (hxHigh₀ : xHigh₀ ∈ maxEndOptSet dev (T₁ + T₂) price)
    (heq : xLow₀.state ⟨T₁, Nat.lt_succ_of_le (Nat.le_add_right T₁ T₂)⟩ =
      xHigh₀.state ⟨T₁, Nat.lt_succ_of_le (Nat.le_add_right T₁ T₂)⟩) :
    ∃ xLow ∈ minEndOptSet dev (T₁ + T₂) price,
      ∃ xHigh ∈ maxEndOptSet dev (T₁ + T₂) price,
        xLow.restrict T₁ (Nat.le_add_right T₁ T₂) = xHigh.restrict T₁ (Nat.le_add_right T₁ T₂) ∧
        ∀ t : Fin (T₁ + T₂ + 1), xLow.state t ≤ xHigh.state t := by
  rw [mem_minEndOptSet_iff, mem_fixedEndOptSet_iff] at hxLow₀
  rw [mem_maxEndOptSet_iff, mem_fixedEndOptSet_iff] at hxHigh₀
  rcases hxLow₀ with ⟨hxLow₀_feas, hxLow₀_end, hxLow₀_max⟩
  rcases hxHigh₀ with ⟨hxHigh₀_feas, hxHigh₀_end, hxHigh₀_max⟩
  obtain ⟨sMidL, xLow₁, xLow₂, _, hxLow₁_end, _, hxLow₂_feas, hxLow₂_end, _, hxLow_splice⟩ :=
    exists_split_isMaxOn_fixedEnd hxLow₀_feas hxLow₀_end hxLow₀_max
  obtain ⟨sMidH, xHigh₁, xHigh₂, hxHigh₁_feas, hxHigh₁_end, hxHigh₁_max,
      hxHigh₂_feas, hxHigh₂_end, hxHigh₂_max, hxHigh_splice⟩ :=
    exists_split_isMaxOn_fixedEnd hxHigh₀_feas hxHigh₀_end hxHigh₀_max
  have hsMidL_eq : xLow₀.state ⟨T₁, Nat.lt_succ_of_le (Nat.le_add_right T₁ T₂)⟩ = sMidL := by
    rw [← hxLow_splice]
    exact (Schedule.splice_state_left xLow₁ xLow₂ (Fin.last T₁)).trans hxLow₁_end
  have hsMidH_eq : xHigh₀.state ⟨T₁, Nat.lt_succ_of_le (Nat.le_add_right T₁ T₂)⟩ = sMidH := by
    rw [← hxHigh_splice]
    exact (Schedule.splice_state_left xHigh₁ xHigh₂ (Fin.last T₁)).trans hxHigh₁_end
  have hsMid_eq : sMidL = sMidH := hsMidL_eq.symm.trans (heq.trans hsMidH_eq)
  have hxLow₂_feas' : IsFeasibleFrom dev sMidH T₂ xLow₂ := hsMid_eq ▸ hxLow₂_feas
  have hmin_le_max : minReachable dev (T₁ + T₂) ≤ maxReachable dev (T₁ + T₂) :=
    minReachable_le_maxReachable hdev (T₁ + T₂)
  have hne : {y : Schedule T₂ | IsFeasibleFrom dev sMidH T₂ y ∧
      y.state (Fin.last T₂) = minReachable dev (T₁ + T₂)}.Nonempty :=
    ⟨xLow₂, hxLow₂_feas', hxLow₂_end⟩
  have hLow₂' : ∃ xLow₂' : Schedule T₂,
      IsFeasibleFrom dev sMidH T₂ xLow₂' ∧
      xLow₂'.state (Fin.last T₂) = minReachable dev (T₁ + T₂) ∧
      IsMaxOn (objective dev T₂ (fun t ↦ price (Fin.natAdd T₁ t)))
        {y | IsFeasibleFrom dev sMidH T₂ y ∧ y.state (Fin.last T₂) = minReachable dev (T₁ + T₂)}
        xLow₂' ∧
      ∀ t : Fin (T₂ + 1), xLow₂'.state t ≤ xHigh₂.state t := by
    rcases hprice with hp | hη
    · exact exists_isMaxOn_fixedEnd_le dev hdev sMidH T₂ (fun t ↦ price (Fin.natAdd T₁ t))
        (fun t ↦ hp (Fin.natAdd T₁ t)) hmin_le_max hxHigh₂_feas hxHigh₂_end hxHigh₂_max hne
    · exact exists_isMaxOn_fixedEnd_le_of_roundTripEff_eq_one dev hdev sMidH T₂
        (fun t ↦ price (Fin.natAdd T₁ t)) hη hmin_le_max hxHigh₂_feas hxHigh₂_end hxHigh₂_max hne
  obtain ⟨xLow₂', hxLow₂'_feas, hxLow₂'_end, hxLow₂'_max, hle₂⟩ := hLow₂'
  let xLow := xHigh₁.splice xLow₂'
  obtain ⟨hxLow_feas, hxLow_end⟩ :=
    isFeasibleFrom_splice_fixedEnd hxHigh₁_feas hxHigh₁_end hxLow₂'_feas hxLow₂'_end
  have hxLow_max : IsMaxOn (objective dev (T₁ + T₂) price)
      {y | IsFeasibleFrom dev dev.sInit (T₁ + T₂) y ∧
        y.state (Fin.last (T₁ + T₂)) = minReachable dev (T₁ + T₂)} xLow :=
    isMaxOn_splice_fixedEnd rfl rfl hxHigh₁_max hxLow₂'_max
      ⟨xLow₀, hxLow₀_feas, hxLow₀_end, heq.trans hsMidH_eq, hxLow₀_max⟩
  refine ⟨xLow, mem_minEndOptSet_iff.mpr (mem_fixedEndOptSet_iff.mpr
    ⟨hxLow_feas, hxLow_end, hxLow_max⟩), xHigh₀,
    mem_maxEndOptSet_iff.mpr (mem_fixedEndOptSet_iff.mpr
      ⟨hxHigh₀_feas, hxHigh₀_end, hxHigh₀_max⟩), ?_, ?_⟩
  · rw [← hxHigh_splice]
    change (xHigh₁.splice xLow₂').restrict T₁ (Nat.le_add_right T₁ T₂) =
      (xHigh₁.splice xHigh₂).restrict T₁ (Nat.le_add_right T₁ T₂)
    rw [Schedule.restrict_splice_left, Schedule.restrict_splice_left]
  · intro t
    rw [← hxHigh_splice]
    by_cases ht : t.1 ≤ T₁
    · let k : Fin (T₁ + 1) := ⟨t.1, Nat.lt_succ_of_le ht⟩
      have hkt : t = ⟨k.1, by omega⟩ := Fin.ext rfl
      rw [hkt]
      change (xHigh₁.splice xLow₂').state ⟨k.1, _⟩ ≤ (xHigh₁.splice xHigh₂).state ⟨k.1, _⟩
      rw [Schedule.splice_state_left xHigh₁ xLow₂' k, Schedule.splice_state_left xHigh₁ xHigh₂ k]
    · have ht' : T₁ ≤ t.1 := by omega
      let k : Fin (T₂ + 1) := ⟨t.1 - T₁, by omega⟩
      have hkt : t = ⟨T₁ + k.1, by omega⟩ := Fin.ext (by simp [k]; omega)
      rw [hkt]
      have hmatch1 : xHigh₁.state (Fin.last T₁) = xLow₂'.state 0 :=
        hxHigh₁_end.trans hxLow₂'_feas.state_zero.symm
      have hmatch2 : xHigh₁.state (Fin.last T₁) = xHigh₂.state 0 :=
        hxHigh₁_end.trans hxHigh₂_feas.state_zero.symm
      rw [Schedule.splice_state_add xHigh₁ xLow₂' hmatch1 k,
        Schedule.splice_state_add xHigh₁ xHigh₂ hmatch2 k]
      exact hle₂ k

/-- Prefix coincidence and suffix ordering (`lemma2`): under nonnegative prices or lossless
conversion, if `xLow₀ ∈ minEndOptSet dev T price` and `xHigh₀ ∈ maxEndOptSet dev T price` agree
at step `τ ≤ T`, then there exist `xLow ∈ minEndOptSet dev T price` and
`xHigh ∈ maxEndOptSet dev T price` whose restrictions to `τ` coincide (`xLow.restrict τ hτT =
xHigh.restrict τ hτT`) and whose states satisfy `xLow.state t ≤ xHigh.state t` for all
`t : Fin (T + 1)`. -/
theorem lemma2 {dev : Device} (hdev : dev.Valid) {T : ℕ} {price : Fin T → ℝ}
    (hprice : (∀ t : Fin T, 0 ≤ price t) ∨ dev.roundTripEff = 1)
    {xLow₀ : Schedule T} (hxLow₀ : xLow₀ ∈ minEndOptSet dev T price)
    {xHigh₀ : Schedule T} (hxHigh₀ : xHigh₀ ∈ maxEndOptSet dev T price)
    {τ : ℕ} (hτT : τ ≤ T)
    (heq : xLow₀.state ⟨τ, Nat.lt_succ_of_le hτT⟩ =
      xHigh₀.state ⟨τ, Nat.lt_succ_of_le hτT⟩) :
    ∃ xLow ∈ minEndOptSet dev T price, ∃ xHigh ∈ maxEndOptSet dev T price,
      xLow.restrict τ hτT = xHigh.restrict τ hτT ∧
      ∀ t : Fin (T + 1), xLow.state t ≤ xHigh.state t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hτT
  exact lemma2_add hdev hprice hxLow₀ hxHigh₀ heq

/-! ### Negative-price counterexample to unrestricted Lemma 1 and Corollary 1 -/

/-- Negative-price counterexample showing that when negative prices are permitted and
`dev.roundTripEff < 1`, both parts of `lemma1` and the ordering conclusion of `corol1` fail on
actual `minReachable` and `maxReachable` endpoints: for `dev = ⟨1, 0, 5, 0, 10, 10, 1, 1/2, 1⟩`,
`T = 2`, and `price = ![-7, -10]`, every `xLow ∈ minEndOptSet` satisfies `xLow.state 1 = 5`,
whereas every `xHigh ∈ maxEndOptSet` satisfies `xHigh.state 1 = 0`. -/
theorem negPrice_counterexample_lemma1_and_corol1 :
    ∃ (dev : Device) (T : ℕ) (price : Fin T → ℝ)
      (xLow xHigh : Schedule T),
      dev.Valid ∧
      xLow ∈ minEndOptSet dev T price ∧
      xHigh ∈ maxEndOptSet dev T price ∧
      (∀ xStar ∈ minEndOptSet dev T price, ¬ ∀ t : Fin (T + 1), xStar.state t ≤ xHigh.state t) ∧
      (∀ xStar ∈ maxEndOptSet dev T price, ¬ ∀ t : Fin (T + 1), xLow.state t ≤ xStar.state t) ∧
      (¬ ∃ xL ∈ minEndOptSet dev T price, ∃ xH ∈ maxEndOptSet dev T price,
        ∀ t : Fin (T + 1), xL.state t ≤ xH.state t) := by
  let dev : Device := ⟨1, 0, 5, 0, 10, 10, 1, 1 / 2, 1⟩
  have hdev : dev.Valid := by
    refine Device.Valid.of_rho_eq_one ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ <;> norm_num [dev]
  let price : Fin 2 → ℝ := ![(-7 : ℝ), -10]
  let xLow : Schedule 2 := ⟨![10, 0], ![0, 5], ![0, 5, 0]⟩
  let xHigh : Schedule 2 := ⟨![0, 10], ![0, 0], ![0, 0, 5]⟩
  have hminReach : minReachable dev 2 = 0 := by
    simp [minReachable_def, minReachableFrom_def, dev]
  have hmaxReach : maxReachable dev 2 = 5 := by
    simp [maxReachable_def, maxReachableFrom_def, dev]
    norm_num
  have hxLow_feas : IsFeasible dev 2 xLow := by
    refine ⟨by norm_num [xLow, dev], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro t; fin_cases t <;> norm_num [dev, xLow]
  have hxHigh_feas : IsFeasible dev 2 xHigh := by
    refine ⟨by norm_num [xHigh, dev], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro t; fin_cases t <;> norm_num [dev, xHigh]
  have hobj_eq : ∀ y : Schedule 2,
      objective dev 2 price y =
        7 * (y.pCharge 0 - y.pDischarge 0) + 10 * (y.pCharge 1 - y.pDischarge 1) := by
    intro y; simp [objective_def, dev, price]; ring
  have hstep_eq : ∀ y : Schedule 2, IsFeasibleFrom dev dev.sInit 2 y →
      y.state 1 = (1 / 2) * y.pCharge 0 - y.pDischarge 0 ∧
      y.state (Fin.last 2) = y.state 1 + (1 / 2) * y.pCharge 1 - y.pDischarge 1 := by
    intro y hy
    have hs1 : y.state 1 = (1 / 2) * y.pCharge 0 - y.pDischarge 0 := by
      have h := hy.state_succ 0
      have hs0 : y.state 0 = 0 := hy.state_zero
      dsimp [dev] at h hs0
      rw [hs0] at h
      ring_nf at h ⊢
      linarith
    have hs2 : y.state (Fin.last 2) = y.state 1 + (1 / 2) * y.pCharge 1 - y.pDischarge 1 := by
      have h := hy.state_succ 1
      have h2 : y.state (Fin.last 2) = y.state 2 := rfl
      dsimp [dev] at h
      rw [h2]
      ring_nf at h ⊢
      linarith
    exact ⟨hs1, hs2⟩
  have hLow_char : ∀ y : Schedule 2, IsFeasibleFrom dev dev.sInit 2 y →
      y.state (Fin.last 2) = 0 →
      objective dev 2 price y ≤ 20 ∧ (20 ≤ objective dev 2 price y → y.state 1 = 5) := by
    intro y hy hyEnd
    obtain ⟨hs1, hs2⟩ := hstep_eq y hy
    rw [hyEnd] at hs2
    have hs1_ge : 0 ≤ y.state 1 := by simpa [dev] using hy.sMin_le_state 0
    have hs1_le : y.state 1 ≤ 5 := by simpa [dev] using hy.state_le_sMax 0
    have hc0_le : y.pCharge 0 ≤ 10 := hy.pCharge_le_max 0
    have hc1_le : y.pCharge 1 ≤ 10 := hy.pCharge_le_max 1
    have hc0_ge : 0 ≤ y.pCharge 0 := hy.pCharge_nonneg 0
    have hd0_ge : 0 ≤ y.pDischarge 0 := hy.pDischarge_nonneg 0
    have hc1_ge : 0 ≤ y.pCharge 1 := hy.pCharge_nonneg 1
    have hd1_ge : 0 ≤ y.pDischarge 1 := hy.pDischarge_nonneg 1
    rw [hobj_eq y]
    rcases mul_eq_zero.mp (hy.complementarity 0) with h0 | h0 <;>
      rcases mul_eq_zero.mp (hy.complementarity 1) with h1 | h1
    · rw [h0] at hs1 ⊢; rw [h1] at hs2 ⊢; refine ⟨by linarith, fun _ ↦ by linarith⟩
    · rw [h0] at hs1 ⊢; rw [h1] at hs2 ⊢; refine ⟨by linarith, fun _ ↦ by linarith⟩
    · rw [h0] at hs1 ⊢; rw [h1] at hs2 ⊢; refine ⟨by linarith, fun _ ↦ by linarith⟩
    · rw [h0] at hs1 ⊢; rw [h1] at hs2 ⊢; refine ⟨by linarith, fun _ ↦ by linarith⟩
  have hHigh_char : ∀ y : Schedule 2, IsFeasibleFrom dev dev.sInit 2 y →
      y.state (Fin.last 2) = 5 →
      objective dev 2 price y ≤ 100 ∧ (100 ≤ objective dev 2 price y → y.state 1 = 0) := by
    intro y hy hyEnd
    obtain ⟨hs1, hs2⟩ := hstep_eq y hy
    rw [hyEnd] at hs2
    have hs1_ge : 0 ≤ y.state 1 := by simpa [dev] using hy.sMin_le_state 0
    have hs1_le : y.state 1 ≤ 5 := by simpa [dev] using hy.state_le_sMax 0
    have hc0_le : y.pCharge 0 ≤ 10 := hy.pCharge_le_max 0
    have hc1_le : y.pCharge 1 ≤ 10 := hy.pCharge_le_max 1
    have hc0_ge : 0 ≤ y.pCharge 0 := hy.pCharge_nonneg 0
    have hd0_ge : 0 ≤ y.pDischarge 0 := hy.pDischarge_nonneg 0
    have hc1_ge : 0 ≤ y.pCharge 1 := hy.pCharge_nonneg 1
    have hd1_ge : 0 ≤ y.pDischarge 1 := hy.pDischarge_nonneg 1
    rw [hobj_eq y]
    rcases mul_eq_zero.mp (hy.complementarity 0) with h0 | h0 <;>
      rcases mul_eq_zero.mp (hy.complementarity 1) with h1 | h1
    · rw [h0] at hs1 ⊢; rw [h1] at hs2 ⊢; refine ⟨by linarith, fun _ ↦ by linarith⟩
    · rw [h0] at hs1 ⊢; rw [h1] at hs2 ⊢; refine ⟨by linarith, fun _ ↦ by linarith⟩
    · rw [h0] at hs1 ⊢; rw [h1] at hs2 ⊢; refine ⟨by linarith, fun _ ↦ by linarith⟩
    · rw [h0] at hs1 ⊢; rw [h1] at hs2 ⊢; refine ⟨by linarith, fun _ ↦ by linarith⟩
  have hxLow_obj : objective dev 2 price xLow = 20 := by rw [hobj_eq]; norm_num [xLow]
  have hxHigh_obj : objective dev 2 price xHigh = 100 := by rw [hobj_eq]; norm_num [xHigh]
  have hxLow_mem : xLow ∈ minEndOptSet dev 2 price := by
    rw [mem_minEndOptSet_iff, mem_fixedEndOptSet_iff, hminReach]
    refine ⟨hxLow_feas, rfl, fun y ⟨hy, hyEnd⟩ ↦ ?_⟩
    rw [hxLow_obj]
    exact (hLow_char y hy hyEnd).1
  have hxHigh_mem : xHigh ∈ maxEndOptSet dev 2 price := by
    rw [mem_maxEndOptSet_iff, mem_fixedEndOptSet_iff, hmaxReach]
    refine ⟨hxHigh_feas, rfl, fun y ⟨hy, hyEnd⟩ ↦ ?_⟩
    rw [hxHigh_obj]
    exact (hHigh_char y hy hyEnd).1
  have hLow_st1 : ∀ y ∈ minEndOptSet dev 2 price, y.state 1 = 5 := by
    intro y hy
    rw [mem_minEndOptSet_iff, mem_fixedEndOptSet_iff, hminReach] at hy
    have hge20 : 20 ≤ objective dev 2 price y := hxLow_obj ▸ hy.2.2 ⟨hxLow_feas, rfl⟩
    exact (hLow_char y hy.1 hy.2.1).2 hge20
  have hHigh_st1 : ∀ y ∈ maxEndOptSet dev 2 price, y.state 1 = 0 := by
    intro y hy
    rw [mem_maxEndOptSet_iff, mem_fixedEndOptSet_iff, hmaxReach] at hy
    have hge100 : 100 ≤ objective dev 2 price y := hxHigh_obj ▸ hy.2.2 ⟨hxHigh_feas, rfl⟩
    exact (hHigh_char y hy.1 hy.2.1).2 hge100
  refine ⟨dev, 2, price, xLow, xHigh, hdev, hxLow_mem, hxHigh_mem, ?_, ?_, ?_⟩
  · intro xStar hxStar hle
    have h1 := hLow_st1 xStar hxStar
    have h2 := hHigh_st1 xHigh hxHigh_mem
    have hle1 := hle 1
    linarith
  · intro xStar hxStar hle
    have h1 := hLow_st1 xLow hxLow_mem
    have h2 := hHigh_st1 xStar hxStar
    have hle1 := hle 1
    linarith
  · rintro ⟨xL, hxL, xH, hxH, hle⟩
    have h1 := hLow_st1 xL hxL
    have h2 := hHigh_st1 xH hxH
    have hle1 := hle 1
    linarith

end Papers.arxiv_2411_17463
