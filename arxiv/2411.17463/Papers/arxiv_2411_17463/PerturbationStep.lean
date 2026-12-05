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
public import Papers.arxiv_2411_17463.PerturbationDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Excursion Selection and Perturbation Step Reductions (Appendix Lemma 1)

Formalizes excursion interval selection (`exists_excursion_of_not_le`), slack-bounded upward and
downward segment reductions (`decreaseSegment_step_exists`, `increaseSegment_step_exists`), and
the optimality price-ratio equalities (`segment_objective_eq_of_optimal`) in the proof of Lemma 1
(`sections/appendix.tex` L10--325) of Prat, Lusby, Morales, Pineda, and Pinson
(`arXiv:2411.17463`), under standard Lean axioms.

## Main declarations

- **Excursion selection**: `Papers.arxiv_2411_17463.exists_excursion_of_not_le`.
- **Step reductions & price-ratio equalities**:
  `Papers.arxiv_2411_17463.decreaseSegment_step_exists`,
  `Papers.arxiv_2411_17463.increaseSegment_step_exists`,
  `Papers.arxiv_2411_17463.segment_objective_eq_of_optimal`.

## Source correspondence

- `sections/appendix.tex` (`\label{lemma1}`, L10--325).

## Formalization Notes

See `README.md#formalization-notes` regarding the necessity of nonnegative prices or lossless
round-trip conversion (`dev.roundTripEff = 1`) in the nine-case combination analysis
(`sections/appendix.tex`, L168--208 and L221--225) of Lemma 1.
-/

public section

namespace Papers.arxiv_2411_17463

open EnergyStorage

/-! ### Excursion selection, slack bounds, and optimality price-ratio equalities -/

/-- Find a strictly positive excursion interval `(t₁, t₂]` where `v < u` while `u ≤ v` at
the boundary indices `t₁.castSucc` and `t₂.succ`. -/
theorem exists_excursion_of_not_le {T : ℕ} (u v : Schedule T)
    (h0 : u.state 0 ≤ v.state 0) (hT : u.state (Fin.last T) ≤ v.state (Fin.last T))
    (hnot : ¬ ∀ t : Fin (T + 1), u.state t ≤ v.state t) :
    ∃ t₁ t₂ : Fin T, t₁ < t₂ ∧ u.state t₁.castSucc ≤ v.state t₁.castSucc ∧
      (∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 → v.state s < u.state s) ∧
      u.state t₂.succ ≤ v.state t₂.succ := by
  classical
  obtain ⟨tBad, htBad⟩ := not_forall.mp hnot
  have htBad' : v.state tBad < u.state tBad := not_le.mp htBad
  let P : ℕ → Prop := fun k ↦ ∃ hk : k < T + 1, v.state ⟨k, hk⟩ < u.state ⟨k, hk⟩
  have hexP : ∃ k, P k := ⟨tBad.1, tBad.2, htBad'⟩
  obtain ⟨m, hm, hum, hm_min⟩ :
      ∃ m : ℕ, ∃ hm : m < T + 1, v.state ⟨m, hm⟩ < u.state ⟨m, hm⟩ ∧
        ∀ k < m, ∀ hk : k < T + 1, u.state ⟨k, hk⟩ ≤ v.state ⟨k, hk⟩ :=
    ⟨Nat.find hexP, (Nat.find_spec hexP).1, (Nat.find_spec hexP).2,
      fun k hk hlt ↦ not_lt.mp fun h ↦ Nat.find_min hexP hk ⟨hlt, h⟩⟩
  have hm0 : m ≠ 0 := by rintro rfl; exact absurd h0 (not_le.mpr hum)
  have hmT : m ≠ T := by rintro rfl; exact absurd hT (not_le.mpr hum)
  let t₁ : Fin T := ⟨m - 1, by omega⟩
  have ht1_cast : u.state t₁.castSucc ≤ v.state t₁.castSucc :=
    hm_min (m - 1) (by omega) (by omega)
  let Q : ℕ → Prop := fun k ↦ t₁.1 < k ∧ ∃ hk : k < T + 1, u.state ⟨k, hk⟩ ≤ v.state ⟨k, hk⟩
  have hexQ : ∃ k, Q k := ⟨T, by dsimp [t₁]; omega, Nat.lt_succ_self T, hT⟩
  obtain ⟨n, hn_gt, hn, hun, hn_min⟩ :
      ∃ n : ℕ, t₁.1 < n ∧ ∃ hn : n < T + 1, u.state ⟨n, hn⟩ ≤ v.state ⟨n, hn⟩ ∧
        ∀ k < n, t₁.1 < k → ∀ hk : k < T + 1, v.state ⟨k, hk⟩ < u.state ⟨k, hk⟩ :=
    ⟨Nat.find hexQ, (Nat.find_spec hexQ).1, (Nat.find_spec hexQ).2.1,
      (Nat.find_spec hexQ).2.2,
      fun k hk h1 hlt ↦ not_le.mp fun h ↦ Nat.find_min hexQ hk ⟨h1, hlt, h⟩⟩
  have hn_ne : n ≠ m := by rintro rfl; exact absurd hun (not_le.mpr hum)
  dsimp [t₁] at hn_gt hn_min
  let t₂ : Fin T := ⟨n - 1, by omega⟩
  refine ⟨t₁, t₂, Fin.mk_lt_mk.mpr (by omega), ht1_cast, fun s hs1 hs2 ↦ ?_, ?_⟩
  · exact hn_min s.1 (by dsimp [t₂] at hs2; omega) hs1 s.2
  · have heq : t₂.succ = ⟨n, hn⟩ := Fin.ext (by simp [t₂]; omega)
    simpa [heq] using hun

private lemma segment_step_properties {dev : Device} (hdev : dev.Valid) {s0u s0v : ℝ} {T : ℕ}
    {u v : Schedule T} (hu : IsFeasibleFrom dev s0u T u) (hv : IsFeasibleFrom dev s0v T v)
    {t₁ t₂ : Fin T} (h1_pre : u.state t₁.castSucc ≤ v.state t₁.castSucc)
    (h1_post : v.state t₁.succ < u.state t₁.succ)
    (h2_pre : v.state t₂.castSucc < u.state t₂.castSucc)
    (h2_post : u.state t₂.succ ≤ v.state t₂.succ) :
    ¬ (u.pCharge t₁ = 0 ∧ v.pDischarge t₁ = 0) ∧
      (u.pCharge t₁ = 0 → u.pDischarge t₁ < dev.pDischargeMax) ∧
      (v.pDischarge t₁ = 0 → v.pCharge t₁ < dev.pChargeMax) ∧
      ¬ (u.pDischarge t₂ = 0 ∧ v.pCharge t₂ = 0) ∧
      (u.pDischarge t₂ = 0 → u.pCharge t₂ < dev.pChargeMax) ∧
      (v.pCharge t₂ = 0 → v.pDischarge t₂ < dev.pDischargeMax) := by
  have hc := hdev.etaCharge_pos
  have hd := hdev.etaDischarge_pos
  have hdt := hdev.dt_pos
  have hrho := hdev.rho_pos
  have hstep1 : dev.etaCharge * v.pCharge t₁ - (1 / dev.etaDischarge) * v.pDischarge t₁ <
      dev.etaCharge * u.pCharge t₁ - (1 / dev.etaDischarge) * u.pDischarge t₁ := by
    have hsu := hu.state_succ t₁
    have hsv := hv.state_succ t₁
    have hmul : dev.rho * u.state t₁.castSucc ≤ dev.rho * v.state t₁.castSucc :=
      mul_le_mul_of_nonneg_left h1_pre hrho.le
    have hdt_lt :
        dev.dt * (dev.etaCharge * v.pCharge t₁ - (1 / dev.etaDischarge) * v.pDischarge t₁) <
        dev.dt * (dev.etaCharge * u.pCharge t₁ - (1 / dev.etaDischarge) * u.pDischarge t₁) := by
      linarith
    exact lt_of_mul_lt_mul_left hdt_lt hdt.le
  have hstep2 : dev.etaCharge * u.pCharge t₂ - (1 / dev.etaDischarge) * u.pDischarge t₂ <
      dev.etaCharge * v.pCharge t₂ - (1 / dev.etaDischarge) * v.pDischarge t₂ := by
    have hsu := hu.state_succ t₂
    have hsv := hv.state_succ t₂
    have hmul : dev.rho * v.state t₂.castSucc < dev.rho * u.state t₂.castSucc :=
      mul_lt_mul_of_pos_left h2_pre hrho
    have hdt_lt :
        dev.dt * (dev.etaCharge * u.pCharge t₂ - (1 / dev.etaDischarge) * u.pDischarge t₂) <
        dev.dt * (dev.etaCharge * v.pCharge t₂ - (1 / dev.etaDischarge) * v.pDischarge t₂) := by
      linarith
    exact lt_of_mul_lt_mul_left hdt_lt hdt.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨huc, hvd⟩
    rw [huc, hvd] at hstep1
    have h1 : 0 ≤ dev.etaCharge * v.pCharge t₁ := mul_nonneg hc.le (hv.pCharge_nonneg t₁)
    have h2 : 0 ≤ (1 / dev.etaDischarge) * u.pDischarge t₁ :=
      mul_nonneg (one_div_nonneg.mpr hd.le) (hu.pDischarge_nonneg t₁)
    linarith
  · intro huc
    rw [huc] at hstep1
    have h1 : 0 ≤ dev.etaCharge * v.pCharge t₁ := mul_nonneg hc.le (hv.pCharge_nonneg t₁)
    have h2 : (1 / dev.etaDischarge) * v.pDischarge t₁ ≤
        (1 / dev.etaDischarge) * dev.pDischargeMax :=
      mul_le_mul_of_nonneg_left (hv.pDischarge_le_max t₁) (one_div_nonneg.mpr hd.le)
    have hlt : (1 / dev.etaDischarge) * u.pDischarge t₁ <
        (1 / dev.etaDischarge) * dev.pDischargeMax := by linarith
    exact lt_of_mul_lt_mul_left hlt (one_div_nonneg.mpr hd.le)
  · intro hvd
    rw [hvd] at hstep1
    have h1 : 0 ≤ (1 / dev.etaDischarge) * u.pDischarge t₁ :=
      mul_nonneg (one_div_nonneg.mpr hd.le) (hu.pDischarge_nonneg t₁)
    have h2 : dev.etaCharge * u.pCharge t₁ ≤ dev.etaCharge * dev.pChargeMax :=
      mul_le_mul_of_nonneg_left (hu.pCharge_le_max t₁) hc.le
    have hlt : dev.etaCharge * v.pCharge t₁ < dev.etaCharge * dev.pChargeMax := by linarith
    exact lt_of_mul_lt_mul_left hlt hc.le
  · rintro ⟨hud, hvc⟩
    rw [hud, hvc] at hstep2
    have h1 : 0 ≤ dev.etaCharge * u.pCharge t₂ := mul_nonneg hc.le (hu.pCharge_nonneg t₂)
    have h2 : 0 ≤ (1 / dev.etaDischarge) * v.pDischarge t₂ :=
      mul_nonneg (one_div_nonneg.mpr hd.le) (hv.pDischarge_nonneg t₂)
    linarith
  · intro hud
    rw [hud] at hstep2
    have h1 : 0 ≤ (1 / dev.etaDischarge) * v.pDischarge t₂ :=
      mul_nonneg (one_div_nonneg.mpr hd.le) (hv.pDischarge_nonneg t₂)
    have h2 : dev.etaCharge * v.pCharge t₂ ≤ dev.etaCharge * dev.pChargeMax :=
      mul_le_mul_of_nonneg_left (hv.pCharge_le_max t₂) hc.le
    have hlt : dev.etaCharge * u.pCharge t₂ < dev.etaCharge * dev.pChargeMax := by linarith
    exact lt_of_mul_lt_mul_left hlt hc.le
  · intro hvc
    rw [hvc] at hstep2
    have h1 : 0 ≤ dev.etaCharge * u.pCharge t₂ := mul_nonneg hc.le (hu.pCharge_nonneg t₂)
    have h2 : (1 / dev.etaDischarge) * u.pDischarge t₂ ≤
        (1 / dev.etaDischarge) * dev.pDischargeMax :=
      mul_le_mul_of_nonneg_left (hu.pDischarge_le_max t₂) (one_div_nonneg.mpr hd.le)
    have hlt : (1 / dev.etaDischarge) * v.pDischarge t₂ <
        (1 / dev.etaDischarge) * dev.pDischargeMax := by linarith
    exact lt_of_mul_lt_mul_left hlt (one_div_nonneg.mpr hd.le)

private lemma min_slack_cases {T : ℕ} (ε b₁ b₂ : ℝ) (t₁ t₂ : Fin T)
    (stateSlack : Fin (T + 1) → ℝ)
    (hε : ε = min (min b₁ b₂) (Finset.univ.inf' Finset.univ_nonempty stateSlack))
    (hslack_else : ∀ s : Fin (T + 1), ¬ (t₁.1 < s.1 ∧ s.1 ≤ t₂.1) → stateSlack s = min b₁ b₂) :
    ε = b₁ ∨ ε = b₂ ∨
      ∃ s₀ : Fin (T + 1), (t₁.1 < s₀.1 ∧ s₀.1 ≤ t₂.1) ∧ ε = stateSlack s₀ := by
  subst hε
  obtain ⟨s_min, _, hs_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty stateSlack
  rcases min_choice (min b₁ b₂) (Finset.univ.inf' Finset.univ_nonempty stateSlack) with h1 | h1
  · rcases min_choice b₁ b₂ with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (Or.inl (h1.trans h2))
  · have hεs : min (min b₁ b₂) (Finset.univ.inf' Finset.univ_nonempty stateSlack) =
        stateSlack s_min := h1.trans hs_min
    by_cases hs : t₁.1 < s_min.1 ∧ s_min.1 ≤ t₂.1
    · exact Or.inr (Or.inr ⟨s_min, hs, hεs⟩)
    · have hmin : min (min b₁ b₂) (Finset.univ.inf' Finset.univ_nonempty stateSlack) =
          min b₁ b₂ := hεs.trans (hslack_else s_min hs)
      rcases min_choice b₁ b₂ with h2 | h2
      · exact Or.inl (hmin.trans h2)
      · exact Or.inr (Or.inl (hmin.trans h2))

private lemma filter_card_lt_of_mem {α : Type*} [Fintype α]
    {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hsub : Finset.univ.filter p ⊆ Finset.univ.filter q) (a : α) (hq : q a) (hp : ¬ p a) :
    (Finset.univ.filter p).card < (Finset.univ.filter q).card := by
  classical
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨a,
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, hq⟩,
    fun h ↦ hp (Finset.mem_filter.mp h).2⟩)

private lemma filter_card_or_mode_drop {α : Type*} [Fintype α]
    {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hsub : Finset.univ.filter p ⊆ Finset.univ.filter q) {m' m : ℕ} (hm : m' < m) :
    (Finset.univ.filter p).card < (Finset.univ.filter q).card ∨
      (Finset.univ.filter p = Finset.univ.filter q ∧ m' < m) := by
  classical
  rcases eq_or_ne (Finset.univ.filter p) (Finset.univ.filter q) with heq | hne
  · exact Or.inr ⟨heq, hm⟩
  · exact Or.inl (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))

/-- Construct a positive downward segment perturbation on `u` reducing the strict exceedance set
`{s | v.state s < u.state s}` or breaking an active control mode at `(t₁, t₂)`. -/
theorem decreaseSegment_step_exists {dev : Device} (hdev : dev.Valid) {s0u s0v : ℝ} {T : ℕ}
    {u v : Schedule T} (hu : IsFeasibleFrom dev s0u T u) (hv : IsFeasibleFrom dev s0v T v)
    {t₁ t₂ : Fin T} (ht : t₁ < t₂)
    (h1_pre : u.state t₁.castSucc ≤ v.state t₁.castSucc)
    (hseg : ∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 → v.state s < u.state s)
    (h2_post : u.state t₂.succ ≤ v.state t₂.succ)
    (low : Fin (T + 1) → ℝ) (hlow_min : ∀ t : Fin T, dev.sMin ≤ low t.succ)
    (hlow_le : ∀ s : Fin (T + 1), low s ≤ v.state s) :
    ∃ ε : ℝ, 0 < ε ∧
      IsFeasibleFrom dev s0u T (decreaseSegment dev u t₁ t₂ ε) ∧
      (decreaseSegment dev u t₁ t₂ ε).state (Fin.last T) = u.state (Fin.last T) ∧
      ((∀ s : Fin (T + 1), low s ≤ u.state s) →
        ∀ s : Fin (T + 1), low s ≤ (decreaseSegment dev u t₁ t₂ ε).state s) ∧
      ((Finset.univ.filter (fun s : Fin (T + 1) ↦
          v.state s < (decreaseSegment dev u t₁ t₂ ε).state s)).card <
        (Finset.univ.filter (fun s : Fin (T + 1) ↦ v.state s < u.state s)).card ∨
      ((Finset.univ.filter (fun s : Fin (T + 1) ↦
          v.state s < (decreaseSegment dev u t₁ t₂ ε).state s)) =
        (Finset.univ.filter (fun s : Fin (T + 1) ↦ v.state s < u.state s)) ∧
        (if 0 < (decreaseSegment dev u t₁ t₂ ε).pCharge t₁ then 1 else 0) +
          (if 0 < (decreaseSegment dev u t₁ t₂ ε).pDischarge t₂ then 1 else 0) <
        (if 0 < u.pCharge t₁ then 1 else 0) + (if 0 < u.pDischarge t₂ then 1 else 0))) := by
  classical
  have h1_post : v.state t₁.succ < u.state t₁.succ := by
    refine hseg t₁.succ ?_ ?_
    · simp only [Fin.val_succ, lt_add_iff_pos_right, zero_lt_one]
    · simp only [Fin.val_succ]; exact ht
  have h2_pre : v.state t₂.castSucc < u.state t₂.castSucc := by
    refine hseg t₂.castSucc ?_ ?_
    · simp only [Fin.val_castSucc]; exact ht
    · simp only [Fin.val_castSucc, le_rfl]
  obtain ⟨_, hu_d1, _, _, hu_c2, _⟩ :=
    segment_step_properties hdev hu hv h1_pre h1_post h2_pre h2_post
  have hc := hdev.etaCharge_pos
  have hd := hdev.etaDischarge_pos
  have hdt := hdev.dt_pos
  have hrho := hdev.rho_pos
  set r := dev.rho ^ (t₂.1 - t₁.1)
  have hr : 0 < r := pow_pos hrho _
  set η := dev.etaCharge * dev.etaDischarge
  have hη : 0 < η := hdev.roundTripEff_pos
  let b₁ : ℝ := if 0 < u.pCharge t₁ then u.pCharge t₁ else dev.pDischargeMax - u.pDischarge t₁
  have hb₁ : 0 < b₁ := by
    by_cases h1 : 0 < u.pCharge t₁
    · simp only [b₁, h1, ↓reduceIte]
    · simp only [b₁, h1, ↓reduceIte]
      exact sub_pos.mpr (hu_d1 (le_antisymm (not_lt.mp h1) (hu.pCharge_nonneg t₁)))
  let b₂ : ℝ :=
    if 0 < u.pDischarge t₂ then
      if 0 < u.pCharge t₁ then u.pDischarge t₂ / (r * η) else u.pDischarge t₂ / r
    else
      if 0 < u.pCharge t₁ then (dev.pChargeMax - u.pCharge t₂) / r
      else (dev.pChargeMax - u.pCharge t₂) / (r / η)
  have hb₂ : 0 < b₂ := by
    by_cases h2 : 0 < u.pDischarge t₂ <;> by_cases h1 : 0 < u.pCharge t₁ <;>
      simp only [b₂, h1, h2, ↓reduceIte]
    · exact div_pos h2 (mul_pos hr hη)
    · exact div_pos h2 hr
    · exact div_pos (sub_pos.mpr (hu_c2 (le_antisymm (not_lt.mp h2) (hu.pDischarge_nonneg t₂)))) hr
    · exact div_pos (sub_pos.mpr (hu_c2 (le_antisymm (not_lt.mp h2) (hu.pDischarge_nonneg t₂))))
        (div_pos hr hη)
  let rate₁ : ℝ := if 0 < u.pCharge t₁ then dev.dt * dev.etaCharge else dev.dt / dev.etaDischarge
  have hrate₁ : 0 < rate₁ := by
    dsimp [rate₁]; split_ifs
    · exact mul_pos hdt hc
    · exact div_pos hdt hd
  have hdelta : ∀ ε, decreaseDelta dev u t₁ ε = rate₁ * ε := fun ε ↦ by
    simp only [decreaseDelta_def, rate₁]; split_ifs <;> ring
  let stateSlack : Fin (T + 1) → ℝ := fun s ↦
    if t₁.1 < s.1 ∧ s.1 ≤ t₂.1 then
      (u.state s - low s) / (dev.rho ^ (s.1 - (t₁.1 + 1)) * rate₁)
    else min b₁ b₂
  have hslack : ∀ s, 0 < stateSlack s := by
    intro s; dsimp [stateSlack]; split_ifs with hs
    · exact div_pos (sub_pos.mpr ((hlow_le s).trans_lt (hseg s hs.1 hs.2)))
        (mul_pos (pow_pos hrho _) hrate₁)
    · exact lt_min hb₁ hb₂
  obtain ⟨s_min, _, hs_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty stateSlack
  set ε := min (min b₁ b₂) (Finset.univ.inf' Finset.univ_nonempty stateSlack)
  have hε_pos : 0 < ε := by
    change 0 < min (min b₁ b₂) (Finset.univ.inf' Finset.univ_nonempty stateSlack)
    rw [hs_min]; exact lt_min (lt_min hb₁ hb₂) (hslack s_min)
  have hε_b1 : ε ≤ b₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_b2 : ε ≤ b₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_slack : ∀ s, ε ≤ stateSlack s := fun s ↦
    (min_le_right _ _).trans (Finset.inf'_le stateSlack (Finset.mem_univ s))
  set u' := decreaseSegment dev u t₁ t₂ ε
  have hlow_seg : ∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 → low s ≤ u'.state s := by
    intro s hs1 hs2
    have hs_pos : 0 < dev.rho ^ (s.1 - (t₁.1 + 1)) * rate₁ := mul_pos (pow_pos hrho _) hrate₁
    have hle_s : ε ≤ (u.state s - low s) / (dev.rho ^ (s.1 - (t₁.1 + 1)) * rate₁) := by
      simpa [stateSlack, hs1, hs2] using hε_slack s
    rw [le_div_iff₀' hs_pos] at hle_s
    simp only [u', decreaseSegment_state, hs1, hs2, and_self, ↓reduceIte]
    rw [hdelta ε]; linarith
  have hu' : IsFeasibleFrom dev s0u T u' := by
    refine isFeasibleFrom_decreaseSegment hdev hu ht hε_pos.le ?_ ?_ ?_ ?_ ?_
    · intro h1; simpa [b₁, h1] using hε_b1
    · intro h1; have hb : b₁ = dev.pDischargeMax - u.pDischarge t₁ := by simp [b₁, h1]
      linarith
    · intro h2
      by_cases h1 : 0 < u.pCharge t₁ <;> simp only [h1, ↓reduceIte]
      · have hb : b₂ = u.pDischarge t₂ / (r * η) := by simp [b₂, h1, h2]
        rw [← le_div_iff₀' (mul_pos hr hη)]; exact hε_b2.trans_eq hb
      · have hb : b₂ = u.pDischarge t₂ / r := by simp [b₂, h1, h2]
        rw [← le_div_iff₀' hr]; exact hε_b2.trans_eq hb
    · intro h2
      by_cases h1 : 0 < u.pCharge t₁ <;> simp only [h1, ↓reduceIte]
      · have hb : b₂ = (dev.pChargeMax - u.pCharge t₂) / r := by simp [b₂, h1, h2]
        have hdiv : ε ≤ (dev.pChargeMax - u.pCharge t₂) / r := hε_b2.trans_eq hb
        rw [le_div_iff₀' hr] at hdiv; linarith
      · have hb : b₂ = (dev.pChargeMax - u.pCharge t₂) / (r / η) := by simp [b₂, h1, h2]
        have hdiv : ε ≤ (dev.pChargeMax - u.pCharge t₂) / (r / η) := hε_b2.trans_eq hb
        rw [le_div_iff₀' (div_pos hr hη)] at hdiv; linarith
    · intro s hs1 hs2
      have hlow_s : dev.sMin ≤ low s := by
        have heq : (⟨s.1 - 1, by omega⟩ : Fin T).succ = s := Fin.ext (by simp; omega)
        simpa [heq] using hlow_min ⟨s.1 - 1, by omega⟩
      have hseg_s := hlow_seg s hs1 hs2
      simp only [u', decreaseSegment_state, hs1, hs2, and_self, ↓reduceIte] at hseg_s
      exact hlow_s.trans hseg_s
  refine ⟨ε, hε_pos, hu', decreaseSegment_state_last dev u t₁ t₂ ε, ?_, ?_⟩
  · intro hlow_u s
    by_cases hs : t₁.1 < s.1 ∧ s.1 ≤ t₂.1
    · exact hlow_seg s hs.1 hs.2
    · have heq : u'.state s = u.state s := by simp [u', hs]
      rw [heq]; exact hlow_u s
  have hsub : Finset.univ.filter (fun s : Fin (T + 1) ↦ v.state s < u'.state s) ⊆
      Finset.univ.filter (fun s : Fin (T + 1) ↦ v.state s < u.state s) := fun s hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs.trans_le (decreaseSegment_state_le dev hdev u t₁ t₂ hε_pos.le s)
  rcases min_slack_cases ε b₁ b₂ t₁ t₂ stateSlack rfl (fun s hs ↦ by simp [stateSlack, hs]) with
    hε_eq | hε_eq | ⟨s₀, hs₀_seg, hε_eq⟩
  · by_cases h1 : 0 < u.pCharge t₁
    · have hb : b₁ = u.pCharge t₁ := by simp [b₁, h1]
      have hpc1 : u'.pCharge t₁ = 0 := by simp [u', h1, hε_eq, hb]
      have hpd2 : (if 0 < u'.pDischarge t₂ then 1 else 0) ≤
          (if 0 < u.pDischarge t₂ then 1 else 0) := by
        by_cases h2 : 0 < u.pDischarge t₂
        · simp only [h2, ↓reduceIte]; split_ifs <;> omega
        · have hpd2' : u'.pDischarge t₂ = 0 := by simp [u', ht.ne', h2]
          simp [h2, hpd2']
      refine filter_card_or_mode_drop hsub ?_
      change (if 0 < u'.pCharge t₁ then 1 else 0) + (if 0 < u'.pDischarge t₂ then 1 else 0) <
        (if 0 < u.pCharge t₁ then 1 else 0) + (if 0 < u.pDischarge t₂ then 1 else 0)
      rw [hpc1]; simp only [lt_self_iff_false, ↓reduceIte, h1]; omega
    · have hb : b₁ = dev.pDischargeMax - u.pDischarge t₁ := by simp [b₁, h1]
      have hpd1 : u'.pDischarge t₁ = dev.pDischargeMax := by
        simp [u', h1, hε_eq, hb]
      have hpc1 : u'.pCharge t₁ = 0 := by simp [u', h1]
      have hst1 : u'.state t₁.succ ≤ v.state t₁.succ := by
        have hsu' := hu'.state_succ t₁
        have hsv := hv.state_succ t₁
        have hcast : u'.state t₁.castSucc = u.state t₁.castSucc := by
          simp [u', Fin.val_castSucc]
        have hmul : dev.rho * u'.state t₁.castSucc ≤ dev.rho * v.state t₁.castSucc :=
          mul_le_mul_of_nonneg_left (hcast ▸ h1_pre) hrho.le
        have hvp1 : 0 ≤ dev.dt * dev.etaCharge * v.pCharge t₁ :=
          mul_nonneg (mul_nonneg hdt.le hc.le) (hv.pCharge_nonneg t₁)
        have hvp2 : (dev.dt / dev.etaDischarge) * v.pDischarge t₁ ≤
            (dev.dt / dev.etaDischarge) * dev.pDischargeMax :=
          mul_le_mul_of_nonneg_left (hv.pDischarge_le_max t₁) (div_nonneg hdt.le hd.le)
        rw [hpc1, hpd1] at hsu'
        ring_nf at hsu' hsv hvp1 hvp2
        linarith
      refine Or.inl (filter_card_lt_of_mem hsub t₁.succ (hseg t₁.succ
        (by simp only [Fin.val_succ, lt_add_iff_pos_right, zero_lt_one])
        (by simp only [Fin.val_succ]; exact ht)) (not_lt.mpr hst1))
  · by_cases h2 : 0 < u.pDischarge t₂
    · have hpd2 : u'.pDischarge t₂ = 0 := by
        by_cases h1 : 0 < u.pCharge t₁
        · have hb : b₂ = u.pDischarge t₂ / (r * η) := by simp [b₂, h1, h2]
          have hrη : r * η ≠ 0 := (mul_pos hr hη).ne'
          simp only [u', decreaseSegment_pDischarge, ht.ne', h2, h1, ↓reduceIte, hε_eq, hb]
          change u.pDischarge t₂ - r * η * (u.pDischarge t₂ / (r * η)) = 0
          field_simp; ring
        · have hb : b₂ = u.pDischarge t₂ / r := by simp [b₂, h1, h2]
          have hr0 : r ≠ 0 := hr.ne'
          simp only [u', decreaseSegment_pDischarge, ht.ne', h2, h1, ↓reduceIte, hε_eq, hb]
          change u.pDischarge t₂ - r * (u.pDischarge t₂ / r) = 0
          field_simp; ring
      have hpc1 : (if 0 < u'.pCharge t₁ then 1 else 0) ≤
          (if 0 < u.pCharge t₁ then 1 else 0) := by
        by_cases h1 : 0 < u.pCharge t₁
        · simp [h1]; split_ifs <;> omega
        · have hpc1' : u'.pCharge t₁ = 0 := by simp [u', h1]
          simp [h1, hpc1']
      refine filter_card_or_mode_drop hsub ?_
      change (if 0 < u'.pCharge t₁ then 1 else 0) + (if 0 < u'.pDischarge t₂ then 1 else 0) <
        (if 0 < u.pCharge t₁ then 1 else 0) + (if 0 < u.pDischarge t₂ then 1 else 0)
      rw [hpd2]; simp only [lt_self_iff_false, ↓reduceIte, h2]; omega
    · have hpc2 : u'.pCharge t₂ = dev.pChargeMax := by
        by_cases h1 : 0 < u.pCharge t₁
        · have hb : b₂ = (dev.pChargeMax - u.pCharge t₂) / r := by simp [b₂, h1, h2]
          have hr0 : r ≠ 0 := hr.ne'
          simp only [u', decreaseSegment_pCharge, ht.ne', h2, h1, ↓reduceIte, hε_eq, hb]
          change u.pCharge t₂ + r * ((dev.pChargeMax - u.pCharge t₂) / r) = dev.pChargeMax
          field_simp; ring
        · have hb : b₂ = (dev.pChargeMax - u.pCharge t₂) / (r / η) := by simp [b₂, h1, h2]
          have hrη : r / η ≠ 0 := (div_pos hr hη).ne'
          simp only [u', decreaseSegment_pCharge, ht.ne', h2, h1, ↓reduceIte, hε_eq, hb]
          change u.pCharge t₂ + r / η * ((dev.pChargeMax - u.pCharge t₂) / (r / η)) =
            dev.pChargeMax
          field_simp; ring
      have hpd2 : u'.pDischarge t₂ = 0 := by simp [u', ht.ne', h2]
      have hcast2 : u'.state t₂.castSucc ≤ v.state t₂.castSucc := by
        have hsu' := hu'.state_succ t₂
        have hsv := hv.state_succ t₂
        have hsucc2 : u'.state t₂.succ = u.state t₂.succ := by
          simp [u', Fin.val_succ]
        have hvp1 : dev.dt * dev.etaCharge * v.pCharge t₂ ≤
            dev.dt * dev.etaCharge * dev.pChargeMax :=
          mul_le_mul_of_nonneg_left (hv.pCharge_le_max t₂) (mul_nonneg hdt.le hc.le)
        have hvp2 : 0 ≤ (dev.dt / dev.etaDischarge) * v.pDischarge t₂ :=
          mul_nonneg (div_nonneg hdt.le hd.le) (hv.pDischarge_nonneg t₂)
        rw [hpc2, hpd2, hsucc2] at hsu'
        have hrho_le : dev.rho * u'.state t₂.castSucc ≤ dev.rho * v.state t₂.castSucc := by
          ring_nf at hsu' hsv hvp1 hvp2 ⊢
          linarith
        exact le_of_mul_le_mul_left hrho_le hrho
      refine Or.inl (filter_card_lt_of_mem hsub t₂.castSucc (hseg t₂.castSucc
        (by simp only [Fin.val_castSucc]; exact ht) (by simp only [Fin.val_castSucc, le_rfl]))
        (not_lt.mpr hcast2))
  · have hs_ne : dev.rho ^ (s₀.1 - (t₁.1 + 1)) * rate₁ ≠ 0 :=
      (mul_pos (pow_pos hrho _) hrate₁).ne'
    have hstate_eq : u'.state s₀ = low s₀ := by
      simp only [u', decreaseSegment_state, hs₀_seg, and_self, ↓reduceIte]
      rw [hdelta ε, hε_eq]
      simp only [stateSlack, hs₀_seg, and_self, ↓reduceIte]
      field_simp; ring
    exact Or.inl (filter_card_lt_of_mem hsub s₀ (hseg s₀ hs₀_seg.1 hs₀_seg.2)
      (not_lt.mpr (hstate_eq ▸ hlow_le s₀)))

/-- Construct a positive upward segment perturbation on `v` reducing the strict deficit set
`{s | v.state s < u.state s}` or breaking an active control mode at `(t₁, t₂)`. -/
theorem increaseSegment_step_exists {dev : Device} (hdev : dev.Valid) {s0u s0v : ℝ} {T : ℕ}
    {u v : Schedule T} (hu : IsFeasibleFrom dev s0u T u) (hv : IsFeasibleFrom dev s0v T v)
    {t₁ t₂ : Fin T} (ht : t₁ < t₂)
    (h1_pre : u.state t₁.castSucc ≤ v.state t₁.castSucc)
    (hseg : ∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 → v.state s < u.state s)
    (h2_post : u.state t₂.succ ≤ v.state t₂.succ)
    (high : Fin (T + 1) → ℝ) (hhigh_max : ∀ t : Fin T, high t.succ ≤ dev.sMax)
    (hle_high : ∀ s : Fin (T + 1), u.state s ≤ high s) :
    ∃ ε : ℝ, 0 < ε ∧
      IsFeasibleFrom dev s0v T (increaseSegment dev v t₁ t₂ ε) ∧
      (increaseSegment dev v t₁ t₂ ε).state (Fin.last T) = v.state (Fin.last T) ∧
      ((∀ s : Fin (T + 1), v.state s ≤ high s) →
        ∀ s : Fin (T + 1), (increaseSegment dev v t₁ t₂ ε).state s ≤ high s) ∧
      ((Finset.univ.filter (fun s : Fin (T + 1) ↦
          (increaseSegment dev v t₁ t₂ ε).state s < u.state s)).card <
        (Finset.univ.filter (fun s : Fin (T + 1) ↦ v.state s < u.state s)).card ∨
      ((Finset.univ.filter (fun s : Fin (T + 1) ↦
          (increaseSegment dev v t₁ t₂ ε).state s < u.state s)) =
        (Finset.univ.filter (fun s : Fin (T + 1) ↦ v.state s < u.state s)) ∧
        (if 0 < (increaseSegment dev v t₁ t₂ ε).pDischarge t₁ then 1 else 0) +
          (if 0 < (increaseSegment dev v t₁ t₂ ε).pCharge t₂ then 1 else 0) <
        (if 0 < v.pDischarge t₁ then 1 else 0) + (if 0 < v.pCharge t₂ then 1 else 0))) := by
  classical
  have h1_post : v.state t₁.succ < u.state t₁.succ := by
    refine hseg t₁.succ ?_ ?_
    · simp only [Fin.val_succ, lt_add_iff_pos_right, zero_lt_one]
    · simp only [Fin.val_succ]; exact ht
  have h2_pre : v.state t₂.castSucc < u.state t₂.castSucc := by
    refine hseg t₂.castSucc ?_ ?_
    · simp only [Fin.val_castSucc]; exact ht
    · simp only [Fin.val_castSucc, le_rfl]
  obtain ⟨_, _, hv_c1, _, _, hv_d2⟩ :=
    segment_step_properties hdev hu hv h1_pre h1_post h2_pre h2_post
  have hc := hdev.etaCharge_pos
  have hd := hdev.etaDischarge_pos
  have hdt := hdev.dt_pos
  have hrho := hdev.rho_pos
  set r := dev.rho ^ (t₂.1 - t₁.1)
  have hr : 0 < r := pow_pos hrho _
  set η := dev.etaCharge * dev.etaDischarge
  have hη : 0 < η := hdev.roundTripEff_pos
  let b₁ : ℝ := if 0 < v.pDischarge t₁ then v.pDischarge t₁ else dev.pChargeMax - v.pCharge t₁
  have hb₁ : 0 < b₁ := by
    by_cases h1 : 0 < v.pDischarge t₁
    · simp only [b₁, h1, ↓reduceIte]
    · simp only [b₁, h1, ↓reduceIte]
      exact sub_pos.mpr (hv_c1 (le_antisymm (not_lt.mp h1) (hv.pDischarge_nonneg t₁)))
  let b₂ : ℝ :=
    if 0 < v.pCharge t₂ then
      if 0 < v.pDischarge t₁ then v.pCharge t₂ / (r / η) else v.pCharge t₂ / r
    else
      if 0 < v.pDischarge t₁ then (dev.pDischargeMax - v.pDischarge t₂) / r
      else (dev.pDischargeMax - v.pDischarge t₂) / (r * η)
  have hb₂ : 0 < b₂ := by
    by_cases h2 : 0 < v.pCharge t₂ <;> by_cases h1 : 0 < v.pDischarge t₁ <;>
      simp only [b₂, h1, h2, ↓reduceIte]
    · exact div_pos h2 (div_pos hr hη)
    · exact div_pos h2 hr
    · exact div_pos (sub_pos.mpr (hv_d2 (le_antisymm (not_lt.mp h2) (hv.pCharge_nonneg t₂)))) hr
    · exact div_pos (sub_pos.mpr (hv_d2 (le_antisymm (not_lt.mp h2) (hv.pCharge_nonneg t₂))))
        (mul_pos hr hη)
  let rate₁ : ℝ := if 0 < v.pDischarge t₁ then dev.dt / dev.etaDischarge else dev.dt * dev.etaCharge
  have hrate₁ : 0 < rate₁ := by
    dsimp [rate₁]; split_ifs
    · exact div_pos hdt hd
    · exact mul_pos hdt hc
  have hdelta : ∀ ε, increaseDelta dev v t₁ ε = rate₁ * ε := fun ε ↦ by
    simp only [increaseDelta_def, rate₁]; split_ifs <;> ring
  let stateSlack : Fin (T + 1) → ℝ := fun s ↦
    if t₁.1 < s.1 ∧ s.1 ≤ t₂.1 then
      (high s - v.state s) / (dev.rho ^ (s.1 - (t₁.1 + 1)) * rate₁)
    else min b₁ b₂
  have hslack : ∀ s, 0 < stateSlack s := by
    intro s; dsimp [stateSlack]; split_ifs with hs
    · exact div_pos (sub_pos.mpr ((hseg s hs.1 hs.2).trans_le (hle_high s)))
        (mul_pos (pow_pos hrho _) hrate₁)
    · exact lt_min hb₁ hb₂
  obtain ⟨s_min, _, hs_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty stateSlack
  set ε := min (min b₁ b₂) (Finset.univ.inf' Finset.univ_nonempty stateSlack)
  have hε_pos : 0 < ε := by
    change 0 < min (min b₁ b₂) (Finset.univ.inf' Finset.univ_nonempty stateSlack)
    rw [hs_min]; exact lt_min (lt_min hb₁ hb₂) (hslack s_min)
  have hε_b1 : ε ≤ b₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_b2 : ε ≤ b₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_slack : ∀ s, ε ≤ stateSlack s := fun s ↦
    (min_le_right _ _).trans (Finset.inf'_le stateSlack (Finset.mem_univ s))
  set v' := increaseSegment dev v t₁ t₂ ε
  have hhigh_seg : ∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 → v'.state s ≤ high s := by
    intro s hs1 hs2
    have hs_pos : 0 < dev.rho ^ (s.1 - (t₁.1 + 1)) * rate₁ := mul_pos (pow_pos hrho _) hrate₁
    have hle_s : ε ≤ (high s - v.state s) / (dev.rho ^ (s.1 - (t₁.1 + 1)) * rate₁) := by
      simpa [stateSlack, hs1, hs2] using hε_slack s
    rw [le_div_iff₀' hs_pos] at hle_s
    simp only [v', increaseSegment_state, hs1, hs2, and_self, ↓reduceIte]
    rw [hdelta ε]; linarith
  have hv' : IsFeasibleFrom dev s0v T v' := by
    refine isFeasibleFrom_increaseSegment hdev hv ht hε_pos.le ?_ ?_ ?_ ?_ ?_
    · intro h1; simpa [b₁, h1] using hε_b1
    · intro h1; have hb : b₁ = dev.pChargeMax - v.pCharge t₁ := by simp [b₁, h1]
      linarith
    · intro h2
      by_cases h1 : 0 < v.pDischarge t₁ <;> simp only [h1, ↓reduceIte]
      · have hb : b₂ = v.pCharge t₂ / (r / η) := by simp [b₂, h1, h2]
        rw [← le_div_iff₀' (div_pos hr hη)]; exact hε_b2.trans_eq hb
      · have hb : b₂ = v.pCharge t₂ / r := by simp [b₂, h1, h2]
        rw [← le_div_iff₀' hr]; exact hε_b2.trans_eq hb
    · intro h2
      by_cases h1 : 0 < v.pDischarge t₁ <;> simp only [h1, ↓reduceIte]
      · have hb : b₂ = (dev.pDischargeMax - v.pDischarge t₂) / r := by simp [b₂, h1, h2]
        have hdiv : ε ≤ (dev.pDischargeMax - v.pDischarge t₂) / r := hε_b2.trans_eq hb
        rw [le_div_iff₀' hr] at hdiv; linarith
      · have hb : b₂ = (dev.pDischargeMax - v.pDischarge t₂) / (r * η) := by simp [b₂, h1, h2]
        have hdiv : ε ≤ (dev.pDischargeMax - v.pDischarge t₂) / (r * η) := hε_b2.trans_eq hb
        rw [le_div_iff₀' (mul_pos hr hη)] at hdiv; linarith
    · intro s hs1 hs2
      have hhigh_s : high s ≤ dev.sMax := by
        have heq : (⟨s.1 - 1, by omega⟩ : Fin T).succ = s := Fin.ext (by simp; omega)
        simpa [heq] using hhigh_max ⟨s.1 - 1, by omega⟩
      have hseg_s := hhigh_seg s hs1 hs2
      simp only [v', increaseSegment_state, hs1, hs2, and_self, ↓reduceIte] at hseg_s
      exact hseg_s.trans hhigh_s
  refine ⟨ε, hε_pos, hv', increaseSegment_state_last dev v t₁ t₂ ε, ?_, ?_⟩
  · intro hhigh_v s
    by_cases hs : t₁.1 < s.1 ∧ s.1 ≤ t₂.1
    · exact hhigh_seg s hs.1 hs.2
    · have heq : v'.state s = v.state s := by simp [v', hs]
      rw [heq]; exact hhigh_v s
  have hsub : Finset.univ.filter (fun s : Fin (T + 1) ↦ v'.state s < u.state s) ⊆
      Finset.univ.filter (fun s : Fin (T + 1) ↦ v.state s < u.state s) := fun s hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact (le_increaseSegment_state dev hdev v t₁ t₂ hε_pos.le s).trans_lt hs
  rcases min_slack_cases ε b₁ b₂ t₁ t₂ stateSlack rfl (fun s hs ↦ by simp [stateSlack, hs]) with
    hε_eq | hε_eq | ⟨s₀, hs₀_seg, hε_eq⟩
  · by_cases h1 : 0 < v.pDischarge t₁
    · have hb : b₁ = v.pDischarge t₁ := by simp [b₁, h1]
      have hpd1 : v'.pDischarge t₁ = 0 := by simp [v', h1, hε_eq, hb]
      have hpc2 : (if 0 < v'.pCharge t₂ then 1 else 0) ≤
          (if 0 < v.pCharge t₂ then 1 else 0) := by
        by_cases h2 : 0 < v.pCharge t₂
        · simp only [h2, ↓reduceIte]; split_ifs <;> omega
        · have hpc2' : v'.pCharge t₂ = 0 := by simp [v', ht.ne', h2]
          simp [h2, hpc2']
      refine filter_card_or_mode_drop hsub ?_
      change (if 0 < v'.pDischarge t₁ then 1 else 0) + (if 0 < v'.pCharge t₂ then 1 else 0) <
        (if 0 < v.pDischarge t₁ then 1 else 0) + (if 0 < v.pCharge t₂ then 1 else 0)
      rw [hpd1]; simp only [lt_self_iff_false, ↓reduceIte, h1]; omega
    · have hb : b₁ = dev.pChargeMax - v.pCharge t₁ := by simp [b₁, h1]
      have hpc1 : v'.pCharge t₁ = dev.pChargeMax := by
        simp [v', h1, hε_eq, hb]
      have hpd1 : v'.pDischarge t₁ = 0 := by simp [v', h1]
      have hst1 : u.state t₁.succ ≤ v'.state t₁.succ := by
        have hsu := hu.state_succ t₁
        have hsv' := hv'.state_succ t₁
        have hcast : v'.state t₁.castSucc = v.state t₁.castSucc := by
          simp [v', Fin.val_castSucc]
        have hmul : dev.rho * u.state t₁.castSucc ≤ dev.rho * v'.state t₁.castSucc :=
          mul_le_mul_of_nonneg_left (hcast ▸ h1_pre) hrho.le
        have hup1 : dev.dt * dev.etaCharge * u.pCharge t₁ ≤
            dev.dt * dev.etaCharge * dev.pChargeMax :=
          mul_le_mul_of_nonneg_left (hu.pCharge_le_max t₁) (mul_nonneg hdt.le hc.le)
        have hup2 : 0 ≤ (dev.dt / dev.etaDischarge) * u.pDischarge t₁ :=
          mul_nonneg (div_nonneg hdt.le hd.le) (hu.pDischarge_nonneg t₁)
        rw [hpc1, hpd1] at hsv'
        ring_nf at hsu hsv' hup1 hup2
        linarith
      refine Or.inl (filter_card_lt_of_mem hsub t₁.succ (hseg t₁.succ
        (by simp only [Fin.val_succ, lt_add_iff_pos_right, zero_lt_one])
        (by simp only [Fin.val_succ]; exact ht)) (not_lt.mpr hst1))
  · by_cases h2 : 0 < v.pCharge t₂
    · have hpc2 : v'.pCharge t₂ = 0 := by
        by_cases h1 : 0 < v.pDischarge t₁
        · have hb : b₂ = v.pCharge t₂ / (r / η) := by simp [b₂, h1, h2]
          have hrη : r / η ≠ 0 := (div_pos hr hη).ne'
          simp only [v', increaseSegment_pCharge, ht.ne', h2, h1, ↓reduceIte, hε_eq, hb]
          change v.pCharge t₂ - r / η * (v.pCharge t₂ / (r / η)) = 0
          field_simp; ring
        · have hb : b₂ = v.pCharge t₂ / r := by simp [b₂, h1, h2]
          have hr0 : r ≠ 0 := hr.ne'
          simp only [v', increaseSegment_pCharge, ht.ne', h2, h1, ↓reduceIte, hε_eq, hb]
          change v.pCharge t₂ - r * (v.pCharge t₂ / r) = 0
          field_simp; ring
      have hpd1 : (if 0 < v'.pDischarge t₁ then 1 else 0) ≤
          (if 0 < v.pDischarge t₁ then 1 else 0) := by
        by_cases h1 : 0 < v.pDischarge t₁
        · simp [h1]; split_ifs <;> omega
        · have hpd1' : v'.pDischarge t₁ = 0 := by simp [v', h1]
          simp [h1, hpd1']
      refine filter_card_or_mode_drop hsub ?_
      change (if 0 < v'.pDischarge t₁ then 1 else 0) + (if 0 < v'.pCharge t₂ then 1 else 0) <
        (if 0 < v.pDischarge t₁ then 1 else 0) + (if 0 < v.pCharge t₂ then 1 else 0)
      rw [hpc2]; simp only [lt_self_iff_false, ↓reduceIte, h2]; omega
    · have hpd2 : v'.pDischarge t₂ = dev.pDischargeMax := by
        by_cases h1 : 0 < v.pDischarge t₁
        · have hb : b₂ = (dev.pDischargeMax - v.pDischarge t₂) / r := by simp [b₂, h1, h2]
          have hr0 : r ≠ 0 := hr.ne'
          simp only [v', increaseSegment_pDischarge, ht.ne', h2, h1, ↓reduceIte, hε_eq, hb]
          change v.pDischarge t₂ + r * ((dev.pDischargeMax - v.pDischarge t₂) / r) =
            dev.pDischargeMax
          field_simp; ring
        · have hb : b₂ = (dev.pDischargeMax - v.pDischarge t₂) / (r * η) := by simp [b₂, h1, h2]
          have hrη : r * η ≠ 0 := (mul_pos hr hη).ne'
          simp only [v', increaseSegment_pDischarge, ht.ne', h2, h1, ↓reduceIte, hε_eq, hb]
          change v.pDischarge t₂ + r * η * ((dev.pDischargeMax - v.pDischarge t₂) / (r * η)) =
            dev.pDischargeMax
          field_simp; ring
      have hpc2 : v'.pCharge t₂ = 0 := by simp [v', ht.ne', h2]
      have hcast2 : u.state t₂.castSucc ≤ v'.state t₂.castSucc := by
        have hsu := hu.state_succ t₂
        have hsv' := hv'.state_succ t₂
        have hsucc2 : v'.state t₂.succ = v.state t₂.succ := by
          simp [v', Fin.val_succ]
        have hup1 : 0 ≤ dev.dt * dev.etaCharge * u.pCharge t₂ :=
          mul_nonneg (mul_nonneg hdt.le hc.le) (hu.pCharge_nonneg t₂)
        have hup2 : (dev.dt / dev.etaDischarge) * u.pDischarge t₂ ≤
            (dev.dt / dev.etaDischarge) * dev.pDischargeMax :=
          mul_le_mul_of_nonneg_left (hu.pDischarge_le_max t₂) (div_nonneg hdt.le hd.le)
        rw [hpc2, hpd2, hsucc2] at hsv'
        have hrho_le : dev.rho * u.state t₂.castSucc ≤ dev.rho * v'.state t₂.castSucc := by
          ring_nf at hsu hsv' hup1 hup2 ⊢
          linarith
        exact le_of_mul_le_mul_left hrho_le hrho
      refine Or.inl (filter_card_lt_of_mem hsub t₂.castSucc (hseg t₂.castSucc
        (by simp only [Fin.val_castSucc]; exact ht) (by simp only [Fin.val_castSucc, le_rfl]))
        (not_lt.mpr hcast2))
  · have hs_ne : dev.rho ^ (s₀.1 - (t₁.1 + 1)) * rate₁ ≠ 0 :=
      (mul_pos (pow_pos hrho _) hrate₁).ne'
    have hstate_eq : v'.state s₀ = high s₀ := by
      simp only [v', increaseSegment_state, hs₀_seg, and_self, ↓reduceIte]
      rw [hdelta ε, hε_eq]
      simp only [stateSlack, hs₀_seg, and_self, ↓reduceIte]
      field_simp; ring
    exact Or.inl (filter_card_lt_of_mem hsub s₀ (hseg s₀ hs₀_seg.1 hs₀_seg.2)
      (not_lt.mpr (hstate_eq ▸ hle_high s₀)))

/-- Optimality invariance of `decreaseSegment` and `increaseSegment` across an excursion pair
`(t₁, t₂)` when prices are nonnegative or round-trip efficiency equals `1`. -/
theorem segment_objective_eq_of_optimal {dev : Device} (hdev : dev.Valid)
    {s0u s0v : ℝ} {T : ℕ} (price : Fin T → ℝ)
    (hprice : (∀ t : Fin T, 0 ≤ price t) ∨ dev.roundTripEff = 1)
    {u v : Schedule T}
    (hu_feas : IsFeasibleFrom dev s0u T u)
    (hu_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0u T y ∧ y.state (Fin.last T) = u.state (Fin.last T)} u)
    (hv_feas : IsFeasibleFrom dev s0v T v)
    (hv_max : IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev s0v T y ∧ y.state (Fin.last T) = v.state (Fin.last T)} v)
    {t₁ t₂ : Fin T} (ht : t₁ < t₂)
    (h1_pre : u.state t₁.castSucc ≤ v.state t₁.castSucc)
    (hseg : ∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 → v.state s < u.state s)
    (h2_post : u.state t₂.succ ≤ v.state t₂.succ) (ε : ℝ) :
    objective dev T price (decreaseSegment dev u t₁ t₂ ε) = objective dev T price u ∧
      objective dev T price (increaseSegment dev v t₁ t₂ ε) = objective dev T price v := by
  have h1_post : v.state t₁.succ < u.state t₁.succ := by
    refine hseg t₁.succ ?_ ?_
    · simp only [Fin.val_succ, lt_add_iff_pos_right, zero_lt_one]
    · simp only [Fin.val_succ]; exact ht
  have h2_pre : v.state t₂.castSucc < u.state t₂.castSucc := by
    refine hseg t₂.castSucc ?_ ?_
    · simp only [Fin.val_castSucc]; exact ht
    · simp only [Fin.val_castSucc, le_rfl]
  obtain ⟨hnot1, _, _, hnot2, _, _⟩ :=
    segment_step_properties hdev hu_feas hv_feas h1_pre h1_post h2_pre h2_post
  obtain ⟨εu, hεu_pos, hu'_feas, hu'_end, _, _⟩ :=
    decreaseSegment_step_exists hdev hu_feas hv_feas ht h1_pre hseg h2_post v.state
      hv_feas.sMin_le_state (fun _ ↦ le_rfl)
  obtain ⟨εv, hεv_pos, hv'_feas, hv'_end, _, _⟩ :=
    increaseSegment_step_exists hdev hu_feas hv_feas ht h1_pre hseg h2_post u.state
      hu_feas.state_le_sMax (fun _ ↦ le_rfl)
  have hu_le : objective dev T price (decreaseSegment dev u t₁ t₂ εu) ≤ objective dev T price u :=
    hu_max ⟨hu'_feas, hu'_end⟩
  have hv_le : objective dev T price (increaseSegment dev v t₁ t₂ εv) ≤ objective dev T price v :=
    hv_max ⟨hv'_feas, hv'_end⟩
  rw [← sub_nonpos, objective_decreaseSegment dev price hu_feas ht εu] at hu_le
  rw [← sub_nonpos, objective_increaseSegment dev price hv_feas ht εv] at hv_le
  set r := dev.rho ^ (t₂.1 - t₁.1)
  have hr : 0 < r := pow_pos hdev.rho_pos _
  set η := dev.etaCharge * dev.etaDischarge
  have hη_pos : 0 < η := hdev.roundTripEff_pos
  have hη_le : η ≤ 1 := hdev.roundTripEff_le_one
  set p₁ := price t₁
  set rp₂ := r * price t₂
  have hmul_eq : r * η * price t₂ = η * rp₂ := by simp only [rp₂]; ring
  have hdiv_eq : (r / η) * price t₂ = rp₂ / η := by simp only [rp₂]; ring
  have hu_ineq :
      p₁ - (if 0 < u.pCharge t₁ then
        if 0 < u.pDischarge t₂ then η * rp₂ else rp₂
      else
        if 0 < u.pDischarge t₂ then rp₂ else rp₂ / η) ≤ 0 := by
    have h0 := nonpos_of_mul_nonpos_right hu_le (mul_pos hdev.dt_pos hεu_pos)
    simpa only [p₁, rp₂, hmul_eq, hdiv_eq] using h0
  have hv_ineq :
      (if 0 < v.pDischarge t₁ then
        if 0 < v.pCharge t₂ then rp₂ / η else rp₂
      else
        if 0 < v.pCharge t₂ then rp₂ else η * rp₂) - p₁ ≤ 0 := by
    have h0 := nonpos_of_mul_nonpos_right hv_le (mul_pos hdev.dt_pos hεv_pos)
    simpa only [p₁, rp₂, hmul_eq, hdiv_eq] using h0
  have hηp1 : η * p₁ ≤ p₁ := by
    rcases hprice with hp | hη1
    · exact mul_le_of_le_one_left (hp t₁) hη_le
    · have hη1' : η = 1 := hη1; rw [hη1', one_mul]
  have hηrp2 : η * rp₂ ≤ rp₂ := by
    rcases hprice with hp | hη1
    · exact mul_le_of_le_one_left (mul_nonneg hr.le (hp t₂)) hη_le
    · have hη1' : η = 1 := hη1; rw [hη1', one_mul]
  have hp1_div : p₁ ≤ p₁ / η := (le_div_iff₀' hη_pos).mpr hηp1
  have hrp2_div : rp₂ ≤ rp₂ / η := (le_div_iff₀' hη_pos).mpr hηrp2
  have hu_eq :
      p₁ - (if 0 < u.pCharge t₁ then
        if 0 < u.pDischarge t₂ then η * rp₂ else rp₂
      else
        if 0 < u.pDischarge t₂ then rp₂ else rp₂ / η) = 0 := by
    by_cases hu1 : 0 < u.pCharge t₁ <;> by_cases hu2 : 0 < u.pDischarge t₂ <;>
      by_cases hv1 : 0 < v.pDischarge t₁ <;> by_cases hv2 : 0 < v.pCharge t₂
    all_goals
      simp only [hu1, hu2, hv1, hv2, ↓reduceIte] at hu_ineq hv_ineq ⊢
      first
      | (exfalso; exact hnot1 ⟨by linarith [hu_feas.pCharge_nonneg t₁],
          by linarith [hv_feas.pDischarge_nonneg t₁]⟩)
      | (exfalso; exact hnot2 ⟨by linarith [hu_feas.pDischarge_nonneg t₂],
          by linarith [hv_feas.pCharge_nonneg t₂]⟩)
      | linarith [hηp1, hηrp2, hp1_div, hrp2_div]
  have hv_eq :
      (if 0 < v.pDischarge t₁ then
        if 0 < v.pCharge t₂ then rp₂ / η else rp₂
      else
        if 0 < v.pCharge t₂ then rp₂ else η * rp₂) - p₁ = 0 := by
    by_cases hu1 : 0 < u.pCharge t₁ <;> by_cases hu2 : 0 < u.pDischarge t₂ <;>
      by_cases hv1 : 0 < v.pDischarge t₁ <;> by_cases hv2 : 0 < v.pCharge t₂
    all_goals
      simp only [hu1, hu2, hv1, hv2, ↓reduceIte] at hu_ineq hv_ineq ⊢
      first
      | (exfalso; exact hnot1 ⟨by linarith [hu_feas.pCharge_nonneg t₁],
          by linarith [hv_feas.pDischarge_nonneg t₁]⟩)
      | (exfalso; exact hnot2 ⟨by linarith [hu_feas.pDischarge_nonneg t₂],
          by linarith [hv_feas.pCharge_nonneg t₂]⟩)
      | linarith [hηp1, hηrp2, hp1_div, hrp2_div]
  refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
  · rw [objective_decreaseSegment dev price hu_feas ht ε]
    change dev.dt * ε * (p₁ - if 0 < u.pCharge t₁ then
      if 0 < u.pDischarge t₂ then r * η * price t₂ else rp₂
    else if 0 < u.pDischarge t₂ then rp₂ else (r / η) * price t₂) = 0
    rw [hmul_eq, hdiv_eq, hu_eq, mul_zero]
  · rw [objective_increaseSegment dev price hv_feas ht ε]
    change dev.dt * ε * ((if 0 < v.pDischarge t₁ then
      if 0 < v.pCharge t₂ then (r / η) * price t₂ else rp₂
    else if 0 < v.pCharge t₂ then rp₂ else r * η * price t₂) - p₁) = 0
    rw [hmul_eq, hdiv_eq, hv_eq, mul_zero]

end Papers.arxiv_2411_17463
