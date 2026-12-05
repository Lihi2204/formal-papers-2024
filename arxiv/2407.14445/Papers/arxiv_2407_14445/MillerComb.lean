module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2407_14445.MillerInterval

import Mathlib.Data.List.GetD

/-!
# Index Stair Structure and Right-Endpoint Stability for Miller's Test

This module proves the core structural properties of the index stair
`(t_0, s_1, t_1, ..., s_l, t_l)`
and right-endpoint sequence `r^j(i)` in Miller's finite test construction from Section 2.2 of
`arXiv:2407.14445`:

- `millerStair_spec` (`claim:p-q-sequence`): empty iff `t_0 = j - 1`, strict stair inequalities,
  and range optimality.
- `millerRightIdx_of_le`, `millerRightIdx_le_of_le` (`claim:before`): `r^j(i) = i` for `j ≤ i`
  and `r^j(i) ≤ j` for `i ≤ j`.
- `millerRightIdx_pred_of_mem_stair`, `millerGamma_rightIdx_mono` (`claim:previous-step`):
  `r^{j-1}(s_h) = t_h` and monotonicity of `γ(r^j(i))`.
- `millerPairInterval_le`: every interval `U_i^j` is nonempty (`U.1 ≤ U.2`).
- `millerRightIdx_terminal`: terminal expansions (`h ≥ 1`) remain frozen at all later steps.

## Main declarations

- `millerStair_fst_lt`, `millerStair_fst_nodup`, `millerStair_spec`.
- `millerRightIdx_of_le`, `millerRightIdx_le_of_le`, `millerRightIdx_of_mem_stair`,
  `millerRightIdx_eq_pred_of_not_mem`, `millerRightIdx_pred_of_mem_stair`,
  `millerGamma_rightIdx_mono`, `millerPairInterval_le`, `millerRightIdx_terminal`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - `\label{claim:p-q-sequence}`: `millerStair_spec`.
  - `\label{claim:before}`: `millerRightIdx_of_le`, `millerRightIdx_le_of_le`.
  - `\label{claim:previous-step}`: `millerRightIdx_pred_of_mem_stair`,
    `millerGamma_rightIdx_mono`.
  - Terminal expansion claim (`main.tex:1051`): `millerRightIdx_terminal`.

## Formalization Notes

- In `\label{claim:p-q-sequence}` (`main.tex:971`), the inequality chain `\eqref{eq:stair-values}`
  writes `\delta_{s_l} < \gamma_{t_l}` unconditionally, appealing to Claim 11. When $q_0 = 0$
  and $j = 1$ with $s_1 = t_1 = 0$, we have
  $\delta_{s_1} = g(0) = \gamma_{t_1}$ (`millerStair_zero_endpoint_eq_counterexample`). The sharp
  inequalities $\delta_{s_h} \le \gamma_{t_h}$ for $0 \le q_{t_h}$ and $\delta_{s_h} < \gamma_{t_h}$
  for $0 < q_{t_h}$ hold unconditionally and are included in `millerStair_spec`.
-/

public section

namespace Papers.arxiv_2407_14445

/-! ### Index stair structure (`claim:p-q-sequence`) -/

private lemma millerStairAux_fuel_irrel (c d : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) :
    ∀ fuel₁ fuel₂ lo, j - lo ≤ fuel₁ → j - lo ≤ fuel₂ →
      millerStairAux c d pts j fuel₁ lo = millerStairAux c d pts j fuel₂ lo := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ lo h1 _
    have hge : ¬ lo < j := by omega
    cases fuel₂ <;> simp [millerStairAux_zero, millerStairAux_succ, hge]
  | succ f1 ih =>
    intro fuel₂ lo h1 h2
    by_cases hlt : lo < j
    · cases fuel₂ with
      | zero => omega
      | succ f2 =>
        simp only [millerStairAux_succ, hlt, ↓reduceIte]
        congr 1
        set s := rangeMin (ptDelta d pts) lo (j - 1 - lo)
        set t := rangeMax (ptGamma c pts) s (j - 1 - s)
        have hs : lo ≤ s := (rangeMin_spec (ptDelta d pts) lo (j - 1 - lo)).1
        have ht : s ≤ t := (rangeMax_spec (ptGamma c pts) s (j - 1 - s)).1
        exact ih f2 (t + 1) (by omega) (by omega)
    · cases fuel₂ <;> simp [millerStairAux_zero, millerStairAux_succ, hlt]

/-- Equivalence between `millerStairAux ... = []` and `j ≤ lo` under sufficient fuel. -/
theorem millerStairAux_eq_nil_iff (c d : ℚ) (pts : List (ℚ × ℚ)) (j fuel lo : ℕ)
    (hfuel : j - lo ≤ fuel) :
    millerStairAux c d pts j fuel lo = [] ↔ j ≤ lo := by
  cases fuel with
  | zero =>
    simp only [millerStairAux_zero, true_iff]; omega
  | succ f =>
    simp only [millerStairAux_succ]
    split_ifs with h
    · simp; omega
    · simp; omega

private lemma millerStairAux_spec_raw (c d : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ)
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·)) (hj : j < pts.length) :
    ∀ fuel lo, j - lo ≤ fuel →
      let L := millerStairAux c d pts j fuel lo
      (∀ h (hh : h < L.length),
        let loH := if hh0 : h = 0 then lo else L[h - 1].2 + 1
        loH ≤ L[h].1 ∧ L[h].1 ≤ L[h].2 ∧ L[h].2 ≤ j - 1 ∧
        (∀ x, loH ≤ x → x < j → ptDelta d pts L[h].1 ≤ ptDelta d pts x) ∧
        (∀ x, L[h].1 < x → x < j → ptDelta d pts L[h].1 < ptDelta d pts x) ∧
        (∀ y, L[h].1 ≤ y → y < j → ptGamma c pts y ≤ ptGamma c pts L[h].2) ∧
        (∀ y, L[h].2 < y → y < j → ptGamma c pts y < ptGamma c pts L[h].2) ∧
        (L[h].1 = L[h].2 → h + 1 = L.length ∧ L[h].2 = j - 1)) ∧
      (∀ hne : L ≠ [], (L.getLast hne).2 = j - 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hfuel
    refine ⟨fun h hh ↦ by simp [millerStairAux_zero] at hh,
      fun hne ↦ by simp [millerStairAux_zero] at hne⟩
  | succ f ih =>
    intro lo hfuel
    by_cases hlt : lo < j
    · set s := rangeMin (ptDelta d pts) lo (j - 1 - lo)
      set t := rangeMax (ptGamma c pts) s (j - 1 - s)
      have hs := rangeMin_spec (ptDelta d pts) lo (j - 1 - lo)
      have ht := rangeMax_spec (ptGamma c pts) s (j - 1 - s)
      have hs1 : lo ≤ s := hs.1
      have hs2 : s ≤ j - 1 := by omega
      have ht1 : s ≤ t := ht.1
      have ht2 : t ≤ j - 1 := by omega
      have hL : millerStairAux c d pts j (f + 1) lo =
          (s, t) :: millerStairAux c d pts j f (t + 1) := by
        simp [millerStairAux_succ, hlt, s, t]
      obtain ⟨ih_all, ih_last⟩ := ih (t + 1) (by omega)
      set tail := millerStairAux c d pts j f (t + 1)
      have hst_eq : s = t → tail = [] ∧ t = j - 1 := by
        intro hst
        have hdm : ptDelta d pts s ≤ ptDelta d pts (j - 1) := hs.2.2.1 (j - 1) (by omega) (by omega)
        have hgm : ptGamma c pts (j - 1) ≤ ptGamma c pts t := ht.2.2.1 (j - 1) (by omega) (by omega)
        simp only [ptDelta_eq, ptGamma_eq] at hdm hgm
        have hdiff : (d - c) * (pts.getD (j - 1) (0, 0)).1 ≤ (d - c) * (pts.getD s (0, 0)).1 := by
          rw [← millerGamma_sub_millerDelta, ← millerGamma_sub_millerDelta, hst]
          rw [hst] at hdm
          linarith
        have hq : (pts.getD (j - 1) (0, 0)).1 ≤ (pts.getD s (0, 0)).1 := by
          have hdc : (0 : ℚ) < d - c := sub_pos.mpr hc
          nlinarith
        have hsj : s = j - 1 := by
          by_contra hne
          have hltq := pairwise_fst_lt hsort (by omega : s < j - 1) (by omega)
          linarith
        have htj : t = j - 1 := by omega
        have hnil : tail = [] := (millerStairAux_eq_nil_iff c d pts j f (t + 1) (by omega)).mpr
          (by omega)
        exact ⟨hnil, htj⟩
      simp only [hL]
      constructor
      · intro h hh
        cases h with
        | zero =>
          simp only [↓reduceDIte, List.getElem_cons_zero]
          refine ⟨hs1, ht1, ht2,
            fun x hx1 hx2 ↦ hs.2.2.1 x hx1 (by omega),
            fun x hx1 hx2 ↦ hs.2.2.2 x hx1 (by omega),
            fun y hy1 hy2 ↦ ht.2.2.1 y hy1 (by omega),
            fun y hy1 hy2 ↦ ht.2.2.2 y hy1 (by omega),
            fun hst ↦ ?_⟩
          obtain ⟨hnil, htj⟩ := hst_eq hst
          simp [tail, hnil, htj]
        | succ h' =>
          have hh' : h' < tail.length := by simpa using hh
          have hrec := ih_all h' hh'
          simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, List.getElem_cons_succ]
          cases h' with
          | zero =>
            simpa only [↓reduceDIte, List.getElem_cons_zero, List.length_cons,
              Nat.add_right_cancel_iff] using hrec
          | succ k =>
            simpa only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, List.getElem_cons_succ,
              List.length_cons, Nat.add_right_cancel_iff] using hrec
      · intro hne
        by_cases htail : tail = []
        · have hge : j ≤ t + 1 :=
            (millerStairAux_eq_nil_iff c d pts j f (t + 1) (by omega)).mp htail
          simp only [htail, List.getLast_singleton]
          omega
        · rw [List.getLast_cons htail]
          exact ih_last htail
    · have hL : millerStairAux c d pts j (f + 1) lo = [] := by simp [millerStairAux_succ, hlt]
      refine ⟨fun h hh ↦ by rw [hL] at hh; simp at hh,
        fun hne ↦ by rw [hL] at hne; exact absurd rfl hne⟩

/-- Comprehensive specification of the index stair at step `j`: empty iff `t_0 = some (j - 1)`,
strict inequality `γ_j < γ_{t_0}` when `t_0 = some t₀`, position chain
`t_0 < s_1 < t_1 < ... < s_l ≤ t_l = j - 1 < j`, strict monotonicity of `δ_{s_h}`, strict antitone
property of `γ_{t_h} ≤ γ_j`, nonstrict/strict comparison `δ_{s_h} ≤ γ_{t_h}` (and `<` when
`0 < q_{t_h}`), and range-optimality of each `(s_h, t_h)`. -/
theorem millerStair_spec {c d : ℚ} {pts : List (ℚ × ℚ)} {j : ℕ}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hj0 : 0 < j) (hj : j < pts.length) :
    let L := millerStair c d pts j
    (L = [] ↔ millerT0 c pts j = some (j - 1)) ∧
    (∀ h (hh : h < L.length),
      let loH := millerStairLo c d pts j h
      loH ≤ L[h].1 ∧ L[h].1 ≤ L[h].2 ∧ L[h].2 ≤ j - 1 ∧
      ptGamma c pts L[h].2 ≤ ptGamma c pts j ∧
      (∀ x, loH ≤ x → x < j → ptDelta d pts L[h].1 ≤ ptDelta d pts x) ∧
      (∀ x, L[h].1 < x → x < j → ptDelta d pts L[h].1 < ptDelta d pts x) ∧
      (∀ y, L[h].1 ≤ y → y < j → ptGamma c pts y ≤ ptGamma c pts L[h].2) ∧
      (∀ y, L[h].2 < y → y < j → ptGamma c pts y < ptGamma c pts L[h].2) ∧
      (L[h].1 = L[h].2 → h + 1 = L.length ∧ L[h].2 = j - 1)) ∧
    (∀ h (hh : h + 1 < L.length),
      L[h].1 < L[h].2 ∧ L[h].2 < L[h + 1].1 ∧
      ptDelta d pts L[h].1 < ptDelta d pts L[h + 1].1 ∧
      ptGamma c pts L[h + 1].2 < ptGamma c pts L[h].2) ∧
    (∀ hne : L ≠ [], (L.getLast hne).2 = j - 1) ∧
    (∀ t₀, millerT0 c pts j = some t₀ → ptGamma c pts j < ptGamma c pts t₀) ∧
    (∀ h (hh : h < L.length),
      (0 ≤ (pts.getD L[h].2 (0, 0)).1 → ptDelta d pts L[h].1 ≤ ptGamma c pts L[h].2) ∧
      (0 < (pts.getD L[h].2 (0, 0)).1 → ptDelta d pts L[h].1 < ptGamma c pts L[h].2)) := by
  set lo := millerStairStart c pts j
  have hdef : millerStair c d pts j = millerStairAux c d pts j (j - lo) lo :=
    millerStair_def c d pts j
  obtain ⟨hraw, hlast⟩ := millerStairAux_spec_raw c d pts j hc hsort hj (j - lo) lo le_rfl
  have hnil : millerStair c d pts j = [] ↔ millerT0 c pts j = some (j - 1) := by
    rw [hdef, millerStairAux_eq_nil_iff c d pts j (j - lo) lo le_rfl]
    simp only [lo, millerStairStart_def]
    cases ht0 : millerT0 c pts j with
    | none => simp; omega
    | some t =>
      dsimp only
      have ht := ((millerT0_some_iff c pts j t).mp ht0).1
      simp only [Option.some.injEq]
      constructor
      · intro h_le
        exact Nat.eq_sub_of_add_eq (Nat.le_antisymm (Nat.succ_le_of_lt ht) h_le)
      · intro h_eq
        rw [h_eq, Nat.sub_add_cancel hj0]
  have hlo_eq : ∀ h (hh : h < (millerStair c d pts j).length),
      millerStairLo c d pts j h =
        if hh0 : h = 0 then lo else (millerStair c d pts j)[h - 1].2 + 1 := by
    intro h hh
    simp only [millerStairLo_def]
    split_ifs with hh0
    · rfl
    · rw [List.getD_eq_getElem _ _ (by omega)]
  have hlo_ge : ∀ h (hh : h < (millerStairAux c d pts j (j - lo) lo).length),
      lo ≤ (millerStairAux c d pts j (j - lo) lo)[h].1 := by
    intro h
    induction h with
    | zero =>
      intro hh
      have := (hraw 0 hh).1
      simpa using this
    | succ k ih =>
      intro hh
      have hk := ih (by omega)
      have h1 := (hraw k (by omega)).2.1
      have h2 := (hraw (k + 1) hh).1
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at h2
      omega
  have hpoint : ∀ h (hh : h < (millerStair c d pts j).length),
      let loH := millerStairLo c d pts j h
      loH ≤ (millerStair c d pts j)[h].1 ∧
      (millerStair c d pts j)[h].1 ≤ (millerStair c d pts j)[h].2 ∧
      (millerStair c d pts j)[h].2 ≤ j - 1 ∧
      ptGamma c pts (millerStair c d pts j)[h].2 ≤ ptGamma c pts j ∧
      (∀ x, loH ≤ x → x < j →
        ptDelta d pts (millerStair c d pts j)[h].1 ≤ ptDelta d pts x) ∧
      (∀ x, (millerStair c d pts j)[h].1 < x → x < j →
        ptDelta d pts (millerStair c d pts j)[h].1 < ptDelta d pts x) ∧
      (∀ y, (millerStair c d pts j)[h].1 ≤ y → y < j →
        ptGamma c pts y ≤ ptGamma c pts (millerStair c d pts j)[h].2) ∧
      (∀ y, (millerStair c d pts j)[h].2 < y → y < j →
        ptGamma c pts y < ptGamma c pts (millerStair c d pts j)[h].2) ∧
      ((millerStair c d pts j)[h].1 = (millerStair c d pts j)[h].2 →
        h + 1 = (millerStair c d pts j).length ∧ (millerStair c d pts j)[h].2 = j - 1) := by
    intro h hh
    have hh_aux : h < (millerStairAux c d pts j (j - lo) lo).length := hdef ▸ hh
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hraw h hh_aux
    dsimp only
    rw [hlo_eq h hh]
    have hltj : (millerStairAux c d pts j (j - lo) lo)[h].2 < j := by omega
    have hlo_t : lo ≤ (millerStair c d pts j)[h].2 := by
      have h' : lo ≤ (millerStairAux c d pts j (j - lo) lo)[h].1 := hlo_ge h hh_aux
      have h1' : lo ≤ (millerStair c d pts j)[h].1 := by simpa only [← hdef] using h'
      have a2' : (millerStair c d pts j)[h].1 ≤ (millerStair c d pts j)[h].2 := by
        simpa only [← hdef] using a2
      exact h1'.trans a2'
    have a1' : (if hh0 : h = 0 then lo else (millerStair c d pts j)[h - 1].2 + 1) ≤
        (millerStair c d pts j)[h].1 := by simpa only [← hdef] using a1
    have a2' : (millerStair c d pts j)[h].1 ≤ (millerStair c d pts j)[h].2 := by
      simpa only [← hdef] using a2
    have a3' : (millerStair c d pts j)[h].2 ≤ j - 1 := by simpa only [← hdef] using a3
    have a4' : ∀ x, (if hh0 : h = 0 then lo else (millerStair c d pts j)[h - 1].2 + 1) ≤ x →
        x < j → ptDelta d pts (millerStair c d pts j)[h].1 ≤ ptDelta d pts x := by
      simpa only [← hdef] using a4
    have a5' : ∀ x, (millerStair c d pts j)[h].1 < x → x < j →
        ptDelta d pts (millerStair c d pts j)[h].1 < ptDelta d pts x := by
      simpa only [← hdef] using a5
    have a6' : ∀ y, (millerStair c d pts j)[h].1 ≤ y → y < j →
        ptGamma c pts y ≤ ptGamma c pts (millerStair c d pts j)[h].2 := by
      simpa only [← hdef] using a6
    have a7' : ∀ y, (millerStair c d pts j)[h].2 < y → y < j →
        ptGamma c pts y < ptGamma c pts (millerStair c d pts j)[h].2 := by
      simpa only [← hdef] using a7
    have a8' : (millerStair c d pts j)[h].1 = (millerStair c d pts j)[h].2 →
        h + 1 = (millerStair c d pts j).length ∧ (millerStair c d pts j)[h].2 = j - 1 := by
      simpa only [← hdef] using a8
    exact ⟨a1', a2', a3', ptGamma_le_of_stairStart_le hlo_t (by omega), a4', a5', a6', a7', a8'⟩
  refine ⟨hnil, hpoint, ?_, fun hne ↦ by simpa only [← hdef] using hlast (hdef ▸ hne),
    ?_, ?_⟩
  · intro h hh
    have hp1 := hpoint h (by omega)
    have hp2 := hpoint (h + 1) hh
    have hlo2 : millerStairLo c d pts j (h + 1) = (millerStair c d pts j)[h].2 + 1 := by
      rw [hlo_eq (h + 1) hh]
      simp
    have hst_lt : (millerStair c d pts j)[h].1 < (millerStair c d pts j)[h].2 := by
      rcases eq_or_lt_of_le hp1.2.1 with heq | hlt
      · have := (hp1.2.2.2.2.2.2.2.2 heq).1; omega
      · exact hlt
    have hts_lt : (millerStair c d pts j)[h].2 < (millerStair c d pts j)[h + 1].1 := by
      have := hp2.1; rw [hlo2] at this; omega
    have hdelta_lt :
        ptDelta d pts (millerStair c d pts j)[h].1 <
          ptDelta d pts (millerStair c d pts j)[h + 1].1 :=
      hp1.2.2.2.2.2.1 (millerStair c d pts j)[h + 1].1 (by omega) (by omega)
    have hgamma_lt :
        ptGamma c pts (millerStair c d pts j)[h + 1].2 <
          ptGamma c pts (millerStair c d pts j)[h].2 :=
      hp1.2.2.2.2.2.2.2.1 (millerStair c d pts j)[h + 1].2 (by omega) (by omega)
    exact ⟨hst_lt, hts_lt, hdelta_lt, hgamma_lt⟩
  · intro t₀ ht₀
    exact ((millerT0_some_iff c pts j t₀).mp ht₀).2.1
  · intro h hh
    have hpt := hpoint h hh
    have hst := hpt.2.1
    have htj := hpt.2.2.1
    have hd_le : ptDelta d pts (millerStair c d pts j)[h].1 ≤
        ptDelta d pts (millerStair c d pts j)[h].2 :=
      hpt.2.2.2.2.1 (millerStair c d pts j)[h].2 (hpt.1.trans hst) (by omega)
    have hdiff : ptGamma c pts (millerStair c d pts j)[h].2 -
        ptDelta d pts (millerStair c d pts j)[h].2 =
        (d - c) * (pts.getD (millerStair c d pts j)[h].2 (0, 0)).1 := by
      simp only [ptGamma_eq, ptDelta_eq]
      exact millerGamma_sub_millerDelta c d _
    have hdc : (0 : ℚ) < d - c := sub_pos.mpr hc
    constructor
    · intro hq0
      have hmul : 0 ≤ (d - c) * (pts.getD (millerStair c d pts j)[h].2 (0, 0)).1 :=
        mul_nonneg hdc.le hq0
      linarith
    · intro hq_pos
      have hmul : 0 < (d - c) * (pts.getD (millerStair c d pts j)[h].2 (0, 0)).1 :=
        mul_pos hdc hq_pos
      linarith

/-- Counterexample showing that strict inequality `δ_{s_l} < γ_{t_l}` fails at `q_0 = 0, j = 1`
for a valid monotone translation-function sample: when `c = 0`, `d = 1 / 2`, and
`pts = [(0, 0), (1 / 2, 1 / 4)]` (sampled from `g(q) = q / 2`), the stair at `j = 1` is
`[(0, 0)]`, and `δ_{s_1} = 0 = γ_{t_1}`. -/
theorem millerStair_zero_endpoint_eq_counterexample :
    let c : ℚ := 0
    let d : ℚ := 1 / 2
    let pts : List (ℚ × ℚ) := [(0, 0), (1 / 2, 1 / 4)]
    c < d ∧ (pts.map Prod.fst).Pairwise (· < ·) ∧
      (∀ p ∈ pts, (0 : ℚ) ≤ p.1 ∧ p.1 < 1 ∧ (0 : ℚ) ≤ p.2 ∧ p.2 < 1) ∧
      millerStair c d pts 1 = [(0, 0)] ∧
      ptDelta d pts 0 = ptGamma c pts 0 := by
  intro c d pts
  have hsort : (pts.map Prod.fst).Pairwise (· < ·) :=
    List.Pairwise.cons (fun b hb ↦ by rw [List.mem_singleton.mp hb]; norm_num)
      (List.Pairwise.cons (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil)
  have ht0 : millerT0 c pts 1 = none := by
    rw [millerT0_none_iff]
    intro z hz
    obtain rfl : z = 0 := by omega
    simp only [ptGamma_eq, millerGamma_eq, pts, List.getD_cons_zero, List.getD_cons_succ]
    norm_num [c]
  have hstair : millerStair c d pts 1 = [(0, 0)] := by
    rw [millerStair_def, millerStairStart_def, ht0]
    dsimp only
    rw [Nat.sub_zero, millerStairAux_succ]
    simp only [Nat.zero_lt_one, ↓reduceIte, Nat.sub_self, rangeMin_zero, rangeMax_zero,
      millerStairAux_zero]
  refine ⟨by norm_num, hsort, ?_, hstair, ?_⟩
  · intro p hp
    simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  · simp [ptDelta_eq, ptGamma_eq, millerDelta_eq, millerGamma_eq, pts]

/-! ### Helper lemmas for `stairLookup` and `millerRightIdx`
(`claim:before`, `claim:previous-step`, terminal) -/

private lemma stairLookup_none_of_not_mem {i tPrev : ℕ} {L : List (ℕ × ℕ)}
    (h : ∀ p ∈ L, p.1 ≠ i) : stairLookup i tPrev L = none := by
  induction L generalizing tPrev with
  | nil => exact stairLookup_nil i tPrev
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    simp only [stairLookup_cons_eq]
    have hne : i ≠ s := fun heq ↦ h (s, t) List.mem_cons_self heq.symm
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

private lemma stairLookup_some_iff {i tPrev r : ℕ} {L : List (ℕ × ℕ)}
    (hnd : (L.map Prod.fst).Nodup) :
    stairLookup i tPrev L = some r ↔
      ∃ h, ∃ hh : h < L.length, L[h].1 = i ∧
        r = if h = 0 then tPrev else (L.getD (h - 1) (0, 0)).2 := by
  induction L generalizing tPrev with
  | nil => simp [stairLookup_nil]
  | cons p rest ih =>
    rcases p with ⟨s, t⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [stairLookup_cons_eq]
    split_ifs with his
    · constructor
      · rintro ⟨rfl⟩
        exact ⟨0, by simp, his.symm, by simp⟩
      · rintro ⟨h, hh, hLh, rfl⟩
        cases h with
        | zero => simp
        | succ k =>
          exfalso
          apply hnd.1
          have hk : k < rest.length := by simpa using hh
          rw [← his, ← hLh]
          exact List.mem_map.mpr ⟨rest[k], List.getElem_mem hk, rfl⟩
    · rw [ih hnd.2]
      constructor
      · rintro ⟨k, hk, hLk, rfl⟩
        refine ⟨k + 1, by simpa using hk, by simpa using hLk, ?_⟩
        cases k with
        | zero => simp
        | succ m =>
          have hm : m < rest.length := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            List.getD_eq_getElem _ _ hm,
            List.getD_eq_getElem _ _ (by simp; omega : m + 1 < ((s, t) :: rest).length),
            List.getElem_cons_succ]
      · rintro ⟨h, hh, hLh, rfl⟩
        cases h with
        | zero => exact absurd hLh.symm his
        | succ k =>
          refine ⟨k, by simpa using hh, by simpa using hLh, ?_⟩
          cases k with
          | zero => simp
          | succ m =>
            have hm : m < rest.length := by simp at hh; omega
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
              List.getD_eq_getElem _ _ hm,
              List.getD_eq_getElem _ _ (by simp at hh; omega : m + 1 < ((s, t) :: rest).length),
              List.getElem_cons_succ]

/-- Every pair `(s, t)` in `millerStair c d pts j` satisfies `s < j` and `t < j`. -/
theorem millerStair_fst_lt {c d : ℚ} {pts : List (ℚ × ℚ)} {j : ℕ} :
    ∀ p ∈ millerStair c d pts j, p.1 < j ∧ p.2 < j := by
  have aux : ∀ fuel lo, ∀ p ∈ millerStairAux c d pts j fuel lo, p.1 < j ∧ p.2 < j := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hp; simp [millerStairAux_zero] at hp
    | succ f ih =>
      intro lo p hp
      simp only [millerStairAux_succ] at hp
      split_ifs at hp with hlt
      · rcases List.mem_cons.mp hp with rfl | hmem
        · set s := rangeMin (ptDelta d pts) lo (j - 1 - lo)
          have hs1 := (rangeMin_spec (ptDelta d pts) lo (j - 1 - lo)).1
          have hs2 := (rangeMin_spec (ptDelta d pts) lo (j - 1 - lo)).2.1
          have ht2 := (rangeMax_spec (ptGamma c pts) s (j - 1 - s)).2.1
          omega
        · exact ih _ p hmem
      · simp at hp
  rw [millerStair_def]
  exact aux _ _

/-- The first coordinates `s_h` of `millerStair c d pts j` are pairwise distinct. -/
theorem millerStair_fst_nodup {c d : ℚ} {pts : List (ℚ × ℚ)} {j : ℕ}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·)) (hj : j < pts.length) :
    ((millerStair c d pts j).map Prod.fst).Nodup := by
  cases j with
  | zero => simp [millerStair_def, millerStairAux_zero, millerStairStart_def]
  | succ k =>
    have hstep := (millerStair_spec hc hsort (Nat.succ_pos k) hj).2.2.1
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have hmono : ∀ u v (hu : u < (millerStair c d pts (k + 1)).length)
        (hv : v < (millerStair c d pts (k + 1)).length), u < v →
        (millerStair c d pts (k + 1))[u].1 < (millerStair c d pts (k + 1))[v].1 := by
      intro u v hu hv huv
      induction v with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ huv) with rfl | hlt
        · exact (hstep u hv).1.trans (hstep u hv).2.1
        · exact (ih (by omega) hlt).trans ((hstep m hv).1.trans (hstep m hv).2.1)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono a.1 b.1 (by simpa using a.2) (by simpa using b.2) hlt
      simp only [List.getElem_map] at hab; omega
    · have := hmono b.1 a.1 (by simpa using b.2) (by simpa using a.2) hgt
      simp only [List.getElem_map] at hab; omega

/-- Before step `i`, the `i`-th interval remains initialized at `i` (`r^j(i) = i` for `j ≤ i`). -/
theorem millerRightIdx_of_le (c d : ℚ) (pts : List (ℚ × ℚ)) {j i : ℕ} (h : j ≤ i) :
    millerRightIdx c d pts j i = i := by
  induction j with
  | zero => exact millerRightIdx_zero c d pts i
  | succ k ih =>
    rw [millerRightIdx_succ]
    rw [stairLookup_none_of_not_mem (fun p hp ↦ by
      have := (millerStair_fst_lt p hp).1; omega)]
    exact ih (by omega)

/-- At step `j ≥ i`, the right-endpoint index `r^j(i)` is at most `j`. -/
theorem millerRightIdx_le_of_le (c d : ℚ) (pts : List (ℚ × ℚ)) {j i : ℕ} (h : i ≤ j) :
    millerRightIdx c d pts j i ≤ j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; rw [millerRightIdx_zero]
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [millerRightIdx_of_le c d pts le_rfl]
    · rw [millerRightIdx_succ]
      cases hlu : stairLookup i (k + 1) (millerStair c d pts (k + 1)) with
      | none => exact (ih (by omega)).trans (Nat.le_succ k)
      | some r =>
        have hmem : r = k + 1 ∨ ∃ p ∈ millerStair c d pts (k + 1), p.2 = r := by
          have aux : ∀ tPrev L, stairLookup i tPrev L = some r →
              r = tPrev ∨ ∃ p ∈ L, p.2 = r := by
            intro tPrev L
            induction L generalizing tPrev with
            | nil => simp [stairLookup_nil]
            | cons p rest ihL =>
              rcases p with ⟨s, t⟩
              simp only [stairLookup_cons_eq]
              split_ifs with his
              · rintro ⟨rfl⟩; exact Or.inl rfl
              · intro hrec
                rcases ihL t hrec with heq_r | ⟨q, hq, hqr⟩
                · exact Or.inr ⟨(s, t), List.mem_cons_self, heq_r.symm⟩
                · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqr⟩
          exact aux (k + 1) (millerStair c d pts (k + 1)) hlu
        rcases hmem with rfl | ⟨p, hp, rfl⟩
        · exact le_rfl
        · exact (millerStair_fst_lt p hp).2.le

/-- Helper: right-endpoint update formula at step `j > 0` for an element of `millerStair`. -/
theorem millerRightIdx_of_mem_stair {c d : ℚ} {pts : List (ℚ × ℚ)} {j h : ℕ}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hj0 : 0 < j) (hj : j < pts.length) (hh : h < (millerStair c d pts j).length) :
    millerRightIdx c d pts j (millerStair c d pts j)[h].1 =
      if h = 0 then j else ((millerStair c d pts j).getD (h - 1) (0, 0)).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
  rw [millerRightIdx_succ]
  have hnd := millerStair_fst_nodup hc hsort hj
  have hlu : stairLookup (millerStair c d pts (k + 1))[h].1 (k + 1)
      (millerStair c d pts (k + 1)) =
      some (if h = 0 then k + 1 else ((millerStair c d pts (k + 1)).getD (h - 1) (0, 0)).2) :=
    (stairLookup_some_iff hnd).mpr ⟨h, hh, rfl, rfl⟩
  rw [hlu]

/-- Helper: if `i` is not among the `s`-indices of `millerStair c d pts j`, then
`r^j(i) = r^{j-1}(i)`. -/
theorem millerRightIdx_eq_pred_of_not_mem {c d : ℚ} {pts : List (ℚ × ℚ)} {j i : ℕ}
    (hj0 : 0 < j) (hnot : ∀ p ∈ millerStair c d pts j, p.1 ≠ i) :
    millerRightIdx c d pts j i = millerRightIdx c d pts (j - 1) i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
  rw [millerRightIdx_succ, stairLookup_none_of_not_mem hnot, Nat.succ_sub_one]

/-- For every `(s_h, t_h)` in the index stair at step `j > 0`, the right endpoint index before step
`j` was `r^{j-1}(s_h) = t_h`. -/
theorem millerRightIdx_pred_of_mem_stair {c d : ℚ} {pts : List (ℚ × ℚ)} {j h : ℕ}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hj0 : 0 < j) (hj : j < pts.length) (hh : h < (millerStair c d pts j).length) :
    millerRightIdx c d pts (j - 1) (millerStair c d pts j)[h].1 =
      (millerStair c d pts j)[h].2 := by
  obtain ⟨_, hpt, hstep, _⟩ := millerStair_spec hc hsort hj0 hj
  obtain ⟨hlo_s, hst, htj, hgt_j, hs_min, hs_gt, ht_max, ht_gt, hst_eq⟩ := hpt h hh
  rcases eq_or_lt_of_le hst with heq | hlt
  · have ht_end : (millerStair c d pts j)[h].2 = j - 1 := (hst_eq heq).2
    rw [heq, ht_end]
    exact millerRightIdx_of_le c d pts le_rfl
  · set s := (millerStair c d pts j)[h].1 with hs_def
    set t := (millerStair c d pts j)[h].2 with ht_def
    have ht0 : 0 < t := by omega
    have htj_lt : t < pts.length := by omega
    have hlo_t_le_s : millerStairStart c pts t ≤ s := by
      rw [millerStairStart_def]
      cases ht0t : millerT0 c pts t with
      | none => exact Nat.zero_le s
      | some u =>
        dsimp only
        obtain ⟨hut, hgu, _⟩ := (millerT0_some_iff c pts t u).mp ht0t
        by_contra hge
        have hle_su : (millerStair c d pts j)[h].1 ≤ u :=
          hs_def ▸ Nat.lt_succ_iff.mp (not_le.mp hge)
        exact absurd (ht_max u hle_su (by omega)) (not_le.mpr hgu)
    have hlo_le_lot : millerStairLo c d pts j h ≤ millerStairStart c pts t := by
      rw [millerStairLo_def]
      split_ifs with hh0
      · rw [millerStairStart_def]
        cases ht0j : millerT0 c pts j with
        | none => exact Nat.zero_le _
        | some u =>
          dsimp only
          have hgu := ((millerT0_some_iff c pts j u).mp ht0j).2.1
          have hus : u + 1 ≤ s := by
            have := hlo_s
            simp only [millerStairLo_def, hh0, ↓reduceIte, millerStairStart_def, ht0j] at this
            exact this
          have hgt : ptGamma c pts t < ptGamma c pts u := lt_of_le_of_lt hgt_j hgu
          exact stairStart_le_of_lt_gamma (by omega) hgt
      · have hhprev : h - 1 < (millerStair c d pts j).length := by omega
        rw [List.getD_eq_getElem _ _ hhprev]
        have hprev_lt : (millerStair c d pts j)[h - 1].2 < s := by
          have := hlo_s
          simp only [millerStairLo_def, hh0, ↓reduceIte] at this
          rw [List.getD_eq_getElem _ _ hhprev] at this
          omega
        have hgt : ptGamma c pts t < ptGamma c pts (millerStair c d pts j)[h - 1].2 := by
          have hstep' := (hstep (h - 1) (by omega)).2.2.2
          have heq' : h - 1 + 1 = h := by omega
          simpa only [heq', ← ht_def] using hstep'
        exact stairStart_le_of_lt_gamma (by omega) hgt
    have hst_ne : millerStair c d pts t ≠ [] := by
      rw [millerStair_def, ne_eq, millerStairAux_eq_nil_iff c d pts t _ _ le_rfl]
      omega
    have hst_pos : 0 < (millerStair c d pts t).length := List.length_pos_iff.mpr hst_ne
    have hs1_eq : (millerStair c d pts t)[0].1 = s := by
      have hspec_t := (millerStair_spec hc hsort ht0 htj_lt).2.1 0 hst_pos
      have hlo0 : millerStairLo c d pts t 0 = millerStairStart c pts t := by
        simp [millerStairLo_def]
      rw [hlo0] at hspec_t
      set s' := (millerStair c d pts t)[0].1
      rcases lt_trichotomy s' s with h1 | heq | h1
      · exact absurd (hspec_t.2.2.2.2.2.1 s h1 hlt)
          (not_lt.mpr (hs_min s' (hlo_le_lot.trans hspec_t.1) (by omega)))
      · exact heq
      · exact absurd (hs_gt s' h1 (by omega))
          (not_lt.mpr (hspec_t.2.2.2.2.1 s hlo_t_le_s hlt))
    have hrt : millerRightIdx c d pts t s = t := by
      rw [← hs1_eq]
      simpa using millerRightIdx_of_mem_stair hc hsort ht0 htj_lt hst_pos
    suffices hinv : ∀ m, t ≤ m → m ≤ j - 1 → millerRightIdx c d pts m s = t from
      hinv (j - 1) htj le_rfl
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ y ih =>
      rcases eq_or_lt_of_le hm1 with heq' | hlt'
      · rw [← heq']; exact hrt
      · have hy_gt : ptGamma c pts (y + 1) < ptGamma c pts t :=
          ht_gt (y + 1) (by omega) (by omega)
        have hlo_y : t + 1 ≤ millerStairStart c pts (y + 1) :=
          stairStart_le_of_lt_gamma (by omega) hy_gt
        have hnot : ∀ p ∈ millerStair c d pts (y + 1), p.1 ≠ s := by
          intro p hp
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
          have hspec_y := (millerStair_spec hc hsort (Nat.zero_lt_succ y) (by omega)).2.1
          have hge : millerStairStart c pts (y + 1) ≤ (millerStair c d pts (y + 1))[k].1 := by
            clear hp
            induction k with
            | zero =>
              have := (hspec_y 0 hk).1
              simpa [millerStairLo_def] using this
            | succ k' ihk =>
              have hk' : k' < (millerStair c d pts (y + 1)).length := Nat.lt_of_succ_lt hk
              have h1 : millerStairStart c pts (y + 1) ≤ (millerStair c d pts (y + 1))[k'].1 :=
                ihk hk'
              have h2 : (millerStair c d pts (y + 1))[k'].1 ≤
                  (millerStair c d pts (y + 1))[k'].2 := (hspec_y k' hk').2.1
              have h3 : millerStairLo c d pts (y + 1) (k' + 1) ≤
                  (millerStair c d pts (y + 1))[k' + 1].1 := (hspec_y (k' + 1) hk).1
              have hh0 : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
              have hlo_eq : millerStairLo c d pts (y + 1) (k' + 1) =
                  (millerStair c d pts (y + 1))[k'].2 + 1 := by
                simp only [millerStairLo_def, hh0, ↓reduceIte, Nat.add_sub_cancel]
                rw [List.getD_eq_getElem _ _ hk']
              rw [hlo_eq] at h3
              omega
          omega
        rw [millerRightIdx_eq_pred_of_not_mem (Nat.zero_lt_succ y) hnot, Nat.succ_sub_one]
        exact ih (by omega) (by omega)

/-- The right-endpoint value `γ(r^j(i))` is nondecreasing in the step `j`. -/
theorem millerGamma_rightIdx_mono {c d : ℚ} {pts : List (ℚ × ℚ)}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (hj₂ : j₂ < pts.length) (i : ℕ) :
    ptGamma c pts (millerRightIdx c d pts j₁ i) ≤
      ptGamma c pts (millerRightIdx c d pts j₂ i) := by
  induction j₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine (ih (by omega)).trans ?_
    by_cases hmem : ∃ h, ∃ hh : h < (millerStair c d pts (k + 1)).length,
        (millerStair c d pts (k + 1))[h].1 = i
    · obtain ⟨h, hh, rfl⟩ := hmem
      have hpred := millerRightIdx_pred_of_mem_stair hc hsort (Nat.zero_lt_succ k) hj₂ hh
      rw [Nat.succ_sub_one] at hpred
      rw [hpred, millerRightIdx_of_mem_stair hc hsort (Nat.zero_lt_succ k) hj₂ hh]
      obtain ⟨_, hpt, hstep, _⟩ := millerStair_spec hc hsort (Nat.zero_lt_succ k) hj₂
      split_ifs with hh0
      · exact (hpt h hh).2.2.2.1
      · have hprev : h - 1 < (millerStair c d pts (k + 1)).length :=
          Nat.lt_of_le_of_lt (Nat.sub_le h 1) hh
        rw [List.getD_eq_getElem _ _ hprev]
        have heq : h - 1 + 1 = h := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hh0)
        have hlt := (hstep (h - 1) (heq.symm ▸ hh)).2.2.2
        simpa only [heq] using hlt.le
    · push Not at hmem
      have hnot : ∀ p ∈ millerStair c d pts (k + 1), p.1 ≠ i := by
        intro p hp
        obtain ⟨h, hh, rfl⟩ := List.getElem_of_mem hp
        exact hmem h hh
      rw [millerRightIdx_eq_pred_of_not_mem (Nat.zero_lt_succ k) hnot, Nat.succ_sub_one]

/-- Every interval `U_i^j` produced during the construction is nonempty (`U.1 ≤ U.2`). -/
theorem millerPairInterval_le {c d : ℚ} {pts : List (ℚ × ℚ)}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    {j : ℕ} (hj : j < pts.length) (i : ℕ) :
    (millerPairInterval c d (pts.getD i (0, 0))
        (pts.getD (millerRightIdx c d pts j i) (0, 0))).1 ≤
      (millerPairInterval c d (pts.getD i (0, 0))
        (pts.getD (millerRightIdx c d pts j i) (0, 0))).2 := by
  simp only [millerPairInterval_eq]
  have hmono := millerGamma_rightIdx_mono hc hsort (Nat.zero_le j) hj i
  simp only [millerRightIdx_zero, ptGamma_eq] at hmono
  have hdiff := millerGamma_sub_millerDelta c d (pts.getD i (0, 0))
  linarith

/-- Terminal expansion stability: any interval undergoing a terminal expansion (`h ≥ 1`) at
step `j` remains unchanged at all subsequent steps `m ≥ j`. -/
theorem millerRightIdx_terminal {c d : ℚ} {pts : List (ℚ × ℚ)} {j m h : ℕ}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hj0 : 0 < j) (hjm : j ≤ m) (hm : m < pts.length)
    (hh1 : 1 ≤ h) (hh : h < (millerStair c d pts j).length) :
    millerRightIdx c d pts m (millerStair c d pts j)[h].1 =
      millerRightIdx c d pts j (millerStair c d pts j)[h].1 := by
  set s := (millerStair c d pts j)[h].1
  have hterm : millerRightIdx c d pts j s = (millerStair c d pts j)[h - 1].2 := by
    rw [millerRightIdx_of_mem_stair hc hsort hj0 (by omega) hh,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega),
      List.getD_eq_getElem _ _ (by omega)]
  have hlt_prev : (millerStair c d pts j)[h - 1].2 < s := by
    have hstep := (millerStair_spec hc hsort hj0 (by omega)).2.2.1 (h - 1) (by omega)
    have heq : h - 1 + 1 = h := by omega
    simpa only [heq] using hstep.2.1
  induction m, hjm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hih : millerRightIdx c d pts k s = millerRightIdx c d pts j s :=
      ih (by omega) hterm hlt_prev
    have hnot : ∀ p ∈ millerStair c d pts (k + 1), p.1 ≠ s := by
      intro p hp heq
      obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hp
      have hpred := millerRightIdx_pred_of_mem_stair hc hsort (Nat.succ_pos k) hm hx
      rw [Nat.succ_sub_one] at hpred
      have h1 : (millerStair c d pts (k + 1))[x].2 = (millerStair c d pts j)[h - 1].2 := by
        rw [← hpred, heq, hih, hterm]
      have h2 : (millerStair c d pts (k + 1))[x].1 ≤ (millerStair c d pts (k + 1))[x].2 :=
        ((millerStair_spec hc hsort (Nat.succ_pos k) hm).2.1 x hx).2.1
      omega
    rw [millerRightIdx_eq_pred_of_not_mem (Nat.succ_pos k) hnot, Nat.succ_sub_one]
    exact hih

end Papers.arxiv_2407_14445
