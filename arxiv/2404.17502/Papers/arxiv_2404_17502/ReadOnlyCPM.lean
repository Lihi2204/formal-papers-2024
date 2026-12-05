module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17502.ReadOnlyCPMBase
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7: Deterministic Constant-Space Online CPM in the Read-Only Setting

Formalization of **Theorem 7.1** (`\label{thm:readonly}`, `main.tex` lines 645–713) of Bathie,
Charalampopoulos, and Starikovskaya (`arXiv:2404.17502`, CPM 2024), built atop the duality,
4-piece partition, Case I, and Case II lemmas in `ReadOnlyCPMBase`.

## Main definitions

* `PiecePrecomp`, `WindowState`, `totalStateWords`: explicit `O(1)`-word (`≤ 1020`) pattern
  preprocessing data and per-window state.
* `cyclicIntervalsMod`: splits a cyclic interval mod `ρ` into at most `2` linear intervals.
* `checkWindowPos`: deterministic constant-space read-only online decision procedure for a
  `(2m - 1)`-window.

## Main results

* `thm_readonly_cpm`: **Theorem 7.1** (`\label{thm:readonly}`, `main.tex` lines 648–712),
  unconditional soundness, completeness, and explicit `O(1)` space (`≤ 1020` words) and
  per-letter check bounds.
-/

public section

namespace Papers.arxiv_2404_17502

universe u

section Theorem71

variable {α : Type u}

private lemma mod_eq_of_add_left_mod_eq {a b c ρ : ℕ} (hρ : 0 < ρ)
    (h : (a + b) % ρ = (a + c) % ρ) : b % ρ = c % ρ := by
  have h1 : ((ρ - a % ρ) + (a + b)) % ρ = ((ρ - a % ρ) + (a + c)) % ρ := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  have ha : a % ρ < ρ := Nat.mod_lt a hρ
  have hcancel : ∀ x, ((ρ - a % ρ) + (a + x)) % ρ = x % ρ := by
    intro x
    have hsplit : (ρ - a % ρ) + (a + x) = ((ρ - a % ρ) + a) + x := by omega
    rw [hsplit, Nat.add_mod]
    have h0 : ((ρ - a % ρ) + a) % ρ = 0 := by
      have hdm := Nat.div_add_mod a ρ
      have heq : (ρ - a % ρ) + a = (a / ρ + 1) * ρ := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / ρ) ρ]; omega
      rw [heq, Nat.mul_mod_left]
    rw [h0, Nat.zero_add, Nat.mod_mod]
  rwa [hcancel b, hcancel c] at h1

private lemma mod_eq_of_add_right_mod_eq {a b c ρ : ℕ} (hρ : 0 < ρ)
    (h : (b + a) % ρ = (c + a) % ρ) : b % ρ = c % ρ :=
  mod_eq_of_add_left_mod_eq hρ (by rwa [Nat.add_comm a b, Nat.add_comm a c])

/-- Precomputed constant-size (`O(1)`) per-piece data for `P` (`main.tex` lines 654–657, 709):
stores for each of the `4` pieces `P_i`:
1. whether `minPeriod P_i > |P_i| / 4` (Case I) or `≤ |P_i| / 4` (Case II),
2. for Case I: the list of at most `56` starting positions of `P_i` in `P ++ P`,
3. for Case II: the list of at most `29` maximal `ρ`-AP endpoint pairs `(l, r)` of `P_i` in
   `P ++ P`, plus the `O(1)` valid residue intervals `[lo, hi]` mod `ρ` (at most `58` intervals,
   at most `2` per maximal `ρ`-AP). -/
structure PiecePrecomp where
  /-- Period `ρ = minPeriod P_i`. -/
  rho : ℕ
  /-- `true` in Case I (`ρ > |P_i| / 4`), `false` in Case II (`ρ ≤ |P_i| / 4`). -/
  isCaseI : Bool
  /-- Case I occurrences of `P_i` in `P ++ P` (`length ≤ 56`). -/
  caseIOccs : List ℕ
  /-- Case II maximal `ρ`-AP endpoint pairs `(l, r)` in `P ++ P` (`length ≤ 29`). -/
  caseIIEndpoints : List (ℕ × ℕ)
  /-- Case II(b) valid residue intervals `[lo, hi]` mod `ρ` (`length ≤ 58`). -/
  caseIIbIntervals : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Constant-size (`O(1)`) state maintained across a `(2m - 1)`-window for **Theorem 7.1**:
at most `56` Case-I occurrences and `29` Case-II maximal `ρ`-AP endpoint pairs per piece `P_i`
(`4` pieces total). -/
structure WindowState where
  /-- For each `i : Fin 4`, the Case-I occurrences of `P_i` in the window (`length ≤ 56`). -/
  winCaseIOccs : Fin 4 → List ℕ
  /-- For each `i : Fin 4`, the Case-II maximal `ρ`-AP endpoints `(l, r)` in the window
  (`length ≤ 29`). -/
  winCaseIIEndpoints : Fin 4 → List (ℕ × ℕ)

/-- Explicit `O(1)` word-size count of `PiecePrecomp` and `WindowState` (completely independent
of `|P|` and `|T|`). -/
@[expose] def totalStateWords (pre : Fin 4 → PiecePrecomp) (st : WindowState) : ℕ :=
  (Finset.univ.sum fun i : Fin 4 =>
    (pre i).caseIOccs.length + 2 * (pre i).caseIIEndpoints.length +
    2 * (pre i).caseIIbIntervals.length +
    (st.winCaseIOccs i).length + 2 * (st.winCaseIIEndpoints i).length)

/-- Explicit constant-space decision check for a single window `W` (`|W| ≤ 2m - 1`, `m = |P| ≥ 4`)
at ending position `j` (`m ≤ j ≤ |W|`): tests whether `W[j - m .. j)` is a rotation of `P` using
ONLY:
* Case I: `≤ 56 * 56` anchor pairs `(ℓ, p)` verified via `lcsufTwo` and `lcpTwo`;
* Case II(a): `≤ 29 * 29` first-endpoint pairs `(l, lP)` and `≤ 29 * 29` last-endpoint pairs
  `(r, rP)` verified via `lcsufTwo` and `lcpTwo`;
* Case II(b): `O(1)` membership test of `off mod ρ` in the precomputed valid residue intervals. -/
@[expose] def checkWindowPos [DecidableEq α] (P W : List α) (pre : Fin 4 → PiecePrecomp)
    (st : WindowState) (j : ℕ) : Bool :=
  let m := P.length
  let φ := anchorLimit m
  (List.finRange 4).any fun i =>
    let Q := patternPiece P i
    let pr := pre i
    if pr.isCaseI then
      (st.winCaseIOccs i).any fun ℓ =>
        decide (j - m ≤ ℓ ∧ ℓ - (j - m) ≤ φ ∧ ℓ + Q.length ≤ j) &&
        pr.caseIOccs.any fun p =>
          decide (ℓ - (j - m) ≤ p ∧ p - (ℓ - (j - m)) < m ∧
            ℓ - (j - m) ≤ min φ (lcsufTwo W (P ++ P) ℓ p) ∧
            j - (ℓ + Q.length) ≤ lcpTwo W (P ++ P) (ℓ + Q.length) (p + Q.length))
    else
      (st.winCaseIIEndpoints i).any fun epT =>
        let l := epT.1
        let r := epT.2
        (decide (j - m ≤ l ∧ l + Q.length ≤ j) &&
          pr.caseIIEndpoints.any fun epP =>
            let pL := epP.1
            decide (l - (j - m) ≤ pL ∧ pL - (l - (j - m)) < m ∧
              l - (j - m) ≤ lcsufTwo W (P ++ P) l pL ∧
              j - (l + Q.length) ≤ lcpTwo W (P ++ P) (l + Q.length) (pL + Q.length))) ||
        (decide (j - m ≤ r ∧ r + Q.length ≤ j) &&
          pr.caseIIEndpoints.any fun epP =>
            let pR := epP.2
            decide (r - (j - m) ≤ pR ∧ pR - (r - (j - m)) < m ∧
              r - (j - m) ≤ lcsufTwo W (P ++ P) r pR ∧
              j - (r + Q.length) ≤ lcpTwo W (P ++ P) (r + Q.length) (pR + Q.length))) ||
        (decide (l ≤ j - Q.length ∧ j - m ≤ r ∧
            (if 0 < pr.rho then
              let ℓ0 := if j - m ≤ l then l else l + ((j - m - l + pr.rho - 1) / pr.rho) * pr.rho
              ℓ0 ≤ r ∧ ℓ0 + Q.length ≤ j ∧
              (j - m + pr.rho ≤ j → j - (j - m + pr.rho) ≤ lce W (j - m) (j - m + pr.rho)) ∧
              pr.caseIIbIntervals.any fun iv =>
                let off := (pr.rho - (ℓ0 - (j - m)) % pr.rho) % pr.rho
                decide (iv.1 ≤ off ∧ off ≤ iv.2)
            else false)))

/-- Helper: cyclic interval `[start, start + len)` mod `ρ` splits into at most `2` linear
intervals in `[0, ρ)`. -/
@[expose] def cyclicIntervalsMod (ρ start len : ℕ) : List (ℕ × ℕ) :=
  if ρ = 0 ∨ len = 0 then []
  else if ρ ≤ len then [(0, ρ - 1)]
  else
    let s := start % ρ
    if s + len ≤ ρ then [(s, s + len - 1)]
    else [(s, ρ - 1), (0, s + len - ρ - 1)]

private theorem mem_cyclicIntervalsMod_iff {ρ start len off : ℕ} (hρ : 0 < ρ) (hoff : off < ρ) :
    (∃ iv ∈ cyclicIntervalsMod ρ start len, iv.1 ≤ off ∧ off ≤ iv.2) ↔
      ∃ t < len, (start + t) % ρ = off := by
  dsimp only [cyclicIntervalsMod]
  by_cases h0 : ρ = 0 ∨ len = 0
  · rw [ite_eq_left h0]
    have hl0 : len = 0 := by rcases h0 with h | h <;> omega
    simp [hl0]
  · rw [ite_eq_right h0]
    have hlen : 0 < len := by omega
    by_cases hfull : ρ ≤ len
    · rw [ite_eq_left hfull]
      simp only [List.mem_singleton, exists_eq_left, Nat.zero_le, true_and]
      constructor
      · intro _
        let t := (off + ρ - start % ρ) % ρ
        have ht_lt : t < ρ := Nat.mod_lt _ hρ
        refine ⟨t, by omega, ?_⟩
        have hml := Nat.mod_lt start hρ
        calc (start + t) % ρ
            = (start % ρ + t % ρ) % ρ := Nat.add_mod _ _ _
          _ = (start % ρ + (off + ρ - start % ρ) % ρ) % ρ := by rw [Nat.mod_mod]
          _ = (start % ρ + (off + ρ - start % ρ)) % ρ := by
              rw [Nat.add_mod (start % ρ) (off + ρ - start % ρ), Nat.mod_mod]
          _ = (off + ρ) % ρ := by congr 1; omega
          _ = off % ρ := Nat.add_mod_right off ρ
          _ = off := Nat.mod_eq_of_lt hoff
      · intro _; omega
    · rw [ite_eq_right hfull]
      set s := start % ρ
      have hs_lt : s < ρ := Nat.mod_lt start hρ
      by_cases hnowrap : s + len ≤ ρ
      · rw [ite_eq_left hnowrap]
        simp only [List.mem_singleton, exists_eq_left]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨off - s, by omega, ?_⟩
          have hsub_lt : off - s < ρ := by omega
          calc (start + (off - s)) % ρ = (s + (off - s) % ρ) % ρ := Nat.add_mod _ _ _
            _ = (s + (off - s)) % ρ := by rw [Nat.mod_eq_of_lt hsub_lt]
            _ = off % ρ := by congr 1; omega
            _ = off := Nat.mod_eq_of_lt hoff
        · rintro ⟨t, ht, heq⟩
          have hst_lt : s + t < ρ := by omega
          have ht_lt : t < ρ := by omega
          have hst : (start + t) % ρ = s + t := by
            rw [Nat.add_mod, show start % ρ = s from rfl, Nat.mod_eq_of_lt ht_lt,
              Nat.mod_eq_of_lt hst_lt]
          omega
      · rw [ite_eq_right hnowrap]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
          · refine ⟨off - s, by omega, ?_⟩
            have hsub_lt : off - s < ρ := by omega
            calc (start + (off - s)) % ρ = (s + (off - s) % ρ) % ρ := Nat.add_mod _ _ _
              _ = (s + (off - s)) % ρ := by rw [Nat.mod_eq_of_lt hsub_lt]
              _ = off % ρ := by congr 1; omega
              _ = off := Nat.mod_eq_of_lt hoff
          · refine ⟨ρ - s + off, by omega, ?_⟩
            have hsub_lt : ρ - s + off < ρ := by omega
            calc (start + (ρ - s + off)) % ρ
                = (s + (ρ - s + off) % ρ) % ρ := Nat.add_mod _ _ _
              _ = (s + (ρ - s + off)) % ρ := by rw [Nat.mod_eq_of_lt hsub_lt]
              _ = (ρ + off) % ρ := by congr 1; omega
              _ = off % ρ := Nat.add_mod_left ρ off
              _ = off := Nat.mod_eq_of_lt hoff
        · rintro ⟨t, ht, heq⟩
          have ht_lt : t < ρ := by omega
          by_cases hst : s + t < ρ
          · left
            have hval : (start + t) % ρ = s + t := by
              rw [Nat.add_mod, show start % ρ = s from rfl, Nat.mod_eq_of_lt ht_lt,
                Nat.mod_eq_of_lt hst]
            omega
          · right
            have hval : (start + t) % ρ = s + t - ρ := by
              have h1 : (start + t) % ρ = (s + t) % ρ := by
                rw [Nat.add_mod, show start % ρ = s from rfl, Nat.mod_eq_of_lt ht_lt,
                  show (s + t) % ρ = (s + t) % ρ from rfl]
              have h2 : s + t = ρ + (s + t - ρ) := by omega
              have hmod : (s + t) % ρ = (s + t - ρ) % ρ := by
                rw [← Nat.add_mod_left ρ (s + t - ρ), ← h2]
              rw [h1, hmod, Nat.mod_eq_of_lt (by omega)]
            omega

/-- **Theorem 7.1 (`\label{thm:readonly}`, `main.tex` lines 648–712, unconditional soundness,
completeness, and `O(1)` space / `O(1)` per-letter check complexity)**:
for any pattern `P` (`|P| = m ≥ 4`) and any `(2m - 1)`-window `W` (`|W| ≤ 2m - 1`), there exist
constant-size precomputed pattern data `pre : Fin 4 → PiecePrecomp` and window state
`st : WindowState` such that:
1. **Constant extra space (`O(1)`)**: `totalStateWords pre st ≤ 1020` (uniformly bounded
   independent of `|P|` and `|W|`), with each piece storing `≤ 56` Case-I occurrences, `≤ 29`
   Case-II maximal `ρ`-AP endpoints, and `≤ 58` Subcase-II(b) residue intervals;
2. **Exactness**: for every ending position `j` with `m ≤ j ≤ |W|`,
   `checkWindowPos P W pre st j = true ↔ IsRotationOcc P W (j - m)`.
Combined with `readonly_window_unique_cover` (covering any text `T` of length `n` by overlapping
`(2m - 1)`-windows), this yields a deterministic `O(1)`-space online CPM algorithm checking
`O(1)` candidate pairs per position. -/
theorem thm_readonly_cpm [DecidableEq α] (P W : List α) (hm : 4 ≤ P.length)
    (hW : W.length ≤ 2 * P.length - 1) :
    ∃ (pre : Fin 4 → PiecePrecomp) (st : WindowState),
      totalStateWords pre st ≤ 1020 ∧
      (∀ i : Fin 4, (pre i).caseIOccs.length ≤ 56 ∧
        (pre i).caseIIEndpoints.length ≤ 29 ∧
        (pre i).caseIIbIntervals.length ≤ 58 ∧
        (st.winCaseIOccs i).length ≤ 56 ∧
        (st.winCaseIIEndpoints i).length ≤ 29) ∧
      (∀ j, P.length ≤ j → j ≤ W.length →
        (checkWindowPos P W pre st j = true ↔ IsRotationOcc P W (j - P.length))) := by
  classical
  set m := P.length
  set PP := P ++ P
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hPPlen : PP.length = 2 * m := by rw [List.length_append]; omega
  -- Helper constructing the list of maximal ρ-AP endpoint pairs (l, r) for Q in any string U!
  have hex_maxAPs : ∀ (i : Fin 4) (U : List α), U.length ≤ 2 * m →
      4 * minPeriod (patternPiece P i) ≤ (patternPiece P i).length →
      ∃ eps : List (ℕ × ℕ), eps.length ≤ 29 ∧
        (∀ ep ∈ eps, IsMaximalRhoAP (patternPiece P i) U (minPeriod (patternPiece P i)) ep.1 ep.2) ∧
        (∀ l r, IsMaximalRhoAP (patternPiece P i) U (minPeriod (patternPiece P i)) l r →
          (l, r) ∈ eps) := by
    intro i U hU hcaseII
    set Q := patternPiece P i
    set ρ := minPeriod Q
    have hQne : Q ≠ [] := patternPiece_ne_nil hm i
    set Lset := (Finset.range (U.length + 1)).filter fun l =>
      ∃ r ≤ U.length, IsMaximalRhoAP Q U ρ l r
    have hcard : Lset.card ≤ 29 :=
      caseII_maximalRhoAPs_card_le hm hU i hcaseII Lset (fun l hl => (Finset.mem_filter.mp hl).2)
    have hr_unique : ∀ l r₁ r₂,
        IsMaximalRhoAP Q U ρ l r₁ → IsMaximalRhoAP Q U ρ l r₂ → r₁ = r₂ := by
      intro l r₁ r₂ h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨k1, hk1⟩ := h1.2.2.1; obtain ⟨k2, hk2⟩ := h2.2.2.1
        have hk1' : r₁ - l = k1 * ρ := by rw [Nat.mul_comm] at hk1; exact hk1
        have hk2' : r₂ - l = k2 * ρ := by rw [Nat.mul_comm] at hk2; exact hk2
        have hlr1 : l ≤ r₁ := h1.2.1; have hlr2 : l ≤ r₂ := h2.2.1
        have hk_lt : k1 < k2 := Nat.lt_of_mul_lt_mul_right (show k1 * ρ < k2 * ρ by omega)
        have hnext : OccursAt Q U (r₁ + ρ) := by
          have : r₁ + ρ = l + (k1 + 1) * ρ := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [this]
          exact h2.2.2.2.1 _
            (by have := Nat.mul_le_mul_right ρ (show k1 + 1 ≤ k2 by omega); omega)
            (Nat.le_add_right _ _)
            ⟨k1 + 1, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
        exact h1.2.2.2.2.2 hnext
      · obtain ⟨k1, hk1⟩ := h1.2.2.1; obtain ⟨k2, hk2⟩ := h2.2.2.1
        have hk1' : r₁ - l = k1 * ρ := by rw [Nat.mul_comm] at hk1; exact hk1
        have hk2' : r₂ - l = k2 * ρ := by rw [Nat.mul_comm] at hk2; exact hk2
        have hlr1 : l ≤ r₁ := h1.2.1; have hlr2 : l ≤ r₂ := h2.2.1
        have hk_lt : k2 < k1 := Nat.lt_of_mul_lt_mul_right (show k2 * ρ < k1 * ρ by omega)
        have hnext : OccursAt Q U (r₂ + ρ) := by
          have : r₂ + ρ = l + (k2 + 1) * ρ := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [this]
          exact h1.2.2.2.1 _
            (by have := Nat.mul_le_mul_right ρ (show k2 + 1 ≤ k1 by omega); omega)
            (Nat.le_add_right _ _)
            ⟨k2 + 1, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
        exact h2.2.2.2.2.2 hnext
    let getR : ℕ → ℕ := fun l =>
      if h : ∃ r ≤ U.length, IsMaximalRhoAP Q U ρ l r then h.choose else l
    let eps := Lset.toList.map fun l => (l, getR l)
    refine ⟨eps, by simp only [eps, List.length_map, Finset.length_toList]; exact hcard, ?_, ?_⟩
    · intro ep hep
      rw [List.mem_map] at hep
      obtain ⟨l, hl, rfl⟩ := hep
      have hl' := Finset.mem_filter.mp (Finset.mem_toList.mp hl)
      dsimp only [getR]
      rw [dite_eq_left hl'.2]
      exact hl'.2.choose_spec.2
    · intro l r hAP
      have hrocc := hAP.2.2.2.1 r le_rfl hAP.2.1 hAP.2.2.1
      have hl_mem : l ∈ Lset := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hrocc.1; have := hAP.2.1; omega), r,
          by have := hrocc.1; omega, hAP⟩
      have hget : getR l = r := by
        dsimp only [getR]
        have hex : ∃ r' ≤ U.length, IsMaximalRhoAP Q U ρ l r' :=
          ⟨r, by have := hrocc.1; omega, hAP⟩
        rw [dite_eq_left hex]
        exact hr_unique l hex.choose r hex.choose_spec.2 hAP
      rw [List.mem_map]
      exact ⟨l, Finset.mem_toList.mpr hl_mem, by rw [hget]⟩
  -- Helper constructing the ≤ 58 Subcase II(b) valid residue intervals for a Case-II piece P_i!
  have hex_IIb : ∀ (i : Fin 4),
      4 * minPeriod (patternPiece P i) ≤ (patternPiece P i).length →
      ∃ ivs : List (ℕ × ℕ), ivs.length ≤ 58 ∧
        ∀ off < minPeriod (patternPiece P i),
          (∃ iv ∈ ivs, iv.1 ≤ off ∧ off ≤ iv.2) ↔
            ∃ Δ < m, slice PP Δ (Δ + m) =
              periodicWord (slice (patternPiece P i) 0 (minPeriod (patternPiece P i)))
                (by rw [slice_length _ (minPeriod_le_length _)]
                    have := minPeriod_pos (patternPiece_ne_nil hm i); omega)
                off m := by
    intro i hcaseII
    set Q := patternPiece P i
    set ρ := minPeriod Q
    have hQne : Q ≠ [] := patternPiece_ne_nil hm i
    have hQhi : Q.length ≤ (m + 3) / 4 := (patternPiece_length_bounds P i).2
    have hρ_pos : 0 < ρ := minPeriod_pos hQne
    have hρ_le : ρ ≤ Q.length := minPeriod_le_length Q
    set Qi := slice Q 0 ρ
    have hQi_len : Qi.length = ρ := by rw [slice_length Q hρ_le]; omega
    have hQi_pos : 0 < Qi.length := by omega
    obtain ⟨epsP, heps_len, heps_ok, heps_cov⟩ := hex_maxAPs i PP (by omega) hcaseII
    let extOfAP : ℕ × ℕ → List (ℕ × ℕ) := fun ep =>
      let l := ep.1
      let r := ep.2
      let extL := lceRev PP l (l + ρ)
      let L := l - extL
      let extR := lce PP (r + Q.length - ρ) (r + Q.length)
      let R := r + Q.length + extR
      if L + m ≤ R ∧ L < m then
        let hi := min (m - 1) (R - m)
        let len := hi - L + 1
        let startOff := (ρ - (l - L) % ρ) % ρ
        cyclicIntervalsMod ρ startOff len
      else []
    let ivs := (epsP.map extOfAP).flatten
    have hivs_len : ivs.length ≤ 58 := by
      have h2 : ∀ ep ∈ epsP, (extOfAP ep).length ≤ 2 := by
        intro ep _
        dsimp only [extOfAP, cyclicIntervalsMod]
        split_ifs <;> simp
      have hsum : ∀ (xs : List (ℕ × ℕ)), (∀ ep ∈ xs, (extOfAP ep).length ≤ 2) →
          (xs.map extOfAP).flatten.length ≤ 2 * xs.length := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hall
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
          have hhd := hall hd List.mem_cons_self
          have htl := ih (fun e he => hall e (List.mem_cons_of_mem hd he))
          omega
      have := hsum epsP h2
      dsimp only [ivs]
      omega
    refine ⟨ivs, hivs_len, fun off hoff => ?_⟩
    have hAP_ext_per : ∀ l r, IsMaximalRhoAP Q PP ρ l r →
        let extL := lceRev PP l (l + ρ)
        let L := l - extL
        let extR := lce PP (r + Q.length - ρ) (r + Q.length)
        let R := r + Q.length + extR
        L ≤ l ∧ r + Q.length ≤ R ∧ R ≤ PP.length ∧
        IsPeriod (slice PP L R) ρ ∧
        (∀ Δ, L ≤ Δ → Δ + m ≤ R →
          slice PP Δ (Δ + m) = periodicWord Qi hQi_pos ((ρ - (l - L) % ρ + (Δ - L)) % ρ) m) := by
      intro l r hAP extL L extR R
      have hl_occ : OccursAt Q PP l := hAP.2.2.2.1 l hAP.2.1 le_rfl ⟨0, by simp⟩
      have hr_occ : OccursAt Q PP r := hAP.2.2.2.1 r le_rfl hAP.2.1 hAP.2.2.1
      have hextL_le : extL ≤ l :=
        ((le_lceRev_iff (S := PP) (by have := hl_occ.1; omega)
          (by have := hl_occ.1; omega)).mp (le_rfl : extL ≤ extL)).1
      have hextR_le : r + Q.length + extR ≤ PP.length :=
        ((le_lce_iff (S := PP) (by have := hr_occ.1; omega) hr_occ.1).mp
          (le_rfl : extR ≤ extR)).2.1
      have hperL : IsPeriod (slice PP L (l + ρ)) ρ := by
        have hsl := ((le_lceRev_iff (S := PP) (by have := hl_occ.1; omega)
          (by have := hl_occ.1; omega)).mp (le_rfl : extL ≤ extL)).2.2
        refine ⟨hρ_pos, fun k hk => ?_⟩
        rw [slice_length PP (by have := hl_occ.1; omega)] at hk
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
        have hget := congrArg (fun u => u[k]?) hsl
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hget
        have e1 : l + ρ - extL + k = L + (k + ρ) := by omega
        rwa [e1] at hget
      have hperR : IsPeriod (slice PP (r + Q.length - ρ) R) ρ := by
        have hsl := ((le_lce_iff (S := PP) (by have := hr_occ.1; omega) hr_occ.1).mp
          (le_rfl : extR ≤ extR)).2.2
        refine ⟨hρ_pos, fun k hk => ?_⟩
        rw [slice_length PP hextR_le] at hk
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
        have hget := congrArg (fun u => u[k]?) hsl
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)] at hget
        have e1 : r + Q.length - ρ + (k + ρ) = r + Q.length + k := by omega
        rw [e1]
        exact hget
      have hperM : IsPeriod (slice PP l (r + Q.length)) ρ := isPeriod_of_isMaximalRhoAP hQne hAP
      have hperLM : IsPeriod (slice PP L (r + Q.length)) ρ := by
        have h := isPeriod_overlap_same (S := PP) (by have := hl_occ.1; omega) hr_occ.1 hperL hperM
          (by have := hAP.2.1; omega)
        rwa [min_eq_left (by omega), max_eq_right (by have := hAP.2.1; omega)] at h
      have hperAll : IsPeriod (slice PP L R) ρ := by
        have h := isPeriod_overlap_same (S := PP) hr_occ.1 hextR_le hperLM hperR
          (by have := hAP.2.1; omega)
        rwa [min_eq_left (by have := hAP.2.1; omega), max_eq_right (by omega)] at h
      refine ⟨by omega, by omega, hextR_le, hperAll, fun Δ hLΔ hΔR => ?_⟩
      apply List.ext_getElem?
      intro k
      rw [slice_getElem?, periodicWord_getElem?]
      by_cases hk : k < m
      · rw [ite_eq_left (by omega), ite_eq_left hk]
        set r0 := ((ρ - (l - L) % ρ + (Δ - L)) % ρ + k) % Qi.length
        have hr0_lt : r0 < ρ := by rw [← hQi_len]; exact Nat.mod_lt _ hQi_pos
        have hQi_get : Qi[r0]? = Q[r0]? := by
          dsimp only [Qi]; rw [slice_getElem?, ite_eq_left (by omega), Nat.zero_add]
        have hQ_get : Q[r0]? = PP[l + r0]? := by
          have hget := congrArg (fun u => u[r0]?) hl_occ.2
          rw [slice_getElem?, ite_eq_left (by omega)] at hget; exact hget.symm
        rw [hQi_get, hQ_get]
        have hmod : (Δ - L + k) % ρ = (l - L + r0) % ρ := by
          have hml := Nat.mod_lt (l - L) hρ_pos
          have hr0_eq : r0 = ((ρ - (l - L) % ρ) + (Δ - L + k)) % ρ := by
            dsimp only [r0]
            rw [hQi_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          symm
          calc (l - L + r0) % ρ
              = ((l - L) % ρ + r0 % ρ) % ρ := Nat.add_mod _ _ _
            _ = ((l - L) % ρ + ((ρ - (l - L) % ρ) + (Δ - L + k)) % ρ) % ρ := by
                rw [hr0_eq, Nat.mod_mod]
            _ = ((l - L) % ρ + ((ρ - (l - L) % ρ) + (Δ - L + k))) % ρ := by
                rw [Nat.add_mod ((l - L) % ρ) ((ρ - (l - L) % ρ) + (Δ - L + k)), Nat.mod_mod]
            _ = (ρ + (Δ - L + k)) % ρ := by congr 1; omega
            _ = (Δ - L + k) % ρ := Nat.add_mod_left ρ _
        have hstep := isPeriod_mod_eq hperAll (i := Δ - L + k) (j := l - L + r0)
          (by rw [slice_length PP hextR_le]; omega)
          (by rw [slice_length PP hextR_le]; have := hAP.2.1; omega) hmod
        rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
          ite_eq_left (by have := hAP.2.1; omega)] at hstep
        have e1 : L + (Δ - L + k) = Δ + k := by omega
        have e2 : L + (l - L + r0) = l + r0 := by omega
        rwa [e1, e2] at hstep
      · rw [ite_eq_right (by omega), ite_eq_right hk]
    constructor
    · rintro ⟨iv, hiv, hlo, hhi⟩
      rw [List.mem_flatten] at hiv
      obtain ⟨lst, hlst, hiv_in⟩ := hiv
      rw [List.mem_map] at hlst
      obtain ⟨ep, hep_in, rfl⟩ := hlst
      have hAP := heps_ok ep hep_in
      dsimp only [extOfAP] at hiv_in
      set extL := lceRev PP ep.1 (ep.1 + ρ)
      set L := ep.1 - extL
      set extR := lce PP (ep.2 + Q.length - ρ) (ep.2 + Q.length)
      set R := ep.2 + Q.length + extR
      by_cases hvalid : L + m ≤ R ∧ L < m
      · rw [ite_eq_left hvalid] at hiv_in
        obtain ⟨hL_le, hR_ge, hR_le, _, hpw⟩ := hAP_ext_per ep.1 ep.2 hAP
        have hmem_c := (mem_cyclicIntervalsMod_iff hρ_pos hoff).mp ⟨iv, hiv_in, hlo, hhi⟩
        obtain ⟨t, ht_lt, ht_mod⟩ := hmem_c
        refine ⟨L + t, by omega, ?_⟩
        have h1 := hpw (L + t) (Nat.le_add_right _ _) (by omega)
        rw [Nat.add_sub_cancel_left] at h1
        have hoff_eq : (ρ - (ep.1 - L) % ρ + t) % ρ = off := by
          rw [← ht_mod]
          rw [Nat.add_mod ((ρ - (ep.1 - L) % ρ) % ρ) t ρ, Nat.mod_mod, ← Nat.add_mod]
        rwa [hoff_eq] at h1
      · rw [ite_eq_right hvalid] at hiv_in; cases hiv_in
    · rintro ⟨Δ, hΔ, hpw_eq⟩
      have hQ_eq_pw : Q = periodicWord Qi hQi_pos 0 Q.length := by
        apply List.ext_getElem?
        intro k
        rw [periodicWord_getElem?]
        by_cases hk : k < Q.length
        · rw [ite_eq_left hk, Nat.zero_add, hQi_len]
          have h1 : Qi[k % ρ]? = Q[k % ρ]? := by
            dsimp only [Qi]
            rw [slice_getElem?, ite_eq_left (by have := Nat.mod_lt k hρ_pos; omega), Nat.zero_add]
          rw [h1]
          exact isPeriod_mod_eq (isPeriod_minPeriod hQne) hk
            ((Nat.mod_lt k hρ_pos).trans_le hρ_le) (by rw [Nat.mod_mod])
        · rw [ite_eq_right hk, List.getElem?_eq_none (by omega)]
      set d0 := (ρ - off) % ρ
      have hd0_lt : d0 < ρ := Nat.mod_lt _ hρ_pos
      have hd0Q_le : d0 + Q.length ≤ m := by omega
      have hQ_occ_PP : OccursAt Q PP (Δ + d0) := by
        refine ⟨by omega, ?_⟩
        have hsub : slice PP (Δ + d0) (Δ + d0 + Q.length) =
            slice (slice PP Δ (Δ + m)) d0 (d0 + Q.length) := by
          rw [slice_slice PP (by omega)]; congr 1; omega
        rw [hsub, hpw_eq]
        conv_rhs => rw [hQ_eq_pw]
        apply List.ext_getElem?
        intro k
        rw [slice_getElem?]
        by_cases hk : k < Q.length
        · rw [ite_eq_left (by omega), periodicWord_getElem?, periodicWord_getElem?,
            ite_eq_left (by omega), ite_eq_left hk]
          congr 1
          rw [hQi_len, Nat.zero_add]
          have h1 : (off + (d0 + k)) % ρ = ((off + d0) % ρ + k % ρ) % ρ := by
            rw [← Nat.add_assoc, Nat.add_mod]
          have h2 : (off + d0) % ρ = 0 := by
            have hoff' : off < ρ := hoff
            dsimp only [d0]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show off + (ρ - off) = ρ by omega, Nat.mod_self]
          rw [h1, h2, Nat.zero_add, Nat.mod_mod]
        · rw [ite_eq_right (by omega), periodicWord_getElem?, ite_eq_right hk]
      obtain ⟨l, r, hAP, hl_le, hr_ge, hdvd⟩ := exists_maximalRhoAP_containing hQne hQ_occ_PP
      have hep_in : (l, r) ∈ epsP := heps_cov l r hAP
      obtain ⟨hL_le, hR_ge, hR_le, _, _⟩ := hAP_ext_per l r hAP
      set extL := lceRev PP l (l + ρ)
      set L := l - extL
      set extR := lce PP (r + Q.length - ρ) (r + Q.length)
      set R := r + Q.length + extR
      have hper_Δ : IsPeriod (slice PP Δ (Δ + m)) ρ := by
        rw [hpw_eq]
        refine ⟨hρ_pos, fun k hk => ?_⟩
        rw [periodicWord_length] at hk
        rw [periodicWord_getElem?, periodicWord_getElem?, ite_eq_left (by omega),
          ite_eq_left (by omega), hQi_len, show off + (k + ρ) = (off + k) + ρ by omega,
          Nat.add_mod_right]
      have hL_le_Δ : L ≤ Δ := by
        by_cases hlΔ : l ≤ Δ
        · omega
        · have hle_rev : l - Δ ≤ lceRev PP l (l + ρ) := by
            have hl_occ := hAP.2.2.2.1 l hAP.2.1 le_rfl ⟨0, by simp⟩
            rw [le_lceRev_iff (by have := hl_occ.1; omega) (by have := hl_occ.1; omega)]
            refine ⟨by omega, by omega, ?_⟩
            apply slice_eq_of_getElem? (by omega)
            intro k hk
            have hstep := hper_Δ.2 k (by rw [slice_length PP (by omega)]; omega)
            rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
              ite_eq_left (by omega)] at hstep
            have e1 : l - (l - Δ) + k = Δ + k := by omega
            have e2 : l + ρ - (l - Δ) + k = Δ + (k + ρ) := by omega
            rwa [e1, e2]
          omega
      have hΔ_le_R : Δ + m ≤ R := by
        by_cases hrΔ : Δ + m ≤ r + Q.length
        · omega
        · have hr_occ := hAP.2.2.2.1 r le_rfl hAP.2.1 hAP.2.2.1
          have hle_fwd : Δ + m - (r + Q.length) ≤ lce PP (r + Q.length - ρ) (r + Q.length) := by
            rw [le_lce_iff (by have := hr_occ.1; omega) hr_occ.1]
            refine ⟨by omega, by omega, ?_⟩
            apply slice_eq_of_getElem? (by omega)
            intro k hk
            have hstep := hper_Δ.2 (r + Q.length - ρ - Δ + k)
              (by rw [slice_length PP (by omega)]; omega)
            rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
              ite_eq_left (by omega)] at hstep
            have e1 : Δ + (r + Q.length - ρ - Δ + k) = r + Q.length - ρ + k := by omega
            have e2 : Δ + (r + Q.length - ρ - Δ + k + ρ) = r + Q.length + k := by omega
            rw [e1, e2] at hstep
            exact hstep
          omega
      have hvalid : L + m ≤ R ∧ L < m := ⟨by omega, by omega⟩
      have hoff' : off < ρ := hoff
      have ht_mod : ((ρ - (l - L) % ρ) % ρ + (Δ - L)) % ρ = off := by
        have hmod_lΔ : (Δ + d0) % ρ = l % ρ := by
          obtain ⟨q, hq⟩ := hdvd
          have hq' : Δ + d0 - l = q * ρ := by rw [Nat.mul_comm] at hq; exact hq
          have h1 : Δ + d0 = l + q * ρ := by omega
          rw [h1, Nat.add_mul_mod_self_right]
        have hml := Nat.mod_lt (l - L) hρ_pos
        have hadd_d0 : ((ρ - (l - L) % ρ) + (Δ - L) + d0) % ρ = 0 := by
          have h1 : ((l - L) + ((ρ - (l - L) % ρ) + (Δ - L) + d0)) % ρ = (l - L) % ρ := by
            have he1 : (l - L) + ((ρ - (l - L) % ρ) + (Δ - L) + d0) =
                ((l - L) + (ρ - (l - L) % ρ)) + ((Δ + d0) - L) := by omega
            have hmod_Δd0 : ((Δ + d0) - L) % ρ = (l - L) % ρ := by
              have hA : ((Δ + d0) - L) + L = Δ + d0 := by omega
              have hB : (l - L) + L = l := by omega
              exact mod_eq_of_add_right_mod_eq hρ_pos (by rw [hA, hB, hmod_lΔ])
            have hcancel : ((l - L) + (ρ - (l - L) % ρ)) % ρ = 0 := by
              rw [Nat.add_mod]
              by_cases h0 : (l - L) % ρ = 0
              · simp [h0]
              · rw [Nat.mod_eq_of_lt (by omega : ρ - (l - L) % ρ < ρ),
                  show (l - L) % ρ + (ρ - (l - L) % ρ) = ρ by omega, Nat.mod_self]
            rw [he1, Nat.add_mod, hcancel, Nat.zero_add, Nat.mod_mod, hmod_Δd0]
          have h2 : (l - L + 0) % ρ = (l - L) % ρ := by simp
          exact mod_eq_of_add_left_mod_eq hρ_pos (h1.trans h2.symm)
        have hoff_d0 : (off + d0) % ρ = 0 := by
          dsimp only [d0]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show off + (ρ - off) = ρ by omega,
            Nat.mod_self]
        have hX_eq : ((ρ - (l - L) % ρ) + (Δ - L)) % ρ = off % ρ :=
          mod_eq_of_add_right_mod_eq hρ_pos (hadd_d0.trans hoff_d0.symm)
        rw [Nat.mod_eq_of_lt hoff'] at hX_eq
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hX_eq]
      obtain ⟨iv, hiv_in, hlo, hhi⟩ :=
        (mem_cyclicIntervalsMod_iff (len := min (m - 1) (R - m) - L + 1) hρ_pos hoff').mpr
          ⟨Δ - L, by omega, ht_mod⟩
      refine ⟨iv, ?_, hlo, hhi⟩
      rw [List.mem_flatten]
      refine ⟨extOfAP (l, r), List.mem_map.mpr ⟨(l, r), hep_in, rfl⟩, ?_⟩
      dsimp only [extOfAP]
      rw [ite_eq_left hvalid]
      exact hiv_in
  -- Assemble `pre : Fin 4 → PiecePrecomp` and `st : WindowState`!
  let pre : Fin 4 → PiecePrecomp := fun i =>
    let Q := patternPiece P i
    let ρ := minPeriod Q
    if hI : Q.length / 4 < ρ then
      ⟨ρ, true, (occsInRange Q PP 0 (PP.length + 1)).toList, [], []⟩
    else
      ⟨ρ, false, [],
        (hex_maxAPs i PP (by omega) (by dsimp only [Q, ρ] at hI; omega)).choose,
        (hex_IIb i (by dsimp only [Q, ρ] at hI; omega)).choose⟩
  let st : WindowState :=
    ⟨fun i =>
      let Q := patternPiece P i
      if Q.length / 4 < minPeriod Q then
        (occsInRange Q W 0 (W.length + 1)).toList
      else [],
     fun i =>
      let Q := patternPiece P i
      if hI : Q.length / 4 < minPeriod Q then []
      else (hex_maxAPs i W (by omega) (by dsimp only [Q] at hI; omega)).choose⟩
  have hpiece_bounds : ∀ i : Fin 4,
      (pre i).caseIOccs.length ≤ 56 ∧
      (pre i).caseIIEndpoints.length ≤ 29 ∧
      (pre i).caseIIbIntervals.length ≤ 58 ∧
      (st.winCaseIOccs i).length ≤ 56 ∧
      (st.winCaseIIEndpoints i).length ≤ 29 := by
    intro i
    dsimp only [pre, st]
    by_cases hI : (patternPiece P i).length / 4 < minPeriod (patternPiece P i)
    · rw [dite_eq_left hI, ite_eq_left hI, dite_eq_left hI]
      refine ⟨?_, by simp, by simp, ?_, by simp⟩
      · rw [Finset.length_toList]; exact caseI_occ_card_le hm (by omega) i hI
      · rw [Finset.length_toList]; exact caseI_occ_card_le hm (by omega) i hI
    · rw [dite_eq_right hI, ite_eq_right hI, dite_eq_right hI]
      refine ⟨by simp, (hex_maxAPs i PP (by omega) (by omega)).choose_spec.1,
        (hex_IIb i (by omega)).choose_spec.1, by simp,
        (hex_maxAPs i W (by omega) (by omega)).choose_spec.1⟩
  have htotal_le : totalStateWords pre st ≤ 1020 := by
    dsimp only [totalStateWords]
    have hsum : Finset.univ.sum (fun i : Fin 4 =>
        (pre i).caseIOccs.length + 2 * (pre i).caseIIEndpoints.length +
        2 * (pre i).caseIIbIntervals.length + (st.winCaseIOccs i).length +
        2 * (st.winCaseIIEndpoints i).length) ≤ Finset.univ.sum (fun _i : Fin 4 => 255) := by
      apply Finset.sum_le_sum
      intro i _
      have hb := hpiece_bounds i
      dsimp only [pre, st] at hb ⊢
      by_cases hI : (patternPiece P i).length / 4 < minPeriod (patternPiece P i)
      · rw [dite_eq_left hI, ite_eq_left hI, dite_eq_left hI] at hb ⊢
        simp only [List.length_nil] at *; omega
      · rw [dite_eq_right hI, ite_eq_right hI, dite_eq_right hI] at hb ⊢
        simp only [List.length_nil] at *; omega
    simpa using hsum
  refine ⟨pre, st, htotal_le, hpiece_bounds, fun j hjm hjW => ?_⟩
  dsimp only [checkWindowPos]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi_true⟩
    set Q := patternPiece P i
    set ρ := minPeriod Q
    have hQne : Q ≠ [] := patternPiece_ne_nil hm i
    have hρ_pos : 0 < ρ := minPeriod_pos hQne
    dsimp only [pre, st] at hi_true
    by_cases hI : Q.length / 4 < ρ
    · have hI' : (patternPiece P i).length / 4 < minPeriod (patternPiece P i) := hI
      simp only [hI', ↓reduceDIte, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hi_true
      obtain ⟨ℓ, hℓ_in, ⟨hℓ1, hℓphi, hℓ2⟩, p, hp_in, hp1, hp2, hmin_l, hlcp⟩ := hi_true
      have hℓ_occ : OccursAt Q W ℓ := (mem_occsInRange_iff.mp (Finset.mem_toList.mp hℓ_in)).2.2
      have hp_occ : OccursAt Q PP p := (mem_occsInRange_iff.mp (Finset.mem_toList.mp hp_in)).2.2
      set Δ := p - (ℓ - (j - m))
      have heΔ : Δ + ℓ - (j - m) = p := by omega
      have hrot : slice W (j - m) j = P.rotate Δ :=
        (caseI_rotation_iff hjm hjW hp2 hℓ1 hℓphi hℓ2 hℓ_occ).mpr
          ⟨by rwa [heΔ], by rwa [heΔ], by rwa [heΔ]⟩
      rw [isRotationOcc_iff_occursAt_append hPne]
      refine ⟨by omega, Δ, hp2, ?_⟩
      rw [show j - m + m = j by omega, hrot, rotate_eq_slice_append P (le_of_lt hp2)]
    · have hI' : ¬ (patternPiece P i).length / 4 < minPeriod (patternPiece P i) := hI
      simp only [hI', ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, List.any_eq_true,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi_true
      obtain ⟨epT, hepT_in, hcase⟩ := hi_true
      have hAP_T := (hex_maxAPs i W (by omega) (by omega)).choose_spec.2.1 epT hepT_in
      have hAP_P_spec := (hex_maxAPs i PP (by omega) (by omega)).choose_spec.2.1
      rcases hcase with (⟨⟨hl1, hl2⟩, epP, hepP_in, hp1, hp2, hlcsuf, hlcp⟩ |
          ⟨⟨hr1, hr2⟩, epP, hepP_in, hp1, hp2, hlcsuf, hlcp⟩) | hIIb
      · have hl_occ : OccursAt Q W epT.1 := hAP_T.2.2.2.1 epT.1 hAP_T.2.1 le_rfl ⟨0, by simp⟩
        have hp_occ : OccursAt Q PP epP.1 :=
          (hAP_P_spec epP hepP_in).2.2.2.1 epP.1 (hAP_P_spec epP hepP_in).2.1 le_rfl ⟨0, by simp⟩
        set Δ := epP.1 - (epT.1 - (j - m))
        have heΔ : Δ + epT.1 - (j - m) = epP.1 := by omega
        have hrot : slice W (j - m) j = P.rotate Δ :=
          (caseI_rotation_iff (φ := m) hjm hjW hp2 hl1 (by omega) hl2 hl_occ).mpr
            ⟨by rwa [heΔ], by rw [heΔ]; exact le_min (by omega) hlcsuf, by rwa [heΔ]⟩
        rw [isRotationOcc_iff_occursAt_append hPne]
        refine ⟨by omega, Δ, hp2, ?_⟩
        rw [show j - m + m = j by omega, hrot, rotate_eq_slice_append P (le_of_lt hp2)]
      · have hr_occ : OccursAt Q W epT.2 := hAP_T.2.2.2.1 epT.2 le_rfl hAP_T.2.1 hAP_T.2.2.1
        have hp_occ : OccursAt Q PP epP.2 :=
          (hAP_P_spec epP hepP_in).2.2.2.1 epP.2 le_rfl (hAP_P_spec epP hepP_in).2.1
            (hAP_P_spec epP hepP_in).2.2.1
        set Δ := epP.2 - (epT.2 - (j - m))
        have heΔ : Δ + epT.2 - (j - m) = epP.2 := by omega
        have hrot : slice W (j - m) j = P.rotate Δ :=
          (caseI_rotation_iff (φ := m) hjm hjW hp2 hr1 (by omega) hr2 hr_occ).mpr
            ⟨by rwa [heΔ], by rw [heΔ]; exact le_min (by omega) hlcsuf, by rwa [heΔ]⟩
        rw [isRotationOcc_iff_occursAt_append hPne]
        refine ⟨by omega, Δ, hp2, ?_⟩
        rw [show j - m + m = j by omega, hrot, rotate_eq_slice_append P (le_of_lt hp2)]
      · rw [ite_eq_left hρ_pos] at hIIb
        obtain ⟨_, _, hℓ0_le, hℓ0_fit, hlce_per, hiv_ex⟩ := hIIb
        change j - m + ρ ≤ j → j - (j - m + ρ) ≤ lce W (j - m) (j - m + ρ) at hlce_per
        set ℓ0 := if j - m ≤ epT.1 then epT.1 else epT.1 + ((j - m - epT.1 + ρ - 1) / ρ) * ρ
        have hℓ0_ge : j - m ≤ ℓ0 := by
          dsimp only [ℓ0]
          split_ifs with h
          · exact h
          · have hdm := Nat.div_add_mod (j - m - epT.1 + ρ - 1) ρ
            have hml := Nat.mod_lt (j - m - epT.1 + ρ - 1) hρ_pos
            rw [Nat.mul_comm] at hdm; omega
        have hℓ0_occ : OccursAt Q W ℓ0 := by
          apply hAP_T.2.2.2.1 ℓ0 hℓ0_le _ _
          · dsimp only [ℓ0]; split_ifs <;> omega
          · dsimp only [ℓ0]
            split_ifs
            · exact ⟨0, by simp⟩
            · exact ⟨(j - m - epT.1 + ρ - 1) / ρ, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
        have hper_W : IsPeriod (slice W (j - m) j) ρ := by
          refine ⟨hρ_pos, fun k hk => ?_⟩
          rw [slice_length W hjW] at hk
          have hlce := hlce_per (by omega)
          rw [le_lce_iff (by omega) (by omega)] at hlce
          have hget := congrArg (fun u => u[k]?) hlce.2.2
          rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
            ite_eq_left (by omega)] at hget
          rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega)]
          have e1 : j - m + ρ + k = j - m + (k + ρ) := by omega
          rwa [e1] at hget
        have hIIb_spec := caseIIb_residue_iff hm hjm hjW hℓ0_ge hℓ0_fit hℓ0_occ hper_W
        rw [hIIb_spec.2]
        obtain ⟨iv, hiv_in, hlo, hhi⟩ := hiv_ex
        exact ((hex_IIb i (by omega)).choose_spec.2 _ (Nat.mod_lt _ hρ_pos)).mp
          ⟨iv, hiv_in, hlo, hhi⟩
  · intro hocc
    rw [isRotationOcc_iff_occursAt_append hPne] at hocc
    obtain ⟨_, Δ, hΔ, hslice⟩ := hocc
    have hrot : slice W (j - m) j = P.rotate Δ := by
      rw [rotate_eq_slice_append P (le_of_lt hΔ)]
      have heq : j - m + P.length = j := by omega
      rwa [heq] at hslice
    obtain ⟨i, off, hoff_lt, hoff_fit, hpiece_occ⟩ := exists_piece_in_first_phi hm hΔ
    set Q := patternPiece P i
    set ρ := minPeriod Q
    have hQne : Q ≠ [] := patternPiece_ne_nil hm i
    have hρ_pos : 0 < ρ := minPeriod_pos hQne
    set ℓ := j - m + off
    have hℓ_fit : ℓ + Q.length ≤ j := by dsimp only [ℓ]; omega
    have hℓ_occ : OccursAt Q W ℓ := by
      refine ⟨by omega, ?_⟩
      have hsub : slice W ℓ (ℓ + Q.length) = slice (slice W (j - m) j) off (off + Q.length) := by
        rw [slice_slice W (by omega)]
        exact congrArg₂ (slice W) (by omega) (by omega)
      rw [hsub, hrot]; exact hpiece_occ.2
    refine ⟨i, List.mem_finRange i, ?_⟩
    dsimp only [pre, st]
    by_cases hI : Q.length / 4 < ρ
    · have hI' : (patternPiece P i).length / 4 < minPeriod (patternPiece P i) := hI
      simp only [hI', ↓reduceDIte, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      have hφ_eq : anchorLimit m = 2 * ((m + 3) / 4) := anchorLimit_eq_two_mul m
      have hφ_eq' : anchorLimit P.length = 2 * ((P.length + 3) / 4) :=
        anchorLimit_eq_two_mul P.length
      have hcaseI := (caseI_rotation_iff (φ := anchorLimit m) hjm hjW hΔ (by omega)
        (by dsimp only [ℓ]; omega) hℓ_fit hℓ_occ).mp hrot
      set p := Δ + ℓ - (j - m)
      have hℓ_in : ℓ ∈ (occsInRange Q W 0 (W.length + 1)).toList :=
        Finset.mem_toList.mpr (mem_occsInRange_iff.mpr ⟨Nat.zero_le _, by omega, hℓ_occ⟩)
      have hp_in : p ∈ (occsInRange Q PP 0 (PP.length + 1)).toList :=
        Finset.mem_toList.mpr (mem_occsInRange_iff.mpr
          ⟨Nat.zero_le _, by have := hcaseI.1.1; omega, hcaseI.1⟩)
      refine ⟨ℓ, hℓ_in, ⟨by omega, by dsimp only [ℓ]; omega, hℓ_fit⟩,
        p, hp_in, by omega, by omega, hcaseI.2.1, hcaseI.2.2⟩
    · have hI' : ¬ (patternPiece P i).length / 4 < minPeriod (patternPiece P i) := hI
      simp only [hI', ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, List.any_eq_true,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      obtain ⟨l, r, hAP_T, hl_le, hr_ge, hdvd⟩ := exists_maximalRhoAP_containing hQne hℓ_occ
      have hepT_in : (l, r) ∈ (hex_maxAPs i W (by omega) (by omega)).choose :=
        (hex_maxAPs i W (by omega) (by omega)).choose_spec.2.2 l r hAP_T
      refine ⟨(l, r), hepT_in, ?_⟩
      by_cases hper_eq : minPeriod (slice W (j - m) j) = ρ
      · right
        rw [ite_eq_left hρ_pos]
        set ℓ0 := if j - m ≤ l then l else l + ((j - m - l + ρ - 1) / ρ) * ρ
        have hℓ0_ge : j - m ≤ ℓ0 := by
          dsimp only [ℓ0]
          split_ifs with h
          · exact h
          · have hdm := Nat.div_add_mod (j - m - l + ρ - 1) ρ
            have hml := Nat.mod_lt (j - m - l + ρ - 1) hρ_pos
            rw [Nat.mul_comm] at hdm; omega
        have hℓ0_le_ℓ : ℓ0 ≤ ℓ := by
          dsimp only [ℓ0]
          split_ifs with h
          · exact hl_le
          · obtain ⟨k, hk⟩ := hdvd
            have hk' : ℓ - l = k * ρ := by rw [Nat.mul_comm] at hk; exact hk
            have hk_ge : (j - m - l + ρ - 1) / ρ ≤ k := by
              have hdm := Nat.div_add_mod (j - m - l + ρ - 1) ρ
              have hml := Nat.mod_lt (j - m - l + ρ - 1) hρ_pos
              rw [Nat.mul_comm] at hdm
              by_contra hlt
              have hmul : (k + 1) * ρ ≤ ((j - m - l + ρ - 1) / ρ) * ρ :=
                Nat.mul_le_mul_right ρ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hmul; omega
            have := Nat.mul_le_mul_right ρ hk_ge; omega
        have hℓ0_occ : OccursAt Q W ℓ0 := by
          apply hAP_T.2.2.2.1 ℓ0 (by omega) _ _
          · dsimp only [ℓ0]; split_ifs <;> omega
          · dsimp only [ℓ0]; split_ifs
            · exact ⟨0, by simp⟩
            · exact ⟨(j - m - l + ρ - 1) / ρ, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
        have hper_W : IsPeriod (slice W (j - m) j) ρ := by
          rw [← hper_eq]
          exact isPeriod_minPeriod (List.ne_nil_of_length_pos (by rw [slice_length W hjW]; omega))
        have hℓ0_fit : ℓ0 + (patternPiece P i).length ≤ j := by
          have : ℓ0 + Q.length ≤ j := by omega
          exact this
        have hIIb_spec := caseIIb_residue_iff hm hjm hjW hℓ0_ge hℓ0_fit hℓ0_occ hper_W
        have hex_Δ : ∃ Δ' < m, slice PP Δ' (Δ' + m) =
            periodicWord (slice Q 0 ρ)
              (by rw [slice_length Q (minPeriod_le_length Q)]; omega)
              ((ρ - (ℓ0 - (j - m)) % ρ) % ρ) m :=
          hIIb_spec.2.mp (by
            rw [isRotationOcc_iff_occursAt_append hPne]
            have hej : j - m + P.length = j := Nat.sub_add_cancel hjm
            refine ⟨by rw [hej]; exact hjW, Δ, hΔ, ?_⟩
            rw [hej, hrot, rotate_eq_slice_append P (le_of_lt hΔ)])
        obtain ⟨iv, hiv_in, hlo, hhi⟩ :=
          ((hex_IIb i (by omega)).choose_spec.2 _ (Nat.mod_lt _ hρ_pos)).mpr hex_Δ
        have hl_le_jQ : l ≤ j - (patternPiece P i).length := by
          have : l + (patternPiece P i).length ≤ j := by
            have : l + Q.length ≤ j := by omega
            exact this
          omega
        refine ⟨hl_le_jQ, by omega, by omega, hℓ0_fit, fun hfit_ρ => ?_, ?_⟩
        · change j - (j - m + ρ) ≤ lce W (j - m) (j - m + ρ)
          have hfit_ρ' : j - m + ρ ≤ j := hfit_ρ
          rw [le_lce_iff (by omega) (by omega)]
          refine ⟨by omega, by omega, ?_⟩
          apply slice_eq_of_getElem? (by omega)
          intro k hk
          have hstep := hper_W.2 k (by rw [slice_length W hjW]; omega)
          rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega),
            ite_eq_left (by omega)] at hstep
          have e1 : j - m + (k + ρ) = j - m + ρ + k := by omega
          rwa [e1] at hstep
        · exact ⟨iv, hiv_in, hlo, hhi⟩
      · left
        have halign := caseIIa_endpoint_alignment hm hjm hjW hΔ hrot (by omega) hper_eq
          (by omega) hℓ_fit hAP_T hl_le hr_ge hdvd
        rcases halign with ⟨hl1, rP, hAP_P⟩ | ⟨hr2, lP, hAP_P⟩
        · left
          have hepP_in : (Δ + l - (j - m), rP) ∈
              (hex_maxAPs i PP (by omega) (by omega)).choose :=
            (hex_maxAPs i PP (by omega) (by omega)).choose_spec.2.2 _ _ hAP_P
          have hl_occ : OccursAt Q W l := hAP_T.2.2.2.1 l hAP_T.2.1 le_rfl ⟨0, by simp⟩
          have hl_fit : l + (patternPiece P i).length ≤ j := by
            have : l + Q.length ≤ j := by omega
            exact this
          have hsp := (caseI_rotation_iff (φ := m) hjm hjW hΔ hl1 (by omega) hl_fit hl_occ).mp
            hrot
          refine ⟨⟨hl1, hl_fit⟩, (Δ + l - (j - m), rP), hepP_in,
            by omega, by omega, le_trans hsp.2.1 (min_le_right _ _), hsp.2.2⟩
        · right
          have hepP_in : (lP, Δ + r - (j - m)) ∈
              (hex_maxAPs i PP (by omega) (by omega)).choose :=
            (hex_maxAPs i PP (by omega) (by omega)).choose_spec.2.2 _ _ hAP_P
          have hr_occ : OccursAt Q W r := hAP_T.2.2.2.1 r le_rfl hAP_T.2.1 hAP_T.2.2.1
          have hsp := (caseI_rotation_iff (φ := m) hjm hjW hΔ (by omega) (by omega) hr2 hr_occ).mp
            hrot
          refine ⟨⟨by omega, hr2⟩, (lP, Δ + r - (j - m)), hepP_in,
            by omega, by omega, le_trans hsp.2.1 (min_le_right _ _), hsp.2.2⟩

end Theorem71

end Papers.arxiv_2404_17502
