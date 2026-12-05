module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A binary version of the
   Mahler-Popken complexity function", arXiv:2403.20073, https://arxiv.org/abs/2403.20073.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_20073.AdditionChains
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Scholz–Knuth Bounds, Brauer's Asymptotic Theorem, and Small Addition Chains

This module establishes the deeper addition-chain bounds referenced in Sections 2 and 3 of John M.
Campbell, *"A binary version of the Mahler–Popken complexity function"* (`arXiv:2403.20073`):
* Scholz–Knuth lower bounds for binary Hamming weights `2` and `3`, yielding exact evaluations
  whenever `n.popcount ∈ {2, 3}`;
* Brauer's 1939 finite upper bound and general Brauer-type asymptotic theorem
  (`tendsto_div_logb_two_of_brauer_bound`), giving `ℓ(n) / log₂(n) → 1` (`Brauer1939`);
* exact small evaluations `ℓ(3) = 2`, `ℓ(4) = 2`, `ℓ(7) = 4`, `ℓ(15) = 5`, and the verified base
  cases `n = 1, 2, 3, 4` of the Scholz–Brauer inequality mentioned in Section 4.

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `natLog_two_add_one_le_additionChainLength_of_two_le_popcount`,
  `natLog_two_add_two_le_additionChainLength_of_three_le_popcount`,
  `additionChainLength_of_popcount_eq_two`, `additionChainLength_of_popcount_eq_three`:
  Scholz–Knuth small-weight lower bounds and exact formulas for Hamming weights `2` and `3`.
- `additionChainLength_le_brauer`, `tendsto_div_logb_two_of_asymptotic_brauer_bound`,
  `tendsto_div_logb_two_of_brauer_bound`, `tendsto_additionChainLength_div_logb_two`: Brauer's
  1939 finite bound and asymptotic formulas.
- `additionChainLength_three`, `additionChainLength_four`, `additionChainLength_seven`,
  `additionChainLength_fifteen`, `scholzBrauerInequality`, `scholzBrauer_one`,
  `scholzBrauer_two`, `scholzBrauer_three`, `scholzBrauer_four`: exact small values and small
  verified instances of the Scholz–Brauer inequality.
-/

public section

namespace Papers.arxiv_2403_20073

open Nat

/-! ### 1. Scholz–Knuth Small-Weight Lower Bounds -/

/-- If `n` has at least two `1`-bits in binary, then `Nat.log 2 n + 1 ≤ additionChainLength n`. -/
theorem natLog_two_add_one_le_additionChainLength_of_two_le_popcount {n : ℕ}
    (hn : 2 ≤ n.popcount) :
    Nat.log 2 n + 1 ≤ additionChainLength n := by
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hnz : n = 0 := by omega
    subst hnz
    simp at hn
  have hlo := natLog_two_le_additionChainLength hn1
  by_contra hlt
  have heq : additionChainLength n = Nat.log 2 n := by omega
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n ≤ 2 ^ Nat.log 2 n := heq ▸ le_two_pow_additionChainLength hn1
  have hpow : n = 2 ^ Nat.log 2 n := le_antisymm h2 h1
  rw [hpow, popcount_two_pow] at hn
  omega

private def IsDyadicTwoTerm (k x : ℕ) : Prop :=
  x = 2 ^ k ∨ ∃ t < k, x = 2 ^ k + 2 ^ t

private lemma isDyadicTwoTerm_double {k x : ℕ} (h : IsDyadicTwoTerm k x) :
    IsDyadicTwoTerm (k + 1) (2 * x) := by
  rcases h with rfl | ⟨t, ht, rfl⟩
  · left; rw [pow_succ']
  · right; refine ⟨t + 1, by omega, ?_⟩; rw [mul_add, ← pow_succ', ← pow_succ']

private lemma isDyadicTwoTerm_le_three_halves {k x : ℕ} (_hk : 1 ≤ k) (h : IsDyadicTwoTerm k x) :
    x ≤ 2 ^ k + 2 ^ (k - 1) := by
  rcases h with rfl | ⟨t, ht, rfl⟩
  · exact Nat.le_add_right _ _
  · have : 2 ^ t ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma popcount_le_two_of_isDyadicTwoTerm {k x : ℕ} (h : IsDyadicTwoTerm k x) :
    x.popcount ≤ 2 := by
  rcases h with rfl | ⟨t, _, rfl⟩
  · simp
  · calc (2 ^ k + 2 ^ t).popcount
        ≤ (2 ^ k).popcount + (2 ^ t).popcount := popcount_add_le _ _
      _ = 2 := by simp

private lemma strictChain_step_le_double {l : List ℕ} {n : ℕ} (h : IsStrictAdditionChain l n)
    {k : ℕ} (hk : k < l.length) (hk1 : 1 ≤ k) :
    l[k]'hk ≤ 2 * l[k - 1]'(by omega) := by
  obtain ⟨i, hi, j, hj, heq⟩ := h.isAdditionChain.step hk hk1
  have hle_i : l[i]'(Nat.lt_trans hi hk) ≤ l[k - 1]'(by omega) := by
    rcases eq_or_lt_of_le (show i ≤ k - 1 by omega) with rfl | hlt
    · exact le_rfl
    · exact Nat.le_of_lt (h.getElem_lt_getElem _ _ hlt)
  have hle_j : l[j]'(Nat.lt_trans hj hk) ≤ l[k - 1]'(by omega) := by
    rcases eq_or_lt_of_le (show j ≤ k - 1 by omega) with rfl | hlt
    · exact le_rfl
    · exact Nat.le_of_lt (h.getElem_lt_getElem _ _ hlt)
  omega

private lemma strictChain_le_pow_mul {l : List ℕ} {n : ℕ} (h : IsStrictAdditionChain l n) :
    ∀ {k r : ℕ} (hk : k ≤ r) (hr : r < l.length),
      l[r]'hr ≤ 2 ^ (r - k) * l[k]'(Nat.lt_of_le_of_lt hk hr) := by
  intro k r
  induction r with
  | zero =>
    intro hkr hr
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ r ih =>
    intro hkr hr
    rcases eq_or_lt_of_le hkr with rfl | hlt
    · simp
    · have h1 := strictChain_step_le_double h hr (by omega)
      have h2 := ih (by omega) (by omega)
      have hsub : r + 1 - k = (r - k) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc]
      calc l[r + 1]'hr ≤ 2 * l[r]'(by omega) := by simpa using h1
        _ ≤ 2 * (2 ^ (r - k) * l[k]'(Nat.lt_of_le_of_lt hkr hr)) := Nat.mul_le_mul_left 2 h2

private lemma strictChain_dyadicTwoTerm_of_small_defect {l : List ℕ} {n : ℕ}
    (h : IsStrictAdditionChain l n) {r : ℕ} (hr : r < l.length)
    (hlo : 2 ^ (r - 1) ≤ l[r]'hr) (hhi : l[r]'hr < 2 ^ r) :
    IsDyadicTwoTerm (r - 1) (l[r]'hr) := by
  have hlower : ∀ k, 1 ≤ k → (hk : k ≤ r) →
      2 ^ (k - 1) ≤ l[k]'(Nat.lt_of_le_of_lt hk hr) := by
    intro k hk1 hkr
    have hmul := strictChain_le_pow_mul h hkr hr
    have hpow : 2 ^ (r - 1) = 2 ^ (r - k) * 2 ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow] at hlo
    exact Nat.le_of_mul_le_mul_left (hlo.trans hmul) (Nat.two_pow_pos (r - k))
  have hlt_up : ∀ {k : ℕ} (hk : k < r), l[k]'(by omega) < 2 ^ k →
      l[k + 1]'(by omega) < 2 ^ (k + 1) := by
    intro k hk hlt
    have hstep := strictChain_step_le_double h (k := k + 1) (by omega) (by omega)
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
    have hprev : l[k + 1 - 1]'(by omega) = l[k]'(by omega) := by congr 1
    omega
  have hex : ∃ k : ℕ, ∃ hk : k ≤ r, l[k]'(Nat.lt_of_le_of_lt hk hr) < 2 ^ k := ⟨r, le_rfl, hhi⟩
  let m : ℕ := Nat.find hex
  have hm_spec : ∃ hk : m ≤ r, l[m]'(Nat.lt_of_le_of_lt hk hr) < 2 ^ m := Nat.find_spec hex
  have hm_le : m ≤ r := hm_spec.1
  have hm_lt : l[m]'(Nat.lt_of_le_of_lt hm_le hr) < 2 ^ m := hm_spec.2
  have hbefore : ∀ {k : ℕ} (hk : k < m), l[k]'(by omega) = 2 ^ k := by
    intro k hk
    have hle := h.isAdditionChain.getElem_le_two_pow (k := k) (by omega)
    have hnot : ¬ (∃ hk' : k ≤ r, l[k]'(Nat.lt_of_le_of_lt hk' hr) < 2 ^ k) :=
      Nat.find_min hex hk
    have : ¬ (l[k]'(by omega) < 2 ^ k) := fun hlt ↦ hnot ⟨by omega, hlt⟩
    omega
  have hafter : ∀ {k : ℕ} (hmk : m ≤ k) (hkr : k ≤ r), l[k]'(by omega) < 2 ^ k := by
    intro k hmk hkr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    induction d with
    | zero => simpa using hm_lt
    | succ d ih =>
      have hstep := hlt_up (k := m + d) (by omega) (ih (by omega) (by omega))
      simpa only [Nat.add_assoc] using hstep
  have h0_not : ¬ (∃ hk : 0 ≤ r, l[0]'(Nat.lt_of_le_of_lt hk hr) < 2 ^ 0) := by
    rintro ⟨_, hlt⟩
    have h0 := h.isAdditionChain.head_eq_one
    omega
  have h1_not : ¬ (∃ hk : 1 ≤ r, l[1]'(Nat.lt_of_le_of_lt hk hr) < 2 ^ 1) := by
    rintro ⟨h1r, hlt⟩
    obtain ⟨i, hi, j, hj, heq⟩ := h.isAdditionChain.step (k := 1) (by omega) le_rfl
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    have h0 := h.isAdditionChain.head_eq_one
    have hi_eq : l[i]'(Nat.lt_trans hi (by omega)) = l[0]'(h.isAdditionChain.length_pos) := by
      congr 1
    have hj_eq : l[j]'(Nat.lt_trans hj (by omega)) = l[0]'(h.isAdditionChain.length_pos) := by
      congr 1
    omega
  have hm_ge2 : 2 ≤ m := by
    have hm0 : m ≠ 0 := fun h ↦ h0_not (h ▸ hm_spec)
    have hm1 : m ≠ 1 := fun h ↦ h1_not (h ▸ hm_spec)
    omega
  have hmain : ∀ k, m ≤ k → (hkr : k ≤ r) → IsDyadicTwoTerm (k - 1) (l[k]'(by omega)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hmk hkr
      have hk_lo : 2 ^ (k - 1) ≤ l[k]'(by omega) := hlower k (by omega) hkr
      have hk_hi : l[k]'(by omega) < 2 ^ k := hafter hmk hkr
      obtain ⟨p, hp, q, hq, heq⟩ := h.isAdditionChain.step (k := k) (by omega) (by omega)
      wlog hpq : p ≤ q generalizing p q
      · exact this q hq p hp (by rw [add_comm]; exact heq) (by omega)
      rcases eq_or_lt_of_le hmk with rfl | hm_lt_k
      · have hlp : l[p]'(by omega) = 2 ^ p := hbefore hp
        have hlq : l[q]'(by omega) = 2 ^ q := hbefore hq
        rw [hlp, hlq] at heq
        rcases eq_or_lt_of_le (show q ≤ m - 1 by omega) with rfl | hq_lt
        · have hp_lt : p < m - 1 := by
            by_contra hge
            have hpeq : p = m - 1 := by omega
            subst hpeq
            have : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
              rw [← two_mul, ← _root_.pow_succ']; congr 1; omega
            omega
          right; exact ⟨p, hp_lt, by rw [add_comm] at heq; exact heq⟩
        · have hp2 : 2 ^ p ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
          have hq2 : 2 ^ q ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
          have hsum2 : 2 ^ (m - 2) + 2 ^ (m - 2) = 2 ^ (m - 1) := by
            rw [← two_mul, ← _root_.pow_succ']; congr 1; omega
          left; omega
      · rcases eq_or_lt_of_le (show q ≤ k - 1 by omega) with hq_eq | hq_lt
        · have hih1 : IsDyadicTwoTerm (k - 2) (l[k - 1]'(by omega)) := by
            simpa [Nat.sub_sub] using ih (k - 1) (by omega) (by omega) (by omega)
          have hlq_eq : l[q]'(by omega) = l[k - 1]'(by omega) := by congr 1
          rw [hlq_eq] at heq
          rcases eq_or_lt_of_le (show p ≤ k - 1 by omega) with hp_eq | hp_lt1
          · have hlp_eq : l[p]'(by omega) = l[k - 1]'(by omega) := by congr 1
            rw [hlp_eq, ← two_mul] at heq
            have hdbl := isDyadicTwoTerm_double hih1
            have hidx : k - 2 + 1 = k - 1 := by omega
            rw [hidx] at hdbl
            rwa [heq]
          · rcases eq_or_lt_of_le (show p ≤ k - 2 by omega) with hp_eq2 | hp_lt2
            · have hlp_eq : l[p]'(by omega) = l[k - 2]'(by omega) := by congr 1
              rw [hlp_eq] at heq
              by_cases hkm2 : k - 2 < m
              · have hlp2 : l[k - 2]'(by omega) = 2 ^ (k - 2) := hbefore hkm2
                rw [hlp2] at heq
                have hpow : 2 ^ (k - 2) + 2 ^ (k - 2) = 2 ^ (k - 1) := by
                  rw [← two_mul, ← _root_.pow_succ']; congr 1; omega
                rcases hih1 with h1 | ⟨a, ha, h1⟩
                · left; omega
                · right; refine ⟨a, by omega, by omega⟩
              · have hih2 : IsDyadicTwoTerm (k - 3) (l[k - 2]'(by omega)) := by
                  simpa [Nat.sub_sub] using ih (k - 2) (by omega) (by omega) (by omega)
                have hpow1 : 2 ^ (k - 2) + 2 ^ (k - 2) = 2 ^ (k - 1) := by
                  rw [← two_mul, ← _root_.pow_succ']; congr 1; omega
                have hpow2 : 2 ^ (k - 3) + 2 ^ (k - 3) = 2 ^ (k - 2) := by
                  rw [← two_mul, ← _root_.pow_succ']; congr 1; omega
                rcases hih1 with h1 | ⟨a, ha, h1⟩
                · rcases hih2 with h2 | ⟨b, hb, h2⟩
                  · have : 0 < 2 ^ (k - 3) := Nat.two_pow_pos _
                    omega
                  · have hb_lt : 2 ^ b < 2 ^ (k - 3) :=
                      Nat.pow_lt_pow_right (by omega) hb
                    omega
                · rcases hih2 with h2 | ⟨b, hb, h2⟩
                  · have ha_le : 2 ^ a ≤ 2 ^ (k - 3) :=
                      Nat.pow_le_pow_right (by omega) (by omega)
                    left; omega
                  · rcases eq_or_lt_of_le (show a ≤ k - 3 by omega) with rfl | ha_lt
                    · right; refine ⟨b, by omega, by omega⟩
                    · have ha2 : 2 * 2 ^ a ≤ 2 ^ (k - 3) := by
                        rw [← _root_.pow_succ']
                        exact Nat.pow_le_pow_right (by omega) (by omega)
                      have hb2 : 2 * 2 ^ b ≤ 2 ^ (k - 3) := by
                        rw [← _root_.pow_succ']
                        exact Nat.pow_le_pow_right (by omega) (by omega)
                      left; omega
            · have h1_le : l[k - 1]'(by omega) ≤ 2 ^ (k - 2) + 2 ^ (k - 3) := by
                have ht := isDyadicTwoTerm_le_three_halves (by omega) hih1
                rwa [Nat.sub_sub] at ht
              have hpow1 : 2 ^ (k - 2) + 2 ^ (k - 2) = 2 ^ (k - 1) := by
                rw [← two_mul, ← _root_.pow_succ']; congr 1; omega
              have hpow2 : 2 ^ (k - 3) + 2 ^ (k - 3) = 2 ^ (k - 2) := by
                rw [← two_mul, ← _root_.pow_succ']; congr 1; omega
              have hp_le : l[p]'(by omega) ≤ 2 ^ (k - 3) :=
                (h.isAdditionChain.getElem_le_two_pow (k := p) (by omega)).trans
                  (Nat.pow_le_pow_right (by omega) (by omega))
              left; omega
        · have hp_le : l[p]'(by omega) ≤ l[k - 2]'(by omega) := by
            rcases eq_or_lt_of_le (show p ≤ k - 2 by omega) with rfl | hlt
            · exact le_rfl
            · exact Nat.le_of_lt (h.getElem_lt_getElem _ _ hlt)
          have hq_le : l[q]'(by omega) ≤ l[k - 2]'(by omega) := by
            rcases eq_or_lt_of_le (show q ≤ k - 2 by omega) with rfl | hlt
            · exact le_rfl
            · exact Nat.le_of_lt (h.getElem_lt_getElem _ _ hlt)
          have hpow : 2 ^ (k - 2) + 2 ^ (k - 2) = 2 ^ (k - 1) := by
            rw [← two_mul, ← _root_.pow_succ']; congr 1; omega
          have hk2_le : l[k - 2]'(by omega) ≤ 2 ^ (k - 2) :=
            h.isAdditionChain.getElem_le_two_pow (k := k - 2) (by omega)
          left; omega
  exact hmain r hm_le le_rfl

/-- **Scholz–Knuth lower bound**: if `n` has at least three `1`-bits in binary, then
`Nat.log 2 n + 2 ≤ additionChainLength n`. -/
theorem natLog_two_add_two_le_additionChainLength_of_three_le_popcount {n : ℕ}
    (hn : 3 ≤ n.popcount) :
    Nat.log 2 n + 2 ≤ additionChainLength n := by
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hnz : n = 0 := by omega
    subst hnz
    simp at hn
  have h1 := natLog_two_add_one_le_additionChainLength_of_two_le_popcount
    (n := n) (by omega)
  by_contra hlt
  have heq : additionChainLength n = Nat.log 2 n + 1 := by omega
  obtain ⟨l, hl, hlen⟩ := exists_isStrictAdditionChain_length_eq hn1
  set r : ℕ := additionChainLength n
  have hr_lt : r < l.length := by have := hl.isAdditionChain.length_pos; omega
  have hlr : l[r]'hr_lt = n := by
    have hidx : r = l.length - 1 := hlen.symm
    have hlast := hl.isAdditionChain.getLast_eq
    rw [List.getLast_eq_getElem] at hlast
    simpa [hidx] using hlast
  have hlo : 2 ^ (r - 1) ≤ l[r]'hr_lt := by
    rw [hlr, show r - 1 = Nat.log 2 n by omega]
    exact Nat.pow_log_le_self 2 (by omega)
  have hhi : l[r]'hr_lt < 2 ^ r := by
    rw [hlr, show r = Nat.log 2 n + 1 by omega]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have hdyad := strictChain_dyadicTwoTerm_of_small_defect hl hr_lt hlo hhi
  rw [hlr] at hdyad
  have hpop := popcount_le_two_of_isDyadicTwoTerm hdyad
  omega

/-- Exact addition chain length for every integer of binary Hamming weight `2`:
`ℓ(n) = Nat.log 2 n + 1`. -/
theorem additionChainLength_of_popcount_eq_two {n : ℕ} (hn : n.popcount = 2) :
    additionChainLength n = Nat.log 2 n + 1 := by
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hnz : n = 0 := by omega
    subst hnz
    simp at hn
  have hlo := natLog_two_add_one_le_additionChainLength_of_two_le_popcount (n := n) (by omega)
  have hup := additionChainLength_le_natLog_add_popcount_sub_one hn1
  omega

/-- Exact addition chain length for every integer of binary Hamming weight `3`:
`ℓ(n) = Nat.log 2 n + 2`. -/
theorem additionChainLength_of_popcount_eq_three {n : ℕ} (hn : n.popcount = 3) :
    additionChainLength n = Nat.log 2 n + 2 := by
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hnz : n = 0 := by omega
    subst hnz
    simp at hn
  have hlo := natLog_two_add_two_le_additionChainLength_of_three_le_popcount (n := n) (by omega)
  have hup := additionChainLength_le_natLog_add_popcount_sub_one hn1
  omega

/-! ### 2. Brauer's 1939 Finite Bound and Asymptotic Theorem -/

private def iotaChain (m : ℕ) : List ℕ :=
  (List.range m).map (· + 1)

private lemma isAdditionChain_iotaChain {m : ℕ} (hm : 1 ≤ m) :
    IsAdditionChain (iotaChain m) m := by
  have hlen : (iotaChain m).length = m := by simp [iotaChain]
  have hne : iotaChain m ≠ [] := by rw [← List.length_pos_iff, hlen]; omega
  rw [isAdditionChain_iff]
  refine ⟨hne, ?_, ?_, ?_⟩
  · simp [iotaChain]
  · rw [List.getLast_eq_getElem]
    simp [iotaChain, Nat.sub_add_cancel hm]
  · intro k hk hk1
    rw [hlen] at hk
    refine ⟨k - 1, by omega, 0, by omega, ?_⟩
    simp [iotaChain]
    omega

private lemma mem_iotaChain_iff {m d : ℕ} : d ∈ iotaChain m ↔ 1 ≤ d ∧ d ≤ m := by
  simp only [iotaChain, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨d - 1, by omega, by omega⟩

private lemma exists_chain_append_doublings {l : List ℕ} {m q : ℕ} (hl : IsAdditionChain l m)
    (hq : q ∈ l) :
    ∀ k : ℕ, 1 ≤ k → ∃ l' : List ℕ, IsAdditionChain l' (q * 2 ^ k) ∧
      (∀ x ∈ l, x ∈ l') ∧ l'.length = l.length + k := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · refine ⟨l ++ [q + q], ?_, ?_, by simp⟩
      · simpa [pow_one, mul_two] using hl.concat_add hq hq
      · intro x hx; exact List.mem_append_left _ hx
    · obtain ⟨l1, hl1, hsub1, hlen1⟩ := ih hkpos
      refine ⟨l1 ++ [2 * (q * 2 ^ k)], ?_, ?_, by simp [hlen1]; omega⟩
      · have heq : 2 * (q * 2 ^ k) = q * 2 ^ (k + 1) := by ring
        simpa only [heq] using hl1.concat_double
      · intro x hx; exact List.mem_append_left _ (hsub1 x hx)

private lemma exists_chain_brauer_step {l : List ℕ} {m r q rem : ℕ} (hr : 1 ≤ r)
    (hl : IsAdditionChain l m) (hq : q ∈ l) (hrem : rem < 2 ^ r)
    (hpref : ∀ d : ℕ, 1 ≤ d → d < 2 ^ r → d ∈ l) :
    ∃ l' : List ℕ, IsAdditionChain l' (q * 2 ^ r + rem) ∧
      (∀ d : ℕ, 1 ≤ d → d < 2 ^ r → d ∈ l') ∧ l'.length ≤ l.length + r + 1 := by
  obtain ⟨l1, hl1, hsub1, hlen1⟩ := exists_chain_append_doublings hl hq r hr
  rcases Nat.eq_zero_or_pos rem with rfl | hrem_pos
  · exact ⟨l1, by simpa using hl1, fun d h1 h2 ↦ hsub1 d (hpref d h1 h2), by omega⟩
  · have hq2r : q * 2 ^ r ∈ l1 := hl1.getLast_eq ▸ List.getLast_mem hl1.ne_nil
    have hrem_mem : rem ∈ l1 := hsub1 rem (hpref rem hrem_pos hrem)
    refine ⟨l1 ++ [q * 2 ^ r + rem], hl1.concat_add hq2r hrem_mem, ?_, by simp [hlen1]⟩
    intro d h1 h2
    exact List.mem_append_left _ (hsub1 d (hpref d h1 h2))

private lemma exists_chain_brauer_pos {r : ℕ} (hr : 1 ≤ r) :
    ∀ t n : ℕ, 2 ^ (r * (t + 1)) ≤ n → n < 2 ^ (r * (t + 2)) →
      ∃ l : List ℕ, IsAdditionChain l n ∧ (∀ d : ℕ, 1 ≤ d → d < 2 ^ r → d ∈ l) ∧
        l.length - 1 ≤ (r + 1) * (t + 1) + 2 ^ r - 2 := by
  intro t
  induction t with
  | zero =>
    intro n hlo hhi
    have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
    have h2r_ge2 : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    let q := n / 2 ^ r
    let rem := n % 2 ^ r
    have hq_ge1 : 1 ≤ q := Nat.div_pos (by simpa using hlo) h2r_pos
    have hq_lt : q < 2 ^ r := by
      rw [Nat.div_lt_iff_lt_mul h2r_pos]
      have : 2 ^ r * 2 ^ r = 2 ^ (r * 2) := by rw [← pow_add, mul_two]
      simpa [this] using hhi
    have hrem_lt : rem < 2 ^ r := Nat.mod_lt n h2r_pos
    have hn_eq : q * 2 ^ r + rem = n := by
      simpa [mul_comm] using Nat.div_add_mod n (2 ^ r)
    have hiota := isAdditionChain_iotaChain (m := 2 ^ r - 1) (by omega)
    have hpref : ∀ d : ℕ, 1 ≤ d → d < 2 ^ r → d ∈ iotaChain (2 ^ r - 1) :=
      fun d h1 h2 ↦ mem_iotaChain_iff.mpr ⟨h1, by omega⟩
    obtain ⟨l', hl', hpref', hlen'⟩ :=
      exists_chain_brauer_step hr hiota (hpref q hq_ge1 hq_lt) hrem_lt hpref
    have hiota_len : (iotaChain (2 ^ r - 1)).length = 2 ^ r - 1 := by simp [iotaChain]
    rw [hn_eq] at hl'
    refine ⟨l', hl', hpref', ?_⟩
    rw [hiota_len] at hlen'
    omega
  | succ t ih =>
    intro n hlo hhi
    have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
    let q := n / 2 ^ r
    let rem := n % 2 ^ r
    have hq_lo : 2 ^ (r * (t + 1)) ≤ q := by
      rw [Nat.le_div_iff_mul_le h2r_pos, ← pow_add, show r * (t + 1) + r = r * (t + 2) by ring]
      exact hlo
    have hq_hi : q < 2 ^ (r * (t + 2)) := by
      rw [Nat.div_lt_iff_lt_mul h2r_pos, ← pow_add, show r * (t + 2) + r = r * (t + 3) by ring]
      exact hhi
    have hrem_lt : rem < 2 ^ r := Nat.mod_lt n h2r_pos
    have hn_eq : q * 2 ^ r + rem = n := by
      simpa [mul_comm] using Nat.div_add_mod n (2 ^ r)
    obtain ⟨l, hl, hpref, hlen⟩ := ih q hq_lo hq_hi
    have hq_mem : q ∈ l := hl.getLast_eq ▸ List.getLast_mem hl.ne_nil
    obtain ⟨l', hl', hpref', hlen'⟩ := exists_chain_brauer_step hr hl hq_mem hrem_lt hpref
    rw [hn_eq] at hl'
    refine ⟨l', hl', hpref', ?_⟩
    have hpos_l : 0 < l.length := hl.length_pos
    have hmul : (r + 1) * (t + 1 + 1) = (r + 1) * (t + 1) + (r + 1) := by ring
    have hlen_l : l.length - 1 ≤ (r + 1) * (t + 1) + 2 ^ r - 2 := hlen
    have hlen_l' : l'.length ≤ l.length + r + 1 := hlen'
    have h2r_ge2 : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    rw [hmul]
    omega

/-- **Brauer's 1939 finite upper bound**: for any `1 ≤ r`, `s : ℕ`, and `n` satisfying
`2 ^ (r * s) ≤ n < 2 ^ (r * (s + 1))`, we have `ℓ(n) ≤ (r + 1) * s + 2 ^ r - 2`. -/
theorem additionChainLength_le_brauer {r s n : ℕ} (hr : 1 ≤ r)
    (hlo : 2 ^ (r * s) ≤ n) (hhi : n < 2 ^ (r * (s + 1))) :
    additionChainLength n ≤ (r + 1) * s + 2 ^ r - 2 := by
  cases s with
  | zero =>
    have hn1 : 1 ≤ n := by simpa using hlo
    have hn_lt : n < 2 ^ r := by simpa using hhi
    have h := additionChainLength_le_of_isAdditionChain (isAdditionChain_iotaChain hn1)
    have hlen : (iotaChain n).length = n := by simp [iotaChain]
    rw [hlen] at h
    omega
  | succ t =>
    obtain ⟨l, hl, _, hlen⟩ := exists_chain_brauer_pos hr t n hlo hhi
    exact (additionChainLength_le_of_isAdditionChain hl).trans hlen

/-- **General asymptotic Brauer theorem (eventual offset form)**: any arithmetic function
`f : ℕ → ℕ` bounded below by `Real.logb 2 n` for `1 ≤ n` and satisfying an eventual base-`2^r`
Brauer upper bound `f n ≤ (r + 1) * s + C` for arbitrarily large `r` and all sufficiently large
`s` satisfies `f n / Real.logb 2 n → 1` as `n → ∞`. -/
theorem tendsto_div_logb_two_of_asymptotic_brauer_bound {f : ℕ → ℕ}
    (hlow : ∀ n : ℕ, 1 ≤ n → Real.logb 2 (n : ℝ) ≤ (f n : ℝ))
    (hupp : ∀ r₀ : ℕ, ∃ r ≥ r₀, ∃ S C : ℕ, ∀ s ≥ S, ∀ n : ℕ,
      2 ^ (r * s) ≤ n → n < 2 ^ (r * (s + 1)) → f n ≤ (r + 1) * s + C) :
    Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ) / Real.logb 2 (n : ℝ)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r0, hr0⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨r, hr_ge, S, C, hbound⟩ := hupp (r0 + 1)
  have hr_ge1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have h1_div_r : (1 : ℝ) / (r : ℝ) < ε / 2 := by
    have hr0_le : ((r0 + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
    have hr0_pos : (0 : ℝ) < ((r0 + 1 : ℕ) : ℝ) := by positivity
    calc (1 : ℝ) / (r : ℝ) ≤ (1 : ℝ) / ((r0 + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le hr0_pos hr0_le
      _ < ε / 2 := by simpa using hr0
  obtain ⟨K, hK⟩ := exists_nat_gt ((C : ℝ) / (ε / 2))
  refine ⟨max (2 ^ (r * max S 1)) (max (2 ^ r) (2 ^ K)), fun n hn ↦ ?_⟩
  have hn_rS : 2 ^ (r * max S 1) ≤ n := (le_max_left _ _).trans hn
  have hn_rest : max (2 ^ r) (2 ^ K) ≤ n := (le_max_right _ _).trans hn
  have hn_2r : 2 ^ r ≤ n := (le_max_left _ _).trans hn_rest
  have hn_2K : 2 ^ K ≤ n := (le_max_right _ _).trans hn_rest
  have h2_le_2r : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_ge1
  have hn2 : 2 ≤ n := h2_le_2r.trans hn_2r
  have hn1 : 1 ≤ n := by omega
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast hn2 : (2 : ℝ) ≤ (n : ℝ))
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hlog_geK : (K : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hcast : ((2 ^ K : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_2K
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ)) hcast
    simpa [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hC_div_log : (C : ℝ) / Real.logb 2 (n : ℝ) < ε / 2 := by
    have hgt : (C : ℝ) / (ε / 2) < Real.logb 2 (n : ℝ) := lt_of_lt_of_le hK hlog_geK
    rw [div_lt_iff₀ hlog_pos]
    have hmul := (div_lt_iff₀ (half_pos hε)).mp hgt
    linarith
  set s : ℕ := Nat.log 2 n / r
  have hrS_le_log : r * max S 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) hn_rS
  have hs_ge_max : max S 1 ≤ s :=
    (Nat.le_div_iff_mul_le hr_ge1).mpr (by simpa [mul_comm] using hrS_le_log)
  have hs_ge_S : S ≤ s := (le_max_left S 1).trans hs_ge_max
  have hrs_le : r * s ≤ Nat.log 2 n := Nat.mul_div_le (Nat.log 2 n) r
  have hlog_lt : Nat.log 2 n < r * (s + 1) := by
    have hmod : Nat.log 2 n % r < r := Nat.mod_lt (Nat.log 2 n) hr_ge1
    have hdiv : r * s + Nat.log 2 n % r = Nat.log 2 n := Nat.div_add_mod (Nat.log 2 n) r
    have hmul : r * (s + 1) = r * s + r := by ring
    omega
  have hlo_n : 2 ^ (r * s) ≤ n :=
    (Nat.pow_le_pow_right (by omega) hrs_le).trans (Nat.pow_log_le_self 2 (by omega))
  have hhi_n : n < 2 ^ (r * (s + 1)) :=
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hfn_nat : f n ≤ (r + 1) * s + C := hbound s hs_ge_S n hlo_n hhi_n
  have hfn_real : (f n : ℝ) ≤ ((r : ℝ) + 1) * (s : ℝ) + (C : ℝ) := by
    exact_mod_cast hfn_nat
  have hrs_real : (r : ℝ) * (s : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hnat : (r * s : ℕ) ≤ Nat.log 2 n := hrs_le
    have hcast : ((r * s : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hnat
    have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      simpa [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        using h2
    simpa [Nat.cast_mul] using hcast.trans hlog_le
  have hs_le : (s : ℝ) ≤ Real.logb 2 (n : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hr_pos]
    linarith
  have hlow_div : 1 ≤ (f n : ℝ) / Real.logb 2 (n : ℝ) := by
    rw [one_le_div hlog_pos]
    exact hlow n hn1
  have hupp_div : (f n : ℝ) / Real.logb 2 (n : ℝ) < 1 + ε := by
    have hstep1 : ((r : ℝ) + 1) * (s : ℝ) ≤
        (1 + 1 / (r : ℝ)) * Real.logb 2 (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hs_le (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1)
      have hid : ((r : ℝ) + 1) * (Real.logb 2 (n : ℝ) / (r : ℝ)) =
          (1 + 1 / (r : ℝ)) * Real.logb 2 (n : ℝ) := by
        field_simp
      rwa [hid] at hmul
    have hstep2 : (f n : ℝ) / Real.logb 2 (n : ℝ) ≤
        1 + 1 / (r : ℝ) + (C : ℝ) / Real.logb 2 (n : ℝ) := by
      rw [div_le_iff₀ hlog_pos]
      have hcomb : (f n : ℝ) ≤
          (1 + 1 / (r : ℝ)) * Real.logb 2 (n : ℝ) + (C : ℝ) := by linarith
      have hid : (1 + 1 / (r : ℝ) + (C : ℝ) / Real.logb 2 (n : ℝ)) *
          Real.logb 2 (n : ℝ) =
          (1 + 1 / (r : ℝ)) * Real.logb 2 (n : ℝ) + (C : ℝ) := by
        have hne : Real.logb 2 (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
        field_simp
      linarith
    linarith
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- **General Brauer-type asymptotic theorem**: any arithmetic function `f : ℕ → ℕ` bounded below
by `log₂(n)` for `1 ≤ n` and satisfying Brauer's base-`2^r` upper bound
`f(n) ≤ (r + 1) * s + 2 ^ r - 2` on `[2^(r*s), 2^(r*(s+1)))` satisfies `f(n) / log₂(n) → 1`
as `n → ∞`. -/
theorem tendsto_div_logb_two_of_brauer_bound {f : ℕ → ℕ}
    (hlow : ∀ n : ℕ, 1 ≤ n → Real.logb 2 (n : ℝ) ≤ (f n : ℝ))
    (hupp : ∀ r s n : ℕ, 1 ≤ r → 1 ≤ s → 2 ^ (r * s) ≤ n → n < 2 ^ (r * (s + 1)) →
      f n ≤ (r + 1) * s + 2 ^ r - 2) :
    Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ) / Real.logb 2 (n : ℝ)) Filter.atTop (nhds 1) :=
  tendsto_div_logb_two_of_asymptotic_brauer_bound hlow fun r₀ ↦
    ⟨max r₀ 1, le_max_left _ _, 1, 2 ^ max r₀ 1, fun s hs n hlo hhi ↦
      (hupp (max r₀ 1) s n (le_max_right _ _) hs hlo hhi).trans (Nat.sub_le _ 2)⟩

/-- **Brauer's 1939 asymptotic theorem**: `additionChainLength n / Real.logb 2 n → 1` as
`n → ∞`. -/
theorem tendsto_additionChainLength_div_logb_two :
    Filter.Tendsto (fun n : ℕ ↦ (additionChainLength n : ℝ) / Real.logb 2 (n : ℝ))
      Filter.atTop (nhds 1) :=
  tendsto_div_logb_two_of_brauer_bound
    (fun _ hn ↦ logb_two_le_additionChainLength hn)
    (fun _ _ _ hr _ hlo hhi ↦ additionChainLength_le_brauer hr hlo hhi)

/-! ### 3. Small Exact Values and the Scholz–Brauer Inequality -/

/-- Exact addition chain length of `3`: `ℓ(3) = 2`. -/
@[simp, grind =]
theorem additionChainLength_three : additionChainLength 3 = 2 := by
  have hpop : (3 : ℕ).popcount = 2 := by
    simpa using popcount_two_pow_sub_one 2
  rw [additionChainLength_of_popcount_eq_two hpop]
  have hlog : Nat.log 2 3 = 1 := by
    exact (Nat.log_eq_iff (Or.inl (by decide))).mpr (by decide)
  omega

/-- Exact addition chain length of `4`: `ℓ(4) = 2`. -/
@[simp, grind =]
theorem additionChainLength_four : additionChainLength 4 = 2 := by
  simpa using additionChainLength_two_pow 2

/-- Exact addition chain length of `7`: `ℓ(7) = 4`. -/
@[simp, grind =]
theorem additionChainLength_seven : additionChainLength 7 = 4 := by
  have hpop : (7 : ℕ).popcount = 3 := by
    simpa using popcount_two_pow_sub_one 3
  rw [additionChainLength_of_popcount_eq_three hpop]
  have hlog : Nat.log 2 7 = 2 := by
    exact (Nat.log_eq_iff (Or.inl (by decide))).mpr (by decide)
  omega

/-- Exact addition chain length of `15`: `ℓ(15) = 5` (the smallest integer where the binary-method
upper bound `⌊log₂(15)⌋ + s₂(15) - 1 = 6` is not sharp). -/
@[simp, grind =]
theorem additionChainLength_fifteen : additionChainLength 15 = 5 := by
  have hpop : (15 : ℕ).popcount = 4 := by
    simpa using popcount_two_pow_sub_one 4
  have hlog : Nat.log 2 15 = 3 := by
    exact (Nat.log_eq_iff (Or.inl (by decide))).mpr (by decide)
  have hlo : 5 ≤ additionChainLength 15 := by
    have := natLog_two_add_two_le_additionChainLength_of_three_le_popcount (n := 15) (by omega)
    omega
  have hup : additionChainLength 15 ≤ 5 := by
    have hmul : additionChainLength (3 * 5) ≤ additionChainLength 3 + additionChainLength 5 :=
      additionChainLength_mul_le (by omega) (by omega)
    have h5 : additionChainLength 5 ≤ 3 := by
      have hpop5 : (5 : ℕ).popcount = 2 := by
        rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, popcount_two_mul_add_one,
          show (2 : ℕ) = 2 * 1 from rfl, popcount_two_mul, popcount_one]
      have hlog5 : Nat.log 2 5 = 2 :=
        (Nat.log_eq_iff (Or.inl (by decide))).mpr (by decide)
      have := additionChainLength_le_natLog_add_popcount_sub_one (n := 5) (by omega)
      omega
    rw [show 3 * 5 = 15 from rfl, additionChainLength_three] at hmul
    omega
  omega

/-- The **Scholz–Brauer inequality** at `n : ℕ`:
`additionChainLength (2 ^ n - 1) ≤ n + additionChainLength n - 1`. -/
def scholzBrauerInequality (n : ℕ) : Prop :=
  additionChainLength (2 ^ n - 1) ≤ n + additionChainLength n - 1

/-- Definitional equality for `scholzBrauerInequality`. -/
theorem scholzBrauerInequality_def (n : ℕ) :
    scholzBrauerInequality n =
      (additionChainLength (2 ^ n - 1) ≤ n + additionChainLength n - 1) := by
  rfl

/-- Characterization of `scholzBrauerInequality`. -/
@[simp]
theorem scholzBrauerInequality_iff {n : ℕ} :
    scholzBrauerInequality n ↔
      additionChainLength (2 ^ n - 1) ≤ n + additionChainLength n - 1 :=
  Iff.rfl

/-- The Scholz–Brauer inequality holds at `n = 1`. -/
theorem scholzBrauer_one : scholzBrauerInequality 1 := by
  simp

/-- The Scholz–Brauer inequality holds at `n = 2`. -/
theorem scholzBrauer_two : scholzBrauerInequality 2 := by
  simp

/-- The Scholz–Brauer inequality holds at `n = 3`. -/
theorem scholzBrauer_three : scholzBrauerInequality 3 := by
  simp

/-- The Scholz–Brauer inequality holds at `n = 4`. -/
theorem scholzBrauer_four : scholzBrauerInequality 4 := by
  simp

end Papers.arxiv_2403_20073

end
