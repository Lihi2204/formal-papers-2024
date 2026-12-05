module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Golan, Arseny M. Shur, "Expected
   Density of Random Minimizers", arXiv:2410.16968, https://arxiv.org/abs/2410.16968. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16968.HorizontalAsymptotics

import PaperLib.Combinatorics.Words.PrimitiveCount
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Small-Alphabet Horizontal Sign Transitions ($w \le k$)

Formalizes the exact single-threshold phase transitions for binary ($\sigma = 2$, threshold
$w = 17$) and decimal ($\sigma = 10$, threshold $w = 30$) alphabets, combining finite-range
certified `primCount` sign checks with the analytic asymptotic tail of `deltaDev_bigw_bounds`,
from Section 3.3 of Shay Golan and Arseny M. Shur, *Expected Density of Random Minimizers*
(`arXiv:2410.16968v1`, `CC BY 4.0`), under standard Lean axioms.

## Main declarations

- **Asymptotic tail negativity**: `deltaDev_two_neg_of_ge`, `deltaDev_ten_neg_of_ge`.
- **Certified deviation sign laws**: `devFormula_two_pos_of_lt`, `devFormula_two_neg_of_ge`,
  `devFormula_ten_pos_of_lt`, `devFormula_ten_neg_of_ge`.
- **Exact single-threshold theorems**:
  `densityFactor_binary_threshold`, `densityFactor_decimal_threshold`.

## Source correspondence

Corresponds to `arxiv.tex` (Section 3.3, lines 599–666,
`arXiv:2410.16968v1`): `\label{r:transit}`, and `\label{tbl:10ary}`.

## Formalization Notes

None for these transition statements.
-/

public section

namespace Papers.arxiv_2410_16968

section SharpSmallAlphabetTransitions

/-- Analytic tail negativity for binary alphabets ($\sigma = 2$): $\Delta_2(w) < 0$ for all
$w \ge 54$. -/
theorem deltaDev_two_neg_of_ge {w : ℕ} (hw : 54 ≤ w) : deltaDev 2 w < 0 := by
  have hhi := (deltaDev_bigw_bounds (σ := 2) (w := w) (by decide) (by omega)).2
  have hcp : deltaConstPrime 2 = 3 / 16 := by
    rw [deltaConstPrime_def, deltaY1_def, deltaZConst_def]; norm_num
  rw [hcp] at hhi
  have hw_q : (54 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  have hneg : (((2 : ℚ) * (2 : ℚ) + 6 - (3 / 16 : ℚ) * (w : ℚ)) /
      (((w : ℚ) + 1) * ((w : ℚ) + 2))) * (2 : ℚ) ^ (w - 1) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by positivity)) (by positivity)
  exact hhi.trans hneg

/-- Analytic tail negativity for decimal alphabets ($\sigma = 10$): $\Delta_{10}(w) < 0$ for all
$w \ge 29$. -/
theorem deltaDev_ten_neg_of_ge {w : ℕ} (hw : 29 ≤ w) : deltaDev 10 w < 0 := by
  have hhi := (deltaDev_bigw_bounds (σ := 10) (w := w) (by decide) (by omega)).2
  have hcp : deltaConstPrime 10 = 148499 / 162000 := by
    rw [deltaConstPrime_def, deltaY1_def, deltaZConst_def]; norm_num
  rw [hcp] at hhi
  have hw_q : (29 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  have hneg : (((2 : ℚ) * (10 : ℚ) + 6 - (148499 / 162000 : ℚ) * (w : ℚ)) /
      (((w : ℚ) + 1) * ((w : ℚ) + 2))) * (10 : ℚ) ^ (w - 1) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by positivity)) (by positivity)
  exact hhi.trans hneg

private def checkDivisible (L : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => (L % ((n + 2) * (n + 3)) == 0) && checkDivisible L n

private lemma dvd_of_checkDivisible {L j n : ℕ} (h : checkDivisible L n = true)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) : (j + 1) * (j + 2) ∣ L := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkDivisible, Bool.and_eq_true, beq_iff_eq] at h
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · exact Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 (by omega)

private def sumProperNatRev (p : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | _ :: _, 0, acc => acc
  | x :: xs, q + 1, acc =>
    sumProperNatRev p xs q (if p % (q + 1) == 0 then acc + x else acc)

private def tildeDeltaPosNeg (σ j : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, posAcc, negAcc => (posAcc, negAcc)
  | _, _, [], posAcc, negAcc => (posAcc, negAcc)
  | p + 1, powσ, x :: xs, posAcc, negAcc =>
    let q := p + 1
    let a := (j + 2) * σ + 2 * q
    let b := 2 * q * σ + j
    if b ≤ a then
      tildeDeltaPosNeg σ j p (powσ * σ) xs (posAcc + x * powσ * (a - b)) negAcc
    else
      tildeDeltaPosNeg σ j p (powσ * σ) xs posAcc (negAcc + x * powσ * (b - a))

private def checkDevSignsNatLoop (σ L thresh : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | rem + 1, j, powσj2, rev, posAcc, negAcc =>
    let pair : ℕ × ℕ := match rev with
      | [] => (0, 0)
      | pj1 :: rev_le_j => tildeDeltaPosNeg σ j j 1 rev_le_j 0 (j * pj1)
    let mult := L / ((j + 1) * (j + 2))
    let pos' := posAcc + mult * pair.1
    let neg' := negAcc + mult * pair.2
    let pj2 : ℕ := powσj2 - sumProperNatRev (j + 2) rev (j + 1) 0
    let ok : Bool := Nat.blt 0 pj2 && if j + 1 < thresh then neg' < pos' else pos' < neg'
    ok && checkDevSignsNatLoop σ L thresh rem (j + 1) (powσj2 * σ) (pj2 :: rev) pos' neg'

private def checkDevSigns (σ thresh W L : ℕ) : Bool :=
  (0 < L) && checkDivisible L (W - 1) &&
    checkDevSignsNatLoop σ L thresh (W - 1) 1 (σ * σ * σ) [σ * σ - σ, σ] 0 0

private lemma checkDevSigns_ten_30 :
    checkDevSigns 10 30 30 72201776446800 = true := by decide

private lemma checkDevSigns_two_54 :
    checkDevSigns 2 17 54 164249358725037825439200 = true := by decide

private lemma primCount_sub_filter (σ : ℕ) {p : ℕ} (hp1 : 1 ≤ p) :
    List.primCount σ p =
      (σ : ℤ) ^ p - ∑ d ∈ (Finset.Icc 1 (p - 1)).filter (· ∣ p), List.primCount σ d := by
  have hsum := List.sum_card_primitiveWords_divisors (α := Fin σ) (n := p) hp1
  rw [Fintype.card_fin, ← Nat.insert_self_properDivisors (by omega),
    Finset.sum_insert Nat.self_notMem_properDivisors] at hsum
  have hz : ((List.primitiveWords (Fin σ) p).card : ℤ) +
      ∑ d ∈ p.properDivisors, ((List.primitiveWords (Fin σ) d).card : ℤ) = (σ : ℤ) ^ p := by
    exact_mod_cast hsum
  have hp_eq : ((List.primitiveWords (Fin σ) p).card : ℤ) = List.primCount σ p := by
    have h := List.card_primitiveWords_eq_primCount (α := Fin σ) (p := p) hp1
    rwa [Fintype.card_fin] at h
  have hd_eq : ∑ d ∈ p.properDivisors, ((List.primitiveWords (Fin σ) d).card : ℤ) =
      ∑ d ∈ p.properDivisors, List.primCount σ d :=
    Finset.sum_congr rfl fun d hd ↦ by
      have h := List.card_primitiveWords_eq_primCount (α := Fin σ)
        (Nat.pos_of_mem_properDivisors hd)
      rwa [Fintype.card_fin] at h
  have hset : (Finset.Icc 1 (p - 1)).filter (· ∣ p) = p.properDivisors := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_properDivisors]
    exact ⟨fun ⟨⟨_, h2⟩, hd⟩ ↦ ⟨hd, by omega⟩,
      fun ⟨hd, hlt⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hp1, by omega⟩, hd⟩⟩
  rw [hp_eq, hd_eq] at hz
  rw [hset]; linarith

private lemma primCount_nonneg (σ p : ℕ) (hp1 : 1 ≤ p) : 0 ≤ List.primCount σ p := by
  have h := List.card_primitiveWords_eq_primCount (α := Fin σ) (p := p) hp1
  rw [Fintype.card_fin] at h; omega

private lemma sumProperNatRev_spec (σ : ℕ) :
    ∀ (k : ℕ) (xs : List ℕ) (p acc : ℕ), xs.length = k →
      (∀ i : ℕ, i < k → ((xs[i]?.getD 0 : ℕ) : ℤ) = List.primCount σ (k - i)) →
      (sumProperNatRev p xs k acc : ℤ) =
        (acc : ℤ) + ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ p), List.primCount σ d := by
  intro k
  induction k with
  | zero =>
    intro xs p acc hlen _
    cases xs with
    | nil => simp [sumProperNatRev]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro xs p acc hlen hinv
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [sumProperNatRev]
      have hx : (x : ℤ) = List.primCount σ (k + 1) := by
        simpa using hinv 0 (by omega)
      have hxs_len : xs.length = k := by simp only [List.length_cons] at hlen; omega
      have hxs_inv : ∀ i < k, ((xs[i]?.getD 0 : ℕ) : ℤ) = List.primCount σ (k - i) := fun i hi ↦ by
        have h := hinv (i + 1) (by omega)
        simpa [show k + 1 - (i + 1) = k - i by omega] using h
      by_cases hdvd : (k + 1) ∣ p
      · have hmod : (p % (k + 1) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)
        have hset : (Finset.Icc 1 (k + 1)).filter (· ∣ p) =
            insert (k + 1) ((Finset.Icc 1 k).filter (· ∣ p)) := by
          ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
          exact ⟨fun ⟨⟨h1, h2⟩, hd⟩ ↦ (eq_or_lt_of_le h2).imp id fun _ ↦ ⟨⟨h1, by omega⟩, hd⟩,
            fun h ↦ h.elim (fun heq ↦ ⟨⟨by omega, by omega⟩, heq ▸ hdvd⟩)
              fun ⟨⟨h1, h2⟩, hd⟩ ↦ ⟨⟨h1, by omega⟩, hd⟩⟩
        rw [hmod, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ih xs p (acc + x) hxs_len hxs_inv, hset,
          Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
        push_cast; rw [hx]; ring
      · have hmod : (p % (k + 1) == 0) = false :=
          beq_false_of_ne fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
        have hset : (Finset.Icc 1 (k + 1)).filter (· ∣ p) =
            (Finset.Icc 1 k).filter (· ∣ p) := by
          ext d; simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨⟨h1, h2⟩, hd⟩ ↦
            ⟨⟨h1, by by_contra hc; exact hdvd ((show d = k + 1 by omega) ▸ hd)⟩, hd⟩,
            fun ⟨⟨h1, h2⟩, hd⟩ ↦ ⟨⟨h1, by omega⟩, hd⟩⟩
        rw [hmod, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
          ih xs p acc hxs_len hxs_inv, hset]

private lemma tildeDeltaPosNeg_spec (σ j : ℕ) :
    ∀ (k : ℕ) (xs : List ℕ) (powσ posAcc negAcc : ℕ), xs.length = k →
      (∀ i : ℕ, i < k → ((xs[i]?.getD 0 : ℕ) : ℤ) = List.primCount σ (k - i)) →
      ((tildeDeltaPosNeg σ j k powσ xs posAcc negAcc).1 : ℚ) -
          ((tildeDeltaPosNeg σ j k powσ xs posAcc negAcc).2 : ℚ) =
        (posAcc : ℚ) - (negAcc : ℚ) +
          ∑ p ∈ Finset.Icc 1 k, (List.primCount σ p : ℚ) * ((powσ : ℚ) * (σ : ℚ) ^ (k - p)) *
            (((j : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (j : ℚ) + 2 * (p : ℚ)) := by
  intro k
  induction k with
  | zero =>
    intro xs powσ posAcc negAcc hlen _
    cases xs with
    | nil => simp [tildeDeltaPosNeg]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro xs powσ posAcc negAcc hlen hinv
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have hx : (x : ℤ) = List.primCount σ (k + 1) := by
        simpa using hinv 0 (by omega)
      have hxs_len : xs.length = k := by simp only [List.length_cons] at hlen; omega
      have hxs_inv : ∀ i < k, ((xs[i]?.getD 0 : ℕ) : ℤ) = List.primCount σ (k - i) := fun i hi ↦ by
        have h := hinv (i + 1) (by omega)
        simpa [show k + 1 - (i + 1) = k - i by omega] using h
      simp only [tildeDeltaPosNeg]
      set a := (j + 2) * σ + 2 * (k + 1)
      set b := 2 * (k + 1) * σ + j
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsum_congr :
          ∑ p ∈ Finset.Icc 1 k, (List.primCount σ p : ℚ) *
              (((powσ * σ : ℕ) : ℚ) * (σ : ℚ) ^ (k - p)) *
              (((j : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (j : ℚ) + 2 * (p : ℚ)) =
            ∑ p ∈ Finset.Icc 1 k, (List.primCount σ p : ℚ) *
              ((powσ : ℚ) * (σ : ℚ) ^ (k + 1 - p)) *
              (((j : ℚ) - 2 * (p : ℚ) + 2) * (σ : ℚ) - (j : ℚ) + 2 * (p : ℚ)) :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hpk : p ≤ k := (Finset.mem_Icc.mp hp).2
          have hpow : (σ : ℚ) ^ (k + 1 - p) = (σ : ℚ) * (σ : ℚ) ^ (k - p) := by
            rw [← pow_succ']; congr 1; omega
          push_cast; rw [hpow]; ring
      have hx_q : (x : ℚ) = (List.primCount σ (k + 1) : ℚ) := by exact_mod_cast hx
      by_cases hba : b ≤ a
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hba h),
          ih xs (powσ * σ) (posAcc + x * powσ * (a - b)) negAcc hxs_len hxs_inv,
          hIcc, Finset.sum_insert (by simp), hsum_congr]
        push_cast [Nat.cast_sub hba]; rw [hx_q]
        dsimp [a, b]; simp only [Nat.sub_self, pow_zero, mul_one]; push_cast; ring
      · have hab : a ≤ b := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hba),
          ih xs (powσ * σ) posAcc (negAcc + x * powσ * (b - a)) hxs_len hxs_inv,
          hIcc, Finset.sum_insert (by simp), hsum_congr]
        push_cast [Nat.cast_sub hab]; rw [hx_q]
        dsimp [a, b]; simp only [Nat.sub_self, pow_zero, mul_one]; push_cast; ring

private lemma checkDevSigns_sound {σ thresh W L : ℕ} (hσ1 : 1 ≤ σ) (hW : 2 ≤ W)
    (hok : checkDevSigns σ thresh W L = true) :
    ∀ w, 2 ≤ w → w ≤ W →
      (w < thresh → 0 < devFormula σ w) ∧ (thresh ≤ w → devFormula σ w < 0) := by
  simp only [checkDevSigns, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hL_pos, hdvd_all⟩, hloop_ok⟩
  have hL_q : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL_pos
  have hloop : ∀ (rem j powσj2 : ℕ) (rev : List ℕ) (posAcc negAcc : ℕ),
      1 ≤ j → j + rem = W → powσj2 = σ ^ (j + 2) → rev.length = j + 1 →
      (∀ i < j + 1, ((rev[i]?.getD 0 : ℕ) : ℤ) = List.primCount σ (j + 1 - i)) →
      (posAcc : ℚ) - (negAcc : ℚ) = (L : ℚ) * devFormula σ j →
      checkDevSignsNatLoop σ L thresh rem j powσj2 rev posAcc negAcc = true →
      ∀ w, j + 1 ≤ w → w ≤ W →
        (w < thresh → 0 < devFormula σ w) ∧ (thresh ≤ w → devFormula σ w < 0) := by
    intro rem
    induction rem with
    | zero => intro j _ _ _ _ _ _ hjW _ _ _ _ _ w hw1; omega
    | succ rem ih =>
      intro j powσj2 rev posAcc negAcc hj1 hjW hpow hlen hinv hacc hstep w hw1 hw2
      cases rev with
      | nil => simp at hlen
      | cons pj1 rev_le_j =>
        simp only [checkDevSignsNatLoop, Bool.and_eq_true, Nat.blt_eq] at hstep
        rcases hstep with ⟨⟨hpj2_pos, hok_head⟩, hok_tail⟩
        have hrev_len : rev_le_j.length = j := by simp only [List.length_cons] at hlen; omega
        have hrev_inv : ∀ i < j, ((rev_le_j[i]?.getD 0 : ℕ) : ℤ) = List.primCount σ (j - i) :=
          fun i hi ↦ by
            have h := hinv (i + 1) (by omega)
            simpa [show j + 1 - (i + 1) = j - i by omega] using h
        have hpj1_eq : (pj1 : ℤ) = List.primCount σ (j + 1) := by
          simpa using hinv 0 (by omega)
        have htd_eq : ((tildeDeltaPosNeg σ j j 1 rev_le_j 0 (j * pj1)).1 : ℚ) -
            ((tildeDeltaPosNeg σ j j 1 rev_le_j 0 (j * pj1)).2 : ℚ) = tildeDelta σ j := by
          rw [tildeDeltaPosNeg_spec σ j j rev_le_j 1 0 (j * pj1) hrev_len hrev_inv, tildeDelta_def]
          have hpj1_q : (pj1 : ℚ) = (List.primCount σ (j + 1) : ℚ) := by exact_mod_cast hpj1_eq
          push_cast; rw [hpj1_q]
          simp only [one_mul, zero_sub]
          congr 1; ring
        set mult := L / ((j + 1) * (j + 2))
        set pair := tildeDeltaPosNeg σ j j 1 rev_le_j 0 (j * pj1)
        set pos' := posAcc + mult * pair.1
        set neg' := negAcc + mult * pair.2
        have hdvd : (j + 1) * (j + 2) ∣ L := dvd_of_checkDivisible hdvd_all hj1 (by omega)
        have hmult_q : (mult : ℚ) = (L : ℚ) / (((j : ℚ) + 1) * ((j : ℚ) + 2)) := by
          have hd_ne : ((j : ℚ) + 1) * ((j : ℚ) + 2) ≠ 0 := by positivity
          rw [eq_div_iff hd_ne]
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hacc' : (pos' : ℚ) - (neg' : ℚ) = (L : ℚ) * devFormula σ (j + 1) := by
          have hstep_eq := deltaDev_eq_tildeDelta_div (σ := σ) hσ1 j
          rw [deltaDev_def] at hstep_eq
          dsimp [pos', neg']
          push_cast
          have hsub : ((posAcc : ℚ) + (mult : ℚ) * (pair.1 : ℚ)) -
              ((negAcc : ℚ) + (mult : ℚ) * (pair.2 : ℚ)) =
              ((posAcc : ℚ) - (negAcc : ℚ)) + (mult : ℚ) * ((pair.1 : ℚ) - (pair.2 : ℚ)) := by ring
          rw [hsub, hacc, hmult_q, htd_eq, div_mul_eq_mul_div, mul_div_assoc, ← hstep_eq]; ring
        have hpj2_sum : (sumProperNatRev (j + 2) (pj1 :: rev_le_j) (j + 1) 0 : ℤ) =
            ∑ d ∈ (Finset.Icc 1 (j + 1)).filter (· ∣ j + 2), List.primCount σ d := by
          simpa using sumProperNatRev_spec σ (j + 1) (pj1 :: rev_le_j) (j + 2) 0 hlen hinv
        have hpj2_le : sumProperNatRev (j + 2) (pj1 :: rev_le_j) (j + 1) 0 ≤ powσj2 := by
          have hnn := primCount_nonneg σ (j + 2) (by omega)
          have hsub := primCount_sub_filter σ (p := j + 2) (by omega)
          rw [show j + 2 - 1 = j + 1 by omega] at hsub
          have hle_z : (sumProperNatRev (j + 2) (pj1 :: rev_le_j) (j + 1) 0 : ℤ) ≤
              ((powσj2 : ℕ) : ℤ) := by
            rw [hpj2_sum, hpow]; push_cast; linarith
          exact_mod_cast hle_z
        set pj2 := powσj2 - sumProperNatRev (j + 2) (pj1 :: rev_le_j) (j + 1) 0
        have hpj2_eq : (pj2 : ℤ) = List.primCount σ (j + 2) := by
          have hsub := primCount_sub_filter σ (p := j + 2) (by omega)
          rw [show j + 2 - 1 = j + 1 by omega] at hsub
          have hcast_pj2 : (pj2 : ℤ) = ((powσj2 : ℕ) : ℤ) -
              (sumProperNatRev (j + 2) (pj1 :: rev_le_j) (j + 1) 0 : ℤ) :=
            Nat.cast_sub hpj2_le
          rw [hcast_pj2, hpow, hpj2_sum]; push_cast; linarith
        have hlen_next : (pj2 :: pj1 :: rev_le_j).length = j + 2 := by
          simp only [List.length_cons] at hlen ⊢; omega
        have hinv_next : ∀ i < j + 2,
            (((pj2 :: pj1 :: rev_le_j)[i]?.getD 0 : ℕ) : ℤ) = List.primCount σ (j + 2 - i) := by
          intro i hi
          cases i with
          | zero => simpa using hpj2_eq
          | succ i =>
            have h := hinv i (by omega)
            simpa [show j + 2 - (i + 1) = j + 1 - i by omega] using h
        rcases eq_or_lt_of_le hw1 with rfl | hlt
        · constructor
          · intro hlt_th
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt_th h), decide_eq_true_eq] at hok_head
            have hpos_q : (0 : ℚ) < (pos' : ℚ) - (neg' : ℚ) := by
              have : (neg' : ℚ) < (pos' : ℚ) := by exact_mod_cast hok_head
              linarith
            rw [hacc'] at hpos_q; exact pos_of_mul_pos_right hpos_q hL_q.le
          · intro hge_th
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hge_th)),
              decide_eq_true_eq] at hok_head
            have hneg_q : (pos' : ℚ) - (neg' : ℚ) < 0 := by
              have : (pos' : ℚ) < (neg' : ℚ) := by exact_mod_cast hok_head
              linarith
            rw [hacc'] at hneg_q; exact neg_of_mul_neg_right hneg_q hL_q.le
        · exact ih (j + 1) (powσj2 * σ) (pj2 :: pj1 :: rev_le_j) pos' neg' (by omega) (by omega)
            (by rw [hpow, ← pow_succ]) hlen_next hinv_next hacc' hok_tail w hlt hw2
  refine hloop (W - 1) 1 (σ * σ * σ) [σ * σ - σ, σ] 0 0 le_rfl (by omega)
    (by ring) rfl (fun i hi ↦ ?_) (by simp) hloop_ok
  rcases i with _ | _ | i
  · have h2 : ((σ * σ - σ : ℕ) : ℤ) = List.primCount σ 2 := by
      have hsub := primCount_sub_filter σ (p := 2) (by decide)
      have hp1 : List.primCount σ 1 = (σ : ℤ) := by
        simp [List.primCount_one]
      have hset : (Finset.Icc 1 1).filter (· ∣ 2) = {1} := by decide
      rw [hset, Finset.sum_singleton, hp1] at hsub
      have hle : σ ≤ σ * σ := Nat.le_mul_self σ
      rw [Nat.cast_sub hle]; push_cast; linarith
    simp [h2]
  · have h1 : List.primCount σ 1 = (σ : ℤ) := by simp [List.primCount_one]
    simp [h1]
  · omega

/-- Strict positivity of `devFormula 2 w` for $2 \le w < 17$. -/
theorem devFormula_two_pos_of_lt {w : ℕ} (hw2 : 2 ≤ w) (hw17 : w < 17) :
    0 < devFormula 2 w :=
  (checkDevSigns_sound (by decide) (by decide) checkDevSigns_two_54 w hw2 (by omega)).1 hw17

/-- Strict negativity of `devFormula 2 w` for all $w \ge 17$. -/
theorem devFormula_two_neg_of_ge {w : ℕ} (hw : 17 ≤ w) : devFormula 2 w < 0 := by
  by_cases hw54 : w ≤ 54
  · exact (checkDevSigns_sound (by decide) (by decide) checkDevSigns_two_54 w
      (by omega) hw54).2 hw
  · have h54 : devFormula 2 54 < 0 :=
      (checkDevSigns_sound (by decide) (by decide) checkDevSigns_two_54 54
        (by decide) le_rfl).2 (by decide)
    have hind : ∀ m : ℕ, devFormula 2 (54 + m) < 0 := fun m ↦ by
      induction m with
      | zero => exact h54
      | succ m ih =>
        have hstep := deltaDev_two_neg_of_ge (w := 54 + m) (by omega)
        rw [deltaDev_def] at hstep
        rw [show 54 + (m + 1) = (54 + m) + 1 by omega]; linarith
    simpa [show 54 + (w - 54) = w by omega] using hind (w - 54)

/-- Strict positivity of `devFormula 10 w` for $2 \le w < 30$. -/
theorem devFormula_ten_pos_of_lt {w : ℕ} (hw2 : 2 ≤ w) (hw30 : w < 30) :
    0 < devFormula 10 w :=
  (checkDevSigns_sound (by decide) (by decide) checkDevSigns_ten_30 w hw2 (by omega)).1 hw30

/-- Strict negativity of `devFormula 10 w` for all $w \ge 30$. -/
theorem devFormula_ten_neg_of_ge {w : ℕ} (hw : 30 ≤ w) : devFormula 10 w < 0 := by
  have h30 : devFormula 10 30 < 0 :=
    (checkDevSigns_sound (by decide) (by decide) checkDevSigns_ten_30 30
      (by decide) le_rfl).2 (by decide)
  have hind : ∀ m : ℕ, devFormula 10 (30 + m) < 0 := fun m ↦ by
    induction m with
    | zero => exact h30
    | succ m ih =>
      have hstep := deltaDev_ten_neg_of_ge (w := 30 + m) (by omega)
      rw [deltaDev_def] at hstep
      rw [show 30 + (m + 1) = (30 + m) + 1 by omega]; linarith
  simpa [show 30 + (w - 30) = w by omega] using hind (w - 30)

/-- Exact single-threshold law for binary alphabets ($\sigma = 2$, $1 \le w \le k$):
if $w < 17$ then $\mathcal{DFR}_2(k, w) \ge 2$ (with strict inequality for $2 \le w < 17$), and if
$w \ge 17$ then $\mathcal{DFR}_2(k, w) < 2$. -/
theorem densityFactor_binary_threshold {k w : ℕ} (hw1 : 1 ≤ w) (hwk : w ≤ k) :
    (w < 17 → 2 ≤ densityFactor 2 k w) ∧
      (2 ≤ w → w < 17 → 2 < densityFactor 2 k w) ∧
      (17 ≤ w → densityFactor 2 k w < 2) := by
  have hpos_part : 2 ≤ w → w < 17 → 2 < densityFactor 2 k w := fun hw2 hw17 ↦ by
    have hd := devFormula_two_pos_of_lt hw2 hw17
    rw [densityFactor_eq_two_add (by decide) hw1 hwk]
    have : (0 : ℚ) < ((w : ℚ) + 1) * devFormula 2 w / (2 : ℚ) ^ (w + k) := by positivity
    linarith
  refine ⟨fun hw17 ↦ ?_, hpos_part, fun hw17 ↦ ?_⟩
  · rcases eq_or_lt_of_le hw1 with rfl | hw2
    · rw [densityFactor_one (by decide)]
    · exact (hpos_part hw2 hw17).le
  · have hd := devFormula_two_neg_of_ge hw17
    rw [densityFactor_eq_two_add (by decide) hw1 hwk]
    have : ((w : ℚ) + 1) * devFormula 2 w / (2 : ℚ) ^ (w + k) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hd) (by positivity)
    linarith

/-- Exact single-threshold law for decimal alphabets ($\sigma = 10$, $1 \le w \le k$):
if $w < 30$ then $\mathcal{DFR}_{10}(k, w) \ge 2$ (with strict inequality for $2 \le w < 30$), and
if $w \ge 30$ then $\mathcal{DFR}_{10}(k, w) < 2$. -/
theorem densityFactor_decimal_threshold {k w : ℕ} (hw1 : 1 ≤ w) (hwk : w ≤ k) :
    (w < 30 → 2 ≤ densityFactor 10 k w) ∧
      (2 ≤ w → w < 30 → 2 < densityFactor 10 k w) ∧
      (30 ≤ w → densityFactor 10 k w < 2) := by
  have hpos_part : 2 ≤ w → w < 30 → 2 < densityFactor 10 k w := fun hw2 hw30 ↦ by
    have hd := devFormula_ten_pos_of_lt hw2 hw30
    rw [densityFactor_eq_two_add (by decide) hw1 hwk]
    have : (0 : ℚ) < ((w : ℚ) + 1) * devFormula 10 w / (10 : ℚ) ^ (w + k) := by positivity
    linarith
  refine ⟨fun hw30 ↦ ?_, hpos_part, fun hw30 ↦ ?_⟩
  · rcases eq_or_lt_of_le hw1 with rfl | hw2
    · rw [densityFactor_one (by decide)]
    · exact (hpos_part hw2 hw30).le
  · have hd := devFormula_ten_neg_of_ge hw30
    rw [densityFactor_eq_two_add (by decide) hw1 hwk]
    have : ((w : ℚ) + 1) * devFormula 10 w / (10 : ℚ) ^ (w + k) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hd) (by positivity)
    linarith

end SharpSmallAlphabetTransitions

end Papers.arxiv_2410_16968
