module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A. Pavan,
   "Regularized Unconstrained Weakly Submodular Maximization", arXiv:2408.04620,
   https://arxiv.org/abs/2408.04620, DOI: https://doi.org/10.1145/3627673.3679651. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04620.AlgorithmUP
public import Papers.arxiv_2408_04620.AlgorithmUPQuery
public import Papers.arxiv_2408_04620.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weakly Submodular Refutations of Algorithm 1 (`UP`) Claims

This module constructs an explicit 6-element weakly submodular instance (`ce6`, exact
submodularity ratio `γ = 1/2`, error threshold `ε = 1/10`) satisfying all standing hypotheses of
Yanhui Zhu, Samik Basu, and A. Pavan, *Regularized Unconstrained Weakly Submodular Maximization*
(`arXiv:2408.04620`), and proves unconditional, `sorry`-free disproofs under standard Lean axioms
of the following compiled claims across **every** valid execution `IsUPExecution`:

* **Theorem 1 (`th:unconstrained`, `main.tex:825-830`)** (`not_theorem_unconstrained`),
* **Theorem 2 (`th:unconstrained-approx`, `main.tex:1172-1180`)**
  (`not_theorem_unconstrained_approx`, `not_theorem_unconstrained_approx_zero`),
* **Lemma 2 (`lem:marginal-gain`, `main.tex:886-892`)** (`not_lemma_marginal_gain`),
* **Lemma 3 (`lem:f-Si`, `main.tex:913-921`, corrected index `c(v_s)`)** (`not_lemma_f_Si`),
* **Lemma 8 (`lem:unconstrained-h_St`, `main.tex:1107-1115`)** (`not_lemma_unconstrained_h_St`).

Submodular (`γ = 1`) refutations of literal Lemma 2 and unrestricted Corollary 7 live in
`Papers.arxiv_2408_04620.CounterexamplesSubmodular`.

## Main results

* `ce6_standing_hypotheses_witness`: standing-hypothesis non-vacuity witness for `ce6`.
* `not_theorem_unconstrained`: refutation of Theorem 1 (`th:unconstrained`).
* `not_theorem_unconstrained_approx`: refutation of Theorem 2 (`th:unconstrained-approx`, `δ > 0`).
* `not_theorem_unconstrained_approx_zero`: refutation of Theorem 2 at `δ = 0`.
* `not_lemma_marginal_gain`: refutation of Lemma 2 (`lem:marginal-gain`) for weakly submodular `f`.
* `not_lemma_f_Si`: refutation of Lemma 3 (`lem:f-Si`) for weakly submodular `f`.
* `not_lemma_unconstrained_h_St`: refutation of Lemma 8 (`lem:unconstrained-h_St`).
-/

public section

namespace Papers.arxiv_2408_04620

open Cslib.Algorithms.Lean.Submodular

/-! ## 6-Element Weakly Submodular Instance (`γ = 1/2`, `ε = 1/10`) -/

private def ce6Table (d1 d2 : Bool) (a b : ℕ) : ℕ :=
  if d2 then
    if d1 then 35000
    else if a == 0 then 25000 else 35000
  else if d1 then
    match a with
    | 0 => match b with | 0 => 10000 | 1 => 18000 | _ => 20040
    | 1 => match b with | 0 => 10000 | 1 => 24500 | _ => 34500
    | _ => match b with | 0 => 10000 | 1 => 24500 | _ => 35000
  else
    match a with
    | 0 => match b with | 0 => 0     | 1 => 10    | _ => 20
    | 1 => match b with | 0 => 10000 | 1 => 17500 | _ => 20000
    | _ => match b with | 0 => 10000 | 1 => 24500 | _ => 35000

private def ce6D1 (S : Finset (Fin 6)) : Bool := decide ((0 : Fin 6) ∈ S)
private def ce6D2 (S : Finset (Fin 6)) : Bool := decide ((1 : Fin 6) ∈ S)
private def ce6A (S : Finset (Fin 6)) : ℕ :=
  (if (2 : Fin 6) ∈ S then 1 else 0) + (if (3 : Fin 6) ∈ S then 1 else 0)
private def ce6B (S : Finset (Fin 6)) : ℕ :=
  (if (4 : Fin 6) ∈ S then 1 else 0) + (if (5 : Fin 6) ∈ S then 1 else 0)

private def ce6FNat (S : Finset (Fin 6)) : ℕ :=
  ce6Table (ce6D1 S) (ce6D2 S) (ce6A S) (ce6B S)

private def ce6F (S : Finset (Fin 6)) : ℝ := (ce6FNat S : ℝ)

private def ce6WNat : Fin 6 → ℕ := ![90, 35000, 100, 110, 15, 16]

private def ce6W (x : Fin 6) : ℝ := (ce6WNat x : ℝ)

private def ce6Opt : Finset (Fin 6) := {2, 3, 4, 5}

private theorem ce6A_le_two (S : Finset (Fin 6)) : ce6A S ≤ 2 := by
  unfold ce6A; split_ifs <;> omega

private theorem ce6B_le_two (S : Finset (Fin 6)) : ce6B S ≤ 2 := by
  unfold ce6B; split_ifs <;> omega

private theorem ce6Table_mono_d1 :
    ∀ (d1 d2 : Bool) (a b : Fin 3), ce6Table d1 d2 a.val b.val ≤ ce6Table true d2 a.val b.val := by
  decide

private theorem ce6Table_mono_d2 :
    ∀ (d1 d2 : Bool) (a b : Fin 3), ce6Table d1 d2 a.val b.val ≤ ce6Table d1 true a.val b.val := by
  decide

private theorem ce6Table_mono_a :
    ∀ (d1 d2 : Bool) (a : Fin 2) (b : Fin 3),
      ce6Table d1 d2 a.val b.val ≤ ce6Table d1 d2 (a.val + 1) b.val := by
  decide

private theorem ce6Table_mono_b :
    ∀ (d1 d2 : Bool) (a : Fin 3) (b : Fin 2),
      ce6Table d1 d2 a.val b.val ≤ ce6Table d1 d2 a.val (b.val + 1) := by
  decide

private theorem ce6Table_mono (d1 d2 d1' d2' : Bool) {a a' b b' : ℕ}
    (hd1 : d1 = true → d1' = true) (hd2 : d2 = true → d2' = true)
    (ha : a ≤ a') (ha' : a' ≤ 2) (hb : b ≤ b') (hb' : b' ≤ 2) :
    ce6Table d1 d2 a b ≤ ce6Table d1' d2' a' b' := by
  have h1 : ce6Table d1 d2 a b ≤ ce6Table d1' d2 a b := by
    cases hd1' : d1'
    · cases hd1'' : d1
      · exact le_rfl
      · exact absurd (hd1 hd1'') (by simp [hd1'])
    · exact ce6Table_mono_d1 d1 d2 ⟨a, by omega⟩ ⟨b, by omega⟩
  have h2 : ce6Table d1' d2 a b ≤ ce6Table d1' d2' a b := by
    cases hd2' : d2'
    · cases hd2'' : d2
      · exact le_rfl
      · exact absurd (hd2 hd2'') (by simp [hd2'])
    · exact ce6Table_mono_d2 d1' d2 ⟨a, by omega⟩ ⟨b, by omega⟩
  have h3 : ce6Table d1' d2' a b ≤ ce6Table d1' d2' a' b := by
    have hstep : ∀ k ≤ 2, a ≤ k → ce6Table d1' d2' a b ≤ ce6Table d1' d2' k b := by
      intro k hk hak
      induction k with
      | zero =>
        have ha0 : a = 0 := by omega
        rw [ha0]
      | succ k ihk =>
        rcases eq_or_lt_of_le hak with rfl | hlt
        · exact le_rfl
        · exact (ihk (by omega) (by omega)).trans
            (ce6Table_mono_a d1' d2' ⟨k, by omega⟩ ⟨b, by omega⟩)
    exact hstep a' ha' ha
  have h4 : ce6Table d1' d2' a' b ≤ ce6Table d1' d2' a' b' := by
    have hstep : ∀ k ≤ 2, b ≤ k → ce6Table d1' d2' a' b ≤ ce6Table d1' d2' a' k := by
      intro k hk hbk
      induction k with
      | zero =>
        have hb0 : b = 0 := by omega
        rw [hb0]
      | succ k ihk =>
        rcases eq_or_lt_of_le hbk with rfl | hlt
        · exact le_rfl
        · exact (ihk (by omega) (by omega)).trans
            (ce6Table_mono_b d1' d2' ⟨a', by omega⟩ ⟨k, by omega⟩)
    exact hstep b' hb' hb
  omega

private theorem ce6_ind_mono {S T : Finset (Fin 6)} (hST : S ⊆ T) (x : Fin 6) :
    (if x ∈ S then 1 else 0) ≤ (if x ∈ T then 1 else 0) := by
  by_cases h : x ∈ S
  · simp [h, hST h]
  · simp [h]

private theorem ce6FNat_mono {S T : Finset (Fin 6)} (hST : S ⊆ T) : ce6FNat S ≤ ce6FNat T := by
  refine ce6Table_mono (ce6D1 S) (ce6D2 S) (ce6D1 T) (ce6D2 T) ?_ ?_ ?_ (ce6A_le_two T)
    ?_ (ce6B_le_two T)
  · intro h; simp only [ce6D1, decide_eq_true_eq] at h ⊢; exact hST h
  · intro h; simp only [ce6D2, decide_eq_true_eq] at h ⊢; exact hST h
  · unfold ce6A; exact Nat.add_le_add (ce6_ind_mono hST 2) (ce6_ind_mono hST 3)
  · unfold ce6B; exact Nat.add_le_add (ce6_ind_mono hST 4) (ce6_ind_mono hST 5)

private theorem ce6F_monotone : Monotone ce6F := fun _ _ hST =>
  Nat.cast_le.mpr (ce6FNat_mono hST)

private def ce6WsCheck (d1 d2 d1' d2' : Bool) (a a' b b' : Fin 3) : Bool :=
  if (!d1 || d1') && (!d2 || d2') && decide (a.val ≤ a'.val) && decide (b.val ≤ b'.val) then
    let base := ce6Table d1 d2 a.val b.val
    let Δ0 := if !d1 && d1' then ce6Table true d2 a.val b.val - base else 0
    let Δ1 := if !d2 && d2' then ce6Table d1 true a.val b.val - base else 0
    let Δa := if a.val < a'.val then
      (a'.val - a.val) * (ce6Table d1 d2 (a.val + 1) b.val - base) else 0
    let Δb := if b.val < b'.val then
      (b'.val - b.val) * (ce6Table d1 d2 a.val (b.val + 1) - base) else 0
    decide (ce6Table d1' d2' a'.val b'.val - base ≤ 2 * (Δ0 + Δ1 + Δa + Δb))
  else true

private theorem ce6WsCheck_true (d1 d2 d1' d2' : Bool) :
    ∀ a a' b b' : Fin 3, ce6WsCheck d1 d2 d1' d2' a a' b b' = true := by
  cases d1 <;> cases d2 <;> cases d1' <;> cases d2' <;> decide

private theorem ce6FNat_insert_0 {S : Finset (Fin 6)} (h0 : (0 : Fin 6) ∉ S) :
    ce6FNat (insert 0 S) = ce6Table true (ce6D2 S) (ce6A S) (ce6B S) := by
  have hd1 : ce6D1 (insert 0 S) = true := by simp [ce6D1]
  have hd2 : ce6D2 (insert 0 S) = ce6D2 S := by simp [ce6D2]
  have ha : ce6A (insert 0 S) = ce6A S := by simp [ce6A]
  have hb : ce6B (insert 0 S) = ce6B S := by simp [ce6B]
  have _ := h0
  simp only [ce6FNat, hd1, hd2, ha, hb]

private theorem ce6FNat_insert_1 {S : Finset (Fin 6)} (h1 : (1 : Fin 6) ∉ S) :
    ce6FNat (insert 1 S) = ce6Table (ce6D1 S) true (ce6A S) (ce6B S) := by
  have hd1 : ce6D1 (insert 1 S) = ce6D1 S := by simp [ce6D1]
  have hd2 : ce6D2 (insert 1 S) = true := by simp [ce6D2]
  have ha : ce6A (insert 1 S) = ce6A S := by simp [ce6A]
  have hb : ce6B (insert 1 S) = ce6B S := by simp [ce6B]
  have _ := h1
  simp only [ce6FNat, hd1, hd2, ha, hb]

private theorem ce6FNat_insert_2 {S : Finset (Fin 6)} (h2 : (2 : Fin 6) ∉ S) :
    ce6FNat (insert 2 S) = ce6Table (ce6D1 S) (ce6D2 S) (ce6A S + 1) (ce6B S) := by
  have hd1 : ce6D1 (insert 2 S) = ce6D1 S := by simp [ce6D1]
  have hd2 : ce6D2 (insert 2 S) = ce6D2 S := by simp [ce6D2]
  have ha : ce6A (insert 2 S) = ce6A S + 1 := by simp [ce6A, h2]; omega
  have hb : ce6B (insert 2 S) = ce6B S := by simp [ce6B]
  simp only [ce6FNat, hd1, hd2, ha, hb]

private theorem ce6FNat_insert_3 {S : Finset (Fin 6)} (h3 : (3 : Fin 6) ∉ S) :
    ce6FNat (insert 3 S) = ce6Table (ce6D1 S) (ce6D2 S) (ce6A S + 1) (ce6B S) := by
  have hd1 : ce6D1 (insert 3 S) = ce6D1 S := by simp [ce6D1]
  have hd2 : ce6D2 (insert 3 S) = ce6D2 S := by simp [ce6D2]
  have ha : ce6A (insert 3 S) = ce6A S + 1 := by simp [ce6A, h3]
  have hb : ce6B (insert 3 S) = ce6B S := by simp [ce6B]
  simp only [ce6FNat, hd1, hd2, ha, hb]

private theorem ce6FNat_insert_4 {S : Finset (Fin 6)} (h4 : (4 : Fin 6) ∉ S) :
    ce6FNat (insert 4 S) = ce6Table (ce6D1 S) (ce6D2 S) (ce6A S) (ce6B S + 1) := by
  have hd1 : ce6D1 (insert 4 S) = ce6D1 S := by simp [ce6D1]
  have hd2 : ce6D2 (insert 4 S) = ce6D2 S := by simp [ce6D2]
  have ha : ce6A (insert 4 S) = ce6A S := by simp [ce6A]
  have hb : ce6B (insert 4 S) = ce6B S + 1 := by simp [ce6B, h4]; omega
  simp only [ce6FNat, hd1, hd2, ha, hb]

private theorem ce6FNat_insert_5 {S : Finset (Fin 6)} (h5 : (5 : Fin 6) ∉ S) :
    ce6FNat (insert 5 S) = ce6Table (ce6D1 S) (ce6D2 S) (ce6A S) (ce6B S + 1) := by
  have hd1 : ce6D1 (insert 5 S) = ce6D1 S := by simp [ce6D1]
  have hd2 : ce6D2 (insert 5 S) = ce6D2 S := by simp [ce6D2]
  have ha : ce6A (insert 5 S) = ce6A S := by simp [ce6A]
  have hb : ce6B (insert 5 S) = ce6B S + 1 := by simp [ce6B, h5]
  simp only [ce6FNat, hd1, hd2, ha, hb]

private theorem ce6F_weaklySubmodular : IsWeaklySubmodular ce6F (1 / 2) := by
  rw [isWeaklySubmodular_iff]
  intro S T hST
  have hsum_nat : ce6FNat T - ce6FNat S ≤
      2 * ∑ u ∈ T \ S, (ce6FNat (insert u S) - ce6FNat S) := by
    have hfilt : T \ S = (Finset.univ : Finset (Fin 6)).filter (· ∈ T \ S) := by ext x; simp
    rw [hfilt, Finset.sum_filter, Fin.sum_univ_six]
    set d1 := ce6D1 S
    set d2 := ce6D2 S
    set d1' := ce6D1 T
    set d2' := ce6D2 T
    set a := ce6A S
    set a' := ce6A T
    set b := ce6B S
    set b' := ce6B T
    have ha_le : a ≤ a' := Nat.add_le_add (ce6_ind_mono hST 2) (ce6_ind_mono hST 3)
    have hb_le : b ≤ b' := Nat.add_le_add (ce6_ind_mono hST 4) (ce6_ind_mono hST 5)
    have hd1_imp : (!d1 || d1') = true := by
      by_cases h : (0 : Fin 6) ∈ S
      · simp [d1, d1', ce6D1, h, hST h]
      · simp [d1, ce6D1, h]
    have hd2_imp : (!d2 || d2') = true := by
      by_cases h : (1 : Fin 6) ∈ S
      · simp [d2, d2', ce6D2, h, hST h]
      · simp [d2, ce6D2, h]
    have hchk := ce6WsCheck_true d1 d2 d1' d2'
      ⟨a, Nat.lt_succ_of_le (ce6A_le_two S)⟩ ⟨a', Nat.lt_succ_of_le (ce6A_le_two T)⟩
      ⟨b, Nat.lt_succ_of_le (ce6B_le_two S)⟩ ⟨b', Nat.lt_succ_of_le (ce6B_le_two T)⟩
    unfold ce6WsCheck at hchk
    simp only [hd1_imp, hd2_imp, ha_le, hb_le, decide_true, Bool.and_self, ↓reduceIte,
      decide_eq_true_eq] at hchk
    have ht0 : (if (0 : Fin 6) ∈ T \ S then ce6FNat (insert 0 S) - ce6FNat S else 0) =
        (if !d1 && d1' then ce6Table true d2 a b - ce6Table d1 d2 a b else 0) := by
      by_cases h0S : (0 : Fin 6) ∈ S <;> by_cases h0T : (0 : Fin 6) ∈ T
      · simp [d1, d1', ce6D1, h0S, h0T]
      · exact absurd (hST h0S) h0T
      · simp only [Finset.mem_sdiff, h0T, h0S, not_false_eq_true, and_self, ↓reduceIte,
          ce6FNat_insert_0 h0S]
        have hcond : (!d1 && d1') = true := by simp [d1, d1', ce6D1, h0S, h0T]
        simp only [hcond, ↓reduceIte]; rfl
      · simp [d1, d1', ce6D1, h0S, h0T]
    have ht1 : (if (1 : Fin 6) ∈ T \ S then ce6FNat (insert 1 S) - ce6FNat S else 0) =
        (if !d2 && d2' then ce6Table d1 true a b - ce6Table d1 d2 a b else 0) := by
      by_cases h1S : (1 : Fin 6) ∈ S <;> by_cases h1T : (1 : Fin 6) ∈ T
      · simp [d2, d2', ce6D2, h1S, h1T]
      · exact absurd (hST h1S) h1T
      · simp only [Finset.mem_sdiff, h1T, h1S, not_false_eq_true, and_self, ↓reduceIte,
          ce6FNat_insert_1 h1S]
        have hcond : (!d2 && d2') = true := by simp [d2, d2', ce6D2, h1S, h1T]
        simp only [hcond, ↓reduceIte]; rfl
      · simp [d2, d2', ce6D2, h1S, h1T]
    have hta : (if (2 : Fin 6) ∈ T \ S then ce6FNat (insert 2 S) - ce6FNat S else 0) +
        (if (3 : Fin 6) ∈ T \ S then ce6FNat (insert 3 S) - ce6FNat S else 0) =
        if a < a' then (a' - a) * (ce6Table d1 d2 (a + 1) b - ce6Table d1 d2 a b) else 0 := by
      by_cases h2S : (2 : Fin 6) ∈ S <;> by_cases h2T : (2 : Fin 6) ∈ T <;>
        by_cases h3S : (3 : Fin 6) ∈ S <;> by_cases h3T : (3 : Fin 6) ∈ T
      · simp [a, a', ce6A, h2S, h2T, h3S, h3T]
      · exact absurd (hST h3S) h3T
      · simp only [Finset.mem_sdiff, h2S, h3T, h3S, not_true_eq_false, not_false_eq_true,
          and_false, and_self, ↓reduceIte, zero_add, ce6FNat_insert_3 h3S]
        have ha1 : ce6A S = 1 := by simp [ce6A, h2S, h3S]
        have ha'2 : ce6A T = 2 := by simp [ce6A, h2T, h3T]
        simp only [a, a', ha1, ha'2, ce6FNat, d1, d2, b]
        norm_num
      · simp [a, a', ce6A, h2S, h2T, h3S, h3T]
      · exact absurd (hST h2S) h2T
      · exact absurd (hST h2S) h2T
      · exact absurd (hST h2S) h2T
      · exact absurd (hST h2S) h2T
      · simp only [Finset.mem_sdiff, h2T, h2S, h3S, not_true_eq_false, not_false_eq_true,
          and_false, and_self, ↓reduceIte, add_zero, ce6FNat_insert_2 h2S]
        have ha1 : ce6A S = 1 := by simp [ce6A, h2S, h3S]
        have ha'2 : ce6A T = 2 := by simp [ce6A, h2T, h3T]
        simp only [a, a', ha1, ha'2, ce6FNat, d1, d2, b]
        norm_num
      · exact absurd (hST h3S) h3T
      · simp only [Finset.mem_sdiff, h2T, h2S, h3T, h3S, not_false_eq_true, and_self, ↓reduceIte,
          ce6FNat_insert_2 h2S, ce6FNat_insert_3 h3S]
        have ha0 : ce6A S = 0 := by simp [ce6A, h2S, h3S]
        have ha'2 : ce6A T = 2 := by simp [ce6A, h2T, h3T]
        simp only [a, a', ha0, ha'2, ce6FNat, d1, d2, b]
        norm_num; ring
      · simp only [Finset.mem_sdiff, h2T, h2S, h3T, not_false_eq_true, false_and, and_self,
          ↓reduceIte, add_zero, ce6FNat_insert_2 h2S]
        have ha0 : ce6A S = 0 := by simp [ce6A, h2S, h3S]
        have ha'1 : ce6A T = 1 := by simp [ce6A, h2T, h3T]
        simp only [a, a', ha0, ha'1, ce6FNat, d1, d2, b]
        norm_num
      · simp [a, a', ce6A, h2S, h2T, h3S, h3T]
      · exact absurd (hST h3S) h3T
      · simp only [Finset.mem_sdiff, h2T, h3T, h3S, not_false_eq_true, false_and, and_self,
          ↓reduceIte, zero_add, ce6FNat_insert_3 h3S]
        have ha0 : ce6A S = 0 := by simp [ce6A, h2S, h3S]
        have ha'1 : ce6A T = 1 := by simp [ce6A, h2T, h3T]
        simp only [a, a', ha0, ha'1, ce6FNat, d1, d2, b]
        norm_num
      · simp [a, a', ce6A, h2S, h2T, h3S, h3T]
    have htb : (if (4 : Fin 6) ∈ T \ S then ce6FNat (insert 4 S) - ce6FNat S else 0) +
        (if (5 : Fin 6) ∈ T \ S then ce6FNat (insert 5 S) - ce6FNat S else 0) =
        if b < b' then (b' - b) * (ce6Table d1 d2 a (b + 1) - ce6Table d1 d2 a b) else 0 := by
      by_cases h4S : (4 : Fin 6) ∈ S <;> by_cases h4T : (4 : Fin 6) ∈ T <;>
        by_cases h5S : (5 : Fin 6) ∈ S <;> by_cases h5T : (5 : Fin 6) ∈ T
      · simp [b, b', ce6B, h4S, h4T, h5S, h5T]
      · exact absurd (hST h5S) h5T
      · simp only [Finset.mem_sdiff, h4S, h5T, h5S, not_true_eq_false, not_false_eq_true,
          and_false, and_self, ↓reduceIte, zero_add, ce6FNat_insert_5 h5S]
        have hb1 : ce6B S = 1 := by simp [ce6B, h4S, h5S]
        have hb'2 : ce6B T = 2 := by simp [ce6B, h4T, h5T]
        simp only [b, b', hb1, hb'2, ce6FNat, d1, d2, a]
        norm_num
      · simp [b, b', ce6B, h4S, h4T, h5S, h5T]
      · exact absurd (hST h4S) h4T
      · exact absurd (hST h4S) h4T
      · exact absurd (hST h4S) h4T
      · exact absurd (hST h4S) h4T
      · simp only [Finset.mem_sdiff, h4T, h4S, h5S, not_true_eq_false, not_false_eq_true,
          and_false, and_self, ↓reduceIte, add_zero, ce6FNat_insert_4 h4S]
        have hb1 : ce6B S = 1 := by simp [ce6B, h4S, h5S]
        have hb'2 : ce6B T = 2 := by simp [ce6B, h4T, h5T]
        simp only [b, b', hb1, hb'2, ce6FNat, d1, d2, a]
        norm_num
      · exact absurd (hST h5S) h5T
      · simp only [Finset.mem_sdiff, h4T, h4S, h5T, h5S, not_false_eq_true, and_self, ↓reduceIte,
          ce6FNat_insert_4 h4S, ce6FNat_insert_5 h5S]
        have hb0 : ce6B S = 0 := by simp [ce6B, h4S, h5S]
        have hb'2 : ce6B T = 2 := by simp [ce6B, h4T, h5T]
        simp only [b, b', hb0, hb'2, ce6FNat, d1, d2, a]
        norm_num; ring
      · simp only [Finset.mem_sdiff, h4T, h4S, h5T, not_false_eq_true, false_and, and_self,
          ↓reduceIte, add_zero, ce6FNat_insert_4 h4S]
        have hb0 : ce6B S = 0 := by simp [ce6B, h4S, h5S]
        have hb'1 : ce6B T = 1 := by simp [ce6B, h4T, h5T]
        simp only [b, b', hb0, hb'1, ce6FNat, d1, d2, a]
        norm_num
      · simp [b, b', ce6B, h4S, h4T, h5S, h5T]
      · exact absurd (hST h5S) h5T
      · simp only [Finset.mem_sdiff, h4T, h5T, h5S, not_false_eq_true, false_and, and_self,
          ↓reduceIte, zero_add, ce6FNat_insert_5 h5S]
        have hb0 : ce6B S = 0 := by simp [ce6B, h4S, h5S]
        have hb'1 : ce6B T = 1 := by simp [ce6B, h4T, h5T]
        simp only [b, b', hb0, hb'1, ce6FNat, d1, d2, a]
        norm_num
      · simp [b, b', ce6B, h4S, h4T, h5S, h5T]
    have hTS_eq : ce6FNat T - ce6FNat S = ce6Table d1' d2' a' b' - ce6Table d1 d2 a b := rfl
    rw [hTS_eq]
    omega
  have hcast : ((ce6FNat T - ce6FNat S : ℕ) : ℝ) = ce6F T - ce6F S := by
    rw [Nat.cast_sub (ce6FNat_mono hST)]; rfl
  have hsum_cast : ((∑ u ∈ T \ S, (ce6FNat (insert u S) - ce6FNat S) : ℕ) : ℝ) =
      ∑ u ∈ T \ S, marginalGain ce6F S u := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Nat.cast_sub (ce6FNat_mono (Finset.subset_insert u S))]
    rfl
  have hreal : ((ce6FNat T - ce6FNat S : ℕ) : ℝ) ≤
      2 * ((∑ u ∈ T \ S, (ce6FNat (insert u S) - ce6FNat S) : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  rw [hcast, hsum_cast] at hreal
  linarith

private theorem ce6F_exact_ratio : ∀ γ > (1 / 2 : ℝ), ¬IsWeaklySubmodular ce6F γ := by
  intro γ hγ hws
  have hsub : (∅ : Finset (Fin 6)) ⊆ ({0, 4, 5} : Finset (Fin 6)) := Finset.empty_subset _
  have h1 := (isWeaklySubmodular_iff.mp hws) hsub
  have hf0 : ce6F ∅ = 0 := by norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
  have hfT : ce6F ({0, 4, 5} : Finset (Fin 6)) = 20040 := by
    norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
  have hf0s : ce6F ({0} : Finset (Fin 6)) = 10000 := by
    norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
  have hf4s : ce6F ({4} : Finset (Fin 6)) = 10 := by
    norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
  have hf5s : ce6F ({5} : Finset (Fin 6)) = 10 := by
    norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
  have hsum : ∑ u ∈ ({0, 4, 5} : Finset (Fin 6)) \ ∅, marginalGain ce6F ∅ u = 10020 := by
    rw [Finset.sdiff_empty, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [marginalGain_eq_sub]
    change (ce6F {0} - ce6F ∅) + ((ce6F {4} - ce6F ∅) + (ce6F {5} - ce6F ∅)) = 10020
    rw [hf0, hf0s, hf4s, hf5s]
    norm_num
  rw [hfT, hf0, hsum] at h1
  linarith

private def ce6MinCost (d1 d2 : Bool) (a b : ℕ) : ℕ :=
  (if d1 then 90 else 0) + (if d2 then 35000 else 0) +
  (match a with | 0 => 0 | 1 => 100 | _ => 210) +
  (match b with | 0 => 0 | 1 => 15 | _ => 31)

private theorem ce6Table_le_opt_add_minCost :
    ∀ (d1 d2 : Bool) (a b : Fin 3),
      ce6Table d1 d2 a.val b.val ≤ 34759 + ce6MinCost d1 d2 a.val b.val := by
  decide

private theorem ce6W_opt : modularCost ce6W ce6Opt = 241 := by
  rw [modularCost_eq_sum]
  unfold ce6Opt
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [ce6W, ce6WNat]

private theorem ce6F_opt : ce6F ce6Opt = 35000 := by
  norm_num [ce6F, ce6FNat, ce6Opt, ce6D1, ce6D2, ce6A, ce6B, ce6Table]

private theorem ce6Opt_isOptimal : IsOptimalSet ce6F ce6W ce6Opt := by
  rw [isOptimalSet_iff]
  intro S
  have hcost_S : (ce6MinCost (ce6D1 S) (ce6D2 S) (ce6A S) (ce6B S) : ℝ) ≤ modularCost ce6W S := by
    have hfilt : S = (Finset.univ : Finset (Fin 6)).filter (· ∈ S) := by ext x; simp
    have hsum_eq : modularCost ce6W S =
        (if (0 : Fin 6) ∈ S then (90 : ℝ) else 0) +
        (if (1 : Fin 6) ∈ S then 35000 else 0) +
        (if (2 : Fin 6) ∈ S then 100 else 0) +
        (if (3 : Fin 6) ∈ S then 110 else 0) +
        (if (4 : Fin 6) ∈ S then 15 else 0) +
        (if (5 : Fin 6) ∈ S then 16 else 0) := by
      rw [modularCost_eq_sum]
      conv_lhs => rw [hfilt]
      rw [Finset.sum_filter, Fin.sum_univ_six]
      simp [ce6W, ce6WNat]
    rw [hsum_eq]
    have h0 : ((if ce6D1 S then 90 else 0 : ℕ) : ℝ) = if (0 : Fin 6) ∈ S then 90 else 0 := by
      by_cases h : (0 : Fin 6) ∈ S <;> simp [ce6D1, h]
    have h1 : ((if ce6D2 S then 35000 else 0 : ℕ) : ℝ) = if (1 : Fin 6) ∈ S then 35000 else 0 := by
      by_cases h : (1 : Fin 6) ∈ S <;> simp [ce6D2, h]
    have ha : ((match ce6A S with | 0 => 0 | 1 => 100 | _ => 210 : ℕ) : ℝ) ≤
        (if (2 : Fin 6) ∈ S then (100 : ℝ) else 0) + (if (3 : Fin 6) ∈ S then 110 else 0) := by
      by_cases h2 : (2 : Fin 6) ∈ S <;> by_cases h3 : (3 : Fin 6) ∈ S <;>
        simp [ce6A, h2, h3] <;> norm_num
    have hb : ((match ce6B S with | 0 => 0 | 1 => 15 | _ => 31 : ℕ) : ℝ) ≤
        (if (4 : Fin 6) ∈ S then (15 : ℝ) else 0) + (if (5 : Fin 6) ∈ S then 16 else 0) := by
      by_cases h4 : (4 : Fin 6) ∈ S <;> by_cases h5 : (5 : Fin 6) ∈ S <;>
        simp [ce6B, h4, h5] <;> norm_num
    unfold ce6MinCost
    simp only [Nat.cast_add, h0, h1]
    linarith
  have hbound_nat := ce6Table_le_opt_add_minCost (ce6D1 S) (ce6D2 S)
    ⟨ce6A S, Nat.lt_succ_of_le (ce6A_le_two S)⟩ ⟨ce6B S, Nat.lt_succ_of_le (ce6B_le_two S)⟩
  have hbound_real : ce6F S ≤ 34759 + (ce6MinCost (ce6D1 S) (ce6D2 S) (ce6A S) (ce6B S) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hbound_nat
    simpa only [ce6F, ce6FNat, Nat.cast_add, Nat.cast_ofNat] using h
  rw [profit_eq_sub, profit_eq_sub, ce6F_opt, ce6W_opt]
  linarith

/-! ### Exact Unique Execution Trace of Algorithm 1 on `ce6` -/

private noncomputable def ce6Shift (c0 : ℝ) (S : Finset (Fin 6)) : ℝ := ce6F S + c0

private theorem ce6_upEvalLimit_ge_one : (1 : ℝ) ≤ upEvalLimit 6 (1 / 2) (1 / 10) := by
  rw [le_upEvalLimit_iff (by norm_num : (0 : ℝ) < 1 / 10)]
  have hexp_le : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
    have h1 := Real.add_one_le_exp (-(1 / 10 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 10 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hlt : Real.exp (1 / 10 : ℝ) < (6 : ℝ) / ((1 / 2 : ℝ) * (1 / 10 : ℝ)) := by
    have : (6 : ℝ) / ((1 / 2 : ℝ) * (1 / 10 : ℝ)) = 120 := by norm_num
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) hlt
  rw [Real.log_exp] at hlog
  linarith

private theorem ce6F_sing_0 : ce6F {0} = 10000 := by
  norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
private theorem ce6F_sing_1 : ce6F {1} = 25000 := by
  norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
private theorem ce6F_sing_2 : ce6F {2} = 10000 := by
  norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
private theorem ce6F_sing_3 : ce6F {3} = 10000 := by
  norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
private theorem ce6F_sing_4 : ce6F {4} = 10 := by
  norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
private theorem ce6F_sing_5 : ce6F {5} = 10 := by
  norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
private theorem ce6F_empty : ce6F ∅ = 0 := by
  norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
private theorem ce6F_02 : ce6F {2, 0} = 10000 := by
  norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
private theorem ce6F_03 : ce6F {3, 0} = 10000 := by
  norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
private theorem ce6F_01 : ce6F {1, 0} = 35000 := by
  norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
private theorem ce6F_014 : ce6F {4, 1, 0} = 35000 := by
  norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]
private theorem ce6F_015 : ce6F {5, 1, 0} = 35000 := by
  norm_num [ce6F, ce6FNat, ce6D1, ce6D2, ce6A, ce6B, ce6Table]

private theorem ce6Shift_density_eq (c0 : ℝ) (S : Finset (Fin 6)) (e : Fin 6) :
    density (ce6Shift c0) ce6W S e = density ce6F ce6W S e := by
  rw [density_eq_sub_div, density_eq_sub_div]
  unfold ce6Shift
  ring

private noncomputable def ce6S0 (c0 : ℝ) : UPState (Fin 6) :=
  upInitState (ce6Shift c0) ce6W Finset.univ

private noncomputable def ce6S1 (c0 : ℝ) : UPState (Fin 6) :=
  let s := ce6S0 c0
  { curSet := insert 0 s.curSet
    active := (upFilteredActive (1 / 2) s).erase 0
    key := s.key
    evalCount := Function.update s.evalCount 0 (s.evalCount 0 + 1)
    accepted := s.accepted ++ [⟨0, s.key 0, s.curSet⟩]
    removedLow := s.removedLow ∪ upLowEntries (1 / 2) s
    evicted := s.evicted
    lastEvalSet := Function.update s.lastEvalSet 0 s.curSet }

private noncomputable def ce6S2 (c0 : ℝ) : UPState (Fin 6) :=
  let s := ce6S1 c0
  { curSet := s.curSet
    active := upFilteredActive (1 / 2) s
    key := Function.update s.key 2 (density (ce6Shift c0) ce6W s.curSet 2)
    evalCount := Function.update s.evalCount 2 (s.evalCount 2 + 1)
    accepted := s.accepted
    removedLow := s.removedLow ∪ upLowEntries (1 / 2) s
    evicted := s.evicted
    lastEvalSet := Function.update s.lastEvalSet 2 s.curSet }

private noncomputable def ce6S3 (c0 : ℝ) : UPState (Fin 6) :=
  let s := ce6S2 c0
  { curSet := s.curSet
    active := upFilteredActive (1 / 2) s
    key := Function.update s.key 3 (density (ce6Shift c0) ce6W s.curSet 3)
    evalCount := Function.update s.evalCount 3 (s.evalCount 3 + 1)
    accepted := s.accepted
    removedLow := s.removedLow ∪ upLowEntries (1 / 2) s
    evicted := s.evicted
    lastEvalSet := Function.update s.lastEvalSet 3 s.curSet }

private noncomputable def ce6S4 (c0 : ℝ) : UPState (Fin 6) :=
  let s := ce6S3 c0
  { curSet := insert 1 s.curSet
    active := (upFilteredActive (1 / 2) s).erase 1
    key := s.key
    evalCount := Function.update s.evalCount 1 (s.evalCount 1 + 1)
    accepted := s.accepted ++ [⟨1, s.key 1, s.curSet⟩]
    removedLow := s.removedLow ∪ upLowEntries (1 / 2) s
    evicted := s.evicted
    lastEvalSet := Function.update s.lastEvalSet 1 s.curSet }

private noncomputable def ce6S5 (c0 : ℝ) : UPState (Fin 6) :=
  let s := ce6S4 c0
  { curSet := s.curSet
    active := upFilteredActive (1 / 2) s
    key := Function.update s.key 4 (density (ce6Shift c0) ce6W s.curSet 4)
    evalCount := Function.update s.evalCount 4 (s.evalCount 4 + 1)
    accepted := s.accepted
    removedLow := s.removedLow ∪ upLowEntries (1 / 2) s
    evicted := s.evicted
    lastEvalSet := Function.update s.lastEvalSet 4 s.curSet }

private noncomputable def ce6S6 (c0 : ℝ) : UPState (Fin 6) :=
  let s := ce6S5 c0
  { curSet := s.curSet
    active := upFilteredActive (1 / 2) s
    key := Function.update s.key 5 (density (ce6Shift c0) ce6W s.curSet 5)
    evalCount := Function.update s.evalCount 5 (s.evalCount 5 + 1)
    accepted := s.accepted
    removedLow := s.removedLow ∪ upLowEntries (1 / 2) s
    evicted := s.evicted
    lastEvalSet := Function.update s.lastEvalSet 5 s.curSet }

private theorem ce6_init_key_0 (c0 : ℝ) : (ce6S0 c0).key 0 = (10000 + c0) / 90 := by
  simp [ce6S0, ce6Shift, ce6F_sing_0, ce6W, ce6WNat]
private theorem ce6_init_key_1 (c0 : ℝ) : (ce6S0 c0).key 1 = (25000 + c0) / 35000 := by
  simp [ce6S0, ce6Shift, ce6F_sing_1, ce6W, ce6WNat]
private theorem ce6_init_key_2 (c0 : ℝ) : (ce6S0 c0).key 2 = (10000 + c0) / 100 := by
  simp [ce6S0, ce6Shift, ce6F_sing_2, ce6W, ce6WNat]
private theorem ce6_init_key_3 (c0 : ℝ) : (ce6S0 c0).key 3 = (10000 + c0) / 110 := by
  simp [ce6S0, ce6Shift, ce6F_sing_3, ce6W, ce6WNat]
private theorem ce6_init_key_4 (c0 : ℝ) : (ce6S0 c0).key 4 = (10 + c0) / 15 := by
  simp [ce6S0, ce6Shift, ce6F_sing_4, ce6W, ce6WNat]
private theorem ce6_init_key_5 (c0 : ℝ) : (ce6S0 c0).key 5 = (10 + c0) / 16 := by
  simp [ce6S0, ce6Shift, ce6F_sing_5, ce6W, ce6WNat]

private theorem ce6_init_key_gt {c0 : ℝ} (hc0 : 0 ≤ c0) (e : Fin 6) :
    1 / 2 < (ce6S0 c0).key e := by
  fin_cases e
  · change 1 / 2 < (ce6S0 c0).key 0; rw [ce6_init_key_0]; linarith
  · change 1 / 2 < (ce6S0 c0).key 1; rw [ce6_init_key_1]; linarith
  · change 1 / 2 < (ce6S0 c0).key 2; rw [ce6_init_key_2]; linarith
  · change 1 / 2 < (ce6S0 c0).key 3; rw [ce6_init_key_3]; linarith
  · change 1 / 2 < (ce6S0 c0).key 4; rw [ce6_init_key_4]; linarith
  · change 1 / 2 < (ce6S0 c0).key 5; rw [ce6_init_key_5]; linarith

private theorem ce6_filt_S0 {c0 : ℝ} (hc0 : 0 ≤ c0) :
    upFilteredActive (1 / 2) (ce6S0 c0) = Finset.univ := by
  ext e
  rw [mem_upFilteredActive]
  exact ⟨fun _ => Finset.mem_univ e, fun _ => ⟨Finset.mem_univ e, ce6_init_key_gt hc0 e⟩⟩

private theorem ce6_filt_S1 {c0 : ℝ} (hc0 : 0 ≤ c0) :
    upFilteredActive (1 / 2) (ce6S1 c0) = {1, 2, 3, 4, 5} := by
  ext e
  rw [mem_upFilteredActive]
  have hgt : 1 / 2 < (ce6S1 c0).key e := ce6_init_key_gt hc0 e
  have hact : (ce6S1 c0).active = {1, 2, 3, 4, 5} := by
    simp only [ce6S1, ce6_filt_S0 hc0]
    decide
  rw [hact]
  exact ⟨fun h => h.1, fun h => ⟨h, hgt⟩⟩

private theorem ce6_dens_S1_2 (c0 : ℝ) :
    density (ce6Shift c0) ce6W (ce6S1 c0).curSet 2 = 0 := by
  rw [ce6Shift_density_eq]
  have hcur : (ce6S1 c0).curSet = {0} := by simp [ce6S1, ce6S0]
  rw [hcur, density_eq_sub_div]
  change (ce6F {2, 0} - ce6F {0}) / ce6W 2 = 0
  rw [ce6F_02, ce6F_sing_0]
  norm_num

private theorem ce6_filt_S2 {c0 : ℝ} (hc0 : 0 ≤ c0) :
    upFilteredActive (1 / 2) (ce6S2 c0) = {1, 3, 4, 5} := by
  ext e
  rw [mem_upFilteredActive]
  by_cases h2 : e = 2
  · subst h2
    simp only [ce6S2, ce6_dens_S1_2, Function.update_self]
    exact ⟨fun h => by linarith, fun h => absurd h (by decide)⟩
  · have hkey : (ce6S2 c0).key e = (ce6S0 c0).key e := by
      simp only [ce6S2, Function.update_of_ne h2, ce6S1]
    rw [hkey]
    have hgt := ce6_init_key_gt hc0 e
    have hact : (ce6S2 c0).active = {1, 2, 3, 4, 5} := ce6_filt_S1 hc0
    rw [hact]
    simp only [hgt, and_true]
    fin_cases e <;> simp_all

private theorem ce6_dens_S2_3 (c0 : ℝ) :
    density (ce6Shift c0) ce6W (ce6S2 c0).curSet 3 = 0 := by
  rw [ce6Shift_density_eq]
  have hcur : (ce6S2 c0).curSet = {0} := by simp [ce6S2, ce6S1, ce6S0]
  rw [hcur, density_eq_sub_div]
  change (ce6F {3, 0} - ce6F {0}) / ce6W 3 = 0
  rw [ce6F_03, ce6F_sing_0]
  norm_num

private theorem ce6_filt_S3 {c0 : ℝ} (hc0 : 0 ≤ c0) :
    upFilteredActive (1 / 2) (ce6S3 c0) = {1, 4, 5} := by
  ext e
  rw [mem_upFilteredActive]
  by_cases h3 : e = 3
  · subst h3
    simp only [ce6S3, ce6_dens_S2_3, Function.update_self]
    exact ⟨fun h => by linarith, fun h => absurd h (by decide)⟩
  · by_cases h2 : e = 2
    · subst h2
      have hact : (ce6S3 c0).active = {1, 3, 4, 5} := ce6_filt_S2 hc0
      rw [hact]
      exact ⟨fun h => absurd h.1 (by decide), fun h => absurd h (by decide)⟩
    · have hkey : (ce6S3 c0).key e = (ce6S0 c0).key e := by
        simp only [ce6S3, Function.update_of_ne h3, ce6S2, Function.update_of_ne h2, ce6S1]
      rw [hkey]
      have hgt := ce6_init_key_gt hc0 e
      have hact : (ce6S3 c0).active = {1, 3, 4, 5} := ce6_filt_S2 hc0
      rw [hact]
      simp only [hgt, and_true]
      fin_cases e <;> simp_all

private theorem ce6_filt_S4 {c0 : ℝ} (hc0 : 0 ≤ c0) :
    upFilteredActive (1 / 2) (ce6S4 c0) = {4, 5} := by
  ext e
  rw [mem_upFilteredActive]
  have hact : (ce6S4 c0).active = {4, 5} := by
    simp only [ce6S4, ce6_filt_S3 hc0]
    decide
  rw [hact]
  by_cases h45 : e ∈ ({4, 5} : Finset (Fin 6))
  · have h3 : e ≠ 3 := fun h => by subst h; exact absurd h45 (by decide)
    have h2 : e ≠ 2 := fun h => by subst h; exact absurd h45 (by decide)
    have hkey : (ce6S4 c0).key e = (ce6S0 c0).key e := by
      simp only [ce6S4, ce6S3, Function.update_of_ne h3, ce6S2, Function.update_of_ne h2, ce6S1]
    rw [hkey]
    exact ⟨fun _ => h45, fun _ => ⟨h45, ce6_init_key_gt hc0 e⟩⟩
  · exact ⟨fun h => absurd h.1 h45, fun h => absurd h h45⟩

private theorem ce6_dens_S4_4 (c0 : ℝ) :
    density (ce6Shift c0) ce6W (ce6S4 c0).curSet 4 = 0 := by
  rw [ce6Shift_density_eq]
  have hcur : (ce6S4 c0).curSet = {1, 0} := by
    simp [ce6S4, ce6S3, ce6S2, ce6S1, ce6S0]
  rw [hcur, density_eq_sub_div]
  change (ce6F {4, 1, 0} - ce6F {1, 0}) / ce6W 4 = 0
  rw [ce6F_014, ce6F_01]
  norm_num

private theorem ce6_filt_S5 {c0 : ℝ} (hc0 : 0 ≤ c0) :
    upFilteredActive (1 / 2) (ce6S5 c0) = {5} := by
  ext e
  rw [mem_upFilteredActive]
  have hact : (ce6S5 c0).active = {4, 5} := ce6_filt_S4 hc0
  rw [hact]
  by_cases h5 : e = 5
  · subst h5
    have hkey : (ce6S5 c0).key 5 = (ce6S0 c0).key 5 := by
      simp only [ce6S5, Function.update_of_ne (by decide : (5 : Fin 6) ≠ 4), ce6S4, ce6S3,
        Function.update_of_ne (by decide : (5 : Fin 6) ≠ 3), ce6S2,
        Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2), ce6S1]
    rw [hkey]
    exact ⟨fun _ => Finset.mem_singleton_self 5,
      fun _ => ⟨by decide, ce6_init_key_gt hc0 5⟩⟩
  · by_cases h4 : e = 4
    · subst h4
      simp only [ce6S5, ce6_dens_S4_4, Function.update_self]
      exact ⟨fun h => by linarith, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => by
        have : e = 4 ∨ e = 5 := by simpa using h.1
        rcases this with rfl | rfl <;> contradiction,
        fun h => absurd (Finset.mem_singleton.mp h) h5⟩

private theorem ce6_dens_S5_5 (c0 : ℝ) :
    density (ce6Shift c0) ce6W (ce6S5 c0).curSet 5 = 0 := by
  rw [ce6Shift_density_eq]
  have hcur : (ce6S5 c0).curSet = {1, 0} := by
    simp [ce6S5, ce6S4, ce6S3, ce6S2, ce6S1, ce6S0]
  rw [hcur, density_eq_sub_div]
  change (ce6F {5, 1, 0} - ce6F {1, 0}) / ce6W 5 = 0
  rw [ce6F_015, ce6F_01]
  norm_num

private theorem ce6_filt_S6 {c0 : ℝ} (hc0 : 0 ≤ c0) :
    upFilteredActive (1 / 2) (ce6S6 c0) = ∅ := by
  ext e
  rw [mem_upFilteredActive]
  have hact : (ce6S6 c0).active = {5} := ce6_filt_S5 hc0
  rw [hact]
  simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  rintro rfl
  simp only [ce6S6, ce6_dens_S5_5, Function.update_self]
  norm_num

private theorem ce6_reachable_cases {c0 : ℝ} (hc0 : 0 ≤ c0) (hc0' : c0 ≤ 1 / 10)
    {st : UPState (Fin 6)}
    (hreach : UPReachable (ce6Shift c0) ce6W Finset.univ (1 / 2) (1 / 10) st) :
    st = ce6S0 c0 ∨ st = ce6S1 c0 ∨ st = ce6S2 c0 ∨ st = ce6S3 c0 ∨
      st = ce6S4 c0 ∨ st = ce6S5 c0 ∨ st = ce6S6 c0 := by
  have hcard : (Finset.univ : Finset (Fin 6)).card = 6 := by decide
  induction hreach with
  | init => exact Or.inl rfl
  | step _ hstep ih =>
    rw [hcard] at hstep
    rcases ih with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · right; left
      refine upStep_unique_accept (0 : Fin 6) ?_ ?_ ?_ hstep
      · rw [ce6_filt_S0 hc0]; exact Finset.mem_univ 0
      · intro e _ hne
        rw [ce6_init_key_0]
        fin_cases e
        · exact absurd rfl hne
        · change (ce6S0 c0).key 1 < _; rw [ce6_init_key_1]; linarith
        · change (ce6S0 c0).key 2 < _; rw [ce6_init_key_2]; linarith
        · change (ce6S0 c0).key 3 < _; rw [ce6_init_key_3]; linarith
        · change (ce6S0 c0).key 4 < _; rw [ce6_init_key_4]; linarith
        · change (ce6S0 c0).key 5 < _; rw [ce6_init_key_5]; linarith
      · rw [ce6_init_key_0, ce6Shift_density_eq]
        have hd : density ce6F ce6W (ce6S0 c0).curSet 0 = 10000 / 90 := by
          simp only [ce6S0, upInitState_curSet, density_eq_sub_div]
          change (ce6F {0} - ce6F ∅) / ce6W 0 = 10000 / 90
          rw [ce6F_sing_0, ce6F_empty]; norm_num [ce6W, ce6WNat]
        rw [hd, max_le_iff]
        constructor <;> linarith
    · right; right; left
      refine upStep_unique_repush (2 : Fin 6) ?_ ?_ ?_ ?_ hstep
      · rw [ce6_filt_S1 hc0]; decide
      · intro e he hne
        rw [ce6_filt_S1 hc0] at he
        simp only [ce6S1, ce6_init_key_2]
        fin_cases e <;> simp at he
        · change (ce6S0 c0).key 1 < _; rw [ce6_init_key_1]; linarith
        · exact absurd rfl hne
        · change (ce6S0 c0).key 3 < _; rw [ce6_init_key_3]; linarith
        · change (ce6S0 c0).key 4 < _; rw [ce6_init_key_4]; linarith
        · change (ce6S0 c0).key 5 < _; rw [ce6_init_key_5]; linarith
      · rw [ce6_dens_S1_2]
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
      · have hev : (ce6S1 c0).evalCount 2 = 0 := by
          simp only [ce6S1, Function.update_of_ne (by decide : (2 : Fin 6) ≠ 0), ce6S0,
            upInitState_evalCount]
        rw [hev]; simpa using ce6_upEvalLimit_ge_one
    · right; right; right; left
      refine upStep_unique_repush (3 : Fin 6) ?_ ?_ ?_ ?_ hstep
      · rw [ce6_filt_S2 hc0]; decide
      · intro e he hne
        rw [ce6_filt_S2 hc0] at he
        have hk3 : (ce6S2 c0).key 3 = (10000 + c0) / 110 := by
          simp only [ce6S2, Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2), ce6S1,
            ce6_init_key_3]
        rw [hk3]
        fin_cases e <;> simp at he
        · change (ce6S2 c0).key 1 < _
          simp only [ce6S2, Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2), ce6S1,
            ce6_init_key_1]
          linarith
        · exact absurd rfl hne
        · change (ce6S2 c0).key 4 < _
          simp only [ce6S2, Function.update_of_ne (by decide : (4 : Fin 6) ≠ 2), ce6S1,
            ce6_init_key_4]
          linarith
        · change (ce6S2 c0).key 5 < _
          simp only [ce6S2, Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2), ce6S1,
            ce6_init_key_5]
          linarith
      · rw [ce6_dens_S2_3]
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
      · have hev : (ce6S2 c0).evalCount 3 = 0 := by
          simp only [ce6S2, Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2), ce6S1,
            Function.update_of_ne (by decide : (3 : Fin 6) ≠ 0), ce6S0, upInitState_evalCount]
        rw [hev]; simpa using ce6_upEvalLimit_ge_one
    · right; right; right; right; left
      refine upStep_unique_accept (1 : Fin 6) ?_ ?_ ?_ hstep
      · rw [ce6_filt_S3 hc0]; decide
      · intro e he hne
        rw [ce6_filt_S3 hc0] at he
        have hk1 : (ce6S3 c0).key 1 = (25000 + c0) / 35000 := by
          simp only [ce6S3, Function.update_of_ne (by decide : (1 : Fin 6) ≠ 3), ce6S2,
            Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2), ce6S1, ce6_init_key_1]
        rw [hk1]
        fin_cases e <;> simp at he
        · exact absurd rfl hne
        · change (ce6S3 c0).key 4 < _
          simp only [ce6S3, Function.update_of_ne (by decide : (4 : Fin 6) ≠ 3), ce6S2,
            Function.update_of_ne (by decide : (4 : Fin 6) ≠ 2), ce6S1, ce6_init_key_4]
          linarith
        · change (ce6S3 c0).key 5 < _
          simp only [ce6S3, Function.update_of_ne (by decide : (5 : Fin 6) ≠ 3), ce6S2,
            Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2), ce6S1, ce6_init_key_5]
          linarith
      · have hk1 : (ce6S3 c0).key 1 = (25000 + c0) / 35000 := by
          simp only [ce6S3, Function.update_of_ne (by decide : (1 : Fin 6) ≠ 3), ce6S2,
            Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2), ce6S1, ce6_init_key_1]
        have hd : density (ce6Shift c0) ce6W (ce6S3 c0).curSet 1 = 5 / 7 := by
          rw [ce6Shift_density_eq]
          have hcur : (ce6S3 c0).curSet = {0} := by
            simp [ce6S3, ce6S2, ce6S1, ce6S0]
          rw [hcur, density_eq_sub_div]
          change (ce6F {1, 0} - ce6F {0}) / ce6W 1 = 5 / 7
          rw [ce6F_01, ce6F_sing_0]; norm_num [ce6W, ce6WNat]
        rw [hk1, hd, max_le_iff]
        constructor <;> linarith
    · right; right; right; right; right; left
      refine upStep_unique_repush (4 : Fin 6) ?_ ?_ ?_ ?_ hstep
      · rw [ce6_filt_S4 hc0]; decide
      · intro e he hne
        rw [ce6_filt_S4 hc0] at he
        have hk4 : (ce6S4 c0).key 4 = (10 + c0) / 15 := by
          simp only [ce6S4, ce6S3, Function.update_of_ne (by decide : (4 : Fin 6) ≠ 3), ce6S2,
            Function.update_of_ne (by decide : (4 : Fin 6) ≠ 2), ce6S1, ce6_init_key_4]
        rw [hk4]
        fin_cases e <;> simp at he
        · exact absurd rfl hne
        · change (ce6S4 c0).key 5 < _
          simp only [ce6S4, ce6S3, Function.update_of_ne (by decide : (5 : Fin 6) ≠ 3), ce6S2,
            Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2), ce6S1, ce6_init_key_5]
          linarith
      · rw [ce6_dens_S4_4]
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
      · have hev : (ce6S4 c0).evalCount 4 = 0 := by
          simp only [ce6S4, Function.update_of_ne (by decide : (4 : Fin 6) ≠ 1), ce6S3,
            Function.update_of_ne (by decide : (4 : Fin 6) ≠ 3), ce6S2,
            Function.update_of_ne (by decide : (4 : Fin 6) ≠ 2), ce6S1,
            Function.update_of_ne (by decide : (4 : Fin 6) ≠ 0), ce6S0, upInitState_evalCount]
        rw [hev]; simpa using ce6_upEvalLimit_ge_one
    · right; right; right; right; right; right
      refine upStep_unique_repush (5 : Fin 6) ?_ ?_ ?_ ?_ hstep
      · rw [ce6_filt_S5 hc0]; decide
      · intro e he hne
        rw [ce6_filt_S5 hc0, Finset.mem_singleton] at he
        exact absurd he hne
      · rw [ce6_dens_S5_5]
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
      · have hev : (ce6S5 c0).evalCount 5 = 0 := by
          simp only [ce6S5, Function.update_of_ne (by decide : (5 : Fin 6) ≠ 4), ce6S4,
            Function.update_of_ne (by decide : (5 : Fin 6) ≠ 1), ce6S3,
            Function.update_of_ne (by decide : (5 : Fin 6) ≠ 3), ce6S2,
            Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2), ce6S1,
            Function.update_of_ne (by decide : (5 : Fin 6) ≠ 0), ce6S0, upInitState_evalCount]
        rw [hev]; simpa using ce6_upEvalLimit_ge_one
    · exact False.elim (upStep_none_of_empty (ce6_filt_S6 hc0) hstep)

private theorem ce6_unique_upExecution {c0 : ℝ} (hc0 : 0 ≤ c0) (hc0' : c0 ≤ 1 / 10)
    {st : UPState (Fin 6)} {out : Finset (Fin 6)}
    (hexec : IsUPExecution (ce6Shift c0) ce6W Finset.univ (1 / 2) (1 / 10) st out) :
    st = ce6S6 c0 ∧ out = {0} := by
  have hst : st = ce6S6 c0 := by
    rcases ce6_reachable_cases hc0 hc0' hexec.reachable with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := hexec.terminated; rw [ce6_filt_S0 hc0] at h; exact absurd h (by decide)
    · have h := hexec.terminated; rw [ce6_filt_S1 hc0] at h; exact absurd h (by decide)
    · have h := hexec.terminated; rw [ce6_filt_S2 hc0] at h; exact absurd h (by decide)
    · have h := hexec.terminated; rw [ce6_filt_S3 hc0] at h; exact absurd h (by decide)
    · have h := hexec.terminated; rw [ce6_filt_S4 hc0] at h; exact absurd h (by decide)
    · have h := hexec.terminated; rw [ce6_filt_S5 hc0] at h; exact absurd h (by decide)
    · rfl
  subst hst
  refine ⟨rfl, ?_⟩
  have hlen : (ce6S6 c0).accepted.length = 2 := by
    simp [ce6S6, ce6S5, ce6S4, ce6S3, ce6S2, ce6S1, ce6S0]
  have hP0 : upPrefixSet (ce6S6 c0).accepted 0 = ∅ := upPrefixSet_zero _
  have hP1 : upPrefixSet (ce6S6 c0).accepted 1 = {0} := by
    simp [ce6S6, ce6S5, ce6S4, ce6S3, ce6S2, ce6S1, ce6S0]
  have hP2 : upPrefixSet (ce6S6 c0).accepted 2 = {0, 1} := by
    ext x
    simp [ce6S6, ce6S5, ce6S4, ce6S3, ce6S2, ce6S1, ce6S0]
  have hprof0 : profit (ce6Shift c0) ce6W ∅ = c0 := by
    rw [profit_eq_sub, modularCost_empty]
    simp [ce6Shift, ce6F_empty]
  have hprof1 : profit (ce6Shift c0) ce6W {0} = 9910 + c0 := by
    rw [profit_eq_sub, modularCost_singleton]
    unfold ce6Shift
    rw [ce6F_sing_0]
    norm_num [ce6W, ce6WNat]
    ring
  have hprof2 : profit (ce6Shift c0) ce6W {0, 1} = -90 + c0 := by
    rw [profit_eq_sub, modularCost_pair ce6W (by decide)]
    unfold ce6Shift
    have h01 : ({0, 1} : Finset (Fin 6)) = {1, 0} := by ext x; simp [or_comm]
    rw [h01, ce6F_01]
    norm_num [ce6W, ce6WNat]
    ring
  obtain ⟨k, hk, hout⟩ := hexec.output_mem
  have hmax1 := hexec.output_max 1 (by omega)
  rw [hP1, hprof1] at hmax1
  rw [hlen] at hk
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · rw [hout, hP0, hprof0] at hmax1; linarith
  · rw [hout, hP1]
  · rw [hout, hP2, hprof2] at hmax1; linarith

private theorem ce6_log_bounds :
    (7 / 2 : ℝ) < Real.log (35000 / 241 : ℝ) ∧ Real.log (35000 / 241 : ℝ) < 8 := by
  constructor
  · have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    have hpow : Real.exp (7 / 2 : ℝ) ≤ 128 := by
      calc
        Real.exp (7 / 2 : ℝ) = Real.exp ((7 : ℕ) * (1 / 2 : ℝ)) := by norm_num
        _ = (Real.exp (1 / 2 : ℝ)) ^ 7 := Real.exp_nat_mul _ 7
        _ ≤ (2 : ℝ) ^ 7 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 7
        _ = 128 := by norm_num
    have hlt : Real.exp (7 / 2 : ℝ) < (35000 / 241 : ℝ) := by linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rwa [Real.log_exp] at hlog
  · have h2lt : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have hlt : (35000 / 241 : ℝ) < Real.exp 8 := by
      calc
        (35000 / 241 : ℝ) < (2 : ℝ) ^ 8 := by norm_num
        _ < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ h2lt (by norm_num) (by decide)
        _ = Real.exp ((8 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 8).symm
        _ = Real.exp 8 := by norm_num
    have hlog := Real.log_lt_log (by norm_num) hlt
    rwa [Real.log_exp] at hlog

/-! ## Public Standing-Hypothesis Witness & Case 2 Disproofs (`ce6`) -/

private theorem ce6W_pos (x : Fin 6) : 0 < ce6W x := by
  fin_cases x <;> norm_num [ce6W, ce6WNat]

private theorem ce6_exec_exists (g : Finset (Fin 6) → ℝ) :
    ∃ st out, IsUPExecution g ce6W Finset.univ (1 / 2) (1 / 10) st out := by
  let xs : List (Fin 6) := [0, 1, 2, 3, 4, 5]
  have hxs : xs.toFinset = Finset.univ := by ext x; fin_cases x <;> simp [xs]
  obtain ⟨st, hexec⟩ := upAlg_isUPExecution g ce6W (1 / 2) (1 / 10) xs
  rw [hxs] at hexec
  exact ⟨st, _, hexec⟩

private theorem ce6_unique_upExecution_zero {st : UPState (Fin 6)} {out : Finset (Fin 6)}
    (hexec : IsUPExecution ce6F ce6W Finset.univ (1 / 2) (1 / 10) st out) :
    st = ce6S6 0 ∧ out = {0} := by
  have hshift : ce6Shift 0 = ce6F := by funext S; simp [ce6Shift]
  rw [← hshift] at hexec
  exact ce6_unique_upExecution le_rfl (by norm_num) hexec

private theorem ce6S6_accepted_length : (ce6S6 0).accepted.length = 2 := by
  simp [ce6S6, ce6S5, ce6S4, ce6S3, ce6S2, ce6S1, ce6S0]

private theorem ce6S6_prefix1 : upPrefixSet (ce6S6 0).accepted 1 = {0} := by
  simp [ce6S6, ce6S5, ce6S4, ce6S3, ce6S2, ce6S1, ce6S0]

private theorem ce6S6_prefix2 : upPrefixSet (ce6S6 0).accepted 2 = {1, 0} := by
  ext x
  simp [ce6S6, ce6S5, ce6S4, ce6S3, ce6S2, ce6S1, ce6S0, or_comm]

private theorem ce6_refute_instance
    (P : (Finset (Fin 6) → ℝ) → (Fin 6 → ℝ) → Finset (Fin 6) → ℝ → ℝ →
      UPState (Fin 6) → Finset (Fin 6) → Prop)
    (hP : P ce6F ce6W ce6Opt (1 / 2) (1 / 10) (ce6S6 0) {0}) :
    ∃ (f : Finset (Fin 6) → ℝ) (w : Fin 6 → ℝ) (OPT : Finset (Fin 6)) (γ ε : ℝ),
      0 < γ ∧ γ ≤ 1 ∧ 0 < ε ∧ ε < 1 ∧
      f ∅ = 0 ∧ (∀ S, 0 ≤ f S) ∧ Monotone f ∧ IsWeaklySubmodular f γ ∧
      (∀ x, 0 < w x) ∧ IsOptimalSet f w OPT ∧
      (∃ st out, IsUPExecution f w Finset.univ γ ε st out) ∧
      (∀ st out, IsUPExecution f w Finset.univ γ ε st out → P f w OPT γ ε st out) :=
  ⟨ce6F, ce6W, ce6Opt, 1 / 2, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
    ce6F_empty, fun _ => Nat.cast_nonneg _, ce6F_monotone, ce6F_weaklySubmodular,
    ce6W_pos, ce6Opt_isOptimal, ce6_exec_exists ce6F, fun _ _ hexec => by
      obtain ⟨rfl, rfl⟩ := ce6_unique_upExecution_zero hexec
      exact hP⟩

/-- Standing-hypothesis non-vacuity witness for the 6-element weakly submodular instance `ce6`,
demonstrating that all standing hypotheses of Theorems 1–2 and Lemmas 2, 3, 8 (normalization,
nonnegativity, monotonicity, exact submodularity ratio `γ = 1/2`, positive modular costs,
optimality, tight `δ = 1/10`-approximate oracle `g ≠ f`, and existence of valid executions of
Algorithm 1) are jointly inhabited. -/
theorem ce6_standing_hypotheses_witness :
    ∃ (f g : Finset (Fin 6) → ℝ) (w : Fin 6 → ℝ) (OPT : Finset (Fin 6)) (xs : List (Fin 6)),
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 ∧
      f ∅ = 0 ∧ (∀ S, 0 ≤ f S) ∧ Monotone f ∧ IsWeaklySubmodular f (1 / 2) ∧
      (∀ γ > (1 / 2 : ℝ), ¬IsWeaklySubmodular f γ) ∧
      (∀ x, 0 < w x) ∧ IsOptimalSet f w OPT ∧
      IsDeltaApprox f g (1 / 10) ∧ (∀ S, |f S - g S| = 1 / 10) ∧
      (∃ st, IsUPExecution f w Finset.univ (1 / 2) (1 / 10) st
        (upAlg f w (1 / 2) (1 / 10) xs)) ∧
      (∃ st, IsUPExecution g w Finset.univ (1 / 2) (1 / 10) st
        (upAlg g w (1 / 2) (1 / 10) xs)) := by
  refine ⟨ce6F, ce6Shift (1 / 10), ce6W, ce6Opt, [0, 1, 2, 3, 4, 5],
    by norm_num, by norm_num, by norm_num, by norm_num,
    ce6F_empty, fun _ => Nat.cast_nonneg _, ce6F_monotone, ce6F_weaklySubmodular, ce6F_exact_ratio,
    ce6W_pos, ce6Opt_isOptimal, ?_, ?_, ?_, ?_⟩
  · rw [isDeltaApprox_iff]; intro S; simp [ce6Shift]
  · intro S; simp [ce6Shift]
  · have hxs : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).toFinset = Finset.univ := by
      ext x; fin_cases x <;> simp
    obtain ⟨st, hexec⟩ := upAlg_isUPExecution ce6F ce6W (1 / 2) (1 / 10) [0, 1, 2, 3, 4, 5]
    rw [hxs] at hexec; exact ⟨st, hexec⟩
  · have hxs : ([0, 1, 2, 3, 4, 5] : List (Fin 6)).toFinset = Finset.univ := by
      ext x; fin_cases x <;> simp
    obtain ⟨st, hexec⟩ :=
      upAlg_isUPExecution (ce6Shift (1 / 10)) ce6W (1 / 2) (1 / 10) [0, 1, 2, 3, 4, 5]
    rw [hxs] at hexec; exact ⟨st, hexec⟩

/-- **Refutation of Theorem 1 (`th:unconstrained`, `main.tex:825-830`, `arXiv:2408.04620`)**:
there exist a 6-element ground set `Fin 6`, a monotone normalized nonnegative `(1/2)`-weakly
submodular function `f` (with exact submodularity ratio `1/2`), positive modular costs `w`, global
optimum `OPT`, and `ε = 1/10 ∈ (0, 1)` such that Algorithm 1 (`alg:up`) has a valid execution, and
**every** valid execution `IsUPExecution f w Finset.univ (1/2) (1/10) st out` strictly violates
Theorem 1:
`profit f w out < γ * (1 - ε) * f OPT - c(OPT) - logRegTerm f w OPT / (γ * (1 - ε))`. -/
theorem not_theorem_unconstrained :
    ∃ (f : Finset (Fin 6) → ℝ) (w : Fin 6 → ℝ) (OPT : Finset (Fin 6)) (γ ε : ℝ),
      0 < γ ∧ γ ≤ 1 ∧ 0 < ε ∧ ε < 1 ∧
      f ∅ = 0 ∧ (∀ S, 0 ≤ f S) ∧ Monotone f ∧ IsWeaklySubmodular f γ ∧
      (∀ γ' > γ, ¬IsWeaklySubmodular f γ') ∧
      (∀ x, 0 < w x) ∧ IsOptimalSet f w OPT ∧
      (∃ st out, IsUPExecution f w Finset.univ γ ε st out) ∧
      (∀ st out, IsUPExecution f w Finset.univ γ ε st out →
        profit f w out <
          γ * (1 - ε) * f OPT - modularCost w OPT - logRegTerm f w OPT / (γ * (1 - ε))) := by
  refine ⟨ce6F, ce6W, ce6Opt, 1 / 2, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
    ce6F_empty, fun _ => Nat.cast_nonneg _, ce6F_monotone, ce6F_weaklySubmodular, ce6F_exact_ratio,
    ce6W_pos, ce6Opt_isOptimal, ce6_exec_exists ce6F, ?_⟩
  · intro st out hexec
    obtain ⟨_, rfl⟩ := ce6_unique_upExecution_zero hexec
    have hprof : profit ce6F ce6W {0} = 9910 := by
      rw [profit_eq_sub, modularCost_singleton, ce6F_sing_0]
      norm_num [ce6W, ce6WNat]
    have hlog_lt := ce6_log_bounds.2
    have hden : (1 / 2 : ℝ) * (1 - 1 / 10) = 9 / 20 := by norm_num
    rw [hprof, logRegTerm_eq_mul_log, ce6F_opt, ce6W_opt, hden]
    linarith

/-- **Refutation of Theorem 2 (`th:unconstrained-approx`, `main.tex:1172-1180`,
`arXiv:2408.04620`)**: with strict noise parameter `δ = 1/10 > 0` and tight `δ`-approximate oracle
`g` (`|f S - g S| = δ` for all `S`), every valid execution of Algorithm 1 on `ce6` (`γ = 1/2`,
`ε = 1/10`) strictly violates Theorem 2's approximation guarantee. -/
theorem not_theorem_unconstrained_approx :
    ∃ (f g : Finset (Fin 6) → ℝ) (w : Fin 6 → ℝ) (OPT : Finset (Fin 6)) (γ ε δ : ℝ),
      0 < γ ∧ γ ≤ 1 ∧ 0 < ε ∧ ε < 1 ∧ 0 < δ ∧
      f ∅ = 0 ∧ (∀ S, 0 ≤ f S) ∧ Monotone f ∧ IsWeaklySubmodular f γ ∧
      (∀ γ' > γ, ¬IsWeaklySubmodular f γ') ∧
      IsDeltaApprox f g δ ∧ (∀ S, |f S - g S| = δ) ∧
      (∀ x, 0 < w x) ∧ IsOptimalSet f w OPT ∧
      (∃ st out, IsUPExecution g w Finset.univ γ ε st out) ∧
      (∀ st out, IsUPExecution g w Finset.univ γ ε st out →
        let n : ℝ := (Fintype.card (Fin 6) : ℝ)
        let β : ℝ := modularCost w OPT / costMin w
        let β' : ℝ := costMax w / modularCost w OPT
        profit f w out <
          γ * (1 - ε) * f OPT - modularCost w OPT - logRegTerm f w OPT / (γ * (1 - ε)) -
            2 * δ * (β + n / γ + 1 + n * (1 - ε) * β')) := by
  refine ⟨ce6F, ce6Shift (1 / 10), ce6W, ce6Opt, 1 / 2, 1 / 10, 1 / 10,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ce6F_empty, fun _ => Nat.cast_nonneg _, ce6F_monotone, ce6F_weaklySubmodular, ce6F_exact_ratio,
    ?_, ?_, ce6W_pos, ce6Opt_isOptimal, ce6_exec_exists (ce6Shift (1 / 10)), ?_⟩
  · rw [isDeltaApprox_iff]; intro S; simp [ce6Shift]
  · intro S; simp [ce6Shift]
  · intro st out hexec
    dsimp only
    obtain ⟨_, rfl⟩ := ce6_unique_upExecution (by norm_num) le_rfl hexec
    have hprof : profit ce6F ce6W {0} = 9910 := by
      rw [profit_eq_sub, modularCost_singleton, ce6F_sing_0]
      norm_num [ce6W, ce6WNat]
    have hcMin : costMin ce6W = 15 := by
      refine le_antisymm ?_ ?_
      · calc costMin ce6W ≤ ce6W 4 := costMin_le ce6W 4
          _ = 15 := by norm_num [ce6W, ce6WNat]
      · exact le_costMin_iff.mpr fun x => by
          fin_cases x <;> norm_num [ce6W, ce6WNat]
    have hcMax : costMax ce6W = 35000 := by
      refine le_antisymm ?_ ?_
      · exact costMax_le_iff.mpr fun x => by
          fin_cases x <;> norm_num [ce6W, ce6WNat]
      · calc (35000 : ℝ) = ce6W 1 := by norm_num [ce6W, ce6WNat]
          _ ≤ costMax ce6W := le_costMax ce6W 1
    have hcard6 : (Fintype.card (Fin 6) : ℝ) = 6 := by norm_num
    have hlog_lt := ce6_log_bounds.2
    have hden : (1 / 2 : ℝ) * (1 - 1 / 10) = 9 / 20 := by norm_num
    rw [hprof, logRegTerm_eq_mul_log, ce6F_opt, ce6W_opt, hcMin, hcMax, hcard6, hden]
    linarith

/-- Specialization of Theorem 2 (`th:unconstrained-approx`) refutation to exact oracle `δ = 0`. -/
theorem not_theorem_unconstrained_approx_zero :
    ∃ (f : Finset (Fin 6) → ℝ) (w : Fin 6 → ℝ) (OPT : Finset (Fin 6)) (γ ε : ℝ),
      0 < γ ∧ γ ≤ 1 ∧ 0 < ε ∧ ε < 1 ∧
      f ∅ = 0 ∧ (∀ S, 0 ≤ f S) ∧ Monotone f ∧ IsWeaklySubmodular f γ ∧
      IsDeltaApprox f f 0 ∧ (∀ x, 0 < w x) ∧ IsOptimalSet f w OPT ∧
      (∃ st out, IsUPExecution f w Finset.univ γ ε st out) ∧
      (∀ st out, IsUPExecution f w Finset.univ γ ε st out →
        let n : ℝ := (Fintype.card (Fin 6) : ℝ)
        let β : ℝ := modularCost w OPT / costMin w
        let β' : ℝ := costMax w / modularCost w OPT
        profit f w out <
          γ * (1 - ε) * f OPT - modularCost w OPT - logRegTerm f w OPT / (γ * (1 - ε)) -
            2 * 0 * (β + n / γ + 1 + n * (1 - ε) * β')) := by
  obtain ⟨f, w, OPT, γ, ε, hγ0, hγ1, hε0, hε1, hf0, hfnn, hmono, hws, _, hw, hopt, hex, hbad⟩ :=
    not_theorem_unconstrained
  refine ⟨f, w, OPT, γ, ε, hγ0, hγ1, hε0, hε1, hf0, hfnn, hmono, hws,
    isDeltaApprox_self f le_rfl, hw, hopt, hex, fun st out h => ?_⟩
  dsimp only
  have := hbad st out h
  linarith

/-- **Refutation of Lemma 2 (`lem:marginal-gain`, `main.tex:886-892`, `arXiv:2408.04620`) for
weakly submodular `f`**: on `ce6` (`γ = 1/2`, `ε = 1/10`), in every valid execution of Algorithm 1,
the second accepted step (`i = 2`, 0-indexed `1`, adding `v_2 = 1` to `S_1 = {0}`) strictly
violates Lemma 2's claimed marginal-gain lower bound. -/
theorem not_lemma_marginal_gain :
    ∃ (f : Finset (Fin 6) → ℝ) (w : Fin 6 → ℝ) (OPT : Finset (Fin 6)) (γ ε : ℝ),
      0 < γ ∧ γ ≤ 1 ∧ 0 < ε ∧ ε < 1 ∧
      f ∅ = 0 ∧ (∀ S, 0 ≤ f S) ∧ Monotone f ∧ IsWeaklySubmodular f γ ∧
      (∀ x, 0 < w x) ∧ IsOptimalSet f w OPT ∧
      (∃ st out, IsUPExecution f w Finset.univ γ ε st out) ∧
      (∀ st out, IsUPExecution f w Finset.univ γ ε st out →
        ∃ (i : ℕ) (hi : i < st.accepted.length),
          let v := (st.accepted[i]'hi).elem
          let Sprev := upPrefixSet st.accepted i
          marginalGain f Sprev v <
            γ * (1 - ε) * (w v / modularCost w OPT) * (f OPT - f Sprev)) := by
  refine ce6_refute_instance
    (fun f w OPT γ ε st _ =>
      ∃ (i : ℕ) (hi : i < st.accepted.length),
        let v := (st.accepted[i]'hi).elem
        let Sprev := upPrefixSet st.accepted i
        marginalGain f Sprev v <
          γ * (1 - ε) * (w v / modularCost w OPT) * (f OPT - f Sprev)) ?_
  have hlen := ce6S6_accepted_length
  refine ⟨1, by omega, ?_⟩
  dsimp only
  have hv : ((ce6S6 0).accepted[1]'(by omega)).elem = 1 := by
    simp [ce6S6, ce6S5, ce6S4, ce6S3, ce6S2, ce6S1, ce6S0]
  rw [hv, ce6S6_prefix1, ce6F_opt, ce6W_opt, marginalGain_eq_sub]
  change ce6F {1, 0} - ce6F {0} < (1 / 2) * (1 - 1 / 10) * (ce6W 1 / 241) * (35000 - ce6F {0})
  rw [ce6F_01, ce6F_sing_0]
  norm_num [ce6W, ce6WNat]

/-- **Refutation of Lemma 3 (`lem:f-Si`, `main.tex:913-921`, `arXiv:2408.04620`)**: with the
intended product index `c(v_s)` (repairing the source typo `c(v_i)`), on `ce6` (`γ = 1/2`,
`ε = 1/10`), in every valid execution of Algorithm 1, step `i = 2` (`S_2 = {0, 1}`) strictly
violates Lemma 3's claimed lower bound on `f(S_i)`. -/
theorem not_lemma_f_Si :
    ∃ (f : Finset (Fin 6) → ℝ) (w : Fin 6 → ℝ) (OPT : Finset (Fin 6)) (γ ε : ℝ),
      0 < γ ∧ γ ≤ 1 ∧ 0 < ε ∧ ε < 1 ∧
      f ∅ = 0 ∧ (∀ S, 0 ≤ f S) ∧ Monotone f ∧ IsWeaklySubmodular f γ ∧
      (∀ x, 0 < w x) ∧ IsOptimalSet f w OPT ∧
      (∃ st out, IsUPExecution f w Finset.univ γ ε st out) ∧
      (∀ st out, IsUPExecution f w Finset.univ γ ε st out →
        ∃ (i : ℕ) (hi : i ≤ st.accepted.length), 1 ≤ i ∧
          f (upPrefixSet st.accepted i) <
            (1 - ∏ s : Fin i,
              (1 - γ * (1 - ε) *
                (w (st.accepted[s.val]'(lt_of_lt_of_le s.isLt hi)).elem / modularCost w OPT))) *
              f OPT) := by
  refine ce6_refute_instance
    (fun f w OPT γ ε st _ =>
      ∃ (i : ℕ) (hi : i ≤ st.accepted.length), 1 ≤ i ∧
        f (upPrefixSet st.accepted i) <
          (1 - ∏ s : Fin i,
            (1 - γ * (1 - ε) *
              (w (st.accepted[s.val]'(lt_of_lt_of_le s.isLt hi)).elem / modularCost w OPT))) *
            f OPT) ?_
  have hlen := ce6S6_accepted_length
  refine ⟨2, by omega, by omega, ?_⟩
  have hv0 : ((ce6S6 0).accepted[0]'(by omega)).elem = 0 := by
    simp [ce6S6, ce6S5, ce6S4, ce6S3, ce6S2, ce6S1, ce6S0]
  have hv1 : ((ce6S6 0).accepted[1]'(by omega)).elem = 1 := by
    simp [ce6S6, ce6S5, ce6S4, ce6S3, ce6S2, ce6S1, ce6S0]
  rw [ce6S6_prefix2, ce6F_01, ce6F_opt, ce6W_opt, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  rw [hv0, hv1]
  norm_num [ce6W, ce6WNat]

/-- **Refutation of Lemma 8 (`lem:unconstrained-h_St`, `main.tex:1107-1115`, `arXiv:2408.04620`)**:
on `ce6` (`γ = 1/2`, `ε = 1/10`), in every valid execution of Algorithm 1, Case 2.2 holds at
`t = 2` (`c(S_1) < A / (γ(1 - ε)) ≤ c(S_2)` and `∀ j ≤ t - 1, f(S_j) < γ(1 - ε) f(OPT)`), yet
`profit f w S_2 = -90` strictly falls below Lemma 8's claimed lower bound. -/
theorem not_lemma_unconstrained_h_St :
    ∃ (f : Finset (Fin 6) → ℝ) (w : Fin 6 → ℝ) (OPT : Finset (Fin 6)) (γ ε : ℝ),
      0 < γ ∧ γ ≤ 1 ∧ 0 < ε ∧ ε < 1 ∧
      f ∅ = 0 ∧ (∀ S, 0 ≤ f S) ∧ Monotone f ∧ IsWeaklySubmodular f γ ∧
      (∀ x, 0 < w x) ∧ IsOptimalSet f w OPT ∧
      (∃ st out, IsUPExecution f w Finset.univ γ ε st out) ∧
      (∀ st out, IsUPExecution f w Finset.univ γ ε st out →
        ∃ t ≤ st.accepted.length, 1 ≤ t ∧
          modularCost w (upPrefixSet st.accepted (t - 1)) <
            logRegTerm f w OPT / (γ * (1 - ε)) ∧
          logRegTerm f w OPT / (γ * (1 - ε)) ≤
            modularCost w (upPrefixSet st.accepted t) ∧
          (∀ j ≤ t - 1, f (upPrefixSet st.accepted j) < γ * (1 - ε) * f OPT) ∧
          profit f w (upPrefixSet st.accepted t) <
            γ * (1 - ε) * f OPT - modularCost w OPT -
              logRegTerm f w OPT / (γ * (1 - ε))) := by
  refine ce6_refute_instance
    (fun f w OPT γ ε st _ =>
      ∃ t ≤ st.accepted.length, 1 ≤ t ∧
        modularCost w (upPrefixSet st.accepted (t - 1)) <
          logRegTerm f w OPT / (γ * (1 - ε)) ∧
        logRegTerm f w OPT / (γ * (1 - ε)) ≤
          modularCost w (upPrefixSet st.accepted t) ∧
        (∀ j ≤ t - 1, f (upPrefixSet st.accepted j) < γ * (1 - ε) * f OPT) ∧
        profit f w (upPrefixSet st.accepted t) <
          γ * (1 - ε) * f OPT - modularCost w OPT -
            logRegTerm f w OPT / (γ * (1 - ε))) ?_
  have hlen := ce6S6_accepted_length
  have hden : (1 / 2 : ℝ) * (1 - 1 / 10) = 9 / 20 := by norm_num
  refine ⟨2, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hc1 : modularCost ce6W {0} = 90 := by
      rw [modularCost_singleton]; norm_num [ce6W, ce6WNat]
    have hlog_gt := ce6_log_bounds.1
    simp only [Nat.reduceSub, ce6S6_prefix1, hc1, logRegTerm_eq_mul_log, ce6F_opt, ce6W_opt, hden]
    linarith
  · have hc2 : modularCost ce6W {1, 0} = 35090 := by
      rw [modularCost_pair ce6W (by decide)]; norm_num [ce6W, ce6WNat]
    have hlog_lt := ce6_log_bounds.2
    rw [ce6S6_prefix2, hc2, logRegTerm_eq_mul_log, ce6F_opt, ce6W_opt, hden]
    linarith
  · intro j hj
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl
    · rw [upPrefixSet_zero, ce6F_empty, ce6F_opt]; norm_num
    · rw [ce6S6_prefix1, ce6F_sing_0, ce6F_opt]; norm_num
  · have hprof2 : profit ce6F ce6W {1, 0} = -90 := by
      rw [profit_eq_sub, ce6F_01, modularCost_pair ce6W (by decide)]
      norm_num [ce6W, ce6WNat]
    have hlog_lt := ce6_log_bounds.2
    rw [ce6S6_prefix2, hprof2, logRegTerm_eq_mul_log, ce6F_opt, ce6W_opt, hden]
    linarith

end Papers.arxiv_2408_04620
