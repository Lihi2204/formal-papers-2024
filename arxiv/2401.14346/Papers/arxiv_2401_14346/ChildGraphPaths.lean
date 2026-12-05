module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Angelini, Michael S. Branicky,
   Giovanni Resta, N. J. A. Sloane, and David W. Wilson, "The Comma Sequence: A Simple Sequence
   With Bizarre Properties", arXiv:2401.14346, https://arxiv.org/abs/2401.14346. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14346.BaseThreeStairway

/-!
# Uniqueness of Base-3 Infinite Child Paths and Base-10 Infinite Child Paths

This module formalizes Theorem 10.1 and global uniqueness up to shift in
Section 10, together with Section 11 on infinite paths in
the base-`10` child graph, from É. Angelini, M. S. Branicky, G. Resta, N. J. A. Sloane, and
D. W. Wilson, *The Comma Sequence: A Simple Sequence With Bizarre Properties* (`arXiv:2401.14346`),
under standard Lean axioms.

## Main declarations

- `existsUnique_infinitePath_commaChildGraph_three_start_one`,
  `exists_shift_eq_stairwayThree_of_infinitePath`: Theorem 10.1 proving
  uniqueness of the infinite path starting at `1` in `commaChildGraph 3` and uniqueness up to
  time shift among all infinite paths in `commaChildGraph 3`.
- `exists_infinitePath_commaChildGraph_ten_from_root`, `lexMinInfiniteChildPath`,
  `lexMinInfiniteChildPath_adj`, `lexMinInfiniteChildPath_lex_le`,
  `commaSeq?_ten_twenty_prefix`, `any_infinitePath_from_twenty_prefix`: existence of an infinite
  path from a base-`10` root, canonical lexicographically earliest infinite child path
  (generalizing `OEIS A367620`), and the `16`-term unbranched prefix `\eqref{10.1}` from `20`.

## Source correspondence

- `\label{SecB3H}`, `\label{Stairway3}`:
  `existsUnique_infinitePath_commaChildGraph_three_start_one`,
  `exists_shift_eq_stairwayThree_of_infinitePath`.
- `\label{SecB10}`, `\eqref{10.1}`: `exists_infinitePath_commaChildGraph_ten_from_root`,
  `HasInfiniteCommaChildPathFrom`, `lexMinInfiniteChildPath`, `lexMinInfiniteChildPath_adj`,
  `lexMinInfiniteChildPath_lex_le`, `commaSeq?_ten_twenty_prefix`,
  `card_commaChildren_ten_twenty_prefix_eq_one`, `any_infinitePath_from_twenty_prefix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14346

open Finset Function Relation Digraph

/-! ### Theorem 10.1 and global uniqueness up to shift -/

private lemma strictMono_of_commaChildGraph_path {b : ℕ} {f : ℕ → ℕ+}
    (hf : ∀ n, (commaChildGraph b).Adj (f n) (f (n + 1))) : StrictMono f :=
  strictMono_nat_of_lt_succ fun n ↦ lt_of_commaChildGraph_adj (hf n)

private lemma eq_of_commaChildGraph_path_eq_at {b : ℕ} {f g : ℕ → ℕ+}
    (hf : ∀ n, (commaChildGraph b).Adj (f n) (f (n + 1)))
    (hg : ∀ n, (commaChildGraph b).Adj (g n) (g (n + 1)))
    (h0 : f 0 = g 0) {M N : ℕ} (hMN : f M = g N) :
    M = N ∧ ∀ i ≤ M, f i = g i := by
  have hback : ∀ k ≤ M, k ≤ N → f (M - k) = g (N - k) := by
    intro k
    induction k with
    | zero => intro _ _; simpa using hMN
    | succ k ih =>
      intro hkM hkN
      have hstep := ih (by omega) (by omega)
      have hf_adj := hf (M - (k + 1))
      have hg_adj := hg (N - (k + 1))
      rw [show M - (k + 1) + 1 = M - k by omega] at hf_adj
      rw [show N - (k + 1) + 1 = N - k by omega, ← hstep] at hg_adj
      exact (isOutForest_commaChildGraph b).eq_of_adj_right hf_adj hg_adj
  have hMf : StrictMono f := strictMono_of_commaChildGraph_path hf
  have hMg : StrictMono g := strictMono_of_commaChildGraph_path hg
  have hMeqN : M = N := by
    rcases lt_trichotomy M N with hlt | rfl | hgt
    · have h1 := hback M le_rfl (by omega)
      rw [Nat.sub_self, h0] at h1
      exact absurd h1.symm (ne_of_gt (hMg (by omega : 0 < N - M)))
    · rfl
    · have h1 := hback N (by omega) le_rfl
      rw [Nat.sub_self, ← h0] at h1
      exact absurd h1 (ne_of_gt (hMf (by omega : 0 < M - N)))
  refine ⟨hMeqN, fun i hi ↦ ?_⟩
  have h1 := hback (M - i) (by omega) (by omega)
  rw [show M - (M - i) = i by omega, show N - (M - i) = i by omega] at h1
  exact h1

private lemma eq_of_commaChildGraph_adj_of_card_eq_one {b : ℕ} {x y : ℕ+} {z : ℕ}
    (hadj : (commaChildGraph b).Adj x y) (hcard : (commaChildren b x.val).card = 1)
    (hsucc : commaSuccessor? b x.val = some z) : y.val = z := by
  have hy_mem : y.val ∈ commaChildren b x.val := mem_commaChildren_iff.mpr hadj
  have hz_mem : z ∈ commaChildren b x.val :=
    mem_commaChildren_iff.mpr (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild
  exact Finset.card_le_one.mp (le_of_eq hcard) y.val hy_mem z hz_mem

private lemma follow_unbranched_commaSeq? {b : ℕ} {g : ℕ → ℕ+}
    (hg : ∀ n, (commaChildGraph b).Adj (g n) (g (n + 1))) {s d t : ℕ}
    (hg0 : (g 0).val = s) (hd : commaSeq? b s d = some t)
    (hunbr : ∀ i < d, ∀ y, commaSeq? b s i = some y → (commaChildren b y).card ≤ 1) :
    (g d).val = t := by
  have hrec : ∀ j ≤ d, ∃ y, commaSeq? b s j = some y ∧ (g j).val = y := by
    intro j hj
    induction j with
    | zero => exact ⟨s, rfl, hg0⟩
    | succ j ih =>
      obtain ⟨y, hy_seq, hy_g⟩ := ih (by omega)
      rcases hnext : commaSeq? b s (j + 1) with _ | z
      · exfalso
        have hnone := commaSeq?_eq_none_of_eq_none hnext hj
        rw [hd] at hnone; simp at hnone
      · have hsucc : commaSuccessor? b y = some z := by
          rw [commaSeq?_succ, hy_seq, Option.bind_some] at hnext; exact hnext
        have hle1 := hunbr j (by omega) y hy_seq
        have hpos : 0 < (commaChildren b y).card :=
          Finset.card_pos.mpr ⟨z, mem_commaChildren_iff.mpr
            (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild⟩
        have hcard1 : (commaChildren b (g j).val).card = 1 := by rw [hy_g]; omega
        rw [← hy_g] at hsucc
        exact ⟨z, rfl, eq_of_commaChildGraph_adj_of_card_eq_one (hg j) hcard1 hsucc⟩
  obtain ⟨t', ht', ht_g⟩ := hrec d le_rfl
  rw [hd, Option.some.injEq] at ht'
  exact ht' ▸ ht_g

private lemma false_of_unbranched_stop {b : ℕ} {g : ℕ → ℕ+}
    (hg : ∀ n, (commaChildGraph b).Adj (g n) (g (n + 1))) {s d t : ℕ}
    (hg0 : (g 0).val = s) (hd : commaSeq? b s d = some t)
    (hstop : commaSeq? b s (d + 1) = none)
    (hunbr : ∀ i < d, ∀ y, commaSeq? b s i = some y → (commaChildren b y).card ≤ 1) : False := by
  have hgd := follow_unbranched_commaSeq? hg hg0 hd hunbr
  have hnone : commaSuccessor? b t = none := by
    rw [commaSeq?_succ, hd, Option.bind_some] at hstop; exact hstop
  have hadj : IsCommaChild b t (g (d + 1)).val := by
    have h := hg d; rw [commaChildGraph_adj, hgd] at h; exact h
  exact commaSuccessor?_eq_none_iff.mp hnone _ hadj

private lemma three_pow_mod_twelve {k : ℕ} (hk : 1 ≤ k) :
    3 ^ k % 12 = 3 ∨ 3 ^ k % 12 = 9 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hrew : 3 ^ (1 + (m + 1)) = 3 * 3 ^ (1 + m) := by
      rw [show 1 + (m + 1) = (1 + m) + 1 by ring, pow_succ']
    rw [hrew, Nat.mul_mod]
    rcases ih (by omega) with h3 | h9 <;> simp [*]

private lemma ne_two_mul_pow_sub_five_of_skip {k r i y : ℕ} (hk : 3 ≤ k)
    (hcase : (3 ^ k % 12 = 3 ∧ (r = 0 ∨ r = 3 ∨ r = 6)) ∨ (3 ^ k % 12 = 9 ∧ (r = 2 ∨ r = 6)))
    (hi : commaSeq? 3 (3 ^ k + r) i = some y) : y ≠ 2 * 3 ^ k - 5 := by
  have h27 : 27 ≤ 3 ^ k := three_pow_ge_twenty_seven hk
  have h31 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
  have h3k_mod : 3 ^ k % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
  have hq_mod : 12 * (3 ^ k / 12) + 3 ^ k % 12 = 3 ^ k := Nat.div_add_mod _ 12
  have hr_mod : r % 3 = 0 ∨ r = 2 := by
    rcases hcase with ⟨-, rfl | rfl | rfl⟩ | ⟨-, rfl | rfl⟩ <;> omega
  have hphase1 : ∀ t, 3 ^ k + r + 12 * t ≤ 2 * 3 ^ k - 9 →
      commaSeq? 3 (3 ^ k + r) (3 * t) = some (3 ^ k + r + 12 * t) ∧
        (3 ^ k + r + 12 * t) % 3 = r % 3 := by
    intro t ht
    refine ⟨commaSeq?_three_mul_three_of_leadingDigit_one (k := k) (x := 3 ^ k + r) t
      (by omega) ht, ?_⟩
    rw [show 3 ^ k + r + 12 * t = 3 ^ k + (r + 3 * (4 * t)) by ring,
      Nat.add_mod, h3k_mod, zero_add, Nat.mod_mod]
    exact Nat.add_mul_mod_self_left r 3 (4 * t)
  generalize hq_def : 3 ^ k / 12 = q at hq_mod
  clear hq_def
  generalize hP_def : 3 ^ k = P at h27 hq_mod hcase hi hphase1
  have hq_pos : 1 ≤ q := by omega
  have hstep1 : ∀ m x c, P ≤ x → x + 8 < 2 * P → (x % 3) * 3 + 1 = c →
      commaSeq? 3 (P + r) m = some x → commaSeq? 3 (P + r) (m + 1) = some (x + c) := by
    intro m x c hx1 hx2 hc hm
    have hs := step_one_int (k := k) (x := x) c (by rw [hP_def]; omega)
      (by rw [hP_def]; omega) hc (by simpa [hP_def] using hm)
    simpa [hP_def] using hs
  have hstep2 : ∀ m r' c, 1 ≤ r' → r' ≤ 8 →
      commaNumber? 3 (2 * 3 ^ k - r') = some c →
      commaSeq? 3 (P + r) m = some (2 * P - r') →
      commaSeq? 3 (P + r) (m + 1) = some (2 * P - r' + c) := by
    intro m r' c hr1 hr8 hcn hm
    have hs := step_two_mul_sub (s := P + r) (n := m) hk hr1 hr8 hcn
      (by simpa [hP_def] using hm)
    simpa [hP_def] using hs
  have hex_avoid : ∃ n₀, (∃ v, 2 * P - 2 ≤ v ∧ commaSeq? 3 (P + r) n₀ = some v) ∧
      ∀ t < n₀, ∀ z, commaSeq? 3 (P + r) t = some z → z ≠ 2 * P - 5 := by
    rcases hcase with ⟨hm3, rfl | rfl | rfl⟩ | ⟨hm9, rfl | rfl⟩
    · obtain ⟨hq, _⟩ := hphase1 (q - 1) (by omega)
      rw [show P + 0 + 12 * (q - 1) = 2 * P - 15 by omega] at hq
      have hs1 := hstep1 _ _ 1 (by omega) (by omega) (by omega) hq
      have hs2 := hstep1 _ _ 4 (by omega) (by omega) (by omega) hs1
      have hs3 := hstep1 _ _ 7 (by omega) (by omega) (by omega) hs2
      have hs3' : commaSeq? 3 (P + 0) (3 * (q - 1) + 3) = some (2 * P - 3) := by
        convert hs3 using 2; omega
      have hs4 := hstep2 (3 * (q - 1) + 3) 3 1 (by omega) (by omega)
        (commaNumber?_three_two_mul_pow_sub (r := 3) hk (by omega) (by omega)) hs3'
      rw [show 2 * P - 3 + 1 = 2 * P - 2 by omega] at hs4
      exact ⟨3 * (q - 1) + 4, ⟨2 * P - 2, le_rfl, hs4⟩, fun t ht z hz ↦ by
        rcases lt_or_ge t (3 * (q - 1) + 1) with hle_prev | hgt_prev
        · obtain ⟨hprev, _⟩ := hphase1 (q - 1) (by omega)
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hle_prev) with rfl | hlt'
          · rw [hprev, Option.some.injEq] at hz; omega
          · have := strictMono_of_commaSeq? (by omega) hlt' hz hprev; omega
        · have ht_cases :
              t = 3 * (q - 1) + 1 ∨ t = 3 * (q - 1) + 2 ∨ t = 3 * (q - 1) + 3 := by omega
          rcases ht_cases with rfl | rfl | rfl
          · rw [hs1, Option.some.injEq] at hz; omega
          · rw [hs2, Option.some.injEq] at hz; omega
          · rw [hs3', Option.some.injEq] at hz; omega⟩
    · obtain ⟨hq, _⟩ := hphase1 (q - 1) (by omega)
      rw [show P + 3 + 12 * (q - 1) = 2 * P - 12 by omega] at hq
      have hs1 := hstep1 _ _ 1 (by omega) (by omega) (by omega) hq
      have hs2 := hstep1 _ _ 4 (by omega) (by omega) (by omega) hs1
      have hs2' : commaSeq? 3 (P + 3) (3 * (q - 1) + 2) = some (2 * P - 7) := by
        convert hs2 using 2; omega
      have hs3 := hstep2 (3 * (q - 1) + 2) 7 8 (by omega) (by omega)
        (commaNumber?_three_two_mul_pow_sub (r := 7) hk (by omega) (by omega)) hs2'
      rw [show 2 * P - 7 + 8 = 2 * P + 1 by omega] at hs3
      exact ⟨3 * (q - 1) + 3, ⟨2 * P + 1, by omega, hs3⟩, fun t ht z hz ↦ by
        rcases lt_or_ge t (3 * (q - 1) + 1) with hle_prev | hgt_prev
        · obtain ⟨hprev, _⟩ := hphase1 (q - 1) (by omega)
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hle_prev) with rfl | hlt'
          · rw [hprev, Option.some.injEq] at hz; omega
          · have := strictMono_of_commaSeq? (by omega) hlt' hz hprev; omega
        · have ht_cases : t = 3 * (q - 1) + 1 ∨ t = 3 * (q - 1) + 2 := by omega
          rcases ht_cases with rfl | rfl
          · rw [hs1, Option.some.injEq] at hz; omega
          · rw [hs2', Option.some.injEq] at hz; omega⟩
    · obtain ⟨hq, _⟩ := hphase1 (q - 1) (by omega)
      rw [show P + 6 + 12 * (q - 1) = 2 * P - 9 by omega] at hq
      have hs1 := hstep1 _ _ 1 (by omega) (by omega) (by omega) hq
      rw [show 2 * P - 9 + 1 = 2 * P - 8 by omega] at hs1
      have hs2 := hstep2 (3 * (q - 1) + 1) 8 4 (by omega) (by omega)
        (commaNumber?_three_two_mul_pow_sub (r := 8) hk (by omega) (by omega)) hs1
      rw [show 2 * P - 8 + 4 = 2 * P - 4 by omega] at hs2
      have hs3 := hstep2 (3 * (q - 1) + 1 + 1) 4 8 (by omega) (by omega)
        (commaNumber?_three_two_mul_pow_sub (r := 4) hk (by omega) (by omega)) hs2
      rw [show 2 * P - 4 + 8 = 2 * P + 4 by omega] at hs3
      exact ⟨3 * (q - 1) + 3, ⟨2 * P + 4, by omega, hs3⟩, fun t ht z hz ↦ by
        rcases lt_or_ge t (3 * (q - 1) + 1) with hle_prev | hgt_prev
        · obtain ⟨hprev, _⟩ := hphase1 (q - 1) (by omega)
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hle_prev) with rfl | hlt'
          · rw [hprev, Option.some.injEq] at hz; omega
          · have := strictMono_of_commaSeq? (by omega) hlt' hz hprev; omega
        · have ht_cases : t = 3 * (q - 1) + 1 ∨ t = 3 * (q - 1) + 2 := by omega
          rcases ht_cases with rfl | rfl
          · rw [hs1, Option.some.injEq] at hz; omega
          · rw [hs2, Option.some.injEq] at hz; omega⟩
    · obtain ⟨hq, hm2⟩ := hphase1 (q - 1) (by omega)
      rw [show P + 2 + 12 * (q - 1) = 2 * P - 19 by omega] at hq hm2
      have hs1 := hstep1 _ _ 7 (by omega) (by omega) (by omega) hq
      have hs2 := hstep1 _ _ 1 (by omega) (by omega) (by omega) hs1
      have hs3 := hstep1 _ _ 4 (by omega) (by omega) (by omega) hs2
      have hs3' : commaSeq? 3 (P + 2) (3 * (q - 1) + 3) = some (2 * P - 7) := by
        convert hs3 using 2; omega
      have hs4 := hstep2 (3 * (q - 1) + 3) 7 8 (by omega) (by omega)
        (commaNumber?_three_two_mul_pow_sub (r := 7) hk (by omega) (by omega)) hs3'
      rw [show 2 * P - 7 + 8 = 2 * P + 1 by omega] at hs4
      exact ⟨3 * (q - 1) + 4, ⟨2 * P + 1, by omega, hs4⟩, fun t ht z hz ↦ by
        rcases lt_or_ge t (3 * (q - 1) + 1) with hle_prev | hgt_prev
        · obtain ⟨hprev, _⟩ := hphase1 (q - 1) (by omega)
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hle_prev) with rfl | hlt'
          · rw [hprev, Option.some.injEq] at hz; omega
          · have := strictMono_of_commaSeq? (by omega) hlt' hz hprev; omega
        · have ht_cases :
              t = 3 * (q - 1) + 1 ∨ t = 3 * (q - 1) + 2 ∨ t = 3 * (q - 1) + 3 := by omega
          rcases ht_cases with rfl | rfl | rfl
          · rw [hs1, Option.some.injEq] at hz; omega
          · rw [hs2, Option.some.injEq] at hz; omega
          · rw [hs3', Option.some.injEq] at hz; omega⟩
    · obtain ⟨hq, _⟩ := hphase1 (q - 1) (by omega)
      rw [show P + 6 + 12 * (q - 1) = 2 * P - 15 by omega] at hq
      have hs1 := hstep1 _ _ 1 (by omega) (by omega) (by omega) hq
      have hs2 := hstep1 _ _ 4 (by omega) (by omega) (by omega) hs1
      have hs3 := hstep1 _ _ 7 (by omega) (by omega) (by omega) hs2
      have hs3' : commaSeq? 3 (P + 6) (3 * (q - 1) + 3) = some (2 * P - 3) := by
        convert hs3 using 2; omega
      have hs4 := hstep2 (3 * (q - 1) + 3) 3 1 (by omega) (by omega)
        (commaNumber?_three_two_mul_pow_sub (r := 3) hk (by omega) (by omega)) hs3'
      rw [show 2 * P - 3 + 1 = 2 * P - 2 by omega] at hs4
      exact ⟨3 * (q - 1) + 4, ⟨2 * P - 2, le_rfl, hs4⟩, fun t ht z hz ↦ by
        rcases lt_or_ge t (3 * (q - 1) + 1) with hle_prev | hgt_prev
        · obtain ⟨hprev, _⟩ := hphase1 (q - 1) (by omega)
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hle_prev) with rfl | hlt'
          · rw [hprev, Option.some.injEq] at hz; omega
          · have := strictMono_of_commaSeq? (by omega) hlt' hz hprev; omega
        · have ht_cases :
              t = 3 * (q - 1) + 1 ∨ t = 3 * (q - 1) + 2 ∨ t = 3 * (q - 1) + 3 := by omega
          rcases ht_cases with rfl | rfl | rfl
          · rw [hs1, Option.some.injEq] at hz; omega
          · rw [hs2, Option.some.injEq] at hz; omega
          · rw [hs3', Option.some.injEq] at hz; omega⟩
  obtain ⟨n₀, ⟨v, hv_ge, hn₀⟩, havoid⟩ := hex_avoid
  rcases lt_trichotomy i n₀ with hlt | rfl | hgt
  · exact havoid i hlt y hi
  · rw [hn₀, Option.some.injEq] at hi; omega
  · have := strictMono_of_commaSeq? (by omega) hgt hn₀ hi; omega

private lemma ne_two_mul_pow_sub_five_of_reach_skip {s m r k_m j y : ℕ} (hm : 3 ≤ m)
    (hcase : (3 ^ m % 12 = 3 ∧ (r = 0 ∨ r = 3 ∨ r = 6)) ∨ (3 ^ m % 12 = 9 ∧ (r = 2 ∨ r = 6)))
    (hkm : commaSeq? 3 s k_m = some (3 ^ m + r))
    (hj : commaSeq? 3 s j = some y) : y ≠ 2 * 3 ^ m - 5 := by
  have h27 : 27 ≤ 3 ^ m := three_pow_ge_twenty_seven hm
  rcases lt_trichotomy j k_m with hlt | rfl | hgt
  · have := strictMono_of_commaSeq? (by omega) hlt hj hkm; omega
  · rw [hkm, Option.some.injEq] at hj; omega
  · obtain ⟨d, rfl⟩ : ∃ d, j = k_m + d := ⟨j - k_m, by omega⟩
    rw [commaSeq?_add hkm d] at hj
    exact ne_two_mul_pow_sub_five_of_skip hm hcase hj

private lemma exists_higher_branch_of_terminating_commaSeq? {g : ℕ → ℕ+}
    (hg : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1))) {s d t : ℕ}
    (hg0 : (g 0).val = s) (hd : commaSeq? 3 s d = some t)
    (hstop : commaSeq? 3 s (d + 1) = none) :
    ∃ j < d, commaSeq? 3 s j = some (g j).val ∧
      (((g j).val = 1 ∧ (g (j + 1)).val = 6) ∨
        ∃ i, (g j).val = 2 * 3 ^ (i + 2) - 5 ∧ (g (j + 1)).val = 2 * 3 ^ (i + 2)) := by
  by_contra hno
  push Not at hno
  have hfollow : ∀ j, j ≤ d → ∀ y, commaSeq? 3 s j = some y → (g j).val = y := by
    intro j
    induction j with
    | zero => intro _ y hy; rw [commaSeq?_zero, Option.some.injEq] at hy; exact hy ▸ hg0
    | succ j ih =>
      intro hj z hz
      rcases hy_eq : commaSeq? 3 s j with _ | y
      · exfalso
        have hnone := commaSeq?_eq_none_of_eq_none hy_eq (by omega : j ≤ d)
        rw [hd] at hnone; simp at hnone
      · have hy_g := ih (by omega) y hy_eq
        have hsucc : commaSuccessor? 3 y = some z := by
          rw [commaSeq?_succ, hy_eq, Option.bind_some] at hz; exact hz
        have hmem_g : (g (j + 1)).val ∈ commaChildren 3 y := by
          rw [← hy_g]; exact mem_commaChildren_iff.mpr (hg j)
        have hle2 := card_commaChildren_le_two (by omega : 2 ≤ 3)
          (hy_g ▸ (g j).pos : 0 < y)
        rcases le_or_gt (commaChildren 3 y).card 1 with hle1 | hgt1
        · have hcard1 : (commaChildren 3 (g j).val).card = 1 := by
            rw [hy_g]
            exact le_antisymm hle1 (Finset.card_pos.mpr ⟨z,
              mem_commaChildren_iff.mpr (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild⟩)
          rw [← hy_g] at hsucc
          exact eq_of_commaChildGraph_adj_of_card_eq_one (hg j) hcard1 hsucc
        · have hcard2 : (commaChildren 3 y).card = 2 := by omega
          obtain ⟨hno1, hno2⟩ := hno j (by omega) (hy_g ▸ hy_eq)
          rcases (card_commaChildren_three_eq_two_iff (hy_g ▸ (g j).pos)).mp hcard2 with
            rfl | ⟨i, rfl⟩
          · rw [commaChildren_three_one] at hmem_g
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_g
            rcases hmem_g with h5 | h6
            · have hz_le : z ≤ 5 := (commaSuccessor?_eq_some_iff.mp hsucc).le
                (mem_commaChildren_iff.mp (by rw [commaChildren_three_one]; simp))
              have hz_mem := mem_commaChildren_iff.mpr
                (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild
              rw [commaChildren_three_one] at hz_mem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
              rcases hz_mem with rfl | rfl
              · exact h5
              · omega
            · exact False.elim (hno1 hy_g h6)
          · rw [commaChildren_three_branch i] at hmem_g
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_g
            rcases hmem_g with hlow | hhigh
            · have hz_le : z ≤ 2 * 3 ^ (i + 2) - 1 := (commaSuccessor?_eq_some_iff.mp hsucc).le
                (mem_commaChildren_iff.mp (by rw [commaChildren_three_branch i]; simp))
              have hz_mem := mem_commaChildren_iff.mpr
                (commaSuccessor?_eq_some_iff.mp hsucc).isCommaChild
              rw [commaChildren_three_branch i] at hz_mem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
              rcases hz_mem with rfl | rfl
              · exact hlow
              · omega
            · exact False.elim (hno2 i hy_g hhigh)
  have hgd := hfollow d le_rfl t hd
  have hnone : commaSuccessor? 3 t = none := by
    rw [commaSeq?_succ, hd, Option.bind_some] at hstop; exact hstop
  have hadj : IsCommaChild 3 t (g (d + 1)).val := by
    have h := hg d; rw [commaChildGraph_adj, hgd] at h; exact h
  exact commaSuccessor?_eq_none_iff.mp hnone _ hadj

private lemma false_of_meet_stairwayThree_of_not_on_stairwayThree {g : ℕ → ℕ+}
    (hg : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1)))
    (hnot : ∀ n, g 0 ≠ stairwayThree n) {M N : ℕ} (hMN : g M = stairwayThree N) : False := by
  have hback : ∀ k ≤ M, k ≤ N → g (M - k) = stairwayThree (N - k) := by
    intro k
    induction k with
    | zero => intro _ _; simpa using hMN
    | succ k ih =>
      intro hkM hkN
      have hstep := ih (by omega) (by omega)
      have hg_adj := hg (M - (k + 1))
      have hs_adj := stairwayThree_adj (N - (k + 1))
      rw [show M - (k + 1) + 1 = M - k by omega] at hg_adj
      rw [show N - (k + 1) + 1 = N - k by omega, ← hstep] at hs_adj
      exact (isOutForest_commaChildGraph 3).eq_of_adj_right hg_adj hs_adj
  rcases le_or_gt M N with hle | hgt
  · have h0 := hback M le_rfl hle
    rw [Nat.sub_self] at h0
    exact hnot (N - M) h0
  · have h0 := hback N (by omega) le_rfl
    rw [Nat.sub_self, stairwayThree_zero] at h0
    have hlt := strictMono_of_commaChildGraph_path hg (by omega : 0 < M - N)
    have hpos : 1 ≤ (g 0).val := (g 0).pos
    have hval : (g (M - N)).val = 1 := congrArg Subtype.val h0
    change (g 0).val < (g (M - N)).val at hlt
    omega

private lemma stairwayThree_val_ne_of_between {idx a b x : ℕ}
    (ha : (stairwayThree idx).val = a) (hb : (stairwayThree (idx + 1)).val = b)
    (hax : a < x) (hxb : x < b) (n : ℕ) : (stairwayThree n).val ≠ x := by
  have hmono : StrictMono (fun k ↦ (stairwayThree k).val) :=
    strictMono_of_commaChildGraph_path stairwayThree_adj
  rcases le_or_gt n idx with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · omega
    · have h1 : (stairwayThree n).val < (stairwayThree idx).val := hmono hlt
      omega
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hgt'
    · rw [← heq, hb]; omega
    · have h1 : (stairwayThree (idx + 1)).val < (stairwayThree n).val := hmono hgt'
      omega

private lemma stairwayThree_val_ne_seven (n : ℕ) : (stairwayThree n).val ≠ 7 :=
  stairwayThree_val_ne_of_between (idx := 1) (a := 5) (b := 12)
    (by decide) (by decide) (by omega) (by omega) n

private lemma stairwayThree_val_ne_thirty (n : ℕ) : (stairwayThree n).val ≠ 30 :=
  stairwayThree_val_ne_of_between (idx := 7) (a := 28) (b := 32)
    (by decide) (by decide) (by omega) (by omega) n

private lemma reach_mod3_zero_of_mod2_higher {h : ℕ} (hh : 1 ≤ h)
    {g : ℕ → ℕ+} (hg : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1)))
    (hg0 : (g 0).val = 2 * 3 ^ (4 * h + 2)) :
    ∃ d, 1 ≤ d ∧ (g d).val = 3 ^ (4 * h + 3) := by
  obtain ⟨dh, hdh⟩ := commaSeq?_three_higher_branch_mod2 hh
  have h27 : 27 ≤ 3 ^ (4 * h + 2) := three_pow_ge_twenty_seven (by omega)
  have h31 : 3 ^ (4 * h + 3) = 3 * 3 ^ (4 * h + 2) := pow_succ' 3 (4 * h + 2)
  have hdh_pos : 1 ≤ dh := by
    rcases dh with _ | dh
    · rw [commaSeq?_zero, Option.some.injEq, h31] at hdh; omega
    · exact Nat.succ_pos _
  refine ⟨dh, hdh_pos, follow_unbranched_commaSeq? hg hg0 hdh fun r hr w hw ↦ ?_⟩
  have hw_lo : 2 * 3 ^ (4 * h + 2) ≤ w := le_of_commaSeq?_eq_some (by omega) hw
  have hw_hi : w < 3 ^ (4 * h + 2 + 1) := by
    rw [show 4 * h + 2 + 1 = 4 * h + 3 by ring]
    exact strictMono_of_commaSeq? (by omega) hr hw hdh
  exact not_branchPoint_three_of_ne (by omega) (by omega) hw_hi (by omega)

private lemma false_of_infinitePath_mod3_higher (h : ℕ)
    {g : ℕ → ℕ+} (hg : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1)))
    (hg0 : (g 0).val = 2 * 3 ^ (4 * h + 3)) : False := by
  obtain ⟨hk3, h27_3, h34, hq15_3, -⟩ := mod3_sixty_props h
  generalize hq_def : 3 ^ (4 * h + 3) / 15 = q15 at hq15_3
  clear hq_def
  obtain ⟨n₁, hn₁⟩ := phase2_run_next (k := 4 * h + 3) 0 q15 12 2
    hk3 (by omega) rfl (by simp) (by omega)
  rw [add_zero, show 4 * h + 3 + 1 = 4 * (h + 1) by ring] at hn₁
  obtain ⟨n₂, hn₂_some, hn₂_none⟩ := commaSeq?_three_trans_mod0_two (h := h + 1) (by omega)
  have hd : commaSeq? 3 (2 * 3 ^ (4 * h + 3)) (n₁ + n₂) = some (3 ^ (4 * (h + 1) + 1) - 5) := by
    rw [commaSeq?_add hn₁ n₂, hn₂_some]
  have hd_stop : commaSeq? 3 (2 * 3 ^ (4 * h + 3)) (n₁ + n₂ + 1) = none := by
    rw [show n₁ + n₂ + 1 = n₁ + (n₂ + 1) by ring, commaSeq?_add hn₁ (n₂ + 1), hn₂_none]
  refine false_of_unbranched_stop hg hg0 hd hd_stop fun j hj y hy ↦ ?_
  have hy_lo : 2 * 3 ^ (4 * h + 3) ≤ y := le_of_commaSeq?_eq_some (by omega) hy
  have hy_hi : y < 3 ^ (4 * (h + 1) + 1) - 5 := strictMono_of_commaSeq? (by omega) hj hy hd
  rcases lt_or_ge y (3 ^ (4 * (h + 1))) with hlt4 | hge4
  · have hlt4' : y < 3 ^ (4 * h + 3 + 1) := by
      rw [show 4 * h + 3 + 1 = 4 * (h + 1) by ring]; exact hlt4
    exact not_branchPoint_three_of_ne hk3 (by omega) hlt4' (by omega)
  · have hk4 : 3 ≤ 4 * (h + 1) := by omega
    have h27_4 : 27 ≤ 3 ^ (4 * (h + 1)) := three_pow_ge_twenty_seven hk4
    have h35 : 3 ^ (4 * (h + 1) + 1) = 3 * 3 ^ (4 * (h + 1)) := pow_succ' 3 (4 * (h + 1))
    refine not_branchPoint_three_of_ne hk4 hge4 (by omega) ?_
    have hm12 : 3 ^ (4 * (h + 1)) % 12 = 9 := by
      have hp := (mod0_sixty_props (h := h + 1) (by omega)).2.2.2.2; omega
    exact ne_two_mul_pow_sub_five_of_reach_skip hk4
      (Or.inr ⟨hm12, Or.inl rfl⟩) hn₁ hy

private lemma false_of_infinitePath_mod0_higher_of_not_on_stairway {h : ℕ} (hh : 1 ≤ h)
    {g : ℕ → ℕ+} (hg : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1)))
    (hg0 : (g 0).val = 2 * 3 ^ (4 * h))
    (hnot : ∀ n, g 0 ≠ stairwayThree n) : False := by
  obtain ⟨hk, h27, h31, hq15, -⟩ := mod0_sixty_props hh
  generalize hq_def : 3 ^ (4 * h) / 15 = q at hq15
  clear hq_def
  have hrun0 := commaSeq?_three_mul_three_of_leadingDigit_two (k := 4 * h)
    (x := 2 * 3 ^ (4 * h)) (q - 1) (by omega) (by rw [h31]; omega)
  rw [show 2 * 3 ^ (4 * h) + 15 * (q - 1) = 3 ^ (4 * h + 1) - 21 by rw [h31]; omega] at hrun0
  have hmod21 : (3 ^ (4 * h + 1) - 21) % 3 = 0 := by rw [h31]; omega
  have hr1 := step_two_int (k := 4 * h) 2 (by omega) (by rw [h31]; omega) (by omega) hrun0
  have hr2 := step_two_int (k := 4 * h) 8 (by omega) (by rw [h31]; omega) (by omega) hr1
  have hr3 := step_two_int (k := 4 * h) 5 (by omega) (by rw [h31]; omega) (by omega) hr2
  have hrun : commaSeq? 3 (2 * 3 ^ (4 * h)) (3 * q) = some (3 ^ (4 * h + 1) - 6) := by
    convert hr3 using 2 <;> [omega; (rw [h31]; omega)]
  have hs1 := step_pow_sub hk (by omega) (by omega)
    (commaNumber?_three_pow_succ_sub (r := 6) hk (by omega) (by omega)) hrun
  rw [show 3 ^ (4 * h + 1) - 6 + 2 = 3 ^ (4 * h + 1) - 4 by omega] at hs1
  have hs2 := step_pow_sub hk (by omega) (by omega)
    (commaNumber?_three_pow_succ_sub (r := 4) hk (by omega) (by omega)) hs1
  rw [show 3 ^ (4 * h + 1) - 4 + 7 = 3 ^ (4 * h + 1) + 3 by omega,
    show 3 * q + 1 + 1 = 3 * q + 2 by ring] at hs2
  obtain ⟨n2, hn2⟩ := commaSeq?_three_trans_mod1_three hh
  obtain ⟨n3, hn3⟩ := commaSeq?_three_trans_mod2_two hh
  obtain ⟨n4, hn4⟩ := commaSeq?_three_trans_mod3_six h
  obtain ⟨n5, hn5⟩ := commaSeq?_three_trans_mod0_six (h := h + 1) (by omega)
  obtain ⟨n6, hn6⟩ := commaSeq?_three_trans_mod1_six (h := h + 1) (by omega)
  obtain ⟨n7, hn7_some, hn7_none⟩ := commaSeq?_three_trans_mod2_zero (h := h + 1) (by omega)
  have h44 : 4 * (h + 1) = 4 * h + 4 := by ring
  rw [h44] at hn5 hn6 hn7_some hn7_none
  have hch2 : ∃ d, commaSeq? 3 (3 ^ (4 * h + 1) + 3) d = some (3 ^ (4 * h + 3) + 6) :=
    chain_some ⟨n2, hn2⟩ ⟨n3, hn3⟩
  have hch3 : ∃ d, commaSeq? 3 (3 ^ (4 * h + 1) + 3) d = some (3 ^ (4 * h + 4) + 6) :=
    chain_some hch2 ⟨n4, hn4⟩
  have hch4 : ∃ d, commaSeq? 3 (3 ^ (4 * h + 1) + 3) d = some (3 ^ (4 * h + 5) + 6) :=
    chain_some hch3 ⟨n5, hn5⟩
  obtain ⟨m5, hm5⟩ := chain_some hch4 ⟨n6, hn6⟩
  have hd : commaSeq? 3 (2 * 3 ^ (4 * h)) ((3 * q + 2) + m5 + n7) =
      some (3 ^ (4 * h + 7) - 5) := by
    rw [add_assoc (3 * q + 2), commaSeq?_add hs2, commaSeq?_add hm5, hn7_some]
  have hd_stop : commaSeq? 3 (2 * 3 ^ (4 * h)) ((3 * q + 2) + m5 + n7 + 1) = none := by
    rw [show (3 * q + 2) + m5 + n7 + 1 = (3 * q + 2) + (m5 + (n7 + 1)) by ring,
      commaSeq?_add hs2, commaSeq?_add hm5, hn7_none]
  obtain ⟨j, hj, hy_seq, hbr1 | ⟨i, hbr_y, hbr_z⟩⟩ :=
    exists_higher_branch_of_terminating_commaSeq? hg hg0 hd hd_stop
  · have hgj_lo : 2 * 3 ^ (4 * h) ≤ (g j).val := le_of_commaSeq?_eq_some (by omega) hy_seq
    omega
  · have hgj_lo : 2 * 3 ^ (4 * h) ≤ (g j).val := le_of_commaSeq?_eq_some (by omega) hy_seq
    have hgj_hi : (g j).val < 3 ^ (4 * h + 7) - 5 :=
      strictMono_of_commaSeq? (by omega) hj hy_seq hd
    have hge_low : 4 * h ≤ i + 2 := by
      by_contra hlt
      have hpow : 3 ^ (i + 2 + 1) ≤ 3 ^ (4 * h) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3i : 3 ^ (i + 2 + 1) = 3 * 3 ^ (i + 2) := pow_succ' 3 (i + 2)
      omega
    have hle_high : i + 2 ≤ 4 * h + 6 := by
      by_contra hgt
      have hpow : 3 ^ (4 * h + 7) ≤ 3 ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨d, hd_eq⟩ : ∃ d, i + 2 = 4 * h + d := ⟨i + 2 - 4 * h, by omega⟩
    have hd_le : d ≤ 6 := by omega
    rw [hd_eq] at hbr_y hbr_z
    have gtail : ∀ n, (commaChildGraph 3).Adj (g (n + (j + 1))) (g (n + 1 + (j + 1))) :=
      fun n ↦ by convert hg (n + (j + 1)) using 2; ring
    interval_cases d
    · simp only [add_zero] at hbr_y; omega
    · have hm12 : 3 ^ (4 * h + 1) % 12 = 3 := by
        have hp := (mod1_sixty_props hh).2.2.2.2; omega
      exact ne_two_mul_pow_sub_five_of_reach_skip (by omega)
        (Or.inl ⟨hm12, Or.inr (Or.inl rfl)⟩) hs2 hy_seq hbr_y
    · obtain ⟨dh, _, hdh⟩ := reach_mod3_zero_of_mod2_higher hh gtail (by simpa using hbr_z)
      obtain ⟨N_st, -, hSt, -⟩ := stairwayThree_visit_mod3 h
      exact false_of_meet_stairwayThree_of_not_on_stairwayThree hg hnot
        (Subtype.ext (hdh.trans hSt.symm))
    · exact false_of_infinitePath_mod3_higher h gtail (by simpa using hbr_z)
    · obtain ⟨k4, hk4⟩ := hch3
      rw [← h44] at hk4
      have hm12 : 3 ^ (4 * (h + 1)) % 12 = 9 := by
        have hp := (mod0_sixty_props (h := h + 1) (by omega)).2.2.2.2; omega
      exact ne_two_mul_pow_sub_five_of_reach_skip (by omega)
        (Or.inr ⟨hm12, Or.inr rfl⟩)
        (by rw [commaSeq?_add hs2]; exact hk4) hy_seq hbr_y
    · obtain ⟨k5, hk5⟩ := hch4
      rw [show 4 * h + 5 = 4 * (h + 1) + 1 by ring] at hk5 hbr_y
      have hm12 : 3 ^ (4 * (h + 1) + 1) % 12 = 3 := by
        have hp := (mod1_sixty_props (h := h + 1) (by omega)).2.2.2.2; omega
      exact ne_two_mul_pow_sub_five_of_reach_skip (by omega)
        (Or.inl ⟨hm12, Or.inr (Or.inr rfl)⟩)
        (by rw [commaSeq?_add hs2]; exact hk5) hy_seq hbr_y
    · rw [show 4 * h + 6 = 4 * (h + 1) + 2 by ring] at hbr_z
      obtain ⟨dh, _, hdh⟩ := reach_mod3_zero_of_mod2_higher (h := h + 1) (by omega)
        gtail (by simpa using hbr_z)
      obtain ⟨N_st, -, hSt, -⟩ := stairwayThree_visit_mod3 (h + 1)
      exact false_of_meet_stairwayThree_of_not_on_stairwayThree hg hnot
        (Subtype.ext (hdh.trans hSt.symm))

private lemma stairwayThree_val_ne_two_mul_mod1 {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    (stairwayThree n).val ≠ 2 * 3 ^ (4 * h + 1) := by
  have h27 : 27 ≤ 3 ^ (4 * h + 1) := three_pow_ge_twenty_seven (by omega)
  rcases n with _ | m
  · simp only [stairwayThree_zero, PNat.val_ofNat]; omega
  · intro heq
    have hadj1 : IsCommaChild 3 (stairwayThree m).val (2 * 3 ^ (4 * h + 1)) := by
      rw [← heq]; exact (commaChildGraph_adj (b := 3) (i := _) (j := _)).mp (stairwayThree_adj m)
    have hadj2 : IsCommaChild 3 (2 * 3 ^ (4 * h + 1) - 5) (2 * 3 ^ (4 * h + 1)) := by
      have hm := commaChildren_three_branch (4 * h - 1)
      rw [show 4 * h - 1 + 2 = 4 * h + 1 by omega] at hm
      exact mem_commaChildren_iff.mp (by rw [hm]; simp)
    have hm_eq : (stairwayThree m).val = 2 * 3 ^ (4 * h + 1) - 5 :=
      isCommaChild_left_unique (by omega) hadj1 hadj2
    rw [stairwayThree_succ_val, hm_eq, stairwayThreeStep_mod1 hh] at heq
    omega

private lemma false_of_infinitePath_mod1_higher {h : ℕ} (hh : 1 ≤ h)
    {g : ℕ → ℕ+} (hg : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1)))
    (hg0 : (g 0).val = 2 * 3 ^ (4 * h + 1)) : False := by
  obtain ⟨hk, h27, h31, hq, -⟩ := mod1_sixty_props hh
  generalize hq_def : 3 ^ (4 * h + 1) / 15 = q at hq
  clear hq_def
  have hnot : ∀ n, g 0 ≠ stairwayThree n := fun n heq ↦
    stairwayThree_val_ne_two_mul_mod1 hh n ((congrArg Subtype.val heq).symm.trans hg0)
  have h26 : ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 1)) n = some (3 ^ (4 * h + 2) + 6) := by
    have hrun := phase2_run_next (k := 4 * h + 1) 0 (q - 1) 18 6
      hk (by omega) rfl (by simp) (by omega)
    rwa [show 4 * h + 1 + 1 = 4 * h + 2 by omega] at hrun
  have h33 : ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 1)) n = some (3 ^ (4 * h + 3) + 3) :=
    chain_some h26 (commaSeq?_three_trans_mod2_six hh)
  have h03 : ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 1)) n = some (3 ^ (4 * (h + 1)) + 3) := by
    have hstep := commaSeq?_three_trans_mod3_three h
    rw [show 4 * h + 4 = 4 * (h + 1) by ring] at hstep
    exact chain_some h33 hstep
  have h10 : ∃ n, commaSeq? 3 (2 * 3 ^ (4 * h + 1)) n = some (3 ^ (4 * (h + 1) + 1)) :=
    chain_some h03 (commaSeq?_three_trans_mod0_three (h := h + 1) (by omega))
  obtain ⟨n₁, hn₁⟩ := h10
  obtain ⟨n₂, hn₂_some, hn₂_none⟩ := commaSeq?_three_trans_mod1_zero (h := h + 1) (by omega)
  have hd : commaSeq? 3 (2 * 3 ^ (4 * h + 1)) (n₁ + n₂) = some (3 ^ (4 * (h + 1) + 2) - 5) := by
    rw [commaSeq?_add hn₁ n₂, hn₂_some]
  have hd_stop : commaSeq? 3 (2 * 3 ^ (4 * h + 1)) (n₁ + n₂ + 1) = none := by
    rw [show n₁ + n₂ + 1 = n₁ + (n₂ + 1) by ring, commaSeq?_add hn₁ (n₂ + 1), hn₂_none]
  obtain ⟨j, hj, hy_seq, hbr1 | ⟨i, hbr_y, hbr_z⟩⟩ :=
    exists_higher_branch_of_terminating_commaSeq? hg hg0 hd hd_stop
  · have hy_lo : 2 * 3 ^ (4 * h + 1) ≤ (g j).val := le_of_commaSeq?_eq_some (by omega) hy_seq
    omega
  · have hy_lo : 2 * 3 ^ (4 * h + 1) ≤ (g j).val := le_of_commaSeq?_eq_some (by omega) hy_seq
    have hy_hi : (g j).val < 3 ^ (4 * (h + 1) + 2) - 5 :=
      strictMono_of_commaSeq? (by omega) hj hy_seq hd
    have hge_low : 4 * h + 1 ≤ i + 2 := by
      by_contra hlt
      have hpow : 3 ^ (i + 2 + 1) ≤ 3 ^ (4 * h + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3i : 3 ^ (i + 2 + 1) = 3 * 3 ^ (i + 2) := pow_succ' 3 (i + 2)
      omega
    have hle_high : i + 2 ≤ 4 * h + 5 := by
      by_contra hgt
      have hpow : 3 ^ (4 * (h + 1) + 2) ≤ 3 ^ (i + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨d, hd_eq⟩ : ∃ d, i + 2 = 4 * h + 1 + d := ⟨i + 2 - (4 * h + 1), by omega⟩
    have hd_le : d ≤ 4 := by omega
    rw [hd_eq] at hbr_y hbr_z
    have gtail : ∀ n, (commaChildGraph 3).Adj (g (n + (j + 1))) (g (n + 1 + (j + 1))) :=
      fun n ↦ by convert hg (n + (j + 1)) using 2; ring
    interval_cases d
    · simp only [add_zero] at hbr_y; omega
    · obtain ⟨k26, hk26⟩ := h26
      have hm12 : 3 ^ (4 * h + 2) % 12 = 9 := by
        have hp := (mod2_sixty_props hh).2.2.2.2; omega
      exact ne_two_mul_pow_sub_five_of_reach_skip (by omega)
        (Or.inr ⟨hm12, Or.inr rfl⟩) hk26 hy_seq hbr_y
    · obtain ⟨k33, hk33⟩ := h33
      have hm12 : 3 ^ (4 * h + 3) % 12 = 3 := by
        have hp := (mod3_sixty_props h).2.2.2.2; omega
      exact ne_two_mul_pow_sub_five_of_reach_skip (by omega)
        (Or.inl ⟨hm12, Or.inr (Or.inl rfl)⟩) hk33 hy_seq hbr_y
    · rw [show 4 * h + 1 + 3 = 4 * (h + 1) by ring] at hbr_z
      exact false_of_infinitePath_mod0_higher_of_not_on_stairway (h := h + 1) (by omega) gtail
        (by simpa using hbr_z) fun n h_eq ↦
          false_of_meet_stairwayThree_of_not_on_stairwayThree hg hnot h_eq
    · rw [show 4 * h + 1 + 4 = 4 * (h + 1) + 1 by ring] at hbr_y
      have hm12 : 3 ^ (4 * (h + 1) + 1) % 12 = 3 := by
        have hp := (mod1_sixty_props (h := h + 1) (by omega)).2.2.2.2; omega
      exact ne_two_mul_pow_sub_five_of_reach_skip (by omega)
        (Or.inl ⟨hm12, Or.inl rfl⟩) hn₁ hy_seq hbr_y

private lemma false_of_infinitePath_fiftyFour {g : ℕ → ℕ+}
    (hg : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1))) (hg0 : (g 0).val = 54) : False := by
  have h83 : commaSeq? 3 54 6 = some (3 ^ 4 + 2) := by decide
  obtain ⟨n₁, hn₁_some, hn₁_none⟩ := commaSeq?_three_trans_mod0_two (h := 1) (by omega)
  have hd : commaSeq? 3 54 (6 + n₁) = some (3 ^ 5 - 5) := by
    rw [commaSeq?_add h83 n₁, hn₁_some]
  have hd_stop : commaSeq? 3 54 (6 + n₁ + 1) = none := by
    rw [show 6 + n₁ + 1 = 6 + (n₁ + 1) by ring, commaSeq?_add h83 (n₁ + 1), hn₁_none]
  refine false_of_unbranched_stop hg hg0 hd hd_stop fun j hj y hy ↦ ?_
  rcases lt_or_ge j 6 with hj6 | hj6
  · have hunbr6 : ∀ i < 6, ∀ z, commaSeq? 3 54 i = some z → (commaChildren 3 z).card ≤ 1 := by
      decide
    exact hunbr6 j hj6 y hy
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj6
    rw [commaSeq?_add h83 d] at hy
    have hy_lo : 3 ^ 4 + 2 ≤ y := le_of_commaSeq?_eq_some (by omega) hy
    have hy_hi : y < 3 ^ 5 - 5 :=
      strictMono_of_commaSeq? (by omega) hj (by rwa [commaSeq?_add h83]) hd
    refine not_branchPoint_three_of_ne (k := 4) (by omega) (by omega) (by omega) ?_
    exact ne_two_mul_pow_sub_five_of_skip (k := 4) (r := 2) (by omega)
      (Or.inr ⟨by decide, Or.inl rfl⟩) hy

private lemma false_of_infinitePath_eightyFour {g : ℕ → ℕ+}
    (hg : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1))) (hg0 : (g 0).val = 84) : False := by
  have hnot : ∀ n, g 0 ≠ stairwayThree n := fun n h ↦
    stairwayThree_val_ne_of_between (idx := 20) (a := 82) (b := 86)
      (by decide) (by decide) (by omega) (by omega) n ((congrArg Subtype.val h).symm.trans hg0)
  have h84 : ∃ n, commaSeq? 3 84 n = some (3 ^ 4 + 3) := ⟨0, rfl⟩
  obtain ⟨n₁, hn₁⟩ := chain_some h84 (commaSeq?_three_trans_mod0_three (h := 1) (by omega))
  obtain ⟨n₂, hn₂_some, hn₂_none⟩ := commaSeq?_three_trans_mod1_zero (h := 1) (by omega)
  have hd : commaSeq? 3 84 (n₁ + n₂) = some (3 ^ 6 - 5) := by
    rw [commaSeq?_add hn₁ n₂, hn₂_some]
  have hd_stop : commaSeq? 3 84 (n₁ + n₂ + 1) = none := by
    rw [show n₁ + n₂ + 1 = n₁ + (n₂ + 1) by ring, commaSeq?_add hn₁ (n₂ + 1), hn₂_none]
  obtain ⟨j, hj, hy_seq, hbr1 | ⟨i, hbr_y, hbr_z⟩⟩ :=
    exists_higher_branch_of_terminating_commaSeq? hg hg0 hd hd_stop
  · have := le_of_commaSeq?_eq_some (by omega) hy_seq; omega
  · have hgj_lo := le_of_commaSeq?_eq_some (by omega) hy_seq
    have hgj_hi : (g j).val < 3 ^ 6 - 5 := strictMono_of_commaSeq? (by omega) hj hy_seq hd
    have hge_low : 4 ≤ i + 2 := by
      by_contra hlt
      have hpow : 3 ^ (i + 2) ≤ 3 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hle_high : i + 2 ≤ 5 := by
      by_contra hgt
      have hpow : 3 ^ 6 ≤ 3 ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have gtail : ∀ n, (commaChildGraph 3).Adj (g (n + (j + 1))) (g (n + 1 + (j + 1))) :=
      fun n ↦ by convert hg (n + (j + 1)) using 2; ring
    rcases (by omega : i + 2 = 4 ∨ i + 2 = 5) with hm4 | hm5
    · rw [hm4] at hbr_z
      exact false_of_infinitePath_mod0_higher_of_not_on_stairway (h := 1) le_rfl gtail
        (by simpa using hbr_z) fun n h_eq ↦
          false_of_meet_stairwayThree_of_not_on_stairwayThree hg hnot h_eq
    · rw [hm5] at hbr_z
      exact false_of_infinitePath_mod1_higher (h := 1) le_rfl gtail (by simpa using hbr_z)

private lemma false_of_infinitePath_seventeen {g : ℕ → ℕ+}
    (hg : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1))) (hg0 : (g 0).val = 17) : False := by
  have hunbr7 : ∀ i < 7, ∀ y, commaSeq? 3 17 i = some y → (commaChildren 3 y).card ≤ 1 := by
    decide
  have h49 := follow_unbranched_commaSeq? hg hg0 (by decide : commaSeq? 3 17 7 = some 49) hunbr7
  have hch : (g 8).val ∈ ({53, 54} : Finset ℕ) := by
    have hm : (g 8).val ∈ commaChildren 3 (g 7).val := mem_commaChildren_iff.mpr (hg 7)
    rw [h49, show (49 : ℕ) = 2 * 3 ^ (1 + 2) - 5 by decide,
      commaChildren_three_branch 1] at hm
    exact hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hch
  rcases hch with h53 | h54
  · have hunbr4 : ∀ i < 4, ∀ y, commaSeq? 3 53 i = some y → (commaChildren 3 y).card ≤ 1 := by
      decide
    exact false_of_unbranched_stop (fun n ↦ hg (n + 8)) h53
      (by decide : commaSeq? 3 53 4 = some 76) (by decide : commaSeq? 3 53 5 = none) hunbr4
  · exact false_of_infinitePath_fiftyFour (fun n ↦ hg (n + 8)) h54

private lemma false_of_infinitePath_bad_branch_mod0 {f : ℕ → ℕ+} (hf0 : f 0 = 1)
    (hf : ∀ n, (commaChildGraph 3).Adj (f n) (f (n + 1))) {h k : ℕ} (hh : 1 ≤ h)
    (hk_ne : f (k + 1) ≠ stairwayThree (k + 1))
    (hfk : (f k).val = 2 * 3 ^ (4 * h) - 5) : False := by
  obtain ⟨hk, h27, h31, hq15, -⟩ := mod0_sixty_props hh
  obtain ⟨i, hi_eq⟩ : ∃ i, 4 * h = i + 2 := ⟨4 * h - 2, by omega⟩
  have hmem : (f (k + 1)).val ∈ ({2 * 3 ^ (4 * h) - 1, 2 * 3 ^ (4 * h)} : Finset ℕ) := by
    have hch : (f (k + 1)).val ∈ commaChildren 3 (f k).val := mem_commaChildren_iff.mpr (hf k)
    rw [hfk, hi_eq, commaChildren_three_branch i] at hch; rwa [← hi_eq] at hch
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have ftail : ∀ n, (commaChildGraph 3).Adj (f (n + (k + 1))) (f (n + 1 + (k + 1))) :=
    fun n ↦ by convert hf (n + (k + 1)) using 2; ring
  generalize hq_def : 3 ^ (4 * h) / 15 = q at hq15
  clear hq_def
  have hq_pos : 1 ≤ q := by omega
  rcases hmem with hg1 | hg1
  · have hstep1 := step_two_mul_sub (s := 2 * 3 ^ (4 * h) - 1) (n := 0) hk (by omega) (by omega)
      (commaNumber?_three_two_mul_pow_sub (r := 1) hk (by omega) (by omega)) (commaSeq?_zero 3 _)
    simp only [zero_add] at hstep1
    rw [show 2 * 3 ^ (4 * h) - 1 + 8 = 2 * 3 ^ (4 * h) + 7 by omega] at hstep1
    have hrun := commaSeq?_three_mul_three_of_leadingDigit_two (k := 4 * h)
      (x := 2 * 3 ^ (4 * h) + 7) (q - 1) (by omega) (by rw [h31]; omega)
    rw [show 2 * 3 ^ (4 * h) + 7 + 15 * (q - 1) = 3 ^ (4 * h + 1) - 14 by omega] at hrun
    have hs1 := step_two_int (k := 4 * h) 5 (by omega) (by omega) (by omega) hrun
    have hs2 := step_two_int (k := 4 * h) 2 (by omega) (by omega) (by omega) hs1
    rw [show 3 ^ (4 * h + 1) - 14 + 5 + 2 = 3 ^ (4 * h + 1) - 7 by omega] at hs2
    have hs3 := step_pow_sub hk (by omega) (by omega)
      (commaNumber?_three_pow_succ_sub (r := 7) hk (by omega) (by omega)) hs2
    rw [show 3 ^ (4 * h + 1) - 7 + 7 = 3 ^ (4 * h + 1) by omega,
      show 3 * (q - 1) + 1 + 1 + 1 = 3 * (q - 1) + 3 by ring] at hs3
    obtain ⟨n2, hn2_some, hn2_none⟩ := commaSeq?_three_trans_mod1_zero hh
    have hd : commaSeq? 3 (f (k + 1)).val (1 + (3 * (q - 1) + 3) + n2) =
        some (3 ^ (4 * h + 2) - 5) := by
      rw [hg1, add_assoc 1, commaSeq?_add hstep1, commaSeq?_add hs3, hn2_some]
    have hd_stop : commaSeq? 3 (f (k + 1)).val (1 + (3 * (q - 1) + 3) + n2 + 1) = none := by
      rw [hg1, show 1 + (3 * (q - 1) + 3) + n2 + 1 = 1 + ((3 * (q - 1) + 3) + (n2 + 1)) by ring,
        commaSeq?_add hstep1, commaSeq?_add hs3, hn2_none]
    refine false_of_unbranched_stop ftail (by simp [hg1]) hd hd_stop fun j hj y hy ↦ ?_
    rw [hg1] at hy hd
    have hy_lo : 2 * 3 ^ (4 * h) - 1 ≤ y := le_of_commaSeq?_eq_some (by omega) hy
    have hy_hi : y < 3 ^ (4 * h + 2) - 5 := strictMono_of_commaSeq? (by omega) hj hy hd
    rcases lt_or_ge y (3 ^ (4 * h + 1)) with hlt1 | hge1
    · exact not_branchPoint_three_of_ne hk (by omega) hlt1 (by omega)
    · have hk1 : 3 ≤ 4 * h + 1 := by omega
      have h27_1 : 27 ≤ 3 ^ (4 * h + 1) := three_pow_ge_twenty_seven hk1
      have h32 : 3 ^ (4 * h + 2) = 3 * 3 ^ (4 * h + 1) := pow_succ' 3 (4 * h + 1)
      have h32' : 3 ^ (4 * h + 1 + 1) = 3 ^ (4 * h + 2) := by
        rw [show 4 * h + 1 + 1 = 4 * h + 2 by ring]
      have hm12 : 3 ^ (4 * h + 1) % 12 = 3 := by
        have hp := (mod1_sixty_props hh).2.2.2.2; omega
      have hreach : commaSeq? 3 (2 * 3 ^ (4 * h) - 1) (1 + (3 * (q - 1) + 3)) =
          some (3 ^ (4 * h + 1)) := by
        rw [commaSeq?_add hstep1]; exact hs3
      exact not_branchPoint_three_of_ne hk1 hge1 (by omega)
        (ne_two_mul_pow_sub_five_of_reach_skip hk1 (Or.inl ⟨hm12, Or.inl rfl⟩) hreach hy)
  · refine false_of_infinitePath_mod0_higher_of_not_on_stairway hh ftail (by simpa using hg1)
      fun n h_eq ↦ ?_
    obtain ⟨-, heq_prefix⟩ := eq_of_commaChildGraph_path_eq_at hf stairwayThree_adj hf0
      (by simpa using h_eq)
    exact hk_ne (heq_prefix (k + 1) le_rfl)

private lemma false_of_infinitePath_mod3_lower (h : ℕ)
    {g : ℕ → ℕ+} (hg : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1)))
    (hg0 : (g 0).val = 2 * 3 ^ (4 * h + 3) - 1) : False := by
  obtain ⟨hk3, h27_3, h34, hq15_3, -⟩ := mod3_sixty_props h
  generalize hq_def : 3 ^ (4 * h + 3) / 15 = q15 at hq15_3
  clear hq_def
  have hstep_3 := step_two_mul_sub (s := 2 * 3 ^ (4 * h + 3) - 1) (n := 0)
    hk3 (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 1) hk3 (by omega) (by omega)) (commaSeq?_zero 3 _)
  simp only [zero_add] at hstep_3
  rw [show 2 * 3 ^ (4 * h + 3) - 1 + 8 = 2 * 3 ^ (4 * h + 3) + 7 by omega] at hstep_3
  have hrun0 := commaSeq?_three_mul_three_of_leadingDigit_two (k := 4 * h + 3)
    (x := 2 * 3 ^ (4 * h + 3) + 7) (q15 - 1) (by omega) (by rw [h34]; omega)
  rw [show 2 * 3 ^ (4 * h + 3) + 7 + 15 * (q15 - 1) = 3 ^ (4 * h + 4) - 20 by
    rw [h34]; omega] at hrun0
  have hmod20 : (3 ^ (4 * h + 4) - 20) % 3 = 1 := by rw [h34]; omega
  have hr1 := step_two_int (k := 4 * h + 3) 5 (by omega) (by rw [h34]; omega) (by omega) hrun0
  have hr2 := step_two_int (k := 4 * h + 3) 2 (by omega) (by rw [h34]; omega) (by omega) hr1
  have hr3 := step_two_int (k := 4 * h + 3) 8 (by omega) (by rw [h34]; omega) (by omega) hr2
  have hrun_end : commaSeq? 3 (2 * 3 ^ (4 * h + 3) + 7) (3 * q15) =
      some (3 ^ (4 * h + 4) - 5) := by
    convert hr3 using 2 <;> [omega; (rw [h34]; omega)]
  have hstop_end := commaSeq?_three_stop_of_commaNumber? (by omega) hrun_end
    (commaNumber?_three_pow_succ_sub (r := 5) hk3 (by omega) (by omega))
  have hd_end : commaSeq? 3 (2 * 3 ^ (4 * h + 3) - 1) (1 + 3 * q15) =
      some (3 ^ (4 * h + 4) - 5) := by
    rw [commaSeq?_add hstep_3]; exact hrun_end
  have hd_end_stop : commaSeq? 3 (2 * 3 ^ (4 * h + 3) - 1) (1 + 3 * q15 + 1) = none := by
    rw [show 1 + 3 * q15 + 1 = 1 + (3 * q15 + 1) by ring, commaSeq?_add hstep_3]; exact hstop_end
  refine false_of_unbranched_stop hg hg0 hd_end hd_end_stop fun j hj y hy ↦ ?_
  have hy_lo : 2 * 3 ^ (4 * h + 3) - 1 ≤ y := le_of_commaSeq?_eq_some (by omega) hy
  have hy_hi : y < 3 ^ (4 * h + 3 + 1) := by
    rw [show 4 * h + 3 + 1 = 4 * h + 4 by ring]
    have := strictMono_of_commaSeq? (by omega) hj hy hd_end; omega
  exact not_branchPoint_three_of_ne hk3 (by omega) hy_hi (by omega)

private lemma commaSeq?_three_lower_branch_mod2_reach_mod3 {h : ℕ} (hh1 : 1 ≤ h) :
    ∃ d, commaSeq? 3 (2 * 3 ^ (4 * h + 2) - 1) d = some (2 * 3 ^ (4 * h + 3) - 5) := by
  obtain ⟨hk2, h27_2, -, hq15_2, -⟩ := mod2_sixty_props hh1
  generalize hq2_def : 3 ^ (4 * h + 2) / 15 = q2 at hq15_2
  have hstep1 := step_two_mul_sub (s := 2 * 3 ^ (4 * h + 2) - 1) (n := 0)
    hk2 (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 1) hk2 (by omega) (by omega)) (commaSeq?_zero 3 _)
  simp only at hstep1
  rw [show 2 * 3 ^ (4 * h + 2) - 1 + 8 = 2 * 3 ^ (4 * h + 2) + 7 by omega] at hstep1
  have hrun2 := phase2_run_next (k := 4 * h + 2) 7 q2 2 2
    hk2 (by omega) rfl (by simp) (by omega)
  rw [show 4 * h + 2 + 1 = 4 * h + 3 by ring] at hrun2
  obtain ⟨d₁, hd₁⟩ := chain_some ⟨1, hstep1⟩ hrun2
  obtain ⟨hk3, h27_3, -, -, hq3⟩ := mod3_sixty_props h
  generalize hq3_def : 3 ^ (4 * h + 3) / 12 = q3 at hq3
  have hrun3 := commaSeq?_three_mul_three_of_leadingDigit_one (k := 4 * h + 3)
    (x := 3 ^ (4 * h + 3) + 2) (q3 - 1) (by omega) (by omega)
  rw [show 3 ^ (4 * h + 3) + 2 + 12 * (q3 - 1) = 2 * 3 ^ (4 * h + 3) - 13 by omega] at hrun3
  have hm2_3 : (2 * 3 ^ (4 * h + 3) - 13) % 3 = 2 := by
    rw [← hq3, show 2 * (12 * q3 + 3) - 13 = 3 * (8 * q3 - 3) + 2 by omega]; omega
  have hs1 := step_one_int (k := 4 * h + 3) 7 (by omega) (by omega) (by simp [hm2_3]) hrun3
  rw [show 2 * 3 ^ (4 * h + 3) - 13 + 7 = 2 * 3 ^ (4 * h + 3) - 6 by omega] at hs1
  have hs2 := step_two_mul_sub hk3 (by omega) (by omega)
    (commaNumber?_three_two_mul_pow_sub (r := 6) hk3 (by omega) (by omega)) hs1
  simp only at hs2
  rw [show 2 * 3 ^ (4 * h + 3) - 6 + 1 = 2 * 3 ^ (4 * h + 3) - 5 by omega] at hs2
  exact chain_some ⟨d₁, hd₁⟩ ⟨3 * (q3 - 1) + 2, hs2⟩

private lemma false_of_infinitePath_mod3_branch
    {f : ℕ → ℕ+} (hf : ∀ n, (commaChildGraph 3).Adj (f n) (f (n + 1))) (h m : ℕ)
    (hmem : (f m).val ∈ ({2 * 3 ^ (4 * h + 3) - 1, 2 * 3 ^ (4 * h + 3)} : Finset ℕ)) : False := by
  have ftail : ∀ n, (commaChildGraph 3).Adj (f (n + m)) (f (n + 1 + m)) :=
    fun n ↦ by convert hf (n + m) using 2; ring
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hlow3 | hhigh3
  · exact false_of_infinitePath_mod3_lower h ftail (by simpa using hlow3)
  · exact false_of_infinitePath_mod3_higher h ftail (by simpa using hhigh3)

private lemma stairwayThree_eq_of_infinitePath_start_one {f : ℕ → ℕ+} (hf0 : f 0 = 1)
    (hf : ∀ n, (commaChildGraph 3).Adj (f n) (f (n + 1))) : f = stairwayThree := by
  by_contra hne
  have hex : ∃ n, f n ≠ stairwayThree n := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let m := Nat.find hex
  have hm_ne : f m ≠ stairwayThree m := Nat.find_spec hex
  have hm_min : ∀ i < m, f i = stairwayThree i := fun i hi ↦
    Decidable.byContradiction (Nat.find_min hex hi)
  rcases m with _ | k
  · exact hm_ne hf0
  · have hk_eq : f k = stairwayThree k := hm_min k (Nat.lt_succ_self k)
    have hch_f : (f (k + 1)).val ∈ commaChildren 3 (stairwayThree k).val := by
      rw [← hk_eq]; exact mem_commaChildren_iff.mpr (hf k)
    have hch_s : (stairwayThree (k + 1)).val ∈ commaChildren 3 (stairwayThree k).val :=
      mem_commaChildren_iff.mpr (stairwayThree_adj k)
    have hne_val : (f (k + 1)).val ≠ (stairwayThree (k + 1)).val :=
      fun h ↦ hm_ne (Subtype.ext h)
    have hcard2 : (commaChildren 3 (stairwayThree k).val).card = 2 := by
      refine le_antisymm (card_commaChildren_le_two (by omega) (stairwayThree k).pos) ?_
      calc 2 = ({(f (k + 1)).val, (stairwayThree (k + 1)).val} : Finset ℕ).card :=
            (Finset.card_pair hne_val).symm
        _ ≤ (commaChildren 3 (stairwayThree k).val).card := Finset.card_le_card fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
    have ftail : ∀ n, (commaChildGraph 3).Adj (f (n + (k + 1))) (f (n + 1 + (k + 1))) :=
      fun n ↦ by convert hf (n + (k + 1)) using 2; ring
    rcases (card_commaChildren_three_eq_two_iff (stairwayThree k).pos).mp hcard2 with
      hx1 | ⟨i, hxi⟩
    · rw [hx1, commaChildren_three_one] at hch_f
      rw [stairwayThree_succ_val, hx1, stairwayThreeStep_one] at hne_val
      simp only [Finset.mem_insert, Finset.mem_singleton] at hch_f
      rcases hch_f with h5 | h6
      · exact hne_val h5
      · have hunbr18 : ∀ i < 18, ∀ y, commaSeq? 3 6 i = some y → (commaChildren 3 y).card ≤ 1 := by
          decide
        have h84 := follow_unbranched_commaSeq? ftail (by simpa using h6)
          (by decide : commaSeq? 3 6 18 = some 84) hunbr18
        exact false_of_infinitePath_eightyFour
          (fun n ↦ by convert hf (n + (18 + (k + 1))) using 2; ring) (by simpa using h84)
    · have hmod_cases : (i + 2) % 4 < 4 := Nat.mod_lt _ (by omega)
      interval_cases hm4 : (i + 2) % 4
      · obtain ⟨h, hh_eq⟩ : ∃ h, i + 2 = 4 * h := ⟨(i + 2) / 4, by omega⟩
        rw [hh_eq] at hxi
        have hfk : (f k).val = 2 * 3 ^ (4 * h) - 5 := (congrArg Subtype.val hk_eq).trans hxi
        exact false_of_infinitePath_bad_branch_mod0 hf0 hf (by omega) hm_ne hfk
      · obtain ⟨h, hh_eq⟩ : ∃ h, i + 2 = 4 * h + 1 := ⟨(i + 2) / 4, by omega⟩
        have hh1 : 1 ≤ h := by omega
        rw [hh_eq] at hxi
        have hch_f' : (f (k + 1)).val ∈
            commaChildren 3 (2 * 3 ^ ((4 * h - 1) + 2) - 5) := by
          rw [show 4 * h - 1 + 2 = 4 * h + 1 by omega]; rwa [hxi] at hch_f
        rw [commaChildren_three_branch (4 * h - 1),
          show 4 * h - 1 + 2 = 4 * h + 1 by omega] at hch_f'
        rw [stairwayThree_succ_val, hxi, stairwayThreeStep_mod1 hh1] at hne_val
        simp only [Finset.mem_insert, Finset.mem_singleton] at hch_f'
        rcases hch_f' with hlow | hhigh
        · exact hne_val hlow
        · exact false_of_infinitePath_mod1_higher hh1 ftail (by simpa using hhigh)
      · obtain ⟨h, hh_eq⟩ : ∃ h, i + 2 = 4 * h + 2 := ⟨(i + 2) / 4, by omega⟩
        rw [hh_eq] at hxi
        rw [hxi, commaChildren_three_branch (4 * h)] at hch_f
        rw [stairwayThree_succ_val, hxi, stairwayThreeStep_mod2 h] at hne_val
        simp only [Finset.mem_insert, Finset.mem_singleton] at hch_f
        rcases hch_f with hlow | hhigh
        · rcases eq_or_lt_of_le (Nat.zero_le h) with rfl | hh1
          · exact false_of_infinitePath_seventeen ftail (by simpa using hlow)
          · obtain ⟨hk2, h27_2, -, -, -⟩ := mod2_sixty_props hh1
            obtain ⟨hk3, h27_3, -, -, -⟩ := mod3_sixty_props h
            obtain ⟨d₂, hd₂⟩ := commaSeq?_three_lower_branch_mod2_reach_mod3 hh1
            have hunbr2 : ∀ j < d₂, ∀ y, commaSeq? 3 (2 * 3 ^ (4 * h + 2) - 1) j = some y →
                (commaChildren 3 y).card ≤ 1 := by
              intro j hj y hy
              have hy_lo := le_of_commaSeq?_eq_some (by omega) hy
              have hy_hi : y < 2 * 3 ^ (4 * h + 3) - 5 :=
                strictMono_of_commaSeq? (by omega) hj hy hd₂
              rcases lt_or_ge y (3 ^ (4 * h + 3)) with hlt3 | hge3
              · exact not_branchPoint_three_of_ne hk2 (by omega) hlt3 (by omega)
              · exact not_branchPoint_three_of_ne hk3 hge3 (by omega) (by omega)
            have hreach_bp3 := follow_unbranched_commaSeq? ftail (by simpa using hlow) hd₂ hunbr2
            have hch_bp3 : (f (d₂ + 1 + (k + 1))).val ∈
                commaChildren 3 (f (d₂ + (k + 1))).val := mem_commaChildren_iff.mpr (ftail d₂)
            rw [hreach_bp3, commaChildren_three_branch (4 * h + 1),
              show 4 * h + 1 + 2 = 4 * h + 3 by omega] at hch_bp3
            exact false_of_infinitePath_mod3_branch hf h (d₂ + 1 + (k + 1)) hch_bp3
        · exact hne_val hhigh
      · obtain ⟨h, hh_eq⟩ : ∃ h, i + 2 = 4 * h + 3 := ⟨(i + 2) / 4, by omega⟩
        rw [hh_eq] at hxi
        have hch_f' : (f (k + 1)).val ∈
            commaChildren 3 (2 * 3 ^ ((4 * h + 1) + 2) - 5) := by
          rw [show 4 * h + 1 + 2 = 4 * h + 3 by omega]; rwa [hxi] at hch_f
        rw [commaChildren_three_branch (4 * h + 1),
          show 4 * h + 1 + 2 = 4 * h + 3 by omega] at hch_f'
        exact false_of_infinitePath_mod3_branch hf h (k + 1) hch_f'

/-- **Theorem 10.1**: there is a unique infinite directed path in the
base-`3` child graph `commaChildGraph 3` starting at `1`, namely `stairwayThree`. -/
theorem existsUnique_infinitePath_commaChildGraph_three_start_one :
    ∃! f : ℕ → ℕ+, f 0 = 1 ∧ ∀ n, (commaChildGraph 3).Adj (f n) (f (n + 1)) :=
  ⟨stairwayThree, ⟨stairwayThree_zero, stairwayThree_adj⟩,
    fun _ ⟨hf0, hf⟩ ↦ stairwayThree_eq_of_infinitePath_start_one hf0 hf⟩

private lemma exists_prepend_path_of_reflTransGen {b : ℕ} {r v : ℕ+}
    (hrel : Relation.ReflTransGen (commaChildGraph b).Adj r v) :
    ∃ (m : ℕ) (p : ℕ → ℕ+), p 0 = r ∧ p m = v ∧
      ∀ n < m, (commaChildGraph b).Adj (p n) (p (n + 1)) := by
  induction hrel with
  | refl => exact ⟨0, fun _ ↦ r, rfl, rfl, fun n hn ↦ by omega⟩
  | @tail u w _ huw ih =>
    obtain ⟨m, p, hp0, hpm, hpadj⟩ := ih
    refine ⟨m + 1, fun n ↦ if n ≤ m then p n else w, by simp [hp0], by simp, fun n hn ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | heq
    · simp only [show n ≤ m by omega, show n + 1 ≤ m by omega, ↓reduceIte]
      exact hpadj n hlt
    · subst heq
      simp only [le_rfl, ↓reduceIte, show ¬ (n + 1 ≤ n) by omega, hpm]
      exact huw

private lemma reflTransGen_commaChildGraph_of_nat' {b : ℕ} {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (h : Relation.ReflTransGen (IsCommaChild b) a c) :
    Relation.ReflTransGen (commaChildGraph b).Adj ⟨a, ha⟩ ⟨c, hc⟩ := by
  induction h with
  | refl => exact .refl
  | @tail w z _ hwz ih => exact (ih hwz.1).tail hwz

private lemma false_of_infinitePath_thirtyThree {g : ℕ → ℕ+}
    (hg : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1))) (hg0 : (g 0).val = 33)
    (hnot : ∀ n, g 0 ≠ stairwayThree n) : False := by
  have h87 : ∃ n, commaSeq? 3 33 n = some (3 ^ 4 + 6) := by
    simpa using commaSeq?_three_trans_mod3_six 0
  have h249 : ∃ n, commaSeq? 3 33 n = some (3 ^ 5 + 6) :=
    chain_some h87 (commaSeq?_three_trans_mod0_six (h := 1) (by omega))
  have h729 : ∃ n, commaSeq? 3 33 n = some (3 ^ 6) :=
    chain_some h249 (commaSeq?_three_trans_mod1_six (h := 1) (by omega))
  obtain ⟨n₁, hn₁⟩ := h729
  obtain ⟨n₂, hn₂_some, hn₂_none⟩ := commaSeq?_three_trans_mod2_zero (h := 1) (by omega)
  have hd : commaSeq? 3 33 (n₁ + n₂) = some (3 ^ 7 - 5) := by
    rw [commaSeq?_add hn₁ n₂, hn₂_some]
  have hd_stop : commaSeq? 3 33 (n₁ + n₂ + 1) = none := by
    rw [show n₁ + n₂ + 1 = n₁ + (n₂ + 1) by ring, commaSeq?_add hn₁ (n₂ + 1), hn₂_none]
  obtain ⟨j, hj, hy_seq, hbr1 | ⟨i, hbr_y, hbr_z⟩⟩ :=
    exists_higher_branch_of_terminating_commaSeq? hg hg0 hd hd_stop
  · have := le_of_commaSeq?_eq_some (by omega) hy_seq; omega
  · have hgj_lo := le_of_commaSeq?_eq_some (by omega) hy_seq
    have hgj_hi : (g j).val < 3 ^ 7 - 5 := strictMono_of_commaSeq? (by omega) hj hy_seq hd
    have hge_low : 3 ≤ i + 2 := by
      by_contra hlt
      have hpow : 3 ^ (i + 2) ≤ 3 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hle_high : i + 2 ≤ 6 := by
      by_contra hgt
      have hpow : 3 ^ 7 ≤ 3 ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have gtail : ∀ n, (commaChildGraph 3).Adj (g (n + (j + 1))) (g (n + 1 + (j + 1))) :=
      fun n ↦ by convert hg (n + (j + 1)) using 2; ring
    have hm_cases : i + 2 = 3 ∨ i + 2 = 4 ∨ i + 2 = 5 ∨ i + 2 = 6 := by omega
    rcases hm_cases with hm3 | hm4 | hm5 | hm6
    · rw [hm3] at hbr_z
      exact false_of_infinitePath_mod3_higher 0 gtail (by simpa using hbr_z)
    · rw [hm4] at hbr_z
      exact false_of_infinitePath_mod0_higher_of_not_on_stairway (h := 1) le_rfl gtail
        (by simpa using hbr_z) fun n h_eq ↦
          false_of_meet_stairwayThree_of_not_on_stairwayThree hg hnot h_eq
    · rw [hm5] at hbr_z
      exact false_of_infinitePath_mod1_higher (h := 1) le_rfl gtail (by simpa using hbr_z)
    · rw [hm6] at hbr_z
      obtain ⟨dh, _, hdh⟩ := reach_mod3_zero_of_mod2_higher (h := 1) le_rfl gtail
        (by simpa using hbr_z)
      obtain ⟨N_st, -, hSt, -⟩ := stairwayThree_visit_mod3 1
      exact false_of_meet_stairwayThree_of_not_on_stairwayThree hg hnot
        (Subtype.ext (hdh.trans hSt.symm))

private lemma false_of_infinitePath_seven {g : ℕ → ℕ+}
    (hg : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1))) (hg0 : (g 0).val = 7) : False := by
  have hnot : ∀ n, g 0 ≠ stairwayThree n := fun n h ↦
    stairwayThree_val_ne_seven n ((congrArg Subtype.val h).symm.trans hg0)
  have hunbr5 : ∀ i < 5, ∀ y, commaSeq? 3 7 i = some y → (commaChildren 3 y).card ≤ 1 := by
    decide
  have h33 := follow_unbranched_commaSeq? hg hg0 (by decide : commaSeq? 3 7 5 = some 33) hunbr5
  exact false_of_infinitePath_thirtyThree (fun n ↦ hg (n + 5)) h33 fun n h_eq ↦
    false_of_meet_stairwayThree_of_not_on_stairwayThree hg hnot h_eq

/-- **Global uniqueness up to shift**: every infinite directed path in
`commaChildGraph 3` is a tail shift `n ↦ stairwayThree (n + m)` of `stairwayThree`. -/
theorem exists_shift_eq_stairwayThree_of_infinitePath {f : ℕ → ℕ+}
    (hf : ∀ n, (commaChildGraph 3).Adj (f n) (f (n + 1))) :
    ∃ m, ∀ n, f n = stairwayThree (n + m) := by
  obtain ⟨hno, hrel⟩ := commaRootChild_spec 3 (f 0).val
  let r₀ : ℕ+ := ⟨commaRootChild 3 (f 0).val, one_le_commaRootChild (f 0).pos⟩
  have hr₀_src : r₀ ∈ (commaChildGraph 3).rootSet := fun k hk ↦ hno k.val hk
  have hr₀_le : r₀.val ≤ 8 := rootSet_commaChildGraph_subset (by omega : 2 ≤ 3) hr₀_src
  obtain ⟨m, p, hp0, hpm, hpadj⟩ :=
    exists_prepend_path_of_reflTransGen (reflTransGen_commaChildGraph_of_nat' r₀.pos (f 0).pos hrel)
  let g : ℕ → ℕ+ := fun n ↦ if n < m then p n else f (n - m)
  have hg0 : g 0 = r₀ := by
    dsimp only [g]; split_ifs with h0
    · exact hp0
    · obtain rfl : m = 0 := by omega
      exact Subtype.ext (by rw [Nat.sub_self]; exact congrArg Subtype.val (hpm.symm.trans hp0))
  have hg_adj : ∀ n, (commaChildGraph 3).Adj (g n) (g (n + 1)) := by
    intro n; dsimp only [g]
    rcases lt_trichotomy (n + 1) m with hlt | heq | hgt
    · simp only [show n < m by omega, hlt, ↓reduceIte]; exact hpadj n (by omega)
    · simp only [show n < m by omega, show ¬ (n + 1 < m) by omega, ↓reduceIte,
        show n + 1 - m = 0 by omega]
      have h1 := hpadj n (by omega)
      rwa [heq, hpm] at h1
    · simp only [show ¬ (n < m) by omega, show ¬ (n + 1 < m) by omega, ↓reduceIte,
        show n + 1 - m = (n - m) + 1 by omega]
      exact hf (n - m)
  have hr₀_eq_one : r₀ = 1 := by
    have hv_pos : 1 ≤ r₀.val := r₀.pos
    generalize hv_def : r₀.val = v at hr₀_le hv_pos
    have hg0_val : (g 0).val = v := (congrArg Subtype.val hg0).trans hv_def
    interval_cases v
    · exact Subtype.ext hv_def
    · exact False.elim (false_of_unbranched_stop hg_adj hg0_val
        (by decide : commaSeq? 3 2 4 = some 22) (by decide : commaSeq? 3 2 5 = none)
        (by decide : ∀ i < 4, ∀ y, commaSeq? 3 2 i = some y → (commaChildren 3 y).card ≤ 1))
    · exact False.elim (false_of_unbranched_stop hg_adj hg0_val
        (by decide : commaSeq? 3 3 1 = some 4) (by decide : commaSeq? 3 3 2 = none)
        (by decide : ∀ i < 1, ∀ y, commaSeq? 3 3 i = some y → (commaChildren 3 y).card ≤ 1))
    · exact False.elim (false_of_unbranched_stop hg_adj hg0_val
        (by decide : commaSeq? 3 4 0 = some 4) (by decide : commaSeq? 3 4 1 = none)
        (by decide : ∀ i < 0, ∀ y, commaSeq? 3 4 i = some y → (commaChildren 3 y).card ≤ 1))
    · have hadj15 : (commaChildGraph 3).Adj ⟨1, by decide⟩ ⟨5, by decide⟩ :=
        (commaChildGraph_adj (b := 3) (i := ⟨1, by decide⟩) (j := ⟨5, by decide⟩)).mpr (by decide)
      have hr₀_five : r₀ = ⟨5, by decide⟩ := Subtype.ext hv_def
      exact False.elim (hr₀_src ⟨1, by decide⟩ (hr₀_five ▸ hadj15))
    · have hunbr18 : ∀ i < 18, ∀ y, commaSeq? 3 6 i = some y → (commaChildren 3 y).card ≤ 1 := by
        decide
      have h84 := follow_unbranched_commaSeq? hg_adj hg0_val
        (by decide : commaSeq? 3 6 18 = some 84) hunbr18
      exact False.elim (false_of_infinitePath_eightyFour (fun n ↦ hg_adj (n + 18)) h84)
    · exact False.elim (false_of_infinitePath_seven hg_adj hg0_val)
    · have hunbr17 : ∀ i < 17, ∀ y, commaSeq? 3 8 i = some y → (commaChildren 3 y).card ≤ 1 := by
        decide
      have h84 := follow_unbranched_commaSeq? hg_adj hg0_val
        (by decide : commaSeq? 3 8 17 = some 84) hunbr17
      exact False.elim (false_of_infinitePath_eightyFour (fun n ↦ hg_adj (n + 17)) h84)
  have hg_st : g = stairwayThree :=
    stairwayThree_eq_of_infinitePath_start_one (hg0.trans hr₀_eq_one) hg_adj
  refine ⟨m, fun n ↦ ?_⟩
  have hgn : g (n + m) = f n := by
    dsimp only [g]; simp [show ¬ (n + m < m) by omega]
  rw [← hgn, hg_st]

/-! ### Section 11: Base-10 infinite path and lexicographically earliest path (`OEIS A367620`) -/

/-- Existence of an infinite directed path in `commaChildGraph 10` starting from one of the `50`
base-`10` roots. -/
theorem exists_infinitePath_commaChildGraph_ten_from_root :
    ∃ r ∈ commaChildRootsFinset 10, ∃ f : ℕ → ℕ+,
      (f 0).val = r ∧ ∀ n, (commaChildGraph 10).Adj (f n) (f (n + 1)) := by
  obtain ⟨f, -, hf_root, hf_adj⟩ := exists_infinitePath_commaChildGraph (by omega : 2 ≤ 10)
  have hf_mem : f 0 ∈ commaChildRootsFinset 10 := by
    rw [← Finset.mem_coe, coe_commaChildRootsFinset (by omega : 2 ≤ 10)]
    exact hf_root
  exact ⟨f 0, hf_mem, f, rfl, hf_adj⟩

/-- Predicate asserting that `v : ℕ+` is the start of at least one infinite directed path in
`commaChildGraph b`. -/
def HasInfiniteCommaChildPathFrom (b : ℕ) (v : ℕ+) : Prop :=
  ∃ f : ℕ → ℕ+, f 0 = v ∧ ∀ n, (commaChildGraph b).Adj (f n) (f (n + 1))

theorem hasInfiniteCommaChildPathFrom_def (b : ℕ) (v : ℕ+) :
    HasInfiniteCommaChildPathFrom b v =
      ∃ f : ℕ → ℕ+, f 0 = v ∧ ∀ n, (commaChildGraph b).Adj (f n) (f (n + 1)) := rfl

lemma exists_lexMinInfiniteChildRoot {b : ℕ} (hb : 2 ≤ b) :
    ∃ m : ℕ, ∃ (hm : 0 < m), HasInfiniteCommaChildPathFrom b ⟨m, hm⟩ := by
  obtain ⟨f, -, -, hf_adj⟩ := exists_infinitePath_commaChildGraph hb
  exact ⟨(f 0).val, (f 0).pos, f, rfl, hf_adj⟩

/-- Least positive integer starting an infinite directed path in `commaChildGraph b`. -/
noncomputable def lexMinInfiniteChildRoot {b : ℕ} (hb : 2 ≤ b) :
    {v : ℕ+ // HasInfiniteCommaChildPathFrom b v} := by
  classical
  exact ⟨⟨Nat.find (exists_lexMinInfiniteChildRoot hb),
      (Nat.find_spec (exists_lexMinInfiniteChildRoot hb)).1⟩,
    (Nat.find_spec (exists_lexMinInfiniteChildRoot hb)).2⟩

lemma exists_lexMinInfiniteChildNext {b : ℕ}
    (cur : {v : ℕ+ // HasInfiniteCommaChildPathFrom b v}) :
    ∃ m : ℕ, ∃ (hm : 0 < m),
      (commaChildGraph b).Adj cur.1 ⟨m, hm⟩ ∧ HasInfiniteCommaChildPathFrom b ⟨m, hm⟩ := by
  obtain ⟨f, hf0, hf_adj⟩ := cur.2
  have hadj1 : (commaChildGraph b).Adj cur.1 ⟨(f 1).val, (f 1).pos⟩ := by
    rw [← hf0]; exact hf_adj 0
  exact ⟨(f 1).val, (f 1).pos, hadj1, fun n ↦ f (n + 1), Subtype.ext rfl, fun n ↦ hf_adj (n + 1)⟩

/-- Least child of `cur` in `commaChildGraph b` that itself starts an infinite directed path. -/
noncomputable def lexMinInfiniteChildNext {b : ℕ}
    (cur : {v : ℕ+ // HasInfiniteCommaChildPathFrom b v}) :
    {v : ℕ+ // HasInfiniteCommaChildPathFrom b v} := by
  classical
  exact ⟨⟨Nat.find (exists_lexMinInfiniteChildNext cur),
      (Nat.find_spec (exists_lexMinInfiniteChildNext cur)).1⟩,
    (Nat.find_spec (exists_lexMinInfiniteChildNext cur)).2.2⟩

/-- State sequence of `lexMinInfiniteChildPath b hb` carrying the infinite-path witness. -/
noncomputable def lexMinInfiniteChildState {b : ℕ} (hb : 2 ≤ b) :
    ℕ → {v : ℕ+ // HasInfiniteCommaChildPathFrom b v}
  | 0 => lexMinInfiniteChildRoot hb
  | n + 1 => lexMinInfiniteChildNext (lexMinInfiniteChildState hb n)

/-- The canonical lexicographically earliest infinite directed path in `commaChildGraph b` for
any base `b ≥ 2` (generalizing `OEIS A367620` in base `10`). -/
noncomputable def lexMinInfiniteChildPath (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : ℕ+ :=
  (lexMinInfiniteChildState hb n).1

/-- `lexMinInfiniteChildPath b hb` is an infinite directed path in `commaChildGraph b`. -/
theorem lexMinInfiniteChildPath_adj {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (commaChildGraph b).Adj (lexMinInfiniteChildPath b hb n)
      (lexMinInfiniteChildPath b hb (n + 1)) := by
  classical
  dsimp only [lexMinInfiniteChildPath, lexMinInfiniteChildState, lexMinInfiniteChildNext]
  exact (Nat.find_spec (exists_lexMinInfiniteChildNext (lexMinInfiniteChildState hb n))).2.1

private lemma lexMinInfiniteChildPath_zero_le {b : ℕ} (hb : 2 ≤ b) {w : ℕ+}
    (hw : HasInfiniteCommaChildPathFrom b w) : lexMinInfiniteChildPath b hb 0 ≤ w := by
  classical
  dsimp only [lexMinInfiniteChildPath, lexMinInfiniteChildState, lexMinInfiniteChildRoot]
  exact Nat.find_min' (exists_lexMinInfiniteChildRoot hb) ⟨w.pos, hw⟩

private lemma lexMinInfiniteChildPath_succ_le {b : ℕ} (hb : 2 ≤ b) (n : ℕ) {w : ℕ+}
    (hadj : (commaChildGraph b).Adj (lexMinInfiniteChildPath b hb n) w)
    (hw : HasInfiniteCommaChildPathFrom b w) :
    lexMinInfiniteChildPath b hb (n + 1) ≤ w := by
  classical
  dsimp only [lexMinInfiniteChildPath, lexMinInfiniteChildState, lexMinInfiniteChildNext]
  exact Nat.find_min' (exists_lexMinInfiniteChildNext (lexMinInfiniteChildState hb n))
    ⟨w.pos, hadj, hw⟩

/-- Lexicographic minimality of `lexMinInfiniteChildPath b hb`: for every infinite directed path
`f` in `commaChildGraph b`, either `lexMinInfiniteChildPath b hb = f` or it is strictly smaller
at the first index of disagreement. -/
theorem lexMinInfiniteChildPath_lex_le {b : ℕ} (hb : 2 ≤ b) {f : ℕ → ℕ+}
    (hf : ∀ n, (commaChildGraph b).Adj (f n) (f (n + 1))) :
    lexMinInfiniteChildPath b hb = f ∨
      ∃ n, (∀ i < n, lexMinInfiniteChildPath b hb i = f i) ∧
        lexMinInfiniteChildPath b hb n < f n := by
  classical
  by_cases heq : lexMinInfiniteChildPath b hb = f
  · exact Or.inl heq
  · right
    have hex : ∃ n, lexMinInfiniteChildPath b hb n ≠ f n := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    let n := Nat.find hex
    have hn_ne : lexMinInfiniteChildPath b hb n ≠ f n := Nat.find_spec hex
    have hn_min : ∀ i < n, lexMinInfiniteChildPath b hb i = f i := fun i hi ↦
      Decidable.byContradiction (Nat.find_min hex hi)
    have hf_inf : ∀ k, HasInfiniteCommaChildPathFrom b (f k) := fun k ↦
      ⟨fun i ↦ f (i + k), by simp, fun i ↦ by convert hf (i + k) using 2; ring⟩
    refine ⟨n, hn_min, ?_⟩
    rcases n with _ | m
    · exact lt_of_le_of_ne (lexMinInfiniteChildPath_zero_le hb (hf_inf 0)) hn_ne
    · have hm_eq : lexMinInfiniteChildPath b hb m = f m := hn_min m (Nat.lt_succ_self m)
      have hadj_m : (commaChildGraph b).Adj (lexMinInfiniteChildPath b hb m) (f (m + 1)) := by
        rw [hm_eq]; exact hf m
      exact lt_of_le_of_ne (lexMinInfiniteChildPath_succ_le hb m hadj_m (hf_inf (m + 1))) hn_ne

/-- First `16` terms of the base-`10` comma sequence starting at `20` (`\eqref{10.1}`,
`OEIS A367620`). -/
theorem commaSeq?_ten_twenty_prefix :
    (List.range 16).map (commaSeq? 10 20) =
      ([20, 22, 46, 107, 178, 260, 262, 284, 327, 401, 415, 469, 564, 610, 616, 682].map some) := by
  decide

/-- Each of the first `15` terms from `20` in base `10` has a unique comma-child. -/
theorem card_commaChildren_ten_twenty_prefix_eq_one :
    ∀ x ∈ ({20, 22, 46, 107, 178, 260, 262, 284, 327, 401, 415, 469, 564, 610, 616} : Finset ℕ),
      (commaChildren 10 x).card = 1 := by
  decide

/-- Every infinite directed path in `commaChildGraph 10` starting at `20` begins with the `16`
terms of `\eqref{10.1}`. -/
theorem any_infinitePath_from_twenty_prefix {f : ℕ → ℕ+} (hf0 : (f 0).val = 20)
    (hf : ∀ n, (commaChildGraph 10).Adj (f n) (f (n + 1))) :
    (List.range 16).map (fun n ↦ (f n).val) =
      [20, 22, 46, 107, 178, 260, 262, 284, 327, 401, 415, 469, 564, 610, 616, 682] := by
  let seq := [20, 22, 46, 107, 178, 260, 262, 284, 327, 401, 415, 469, 564, 610, 616, 682]
  have hunbr : ∀ i < 15, ∀ y, commaSeq? 10 20 i = some y → (commaChildren 10 y).card ≤ 1 := by
    decide
  have hcs : ∀ d < 16, commaSeq? 10 20 d = some (seq[d]!) := by
    intro d hd; interval_cases d <;> decide
  have hstep : ∀ d < 16, (f d).val = seq[d]! := fun d hd ↦
    follow_unbranched_commaSeq? hf hf0 (hcs d hd) (fun i hi y hy ↦ hunbr i (by omega) y hy)
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range]
  have h1 := hstep i hi1
  have h2 : seq[i]! = seq[i] := getElem!_pos seq i hi2
  rw [h1, h2]

end Papers.arxiv_2401_14346
