module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanaël Hassler, Vincent Vajnovszki,
   Dennis Wong, "Greedy Gray Codes for some Restricted Classes of Binary Words",
   arXiv:2406.16405, https://arxiv.org/abs/2406.16405, DOI:
   https://doi.org/10.4204/EPTCS.403.23. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16405.Defs
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import PaperLib.Combinatorics.Enumerative.TAryTree
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 1.1 Enumerations (`F_n(p)`, `F_n(p,k)`, Dyck Words, and Pfaff–Fuss–Catalan Numbers)

This module formalizes the enumerative formulas and explicit bijections stated in Section 1.1 of
Hassler, Vajnovszki, and Wong (*Greedy Gray Codes for some Restricted Classes of Binary Words*,
`arXiv:2406.16405`, EPTCS 403, 2024, pp. 108–112) under standard Lean axioms:

1. **$p$-order Fibonacci enumeration (`F_n(p)`)**:
   - `card_fibWords_eq_kBonacci` and `card_fibWords_of_two_le`: $|F_n(p)| = F_{n+p}^{(p)}$
     (`kBonacci p (n + p)`) for all $n, p \in \mathbb{N}$.
2. **Univariate $p$-nomial coefficient (`F_n(p,k)`)**:
   - `fibWeightWords_eq_empty_of_lt` and `equivBoundedWeakComposition`: explicit bijection between
     $F_n(p,k)$ and weak compositions of $k$ into $n - k + 1$ parts bounded strictly by $p$.
   - `card_fibWeightWords_eq_coeff`, `card_fibWeightWords_eq_powerSeries_coeff`, and
     `card_fibWeightWords_two`: $|F_n(p,k)| = [x^k](1 + x + \cdots + x^{p-1})^{n - k + 1}$ and
     $|F_n(2,k)| = \binom{n - k + 1}{k}$.
3. **Explicit Dyck word bijection and Catalan identities (`C_{2n}(1,n)`)**:
   - `equivDyckWord`: explicit bijection between $C_{2n}(1,n)$ and semilength-$n$ `DyckWord`s.
   - `card_prefixConstrainedWords_dyck_eq_choose_sub`,
     `succ_mul_card_prefixConstrainedWords_dyck`, and
     `card_prefixConstrainedWords_dyck_eq_div`.
4. **Explicit $t$-ary / ternary tree bijection and Pfaff–Fuss–Catalan numbers (`C_{(p+1)n}(p,n)`)**:
   - `equivTAryTree` and `equivTernaryTree`: reverse-Polish (Łukasiewicz) bijection between
     $C_{(p+1)n}(p,n)$ and $(p + 1)$-ary trees (`Combinatorics.TAryTree (p + 1)`) with $n$ internal
     nodes, and its ternary specialization $C_{3n}(2,n)$.
   - `fussCatalan`, `raneyCatalan_succ_eq_fussCatalan`, `card_prefixConstrainedWords_fussCatalan`,
     `mul_card_prefixConstrainedWords_eq_choose`, and
     `card_prefixConstrainedWords_fussCatalan_eq_div`.
-/

public section

namespace Papers.arxiv_2406_16405

open Finset

/-! ## 1. `p`-order Fibonacci Enumeration (`F_n(p)`) -/

/-- The $p$-order Fibonacci number $F_n^{(p)}$: $0$ for $p = 0$, $1$ for $p = 1$, and for
$p \ge 2$, $F_n^{(p)} = 0$ for $n < p - 1$, $F_{p-1}^{(p)} = 1$, and
$F_n^{(p)} = \sum_{i = n - p}^{n - 1} F_i^{(p)}$ for $n \ge p$. -/
def kBonacci (p n : ℕ) : ℕ :=
  if p = 0 then 0
  else if p = 1 then 1
  else if n + 1 < p then 0
  else if n + 1 = p then 1
  else ∑ i ∈ Finset.Ico (n - p) n, if _ : i < n then kBonacci p i else 0

private lemma kBonacci_zero_left (n : ℕ) : kBonacci 0 n = 0 := by
  rw [kBonacci]; simp

private lemma kBonacci_one_left (n : ℕ) : kBonacci 1 n = 1 := by
  rw [kBonacci]; simp

private lemma kBonacci_lt_sub_one {p m : ℕ} (hp : 2 ≤ p) (hm : m + 1 < p) :
    kBonacci p m = 0 := by
  rw [kBonacci]
  have h0 : p ≠ 0 := by omega
  have h1 : p ≠ 1 := by omega
  simp [h0, h1, hm]

private lemma kBonacci_pred_self {p : ℕ} (hp : 2 ≤ p) : kBonacci p (p - 1) = 1 := by
  rw [kBonacci]
  have h0 : p ≠ 0 := by omega
  have h1 : p ≠ 1 := by omega
  have heq : p - 1 + 1 = p := by omega
  simp [h0, h1, heq]

private lemma kBonacci_add_eq_sum {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    kBonacci p (n + p) = ∑ i ∈ Finset.Ico n (n + p), kBonacci p i := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [Finset.sum_Ico_succ_top (le_refl n), Finset.Ico_self, Finset.sum_empty, zero_add,
      kBonacci_one_left, kBonacci_one_left]
  · conv_lhs => rw [kBonacci]
    have h0 : p ≠ 0 := by omega
    have h1 : p ≠ 1 := by omega
    have hlt : ¬ (n + p + 1 < p) := by omega
    have heq : ¬ (n + p + 1 = p) := by omega
    simp only [h0, h1, hlt, heq, ↓reduceIte, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i < n + p := (Finset.mem_Ico.mp hi).2
    simp [hin]

private lemma kBonacci_add_eq_two_pow {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : n < p) :
    kBonacci p (p + n) = 2 ^ n := by
  induction n with
  | zero =>
    have hsum := kBonacci_add_eq_sum (by omega : 1 ≤ p) 0
    rw [Nat.zero_add] at hsum
    rw [Nat.add_zero, hsum, pow_zero]
    rw [Finset.sum_eq_single (p - 1)]
    · exact kBonacci_pred_self hp
    · intro i hi hne
      have hi' := Finset.mem_Ico.mp hi
      exact kBonacci_lt_sub_one hp (by omega)
    · intro habs
      exact absurd (Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩) habs
  | succ n ih =>
    have h1 : kBonacci p (p + (n + 1)) =
        (∑ i ∈ Finset.Ico (n + 1) (n + p), kBonacci p i) + kBonacci p (n + p) := by
      rw [Nat.add_comm p (n + 1), kBonacci_add_eq_sum (by omega) (n + 1)]
      rw [show n + 1 + p = n + p + 1 by omega]
      rw [Finset.sum_Ico_succ_top (by omega)]
    have h2 : kBonacci p (p + n) =
        kBonacci p n + ∑ i ∈ Finset.Ico (n + 1) (n + p), kBonacci p i := by
      rw [Nat.add_comm p n, kBonacci_add_eq_sum (by omega) n]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have hn0 : kBonacci p n = 0 := kBonacci_lt_sub_one hp (by omega)
    rw [hn0, zero_add] at h2
    rw [h1, ← h2, Nat.add_comm n p, ih (by omega), pow_succ, mul_two]

private lemma replicate_true_infix_append_false {p : ℕ} (hp : 1 ≤ p) (a b : List Bool)
    (h : List.replicate p true <:+: a ++ false :: b) :
    List.replicate p true <:+: a ∨ List.replicate p true <:+: b := by
  rcases h with ⟨l₁, l₂, hEq⟩
  have h1 : l₁ ++ (List.replicate p true ++ l₂) = a ++ (false :: b) := by
    simpa [List.append_assoc] using hEq
  rcases List.append_eq_append_iff.mp h1 with ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩
  · have hc_len : p ≤ c.length := by
      by_contra hlt
      have hL : (List.replicate p true ++ l₂)[c.length]'(by simp; omega) = true := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have hR : (c ++ false :: b)[c.length]'(by simp) = false := by
        rw [List.getElem_append_right le_rfl]; simp
      have hget : (List.replicate p true ++ l₂)[c.length]'(by simp; omega) =
          (c ++ false :: b)[c.length]'(by simp) := by simp [hc2]
      rw [hL, hR] at hget; cases hget
    have htake := congrArg (List.take p) hc2
    rw [List.take_left' (by simp), List.take_append_of_le_length hc_len] at htake
    exact Or.inl ⟨l₁, c.drop p, by rw [hc1, List.append_assoc, htake, List.take_append_drop]⟩
  · rcases c with _ | ⟨x, c'⟩
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      simp only [List.nil_append, List.replicate_succ, List.cons_append] at hc2
      cases hc2
    · simp only [List.cons_append] at hc2
      cases hc2
      exact Or.inr ⟨c', l₂, by simp [List.append_assoc]⟩

private lemma leadingRun_replicate_append_false (a : Bool) (r : ℕ) (v : List Bool) :
    (List.replicate r a ++ (!a) :: v).leadingRun a = r := by
  induction r with
  | zero => simp [List.leadingRun_cons_of_ne (by cases a <;> decide : (!a) ≠ a)]
  | succ r ih => rw [List.replicate_succ, List.cons_append, List.leadingRun_cons_self, ih]

private lemma exists_leadingRun_split {a : Bool} {l : List Bool} (ha : (!a) ∈ l) :
    ∃ v : List Bool, l = List.replicate (l.leadingRun a) a ++ (!a) :: v := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    by_cases hba : b = a
    · subst hba
      have ha' : (!b) ∈ l := by
        rcases List.mem_cons.mp ha with hne | hmem
        · cases b <;> simp at hne
        · exact hmem
      obtain ⟨v, hv⟩ := ih ha'
      refine ⟨v, ?_⟩
      rw [List.leadingRun_cons_self, List.replicate_succ, List.cons_append]
      exact congrArg (b :: ·) hv
    · have hba' : b = !a := by cases a <;> cases b <;> simp_all
      subst hba'
      exact ⟨l, by rw [List.leadingRun_cons_of_ne hba]; rfl⟩

private lemma fibWords_eq_biUnion_of_le {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) :
    fibWords n p =
      (Finset.range p).biUnion fun r ↦
        (fibWords (n - (r + 1)) p).map (appendSuffixEmb ([false] ++ List.replicate r true)) := by
  ext w
  simp only [mem_fibWords_iff_not_infix, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
    appendSuffixEmb_apply]
  constructor
  · rintro ⟨hlen, hno⟩
    have hfalse : false ∈ w := by
      by_contra hnf
      have hw : w = List.replicate n true :=
        List.eq_replicate_iff.mpr ⟨hlen, fun b hb ↦ by cases b <;> [exact absurd hb hnf; rfl]⟩
      exact hno (hw ▸ ⟨[], List.replicate (n - p) true,
        by rw [List.nil_append, ← List.replicate_add, Nat.add_sub_cancel' hpn]⟩)
    obtain ⟨v, hv⟩ := exists_leadingRun_split (a := true) (l := w.reverse) (by simpa using hfalse)
    set r := w.reverse.leadingRun true
    have hw : w = v.reverse ++ [false] ++ List.replicate r true := by
      have hrev := congrArg List.reverse hv
      simpa [List.reverse_replicate, List.append_assoc] using hrev
    have hr_lt : r < p := by
      by_contra hrp
      have hpr : p ≤ r := by omega
      refine hno (hw ▸ ⟨v.reverse ++ [false], List.replicate (r - p) true, ?_⟩)
      rw [List.append_assoc, ← List.replicate_add, Nat.add_sub_cancel' hpr]
    refine ⟨r, hr_lt, v.reverse, ⟨?_, fun hinf ↦ ?_⟩, ?_⟩
    · have hlen' := congrArg List.length hw
      simp only [hlen, List.length_append, List.length_singleton, List.length_replicate] at hlen'
      omega
    · exact hno (hinf.trans ⟨[], [false] ++ List.replicate r true, by simpa using hw.symm⟩)
    · simpa [List.append_assoc] using hw.symm
  · rintro ⟨r, hrp, u, ⟨hu_len, hu_no⟩, rfl⟩
    refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_replicate, hu_len]; omega, fun hinf ↦ ?_⟩
    rcases replicate_true_infix_append_false (by omega) u (List.replicate r true) hinf with
      hu | hrep
    · exact hu_no hu
    · have hlen_le := hrep.length_le; simp only [List.length_replicate] at hlen_le; omega

/-- **Section 1.1 (`F_n(p)`)** for order $p \ge 2$: $|F_n(p)| = F_{n+p}^{(p)}$. -/
theorem card_fibWords_of_two_le {n p : ℕ} (hp : 2 ≤ p) :
    (fibWords n p).card = kBonacci p (n + p) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n p with hnp | hpn
    · have hsub : fibWords n p = binaryWords n := by
        ext w; simp only [mem_fibWords, mem_binaryWords, and_iff_left_iff_imp]
        intro hlen; exact (List.longestRun_le_length true w).trans_lt (hlen ▸ hnp)
      rw [hsub, card_binaryWords, Nat.add_comm n p, kBonacci_add_eq_two_pow hp hnp]
    · rw [fibWords_eq_biUnion_of_le hp hpn, Finset.card_biUnion]
      · have hterm : ∀ r ∈ Finset.range p,
            ((fibWords (n - (r + 1)) p).map
              (appendSuffixEmb ([false] ++ List.replicate r true))).card =
              kBonacci p (n + p - 1 - r) := fun r hr ↦ by
          have hrp : r < p := Finset.mem_range.mp hr
          rw [Finset.card_map, ih (n - (r + 1)) (by omega)]
          congr 1; omega
        rw [Finset.sum_congr rfl hterm, kBonacci_add_eq_sum (by omega : 1 ≤ p) n]
        refine Finset.sum_bij (fun r _ ↦ n + p - 1 - r)
          (fun r hr ↦ Finset.mem_Ico.mpr ⟨by rw [Finset.mem_range] at hr; omega,
            by rw [Finset.mem_range] at hr; omega⟩)
          (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_range] at hr₁ hr₂; omega)
          (fun j hj ↦ by rw [Finset.mem_Ico] at hj
                         exact ⟨n + p - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun _ _ ↦ rfl)
      · intro r₁ _ r₂ _ hne
        refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        rcases Finset.mem_map.mp hw₁ with ⟨u₁, _, hu₁⟩
        rcases Finset.mem_map.mp hw₂ with ⟨u₂, _, hu₂⟩
        have hrev1 : w.reverse = List.replicate r₁ true ++ false :: u₁.reverse := by
          simp [← hu₁, List.reverse_replicate]
        have hrev2 : w.reverse = List.replicate r₂ true ++ false :: u₂.reverse := by
          simp [← hu₂, List.reverse_replicate]
        exact hne ((hrev1 ▸ leadingRun_replicate_append_false true r₁ u₁.reverse).symm.trans
          (hrev2 ▸ leadingRun_replicate_append_false true r₂ u₂.reverse))

/-- **Section 1.1 (`F_n(p)`)**: The number of length-$n$ binary words with no $p$ consecutive $1$'s
equals `kBonacci p (n + p)` for all $n, p \in \mathbb{N}$. -/
theorem card_fibWords_eq_kBonacci (n p : ℕ) : (fibWords n p).card = kBonacci p (n + p) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have h0 : fibWords n 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
      have hlt := (mem_fibWords.mp hw).2; omega
    rw [h0, Finset.card_empty, kBonacci_zero_left]
  rcases eq_or_ne p 1 with rfl | hp1
  · have h1 : fibWords n 1 = {List.replicate n false} := by
      ext w; simp only [mem_fibWords, Finset.mem_singleton]
      refine ⟨fun ⟨hlen, hlt⟩ ↦ ?_, ?_⟩
      · have hnt : true ∉ w := (List.longestRun_eq_zero_iff true w).mp (by omega)
        exact List.eq_replicate_iff.mpr ⟨hlen, fun b hb ↦ by cases b <;> [rfl; exact absurd hb hnt]⟩
      · rintro rfl
        have h0 : (List.replicate n false).longestRun true = 0 :=
          (List.longestRun_eq_zero_iff true _).mpr (by simp)
        exact ⟨List.length_replicate, by omega⟩
    rw [h1, Finset.card_singleton, kBonacci_one_left]
  exact card_fibWords_of_two_le (by omega)

/-! ## 2. Univariate `p`-nomial Coefficient (`F_n(p,k)`) -/

/-- When $n < k$, there are no length-$n$ binary words of weight $k$, so $F_n(p,k) = \emptyset$. -/
theorem fibWeightWords_eq_empty_of_lt {n p k : ℕ} (hk : n < k) : fibWeightWords n p k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rcases mem_fibWeightWords.mp hw with ⟨hlen, _, hwt⟩
  have hle := weight_le_length w
  omega

private def splitTrueRuns : List Bool → List ℕ
  | [] => [0]
  | false :: w => 0 :: splitTrueRuns w
  | true :: w =>
    match splitTrueRuns w with
    | [] => [1]
    | c :: cs => (c + 1) :: cs

private def joinTrueRuns (K : List ℕ) : List Bool :=
  List.intercalate [false] (K.map fun c ↦ List.replicate c true)

private lemma splitTrueRuns_ne_nil (w : List Bool) : splitTrueRuns w ≠ [] := by
  cases w with
  | nil => simp [splitTrueRuns]
  | cons b w => cases b with
    | false => simp [splitTrueRuns]
    | true => dsimp [splitTrueRuns]; cases splitTrueRuns w <;> simp

private lemma length_splitTrueRuns (w : List Bool) :
    (splitTrueRuns w).length = w.count false + 1 := by
  induction w with
  | nil => simp [splitTrueRuns]
  | cons b w ih => cases b with
    | false => simp [splitTrueRuns, ih]
    | true =>
      rcases h : splitTrueRuns w with _ | ⟨c, cs⟩
      · exact absurd h (splitTrueRuns_ne_nil w)
      · rw [h] at ih; simpa [splitTrueRuns, h, List.count_cons] using ih

private lemma sum_splitTrueRuns (w : List Bool) : (splitTrueRuns w).sum = weight w := by
  induction w with
  | nil => simp [splitTrueRuns]
  | cons b w ih => cases b with
    | false => simp [splitTrueRuns, ih]
    | true =>
      rcases h : splitTrueRuns w with _ | ⟨c, cs⟩
      · exact absurd h (splitTrueRuns_ne_nil w)
      · rw [h] at ih; simp only [splitTrueRuns, h, List.sum_cons, weight_cons_true] at ih ⊢; omega

private lemma head?_splitTrueRuns (w : List Bool) :
    (splitTrueRuns w).head? = some (w.leadingRun true) := by
  induction w with
  | nil => simp [splitTrueRuns]
  | cons b w ih => cases b with
    | false => simp [splitTrueRuns]
    | true =>
      rcases h : splitTrueRuns w with _ | ⟨c, cs⟩
      · exact absurd h (splitTrueRuns_ne_nil w)
      · rw [h] at ih; simp only [List.head?_cons, Option.some.injEq] at ih
        simp [splitTrueRuns, h, ih]

private lemma forall_le_splitTrueRuns_iff (w : List Bool) (M : ℕ) :
    (∀ c ∈ splitTrueRuns w, c ≤ M) ↔ w.longestRun true ≤ M := by
  induction w with
  | nil => simp [splitTrueRuns]
  | cons b w ih => cases b with
    | false => simp [splitTrueRuns, ih]
    | true =>
      have hhead := head?_splitTrueRuns w
      rcases h : splitTrueRuns w with _ | ⟨c, cs⟩
      · exact absurd h (splitTrueRuns_ne_nil w)
      · rw [h] at hhead ih; simp only [List.head?_cons, Option.some.injEq] at hhead
        rw [List.longestRun_cons, List.leadingRun_cons_self, max_le_iff, ← ih]
        simp only [splitTrueRuns, h, List.mem_cons, forall_eq_or_imp]
        rw [← hhead]
        exact ⟨fun ⟨hc, hcs⟩ ↦ ⟨hc, by omega, hcs⟩, fun ⟨hc, _, hcs⟩ ↦ ⟨hc, hcs⟩⟩

private lemma forall_lt_splitTrueRuns_iff (w : List Bool) (p : ℕ) :
    (∀ c ∈ splitTrueRuns w, c < p) ↔ w.longestRun true < p := by
  cases p with
  | zero =>
    refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (splitTrueRuns_ne_nil w)
    exact absurd (h c hc) (Nat.not_lt_zero _)
  | succ p => simpa [Nat.lt_succ_iff] using forall_le_splitTrueRuns_iff w p

private lemma joinTrueRuns_singleton (c : ℕ) : joinTrueRuns [c] = List.replicate c true := by
  simp [joinTrueRuns]

private lemma joinTrueRuns_cons_cons (c d : ℕ) (cs : List ℕ) :
    joinTrueRuns (c :: d :: cs) = List.replicate c true ++ false :: joinTrueRuns (d :: cs) := by
  simp [joinTrueRuns, List.intercalate_cons_cons]

private lemma joinTrueRuns_cons_succ {c : ℕ} (cs : List ℕ) :
    joinTrueRuns ((c + 1) :: cs) = true :: joinTrueRuns (c :: cs) := by
  cases cs <;> simp [joinTrueRuns_singleton, joinTrueRuns_cons_cons, List.replicate_succ]

private lemma joinTrueRuns_splitTrueRuns (w : List Bool) : joinTrueRuns (splitTrueRuns w) = w := by
  induction w with
  | nil => simp [splitTrueRuns, joinTrueRuns]
  | cons b w ih => cases b with
    | false =>
      rcases h : splitTrueRuns w with _ | ⟨d, cs⟩
      · exact absurd h (splitTrueRuns_ne_nil w)
      · rw [splitTrueRuns, h, joinTrueRuns_cons_cons, List.replicate_zero, List.nil_append]
        rw [← h, ih]
    | true =>
      rcases h : splitTrueRuns w with _ | ⟨c, cs⟩
      · exact absurd h (splitTrueRuns_ne_nil w)
      · simp only [splitTrueRuns, h, joinTrueRuns_cons_succ]; rw [← h, ih]

private lemma splitTrueRuns_replicate_true (c : ℕ) :
    splitTrueRuns (List.replicate c true) = [c] := by
  induction c with
  | zero => rfl
  | succ c ih => simp [List.replicate_succ, splitTrueRuns, ih]

private lemma splitTrueRuns_replicate_append_false (c : ℕ) (v : List Bool) :
    splitTrueRuns (List.replicate c true ++ false :: v) = c :: splitTrueRuns v := by
  induction c with
  | zero => simp [splitTrueRuns]
  | succ c ih => simp [List.replicate_succ, splitTrueRuns, ih]

private lemma splitTrueRuns_joinTrueRuns {K : List ℕ} (hK : K ≠ []) :
    splitTrueRuns (joinTrueRuns K) = K := by
  match K with
  | [] => exact absurd rfl hK
  | [c] => rw [joinTrueRuns_singleton, splitTrueRuns_replicate_true]
  | c :: d :: cs =>
    rw [joinTrueRuns_cons_cons, splitTrueRuns_replicate_append_false,
      splitTrueRuns_joinTrueRuns (by simp)]

/-- **Section 1.1 (`F_n(p,k)`)**: Explicit bijection between $F_n(p,k)$ and weak compositions of
$k$ into $n - k + 1$ parts strictly less than $p$. -/
def equivBoundedWeakComposition {n p k : ℕ} (hk : k ≤ n) :
    {w : List Bool // w ∈ fibWeightWords n p k} ≃
      {K : List ℕ // K ∈ Combinatorics.weakCompositions (n - k + 1) k ∧ ∀ c ∈ K, c < p} where
  toFun w := ⟨splitTrueRuns w.1, by
    rcases mem_fibWeightWords.mp w.2 with ⟨hlen, hrun, hwt⟩
    have hcf := count_false_add_weight w.1; rw [hlen, hwt] at hcf
    refine ⟨Combinatorics.mem_weakCompositions_iff.mpr ⟨?_, ?_⟩,
      (forall_lt_splitTrueRuns_iff w.1 p).mpr hrun⟩
    · rw [length_splitTrueRuns]; omega
    · rw [sum_splitTrueRuns, hwt]⟩
  invFun K := ⟨joinTrueRuns K.1, by
    rcases Combinatorics.mem_weakCompositions_iff.mp K.2.1 with ⟨hlen, hsum⟩
    have hKne : K.1 ≠ [] := fun hnil ↦ by rw [hnil, List.length_nil] at hlen; omega
    have hsp := splitTrueRuns_joinTrueRuns hKne
    have hcf : (joinTrueRuns K.1).count false = n - k := by
      have hlen' := length_splitTrueRuns (joinTrueRuns K.1); rw [hsp, hlen] at hlen'; omega
    have hwt : weight (joinTrueRuns K.1) = k := by
      have hs' := sum_splitTrueRuns (joinTrueRuns K.1); rw [hsp, hsum] at hs'; exact hs'.symm
    have hcfw := count_false_add_weight (joinTrueRuns K.1)
    have hrun : (joinTrueRuns K.1).longestRun true < p := by
      rw [← forall_lt_splitTrueRuns_iff, hsp]; exact K.2.2
    exact mem_fibWeightWords.mpr ⟨by omega, hrun, hwt⟩⟩
  left_inv w := Subtype.ext (joinTrueRuns_splitTrueRuns w.1)
  right_inv K := Subtype.ext (splitTrueRuns_joinTrueRuns (fun hnil ↦ by
    have hlen := (Combinatorics.mem_weakCompositions_iff.mp K.2.1).1
    rw [hnil, List.length_nil] at hlen; omega))

@[simp]
theorem equivBoundedWeakComposition_apply_length {n p k : ℕ} (hk : k ≤ n)
    (w : {w : List Bool // w ∈ fibWeightWords n p k}) :
    (equivBoundedWeakComposition hk w).1.length = n - k + 1 :=
  (Combinatorics.mem_weakCompositions_iff.mp (equivBoundedWeakComposition hk w).2.1).1

@[simp]
theorem equivBoundedWeakComposition_apply_sum {n p k : ℕ} (hk : k ≤ n)
    (w : {w : List Bool // w ∈ fibWeightWords n p k}) :
    (equivBoundedWeakComposition hk w).1.sum = k :=
  (Combinatorics.mem_weakCompositions_iff.mp (equivBoundedWeakComposition hk w).2.1).2

@[simp]
theorem equivBoundedWeakComposition_symm_apply {n p k : ℕ} (hk : k ≤ n)
    (K : {K : List ℕ // K ∈ Combinatorics.weakCompositions (n - k + 1) k ∧ ∀ c ∈ K, c < p}) :
    ((equivBoundedWeakComposition hk).symm K).1 =
      List.intercalate [false] (K.1.map fun c ↦ List.replicate c true) := by
  rfl

/-- Power-series coefficient identity for $F_n(p,k)$:
$|F_n(p,k)| = [X^k] (1 + X + \cdots + X^{p-1})^{n - k + 1}$. -/
theorem card_fibWeightWords_eq_powerSeries_coeff {n p k : ℕ} (hk : k ≤ n) :
    (fibWeightWords n p k).card =
      PowerSeries.coeff k
        ((∑ i ∈ Finset.range p, (PowerSeries.X : PowerSeries ℕ) ^ i) ^ (n - k + 1)) := by
  let S := (Combinatorics.weakCompositions (n - k + 1) k).filter (fun K ↦ ∀ c ∈ K, c < p)
  have hcard : (fibWeightWords n p k).card = S.card := by
    let e : {K : List ℕ // K ∈ Combinatorics.weakCompositions (n - k + 1) k ∧ ∀ c ∈ K, c < p} ≃
        ↥S :=
      { toFun K := ⟨K.1, Finset.mem_filter.mpr K.2⟩
        invFun K := ⟨K.1, Finset.mem_filter.mp K.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [← Fintype.card_coe (fibWeightWords n p k),
      Fintype.card_congr ((equivBoundedWeakComposition hk).trans e), Fintype.card_coe]
  rw [hcard, Combinatorics.coeff_pow_powerSeries_eq_sum_weakCompositions]
  have hcoeff : ∀ c : ℕ,
      PowerSeries.coeff c (∑ i ∈ Finset.range p, (PowerSeries.X : PowerSeries ℕ) ^ i) =
        if c < p then 1 else 0 := fun c ↦ by
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range p,
        PowerSeries.coeff c ((PowerSeries.X : PowerSeries ℕ) ^ i) = if i = c then 1 else 0 :=
      fun i _ ↦ by
        rw [PowerSeries.coeff_X_pow]
        by_cases hic : i = c
        · subst hic; simp
        · simp [hic, Ne.symm hic]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  have hprod : ∀ K : List ℕ,
      (K.map fun c ↦
        PowerSeries.coeff c (∑ i ∈ Finset.range p, (PowerSeries.X : PowerSeries ℕ) ^ i)).prod =
        if ∀ c ∈ K, c < p then 1 else 0 := fun K ↦ by
    simp_rw [hcoeff]
    induction K with
    | nil => simp
    | cons a K ih =>
      simp only [List.map_cons, List.prod_cons, List.mem_cons, forall_eq_or_imp, ih]
      by_cases ha : a < p <;> by_cases hK : ∀ c ∈ K, c < p <;> simp [ha, hK]
  simp_rw [hprod]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-- **Section 1.1 (`F_n(p,k)`)**: Polynomial $p$-nomial coefficient identity for $|F_n(p,k)|$:
$|F_n(p,k)| = [x^k](1 + x + \cdots + x^{p-1})^{n - k + 1}$. -/
theorem card_fibWeightWords_eq_coeff {n p k : ℕ} (hk : k ≤ n) :
    (fibWeightWords n p k).card =
      ((∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℕ) ^ i) ^ (n - k + 1)).coeff k := by
  rw [card_fibWeightWords_eq_powerSeries_coeff hk]
  have hcoe :
      Polynomial.coeToPowerSeries.ringHom
          ((∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℕ) ^ i) ^ (n - k + 1)) =
        (∑ i ∈ Finset.range p, (PowerSeries.X : PowerSeries ℕ) ^ i) ^ (n - k + 1) := by
    rw [map_pow, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [← hcoe, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]

/-- At $p = 2$, $|F_n(2,k)| = \binom{n - k + 1}{k}$. -/
theorem card_fibWeightWords_two {n k : ℕ} (hk : k ≤ n) :
    (fibWeightWords n 2 k).card = (n - k + 1).choose k := by
  rw [card_fibWeightWords_eq_coeff hk, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
    pow_one, add_comm (1 : Polynomial ℕ), Polynomial.coeff_X_add_one_pow, Nat.cast_id]

/-! ## 3. Explicit Dyck Word Bijection and Catalan Identities (`C_{2n}(1,n)`) -/

private def boolToDyckStep (b : Bool) : DyckStep :=
  if b then DyckStep.D else DyckStep.U

private def dyckStepToBool : DyckStep → Bool
  | DyckStep.U => false
  | DyckStep.D => true

private lemma boolToDyckStep_injective : Function.Injective boolToDyckStep :=
  fun a b _ ↦ by cases a <;> cases b <;> simp_all [boolToDyckStep]

private lemma dyckStepToBool_injective : Function.Injective dyckStepToBool :=
  fun a b _ ↦ by cases a <;> cases b <;> simp_all [dyckStepToBool]

private lemma dyckStepToBool_boolToDyckStep (b : Bool) :
    dyckStepToBool (boolToDyckStep b) = b := by cases b <;> rfl

private lemma boolToDyckStep_dyckStepToBool (s : DyckStep) :
    boolToDyckStep (dyckStepToBool s) = s := by cases s <;> rfl

/-- **Section 1.1 (`C_{2n}(1,n)`)**: Explicit bijection between $C_{2n}(1,n)$ and `DyckWord`s of
semilength $n$, mapping `false` (`0`) to `DyckStep.U` and `true` (`1`) to `DyckStep.D`. -/
def equivDyckWord (n : ℕ) :
    {w : List Bool // w ∈ prefixConstrainedWords (2 * n) 1 n} ≃ {d : DyckWord // d.semilength = n}
    where
  toFun w :=
    have hw := mem_prefixConstrainedWords.mp w.2
    have hcf : w.1.count false = n := by
      have h := count_false_add_weight w.1; rw [hw.1, hw.2.1] at h; omega
    have hct : w.1.count true = n := by simpa [weight_eq_count_true] using hw.2.1
    ⟨{ toList := w.1.map boolToDyckStep
       count_U_eq_count_D := by
         change (w.1.map boolToDyckStep).count (boolToDyckStep false) =
           (w.1.map boolToDyckStep).count (boolToDyckStep true)
         rw [List.count_map_of_injective _ _ boolToDyckStep_injective,
           List.count_map_of_injective _ _ boolToDyckStep_injective, hcf, hct]
       count_D_le_count_U := fun i ↦ by
         rw [← List.map_take]
         change ((w.1.take i).map boolToDyckStep).count (boolToDyckStep true) ≤
           ((w.1.take i).map boolToDyckStep).count (boolToDyckStep false)
         rw [List.count_map_of_injective _ _ boolToDyckStep_injective,
           List.count_map_of_injective _ _ boolToDyckStep_injective]
         simpa using hw.2.2 (w.1.take i) (List.take_prefix i w.1) }, by
      change (w.1.map boolToDyckStep).count (boolToDyckStep false) = n
      rw [List.count_map_of_injective _ _ boolToDyckStep_injective, hcf]⟩
  invFun d := ⟨d.1.toList.map dyckStepToBool, by
    refine mem_prefixConstrainedWords.mpr ⟨?_, ?_, ?_⟩
    · rw [List.length_map, ← DyckWord.two_mul_semilength_eq_length, d.2]
    · rw [weight_eq_count_true]
      change (d.1.toList.map dyckStepToBool).count (dyckStepToBool DyckStep.D) = n
      rw [List.count_map_of_injective _ _ dyckStepToBool_injective,
        ← DyckWord.semilength_eq_count_D, d.2]
    · rw [isPrefixConstrained_iff_forall_take]
      intro m _
      rw [Nat.one_mul, ← List.map_take]
      change ((d.1.toList.take m).map dyckStepToBool).count (dyckStepToBool DyckStep.D) ≤
        ((d.1.toList.take m).map dyckStepToBool).count (dyckStepToBool DyckStep.U)
      rw [List.count_map_of_injective _ _ dyckStepToBool_injective,
        List.count_map_of_injective _ _ dyckStepToBool_injective]
      exact d.1.count_D_le_count_U m⟩
  left_inv w := Subtype.ext
    (by simp [List.map_map, Function.comp_def, dyckStepToBool_boolToDyckStep])
  right_inv d := Subtype.ext (DyckWord.ext
    (by simp [List.map_map, Function.comp_def, boolToDyckStep_dyckStepToBool]))

@[simp]
theorem equivDyckWord_apply_toList (n : ℕ)
    (w : {w : List Bool // w ∈ prefixConstrainedWords (2 * n) 1 n}) :
    (equivDyckWord n w).1.toList = w.1.map fun b ↦ if b then DyckStep.D else DyckStep.U := by
  rfl

@[simp]
theorem equivDyckWord_symm_apply (n : ℕ) (d : {d : DyckWord // d.semilength = n}) :
    ((equivDyckWord n).symm d).1 =
      d.1.toList.map fun s ↦ match s with | DyckStep.U => false | DyckStep.D => true := by
  rfl

/-- Binomial-difference form for Dyck words: $|C_{2n}(1,n)| = \binom{2n}{n} - \binom{2n}{n-1}$
for $n \ge 1$. -/
theorem card_prefixConstrainedWords_dyck_eq_choose_sub {n : ℕ} (hn : 1 ≤ n) :
    (prefixConstrainedWords (2 * n) 1 n).card = (2 * n).choose n - (2 * n).choose (n - 1) := by
  simpa using card_prefixConstrainedWords (2 * n) 1 n hn (by omega)

/-- Product identity for Dyck words: $(n + 1) |C_{2n}(1,n)| = \binom{2n}{n}$. -/
theorem succ_mul_card_prefixConstrainedWords_dyck (n : ℕ) :
    (n + 1) * (prefixConstrainedWords (2 * n) 1 n).card = (2 * n).choose n := by
  rw [card_prefixConstrainedWords_dyck_eq_catalan, ← Nat.centralBinom_eq_two_mul_choose,
    succ_mul_catalan_eq_centralBinom]

/-- Quotient form for Dyck words: $|C_{2n}(1,n)| = \binom{2n}{n} / (n + 1)$. -/
theorem card_prefixConstrainedWords_dyck_eq_div (n : ℕ) :
    (prefixConstrainedWords (2 * n) 1 n).card = (2 * n).choose n / (n + 1) := by
  rw [← succ_mul_card_prefixConstrainedWords_dyck n, Nat.mul_div_cancel_left _ (Nat.succ_pos n)]

/-! ## 4. Explicit `t`-ary / Ternary Tree Bijection and Pfaff–Fuss–Catalan Numbers -/

private def encTree (p : ℕ) : Combinatorics.TAryTree (p + 1) → List Bool
  | .nil => [false]
  | .node cs => (List.ofFn fun i ↦ encTree p (cs i)).flatten ++ [true]

private lemma weight_encTree (p : ℕ) (tr : Combinatorics.TAryTree (p + 1)) :
    weight (encTree p tr) = tr.numNodes := by
  induction tr with
  | nil => simp [encTree]
  | node cs ih =>
    simp only [encTree, weight_eq_count_true, List.count_append, List.count_flatten, List.map_ofFn,
      Function.comp_def, List.sum_ofFn, List.count_singleton, beq_self_eq_true, ↓reduceIte,
      Combinatorics.TAryTree.numNodes_node]
    simp_rw [← weight_eq_count_true, ih]; omega

private lemma count_false_encTree (p : ℕ) (tr : Combinatorics.TAryTree (p + 1)) :
    (encTree p tr).count false = p * tr.numNodes + 1 := by
  induction tr with
  | nil => simp [encTree]
  | node cs ih =>
    simp only [encTree, List.count_append, List.count_flatten, List.map_ofFn, Function.comp_def,
      List.sum_ofFn, List.count_singleton, Combinatorics.TAryTree.numNodes_node]
    have htf : (true == false) = false := rfl
    simp only [htf, Bool.false_eq_true, ↓reduceIte, add_zero]
    simp_rw [ih, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]; ring

private lemma prefix_flatten_cases {α : Type*} {L : List (List α)} {u : List α}
    (hne : u ≠ []) (hu : u <+: L.flatten) :
    ∃ (L₁ : List (List α)) (x : List α) (L₂ : List (List α)) (u' : List α),
      L = L₁ ++ x :: L₂ ∧ u' ≠ [] ∧ u' <+: x ∧ u = L₁.flatten ++ u' := by
  induction L generalizing u with
  | nil =>
    rw [List.flatten_nil, List.prefix_nil] at hu
    exact absurd hu hne
  | cons a L ih =>
    rw [List.flatten_cons] at hu
    rcases hu with ⟨t, ht⟩
    rcases List.append_eq_append_iff.mp ht with ⟨c, hc1, hc2⟩ | ⟨c, hc1, hc2⟩
    · exact ⟨[], a, L, u, rfl, hne, ⟨c, hc1.symm⟩, rfl⟩
    · rcases c with _ | ⟨y, ys⟩
      · simp only [List.append_nil] at hc1
        exact ⟨[], a, L, a, rfl, hc1 ▸ hne, List.prefix_rfl, by simp [hc1]⟩
      · obtain ⟨L₁, x, L₂, u', hL, hu'_ne, hu'_p, hcy⟩ := ih (by simp) ⟨t, hc2.symm⟩
        exact ⟨a :: L₁, x, L₂, u', by rw [hL]; rfl, hu'_ne, hu'_p,
          by rw [hc1, hcy, List.flatten_cons, List.append_assoc]⟩

private lemma prefix_count_encTree (p : ℕ) (tr : Combinatorics.TAryTree (p + 1))
    {u : List Bool} (hne : u ≠ []) (hu : u <+: encTree p tr) :
    p * u.count true + 1 ≤ u.count false := by
  induction tr generalizing u with
  | nil =>
    simp only [encTree] at hu
    rcases hu with ⟨t, ht⟩
    rcases u with _ | ⟨b, u'⟩
    · exact absurd rfl hne
    · rcases t with _ | ⟨_, _⟩
      · simp only [List.append_nil] at ht; cases ht; simp
      · have := congrArg List.length ht; simp at this
  | node cs ih =>
    simp only [encTree] at hu
    have hcase : u <+: (List.ofFn fun i ↦ encTree p (cs i)).flatten ∨
        u = (List.ofFn fun i ↦ encTree p (cs i)).flatten ++ [true] := by
      rcases hu with ⟨t, ht⟩
      rcases List.eq_nil_or_concat t with rfl | ⟨t', c, rfl⟩
      · exact Or.inr (by simpa using ht)
      · rw [List.concat_eq_append, ← List.append_assoc] at ht
        exact Or.inl ⟨t', List.append_inj_left' ht rfl⟩
    rcases hcase with hpref | rfl
    · obtain ⟨L₁, x, _, u', hL, hu'_ne, hu'_p, hu_eq⟩ := prefix_flatten_cases hne hpref
      have hx_mem : x ∈ List.ofFn fun i ↦ encTree p (cs i) := by rw [hL]; simp
      rcases List.mem_ofFn.mp hx_mem with ⟨i₀, rfl⟩
      have h_u' := ih i₀ hu'_ne hu'_p
      have hL₁_sub : ∀ y ∈ L₁, p * y.count true ≤ y.count false := fun y hy ↦ by
        have hy_mem : y ∈ List.ofFn fun i ↦ encTree p (cs i) := by rw [hL]; simp [hy]
        rcases List.mem_ofFn.mp hy_mem with ⟨i, rfl⟩
        have hwt := weight_encTree p (cs i); have hcf := count_false_encTree p (cs i)
        rw [weight_eq_count_true] at hwt; rw [← hwt] at hcf; omega
      have hL₁_sum : p * L₁.flatten.count true ≤ L₁.flatten.count false := by
        rw [List.count_flatten, List.count_flatten]
        clear hL h_u' hx_mem hu'_ne hu'_p hu_eq hpref hu
        induction L₁ with
        | nil => simp
        | cons y L₁ ihL =>
          have hy := hL₁_sub y (by simp)
          have htail := ihL fun z hz ↦ hL₁_sub z (by simp [hz])
          simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega
      rw [hu_eq, List.count_append, List.count_append, Nat.mul_add]; omega
    · have hwt := weight_encTree p (.node cs); have hcf := count_false_encTree p (.node cs)
      simp only [encTree, weight_eq_count_true] at hwt hcf; rw [← hwt] at hcf; omega

private lemma encTree_cons_false (p : ℕ) (tr : Combinatorics.TAryTree (p + 1)) :
    ∃ w : List Bool, encTree p tr = false :: w ∧
      w ∈ prefixConstrainedWords ((p + 1) * tr.numNodes) p tr.numNodes := by
  have hcf := count_false_encTree p tr
  have hne : encTree p tr ≠ [] := fun h0 ↦ by rw [h0, List.count_nil] at hcf; omega
  rcases List.exists_cons_of_ne_nil hne with ⟨b, w, hbw⟩
  have hb_pref : [b] <+: encTree p tr := ⟨w, by simpa using hbw.symm⟩
  have hcnt := prefix_count_encTree p tr (by simp) hb_pref
  have hb : b = false := by
    cases b with
    | false => rfl
    | true => simp at hcnt
  subst hb
  refine ⟨w, hbw, mem_prefixConstrainedWords.mpr ⟨?_, ?_, fun v hv ↦ ?_⟩⟩
  · have hwt := weight_encTree p tr; have hcfw := count_false_add_weight w
    rw [hbw, weight_cons_false] at hwt; rw [hbw, List.count_cons_self] at hcf
    have hmul := Nat.add_one_mul p tr.numNodes; omega
  · have hwt := weight_encTree p tr; rwa [hbw, weight_cons_false] at hwt
  · rcases hv with ⟨t, rfl⟩
    have hv_pref : false :: v <+: encTree p tr := ⟨t, by simp [hbw]⟩
    have hcnt' := prefix_count_encTree p tr (by simp) hv_pref
    simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      add_zero] at hcnt'
    omega

private def decStep (p : ℕ) (stk : List (Combinatorics.TAryTree (p + 1))) :
    Bool → List (Combinatorics.TAryTree (p + 1))
  | false => .nil :: stk
  | true =>
    if h : p + 1 ≤ stk.length then
      .node (fun i : Fin (p + 1) ↦ stk[p - i.1]'(by omega)) :: stk.drop (p + 1)
    else stk

private lemma foldl_decStep_flatten_of_forall (p : ℕ)
    (ts : List (Combinatorics.TAryTree (p + 1)))
    (ht : ∀ t ∈ ts, ∀ stk, List.foldl (decStep p) stk (encTree p t) = t :: stk)
    (stk : List (Combinatorics.TAryTree (p + 1))) :
    List.foldl (decStep p) stk (ts.map (encTree p)).flatten = ts.reverse ++ stk := by
  induction ts generalizing stk with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.flatten_cons, List.foldl_append, ht t (by simp) stk,
      ih (fun s hs ↦ ht s (by simp [hs])) (t :: stk)]
    simp

private lemma foldl_decStep_encTree (p : ℕ) (tr : Combinatorics.TAryTree (p + 1))
    (stk : List (Combinatorics.TAryTree (p + 1))) :
    List.foldl (decStep p) stk (encTree p tr) = tr :: stk := by
  induction tr generalizing stk with
  | nil => simp [encTree, decStep]
  | node cs ih =>
    have hmap : (List.ofFn fun i ↦ encTree p (cs i)) = (List.ofFn cs).map (encTree p) := by
      simp [List.map_ofFn, Function.comp_def]
    simp only [encTree, List.foldl_append]
    rw [hmap, foldl_decStep_flatten_of_forall p (List.ofFn cs) (fun t ht s ↦ by
      rcases List.mem_ofFn.mp ht with ⟨i, rfl⟩; exact ih i s) stk]
    simp only [List.foldl_cons, List.foldl_nil, decStep]
    have hlen : p + 1 ≤ ((List.ofFn cs).reverse ++ stk).length := by simp
    simp only [hlen, ↓reduceDIte]
    congr 1
    · congr 1; ext i
      rw [List.getElem_append_left (by rw [List.length_reverse, List.length_ofFn]; omega),
        List.getElem_reverse]
      simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; ext; dsimp; omega
    · exact List.drop_left' (by simp)

private lemma decStep_prefix_invariant (p : ℕ) (u : List Bool)
    (hu : ∀ v, v ≠ [] → v <+: u → p * v.count true + 1 ≤ v.count false) :
    let stk := List.foldl (decStep p) [] u
    (stk.reverse.map (encTree p)).flatten = u ∧ stk.length + p * u.count true = u.count false := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rcases ih (fun v hv hvu ↦ hu v hv (hvu.trans (List.prefix_append u [b]))) with ⟨hflat, hlen⟩
    have hfull := hu (u ++ [b]) (by simp) List.prefix_rfl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set stk := List.foldl (decStep p) [] u
    cases b with
    | false =>
      constructor
      · simp only [decStep, List.reverse_cons, List.map_append, List.map_singleton,
          List.flatten_append, List.flatten_singleton, encTree]
        rw [hflat]
      · simp [decStep]; omega
    | true =>
      have hc1 : (u ++ [true]).count true = u.count true + 1 := by simp
      have hc0 : (u ++ [true]).count false = u.count false := by simp
      rw [hc1, hc0] at hfull
      have hp1 : p * (u.count true + 1) = p * u.count true + p := by ring
      have hstk : p + 1 ≤ stk.length := by omega
      simp only [decStep, hstk, ↓reduceDIte]
      set cs : Fin (p + 1) → Combinatorics.TAryTree (p + 1) := fun i ↦ stk[p - i.1]'(by omega)
      have hrev_take : (stk.take (p + 1)).reverse = List.ofFn cs := by
        refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
        have hj : j < p + 1 := by simpa using hj₂
        rw [List.getElem_reverse, List.getElem_take, List.getElem_ofFn]
        simp only [List.length_take, Nat.min_eq_left hstk, cs]
        congr 1
      have hsplit : stk.reverse = (stk.drop (p + 1)).reverse ++ List.ofFn cs := by
        rw [← hrev_take, ← List.reverse_append, List.take_append_drop]
      have hmap : (List.ofFn fun i ↦ encTree p (cs i)) = (List.ofFn cs).map (encTree p) := by
        simp [List.map_ofFn, Function.comp_def]
      constructor
      · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, encTree]
        rw [hmap, ← List.append_assoc, ← List.flatten_append, ← List.map_append, ← hsplit, hflat]
      · rw [hc1, hc0, List.length_cons, List.length_drop, hp1]; omega

private def decTree (p : ℕ) (w : List Bool) : Combinatorics.TAryTree (p + 1) :=
  match List.foldl (decStep p) [] (false :: w) with
  | [tr] => tr
  | _ => .nil

private lemma encTree_decTree {p n : ℕ} {w : List Bool}
    (hw : w ∈ prefixConstrainedWords ((p + 1) * n) p n) :
    encTree p (decTree p w) = false :: w ∧ (decTree p w).numNodes = n := by
  have hu : ∀ v, v ≠ [] → v <+: false :: w → p * v.count true + 1 ≤ v.count false := by
    intro v hv hvu
    rcases v with _ | ⟨b, v'⟩
    · exact absurd rfl hv
    · rcases hvu with ⟨t, ht⟩; cases ht
      have hpc := (mem_prefixConstrainedWords.mp hw).2.2 v' ⟨t, rfl⟩
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        add_zero]
      omega
  rcases decStep_prefix_invariant p (false :: w) hu with ⟨hflat, hlen⟩
  rcases mem_prefixConstrainedWords.mp hw with ⟨hw_len, hw_wt, _⟩
  have hcfw := count_false_add_weight w; rw [hw_len, hw_wt] at hcfw
  have hct : (false :: w).count true = n := by simpa [weight_eq_count_true] using hw_wt
  have hmul := Nat.add_one_mul p n
  have hcf : (false :: w).count false = p * n + 1 := by simp only [List.count_cons_self]; omega
  have hlen1 : (List.foldl (decStep p) [] (false :: w)).length = 1 := by
    rw [hct, hcf] at hlen; omega
  rcases List.length_eq_one_iff.mp hlen1 with ⟨tr, hstk⟩
  have hdec : decTree p w = tr := by simp [decTree, hstk]
  have henc : encTree p tr = false :: w := by simpa [hstk] using hflat
  have hnum : tr.numNodes = n := by
    have hwt := weight_encTree p tr
    rw [henc, weight_cons_false, hw_wt] at hwt; exact hwt.symm
  exact ⟨hdec ▸ henc, hdec ▸ hnum⟩

/-- **Section 1.1 (`C_{(p+1)n}(p,n)`)**: Explicit reverse-Polish (Łukasiewicz) bijection between
$C_{(p+1)n}(p,n)$ and $(p + 1)$-ary trees (`Combinatorics.TAryTree (p + 1)`) with $n$ internal
nodes. -/
def equivTAryTree (p n : ℕ) :
    {w : List Bool // w ∈ prefixConstrainedWords ((p + 1) * n) p n} ≃
      {tr : Combinatorics.TAryTree (p + 1) // tr.numNodes = n} where
  toFun w := ⟨decTree p w.1, (encTree_decTree w.2).2⟩
  invFun tr := ⟨(encTree p tr.1).tail, by
    obtain ⟨w, hbw, hw⟩ := encTree_cons_false p tr.1
    rw [hbw, List.tail_cons, ← tr.2]; exact hw⟩
  left_inv w := Subtype.ext (by dsimp; rw [(encTree_decTree w.2).1, List.tail_cons])
  right_inv tr := Subtype.ext (by
    obtain ⟨w, hbw, _⟩ := encTree_cons_false p tr.1
    have hcons : false :: (encTree p tr.1).tail = encTree p tr.1 := by rw [hbw, List.tail_cons]
    dsimp; simp only [decTree, hcons, foldl_decStep_encTree])

private lemma false_cons_equivTAryTree_symm (p n : ℕ)
    (tr : {tr : Combinatorics.TAryTree (p + 1) // tr.numNodes = n}) :
    false :: ((equivTAryTree p n).symm tr).1 = encTree p tr.1 := by
  obtain ⟨w, hbw, _⟩ := encTree_cons_false p tr.1
  dsimp [equivTAryTree]
  rw [hbw, List.tail_cons]

theorem equivTAryTree_apply_nil (p : ℕ)
    (w : {w : List Bool // w ∈ prefixConstrainedWords ((p + 1) * 0) p 0}) :
    (equivTAryTree p 0 w).1 = .nil :=
  (Combinatorics.TAryTree.numNodes_eq_zero_iff _).mp (equivTAryTree p 0 w).2

theorem equivTAryTree_symm_apply_nil (p : ℕ) :
    ((equivTAryTree p 0).symm ⟨.nil, rfl⟩).1 = [] := by
  rfl

@[simp]
theorem equivTAryTree_symm_apply_node {p n : ℕ}
    (cs : Fin (p + 1) → Combinatorics.TAryTree (p + 1))
    (hn : (Combinatorics.TAryTree.node cs).numNodes = n) :
    ((equivTAryTree p n).symm ⟨.node cs, hn⟩).1 =
      ((List.ofFn fun i : Fin (p + 1) ↦
        false :: ((equivTAryTree p (cs i).numNodes).symm ⟨cs i, rfl⟩).1).flatten ++
          [true]).tail := by
  simp_rw [false_cons_equivTAryTree_symm]
  rfl

/-- **Section 1.1 (`C_{3n}(2,n)`)**: Ternary-tree specialization (`p = 2`, OEIS A001764) of
`equivTAryTree`, giving a bijection between $C_{3n}(2,n)$ and `Combinatorics.TAryTree 3` with $n$
internal nodes. -/
def equivTernaryTree (n : ℕ) :
    {w : List Bool // w ∈ prefixConstrainedWords (3 * n) 2 n} ≃
      {tr : Combinatorics.TAryTree 3 // tr.numNodes = n} :=
  equivTAryTree 2 n

theorem equivTernaryTree_def (n : ℕ) : equivTernaryTree n = equivTAryTree 2 n := by rfl

@[simp]
theorem equivTernaryTree_apply (n : ℕ)
    (w : {w : List Bool // w ∈ prefixConstrainedWords (3 * n) 2 n}) :
    equivTernaryTree n w = equivTAryTree 2 n w := by
  rfl

@[simp]
theorem equivTernaryTree_symm_apply (n : ℕ)
    (tr : {tr : Combinatorics.TAryTree 3 // tr.numNodes = n}) :
    (equivTernaryTree n).symm tr = (equivTAryTree 2 n).symm tr := by
  rfl

/-- The Pfaff–Fuss–Catalan number $\frac{1}{p n + 1}\binom{(p + 1) n}{n}$. -/
@[expose] def fussCatalan (p n : ℕ) : ℕ :=
  ((p + 1) * n).choose n / (p * n + 1)

lemma fussCatalan_def (p n : ℕ) :
    fussCatalan p n = ((p + 1) * n).choose n / (p * n + 1) := rfl

private lemma mul_raneyCatalan_succ_eq_choose (p n : ℕ) :
    (p * n + 1) * Nat.raneyCatalan (p + 1) n = ((p + 1) * n).choose n := by
  have h1 := Nat.mul_raneyCatalan_eq_choose (p + 1) n
  have h3 := Nat.choose_mul_succ_eq ((p + 1) * n) n
  have hsub : (p + 1) * n + 1 - n = p * n + 1 := by rw [Nat.succ_mul]; omega
  rw [hsub, ← h1] at h3
  have hmul : ((p + 1) * n + 1) * ((p * n + 1) * Nat.raneyCatalan (p + 1) n) =
      ((p + 1) * n + 1) * ((p + 1) * n).choose n := by
    calc ((p + 1) * n + 1) * ((p * n + 1) * Nat.raneyCatalan (p + 1) n)
        = ((p + 1) * n + 1) * Nat.raneyCatalan (p + 1) n * (p * n + 1) := by ring
      _ = ((p + 1) * n).choose n * ((p + 1) * n + 1) := h3.symm
      _ = ((p + 1) * n + 1) * ((p + 1) * n).choose n := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) hmul

/-- Relating Raney's `(p + 1)`-Fuss–Catalan number `Nat.raneyCatalan (p + 1) n` to
`fussCatalan p n`. -/
theorem raneyCatalan_succ_eq_fussCatalan (p n : ℕ) :
    Nat.raneyCatalan (p + 1) n = fussCatalan p n := by
  rw [fussCatalan_def, ← mul_raneyCatalan_succ_eq_choose p n,
    Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

/-- **Section 1.1 (`C_{(p+1)n}(p,n)`)**: Pfaff–Fuss–Catalan enumeration
$|C_{(p+1)n}(p,n)| = \mathrm{fussCatalan}(p, n)$. -/
theorem card_prefixConstrainedWords_fussCatalan (n p : ℕ) :
    (prefixConstrainedWords ((p + 1) * n) p n).card = fussCatalan p n := by
  rw [← Fintype.card_coe, Fintype.card_congr (equivTAryTree p n),
    Combinatorics.TAryTree.fintypeCard_numNodes_eq_raneyCatalan,
    raneyCatalan_succ_eq_fussCatalan]

/-- Product identity for Pfaff–Fuss–Catalan numbers:
$(p n + 1) |C_{(p+1)n}(p,n)| = \binom{(p + 1) n}{n}$. -/
theorem mul_card_prefixConstrainedWords_eq_choose (n p : ℕ) :
    (p * n + 1) * (prefixConstrainedWords ((p + 1) * n) p n).card = ((p + 1) * n).choose n := by
  rw [card_prefixConstrainedWords_fussCatalan, ← raneyCatalan_succ_eq_fussCatalan,
    mul_raneyCatalan_succ_eq_choose]

/-- Quotient form for Pfaff–Fuss–Catalan numbers:
$|C_{(p+1)n}(p,n)| = \binom{(p + 1) n}{n} / (p n + 1)$. -/
theorem card_prefixConstrainedWords_fussCatalan_eq_div (n p : ℕ) :
    (prefixConstrainedWords ((p + 1) * n) p n).card = ((p + 1) * n).choose n / (p * n + 1) := by
  rw [card_prefixConstrainedWords_fussCatalan, fussCatalan_def]

end Papers.arxiv_2406_16405
