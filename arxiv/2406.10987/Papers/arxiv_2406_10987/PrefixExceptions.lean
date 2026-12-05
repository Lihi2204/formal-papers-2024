module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Inequalities for $k$-regular partitions", arXiv:2406.10987,
   https://arxiv.org/abs/2406.10987v1, DOI: https://doi.org/10.1007/s40993-025-00684-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10987.Defs

/-!
# Finite-Prefix Bessenrodt--Ono Positivity, Interval Quadratic Bounds, and Exception Tables

This module establishes the infinite $(2, b)$ Bessenrodt--Ono exception family for $2$-regular
partitions, builds a strict dynamic-programming prefix evaluator and lockstep pair scanner for
weighted partition counts, proves exact anchor evaluations and full interval quadratic lower bounds,
verifies finite base-case Bessenrodt--Ono positivity across the prefix ranges needed for $k \ge 4$,
$k = 3$, and $k = 2$, and classifies all small-sum equality and strict-reverse exceptions below the
respective sum thresholds $m_k$, proved under standard Lean axioms.

## Main declarations
- Infinite $(2, b)$ exception family at $k = 2$:
  `regularCount_two_lt_add_two`, `two_pair_mem_regularLtSet_two`,
  `two_pair_notMem_regularEqSet_two`.
- Exact evaluations and interval quadratic lower bounds:
  `partitionCount_eight`, `regularCount_three_16`, `regularCount_two_21`,
  `forty_mul_sq_lt_regularCount_of_ge_four`, `four_eighty_mul_sq_lt_regularCount_of_ge_four`,
  `forty_mul_sq_lt_regularCount_three`, `five_eighty_four_ten_mul_sq_lt_regularCount_three`,
  `sixty_mul_sq_lt_regularCount_two`, `four_sixty_two_ten_mul_sq_lt_regularCount_two`.
- Finite base-case Bessenrodt--Ono positivity:
  `satisfiesBessenrodtOno_regularCount_of_sum_Icc_ge_four`,
  `satisfiesBessenrodtOno_regularCount_three_of_sum_Icc`,
  `satisfiesBessenrodtOno_regularCount_two_of_sum_Icc`.
- Small-sum exception classifications below $m_k$:
  `mem_regularEqSet_iff_table_of_add_le_nine`,
  `mem_regularLtSet_iff_table_of_add_le_nine`,
  `mem_regularEqSet_three_iff_table_of_add_le_16`,
  `mem_regularLtSet_three_iff_table_of_add_le_16`,
  `mem_regularEqSet_two_iff_table_of_add_le_21`,
  `mem_regularLtSet_two_iff_table_of_add_le_21`.

## Source correspondence
- Source file: `main.tex`, `arXiv:2406.10987v1`, Sections 2--3
  (lines 315--814):
  - Infinite $(2, b)$ family in $F_2$ (Table `\label{ausnahmetabelle}`, line 344):
    `regularCount_two_lt_add_two`, `two_pair_mem_regularLtSet_two`,
    `two_pair_notMem_regularEqSet_two`.
  - Prefix evaluations, Equation `\label{big}` bound constants, and interval quadratic bounds
    (lines 592--610, 714--814): `partitionCount_eight`, `regularCount_three_16`,
    `regularCount_two_21`, `forty_mul_sq_lt_regularCount_of_ge_four`,
    `four_eighty_mul_sq_lt_regularCount_of_ge_four`, `forty_mul_sq_lt_regularCount_three`,
    `five_eighty_four_ten_mul_sq_lt_regularCount_three`, `sixty_mul_sq_lt_regularCount_two`,
    `four_sixty_two_ten_mul_sq_lt_regularCount_two`,
    `satisfiesBessenrodtOno_regularCount_of_sum_Icc_ge_four`,
    `satisfiesBessenrodtOno_regularCount_three_of_sum_Icc`,
    `satisfiesBessenrodtOno_regularCount_two_of_sum_Icc`.
  - Small-sum exception classifications in Tables `\label{ausnahmetabelle}` and
    `\label{ausnahmetabelle7-10}` for `\label{Hauptresultat}` (lines 327--495):
    `mem_regularEqSet_iff_table_of_add_le_nine`,
    `mem_regularLtSet_iff_table_of_add_le_nine`,
    `mem_regularEqSet_three_iff_table_of_add_le_16`,
    `mem_regularLtSet_three_iff_table_of_add_le_16`,
    `mem_regularEqSet_two_iff_table_of_add_le_21`,
    `mem_regularLtSet_two_iff_table_of_add_le_21`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_10987

open Combinatorics Nat.Partition
open scoped BigOperators Finset

/-! ### 1. Infinite $(2, b)$ Exception Family at $k = 2$ -/

private def insertTwoOnes {b : ℕ} (p : b.Partition) : (b + 2).Partition where
  parts := 1 ::ₘ 1 ::ₘ p.parts
  parts_pos hi := by
    rcases Multiset.mem_cons.mp hi with rfl | hi'
    · exact zero_lt_one
    · rcases Multiset.mem_cons.mp hi' with rfl | hi''
      · exact zero_lt_one
      · exact p.parts_pos hi''
  parts_sum := by
    simp only [Multiset.sum_cons, p.parts_sum]
    omega

private lemma insertTwoOnes_injective (b : ℕ) :
    Function.Injective (insertTwoOnes (b := b)) := by
  intro p q hpq
  have hm : (1 : ℕ) ::ₘ 1 ::ₘ p.parts = 1 ::ₘ 1 ::ₘ q.parts :=
    congrArg Nat.Partition.parts hpq
  simp only [Multiset.cons_inj_right] at hm
  exact Nat.Partition.ext hm

private lemma insertTwoOnes_mem_odds {b : ℕ} {p : b.Partition} (hp : p ∈ odds b) :
    insertTwoOnes p ∈ odds (b + 2) := by
  simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  intro i hi
  rcases Multiset.mem_cons.mp hi with rfl | hi'
  · decide
  · rcases Multiset.mem_cons.mp hi' with rfl | hi''
    · decide
    · exact hp i hi''

private lemma two_le_count_one_insertTwoOnes {b : ℕ} (p : b.Partition) :
    2 ≤ (insertTwoOnes p).parts.count 1 := by
  simp only [insertTwoOnes, Multiset.count_cons_self]
  omega

private lemma exists_odds_add_two_count_one_lt_two {b : ℕ} (hb : 2 ≤ b) :
    ∃ w ∈ odds (b + 2), w.parts.count 1 < 2 := by
  by_cases he : Even b
  · let w : (b + 2).Partition :=
      { parts := (b + 1) ::ₘ {1}
        parts_pos hi := by
          rcases Multiset.mem_cons.mp hi with rfl | hi'
          · exact Nat.succ_pos b
          · rw [Multiset.mem_singleton.mp hi']
            exact zero_lt_one
        parts_sum := by simp }
    refine ⟨w, ?_, ?_⟩
    · simp only [w, odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | hi'
      · obtain ⟨m, rfl⟩ := he
        rintro ⟨r, hr⟩
        omega
      · rw [Multiset.mem_singleton.mp hi']
        decide
    · have hne : 1 ≠ b + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hb)
      change ((b + 1) ::ₘ ({1} : Multiset ℕ)).count 1 < 2
      rw [Multiset.count_cons_of_ne hne, Multiset.count_singleton_self]
      decide
  · let w : (b + 2).Partition :=
      { parts := {b + 2}
        parts_pos hi := by
          rw [Multiset.mem_singleton.mp hi]
          exact Nat.succ_pos _
        parts_sum := by simp }
    refine ⟨w, ?_, ?_⟩
    · simp only [w, odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
        Multiset.mem_singleton, forall_eq]
      rintro ⟨r, hr⟩
      exact he ⟨r - 1, by omega⟩
    · have hne : 1 ≠ b + 2 :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) (hb.trans (Nat.le_add_right b 2)))
      change ({b + 2} : Multiset ℕ).count 1 < 2
      rw [Multiset.count_singleton, ite_eq_right hne]
      decide

/-- For every integer $b \ge 2$, the $2$-regular partition count strictly increases under shifting
by $2$: $p_2(b) < p_2(b + 2)$. -/
theorem regularCount_two_lt_add_two {b : ℕ} (hb : 2 ≤ b) :
    regularCount 2 b < regularCount 2 (b + 2) := by
  rw [regularCount_two_eq_card_odds, regularCount_two_eq_card_odds,
    ← Finset.card_image_of_injective (odds b) (insertTwoOnes_injective b)]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact insertTwoOnes_mem_odds hp
  · obtain ⟨w, hw_odds, hw_cnt⟩ := exists_odds_add_two_count_one_lt_two hb
    refine ⟨w, hw_odds, fun hmem ↦ ?_⟩
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hmem
    exact Nat.not_le_of_lt hw_cnt (two_le_count_one_insertTwoOnes p)

/-- For every integer $b \ge 2$, the pair $(2, b)$ belongs to the strict-reverse Bessenrodt--Ono
exception set `regularLtSet 2`. -/
theorem two_pair_mem_regularLtSet_two {b : ℕ} (hb : 2 ≤ b) : (2, b) ∈ regularLtSet 2 := by
  rw [mem_regularLtSet]
  dsimp only
  refine ⟨by decide, hb, ?_⟩
  have h2 : regularCount 2 2 = 1 := by
    rw [regularCount_two (le_refl 2), ite_eq_left rfl]
  rw [h2, one_mul, add_comm 2 b]
  exact regularCount_two_lt_add_two hb

/-- For every $b \in \mathbb{N}$, the pair $(2, b)$ does not belong to the Bessenrodt--Ono equality
exception set `regularEqSet 2`. -/
theorem two_pair_notMem_regularEqSet_two (b : ℕ) : (2, b) ∉ regularEqSet 2 := by
  intro hmem
  have hb : 2 ≤ b := (mem_regularEqSet.mp hmem).2.1
  exact Set.disjoint_left.mp (disjoint_regularEqSet_regularLtSet 2) hmem
    (two_pair_mem_regularLtSet_two hb)

/-! ### 2. Strict Dynamic-Programming Prefix Scanner and Exact Anchor Bounds -/

private def fastRegWeight (k m : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod m k) 0) 0 1

private lemma fastRegWeight_eq (k : ℕ) : fastRegWeight k = regularWeight k := by
  funext m
  rw [fastRegWeight, regularWeight_def]
  cases h : Nat.beq (Nat.mod m k) 0
  · rw [← Bool.not_eq_true, Nat.beq_eq, show Nat.mod m k = m % k from rfl,
      ← Nat.dvd_iff_mod_eq_zero] at h
    exact (ite_eq_right h).symm
  · rw [Nat.beq_eq, show Nat.mod m k = m % k from rfl, ← Nat.dvd_iff_mod_eq_zero] at h
    exact (ite_eq_left h).symm

private lemma regularCount_eq_fastWeighted (k n : ℕ) :
    regularCount k n = Combinatorics.weightedPartitionCount (fastRegWeight k) n := by
  rw [fastRegWeight_eq, regularCount_eq_weightedPartitionCount]

private lemma regularCount_eq_fastWeightedFun (k : ℕ) :
    regularCount k = Combinatorics.weightedPartitionCount (fastRegWeight k) :=
  funext (regularCount_eq_fastWeighted k)

private def withStrictNatList : ℕ → (ℕ → List ℕ) → List ℕ
  | 0, k => k 0
  | m + 1, k => k (Nat.succ m)

private lemma withStrictNatList_eq (x : ℕ) (k : ℕ → List ℕ) : withStrictNatList x k = k x := by
  cases x <;> rfl

private def addStrictNat : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | m + 1, f => f (Nat.succ m)

private lemma addStrictNat_eq (x : ℕ) (f : ℕ → ℕ) : addStrictNat x f = f x := by
  cases x <;> rfl

private def withStrictList {α β : Type*} : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => k (x :: xs)

private lemma withStrictList_eq {α β : Type*} (l : List α) (k : List α → β) :
    withStrictList l k = k l := by
  cases l <;> rfl

private def fastRevAux : List ℕ → List ℕ → List ℕ
  | a :: b :: c :: d :: xs, acc => fastRevAux xs (d :: c :: b :: a :: acc)
  | x :: xs, acc => fastRevAux xs (x :: acc)
  | [], acc => acc

private lemma fastRevAux_eq (l : List ℕ) :
    ∀ acc : List ℕ, fastRevAux l acc = l.reverse ++ acc := by
  induction hlen : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    intro acc
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, xs⟩⟩⟩⟩
    · rfl
    · simp [fastRevAux]
    · simp [fastRevAux]
    · simp [fastRevAux]
    · subst hlen
      rw [fastRevAux, ih xs.length (by simp; omega) xs rfl]
      simp [List.append_assoc]

private def specDivSumDown (α : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | d + 1, acc =>
    let term := cond (Nat.beq (m % (d + 1)) 0) ((d + 1) * α (d + 1)) 0
    specDivSumDown α m d (acc + term)

private lemma specDivSumDown_eq (α : ℕ → ℕ) (m : ℕ) :
    ∀ (k acc : ℕ),
      specDivSumDown α m k acc =
        acc + ∑ d ∈ (Finset.Icc 1 k).filter (· ∣ m), d * α d
  | 0, acc => by simp [specDivSumDown]
  | k + 1, acc => by
    rw [specDivSumDown, specDivSumDown_eq α m k]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.filter_insert]
    cases hb : Nat.beq (m % (k + 1)) 0
    · rw [← Bool.not_eq_true, Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero] at hb
      rw [ite_eq_right hb]
      simp [cond]
    · rw [Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero] at hb
      rw [ite_eq_left hb, Finset.sum_insert (fun hmem ↦ hnot (Finset.mem_filter.mp hmem).1)]
      simp only [cond]
      omega

private def fastDivSumLoop (α : ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℕ
  | d + 4, acc =>
    let t₄ := cond (Nat.beq (Nat.mod m (Nat.add d 4)) 0) (Nat.mul (Nat.add d 4) (α (Nat.add d 4))) 0
    let t₃ := cond (Nat.beq (Nat.mod m (Nat.add d 3)) 0) (Nat.mul (Nat.add d 3) (α (Nat.add d 3))) 0
    let t₂ := cond (Nat.beq (Nat.mod m (Nat.add d 2)) 0) (Nat.mul (Nat.add d 2) (α (Nat.add d 2))) 0
    let t₁ := cond (Nat.beq (Nat.mod m (Nat.add d 1)) 0) (Nat.mul (Nat.add d 1) (α (Nat.add d 1))) 0
    addStrictNat (Nat.add (Nat.add (Nat.add (Nat.add acc t₄) t₃) t₂) t₁)
      (fastDivSumLoop α m d)
  | d + 1, acc =>
    let t₁ := cond (Nat.beq (Nat.mod m (Nat.add d 1)) 0) (Nat.mul (Nat.add d 1) (α (Nat.add d 1))) 0
    addStrictNat (Nat.add acc t₁) (fastDivSumLoop α m d)
  | 0, acc => acc

private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private lemma fastDivSumLoop_eq_spec (α : ℕ → ℕ) (m k : ℕ) :
    ∀ acc : ℕ, fastDivSumLoop α m k acc = specDivSumDown α m k acc := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro acc
    rcases n with _ | _ | _ | _ | d
    · rfl
    · simp [fastDivSumLoop, specDivSumDown, addStrictNat_eq, nat_mod_eq]
    · simp [fastDivSumLoop, specDivSumDown, addStrictNat_eq, nat_mod_eq]
    · simp [fastDivSumLoop, specDivSumDown, addStrictNat_eq, nat_mod_eq]
    · simpa [fastDivSumLoop, specDivSumDown, addStrictNat_eq, nat_mod_eq, add_assoc] using
        ih d (by omega) _

private def fastDivSum (α : ℕ → ℕ) (m : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | 1 => α 1
  | k + 2 =>
    fastDivSumLoop α (Nat.add k 2) (Nat.div (Nat.add k 2) 2)
      (Nat.mul (Nat.add k 2) (α (Nat.add k 2)))

private lemma fastDivSum_eq (α : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    fastDivSum α m = Combinatorics.weightedDivisorSum α m := by
  rcases m with _ | _ | k
  · omega
  · rw [fastDivSum, Combinatorics.weightedDivisorSum_def]
    simp
  · set n := k + 2
    rw [fastDivSum, fastDivSumLoop_eq_spec, specDivSumDown_eq,
      Combinatorics.weightedDivisorSum_def]
    have hmem_self : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
    have hsplit : n.divisors = insert n ((Finset.Icc 1 (n / 2)).filter (· ∣ n)) := by
      ext d
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨hdn, _⟩
        rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hdn) with rfl | hlt
        · exact Or.inl rfl
        · right
          obtain ⟨q, hq⟩ := hdn
          have hq2 : 2 ≤ q := by
            rcases q with _ | _ | q'
            · simp at hq
            · simp at hq; omega
            · omega
          have hd2 : d * 2 ≤ n := by
            calc d * 2 ≤ d * q := Nat.mul_le_mul_left d hq2
              _ = n := hq.symm
          exact ⟨⟨Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (by omega), by omega⟩, ⟨q, hq⟩⟩
      · rintro (rfl | ⟨_, hdn⟩)
        · exact ⟨dvd_refl n, by omega⟩
        · exact ⟨hdn, by omega⟩
    have hnot : n ∉ (Finset.Icc 1 (n / 2)).filter (· ∣ n) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot]
    rfl

private def specDivisorRevList (α : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => Combinatorics.weightedDivisorSum α (k + 1) :: specDivisorRevList α k

private lemma specDivisorRevList_reverse (α : ℕ → ℕ) :
    ∀ n : ℕ, (specDivisorRevList α n).reverse =
      (List.range' 1 n).map (Combinatorics.weightedDivisorSum α)
  | 0 => rfl
  | k + 1 => by
    rw [specDivisorRevList, List.reverse_cons, specDivisorRevList_reverse α k,
      List.range'_concat, one_mul, List.map_append, List.map_singleton, Nat.add_comm 1 k]

private def fastDivisorRevChunk (α : ℕ → ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | r + 1, k, acc =>
    withStrictNatList (fastDivSum α (k + 1)) fun g ↦
      fastDivisorRevChunk α r (k + 1) (g :: acc)

private lemma fastDivisorRevChunk_spec (α : ℕ → ℕ) :
    ∀ (r k : ℕ),
      fastDivisorRevChunk α r k (specDivisorRevList α k) = specDivisorRevList α (k + r)
  | 0, _ => rfl
  | r + 1, k => by
    rw [fastDivisorRevChunk, withStrictNatList_eq, fastDivSum_eq α (Nat.succ_pos k)]
    have hstep : Combinatorics.weightedDivisorSum α (k + 1) :: specDivisorRevList α k =
        specDivisorRevList α (k + 1) := rfl
    rw [hstep, fastDivisorRevChunk_spec α r (k + 1), add_right_comm, add_assoc]

private def fastDivisorList (α : ℕ → ℕ) (n : ℕ) : List ℕ :=
  let r₁ := n / 5
  let r₂ := (n - r₁) / 4
  let r₃ := (n - r₁ - r₂) / 3
  let r₄ := (n - r₁ - r₂ - r₃) / 2
  let r₅ := n - r₁ - r₂ - r₃ - r₄
  withStrictList (fastDivisorRevChunk α r₁ 0 []) fun l₁ ↦
    withStrictList (fastDivisorRevChunk α r₂ r₁ l₁) fun l₂ ↦
      withStrictList (fastDivisorRevChunk α r₃ (r₁ + r₂) l₂) fun l₃ ↦
        withStrictList (fastDivisorRevChunk α r₄ (r₁ + r₂ + r₃) l₃) fun l₄ ↦
          fastRevAux (fastDivisorRevChunk α r₅ (r₁ + r₂ + r₃ + r₄) l₄) []

private lemma fastDivisorList_spec (α : ℕ → ℕ) (n : ℕ) :
    (fastDivisorList α n).length = n ∧
      ∀ i < n, (fastDivisorList α n).getD i 0 =
        Combinatorics.weightedDivisorSum α (1 + i) := by
  have heq : fastDivisorList α n = (List.range' 1 n).map (Combinatorics.weightedDivisorSum α) := by
    simp only [fastDivisorList, withStrictList_eq, fastRevAux_eq, List.append_nil]
    set r₁ := n / 5
    set r₂ := (n - r₁) / 4
    set r₃ := (n - r₁ - r₂) / 3
    set r₄ := (n - r₁ - r₂ - r₃) / 2
    set r₅ := n - r₁ - r₂ - r₃ - r₄
    have hinit : ([] : List ℕ) = specDivisorRevList α 0 := rfl
    rw [hinit, fastDivisorRevChunk_spec, zero_add, fastDivisorRevChunk_spec,
      fastDivisorRevChunk_spec, fastDivisorRevChunk_spec, fastDivisorRevChunk_spec,
      show r₁ + r₂ + r₃ + r₄ + r₅ = n by omega, specDivisorRevList_reverse]
  rw [heq]
  refine ⟨by simp, fun i hi ↦ ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
    List.getElem_map, List.getElem_range', one_mul]

private def specDot : List ℕ → List ℕ → ℕ → ℕ
  | g :: gs, v :: vs, acc => specDot gs vs (acc + g * v)
  | _, _, acc => acc

private def fastDot : List ℕ → List ℕ → ℕ → ℕ
  | g₁ :: g₂ :: g₃ :: g₄ :: gs, v₁ :: v₂ :: v₃ :: v₄ :: vs, acc =>
    addStrictNat
      (Nat.add (Nat.add (Nat.add (Nat.add acc (Nat.mul g₁ v₁)) (Nat.mul g₂ v₂))
        (Nat.mul g₃ v₃)) (Nat.mul g₄ v₄))
      (fastDot gs vs)
  | g :: gs, v :: vs, acc =>
    addStrictNat (Nat.add acc (Nat.mul g v)) (fastDot gs vs)
  | _, _, acc => acc

private lemma fastDot_eq_spec (gs : List ℕ) :
    ∀ (vs : List ℕ) (acc : ℕ), fastDot gs vs acc = specDot gs vs acc := by
  induction hlen : gs.length using Nat.strongRecOn generalizing gs with
  | ind n ih =>
    intro vs acc
    rcases gs with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, _ | ⟨g₄, gs'⟩⟩⟩⟩
    · cases vs <;> rfl
    · cases vs with
      | nil => rfl
      | cons v₁ vs' => simp [fastDot, specDot, addStrictNat_eq]
    · cases vs with
      | nil => rfl
      | cons v₁ vs' =>
        subst hlen
        simpa [fastDot, specDot, addStrictNat_eq] using ih 1 (by simp) [g₂] rfl vs' (acc + g₁ * v₁)
    · cases vs with
      | nil => rfl
      | cons v₁ vs' =>
        subst hlen
        simpa [fastDot, specDot, addStrictNat_eq] using
          ih 2 (by simp) [g₂, g₃] rfl vs' (acc + g₁ * v₁)
    · subst hlen
      rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | ⟨v₄, vs'⟩⟩⟩⟩
      · rfl
      · simp [fastDot, specDot, addStrictNat_eq]
      · simp [fastDot, specDot, addStrictNat_eq]
      · simp [fastDot, specDot, addStrictNat_eq]
      · simpa [fastDot, specDot, addStrictNat_eq] using
          ih gs'.length (by simp; omega) gs' rfl vs'
            (acc + g₁ * v₁ + g₂ * v₂ + g₃ * v₃ + g₄ * v₄)

private lemma specDot_eq :
    ∀ (gs vs : List ℕ) (acc : ℕ), vs.length ≤ gs.length →
      specDot gs vs acc =
        acc + ∑ i ∈ Finset.range vs.length, gs.getD i 0 * vs.getD i 0
  | _, [], acc, _ => by simp [specDot]
  | [], _ :: _, _, hlen => by simp at hlen
  | g :: gs, v :: vs, acc, hlen => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
    rw [specDot, specDot_eq gs vs (acc + g * v) hlen,
      List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega

private def fastWeightedRevListLoop (gs : List ℕ) (step : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | r + 1, acc =>
    withStrictNatList (Nat.div (fastDot gs acc 0) step) fun head ↦
      fastWeightedRevListLoop gs (Nat.add step 1) r (head :: acc)

private def fastWeightedRevList (α : ℕ → ℕ) (n : ℕ) : List ℕ :=
  let n₁ := n / 5
  let n₂ := (n - n₁) / 4
  let n₃ := (n - n₁ - n₂) / 3
  let n₄ := (n - n₁ - n₂ - n₃) / 2
  let n₅ := n - n₁ - n₂ - n₃ - n₄
  withStrictList (fastDivisorList α n) fun gs ↦
    withStrictList (fastWeightedRevListLoop gs 1 n₁ [1]) fun mid₁ ↦
      withStrictList (fastWeightedRevListLoop gs (n₁ + 1) n₂ mid₁) fun mid₂ ↦
        withStrictList (fastWeightedRevListLoop gs (n₁ + n₂ + 1) n₃ mid₂) fun mid₃ ↦
          withStrictList (fastWeightedRevListLoop gs (n₁ + n₂ + n₃ + 1) n₄ mid₃) fun mid₄ ↦
            fastWeightedRevListLoop gs (n₁ + n₂ + n₃ + n₄ + 1) n₅ mid₄

private def specWeightedRevList (gs : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let prev := specWeightedRevList gs k
    (fastDot gs prev 0 / (k + 1)) :: prev

private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private lemma fastWeightedRevListLoop_spec (gs : List ℕ) :
    ∀ (r k : ℕ),
      fastWeightedRevListLoop gs (k + 1) r (specWeightedRevList gs k) =
        specWeightedRevList gs (k + r)
  | 0, _ => rfl
  | r + 1, k => by
    rw [fastWeightedRevListLoop, withStrictNatList_eq]
    simp only [nat_div_eq, Nat.add_eq]
    have hstep : ((fastDot gs (specWeightedRevList gs k) 0 / (k + 1)) ::
        specWeightedRevList gs k) = specWeightedRevList gs (k + 1) := rfl
    rw [hstep, fastWeightedRevListLoop_spec gs r (k + 1), add_right_comm, add_assoc]

private lemma fastWeightedRevList_eq_spec (α : ℕ → ℕ) (n : ℕ) :
    fastWeightedRevList α n = specWeightedRevList (fastDivisorList α n) n := by
  simp only [fastWeightedRevList, withStrictList_eq]
  set gs := fastDivisorList α n
  set n₁ := n / 5
  set n₂ := (n - n₁) / 4
  set n₃ := (n - n₁ - n₂) / 3
  set n₄ := (n - n₁ - n₂ - n₃) / 2
  set n₅ := n - n₁ - n₂ - n₃ - n₄
  have h1 := fastWeightedRevListLoop_spec gs n₁ 0
  simp only [zero_add] at h1
  have hinit : specWeightedRevList gs 0 = [1] := rfl
  rw [← hinit, h1, fastWeightedRevListLoop_spec gs n₂ n₁,
    fastWeightedRevListLoop_spec gs n₃ (n₁ + n₂),
    fastWeightedRevListLoop_spec gs n₄ (n₁ + n₂ + n₃),
    fastWeightedRevListLoop_spec gs n₅ (n₁ + n₂ + n₃ + n₄)]
  congr 1
  omega

private lemma specWeightedRevList_spec (α : ℕ → ℕ) (n : ℕ) :
    ∀ m ≤ n,
      (specWeightedRevList (fastDivisorList α n) m).length = m + 1 ∧
        ∀ i ≤ m, (specWeightedRevList (fastDivisorList α n) m).getD i 0 =
          Combinatorics.weightedPartitionCount α (m - i)
  | 0, _ => by
    refine ⟨rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simp [specWeightedRevList]
  | k + 1, hk => by
    obtain ⟨hlen_gs, hget_gs⟩ := fastDivisorList_spec α n
    obtain ⟨hlen, hget⟩ := specWeightedRevList_spec α n k (Nat.le_of_succ_le hk)
    set gs := fastDivisorList α n
    set prev := specWeightedRevList gs k
    have hdot : fastDot gs prev 0 =
        (k + 1) * Combinatorics.weightedPartitionCount α (k + 1) := by
      rw [fastDot_eq_spec, specDot_eq gs prev 0 (by omega), zero_add, hlen,
        Combinatorics.mul_weightedPartitionCount_eq_sum_Icc α (k + 1)]
      refine Finset.sum_bij (fun i _ ↦ 1 + i)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun i hi ↦ by
          rw [Finset.mem_range] at hi
          rw [hget_gs i (by omega), hget i (by omega)]
          congr 2
          omega)
    refine ⟨by simp [specWeightedRevList, prev, hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      simp only [specWeightedRevList, List.getD_cons_zero, Nat.sub_zero]
      rw [hdot, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
    | succ j =>
      simp only [specWeightedRevList, List.getD_cons_succ, Nat.succ_sub_succ]
      exact hget j (Nat.le_of_succ_le_succ hi)

private lemma fastWeightedRevList_spec (α : ℕ → ℕ) (n : ℕ) :
    (fastWeightedRevList α n).length = n + 1 ∧
      ∀ i ≤ n, (fastWeightedRevList α n).getD i 0 =
        Combinatorics.weightedPartitionCount α (n - i) := by
  rw [fastWeightedRevList_eq_spec]
  exact specWeightedRevList_spec α n n le_rfl

private def fastWeightedList (α : ℕ → ℕ) (M : ℕ) : List ℕ :=
  fastRevAux (fastWeightedRevList α M) []

private lemma fastWeightedList_eq_reverse (α : ℕ → ℕ) (M : ℕ) :
    fastWeightedList α M = (fastWeightedRevList α M).reverse := by
  rw [fastWeightedList, fastRevAux_eq, List.append_nil]

private lemma fastWeightedList_spec (α : ℕ → ℕ) (M : ℕ) :
    (fastWeightedList α M).length = M + 1 ∧
      ∀ i ≤ M, (fastWeightedList α M).getD i 0 =
        Combinatorics.weightedPartitionCount α i := by
  rw [fastWeightedList_eq_reverse]
  obtain ⟨hlen, hget⟩ := fastWeightedRevList_spec α M
  refine ⟨by rw [List.length_reverse, hlen], fun i hi ↦ ?_⟩
  have hrev_len : i < (fastWeightedRevList α M).reverse.length := by
    rw [List.length_reverse, hlen]; omega
  have hidx : (fastWeightedRevList α M).length - 1 - i = M - i := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrev_len,
    Option.getD_some, List.getElem_reverse]
  have hget' := hget (M - i) (Nat.sub_le M i)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    Nat.sub_sub_self hi] at hget'
  simpa only [hidx] using hget'

/-! ### 3. Lockstep Pair Scanner, Bundled Prefix Certificates, and Anchor Bounds -/

private def fastDrop : ℕ → List ℕ → List ℕ
  | k + 4, _ :: _ :: _ :: _ :: xs => fastDrop k xs
  | k + 1, _ :: xs => fastDrop k xs
  | _, xs => xs

private lemma fastDrop_eq (k : ℕ) : ∀ l : List ℕ, fastDrop k l = l.drop k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro l
    rcases n with _ | _ | _ | _ | n'
    · rfl
    · cases l <;> rfl
    · rcases l with _ | ⟨_, l₁⟩
      · rfl
      · exact ih 1 (by decide) l₁
    · rcases l with _ | ⟨_, l₁⟩
      · rfl
      · exact ih 2 (by decide) l₁
    · rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, xs⟩⟩⟩⟩
      · rfl
      · simp [fastDrop]
      · simp [fastDrop]
      · simp [fastDrop]
      · exact ih n' (by omega) xs

private lemma getD_drop (l : List ℕ) (k j : ℕ) :
    (l.drop k).getD j 0 = l.getD (k + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private def fastGetD (v : List ℕ) (i : ℕ) : ℕ :=
  (fastDrop i v).headD 0

private lemma fastGetD_eq (v : List ℕ) (i : ℕ) : fastGetD v i = v.getD i 0 := by
  rw [fastGetD, fastDrop_eq]
  induction v generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

private def fastMax (x y : ℕ) : ℕ :=
  cond (Nat.ble x y) y x

private lemma fastMax_eq (x y : ℕ) : fastMax x y = max x y := by
  rw [fastMax]
  cases h : Nat.ble x y
  · rw [← Bool.not_eq_true, Nat.ble_eq, not_le] at h
    exact (max_eq_left h.le).symm
  · exact (max_eq_right (Nat.ble_eq.mp h)).symm

private def specPairLtInner (pa : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | cnt + 1, pb :: vb, ps :: vs =>
    Nat.ble (Nat.add ps 1) (Nat.mul pa pb) && specPairLtInner pa cnt vb vs
  | _ + 1, _, _ => false

private def checkPairLtInner (pa : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | cnt + 4, pb₁ :: pb₂ :: pb₃ :: pb₄ :: vb, ps₁ :: ps₂ :: ps₃ :: ps₄ :: vs =>
    Nat.ble (Nat.add ps₁ 1) (Nat.mul pa pb₁) &&
      Nat.ble (Nat.add ps₂ 1) (Nat.mul pa pb₂) &&
      Nat.ble (Nat.add ps₃ 1) (Nat.mul pa pb₃) &&
      Nat.ble (Nat.add ps₄ 1) (Nat.mul pa pb₄) &&
      checkPairLtInner pa cnt vb vs
  | cnt + 1, pb :: vb, ps :: vs =>
    Nat.ble (Nat.add ps 1) (Nat.mul pa pb) && checkPairLtInner pa cnt vb vs
  | _ + 1, _, _ => false

private lemma checkPairLtInner_eq_spec (pa : ℕ) :
    ∀ (cnt : ℕ) (vb vs : List ℕ),
      checkPairLtInner pa cnt vb vs = specPairLtInner pa cnt vb vs := by
  intro cnt
  induction cnt using Nat.strongRecOn with
  | ind n ih =>
    intro vb vs
    rcases n with _ | _ | _ | _ | n'
    · rfl
    · cases vb <;> cases vs <;> simp [checkPairLtInner, specPairLtInner]
    · cases vb with
      | nil => rfl
      | cons b₁ vb₁ =>
        cases vs with
        | nil => rfl
        | cons s₁ vs₁ => simp [checkPairLtInner, specPairLtInner, ih 1 (by decide)]
    · cases vb with
      | nil => rfl
      | cons b₁ vb₁ =>
        cases vs with
        | nil => rfl
        | cons s₁ vs₁ => simp [checkPairLtInner, specPairLtInner, ih 2 (by decide)]
    · rcases vb with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, vb₄⟩⟩⟩⟩ <;>
        rcases vs with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, _ | ⟨s₄, vs₄⟩⟩⟩⟩ <;>
        simp [checkPairLtInner, specPairLtInner,
          ih (n' + 3) (by omega), ih n' (by omega), Bool.and_assoc]

private lemma specPairLtInner_eq_true_iff (pa : ℕ) :
    ∀ (cnt : ℕ) (vb vs : List ℕ),
      cnt ≤ vb.length → cnt ≤ vs.length →
      (specPairLtInner pa cnt vb vs = true ↔
        ∀ j < cnt, vs.getD j 0 < pa * vb.getD j 0)
  | 0, _, _, _, _ => by simp [specPairLtInner]
  | cnt + 1, [], _, hvb, _ => by simp at hvb
  | cnt + 1, _ :: _, [], _, hvs => by simp at hvs
  | cnt + 1, pb :: vb, ps :: vs, hvb, hvs => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hvb hvs
    rw [specPairLtInner, Bool.and_eq_true, Nat.ble_eq, Nat.succ_le_iff,
      specPairLtInner_eq_true_iff pa cnt vb vs hvb hvs]
    constructor
    · rintro ⟨h0, hrest⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j' => simpa using hrest j' (Nat.lt_of_succ_lt_succ hj)
    · intro hall
      exact ⟨by simpa using hall 0 (Nat.succ_pos cnt),
        fun j' hj' ↦ by simpa using hall (j' + 1) (Nat.succ_lt_succ hj')⟩

private def checkPairLtOuter (vHigh : List ℕ) (bLo bHi : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | r + 1, a, pa :: va' =>
    let bStart := fastMax a (Nat.sub bLo a)
    let cnt := Nat.sub (Nat.add bHi 1) (Nat.add a bStart)
    checkPairLtInner pa cnt (fastDrop (Nat.sub bStart a) (pa :: va'))
      (fastDrop (Nat.add a bStart) vHigh) &&
      checkPairLtOuter vHigh bLo bHi r (Nat.add a 1) va'
  | _ + 1, _, [] => false

private lemma checkPairLtOuter_sound (vLow vHigh : List ℕ) (bLo bHi : ℕ)
    (hlenLow : bHi + 1 ≤ vLow.length) (hlenHigh : bHi + 1 ≤ vHigh.length) :
    ∀ (r a₀ : ℕ), a₀ + r ≤ bHi + 1 →
      checkPairLtOuter vHigh bLo bHi r a₀ (vLow.drop a₀) = true →
      ∀ a b : ℕ, a₀ ≤ a → a < a₀ + r → a ≤ b → bLo ≤ a + b → a + b ≤ bHi →
        vHigh.getD (a + b) 0 < vLow.getD a 0 * vLow.getD b 0
  | 0, _, _, _, _, _, ha1, ha2, _, _, _ => absurd ha2 (Nat.not_lt_of_ge ha1)
  | r + 1, a₀, hr_le, hchk, a, b, ha_ge, ha_lt, hab, hlo, hhi => by
    have ha₀_lt : a₀ < vLow.length := by omega
    have hdrop : vLow.drop a₀ = vLow[a₀] :: vLow.drop (a₀ + 1) :=
      List.drop_eq_getElem_cons ha₀_lt
    rw [hdrop, checkPairLtOuter, Bool.and_eq_true, fastMax_eq, fastDrop_eq, fastDrop_eq,
      checkPairLtInner_eq_spec] at hchk
    simp only [Nat.add_eq, Nat.sub_eq] at hchk
    obtain ⟨hinner, houter⟩ := hchk
    rcases eq_or_lt_of_le ha_ge with ha_eq | ha_gt
    · subst ha_eq
      set bStart := max a₀ (bLo - a₀)
      set cnt := bHi + 1 - (a₀ + bStart)
      have ha_le_bStart : a₀ ≤ bStart := le_max_left a₀ (bLo - a₀)
      have hdrop_b : (vLow[a₀] :: vLow.drop (a₀ + 1)).drop (bStart - a₀) = vLow.drop bStart := by
        rw [← hdrop, List.drop_drop, Nat.add_sub_cancel' ha_le_bStart]
      rw [hdrop_b] at hinner
      have hvb_len : cnt ≤ (vLow.drop bStart).length := by simp [cnt]; omega
      have hvs_len : cnt ≤ (vHigh.drop (a₀ + bStart)).length := by simp [cnt]; omega
      have hall := (specPairLtInner_eq_true_iff vLow[a₀] cnt _ _ hvb_len hvs_len).mp hinner
      have hb_ge : bStart ≤ b := max_le hab (by omega)
      have hj_lt : b - bStart < cnt := by simp [cnt]; omega
      have hstep := hall (b - bStart) hj_lt
      rw [getD_drop, getD_drop, Nat.add_sub_cancel' hb_ge,
        show a₀ + bStart + (b - bStart) = a₀ + b by omega] at hstep
      have hpa : vLow[a₀] = vLow.getD a₀ 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha₀_lt, Option.getD_some]
      rwa [← hpa]
    · exact checkPairLtOuter_sound vLow vHigh bLo bHi hlenLow hlenHigh r (a₀ + 1)
        (by omega) houter a b ha_gt (by omega) hab hlo hhi

private def checkTwoListsOnRange (vLow vHigh : List ℕ) (A bLo bHi : ℕ) : Bool :=
  let total := bHi / 2 + 1 - A
  let r₁ := total / 2
  let r₂ := total - r₁
  checkPairLtOuter vHigh bLo bHi r₁ A (fastDrop A vLow) &&
    checkPairLtOuter vHigh bLo bHi r₂ (A + r₁) (fastDrop (A + r₁) vLow)

private lemma checkTwoListsOnRange_sound {αLow αHigh : ℕ → ℕ} {MLow MHigh A bLo bHi a b : ℕ}
    (hLow : bHi ≤ MLow) (hHigh : bHi ≤ MHigh)
    (hchk : checkTwoListsOnRange (fastWeightedList αLow MLow) (fastWeightedList αHigh MHigh)
      A bLo bHi = true)
    (ha : A ≤ a) (hab : a ≤ b) (hlo : bLo ≤ a + b) (hhi : a + b ≤ bHi) :
    Combinatorics.weightedPartitionCount αHigh (a + b) <
      Combinatorics.weightedPartitionCount αLow a *
        Combinatorics.weightedPartitionCount αLow b := by
  simp only [checkTwoListsOnRange, Bool.and_eq_true, fastDrop_eq] at hchk
  obtain ⟨hchk₁, hchk₂⟩ := hchk
  obtain ⟨hlenLow, hgetLow⟩ := fastWeightedList_spec αLow MLow
  obtain ⟨hlenHigh, hgetHigh⟩ := fastWeightedList_spec αHigh MHigh
  set total := bHi / 2 + 1 - A
  set r₁ := total / 2
  set r₂ := total - r₁
  have hlt : (fastWeightedList αHigh MHigh).getD (a + b) 0 <
      (fastWeightedList αLow MLow).getD a 0 * (fastWeightedList αLow MLow).getD b 0 := by
    by_cases ha_mid : a < A + r₁
    · exact checkPairLtOuter_sound (fastWeightedList αLow MLow) (fastWeightedList αHigh MHigh)
        bLo bHi (by omega) (by omega) r₁ A (by omega) hchk₁ a b ha ha_mid hab hlo hhi
    · exact checkPairLtOuter_sound (fastWeightedList αLow MLow) (fastWeightedList αHigh MHigh)
        bLo bHi (by omega) (by omega) r₂ (A + r₁) (by omega) hchk₂ a b
        (Nat.le_of_not_lt ha_mid) (by omega) hab hlo hhi
  rwa [hgetHigh (a + b) (hhi.trans hHigh), hgetLow a (by omega), hgetLow b (by omega)] at hlt

private lemma checkTwoListsOnRange_sound_symm {αLow αHigh : ℕ → ℕ} {MLow MHigh A bLo bHi a b : ℕ}
    (hLow : bHi ≤ MLow) (hHigh : bHi ≤ MHigh)
    (hchk : checkTwoListsOnRange (fastWeightedList αLow MLow) (fastWeightedList αHigh MHigh)
      A bLo bHi = true)
    (ha : A ≤ a) (hb : A ≤ b) (hlo : bLo ≤ a + b) (hhi : a + b ≤ bHi) :
    Combinatorics.weightedPartitionCount αHigh (a + b) <
      Combinatorics.weightedPartitionCount αLow a *
        Combinatorics.weightedPartitionCount αLow b := by
  rcases le_total a b with hab | hba
  · exact checkTwoListsOnRange_sound hLow hHigh hchk ha hab hlo hhi
  · rw [add_comm a b, mul_comm]
    exact checkTwoListsOnRange_sound hLow hHigh hchk hb hba
      (add_comm a b ▸ hlo) (add_comm a b ▸ hhi)

private def checkBOLtOnRange (α : ℕ → ℕ) (A bLo bHi : ℕ) : Bool :=
  withStrictList (fastWeightedList α bHi) fun v ↦
    checkTwoListsOnRange v v A bLo bHi

private lemma checkBOLtOnRange_sound_symm {α : ℕ → ℕ} {A bLo bHi a b : ℕ}
    (hchk : checkBOLtOnRange α A bLo bHi = true)
    (ha : A ≤ a) (hb : A ≤ b) (hlo : bLo ≤ a + b) (hhi : a + b ≤ bHi) :
    SatisfiesBessenrodtOno (Combinatorics.weightedPartitionCount α) a b := by
  rw [satisfiesBessenrodtOno_iff]
  rw [checkBOLtOnRange, withStrictList_eq] at hchk
  exact checkTwoListsOnRange_sound_symm le_rfl le_rfl hchk ha hb hlo hhi

private def checkQuadLt (C : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | cnt + 1, a, pPrev :: vs =>
    Nat.ble (Nat.add (Nat.mul C (Nat.mul a a)) 1) pPrev &&
      checkQuadLt C cnt (Nat.add a 1) vs
  | _ + 1, _, [] => false

private lemma checkQuadLt_eq_true_iff (C : ℕ) :
    ∀ (cnt a₀ : ℕ) (vs : List ℕ),
      cnt ≤ vs.length →
      (checkQuadLt C cnt a₀ vs = true ↔
        ∀ j < cnt, C * (a₀ + j) ^ 2 < vs.getD j 0)
  | 0, _, _, _ => by simp [checkQuadLt]
  | _ + 1, _, [], hlen => by simp at hlen
  | cnt + 1, a₀, pPrev :: vs, hlen => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
    rw [checkQuadLt, Bool.and_eq_true, Nat.ble_eq, Nat.succ_le_iff,
      checkQuadLt_eq_true_iff C cnt (a₀ + 1) vs hlen]
    simp only [Nat.mul_eq, ← sq]
    constructor
    · rintro ⟨h0, hrest⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j' =>
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hrest j' (Nat.lt_of_succ_lt_succ hj)
    · intro hall
      refine ⟨by simpa using hall 0 (Nat.succ_pos cnt), fun j' hj' ↦ ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hall (j' + 1) (Nat.succ_lt_succ hj')

private lemma checkQuadLt_sound {α : ℕ → ℕ} {M C a₀ aHi a : ℕ}
    (ha₀ : 1 ≤ a₀) (hHi : aHi ≤ M + 1)
    (hchk : checkQuadLt C (aHi + 1 - a₀) a₀
      (fastDrop (a₀ - 1) (fastWeightedList α M)) = true)
    (ha1 : a₀ ≤ a) (ha2 : a ≤ aHi) :
    C * a ^ 2 < Combinatorics.weightedPartitionCount α (a - 1) := by
  rw [fastDrop_eq] at hchk
  obtain ⟨hlen, hget⟩ := fastWeightedList_spec α M
  have hcnt : aHi + 1 - a₀ ≤ ((fastWeightedList α M).drop (a₀ - 1)).length := by
    rw [List.length_drop, hlen]; omega
  have hall := (checkQuadLt_eq_true_iff C (aHi + 1 - a₀) a₀ _ hcnt).mp hchk
  have hstep := hall (a - a₀) (by omega)
  rw [getD_drop, show a₀ + (a - a₀) = a by omega,
    show a₀ - 1 + (a - a₀) = a - 1 by omega,
    hget (a - 1) (by omega)] at hstep
  exact hstep

/- Bundled single-DP certificate for `k = 2` up to `270`, simultaneously verifying `p_2(21) = 76`,
`p_2(215) = 1186949056`, `5840 * 2000^2 < p_2(270)`, interval quadratic bounds on `[107, 193]` and
`[194, 216]`, and Bessenrodt--Ono positivity on `3 ≤ a ≤ b`, `22 ≤ a + b ≤ 212`. -/
private def certTwo270 : Bool :=
  withStrictList (fastWeightedList (fastRegWeight 2) 270) fun v ↦
    Nat.beq (fastGetD v 21) 76 &&
      Nat.beq (fastGetD v 215) 1186949056 &&
      Nat.ble (5840 * 2000 ^ 2 + 1) (fastGetD v 270) &&
      checkQuadLt 60 (193 + 1 - 107) 107 (fastDrop (107 - 1) v) &&
      checkQuadLt 4620 (216 + 1 - 194) 194 (fastDrop (194 - 1) v) &&
      checkTwoListsOnRange v v 3 22 212

private lemma certTwo270_true : certTwo270 = true := by decide

/- Bundled single-DP certificate for `k = 3` up to `150`, simultaneously verifying `p_3(16) = 89`,
`5840 * 271^2 < p_3(150)`, interval quadratic bounds on `[73, 130]` and `[131, 151]`, and
Bessenrodt--Ono positivity on `2 ≤ a ≤ b`, `17 ≤ a + b ≤ 144`. -/
private def certThree150 : Bool :=
  withStrictList (fastWeightedList (fastRegWeight 3) 150) fun v ↦
    Nat.beq (fastGetD v 16) 89 &&
      Nat.ble (5840 * 271 ^ 2 + 1) (fastGetD v 150) &&
      checkQuadLt 40 (130 + 1 - 73) 73 (fastDrop (73 - 1) v) &&
      checkQuadLt 5840 (151 + 1 - 131) 131 (fastDrop (131 - 1) v) &&
      checkTwoListsOnRange v v 2 17 144

private lemma certThree150_true : certThree150 = true := by decide

/- Bundled single-DP certificate for `k = 4` up to `114`, simultaneously verifying
`480 * 216^2 < p_4(107)`, the interval quadratic bound on `[58, 107]`, and Bessenrodt--Ono
positivity on `2 ≤ a ≤ b`, `10 ≤ a + b ≤ 114`. -/
private def certFour114 : Bool :=
  withStrictList (fastWeightedList (fastRegWeight 4) 114) fun v ↦
    Nat.ble (480 * 216 ^ 2 + 1) (fastGetD v 107) &&
      checkQuadLt 40 (107 + 1 - 58) 58 (fastDrop (58 - 1) v) &&
      checkTwoListsOnRange v v 2 10 114

private lemma certFour114_true : certFour114 = true := by decide

/- Bundled sandwich certificate for `k = 11` and ordinary partitions up to `114`, simultaneously
verifying `p(8) = 22` and `p(a + b) < p_{11}(a) * p_{11}(b)` for `2 ≤ a ≤ b`,
`10 ≤ a + b ≤ 114`. -/
private def certSandwich114 : Bool :=
  withStrictList (fastWeightedList (fastRegWeight 11) 114) fun vLow ↦
    withStrictList (fastWeightedList (fun _ ↦ 1) 114) fun vHigh ↦
      Nat.beq (fastGetD vHigh 8) 22 &&
        checkTwoListsOnRange vLow vHigh 2 10 114

private lemma certSandwich114_true : certSandwich114 = true := by decide

private lemma checkBOLtOnRange_five_to_ten {k : ℕ} (hk5 : 5 ≤ k) (hk10 : k ≤ 10) :
    checkBOLtOnRange (fastRegWeight k) 2 10 114 = true := by
  interval_cases k <;> decide

/-- At $n = 8$, the ordinary partition count equals $p(8) = 22$. -/
theorem partitionCount_eight : partitionCount 8 = 22 := by
  have h := certSandwich114_true
  simp only [certSandwich114, withStrictList_eq, Bool.and_eq_true, Nat.beq_eq, fastGetD_eq] at h
  rw [partitionCount_eq_weightedPartitionCount,
    ← (fastWeightedList_spec (fun _ ↦ 1) 114).2 8 (by decide)]
  exact h.1

/-- At $n = 16$, the $3$-regular partition count equals $p_3(16) = 89$. -/
theorem regularCount_three_16 : regularCount 3 16 = 89 := by
  have h := certThree150_true
  simp only [certThree150, withStrictList_eq, Bool.and_eq_true, and_assoc, Nat.beq_eq,
    fastGetD_eq] at h
  rw [regularCount_eq_fastWeighted,
    ← (fastWeightedList_spec (fastRegWeight 3) 150).2 16 (by decide)]
  exact h.1

/-- At $n = 21$, the $2$-regular partition count equals $p_2(21) = 76$. -/
theorem regularCount_two_21 : regularCount 2 21 = 76 := by
  have h := certTwo270_true
  simp only [certTwo270, withStrictList_eq, Bool.and_eq_true, and_assoc, Nat.beq_eq,
    fastGetD_eq] at h
  rw [regularCount_eq_fastWeighted,
    ← (fastWeightedList_spec (fastRegWeight 2) 270).2 21 (by decide)]
  exact h.1

private lemma regularCount_two_215 : regularCount 2 215 = 1186949056 := by
  have h := certTwo270_true
  simp only [certTwo270, withStrictList_eq, Bool.and_eq_true, and_assoc, Nat.beq_eq,
    fastGetD_eq] at h
  rw [regularCount_eq_fastWeighted,
    ← (fastWeightedList_spec (fastRegWeight 2) 270).2 215 (by decide)]
  exact h.2.1

private lemma five_eighty_four_ten_mul_2000_sq_lt_regularCount_two_270 :
    5840 * 2000 ^ 2 < regularCount 2 270 := by
  have h := certTwo270_true
  simp only [certTwo270, withStrictList_eq, Bool.and_eq_true, and_assoc, Nat.ble_eq,
    Nat.succ_le_iff, fastGetD_eq] at h
  rw [regularCount_eq_fastWeighted,
    ← (fastWeightedList_spec (fastRegWeight 2) 270).2 270 le_rfl]
  exact h.2.2.1

private lemma five_eighty_four_ten_mul_271_sq_lt_regularCount_three_150 :
    5840 * 271 ^ 2 < regularCount 3 150 := by
  have h := certThree150_true
  simp only [certThree150, withStrictList_eq, Bool.and_eq_true, and_assoc, Nat.ble_eq,
    Nat.succ_le_iff, fastGetD_eq] at h
  rw [regularCount_eq_fastWeighted,
    ← (fastWeightedList_spec (fastRegWeight 3) 150).2 150 le_rfl]
  exact h.2.1

private lemma four_eighty_mul_216_sq_lt_regularCount_four_107 :
    480 * 216 ^ 2 < regularCount 4 107 := by
  have h := certFour114_true
  simp only [certFour114, withStrictList_eq, Bool.and_eq_true, and_assoc, Nat.ble_eq,
    Nat.succ_le_iff, fastGetD_eq] at h
  rw [regularCount_eq_fastWeighted,
    ← (fastWeightedList_spec (fastRegWeight 4) 114).2 107 (by decide)]
  exact h.1

/-- For every modulus $k \ge 4$ and integer $58 \le a \le 107$, the $k$-regular partition count
satisfies the quadratic lower bound $40\,a^2 < p_k(a - 1)$. -/
theorem forty_mul_sq_lt_regularCount_of_ge_four {k a : ℕ}
    (hk : 4 ≤ k) (ha1 : 58 ≤ a) (ha2 : a ≤ 107) :
    40 * a ^ 2 < regularCount k (a - 1) := by
  have h := certFour114_true
  simp only [certFour114, withStrictList_eq, Bool.and_eq_true, and_assoc] at h
  have h4 : 40 * a ^ 2 < regularCount 4 (a - 1) := by
    rw [regularCount_eq_fastWeighted]
    exact checkQuadLt_sound (by decide) (by decide) h.2.1 ha1 ha2
  exact h4.trans_le (regularCount_mono_left (by decide : 1 ≤ 4) hk (a - 1))

/-- For every modulus $k \ge 4$ and integer $108 \le a \le 1470$, the $k$-regular partition count
satisfies the quadratic lower bound $480\,a^2 < p_k(a - 1)$. -/
theorem four_eighty_mul_sq_lt_regularCount_of_ge_four {k a : ℕ}
    (hk : 4 ≤ k) (ha1 : 108 ≤ a) (ha2 : a ≤ 1470) :
    480 * a ^ 2 < regularCount k (a - 1) := by
  by_cases ha216 : a ≤ 216
  · calc 480 * a ^ 2
        ≤ 480 * 216 ^ 2 := Nat.mul_le_mul_left 480 (Nat.pow_le_pow_left ha216 2)
      _ < regularCount 4 107 := four_eighty_mul_216_sq_lt_regularCount_four_107
      _ ≤ regularCount 4 (a - 1) := monotone_regularCount (by decide : 2 ≤ 4) (by omega)
      _ ≤ regularCount k (a - 1) := regularCount_mono_left (by decide : 1 ≤ 4) hk (a - 1)
  · calc 480 * a ^ 2
        ≤ 480 * 1470 ^ 2 := Nat.mul_le_mul_left 480 (Nat.pow_le_pow_left ha2 2)
      _ < regularCount 2 215 := by rw [regularCount_two_215]; decide
      _ ≤ regularCount 2 (a - 1) := monotone_regularCount (by decide : 2 ≤ 2) (by omega)
      _ ≤ regularCount k (a - 1) :=
          regularCount_mono_left (by decide : 1 ≤ 2) (by omega) (a - 1)

/-- For every integer $73 \le a \le 130$, the $3$-regular partition count satisfies the quadratic
lower bound $40\,a^2 < p_3(a - 1)$. -/
theorem forty_mul_sq_lt_regularCount_three {a : ℕ}
    (ha1 : 73 ≤ a) (ha2 : a ≤ 130) :
    40 * a ^ 2 < regularCount 3 (a - 1) := by
  have h := certThree150_true
  simp only [certThree150, withStrictList_eq, Bool.and_eq_true, and_assoc] at h
  rw [regularCount_eq_fastWeighted]
  exact checkQuadLt_sound (by decide) (by decide) h.2.2.1 ha1 ha2

/-- For every integer $131 \le a \le 2000$, the $3$-regular partition count satisfies the quadratic
lower bound $5840\,a^2 < p_3(a - 1)$. -/
theorem five_eighty_four_ten_mul_sq_lt_regularCount_three {a : ℕ}
    (ha1 : 131 ≤ a) (ha2 : a ≤ 2000) :
    5840 * a ^ 2 < regularCount 3 (a - 1) := by
  by_cases ha151 : a ≤ 151
  · have h := certThree150_true
    simp only [certThree150, withStrictList_eq, Bool.and_eq_true, and_assoc] at h
    rw [regularCount_eq_fastWeighted]
    exact checkQuadLt_sound (by decide) (by decide) h.2.2.2.1 ha1 ha151
  · by_cases ha271 : a ≤ 271
    · calc 5840 * a ^ 2
          ≤ 5840 * 271 ^ 2 := Nat.mul_le_mul_left 5840 (Nat.pow_le_pow_left ha271 2)
        _ < regularCount 3 150 := five_eighty_four_ten_mul_271_sq_lt_regularCount_three_150
        _ ≤ regularCount 3 (a - 1) := monotone_regularCount (by decide : 2 ≤ 3) (by omega)
    · calc 5840 * a ^ 2
          ≤ 5840 * 2000 ^ 2 := Nat.mul_le_mul_left 5840 (Nat.pow_le_pow_left ha2 2)
        _ < regularCount 2 270 := five_eighty_four_ten_mul_2000_sq_lt_regularCount_two_270
        _ ≤ regularCount 2 (a - 1) := monotone_regularCount (by decide : 2 ≤ 2) (by omega)
        _ ≤ regularCount 3 (a - 1) :=
            regularCount_mono_left (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (a - 1)

/-- For every integer $107 \le a \le 193$, the $2$-regular partition count satisfies the quadratic
lower bound $60\,a^2 < p_2(a - 1)$. -/
theorem sixty_mul_sq_lt_regularCount_two {a : ℕ}
    (ha1 : 107 ≤ a) (ha2 : a ≤ 193) :
    60 * a ^ 2 < regularCount 2 (a - 1) := by
  have h := certTwo270_true
  simp only [certTwo270, withStrictList_eq, Bool.and_eq_true, and_assoc] at h
  rw [regularCount_eq_fastWeighted]
  exact checkQuadLt_sound (by decide) (by decide) h.2.2.2.1 ha1 ha2

/-- For every integer $194 \le a \le 2000$, the $2$-regular partition count satisfies the quadratic
lower bound $4620\,a^2 < p_2(a - 1)$. -/
theorem four_sixty_two_ten_mul_sq_lt_regularCount_two {a : ℕ}
    (ha1 : 194 ≤ a) (ha2 : a ≤ 2000) :
    4620 * a ^ 2 < regularCount 2 (a - 1) := by
  by_cases ha216 : a ≤ 216
  · have h := certTwo270_true
    simp only [certTwo270, withStrictList_eq, Bool.and_eq_true, and_assoc] at h
    rw [regularCount_eq_fastWeighted]
    exact checkQuadLt_sound (by decide) (by decide) h.2.2.2.2.1 ha1 ha216
  · by_cases ha271 : a ≤ 271
    · calc 4620 * a ^ 2
          ≤ 4620 * 271 ^ 2 := Nat.mul_le_mul_left 4620 (Nat.pow_le_pow_left ha271 2)
        _ < regularCount 2 215 := by rw [regularCount_two_215]; decide
        _ ≤ regularCount 2 (a - 1) := monotone_regularCount (by decide : 2 ≤ 2) (by omega)
    · calc 4620 * a ^ 2
          ≤ 5840 * 2000 ^ 2 :=
            Nat.mul_le_mul (by decide : 4620 ≤ 5840) (Nat.pow_le_pow_left ha2 2)
        _ < regularCount 2 270 := five_eighty_four_ten_mul_2000_sq_lt_regularCount_two_270
        _ ≤ regularCount 2 (a - 1) := monotone_regularCount (by decide : 2 ≤ 2) (by omega)

/-- For every modulus $k \ge 4$ and integers $a, b \ge 2$ with $10 \le a + b \le 114$, the
$k$-regular partition function `regularCount k` satisfies the Bessenrodt--Ono inequality
$p_k(a + b) < p_k(a)\,p_k(b)$. -/
theorem satisfiesBessenrodtOno_regularCount_of_sum_Icc_ge_four {k a b : ℕ}
    (hk : 4 ≤ k) (ha : 2 ≤ a) (hb : 2 ≤ b) (hlo : 10 ≤ a + b) (hhi : a + b ≤ 114) :
    SatisfiesBessenrodtOno (regularCount k) a b := by
  by_cases hk11 : 11 ≤ k
  · rw [satisfiesBessenrodtOno_iff]
    have hcert := certSandwich114_true
    simp only [certSandwich114, withStrictList_eq, Bool.and_eq_true] at hcert
    have hsand := checkTwoListsOnRange_sound_symm le_rfl le_rfl hcert.2 ha hb hlo hhi
    rw [← partitionCount_eq_weightedPartitionCount,
      ← regularCount_eq_fastWeighted 11 a,
      ← regularCount_eq_fastWeighted 11 b] at hsand
    calc regularCount k (a + b)
        ≤ partitionCount (a + b) := regularCount_le_partitionCount k (a + b)
      _ < regularCount 11 a * regularCount 11 b := hsand
      _ ≤ regularCount k a * regularCount k b :=
          Nat.mul_le_mul (regularCount_mono_left (by decide : 1 ≤ 11) hk11 a)
            (regularCount_mono_left (by decide : 1 ≤ 11) hk11 b)
  · rcases eq_or_lt_of_le hk with rfl | hk5
    · rw [satisfiesBessenrodtOno_iff, regularCount_eq_fastWeightedFun 4]
      have hcert := certFour114_true
      simp only [certFour114, withStrictList_eq, Bool.and_eq_true, and_assoc] at hcert
      exact checkTwoListsOnRange_sound_symm le_rfl le_rfl hcert.2.2 ha hb hlo hhi
    · have hk10 : k ≤ 10 := Nat.le_of_lt_succ (not_le.mp hk11)
      rw [regularCount_eq_fastWeightedFun k]
      exact checkBOLtOnRange_sound_symm (checkBOLtOnRange_five_to_ten hk5 hk10) ha hb hlo hhi

/-- For all integers $a, b \ge 2$ with $17 \le a + b \le 144$, the $3$-regular partition function
`regularCount 3` satisfies the Bessenrodt--Ono inequality $p_3(a + b) < p_3(a)\,p_3(b)$. -/
theorem satisfiesBessenrodtOno_regularCount_three_of_sum_Icc {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hlo : 17 ≤ a + b) (hhi : a + b ≤ 144) :
    SatisfiesBessenrodtOno (regularCount 3) a b := by
  rw [satisfiesBessenrodtOno_iff, regularCount_eq_fastWeightedFun 3]
  have hcert := certThree150_true
  simp only [certThree150, withStrictList_eq, Bool.and_eq_true, and_assoc] at hcert
  exact checkTwoListsOnRange_sound_symm (by decide : 144 ≤ 150) (by decide : 144 ≤ 150)
    hcert.2.2.2.2 ha hb hlo hhi

/-- For all integers $a, b \ge 3$ with $22 \le a + b \le 212$, the $2$-regular partition function
`regularCount 2` satisfies the Bessenrodt--Ono inequality $p_2(a + b) < p_2(a)\,p_2(b)$. -/
theorem satisfiesBessenrodtOno_regularCount_two_of_sum_Icc {a b : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hlo : 22 ≤ a + b) (hhi : a + b ≤ 212) :
    SatisfiesBessenrodtOno (regularCount 2) a b := by
  rw [satisfiesBessenrodtOno_iff, regularCount_eq_fastWeightedFun 2]
  have hcert := certTwo270_true
  simp only [certTwo270, withStrictList_eq, Bool.and_eq_true, and_assoc] at hcert
  exact checkTwoListsOnRange_sound_symm (by decide : 212 ≤ 270) (by decide : 212 ≤ 270)
    hcert.2.2.2.2.2 ha hb hlo hhi

/-! ### 4. Exact Small-Sum Exception Classifications Below $m_k$ -/

private def collectPairsInner (pred : ℕ → ℕ → ℕ → Bool) (a pa : ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | cnt + 1, b, pb :: vb, ps :: vs =>
    let rest := collectPairsInner pred a pa cnt (b + 1) vb vs
    cond (pred pa pb ps) ((a, b) :: rest) rest
  | _ + 1, _, _, _ => []

private lemma mem_collectPairsInner_iff (pred : ℕ → ℕ → ℕ → Bool) (a pa : ℕ) :
    ∀ (cnt b₀ : ℕ) (vb vs : List ℕ),
      cnt ≤ vb.length → cnt ≤ vs.length →
      ∀ x : ℕ × ℕ,
        x ∈ collectPairsInner pred a pa cnt b₀ vb vs ↔
          x.1 = a ∧ b₀ ≤ x.2 ∧ x.2 < b₀ + cnt ∧
            pred pa (vb.getD (x.2 - b₀) 0) (vs.getD (x.2 - b₀) 0) = true
  | 0, b₀, _, _, _, _, x => by
    simp only [collectPairsInner, List.not_mem_nil, false_iff]
    omega
  | cnt + 1, _, [], _, hvb, _, _ => by simp at hvb
  | cnt + 1, _, _ :: _, [], _, hvs, _ => by simp at hvs
  | cnt + 1, b₀, pb :: vb, ps :: vs, hvb, hvs, x => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hvb hvs
    have ih := mem_collectPairsInner_iff pred a pa cnt (b₀ + 1) vb vs hvb hvs x
    rw [collectPairsInner]
    rcases eq_or_ne x (a, b₀) with rfl | hne
    · have hnot : (a, b₀) ∉ collectPairsInner pred a pa cnt (b₀ + 1) vb vs := by
        rw [ih]; omega
      cases hcond : pred pa pb ps <;> simp [hcond, cond, hnot]
    · have hx_iff : x ∈ cond (pred pa pb ps)
            ((a, b₀) :: collectPairsInner pred a pa cnt (b₀ + 1) vb vs)
            (collectPairsInner pred a pa cnt (b₀ + 1) vb vs) ↔
          x ∈ collectPairsInner pred a pa cnt (b₀ + 1) vb vs := by
        cases pred pa pb ps <;> simp [cond, hne]
      rw [hx_iff, ih]
      constructor
      · rintro ⟨hx1, hge, hlt, hp⟩
        have hsub : x.2 - b₀ = (x.2 - (b₀ + 1)) + 1 := by omega
        refine ⟨hx1, by omega, by omega, ?_⟩
        simpa only [hsub, List.getD_cons_succ] using hp
      · rintro ⟨hx1, hge, hlt, hp⟩
        have hx2_ne : x.2 ≠ b₀ := fun h2 ↦ hne (Prod.ext hx1 h2)
        have hge' : b₀ + 1 ≤ x.2 := by omega
        have hsub : x.2 - b₀ = (x.2 - (b₀ + 1)) + 1 := by omega
        refine ⟨hx1, hge', by omega, ?_⟩
        simpa only [hsub, List.getD_cons_succ] using hp

private def collectPairsOuter (pred : ℕ → ℕ → ℕ → Bool) (v : List ℕ) (M : ℕ) :
    ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | r + 1, a, pa :: va' =>
    let cnt := M + 1 - 2 * a
    collectPairsInner pred a pa cnt a (pa :: va') (fastDrop (2 * a) v) ++
      collectPairsOuter pred v M r (a + 1) va'
  | _ + 1, _, [] => []

private lemma mem_collectPairsOuter_iff (pred : ℕ → ℕ → ℕ → Bool) (v : List ℕ) (M : ℕ)
    (hlen : v.length = M + 1) :
    ∀ (r a₀ : ℕ), a₀ + r ≤ M + 1 →
      ∀ x : ℕ × ℕ,
        x ∈ collectPairsOuter pred v M r a₀ (v.drop a₀) ↔
          a₀ ≤ x.1 ∧ x.1 < a₀ + r ∧ x.1 ≤ x.2 ∧ x.1 + x.2 ≤ M ∧
            pred (v.getD x.1 0) (v.getD x.2 0) (v.getD (x.1 + x.2) 0) = true
  | 0, _, _, x => by
    simp only [collectPairsOuter, List.not_mem_nil, false_iff]
    omega
  | r + 1, a₀, hr_le, x => by
    have ha₀_lt : a₀ < v.length := by omega
    have hdrop : v.drop a₀ = v[a₀] :: v.drop (a₀ + 1) := List.drop_eq_getElem_cons ha₀_lt
    rw [hdrop, collectPairsOuter, fastDrop_eq, List.mem_append,
      mem_collectPairsOuter_iff pred v M hlen r (a₀ + 1) (by omega) x]
    set cnt := M + 1 - 2 * a₀
    have hvb_len : cnt ≤ (v[a₀] :: v.drop (a₀ + 1)).length := by
      rw [← hdrop, List.length_drop, hlen]; simp [cnt]; omega
    have hvs_len : cnt ≤ (v.drop (2 * a₀)).length := by
      rw [List.length_drop, hlen]
    rw [mem_collectPairsInner_iff pred a₀ v[a₀] cnt a₀ _ _ hvb_len hvs_len x]
    have hpa : v[a₀] = v.getD a₀ 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha₀_lt, Option.getD_some]
    constructor
    · rintro (⟨hx1, hx2_ge, hx2_lt, hp⟩ | ⟨hx1_ge, hx1_lt, hx2_ge, hsum, hp⟩)
      · rw [← hdrop, getD_drop, getD_drop, hpa, Nat.add_sub_cancel' hx2_ge,
          show 2 * a₀ + (x.2 - a₀) = a₀ + x.2 by omega] at hp
        subst hx1
        exact ⟨le_rfl, by omega, hx2_ge, by simp [cnt] at hx2_lt; omega, hp⟩
      · exact ⟨by omega, by omega, hx2_ge, hsum, hp⟩
    · rintro ⟨hx1_ge, hx1_lt, hx2_ge, hsum, hp⟩
      rcases eq_or_lt_of_le hx1_ge with hx1_eq | hx1_gt
      · left
        have hx1 : x.1 = a₀ := hx1_eq.symm
        subst hx1
        refine ⟨rfl, hx2_ge, by simp [cnt]; omega, ?_⟩
        rw [← hdrop, getD_drop, getD_drop, hpa, Nat.add_sub_cancel' hx2_ge,
          show 2 * x.1 + (x.2 - x.1) = x.1 + x.2 by omega]
        exact hp
      · exact Or.inr ⟨hx1_gt, by omega, hx2_ge, hsum, hp⟩

private def collectWeightedPairs (pred : ℕ → ℕ → ℕ → Bool) (α : ℕ → ℕ) (A M : ℕ) :
    List (ℕ × ℕ) :=
  withStrictList (fastWeightedList α M) fun v ↦
    collectPairsOuter pred v M (M / 2 + 1 - A) A (fastDrop A v)

private lemma mem_collectWeightedPairs_iff (pred : ℕ → ℕ → ℕ → Bool) (α : ℕ → ℕ)
    {A M a b : ℕ} (hAM : A ≤ M / 2 + 1) (ha : A ≤ a) (hab : a ≤ b) (hsum : a + b ≤ M) :
    (a, b) ∈ collectWeightedPairs pred α A M ↔
      pred (Combinatorics.weightedPartitionCount α a)
        (Combinatorics.weightedPartitionCount α b)
        (Combinatorics.weightedPartitionCount α (a + b)) = true := by
  simp only [collectWeightedPairs, withStrictList_eq, fastDrop_eq]
  obtain ⟨hlen, hget⟩ := fastWeightedList_spec α M
  have hr : A + (M / 2 + 1 - A) ≤ M + 1 := by omega
  rw [mem_collectPairsOuter_iff pred (fastWeightedList α M) M hlen (M / 2 + 1 - A) A hr (a, b)]
  simp only [ha, hab, hsum, show a < A + (M / 2 + 1 - A) by omega, true_and]
  rw [hget a (by omega), hget b (by omega), hget (a + b) hsum]

private def eqPred (pa pb ps : ℕ) : Bool := Nat.beq (pa * pb) ps

private lemma eqPred_eq_true_iff {pa pb ps : ℕ} :
    eqPred pa pb ps = true ↔ pa * pb = ps := by
  rw [eqPred, Nat.beq_eq]

private def ltPred (pa pb ps : ℕ) : Bool := Nat.ble (pa * pb + 1) ps

private lemma ltPred_eq_true_iff {pa pb ps : ℕ} :
    ltPred pa pb ps = true ↔ pa * pb < ps := by
  rw [ltPred, Nat.ble_eq, Nat.succ_le_iff]

private def regularEqList : ℕ → List (ℕ × ℕ)
  | 2 => [(3, 3), (3, 5), (3, 6), (3, 7), (3, 8), (4, 15), (4, 16), (4, 17), (5, 6), (5, 7),
      (5, 8)]
  | 3 => [(2, 2), (3, 10)]
  | 4 => [(2, 2), (2, 3), (2, 5), (3, 3), (3, 4), (4, 4)]
  | 5 => [(2, 3), (2, 4)]
  | 6 => [(2, 4), (2, 5), (2, 6)]
  | 7 => [(2, 5), (2, 7), (3, 5)]
  | 8 => [(3, 4), (3, 5)]
  | 9 => [(2, 6), (3, 4)]
  | 10 => [(2, 6), (2, 7), (3, 4)]
  | _ => []

private def regularLtList : ℕ → List (ℕ × ℕ)
  | 2 => [(3, 4), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9), (4, 10), (4, 11), (4, 12),
      (4, 13), (4, 14), (5, 5)]
  | 3 => [(2, 3), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 11), (3, 13)]
  | 4 => [(2, 4)]
  | 5 => [(2, 2), (2, 5), (3, 3), (3, 5)]
  | 6 => [(2, 2), (2, 3), (3, 3)]
  | 7 => [(2, 2), (2, 3), (2, 4), (3, 3)]
  | 8 => [(2, 2), (2, 3), (2, 4), (2, 5), (3, 3)]
  | 9 => [(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 5)]
  | 10 => [(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 5)]
  | _ => []

private lemma collectEqPairs_four_to_ten {k : ℕ} (hk4 : 4 ≤ k) (hk10 : k ≤ 10) :
    collectWeightedPairs eqPred (fastRegWeight k) 2 9 = regularEqList k := by
  interval_cases k <;> decide

private lemma collectLtPairs_four_to_ten {k : ℕ} (hk4 : 4 ≤ k) (hk10 : k ≤ 10) :
    collectWeightedPairs ltPred (fastRegWeight k) 2 9 = regularLtList k := by
  interval_cases k <;> decide

private lemma collectEqPairs_three_16 :
    collectWeightedPairs eqPred (fastRegWeight 3) 2 16 = regularEqList 3 := by
  decide

private lemma collectLtPairs_three_16 :
    collectWeightedPairs ltPred (fastRegWeight 3) 2 16 = regularLtList 3 := by
  decide

private lemma collectEqPairs_two_21 :
    collectWeightedPairs eqPred (fastRegWeight 2) 3 21 = regularEqList 2 := by
  decide

private lemma collectLtPairs_two_21 :
    collectWeightedPairs ltPred (fastRegWeight 2) 3 21 = regularLtList 2 := by
  decide

private lemma mem_regularEqList_iff_table_four_to_ten {k : ℕ} (hk4 : 4 ≤ k) (hk10 : k ≤ 10)
    (p : ℕ × ℕ) : p ∈ regularEqList k ↔ p ∈ regularEqTable k := by
  interval_cases k <;> simp [regularEqList]

private lemma mem_regularLtList_iff_table_four_to_ten {k : ℕ} (hk4 : 4 ≤ k) (hk10 : k ≤ 10)
    (p : ℕ × ℕ) : p ∈ regularLtList k ↔ p ∈ regularLtTable k := by
  interval_cases k <;> simp [regularLtList]

private lemma mem_regularEqSet_iff_table_four_to_ten {k a b : ℕ}
    (hk4 : 4 ≤ k) (hk10 : k ≤ 10) (ha : 1 < a) (hab : a ≤ b) (hsum : a + b ≤ 9) :
    (a, b) ∈ regularEqSet k ↔ (a, b) ∈ regularEqTable k := by
  rw [mem_regularEqSet, and_iff_right ha, and_iff_right hab,
    regularCount_eq_fastWeighted, regularCount_eq_fastWeighted,
    regularCount_eq_fastWeighted, ← eqPred_eq_true_iff,
    ← mem_collectWeightedPairs_iff eqPred (fastRegWeight k) (by decide : 2 ≤ 9 / 2 + 1)
      (Nat.succ_le_of_lt ha) hab hsum,
    collectEqPairs_four_to_ten hk4 hk10,
    mem_regularEqList_iff_table_four_to_ten hk4 hk10]

private lemma mem_regularLtSet_iff_table_four_to_ten {k a b : ℕ}
    (hk4 : 4 ≤ k) (hk10 : k ≤ 10) (ha : 1 < a) (hab : a ≤ b) (hsum : a + b ≤ 9) :
    (a, b) ∈ regularLtSet k ↔ (a, b) ∈ regularLtTable k := by
  rw [mem_regularLtSet, and_iff_right ha, and_iff_right hab,
    regularCount_eq_fastWeighted, regularCount_eq_fastWeighted,
    regularCount_eq_fastWeighted, ← ltPred_eq_true_iff,
    ← mem_collectWeightedPairs_iff ltPred (fastRegWeight k) (by decide : 2 ≤ 9 / 2 + 1)
      (Nat.succ_le_of_lt ha) hab hsum,
    collectLtPairs_four_to_ten hk4 hk10,
    mem_regularLtList_iff_table_four_to_ten hk4 hk10]

/-- For every modulus $k \ge 4$ and integers $1 < a \le b$ with $a + b \le 9$, the pair $(a, b)$
belongs to `regularEqSet k` if and only if $(a, b)$ belongs to `regularEqTable k`. -/
theorem mem_regularEqSet_iff_table_of_add_le_nine {k a b : ℕ}
    (hk : 4 ≤ k) (ha : 1 < a) (hab : a ≤ b) (hsum : a + b ≤ 9) :
    (a, b) ∈ regularEqSet k ↔ (a, b) ∈ regularEqTable k := by
  by_cases hk10 : 10 ≤ k
  · have hlt_k : a + b < k :=
      Nat.lt_of_le_of_lt hsum (Nat.lt_of_lt_of_le (by decide : 9 < 10) hk10)
    have hlt_10 : a + b < 10 := Nat.lt_of_le_of_lt hsum (by decide : 9 < 10)
    have heq_set : (a, b) ∈ regularEqSet k ↔ (a, b) ∈ regularEqSet 10 := by
      rw [mem_regularEqSet_iff_discr, mem_regularEqSet_iff_discr,
        regularBessenrodtOnoDiscr_eq_partitionBessenrodtOnoDiscr_of_lt hlt_k,
        regularBessenrodtOnoDiscr_eq_partitionBessenrodtOnoDiscr_of_lt hlt_10]
    rw [heq_set, regularEqTable_of_ge_ten hk10, ← regularEqTable_ten]
    exact mem_regularEqSet_iff_table_four_to_ten (by decide : 4 ≤ 10) le_rfl ha hab hsum
  · exact mem_regularEqSet_iff_table_four_to_ten hk (not_le.mp hk10).le ha hab hsum

/-- For every modulus $k \ge 4$ and integers $1 < a \le b$ with $a + b \le 9$, the pair $(a, b)$
belongs to `regularLtSet k` if and only if $(a, b)$ belongs to `regularLtTable k`. -/
theorem mem_regularLtSet_iff_table_of_add_le_nine {k a b : ℕ}
    (hk : 4 ≤ k) (ha : 1 < a) (hab : a ≤ b) (hsum : a + b ≤ 9) :
    (a, b) ∈ regularLtSet k ↔ (a, b) ∈ regularLtTable k := by
  by_cases hk10 : 10 ≤ k
  · have hlt_k : a + b < k :=
      Nat.lt_of_le_of_lt hsum (Nat.lt_of_lt_of_le (by decide : 9 < 10) hk10)
    have hlt_10 : a + b < 10 := Nat.lt_of_le_of_lt hsum (by decide : 9 < 10)
    have hlt_set : (a, b) ∈ regularLtSet k ↔ (a, b) ∈ regularLtSet 10 := by
      rw [mem_regularLtSet_iff_discr, mem_regularLtSet_iff_discr,
        regularBessenrodtOnoDiscr_eq_partitionBessenrodtOnoDiscr_of_lt hlt_k,
        regularBessenrodtOnoDiscr_eq_partitionBessenrodtOnoDiscr_of_lt hlt_10]
    rw [hlt_set, regularLtTable_of_ge_ten hk10, ← regularLtTable_ten]
    exact mem_regularLtSet_iff_table_four_to_ten (by decide : 4 ≤ 10) le_rfl ha hab hsum
  · exact mem_regularLtSet_iff_table_four_to_ten hk (not_le.mp hk10).le ha hab hsum

/-- For all integers $1 < a \le b$ with $a + b \le 16$, the pair $(a, b)$ belongs to
`regularEqSet 3` if and only if $(a, b)$ belongs to `regularEqTable 3`. -/
theorem mem_regularEqSet_three_iff_table_of_add_le_16 {a b : ℕ}
    (ha : 1 < a) (hab : a ≤ b) (hsum : a + b ≤ 16) :
    (a, b) ∈ regularEqSet 3 ↔ (a, b) ∈ regularEqTable 3 := by
  rw [mem_regularEqSet, and_iff_right ha, and_iff_right hab,
    regularCount_eq_fastWeighted, regularCount_eq_fastWeighted,
    regularCount_eq_fastWeighted, ← eqPred_eq_true_iff,
    ← mem_collectWeightedPairs_iff eqPred (fastRegWeight 3) (by decide : 2 ≤ 16 / 2 + 1)
      (Nat.succ_le_of_lt ha) hab hsum, collectEqPairs_three_16]
  simp [regularEqList]

/-- For all integers $1 < a \le b$ with $a + b \le 16$, the pair $(a, b)$ belongs to
`regularLtSet 3` if and only if $(a, b)$ belongs to `regularLtTable 3`. -/
theorem mem_regularLtSet_three_iff_table_of_add_le_16 {a b : ℕ}
    (ha : 1 < a) (hab : a ≤ b) (hsum : a + b ≤ 16) :
    (a, b) ∈ regularLtSet 3 ↔ (a, b) ∈ regularLtTable 3 := by
  rw [mem_regularLtSet, and_iff_right ha, and_iff_right hab,
    regularCount_eq_fastWeighted, regularCount_eq_fastWeighted,
    regularCount_eq_fastWeighted, ← ltPred_eq_true_iff,
    ← mem_collectWeightedPairs_iff ltPred (fastRegWeight 3) (by decide : 2 ≤ 16 / 2 + 1)
      (Nat.succ_le_of_lt ha) hab hsum, collectLtPairs_three_16]
  simp [regularLtList]

/-- For all integers $3 \le a \le b$ with $a + b \le 21$, the pair $(a, b)$ belongs to
`regularEqSet 2` if and only if $(a, b)$ belongs to `regularEqTable 2`. -/
theorem mem_regularEqSet_two_iff_table_of_add_le_21 {a b : ℕ}
    (ha : 3 ≤ a) (hab : a ≤ b) (hsum : a + b ≤ 21) :
    (a, b) ∈ regularEqSet 2 ↔ (a, b) ∈ regularEqTable 2 := by
  have ha1 : 1 < a := Nat.lt_of_lt_of_le (by decide : 1 < 3) ha
  rw [mem_regularEqSet, and_iff_right ha1, and_iff_right hab,
    regularCount_eq_fastWeighted, regularCount_eq_fastWeighted,
    regularCount_eq_fastWeighted, ← eqPred_eq_true_iff,
    ← mem_collectWeightedPairs_iff eqPred (fastRegWeight 2) (by decide : 3 ≤ 21 / 2 + 1)
      ha hab hsum, collectEqPairs_two_21]
  simp [regularEqList]

/-- For all integers $3 \le a \le b$ with $a + b \le 21$, the pair $(a, b)$ belongs to
`regularLtSet 2` if and only if $(a, b)$ belongs to `regularLtTable 2`. -/
theorem mem_regularLtSet_two_iff_table_of_add_le_21 {a b : ℕ}
    (ha : 3 ≤ a) (hab : a ≤ b) (hsum : a + b ≤ 21) :
    (a, b) ∈ regularLtSet 2 ↔ (a, b) ∈ regularLtTable 2 := by
  have ha1 : 1 < a := Nat.lt_of_lt_of_le (by decide : 1 < 3) ha
  have ha_ne : a ≠ 2 := Nat.ne_of_gt ha
  rw [mem_regularLtSet, and_iff_right ha1, and_iff_right hab,
    regularCount_eq_fastWeighted, regularCount_eq_fastWeighted,
    regularCount_eq_fastWeighted, ← ltPred_eq_true_iff,
    ← mem_collectWeightedPairs_iff ltPred (fastRegWeight 2) (by decide : 3 ≤ 21 / 2 + 1)
      ha hab hsum, collectLtPairs_two_21]
  simp [regularLtList, ha_ne]

end Papers.arxiv_2406_10987
