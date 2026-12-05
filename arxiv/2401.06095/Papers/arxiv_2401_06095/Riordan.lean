module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Yi-Heng Liu, "On the Structure and
   Generators of the $n$th-order Chromatic Algebra", arXiv:2401.06095 (v1),
   https://arxiv.org/abs/2401.06095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RiordanNumbers
public import TauCeti.Combinatorics.NoncrossingPartition.Basic

import TauCeti.Combinatorics.NoncrossingPartition.BoxedConvolution

/-!
# Singleton-Free Noncrossing Partitions and Riordan Enumeration

This module formalizes singleton-free noncrossing partitions $P_m$ of $m$ cyclically ordered
boundary points (`SingletonFreeNoncrossingPartition m`), proves Bernhart's enumeration theorem
$|P_m| = R_m$ (`card_singletonFreeNoncrossingPartition`) via boxed convolution on the noncrossing
partition lattice, establishes the three-term recurrence, central trinomial difference identity,
small-order table, and exponential growth bound $3^{n - 1} \le R_{2n}$, and resolves the
1-indexed recurrence discrepancy in `arXiv:2401.06095v1` under standard Lean axioms only.

## Main declarations

* `IsSingletonFree`, `SingletonFreeNoncrossingPartition`: singleton-free predicate and finite
  carrier $P_m$, with `Fintype`, `DecidableEq`, `Unique` ($m = 0, 2$), `IsEmpty` ($m = 1$), and
  `Nonempty` ($m = 2n$) instances.
* `card_singletonFreeNoncrossingPartition`, `card_singletonFreeNoncrossingPartition_two_mul`,
  `riordan_three_term_recurrence`, `riordan_trinomial_diff`,
  `card_singletonFreeNoncrossingPartition_small_orders`: Bernhart's theorem $|P_m| = R_m$,
  recurrence, trinomial difference identity, and small-order table $|P_{2n}| = R_{2n}$ ($n \le 11$).
* `three_mul_riordan_two_mul_le`, `three_pow_pred_le_riordan_two_mul`,
  `three_pow_pred_le_card_singletonFreeNoncrossingPartition_two_mul`: exponential growth bounds.
* `IsOneIndexedUnshiftedRiordanSeq`, `not_exists_isOneIndexedUnshiftedRiordanSeq`,
  `IsOneIndexedUnshiftedRiordanRatSeq`, `IsZeroIndexedRiordanSeq`,
  `existsUnique_isZeroIndexedRiordanSeq`: literal 1-indexed vs. 0-indexed Riordan recurrences.

## Source correspondence & errata

* `arXiv:2401.06095v1`, Section 4, Abstract, and Section 5.
* Section 4 states 1-indexed initial values $R_1 = 1$, $R_2 = 0$ ($n \ge 3$) alongside the
  unshifted recurrence $(n + 1) R_n = (n - 1)(2 R_{n - 1} + 3 R_{n - 2})$, forcing $4 R_3 = 6$
  (`not_exists_isOneIndexedUnshiftedRiordanSeq`) and $R_2 = 0 \ne 1 = |P_2|$ over $\mathbb{Q}$.
  The 0-indexed sequence (`Nat.riordan`, $R_0 = 1$, $R_1 = 0$, $n \ge 2$) uniquely solves the
  recurrence over $\mathbb{Z}$ (`existsUnique_isZeroIndexedRiordanSeq`) and matches $|P_{2n}| =
  R_{2n}$ and `\label{fig:dimension}`.
-/

public section

namespace Papers.arxiv_2401_06095

/-! ### 1. Singleton-Free Finite and Noncrossing Partitions -/

section SingletonFree

/-- A finite partition `P : Finpartition s` is *singleton-free* if no block has cardinality `1`. -/
def IsSingletonFree {α : Type*} [DecidableEq α] {s : Finset α} (P : Finpartition s) : Prop :=
  ∀ B ∈ P.parts, B.card ≠ 1

theorem isSingletonFree_def {α : Type*} [DecidableEq α] {s : Finset α} :
    IsSingletonFree (s := s) = fun P ↦ ∀ B ∈ P.parts, B.card ≠ 1 := by rfl

@[simp]
theorem isSingletonFree_iff {α : Type*} [DecidableEq α] {s : Finset α} {P : Finpartition s} :
    IsSingletonFree P ↔ ∀ B ∈ P.parts, B.card ≠ 1 := by rfl

/-- Decidability of `IsSingletonFree`. -/
instance instDecidablePredIsSingletonFree {α : Type*} [DecidableEq α] {s : Finset α} :
    DecidablePred (IsSingletonFree (s := s)) := fun P ↦
  decidable_of_iff (∀ B ∈ P.parts, B.card ≠ 1) isSingletonFree_iff.symm

/-- Every block of a singleton-free finite partition has at least two elements. -/
theorem IsSingletonFree.two_le_card {α : Type*} [DecidableEq α] {s : Finset α}
    {P : Finpartition s} (hP : IsSingletonFree P) : ∀ B ∈ P.parts, 2 ≤ B.card := fun B hB ↦ by
  have hpos : 0 < B.card := (P.nonempty_of_mem_parts hB).card_pos
  have hne : B.card ≠ 1 := isSingletonFree_iff.mp hP B hB; omega

/-- A finite partition is singleton-free iff every block has cardinality at least two. -/
theorem isSingletonFree_iff_two_le_card {α : Type*} [DecidableEq α] {s : Finset α}
    {P : Finpartition s} : IsSingletonFree P ↔ ∀ B ∈ P.parts, 2 ≤ B.card :=
  ⟨IsSingletonFree.two_le_card, fun h ↦
    isSingletonFree_iff.mpr fun B hB ↦ by have := h B hB; omega⟩

/-- Every partition of the empty finset is vacuously singleton-free. -/
theorem isSingletonFree_empty {α : Type*} [DecidableEq α] (P : Finpartition (∅ : Finset α)) :
    IsSingletonFree P := by
  rw [isSingletonFree_iff, Finpartition.parts_eq_empty_iff.mpr Finset.bot_eq_empty.symm]; simp

/-- Over an empty ambient type, every finite partition is vacuously singleton-free. -/
theorem isSingletonFree_of_isEmpty {α : Type*} [DecidableEq α] [IsEmpty α] {s : Finset α}
    (P : Finpartition s) : IsSingletonFree P := by
  obtain rfl : s = ∅ := s.eq_empty_of_isEmpty; exact isSingletonFree_empty P

/-- The discrete partition `⊥` of `s` is singleton-free if and only if `s` is empty. -/
theorem isSingletonFree_bot_iff {α : Type*} [DecidableEq α] {s : Finset α} :
    IsSingletonFree (⊥ : Finpartition s) ↔ s = ∅ := by
  refine ⟨fun h ↦ ?_, fun hs ↦ hs ▸ isSingletonFree_empty ⊥⟩
  by_contra hs; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  have hmem := (Finpartition.part_mem (⊥ : Finpartition s)).mpr hx
  have hcard : ((⊥ : Finpartition s).part x).card = 1 := by
    rw [Finpartition.part_bot hx, Finset.card_singleton]
  exact isSingletonFree_iff.mp h _ hmem hcard

/-- The single-block partition `⊤` of `s` is singleton-free if and only if `s.card ≠ 1`. -/
theorem isSingletonFree_top_iff {α : Type*} [DecidableEq α] {s : Finset α} :
    IsSingletonFree (⊤ : Finpartition s) ↔ s.card ≠ 1 := by
  by_cases hs : s = ∅
  · subst hs; exact iff_of_true (isSingletonFree_empty ⊤) (by simp)
  · rw [isSingletonFree_iff, Finpartition.parts_top hs]; simp

/-- The set $P_m$ of singleton-free noncrossing partitions of `Fin m`. -/
@[expose]
def SingletonFreeNoncrossingPartition (m : ℕ) : Type :=
  {π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin m)) // IsSingletonFree π.1}

/-- Finite enumeration instance for `SingletonFreeNoncrossingPartition m`. -/
instance instFintypeSingletonFreeNoncrossingPartition (m : ℕ) :
    Fintype (SingletonFreeNoncrossingPartition m) := Subtype.fintype _

/-- Decidable equality on `SingletonFreeNoncrossingPartition m`. -/
instance instDecidableEqSingletonFreeNoncrossingPartition (m : ℕ) :
    DecidableEq (SingletonFreeNoncrossingPartition m) :=
  inferInstanceAs (DecidableEq
    {π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin m)) // IsSingletonFree π.1})

/-- Extensionality for `SingletonFreeNoncrossingPartition m` via underlying `Finpartition`s. -/
@[ext]
theorem SingletonFreeNoncrossingPartition.ext {m : ℕ}
    {p q : SingletonFreeNoncrossingPartition m} (h : p.1.1 = q.1.1) : p = q :=
  Subtype.ext (Subtype.ext h)

/-- Every block of `p : SingletonFreeNoncrossingPartition m` has cardinality at least two. -/
theorem SingletonFreeNoncrossingPartition.two_le_card {m : ℕ}
    (p : SingletonFreeNoncrossingPartition m) {B : Finset (Fin m)} (hB : B ∈ p.1.1.parts) :
    2 ≤ B.card := p.2.two_le_card B hB

/-- For `m ≠ 1`, the top noncrossing partition `⊤` of `Fin m` is singleton-free. -/
def SingletonFreeNoncrossingPartition.top {m : ℕ} (hm : m ≠ 1) :
    SingletonFreeNoncrossingPartition m :=
  ⟨⊤, isSingletonFree_top_iff.mpr (by simp [hm])⟩

@[simp]
theorem SingletonFreeNoncrossingPartition.coe_top {m : ℕ} (hm : m ≠ 1) :
    (SingletonFreeNoncrossingPartition.top hm).1 = ⊤ := by rfl

/-- At `m = 0`, the empty partition is the unique singleton-free noncrossing partition. -/
instance instUniqueSingletonFreeNoncrossingPartitionZero :
    Unique (SingletonFreeNoncrossingPartition 0) where
  default := ⟨⊥, isSingletonFree_of_isEmpty _⟩
  uniq p := Subtype.ext (Unique.eq_default p.1)

/-- At `m = 1`, no singleton-free noncrossing partition exists. -/
instance instIsEmptySingletonFreeNoncrossingPartitionOne :
    IsEmpty (SingletonFreeNoncrossingPartition 1) :=
  ⟨fun p ↦ by
    have hge := p.two_le_card ((Finpartition.part_mem _).mpr (Finset.mem_univ (0 : Fin 1)))
    have hle := Finset.card_le_card (Finset.subset_univ (p.1.1.part 0))
    simp only [Finset.card_univ, Fintype.card_fin] at hle; omega⟩

/-- At `m = 2`, the single-block partition `⊤` is the unique singleton-free noncrossing
partition. -/
instance instUniqueSingletonFreeNoncrossingPartitionTwo :
    Unique (SingletonFreeNoncrossingPartition 2) where
  default := SingletonFreeNoncrossingPartition.top (by decide)
  uniq := fun ⟨⟨P, _⟩, hsf⟩ ↦ by
    apply SingletonFreeNoncrossingPartition.ext; apply Finpartition.ext
    have hne : (Finset.univ : Finset (Fin 2)) ≠ ∅ := Finset.univ_nonempty.ne_empty
    simp only [SingletonFreeNoncrossingPartition.coe_top, TauCeti.NoncrossingPartition.coe_top,
      Finpartition.parts_top hne]
    ext x; have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
    refine ⟨fun hx ↦ Finset.mem_singleton.mpr ?_, fun hx ↦ ?_⟩
    · have hge := hsf.two_le_card x hx
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ x) (by omega)
    · rw [Finset.mem_singleton.mp hx]
      have hmem : P.part 0 ∈ P.parts :=
        (Finpartition.part_mem _).mpr (Finset.mem_univ (0 : Fin 2))
      have hge := hsf.two_le_card _ hmem
      have heq := Finset.eq_of_subset_of_card_le (Finset.subset_univ (P.part 0)) (by omega)
      rw [heq] at hmem; exact hmem

/-- For every `n : ℕ`, $P_{2n}$ is nonempty (`⊥ = ⊤` at `n = 0`, single-block `⊤` for `n ≥ 1`). -/
instance instNonemptySingletonFreeNoncrossingPartitionTwoMul (n : ℕ) :
    Nonempty (SingletonFreeNoncrossingPartition (2 * n)) :=
  ⟨SingletonFreeNoncrossingPartition.top (by omega)⟩

end SingletonFree

/-! ### 2. Bernhart's Enumeration Theorem via Boxed Convolution -/

section BernhartEnumeration

private lemma prod_coeff_singletonFreeCumulant {m : ℕ}
    (π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin m))) :
    (∏ B ∈ π.1.parts, PowerSeries.coeff B.card (PowerSeries.singletonFreeCumulant ℤ)) =
      if IsSingletonFree π.1 then 1 else 0 := by
  split_ifs with h
  · refine Finset.prod_eq_one fun B hB ↦ ?_
    rw [PowerSeries.coeff_singletonFreeCumulant,
      ite_eq_right_iff.mpr fun hcard ↦ (isSingletonFree_iff.mp h B hB hcard).elim]
  · rw [isSingletonFree_iff] at h; push Not at h; obtain ⟨B, hB, hcard⟩ := h
    exact Finset.prod_eq_zero hB (by rw [hcard, PowerSeries.coeff_singletonFreeCumulant_one])

/-- **Bernhart's Enumeration Theorem**: the number of singleton-free noncrossing partitions of
`Fin m` equals the `m`th Riordan number `Nat.riordan m`. -/
theorem card_singletonFreeNoncrossingPartition (m : ℕ) :
    Fintype.card (SingletonFreeNoncrossingPartition m) = Nat.riordan m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Fintype.card_unique]
  · apply Nat.cast_injective (R := ℤ)
    have hcoeff := congrArg (PowerSeries.coeff m)
      (PowerSeries.boxedConvolution_mk_one_eq_of_subst_eq
        (PowerSeries.constantCoeff_singletonFreeCumulant (R := ℤ))
        (PowerSeries.subst_singletonFreeCumulant_X_mul_riordanSeries ℤ))
    rw [PowerSeries.coeff_boxedConvolution hm, PowerSeries.coeff_riordanSeries] at hcoeff
    have hcard : ((Finset.univ.filter fun
        π : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin m)) ↦
        IsSingletonFree π.1).card : ℤ) = (Fintype.card (SingletonFreeNoncrossingPartition m) : ℤ) :=
      congrArg (Nat.cast (R := ℤ)) (Fintype.card_subtype _).symm
    refine (hcard.symm.trans ?_).trans hcoeff
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hkr : (∏ B ∈ (TauCeti.NoncrossingPartition.kreweras π).1.parts,
        PowerSeries.coeff B.card (PowerSeries.mk 1 : PowerSeries ℤ)) = 1 :=
      Finset.prod_eq_one fun B _ ↦ by simp
    rw [prod_coeff_singletonFreeCumulant, hkr, mul_one]; split_ifs <;> simp

/-- The number of singleton-free noncrossing partitions of `2 * n` points equals `Nat.riordan
(2 * n)`. -/
@[simp]
theorem card_singletonFreeNoncrossingPartition_two_mul (n : ℕ) :
    Fintype.card (SingletonFreeNoncrossingPartition (2 * n)) = Nat.riordan (2 * n) :=
  card_singletonFreeNoncrossingPartition (2 * n)

end BernhartEnumeration

/-! ### 3. Recurrence, Trinomial Formula, Small-Order Table, and Exponential Growth -/

section RiordanProperties

/-- Three-term linear recurrence for singleton-free noncrossing partition counts and Riordan
numbers for `2 ≤ n`. -/
theorem riordan_three_term_recurrence {n : ℕ} (hn : 2 ≤ n) :
    (n + 1) * Fintype.card (SingletonFreeNoncrossingPartition n) =
      (n - 1) * (2 * Fintype.card (SingletonFreeNoncrossingPartition (n - 1)) +
        3 * Fintype.card (SingletonFreeNoncrossingPartition (n - 2))) ∧
    (n + 1) * Nat.riordan n =
      (n - 1) * (2 * Nat.riordan (n - 1) + 3 * Nat.riordan (n - 2)) := by
  simp only [card_singletonFreeNoncrossingPartition]
  exact ⟨Nat.riordan_recurrence hn, Nat.riordan_recurrence hn⟩

/-- Central trinomial difference identity for singleton-free noncrossing partition counts and
Riordan numbers: for `1 ≤ n`, `|P_n| = R_n = [X^n](1 + X + X^2)^n - [X^{n - 1}](1 + X + X^2)^n`. -/
theorem riordan_trinomial_diff {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (SingletonFreeNoncrossingPartition n) =
      Nat.centralTrinomial n -
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - 1) ∧
    Nat.riordan n =
      Nat.centralTrinomial n -
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - 1) := by
  rw [card_singletonFreeNoncrossingPartition]
  exact ⟨Nat.riordan_eq_centralTrinomial_sub hn, Nat.riordan_eq_centralTrinomial_sub hn⟩

/-- Exact cardinalities $|P_{2n}| = R_{2n}$ of singleton-free noncrossing partitions of $2n$
points for $1 \le n \le 11$. -/
theorem card_singletonFreeNoncrossingPartition_small_orders :
    Fintype.card (SingletonFreeNoncrossingPartition (2 * 1)) = 1 ∧
      Fintype.card (SingletonFreeNoncrossingPartition (2 * 2)) = 3 ∧
      Fintype.card (SingletonFreeNoncrossingPartition (2 * 3)) = 15 ∧
      Fintype.card (SingletonFreeNoncrossingPartition (2 * 4)) = 91 ∧
      Fintype.card (SingletonFreeNoncrossingPartition (2 * 5)) = 603 ∧
      Fintype.card (SingletonFreeNoncrossingPartition (2 * 6)) = 4213 ∧
      Fintype.card (SingletonFreeNoncrossingPartition (2 * 7)) = 30537 ∧
      Fintype.card (SingletonFreeNoncrossingPartition (2 * 8)) = 227475 ∧
      Fintype.card (SingletonFreeNoncrossingPartition (2 * 9)) = 1730787 ∧
      Fintype.card (SingletonFreeNoncrossingPartition (2 * 10)) = 13393689 ∧
      Fintype.card (SingletonFreeNoncrossingPartition (2 * 11)) = 105089229 := by
  simp only [card_singletonFreeNoncrossingPartition_two_mul]; exact Nat.riordan_even_values

/-- Every step `n ↦ n + 1` for `1 ≤ n` at least triples the even-indexed Riordan number:
`3 * Nat.riordan (2 * n) ≤ Nat.riordan (2 * (n + 1))`. -/
theorem three_mul_riordan_two_mul_le {n : ℕ} (hn : 1 ≤ n) :
    3 * Nat.riordan (2 * n) ≤ Nat.riordan (2 * (n + 1)) := by
  have hrec := Nat.riordan_add_two_mul (2 * n)
  have hmono : Nat.riordan (2 * n) ≤ Nat.riordan (2 * n + 1) := Nat.riordan_le_succ (by omega)
  have hmul : (2 * n + 3) * (3 * Nat.riordan (2 * n)) ≤
      (2 * n + 3) * Nat.riordan (2 * (n + 1)) := by
    have heq : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [heq, hrec]
    calc (2 * n + 3) * (3 * Nat.riordan (2 * n)) = (6 * n + 9) * Nat.riordan (2 * n) := by ring
      _ ≤ (10 * n + 5) * Nat.riordan (2 * n) := Nat.mul_le_mul_right _ (by omega)
      _ = (2 * n + 1) * (5 * Nat.riordan (2 * n)) := by ring
      _ ≤ (2 * n + 1) * (2 * Nat.riordan (2 * n + 1) + 3 * Nat.riordan (2 * n)) :=
          Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Concrete exponential lower bound `3 ^ (n - 1) ≤ Nat.riordan (2 * n)` for all `1 ≤ n`. -/
theorem three_pow_pred_le_riordan_two_mul {n : ℕ} (hn : 1 ≤ n) :
    3 ^ (n - 1) ≤ Nat.riordan (2 * n) := by
  rcases n with _ | k
  · omega
  · simp only [Nat.add_sub_cancel]
    induction k with
    | zero => simp [Nat.riordan_two]
    | succ k ih =>
      calc 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        _ ≤ 3 * Nat.riordan (2 * (k + 1)) := Nat.mul_le_mul_left 3 (ih (by omega))
        _ ≤ Nat.riordan (2 * (k + 1 + 1)) := three_mul_riordan_two_mul_le (by omega)

/-- Exponential growth bounds `3 ^ (n - 1) ≤ |P_{2n}| ≤ 3 ^ (2 * n)` for all `1 ≤ n`. -/
theorem three_pow_pred_le_card_singletonFreeNoncrossingPartition_two_mul {n : ℕ} (hn : 1 ≤ n) :
    3 ^ (n - 1) ≤ Fintype.card (SingletonFreeNoncrossingPartition (2 * n)) ∧
      Fintype.card (SingletonFreeNoncrossingPartition (2 * n)) ≤ 3 ^ (2 * n) := by
  rw [card_singletonFreeNoncrossingPartition_two_mul]
  exact ⟨three_pow_pred_le_riordan_two_mul hn,
    (Nat.riordan_le_motzkin (2 * n)).trans (Nat.motzkin_le_three_pow (2 * n))⟩

end RiordanProperties

/-! ### 4. Analysis of the Literal 1-Indexed Recurrence vs. the 0-Indexed Riordan Sequence -/

section RecurrenceDiscrepancy

/-- Predicate asserting that `R : ℕ → ℤ` satisfies the literal 1-indexed initial values
`R 1 = 1`, `R 2 = 0` and unshifted recurrence for all `n ≥ 3`. -/
def IsOneIndexedUnshiftedRiordanSeq (R : ℕ → ℤ) : Prop :=
  R 1 = 1 ∧ R 2 = 0 ∧
    ∀ n : ℕ, 3 ≤ n → ((n : ℤ) + 1) * R n = ((n : ℤ) - 1) * (2 * R (n - 1) + 3 * R (n - 2))

theorem isOneIndexedUnshiftedRiordanSeq_def :
    IsOneIndexedUnshiftedRiordanSeq = fun R : ℕ → ℤ ↦ R 1 = 1 ∧ R 2 = 0 ∧
      ∀ n : ℕ, 3 ≤ n →
        ((n : ℤ) + 1) * R n = ((n : ℤ) - 1) * (2 * R (n - 1) + 3 * R (n - 2)) := by rfl

@[simp]
theorem isOneIndexedUnshiftedRiordanSeq_iff {R : ℕ → ℤ} :
    IsOneIndexedUnshiftedRiordanSeq R ↔ R 1 = 1 ∧ R 2 = 0 ∧
      ∀ n : ℕ, 3 ≤ n →
        ((n : ℤ) + 1) * R n = ((n : ℤ) - 1) * (2 * R (n - 1) + 3 * R (n - 2)) := by rfl

/-- No integer sequence satisfies `IsOneIndexedUnshiftedRiordanSeq` (`4 * R 3 = 6` at `n = 3`). -/
theorem not_exists_isOneIndexedUnshiftedRiordanSeq :
    ¬ ∃ R : ℕ → ℤ, IsOneIndexedUnshiftedRiordanSeq R := by
  rintro ⟨R, hR⟩; rcases isOneIndexedUnshiftedRiordanSeq_iff.mp hR with ⟨h1, h2, hrec⟩
  have h3 := hrec 3 (by decide); norm_num [h1, h2] at h3; omega

/-- Rational counterpart of `IsOneIndexedUnshiftedRiordanSeq` on `R : ℕ → ℚ`. -/
def IsOneIndexedUnshiftedRiordanRatSeq (R : ℕ → ℚ) : Prop :=
  R 1 = 1 ∧ R 2 = 0 ∧
    ∀ n : ℕ, 3 ≤ n → ((n : ℚ) + 1) * R n = ((n : ℚ) - 1) * (2 * R (n - 1) + 3 * R (n - 2))

theorem isOneIndexedUnshiftedRiordanRatSeq_def :
    IsOneIndexedUnshiftedRiordanRatSeq = fun R : ℕ → ℚ ↦ R 1 = 1 ∧ R 2 = 0 ∧
      ∀ n : ℕ, 3 ≤ n →
        ((n : ℚ) + 1) * R n = ((n : ℚ) - 1) * (2 * R (n - 1) + 3 * R (n - 2)) := by rfl

@[simp]
theorem isOneIndexedUnshiftedRiordanRatSeq_iff {R : ℕ → ℚ} :
    IsOneIndexedUnshiftedRiordanRatSeq R ↔ R 1 = 1 ∧ R 2 = 0 ∧
      ∀ n : ℕ, 3 ≤ n →
        ((n : ℚ) + 1) * R n = ((n : ℚ) - 1) * (2 * R (n - 1) + 3 * R (n - 2)) := by rfl

private def oneIndexedUnshiftedRat : ℕ → ℚ
  | 0 => 0 | 1 => 1 | 2 => 0
  | k + 3 => (((k : ℚ) + 2) / ((k : ℚ) + 4)) *
      (2 * oneIndexedUnshiftedRat (k + 2) + 3 * oneIndexedUnshiftedRat (k + 1))

/-- Over `ℚ`, a sequence satisfying `IsOneIndexedUnshiftedRiordanRatSeq` exists, is unique on all
`n ≥ 1`, and satisfies `R 3 = 3 / 2` and `R 2 = 0 ≠ |P_2|`. -/
theorem isOneIndexedUnshiftedRiordanRatSeq_properties :
    (∃ R : ℕ → ℚ, IsOneIndexedUnshiftedRiordanRatSeq R) ∧
      (∀ {R₁ R₂ : ℕ → ℚ}, IsOneIndexedUnshiftedRiordanRatSeq R₁ →
        IsOneIndexedUnshiftedRiordanRatSeq R₂ → ∀ n : ℕ, 1 ≤ n → R₁ n = R₂ n) ∧
      (∀ {R : ℕ → ℚ}, IsOneIndexedUnshiftedRiordanRatSeq R → R 3 = 3 / 2 ∧ R 2 = 0 ∧
          R 2 ≠ (Fintype.card (SingletonFreeNoncrossingPartition 2) : ℚ)) := by
  refine ⟨⟨oneIndexedUnshiftedRat, isOneIndexedUnshiftedRiordanRatSeq_iff.mpr
      ⟨rfl, rfl, fun n hn ↦ ?_⟩⟩, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simp only [oneIndexedUnshiftedRat]
    have hden : ((k : ℚ) + 4) ≠ 0 := by positivity
    push_cast; field_simp [hden]; ring
  · intro R₁ R₂ h₁ h₂ n hn
    rcases isOneIndexedUnshiftedRiordanRatSeq_iff.mp h₁ with ⟨h₁1, h₁2, h₁rec⟩
    rcases isOneIndexedUnshiftedRiordanRatSeq_iff.mp h₂ with ⟨h₂1, h₂2, h₂rec⟩
    induction n using Nat.strong_induction_on with | ind n ih =>
    rcases lt_trichotomy n 2 with hn1 | rfl | hn2
    · obtain rfl : n = 1 := by omega
      exact h₁1.trans h₂1.symm
    · exact h₁2.trans h₂2.symm
    · have eq1 := h₁rec n (by omega)
      rw [ih (n - 1) (by omega) (by omega), ih (n - 2) (by omega) (by omega)] at eq1
      exact mul_left_cancel₀ (by positivity) (eq1.trans (h₂rec n (by omega)).symm)
  · intro R hR; rcases isOneIndexedUnshiftedRiordanRatSeq_iff.mp hR with ⟨h1, h2, hrec⟩
    have h3 := hrec 3 (by decide)
    refine ⟨by norm_num [h1, h2] at h3; linarith, h2, ?_⟩
    rw [card_singletonFreeNoncrossingPartition, Nat.riordan_two, h2]; norm_num

/-- Predicate asserting that `R : ℕ → ℤ` satisfies the standard 0-indexed Riordan initial values
`R 0 = 1`, `R 1 = 0` and three-term recurrence for all `n ≥ 2`. -/
def IsZeroIndexedRiordanSeq (R : ℕ → ℤ) : Prop :=
  R 0 = 1 ∧ R 1 = 0 ∧
    ∀ n : ℕ, 2 ≤ n → ((n : ℤ) + 1) * R n = ((n : ℤ) - 1) * (2 * R (n - 1) + 3 * R (n - 2))

theorem isZeroIndexedRiordanSeq_def :
    IsZeroIndexedRiordanSeq = fun R : ℕ → ℤ ↦ R 0 = 1 ∧ R 1 = 0 ∧
      ∀ n : ℕ, 2 ≤ n →
        ((n : ℤ) + 1) * R n = ((n : ℤ) - 1) * (2 * R (n - 1) + 3 * R (n - 2)) := by rfl

@[simp]
theorem isZeroIndexedRiordanSeq_iff {R : ℕ → ℤ} :
    IsZeroIndexedRiordanSeq R ↔ R 0 = 1 ∧ R 1 = 0 ∧
      ∀ n : ℕ, 2 ≤ n →
        ((n : ℤ) + 1) * R n = ((n : ℤ) - 1) * (2 * R (n - 1) + 3 * R (n - 2)) := by rfl

/-- The cast Riordan sequence `fun n ↦ (Nat.riordan n : ℤ)` satisfies `IsZeroIndexedRiordanSeq`. -/
theorem isZeroIndexedRiordanSeq_natCast_riordan :
    IsZeroIndexedRiordanSeq (fun n ↦ (Nat.riordan n : ℤ)) := by
  rw [isZeroIndexedRiordanSeq_iff]; refine ⟨by simp, by simp, fun n hn ↦ ?_⟩
  have hrec := congrArg (Nat.cast (R := ℤ)) (Nat.riordan_recurrence hn); push_cast at hrec
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  simpa [hn1] using hrec

/-- The 0-indexed Riordan recurrence has a unique integer solution, namely
`fun n ↦ (Nat.riordan n : ℤ)`. -/
theorem existsUnique_isZeroIndexedRiordanSeq :
    ∃! R : ℕ → ℤ, IsZeroIndexedRiordanSeq R := by
  refine ⟨fun n ↦ (Nat.riordan n : ℤ), isZeroIndexedRiordanSeq_natCast_riordan, fun R hR ↦ ?_⟩
  funext n
  rcases isZeroIndexedRiordanSeq_iff.mp hR with ⟨h0, h1, hrec⟩
  rcases isZeroIndexedRiordanSeq_iff.mp isZeroIndexedRiordanSeq_natCast_riordan with
    ⟨hr0, hr1, hrrec⟩
  induction n using Nat.strong_induction_on with | ind n ih =>
  rcases lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    exact h0.trans hr0.symm
  · exact h1.trans hr1.symm
  · have eq1 := hrec n (by omega)
    rw [ih (n - 1) (by omega), ih (n - 2) (by omega)] at eq1
    exact mul_left_cancel₀ (by omega) (eq1.trans (hrrec n (by omega)).symm)

end RecurrenceDiscrepancy

end Papers.arxiv_2401_06095
