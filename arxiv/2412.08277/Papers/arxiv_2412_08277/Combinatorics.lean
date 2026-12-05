module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengchuan Chen, Yi Qu, Nikolaos Pappas,
   Chaowei Tang, Min Wang, Tony Q. S. Quek, "Analysis of Age of Information for A Discrete-Time
   hybrid Dual-Queue System", arXiv:2412.08277 (v1), https://arxiv.org/abs/2412.08277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Positive Integer Compositions and Finite Bernoulli Period-Blocks

This module formalizes the combinatorial foundations of Section 3.1–3.2 and Appendices A–C of
Chen, Qu, Pappas, Tang, Wang, and Quek, *"Analysis of Age of Information for A Discrete-Time
hybrid Dual-Queue System"* (`arXiv:2412.08277v1`), under standard Lean axioms:

1. **Bounded-sum positive integer compositions and iterated sums**:
   - `compSimplex n T`: the finite set of `n`-tuples `x : Fin n → ℕ` with `1 ≤ x i` for all `i`
     and `∑ i, x i ≤ T`.
   - `nestedCompSum n T f`: the `n`-fold nested summation over positive integers with upper bounds
     `b_i = T - (n - i) - ∑_{l < i} x_l`, proven equal to `∑ x ∈ compSimplex n T, f x`
     (`nestedCompSum_eq_sum_compSimplex`), together with prefix-splitting (`nestedCompSum_split`)
     and tail counting (`nestedCompSum_tail_one`).
2. **Closed-form composition moments and remainder-slot identities**:
   - Cardinality `compSimplex_card`, first moment `compSimplex_sum_coord`, second moment
     `compSimplex_sum_sq` and `compSimplex_sum_sq_alt`, and mixed product `compSimplex_sum_mul`.
   - Remainder time `remTime T x := T - ∑ i, x i` sum identities (`compSimplex_sum_remTime`,
     `compSimplex_sum_last_mul_remTime`, `compSimplex_sum_remTime_sq`), zero-remainder count
     `compSimplex_card_remTime_zero`, and normalized conditional expectations over
     `compSimplex n T`.
3. **Finite Bernoulli period-block probability and bijection to compositions**:
   - Completion count `blockCount` and finite i.i.d. Bernoulli product measure `blockMeasure T p`
     on `Fin T → Bool`, singleton mass `blockMeasure_singleton`, binomial law
     `hasLaw_blockCount_binomial`, single-period binomial formula `blockMeasure_blockCount_eq`, and
     two-period joint state probability `prod_blockMeasure_blockCount_eq`.
   - Explicit order-embedding bijection `blockEquivComp n T hn` between `n`-completion bitvectors
     and `compSimplex n T`, conditional uniformity over compositions `sum_blockMeasure_comp`, and
     conditional distribution `condProb_blockEquivComp_eq`.

## Main declarations

- `Papers.arxiv_2412_08277.compSimplex`, `Papers.arxiv_2412_08277.mem_compSimplex`,
  `Papers.arxiv_2412_08277.remTime`, `Papers.arxiv_2412_08277.nestedCompSum`,
  `Papers.arxiv_2412_08277.nestedCompSum_eq_sum_compSimplex`,
  `Papers.arxiv_2412_08277.upperLimit`,
  `Papers.arxiv_2412_08277.nestedCompSum_tail_one`.
- `Papers.arxiv_2412_08277.compSimplex_card`,
  `Papers.arxiv_2412_08277.compSimplex_sum_coord`,
  `Papers.arxiv_2412_08277.compSimplex_sum_sq`,
  `Papers.arxiv_2412_08277.compSimplex_sum_sq_alt`,
  `Papers.arxiv_2412_08277.compSimplex_sum_mul`,
  `Papers.arxiv_2412_08277.compSimplex_sum_remTime`,
  `Papers.arxiv_2412_08277.compSimplex_sum_last_mul_remTime`,
  `Papers.arxiv_2412_08277.compSimplex_sum_remTime_sq`,
  `Papers.arxiv_2412_08277.compSimplex_card_remTime_zero`.
- `Papers.arxiv_2412_08277.blockCount`, `Papers.arxiv_2412_08277.blockMeasure`,
  `Papers.arxiv_2412_08277.blockMeasure_singleton`,
  `Papers.arxiv_2412_08277.hasLaw_blockCount_binomial`,
  `Papers.arxiv_2412_08277.blockMeasure_blockCount_eq`,
  `Papers.arxiv_2412_08277.prod_blockMeasure_blockCount_eq`,
  `Papers.arxiv_2412_08277.blockEquivComp`,
  `Papers.arxiv_2412_08277.sum_blockMeasure_comp`,
  `Papers.arxiv_2412_08277.condProb_blockEquivComp_eq`.

## Source correspondence

- `main.tex` (`arXiv:2412.08277v1`):
  - Section 3.1, `\eqref{2}` (Eq. (3)): `blockMeasure_blockCount_eq`,
    `prod_blockMeasure_blockCount_eq`, `hasLaw_blockCount_binomial`.
  - Section 3.2, Lemma 1 (`\label{ol1}`, Eqs. (6)–(10)) and Appendices A–C:
    - Eq. (6): `compSimplex_card`, `nestedCompSum_tail_one`.
    - Eq. (7) (`\label{lemma1}`, Appendix A): `compSimplex_sum_coord`, `compSimplex_sum_coord_nat`.
    - Eq. (8) (`\label{lemma2}`, Appendix B): `compSimplex_sum_sq`, `compSimplex_sum_sq_alt`.
    - Eq. (9) (`\label{lemma3}`, Appendix C): `compSimplex_sum_mul`, `compSimplex_sum_mul_nat`.
    - Eq. (10): `upperLimit`.
  - Section 3.2, Eq. (15) / line (498) and conditional expectations of `(X_1, ..., X_n, X_{n+1})`:
    `blockEquivComp`, `sum_blockMeasure_comp`, `condProb_blockEquivComp_eq`,
    `condExp_blockEquivComp_eq`, `compSimplex_sum_remTime`, `compSimplex_sum_last_mul_remTime`,
    `compSimplex_sum_remTime_sq`, `compSimplex_card_remTime_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2412_08277

/-! ### Bounded-sum positive integer compositions and nested sums -/

/-- The finite set of `n`-tuples of positive integers whose sum is at most `T`. -/
def compSimplex (n T : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 T).filter fun x ↦ ∑ i, x i ≤ T

/-- Definitional unfolding of `compSimplex`. -/
theorem compSimplex_def (n T : ℕ) :
    compSimplex n T =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 T).filter fun x ↦ ∑ i, x i ≤ T :=
  rfl

/-- Membership characterization for `compSimplex n T`. -/
@[simp, grind =]
theorem mem_compSimplex {n T : ℕ} {x : Fin n → ℕ} :
    x ∈ compSimplex n T ↔ (∀ i, 1 ≤ x i) ∧ ∑ i, x i ≤ T := by
  simp only [compSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ⟨h1 i, ?_⟩, h2⟩⟩
  exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) h2

/-- The unique `0`-tuple composition in `compSimplex 0 T` is `Fin.elim0`. -/
@[simp]
theorem compSimplex_zero (T : ℕ) : compSimplex 0 T = {Fin.elim0} := by
  ext x
  simp only [mem_compSimplex, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le, and_true,
    Finset.mem_singleton]
  exact ⟨fun _ ↦ Subsingleton.elim x Fin.elim0, fun _ i ↦ Fin.elim0 i⟩

/-- When `T < n`, there are no `n`-tuples of positive integers summing to at most `T`. -/
theorem compSimplex_eq_empty_of_lt {n T : ℕ} (h : T < n) : compSimplex n T = ∅ := by
  ext x
  simp only [mem_compSimplex, Finset.notMem_empty, iff_false, not_and, not_le]
  intro hx
  have hsum : n ≤ ∑ i : Fin n, x i := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, x i := Finset.sum_le_sum fun i _ ↦ hx i
  omega

/-- Each coordinate of a tuple in `compSimplex n T` is at most `T`. -/
theorem le_of_mem_compSimplex {n T : ℕ} {x : Fin n → ℕ} (hx : x ∈ compSimplex n T)
    (i : Fin n) : x i ≤ T := by
  rw [mem_compSimplex] at hx
  exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hx.2

/-- Remaining time slots in a period of length `T` after `n` service intervals `x`. -/
def remTime (T : ℕ) {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  T - ∑ i, x i

/-- Definitional unfolding of `remTime`. -/
@[simp]
theorem remTime_def (T : ℕ) {n : ℕ} (x : Fin n → ℕ) : remTime T x = T - ∑ i, x i :=
  rfl

/-- For `x ∈ compSimplex n T`, the coordinate sum plus `remTime T x` equals `T`. -/
theorem sum_add_remTime {n T : ℕ} {x : Fin n → ℕ} (hx : x ∈ compSimplex n T) :
    (∑ i, x i) + remTime T x = T :=
  Nat.add_sub_of_le (mem_compSimplex.mp hx).2

/-- Upper summation limit for the `i`-th positive integer variable given prefix `x`. -/
def upperLimit (n T i : ℕ) (x : Fin (i - 1) → ℕ) : ℕ :=
  T - (n - i) - ∑ l, x l

/-- Definitional unfolding of `upperLimit`. -/
theorem upperLimit_def (n T i : ℕ) (x : Fin (i - 1) → ℕ) :
    upperLimit n T i x = T - (n - i) - ∑ l, x l :=
  rfl

/-- Nested `n`-fold summation of a real-valued function over positive integer compositions of sum at
most `T`. -/
def nestedCompSum : (n : ℕ) → ℕ → ((Fin n → ℕ) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | n + 1, T, f =>
    ∑ x ∈ Finset.Icc 1 (T - n), nestedCompSum n (T - x) fun y ↦ f (Fin.cons x y)

/-- Base case `n = 0` of `nestedCompSum`. -/
@[simp]
theorem nestedCompSum_zero (T : ℕ) (f : (Fin 0 → ℕ) → ℝ) :
    nestedCompSum 0 T f = f Fin.elim0 :=
  rfl

/-- Inductive step `n + 1` of `nestedCompSum`. -/
theorem nestedCompSum_succ (n T : ℕ) (f : (Fin (n + 1) → ℕ) → ℝ) :
    nestedCompSum (n + 1) T f =
      ∑ x ∈ Finset.Icc 1 (T - n), nestedCompSum n (T - x) fun y ↦ f (Fin.cons x y) :=
  rfl

private def nestedCompSumNat : (n : ℕ) → ℕ → ((Fin n → ℕ) → ℕ) → ℕ
  | 0, _, f => f Fin.elim0
  | n + 1, T, f =>
    ∑ x ∈ Finset.Icc 1 (T - n), nestedCompSumNat n (T - x) fun y ↦ f (Fin.cons x y)

private lemma compSimplex_succ_eq_biUnion (n T : ℕ) :
    compSimplex (n + 1) T =
      (Finset.Icc 1 (T - n)).biUnion fun x ↦ (compSimplex n (T - x)).image (Fin.cons x) := by
  ext z
  simp only [mem_compSimplex, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨hz1, hzsum⟩
    have htail : n ≤ ∑ i : Fin n, z i.succ := by
      calc n = ∑ _i : Fin n, 1 := by simp
        _ ≤ ∑ i : Fin n, z i.succ := Finset.sum_le_sum fun i _ ↦ hz1 i.succ
    rw [Fin.sum_univ_succ] at hzsum
    have htail_eq : ∑ i : Fin n, Fin.tail z i = ∑ i : Fin n, z i.succ := rfl
    refine ⟨z 0, ⟨hz1 0, by omega⟩, Fin.tail z, ⟨fun i ↦ hz1 i.succ, by omega⟩,
      Fin.cons_self_tail z⟩
  · rintro ⟨x, ⟨hx1, hxT⟩, y, ⟨hy1, hysum⟩, rfl⟩
    refine ⟨Fin.cases hx1 hy1, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

private lemma sum_compSimplex_succ {M : Type*} [AddCommMonoid M] (n T : ℕ)
    (f : (Fin (n + 1) → ℕ) → M) :
    ∑ z ∈ compSimplex (n + 1) T, f z =
      ∑ x ∈ Finset.Icc 1 (T - n), ∑ y ∈ compSimplex n (T - x), f (Fin.cons x y) := by
  rw [compSimplex_succ_eq_biUnion, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun x _ ↦
      Finset.sum_image fun y₁ _ y₂ _ h ↦ Fin.cons_right_injective (α := fun _ ↦ ℕ) x h
  · intro x₁ _ x₂ _ hne
    refine Finset.disjoint_left.mpr fun z h₁ h₂ ↦ ?_
    rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩
    exact hne (congrArg (· 0) h).symm

/-- Equivalence between the iterated nested sum `nestedCompSum n T f` and the sum over
`compSimplex n T`. -/
theorem nestedCompSum_eq_sum_compSimplex (n T : ℕ) (f : (Fin n → ℕ) → ℝ) :
    nestedCompSum n T f = ∑ x ∈ compSimplex n T, f x := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    rw [nestedCompSum_succ, sum_compSimplex_succ]
    exact Finset.sum_congr rfl fun x _ ↦ ih (T - x) _

private lemma nestedCompSumNat_eq_sum_compSimplex (n T : ℕ) (f : (Fin n → ℕ) → ℕ) :
    nestedCompSumNat n T f = ∑ x ∈ compSimplex n T, f x := by
  induction n generalizing T with
  | zero => simp [nestedCompSumNat]
  | succ n ih =>
    rw [nestedCompSumNat, sum_compSimplex_succ]
    exact Finset.sum_congr rfl fun x _ ↦ ih (T - x) _

private lemma nestedCompSum_cast {a b : ℕ} (h : a = b) (T : ℕ) (f : (Fin a → ℕ) → ℝ) :
    nestedCompSum a T f = nestedCompSum b T fun y ↦ f fun i ↦ y (Fin.cast h i) := by
  subst h
  rfl

private lemma fin_cons_append {k m : ℕ} (a : ℕ) (x : Fin k → ℕ) (y : Fin m → ℕ)
    (i : Fin (k + 1 + m)) :
    Fin.cons (α := fun _ ↦ ℕ) a (Fin.append x y) (Fin.cast (Nat.succ_add k m) i) =
      Fin.append (Fin.cons a x) y i := by
  refine Fin.addCases (fun u ↦ ?_) (fun v ↦ ?_) i
  · refine Fin.cases ?_ (fun r ↦ ?_) u
    · have hc : Fin.cast (Nat.succ_add k m) (Fin.castAdd m (0 : Fin (k + 1))) = 0 := by
        ext; simp
      rw [hc, Fin.cons_zero, Fin.append_left, Fin.cons_zero]
    · have hc : Fin.cast (Nat.succ_add k m) (Fin.castAdd m r.succ) = (Fin.castAdd m r).succ := by
        ext; simp
      rw [hc]
      change Fin.cons (α := fun _ ↦ ℕ) a (Fin.append x y) (Fin.castAdd m r).succ =
        Fin.append (Fin.cons a x) y (Fin.castAdd m r.succ)
      rw [Fin.cons_succ, Fin.append_left, Fin.append_left, Fin.cons_succ]
  · have hc : Fin.cast (Nat.succ_add k m) (Fin.natAdd (k + 1) v) = (Fin.natAdd k v).succ := by
      ext; simp; omega
    rw [hc]
    change Fin.cons (α := fun _ ↦ ℕ) a (Fin.append x y) (Fin.natAdd k v).succ =
      Fin.append (Fin.cons a x) y (Fin.natAdd (k + 1) v)
    rw [Fin.cons_succ, Fin.append_right, Fin.append_right]

/-- Splitting a `(k + m)`-fold nested composition sum into an outer `k`-fold sum with budget
`T - m` and an inner `m`-fold sum with budget `T - ∑ l, x l`. -/
theorem nestedCompSum_split (k m T : ℕ) (f : (Fin (k + m) → ℕ) → ℝ) :
    nestedCompSum (k + m) T f =
      nestedCompSum k (T - m) fun x ↦
        nestedCompSum m (T - ∑ l, x l) fun y ↦ f (Fin.append x y) := by
  induction k generalizing T with
  | zero =>
    simp only [nestedCompSum_zero, Finset.univ_eq_empty, Finset.sum_empty, Nat.sub_zero]
    rw [nestedCompSum_cast (Nat.zero_add m)]
    congr 1; ext y; congr 1; ext i
    refine Fin.addCases (fun u ↦ Fin.elim0 u) (fun v ↦ ?_) i
    rw [Fin.append_right]
    congr 1; ext; simp
  | succ k ih =>
    rw [nestedCompSum_cast (Nat.succ_add k m), nestedCompSum_succ, nestedCompSum_succ]
    have hsub : T - (k + m) = (T - m) - k := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ih (T - a)]
    have hsub2 : (T - a) - m = (T - m) - a := by omega
    rw [hsub2]
    congr 1; ext x
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hsub4 : T - a - ∑ l, x l = T - (a + ∑ l, x l) := by omega
    rw [hsub4]
    congr 1; ext y; congr 1; ext i
    exact fin_cons_append a x y i

private lemma sum_Icc_one_choose_sub (m rem : ℕ) :
    ∑ a ∈ Finset.Icc 1 (rem - m), Nat.choose (rem - a) m = Nat.choose rem (m + 1) := by
  rcases le_or_gt rem m with h | h
  · rw [Nat.sub_eq_zero_of_le h, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
      Nat.choose_eq_zero_of_lt (by omega)]
  · have hbij : ∑ a ∈ Finset.Icc 1 (rem - m), Nat.choose (rem - a) m =
        ∑ u ∈ Finset.Icc m (rem - 1), Nat.choose u m := by
      refine Finset.sum_nbij' (fun a ↦ rem - a) (fun u ↦ rem - u)
        (fun a ha ↦ ?_) (fun u hu ↦ ?_) (fun a ha ↦ ?_) (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at ha ⊢; omega
      · rw [Finset.mem_Icc] at hu ⊢; omega
      · rw [Finset.mem_Icc] at ha; omega
      · rw [Finset.mem_Icc] at hu; omega
    rw [hbij, Nat.sum_Icc_choose (rem - 1) m, Nat.sub_add_cancel (by omega)]

/-- The `k`-fold nested sum of `1` with budget `rem` equals `Nat.choose rem k`. -/
theorem nestedCompSum_const_one (k rem : ℕ) :
    nestedCompSum k rem (fun _ ↦ 1) = (Nat.choose rem k : ℝ) := by
  induction k generalizing rem with
  | zero => simp
  | succ k ih =>
    rw [nestedCompSum_succ]
    simp_rw [ih]
    rw [← Nat.cast_sum, sum_Icc_one_choose_sub]

/-- Tail sum identity for `1 ≤ i ≤ n`: the remaining `(n - i + 1)`-fold nested sum of `1`
with upper limit `b_i = upperLimit n T i x` equals `Nat.choose (b_i + n - i) (n - i + 1)`. -/
theorem nestedCompSum_tail_one {n T i : ℕ} (_hi : 1 ≤ i) (_hin : i ≤ n)
    (x : Fin (i - 1) → ℕ) :
    nestedCompSum (n - i + 1) (T - ∑ l, x l) (fun _ ↦ 1) =
      (Nat.choose (upperLimit n T i x + n - i) (n - i + 1) : ℝ) := by
  rw [nestedCompSum_const_one, upperLimit_def]
  congr 1
  rcases le_or_gt (n - i) (T - ∑ l, x l) with h | h
  · congr 1
    omega
  · have hzero : T - (n - i) - ∑ l, x l + n - i = n - i := by omega
    rw [hzero, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

/-! ### Exact-sum compositions, permutation symmetry, and composition moments -/

private def exactComp (m S : ℕ) : Finset (Fin m → ℕ) :=
  (compSimplex m S).filter fun y ↦ ∑ j, y j = S

private lemma mem_exactComp {m S : ℕ} {y : Fin m → ℕ} :
    y ∈ exactComp m S ↔ (∀ j, 1 ≤ y j) ∧ ∑ j, y j = S := by
  simp only [exactComp, Finset.mem_filter, mem_compSimplex]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩⟩

private def snocRem (n T : ℕ) (x : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc x (remTime T x + 1)

private lemma sum_compSimplex_eq_sum_exactComp {M : Type*} [AddCommMonoid M] (n T : ℕ)
    (g : (Fin (n + 1) → ℕ) → M) :
    ∑ x ∈ compSimplex n T, g (snocRem n T x) = ∑ y ∈ exactComp (n + 1) (T + 1), g y := by
  refine Finset.sum_nbij' (snocRem n T) Fin.init ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    rw [mem_compSimplex] at hx
    rw [mem_exactComp]
    refine ⟨Fin.lastCases (by simp [snocRem]) (fun i ↦ by simpa [snocRem] using hx.1 i), ?_⟩
    simp only [snocRem, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, remTime_def]
    omega
  · intro y hy
    rw [mem_exactComp] at hy
    rw [mem_compSimplex]
    refine ⟨fun i ↦ hy.1 i.castSucc, ?_⟩
    have hsum := hy.2
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast : 1 ≤ y (Fin.last n) := hy.1 (Fin.last n)
    have hinit : ∑ i : Fin n, Fin.init y i = ∑ i : Fin n, y i.castSucc := rfl
    omega
  · intro x _; ext i; simp [snocRem]
  · intro y hy
    rw [mem_exactComp] at hy
    have hsum := hy.2
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast : 1 ≤ y (Fin.last n) := hy.1 (Fin.last n)
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [snocRem, Fin.snoc_last, remTime_def, Fin.init_def]
      omega
    · simp only [snocRem, Fin.snoc_castSucc, Fin.init_def]

private lemma sum_exactComp_perm {M : Type*} [AddCommMonoid M] (m S : ℕ)
    (τ : Equiv.Perm (Fin m)) (g : (Fin m → ℕ) → M) :
    ∑ y ∈ exactComp m S, g (fun j ↦ y (τ j)) = ∑ y ∈ exactComp m S, g y := by
  refine Finset.sum_nbij' (fun y j ↦ y (τ j)) (fun y j ↦ y (τ⁻¹ j))
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y _ ↦ by ext j; simp) (fun y _ ↦ by ext j; simp)
    (fun _ _ ↦ rfl)
  · rw [mem_exactComp] at hy ⊢
    exact ⟨fun j ↦ hy.1 (τ j), (Equiv.sum_comp τ y).trans hy.2⟩
  · rw [mem_exactComp] at hy ⊢
    exact ⟨fun j ↦ hy.1 (τ⁻¹ j), (Equiv.sum_comp τ⁻¹ y).trans hy.2⟩

private lemma sum_exactComp_coord_eq {M : Type*} [AddCommMonoid M] (m S : ℕ)
    (f : ℕ → M) (j k : Fin m) :
    ∑ y ∈ exactComp m S, f (y j) = ∑ y ∈ exactComp m S, f (y k) := by
  simpa using (sum_exactComp_perm m S (Equiv.swap j k) (fun y ↦ f (y j))).symm

private lemma sum_exactComp_mul_eq (m S : ℕ) {j₁ k₁ j₂ k₂ : Fin m}
    (h₁ : j₁ ≠ k₁) (h₂ : j₂ ≠ k₂) :
    ∑ y ∈ exactComp m S, y j₁ * y k₁ = ∑ y ∈ exactComp m S, y j₂ * y k₂ := by
  have hm : 1 < m := by
    by_contra hm
    have hsub : Subsingleton (Fin m) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    exact h₁ (Subsingleton.elim j₁ k₁)
  let z0 : Fin m := ⟨0, by omega⟩
  let z1 : Fin m := ⟨1, hm⟩
  have hz01 : z0 ≠ z1 := fun h ↦ by simp [z0, z1] at h
  suffices h : ∀ j k : Fin m, j ≠ k →
      ∑ y ∈ exactComp m S, y j * y k = ∑ y ∈ exactComp m S, y z0 * y z1 from
    (h j₁ k₁ h₁).trans (h j₂ k₂ h₂).symm
  intro j k hjk
  let τ₁ : Equiv.Perm (Fin m) := Equiv.swap z0 j
  have hne0 : τ₁.symm k ≠ z0 := by
    intro heq
    apply hjk
    calc j = τ₁ z0 := (Equiv.swap_apply_left z0 j).symm
      _ = τ₁ (τ₁.symm k) := by rw [heq]
      _ = k := τ₁.apply_symm_apply k
  let τ : Equiv.Perm (Fin m) := τ₁ * Equiv.swap z1 (τ₁.symm k)
  have hτ0 : τ z0 = j := by
    change τ₁ ((Equiv.swap z1 (τ₁.symm k)) z0) = j
    rw [Equiv.swap_apply_of_ne_of_ne hz01 hne0.symm, Equiv.swap_apply_left]
  have hτ1 : τ z1 = k := by
    change τ₁ ((Equiv.swap z1 (τ₁.symm k)) z1) = k
    rw [Equiv.swap_apply_left, τ₁.apply_symm_apply]
  simpa [hτ0, hτ1] using sum_exactComp_perm m S τ (fun y ↦ y z0 * y z1)

private lemma mul_choose_add_one (a b : ℕ) :
    (b + 1) * Nat.choose (a + 1) (b + 1) = (a + 1) * Nat.choose a b := by
  rw [mul_comm, Nat.add_one_mul_choose_eq, mul_comm]

private lemma mul_mul_choose_add_two (a b : ℕ) :
    (b + 1) * (b + 2) * Nat.choose (a + 2) (b + 2) = (a + 2) * (a + 1) * Nat.choose a b := by
  calc (b + 1) * (b + 2) * Nat.choose (a + 2) (b + 2)
      = (b + 1) * ((b + 2) * Nat.choose (a + 2) (b + 2)) := by ring
    _ = (b + 1) * ((a + 2) * Nat.choose (a + 1) (b + 1)) := by rw [mul_choose_add_one]
    _ = (a + 2) * ((b + 1) * Nat.choose (a + 1) (b + 1)) := by ring
    _ = (a + 2) * ((a + 1) * Nat.choose a b) := by rw [mul_choose_add_one]
    _ = (a + 2) * (a + 1) * Nat.choose a b := by ring

private lemma mul_mul_choose_add_one (a b : ℕ) :
    (b + 1) * (b + 2) * Nat.choose (a + 1) (b + 1) = (b + 2) * (a + 1) * Nat.choose a b := by
  calc (b + 1) * (b + 2) * Nat.choose (a + 1) (b + 1)
      = (b + 2) * ((b + 1) * Nat.choose (a + 1) (b + 1)) := by ring
    _ = (b + 2) * ((a + 1) * Nat.choose a b) := by rw [mul_choose_add_one]
    _ = (b + 2) * (a + 1) * Nat.choose a b := by ring

/-- Cardinality of `compSimplex n T`: there are `Nat.choose T n` bounded compositions. -/
theorem compSimplex_card (n T : ℕ) : (compSimplex n T).card = Nat.choose T n := by
  have h := nestedCompSumNat_eq_sum_compSimplex n T (fun _ ↦ 1)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [← h]
  clear h
  induction n generalizing T with
  | zero => simp [nestedCompSumNat]
  | succ n ih =>
    rw [nestedCompSumNat, Finset.sum_congr rfl fun x _ ↦ ih (T - x)]
    exact sum_Icc_one_choose_sub n T

private lemma exactComp_succ_card (n T : ℕ) :
    (exactComp (n + 1) (T + 1)).card = Nat.choose T n := by
  have h := sum_compSimplex_eq_sum_exactComp n T (fun _ ↦ (1 : ℕ))
  rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    compSimplex_card] at h
  exact h.symm

private lemma sum_exactComp_coord (m S : ℕ) (j : Fin (m + 1)) :
    ∑ y ∈ exactComp (m + 1) (S + 1), y j = Nat.choose (S + 1) (m + 1) := by
  have hmul : (m + 1) * ∑ y ∈ exactComp (m + 1) (S + 1), y j =
      (m + 1) * Nat.choose (S + 1) (m + 1) := by
    calc (m + 1) * ∑ y ∈ exactComp (m + 1) (S + 1), y j
        = ∑ _k : Fin (m + 1), ∑ y ∈ exactComp (m + 1) (S + 1), y j := by simp
      _ = ∑ k : Fin (m + 1), ∑ y ∈ exactComp (m + 1) (S + 1), y k :=
          Finset.sum_congr rfl fun k _ ↦ sum_exactComp_coord_eq (m + 1) (S + 1) id j k
      _ = ∑ y ∈ exactComp (m + 1) (S + 1), ∑ k : Fin (m + 1), y k := Finset.sum_comm
      _ = ∑ _y ∈ exactComp (m + 1) (S + 1), (S + 1) :=
          Finset.sum_congr rfl fun y hy ↦ (mem_exactComp.mp hy).2
      _ = (S + 1) * Nat.choose S m := by
          rw [Finset.sum_const, smul_eq_mul, exactComp_succ_card, mul_comm]
      _ = (m + 1) * Nat.choose (S + 1) (m + 1) := (mul_choose_add_one S m).symm
  exact Nat.mul_left_cancel (Nat.succ_pos m) hmul

/-- First coordinate sum over `compSimplex n T` in `ℕ`. -/
theorem compSimplex_sum_coord_nat (n T : ℕ) (i : Fin n) :
    ∑ x ∈ compSimplex n T, x i = Nat.choose (T + 1) (n + 1) := by
  have h := sum_compSimplex_eq_sum_exactComp n T (fun y ↦ y i.castSucc)
  simpa [snocRem, sum_exactComp_coord] using h

/-- First coordinate sum over `compSimplex n T` in `ℝ`. -/
theorem compSimplex_sum_coord (n T : ℕ) (i : Fin n) :
    ∑ x ∈ compSimplex n T, (x i : ℝ) = (Nat.choose (T + 1) (n + 1) : ℝ) := by
  exact_mod_cast compSimplex_sum_coord_nat n T i

private lemma sum_Icc_sub_add_one_mul_choose (k M : ℕ) :
    ∑ u ∈ Finset.Icc k M, (M + 1 - u) * Nat.choose u k = Nat.choose (M + 2) (k + 2) := by
  rcases lt_or_ge M k with h | h
  · rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
  · have h1 : Nat.choose (M + 2) (k + 2) =
        ∑ w ∈ Finset.Icc k M, Nat.choose (w + 1) (k + 1) := by
      rw [← Nat.sum_Icc_choose (M + 1) (k + 1)]
      refine Finset.sum_nbij' (fun v ↦ v - 1) (fun w ↦ w + 1)
        (fun v hv ↦ ?_) (fun w hw ↦ ?_) (fun v hv ↦ ?_) (fun _ _ ↦ rfl) (fun v hv ↦ ?_)
      · rw [Finset.mem_Icc] at hv ⊢; omega
      · rw [Finset.mem_Icc] at hw ⊢; omega
      · rw [Finset.mem_Icc] at hv; omega
      · rw [Finset.mem_Icc] at hv; rw [Nat.sub_add_cancel (by omega)]
    rw [h1]
    have h2 : ∑ w ∈ Finset.Icc k M, Nat.choose (w + 1) (k + 1) =
        ∑ w ∈ Finset.Icc k M, ∑ u ∈ Finset.Icc k w, Nat.choose u k :=
      Finset.sum_congr rfl fun w _ ↦ (Nat.sum_Icc_choose w k).symm
    rw [h2]
    have hswap : (∑ w ∈ Finset.Icc k M, ∑ u ∈ Finset.Icc k w, Nat.choose u k) =
        ∑ u ∈ Finset.Icc k M, ∑ _w ∈ Finset.Icc u M, Nat.choose u k := by
      refine Finset.sum_comm' fun w u ↦ ?_
      simp only [Finset.mem_Icc]
      omega
    rw [hswap]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]

private lemma two_mul_sum_Icc_one (d : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 d, j = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Finset.insert_right_Ico (by omega), Finset.sum_insert (by simp),
      Finset.Ico_add_one_right_eq_Icc, mul_add, ih]
    ring

private lemma sum_Icc_sub_add_one_mul_add_two_mul_choose (k M : ℕ) :
    ∑ u ∈ Finset.Icc k M, (M + 1 - u) * (M + 2 - u) * Nat.choose u k =
      2 * Nat.choose (M + 3) (k + 3) := by
  rcases lt_or_ge M k with h | h
  · rw [Finset.Icc_eq_empty_of_lt h, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega),
      mul_zero]
  · have h1 := sum_Icc_sub_add_one_mul_choose (k + 1) (M + 1)
    have hshift : ∑ v ∈ Finset.Icc (k + 1) (M + 1), (M + 2 - v) * Nat.choose v (k + 1) =
        ∑ w ∈ Finset.Icc k M, (M + 1 - w) * Nat.choose (w + 1) (k + 1) := by
      refine Finset.sum_nbij' (fun v ↦ v - 1) (fun w ↦ w + 1)
        (fun v hv ↦ ?_) (fun w hw ↦ ?_) (fun v hv ↦ ?_) (fun _ _ ↦ rfl) (fun v hv ↦ ?_)
      · rw [Finset.mem_Icc] at hv ⊢; omega
      · rw [Finset.mem_Icc] at hw ⊢; omega
      · rw [Finset.mem_Icc] at hv; omega
      · rw [Finset.mem_Icc] at hv; rw [Nat.sub_add_cancel (by omega)]; congr 1; omega
    rw [hshift] at h1
    have h2 : ∑ w ∈ Finset.Icc k M, (M + 1 - w) * Nat.choose (w + 1) (k + 1) =
        ∑ w ∈ Finset.Icc k M, ∑ u ∈ Finset.Icc k w, (M + 1 - w) * Nat.choose u k := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Nat.sum_Icc_choose w k, Finset.mul_sum]
    rw [h2] at h1
    have hswap : (∑ w ∈ Finset.Icc k M, ∑ u ∈ Finset.Icc k w, (M + 1 - w) * Nat.choose u k) =
        ∑ u ∈ Finset.Icc k M, (∑ w ∈ Finset.Icc u M, (M + 1 - w)) * Nat.choose u k := by
      have hcomm : (∑ w ∈ Finset.Icc k M, ∑ u ∈ Finset.Icc k w, (M + 1 - w) * Nat.choose u k) =
          ∑ u ∈ Finset.Icc k M, ∑ w ∈ Finset.Icc u M, (M + 1 - w) * Nat.choose u k := by
        refine Finset.sum_comm' fun w u ↦ ?_
        simp only [Finset.mem_Icc]
        omega
      rw [hcomm]
      refine Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hswap] at h1
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_Icc] at hu
    have hinner : 2 * ∑ w ∈ Finset.Icc u M, (M + 1 - w) = (M + 1 - u) * (M + 2 - u) := by
      have hreidx : ∑ w ∈ Finset.Icc u M, (M + 1 - w) =
          ∑ j ∈ Finset.Icc 1 (M + 1 - u), j := by
        refine Finset.sum_nbij' (fun w ↦ M + 1 - w) (fun j ↦ M + 1 - j)
          (fun w hw ↦ ?_) (fun j hj ↦ ?_) (fun w hw ↦ ?_) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Icc] at hw ⊢; omega
        · rw [Finset.mem_Icc] at hj ⊢; omega
        · rw [Finset.mem_Icc] at hw; omega
        · rw [Finset.mem_Icc] at hj; omega
      rw [hreidx, two_mul_sum_Icc_one]
      congr 1
      omega
    calc (M + 1 - u) * (M + 2 - u) * Nat.choose u k
        = (2 * ∑ w ∈ Finset.Icc u M, (M + 1 - w)) * Nat.choose u k := by rw [hinner]
      _ = 2 * ((∑ w ∈ Finset.Icc u M, (M + 1 - w)) * Nat.choose u k) := by ring

private lemma exactComp_succ_eq_biUnion (m S : ℕ) :
    exactComp (m + 1) (S + 1) =
      (Finset.Icc 1 (S + 1 - m)).biUnion fun a ↦
        (exactComp m (S + 1 - a)).image (Fin.cons a) := by
  ext y
  simp only [mem_exactComp, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨hy1, hysum⟩
    have htail : m ≤ ∑ i : Fin m, y i.succ := by
      calc m = ∑ _i : Fin m, 1 := by simp
        _ ≤ ∑ i : Fin m, y i.succ := Finset.sum_le_sum fun i _ ↦ hy1 i.succ
    rw [Fin.sum_univ_succ] at hysum
    have htail_eq : ∑ i : Fin m, Fin.tail y i = ∑ i : Fin m, y i.succ := rfl
    refine ⟨y 0, ⟨hy1 0, by omega⟩, Fin.tail y, ⟨fun i ↦ hy1 i.succ, by omega⟩,
      Fin.cons_self_tail y⟩
  · rintro ⟨a, ⟨ha1, haS⟩, z, ⟨hz1, hzsum⟩, rfl⟩
    refine ⟨Fin.cases ha1 hz1, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

private lemma sum_exactComp_sq_add_choose (m S : ℕ) (j : Fin (m + 1)) :
    (∑ y ∈ exactComp (m + 1) (S + 1), y j ^ 2) + Nat.choose (S + 1) (m + 1) =
      2 * Nat.choose (S + 2) (m + 2) := by
  rw [sum_exactComp_coord_eq (m + 1) (S + 1) (fun x ↦ x ^ 2) j 0]
  cases m with
  | zero =>
    have hex : exactComp 1 (S + 1) = {fun _ ↦ S + 1} := by
      ext y
      simp only [mem_exactComp, Fin.forall_fin_one, Fin.sum_univ_one, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ funext fun i ↦ Fin.fin_one_eq_zero i ▸ h, fun h ↦ by simp [h]⟩
    rw [hex, Finset.sum_singleton, Nat.choose_one_right]
    have hch2 : 2 * Nat.choose (S + 2) 2 = (S + 2) * (S + 1) := by
      rw [Nat.choose_two_right]
      have hdiv : 2 ∣ (S + 2) * (S + 1) := by
        rcases Nat.even_or_odd S with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
        · exact ⟨(2 * r + 3) * (r + 1), by ring⟩
      exact Nat.mul_div_cancel' hdiv
    rw [hch2]
    ring
  | succ k =>
    rcases lt_or_ge S (k + 1) with hS | hS
    · have hex : exactComp (k + 2) (S + 1) = ∅ := by
        ext y
        simp only [mem_exactComp, Finset.notMem_empty, iff_false, not_and]
        intro hy1 hysum
        have hsum : k + 2 ≤ ∑ i : Fin (k + 2), y i := by
          calc k + 2 = ∑ _i : Fin (k + 2), 1 := by simp
            _ ≤ ∑ i : Fin (k + 2), y i := Finset.sum_le_sum fun i _ ↦ hy1 i
        omega
      rw [hex, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega),
        Nat.choose_eq_zero_of_lt (by omega)]
    · have hdecomp : ∑ y ∈ exactComp (k + 2) (S + 1), y 0 ^ 2 =
          ∑ a ∈ Finset.Icc 1 (S - k), a ^ 2 * Nat.choose (S - a) k := by
        have hsub : S + 1 - (k + 1) = S - k := by omega
        rw [exactComp_succ_eq_biUnion (k + 1) S, hsub, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.mem_Icc] at ha
          rw [Finset.sum_image fun y₁ _ y₂ _ h ↦
            Fin.cons_right_injective (α := fun _ ↦ ℕ) a h]
          have hS1a : S + 1 - a = (S - a) + 1 := by omega
          simp [Finset.sum_const, smul_eq_mul, hS1a, exactComp_succ_card, mul_comm]
        · intro a₁ _ a₂ _ hne
          refine Finset.disjoint_left.mpr fun y h₁ h₂ ↦ ?_
          rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩
          exact hne (congrArg (· 0) h).symm
      have hreidx : ∑ a ∈ Finset.Icc 1 (S - k), a ^ 2 * Nat.choose (S - a) k =
          ∑ u ∈ Finset.Icc k (S - 1), ((S - 1) + 1 - u) ^ 2 * Nat.choose u k := by
        refine Finset.sum_nbij' (fun a ↦ S - a) (fun u ↦ S - u)
          (fun a ha ↦ ?_) (fun u hu ↦ ?_) (fun a ha ↦ ?_) (fun u hu ↦ ?_) (fun a ha ↦ ?_)
        · rw [Finset.mem_Icc] at ha ⊢; omega
        · rw [Finset.mem_Icc] at hu ⊢; omega
        · rw [Finset.mem_Icc] at ha; omega
        · rw [Finset.mem_Icc] at hu; omega
        · rw [Finset.mem_Icc] at ha; congr 2; omega
      rw [hdecomp, hreidx]
      have hlin := sum_Icc_sub_add_one_mul_choose k (S - 1)
      have hquad := sum_Icc_sub_add_one_mul_add_two_mul_choose k (S - 1)
      have hS1 : (S - 1) + 2 = S + 1 := by omega
      have hS2 : (S - 1) + 3 = S + 2 := by omega
      rw [hS1] at hlin
      rw [hS2] at hquad
      rw [← hlin, ← Finset.sum_add_distrib, ← hquad]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_Icc] at hu
      have h2 : (S - 1) + 2 - u = ((S - 1) + 1 - u) + 1 := by omega
      rw [h2]
      ring

private lemma sum_exactComp_sq (m S : ℕ) (j : Fin (m + 1)) :
    ∑ y ∈ exactComp (m + 1) (S + 1), y j ^ 2 =
      Nat.choose (S + 2) (m + 2) + Nat.choose (S + 1) (m + 2) := by
  have h := sum_exactComp_sq_add_choose m S j
  have hpascal : Nat.choose (S + 2) (m + 2) =
      Nat.choose (S + 1) (m + 1) + Nat.choose (S + 1) (m + 2) :=
    Nat.choose_succ_succ (S + 1) (m + 1)
  omega

/-- Second coordinate sum over `compSimplex n T` in `ℕ`. -/
theorem compSimplex_sum_sq_nat (n T : ℕ) (i : Fin n) :
    ∑ x ∈ compSimplex n T, x i ^ 2 =
      Nat.choose (T + 2) (n + 2) + Nat.choose (T + 1) (n + 2) := by
  have h := sum_compSimplex_eq_sum_exactComp n T (fun y ↦ y i.castSucc ^ 2)
  simpa [snocRem, sum_exactComp_sq] using h

/-- Second coordinate sum over `compSimplex n T` in `ℝ`. -/
theorem compSimplex_sum_sq (n T : ℕ) (i : Fin n) :
    ∑ x ∈ compSimplex n T, (x i : ℝ) ^ 2 =
      (Nat.choose (T + 2) (n + 2) + Nat.choose (T + 1) (n + 2) : ℝ) := by
  exact_mod_cast compSimplex_sum_sq_nat n T i

/-- Alternative form of the second coordinate sum over `compSimplex n T` in `ℕ`. -/
theorem compSimplex_sum_sq_alt_nat (n T : ℕ) (i : Fin n) :
    ∑ x ∈ compSimplex n T, x i ^ 2 =
      Nat.choose (T + 1) (n + 1) + 2 * Nat.choose (T + 1) (n + 2) := by
  rw [compSimplex_sum_sq_nat, Nat.choose_succ_succ (T + 1) (n + 1)]
  ring

/-- Alternative form of the second coordinate sum over `compSimplex n T` in `ℝ`. -/
theorem compSimplex_sum_sq_alt (n T : ℕ) (i : Fin n) :
    ∑ x ∈ compSimplex n T, (x i : ℝ) ^ 2 =
      (Nat.choose (T + 1) (n + 1) + 2 * Nat.choose (T + 1) (n + 2) : ℝ) := by
  exact_mod_cast compSimplex_sum_sq_alt_nat n T i

private lemma sum_exactComp_mul {m : ℕ} (hm : 1 ≤ m) (S : ℕ) {j k : Fin (m + 1)} (hjk : j ≠ k) :
    ∑ y ∈ exactComp (m + 1) (S + 1), y j * y k = Nat.choose (S + 2) (m + 2) := by
  let S2 := ∑ y ∈ exactComp (m + 1) (S + 1), y j ^ 2
  let S11 := ∑ y ∈ exactComp (m + 1) (S + 1), y j * y k
  have hdiag : ∑ y ∈ exactComp (m + 1) (S + 1), ∑ a : Fin (m + 1), y a * y a = (m + 1) * S2 := by
    rw [Finset.sum_comm]
    calc ∑ a : Fin (m + 1), ∑ y ∈ exactComp (m + 1) (S + 1), y a * y a
        = ∑ a : Fin (m + 1), ∑ y ∈ exactComp (m + 1) (S + 1), y a ^ 2 := by simp_rw [sq]
      _ = ∑ _a : Fin (m + 1), S2 :=
          Finset.sum_congr rfl fun a _ ↦ sum_exactComp_coord_eq (m + 1) (S + 1) (· ^ 2) a j
      _ = (m + 1) * S2 := by simp
  have hoff : ∑ y ∈ exactComp (m + 1) (S + 1),
      ∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a, y a * y b = (m + 1) * m * S11 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := exactComp (m + 1) (S + 1))]
    calc ∑ a : Fin (m + 1), ∑ b ∈ Finset.univ.erase a,
          ∑ y ∈ exactComp (m + 1) (S + 1), y a * y b
        = ∑ a : Fin (m + 1), ∑ _b ∈ Finset.univ.erase a, S11 :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦
            sum_exactComp_mul_eq (m + 1) (S + 1) (Finset.ne_of_mem_erase hb).symm hjk
      _ = ∑ _a : Fin (m + 1), m * S11 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin,
            Nat.add_sub_cancel, smul_eq_mul]
      _ = (m + 1) * m * S11 := by simp [mul_assoc]
  have hsq : ∑ y ∈ exactComp (m + 1) (S + 1), (∑ a : Fin (m + 1), y a) ^ 2 =
      (S + 1) ^ 2 * Nat.choose S m := by
    calc ∑ y ∈ exactComp (m + 1) (S + 1), (∑ a : Fin (m + 1), y a) ^ 2
        = ∑ _y ∈ exactComp (m + 1) (S + 1), (S + 1) ^ 2 :=
          Finset.sum_congr rfl fun y hy ↦ by rw [(mem_exactComp.mp hy).2]
      _ = (S + 1) ^ 2 * Nat.choose S m := by
          rw [Finset.sum_const, smul_eq_mul, exactComp_succ_card, mul_comm]
  have hexpand : (m + 1) * S2 + (m + 1) * m * S11 = (S + 1) ^ 2 * Nat.choose S m := by
    rw [← hdiag, ← hoff, ← hsq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [add_comm (y a * y a),
      ← Finset.sum_erase_add Finset.univ (fun b ↦ y a * y b) (Finset.mem_univ a)]
  have hS2 : S2 + Nat.choose (S + 1) (m + 1) = 2 * Nat.choose (S + 2) (m + 2) :=
    sum_exactComp_sq_add_choose m S j
  have hcancel : (m + 1) * (2 * Nat.choose (S + 2) (m + 2)) + (m + 1) * m * S11 =
      (m + 1) * (2 * Nat.choose (S + 2) (m + 2)) + (m + 1) * m * Nat.choose (S + 2) (m + 2) := by
    calc (m + 1) * (2 * Nat.choose (S + 2) (m + 2)) + (m + 1) * m * S11
        = (m + 1) * S2 + (m + 1) * m * S11 + (m + 1) * Nat.choose (S + 1) (m + 1) := by
          rw [← hS2]; ring
      _ = (S + 1) * ((S + 1) * Nat.choose S m) + (m + 1) * Nat.choose (S + 1) (m + 1) := by
          rw [hexpand]; ring
      _ = (m + 1) * ((S + 2) * Nat.choose (S + 1) (m + 1)) := by
          rw [← mul_choose_add_one S m]; ring
      _ = (m + 1) * ((m + 2) * Nat.choose (S + 2) (m + 2)) := by
          rw [← mul_choose_add_one (S + 1) (m + 1)]
      _ = (m + 1) * (2 * Nat.choose (S + 2) (m + 2)) +
            (m + 1) * m * Nat.choose (S + 2) (m + 2) := by ring
  exact Nat.mul_left_cancel (Nat.mul_pos (Nat.succ_pos m) hm) (add_left_cancel hcancel)

/-- Mixed product sum over `compSimplex n T` for distinct coordinates `i ≠ j` in `ℕ`. -/
theorem compSimplex_sum_mul_nat (n T : ℕ) {i j : Fin n} (hij : i ≠ j) :
    ∑ x ∈ compSimplex n T, x i * x j = Nat.choose (T + 2) (n + 2) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h ↦ hij (Fin.ext (by omega))
  have h := sum_compSimplex_eq_sum_exactComp n T (fun y ↦ y i.castSucc * y j.castSucc)
  have hij' : (i.castSucc : Fin (n + 1)) ≠ j.castSucc := fun heq ↦ hij (Fin.castSucc_inj.mp heq)
  simpa [snocRem, sum_exactComp_mul hn T hij'] using h

/-- Mixed product sum over `compSimplex n T` for distinct coordinates `i ≠ j` in `ℝ`. -/
theorem compSimplex_sum_mul (n T : ℕ) {i j : Fin n} (hij : i ≠ j) :
    ∑ x ∈ compSimplex n T, (x i : ℝ) * (x j : ℝ) = (Nat.choose (T + 2) (n + 2) : ℝ) := by
  exact_mod_cast compSimplex_sum_mul_nat n T hij

/-! ### Remainder-coordinate sums and conditional expectations -/

/-- Sum of `remTime T x + 1` over `compSimplex n T` in `ℕ`. -/
theorem compSimplex_sum_remTime_add_one (n T : ℕ) :
    ∑ x ∈ compSimplex n T, (remTime T x + 1) = Nat.choose (T + 1) (n + 1) := by
  have h := sum_compSimplex_eq_sum_exactComp n T (fun y ↦ y (Fin.last n))
  simpa [snocRem, sum_exactComp_coord] using h

/-- Scaled sum of `remTime T x` over `compSimplex n T` in `ℕ`. -/
theorem compSimplex_sum_remTime_nat {n T : ℕ} (hnT : n ≤ T) :
    (n + 1) * ∑ x ∈ compSimplex n T, remTime T x = (T - n) * Nat.choose T n := by
  have h1 : (∑ x ∈ compSimplex n T, remTime T x) + Nat.choose T n =
      Nat.choose (T + 1) (n + 1) := by
    have h := compSimplex_sum_remTime_add_one n T
    rw [Finset.sum_add_distrib, Finset.sum_const, compSimplex_card, smul_eq_mul, mul_one] at h
    exact h
  have h2 : (n + 1) * Nat.choose (T + 1) (n + 1) =
      (T - n) * Nat.choose T n + (n + 1) * Nat.choose T n := by
    rw [mul_choose_add_one T n]
    have hTn : T + 1 = (T - n) + (n + 1) := by omega
    rw [hTn, add_mul]
  have h3 : (n + 1) * ∑ x ∈ compSimplex n T, remTime T x + (n + 1) * Nat.choose T n =
      (T - n) * Nat.choose T n + (n + 1) * Nat.choose T n := by
    rw [← mul_add, h1, h2]
  exact add_right_cancel h3

/-- Sum of `remTime T x` over `compSimplex n T` in `ℝ`. -/
theorem compSimplex_sum_remTime {n T : ℕ} (hnT : n ≤ T) :
    ∑ x ∈ compSimplex n T, (remTime T x : ℝ) =
      (Nat.choose T n : ℝ) * (T - n : ℝ) / (n + 1 : ℝ) := by
  have hnat : ((n + 1 : ℕ) : ℝ) * ∑ x ∈ compSimplex n T, (remTime T x : ℝ) =
      ((T - n : ℕ) : ℝ) * (Nat.choose T n : ℝ) := by
    exact_mod_cast compSimplex_sum_remTime_nat hnT
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hnT] at hnat
  have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hn0]
  linarith

/-- Scaled sum of `x i * remTime T x` over `compSimplex n T` for any coordinate `i : Fin n`. -/
theorem compSimplex_sum_coord_mul_remTime_nat {n T : ℕ} (hnT : n ≤ T) (i : Fin n) :
    (n + 1) * (n + 2) * ∑ x ∈ compSimplex n T, x i * remTime T x =
      (T + 1) * (T - n) * Nat.choose T n := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ i)
  have h := sum_compSimplex_eq_sum_exactComp n T (fun y ↦ y i.castSucc * y (Fin.last n))
  rw [sum_exactComp_mul hn T (Fin.castSucc_ne_last i)] at h
  have hsplit : ∑ x ∈ compSimplex n T, snocRem n T x i.castSucc * snocRem n T x (Fin.last n) =
      (∑ x ∈ compSimplex n T, x i * remTime T x) + Nat.choose (T + 1) (n + 1) := by
    simp only [snocRem, Fin.snoc_castSucc, Fin.snoc_last, mul_add, mul_one, Finset.sum_add_distrib,
      compSimplex_sum_coord_nat]
  rw [hsplit] at h
  have hid3 : (T + 2) * (T + 1) * Nat.choose T n =
      (T + 1) * (T - n) * Nat.choose T n + (n + 2) * (T + 1) * Nat.choose T n := by
    have hTn : T + 2 = (T - n) + (n + 2) := by omega
    rw [hTn]
    ring
  have hmul := congrArg ((n + 1) * (n + 2) * ·) h
  rw [mul_add, mul_mul_choose_add_two, mul_mul_choose_add_one, hid3] at hmul
  exact add_right_cancel hmul

/-- Scaled sum of `x ⟨n - 1, _⟩ * remTime T x` over `compSimplex n T` in `ℕ`. -/
theorem compSimplex_sum_last_mul_remTime {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) :
    (n + 1) * (n + 2) *
        ∑ x ∈ compSimplex n T, x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ * remTime T x =
      (T + 1) * (T - n) * Nat.choose T n :=
  compSimplex_sum_coord_mul_remTime_nat hnT ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- Scaled sum of `x ⟨n - 1, _⟩ * remTime T x` over `compSimplex n T` in `ℝ`. -/
theorem compSimplex_sum_last_mul_remTime_real {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) :
    ((n : ℝ) + 1) * ((n : ℝ) + 2) *
        ∑ x ∈ compSimplex n T,
          (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℝ) * (remTime T x : ℝ) =
      ((T : ℝ) + 1) * ((T : ℝ) - (n : ℝ)) * (Nat.choose T n : ℝ) := by
  have hnat : ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) *
      ∑ x ∈ compSimplex n T,
        (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℝ) * (remTime T x : ℝ) =
      ((T + 1 : ℕ) : ℝ) * ((T - n : ℕ) : ℝ) * (Nat.choose T n : ℝ) := by
    exact_mod_cast compSimplex_sum_last_mul_remTime hn hnT
  simpa [Nat.cast_sub hnT] using hnat

/-- Scaled sum of `(remTime T x) ^ 2` over `compSimplex n T` in `ℕ`. -/
theorem compSimplex_sum_remTime_sq_nat {n T : ℕ} (hnT : n ≤ T) :
    (n + 1) * (n + 2) * ∑ x ∈ compSimplex n T, (remTime T x) ^ 2 =
      (T - n) * (2 * T - n) * Nat.choose T n := by
  have h := sum_compSimplex_eq_sum_exactComp n T (fun y ↦ y (Fin.last n) ^ 2)
  have hsq : (∑ y ∈ exactComp (n + 1) (T + 1), y (Fin.last n) ^ 2) + Nat.choose (T + 1) (n + 1) =
      2 * Nat.choose (T + 2) (n + 2) :=
    sum_exactComp_sq_add_choose n T (Fin.last n)
  have hcard : (compSimplex n T).card = ∑ _x ∈ compSimplex n T, 1 := by simp
  have hsum : (∑ x ∈ compSimplex n T, (remTime T x) ^ 2) +
      2 * Nat.choose (T + 1) (n + 1) =
      (∑ x ∈ compSimplex n T, snocRem n T x (Fin.last n) ^ 2) + Nat.choose T n := by
    rw [← compSimplex_sum_remTime_add_one n T, ← compSimplex_card n T, hcard, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [snocRem, Fin.snoc_last]; ring
  have h1 : (∑ x ∈ compSimplex n T, (remTime T x) ^ 2) + 3 * Nat.choose (T + 1) (n + 1) =
      2 * Nat.choose (T + 2) (n + 2) + Nat.choose T n := by omega
  have hid3 : 2 * ((T + 2) * (T + 1) * Nat.choose T n) + (n + 1) * (n + 2) * Nat.choose T n =
      (T - n) * (2 * T - n) * Nat.choose T n + 3 * ((n + 2) * (T + 1) * Nat.choose T n) := by
    have h2n : n ≤ 2 * T := by omega
    zify [hnT, h2n]; ring
  have hmul := congrArg ((n + 1) * (n + 2) * ·) h1
  have hfinal : (n + 1) * (n + 2) * ∑ x ∈ compSimplex n T, (remTime T x) ^ 2 +
      3 * ((n + 1) * (n + 2) * Nat.choose (T + 1) (n + 1)) =
      (T - n) * (2 * T - n) * Nat.choose T n +
        3 * ((n + 1) * (n + 2) * Nat.choose (T + 1) (n + 1)) := by
    calc (n + 1) * (n + 2) * ∑ x ∈ compSimplex n T, (remTime T x) ^ 2 +
          3 * ((n + 1) * (n + 2) * Nat.choose (T + 1) (n + 1))
        = (n + 1) * (n + 2) *
            ((∑ x ∈ compSimplex n T, (remTime T x) ^ 2) + 3 * Nat.choose (T + 1) (n + 1)) := by
          ring
      _ = 2 * ((n + 1) * (n + 2) * Nat.choose (T + 2) (n + 2)) +
            (n + 1) * (n + 2) * Nat.choose T n := by rw [hmul]; ring
      _ = (T - n) * (2 * T - n) * Nat.choose T n +
            3 * ((n + 1) * (n + 2) * Nat.choose (T + 1) (n + 1)) := by
          rw [mul_mul_choose_add_two, hid3, mul_mul_choose_add_one]
  exact add_right_cancel hfinal

/-- Scaled sum of `(remTime T x) ^ 2` over `compSimplex n T` in `ℝ`. -/
theorem compSimplex_sum_remTime_sq {n T : ℕ} (hnT : n ≤ T) :
    ((n : ℝ) + 1) * ((n : ℝ) + 2) * ∑ x ∈ compSimplex n T, (remTime T x : ℝ) ^ 2 =
      (((T : ℝ) + 1) * (2 * (T : ℝ) - 3 * (n : ℝ) - 2) + ((n : ℝ) + 1) * ((n : ℝ) + 2)) *
        (Nat.choose T n : ℝ) := by
  have hnat : ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) *
      ∑ x ∈ compSimplex n T, (remTime T x : ℝ) ^ 2 =
      ((T - n : ℕ) : ℝ) * ((2 * T - n : ℕ) : ℝ) * (Nat.choose T n : ℝ) := by
    exact_mod_cast compSimplex_sum_remTime_sq_nat hnT
  have h2n : n ≤ 2 * T := by omega
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hnT,
    Nat.cast_sub h2n, Nat.cast_mul, Nat.cast_ofNat] at hnat
  rw [hnat]; ring

/-- Number of compositions in `compSimplex n T` with `remTime T x = 0` for `1 ≤ n ≤ T`. -/
theorem compSimplex_card_remTime_zero {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) :
    ((compSimplex n T).filter fun x ↦ remTime T x = 0).card = Nat.choose (T - 1) (n - 1) := by
  have hfilter : (compSimplex n T).filter (fun x ↦ remTime T x = 0) = exactComp n T := by
    ext x
    rw [Finset.mem_filter, mem_compSimplex, mem_exactComp, remTime_def]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, by omega⟩⟩
  rw [hfilter]
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  simpa using exactComp_succ_card n' T'

/-- Conditional expectation of `X_i` given `n` completions in `T` slots (`n ≤ T`). -/
theorem compSimplex_avg_coord {n T : ℕ} (hnT : n ≤ T) (i : Fin n) :
    (∑ x ∈ compSimplex n T, (x i : ℝ)) / (Nat.choose T n : ℝ) =
      ((T : ℝ) + 1) / ((n : ℝ) + 1) := by
  rw [compSimplex_sum_coord]
  have hpos : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hnT)
  have hmul : ((n : ℝ) + 1) * (Nat.choose (T + 1) (n + 1) : ℝ) =
      ((T : ℝ) + 1) * (Nat.choose T n : ℝ) := by exact_mod_cast mul_choose_add_one T n
  rw [div_eq_div_iff hpos.ne' (by positivity)]; linarith

/-- Conditional expectation of `X_i ^ 2` given `n` completions in `T` slots (`n ≤ T`). -/
theorem compSimplex_avg_sq {n T : ℕ} (hnT : n ≤ T) (i : Fin n) :
    (∑ x ∈ compSimplex n T, (x i : ℝ) ^ 2) / (Nat.choose T n : ℝ) =
      (((T : ℝ) + 1) * (2 * (T : ℝ) - (n : ℝ) + 2)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  rw [compSimplex_sum_sq]
  have hpos : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hnT)
  have h2 : (n + 1) * (n + 2) * Nat.choose (T + 1) (n + 2) =
      (T + 1) * (T - n) * Nat.choose T n := by
    calc (n + 1) * (n + 2) * Nat.choose (T + 1) (n + 2)
        = (n + 1) * ((T + 1) * Nat.choose T (n + 1)) := by rw [mul_assoc, mul_choose_add_one]
      _ = (T + 1) * (Nat.choose T (n + 1) * (n + 1)) := by ring
      _ = (T + 1) * (T - n) * Nat.choose T n := by rw [Nat.choose_succ_right_eq T n]; ring
  have h1R : ((n : ℝ) + 1) * ((n : ℝ) + 2) * (Nat.choose (T + 2) (n + 2) : ℝ) =
      ((T : ℝ) + 2) * ((T : ℝ) + 1) * (Nat.choose T n : ℝ) := by
    exact_mod_cast mul_mul_choose_add_two T n
  have h2R : ((n : ℝ) + 1) * ((n : ℝ) + 2) * (Nat.choose (T + 1) (n + 2) : ℝ) =
      ((T : ℝ) + 1) * ((T : ℝ) - (n : ℝ)) * (Nat.choose T n : ℝ) := by
    have h2R' : ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * (Nat.choose (T + 1) (n + 2) : ℝ) =
        ((T + 1 : ℕ) : ℝ) * ((T - n : ℕ) : ℝ) * (Nat.choose T n : ℝ) := by exact_mod_cast h2
    simpa [Nat.cast_sub hnT] using h2R'
  rw [div_eq_div_iff hpos.ne' (by positivity)]
  linear_combination h1R + h2R

/-- Conditional expectation of `X_i * X_j` (`i ≠ j`) given `n` completions in `T` slots. -/
theorem compSimplex_avg_mul {n T : ℕ} (hnT : n ≤ T) {i j : Fin n} (hij : i ≠ j) :
    (∑ x ∈ compSimplex n T, (x i : ℝ) * (x j : ℝ)) / (Nat.choose T n : ℝ) =
      (((T : ℝ) + 1) * ((T : ℝ) + 2)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  rw [compSimplex_sum_mul n T hij]
  have hpos : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hnT)
  have h1R : ((n : ℝ) + 1) * ((n : ℝ) + 2) * (Nat.choose (T + 2) (n + 2) : ℝ) =
      ((T : ℝ) + 2) * ((T : ℝ) + 1) * (Nat.choose T n : ℝ) := by
    exact_mod_cast mul_mul_choose_add_two T n
  rw [div_eq_div_iff hpos.ne' (by positivity)]
  linarith

/-- Conditional expectation of `X_{n+1} = remTime T x` given `n` completions in `T` slots. -/
theorem compSimplex_avg_remTime {n T : ℕ} (hnT : n ≤ T) :
    (∑ x ∈ compSimplex n T, (remTime T x : ℝ)) / (Nat.choose T n : ℝ) =
      ((T : ℝ) - (n : ℝ)) / ((n : ℝ) + 1) := by
  rw [compSimplex_sum_remTime hnT]
  have hpos : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hnT)
  field_simp [hpos.ne']

/-- Conditional expectation of `X_n * X_{n+1}` given `n` completions in `T` slots (`1 ≤ n ≤ T`). -/
theorem compSimplex_avg_last_mul_remTime {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) :
    (∑ x ∈ compSimplex n T, (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℝ) * (remTime T x : ℝ)) /
        (Nat.choose T n : ℝ) =
      (((T : ℝ) + 1) * ((T : ℝ) - (n : ℝ))) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have h := compSimplex_sum_last_mul_remTime_real hn hnT
  have hpos : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hnT)
  rw [div_eq_div_iff hpos.ne' (by positivity)]
  linarith

/-- Conditional expectation of `X_{n+1}^2` given `n` completions in `T` slots (`n ≤ T`). -/
theorem compSimplex_avg_remTime_sq {n T : ℕ} (hnT : n ≤ T) :
    (∑ x ∈ compSimplex n T, (remTime T x : ℝ) ^ 2) / (Nat.choose T n : ℝ) =
      (((T : ℝ) - (n : ℝ)) * (2 * (T : ℝ) - (n : ℝ))) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hnat : ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) *
      ∑ x ∈ compSimplex n T, (remTime T x : ℝ) ^ 2 =
      ((T - n : ℕ) : ℝ) * ((2 * T - n : ℕ) : ℝ) * (Nat.choose T n : ℝ) := by
    exact_mod_cast compSimplex_sum_remTime_sq_nat hnT
  have h2n : n ≤ 2 * T := by omega
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hnT,
    Nat.cast_sub h2n, Nat.cast_mul, Nat.cast_ofNat] at hnat
  have hpos : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hnT)
  rw [div_eq_div_iff hpos.ne' (by positivity)]
  linarith

/-- Conditional probability that `X_{n+1} = 0` given `n` completions in `T` slots (`1 ≤ n ≤ T`). -/
theorem compSimplex_prob_remTime_zero {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T) :
    (((compSimplex n T).filter fun x ↦ remTime T x = 0).card : ℝ) / (Nat.choose T n : ℝ) =
      (n : ℝ) / (T : ℝ) := by
  rw [compSimplex_card_remTime_zero hn hnT]
  have hposC : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hnT)
  have hposT : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hid : T * Nat.choose (T - 1) (n - 1) = n * Nat.choose T n := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    simpa [mul_comm] using (mul_choose_add_one T' n').symm
  have hidR : (T : ℝ) * (Nat.choose (T - 1) (n - 1) : ℝ) = (n : ℝ) * (Nat.choose T n : ℝ) := by
    exact_mod_cast hid
  rw [div_eq_div_iff hposC.ne' hposT.ne', mul_comm _ (T : ℝ), hidR, mul_comm]

/-! ### Finite Bernoulli period-block probability and binomial law -/

/-- Finset of completion slot indices (`b s = true`) in a period block `b : Fin T → Bool`. -/
def trueFinset {T : ℕ} (b : Fin T → Bool) : Finset (Fin T) :=
  Finset.univ.filter fun s ↦ b s = true

/-- Definitional unfolding of `trueFinset`. -/
theorem trueFinset_def {T : ℕ} (b : Fin T → Bool) :
    trueFinset b = Finset.univ.filter fun s ↦ b s = true :=
  rfl

/-- Number of completed updates (`true` slots) in a length-`T` Bernoulli slot vector. -/
abbrev blockCount {T : ℕ} (b : Fin T → Bool) : ℕ :=
  (trueFinset b).card

/-- Definitional unfolding of `blockCount`. -/
theorem blockCount_def {T : ℕ} (b : Fin T → Bool) :
    blockCount b = (Finset.univ.filter fun s ↦ b s = true).card :=
  rfl

/-- `blockCount b` never exceeds the period length `T`. -/
theorem blockCount_le {T : ℕ} (b : Fin T → Bool) : blockCount b ≤ T := by
  rw [blockCount_def]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Independent Bernoulli(`p`) product probability measure over a period of `T` slots. -/
noncomputable def blockMeasure (T : ℕ) (p : unitInterval) : Measure (Fin T → Bool) :=
  Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p

/-- Definitional unfolding of `blockMeasure`. -/
theorem blockMeasure_def (T : ℕ) (p : unitInterval) :
    blockMeasure T p = Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p :=
  rfl

instance isProbabilityMeasure_blockMeasure (T : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (blockMeasure T p) := by
  rw [blockMeasure_def]
  infer_instance

/-- Singleton probability mass of a slot configuration `b : Fin T → Bool` under
`blockMeasure T p`. -/
theorem blockMeasure_singleton (T : ℕ) (p : unitInterval) (b : Fin T → Bool) :
    (blockMeasure T p).real {b} =
      (p : ℝ) ^ (blockCount b) * (1 - (p : ℝ)) ^ (T - blockCount b) := by
  rw [blockMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have hterm : ∀ s : Fin T,
      (ProbabilityTheory.bernoulliMeasure true false p {b s}).toReal =
        if b s = true then (p : ℝ) else 1 - (p : ℝ) := by
    intro s
    cases hbs : b s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← measureReal_def]
      exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
        (measurableSet_singleton false) (by simp) (by simp)
    · simp only [↓reduceIte]
      rw [← measureReal_def]
      exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
        (measurableSet_singleton true) (by simp) (by simp)
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const]
  congr 2
  have hnot : (Finset.univ.filter fun s : Fin T ↦ ¬ (b s = true)) = (trueFinset b)ᶜ := by
    ext s
    simp [trueFinset]
  rw [hnot, Finset.card_compl, Fintype.card_fin]

/-- Number of length-`T` Boolean vectors with exactly `k` completions. -/
theorem card_filter_blockCount_eq (T k : ℕ) :
    (Finset.univ.filter fun b : Fin T → Bool ↦ blockCount b = k).card = Nat.choose T k := by
  have hpow : ((Finset.univ : Finset (Fin T)).powersetCard k).card = Nat.choose T k := by
    simp
  rw [← hpow]
  refine Finset.card_nbij' trueFinset (fun S s ↦ decide (s ∈ S))
    (fun b hb ↦ ?_) (fun S hS ↦ ?_) (fun b _ ↦ ?_) (fun S _ ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter] at hb
    exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb.2⟩)
  · rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    convert hS.2
    ext s
    simp [trueFinset]
  · ext s; simp [trueFinset]
  · ext s; simp [trueFinset]

/-- Binomial probability of observing `k` completions in a single period of `T` slots. -/
theorem blockMeasure_blockCount_eq (T k : ℕ) (p : unitInterval) :
    (blockMeasure T p).real {b | blockCount b = k} =
      (Nat.choose T k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (T - k) := by
  let S : Finset (Fin T → Bool) := Finset.univ.filter fun b ↦ blockCount b = k
  have hset : {b : Fin T → Bool | blockCount b = k} = (S : Set (Fin T → Bool)) := by
    ext b; simp [S]
  rw [hset, ← sum_measureReal_singleton]
  have hcongr : ∑ b ∈ S, (blockMeasure T p).real {b} =
      ∑ _b ∈ S, (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (T - k) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_filter] at hb
    rw [blockMeasure_singleton, hb.2]
  rw [hcongr, Finset.sum_const, card_filter_blockCount_eq, nsmul_eq_mul]
  ring

/-- The completion count `blockCount` under `blockMeasure T p` follows `Bin(T, p)`. -/
theorem hasLaw_blockCount_binomial (T : ℕ) (p : unitInterval) :
    HasLaw (blockCount : (Fin T → Bool) → ℕ) (ProbabilityTheory.binomial T p)
      (blockMeasure T p) where
  aemeasurable := .of_discrete
  map_eq := by
    refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
    rw [map_measureReal_apply .of_discrete (measurableSet_singleton k)]
    have hpre : (blockCount ⁻¹' ({k} : Set ℕ)) = {b : Fin T → Bool | blockCount b = k} := by
      ext b; simp
    rw [hpre, blockMeasure_blockCount_eq, ProbabilityTheory.binomial_real_singleton]

/-- Joint state probability across two independent `T`-slot periods under the product measure. -/
theorem prod_blockMeasure_blockCount_eq (T k n : ℕ) (p : unitInterval) :
    ((blockMeasure T p).prod (blockMeasure T p)).real
        {pair | blockCount pair.1 = k ∧ blockCount pair.2 = n} =
      (Nat.choose T k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (T - k) *
        ((Nat.choose T n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) ^ (T - n)) := by
  have hprod : {pair : (Fin T → Bool) × (Fin T → Bool) |
      blockCount pair.1 = k ∧ blockCount pair.2 = n} =
      {b₁ : Fin T → Bool | blockCount b₁ = k} ×ˢ {b₂ : Fin T → Bool | blockCount b₂ = n} := by
    ext pair; simp
  rw [hprod, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def,
    blockMeasure_blockCount_eq, blockMeasure_blockCount_eq]

/-! ### Bijection between period-block bitvectors and compositions, and conditional uniformity -/

/-- Inter-completion service times extracted from a `T`-slot vector `b` with `n` completions. -/
def blockToCompFun {n T : ℕ} (b : Fin T → Bool) (hb : blockCount b = n) :
    Fin n → ℕ :=
  fun i ↦
    let e := (trueFinset b).orderEmbOfFin hb
    if _hi : i.val = 0 then (e i : ℕ) + 1
    else (e i : ℕ) - (e ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : ℕ)

private lemma sum_Iic_blockToCompFun {n T : ℕ} (b : Fin T → Bool)
    (hb : blockCount b = n) (i : Fin n) :
    ∑ j ∈ Finset.Iic i, blockToCompFun b hb j =
      ((trueFinset b).orderEmbOfFin hb i : ℕ) + 1 := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    have hIic : Finset.Iic (⟨0, hk⟩ : Fin n) = {⟨0, hk⟩} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
      omega
    rw [hIic, Finset.sum_singleton]
    simp [blockToCompFun]
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hIic : Finset.Iic (⟨k + 1, hk⟩ : Fin n) =
        insert ⟨k + 1, hk⟩ (Finset.Iic ⟨k, hk'⟩) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def]
      omega
    have hnot : (⟨k + 1, hk⟩ : Fin n) ∉ Finset.Iic ⟨k, hk'⟩ := by
      simp [Fin.le_def]
    rw [hIic, Finset.sum_insert hnot, ih hk']
    have hval : blockToCompFun b hb ⟨k + 1, hk⟩ =
        (((trueFinset b).orderEmbOfFin hb ⟨k + 1, hk⟩ : ℕ) -
          ((trueFinset b).orderEmbOfFin hb ⟨k, hk'⟩ : ℕ)) := by
      simp [blockToCompFun]
    rw [hval]
    have hlt : ((trueFinset b).orderEmbOfFin hb ⟨k, hk'⟩ : ℕ) <
        ((trueFinset b).orderEmbOfFin hb ⟨k + 1, hk⟩ : ℕ) :=
      (trueFinset b).orderEmbOfFin hb |>.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    omega

/-- `blockToCompFun b hb` lies in `compSimplex n T`. -/
theorem blockToCompFun_mem {n T : ℕ} (b : Fin T → Bool) (hb : blockCount b = n) :
    blockToCompFun b hb ∈ compSimplex n T := by
  rw [mem_compSimplex]
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i.val = 0
    · simp [blockToCompFun, hi]
    · simp only [blockToCompFun, hi, ↓reduceDIte]
      have hlt : (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n) < i :=
        Fin.mk_lt_mk.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.one_pos)
      have hlt' : ((trueFinset b).orderEmbOfFin hb
          ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : ℕ) <
          ((trueFinset b).orderEmbOfFin hb i : ℕ) :=
        (trueFinset b).orderEmbOfFin hb |>.strictMono hlt
      omega
  · cases n with
    | zero => simp
    | succ m =>
      have huniv : (Finset.univ : Finset (Fin (m + 1))) = Finset.Iic (Fin.last m) := by
        ext i
        simp [Fin.le_last]
      rw [huniv, sum_Iic_blockToCompFun]
      exact ((trueFinset b).orderEmbOfFin hb (Fin.last m)).isLt

/-- Cumulative completion slot index in `Fin T` associated with `x ∈ compSimplex n T`. -/
def compSlot {n T : ℕ} (x : Fin n → ℕ) (hx : x ∈ compSimplex n T) : Fin n → Fin T :=
  fun i ↦ ⟨(∑ j ∈ Finset.Iic i, x j) - 1, by
    rw [mem_compSimplex] at hx
    have h1 : 1 ≤ x i := hx.1 i
    have hle1 : x i ≤ ∑ j ∈ Finset.Iic i, x j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl)
    have hle2 : ∑ j ∈ Finset.Iic i, x j ≤ ∑ j, x j :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega⟩

private lemma compSlot_strictMono {n T : ℕ} (x : Fin n → ℕ) (hx : x ∈ compSimplex n T) :
    StrictMono (compSlot x hx) := by
  intro i k hik
  have hx' := mem_compSimplex.mp hx
  change (compSlot x hx i : ℕ) < (compSlot x hx k : ℕ)
  simp only [compSlot]
  have hsub : Finset.Iic i ⊆ Finset.Iic k := Finset.Iic_subset_Iic.mpr hik.le
  have hk_not : k ∉ Finset.Iic i := fun h ↦ not_lt_of_ge (Finset.mem_Iic.mp h) hik
  have hsplit : ∑ j ∈ Finset.Iic k, x j = x k + ∑ j ∈ (Finset.Iic k).erase k, x j :=
    (Finset.add_sum_erase (Finset.Iic k) x (Finset.mem_Iic.mpr le_rfl)).symm
  have hsub' : Finset.Iic i ⊆ (Finset.Iic k).erase k :=
    Finset.subset_erase.mpr ⟨hsub, hk_not⟩
  have hle_sdiff : ∑ j ∈ Finset.Iic i, x j ≤ ∑ j ∈ (Finset.Iic k).erase k, x j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub' fun _ _ _ ↦ Nat.zero_le _
  have hi1 : 1 ≤ ∑ j ∈ Finset.Iic i, x j :=
    le_trans (hx'.1 i) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
  have hk1 : 1 ≤ x k := hx'.1 k
  omega

/-- Period-block bitvector reconstructed from a composition `x ∈ compSimplex n T`. -/
def compToBlockFun {n T : ℕ} (x : Fin n → ℕ) (hx : x ∈ compSimplex n T) :
    Fin T → Bool :=
  fun t ↦ decide (t ∈ Finset.univ.image (compSlot x hx))

private lemma trueFinset_compToBlockFun {n T : ℕ} (x : Fin n → ℕ) (hx : x ∈ compSimplex n T) :
    trueFinset (compToBlockFun x hx) = Finset.univ.image (compSlot x hx) := by
  ext t
  simp [trueFinset, compToBlockFun]

/-- The reconstructed bitvector `compToBlockFun x hx` has `n` completions. -/
theorem blockCount_compToBlockFun {n T : ℕ} (x : Fin n → ℕ) (hx : x ∈ compSimplex n T) :
    blockCount (compToBlockFun x hx) = n := by
  rw [blockCount, trueFinset_compToBlockFun,
    Finset.card_image_of_injective _ (compSlot_strictMono x hx).injective, Finset.card_fin]

/-- Explicit bijection between length-`T` Bernoulli bitvectors with `n` completions and
bounded-sum positive integer compositions `compSimplex n T`. -/
def blockEquivComp (n T : ℕ) (_hn : n ≤ T) :
    {b : Fin T → Bool // blockCount b = n} ≃ compSimplex n T where
  toFun b := ⟨blockToCompFun b.1 b.2, blockToCompFun_mem b.1 b.2⟩
  invFun x := ⟨compToBlockFun x.1 x.2, blockCount_compToBlockFun x.1 x.2⟩
  left_inv b := by
    ext t
    have hslot : compSlot (blockToCompFun b.1 b.2) (blockToCompFun_mem b.1 b.2) =
        (trueFinset b.1).orderEmbOfFin b.2 := by
      ext i; simp [compSlot, sum_Iic_blockToCompFun]
    change decide (t ∈ Finset.univ.image
      (compSlot (blockToCompFun b.1 b.2) (blockToCompFun_mem b.1 b.2))) = b.1 t
    rw [hslot, Finset.image_orderEmbOfFin_univ]
    simp [trueFinset]
  right_inv x := by
    ext i
    have hb : blockCount (compToBlockFun x.1 x.2) = n := blockCount_compToBlockFun x.1 x.2
    have huniq : compSlot x.1 x.2 =
        (trueFinset (compToBlockFun x.1 x.2)).orderEmbOfFin hb := by
      refine Finset.orderEmbOfFin_unique hb (fun j ↦ ?_) (compSlot_strictMono x.1 x.2)
      rw [trueFinset_compToBlockFun]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rcases i with ⟨k, hk⟩
    cases k with
    | zero =>
      have h0 : ((trueFinset (compToBlockFun x.1 x.2)).orderEmbOfFin hb ⟨0, hk⟩ : ℕ) =
          (compSlot x.1 x.2 ⟨0, hk⟩ : ℕ) := by rw [← huniq]
      have hIic : Finset.Iic (⟨0, hk⟩ : Fin n) = {⟨0, hk⟩} := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]; omega
      have hx0 : 1 ≤ x.1 ⟨0, hk⟩ := (mem_compSimplex.mp x.2).1 ⟨0, hk⟩
      change blockToCompFun (compToBlockFun x.1 x.2) hb ⟨0, hk⟩ = x.1 ⟨0, hk⟩
      simp only [blockToCompFun, ↓reduceDIte, h0, compSlot, hIic, Finset.sum_singleton]; omega
    | succ k =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hsucc : ((trueFinset (compToBlockFun x.1 x.2)).orderEmbOfFin hb ⟨k + 1, hk⟩ : ℕ) =
          (compSlot x.1 x.2 ⟨k + 1, hk⟩ : ℕ) := by rw [← huniq]
      have hprev : ((trueFinset (compToBlockFun x.1 x.2)).orderEmbOfFin hb ⟨k, hk'⟩ : ℕ) =
          (compSlot x.1 x.2 ⟨k, hk'⟩ : ℕ) := by rw [← huniq]
      have hIic : Finset.Iic (⟨k + 1, hk⟩ : Fin n) =
          insert ⟨k + 1, hk⟩ (Finset.Iic ⟨k, hk'⟩) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def]; omega
      have hnot : (⟨k + 1, hk⟩ : Fin n) ∉ Finset.Iic ⟨k, hk'⟩ := by simp [Fin.le_def]
      have hsum1 : 1 ≤ ∑ j ∈ Finset.Iic (⟨k, hk'⟩ : Fin n), x.1 j :=
        le_trans ((mem_compSimplex.mp x.2).1 ⟨k, hk'⟩)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
      change blockToCompFun (compToBlockFun x.1 x.2) hb ⟨k + 1, hk⟩ = x.1 ⟨k + 1, hk⟩
      simp only [blockToCompFun, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, hsucc, hprev, compSlot, hIic, Finset.sum_insert hnot]
      omega

/-- Remaining time slots after `n` completions expressed via the last completion slot (`1 ≤ n`). -/
theorem remTime_blockEquivComp {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T)
    (b : {b : Fin T → Bool // blockCount b = n}) :
    remTime T (blockEquivComp n T hnT b).1 =
      T - 1 - ((trueFinset b.1).orderEmbOfFin b.2 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : ℕ) := by
  have huniv : (Finset.univ : Finset (Fin n)) = Finset.Iic ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    ext i; simp only [Finset.mem_univ, Finset.mem_Iic, Fin.le_def, true_iff]; omega
  have hval : (blockEquivComp n T hnT b).1 = blockToCompFun b.1 b.2 := rfl
  rw [remTime_def, hval, huniv, sum_Iic_blockToCompFun]; omega

/-- The remaining time is zero if and only if a completion occurs at the final slot `T - 1`. -/
theorem remTime_blockEquivComp_eq_zero_iff {n T : ℕ} (hn : 1 ≤ n) (hnT : n ≤ T)
    (b : {b : Fin T → Bool // blockCount b = n}) :
    remTime T (blockEquivComp n T hnT b).1 = 0 ↔
      b.1 ⟨T - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.one_pos (le_trans hn hnT)) Nat.one_pos⟩ =
        true := by
  have hT : 1 ≤ T := le_trans hn hnT
  let tlast : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  let elast := (trueFinset b.1).orderEmbOfFin b.2 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [remTime_blockEquivComp hn hnT b]
  change T - 1 - (elast : ℕ) = 0 ↔ b.1 tlast = true
  have helast_le : (elast : ℕ) ≤ T - 1 := by omega
  have hzero : T - 1 - (elast : ℕ) = 0 ↔ elast = tlast := by
    rw [Fin.ext_iff]
    change T - 1 - (elast : ℕ) = 0 ↔ (elast : ℕ) = T - 1
    omega
  rw [hzero]
  constructor
  · intro heq
    have hmem : elast ∈ trueFinset b.1 := Finset.orderEmbOfFin_mem (trueFinset b.1) b.2 _
    rw [heq] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro hb
    have hmem : tlast ∈ trueFinset b.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    have hcard : (trueFinset b.1).card = n := b.2
    have hpos : (trueFinset b.1).Nonempty := Finset.card_pos.mp (hcard.symm ▸ hn)
    have hmax : elast = (trueFinset b.1).max' hpos := Finset.orderEmbOfFin_last hcard hn
    have hle : tlast ≤ elast := hmax ▸ Finset.le_max' (trueFinset b.1) tlast hmem
    exact le_antisymm (Fin.le_def.mpr helast_le) hle

/-- Conditional uniformity over compositions: summing `P(b) * f(x(b))` over all `T`-slot
vectors with `n` completions factors into the binomial probability of `n` completions times the
uniform average of `f` over `compSimplex n T`. -/
theorem sum_blockMeasure_comp {n T : ℕ} (hn : n ≤ T) (p : unitInterval)
    (f : compSimplex n T → ℝ) :
    ∑ b : {b : Fin T → Bool // blockCount b = n},
        (blockMeasure T p).real {b.1} * f (blockEquivComp n T hn b) =
      (Nat.choose T n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) ^ (T - n) *
        ((∑ x : compSimplex n T, f x) / (Nat.choose T n : ℝ)) := by
  have hterm : ∑ b : {b : Fin T → Bool // blockCount b = n},
      (blockMeasure T p).real {b.1} * f (blockEquivComp n T hn b) =
      (p : ℝ) ^ n * (1 - (p : ℝ)) ^ (T - n) *
        ∑ b : {b : Fin T → Bool // blockCount b = n}, f (blockEquivComp n T hn b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [blockMeasure_singleton, b.2]
  have hequiv : ∑ b : {b : Fin T → Bool // blockCount b = n}, f (blockEquivComp n T hn b) =
      ∑ x : compSimplex n T, f x :=
    Fintype.sum_equiv (blockEquivComp n T hn) _ f fun _ ↦ rfl
  have hpos : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [hterm, hequiv]
  field_simp [hpos.ne']

/-- Filter-sum form of conditional uniformity over `Fin T → Bool` with `blockCount b = n` and
`g : (Fin n → ℕ) → ℝ`. -/
theorem sum_blockMeasure_comp_filter {n T : ℕ} (hn : n ≤ T) (p : unitInterval)
    (g : (Fin n → ℕ) → ℝ) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin T → Bool ↦ blockCount b = n),
        (if h : blockCount b = n then
          (blockMeasure T p).real {b} * g (blockEquivComp n T hn ⟨b, h⟩).1 else 0) =
      (Nat.choose T n : ℝ) * (p : ℝ) ^ n * (1 - (p : ℝ)) ^ (T - n) *
        ((∑ x ∈ compSimplex n T, g x) / (Nat.choose T n : ℝ)) := by
  let S : Finset (Fin T → Bool) := Finset.univ.filter fun b ↦ blockCount b = n
  have h1 : ∑ b ∈ S, (if h : blockCount b = n then
      (blockMeasure T p).real {b} * g (blockEquivComp n T hn ⟨b, h⟩).1 else 0) =
      ∑ b : {b : Fin T → Bool // blockCount b = n},
        (blockMeasure T p).real {b.1} * g (blockEquivComp n T hn b).1 := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_bij (fun b _ ↦ ⟨b.1, (Finset.mem_filter.mp b.2).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ _ a₂ _ h
      exact Subtype.ext (congrArg (fun z : {b : Fin T → Bool // blockCount b = n} ↦ z.1) h)
    · intro b _
      exact ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩, Finset.mem_attach _ _, rfl⟩
    · intro b _
      have hb : blockCount b.1 = n := (Finset.mem_filter.mp b.2).2
      rw [dite_eq_left_of_eq_true (eq_true hb)]
  have h2 : ∑ x : compSimplex n T, g x.1 = ∑ x ∈ compSimplex n T, g x := by
    rw [← Finset.sum_attach (compSimplex n T)]; rfl
  rw [h1, sum_blockMeasure_comp hn p (fun x ↦ g x.1), h2]

/-- Conditional probability of any composition `x ∈ compSimplex n T` given `blockCount b = n`:
every `x ∈ compSimplex n T` has conditional probability `1 / Nat.choose T n`. -/
theorem condProb_blockEquivComp_eq {n T : ℕ} (hn : n ≤ T) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (x : compSimplex n T) :
    (blockMeasure T p).real
        {b | ∃ h : blockCount b = n, blockEquivComp n T hn ⟨b, h⟩ = x} /
      (blockMeasure T p).real {b | blockCount b = n} =
      1 / (Nat.choose T n : ℝ) := by
  let b₀ : Fin T → Bool := ((blockEquivComp n T hn).symm x).1
  have hb₀ : blockCount b₀ = n := ((blockEquivComp n T hn).symm x).2
  have hset : {b : Fin T → Bool | ∃ h : blockCount b = n, blockEquivComp n T hn ⟨b, h⟩ = x} =
      {b₀} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, heq⟩
      rw [← (blockEquivComp n T hn).apply_symm_apply x] at heq
      exact congrArg Subtype.val ((blockEquivComp n T hn).injective heq)
    · rintro rfl
      exact ⟨hb₀, (blockEquivComp n T hn).apply_symm_apply x⟩
  rw [hset, blockMeasure_singleton, hb₀, blockMeasure_blockCount_eq]
  have hposC : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hposp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp0 n
  have hposq : (0 : ℝ) < (1 - (p : ℝ)) ^ (T - n) := pow_pos (sub_pos.mpr hp1) (T - n)
  field_simp [hposC.ne', hposp.ne', hposq.ne']

/-- Conditional expectation of `f : compSimplex n T → ℝ` given `blockCount b = n` equals the
uniform average `(∑ x : compSimplex n T, f x) / Nat.choose T n`. -/
theorem condExp_blockEquivComp_eq {n T : ℕ} (hn : n ≤ T) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (f : compSimplex n T → ℝ) :
    (∑ b : {b : Fin T → Bool // blockCount b = n},
        (blockMeasure T p).real {b.1} * f (blockEquivComp n T hn b)) /
      (blockMeasure T p).real {b | blockCount b = n} =
      (∑ x : compSimplex n T, f x) / (Nat.choose T n : ℝ) := by
  rw [sum_blockMeasure_comp hn p f, blockMeasure_blockCount_eq]
  have hposC : (0 : ℝ) < Nat.choose T n := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hposp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp0 n
  have hposq : (0 : ℝ) < (1 - (p : ℝ)) ^ (T - n) := pow_pos (sub_pos.mpr hp1) (T - n)
  field_simp [hposC.ne', hposp.ne', hposq.ne']

/-- Non-vacuity benchmark on `n = 2`, `T = 3`: `compSimplex 2 3` is inhabited of cardinality `3`,
and its coordinate moments, remainder moments, and zero-remainder count match the closed-form
identities. -/
theorem compSimplex_benchmark_two_three :
    (compSimplex 2 3).card = 3 ∧
      (∑ x ∈ compSimplex 2 3, x 0) = 4 ∧
      (∑ x ∈ compSimplex 2 3, x 0 ^ 2) = 6 ∧
      (∑ x ∈ compSimplex 2 3, x 0 * x 1) = 5 ∧
      3 * (∑ x ∈ compSimplex 2 3, remTime 3 x) = 3 ∧
      12 * (∑ x ∈ compSimplex 2 3, x 1 * remTime 3 x) = 12 ∧
      12 * (∑ x ∈ compSimplex 2 3, (remTime 3 x) ^ 2) = 12 ∧
      ((compSimplex 2 3).filter fun x ↦ remTime 3 x = 0).card = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using compSimplex_card 2 3
  · simpa using compSimplex_sum_coord_nat 2 3 0
  · simpa using compSimplex_sum_sq_nat 2 3 0
  · simpa using compSimplex_sum_mul_nat 2 3 (by decide : (0 : Fin 2) ≠ 1)
  · simpa using compSimplex_sum_remTime_nat (n := 2) (T := 3) (by decide)
  · simpa using compSimplex_sum_last_mul_remTime (n := 2) (T := 3) (by decide) (by decide)
  · simpa using compSimplex_sum_remTime_sq_nat (n := 2) (T := 3) (by decide)
  · simpa using compSimplex_card_remTime_zero (n := 2) (T := 3) (by decide) (by decide)

end Papers.arxiv_2412_08277
