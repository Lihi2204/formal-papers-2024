module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Completeness of Finitely
   Weighted Kleene Algebra With Tests", arXiv:2407.07570, https://arxiv.org/abs/2407.07570, DOI:
   https://doi.org/10.1007/978-3-031-62687-6_14. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Defs.PartialOrder

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Weight Semirings for Finitely Weighted Kleene Algebra With Tests

This module formalizes the weight semirings of Section 2 (`sec:semirings`) of Igor Sedlár,
*Completeness of Finitely Weighted Kleene Algebra With Tests* (`arXiv:2407.07570`):
copo-semirings, copi-semirings, stabilized Kleene stars on finite copo-semirings, arbitrary
joins on finite idempotent copo-semirings, and the concrete examples from Section 2.

## Main definitions

* `CopoSemiring`: commutative, partially ordered, zero-bounded semiring.
* `CopiSemiring`: integral copo-semiring (`∀ a, a ≤ 1`).
* `copoStar`: stabilized power sum `∑_{n ∈ ω} s^n` on a finite copo-semiring.
* `finSup`: finite-image sum `∑_{s ∈ range f} s`, yielding arbitrary joins in finite idempotent
  copo-semirings.
* `BoolSemiring`, `FinTropical`, `FinLukasiewicz`: concrete finite copi-semiring examples from
  Section 2 (`main.tex:104-106`, `main.tex:124-126`).
* `TruncThree`: 3-element non-idempotent finite copo-semiring used to witness the necessity of
  additive idempotence in Section 3.1.
* `IdemThree`: 3-element non-integral finite idempotent copo-semiring witnessing the sharpness
  of integrality.

## Main results

* `CopiSemiring.add_idem`: every copi-semiring is additively idempotent.
* `CopiSemiring.le_iff_add_eq_right`: in a copi-semiring, the partial order coincides with the
  natural semilattice order.
* `copoStar_eq_one_add_mul`: stabilization unrolling law for `copoStar`.
* `finSup` algebraic laws (`le_finSup`, `finSup_le`, `mul_finSup`, `finSup_mul`, `finSup_comm`,
  `finSup_pow_eq_copoStar`).
-/

public section

namespace Papers.arxiv_2407_07570

/-- A commutative, partially ordered, zero-bounded semiring (copo-semiring, `main.tex:100`). -/
class CopoSemiring (S : Type*) extends CommSemiring S, PartialOrder S where
  /-- Addition is monotone in the right argument (hence in both by commutativity). -/
  add_le_add_left : ∀ a b : S, a ≤ b → ∀ c : S, c + a ≤ c + b
  /-- Multiplication is monotone in the right argument (hence in both by commutativity). -/
  mul_le_mul_left : ∀ a b : S, a ≤ b → ∀ c : S, c * a ≤ c * b
  /-- Zero is the least element. -/
  zero_le : ∀ a : S, 0 ≤ a

/-- A copo-semiring which is also integral (`a ≤ 1` for all `a`, `main.tex:100`). -/
class CopiSemiring (S : Type*) extends CopoSemiring S where
  /-- One is the greatest element. -/
  le_one : ∀ a : S, a ≤ 1

section CopoSemiring

variable {S : Type*} [CopoSemiring S]

/-- Addition is monotone in both arguments in a copo-semiring. -/
@[gcongr]
theorem copo_add_le_add {a b c d : S} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : a + c ≤ a + d := CopoSemiring.add_le_add_left c d hcd a
  have h2 : a + d ≤ b + d := by
    rw [add_comm a d, add_comm b d]
    exact CopoSemiring.add_le_add_left a b hab d
  exact h1.trans h2

/-- Multiplication is monotone in both arguments in a copo-semiring. -/
@[gcongr]
theorem copo_mul_le_mul {a b c d : S} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ a * d := CopoSemiring.mul_le_mul_left c d hcd a
  have h2 : a * d ≤ b * d := by
    rw [mul_comm a d, mul_comm b d]
    exact CopoSemiring.mul_le_mul_left a b hab d
  exact h1.trans h2

/-- Left summand is bounded above by the sum in a copo-semiring. -/
theorem copo_le_add_right (a b : S) : a ≤ a + b := by
  simpa only [add_zero] using CopoSemiring.add_le_add_left 0 b (CopoSemiring.zero_le b) a

/-- Right summand is bounded above by the sum in a copo-semiring. -/
theorem copo_le_add_left (a b : S) : b ≤ a + b := by
  rw [add_comm]
  exact copo_le_add_right b a

/-- Pointwise inequality lifts to finite sums in a copo-semiring. -/
theorem copo_sum_le_sum {ι : Type*} {t : Finset ι} {f g : ι → S}
    (h : ∀ i ∈ t, f i ≤ g i) : ∑ i ∈ t, f i ≤ ∑ i ∈ t, g i := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty, le_refl]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact copo_add_le_add (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Every summand of a finite sum is bounded above by the sum in a copo-semiring. -/
theorem copo_single_le_sum {ι : Type*} {t : Finset ι} {f : ι → S} {i : ι} (hi : i ∈ t) :
    f i ≤ ∑ j ∈ t, f j := by
  classical
  rw [← Finset.add_sum_erase t f hi]
  exact copo_le_add_right _ _

/-- The stabilized power sum `∑_{n ∈ ω} s^n` in a finite copo-semiring (`main.tex:112`). -/
def copoStar [Fintype S] (s : S) : S :=
  ∑ n ∈ Finset.range (Fintype.card S + 1), s ^ n

private lemma copoPartialSum_succ (s : S) (k : ℕ) :
    ∑ n ∈ Finset.range (k + 1), s ^ n = 1 + s * ∑ n ∈ Finset.range k, s ^ n := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      mul_zero, add_zero]
  | succ k ih =>
    calc ∑ n ∈ Finset.range (k + 2), s ^ n
        = (∑ n ∈ Finset.range (k + 1), s ^ n) + s ^ (k + 1) := Finset.sum_range_succ _ _
      _ = (1 + s * ∑ n ∈ Finset.range k, s ^ n) + s ^ (k + 1) := by rw [ih]
      _ = 1 + (s * ∑ n ∈ Finset.range k, s ^ n + s * s ^ k) := by rw [add_assoc, pow_succ']
      _ = 1 + s * ((∑ n ∈ Finset.range k, s ^ n) + s ^ k) := by rw [mul_add]
      _ = 1 + s * ∑ n ∈ Finset.range (k + 1), s ^ n := by rw [← Finset.sum_range_succ]

private lemma copoPartialSum_mono (s : S) :
    Monotone (fun k : ℕ ↦ ∑ n ∈ Finset.range k, s ^ n) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    change ∑ n ∈ Finset.range a, s ^ n ≤ ∑ n ∈ Finset.range (m + 1), s ^ n
    rw [Finset.sum_range_succ]
    exact ih.trans (copo_le_add_right _ _)

/-- Partial sums of powers stabilize by `Fintype.card S` in every finite copo-semiring. -/
theorem copoPartialSum_eq_copoStar [Fintype S] (s : S) {N : ℕ}
    (hN : Fintype.card S ≤ N) :
    ∑ n ∈ Finset.range N, s ^ n = copoStar s := by
  let p : ℕ → S := fun k ↦ ∑ n ∈ Finset.range k, s ^ n
  have hmono : Monotone p := copoPartialSum_mono s
  have hcard : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by
    simp only [Fintype.card_fin, lt_add_iff_pos_right, zero_lt_one]
  obtain ⟨i, j, hne, hij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card S + 1) ↦ p k.val) hcard
  have hstep : ∃ m ≤ Fintype.card S, p (m + 1) = p m := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨i.val, by omega, le_antisymm ?_ (hmono (Nat.le_succ i.val))⟩
      calc p (i.val + 1) ≤ p j.val := hmono hlt
        _ = p i.val := hij.symm
    · refine ⟨j.val, by omega, le_antisymm ?_ (hmono (Nat.le_succ j.val))⟩
      calc p (j.val + 1) ≤ p i.val := hmono hgt
        _ = p j.val := hij
  obtain ⟨m, hmle, hm⟩ := hstep
  have hconst : ∀ d : ℕ, p (m + d) = p m := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · have h10 : (1 : S) = 0 := by
          simpa only [p, zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            zero_add, pow_zero] using hm
        have hzero : ∀ x : S, x = 0 := fun x ↦ by rw [← mul_one x, h10, mul_zero]
        rw [hzero (p (0 + (d + 1))), hzero (p 0)]
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        calc p (m' + 1 + (d + 1)) = 1 + s * p (m' + 1 + d) := by
              rw [show m' + 1 + (d + 1) = (m' + 1 + d) + 1 by omega]
              exact copoPartialSum_succ s _
          _ = 1 + s * p (m' + 1) := by rw [ih]
          _ = p (m' + 1 + 1) := (copoPartialSum_succ s _).symm
          _ = p (m' + 1) := hm
  have hN' : p N = p m := by
    rw [show N = m + (N - m) by omega]
    exact hconst (N - m)
  have hC : p (Fintype.card S + 1) = p m := by
    rw [show Fintype.card S + 1 = m + (Fintype.card S + 1 - m) by omega]
    exact hconst (Fintype.card S + 1 - m)
  exact hN'.trans hC.symm

/-- Unrolling identity `s∗ = 1 + s * s∗` for `copoStar`. -/
theorem copoStar_eq_one_add_mul [Fintype S] (s : S) :
    copoStar s = 1 + s * copoStar s :=
  calc copoStar s
      = ∑ n ∈ Finset.range (Fintype.card S + 2), s ^ n :=
        (copoPartialSum_eq_copoStar s (by omega)).symm
    _ = 1 + s * copoStar s := copoPartialSum_succ s (Fintype.card S + 1)

/-- Right unrolling identity `s∗ = 1 + s∗ * s` for `copoStar`. -/
theorem copoStar_eq_one_add_mul_right [Fintype S] (s : S) :
    copoStar s = 1 + copoStar s * s := by
  rw [mul_comm, ← copoStar_eq_one_add_mul]

/-- Every power `s ^ n` is bounded above by `copoStar s`. -/
theorem pow_le_copoStar [Fintype S] (s : S) (n : ℕ) : s ^ n ≤ copoStar s := by
  have h := copoPartialSum_eq_copoStar s (N := max (n + 1) (Fintype.card S)) (le_max_right _ _)
  rw [← h]
  exact copo_single_le_sum (Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self n)
    (le_max_left _ _)))

/-- `1 ≤ copoStar s` in every finite copo-semiring. -/
theorem one_le_copoStar [Fintype S] (s : S) : 1 ≤ copoStar s := by
  simpa only [pow_zero] using pow_le_copoStar s 0

/-- `copoStar` is monotone in its argument. -/
@[gcongr]
theorem copoStar_mono [Fintype S] {s t : S} (hst : s ≤ t) : copoStar s ≤ copoStar t := by
  refine copo_sum_le_sum fun n _ ↦ ?_
  clear * - hst
  induction n with
  | zero => simp only [pow_zero, le_refl]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact copo_mul_le_mul ih hst

end CopoSemiring

section IdemCopo

variable {S : Type*} [CopoSemiring S]

/-- In an additively idempotent copo-semiring, the partial order equals the natural order. -/
theorem copo_le_iff_add_eq_right (hidem : ∀ a : S, a + a = a) {a b : S} :
    a ≤ b ↔ a + b = b := by
  constructor
  · intro hab
    exact le_antisymm
      (by simpa only [hidem b] using copo_add_le_add hab (le_refl b))
      (copo_le_add_left a b)
  · intro h
    rw [← h]
    exact copo_le_add_right a b

/-- Sum of two elements bounded by `c` is bounded by `c` when addition is idempotent. -/
theorem copo_add_le_of_idem (hidem : ∀ a : S, a + a = a) {a b c : S}
    (ha : a ≤ c) (hb : b ≤ c) : a + b ≤ c := by
  simpa only [hidem c] using copo_add_le_add ha hb

/-- Finite sums bounded pointwise by `c` are bounded by `c` when addition is idempotent. -/
theorem copo_sum_le_of_idem (hidem : ∀ a : S, a + a = a) {ι : Type*} {t : Finset ι}
    {f : ι → S} {c : S} (h : ∀ i ∈ t, f i ≤ c) : ∑ i ∈ t, f i ≤ c := by
  classical
  induction t using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact CopoSemiring.zero_le c
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact copo_add_le_of_idem hidem (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Construct an `IdemCommSemiring` from an additively idempotent `CopoSemiring` with
definitionally matching `CommSemiring` and `PartialOrder` structures. -/
@[expose, instance_reducible]
def copoToIdemCommSemiring (hidem : ∀ a : S, a + a = a) : IdemCommSemiring S where
  toCommSemiring := inferInstance
  toPartialOrder := inferInstance
  sup := (· + ·)
  le_sup_left := copo_le_add_right
  le_sup_right := copo_le_add_left
  sup_le _ _ _ ha hb := copo_add_le_of_idem hidem ha hb
  bot := 0
  bot_le := CopoSemiring.zero_le
  add_eq_sup _ _ := rfl

end IdemCopo

section CopiSemiring

variable {S : Type*} [CopiSemiring S]

/-- Every copi-semiring is additively idempotent: `1 ≤ 1 + 1 ≤ 1` forces `1 + 1 = 1`. -/
theorem CopiSemiring.add_idem (a : S) : a + a = a := by
  have h1 : (1 : S) + 1 = 1 :=
    le_antisymm (CopiSemiring.le_one (1 + 1)) (copo_le_add_right 1 1)
  calc a + a = a * 1 + a * 1 := by rw [mul_one]
    _ = a * (1 + 1) := (mul_add a 1 1).symm
    _ = a * 1 := by rw [h1]
    _ = a := mul_one a

/-- In every copi-semiring, the partial order coincides with the natural semilattice order. -/
theorem CopiSemiring.le_iff_add_eq_right {a b : S} : a ≤ b ↔ a + b = b :=
  copo_le_iff_add_eq_right CopiSemiring.add_idem

/-- In a finite copi-semiring, `copoStar s = 1` for every `s`. -/
theorem CopiSemiring.copoStar_eq_one [Fintype S] (s : S) : copoStar s = 1 :=
  le_antisymm (CopiSemiring.le_one _) (one_le_copoStar s)

/-- Every copi-semiring canonically yields an `IdemCommSemiring`. -/
@[instance_reducible]
def CopiSemiring.toIdemCommSemiring : IdemCommSemiring S :=
  copoToIdemCommSemiring CopiSemiring.add_idem

end CopiSemiring

section FinSup

/-- Finite-image sum `∑_{s ∈ range f} s` over an arbitrary index type `ι`.
In a finite idempotent copo-semiring, this computes the exact least upper bound `⨆ i, f i`. -/
noncomputable def finSup {S : Type*} [AddCommMonoid S] [Finite S] {ι : Type*} (f : ι → S) : S :=
  ∑ s ∈ (Set.toFinite (Set.range f)).toFinset, s

variable {S : Type*} [CopoSemiring S] [Finite S]

/-- Every value `f i` is bounded above by `finSup f`. -/
theorem le_finSup {ι : Type*} (f : ι → S) (i : ι) : f i ≤ finSup f := by
  unfold finSup
  exact copo_single_le_sum (f := id)
    ((Set.Finite.mem_toFinset _).2 (Set.mem_range_self i))

/-- `finSup f` is the least upper bound of `f` when addition is idempotent. -/
theorem finSup_le (hidem : ∀ a : S, a + a = a) {ι : Type*} {f : ι → S} {c : S}
    (h : ∀ i, f i ≤ c) : finSup f ≤ c := by
  unfold finSup
  refine copo_sum_le_of_idem hidem fun s hs ↦ ?_
  obtain ⟨i, rfl⟩ := (Set.Finite.mem_toFinset _).1 hs
  exact h i

/-- Characterization of `finSup f ≤ c` under idempotence. -/
theorem finSup_le_iff (hidem : ∀ a : S, a + a = a) {ι : Type*} {f : ι → S} {c : S} :
    finSup f ≤ c ↔ ∀ i, f i ≤ c :=
  ⟨fun h i ↦ (le_finSup f i).trans h, finSup_le hidem⟩

/-- Pointwise inequality implies `finSup` inequality. -/
theorem finSup_mono (hidem : ∀ a : S, a + a = a) {ι : Type*} {f g : ι → S}
    (h : ∀ i, f i ≤ g i) : finSup f ≤ finSup g :=
  finSup_le hidem fun i ↦ (h i).trans (le_finSup g i)

/-- Over a `Fintype` index set, `finSup f` equals the finite sum `∑ i, f i`. -/
theorem finSup_eq_sum (hidem : ∀ a : S, a + a = a) {ι : Type*} [Fintype ι] (f : ι → S) :
    finSup f = ∑ i : ι, f i :=
  le_antisymm
    (finSup_le hidem fun i ↦ copo_single_le_sum (Finset.mem_univ i))
    (copo_sum_le_of_idem hidem fun i _ ↦ le_finSup f i)

/-- `finSup` of the constant zero function is `0`. -/
theorem finSup_zero (hidem : ∀ a : S, a + a = a) {ι : Type*} :
    finSup (fun _ : ι ↦ (0 : S)) = 0 :=
  le_antisymm (finSup_le hidem fun _ ↦ le_refl 0) (CopoSemiring.zero_le _)

/-- `finSup` distributes over pointwise addition. -/
theorem finSup_add (hidem : ∀ a : S, a + a = a) {ι : Type*} (f g : ι → S) :
    finSup (fun i ↦ f i + g i) = finSup f + finSup g := by
  refine le_antisymm ?_ ?_
  · exact finSup_le hidem fun i ↦ copo_add_le_add (le_finSup f i) (le_finSup g i)
  · refine copo_add_le_of_idem hidem ?_ ?_
    · exact finSup_le hidem fun i ↦
        (copo_le_add_right (f i) (g i)).trans (le_finSup (fun j ↦ f j + g j) i)
    · exact finSup_le hidem fun i ↦
        (copo_le_add_left (f i) (g i)).trans (le_finSup (fun j ↦ f j + g j) i)

/-- Left multiplication distributes over arbitrary `finSup` joins. -/
theorem mul_finSup (hidem : ∀ a : S, a + a = a) {ι : Type*} (a : S) (f : ι → S) :
    a * finSup f = finSup (fun i ↦ a * f i) := by
  refine le_antisymm ?_ ?_
  · unfold finSup
    rw [Finset.mul_sum]
    refine copo_sum_le_of_idem hidem fun s hs ↦ ?_
    obtain ⟨i, rfl⟩ := (Set.Finite.mem_toFinset _).1 hs
    exact le_finSup (fun j ↦ a * f j) i
  · exact finSup_le hidem fun i ↦ CopoSemiring.mul_le_mul_left _ _ (le_finSup f i) a

/-- Right multiplication distributes over arbitrary `finSup` joins. -/
theorem finSup_mul (hidem : ∀ a : S, a + a = a) {ι : Type*} (f : ι → S) (b : S) :
    finSup f * b = finSup (fun i ↦ f i * b) := by
  rw [mul_comm, mul_finSup hidem]
  congr 1
  funext i
  exact mul_comm b (f i)

/-- Nested `finSup` joins commute. -/
theorem finSup_comm (hidem : ∀ a : S, a + a = a) {ι κ : Type*} (f : ι → κ → S) :
    finSup (fun i ↦ finSup (fun j ↦ f i j)) = finSup (fun j ↦ finSup (fun i ↦ f i j)) := by
  refine le_antisymm ?_ ?_
  · exact finSup_le hidem fun i ↦ finSup_le hidem fun j ↦
      (le_finSup (fun i' ↦ f i' j) i).trans (le_finSup (fun j' ↦ finSup fun i' ↦ f i' j') j)
  · exact finSup_le hidem fun j ↦ finSup_le hidem fun i ↦
      (le_finSup (fun j' ↦ f i j') j).trans (le_finSup (fun i' ↦ finSup fun j' ↦ f i' j') i)

/-- `finSup` over a singleton indicator picks out the value at `j`. -/
theorem finSup_ite_eq (hidem : ∀ a : S, a + a = a) {ι : Type*} [DecidableEq ι]
    (j : ι) (a : S) : finSup (fun i : ι ↦ if i = j then a else 0) = a := by
  refine le_antisymm ?_ ?_
  · refine finSup_le hidem fun i ↦ ?_
    split_ifs
    · exact le_rfl
    · exact CopoSemiring.zero_le a
  · simpa only [↓reduceIte] using le_finSup (fun i : ι ↦ if i = j then a else 0) j

/-- `finSup` over a reversed singleton indicator picks out the value at `j`. -/
theorem finSup_ite_eq' (hidem : ∀ a : S, a + a = a) {ι : Type*} [DecidableEq ι]
    (j : ι) (a : S) : finSup (fun i : ι ↦ if j = i then a else 0) = a := by
  refine le_antisymm ?_ ?_
  · refine finSup_le hidem fun i ↦ ?_
    split_ifs
    · exact le_rfl
    · exact CopoSemiring.zero_le a
  · simpa only [↓reduceIte] using le_finSup (fun i : ι ↦ if j = i then a else 0) j

/-- Reindexing `finSup` along a surjection preserves its value. -/
theorem finSup_comp_surjective (hidem : ∀ a : S, a + a = a) {ι κ : Type*} {e : ι → κ}
    (he : Function.Surjective e) (f : κ → S) :
    finSup (fun i ↦ f (e i)) = finSup f := by
  refine le_antisymm ?_ ?_
  · exact finSup_le hidem fun i ↦ le_finSup f (e i)
  · refine finSup_le hidem fun k ↦ ?_
    obtain ⟨i, rfl⟩ := he k
    exact le_finSup (fun j ↦ f (e j)) i

/-- `finSup` over a product type equals iterated `finSup`. -/
theorem finSup_prod (hidem : ∀ a : S, a + a = a) {ι κ : Type*} (f : ι × κ → S) :
    finSup f = finSup (fun i ↦ finSup (fun j ↦ f (i, j))) := by
  refine le_antisymm ?_ ?_
  · exact finSup_le hidem fun p ↦
      (le_finSup (fun j ↦ f (p.1, j)) p.2).trans (le_finSup (fun i ↦ finSup fun j ↦ f (i, j)) p.1)
  · exact finSup_le hidem fun i ↦ finSup_le hidem fun j ↦ le_finSup f (i, j)

end FinSup

/-- In a finite idempotent copo-semiring, `finSup (fun n : ℕ ↦ s ^ n) = copoStar s`. -/
theorem finSup_pow_eq_copoStar {S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (s : S) :
    finSup (fun n : ℕ ↦ s ^ n) = copoStar s := by
  refine le_antisymm (finSup_le hidem fun n ↦ pow_le_copoStar s n) ?_
  exact copo_sum_le_of_idem hidem fun n _ ↦ le_finSup (fun k : ℕ ↦ s ^ k) n

/-! ### Concrete Weight Semiring Examples (`main.tex:104-106`, `main.tex:124-126`) -/

/-- The Boolean semiring `⟨{0, 1}, ∨, ∧, 0, 1⟩` (`main.tex:105`). -/
@[ext]
structure BoolSemiring where
  /-- Underlying Boolean truth value. -/
  val : Bool
deriving DecidableEq

instance : Fintype BoolSemiring :=
  Fintype.ofEquiv Bool ⟨BoolSemiring.mk, BoolSemiring.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : CopiSemiring BoolSemiring where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.val || b.val⟩
  mul a b := ⟨a.val && b.val⟩
  le a b := a.val ≤ b.val
  add_assoc a b c := by cases a; cases b; cases c; ext; exact Bool.or_assoc _ _ _
  zero_add a := by cases a; ext; exact Bool.false_or _
  add_zero a := by cases a; ext; exact Bool.or_false _
  add_comm a b := by cases a; cases b; ext; exact Bool.or_comm _ _
  left_distrib a b c := by cases a; cases b; cases c; ext; exact Bool.and_or_distrib_left _ _ _
  right_distrib a b c := by cases a; cases b; cases c; ext; exact Bool.and_or_distrib_right _ _ _
  zero_mul a := by cases a with | mk av => ext; exact Bool.false_and av
  mul_zero a := by cases a with | mk av => ext; exact Bool.and_false av
  mul_assoc a b c := by cases a; cases b; cases c; ext; exact Bool.and_assoc _ _ _
  one_mul a := by cases a with | mk av => ext; exact Bool.true_and av
  mul_one a := by cases a with | mk av => ext; exact Bool.and_true av
  mul_comm a b := by cases a; cases b; ext; exact Bool.and_comm _ _
  nsmul n x := Nat.rec ⟨false⟩ (fun _ acc ↦ ⟨acc.val || x.val⟩) n
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  npow n x := Nat.rec ⟨true⟩ (fun _ acc ↦ ⟨acc.val && x.val⟩) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  le_refl a := le_refl a.val
  le_trans _ _ _ hab hbc := Bool.le_trans hab hbc
  le_antisymm a b hab hba := by cases a; cases b; congr 1; exact le_antisymm hab hba
  add_le_add_left a b hab c := by
    cases a with | mk av => cases b with | mk bv => cases c with | mk cv =>
    have hab' : av ≤ bv := hab
    change (cv || av) ≤ (cv || bv)
    cases av <;> cases bv <;> cases cv <;> simp_all only [Bool.or_false, Bool.or_true,
      le_refl, Bool.false_le]
  mul_le_mul_left a b hab c := by
    cases a with | mk av => cases b with | mk bv => cases c with | mk cv =>
    have hab' : av ≤ bv := hab
    change (cv && av) ≤ (cv && bv)
    cases av <;> cases bv <;> cases cv <;> simp_all only [Bool.and_false, Bool.and_true,
      le_refl, Bool.false_le]
  zero_le a := Bool.false_le a.val
  le_one a := Bool.le_true a.val

/-- The finite tropical semiring `{0, 1, …, n} ∪ {∞}` (`main.tex:125`):
addition is `min`, multiplication is truncated addition (`a + b = ∞` when `a + b > n`),
`0` is the multiplicative identity, and `∞` is the annihilator and least element. -/
inductive FinTropical (n : ℕ) where
  /-- Finite weight `k ≤ n`. -/
  | fin (k : Fin (n + 1)) : FinTropical n
  /-- Annihilator `∞` (cut-off threshold). -/
  | infty : FinTropical n
deriving DecidableEq

/-- Order-embedding of `FinTropical n` into `ℕ` sending `∞ ↦ 0` and `k ↦ n + 1 - k`. -/
@[expose] def FinTropical.rank {n : ℕ} : FinTropical n → ℕ
  | .infty => 0
  | .fin k => n + 1 - k.val

/-- Injectivity of `FinTropical.rank`. -/
theorem FinTropical.rank_injective {n : ℕ} :
    Function.Injective (FinTropical.rank (n := n)) := by
  intro a b h
  cases a with
  | infty =>
    cases b with
    | infty => rfl
    | fin k => simp only [rank] at h; omega
  | fin k =>
    cases b with
    | infty => simp only [rank] at h; omega
    | fin m =>
      simp only [rank] at h
      congr 1
      ext
      omega

instance {n : ℕ} : Fintype (FinTropical n) :=
  Fintype.ofEquiv (Fin (n + 2))
    { toFun := fun i ↦
        if h : i.val = 0 then .infty else .fin ⟨i.val - 1, by omega⟩
      invFun := fun x ↦
        match x with
        | .infty => ⟨0, by omega⟩
        | .fin k => ⟨k.val + 1, by omega⟩
      left_inv := fun i ↦ by
        by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte]; ext; exact h.symm
        · simp only [h, ↓reduceDIte]; ext; dsimp only; omega
      right_inv := fun x ↦ by
        cases x with
        | infty => rfl
        | fin k =>
          have h : ¬ k.val + 1 = 0 := by omega
          simp only [h, ↓reduceDIte]
          congr 1 }

/-- Semiring addition (`min`) on `FinTropical n`. -/
@[expose] def FinTropical.tropAdd {n : ℕ} : FinTropical n → FinTropical n → FinTropical n
  | .infty, y => y
  | x, .infty => x
  | .fin a, .fin b => .fin ⟨min a.val b.val, lt_of_le_of_lt (min_le_left _ _) a.isLt⟩

/-- Semiring multiplication (truncated addition) on `FinTropical n`. -/
@[expose] def FinTropical.tropMul {n : ℕ} : FinTropical n → FinTropical n → FinTropical n
  | .infty, _ => .infty
  | _, .infty => .infty
  | .fin a, .fin b =>
    if h : a.val + b.val ≤ n then .fin ⟨a.val + b.val, Nat.lt_succ_of_le h⟩ else .infty

private lemma FinTropical.tropAdd_infty_right {n : ℕ} (x : FinTropical n) :
    x.tropAdd .infty = x := by
  cases x <;> rfl

private lemma FinTropical.tropMul_infty_right {n : ℕ} (x : FinTropical n) :
    x.tropMul .infty = .infty := by
  cases x <;> rfl

/-- Commutativity of truncated addition on `FinTropical n`. -/
theorem FinTropical.tropMul_comm {n : ℕ} (x y : FinTropical n) :
    x.tropMul y = y.tropMul x := by
  cases x with
  | infty => cases y <;> rfl
  | fin a =>
    cases y with
    | infty => rfl
    | fin b =>
      simp only [FinTropical.tropMul]
      by_cases h : a.val + b.val ≤ n
      · have h' : b.val + a.val ≤ n := by omega
        simp only [h, h', ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      · have h' : ¬ b.val + a.val ≤ n := by omega
        simp only [h, h', ↓reduceDIte]

/-- Left distributivity of `tropMul` over `tropAdd` on `FinTropical n`. -/
theorem FinTropical.tropMul_left_distrib {n : ℕ} (a b c : FinTropical n) :
    a.tropMul (b.tropAdd c) = (a.tropMul b).tropAdd (a.tropMul c) := by
  cases a with
  | infty => rfl
  | fin a =>
    cases b with
    | infty => rfl
    | fin b =>
      cases c with
      | infty =>
        rw [FinTropical.tropAdd_infty_right, FinTropical.tropMul_infty_right,
          FinTropical.tropAdd_infty_right]
      | fin c =>
        simp only [FinTropical.tropAdd, FinTropical.tropMul]
        by_cases hb : a.val + b.val ≤ n <;> by_cases hc : a.val + c.val ≤ n
        · have hmin : a.val + min b.val c.val ≤ n := by omega
          simp only [hb, hc, hmin, ↓reduceDIte]
          change FinTropical.fin _ = FinTropical.fin _
          congr 1; apply Fin.ext; dsimp only; omega
        · have hmin : a.val + min b.val c.val ≤ n := by omega
          simp only [hb, hc, hmin, ↓reduceDIte]
          change FinTropical.fin _ = FinTropical.fin _
          congr 1; apply Fin.ext; dsimp only; omega
        · have hmin : a.val + min b.val c.val ≤ n := by omega
          simp only [hb, hc, hmin, ↓reduceDIte]
          change FinTropical.fin _ = FinTropical.fin _
          congr 1; apply Fin.ext; dsimp only; omega
        · have hmin : ¬ a.val + min b.val c.val ≤ n := by omega
          simp only [hb, hc, hmin, ↓reduceDIte]

/-- Associativity of `tropMul` on `FinTropical n`. -/
theorem FinTropical.tropMul_assoc {n : ℕ} (a b c : FinTropical n) :
    (a.tropMul b).tropMul c = a.tropMul (b.tropMul c) := by
  cases a with
  | infty => rfl
  | fin a =>
    cases b with
    | infty => rfl
    | fin b =>
      cases c with
      | infty =>
        simp only [FinTropical.tropMul]
        split_ifs <;> rfl
      | fin c =>
        simp only [FinTropical.tropMul]
        by_cases hab : a.val + b.val ≤ n <;> by_cases hbc : b.val + c.val ≤ n
        · simp only [hab, hbc, ↓reduceDIte]
          by_cases habc : a.val + b.val + c.val ≤ n
          · have habc' : a.val + (b.val + c.val) ≤ n := by omega
            simp only [habc, habc', ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
          · have habc' : ¬ a.val + (b.val + c.val) ≤ n := by omega
            simp only [habc, habc', ↓reduceDIte]
        · simp only [hab, hbc, ↓reduceDIte]
          have habc : ¬ a.val + b.val + c.val ≤ n := by omega
          simp only [habc, ↓reduceDIte]
        · simp only [hab, hbc, ↓reduceDIte]
          have habc : ¬ a.val + (b.val + c.val) ≤ n := by omega
          simp only [habc, ↓reduceDIte]
        · simp only [hab, hbc, ↓reduceDIte]

instance {n : ℕ} : CopiSemiring (FinTropical n) where
  zero := .infty
  one := .fin ⟨0, Nat.zero_lt_succ n⟩
  add := FinTropical.tropAdd
  mul := FinTropical.tropMul
  le a b := a.rank ≤ b.rank
  add_assoc a b c := by
    cases a <;> cases b <;> cases c <;> try rfl
    change FinTropical.fin ⟨min (min _ _) _, _⟩ = FinTropical.fin ⟨min _ (min _ _), _⟩
    congr 1; apply Fin.ext; dsimp only; exact min_assoc _ _ _
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by
    cases a <;> cases b <;> try rfl
    change FinTropical.fin ⟨min _ _, _⟩ = FinTropical.fin ⟨min _ _, _⟩
    congr 1; apply Fin.ext; dsimp only; exact min_comm _ _
  left_distrib a b c := FinTropical.tropMul_left_distrib a b c
  right_distrib a b c := by
    change (a.tropAdd b).tropMul c = (a.tropMul c).tropAdd (b.tropMul c)
    rw [FinTropical.tropMul_comm, FinTropical.tropMul_comm a c, FinTropical.tropMul_comm b c]
    exact FinTropical.tropMul_left_distrib c a b
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := FinTropical.tropMul_assoc a b c
  one_mul a := by
    cases a with
    | infty => rfl
    | fin a =>
      change FinTropical.tropMul (.fin ⟨0, Nat.zero_lt_succ n⟩) (.fin a) = .fin a
      have h : 0 + a.val ≤ n := by omega
      simp only [FinTropical.tropMul, h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
  mul_one a := by
    cases a with
    | infty => rfl
    | fin a =>
      change FinTropical.tropMul (.fin a) (.fin ⟨0, Nat.zero_lt_succ n⟩) = .fin a
      have h : a.val + 0 ≤ n := by omega
      simp only [FinTropical.tropMul, h, ↓reduceDIte]
      congr 1
  mul_comm a b := FinTropical.tropMul_comm a b
  nsmul k x := Nat.rec .infty (fun _ acc ↦ acc.tropAdd x) k
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  npow k x := Nat.rec (.fin ⟨0, Nat.zero_lt_succ n⟩) (fun _ acc ↦ acc.tropMul x) k
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ hab hba := FinTropical.rank_injective (le_antisymm hab hba)
  add_le_add_left a b hab c := by
    have hab' : a.rank ≤ b.rank := hab
    change (c.tropAdd a).rank ≤ (c.tropAdd b).rank
    cases a <;> cases b <;> cases c <;>
      simp only [FinTropical.tropAdd, FinTropical.rank] at hab' ⊢ <;> omega
  mul_le_mul_left a b hab c := by
    have hab' : a.rank ≤ b.rank := hab
    change (c.tropMul a).rank ≤ (c.tropMul b).rank
    cases c with
    | infty => exact Nat.le_refl _
    | fin c =>
      cases a with
      | infty => exact Nat.zero_le _
      | fin a =>
        cases b with
        | infty => simp only [FinTropical.rank] at hab'; omega
        | fin b =>
          simp only [FinTropical.rank] at hab'
          simp only [FinTropical.tropMul]
          by_cases ha : c.val + a.val ≤ n
          · have hb : c.val + b.val ≤ n := by omega
            simp only [ha, hb, ↓reduceDIte, FinTropical.rank]; omega
          · simp only [ha, ↓reduceDIte, FinTropical.rank, Nat.zero_le]
  zero_le _ := Nat.zero_le _
  le_one a := by
    change a.rank ≤ (FinTropical.fin ⟨0, Nat.zero_lt_succ n⟩).rank
    cases a with
    | infty => exact Nat.zero_le _
    | fin k => simp only [FinTropical.rank]; omega

private lemma FinTropical.zero_eq_infty {n : ℕ} : (0 : FinTropical n) = .infty := rfl
private lemma FinTropical.one_eq_fin_zero {n : ℕ} :
    (1 : FinTropical n) = .fin ⟨0, Nat.zero_lt_succ n⟩ := rfl
private lemma FinTropical.mul_eq_tropMul {n : ℕ} (a b : FinTropical n) :
    a * b = a.tropMul b := rfl

/-- Every non-unit element of `FinTropical n` is nilpotent (`main.tex:125`). -/
theorem FinTropical.nilpotent {n : ℕ} (s : FinTropical n) (hs : s ≠ 1) :
    ∃ k : ℕ, s ^ k = 0 := by
  cases s with
  | infty => exact ⟨1, by rw [pow_one, FinTropical.zero_eq_infty]⟩
  | fin m =>
    have hm : 0 < m.val := by
      by_contra h
      apply hs
      rw [FinTropical.one_eq_fin_zero]
      congr 1; apply Fin.ext; dsimp only; omega
    refine ⟨n + 1, ?_⟩
    have hpow : ∀ k : ℕ, (FinTropical.fin m : FinTropical n) ^ k =
        if h : k * m.val ≤ n then FinTropical.fin ⟨k * m.val, Nat.lt_succ_of_le h⟩ else .infty := by
      intro k
      induction k with
      | zero =>
        have h0 : 0 * m.val ≤ n := by omega
        rw [pow_zero, FinTropical.one_eq_fin_zero]
        simp only [h0, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      | succ k ih =>
        rw [pow_succ, ih, FinTropical.mul_eq_tropMul]
        split_ifs with hk hsucc
        · simp only [FinTropical.tropMul]
          have hadd : k * m.val + m.val ≤ n := by nlinarith
          simp only [hadd, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; nlinarith
        · simp only [FinTropical.tropMul]
          have hadd : ¬ k * m.val + m.val ≤ n := by nlinarith
          simp only [hadd, ↓reduceDIte]
        · exfalso; apply hk; nlinarith
        · rfl
    rw [hpow (n + 1), FinTropical.zero_eq_infty]
    have hgt : ¬ (n + 1) * m.val ≤ n := by nlinarith
    simp only [hgt, ↓reduceDIte]

/-- The `(n + 1)`-element finite Łukasiewicz semiring (`main.tex:125`), represented by
numerators `k ∈ {0, …, n}` for fractions `k / n` with `max` as addition and truncated
Łukasiewicz t-norm `(a, b) ↦ max(0, a + b - n)` as multiplication. -/
@[ext]
structure FinLukasiewicz (n : ℕ) where
  /-- Numerator `k ∈ {0, …, n}` representing `k / n`. -/
  val : Fin (n + 1)
deriving DecidableEq

instance {n : ℕ} : Fintype (FinLukasiewicz n) :=
  Fintype.ofEquiv (Fin (n + 1)) ⟨FinLukasiewicz.mk, FinLukasiewicz.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance {n : ℕ} : CopiSemiring (FinLukasiewicz n) where
  zero := ⟨⟨0, Nat.zero_lt_succ n⟩⟩
  one := ⟨⟨n, Nat.lt_succ_self n⟩⟩
  add a b := ⟨⟨max a.val.val b.val.val, max_lt a.val.isLt b.val.isLt⟩⟩
  mul a b := ⟨⟨a.val.val + b.val.val - n, by omega⟩⟩
  le a b := a.val.val ≤ b.val.val
  add_assoc a b c := by ext; exact max_assoc _ _ _
  zero_add a := by ext; exact Nat.zero_max _
  add_zero a := by ext; exact Nat.max_zero _
  add_comm a b := by ext; exact max_comm _ _
  left_distrib a b c := by
    ext
    change a.val.val + max b.val.val c.val.val - n =
      max (a.val.val + b.val.val - n) (a.val.val + c.val.val - n)
    omega
  right_distrib a b c := by
    ext
    change max a.val.val b.val.val + c.val.val - n =
      max (a.val.val + c.val.val - n) (b.val.val + c.val.val - n)
    omega
  zero_mul a := by ext; change 0 + a.val.val - n = 0; omega
  mul_zero a := by ext; change a.val.val + 0 - n = 0; omega
  mul_assoc a b c := by
    ext
    change (a.val.val + b.val.val - n) + c.val.val - n =
      a.val.val + (b.val.val + c.val.val - n) - n
    omega
  one_mul a := by ext; change n + a.val.val - n = a.val.val; omega
  mul_one a := by ext; change a.val.val + n - n = a.val.val; omega
  mul_comm a b := by ext; change a.val.val + b.val.val - n = b.val.val + a.val.val - n; omega
  nsmul k x := Nat.rec ⟨⟨0, Nat.zero_lt_succ n⟩⟩
    (fun _ acc ↦ ⟨⟨max acc.val.val x.val.val, max_lt acc.val.isLt x.val.isLt⟩⟩) k
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  npow k x := Nat.rec ⟨⟨n, Nat.lt_succ_self n⟩⟩
    (fun _ acc ↦ ⟨⟨acc.val.val + x.val.val - n, by omega⟩⟩) k
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  le_antisymm a b hab hba := by ext; exact le_antisymm hab hba
  add_le_add_left a b hab c := by
    have hab' : a.val.val ≤ b.val.val := hab
    change max c.val.val a.val.val ≤ max c.val.val b.val.val
    omega
  mul_le_mul_left a b hab c := by
    have hab' : a.val.val ≤ b.val.val := hab
    change c.val.val + a.val.val - n ≤ c.val.val + b.val.val - n
    omega
  zero_le _ := Nat.zero_le _
  le_one a := Nat.le_of_lt_succ a.val.isLt

private lemma FinLukasiewicz.val_zero {n : ℕ} : (0 : FinLukasiewicz n).val.val = 0 := rfl
private lemma FinLukasiewicz.val_one {n : ℕ} : (1 : FinLukasiewicz n).val.val = n := rfl
private lemma FinLukasiewicz.val_mul {n : ℕ} (a b : FinLukasiewicz n) :
    (a * b).val.val = a.val.val + b.val.val - n := rfl

/-- Every non-unit element of `FinLukasiewicz n` is nilpotent (`main.tex:125`). -/
theorem FinLukasiewicz.nilpotent {n : ℕ} (s : FinLukasiewicz n) (hs : s ≠ 1) :
    ∃ k : ℕ, s ^ k = 0 := by
  have hlt : s.val.val < n := by
    have hle : s.val.val ≤ n := Nat.le_of_lt_succ s.val.isLt
    by_contra h
    apply hs
    ext
    rw [FinLukasiewicz.val_one]
    omega
  refine ⟨n, ?_⟩
  have hpow : ∀ k : ℕ, (s ^ k).val.val ≤ n - k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, FinLukasiewicz.val_one]
      omega
    | succ k ih =>
      rw [pow_succ, FinLukasiewicz.val_mul]
      omega
  have h0 : (s ^ n).val.val = 0 := by
    have := hpow n
    omega
  ext
  rw [FinLukasiewicz.val_zero]
  exact h0

/-- The 3-element truncated semiring `{0, 1, 2}` with `a + b = min(a + b, 2)`,
`a * b = min(a * b, 2)`, and order `0 ≤ 1 ≤ 2`. It is a finite copo-semiring which is
neither additively idempotent nor integral. -/
inductive TruncThree where
  /-- Zero element `0`. -/
  | zero : TruncThree
  /-- Multiplicative unit `1`. -/
  | one : TruncThree
  /-- Truncated top element `2`. -/
  | two : TruncThree
deriving DecidableEq

/-- Numerical value of `TruncThree` in `ℕ`. -/
@[expose] def TruncThree.toNat : TruncThree → ℕ
  | .zero => 0
  | .one => 1
  | .two => 2

/-- Truncated addition on `TruncThree`. -/
@[expose] def TruncThree.tAdd : TruncThree → TruncThree → TruncThree
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .two
  | .two, _ => .two
  | _, .two => .two

/-- Truncated multiplication on `TruncThree`. -/
@[expose] def TruncThree.tMul : TruncThree → TruncThree → TruncThree
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .two, .two => .two

instance : Fintype TruncThree :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i ↦
        match i with
        | ⟨0, _⟩ => .zero
        | ⟨1, _⟩ => .one
        | ⟨2, _⟩ => .two
      invFun := fun x ↦
        match x with
        | .zero => ⟨0, by decide⟩
        | .one => ⟨1, by decide⟩
        | .two => ⟨2, by decide⟩
      left_inv := fun i ↦ by
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance : CopoSemiring TruncThree where
  zero := .zero
  one := .one
  add := TruncThree.tAdd
  mul := TruncThree.tMul
  le a b := a.toNat ≤ b.toNat
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  nsmul k x := Nat.rec .zero (fun _ acc ↦ acc.tAdd x) k
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  npow k x := Nat.rec .one (fun _ acc ↦ acc.tMul x) k
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  le_antisymm a b hab hba := by
    have h1 : a.toNat ≤ b.toNat := hab
    have h2 : b.toNat ≤ a.toNat := hba
    cases a <;> cases b <;> simp only [TruncThree.toNat] at h1 h2 <;> first | rfl | omega
  add_le_add_left a b hab c := by
    have hab' : a.toNat ≤ b.toNat := hab
    change (c.tAdd a).toNat ≤ (c.tAdd b).toNat
    cases a <;> cases b <;> cases c <;>
      simp only [TruncThree.toNat, TruncThree.tAdd] at hab' ⊢ <;> omega
  mul_le_mul_left a b hab c := by
    have hab' : a.toNat ≤ b.toNat := hab
    change (c.tMul a).toNat ≤ (c.tMul b).toNat
    cases a <;> cases b <;> cases c <;>
      simp only [TruncThree.toNat, TruncThree.tMul] at hab' ⊢ <;> omega
  zero_le a := by cases a <;> exact Nat.zero_le _

/-- `TruncThree` is not additively idempotent: `1 + 1 = two ≠ 1`. -/
theorem TruncThree.one_add_one_ne_one : (1 : TruncThree) + 1 ≠ 1 := by
  decide

/-- The 3-element idempotent non-integral copo-semiring `{0 < 1 < ⊤}` with `max` as addition
and `0 * x = 0`, `1 * x = x`, `⊤ * ⊤ = ⊤`, witnessing sharpness of integrality (`main.tex:606`). -/
inductive IdemThree where
  /-- Zero element `0`. -/
  | zero : IdemThree
  /-- Multiplicative identity `1`. -/
  | one : IdemThree
  /-- Non-integral top element `⊤ > 1`. -/
  | top : IdemThree
deriving DecidableEq

/-- Numerical rank of `IdemThree` in `ℕ`. -/
@[expose] def IdemThree.toNat : IdemThree → ℕ
  | .zero => 0
  | .one => 1
  | .top => 2

/-- Addition (`max`) on `IdemThree`. -/
@[expose] def IdemThree.iAdd : IdemThree → IdemThree → IdemThree
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .one
  | .top, _ => .top
  | _, .top => .top

/-- Multiplication on `IdemThree`. -/
@[expose] def IdemThree.iMul : IdemThree → IdemThree → IdemThree
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .top, .top => .top

instance : Fintype IdemThree :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun i ↦
        match i with
        | ⟨0, _⟩ => .zero
        | ⟨1, _⟩ => .one
        | ⟨2, _⟩ => .top
      invFun := fun x ↦
        match x with
        | .zero => ⟨0, by decide⟩
        | .one => ⟨1, by decide⟩
        | .top => ⟨2, by decide⟩
      left_inv := fun i ↦ by
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
      right_inv := fun x ↦ by cases x <;> rfl }

instance : CopoSemiring IdemThree where
  zero := .zero
  one := .one
  add := IdemThree.iAdd
  mul := IdemThree.iMul
  le a b := a.toNat ≤ b.toNat
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  nsmul k x := Nat.rec .zero (fun _ acc ↦ acc.iAdd x) k
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  npow k x := Nat.rec .one (fun _ acc ↦ acc.iMul x) k
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  le_refl _ := Nat.le_refl _
  le_trans _ _ _ := Nat.le_trans
  le_antisymm a b hab hba := by
    have h1 : a.toNat ≤ b.toNat := hab
    have h2 : b.toNat ≤ a.toNat := hba
    cases a <;> cases b <;> simp only [IdemThree.toNat] at h1 h2 <;> first | rfl | omega
  add_le_add_left a b hab c := by
    have hab' : a.toNat ≤ b.toNat := hab
    change (c.iAdd a).toNat ≤ (c.iAdd b).toNat
    cases a <;> cases b <;> cases c <;>
      simp only [IdemThree.toNat, IdemThree.iAdd] at hab' ⊢ <;> omega
  mul_le_mul_left a b hab c := by
    have hab' : a.toNat ≤ b.toNat := hab
    change (c.iMul a).toNat ≤ (c.iMul b).toNat
    cases a <;> cases b <;> cases c <;>
      simp only [IdemThree.toNat, IdemThree.iMul] at hab' ⊢ <;> omega
  zero_le a := by cases a <;> exact Nat.zero_le _

/-- `IdemThree` is additively idempotent. -/
theorem IdemThree.add_idem (a : IdemThree) : a + a = a := by
  cases a <;> rfl

/-- `IdemThree` is not integral: `⊤ ≰ 1`. -/
theorem IdemThree.not_top_le_one : ¬ (IdemThree.top ≤ 1) := by
  change ¬ (2 ≤ 1)
  omega

end Papers.arxiv_2407_07570
