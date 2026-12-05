module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, Shannon M. Tefft, "Ducci on
   $\mathbb{Z}_m^n$ and the Maximum Length for $n$ Odd", arXiv:2403.05319,
   https://arxiv.org/abs/2403.05319. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DucciSequence.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Predecessors and Odd-Modulus Tail Length for Odd-Length Ducci Sequences

This module formalizes Section 2 (`Background`) of Lewis and Tefft, *Ducci on $\mathbb{Z}_m^n$
and the Maximum Length for $n$ Odd* (`arXiv:2403.05319`), establishing the predecessor structure
of `Ducci.step n (ZMod m)` for odd tuple length `n`:

1. **Predecessors and half-modulus shifts**: definitions `IsPredecessor`, `HasPredecessor`,
   `predecessors`, and `halfShift`, and the characterization that for odd `n` and even `m > 0`,
   every tuple with a predecessor has exactly `2` predecessors, namely `x` and `halfShift x`
   (`predecessors_eq_pair_of_odd_even`, `ncard_predecessors_eq_two_of_odd_even`).
2. **Characterization of tuples with a predecessor**: parity bridge lemmas on `ZMod m` for even
   `m > 0`, the binomial-sum count of even-sum tuples (`ncard_even_sum_tuples_eq`), and the
   equivalence `HasPredecessor x ↔ Even (∑ i, x i)` (`hasPredecessor_iff_even_sum`,
   `hasPredecessor_iff_even_val_sum`).
3. **Odd modulus**: the explicit alternating predecessor `oddModulusBasicPred` of the basic tuple
   `(0, ..., 0, 1)`, proving `Ducci.maxLen n m = 0` for odd `n` and odd `m`
   (`maxLen_eq_zero_of_odd_odd`), together with `Ducci.cycleSubgroup n m = ⊤` and uniqueness of
   predecessors.

## Main declarations

* `Papers.arxiv_2403_05319.IsPredecessor`, `Papers.arxiv_2403_05319.HasPredecessor`,
  `Papers.arxiv_2403_05319.predecessors`, `Papers.arxiv_2403_05319.halfShift`.
* `Papers.arxiv_2403_05319.step_halfShift_eq`, `Papers.arxiv_2403_05319.halfShift_ne_self`,
  `Papers.arxiv_2403_05319.predecessors_eq_pair_of_odd_even`,
  `Papers.arxiv_2403_05319.ncard_predecessors_eq_two_of_odd_even`.
* `Papers.arxiv_2403_05319.even_zmod_iff_even_val`,
  `Papers.arxiv_2403_05319.odd_zmod_iff_odd_val`,
  `Papers.arxiv_2403_05319.not_even_zmod_iff_odd`,
  `Papers.arxiv_2403_05319.even_sum_zmod_iff_even_sum_val`,
  `Papers.arxiv_2403_05319.odd_sum_zmod_iff_odd_sum_val`.
* `Papers.arxiv_2403_05319.sum_choose_even_eq_two_pow`,
  `Papers.arxiv_2403_05319.ncard_even_sum_tuples_eq`,
  `Papers.arxiv_2403_05319.hasPredecessor_iff_even_sum`,
  `Papers.arxiv_2403_05319.hasPredecessor_iff_even_val_sum`.
* `Papers.arxiv_2403_05319.oddModulusBasicPred`,
  `Papers.arxiv_2403_05319.step_oddModulusBasicPred`,
  `Papers.arxiv_2403_05319.maxLen_eq_zero_of_odd_odd`,
  `Papers.arxiv_2403_05319.cycleSet_eq_univ_of_odd_odd`,
  `Papers.arxiv_2403_05319.cycleSubgroup_eq_top_of_odd_odd`,
  `Papers.arxiv_2403_05319.step_bijective_of_odd_odd`,
  `Papers.arxiv_2403_05319.existsUnique_predecessor_of_odd_odd`.

## Source correspondence

`main.tex` (`arXiv:2403.05319`, Section 2 `Background`):

* `main.tex:102` (predecessor definition): `IsPredecessor`, `HasPredecessor`, `predecessors`.
* `main.tex:174-208`: `halfShift`, `step_halfShift_eq`,
  `halfShift_ne_self`, `predecessors_eq_pair_of_odd_even`,
  `ncard_predecessors_eq_two_of_odd_even`.
* `main.tex:222-286`: `sum_choose_even_eq_two_pow`,
  `ncard_even_sum_tuples_eq`, `hasPredecessor_iff_even_sum`, `hasPredecessor_iff_even_val_sum`.
* `main.tex:294-306`: `oddModulusBasicPred`,
  `step_oddModulusBasicPred`, `maxLen_eq_zero_of_odd_odd`, `cycleSet_eq_univ_of_odd_odd`,
  `cycleSubgroup_eq_top_of_odd_odd`, `step_bijective_of_odd_odd`,
  `existsUnique_predecessor_of_odd_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05319

open PaperLib

/-! ### Predecessors and Half-Modulus Shift -/

/-- A tuple `v : Fin n → ZMod m` is a predecessor of `u` if one Ducci step maps `v` to `u`. -/
def IsPredecessor {n m : ℕ} (v u : Fin n → ZMod m) : Prop :=
  Ducci.step n (ZMod m) v = u

/-- Definitional unfolding of `IsPredecessor`. -/
theorem isPredecessor_def {n m : ℕ} (v u : Fin n → ZMod m) :
    IsPredecessor v u = (Ducci.step n (ZMod m) v = u) := by
  rfl

/-- Characterization of `IsPredecessor`. -/
@[simp, grind =]
theorem isPredecessor_iff {n m : ℕ} (v u : Fin n → ZMod m) :
    IsPredecessor v u ↔ Ducci.step n (ZMod m) v = u := by
  rfl

/-- A tuple `u : Fin n → ZMod m` has a predecessor if it lies in the image of `Ducci.step`. -/
def HasPredecessor {n m : ℕ} (u : Fin n → ZMod m) : Prop :=
  ∃ v : Fin n → ZMod m, IsPredecessor v u

/-- Definitional unfolding of `HasPredecessor`. -/
theorem hasPredecessor_def {n m : ℕ} (u : Fin n → ZMod m) :
    HasPredecessor u = ∃ v : Fin n → ZMod m, IsPredecessor v u := by
  rfl

/-- Characterization of `HasPredecessor`. -/
@[simp, grind =]
theorem hasPredecessor_iff {n m : ℕ} (u : Fin n → ZMod m) :
    HasPredecessor u ↔ ∃ v : Fin n → ZMod m, Ducci.step n (ZMod m) v = u := by
  rfl

/-- The set of all predecessors of `u : Fin n → ZMod m` under `Ducci.step`. -/
def predecessors {n m : ℕ} (u : Fin n → ZMod m) : Set (Fin n → ZMod m) :=
  {v | IsPredecessor v u}

/-- Definitional unfolding of `predecessors`. -/
theorem predecessors_def {n m : ℕ} (u : Fin n → ZMod m) :
    predecessors u = {v | IsPredecessor v u} := by
  rfl

/-- Membership characterization for `predecessors`. -/
@[simp, grind =]
theorem mem_predecessors_iff {n m : ℕ} (v u : Fin n → ZMod m) :
    v ∈ predecessors u ↔ Ducci.step n (ZMod m) v = u := by
  rfl

/-- Coordinatewise translation of `x : Fin n → ZMod m` by `m / 2`. -/
def halfShift {n m : ℕ} (x : Fin n → ZMod m) : Fin n → ZMod m :=
  fun i ↦ ((m / 2 : ℕ) : ZMod m) + x i

/-- Definitional unfolding of `halfShift`. -/
theorem halfShift_def {n m : ℕ} (x : Fin n → ZMod m) :
    halfShift x = fun i ↦ ((m / 2 : ℕ) : ZMod m) + x i := by
  rfl

/-- Coordinate evaluation of `halfShift`. -/
@[simp, grind =]
theorem halfShift_apply {n m : ℕ} (x : Fin n → ZMod m) (i : Fin n) :
    halfShift x i = ((m / 2 : ℕ) : ZMod m) + x i := by
  rfl

private theorem half_add_half_zmod {m : ℕ} (hm : Even m) :
    ((m / 2 : ℕ) : ZMod m) + ((m / 2 : ℕ) : ZMod m) = 0 := by
  obtain ⟨k, hk⟩ := hm
  have hhalf : m / 2 = k := by omega
  rw [hhalf, ← Nat.cast_add, ← hk, ZMod.natCast_self]

private theorem neg_half_zmod {m : ℕ} (hm : Even m) :
    -(((m / 2 : ℕ) : ZMod m)) = ((m / 2 : ℕ) : ZMod m) :=
  neg_eq_iff_add_eq_zero.mpr (half_add_half_zmod hm)

/-- For even `m`, shifting all coordinates by `m / 2` leaves `Ducci.step` invariant. -/
theorem step_halfShift_eq {n m : ℕ} (hm : Even m) (x : Fin n → ZMod m) :
    Ducci.step n (ZMod m) (halfShift x) = Ducci.step n (ZMod m) x := by
  ext i
  rw [Ducci.step_apply, Ducci.step_apply, halfShift_apply, halfShift_apply]
  have h2 : ((m / 2 : ℕ) : ZMod m) + ((m / 2 : ℕ) : ZMod m) = 0 := half_add_half_zmod hm
  calc ((m / 2 : ℕ) : ZMod m) + x i + (((m / 2 : ℕ) : ZMod m) + x (finRotate n i))
      = (((m / 2 : ℕ) : ZMod m) + ((m / 2 : ℕ) : ZMod m)) + (x i + x (finRotate n i)) := by ring
    _ = 0 + (x i + x (finRotate n i)) := by rw [h2]
    _ = x i + x (finRotate n i) := zero_add _

/-- For `n ≠ 0` and positive even `m`, `halfShift x` is distinct from `x`. -/
theorem halfShift_ne_self {n m : ℕ} [NeZero n] [NeZero m] (hm : Even m) (x : Fin n → ZMod m) :
    halfShift x ≠ x := by
  intro h
  have h0 : ((m / 2 : ℕ) : ZMod m) + x 0 = x 0 := by
    simpa [halfShift_apply] using congrFun h 0
  have hzero : ((m / 2 : ℕ) : ZMod m) = 0 := add_eq_right.mp h0
  have hdvd : m ∣ m / 2 := (ZMod.natCast_eq_zero_iff (m / 2) m).mp hzero
  obtain ⟨k, hk⟩ := hm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : m / 2 < m := by omega
  have hpos : 0 < m / 2 := by omega
  exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hlt)

private theorem finRotate_iterate_zero {n : ℕ} [NeZero n] (k : ℕ) :
    ((finRotate n)^[k] (0 : Fin n) : ℕ) = k % n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coe_finRotate, ih]
    have hmod : (k + 1) % (r + 1) = (k % (r + 1) + 1) % (r + 1) :=
      (Nat.mod_add_mod k (r + 1) 1).symm
    split_ifs with h
    · have hval : k % (r + 1) = r := by rw [← ih, h, Fin.val_last]
      rw [hmod, hval, Nat.mod_self]
    · have hlt : k % (r + 1) < r := by
        rw [← ih]
        exact Fin.val_lt_last h
      have hlt2 : k % (r + 1) + 1 < r + 1 := by omega
      rw [hmod, Nat.mod_eq_of_lt hlt2]

private theorem finRotate_iterate_val_zero {n : ℕ} [NeZero n] (i : Fin n) :
    (finRotate n)^[i.val] (0 : Fin n) = i :=
  Fin.ext (by rw [finRotate_iterate_zero, Nat.mod_eq_of_lt i.isLt])

private theorem zmod_eq_zero_or_half_of_two_mul_eq_zero {m : ℕ} [NeZero m] (hm : Even m)
    {a : ZMod m} (ha : a + a = 0) :
    a = 0 ∨ a = ((m / 2 : ℕ) : ZMod m) := by
  have hcast : ((2 * a.val : ℕ) : ZMod m) = 0 := by
    rw [two_mul, Nat.cast_add, ZMod.natCast_zmod_val, ha]
  have hdvd : m ∣ 2 * a.val := (ZMod.natCast_eq_zero_iff (2 * a.val) m).mp hcast
  obtain ⟨k, hk⟩ := hm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hkdvd : k ∣ a.val := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    have hq' : 2 * a.val = 2 * (k * q) := by
      calc 2 * a.val = m * q := hq
        _ = (k + k) * q := by rw [hk]
        _ = 2 * (k * q) := by ring
    omega
  obtain ⟨q, hq⟩ := hkdvd
  have halt : a.val < m := a.val_lt
  have hq_le : q ≤ 1 := by
    by_contra! hgt
    have : 2 * k ≤ k * q := by nlinarith
    omega
  have hhalf : m / 2 = k := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with rfl | rfl
  · left
    rw [← ZMod.natCast_zmod_val a, hq, mul_zero, Nat.cast_zero]
  · right
    rw [← ZMod.natCast_zmod_val a, hq, mul_one, hhalf]

/-- For odd `n` and positive even `m`, if `x` is a predecessor of `u`, then the set of all
predecessors of `u` is precisely `{x, halfShift x}`. -/
theorem predecessors_eq_pair_of_odd_even {n m : ℕ} [NeZero m] (hn : Odd n) (hm : Even m)
    {u x : Fin n → ZMod m} (hx : IsPredecessor x u) :
    predecessors u = {x, halfShift x} := by
  have : NeZero n := NeZero.of_pos hn.pos
  rw [isPredecessor_iff] at hx
  ext y
  rw [mem_predecessors_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hy
    let d : Fin n → ZMod m := y - x
    have hstep_d : Ducci.step n (ZMod m) d = 0 := by
      dsimp only [d]
      rw [map_sub, hy, hx, sub_self]
    have hrot : ∀ i : Fin n, d (finRotate n i) = -d i := by
      intro i
      have hi : d i + d (finRotate n i) = 0 := by
        simpa [Ducci.step_apply] using congrFun hstep_d i
      exact eq_neg_of_add_eq_zero_right hi
    have hiter : ∀ k : ℕ, d ((finRotate n)^[k] (0 : Fin n)) = (-1 : ZMod m) ^ k * d 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', hrot, ih, pow_succ', neg_one_mul, neg_mul]
    have h0n : (finRotate n)^[n] (0 : Fin n) = 0 :=
      Fin.ext (by rw [finRotate_iterate_zero, Nat.mod_self, Fin.val_zero])
    have hd0_neg : d 0 = -d 0 := by
      have h := hiter n
      rw [h0n, hn.neg_one_pow, neg_one_mul] at h
      exact h
    have h2d0 : d 0 + d 0 = 0 := by
      conv_lhs => rhs; rw [hd0_neg]
      exact add_neg_cancel (d 0)
    rcases zmod_eq_zero_or_half_of_two_mul_eq_zero hm h2d0 with hzero | hhalf
    · left
      ext i
      have hdi : d i = 0 := by
        rw [← finRotate_iterate_val_zero i, hiter, hzero, mul_zero]
      exact sub_eq_zero.mp hdi
    · right
      ext i
      have hhalf_pow : ∀ k : ℕ, (-1 : ZMod m) ^ k * ((m / 2 : ℕ) : ZMod m) =
          ((m / 2 : ℕ) : ZMod m) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', mul_assoc, ih, neg_one_mul, neg_half_zmod hm]
      have hdi : d i = ((m / 2 : ℕ) : ZMod m) := by
        rw [← finRotate_iterate_val_zero i, hiter, hhalf, hhalf_pow]
      rw [halfShift_apply]
      exact eq_add_of_sub_eq hdi
  · rintro (rfl | rfl)
    · exact hx
    · rw [step_halfShift_eq hm, hx]

/-- For odd `n` and positive even `m`, every tuple with a predecessor has exactly `2`
predecessors. -/
theorem ncard_predecessors_eq_two_of_odd_even {n m : ℕ} [NeZero m] (hn : Odd n) (hm : Even m)
    {u : Fin n → ZMod m} (hu : HasPredecessor u) :
    (predecessors u).ncard = 2 := by
  have : NeZero n := NeZero.of_pos hn.pos
  obtain ⟨x, hx⟩ := hu
  rw [predecessors_eq_pair_of_odd_even hn hm hx]
  exact Set.ncard_pair (halfShift_ne_self hm x).symm

/-! ### Parity Bridge Lemmas on `ZMod m` for Even `m` -/

/-- For positive even `m`, an element of `ZMod m` is even if and only if its canonical
representative `a.val` is even. -/
theorem even_zmod_iff_even_val {m : ℕ} [NeZero m] (hm : Even m) (a : ZMod m) :
    Even a ↔ Even a.val := by
  constructor
  · rintro ⟨b, hb⟩
    have hmod : a.val ≡ b.val + b.val [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, hb]
    have h2 : a.val ≡ b.val + b.val [MOD 2] := hmod.of_dvd (even_iff_two_dvd.mp hm)
    rw [even_iff_two_dvd]
    have h0 : 2 ∣ b.val + b.val := ⟨b.val, by omega⟩
    exact (Nat.ModEq.dvd_iff h2.symm (dvd_refl 2)).mp h0
  · rintro ⟨r, hr⟩
    refine ⟨(r : ZMod m), ?_⟩
    rw [← ZMod.natCast_zmod_val a, hr, Nat.cast_add]

/-- For positive even `m`, an element of `ZMod m` is odd if and only if its canonical
representative `a.val` is odd. -/
theorem odd_zmod_iff_odd_val {m : ℕ} [NeZero m] (hm : Even m) (a : ZMod m) :
    Odd a ↔ Odd a.val := by
  constructor
  · rintro ⟨b, hb⟩
    have hmod : a.val ≡ 2 * b.val + 1 [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hb]
    have h2 : a.val ≡ 2 * b.val + 1 [MOD 2] := hmod.of_dvd (even_iff_two_dvd.mp hm)
    rw [Nat.odd_iff]
    simpa [Nat.ModEq, Nat.add_mod] using h2
  · rintro ⟨r, hr⟩
    refine ⟨(r : ZMod m), ?_⟩
    rw [← ZMod.natCast_zmod_val a, hr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- For positive even `m`, an element of `ZMod m` is not even if and only if it is odd. -/
theorem not_even_zmod_iff_odd {m : ℕ} [NeZero m] (hm : Even m) (a : ZMod m) :
    ¬ Even a ↔ Odd a := by
  rw [even_zmod_iff_even_val hm, odd_zmod_iff_odd_val hm, Nat.not_even_iff_odd]

/-- For positive even `m`, the sum of coordinates in `ZMod m` is even if and only if the sum of
their natural-number representatives is even. -/
theorem even_sum_zmod_iff_even_sum_val {n m : ℕ} [NeZero m] (hm : Even m)
    (x : Fin n → ZMod m) :
    Even (∑ i : Fin n, x i) ↔ Even (∑ i : Fin n, (x i).val) := by
  rw [even_zmod_iff_even_val hm]
  have hmod : (∑ i : Fin n, x i).val ≡ ∑ i : Fin n, (x i).val [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (ZMod.natCast_zmod_val (x i)).symm
  have h2 : (∑ i : Fin n, x i).val ≡ ∑ i : Fin n, (x i).val [MOD 2] :=
    hmod.of_dvd (even_iff_two_dvd.mp hm)
  rw [even_iff_two_dvd, even_iff_two_dvd]
  exact Nat.ModEq.dvd_iff h2 (dvd_refl 2)

/-- For positive even `m`, the sum of coordinates in `ZMod m` is odd if and only if the sum of
their natural-number representatives is odd. -/
theorem odd_sum_zmod_iff_odd_sum_val {n m : ℕ} [NeZero m] (hm : Even m)
    (x : Fin n → ZMod m) :
    Odd (∑ i : Fin n, x i) ↔ Odd (∑ i : Fin n, (x i).val) := by
  rw [← not_even_zmod_iff_odd hm, even_sum_zmod_iff_even_sum_val hm, Nat.not_even_iff_odd]

/-! ### Characterization of Tuples with a Predecessor -/

/-- The sum of the even-indexed binomial coefficients of `n` equals `2 ^ (n - 1)` for odd `n`. -/
theorem sum_choose_even_eq_two_pow {n : ℕ} (hn : Odd n) :
    ∑ k ∈ Finset.range ((n + 1) / 2), n.choose (2 * k) = 2 ^ (n - 1) := by
  have : NeZero n := NeZero.of_pos hn.pos
  have hcard_even :
      (Finset.univ.filter (fun s : Finset (Fin n) ↦ Even s.card)).card = 2 ^ (n - 1) := by
    let toggle : Finset (Fin n) → Finset (Fin n) :=
      fun s ↦ if (0 : Fin n) ∈ s then s.erase 0 else insert 0 s
    have htoggle_invol : ∀ s, toggle (toggle s) = s := by
      intro s
      dsimp only [toggle]
      split_ifs with h1 h2 h3
      · exact absurd h2 (Finset.notMem_erase 0 s)
      · exact Finset.insert_erase h1
      · exact Finset.erase_insert h1
      · exact absurd (Finset.mem_insert_self 0 s) h3
    have htoggle_parity : ∀ s, Even (toggle s).card ↔ ¬ Even s.card := by
      intro s
      dsimp only [toggle]
      split_ifs with h1
      · have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨0, h1⟩
        rw [Finset.card_erase_of_mem h1]
        obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hpos
        rw [hc, Nat.add_sub_cancel, Nat.even_add_one, not_not]
      · rw [Finset.card_insert_of_notMem h1, Nat.even_add_one]
    have hbij :
        (Finset.univ.filter (fun s : Finset (Fin n) ↦ Even s.card)).card =
          (Finset.univ.filter (fun s : Finset (Fin n) ↦ ¬ Even s.card)).card := by
      refine Finset.card_bij (fun s _ ↦ toggle s) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact (htoggle_parity s).not.mpr (not_not.mpr hs)
      · intro s₁ _ s₂ _ h
        simpa [htoggle_invol] using congrArg toggle h
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine ⟨toggle t, ?_, htoggle_invol t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (htoggle_parity t).mpr ht
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Finset (Fin n)))) (p := fun s ↦ Even s.card)
    rw [← hbij, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at htot
    have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      have hn_pos : 0 < n := hn.pos
      have h1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ, mul_two]
    omega
  rw [← hcard_even]
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun s : Finset (Fin n) ↦ Even s.card))
    (t := Finset.range ((n + 1) / 2)) (f := fun s ↦ s.card / 2)
    (fun s hs ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp only [Finset.mem_coe, Finset.mem_range]
      have hle : s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
      obtain ⟨r, hr⟩ := hs
      obtain ⟨m, hm⟩ := hn
      omega)
  rw [hfiber]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hset :
      (Finset.univ.filter (fun s : Finset (Fin n) ↦ Even s.card)).filter
        (fun s ↦ s.card / 2 = k) =
      Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin n)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨⟨r, hr⟩, hdiv⟩
      omega
    · intro hcard
      refine ⟨⟨k, by omega⟩, by omega⟩
  rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem card_even_zmod {m : ℕ} [NeZero m] (hm : Even m) :
    (Finset.univ.filter (fun a : ZMod m ↦ Even a.val)).card = m / 2 := by
  obtain ⟨k, hk⟩ := hm
  have hhalf : m / 2 = k := by omega
  rw [hhalf]
  have hbij :
      (Finset.univ.filter (fun a : ZMod m ↦ Even a.val)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun a _ ↦ a.val / 2) ?_ ?_ ?_
    · intro a _
      simp only [Finset.mem_range]
      have hlt : a.val < m := a.val_lt
      omega
    · intro a₁ ha₁ a₂ ha₂ hdiv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      obtain ⟨r₁, hr₁⟩ := ha₁
      obtain ⟨r₂, hr₂⟩ := ha₂
      apply ZMod.val_injective m
      omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨((2 * r : ℕ) : ZMod m), ?_, ?_⟩
      · have hlt : 2 * r < m := by omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt hlt]
        exact ⟨r, by omega⟩
      · have hlt : 2 * r < m := by omega
        rw [ZMod.val_natCast_of_lt hlt]
        omega
  rw [hbij, Finset.card_range]

private theorem card_odd_zmod {m : ℕ} [NeZero m] (hm : Even m) :
    (Finset.univ.filter (fun a : ZMod m ↦ ¬ Even a.val)).card = m / 2 := by
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod m)))
    (p := fun a : ZMod m ↦ Even a.val)
  rw [card_even_zmod hm, Finset.card_univ, ZMod.card] at htot
  obtain ⟨k, hk⟩ := hm
  omega

private theorem card_even_sum_finset_eq {n m : ℕ} [NeZero m] (hn : Odd n) (hm : Even m) :
    (Finset.univ.filter (fun x : Fin n → ZMod m ↦ Even (∑ i : Fin n, (x i).val))).card =
      m ^ n / 2 := by
  let oddPos : (Fin n → ZMod m) → Finset (Fin n) :=
    fun x ↦ Finset.univ.filter (fun i : Fin n ↦ ¬ Even (x i).val)
  have heven_iff : ∀ x : Fin n → ZMod m,
      Even (∑ i : Fin n, (x i).val) ↔ Even (oddPos x).card := by
    intro x
    have hsplit : ∑ i : Fin n, (x i).val =
        ∑ i ∈ oddPos x, (x i).val + ∑ i ∈ (oddPos x)ᶜ, (x i).val :=
      (Finset.sum_add_sum_compl (oddPos x) (fun i ↦ (x i).val)).symm
    have heven_compl : Even (∑ i ∈ (oddPos x)ᶜ, (x i).val) := by
      refine Finset.even_sum _ fun i hi ↦ ?_
      simp only [oddPos, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_not] at hi
      exact hi
    rw [hsplit, Nat.even_add, iff_true_intro heven_compl, iff_true]
    have hmod_odd : ∑ i ∈ oddPos x, (x i).val ≡ (oddPos x).card [MOD 2] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum]
      have h1 : ∀ i ∈ oddPos x, ((x i).val : ZMod 2) = 1 := by
        intro i hi
        simp only [oddPos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hi
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [hr, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [even_iff_two_dvd, even_iff_two_dvd]
    exact Nat.ModEq.dvd_iff hmod_odd (dvd_refl 2)
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun x : Fin n → ZMod m ↦ Even (∑ i : Fin n, (x i).val)))
    (t := Finset.univ.filter (fun s : Finset (Fin n) ↦ Even s.card))
    (f := oddPos)
    (fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (heven_iff x).mp hx)
  rw [hfiber]
  have hfiber_card : ∀ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ Even s.card),
      ((Finset.univ.filter (fun x : Fin n → ZMod m ↦ Even (∑ i : Fin n, (x i).val))).filter
        (fun x ↦ oddPos x = s)).card = (m / 2) ^ n := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    let allowed : Fin n → Finset (ZMod m) :=
      fun i ↦ if i ∈ s then Finset.univ.filter (fun a : ZMod m ↦ ¬ Even a.val)
        else Finset.univ.filter (fun a : ZMod m ↦ Even a.val)
    have hset :
        (Finset.univ.filter (fun x : Fin n → ZMod m ↦ Even (∑ i : Fin n, (x i).val))).filter
          (fun x ↦ oddPos x = s) =
        Fintype.piFinset allowed := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨_, hodd⟩ i
        dsimp only [allowed]
        split_ifs with hi
        · rw [← hodd] at hi
          simpa [oddPos] using hi
        · rw [← hodd] at hi
          simpa [oddPos] using hi
      · intro hx
        have hodd : oddPos x = s := by
          ext i
          have hxi := hx i
          dsimp only [allowed] at hxi
          split_ifs at hxi with hi
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi
            simp [oddPos, hi, Nat.not_even_iff_odd.mp hxi]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi
            simp [oddPos, hi, hxi]
        exact ⟨(heven_iff x).mpr (hodd ▸ hs), hodd⟩
    rw [hset, Fintype.card_piFinset]
    have hprod : ∀ i : Fin n, (allowed i).card = m / 2 := by
      intro i
      dsimp only [allowed]
      split_ifs
      · exact card_odd_zmod hm
      · exact card_even_zmod hm
    simp [hprod]
  rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
  have hcount :
      (Finset.univ.filter (fun s : Finset (Fin n) ↦ Even s.card)).card = 2 ^ (n - 1) := by
    rw [← sum_choose_even_eq_two_pow hn]
    have hgrp := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun s : Finset (Fin n) ↦ Even s.card))
      (t := Finset.range ((n + 1) / 2)) (f := fun s ↦ s.card / 2)
      (fun s hs ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simp only [Finset.mem_coe, Finset.mem_range]
        have hle : s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
        obtain ⟨r, hr⟩ := hs
        obtain ⟨q, hq⟩ := hn
        omega)
    rw [hgrp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hset :
        (Finset.univ.filter (fun s : Finset (Fin n) ↦ Even s.card)).filter
          (fun s ↦ s.card / 2 = k) =
        Finset.powersetCard (2 * k) (Finset.univ : Finset (Fin n)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun ⟨⟨r, hr⟩, hdiv⟩ ↦ by omega, fun hc ↦ ⟨⟨k, by omega⟩, by omega⟩⟩
    rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcount]
  obtain ⟨k, hk⟩ := hm
  have hhalf : m / 2 = k := by omega
  have hn_pos : 0 < n := hn.pos
  have hn1 : n = (n - 1) + 1 := by omega
  have hmul : 2 * (2 ^ (n - 1) * k ^ n) = m ^ n := by
    calc 2 * (2 ^ (n - 1) * k ^ n)
        = (2 ^ (n - 1) * 2) * k ^ n := by ring
      _ = 2 ^ n * k ^ n := by rw [← pow_succ, ← hn1]
      _ = (2 * k) ^ n := (mul_pow 2 k n).symm
      _ = m ^ n := by rw [two_mul, ← hk]
  rw [hhalf, ← hmul, Nat.mul_div_right _ (by decide)]

/-- For odd `n` and positive even `m`, the number of tuples in `(ZMod m)^n` with even coordinate
sum equals `m ^ n / 2` (computed via `(m / 2)^n * ∑_k C(n, 2k)`). -/
theorem ncard_even_sum_tuples_eq {n m : ℕ} [NeZero m] (hn : Odd n) (hm : Even m) :
    {x : Fin n → ZMod m | Even (∑ i : Fin n, x i)}.ncard = m ^ n / 2 := by
  have hcoe : {x : Fin n → ZMod m | Even (∑ i : Fin n, x i)} =
      ((Finset.univ.filter (fun x : Fin n → ZMod m ↦ Even (∑ i : Fin n, (x i).val)) :
        Finset (Fin n → ZMod m)) : Set (Fin n → ZMod m)) := by
    ext x
    simp [even_sum_zmod_iff_even_sum_val hm]
  rw [hcoe, Set.ncard_coe_finset]
  exact card_even_sum_finset_eq hn hm

/-- Every tuple with a predecessor has an even coordinate sum. -/
theorem even_sum_of_hasPredecessor {n m : ℕ} {x : Fin n → ZMod m} (hx : HasPredecessor x) :
    Even (∑ i : Fin n, x i) := by
  obtain ⟨y, hy⟩ := hx
  rw [isPredecessor_iff] at hy
  rw [← hy, Ducci.sum_step]
  exact ⟨∑ i : Fin n, y i, two_mul _⟩

/-- For odd `n` and positive even `m`, a tuple `x : Fin n → ZMod m` has a predecessor if and only
if its coordinate sum in `ZMod m` is even. -/
theorem hasPredecessor_iff_even_sum {n m : ℕ} [NeZero m] (hn : Odd n) (hm : Even m)
    (x : Fin n → ZMod m) :
    HasPredecessor x ↔ Even (∑ i : Fin n, x i) := by
  constructor
  · exact even_sum_of_hasPredecessor
  · intro heven
    let img : Finset (Fin n → ZMod m) := Finset.univ.image (Ducci.step n (ZMod m))
    let evens : Finset (Fin n → ZMod m) :=
      Finset.univ.filter (fun u : Fin n → ZMod m ↦ Even (∑ i : Fin n, (u i).val))
    have hsub : img ⊆ evens := by
      intro u hu
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and] at hu
      simp only [evens, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (even_sum_zmod_iff_even_sum_val hm u).mp (even_sum_of_hasPredecessor hu)
    have hcount : m ^ n = 2 * img.card := by
      have htot : (Finset.univ : Finset (Fin n → ZMod m)).card = m ^ n := by
        simp [Fintype.card_pi, ZMod.card]
      rw [← htot, Finset.card_eq_sum_card_fiberwise (f := Ducci.step n (ZMod m)) (t := img)
        (fun v _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ v))]
      have hfib : ∀ u ∈ img,
          (Finset.univ.filter (fun v : Fin n → ZMod m ↦ Ducci.step n (ZMod m) v = u)).card = 2 :=
        fun u hu ↦ by
          simp only [img, Finset.mem_image, Finset.mem_univ, true_and] at hu
          have hcoe : ((Finset.univ.filter
              (fun v : Fin n → ZMod m ↦ Ducci.step n (ZMod m) v = u) :
                Finset (Fin n → ZMod m)) : Set (Fin n → ZMod m)) = predecessors u := by
            ext v
            simp
          rw [← Set.ncard_coe_finset, hcoe]
          exact ncard_predecessors_eq_two_of_odd_even hn hm hu
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_eq : evens.card ≤ img.card := by
      rw [card_even_sum_finset_eq hn hm, hcount, Nat.mul_div_right _ (by decide)]
    have heq : img = evens := Finset.eq_of_subset_of_card_le hsub hcard_eq
    have hx_mem : x ∈ img := by
      rw [heq]
      simp [evens, (even_sum_zmod_iff_even_sum_val hm x).mp heven]
    simpa [img, HasPredecessor, IsPredecessor] using hx_mem

/-- For odd `n` and positive even `m`, a tuple `x : Fin n → ZMod m` has a predecessor if and only
if the sum of its natural-number representatives `∑ i, (x i).val` is even. -/
theorem hasPredecessor_iff_even_val_sum {n m : ℕ} [NeZero m] (hn : Odd n) (hm : Even m)
    (x : Fin n → ZMod m) :
    HasPredecessor x ↔ Even (∑ i : Fin n, (x i).val) := by
  rw [hasPredecessor_iff_even_sum hn hm, even_sum_zmod_iff_even_sum_val hm]

/-! ### Odd Modulus: `L_m(n) = 0` for Odd `n` and Odd `m` -/

/-- The alternating tuple `((m + 1) / 2, (m - 1) / 2, ..., (m + 1) / 2)` in `(ZMod m)^n`, which
is the unique predecessor of the basic tuple `(0, ..., 0, 1)` when `n` and `m` are both odd. -/
def oddModulusBasicPred (n m : ℕ) : Fin n → ZMod m :=
  fun i ↦ if Even i.val then (((m + 1) / 2 : ℕ) : ZMod m) else (((m - 1) / 2 : ℕ) : ZMod m)

/-- Definitional unfolding of `oddModulusBasicPred`. -/
theorem oddModulusBasicPred_def (n m : ℕ) :
    oddModulusBasicPred n m =
      fun i ↦ if Even i.val then (((m + 1) / 2 : ℕ) : ZMod m) else (((m - 1) / 2 : ℕ) : ZMod m) :=
  by rfl

/-- Coordinate evaluation of `oddModulusBasicPred`. -/
@[simp, grind =]
theorem oddModulusBasicPred_apply (n m : ℕ) (i : Fin n) :
    oddModulusBasicPred n m i =
      if Even i.val then (((m + 1) / 2 : ℕ) : ZMod m) else (((m - 1) / 2 : ℕ) : ZMod m) := by
  rfl

/-- For odd `n` and odd `m`, `Ducci.step` maps `oddModulusBasicPred n m` to `Ducci.basicTuple`. -/
theorem step_oddModulusBasicPred {n m : ℕ} (hn : Odd n) (hm : Odd m) :
    Ducci.step n (ZMod m) (oddModulusBasicPred n m) = Ducci.basicTuple n (ZMod m) := by
  have : NeZero n := NeZero.of_pos hn.pos
  obtain ⟨k, hk⟩ := hm
  have hplus : (m + 1) / 2 = k + 1 := by omega
  have hminus : (m - 1) / 2 = k := by omega
  ext i
  rw [Ducci.step_apply, Ducci.basicTuple_apply, oddModulusBasicPred_apply,
    oddModulusBasicPred_apply, hplus, hminus]
  by_cases hlast : (i : ℕ) + 1 = n
  · have hev_i : Even (i : ℕ) := by
      obtain ⟨r, hr⟩ := hn
      exact ⟨r, by omega⟩
    have hrot : finRotate n i = 0 := by
      rw [finRotate_apply]
      ext
      simp [Fin.val_add, hlast]
    have hev_rot : Even (finRotate n i : ℕ) := by
      rw [hrot, Fin.val_zero]
      exact Even.zero
    simp only [hev_i, hev_rot, hlast, ↓reduceIte, ← Nat.cast_add]
    have hsum : k + 1 + (k + 1) = m + 1 := by omega
    rw [hsum, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  · have hlt : (i : ℕ) + 1 < n := by omega
    have hrot_val : (finRotate n i : ℕ) = (i : ℕ) + 1 := by
      have h1 : ((1 : Fin n) : ℕ) = 1 := by
        change 1 % n = 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [finRotate_apply, Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
    simp only [hlast, ↓reduceIte, hrot_val, Nat.even_add_one]
    by_cases hev : Even (i : ℕ)
    · simp only [hev, ↓reduceIte, not_true_eq_false, ← Nat.cast_add]
      have hsum : k + 1 + k = m := by omega
      rw [hsum, ZMod.natCast_self]
    · simp only [hev, ↓reduceIte, not_false_eq_true, ← Nat.cast_add]
      have hsum : k + (k + 1) = m := by omega
      rw [hsum, ZMod.natCast_self]

/-- For odd `n` and odd `m`, the maximal Ducci tail length satisfies `L_m(n) = 0`. -/
theorem maxLen_eq_zero_of_odd_odd {n m : ℕ} (hn : Odd n) (hm : Odd m) :
    Ducci.maxLen n m = 0 := by
  have : NeZero n := NeZero.of_pos hn.pos
  have : NeZero m := NeZero.of_pos hm.pos
  rw [Ducci.maxLen_def, Ducci.len_eq_zero_iff]
  by_contra hnot
  let u : Fin n → ZMod m := oddModulusBasicPred n m
  have hu_step : Ducci.step n (ZMod m) u = Ducci.basicTuple n (ZMod m) :=
    step_oddModulusBasicPred hn hm
  have hu_not : u ∉ Ducci.cycleSet n m := fun hu_mem ↦
    hnot (hu_step ▸ Ducci.step_mem_cycleSet hu_mem)
  have hlen_step : Ducci.len n m (Ducci.basicTuple n (ZMod m)) = Ducci.len n m u - 1 := by
    rw [← hu_step]
    exact Ducci.len_step_of_notMem_cycleSet hu_not
  have hu_pos : 0 < Ducci.len n m u :=
    Nat.pos_of_ne_zero fun h0 ↦ hu_not ((Ducci.len_eq_zero_iff u).mp h0)
  have hle : Ducci.len n m u ≤ Ducci.maxLen n m := Ducci.len_le_maxLen u
  rw [Ducci.maxLen_def] at hle
  omega

/-- For odd `n` and odd `m`, every tuple in `(ZMod m)^n` lies in a Ducci cycle. -/
theorem cycleSet_eq_univ_of_odd_odd {n m : ℕ} (hn : Odd n) (hm : Odd m) :
    Ducci.cycleSet n m = Set.univ := by
  have : NeZero n := NeZero.of_pos hn.pos
  have : NeZero m := NeZero.of_pos hm.pos
  ext u
  simp only [Set.mem_univ, iff_true]
  rw [← Ducci.len_eq_zero_iff]
  have hle : Ducci.len n m u ≤ Ducci.maxLen n m := Ducci.len_le_maxLen u
  rw [maxLen_eq_zero_of_odd_odd hn hm] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- For odd `n` and odd `m`, the Ducci cycle subgroup equals the full group `(ZMod m)^n`. -/
theorem cycleSubgroup_eq_top_of_odd_odd {n m : ℕ} (hn : Odd n) (hm : Odd m) :
    Ducci.cycleSubgroup n m = ⊤ := by
  ext u
  simp [cycleSet_eq_univ_of_odd_odd hn hm]

/-- For odd `n` and odd `m`, `Ducci.step` is a bijection on `(ZMod m)^n`. -/
theorem step_bijective_of_odd_odd {n m : ℕ} (hn : Odd n) (hm : Odd m) :
    Function.Bijective (Ducci.step n (ZMod m)) := by
  have : NeZero m := NeZero.of_pos hm.pos
  have hinj : Function.Injective (Ducci.step n (ZMod m)) := by
    intro x y hxy
    have hx : x ∈ Ducci.cycleSet n m := by rw [cycleSet_eq_univ_of_odd_odd hn hm]; trivial
    have hy : y ∈ Ducci.cycleSet n m := by rw [cycleSet_eq_univ_of_odd_odd hn hm]; trivial
    exact Ducci.step_injOn_cycleSet n m hx hy hxy
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- For odd `n` and odd `m`, every tuple in `(ZMod m)^n` has a unique predecessor. -/
theorem existsUnique_predecessor_of_odd_odd {n m : ℕ} (hn : Odd n) (hm : Odd m)
    (u : Fin n → ZMod m) :
    ∃! v : Fin n → ZMod m, IsPredecessor v u :=
  (step_bijective_of_odd_odd hn hm).existsUnique u

end Papers.arxiv_2403_05319
