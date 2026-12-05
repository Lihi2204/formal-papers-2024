module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Parlett, "Fixed Point Homing
   Shuffles", arXiv:2410.22548, https://arxiv.org/abs/2410.22548, DOI:
   https://doi.org/10.46298/dmtcs.14653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Papers.arxiv_2410_22548.Core

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fixed-Point Homing Shuffles: Termination Numbers and Wilf's Bound

This module formalizes Section 4 ("Termination Numbers", `main.tex`, lines 264--433) of Jonathan
Parlett, *Fixed Point Homing Shuffles* (`arXiv:2410.22548`, DMTCS vol. 27:1, 2025, DOI
`10.46298/dmtcs.14653`; offline staged source lacks `arxiv_metadata.json` and a `vN` suffix) in
Lean under standard Lean axioms.

It proves permanence of termination (`termination_is_forever`), the exact termination number
`n - 1` of the transposition shuffle (`T-n-1`), Wilf numbers and their integrality/half-integrality
properties, Wilf's exponential upper bound `wilfNumber w < 2 ^ (n - 1)` (`wBound`), strict step
increase (`lemwilf`), the universal termination bound `terminationNumber F < 2 ^ (n - 1)`
(`f-terminates`), and the unconditional half-integrality repair at step `2 ^ (n - 1)`.

## Main declarations

- `wilfNumber`, `wilfNumber_nonneg`, `wilfNumber_eq_nat_of_apply_zero_ne`,
  `wilfNumber_eq_nat_add_half_of_apply_zero_eq`, `wilfNumber_not_int_of_apply_zero_eq`,
  `wilfNumber_le_two_pow_sub_half`, `wilfNumber_lt_two_pow_sub_one`: Wilf's potential function,
  integrality/half-integrality, and exponential upper bound.
- `wilfNumber_add_one_le_of_apply_zero_ne`, `wilfNumber_strict_mono_of_apply_zero_ne`: strict
  step increase on non-terminal permutations.
- `homingShuffle_terminates_lt_two_pow`, `homingShuffle_terminates_two_pow_sub_one`,
  `terminationNumber`, `terminationNumber_set_nonempty`, `terminationNumber_eq_sInf_apply_zero`,
  `terminationNumber_spec`, `homingShuffle_terminationNumber_lt`, `termination_is_forever`,
  `IsHomingShuffle.homingSorts_iff_iterate_terminationNumber_eq_one`: uniform termination numbers
  and Wilf's universal exponential bound.
- `wilfNumber_iterate_two_pow_eq_nat_add_half`, `wilfNumber_iterate_two_pow_not_int`,
  `wilfNumber_iterate_two_pow_witness_two`: unconditional half-integrality at step `2 ^ (n - 1)`
  and `n = 2` counterexample witness (`Equiv.swap 0 1`).
- `iterate_transpositionShuffle_apply`, `transpositionShuffle_terminates_sub_one`,
  `transpositionShuffle_terminationNumber`: exact termination number `n - 1` for
  `transpositionShuffle`.

## Source correspondence

Corresponds to Section 4 ("Termination Numbers", `main.tex`, lines 264--433):
- Definition "Termination Numbers" (`main.tex`, lines 278--287): `terminationNumber`,
  `terminationNumber_set_nonempty`, `terminationNumber_eq_sInf_apply_zero`,
  `terminationNumber_spec`.
- Proposition `termPr` (`main.tex`, lines 289--295): `termination_is_forever`.
- Theorem `T-n-1` (`main.tex`, lines 310--316): `transpositionShuffle_terminates_sub_one`,
  `transpositionShuffle_terminationNumber`.
- Definition "Wilf Number" (`main.tex`, lines 339--345): `wilfNumber`, `wilfNumber_nonneg`,
  `wilfNumber_eq_nat_of_apply_zero_ne`, `wilfNumber_eq_nat_add_half_of_apply_zero_eq`,
  `wilfNumber_not_int_of_apply_zero_eq`, `wilfNumber_iterate_two_pow_not_int`,
  `wilfNumber_iterate_two_pow_witness_two`.
- Proposition `wBound` (`main.tex`, lines 347--353): `wilfNumber_le_two_pow_sub_half`,
  `wilfNumber_lt_two_pow_sub_one`.
- Lemma `lemwilf` (`main.tex`, lines 363--368): `wilfNumber_add_one_le_of_apply_zero_ne`,
  `wilfNumber_strict_mono_of_apply_zero_ne`.
- Theorem `f-terminates` (`main.tex`, lines 410--416): `homingShuffle_terminates_lt_two_pow`,
  `homingShuffle_terminationNumber_lt`.

## Formalization Notes

- Proof-step discrepancy in Theorem `f-terminates` (`main.tex`, lines 421--431): the proof assumes
  for contradiction that `(F^[k] w) 0 ≠ 0` for all `k < 2 ^ (n - 1)`, and infers on line 425 that
  `wilfNumber (F^[k] w) ∈ ℤ` for all `0 ≤ k ≤ 2 ^ (n - 1)`. However, `k < 2 ^ (n - 1)` does not
  exclude `(F^[2 ^ (n - 1)] w) 0 = 0`, and unconditionally `(F^[2 ^ (n - 1)] w) 0 = 0` so
  `wilfNumber (F^[2 ^ (n - 1)] w)` is always a half-integer `k + 1 / 2 ∉ ℤ`
  (`wilfNumber_iterate_two_pow_not_int`, witnessed on `n = 2` in
  `wilfNumber_iterate_two_pow_witness_two`). Theorem `f-terminates` holds as stated and is proved
  directly via `wilfNumber_add_one_le_of_apply_zero_ne` and `wilfNumber_lt_two_pow_sub_one`.
-/

@[expose] public section

namespace Papers.arxiv_2410_22548

open Equiv Equiv.Perm Finset Function

/-! ### Wilf numbers and step monotonicity -/

section WilfNumbers

/-- The *Wilf number* of `w : Perm (Fin n)` is the binary fixed-point potential
`∑ i : Fin n with w i = i, (2 : ℚ) ^ ((i : ℤ) - 1)`. -/
def wilfNumber {n : ℕ} (w : Perm (Fin n)) : ℚ :=
  ∑ i : Fin n with w i = i, (2 : ℚ) ^ ((i : ℤ) - 1)

theorem wilfNumber_def {n : ℕ} (w : Perm (Fin n)) :
    wilfNumber w = ∑ i : Fin n with w i = i, (2 : ℚ) ^ ((i : ℤ) - 1) := rfl

/-- Every permutation has a nonnegative Wilf number (`wilfNumber w ∈ ℚ_{≥ 0}`). -/
theorem wilfNumber_nonneg {n : ℕ} (w : Perm (Fin n)) : 0 ≤ wilfNumber w :=
  Finset.sum_nonneg fun _ _ ↦ zpow_nonneg (by positivity) _

@[simp] theorem wilfNumber_one {n : ℕ} :
    wilfNumber (1 : Perm (Fin n)) = ∑ i : Fin n, (2 : ℚ) ^ ((i : ℤ) - 1) := by
  simp [wilfNumber]

private lemma sum_range_two_pow_rat (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 : ℚ) ^ k = (2 : ℚ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_univ_wilf_weights (m : ℕ) :
    ∑ i : Fin (m + 1), (2 : ℚ) ^ ((i : ℤ) - 1) = (2 : ℚ) ^ m - 1 / 2 := by
  rw [Fin.sum_univ_succ]
  have h0 : (2 : ℚ) ^ (((0 : Fin (m + 1)) : ℤ) - 1) = 1 / 2 := by norm_num
  have hrest : ∑ j : Fin m, (2 : ℚ) ^ (((j.succ : Fin (m + 1)) : ℤ) - 1) =
      ∑ k ∈ Finset.range m, (2 : ℚ) ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : (((j.succ : Fin (m + 1)) : ℤ) - 1) = ((j.1 : ℕ) : ℤ) := by
      simp
    rw [hexp, zpow_natCast]
  rw [h0, hrest, sum_range_two_pow_rat]
  ring

/-- Every permutation `w : Perm (Fin n)` (`n ≥ 1`) satisfies
`wilfNumber w ≤ (2 : ℚ) ^ (n - 1) - 1 / 2`. -/
theorem wilfNumber_le_two_pow_sub_half {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    wilfNumber w ≤ (2 : ℚ) ^ (n - 1) - 1 / 2 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  subst hm
  have hsub : wilfNumber w ≤ ∑ i : Fin (m + 1), (2 : ℚ) ^ ((i : ℤ) - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      zpow_nonneg (by positivity) _
  simpa [sum_univ_wilf_weights] using hsub

/-- Every permutation `w : Perm (Fin n)` satisfies `wilfNumber w < (2 : ℚ) ^ (n - 1)`. -/
theorem wilfNumber_lt_two_pow_sub_one {n : ℕ} (w : Perm (Fin n)) :
    wilfNumber w < (2 : ℚ) ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wilfNumber]
  · have : NeZero n := .of_pos hn
    linarith [wilfNumber_le_two_pow_sub_half w]

/-- When `w 0 ≠ 0`, every fixed point of `w` is positive, so `wilfNumber w` is a natural number. -/
theorem wilfNumber_eq_nat_of_apply_zero_ne {n : ℕ} [NeZero n] {w : Perm (Fin n)}
    (hw : w 0 ≠ 0) : ∃ k : ℕ, wilfNumber w = k := by
  refine ⟨∑ i : Fin n with w i = i, 2 ^ (i.1 - 1), ?_⟩
  rw [wilfNumber_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hwi : w i = i := (Finset.mem_filter.mp hi).2
  have hi0 : i ≠ 0 := fun h ↦ hw (h ▸ hwi)
  have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
  have hexp : ((i : ℤ) - 1) = ((i.1 - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]
  norm_cast

/-- When `w 0 = 0`, the `0` fixed point contributes `2 ^ (-1 : ℤ) = 1 / 2` while all remaining
fixed points contribute natural powers of `2`, so `wilfNumber w = k + 1 / 2` for some `k : ℕ`. -/
theorem wilfNumber_eq_nat_add_half_of_apply_zero_eq {n : ℕ} [NeZero n] {w : Perm (Fin n)}
    (hw : w 0 = 0) : ∃ k : ℕ, wilfNumber w = (k : ℚ) + 1 / 2 := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ w i = i)
  have h0S : (0 : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  refine ⟨∑ i ∈ S.erase 0, 2 ^ (i.1 - 1), ?_⟩
  rw [wilfNumber_def]
  change ∑ i ∈ S, (2 : ℚ) ^ ((i : ℤ) - 1) =
    ((∑ i ∈ S.erase 0, 2 ^ (i.1 - 1) : ℕ) : ℚ) + 1 / 2
  rw [← Finset.add_sum_erase S (fun i : Fin n ↦ (2 : ℚ) ^ ((i : ℤ) - 1)) h0S]
  have h0 : (2 : ℚ) ^ (((0 : Fin n) : ℤ) - 1) = 1 / 2 := by norm_num
  have hsum : ∑ i ∈ S.erase 0, (2 : ℚ) ^ ((i : ℤ) - 1) =
      ((∑ i ∈ S.erase 0, 2 ^ (i.1 - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
    have hexp : ((i : ℤ) - 1) = ((i.1 - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    norm_cast
  rw [h0, hsum, add_comm]

/-- Whenever `w 0 = 0`, `wilfNumber w` is never an integer. -/
theorem wilfNumber_not_int_of_apply_zero_eq {n : ℕ} [NeZero n] {w : Perm (Fin n)}
    (hw : w 0 = 0) : ∀ z : ℤ, wilfNumber w ≠ z := by
  obtain ⟨k, hk⟩ := wilfNumber_eq_nat_add_half_of_apply_zero_eq hw
  intro z hz
  rw [hk] at hz
  have hq : ((2 * (k : ℤ) + 1 : ℤ) : ℚ) = ((2 * z : ℤ) : ℚ) := by
    push_cast
    linarith
  have hi : 2 * (k : ℤ) + 1 = 2 * z := Int.cast_injective hq
  omega

/-- On any non-terminal permutation (`w 0 ≠ 0`), every homing shuffle increases `wilfNumber` by
at least `1`. -/
theorem wilfNumber_add_one_le_of_apply_zero_ne {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) {w : Perm (Fin n)}
    (hw : w 0 ≠ 0) : wilfNumber w + 1 ≤ wilfNumber (F w) := by
  let k : Fin n := w 0
  let S := Finset.univ.filter (fun i : Fin n ↦ w i = i)
  let A := S.filter (· < k)
  let B := S.filter (k < ·)
  have hk0 : 1 ≤ k.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw)
  have hS : S = A ∪ B := by
    ext i
    simp only [S, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hi ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hik : i ≠ k := fun h ↦ hw (w.injective (by dsimp [k] at h; rw [← h]; exact hi))
    exact (lt_or_gt_of_ne hik).imp (fun h ↦ ⟨hi, h⟩) (fun h ↦ ⟨hi, h⟩)
  have hdisj : _root_.Disjoint A B :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ lt_asymm h₁ h₂
  have hw_split : wilfNumber w =
      (∑ i ∈ A, (2 : ℚ) ^ ((i : ℤ) - 1)) + ∑ i ∈ B, (2 : ℚ) ^ ((i : ℤ) - 1) := by
    change ∑ i ∈ S, (2 : ℚ) ^ ((i : ℤ) - 1) = _
    rw [hS, Finset.sum_union hdisj]
  have hA_bound : ∑ i ∈ A, (2 : ℚ) ^ ((i : ℤ) - 1) ≤ (2 : ℚ) ^ (k.1 - 1) - 1 := by
    have hA_pos : ∀ i ∈ A, 1 ≤ i.1 := fun i hi ↦ Nat.pos_of_ne_zero fun h0 ↦
      hw ((Fin.ext h0 : i = 0) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
    have hsum_eq : ∑ i ∈ A, (2 : ℚ) ^ ((i : ℤ) - 1) = ∑ i ∈ A, (2 : ℚ) ^ (i.1 - 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 := hA_pos i hi
      have hexp : ((i : ℤ) - 1) = ((i.1 - 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
    have hsum_img : ∑ m ∈ A.image (fun i : Fin n ↦ i.1 - 1), (2 : ℚ) ^ m =
        ∑ i ∈ A, (2 : ℚ) ^ (i.1 - 1) := by
      refine Finset.sum_image fun x hx y hy hxy ↦ ?_
      have hx1 := hA_pos x hx
      have hy1 := hA_pos y hy
      exact Fin.ext (by omega)
    have hsub : A.image (fun i : Fin n ↦ i.1 - 1) ⊆ Finset.range (k.1 - 1) := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      have hi1 := hA_pos i hi
      have hik : i.1 < k.1 := Fin.lt_def.mp (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    calc ∑ i ∈ A, (2 : ℚ) ^ ((i : ℤ) - 1)
        = ∑ m ∈ A.image (fun i : Fin n ↦ i.1 - 1), (2 : ℚ) ^ m := hsum_eq.trans hsum_img.symm
      _ ≤ ∑ m ∈ Finset.range (k.1 - 1), (2 : ℚ) ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg (by positivity) _
      _ = (2 : ℚ) ^ (k.1 - 1) - 1 := sum_range_two_pow_rat _
  have hk_not_B : k ∉ B := fun hkB ↦ lt_irrefl k (Finset.mem_filter.mp hkB).2
  have hsub_Fw : insert k B ⊆ Finset.univ.filter (fun i : Fin n ↦ F w i = i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_insert.mp hi with rfl | hiB
    · exact hF.apply_apply_zero w
    · have hiB' := Finset.mem_filter.mp hiB
      rw [hF.apply_of_gt w hiB'.2]
      exact (Finset.mem_filter.mp hiB'.1).2
  have hFw_bound : (2 : ℚ) ^ (k.1 - 1) + ∑ i ∈ B, (2 : ℚ) ^ ((i : ℤ) - 1) ≤ wilfNumber (F w) := by
    have hkpow : (2 : ℚ) ^ ((k : ℤ) - 1) = (2 : ℚ) ^ (k.1 - 1) := by
      have hexp : ((k : ℤ) - 1) = ((k.1 - 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
    calc (2 : ℚ) ^ (k.1 - 1) + ∑ i ∈ B, (2 : ℚ) ^ ((i : ℤ) - 1)
        = ∑ i ∈ insert k B, (2 : ℚ) ^ ((i : ℤ) - 1) := by
          rw [Finset.sum_insert hk_not_B, hkpow]
      _ ≤ wilfNumber (F w) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Fw fun _ _ _ ↦ zpow_nonneg (by positivity) _
  linarith

/-- On any non-terminal permutation (`w 0 ≠ 0`), every homing shuffle strictly increases
`wilfNumber`. -/
theorem wilfNumber_strict_mono_of_apply_zero_ne {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) {w : Perm (Fin n)}
    (hw : w 0 ≠ 0) : wilfNumber w < wilfNumber (F w) := by
  linarith [wilfNumber_add_one_le_of_apply_zero_ne hF hw]

end WilfNumbers

/-! ### Termination numbers, Wilf's bound, and half-integrality witness -/

section TerminationNumbers

/-- Every homing shuffle on `Perm (Fin n)` terminates in strictly fewer than `2 ^ (n - 1)` steps
from every initial permutation `w`. -/
theorem homingShuffle_terminates_lt_two_pow {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) (w : Perm (Fin n)) :
    ∃ m < 2 ^ (n - 1), HomingTerminates F w m := by
  by_contra h
  push Not at h
  have hstep : ∀ m ≤ 2 ^ (n - 1), wilfNumber w + m ≤ wilfNumber (F^[m] w) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hlt : m < 2 ^ (n - 1) := lt_of_lt_of_le (Nat.lt_succ_self m) hm
      have hne : (F^[m] w) 0 ≠ 0 := h m hlt
      have h1 := wilfNumber_add_one_le_of_apply_zero_ne hF hne
      have ih' := ih hlt.le
      rw [Function.iterate_succ_apply' F m w]
      push_cast
      linarith
  have hbound := hstep (2 ^ (n - 1)) le_rfl
  have hlt := wilfNumber_lt_two_pow_sub_one (F^[2 ^ (n - 1)] w)
  have hnonneg := wilfNumber_nonneg w
  push_cast at hbound
  linarith

/-- Every homing shuffle on `Perm (Fin n)` terminates by step `2 ^ (n - 1) - 1` on every `w`. -/
theorem homingShuffle_terminates_two_pow_sub_one {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) (w : Perm (Fin n)) :
    HomingTerminates F w (2 ^ (n - 1) - 1) := by
  obtain ⟨m, hm, hterm⟩ := homingShuffle_terminates_lt_two_pow hF w
  exact hF.homingTerminates_of_le hterm (Nat.le_pred_of_lt hm)

/-- The *termination number* of `F : Perm (Fin n) → Perm (Fin n)` is the least `m : ℕ` such
that `HomingTerminates F w m` holds for all `w : Perm (Fin n)`. -/
noncomputable def terminationNumber {n : ℕ} [NeZero n]
    (F : Perm (Fin n) → Perm (Fin n)) : ℕ :=
  sInf {m : ℕ | ∀ w : Perm (Fin n), HomingTerminates F w m}

theorem terminationNumber_def {n : ℕ} [NeZero n] (F : Perm (Fin n) → Perm (Fin n)) :
    terminationNumber F = sInf {m : ℕ | ∀ w : Perm (Fin n), HomingTerminates F w m} := rfl

/-- The termination number of `F` expressed directly in terms of `(F^[m] w) 0 = 0`. -/
theorem terminationNumber_eq_sInf_apply_zero {n : ℕ} [NeZero n]
    (F : Perm (Fin n) → Perm (Fin n)) :
    terminationNumber F = sInf {m : ℕ | ∀ w : Perm (Fin n), (F^[m] w) 0 = 0} := by
  rw [terminationNumber_def]
  simp only [homingTerminates_iff]

/-- Nonemptiness of the set of uniform termination times for any homing shuffle `F`. -/
theorem terminationNumber_set_nonempty {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) :
    {m : ℕ | ∀ w : Perm (Fin n), HomingTerminates F w m}.Nonempty :=
  ⟨2 ^ (n - 1) - 1, homingShuffle_terminates_two_pow_sub_one hF⟩

/-- Any uniform termination step `m` bounds `terminationNumber F` from above. -/
theorem terminationNumber_le_of_forall {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} {m : ℕ}
    (hm : ∀ w : Perm (Fin n), HomingTerminates F w m) :
    terminationNumber F ≤ m :=
  Nat.sInf_le hm

/-- Every permutation `w` terminates under `F` at step `terminationNumber F`. -/
theorem homingTerminates_terminationNumber {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) (w : Perm (Fin n)) :
    HomingTerminates F w (terminationNumber F) :=
  (Nat.sInf_mem (terminationNumber_set_nonempty hF)) w

/-- Every permutation terminates under `F` at step `terminationNumber F`, and `terminationNumber F`
is minimal among all uniform termination steps. -/
theorem terminationNumber_spec {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) :
    (∀ w : Perm (Fin n), HomingTerminates F w (terminationNumber F)) ∧
      ∀ m : ℕ, (∀ w : Perm (Fin n), HomingTerminates F w m) → terminationNumber F ≤ m :=
  ⟨homingTerminates_terminationNumber hF, fun _ hm ↦ terminationNumber_le_of_forall hm⟩

/-- Characterization of upper bounds on `terminationNumber F`. -/
theorem terminationNumber_le_iff {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) {m : ℕ} :
    terminationNumber F ≤ m ↔ ∀ w : Perm (Fin n), HomingTerminates F w m :=
  ⟨fun h w ↦ hF.homingTerminates_of_le (homingTerminates_terminationNumber hF w) h,
    terminationNumber_le_of_forall⟩

/-- A witness failing to terminate at step `m` proves `m + 1 ≤ terminationNumber F`. -/
theorem le_terminationNumber_of_not_homingTerminates {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) {m : ℕ}
    {w : Perm (Fin n)} (hw : ¬ HomingTerminates F w m) : m + 1 ≤ terminationNumber F := by
  by_contra h
  exact hw ((terminationNumber_le_iff hF).mp (by omega) w)

/-- Universal upper bound on the termination number of any homing shuffle on `Perm (Fin n)`:
`terminationNumber F < 2 ^ (n - 1)`. -/
theorem homingShuffle_terminationNumber_lt {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) :
    terminationNumber F < 2 ^ (n - 1) :=
  lt_of_le_of_lt (terminationNumber_le_of_forall (homingShuffle_terminates_two_pow_sub_one hF))
    (Nat.sub_lt (pow_pos (by decide) _) Nat.one_pos)

/-- All iterates at or past `terminationNumber F` equal `F^[terminationNumber F] w`. -/
theorem IsHomingShuffle.iterate_terminationNumber_eq {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) {w : Perm (Fin n)} {q : ℕ}
    (hq : terminationNumber F ≤ q) : F^[q] w = F^[terminationNumber F] w :=
  hF.iterate_eq_of_homingTerminates (homingTerminates_terminationNumber hF w) hq

/-- A permutation sorted by a homing shuffle hits `1` by step `terminationNumber F`. -/
theorem IsHomingShuffle.iterate_eq_one_of_homingSorts {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) {w : Perm (Fin n)}
    (hw : HomingSorts F w) : F^[terminationNumber F] w = 1 := by
  obtain ⟨m, hm⟩ := hw
  have hterm : HomingTerminates F w m := by
    rw [homingTerminates_iff, hm]
    rfl
  have h1 := hF.iterate_eq_of_homingTerminates hterm (le_max_left m (terminationNumber F))
  have h2 := hF.iterate_terminationNumber_eq (w := w) (le_max_right m (terminationNumber F))
  rw [← h2, h1, hm]

/-- `w` is sorted by `F` if and only if `F^[terminationNumber F] w = 1`. -/
theorem IsHomingShuffle.homingSorts_iff_iterate_terminationNumber_eq_one {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) (w : Perm (Fin n)) :
    HomingSorts F w ↔ F^[terminationNumber F] w = 1 :=
  ⟨hF.iterate_eq_one_of_homingSorts, fun h ↦ ⟨terminationNumber F, h⟩⟩

/-- Termination is permanent: once a homing shuffle `F` terminates on `w` at step `m`, every later
iterate `q ≥ m` equals `F^[m] w` and also satisfies `HomingTerminates F w q`. -/
theorem termination_is_forever {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) {w : Perm (Fin n)} {m : ℕ}
    (hm : HomingTerminates F w m) :
    ∀ q ≥ m, F^[q] w = F^[m] w ∧ HomingTerminates F w q :=
  fun _ hq ↦ ⟨hF.iterate_eq_of_homingTerminates hm hq, hF.homingTerminates_of_le hm hq⟩

private lemma iterate_two_pow_apply_zero {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) (w : Perm (Fin n)) :
    (F^[2 ^ (n - 1)] w) 0 = 0 := by
  have hterm : HomingTerminates F w (2 ^ (n - 1) - 1) :=
    homingShuffle_terminates_two_pow_sub_one hF w
  have hle : 2 ^ (n - 1) - 1 ≤ 2 ^ (n - 1) := Nat.sub_le _ _
  exact (homingTerminates_iff F w (2 ^ (n - 1))).mp
    (termination_is_forever hF hterm (2 ^ (n - 1)) hle).2

/-- For every `n ≥ 1`, every homing shuffle `F`, and every `w : Perm (Fin n)`, the iterate
`F^[2 ^ (n - 1)] w` has already terminated, so its Wilf number has the half-integer form
`k + 1 / 2` for some `k : ℕ`. -/
theorem wilfNumber_iterate_two_pow_eq_nat_add_half {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) (w : Perm (Fin n)) :
    ∃ k : ℕ, wilfNumber (F^[2 ^ (n - 1)] w) = (k : ℚ) + 1 / 2 :=
  wilfNumber_eq_nat_add_half_of_apply_zero_eq (iterate_two_pow_apply_zero hF w)

/-- For every `n ≥ 1`, every homing shuffle `F`, and every `w : Perm (Fin n)`, the Wilf number
`wilfNumber (F^[2 ^ (n - 1)] w)` is never an integer. -/
theorem wilfNumber_iterate_two_pow_not_int {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) (w : Perm (Fin n)) :
    ∀ z : ℤ, wilfNumber (F^[2 ^ (n - 1)] w) ≠ z :=
  wilfNumber_not_int_of_apply_zero_eq (iterate_two_pow_apply_zero hF w)

/-- Concrete `n = 2` witness with `w = Equiv.swap 0 1 : Perm (Fin 2)`: initially `w 0 ≠ 0` and
`wilfNumber w = 0`, whereas after `2 ^ (2 - 1)` iterations of any homing shuffle `F` (and
specifically `transpositionShuffle`) the iterate equals `1`, giving `wilfNumber = 3 / 2 ∉ ℤ`. -/
theorem wilfNumber_iterate_two_pow_witness_two :
    let w : Perm (Fin 2) := Equiv.swap 0 1
    w 0 ≠ 0 ∧ wilfNumber w = 0 ∧
      (∀ (F : Perm (Fin 2) → Perm (Fin 2)), IsHomingShuffle F →
        F^[2 ^ (2 - 1)] w = 1 ∧
          wilfNumber (F^[2 ^ (2 - 1)] w) = (1 : ℕ) + 1 / 2 ∧
          ∀ z : ℤ, wilfNumber (F^[2 ^ (2 - 1)] w) ≠ z) ∧
      (transpositionShuffle^[2 ^ (2 - 1)] w = 1 ∧
        wilfNumber (transpositionShuffle^[2 ^ (2 - 1)] w) = 3 / 2 ∧
        ∀ z : ℤ, wilfNumber (transpositionShuffle^[2 ^ (2 - 1)] w) ≠ z) := by
  intro w
  have hw0 : w 0 ≠ 0 := by decide
  have hw_wilf : wilfNumber w = 0 := by
    rw [wilfNumber_def]
    have hempty : Finset.univ.filter (fun i : Fin 2 ↦ w i = i) = ∅ := by decide
    simp [hempty]
  have hone : wilfNumber (1 : Perm (Fin 2)) = 3 / 2 := by
    rw [wilfNumber_one, Fin.sum_univ_two]
    norm_num
  have hgen : ∀ (F : Perm (Fin 2) → Perm (Fin 2)), IsHomingShuffle F →
      F^[2 ^ (2 - 1)] w = 1 ∧
        wilfNumber (F^[2 ^ (2 - 1)] w) = (1 : ℕ) + 1 / 2 ∧
        ∀ z : ℤ, wilfNumber (F^[2 ^ (2 - 1)] w) ≠ z := by
    intro F hF
    have hFw1 : F w 1 = 1 := by
      have hw01 : w 0 = 1 := rfl
      simpa [hw01] using hF.apply_apply_zero w
    have hFw0 : F w 0 = 0 := by
      have hne : F w 0 ≠ F w 1 := (F w).injective.ne (by decide)
      rw [hFw1] at hne
      omega
    have hFw : F w = 1 := by
      ext i
      fin_cases i
      · simp [hFw0]
      · simp [hFw1]
    have hF1 : F 1 = 1 := hF.apply_eq_self_of_apply_zero rfl
    have hiter : F^[2 ^ (2 - 1)] w = 1 := by
      change F (F w) = 1
      rw [hFw, hF1]
    refine ⟨hiter, ?_, wilfNumber_iterate_two_pow_not_int hF w⟩
    rw [hiter, hone]
    norm_num
  obtain ⟨hTiter, _, hTnot⟩ := hgen transpositionShuffle isHomingShuffle_transpositionShuffle
  exact ⟨hw0, hw_wilf, hgen, hTiter, by rw [hTiter, hone], hTnot⟩

end TerminationNumbers

/-! ### Exact termination number `n - 1` of the transposition shuffle -/

section TranspositionTermination

private lemma transpositionShuffle_shrinks {n : ℕ} [NeZero n] (w : Perm (Fin n))
    {L : ℕ} (hLmin : ∀ k : ℕ, 0 < k → k < L → (w ^ k) 0 ≠ 0) :
    ∀ m : ℕ, m < L →
      (transpositionShuffle^[m] w) 0 = (w ^ (m + 1)) 0 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ m → (transpositionShuffle^[m] w) ((w ^ k) 0) = (w ^ k) 0) ∧
        (∀ x : Fin n, x ≠ 0 → (∀ k : ℕ, 1 ≤ k → k ≤ m → x ≠ (w ^ k) 0) →
          (transpositionShuffle^[m] w) x = w x) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨by simp, fun k hk1 hk0 ↦ by omega, fun x _ _ ↦ rfl⟩
  | succ m ih =>
    intro hm
    have hm' : m < L := lt_trans (Nat.lt_succ_self m) hm
    obtain ⟨ih0, ihfixed, ihother⟩ := ih hm'
    set u : Perm (Fin n) := transpositionShuffle^[m] w
    have hstep : transpositionShuffle^[m + 1] w = transpositionShuffle u :=
      Function.iterate_succ_apply' _ _ _
    have hu0 : u 0 = (w ^ (m + 1)) 0 := ih0
    have hu0_ne : u 0 ≠ 0 := by
      rw [hu0]
      exact hLmin (m + 1) (Nat.succ_pos m) hm
    have hu0_fresh : ∀ k : ℕ, 1 ≤ k → k ≤ m → u 0 ≠ (w ^ k) 0 := by
      intro k hk1 hkm heq
      rw [hu0] at heq
      have hadd : m + 1 = k + (m + 1 - k) := by omega
      rw [hadd, pow_add, Perm.mul_apply] at heq
      have hzero : (w ^ (m + 1 - k)) 0 = 0 := (w ^ k).injective heq
      exact hLmin (m + 1 - k) (by omega) (by omega) hzero
    refine ⟨?_, ?_, ?_⟩
    · have hu_zero : transpositionShuffle u 0 = u ((w ^ (m + 1)) 0) := by
        rw [transpositionShuffle_apply_zero, hu0]
      have ih_at := ihother ((w ^ (m + 1)) 0) (hu0 ▸ hu0_ne)
        (fun k hk1 hkm ↦ hu0 ▸ hu0_fresh k hk1 hkm)
      rw [hstep, hu_zero, ih_at, ← Perm.mul_apply, ← pow_succ']
    · intro k hk1 hkm
      rw [hstep]
      rcases Nat.eq_or_lt_of_le hkm with rfl | hklt
      · rw [← hu0, transpositionShuffle_apply_apply_zero]
      · have hkne0 : (w ^ k) 0 ≠ 0 := hLmin k hk1 (lt_trans hklt hm)
        have hkne : (w ^ k) 0 ≠ u 0 := (hu0_fresh k hk1 (Nat.lt_succ_iff.mp hklt)).symm
        rw [transpositionShuffle_apply_of_ne _ hkne0 hkne]
        exact ihfixed k hk1 (Nat.lt_succ_iff.mp hklt)
    · intro x hx0 hxfresh
      rw [hstep, transpositionShuffle_apply_of_ne _ hx0 (hu0 ▸ hxfresh (m + 1) (Nat.succ_pos m)
        le_rfl)]
      exact ihother x hx0 fun k hk1 hkm ↦ hxfresh k hk1 (Nat.le_succ_of_le hkm)

private lemma exists_cycleLen_zero {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ n ∧ (w ^ L) 0 = 0 ∧
      (∀ k : ℕ, 0 < k → k < L → (w ^ k) 0 ≠ 0) ∧
      (∀ x : Fin n, w.SameCycle 0 x ↔ ∃ k < L, (w ^ k) 0 = x) := by
  classical
  by_cases hw0 : w 0 = 0
  · refine ⟨1, le_rfl, NeZero.pos n, by simpa using hw0, fun k hk1 hk2 ↦ by omega, fun x ↦ ?_⟩
    refine ⟨fun h ↦ ⟨0, Nat.one_pos, h.eq_of_left hw0⟩, ?_⟩
    rintro ⟨k, hk, rfl⟩
    obtain rfl : k = 0 := by omega
    exact SameCycle.rfl
  · let c := w.cycleOf 0
    have hc : c.IsCycle := isCycle_cycleOf w hw0
    have hLpos : 0 < c.support.card := hc.nonempty_support.card_pos
    have hLle : c.support.card ≤ n := by
      simpa using Finset.card_le_univ c.support
    have hc0 : c 0 ≠ 0 := by
      simpa [c, cycleOf_apply_self] using hw0
    refine ⟨c.support.card, hLpos, hLle, ?_, ?_, ?_⟩
    · rw [← cycleOf_pow_apply_self w 0 c.support.card, ← hc.orderOf, pow_orderOf_eq_one,
        Perm.one_apply]
    · intro k hk1 hk2 heq
      rw [← cycleOf_pow_apply_self w 0 k] at heq
      have hpow : c ^ k = 1 := (hc.pow_eq_one_iff' hc0).mpr heq
      exact pow_ne_one_of_lt_orderOf hk1.ne' (hc.orderOf.symm ▸ hk2) hpow
    · intro x
      refine ⟨fun hx ↦ ?_, ?_⟩
      · have hxmem : x ∈ w.toList 0 :=
          Equiv.Perm.mem_toList_iff.mpr ⟨hx, mem_support.mpr hw0⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxmem
        rw [Equiv.Perm.length_toList] at hk
        exact ⟨k, hk, (Equiv.Perm.getElem_toList w 0 k (by simpa using hk)).symm⟩
      · rintro ⟨k, _, rfl⟩
        exact SameCycle.rfl.pow_right

/-- After `n - 1` (or any `q ≥ n - 1`) steps of `transpositionShuffle`, `w` fixes the cycle of
`0` and agrees with `w` everywhere else. -/
theorem iterate_transpositionShuffle_apply {n : ℕ} [NeZero n] (w : Perm (Fin n)) {q : ℕ}
    (hq : n - 1 ≤ q) (x : Fin n) :
    (transpositionShuffle^[q] w) x = if w.SameCycle 0 x then x else w x := by
  obtain ⟨L, hL1, hLn, hLpow, hLmin, hLcyc⟩ := exists_cycleLen_zero w
  have hm := transpositionShuffle_shrinks w hLmin (L - 1) (Nat.sub_lt hL1 Nat.one_pos)
  rw [Nat.sub_add_cancel hL1] at hm
  have hterm : HomingTerminates transpositionShuffle w (L - 1) := by
    rw [homingTerminates_iff, hm.1, hLpow]
  rw [isHomingShuffle_transpositionShuffle.iterate_eq_of_homingTerminates hterm (by omega)]
  by_cases hsc : w.SameCycle 0 x
  · rw [ite_eq_left hsc]
    obtain ⟨k, hkL, rfl⟩ := (hLcyc x).mp hsc
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hterm
    · exact hm.2.1 k hkpos (Nat.le_pred_of_lt hkL)
  · rw [ite_eq_right hsc]
    refine hm.2.2 x (fun h0 ↦ hsc (h0 ▸ SameCycle.rfl)) fun k _ _ heq ↦ ?_
    exact hsc ((hLcyc x).mpr ⟨k, by omega, heq.symm⟩)

/-- The transposition shuffle terminates in at most `n - 1` iterations on every permutation of
`Fin n`. -/
theorem transpositionShuffle_terminates_sub_one {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    HomingTerminates transpositionShuffle w (n - 1) := by
  rw [homingTerminates_iff, iterate_transpositionShuffle_apply w le_rfl 0,
    ite_eq_left SameCycle.rfl]

/-- The termination number of the transposition shuffle on `Perm (Fin n)` equals `n - 1`. -/
theorem transpositionShuffle_terminationNumber {n : ℕ} [NeZero n] :
    terminationNumber (transpositionShuffle (n := n)) = n - 1 := by
  refine le_antisymm
    (terminationNumber_le_of_forall transpositionShuffle_terminates_sub_one) ?_
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · exact absurd hn0 (Nat.not_lt.mpr (NeZero.pos n))
  · simp
  · let c : Perm (Fin n) := Fin.cycleRange ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    have hpow : ∀ (k : ℕ) (hk : k < n), (c ^ k) 0 = ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hlt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) <
            ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
          Fin.lt_def.mpr (by dsimp; omega)
        rw [pow_succ', Perm.mul_apply, ih (Nat.lt_of_succ_lt hk)]
        change Fin.cycleRange ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
          ⟨k, Nat.lt_of_succ_lt hk⟩ = ⟨k + 1, hk⟩
        exact Fin.ext (Fin.coe_cycleRange_of_lt hlt)
    have hc_min : ∀ k : ℕ, 0 < k → k < n → (c ^ k) 0 ≠ 0 := by
      intro k hk1 hk2
      rw [hpow k hk2]
      intro h0
      exact hk1.ne' (congrArg Fin.val h0)
    have hm := transpositionShuffle_shrinks c hc_min (n - 2) (by omega)
    have hnot : ¬ HomingTerminates transpositionShuffle c (n - 2) := by
      rw [homingTerminates_iff, hm.1, show n - 2 + 1 = n - 1 by omega]
      exact hc_min (n - 1) (by omega) (by omega)
    have hle := le_terminationNumber_of_not_homingTerminates
      isHomingShuffle_transpositionShuffle hnot
    omega

end TranspositionTermination

end Papers.arxiv_2410_22548
