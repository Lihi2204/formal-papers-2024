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
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic

import PaperLib.NumberTheory.ArithmeticFunction.DucciSequence.Coefficients
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_05319.PeriodCoefficients
import Papers.arxiv_2403_05319.Predecessors

/-!
# Maximal Ducci Tail Length and Cycle Subgroup for Odd Tuple Lengths

This module formalizes the main theorems of Lewis and Tefft, *Ducci on $\mathbb{Z}_m^n$ and the
Maximum Length for $n$ Odd* (`arXiv:2403.05319`):

1. **Maximal Ducci tail length (`maxLen_eq_of_odd`)**: for odd `n` and `m = 2 ^ l * m₁` with
   odd `m₁` and `l ≥ 0`, `Ducci.maxLen n m = l`.
2. **Tuples with odd coordinate sum (`len_eq_of_odd_sum`, `len_eq_of_odd_val_sum`)**: for odd `n`,
   odd `m₁`, `l ≥ 1`, and `m = 2 ^ l * m₁`, every tuple in `(ZMod m)^n` with odd coordinate sum
   has tail length `Ducci.len n m x = l`.
3. **Cycle subgroup characterization (`sumDvdSubgroup`, `cycleSubgroup_eq_of_odd`,
   `cycleSet_eq_of_odd`)**: for odd `n`, odd `m₁`, `l ≥ 1`, and `m = 2 ^ l * m₁`,
   `Ducci.cycleSubgroup n m` consists precisely of the tuples `(x₁, ..., xₙ) ∈ (ZMod m)^n`
   whose coordinate sum is divisible by `2 ^ l` (equivalently, congruent to `0` modulo `2 ^ l`),
   proved via the paper's binary branching-tree count showing that each cycle element has `2 ^ l`
   tuples in its branch.

## Main declarations

* `Papers.arxiv_2403_05319.maxLen_eq_of_odd`
* `Papers.arxiv_2403_05319.len_eq_of_odd_sum`,
  `Papers.arxiv_2403_05319.len_eq_of_odd_val_sum`
* `Papers.arxiv_2403_05319.sumDvdSubgroup`,
  `Papers.arxiv_2403_05319.mem_sumDvdSubgroup_iff`,
  `Papers.arxiv_2403_05319.mem_sumDvdSubgroup_iff_modEq`
* `Papers.arxiv_2403_05319.exists_odd_sum_preimage_of_mem_cycleSet`,
  `Papers.arxiv_2403_05319.cycleSubgroup_eq_of_odd`,
  `Papers.arxiv_2403_05319.cycleSet_eq_of_odd`

## Source correspondence

`main.tex` (`arXiv:2403.05319`, Sections 1 & 3):

* `main.tex:76-78`, proof `427-454`: `maxLen_eq_of_odd`.
* `main.tex:211-214`, proof `456-479`: `len_eq_of_odd_sum`,
  `len_eq_of_odd_val_sum`.
* `main.tex:83-86`, proof `481-501`: `sumDvdSubgroup`,
  `exists_odd_sum_preimage_of_mem_cycleSet`, `cycleSubgroup_eq_of_odd`, `cycleSet_eq_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05319

open PaperLib

/-! ### Period-Multiple Action Formula and Theorem `L_m(n) = l` -/

private theorem iterate_step_eq_add_sum {n m m₁ d z : ℕ} [NeZero n]
    (h0 : Ducci.coeff n d 0 ≡ z * m₁ + 1 [MOD m])
    (hs : ∀ s : Fin n, s ≠ 0 → Ducci.coeff n d s ≡ z * m₁ [MOD m])
    (x : Fin n → ZMod m) (i : Fin n) :
    (Ducci.step n (ZMod m))^[d] x i =
      x i + ((z * m₁ : ℕ) : ZMod m) * ∑ j : Fin n, x j := by
  rw [Ducci.iterate_step_apply]
  have hcoeff : ∀ s : Fin n,
      (Ducci.coeff n d s : ZMod m) =
        (if s = 0 then (1 : ZMod m) else 0) + ((z * m₁ : ℕ) : ZMod m) := by
    intro s
    by_cases h : s = 0
    · subst h
      have hcast : (Ducci.coeff n d 0 : ZMod m) = ((z * m₁ + 1 : ℕ) : ZMod m) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr h0
      rw [hcast, Nat.cast_add, Nat.cast_one]
      simp [add_comm]
    · have hcast : (Ducci.coeff n d s : ZMod m) = ((z * m₁ : ℕ) : ZMod m) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hs s h)
      simp [h, hcast]
  simp_rw [hcoeff, add_mul, Finset.sum_add_distrib]
  have hfirst : ∑ s : Fin n, (if s = 0 then (1 : ZMod m) else 0) * x (i + s) = x i := by
    rw [Finset.sum_eq_single (0 : Fin n)]
    · simp
    · intro s _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin n)) hmem
  have hsecond :
      ∑ s : Fin n, ((z * m₁ : ℕ) : ZMod m) * x (i + s) =
        ((z * m₁ : ℕ) : ZMod m) * ∑ j : Fin n, x j := by
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ ↦ rfl
  rw [hfirst, hsecond]

/-- For odd `n` and `m = 2 ^ l * m₁` with `m₁` odd and `l ≥ 0`, the maximal Ducci tail length on
`(ZMod m)^n` equals `l`. -/
theorem maxLen_eq_of_odd {n m l m₁ : ℕ} (hn : Odd n) (hm₁ : Odd m₁)
    (hm : m = 2 ^ l * m₁) :
    Ducci.maxLen n m = l := by
  subst hm
  cases l with
  | zero =>
    rw [pow_zero, one_mul]
    exact maxLen_eq_zero_of_odd_odd hn hm₁
  | succ l' =>
    set m : ℕ := 2 ^ (l' + 1) * m₁
    have : NeZero n := NeZero.of_pos hn.pos
    have hm_pos : 0 < m := Nat.mul_pos (pow_pos (by decide) _) hm₁.pos
    have : NeZero m := NeZero.of_pos hm_pos
    have hm_even : Even m := ⟨2 ^ l' * m₁, by simp only [m, pow_succ]; ring⟩
    have hhalf : m / 2 = 2 ^ l' * m₁ := by
      have hm2 : m = 2 * (2 ^ l' * m₁) := by simp only [m, pow_succ]; ring
      rw [hm2, Nat.mul_div_right _ (by decide)]
    let u : Fin n → ZMod m := (Ducci.step n (ZMod m))^[l'] (Ducci.basicTuple n (ZMod m))
    let v : Fin n → ZMod m := halfShift u
    let d : ℕ := (Ducci.maxLen n m + 1) * Ducci.maxPer n m
    have hper_pos : 0 < Ducci.maxPer n m := by rw [Ducci.maxPer_def]; exact Ducci.per_pos _
    have hd_gt : Ducci.maxLen n m < d := by
      have h1 : Ducci.maxLen n m + 1 ≤ (Ducci.maxLen n m + 1) * Ducci.maxPer n m :=
        Nat.le_mul_of_pos_right _ hper_pos
      omega
    have hd_dvd : Ducci.maxPer n m ∣ d := dvd_mul_left _ _
    obtain ⟨z, _, _, h0, hs⟩ := exists_odd_pos_coeff_modEq hn hm₁ (Nat.succ_pos l') rfl hd_gt hd_dvd
    have hsum_u : ∑ j : Fin n, u j = ((2 ^ l' : ℕ) : ZMod m) := by
      dsimp only [u]
      rw [Ducci.sum_iterate_step]
      have hbt : ∑ j : Fin n, Ducci.basicTuple n (ZMod m) j = 1 := by
        rw [Ducci.basicTuple_eq_single, Finset.sum_eq_single (-1 : Fin n)]
        · simp
        · intro j _ hne
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ (-1 : Fin n)) hmem
      rw [hbt, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hsum_v :
        ∑ j : Fin n, v j = (n : ZMod m) * ((2 ^ l' * m₁ : ℕ) : ZMod m) +
          ((2 ^ l' : ℕ) : ZMod m) := by
      dsimp only [v]
      simp_rw [halfShift_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hhalf, hsum_u]
    have hprod_zero : ((z * m₁ : ℕ) : ZMod m) * ∑ j : Fin n, v j = 0 := by
      rw [hsum_v]
      have hrew :
          ((z * m₁ : ℕ) : ZMod m) *
              ((n : ZMod m) * ((2 ^ l' * m₁ : ℕ) : ZMod m) + ((2 ^ l' : ℕ) : ZMod m)) =
            ((2 ^ l' * m₁ * z * (m₁ * n + 1) : ℕ) : ZMod m) := by
        push_cast
        ring
      rw [hrew, ZMod.natCast_eq_zero_iff]
      have hev : Even (m₁ * n + 1) := (hm₁.mul hn).add_odd odd_one
      obtain ⟨q, hq⟩ := hev
      refine ⟨z * q, ?_⟩
      calc 2 ^ l' * m₁ * z * (m₁ * n + 1)
          = 2 ^ l' * m₁ * z * (q + q) := by rw [hq]
        _ = (2 ^ (l' + 1) * m₁) * (z * q) := by rw [pow_succ]; ring
    have hfix_v : (Ducci.step n (ZMod m))^[d] v = v := by
      ext i
      rw [iterate_step_eq_add_sum h0 hs v i, hprod_zero, add_zero]
    have hv_mem : v ∈ Ducci.cycleSet n m := by
      rw [Ducci.mem_cycleSet_iff_periodicPts]
      exact ⟨d, by omega, hfix_v⟩
    have hstep_vu : Ducci.step n (ZMod m) v = Ducci.step n (ZMod m) u :=
      step_halfShift_eq hm_even u
    have hstep_u :
        Ducci.step n (ZMod m) u = (Ducci.step n (ZMod m))^[l' + 1] (Ducci.basicTuple n (ZMod m)) :=
      (Function.iterate_succ_apply' (Ducci.step n (ZMod m)) l' (Ducci.basicTuple n (ZMod m))).symm
    have hle : Ducci.maxLen n m ≤ l' + 1 := by
      rw [Ducci.maxLen_def, ← Ducci.iterate_mem_cycleSet_iff, ← hstep_u, ← hstep_vu]
      exact Ducci.step_mem_cycleSet hv_mem
    have hu_not : u ∉ Ducci.cycleSet n m := by
      intro hu_mem
      have heq : v = u := Ducci.step_injOn_cycleSet n m hv_mem hu_mem hstep_vu
      exact halfShift_ne_self hm_even u heq
    have hnot_le : ¬ Ducci.maxLen n m ≤ l' := by
      rw [Ducci.maxLen_def, ← Ducci.iterate_mem_cycleSet_iff]
      exact hu_not
    omega

/-! ### Tuples with Odd Coordinate Sum Have Maximal Tail Length `l` -/

/-- For odd `n`, odd `m₁`, `l ≥ 1`, and `m = 2 ^ l * m₁`, every tuple `x : Fin n → ZMod m` whose
coordinate sum is odd has tail length `Ducci.len n m x = l`. -/
theorem len_eq_of_odd_sum {n m l m₁ : ℕ} (hn : Odd n) (hm₁ : Odd m₁)
    (hl : 1 ≤ l) (hm : m = 2 ^ l * m₁) (x : Fin n → ZMod m)
    (hx : Odd (∑ i : Fin n, x i)) :
    Ducci.len n m x = l := by
  have : NeZero n := NeZero.of_pos hn.pos
  have hm_pos : 0 < m := hm ▸ Nat.mul_pos (pow_pos (by decide) _) hm₁.pos
  have : NeZero m := NeZero.of_pos hm_pos
  have hm_even : Even m := even_iff_two_dvd.mpr
    (hm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m₁)
  have hmax : Ducci.maxLen n m = l := maxLen_eq_of_odd hn hm₁ hm
  have hle : Ducci.len n m x ≤ l := hmax ▸ Ducci.len_le_maxLen x
  by_contra hne
  have hlt : Ducci.len n m x ≤ l - 1 := by omega
  let d : ℕ := (Ducci.maxLen n m + 1) * Ducci.maxPer n m
  have hper_pos : 0 < Ducci.maxPer n m := by rw [Ducci.maxPer_def]; exact Ducci.per_pos _
  have hd_gt : Ducci.maxLen n m < d := by
    have h1 : Ducci.maxLen n m + 1 ≤ (Ducci.maxLen n m + 1) * Ducci.maxPer n m :=
      Nat.le_mul_of_pos_right _ hper_pos
    omega
  have hd_dvd : Ducci.maxPer n m ∣ d := dvd_mul_left _ _
  have hd_per_x : Ducci.per n m x ∣ d := (Ducci.per_dvd_maxPer x).trans hd_dvd
  have hrep : (Ducci.step n (ZMod m))^[d] ((Ducci.step n (ZMod m))^[l - 1] x) =
      (Ducci.step n (ZMod m))^[l - 1] x := by
    rw [← Function.iterate_add_apply, add_comm]
    exact Ducci.iterate_eq_of_len_le_of_per_dvd hlt hd_per_x
  obtain ⟨z, _, hz_odd, h0, hs⟩ := exists_odd_pos_coeff_modEq hn hm₁ hl hm hd_gt hd_dvd
  have h0_eq :
      ((Ducci.step n (ZMod m))^[l - 1] x) 0 +
          ((z * m₁ : ℕ) : ZMod m) * ∑ j : Fin n, ((Ducci.step n (ZMod m))^[l - 1] x) j =
        ((Ducci.step n (ZMod m))^[l - 1] x) 0 := by
    rw [← iterate_step_eq_add_sum h0 hs ((Ducci.step n (ZMod m))^[l - 1] x) 0, hrep]
  have hzero : ((z * m₁ : ℕ) : ZMod m) * ∑ j : Fin n, ((Ducci.step n (ZMod m))^[l - 1] x) j = 0 :=
    add_eq_left.mp h0_eq
  rw [Ducci.sum_iterate_step] at hzero
  set S : ℕ := (∑ j : Fin n, x j).val
  have hS_odd : Odd S := (odd_zmod_iff_odd_val hm_even (∑ j : Fin n, x j)).mp hx
  have hcast_zero : ((2 ^ (l - 1) * m₁ * (z * S) : ℕ) : ZMod m) = 0 := by
    have hrew :
        ((2 ^ (l - 1) * m₁ * (z * S) : ℕ) : ZMod m) =
          ((z * m₁ : ℕ) : ZMod m) * ((2 : ZMod m) ^ (l - 1) * ∑ j : Fin n, x j) := by
      have hS_cast : (S : ZMod m) = ∑ j : Fin n, x j := ZMod.natCast_zmod_val _
      push_cast
      rw [hS_cast]
      ring
    rw [hrew, hzero]
  have hdvd : m ∣ 2 ^ (l - 1) * m₁ * (z * S) := (ZMod.natCast_eq_zero_iff _ m).mp hcast_zero
  have hm_split : m = 2 ^ (l - 1) * m₁ * 2 := by
    have hl1 : l = (l - 1) + 1 := by omega
    conv_lhs => rw [hm, hl1, pow_succ]
    ring
  rw [hm_split] at hdvd
  have h2dvd : 2 ∣ z * S :=
    (mul_dvd_mul_iff_left (Nat.mul_pos (pow_pos (by decide) _) hm₁.pos).ne').mp hdvd
  have hodd_prod : Odd (z * S) := hz_odd.mul hS_odd
  exact (Nat.not_even_iff_odd.mpr hodd_prod) (even_iff_two_dvd.mpr h2dvd)

/-- Natural-number representative form of `len_eq_of_odd_sum`: if `∑ i, (x i).val` is odd, then
`Ducci.len n m x = l`. -/
theorem len_eq_of_odd_val_sum {n m l m₁ : ℕ} (hn : Odd n) (hm₁ : Odd m₁)
    (hl : 1 ≤ l) (hm : m = 2 ^ l * m₁) (x : Fin n → ZMod m)
    (hx : Odd (∑ i : Fin n, (x i).val)) :
    Ducci.len n m x = l := by
  have hm_pos : 0 < m := hm ▸ Nat.mul_pos (pow_pos (by decide) _) hm₁.pos
  have : NeZero m := NeZero.of_pos hm_pos
  have hm_even : Even m := even_iff_two_dvd.mpr
    (hm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m₁)
  exact len_eq_of_odd_sum hn hm₁ hl hm x ((odd_sum_zmod_iff_odd_sum_val hm_even x).mpr hx)

/-! ### Cycle Subgroup Characterization for Odd `n` -/

/-- The additive subgroup of `(ZMod m)^n` consisting of tuples whose coordinate sum is divisible
by `k` in `ZMod m`. -/
def sumDvdSubgroup (n m k : ℕ) : AddSubgroup (Fin n → ZMod m) where
  carrier := {x | (k : ZMod m) ∣ ∑ i : Fin n, x i}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib]
    exact dvd_add hx hy
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib]
    exact dvd_neg.mpr hx

/-- Definitional carrier unfolding of `sumDvdSubgroup`. -/
theorem sumDvdSubgroup_carrier (n m k : ℕ) :
    (sumDvdSubgroup n m k : Set (Fin n → ZMod m)) = {x | (k : ZMod m) ∣ ∑ i : Fin n, x i} := by
  rfl

/-- Membership characterization for `sumDvdSubgroup`. -/
@[simp, grind =]
theorem mem_sumDvdSubgroup_iff {n m k : ℕ} (x : Fin n → ZMod m) :
    x ∈ sumDvdSubgroup n m k ↔ (k : ZMod m) ∣ ∑ i : Fin n, x i := by
  rfl

/-- When `m = k * m₁` is positive, membership in `sumDvdSubgroup n m k` is equivalent to
`∑ i, (x i).val ≡ 0 [MOD k]`. -/
theorem mem_sumDvdSubgroup_iff_modEq {n m k m₁ : ℕ} [NeZero m] (hm : m = k * m₁)
    (x : Fin n → ZMod m) :
    x ∈ sumDvdSubgroup n m k ↔ ∑ i : Fin n, (x i).val ≡ 0 [MOD k] := by
  rw [mem_sumDvdSubgroup_iff, Nat.modEq_zero_iff_dvd]
  have hsum_cast : ((∑ i : Fin n, (x i).val : ℕ) : ZMod m) = ∑ i : Fin n, x i := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ZMod.natCast_zmod_val (x i)
  constructor
  · rintro ⟨c, hc⟩
    have hmod : ∑ i : Fin n, (x i).val ≡ k * c.val [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, hsum_cast, Nat.cast_mul, ZMod.natCast_zmod_val, hc]
    have hk : ∑ i : Fin n, (x i).val ≡ k * c.val [MOD k] :=
      hmod.of_dvd (hm ▸ dvd_mul_right k m₁)
    exact (Nat.ModEq.dvd_iff hk (dvd_refl k)).mpr (dvd_mul_right k c.val)
  · rintro ⟨r, hr⟩
    refine ⟨(r : ZMod m), ?_⟩
    rw [← hsum_cast, hr, Nat.cast_mul]

private theorem step_bijOn_cycleSet (n m : ℕ) :
    Set.BijOn (Ducci.step n (ZMod m)) (Ducci.cycleSet n m) (Ducci.cycleSet n m) := by
  have heq : Ducci.cycleSet n m = Function.periodicPts (Ducci.step n (ZMod m)) := by
    ext u
    exact Ducci.mem_cycleSet_iff_periodicPts u
  rw [heq]
  exact Function.bijOn_periodicPts (Ducci.step n (ZMod m))

private theorem card_level_eq {n m l m₁ : ℕ} [NeZero m]
    (hn : Odd n) (hm₁ : Odd m₁) (hl : 1 ≤ l) (hm : m = 2 ^ l * m₁)
    {v : Fin n → ZMod m} (hv : v ∈ Ducci.cycleSet n m) :
    ∀ k : ℕ, 1 ≤ k → k ≤ l →
      (Finset.univ.filter (fun u : Fin n → ZMod m ↦
        Ducci.len n m u = k ∧ (Ducci.step n (ZMod m))^[k] u = v)).card = 2 ^ (k - 1) := by
  classical
  have : NeZero n := NeZero.of_pos hn.pos
  have hm_even : Even m := even_iff_two_dvd.mpr
    (hm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m₁)
  intro k hk1 hkl
  induction k, hk1 using Nat.le_induction with
  | base =>
    obtain ⟨vc, hvc_mem, hvc_step⟩ := (step_bijOn_cycleSet n m).2.2 hv
    have hpred_vc : IsPredecessor vc v := (isPredecessor_iff vc v).mpr hvc_step
    have hpair := predecessors_eq_pair_of_odd_even hn hm_even hpred_vc
    have hhalf_step : Ducci.step n (ZMod m) (halfShift vc) = v := by
      rw [step_halfShift_eq hm_even, hvc_step]
    have hhalf_not : halfShift vc ∉ Ducci.cycleSet n m := by
      intro hmem
      exact halfShift_ne_self hm_even vc
        (Ducci.step_injOn_cycleSet n m hmem hvc_mem (hhalf_step.trans hvc_step.symm))
    have hset :
        Finset.univ.filter (fun u : Fin n → ZMod m ↦
          Ducci.len n m u = 1 ∧ (Ducci.step n (ZMod m))^[1] u = v) = {halfShift vc} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.iterate_one,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, hstep⟩
        have hu_not : u ∉ Ducci.cycleSet n m := by
          intro hu_mem
          have := (Ducci.len_eq_zero_iff u).mpr hu_mem
          omega
        have hu_mem_pred : u ∈ predecessors v := (mem_predecessors_iff u v).mpr hstep
        rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hu_mem_pred
        rcases hu_mem_pred with rfl | rfl
        · exact absurd hvc_mem hu_not
        · rfl
      · rintro rfl
        refine ⟨?_, hhalf_step⟩
        have h1 : Ducci.len n m (Ducci.step n (ZMod m) (halfShift vc)) =
            Ducci.len n m (halfShift vc) - 1 := Ducci.len_step_of_notMem_cycleSet hhalf_not
        have h0 : Ducci.len n m v = 0 := (Ducci.len_eq_zero_iff v).mpr hv
        have hpos : 0 < Ducci.len n m (halfShift vc) :=
          Nat.pos_of_ne_zero fun h ↦ hhalf_not ((Ducci.len_eq_zero_iff _).mp h)
        rw [hhalf_step, h0] at h1
        omega
    rw [hset, Finset.card_singleton]
    rfl
  | succ k hk1 ih =>
    have hkl' : k ≤ l := by omega
    have hk_lt : k < l := by omega
    let prev : Finset (Fin n → ZMod m) :=
      Finset.univ.filter (fun w : Fin n → ZMod m ↦
        Ducci.len n m w = k ∧ (Ducci.step n (ZMod m))^[k] w = v)
    let curr : Finset (Fin n → ZMod m) :=
      Finset.univ.filter (fun u : Fin n → ZMod m ↦
        Ducci.len n m u = k + 1 ∧ (Ducci.step n (ZMod m))^[k + 1] u = v)
    have hmem_curr_iff : ∀ u : Fin n → ZMod m, u ∈ curr ↔ Ducci.step n (ZMod m) u ∈ prev := by
      intro u
      simp only [curr, prev, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlen, hiter⟩
        have hu_not : u ∉ Ducci.cycleSet n m := by
          intro hmem
          have := (Ducci.len_eq_zero_iff u).mpr hmem
          omega
        refine ⟨?_, ?_⟩
        · rw [Ducci.len_step_of_notMem_cycleSet hu_not, hlen]
          omega
        · rwa [← Function.iterate_succ_apply]
      · rintro ⟨hlen, hiter⟩
        have hstep_not : Ducci.step n (ZMod m) u ∉ Ducci.cycleSet n m := by
          intro hmem
          have := (Ducci.len_eq_zero_iff _).mpr hmem
          omega
        have hu_not : u ∉ Ducci.cycleSet n m := fun hmem ↦
          hstep_not (Ducci.step_mem_cycleSet hmem)
        have hpos : 0 < Ducci.len n m u :=
          Nat.pos_of_ne_zero fun h ↦ hu_not ((Ducci.len_eq_zero_iff u).mp h)
        have hstep_len := Ducci.len_step_of_notMem_cycleSet hu_not
        refine ⟨by omega, ?_⟩
        rwa [Function.iterate_succ_apply]
    have hfiber := Finset.card_eq_sum_card_fiberwise (s := curr) (t := prev)
      (f := Ducci.step n (ZMod m)) (fun u hu ↦ by
        simp only [Finset.mem_coe] at hu ⊢
        exact (hmem_curr_iff u).mp hu)
    have hfib_card : ∀ w ∈ prev,
        (curr.filter (fun u : Fin n → ZMod m ↦ Ducci.step n (ZMod m) u = w)).card = 2 := by
      intro w hw
      have hw_len : Ducci.len n m w = k := (Finset.mem_filter.mp hw).2.1
      have hw_even : Even (∑ i : Fin n, w i) := by
        by_contra hnot
        have hodd : Odd (∑ i : Fin n, w i) := (not_even_zmod_iff_odd hm_even _).mp hnot
        have hlen_l := len_eq_of_odd_sum hn hm₁ hl hm w hodd
        omega
      have hw_pred : HasPredecessor w := (hasPredecessor_iff_even_sum hn hm_even w).mpr hw_even
      have hset : ((curr.filter (fun u : Fin n → ZMod m ↦ Ducci.step n (ZMod m) u = w) :
          Finset (Fin n → ZMod m)) : Set (Fin n → ZMod m)) = predecessors w := by
        ext u
        simp only [Finset.mem_coe, Finset.mem_filter, mem_predecessors_iff]
        constructor
        · exact fun h ↦ h.2
        · intro hstep
          exact ⟨(hmem_curr_iff u).mpr (hstep ▸ hw), hstep⟩
      rw [← Set.ncard_coe_finset, hset]
      exact ncard_predecessors_eq_two_of_odd_even hn hm_even hw_pred
    change curr.card = 2 ^ (k + 1 - 1)
    rw [hfiber, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, ih hkl']
    have hk_sub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hk_sub, pow_succ, mul_comm]

private theorem card_branch_eq_two_pow {n m l m₁ : ℕ} [NeZero m]
    (hn : Odd n) (hm₁ : Odd m₁) (hl : 1 ≤ l) (hm : m = 2 ^ l * m₁)
    {v : Fin n → ZMod m} (hv : v ∈ Ducci.cycleSet n m) :
    (Finset.univ.filter (fun u : Fin n → ZMod m ↦
      (Ducci.step n (ZMod m))^[Ducci.len n m u] u = v)).card = 2 ^ l := by
  classical
  have : NeZero n := NeZero.of_pos hn.pos
  have hmax : Ducci.maxLen n m = l := maxLen_eq_of_odd hn hm₁ hm
  let branch : Finset (Fin n → ZMod m) :=
    Finset.univ.filter (fun u : Fin n → ZMod m ↦ (Ducci.step n (ZMod m))^[Ducci.len n m u] u = v)
  have hfiber := Finset.card_eq_sum_card_fiberwise (s := branch) (t := Finset.range (l + 1))
    (f := Ducci.len n m) (fun u _ ↦ by
      simp only [Finset.mem_coe, Finset.mem_range]
      have hle : Ducci.len n m u ≤ l := hmax ▸ Ducci.len_le_maxLen u
      omega)
  change branch.card = 2 ^ l
  rw [hfiber, Finset.sum_range_succ']
  have hzero : (branch.filter (fun u ↦ Ducci.len n m u = 0)).card = 1 := by
    have hset : branch.filter (fun u ↦ Ducci.len n m u = 0) = {v} := by
      ext u
      simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hiter, hlen⟩
        simpa [hlen] using hiter
      · intro hu
        rw [hu]
        have h0 : Ducci.len n m v = 0 := (Ducci.len_eq_zero_iff v).mpr hv
        simp [h0]
    rw [hset, Finset.card_singleton]
  have hpos_sum :
      ∑ k ∈ Finset.range l, (branch.filter (fun u ↦ Ducci.len n m u = k + 1)).card =
        ∑ k ∈ Finset.range l, 2 ^ k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_range] at hk
    have hset : branch.filter (fun u ↦ Ducci.len n m u = k + 1) =
        Finset.univ.filter (fun u : Fin n → ZMod m ↦
          Ducci.len n m u = k + 1 ∧ (Ducci.step n (ZMod m))^[k + 1] u = v) := by
      ext u
      simp only [branch, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hiter, hlen⟩
        exact ⟨hlen, hlen ▸ hiter⟩
      · rintro ⟨hlen, hiter⟩
        exact ⟨hlen.symm ▸ hiter, hlen⟩
    rw [hset, card_level_eq hn hm₁ hl hm hv (k + 1) (Nat.succ_pos k) (by omega)]
    simp
  rw [hzero, hpos_sum]
  have hgeom : ∀ r : ℕ, (∑ k ∈ Finset.range r, 2 ^ k) + 1 = 2 ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ, mul_two]
  exact hgeom l

/-- For odd `n`, odd `m₁`, `l ≥ 1`, and `m = 2 ^ l * m₁`, every cycle element `v ∈ K((ZMod m)^n)`
admits an `l`-step preimage `u` whose coordinate sum is odd. -/
theorem exists_odd_sum_preimage_of_mem_cycleSet {n m l m₁ : ℕ} (hn : Odd n) (hm₁ : Odd m₁)
    (hl : 1 ≤ l) (hm : m = 2 ^ l * m₁)
    {v : Fin n → ZMod m} (hv : v ∈ Ducci.cycleSet n m) :
    ∃ u : Fin n → ZMod m, (Ducci.step n (ZMod m))^[l] u = v ∧ Odd (∑ i : Fin n, u i) := by
  classical
  have : NeZero n := NeZero.of_pos hn.pos
  have hm_pos : 0 < m := hm ▸ Nat.mul_pos (pow_pos (by decide) _) hm₁.pos
  have : NeZero m := NeZero.of_pos hm_pos
  have hm_even : Even m := even_iff_two_dvd.mpr
    (hm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m₁)
  have hcard := card_level_eq hn hm₁ hl hm hv l hl le_rfl
  have hpos : 0 < (Finset.univ.filter (fun u : Fin n → ZMod m ↦
      Ducci.len n m u = l ∧ (Ducci.step n (ZMod m))^[l] u = v)).card := by
    rw [hcard]
    exact pow_pos (by decide) _
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  refine ⟨u, hu.2, ?_⟩
  rw [← not_even_zmod_iff_odd hm_even]
  intro heven
  obtain ⟨w, hw⟩ := (hasPredecessor_iff u).mp ((hasPredecessor_iff_even_sum hn hm_even u).mpr heven)
  have hu_not : u ∉ Ducci.cycleSet n m := by
    intro hmem
    have := (Ducci.len_eq_zero_iff u).mpr hmem
    omega
  have hw_not : w ∉ Ducci.cycleSet n m := fun hmem ↦ hu_not (hw ▸ Ducci.step_mem_cycleSet hmem)
  have hlen_w := Ducci.len_step_of_notMem_cycleSet hw_not
  rw [hw, hu.1] at hlen_w
  have hle_w : Ducci.len n m w ≤ l := maxLen_eq_of_odd hn hm₁ hm ▸ Ducci.len_le_maxLen w
  omega

private theorem card_zmod_mod_eq {k m₁ : ℕ} [NeZero (k * m₁)] (hk : 0 < k) (r : ℕ) (hr : r < k) :
    (Finset.univ.filter (fun a : ZMod (k * m₁) ↦ a.val % k = r)).card = m₁ := by
  have hbij :
      (Finset.univ.filter (fun a : ZMod (k * m₁) ↦ a.val % k = r)).card =
        (Finset.range m₁).card := by
    refine Finset.card_bij (fun a _ ↦ a.val / k) ?_ ?_ ?_
    · intro a _
      simp only [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul a.val_lt
    · intro a₁ ha₁ a₂ ha₂ hdiv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      apply ZMod.val_injective (k * m₁)
      have h1 := (Nat.div_add_mod a₁.val k).symm
      have h2 := (Nat.div_add_mod a₂.val k).symm
      rw [h1, h2, hdiv, ha₁, ha₂]
    · intro j hj
      simp only [Finset.mem_range] at hj
      have hlt : j * k + r < k * m₁ := by
        have h1 : (j + 1) * k ≤ m₁ * k := Nat.mul_le_mul_right k hj
        have h2 : j * k + r < (j + 1) * k := by
          rw [add_mul, one_mul]
          omega
        calc j * k + r < (j + 1) * k := h2
          _ ≤ m₁ * k := h1
          _ = k * m₁ := mul_comm m₁ k
      refine ⟨((j * k + r : ℕ) : ZMod (k * m₁)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt hlt]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      · rw [ZMod.val_natCast_of_lt hlt, mul_comm j k, Nat.mul_add_div hk, Nat.div_eq_of_lt hr,
          add_zero]
  rw [hbij, Finset.card_range]

private theorem card_sumDvdSubgroup_eq {n l m₁ : ℕ} [NeZero (2 ^ l * m₁)] (hn : 0 < n) :
    (Finset.univ.filter (fun x : Fin n → ZMod (2 ^ l * m₁) ↦
      ∑ i : Fin n, (x i).val ≡ 0 [MOD 2 ^ l])).card = (2 ^ l * m₁) ^ (n - 1) * m₁ := by
  set k : ℕ := 2 ^ l
  set m : ℕ := k * m₁
  have hk_pos : 0 < k := pow_pos (by decide) l
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one]
  let G : Finset (Fin (r + 1) → ZMod m) :=
    Finset.univ.filter (fun x : Fin (r + 1) → ZMod m ↦ ∑ i : Fin (r + 1), (x i).val ≡ 0 [MOD k])
  let proj : (Fin (r + 1) → ZMod m) → (Fin r → ZMod m) := fun x i ↦ x i.castSucc
  have hfiber := Finset.card_eq_sum_card_fiberwise (s := G)
    (t := (Finset.univ : Finset (Fin r → ZMod m))) (f := proj)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
  have hfib_card : ∀ y ∈ (Finset.univ : Finset (Fin r → ZMod m)),
      (G.filter (fun x ↦ proj x = y)).card = m₁ := by
    intro y _
    set S : ℕ := ∑ i : Fin r, (y i).val
    set rem : ℕ := (k - S % k) % k
    have hrem_lt : rem < k := Nat.mod_lt _ hk_pos
    have hbij : (G.filter (fun x ↦ proj x = y)).card =
        (Finset.univ.filter (fun a : ZMod m ↦ a.val % k = rem)).card := by
      refine Finset.card_bij (fun x _ ↦ x (Fin.last r)) ?_ ?_ ?_
      · intro x hx
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        obtain ⟨hmod, hproj⟩ := hx
        rw [Fin.sum_univ_castSucc] at hmod
        have hsum_y : ∑ i : Fin r, (x i.castSucc).val = S := by
          dsimp only [S]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← congrFun hproj i]
        rw [hsum_y] at hmod
        have h0 : (S + (x (Fin.last r)).val) % k = 0 := by simpa [Nat.ModEq] using hmod
        have hlt_a : (x (Fin.last r)).val % k < k := Nat.mod_lt _ hk_pos
        have hlt_S : S % k < k := Nat.mod_lt _ hk_pos
        have hsum_mod : (S % k + (x (Fin.last r)).val % k) % k = 0 := by
          rw [← Nat.add_mod, h0]
        dsimp only [rem]
        by_cases hS0 : S % k = 0
        · rw [hS0, Nat.sub_zero, Nat.mod_self]
          rw [hS0, zero_add, Nat.mod_eq_of_lt hlt_a] at hsum_mod
          exact hsum_mod
        · have hsub_lt : k - S % k < k := by omega
          rw [Nat.mod_eq_of_lt hsub_lt]
          have hsum_eq : S % k + (x (Fin.last r)).val % k = k := by
            have hle2 : S % k + (x (Fin.last r)).val % k < 2 * k := by omega
            have hpos2 : 0 < S % k + (x (Fin.last r)).val % k := by omega
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum_mod
            have hq1 : q = 1 := by
              by_contra hne1
              rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
              · have : q = 0 := by omega
                rw [this, mul_zero] at hq
                omega
              · have : 2 * k ≤ k * q := by nlinarith
                omega
            rw [hq, hq1, mul_one]
          omega
      · intro x₁ hx₁ x₂ hx₂ hlast
        simp only [Finset.mem_filter] at hx₁ hx₂
        ext i
        refine Fin.lastCases ?_ ?_ i
        · exact hlast
        · intro j
          have h1 : x₁ j.castSucc = y j := congrFun hx₁.2 j
          have h2 : x₂ j.castSucc = y j := congrFun hx₂.2 j
          exact h1.trans h2.symm
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        let x : Fin (r + 1) → ZMod m := Fin.snoc y a
        refine ⟨x, ?_, ?_⟩
        · simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · rw [Fin.sum_univ_castSucc]
            have h1 : ∑ i : Fin r, (x i.castSucc).val = S := by
              dsimp only [S, x]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Fin.snoc_castSucc]
            have h2 : x (Fin.last r) = a := by simp [x]
            rw [h1, h2]
            change (S + a.val) % k = 0 % k
            rw [Nat.zero_mod, Nat.add_mod, ha]
            dsimp only [rem]
            by_cases hS0 : S % k = 0
            · rw [hS0, Nat.sub_zero, Nat.mod_self, add_zero, Nat.zero_mod]
            · have hlt_S : S % k < k := Nat.mod_lt _ hk_pos
              have hsub_lt : k - S % k < k := by omega
              rw [Nat.mod_eq_of_lt hsub_lt, Nat.add_sub_of_le (le_of_lt hlt_S), Nat.mod_self]
          · ext i
            simp [proj, x]
        · simp [x]
    rw [hbij]
    exact card_zmod_mod_eq hk_pos rem hrem_lt
  change G.card = m ^ r * m₁
  rw [hfiber, Finset.sum_congr rfl hfib_card, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card, smul_eq_mul]

/-- For odd `n`, odd `m₁`, `l ≥ 1`, and `m = 2 ^ l * m₁`, the Ducci cycle subgroup
`Ducci.cycleSubgroup n m` equals `sumDvdSubgroup n m (2 ^ l)`, the subgroup of tuples whose
coordinate sum is divisible by `2 ^ l`. -/
theorem cycleSubgroup_eq_of_odd {n m l m₁ : ℕ} (hn : Odd n) (hm₁ : Odd m₁)
    (hl : 1 ≤ l) (hm : m = 2 ^ l * m₁) :
    Ducci.cycleSubgroup n m = sumDvdSubgroup n m (2 ^ l) := by
  classical
  subst hm
  set m : ℕ := 2 ^ l * m₁
  have : NeZero n := NeZero.of_pos hn.pos
  have hm_pos : 0 < m := Nat.mul_pos (pow_pos (by decide) _) hm₁.pos
  have : NeZero m := NeZero.of_pos hm_pos
  let K : Finset (Fin n → ZMod m) :=
    Finset.univ.filter (fun v : Fin n → ZMod m ↦ v ∈ Ducci.cycleSet n m)
  let G : Finset (Fin n → ZMod m) :=
    Finset.univ.filter (fun x : Fin n → ZMod m ↦ ∑ i : Fin n, (x i).val ≡ 0 [MOD 2 ^ l])
  have hsub : K ⊆ G := by
    intro v hv
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← mem_sumDvdSubgroup_iff_modEq (hm := rfl)]
    obtain ⟨u, hu_step, _⟩ := exists_odd_sum_preimage_of_mem_cycleSet hn hm₁ hl rfl hv
    rw [mem_sumDvdSubgroup_iff, ← hu_step, Ducci.sum_iterate_step]
    refine ⟨∑ i : Fin n, u i, ?_⟩
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcount_K : 2 ^ l * K.card = m ^ n := by
    have htot : (Finset.univ : Finset (Fin n → ZMod m)).card = m ^ n := by
      simp [Fintype.card_pi, ZMod.card]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n → ZMod m)))
      (f := fun u : Fin n → ZMod m ↦ (Ducci.step n (ZMod m))^[Ducci.len n m u] u) (t := K)
      (fun u _ ↦ by
        simp only [Finset.mem_coe, K, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Ducci.iterate_len_mem_cycleSet u)
    have hfib : ∀ v ∈ K,
        (Finset.univ.filter (fun u : Fin n → ZMod m ↦
          (Ducci.step n (ZMod m))^[Ducci.len n m u] u = v)).card = 2 ^ l := by
      intro v hv
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact card_branch_eq_two_pow hn hm₁ hl rfl hv
    rw [htot, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
    exact hsum.symm
  have hcount_G : 2 ^ l * G.card = m ^ n := by
    have hG : G.card = m ^ (n - 1) * m₁ := card_sumDvdSubgroup_eq hn.pos
    have hn1 : n = (n - 1) + 1 := by
      have := hn.pos
      omega
    calc 2 ^ l * G.card
        = 2 ^ l * (m ^ (n - 1) * m₁) := by rw [hG]
      _ = m ^ (n - 1) * (2 ^ l * m₁) := by ring
      _ = m ^ ((n - 1) + 1) := by rw [pow_succ]
      _ = m ^ n := by rw [← hn1]
  have hcard_eq : G.card ≤ K.card := by
    have hmul : 2 ^ l * G.card = 2 ^ l * K.card := hcount_G.trans hcount_K.symm
    exact le_of_eq (Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) l) hmul)
  have heq : K = G := Finset.eq_of_subset_of_card_le hsub hcard_eq
  ext x
  rw [Ducci.mem_cycleSubgroup_iff, mem_sumDvdSubgroup_iff_modEq (hm := rfl)]
  have hmem := Finset.ext_iff.mp heq x
  simpa [K, G] using hmem

/-- Set-level form of `cycleSubgroup_eq_of_odd`: for odd `n`, odd `m₁`, `l ≥ 1`, and
`m = 2 ^ l * m₁`, `Ducci.cycleSet n m = {x : Fin n → ZMod m | ∑ i, (x i).val ≡ 0 [MOD 2 ^ l]}`.
-/
theorem cycleSet_eq_of_odd {n m l m₁ : ℕ} (hn : Odd n) (hm₁ : Odd m₁)
    (hl : 1 ≤ l) (hm : m = 2 ^ l * m₁) :
    Ducci.cycleSet n m = {x : Fin n → ZMod m | ∑ i : Fin n, (x i).val ≡ 0 [MOD 2 ^ l]} := by
  have hm_pos : 0 < m := hm ▸ Nat.mul_pos (pow_pos (by decide) _) hm₁.pos
  have : NeZero m := NeZero.of_pos hm_pos
  have hsub := cycleSubgroup_eq_of_odd hn hm₁ hl hm
  ext x
  have hmem := SetLike.ext_iff.mp hsub x
  rw [Ducci.mem_cycleSubgroup_iff, mem_sumDvdSubgroup_iff_modEq hm] at hmem
  exact hmem

end Papers.arxiv_2403_05319
