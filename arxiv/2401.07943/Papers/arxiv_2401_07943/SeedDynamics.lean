module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Hennessey,
   "Tree and Tripod Nim", arXiv:2401.07943 (v1),
   https://arxiv.org/abs/2401.07943v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2401_07943/README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Post-Band Seed Dynamical Systems

This module formalizes the finite post-band seed dynamical systems $D(1, n)$ and $D(k, n)$
associated with Sprague-Grundy completion arrays of tree and tripod Nim.

In $D(1, n)$, states (`SeedOne n`) are binary strings of length $2n + 2$, split into an $n$-bit
*incubator* on the left and $n + 2$ post-incubator bits on the right. Each step inspects the
*harvested* bit at index $0$: if it is `false` and a `false` bit exists outside the incubator,
the leftmost such bit becomes `true`, and all bits then shift left by $1$ with `false` appended
on the right. Every trajectory reaches zero *energy* (a *simple* seed) in finitely many steps,
and for $n > 0$ simple seeds negate their incubator in $n$ steps and repeat in $2n$ steps, so
every periodic orbit has minimal period dividing $2n$.

In $D(k, n)$, states (`Seed k n`) are $k \times (2n + k)$ binary arrays from bottom row $0$ to
top row $k - 1$. Rows harvesting `false` at column $0$ greedily place `true` entries from bottom
to top into distinct columns $c \ge n$ before all columns shift left by $1$. We formalize column
*derived sequences*, *stable* seeds in $D(2k, n)$, the consecutive-stability placement theorem,
Hamming-weight parity invariants, an odd-weight periodic orbit of period $240$ in $D(8, 4)$, and
the period divisibility structure of $D(3, n)$.

## Main declarations

* `SeedOne`, `SeedOne.incubator`, `SeedOne.harvest`, `SeedOne.energy`, `SeedOne.IsSimple`: states
  and invariants of $D(1, n)$.
* `SeedOne.step`, `SeedOne.stepAfterShift`: pre-shift and shift-first transition rules on $D(1, n)$.
* `SeedOne.energy_step_le`, `SeedOne.exists_iterate_energy_eq_zero`: energy monotonicity and
  finite-time vanishing in $D(1, n)$.
* `SeedOne.IsSimple.isSimple_iterate`, `SeedOne.IsSimple.incubator_iterate_self`,
  `SeedOne.IsSimple.iterate_two_mul`: simple-seed dynamics in $D(1, n)$.
* `SeedOne.exists_eventual_period_dvd_two_mul`, `SeedOne.minimalPeriod_step_dvd_two_mul`: eventual
  periodicity and minimal-period divisibility into $2n$ for $D(1, n)$.
* `Seed`, `Seed.placedCol?`, `Seed.preShift`, `Seed.step`, `Seed.stepAfterShift`: states and
  transitions of $D(k, n)$.
* `Seed.derivedSeq`, `Seed.IsStable`, `Seed.placedCol?_range_of_isStable_step`: derived sequences,
  stability, and consecutive-stability placement in $D(2k, n)$.
* `Seed.rowWeight`, `Seed.totalWeight`, `Seed.HasEvenWeight`, `Seed.HasEqualRowParity`,
  `Seed.totalWeight_of_isStable`: weight parity invariants and stable weight.
* `oddPeriodicSeed`, `exists_periodic_not_isStable_seed_eight_four`: odd-weight periodic orbit of
  period $240$ in $D(8, 4)$.
* `counterexample_dThree_four_period`, `PostBandThreePeriodConjecture`: period-$40$ limit cycle in
  $D(3, 4)$ and the $2n(n + 1)$ period divisibility conjecture for $D(3, n)$.

## Source correspondence

Formalizes Section 9 (lines 1021–1415) of Aidan Hennessey, *Tree and Tripod Nim*,
`arXiv:2401.07943v1`: Definitions 9.1–9.6, Propositions 9.1–9.3, Theorem 7, Conjecture 2, and
Remarks 9.1–9.2.

## Formalization Notes

1. **Shift-versus-placement order (lines 1218–1220, 1289–1294, Fig. 14, line 1400).** Placing at
   indices $\ge n$ *after* shifting left gives `(0 : SeedOne 1)` minimal period $4 \nmid 2$
   (`SeedOne.minimalPeriod_stepAfterShift_zero_one`) and breaks stability in $D(2k, n)$ for
   $k, n > 0$ (`Seed.not_isStable_stepAfterShift_of_isStable`); `SeedOne.step` and `Seed.step`
   place at indices $\ge n$ *before* shifting left (matching lines 1258, 1273, and the
   array-barrier stability correspondence in lines 1398–1402).
2. **Non-stable periodic orbits in $D(8, 4n)$ (lines 1388–1390).** Stable seeds in $D(8, 4n)$
   have even weight $16n + 6$, whereas `oddPeriodicSeed : Seed 8 4` has weight $21$ and period
   $240$ (`exists_periodic_not_isStable_seed_eight_four`).
3. **Parameter convention in Conjecture 2 (lines 1406–1414).** In $D(3, 4)$, `(0 : Seed 3 4)`
   reaches minimal period $40 \nmid 2(4 \cdot 4)(4 \cdot 4 + 1) = 544$
   (`counterexample_dThree_four_period`); replacing $4n$ by the radius $n$ yields $2n(n + 1)$
   (`PostBandThreePeriodConjecture`).
-/

@[expose] public section

namespace Papers.arxiv_2401_07943

private lemma finRange_find?_succ {m : ℕ} (p : Fin (m + 1) → Bool) (hp0 : p 0 = false) :
    (List.finRange (m + 1)).find? p = ((List.finRange m).find? fun i ↦ p i.succ).map Fin.succ := by
  rw [List.finRange_succ, List.find?_cons, hp0, List.find?_map]; rfl

private lemma finRange_find?_eq_some_iff {m : ℕ} {p : Fin m → Bool} {c : Fin m} :
    (List.finRange m).find? p = some c ↔ p c = true ∧ ∀ d < c, p d = false := by
  induction m with
  | zero => exact c.elim0
  | succ m ih =>
    cases hp0 : p 0
    · rw [finRange_find?_succ p hp0]
      cases c using Fin.cases with
      | zero => simp [hp0]
      | succ c' =>
        simp only [Option.map_eq_some_iff, Fin.succ_inj, exists_eq_right, ih]
        refine ⟨fun ⟨hpc, hmin⟩ ↦ ⟨hpc, fun d hd ↦ ?_⟩,
          fun ⟨hpc, hmin⟩ ↦ ⟨hpc, fun d hd ↦ hmin d.succ (Fin.succ_lt_succ_iff.mpr hd)⟩⟩
        cases d using Fin.cases with
        | zero => exact hp0
        | succ d' => exact hmin d' (Fin.succ_lt_succ_iff.mp hd)
    · rw [List.finRange_succ, List.find?_cons, hp0]
      refine ⟨fun h ↦ ?_, fun ⟨_, hmin⟩ ↦ ?_⟩
      · cases Option.some.inj h; exact ⟨hp0, fun d hd ↦ (Nat.not_lt_zero d.1 hd).elim⟩
      · obtain rfl | hpos := eq_or_lt_of_le (Fin.zero_le c)
        · rfl
        · exact absurd hp0 (by rw [hmin 0 hpos]; decide)

private lemma finRange_find?_eq_none_iff {m : ℕ} {p : Fin m → Bool} :
    (List.finRange m).find? p = none ↔ ∀ c, p c = false := by simp [List.find?_eq_none]

private lemma card_filter_shiftLeft_of_zero_false {m : ℕ} (hm : 0 < m) (f : Fin m → Bool)
    (h0 : f ⟨0, hm⟩ = false) :
    (Finset.univ.filter fun i : Fin m ↦
      (if hi : i.1 + 1 < m then f ⟨i.1 + 1, hi⟩ else false) = true).card =
      (Finset.univ.filter fun i : Fin m ↦ f i = true).card := by
  classical
  let g : Fin m → Fin m := fun i ↦ if hi : i.1 + 1 < m then ⟨i.1 + 1, hi⟩ else ⟨0, hm⟩
  refine Finset.card_bij (fun i _ ↦ g i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    split_ifs at hi with hlt; simp [g, hlt, hi]
  · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    split_ifs at hi₁ with hlt₁; split_ifs at hi₂ with hlt₂
    simp only [g, hlt₁, hlt₂, ↓reduceDIte, Fin.mk.injEq] at heq; ext; omega
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases hj0 : j.1 = 0
    · rw [show j = ⟨0, hm⟩ by ext; exact hj0, h0] at hj; exact absurd hj Bool.false_ne_true
    · refine ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          show j.1 - 1 + 1 < m by omega, ↓reduceDIte]
        convert hj using 2; ext; dsimp; omega
      · simp only [g, show j.1 - 1 + 1 < m by omega, ↓reduceDIte]; ext; dsimp; omega

/-! ### Single-row post-band dynamical system `D(1, n)` -/

/-- A state (seed) of the single-row post-band dynamical system $D(1, n)$: a binary string of
length $2n + 2$, where indices $0, \dots, n - 1$ form the incubator. -/
@[ext]
structure SeedOne (n : ℕ) where
  /-- The bit at $0$-based position `i` of the seed. -/
  bit : Fin (2 * n + 2) → Bool

namespace SeedOne

section Basic

variable {n : ℕ}

/-- Canonical equivalence between `SeedOne n` and `Fin (2 * n + 2) → Bool`. -/
def equivFun : SeedOne n ≃ (Fin (2 * n + 2) → Bool) :=
  ⟨SeedOne.bit, SeedOne.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivFun_apply (s : SeedOne n) : equivFun s = s.bit := rfl
@[simp, grind =] theorem equivFun_symm_apply (f : Fin (2 * n + 2) → Bool) :
    equivFun.symm f = ⟨f⟩ := rfl

/-- Kernel-reducible decidable equality on `SeedOne n`. -/
instance instDecidableEq : DecidableEq (SeedOne n) := fun a b ↦
  decidable_of_iff (((List.finRange (2 * n + 2)).all fun i ↦ a.bit i == b.bit i) = true) <| by
    simp [SeedOne.ext_iff, funext_iff]

/-- Finite-type instance on `SeedOne n` induced by `SeedOne.equivFun`. -/
instance instFintype : Fintype (SeedOne n) := Fintype.ofEquiv _ equivFun.symm

/-- The all-`false` seed in `SeedOne n`. -/
instance instZero : Zero (SeedOne n) := ⟨⟨fun _ ↦ false⟩⟩

@[simp, grind =] theorem zero_bit (i : Fin (2 * n + 2)) : (0 : SeedOne n).bit i = false := rfl

/-- The incubator of `s : SeedOne n`, consisting of its leftmost `n` bits. -/
def incubator (s : SeedOne n) : Fin n → Bool := fun i ↦ s.bit ⟨i.1, by omega⟩
theorem incubator_def (s : SeedOne n) : s.incubator = fun i ↦ s.bit ⟨i.1, by omega⟩ := rfl
@[simp, grind =] theorem incubator_apply (s : SeedOne n) (i : Fin n) :
    s.incubator i = s.bit ⟨i.1, by omega⟩ := rfl

/-- The harvested bit of `s : SeedOne n`, namely its leftmost bit at index `0`. -/
def harvest (s : SeedOne n) : Bool := s.bit ⟨0, by omega⟩
theorem harvest_def (s : SeedOne n) : s.harvest = s.bit ⟨0, by omega⟩ := rfl
@[simp] theorem zero_harvest : (0 : SeedOne n).harvest = false := rfl

/-- The energy of `s : SeedOne n`: the greatest $1$-based index $1 \le j \le n + 2$ outside the
incubator with `s.bit ⟨n + j - 1, _⟩ = true`, or `0` if none exists. -/
def energy (s : SeedOne n) : ℕ :=
  (Finset.univ.filter fun i : Fin (n + 2) ↦ s.bit ⟨n + i.1, by omega⟩ = true).sup fun i ↦ i.1 + 1

theorem energy_def (s : SeedOne n) :
    s.energy = (Finset.univ.filter fun i : Fin (n + 2) ↦ s.bit ⟨n + i.1, by omega⟩ = true).sup
      fun i ↦ i.1 + 1 := rfl

/-- The energy of any `s : SeedOne n` is at most `n + 2`. -/
theorem energy_le (s : SeedOne n) : s.energy ≤ n + 2 := Finset.sup_le fun _ _ ↦ by omega

/-- Any `true` bit at $1$-based post-incubator index `j` bounds `s.energy` from below by `j`. -/
theorem le_energy_of_bit_eq_true {s : SeedOne n} {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n + 2)
    (hbit : s.bit ⟨n + j - 1, by omega⟩ = true) : j ≤ s.energy := by
  have hmem : (⟨j - 1, by omega⟩ : Fin (n + 2)) ∈
      Finset.univ.filter fun i : Fin (n + 2) ↦ s.bit ⟨n + i.1, by omega⟩ = true := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    convert hbit using 2; ext; dsimp; omega
  have hle := Finset.le_sup (f := fun i : Fin (n + 2) ↦ i.1 + 1) hmem
  rw [← energy_def] at hle; dsimp at hle; omega

/-- Every bit strictly beyond the energy index (`n + s.energy ≤ k.1`) is `false`. -/
theorem bit_eq_false_of_energy_lt {s : SeedOne n} {k : Fin (2 * n + 2)}
    (hk : n + s.energy ≤ k.1) : s.bit k = false := by
  by_contra htrue; have hb := Bool.eq_true_of_not_eq_false htrue
  have hbit : s.bit ⟨n + (k.1 - n + 1) - 1, by have := k.2; omega⟩ = true := by
    rw [show (⟨n + (k.1 - n + 1) - 1, by have := k.2; omega⟩ : Fin (2 * n + 2)) = k by
      ext; dsimp; omega]
    exact hb
  have := le_energy_of_bit_eq_true (j := k.1 - n + 1) (by omega) (by have := k.2; omega) hbit
  omega

/-- When `0 < s.energy`, the bit at the energy index `n + s.energy - 1` is `true`. -/
theorem bit_energy_eq_true {s : SeedOne n} (hg : 0 < s.energy) :
    s.bit ⟨n + s.energy - 1, by have := s.energy_le; omega⟩ = true := by
  have hne : (Finset.univ.filter fun i : Fin (n + 2) ↦
      s.bit ⟨n + i.1, by omega⟩ = true).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [energy_def, hemp, Finset.sup_empty] at hg; exact lt_irrefl 0 hg
  obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup _ hne fun i : Fin (n + 2) ↦ i.1 + 1
  rw [← energy_def] at hsup; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  convert hi using 2; ext; dsimp; omega

@[simp] theorem zero_energy : (0 : SeedOne n).energy = 0 := by simp [energy_def]

/-- A seed `s : SeedOne n` is *simple* if `s.energy = 0`. -/
def IsSimple (s : SeedOne n) : Prop := s.energy = 0

theorem isSimple_def (s : SeedOne n) : s.IsSimple ↔ s.energy = 0 := Iff.rfl

/-- Decidability of `SeedOne.IsSimple`. -/
instance instDecidableIsSimple (s : SeedOne n) : Decidable s.IsSimple :=
  inferInstanceAs (Decidable (s.energy = 0))

/-- A seed is simple if and only if every bit at index `k ≥ n` is `false`. -/
@[simp, grind =] theorem isSimple_iff_forall_false (s : SeedOne n) :
    s.IsSimple ↔ ∀ k : Fin (2 * n + 2), n ≤ k.1 → s.bit k = false := by
  rw [isSimple_def]; refine ⟨fun _ k hk ↦ bit_eq_false_of_energy_lt (by omega), fun h ↦ ?_⟩
  by_contra hne; have hb := bit_energy_eq_true (Nat.pos_of_ne_zero hne)
  have hf := h ⟨n + s.energy - 1, by have := s.energy_le; omega⟩ (by dsimp; omega)
  exact Bool.false_ne_true (hf.symm.trans hb)

/-- The all-zero seed in `D(1, n)` is simple. -/
theorem isSimple_zero : (0 : SeedOne n).IsSimple := by simp

/-- Pre-shift update of `s : SeedOne n`: if `s.harvest = false` and some bit at `k ≥ n` is
`false`, set the smallest such `k` to `true`; otherwise leave `s` unchanged. -/
def preShift (s : SeedOne n) : SeedOne n :=
  if s.harvest then s
  else match (List.finRange (2 * n + 2)).find? fun k ↦ decide (n ≤ k.1) && !(s.bit k) with
    | some k => ⟨fun i ↦ if i = k then true else s.bit i⟩
    | none => s

/-- Left-shift of `s : SeedOne n` by `1`, filling index `2 * n + 1` with `false`. -/
def shiftLeft (s : SeedOne n) : SeedOne n :=
  ⟨fun i ↦ if hi : i.1 + 1 < 2 * n + 2 then s.bit ⟨i.1 + 1, hi⟩ else false⟩
@[simp, grind =] theorem shiftLeft_bit (s : SeedOne n) (i : Fin (2 * n + 2)) :
    s.shiftLeft.bit i = if hi : i.1 + 1 < 2 * n + 2 then s.bit ⟨i.1 + 1, hi⟩ else false := rfl

/-- One step of $D(1, n)$: place at the leftmost `false` index `k ≥ n` when `s.harvest = false`,
then shift all bits left by `1` filling `2 * n + 1` with `false`. -/
def step (s : SeedOne n) : SeedOne n := s.preShift.shiftLeft
theorem step_def (s : SeedOne n) : s.step = s.preShift.shiftLeft := rfl

/-- Literal shift-first variant on `SeedOne n`: shift left by `1` first filling `2 * n + 1` with
`false`, then if `s.harvest = false` set the leftmost `false` at `k ≥ n` to `true`. -/
def stepAfterShift (s : SeedOne n) : SeedOne n :=
  let shifted := s.shiftLeft
  if s.harvest then shifted
  else match (List.finRange (2 * n + 2)).find? fun k ↦ decide (n ≤ k.1) && !(shifted.bit k) with
    | some k => ⟨fun i ↦ if i = k then true else shifted.bit i⟩
    | none => shifted

end Basic

/-- Under the shift-first rule `SeedOne.stepAfterShift` at `n = 1`, the zero seed has minimal
period `4`, which does not divide `2 * 1`. -/
theorem minimalPeriod_stepAfterShift_zero_one :
    Function.minimalPeriod (stepAfterShift (n := 1)) 0 = 4 ∧
      ¬(Function.minimalPeriod (stepAfterShift (n := 1)) 0 ∣ 2 * 1) := by
  have hnot2 : ¬Function.IsPeriodicPt (stepAfterShift (n := 1)) (2 ^ 1) 0 := by decide
  have hper4 : Function.IsPeriodicPt (stepAfterShift (n := 1)) (2 ^ (1 + 1)) 0 := by decide
  have h4 := Function.minimalPeriod_eq_prime_pow (p := 2) (k := 1) hnot2 hper4
  exact ⟨h4, by rw [h4]; omega⟩

section EnergyAndPeriodicity
variable {n : ℕ}

private def weight (s : SeedOne n) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * n + 2) ↦ s.bit i = true).card

private lemma step_bit_true_imp {s : SeedOne n} {i : Fin (n + 2)}
    (hi : s.step.bit ⟨n + i.1, by omega⟩ = true) :
    ∃ h : i.1 < n + 1, s.preShift.bit ⟨n + i.1 + 1, by omega⟩ = true := by
  by_cases hlast : i.1 = n + 1
  · have hb : s.step.bit ⟨2 * n + 1, by omega⟩ = true := by convert hi using 2; ext; dsimp; omega
    simp [step_def] at hb
  · exact ⟨by omega, by simpa [step_def, show n + i.1 + 1 < 2 * n + 2 by omega] using hi⟩

private lemma energy_step_le_succ (s : SeedOne n) : s.step.energy ≤ n + 1 :=
  Finset.sup_le fun _ hi ↦ by have := (step_bit_true_imp (Finset.mem_filter.mp hi).2).1; omega

/-- Energy is non-increasing along every step of $D(1, n)$. -/
theorem energy_step_le (s : SeedOne n) : s.step.energy ≤ s.energy := by
  by_cases hgtop : s.energy = n + 2
  · have := energy_step_le_succ s; omega
  · have hlt : s.energy ≤ n + 1 := by have := s.energy_le; omega
    refine Finset.sup_le fun i hi ↦ ?_
    obtain ⟨hi_lt, hpre_true⟩ := step_bit_true_imp (Finset.mem_filter.mp hi).2; by_contra hgt
    have hgt_false : s.bit ⟨n + i.1 + 1, by omega⟩ = false :=
      bit_eq_false_of_energy_lt (by dsimp; omega)
    simp only [preShift] at hpre_true; split_ifs at hpre_true with hharv
    · exact Bool.false_ne_true (hgt_false.symm.trans hpre_true)
    · cases hfind : (List.finRange (2 * n + 2)).find?
          fun c ↦ decide (n ≤ c.1) && !(s.bit c) with
      | none => rw [hfind] at hpre_true; exact Bool.false_ne_true (hgt_false.symm.trans hpre_true)
      | some c =>
        rw [hfind] at hpre_true
        have hm_false : s.bit ⟨n + s.energy, by omega⟩ = false :=
          bit_eq_false_of_energy_lt (k := ⟨n + s.energy, by omega⟩) (by dsimp; omega)
        have hc_le : c.1 ≤ n + s.energy := by
          by_contra hc_gt
          have hlt_c : (⟨n + s.energy, by omega⟩ : Fin (2 * n + 2)) < c := by
            rw [Fin.lt_def]; dsimp; omega
          have hf := (finRange_find?_eq_some_iff.mp hfind).2 ⟨n + s.energy, by omega⟩ hlt_c
          simp [hm_false] at hf
        have hne : (⟨n + i.1 + 1, by omega⟩ : Fin (2 * n + 2)) ≠ c := by
          intro heq; have hval : n + i.1 + 1 = c.1 := congrArg Fin.val heq; omega
        simp [hne, hgt_false] at hpre_true

/-- Iterating `SeedOne.step` never increases energy. -/
theorem energy_iterate_step_le (s : SeedOne n) (t : ℕ) : (step^[t] s).energy ≤ s.energy := by
  induction t with
  | zero => simp
  | succ t ih => exact (Function.iterate_succ_apply' step t s ▸ energy_step_le _).trans ih

private lemma energy_step_lt_of_harvest_eq_true {s : SeedOne n} (hg : 0 < s.energy)
    (hharv : s.harvest = true) : s.step.energy < s.energy := by
  refine (Finset.sup_le (a := s.energy - 1) fun i hi ↦ ?_).trans_lt (by omega)
  obtain ⟨_, hpre_true⟩ := step_bit_true_imp (Finset.mem_filter.mp hi).2
  simp only [preShift, hharv, ↓reduceIte] at hpre_true; by_contra hge
  exact Bool.false_ne_true ((bit_eq_false_of_energy_lt (by dsimp; omega)).symm.trans hpre_true)

private lemma weight_step_eq_succ {s : SeedOne n} (hn : 0 < n) (hharv : s.harvest = false)
    (hex : ∃ k : Fin (2 * n + 2), n ≤ k.1 ∧ s.bit k = false) :
    weight s.step = weight s + 1 := by
  obtain ⟨k₀, hk₀n, hk₀f⟩ := hex
  have hnotnone :
      ((List.finRange (2 * n + 2)).find? fun c ↦ decide (n ≤ c.1) && !(s.bit c)) ≠ none := by
    intro hnone; have hall := finRange_find?_eq_none_iff.mp hnone k₀; simp [hk₀n, hk₀f] at hall
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hnotnone
  have hcspec := (finRange_find?_eq_some_iff.mp hc).1
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcspec
  have hpre : s.preShift = ⟨fun i ↦ if i = c then true else s.bit i⟩ := by
    simp only [preShift, hharv, Bool.false_eq_true, ↓reduceIte, hc]
  have hpre0 : s.preShift.bit ⟨0, by omega⟩ = false := by
    have hne : (⟨0, by omega⟩ : Fin (2 * n + 2)) ≠ c := by
      intro heq; have hval : 0 = c.1 := congrArg Fin.val heq; omega
    rw [hpre]; simp only [hne, ↓reduceIte]; exact hharv
  rw [step_def, weight, shiftLeft]; dsimp only
  rw [card_filter_shiftLeft_of_zero_false (by omega) s.preShift.bit hpre0]
  have hfilter :
      (Finset.univ.filter fun i : Fin (2 * n + 2) ↦ s.preShift.bit i = true) =
        insert c (Finset.univ.filter fun i : Fin (2 * n + 2) ↦ s.bit i = true) := by
    ext i; by_cases hic : i = c <;> simp [hpre, hic]
  rw [hfilter, Finset.card_insert_of_notMem (by simp [hcspec.2]), ← weight]

private def potential (s : SeedOne n) : ℕ :=
  s.energy * (2 * n + 3) + (2 * n + 2 - weight s)

private lemma potential_step_lt {s : SeedOne n} (hg : 0 < s.energy) :
    potential s.step < potential s := by
  have hw : weight s ≤ 2 * n + 2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hw' : weight s.step ≤ 2 * n + 2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain hlt | heq := lt_or_eq_of_le (energy_step_le s)
  · have hmul : s.step.energy * (2 * n + 3) + (2 * n + 3) ≤ s.energy * (2 * n + 3) := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right (2 * n + 3) hlt
    dsimp [potential]; omega
  · have hle_succ : s.energy ≤ n + 1 := by rw [← heq]; exact energy_step_le_succ s
    have hharv : s.harvest = false := by
      cases hh : s.harvest
      · rfl
      · exact absurd (energy_step_lt_of_harvest_eq_true hg hh) (by omega)
    have hn : 0 < n := by
      by_contra hn0; have hn_eq : n = 0 := by omega
      subst hn_eq
      have hb0 : s.bit ⟨0, by omega⟩ = true := by
        convert bit_energy_eq_true hg using 2; ext; dsimp; omega
      rw [harvest_def] at hharv; exact Bool.false_ne_true (hharv.symm.trans hb0)
    have hwstep := weight_step_eq_succ hn hharv ⟨⟨n + s.energy, by omega⟩, by dsimp; omega,
      bit_eq_false_of_energy_lt (k := ⟨n + s.energy, by omega⟩) (by dsimp; omega)⟩
    dsimp [potential]; rw [heq]; omega

/-- From every initial state `s : SeedOne n`, energy reaches `0` after finitely many steps. -/
theorem exists_iterate_energy_eq_zero (n : ℕ) (s : SeedOne n) :
    ∃ t : ℕ, (step^[t] s).energy = 0 := by
  suffices ∀ m : ℕ, ∀ s : SeedOne n, potential s ≤ m → ∃ t : ℕ, (step^[t] s).energy = 0 from
    this (potential s) s le_rfl
  intro m; induction m with
  | zero =>
    intro s hm; dsimp [potential] at hm
    have hmul : s.energy * (2 * n + 3) = 0 := by omega
    exact ⟨0, by simpa using hmul⟩
  | succ m ih =>
    intro s hm; by_cases hg : s.energy = 0
    · exact ⟨0, hg⟩
    · obtain ⟨t, ht⟩ := ih s.step (by have := potential_step_lt (Nat.pos_of_ne_zero hg); omega)
      exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht⟩

/-- `SeedOne.step` preserves simplicity (`energy = 0`). -/
theorem IsSimple.step {s : SeedOne n} (hs : s.IsSimple) : s.step.IsSimple := by
  rw [IsSimple] at hs ⊢; have := energy_step_le s; omega

/-- Any iterate of `SeedOne.step` preserves simplicity. -/
theorem IsSimple.isSimple_iterate {s : SeedOne n} (hs : s.IsSimple) (t : ℕ) :
    (SeedOne.step^[t] s).IsSimple := by
  induction t with
  | zero => exact hs
  | succ t ih => rw [Function.iterate_succ_apply']; exact ih.step

private lemma step_incubator_of_isSimple {s : SeedOne n} (hn : 0 < n) (hs : s.IsSimple)
    (i : Fin n) : s.step.incubator i =
      if hi : i.1 + 1 < n then s.incubator ⟨i.1 + 1, hi⟩ else !(s.incubator ⟨0, hn⟩) := by
  have hbn : s.bit ⟨n, by omega⟩ = false := (isSimple_iff_forall_false s).mp hs ⟨n, by omega⟩ le_rfl
  cases hharv : s.harvest
  · have hc : ((List.finRange (2 * n + 2)).find? fun c ↦ decide (n ≤ c.1) && !(s.bit c)) =
        some ⟨n, by omega⟩ := by
      rw [finRange_find?_eq_some_iff]
      exact ⟨by simp [hbn], fun d hd ↦ by simp [show ¬(n ≤ d.1) by change d.1 < n at hd; omega]⟩
    have hpre : s.preShift = ⟨fun j ↦ if j = ⟨n, by omega⟩ then true else s.bit j⟩ := by
      simp only [preShift, hharv, Bool.false_eq_true, ↓reduceIte, hc]
    simp only [incubator_apply, step_def, shiftLeft_bit, show i.1 + 1 < 2 * n + 2 by omega,
      ↓reduceDIte, hpre]
    split_ifs with heq hi hi'
    · exfalso; have := congrArg Fin.val heq; dsimp at this; omega
    · simpa [harvest_def] using hharv.symm
    · rfl
    · exact absurd (Fin.ext (by dsimp; omega)) heq
  · have hpre : s.preShift = s := by simp [preShift, hharv]
    simp only [incubator_apply, step_def, shiftLeft_bit, show i.1 + 1 < 2 * n + 2 by omega,
      ↓reduceDIte, hpre]
    split_ifs with hi
    · rfl
    · rw [show (⟨i.1 + 1, by omega⟩ : Fin (2 * n + 2)) = ⟨n, by omega⟩ by ext; dsimp; omega, hbn]
      simpa [harvest_def] using hharv.symm

private lemma incubator_iterate_of_le {s : SeedOne n} (hn : 0 < n) (hs : s.IsSimple)
    {m : ℕ} (hm : m ≤ n) (i : Fin n) : (SeedOne.step^[m] s).incubator i =
      if hi : i.1 + m < n then s.incubator ⟨i.1 + m, hi⟩
      else !(s.incubator ⟨i.1 + m - n, by omega⟩) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', step_incubator_of_isSimple hn (hs.isSimple_iterate m)]
    split_ifs with h1 h2 h3
    · have key := ih (by omega) ⟨i.1 + 1, h1⟩
      simp only [show i.1 + 1 + m < n by omega, ↓reduceDIte] at key
      exact key.trans (by congr 2; omega)
    · have key := ih (by omega) ⟨i.1 + 1, h1⟩
      simp only [show ¬(i.1 + 1 + m < n) by omega, ↓reduceDIte] at key
      exact key.trans (by congr 3; omega)
    · omega
    · have key := ih (by omega) ⟨0, hn⟩
      simp only [Nat.zero_add, show m < n by omega, ↓reduceDIte] at key
      rw [key]; congr 2; ext; dsimp; omega

/-- For `0 < n` and simple `s : SeedOne n`, `n` steps bitwise negate the incubator. -/
theorem IsSimple.incubator_iterate_self {s : SeedOne n} (hn : 0 < n) (hs : s.IsSimple)
    (i : Fin n) : (SeedOne.step^[n] s).incubator i = !(s.incubator i) := by
  rw [incubator_iterate_of_le hn hs le_rfl i]
  simp only [show ¬(i.1 + n < n) by omega, ↓reduceDIte]; congr 2; ext; dsimp; omega

/-- For `0 < n`, every simple seed `s : SeedOne n` repeats after `2 * n` steps. -/
theorem IsSimple.iterate_two_mul {s : SeedOne n} (hn : 0 < n) (hs : s.IsSimple) :
    SeedOne.step^[2 * n] s = s := by
  have hsn := hs.isSimple_iterate n; have hs2n := hs.isSimple_iterate (2 * n); ext k
  by_cases hk : k.1 < n
  · have hinc : (SeedOne.step^[n + n] s).incubator ⟨k.1, hk⟩ = s.incubator ⟨k.1, hk⟩ := by
      rw [Function.iterate_add_apply, hsn.incubator_iterate_self hn,
        hs.incubator_iterate_self hn, Bool.not_not]
    rw [Nat.two_mul]; simpa [incubator_apply] using hinc
  · rw [(isSimple_iff_forall_false _).mp hs2n k (by omega),
      (isSimple_iff_forall_false _).mp hs k (by omega)]

/-- Every periodic point of `SeedOne.step` is simple. -/
theorem isSimple_of_mem_periodicPts {s : SeedOne n} (hs : s ∈ Function.periodicPts step) :
    s.IsSimple := by
  obtain ⟨p, hp_pos, hper⟩ := hs; obtain ⟨T, hT⟩ := exists_iterate_energy_eq_zero n s
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right T hp_pos)
  have henergy : (step^[T * p] s).energy ≤ (step^[T] s).energy := by
    rw [hd, Nat.add_comm, Function.iterate_add_apply]; exact energy_iterate_step_le (step^[T] s) d
  rw [hper.const_mul T, hT] at henergy; exact Nat.eq_zero_of_le_zero henergy

/-- Eventual periodicity of $D(1, n)$: for `0 < n` and `s : SeedOne n`, after some transient `T`,
the orbit is periodic with positive minimal period dividing `2 * n`. -/
theorem exists_eventual_period_dvd_two_mul (hn : 0 < n) (s : SeedOne n) :
    ∃ T : ℕ, 0 < Function.minimalPeriod step (step^[T] s) ∧
      Function.minimalPeriod step (step^[T] s) ∣ 2 * n ∧
      ∀ t ≥ T, step^[t + 2 * n] s = step^[t] s := by
  obtain ⟨T, hT⟩ := exists_iterate_energy_eq_zero n s
  have hsT : (step^[T] s).IsSimple := hT
  have hperT : Function.IsPeriodicPt step (2 * n) (step^[T] s) := hsT.iterate_two_mul hn
  refine ⟨T, hperT.minimalPeriod_pos (by omega), hperT.minimalPeriod_dvd, fun t ht ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hst : (step^[T + d] s).IsSimple := by
    rw [Nat.add_comm, Function.iterate_add_apply]; exact hsT.isSimple_iterate d
  rw [Nat.add_comm (T + d) (2 * n), Function.iterate_add_apply]; exact hst.iterate_two_mul hn

/-- For `0 < n`, every periodic point of `SeedOne.step` has minimal period dividing `2 * n`. -/
theorem minimalPeriod_step_dvd_two_mul (hn : 0 < n) {s : SeedOne n}
    (hs : s ∈ Function.periodicPts step) :
    Function.minimalPeriod step s ∣ 2 * n :=
  Function.IsPeriodicPt.minimalPeriod_dvd ((isSimple_of_mem_periodicPts hs).iterate_two_mul hn)

end EnergyAndPeriodicity

end SeedOne

/-! ### Generalized `k`-row post-band dynamical system `D(k, n)` -/

/-- A state (seed) of the generalized post-band dynamical system $D(k, n)$: a $k \times (2n + k)$
boolean array where row `0` is the bottom row (smallest tracked post-band value) and row `k - 1`
is the top row (largest tracked post-band value), with incubator columns `0, ..., n - 1`. -/
@[ext]
structure Seed (k n : ℕ) where
  /-- The boolean entry at row `i` (`0` = bottom row, `k - 1` = top row) and column `c`. -/
  entry : Fin k → Fin (2 * n + k) → Bool

namespace Seed

section Basic

variable {k n : ℕ}

/-- Canonical equivalence between `Seed k n` and `Fin k → Fin (2 * n + k) → Bool`. -/
def equivFun : Seed k n ≃ (Fin k → Fin (2 * n + k) → Bool) :=
  ⟨Seed.entry, Seed.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivFun_apply (s : Seed k n) : equivFun s = s.entry := rfl
@[simp, grind =] theorem equivFun_symm_apply (f : Fin k → Fin (2 * n + k) → Bool) :
    equivFun.symm f = ⟨f⟩ := rfl

/-- Kernel-reducible decidable equality on `Seed k n`. -/
instance instDecidableEq : DecidableEq (Seed k n) := fun a b ↦
  decidable_of_iff (((List.finRange k).all fun i ↦
    (List.finRange (2 * n + k)).all fun c ↦ a.entry i c == b.entry i c) = true) <| by
    simp [Seed.ext_iff, funext_iff]

/-- Finite-type instance on `Seed k n` induced by `Seed.equivFun`. -/
instance instFintype : Fintype (Seed k n) := Fintype.ofEquiv _ equivFun.symm

/-- The all-`false` seed in `Seed k n`. -/
instance instZero : Zero (Seed k n) := ⟨⟨fun _ _ ↦ false⟩⟩
@[simp, grind =] theorem zero_entry (i : Fin k) (c : Fin (2 * n + k)) :
    (0 : Seed k n).entry i c = false := rfl

/-- Column where row `i` (`0 ≤ i < k`, processed from bottom row `0` upward) places a new `true`
entry before shifting: `none` if `2 * n + k = 0` or `s.entry i ⟨0, _⟩ = true`, and otherwise the
minimum `c` with `n ≤ c.1`, `s.entry i c = false`, and `∀ j < i, s.placedCol? j ≠ some c`. -/
def placedCol? (s : Seed k n) (i : Fin k) : Option (Fin (2 * n + k)) :=
  if h0 : 0 < 2 * n + k then
    if s.entry i ⟨0, h0⟩ then none
    else (List.finRange (2 * n + k)).find? fun c ↦
      decide (n ≤ c.1) && !(s.entry i c) &&
        ((List.finRange i.1).all fun r ↦ s.placedCol? ⟨r.1, r.2.trans i.2⟩ != some c)
  else none
termination_by i.1

private lemma finRange_all_placedCol?_iff (s : Seed k n) (i : Fin k) (c : Fin (2 * n + k)) :
    ((List.finRange i.1).all fun r ↦ s.placedCol? ⟨r.1, r.2.trans i.2⟩ != some c) = true ↔
      ∀ j < i, s.placedCol? j ≠ some c := by
  simp only [List.all_eq_true, List.mem_finRange, bne_iff_ne, ne_eq, forall_true_left]
  exact ⟨fun h j hj ↦ h ⟨j.1, hj⟩, fun h r ↦ h ⟨r.1, r.2.trans i.2⟩ r.2⟩

/-- Recursive characterization of when `s.placedCol? i = some c`. -/
theorem placedCol?_eq_some_iff (s : Seed k n) (i : Fin k) (c : Fin (2 * n + k)) :
    s.placedCol? i = some c ↔
      s.entry i ⟨0, Nat.zero_lt_of_lt c.2⟩ = false ∧ n ≤ c.1 ∧ s.entry i c = false ∧
        (∀ j < i, s.placedCol? j ≠ some c) ∧
        ∀ d < c, n ≤ d.1 → s.entry i d = false → ∃ j < i, s.placedCol? j = some d := by
  rw [placedCol?]; simp only [Nat.zero_lt_of_lt c.2, ↓reduceDIte]
  cases hent0 : s.entry i ⟨0, Nat.zero_lt_of_lt c.2⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, finRange_find?_eq_some_iff, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', finRange_all_placedCol?_iff, true_and]
    refine ⟨fun ⟨⟨⟨hnc, hfc⟩, hall⟩, hmin⟩ ↦ ⟨hnc, hfc, hall, fun d hdc hnd hfd ↦ ?_⟩,
      fun ⟨hnc, hfc, hall, hmin⟩ ↦ ⟨⟨⟨hnc, hfc⟩, hall⟩, fun d hdc ↦ ?_⟩⟩
    · have hfalse := hmin d hdc; by_contra hno; push Not at hno
      have htrue : (decide (n ≤ d.1) && !s.entry i d &&
          ((List.finRange i.1).all fun r ↦
            s.placedCol? ⟨r.1, r.2.trans i.2⟩ != some d)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          finRange_all_placedCol?_iff]; exact ⟨⟨hnd, hfd⟩, hno⟩
      exact Bool.false_ne_true (hfalse.symm.trans htrue)
    · by_contra hnotfalse; have htrue := Bool.eq_true_of_not_eq_false hnotfalse
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        finRange_all_placedCol?_iff] at htrue
      obtain ⟨j, hji, hjc⟩ := hmin d hdc htrue.1.1 htrue.1.2; exact htrue.2 j hji hjc
  · simp

/-- Characterization of when `s.placedCol? i = none`. -/
theorem placedCol?_eq_none_iff (s : Seed k n) (i : Fin k) :
    s.placedCol? i = none ↔
      ∀ h0 : 0 < 2 * n + k, s.entry i ⟨0, h0⟩ = true ∨
        ∀ c : Fin (2 * n + k), n ≤ c.1 → s.entry i c = false →
          ∃ j < i, s.placedCol? j = some c := by
  rw [placedCol?]; split_ifs with h0 hent0
  · exact ⟨fun _ _ ↦ Or.inl hent0, fun _ ↦ rfl⟩
  · rw [finRange_find?_eq_none_iff]
    have hf0 : s.entry i ⟨0, h0⟩ = false := Bool.eq_false_iff.mpr hent0
    refine ⟨fun hall _ ↦ Or.inr fun c hnc hfc ↦ ?_, fun hall c ↦ ?_⟩
    · have hc := hall c; by_contra hno; push Not at hno
      have htrue : (decide (n ≤ c.1) && !s.entry i c &&
          ((List.finRange i.1).all fun r ↦
            s.placedCol? ⟨r.1, r.2.trans i.2⟩ != some c)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          finRange_all_placedCol?_iff]; exact ⟨⟨hnc, hfc⟩, hno⟩
      exact Bool.false_ne_true (hc.symm.trans htrue)
    · by_contra hnotfalse; have htrue := Bool.eq_true_of_not_eq_false hnotfalse
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        finRange_all_placedCol?_iff] at htrue
      obtain ⟨j, hji, hjc⟩ := (hall h0).resolve_left (by simp [hf0]) c htrue.1.1 htrue.1.2
      exact htrue.2 j hji hjc
  · exact ⟨fun _ h ↦ (h0 h).elim, fun _ ↦ rfl⟩

/-- Every placed column lies outside the incubator (`n ≤ c.1`). -/
theorem le_val_of_placedCol?_eq_some {s : Seed k n} {i : Fin k} {c : Fin (2 * n + k)}
    (h : s.placedCol? i = some c) : n ≤ c.1 := ((placedCol?_eq_some_iff s i c).mp h).2.1

/-- A placed column `c` for row `i` originally held `false` at `(i, c)`. -/
theorem entry_eq_false_of_placedCol?_eq_some {s : Seed k n} {i : Fin k} {c : Fin (2 * n + k)}
    (h : s.placedCol? i = some c) : s.entry i c = false :=
  ((placedCol?_eq_some_iff s i c).mp h).2.2.1

/-- Any row that places a column harvested `false` at column `0`. -/
theorem harvest_eq_false_of_placedCol?_eq_some {s : Seed k n} {i : Fin k} {c : Fin (2 * n + k)}
    (h : s.placedCol? i = some c) : s.entry i ⟨0, Nat.zero_lt_of_lt c.2⟩ = false :=
  ((placedCol?_eq_some_iff s i c).mp h).1

/-- Minimality of `s.placedCol? i`: every `false` column `d < c` with `n ≤ d.1` was already
claimed by a lower row `j < i`. -/
theorem exists_lt_placedCol?_eq_some_of_lt {s : Seed k n} {i : Fin k} {c d : Fin (2 * n + k)}
    (h : s.placedCol? i = some c) (hd : d < c) (hnd : n ≤ d.1) (hfd : s.entry i d = false) :
    ∃ j < i, s.placedCol? j = some d := ((placedCol?_eq_some_iff s i c).mp h).2.2.2.2 d hd hnd hfd

/-- Distinct rows never place into the same column in a single transition. -/
theorem eq_of_placedCol?_eq_some {s : Seed k n} {i j : Fin k} {c : Fin (2 * n + k)}
    (hi : s.placedCol? i = some c) (hj : s.placedCol? j = some c) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hi (((placedCol?_eq_some_iff s j c).mp hj).2.2.2.1 i hlt)
  · rfl
  · exact absurd hj (((placedCol?_eq_some_iff s i c).mp hi).2.2.2.1 j hgt)

/-- Pre-shift placement array of `s : Seed k n`, setting `(i, c)` to `true` whenever
`s.placedCol? i = some c`. -/
def preShift (s : Seed k n) : Seed k n :=
  ⟨fun i c ↦ if s.placedCol? i = some c then true else s.entry i c⟩

theorem preShift_def (s : Seed k n) :
    s.preShift = ⟨fun i c ↦ if s.placedCol? i = some c then true else s.entry i c⟩ := rfl

@[simp, grind =] theorem preShift_entry (s : Seed k n) (i : Fin k) (c : Fin (2 * n + k)) :
    s.preShift.entry i c = if s.placedCol? i = some c then true else s.entry i c := rfl

/-- Left-shift of `s : Seed k n` by one column, filling the rightmost column with `false`. -/
def shiftLeft (s : Seed k n) : Seed k n :=
  ⟨fun i c ↦ if hc : c.1 + 1 < 2 * n + k then s.entry i ⟨c.1 + 1, hc⟩ else false⟩

theorem shiftLeft_def (s : Seed k n) :
    s.shiftLeft =
      ⟨fun i c ↦ if hc : c.1 + 1 < 2 * n + k then s.entry i ⟨c.1 + 1, hc⟩ else false⟩ := rfl

@[simp, grind =] theorem shiftLeft_entry (s : Seed k n) (i : Fin k) (c : Fin (2 * n + k)) :
    s.shiftLeft.entry i c =
      if hc : c.1 + 1 < 2 * n + k then s.entry i ⟨c.1 + 1, hc⟩ else false := rfl

/-- One step of $D(k, n)$: set `(i, c)` to `true` when `s.placedCol? i = some c`, then shift left
by `1` filling the rightmost column with `false`. -/
def step (s : Seed k n) : Seed k n := s.preShift.shiftLeft

theorem step_def (s : Seed k n) : s.step = s.preShift.shiftLeft := rfl

/-- Column placed by row `i` after shifting first in the literal shift-first rule. -/
def placedColAfterShift? (s : Seed k n) (i : Fin k) : Option (Fin (2 * n + k)) :=
  if h0 : 0 < 2 * n + k then
    if s.entry i ⟨0, h0⟩ then none
    else (List.finRange (2 * n + k)).find? fun c ↦
      decide (n ≤ c.1) && !(s.shiftLeft.entry i c) &&
        ((List.finRange i.1).all fun r ↦ s.placedColAfterShift? ⟨r.1, r.2.trans i.2⟩ != some c)
  else none
termination_by i.1

/-- Literal shift-first variant on `Seed k n`: shift left by `1` first filling the rightmost
column with `false`, then place `true` at `c ≥ n` for rows that harvested `false` from `s`. -/
def stepAfterShift (s : Seed k n) : Seed k n :=
  ⟨fun i c ↦ if s.placedColAfterShift? i = some c then true else s.shiftLeft.entry i c⟩

private lemma stepAfterShift_entry_of_lt {s : Seed k n} (i : Fin k) {c : Fin (2 * n + k)}
    (hc : c.1 < n) : s.stepAfterShift.entry i c = s.shiftLeft.entry i c := by
  simp only [stepAfterShift]; suffices hne : s.placedColAfterShift? i ≠ some c by simp [hne]
  rw [placedColAfterShift?]; split_ifs with h0 hent0
  · simp
  · intro hsome; have hspec := (finRange_find?_eq_some_iff.mp hsome).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec; omega
  · simp

end Basic

/-! ### Single-pass linear list engine for fast kernel reduction -/

section FastLinear

private def appendFalse : List Bool → List Bool
  | [] => [false]
  | b :: tl => match b with | false => false :: appendFalse tl | true => true :: appendFalse tl

private lemma appendFalse_eq_append (l : List Bool) : appendFalse l = l ++ [false] := by
  induction l with | nil => rfl | cons b tl ih => cases b <;> simp [appendFalse, ih]

private def shiftRow : List Bool → List Bool | [] => [] | _ :: tl => appendFalse tl

private lemma shiftRow_length (l : List Bool) : (shiftRow l).length = l.length := by
  cases l with | nil => rfl | cons _ tl => simp [shiftRow, appendFalse_eq_append]

private lemma shiftRow_getElem (l : List Bool) {j : ℕ} (hj : j < l.length) :
    (shiftRow l)[j]'(by rw [shiftRow_length]; exact hj) =
      if hj1 : j + 1 < l.length then l[j + 1] else false := by
  cases l with
  | nil => exact (Nat.not_lt_zero _ hj).elim
  | cons b tl =>
    simp only [shiftRow, appendFalse_eq_append, List.length_cons] at hj ⊢
    by_cases hj1 : j + 1 < tl.length + 1
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt_succ hj1)]
      simp only [hj1, ↓reduceDIte, List.getElem_cons_succ]
    · have hjeq : j = tl.length := by omega
      subst hjeq; simp

private def placeRow : List Bool → ℕ → Bool → List Bool → List Bool × List Bool
  | [], _, _, used => ([], used)
  | b :: tl, m, placed, used =>
    match used with
    | [] => (b :: tl, [])
    | u :: utl =>
      match m with
      | m' + 1 => match placeRow tl m' placed utl with | (r1, r2) => (b :: r1, u :: r2)
      | 0 => match placed, b, u with
        | true, _, _ => match placeRow tl 0 true utl with | (r1, r2) => (b :: r1, u :: r2)
        | false, true, _ => match placeRow tl 0 false utl with | (r1, r2) => (true :: r1, u :: r2)
        | false, false, true =>
          match placeRow tl 0 false utl with | (r1, r2) => (false :: r1, true :: r2)
        | false, false, false =>
          match placeRow tl 0 true utl with | (r1, r2) => (true :: r1, true :: r2)

private lemma placeRow_true (row : List Bool) :
    ∀ (m : ℕ) (used : List Bool), placeRow row m true used = (row, used) := by
  induction row with
  | nil => simp [placeRow]
  | cons _ _ ih =>
    intro m used; cases used with | nil => rfl | cons _ _ => cases m <;> simp [placeRow, ih]

private lemma placeRow_false (row : List Bool) :
    ∀ (m : ℕ) (used : List Bool), row.length = used.length →
      placeRow row m false used =
        match (List.finRange row.length).find? fun d ↦
            decide (m ≤ d.1) && !(row.getD d.1 false) && !(used.getD d.1 false) with
        | some d => (row.set d.1 true, used.set d.1 true)
        | none => (row, used) := by
  induction row with
  | nil => intro _ used hlen; cases used with | nil => rfl | cons _ _ => nomatch hlen
  | cons b tl ih =>
    intro m used hlen; cases used with
    | nil => nomatch hlen
    | cons u utl =>
      have htl : tl.length = utl.length := Nat.succ.inj hlen
      cases m with
      | succ m' =>
        simp only [placeRow, ih m' utl htl, List.length_cons]
        rw [finRange_find?_succ _ (by simp)]
        simp only [Fin.val_succ, List.getD_cons_succ, Nat.succ_le_succ_iff]
        cases (List.finRange tl.length).find? _ <;> rfl
      | zero =>
        cases b with
        | true =>
          simp only [placeRow, ih 0 utl htl, List.length_cons]; rw [finRange_find?_succ _ (by simp)]
          simp only [Fin.val_succ, List.getD_cons_succ, Nat.zero_le]
          cases (List.finRange tl.length).find? _ <;> rfl
        | false =>
          cases u with
          | true =>
            simp only [placeRow, ih 0 utl htl, List.length_cons]
            rw [finRange_find?_succ _ (by simp)]
            simp only [Fin.val_succ, List.getD_cons_succ, Nat.zero_le]
            cases (List.finRange tl.length).find? _ <;> rfl
          | false => simp [placeRow, placeRow_true tl 0 utl, List.finRange_succ]

private lemma placeRow_false_fin {w : ℕ} (m : ℕ) (row used : List Bool)
    (hr : row.length = w) (hu : used.length = w) :
    placeRow row m false used =
      match (List.finRange w).find? fun d ↦
          decide (m ≤ d.1) && !(row.getD d.1 false) && !(used.getD d.1 false) with
      | some d => (row.set d.1 true, used.set d.1 true)
      | none => (row, used) := by
  rw [placeRow_false row m used (hr.trans hu.symm)]; subst hr
  cases (List.finRange row.length).find? _ <;> rfl

private def stepRowsLinear (n : ℕ) : List (List Bool) → List Bool → List (List Bool)
  | [], _ => []
  | row :: rest, used => match row with
    | [] => [] :: stepRowsLinear n rest used
    | true :: tl => appendFalse tl :: stepRowsLinear n rest used
    | false :: tl =>
      match placeRow (false :: tl) n false used with
      | (preRow, used') => shiftRow preRow :: stepRowsLinear n rest used'

private def stepLinear (n w : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  stepRowsLinear n rows (List.replicate w false)
private def rowToList {k n : ℕ} (s : Seed k n) (i : Fin k) : List Bool :=
  (List.finRange (2 * n + k)).map (s.entry i)
private def toLists {k n : ℕ} (s : Seed k n) : List (List Bool) :=
  (List.finRange k).map (rowToList s)

private lemma toLists_injective {k n : ℕ} : Function.Injective (toLists (k := k) (n := n)) := by
  intro s₁ s₂ h; ext i c
  simpa [toLists, rowToList, i.2, c.2] using
    congrArg (fun l : List (List Bool) ↦ (l.getD i.1 []).getD c.1 false) h

private lemma finRange_drop_eq_cons {k m : ℕ} (hm : m < k) :
    (List.finRange k).drop m = ⟨m, hm⟩ :: (List.finRange k).drop (m + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [hm])]; simp

private lemma shiftRow_rowToList_none {k n : ℕ} (s : Seed k n) (i : Fin k)
    (hnone : s.placedCol? i = none) : shiftRow (rowToList s i) = rowToList s.step i := by
  apply List.ext_getElem
  · simp [shiftRow_length, rowToList]
  · intro j _ hj₂
    have hj : j < 2 * n + k := by simpa [rowToList] using hj₂
    rw [shiftRow_getElem _ (by simpa [rowToList] using hj)]; simp [rowToList, step_def, hnone]

private lemma shiftRow_set_rowToList_some {k n : ℕ} (s : Seed k n) (i : Fin k)
    {c : Fin (2 * n + k)} (hsome : s.placedCol? i = some c) :
    shiftRow ((rowToList s i).set c.1 true) = rowToList s.step i := by
  apply List.ext_getElem
  · simp [shiftRow_length, rowToList]
  · intro j _ hj₂
    have hj : j < 2 * n + k := by simpa [rowToList] using hj₂
    rw [shiftRow_getElem _ (by simpa [rowToList] using hj)]
    split_ifs with hj1
    · have hj1' : j + 1 < 2 * n + k := by simpa [rowToList] using hj1
      simp only [rowToList, List.getElem_map, List.getElem_finRange, step_def, shiftLeft_entry,
        Fin.val_cast, hj1', ↓reduceDIte, preShift_entry, hsome, Option.some.injEq]
      rw [List.getElem_set]
      by_cases hcj : c.1 = j + 1
      · have hfin : c = ⟨j + 1, hj1'⟩ := Fin.ext hcj; simp [hfin]
      · simp [hcj, show c ≠ ⟨j + 1, hj1'⟩ from fun h ↦ hcj (congrArg Fin.val h)]
    · have hj1' : ¬(j + 1 < 2 * n + k) := by simpa [rowToList] using hj1
      simp [rowToList, step_def, hj1']

private lemma stepRowsLinear_drop_eq {k n : ℕ} (s : Seed k n) :
    ∀ (r : ℕ), r ≤ k → ∀ (used : List Bool), used.length = 2 * n + k →
      (∀ d : Fin (2 * n + k), used.getD d.1 false = true ↔
        ∃ j : Fin k, j.1 < k - r ∧ s.placedCol? j = some d) →
      stepRowsLinear n (((List.finRange k).drop (k - r)).map (rowToList s)) used =
        ((List.finRange k).drop (k - r)).map (rowToList s.step)
  | 0, _, _, _, _ => by simp [List.drop_eq_nil_of_le, stepRowsLinear]
  | r + 1, hr, used, hulen, hused => by
    have hm : k - (r + 1) < k := by omega
    let i : Fin k := ⟨k - (r + 1), hm⟩
    have hsucc : k - (r + 1) + 1 = k - r := by omega
    have hnone_tail (hpc : s.placedCol? i = none) :
        ∀ c : Fin (2 * n + k), used.getD c.1 false = true ↔
          ∃ j : Fin k, j.1 < k - r ∧ s.placedCol? j = some c := fun c ↦ by
      rw [hused c]
      refine ⟨fun ⟨j, hj, hjc⟩ ↦ ⟨j, by omega, hjc⟩, fun ⟨j, hj, hjc⟩ ↦ ?_⟩
      have hji : j ≠ i := fun h ↦ by subst h; exact absurd (hpc.symm.trans hjc) (by simp)
      have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
      exact ⟨j, by dsimp [i] at this; omega, hjc⟩
    rw [finRange_drop_eq_cons hm, hsucc, List.map_cons, List.map_cons]
    by_cases h0 : 0 < 2 * n + k
    · have hrow_cons : rowToList s i =
          s.entry i ⟨0, h0⟩ :: ((List.finRange (2 * n + k)).drop 1).map (s.entry i) := by
        change ((List.finRange (2 * n + k)).drop 0).map (s.entry i) = _
        rw [finRange_drop_eq_cons h0, List.map_cons]
      cases hent0 : s.entry i ⟨0, h0⟩
      · have hhead :
            stepRowsLinear n (rowToList s i :: ((List.finRange k).drop (k - r)).map (rowToList s))
              used =
            match placeRow (rowToList s i) n false used with
            | (preRow, used') =>
              shiftRow preRow ::
                stepRowsLinear n (((List.finRange k).drop (k - r)).map (rowToList s)) used' := by
          conv_lhs => rw [hrow_cons, hent0]
          simp only [stepRowsLinear]; rw [← hent0, ← hrow_cons]
        have hrlen : (rowToList s i).length = 2 * n + k := by simp [rowToList]
        rw [hhead, placeRow_false_fin n (rowToList s i) used hrlen hulen]
        have hpc_eq : s.placedCol? i =
            (List.finRange (2 * n + k)).find? fun d ↦
              decide (n ≤ d.1) && !((rowToList s i).getD d.1 false) &&
                !(used.getD d.1 false) := by
          rw [placedCol?]; simp only [h0, ↓reduceDIte, hent0, Bool.false_eq_true, ↓reduceIte]
          congr 1; ext d
          have hget : (rowToList s i).getD d.1 false = s.entry i d := by simp [rowToList, d.2]
          rw [hget]
          cases s.entry i d
          · by_cases hnd : n ≤ d.1
            · simp only [hnd, decide_true, Bool.not_false, Bool.and_true, Bool.true_and]
              cases hu : used.getD d.1 false
              · rw [Bool.not_false, finRange_all_placedCol?_iff]
                exact fun j hji hjd ↦
                  Bool.false_ne_true (hu.symm.trans ((hused d).mpr ⟨j, hji, hjd⟩))
              · rw [Bool.not_true, Bool.eq_false_iff]; intro hall
                obtain ⟨j, hji, hjd⟩ := (hused d).mp hu
                exact (finRange_all_placedCol?_iff s i d).mp hall j hji hjd
            · simp [hnd]
          · simp
        rw [← hpc_eq]
        cases hpc : s.placedCol? i with
        | some d =>
          dsimp only; rw [shiftRow_set_rowToList_some s i hpc, List.cons.injEq]
          refine ⟨rfl, stepRowsLinear_drop_eq s r (Nat.le_of_succ_le hr) (used.set d.1 true)
            (by simp [hulen]) fun c ↦ ?_⟩
          have hc_lt : c.1 < used.length := by have := c.2; omega
          have hget_set : (used.set d.1 true).getD c.1 false =
              if d.1 = c.1 then true else used.getD c.1 false := by
            simp [List.getD, hc_lt, List.getElem_set]
          rw [hget_set]
          by_cases hdc : d.1 = c.1
          · simp only [hdc, ↓reduceIte, true_iff]
            exact ⟨i, by dsimp [i]; omega, hpc.trans (congrArg some (Fin.ext hdc))⟩
          · simp only [hdc, ↓reduceIte, hused c]
            refine ⟨fun ⟨j, hj, hjc⟩ ↦ ⟨j, by omega, hjc⟩, fun ⟨j, hj, hjc⟩ ↦ ?_⟩
            have hji : j ≠ i := fun h ↦ by
              subst h; exact hdc (congrArg Fin.val (Option.some.inj (hpc.symm.trans hjc)))
            have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
            exact ⟨j, by dsimp [i] at this; omega, hjc⟩
        | none =>
          dsimp only; rw [shiftRow_rowToList_none s i hpc, List.cons.injEq]
          exact ⟨rfl, stepRowsLinear_drop_eq s r (Nat.le_of_succ_le hr) used hulen
            (hnone_tail hpc)⟩
      · have hnone : s.placedCol? i = none := (placedCol?_eq_none_iff s i).mpr fun _ ↦ Or.inl hent0
        have hhead :
            stepRowsLinear n (rowToList s i :: ((List.finRange k).drop (k - r)).map (rowToList s))
              used =
            shiftRow (rowToList s i) ::
              stepRowsLinear n (((List.finRange k).drop (k - r)).map (rowToList s)) used := by
          conv_lhs => rw [hrow_cons, hent0]
          simp only [stepRowsLinear]; rw [hrow_cons, hent0, shiftRow]
        rw [hhead, shiftRow_rowToList_none s i hnone, List.cons.injEq]
        exact ⟨rfl, stepRowsLinear_drop_eq s r (Nat.le_of_succ_le hr) used hulen
          (hnone_tail hnone)⟩
    · have hw0 : 2 * n + k = 0 := by omega
      have hnil : rowToList s i = [] := by simp [rowToList, hw0]
      have hstep_nil : rowToList s.step i = [] := by simp [rowToList, hw0]
      change stepRowsLinear n (rowToList s i :: _) used = rowToList s.step i :: _
      rw [hnil, hstep_nil, stepRowsLinear, List.cons.injEq]
      exact ⟨rfl, stepRowsLinear_drop_eq s r (Nat.le_of_succ_le hr) used hulen fun c ↦
        (h0 (Nat.zero_lt_of_lt c.2)).elim⟩

private lemma toLists_step {k n : ℕ} (s : Seed k n) :
    toLists s.step = stepLinear n (2 * n + k) (toLists s) := by
  have h := stepRowsLinear_drop_eq s k le_rfl (List.replicate (2 * n + k) false) (by simp) (by simp)
  simpa [toLists, stepLinear] using h.symm

private lemma toLists_iterate_step {k n : ℕ} (s : Seed k n) (t : ℕ) :
    toLists (step^[t] s) = (stepLinear n (2 * n + k))^[t] (toLists s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, toLists_step]

private lemma iterate_step_eq_iff_stepLinear {k n : ℕ} (s₁ s₂ : Seed k n) (t : ℕ) :
    step^[t] s₁ = s₂ ↔ (stepLinear n (2 * n + k))^[t] (toLists s₁) = toLists s₂ := by
  rw [← toLists_injective.eq_iff, toLists_iterate_step]

end FastLinear

/-! ### Derived sequences, stability, and consecutive-stability placement -/

section Stability

/-- Column derived sequence of `s : Seed k n`, counting `true` entries in column `c`. -/
def derivedSeq {k n : ℕ} (s : Seed k n) (c : Fin (2 * n + k)) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ s.entry i c = true).card

theorem derivedSeq_def {k n : ℕ} (s : Seed k n) (c : Fin (2 * n + k)) :
    s.derivedSeq c = (Finset.univ.filter fun i : Fin k ↦ s.entry i c = true).card := rfl

@[simp] theorem zero_derivedSeq {k n : ℕ} (c : Fin (2 * n + k)) :
    (0 : Seed k n).derivedSeq c = 0 := by simp [derivedSeq_def]

/-- Every entry of `s.derivedSeq` is at most the number of rows `k`. -/
theorem derivedSeq_le {k n : ℕ} (s : Seed k n) (c : Fin (2 * n + k)) : s.derivedSeq c ≤ k :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)

/-- If column `c` has derived sum `0`, every entry in column `c` is `false`. -/
theorem entry_eq_false_of_derivedSeq_eq_zero {k n : ℕ} {s : Seed k n} {c : Fin (2 * n + k)}
    (hc : s.derivedSeq c = 0) (i : Fin k) : s.entry i c = false := by
  rw [derivedSeq_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
  exact Bool.eq_false_iff.mpr (hc (Finset.mem_univ i))

/-- A seed `s : Seed (2 * k) n` is *stable* if `s.derivedSeq c` equals `k` for `c.1 < n`,
`k - 1 - (c.1 - n)` for `n ≤ c.1 < n + k`, and `0` for `n + k ≤ c.1`. -/
def IsStable {k n : ℕ} (s : Seed (2 * k) n) : Prop :=
  ∀ c : Fin (2 * n + 2 * k),
    s.derivedSeq c = if c.1 < n then k else if c.1 < n + k then k - 1 - (c.1 - n) else 0

@[simp, grind =] theorem isStable_iff {k n : ℕ} (s : Seed (2 * k) n) :
    s.IsStable ↔ ∀ c : Fin (2 * n + 2 * k),
      s.derivedSeq c =
        if c.1 < n then k else if c.1 < n + k then k - 1 - (c.1 - n) else 0 := Iff.rfl

/-- In a stable seed `s : Seed (2 * k) n`, every incubator column `c.1 < n` has derived sum `k`. -/
theorem IsStable.derivedSeq_of_lt {k n : ℕ} {s : Seed (2 * k) n} (hs : s.IsStable)
    {c : Fin (2 * n + 2 * k)} (hc : c.1 < n) : s.derivedSeq c = k := by simpa [hc] using hs c

/-- In a stable seed `s : Seed (2 * k) n`, column `c` with `n ≤ c.1 < n + k` has derived sum
`k - 1 - (c.1 - n)`. -/
theorem IsStable.derivedSeq_of_ge_of_lt {k n : ℕ} {s : Seed (2 * k) n} (hs : s.IsStable)
    {c : Fin (2 * n + 2 * k)} (hge : n ≤ c.1) (hlt : c.1 < n + k) :
    s.derivedSeq c = k - 1 - (c.1 - n) := by
  simpa [show ¬(c.1 < n) by omega, hlt] using hs c

/-- In a stable seed `s : Seed (2 * k) n`, every column `c` with `n + k ≤ c.1` has derived sum
`0`. -/
theorem IsStable.derivedSeq_of_ge {k n : ℕ} {s : Seed (2 * k) n} (hs : s.IsStable)
    {c : Fin (2 * n + 2 * k)} (hge : n + k ≤ c.1) : s.derivedSeq c = 0 := by
  simpa [show ¬(c.1 < n) by omega, show ¬(c.1 < n + k) by omega] using hs c

/-- Under `Seed.stepAfterShift`, no stable seed in `Seed (2 * k) n` with `0 < k` and `0 < n`
remains stable after one step. -/
theorem not_isStable_stepAfterShift_of_isStable {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {s : Seed (2 * k) n} (hs : s.IsStable) : ¬s.stepAfterShift.IsStable := by
  intro hs'
  let c₀ : Fin (2 * n + 2 * k) := ⟨n - 1, by omega⟩
  let c₁ : Fin (2 * n + 2 * k) := ⟨n, by omega⟩
  have hstep_eq : s.stepAfterShift.derivedSeq c₀ = s.derivedSeq c₁ := by
    simp only [derivedSeq_def]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [stepAfterShift_entry_of_lt i (show c₀.1 < n by dsimp [c₀]; omega)]
    simp only [shiftLeft_entry, show c₀.1 + 1 < 2 * n + 2 * k by dsimp [c₀]; omega, ↓reduceDIte]
    have hc : (⟨c₀.1 + 1, by dsimp [c₀]; omega⟩ : Fin (2 * n + 2 * k)) = c₁ := by
      ext; dsimp [c₀, c₁]; omega
    rw [hc]
  have lhs_eq : s.stepAfterShift.derivedSeq c₀ = k := hs'.derivedSeq_of_lt (by dsimp [c₀]; omega)
  have rhs_eq : s.derivedSeq c₁ = k - 1 := by
    simpa [c₁] using hs.derivedSeq_of_ge_of_lt (c := c₁) (by dsimp [c₁]; omega)
      (by dsimp [c₁]; omega)
  omega

private lemma preShift_derivedSeq_of_exists {k n : ℕ} (s : Seed k n) (c : Fin (2 * n + k))
    (hex : ∃ i, s.placedCol? i = some c) :
    s.preShift.derivedSeq c = s.derivedSeq c + 1 := by
  obtain ⟨i₀, hi₀⟩ := hex
  have hfilter :
      (Finset.univ.filter fun j : Fin k ↦ s.preShift.entry j c = true) =
        insert i₀ (Finset.univ.filter fun j : Fin k ↦ s.entry j c = true) := by
    ext j; by_cases hj : j = i₀
    · simp [hj, hi₀]
    · simp [hj, show s.placedCol? j ≠ some c from fun h ↦ hj (eq_of_placedCol?_eq_some h hi₀)]
  rw [derivedSeq_def, hfilter,
    Finset.card_insert_of_notMem (by simp [entry_eq_false_of_placedCol?_eq_some hi₀]),
    ← derivedSeq_def]

private lemma preShift_derivedSeq_of_not_exists {k n : ℕ} (s : Seed k n) (c : Fin (2 * n + k))
    (hno : ¬∃ i, s.placedCol? i = some c) : s.preShift.derivedSeq c = s.derivedSeq c := by
  simp only [derivedSeq_def]; congr 1; ext j
  simp [show s.placedCol? j ≠ some c from fun h ↦ hno ⟨j, h⟩]

private lemma step_derivedSeq_pred {k n : ℕ} (s : Seed k n) {c : Fin (2 * n + k)} (hc : 0 < c.1) :
    s.step.derivedSeq ⟨c.1 - 1, by omega⟩ = s.preShift.derivedSeq c := by
  simp only [derivedSeq_def, step_def, shiftLeft_entry]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    show c.1 - 1 + 1 < 2 * n + k by omega, ↓reduceDIte]
  rw [show (⟨c.1 - 1 + 1, by omega⟩ : Fin (2 * n + k)) = c by ext; dsimp; omega]

/-- Consecutive-stability placement theorem: if `0 < k`, `0 < n`, `s.IsStable`, and
`s.step.IsStable`, then `{c | ∃ i, s.placedCol? i = some c} = {c | n ≤ c.1 ∧ c.1 < n + k}`. -/
theorem placedCol?_range_of_isStable_step {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {s : Seed (2 * k) n} (hs : s.IsStable) (hstep : s.step.IsStable) :
    {c : Fin (2 * n + 2 * k) | ∃ i, s.placedCol? i = some c} =
      {c : Fin (2 * n + 2 * k) | n ≤ c.1 ∧ c.1 < n + k} := by
  ext c; simp only [Set.mem_ofPred_eq]; refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨hge, hlt⟩ ↦ ?_⟩
  · refine ⟨le_val_of_placedCol?_eq_some hi, ?_⟩; by_contra hnotlt
    have hpre := preShift_derivedSeq_of_exists s c ⟨i, hi⟩
    have hs_zero := hs.derivedSeq_of_ge (show n + k ≤ c.1 by omega)
    have hrel := step_derivedSeq_pred s (c := c) (by have := le_val_of_placedCol?_eq_some hi; omega)
    have hprev : s.step.derivedSeq ⟨c.1 - 1, by omega⟩ = 0 := by
      by_cases hceq : c.1 = n + k
      · have h1 := hstep.derivedSeq_of_ge_of_lt (c := ⟨c.1 - 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)
        dsimp at h1; omega
      · exact hstep.derivedSeq_of_ge (c := ⟨c.1 - 1, by omega⟩) (by dsimp; omega)
    omega
  · by_contra hno
    have hpre := preShift_derivedSeq_of_not_exists s c hno
    have hs_val := hs.derivedSeq_of_ge_of_lt hge hlt
    have hrel := step_derivedSeq_pred s (c := c) (by omega)
    by_cases hceq : c.1 = n
    · have := hstep.derivedSeq_of_lt (c := ⟨c.1 - 1, by omega⟩) (by dsimp; omega); omega
    · have hprev := hstep.derivedSeq_of_ge_of_lt (c := ⟨c.1 - 1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega)
      dsimp at hprev; omega

/-- Under consecutive stability (`0 < k`, `0 < n`, `s.IsStable`, `s.step.IsStable`), every row
harvesting `false` at column `0` places into a column `c` with `n ≤ c.1 < n + k`. -/
theorem exists_placedCol?_of_isStable_step {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {s : Seed (2 * k) n} (hs : s.IsStable) (hstep : s.step.IsStable)
    (i : Fin (2 * k)) (hharv : s.entry i ⟨0, by omega⟩ = false) :
    ∃ c : Fin (2 * n + 2 * k), n ≤ c.1 ∧ c.1 < n + k ∧ s.placedCol? i = some c := by
  have hrange := placedCol?_range_of_isStable_step hk hn hs hstep
  cases hpc : s.placedCol? i with
  | some c =>
    have hmem : c ∈ {d : Fin (2 * n + 2 * k) | n ≤ d.1 ∧ d.1 < n + k} := hrange ▸ ⟨i, hpc⟩
    exact ⟨c, hmem.1, hmem.2, rfl⟩
  | none =>
    let c₀ : Fin (2 * n + 2 * k) := ⟨n + k, by omega⟩
    have hent_false := entry_eq_false_of_derivedSeq_eq_zero
      (hs.derivedSeq_of_ge (c := c₀) (by dsimp [c₀]; omega)) i
    have hnone := ((placedCol?_eq_none_iff s i).mp hpc (by omega)).resolve_left (by simp [hharv])
    obtain ⟨j, _, hjc₀⟩ := hnone c₀ (by dsimp [c₀]; omega) hent_false
    have hmem : c₀ ∈ {d : Fin (2 * n + 2 * k) | n ≤ d.1 ∧ d.1 < n + k} := hrange ▸ ⟨j, hjc₀⟩
    dsimp [c₀] at hmem; omega

end Stability

section Parity

/-- Hamming weight of row `i` of `s : Seed k n`. -/
def rowWeight {k n : ℕ} (s : Seed k n) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun c : Fin (2 * n + k) ↦ s.entry i c = true).card

theorem rowWeight_def {k n : ℕ} (s : Seed k n) (i : Fin k) :
    s.rowWeight i = (Finset.univ.filter fun c : Fin (2 * n + k) ↦ s.entry i c = true).card := rfl

@[simp] theorem zero_rowWeight {k n : ℕ} (i : Fin k) : (0 : Seed k n).rowWeight i = 0 := by
  simp [rowWeight_def]

/-- Total Hamming weight of `s : Seed k n` across all `k` rows. -/
def totalWeight {k n : ℕ} (s : Seed k n) : ℕ := ∑ i : Fin k, s.rowWeight i

theorem totalWeight_def {k n : ℕ} (s : Seed k n) : s.totalWeight = ∑ i : Fin k, s.rowWeight i := rfl

@[simp] theorem zero_totalWeight {k n : ℕ} : (0 : Seed k n).totalWeight = 0 := by
  simp [totalWeight_def]

/-- Total weight equals the sum of the derived sequence across all columns. -/
theorem totalWeight_eq_sum_derivedSeq {k n : ℕ} (s : Seed k n) :
    s.totalWeight = ∑ c : Fin (2 * n + k), s.derivedSeq c := by
  have hrow (i : Fin k) : s.rowWeight i = ∑ c, if s.entry i c = true then 1 else 0 := by
    rw [rowWeight_def, Finset.card_filter]
  have hcol (c : Fin (2 * n + k)) : s.derivedSeq c = ∑ i, if s.entry i c = true then 1 else 0 := by
    rw [derivedSeq_def, Finset.card_filter]
  simp_rw [totalWeight_def, hrow, hcol]; exact Finset.sum_comm

/-- Predicate stating that `s : Seed k n` has even total Hamming weight. -/
def HasEvenWeight {k n : ℕ} (s : Seed k n) : Prop := Even s.totalWeight

@[simp, grind =] theorem hasEvenWeight_iff {k n : ℕ} (s : Seed k n) :
    s.HasEvenWeight ↔ Even s.totalWeight := Iff.rfl

/-- Decidability of `Seed.HasEvenWeight`. -/
instance instDecidableHasEvenWeight {k n : ℕ} (s : Seed k n) : Decidable s.HasEvenWeight :=
  decidable_of_iff (s.totalWeight % 2 = 0) Nat.even_iff.symm

/-- Predicate stating that all rows of `s : Seed k n` have the same Hamming weight parity. -/
def HasEqualRowParity {k n : ℕ} (s : Seed k n) : Prop :=
  ∀ i j : Fin k, s.rowWeight i % 2 = s.rowWeight j % 2

@[simp, grind =] theorem hasEqualRowParity_iff {k n : ℕ} (s : Seed k n) :
    s.HasEqualRowParity ↔ ∀ i j : Fin k, s.rowWeight i % 2 = s.rowWeight j % 2 := Iff.rfl

/-- Decidability of `Seed.HasEqualRowParity`. -/
instance instDecidableHasEqualRowParity {k n : ℕ} (s : Seed k n) : Decidable s.HasEqualRowParity :=
  inferInstanceAs (Decidable (∀ i j : Fin k, s.rowWeight i % 2 = s.rowWeight j % 2))

/-- Whenever the rightmost `k` columns of `s : Seed k n` are all `false`, every row harvesting
`false` at column `0` succeeds in placing a `true` entry. -/
theorem placedCol?_isSome_of_last_cols_false {k n : ℕ} {s : Seed k n}
    (htail : ∀ (i : Fin k) (c : Fin (2 * n + k)), 2 * n ≤ c.1 → s.entry i c = false)
    (i : Fin k) (hharv : s.entry i ⟨0, by have := i.2; omega⟩ = false) :
    (s.placedCol? i).isSome = true := by
  classical
  have h0 : 0 < 2 * n + k := by have := i.2; omega
  rw [Option.isSome_iff_ne_none]; intro hnone
  have hall := ((placedCol?_eq_none_iff s i).mp hnone h0).resolve_left (by simp [hharv])
  let S : Finset (Fin (2 * n + k)) := Finset.univ.map ⟨fun r : Fin k ↦ ⟨2 * n + r.1, by omega⟩,
    fun a b h ↦ by have := congrArg Fin.val h; dsimp at this; ext; omega⟩
  let J : Finset (Fin k) := Finset.univ.map ⟨fun r : Fin i.1 ↦ ⟨r.1, r.2.trans i.2⟩,
    fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsub : S.image Option.some ⊆ J.image s.placedCol? := fun x hx ↦ by
    obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hcS
    obtain ⟨j, hji, hjc⟩ := hall ⟨2 * n + r.1, by omega⟩ (by dsimp; omega)
      (htail i ⟨2 * n + r.1, by omega⟩ (by dsimp; omega))
    exact Finset.mem_image.mpr ⟨j, Finset.mem_map.mpr ⟨⟨j.1, hji⟩, Finset.mem_univ _, rfl⟩, hjc⟩
  have hle : S.card ≤ J.card :=
    (Finset.card_image_of_injective S (Option.some_injective _)).symm.le.trans
      ((Finset.card_le_card hsub).trans Finset.card_image_le)
  simp only [S, J, Finset.card_map, Finset.card_fin] at hle; have := i.2; omega

private lemma rowWeight_shiftLeft_of_zero_true {k n : ℕ} (h0 : 0 < 2 * n + k) (s : Seed k n)
    (i : Fin k) (hent0 : s.entry i ⟨0, h0⟩ = true) :
    s.shiftLeft.rowWeight i + 1 = s.rowWeight i := by
  classical
  let f' : Fin (2 * n + k) → Bool := fun c ↦ if c = ⟨0, h0⟩ then false else s.entry i c
  have hshift : s.shiftLeft.rowWeight i =
      (Finset.univ.filter fun c : Fin (2 * n + k) ↦
        (if hc : c.1 + 1 < 2 * n + k then f' ⟨c.1 + 1, hc⟩ else false) = true).card := by
    rw [rowWeight_def]; refine congrArg Finset.card (Finset.ext fun c ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shiftLeft_entry]
    split_ifs with hlt
    · have hne : (⟨c.1 + 1, hlt⟩ : Fin (2 * n + k)) ≠ ⟨0, h0⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hlt, f', hne]
    · simp [hlt]
  rw [hshift, card_filter_shiftLeft_of_zero_false h0 f' (by simp [f'])]
  have hfilter : (Finset.univ.filter fun c : Fin (2 * n + k) ↦ s.entry i c = true) =
      insert ⟨0, h0⟩ (Finset.univ.filter fun c : Fin (2 * n + k) ↦ f' c = true) := by
    ext c; by_cases hc0 : c = ⟨0, h0⟩ <;> simp [f', hc0, hent0]
  rw [rowWeight_def, hfilter, Finset.card_insert_of_notMem (by simp [f'])]

/-- For `0 < n`, whenever every `false`-harvesting row succeeds in placing, each row's Hamming
weight flips parity under `Seed.step`. -/
theorem rowWeight_step_mod_two {k n : ℕ} (hn : 0 < n) {s : Seed k n}
    (hplace : ∀ i : Fin k, s.entry i ⟨0, by omega⟩ = false → (s.placedCol? i).isSome = true)
    (i : Fin k) : s.step.rowWeight i % 2 = (s.rowWeight i + 1) % 2 := by
  have h0 : 0 < 2 * n + k := by omega
  cases hent0 : s.entry i ⟨0, h0⟩
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hplace i hent0)
    have hnc := le_val_of_placedCol?_eq_some hc
    have hfc := entry_eq_false_of_placedCol?_eq_some hc
    have hpre0 : s.preShift.entry i ⟨0, h0⟩ = false := by
      have hne : s.placedCol? i ≠ some ⟨0, h0⟩ := by
        rw [hc]; intro h; have := congrArg Fin.val (Option.some.inj h); dsimp at this; omega
      simp [preShift_entry, hne, hent0]
    have hshift : s.step.rowWeight i = s.preShift.rowWeight i := by
      simpa [step_def, rowWeight_def, shiftLeft_entry] using
        card_filter_shiftLeft_of_zero_false h0 (s.preShift.entry i) hpre0
    have hfilter :
        (Finset.univ.filter fun d : Fin (2 * n + k) ↦ s.preShift.entry i d = true) =
          insert c (Finset.univ.filter fun d : Fin (2 * n + k) ↦ s.entry i d = true) := by
      ext d; rcases eq_or_ne d c with rfl | hd
      · simp [hc]
      · simp [hc, hd, hd.symm]
    rw [hshift, rowWeight_def, hfilter, Finset.card_insert_of_notMem (by simp [hfc]),
      ← rowWeight_def]
  · have hnone : s.placedCol? i = none := (placedCol?_eq_none_iff s i).mpr fun _ ↦ Or.inl hent0
    have hpre_wt : s.preShift.rowWeight i = s.rowWeight i := by
      simp [rowWeight_def, preShift_entry, hnone]
    have hpre0 : s.preShift.entry i ⟨0, h0⟩ = true := by simp [preShift_entry, hnone, hent0]
    have := rowWeight_shiftLeft_of_zero_true h0 s.preShift i hpre0
    rw [step_def]; omega

/-- For `0 < n`, equal row-weight parity is preserved by `Seed.step` whenever every
`false`-harvesting row succeeds in placing. -/
theorem HasEqualRowParity.step {k n : ℕ} (hn : 0 < n) {s : Seed k n}
    (hplace : ∀ i : Fin k, s.entry i ⟨0, by omega⟩ = false → (s.placedCol? i).isSome = true)
    (heq : s.HasEqualRowParity) : s.step.HasEqualRowParity := fun i j ↦ by
  rw [rowWeight_step_mod_two hn hplace i, rowWeight_step_mod_two hn hplace j]
  have := heq i j; omega

/-- In `Seed (2 * k) n` (`0 < n`), total-weight parity is preserved by `Seed.step` whenever every
`false`-harvesting row succeeds in placing. -/
theorem hasEvenWeight_step_iff {k n : ℕ} (hn : 0 < n) {s : Seed (2 * k) n}
    (hplace : ∀ i : Fin (2 * k), s.entry i ⟨0, by omega⟩ = false →
      (s.placedCol? i).isSome = true) :
    s.HasEvenWeight ↔ s.step.HasEvenWeight := by
  simp only [HasEvenWeight, Nat.even_iff, totalWeight_def]
  have hmod : (∑ i : Fin (2 * k), s.step.rowWeight i) % 2 =
      (∑ i : Fin (2 * k), s.rowWeight i) % 2 := by
    rw [Finset.sum_nat_mod]; simp_rw [rowWeight_step_mod_two hn hplace]
    rw [← Finset.sum_nat_mod, Finset.sum_add_distrib]; simp
  rw [hmod]

/-- Every stable seed `s : Seed (2 * k) n` has total Hamming weight `k * n + k * (k - 1) / 2`. -/
theorem totalWeight_of_isStable {k n : ℕ} {s : Seed (2 * k) n} (hs : s.IsStable) :
    s.totalWeight = k * n + k * (k - 1) / 2 := by
  rw [totalWeight_eq_sum_derivedSeq]
  have hsum_fin : (∑ c : Fin (2 * n + 2 * k), s.derivedSeq c) =
      ∑ m ∈ Finset.range (2 * n + 2 * k),
        if m < n then k else if m < n + k then k - 1 - (m - n) else 0 := by
    calc (∑ c : Fin (2 * n + 2 * k), s.derivedSeq c)
        = ∑ c : Fin (2 * n + 2 * k),
            if c.1 < n then k else if c.1 < n + k then k - 1 - (c.1 - n) else 0 :=
          Finset.sum_congr rfl fun c _ ↦ hs c
      _ = _ := Fin.sum_univ_eq_sum_range
            (fun m ↦ if m < n then k else if m < n + k then k - 1 - (m - n) else 0)
            (2 * n + 2 * k)
  rw [hsum_fin, show 2 * n + 2 * k = (n + k) + (n + k) by omega, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (n + k),
      if n + k + x < n then k
      else if n + k + x < n + k then k - 1 - (n + k + x - n) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      simp [show ¬(n + k + x < n) by omega, show ¬(n + k + x < n + k) by omega]
  rw [htail, Nat.add_zero, Finset.sum_range_add]
  have hinc : (∑ x ∈ Finset.range n,
      if x < n then k else if x < n + k then k - 1 - (x - n) else 0) = k * n := by
    have hcongr : (∑ x ∈ Finset.range n,
        if x < n then k else if x < n + k then k - 1 - (x - n) else 0) =
        ∑ _x ∈ Finset.range n, k :=
      Finset.sum_congr rfl fun x hx ↦ by simp [Finset.mem_range.mp hx]
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]
  have hmid : (∑ x ∈ Finset.range k,
      if n + x < n then k
      else if n + x < n + k then k - 1 - (n + x - n) else 0) = k * (k - 1) / 2 := by
    have hcongr : (∑ x ∈ Finset.range k,
        if n + x < n then k else if n + x < n + k then k - 1 - (n + x - n) else 0) =
        ∑ x ∈ Finset.range k, (k - 1 - x) :=
      Finset.sum_congr rfl fun x hx ↦ by
        simp [show ¬(n + x < n) by omega,
          show n + x < n + k by have := Finset.mem_range.mp hx; omega]
    rw [hcongr, Finset.sum_range_reflect (fun x ↦ x) k, Finset.sum_range_id]
  rw [hinc, hmid]

/-- Every stable seed in `Seed 8 (4 * n)` (`k = 4`) has even total weight. -/
theorem hasEvenWeight_of_isStable_eight_four_mul {n : ℕ} {s : Seed 8 (4 * n)}
    (hs : IsStable (k := 4) s) : s.HasEvenWeight := by
  rw [hasEvenWeight_iff, totalWeight_of_isStable hs]; exact ⟨8 * n + 3, by omega⟩

end Parity

end Seed

/-! ### Odd-weight periodic orbit in `D(8, 4)` -/

section OddPeriodicOrbit

private def ofRowMasks (ms : List ℕ) : List (List Bool) :=
  ms.map fun m ↦ (List.finRange 16).map fun c ↦ m.testBit c.1

private lemma step15 {t : ℕ} {a b c : List (List Bool)}
    (h₁ : (Seed.stepLinear 4 16)^[t] a = b) (h₂ : (Seed.stepLinear 4 16)^[15] b = c) :
    (Seed.stepLinear 4 16)^[t + 15] a = c := by
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

/-- Concrete odd-weight periodic state in `Seed 8 4` of minimal period `240` under `Seed.step`. -/
def oddPeriodicSeed : Seed 8 4 where
  entry i c :=
    ([ [false, false, false, true], [true, true, true, false],
       [true, false, true, false, true], [false, false, false, true, true, true],
       [false, true, true], [true, true, true, false, true],
       [false, false, false, true],
       [true, false, false, true, false, true, true] ].getD i.1 []).getD c.1 false

/-- `oddPeriodicSeed` has odd total Hamming weight `21`. -/
theorem oddPeriodicSeed_totalWeight : oddPeriodicSeed.totalWeight = 21 := by decide

/-- `oddPeriodicSeed` is a periodic point of `Seed.step` of period `240`. -/
theorem isPeriodicPt_oddPeriodicSeed : Function.IsPeriodicPt Seed.step 240 oddPeriodicSeed := by
  change Seed.step^[240] oddPeriodicSeed = oddPeriodicSeed
  rw [Seed.iterate_step_eq_iff_stepLinear]
  refine step15 (b := ofRowMasks [0xc, 0x3, 0xa, 0x0, 0x37, 0x3e, 0x41, 0x5d]) ?_ rfl
  refine step15 (b := ofRowMasks [0xe, 0x1, 0x15, 0x7, 0x18, 0x30, 0x4a, 0x6f]) ?_ rfl
  refine step15 (b := ofRowMasks [0xf, 0x0, 0xa, 0x3f, 0x4, 0x2, 0x71, 0x3d]) ?_ rfl
  refine step15 (b := ofRowMasks [0x7, 0x8, 0x15, 0x38, 0x6, 0x17, 0x68, 0x2b]) ?_ rfl
  refine step15 (b := ofRowMasks [0x3, 0xc, 0xa, 0x0, 0x37, 0x3e, 0x59, 0x25]) ?_ rfl
  refine step15 (b := ofRowMasks [0x1, 0xe, 0x15, 0x7, 0x18, 0x30, 0x6e, 0x2b]) ?_ rfl
  refine step15 (b := ofRowMasks [0x0, 0xf, 0xa, 0x3f, 0x4, 0x2, 0x7d, 0x31]) ?_ rfl
  refine step15 (b := ofRowMasks [0x8, 0x7, 0x15, 0x38, 0x6, 0x17, 0x6b, 0x28]) ?_ rfl
  refine step15 (b := ofRowMasks [0xc, 0x3, 0xa, 0x0, 0x37, 0x3e, 0x1d, 0x61]) ?_ rfl
  refine step15 (b := ofRowMasks [0xe, 0x1, 0x15, 0x7, 0x18, 0x30, 0x2f, 0x6a]) ?_ rfl
  refine step15 (b := ofRowMasks [0xf, 0x0, 0xa, 0x3f, 0x4, 0x2, 0x1d, 0xf1]) ?_ rfl
  refine step15 (b := ofRowMasks [0x7, 0x8, 0x15, 0x38, 0x6, 0x17, 0xb, 0x78]) ?_ rfl
  refine step15 (b := ofRowMasks [0x3, 0xc, 0xa, 0x0, 0x37, 0x3e, 0x5, 0x79]) ?_ rfl
  refine step15 (b := ofRowMasks [0x1, 0xe, 0x15, 0x7, 0x18, 0x30, 0xb, 0x6f]) ?_ rfl
  refine step15 (b := ofRowMasks [0x0, 0xf, 0xa, 0x3f, 0x4, 0x2, 0x11, 0x6d]) ?_ rfl
  rfl

/-- `oddPeriodicSeed : Seed 8 4` is periodic under `Seed.step` and not stable. -/
theorem exists_periodic_not_isStable_seed_eight_four :
    oddPeriodicSeed ∈ Function.periodicPts Seed.step ∧
      ¬Seed.IsStable (k := 4) oddPeriodicSeed := by
  refine ⟨Function.mk_mem_periodicPts (by omega : 0 < 240) isPeriodicPt_oddPeriodicSeed, ?_⟩
  intro hstable
  have heven := Seed.hasEvenWeight_of_isStable_eight_four_mul (n := 1) hstable
  rw [Seed.hasEvenWeight_iff, oddPeriodicSeed_totalWeight] at heven
  obtain ⟨m, hm⟩ := heven; omega

end OddPeriodicOrbit

/-! ### Periodicity in `D(3, n)` and counterexample at `n = 4` -/

section PostBandThree

/-- Limit-cycle state of `D(3, 4)` reached from `0 : Seed 3 4` after `16` iterations. -/
def limitSeedThreeFour : Seed 3 4 := Seed.step^[16] 0

private lemma isPeriodicPt_forty_limitSeedThreeFour :
    Function.IsPeriodicPt Seed.step 40 limitSeedThreeFour := by
  change Seed.step^[40] limitSeedThreeFour = limitSeedThreeFour
  rw [limitSeedThreeFour, ← Function.iterate_add_apply, Seed.iterate_step_eq_iff_stepLinear,
    Seed.toLists_iterate_step]
  rfl

private lemma not_isPeriodicPt_twenty_limitSeedThreeFour :
    ¬Function.IsPeriodicPt Seed.step 20 limitSeedThreeFour := by
  change Seed.step^[20] limitSeedThreeFour ≠ limitSeedThreeFour
  rw [limitSeedThreeFour, ← Function.iterate_add_apply, ne_eq,
    Seed.iterate_step_eq_iff_stepLinear, Seed.toLists_iterate_step]; decide

private lemma not_isPeriodicPt_eight_limitSeedThreeFour :
    ¬Function.IsPeriodicPt Seed.step 8 limitSeedThreeFour := by
  change Seed.step^[8] limitSeedThreeFour ≠ limitSeedThreeFour
  rw [limitSeedThreeFour, ← Function.iterate_add_apply, ne_eq,
    Seed.iterate_step_eq_iff_stepLinear, Seed.toLists_iterate_step]; decide

/-- Starting from `(0 : Seed 3 4)`, `limitSeedThreeFour = Seed.step^[16] 0` lies on a periodic
orbit of `Seed.step` with equal row parity, even total weight, and minimal period `40`, which
does not divide `2 * (4 * 4) * (4 * 4 + 1) = 544`. -/
theorem counterexample_dThree_four_period :
    (limitSeedThreeFour.HasEqualRowParity ∧ limitSeedThreeFour.HasEvenWeight) ∧
      limitSeedThreeFour ∈ Function.periodicPts Seed.step ∧
      Function.minimalPeriod Seed.step limitSeedThreeFour = 40 ∧
      ¬(Function.minimalPeriod Seed.step limitSeedThreeFour ∣ 2 * (4 * 4) * (4 * 4 + 1)) := by
  have hs4_eq : limitSeedThreeFour = ⟨fun i c ↦ decide (0 < i.1 ∧ c.1 < 4)⟩ := by
    rw [limitSeedThreeFour, Seed.iterate_step_eq_iff_stepLinear]; rfl
  have hparity : limitSeedThreeFour.HasEqualRowParity ∧ limitSeedThreeFour.HasEvenWeight := by
    rw [hs4_eq]; decide
  have hmem : limitSeedThreeFour ∈ Function.periodicPts Seed.step :=
    Function.mk_mem_periodicPts (by omega : 0 < 40) isPeriodicPt_forty_limitSeedThreeFour
  have hmin : Function.minimalPeriod Seed.step limitSeedThreeFour = 40 := by
    set p := Function.minimalPeriod Seed.step limitSeedThreeFour
    have hp_dvd40 : p ∣ 40 := isPeriodicPt_forty_limitSeedThreeFour.minimalPeriod_dvd
    have hp_ndvd20 : ¬(p ∣ 20) :=
      mt Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr not_isPeriodicPt_twenty_limitSeedThreeFour
    have hp_ndvd8 : ¬(p ∣ 8) :=
      mt Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr not_isPeriodicPt_eight_limitSeedThreeFour
    obtain ⟨q, hq⟩ := hp_dvd40
    by_cases hq1 : q = 1
    · subst hq1; omega
    · exfalso; by_cases h2q : 2 ∣ q
      · obtain ⟨r, rfl⟩ := h2q
        have : 40 = 2 * (p * r) := by
          rw [hq, ← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
        exact hp_ndvd20 ⟨r, by omega⟩
      · have hcop : Nat.Coprime q 8 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2q).symm.pow_right 3
        have hq5 : q ∣ 5 := hcop.dvd_of_dvd_mul_left ⟨p, by rw [Nat.mul_comm p q] at hq; exact hq⟩
        rcases (Nat.dvd_prime Nat.prime_five).mp hq5 with rfl | rfl
        · exact hq1 rfl
        · exact hp_ndvd8 ⟨1, by omega⟩
  exact ⟨hparity, hmem, hmin, by rw [hmin]; omega⟩

/-- Conjecture that for every `0 < n`, every periodic orbit of `Seed.step` on `Seed 3 n` has
minimal period dividing `2 * n * (n + 1)`. -/
def PostBandThreePeriodConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∀ s : Seed 3 n, s ∈ Function.periodicPts Seed.step →
    Function.minimalPeriod Seed.step s ∣ 2 * n * (n + 1)

theorem postBandThreePeriodConjecture_def :
    PostBandThreePeriodConjecture = (∀ n : ℕ, 0 < n → ∀ s : Seed 3 n,
      s ∈ Function.periodicPts Seed.step →
        Function.minimalPeriod Seed.step s ∣ 2 * n * (n + 1)) := rfl

@[simp, grind =] theorem postBandThreePeriodConjecture_iff :
    PostBandThreePeriodConjecture ↔ ∀ n : ℕ, 0 < n → ∀ s : Seed 3 n,
      s ∈ Function.periodicPts Seed.step →
        Function.minimalPeriod Seed.step s ∣ 2 * n * (n + 1) := Iff.rfl

/-- Specialization of `PostBandThreePeriodConjecture` to `n = 4 * m` (`0 < m`), giving period
divisor `2 * (4 * m) * (4 * m + 1)`. -/
theorem PostBandThreePeriodConjecture.minimalPeriod_dvd_four_mul
    (h : PostBandThreePeriodConjecture) {m : ℕ} (hm : 0 < m)
    {s : Seed 3 (4 * m)} (hs : s ∈ Function.periodicPts Seed.step) :
    Function.minimalPeriod Seed.step s ∣ 2 * (4 * m) * (4 * m + 1) := h (4 * m) (by omega) s hs

/-- Specialization of `PostBandThreePeriodConjecture` to `n = 4 * m + 1`, giving period divisor
`2 * (4 * m + 1) * (4 * m + 2)`. -/
theorem PostBandThreePeriodConjecture.minimalPeriod_dvd_four_mul_add_one
    (h : PostBandThreePeriodConjecture) (m : ℕ)
    {s : Seed 3 (4 * m + 1)} (hs : s ∈ Function.periodicPts Seed.step) :
    Function.minimalPeriod Seed.step s ∣ 2 * (4 * m + 1) * (4 * m + 2) :=
  h (4 * m + 1) (by omega) s hs

end PostBandThree
end Papers.arxiv_2401_07943
