module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Bergé, Mari Chaikovskaia,
   Jean-Philippe Gayon, Alain Quilliot, "Approximation algorithms for Job Scheduling with
   reconfigurable resources", arXiv:2401.00419, https://arxiv.org/abs/2401.00419. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Scheduling.LPT
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Job Scheduling with Reconfigurable Resources

This module formalizes Section 2 (`sec:notation`) and Section 3 (`Preliminaries`) of
Bergé, Chaikovskaia, Gayon, and Quilliot, *Approximation algorithms for Job Scheduling with
reconfigurable resources* (`arXiv:2401.00419`).

## Main definitions

* `MultiBotInstance`: an instance of `Multi_Bot` (`pb:multibot`) with `K` job types, `P`
  configurations (`p : Fin P` represents a `(p.val + 1)`-resource), `T` periods, capacities
  `cap`, demands `demand`, and the standing assumption that every job type has at least one
  positive-capacity configuration.
* `Packing`, `Schedule`, `associatedPacking`: time-independent packings and multi-period schedules.
* `periodLoad`, `scheduleMakespan`, `packingVolume`, `scheduleVolume`, `packingMax`,
  `scaleWeight`, `twiceScale`, `packingScale`: volume (`def:volume`), maximum (`def:max`), and
  `λ`-scale (`eq:scale`).
* `ScheduleFeasible`, `optH`, `IsOptSchedule`, `PackingSatisfiesDemands`, `MultiBot1PFeasible`,
  `IsOptMultiBot1P`, `IsOptMultiBot1PUnlim`: feasibility and optimality for `Multi_Bot`,
  `Multi_Bot_1P[λ, τ]` (`pb:multibot1`), and `Multi_Bot_1P`.
* `IMSInstance`, `imsVolume`, `imsMax`, `imsLoad`, `imsMakespan`, `imsOptMakespan`,
  `imsLptSchedule`: Identical-Machines Scheduling (`pb:ims`), reusing
  `Cslib.Algorithms.Lean.Scheduling`.
* `optConfig`: the most resource-efficient configuration `p₀(k)` (`def:optim_config`).

## Main results

* `packingScale_associatedPacking_le`: any schedule with makespan `H` induces a packing of
  `H`-scale at most `T`.
* `ims_lpt_four_thirds`: Graham's `4/3`-approximation bound for `IMS` via
  `Cslib.Algorithms.Lean.Scheduling.makespan_lptSchedule_le`.
* `exists_optSchedule_nonOpt_le`: Lemma 1 (`le:optim_config`), showing there is an optimal
  schedule with `x*_{pkt} ≤ p₀(k) ≤ P` for every `p ≠ p₀(k)`.
* `exists_optPacking_nonOpt_le`: the single-period specialization of Lemma 1 for `Multi_Bot_1P`.
-/

public section

namespace Papers.arxiv_2401_00419

open Finset

/-! ### Instances, schedules, and packings (`pb:multibot`) -/

/-- An instance of the `Multi_Bot` scheduling problem with reconfigurable resources
(`pb:multibot`, `main.tex:132-169`). Configuration index `p : Fin P` denotes a
`(p.val + 1)`-resource, job type index `k : Fin K` denotes job type `k.val + 1`, and period
index `t : Fin T` denotes period `t.val + 1`. -/
structure MultiBotInstance where
  /-- Number of job types `K ≥ 1`. -/
  K : ℕ
  /-- Maximum number of cooperating resources `P ≥ 1`. -/
  P : ℕ
  /-- Number of discrete time periods `T ≥ 1`. -/
  T : ℕ
  /-- Positivity of `K`. -/
  hK : 0 < K
  /-- Positivity of `P`. -/
  hP : 0 < P
  /-- Positivity of `T`. -/
  hT : 0 < T
  /-- Production capacity `c_{p,k}` of a `(p.val + 1)`-resource processing job type `k`. -/
  cap : Fin P → Fin K → ℕ
  /-- Demand `d_k` for job type `k`. -/
  demand : Fin K → ℕ
  /-- Standing assumption (`main.tex:135-136`): every job type `k` can be processed by at least
  one configuration `p`. -/
  exists_pos_cap : ∀ k : Fin K, ∃ p : Fin P, 0 < cap p k

/-- A time-independent packing `π = (x_{p,k})` specifying the number of `(p.val + 1)`-resources
assigned to job type `k` (`main.tex:193`). -/
abbrev Packing (P K : ℕ) : Type := Fin P → Fin K → ℕ

/-- A multi-period schedule `x = (x_{p,k,t})` specifying the number of `(p.val + 1)`-resources
processing job type `k` during period `t` (`main.tex:173-174`). -/
abbrev Schedule (P K T : ℕ) : Type := Fin P → Fin K → Fin T → ℕ

/-- The number of active resources `H_t = ∑_{k,p} p · x_{p,k,t}` used in period `t`
(`ILP2`, `main.tex:164`). -/
@[expose] def periodLoad {P K T : ℕ} (x : Schedule P K T) (t : Fin T) : ℕ :=
  ∑ k : Fin K, ∑ p : Fin P, (p.val + 1) * x p k t

/-- The makespan / peak resource usage `H = max_{t ∈ T} H_t` of a schedule (`ILP3`,
`main.tex:143,165`). -/
@[expose] def scheduleMakespan {P K T : ℕ} (x : Schedule P K T) : ℕ :=
  Finset.univ.sup (periodLoad x)

/-- The packing associated with a schedule `x`, summing across all periods (`main.tex:193-194`). -/
@[expose] def associatedPacking {P K T : ℕ} (x : Schedule P K T) : Packing P K :=
  fun p k ↦ ∑ t : Fin T, x p k t

/-- The volume `vol(π) = ∑_{k,p} p · x_{p,k}` of a packing (`def:volume`, `main.tex:198-203`). -/
@[expose] def packingVolume {P K : ℕ} (π : Packing P K) : ℕ :=
  ∑ k : Fin K, ∑ p : Fin P, (p.val + 1) * π p k

/-- The volume `vol(x) = ∑_{p,k,t} p · x_{p,k,t}` of a schedule (`def:volume`, `main.tex:201`). -/
@[expose] def scheduleVolume {P K T : ℕ} (x : Schedule P K T) : ℕ :=
  ∑ t : Fin T, periodLoad x t

/-- The maximum active configuration size `max(π)` in a packing (`def:max`, `main.tex:204-207`),
equal to `0` when the packing is identically zero. -/
@[expose] def packingMax {P K : ℕ} (π : Packing P K) : ℕ :=
  Finset.univ.sup fun p : Fin P ↦ if ∃ k : Fin K, 0 < π p k then p.val + 1 else 0

/-- Twice the `λ`-scale weight of a single `q`-resource: `2` if `q > 2λ/3` (big), `1` if
`λ/3 < q ≤ 2λ/3` (medium), and `0` if `q ≤ λ/3` (small) (`eq:scale`, `main.tex:211-217`). -/
@[expose] def scaleWeight (lam q : ℕ) : ℕ :=
  if 2 * lam < 3 * q then 2 else if lam < 3 * q then 1 else 0

/-- Twice the `λ`-scale of a packing, represented as an exact natural number. -/
@[expose] def twiceScale (lam : ℕ) {P K : ℕ} (π : Packing P K) : ℕ :=
  ∑ k : Fin K, ∑ p : Fin P, scaleWeight lam (p.val + 1) * π p k

/-- The half-integer `λ`-scale `scale_λ(π)` of a packing (`eq:scale`, `main.tex:214`). -/
@[expose] def packingScale (lam : ℕ) {P K : ℕ} (π : Packing P K) : ℚ :=
  (twiceScale lam π : ℚ) / 2

/-! ### Basic properties of makespan, volume, maximum, and scale -/

/-- Two schedules whose period-aggregated counts match `π` have associated packing `π`. -/
theorem associatedPacking_eq_of_sum {P K T : ℕ} (x : Schedule P K T) (π : Packing P K)
    (h : ∀ p k, ∑ t : Fin T, x p k t = π p k) : associatedPacking x = π :=
  funext fun p ↦ funext fun k ↦ h p k

/-- Period load expressed as a single sum over job-configuration pairs. -/
theorem periodLoad_eq_sum_product {P K T : ℕ} (x : Schedule P K T) (t : Fin T) :
    periodLoad x t =
      ∑ kp ∈ (Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin P)),
        (kp.2.val + 1) * x kp.2 kp.1 t := by
  rw [periodLoad, Finset.sum_product]

/-- Packing volume summed with configurations on the outside. -/
theorem packingVolume_eq_sum_swap {P K : ℕ} (π : Packing P K) :
    packingVolume π = ∑ p : Fin P, ∑ k : Fin K, (p.val + 1) * π p k :=
  Finset.sum_comm

/-- Packing volume of a single-job packing (`K = 1`). -/
theorem packingVolume_fin_one {P : ℕ} (π : Packing P 1) :
    packingVolume π = ∑ p : Fin P, (p.val + 1) * π p 0 :=
  Fin.sum_univ_one _

/-- Adding `j` copies of `(q, k)` increases `packingVolume` by `(q + 1) · j`. -/
theorem packingVolume_single_add {P K : ℕ} (π : Packing P K) (q : Fin P) (k : Fin K) (j : ℕ) :
    packingVolume (fun p' k' ↦ if p' = q ∧ k' = k then π p' k' + j else π p' k') =
      packingVolume π + (q.val + 1) * j := by
  simp only [packingVolume]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hother : ∑ k' ∈ Finset.univ.erase k, ∑ p' : Fin P,
      (p'.val + 1) * (if p' = q ∧ k' = k then π p' k' + j else π p' k') =
      ∑ k' ∈ Finset.univ.erase k, ∑ p' : Fin P, (p'.val + 1) * π p' k' := by
    refine Finset.sum_congr rfl fun k' hk' ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
    simp [(Finset.mem_erase.mp hk').1]
  rw [hother, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  have hother_p : ∑ p' ∈ Finset.univ.erase q,
      (p'.val + 1) * (if p' = q ∧ k = k then π p' k + j else π p' k) =
      ∑ p' ∈ Finset.univ.erase q, (p'.val + 1) * π p' k := by
    refine Finset.sum_congr rfl fun p' hp' ↦ ?_
    simp [(Finset.mem_erase.mp hp').1]
  rw [hother_p]
  simp only [and_self, ↓reduceIte, mul_add]
  omega

/-- Big configurations (`3p > 2λ`) have scale weight `2`. -/
theorem scaleWeight_eq_two {lam p : ℕ} (h : 2 * lam < 3 * p) : scaleWeight lam p = 2 := by
  simp [scaleWeight, h]

/-- Medium configurations (`λ < 3p ≤ 2λ`) have scale weight `1`. -/
theorem scaleWeight_eq_one {lam p : ℕ} (h1 : lam < 3 * p) (h2 : 3 * p ≤ 2 * lam) :
    scaleWeight lam p = 1 := by
  have hnot : ¬ 2 * lam < 3 * p := by omega
  simp [scaleWeight, hnot, h1]

/-- Small configurations (`3p ≤ λ`) have scale weight `0`. -/
theorem scaleWeight_eq_zero {lam p : ℕ} (h : 3 * p ≤ lam) : scaleWeight lam p = 0 := by
  have h1 : ¬ 2 * lam < 3 * p := by omega
  have h2 : ¬ lam < 3 * p := by omega
  simp [scaleWeight, h1, h2]

/-- Twice-scale summed with configurations on the outside. -/
theorem twiceScale_eq_sum_swap (lam : ℕ) {P K : ℕ} (π : Packing P K) :
    twiceScale lam π = ∑ p : Fin P, ∑ k : Fin K, scaleWeight lam (p.val + 1) * π p k :=
  Finset.sum_comm

/-- If every entry has zero weighted scale contribution, then `twiceScale lam π = 0`. -/
theorem twiceScale_eq_zero_of_forall (lam : ℕ) {P K : ℕ} (π : Packing P K)
    (h : ∀ p k, scaleWeight lam (p.val + 1) * π p k = 0) : twiceScale lam π = 0 :=
  Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun p _ ↦ h p k

/-- Adding `j` copies of `(q, k)` increases `twiceScale lam` by `scaleWeight lam (q + 1) · j`. -/
theorem twiceScale_single_add (lam : ℕ) {P K : ℕ} (π : Packing P K) (q : Fin P) (k : Fin K)
    (j : ℕ) :
    twiceScale lam (fun p' k' ↦ if p' = q ∧ k' = k then π p' k' + j else π p' k') =
      twiceScale lam π + scaleWeight lam (q.val + 1) * j := by
  simp only [twiceScale]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hother : ∑ k' ∈ Finset.univ.erase k, ∑ p' : Fin P,
      scaleWeight lam (p'.val + 1) * (if p' = q ∧ k' = k then π p' k' + j else π p' k') =
      ∑ k' ∈ Finset.univ.erase k, ∑ p' : Fin P, scaleWeight lam (p'.val + 1) * π p' k' := by
    refine Finset.sum_congr rfl fun k' hk' ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
    simp [(Finset.mem_erase.mp hk').1]
  rw [hother, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  have hother_p : ∑ p' ∈ Finset.univ.erase q,
      scaleWeight lam (p'.val + 1) * (if p' = q ∧ k = k then π p' k + j else π p' k) =
      ∑ p' ∈ Finset.univ.erase q, scaleWeight lam (p'.val + 1) * π p' k := by
    refine Finset.sum_congr rfl fun p' hp' ↦ ?_
    simp [(Finset.mem_erase.mp hp').1]
  rw [hother_p]
  simp only [and_self, ↓reduceIte, mul_add]
  omega

/-- Computing `packingScale` from a known value of `twiceScale`. -/
theorem packingScale_eq_of_twiceScale {lam P K : ℕ} {π : Packing P K} {n : ℕ}
    (h : twiceScale lam π = n) : packingScale lam π = (n : ℚ) / 2 := by
  simp [packingScale, h]

/-- Every period load is bounded by the schedule makespan. -/
theorem periodLoad_le_scheduleMakespan {P K T : ℕ} (x : Schedule P K T) (t : Fin T) :
    periodLoad x t ≤ scheduleMakespan x :=
  Finset.le_sup (Finset.mem_univ t)

/-- A schedule has makespan at most `H` if and only if every period load is at most `H`. -/
theorem scheduleMakespan_le_iff {P K T : ℕ} (x : Schedule P K T) {H : ℕ} :
    scheduleMakespan x ≤ H ↔ ∀ t : Fin T, periodLoad x t ≤ H := by
  simp [scheduleMakespan]

/-- When `T > 0`, some period attains the schedule makespan. -/
theorem exists_periodLoad_eq_scheduleMakespan {P K T : ℕ} (hT : 0 < T) (x : Schedule P K T) :
    ∃ t : Fin T, periodLoad x t = scheduleMakespan x := by
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup Finset.univ hne (periodLoad x)
  exact ⟨t, ht.symm⟩

/-- The volume of a schedule equals the volume of its associated packing (`def:volume`). -/
theorem scheduleVolume_eq_packingVolume {P K T : ℕ} (x : Schedule P K T) :
    scheduleVolume x = packingVolume (associatedPacking x) := by
  simp only [scheduleVolume, periodLoad, packingVolume, associatedPacking]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]

/-- The volume of a schedule's associated packing is at most `T · H`. -/
theorem packingVolume_associatedPacking_le {P K T : ℕ} (x : Schedule P K T) :
    packingVolume (associatedPacking x) ≤ T * scheduleMakespan x := by
  rw [← scheduleVolume_eq_packingVolume, scheduleVolume]
  calc ∑ t : Fin T, periodLoad x t
      ≤ ∑ _t : Fin T, scheduleMakespan x :=
        Finset.sum_le_sum fun t _ ↦ periodLoad_le_scheduleMakespan x t
    _ = T * scheduleMakespan x := by simp

/-- The volume of the zero packing is `0`. -/
@[simp] theorem packingVolume_zero (P K : ℕ) :
    packingVolume (fun (_ : Fin P) (_ : Fin K) ↦ 0) = 0 := by
  simp [packingVolume]

/-- `max(π) ≤ B` if and only if no configuration of size `> B` is used in `π`. -/
theorem packingMax_le_iff {P K : ℕ} (π : Packing P K) {B : ℕ} :
    packingMax π ≤ B ↔ ∀ (p : Fin P) (k : Fin K), B < p.val + 1 → π p k = 0 := by
  simp only [packingMax, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h p k hp
    specialize h p
    by_contra hne
    have hpos : ∃ k' : Fin K, 0 < π p k' := ⟨k, Nat.pos_of_ne_zero hne⟩
    rw [ite_eq_left hpos] at h
    omega
  · intro h p
    split_ifs with hex
    · obtain ⟨k, hk⟩ := hex
      by_contra hgt
      exact hk.ne' (h p k (Nat.lt_of_not_ge hgt))
    · exact Nat.zero_le B

/-- Every packing has maximum active configuration at most `P`. -/
theorem packingMax_le_P {P K : ℕ} (π : Packing P K) : packingMax π ≤ P :=
  (packingMax_le_iff π).mpr fun p _ hp ↦ absurd hp (by omega)

/-- Every active configuration in the associated packing of `x` has size at most the makespan. -/
theorem packingMax_associatedPacking_le {P K T : ℕ} (x : Schedule P K T) :
    packingMax (associatedPacking x) ≤ scheduleMakespan x := by
  rw [packingMax_le_iff]
  intro p k hp
  by_contra hne
  have hpos : 0 < ∑ t : Fin T, x p k t := Nat.pos_of_ne_zero hne
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have h1 : p.val + 1 ≤ (p.val + 1) * x p k t :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ht)
  have h2 : (p.val + 1) * x p k t ≤ ∑ p' : Fin P, (p'.val + 1) * x p' k t :=
    Finset.single_le_sum (f := fun p' : Fin P ↦ (p'.val + 1) * x p' k t)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
  have h3 : ∑ p' : Fin P, (p'.val + 1) * x p' k t ≤ periodLoad x t :=
    Finset.single_le_sum (f := fun k' : Fin K ↦ ∑ p' : Fin P, (p'.val + 1) * x p' k' t)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  have h4 := periodLoad_le_scheduleMakespan x t
  omega

/-- Twice-scale is zero for the zero packing. -/
@[simp] theorem twiceScale_zero (lam P K : ℕ) :
    twiceScale lam (fun (_ : Fin P) (_ : Fin K) ↦ 0) = 0 := by
  simp [twiceScale]

/-- Rational characterization of `packingScale` matching Equation `eq:scale` (`main.tex:214`). -/
theorem packingScale_eq (lam : ℕ) {P K : ℕ} (π : Packing P K) :
    packingScale lam π =
      (∑ k : Fin K, ∑ p ∈ Finset.univ.filter (fun p : Fin P ↦
          (2 * lam : ℚ) / 3 < (p.val + 1 : ℚ)), (π p k : ℚ)) +
      (1 / 2 : ℚ) * ∑ k : Fin K, ∑ p ∈ Finset.univ.filter (fun p : Fin P ↦
          (lam : ℚ) / 3 < (p.val + 1 : ℚ) ∧ (p.val + 1 : ℚ) ≤ (2 * lam : ℚ) / 3),
        (π p k : ℚ) := by
  simp only [packingScale, twiceScale, Nat.cast_sum, Nat.cast_mul, Finset.sum_div,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hbig : (2 * (lam : ℚ)) / 3 < (p.val + 1 : ℚ) ↔ 2 * lam < 3 * (p.val + 1) := by
    rw [← Nat.cast_lt (α := ℚ)]
    push_cast
    constructor <;> intro h <;> linarith
  have hmed : (lam : ℚ) / 3 < (p.val + 1 : ℚ) ↔ lam < 3 * (p.val + 1) := by
    rw [← Nat.cast_lt (α := ℚ)]
    push_cast
    constructor <;> intro h <;> linarith
  have hle : (p.val + 1 : ℚ) ≤ (2 * (lam : ℚ)) / 3 ↔ 3 * (p.val + 1) ≤ 2 * lam := by
    rw [← Nat.cast_le (α := ℚ)]
    push_cast
    constructor <;> intro h <;> linarith
  simp only [scaleWeight, hbig, hmed, hle]
  by_cases h1 : 2 * lam < 3 * (p.val + 1)
  · have h2 : ¬ 3 * (p.val + 1) ≤ 2 * lam := by omega
    simp [h1, h2]
  · have h2 : 3 * (p.val + 1) ≤ 2 * lam := by omega
    by_cases h3 : lam < 3 * (p.val + 1)
    · simp [h1, h2, h3]
      ring
    · simp [h1, h3]

/-- Inequality comparison between `packingScale` and a natural bound `τ`. -/
theorem packingScale_le_nat_iff (lam : ℕ) {P K : ℕ} (π : Packing P K) (tau : ℕ) :
    packingScale lam π ≤ (tau : ℚ) ↔ twiceScale lam π ≤ 2 * tau := by
  simp only [packingScale, div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
  have h : (tau : ℚ) * 2 = ((2 * tau : ℕ) : ℚ) := by push_cast; ring
  rw [h, Nat.cast_le]

/-- Each single period of load at most `H` contributes at most `2` to `twiceScale H`
(`main.tex:219,502`). -/
private theorem singlePeriod_twiceScale_le {P K : ℕ} (y : Packing P K) {H : ℕ}
    (hload : packingVolume y ≤ H) : twiceScale H y ≤ 2 := by
  have hbound : ∀ p : Fin P,
      scaleWeight H (p.val + 1) * (2 * H + 1) ≤ 6 * (p.val + 1) := by
    intro p
    simp only [scaleWeight]
    split_ifs <;> omega
  have hsum : twiceScale H y * (2 * H + 1) ≤ 6 * packingVolume y := by
    simp only [twiceScale, packingVolume, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun p _ ↦ ?_
    have hp := hbound p
    calc scaleWeight H (p.val + 1) * y p k * (2 * H + 1)
        = (scaleWeight H (p.val + 1) * (2 * H + 1)) * y p k := by ring
      _ ≤ (6 * (p.val + 1)) * y p k := Nat.mul_le_mul_right _ hp
      _ = 6 * ((p.val + 1) * y p k) := by ring
  nlinarith

/-- Any schedule with makespan `H` has associated packing with `twiceScale H ≤ 2T`
(`main.tex:219,502`). -/
theorem twiceScale_associatedPacking_le {P K T : ℕ} (x : Schedule P K T) :
    twiceScale (scheduleMakespan x) (associatedPacking x) ≤ 2 * T := by
  have hsplit : twiceScale (scheduleMakespan x) (associatedPacking x) =
      ∑ t : Fin T, twiceScale (scheduleMakespan x) (fun p k ↦ x p k t) := by
    simp only [twiceScale, associatedPacking]
    calc ∑ k : Fin K, ∑ p : Fin P,
            scaleWeight (scheduleMakespan x) (p.val + 1) * ∑ t : Fin T, x p k t
        = ∑ k : Fin K, ∑ p : Fin P, ∑ t : Fin T,
            scaleWeight (scheduleMakespan x) (p.val + 1) * x p k t := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ k : Fin K, ∑ t : Fin T, ∑ p : Fin P,
            scaleWeight (scheduleMakespan x) (p.val + 1) * x p k t := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ t : Fin T, ∑ k : Fin K, ∑ p : Fin P,
            scaleWeight (scheduleMakespan x) (p.val + 1) * x p k t := Finset.sum_comm
  rw [hsplit]
  calc ∑ t : Fin T, twiceScale (scheduleMakespan x) (fun p k ↦ x p k t)
      ≤ ∑ _t : Fin T, 2 :=
        Finset.sum_le_sum fun t _ ↦
          singlePeriod_twiceScale_le (fun p k ↦ x p k t) (periodLoad_le_scheduleMakespan x t)
    _ = 2 * T := by simp [mul_comm]

/-- Any schedule with makespan `H` has associated packing with `scale_H(π) ≤ T`
(`main.tex:219,502`). -/
theorem packingScale_associatedPacking_le {P K T : ℕ} (x : Schedule P K T) :
    packingScale (scheduleMakespan x) (associatedPacking x) ≤ (T : ℚ) :=
  (packingScale_le_nat_iff _ _ _).mpr (twiceScale_associatedPacking_le x)

/-! ### Feasibility and optimality for `Multi_Bot` and `Multi_Bot_1P` -/

/-- A packing satisfies all demands of `inst` (`ILP2.1`, `main.tex:310,471`). -/
@[expose] def PackingSatisfiesDemands (inst : MultiBotInstance)
    (π : Packing inst.P inst.K) : Prop :=
  ∀ k : Fin inst.K, inst.demand k ≤ ∑ p : Fin inst.P, inst.cap p k * π p k

/-- A schedule is feasible for `Multi_Bot` (`ILP1`, `main.tex:163`). -/
@[expose] def ScheduleFeasible (inst : MultiBotInstance)
    (x : Schedule inst.P inst.K inst.T) : Prop :=
  ∀ k : Fin inst.K, inst.demand k ≤
    ∑ t : Fin inst.T, ∑ p : Fin inst.P, inst.cap p k * x p k t

/-- Feasibility of a schedule depends only on its associated packing. -/
theorem scheduleFeasible_iff_associatedPacking (inst : MultiBotInstance)
    (x : Schedule inst.P inst.K inst.T) :
    ScheduleFeasible inst x ↔ PackingSatisfiesDemands inst (associatedPacking x) := by
  simp only [ScheduleFeasible, PackingSatisfiesDemands, associatedPacking]
  refine forall_congr' fun k ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- Every `Multi_Bot` instance admits at least one feasible schedule (putting all required
resources in period `0`). -/
theorem exists_feasible_schedule (inst : MultiBotInstance) :
    ∃ x : Schedule inst.P inst.K inst.T, ScheduleFeasible inst x := by
  classical
  let pPos : Fin inst.K → Fin inst.P := fun k ↦ (inst.exists_pos_cap k).choose
  have hpPos : ∀ k, 0 < inst.cap (pPos k) k := fun k ↦ (inst.exists_pos_cap k).choose_spec
  let t0 : Fin inst.T := ⟨0, inst.hT⟩
  refine ⟨fun p k t ↦ if t = t0 ∧ p = pPos k then inst.demand k else 0, ?_⟩
  intro k
  calc inst.demand k
      ≤ inst.cap (pPos k) k * inst.demand k := Nat.le_mul_of_pos_left _ (hpPos k)
    _ = ∑ p : Fin inst.P, inst.cap p k * (if t0 = t0 ∧ p = pPos k then inst.demand k else 0) := by
        simp [Finset.sum_ite_eq']
    _ ≤ ∑ t : Fin inst.T, ∑ p : Fin inst.P,
          inst.cap p k * (if t = t0 ∧ p = pPos k then inst.demand k else 0) :=
        Finset.single_le_sum
          (f := fun t : Fin inst.T ↦ ∑ p : Fin inst.P,
            inst.cap p k * (if t = t0 ∧ p = pPos k then inst.demand k else 0))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t0)

private theorem exists_feasible_makespan (inst : MultiBotInstance) :
    ∃ H : ℕ, ∃ x : Schedule inst.P inst.K inst.T,
      ScheduleFeasible inst x ∧ scheduleMakespan x = H := by
  obtain ⟨x, hx⟩ := exists_feasible_schedule inst
  exact ⟨scheduleMakespan x, x, hx, rfl⟩

/-- The optimal makespan `H*` of a `Multi_Bot` instance (`main.tex:189`). -/
noncomputable def optH (inst : MultiBotInstance) : ℕ :=
  let _ := Classical.decPred fun H : ℕ ↦
    ∃ x : Schedule inst.P inst.K inst.T, ScheduleFeasible inst x ∧ scheduleMakespan x = H
  Nat.find (exists_feasible_makespan inst)

/-- Predicate that a schedule `x` is an optimal solution `x*` of `Multi_Bot` (`main.tex:190`). -/
@[expose] def IsOptSchedule (inst : MultiBotInstance)
    (x : Schedule inst.P inst.K inst.T) : Prop :=
  ScheduleFeasible inst x ∧ scheduleMakespan x = optH inst

/-- Every feasible schedule has makespan at least `H*`. -/
theorem optH_le (inst : MultiBotInstance) {x : Schedule inst.P inst.K inst.T}
    (hx : ScheduleFeasible inst x) : optH inst ≤ scheduleMakespan x := by
  classical
  exact Nat.find_min' (exists_feasible_makespan inst) ⟨x, hx, rfl⟩

/-- Every `Multi_Bot` instance has an optimal schedule `x*` attaining `H*`. -/
theorem exists_optSchedule (inst : MultiBotInstance) :
    ∃ x : Schedule inst.P inst.K inst.T, IsOptSchedule inst x := by
  classical
  exact Nat.find_spec (exists_feasible_makespan inst)

/-- Feasibility for the bounded single-period problem `Multi_Bot_1P[λ, τ]`
(`pb:multibot1`, `main.tex:462-478`). -/
@[expose] def MultiBot1PFeasible (inst : MultiBotInstance) (lam tau : ℕ)
    (π : Packing inst.P inst.K) : Prop :=
  PackingSatisfiesDemands inst π ∧
    packingVolume π ≤ lam * tau ∧
    packingMax π ≤ lam ∧
    packingScale lam π ≤ (tau : ℚ)

/-- Optimality (minimum volume) for `Multi_Bot_1P[λ, τ]` (`pb:multibot1`, `main.tex:468-476`). -/
@[expose] def IsOptMultiBot1P (inst : MultiBotInstance) (lam tau : ℕ)
    (π : Packing inst.P inst.K) : Prop :=
  MultiBot1PFeasible inst lam tau π ∧
    ∀ π' : Packing inst.P inst.K, MultiBot1PFeasible inst lam tau π' →
      packingVolume π ≤ packingVolume π'

/-- Optimality (minimum volume) for the unlimited single-period problem `Multi_Bot_1P`
(`main.tex:446-447`). -/
@[expose] def IsOptMultiBot1PUnlim (inst : MultiBotInstance)
    (π : Packing inst.P inst.K) : Prop :=
  PackingSatisfiesDemands inst π ∧
    ∀ π' : Packing inst.P inst.K, PackingSatisfiesDemands inst π' →
      packingVolume π ≤ packingVolume π'

/-- Every `Multi_Bot` instance admits an optimal packing for `Multi_Bot_1P`. -/
theorem exists_optMultiBot1PUnlim (inst : MultiBotInstance) :
    ∃ π : Packing inst.P inst.K, IsOptMultiBot1PUnlim inst π := by
  classical
  have hex : ∃ V : ℕ, ∃ π : Packing inst.P inst.K,
      PackingSatisfiesDemands inst π ∧ packingVolume π = V := by
    obtain ⟨x, hx⟩ := exists_feasible_schedule inst
    exact ⟨packingVolume (associatedPacking x), associatedPacking x,
      (scheduleFeasible_iff_associatedPacking inst x).mp hx, rfl⟩
  obtain ⟨π, hπ, hvol⟩ := Nat.find_spec hex
  refine ⟨π, hπ, fun π' hπ' ↦ ?_⟩
  rw [hvol]
  exact Nat.find_min' hex ⟨π', hπ', rfl⟩

/-! ### Identical-Machines Scheduling (`pb:ims`) via `Cslib.Algorithms.Lean.Scheduling` -/

/-- An instance of Identical-Machines Scheduling (`IMS`, `pb:ims`, `main.tex:239-252`) with `n`
items of nonnegative integer sizes and `m ≥ 1` identical boxes/machines. -/
structure IMSInstance where
  /-- Number of items `n`. -/
  n : ℕ
  /-- Number of identical boxes/machines `m ≥ 1`. -/
  m : ℕ
  /-- Positivity of `m`. -/
  hm : 0 < m
  /-- Item sizes `s_i`. -/
  size : Fin n → ℕ

/-- Volume of an `IMS` instance: total size of its items (`main.tex:259`). -/
@[expose] def imsVolume (J : IMSInstance) : ℕ :=
  ∑ i : Fin J.n, J.size i

/-- Maximum item size of an `IMS` instance (`main.tex:260`), or `0` if empty. -/
@[expose] def imsMax (J : IMSInstance) : ℕ :=
  Finset.univ.sup J.size

/-- Machine load in `IMS`, reusing `Cslib.Algorithms.Lean.Scheduling.load`. -/
@[expose] def imsLoad (J : IMSInstance) (σ : Fin J.n → Fin J.m) (b : Fin J.m) : ℕ :=
  Cslib.Algorithms.Lean.Scheduling.load J.size σ b

/-- Makespan of an `IMS` assignment, reusing `Cslib.Algorithms.Lean.Scheduling.makespan`. -/
@[expose] def imsMakespan (J : IMSInstance) (σ : Fin J.n → Fin J.m) : ℕ :=
  let _ : NeZero J.m := ⟨J.hm.ne'⟩
  Cslib.Algorithms.Lean.Scheduling.makespan J.size σ

/-- Optimal makespan of an `IMS` instance, via `Cslib.Algorithms.Lean.Scheduling.optMakespan`. -/
noncomputable def imsOptMakespan (J : IMSInstance) : ℕ :=
  let _ : NeZero J.m := ⟨J.hm.ne'⟩
  Cslib.Algorithms.Lean.Scheduling.optMakespan J.m J.size

/-- Graham's `LPT-first` assignment for an `IMS` instance, reusing
`Cslib.Algorithms.Lean.Scheduling.lptSchedule`. -/
@[expose] def imsLptSchedule (J : IMSInstance) : Fin J.n → Fin J.m :=
  let _ : NeZero J.m := ⟨J.hm.ne'⟩
  Cslib.Algorithms.Lean.Scheduling.lptSchedule J.size

/-- `imsLoad` as a filtered sum of assigned item sizes. -/
theorem imsLoad_eq_sum_filter (J : IMSInstance) (σ : Fin J.n → Fin J.m) (b : Fin J.m) :
    imsLoad J σ b = ∑ i : Fin J.n with σ i = b, J.size i := by
  simp [imsLoad, Cslib.Algorithms.Lean.Scheduling.load_def]

/-- Every machine load in `IMS` is bounded by the makespan. -/
theorem imsLoad_le_imsMakespan (J : IMSInstance) (σ : Fin J.n → Fin J.m) (b : Fin J.m) :
    imsLoad J σ b ≤ imsMakespan J σ := by
  let _ : NeZero J.m := ⟨J.hm.ne'⟩
  exact Cslib.Algorithms.Lean.Scheduling.load_le_makespan J.size σ b

/-- An `IMS` makespan is at most `B` iff every machine load is at most `B`. -/
theorem imsMakespan_le_iff (J : IMSInstance) (σ : Fin J.n → Fin J.m) {B : ℕ} :
    imsMakespan J σ ≤ B ↔ ∀ b : Fin J.m, imsLoad J σ b ≤ B := by
  let _ : NeZero J.m := ⟨J.hm.ne'⟩
  exact Cslib.Algorithms.Lean.Scheduling.makespan_le_iff J.size σ

/-- The makespan of `imsLptSchedule` equals the list-scheduling makespan in LPT order. -/
theorem imsMakespan_imsLptSchedule (J : IMSInstance) :
    let _ : NeZero J.m := ⟨J.hm.ne'⟩
    imsMakespan J (imsLptSchedule J) =
      Cslib.Algorithms.Lean.Scheduling.makespan
        (J.size ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size)
        (Cslib.Algorithms.Lean.Scheduling.listSchedule (m := J.m)
          (J.size ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size)) := by
  let _ : NeZero J.m := ⟨J.hm.ne'⟩
  exact Cslib.Algorithms.Lean.Scheduling.makespan_lptSchedule J.size

/-- Graham's `4/3`-approximation theorem for `LPT-first` on `IMS` (`main.tex:263`), recalled
directly from `Cslib.Algorithms.Lean.Scheduling.makespan_lptSchedule_le`. -/
theorem ims_lpt_four_thirds (J : IMSInstance) :
    (imsMakespan J (imsLptSchedule J) : ℚ) ≤ (4 / 3 : ℚ) * (imsOptMakespan J : ℚ) := by
  let _ : NeZero J.m := ⟨J.hm.ne'⟩
  let qSize : Fin J.n → ℚ := fun i ↦ (J.size i : ℚ)
  have hcast_load : ∀ (σ : Fin J.n → Fin J.m) (b : Fin J.m),
      Cslib.Algorithms.Lean.Scheduling.load qSize σ b =
        ((Cslib.Algorithms.Lean.Scheduling.load J.size σ b : ℕ) : ℚ) := by
    intro σ b
    simp [Cslib.Algorithms.Lean.Scheduling.load_def, qSize]
  have hcast_makespan : ∀ σ : Fin J.n → Fin J.m,
      Cslib.Algorithms.Lean.Scheduling.makespan qSize σ =
        ((Cslib.Algorithms.Lean.Scheduling.makespan J.size σ : ℕ) : ℚ) := by
    intro σ
    refine le_antisymm ?_ ?_
    · rw [Cslib.Algorithms.Lean.Scheduling.makespan_le_iff]
      intro i
      rw [hcast_load]
      exact Nat.cast_le.mpr (Cslib.Algorithms.Lean.Scheduling.load_le_makespan J.size σ i)
    · rw [Cslib.Algorithms.Lean.Scheduling.makespan_def]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (Cslib.Algorithms.Lean.Scheduling.load J.size σ)
      rw [hi, ← hcast_load]
      exact Cslib.Algorithms.Lean.Scheduling.load_le_makespan qSize σ i
  have hcast_opt : Cslib.Algorithms.Lean.Scheduling.optMakespan J.m qSize =
      ((Cslib.Algorithms.Lean.Scheduling.optMakespan J.m J.size : ℕ) : ℚ) := by
    obtain ⟨σ₁, hσ₁⟩ := Cslib.Algorithms.Lean.Scheduling.exists_makespan_eq_optMakespan J.m J.size
    obtain ⟨σ₂, hσ₂⟩ := Cslib.Algorithms.Lean.Scheduling.exists_makespan_eq_optMakespan J.m qSize
    refine le_antisymm ?_ ?_
    · rw [← hσ₁, ← hcast_makespan]
      exact Cslib.Algorithms.Lean.Scheduling.optMakespan_le qSize σ₁
    · rw [← hσ₂, hcast_makespan]
      exact Nat.cast_le.mpr (Cslib.Algorithms.Lean.Scheduling.optMakespan_le J.size σ₂)
  have hanti : Antitone (qSize ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) := by
    intro a b hab
    exact Nat.cast_le.mpr (Cslib.Algorithms.Lean.Scheduling.antitone_comp_lptOrder J.size hab)
  let σLpt : Fin J.n → Fin J.m :=
    Cslib.Algorithms.Lean.Scheduling.listSchedule (m := J.m)
      (J.size ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size)
  have hlist : Cslib.Algorithms.Lean.Scheduling.IsListSchedule
      (qSize ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) σLpt := by
    rw [Cslib.Algorithms.Lean.Scheduling.isListSchedule_iff]
    intro j i
    have h := (Cslib.Algorithms.Lean.Scheduling.isListSchedule_listSchedule
      (m := J.m) (J.size ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size)).prefixLoad_le j i
    have hpre : ∀ k b, Cslib.Algorithms.Lean.Scheduling.prefixLoad
        (qSize ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) σLpt k b =
        ((Cslib.Algorithms.Lean.Scheduling.prefixLoad
          (J.size ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) σLpt k b : ℕ) : ℚ) := by
      intro k b
      simp [Cslib.Algorithms.Lean.Scheduling.prefixLoad_def, qSize]
    rw [hpre, hpre]
    exact Nat.cast_le.mpr h
  have hbound := hlist.makespan_le_optMakespan_of_antitone (fun _ ↦ Nat.cast_nonneg _) hanti
  rw [Cslib.Algorithms.Lean.Scheduling.optMakespan_comp_perm] at hbound
  have hmk : (imsMakespan J (imsLptSchedule J) : ℚ) =
      Cslib.Algorithms.Lean.Scheduling.makespan
        (qSize ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) σLpt := by
    have hcomp :
        Cslib.Algorithms.Lean.Scheduling.makespan
          (qSize ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) σLpt =
        ((Cslib.Algorithms.Lean.Scheduling.makespan
          (J.size ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) σLpt : ℕ) : ℚ) := by
      refine le_antisymm ?_ ?_
      · rw [Cslib.Algorithms.Lean.Scheduling.makespan_le_iff]
        intro i
        have hl : Cslib.Algorithms.Lean.Scheduling.load
            (qSize ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) σLpt i =
            ((Cslib.Algorithms.Lean.Scheduling.load
              (J.size ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) σLpt i : ℕ) : ℚ) := by
          simp [Cslib.Algorithms.Lean.Scheduling.load_def, qSize]
        rw [hl]
        exact Nat.cast_le.mpr (Cslib.Algorithms.Lean.Scheduling.load_le_makespan _ σLpt i)
      · rw [Cslib.Algorithms.Lean.Scheduling.makespan_def]
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (Cslib.Algorithms.Lean.Scheduling.load
            (J.size ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) σLpt)
        rw [hi]
        have hl : Cslib.Algorithms.Lean.Scheduling.load
            (qSize ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) σLpt i =
            ((Cslib.Algorithms.Lean.Scheduling.load
              (J.size ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) σLpt i : ℕ) : ℚ) := by
          simp [Cslib.Algorithms.Lean.Scheduling.load_def, qSize]
        rw [← hl]
        exact Cslib.Algorithms.Lean.Scheduling.load_le_makespan _ σLpt i
    rw [hcomp, imsMakespan, imsLptSchedule, Cslib.Algorithms.Lean.Scheduling.makespan_lptSchedule]
  rw [hmk]
  have hopt_nonneg : (0 : ℚ) ≤ Cslib.Algorithms.Lean.Scheduling.optMakespan J.m qSize := by
    obtain ⟨σ, hσ⟩ := Cslib.Algorithms.Lean.Scheduling.exists_makespan_eq_optMakespan J.m qSize
    rw [← hσ, hcast_makespan]
    exact Nat.cast_nonneg _
  have hm_pos : (0 : ℚ) < (3 * J.m : ℚ) := by
    have : (0 : ℚ) < (J.m : ℚ) := Nat.cast_pos.mpr J.hm
    linarith
  have hcoeff : (4 / 3 - 1 / (3 * (J.m : ℚ))) ≤ (4 / 3 : ℚ) := by
    have : (0 : ℚ) ≤ 1 / (3 * (J.m : ℚ)) := by positivity
    linarith
  calc Cslib.Algorithms.Lean.Scheduling.makespan
        (qSize ∘ Cslib.Algorithms.Lean.Scheduling.lptOrder J.size) σLpt
      ≤ (4 / 3 - 1 / (3 * (J.m : ℚ))) * Cslib.Algorithms.Lean.Scheduling.optMakespan J.m qSize :=
        hbound
    _ ≤ (4 / 3 : ℚ) * Cslib.Algorithms.Lean.Scheduling.optMakespan J.m qSize :=
        mul_le_mul_of_nonneg_right hcoeff hopt_nonneg
    _ = (4 / 3 : ℚ) * (imsOptMakespan J : ℚ) := by rw [hcast_opt, imsOptMakespan]

/-! ### Optimal configurations (`def:optim_config`) and Lemma 1 (`le:optim_config`) -/

/-- Compare two configurations for job type `k`, returning the one with higher efficiency
`c_{p,k} / (p.val + 1)`. -/
private def betterConfig (inst : MultiBotInstance) (k : Fin inst.K)
    (best p : Fin inst.P) : Fin inst.P :=
  if inst.cap best k * (p.val + 1) < inst.cap p k * (best.val + 1) then p else best

private theorem betterConfig_spec (inst : MultiBotInstance) (k : Fin inst.K)
    (best p : Fin inst.P) :
    inst.cap best k * ((betterConfig inst k best p).val + 1) ≤
      inst.cap (betterConfig inst k best p) k * (best.val + 1) ∧
    inst.cap p k * ((betterConfig inst k best p).val + 1) ≤
      inst.cap (betterConfig inst k best p) k * (p.val + 1) := by
  unfold betterConfig
  split_ifs with h
  · exact ⟨Nat.le_of_lt h, le_rfl⟩
  · exact ⟨le_rfl, Nat.le_of_not_lt h⟩

private theorem foldl_betterConfig_ge (inst : MultiBotInstance) (k : Fin inst.K)
    (l : List (Fin inst.P)) (init : Fin inst.P) :
    (inst.cap init k * ((l.foldl (betterConfig inst k) init).val + 1) ≤
      inst.cap (l.foldl (betterConfig inst k) init) k * (init.val + 1)) ∧
    ∀ p ∈ l, inst.cap p k * ((l.foldl (betterConfig inst k) init).val + 1) ≤
      inst.cap (l.foldl (betterConfig inst k) init) k * (p.val + 1) := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ hp ↦ (List.not_mem_nil hp).elim⟩
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hstep := betterConfig_spec inst k init a
    obtain ⟨h1, h2⟩ := ih (betterConfig inst k init a)
    set res := l.foldl (betterConfig inst k) (betterConfig inst k init a)
    have htrans : ∀ u v : Fin inst.P,
        inst.cap u k * (v.val + 1) ≤ inst.cap v k * (u.val + 1) →
        inst.cap v k * (res.val + 1) ≤ inst.cap res k * (v.val + 1) →
        inst.cap u k * (res.val + 1) ≤ inst.cap res k * (u.val + 1) := by
      intro u v huv hvr
      have hv_pos : 0 < v.val + 1 := Nat.succ_pos _
      have hmul : inst.cap u k * (res.val + 1) * (v.val + 1) ≤
          inst.cap res k * (u.val + 1) * (v.val + 1) := by
        calc inst.cap u k * (res.val + 1) * (v.val + 1)
            = (inst.cap u k * (v.val + 1)) * (res.val + 1) := by ring
          _ ≤ (inst.cap v k * (u.val + 1)) * (res.val + 1) :=
              Nat.mul_le_mul_right _ huv
          _ = (inst.cap v k * (res.val + 1)) * (u.val + 1) := by ring
          _ ≤ (inst.cap res k * (v.val + 1)) * (u.val + 1) :=
              Nat.mul_le_mul_right _ hvr
          _ = inst.cap res k * (u.val + 1) * (v.val + 1) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hv_pos
    refine ⟨htrans init _ hstep.1 h1, ?_⟩
    rintro p (rfl | hp)
    · exact htrans p _ hstep.2 h1
    · exact h2 p hp

/-- The optimal configuration `p₀(k) = argmax_{p ∈ P} c_{p,k} / p` for job type `k`
(`def:optim_config`, `main.tex:278-282`). -/
@[expose] def optConfig (inst : MultiBotInstance) (k : Fin inst.K) : Fin inst.P :=
  (List.finRange inst.P).foldl
    (fun best p ↦ if inst.cap best k * (p.val + 1) < inst.cap p k * (best.val + 1) then p else best)
    ⟨0, inst.hP⟩

/-- Cross-multiplied optimality property of `optConfig inst k`:
`c_{p,k} · p₀(k) ≤ c_{p₀(k),k} · p`. -/
theorem optConfig_spec (inst : MultiBotInstance) (k : Fin inst.K) (p : Fin inst.P) :
    inst.cap p k * ((optConfig inst k).val + 1) ≤
      inst.cap (optConfig inst k) k * (p.val + 1) :=
  (foldl_betterConfig_ge inst k (List.finRange inst.P) ⟨0, inst.hP⟩).2 p (List.mem_finRange p)

/-- Rational efficiency optimality of `optConfig inst k` (`def:optim_config`). -/
theorem optConfig_ratio_ge (inst : MultiBotInstance) (k : Fin inst.K) (p : Fin inst.P) :
    (inst.cap p k : ℚ) / (p.val + 1 : ℚ) ≤
      (inst.cap (optConfig inst k) k : ℚ) / ((optConfig inst k).val + 1 : ℚ) := by
  have hp : (0 : ℚ) < (p.val + 1 : ℚ) := by positivity
  have hp0 : (0 : ℚ) < ((optConfig inst k).val + 1 : ℚ) := by positivity
  rw [div_le_div_iff₀ hp hp0]
  exact_mod_cast optConfig_spec inst k p

/-- The optimal configuration for every job type has strictly positive capacity. -/
theorem cap_optConfig_pos (inst : MultiBotInstance) (k : Fin inst.K) :
    0 < inst.cap (optConfig inst k) k := by
  obtain ⟨p, hp⟩ := inst.exists_pos_cap k
  have hspec := optConfig_spec inst k p
  have hpos : 0 < inst.cap p k * ((optConfig inst k).val + 1) :=
    Nat.mul_pos hp (Nat.succ_pos _)
  by_contra hzero
  have hz : inst.cap (optConfig inst k) k = 0 := by omega
  rw [hz, zero_mul] at hspec
  omega

/-- Replace multiples of `p₀(k)` of each non-optimal configuration by `p₀(k)`-resources,
preserving every period load while not decreasing production. -/
private def normalizeSchedule (inst : MultiBotInstance)
    (x : Schedule inst.P inst.K inst.T) : Schedule inst.P inst.K inst.T :=
  fun p k t ↦
    if p = optConfig inst k then
      x p k t + ∑ p' ∈ Finset.univ.erase (optConfig inst k),
        (p'.val + 1) * (x p' k t / ((optConfig inst k).val + 1))
    else
      x p k t % ((optConfig inst k).val + 1)

private theorem periodLoad_normalizeSchedule (inst : MultiBotInstance)
    (x : Schedule inst.P inst.K inst.T) (t : Fin inst.T) :
    periodLoad (normalizeSchedule inst x) t = periodLoad x t := by
  simp only [periodLoad]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set p0 := optConfig inst k
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
  have hnon : ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * normalizeSchedule inst x p k t =
      ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * (x p k t % (p0.val + 1)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp [normalizeSchedule, (Finset.mem_erase.mp hp).1, p0]
  have hopt : (p0.val + 1) * normalizeSchedule inst x p0 k t =
      (p0.val + 1) * x p0 k t +
        ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * ((p0.val + 1) * (x p k t / (p0.val + 1))) := by
    simp only [normalizeSchedule, ite_true, p0, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hopt, hnon, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← mul_add, Nat.div_add_mod]

private theorem scheduleFeasible_normalizeSchedule (inst : MultiBotInstance)
    {x : Schedule inst.P inst.K inst.T} (hx : ScheduleFeasible inst x) :
    ScheduleFeasible inst (normalizeSchedule inst x) := by
  intro k
  refine (hx k).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  set p0 := optConfig inst k
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
  have hnon : ∑ p ∈ Finset.univ.erase p0, inst.cap p k * normalizeSchedule inst x p k t =
      ∑ p ∈ Finset.univ.erase p0, inst.cap p k * (x p k t % (p0.val + 1)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp [normalizeSchedule, (Finset.mem_erase.mp hp).1, p0]
  have hopt : inst.cap p0 k * normalizeSchedule inst x p0 k t =
      inst.cap p0 k * x p0 k t +
        ∑ p ∈ Finset.univ.erase p0,
          inst.cap p0 k * ((p.val + 1) * (x p k t / (p0.val + 1))) := by
    simp only [normalizeSchedule, ite_true, p0, mul_add, Finset.mul_sum]
  rw [hopt, hnon, add_assoc, ← Finset.sum_add_distrib]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun p _ ↦ ?_) _
  have hdiv := Nat.div_add_mod (x p k t) (p0.val + 1)
  have hspec := optConfig_spec inst k p
  calc inst.cap p k * x p k t
      = inst.cap p k * ((p0.val + 1) * (x p k t / (p0.val + 1)) + x p k t % (p0.val + 1)) := by
        rw [hdiv]
    _ = (inst.cap p k * (p0.val + 1)) * (x p k t / (p0.val + 1)) +
          inst.cap p k * (x p k t % (p0.val + 1)) := by ring
    _ ≤ (inst.cap p0 k * (p.val + 1)) * (x p k t / (p0.val + 1)) +
          inst.cap p k * (x p k t % (p0.val + 1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hspec) _
    _ = inst.cap p0 k * ((p.val + 1) * (x p k t / (p0.val + 1))) +
          inst.cap p k * (x p k t % (p0.val + 1)) := by ring

/-- **Lemma 1 (`le:optim_config`, `main.tex:286-293`)**: There exists an optimal schedule `x*`
for `Multi_Bot` such that for every job type `k`, every configuration `p ≠ p₀(k)`, and every
period `t`, `x*_{p,k,t} ≤ p₀(k) ≤ P` (in fact strictly `< p₀(k)`). -/
theorem exists_optSchedule_nonOpt_le (inst : MultiBotInstance) :
    ∃ x : Schedule inst.P inst.K inst.T, IsOptSchedule inst x ∧
      ∀ (k : Fin inst.K) (p : Fin inst.P) (t : Fin inst.T), p ≠ optConfig inst k →
        x p k t ≤ (optConfig inst k).val + 1 ∧ (optConfig inst k).val + 1 ≤ inst.P := by
  obtain ⟨x, hxFeas, hxOpt⟩ := exists_optSchedule inst
  refine ⟨normalizeSchedule inst x, ⟨scheduleFeasible_normalizeSchedule inst hxFeas, ?_⟩, ?_⟩
  · have hmk : scheduleMakespan (normalizeSchedule inst x) = scheduleMakespan x :=
      Finset.sup_congr rfl fun t _ ↦ periodLoad_normalizeSchedule inst x t
    rw [hmk, hxOpt]
  · intro k p t hp
    simp only [normalizeSchedule, ite_eq_right hp]
    exact ⟨(Nat.mod_lt _ (Nat.succ_pos _)).le, (optConfig inst k).isLt⟩

/-- Single-period specialization of Lemma 1 (`le:optim_config`, used in Section 5.3,
`main.tex:704`): there exists an optimal packing for `Multi_Bot_1P` with
`x_{p,k} < p₀(k) ≤ P` for every `p ≠ p₀(k)`. -/
theorem exists_optPacking_nonOpt_lt (inst : MultiBotInstance) :
    ∃ π : Packing inst.P inst.K, IsOptMultiBot1PUnlim inst π ∧
      ∀ (k : Fin inst.K) (p : Fin inst.P), p ≠ optConfig inst k →
        π p k < (optConfig inst k).val + 1 := by
  obtain ⟨π, hπFeas, hπOpt⟩ := exists_optMultiBot1PUnlim inst
  let inst1 : MultiBotInstance :=
    { inst with T := 1, hT := Nat.one_pos }
  let x : Schedule inst1.P inst1.K inst1.T := fun p k _ ↦ π p k
  have hxFeas : ScheduleFeasible inst1 x := by
    intro k
    simpa [x] using hπFeas k
  let x' := normalizeSchedule inst1 x
  let π' : Packing inst.P inst.K := fun p k ↦ x' p k ⟨0, Nat.one_pos⟩
  have hvol : packingVolume π' = packingVolume π := by
    have := periodLoad_normalizeSchedule inst1 x ⟨0, Nat.one_pos⟩
    simpa [periodLoad, packingVolume, π', x', x] using this
  have hfeas' : PackingSatisfiesDemands inst π' := by
    intro k
    have := scheduleFeasible_normalizeSchedule inst1 hxFeas k
    simpa [π', x', inst1] using this
  refine ⟨π', ⟨hfeas', fun π'' hπ'' ↦ hvol.symm ▸ hπOpt π'' hπ''⟩, ?_⟩
  intro k p hp
  have hopt_eq : optConfig inst1 k = optConfig inst k := rfl
  simp only [π', x', normalizeSchedule, hopt_eq, ite_eq_right hp]
  exact Nat.mod_lt _ (Nat.succ_pos _)

end Papers.arxiv_2401_00419
