module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Wagner, Frauke Liers, "Quantum
   Subroutines in Branch-Price-and-Cut for Vehicle Routing", arXiv:2412.15665,
   https://arxiv.org/abs/2412.15665, DOI: https://doi.org/10.1109/TQE.2026.3688001. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15665.Cvrp
public import Papers.arxiv_2412_15665.Qubo
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TSP and CPCTSP Pricing QUBO Model Definitions

This module formalizes the TSP QUBO model (`eq:TSP`), integer-demand CVRP GCD scaling
(`main.tex:615-623`), the bounded binary capacity encoding (`main.tex:637-641, 651`), and the
CPCTSP pricing QUBO model (`eq:qubo_costfunction_cpctsp`, `main.tex:625-661`) from Section 4 of
Friedrich Wagner and Frauke Liers, *Quantum Subroutines in Branch-Price-and-Cut for Vehicle
Routing* (`arXiv:2412.15665`).

## Main definitions

* `tspC1`, `tspC2`, and `tspCost`: QUBO formulation of the TSP (`eq:TSP`, `main.tex:603`).
* `IntCvrpInstance`: CVRP instance with positive integer demands and capacity, supporting GCD
  scaling (`demandGcd`, `scaledCapacity`, `scaledDemand`, `minScaledDemand`, `main.tex:616-621`).
* `capNumBits`, `capWeight`, and `capEncode`: bounded binary capacity encoding
  (`main.tex:637-641, 651`).
* `extPrice`, `modDist`, and `padX`: modified distances `t̃_{uv}` and boundary-padded route
  indicators (`main.tex:626-630`).
* `cpctspC1`, `cpctspC2`, and `cpctspCost`: CPCTSP pricing QUBO cost function
  (`eq:qubo_costfunction_cpctsp`, `main.tex:644-652`).

## Main results

* `tsp_penalty_sufficient`: penalty sufficiency `P > T_n` for the TSP QUBO model
  (`main.tex:610`).
* `IntCvrpInstance.scaled_feasible_iff`: dividing capacity and demands by `g = gcd(K, D)` leaves
  route feasibility invariant (`main.tex:620`).
* `capEncode_le` and `exists_capEncode_eq`: the bounded binary encoding covers exactly
  `{0, 1, …, B}` using `⌈log₂(B + 1)⌉` bits.
* `cpctspC1_eq_padded_sum` and `cpctspC2_eq_zero_iff`: boundary-padded sum identity and
  feasibility characterization for the CPCTSP QUBO model.
-/

public section

namespace Papers.arxiv_2412_15665

/-! ### TSP QUBO model (`eq:TSP`, `main.tex:596-611`) -/

/-- Tour-length term of the TSP QUBO model (`eq:TSP`, `main.tex:603`) for `n` vertices and
nonnegative distances `t`. -/
def tspC1 (n : ℕ) (t : Fin n → Fin n → ℝ) (x : Fin n → Fin n → Bool) : ℝ :=
  if hn : 0 < n then
    ∑ u : Fin n, ∑ v : Fin n, t u v *
      ∑ i : Fin n, bitVal (x u i) * bitVal (x v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)
  else 0

/-- Feasibility penalty term of the TSP QUBO model (`eq:TSP`, `main.tex:603`, with the intended
`(1 - ∑ x)^2` grouping described in `main.tex:607-609`). -/
def tspC2 (n : ℕ) (x : Fin n → Fin n → Bool) : ℝ :=
  ∑ v : Fin n, (1 - ∑ i : Fin n, bitVal (x v i)) ^ 2 +
    ∑ i : Fin n, (1 - ∑ v : Fin n, bitVal (x v i)) ^ 2

/-- Full TSP QUBO cost function `C^TSP(x) = C^TSP_1(x) + P · C^TSP_2(x)` (`eq:TSP`). -/
def tspCost (n : ℕ) (t : Fin n → Fin n → ℝ) (P : ℝ) (x : Fin n → Fin n → Bool) : ℝ :=
  tspC1 n t x + P * tspC2 n x

theorem tspC1_eq (n : ℕ) (t : Fin n → Fin n → ℝ) (x : Fin n → Fin n → Bool) :
    tspC1 n t x = if hn : 0 < n then
      ∑ u : Fin n, ∑ v : Fin n, t u v *
        ∑ i : Fin n, bitVal (x u i) * bitVal (x v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩)
      else 0 := by rfl

theorem tspC2_eq (n : ℕ) (x : Fin n → Fin n → Bool) :
    tspC2 n x = ∑ v : Fin n, (1 - ∑ i : Fin n, bitVal (x v i)) ^ 2 +
      ∑ i : Fin n, (1 - ∑ v : Fin n, bitVal (x v i)) ^ 2 := by rfl

theorem tspCost_eq (n : ℕ) (t : Fin n → Fin n → ℝ) (P : ℝ) (x : Fin n → Fin n → Bool) :
    tspCost n t P x = tspC1 n t x + P * tspC2 n x := by rfl

theorem tspC1_nonneg {n : ℕ} {t : Fin n → Fin n → ℝ} (ht : ∀ u v, 0 ≤ t u v)
    (x : Fin n → Fin n → Bool) : 0 ≤ tspC1 n t x := by
  unfold tspC1
  split_ifs with hn
  · exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (ht u v) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (bitVal_nonneg _) (bitVal_nonneg _))
  · exact le_rfl

theorem tspC2_nonneg (n : ℕ) (x : Fin n → Fin n → Bool) : 0 ≤ tspC2 n x := by
  unfold tspC2
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem tspC2_ge_one_of_pos {n : ℕ} {x : Fin n → Fin n → Bool} (hpos : 0 < tspC2 n x) :
    1 ≤ tspC2 n x := by
  have hint : ∃ k : ℤ, tspC2 n x = (k : ℝ) := by
    refine ⟨∑ v : Fin n, (1 - ∑ i : Fin n, ((x v i).toNat : ℤ)) ^ 2 +
        ∑ i : Fin n, (1 - ∑ v : Fin n, ((x v i).toNat : ℤ)) ^ 2, ?_⟩
    unfold tspC2
    simp only [Int.cast_add, Int.cast_sum, Int.cast_pow, Int.cast_sub, Int.cast_one,
      Int.cast_natCast, bitVal_eq_natCast]
  rcases hint with ⟨k, hk⟩
  rw [hk] at hpos ⊢
  have hkpos : (0 : ℤ) < k := by exact_mod_cast hpos
  have hkge : (1 : ℤ) ≤ k := by omega
  exact_mod_cast hkge

/-- Penalty sufficiency for the TSP QUBO model (`main.tex:610`): if `t ≥ 0` and `P` exceeds an
upper bound `B` on feasible tour lengths (such as the sum `T_n` of the `n` largest distances), then
every infeasible binary vector has strictly larger cost than every feasible tour. -/
theorem tsp_penalty_sufficient {n : ℕ} {t : Fin n → Fin n → ℝ} (ht : ∀ u v, 0 ≤ t u v)
    {B P : ℝ} (hP : B < P) {x x' : Fin n → Fin n → Bool}
    (hfeas : tspC2 n x = 0) (hleB : tspC1 n t x ≤ B) (hinf : 0 < tspC2 n x') :
    tspCost n t P x < tspCost n t P x' := by
  have hge1 : 1 ≤ tspC2 n x' := tspC2_ge_one_of_pos hinf
  have h1 : 0 ≤ tspC1 n t x' := tspC1_nonneg ht x'
  have hB0 : 0 ≤ B := le_trans (tspC1_nonneg ht x) hleB
  unfold tspCost
  rw [hfeas, mul_zero, add_zero]
  nlinarith

/-! ### Integer-demand CVRP instances and GCD scaling (`main.tex:615-623`) -/

/-- A CVRP instance with positive integer customer demands and integer vehicle capacity, as used
in the GCD-scaled CPCTSP QUBO formulation (`main.tex:615-621`). -/
@[ext]
structure IntCvrpInstance (n : ℕ) where
  /-- Metric distance function `t : V⁰ × V⁰ → ℝ≥0`. -/
  dist : Option (Fin n) → Option (Fin n) → ℝ
  /-- Distances are nonnegative. -/
  dist_nonneg : ∀ u v, 0 ≤ dist u v
  /-- Distance from any vertex to itself is zero. -/
  dist_self : ∀ u, dist u u = 0
  /-- Distance is symmetric. -/
  dist_symm : ∀ u v, dist u v = dist v u
  /-- Distance satisfies the triangle inequality. -/
  dist_triangle : ∀ u v w, dist u w ≤ dist u v + dist v w
  /-- Distinct vertices have positive distance. -/
  eq_of_dist_eq_zero : ∀ u v, dist u v = 0 → u = v
  /-- Positive integer customer demands `d_i ∈ ℕ`. -/
  demandNat : Fin n → ℕ
  /-- Every customer demand is positive. -/
  demandNat_pos : ∀ i, 0 < demandNat i
  /-- Positive integer vehicle capacity `K ∈ ℕ`. -/
  capacityNat : ℕ
  /-- Vehicle capacity is positive. -/
  capacityNat_pos : 0 < capacityNat

namespace IntCvrpInstance

variable {n : ℕ} (inst : IntCvrpInstance n)

/-- Underlying real-valued `CvrpInstance`. -/
def toCvrp : CvrpInstance n where
  dist := inst.dist
  dist_nonneg := inst.dist_nonneg
  dist_self := inst.dist_self
  dist_symm := inst.dist_symm
  dist_triangle := inst.dist_triangle
  eq_of_dist_eq_zero := inst.eq_of_dist_eq_zero
  demand i := (inst.demandNat i : ℝ)
  demand_pos i := Nat.cast_pos.mpr (inst.demandNat_pos i)
  capacity := (inst.capacityNat : ℝ)
  capacity_pos := Nat.cast_pos.mpr inst.capacityNat_pos

@[simp]
theorem toCvrp_dist (u v : Option (Fin n)) : inst.toCvrp.dist u v = inst.dist u v := by rfl

@[simp]
theorem toCvrp_demand (i : Fin n) : inst.toCvrp.demand i = (inst.demandNat i : ℝ) := by rfl

@[simp]
theorem toCvrp_capacity : inst.toCvrp.capacity = (inst.capacityNat : ℝ) := by rfl

/-- Greatest common divisor `g = gcd(K, D)` of capacity and all customer demands
(`main.tex:616`). -/
def demandGcd : ℕ :=
  Finset.univ.fold Nat.gcd inst.capacityNat inst.demandNat

theorem demandGcd_dvd_capacity : inst.demandGcd ∣ inst.capacityNat := by
  unfold demandGcd
  have hfold : ∀ s : Finset (Fin n), s.fold Nat.gcd inst.capacityNat inst.demandNat ∣
      inst.capacityNat := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact dvd_trans (Nat.gcd_dvd_right _ _) ih
  exact hfold Finset.univ

theorem demandGcd_dvd_demand (i : Fin n) : inst.demandGcd ∣ inst.demandNat i := by
  unfold demandGcd
  have hfold : ∀ s : Finset (Fin n), i ∈ s →
      s.fold Nat.gcd inst.capacityNat inst.demandNat ∣ inst.demandNat i := by
    intro s hs
    induction s using Finset.induction with
    | empty => simp at hs
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hs with rfl | his
      · exact Nat.gcd_dvd_left _ _
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih his)
  exact hfold Finset.univ (Finset.mem_univ i)

theorem demandGcd_pos : 0 < inst.demandGcd :=
  Nat.pos_of_dvd_of_pos inst.demandGcd_dvd_capacity inst.capacityNat_pos

/-- Scaled integer capacity `K̃ = K / g` (`main.tex:618`). -/
def scaledCapacity : ℕ := inst.capacityNat / inst.demandGcd

/-- Scaled integer customer demand `d̃_i = d_i / g` (`main.tex:618`). -/
def scaledDemand (i : Fin n) : ℕ := inst.demandNat i / inst.demandGcd

theorem scaledCapacity_eq : inst.scaledCapacity = inst.capacityNat / inst.demandGcd := by rfl

theorem scaledDemand_eq (i : Fin n) : inst.scaledDemand i = inst.demandNat i / inst.demandGcd := by
  rfl

theorem scaledCapacity_mul_gcd : inst.scaledCapacity * inst.demandGcd = inst.capacityNat :=
  Nat.div_mul_cancel inst.demandGcd_dvd_capacity

theorem scaledDemand_mul_gcd (i : Fin n) :
    inst.scaledDemand i * inst.demandGcd = inst.demandNat i :=
  Nat.div_mul_cancel (inst.demandGcd_dvd_demand i)

theorem scaledCapacity_pos : 0 < inst.scaledCapacity := by
  have hmul := inst.scaledCapacity_mul_gcd
  have hpos := inst.capacityNat_pos
  by_contra h0
  have heq : inst.scaledCapacity = 0 := by omega
  rw [heq, zero_mul] at hmul
  omega

theorem scaledDemand_pos (i : Fin n) : 0 < inst.scaledDemand i := by
  have hmul := inst.scaledDemand_mul_gcd i
  have hpos := inst.demandNat_pos i
  by_contra h0
  have heq : inst.scaledDemand i = 0 := by omega
  rw [heq, zero_mul] at hmul
  omega

theorem scaledCapacity_le : inst.scaledCapacity ≤ inst.capacityNat :=
  Nat.div_le_self _ _

/-- GCD-scaled integer CVRP instance `(V⁰, t, D̃, K̃)` (`main.tex:620`). -/
def scaled : IntCvrpInstance n where
  dist := inst.dist
  dist_nonneg := inst.dist_nonneg
  dist_self := inst.dist_self
  dist_symm := inst.dist_symm
  dist_triangle := inst.dist_triangle
  eq_of_dist_eq_zero := inst.eq_of_dist_eq_zero
  demandNat := inst.scaledDemand
  demandNat_pos := inst.scaledDemand_pos
  capacityNat := inst.scaledCapacity
  capacityNat_pos := inst.scaledCapacity_pos

@[simp]
theorem scaled_demandNat (i : Fin n) : inst.scaled.demandNat i = inst.scaledDemand i := by rfl

@[simp]
theorem scaled_capacityNat : inst.scaled.capacityNat = inst.scaledCapacity := by rfl

theorem routeDemand_toCvrp_eq (r : Route n) :
    inst.toCvrp.routeDemand r = ((r.map inst.demandNat).sum : ℝ) := by
  induction r with
  | nil => simp
  | cons v vs ih =>
    rw [CvrpInstance.routeDemand_cons, ih]
    simp [toCvrp]

/-- GCD scaling invariance (`main.tex:620`): a route is capacity-feasible in `(V⁰, t, D, K)` if and
only if it is capacity-feasible in `(V⁰, t, D̃, K̃)`. -/
theorem scaled_feasible_iff (r : Route n) :
    inst.toCvrp.IsFeasibleRoute r ↔ inst.scaled.toCvrp.IsFeasibleRoute r := by
  rw [CvrpInstance.isFeasibleRoute_iff, CvrpInstance.isFeasibleRoute_iff,
    inst.routeDemand_toCvrp_eq, inst.scaled.routeDemand_toCvrp_eq]
  simp only [toCvrp_capacity, scaled_capacityNat, Nat.cast_le]
  have hsum : (r.map inst.scaledDemand).sum * inst.demandGcd = (r.map inst.demandNat).sum := by
    induction r with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, inst.scaledDemand_mul_gcd, ih]
  rw [← hsum, ← inst.scaledCapacity_mul_gcd]
  exact Nat.mul_le_mul_right_iff inst.demandGcd_pos

/-- Minimum scaled demand `d̃_min = min(D̃)` (`main.tex:621`), defined for `0 < n`. -/
def minScaledDemand (hn : 0 < n) : ℕ :=
  (Finset.univ.image inst.scaledDemand).min'
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image inst.scaledDemand)

theorem minScaledDemand_le (hn : 0 < n) (i : Fin n) :
    inst.minScaledDemand hn ≤ inst.scaledDemand i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem inst.scaledDemand (Finset.mem_univ i))

theorem minScaledDemand_pos (hn : 0 < n) : 0 < inst.minScaledDemand hn := by
  have hmem := Finset.min'_mem (Finset.univ.image inst.scaledDemand)
    ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).image inst.scaledDemand)
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  change 0 < (Finset.univ.image inst.scaledDemand).min' _
  rw [← hi]
  exact inst.scaledDemand_pos i

end IntCvrpInstance

/-! ### Bounded binary capacity encoding (`main.tex:637-641, 651`) -/

/-- Number of binary variables `M = ⌈log₂(B + 1)⌉` encoding integers in `[0, B]`
(`main.tex:638`). -/
def capNumBits (B : ℕ) : ℕ :=
  Nat.clog 2 (B + 1)

@[simp]
theorem capNumBits_zero : capNumBits 0 = 0 := by
  simp [capNumBits]

/-- Weight of the `k`-th capacity encoding variable in Eq. (17g) (`main.tex:651`): `2^k` for
`k < M - 1`, and `B + 1 - 2^(M - 1)` for `k = M - 1`. -/
def capWeight (B : ℕ) (k : Fin (capNumBits B)) : ℕ :=
  if k.val + 1 < capNumBits B then 2 ^ k.val else B + 1 - 2 ^ (capNumBits B - 1)

/-- Integer demand slack `∈ [0, B]` encoded by binary vector `w : Fin (capNumBits B) → Bool`. -/
def capEncode (B : ℕ) (w : Fin (capNumBits B) → Bool) : ℕ :=
  ∑ k : Fin (capNumBits B), capWeight B k * (w k).toNat

theorem capEncode_eq_sum (B : ℕ) (w : Fin (capNumBits B) → Bool) :
    capEncode B w = ∑ k : Fin (capNumBits B), capWeight B k * (w k).toNat := by rfl

theorem capEncode_false (B : ℕ) : capEncode B (fun _ ↦ false) = 0 := by
  unfold capEncode
  exact Finset.sum_eq_zero fun k _ ↦ by simp

private theorem sum_pow_two_fin (k : ℕ) :
    ∑ j : Fin k, (2 : ℕ) ^ j.val = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

private theorem exists_binary_repr (k : ℕ) :
    ∀ s < 2 ^ k, ∃ w : Fin k → Bool, ∑ j : Fin k, 2 ^ j.val * (w j).toNat = s := by
  induction k with
  | zero =>
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    intro s hs
    have hq : s / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    obtain ⟨w₀, hw₀⟩ := ih (s / 2) hq
    let w : Fin (k + 1) → Bool := Fin.cons (decide (s % 2 = 1)) w₀
    refine ⟨w, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
    have hmul : ∑ j : Fin k, 2 ^ (j.val + 1) * (w₀ j).toNat =
        2 * ∑ j : Fin k, 2 ^ j.val * (w₀ j).toNat := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hmul, hw₀]
    have hbit : (decide (s % 2 = 1)).toNat = s % 2 := by
      rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
    rw [hbit]
    omega

/-- The bounded binary capacity encoding never exceeds `B`. -/
theorem capEncode_le (B : ℕ) (w : Fin (capNumBits B) → Bool) : capEncode B w ≤ B := by
  unfold capEncode
  have hle_sum : ∑ k : Fin (capNumBits B), capWeight B k * (w k).toNat ≤
      ∑ k : Fin (capNumBits B), capWeight B k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    cases w k <;> simp
  refine le_trans hle_sum ?_
  by_cases hB : B = 0
  · subst hB
    have hM : capNumBits 0 = 0 := by simp [capNumBits]
    have hempty : ∀ k : Fin (capNumBits 0), False := fun k ↦ by
      have := k.isLt; omega
    rw [Finset.sum_eq_zero fun k _ ↦ (hempty k).elim]
  · have hMpos : 0 < capNumBits B := by
      unfold capNumBits
      by_contra h0
      have heq : Nat.clog 2 (B + 1) = 0 := by omega
      have hle1 : B + 1 ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by norm_num)).mp (le_of_eq heq)
      omega
    have hlt_pow : 2 ^ (capNumBits B - 1) < B + 1 := by
      by_contra hle
      push Not at hle
      have hclog : capNumBits B ≤ capNumBits B - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hMpos)
    have hsum : ∑ k : Fin (capNumBits B), capWeight B k = B := by
      have heq : ∑ k : Fin (capNumBits B), capWeight B k =
          ∑ k : Fin (m + 1), capWeight B ⟨k.val, by omega⟩ := by
        refine Finset.sum_bij (fun k _ ↦ ⟨k.val, by omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ by ext; simpa using congr_arg Fin.val h)
          (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩)
          (fun _ _ ↦ rfl)
      rw [heq, Fin.sum_univ_castSucc]
      have hpref : ∑ k : Fin m, capWeight B ⟨(Fin.castSucc k).val, by omega⟩ =
          ∑ k : Fin m, 2 ^ k.val := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        unfold capWeight
        have hlt : k.val + 1 < capNumBits B := by omega
        simp [hlt]
      have hlast : capWeight B ⟨(Fin.last m).val, by omega⟩ = B + 1 - 2 ^ m := by
        unfold capWeight
        have hnot : ¬ (m + 1 < capNumBits B) := by omega
        have hsub : capNumBits B - 1 = m := by omega
        simp [hnot, hsub]
      rw [hpref, hlast, sum_pow_two_fin m]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 2 ^ m < B + 1 := by
        have hsub : capNumBits B - 1 = m := by omega
        rwa [hsub] at hlt_pow
      omega
    exact le_of_eq hsum

/-- Completeness of the bounded binary capacity encoding: every integer `s ∈ [0, B]` is
represented by some binary vector `w : Fin (capNumBits B) → Bool`. -/
theorem exists_capEncode_eq (B : ℕ) {s : ℕ} (hs : s ≤ B) :
    ∃ w : Fin (capNumBits B) → Bool, capEncode B w = s := by
  by_cases hB : B = 0
  · subst hB
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨fun _ ↦ false, capEncode_false 0⟩
  · have hMpos : 0 < capNumBits B := by
      unfold capNumBits
      by_contra h0
      have heq : Nat.clog 2 (B + 1) = 0 := by omega
      have hle1 : B + 1 ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by norm_num)).mp (le_of_eq heq)
      omega
    have hlt_pow : 2 ^ (capNumBits B - 1) < B + 1 := by
      by_contra hle
      push Not at hle
      have hclog : capNumBits B ≤ capNumBits B - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    have hle_pow : B + 1 ≤ 2 ^ capNumBits B :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mp le_rfl
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hMpos)
    have hsub : capNumBits B - 1 = m := by omega
    have h2m_lt : 2 ^ m < B + 1 := by rwa [hsub] at hlt_pow
    have hB_le : B + 1 ≤ 2 * 2 ^ m := by
      have : 2 ^ capNumBits B = 2 * 2 ^ m := by rw [hm, pow_succ]; ring
      omega
    let W : ℕ := B + 1 - 2 ^ m
    have hW_le : W ≤ 2 ^ m := by omega
    have heval : ∀ (w₀ : Fin m → Bool) (bLast : Bool),
        let w : Fin (capNumBits B) → Bool := fun k ↦
          if hk : k.val < m then w₀ ⟨k.val, hk⟩ else bLast
        capEncode B w = (∑ j : Fin m, 2 ^ j.val * (w₀ j).toNat) + W * bLast.toNat := by
      intro w₀ bLast w
      unfold capEncode
      have hbij : ∑ k : Fin (capNumBits B), capWeight B k * (w k).toNat =
          ∑ k : Fin (m + 1), capWeight B ⟨k.val, by omega⟩ * (w ⟨k.val, by omega⟩).toNat := by
        refine Finset.sum_bij (fun k _ ↦ ⟨k.val, by omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ by ext; simpa using congr_arg Fin.val h)
          (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlt1 : j.val + 1 < capNumBits B := by omega
        have hlt2 : j.val < m := j.isLt
        simp [capWeight, w, hlt1, hlt2]
      · have hnot1 : ¬ (m + 1 < capNumBits B) := by omega
        simp [capWeight, w, hnot1, hsub, W]
    by_cases hslt : s < 2 ^ m
    · obtain ⟨w₀, hw₀⟩ := exists_binary_repr m s hslt
      refine ⟨fun k ↦ if hk : k.val < m then w₀ ⟨k.val, hk⟩ else false, ?_⟩
      rw [heval w₀ false, hw₀]
      simp
    · have hsge : 2 ^ m ≤ s := not_lt.mp hslt
      have hs'lt : s - W < 2 ^ m := by omega
      obtain ⟨w₀, hw₀⟩ := exists_binary_repr m (s - W) hs'lt
      refine ⟨fun k ↦ if hk : k.val < m then w₀ ⟨k.val, hk⟩ else true, ?_⟩
      rw [heval w₀ true, hw₀]
      simp only [Bool.toNat_true, mul_one]
      omega

theorem capNumBits_le_clog {dMin Ktilde K : ℕ} (hd : 0 < dMin) (hdle : dMin ≤ Ktilde)
    (hle : Ktilde ≤ K) :
    capNumBits (Ktilde - dMin) ≤ Nat.clog 2 K := by
  unfold capNumBits
  exact Nat.clog_mono_right 2 (by omega)

/-! ### Modified distances and CPCTSP pricing QUBO model (`eq:qubo_costfunction_cpctsp`) -/

/-- Extended price function on `V⁰ = Option (Fin n)` with depot price `π_0 = 0`. -/
def extPrice {n : ℕ} (π : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 0
  | some v => π v

@[simp]
theorem extPrice_none {n : ℕ} (π : Fin n → ℝ) : extPrice π none = 0 := by rfl

@[simp]
theorem extPrice_some {n : ℕ} (π : Fin n → ℝ) (v : Fin n) : extPrice π (some v) = π v := by rfl

/-- Modified distances `t̃_{uv}` incorporating dual customer prices (`main.tex:626-630`). -/
noncomputable def modDist {n : ℕ} (inst : CvrpInstance n) (π : Fin n → ℝ)
    (u v : Option (Fin n)) : ℝ :=
  if u = v then 0 else inst.dist u v - (extPrice π u + extPrice π v) / 2

theorem modDist_eq {n : ℕ} (inst : CvrpInstance n) (π : Fin n → ℝ) (u v : Option (Fin n)) :
    modDist inst π u v = if u = v then 0 else inst.dist u v - (extPrice π u + extPrice π v) / 2 :=
  by rfl

@[simp]
theorem modDist_self {n : ℕ} (inst : CvrpInstance n) (π : Fin n → ℝ) (u : Option (Fin n)) :
    modDist inst π u u = 0 := by
  simp [modDist]

theorem modDist_le_dist {n : ℕ} (inst : CvrpInstance n) {π : Fin n → ℝ}
    (hπ : ∀ v, 0 ≤ π v) (u v : Option (Fin n)) :
    modDist inst π u v ≤ inst.dist u v := by
  unfold modDist
  split_ifs with h
  · exact inst.dist_nonneg u v
  · have hu : 0 ≤ extPrice π u := by cases u with | none => simp | some i => exact hπ i
    have hv : 0 ≤ extPrice π v := by cases v with | none => simp | some i => exact hπ i
    linarith

theorem neg_avg_price_le_modDist {n : ℕ} (inst : CvrpInstance n) {π : Fin n → ℝ}
    (hπ : ∀ v, 0 ≤ π v) (u v : Option (Fin n)) :
    -((extPrice π u + extPrice π v) / 2) ≤ modDist inst π u v := by
  unfold modDist
  split_ifs with h
  · have hu : 0 ≤ extPrice π u := by cases u with | none => simp | some i => exact hπ i
    have hv : 0 ≤ extPrice π v := by cases v with | none => simp | some i => exact hπ i
    linarith
  · linarith [inst.dist_nonneg u v]

/-- Boundary-padded time-step assignment `x̂_{u,j}` on `j ∈ {0, 1, …, m + 1}` fixing the depot
at `j = 0` and `j = m + 1`. -/
def padX {n m : ℕ} (x : Option (Fin n) → Fin m → Bool)
    (u : Option (Fin n)) (j : Fin (m + 2)) : Bool :=
  if h0 : j.val = 0 then u.isNone
  else if hm : j.val ≤ m then x u ⟨j.val - 1, by omega⟩
  else u.isNone

theorem padX_eq {n m : ℕ} (x : Option (Fin n) → Fin m → Bool)
    (u : Option (Fin n)) (j : Fin (m + 2)) :
    padX x u j =
      if h0 : j.val = 0 then u.isNone
      else if hm : j.val ≤ m then x u ⟨j.val - 1, by omega⟩
      else u.isNone := by rfl

@[simp]
theorem padX_zero {n m : ℕ} (x : Option (Fin n) → Fin m → Bool) (u : Option (Fin n)) :
    padX x u 0 = u.isNone := by
  simp [padX]

@[simp]
theorem padX_last {n m : ℕ} (x : Option (Fin n) → Fin m → Bool) (u : Option (Fin n)) :
    padX x u (Fin.last (m + 1)) = u.isNone := by
  simp [padX]

@[simp]
theorem padX_mid {n m : ℕ} (x : Option (Fin n) → Fin m → Bool) (u : Option (Fin n)) (j : Fin m) :
    padX x u j.castSucc.succ = x u j := by
  unfold padX
  have hle : j.val + 1 ≤ m := j.isLt
  simp [hle]

/-- Objective term `C^CPCTSP_1(x)` of the pricing QUBO model (`eq:qubo_cpctsp_len`,
`eq:qubo_cpctsp_len_first`, `eq:qubo_cpctsp_len_last`, `main.tex:646-648`, with the intended
interior range `j ∈ {1, …, m - 1}` and terminal index `m`). -/
noncomputable def cpctspC1 {n : ℕ} (inst : CvrpInstance n) (m : ℕ) (π : Fin n → ℝ)
    (x : Option (Fin n) → Fin m → Bool) : ℝ :=
  (∑ j : Fin (m - 1), ∑ u : Option (Fin n), ∑ v : Option (Fin n),
    modDist inst π u v *
      bitVal (x u ⟨j.val, by omega⟩) * bitVal (x v ⟨j.val + 1, by omega⟩)) +
  (if hm : 0 < m then
    (∑ v : Fin n, modDist inst π none (some v) * bitVal (x (some v) ⟨0, hm⟩)) +
    (∑ v : Fin n, modDist inst π (some v) none * bitVal (x (some v) ⟨m - 1, by omega⟩))
  else 0)

theorem cpctspC1_eq {n : ℕ} (inst : CvrpInstance n) (m : ℕ) (π : Fin n → ℝ)
    (x : Option (Fin n) → Fin m → Bool) :
    cpctspC1 inst m π x =
      (∑ j : Fin (m - 1), ∑ u : Option (Fin n), ∑ v : Option (Fin n),
        modDist inst π u v *
          bitVal (x u ⟨j.val, by omega⟩) * bitVal (x v ⟨j.val + 1, by omega⟩)) +
      (if hm : 0 < m then
        (∑ v : Fin n, modDist inst π none (some v) * bitVal (x (some v) ⟨0, hm⟩)) +
        (∑ v : Fin n, modDist inst π (some v) none * bitVal (x (some v) ⟨m - 1, by omega⟩))
      else 0) := by rfl

/-- Equivalence of `cpctspC1` with the compact boundary-padded double sum over `j = 0, …, m`. -/
theorem cpctspC1_eq_padded_sum {n : ℕ} (inst : CvrpInstance n) (m : ℕ) (π : Fin n → ℝ)
    (x : Option (Fin n) → Fin m → Bool) :
    cpctspC1 inst m π x =
      ∑ j : Fin (m + 1), ∑ u : Option (Fin n), ∑ v : Option (Fin n),
        modDist inst π u v * bitVal (padX x u j.castSucc) * bitVal (padX x v j.succ) := by
  cases m with
  | zero =>
    unfold cpctspC1
    simp only [Nat.zero_sub, lt_self_iff_false, dite_false, add_zero]
    rw [Fin.sum_univ_zero]
    symm
    rw [Fin.sum_univ_one]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    have h0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [h0, h1, padX_zero, padX_last]
    cases u <;> cases v <;> simp
  | succ k =>
    unfold cpctspC1
    have hpos : 0 < k + 1 := Nat.succ_pos k
    simp only [Nat.add_sub_cancel, hpos, dite_true]
    rw [Fin.sum_univ_succ]
    have hfirst :
        ∑ u : Option (Fin n), ∑ v : Option (Fin n),
          modDist inst π u v * bitVal (padX x u (0 : Fin (k + 2)).castSucc) *
            bitVal (padX x v (0 : Fin (k + 2)).succ) =
        ∑ v : Fin n, modDist inst π none (some v) * bitVal (x (some v) ⟨0, hpos⟩) := by
      have h0eq : (0 : Fin (k + 2)).castSucc = (0 : Fin (k + 3)) := rfl
      have h1eq : (0 : Fin (k + 2)).succ = (0 : Fin (k + 1)).castSucc.succ := rfl
      rw [h0eq, h1eq]
      rw [Fintype.sum_option]
      have hcust : ∑ a : Fin n, ∑ v : Option (Fin n),
          modDist inst π (some a) v * bitVal (padX x (some a) 0) *
            bitVal (padX x v (0 : Fin (k + 1)).castSucc.succ) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun v _ ↦ by simp
      rw [hcust, add_zero, Fintype.sum_option, modDist_self, zero_mul, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [padX_zero, padX_mid]
      simp
    rw [hfirst]
    rw [Fin.sum_univ_castSucc]
    have hlast :
        ∑ u : Option (Fin n), ∑ v : Option (Fin n),
          modDist inst π u v * bitVal (padX x u (Fin.last k).succ.castSucc) *
            bitVal (padX x v (Fin.last k).succ.succ) =
        ∑ v : Fin n, modDist inst π (some v) none * bitVal (x (some v) ⟨k, Nat.lt_succ_self k⟩) :=
      by
        have heq1 : (Fin.last k).succ.castSucc = (Fin.last k).castSucc.succ := by ext; simp
        have heq2 : (Fin.last k).succ.succ = Fin.last (k + 2) := by ext; simp
        rw [heq1, heq2]
        have hinner : ∀ u : Option (Fin n),
            ∑ v : Option (Fin n),
              modDist inst π u v * bitVal (padX x u (Fin.last k).castSucc.succ) *
                bitVal (padX x v (Fin.last (k + 2))) =
            modDist inst π u none * bitVal (x u (Fin.last k)) := by
          intro u
          rw [Fintype.sum_option]
          have hcust : ∑ a : Fin n,
              modDist inst π u (some a) * bitVal (padX x u (Fin.last k).castSucc.succ) *
                bitVal (padX x (some a) (Fin.last (k + 2))) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by simp
          rw [hcust, add_zero]
          simp
        simp_rw [hinner]
        rw [Fintype.sum_option, modDist_self, zero_mul, zero_add]
        rfl
    rw [hlast]
    have hmid :
        ∑ j : Fin k, ∑ u : Option (Fin n), ∑ v : Option (Fin n),
          modDist inst π u v * bitVal (padX x u j.castSucc.succ.castSucc) *
            bitVal (padX x v j.castSucc.succ.succ) =
        ∑ j : Fin k, ∑ u : Option (Fin n), ∑ v : Option (Fin n),
          modDist inst π u v *
            bitVal (x u ⟨j.val, by omega⟩) * bitVal (x v ⟨j.val + 1, by omega⟩) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun v _ ↦ ?_
      have heq1 : j.castSucc.succ.castSucc = (⟨j.val, by omega⟩ : Fin (k + 1)).castSucc.succ := by
        ext; simp
      have heq2 : j.castSucc.succ.succ = (⟨j.val + 1, by omega⟩ : Fin (k + 1)).castSucc.succ := by
        ext; simp
      rw [heq1, heq2, padX_mid, padX_mid]
    rw [hmid]
    exact add_left_comm _ _ _

/-- Feasibility penalty term `C^CPCTSP_2(x, y, w)` of the pricing QUBO model (`eq:qubo_cpctsp_time`,
`eq:qubo_cpctsp_node`, `eq:qubo_cpctsp_cap`, `main.tex:649-651`). -/
def cpctspC2 {n : ℕ} (dScaled : Fin n → ℕ) (dMin B m : ℕ)
    (x : Option (Fin n) → Fin m → Bool) (y : Fin n → Bool)
    (w : Fin (capNumBits B) → Bool) : ℝ :=
  (∑ j : Fin m, (1 - ∑ v : Option (Fin n), bitVal (x v j)) ^ 2) +
  (∑ v : Fin n, (bitVal (y v) - ∑ j : Fin m, bitVal (x (some v) j)) ^ 2) +
  ((dMin : ℝ) + (capEncode B w : ℝ) - ∑ v : Fin n, (dScaled v : ℝ) * bitVal (y v)) ^ 2

theorem cpctspC2_eq {n : ℕ} (dScaled : Fin n → ℕ) (dMin B m : ℕ)
    (x : Option (Fin n) → Fin m → Bool) (y : Fin n → Bool)
    (w : Fin (capNumBits B) → Bool) :
    cpctspC2 dScaled dMin B m x y w =
      (∑ j : Fin m, (1 - ∑ v : Option (Fin n), bitVal (x v j)) ^ 2) +
      (∑ v : Fin n, (bitVal (y v) - ∑ j : Fin m, bitVal (x (some v) j)) ^ 2) +
      ((dMin : ℝ) + (capEncode B w : ℝ) - ∑ v : Fin n, (dScaled v : ℝ) * bitVal (y v)) ^ 2 := by
  rfl

/-- Full CPCTSP pricing QUBO cost function `C^CPCTSP(x, y, w) = C_1 + P · C_2`
(`eq:qubo_costfunction_cpctsp`). -/
noncomputable def cpctspCost {n : ℕ} (inst : CvrpInstance n) (dScaled : Fin n → ℕ) (dMin B m : ℕ)
    (π : Fin n → ℝ) (P : ℝ)
    (x : Option (Fin n) → Fin m → Bool) (y : Fin n → Bool)
    (w : Fin (capNumBits B) → Bool) : ℝ :=
  cpctspC1 inst m π x + P * cpctspC2 dScaled dMin B m x y w

theorem cpctspCost_eq {n : ℕ} (inst : CvrpInstance n) (dScaled : Fin n → ℕ) (dMin B m : ℕ)
    (π : Fin n → ℝ) (P : ℝ)
    (x : Option (Fin n) → Fin m → Bool) (y : Fin n → Bool)
    (w : Fin (capNumBits B) → Bool) :
    cpctspCost inst dScaled dMin B m π P x y w =
      cpctspC1 inst m π x + P * cpctspC2 dScaled dMin B m x y w := by rfl

theorem cpctspC2_nonneg {n : ℕ} (dScaled : Fin n → ℕ) (dMin B m : ℕ)
    (x : Option (Fin n) → Fin m → Bool) (y : Fin n → Bool)
    (w : Fin (capNumBits B) → Bool) :
    0 ≤ cpctspC2 dScaled dMin B m x y w := by
  unfold cpctspC2
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)

theorem cpctspC2_ge_one_of_pos {n : ℕ} {dScaled : Fin n → ℕ} {dMin B m : ℕ}
    {x : Option (Fin n) → Fin m → Bool} {y : Fin n → Bool}
    {w : Fin (capNumBits B) → Bool} (hpos : 0 < cpctspC2 dScaled dMin B m x y w) :
    1 ≤ cpctspC2 dScaled dMin B m x y w := by
  have hint : ∃ k : ℤ, cpctspC2 dScaled dMin B m x y w = (k : ℝ) := by
    refine ⟨(∑ j : Fin m, (1 - ∑ v : Option (Fin n), ((x v j).toNat : ℤ)) ^ 2) +
        (∑ v : Fin n, (((y v).toNat : ℤ) - ∑ j : Fin m, ((x (some v) j).toNat : ℤ)) ^ 2) +
        ((dMin : ℤ) + (capEncode B w : ℤ) -
          ∑ v : Fin n, (dScaled v : ℤ) * ((y v).toNat : ℤ)) ^ 2, ?_⟩
    unfold cpctspC2
    simp only [Int.cast_add, Int.cast_sum, Int.cast_pow, Int.cast_sub, Int.cast_one,
      Int.cast_mul, Int.cast_natCast, bitVal_eq_natCast]
  rcases hint with ⟨k, hk⟩
  rw [hk] at hpos ⊢
  have hkpos : (0 : ℤ) < k := by exact_mod_cast hpos
  have hkge : (1 : ℤ) ≤ k := by omega
  exact_mod_cast hkge

/-- Exact characterization of feasible CPCTSP binary vectors `C^CPCTSP_2(x, y, w) = 0`. -/
theorem cpctspC2_eq_zero_iff {n : ℕ} (dScaled : Fin n → ℕ) (dMin B m : ℕ)
    (x : Option (Fin n) → Fin m → Bool) (y : Fin n → Bool)
    (w : Fin (capNumBits B) → Bool) :
    cpctspC2 dScaled dMin B m x y w = 0 ↔
      (∀ j : Fin m, ∑ v : Option (Fin n), bitVal (x v j) = 1) ∧
      (∀ v : Fin n, ∑ j : Fin m, bitVal (x (some v) j) = bitVal (y v)) ∧
      dMin + capEncode B w = ∑ v : Fin n, dScaled v * (y v).toNat := by
  unfold cpctspC2
  have h1 : 0 ≤ ∑ j : Fin m, (1 - ∑ v : Option (Fin n), bitVal (x v j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ v : Fin n, (bitVal (y v) - ∑ j : Fin m, bitVal (x (some v) j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ((dMin : ℝ) + (capEncode B w : ℝ) -
      ∑ v : Fin n, (dScaled v : ℝ) * bitVal (y v)) ^ 2 := sq_nonneg _
  constructor
  · intro h0
    have h12 : (∑ j : Fin m, (1 - ∑ v : Option (Fin n), bitVal (x v j)) ^ 2) +
        (∑ v : Fin n, (bitVal (y v) - ∑ j : Fin m, bitVal (x (some v) j)) ^ 2) = 0 := by
      linarith
    have ha : ∑ j : Fin m, (1 - ∑ v : Option (Fin n), bitVal (x v j)) ^ 2 = 0 := by linarith
    have hb : ∑ v : Fin n, (bitVal (y v) - ∑ j : Fin m, bitVal (x (some v) j)) ^ 2 = 0 := by
      linarith
    have hc : ((dMin : ℝ) + (capEncode B w : ℝ) -
        ∑ v : Fin n, (dScaled v : ℝ) * bitVal (y v)) ^ 2 = 0 := by linarith
    refine ⟨fun j ↦ ?_, fun v ↦ ?_, ?_⟩
    · rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at ha
      have hj := sq_eq_zero_iff.mp (ha j (Finset.mem_univ j))
      linarith
    · rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hb
      have hv := sq_eq_zero_iff.mp (hb v (Finset.mem_univ v))
      linarith
    · have hceq := sq_eq_zero_iff.mp hc
      have hcast : ((dMin + capEncode B w : ℕ) : ℝ) =
          ((∑ v : Fin n, dScaled v * (y v).toNat : ℕ) : ℝ) := by
        simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ← bitVal_eq_natCast]
        linarith
      exact_mod_cast hcast
  · rintro ⟨ha, hb, hc⟩
    have hsum1 : ∑ j : Fin m, (1 - ∑ v : Option (Fin n), bitVal (x v j)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [ha j]; ring
    have hsum2 : ∑ v : Fin n, (bitVal (y v) - ∑ j : Fin m, bitVal (x (some v) j)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hb v]; ring
    have hcap : (dMin : ℝ) + (capEncode B w : ℝ) -
        ∑ v : Fin n, (dScaled v : ℝ) * bitVal (y v) = 0 := by
      have hcast : ((dMin + capEncode B w : ℕ) : ℝ) =
          ((∑ v : Fin n, dScaled v * (y v).toNat : ℕ) : ℝ) := by exact_mod_cast hc
      simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ← bitVal_eq_natCast] at hcast
      linarith
    rw [hsum1, hsum2, hcap]
    ring

end Papers.arxiv_2412_15665
