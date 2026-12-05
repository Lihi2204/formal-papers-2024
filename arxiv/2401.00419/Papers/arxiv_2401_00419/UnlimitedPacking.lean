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

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2401_00419.BoundedDP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Packing with Unlimited Scale (`Multi_Bot_1P`)

This module formalizes Section 5.3 (`subsec:opt_inf`) of Bergé, Chaikovskaia, Gayon, and Quilliot,
*Approximation algorithms for Job Scheduling with reconfigurable resources* (`arXiv:2401.00419`).

## Main definitions

* `nonOptVolBound`: `W(P) = P · P(P - 1) / 2`, the volume upper bound for non-optimal
  configurations of a single job type (`main.tex:716`).
* `IsInductivePacking`: the inductive invariant of packings `π_j` (`main.tex:719-724`).
* `piZero`: analytical base packing `π_0` using only optimal configurations (`main.tex:726-728`).
* `buildNextPacking`, `solveMultiBot1P`: the inductive step `π_j ↦ π_{j+1}` (`le:induction`)
  using the single-job restriction of `dpTable`/`dpRecover` and the repaired volume objective
  `W + p₀(k) · ⌈max(0, d_k - Table[P, 1, W, 0]) / c_{p₀(k), k}⌉`, iterated `K` times to obtain
  `π(∞) = π_K`.
* `buildNextPackingOps`, `solveMultiBot1POps`: operation counts for Lemma 4 (`O(W(P)² P)`) and
  Theorem 7 (`O(K P⁷)`).

## Main results

* `nonOptVol_le_bound`: every normalized job column has non-optimal volume at most `W(P)`.
* `buildNextPacking_spec`, `buildNextPacking_cost_isBigO`: Lemma 4 (`le:induction`,
  `main.tex:730-749`).
* `solveMultiBot1P_spec`, `solveMultiBot1P_cost_isBigO`: Theorem 7 (`th:packing_inf`,
  `main.tex:751-757`).
* `literal_eq_min_volume_suboptimal`: compiling counterexample showing that omitting the factor
  `p₀(j+1)` in Equation `eq:min_volume` (`main.tex:741`) uniquely selects a strictly suboptimal
  packing on a concrete `Multi_Bot_1P` instance.
-/

public section

namespace Papers.arxiv_2401_00419

open Finset

/-! ### Ceiling division and the non-optimal volume bound `W(P)` -/

/-- Exact integer ceiling division `⌈a / b⌉` for natural numbers (assuming `0 < b`). -/
@[expose] def natCeilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

private theorem natCeilDiv_le_iff {a b q : ℕ} (hb : 0 < b) :
    natCeilDiv a b ≤ q ↔ a ≤ b * q := by
  unfold natCeilDiv
  rw [Nat.div_le_iff_le_mul_add_pred hb]
  constructor <;> intro h
  · have : a + b - 1 = a + (b - 1) := by omega
    rw [this] at h
    nlinarith
  · have : a + b - 1 = a + (b - 1) := by omega
    rw [this]
    nlinarith

private theorem le_mul_natCeilDiv {a b : ℕ} (hb : 0 < b) :
    a ≤ b * natCeilDiv a b :=
  (natCeilDiv_le_iff hb).mp le_rfl

/-- The non-optimal volume bound `W(P) = P · (P(P - 1) / 2)` (`main.tex:716`). -/
@[expose] def nonOptVolBound (P : ℕ) : ℕ :=
  P * (P * (P - 1) / 2)

private theorem two_mul_nonOptVolBound (P : ℕ) :
    2 * nonOptVolBound P = P * P * (P - 1) := by
  unfold nonOptVolBound
  have heven : 2 ∣ P * (P - 1) := by
    cases P with
    | zero => simp
    | succ n =>
      simpa [Nat.mul_comm] using Nat.even_mul_succ_self n |>.two_dvd
  calc 2 * (P * (P * (P - 1) / 2))
      = P * (2 * (P * (P - 1) / 2)) := by ring
    _ = P * (P * (P - 1)) := by rw [Nat.mul_div_cancel' heven]
    _ = P * P * (P - 1) := by ring

private theorem two_mul_sum_fin_succ (P : ℕ) :
    2 * ∑ p : Fin P, (p.val + 1) = P * (P + 1) := by
  induction P with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, mul_add]
    rw [ih]
    ring

/-- For any single-job column `y` with `y p ≤ p₀ + 1` for all `p ≠ p₀`, its non-optimal volume is
at most `W(P) = P · P(P - 1) / 2` (`main.tex:716-717`). -/
theorem nonOptVol_le_bound {P : ℕ} (p0 : Fin P) (y : Fin P → ℕ)
    (hy : ∀ p : Fin P, p ≠ p0 → y p ≤ p0.val + 1) :
    ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * y p ≤ nonOptVolBound P := by
  have hle1 : ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * y p ≤
      (p0.val + 1) * ∑ p ∈ Finset.univ.erase p0, (p.val + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hne : p ≠ p0 := (Finset.mem_erase.mp hp).1
    calc (p.val + 1) * y p
        ≤ (p.val + 1) * (p0.val + 1) := Nat.mul_le_mul_left _ (hy p hne)
      _ = (p0.val + 1) * (p.val + 1) := mul_comm _ _
  have hsum_erase : 2 * ∑ p ∈ Finset.univ.erase p0, (p.val + 1) + 2 * (p0.val + 1) =
      P * (P + 1) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun p : Fin P ↦ p.val + 1) (Finset.mem_univ p0)
    have htot := two_mul_sum_fin_succ P
    linarith
  have h2 : 2 * ((p0.val + 1) * ∑ p ∈ Finset.univ.erase p0, (p.val + 1)) ≤
      2 * nonOptVolBound P := by
    rw [two_mul_nonOptVolBound]
    set S := ∑ p ∈ Finset.univ.erase p0, (p.val + 1)
    set q0 := p0.val + 1
    have hq0_ge : 1 ≤ q0 := Nat.succ_pos _
    have hq0_le : q0 ≤ P := p0.isLt
    -- `2 * (q0 * S) = q0 * (P * (P + 1) - 2 * q0)` and we compare directly with `P * P * (P - 1)`.
    have hqS : 2 * (q0 * S) + 2 * q0 * q0 = q0 * (P * (P + 1)) := by
      have : q0 * (2 * S + 2 * q0) = q0 * (P * (P + 1)) := congrArg (q0 * ·) hsum_erase
      linarith
    rcases P with _ | _ | _ | n
    · omega
    · have hq1 : q0 = 1 := by omega
      rw [hq1] at hqS ⊢; omega
    · have hq12 : q0 = 1 ∨ q0 = 2 := by omega
      rcases hq12 with hq | hq <;> (rw [hq] at hqS ⊢; omega)
    · -- `P = n + 3 ≥ 3`: `(P - q0) * (P^2 - P - 2*q0) ≥ 0`.
      have hfactor : q0 * ((n + 3) * (n + 4)) ≤
          (n + 3) * (n + 3) * (n + 2) + 2 * q0 * q0 := by
        have h1 : 0 ≤ ((n + 3 : ℤ) - q0) * (((n + 3 : ℤ) * (n + 2)) - 2 * q0) := by
          refine mul_nonneg (by omega) ?_
          have hqZ : (q0 : ℤ) ≤ n + 3 := by exact_mod_cast hq0_le
          nlinarith
        have hZ : (q0 : ℤ) * ((n + 3) * (n + 4)) ≤
            (n + 3) * (n + 3) * (n + 2) + 2 * q0 * q0 := by linarith
        exact_mod_cast hZ
      have hsub : n + 3 - 1 = n + 2 := by omega
      rw [hsub]
      linarith
  omega

/-! ### Single-job optimality and the inductive invariant (`main.tex:719-728`) -/

/-- Total resource volume dedicated to job type `k` in packing `π`. -/
@[expose] def jobVolume {P K : ℕ} (k : Fin K) (π : Packing P K) : ℕ :=
  ∑ p : Fin P, (p.val + 1) * π p k

/-- Packing volume is the sum of per-job volumes. -/
theorem packingVolume_eq_sum_jobVolume {P K : ℕ} (π : Packing P K) :
    packingVolume π = ∑ k : Fin K, jobVolume k π := rfl

/-- A packing column `π · k` minimizes the resources needed to satisfy demand `d_k` with all
configurations allowed. -/
@[expose] def IsOptForJob (inst : MultiBotInstance) (k : Fin inst.K)
    (π : Packing inst.P inst.K) : Prop :=
  inst.demand k ≤ jobProduction inst.cap k π ∧
    ∀ y : Fin inst.P → ℕ, inst.demand k ≤ ∑ p : Fin inst.P, inst.cap p k * y p →
      jobVolume k π ≤ ∑ p : Fin inst.P, (p.val + 1) * y p

/-- A packing column `π · k` minimizes the resources needed to satisfy demand `d_k` using only
the optimal configuration `p₀(k)` (`main.tex:723,727`). -/
@[expose] def IsOptOnlyP0ForJob (inst : MultiBotInstance) (k : Fin inst.K)
    (π : Packing inst.P inst.K) : Prop :=
  (∀ p : Fin inst.P, p ≠ optConfig inst k → π p k = 0) ∧
    π (optConfig inst k) k = natCeilDiv (inst.demand k) (inst.cap (optConfig inst k) k)

/-- Inductive invariant of the packings `π_j` (`main.tex:719-724`):
- all demands are satisfied,
- for `i < j`, job type `i` uses minimum volume across all configurations,
- for `j ≤ i`, job type `i` uses minimum volume with only `p₀(i)` allowed. -/
@[expose] def IsInductivePacking (inst : MultiBotInstance) (j : ℕ)
    (π : Packing inst.P inst.K) : Prop :=
  PackingSatisfiesDemands inst π ∧
    (∀ i : Fin inst.K, i.val < j → IsOptForJob inst i π) ∧
    (∀ i : Fin inst.K, j ≤ i.val → IsOptOnlyP0ForJob inst i π)

/-- Any packing satisfying `IsInductivePacking inst inst.K π` is an optimal solution of
`Multi_Bot_1P` (`main.tex:726`). -/
theorem isOptMultiBot1PUnlim_of_inductive (inst : MultiBotInstance)
    {π : Packing inst.P inst.K} (hπ : IsInductivePacking inst inst.K π) :
    IsOptMultiBot1PUnlim inst π := by
  refine ⟨hπ.1, fun π' hπ' ↦ ?_⟩
  rw [packingVolume_eq_sum_jobVolume, packingVolume_eq_sum_jobVolume]
  exact Finset.sum_le_sum fun k _ ↦ (hπ.2.1 k k.isLt).2 (fun p ↦ π' p k) (hπ' k)

/-- Analytical base packing `π_0` (`main.tex:726-729`): uses `⌈d_k / c_{p₀(k),k}⌉` copies of
`p₀(k)` for each job type `k` and zero for all other configurations. -/
@[expose] def piZero (inst : MultiBotInstance) : Packing inst.P inst.K :=
  fun p k ↦
    if p = optConfig inst k then
      natCeilDiv (inst.demand k) (inst.cap (optConfig inst k) k)
    else 0

/-- `π_0` satisfies the base invariant `IsInductivePacking inst 0` (`main.tex:726-729`). -/
theorem isInductivePacking_piZero (inst : MultiBotInstance) :
    IsInductivePacking inst 0 (piZero inst) := by
  refine ⟨?_, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun i _ ↦ ?_⟩
  · intro k
    have hpos := cap_optConfig_pos inst k
    calc inst.demand k
        ≤ inst.cap (optConfig inst k) k *
            natCeilDiv (inst.demand k) (inst.cap (optConfig inst k) k) := le_mul_natCeilDiv hpos
      _ = ∑ p : Fin inst.P, inst.cap p k * piZero inst p k := by
          rw [Finset.sum_eq_single (optConfig inst k)]
          · simp [piZero]
          · intro p _ hp; simp [piZero, hp]
          · intro h; exact (h (Finset.mem_univ _)).elim
  · exact ⟨fun p hp ↦ by simp [piZero, hp], by simp [piZero]⟩

/-! ### Single-job DP subproblem `J` and the inductive step `π_j ↦ π_{j+1}` (`le:induction`) -/

/-- Single-job capacities for subproblem `J` (`main.tex:735`): copies `c_{p,k}` except setting
capacity `0` for `p₀(k)`. -/
@[expose] def nonOptCap (inst : MultiBotInstance) (k : Fin inst.K) :
    Fin inst.P → Fin 1 → ℕ :=
  fun p _ ↦ if p = optConfig inst k then 0 else inst.cap p k

/-- Zero demand for the single-job subproblem `J` (`main.tex:735`). -/
@[expose] def zeroDemand1 : Fin 1 → ℕ := fun _ ↦ 0

/-- Maximum production of job type `k` achievable with non-optimal configurations of volume at most
`W`, computed via `dpTable` with `λ = 3P` (unlimited scale) and `τ = 0` (`main.tex:737-739`). -/
@[expose] def nonOptMaxProd (inst : MultiBotInstance) (k : Fin inst.K) (W : ℕ) : ℕ :=
  (dpTable (nonOptCap inst k) zeroDemand1 (3 * inst.P) inst.P ⟨0, Nat.one_pos⟩ W 0).getD 0

/-- Recovered non-optimal packing for job type `k` at volume budget `W` (`main.tex:737,748`). -/
@[expose] def nonOptBestPacking (inst : MultiBotInstance) (k : Fin inst.K) (W : ℕ) :
    Packing inst.P 1 :=
  dpRecover (nonOptCap inst k) zeroDemand1 (3 * inst.P) inst.P ⟨0, Nat.one_pos⟩ W 0

/-- Repaired total volume objective for job type `k` when non-optimal configurations use volume
budget `W`: `W + p₀(k) · ⌈max(0, d_k - Table[P, 1, W, 0]) / c_{p₀(k),k}⌉` (repairing
Equation `eq:min_volume`, `main.tex:741`). -/
@[expose] def singleJobVolScore (inst : MultiBotInstance) (k : Fin inst.K) (W : ℕ) : ℕ :=
  W + ((optConfig inst k).val + 1) *
    natCeilDiv (inst.demand k - nonOptMaxProd inst k W) (inst.cap (optConfig inst k) k)

/-- Select a volume `W* ∈ {0, ..., W(P)}` minimizing `singleJobVolScore inst k W`. -/
@[expose] def bestNonOptVol (inst : MultiBotInstance) (k : Fin inst.K) : ℕ :=
  (List.range (nonOptVolBound inst.P + 1)).foldl
    (fun best W ↦ if singleJobVolScore inst k W < singleJobVolScore inst k best then W else best)
    0

/-- Optimal single-job column for job type `k` combining the DP non-optimal packing at
`W* = bestNonOptVol inst k` with `⌈(d_k - Table[P, 1, W*, 0]) / c_{p₀(k),k}⌉` copies of `p₀(k)`
(`main.tex:746-748`). -/
@[expose] def optJobColumn (inst : MultiBotInstance) (k : Fin inst.K) (p : Fin inst.P) : ℕ :=
  let Wstar := bestNonOptVol inst k
  if p = optConfig inst k then
    natCeilDiv (inst.demand k - nonOptMaxProd inst k Wstar) (inst.cap (optConfig inst k) k)
  else
    nonOptBestPacking inst k Wstar p ⟨0, Nat.one_pos⟩

/-- Inductive step (`le:induction`, `main.tex:730-749`): given packing `π_j` and job index `k`,
replace column `k` with `optJobColumn inst k` to build `π_{j+1}`. -/
@[expose] def buildNextPacking (inst : MultiBotInstance) (k : Fin inst.K)
    (π : Packing inst.P inst.K) : Packing inst.P inst.K :=
  fun p i ↦ if i = k then optJobColumn inst k p else π p i

/-- Full `Multi_Bot_1P` solver (`th:packing_inf`, `main.tex:751-757`): starts from `π_0` and
applies `buildNextPacking` across all `K` job types to obtain `π_K = π(∞)`. -/
@[expose] def solveMultiBot1P (inst : MultiBotInstance) : Packing inst.P inst.K :=
  (List.finRange inst.K).foldl (fun π k ↦ buildNextPacking inst k π) (piZero inst)

/-! ### Correctness of `buildNextPacking` (Lemma 4) and `solveMultiBot1P` (Theorem 7) -/

private theorem scaleWeight_three_mul_P {P : ℕ} (p : Fin P) :
    scaleWeight (3 * P) (p.val + 1) = 0 :=
  scaleWeight_eq_zero (by have := p.isLt; omega)

private theorem twiceScale_three_mul_P {P K : ℕ} (π : Packing P K) :
    twiceScale (3 * P) π = 0 :=
  twiceScale_eq_zero_of_forall (3 * P) π fun p _ ↦ by rw [scaleWeight_three_mul_P p, zero_mul]

private theorem nonOptDP_spec (inst : MultiBotInstance) (k : Fin inst.K) (W : ℕ) :
    (∑ p ∈ Finset.univ.erase (optConfig inst k),
        (p.val + 1) * nonOptBestPacking inst k W p ⟨0, Nat.one_pos⟩ ≤ W) ∧
    (∑ p ∈ Finset.univ.erase (optConfig inst k),
        inst.cap p k * nonOptBestPacking inst k W p ⟨0, Nat.one_pos⟩ = nonOptMaxProd inst k W) ∧
    (∀ y : Fin inst.P → ℕ,
      (∑ p ∈ Finset.univ.erase (optConfig inst k), (p.val + 1) * y p ≤ W) →
      ∑ p ∈ Finset.univ.erase (optConfig inst k), inst.cap p k * y p ≤ nonOptMaxProd inst k W) := by
  have hmin : min inst.P (3 * inst.P) = inst.P := Nat.min_eq_left (by omega)
  have hP_le_min : inst.P ≤ min inst.P (3 * inst.P) := by rw [hmin]
  let k0 : Fin 1 := ⟨0, Nat.one_pos⟩
  have hzero_valid : PartialPackingValid (nonOptCap inst k) zeroDemand1 (3 * inst.P) inst.P
      k0 W 0 (fun _ _ ↦ 0) :=
    ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun k' hk' ↦ absurd hk' (Nat.not_lt_zero _), by simp, by simp⟩
  obtain ⟨v, hv, _⟩ := dpTable_complete (nonOptCap inst k) zeroDemand1 (3 * inst.P)
    k0 inst.P W 0 hP_le_min hzero_valid
  obtain ⟨hval, hprod, hmax⟩ :=
    (dpTable_spec (nonOptCap inst k) zeroDemand1 (3 * inst.P) hP_le_min k0 W 0).2.1 v hv
  have hget : nonOptMaxProd inst k W = v := by
    change (dpTable (nonOptCap inst k) zeroDemand1 (3 * inst.P) inst.P k0 W 0).getD 0 = v
    rw [hv]
    rfl
  rw [hget]
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ p ∈ Finset.univ.erase (optConfig inst k),
          (p.val + 1) * nonOptBestPacking inst k W p k0
        ≤ ∑ p : Fin inst.P, (p.val + 1) * nonOptBestPacking inst k W p k0 :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ ≤ packingVolume (nonOptBestPacking inst k W) :=
          Finset.single_le_sum
            (f := fun k' : Fin 1 ↦ ∑ p : Fin inst.P, (p.val + 1) * nonOptBestPacking inst k W p k')
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k0)
      _ ≤ W := hval.2.2.2.2.1
  · have h0 : nonOptCap inst k (optConfig inst k) k0 = 0 := by simp [nonOptCap]
    rw [← hprod, jobProduction_erase_of_zero h0]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hne : p ≠ optConfig inst k := (Finset.mem_erase.mp hp).1
    simp only [nonOptCap, hne, ↓reduceIte, nonOptBestPacking]
    rfl
  · intro y hyW
    let πy : Packing inst.P 1 := fun p _ ↦ if p = optConfig inst k then 0 else y p
    have hvaly : PartialPackingValid (nonOptCap inst k) zeroDemand1 (3 * inst.P) inst.P
        k0 W 0 πy := by
      refine ⟨fun _ k' hk' ↦ absurd hk' (by have := k'.isLt; omega),
        fun q hq ↦ absurd hq (not_le_of_gt q.isLt),
        fun q _ hq ↦ absurd hq (by have := q.isLt; omega),
        fun k' hk' ↦ absurd hk' (Nat.not_lt_zero _), ?_, by rw [twiceScale_three_mul_P]⟩
      rw [packingVolume_fin_one,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (optConfig inst k))]
      have h0 : πy (optConfig inst k) 0 = 0 := by simp [πy]
      rw [h0, mul_zero, zero_add]
      have hcongr : ∑ p ∈ Finset.univ.erase (optConfig inst k), (p.val + 1) * πy p 0 =
          ∑ p ∈ Finset.univ.erase (optConfig inst k), (p.val + 1) * y p := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp [πy, (Finset.mem_erase.mp hp).1]
      rw [hcongr]
      exact hyW
    have hle := hmax πy hvaly
    have hprody : jobProduction (nonOptCap inst k) k0 πy =
        ∑ p ∈ Finset.univ.erase (optConfig inst k), inst.cap p k * y p := by
      have h0 : nonOptCap inst k (optConfig inst k) k0 = 0 := by simp [nonOptCap]
      rw [jobProduction_erase_of_zero h0]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p ≠ optConfig inst k := (Finset.mem_erase.mp hp).1
      simp [nonOptCap, πy, hne]
    exact hprody ▸ hle

private theorem foldl_argMin_le {f : ℕ → ℕ} (l : List ℕ) (init : ℕ) :
    f (l.foldl (fun best x ↦ if f x < f best then x else best) init) ≤ f init ∧
      ∀ x ∈ l, f (l.foldl (fun best x ↦ if f x < f best then x else best) init) ≤ f x := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    let next := if f a < f init then a else init
    have hnext_init : f next ≤ f init := by
      dsimp only [next]; split_ifs with h <;> omega
    have hnext_a : f next ≤ f a := by
      dsimp only [next]; split_ifs with h <;> omega
    obtain ⟨h1, h2⟩ := ih next
    refine ⟨h1.trans hnext_init, ?_⟩
    rintro x (rfl | hx)
    · exact h1.trans hnext_a
    · exact h2 x hx

/-- `optJobColumn inst k` satisfies demand `d_k` with minimum resource volume across all
configurations. -/
theorem optJobColumn_isOpt (inst : MultiBotInstance) (k : Fin inst.K) :
    inst.demand k ≤ ∑ p : Fin inst.P, inst.cap p k * optJobColumn inst k p ∧
    ∀ y : Fin inst.P → ℕ, inst.demand k ≤ ∑ p : Fin inst.P, inst.cap p k * y p →
      ∑ p : Fin inst.P, (p.val + 1) * optJobColumn inst k p ≤
        ∑ p : Fin inst.P, (p.val + 1) * y p := by
  set p0 := optConfig inst k
  set Wstar := bestNonOptVol inst k
  have hdp := nonOptDP_spec inst k Wstar
  have hc0_pos : 0 < inst.cap p0 k := cap_optConfig_pos inst k
  have hvol_optCol : ∑ p : Fin inst.P, (p.val + 1) * optJobColumn inst k p ≤
      singleJobVolScore inst k Wstar := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
    have h0 : optJobColumn inst k p0 =
        natCeilDiv (inst.demand k - nonOptMaxProd inst k Wstar) (inst.cap p0 k) := by
      simp [optJobColumn, p0, Wstar]
    have hnon : ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * optJobColumn inst k p =
        ∑ p ∈ Finset.univ.erase p0,
          (p.val + 1) * nonOptBestPacking inst k Wstar p ⟨0, Nat.one_pos⟩ := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp [optJobColumn, (Finset.mem_erase.mp hp).1, p0, Wstar]
    rw [h0, hnon, singleJobVolScore, add_comm]
    exact Nat.add_le_add_right hdp.1 _
  constructor
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
    have h0 : optJobColumn inst k p0 =
        natCeilDiv (inst.demand k - nonOptMaxProd inst k Wstar) (inst.cap p0 k) := by
      simp [optJobColumn, p0, Wstar]
    have hnon : ∑ p ∈ Finset.univ.erase p0, inst.cap p k * optJobColumn inst k p =
        nonOptMaxProd inst k Wstar := by
      rw [← hdp.2.1]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p ≠ optConfig inst k := (Finset.mem_erase.mp hp).1
      simp [optJobColumn, hne, Wstar]
    rw [h0, hnon]
    have hceil := le_mul_natCeilDiv (a := inst.demand k - nonOptMaxProd inst k Wstar) hc0_pos
    omega
  · intro y hy
    -- Normalize `y` via Lemma 1's single-column exchange so `y' p < p0 + 1` for `p ≠ p0`.
    let y' : Fin inst.P → ℕ := fun p ↦
      if p = p0 then
        y p0 + ∑ p' ∈ Finset.univ.erase p0, (p'.val + 1) * (y p' / (p0.val + 1))
      else
        y p % (p0.val + 1)
    have hvol_y' : ∑ p : Fin inst.P, (p.val + 1) * y' p = ∑ p : Fin inst.P, (p.val + 1) * y p := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
      have h0 : (p0.val + 1) * y' p0 = (p0.val + 1) * y p0 +
          ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * ((p0.val + 1) * (y p / (p0.val + 1))) := by
        simp only [y', ↓reduceIte, mul_add, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
      have hnon : ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * y' p =
          ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * (y p % (p0.val + 1)) := by
        refine Finset.sum_congr rfl fun p hp ↦ by simp [y', (Finset.mem_erase.mp hp).1]
      rw [h0, hnon, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ by rw [← mul_add, Nat.div_add_mod]
    have hprod_y' : inst.demand k ≤ ∑ p : Fin inst.P, inst.cap p k * y' p := by
      refine hy.trans ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
      have h0 : inst.cap p0 k * y' p0 = inst.cap p0 k * y p0 +
          ∑ p ∈ Finset.univ.erase p0,
            inst.cap p0 k * ((p.val + 1) * (y p / (p0.val + 1))) := by
        simp only [y', ↓reduceIte, mul_add, Finset.mul_sum]
      have hnon : ∑ p ∈ Finset.univ.erase p0, inst.cap p k * y' p =
          ∑ p ∈ Finset.univ.erase p0, inst.cap p k * (y p % (p0.val + 1)) := by
        refine Finset.sum_congr rfl fun p hp ↦ by simp [y', (Finset.mem_erase.mp hp).1]
      rw [h0, hnon, add_assoc, ← Finset.sum_add_distrib]
      refine Nat.add_le_add_left (Finset.sum_le_sum fun p _ ↦ ?_) _
      have hspec := optConfig_spec inst k p
      calc inst.cap p k * y p
          = inst.cap p k * ((p0.val + 1) * (y p / (p0.val + 1)) + y p % (p0.val + 1)) := by
            rw [Nat.div_add_mod]
        _ = (inst.cap p k * (p0.val + 1)) * (y p / (p0.val + 1)) +
              inst.cap p k * (y p % (p0.val + 1)) := by ring
        _ ≤ (inst.cap p0 k * (p.val + 1)) * (y p / (p0.val + 1)) +
              inst.cap p k * (y p % (p0.val + 1)) :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hspec) _
        _ = inst.cap p0 k * ((p.val + 1) * (y p / (p0.val + 1))) +
              inst.cap p k * (y p % (p0.val + 1)) := by ring
    set W' := ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * y' p
    have hW'_le : W' ≤ nonOptVolBound inst.P :=
      nonOptVol_le_bound p0 y' fun p hp ↦ by
        simp only [y', ite_eq_right hp]
        exact (Nat.mod_lt _ (Nat.succ_pos _)).le
    have hnon_prod_le : ∑ p ∈ Finset.univ.erase p0, inst.cap p k * y' p ≤
        nonOptMaxProd inst k W' := (nonOptDP_spec inst k W').2.2 y' le_rfl
    have hrem : inst.demand k - nonOptMaxProd inst k W' ≤ inst.cap p0 k * y' p0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)] at hprod_y'
      omega
    have hq_le : natCeilDiv (inst.demand k - nonOptMaxProd inst k W') (inst.cap p0 k) ≤ y' p0 :=
      (natCeilDiv_le_iff hc0_pos).mpr hrem
    have hscore_le : singleJobVolScore inst k Wstar ≤ singleJobVolScore inst k W' :=
      (foldl_argMin_le (f := singleJobVolScore inst k) _ 0).2 W'
        (List.mem_range.mpr (Nat.lt_succ_of_le hW'_le))
    have hW'_vol : ∑ p : Fin inst.P, (p.val + 1) * y' p = W' + (p0.val + 1) * y' p0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0), add_comm]
    calc ∑ p : Fin inst.P, (p.val + 1) * optJobColumn inst k p
        ≤ singleJobVolScore inst k Wstar := hvol_optCol
      _ ≤ singleJobVolScore inst k W' := hscore_le
      _ ≤ W' + (p0.val + 1) * y' p0 :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hq_le) W'
      _ = ∑ p : Fin inst.P, (p.val + 1) * y' p := hW'_vol.symm
      _ = ∑ p : Fin inst.P, (p.val + 1) * y p := hvol_y'

/-- **Lemma 4 (`le:induction`, correctness, `main.tex:730-749`)**: Given a packing `π_j` satisfying
`IsInductivePacking inst j π_j` (with `j < K`), `buildNextPacking inst ⟨j, hj⟩ π_j` satisfies
`IsInductivePacking inst (j + 1)`. -/
theorem buildNextPacking_spec (inst : MultiBotInstance) {j : ℕ} (hj : j < inst.K)
    {π : Packing inst.P inst.K} (hπ : IsInductivePacking inst j π) :
    IsInductivePacking inst (j + 1) (buildNextPacking inst ⟨j, hj⟩ π) := by
  set k : Fin inst.K := ⟨j, hj⟩
  have hkv : k.val = j := rfl
  have hcol := optJobColumn_isOpt inst k
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = k
    · subst hi
      simpa [buildNextPacking] using hcol.1
    · simpa [buildNextPacking, hi] using hπ.1 i
  · intro i hi
    by_cases heq : i.val = j
    · have hik : i = k := Fin.ext heq
      subst hik
      refine ⟨?_, fun y hy ↦ by simpa [jobVolume, buildNextPacking] using hcol.2 y hy⟩
      rw [jobProduction_congr_col (π₂ := fun p _ ↦ optJobColumn inst k p)
        (fun p ↦ by simp [buildNextPacking])]
      exact hcol.1
    · have hne : i ≠ k := fun h ↦ heq (congrArg Fin.val h)
      have hlt : i.val < j := by omega
      have hprev := hπ.2.1 i hlt
      refine ⟨?_, fun y hy ↦ by simpa [jobVolume, buildNextPacking, hne] using hprev.2 y hy⟩
      rw [jobProduction_congr_col (π₂ := π) (fun p ↦ by simp [buildNextPacking, hne])]
      exact hprev.1
  · intro i hi
    have hne : i ≠ k := fun h ↦ by have := congrArg Fin.val h; omega
    have hge : j ≤ i.val := by omega
    have hprev := hπ.2.2 i hge
    exact ⟨fun p hp ↦ by simpa [buildNextPacking, hne] using hprev.1 p hp,
      by simpa [buildNextPacking, hne] using hprev.2⟩

/-- **Theorem 7 (`th:packing_inf`, correctness, `main.tex:751-757`)**: `solveMultiBot1P inst`
computes an optimal packing `π(∞)` for `Multi_Bot_1P`. -/
theorem solveMultiBot1P_spec (inst : MultiBotInstance) :
    IsOptMultiBot1PUnlim inst (solveMultiBot1P inst) := by
  have hinv : ∀ m (hm : m ≤ inst.K),
      IsInductivePacking inst m
        (((List.finRange inst.K).take m).foldl
          (fun π k ↦ buildNextPacking inst k π) (piZero inst)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simpa using isInductivePacking_piZero inst
    | succ m ih =>
      intro hm
      have hm_lt : m < inst.K := hm
      have htake : (List.finRange inst.K).take (m + 1) =
          (List.finRange inst.K).take m ++ [⟨m, hm_lt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hm_lt])]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact buildNextPacking_spec inst hm_lt (ih (Nat.le_of_lt hm_lt))
  have hK := hinv inst.K le_rfl
  have htakeK : (List.finRange inst.K).take inst.K = List.finRange inst.K := by
    rw [List.take_of_length_le (by simp)]
  rw [htakeK] at hK
  exact isOptMultiBot1PUnlim_of_inductive inst hK

/-! ### Exact operation counts and `CostIsBigO` bounds for Lemma 4 and Theorem 7 -/

/-- Exact arithmetic/comparison operation count for one inductive step `π_j ↦ π_{j+1}`
(`le:induction`, `main.tex:731`): single-job DP with volume bound `W(P)` and `1` scale value
(`τ = 0`), plus scanning `0 ≤ W ≤ W(P)` and recovering `π_{j+1}`. -/
@[expose] def buildNextPackingOps (P : ℕ) : ℕ :=
  let Wmax := nonOptVolBound P
  let dpOps := (Wmax + 1) + ∑ p ∈ Finset.range P, ∑ W ∈ Finset.range (Wmax + 1), (W / (p + 1) + 1)
  dpOps + (Wmax + 1) + (P + 1 + Wmax)

/-- Exact operation count of `solveMultiBot1P` (`th:packing_inf`, `main.tex:752`): analytical
initialization `O(KP)` plus `K` calls to `buildNextPacking`. -/
@[expose] def solveMultiBot1POps (K P : ℕ) : ℕ :=
  K * P + K * buildNextPackingOps P

/-- Explicit bound for Lemma 4: for `P ≥ 2`, `buildNextPackingOps P ≤ 10 * W(P)^2 * P`. -/
theorem buildNextPackingOps_le (P : ℕ) (hP : 2 ≤ P) :
    buildNextPackingOps P ≤ 10 * ((nonOptVolBound P) ^ 2 * P) := by
  unfold buildNextPackingOps
  dsimp only
  set W := nonOptVolBound P
  have hW_pos : 1 ≤ W := by
    have h2W := two_mul_nonOptVolBound P
    have : 2 ≤ P * P * (P - 1) := by
      have h1 : 1 ≤ P - 1 := by omega
      have h2 : 4 ≤ P * P := by nlinarith
      nlinarith
    omega
  have hW1 : W + 1 ≤ 2 * W := by omega
  have hsum : ∑ p ∈ Finset.range P, ∑ w ∈ Finset.range (W + 1), (w / (p + 1) + 1) ≤
      P * ((W + 1) * (W + 1)) := by
    calc ∑ p ∈ Finset.range P, ∑ w ∈ Finset.range (W + 1), (w / (p + 1) + 1)
        ≤ ∑ _p ∈ Finset.range P, ∑ _w ∈ Finset.range (W + 1), (W + 1) := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun w hw ↦ ?_
          have hwle : w ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
          exact Nat.add_le_add_right ((Nat.div_le_self w _).trans hwle) 1
      _ = P * ((W + 1) * (W + 1)) := by simp
  have hsq : P * ((W + 1) * (W + 1)) ≤ 4 * (W ^ 2 * P) := by
    calc P * ((W + 1) * (W + 1))
        ≤ P * ((2 * W) * (2 * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hW1 hW1)
      _ = 4 * (W ^ 2 * P) := by ring
  have hW_le : W ≤ W ^ 2 * P := by
    calc W = W * 1 * 1 := by ring
      _ ≤ W * W * P := Nat.mul_le_mul (Nat.mul_le_mul_left _ hW_pos) (by omega)
      _ = W ^ 2 * P := by ring
  have hP_le : P ≤ W ^ 2 * P := by
    have h1 : 1 ≤ W ^ 2 := Nat.one_le_pow 2 W hW_pos
    calc P = 1 * P := (one_mul P).symm
      _ ≤ W ^ 2 * P := Nat.mul_le_mul_right P h1
  have h1_le : 1 ≤ W ^ 2 * P := by
    have h1 : 1 ≤ W ^ 2 := Nat.one_le_pow 2 W hW_pos
    exact Nat.mul_pos h1 (by omega)
  omega

/-- Explicit bound for `nonOptVolBound P`: `2 * W(P) ≤ P^3`, hence `W(P) ≤ P^3`. -/
theorem nonOptVolBound_le_cube (P : ℕ) : nonOptVolBound P ≤ P ^ 3 := by
  have h2 := two_mul_nonOptVolBound P
  have hle : P * P * (P - 1) ≤ P ^ 3 := by
    calc P * P * (P - 1) ≤ P * P * P := Nat.mul_le_mul_left _ (Nat.sub_le P 1)
      _ = P ^ 3 := by ring
  omega

/-- Explicit bound for Theorem 7: for `K, P ≥ 1`, `solveMultiBot1POps K P ≤ 12 * K * P^7`. -/
theorem solveMultiBot1POps_le (K P : ℕ) (hP : 1 ≤ P) :
    solveMultiBot1POps K P ≤ 12 * (K * P ^ 7) := by
  unfold solveMultiBot1POps
  rcases eq_or_lt_of_le hP with rfl | hP2
  · have h1 : buildNextPackingOps 1 = 5 := by decide
    rw [h1]
    omega
  · have hstep := buildNextPackingOps_le P hP2
    have hcube := nonOptVolBound_le_cube P
    have hstep7 : buildNextPackingOps P ≤ 10 * P ^ 7 := by
      calc buildNextPackingOps P
          ≤ 10 * ((nonOptVolBound P) ^ 2 * P) := hstep
        _ ≤ 10 * ((P ^ 3) ^ 2 * P) :=
            Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right P (Nat.pow_le_pow_left hcube 2))
        _ = 10 * P ^ 7 := by ring
    have hP_le : P ≤ P ^ 7 := by
      have h1 : 1 ≤ P ^ 6 := Nat.one_le_pow 6 P (by omega)
      calc P = P * 1 := (mul_one P).symm
        _ ≤ P * P ^ 6 := Nat.mul_le_mul_left P h1
        _ = P ^ 7 := by ring
    calc K * P + K * buildNextPackingOps P
        ≤ K * P ^ 7 + K * (10 * P ^ 7) :=
          Nat.add_le_add (Nat.mul_le_mul_left K hP_le) (Nat.mul_le_mul_left K hstep7)
      _ = 11 * (K * P ^ 7) := by ring
      _ ≤ 12 * (K * P ^ 7) := by omega

/-- **Lemma 4 (`le:induction`, complexity, `main.tex:731`)**: Building `π_{j+1}` from `π_j` runs
in `O(W(P)² P)` operations (`Cslib.CostIsBigO`). -/
theorem buildNextPacking_cost_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun P : ℕ ↦ (((nonOptVolBound P) ^ 2 * P : ℕ) : ℝ))
      (fun inst : MultiBotInstance ↦ inst.P)
      (fun inst ↦ buildNextPackingOps inst.P) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun P : ℕ ↦ 5 + 10 * ((nonOptVolBound P) ^ 2 * P)) ?_ ?_ ?_
  · intro a b hab
    have hW : nonOptVolBound a ≤ nonOptVolBound b := by
      unfold nonOptVolBound
      exact Nat.mul_le_mul hab
        (Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1)))
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_left 10 (Nat.mul_le_mul (Nat.pow_le_pow_left hW 2) hab)) 5
  · refine Asymptotics.IsBigO.of_bound 15 ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with P hP
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hW_pos : 1 ≤ nonOptVolBound P := by
      have h2W := two_mul_nonOptVolBound P
      have : 2 ≤ P * P * (P - 1) := by
        have h1 : 1 ≤ P - 1 := by omega
        have h2 : 4 ≤ P * P := by nlinarith
        nlinarith
      omega
    have h1 : 1 ≤ (nonOptVolBound P) ^ 2 * P := Nat.mul_pos (by positivity) (by omega)
    have hnat : 5 + 10 * ((nonOptVolBound P) ^ 2 * P) ≤ 15 * ((nonOptVolBound P) ^ 2 * P) := by
      omega
    exact_mod_cast hnat
  · intro inst
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt inst.hP) with h1 | h2
    · have hP1 : inst.P = 1 := h1.symm
      rw [hP1]
      have : buildNextPackingOps 1 = 5 := by decide
      omega
    · exact (buildNextPackingOps_le inst.P h2).trans (Nat.le_add_left _ 5)

/-- **Theorem 7 (`th:packing_inf`, complexity, `main.tex:752`)**: `solveMultiBot1P` solves
`Multi_Bot_1P` in `O(K P⁷)` operations (`Cslib.CostIsBigO`). -/
theorem solveMultiBot1P_cost_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun s : ℕ × ℕ ↦ ((s.1 * s.2 ^ 7 : ℕ) : ℝ))
      (fun inst : MultiBotInstance ↦ (inst.K, inst.P))
      (fun inst ↦ solveMultiBot1POps inst.K inst.P) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun s : ℕ × ℕ ↦ 12 * (s.1 * s.2 ^ 7)) ?_ ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul_left 12 (Nat.mul_le_mul hab.1 (Nat.pow_le_pow_left hab.2 7))
  · refine Asymptotics.IsBigO.of_bound 12 ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  · intro inst
    exact solveMultiBot1POps_le inst.K inst.P inst.hP

/-! ### Formalization Note 2: Counterexample to literal Equation `eq:min_volume` (`main.tex:741`) -/

/-- Concrete `Multi_Bot` instance (`K = 1, P = 4, T = 1`, capacities `[0, 1, 0, 3]`, demand `4`)
satisfying all standing hypotheses (including `d_k > 0`) on which literal Equation `eq:min_volume`
(omitting the multiplicative factor `p₀(j+1)`) uniquely selects `W = 0` yielding volume `8`
instead of optimal volume `6`. -/
@[expose] def counterexampleEqMinVolInst : MultiBotInstance where
  K := 1
  P := 4
  T := 1
  hK := by decide
  hP := by decide
  hT := by decide
  cap p _ := match p.val with | 1 => 1 | 3 => 3 | _ => 0
  demand _ := 4
  exists_pos_cap _ := ⟨⟨3, by decide⟩, by decide⟩

/-- Literal objective of Equation `eq:min_volume` (`main.tex:741`) without the `p₀(k)` factor:
`W + ⌈(d_k - Table[P, 1, W, 0]) / c_{p₀(k),k}⌉`. -/
@[expose] def literalEqMinVolScore (inst : MultiBotInstance) (k : Fin inst.K) (W : ℕ) : ℕ :=
  W + natCeilDiv (inst.demand k - nonOptMaxProd inst k W) (inst.cap (optConfig inst k) k)

/-- **Formalization Note 2 (`eq:min_volume`, `main.tex:741`)**: On `counterexampleEqMinVolInst`
(`p₀ = 4`, `c_{4,1} = 3`, `c_{2,1} = 1`, `d_1 = 4`), literal Equation `eq:min_volume` without the
factor `p₀(1) = 4` achieves its strict unique minimum at `W = 0` (score `2`, yielding a packing of
volume `8`), whereas `W = 2` (score `3` under the literal formula, `6` under `singleJobVolScore`)
produces a feasible packing of volume `6 < 8`. -/
theorem literal_eq_min_volume_suboptimal :
    let k0 : Fin counterexampleEqMinVolInst.K := ⟨0, counterexampleEqMinVolInst.hK⟩
    let πLit : Packing counterexampleEqMinVolInst.P counterexampleEqMinVolInst.K :=
      fun p _ ↦ if p.val = 3 then 2 else 0
    let πOpt : Packing counterexampleEqMinVolInst.P counterexampleEqMinVolInst.K :=
      fun p _ ↦ if p.val = 1 ∨ p.val = 3 then 1 else 0
    (optConfig counterexampleEqMinVolInst k0).val = 3 ∧
    literalEqMinVolScore counterexampleEqMinVolInst k0 0 = 2 ∧
    (∀ W : ℕ, 1 ≤ W → 2 < literalEqMinVolScore counterexampleEqMinVolInst k0 W) ∧
    PackingSatisfiesDemands counterexampleEqMinVolInst πOpt ∧
    packingVolume πOpt = 6 ∧
    packingVolume πLit = 8 ∧
    ¬ IsOptMultiBot1PUnlim counterexampleEqMinVolInst πLit := by
  dsimp only
  let k0 : Fin counterexampleEqMinVolInst.K := ⟨0, counterexampleEqMinVolInst.hK⟩
  let πLit : Packing counterexampleEqMinVolInst.P counterexampleEqMinVolInst.K :=
    fun p _ ↦ if p.val = 3 then 2 else 0
  let πOpt : Packing counterexampleEqMinVolInst.P counterexampleEqMinVolInst.K :=
    fun p _ ↦ if p.val = 1 ∨ p.val = 3 then 1 else 0
  have hoptCfg : (optConfig counterexampleEqMinVolInst k0).val = 3 := by decide
  have hoptCfg_eq : optConfig counterexampleEqMinVolInst k0 = ⟨3, by decide⟩ :=
    Fin.ext hoptCfg
  have hprod0 : nonOptMaxProd counterexampleEqMinVolInst k0 0 = 0 := by
    have hdp := nonOptDP_spec counterexampleEqMinVolInst k0 0
    have hvol0 : ∑ p ∈ Finset.univ.erase (optConfig counterexampleEqMinVolInst k0),
        (p.val + 1) * nonOptBestPacking counterexampleEqMinVolInst k0 0 p ⟨0, Nat.one_pos⟩ = 0 :=
      Nat.le_zero.mp hdp.1
    rw [← hdp.2.1]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hterm0 : (p.val + 1) *
        nonOptBestPacking counterexampleEqMinVolInst k0 0 p ⟨0, Nat.one_pos⟩ = 0 :=
      (Finset.sum_eq_zero_iff.mp hvol0) p hp
    have hzero : nonOptBestPacking counterexampleEqMinVolInst k0 0 p ⟨0, Nat.one_pos⟩ = 0 := by
      rcases Nat.mul_eq_zero.mp hterm0 with h | h
      · omega
      · exact h
    rw [hzero, mul_zero]
  have hscore0 : literalEqMinVolScore counterexampleEqMinVolInst k0 0 = 2 := by
    simp only [literalEqMinVolScore, hprod0, hoptCfg_eq]
    decide
  have hscore_gt : ∀ W : ℕ, 1 ≤ W → 2 < literalEqMinVolScore counterexampleEqMinVolInst k0 W := by
    intro W hW
    by_cases hW3 : 3 ≤ W
    · unfold literalEqMinVolScore
      omega
    · have hW12 : W = 1 ∨ W = 2 := by omega
      -- Bound `nonOptMaxProd W ≤ W / 2` because the only positive non-optimal config has size `2`
      -- and capacity `1`.
      have hprod_le : nonOptMaxProd counterexampleEqMinVolInst k0 W ≤ W / 2 := by
        have hdp := nonOptDP_spec counterexampleEqMinVolInst k0 W
        have h2mul : 2 * nonOptMaxProd counterexampleEqMinVolInst k0 W ≤ W := by
          rw [← hdp.2.1, Finset.mul_sum]
          refine (Finset.sum_le_sum fun p hp ↦ ?_).trans hdp.1
          have hcap_le : 2 * counterexampleEqMinVolInst.cap p k0 ≤ p.val + 1 := by
            have hne : p ≠ optConfig counterexampleEqMinVolInst k0 := (Finset.mem_erase.mp hp).1
            rw [hoptCfg_eq] at hne
            fin_cases p
            · decide
            · decide
            · decide
            · exact (hne rfl).elim
          calc 2 * (counterexampleEqMinVolInst.cap p k0 *
                nonOptBestPacking counterexampleEqMinVolInst k0 W p ⟨0, Nat.one_pos⟩)
              = (2 * counterexampleEqMinVolInst.cap p k0) *
                  nonOptBestPacking counterexampleEqMinVolInst k0 W p ⟨0, Nat.one_pos⟩ := by ring
            _ ≤ (p.val + 1) *
                  nonOptBestPacking counterexampleEqMinVolInst k0 W p ⟨0, Nat.one_pos⟩ :=
                Nat.mul_le_mul_right _ hcap_le
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
      have hceil_ge : 1 ≤ natCeilDiv (4 - nonOptMaxProd counterexampleEqMinVolInst k0 W) 3 := by
        have : nonOptMaxProd counterexampleEqMinVolInst k0 W ≤ 1 := by omega
        unfold natCeilDiv
        omega
      rcases hW12 with rfl | rfl
      · have hprod1 : nonOptMaxProd counterexampleEqMinVolInst k0 1 = 0 := by omega
        simp only [literalEqMinVolScore, hprod1, hoptCfg_eq]
        decide
      · simp only [literalEqMinVolScore, hoptCfg_eq]
        change 2 < 2 + natCeilDiv (4 - nonOptMaxProd counterexampleEqMinVolInst k0 2) 3
        omega
  have hπOpt_feas : PackingSatisfiesDemands counterexampleEqMinVolInst πOpt := by
    intro k; fin_cases k; decide
  refine ⟨hoptCfg, hscore0, hscore_gt, hπOpt_feas, by decide, by decide, fun hopt ↦ ?_⟩
  have hle := hopt.2 πOpt hπOpt_feas
  have hvolOpt : packingVolume πOpt = 6 := by decide
  have hvolLit : packingVolume πLit = 8 := by decide
  change packingVolume πLit ≤ packingVolume πOpt at hle
  omega

end Papers.arxiv_2401_00419
