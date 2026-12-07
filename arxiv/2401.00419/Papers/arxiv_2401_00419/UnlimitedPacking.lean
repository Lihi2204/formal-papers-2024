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
* `piZero`, `piZeroArrM`, `piZeroM`: analytical base packing `π_0` using only optimal
  configurations (`main.tex:726-728`) and its `O(KP)` `TimeM ℕ` implementation.
* `buildNextPackingM`, `buildNextPacking`, `solveMultiBot1PM`, `solveMultiBot1P`: step-counted
  `TimeM ℕ` implementations of the inductive step `π_j ↦ π_{j+1}` (`le:induction`) using the
  single-job DP (`dpFillJLoopM`, `dpRecoverJLoopM`) and the repaired volume objective
  `W + p₀(k) · ⌈max(0, d_k - Table[P, 1, W, 0]) / c_{p₀(k), k}⌉`, iterated `K` times to obtain
  `π(∞) = π_K`.

## Main results

* `nonOptVol_le_bound`: every normalized job column has non-optimal volume at most `W(P)`.
* `buildNextPacking_spec`, `buildNextPacking_cost_isBigO`: Lemma 4 (`le:induction`,
  `main.tex:730-749`), bounding `(buildNextPackingM ...).time` by `O(W(P)² P)`.
* `solveMultiBot1P_spec`, `solveMultiBot1P_cost_isBigO`: Theorem 7 (`th:packing_inf`,
  `main.tex:751-757`), bounding `(solveMultiBot1PM inst).time` by `O(K P⁷)`.
* `literal_eq_min_volume_suboptimal`: compiling counterexample showing that omitting the factor
  `p₀(j+1)` in Equation `eq:min_volume` (`main.tex:741`) uniquely selects a strictly suboptimal
  packing on a concrete `Multi_Bot_1P` instance.
-/

public section

namespace Papers.arxiv_2401_00419

open Cslib.Algorithms.Lean Finset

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

/-- Step-counted ceiling division `⌈a / b⌉` in `TimeM ℕ`. -/
@[expose] def natCeilDivM (a b : ℕ) : TimeM ℕ ℕ := do
  let s ← addM a b
  let s1 ← subM s 1
  divM s1 b

private theorem natCeilDivM_ret (a b : ℕ) : (natCeilDivM a b).ret = natCeilDiv a b := rfl
private theorem natCeilDivM_time (a b : ℕ) : (natCeilDivM a b).time = 3 := rfl

/-- Single comparison step of `optConfigM`. -/
@[expose] def optConfigStepM (inst : MultiBotInstance) (k : Fin inst.K)
    (i : ℕ) (best : Fin inst.P) : TimeM ℕ (Fin inst.P) :=
  if hi : i < inst.P then do
    let p : Fin inst.P := ⟨i, hi⟩
    let p1 ← addM p.val 1
    let b1 ← addM best.val 1
    let lhs ← mulM (inst.cap best k) p1
    let rhs ← mulM (inst.cap p k) b1
    let better ← ltM lhs rhs
    pure (if better then p else best)
  else
    pure best

/-- Step-counted `optConfig` computation in `TimeM ℕ` (`O(P)`). -/
@[expose] def optConfigM (inst : MultiBotInstance) (k : Fin inst.K) :
    TimeM ℕ (Fin inst.P) :=
  forNatM inst.P ⟨0, inst.hP⟩ (optConfigStepM inst k)

/-- Step-counted `π_0` column initialization step in `TimeM ℕ`. -/
@[expose] def piZeroStepM (inst : MultiBotInstance) (k : ℕ) (arr : Array ℕ) :
    TimeM ℕ (Array ℕ) :=
  if hk : k < inst.K then do
    let kf : Fin inst.K := ⟨k, hk⟩
    let p0 ← optConfigM inst kf
    let q ← natCeilDivM (inst.demand kf) (inst.cap p0 kf)
    let row ← mulM p0.val inst.K
    let idx ← addM row k
    arrSetM arr idx q
  else
    pure arr

/-- Step-counted `O(KP)` construction of `π_0` as a flat `P × K` array. -/
@[expose] def piZeroArrM (inst : MultiBotInstance) : TimeM ℕ (Array ℕ) := do
  let arr0 ← mkArrayM (inst.P * inst.K) 0
  forNatM inst.K arr0 (piZeroStepM inst)

/-- Step-counted `O(KP)` computation of `π_0`. -/
@[expose] def piZeroM (inst : MultiBotInstance) : TimeM ℕ (Packing inst.P inst.K) := do
  let arr ← piZeroArrM inst
  pure (packingOfArray inst.P arr)

/-- Step-counted computation of `W(P) = P · (P(P - 1) / 2)`. -/
@[expose] def nonOptVolBoundM (P : ℕ) : TimeM ℕ ℕ := do
  let pm1 ← subM P 1
  let pp1 ← mulM P pm1
  let half ← divM pp1 2
  mulM P half

private theorem nonOptVolBoundM_ret (P : ℕ) : (nonOptVolBoundM P).ret = nonOptVolBound P := rfl
private theorem nonOptVolBoundM_time (P : ℕ) : (nonOptVolBoundM P).time = 4 := rfl

/-- Single `W`-scan step minimizing the repaired objective `eq:min_volume` (`main.tex:741`). -/
@[expose] def nonOptVolScanStepM (inst : MultiBotInstance) (k : Fin inst.K) (p0 : Fin inst.P)
    (Wmax : ℕ) (tableArr : Array (Option ℕ)) (W : ℕ) (acc : ℕ × ℕ) : TimeM ℕ (ℕ × ℕ) := do
  let idx ← dpIdxM inst.P Wmax 0 0 inst.P W 0
  let optV ← arrGetM tableArr idx
  let v := optV.getD 0
  let diff ← subM (inst.demand k) v
  let q ← natCeilDivM diff (inst.cap p0 k)
  let p0Size ← addM p0.val 1
  let pq ← mulM p0Size q
  let score ← addM W pq
  if W = 0 then
    pure (0, score)
  else
    let better ← ltM score acc.2
    pure (if better then (W, score) else acc)

/-- Step-counted computation of the optimal single-job column for job type `k`
(`le:induction`, `main.tex:730-749`) as a size-`P` `Array ℕ` in `O(W(P)² P)` operations. -/
@[expose] def buildNextPackingColM (inst : MultiBotInstance) (k : Fin inst.K) :
    TimeM ℕ (Array ℕ) := do
  let Wmax ← nonOptVolBoundM inst.P
  let threeP ← mulM 3 inst.P
  let p0 ← optConfigM inst k
  let cap1 : Fin inst.P → Fin 1 → ℕ := fun p _ ↦ if p = p0 then 0 else inst.cap p k
  let res ← dpFillJLoopM cap1 zeroDemand1 threeP inst.P Wmax 0 le_rfl
  let scan ← forNatM (Wmax + 1) (0, 0) (nonOptVolScanStepM inst k p0 Wmax res.1)
  let wStar := scan.1
  let π₁ ← dpRecoverJLoopM inst.P 1 threeP inst.P Wmax 0 res.2 wStar 0
  let wIdx ← dpIdxM inst.P Wmax 0 0 inst.P wStar 0
  let optVStar ← arrGetM res.1 wIdx
  let diffStar ← subM (inst.demand k) (optVStar.getD 0)
  let qStar ← natCeilDivM diffStar (inst.cap p0 k)
  let col0 ← mkArrayM inst.P 0
  forNatM inst.P col0 fun p a ↦ do
    if hp : p < inst.P then
      let val := if p = p0.val then qStar else π₁ ⟨p, hp⟩ ⟨0, Nat.one_pos⟩
      arrSetM a p val
    else
      pure a

/-- Optimal single-job column for job type `k` computed by `buildNextPackingColM`
(`main.tex:746-748`). -/
@[expose] def optJobColumn (inst : MultiBotInstance) (k : Fin inst.K) (p : Fin inst.P) : ℕ :=
  let col := (buildNextPackingColM inst k).ret
  if h : p.val < col.size then col[p.val] else 0

/-- Step-counted inductive step (`le:induction`, `main.tex:730-749`) in `TimeM ℕ`, replacing
column `k` in `O(W(P)² P)` operations. -/
@[expose] def buildNextPackingM (inst : MultiBotInstance) (k : Fin inst.K)
    (π : Packing inst.P inst.K) : TimeM ℕ (Packing inst.P inst.K) := do
  let col ← buildNextPackingColM inst k
  pure fun p i ↦ if i = k then (if h : p.val < col.size then col[p.val] else 0) else π p i

/-- Inductive step (`le:induction`, `main.tex:730-749`): given packing `π_j` and job index `k`,
replace column `k` with `optJobColumn inst k` to build `π_{j+1}`. -/
@[expose] def buildNextPacking (inst : MultiBotInstance) (k : Fin inst.K)
    (π : Packing inst.P inst.K) : Packing inst.P inst.K :=
  (buildNextPackingM inst k π).ret

/-- Single job-type array-update step for `solveMultiBot1PM`. -/
@[expose] def solveMultiBot1PStepM (inst : MultiBotInstance) (k : ℕ) (arr : Array ℕ) :
    TimeM ℕ (Array ℕ) :=
  if hk : k < inst.K then do
    let col ← buildNextPackingColM inst ⟨k, hk⟩
    forNatM inst.P arr fun p a ↦ do
      if _hp : p < inst.P then
        let val ← arrGetM col p
        let row ← mulM p inst.K
        let idx ← addM row k
        arrSetM a idx val
      else
        pure a
  else
    pure arr

/-- Step-counted full `Multi_Bot_1P` solver (`th:packing_inf`, `main.tex:751-757`) in `TimeM ℕ`
(`O(K P⁷)`). -/
@[expose] def solveMultiBot1PM (inst : MultiBotInstance) : TimeM ℕ (Packing inst.P inst.K) := do
  let arr0 ← piZeroArrM inst
  let arrFin ← forNatM inst.K arr0 (solveMultiBot1PStepM inst)
  pure (packingOfArray inst.P arrFin)

/-- Full `Multi_Bot_1P` solver (`th:packing_inf`, `main.tex:751-757`): starts from `π_0` and
applies `buildNextPacking` across all `K` job types to obtain `π_K = π(∞)`. -/
@[expose] def solveMultiBot1P (inst : MultiBotInstance) : Packing inst.P inst.K :=
  (solveMultiBot1PM inst).ret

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

private theorem optConfigStepM_time_le (inst : MultiBotInstance) (k : Fin inst.K)
    (i : ℕ) (best : Fin inst.P) :
    (optConfigStepM inst k i best).time ≤ 5 := by
  dsimp only [optConfigStepM]
  split_ifs with hi
  · simp only [TimeM.time_bind, TimeM.time_pure]
    have h1 : ∀ a b, (addM a b).time = 1 := fun _ _ ↦ rfl
    have h2 : ∀ a b, (mulM a b).time = 1 := fun _ _ ↦ rfl
    have h3 : ∀ a b, (ltM a b).time = 1 := fun _ _ ↦ rfl
    rw [h1, h1, h2, h2, h3]
    omega
  · simp [TimeM.time_pure]

private theorem optConfigM_ret (inst : MultiBotInstance) (k : Fin inst.K) :
    (optConfigM inst k).ret = optConfig inst k := by
  let stepFn : Fin inst.P → Fin inst.P → Fin inst.P := fun best p ↦
    if inst.cap best k * (p.val + 1) < inst.cap p k * (best.val + 1) then p else best
  have hInv := forNatM_ret_spec inst.P ⟨0, inst.hP⟩ (optConfigStepM inst k)
    (fun m best ↦ best = ((List.finRange inst.P).take m).foldl stepFn ⟨0, inst.hP⟩)
    rfl fun i hi best hbest ↦ by
      have htake : (List.finRange inst.P).take (i + 1) =
          (List.finRange inst.P).take i ++ [⟨i, hi⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hi])]; simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hbest]
      simp only [optConfigStepM, hi, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure,
        addM_ret, mulM_ret, ltM_ret, decide_eq_true_eq]
      rfl
  rw [List.take_of_length_le (by simp)] at hInv
  exact hInv

private theorem optConfigM_time_le (inst : MultiBotInstance) (k : Fin inst.K) :
    (optConfigM inst k).time ≤ 1 + inst.P * 6 := by
  dsimp only [optConfigM]
  exact forNatM_time_le_const inst.P ⟨0, inst.hP⟩ (optConfigStepM inst k) 5
    fun i _ s ↦ optConfigStepM_time_le inst k i s

private theorem piZeroArrM_spec (inst : MultiBotInstance) :
    (piZeroArrM inst).ret.size = inst.P * inst.K ∧
    packingOfArray inst.P (piZeroArrM inst).ret = piZero inst := by
  dsimp only [piZeroArrM]
  simp only [TimeM.ret_bind]
  have hInv := forNatM_ret_spec inst.K (mkArrayM (inst.P * inst.K) 0).ret (piZeroStepM inst)
    (fun m arr ↦ arr.size = inst.P * inst.K ∧
      ∀ (p : Fin inst.P) (k' : Fin inst.K),
        packingOfArray inst.P arr p k' = if k'.val < m then piZero inst p k' else 0)
    ⟨mkArrayM_size _ _, fun p k' ↦ by
      rw [packingOfArray_mkArray]
      simp⟩
    fun m hm arr ⟨hsz, harr⟩ ↦ by
      simp only [piZeroStepM, hm, ↓reduceDIte, TimeM.ret_bind,
        optConfigM_ret, natCeilDivM_ret, mulM_ret, addM_ret]
      refine ⟨(arrSetM_size _ _ _).trans hsz, fun p k' ↦ ?_⟩
      rw [packingOfArray_set inst.P le_rfl arr hsz (optConfig inst ⟨m, hm⟩).isLt hm]
      dsimp only
      by_cases hkm : k' = ⟨m, hm⟩
      · subst hkm
        have hlt : ¬ m < m := Nat.lt_irrefl m
        have hlt1 : m < m + 1 := Nat.lt_succ_self m
        simp only [hlt1, ↓reduceIte, and_true, harr p ⟨m, hm⟩, hlt]
        by_cases hp : p = optConfig inst ⟨m, hm⟩
        · subst hp; simp [piZero]
        · simp [piZero, hp]
      · have hkne : k'.val ≠ m := fun h ↦ hkm (Fin.ext h)
        have hiff : k'.val < m + 1 ↔ k'.val < m := by omega
        have hand : ¬(p = optConfig inst ⟨m, hm⟩ ∧ k' = ⟨m, hm⟩) := fun h ↦ hkm h.2
        simp only [hand, ↓reduceIte, harr p k', hiff]
  refine ⟨hInv.1, ?_⟩
  ext p k'
  have hlt : k'.val < inst.K := k'.isLt
  simp only [hInv.2 p k', hlt, ↓reduceIte]

private theorem piZeroArrM_time_le (inst : MultiBotInstance) :
    (piZeroArrM inst).time ≤ 17 * (inst.K * inst.P) := by
  dsimp only [piZeroArrM]
  simp only [TimeM.time_bind]
  have hmk : (mkArrayM (inst.P * inst.K) 0).time = inst.P * inst.K + 1 := rfl
  rw [hmk]
  have hstep : ∀ i < inst.K, ∀ arr, (piZeroStepM inst i arr).time ≤ 7 + 6 * inst.P := by
    intro i hi arr
    simp only [piZeroStepM, hi, ↓reduceDIte, TimeM.time_bind]
    have hopt := optConfigM_time_le inst ⟨i, hi⟩
    have hm : ∀ a b, (mulM a b).time = 1 := fun _ _ ↦ rfl
    have ha : ∀ a b, (addM a b).time = 1 := fun _ _ ↦ rfl
    have hs : ∀ (a : Array ℕ) idx v, (arrSetM a idx v).time = 1 := fun _ _ _ ↦ rfl
    rw [natCeilDivM_time, hm, ha, hs]
    omega
  have hloop := forNatM_time_le_const inst.K (mkArrayM (inst.P * inst.K) 0).ret (piZeroStepM inst)
    (7 + 6 * inst.P) hstep
  have hK := inst.hK
  have hP := inst.hP
  have hKP : 1 ≤ inst.K * inst.P := Nat.mul_pos hK hP
  have hcomm : inst.P * inst.K = inst.K * inst.P := mul_comm _ _
  have hK_le : inst.K ≤ inst.K * inst.P := Nat.le_mul_of_pos_right _ hP
  nlinarith

private theorem nonOptVolScanStepM_time_le (inst : MultiBotInstance) (k : Fin inst.K)
    (p0 : Fin inst.P) (Wmax : ℕ) (tableArr : Array (Option ℕ)) (W : ℕ) (acc : ℕ × ℕ) :
    (nonOptVolScanStepM inst k p0 Wmax tableArr W acc).time ≤ 17 := by
  dsimp only [nonOptVolScanStepM]
  simp only [TimeM.time_bind]
  have hidx : (dpIdxM inst.P Wmax 0 0 inst.P W 0).time = 6 := rfl
  have hget : ∀ a i, (arrGetM (α := Option ℕ) a i).time = 1 := fun _ _ ↦ rfl
  have hsub : ∀ a b, (subM a b).time = 1 := fun _ _ ↦ rfl
  have hadd : ∀ a b, (addM a b).time = 1 := fun _ _ ↦ rfl
  have hmul : ∀ a b, (mulM a b).time = 1 := fun _ _ ↦ rfl
  have hlt : ∀ a b, (ltM a b).time = 1 := fun _ _ ↦ rfl
  rw [hidx, hget, hsub, natCeilDivM_time, hadd, hmul, hadd]
  split_ifs
  · simp
  · simp [hlt]

private theorem nonOptVolScanM_spec (inst : MultiBotInstance) (k : Fin inst.K)
    (Wmax : ℕ) (arr : Array (Option ℕ))
    (hTabEq : ∀ W ≤ Wmax,
      (arrGetM arr (dpIdx inst.P Wmax 0 0 inst.P W 0)).ret.getD 0 = nonOptMaxProd inst k W) :
    let wStar :=
      (forNatM (Wmax + 1) (0, 0) (nonOptVolScanStepM inst k (optConfig inst k) Wmax arr)).ret.1
    wStar ≤ Wmax ∧
    ∀ W ≤ Wmax, singleJobVolScore inst k wStar ≤ singleJobVolScore inst k W := by
  let p0 := optConfig inst k
  have hScan := forNatM_ret_spec (Wmax + 1) (0, 0) (nonOptVolScanStepM inst k p0 Wmax arr)
    (fun m acc ↦
      (m = 0 → acc = (0, 0)) ∧
      (0 < m → acc.1 ≤ Wmax ∧ acc.1 < m ∧ acc.2 = singleJobVolScore inst k acc.1 ∧
        ∀ W < m, singleJobVolScore inst k acc.1 ≤ singleJobVolScore inst k W))
    ⟨fun _ ↦ rfl, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
    fun W hW acc ⟨hz, hpos⟩ ↦ by
      have hWle : W ≤ Wmax := Nat.lt_succ_iff.mp hW
      dsimp only [nonOptVolScanStepM]
      simp only [TimeM.ret_bind, dpIdxM_ret, subM_ret, natCeilDivM_ret, addM_ret, mulM_ret]
      have hsc : W + (p0.val + 1) *
          natCeilDiv (inst.demand k - (arrGetM arr (dpIdx inst.P Wmax 0 0 inst.P W 0)).ret.getD 0)
            (inst.cap p0 k) = singleJobVolScore inst k W := by
        rw [hTabEq W hWle]; rfl
      rw [hsc]
      by_cases hW0 : W = 0
      · subst hW0
        simp only [↓reduceIte, TimeM.ret_pure]
        refine ⟨fun h ↦ absurd h (Nat.succ_ne_zero 0),
          fun _ ↦ ⟨Nat.zero_le _, Nat.one_pos, trivial, ?_⟩⟩
        intro W' hW'
        have : W' = 0 := Nat.lt_one_iff.mp hW'
        subst this; exact le_rfl
      · simp only [hW0, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, ltM_ret]
        obtain ⟨haccLe, haccLt, haccEq, haccMin⟩ := hpos (Nat.pos_of_ne_zero hW0)
        refine ⟨fun h ↦ absurd h (Nat.succ_ne_zero _), fun _ ↦ ?_⟩
        by_cases hlt : singleJobVolScore inst k W < acc.2
        · have hlt' : singleJobVolScore inst k W < singleJobVolScore inst k acc.1 := by
            rw [← haccEq]; exact hlt
          simp only [hlt, decide_true, ↓reduceIte]
          refine ⟨hWle, Nat.lt_succ_self W, trivial, fun W' hW' ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hW' with hltW | rfl
          · exact hlt'.le.trans (haccMin W' hltW)
          · exact le_rfl
        · have hge : singleJobVolScore inst k acc.1 ≤ singleJobVolScore inst k W := by
            rw [← haccEq]; exact not_lt.mp hlt
          simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨haccLe, Nat.lt_succ_of_lt haccLt, haccEq, fun W' hW' ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hW' with hltW | rfl
          · exact haccMin W' hltW
          · exact hge
  obtain ⟨hwStarLe, _, _, hwStarMin⟩ := hScan.2 (Nat.succ_pos _)
  exact ⟨hwStarLe, fun W hW ↦ hwStarMin W (Nat.lt_succ_of_le hW)⟩

private theorem buildColArr_spec (P qStar : ℕ) (p0 : Fin P) (π₁ : Packing P 1) :
    let col := (forNatM P (mkArrayM P 0).ret fun p a ↦
      if hp : p < P then
        arrSetM a p (if p = p0.val then qStar else π₁ ⟨p, hp⟩ ⟨0, Nat.one_pos⟩)
      else pure a).ret
    col.size = P ∧
    ∀ p : Fin P, (arrGetM col p.val).ret =
      if p = p0 then qStar else π₁ p ⟨0, Nat.one_pos⟩ := by
  have hLoop := forNatM_ret_spec P (mkArrayM P 0).ret
    (fun p a ↦ if hp : p < P then
        arrSetM a p (if p = p0.val then qStar else π₁ ⟨p, hp⟩ ⟨0, Nat.one_pos⟩)
      else pure a)
    (fun m a ↦ a.size = P ∧ ∀ (p : Fin P), p.val < m →
      (arrGetM a p.val).ret = if p = p0 then qStar else π₁ p ⟨0, Nat.one_pos⟩)
    ⟨mkArrayM_size _ _, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    fun m hm a ⟨hsz, ha⟩ ↦ by
      simp only [hm, ↓reduceDIte]
      refine ⟨(arrSetM_size _ _ _).trans hsz, fun p hp ↦ ?_⟩
      rw [arrGetM_ret _ (((arrSetM_size _ _ _).trans hsz).symm ▸ p.isLt)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
      · have hne : m ≠ p.val := by omega
        rw [arrSetM_get_ne a (hsz ▸ p.isLt) hne, ← arrGetM_ret a (hsz ▸ p.isLt)]
        exact ha p hlt
      · have hpeq : p = ⟨m, hm⟩ := Fin.ext heq
        subst hpeq
        rw [arrSetM_get_eq a (hsz ▸ hm)]
        have heq_iff : m = p0.val ↔ (⟨m, hm⟩ : Fin P) = p0 := by
          constructor
          · intro h; exact Fin.ext h
          · intro h; exact congrArg Fin.val h
        simp [heq_iff]
  exact ⟨hLoop.1, fun p ↦ hLoop.2 p p.isLt⟩

private theorem buildNextPackingColM_spec (inst : MultiBotInstance) (k : Fin inst.K) :
    let col := (buildNextPackingColM inst k).ret
    col.size = inst.P ∧
    ∃ wStar ≤ nonOptVolBound inst.P,
      (∀ W ≤ nonOptVolBound inst.P,
        singleJobVolScore inst k wStar ≤ singleJobVolScore inst k W) ∧
      (∀ (p : Fin inst.P), p = optConfig inst k →
        (arrGetM col p.val).ret =
          natCeilDiv (inst.demand k - nonOptMaxProd inst k wStar) (inst.cap (optConfig inst k) k)) ∧
      (∑ p ∈ Finset.univ.erase (optConfig inst k),
        (p.val + 1) * (arrGetM col p.val).ret ≤ wStar) ∧
      (∑ p ∈ Finset.univ.erase (optConfig inst k),
        inst.cap p k * (arrGetM col p.val).ret = nonOptMaxProd inst k wStar) := by
  let p0 := optConfig inst k
  let Wmax := nonOptVolBound inst.P
  let k0 : Fin 1 := ⟨0, Nat.one_pos⟩
  have hpEq : inst.P = min inst.P (3 * inst.P) := (Nat.min_eq_left (by omega)).symm
  have hP_le_min : inst.P ≤ min inst.P (3 * inst.P) := by rw [← hpEq]
  have hFill := dpFillJLoopM_spec (nonOptCap inst k) zeroDemand1 (3 * inst.P) inst.P Wmax 0
    le_rfl hpEq
  generalize hRes :
    (dpFillJLoopM (nonOptCap inst k) zeroDemand1 (3 * inst.P) inst.P Wmax 0 le_rfl).ret = res
  rw [hRes] at hFill
  have hTabEq : ∀ W ≤ Wmax,
      (arrGetM res.1 (dpIdx inst.P Wmax 0 0 inst.P W 0)).ret.getD 0 = nonOptMaxProd inst k W := by
    intro W hW
    rw [hFill.2.2.1 0 Nat.one_pos inst.P le_rfl W hW 0 le_rfl]
    rfl
  have hScan := nonOptVolScanM_spec inst k Wmax res.1 hTabEq
  generalize hwS :
    (forNatM (Wmax + 1) (0, 0) (nonOptVolScanStepM inst k p0 Wmax res.1)).ret.1 = wStar
  rw [hwS] at hScan
  obtain ⟨hwStarLe, hwStarMin⟩ := hScan
  have hzero_valid : PartialPackingValid (nonOptCap inst k) zeroDemand1 (3 * inst.P) inst.P
      k0 wStar 0 (fun _ _ ↦ 0) :=
    ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun k' hk' ↦ absurd hk' (Nat.not_lt_zero _), by simp, by simp⟩
  obtain ⟨vStar, hvStar, _⟩ := dpTable_complete (nonOptCap inst k) zeroDemand1 (3 * inst.P)
    k0 inst.P wStar 0 hP_le_min hzero_valid
  have hvStar_eq : vStar = nonOptMaxProd inst k wStar := by
    change vStar = (dpTable (nonOptCap inst k) zeroDemand1 (3 * inst.P) inst.P k0 wStar 0).getD 0
    rw [hvStar]; rfl
  have hRec := dpRecoverJLoopM_spec Nat.one_pos (nonOptCap inst k) zeroDemand1 (3 * inst.P)
    inst.P Wmax 0 le_rfl hpEq res.2 wStar 0 vStar hwStarLe (le_refl 0) hvStar
    fun k' hk' p' hp' W' hW' t' ht' v hv ↦ hFill.2.2.2 k' hk' p' hp' W' hW' t' ht' v hv
  generalize hPi1 : (dpRecoverJLoopM inst.P 1 (3 * inst.P) inst.P Wmax 0 res.2 wStar 0).ret = π₁
  rw [hPi1] at hRec
  let qStar := natCeilDiv (inst.demand k - nonOptMaxProd inst k wStar) (inst.cap p0 k)
  have hCol := buildColArr_spec inst.P qStar p0 π₁
  have hVstar_arr : (arrGetM res.1 (dpIdx inst.P Wmax 0 0 inst.P wStar 0)).ret.getD 0 =
      nonOptMaxProd inst k wStar := hTabEq wStar hwStarLe
  have hRetEq : (buildNextPackingColM inst k).ret =
      (forNatM inst.P (mkArrayM inst.P 0).ret fun p a ↦
        if hp : p < inst.P then
          arrSetM a p (if p = p0.val then qStar else π₁ ⟨p, hp⟩ ⟨0, Nat.one_pos⟩)
        else pure a).ret := by
    dsimp only [buildNextPackingColM]
    simp only [TimeM.ret_bind, nonOptVolBoundM_ret, mulM_ret, optConfigM_ret]
    rw [show (fun p (_ : Fin 1) ↦ if p = optConfig inst k then 0 else inst.cap p k) =
        nonOptCap inst k from rfl]
    rw [hRes, hwS, hPi1]
    refine forNatM_ret_congr inst.P _ _ _ fun p _ a ↦ ?_
    simp only [dpIdxM_ret, subM_ret, natCeilDivM_ret]
    change (if hp : p < inst.P then
        arrSetM a p (if p = p0.val then
          natCeilDiv (inst.demand k -
            (arrGetM res.1 (dpIdx inst.P Wmax 0 0 inst.P wStar 0)).ret.getD 0) (inst.cap p0 k)
        else π₁ ⟨p, hp⟩ ⟨0, Nat.one_pos⟩)
      else pure a).ret = _
    rw [hVstar_arr]
  rw [hRetEq]
  refine ⟨hCol.1, wStar, hwStarLe, hwStarMin, fun p hp ↦ ?_, ?_, ?_⟩
  · have hp0 : p = p0 := hp
    rw [hCol.2 p]
    simp [hp0, qStar, p0]
  · calc ∑ p ∈ Finset.univ.erase p0,
            (p.val + 1) * (arrGetM _ p.val).ret
          = ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * π₁ p ⟨0, Nat.one_pos⟩ := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hne : p ≠ p0 := (Finset.mem_erase.mp hp).1
            rw [hCol.2 p]
            simp [hne]
        _ ≤ ∑ p : Fin inst.P, (p.val + 1) * π₁ p ⟨0, Nat.one_pos⟩ :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
        _ ≤ packingVolume π₁ :=
            Finset.single_le_sum
              (f := fun k' : Fin 1 ↦ ∑ p : Fin inst.P, (p.val + 1) * π₁ p k')
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k0)
        _ ≤ wStar := hRec.1.2.2.2.2.1
  · have h0 : nonOptCap inst k p0 k0 = 0 := by simp [nonOptCap, p0]
    rw [← hvStar_eq, ← hRec.2, jobProduction_erase_of_zero h0]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hne : p ≠ p0 := (Finset.mem_erase.mp hp).1
    rw [hCol.2 p]
    simp [nonOptCap, hne, p0, k0]

private theorem arrSetLoop_time_le (P : ℕ) (arr0 : Array ℕ) (f : ∀ p, p < P → ℕ) :
    (forNatM P arr0 fun p a ↦
      if hp : p < P then arrSetM a p (f p hp) else pure a).time ≤ 1 + P * 2 :=
  forNatM_time_le_const P arr0 _ 1 fun p _ a ↦ by
    by_cases hp : p < P
    · simp only [hp, ↓reduceDIte]
      have hs : ∀ x y z, (arrSetM (α := ℕ) x y z).time = 1 := fun _ _ _ ↦ rfl
      rw [hs]
    · simp [hp]

private theorem buildNextPackingColM_time_le (inst : MultiBotInstance) (k : Fin inst.K) :
    (inst.P = 1 → (buildNextPackingColM inst k).time ≤ 200) ∧
    (2 ≤ inst.P →
      (buildNextPackingColM inst k).time ≤ 350 * ((nonOptVolBound inst.P) ^ 2 * inst.P)) := by
  have htime : (buildNextPackingColM inst k).time ≤
      24 + 6 * inst.P +
      (30 * (1 * (inst.P + 1) * (nonOptVolBound inst.P + 1) * (0 + 1)) +
       30 * (1 * inst.P * (nonOptVolBound inst.P + 1) * (0 + 1) * (nonOptVolBound inst.P + 1))) +
      (1 + (nonOptVolBound inst.P + 1) * 18) +
      (inst.P * 1 + 1 + 1 * (inst.P + 1) * 22) +
      (inst.P + 1 + 1 + inst.P * 2) := by
    dsimp only [buildNextPackingColM]
    simp only [TimeM.time_bind, nonOptVolBoundM_ret, mulM_ret, optConfigM_ret]
    have h1 : (nonOptVolBoundM inst.P).time = 4 := rfl
    have h2 : (mulM 3 inst.P).time = 1 := rfl
    have hopt := optConfigM_time_le inst k
    set p0 := optConfig inst k
    set Wmax := nonOptVolBound inst.P
    set cap1 : Fin inst.P → Fin 1 → ℕ := fun p _ ↦ if p = p0 then 0 else inst.cap p k
    have hfill := dpFillJLoopM_time_le Nat.one_pos cap1 zeroDemand1 (3 * inst.P) inst.P Wmax 0
      le_rfl
    set res := (dpFillJLoopM cap1 zeroDemand1 (3 * inst.P) inst.P Wmax 0 le_rfl).ret
    have hscan := forNatM_time_le_const (Wmax + 1) (0, 0)
      (nonOptVolScanStepM inst k p0 Wmax res.1) 17
      fun W _ acc ↦ nonOptVolScanStepM_time_le inst k p0 Wmax res.1 W acc
    set wStar := (forNatM (Wmax + 1) (0, 0) (nonOptVolScanStepM inst k p0 Wmax res.1)).ret.1
    have hrec := dpRecoverJLoopM_time_le inst.P 1 Nat.one_pos (3 * inst.P) inst.P Wmax 0
      res.2 wStar 0
    have hwIdx : (dpIdxM inst.P Wmax 0 0 inst.P wStar 0).time = 6 := rfl
    have hget : ∀ a i, (arrGetM (α := Option ℕ) a i).time = 1 := fun _ _ ↦ rfl
    have hsub : ∀ a b, (subM a b).time = 1 := fun _ _ ↦ rfl
    have hmk : (mkArrayM inst.P 0).time = inst.P + 1 := rfl
    have hcol := arrSetLoop_time_le inst.P (mkArrayM inst.P 0).ret
      (fun p hp ↦ if p = p0.val then
        (natCeilDivM (subM (inst.demand k)
          ((arrGetM res.1 (dpIdxM inst.P Wmax 0 0 inst.P wStar 0).ret).ret.getD 0)).ret
          (inst.cap p0 k)).ret
      else (dpRecoverJLoopM inst.P 1 (3 * inst.P) inst.P Wmax 0 res.2 wStar 0).ret
        ⟨p, hp⟩ ⟨0, Nat.one_pos⟩)
    rw [h1, h2, hwIdx, hget, hsub, natCeilDivM_time, hmk]
    dsimp only [p0, Wmax, res, wStar] at *
    omega
  constructor
  · intro hP1
    have hW0 : nonOptVolBound 1 = 0 := by decide
    rw [hP1, hW0] at htime
    omega
  · intro hP2
    set W := nonOptVolBound inst.P
    have hW_pos : 1 ≤ W := by
      have h2W := two_mul_nonOptVolBound inst.P
      have : 2 ≤ inst.P * inst.P * (inst.P - 1) := by
        have h1 : 1 ≤ inst.P - 1 := by omega
        have h2 : 4 ≤ inst.P * inst.P := by nlinarith
        nlinarith
      omega
    have hW1 : W + 1 ≤ 2 * W := by omega
    have hP1 : inst.P + 1 ≤ 2 * inst.P := by omega
    have hW_le : W ≤ W ^ 2 * inst.P := by
      calc W = W * 1 * 1 := by ring
        _ ≤ W * W * inst.P := Nat.mul_le_mul (Nat.mul_le_mul_left _ hW_pos) (by omega)
        _ = W ^ 2 * inst.P := by ring
    have hP_le : inst.P ≤ W ^ 2 * inst.P := by
      have h1 : 1 ≤ W ^ 2 := Nat.one_le_pow 2 W hW_pos
      calc inst.P = 1 * inst.P := (one_mul _).symm
        _ ≤ W ^ 2 * inst.P := Nat.mul_le_mul_right _ h1
    have hPW_le : inst.P * W ≤ W ^ 2 * inst.P := by
      calc inst.P * W = (1 * W) * inst.P := by ring
        _ ≤ (W * W) * inst.P := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hW_pos)
        _ = W ^ 2 * inst.P := by ring
    have h1_le : 1 ≤ W ^ 2 * inst.P := Nat.mul_pos (Nat.pow_pos hW_pos) (by omega)
    have hdp1 : 30 * (1 * (inst.P + 1) * (W + 1) * (0 + 1)) ≤ 120 * (W ^ 2 * inst.P) := by
      calc 30 * (1 * (inst.P + 1) * (W + 1) * (0 + 1))
          ≤ 30 * (1 * (2 * inst.P) * (2 * W) * 1) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
              (Nat.mul_le_mul_left 1 hP1) hW1))
        _ = 120 * (inst.P * W) := by ring
        _ ≤ 120 * (W ^ 2 * inst.P) := Nat.mul_le_mul_left _ hPW_le
    have hdp2 : 30 * (1 * inst.P * (W + 1) * (0 + 1) * (W + 1)) ≤ 120 * (W ^ 2 * inst.P) := by
      calc 30 * (1 * inst.P * (W + 1) * (0 + 1) * (W + 1))
          ≤ 30 * (1 * inst.P * (2 * W) * 1 * (2 * W)) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ hW1)) hW1)
        _ = 120 * (W ^ 2 * inst.P) := by ring
    omega

/-- `optJobColumn inst k` satisfies demand `d_k` with minimum resource volume across all
configurations. -/
theorem optJobColumn_isOpt (inst : MultiBotInstance) (k : Fin inst.K) :
    inst.demand k ≤ ∑ p : Fin inst.P, inst.cap p k * optJobColumn inst k p ∧
    ∀ y : Fin inst.P → ℕ, inst.demand k ≤ ∑ p : Fin inst.P, inst.cap p k * y p →
      ∑ p : Fin inst.P, (p.val + 1) * optJobColumn inst k p ≤
        ∑ p : Fin inst.P, (p.val + 1) * y p := by
  set p0 := optConfig inst k
  obtain ⟨hsz, wStar, hwStarLe, hwStarMin, hcol0, hcolVol, hcolProd⟩ :=
    buildNextPackingColM_spec inst k
  have hcol_eq : ∀ p : Fin inst.P,
      optJobColumn inst k p = (arrGetM (buildNextPackingColM inst k).ret p.val).ret := by
    intro p
    have hp : p.val < (buildNextPackingColM inst k).ret.size := hsz.symm ▸ p.isLt
    dsimp only [optJobColumn]
    simp only [hp, ↓reduceDIte]
    exact (arrGetM_ret _ hp).symm
  have hc0_pos : 0 < inst.cap p0 k := cap_optConfig_pos inst k
  have hvol_optCol : ∑ p : Fin inst.P, (p.val + 1) * optJobColumn inst k p ≤
      singleJobVolScore inst k wStar := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
    have h0 : optJobColumn inst k p0 =
        natCeilDiv (inst.demand k - nonOptMaxProd inst k wStar) (inst.cap p0 k) := by
      rw [hcol_eq p0]; exact hcol0 p0 rfl
    have hnon : ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * optJobColumn inst k p ≤ wStar := by
      calc ∑ p ∈ Finset.univ.erase p0, (p.val + 1) * optJobColumn inst k p
          = ∑ p ∈ Finset.univ.erase p0,
              (p.val + 1) * (arrGetM (buildNextPackingColM inst k).ret p.val).ret := by
            refine Finset.sum_congr rfl fun p _ ↦ by rw [hcol_eq p]
        _ ≤ wStar := hcolVol
    rw [h0, singleJobVolScore, add_comm]
    exact Nat.add_le_add_right hnon _
  constructor
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
    have h0 : optJobColumn inst k p0 =
        natCeilDiv (inst.demand k - nonOptMaxProd inst k wStar) (inst.cap p0 k) := by
      rw [hcol_eq p0]; exact hcol0 p0 rfl
    have hnon : ∑ p ∈ Finset.univ.erase p0, inst.cap p k * optJobColumn inst k p =
        nonOptMaxProd inst k wStar := by
      rw [← hcolProd]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [hcol_eq p]
    rw [h0, hnon]
    have hceil := le_mul_natCeilDiv (a := inst.demand k - nonOptMaxProd inst k wStar) hc0_pos
    omega
  · intro y hy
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
    have hscore_le : singleJobVolScore inst k wStar ≤ singleJobVolScore inst k W' :=
      hwStarMin W' hW'_le
    have hW'_vol : ∑ p : Fin inst.P, (p.val + 1) * y' p = W' + (p0.val + 1) * y' p0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0), add_comm]
    calc ∑ p : Fin inst.P, (p.val + 1) * optJobColumn inst k p
        ≤ singleJobVolScore inst k wStar := hvol_optCol
      _ ≤ singleJobVolScore inst k W' := hscore_le
      _ ≤ W' + (p0.val + 1) * y' p0 :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hq_le) W'
      _ = ∑ p : Fin inst.P, (p.val + 1) * y' p := hW'_vol.symm
      _ = ∑ p : Fin inst.P, (p.val + 1) * y p := hvol_y'

private theorem buildNextPacking_eq_col (inst : MultiBotInstance) (k : Fin inst.K)
    (π : Packing inst.P inst.K) :
    buildNextPacking inst k π =
      fun p i ↦ if i = k then optJobColumn inst k p else π p i := by
  ext p i
  dsimp only [buildNextPacking, buildNextPackingM]
  simp [optJobColumn]

/-- **Lemma 4 (`le:induction`, correctness, `main.tex:730-749`)**: Given a packing `π_j` satisfying
`IsInductivePacking inst j π_j` (with `j < K`), `buildNextPacking inst ⟨j, hj⟩ π_j` satisfies
`IsInductivePacking inst (j + 1)`. -/
theorem buildNextPacking_spec (inst : MultiBotInstance) {j : ℕ} (hj : j < inst.K)
    {π : Packing inst.P inst.K} (hπ : IsInductivePacking inst j π) :
    IsInductivePacking inst (j + 1) (buildNextPacking inst ⟨j, hj⟩ π) := by
  set k : Fin inst.K := ⟨j, hj⟩
  have heq := buildNextPacking_eq_col inst k π
  have hcol := optJobColumn_isOpt inst k
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = k
    · subst hi; simpa using hcol.1
    · simpa [hi] using hπ.1 i
  · intro i hi
    by_cases heqi : i.val = j
    · have hik : i = k := Fin.ext heqi
      subst hik
      refine ⟨?_, fun y hy ↦ by simpa [jobVolume] using hcol.2 y hy⟩
      rw [jobProduction_congr_col (π₂ := fun p _ ↦ optJobColumn inst k p) (fun _ ↦ by simp)]
      exact hcol.1
    · have hne : i ≠ k := fun h ↦ heqi (congrArg Fin.val h)
      have hlt : i.val < j := by omega
      have hprev := hπ.2.1 i hlt
      refine ⟨?_, fun y hy ↦ by simpa [jobVolume, hne] using hprev.2 y hy⟩
      rw [jobProduction_congr_col (π₂ := π) (fun _ ↦ by simp [hne])]
      exact hprev.1
  · intro i hi
    have hne : i ≠ k := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp only [k] at hv
      omega
    have hge : j ≤ i.val := by omega
    have hprev := hπ.2.2 i hge
    exact ⟨fun p hp ↦ by simpa [hne] using hprev.1 p hp, by simpa [hne] using hprev.2⟩

/-- **Theorem 7 (`th:packing_inf`, correctness, `main.tex:751-757`)**: `solveMultiBot1P inst`
computes an optimal packing `π(∞)` for `Multi_Bot_1P`. -/
theorem solveMultiBot1P_spec (inst : MultiBotInstance) :
    IsOptMultiBot1PUnlim inst (solveMultiBot1P inst) := by
  dsimp only [solveMultiBot1P, solveMultiBot1PM]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  have h0 := piZeroArrM_spec inst
  have hInv := forNatM_ret_spec inst.K (piZeroArrM inst).ret (solveMultiBot1PStepM inst)
    (fun m arr ↦ arr.size = inst.P * inst.K ∧
      IsInductivePacking inst m (packingOfArray inst.P arr))
    ⟨h0.1, by rw [h0.2]; exact isInductivePacking_piZero inst⟩
    fun m hm arr ⟨hsz, harr⟩ ↦ by
      simp only [solveMultiBot1PStepM, hm, ↓reduceDIte, TimeM.ret_bind]
      set col := (buildNextPackingColM inst ⟨m, hm⟩).ret
      have hColLoop := forNatM_ret_spec inst.P arr
        (fun p a ↦ if _hp : p < inst.P then
            arrSetM a (p * inst.K + m) (arrGetM col p).ret
          else pure a)
        (fun n a ↦ a.size = inst.P * inst.K ∧
          ∀ (p : Fin inst.P) (i : Fin inst.K),
            packingOfArray inst.P a p i =
              if i = ⟨m, hm⟩ ∧ p.val < n then (arrGetM col p.val).ret
              else packingOfArray inst.P arr p i)
        ⟨hsz, fun p i ↦ by simp⟩
        fun p hp a ⟨hasz, ha⟩ ↦ by
          simp only [hp, ↓reduceDIte]
          refine ⟨(arrSetM_size _ _ _).trans hasz, fun q i ↦ ?_⟩
          rw [packingOfArray_set inst.P le_rfl a hasz hp hm]
          dsimp only
          by_cases hqi : q = ⟨p, hp⟩ ∧ i = ⟨m, hm⟩
          · obtain ⟨rfl, rfl⟩ := hqi
            simp only [and_self, ↓reduceIte, Nat.lt_succ_self]
          · simp only [hqi, ↓reduceIte]
            rw [ha q i]
            by_cases hi : i = ⟨m, hm⟩
            · have hqp : q.val ≠ p := fun h ↦ hqi ⟨Fin.ext h, hi⟩
              have hiff : q.val < p + 1 ↔ q.val < p := by omega
              simp only [hi, true_and, hiff]
            · have h1 : ¬(i = ⟨m, hm⟩ ∧ q.val < p) := fun h ↦ hi h.1
              have h2 : ¬(i = ⟨m, hm⟩ ∧ q.val < p + 1) := fun h ↦ hi h.1
              simp only [h1, h2, ↓reduceIte]
      have hCon : (forNatM inst.P arr fun p a ↦
          if _hp : p < inst.P then do
            let val ← arrGetM col p
            let row ← mulM p inst.K
            let idx ← addM row m
            arrSetM a idx val
          else pure a).ret =
          (forNatM inst.P arr fun p a ↦
            if _hp : p < inst.P then
              arrSetM a (p * inst.K + m) (arrGetM col p).ret
            else pure a).ret := by
        refine forNatM_ret_congr inst.P arr _ _ fun p _ a ↦ ?_
        by_cases hp : p < inst.P
        · simp [hp, TimeM.ret_bind, mulM_ret, addM_ret]
        · simp [hp]
      rw [hCon]
      refine ⟨hColLoop.1, ?_⟩
      have hPackEq : packingOfArray inst.P
          (forNatM inst.P arr fun p a ↦
            if _hp : p < inst.P then
              arrSetM a (p * inst.K + m) (arrGetM col p).ret
            else pure a).ret =
          buildNextPacking inst ⟨m, hm⟩ (packingOfArray inst.P arr) := by
        rw [buildNextPacking_eq_col]
        ext p i
        rw [hColLoop.2 p i]
        by_cases hi : i = ⟨m, hm⟩
        · have hcs : p.val < col.size :=
            (buildNextPackingColM_spec inst ⟨m, hm⟩).1.symm ▸ p.isLt
          simp only [hi, p.isLt, and_self, ↓reduceIte, optJobColumn, col, hcs, ↓reduceDIte,
            arrGetM_ret _ hcs]
        · simp only [hi, false_and, ↓reduceIte]
      rw [hPackEq]
      exact buildNextPacking_spec inst hm harr
  exact isOptMultiBot1PUnlim_of_inductive inst hInv.2

/-! ### Actual `TimeM ℕ` step counts and `CostIsBigO` bounds for Lemma 4 and Theorem 7 -/

/-- Explicit bound for `nonOptVolBound P`: `2 * W(P) ≤ P^3`, hence `W(P) ≤ P^3`. -/
theorem nonOptVolBound_le_cube (P : ℕ) : nonOptVolBound P ≤ P ^ 3 := by
  have h2 := two_mul_nonOptVolBound P
  have hle : P * P * (P - 1) ≤ P ^ 3 := by
    calc P * P * (P - 1) ≤ P * P * P := Nat.mul_le_mul_left _ (Nat.sub_le P 1)
      _ = P ^ 3 := by ring
  omega

/-- Explicit polynomial upper bound on `(buildNextPackingM inst k π).time` for Lemma 4:
`(buildNextPackingM inst k π).time ≤ 200` when `P = 1`, and
`≤ 350 * (W(P)² · P)` when `P ≥ 2`. -/
theorem buildNextPackingM_time_le (inst : MultiBotInstance) (k : Fin inst.K)
    (π : Packing inst.P inst.K) :
    (inst.P = 1 → (buildNextPackingM inst k π).time ≤ 200) ∧
    (2 ≤ inst.P →
      (buildNextPackingM inst k π).time ≤ 350 * ((nonOptVolBound inst.P) ^ 2 * inst.P)) := by
  have h : (buildNextPackingM inst k π).time = (buildNextPackingColM inst k).time := by
    dsimp only [buildNextPackingM]
    simp
  rw [h]
  exact buildNextPackingColM_time_le inst k

/-- Explicit polynomial upper bound on `(solveMultiBot1PM inst).time`:
`(solveMultiBot1PM inst).time ≤ 380 * (K · P^7)`. -/
theorem solveMultiBot1PM_time_le (inst : MultiBotInstance) :
    (solveMultiBot1PM inst).time ≤ 380 * (inst.K * inst.P ^ 7) := by
  dsimp only [solveMultiBot1PM]
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  have h0 := piZeroArrM_time_le inst
  have hstep : ∀ k < inst.K, ∀ arr,
      (solveMultiBot1PStepM inst k arr).time ≤ 356 * inst.P ^ 7 + 1 := by
    intro k hk arr
    simp only [solveMultiBot1PStepM, hk, ↓reduceDIte, TimeM.time_bind]
    have hcol := buildNextPackingColM_time_le inst ⟨k, hk⟩
    have hloop : (forNatM inst.P arr fun p a ↦
        if _hp : p < inst.P then do
          let val ← arrGetM (buildNextPackingColM inst ⟨k, hk⟩).ret p
          let row ← mulM p inst.K
          let idx ← addM row k
          arrSetM a idx val
        else pure a).time ≤ 1 + inst.P * 5 :=
      forNatM_time_le_const inst.P arr _ 4 fun p _ a ↦ by
        by_cases hp : p < inst.P
        · simp only [hp, ↓reduceDIte, TimeM.time_bind]
          have hget : ∀ c i, (arrGetM (α := ℕ) c i).time = 1 := fun _ _ ↦ rfl
          have hmul : ∀ x y, (mulM x y).time = 1 := fun _ _ ↦ rfl
          have hadd : ∀ x y, (addM x y).time = 1 := fun _ _ ↦ rfl
          have hset : ∀ (c : Array ℕ) i v, (arrSetM c i v).time = 1 := fun _ _ _ ↦ rfl
          rw [hget, hmul, hadd, hset]
        · simp [hp, TimeM.time_pure]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt inst.hP) with h1 | h2
    · have hP1 : inst.P = 1 := h1.symm
      have hc := hcol.1 hP1
      rw [hP1] at hloop ⊢
      omega
    · have hc := hcol.2 h2
      have hcube := nonOptVolBound_le_cube inst.P
      have hW7 : (nonOptVolBound inst.P) ^ 2 * inst.P ≤ inst.P ^ 7 := by
        calc (nonOptVolBound inst.P) ^ 2 * inst.P
            ≤ (inst.P ^ 3) ^ 2 * inst.P :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcube 2)
          _ = inst.P ^ 7 := by ring
      have hP_le : inst.P ≤ inst.P ^ 7 := by
        have h1 : 1 ≤ inst.P ^ 6 := Nat.one_le_pow 6 inst.P inst.hP
        calc inst.P = inst.P * 1 := (mul_one _).symm
          _ ≤ inst.P * inst.P ^ 6 := Nat.mul_le_mul_left _ h1
          _ = inst.P ^ 7 := by ring
      have h1_le : 1 ≤ inst.P ^ 7 := Nat.pow_pos inst.hP
      omega
  have hfor := forNatM_time_le_const inst.K (piZeroArrM inst).ret (solveMultiBot1PStepM inst)
    (356 * inst.P ^ 7 + 1) hstep
  have hP_le : inst.P ≤ inst.P ^ 7 := by
    have h1 : 1 ≤ inst.P ^ 6 := Nat.one_le_pow 6 inst.P inst.hP
    calc inst.P = inst.P * 1 := (mul_one _).symm
      _ ≤ inst.P * inst.P ^ 6 := Nat.mul_le_mul_left _ h1
      _ = inst.P ^ 7 := by ring
  have hKP7 : inst.K * inst.P ≤ inst.K * inst.P ^ 7 := Nat.mul_le_mul_left _ hP_le
  have h1le : 1 ≤ inst.K * inst.P ^ 7 := Nat.mul_pos inst.hK (Nat.pow_pos inst.hP)
  have hP7pos : 1 ≤ inst.P ^ 7 := Nat.pow_pos inst.hP
  have hstep2 : 356 * inst.P ^ 7 + 1 + 1 ≤ 358 * inst.P ^ 7 := by omega
  have hexp : inst.K * (356 * inst.P ^ 7 + 1 + 1) ≤ 358 * (inst.K * inst.P ^ 7) := by
    calc inst.K * (356 * inst.P ^ 7 + 1 + 1)
        ≤ inst.K * (358 * inst.P ^ 7) := Nat.mul_le_mul_left _ hstep2
      _ = 358 * (inst.K * inst.P ^ 7) := by ring
  calc (piZeroArrM inst).time +
        (forNatM inst.K (piZeroArrM inst).ret (solveMultiBot1PStepM inst)).time
      ≤ 17 * (inst.K * inst.P) + (1 + inst.K * (356 * inst.P ^ 7 + 1 + 1)) :=
        Nat.add_le_add h0 hfor
    _ ≤ 17 * (inst.K * inst.P ^ 7) + (1 + 358 * (inst.K * inst.P ^ 7)) :=
        Nat.add_le_add (Nat.mul_le_mul_left 17 hKP7) (Nat.add_le_add_left hexp 1)
    _ ≤ 380 * (inst.K * inst.P ^ 7) := by omega

/-- **Lemma 4 (`le:induction`, complexity, `main.tex:731`)**: Building `π_{j+1}` from `π_j` runs
in `O(W(P)² P)` operations (`Cslib.CostIsBigO`). -/
theorem buildNextPacking_cost_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun P : ℕ ↦ (((nonOptVolBound P) ^ 2 * P : ℕ) : ℝ))
      (fun inst : MultiBotInstance ↦ inst.P)
      (fun inst ↦ (buildNextPackingM inst ⟨0, inst.hK⟩ (piZero inst)).time) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun P : ℕ ↦ 200 + 350 * ((nonOptVolBound P) ^ 2 * P)) ?_ ?_ ?_
  · intro a b hab
    have hW : nonOptVolBound a ≤ nonOptVolBound b := by
      unfold nonOptVolBound
      exact Nat.mul_le_mul hab
        (Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1)))
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_left 350 (Nat.mul_le_mul (Nat.pow_le_pow_left hW 2) hab)) 200
  · refine Asymptotics.IsBigO.of_bound 550 ?_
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
    have hnat : 200 + 350 * ((nonOptVolBound P) ^ 2 * P) ≤
        550 * ((nonOptVolBound P) ^ 2 * P) := by omega
    exact_mod_cast hnat
  · intro inst
    have ht := buildNextPackingM_time_le inst ⟨0, inst.hK⟩ (piZero inst)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt inst.hP) with h1 | h2
    · exact (ht.1 h1.symm).trans (Nat.le_add_right _ _)
    · exact (ht.2 h2).trans (Nat.le_add_left _ 200)

/-- **Theorem 7 (`th:packing_inf`, complexity, `main.tex:752`)**: `solveMultiBot1P` solves
`Multi_Bot_1P` in `O(K P⁷)` operations (`Cslib.CostIsBigO`). -/
theorem solveMultiBot1P_cost_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun s : ℕ × ℕ ↦ ((s.1 * s.2 ^ 7 : ℕ) : ℝ))
      (fun inst : MultiBotInstance ↦ (inst.K, inst.P))
      (fun inst ↦ (solveMultiBot1PM inst).time) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun s : ℕ × ℕ ↦ 380 * (s.1 * s.2 ^ 7)) ?_ ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul_left 380 (Nat.mul_le_mul hab.1 (Nat.pow_le_pow_left hab.2 7))
  · refine Asymptotics.IsBigO.of_bound 380 ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  · intro inst
    exact solveMultiBot1PM_time_le inst

/-! ### Closed-form operation counts and polynomial bounds (preserved) -/

/-- Closed-form arithmetic/comparison operation count for one inductive step `π_j ↦ π_{j+1}`
(`le:induction`, `main.tex:731`): single-job DP with volume bound `W(P)` and `1` scale value
(`τ = 0`), plus scanning `0 ≤ W ≤ W(P)` and recovering `π_{j+1}`. -/
@[expose] def buildNextPackingOps (P : ℕ) : ℕ :=
  let Wmax := nonOptVolBound P
  let dpOps := (Wmax + 1) + ∑ p ∈ Finset.range P, ∑ W ∈ Finset.range (Wmax + 1), (W / (p + 1) + 1)
  dpOps + (Wmax + 1) + (P + 1 + Wmax)

/-- Closed-form operation count of `solveMultiBot1P` (`th:packing_inf`, `main.tex:752`):
analytical initialization `O(KP)` plus `K` calls to `buildNextPacking`. -/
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
