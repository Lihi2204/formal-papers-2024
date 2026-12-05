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
public import Papers.arxiv_2401_00419.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Single-Period Dynamic Programming (`Bot-ProgDyn`)

This module formalizes Section 5.1 (`Optimal packings with limited volume and scale`) and
Section 5.2 (`subsec:dp`) of Bergé, Chaikovskaia, Gayon, and Quilliot, *Approximation algorithms
for Job Scheduling with reconfigurable resources* (`arXiv:2401.00419`).

## Main definitions

* `PartialPackingValid`: validity of an intermediary packing `π[p, k, W, τ]` (`main.tex:516-524`).
* `dpTable`, `dpBool`, `dpRecover`: the dynamic-programming tables `Table`, `Bool`, and recovery
  procedure `Recover` (`eq:tab_base`–`eq:pack`, `main.tex:529-651`).
* `botProgDyn`, `botProgDynJLoopOps`, `botProgDynFastOps`: the repaired exact algorithm
  `Bot-ProgDyn` (`algo:progdyn`) solving `Multi_Bot_1P[λ, T]` by selecting the minimum volume `W`
  satisfying demand `d_K`, together with exact operation counts for both the paper's `j`-loop
  recurrence (`O(λ³ T³ K)`) and the equivalent `O(1)`-transition unbounded-knapsack recurrence
  (`O(λ² T² K)`).

## Main results

* `optPackings_properties`: Theorem 5 (`th:opt_packings`, `main.tex:488-503`).
* `dpTable_sound`, `dpTable_complete`, `dpTable_spec`, `dpBool_zero_eq_false`,
  `dpTable_eq_jLoop`: Lemma 3 (`le:table`, `main.tex:609-628`) and exact equivalence with
  Equation `eq:table_rec`.
* `botProgDyn_spec`, `botProgDyn_jLoop_cost_isBigO`, `botProgDyn_fast_cost_isBigO`: Theorem 6
  (`th:dp_lambda`, `main.tex:688-698`).
* `literal_algo1_not_optimal`: compiling counterexample showing that returning
  `Recover(λ, K, λT, T)` directly (literal `algo:progdyn`, `main.tex:677-681`) can return a
  non-minimum-volume packing violating `IsOptMultiBot1P` and `vol(π) ≤ vol(π*)`.
-/

public section

namespace Papers.arxiv_2401_00419

open Finset

/-! ### Theorem 5 (`th:opt_packings`, `main.tex:488-503`) -/

/-- **Theorem 5 (`th:opt_packings`, `main.tex:488-503`)**: Properties of optimal packings for
`Multi_Bot_1P[λ, T]` and `Multi_Bot_1P`:
1. Any optimal packing `π(λ)` for `Multi_Bot_1P[λ, T]` satisfies all demands.
2. Any optimal packing `π(∞)` for `Multi_Bot_1P` has `vol(π(∞)) ≤ vol(π*)`.
3. If `H* < 3P`, then `Multi_Bot_1P[H*, T]` is feasible (witnessed by `π*`), and any optimal
   packing `π(H*)` satisfies `vol(π(H*)) ≤ vol(π*)`, `max(π(H*)) ≤ H*`, and
   `scale_{H*}(π(H*)) ≤ T`. -/
theorem optPackings_properties (inst : MultiBotInstance)
    {xStar : Schedule inst.P inst.K inst.T} (hxStar : IsOptSchedule inst xStar) :
    (∀ (lam : ℕ) (π : Packing inst.P inst.K),
      IsOptMultiBot1P inst lam inst.T π → PackingSatisfiesDemands inst π) ∧
    (∀ πInf : Packing inst.P inst.K,
      IsOptMultiBot1PUnlim inst πInf →
      packingVolume πInf ≤ packingVolume (associatedPacking xStar)) ∧
    (optH inst < 3 * inst.P →
      MultiBot1PFeasible inst (optH inst) inst.T (associatedPacking xStar) ∧
      ∀ πH : Packing inst.P inst.K, IsOptMultiBot1P inst (optH inst) inst.T πH →
        packingVolume πH ≤ packingVolume (associatedPacking xStar) ∧
        packingMax πH ≤ optH inst ∧
        packingScale (optH inst) πH ≤ (inst.T : ℚ)) := by
  have hπStar_dem : PackingSatisfiesDemands inst (associatedPacking xStar) :=
    (scheduleFeasible_iff_associatedPacking inst xStar).mp hxStar.1
  refine ⟨fun _ _ hopt ↦ hopt.1.1, fun πInf hInf ↦ hInf.2 _ hπStar_dem, fun _ ↦ ?_⟩
  have hπStar_feas : MultiBot1PFeasible inst (optH inst) inst.T (associatedPacking xStar) := by
    refine ⟨hπStar_dem, ?_, ?_, ?_⟩
    · calc packingVolume (associatedPacking xStar)
          ≤ inst.T * scheduleMakespan xStar := packingVolume_associatedPacking_le xStar
        _ = optH inst * inst.T := by rw [hxStar.2, mul_comm]
    · rw [← hxStar.2]
      exact packingMax_associatedPacking_le xStar
    · rw [← hxStar.2]
      exact packingScale_associatedPacking_le xStar
  refine ⟨hπStar_feas, fun πH hopt ↦ ?_⟩
  exact ⟨hopt.2 _ hπStar_feas, hopt.1.2.2.1, hopt.1.2.2.2⟩

/-! ### Partial packings and option-max arithmetic -/

/-- The production of job type `k` achieved by packing `π`: `∑_{p} c_{p,k} · π_{p,k}`. -/
@[expose] def jobProduction {P K : ℕ} (cap : Fin P → Fin K → ℕ) (k : Fin K)
    (π : Packing P K) : ℕ :=
  ∑ p : Fin P, cap p k * π p k

/-- `jobProduction` for job `k` depends only on column `k` of `π`. -/
theorem jobProduction_congr_col {P K : ℕ} {cap : Fin P → Fin K → ℕ} {k : Fin K}
    {π₁ π₂ : Packing P K} (h : ∀ p : Fin P, π₁ p k = π₂ p k) :
    jobProduction cap k π₁ = jobProduction cap k π₂ :=
  Finset.sum_congr rfl fun p _ ↦ congrArg (cap p k * ·) (h p)

/-- If configuration `p₀` has zero capacity for job `k`, `jobProduction` sums over `univ.erase p₀`.
-/
theorem jobProduction_erase_of_zero {P K : ℕ} {cap : Fin P → Fin K → ℕ} {k : Fin K} {p0 : Fin P}
    (h0 : cap p0 k = 0) (π : Packing P K) :
    jobProduction cap k π = ∑ p ∈ Finset.univ.erase p0, cap p k * π p k := by
  unfold jobProduction
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0), h0, zero_mul, zero_add]

/-- Maximum of two values in `ℕ ∪ {-∞}` (represented as `Option ℕ`, where `none` is `-∞`). -/
@[expose] def maxOpt (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, y => y
  | x, none => x
  | some u, some v => some (max u v)

/-- Predicate `Option ℕ` is `some v` with `v ≥ d` (corresponding to `Table ≥ d`, where
`-∞ < d`). -/
@[expose] def optGe (x : Option ℕ) (d : ℕ) : Bool :=
  match x with
  | none => false
  | some v => decide (d ≤ v)

/-- Validity of an intermediary packing `π[p, k, W, τ]` (`main.tex:516-524`), using `0`-indexed
job type `k : Fin K`, usable configuration prefix `p ≤ min P lam` (configurations `0..p-1`, i.e.,
sizes `1..p`), volume bound `W`, and doubled half-integer scale bound `twoTau = 2τ`. -/
@[expose] def PartialPackingValid {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ)
    (lam p : ℕ) (k : Fin K) (W twoTau : ℕ) (π : Packing P K) : Prop :=
  (∀ (q : Fin P) (k' : Fin K), k.val < k'.val → π q k' = 0) ∧
  (∀ q : Fin P, p ≤ q.val → π q k = 0) ∧
  (∀ (q : Fin P) (k' : Fin K), lam < q.val + 1 → π q k' = 0) ∧
  (∀ k' : Fin K, k'.val < k.val → demand k' ≤ jobProduction cap k' π) ∧
  packingVolume π ≤ W ∧
  twiceScale lam π ≤ twoTau

/-- Add `j` copies of configuration `q` for job type `k` to a packing `π`. -/
@[expose] def addConfig {P K : ℕ} (π : Packing P K) (q : Fin P) (k : Fin K) (j : ℕ) :
    Packing P K :=
  fun p' k' ↦ if p' = q ∧ k' = k then π p' k' + j else π p' k'

private theorem packingVolume_addConfig {P K : ℕ} (π : Packing P K) (q : Fin P) (k : Fin K)
    (j : ℕ) :
    packingVolume (addConfig π q k j) = packingVolume π + (q.val + 1) * j :=
  packingVolume_single_add π q k j

private theorem twiceScale_addConfig {P K : ℕ} (lam : ℕ) (π : Packing P K) (q : Fin P)
    (k : Fin K) (j : ℕ) :
    twiceScale lam (addConfig π q k j) = twiceScale lam π + scaleWeight lam (q.val + 1) * j :=
  twiceScale_single_add lam π q k j

private theorem jobProduction_addConfig_same {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (π : Packing P K) (q : Fin P) (k : Fin K) (j : ℕ) :
    jobProduction cap k (addConfig π q k j) = jobProduction cap k π + cap q k * j := by
  simp only [jobProduction, addConfig, and_true]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  have hother_p : ∑ p' ∈ Finset.univ.erase q,
      cap p' k * (if p' = q then π p' k + j else π p' k) =
      ∑ p' ∈ Finset.univ.erase q, cap p' k * π p' k := by
    refine Finset.sum_congr rfl fun p' hp' ↦ ?_
    simp [(Finset.mem_erase.mp hp').1]
  rw [hother_p]
  simp only [↓reduceIte, mul_add]
  omega

private theorem jobProduction_addConfig_ne {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (π : Packing P K) (q : Fin P) {k k' : Fin K} (hne : k' ≠ k) (j : ℕ) :
    jobProduction cap k' (addConfig π q k j) = jobProduction cap k' π := by
  simp only [jobProduction, addConfig]
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  simp [hne]

private def clearEntry {P K : ℕ} (π : Packing P K) (q : Fin P) (k : Fin K) : Packing P K :=
  fun p' k' ↦ if p' = q ∧ k' = k then 0 else π p' k'

private theorem addConfig_clearEntry {P K : ℕ} (π : Packing P K) (q : Fin P) (k : Fin K) :
    addConfig (clearEntry π q k) q k (π q k) = π := by
  funext p' k'
  simp only [addConfig, clearEntry]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · rfl

/-- Adding `j` copies of configuration `q = ⟨p', _⟩` preserves `PartialPackingValid`. -/
private theorem partialPackingValid_addConfig {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam p' : ℕ) (hp : p' < min P lam) (k : Fin K)
    {p0 W0 twoTau0 W twoTau j : ℕ} {π : Packing P K}
    (hp0 : p0 ≤ p' + 1)
    (hval : PartialPackingValid cap demand lam p0 k W0 twoTau0 π)
    (hW : W0 + (p' + 1) * j ≤ W)
    (hT : twoTau0 + scaleWeight lam (p' + 1) * j ≤ twoTau) :
    PartialPackingValid cap demand lam (p' + 1) k W twoTau
      (addConfig π ⟨p', lt_of_lt_of_le hp (Nat.min_le_left P lam)⟩ k j) := by
  let q : Fin P := ⟨p', lt_of_lt_of_le hp (Nat.min_le_left P lam)⟩
  change PartialPackingValid cap demand lam (p' + 1) k W twoTau (addConfig π q k j)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q' k' hk'
    have hne : k' ≠ k := fun h ↦ by subst h; omega
    simp only [addConfig, hne, and_false, ↓reduceIte]
    exact hval.1 q' k' hk'
  · intro q' hq'
    have hne : q' ≠ q := fun h ↦ by subst h; simp [q] at hq'
    simp only [addConfig, hne, false_and, ↓reduceIte]
    exact hval.2.1 q' (by omega)
  · intro q' k' hq'
    have hqlam : q.val + 1 ≤ lam := lt_of_lt_of_le hp (Nat.min_le_right P lam)
    have hne : q' ≠ q := fun h ↦ by subst h; omega
    simp only [addConfig, hne, false_and, ↓reduceIte]
    exact hval.2.2.1 q' k' hq'
  · intro k' hk'
    have hne : k' ≠ k := fun h ↦ by subst h; omega
    rw [jobProduction_addConfig_ne cap _ q hne j]
    exact hval.2.2.2.1 k' hk'
  · rw [packingVolume_addConfig]
    have h1 := hval.2.2.2.2.1
    change packingVolume π + (p' + 1) * j ≤ W
    omega
  · rw [twiceScale_addConfig]
    have h1 := hval.2.2.2.2.2
    change twiceScale lam π + scaleWeight lam (p' + 1) * j ≤ twoTau
    omega

/-- Clearing `π q k` at `q = ⟨p', _⟩` reduces `PartialPackingValid` from `p' + 1` to `p'`. -/
private theorem partialPackingValid_clearEntry {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam p' : ℕ) (hp : p' < min P lam) (k : Fin K)
    {W twoTau : ℕ} {π : Packing P K}
    (hval : PartialPackingValid cap demand lam (p' + 1) k W twoTau π) :
    let q : Fin P := ⟨p', lt_of_lt_of_le hp (Nat.min_le_left P lam)⟩
    π q k * (p' + 1) ≤ W ∧ π q k * scaleWeight lam (p' + 1) ≤ twoTau ∧
      PartialPackingValid cap demand lam p' k
        (W - π q k * (p' + 1)) (twoTau - π q k * scaleWeight lam (p' + 1))
        (clearEntry π q k) := by
  intro q
  set j := π q k
  set w := scaleWeight lam (p' + 1)
  have hadd := addConfig_clearEntry π q k
  have hvol_eq : packingVolume π = packingVolume (clearEntry π q k) + (p' + 1) * j := by
    have := packingVolume_addConfig (clearEntry π q k) q k j
    rw [hadd] at this
    exact this
  have hsc_eq : twiceScale lam π = twiceScale lam (clearEntry π q k) + w * j := by
    have := twiceScale_addConfig lam (clearEntry π q k) q k j
    rw [hadd] at this
    exact this
  have h1 := hval.2.2.2.2.1
  have h2 := hval.2.2.2.2.2
  have hjpW : j * (p' + 1) ≤ W := by nlinarith
  have hjw : j * w ≤ twoTau := by nlinarith
  have hvol_sub : packingVolume (clearEntry π q k) ≤ W - j * (p' + 1) := by
    have : packingVolume (clearEntry π q k) + j * (p' + 1) ≤ W := by nlinarith
    omega
  have hsc_sub : twiceScale lam (clearEntry π q k) ≤ twoTau - j * w := by
    have : twiceScale lam (clearEntry π q k) + j * w ≤ twoTau := by nlinarith
    omega
  refine ⟨hjpW, hjw, ?_, ?_, ?_, ?_, hvol_sub, hsc_sub⟩
  · intro q' k' hk'
    simp only [clearEntry]
    split_ifs
    · rfl
    · exact hval.1 q' k' hk'
  · intro q' hq'
    simp only [clearEntry]
    by_cases heq : q' = q
    · simp only [heq, and_self, ↓reduceIte]
    · have hne : q'.val ≠ p' := fun h ↦ heq (Fin.ext h)
      simp only [heq, false_and, ↓reduceIte]
      exact hval.2.1 q' (by omega)
  · intro q' k' hq'
    simp only [clearEntry]
    split_ifs
    · rfl
    · exact hval.2.2.1 q' k' hq'
  · intro k' hk'
    have hne : k' ≠ k := fun h ↦ by subst h; omega
    have hEq : jobProduction cap k' (clearEntry π q k) = jobProduction cap k' π := by
      have := jobProduction_addConfig_ne cap (clearEntry π q k) q hne j
      rw [hadd] at this
      exact this.symm
    rw [hEq]
    exact hval.2.2.2.1 k' hk'

/-! ### Dynamic programming tables `dpTable`, `dpBool`, and `dpRecover` -/

/-- Dynamic programming table `Table[p, k, W, τ]` (`main.tex:529-590`), returning `some v` with
the maximum production of job type `k` among valid partial packings, or `none` (`-∞`) if no
valid partial packing exists. Uses the `O(1)`-transition unbounded-knapsack recurrence, proven
below (`dpTable_eq_jLoop`) to equal the paper's `j`-loop Equation `eq:table_rec`. -/
def dpTable {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ) (lam : ℕ)
    (p : ℕ) (k : Fin K) (W twoTau : ℕ) : Option ℕ :=
  match p with
  | 0 =>
    match hk : k.val with
    | 0 => some 0
    | k' + 1 =>
      let kPrev : Fin K := ⟨k', by omega⟩
      if optGe (dpTable cap demand lam (min P lam) kPrev W twoTau) (demand kPrev) then
        some 0
      else
        none
  | p' + 1 =>
    let without := dpTable cap demand lam p' k W twoTau
    if hp : p' < min P lam then
      let q : Fin P := ⟨p', lt_of_lt_of_le hp (Nat.min_le_left P lam)⟩
      let w := scaleWeight lam (p' + 1)
      let withOne :=
        if p' + 1 ≤ W ∧ w ≤ twoTau then
          (dpTable cap demand lam (p' + 1) k (W - (p' + 1)) (twoTau - w)).map (· + cap q k)
        else
          none
      maxOpt without withOne
    else
      without
termination_by (k.val, p, W)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.lt_succ_self p'))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

/-- Boolean table `Bool[p, k, W, τ]` (`eq:bool_base`, `eq:bool_rec`, `main.tex:539,561,588`):
`true` iff `Table[p, k, W, τ] ≥ d_k`. Matches `eq:bool_zero` whenever `0 < d_k`. -/
@[expose] def dpBool {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ) (lam : ℕ)
    (p : ℕ) (k : Fin K) (W twoTau : ℕ) : Bool :=
  optGe (dpTable cap demand lam p k W twoTau) (demand k)

/-- Recovery routine `Recover(p, k, W, τ)` (`main.tex:645-651`) reconstructing an actual witness
packing `π[p, k, W, τ]` whenever `dpTable ≠ none`. -/
def dpRecover {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ) (lam : ℕ)
    (p : ℕ) (k : Fin K) (W twoTau : ℕ) : Packing P K :=
  match p with
  | 0 =>
    match hk : k.val with
    | 0 => fun _ _ ↦ 0
    | k' + 1 =>
      let kPrev : Fin K := ⟨k', by omega⟩
      dpRecover cap demand lam (min P lam) kPrev W twoTau
  | p' + 1 =>
    if hp : p' < min P lam then
      let q : Fin P := ⟨p', lt_of_lt_of_le hp (Nat.min_le_left P lam)⟩
      let w := scaleWeight lam (p' + 1)
      let withoutVal := dpTable cap demand lam p' k W twoTau
      if htake : p' + 1 ≤ W ∧ w ≤ twoTau then
        let withOneVal :=
          (dpTable cap demand lam (p' + 1) k (W - (p' + 1)) (twoTau - w)).map (· + cap q k)
        match withoutVal, withOneVal with
        | _, none => dpRecover cap demand lam p' k W twoTau
        | none, some _ =>
          addConfig (dpRecover cap demand lam (p' + 1) k (W - (p' + 1)) (twoTau - w)) q k 1
        | some u, some v =>
          if u < v then
            addConfig (dpRecover cap demand lam (p' + 1) k (W - (p' + 1)) (twoTau - w)) q k 1
          else
            dpRecover cap demand lam p' k W twoTau
      else
        dpRecover cap demand lam p' k W twoTau
    else
      dpRecover cap demand lam p' k W twoTau
termination_by (k.val, p, W)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.lt_succ_self p'))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.lt_succ_self p'))
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.lt_succ_self p'))
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.lt_succ_self p'))

/-! ### Correctness of `dpTable`, `dpBool`, and `dpRecover` (Lemma 3, `le:table`) -/

private theorem optGe_eq_true_iff (x : Option ℕ) (d : ℕ) :
    optGe x d = true ↔ ∃ v, x = some v ∧ d ≤ v := by
  cases x with
  | none => simp [optGe]
  | some v => simp [optGe]

private theorem maxOpt_ge_left {a b : Option ℕ} {u : ℕ} (ha : a = some u) :
    ∃ v, maxOpt a b = some v ∧ u ≤ v := by
  subst ha
  cases b with
  | none => exact ⟨u, rfl, le_rfl⟩
  | some w => exact ⟨max u w, rfl, le_max_left u w⟩

private theorem maxOpt_ge_right {a b : Option ℕ} {u : ℕ} (hb : b = some u) :
    ∃ v, maxOpt a b = some v ∧ u ≤ v := by
  subst hb
  cases a with
  | none => exact ⟨u, rfl, le_rfl⟩
  | some w => exact ⟨max w u, rfl, le_max_right w u⟩

/-- Soundness of `dpTable` and `dpRecover`: whenever `dpTable` returns `some v` (for
`p ≤ min P lam`), `dpRecover` is a valid partial packing achieving job-`k` production `v`. -/
theorem dpTable_sound {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ) (lam : ℕ) :
    ∀ (k : Fin K) (p W twoTau : ℕ), p ≤ min P lam → ∀ {v : ℕ},
      dpTable cap demand lam p k W twoTau = some v →
      PartialPackingValid cap demand lam p k W twoTau
        (dpRecover cap demand lam p k W twoTau) ∧
        jobProduction cap k (dpRecover cap demand lam p k W twoTau) = v := by
  intro k
  induction hk_val : k.val using Nat.strong_induction_on generalizing k with
  | ind kv ihk =>
    subst hk_val
    intro p
    induction p with
    | zero =>
      intro W twoTau _ v htab
      rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero =>
        rw [dpTable] at htab
        rw [dpRecover]
        simp only [Option.some.injEq] at htab
        subst htab
        refine ⟨⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
          fun k' hk' ↦ absurd hk' (Nat.not_lt_zero _), by simp, by simp⟩, by simp [jobProduction]⟩
      | succ k' =>
        rw [dpTable] at htab
        rw [dpRecover]
        dsimp only at htab ⊢
        split_ifs at htab with hge
        · simp only [Option.some.injEq] at htab
          subst htab
          obtain ⟨vPrev, hvPrev, hdemPrev⟩ := (optGe_eq_true_iff _ _).mp hge
          let kPrev : Fin K := ⟨k', by omega⟩
          have ⟨hvalPrev, hprodPrev⟩ :=
            ihk k' (Nat.lt_succ_self k') kPrev rfl (min P lam) W twoTau le_rfl hvPrev
          refine ⟨⟨?_, ?_, hvalPrev.2.2.1, ?_, hvalPrev.2.2.2.2.1, hvalPrev.2.2.2.2.2⟩, ?_⟩
          · intro q k'' hk''
            exact hvalPrev.1 q k'' (Nat.lt_trans (Nat.lt_succ_self k') hk'')
          · intro q _
            exact hvalPrev.1 q ⟨k' + 1, hkv⟩ (Nat.lt_succ_self k')
          · intro k'' hk''
            change k''.val < k' + 1 at hk''
            by_cases heq : k''.val = k'
            · exact (Fin.ext heq : k'' = kPrev) ▸ (hprodPrev.symm ▸ hdemPrev)
            · exact hvalPrev.2.2.2.1 k'' (by change k''.val < k'; omega)
          · simp only [jobProduction]
            exact Finset.sum_eq_zero fun q _ ↦ by
              rw [hvalPrev.1 q ⟨k' + 1, hkv⟩ (Nat.lt_succ_self k'), mul_zero]
    | succ p' ihp =>
      intro W
      induction W using Nat.strong_induction_on with
      | ind W ihW =>
        intro twoTau hp v htab
        have hplt : p' < min P lam := hp
        let q : Fin P := ⟨p', lt_of_lt_of_le hplt (Nat.min_le_left P lam)⟩
        rw [dpTable] at htab
        rw [dpRecover]
        simp only [hplt, ↓reduceDIte] at htab ⊢
        by_cases htake : p' + 1 ≤ W ∧ scaleWeight lam (p' + 1) ≤ twoTau
        · rw [ite_eq_left htake] at htab
          rw [dite_eq_left htake]
          set withoutVal := dpTable cap demand lam p' k W twoTau
          set prevVal :=
            dpTable cap demand lam (p' + 1) k (W - (p' + 1)) (twoTau - scaleWeight lam (p' + 1))
          have htake_ok : ∀ {u : ℕ}, prevVal = some u →
              PartialPackingValid cap demand lam (p' + 1) k W twoTau
                (addConfig (dpRecover cap demand lam (p' + 1) k (W - (p' + 1))
                  (twoTau - scaleWeight lam (p' + 1))) q k 1) ∧
              jobProduction cap k
                (addConfig (dpRecover cap demand lam (p' + 1) k (W - (p' + 1))
                  (twoTau - scaleWeight lam (p' + 1))) q k 1) = u + cap q k := by
            intro u hu
            have ⟨hval1, hprod1⟩ :=
              ihW (W - (p' + 1)) (by omega) (twoTau - scaleWeight lam (p' + 1)) hp hu
            exact ⟨partialPackingValid_addConfig cap demand lam p' hplt k le_rfl hval1
              (by omega) (by omega), by rw [jobProduction_addConfig_same, hprod1, mul_one]⟩
          have hskip_ok : ∀ {u : ℕ}, withoutVal = some u →
              PartialPackingValid cap demand lam (p' + 1) k W twoTau
                (dpRecover cap demand lam p' k W twoTau) ∧
              jobProduction cap k (dpRecover cap demand lam p' k W twoTau) = u := by
            intro u hu
            have ⟨hval0, hprod0⟩ := ihp W twoTau (Nat.le_of_lt hp) hu
            exact ⟨⟨hval0.1, fun q' hq' ↦ hval0.2.1 q' (by omega), hval0.2.2.1,
              hval0.2.2.2.1, hval0.2.2.2.2.1, hval0.2.2.2.2.2⟩, hprod0⟩
          cases hw : withoutVal with
          | none =>
            cases hpv : prevVal with
            | none => rw [hw, hpv] at htab; simp [maxOpt] at htab
            | some u =>
              rw [hw, hpv] at htab
              simp only [Option.map_some, maxOpt, Option.some.injEq] at htab
              subst htab
              simpa [hw, hpv] using htake_ok hpv
          | some u0 =>
            cases hpv : prevVal with
            | none =>
              rw [hw, hpv] at htab
              simp only [Option.map_none, maxOpt, Option.some.injEq] at htab
              subst htab
              simpa [hw, hpv] using hskip_ok hw
            | some u1 =>
              rw [hw, hpv] at htab
              simp only [Option.map_some, maxOpt, Option.some.injEq] at htab
              subst htab
              simp only [Option.map_some]
              split_ifs with hlt
              · rw [max_eq_right hlt.le]; exact htake_ok hpv
              · rw [max_eq_left (not_lt.mp hlt)]; exact hskip_ok hw
        · rw [ite_eq_right htake] at htab
          rw [dite_eq_right htake]
          have htab' : dpTable cap demand lam p' k W twoTau = some v := by
            cases h : dpTable cap demand lam p' k W twoTau with
            | none => rw [h] at htab; simp [maxOpt] at htab
            | some u => rw [h] at htab; simpa [maxOpt] using htab
          have ⟨hval0, hprod0⟩ := ihp W twoTau (Nat.le_of_lt hp) htab'
          exact ⟨⟨hval0.1, fun q' hq' ↦ hval0.2.1 q' (by omega), hval0.2.2.1,
            hval0.2.2.2.1, hval0.2.2.2.2.1, hval0.2.2.2.2.2⟩, hprod0⟩

/-- Completeness of `dpTable`: for every valid partial packing `π` at `(p, k, W, twoTau)` with
`p ≤ min P lam`, `dpTable` returns `some v` with `jobProduction cap k π ≤ v`. -/
theorem dpTable_complete {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ) (lam : ℕ) :
    ∀ (k : Fin K) (p W twoTau : ℕ), p ≤ min P lam → ∀ {π : Packing P K},
      PartialPackingValid cap demand lam p k W twoTau π →
      ∃ v, dpTable cap demand lam p k W twoTau = some v ∧ jobProduction cap k π ≤ v := by
  intro k
  induction hk_val : k.val using Nat.strong_induction_on generalizing k with
  | ind kv ihk =>
    subst hk_val
    intro p
    induction p with
    | zero =>
      intro W twoTau _ π hval
      have hprod0 : jobProduction cap k π = 0 := by
        simp only [jobProduction]
        exact Finset.sum_eq_zero fun q _ ↦ by rw [hval.2.1 q (Nat.zero_le _), mul_zero]
      rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero =>
        rw [dpTable, hprod0]
        exact ⟨0, rfl, le_rfl⟩
      | succ k' =>
        rw [dpTable]
        dsimp only
        let kPrev : Fin K := ⟨k', by omega⟩
        have hvalPrev : PartialPackingValid cap demand lam (min P lam) kPrev W twoTau π := by
          refine ⟨?_, ?_, hval.2.2.1, ?_, hval.2.2.2.2.1, hval.2.2.2.2.2⟩
          · intro q k'' hk''
            change k' < k''.val at hk''
            by_cases heq : k''.val = k' + 1
            · exact (Fin.ext heq : k'' = ⟨k' + 1, hkv⟩) ▸ hval.2.1 q (Nat.zero_le _)
            · exact hval.1 q k'' (by change k' + 1 < k''.val; omega)
          · intro q hq; exact hval.2.2.1 q kPrev (by omega)
          · intro k'' hk''
            change k''.val < k' at hk''
            exact hval.2.2.2.1 k'' (by change k''.val < k' + 1; omega)
        obtain ⟨vPrev, hvPrev, hlePrev⟩ :=
          ihk k' (Nat.lt_succ_self k') kPrev rfl (min P lam) W twoTau le_rfl hvalPrev
        have hge : optGe (dpTable cap demand lam (min P lam) kPrev W twoTau) (demand kPrev) =
            true := (optGe_eq_true_iff _ _).mpr ⟨vPrev, hvPrev,
              (hval.2.2.2.1 kPrev (Nat.lt_succ_self k')).trans hlePrev⟩
        rw [ite_eq_left hge, hprod0]
        exact ⟨0, rfl, le_rfl⟩
    | succ p' ihp =>
      intro W
      induction W using Nat.strong_induction_on with
      | ind W ihW =>
        intro twoTau hp π hval
        have hplt : p' < min P lam := hp
        let q : Fin P := ⟨p', lt_of_lt_of_le hplt (Nat.min_le_left P lam)⟩
        rw [dpTable]
        simp only [hplt, ↓reduceDIte]
        by_cases hq0 : π q k = 0
        · have hval' : PartialPackingValid cap demand lam p' k W twoTau π := by
            refine ⟨hval.1, ?_, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1, hval.2.2.2.2.2⟩
            intro q' hq'
            by_cases heq : q'.val = p'
            · exact (Fin.ext heq : q' = q) ▸ hq0
            · exact hval.2.1 q' (by omega)
          obtain ⟨u, hu, hle⟩ := ihp W twoTau (Nat.le_of_lt hp) hval'
          obtain ⟨v, hv, huv⟩ := maxOpt_ge_left (b := _) hu
          exact ⟨v, hv, hle.trans huv⟩
        · have hpos : 1 ≤ π q k := Nat.pos_of_ne_zero hq0
          let π' : Packing P K := fun p'' k'' ↦ if p'' = q ∧ k'' = k then π q k - 1 else π p'' k''
          have hadd : addConfig π' q k 1 = π := by
            funext p'' k''
            simp only [addConfig, π']
            split_ifs with h
            · rcases h with ⟨rfl, rfl⟩; omega
            · rfl
          have hvol_eq : packingVolume π = packingVolume π' + (p' + 1) := by
            have := packingVolume_addConfig π' q k 1; rw [hadd, mul_one] at this; exact this
          have hsc_eq : twiceScale lam π = twiceScale lam π' + scaleWeight lam (p' + 1) := by
            have := twiceScale_addConfig lam π' q k 1; rw [hadd, mul_one] at this; exact this
          have hprod_eq : jobProduction cap k π = jobProduction cap k π' + cap q k := by
            have := jobProduction_addConfig_same cap π' q k 1; rw [hadd, mul_one] at this
            exact this
          have htake : p' + 1 ≤ W ∧ scaleWeight lam (p' + 1) ≤ twoTau := by
            have h1 := hval.2.2.2.2.1; have h2 := hval.2.2.2.2.2; omega
          have hval' : PartialPackingValid cap demand lam (p' + 1) k
              (W - (p' + 1)) (twoTau - scaleWeight lam (p' + 1)) π' := by
            refine ⟨?_, ?_, ?_, ?_, by have := hval.2.2.2.2.1; omega,
              by have := hval.2.2.2.2.2; omega⟩
            · intro q' k' hk'
              have hne : k' ≠ k := fun h ↦ by subst h; omega
              simp only [π', hne, and_false, ↓reduceIte]
              exact hval.1 q' k' hk'
            · intro q' hq'
              have hne : q' ≠ q := fun h ↦ by subst h; simp [q] at hq'
              simp only [π', hne, false_and, ↓reduceIte]
              exact hval.2.1 q' hq'
            · intro q' k' hq'
              have hqlam : q.val + 1 ≤ lam := lt_of_lt_of_le hplt (Nat.min_le_right P lam)
              have hne : q' ≠ q := fun h ↦ by subst h; omega
              simp only [π', hne, false_and, ↓reduceIte]
              exact hval.2.2.1 q' k' hq'
            · intro k' hk'
              have hne : k' ≠ k := fun h ↦ by subst h; omega
              have hEq : jobProduction cap k' π' = jobProduction cap k' π := by
                have := jobProduction_addConfig_ne cap π' q hne 1
                rw [hadd] at this; exact this.symm
              rw [hEq]; exact hval.2.2.2.1 k' hk'
          obtain ⟨u, hu, hle⟩ :=
            ihW (W - (p' + 1)) (by omega) (twoTau - scaleWeight lam (p' + 1)) hp hval'
          rw [ite_eq_left htake]
          have hmap :
              (dpTable cap demand lam (p' + 1) k (W - (p' + 1))
                (twoTau - scaleWeight lam (p' + 1))).map (· + cap q k) =
                some (u + cap q k) := by rw [hu]; rfl
          obtain ⟨v, hv, huv⟩ := maxOpt_ge_right (a := _) hmap
          exact ⟨v, hv, by omega⟩

/-- **Lemma 3 (`le:table`, `main.tex:609-628`)**: Complete characterization of `Table` and `Bool`:
1. A valid partial packing `π[p, k, W, τ]` exists iff `dpTable ≠ none`; when it exists, `dpRecover`
   is a valid partial packing maximizing job-`k` production, and `dpTable` equals that maximum.
2. `dpBool = true` iff there exists a valid partial packing satisfying demand `d_k` (in which case
   `dpRecover` satisfies `d_k`). -/
theorem dpTable_spec {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ) (lam : ℕ)
    {p : ℕ} (hp : p ≤ min P lam) (k : Fin K) (W twoTau : ℕ) :
    ((∃ π, PartialPackingValid cap demand lam p k W twoTau π) ↔
      (dpTable cap demand lam p k W twoTau).isSome) ∧
    (∀ v, dpTable cap demand lam p k W twoTau = some v →
      PartialPackingValid cap demand lam p k W twoTau
        (dpRecover cap demand lam p k W twoTau) ∧
      jobProduction cap k (dpRecover cap demand lam p k W twoTau) = v ∧
      ∀ π, PartialPackingValid cap demand lam p k W twoTau π →
        jobProduction cap k π ≤ v) ∧
    (dpBool cap demand lam p k W twoTau = true ↔
      ∃ π, PartialPackingValid cap demand lam p k W twoTau π ∧
        demand k ≤ jobProduction cap k π) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨π, hπ⟩
      obtain ⟨v, hv, _⟩ := dpTable_complete cap demand lam k p W twoTau hp hπ
      simp [hv]
    · intro hsome
      cases htab : dpTable cap demand lam p k W twoTau with
      | none => simp [htab] at hsome
      | some v =>
        exact ⟨dpRecover cap demand lam p k W twoTau,
          (dpTable_sound cap demand lam k p W twoTau hp htab).1⟩
  · intro v htab
    obtain ⟨hval, hprod⟩ := dpTable_sound cap demand lam k p W twoTau hp htab
    refine ⟨hval, hprod, fun π hπ ↦ ?_⟩
    obtain ⟨v', hv', hle⟩ := dpTable_complete cap demand lam k p W twoTau hp hπ
    rw [htab] at hv'
    exact (Option.some.inj hv') ▸ hle
  · simp only [dpBool, optGe_eq_true_iff]
    constructor
    · rintro ⟨v, hv, hdv⟩
      obtain ⟨hval, hprod⟩ := dpTable_sound cap demand lam k p W twoTau hp hv
      exact ⟨dpRecover cap demand lam p k W twoTau, hval, hprod.symm ▸ hdv⟩
    · rintro ⟨π, hval, hdem⟩
      obtain ⟨v, hv, hle⟩ := dpTable_complete cap demand lam k p W twoTau hp hval
      exact ⟨v, hv, hdem.trans hle⟩

/-- When `d_k > 0`, `Bool[0, k, W, τ] = false`, matching Equation `eq:bool_zero` (`main.tex:577`)
and the proof of Lemma 3 (`main.tex:625`). -/
theorem dpBool_zero_eq_false {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ) (lam : ℕ)
    (k : Fin K) (W twoTau : ℕ) (hd : 0 < demand k) :
    dpBool cap demand lam 0 k W twoTau = false := by
  cases h : dpBool cap demand lam 0 k W twoTau with
  | false => rfl
  | true =>
    obtain ⟨π, hval, hdem⟩ := (dpTable_spec cap demand lam (Nat.zero_le _) k W twoTau).2.2.mp h
    have hprod0 : jobProduction cap k π = 0 := by
      simp only [jobProduction]
      exact Finset.sum_eq_zero fun q _ ↦ by rw [hval.2.1 q (Nat.zero_le _), mul_zero]
    omega

/-! ### Exact equivalence with Equation `eq:table_rec` (`main.tex:584`) -/

private theorem foldl_maxOpt_ge_init (m : ℕ) (f : ℕ → Option ℕ) {init : Option ℕ} {u : ℕ}
    (hu : init = some u) :
    ∃ x, (List.range m).foldl (fun acc j ↦ maxOpt acc (f j)) init = some x ∧ u ≤ x := by
  induction m with
  | zero => exact ⟨u, hu, le_rfl⟩
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨x, hx, hux⟩ := ih
    obtain ⟨y, hy, hxy⟩ := maxOpt_ge_left (b := f m) hx
    exact ⟨y, hy, hux.trans hxy⟩

private theorem foldl_maxOpt_ge_mem (m : ℕ) (init : Option ℕ) (f : ℕ → Option ℕ) {j u : ℕ}
    (hj : j < m) (hu : f j = some u) :
    ∃ x, (List.range m).foldl (fun acc j ↦ maxOpt acc (f j)) init = some x ∧ u ≤ x := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · obtain ⟨x, hx, hux⟩ := ih hlt
      obtain ⟨y, hy, hxy⟩ := maxOpt_ge_left (b := f m) hx
      exact ⟨y, hy, hux.trans hxy⟩
    · exact maxOpt_ge_right hu

private theorem maxOpt_eq_some_iff (a b : Option ℕ) (v : ℕ) :
    maxOpt a b = some v ↔
      (a = some v ∨ b = some v) ∧ (∀ u, a = some u → u ≤ v) ∧ (∀ u, b = some u → u ≤ v) := by
  cases a with
  | none =>
    cases b with
    | none => simp [maxOpt]
    | some w =>
      simp only [maxOpt, Option.some.injEq, false_or, reduceCtorEq, false_implies,
        implies_true, true_and, forall_eq']
      exact ⟨fun h ↦ ⟨h, h.le⟩, fun h ↦ h.1⟩
  | some u =>
    cases b with
    | none =>
      simp only [maxOpt, Option.some.injEq, or_false, reduceCtorEq, false_implies,
        implies_true, and_true, forall_eq']
      exact ⟨fun h ↦ ⟨h, h.le⟩, fun h ↦ h.1⟩
    | some w =>
      simp only [maxOpt, Option.some.injEq, forall_eq']
      constructor
      · intro h
        rw [← h]
        rcases max_choice u w with hm | hm
        · exact ⟨Or.inl hm.symm, le_max_left _ _, le_max_right _ _⟩
        · exact ⟨Or.inr hm.symm, le_max_left _ _, le_max_right _ _⟩
      · rintro ⟨rfl | rfl, h1, h2⟩
        · exact max_eq_left h2
        · exact max_eq_right h1

private theorem foldl_maxOpt_some_iff (m : ℕ) (init : Option ℕ) (f : ℕ → Option ℕ) (v : ℕ) :
    (List.range m).foldl (fun acc j ↦ maxOpt acc (f j)) init = some v ↔
      (init = some v ∨ ∃ j < m, f j = some v) ∧
        (∀ u, init = some u → u ≤ v) ∧
        (∀ j < m, ∀ u, f j = some u → u ≤ v) := by
  induction m generalizing v with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, false_and, exists_false,
      or_false, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun h ↦ ⟨h, fun u hu ↦ by rw [h] at hu; exact (Option.some.inj hu).symm.le⟩,
      fun h ↦ h.1⟩
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, maxOpt_eq_some_iff]
    constructor
    · rintro ⟨hprev | hfm, hle_prev, hle_fm⟩
      · obtain ⟨h1, h2, h3⟩ := (ih v).mp hprev
        refine ⟨h1.imp_right fun ⟨j, hj, hfj⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, hfj⟩, h2, ?_⟩
        intro j hj u hu
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact h3 j hlt u hu
        · exact hle_fm u hu
      · refine ⟨Or.inr ⟨m, Nat.lt_succ_self m, hfm⟩, ?_, ?_⟩
        · intro u hu
          obtain ⟨x, hx, hux⟩ := foldl_maxOpt_ge_init m f hu
          exact hux.trans (hle_prev x hx)
        · intro j hj u hu
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · obtain ⟨x, hx, hux⟩ := foldl_maxOpt_ge_mem m init f hlt hu
            exact hux.trans (hle_prev x hx)
          · exact hle_fm u hu
    · rintro ⟨hmem, hinit, hall⟩
      have hprev_le : ∀ u,
          (List.range m).foldl (fun acc j ↦ maxOpt acc (f j)) init = some u → u ≤ v := by
        intro u hu
        rcases ((ih u).mp hu).1 with h1 | ⟨j, hj, hfj⟩
        · exact hinit u h1
        · exact hall j (Nat.lt_succ_of_lt hj) u hfj
      refine ⟨?_, hprev_le, hall m (Nat.lt_succ_self m)⟩
      rcases hmem with h1 | ⟨j, hj, hfj⟩
      · exact Or.inl ((ih v).mpr ⟨Or.inl h1, hinit,
          fun j' hj' u hu ↦ hall j' (Nat.lt_succ_of_lt hj') u hu⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inl ((ih v).mpr ⟨Or.inr ⟨j, hlt, hfj⟩, hinit,
            fun j' hj' u hu ↦ hall j' (Nat.lt_succ_of_lt hj') u hu⟩)
        · exact Or.inr hfj

/-- Exact equivalence with the paper's `j`-loop Equation `eq:table_rec` (`main.tex:584`):
`dpTable(p'+1, k, W, twoTau)` is the maximum over all `0 ≤ j ≤ W / (p'+1)` with
`j · w ≤ twoTau` of `dpTable(p', k, W - j(p'+1), twoTau - jw) + j · c_{p',k}`. -/
theorem dpTable_eq_jLoop {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ) (lam : ℕ)
    {p' : ℕ} (hp : p' < min P lam) (k : Fin K) (W twoTau : ℕ) :
    let q : Fin P := ⟨p', lt_of_lt_of_le hp (Nat.min_le_left P lam)⟩
    let w := scaleWeight lam (p' + 1)
    dpTable cap demand lam (p' + 1) k W twoTau =
      (List.range (W / (p' + 1) + 1)).foldl
        (fun acc j ↦
          if j * w ≤ twoTau then
            maxOpt acc
              ((dpTable cap demand lam p' k (W - j * (p' + 1)) (twoTau - j * w)).map
                (· + j * cap q k))
          else acc)
        none := by
  intro q w
  let f : ℕ → Option ℕ := fun j ↦
    if j * w ≤ twoTau then
      (dpTable cap demand lam p' k (W - j * (p' + 1)) (twoTau - j * w)).map (· + j * cap q k)
    else none
  have hstep_eq : ∀ (acc : Option ℕ) (j : ℕ),
      (if j * w ≤ twoTau then
        maxOpt acc
          ((dpTable cap demand lam p' k (W - j * (p' + 1)) (twoTau - j * w)).map
            (· + j * cap q k))
      else acc) = maxOpt acc (f j) := by
    intro acc j
    dsimp only [f]
    by_cases h : j * w ≤ twoTau
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      cases acc <;> rfl
  simp_rw [hstep_eq]
  -- Helper: any valid `j`-candidate yields a valid partial packing at `(p' + 1, k, W, twoTau)`.
  have hf_to_valid : ∀ {j u : ℕ}, j < W / (p' + 1) + 1 → f j = some u →
      ∃ π', PartialPackingValid cap demand lam (p' + 1) k W twoTau π' ∧
        jobProduction cap k π' = u := by
    intro j u hj hu
    simp only [f] at hu
    split_ifs at hu with hjw
    · cases hsub : dpTable cap demand lam p' k (W - j * (p' + 1)) (twoTau - j * w) with
      | none => simp [hsub] at hu
      | some u' =>
        rw [hsub] at hu
        simp only [Option.map_some, Option.some.injEq] at hu
        subst hu
        have ⟨hval', hprod'⟩ :=
          dpTable_sound cap demand lam k p' (W - j * (p' + 1)) (twoTau - j * w)
            (Nat.le_of_lt hp) hsub
        have hjpW : j * (p' + 1) ≤ W :=
          (Nat.le_div_iff_mul_le (Nat.succ_pos p')).mp (Nat.lt_succ_iff.mp hj)
        refine ⟨addConfig (dpRecover cap demand lam p' k (W - j * (p' + 1)) (twoTau - j * w))
          q k j, partialPackingValid_addConfig cap demand lam p' hp k (Nat.le_succ p') hval'
            (by rw [mul_comm (p' + 1) j, Nat.sub_add_cancel hjpW])
            (by rw [mul_comm (scaleWeight lam (p' + 1)) j, Nat.sub_add_cancel hjw]), ?_⟩
        rw [jobProduction_addConfig_same, hprod']
        ring
  -- Helper: any valid partial packing at `(p' + 1, k, W, twoTau)` yields a `j`-candidate `≥` it.
  have hvalid_to_f : ∀ {π : Packing P K},
      PartialPackingValid cap demand lam (p' + 1) k W twoTau π →
      ∃ j < W / (p' + 1) + 1, ∃ u, f j = some u ∧ jobProduction cap k π ≤ u := by
    intro π hval
    obtain ⟨hjpW, hjw, hval0⟩ := partialPackingValid_clearEntry cap demand lam p' hp k hval
    set j := π q k
    have hj_lt : j < W / (p' + 1) + 1 :=
      Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.succ_pos p')).mpr hjpW)
    obtain ⟨u0, hu0, hle0⟩ :=
      dpTable_complete cap demand lam k p' (W - j * (p' + 1)) (twoTau - j * w)
        (Nat.le_of_lt hp) hval0
    have hprod_eq : jobProduction cap k π =
        jobProduction cap k (clearEntry π q k) + cap q k * j := by
      have := jobProduction_addConfig_same cap (clearEntry π q k) q k j
      rw [addConfig_clearEntry] at this
      exact this
    have hfj_eq : f j = some (u0 + j * cap q k) := by
      dsimp only [f]
      rw [ite_eq_left (hjw : j * w ≤ twoTau), hu0]
      rfl
    refine ⟨j, hj_lt, u0 + j * cap q k, hfj_eq, by nlinarith⟩
  refine Option.ext fun v ↦ ?_
  rw [foldl_maxOpt_some_iff]
  simp only [reduceCtorEq, false_or, false_implies, implies_true, true_and]
  have hspecL := dpTable_spec cap demand lam hp k W twoTau
  constructor
  · intro hL
    obtain ⟨hval, hprod, hmax⟩ := hspecL.2.1 v hL
    have hupper : ∀ j < W / (p' + 1) + 1, ∀ u, f j = some u → u ≤ v := by
      intro j hj u hu
      obtain ⟨π', hval', hprod'⟩ := hf_to_valid hj hu
      exact hprod' ▸ hmax π' hval'
    obtain ⟨j, hj, u, hfu, hle⟩ := hvalid_to_f hval
    have heq : u = v := le_antisymm (hupper j hj u hfu) (hprod ▸ hle)
    exact ⟨⟨j, hj, heq ▸ hfu⟩, hupper⟩
  · rintro ⟨⟨j, hj, hfj⟩, hupper⟩
    obtain ⟨π', hval', hprod'⟩ := hf_to_valid hj hfj
    obtain ⟨vL, hvL, hleL⟩ := dpTable_complete cap demand lam k (p' + 1) W twoTau hp hval'
    obtain ⟨hvalL, hprodL, _⟩ := hspecL.2.1 vL hvL
    obtain ⟨jL, hjL, uL, hfuL, hleL'⟩ := hvalid_to_f hvalL
    have hvL_le : vL ≤ v := (hprodL ▸ hleL').trans (hupper jL hjL uL hfuL)
    have hv_eq : vL = v := le_antisymm hvL_le (hprod' ▸ hleL)
    exact hv_eq ▸ hvL

/-! ### Exact algorithm `Bot-ProgDyn` (Algorithm 1, repaired) and Theorem 6 (`th:dp_lambda`) -/

/-- Exact repaired `Bot-ProgDyn` (`algo:progdyn`): scans `W = 0, ..., λT` for the smallest volume
`W` such that `Bool[min(P, λ), K, W, T] = true`, and recovers `π[min(P, λ), K, W, T]` (or returns
`none` if no such `W` exists). -/
@[expose] def botProgDyn (inst : MultiBotInstance) (lam : ℕ) :
    Option (Packing inst.P inst.K) :=
  let pMax := min inst.P lam
  let kLast : Fin inst.K := ⟨inst.K - 1, Nat.sub_lt inst.hK Nat.one_pos⟩
  let twoT := 2 * inst.T
  match (List.range (lam * inst.T + 1)).find? fun W ↦
      dpBool inst.cap inst.demand lam pMax kLast W twoT with
  | none => none
  | some wMin => some (dpRecover inst.cap inst.demand lam pMax kLast wMin twoT)

private theorem multiBot1PFeasible_iff_partial (inst : MultiBotInstance) (lam W : ℕ)
    (hW : W ≤ lam * inst.T) (π : Packing inst.P inst.K) :
    (MultiBot1PFeasible inst lam inst.T π ∧ packingVolume π ≤ W) ↔
      let kLast : Fin inst.K := ⟨inst.K - 1, Nat.sub_lt inst.hK Nat.one_pos⟩
      PartialPackingValid inst.cap inst.demand lam (min inst.P lam) kLast W (2 * inst.T) π ∧
        inst.demand kLast ≤ jobProduction inst.cap kLast π := by
  let kLast : Fin inst.K := ⟨inst.K - 1, Nat.sub_lt inst.hK Nat.one_pos⟩
  have hkLast : kLast.val = inst.K - 1 := rfl
  constructor
  · rintro ⟨⟨hdem, _, hmax, hscale⟩, hvolW⟩
    refine ⟨⟨?_, ?_, ?_, ?_, hvolW, ?_⟩, hdem kLast⟩
    · intro q k' hk'; have := k'.isLt; omega
    · intro q hq
      have hgt : lam < q.val + 1 := by omega
      exact (packingMax_le_iff π).mp hmax q kLast hgt
    · intro q k' hq
      exact (packingMax_le_iff π).mp hmax q k' hq
    · intro k' _; exact hdem k'
    · exact (packingScale_le_nat_iff lam π inst.T).mp hscale
  · rintro ⟨hval, hdemLast⟩
    refine ⟨⟨?_, hval.2.2.2.2.1.trans hW, ?_, ?_⟩, hval.2.2.2.2.1⟩
    · intro k'
      by_cases heq : k' = kLast
      · exact heq ▸ hdemLast
      · have hne : k'.val ≠ inst.K - 1 := fun h ↦ heq (Fin.ext h)
        have hlt : k'.val < kLast.val := by have := k'.isLt; omega
        exact hval.2.2.2.1 k' hlt
    · exact (packingMax_le_iff π).mpr fun p k' hp ↦ hval.2.2.1 p k' hp
    · exact (packingScale_le_nat_iff lam π inst.T).mpr hval.2.2.2.2.2

private theorem find?_range_lt_false (pred : ℕ → Bool) :
    ∀ (n m : ℕ), (List.range n).find? pred = some m → ∀ w < m, pred w = false := by
  intro n
  induction n with
  | zero => intro m hm; simp at hm
  | succ n ih =>
    intro m hm w hw
    rw [List.range_succ, List.find?_append] at hm
    cases hleft : (List.range n).find? pred with
    | some m' =>
      rw [hleft] at hm
      simp only [Option.some_or, Option.some.injEq] at hm
      exact ih m' hleft w (hm ▸ hw)
    | none =>
      rw [hleft, Option.none_or] at hm
      simp only [List.find?_cons] at hm
      cases hpn : pred n with
      | true =>
        rw [hpn] at hm
        simp only [Option.some.injEq] at hm
        subst hm
        exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hleft w (List.mem_range.mpr hw))
      | false =>
        rw [hpn] at hm
        simp at hm

/-- **Theorem 6 (`th:dp_lambda`, correctness, `main.tex:688-698`)**: `botProgDyn inst λ` returns
`some π` if and only if `Multi_Bot_1P[λ, T]` is feasible, and in that case `π` is an optimal
(minimum-volume) solution of `Multi_Bot_1P[λ, T]`. -/
theorem botProgDyn_spec (inst : MultiBotInstance) (lam : ℕ) :
    ((∃ π, MultiBot1PFeasible inst lam inst.T π) ↔ (botProgDyn inst lam).isSome) ∧
    (∀ π, botProgDyn inst lam = some π → IsOptMultiBot1P inst lam inst.T π) := by
  let pMax := min inst.P lam
  let kLast : Fin inst.K := ⟨inst.K - 1, Nat.sub_lt inst.hK Nat.one_pos⟩
  let pred : ℕ → Bool := fun W ↦ dpBool inst.cap inst.demand lam pMax kLast W (2 * inst.T)
  have hpred_iff : ∀ W ≤ lam * inst.T,
      pred W = true ↔ ∃ π, MultiBot1PFeasible inst lam inst.T π ∧ packingVolume π ≤ W := by
    intro W hW
    rw [(dpTable_spec inst.cap inst.demand lam le_rfl kLast W (2 * inst.T)).2.2]
    exact exists_congr fun π ↦ (multiBot1PFeasible_iff_partial inst lam W hW π).symm
  have hbot_eq : botProgDyn inst lam =
      match (List.range (lam * inst.T + 1)).find? pred with
      | none => none
      | some wMin => some (dpRecover inst.cap inst.demand lam pMax kLast wMin (2 * inst.T)) := rfl
  rw [hbot_eq]
  constructor
  · constructor
    · rintro ⟨π, hπ⟩
      have hpred : pred (packingVolume π) = true :=
        (hpred_iff (packingVolume π) hπ.2.1).mpr ⟨π, hπ, le_rfl⟩
      have hmem : packingVolume π ∈ List.range (lam * inst.T + 1) :=
        List.mem_range.mpr (Nat.lt_succ_of_le hπ.2.1)
      cases hfind : (List.range (lam * inst.T + 1)).find? pred with
      | none => exact absurd (List.find?_eq_none.mp hfind _ hmem) (by simp [hpred])
      | some wMin => simp
    · intro hsome
      cases hfind : (List.range (lam * inst.T + 1)).find? pred with
      | none => rw [hfind] at hsome; simp at hsome
      | some wMin =>
        have hW : wMin ≤ lam * inst.T :=
          Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hfind))
        obtain ⟨π, hπ, _⟩ := (hpred_iff wMin hW).mp (List.find?_some hfind)
        exact ⟨π, hπ⟩
  · intro π hres
    cases hfind : (List.range (lam * inst.T + 1)).find? pred with
    | none => rw [hfind] at hres; simp at hres
    | some wMin =>
      rw [hfind] at hres
      simp only [Option.some.injEq] at hres
      subst hres
      have hW : wMin ≤ lam * inst.T :=
        Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hfind))
      have hpw : pred wMin = true := List.find?_some hfind
      simp only [pred, dpBool, optGe_eq_true_iff] at hpw
      obtain ⟨v, hv, hdv⟩ := hpw
      obtain ⟨hval, hprod, _⟩ :=
        (dpTable_spec inst.cap inst.demand lam le_rfl kLast wMin (2 * inst.T)).2.1 v hv
      have hfeas_vol :
          MultiBot1PFeasible inst lam inst.T
            (dpRecover inst.cap inst.demand lam pMax kLast wMin (2 * inst.T)) ∧
          packingVolume (dpRecover inst.cap inst.demand lam pMax kLast wMin (2 * inst.T)) ≤
            wMin :=
        (multiBot1PFeasible_iff_partial inst lam wMin hW _).mpr ⟨hval, hprod.symm ▸ hdv⟩
      refine ⟨hfeas_vol.1, fun π' hπ' ↦ ?_⟩
      have hwMin_le : wMin ≤ packingVolume π' := by
        by_contra hlt
        have hpred' : pred (packingVolume π') = true :=
          (hpred_iff (packingVolume π') hπ'.2.1).mpr ⟨π', hπ', le_rfl⟩
        have hfalse := find?_range_lt_false pred _ wMin hfind (packingVolume π')
          (Nat.lt_of_not_ge hlt)
        rw [hpred'] at hfalse
        cases hfalse
      exact hfeas_vol.2.trans hwMin_le

/-! ### Exact operation counts and `CostIsBigO` bounds for `Bot-ProgDyn` (`th:dp_lambda`) -/

/-- Exact arithmetic/comparison operation count of the bottom-up `j`-loop `Bot-ProgDyn`
(`algo:progdyn` with `eq:table_rec`) on `(K, P, T, λ)`. -/
@[expose] def botProgDynJLoopOps (K P T lam : ℕ) : ℕ :=
  let pMax := min P lam
  let Wmax := lam * T
  let twoT := 2 * T
  K * ((Wmax + 1) * (twoT + 1) +
      ∑ p ∈ Finset.range pMax, ∑ W ∈ Finset.range (Wmax + 1), (twoT + 1) * (W / (p + 1) + 1)) +
    (Wmax + 1) + (K * (pMax + 1) + Wmax)

/-- Exact arithmetic/comparison operation count of the equivalent `O(1)`-transition bottom-up DP
(computing the identical `dpTable` by `dpTable_eq_jLoop`). -/
@[expose] def botProgDynFastOps (K P T lam : ℕ) : ℕ :=
  let pMax := min P lam
  let Wmax := lam * T
  let twoT := 2 * T
  K * (pMax + 1) * (Wmax + 1) * (twoT + 1) + (Wmax + 1) + (K * (pMax + 1) + Wmax)

/-- Explicit polynomial upper bound on `botProgDynJLoopOps`: for `K, T, λ ≥ 1`,
`botProgDynJLoopOps K P T lam ≤ 40 * lam^3 * T^3 * K`. -/
theorem botProgDynJLoopOps_le (K P T lam : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) (hlam : 1 ≤ lam) :
    botProgDynJLoopOps K P T lam ≤ 40 * (lam ^ 3 * T ^ 3 * K) := by
  unfold botProgDynJLoopOps
  dsimp only
  set pMax := min P lam
  set Wmax := lam * T
  set twoT := 2 * T
  have hpMax : pMax ≤ lam := Nat.min_le_right P lam
  have hW1 : Wmax + 1 ≤ 2 * (lam * T) := by have : 1 ≤ lam * T := Nat.mul_pos hlam hT; omega
  have ht1 : twoT + 1 ≤ 3 * T := by omega
  have hl3 : lam ≤ lam ^ 3 := by
    calc lam = lam * 1 * 1 := by ring
      _ ≤ lam * lam * lam := Nat.mul_le_mul (Nat.mul_le_mul_left _ hlam) hlam
      _ = lam ^ 3 := by ring
  have ht3 : T ≤ T ^ 3 := by
    calc T = T * 1 * 1 := by ring
      _ ≤ T * T * T := Nat.mul_le_mul (Nat.mul_le_mul_left _ hT) hT
      _ = T ^ 3 := by ring
  have hlayerPos : ∑ p ∈ Finset.range pMax, ∑ W ∈ Finset.range (Wmax + 1),
      (twoT + 1) * (W / (p + 1) + 1) ≤
      lam * (Wmax + 1) * ((twoT + 1) * (Wmax + 1)) := by
    calc ∑ p ∈ Finset.range pMax, ∑ W ∈ Finset.range (Wmax + 1),
          (twoT + 1) * (W / (p + 1) + 1)
        ≤ ∑ _p ∈ Finset.range pMax, ∑ _W ∈ Finset.range (Wmax + 1),
            (twoT + 1) * (Wmax + 1) := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun W hW ↦ ?_
          have hWle : W ≤ Wmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hW)
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right ((Nat.div_le_self W _).trans hWle) 1)
      _ = pMax * ((Wmax + 1) * ((twoT + 1) * (Wmax + 1))) := by simp
      _ ≤ lam * (Wmax + 1) * ((twoT + 1) * (Wmax + 1)) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_right _ hpMax
  have hL : (Wmax + 1) * (twoT + 1) + lam * (Wmax + 1) * ((twoT + 1) * (Wmax + 1)) ≤
      30 * (lam ^ 3 * T ^ 3) := by
    have h1 : (Wmax + 1) * (twoT + 1) ≤ 6 * (lam * T ^ 2) := by
      calc (Wmax + 1) * (twoT + 1)
          ≤ (2 * (lam * T)) * (3 * T) := Nat.mul_le_mul hW1 ht1
        _ = 6 * (lam * T ^ 2) := by ring
    have h2 : lam * (Wmax + 1) * ((twoT + 1) * (Wmax + 1)) ≤ 12 * (lam ^ 3 * T ^ 3) := by
      have hsq : (Wmax + 1) * (Wmax + 1) ≤ 4 * (lam ^ 2 * T ^ 2) := by
        calc (Wmax + 1) * (Wmax + 1)
            ≤ (2 * (lam * T)) * (2 * (lam * T)) := Nat.mul_le_mul hW1 hW1
          _ = 4 * (lam ^ 2 * T ^ 2) := by ring
      calc lam * (Wmax + 1) * ((twoT + 1) * (Wmax + 1))
          = lam * ((twoT + 1) * ((Wmax + 1) * (Wmax + 1))) := by ring
        _ ≤ lam * ((3 * T) * (4 * (lam ^ 2 * T ^ 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul ht1 hsq)
        _ = 12 * (lam ^ 3 * T ^ 3) := by ring
    have hmon1 : lam * T ^ 2 ≤ lam ^ 3 * T ^ 3 :=
      Nat.mul_le_mul hl3 (by calc T ^ 2 = T ^ 2 * 1 := by ring
                                _ ≤ T ^ 2 * T := Nat.mul_le_mul_left _ hT
                                _ = T ^ 3 := by ring)
    nlinarith
  have hmain : K * ((Wmax + 1) * (twoT + 1) +
      ∑ p ∈ Finset.range pMax, ∑ W ∈ Finset.range (Wmax + 1),
        (twoT + 1) * (W / (p + 1) + 1)) ≤ 30 * (lam ^ 3 * T ^ 3 * K) := by
    calc K * ((Wmax + 1) * (twoT + 1) +
          ∑ p ∈ Finset.range pMax, ∑ W ∈ Finset.range (Wmax + 1),
            (twoT + 1) * (W / (p + 1) + 1))
        ≤ K * (30 * (lam ^ 3 * T ^ 3)) :=
          Nat.mul_le_mul_left _ ((Nat.add_le_add_left hlayerPos _).trans hL)
      _ = 30 * (lam ^ 3 * T ^ 3 * K) := by ring
  have hlamT_le : Wmax ≤ lam ^ 3 * T ^ 3 * K :=
    (Nat.mul_le_mul hl3 ht3).trans (Nat.le_mul_of_pos_right _ hK)
  have hKp_le : K * (pMax + 1) ≤ 2 * (lam ^ 3 * T ^ 3 * K) := by
    have hp1 : pMax + 1 ≤ 2 * lam := by omega
    have hlam_le : lam ≤ lam ^ 3 * T ^ 3 :=
      (Nat.le_mul_of_pos_right _ hT).trans (Nat.mul_le_mul hl3 ht3)
    calc K * (pMax + 1) ≤ K * (2 * lam) := Nat.mul_le_mul_left _ hp1
      _ ≤ K * (2 * (lam ^ 3 * T ^ 3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlam_le)
      _ = 2 * (lam ^ 3 * T ^ 3 * K) := by ring
  have h1le : 1 ≤ lam ^ 3 * T ^ 3 * K :=
    Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hK
  omega

/-- Explicit polynomial upper bound on `botProgDynFastOps`: for `K, T, λ ≥ 1`,
`botProgDynFastOps K P T lam ≤ 20 * lam^2 * T^2 * K`. -/
theorem botProgDynFastOps_le (K P T lam : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) (hlam : 1 ≤ lam) :
    botProgDynFastOps K P T lam ≤ 20 * (lam ^ 2 * T ^ 2 * K) := by
  unfold botProgDynFastOps
  dsimp only
  set pMax := min P lam
  set Wmax := lam * T
  set twoT := 2 * T
  have hpMax : pMax ≤ lam := Nat.min_le_right P lam
  have hp1 : pMax + 1 ≤ 2 * lam := by omega
  have hW1 : Wmax + 1 ≤ 2 * (lam * T) := by have : 1 ≤ lam * T := Nat.mul_pos hlam hT; omega
  have ht1 : twoT + 1 ≤ 3 * T := by omega
  have hdp : K * (pMax + 1) * (Wmax + 1) * (twoT + 1) ≤ 12 * (lam ^ 2 * T ^ 2 * K) := by
    calc K * (pMax + 1) * (Wmax + 1) * (twoT + 1)
        ≤ K * (2 * lam) * (2 * (lam * T)) * (3 * T) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) hW1) ht1
      _ = 12 * (lam ^ 2 * T ^ 2 * K) := by ring
  have hlamT_le : Wmax ≤ lam ^ 2 * T ^ 2 * K :=
    (Nat.mul_le_mul (by nlinarith) (by nlinarith)).trans (Nat.le_mul_of_pos_right _ hK)
  have hKp_le : K * (pMax + 1) ≤ 2 * (lam ^ 2 * T ^ 2 * K) := by
    have hlam_le : lam ≤ lam ^ 2 * T ^ 2 :=
      (Nat.le_mul_of_pos_right _ hT).trans (Nat.mul_le_mul (by nlinarith) (by nlinarith))
    calc K * (pMax + 1) ≤ K * (2 * lam) := Nat.mul_le_mul_left _ hp1
      _ ≤ K * (2 * (lam ^ 2 * T ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlam_le)
      _ = 2 * (lam ^ 2 * T ^ 2 * K) := by ring
  have h1le : 1 ≤ lam ^ 2 * T ^ 2 * K :=
    Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hK
  omega

/-- **Theorem 6 (`th:dp_lambda`, `j`-loop complexity, `main.tex:689`)**: The `j`-loop
`Bot-ProgDyn` algorithm runs in `O(λ³ T³ K)` operations (`Cslib.CostIsBigO`). -/
theorem botProgDyn_jLoop_cost_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun s : ℕ × ℕ × ℕ ↦ ((s.1 ^ 3 * s.2.1 ^ 3 * s.2.2 : ℕ) : ℝ))
      (fun x : MultiBotInstance × {lam : ℕ // 1 ≤ lam} ↦ (x.2.val, x.1.T, x.1.K))
      (fun x ↦ botProgDynJLoopOps x.1.K x.1.P x.1.T x.2.val) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun s : ℕ × ℕ × ℕ ↦ 40 * (s.1 ^ 3 * s.2.1 ^ 3 * s.2.2)) ?_ ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul_left 40
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hab.1 3)
        (Nat.pow_le_pow_left hab.2.1 3)) hab.2.2)
  · refine Asymptotics.IsBigO.of_bound 40 ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  · intro x
    exact botProgDynJLoopOps_le x.1.K x.1.P x.1.T x.2.val x.1.hK x.1.hT x.2.property

/-- **Theorem 6 (`th:dp_lambda`, fast `O(1)`-transition complexity)**: The equivalent
`O(1)`-transition DP runs in `O(λ² T² K)` operations (and hence `O(λ³ T³ K)`). -/
theorem botProgDyn_fast_cost_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun s : ℕ × ℕ × ℕ ↦ ((s.1 ^ 2 * s.2.1 ^ 2 * s.2.2 : ℕ) : ℝ))
      (fun x : MultiBotInstance × {lam : ℕ // 1 ≤ lam} ↦ (x.2.val, x.1.T, x.1.K))
      (fun x ↦ botProgDynFastOps x.1.K x.1.P x.1.T x.2.val) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun s : ℕ × ℕ × ℕ ↦ 20 * (s.1 ^ 2 * s.2.1 ^ 2 * s.2.2)) ?_ ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul_left 20
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hab.1 2)
        (Nat.pow_le_pow_left hab.2.1 2)) hab.2.2)
  · refine Asymptotics.IsBigO.of_bound 20 ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  · intro x
    exact botProgDynFastOps_le x.1.K x.1.P x.1.T x.2.val x.1.hK x.1.hT x.2.property

/-! ### Formalization Note 1: Counterexample to literal Algorithm 1 (`main.tex:677-681`) -/

/-- Concrete `Multi_Bot` instance (`K = 1, P = 2, T = 2, c = 1, d = 1`) satisfying all standing
hypotheses (including `d_k > 0`) on which literal Algorithm 1 (`Recover(λ, K, λT, T)` without
minimizing `W`) returns a non-optimal packing of volume `2` instead of `1`. -/
@[expose] def counterexampleAlgo1Inst : MultiBotInstance where
  K := 1
  P := 2
  T := 2
  hK := by decide
  hP := by decide
  hT := by decide
  cap _ _ := 1
  demand _ := 1
  exists_pos_cap _ := ⟨⟨0, by decide⟩, by decide⟩

/-- **Formalization Note 1 (`algo:progdyn`, `main.tex:677-681`)**: On `counterexampleAlgo1Inst`
with `λ = 1 = H* < 3P`, returning `Recover(min(P, λ), K, λT, T)` yields a packing of volume `2`,
which is strictly suboptimal for `Multi_Bot_1P[1, 2]` (optimal volume `1`) and strictly exceeds
`vol(π*) = 1` for an optimal `Multi_Bot` schedule `x*`. Scanning for the smallest feasible `W`
(as in `botProgDyn`) repairs Algorithm 1 while preserving the asymptotic running time. -/
theorem literal_algo1_not_optimal :
    let πLit := dpRecover counterexampleAlgo1Inst.cap counterexampleAlgo1Inst.demand 1 1
      ⟨0, counterexampleAlgo1Inst.hK⟩ 2 4
    let πOpt : Packing counterexampleAlgo1Inst.P counterexampleAlgo1Inst.K :=
      fun p _ ↦ if p.val = 0 then 1 else 0
    let xStar : Schedule counterexampleAlgo1Inst.P counterexampleAlgo1Inst.K
      counterexampleAlgo1Inst.T := fun p _ t ↦ if p.val = 0 ∧ t.val = 0 then 1 else 0
    IsOptSchedule counterexampleAlgo1Inst xStar ∧
    optH counterexampleAlgo1Inst = 1 ∧
    MultiBot1PFeasible counterexampleAlgo1Inst 1 2 πOpt ∧
    packingVolume πOpt = 1 ∧
    packingVolume (associatedPacking xStar) = 1 ∧
    packingVolume πLit = 2 ∧
    ¬ IsOptMultiBot1P counterexampleAlgo1Inst 1 2 πLit := by
  dsimp only
  let k0 : Fin counterexampleAlgo1Inst.K := ⟨0, counterexampleAlgo1Inst.hK⟩
  let πLit := dpRecover counterexampleAlgo1Inst.cap counterexampleAlgo1Inst.demand 1 1 k0 2 4
  let πOpt : Packing counterexampleAlgo1Inst.P counterexampleAlgo1Inst.K :=
    fun p _ ↦ if p.val = 0 then 1 else 0
  let xStar : Schedule counterexampleAlgo1Inst.P counterexampleAlgo1Inst.K
    counterexampleAlgo1Inst.T := fun p _ t ↦ if p.val = 0 ∧ t.val = 0 then 1 else 0
  have hxStar_feas : ScheduleFeasible counterexampleAlgo1Inst xStar := by
    intro k; fin_cases k; decide
  have hxStar_mk : scheduleMakespan xStar = 1 := by decide
  have hoptH_eq : optH counterexampleAlgo1Inst = 1 := by
    refine le_antisymm (hxStar_mk ▸ optH_le counterexampleAlgo1Inst hxStar_feas) ?_
    obtain ⟨x, hxFeas, hxOpt⟩ := exists_optSchedule counterexampleAlgo1Inst
    rw [← hxOpt]
    by_contra hlt
    have h0 : scheduleMakespan x = 0 := by omega
    have hvol0 : packingVolume (associatedPacking x) = 0 := by
      have hle := packingVolume_associatedPacking_le x
      rw [h0, mul_zero] at hle
      exact Nat.le_zero.mp hle
    have hdem := (scheduleFeasible_iff_associatedPacking counterexampleAlgo1Inst x).mp hxFeas k0
    have hle_vol : ∑ p : Fin counterexampleAlgo1Inst.P,
        counterexampleAlgo1Inst.cap p k0 * associatedPacking x p k0 ≤
        packingVolume (associatedPacking x) := by
      calc ∑ p : Fin counterexampleAlgo1Inst.P,
            counterexampleAlgo1Inst.cap p k0 * associatedPacking x p k0
          ≤ ∑ p : Fin counterexampleAlgo1Inst.P, (p.val + 1) * associatedPacking x p k0 :=
            Finset.sum_le_sum fun p _ ↦ Nat.mul_le_mul_right _ (Nat.succ_pos _)
        _ ≤ packingVolume (associatedPacking x) :=
            Finset.single_le_sum
              (f := fun k' : Fin counterexampleAlgo1Inst.K ↦
                ∑ p : Fin counterexampleAlgo1Inst.P, (p.val + 1) * associatedPacking x p k')
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k0)
    have hd1 : counterexampleAlgo1Inst.demand k0 = 1 := rfl
    omega
  have hπOpt_feas : MultiBot1PFeasible counterexampleAlgo1Inst 1 2 πOpt := by
    refine ⟨fun k ↦ by fin_cases k; decide, by decide, by decide, ?_⟩
    rw [packingScale_le_nat_iff]; decide
  have hvol_πLit : packingVolume πLit = 2 := by
    have hspec := dpTable_spec counterexampleAlgo1Inst.cap counterexampleAlgo1Inst.demand 1
      (p := 1) (by decide) k0 2 4
    let π2 : Packing counterexampleAlgo1Inst.P counterexampleAlgo1Inst.K :=
      fun p _ ↦ if p.val = 0 then 2 else 0
    have hval2 : PartialPackingValid counterexampleAlgo1Inst.cap counterexampleAlgo1Inst.demand 1 1
        k0 2 4 π2 := by
      refine ⟨fun _ k' h ↦ by fin_cases k'; simp [k0] at h, fun q hq ↦ ?_, fun q _ hq ↦ ?_,
        fun k' h ↦ by fin_cases k'; simp [k0] at h, by decide, by decide⟩
      · have hne : q.val ≠ 0 := by omega
        simp [π2, hne]
      · have hne : q.val ≠ 0 := by omega
        simp [π2, hne]
    obtain ⟨v, hv, hle⟩ := dpTable_complete counterexampleAlgo1Inst.cap
      counterexampleAlgo1Inst.demand 1 k0 1 2 4 (by decide) hval2
    obtain ⟨hvalLit, hprodLit, _⟩ := hspec.2.1 v hv
    have hprod2 : jobProduction counterexampleAlgo1Inst.cap k0 π2 = 2 := by decide
    have hprod_le_vol : jobProduction counterexampleAlgo1Inst.cap k0 πLit ≤ packingVolume πLit := by
      calc jobProduction counterexampleAlgo1Inst.cap k0 πLit
          ≤ ∑ p : Fin counterexampleAlgo1Inst.P, (p.val + 1) * πLit p k0 :=
            Finset.sum_le_sum fun p _ ↦ Nat.mul_le_mul_right _ (Nat.succ_pos _)
        _ ≤ packingVolume πLit :=
            Finset.single_le_sum
              (f := fun k' : Fin counterexampleAlgo1Inst.K ↦
                ∑ p : Fin counterexampleAlgo1Inst.P, (p.val + 1) * πLit p k')
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k0)
    have hvol_le : packingVolume πLit ≤ 2 := hvalLit.2.2.2.2.1
    change jobProduction counterexampleAlgo1Inst.cap k0 πLit = v at hprodLit
    omega
  refine ⟨⟨hxStar_feas, hxStar_mk.trans hoptH_eq.symm⟩, hoptH_eq, hπOpt_feas, by decide,
    by decide, hvol_πLit, fun hopt ↦ ?_⟩
  have hle := hopt.2 πOpt hπOpt_feas
  have hvolOpt : packingVolume πOpt = 1 := by decide
  change packingVolume πLit ≤ packingVolume πOpt at hle
  omega

end Papers.arxiv_2401_00419
