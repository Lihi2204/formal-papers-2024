module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsófia Dornai, Miklós Pintér, "TU-games
   with utilities: the prenucleolus and its characterization set", arXiv:2407.15372 (v1),
   https://arxiv.org/abs/2407.15372. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Bargaining
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2407_15372.LexOrder

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# TU-Games with Utility Functions: Core Definitions and Foundational API

This module introduces the foundational definitions and API for transferable-utility cooperative
games with restricted cooperation and utility functions from Sections 2, 3, 4, and 8 of Dornai
and Pintér (`arXiv:2407.15372v1`):

- Feasible coalition collections (`IsFeasibleCoalitions`, `nontrivialCoalitions`), TU-games
  (`IsTUGame`), preimputations (`preimputations`), imputations (`imputations`), coalitional
  payoffs (`coalitionSum`), excesses (`excess`), characteristic vectors (`charVec`), and balanced
  coalition systems (`IsBalancingWeights`, `IsBalancedSystem`).
- Utility function families (`IsUtilityFn`), common open-interval range (`utilityRange`), local
  inverse (`uInv`), range trichotomy (`utilityRange_trichotomy`), and concrete utility examples
  (`idUtility`, `percapitaUtility`, `shiftUtility`, `arctanUtility`,
  `reciprocalPercapitaUtility`).
- $\mathbf{u}$-excesses (`uExcess`, `uExcessVec`), $\mathbf{u}$-prenucleolus (`uPrenucleolus`),
  $\mathbf{u}$-core (`uCore`, bridged to `GameTheory.InCore`), $\mathbf{u}$-balancedness
  (`IsUBalanced`), partitions (`feasiblePartitions`), classical essential coalitions
  (`IsEssential`, `essentialCoalitions`), and $\mathbf{u}$-essential coalitions
  (`IsUEssential`, `uEssentialCoalitions`).

## Main declarations

- `Papers.«arxiv-2407.15372».IsFeasibleCoalitions`,
  `Papers.«arxiv-2407.15372».nontrivialCoalitions`, `Papers.«arxiv-2407.15372».IsTUGame`,
  `Papers.«arxiv-2407.15372».preimputations`, `Papers.«arxiv-2407.15372».imputations`,
  `Papers.«arxiv-2407.15372».excess`, `Papers.«arxiv-2407.15372».charVec`,
  `Papers.«arxiv-2407.15372».IsBalancingWeights`, `Papers.«arxiv-2407.15372».IsBalancedSystem`.
- `Papers.«arxiv-2407.15372».IsUtilityFn`, `Papers.«arxiv-2407.15372».utilityRange`,
  `Papers.«arxiv-2407.15372».uInv`, `Papers.«arxiv-2407.15372».utilityRange_trichotomy`.
- `Papers.«arxiv-2407.15372».uExcess`, `Papers.«arxiv-2407.15372».uExcessVec`,
  `Papers.«arxiv-2407.15372».uPrenucleolus`, `Papers.«arxiv-2407.15372».uCore`,
  `Papers.«arxiv-2407.15372».uCore_id_univ_eq_inCore`,
  `Papers.«arxiv-2407.15372».IsUBalanced`, `Papers.«arxiv-2407.15372».feasiblePartitions`,
  `Papers.«arxiv-2407.15372».IsEssential`, `Papers.«arxiv-2407.15372».IsUEssential`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15372v1`):
- Section 2 (`\label{sec:Pre}`), lines 179–233.
- Section 3 (`\label{sec:u}`), `\label{def:uf}`, `\label{def:upren}`, Example (lines 262–273),
  and `\label{def:ucore}`.
- Section 4 (`\label{sec:balanced}`), `\label{eq:balancedGame}` (lines 287–301).
- Section 8 (`\label{sec:essential}`), `\label{def:ess}` and `\label{def:u-ess}`.
-/

public section

namespace Papers.arxiv_2407_15372

open scoped BigOperators

section BasicDefs

variable {N : Type*}

/-- A characteristic function `v : Finset N → ℝ` defines a TU-game if `v ∅ = 0`. -/
def IsTUGame (v : Finset N → ℝ) : Prop :=
  v ∅ = 0

theorem isTUGame_def (v : Finset N → ℝ) : IsTUGame v = (v ∅ = 0) := by
  rfl

@[simp]
theorem isTUGame_iff {v : Finset N → ℝ} : IsTUGame v ↔ v ∅ = 0 :=
  Iff.rfl

/-- The coalitional payoff sum `x(S) = ∑ i ∈ S, x i`. -/
def coalitionSum (x : N → ℝ) (S : Finset N) : ℝ :=
  ∑ i ∈ S, x i

theorem coalitionSum_def (x : N → ℝ) (S : Finset N) :
    coalitionSum x S = ∑ i ∈ S, x i := by
  rfl

@[simp]
theorem coalitionSum_apply (x : N → ℝ) (S : Finset N) :
    coalitionSum x S = ∑ i ∈ S, x i := by
  rfl

theorem coalitionSum_empty (x : N → ℝ) : coalitionSum x ∅ = 0 := by
  simp [coalitionSum]

theorem coalitionSum_singleton (x : N → ℝ) (i : N) : coalitionSum x {i} = x i := by
  simp [coalitionSum]

theorem coalitionSum_add (x y : N → ℝ) (S : Finset N) :
    coalitionSum (x + y) S = coalitionSum x S + coalitionSum y S := by
  simp [coalitionSum, Finset.sum_add_distrib]

theorem coalitionSum_sub (x y : N → ℝ) (S : Finset N) :
    coalitionSum (x - y) S = coalitionSum x S - coalitionSum y S := by
  simp [coalitionSum, Finset.sum_sub_distrib]

theorem coalitionSum_smul (c : ℝ) (x : N → ℝ) (S : Finset N) :
    coalitionSum (c • x) S = c * coalitionSum x S := by
  simp [coalitionSum, Finset.mul_sum]

/-- The excess `e_v(S, x) = v(S) - x(S)` of coalition `S` at payoff vector `x`. -/
def excess (v : Finset N → ℝ) (S : Finset N) (x : N → ℝ) : ℝ :=
  v S - coalitionSum x S

theorem excess_def (v : Finset N → ℝ) (S : Finset N) (x : N → ℝ) :
    excess v S x = v S - coalitionSum x S := by
  rfl

@[simp]
theorem excess_apply (v : Finset N → ℝ) (S : Finset N) (x : N → ℝ) :
    excess v S x = v S - coalitionSum x S := by
  rfl

theorem excess_affine_comb (v : Finset N → ℝ) (S : Finset N) (x y : N → ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    excess v S (a • x + b • y) = a * excess v S x + b * excess v S y := by
  simp only [excess_apply, coalitionSum_add, coalitionSum_smul]
  have hv : v S = a * v S + b * v S := by
    calc v S = (a + b) * v S := by rw [hab, one_mul]
      _ = a * v S + b * v S := add_mul a b (v S)
  linarith

/-- Inverse `u_S⁻¹` of `u_S` on `R_u`. -/
noncomputable def uInv (u : Finset N → ℝ → ℝ) (S : Finset N) : ℝ → ℝ :=
  Function.invFun (u S)

theorem uInv_def (u : Finset N → ℝ → ℝ) (S : Finset N) :
    uInv u S = Function.invFun (u S) := by
  rfl

/-- The `u`-excess `u_S(e_v(S, x))` of coalition `S` at payoff vector `x`. -/
def uExcess (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) (S : Finset N) (x : N → ℝ) : ℝ :=
  u S (excess v S x)

theorem uExcess_def (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) (S : Finset N) (x : N → ℝ) :
    uExcess v u S x = u S (excess v S x) := by
  rfl

@[simp]
theorem uExcess_apply (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) (S : Finset N) (x : N → ℝ) :
    uExcess v u S x = u S (excess v S x) := by
  rfl

end BasicDefs

section FinsetDefs

variable {N : Type*} [Fintype N]

/-- A coalition collection `𝒜 ⊆ 𝒫(N)` is a set of feasible coalitions if `∅ ∈ 𝒜` and
`N ∈ 𝒜`. -/
def IsFeasibleCoalitions (𝒜 : Finset (Finset N)) : Prop :=
  ∅ ∈ 𝒜 ∧ Finset.univ ∈ 𝒜

theorem isFeasibleCoalitions_def (𝒜 : Finset (Finset N)) :
    IsFeasibleCoalitions 𝒜 = (∅ ∈ 𝒜 ∧ Finset.univ ∈ 𝒜) := by
  rfl

@[simp]
theorem isFeasibleCoalitions_iff {𝒜 : Finset (Finset N)} :
    IsFeasibleCoalitions 𝒜 ↔ ∅ ∈ 𝒜 ∧ Finset.univ ∈ 𝒜 :=
  Iff.rfl

/-- The set of preimputations `I*(v) = {x ∈ ℝ^N | x(N) = v(N)}`. -/
def preimputations (v : Finset N → ℝ) : Set (N → ℝ) :=
  {x | coalitionSum x Finset.univ = v Finset.univ}

theorem preimputations_def (v : Finset N → ℝ) :
    preimputations v = {x | coalitionSum x Finset.univ = v Finset.univ} := by
  rfl

@[simp]
theorem mem_preimputations_iff {v : Finset N → ℝ} {x : N → ℝ} :
    x ∈ preimputations v ↔ coalitionSum x Finset.univ = v Finset.univ :=
  Iff.rfl

theorem preimputations_nonempty [Nonempty N] (v : Finset N → ℝ) :
    (preimputations v).Nonempty := by
  classical
  let i₀ : N := Classical.arbitrary N
  refine ⟨fun i ↦ if i = i₀ then v Finset.univ else 0, ?_⟩
  simp [preimputations, coalitionSum]

/-- The set of imputations `I(v) = {x ∈ I*(v) | ∀ {i} ∈ 𝒜, x_i ≥ v({i})}`. -/
def imputations (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) : Set (N → ℝ) :=
  {x ∈ preimputations v | ∀ i : N, ({i} : Finset N) ∈ 𝒜 → v {i} ≤ x i}

theorem imputations_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) :
    imputations 𝒜 v =
      {x ∈ preimputations v | ∀ i : N, ({i} : Finset N) ∈ 𝒜 → v {i} ≤ x i} := by
  rfl

@[simp]
theorem mem_imputations_iff {𝒜 : Finset (Finset N)} {v : Finset N → ℝ} {x : N → ℝ} :
    x ∈ imputations 𝒜 v ↔
      x ∈ preimputations v ∧ ∀ i : N, ({i} : Finset N) ∈ 𝒜 → v {i} ≤ x i :=
  Iff.rfl

end FinsetDefs

section DecidableDefs

variable {N : Type*} [DecidableEq N]

/-- The indicator (characteristic) vector `χ_T ∈ ℝ^N` of coalition `T`. -/
def charVec (T : Finset N) (i : N) : ℝ :=
  if i ∈ T then 1 else 0

theorem charVec_def (T : Finset N) :
    charVec T = fun i ↦ if i ∈ T then 1 else 0 := by
  rfl

@[simp]
theorem charVec_apply (T : Finset N) (i : N) :
    charVec T i = if i ∈ T then 1 else 0 := by
  rfl

end DecidableDefs

section CoalitionSystems

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The set `𝒜* = 𝒜 \ {∅, N}` of feasible nontrivial coalitions. -/
def nontrivialCoalitions (𝒜 : Finset (Finset N)) : Finset (Finset N) :=
  (𝒜.erase ∅).erase Finset.univ

theorem nontrivialCoalitions_def (𝒜 : Finset (Finset N)) :
    nontrivialCoalitions 𝒜 = (𝒜.erase ∅).erase Finset.univ := by
  rfl

@[simp]
theorem mem_nontrivialCoalitions_iff {𝒜 : Finset (Finset N)} {S : Finset N} :
    S ∈ nontrivialCoalitions 𝒜 ↔ S ∈ 𝒜 ∧ S ≠ ∅ ∧ S ≠ Finset.univ := by
  simp only [nontrivialCoalitions, Finset.mem_erase, ne_eq]
  tauto

theorem nontrivialCoalitions_subset (𝒜 : Finset (Finset N)) :
    nontrivialCoalitions 𝒜 ⊆ 𝒜 := fun _ hS ↦ (mem_nontrivialCoalitions_iff.mp hS).1

theorem coalitionSum_eq_dotProduct_charVec (x : N → ℝ) (T : Finset N) :
    coalitionSum x T = ∑ i : N, charVec T i * x i := by
  simp [coalitionSum, charVec, Finset.sum_ite_mem]

/-- `lam` is a strictly positive balancing weight system for `𝒮` if `lam S > 0` for all `S ∈ 𝒮`
and `∑ S ∈ 𝒮, lam S • charVec S = charVec Finset.univ`. -/
def IsBalancingWeights (𝒮 : Finset (Finset N)) (lam : Finset N → ℝ) : Prop :=
  (∀ S ∈ 𝒮, 0 < lam S) ∧ (∑ S ∈ 𝒮, lam S • charVec S = charVec Finset.univ)

theorem isBalancingWeights_def (𝒮 : Finset (Finset N)) (lam : Finset N → ℝ) :
    IsBalancingWeights 𝒮 lam =
      ((∀ S ∈ 𝒮, 0 < lam S) ∧ (∑ S ∈ 𝒮, lam S • charVec S = charVec Finset.univ)) := by
  rfl

@[simp]
theorem isBalancingWeights_iff {𝒮 : Finset (Finset N)} {lam : Finset N → ℝ} :
    IsBalancingWeights 𝒮 lam ↔
      (∀ S ∈ 𝒮, 0 < lam S) ∧ (∑ S ∈ 𝒮, lam S • charVec S = charVec Finset.univ) :=
  Iff.rfl

/-- A coalition collection `𝒮` is a balanced set system if it admits strictly positive
balancing weights. -/
def IsBalancedSystem (𝒮 : Finset (Finset N)) : Prop :=
  ∃ lam : Finset N → ℝ, IsBalancingWeights 𝒮 lam

theorem isBalancedSystem_def (𝒮 : Finset (Finset N)) :
    IsBalancedSystem 𝒮 = ∃ lam : Finset N → ℝ, IsBalancingWeights 𝒮 lam := by
  rfl

@[simp]
theorem isBalancedSystem_iff {𝒮 : Finset (Finset N)} :
    IsBalancedSystem 𝒮 ↔ ∃ lam : Finset N → ℝ, IsBalancingWeights 𝒮 lam :=
  Iff.rfl

theorem isBalancedSystem_nonempty [Nonempty N] {𝒮 : Finset (Finset N)}
    (h : IsBalancedSystem 𝒮) : 𝒮.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  obtain ⟨lam, _, hsum⟩ := h
  simp only [Finset.sum_empty] at hsum
  obtain ⟨i⟩ := ‹Nonempty N›
  have hi := congrFun hsum i
  simp [charVec] at hi

theorem isBalancedSystem_univ_nontrivial (hcard : 2 ≤ Fintype.card N) :
    IsBalancedSystem (nontrivialCoalitions (Finset.univ : Finset (Finset N))) := by
  classical
  let 𝒮 := nontrivialCoalitions (Finset.univ : Finset (Finset N))
  let w : ℝ := ((2 : ℝ) ^ (Fintype.card N - 1) - 1)⁻¹
  have hwpos : 0 < w := by
    have hpow : (1 : ℝ) < (2 : ℝ) ^ (Fintype.card N - 1) := by
      have h1 : 1 ≤ Fintype.card N - 1 := Nat.le_sub_of_add_le hcard
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (Fintype.card N - 1) :=
        pow_le_pow_right₀ (by norm_num) h1
      linarith
    exact inv_pos.mpr (sub_pos.mpr hpow)
  refine ⟨fun _ ↦ w, fun _ _ ↦ hwpos, ?_⟩
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, charVec_apply, Finset.mem_univ,
    ↓reduceIte, mul_ite, mul_one, mul_zero]
  let 𝒫' : Finset (Finset N) := (Finset.univ.erase i).powerset.erase (Finset.univ.erase i)
  have hcard_filter :
      ((𝒮.filter (i ∈ ·)).card : ℝ) = (2 : ℝ) ^ (Fintype.card N - 1) - 1 := by
    have hbij : 𝒮.filter (i ∈ ·) = 𝒫'.image (insert i) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Finset.mem_powerset,
        ne_eq, 𝒫', 𝒮, mem_nontrivialCoalitions_iff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hSne, hSuniv⟩, hiS⟩
        refine ⟨S.erase i, ⟨?_, Finset.erase_subset_erase i (Finset.subset_univ S)⟩,
          Finset.insert_erase hiS⟩
        intro heq
        apply hSuniv
        rw [← Finset.insert_erase hiS, heq, Finset.insert_erase (Finset.mem_univ i)]
      · rintro ⟨T, ⟨hTne, hTsub⟩, rfl⟩
        have hiT : i ∉ T := fun hi ↦ Finset.notMem_erase i _ (hTsub hi)
        refine ⟨⟨Finset.insert_ne_empty i T, ?_⟩, Finset.mem_insert_self i T⟩
        intro heq
        apply hTne
        rw [← Finset.erase_insert hiT, heq]
    rw [hbij, Finset.card_image_of_injOn]
    · simp only [𝒫', Finset.card_erase_of_mem (Finset.mem_powerset_self _),
        Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      have h1 : 1 ≤ 2 ^ (Fintype.card N - 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.cast_sub h1]
      push_cast
      rfl
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset, 𝒫'] at hT₁ hT₂
      have h1 : i ∉ T₁ := fun h ↦ Finset.notMem_erase i _ (hT₁.2 h)
      have h2 : i ∉ T₂ := fun h ↦ Finset.notMem_erase i _ (hT₂.2 h)
      have := congrArg (fun S : Finset N ↦ S.erase i) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  have hsum :
      ∑ x ∈ 𝒮, (if i ∈ x then w else 0) = ((𝒮.filter (i ∈ ·)).card : ℝ) * w := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hcard_filter]
  have hne0 : (2 : ℝ) ^ (Fintype.card N - 1) - 1 ≠ 0 := by
    intro h0
    simp [w, h0] at hwpos
  exact mul_inv_cancel₀ hne0

end CoalitionSystems

section UtilityFunctions

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A utility function family `u : 𝒜* × ℝ → ℝ` consists of continuous, strictly monotone
increasing real functions `(u S)_{S ∈ 𝒜*}` with a common range. -/
def IsUtilityFn (𝒜 : Finset (Finset N)) (u : Finset N → ℝ → ℝ) : Prop :=
  (∀ S ∈ nontrivialCoalitions 𝒜, StrictMono (u S) ∧ Continuous (u S)) ∧
    (∀ S ∈ nontrivialCoalitions 𝒜, ∀ T ∈ nontrivialCoalitions 𝒜,
      Set.range (u S) = Set.range (u T))

theorem isUtilityFn_def (𝒜 : Finset (Finset N)) (u : Finset N → ℝ → ℝ) :
    IsUtilityFn 𝒜 u =
      ((∀ S ∈ nontrivialCoalitions 𝒜, StrictMono (u S) ∧ Continuous (u S)) ∧
        (∀ S ∈ nontrivialCoalitions 𝒜, ∀ T ∈ nontrivialCoalitions 𝒜,
          Set.range (u S) = Set.range (u T))) := by
  rfl

@[simp]
theorem isUtilityFn_iff {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ} :
    IsUtilityFn 𝒜 u ↔
      (∀ S ∈ nontrivialCoalitions 𝒜, StrictMono (u S) ∧ Continuous (u S)) ∧
        (∀ S ∈ nontrivialCoalitions 𝒜, ∀ T ∈ nontrivialCoalitions 𝒜,
          Set.range (u S) = Set.range (u T)) :=
  Iff.rfl

theorem IsUtilityFn.strictMono {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜) :
    StrictMono (u S) := (hu.1 S hS).1

theorem IsUtilityFn.continuous {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜) :
    Continuous (u S) := (hu.1 S hS).2

/-- Common range `R_u = ⋂ S ∈ 𝒜*, range(u_S)` of a utility function family `u`. -/
def utilityRange (𝒜 : Finset (Finset N)) (u : Finset N → ℝ → ℝ) : Set ℝ :=
  ⋂ S ∈ nontrivialCoalitions 𝒜, Set.range (u S)

theorem utilityRange_def (𝒜 : Finset (Finset N)) (u : Finset N → ℝ → ℝ) :
    utilityRange 𝒜 u = ⋂ S ∈ nontrivialCoalitions 𝒜, Set.range (u S) := by
  rfl

theorem utilityRange_eq_range {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜) :
    utilityRange 𝒜 u = Set.range (u S) := by
  ext y
  simp only [utilityRange, Set.mem_iInter]
  exact ⟨fun h ↦ h S hS, fun h T hT ↦ (hu.2 S hS T hT) ▸ h⟩

theorem utilityRange_nonempty {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty) (hu : IsUtilityFn 𝒜 u) :
    (utilityRange 𝒜 u).Nonempty := by
  obtain ⟨S, hS⟩ := h𝒜ne
  rw [utilityRange_eq_range hu hS]
  exact Set.range_nonempty (u S)

theorem uInv_u {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜) (r : ℝ) :
    uInv u S (u S r) = r :=
  Function.leftInverse_invFun (hu.strictMono hS).injective r

theorem u_uInv {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜)
    {t : ℝ} (ht : t ∈ utilityRange 𝒜 u) :
    u S (uInv u S t) = t := by
  rw [utilityRange_eq_range hu hS] at ht
  exact Function.invFun_eq ht

theorem u_mem_utilityRange {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜) (r : ℝ) :
    u S r ∈ utilityRange 𝒜 u := by
  rw [utilityRange_eq_range hu hS]
  exact Set.mem_range_self r

theorem uInv_strictMonoOn {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜) :
    StrictMonoOn (uInv u S) (utilityRange 𝒜 u) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  by_contra hle
  push Not at hle
  have hle' := (hu.strictMono hS).monotone hle
  rw [u_uInv hu hS ht₁, u_uInv hu hS ht₂] at hle'
  linarith

theorem u_le_iff_le_uInv {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜)
    {r t : ℝ} (ht : t ∈ utilityRange 𝒜 u) :
    u S r ≤ t ↔ r ≤ uInv u S t := by
  conv_lhs => rw [← u_uInv hu hS ht]
  exact (hu.strictMono hS).le_iff_le

theorem le_u_iff_uInv_le {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u) {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜)
    {r t : ℝ} (ht : t ∈ utilityRange 𝒜 u) :
    t ≤ u S r ↔ uInv u S t ≤ r := by
  conv_lhs => rw [← u_uInv hu hS ht]
  exact (hu.strictMono hS).le_iff_le

theorem ordConnected_utilityRange {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty) (hu : IsUtilityFn 𝒜 u) :
    Set.OrdConnected (utilityRange 𝒜 u) := by
  obtain ⟨S, hS⟩ := h𝒜ne
  rw [utilityRange_eq_range hu hS, ← Set.image_univ]
  exact (isPreconnected_univ.image (u S) (hu.continuous hS).continuousOn).ordConnected

theorem isOpen_utilityRange {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty) (hu : IsUtilityFn 𝒜 u) :
    IsOpen (utilityRange 𝒜 u) := by
  obtain ⟨S, hS⟩ := h𝒜ne
  rw [utilityRange_eq_range hu hS, isOpen_iff_forall_mem_open]
  rintro y ⟨x, rfl⟩
  have hlt1 : u S (x - 1) < u S x := (hu.strictMono hS) (by linarith)
  have hlt2 : u S x < u S (x + 1) := (hu.strictMono hS) (by linarith)
  refine ⟨Set.Ioo (u S (x - 1)) (u S (x + 1)), fun z hz ↦ ?_, isOpen_Ioo, ⟨hlt1, hlt2⟩⟩
  rcases intermediate_value_Icc (by linarith : x - 1 ≤ x + 1) (hu.continuous hS).continuousOn
    ⟨hz.1.le, hz.2.le⟩ with ⟨w, _, hw⟩
  exact ⟨w, hw⟩

theorem continuousOn_uInv {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (hu : IsUtilityFn 𝒜 u)
    {S : Finset N} (hS : S ∈ nontrivialCoalitions 𝒜) :
    ContinuousOn (uInv u S) (utilityRange 𝒜 u) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let r₀ := uInv u S t₀
  have hu_r₀ : u S r₀ = t₀ := u_uInv hu hS ht₀
  have hlt1 : u S (r₀ - ε / 2) < t₀ := by
    rw [← hu_r₀]
    exact (hu.strictMono hS) (by linarith)
  have hlt2 : t₀ < u S (r₀ + ε / 2) := by
    rw [← hu_r₀]
    exact (hu.strictMono hS) (by linarith)
  let δ := min (t₀ - u S (r₀ - ε / 2)) (u S (r₀ + ε / 2) - t₀)
  have hmin1 : δ ≤ t₀ - u S (r₀ - ε / 2) := min_le_left _ _
  have hmin2 : δ ≤ u S (r₀ + ε / 2) - t₀ := min_le_right _ _
  refine ⟨δ, lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2), fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have h1 : u S (r₀ - ε / 2) < t := by linarith
  have h2 : t < u S (r₀ + ε / 2) := by linarith
  have hm1 : r₀ - ε / 2 < uInv u S t := by
    have := uInv_strictMonoOn hu hS (u_mem_utilityRange hu hS (r₀ - ε / 2)) ht h1
    rwa [uInv_u hu hS] at this
  have hm2 : uInv u S t < r₀ + ε / 2 := by
    have := uInv_strictMonoOn hu hS ht (u_mem_utilityRange hu hS (r₀ + ε / 2)) h2
    rwa [uInv_u hu hS] at this
  constructor <;> linarith

theorem utilityRange_trichotomy {𝒜 : Finset (Finset N)} {u : Finset N → ℝ → ℝ}
    (h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty) (hu : IsUtilityFn 𝒜 u) :
    utilityRange 𝒜 u ⊆ Set.Iio 0 ∨ (0 : ℝ) ∈ utilityRange 𝒜 u ∨
      utilityRange 𝒜 u ⊆ Set.Ioi 0 := by
  by_cases h0 : (0 : ℝ) ∈ utilityRange 𝒜 u
  · exact Or.inr (Or.inl h0)
  · obtain ⟨y₀, hy₀⟩ := utilityRange_nonempty h𝒜ne hu
    have hord := ordConnected_utilityRange h𝒜ne hu
    rcases lt_trichotomy y₀ 0 with hy0_lt | rfl | hy0_gt
    · refine Or.inl fun y hy ↦ ?_
      by_contra hge
      rw [Set.mem_Iio, not_lt] at hge
      exact h0 (hord.out hy₀ hy ⟨hy0_lt.le, hge⟩)
    · exact False.elim (h0 hy₀)
    · refine Or.inr (Or.inr fun y hy ↦ ?_)
      by_contra hle
      rw [Set.mem_Ioi, not_lt] at hle
      exact h0 (hord.out hy hy₀ ⟨hle, hy0_gt.le⟩)

end UtilityFunctions

section UConcepts

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The `u`-excess vector `E_u(x) ∈ ℝ^{|𝒜*|}` sorted in non-increasing order. -/
noncomputable def uExcessVec (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (x : N → ℝ) :
    Fin (nontrivialCoalitions 𝒜).card → ℝ :=
  fun k ↦ sortedDescVec (fun S : nontrivialCoalitions 𝒜 ↦ uExcess v u S.1 x)
    (k.cast (Fintype.card_coe _).symm)

theorem uExcessVec_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (x : N → ℝ) :
    uExcessVec 𝒜 v u x = fun k ↦
      sortedDescVec (fun S : nontrivialCoalitions 𝒜 ↦ uExcess v u S.1 x)
        (k.cast (Fintype.card_coe _).symm) := by
  rfl

theorem uExcessVec_antitone (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (x : N → ℝ) :
    Antitone (uExcessVec 𝒜 v u x) := fun _ _ hij ↦
  sortedDescVec_antitone (fun S : nontrivialCoalitions 𝒜 ↦ uExcess v u S.1 x) hij

private lemma card_filter_nontrivial_eq (𝒜 : Finset (Finset N)) (p : Finset N → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun S : nontrivialCoalitions 𝒜 ↦ p S.1)).card =
      ((nontrivialCoalitions 𝒜).filter p).card := by
  classical
  refine Finset.card_bij (fun S _ ↦ S.1) (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun S hS ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨S.2, hS⟩
  · simp only [Finset.mem_filter] at hS
    exact ⟨⟨S, hS.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2⟩, rfl⟩

private lemma card_filter_nontrivial_ge (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (x : N → ℝ) (t : ℝ) :
    (Finset.univ.filter fun S : nontrivialCoalitions 𝒜 ↦ t ≤ uExcess v u S.1 x).card =
      ((nontrivialCoalitions 𝒜).filter fun S ↦ t ≤ uExcess v u S x).card :=
  card_filter_nontrivial_eq 𝒜 (fun S ↦ t ≤ uExcess v u S x)

theorem card_ge_uExcessVec (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (x : N → ℝ) (t : ℝ) :
    (Finset.univ.filter fun k ↦ t ≤ uExcessVec 𝒜 v u x k).card =
      ((nontrivialCoalitions 𝒜).filter fun S ↦ t ≤ uExcess v u S x).card := by
  let f : nontrivialCoalitions 𝒜 → ℝ := fun S ↦ uExcess v u S.1 x
  have hcast :
      (Finset.univ.filter fun k ↦ t ≤ uExcessVec 𝒜 v u x k).card =
        (Finset.univ.filter fun k ↦ t ≤ sortedDescVec f k).card := by
    refine Finset.card_bij (fun k _ ↦ k.cast (Fintype.card_coe _).symm)
      (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨k.cast (Fintype.card_coe _), hk, Fin.ext rfl⟩
  rw [hcast, card_ge_sortedDescVec]
  exact card_filter_nontrivial_ge 𝒜 v u x t

theorem uExcessVec_eq_iff_card (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (x y : N → ℝ) :
    uExcessVec 𝒜 v u x = uExcessVec 𝒜 v u y ↔
      ∀ t : ℝ,
        ((nontrivialCoalitions 𝒜).filter fun S ↦ t ≤ uExcess v u S x).card =
          ((nontrivialCoalitions 𝒜).filter fun S ↦ t ≤ uExcess v u S y).card := by
  have heq :
      uExcessVec 𝒜 v u x = uExcessVec 𝒜 v u y ↔
        sortedDescVec (fun S : nontrivialCoalitions 𝒜 ↦ uExcess v u S.1 x) =
          sortedDescVec (fun S : nontrivialCoalitions 𝒜 ↦ uExcess v u S.1 y) := by
    constructor
    · intro h
      ext k
      have hk := congrFun h (k.cast (Fintype.card_coe _))
      simpa [uExcessVec_def] using hk
    · intro h
      ext k
      exact congrFun h (k.cast (Fintype.card_coe _).symm)
  rw [heq, sortedDescVec_eq_iff_card]
  simp only [card_filter_nontrivial_ge]

theorem uExcessVec_lexLT_iff_card (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (x y : N → ℝ) :
    lexLT (uExcessVec 𝒜 v u x) (uExcessVec 𝒜 v u y) ↔
      ∃ t₀ : ℝ,
        (∀ t : ℝ, t₀ < t →
          ((nontrivialCoalitions 𝒜).filter fun S ↦ t ≤ uExcess v u S x).card =
            ((nontrivialCoalitions 𝒜).filter fun S ↦ t ≤ uExcess v u S y).card) ∧
        ((nontrivialCoalitions 𝒜).filter fun S ↦ t₀ ≤ uExcess v u S x).card <
          ((nontrivialCoalitions 𝒜).filter fun S ↦ t₀ ≤ uExcess v u S y).card := by
  have hlex :
      lexLT (uExcessVec 𝒜 v u x) (uExcessVec 𝒜 v u y) ↔
        lexLT (sortedDescVec (fun S : nontrivialCoalitions 𝒜 ↦ uExcess v u S.1 x))
          (sortedDescVec (fun S : nontrivialCoalitions 𝒜 ↦ uExcess v u S.1 y)) := by
    constructor
    · intro h
      rcases lexLT_iff.mp h with ⟨k, hkeq, hklt⟩
      refine lexLT_iff.mpr ⟨k.cast (Fintype.card_coe _).symm, fun j hj ↦ ?_, hklt⟩
      exact hkeq (j.cast (Fintype.card_coe _)) hj
    · intro h
      rcases lexLT_iff.mp h with ⟨k, hkeq, hklt⟩
      refine lexLT_iff.mpr ⟨k.cast (Fintype.card_coe _), fun j hj ↦ ?_,
        by simpa [uExcessVec_def] using hklt⟩
      simpa [uExcessVec_def] using hkeq (j.cast (Fintype.card_coe _).symm) hj
  rw [hlex, sortedDescVec_lexLT_iff_card]
  simp only [card_filter_nontrivial_ge]

theorem uExcessVec_strict_midpoint_lexLT {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {x y z : N → ℝ}
    (heq : uExcessVec 𝒜 v u x = uExcessVec 𝒜 v u y)
    (heq_val : ∀ S ∈ nontrivialCoalitions 𝒜,
      uExcess v u S x = uExcess v u S y → uExcess v u S z = uExcess v u S x)
    (hstrict : ∀ S ∈ nontrivialCoalitions 𝒜,
      uExcess v u S x ≠ uExcess v u S y →
        uExcess v u S z < max (uExcess v u S x) (uExcess v u S y))
    (hdiff : ∃ S₀ ∈ nontrivialCoalitions 𝒜, uExcess v u S₀ x ≠ uExcess v u S₀ y) :
    lexLT (uExcessVec 𝒜 v u z) (uExcessVec 𝒜 v u x) := by
  have hlex :
      lexLT (sortedDescVec (fun S : nontrivialCoalitions 𝒜 ↦ uExcess v u S.1 z))
        (sortedDescVec (fun S : nontrivialCoalitions 𝒜 ↦ uExcess v u S.1 x)) := by
    refine sortedDescVec_strict_midpoint_lexLT ?_ (fun S hS ↦ heq_val S.1 S.2 hS)
      (fun S hS ↦ hstrict S.1 S.2 hS) ?_
    · ext k
      have hk := congrFun heq (k.cast (Fintype.card_coe _))
      simpa [uExcessVec_def] using hk
    · obtain ⟨S₀, hS₀, hne⟩ := hdiff
      exact ⟨⟨S₀, hS₀⟩, hne⟩
  rcases lexLT_iff.mp hlex with ⟨k, hkeq, hklt⟩
  refine lexLT_iff.mpr ⟨k.cast (Fintype.card_coe _), fun j hj ↦ ?_,
    by simpa [uExcessVec_def] using hklt⟩
  simpa [uExcessVec_def] using hkeq (j.cast (Fintype.card_coe _).symm) hj

/-- The `u`-prenucleolus `N*_u(v) = {x ∈ I*(v) | ∀ y ∈ I*(v), E_u(x) ≤_L E_u(y)}`. -/
def uPrenucleolus (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) : Set (N → ℝ) :=
  {x ∈ preimputations v | ∀ y ∈ preimputations v,
    lexLE (uExcessVec 𝒜 v u x) (uExcessVec 𝒜 v u y)}

theorem uPrenucleolus_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) :
    uPrenucleolus 𝒜 v u =
      {x ∈ preimputations v | ∀ y ∈ preimputations v,
        lexLE (uExcessVec 𝒜 v u x) (uExcessVec 𝒜 v u y)} := by
  rfl

@[simp]
theorem mem_uPrenucleolus_iff {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {x : N → ℝ} :
    x ∈ uPrenucleolus 𝒜 v u ↔
      x ∈ preimputations v ∧ ∀ y ∈ preimputations v,
        lexLE (uExcessVec 𝒜 v u x) (uExcessVec 𝒜 v u y) :=
  Iff.rfl

/-- Classical prenucleolus `N*(v)` (special case `u_S = id`). -/
def prenucleolus (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) : Set (N → ℝ) :=
  uPrenucleolus 𝒜 v (fun _ t ↦ t)

theorem prenucleolus_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) :
    prenucleolus 𝒜 v = uPrenucleolus 𝒜 v (fun _ t ↦ t) := by
  rfl

/-- Classical nucleolus `N(v)` over imputations `I(v)`. -/
def nucleolus (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) : Set (N → ℝ) :=
  {x ∈ imputations 𝒜 v | ∀ y ∈ imputations 𝒜 v,
    lexLE (uExcessVec 𝒜 v (fun _ t ↦ t) x) (uExcessVec 𝒜 v (fun _ t ↦ t) y)}

theorem nucleolus_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) :
    nucleolus 𝒜 v =
      {x ∈ imputations 𝒜 v | ∀ y ∈ imputations 𝒜 v,
        lexLE (uExcessVec 𝒜 v (fun _ t ↦ t) x) (uExcessVec 𝒜 v (fun _ t ↦ t) y)} := by
  rfl

/-- The `u`-core `u-core(v) = {x ∈ I*(v) | ∀ S ∈ 𝒜*, u_S(e_v(S, x)) ≤ 0}`. -/
def uCore (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) :
    Set (N → ℝ) :=
  {x ∈ preimputations v | ∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x ≤ 0}

theorem uCore_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) :
    uCore 𝒜 v u =
      {x ∈ preimputations v | ∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x ≤ 0} := by
  rfl

@[simp]
theorem mem_uCore_iff {𝒜 : Finset (Finset N)} {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ}
    {x : N → ℝ} :
    x ∈ uCore 𝒜 v u ↔
      x ∈ preimputations v ∧ ∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x ≤ 0 :=
  Iff.rfl

/-- On classical TU-games (`𝒜 = Finset.univ`, `v ∅ = 0`) with identity utility, `uCore` coincides
with `GameTheory.InCore`. -/
theorem uCore_id_univ_eq_inCore {v : Finset N → ℝ} (hv₀ : IsTUGame v) :
    uCore (Finset.univ : Finset (Finset N)) v (fun _ t ↦ t) = {x | GameTheory.InCore v x} := by
  ext x
  simp only [mem_uCore_iff, mem_preimputations_iff, mem_nontrivialCoalitions_iff, Finset.mem_univ,
    true_and, uExcess_apply, excess_apply, sub_nonpos, Set.mem_ofPred_eq, GameTheory.inCore_iff]
  constructor
  · rintro ⟨hxN, hxS⟩
    refine ⟨hxN, fun C ↦ ?_⟩
    by_cases hC0 : C = ∅
    · subst hC0; simp [hv₀.symm]
    · by_cases hC1 : C = Finset.univ
      · subst hC1; exact hxN.ge
      · exact hxS C ⟨hC0, hC1⟩
  · rintro ⟨hxN, hxC⟩
    exact ⟨hxN, fun S _ ↦ hxC S⟩

/-- `v` is `u`-balanced if either `R_u ⊆ (-∞, 0)` or `0 ∈ R_u` and every balancing weight
system on `ℬ ⊆ 𝒜* ∪ {N}` satisfies `λ_N v(N) + ∑_{S ∈ ℬ \ {N}} λ_S (v(S) - u_S⁻¹(0)) ≤ v(N)`.
-/
def IsUBalanced (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) : Prop :=
  utilityRange 𝒜 u ⊆ Set.Iio 0 ∨
    ((0 : ℝ) ∈ utilityRange 𝒜 u ∧
      ∀ (ℬ : Finset (Finset N)) (lam : Finset N → ℝ),
        ℬ ⊆ insert Finset.univ (nontrivialCoalitions 𝒜) →
        IsBalancingWeights ℬ lam →
        (if Finset.univ ∈ ℬ then lam Finset.univ * v Finset.univ else 0) +
          ∑ S ∈ ℬ.erase Finset.univ, lam S * (v S - uInv u S 0) ≤ v Finset.univ)

theorem isUBalanced_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ) :
    IsUBalanced 𝒜 v u =
      (utilityRange 𝒜 u ⊆ Set.Iio 0 ∨
        ((0 : ℝ) ∈ utilityRange 𝒜 u ∧
          ∀ (ℬ : Finset (Finset N)) (lam : Finset N → ℝ),
            ℬ ⊆ insert Finset.univ (nontrivialCoalitions 𝒜) →
            IsBalancingWeights ℬ lam →
            (if Finset.univ ∈ ℬ then lam Finset.univ * v Finset.univ else 0) +
              ∑ S ∈ ℬ.erase Finset.univ, lam S * (v S - uInv u S 0) ≤ v Finset.univ)) := by
  rfl

/-- The set `𝒟_S^{𝒜*}` of nontrivial partitions of `S` whose parts lie in `𝒜*`. -/
def feasiblePartitions (𝒜 : Finset (Finset N)) (S : Finset N) : Set (Finpartition S) :=
  {P | P.parts ≠ {S} ∧ ∀ T ∈ P.parts, T ∈ nontrivialCoalitions 𝒜}

theorem feasiblePartitions_def (𝒜 : Finset (Finset N)) (S : Finset N) :
    feasiblePartitions 𝒜 S = {P | P.parts ≠ {S} ∧ ∀ T ∈ P.parts, T ∈ nontrivialCoalitions 𝒜} := by
  rfl

@[simp]
theorem mem_feasiblePartitions_iff {𝒜 : Finset (Finset N)} {S : Finset N}
    {P : Finpartition S} :
    P ∈ feasiblePartitions 𝒜 S ↔
      P.parts ≠ {S} ∧ ∀ T ∈ P.parts, T ∈ nontrivialCoalitions 𝒜 :=
  Iff.rfl

/-- Classical essential coalition (`def:ess`): `S ∈ 𝒫*(N)` is essential if `|S| = 1` or
`v(S) > ∑_{T ∈ B} v(T)` for all partitions `B ∈ 𝒟_S`. -/
def IsEssential (v : Finset N → ℝ) (S : Finset N) : Prop :=
  S ∈ nontrivialCoalitions (Finset.univ : Finset (Finset N)) ∧
    (S.card = 1 ∨ ∀ P : Finpartition S, P.parts ≠ {S} → ∑ T ∈ P.parts, v T < v S)

theorem isEssential_def (v : Finset N → ℝ) (S : Finset N) :
    IsEssential v S =
      (S ∈ nontrivialCoalitions (Finset.univ : Finset (Finset N)) ∧
        (S.card = 1 ∨ ∀ P : Finpartition S, P.parts ≠ {S} → ∑ T ∈ P.parts, v T < v S)) := by
  rfl

/-- The set `ℰ_v` of classical essential coalitions of `v`. -/
noncomputable def essentialCoalitions (v : Finset N → ℝ) : Finset (Finset N) :=
  by classical exact Finset.univ.filter fun S ↦ IsEssential v S

@[simp]
theorem mem_essentialCoalitions_iff {v : Finset N → ℝ} {S : Finset N} :
    S ∈ essentialCoalitions v ↔ IsEssential v S := by
  classical
  simp only [essentialCoalitions, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `u`-essential coalition (`def:u-ess`): `S ∈ 𝒜*` is `u`-essential if either `𝒟_S^{𝒜*} = ∅`
or `∃ x ∈ u-core(v)` such that `u_S(e_v(S, x)) > ∑_{T ∈ B} u_T(e_v(T, x))` for all
`B ∈ 𝒟_S^{𝒜*}`. -/
def IsUEssential (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ)
    (S : Finset N) : Prop :=
  S ∈ nontrivialCoalitions 𝒜 ∧
    (feasiblePartitions 𝒜 S = ∅ ∨
      ∃ x ∈ uCore 𝒜 v u, ∀ P ∈ feasiblePartitions 𝒜 S,
        ∑ T ∈ P.parts, uExcess v u T x < uExcess v u S x)

theorem isUEssential_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ) (u : Finset N → ℝ → ℝ)
    (S : Finset N) :
    IsUEssential 𝒜 v u S =
      (S ∈ nontrivialCoalitions 𝒜 ∧
        (feasiblePartitions 𝒜 S = ∅ ∨
          ∃ x ∈ uCore 𝒜 v u, ∀ P ∈ feasiblePartitions 𝒜 S,
            ∑ T ∈ P.parts, uExcess v u T x < uExcess v u S x)) := by
  rfl

/-- The set `ℰ_v^u` of `u`-essential coalitions of `v`. -/
noncomputable def uEssentialCoalitions (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) : Finset (Finset N) :=
  by classical exact (nontrivialCoalitions 𝒜).filter fun S ↦ IsUEssential 𝒜 v u S

@[simp]
theorem mem_uEssentialCoalitions_iff {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {S : Finset N} :
    S ∈ uEssentialCoalitions 𝒜 v u ↔ IsUEssential 𝒜 v u S := by
  classical
  simp only [uEssentialCoalitions, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

theorem uEssentialCoalitions_subset (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) :
    uEssentialCoalitions 𝒜 v u ⊆ nontrivialCoalitions 𝒜 := by
  classical
  exact Finset.filter_subset _ _

end UConcepts

section UtilityExamples

section ExampleDefs

variable {N : Type*}

/-- Identity utility function `u_S(t) = t`. -/
def idUtility : Finset N → ℝ → ℝ := fun _ t ↦ t

theorem idUtility_def : idUtility (N := N) = fun _ t ↦ t := by
  rfl

@[simp]
theorem idUtility_apply (S : Finset N) (t : ℝ) : idUtility S t = t := by
  rfl

/-- Percapita utility function `u_S(t) = t / |S|`. -/
noncomputable def percapitaUtility : Finset N → ℝ → ℝ :=
  fun S t ↦ t / (S.card : ℝ)

theorem percapitaUtility_def : percapitaUtility (N := N) = fun S t ↦ t / (S.card : ℝ) := by
  rfl

@[simp]
theorem percapitaUtility_apply (S : Finset N) (t : ℝ) :
    percapitaUtility S t = t / (S.card : ℝ) := by
  rfl

/-- Constant shift utility function `u_S(t) = t + c`. -/
def shiftUtility (c : ℝ) : Finset N → ℝ → ℝ := fun _ t ↦ t + c

theorem shiftUtility_def (c : ℝ) : shiftUtility (N := N) c = fun _ t ↦ t + c := by
  rfl

@[simp]
theorem shiftUtility_apply (c : ℝ) (S : Finset N) (t : ℝ) :
    shiftUtility c S t = t + c := by
  rfl

/-- Nonlinear bounded-range utility function `u_S(t) = arctan t`. -/
noncomputable def arctanUtility : Finset N → ℝ → ℝ := fun _ t ↦ Real.arctan t

theorem arctanUtility_def : arctanUtility (N := N) = fun _ t ↦ Real.arctan t := by
  rfl

@[simp]
theorem arctanUtility_apply (S : Finset N) (t : ℝ) :
    arctanUtility S t = Real.arctan t := by
  rfl

/-- Reciprocal percapita utility function `u_S(t) = |S| * t`. -/
def reciprocalPercapitaUtility : Finset N → ℝ → ℝ :=
  fun S t ↦ (S.card : ℝ) * t

theorem reciprocalPercapitaUtility_def :
    reciprocalPercapitaUtility (N := N) = fun S t ↦ (S.card : ℝ) * t := by
  rfl

@[simp]
theorem reciprocalPercapitaUtility_apply (S : Finset N) (t : ℝ) :
    reciprocalPercapitaUtility S t = (S.card : ℝ) * t := by
  rfl

end ExampleDefs

variable {N : Type*} [Fintype N] [DecidableEq N]

theorem idUtility_isUtilityFn (𝒜 : Finset (Finset N)) :
    IsUtilityFn 𝒜 (idUtility (N := N)) :=
  ⟨fun _ _ ↦ ⟨strictMono_id, continuous_id⟩, fun _ _ _ _ ↦ rfl⟩

theorem percapitaUtility_isUtilityFn (𝒜 : Finset (Finset N)) :
    IsUtilityFn 𝒜 (percapitaUtility (N := N)) := by
  refine ⟨fun S hS ↦ ?_, fun S hS T hT ↦ ?_⟩
  · have hpos : (0 : ℝ) < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (mem_nontrivialCoalitions_iff.mp hS).2.1)
    exact ⟨strictMono_id.div_const hpos, continuous_id.div_const _⟩
  · have hSpos : (S.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (mem_nontrivialCoalitions_iff.mp hS).2.1)).ne'
    have hTpos : (T.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (mem_nontrivialCoalitions_iff.mp hT).2.1)).ne'
    ext y
    simp only [percapitaUtility, Set.mem_range]
    exact ⟨fun _ ↦ ⟨y * T.card, by field_simp⟩, fun _ ↦ ⟨y * S.card, by field_simp⟩⟩

theorem shiftUtility_isUtilityFn (𝒜 : Finset (Finset N)) (c : ℝ) :
    IsUtilityFn 𝒜 (shiftUtility (N := N) c) :=
  ⟨fun _ _ ↦ ⟨strictMono_id.add_const c, continuous_id.add continuous_const⟩,
    fun _ _ _ _ ↦ rfl⟩

theorem arctanUtility_isUtilityFn (𝒜 : Finset (Finset N)) :
    IsUtilityFn 𝒜 (arctanUtility (N := N)) :=
  ⟨fun _ _ ↦ ⟨Real.arctan_strictMono, Real.continuous_arctan⟩, fun _ _ _ _ ↦ rfl⟩

theorem reciprocalPercapitaUtility_isUtilityFn (𝒜 : Finset (Finset N)) :
    IsUtilityFn 𝒜 (reciprocalPercapitaUtility (N := N)) := by
  refine ⟨fun S hS ↦ ?_, fun S hS T hT ↦ ?_⟩
  · have hpos : (0 : ℝ) < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (mem_nontrivialCoalitions_iff.mp hS).2.1)
    exact ⟨strictMono_id.const_mul hpos, continuous_const.mul continuous_id⟩
  · have hSpos : (S.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (mem_nontrivialCoalitions_iff.mp hS).2.1)).ne'
    have hTpos : (T.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (mem_nontrivialCoalitions_iff.mp hT).2.1)).ne'
    ext y
    simp only [reciprocalPercapitaUtility, Set.mem_range]
    exact ⟨fun _ ↦ ⟨y / T.card, by field_simp⟩, fun _ ↦ ⟨y / S.card, by field_simp⟩⟩

end UtilityExamples

end Papers.arxiv_2407_15372
