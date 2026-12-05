module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Gavin Speek, Marc Uetz,
   "Stochastic Minimum Spanning Trees with a Single Sample", arXiv:2409.16119,
   https://arxiv.org/abs/2409.16119. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Matroid.Greedy
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import PaperLib.Combinatorics.Matroid.Rank

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Matroid Combinatorics and Minimum-Weight Bases

This module formalizes the matroid-theoretic foundation of *Stochastic Minimum Spanning Trees
with a Single Sample* (Hoeksma, Speek, and Uetz, `arXiv:2409.16119`), covering Appendix B
(`sec:matroids`, `main.tex:615-658`) as well as the exchange-optimality and contraction
identities for minimum-weight matroid bases used in Section 5 (`sec:main_results`) and
Section 6 (`sec:main_matroids`).

## Main definitions

* `Papers.arxiv_2409_16119.setWeight`: total weight `∑ᶠ e ∈ S, w e` of a subset `S`.
* `Papers.arxiv_2409_16119.maxCocircuitCard`: maximum cardinality `c*(M)` of a cocircuit of
  a matroid `M`.
* `Papers.arxiv_2409_16119.contractRemoveLoops`: loopless single-element contraction
  `(M ／ {e}).removeLoops`.
* `Papers.arxiv_2409_16119.IsMinWeightBase`, `Papers.arxiv_2409_16119.optBaseWeight`:
  minimum-weight bases and the optimal basis weight of a weighted matroid.
* `Papers.arxiv_2409_16119.IsExchangeElem`: characterization of the exchange element `e*`
  associated with an element `e` and a minimum-weight basis `B`.

## Main results

* `Papers.arxiv_2409_16119.maxCocircuitCard_contract_le` and
  `Papers.arxiv_2409_16119.maxCocircuitCard_contractRemoveLoops_le`: Appendix B
  generalization of Lemma 1 (`lemma_bond_decrease`, `main.tex:633-635`).
* `Papers.arxiv_2409_16119.exists_contractRemoveLoops_isCocircuit_and_maxCocircuitCard_eq`:
  matroid generalization of Lemma 2 (`lemma_contract_bond`, `main.tex:327-330`).
* `Papers.arxiv_2409_16119.ncard_ground_le_rank_mul_maxCocircuitCard`: Appendix B Lemma
  `lem:matroid_edge_bound` (`|E| ≤ r(M) · c*(M)`, `main.tex:642-644`).
* `Papers.arxiv_2409_16119.isMinWeightBase_iff_forall_fundCircuit` and
  `Papers.arxiv_2409_16119.greedyMinBasis_isMinWeightBase`: exchange characterization of
  minimum-weight bases and equivalence with `CslibFrontier`'s Edmonds greedy algorithm.
* `Papers.arxiv_2409_16119.weight_eq_of_isMinWeightBase_fundCircuit_max`: Appendix B
  generalization of Lemma 4 (`lemma_circuit_same_weight`, `main.tex:650-652`).
* `Papers.arxiv_2409_16119.optBaseWeight_sub_eq_contractRemoveLoops`: deterministic
  matroid contraction identity underlying Lemma 6 (`lemma_contract_opt`, `main.tex:445-451`).
-/

public section

open Set Matroid
open scoped Matroid

namespace Papers.arxiv_2409_16119

section SetWeight

variable {α : Type*}

/-- The total weight of a subset `S : Set α` with respect to `w : α → ℝ`. On finite sets this
equals `∑ e ∈ hS.toFinset, w e`. -/
noncomputable def setWeight (w : α → ℝ) (S : Set α) : ℝ :=
  ∑ᶠ e ∈ S, w e

/-- The weight of the empty set is zero. -/
@[simp]
theorem setWeight_empty (w : α → ℝ) : setWeight w ∅ = 0 := by
  simp [setWeight]

/-- The weight of a singleton `{e}` is `w e`. -/
@[simp]
theorem setWeight_singleton (w : α → ℝ) (e : α) : setWeight w {e} = w e := by
  simp [setWeight]

/-- On a finite set `S`, `setWeight w S` equals the `Finset.sum` over `hS.toFinset`. -/
theorem setWeight_eq_sum (w : α → ℝ) {S : Set α} (hS : S.Finite) :
    setWeight w S = ∑ e ∈ hS.toFinset, w e := by
  rw [setWeight, finsum_mem_eq_finite_toFinset_sum _ hS]

/-- On a coerced `Finset`, `setWeight w (F : Set α)` equals `∑ e ∈ F, w e`. -/
@[simp]
theorem setWeight_coe_finset (w : α → ℝ) (F : Finset α) :
    setWeight w (F : Set α) = ∑ e ∈ F, w e := by
  rw [setWeight, finsum_mem_coe_finset]

/-- Congruence of `setWeight` for weight functions agreeing on `S`. -/
theorem setWeight_congr {w₁ w₂ : α → ℝ} {S : Set α} (h : ∀ e ∈ S, w₁ e = w₂ e) :
    setWeight w₁ S = setWeight w₂ S := by
  unfold setWeight
  exact finsum_mem_congr rfl h

/-- Inserting a fresh element into a finite set adds its weight. -/
theorem setWeight_insert (w : α → ℝ) {S : Set α} (hS : S.Finite) {e : α} (he : e ∉ S) :
    setWeight w (insert e S) = w e + setWeight w S := by
  classical
  rw [setWeight_eq_sum w (hS.insert e), setWeight_eq_sum w hS]
  have hmem : e ∉ hS.toFinset := by simpa using he
  have hfin : (hS.insert e).toFinset = insert e hS.toFinset := by
    ext x; simp
  rw [hfin, Finset.sum_insert hmem]

/-- Removing an element from a finite set subtracts its weight. -/
theorem setWeight_sdiff_singleton (w : α → ℝ) {S : Set α} (hS : S.Finite) {e : α} (he : e ∈ S) :
    setWeight w (S \ {e}) = setWeight w S - w e := by
  have h1 := setWeight_insert w (hS.sdiff (s := S) (t := {e})) (e := e) (by simp)
  rw [Set.insert_sdiff_singleton, insert_eq_of_mem he] at h1
  linarith

/-- Nonnegativity of `setWeight` when `w` is nonnegative on `S`. -/
theorem setWeight_nonneg {w : α → ℝ} {S : Set α} (hS : S.Finite) (hw : ∀ e ∈ S, 0 ≤ w e) :
    0 ≤ setWeight w S := by
  rw [setWeight_eq_sum w hS]
  exact Finset.sum_nonneg fun e he ↦ hw e (hS.mem_toFinset.mp he)

/-- Strict positivity of `setWeight` on a nonempty finite set with strictly positive weights. -/
theorem setWeight_pos {w : α → ℝ} {S : Set α} (hS : S.Finite) (hne : S.Nonempty)
    (hw : ∀ e ∈ S, 0 < w e) : 0 < setWeight w S := by
  rw [setWeight_eq_sum w hS]
  exact Finset.sum_pos (fun e he ↦ hw e (hS.mem_toFinset.mp he))
    (by rwa [Set.Finite.toFinset_nonempty])

/-- Adding a constant `c` to every weight shifts `setWeight` on a finite set `S` by `S.ncard * c`.
-/
theorem setWeight_add_const (w : α → ℝ) (c : ℝ) {S : Set α} (hS : S.Finite) :
    setWeight (fun e ↦ w e + c) S = setWeight w S + (S.ncard : ℝ) * c := by
  rw [setWeight_eq_sum _ hS, setWeight_eq_sum w hS, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, Set.ncard_eq_toFinset_card S hS]

end SetWeight

section CocircuitsAndContraction

variable {α : Type*}

/-- The maximum cardinality `c*(M)` of a cocircuit of a matroid `M`, or `0` if `M` has no
cocircuits (equivalently, `M` has rank `0`). -/
noncomputable def maxCocircuitCard (M : Matroid α) : ℕ :=
  sSup {k : ℕ | ∃ K : Set α, M.IsCocircuit K ∧ K.ncard = k}

/-- Characterization of `maxCocircuitCard M` as a supremum over cocircuit cardinalities. -/
theorem maxCocircuitCard_eq_sSup (M : Matroid α) :
    maxCocircuitCard M = sSup {k : ℕ | ∃ K : Set α, M.IsCocircuit K ∧ K.ncard = k} := by
  rfl

/-- Every cocircuit of a finite matroid `M` has cardinality at most `maxCocircuitCard M`. -/
theorem ncard_le_maxCocircuitCard (M : Matroid α) [M.Finite] {K : Set α}
    (hK : M.IsCocircuit K) : K.ncard ≤ maxCocircuitCard M := by
  refine le_csSup ?_ ⟨K, hK, rfl⟩
  refine ⟨M.E.ncard, ?_⟩
  rintro k ⟨K', hK', rfl⟩
  exact Set.ncard_le_ncard hK'.subset_ground M.ground_finite

/-- Every finite matroid of positive rank admits a maximum-cardinality cocircuit. -/
theorem exists_isCocircuit_ncard_eq_maxCocircuitCard (M : Matroid α) [M.Finite] [M.RankPos] :
    ∃ K : Set α, M.IsCocircuit K ∧ K.ncard = maxCocircuitCard M := by
  have hne : {k : ℕ | ∃ K : Set α, M.IsCocircuit K ∧ K.ncard = k}.Nonempty := by
    obtain ⟨K, hK⟩ := (Matroid.rankPos_iff_exists_isCocircuit (M := M)).mp inferInstance
    exact ⟨K.ncard, K, hK, rfl⟩
  have hbdd : BddAbove {k : ℕ | ∃ K : Set α, M.IsCocircuit K ∧ K.ncard = k} := by
    refine ⟨M.E.ncard, ?_⟩
    rintro k ⟨K', hK', rfl⟩
    exact Set.ncard_le_ncard hK'.subset_ground M.ground_finite
  exact Nat.sSup_mem hne hbdd

/-- Every finite matroid of positive rank has `0 < maxCocircuitCard M`. -/
theorem maxCocircuitCard_pos (M : Matroid α) [M.Finite] [M.RankPos] :
    0 < maxCocircuitCard M := by
  obtain ⟨K, hK, hcard⟩ := exists_isCocircuit_ncard_eq_maxCocircuitCard M
  rw [← hcard]
  exact Set.ncard_pos (M.set_finite K hK.subset_ground) |>.mpr hK.nonempty

/-- If a matroid has no cocircuits (i.e., `¬ M.RankPos`), then `maxCocircuitCard M = 0`. -/
theorem maxCocircuitCard_eq_zero_of_not_rankPos {M : Matroid α} (h : ¬ M.RankPos) :
    maxCocircuitCard M = 0 := by
  have hempty : {k : ℕ | ∃ K : Set α, M.IsCocircuit K ∧ K.ncard = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro K hK _
    exact h (Matroid.rankPos_iff_exists_isCocircuit.mpr ⟨K, hK⟩)
  rw [maxCocircuitCard, hempty, csSup_empty]
  rfl

/-- Deleting loops does not change the bases of a matroid. -/
private theorem removeLoops_isBase_iff (M : Matroid α) {B : Set α} :
    M.removeLoops.IsBase B ↔ M.IsBase B := by
  rw [isBase_iff_maximal_indep, isBase_iff_maximal_indep, removeLoops_indep_eq]

/-- Deleting loops does not change the cocircuits of a matroid. -/
theorem removeLoops_isCocircuit_iff (M : Matroid α) {K : Set α} :
    M.removeLoops.IsCocircuit K ↔ M.IsCocircuit K := by
  rw [isCocircuit_iff_minimal, isCocircuit_iff_minimal]
  simp only [removeLoops_isBase_iff]

/-- Deleting loops preserves the rank of a matroid. -/
theorem removeLoops_rank (M : Matroid α) : M.removeLoops.rank = M.rank := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hB' : M.removeLoops.IsBase B := (removeLoops_isBase_iff M).mpr hB
  rw [← hB'.ncard_eq_rank, ← hB.ncard_eq_rank]

/-- Deleting loops preserves the maximum cocircuit cardinality `maxCocircuitCard`. -/
@[simp]
theorem maxCocircuitCard_removeLoops (M : Matroid α) :
    maxCocircuitCard M.removeLoops = maxCocircuitCard M := by
  unfold maxCocircuitCard
  simp only [removeLoops_isCocircuit_iff]

/-- Loopless single-element contraction `(M ／ {e}).removeLoops`, matching the paper's convention
of eliminating any loops created by contracting `e` (`main.tex:206, 629`). -/
def contractRemoveLoops (M : Matroid α) (e : α) : Matroid α :=
  (M ／ {e}).removeLoops

/-- Characterization of `contractRemoveLoops M e` as `(M ／ {e}).removeLoops`. -/
theorem contractRemoveLoops_eq (M : Matroid α) (e : α) :
    contractRemoveLoops M e = (M ／ {e}).removeLoops := by
  rfl

/-- `contractRemoveLoops M e` is always loopless. -/
instance instLooplessContractRemoveLoops (M : Matroid α) (e : α) :
    (contractRemoveLoops M e).Loopless := by
  dsimp [contractRemoveLoops]
  infer_instance

/-- `contractRemoveLoops M e` is finite whenever `M` is finite. -/
instance instFiniteContractRemoveLoops (M : Matroid α) [M.Finite] (e : α) :
    (contractRemoveLoops M e).Finite := by
  dsimp [contractRemoveLoops]
  have hsub : (M ／ {e}).removeLoops.E ⊆ M.E := by
    rw [removeLoops_ground_eq]
    intro x hx
    exact (contract_ground_subset_ground M {e}) hx.mem_ground
  exact ⟨M.ground_finite.subset hsub⟩

/-- The ground set of `contractRemoveLoops M e` is contained in `M.E \ {e}`. -/
theorem contractRemoveLoops_ground_subset (M : Matroid α) (e : α) :
    (contractRemoveLoops M e).E ⊆ M.E \ {e} := by
  intro x hx
  rw [contractRemoveLoops, removeLoops_ground_eq] at hx
  have hxe : x ∈ (M ／ {e}).E := hx.mem_ground
  rwa [contract_ground] at hxe

/-- Contracting any ground element `e ∈ M.E` strictly decreases the ground-set size. -/
theorem contractRemoveLoops_ncard_lt (M : Matroid α) [M.Finite] {e : α} (he : e ∈ M.E) :
    (contractRemoveLoops M e).E.ncard < M.E.ncard := by
  have hss : (contractRemoveLoops M e).E ⊂ M.E := by
    refine ssubset_iff_subset_ne.mpr
      ⟨(contractRemoveLoops_ground_subset M e).trans Set.sdiff_subset, ?_⟩
    intro heq
    have : e ∈ M.E \ {e} := contractRemoveLoops_ground_subset M e (heq ▸ he)
    exact this.2 rfl
  exact Set.ncard_lt_ncard hss M.ground_finite

/-- Bases of `contractRemoveLoops M e` for a nonloop `e` are precisely sets `B` not containing
`e` such that `insert e B` is a base of `M`. -/
theorem contractRemoveLoops_isBase_iff {M : Matroid α} {e : α} (he : M.IsNonloop e) {B : Set α} :
    (contractRemoveLoops M e).IsBase B ↔ e ∉ B ∧ M.IsBase (insert e B) := by
  rw [contractRemoveLoops, removeLoops_isBase_iff, he.indep.contract_isBase_iff]
  simp only [union_singleton, disjoint_singleton_right, and_comm]

/-- Cocircuits of `contractRemoveLoops M e` are precisely cocircuits of `M` not containing `e`. -/
theorem contractRemoveLoops_isCocircuit_iff (M : Matroid α) (e : α) {K : Set α} :
    (contractRemoveLoops M e).IsCocircuit K ↔ M.IsCocircuit K ∧ e ∉ K := by
  rw [contractRemoveLoops, removeLoops_isCocircuit_iff, contract_isCocircuit_iff,
    disjoint_singleton_right]

/-- Contracting a nonloop `e` decreases the rank of a finite matroid by `1`. -/
theorem contractRemoveLoops_rank_add_one (M : Matroid α) [M.Finite] {e : α} (he : M.IsNonloop e) :
    (contractRemoveLoops M e).rank + 1 = M.rank := by
  obtain ⟨B, hB⟩ := (contractRemoveLoops M e).exists_isBase
  have hB' := (contractRemoveLoops_isBase_iff he).mp hB
  rw [← hB.ncard_eq_rank, ← hB'.2.ncard_eq_rank,
    Set.ncard_insert_of_notMem hB'.1 (M.set_finite B (hB.subset_ground.trans
      ((contractRemoveLoops_ground_subset M e).trans Set.sdiff_subset)))]

/-- **Appendix B Lemma (generalization of Lemma 1 / `lemma_bond_decrease`, `main.tex:633-635`).**
For any finite matroid `M` and any element `e`, contracting `e` cannot increase the maximum
cocircuit cardinality: `c*(M / e) ≤ c*(M)`. -/
theorem maxCocircuitCard_contract_le (M : Matroid α) [M.Finite] (e : α) :
    maxCocircuitCard (M ／ {e}) ≤ maxCocircuitCard M := by
  by_cases hpos : (M ／ {e}).RankPos
  · obtain ⟨K, hK, hcard⟩ := exists_isCocircuit_ncard_eq_maxCocircuitCard (M ／ {e})
    rw [← hcard]
    exact ncard_le_maxCocircuitCard M hK.of_contract
  · rw [maxCocircuitCard_eq_zero_of_not_rankPos hpos]
    exact Nat.zero_le _

/-- Loopless-contraction form of Appendix B Lemma 1:
`maxCocircuitCard (contractRemoveLoops M e) ≤ maxCocircuitCard M`. -/
theorem maxCocircuitCard_contractRemoveLoops_le (M : Matroid α) [M.Finite] (e : α) :
    maxCocircuitCard (contractRemoveLoops M e) ≤ maxCocircuitCard M := by
  rw [contractRemoveLoops, maxCocircuitCard_removeLoops]
  exact maxCocircuitCard_contract_le M e

/-- In a finite loopless matroid of rank `1`, the ground set itself is the unique cocircuit, so
`c*(M) = |M.E|`. -/
theorem maxCocircuitCard_eq_ncard_of_rank_one (M : Matroid α) [M.Finite] [M.Loopless]
    (hr : M.rank = 1) : maxCocircuitCard M = M.E.ncard := by
  have hE_ne : M.E.Nonempty := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hBcard : B.ncard = 1 := by rw [hB.ncard_eq_rank, hr]
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : B.ncard ≠ 0)
    exact ⟨e, hB.subset_ground he⟩
  have _ : M.Nonempty := ⟨hE_ne⟩
  obtain ⟨e₀, he₀⟩ := hE_ne
  have hB₀ : M.IsBase {e₀} := by
    have hind : M.Indep {e₀} := M.subsingleton_indep subsingleton_singleton
      (singleton_subset_iff.mpr he₀)
    obtain ⟨B, hB, heB⟩ := hind.exists_isBase_superset
    have hcard : B.ncard = 1 := by rw [hB.ncard_eq_rank, hr]
    have heq : {e₀} = B := Set.eq_of_subset_of_ncard_le heB (by simp [hcard])
      (M.set_finite B hB.subset_ground)
    rwa [heq]
  have hcoc : M.IsCocircuit M.E := by
    have h := hB₀.compl_closure_sdiff_singleton_isCocircuit (mem_singleton e₀)
    rw [Set.sdiff_self, ← Matroid.loops, M.loops_eq_empty, Set.sdiff_empty] at h
    exact h
  refine le_antisymm ?_ (ncard_le_maxCocircuitCard M hcoc)
  obtain ⟨K, hK, hcard⟩ := exists_isCocircuit_ncard_eq_maxCocircuitCard M
  rw [← hcard]
  exact Set.ncard_le_ncard hK.subset_ground M.ground_finite

/-- Matroid generalization of Lemma 2 (`lemma_contract_bond`, `main.tex:327-330`): in any finite
matroid `M` with `2 ≤ M.rank`, for any maximum-cardinality cocircuit `K`, there exists
an element `e ∈ M.E \ K` such that `K` remains a cocircuit of `contractRemoveLoops M e` and
`c*(M / e) = c*(M)`. -/
theorem exists_contractRemoveLoops_isCocircuit_and_maxCocircuitCard_eq (M : Matroid α)
    [M.Finite] (hr : 2 ≤ M.rank) {K : Set α} (hK : M.IsCocircuit K)
    (hKcard : K.ncard = maxCocircuitCard M) :
    ∃ e ∈ M.E, e ∉ K ∧ (contractRemoveLoops M e).IsCocircuit K ∧
      maxCocircuitCard (contractRemoveLoops M e) = maxCocircuitCard M := by
  have hK_not_all : (M.E \ K).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    have hKE : K = M.E := subset_antisymm hK.subset_ground h
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hBcard : 2 ≤ B.ncard := by rwa [hB.ncard_eq_rank]
    have hBfin : B.Finite := M.set_finite B hB.subset_ground
    have hBnt : B.Nontrivial := (Set.one_lt_ncard hBfin).mp (by omega)
    obtain ⟨a, ha, b, hb, hab⟩ := hBnt
    have hKa : M.IsCocircuit (M.E \ M.closure (B \ {a})) :=
      hB.compl_closure_sdiff_singleton_isCocircuit ha
    have hsub : M.E \ M.closure (B \ {a}) ⊆ K := hKE ▸ Set.sdiff_subset
    have heq : M.E \ M.closure (B \ {a}) = K := (hK.eq_of_superset_isCircuit hKa hsub).symm
    have hb_cl : b ∈ M.closure (B \ {a}) :=
      M.mem_closure_of_mem ⟨hb, hab.symm⟩ (Set.sdiff_subset.trans hB.subset_ground)
    have hbK : b ∈ K := hKE ▸ hB.subset_ground hb
    rw [← heq] at hbK
    exact hbK.2 hb_cl
  obtain ⟨e, heE, heK⟩ := hK_not_all
  have hK' : (contractRemoveLoops M e).IsCocircuit K :=
    (contractRemoveLoops_isCocircuit_iff M e).mpr ⟨hK, heK⟩
  refine ⟨e, heE, heK, hK', le_antisymm (maxCocircuitCard_contractRemoveLoops_le M e) ?_⟩
  rw [← hKcard]
  exact ncard_le_maxCocircuitCard (contractRemoveLoops M e) hK'

private theorem ncard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hf : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp
    rw [hunion]
    calc
      (f a ∪ ⋃ i ∈ s, f i).ncard ≤ (f a).ncard + (⋃ i ∈ s, f i).ncard :=
        Set.ncard_union_le (f a) (⋃ i ∈ s, f i)
      _ ≤ (f a).ncard + ∑ i ∈ s, (f i).ncard :=
        Nat.add_le_add_left (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _

/-- **Appendix B Lemma (`lem:matroid_edge_bound`, generalization of Lemma 3 / `lemma_edge_bound`,
`main.tex:642-644`).** For every finite loopless matroid `M`, `|M.E| ≤ r(M) · c*(M)`. -/
theorem ncard_ground_le_rank_mul_maxCocircuitCard (M : Matroid α) [M.Finite] [M.Loopless] :
    M.E.ncard ≤ M.rank * maxCocircuitCard M := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBfin : B.Finite := M.set_finite B hB.subset_ground
  have hcover : M.E ⊆ ⋃ b ∈ hBfin.toFinset, M.fundCocircuit b B := by
    intro e heE
    by_cases heB : e ∈ B
    · exact mem_biUnion (hBfin.mem_toFinset.mpr heB) (M.mem_fundCocircuit e B)
    · have hC : M.IsCircuit (M.fundCircuit e B) := hB.fundCircuit_isCircuit heE heB
      have hnt : (M.fundCircuit e B).Nontrivial :=
        (Matroid.loopless_iff_forall_isCircuit.mp inferInstance) _ hC
      obtain ⟨b, hbC, hbe⟩ := hnt.exists_ne e
      have hbB : b ∈ B := by
        have hsub := M.fundCircuit_subset_insert e B hbC
        exact (mem_insert_iff.mp hsub).resolve_left hbe
      have heb : e ∈ M.fundCocircuit b B :=
        (hB.mem_fundCocircuit_iff_mem_fundCircuit).mpr hbC
      exact mem_biUnion (hBfin.mem_toFinset.mpr hbB) heb
  have hfin_each : ∀ b ∈ hBfin.toFinset, (M.fundCocircuit b B).Finite := fun b hb ↦
    M.set_finite _ (M.fundCocircuit_isCocircuit (hBfin.mem_toFinset.mp hb) hB).subset_ground
  have hfin_u : (⋃ b ∈ hBfin.toFinset, M.fundCocircuit b B).Finite :=
    hBfin.toFinset.finite_toSet.biUnion hfin_each
  calc
    M.E.ncard ≤ (⋃ b ∈ hBfin.toFinset, M.fundCocircuit b B).ncard :=
      Set.ncard_le_ncard hcover hfin_u
    _ ≤ ∑ b ∈ hBfin.toFinset, (M.fundCocircuit b B).ncard :=
      ncard_biUnion_finset_le hBfin.toFinset (fun b ↦ M.fundCocircuit b B) hfin_each
    _ ≤ ∑ _b ∈ hBfin.toFinset, maxCocircuitCard M := by
      refine Finset.sum_le_sum fun b hb ↦ ?_
      exact ncard_le_maxCocircuitCard M (M.fundCocircuit_isCocircuit (hBfin.mem_toFinset.mp hb) hB)
    _ = M.rank * maxCocircuitCard M := by
      rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card B hBfin, hB.ncard_eq_rank]

end CocircuitsAndContraction

section MinWeightBases

variable {α : Type*}

/-- A subset `B` is a minimum-weight base of `M` under edge/element weights `w : α → ℝ` if `B` is
a base of `M` and `setWeight w B ≤ setWeight w B'` for every base `B'` of `M`. -/
def IsMinWeightBase (M : Matroid α) (w : α → ℝ) (B : Set α) : Prop :=
  M.IsBase B ∧ ∀ B' : Set α, M.IsBase B' → setWeight w B ≤ setWeight w B'

/-- Equivalence unfolding `IsMinWeightBase`. -/
theorem isMinWeightBase_iff (M : Matroid α) (w : α → ℝ) (B : Set α) :
    IsMinWeightBase M w B ↔
      M.IsBase B ∧ ∀ B' : Set α, M.IsBase B' → setWeight w B ≤ setWeight w B' := by
  rfl

/-- A minimum-weight base is in particular a base of `M`. -/
theorem IsMinWeightBase.isBase {M : Matroid α} {w : α → ℝ} {B : Set α}
    (hB : IsMinWeightBase M w B) : M.IsBase B := by
  exact hB.1

/-- A minimum-weight base has weight at most that of any other base of `M`. -/
theorem IsMinWeightBase.le_of_isBase {M : Matroid α} {w : α → ℝ} {B : Set α}
    (hB : IsMinWeightBase M w B) {B' : Set α} (hB' : M.IsBase B') :
    setWeight w B ≤ setWeight w B' := by
  exact hB.2 B' hB'

/-- The minimum total weight `optBaseWeight M w` of a base of `M` under weights `w : α → ℝ`. -/
noncomputable def optBaseWeight (M : Matroid α) (w : α → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ B : Set α, M.IsBase B ∧ setWeight w B = x}

/-- Characterization of `optBaseWeight M w` as the infimum of base weights. -/
theorem optBaseWeight_eq_sInf (M : Matroid α) (w : α → ℝ) :
    optBaseWeight M w = sInf {x : ℝ | ∃ B : Set α, M.IsBase B ∧ setWeight w B = x} := by
  rfl

/-- Every finite matroid admits a minimum-weight base for any weight function `w : α → ℝ`. -/
theorem exists_isMinWeightBase (M : Matroid α) [M.Finite] (w : α → ℝ) :
    ∃ B : Set α, IsMinWeightBase M w B := by
  classical
  let Efin : Finset α := M.ground_finite.toFinset
  let bases : Finset (Finset α) := Efin.powerset.filter fun F ↦ M.IsBase (F : Set α)
  have hne : bases.Nonempty := by
    obtain ⟨B, hB⟩ := M.exists_isBase
    have hBfin := M.set_finite B hB.subset_ground
    refine ⟨hBfin.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩⟩
    · intro x hx
      exact M.ground_finite.mem_toFinset.mpr (hB.subset_ground (hBfin.mem_toFinset.mp hx))
    · simpa using hB
  obtain ⟨F, hFmem, hFmin⟩ := bases.exists_min_image (fun F ↦ ∑ e ∈ F, w e) hne
  have hFbase : M.IsBase (F : Set α) := (Finset.mem_filter.mp hFmem).2
  refine ⟨(F : Set α), hFbase, fun B' hB' ↦ ?_⟩
  have hB'fin := M.set_finite B' hB'.subset_ground
  have hB'mem : hB'fin.toFinset ∈ bases := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      exact M.ground_finite.mem_toFinset.mpr (hB'.subset_ground (hB'fin.mem_toFinset.mp hx))
    · simpa using hB'
  rw [setWeight_coe_finset, setWeight_eq_sum w hB'fin]
  exact hFmin hB'fin.toFinset hB'mem

/-- Any minimum-weight base of a matroid achieves `optBaseWeight M w`. -/
theorem IsMinWeightBase.setWeight_eq_optBaseWeight {M : Matroid α} {w : α → ℝ}
    {B : Set α} (hB : IsMinWeightBase M w B) : setWeight w B = optBaseWeight M w := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨setWeight w B, B, hB.1, rfl⟩ ?_
    rintro x ⟨B', hB', rfl⟩
    exact hB.2 B' hB'
  · refine csInf_le ⟨setWeight w B, ?_⟩ ⟨B, hB.1, rfl⟩
    rintro x ⟨B', hB', rfl⟩
    exact hB.2 B' hB'

/-- Every base `B` of a finite matroid has weight at least `optBaseWeight M w`. -/
theorem optBaseWeight_le_of_isBase (M : Matroid α) [M.Finite] (w : α → ℝ) {B : Set α}
    (hB : M.IsBase B) : optBaseWeight M w ≤ setWeight w B := by
  obtain ⟨B₀, hB₀⟩ := exists_isMinWeightBase M w
  rw [← hB₀.setWeight_eq_optBaseWeight]
  exact hB₀.2 B hB

/-- `optBaseWeight M w` is nonnegative when `w` is nonnegative on `M.E`. -/
theorem optBaseWeight_nonneg (M : Matroid α) [M.Finite] {w : α → ℝ}
    (hw : ∀ e ∈ M.E, 0 ≤ w e) : 0 ≤ optBaseWeight M w := by
  obtain ⟨B, hB⟩ := exists_isMinWeightBase M w
  rw [← hB.setWeight_eq_optBaseWeight]
  exact setWeight_nonneg (M.set_finite B hB.1.subset_ground) fun e he ↦
    hw e (hB.1.subset_ground he)

/-- `optBaseWeight M w` is strictly positive when `M` has positive rank and `w > 0` on `M.E`. -/
theorem optBaseWeight_pos (M : Matroid α) [M.Finite] [M.RankPos] {w : α → ℝ}
    (hw : ∀ e ∈ M.E, 0 < w e) : 0 < optBaseWeight M w := by
  obtain ⟨B, hB⟩ := exists_isMinWeightBase M w
  rw [← hB.setWeight_eq_optBaseWeight]
  exact setWeight_pos (M.set_finite B hB.1.subset_ground) hB.1.nonempty fun e he ↦
    hw e (hB.1.subset_ground he)

/-- Congruence of `optBaseWeight` for weight functions agreeing on `M.E`. -/
theorem optBaseWeight_congr (M : Matroid α) {w₁ w₂ : α → ℝ} (h : ∀ e ∈ M.E, w₁ e = w₂ e) :
    optBaseWeight M w₁ = optBaseWeight M w₂ := by
  unfold optBaseWeight
  congr 1
  ext x
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B, hB, setWeight_congr fun e he ↦ (h e (hB.subset_ground he)).symm⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B, hB, setWeight_congr fun e he ↦ h e (hB.subset_ground he)⟩

/-- Swapping `y ∈ M.fundCircuit x B \ {x}` for `x ∈ M.E \ B` produces another base of `M`. -/
theorem isBase_insert_sdiff_of_mem_fundCircuit {M : Matroid α} [M.Finite] {B : Set α}
    (hB : M.IsBase B) {x y : α} (hxE : x ∈ M.E) (hxB : x ∉ B)
    (hy : y ∈ M.fundCircuit x B \ {x}) : M.IsBase (insert x (B \ {y})) := by
  have hyB : y ∈ B := by
    have hsub := M.fundCircuit_subset_insert x B hy.1
    exact (mem_insert_iff.mp hsub).resolve_left hy.2
  have hyeq : insert x (B \ {y}) = insert x B \ {y} := by
    ext z
    simp only [mem_insert_iff, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hzB, hzy⟩)
      · exact ⟨Or.inl rfl, Ne.symm hy.2⟩
      · exact ⟨Or.inr hzB, hzy⟩
    · rintro ⟨rfl | hzB, hzy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hzB, hzy⟩
  have hind : M.Indep (insert x (B \ {y})) := by
    rw [hyeq]
    exact (hB.indep.mem_fundCircuit_iff (hB.closure_eq ▸ hxE) hxB).mp hy.1
  obtain ⟨B', hB', hsub⟩ := hind.exists_isBase_superset
  have hcard1 : (insert x (B \ {y})).ncard = B.ncard := by
    have hBfin := M.set_finite B hB.subset_ground
    have hxnot : x ∉ B \ {y} := fun h ↦ hxB h.1
    rw [Set.ncard_insert_of_notMem hxnot (hBfin.sdiff),
      Set.ncard_sdiff_singleton_add_one hyB hBfin]
  have hcard2 : B'.ncard = B.ncard := hB'.ncard_eq_ncard_of_isBase hB
  have heq : insert x (B \ {y}) = B' :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (M.set_finite B' hB'.subset_ground)
  rwa [heq]

/-- Given two bases `B, B'` and `x ∈ B' \ B`, there exists `y ∈ M.fundCircuit x B \ {x}` with
`y ∈ B \ B'` such that `insert y (B' \ {x})` is a base of `M`. -/
private theorem exists_fundCircuit_exchange {M : Matroid α} [M.Finite] {B B' : Set α}
    (hB : M.IsBase B) (hB' : M.IsBase B') {x : α} (hxB' : x ∈ B') (hxB : x ∉ B) :
    ∃ y ∈ M.fundCircuit x B \ {x}, y ∈ B \ B' ∧ M.IsBase (insert y (B' \ {x})) := by
  have hxE : x ∈ M.E := hB'.subset_ground hxB'
  have hC : M.IsCircuit (M.fundCircuit x B) := hB.fundCircuit_isCircuit hxE hxB
  have hnot_sub : ¬ (M.fundCircuit x B \ {x} ⊆ M.closure (B' \ {x})) := by
    intro hsub
    have hxcl : x ∈ M.closure (M.fundCircuit x B \ {x}) :=
      hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit x B)
    have hxcl' : x ∈ M.closure (B' \ {x}) :=
      M.closure_subset_closure_of_subset_closure hsub hxcl
    have hind : M.Indep (B' \ {x}) := hB'.indep.subset Set.sdiff_subset
    have hnot : x ∉ M.closure (B' \ {x}) := by
      intro hmem
      have hbasis := (hind.insert_isBasis_iff_mem_closure).mpr hmem
      have hins : insert x (B' \ {x}) = B' :=
        Set.insert_sdiff_singleton.trans (insert_eq_of_mem hxB')
      rw [hins] at hbasis
      have hcard : (B' \ {x}).ncard = B'.ncard := by
        have := hbasis.isBase_of_spanning hB'.spanning
        exact this.ncard_eq_ncard_of_isBase hB'
      have hB'fin := M.set_finite B' hB'.subset_ground
      have hadd := Set.ncard_sdiff_singleton_add_one hxB' hB'fin
      omega
    exact hnot hxcl'
  obtain ⟨y, hy, hycl⟩ := Set.not_subset.mp hnot_sub
  have hyB : y ∈ B := by
    have hsub := M.fundCircuit_subset_insert x B hy.1
    exact (mem_insert_iff.mp hsub).resolve_left hy.2
  have hyE : y ∈ M.E := hB.subset_ground hyB
  have hyB' : y ∉ B' := by
    intro hyB'
    have hymem : y ∈ B' \ {x} := ⟨hyB', hy.2⟩
    exact hycl (M.mem_closure_of_mem hymem (Set.sdiff_subset.trans hB'.subset_ground))
  have hind : M.Indep (insert y (B' \ {x})) :=
    (hB'.indep.subset Set.sdiff_subset).insert_indep_iff.mpr (Or.inl ⟨hyE, hycl⟩)
  obtain ⟨B'', hB'', hsub⟩ := hind.exists_isBase_superset
  have hB'fin := M.set_finite B' hB'.subset_ground
  have hynot : y ∉ B' \ {x} := fun h ↦ hyB' h.1
  have hcard1 : (insert y (B' \ {x})).ncard = B'.ncard := by
    rw [Set.ncard_insert_of_notMem hynot (hB'fin.sdiff),
      Set.ncard_sdiff_singleton_add_one hxB' hB'fin]
  have hcard2 : B''.ncard = B'.ncard := hB''.ncard_eq_ncard_of_isBase hB'
  have heq : insert y (B' \ {x}) = B'' :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (M.set_finite B'' hB''.subset_ground)
  exact ⟨y, hy, ⟨hyB, hyB'⟩, heq ▸ hB''⟩

/-- **Exchange characterization of minimum-weight bases.** A base `B` of a finite matroid `M` has
minimum `w`-weight among all bases if and only if for every `x ∈ M.E \ B` and every
`y ∈ M.fundCircuit x B \ {x}`, `w y ≤ w x`. -/
theorem isMinWeightBase_iff_forall_fundCircuit (M : Matroid α) [M.Finite] (w : α → ℝ)
    {B : Set α} :
    IsMinWeightBase M w B ↔
      M.IsBase B ∧ ∀ x ∈ M.E \ B, ∀ y ∈ M.fundCircuit x B \ {x}, w y ≤ w x := by
  constructor
  · rintro ⟨hB, hmin⟩
    refine ⟨hB, fun x ⟨hxE, hxB⟩ y hy ↦ ?_⟩
    have hB' : M.IsBase (insert x (B \ {y})) :=
      isBase_insert_sdiff_of_mem_fundCircuit hB hxE hxB hy
    have hle := hmin _ hB'
    have hBfin := M.set_finite B hB.subset_ground
    have hyB : y ∈ B :=
      (mem_insert_iff.mp (M.fundCircuit_subset_insert x B hy.1)).resolve_left hy.2
    have hxnot : x ∉ B \ {y} := fun h ↦ hxB h.1
    rw [setWeight_insert w hBfin.sdiff hxnot, setWeight_sdiff_singleton w hBfin hyB] at hle
    linarith
  · rintro ⟨hB, hexch⟩
    refine ⟨hB, fun B' hB' ↦ ?_⟩
    suffices ∀ n : ℕ, ∀ B'' : Set α, M.IsBase B'' → (B'' \ B).ncard = n →
        setWeight w B ≤ setWeight w B'' from this (B' \ B).ncard B' hB' rfl
    intro n
    induction n with
    | zero =>
      intro B'' hB'' hzero
      have hfin : (B'' \ B).Finite := (M.set_finite B'' hB''.subset_ground).sdiff
      have hempty : B'' \ B = ∅ := (Set.ncard_eq_zero hfin).mp hzero
      have hsub : B'' ⊆ B := Set.sdiff_eq_empty.mp hempty
      rw [hB''.eq_of_subset_isBase hB hsub]
    | succ k ih =>
      intro B'' hB'' hcard
      have hne : (B'' \ B).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨x, hxB'', hxB⟩ := hne
      obtain ⟨y, hyfc, ⟨hyB, hyB''⟩, hB3⟩ := exists_fundCircuit_exchange hB hB'' hxB'' hxB
      have hdiff : insert y (B'' \ {x}) \ B = (B'' \ B) \ {x} := by
        ext z
        simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨rfl | ⟨hz1, hz2⟩, hzB⟩
          · exact absurd hyB hzB
          · exact ⟨⟨hz1, hzB⟩, hz2⟩
        · rintro ⟨⟨hz1, hzB⟩, hz2⟩
          exact ⟨Or.inr ⟨hz1, hz2⟩, hzB⟩
      have hcard3 : (insert y (B'' \ {x}) \ B).ncard = k := by
        rw [hdiff]
        have hfin : (B'' \ B).Finite := (M.set_finite B'' hB''.subset_ground).sdiff
        have hxmem : x ∈ B'' \ B := ⟨hxB'', hxB⟩
        have hadd := Set.ncard_sdiff_singleton_add_one hxmem hfin
        omega
      have hih := ih (insert y (B'' \ {x})) hB3 hcard3
      have hB''fin := M.set_finite B'' hB''.subset_ground
      have hwy : w y ≤ w x := hexch x ⟨hB''.subset_ground hxB'', hxB⟩ y hyfc
      have hynot : y ∉ B'' \ {x} := fun h ↦ hyB'' h.1
      rw [setWeight_insert w hB''fin.sdiff hynot,
        setWeight_sdiff_singleton w hB''fin hxB''] at hih
      linarith

/-- Uniqueness of minimum-weight bases when the weight function is injective on `M.E`. -/
theorem IsMinWeightBase.eq_of_injOn {M : Matroid α} [M.Finite] {w : α → ℝ}
    (hinj : Set.InjOn w M.E) {B₁ B₂ : Set α}
    (hB₁ : IsMinWeightBase M w B₁) (hB₂ : IsMinWeightBase M w B₂) : B₁ = B₂ := by
  by_contra hne
  have hnot_sub : ¬ (B₂ ⊆ B₁) := fun h ↦ hne (hB₂.1.eq_of_subset_isBase hB₁.1 h).symm
  obtain ⟨x, hxB₂, hxB₁⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨y, hyfc, ⟨hyB₁, hyB₂⟩, hB₃⟩ := exists_fundCircuit_exchange hB₁.1 hB₂.1 hxB₂ hxB₁
  have h1 : w y ≤ w x :=
    (isMinWeightBase_iff_forall_fundCircuit M w).mp hB₁ |>.2 x ⟨hB₂.1.subset_ground hxB₂, hxB₁⟩
      y hyfc
  have h2 : w x ≤ w y := by
    have hle := hB₂.2 _ hB₃
    have hB₂fin := M.set_finite B₂ hB₂.1.subset_ground
    have hynot : y ∉ B₂ \ {x} := fun h ↦ hyB₂ h.1
    rw [setWeight_insert w hB₂fin.sdiff hynot, setWeight_sdiff_singleton w hB₂fin hxB₂] at hle
    linarith
  have heq : y = x := hinj (hB₁.1.subset_ground hyB₁) (hB₂.1.subset_ground hxB₂) (le_antisymm h1 h2)
  exact hyfc.2 heq

/-- Adding a constant `c` to every weight does not change the set of minimum-weight bases. -/
theorem isMinWeightBase_add_const_iff (M : Matroid α) [M.Finite] (w : α → ℝ) (c : ℝ)
    {B : Set α} : IsMinWeightBase M (fun x ↦ w x + c) B ↔ IsMinWeightBase M w B := by
  constructor <;> rintro ⟨hB, hmin⟩ <;> refine ⟨hB, fun B' hB' ↦ ?_⟩
  · have hle := hmin B' hB'
    rw [setWeight_add_const w c (M.set_finite B hB.subset_ground),
      setWeight_add_const w c (M.set_finite B' hB'.subset_ground),
      hB.ncard_eq_ncard_of_isBase hB'] at hle
    linarith
  · rw [setWeight_add_const w c (M.set_finite B hB.subset_ground),
      setWeight_add_const w c (M.set_finite B' hB'.subset_ground),
      hB.ncard_eq_ncard_of_isBase hB']
    linarith [hmin B' hB']

/-- In a loopless finite matroid, any element `e ∈ M.E` of strictly minimal weight belongs to every
minimum-weight base. -/
theorem IsMinWeightBase.mem_of_strict_min {M : Matroid α} [M.Finite] [M.Loopless] {w : α → ℝ}
    {B : Set α} (hB : IsMinWeightBase M w B) {e : α} (heE : e ∈ M.E)
    (hmin : ∀ f ∈ M.E, f ≠ e → w e < w f) : e ∈ B := by
  by_contra heB
  have hC : M.IsCircuit (M.fundCircuit e B) := hB.1.fundCircuit_isCircuit heE heB
  have hnt : (M.fundCircuit e B).Nontrivial :=
    (Matroid.loopless_iff_forall_isCircuit.mp inferInstance) _ hC
  obtain ⟨f, hfC, hfe⟩ := hnt.exists_ne e
  have hfB : f ∈ B := (mem_insert_iff.mp (M.fundCircuit_subset_insert e B hfC)).resolve_left hfe
  have hwf : w f ≤ w e :=
    (isMinWeightBase_iff_forall_fundCircuit M w).mp hB |>.2 e ⟨heE, heB⟩ f ⟨hfC, hfe⟩
  linarith [hmin f (hB.1.subset_ground hfB) hfe]

/-- If `B` is a minimum-weight base of `M` containing a nonloop `e`, then `B \ {e}` is a
minimum-weight base of `contractRemoveLoops M e`. -/
theorem IsMinWeightBase.sdiff_singleton_contractRemoveLoops {M : Matroid α} [M.Finite]
    {w : α → ℝ} {B : Set α} (hB : IsMinWeightBase M w B) {e : α} (he : M.IsNonloop e)
    (heB : e ∈ B) : IsMinWeightBase (contractRemoveLoops M e) w (B \ {e}) := by
  have hB' : (contractRemoveLoops M e).IsBase (B \ {e}) := by
    rw [contractRemoveLoops_isBase_iff he]
    exact ⟨by simp, by rw [Set.insert_sdiff_singleton, insert_eq_of_mem heB]; exact hB.1⟩
  refine ⟨hB', fun B₂ hB₂ ↦ ?_⟩
  have hB₂' := (contractRemoveLoops_isBase_iff he).mp hB₂
  have hle := hB.2 (insert e B₂) hB₂'.2
  have hBfin := M.set_finite B hB.1.subset_ground
  have hB₂fin := (contractRemoveLoops M e).set_finite B₂ hB₂.subset_ground
  rw [setWeight_insert w hB₂fin hB₂'.1] at hle
  rw [setWeight_sdiff_singleton w hBfin heB]
  linarith

/-- Bridge to `CslibFrontier.Algorithms.Lean.Matroid.greedyMinBasis` (Edmonds' greedy algorithm /
Definition `SAM`, `main.tex:368-370, 566`): when `xs` lists `M.E`, `greedyMinBasis` always outputs
a minimum-weight base of `M`. -/
theorem greedyMinBasis_isMinWeightBase [DecidableEq α] {M : Matroid α} [M.Finite]
    {indep : Finset α → Bool} (hM : ∀ S : Finset α, indep S = true ↔ M.Indep (S : Set α))
    (w : α → ℝ) (xs : List α) (hxs : {x | x ∈ xs} = M.E) :
    IsMinWeightBase M w ((Cslib.Algorithms.Lean.Matroid.greedyMinBasis indep w xs : Finset α) :
      Set α) := by
  have hbasis' := Cslib.Algorithms.Lean.Matroid.greedyMinBasis_isBasis' hM w xs
  rw [hxs, Matroid.isBasis'_iff_isBasis subset_rfl, Matroid.isBasis_ground_iff] at hbasis'
  refine ⟨hbasis', fun B' hB' ↦ ?_⟩
  have hB'fin := M.set_finite B' hB'.subset_ground
  have hB'basis' : M.IsBasis' ((hB'fin.toFinset : Finset α) : Set α) {x | x ∈ xs} := by
    rw [hxs, Matroid.isBasis'_iff_isBasis subset_rfl, Matroid.isBasis_ground_iff]
    simpa using hB'
  rw [setWeight_coe_finset, setWeight_eq_sum w hB'fin]
  exact Cslib.Algorithms.Lean.Matroid.greedyMinBasis_le_sum hM w xs hB'basis'

/-- The exchange element `e*` associated with a base `B` and an element `e ∈ M.E` under weights
`w : α → ℝ` (`main.tex:427-428, 444`): `f = e` if `e ∈ B`, and otherwise `f` maximizes `w` over
`M.fundCircuit e B \ {e}`. -/
def IsExchangeElem (M : Matroid α) (w : α → ℝ) (B : Set α) (e f : α) : Prop :=
  (e ∈ B ∧ f = e) ∨
    (e ∉ B ∧ f ∈ M.fundCircuit e B \ {e} ∧ ∀ g ∈ M.fundCircuit e B \ {e}, w g ≤ w f)

/-- Equivalence characterizing `IsExchangeElem`. -/
theorem isExchangeElem_iff (M : Matroid α) (w : α → ℝ) (B : Set α) (e f : α) :
    IsExchangeElem M w B e f ↔
      (e ∈ B ∧ f = e) ∨
        (e ∉ B ∧ f ∈ M.fundCircuit e B \ {e} ∧ ∀ g ∈ M.fundCircuit e B \ {e}, w g ≤ w f) := by
  rfl

/-- Every element `e ∈ M.E` of a finite loopless matroid has an exchange element `e* ∈ M.E`
relative to any base `B`. -/
theorem exists_isExchangeElem (M : Matroid α) [M.Finite] [M.Loopless] (w : α → ℝ)
    {B : Set α} (hB : M.IsBase B) {e : α} (heE : e ∈ M.E) :
    ∃ f ∈ M.E, IsExchangeElem M w B e f := by
  classical
  by_cases heB : e ∈ B
  · exact ⟨e, heE, Or.inl ⟨heB, rfl⟩⟩
  · have hC : M.IsCircuit (M.fundCircuit e B) := hB.fundCircuit_isCircuit heE heB
    have hnt : (M.fundCircuit e B).Nontrivial :=
      (Matroid.loopless_iff_forall_isCircuit.mp inferInstance) _ hC
    have hfin : (M.fundCircuit e B \ {e}).Finite :=
      (M.set_finite _ hC.subset_ground).sdiff
    have hne : hfin.toFinset.Nonempty := by
      obtain ⟨g, hgC, hge⟩ := hnt.exists_ne e
      exact ⟨g, hfin.mem_toFinset.mpr ⟨hgC, hge⟩⟩
    obtain ⟨f, hfmem, hfmax⟩ := hfin.toFinset.exists_max_image w hne
    have hf : f ∈ M.fundCircuit e B \ {e} := hfin.mem_toFinset.mp hfmem
    have hfE : f ∈ M.E := hC.subset_ground hf.1
    refine ⟨f, hfE, Or.inr ⟨heB, hf, fun g hg ↦ hfmax g (hfin.mem_toFinset.mpr hg)⟩⟩

/-- **Deterministic matroid contraction identity (underlying Lemma 6 / `lemma_contract_opt`,
`main.tex:445-470`).** For a finite matroid `M`, any minimum-weight base `B`, any nonloop `e` of
`M`, and any exchange element `f` for `(B, e)`, we have
`optBaseWeight M w - w f = optBaseWeight (contractRemoveLoops M e) w`. -/
theorem optBaseWeight_sub_eq_contractRemoveLoops (M : Matroid α) [M.Finite]
    (w : α → ℝ) {B : Set α} (hB : IsMinWeightBase M w B) {e f : α} (he : M.IsNonloop e)
    (hf : IsExchangeElem M w B e f) :
    optBaseWeight M w - w f = optBaseWeight (contractRemoveLoops M e) w := by
  have heE : e ∈ M.E := he.mem_ground
  rcases hf with ⟨heB, rfl⟩ | ⟨heB, hffc, hfmax⟩
  · have hB' := hB.sdiff_singleton_contractRemoveLoops he heB
    rw [← hB.setWeight_eq_optBaseWeight, ← hB'.setWeight_eq_optBaseWeight,
      setWeight_sdiff_singleton w (M.set_finite B hB.1.subset_ground) heB]
  · classical
    let w' : α → ℝ := Function.update w e (w f)
    have hB_w' : IsMinWeightBase M w' B := by
      rw [isMinWeightBase_iff_forall_fundCircuit]
      refine ⟨hB.1, fun x ⟨hxE, hxB⟩ y hy ↦ ?_⟩
      have hyB : y ∈ B :=
        (mem_insert_iff.mp (M.fundCircuit_subset_insert x B hy.1)).resolve_left hy.2
      have hye : y ≠ e := fun h ↦ heB (h ▸ hyB)
      have hwy' : w' y = w y := Function.update_of_ne hye _ _
      rw [hwy']
      by_cases hxe : x = e
      · subst hxe
        dsimp only [w']
        rw [Function.update_self]
        exact hfmax y hy
      · dsimp only [w']
        rw [Function.update_of_ne hxe]
        exact ((isMinWeightBase_iff_forall_fundCircuit M w).mp hB).2 x ⟨hxE, hxB⟩ y hy
    have hB_swap : M.IsBase (insert e (B \ {f})) :=
      isBase_insert_sdiff_of_mem_fundCircuit hB.1 heE heB hffc
    have hB_swap_c : (contractRemoveLoops M e).IsBase (B \ {f}) := by
      rw [contractRemoveLoops_isBase_iff he]
      exact ⟨fun h ↦ heB h.1, hB_swap⟩
    have hfB : f ∈ B :=
      (mem_insert_iff.mp (M.fundCircuit_subset_insert e B hffc.1)).resolve_left hffc.2
    have hBfin := M.set_finite B hB.1.subset_ground
    have hle : optBaseWeight (contractRemoveLoops M e) w ≤ optBaseWeight M w - w f := by
      calc
        optBaseWeight (contractRemoveLoops M e) w ≤ setWeight w (B \ {f}) :=
          optBaseWeight_le_of_isBase (contractRemoveLoops M e) w hB_swap_c
        _ = setWeight w B - w f := setWeight_sdiff_singleton w hBfin hfB
        _ = optBaseWeight M w - w f := by rw [hB.setWeight_eq_optBaseWeight]
    have hge : optBaseWeight M w - w f ≤ optBaseWeight (contractRemoveLoops M e) w := by
      obtain ⟨B₂, hB₂⟩ := exists_isMinWeightBase (contractRemoveLoops M e) w
      have hB₂' := (contractRemoveLoops_isBase_iff he).mp hB₂.1
      have hB₂fin := (contractRemoveLoops M e).set_finite B₂ hB₂.1.subset_ground
      have hw'B : setWeight w' B = setWeight w B :=
        setWeight_congr fun x hx ↦ Function.update_of_ne (by rintro rfl; exact heB hx) _ _
      have hw'B₂ : setWeight w' (insert e B₂) = w f + setWeight w B₂ := by
        rw [setWeight_insert w' hB₂fin hB₂'.1]
        have hwe : w' e = w f := Function.update_self e (w f) w
        rw [hwe]
        congr 1
        exact setWeight_congr fun x hx ↦
          Function.update_of_ne (by rintro rfl; exact hB₂'.1 hx) _ _
      have hmin' := hB_w'.2 (insert e B₂) hB₂'.2
      rw [hw'B, hw'B₂, hB.setWeight_eq_optBaseWeight, hB₂.setWeight_eq_optBaseWeight] at hmin'
      linarith
    exact le_antisymm hge hle

/-- **Appendix B Lemma (generalization of Lemma 4 / `lemma_circuit_same_weight`,
`main.tex:650-658`).** If `B₁` and `B₂` are two minimum-weight bases of a finite matroid `M`,
`e ∈ M.E` is not in `B₁` or `B₂`, and `fᵢ` maximizes `w` over `M.fundCircuit e Bᵢ \ {e}` for
`i ∈ {1, 2}`, then `w f₁ = w f₂`. -/
theorem weight_eq_of_isMinWeightBase_fundCircuit_max (M : Matroid α) [M.Finite]
    (w : α → ℝ) {B₁ B₂ : Set α} (hB₁ : IsMinWeightBase M w B₁) (hB₂ : IsMinWeightBase M w B₂)
    {e f₁ f₂ : α} (heE : e ∈ M.E) (he₁ : e ∉ B₁) (he₂ : e ∉ B₂)
    (hf₁ : f₁ ∈ M.fundCircuit e B₁ \ {e}) (hf₂ : f₂ ∈ M.fundCircuit e B₂ \ {e})
    (hmax₁ : ∀ g ∈ M.fundCircuit e B₁ \ {e}, w g ≤ w f₁)
    (hmax₂ : ∀ g ∈ M.fundCircuit e B₂ \ {e}, w g ≤ w f₂) : w f₁ = w f₂ := by
  have he : M.IsNonloop e := by
    refine ⟨fun hl ↦ ?_, heE⟩
    have hC : M.IsCircuit {e} := hl.isCircuit
    have heq : M.fundCircuit e B₁ = {e} :=
      (hC.eq_fundCircuit_of_subset hB₁.1.indep (singleton_subset_iff.mpr (mem_insert e _))).symm
    rw [heq, Set.sdiff_self] at hf₁
    exact hf₁
  have h1 := optBaseWeight_sub_eq_contractRemoveLoops M w hB₁ he (Or.inr ⟨he₁, hf₁, hmax₁⟩)
  have h2 := optBaseWeight_sub_eq_contractRemoveLoops M w hB₂ he (Or.inr ⟨he₂, hf₂, hmax₂⟩)
  linarith

end MinWeightBases

end Papers.arxiv_2409_16119
