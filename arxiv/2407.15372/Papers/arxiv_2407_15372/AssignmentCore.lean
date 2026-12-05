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

public import PaperLib.Optimization.Combinatorial.Hungarian
public import Papers.arxiv_2407_15372.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Assignment Games and Core Nonemptiness

This module formalizes bipartite assignment games (`assignmentGame`, matching Section 10 of Dornai
and Pintér, `arXiv:2407.15372v1`), their exact core characterization via pair and individual
nonnegativity constraints, and Shapley–Shubik core nonemptiness (and `idUtility`-balancedness)
via Hungarian strong duality from `PaperLib.Optimization.Combinatorial.Hungarian`.

## Main declarations

- `Papers.«arxiv-2407.15372».assignmentProfits`: joint buyer-seller trading profit
  `a_{i,j} = max 0 (h_{i,j} - c_j)`.
- `Papers.«arxiv-2407.15372».IsMatchingOn`, `Papers.«arxiv-2407.15372».matchingsOn`: bipartite
  matchings between buyer and seller coalitions.
- `Papers.«arxiv-2407.15372».buyersIn`, `Papers.«arxiv-2407.15372».sellersIn`,
  `Papers.«arxiv-2407.15372».assignmentGame`: characteristic function `w_A` on `M ⊕ M'`.
- `Papers.«arxiv-2407.15372».matchingIndicator`,
  `Papers.«arxiv-2407.15372».isBipartiteMatching_matchingIndicator`,
  `Papers.«arxiv-2407.15372».matchingOfLeftEmbedding`,
  `Papers.«arxiv-2407.15372».matchingOfRightEmbedding`: bridge to
  `Optimization.IsBipartiteMatching`.
- `Papers.«arxiv-2407.15372».mem_uCore_assignmentGame_iff`,
  `Papers.«arxiv-2407.15372».uCore_assignmentGame_nonempty`,
  `Papers.«arxiv-2407.15372».isUBalanced_assignmentGame`: core description and Shapley–Shubik
  nonemptiness for all finite buyer and seller types `M, M'`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15372v1`), Section 10
(`\label{sec:application}`), lines 1312–1344 (`w_A`, `\text{core}(w_A)`, and Shapley–Shubik core
nonemptiness).
-/

public section

namespace Papers.arxiv_2407_15372

open scoped BigOperators

section ProfitAndMatchings

variable {M M' : Type*}

/-- Joint trading profit `a_{i,j} = max 0 (h_{i,j} - c_j)` between buyer `i` and seller `j`. -/
def assignmentProfits (h : M → M' → ℝ) (c : M' → ℝ) (i : M) (j : M') : ℝ :=
  max 0 (h i j - c j)

theorem assignmentProfits_def (h : M → M' → ℝ) (c : M' → ℝ) :
    assignmentProfits h c = fun i j ↦ max 0 (h i j - c j) := by
  rfl

@[simp]
theorem assignmentProfits_apply (h : M → M' → ℝ) (c : M' → ℝ) (i : M) (j : M') :
    assignmentProfits h c i j = max 0 (h i j - c j) := by
  rfl

theorem assignmentProfits_nonneg (h : M → M' → ℝ) (c : M' → ℝ) (i : M) (j : M') :
    0 ≤ assignmentProfits h c i j :=
  le_max_left 0 (h i j - c j)

theorem assignmentProfits_zero {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j) (i : M) (j : M') :
    assignmentProfits a 0 i j = a i j := by
  simp [assignmentProfits, ha i j]

/-- A set `μ : Finset (M × M')` is a matching between `S` and `T` if every pair lies in `S × T`
and each buyer in `S` and each seller in `T` appears in at most one pair of `μ`. -/
def IsMatchingOn (S : Finset M) (T : Finset M') (μ : Finset (M × M')) : Prop :=
  (∀ p ∈ μ, p.1 ∈ S ∧ p.2 ∈ T) ∧
    (∀ p ∈ μ, ∀ q ∈ μ, p.1 = q.1 → p = q) ∧
    (∀ p ∈ μ, ∀ q ∈ μ, p.2 = q.2 → p = q)

theorem isMatchingOn_def (S : Finset M) (T : Finset M') (μ : Finset (M × M')) :
    IsMatchingOn S T μ =
      ((∀ p ∈ μ, p.1 ∈ S ∧ p.2 ∈ T) ∧
        (∀ p ∈ μ, ∀ q ∈ μ, p.1 = q.1 → p = q) ∧
        (∀ p ∈ μ, ∀ q ∈ μ, p.2 = q.2 → p = q)) := by
  rfl

@[simp]
theorem isMatchingOn_iff {S : Finset M} {T : Finset M'} {μ : Finset (M × M')} :
    IsMatchingOn S T μ ↔
      (∀ p ∈ μ, p.1 ∈ S ∧ p.2 ∈ T) ∧
        (∀ p ∈ μ, ∀ q ∈ μ, p.1 = q.1 → p = q) ∧
        (∀ p ∈ μ, ∀ q ∈ μ, p.2 = q.2 → p = q) :=
  Iff.rfl

theorem isMatchingOn_empty (S : Finset M) (T : Finset M') : IsMatchingOn S T ∅ := by
  simp

theorem isMatchingOn_singleton {S : Finset M} {T : Finset M'} {i : M} {j : M'}
    (hi : i ∈ S) (hj : j ∈ T) : IsMatchingOn S T {(i, j)} := by
  simp [hi, hj]

theorem IsMatchingOn.mono {S S' : Finset M} {T T' : Finset M'} {μ : Finset (M × M')}
    (hS : S ⊆ S') (hT : T ⊆ T') (hμ : IsMatchingOn S T μ) : IsMatchingOn S' T' μ :=
  ⟨fun p hp ↦ ⟨hS (hμ.1 p hp).1, hT (hμ.1 p hp).2⟩, hμ.2.1, hμ.2.2⟩

theorem IsMatchingOn.subset_product {S : Finset M} {T : Finset M'} {μ : Finset (M × M')}
    (hμ : IsMatchingOn S T μ) : μ ⊆ S ×ˢ T := fun p hp ↦
  Finset.mem_product.mpr (hμ.1 p hp)

theorem IsMatchingOn.subset {S : Finset M} {T : Finset M'} {μ μ' : Finset (M × M')}
    (hsub : μ' ⊆ μ) (hμ : IsMatchingOn S T μ) : IsMatchingOn S T μ' :=
  ⟨fun p hp ↦ hμ.1 p (hsub hp),
    fun p hp q hq ↦ hμ.2.1 p (hsub hp) q (hsub hq),
    fun p hp q hq ↦ hμ.2.2 p (hsub hp) q (hsub hq)⟩

theorem IsMatchingOn.eq_empty_of_left_empty {T : Finset M'} {μ : Finset (M × M')}
    (hμ : IsMatchingOn ∅ T μ) : μ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  exact Finset.notMem_empty p.1 (hμ.1 p hp).1

theorem IsMatchingOn.eq_empty_of_right_empty {S : Finset M} {μ : Finset (M × M')}
    (hμ : IsMatchingOn S ∅ μ) : μ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  exact Finset.notMem_empty p.2 (hμ.1 p hp).2

theorem IsMatchingOn.eq_empty_or_singleton {i : M} {j : M'} {μ : Finset (M × M')}
    (hμ : IsMatchingOn {i} {j} μ) : μ = ∅ ∨ μ = {(i, j)} := by
  by_cases hmem : (i, j) ∈ μ
  · refine Or.inr (Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun p hp ↦ ?_⟩)
    obtain ⟨hp1, hp2⟩ := hμ.1 p hp
    rw [Finset.mem_singleton] at hp1 hp2
    exact Prod.ext hp1 hp2
  · refine Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ hmem ?_)
    obtain ⟨hp1, hp2⟩ := hμ.1 p hp
    rw [Finset.mem_singleton] at hp1 hp2
    have hpeq : p = (i, j) := Prod.ext hp1 hp2
    rwa [← hpeq]

/-- The finite collection `ℳ(S, T)` of all bipartite matchings between `S` and `T`. -/
noncomputable def matchingsOn (S : Finset M) (T : Finset M') : Finset (Finset (M × M')) := by
  classical exact (S ×ˢ T).powerset.filter fun μ ↦ IsMatchingOn S T μ

@[simp]
theorem mem_matchingsOn_iff {S : Finset M} {T : Finset M'} {μ : Finset (M × M')} :
    μ ∈ matchingsOn S T ↔ IsMatchingOn S T μ := by
  classical
  simp only [matchingsOn, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.subset_product, h⟩⟩

theorem empty_mem_matchingsOn (S : Finset M) (T : Finset M') : ∅ ∈ matchingsOn S T :=
  mem_matchingsOn_iff.mpr (isMatchingOn_empty S T)

theorem matchingsOn_nonempty (S : Finset M) (T : Finset M') : (matchingsOn S T).Nonempty :=
  ⟨∅, empty_mem_matchingsOn S T⟩

theorem singleton_mem_matchingsOn {S : Finset M} {T : Finset M'} {i : M} {j : M'}
    (hi : i ∈ S) (hj : j ∈ T) : {(i, j)} ∈ matchingsOn S T :=
  mem_matchingsOn_iff.mpr (isMatchingOn_singleton hi hj)

private lemma sum_fst_le_sum_set {S : Finset M} {T : Finset M'}
    {μ : Finset (M × M')} (hμ : IsMatchingOn S T μ) {x : M → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ p ∈ μ, x p.1 ≤ ∑ i ∈ S, x i := by
  classical
  have himg : ∑ p ∈ μ, x p.1 = ∑ i ∈ μ.image Prod.fst, x i := by
    symm
    exact Finset.sum_image fun p hp q hq hpq ↦ hμ.2.1 p hp q hq hpq
  have hsub : μ.image Prod.fst ⊆ S := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact (hμ.1 p hp).1
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hx i

private lemma sum_snd_le_sum_set {S : Finset M} {T : Finset M'}
    {μ : Finset (M × M')} (hμ : IsMatchingOn S T μ) {y : M' → ℝ} (hy : ∀ j, 0 ≤ y j) :
    ∑ p ∈ μ, y p.2 ≤ ∑ j ∈ T, y j := by
  classical
  have himg : ∑ p ∈ μ, y p.2 = ∑ j ∈ μ.image Prod.snd, y j := by
    symm
    exact Finset.sum_image fun p hp q hq hpq ↦ hμ.2.2 p hp q hq hpq
  have hsub : μ.image Prod.snd ⊆ T := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact (hμ.1 p hp).2
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hy j

end ProfitAndMatchings

section CoalitionProjections

section Buyers

variable {M M' : Type*} [Fintype M] [DecidableEq M] [DecidableEq M']

/-- The buyer subset `C ∩ M` of a coalition `C : Finset (M ⊕ M')`. -/
def buyersIn (C : Finset (M ⊕ M')) : Finset M :=
  Finset.univ.filter fun i ↦ Sum.inl i ∈ C

theorem buyersIn_def (C : Finset (M ⊕ M')) :
    buyersIn C = Finset.univ.filter fun i ↦ Sum.inl i ∈ C := by
  rfl

@[simp]
theorem mem_buyersIn_iff {C : Finset (M ⊕ M')} {i : M} :
    i ∈ buyersIn C ↔ Sum.inl i ∈ C := by
  simp [buyersIn]

@[simp]
theorem buyersIn_empty : buyersIn (∅ : Finset (M ⊕ M')) = ∅ := by ext i; simp

theorem buyersIn_singleton_inl (i : M) : buyersIn ({Sum.inl i} : Finset (M ⊕ M')) = {i} := by
  ext i'; simp

theorem buyersIn_singleton_inr (j : M') : buyersIn ({Sum.inr j} : Finset (M ⊕ M')) = ∅ := by
  ext i; simp

theorem buyersIn_pair_inl_inr (i : M) (j : M') :
    buyersIn ({Sum.inl i, Sum.inr j} : Finset (M ⊕ M')) = {i} := by ext i'; simp

end Buyers

section Sellers

variable {M M' : Type*} [Fintype M'] [DecidableEq M] [DecidableEq M']

/-- The seller subset `C ∩ M'` of a coalition `C : Finset (M ⊕ M')`. -/
def sellersIn (C : Finset (M ⊕ M')) : Finset M' :=
  Finset.univ.filter fun j ↦ Sum.inr j ∈ C

theorem sellersIn_def (C : Finset (M ⊕ M')) :
    sellersIn C = Finset.univ.filter fun j ↦ Sum.inr j ∈ C := by
  rfl

@[simp]
theorem mem_sellersIn_iff {C : Finset (M ⊕ M')} {j : M'} :
    j ∈ sellersIn C ↔ Sum.inr j ∈ C := by simp [sellersIn]

@[simp]
theorem sellersIn_empty : sellersIn (∅ : Finset (M ⊕ M')) = ∅ := by ext j; simp

theorem sellersIn_singleton_inl (i : M) : sellersIn ({Sum.inl i} : Finset (M ⊕ M')) = ∅ := by
  ext j; simp

theorem sellersIn_singleton_inr (j : M') : sellersIn ({Sum.inr j} : Finset (M ⊕ M')) = {j} := by
  ext j'; simp

theorem sellersIn_pair_inl_inr (i : M) (j : M') :
    sellersIn ({Sum.inl i, Sum.inr j} : Finset (M ⊕ M')) = {j} := by ext j'; simp

end Sellers

section CoalitionDecomp

variable {M M' : Type*} [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']

@[simp]
theorem buyersIn_univ : buyersIn (Finset.univ : Finset (M ⊕ M')) = Finset.univ := by ext i; simp

@[simp]
theorem sellersIn_univ : sellersIn (Finset.univ : Finset (M ⊕ M')) = Finset.univ := by ext j; simp

private lemma disjoint_map_buyersIn_sellersIn (C : Finset (M ⊕ M')) :
    Disjoint ((buyersIn C).map Function.Embedding.inl)
      ((sellersIn C).map Function.Embedding.inr) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hp hq
  rcases hp with ⟨i, _, rfl⟩
  rcases hq with ⟨j, _, h⟩
  exact Sum.inr_ne_inl h

private lemma disjUnion_buyersIn_sellersIn_eq (C : Finset (M ⊕ M')) :
    ((buyersIn C).map Function.Embedding.inl).disjUnion
      ((sellersIn C).map Function.Embedding.inr) (disjoint_map_buyersIn_sellersIn C) = C := by
  ext p
  cases p with
  | inl i => simp
  | inr j => simp

theorem card_eq_buyersIn_add_sellersIn (C : Finset (M ⊕ M')) :
    C.card = (buyersIn C).card + (sellersIn C).card := by
  conv_lhs => rw [← disjUnion_buyersIn_sellersIn_eq C]
  rw [Finset.card_disjUnion, Finset.card_map, Finset.card_map]

theorem coalitionSum_eq_buyersIn_add_sellersIn (z : M ⊕ M' → ℝ) (C : Finset (M ⊕ M')) :
    coalitionSum z C =
      ∑ i ∈ buyersIn C, z (Sum.inl i) + ∑ j ∈ sellersIn C, z (Sum.inr j) := by
  simp only [coalitionSum_apply]
  conv_lhs => rw [← disjUnion_buyersIn_sellersIn_eq C]
  rw [Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  rfl

end CoalitionDecomp

end CoalitionProjections

section AssignmentGame

variable {M M' : Type*} [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']

/-- Characteristic function `w_A(C) = max { ∑_{(i, j) ∈ μ} a_{i, j} | μ ∈ ℳ(C ∩ M, C ∩ M') }`
of the assignment game determined by profit matrix `a : M → M' → ℝ`. -/
noncomputable def assignmentGame (a : M → M' → ℝ) (C : Finset (M ⊕ M')) : ℝ :=
  (matchingsOn (buyersIn C) (sellersIn C)).sup' (matchingsOn_nonempty _ _)
    fun μ ↦ ∑ p ∈ μ, a p.1 p.2

theorem assignmentGame_def (a : M → M' → ℝ) (C : Finset (M ⊕ M')) :
    assignmentGame a C =
      (matchingsOn (buyersIn C) (sellersIn C)).sup' (matchingsOn_nonempty _ _)
        fun μ ↦ ∑ p ∈ μ, a p.1 p.2 := by
  rfl

theorem sum_le_assignmentGame_of_mem_matchingsOn (a : M → M' → ℝ) {C : Finset (M ⊕ M')}
    {μ : Finset (M × M')} (hμ : μ ∈ matchingsOn (buyersIn C) (sellersIn C)) :
    ∑ p ∈ μ, a p.1 p.2 ≤ assignmentGame a C :=
  Finset.le_sup' (fun μ ↦ ∑ p ∈ μ, a p.1 p.2) hμ

theorem sum_le_assignmentGame_of_isMatchingOn (a : M → M' → ℝ) {C : Finset (M ⊕ M')}
    {μ : Finset (M × M')} (hμ : IsMatchingOn (buyersIn C) (sellersIn C) μ) :
    ∑ p ∈ μ, a p.1 p.2 ≤ assignmentGame a C :=
  sum_le_assignmentGame_of_mem_matchingsOn a (mem_matchingsOn_iff.mpr hμ)

theorem exists_optimal_matchingOn (a : M → M' → ℝ) (C : Finset (M ⊕ M')) :
    ∃ μ ∈ matchingsOn (buyersIn C) (sellersIn C), ∑ p ∈ μ, a p.1 p.2 = assignmentGame a C := by
  obtain ⟨μ, hμ, heq⟩ := Finset.exists_mem_eq_sup'
    (matchingsOn_nonempty (buyersIn C) (sellersIn C)) fun μ ↦ ∑ p ∈ μ, a p.1 p.2
  exact ⟨μ, hμ, heq.symm⟩

theorem assignmentGame_nonneg (a : M → M' → ℝ) (C : Finset (M ⊕ M')) :
    0 ≤ assignmentGame a C := by
  have hle := sum_le_assignmentGame_of_mem_matchingsOn a
    (empty_mem_matchingsOn (buyersIn C) (sellersIn C))
  simpa using hle

@[simp]
theorem assignmentGame_empty (a : M → M' → ℝ) : assignmentGame a ∅ = 0 := by
  apply le_antisymm
  · rw [assignmentGame_def]
    refine Finset.sup'_le _ _ fun μ hμ ↦ ?_
    rw [buyersIn_empty, sellersIn_empty, mem_matchingsOn_iff] at hμ
    rw [hμ.eq_empty_of_left_empty, Finset.sum_empty]
  · exact assignmentGame_nonneg a ∅

theorem assignmentGame_isTUGame (a : M → M' → ℝ) : IsTUGame (assignmentGame a) :=
  isTUGame_iff.mpr (assignmentGame_empty a)

theorem assignmentGame_singleton_left (a : M → M' → ℝ) (i : M) :
    assignmentGame a {Sum.inl i} = 0 := by
  apply le_antisymm
  · rw [assignmentGame_def]
    refine Finset.sup'_le _ _ fun μ hμ ↦ ?_
    rw [sellersIn_singleton_inl, mem_matchingsOn_iff] at hμ
    rw [hμ.eq_empty_of_right_empty, Finset.sum_empty]
  · exact assignmentGame_nonneg a {Sum.inl i}

theorem assignmentGame_singleton_right (a : M → M' → ℝ) (j : M') :
    assignmentGame a {Sum.inr j} = 0 := by
  apply le_antisymm
  · rw [assignmentGame_def]
    refine Finset.sup'_le _ _ fun μ hμ ↦ ?_
    rw [buyersIn_singleton_inr, mem_matchingsOn_iff] at hμ
    rw [hμ.eq_empty_of_left_empty, Finset.sum_empty]
  · exact assignmentGame_nonneg a {Sum.inr j}

theorem assignmentGame_pair (a : M → M' → ℝ) {i : M} {j : M'} (hij : 0 ≤ a i j) :
    assignmentGame a {Sum.inl i, Sum.inr j} = a i j := by
  apply le_antisymm
  · rw [assignmentGame_def]
    refine Finset.sup'_le _ _ fun μ hμ ↦ ?_
    rw [buyersIn_pair_inl_inr, sellersIn_pair_inl_inr, mem_matchingsOn_iff] at hμ
    rcases hμ.eq_empty_or_singleton with rfl | rfl
    · simpa using hij
    · simp
  · have hmem : {(i, j)} ∈ matchingsOn (buyersIn ({Sum.inl i, Sum.inr j} : Finset (M ⊕ M')))
        (sellersIn ({Sum.inl i, Sum.inr j} : Finset (M ⊕ M'))) := by
      rw [buyersIn_pair_inl_inr, sellersIn_pair_inl_inr]
      exact singleton_mem_matchingsOn (Finset.mem_singleton_self i) (Finset.mem_singleton_self j)
    simpa using sum_le_assignmentGame_of_mem_matchingsOn a hmem

theorem assignmentGame_union_inl_inr (a : M → M' → ℝ) (S : Finset M) (T : Finset M') :
    assignmentGame a (S.map Function.Embedding.inl ∪ T.map Function.Embedding.inr) =
      (matchingsOn S T).sup' (matchingsOn_nonempty S T) fun μ ↦ ∑ p ∈ μ, a p.1 p.2 := by
  have hS : buyersIn (S.map Function.Embedding.inl ∪ T.map Function.Embedding.inr) = S := by
    ext i
    simp
  have hT : sellersIn (S.map Function.Embedding.inl ∪ T.map Function.Embedding.inr) = T := by
    ext j
    simp
  rw [assignmentGame_def, hS, hT]

end AssignmentGame

section HungarianBridge

section Indicator

variable {M M' : Type*} [DecidableEq M] [DecidableEq M']

/-- The `{0, 1}` indicator matrix `M → M' → ℝ` associated with a finite matching `μ`. -/
def matchingIndicator (μ : Finset (M × M')) (i : M) (j : M') : ℝ :=
  if (i, j) ∈ μ then 1 else 0

theorem matchingIndicator_def (μ : Finset (M × M')) :
    matchingIndicator μ = fun i j ↦ if (i, j) ∈ μ then 1 else 0 := by
  rfl

@[simp]
theorem matchingIndicator_apply (μ : Finset (M × M')) (i : M) (j : M') :
    matchingIndicator μ i j = if (i, j) ∈ μ then 1 else 0 := by
  rfl

theorem isBipartiteMatching_matchingIndicator [Fintype M] [Fintype M'] {S : Finset M}
    {T : Finset M'} {μ : Finset (M × M')} (hμ : IsMatchingOn S T μ) :
    Optimization.IsBipartiteMatching (matchingIndicator μ) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [matchingIndicator_apply]
    split_ifs <;> simp
  · by_cases hex : ∃ i₀ : M, (i₀, j) ∈ μ
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsum : ∑ i : M, matchingIndicator μ i j = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro i _ hii₀
          have hnot : (i, j) ∉ μ := fun hi ↦
            hii₀ (congrArg Prod.fst (hμ.2.2 (i, j) hi (i₀, j) hi₀ rfl))
          simp [hnot]
        · intro himem
          exact False.elim (himem (Finset.mem_univ i₀))
      rw [hsum]
    · push Not at hex
      have hsum : ∑ i : M, matchingIndicator μ i j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hex i]
      rw [hsum]
      exact zero_le_one
  · by_cases hex : ∃ j₀ : M', (i, j₀) ∈ μ
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsum : ∑ j : M', matchingIndicator μ i j = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hjj₀
          have hnot : (i, j) ∉ μ := fun hj ↦
            hjj₀ (congrArg Prod.snd (hμ.2.1 (i, j) hj (i, j₀) hj₀ rfl))
          simp [hnot]
        · intro hjmem
          exact False.elim (hjmem (Finset.mem_univ j₀))
      rw [hsum]
    · push Not at hex
      have hsum : ∑ j : M', matchingIndicator μ i j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
      rw [hsum]
      exact zero_le_one

theorem sum_matchingIndicator_mul [Fintype M] [Fintype M'] (μ : Finset (M × M'))
    (a : M → M' → ℝ) :
    ∑ i, ∑ j, matchingIndicator μ i j * a i j = ∑ p ∈ μ, a p.1 p.2 := by
  have hsum : ∑ i : M, ∑ j : M', matchingIndicator μ i j * a i j =
      ∑ p : M × M', if p ∈ μ then a p.1 p.2 else 0 := by
    rw [Fintype.sum_prod_type (f := fun p : M × M' ↦ if p ∈ μ then a p.1 p.2 else 0)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [matchingIndicator_apply]
  rw [hsum, Finset.sum_ite_mem, Finset.univ_inter]

end Indicator

section LeftEmb

variable {M M' : Type*} [Fintype M] [DecidableEq M] [DecidableEq M']

/-- Matching `μ ⊆ M × M'` induced by an injection `σ : M ↪ M'`. -/
def matchingOfLeftEmbedding (σ : M ↪ M') : Finset (M × M') :=
  Finset.univ.image fun i ↦ (i, σ i)

theorem matchingOfLeftEmbedding_def (σ : M ↪ M') :
    matchingOfLeftEmbedding σ = Finset.univ.image fun i ↦ (i, σ i) := by
  rfl

theorem sum_matchingOfLeftEmbedding (σ : M ↪ M') (a : M → M' → ℝ) :
    ∑ p ∈ matchingOfLeftEmbedding σ, a p.1 p.2 = ∑ i, a i (σ i) := by
  rw [matchingOfLeftEmbedding_def, Finset.sum_image]
  intro i₁ _ i₂ _ h
  exact congrArg Prod.fst h

end LeftEmb

section RightEmb

variable {M M' : Type*} [Fintype M'] [DecidableEq M] [DecidableEq M']

/-- Matching `μ ⊆ M × M'` induced by an injection `σ : M' ↪ M`. -/
def matchingOfRightEmbedding (σ : M' ↪ M) : Finset (M × M') :=
  Finset.univ.image fun j ↦ (σ j, j)

theorem matchingOfRightEmbedding_def (σ : M' ↪ M) :
    matchingOfRightEmbedding σ = Finset.univ.image fun j ↦ (σ j, j) := by
  rfl

theorem sum_matchingOfRightEmbedding (σ : M' ↪ M) (a : M → M' → ℝ) :
    ∑ p ∈ matchingOfRightEmbedding σ, a p.1 p.2 = ∑ j, a (σ j) j := by
  rw [matchingOfRightEmbedding_def, Finset.sum_image]
  intro j₁ _ j₂ _ h
  exact congrArg Prod.snd h

end RightEmb

section BothEmb

variable {M M' : Type*} [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']

theorem isMatchingOn_matchingOfLeftEmbedding (σ : M ↪ M') :
    IsMatchingOn Finset.univ Finset.univ (matchingOfLeftEmbedding σ) := by
  refine ⟨fun p _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun p hp q hq hpq ↦ ?_,
    fun p hp q hq hpq ↦ ?_⟩
  · simp only [matchingOfLeftEmbedding, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨i₁, rfl⟩
    rcases hq with ⟨i₂, rfl⟩
    have hi : i₁ = i₂ := hpq
    subst hi; rfl
  · simp only [matchingOfLeftEmbedding, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨i₁, rfl⟩
    rcases hq with ⟨i₂, rfl⟩
    have hi : i₁ = i₂ := σ.injective hpq
    subst hi; rfl

theorem matchingOfLeftEmbedding_mem_matchingsOn (σ : M ↪ M') :
    matchingOfLeftEmbedding σ ∈ matchingsOn Finset.univ Finset.univ :=
  mem_matchingsOn_iff.mpr (isMatchingOn_matchingOfLeftEmbedding σ)

theorem isMatchingOn_matchingOfRightEmbedding (σ : M' ↪ M) :
    IsMatchingOn Finset.univ Finset.univ (matchingOfRightEmbedding σ) := by
  refine ⟨fun p _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun p hp q hq hpq ↦ ?_,
    fun p hp q hq hpq ↦ ?_⟩
  · simp only [matchingOfRightEmbedding, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨j₁, rfl⟩
    rcases hq with ⟨j₂, rfl⟩
    have hj : j₁ = j₂ := σ.injective hpq
    subst hj; rfl
  · simp only [matchingOfRightEmbedding, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨j₁, rfl⟩
    rcases hq with ⟨j₂, rfl⟩
    have hj : j₁ = j₂ := hpq
    subst hj; rfl

theorem matchingOfRightEmbedding_mem_matchingsOn (σ : M' ↪ M) :
    matchingOfRightEmbedding σ ∈ matchingsOn Finset.univ Finset.univ :=
  mem_matchingsOn_iff.mpr (isMatchingOn_matchingOfRightEmbedding σ)

end BothEmb

end HungarianBridge

section AssignmentCoreAndNonemptiness

variable {M M' : Type*} [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']

theorem uCore_assignmentGame_eq_inCore (a : M → M' → ℝ) :
    uCore Finset.univ (assignmentGame a) idUtility =
      {z | GameTheory.InCore (assignmentGame a) z} := by
  rw [idUtility_def]
  exact uCore_id_univ_eq_inCore (assignmentGame_isTUGame a)

/-- Core characterization for assignment games (`main.tex:1334-1341`): a payoff vector
`z = (x, y) ∈ ℝ^M × ℝ^{M'}` lies in the core of `w_A` if and only if it is efficient,
`x_i + y_j ≥ a_{i,j}` for all pairs `(i, j) ∈ M × M'`, and `x_i ≥ 0`, `y_j ≥ 0`. -/
theorem mem_uCore_assignmentGame_iff {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    {z : M ⊕ M' → ℝ} :
    z ∈ uCore Finset.univ (assignmentGame a) idUtility ↔
      (∑ i, z (Sum.inl i) + ∑ j, z (Sum.inr j) = assignmentGame a Finset.univ) ∧
        (∀ i j, a i j ≤ z (Sum.inl i) + z (Sum.inr j)) ∧
        (∀ i, 0 ≤ z (Sum.inl i)) ∧ (∀ j, 0 ≤ z (Sum.inr j)) := by
  constructor
  · intro hz
    have hcore : GameTheory.InCore (assignmentGame a) z := by
      have hz' : z ∈ {w | GameTheory.InCore (assignmentGame a) w} := by
        rw [← uCore_assignmentGame_eq_inCore a]
        exact hz
      exact hz'
    rw [GameTheory.inCore_iff] at hcore
    refine ⟨?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa only [Fintype.sum_sum_type] using hcore.1
    · have hle := hcore.2 {Sum.inl i, Sum.inr j}
      rw [assignmentGame_pair a (ha i j), Finset.sum_pair Sum.inl_ne_inr] at hle
      exact hle
    · have hle := hcore.2 {Sum.inl i}
      simpa [assignmentGame_singleton_left] using hle
    · have hle := hcore.2 {Sum.inr j}
      simpa [assignmentGame_singleton_right] using hle
  · rintro ⟨heff, hpair, hx, hy⟩
    rw [mem_uCore_iff]
    refine ⟨?_, fun C _ ↦ ?_⟩
    · rw [mem_preimputations_iff, coalitionSum_apply, Fintype.sum_sum_type]
      exact heff
    · rw [uExcess_apply, idUtility_apply, excess_apply, sub_nonpos]
      obtain ⟨μ, hμ_mem, hμ_eq⟩ := exists_optimal_matchingOn a C
      have hμ := mem_matchingsOn_iff.mp hμ_mem
      calc
        assignmentGame a C = ∑ p ∈ μ, a p.1 p.2 := hμ_eq.symm
        _ ≤ ∑ p ∈ μ, (z (Sum.inl p.1) + z (Sum.inr p.2)) :=
          Finset.sum_le_sum fun p _ ↦ hpair p.1 p.2
        _ = (∑ p ∈ μ, z (Sum.inl p.1)) + ∑ p ∈ μ, z (Sum.inr p.2) := Finset.sum_add_distrib
        _ ≤ (∑ i ∈ buyersIn C, z (Sum.inl i)) + ∑ j ∈ sellersIn C, z (Sum.inr j) :=
          add_le_add (sum_fst_le_sum_set hμ hx) (sum_snd_le_sum_set hμ hy)
        _ = coalitionSum z C := (coalitionSum_eq_buyersIn_add_sellersIn z C).symm

theorem inCore_assignmentGame_iff {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j) {z : M ⊕ M' → ℝ} :
    GameTheory.InCore (assignmentGame a) z ↔
      (∑ i, z (Sum.inl i) + ∑ j, z (Sum.inr j) = assignmentGame a Finset.univ) ∧
        (∀ i j, a i j ≤ z (Sum.inl i) + z (Sum.inr j)) ∧
        (∀ i, 0 ≤ z (Sum.inl i)) ∧ (∀ j, 0 ≤ z (Sum.inr j)) := by
  have hmem : z ∈ uCore Finset.univ (assignmentGame a) idUtility ↔
      GameTheory.InCore (assignmentGame a) z := by
    rw [uCore_assignmentGame_eq_inCore a]
    rfl
  rw [← hmem]
  exact mem_uCore_assignmentGame_iff ha

private lemma assignmentGame_univ_le_of_dual {a : M → M' → ℝ} {u : M → ℝ} {v : M' → ℝ}
    (huv : Optimization.IsDualAssignmentFeasible a u v) (hu : ∀ i, 0 ≤ u i) :
    assignmentGame a Finset.univ ≤ ∑ i, u i + ∑ j, v j := by
  rw [assignmentGame_def]
  refine Finset.sup'_le _ _ fun μ hμ ↦ ?_
  rw [mem_matchingsOn_iff] at hμ
  rw [← sum_matchingIndicator_mul μ a]
  exact Optimization.bipartite_matching_weak_duality huv hu
    (isBipartiteMatching_matchingIndicator hμ)

/-- Strong duality for the grand coalition of an assignment game with nonnegative profits:
there exist nonnegative buyer and seller potentials `(u, v)` covering all edge weights and
attaining `∑ i, u i + ∑ j, v j = w_A(M ⊕ M')`. -/
theorem exists_assignmentGame_dual_potentials {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j) :
    ∃ (u : M → ℝ) (v : M' → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ (∀ i j, a i j ≤ u i + v j) ∧
        ∑ i, u i + ∑ j, v j = assignmentGame a Finset.univ := by
  rcases le_total (Fintype.card M) (Fintype.card M') with hle | hle
  · obtain ⟨σ, u, v, huv, hu, heq⟩ :=
      Optimization.exists_optimal_bipartite_assignment_of_nonneg ha hle
    have hle_univ : assignmentGame a Finset.univ ≤ ∑ i, u i + ∑ j, v j :=
      assignmentGame_univ_le_of_dual huv hu
    have hge_univ : ∑ i, u i + ∑ j, v j ≤ assignmentGame a Finset.univ := by
      have hmem : matchingOfLeftEmbedding σ ∈
          matchingsOn (buyersIn (Finset.univ : Finset (M ⊕ M')))
            (sellersIn (Finset.univ : Finset (M ⊕ M'))) := by
        rw [buyersIn_univ, sellersIn_univ]
        exact matchingOfLeftEmbedding_mem_matchingsOn σ
      calc
        ∑ i, u i + ∑ j, v j = ∑ i, a i (σ i) := heq.symm
        _ = ∑ p ∈ matchingOfLeftEmbedding σ, a p.1 p.2 :=
          (sum_matchingOfLeftEmbedding σ a).symm
        _ ≤ assignmentGame a Finset.univ := sum_le_assignmentGame_of_mem_matchingsOn a hmem
    exact ⟨u, v, hu, huv.1, huv.2, le_antisymm hge_univ hle_univ⟩
  · obtain ⟨σ, v, u, hvu, hv, heq⟩ :=
      Optimization.exists_optimal_bipartite_assignment_of_nonneg (fun j i ↦ ha i j) hle
    have huv : Optimization.IsDualAssignmentFeasible a u v :=
      ⟨hv, fun i j ↦ by linarith [hvu.2 j i]⟩
    have hle_univ : assignmentGame a Finset.univ ≤ ∑ i, u i + ∑ j, v j :=
      assignmentGame_univ_le_of_dual huv hvu.1
    have hge_univ : ∑ i, u i + ∑ j, v j ≤ assignmentGame a Finset.univ := by
      have hmem : matchingOfRightEmbedding σ ∈
          matchingsOn (buyersIn (Finset.univ : Finset (M ⊕ M')))
            (sellersIn (Finset.univ : Finset (M ⊕ M'))) := by
        rw [buyersIn_univ, sellersIn_univ]
        exact matchingOfRightEmbedding_mem_matchingsOn σ
      calc
        ∑ i, u i + ∑ j, v j = ∑ j, v j + ∑ i, u i := add_comm _ _
        _ = ∑ j, a (σ j) j := heq.symm
        _ = ∑ p ∈ matchingOfRightEmbedding σ, a p.1 p.2 :=
          (sum_matchingOfRightEmbedding σ a).symm
        _ ≤ assignmentGame a Finset.univ := sum_le_assignmentGame_of_mem_matchingsOn a hmem
    exact ⟨u, v, hvu.1, hv, huv.2, le_antisymm hge_univ hle_univ⟩

/-- **Shapley–Shubik (1972) Core Nonemptiness**: every assignment game with nonnegative profits
has a nonempty core (for arbitrary finite buyer and seller sets `M, M'`). -/
theorem uCore_assignmentGame_nonempty {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j) :
    (uCore Finset.univ (assignmentGame a) idUtility).Nonempty := by
  obtain ⟨u, v, hu, hv, huv, heq⟩ := exists_assignmentGame_dual_potentials ha
  refine ⟨Sum.elim u v, (mem_uCore_assignmentGame_iff ha).mpr ?_⟩
  simpa using ⟨heq, huv, hu, hv⟩

theorem inCore_assignmentGame_nonempty {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j) :
    ∃ z : M ⊕ M' → ℝ, GameTheory.InCore (assignmentGame a) z := by
  obtain ⟨z, hz⟩ := uCore_assignmentGame_nonempty ha
  have hz' : z ∈ {w | GameTheory.InCore (assignmentGame a) w} := by
    rw [← uCore_assignmentGame_eq_inCore a]
    exact hz
  exact ⟨z, hz'⟩

theorem uCore_assignmentProfits_nonempty (h : M → M' → ℝ) (c : M' → ℝ) :
    (uCore Finset.univ (assignmentGame (assignmentProfits h c)) idUtility).Nonempty :=
  uCore_assignmentGame_nonempty (assignmentProfits_nonneg h c)

/-- Every assignment game with nonnegative profits is `idUtility`-balanced. -/
theorem isUBalanced_assignmentGame {a : M → M' → ℝ} (ha : ∀ i j, 0 ≤ a i j) :
    IsUBalanced Finset.univ (assignmentGame a) idUtility := by
  obtain ⟨z, hz⟩ := uCore_assignmentGame_nonempty ha
  rw [mem_uCore_iff] at hz
  obtain ⟨hzN, hzS⟩ := hz
  rw [mem_preimputations_iff] at hzN
  rw [isUBalanced_def]
  refine Or.inr ⟨?_, fun ℬ lam hℬ hlam ↦ ?_⟩
  · rw [utilityRange_def]
    simp only [Set.mem_iInter, Set.mem_range, idUtility_apply]
    intro S _
    exact ⟨0, rfl⟩
  · rw [isBalancingWeights_iff] at hlam
    obtain ⟨hlam_pos, hlam_sum⟩ := hlam
    have hlin : ∑ S ∈ ℬ, lam S * coalitionSum z S = assignmentGame a Finset.univ := by
      calc
        ∑ S ∈ ℬ, lam S * coalitionSum z S
          = ∑ S ∈ ℬ, lam S * ∑ p : M ⊕ M', charVec S p * z p := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [coalitionSum_eq_dotProduct_charVec]
        _ = ∑ S ∈ ℬ, ∑ p : M ⊕ M', (lam S * charVec S p) * z p := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ p : M ⊕ M', (∑ S ∈ ℬ, lam S * charVec S p) * z p := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_mul]
        _ = ∑ p : M ⊕ M', charVec Finset.univ p * z p := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have hp := congrFun hlam_sum p
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp
            rw [hp]
        _ = coalitionSum z Finset.univ := (coalitionSum_eq_dotProduct_charVec z Finset.univ).symm
        _ = assignmentGame a Finset.univ := hzN
    have hsplit :
        (if Finset.univ ∈ ℬ then lam Finset.univ * assignmentGame a Finset.univ else 0) +
            ∑ S ∈ ℬ.erase Finset.univ, lam S * coalitionSum z S =
          ∑ S ∈ ℬ, lam S * coalitionSum z S := by
      rw [← hzN]
      by_cases huniv : Finset.univ ∈ ℬ
      · simp only [huniv, ↓reduceIte]
        exact Finset.add_sum_erase ℬ (fun S ↦ lam S * coalitionSum z S) huniv
      · simp only [huniv, ↓reduceIte, zero_add, Finset.erase_eq_of_notMem huniv]
    have hinv0 : ∀ S : Finset (M ⊕ M'), uInv idUtility S 0 = 0 := fun S ↦ by
      rw [uInv_def, idUtility_def]
      exact Function.leftInverse_invFun Function.injective_id 0
    have herase_le :
        ∑ S ∈ ℬ.erase Finset.univ, lam S * (assignmentGame a S - uInv idUtility S 0) ≤
          ∑ S ∈ ℬ.erase Finset.univ, lam S * coalitionSum z S := by
      refine Finset.sum_le_sum fun S hS ↦ ?_
      rw [hinv0 S, sub_zero]
      have hSmem : S ∈ ℬ := Finset.mem_of_mem_erase hS
      have hSne : S ≠ Finset.univ := Finset.ne_of_mem_erase hS
      have hSnt : S ∈ nontrivialCoalitions (Finset.univ : Finset (Finset (M ⊕ M'))) := by
        rcases Finset.mem_insert.mp (hℬ hSmem) with rfl | hnt
        · exact False.elim (hSne rfl)
        · exact hnt
      have hval : assignmentGame a S ≤ coalitionSum z S := by
        have hle := hzS S hSnt
        simpa [uExcess_apply, idUtility_apply, excess_apply] using hle
      exact mul_le_mul_of_nonneg_left hval (hlam_pos S hSmem).le
    linarith

end AssignmentCoreAndNonemptiness

end Papers.arxiv_2407_15372
