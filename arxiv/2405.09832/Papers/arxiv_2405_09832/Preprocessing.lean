module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jan Pablo Burgard, Maria Eduarda Pinheiro, and Martin
Schmidt, "Mixed-Integer Linear Optimization for Cardinality-Constrained Random
Forests", arXiv:2405.09832 (2024-05-16), https://arxiv.org/abs/2405.09832.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2405_09832/README.md. -/

public import Papers.arxiv_2405_09832.Formulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preprocessing Reductions for Cardinality-Constrained Random Forests

Formalization of the preprocessing reductions for the cardinality-constrained random forest
(`C^2RF`) MILP:

1. **Identical unlabeled point classifications**: merging binary variables `z_i` for unlabeled
   points `i` sharing the same tree classification column `treeCol R i = treeCol R k` into a single
   representative variable `z_k` weighted by the equivalence class size `|K|`.
2. **Identical decision trees**: merging continuous tree weights `α_j` for trees `j` sharing the
   same classification row `R j = R g` into a single representative weight `α_g` weighted by the
   equivalence class size `|G|`.
3. **Variable fixing**: lower and upper worst-case tree-weight bounds `varFixLowerScore` and
   `varFixUpperScore` fixing `z_i = 1` on `fixedPosSet` and `z_i = 0` on `fixedNegSet`, together
   with the disjoint cardinality-sum partition identity on the remaining free variables.

## Main declarations

- **Identical unlabeled point classifications**: `samePointClass`, `ReducedPointIdx`,
  `card_reducedPointIdx`, `pointClassCardSum`, `IsFeasibleC2RFEqualClass`,
  `IsOptimalC2RFEqualClass`, `IsFeasibleC2RF.eq_of_treeCol_eq`,
  `IsFeasibleC2RF.exists_isFeasibleC2RFEqualClass`,
  `IsFeasibleC2RFEqualClass.exists_isFeasibleC2RF`,
  `exists_isFeasibleC2RF_iff_exists_isFeasibleC2RFEqualClass`,
  `IsOptimalC2RF.exists_isOptimalC2RFEqualClass`,
  `IsOptimalC2RFEqualClass.exists_isOptimalC2RF`,
  `exists_isOptimalC2RF_iff_exists_isOptimalC2RFEqualClass`.
- **Identical decision trees**: `sameTreeClass`, `ReducedTreeIdx`, `card_reducedTreeIdx`,
  `reducedTreeVote`, `IsFeasibleC2RFEqualTrees`, `IsOptimalC2RFEqualTrees`,
  `IsFeasibleC2RF.exists_isFeasibleC2RFEqualTrees`,
  `IsFeasibleC2RFEqualTrees.exists_isFeasibleC2RF`,
  `exists_isFeasibleC2RF_iff_exists_isFeasibleC2RFEqualTrees`,
  `IsOptimalC2RF.exists_isOptimalC2RFEqualTrees`,
  `IsOptimalC2RFEqualTrees.exists_isOptimalC2RF`,
  `exists_isOptimalC2RF_iff_exists_isOptimalC2RFEqualTrees`.
- **Variable fixing**: `negTreeSet`, `posTreeSet`, `varFixLowerScore`, `varFixUpperScore`,
  `fixedPosSet`, `fixedNegSet`, `IsSignMatrix.varFixLowerScore_le_dotProduct`,
  `IsSignMatrix.dotProduct_le_varFixUpperScore`,
  `IsFeasibleC2RF.eq_one_of_one_le_varFixLowerScore`,
  `IsFeasibleC2RF.eq_zero_of_varFixUpperScore_le_neg_one`, `disjoint_fixedPosSet_fixedNegSet`,
  `card_fixedPosSet_add_card_fixedNegSet_le`, `IsFeasibleC2RF.sum_z_eq_card_fixedPosSet_add_free`,
  `IsFeasibleC2RF.free_sum_bounds`, `IsFeasibleC2RF.eq_zero_of_mem_free_of_card_fixedPosSet_ge`,
  `exists_preprocessing_witness`.

## Source correspondence

Corresponds to `preprocessing.tex`:
`\label{sec:preprocessing}`, and `\label{eq:candb}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_09832

open Optimization

private lemma sum_subtype_or_eq_sum_sdiff {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (k : α) (hk : k ∈ S) (f : {x : α // x = k ∨ x ∉ S} → ℝ) :
    (∑ x : {x : α // x = k ∨ x ∉ S}, if x.1 = k then 0 else f x) =
      ∑ y ∈ Finset.univ \ S, if hy : y ∉ S then f ⟨y, Or.inr hy⟩ else 0 := by
  classical
  let T : Finset α := Finset.univ.filter fun y : α ↦ y = k ∨ y ∉ S
  have hT : ∀ y : α, y ∈ T ↔ y = k ∨ y ∉ S := fun y ↦ by simp [T]
  let g : α → ℝ := fun y ↦
    if hy : y = k ∨ y ∉ S then (if y = k then 0 else f ⟨y, hy⟩) else 0
  have hSub : ∑ x : {x : α // x = k ∨ x ∉ S}, (if x.1 = k then (0 : ℝ) else f x) =
      ∑ y ∈ T, g y := by
    rw [← Finset.sum_coe_sort T g, ← Equiv.sum_comp (Equiv.subtypeEquivRight hT)
      (fun x : {x : α // x = k ∨ x ∉ S} ↦ if x.1 = k then (0 : ℝ) else f x)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hyMem : ↑y = k ∨ ↑y ∉ S := (hT y.1).mp y.2
    dsimp only [g, Equiv.subtypeEquivRight_apply]
    split_ifs <;> simp [*]
  have hTEq : T = insert k (Finset.univ \ S) := by ext y; simp [T]
  have hkNotMem : k ∉ Finset.univ \ S := by simp [hk]
  rw [hSub, hTEq, Finset.sum_insert hkNotMem]
  have hHead : g k = 0 := by
    dsimp only [g]
    split_ifs with h1 h2
    · rfl
    · exact absurd rfl h2
    · exact absurd (Or.inl rfl) h1
  rw [hHead, zero_add]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hyNotS : y ∉ S := (Finset.mem_sdiff.mp hy).2
  have hyNeK : y ≠ k := fun hEq ↦ hyNotS (hEq ▸ hk)
  dsimp only [g]
  split_ifs with h1
  · rfl
  · exact absurd (Or.inr hyNotS) h1

private lemma card_subtype_or_eq {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (k : α) (hk : k ∈ S) :
    Fintype.card {x : α // x = k ∨ x ∉ S} = Fintype.card α + 1 - S.card := by
  classical
  rw [Fintype.card_subtype]
  have hEq : (Finset.univ.filter fun y : α ↦ y = k ∨ y ∉ S) = insert k (Finset.univ \ S) := by
    ext y; simp
  have hkNotMem : k ∉ Finset.univ \ S := by simp [hk]
  rw [hEq, Finset.card_insert_of_notMem hkNotMem, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ]
  have hLe : S.card ≤ Fintype.card α := Finset.card_le_univ S
  omega

/-! ### Identical unlabeled point classifications -/

section IdenticalUnlabeledPoints

/-- Equivalence class of unlabeled point indices `i : Fin m` whose classification column
`treeCol R i` coincides with `treeCol R k`. -/
@[expose] noncomputable def samePointClass {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (k : Fin m) :
    Finset (Fin m) :=
  @Finset.filter (Fin m) (fun i ↦ treeCol R i = treeCol R k) (Classical.decPred _) Finset.univ

@[simp, grind =] lemma mem_samePointClass_iff {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ}
    {k i : Fin m} : i ∈ samePointClass R k ↔ treeCol R i = treeCol R k := by simp [samePointClass]
/-- Every point index belongs to its own classification equivalence class. -/
theorem self_mem_samePointClass {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (k : Fin m) :
    k ∈ samePointClass R k := mem_samePointClass_iff.mpr rfl
/-- Every point classification equivalence class has cardinality at least `1`. -/
theorem one_le_card_samePointClass {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (k : Fin m) :
    1 ≤ (samePointClass R k).card := Finset.card_pos.mpr ⟨k, self_mem_samePointClass R k⟩

/-- Reduced point index subtype `{i : Fin m // i = k ∨ i ∉ samePointClass R k}` retaining a
single representative `k` for `samePointClass R k` together with all points outside the class. -/
abbrev ReducedPointIdx {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (k : Fin m) : Type :=
  {i : Fin m // i = k ∨ i ∉ samePointClass R k}

/-- The reduced point index type has cardinality `m + 1 - (samePointClass R k).card`. -/
theorem card_reducedPointIdx {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (k : Fin m) :
    Fintype.card (ReducedPointIdx R k) = m + 1 - (samePointClass R k).card := by
  simpa only [ReducedPointIdx, Fintype.card_fin] using
    card_subtype_or_eq (samePointClass R k) k (self_mem_samePointClass R k)

/-- Weighted positive-class count `(∑ i, if i.1 = k then 0 else zbar i) + |K| * zbar k` for a
reduced binary vector `zbar : ReducedPointIdx R k → ℝ`. -/
@[expose] noncomputable def pointClassCardSum {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ)
    (k : Fin m) (zbar : ReducedPointIdx R k → ℝ) : ℝ :=
  (∑ i : ReducedPointIdx R k, if i.1 = k then 0 else zbar i) +
    ((samePointClass R k).card : ℝ) * zbar ⟨k, Or.inl rfl⟩

@[simp, grind =]
lemma pointClassCardSum_apply {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (k : Fin m)
    (zbar : ReducedPointIdx R k → ℝ) :
    pointClassCardSum R k zbar =
      (∑ i : ReducedPointIdx R k, if i.1 = k then 0 else zbar i) +
        ((samePointClass R k).card : ℝ) * zbar ⟨k, Or.inl rfl⟩ := rfl

/-- Feasibility predicate for the point-merged MILP obtained by collapsing `samePointClass R k`
into a single representative binary variable `zbar ⟨k, Or.inl rfl⟩`. -/
@[expose] def IsFeasibleC2RFEqualClass {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ)
    (ℓ u M : ℝ) (k : Fin m) (α : Fin t → ℝ) (η : ℝ) (zbar : ReducedPointIdx R k → ℝ) : Prop :=
  (∀ i : ReducedPointIdx R k, dotProduct α (treeCol R i.1) ≤ -1 + zbar i * M) ∧
    (∀ i : ReducedPointIdx R k, 1 - (1 - zbar i) * M ≤ dotProduct α (treeCol R i.1)) ∧
    ((lam : ℝ) - η ≤ pointClassCardSum R k zbar ∧ pointClassCardSum R k zbar ≤ (lam : ℝ) + η) ∧
    (∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) ∧
    (0 ≤ η ∧ η ≤ etaUpperBound m lam) ∧
    IsBinaryVec zbar

@[simp, grind =]
lemma isFeasibleC2RFEqualClass_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ)
    (ℓ u M : ℝ) (k : Fin m) (α : Fin t → ℝ) (η : ℝ) (zbar : ReducedPointIdx R k → ℝ) :
    IsFeasibleC2RFEqualClass R lam ℓ u M k α η zbar ↔
      (∀ i : ReducedPointIdx R k, dotProduct α (treeCol R i.1) ≤ -1 + zbar i * M) ∧
        (∀ i : ReducedPointIdx R k, 1 - (1 - zbar i) * M ≤ dotProduct α (treeCol R i.1)) ∧
        ((lam : ℝ) - η ≤ pointClassCardSum R k zbar ∧ pointClassCardSum R k zbar ≤ (lam : ℝ) + η) ∧
        (∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) ∧ (0 ≤ η ∧ η ≤ etaUpperBound m lam) ∧
        IsBinaryVec zbar := Iff.rfl

/-- Optimality predicate for the point-merged MILP over `ReducedPointIdx R k`. -/
@[expose] def IsOptimalC2RFEqualClass {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ)
    (ℓ u M : ℝ) (k : Fin m) (α : Fin t → ℝ) (η : ℝ) (zbar : ReducedPointIdx R k → ℝ) : Prop :=
  IsFeasibleC2RFEqualClass R lam ℓ u M k α η zbar ∧
    ∀ α' η' zbar', IsFeasibleC2RFEqualClass R lam ℓ u M k α' η' zbar' → η ≤ η'

@[simp, grind =]
lemma isOptimalC2RFEqualClass_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ)
    (ℓ u M : ℝ) (k : Fin m) (α : Fin t → ℝ) (η : ℝ) (zbar : ReducedPointIdx R k → ℝ) :
    IsOptimalC2RFEqualClass R lam ℓ u M k α η zbar ↔
      IsFeasibleC2RFEqualClass R lam ℓ u M k α η zbar ∧
        ∀ α' η' zbar', IsFeasibleC2RFEqualClass R lam ℓ u M k α' η' zbar' → η ≤ η' := Iff.rfl

section PointTheorems
variable {t m lam : ℕ} {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ}
  {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}

/-- If two unlabeled points `i` and `k` receive identical classifications across all trees
(`treeCol R i = treeCol R k`), then every feasible solution `(α, η, z)` assigns `z i = z k`. -/
theorem IsFeasibleC2RF.eq_of_treeCol_eq (h : IsFeasibleC2RF R lam ℓ u M α η z) {i k : Fin m}
    (hCol : treeCol R i = treeCol R k) : z i = z k := by
  have hOneIff : z i = 1 ↔ z k = 1 := by
    rw [h.eq_one_iff_one_le i, h.eq_one_iff_one_le k, hCol]
  rcases h.isBinaryVec i with hzi0 | hzi1 <;> rcases h.isBinaryVec k with hzk0 | hzk1
  · rw [hzi0, hzk0]
  · exfalso; have := hOneIff.mpr hzk1; linarith
  · exfalso; have := hOneIff.mp hzi1; linarith
  · rw [hzi1, hzk1]

/-- Restricting a feasible binary assignment `z` of the full MILP to `ReducedPointIdx R k`
produces a feasible binary assignment `zbar` for the point-merged MILP. -/
theorem IsFeasibleC2RF.exists_isFeasibleC2RFEqualClass (h : IsFeasibleC2RF R lam ℓ u M α η z)
    (k : Fin m) :
    ∃ zbar : ReducedPointIdx R k → ℝ, IsFeasibleC2RFEqualClass R lam ℓ u M k α η zbar := by
  let zbar : ReducedPointIdx R k → ℝ := fun i ↦ z i.1
  refine ⟨zbar, fun i ↦ h.upper_margin i.1, fun i ↦ h.lower_margin i.1, ?_,
    h.weight_bounds, h.eta_bounds, fun i ↦ h.isBinaryVec i.1⟩
  have hClassSum : ∑ i ∈ samePointClass R k, z i =
      ((samePointClass R k).card : ℝ) * zbar ⟨k, Or.inl rfl⟩ :=
    (Finset.sum_congr rfl fun i hi ↦ h.eq_of_treeCol_eq (mem_samePointClass_iff.mp hi)).trans
      (by simp [zbar, mul_comm])
  have hSdiffSum : (∑ i : ReducedPointIdx R k, if i.1 = k then 0 else zbar i) =
      ∑ i ∈ Finset.univ \ samePointClass R k, z i := by
    rw [sum_subtype_or_eq_sum_sdiff (samePointClass R k) k (self_mem_samePointClass R k)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiNot : i ∉ samePointClass R k := (Finset.mem_sdiff.mp hi).2
    simp [hiNot, zbar]
  have hTotal : pointClassCardSum R k zbar = ∑ i : Fin m, z i := by
    rw [pointClassCardSum_apply, hSdiffSum, ← hClassSum, Finset.sum_sdiff (Finset.subset_univ _)]
  rw [hTotal]; exact h.card_bounds

/-- Extending a feasible binary assignment `zbar` of the point-merged MILP constantly across
`samePointClass R k` yields a feasible solution `(α, η, z)` of the full MILP. -/
theorem IsFeasibleC2RFEqualClass.exists_isFeasibleC2RF {k : Fin m}
    {zbar : ReducedPointIdx R k → ℝ}
    (h : IsFeasibleC2RFEqualClass R lam ℓ u M k α η zbar) :
    ∃ z : Fin m → ℝ, IsFeasibleC2RF R lam ℓ u M α η z := by
  classical
  rcases h with ⟨hUp, hLo, hCard, hAlpha, hEta, hBin⟩
  let z : Fin m → ℝ := fun i ↦
    if hi : i ∈ samePointClass R k then zbar ⟨k, Or.inl rfl⟩ else zbar ⟨i, Or.inr hi⟩
  refine ⟨z, fun i ↦ ?_, fun i ↦ ?_, ?_, hAlpha, hEta, fun i ↦ ?_⟩
  · dsimp only [z]; split_ifs with hi
    · simpa [mem_samePointClass_iff.mp hi] using hUp ⟨k, Or.inl rfl⟩
    · exact hUp ⟨i, Or.inr hi⟩
  · dsimp only [z]; split_ifs with hi
    · simpa [mem_samePointClass_iff.mp hi] using hLo ⟨k, Or.inl rfl⟩
    · exact hLo ⟨i, Or.inr hi⟩
  · have hClassSum : ∑ i ∈ samePointClass R k, z i =
        ((samePointClass R k).card : ℝ) * zbar ⟨k, Or.inl rfl⟩ := by
      rw [Finset.sum_congr rfl fun i hi ↦ ?_, Finset.sum_const, nsmul_eq_mul]
      dsimp only [z]; split_ifs; rfl
    have hSdiffSum : ∑ i ∈ Finset.univ \ samePointClass R k, z i =
        ∑ i : ReducedPointIdx R k, if i.1 = k then 0 else zbar i := by
      rw [sum_subtype_or_eq_sum_sdiff (samePointClass R k) k (self_mem_samePointClass R k)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiNot : i ∉ samePointClass R k := (Finset.mem_sdiff.mp hi).2
      dsimp only [z]; split_ifs; rfl
    have hTotal : ∑ i : Fin m, z i = pointClassCardSum R k zbar := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (samePointClass R k)),
        hSdiffSum, hClassSum, pointClassCardSum_apply]
    rw [hTotal]; exact hCard
  · dsimp only [z]; split_ifs with hi
    · exact hBin ⟨k, Or.inl rfl⟩
    · exact hBin ⟨i, Or.inr hi⟩

/-- An optimal solution `(α, η, z)` of the full MILP induces an optimal solution `(α, η, zbar)`
of the point-merged MILP. -/
theorem IsOptimalC2RF.exists_isOptimalC2RFEqualClass (hOpt : IsOptimalC2RF R lam ℓ u M α η z)
    (k : Fin m) :
    ∃ zbar : ReducedPointIdx R k → ℝ, IsOptimalC2RFEqualClass R lam ℓ u M k α η zbar := by
  rcases hOpt.1.exists_isFeasibleC2RFEqualClass k with ⟨zbar, hFeasBar⟩
  refine ⟨zbar, hFeasBar, fun α' η' zbar' hFeas' ↦ ?_⟩
  rcases hFeas'.exists_isFeasibleC2RF with ⟨z', hFeas''⟩
  exact hOpt.2 α' η' z' hFeas''

/-- An optimal solution `(α, η, zbar)` of the point-merged MILP extends to an optimal solution
`(α, η, z)` of the full MILP. -/
theorem IsOptimalC2RFEqualClass.exists_isOptimalC2RF {k : Fin m}
    {zbar : ReducedPointIdx R k → ℝ}
    (hOpt : IsOptimalC2RFEqualClass R lam ℓ u M k α η zbar) :
    ∃ z : Fin m → ℝ, IsOptimalC2RF R lam ℓ u M α η z := by
  rcases hOpt.1.exists_isFeasibleC2RF with ⟨z, hFeas⟩
  refine ⟨z, hFeas, fun α' η' z' hFeas' ↦ ?_⟩
  rcases hFeas'.exists_isFeasibleC2RFEqualClass k with ⟨zbar', hFeas''⟩
  exact hOpt.2 α' η' zbar' hFeas''

end PointTheorems

/-- Feasibility equivalence for identical unlabeled points: for fixed `(α, η)`, a feasible binary
assignment `z` exists in the full MILP if and only if a feasible reduced assignment `zbar` exists
in the point-merged MILP. -/
theorem exists_isFeasibleC2RF_iff_exists_isFeasibleC2RFEqualClass {t m lam : ℕ}
    (R : Matrix (Fin t) (Fin m) ℝ) (ℓ u M : ℝ) (k : Fin m) (α : Fin t → ℝ) (η : ℝ) :
    (∃ z : Fin m → ℝ, IsFeasibleC2RF R lam ℓ u M α η z) ↔
      (∃ zbar : ReducedPointIdx R k → ℝ, IsFeasibleC2RFEqualClass R lam ℓ u M k α η zbar) :=
  ⟨fun ⟨_, h⟩ ↦ h.exists_isFeasibleC2RFEqualClass k, fun ⟨_, h⟩ ↦ h.exists_isFeasibleC2RF⟩

/-- Optimality equivalence for identical unlabeled points: for fixed `(α, η)`, an optimal binary
assignment `z` exists in the full MILP if and only if an optimal reduced assignment `zbar` exists
in the point-merged MILP. -/
theorem exists_isOptimalC2RF_iff_exists_isOptimalC2RFEqualClass {t m lam : ℕ}
    (R : Matrix (Fin t) (Fin m) ℝ) (ℓ u M : ℝ) (k : Fin m) (α : Fin t → ℝ) (η : ℝ) :
    (∃ z : Fin m → ℝ, IsOptimalC2RF R lam ℓ u M α η z) ↔
      (∃ zbar : ReducedPointIdx R k → ℝ, IsOptimalC2RFEqualClass R lam ℓ u M k α η zbar) :=
  ⟨fun ⟨_, h⟩ ↦ h.exists_isOptimalC2RFEqualClass k, fun ⟨_, h⟩ ↦ h.exists_isOptimalC2RF⟩

end IdenticalUnlabeledPoints

/-! ### Identical decision trees -/

section IdenticalDecisionTrees

/-- Equivalence class of decision tree indices `j : Fin t` whose classification row `R j`
coincides with `R g`. -/
@[expose] noncomputable def sameTreeClass {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (g : Fin t) :
    Finset (Fin t) :=
  @Finset.filter (Fin t) (fun j ↦ R j = R g) (Classical.decPred _) Finset.univ

@[simp, grind =] lemma mem_sameTreeClass_iff {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ}
    {g j : Fin t} : j ∈ sameTreeClass R g ↔ R j = R g := by simp [sameTreeClass]
/-- Every decision tree index belongs to its own classification equivalence class. -/
theorem self_mem_sameTreeClass {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (g : Fin t) :
    g ∈ sameTreeClass R g := mem_sameTreeClass_iff.mpr rfl
/-- Every decision tree classification equivalence class has cardinality at least `1`. -/
theorem one_le_card_sameTreeClass {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (g : Fin t) :
    1 ≤ (sameTreeClass R g).card := Finset.card_pos.mpr ⟨g, self_mem_sameTreeClass R g⟩

/-- Reduced tree index subtype `{j : Fin t // j = g ∨ j ∉ sameTreeClass R g}` retaining a single
representative `g` for `sameTreeClass R g` together with all trees outside the class. -/
abbrev ReducedTreeIdx {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (g : Fin t) : Type :=
  {j : Fin t // j = g ∨ j ∉ sameTreeClass R g}

/-- The reduced tree index type has cardinality `t + 1 - (sameTreeClass R g).card`. -/
theorem card_reducedTreeIdx {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (g : Fin t) :
    Fintype.card (ReducedTreeIdx R g) = t + 1 - (sameTreeClass R g).card := by
  simpa only [ReducedTreeIdx, Fintype.card_fin] using
    card_subtype_or_eq (sameTreeClass R g) g (self_mem_sameTreeClass R g)

/-- Tree-merged weighted vote `(∑ j, if j.1 = g then 0 else alphabar j * R j.1 i) +
|G| * alphabar g * R g i` on unlabeled point `i`. -/
@[expose] noncomputable def reducedTreeVote {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ)
    (g : Fin t) (alphabar : ReducedTreeIdx R g → ℝ) (i : Fin m) : ℝ :=
  (∑ j : ReducedTreeIdx R g, if j.1 = g then 0 else alphabar j * R j.1 i) +
    ((sameTreeClass R g).card : ℝ) * alphabar ⟨g, Or.inl rfl⟩ * R g i

@[simp, grind =]
lemma reducedTreeVote_apply {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (g : Fin t)
    (alphabar : ReducedTreeIdx R g → ℝ) (i : Fin m) :
    reducedTreeVote R g alphabar i =
      (∑ j : ReducedTreeIdx R g, if j.1 = g then 0 else alphabar j * R j.1 i) +
        ((sameTreeClass R g).card : ℝ) * alphabar ⟨g, Or.inl rfl⟩ * R g i := rfl

/-- Feasibility predicate for the tree-merged MILP obtained by collapsing `sameTreeClass R g`
into a single representative continuous weight `alphabar ⟨g, Or.inl rfl⟩`. -/
@[expose] def IsFeasibleC2RFEqualTrees {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ)
    (ℓ u M : ℝ) (g : Fin t) (alphabar : ReducedTreeIdx R g → ℝ) (η : ℝ) (z : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, reducedTreeVote R g alphabar i ≤ -1 + z i * M) ∧
    (∀ i : Fin m, 1 - (1 - z i) * M ≤ reducedTreeVote R g alphabar i) ∧
    ((lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η) ∧
    (∀ j : ReducedTreeIdx R g, ℓ ≤ alphabar j ∧ alphabar j ≤ u) ∧
    (0 ≤ η ∧ η ≤ etaUpperBound m lam) ∧
    IsBinaryVec z

@[simp, grind =] lemma isFeasibleC2RFEqualTrees_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ)
    (lam : ℕ) (ℓ u M : ℝ) (g : Fin t) (alphabar : ReducedTreeIdx R g → ℝ) (η : ℝ)
    (z : Fin m → ℝ) :
    IsFeasibleC2RFEqualTrees R lam ℓ u M g alphabar η z ↔
      (∀ i : Fin m, reducedTreeVote R g alphabar i ≤ -1 + z i * M) ∧
        (∀ i : Fin m, 1 - (1 - z i) * M ≤ reducedTreeVote R g alphabar i) ∧
        ((lam : ℝ) - η ≤ ∑ i : Fin m, z i ∧ ∑ i : Fin m, z i ≤ (lam : ℝ) + η) ∧
        (∀ j : ReducedTreeIdx R g, ℓ ≤ alphabar j ∧ alphabar j ≤ u) ∧
        (0 ≤ η ∧ η ≤ etaUpperBound m lam) ∧ IsBinaryVec z := Iff.rfl

/-- Optimality predicate for the tree-merged MILP over `ReducedTreeIdx R g`. -/
@[expose] def IsOptimalC2RFEqualTrees {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (lam : ℕ)
    (ℓ u M : ℝ) (g : Fin t) (alphabar : ReducedTreeIdx R g → ℝ) (η : ℝ) (z : Fin m → ℝ) : Prop :=
  IsFeasibleC2RFEqualTrees R lam ℓ u M g alphabar η z ∧
    ∀ alphabar' η' z', IsFeasibleC2RFEqualTrees R lam ℓ u M g alphabar' η' z' → η ≤ η'

@[simp, grind =] lemma isOptimalC2RFEqualTrees_iff {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ)
    (lam : ℕ) (ℓ u M : ℝ) (g : Fin t) (alphabar : ReducedTreeIdx R g → ℝ) (η : ℝ)
    (z : Fin m → ℝ) :
    IsOptimalC2RFEqualTrees R lam ℓ u M g alphabar η z ↔
      IsFeasibleC2RFEqualTrees R lam ℓ u M g alphabar η z ∧
        ∀ alphabar' η' z', IsFeasibleC2RFEqualTrees R lam ℓ u M g alphabar' η' z' → η ≤ η' :=
  Iff.rfl

section TreeTheorems
variable {t m lam : ℕ} {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ}
  {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}

/-- Averaging the tree weights `α` over `sameTreeClass R g` produces a feasible reduced weight
vector `alphabar` for the tree-merged MILP. -/
theorem IsFeasibleC2RF.exists_isFeasibleC2RFEqualTrees (h : IsFeasibleC2RF R lam ℓ u M α η z)
    (g : Fin t) :
    ∃ alphabar : ReducedTreeIdx R g → ℝ,
      IsFeasibleC2RFEqualTrees R lam ℓ u M g alphabar η z := by
  let cardG : ℝ := ((sameTreeClass R g).card : ℝ)
  have hCardPos : 0 < cardG := Nat.cast_pos.mpr (one_le_card_sameTreeClass R g)
  let alphabar : ReducedTreeIdx R g → ℝ := fun j ↦
    if j.1 = g then (∑ r ∈ sameTreeClass R g, α r) / cardG else α j.1
  have hRep : alphabar ⟨g, Or.inl rfl⟩ = (∑ r ∈ sameTreeClass R g, α r) / cardG := by
    simp [alphabar]
  have hVoteEq : ∀ i : Fin m, reducedTreeVote R g alphabar i = dotProduct α (treeCol R i) := by
    intro i
    have hSdiff : (∑ j : ReducedTreeIdx R g, if j.1 = g then 0 else alphabar j * R j.1 i) =
        ∑ j ∈ Finset.univ \ sameTreeClass R g, α j * R j i := by
      rw [sum_subtype_or_eq_sum_sdiff (sameTreeClass R g) g (self_mem_sameTreeClass R g)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjNot : j ∉ sameTreeClass R g := (Finset.mem_sdiff.mp hj).2
      have hjNe : j ≠ g := fun hEq ↦ hjNot (hEq ▸ self_mem_sameTreeClass R g)
      simp [hjNot, alphabar, hjNe]
    have hClass : cardG * alphabar ⟨g, Or.inl rfl⟩ * R g i =
        ∑ r ∈ sameTreeClass R g, α r * R r i := by
      rw [hRep, mul_div_cancel₀ _ hCardPos.ne', Finset.sum_mul]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [mem_sameTreeClass_iff.mp hr]
    rw [reducedTreeVote_apply, hSdiff, hClass, Finset.sum_sdiff (Finset.subset_univ _)]; rfl
  refine ⟨alphabar, fun i ↦ ?_, fun i ↦ ?_, h.card_bounds, fun j ↦ ?_, h.eta_bounds, h.isBinaryVec⟩
  · rw [hVoteEq i]; exact h.upper_margin i
  · rw [hVoteEq i]; exact h.lower_margin i
  · dsimp only [alphabar]; split_ifs with hjg
    · have hLoSum : ℓ * cardG ≤ ∑ r ∈ sameTreeClass R g, α r :=
        (by simp [cardG, mul_comm] : ℓ * cardG = ∑ _r ∈ sameTreeClass R g, ℓ).trans_le
          (Finset.sum_le_sum fun r _ ↦ (h.weight_bounds r).1)
      have hHiSum : ∑ r ∈ sameTreeClass R g, α r ≤ u * cardG :=
        (Finset.sum_le_sum fun r _ ↦ (h.weight_bounds r).2).trans (by simp [cardG, mul_comm])
      exact ⟨(le_div_iff₀ hCardPos).mpr hLoSum, (div_le_iff₀ hCardPos).mpr hHiSum⟩
    · exact h.weight_bounds j.1

/-- Broadcasting the representative weight `alphabar ⟨g, Or.inl rfl⟩` across `sameTreeClass R g`
yields a feasible weight vector `α` for the full MILP. -/
theorem IsFeasibleC2RFEqualTrees.exists_isFeasibleC2RF {g : Fin t}
    {alphabar : ReducedTreeIdx R g → ℝ}
    (h : IsFeasibleC2RFEqualTrees R lam ℓ u M g alphabar η z) :
    ∃ α : Fin t → ℝ, IsFeasibleC2RF R lam ℓ u M α η z := by
  classical
  rcases h with ⟨hUp, hLo, hCard, hAlpha, hEta, hBin⟩
  let α : Fin t → ℝ := fun j ↦
    if hj : j ∈ sameTreeClass R g then alphabar ⟨g, Or.inl rfl⟩ else alphabar ⟨j, Or.inr hj⟩
  have hVoteEq : ∀ i : Fin m, dotProduct α (treeCol R i) = reducedTreeVote R g alphabar i := by
    intro i
    have hClass : ∑ j ∈ sameTreeClass R g, α j * R j i =
        ((sameTreeClass R g).card : ℝ) * alphabar ⟨g, Or.inl rfl⟩ * R g i := by
      calc ∑ j ∈ sameTreeClass R g, α j * R j i =
            ∑ _j ∈ sameTreeClass R g, alphabar ⟨g, Or.inl rfl⟩ * R g i :=
              Finset.sum_congr rfl fun j hj ↦ by
                have hRow : R j = R g := mem_sameTreeClass_iff.mp hj
                dsimp only [α]; split_ifs; rw [hRow]
        _ = ((sameTreeClass R g).card : ℝ) * alphabar ⟨g, Or.inl rfl⟩ * R g i := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
    have hSdiff : ∑ j ∈ Finset.univ \ sameTreeClass R g, α j * R j i =
        ∑ j : ReducedTreeIdx R g, if j.1 = g then 0 else alphabar j * R j.1 i := by
      rw [sum_subtype_or_eq_sum_sdiff (sameTreeClass R g) g (self_mem_sameTreeClass R g)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjNot : j ∉ sameTreeClass R g := (Finset.mem_sdiff.mp hj).2
      dsimp only [α]; split_ifs; rfl
    change ∑ j : Fin t, α j * R j i = _
    rw [← Finset.sum_sdiff (Finset.subset_univ (sameTreeClass R g)),
      hSdiff, hClass, reducedTreeVote_apply]
  refine ⟨α, fun i ↦ ?_, fun i ↦ ?_, hCard, fun j ↦ ?_, hEta, hBin⟩
  · rw [hVoteEq i]; exact hUp i
  · rw [hVoteEq i]; exact hLo i
  · dsimp only [α]; split_ifs with hj
    · exact hAlpha ⟨g, Or.inl rfl⟩
    · exact hAlpha ⟨j, Or.inr hj⟩

/-- An optimal solution `(α, η, z)` of the full MILP induces an optimal solution
`(alphabar, η, z)` of the tree-merged MILP. -/
theorem IsOptimalC2RF.exists_isOptimalC2RFEqualTrees (hOpt : IsOptimalC2RF R lam ℓ u M α η z)
    (g : Fin t) :
    ∃ alphabar : ReducedTreeIdx R g → ℝ,
      IsOptimalC2RFEqualTrees R lam ℓ u M g alphabar η z := by
  rcases hOpt.1.exists_isFeasibleC2RFEqualTrees g with ⟨alphabar, hFeasBar⟩
  exact ⟨alphabar, hFeasBar, fun _ _ _ hFeas' ↦
    let ⟨z', hFeas''⟩ := hFeas'.exists_isFeasibleC2RF; hOpt.2 z' _ _ hFeas''⟩

/-- An optimal solution `(alphabar, η, z)` of the tree-merged MILP extends to an optimal
solution `(α, η, z)` of the full MILP. -/
theorem IsOptimalC2RFEqualTrees.exists_isOptimalC2RF {g : Fin t}
    {alphabar : ReducedTreeIdx R g → ℝ}
    (hOpt : IsOptimalC2RFEqualTrees R lam ℓ u M g alphabar η z) :
    ∃ α : Fin t → ℝ, IsOptimalC2RF R lam ℓ u M α η z := by
  rcases hOpt.1.exists_isFeasibleC2RF with ⟨α, hFeas⟩
  exact ⟨α, hFeas, fun _ _ _ hFeas' ↦
    let ⟨alphabar', hFeas''⟩ := hFeas'.exists_isFeasibleC2RFEqualTrees g
    hOpt.2 alphabar' _ _ hFeas''⟩

end TreeTheorems

/-- Feasibility equivalence for identical decision trees: for fixed `(η, z)`, a feasible tree
weight vector `α` exists in the full MILP if and only if a feasible reduced weight vector
`alphabar` exists in the tree-merged MILP. -/
theorem exists_isFeasibleC2RF_iff_exists_isFeasibleC2RFEqualTrees {t m lam : ℕ}
    (R : Matrix (Fin t) (Fin m) ℝ) (ℓ u M : ℝ) (g : Fin t) (η : ℝ) (z : Fin m → ℝ) :
    (∃ α : Fin t → ℝ, IsFeasibleC2RF R lam ℓ u M α η z) ↔
      (∃ alphabar : ReducedTreeIdx R g → ℝ,
        IsFeasibleC2RFEqualTrees R lam ℓ u M g alphabar η z) :=
  ⟨fun ⟨_, h⟩ ↦ h.exists_isFeasibleC2RFEqualTrees g, fun ⟨_, h⟩ ↦ h.exists_isFeasibleC2RF⟩

/-- Optimality equivalence for identical decision trees: for fixed `(η, z)`, an optimal tree
weight vector `α` exists in the full MILP if and only if an optimal reduced weight vector
`alphabar` exists in the tree-merged MILP. -/
theorem exists_isOptimalC2RF_iff_exists_isOptimalC2RFEqualTrees {t m lam : ℕ}
    (R : Matrix (Fin t) (Fin m) ℝ) (ℓ u M : ℝ) (g : Fin t) (η : ℝ) (z : Fin m → ℝ) :
    (∃ α : Fin t → ℝ, IsOptimalC2RF R lam ℓ u M α η z) ↔
      (∃ alphabar : ReducedTreeIdx R g → ℝ,
        IsOptimalC2RFEqualTrees R lam ℓ u M g alphabar η z) :=
  ⟨fun ⟨_, h⟩ ↦ h.exists_isOptimalC2RFEqualTrees g, fun ⟨_, h⟩ ↦ h.exists_isOptimalC2RF⟩

end IdenticalDecisionTrees

/-! ### Variable fixing -/

section VariableFixing

/-- Set of tree indices `j : Fin t` that classify unlabeled point `i` negatively (`R j i = -1`). -/
@[expose] noncomputable def negTreeSet {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    Finset (Fin t) :=
  @Finset.filter (Fin t) (fun j ↦ R j i = -1) (Classical.decPred _) Finset.univ

@[simp, grind =] lemma mem_negTreeSet_iff {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ} {i : Fin m}
    {j : Fin t} : j ∈ negTreeSet R i ↔ R j i = -1 := by simp [negTreeSet]

/-- Set of tree indices `j : Fin t` that classify unlabeled point `i` positively (`R j i = 1`). -/
@[expose] noncomputable def posTreeSet {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    Finset (Fin t) :=
  @Finset.filter (Fin t) (fun j ↦ R j i = 1) (Classical.decPred _) Finset.univ

@[simp, grind =] lemma mem_posTreeSet_iff {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ} {i : Fin m}
    {j : Fin t} : j ∈ posTreeSet R i ↔ R j i = 1 := by simp [posTreeSet]

/-- Worst-case lower bound `-u * |A_i| + ℓ * |B_i|` on the weighted vote `α ⬝ᵥ treeCol R i`. -/
@[expose] noncomputable def varFixLowerScore {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (ℓ u : ℝ)
    (i : Fin m) : ℝ :=
  -u * ((negTreeSet R i).card : ℝ) + ℓ * ((posTreeSet R i).card : ℝ)

@[simp, grind =] lemma varFixLowerScore_apply {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (ℓ u : ℝ)
    (i : Fin m) :
    varFixLowerScore R ℓ u i =
      -u * ((negTreeSet R i).card : ℝ) + ℓ * ((posTreeSet R i).card : ℝ) := rfl

/-- Worst-case upper bound `-ℓ * |A_i| + u * |B_i|` on the weighted vote `α ⬝ᵥ treeCol R i`. -/
@[expose] noncomputable def varFixUpperScore {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (ℓ u : ℝ)
    (i : Fin m) : ℝ :=
  -ℓ * ((negTreeSet R i).card : ℝ) + u * ((posTreeSet R i).card : ℝ)

@[simp, grind =] lemma varFixUpperScore_apply {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (ℓ u : ℝ)
    (i : Fin m) :
    varFixUpperScore R ℓ u i =
      -ℓ * ((negTreeSet R i).card : ℝ) + u * ((posTreeSet R i).card : ℝ) := rfl

/-- Set of unlabeled point indices `i : Fin m` forced to `z i = 1` (`1 ≤ varFixLowerScore`). -/
@[expose] noncomputable def fixedPosSet {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (ℓ u : ℝ) :
    Finset (Fin m) :=
  @Finset.filter (Fin m) (fun i ↦ 1 ≤ varFixLowerScore R ℓ u i) (Classical.decPred _) Finset.univ

@[simp, grind =] lemma mem_fixedPosSet_iff {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u : ℝ}
    {i : Fin m} : i ∈ fixedPosSet R ℓ u ↔ 1 ≤ varFixLowerScore R ℓ u i := by simp [fixedPosSet]

/-- Set of unlabeled point indices `i : Fin m` forced to `z i = 0` (`varFixUpperScore ≤ -1`). -/
@[expose] noncomputable def fixedNegSet {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (ℓ u : ℝ) :
    Finset (Fin m) :=
  @Finset.filter (Fin m) (fun i ↦ varFixUpperScore R ℓ u i ≤ -1) (Classical.decPred _) Finset.univ

@[simp, grind =] lemma mem_fixedNegSet_iff {t m : ℕ} {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u : ℝ}
    {i : Fin m} : i ∈ fixedNegSet R ℓ u ↔ varFixUpperScore R ℓ u i ≤ -1 := by simp [fixedNegSet]

private lemma disjoint_negTreeSet_posTreeSet {t m : ℕ} (R : Matrix (Fin t) (Fin m) ℝ) (i : Fin m) :
    Disjoint (negTreeSet R i) (posTreeSet R i) := by
  refine Finset.disjoint_left.mpr fun j hjNeg hjPos ↦ ?_
  rw [mem_negTreeSet_iff] at hjNeg; rw [mem_posTreeSet_iff] at hjPos; linarith

private lemma IsSignMatrix.negTreeSet_union_posTreeSet {t m : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} (hR : IsSignMatrix R) (i : Fin m) :
    negTreeSet R i ∪ posTreeSet R i = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_negTreeSet_iff, mem_posTreeSet_iff, Finset.mem_univ, iff_true]
  exact hR j i

private lemma IsSignMatrix.dotProduct_eq_neg_sum_add_pos_sum {t m : ℕ}
    {R : Matrix (Fin t) (Fin m) ℝ} (hR : IsSignMatrix R) (α : Fin t → ℝ) (i : Fin m) :
    dotProduct α (treeCol R i) = -(∑ j ∈ negTreeSet R i, α j) + ∑ j ∈ posTreeSet R i, α j := by
  have hUnion : ∑ j : Fin t, α j * R j i =
      (∑ j ∈ negTreeSet R i, α j * R j i) + ∑ j ∈ posTreeSet R i, α j * R j i := by
    rw [← Finset.sum_union (disjoint_negTreeSet_posTreeSet R i),
      hR.negTreeSet_union_posTreeSet i]
  have hNeg : ∑ j ∈ negTreeSet R i, α j * R j i = -(∑ j ∈ negTreeSet R i, α j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_negTreeSet_iff.mp hj]; ring
  have hPos : ∑ j ∈ posTreeSet R i, α j * R j i = ∑ j ∈ posTreeSet R i, α j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [mem_posTreeSet_iff.mp hj, mul_one]
  change ∑ j : Fin t, α j * R j i = _
  rw [hUnion, hNeg, hPos]

section FixTheorems
variable {t m lam : ℕ} {R : Matrix (Fin t) (Fin m) ℝ} {ℓ u M : ℝ}
  {α : Fin t → ℝ} {η : ℝ} {z : Fin m → ℝ}

/-- For every sign-entry classification matrix `R` and weight vector `α` in `[ℓ, u]^t`, the
weighted vote `α ⬝ᵥ treeCol R i` is bounded below by `varFixLowerScore R ℓ u i`. -/
theorem IsSignMatrix.varFixLowerScore_le_dotProduct (hR : IsSignMatrix R)
    (hα : ∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) (i : Fin m) :
    varFixLowerScore R ℓ u i ≤ dotProduct α (treeCol R i) := by
  rw [varFixLowerScore_apply, hR.dotProduct_eq_neg_sum_add_pos_sum α i]
  have hNeg : ∑ j ∈ negTreeSet R i, α j ≤ u * ((negTreeSet R i).card : ℝ) :=
    (Finset.sum_le_sum fun j _ ↦ (hα j).2).trans (by simp [mul_comm])
  have hPos : ℓ * ((posTreeSet R i).card : ℝ) ≤ ∑ j ∈ posTreeSet R i, α j :=
    (by simp [mul_comm] : ℓ * ((posTreeSet R i).card : ℝ) = ∑ _j ∈ posTreeSet R i, ℓ).trans_le
      (Finset.sum_le_sum fun j _ ↦ (hα j).1)
  linarith

/-- For every sign-entry classification matrix `R` and weight vector `α` in `[ℓ, u]^t`, the
weighted vote `α ⬝ᵥ treeCol R i` is bounded above by `varFixUpperScore R ℓ u i`. -/
theorem IsSignMatrix.dotProduct_le_varFixUpperScore (hR : IsSignMatrix R)
    (hα : ∀ j : Fin t, ℓ ≤ α j ∧ α j ≤ u) (i : Fin m) :
    dotProduct α (treeCol R i) ≤ varFixUpperScore R ℓ u i := by
  rw [varFixUpperScore_apply, hR.dotProduct_eq_neg_sum_add_pos_sum α i]
  have hNeg : ℓ * ((negTreeSet R i).card : ℝ) ≤ ∑ j ∈ negTreeSet R i, α j :=
    (by simp [mul_comm] : ℓ * ((negTreeSet R i).card : ℝ) = ∑ _j ∈ negTreeSet R i, ℓ).trans_le
      (Finset.sum_le_sum fun j _ ↦ (hα j).1)
  have hPos : ∑ j ∈ posTreeSet R i, α j ≤ u * ((posTreeSet R i).card : ℝ) :=
    (Finset.sum_le_sum fun j _ ↦ (hα j).2).trans (by simp [mul_comm])
  linarith

/-- Positive variable-fixing rule: if `1 ≤ varFixLowerScore R ℓ u i`, then every feasible
solution `(α, η, z)` satisfies `z i = 1`. -/
theorem IsFeasibleC2RF.eq_one_of_one_le_varFixLowerScore (hR : IsSignMatrix R)
    (h : IsFeasibleC2RF R lam ℓ u M α η z) {i : Fin m}
    (hi : 1 ≤ varFixLowerScore R ℓ u i) : z i = 1 :=
  h.eq_one_of_one_le (hi.trans (hR.varFixLowerScore_le_dotProduct h.weight_bounds i))

/-- Negative variable-fixing rule: if `varFixUpperScore R ℓ u i ≤ -1`, then every feasible
solution `(α, η, z)` satisfies `z i = 0`. -/
theorem IsFeasibleC2RF.eq_zero_of_varFixUpperScore_le_neg_one (hR : IsSignMatrix R)
    (h : IsFeasibleC2RF R lam ℓ u M α η z) {i : Fin m}
    (hi : varFixUpperScore R ℓ u i ≤ -1) : z i = 0 :=
  h.eq_zero_of_le_neg_one ((hR.dotProduct_le_varFixUpperScore h.weight_bounds i).trans hi)

/-- Whenever `ℓ ≤ u`, the positively fixed index set `fixedPosSet R ℓ u` and the negatively
fixed index set `fixedNegSet R ℓ u` are disjoint. -/
theorem disjoint_fixedPosSet_fixedNegSet (R : Matrix (Fin t) (Fin m) ℝ) {ℓ u : ℝ} (hℓu : ℓ ≤ u) :
    Disjoint (fixedPosSet R ℓ u) (fixedNegSet R ℓ u) := by
  refine Finset.disjoint_left.mpr fun i hiPos hiNeg ↦ ?_
  rw [mem_fixedPosSet_iff, varFixLowerScore_apply] at hiPos
  rw [mem_fixedNegSet_iff, varFixUpperScore_apply] at hiNeg
  have hDiff : 0 ≤ u - ℓ := sub_nonneg.mpr hℓu
  have hMul1 : 0 ≤ (u - ℓ) * ((negTreeSet R i).card : ℝ) := mul_nonneg hDiff (Nat.cast_nonneg _)
  have hMul2 : 0 ≤ (u - ℓ) * ((posTreeSet R i).card : ℝ) := mul_nonneg hDiff (Nat.cast_nonneg _)
  linarith

/-- Total number of fixed binary variables `(fixedPosSet R ℓ u).card + (fixedNegSet R ℓ u).card`
is at most `m` whenever `ℓ ≤ u`. -/
theorem card_fixedPosSet_add_card_fixedNegSet_le (R : Matrix (Fin t) (Fin m) ℝ)
    {ℓ u : ℝ} (hℓu : ℓ ≤ u) :
    (fixedPosSet R ℓ u).card + (fixedNegSet R ℓ u).card ≤ m := by
  rw [← Finset.card_union_of_disjoint (disjoint_fixedPosSet_fixedNegSet R hℓu)]
  simpa using Finset.card_le_univ (fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u)

/-- Simultaneous variable-fixing partition identity: for any feasible `(α, η, z)` under
`IsSignMatrix R` and `ℓ ≤ u`, `∑ i, z i` splits into `(fixedPosSet R ℓ u).card` plus the sum of
`z i` over the unfixed indices `Finset.univ \ (fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u)`. -/
theorem IsFeasibleC2RF.sum_z_eq_card_fixedPosSet_add_free (hR : IsSignMatrix R) (hℓu : ℓ ≤ u)
    (h : IsFeasibleC2RF R lam ℓ u M α η z) :
    ∑ i : Fin m, z i = ((fixedPosSet R ℓ u).card : ℝ) +
      ∑ i ∈ Finset.univ \ (fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u), z i := by
  have hSplit : ∑ i : Fin m, z i =
      (∑ i ∈ Finset.univ \ (fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u), z i) +
        ∑ i ∈ fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u, z i :=
    (Finset.sum_sdiff (Finset.subset_univ _)).symm
  have hUnion : ∑ i ∈ fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u, z i =
      (∑ i ∈ fixedPosSet R ℓ u, z i) + ∑ i ∈ fixedNegSet R ℓ u, z i :=
    Finset.sum_union (disjoint_fixedPosSet_fixedNegSet R hℓu)
  have hPosSum : ∑ i ∈ fixedPosSet R ℓ u, z i = ((fixedPosSet R ℓ u).card : ℝ) :=
    (Finset.sum_congr rfl fun i hi ↦
      h.eq_one_of_one_le_varFixLowerScore hR (mem_fixedPosSet_iff.mp hi)).trans (by simp)
  have hNegSum : ∑ i ∈ fixedNegSet R ℓ u, z i = 0 :=
    (Finset.sum_congr rfl fun i hi ↦
      h.eq_zero_of_varFixUpperScore_le_neg_one hR (mem_fixedNegSet_iff.mp hi)).trans (by simp)
  rw [hSplit, hUnion, hPosSum, hNegSum, add_zero, add_comm]

/-- Residual cardinality-deviation bounds on the remaining free binary variables
`Finset.univ \ (fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u)` after variable fixing. -/
theorem IsFeasibleC2RF.free_sum_bounds (hR : IsSignMatrix R) (hℓu : ℓ ≤ u)
    (h : IsFeasibleC2RF R lam ℓ u M α η z) :
    (lam : ℝ) - η - ((fixedPosSet R ℓ u).card : ℝ) ≤
        ∑ i ∈ Finset.univ \ (fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u), z i ∧
      ∑ i ∈ Finset.univ \ (fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u), z i ≤
        (lam : ℝ) + η - ((fixedPosSet R ℓ u).card : ℝ) := by
  have hPart := h.sum_z_eq_card_fixedPosSet_add_free hR hℓu
  rcases h.card_bounds with ⟨hLo, hHi⟩
  exact ⟨by linarith, by linarith⟩

/-- When at least `lam` points are positively fixed (`lam ≤ (fixedPosSet R ℓ u).card`) and `η = 0`,
every remaining unfixed point `i ∈ Finset.univ \ (fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u)` must be
classified negatively (`z i = 0`). -/
theorem IsFeasibleC2RF.eq_zero_of_mem_free_of_card_fixedPosSet_ge (hR : IsSignMatrix R)
    (hℓu : ℓ ≤ u) (h : IsFeasibleC2RF R lam ℓ u M α 0 z)
    (hCard : lam ≤ (fixedPosSet R ℓ u).card)
    {i : Fin m} (hi : i ∈ Finset.univ \ (fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u)) :
    z i = 0 := by
  have hFreeHi := (h.free_sum_bounds hR hℓu).2
  have hCardCast : (lam : ℝ) ≤ ((fixedPosSet R ℓ u).card : ℝ) := Nat.cast_le.mpr hCard
  have hNonneg : ∀ j ∈ Finset.univ \ (fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u), 0 ≤ z j :=
    fun j _ ↦ (h.isBinaryVec j).nonneg
  have hSumZero : ∑ j ∈ Finset.univ \ (fixedPosSet R ℓ u ∪ fixedNegSet R ℓ u), z j = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hNonneg)
  exact (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSumZero i hi

end FixTheorems
end VariableFixing

/-! ### Simultaneous preprocessing non-vacuity witness -/

section Witness

/-- Non-vacuity witness on a `3 × 4` sign-entry classification matrix (`lam = 3`, `ℓ = 1 / 2`,
`u = 2`, `M = validBigM 3 2`) simultaneously exercising all three preprocessing reductions:
- identical unlabeled point classifications (`samePointClass R 2` has cardinality `2 > 1`) with an
  optimal reduced solution `zbar` for the point-merged MILP;
- identical decision trees (`sameTreeClass R 0` has cardinality `2 > 1`) with an optimal reduced
  weight vector `alphabar` for the tree-merged MILP;
- variable fixing with nonempty positive fixed set (`0 ∈ fixedPosSet`), nonempty negative fixed
  set (`1 ∈ fixedNegSet`), and nonempty remaining free variables (`2, 3`). -/
theorem exists_preprocessing_witness :
    ∃ (R : Matrix (Fin 3) (Fin 4) ℝ) (α : Fin 3 → ℝ) (z : Fin 4 → ℝ),
      IsSignMatrix R ∧ IsOptimalC2RF R 3 (1 / 2) 2 (validBigM 3 2) α 0 z ∧
        1 < (samePointClass R 2).card ∧
        (∃ zbar : ReducedPointIdx R 2 → ℝ,
          IsOptimalC2RFEqualClass R 3 (1 / 2) 2 (validBigM 3 2) 2 α 0 zbar) ∧
        1 < (sameTreeClass R 0).card ∧
        (∃ alphabar : ReducedTreeIdx R 0 → ℝ,
          IsOptimalC2RFEqualTrees R 3 (1 / 2) 2 (validBigM 3 2) 0 alphabar 0 z) ∧
        0 ∈ fixedPosSet R (1 / 2) 2 ∧ 1 ∈ fixedNegSet R (1 / 2) 2 ∧
        2 ∈ Finset.univ \ (fixedPosSet R (1 / 2) 2 ∪ fixedNegSet R (1 / 2) 2) := by
  let R : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun j i ↦
    if i = 0 then 1 else if i = 1 then -1 else if j = 2 then -1 else 1
  let α : Fin 3 → ℝ := fun _ ↦ 1
  let z : Fin 4 → ℝ := fun i ↦ if i = 1 then 0 else 1
  have hR : IsSignMatrix R := by
    intro j i; dsimp [R]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl]
  have hDot : ∀ i : Fin 4, dotProduct α (treeCol R i) = ![3, -3, 1, 1] i := by
    intro i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, R, α]
  have hIndOpt : IsIndicatorOptimalC2RF R 3 (1 / 2) 2 α 0 z := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ hFeas' ↦ hFeas'.2.2.2.1.1⟩
    · intro i; fin_cases i <;> simp [z, hDot]
    · simp only [z, Fin.sum_univ_four]; norm_num
    · intro _; norm_num [α]
    · simp only [etaUpperBound_apply]; norm_num
    · intro i; fin_cases i <;> simp [z]
  have hOpt : IsOptimalC2RF R 3 (1 / 2) 2 (validBigM 3 2) α 0 z :=
    (isOptimalC2RF_of_ge_validBigM_iff_indicator hR (by norm_num) le_rfl).mpr hIndOpt
  have hPointCard : 1 < (samePointClass R 2).card :=
    Finset.one_lt_card.mpr ⟨2, self_mem_samePointClass R 2, 3,
      mem_samePointClass_iff.mpr (by ext j; fin_cases j <;> simp [R]), by decide⟩
  have hTreeCard : 1 < (sameTreeClass R 0).card :=
    Finset.one_lt_card.mpr ⟨0, self_mem_sameTreeClass R 0, 1,
      mem_sameTreeClass_iff.mpr (by ext i; fin_cases i <;> simp [R]), by decide⟩
  have hFixPos0 : 0 ∈ fixedPosSet R (1 / 2) 2 := by
    have hNeg0 : negTreeSet R 0 = ∅ := by ext j; fin_cases j <;> simp [negTreeSet, R] <;> norm_num
    have hPos0 : posTreeSet R 0 = Finset.univ := by ext j; fin_cases j <;> simp [posTreeSet, R]
    rw [mem_fixedPosSet_iff, varFixLowerScore_apply, hNeg0, hPos0]; simp; norm_num
  have hFixNeg1 : 1 ∈ fixedNegSet R (1 / 2) 2 := by
    have hNeg1 : negTreeSet R 1 = Finset.univ := by ext j; fin_cases j <;> simp [negTreeSet, R]
    have hPos1 : posTreeSet R 1 = ∅ := by ext j; fin_cases j <;> (simp [posTreeSet, R]; norm_num)
    rw [mem_fixedNegSet_iff, varFixUpperScore_apply, hNeg1, hPos1]; simp; norm_num
  have hNeg2 : negTreeSet R 2 = {2} := by ext j; fin_cases j <;> simp [negTreeSet, R] <;> norm_num
  have hPos2 : posTreeSet R 2 = {0, 1} := by ext j; fin_cases j <;> simp [posTreeSet, R]; norm_num
  have hFree2 : 2 ∈ Finset.univ \ (fixedPosSet R (1 / 2) 2 ∪ fixedNegSet R (1 / 2) 2) := by
    have hCardPair : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, mem_fixedPosSet_iff,
      mem_fixedNegSet_iff, varFixLowerScore_apply, varFixUpperScore_apply, hNeg2, hPos2,
      Finset.card_singleton, Nat.cast_one, hCardPair, Nat.cast_ofNat, true_and, not_or, not_le]
    exact ⟨by norm_num, by norm_num⟩
  exact ⟨R, α, z, hR, hOpt, hPointCard, hOpt.exists_isOptimalC2RFEqualClass 2,
    hTreeCard, hOpt.exists_isOptimalC2RFEqualTrees 0, hFixPos0, hFixNeg1, hFree2⟩

end Witness

end Papers.arxiv_2405_09832
