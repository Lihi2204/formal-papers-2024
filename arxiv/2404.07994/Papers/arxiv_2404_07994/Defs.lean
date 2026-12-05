module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Boczek, Tomasz Józefiak, Marek
   Kaluszka, Andrzej Okolewski, "The Choquet-like operator with respect to an admissible order
   as a tool for aggregating multivalued data", arXiv:2404.07994 (v1),
   https://arxiv.org/abs/2404.07994v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2404_07994.OrderPrelim

import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Fin

/-!
# Capacities, Admissible Permutations, and the Choquet-like Operator

This module formalizes Section 3 definitions from Boczek, Józefiak, Kaluszka, and Okolewski
(`arXiv:2404.07994v1`): capacities on `Fin n`, admissible permutations, the multivalued
Choquet-like operator `choquetOp` (`def:choquet`), its Type-I and Type-II specializations
`choquetOpI` and `choquetOpII`, Remark 3.2 bounds, well-definedness, monotonicity `(M)` and
`(M')`, and the aggregation-function bridge.

## Main declarations

- `Capacity`, `Capacity.comap`: capacities `μ : 2^{[n]} → [0, 1]` and permutation pullbacks.
- `IsAdmissiblePerm`, `exists_isAdmissiblePerm`: admissible permutations `Π_X` and nonemptiness.
- `upperSet`, `nextUpperSet`, `prevVal`: index sets `B_{σ(i)}`, `B_{σ(i+1)}`, and previous values
  `x_{σ(i-1)}` with convention `x_{σ(0)} = 0`.
- `choquetOp`, `choquetOpI`, `choquetOpII`, `choquetOp_two`, `choquetOp_three`,
  `choquetOp_comap`, `choquetOp_bounds`: the Choquet-like operator and basic properties.
- `WellDefined`, `MonotoneCond`, `SingleCoordMono`, `IsChoquetMonoBoundary`,
  `ChoquetRangeClosed`, `IsChoquetAggregation`,
  `isChoquetAggregation_iff_exists_isAggregationFun`, `choquetRangeClosed_of_orderInterval`.

## Source correspondence

- `main.tex` (`arXiv:2404.07994v1`):
  - Section 3 (`def:choquet`, Remark 3.2): `Capacity`, `IsAdmissiblePerm`, `choquetOp`,
    `choquetOpI`, `choquetOpII`, `choquetOp_bounds`.
  - Section 3.1 (`sec:wd`): `WellDefined`.
  - Section 3.2 (`sec:mon`, `m1`): `MonotoneCond`.
  - Section 4 (`sec:2`): `IsChoquetMonoBoundary`, `ChoquetRangeClosed`, `IsChoquetAggregation`,
    `isChoquetAggregation_iff_exists_isAggregationFun`.
  - Appendix B (`ma`): `SingleCoordMono`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_07994

section Capacities

/-- A capacity (normalized monotone measure) on `Fin n` taking values in `unitInterval`. -/
structure Capacity (n : ℕ) where
  /-- The underlying set function `2^{[n]} → [0, 1]`. -/
  toFun : Finset (Fin n) → unitInterval
  /-- Empty-set normalization `μ(∅) = 0`. -/
  map_empty' : toFun ∅ = 0
  /-- Full-set normalization `μ([n]) = 1`. -/
  map_univ' : toFun Finset.univ = 1
  /-- Monotonicity with respect to set inclusion. -/
  mono' : Monotone toFun

namespace Capacity

variable {n : ℕ}

/-- `FunLike` coercion of a `Capacity n` to `Finset (Fin n) → unitInterval`. -/
instance instFunLike : FunLike (Capacity n) (Finset (Fin n)) unitInterval where
  coe := toFun
  coe_injective μ₁ μ₂ h := by cases μ₁; cases μ₂; congr

/-- Underlying function equals coercion. -/
@[simp, grind =]
lemma toFun_eq_coe (μ : Capacity n) : μ.toFun = ⇑μ := rfl

/-- Extensionality for capacities on `Fin n`. -/
@[ext]
lemma ext {μ₁ μ₂ : Capacity n} (h : ∀ s, μ₁ s = μ₂ s) : μ₁ = μ₂ := DFunLike.ext μ₁ μ₂ h

/-- Every capacity maps `∅` to `0`. -/
@[simp, grind =]
lemma map_empty (μ : Capacity n) : μ ∅ = 0 := μ.map_empty'

/-- Every capacity maps `Finset.univ` to `1`. -/
@[simp, grind =]
lemma map_univ (μ : Capacity n) : μ Finset.univ = 1 := μ.map_univ'

/-- Every capacity is monotone with respect to `Finset` inclusion. -/
lemma mono (μ : Capacity n) : Monotone μ := μ.mono'

/-- Pullback of a capacity `μ` along a permutation `σ : Equiv.Perm (Fin n)`, defined by
`S ↦ μ (S.image σ)`. -/
def comap (μ : Capacity n) (σ : Equiv.Perm (Fin n)) : Capacity n where
  toFun s := μ (s.image σ)
  map_empty' := by simp
  map_univ' := by
    have huniv : Finset.univ.image σ = Finset.univ := by
      ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨σ.symm k, σ.apply_symm_apply k⟩
    rw [huniv, μ.map_univ]
  mono' s t hst := μ.mono (Finset.image_subset_image hst)

/-- Evaluation of `Capacity.comap`. -/
@[simp, grind =]
lemma comap_apply (μ : Capacity n) (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    μ.comap σ s = μ (s.image σ) := by
  rfl

end Capacity

end Capacities

section ChoquetOperator

variable {U : Type*}

/-- A permutation `σ` of `Fin n` is admissible with respect to `leA` for `X : Fin n → K` if
`X ∘ σ` is non-decreasing with respect to `leA` (Section 3, `Π_X`). -/
def IsAdmissiblePerm (leA : LinearOrder U) {K : Set U} {n : ℕ}
    (X : Fin n → K) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ ⦃i j : Fin n⦄, i ≤ j → leA.le (X (σ i)).1 (X (σ j)).1

/-- Definitional unfolding of `IsAdmissiblePerm`. -/
@[simp, grind =]
lemma isAdmissiblePerm_iff {leA : LinearOrder U} {K : Set U} {n : ℕ}
    {X : Fin n → K} {σ : Equiv.Perm (Fin n)} :
    IsAdmissiblePerm leA X σ ↔
      ∀ ⦃i j : Fin n⦄, i ≤ j → leA.le (X (σ i)).1 (X (σ j)).1 := Iff.rfl

/-- Every tuple `X : Fin n → K` admits at least one admissible permutation w.r.t. any linear
order `leA` (`Π_X ≠ ∅`). -/
theorem exists_isAdmissiblePerm (leA : LinearOrder U) {K : Set U} {n : ℕ} (X : Fin n → K) :
    ∃ σ : Equiv.Perm (Fin n), IsAdmissiblePerm leA X σ := by
  let _ : LinearOrder U := leA
  exact ⟨Tuple.sort (fun i ↦ (X i).1), fun i j hij ↦ Tuple.monotone_sort (fun k ↦ (X k).1) hij⟩

/-- Upper set `B_{σ(i)} = {σ(i), ..., σ(n-1)}` for a permutation `σ` of `Fin n`. -/
def upperSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (Finset.Ici i).image σ

/-- Definitional equality for `upperSet`. -/
lemma upperSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    upperSet σ i = (Finset.Ici i).image σ := by
  rfl

/-- Membership in `upperSet σ i`. -/
@[simp, grind =]
lemma mem_upperSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i k : Fin n} :
    k ∈ upperSet σ i ↔ i ≤ σ.symm k := by
  simp only [upperSet_def, Finset.mem_image, Finset.mem_Ici]
  constructor
  · rintro ⟨j, hij, rfl⟩; simpa using hij
  · intro h; exact ⟨σ.symm k, h, σ.apply_symm_apply k⟩

/-- At `i = 0`, `upperSet σ 0` is all of `Finset.univ`. -/
@[simp]
lemma upperSet_zero {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    upperSet σ ⟨0, hn⟩ = Finset.univ := by
  ext k; simp [Fin.le_def]

/-- Next upper set `B_{σ(i+1)} = {σ(j) | i < j}`, which equals `∅` at `i = n - 1`. -/
def nextUpperSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (Finset.Ioi i).image σ

/-- Definitional equality for `nextUpperSet`. -/
lemma nextUpperSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    nextUpperSet σ i = (Finset.Ioi i).image σ := by
  rfl

/-- Membership in `nextUpperSet σ i`. -/
@[simp, grind =]
lemma mem_nextUpperSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i k : Fin n} :
    k ∈ nextUpperSet σ i ↔ i < σ.symm k := by
  simp only [nextUpperSet_def, Finset.mem_image, Finset.mem_Ioi]
  constructor
  · rintro ⟨j, hij, rfl⟩; simpa using hij
  · intro h; exact ⟨σ.symm k, h, σ.apply_symm_apply k⟩

/-- At the last index `Fin.last k`, `nextUpperSet σ (Fin.last k)` is empty. -/
@[simp]
lemma nextUpperSet_last {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    nextUpperSet σ (Fin.last k) = ∅ := by
  ext x; simp [Fin.lt_def, Nat.not_lt.mpr (Nat.le_of_lt_succ (σ.symm x).isLt)]

/-- For `i.val + 1 < n`, `nextUpperSet σ i = upperSet σ ⟨i.val + 1, _⟩`. -/
lemma nextUpperSet_eq_upperSet_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : i.val + 1 < n) : nextUpperSet σ i = upperSet σ ⟨i.val + 1, hi⟩ := by
  ext k; simp only [mem_nextUpperSet_iff, mem_upperSet_iff, Fin.lt_def, Fin.le_def]; omega

/-- Inclusion `nextUpperSet σ i ⊆ upperSet σ i`. -/
lemma nextUpperSet_subset_upperSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    nextUpperSet σ i ⊆ upperSet σ i :=
  fun _ hk ↦ mem_upperSet_iff.mpr (le_of_lt (mem_nextUpperSet_iff.mp hk))

/-- Inclusion `upperSet σ j ⊆ upperSet σ i` for `i ≤ j`. -/
lemma upperSet_subset_of_le {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≤ j) :
    upperSet σ j ⊆ upperSet σ i :=
  fun _ hk ↦ mem_upperSet_iff.mpr (le_trans hij (mem_upperSet_iff.mp hk))

/-- Previous sorted value `x_{σ(i-1)}` with convention `x_{σ(0)} = zeroK` (0-indexed: at `i = 0`
returns `zeroK`, and at `i > 0` returns `X (σ ⟨i - 1, _⟩)`). -/
def prevVal {K : Set U} {n : ℕ} (zeroK : K) (X : Fin n → K) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : K :=
  if _ : i.val = 0 then zeroK else X (σ ⟨i.val - 1, by omega⟩)

/-- Definitional equality for `prevVal`. -/
lemma prevVal_def {K : Set U} {n : ℕ} (zeroK : K) (X : Fin n → K) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    prevVal zeroK X σ i = if _ : i.val = 0 then zeroK else X (σ ⟨i.val - 1, by omega⟩) := by
  rfl

/-- At `i = 0`, `prevVal` returns `zeroK`. -/
@[simp]
lemma prevVal_zero {K : Set U} {n : ℕ} (hn : 0 < n) (zeroK : K) (X : Fin n → K)
    (σ : Equiv.Perm (Fin n)) : prevVal zeroK X σ ⟨0, hn⟩ = zeroK := by
  simp [prevVal_def]

/-- At `i = j.succ`, `prevVal` returns `X (σ j.castSucc)`. -/
@[simp]
lemma prevVal_succ {K : Set U} {k : ℕ} (zeroK : K) (X : Fin (k + 1) → K)
    (σ : Equiv.Perm (Fin (k + 1))) (j : Fin k) :
    prevVal zeroK X σ j.succ = X (σ j.castSucc) := by
  simp [prevVal_def, Fin.succ]
  rfl

/-- The Choquet-like operator `C_{≤, σ, L}(X, μ)` (Definition 3.1 / `def:choquet`). -/
def choquetOp [AddCommSemigroup U] {K : Set U} (zeroK : K) {n : ℕ} (hn : 0 < n)
    (L : K → K → unitInterval → unitInterval → K) (X : Fin n → K) (μ : Capacity n)
    (σ : Equiv.Perm (Fin n)) : U :=
  finSum hn fun i ↦
    (L (X (σ i)) (prevVal zeroK X σ i) (μ (upperSet σ i)) (μ (nextUpperSet σ i)) : U)

/-- Definitional equality for `choquetOp`. -/
lemma choquetOp_def [AddCommSemigroup U] {K : Set U} (zeroK : K) {n : ℕ} (hn : 0 < n)
    (L : K → K → unitInterval → unitInterval → K) (X : Fin n → K) (μ : Capacity n)
    (σ : Equiv.Perm (Fin n)) :
    choquetOp zeroK hn L X μ σ =
      finSum hn fun i ↦
        (L (X (σ i)) (prevVal zeroK X σ i) (μ (upperSet σ i)) (μ (nextUpperSet σ i)) : U) := by
  rfl

/-- Explicit expansion of `choquetOp` for `n = 2`. -/
lemma choquetOp_two [AddCommSemigroup U] {K : Set U} (zeroK : K)
    (L : K → K → unitInterval → unitInterval → K) (X : Fin 2 → K) (μ : Capacity 2)
    (σ : Equiv.Perm (Fin 2)) :
    choquetOp zeroK (by decide : 0 < 2) L X μ σ =
      (L (X (σ 0)) zeroK 1 (μ {σ 1}) : U) + (L (X (σ 1)) (X (σ 0)) (μ {σ 1}) 0 : U) := by
  have h1 : upperSet σ (0 : Fin 2) = Finset.univ := upperSet_zero (by decide) σ
  have h2 : nextUpperSet σ (0 : Fin 2) = {σ 1} := by
    ext k; simp only [mem_nextUpperSet_iff, Finset.mem_singleton]
    constructor
    · intro hk
      have hsym : σ.symm k = 1 := by
        have := (σ.symm k).isLt; rw [Fin.lt_def] at hk; ext; omega
      exact σ.symm_apply_eq.mp hsym
    · rintro rfl; simp
  have h3 : upperSet σ (1 : Fin 2) = {σ 1} := by
    have h01 : nextUpperSet σ (0 : Fin 2) = upperSet σ (1 : Fin 2) :=
      nextUpperSet_eq_upperSet_succ σ (0 : Fin 2) (by decide)
    rw [← h01, h2]
  have h4 : nextUpperSet σ (1 : Fin 2) = ∅ := nextUpperSet_last σ
  rw [choquetOp_def, finSum_two, h1, h2, h3, h4, μ.map_univ, μ.map_empty]
  rfl

/-- Explicit expansion of `choquetOp` for `n = 3`. -/
lemma choquetOp_three [AddCommSemigroup U] {K : Set U} (zeroK : K)
    (L : K → K → unitInterval → unitInterval → K) (X : Fin 3 → K) (μ : Capacity 3)
    (σ : Equiv.Perm (Fin 3)) :
    choquetOp zeroK (by decide : 0 < 3) L X μ σ =
      (L (X (σ 0)) zeroK 1 (μ (upperSet σ 1)) : U) +
        (L (X (σ 1)) (X (σ 0)) (μ (upperSet σ 1)) (μ (upperSet σ 2)) : U) +
        (L (X (σ 2)) (X (σ 1)) (μ (upperSet σ 2)) 0 : U) := by
  have h0 : upperSet σ (0 : Fin 3) = Finset.univ := upperSet_zero (by decide) σ
  have h01 : nextUpperSet σ (0 : Fin 3) = upperSet σ 1 :=
    nextUpperSet_eq_upperSet_succ σ 0 (by decide)
  have h12 : nextUpperSet σ (1 : Fin 3) = upperSet σ 2 :=
    nextUpperSet_eq_upperSet_succ σ 1 (by decide)
  have h2 : nextUpperSet σ (2 : Fin 3) = ∅ := nextUpperSet_last σ
  rw [choquetOp_def, finSum_three, h0, h01, h12, h2, μ.map_univ, μ.map_empty]
  rfl

/-- Reindexing invariance of `choquetOp`: applying `choquetOp` to `(X ∘ σ, μ.comap σ, σ⁻¹ * τ)`
equals applying it to `(X, μ, τ)`. -/
lemma choquetOp_comap [AddCommSemigroup U] {K : Set U} (zeroK : K) {n : ℕ} (hn : 0 < n)
    (L : K → K → unitInterval → unitInterval → K) (X : Fin n → K) (μ : Capacity n)
    (σ τ : Equiv.Perm (Fin n)) :
    choquetOp zeroK hn L (X ∘ σ) (μ.comap σ) (σ⁻¹ * τ) = choquetOp zeroK hn L X μ τ := by
  rw [choquetOp_def, choquetOp_def]
  apply finSum_congr hn
  intro i
  have hperm : ∀ j : Fin n, (X ∘ σ) ((σ⁻¹ * τ) j) = X (τ j) := by
    intro j; simp [Function.comp, Equiv.Perm.mul_apply]
  have hprev : prevVal zeroK (X ∘ σ) (σ⁻¹ * τ) i = prevVal zeroK X τ i := by
    rw [prevVal_def, prevVal_def]
    split_ifs with h0
    · rfl
    · exact hperm ⟨i.val - 1, by omega⟩
  have hsymm : ∀ a : Fin n, (σ⁻¹ * τ).symm a = τ.symm (σ a) := by
    intro a
    change (σ⁻¹ * τ)⁻¹ a = τ⁻¹ (σ a)
    simp [mul_inv_rev, Equiv.Perm.mul_apply]
  have hup : (upperSet (σ⁻¹ * τ) i).image σ = upperSet τ i := by
    ext k
    simp only [Finset.mem_image, mem_upperSet_iff, hsymm]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hk; exact ⟨σ.symm k, by simpa using hk, σ.apply_symm_apply k⟩
  have hnext : (nextUpperSet (σ⁻¹ * τ) i).image σ = nextUpperSet τ i := by
    ext k
    simp only [Finset.mem_image, mem_nextUpperSet_iff, hsymm]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hk; exact ⟨σ.symm k, by simpa using hk, σ.apply_symm_apply k⟩
  simp only [Capacity.comap_apply, hperm, hprev, hup, hnext]

/-- The Type-I Choquet-like operator `C^I_{≤, σ, G}(X, μ)` where
`L(x₁, x₂, b₁, b₂) = G(x₁, b₁, b₂)`. -/
def choquetOpI [AddCommSemigroup U] {K : Set U} (zeroK : K) {n : ℕ} (hn : 0 < n)
    (G : K → unitInterval → unitInterval → K) (X : Fin n → K) (μ : Capacity n)
    (σ : Equiv.Perm (Fin n)) : U :=
  choquetOp zeroK hn (fun x _ b₁ b₂ ↦ G x b₁ b₂) X μ σ

/-- Definitional equality for `choquetOpI`. -/
lemma choquetOpI_def [AddCommSemigroup U] {K : Set U} (zeroK : K) {n : ℕ} (hn : 0 < n)
    (G : K → unitInterval → unitInterval → K) (X : Fin n → K) (μ : Capacity n)
    (σ : Equiv.Perm (Fin n)) :
    choquetOpI zeroK hn G X μ σ =
      choquetOp zeroK hn (fun x _ b₁ b₂ ↦ G x b₁ b₂) X μ σ := by
  rfl

/-- The Type-II Choquet-like operator `C^II_{≤, σ, G}(X, μ)` where
`L(x₁, x₂, b₁, b₂) = G(x₁, x₂, b₁)`. -/
def choquetOpII [AddCommSemigroup U] {K : Set U} (zeroK : K) {n : ℕ} (hn : 0 < n)
    (G : K → K → unitInterval → K) (X : Fin n → K) (μ : Capacity n)
    (σ : Equiv.Perm (Fin n)) : U :=
  choquetOp zeroK hn (fun x₁ x₂ b₁ _ ↦ G x₁ x₂ b₁) X μ σ

/-- Definitional equality for `choquetOpII`. -/
lemma choquetOpII_def [AddCommSemigroup U] {K : Set U} (zeroK : K) {n : ℕ} (hn : 0 < n)
    (G : K → K → unitInterval → K) (X : Fin n → K) (μ : Capacity n)
    (σ : Equiv.Perm (Fin n)) :
    choquetOpII zeroK hn G X μ σ =
      choquetOp zeroK hn (fun x₁ x₂ b₁ _ ↦ G x₁ x₂ b₁) X μ σ := by
  rfl

/-- Basic order bounds on `choquetOp` when `leP` is compatible with addition (Remark 3.2). -/
theorem choquetOp_bounds [AddCommSemigroup U] {leP : PartialOrder U} {K : Set U}
    {zeroK oneK : U} (hK : IsBoundedSubset leP K zeroK oneK) (hcompat : IsOrderCompatAdd leP)
    {n : ℕ} (hn : 0 < n) (L : K → K → unitInterval → unitInterval → K) (X : Fin n → K)
    (μ : Capacity n) (σ : Equiv.Perm (Fin n)) :
    leP.le (finSum hn (fun _ : Fin n ↦ zeroK)) (choquetOp ⟨zeroK, hK.zero_mem⟩ hn L X μ σ) ∧
      leP.le (choquetOp ⟨zeroK, hK.zero_mem⟩ hn L X μ σ) (finSum hn (fun _ : Fin n ↦ oneK)) := by
  rw [choquetOp_def]
  exact ⟨finSum_le_finSum hcompat hn fun i ↦ (hK.bounds (L _ _ _ _).2).1,
    finSum_le_finSum hcompat hn fun i ↦ (hK.bounds (L _ _ _ _).2).2⟩

/-- Well-definedness of `choquetOp`: for every `X ∈ K^n` and `μ ∈ M`, `choquetOp` yields the
same value for all admissible permutations `σ ∈ Π_X` (Section 3.1). -/
def WellDefined [AddCommSemigroup U] (leA : LinearOrder U) {K : Set U} (zeroK : K)
    {n : ℕ} (hn : 0 < n) (L : K → K → unitInterval → unitInterval → K) : Prop :=
  ∀ (X : Fin n → K) (μ : Capacity n) (σ₁ σ₂ : Equiv.Perm (Fin n)),
    IsAdmissiblePerm leA X σ₁ → IsAdmissiblePerm leA X σ₂ →
      choquetOp zeroK hn L X μ σ₁ = choquetOp zeroK hn L X μ σ₂

/-- Definitional unfolding of `WellDefined`. -/
@[simp, grind =]
lemma wellDefined_iff [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U} {zeroK : K}
    {n : ℕ} {hn : 0 < n} {L : K → K → unitInterval → unitInterval → K} :
    WellDefined leA zeroK hn L ↔
      ∀ (X : Fin n → K) (μ : Capacity n) (σ₁ σ₂ : Equiv.Perm (Fin n)),
        IsAdmissiblePerm leA X σ₁ → IsAdmissiblePerm leA X σ₂ →
          choquetOp zeroK hn L X μ σ₁ = choquetOp zeroK hn L X μ σ₂ := Iff.rfl

/-- Monotonicity condition `(M)` for the Choquet-like operator (Section 3.2 / `m1`). -/
def MonotoneCond [AddCommSemigroup U] (leA : LinearOrder U) {K : Set U} (zeroK : K)
    {n : ℕ} (hn : 0 < n) (L : K → K → unitInterval → unitInterval → K) : Prop :=
  ∀ (X Z : Fin n → K), PointwiseLe leA X Z →
    ∀ (σ τ : Equiv.Perm (Fin n)), IsAdmissiblePerm leA X σ → IsAdmissiblePerm leA Z τ →
      ∀ (μ : Capacity n), leA.le (choquetOp zeroK hn L X μ σ) (choquetOp zeroK hn L Z μ τ)

/-- Definitional unfolding of `MonotoneCond`. -/
@[simp, grind =]
lemma monotoneCond_iff [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U} {zeroK : K}
    {n : ℕ} {hn : 0 < n} {L : K → K → unitInterval → unitInterval → K} :
    MonotoneCond leA zeroK hn L ↔
      ∀ (X Z : Fin n → K), PointwiseLe leA X Z →
        ∀ (σ τ : Equiv.Perm (Fin n)), IsAdmissiblePerm leA X σ → IsAdmissiblePerm leA Z τ →
          ∀ (μ : Capacity n),
            leA.le (choquetOp zeroK hn L X μ σ) (choquetOp zeroK hn L Z μ τ) := Iff.rfl

/-- Auxiliary single-coordinate monotonicity condition `(M')` (Appendix B / `ma`). -/
def SingleCoordMono [AddCommSemigroup U] (leA : LinearOrder U) {K : Set U} (zeroK : K)
    {n : ℕ} (hn : 0 < n) (L : K → K → unitInterval → unitInterval → K) : Prop :=
  ∀ (X Z : Fin n → K), IsAdmissiblePerm leA X 1 →
    ∀ (p : Fin n), leA.lt (X p).1 (Z p).1 → (∀ i : Fin n, i ≠ p → X i = Z i) →
      ∀ (μ : Capacity n), ∃ τ : Equiv.Perm (Fin n), IsAdmissiblePerm leA Z τ ∧
        leA.le (choquetOp zeroK hn L X μ 1) (choquetOp zeroK hn L Z μ τ)

/-- Definitional unfolding of `SingleCoordMono`. -/
@[simp, grind =]
lemma singleCoordMono_iff [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U} {zeroK : K}
    {n : ℕ} {hn : 0 < n} {L : K → K → unitInterval → unitInterval → K} :
    SingleCoordMono leA zeroK hn L ↔
      ∀ (X Z : Fin n → K), IsAdmissiblePerm leA X 1 →
        ∀ (p : Fin n), leA.lt (X p).1 (Z p).1 → (∀ i : Fin n, i ≠ p → X i = Z i) →
          ∀ (μ : Capacity n), ∃ τ : Equiv.Perm (Fin n), IsAdmissiblePerm leA Z τ ∧
            leA.le (choquetOp zeroK hn L X μ 1) (choquetOp zeroK hn L Z μ τ) := Iff.rfl

/-- Monotonicity condition `(M)` automatically implies well-definedness. -/
lemma MonotoneCond.wellDefined [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U}
    {zeroK : K} {n : ℕ} {hn : 0 < n} {L : K → K → unitInterval → unitInterval → K}
    (hM : MonotoneCond leA zeroK hn L) : WellDefined leA zeroK hn L := by
  intro X μ σ₁ σ₂ hσ₁ hσ₂
  exact leA.le_antisymm _ _
    (hM X X (PointwiseLe.refl leA X) σ₁ σ₂ hσ₁ hσ₂ μ)
    (hM X X (PointwiseLe.refl leA X) σ₂ σ₁ hσ₂ hσ₁ μ)

/-- The Choquet-like operator satisfies monotonicity `(M)` and the boundary conditions
`C(0,...,0) = 0` and `C(1,...,1) = 1` for all capacities and admissible permutations. -/
def IsChoquetMonoBoundary [AddCommSemigroup U] (leA : LinearOrder U) {K : Set U}
    (zeroK oneK : K) {n : ℕ} (hn : 0 < n)
    (L : K → K → unitInterval → unitInterval → K) : Prop :=
  MonotoneCond leA zeroK hn L ∧
    (∀ (μ : Capacity n) (σ : Equiv.Perm (Fin n)),
      choquetOp zeroK hn L (fun _ ↦ zeroK) μ σ = zeroK.1) ∧
    (∀ (μ : Capacity n) (σ : Equiv.Perm (Fin n)),
      choquetOp zeroK hn L (fun _ ↦ oneK) μ σ = oneK.1)

/-- Definitional unfolding of `IsChoquetMonoBoundary`. -/
@[simp, grind =]
lemma isChoquetMonoBoundary_iff [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U}
    {zeroK oneK : K} {n : ℕ} {hn : 0 < n}
    {L : K → K → unitInterval → unitInterval → K} :
    IsChoquetMonoBoundary leA zeroK oneK hn L ↔
      MonotoneCond leA zeroK hn L ∧
        (∀ (μ : Capacity n) (σ : Equiv.Perm (Fin n)),
          choquetOp zeroK hn L (fun _ ↦ zeroK) μ σ = zeroK.1) ∧
        (∀ (μ : Capacity n) (σ : Equiv.Perm (Fin n)),
          choquetOp zeroK hn L (fun _ ↦ oneK) μ σ = oneK.1) := Iff.rfl

/-- Range-closure predicate: for every `X ∈ K^n`, `μ ∈ M`, and `σ ∈ Π_X`, the value
`choquetOp zeroK hn L X μ σ` lies in `K`. -/
def ChoquetRangeClosed [AddCommSemigroup U] (leA : LinearOrder U) {K : Set U}
    (zeroK : K) {n : ℕ} (hn : 0 < n)
    (L : K → K → unitInterval → unitInterval → K) : Prop :=
  ∀ (X : Fin n → K) (μ : Capacity n) (σ : Equiv.Perm (Fin n)),
    IsAdmissiblePerm leA X σ → choquetOp zeroK hn L X μ σ ∈ K

/-- Definitional unfolding of `ChoquetRangeClosed`. -/
@[simp, grind =]
lemma choquetRangeClosed_iff [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U}
    {zeroK : K} {n : ℕ} {hn : 0 < n}
    {L : K → K → unitInterval → unitInterval → K} :
    ChoquetRangeClosed leA zeroK hn L ↔
      ∀ (X : Fin n → K) (μ : Capacity n) (σ : Equiv.Perm (Fin n)),
        IsAdmissiblePerm leA X σ → choquetOp zeroK hn L X μ σ ∈ K := Iff.rfl

/-- The Choquet-like operator is an `n`-ary `K`-valued aggregation function w.r.t. `leA`: it
satisfies monotonicity `(M)`, the boundary conditions `(ag:2)`, and range closure into `K`. -/
def IsChoquetAggregation [AddCommSemigroup U] (leA : LinearOrder U) {K : Set U}
    (zeroK oneK : K) {n : ℕ} (hn : 0 < n)
    (L : K → K → unitInterval → unitInterval → K) : Prop :=
  IsChoquetMonoBoundary leA zeroK oneK hn L ∧ ChoquetRangeClosed leA zeroK hn L

/-- Definitional unfolding of `IsChoquetAggregation`. -/
@[simp, grind =]
lemma isChoquetAggregation_iff [AddCommSemigroup U] {leA : LinearOrder U} {K : Set U}
    {zeroK oneK : K} {n : ℕ} {hn : 0 < n}
    {L : K → K → unitInterval → unitInterval → K} :
    IsChoquetAggregation leA zeroK oneK hn L ↔
      IsChoquetMonoBoundary leA zeroK oneK hn L ∧ ChoquetRangeClosed leA zeroK hn L := Iff.rfl

/-- Bridge theorem: `IsChoquetAggregation` holds iff the Choquet-like operator is well-defined
and induces, for every capacity `μ : Capacity n`, a `K`-valued aggregation function
`Ag : (Fin n → K) → K` per Definition 2.9 (`def:ag`). -/
theorem isChoquetAggregation_iff_exists_isAggregationFun [AddCommSemigroup U]
    {leA : LinearOrder U} {K : Set U} {zeroK oneK : K} {n : ℕ} {hn : 0 < n}
    {L : K → K → unitInterval → unitInterval → K} :
    IsChoquetAggregation leA zeroK oneK hn L ↔
      WellDefined leA zeroK hn L ∧
        ∀ μ : Capacity n, ∃ Ag : (Fin n → K) → K,
          IsAggregationFun leA zeroK oneK Ag ∧
            ∀ (X : Fin n → K) (σ : Equiv.Perm (Fin n)),
              IsAdmissiblePerm leA X σ → (Ag X).1 = choquetOp zeroK hn L X μ σ := by
  constructor
  · rintro ⟨⟨hM, h0, h1⟩, hrange⟩
    refine ⟨hM.wellDefined, fun μ ↦ ?_⟩
    classical
    refine ⟨fun X ↦ ⟨choquetOp zeroK hn L X μ (exists_isAdmissiblePerm leA X).choose,
      hrange X μ _ (exists_isAdmissiblePerm leA X).choose_spec⟩, ?_, ?_⟩
    · refine isAggregationFun_iff.mpr ⟨fun X Z hXZ ↦ hM X Z hXZ _ _
        (exists_isAdmissiblePerm leA X).choose_spec
        (exists_isAdmissiblePerm leA Z).choose_spec μ, ?_, ?_⟩
      · exact Subtype.ext (h0 μ _)
      · exact Subtype.ext (h1 μ _)
    · intro X σ hσ
      exact hM.wellDefined X μ _ σ (exists_isAdmissiblePerm leA X).choose_spec hσ
  · rintro ⟨hWD, hex⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro X Z hXZ σ τ hσ hτ μ
      obtain ⟨Ag, hAg, hEq⟩ := hex μ
      rw [← hEq X σ hσ, ← hEq Z τ hτ]
      exact (isAggregationFun_iff.mp hAg).1 hXZ
    · intro μ σ
      obtain ⟨Ag, hAg, hEq⟩ := hex μ
      have hperm : IsAdmissiblePerm leA (fun _ : Fin n ↦ zeroK) σ := fun _ _ _ ↦ leA.le_refl _
      rw [← hEq _ σ hperm, (isAggregationFun_iff.mp hAg).2.1]
    · intro μ σ
      obtain ⟨Ag, hAg, hEq⟩ := hex μ
      have hperm : IsAdmissiblePerm leA (fun _ : Fin n ↦ oneK) σ := fun _ _ _ ↦ leA.le_refl _
      rw [← hEq _ σ hperm, (isAggregationFun_iff.mp hAg).2.2]
    · intro X μ σ hσ
      obtain ⟨Ag, _, hEq⟩ := hex μ
      rw [← hEq X σ hσ]
      exact (Ag X).2

/-- When `K` equals the `leA`-order interval `[zeroK, oneK]` inside `U`, monotonicity and boundary
conditions automatically imply range closure into `K`. -/
theorem choquetRangeClosed_of_orderInterval [AddCommSemigroup U]
    {leP : PartialOrder U} {leA : LinearOrder U} {K : Set U} {zeroK oneK : U}
    (hK : IsBoundedSubset leP K zeroK oneK) (hadm : IsAdmissibleOrder leP leA)
    (hIcc : ∀ u : U, leA.le zeroK u → leA.le u oneK → u ∈ K)
    {n : ℕ} {hn : 0 < n} {L : K → K → unitInterval → unitInterval → K}
    (hMB : IsChoquetMonoBoundary leA ⟨zeroK, hK.zero_mem⟩ ⟨oneK, hK.one_mem⟩ hn L) :
    ChoquetRangeClosed leA ⟨zeroK, hK.zero_mem⟩ hn L := by
  intro X μ σ hσ
  have h0_le : PointwiseLe leA (fun _ : Fin n ↦ ⟨zeroK, hK.zero_mem⟩) X :=
    pointwiseLe_iff.mpr fun i ↦ (hK.le_admissible hadm (X i).2).1
  have hle_1 : PointwiseLe leA X (fun _ : Fin n ↦ ⟨oneK, hK.one_mem⟩) :=
    pointwiseLe_iff.mpr fun i ↦ (hK.le_admissible hadm (X i).2).2
  have hperm0 : IsAdmissiblePerm leA (fun _ : Fin n ↦ ⟨zeroK, hK.zero_mem⟩) 1 :=
    fun _ _ _ ↦ leA.le_refl _
  have hperm1 : IsAdmissiblePerm leA (fun _ : Fin n ↦ ⟨oneK, hK.one_mem⟩) 1 :=
    fun _ _ _ ↦ leA.le_refl _
  have hlow := hMB.1 _ X h0_le 1 σ hperm0 hσ μ
  have hhigh := hMB.1 X _ hle_1 σ 1 hσ hperm1 μ
  rw [hMB.2.1 μ 1] at hlow
  rw [hMB.2.2 μ 1] at hhigh
  exact hIcc _ hlow hhigh

end ChoquetOperator

end Papers.arxiv_2404_07994
