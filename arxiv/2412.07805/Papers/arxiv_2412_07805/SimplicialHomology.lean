module
/- Source paper attribution (adapted work): "The distilled Vietoris Rips filtration for
   persistent homology and a new memory efficient algorithm" by Musashi Ayrton Koyama, Vanessa
   Robins, Katharine Turner (2024), https://arxiv.org/abs/2412.07805.
   Copyright (c) 2024 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07805/README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Section 2.1: Simplicial Complexes, Chains, Boundaries, and Homology over `ZMod 2`

This module formalizes Subsection 2.1 (`Homology`, lines 134–232 of `arxiv_copy.tex`):
- Definition 2.1 (`IsPowersetSimplicialComplex` and equivalence with Mathlib's
  `AbstractSimplicialComplex` and `PreAbstractSimplicialComplex`),
- Definition 2.2 (`Simplex`, `IsQSimplex`),
- Definition 2.3 (`simplexDim`),
- Definition 2.4 (`IsFace`, `IsCoface`, `IsProperFace`, `IsProperCoface`),
- Definitions 2.5–2.6 & Remark 2.7 (`Chain`, `chainGroup`, `ChainNegOne`),
- Definition 2.8 (`boundaryZero`, `boundarySucc`, `boundaryKer`),
- Definitions 2.9–2.10 (`cycles`, `boundaries`),
- Lemma 2.11 (`boundaries_le_cycles`),
- Definition 2.12 (`homologySubquotient`, `homology`, `inducedHomologyMap`),
- Acyclicity of the full simplex complex (`homology_top_subsingleton` for `q > 0`).
-/

@[expose] public section

namespace Papers.arxiv_2412_07805

open Finset

/-- Helper lemma characterizing the two elements of `ZMod 2`. -/
theorem zmod2_eq_zero_or_one (r : ZMod 2) : r = 0 ∨ r = 1 := by
  revert r
  decide

/-- Pointwise evaluation of a finite sum of `Finsupp`s. -/
theorem finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt, Finsupp.add_apply, ih, Finset.sum_insert hxt]

/-- **Definition 2.1** (`Simplicial complex`, `arxiv_copy.tex` lines 140–152):
A collection `K ⊆ 2^V` of subsets of a finite vertex set `V` is a simplicial complex with vertex
set `V` if `∅ ∈ K`, `{v} ∈ K` for all `v ∈ V`, `K` is downward closed under subsets, and `K` is
closed under binary intersections. -/
structure IsPowersetSimplicialComplex {X : Type*} [DecidableEq X] (V : Finset X)
    (K : Set (Finset X)) : Prop where
  /-- Every simplex in `K` is a subset of the vertex set `V`. -/
  subset_powerset : ∀ ⦃σ : Finset X⦄, σ ∈ K → σ ⊆ V
  /-- The empty set belongs to `K`. -/
  empty_mem : ∅ ∈ K
  /-- Every singleton `{v}` for `v ∈ V` belongs to `K`. -/
  singleton_mem : ∀ ⦃v : X⦄, v ∈ V → ({v} : Finset X) ∈ K
  /-- `K` is downward closed under subsets. -/
  down_closed : ∀ ⦃σ τ : Finset X⦄, σ ∈ K → τ ⊆ σ → τ ∈ K
  /-- `K` is closed under binary intersections. -/
  inter_mem : ∀ ⦃τ σ : Finset X⦄, τ ∈ K → σ ∈ K → τ ∩ σ ∈ K

/-- Concrete producer for `IsPowersetSimplicialComplex`: the full power set of `V` is a simplicial
complex with vertex set `V`. -/
theorem isPowersetSimplicialComplex_powerset {X : Type*} [DecidableEq X] (V : Finset X) :
    IsPowersetSimplicialComplex V {σ : Finset X | σ ⊆ V} where
  subset_powerset _ hσ := hσ
  empty_mem := Finset.empty_subset V
  singleton_mem _ hv := Finset.singleton_subset_iff.mpr hv
  down_closed _ _ hσ hτσ := Subset.trans hτσ hσ
  inter_mem _ _ hτ _ := Subset.trans Finset.inter_subset_left hτ

/-- Converting a Mathlib `AbstractSimplicialComplex X` on a `Fintype X` to a powerset simplicial
complex by adjoining `∅` yields `IsPowersetSimplicialComplex Finset.univ`. -/
theorem isPowersetSimplicialComplex_insert_empty {X : Type*} [Fintype X] [DecidableEq X]
    (K : AbstractSimplicialComplex X) :
    IsPowersetSimplicialComplex (Finset.univ : Finset X) (insert ∅ K.faces) where
  subset_powerset _ _ := Finset.subset_univ _
  empty_mem := Set.mem_insert ∅ K.faces
  singleton_mem v _ := Set.mem_insert_of_mem ∅ (K.singleton_mem v)
  down_closed σ τ hσ hτσ := by
    rcases eq_or_ne τ ∅ with rfl | hτne
    · exact Set.mem_insert ∅ K.faces
    · rcases hσ with rfl | hσK
      · exact False.elim
          (Finset.not_nonempty_empty
            (Finset.Nonempty.mono hτσ (Finset.nonempty_iff_ne_empty.mpr hτne)))
      · exact Set.mem_insert_of_mem ∅
          ((K.isRelLowerSet_faces hσK).2 hτσ (Finset.nonempty_iff_ne_empty.mpr hτne))
  inter_mem τ σ _ hσ := by
    rcases eq_or_ne (τ ∩ σ) ∅ with hinter | hinter
    · rw [hinter]
      exact Set.mem_insert ∅ K.faces
    · rcases hσ with rfl | hσK
      · simp at hinter
      · exact Set.mem_insert_of_mem ∅
          ((K.isRelLowerSet_faces hσK).2 Finset.inter_subset_right
            (Finset.nonempty_iff_ne_empty.mpr hinter))

/-- Equivalence between Mathlib's `AbstractSimplicialComplex X` and Definition 2.1's powerset
simplicial complexes on `Finset.univ : Finset X`. -/
def abstractSimplicialComplexEquivPowerset (X : Type*) [Fintype X] [DecidableEq X] :
    AbstractSimplicialComplex X ≃
      {K : Set (Finset X) // IsPowersetSimplicialComplex (Finset.univ : Finset X) K} where
  toFun K := ⟨insert ∅ K.faces, isPowersetSimplicialComplex_insert_empty K⟩
  invFun S :=
    { faces := S.1 \ {∅}
      isRelLowerSet_faces := fun {σ} hσ =>
        ⟨Finset.nonempty_iff_ne_empty.mpr hσ.2, fun τ hτσ hτne =>
          ⟨S.2.down_closed hσ.1 hτσ, Finset.Nonempty.ne_empty hτne⟩⟩
      singleton_mem := fun v =>
        ⟨S.2.singleton_mem (Finset.mem_univ v), Finset.singleton_ne_empty v⟩ }
  left_inv K := by
    ext σ
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hσ, hne⟩
      · exact False.elim (hne rfl)
      · exact hσ
    · intro hσ
      exact ⟨Or.inr hσ, (K.isRelLowerSet_faces hσ).1.ne_empty⟩
  right_inv S := by
    ext σ
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    rcases eq_or_ne σ ∅ with rfl | hne
    · simp [S.2.empty_mem]
    · simp [hne]

/-- **Definition 2.2** (`q-simplex`, `arxiv_copy.tex` lines 156–158):
An ambient `q`-simplex on vertex type `X` is a subset of `X` with `q + 1` elements. -/
abbrev Simplex (X : Type*) (q : ℕ) : Type _ :=
  {σ : Finset X // σ.card = q + 1}

/-- Predicate stating that `σ : Finset X` is a `q`-simplex belonging to `K`. -/
def IsQSimplex {X : Type*} (K : PreAbstractSimplicialComplex X) (q : ℕ) (σ : Finset X) : Prop :=
  σ ∈ K ∧ σ.card = q + 1

/-- Concrete producer: every singleton `{x}` in `⊤ : PreAbstractSimplicialComplex X` is a
`0`-simplex. -/
theorem isQSimplex_singleton_top {X : Type*} (x : X) :
    IsQSimplex (⊤ : PreAbstractSimplicialComplex X) 0 {x} :=
  ⟨Finset.singleton_nonempty x, Finset.card_singleton x⟩

theorem Simplex.nonempty {X : Type*} {q : ℕ} (σ : Simplex X q) : σ.1.Nonempty :=
  Finset.card_pos.mp (by omega)

/-- **Definition 2.3** (`Dimension of a simplex`, `arxiv_copy.tex` lines 162–164):
For a nonempty simplex `σ` with `q + 1` vertices, its dimension is `q = σ.card - 1`. -/
def simplexDim {X : Type*} (σ : Finset X) : ℕ :=
  σ.card - 1

theorem simplexDim_def {X : Type*} (σ : Finset X) : simplexDim σ = σ.card - 1 :=
  rfl

@[simp]
theorem simplexDim_coe {X : Type*} {q : ℕ} (σ : Simplex X q) : simplexDim σ.1 = q := by
  unfold simplexDim
  omega

theorem card_eq_simplexDim_add_one {X : Type*} {σ : Finset X} (hσ : σ.Nonempty) :
    σ.card = simplexDim σ + 1 := by
  have hpos : 0 < σ.card := Finset.card_pos.mpr hσ
  unfold simplexDim
  omega

/-- **Definition 2.4** (`Faces and cofaces`, `arxiv_copy.tex` lines 168–170):
In a simplicial complex `K`, `σ` is a face of `τ` (and `τ` is a coface of `σ`) when both belong
to `K` and `σ ⊆ τ`; strict containment `σ ⊂ τ` defines proper faces and cofaces. -/
def IsFace {X : Type*} (K : PreAbstractSimplicialComplex X) (σ τ : Finset X) : Prop :=
  σ ∈ K ∧ τ ∈ K ∧ σ ⊆ τ

/-- Dual relation of `IsFace`: `τ` is a coface of `σ` in `K`. -/
def IsCoface {X : Type*} (K : PreAbstractSimplicialComplex X) (τ σ : Finset X) : Prop :=
  IsFace K σ τ

/-- Proper face relation `σ ⊂ τ` in `K`. -/
def IsProperFace {X : Type*} (K : PreAbstractSimplicialComplex X) (σ τ : Finset X) : Prop :=
  σ ∈ K ∧ τ ∈ K ∧ σ ⊂ τ

/-- Proper coface relation `σ ⊂ τ` in `K`. -/
def IsProperCoface {X : Type*} (K : PreAbstractSimplicialComplex X) (τ σ : Finset X) : Prop :=
  IsProperFace K σ τ

/-- Concrete producer for `IsProperFace` on a pair of distinct vertices in `⊤`. -/
theorem isProperFace_singleton_pair_top {X : Type*} [DecidableEq X] {x y : X} (hxy : x ≠ y) :
    IsProperFace (⊤ : PreAbstractSimplicialComplex X) {x} {x, y} := by
  refine ⟨Finset.singleton_nonempty x, Finset.insert_nonempty x {y}, ?_⟩
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact Finset.mem_insert_self x {y}
  · intro heq
    have hy : y ∈ ({x} : Finset X) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    exact hxy (Finset.mem_singleton.mp hy).symm

theorem isFace_singleton_self_top {X : Type*} (x : X) :
    IsFace (⊤ : PreAbstractSimplicialComplex X) {x} {x} :=
  ⟨Finset.singleton_nonempty x, Finset.singleton_nonempty x, Subset.rfl⟩

theorem isCoface_singleton_self_top {X : Type*} (x : X) :
    IsCoface (⊤ : PreAbstractSimplicialComplex X) {x} {x} :=
  isFace_singleton_self_top x

theorem isProperCoface_pair_singleton_top {X : Type*} [DecidableEq X] {x y : X} (hxy : x ≠ y) :
    IsProperCoface (⊤ : PreAbstractSimplicialComplex X) {x, y} {x} :=
  isProperFace_singleton_pair_top hxy

/-- **Definition 2.5** (`Simplicial q-chain`, `arxiv_copy.tex` lines 177–183):
Ambient `ZMod 2` formal linear combinations of `q`-simplices on vertex set `X`. -/
abbrev Chain (X : Type*) (q : ℕ) : Type _ :=
  Simplex X q →₀ ZMod 2

/-- Basis generator `⟨σ⟩` in `Chain X q` associated with a `q`-simplex `σ`. -/
noncomputable def simplexChain {X : Type*} {q : ℕ} (σ : Simplex X q) : Chain X q :=
  Finsupp.single σ 1

theorem simplexChain_def {X : Type*} {q : ℕ} (σ : Simplex X q) :
    simplexChain σ = Finsupp.single σ 1 :=
  rfl

theorem simplexChain_apply_of_ne {X : Type*} {q : ℕ} {σ τ : Simplex X q} (h : σ ≠ τ) :
    simplexChain σ τ = 0 := by
  classical
  simp [simplexChain, h]

@[simp]
theorem simplexChain_apply_self {X : Type*} {q : ℕ} (σ : Simplex X q) :
    simplexChain σ σ = 1 := by
  classical
  simp [simplexChain]

/-- **Definition 2.6 & Remark 2.7** (`Chain group`, `arxiv_copy.tex` lines 187–193):
`C_q(K)` is the `ZMod 2`-vector space (submodule of `Chain X q`) spanned by all `q`-simplices
belonging to `K`. -/
noncomputable def chainGroup {X : Type*} (K : PreAbstractSimplicialComplex X) (q : ℕ) :
    Submodule (ZMod 2) (Chain X q) where
  carrier := {c : Chain X q | ∀ σ ∈ c.support, σ.1 ∈ K}
  add_mem' {a b} ha hb σ hσ := by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hσ) with hmem_a | hmem_b
    · exact ha σ hmem_a
    · exact hb σ hmem_b
  zero_mem' σ hσ := by simp at hσ
  smul_mem' _ {a} ha σ hσ := ha σ (Finsupp.support_smul hσ)

@[simp]
theorem mem_chainGroup_iff {X : Type*} {K : PreAbstractSimplicialComplex X} {q : ℕ}
    {c : Chain X q} :
    c ∈ chainGroup K q ↔ ∀ σ ∈ c.support, σ.1 ∈ K :=
  Iff.rfl

theorem simplexChain_mem_chainGroup {X : Type*} {K : PreAbstractSimplicialComplex X} {q : ℕ}
    (σ : Simplex X q) (hσ : σ.1 ∈ K) :
    simplexChain σ ∈ chainGroup K q := by
  intro τ hτ
  classical
  have hne : simplexChain σ τ ≠ 0 := Finsupp.mem_support_iff.mp hτ
  unfold simplexChain at hne
  rw [Finsupp.single_apply] at hne
  by_cases hts : σ = τ
  · subst hts
    exact hσ
  · simp [hts] at hne

theorem chainGroup_mono {X : Type*} {K L : PreAbstractSimplicialComplex X} (hKL : K ≤ L)
    (q : ℕ) :
    chainGroup K q ≤ chainGroup L q :=
  fun _ hc σ hσ => hKL (hc σ hσ)

@[simp]
theorem chainGroup_bot {X : Type*} (q : ℕ) :
    chainGroup (⊥ : PreAbstractSimplicialComplex X) q = ⊥ := by
  ext c
  simp only [mem_chainGroup_iff, Submodule.mem_bot]
  constructor
  · intro hc
    ext σ
    by_contra hne
    exact hc σ (Finsupp.mem_support_iff.mpr hne)
  · rintro rfl σ hσ
    simp at hσ

@[simp]
theorem chainGroup_top {X : Type*} (q : ℕ) :
    chainGroup (⊤ : PreAbstractSimplicialComplex X) q = ⊤ := by
  ext c
  simp only [mem_chainGroup_iff, Submodule.mem_top, iff_true]
  intro σ _
  exact σ.nonempty

/-- **Definition 2.6** (`C_{-1}(K) = Z_2`, `arxiv_copy.tex` line 188):
The degree-`(-1)` chain space is `ZMod 2`. -/
abbrev ChainNegOne : Type :=
  ZMod 2

/-- Erasing a vertex `v ∈ σ` from a `(q + 1)`-simplex yields a `q`-simplex. -/
def eraseVertex {X : Type*} [DecidableEq X] {q : ℕ} (σ : Simplex X (q + 1)) (v : X)
    (hv : v ∈ σ.1) : Simplex X q :=
  ⟨σ.1.erase v, by
    rw [Finset.card_erase_of_mem hv, σ.2]
    omega⟩

theorem eraseVertex_def {X : Type*} [DecidableEq X] {q : ℕ} (σ : Simplex X (q + 1)) (v : X)
    (hv : v ∈ σ.1) :
    (eraseVertex σ v hv).1 = σ.1.erase v :=
  rfl

/-- **Definition 2.8** (`∂_0^K : C_0(K) → C_{-1}(K) = Z_2`, `arxiv_copy.tex` lines 203–209):
Maps each `0`-simplex `⟨v_0⟩` to `1 : ZMod 2`, and linearly extends to `Chain X 0`. -/
noncomputable def boundaryZero (X : Type*) : Chain X 0 →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (fun _ : Simplex X 0 => (1 : ZMod 2))

@[simp]
theorem boundaryZero_simplexChain {X : Type*} (σ : Simplex X 0) :
    boundaryZero X (simplexChain σ) = 1 := by
  simp [boundaryZero, simplexChain]

/-- Parity property of `∂_0` (`arxiv_copy.tex` line 209): `∂_0` maps any `0`-chain `c` to the
parity `(c.support.card : ZMod 2)` of the number of `0`-simplices in `c`. -/
theorem boundaryZero_eq_support_card_cast {X : Type*} (c : Chain X 0) :
    boundaryZero X c = (c.support.card : ZMod 2) := by
  unfold boundaryZero
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have hterm : ∀ x ∈ c.support, c x • (1 : ZMod 2) = 1 := by
    intro x hx
    have hne : c x ≠ 0 := Finsupp.mem_support_iff.mp hx
    rcases zmod2_eq_zero_or_one (c x) with h0 | h1
    · exact False.elim (hne h0)
    · rw [h1, one_smul]
  rw [Finset.sum_congr rfl hterm]
  simp

/-- **Definition 2.8** (`∂_{q+1}^K : C_{q+1}(K) → C_q(K)`, `arxiv_copy.tex` lines 195–202):
Maps a `(q + 1)`-simplex `σ` to the `ZMod 2` sum of its `q`-faces `σ \ {v}` for `v ∈ σ`. -/
noncomputable def boundarySucc (X : Type*) [DecidableEq X] (q : ℕ) :
    Chain X (q + 1) →ₗ[ZMod 2] Chain X q :=
  Finsupp.linearCombination (ZMod 2) fun σ : Simplex X (q + 1) =>
    ∑ v ∈ σ.1.attach, simplexChain (eraseVertex σ v.1 v.2)

@[simp]
theorem boundarySucc_simplexChain {X : Type*} [DecidableEq X] {q : ℕ} (σ : Simplex X (q + 1)) :
    boundarySucc X q (simplexChain σ) =
      ∑ v ∈ σ.1.attach, simplexChain (eraseVertex σ v.1 v.2) := by
  simp [boundarySucc, simplexChain]

/-- Coefficient of a `q`-simplex `τ` in `∂_{q+1}(⟨σ⟩)`: equals `1` if `τ ⊆ σ`, else `0`. -/
theorem boundarySucc_simplexChain_apply {X : Type*} [DecidableEq X] {q : ℕ}
    (σ : Simplex X (q + 1)) (τ : Simplex X q) :
    boundarySucc X q (simplexChain σ) τ = if τ.1 ⊆ σ.1 then 1 else 0 := by
  rw [boundarySucc_simplexChain, finset_sum_finsupp_apply]
  split_ifs with hsub
  · have hdiff_card : (σ.1 \ τ.1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, σ.2, τ.2]
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff_card
    have hw_mem_sdiff : w ∈ σ.1 \ τ.1 := hw ▸ Finset.mem_singleton_self w
    have hwσ : w ∈ σ.1 := (Finset.mem_sdiff.mp hw_mem_sdiff).1
    have hwτ : w ∉ τ.1 := (Finset.mem_sdiff.mp hw_mem_sdiff).2
    have herase_w : eraseVertex σ w hwσ = τ := by
      apply Subtype.ext
      ext u
      simp only [eraseVertex, Finset.mem_erase]
      constructor
      · rintro ⟨huw, huσ⟩
        by_contra huτ
        have husdiff : u ∈ σ.1 \ τ.1 := Finset.mem_sdiff.mpr ⟨huσ, huτ⟩
        rw [hw, Finset.mem_singleton] at husdiff
        exact huw husdiff
      · intro huτ
        exact ⟨fun huw => hwτ (huw ▸ huτ), hsub huτ⟩
    rw [Finset.sum_eq_single ⟨w, hwσ⟩]
    · rw [herase_w]
      exact simplexChain_apply_self τ
    · intro b _ hbw
      unfold simplexChain
      rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
      intro hbeq
      apply False.elim (hbw ?_)
      apply Subtype.ext
      have hnb : b.1 ∉ τ.1 := by
        rw [← hbeq]
        simp [eraseVertex]
      have hbsdiff : b.1 ∈ σ.1 \ τ.1 := Finset.mem_sdiff.mpr ⟨b.2, hnb⟩
      rw [hw, Finset.mem_singleton] at hbsdiff
      exact hbsdiff
    · intro habs
      exact False.elim (habs (Finset.mem_attach σ.1 ⟨w, hwσ⟩))
  · apply Finset.sum_eq_zero
    intro b _
    unfold simplexChain
    rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
    intro hbeq
    apply False.elim (hsub ?_)
    rw [← hbeq]
    exact Finset.erase_subset b.1 σ.1

/-- Over `ZMod 2`, any self-sum `x + x = 0`. -/
theorem zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [h1]
    _ = 0 := zero_smul (ZMod 2) x

/-- In a `ZMod 2`-module, subtraction equals addition. -/
theorem zmod2_sub_eq_add {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  have hneg : -y = y := (eq_neg_iff_add_eq_zero.mpr (zmod2_add_self y)).symm
  rw [sub_eq_add_neg, hneg]

/-- Fundamental identity `∂_0 ∘ ∂_1 = 0` over `ZMod 2`. -/
theorem boundaryZero_comp_boundarySucc_zero (X : Type*) [DecidableEq X] :
    (boundaryZero X).comp (boundarySucc X 0) = 0 := by
  apply Finsupp.lhom_ext
  intro σ r
  rcases zmod2_eq_zero_or_one r with rfl | rfl
  · simp
  · change boundaryZero X (boundarySucc X 0 (simplexChain σ)) = 0
    rw [boundarySucc_simplexChain, map_sum]
    have h1 : ∀ v ∈ σ.1.attach, boundaryZero X (simplexChain (eraseVertex σ v.1 v.2)) = 1 :=
      fun v _ => boundaryZero_simplexChain _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_attach, σ.2]
    decide

/-- Fundamental identity `∂_{q+1} ∘ ∂_{q+2} = 0` over `ZMod 2`. -/
theorem boundarySucc_comp_boundarySucc (X : Type*) [DecidableEq X] (q : ℕ) :
    (boundarySucc X q).comp (boundarySucc X (q + 1)) = 0 := by
  apply Finsupp.lhom_ext
  intro σ r
  rcases zmod2_eq_zero_or_one r with rfl | rfl
  · simp
  · ext ρ
    change boundarySucc X q (boundarySucc X (q + 1) (simplexChain σ)) ρ = 0
    rw [boundarySucc_simplexChain, map_sum, finset_sum_finsupp_apply]
    have hterm :
        ∀ v : {x // x ∈ σ.1},
          boundarySucc X q (simplexChain (eraseVertex σ v.1 v.2)) ρ =
            if ρ.1 ⊆ σ.1 ∧ v.1 ∈ σ.1 \ ρ.1 then 1 else 0 := by
      intro v
      rw [boundarySucc_simplexChain_apply]
      congr 1
      apply propext
      change ρ.1 ⊆ σ.1.erase v.1 ↔ ρ.1 ⊆ σ.1 ∧ v.1 ∈ σ.1 \ ρ.1
      rw [Finset.subset_erase, Finset.mem_sdiff]
      exact ⟨fun ⟨hsub, hnv⟩ => ⟨hsub, v.2, hnv⟩, fun ⟨hsub, _, hnv⟩ => ⟨hsub, hnv⟩⟩
    have hsum :
        (∑ v ∈ σ.1.attach, boundarySucc X q (simplexChain (eraseVertex σ v.1 v.2)) ρ) =
          ∑ v ∈ σ.1.attach, if ρ.1 ⊆ σ.1 ∧ v.1 ∈ σ.1 \ ρ.1 then (1 : ZMod 2) else 0 :=
      Finset.sum_congr rfl fun v _ => hterm v
    rw [hsum]
    by_cases hsub : ρ.1 ⊆ σ.1
    · simp only [hsub, true_and, Finset.sum_boole]
      have hcard :
          ({v ∈ σ.1.attach | v.1 ∈ σ.1 \ ρ.1}).card = (σ.1 \ ρ.1).card := by
        apply Finset.card_bij (fun v _ => v.1)
        · intro v hv
          exact (Finset.mem_filter.mp hv).2
        · intro v₁ _ v₂ _ h
          exact Subtype.ext h
        · intro w hw
          have hwσ : w ∈ σ.1 := (Finset.mem_sdiff.mp hw).1
          exact ⟨⟨w, hwσ⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hw⟩, rfl⟩
      rw [hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, σ.2, ρ.2]
      have hdiff : q + 1 + 1 + 1 - (q + 1) = 2 := by omega
      rw [hdiff]
      decide
    · simp [hsub]

@[simp]
theorem boundaryZero_boundarySucc_apply {X : Type*} [DecidableEq X] (c : Chain X 1) :
    boundaryZero X (boundarySucc X 0 c) = 0 := by
  have h := LinearMap.congr_fun (boundaryZero_comp_boundarySucc_zero X) c
  simpa using h

@[simp]
theorem boundarySucc_boundarySucc_apply {X : Type*} [DecidableEq X] (q : ℕ)
    (c : Chain X (q + 2)) :
    boundarySucc X q (boundarySucc X (q + 1) c) = 0 := by
  have h := LinearMap.congr_fun (boundarySucc_comp_boundarySucc X q) c
  simpa using h

/-- Downward closure of `K` ensures `∂_{q+1}` maps `C_{q+1}(K)` into `C_q(K)`. -/
theorem boundarySucc_mem_chainGroup {X : Type*} [DecidableEq X]
    {K : PreAbstractSimplicialComplex X} {q : ℕ} {c : Chain X (q + 1)}
    (hc : c ∈ chainGroup K (q + 1)) :
    boundarySucc X q c ∈ chainGroup K q := by
  unfold boundarySucc
  rw [Finsupp.linearCombination_apply]
  refine Submodule.sum_mem (chainGroup K q) ?_
  intro σ hσ
  refine Submodule.smul_mem (chainGroup K q) (c σ) ?_
  refine Submodule.sum_mem (chainGroup K q) ?_
  intro v _
  apply simplexChain_mem_chainGroup
  exact (K.isRelLowerSet_faces (hc σ hσ)).2 (Finset.erase_subset v.1 σ.1)
    (eraseVertex σ v.1 v.2).nonempty

/-- Ambient kernel `ker(∂_q)` in `Chain X q` (`ker(∂_0)` at `q = 0`, `ker(∂_{n+1})` above). -/
noncomputable def boundaryKer (X : Type*) [DecidableEq X] :
    (q : ℕ) → Submodule (ZMod 2) (Chain X q)
  | 0 => LinearMap.ker (boundaryZero X)
  | q + 1 => LinearMap.ker (boundarySucc X q)

@[simp]
theorem mem_boundaryKer_zero_iff {X : Type*} [DecidableEq X] {c : Chain X 0} :
    c ∈ boundaryKer X 0 ↔ boundaryZero X c = 0 :=
  Iff.rfl

@[simp]
theorem mem_boundaryKer_succ_iff {X : Type*} [DecidableEq X] {q : ℕ} {c : Chain X (q + 1)} :
    c ∈ boundaryKer X (q + 1) ↔ boundarySucc X q c = 0 :=
  Iff.rfl

theorem boundarySucc_mem_boundaryKer {X : Type*} [DecidableEq X] (q : ℕ)
    (c : Chain X (q + 1)) :
    boundarySucc X q c ∈ boundaryKer X q := by
  cases q with
  | zero => exact boundaryZero_boundarySucc_apply c
  | succ n => exact boundarySucc_boundarySucc_apply n c

/-- **Definition 2.9** (`q-cycles`, `arxiv_copy.tex` lines 212–214):
`Z_q(K) = ker(∂_q^K)` as a submodule of `Chain X q`. -/
noncomputable def cycles {X : Type*} [DecidableEq X] (K : PreAbstractSimplicialComplex X)
    (q : ℕ) : Submodule (ZMod 2) (Chain X q) :=
  chainGroup K q ⊓ boundaryKer X q

theorem cycles_def {X : Type*} [DecidableEq X] (K : PreAbstractSimplicialComplex X) (q : ℕ) :
    cycles K q = chainGroup K q ⊓ boundaryKer X q :=
  rfl

@[simp]
theorem mem_cycles_iff {X : Type*} [DecidableEq X] {K : PreAbstractSimplicialComplex X} {q : ℕ}
    {c : Chain X q} :
    c ∈ cycles K q ↔ c ∈ chainGroup K q ∧ c ∈ boundaryKer X q :=
  Iff.rfl

/-- **Definition 2.10** (`q-boundaries`, `arxiv_copy.tex` lines 216–218):
`B_q(K) = im(∂_{q+1}^K)` as a submodule of `Chain X q`. -/
noncomputable def boundaries {X : Type*} [DecidableEq X] (K : PreAbstractSimplicialComplex X)
    (q : ℕ) : Submodule (ZMod 2) (Chain X q) :=
  (chainGroup K (q + 1)).map (boundarySucc X q)

theorem boundaries_def {X : Type*} [DecidableEq X] (K : PreAbstractSimplicialComplex X) (q : ℕ) :
    boundaries K q = (chainGroup K (q + 1)).map (boundarySucc X q) :=
  rfl

@[simp]
theorem mem_boundaries_iff {X : Type*} [DecidableEq X] {K : PreAbstractSimplicialComplex X} {q : ℕ}
    {c : Chain X q} :
    c ∈ boundaries K q ↔ ∃ d ∈ chainGroup K (q + 1), boundarySucc X q d = c :=
  Submodule.mem_map

/-- **Lemma 2.11** (`\label{boundary-of-boundary}`, `arxiv_copy.tex` lines 222–225):
For any simplicial complex `K` and degree `q`, `B_q(K) ⊆ Z_q(K)`. -/
theorem boundaries_le_cycles {X : Type*} [DecidableEq X] (K : PreAbstractSimplicialComplex X)
    (q : ℕ) :
    boundaries K q ≤ cycles K q := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_map.mp hc
  exact ⟨boundarySucc_mem_chainGroup hd, boundarySucc_mem_boundaryKer q d⟩

theorem cycles_mono {X : Type*} [DecidableEq X] {K L : PreAbstractSimplicialComplex X}
    (hKL : K ≤ L) (q : ℕ) :
    cycles K q ≤ cycles L q :=
  inf_le_inf_right _ (chainGroup_mono hKL q)

theorem boundaries_mono {X : Type*} [DecidableEq X] {K L : PreAbstractSimplicialComplex X}
    (hKL : K ≤ L) (q : ℕ) :
    boundaries K q ≤ boundaries L q :=
  Submodule.map_mono (chainGroup_mono hKL (q + 1))

/-- Subquotient `Z ⧸ (B ∩ Z)` of submodules inside an ambient `ZMod 2`-module `M`, used uniformly
for simplicial homology `H_q(K)` and Morse critical homology `H_q(Crit_*(K, μ))`. -/
abbrev homologySubquotient {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (Z B : Submodule (ZMod 2) M) : Type _ :=
  ↥Z ⧸ B.comap Z.subtype

/-- **Definition 2.12** (`Homology groups of a simplicial complex`, `arxiv_copy.tex` lines 227–229):
`H_q(K) = Z_q(K) / B_q(K)`. -/
abbrev homology {X : Type*} [DecidableEq X] (K : PreAbstractSimplicialComplex X) (q : ℕ) :
    Type _ :=
  homologySubquotient (cycles K q) (boundaries K q)

/-- Coset representative `[γ] = γ + B_q(K) ∈ H_q(K)` associated with a `q`-cycle `γ ∈ Z_q(K)`. -/
noncomputable def homologyMk {X : Type*} [DecidableEq X] {K : PreAbstractSimplicialComplex X}
    {q : ℕ} (γ : Chain X q) (hγ : γ ∈ cycles K q) : homology K q :=
  Submodule.Quotient.mk ⟨γ, hγ⟩

theorem homologyMk_eq_zero_iff {X : Type*} [DecidableEq X] {K : PreAbstractSimplicialComplex X}
    {q : ℕ} (γ : Chain X q) (hγ : γ ∈ cycles K q) :
    homologyMk γ hγ = 0 ↔ γ ∈ boundaries K q := by
  unfold homologyMk
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  rfl

theorem homologyMk_eq_iff {X : Type*} [DecidableEq X] {K : PreAbstractSimplicialComplex X}
    {q : ℕ} {γ₁ γ₂ : Chain X q} (hγ₁ : γ₁ ∈ cycles K q) (hγ₂ : γ₂ ∈ cycles K q) :
    homologyMk γ₁ hγ₁ = homologyMk γ₂ hγ₂ ↔ γ₁ + γ₂ ∈ boundaries K q := by
  rw [← sub_eq_zero]
  have hsub : homologyMk γ₁ hγ₁ - homologyMk γ₂ hγ₂ =
      homologyMk (γ₁ - γ₂) (Submodule.sub_mem (cycles K q) hγ₁ hγ₂) := rfl
  rw [hsub, homologyMk_eq_zero_iff, zmod2_sub_eq_add]

/-- Functorial linear map on subquotients induced by `Z₁ ≤ Z₂` and `B₁ ≤ B₂`. -/
noncomputable def subquotientMap {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {Z₁ B₁ Z₂ B₂ : Submodule (ZMod 2) M} (hZ : Z₁ ≤ Z₂) (hB : B₁ ≤ B₂) :
    homologySubquotient Z₁ B₁ →ₗ[ZMod 2] homologySubquotient Z₂ B₂ :=
  Submodule.mapQ (B₁.comap Z₁.subtype) (B₂.comap Z₂.subtype) (Submodule.inclusion hZ)
    (fun _ hx => hB hx)

/-- Linear homomorphism `f : H_q(K) →ₗ[ZMod 2] H_q(L)` induced by an inclusion `K ≤ L`
(`arxiv_copy.tex` line 254). -/
noncomputable def inducedHomologyMap {X : Type*} [DecidableEq X]
    {K L : PreAbstractSimplicialComplex X} (hKL : K ≤ L) (q : ℕ) :
    homology K q →ₗ[ZMod 2] homology L q :=
  subquotientMap (cycles_mono hKL q) (boundaries_mono hKL q)

@[simp]
theorem inducedHomologyMap_mk {X : Type*} [DecidableEq X]
    {K L : PreAbstractSimplicialComplex X} (hKL : K ≤ L) {q : ℕ}
    (γ : Chain X q) (hγ : γ ∈ cycles K q) :
    inducedHomologyMap hKL q (homologyMk γ hγ) = homologyMk γ (cycles_mono hKL q hγ) :=
  rfl

@[simp]
theorem inducedHomologyMap_refl {X : Type*} [DecidableEq X]
    (K : PreAbstractSimplicialComplex X) (q : ℕ) :
    inducedHomologyMap (le_refl K) q = LinearMap.id := by
  ext ⟨c, hc⟩
  rfl

theorem inducedHomologyMap_comp {X : Type*} [DecidableEq X]
    {K L M : PreAbstractSimplicialComplex X} (hKL : K ≤ L) (hLM : L ≤ M) (q : ℕ) :
    (inducedHomologyMap hLM q).comp (inducedHomologyMap hKL q) =
      inducedHomologyMap (le_trans hKL hLM) q := by
  ext ⟨c, hc⟩
  rfl

@[simp]
theorem homology_bot_subsingleton {X : Type*} [DecidableEq X] (q : ℕ) :
    Subsingleton (homology (⊥ : PreAbstractSimplicialComplex X) q) := by
  refine Subsingleton.intro fun a b => ?_
  rcases Quotient.exists_rep a with ⟨⟨ca, hca⟩, rfl⟩
  rcases Quotient.exists_rep b with ⟨⟨cb, hcb⟩, rfl⟩
  have ha0 : ca = 0 := by
    have h1 : ca ∈ chainGroup (⊥ : PreAbstractSimplicialComplex X) q := hca.1
    rw [chainGroup_bot] at h1
    exact Submodule.mem_bot _ |>.mp h1
  have hb0 : cb = 0 := by
    have h1 : cb ∈ chainGroup (⊥ : PreAbstractSimplicialComplex X) q := hcb.1
    rw [chainGroup_bot] at h1
    exact Submodule.mem_bot _ |>.mp h1
  have hsub : (⟨ca, hca⟩ : ↥(cycles (⊥ : PreAbstractSimplicialComplex X) q)) = ⟨cb, hcb⟩ :=
    Subtype.ext (ha0.trans hb0.symm)
  exact congrArg Submodule.Quotient.mk hsub

/-- Cone operator `v * - : Chain X q →ₗ[ZMod 2] Chain X (q + 1)` inserting vertex `v₀` when not
already present; used to show that `⊤ : PreAbstractSimplicialComplex X` is acyclic in all positive
degrees (so all degree-`q` homology classes eventually die). -/
noncomputable def coneOperator {X : Type*} [DecidableEq X] (v₀ : X) (q : ℕ) :
    Chain X q →ₗ[ZMod 2] Chain X (q + 1) :=
  Finsupp.linearCombination (ZMod 2) fun σ : Simplex X q =>
    if hv : v₀ ∈ σ.1 then 0
    else simplexChain ⟨insert v₀ σ.1, by rw [Finset.card_insert_of_notMem hv, σ.2]⟩

theorem coneOperator_simplexChain {X : Type*} [DecidableEq X] (v₀ : X) {q : ℕ}
    (σ : Simplex X q) :
    coneOperator v₀ q (simplexChain σ) =
      if hv : v₀ ∈ σ.1 then 0
      else simplexChain ⟨insert v₀ σ.1, by rw [Finset.card_insert_of_notMem hv, σ.2]⟩ := by
  simp [coneOperator, simplexChain]

/-- Homotopy identity `∂_{n+2}(cone v₀ c) + cone v₀ (∂_{n+1} c) = c`. -/
theorem boundarySucc_cone_add_cone_boundarySucc {X : Type*} [DecidableEq X] (v₀ : X) (n : ℕ)
    (c : Chain X (n + 1)) :
    boundarySucc X (n + 1) (coneOperator v₀ (n + 1) c) +
      coneOperator v₀ n (boundarySucc X n c) = c := by
  have hlin :
      (boundarySucc X (n + 1)).comp (coneOperator v₀ (n + 1)) +
        (coneOperator v₀ n).comp (boundarySucc X n) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro σ r
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · simp
    · change boundarySucc X (n + 1) (coneOperator v₀ (n + 1) (simplexChain σ)) +
          coneOperator v₀ n (boundarySucc X n (simplexChain σ)) = simplexChain σ
      rw [coneOperator_simplexChain]
      by_cases hv : v₀ ∈ σ.1
      · simp only [hv, ↓reduceDIte, map_zero, zero_add]
        rw [boundarySucc_simplexChain, map_sum]
        rw [Finset.sum_eq_single ⟨v₀, hv⟩]
        · rw [coneOperator_simplexChain]
          have hnot : v₀ ∉ (eraseVertex σ v₀ hv).1 := by simp [eraseVertex]
          simp only [hnot, ↓reduceDIte]
          congr 1
          apply Subtype.ext
          exact Finset.insert_erase hv
        · intro b _ hbv
          rw [coneOperator_simplexChain]
          have hmem : v₀ ∈ (eraseVertex σ b.1 b.2).1 := by
            simp only [eraseVertex, Finset.mem_erase]
            exact ⟨fun h => hbv (Subtype.ext h.symm), hv⟩
          simp [hmem]
        · intro habs
          exact False.elim (habs (Finset.mem_attach _ ⟨v₀, hv⟩))
      · simp only [hv, ↓reduceDIte]
        let τ : Simplex X (n + 2) :=
          ⟨insert v₀ σ.1, by rw [Finset.card_insert_of_notMem hv, σ.2]⟩
        change boundarySucc X (n + 1) (simplexChain τ) +
            coneOperator v₀ n (boundarySucc X n (simplexChain σ)) = simplexChain σ
        ext ρ
        rw [Finsupp.add_apply, boundarySucc_simplexChain_apply]
        rw [boundarySucc_simplexChain, map_sum, finset_sum_finsupp_apply]
        by_cases hρσ : ρ = σ
        · subst hρσ
          have hsub : ρ.1 ⊆ τ.1 := Finset.subset_insert v₀ ρ.1
          simp only [hsub, ↓reduceIte]
          have hzero :
              (∑ x ∈ ρ.1.attach,
                coneOperator v₀ n (simplexChain (eraseVertex ρ x.1 x.2)) ρ) = 0 := by
            apply Finset.sum_eq_zero
            intro x _
            rw [coneOperator_simplexChain]
            have hnot : v₀ ∉ (eraseVertex ρ x.1 x.2).1 := by simp [eraseVertex, hv]
            simp only [hnot, ↓reduceDIte, simplexChain, Finsupp.single_apply]
            rw [ite_eq_right_iff]
            intro heq
            have hvmem : v₀ ∈ ρ.1 := by
              rw [← congrArg Subtype.val heq]
              exact Finset.mem_insert_self v₀ _
            exact False.elim (hv hvmem)
          rw [hzero, add_zero]
          simp [simplexChain]
        · have hsingle : (simplexChain σ : Chain X (n + 1)) ρ = 0 := by
            simp [simplexChain, Ne.symm hρσ]
          rw [hsingle]
          by_cases hsub : ρ.1 ⊆ τ.1
          · simp only [hsub, ↓reduceIte]
            have hvρ : v₀ ∈ ρ.1 := by
              by_contra hnv
              have hsubσ : ρ.1 ⊆ σ.1 := by
                intro u hu
                rcases Finset.mem_insert.mp (hsub hu) with rfl | huσ
                · exact False.elim (hnv hu)
                · exact huσ
              have heq_fin : ρ.1 = σ.1 :=
                Finset.eq_of_subset_of_card_le hsubσ (by rw [ρ.2, σ.2])
              exact hρσ (Subtype.ext heq_fin)
            have hsub_er : ρ.1.erase v₀ ⊆ σ.1 := by
              intro u hu
              rcases Finset.mem_erase.mp hu with ⟨huv, huρ⟩
              rcases Finset.mem_insert.mp (hsub huρ) with rfl | huσ
              · exact False.elim (huv rfl)
              · exact huσ
            have hdiff_card : (σ.1 \ (ρ.1.erase v₀)).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_er,
                Finset.card_erase_of_mem hvρ, σ.2, ρ.2]
              omega
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff_card
            have hwsdiff : w ∈ σ.1 \ (ρ.1.erase v₀) := hw ▸ Finset.mem_singleton_self w
            have hwσ : w ∈ σ.1 := (Finset.mem_sdiff.mp hwsdiff).1
            have hw_not_er : w ∉ ρ.1.erase v₀ := (Finset.mem_sdiff.mp hwsdiff).2
            have herase_eq : σ.1.erase w = ρ.1.erase v₀ := by
              ext u
              simp only [Finset.mem_erase]
              constructor
              · rintro ⟨huw, huσ⟩
                by_contra hnot
                have husdiff : u ∈ σ.1 \ (ρ.1.erase v₀) :=
                  Finset.mem_sdiff.mpr ⟨huσ, by simpa [Finset.mem_erase] using hnot⟩
                rw [hw, Finset.mem_singleton] at husdiff
                exact huw husdiff
              · rintro ⟨huv, huρ⟩
                refine ⟨?_, ?_⟩
                · intro huw
                  exact hw_not_er (huw ▸ Finset.mem_erase.mpr ⟨huv, huρ⟩)
                · rcases Finset.mem_insert.mp (hsub huρ) with rfl | huσ
                  · exact False.elim (huv rfl)
                  · exact huσ
            rw [Finset.sum_eq_single ⟨w, hwσ⟩]
            · rw [coneOperator_simplexChain]
              have hnot : v₀ ∉ (eraseVertex σ w hwσ).1 := by simp [eraseVertex, hv]
              simp only [hnot, ↓reduceDIte, simplexChain, Finsupp.single_apply]
              have heq_sub :
                  (⟨insert v₀ (eraseVertex σ w hwσ).1,
                      by rw [Finset.card_insert_of_notMem hnot, (eraseVertex σ w hwσ).2]⟩ :
                    Simplex X (n + 1)) = ρ := by
                apply Subtype.ext
                change insert v₀ (σ.1.erase w) = ρ.1
                rw [herase_eq, Finset.insert_erase hvρ]
              simp only [heq_sub, ↓reduceIte]
              exact zmod2_add_self (1 : ZMod 2)
            · intro b _ hbw
              rw [coneOperator_simplexChain]
              have hnot : v₀ ∉ (eraseVertex σ b.1 b.2).1 := by simp [eraseVertex, hv]
              simp only [hnot, ↓reduceDIte, simplexChain, Finsupp.single_apply, ite_eq_right_iff]
              intro heq
              apply False.elim (hbw ?_)
              apply Subtype.ext
              have hb_not_ρ : b.1 ∉ ρ.1.erase v₀ := by
                have hval : insert v₀ (σ.1.erase b.1) = ρ.1 := congrArg Subtype.val heq
                rw [← hval]
                simp
              have hbsdiff : b.1 ∈ σ.1 \ (ρ.1.erase v₀) := Finset.mem_sdiff.mpr ⟨b.2, hb_not_ρ⟩
              rw [hw, Finset.mem_singleton] at hbsdiff
              exact hbsdiff
            · intro habs
              exact False.elim (habs (Finset.mem_attach _ ⟨w, hwσ⟩))
          · simp only [hsub, ↓reduceIte, zero_add]
            apply Finset.sum_eq_zero
            intro x _
            rw [coneOperator_simplexChain]
            have hnot : v₀ ∉ (eraseVertex σ x.1 x.2).1 := by simp [eraseVertex, hv]
            simp only [hnot, ↓reduceDIte, simplexChain, Finsupp.single_apply, ite_eq_right_iff]
            intro heq
            apply False.elim (hsub ?_)
            rw [← congrArg Subtype.val heq]
            exact Finset.insert_subset_insert v₀ (Finset.erase_subset x.1 σ.1)
  have happ := LinearMap.congr_fun hlin c
  simpa using happ

/-- Every cycle in `⊤ : PreAbstractSimplicialComplex X` of positive degree `q = n + 1` is a
boundary. -/
theorem cycles_top_eq_boundaries_top {X : Type*} [DecidableEq X] (n : ℕ) :
    cycles (⊤ : PreAbstractSimplicialComplex X) (n + 1) =
      boundaries (⊤ : PreAbstractSimplicialComplex X) (n + 1) := by
  apply le_antisymm
  · intro c hc
    by_cases hX : Nonempty X
    · obtain ⟨v₀⟩ := hX
      rw [mem_boundaries_iff]
      refine ⟨coneOperator v₀ (n + 1) c, by simp, ?_⟩
      have h := boundarySucc_cone_add_cone_boundarySucc v₀ n c
      have hc0 : boundarySucc X n c = 0 := hc.2
      rw [hc0, map_zero, add_zero] at h
      exact h
    · have hc0 : c = 0 := by
        ext σ
        obtain ⟨x, _⟩ := σ.nonempty
        exact False.elim (hX ⟨x⟩)
      rw [hc0]
      exact Submodule.zero_mem _
  · exact boundaries_le_cycles ⊤ (n + 1)

/-- The full simplex complex `⊤` has trivial homology in all positive degrees `q > 0`. -/
theorem homology_top_subsingleton {X : Type*} [DecidableEq X] {q : ℕ} (hq : 0 < q) :
    Subsingleton (homology (⊤ : PreAbstractSimplicialComplex X) q) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  refine Subsingleton.intro fun a b => ?_
  rcases Quotient.exists_rep a with ⟨⟨ca, hca⟩, rfl⟩
  rcases Quotient.exists_rep b with ⟨⟨cb, hcb⟩, rfl⟩
  have hmem_a : ca ∈ boundaries (⊤ : PreAbstractSimplicialComplex X) (n + 1) := by
    rw [← cycles_top_eq_boundaries_top (X := X) n]
    exact hca
  have hmem_b : cb ∈ boundaries (⊤ : PreAbstractSimplicialComplex X) (n + 1) := by
    rw [← cycles_top_eq_boundaries_top (X := X) n]
    exact hcb
  have ha0 : homologyMk ca hca = 0 := (homologyMk_eq_zero_iff ca hca).mpr hmem_a
  have hb0 : homologyMk cb hcb = 0 := (homologyMk_eq_zero_iff cb hcb).mpr hmem_b
  exact ha0.trans hb0.symm

end Papers.arxiv_2412_07805
