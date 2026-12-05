module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Fuidio, Eduardo Canale, Rafael
   Sotelo, "QUBO formulation for the Snake-in-the-box and Coil-in-the-box problems",
   arXiv:2409.04476, https://arxiv.org/abs/2409.04476v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Assignments, Partial Isomorphisms, and QUBO Penalties for Induced Subgraphs

Core definitions, canonical partial-isomorphism extractions, penalty functions (`hoTerm`,
`haInduced`, `haMcis`, `hbTerm`, `hbOrderedTerm`), integrality lemmas, and QUBO objectives
(`quboInduced`, `quboMcis`, `IsMcisMin`) for the Induced Sub-graph and Maximum Common Induced
Sub-graph (MCIS) formulations from Fuidio, Canale, and Sotelo, *"QUBO formulation for the
Snake-in-the-box and Coil-in-the-box problems"*, `arXiv:2409.04476v1`.

## Main declarations

- **Binary assignments and partial induced isomorphisms**:
  `phiRel`, `phiRel_def`, `phiRel_iff`, `domSet`, `domSet_def`, `mem_domSet`, `ranSet`,
  `ranSet_def`, `mem_ranSet`, `domFinset`, `domFinset_def`, `mem_domFinset`, `coe_domFinset`,
  `ncard_domSet_eq_card_domFinset`, `ranFinset`, `ranFinset_def`, `mem_ranFinset`,
  `coe_ranFinset`, `ncard_ranSet_eq_card_ranFinset`, `IsInducedPartialIso`,
  `isInducedPartialIso_def`, `isInducedPartialIso_iff`, `IsInducedPartialIso.right_unique`,
  `IsInducedPartialIso.left_unique`, `IsInducedPartialIso.adj_iff`, `partialIsoEmbedding`,
  `partialIsoEmbedding_apply_eq_iff`, `partialIsoEmbedding_mem_ranSet`, `partialIsoEquiv`,
  `partialIsoEquiv_apply_coe_eq_iff`, `IsInducedPartialIso.nonempty_iso`,
  `IsInducedPartialIso.card_domFinset_eq_card_ranFinset`, `IsTotalInducedEmbedding`,
  `isTotalInducedEmbedding_def`, `isTotalInducedEmbedding_iff`, `totalEmbedding`,
  `totalEmbedding_apply_eq_iff`, `isoIndX`, `isoIndX_def`, `isoIndP`, `isoIndP_def`, `isoIndS`,
  `isoIndS_def`, `isoIndX_eq_one_iff`, `isoIndP_apply`, `isoIndS_apply`,
  `isBinaryMatrix_isoIndX`, `isBinaryVec_isoIndP`, `isBinaryVec_isoIndS`, `domSet_isoIndX`,
  `ranSet_isoIndX`, `isInducedPartialIso_isoIndX`, `embeddingToInduceIso`,
  `embeddingToInduceIso_apply`.
- **Penalty terms and QUBO formulations**:
  `hoTerm`, `hoTerm_def`, `hoTerm_apply`, `haInduced`, `haInduced_def`, `haInduced_apply`,
  `haMcis`, `haMcis_def`, `haMcis_apply`, `haInduced_eq_haMcis_one`, `hbComplPairSum`,
  `hbComplPairSum_def`, `hbComplPairSum_symm`, `hbAdjPairSum`, `hbAdjPairSum_def`,
  `hbAdjPairSum_symm`, `hbTerm`, `hbTerm_def`, `hbOrderedTerm`, `hbOrderedTerm_def`,
  `hbTerm_mul_two_eq_ordered_sum`, `haMcis_nonneg`, `haInduced_nonneg`, `hbTerm_mono`,
  `hbTerm_zero`, `hbTerm_nonneg_of_nonneg`, `hbTerm_nonneg`, `exists_nat_hbTerm`,
  `exists_nat_haMcis`, `quboInduced`, `quboInduced_def`, `quboInduced_apply`,
  `quboInduced_nonneg`, `quboMcis`, `quboMcis_def`, `quboMcis_apply`, `IsMcisMin`,
  `isMcisMin_def`, `isMcisMin_iff`.

## Source correspondence

- Section II (lines 119–122): induced subgraphs `G₁.induce A` and graph isomorphisms `≃g`.
- Section III-A:
  `haInduced`, `hbTerm`, `quboInduced`, and `phiRel`.
- Section III-B:
  `hoTerm`, `haMcis`, `quboMcis`, `domSet`, and `ranSet`.
-/

public section

namespace Papers.arxiv_2409_04476

open PaperLib

/-! ### Section 1: Binary Assignments and Partial Induced Isomorphisms -/

section BinaryAndPartialIso

variable {V₁ V₂ : Type*}

/-- The vertex-correspondence relation `\phi = \{(u, i) \in V_1 \times V_2 \mid x_{u, i} = 1\}`
associated with an assignment `x`. -/
def phiRel (x : V₁ → V₂ → ℝ) (u : V₁) (i : V₂) : Prop := x u i = 1
lemma phiRel_def (x : V₁ → V₂ → ℝ) (u : V₁) (i : V₂) : phiRel x u i = (x u i = 1) := by rfl
@[simp, grind =] lemma phiRel_iff (x : V₁ → V₂ → ℝ) (u : V₁) (i : V₂) :
    phiRel x u i ↔ x u i = 1 := Iff.rfl

/-- Active domain set `A_x = \{u \in V_1 \mid \exists i \in V_2, x_{u, i} = 1\}`. -/
def domSet (x : V₁ → V₂ → ℝ) : Set V₁ := {u | ∃ i, x u i = 1}
lemma domSet_def (x : V₁ → V₂ → ℝ) : domSet x = {u | ∃ i, x u i = 1} := by rfl
@[simp, grind =] lemma mem_domSet {x : V₁ → V₂ → ℝ} {u : V₁} :
    u ∈ domSet x ↔ ∃ i, x u i = 1 := Iff.rfl

/-- Active image set `B_x = \{i \in V_2 \mid \exists u \in V_1, x_{u, i} = 1\}`. -/
def ranSet (x : V₁ → V₂ → ℝ) : Set V₂ := {i | ∃ u, x u i = 1}
lemma ranSet_def (x : V₁ → V₂ → ℝ) : ranSet x = {i | ∃ u, x u i = 1} := by rfl
@[simp, grind =] lemma mem_ranSet {x : V₁ → V₂ → ℝ} {i : V₂} :
    i ∈ ranSet x ↔ ∃ u, x u i = 1 := Iff.rfl

/-- Active domain finset `A_x` over a finite vertex type `V₁`. -/
noncomputable def domFinset [Fintype V₁] (x : V₁ → V₂ → ℝ) : Finset V₁ :=
  @Finset.filter V₁ (fun u ↦ ∃ i, x u i = 1) (Classical.decPred _) Finset.univ
lemma domFinset_def [Fintype V₁] (x : V₁ → V₂ → ℝ) :
    domFinset x =
      @Finset.filter V₁ (fun u ↦ ∃ i, x u i = 1) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_domFinset [Fintype V₁] {x : V₁ → V₂ → ℝ} {u : V₁} :
    u ∈ domFinset x ↔ ∃ i, x u i = 1 := by classical simp [domFinset_def]
@[simp, norm_cast] lemma coe_domFinset [Fintype V₁] (x : V₁ → V₂ → ℝ) :
    (domFinset x : Set V₁) = domSet x := by ext u; simp

/-- The set cardinality `(domSet x).ncard` equals `(domFinset x).card`. -/
theorem ncard_domSet_eq_card_domFinset [Fintype V₁] (x : V₁ → V₂ → ℝ) :
    (domSet x).ncard = (domFinset x).card := by
  rw [← coe_domFinset, Set.ncard_coe_finset]

/-- Active image finset `B_x` over a finite vertex type `V₂`. -/
noncomputable def ranFinset [Fintype V₂] (x : V₁ → V₂ → ℝ) : Finset V₂ :=
  @Finset.filter V₂ (fun i ↦ ∃ u, x u i = 1) (Classical.decPred _) Finset.univ
lemma ranFinset_def [Fintype V₂] (x : V₁ → V₂ → ℝ) :
    ranFinset x =
      @Finset.filter V₂ (fun i ↦ ∃ u, x u i = 1) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_ranFinset [Fintype V₂] {x : V₁ → V₂ → ℝ} {i : V₂} :
    i ∈ ranFinset x ↔ ∃ u, x u i = 1 := by classical simp [ranFinset_def]
@[simp, norm_cast] lemma coe_ranFinset [Fintype V₂] (x : V₁ → V₂ → ℝ) :
    (ranFinset x : Set V₂) = ranSet x := by ext i; simp

/-- The set cardinality `(ranSet x).ncard` equals `(ranFinset x).card`. -/
theorem ncard_ranSet_eq_card_ranFinset [Fintype V₂] (x : V₁ → V₂ → ℝ) :
    (ranSet x).ncard = (ranFinset x).card := by
  rw [← coe_ranFinset, Set.ncard_coe_finset]

/-- Predicate asserting that `\phi = \{(u, i) \mid x_{u, i} = 1\}` is a well-defined, injective,
adjacency-preserving partial map from `A_x \subseteq V_1` into `V_2`, inducing an isomorphism
`G_1[A_x] \simeq G_2[B_x]`. -/
def IsInducedPartialIso (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) : Prop :=
  (∀ u i j, x u i = 1 → x u j = 1 → i = j) ∧
    (∀ u v i, x u i = 1 → x v i = 1 → u = v) ∧
    (∀ u v i j, x u i = 1 → x v j = 1 → (G₁.Adj u v ↔ G₂.Adj i j))
lemma isInducedPartialIso_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x : V₁ → V₂ → ℝ) :
    IsInducedPartialIso G₁ G₂ x =
      ((∀ u i j, x u i = 1 → x u j = 1 → i = j) ∧
        (∀ u v i, x u i = 1 → x v i = 1 → u = v) ∧
        (∀ u v i j, x u i = 1 → x v j = 1 → (G₁.Adj u v ↔ G₂.Adj i j))) := by rfl
@[simp, grind =] lemma isInducedPartialIso_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x : V₁ → V₂ → ℝ) :
    IsInducedPartialIso G₁ G₂ x ↔
      (∀ u i j, x u i = 1 → x u j = 1 → i = j) ∧
        (∀ u v i, x u i = 1 → x v i = 1 → u = v) ∧
        (∀ u v i j, x u i = 1 → x v j = 1 → (G₁.Adj u v ↔ G₂.Adj i j)) := Iff.rfl

/-- Right-uniqueness (functionality) of a partial induced isomorphism. -/
theorem IsInducedPartialIso.right_unique {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ → V₂ → ℝ} (h : IsInducedPartialIso G₁ G₂ x) {u : V₁} {i j : V₂}
    (hi : x u i = 1) (hj : x u j = 1) : i = j := h.1 u i j hi hj

/-- Left-uniqueness (injectivity) of a partial induced isomorphism. -/
theorem IsInducedPartialIso.left_unique {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ → V₂ → ℝ} (h : IsInducedPartialIso G₁ G₂ x) {u v : V₁} {i : V₂}
    (hu : x u i = 1) (hv : x v i = 1) : u = v := h.2.1 u v i hu hv

/-- Adjacency preservation and reflection of a partial induced isomorphism. -/
theorem IsInducedPartialIso.adj_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ → V₂ → ℝ} (h : IsInducedPartialIso G₁ G₂ x) {u v : V₁} {i j : V₂}
    (hu : x u i = 1) (hv : x v j = 1) : G₁.Adj u v ↔ G₂.Adj i j := h.2.2 u v i j hu hv

/-- Canonical graph embedding `G₁.induce (domSet x) ↪g G₂` extracted from
`h : IsInducedPartialIso G₁ G₂ x`. -/
noncomputable def partialIsoEmbedding {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ → V₂ → ℝ} (h : IsInducedPartialIso G₁ G₂ x) :
    G₁.induce (domSet x) ↪g G₂ where
  toFun u := Classical.choose u.2
  inj' u v huv := by
    have hu : x u.1 (Classical.choose u.2) = 1 := Classical.choose_spec u.2
    have heq : Classical.choose u.2 = Classical.choose v.2 := huv
    rw [heq] at hu
    exact Subtype.ext (h.left_unique hu (Classical.choose_spec v.2))
  map_rel_iff' {u v} :=
    (h.adj_iff (Classical.choose_spec u.2) (Classical.choose_spec v.2)).symm

@[simp] theorem partialIsoEmbedding_apply_eq_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ → V₂ → ℝ} (h : IsInducedPartialIso G₁ G₂ x) (u : domSet x) (i : V₂) :
    (partialIsoEmbedding h u : V₂) = i ↔ x u.1 i = 1 := by
  change Classical.choose u.2 = i ↔ x u.1 i = 1
  exact ⟨fun heq ↦ heq ▸ Classical.choose_spec u.2, h.right_unique (Classical.choose_spec u.2)⟩

/-- Every image vertex of `partialIsoEmbedding h` belongs to `ranSet x`. -/
theorem partialIsoEmbedding_mem_ranSet {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ → V₂ → ℝ} (h : IsInducedPartialIso G₁ G₂ x) (u : domSet x) :
    (partialIsoEmbedding h u : V₂) ∈ ranSet x :=
  ⟨u.1, (partialIsoEmbedding_apply_eq_iff h u _).mp rfl⟩

/-- Canonical graph isomorphism `G₁.induce (domSet x) ≃g G₂.induce (ranSet x)` extracted from
`h : IsInducedPartialIso G₁ G₂ x`. -/
noncomputable def partialIsoEquiv {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ → V₂ → ℝ} (h : IsInducedPartialIso G₁ G₂ x) :
    G₁.induce (domSet x) ≃g G₂.induce (ranSet x) where
  toFun u := ⟨partialIsoEmbedding h u, partialIsoEmbedding_mem_ranSet h u⟩
  invFun i := ⟨Classical.choose i.2, ⟨i.1, Classical.choose_spec i.2⟩⟩
  left_inv u := by
    apply Subtype.ext
    have hu : x u.1 (partialIsoEmbedding h u) = 1 :=
      (partialIsoEmbedding_apply_eq_iff h u _).mp rfl
    exact h.left_unique (Classical.choose_spec (partialIsoEmbedding_mem_ranSet h u)) hu
  right_inv i := by
    apply Subtype.ext
    have hi : x (Classical.choose i.2) i.1 = 1 := Classical.choose_spec i.2
    exact (partialIsoEmbedding_apply_eq_iff h ⟨Classical.choose i.2, ⟨i.1, hi⟩⟩ i.1).mpr hi
  map_rel_iff' := (partialIsoEmbedding h).map_rel_iff

@[simp] theorem partialIsoEquiv_apply_coe_eq_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ → V₂ → ℝ} (h : IsInducedPartialIso G₁ G₂ x) (u : domSet x) (i : V₂) :
    ((partialIsoEquiv h u : ranSet x) : V₂) = i ↔ x u.1 i = 1 :=
  partialIsoEmbedding_apply_eq_iff h u i

/-- A partial induced isomorphism witnesses `G₁.induce (domSet x) ≃g G₂.induce (ranSet x)`. -/
theorem IsInducedPartialIso.nonempty_iso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ → V₂ → ℝ} (h : IsInducedPartialIso G₁ G₂ x) :
    Nonempty (G₁.induce (domSet x) ≃g G₂.induce (ranSet x)) := ⟨partialIsoEquiv h⟩

/-- Under a partial induced isomorphism, `domFinset x` and `ranFinset x` have equal cardinality. -/
theorem IsInducedPartialIso.card_domFinset_eq_card_ranFinset [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x : V₁ → V₂ → ℝ}
    (h : IsInducedPartialIso G₁ G₂ x) :
    (domFinset x).card = (ranFinset x).card := by
  rw [← ncard_domSet_eq_card_domFinset, ← ncard_ranSet_eq_card_ranFinset,
    Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr (partialIsoEquiv h).toEquiv

/-- Predicate asserting that `x` encodes a total induced graph embedding `G₁ ↪g G₂`. -/
def IsTotalInducedEmbedding (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x : V₁ → V₂ → ℝ) : Prop :=
  (∀ u, ∃ i, x u i = 1) ∧ IsInducedPartialIso G₁ G₂ x
lemma isTotalInducedEmbedding_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x : V₁ → V₂ → ℝ) :
    IsTotalInducedEmbedding G₁ G₂ x =
      ((∀ u, ∃ i, x u i = 1) ∧ IsInducedPartialIso G₁ G₂ x) := by rfl
@[simp, grind =] lemma isTotalInducedEmbedding_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x : V₁ → V₂ → ℝ) :
    IsTotalInducedEmbedding G₁ G₂ x ↔
      (∀ u, ∃ i, x u i = 1) ∧ IsInducedPartialIso G₁ G₂ x := Iff.rfl

/-- Canonical total induced graph embedding `G₁ ↪g G₂` extracted from
`h : IsTotalInducedEmbedding G₁ G₂ x`. -/
noncomputable def totalEmbedding {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ → V₂ → ℝ} (h : IsTotalInducedEmbedding G₁ G₂ x) : G₁ ↪g G₂ where
  toFun u := partialIsoEmbedding h.2 ⟨u, h.1 u⟩
  inj' _ _ huv := congrArg Subtype.val ((partialIsoEmbedding h.2).injective huv)
  map_rel_iff' {u v} :=
    (partialIsoEmbedding h.2).map_rel_iff (a := ⟨u, h.1 u⟩) (b := ⟨v, h.1 v⟩)

@[simp] theorem totalEmbedding_apply_eq_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ → V₂ → ℝ} (h : IsTotalInducedEmbedding G₁ G₂ x) (u : V₁) (i : V₂) :
    (totalEmbedding h u : V₂) = i ↔ x u i = 1 :=
  partialIsoEmbedding_apply_eq_iff h.2 ⟨u, h.1 u⟩ i

/-- Indicator assignment matrix `x` associated with an induced-subgraph isomorphism
`\psi : G_1[A] \simeq G_2[B]`, setting `x_{u, i} = 1` iff `u \in A` and `\psi(u) = i`. -/
noncomputable def isoIndX {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (A : Set V₁) (B : Set V₂) (ψ : G₁.induce A ≃g G₂.induce B) : V₁ → V₂ → ℝ :=
  fun u i ↦ @dite ℝ (u ∈ A) (Classical.propDecidable _)
    (fun hu ↦ @ite ℝ ((ψ ⟨u, hu⟩ : V₂) = i) (Classical.propDecidable _) 1 0) (fun _ ↦ 0)
lemma isoIndX_def {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (A : Set V₁) (B : Set V₂) (ψ : G₁.induce A ≃g G₂.induce B) :
    isoIndX A B ψ =
      fun u i ↦ @dite ℝ (u ∈ A) (Classical.propDecidable _)
        (fun hu ↦ @ite ℝ ((ψ ⟨u, hu⟩ : V₂) = i) (Classical.propDecidable _) 1 0)
        (fun _ ↦ 0) := by rfl

/-- Domain indicator vector `p` associated with `A \subseteq V_1`. -/
noncomputable def isoIndP (A : Set V₁) : V₁ → ℝ :=
  fun u ↦ @ite ℝ (u ∈ A) (Classical.propDecidable _) 1 0
lemma isoIndP_def (A : Set V₁) :
    isoIndP A = fun u ↦ @ite ℝ (u ∈ A) (Classical.propDecidable _) 1 0 := by rfl

/-- Image indicator vector `s` associated with `B \subseteq V_2`. -/
noncomputable def isoIndS (B : Set V₂) : V₂ → ℝ :=
  fun i ↦ @ite ℝ (i ∈ B) (Classical.propDecidable _) 1 0
lemma isoIndS_def (B : Set V₂) :
    isoIndS B = fun i ↦ @ite ℝ (i ∈ B) (Classical.propDecidable _) 1 0 := by rfl

@[simp] lemma isoIndX_eq_one_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {A : Set V₁} {B : Set V₂} (ψ : G₁.induce A ≃g G₂.induce B) (u : V₁) (i : V₂) :
    isoIndX A B ψ u i = 1 ↔ ∃ hu : u ∈ A, (ψ ⟨u, hu⟩ : V₂) = i := by
  classical
  rw [isoIndX_def]; dsimp only
  split_ifs with hu hψ
  · exact ⟨fun _ ↦ ⟨hu, hψ⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h zero_ne_one, fun ⟨_, h⟩ ↦ absurd h hψ⟩
  · exact ⟨fun h ↦ absurd h zero_ne_one, fun ⟨hu', _⟩ ↦ absurd hu' hu⟩

@[simp] lemma isoIndP_apply (A : Set V₁) (u : V₁) [Decidable (u ∈ A)] :
    isoIndP A u = if u ∈ A then 1 else 0 := by rw [isoIndP_def]; dsimp only; split_ifs <;> rfl

@[simp] lemma isoIndS_apply (B : Set V₂) (i : V₂) [Decidable (i ∈ B)] :
    isoIndS B i = if i ∈ B then 1 else 0 := by rw [isoIndS_def]; dsimp only; split_ifs <;> rfl

/-- `isoIndX A B ψ` is a binary matrix. -/
theorem isBinaryMatrix_isoIndX {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (A : Set V₁) (B : Set V₂) (ψ : G₁.induce A ≃g G₂.induce B) :
    UnitCommitment.IsBinaryMatrix (Matrix.of (isoIndX A B ψ)) := by
  classical
  rw [UnitCommitment.isBinaryMatrix_iff]; intro u i; rw [Matrix.of_apply, isoIndX_def]
  dsimp only; split_ifs <;> simp

/-- `isoIndP A` is a binary vector. -/
theorem isBinaryVec_isoIndP (A : Set V₁) : UnitCommitment.IsBinaryVec (isoIndP A) := by
  classical
  rw [UnitCommitment.isBinaryVec_iff]; intro u; rw [isoIndP_def]; dsimp only; split_ifs <;> simp

/-- `isoIndS B` is a binary vector. -/
theorem isBinaryVec_isoIndS (B : Set V₂) : UnitCommitment.IsBinaryVec (isoIndS B) := by
  classical
  rw [UnitCommitment.isBinaryVec_iff]; intro i; rw [isoIndS_def]; dsimp only; split_ifs <;> simp

@[simp] theorem domSet_isoIndX {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (A : Set V₁) (B : Set V₂) (ψ : G₁.induce A ≃g G₂.induce B) :
    domSet (isoIndX A B ψ) = A := by
  ext u
  simp only [mem_domSet, isoIndX_eq_one_iff]
  exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ⟨(ψ ⟨u, hu⟩ : V₂), hu, rfl⟩⟩

@[simp] theorem ranSet_isoIndX {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (A : Set V₁) (B : Set V₂) (ψ : G₁.induce A ≃g G₂.induce B) :
    ranSet (isoIndX A B ψ) = B := by
  ext i
  simp only [mem_ranSet, isoIndX_eq_one_iff]
  exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ (ψ ⟨u, hu⟩).2,
    fun hi ↦ ⟨(ψ.symm ⟨i, hi⟩).1, (ψ.symm ⟨i, hi⟩).2, by simp⟩⟩

/-- `isoIndX A B ψ` satisfies `IsInducedPartialIso G₁ G₂`. -/
theorem isInducedPartialIso_isoIndX {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (A : Set V₁) (B : Set V₂) (ψ : G₁.induce A ≃g G₂.induce B) :
    IsInducedPartialIso G₁ G₂ (isoIndX A B ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u i j hi hj
    obtain ⟨_, rfl⟩ := (isoIndX_eq_one_iff ψ u i).mp hi
    obtain ⟨_, rfl⟩ := (isoIndX_eq_one_iff ψ u j).mp hj
    rfl
  · intro u v i hu hv
    obtain ⟨huA, hui⟩ := (isoIndX_eq_one_iff ψ u i).mp hu
    obtain ⟨hvA, hvi⟩ := (isoIndX_eq_one_iff ψ v i).mp hv
    exact congrArg Subtype.val (ψ.injective (Subtype.ext (hui.trans hvi.symm)))
  · intro u v i j hu hv
    obtain ⟨huA, rfl⟩ := (isoIndX_eq_one_iff ψ u i).mp hu
    obtain ⟨hvA, rfl⟩ := (isoIndX_eq_one_iff ψ v j).mp hv
    exact (ψ.map_rel_iff (a := ⟨u, huA⟩) (b := ⟨v, hvA⟩)).symm

/-- Canonical induced-subgraph isomorphism `G₁.induce Set.univ ≃g G₂.induce (Set.range f)`
associated with a total induced embedding `f : G₁ ↪g G₂`. -/
noncomputable def embeddingToInduceIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ↪g G₂) : G₁.induce Set.univ ≃g G₂.induce (Set.range f) where
  toFun u := ⟨f u.1, ⟨u.1, rfl⟩⟩
  invFun i := ⟨Classical.choose i.2, trivial⟩
  left_inv u := Subtype.ext (f.injective (Classical.choose_spec (⟨u.1, rfl⟩ : ∃ w, f w = f u.1)))
  right_inv i := Subtype.ext (Classical.choose_spec i.2)
  map_rel_iff' := f.map_rel_iff

@[simp] lemma embeddingToInduceIso_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ ↪g G₂) (u : (Set.univ : Set V₁)) :
    embeddingToInduceIso f u = ⟨f u.1, ⟨u.1, rfl⟩⟩ := by rfl

end BinaryAndPartialIso

/-! ### Section 2: Penalty Terms, Integrality, and QUBO Formulations -/

section Penalties

variable {V₁ V₂ : Type*}

/-- Objective term `H_O(p) = -\sum_{u \in V_1} p_u` maximizing the order of the common induced
subgraph. -/
def hoTerm [Fintype V₁] (p : V₁ → ℝ) : ℝ := -∑ u : V₁, p u
lemma hoTerm_def [Fintype V₁] (p : V₁ → ℝ) : hoTerm p = -∑ u : V₁, p u := by rfl
@[simp, grind =] lemma hoTerm_apply [Fintype V₁] (p : V₁ → ℝ) :
    hoTerm p = -∑ u : V₁, p u := by rfl

/-- Bijection/total-domain penalty `H_A` for the Induced Sub-graph QUBO formulation:
`\sum_{u \in V_1} (1 - \sum_{i \in V_2} x_{u, i})^2 +
  \sum_{i \in V_2} (s_i - \sum_{u \in V_1} x_{u, i})^2`. -/
def haInduced [Fintype V₁] [Fintype V₂] (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) : ℝ :=
  (∑ u : V₁, (1 - ∑ i : V₂, x u i) ^ 2) + ∑ i : V₂, (s i - ∑ u : V₁, x u i) ^ 2
lemma haInduced_def [Fintype V₁] [Fintype V₂] (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) :
    haInduced x s =
      (∑ u : V₁, (1 - ∑ i : V₂, x u i) ^ 2) + ∑ i : V₂, (s i - ∑ u : V₁, x u i) ^ 2 := by rfl
@[simp, grind =] lemma haInduced_apply [Fintype V₁] [Fintype V₂]
    (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) :
    haInduced x s =
      (∑ u : V₁, (1 - ∑ i : V₂, x u i) ^ 2) + ∑ i : V₂, (s i - ∑ u : V₁, x u i) ^ 2 := by rfl

/-- Partial-injection penalty `H_A` for the Maximum Common Induced Sub-graph QUBO formulation:
`\sum_{u \in V_1} (p_u - \sum_{i \in V_2} x_{u, i})^2 +
  \sum_{i \in V_2} (s_i - \sum_{u \in V_1} x_{u, i})^2`. -/
def haMcis [Fintype V₁] [Fintype V₂] (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) : ℝ :=
  (∑ u : V₁, (p u - ∑ i : V₂, x u i) ^ 2) + ∑ i : V₂, (s i - ∑ u : V₁, x u i) ^ 2
lemma haMcis_def [Fintype V₁] [Fintype V₂] (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) :
    haMcis x p s =
      (∑ u : V₁, (p u - ∑ i : V₂, x u i) ^ 2) + ∑ i : V₂, (s i - ∑ u : V₁, x u i) ^ 2 := by rfl
@[simp, grind =] lemma haMcis_apply [Fintype V₁] [Fintype V₂]
    (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) :
    haMcis x p s =
      (∑ u : V₁, (p u - ∑ i : V₂, x u i) ^ 2) + ∑ i : V₂, (s i - ∑ u : V₁, x u i) ^ 2 := by rfl

/-- `haInduced x s` coincides with `haMcis x 1 s`. -/
theorem haInduced_eq_haMcis_one [Fintype V₁] [Fintype V₂] (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) :
    haInduced x s = haMcis x 1 s := by rfl

private lemma pairSum_symm [Fintype V₂] (H : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) (u v : V₁) :
    (∑ i : V₂, ∑ j : V₂, @ite ℝ (H.Adj i j) (Classical.propDecidable _) (x u i * x v j) 0) =
      ∑ i : V₂, ∑ j : V₂, @ite ℝ (H.Adj i j) (Classical.propDecidable _) (x v i * x u j) 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : H.Adj i j
  · simp [hij, hij.symm, mul_comm]
  · have hji : ¬H.Adj j i := fun h ↦ hij h.symm
    simp [hij, hji]

/-- Inner complement-edge sum `\sum_{i, j : ij \notin E_2} x_{u, i} x_{v, j}` inside `hbTerm`. -/
noncomputable def hbComplPairSum [Fintype V₂] (G₂ : SimpleGraph V₂)
    (x : V₁ → V₂ → ℝ) (u v : V₁) : ℝ :=
  ∑ i : V₂, ∑ j : V₂, @ite ℝ ((G₂ᶜ).Adj i j) (Classical.propDecidable _) (x u i * x v j) 0
lemma hbComplPairSum_def [Fintype V₂] (G₂ : SimpleGraph V₂)
    (x : V₁ → V₂ → ℝ) (u v : V₁) :
    hbComplPairSum G₂ x u v =
      ∑ i : V₂, ∑ j : V₂,
        @ite ℝ ((G₂ᶜ).Adj i j) (Classical.propDecidable _) (x u i * x v j) 0 := by rfl

lemma hbComplPairSum_symm [Fintype V₂] (G₂ : SimpleGraph V₂)
    (x : V₁ → V₂ → ℝ) (u v : V₁) :
    hbComplPairSum G₂ x u v = hbComplPairSum G₂ x v u := pairSum_symm (G₂ᶜ) x u v

/-- Inner adjacency sum `\sum_{i, j : ij \in E_2} x_{u, i} x_{v, j}` inside `hbTerm`. -/
noncomputable def hbAdjPairSum [Fintype V₂] (G₂ : SimpleGraph V₂)
    (x : V₁ → V₂ → ℝ) (u v : V₁) : ℝ :=
  ∑ i : V₂, ∑ j : V₂, @ite ℝ (G₂.Adj i j) (Classical.propDecidable _) (x u i * x v j) 0
lemma hbAdjPairSum_def [Fintype V₂] (G₂ : SimpleGraph V₂)
    (x : V₁ → V₂ → ℝ) (u v : V₁) :
    hbAdjPairSum G₂ x u v =
      ∑ i : V₂, ∑ j : V₂,
        @ite ℝ (G₂.Adj i j) (Classical.propDecidable _) (x u i * x v j) 0 := by rfl

lemma hbAdjPairSum_symm [Fintype V₂] (G₂ : SimpleGraph V₂)
    (x : V₁ → V₂ → ℝ) (u v : V₁) :
    hbAdjPairSum G₂ x u v = hbAdjPairSum G₂ x v u := pairSum_symm G₂ x u v

/-- Adjacency-preservation penalty `H_B` summing over unordered edges `e \in E(G_1)` paired with
ordered complement edges `(i, j)` of `G_2^c`, plus unordered non-edges `e \in E(G_1^c)` paired
with ordered edges `(i, j)` of `G_2`. -/
noncomputable def hbTerm [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) : ℝ :=
  (∑ e ∈ @SimpleGraph.edgeFinset _ G₁ (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _)),
    Sym2.lift ⟨hbComplPairSum G₂ x, hbComplPairSum_symm G₂ x⟩ e) +
  (∑ e ∈ @SimpleGraph.edgeFinset _ (G₁ᶜ)
      (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _)),
    Sym2.lift ⟨hbAdjPairSum G₂ x, hbAdjPairSum_symm G₂ x⟩ e)
lemma hbTerm_def [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) :
    hbTerm G₁ G₂ x =
      (∑ e ∈ @SimpleGraph.edgeFinset _ G₁
          (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _)),
        Sym2.lift ⟨hbComplPairSum G₂ x, hbComplPairSum_symm G₂ x⟩ e) +
      (∑ e ∈ @SimpleGraph.edgeFinset _ (G₁ᶜ)
          (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _)),
        Sym2.lift ⟨hbAdjPairSum G₂ x, hbAdjPairSum_symm G₂ x⟩ e) := by rfl

/-- Full ordered-pair adjacency-preservation penalty `2 H_B(x)` summing over all ordered pairs
`(u, v) \in V_1^2` and `(i, j) \in V_2^2`. -/
noncomputable def hbOrderedTerm [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) : ℝ :=
  (∑ u : V₁, ∑ v : V₁, ∑ i : V₂, ∑ j : V₂,
    @ite ℝ (G₁.Adj u v ∧ (G₂ᶜ).Adj i j) (Classical.propDecidable _) (x u i * x v j) 0) +
  (∑ u : V₁, ∑ v : V₁, ∑ i : V₂, ∑ j : V₂,
    @ite ℝ ((G₁ᶜ).Adj u v ∧ G₂.Adj i j) (Classical.propDecidable _) (x u i * x v j) 0)
lemma hbOrderedTerm_def [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) :
    hbOrderedTerm G₁ G₂ x =
      (∑ u : V₁, ∑ v : V₁, ∑ i : V₂, ∑ j : V₂,
        @ite ℝ (G₁.Adj u v ∧ (G₂ᶜ).Adj i j) (Classical.propDecidable _) (x u i * x v j) 0) +
      (∑ u : V₁, ∑ v : V₁, ∑ i : V₂, ∑ j : V₂,
        @ite ℝ ((G₁ᶜ).Adj u v ∧ G₂.Adj i j) (Classical.propDecidable _) (x u i * x v j) 0) := by
  rfl

private lemma two_mul_sum_edgeFinset_lift [Fintype V₁] (H : SimpleGraph V₁)
    [DecidableRel H.Adj] (f : V₁ → V₁ → ℝ) (hf : ∀ u v, f u v = f v u) :
    2 * ∑ e ∈ H.edgeFinset, Sym2.lift (β := ℝ) ⟨f, hf⟩ e =
      ∑ u : V₁, ∑ v : V₁, if H.Adj u v then f u v else (0 : ℝ) := by
  classical
  let S : Finset (V₁ × V₁) := Finset.univ.filter fun p ↦ H.Adj p.1 p.2
  have hrhs : (∑ u : V₁, ∑ v : V₁, if H.Adj u v then f u v else (0 : ℝ)) =
      ∑ p ∈ S, f p.1 p.2 := by
    rw [← Fintype.sum_prod_type (fun p : V₁ × V₁ ↦ if H.Adj p.1 p.2 then f p.1 p.2 else (0 : ℝ)),
      Finset.sum_filter]
  have hfib_sum : (∑ e ∈ H.edgeFinset, ∑ p ∈ S with s(p.1, p.2) = e, f p.1 p.2) =
      ∑ p ∈ S, f p.1 p.2 :=
    Finset.sum_fiberwise_of_maps_to
      (fun p hp ↦ H.mem_edgeFinset.mpr (H.mem_edgeSet.mp (Finset.mem_filter.mp hp).2)) _
  rw [hrhs, ← hfib_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : H.Adj u v := H.mem_edgeFinset.mp he
    have hfib : S.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (fun h ↦ hadj.ne (Prod.mk.inj h).1)]
    change 2 * f u v = f u v + f v u
    rw [hf v u, two_mul]

/-- Twice `hbTerm G₁ G₂ x` equals the full ordered-pair double sum `hbOrderedTerm G₁ G₂ x`. -/
theorem hbTerm_mul_two_eq_ordered_sum [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) :
    2 * hbTerm G₁ G₂ x = hbOrderedTerm G₁ G₂ x := by
  classical
  rw [hbTerm_def, hbOrderedTerm_def, mul_add]
  have h1 := @two_mul_sum_edgeFinset_lift V₁ _ G₁ (Classical.decRel _)
    (hbComplPairSum G₂ x) (hbComplPairSum_symm G₂ x)
  have h2 := @two_mul_sum_edgeFinset_lift V₁ _ (G₁ᶜ) (Classical.decRel _)
    (hbAdjPairSum G₂ x) (hbAdjPairSum_symm G₂ x)
  rw [h1, h2]
  congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : G₁.Adj u v <;> simp [huv, hbComplPairSum_def]
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : (G₁ᶜ).Adj u v <;> simp [huv, hbAdjPairSum_def]

/-- `haMcis x p s` is nonnegative for all real assignments `(x, p, s)`. -/
theorem haMcis_nonneg [Fintype V₁] [Fintype V₂] (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) :
    0 ≤ haMcis x p s :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `haInduced x s` is nonnegative for all real assignments `(x, s)`. -/
theorem haInduced_nonneg [Fintype V₁] [Fintype V₂] (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) :
    0 ≤ haInduced x s := haMcis_nonneg x 1 s

/-- `hbTerm G₁ G₂ x` is monotone on entrywise nonnegative matrices `0 ≤ x' ≤ x`. -/
theorem hbTerm_mono [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    {x' x : V₁ → V₂ → ℝ} (hx'0 : ∀ u i, 0 ≤ x' u i) (hle : ∀ u i, x' u i ≤ x u i) :
    hbTerm G₁ G₂ x' ≤ hbTerm G₁ G₂ x := by
  classical
  have hsum : ∀ (P : V₁ → V₁ → V₂ → V₂ → Prop),
      (∑ u : V₁, ∑ v : V₁, ∑ i : V₂, ∑ j : V₂,
        @ite ℝ (P u v i j) (Classical.propDecidable _) (x' u i * x' v j) 0) ≤
      ∑ u : V₁, ∑ v : V₁, ∑ i : V₂, ∑ j : V₂,
        @ite ℝ (P u v i j) (Classical.propDecidable _) (x u i * x v j) 0 := fun P ↦ by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact mul_le_mul (hle u i) (hle v j) (hx'0 v j) (le_trans (hx'0 u i) (hle u i))
    · exact le_rfl
  have h2 : 2 * hbTerm G₁ G₂ x' ≤ 2 * hbTerm G₁ G₂ x := by
    rw [hbTerm_mul_two_eq_ordered_sum, hbTerm_mul_two_eq_ordered_sum, hbOrderedTerm_def,
      hbOrderedTerm_def]
    exact add_le_add (hsum _) (hsum _)
  linarith

@[simp] theorem hbTerm_zero [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    hbTerm G₁ G₂ (0 : V₁ → V₂ → ℝ) = 0 := by
  have h2 : 2 * hbTerm G₁ G₂ (0 : V₁ → V₂ → ℝ) = 0 := by
    rw [hbTerm_mul_two_eq_ordered_sum, hbOrderedTerm_def]; simp
  linarith

/-- `hbTerm G₁ G₂ x` is nonnegative whenever `x` has nonnegative entries. -/
theorem hbTerm_nonneg_of_nonneg [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {x : V₁ → V₂ → ℝ} (hx : ∀ u i, 0 ≤ x u i) :
    0 ≤ hbTerm G₁ G₂ x := by
  have hmono := hbTerm_mono G₁ G₂ (x' := (0 : V₁ → V₂ → ℝ)) (fun _ _ ↦ le_rfl) hx
  rwa [hbTerm_zero] at hmono

/-- `hbTerm G₁ G₂ x` is nonnegative on every binary assignment matrix `x`. -/
theorem hbTerm_nonneg [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {x : V₁ → V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) :
    0 ≤ hbTerm G₁ G₂ x :=
  hbTerm_nonneg_of_nonneg G₁ G₂ fun u i ↦ (hx.isUnitBoxMatrix u i).1

private lemma exists_nat_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ a ∈ s, ∃ k : ℕ, f a = k) : ∃ k : ℕ, ∑ a ∈ s, f a = k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨k₁, hk₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨k₂, hk₂⟩ := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    exact ⟨k₁ + k₂, by rw [Finset.sum_insert has, hk₁, hk₂, Nat.cast_add]⟩

private lemma exists_nat_sub_sq {k₁ k₂ : ℕ} : ∃ k : ℕ, ((k₁ : ℝ) - (k₂ : ℝ)) ^ 2 = k := by
  rcases le_total k₁ k₂ with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h <;>
    exact ⟨d ^ 2, by push_cast; ring⟩

/-- On binary inputs, `hbTerm G₁ G₂ x` takes natural-number values in `ℝ`. -/
theorem exists_nat_hbTerm [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {x : V₁ → V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) :
    ∃ k : ℕ, hbTerm G₁ G₂ x = k := by
  classical
  rw [hbTerm_def]
  have hterm : ∀ (P : V₂ → V₂ → Prop) [DecidableRel P] (u v : V₁),
      ∃ k : ℕ, (∑ i : V₂, ∑ j : V₂, if P i j then x u i * x v j else 0) = k := by
    intro P _ u v
    refine exists_nat_sum Finset.univ _ fun i _ ↦ exists_nat_sum Finset.univ _ fun j _ ↦ ?_
    split_ifs
    · rcases (UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mp hx u i with h0 | h1
      · rw [Matrix.of_apply] at h0; exact ⟨0, by simp [h0]⟩
      · rcases (UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mp hx v j with h0' | h1'
        · rw [Matrix.of_apply] at h0'; exact ⟨0, by simp [h0']⟩
        · rw [Matrix.of_apply] at h1 h1'; exact ⟨1, by simp [h1, h1']⟩
    · exact ⟨0, by simp⟩
  have h1 : ∃ k : ℕ, ∑ e ∈ @SimpleGraph.edgeFinset _ G₁
      (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _)),
      Sym2.lift ⟨hbComplPairSum G₂ x, hbComplPairSum_symm G₂ x⟩ e = k := by
    refine exists_nat_sum _ _ fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      change ∃ k : ℕ, hbComplPairSum G₂ x u v = k
      rw [hbComplPairSum_def]; exact @hterm (G₂ᶜ).Adj (Classical.decRel _) u v
  have h2 : ∃ k : ℕ, ∑ e ∈ @SimpleGraph.edgeFinset _ (G₁ᶜ)
      (@SimpleGraph.fintypeEdgeSet _ _ _ (Classical.decRel _)),
      Sym2.lift ⟨hbAdjPairSum G₂ x, hbAdjPairSum_symm G₂ x⟩ e = k := by
    refine exists_nat_sum _ _ fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      change ∃ k : ℕ, hbAdjPairSum G₂ x u v = k
      rw [hbAdjPairSum_def]; exact @hterm G₂.Adj (Classical.decRel _) u v
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  exact ⟨k₁ + k₂, by rw [hk₁, hk₂, Nat.cast_add]⟩

private lemma exists_nat_binary_diff_sq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : ι → κ → ℝ) (ha : UnitCommitment.IsBinaryVec a)
    (hb : ∀ u j, b u j = 0 ∨ b u j = 1) :
    ∃ k : ℕ, ∑ u : ι, (a u - ∑ j : κ, b u j) ^ 2 = k := by
  refine exists_nat_sum Finset.univ _ fun u _ ↦ ?_
  obtain ⟨kb, hkb⟩ : ∃ kb : ℕ, ∑ j : κ, b u j = kb :=
    exists_nat_sum Finset.univ _ fun j _ ↦
      (hb u j).elim (fun h0 ↦ ⟨0, by simp [h0]⟩) (fun h1 ↦ ⟨1, by simp [h1]⟩)
  rcases (UnitCommitment.isBinaryVec_iff a).mp ha u with ha0 | ha1
  · rw [ha0, hkb]; simpa using exists_nat_sub_sq (k₁ := 0) (k₂ := kb)
  · rw [ha1, hkb]; simpa using exists_nat_sub_sq (k₁ := 1) (k₂ := kb)

/-- On binary inputs `(x, p, s)`, `haMcis x p s` takes natural-number values in `ℝ`. -/
theorem exists_nat_haMcis [Fintype V₁] [Fintype V₂]
    {x : V₁ → V₂ → ℝ} {p : V₁ → ℝ} {s : V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) (hp : UnitCommitment.IsBinaryVec p)
    (hs : UnitCommitment.IsBinaryVec s) :
    ∃ k : ℕ, haMcis x p s = k := by
  obtain ⟨k₁, hk₁⟩ := exists_nat_binary_diff_sq_sum p x hp
    ((UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mp hx)
  obtain ⟨k₂, hk₂⟩ := exists_nat_binary_diff_sq_sum s (fun i u ↦ x u i) hs
    (fun i u ↦ (UnitCommitment.isBinaryMatrix_iff (Matrix.of x)).mp hx u i)
  exact ⟨k₁ + k₂, by rw [haMcis_def, hk₁, hk₂, Nat.cast_add]⟩

/-- QUBO objective `Q = H_A + H_B` for the Induced Sub-graph problem. -/
noncomputable def quboInduced [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) : ℝ :=
  haInduced x s + hbTerm G₁ G₂ x
lemma quboInduced_def [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) :
    quboInduced G₁ G₂ x s = haInduced x s + hbTerm G₁ G₂ x := by rfl
@[simp, grind =] lemma quboInduced_apply [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) :
    quboInduced G₁ G₂ x s = haInduced x s + hbTerm G₁ G₂ x := by rfl

/-- `quboInduced G₁ G₂ x s` is nonnegative on every binary assignment `(x, s)`. -/
theorem quboInduced_nonneg [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {x : V₁ → V₂ → ℝ}
    (hx : UnitCommitment.IsBinaryMatrix (Matrix.of x)) (s : V₂ → ℝ) :
    0 ≤ quboInduced G₁ G₂ x s :=
  add_nonneg (haInduced_nonneg x s) (hbTerm_nonneg G₁ G₂ hx)

/-- QUBO objective `Q = \alpha H_A + \beta H_B + \gamma H_O` for the Maximum Common Induced
Sub-graph (MCIS) problem. -/
noncomputable def quboMcis [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β γ : ℝ)
    (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) : ℝ :=
  α * haMcis x p s + β * hbTerm G₁ G₂ x + γ * hoTerm p
lemma quboMcis_def [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β γ : ℝ)
    (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) :
    quboMcis G₁ G₂ α β γ x p s =
      α * haMcis x p s + β * hbTerm G₁ G₂ x + γ * hoTerm p := by rfl
@[simp, grind =] lemma quboMcis_apply [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β γ : ℝ)
    (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) :
    quboMcis G₁ G₂ α β γ x p s =
      α * haMcis x p s + β * hbTerm G₁ G₂ x + γ * hoTerm p := by rfl

/-- Predicate asserting that `(x, p, s)` is a global binary minimizer of `quboMcis G₁ G₂ α β γ`. -/
def IsMcisMin [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β γ : ℝ)
    (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) : Prop :=
  UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec p ∧
    UnitCommitment.IsBinaryVec s ∧
    ∀ x' p' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') → UnitCommitment.IsBinaryVec p' →
      UnitCommitment.IsBinaryVec s' →
      quboMcis G₁ G₂ α β γ x p s ≤ quboMcis G₁ G₂ α β γ x' p' s'
lemma isMcisMin_def [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β γ : ℝ)
    (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) :
    IsMcisMin G₁ G₂ α β γ x p s =
      (UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec p ∧
        UnitCommitment.IsBinaryVec s ∧
        ∀ x' p' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') →
          UnitCommitment.IsBinaryVec p' → UnitCommitment.IsBinaryVec s' →
          quboMcis G₁ G₂ α β γ x p s ≤ quboMcis G₁ G₂ α β γ x' p' s') := by rfl
@[simp, grind =] lemma isMcisMin_iff [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β γ : ℝ)
    (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) :
    IsMcisMin G₁ G₂ α β γ x p s ↔
      UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec p ∧
        UnitCommitment.IsBinaryVec s ∧
        ∀ x' p' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') →
          UnitCommitment.IsBinaryVec p' → UnitCommitment.IsBinaryVec s' →
          quboMcis G₁ G₂ α β γ x p s ≤ quboMcis G₁ G₂ α β γ x' p' s' := Iff.rfl

end Penalties

end Papers.arxiv_2409_04476
