module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiranmoy Pal, Sarojini Mohapatra, "Quantum
   pair state transfer on isomorphic branches", arXiv:2402.07078,
   https://arxiv.org/abs/2402.07078, DOI: https://doi.org/10.1016/j.laa.2026.03.026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.PathSpectrum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2402_07078.Basic
public import Papers.arxiv_2402_07078.IsomorphicBranches

import Mathlib.Tactic.FinCases

/-!
# Multi-State Transfer on Isomorphic Branches

This module formalizes Section 5 (`\label{2s5}`, *Multi-state Transfer*) of Hiranmoy Pal and
Sarojini Mohapatra, *Quantum pair state transfer on isomorphic branches* (`arXiv:2402.07078`),
proved under standard Lean axioms.

## Main declarations

- **General vector state transfer and `(m, L)`-states**: `HasPerfectVecStateTransferAt`,
  `HasPerfectVecStateTransfer`, `multiStateVec`, `IsNormalizedWeight`,
  `HasPerfectMultiStateTransferAt`, `HasPerfectMultiStateTransfer`.
- **Pairwise isomorphic branches and Theorem `2t3`**: `IsMultiIsomorphicBranches`,
  `IsMultiIsomorphicBranches.isIsomorphicBranches`,
  `IsMultiIsomorphicBranches.quantumWalk_mulVec_multiStateVec_of_sum_eq_zero`,
  `IsMultiIsomorphicBranches.hasPerfectMultiStateTransferAt`,
  `IsMultiIsomorphicBranches.hasPerfectMultiStateTransfer`.
- **Book graph `K_{1, l} □ P_2`**: `bookGraph`,
  `isMultiIsomorphicBranches_bookGraph`, `quantumWalk_bookGraph_multiState`,
  `hasPerfectMultiStateTransferAt_bookGraph`.
- **Branch-lifted vector transfer and 27-vertex example**:
  `branchLiftVec`, `branchLiftVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec`,
  `IsIsomorphicBranches.quantumWalk_mulVec_branchLiftVec`,
  `IsIsomorphicBranches.hasPerfectVecStateTransferAt`,
  `IsIsomorphicBranches.hasPerfectVecStateTransfer`,
  `hasPerfectVecStateTransferAt_cycleGraph_six`,
  `twoCycleHubGraph`, `twentySevenGraphMinusW`, `twentySevenGraph`,
  `hasPerfectVecStateTransferAt_twentySevenGraphMinusW`,
  `hasPerfectVecStateTransferAt_twentySevenGraph`.

## Source correspondence

Corresponds to `QPST_on_isomrphic_branches.tex`, Section 5
(`\label{2s5}`, lines 604–728):
- Lines 606–608: `HasPerfectVecStateTransferAt`, `HasPerfectVecStateTransfer`, `multiStateVec`,
  `IsNormalizedWeight`, `HasPerfectMultiStateTransferAt`, `HasPerfectMultiStateTransfer`.
- Figure 2 (`\label{Fig2}`, lines 609–646): `bookGraph`,
  `isMultiIsomorphicBranches_bookGraph`, `quantumWalk_bookGraph_multiState`,
  `hasPerfectMultiStateTransferAt_bookGraph`.
- Theorem 7 (`\label{2t3}`, lines 647–649):
  `IsMultiIsomorphicBranches.hasPerfectMultiStateTransferAt`,
  `IsMultiIsomorphicBranches.hasPerfectMultiStateTransfer`.
- Figure 7 (`\label{2Fig7}`, lines 652–724): `hasPerfectVecStateTransferAt_cycleGraph_six`,
  `twoCycleHubGraph`, `twentySevenGraphMinusW`, `twentySevenGraph`,
  `hasPerfectVecStateTransferAt_twentySevenGraphMinusW`,
  `hasPerfectVecStateTransferAt_twentySevenGraph`.
- Theorem 8 (`\label{2t9}`, lines 725–727):
  `IsIsomorphicBranches.hasPerfectVecStateTransferAt`,
  `IsIsomorphicBranches.hasPerfectVecStateTransfer`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2402_07078

/-! ### 1. General Vector State Transfer and `(m, L)`-States -/

section VectorAndMultiStateDefs

variable {V : Type*}

/-- Perfect vector state transfer in `G` from `ψ` to `φ` at time `τ > 0` up to a unit phase. -/
def HasPerfectVecStateTransferAt [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ψ φ : V → ℂ) (τ : ℝ) : Prop :=
  0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ G.quantumWalk τ *ᵥ ψ = γ • φ

theorem hasPerfectVecStateTransferAt_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ψ φ : V → ℂ) (τ : ℝ) :
    HasPerfectVecStateTransferAt G ψ φ τ ↔
      0 < τ ∧ ∃ γ : ℂ, ‖γ‖ = 1 ∧ G.quantumWalk τ *ᵥ ψ = γ • φ := Iff.rfl

/-- Perfect vector state transfer in `G` from `ψ` to `φ` at some time `τ > 0`. -/
def HasPerfectVecStateTransfer [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ψ φ : V → ℂ) : Prop :=
  ∃ τ : ℝ, HasPerfectVecStateTransferAt G ψ φ τ

theorem hasPerfectVecStateTransfer_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ψ φ : V → ℂ) :
    HasPerfectVecStateTransfer G ψ φ ↔ ∃ τ : ℝ, HasPerfectVecStateTransferAt G ψ φ τ := Iff.rfl

/-- Vertex PST at `τ` yields vector PST between `Pi.single a 1` and `Pi.single b 1`. -/
theorem hasPerfectVecStateTransferAt_of_hasPerfectStateTransferAt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} {τ : ℝ}
    (hpst : G.HasPerfectStateTransferAt a b τ) :
    HasPerfectVecStateTransferAt G (Pi.single a 1) (Pi.single b 1) τ := by
  rw [G.hasPerfectStateTransferAt_def] at hpst; exact hpst.2

/-- The `(m, L)`-state `∑ k : Fin m, L k • e_{j k}` in `V → ℂ`. -/
def multiStateVec [DecidableEq V] {m : ℕ} (j : Fin m → V) (L : Fin m → ℂ) : V → ℂ :=
  ∑ k : Fin m, L k • Pi.single (j k) 1

theorem multiStateVec_def [DecidableEq V] {m : ℕ} (j : Fin m → V) (L : Fin m → ℂ) :
    multiStateVec j L = ∑ k : Fin m, L k • Pi.single (j k) 1 := by rfl

@[simp, grind =]
theorem multiStateVec_apply [DecidableEq V] {m : ℕ} (j : Fin m → V) (L : Fin m → ℂ) (v : V) :
    multiStateVec j L v = ∑ k : Fin m, if v = j k then L k else 0 := by
  simp [multiStateVec_def, Finset.sum_apply, Pi.single_apply]

/-- Normalization condition `∑ k : Fin m, ‖L k‖ ^ 2 = 1` for `(m, L)`-state weights. -/
def IsNormalizedWeight {m : ℕ} (L : Fin m → ℂ) : Prop := ∑ k : Fin m, ‖L k‖ ^ 2 = 1

theorem isNormalizedWeight_def {m : ℕ} (L : Fin m → ℂ) :
    IsNormalizedWeight L ↔ ∑ k : Fin m, ‖L k‖ ^ 2 = 1 := Iff.rfl

/-- Perfect `(m, L)`-state transfer in `G` between `j₁` and `j₂` at time `τ`. -/
def HasPerfectMultiStateTransferAt [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (j₁ j₂ : Fin m → V) (L : Fin m → ℂ) (τ : ℝ) : Prop :=
  IsNormalizedWeight L ∧
    HasPerfectVecStateTransferAt G (multiStateVec j₁ L) (multiStateVec j₂ L) τ

theorem hasPerfectMultiStateTransferAt_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (j₁ j₂ : Fin m → V) (L : Fin m → ℂ) (τ : ℝ) :
    HasPerfectMultiStateTransferAt G j₁ j₂ L τ ↔ IsNormalizedWeight L ∧
      HasPerfectVecStateTransferAt G (multiStateVec j₁ L) (multiStateVec j₂ L) τ := Iff.rfl

/-- Perfect `(m, L)`-state transfer in `G` between `j₁` and `j₂` at some time `τ`. -/
def HasPerfectMultiStateTransfer [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (j₁ j₂ : Fin m → V) (L : Fin m → ℂ) : Prop :=
  ∃ τ : ℝ, HasPerfectMultiStateTransferAt G j₁ j₂ L τ

theorem hasPerfectMultiStateTransfer_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (j₁ j₂ : Fin m → V) (L : Fin m → ℂ) :
    HasPerfectMultiStateTransfer G j₁ j₂ L ↔
      ∃ τ : ℝ, HasPerfectMultiStateTransferAt G j₁ j₂ L τ := Iff.rfl

end VectorAndMultiStateDefs

/-! ### 2. Pairwise Isomorphic Branches and Theorem `2t3` -/

section MultiIsomorphicBranches

/-- A family of `m` pairwise isomorphic `X₁`-branches `ι : Fin m → V₁ → V` of `G`: pairwise
disjoint embeddings inducing `X₁`, with zero cross-edges and identical adjacencies to every
vertex outside `⋃ k, Set.range (ι k)`. -/
def IsMultiIsomorphicBranches {V₁ V : Type*} (X₁ : SimpleGraph V₁) (G : SimpleGraph V)
    {m : ℕ} (ι : Fin m → V₁ → V) : Prop :=
  (∀ k : Fin m, Function.Injective (ι k)) ∧
    (∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → ∀ x y : V₁, ι k₁ x ≠ ι k₂ y) ∧
    (∀ (k : Fin m) (x y : V₁), G.Adj (ι k x) (ι k y) ↔ X₁.Adj x y) ∧
    (∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → ∀ x y : V₁, ¬ G.Adj (ι k₁ x) (ι k₂ y)) ∧
    (∀ (k₁ k₂ : Fin m) (x : V₁) (y : V),
      (∀ k : Fin m, ∀ z : V₁, y ≠ ι k z) → (G.Adj (ι k₁ x) y ↔ G.Adj (ι k₂ x) y))

theorem isMultiIsomorphicBranches_def {V₁ V : Type*} (X₁ : SimpleGraph V₁) (G : SimpleGraph V)
    {m : ℕ} (ι : Fin m → V₁ → V) :
    IsMultiIsomorphicBranches X₁ G ι ↔
      (∀ k : Fin m, Function.Injective (ι k)) ∧
        (∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → ∀ x y : V₁, ι k₁ x ≠ ι k₂ y) ∧
        (∀ (k : Fin m) (x y : V₁), G.Adj (ι k x) (ι k y) ↔ X₁.Adj x y) ∧
        (∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → ∀ x y : V₁, ¬ G.Adj (ι k₁ x) (ι k₂ y)) ∧
        (∀ (k₁ k₂ : Fin m) (x : V₁) (y : V),
          (∀ k : Fin m, ∀ z : V₁, y ≠ ι k z) → (G.Adj (ι k₁ x) y ↔ G.Adj (ι k₂ x) y)) :=
  Iff.rfl

/-- Any two distinct branches `k₁ ≠ k₂` in a pairwise isomorphic branch family form isomorphic
branches `IsIsomorphicBranches X₁ G (ι k₁) (ι k₂)`. -/
theorem IsMultiIsomorphicBranches.isIsomorphicBranches {V₁ V : Type*} {X₁ : SimpleGraph V₁}
    {G : SimpleGraph V} {m : ℕ} {ι : Fin m → V₁ → V} (h : IsMultiIsomorphicBranches X₁ G ι)
    {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂) : IsIsomorphicBranches X₁ G (ι k₁) (ι k₂) := by
  rw [isIsomorphicBranches_def]
  refine ⟨h.1 k₁, h.1 k₂, h.2.1 k₁ k₂ hk, h.2.2.1 k₁, h.2.2.1 k₂, h.2.2.2.1 k₁ k₂ hk, ?_⟩
  intro x y hy₁ hy₂
  by_cases hy : ∃ k : Fin m, ∃ z : V₁, y = ι k z
  · obtain ⟨k, z, rfl⟩ := hy
    exact iff_of_false (h.2.2.2.1 k₁ k (fun heq ↦ hy₁ z (by rw [heq])) x z)
      (h.2.2.2.1 k₂ k (fun heq ↦ hy₂ z (by rw [heq])) x z)
  · push Not at hy; exact h.2.2.2.2 k₁ k₂ x y hy

/-- Restricting a pairwise isomorphic branch family along an injective map `f : Fin m' → Fin m`
yields a pairwise isomorphic branch family. -/
theorem IsMultiIsomorphicBranches.comp_inj {V₁ V : Type*} {X₁ : SimpleGraph V₁}
    {G : SimpleGraph V} {m m' : ℕ} {ι : Fin m → V₁ → V}
    (h : IsMultiIsomorphicBranches X₁ G ι) {f : Fin m' → Fin m} (hf : Function.Injective f) :
    IsMultiIsomorphicBranches X₁ G (ι ∘ f) := by
  rw [isMultiIsomorphicBranches_def]
  refine ⟨fun k ↦ h.1 (f k), fun k₁ k₂ hk ↦ h.2.1 (f k₁) (f k₂) (hf.ne hk),
    fun k ↦ h.2.2.1 (f k), fun k₁ k₂ hk ↦ h.2.2.2.1 (f k₁) (f k₂) (hf.ne hk), ?_⟩
  intro k₁ k₂ x y hy
  by_cases hy_all : ∃ k : Fin m, ∃ z : V₁, y = ι k z
  · obtain ⟨k, z, rfl⟩ := hy_all
    exact iff_of_false (h.2.2.2.1 (f k₁) k (fun heq ↦ hy k₁ z (by simp [heq])) x z)
      (h.2.2.2.1 (f k₂) k (fun heq ↦ hy k₂ z (by simp [heq])) x z)
  · push Not at hy_all; exact h.2.2.2.2 (f k₁) (f k₂) x y hy_all

private lemma multiStateVec_eq_sum_pairDiffVec {V : Type*} [DecidableEq V] {m : ℕ}
    (u : Fin m → V) (L : Fin m → ℂ) (hsum : ∑ k : Fin m, L k = 0) (k₀ : Fin m) :
    multiStateVec u L = ∑ k : Fin m, L k • (pairDiffVec (u k) (u k₀) : V → ℂ) := by
  simp_rw [pairDiffVec_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, zero_smul,
    sub_zero, multiStateVec_def]

/-- Quantum walk evolution of a zero-sum `(m, L)`-state across pairwise isomorphic branches `ι`:
if `U_{X₁}(τ) e_a = γ e_b` and `∑ k, L k = 0`, then
`U_G(τ) (multiStateVec (fun k ↦ ι k a) L) = γ • multiStateVec (fun k ↦ ι k b) L`. -/
theorem IsMultiIsomorphicBranches.quantumWalk_mulVec_multiStateVec_of_sum_eq_zero
    {V₁ V : Type*} [Fintype V₁] [Fintype V] [DecidableEq V₁] [DecidableEq V]
    {X₁ : SimpleGraph V₁} {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj]
    {m : ℕ} {ι : Fin m → V₁ → V} (h : IsMultiIsomorphicBranches X₁ G ι) {a b : V₁} {τ : ℝ}
    {γ : ℂ} (hmul : X₁.quantumWalk τ *ᵥ Pi.single a 1 = γ • Pi.single b 1)
    {L : Fin m → ℂ} (hsum : ∑ k : Fin m, L k = 0) :
    G.quantumWalk τ *ᵥ multiStateVec (fun k ↦ ι k a) L =
      γ • multiStateVec (fun k ↦ ι k b) L := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [multiStateVec_def]
  · let k₀ : Fin m := ⟨0, hm⟩
    rw [multiStateVec_eq_sum_pairDiffVec (fun k ↦ ι k a) L hsum k₀,
      multiStateVec_eq_sum_pairDiffVec (fun k ↦ ι k b) L hsum k₀,
      Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, smul_comm γ (L k)]
    congr 1
    by_cases hk : k = k₀
    · subst hk; simp
    · have hbr := h.isIsomorphicBranches hk
      rw [hbr.quantumWalk_mulVec_pairDiffVec τ a, hmul, Matrix.mulVec_smul, smul_comm,
        ← pairDiffVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec hbr.disj]

/-- **Theorem `2t3`**: if `X₁, ..., X_m` are pairwise isomorphic branches of `G` and `X₁` exhibits
PST between `a` and `b` at time `τ`, then `G` exhibits perfect `(m, L)`-state transfer at time
`τ` between `fun k ↦ ι k a` and `fun k ↦ ι k b` whenever `IsNormalizedWeight L` and
`∑ k : Fin m, L k = 0`. -/
theorem IsMultiIsomorphicBranches.hasPerfectMultiStateTransferAt
    {V₁ V : Type*} [Fintype V₁] [Fintype V] [DecidableEq V₁] [DecidableEq V]
    {X₁ : SimpleGraph V₁} {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj]
    {m : ℕ} {ι : Fin m → V₁ → V} (h : IsMultiIsomorphicBranches X₁ G ι) {a b : V₁} {τ : ℝ}
    (hpst : X₁.HasPerfectStateTransferAt a b τ) {L : Fin m → ℂ}
    (hnorm : IsNormalizedWeight L) (hsum : ∑ k : Fin m, L k = 0) :
    HasPerfectMultiStateTransferAt G (fun k ↦ ι k a) (fun k ↦ ι k b) L τ := by
  rw [X₁.hasPerfectStateTransferAt_def] at hpst
  obtain ⟨_, hτ, γ, hγ, hmul⟩ := hpst
  rw [hasPerfectMultiStateTransferAt_def, hasPerfectVecStateTransferAt_def]
  exact ⟨hnorm, hτ, γ, hγ, h.quantumWalk_mulVec_multiStateVec_of_sum_eq_zero hmul hsum⟩

/-- Existence form of **Theorem `2t3`**. -/
theorem IsMultiIsomorphicBranches.hasPerfectMultiStateTransfer
    {V₁ V : Type*} [Fintype V₁] [Fintype V] [DecidableEq V₁] [DecidableEq V]
    {X₁ : SimpleGraph V₁} {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj]
    {m : ℕ} {ι : Fin m → V₁ → V} (h : IsMultiIsomorphicBranches X₁ G ι) {a b : V₁}
    (hpst : X₁.HasPerfectStateTransfer a b) {L : Fin m → ℂ}
    (hnorm : IsNormalizedWeight L) (hsum : ∑ k : Fin m, L k = 0) :
    HasPerfectMultiStateTransfer G (fun k ↦ ι k a) (fun k ↦ ι k b) L := by
  rw [X₁.hasPerfectStateTransfer_def] at hpst; obtain ⟨τ, hτ⟩ := hpst
  exact ⟨τ, h.hasPerfectMultiStateTransferAt hτ hnorm hsum⟩

end MultiIsomorphicBranches

/-! ### 3. Book Graph `K_{1, l} □ P_2` -/

section BookGraph

/-- The book graph `K_{1, l} □ P_2`, where `0 : Fin (l + 1)` is the star
center (`u = (0, 0)`, `v = (0, 1)`) and `(k.succ, 0), (k.succ, 1)` are the `l` pages
(`a_{k+1}, b_{k+1}`). -/
def bookGraph (l : ℕ) : SimpleGraph (Fin (l + 1) × Fin 2) :=
  SimpleGraph.starGraph (0 : Fin (l + 1)) □ SimpleGraph.pathGraph 2

theorem bookGraph_def (l : ℕ) :
    bookGraph l = SimpleGraph.starGraph (0 : Fin (l + 1)) □ SimpleGraph.pathGraph 2 := by rfl

@[simp, grind =]
theorem bookGraph_adj (l : ℕ) (x y : Fin (l + 1) × Fin 2) :
    (bookGraph l).Adj x y ↔
      (x.1 ≠ y.1 ∧ (x.1 = 0 ∨ y.1 = 0) ∧ x.2 = y.2) ∨
        ((SimpleGraph.pathGraph 2).Adj x.2 y.2 ∧ x.1 = y.1) := by
  rw [bookGraph_def, SimpleGraph.boxProd_adj, SimpleGraph.starGraph_adj, and_assoc]

instance instDecidableRelBookGraphAdj (l : ℕ) : DecidableRel (bookGraph l).Adj := fun x y ↦
  decidable_of_iff ((x.1 ≠ y.1 ∧ (x.1 = 0 ∨ y.1 = 0) ∧ x.2 = y.2) ∨
    ((SimpleGraph.pathGraph 2).Adj x.2 y.2 ∧ x.1 = y.1)) (bookGraph_adj l x y).symm

/-- The `l` pages `fun (k : Fin l) (r : Fin 2) ↦ (k.succ, r)` form pairwise isomorphic
`P_2`-branches of `bookGraph l`. -/
theorem isMultiIsomorphicBranches_bookGraph (l : ℕ) :
    IsMultiIsomorphicBranches (SimpleGraph.pathGraph 2) (bookGraph l)
      (fun (k : Fin l) (r : Fin 2) ↦ (k.succ, r)) := by
  rw [isMultiIsomorphicBranches_def]
  refine ⟨fun k _ _ h ↦ (Prod.mk.inj h).2,
    fun k₁ k₂ hk _ _ h ↦ hk (Fin.succ_inj.mp (Prod.mk.inj h).1),
    fun k x y ↦ by simp, fun k₁ k₂ hk x y hadj ↦ ?_, fun k₁ k₂ x y hy ↦ ?_⟩
  · simp only [bookGraph_adj] at hadj
    rcases hadj with ⟨_, h0 | h0, _⟩ | ⟨_, heq⟩
    · exact Fin.succ_ne_zero k₁ h0
    · exact Fin.succ_ne_zero k₂ h0
    · exact hk (Fin.succ_inj.mp heq)
  · rcases y with ⟨i, s⟩
    cases i using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ k => exact absurd rfl (hy k s)

private lemma quantumWalk_pathGraph_two_zero_single :
    (SimpleGraph.pathGraph 2).quantumWalk (Real.pi / 2) *ᵥ Pi.single 0 1 =
      Complex.I • Pi.single 1 1 := by
  rw [(SimpleGraph.pathGraph 2).quantumWalk_mulVec_single_eq_smul_iff,
    SimpleGraph.quantumWalk_pathGraph_two_zero_one, ← Complex.ofReal_sin, Real.sin_pi_div_two]
  simp

/-- Exact unnormalized multi-state transfer identity in `bookGraph l` (`3 ≤ l`):
`U_l(π/2)(e_{a_1} + e_{a_2} - 2 e_{a_3}) = i (e_{b_1} + e_{b_2} - 2 e_{b_3})`. -/
theorem quantumWalk_bookGraph_multiState {l : ℕ} (hl : 3 ≤ l) :
    (bookGraph l).quantumWalk (Real.pi / 2) *ᵥ
        (Pi.single ((⟨1, by omega⟩ : Fin (l + 1)), (0 : Fin 2)) 1 +
          Pi.single ((⟨2, by omega⟩ : Fin (l + 1)), (0 : Fin 2)) 1 -
          (2 : ℂ) • Pi.single ((⟨3, by omega⟩ : Fin (l + 1)), (0 : Fin 2)) 1) =
      Complex.I •
        (Pi.single ((⟨1, by omega⟩ : Fin (l + 1)), (1 : Fin 2)) 1 +
          Pi.single ((⟨2, by omega⟩ : Fin (l + 1)), (1 : Fin 2)) 1 -
          (2 : ℂ) • Pi.single ((⟨3, by omega⟩ : Fin (l + 1)), (1 : Fin 2)) 1) := by
  let g : Fin 3 → Fin l := fun k ↦ ⟨k.1, by omega⟩
  have hg : Function.Injective g := fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)
  have hbr := (isMultiIsomorphicBranches_bookGraph l).comp_inj hg
  let L : Fin 3 → ℂ := ![1, 1, -2]
  have hsum : ∑ k : Fin 3, L k = 0 := by rw [Fin.sum_univ_three]; dsimp [L]; ring
  have hL_vec (r : Fin 2) : multiStateVec (fun k : Fin 3 ↦ (g k |>.succ, r)) L =
      Pi.single ((⟨1, by omega⟩ : Fin (l + 1)), r) 1 +
        Pi.single ((⟨2, by omega⟩ : Fin (l + 1)), r) 1 -
        (2 : ℂ) • Pi.single ((⟨3, by omega⟩ : Fin (l + 1)), r) 1 := by
    rw [multiStateVec_def, Fin.sum_univ_three]; simp [L, g, neg_smul, ← sub_eq_add_neg]
  simpa only [Function.comp_apply, hL_vec] using
    hbr.quantumWalk_mulVec_multiStateVec_of_sum_eq_zero quantumWalk_pathGraph_two_zero_single hsum

/-- Perfect `(3, L)`-state transfer in `bookGraph l` (`3 ≤ l`) at time `π / 2` with normalized
weights `L = (1 / √6, 1 / √6, -2 / √6)`. -/
theorem hasPerfectMultiStateTransferAt_bookGraph {l : ℕ} (hl : 3 ≤ l) :
    HasPerfectMultiStateTransferAt (bookGraph l)
      ![(⟨1, by omega⟩, 0), (⟨2, by omega⟩, 0), (⟨3, by omega⟩, 0)]
      ![(⟨1, by omega⟩, 1), (⟨2, by omega⟩, 1), (⟨3, by omega⟩, 1)]
      ![(1 / Real.sqrt 6 : ℂ), 1 / Real.sqrt 6, -2 / Real.sqrt 6] (Real.pi / 2) := by
  let g : Fin 3 → Fin l := fun k ↦ ⟨k.1, by omega⟩
  have hg : Function.Injective g := fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)
  have hbr := (isMultiIsomorphicBranches_bookGraph l).comp_inj hg
  let L : Fin 3 → ℂ := ![(1 / Real.sqrt 6 : ℂ), 1 / Real.sqrt 6, -2 / Real.sqrt 6]
  have hsum : ∑ k : Fin 3, L k = 0 := by rw [Fin.sum_univ_three]; dsimp [L]; ring
  have hnorm : IsNormalizedWeight L := by
    rw [isNormalizedWeight_def, Fin.sum_univ_three]; dsimp [L]
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    simp only [norm_div, norm_one, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 6), div_pow, one_pow, hsq6]
    norm_num
  have hj0 : (fun k : Fin 3 ↦ (g k |>.succ, (0 : Fin 2))) =
      ![(⟨1, by omega⟩, 0), (⟨2, by omega⟩, 0), (⟨3, by omega⟩, 0)] := by
    funext k; fin_cases k <;> rfl
  have hj1 : (fun k : Fin 3 ↦ (g k |>.succ, (1 : Fin 2))) =
      ![(⟨1, by omega⟩, 1), (⟨2, by omega⟩, 1), (⟨3, by omega⟩, 1)] := by
    funext k; fin_cases k <;> rfl
  simpa only [Function.comp_apply, hj0, hj1] using
    hbr.hasPerfectMultiStateTransferAt SimpleGraph.hasPerfectStateTransferAt_pathGraph_two
      hnorm hsum

theorem hasPerfectMultiStateTransfer_bookGraph {l : ℕ} (hl : 3 ≤ l) :
    HasPerfectMultiStateTransfer (bookGraph l)
      ![(⟨1, by omega⟩, 0), (⟨2, by omega⟩, 0), (⟨3, by omega⟩, 0)]
      ![(⟨1, by omega⟩, 1), (⟨2, by omega⟩, 1), (⟨3, by omega⟩, 1)]
      ![(1 / Real.sqrt 6 : ℂ), 1 / Real.sqrt 6, -2 / Real.sqrt 6] :=
  ⟨Real.pi / 2, hasPerfectMultiStateTransferAt_bookGraph hl⟩

end BookGraph

/-! ### 4. Branch-Lifted Vector Transfer and 27-Vertex Graph -/

section BranchLiftAndTwentySeven

/-- Lift `μ - f(μ)` of a state `μ : V₁ → ℂ` across two embeddings `ι₁ ι₂ : V₁ → V`. -/
def branchLiftVec {V₁ V : Type*} [Fintype V₁] [DecidableEq V] (ι₁ ι₂ : V₁ → V)
    (μ : V₁ → ℂ) : V → ℂ :=
  ∑ x : V₁, μ x • (Pi.single (ι₁ x) 1 - Pi.single (ι₂ x) 1)

theorem branchLiftVec_def {V₁ V : Type*} [Fintype V₁] [DecidableEq V] (ι₁ ι₂ : V₁ → V)
    (μ : V₁ → ℂ) :
    branchLiftVec ι₁ ι₂ μ = ∑ x : V₁, μ x • (Pi.single (ι₁ x) 1 - Pi.single (ι₂ x) 1) := by rfl

theorem branchLiftVec_add {V₁ V : Type*} [Fintype V₁] [DecidableEq V] (ι₁ ι₂ : V₁ → V)
    (μ ζ : V₁ → ℂ) :
    branchLiftVec ι₁ ι₂ (μ + ζ) = branchLiftVec ι₁ ι₂ μ + branchLiftVec ι₁ ι₂ ζ := by
  simp only [branchLiftVec_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem branchLiftVec_sub {V₁ V : Type*} [Fintype V₁] [DecidableEq V] (ι₁ ι₂ : V₁ → V)
    (μ ζ : V₁ → ℂ) :
    branchLiftVec ι₁ ι₂ (μ - ζ) = branchLiftVec ι₁ ι₂ μ - branchLiftVec ι₁ ι₂ ζ := by
  simp only [branchLiftVec_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem branchLiftVec_smul {V₁ V : Type*} [Fintype V₁] [DecidableEq V] (ι₁ ι₂ : V₁ → V)
    (c : ℂ) (μ : V₁ → ℂ) :
    branchLiftVec ι₁ ι₂ (c • μ) = c • branchLiftVec ι₁ ι₂ μ := by
  simp only [branchLiftVec_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

@[simp]
theorem branchLiftVec_single {V₁ V : Type*} [Fintype V₁] [DecidableEq V₁] [DecidableEq V]
    (ι₁ ι₂ : V₁ → V) (a : V₁) :
    branchLiftVec ι₁ ι₂ (Pi.single a 1) = Pi.single (ι₁ a) 1 - Pi.single (ι₂ a) 1 := by
  rw [branchLiftVec_def, Finset.sum_eq_single a]
  · simp
  · intro x _ hxa; simp [Pi.single_eq_of_ne hxa]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Expressing `branchLiftVec ι₁ ι₂ μ` as `√2` times the antisymmetric branch-matrix action
`((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ μ)`. -/
theorem branchLiftVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec {V₁ V : Type*} [Fintype V₁]
    [DecidableEq V] {ι₁ ι₂ : V₁ → V} (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) (μ : V₁ → ℂ) :
    branchLiftVec ι₁ ι₂ μ =
      (Real.sqrt 2 : ℂ) • ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ μ) := by
  classical
  have hdecomp : μ = ∑ x : V₁, μ x • Pi.single x 1 := by
    ext y; simp [Finset.sum_apply, Pi.single_apply]
  have hsingle (x : V₁) :
      Pi.single (ι₁ x) (1 : ℂ) - Pi.single (ι₂ x) 1 = (Real.sqrt 2 : ℂ) •
        ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ Pi.single x 1) := by
    simpa [pairDiffVec_def] using pairDiffVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec hdisj x
  calc branchLiftVec ι₁ ι₂ μ
      = ∑ x : V₁, μ x • ((Real.sqrt 2 : ℂ) •
          ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ Pi.single x 1)) := by
          rw [branchLiftVec_def]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hsingle x]
    _ = (Real.sqrt 2 : ℂ) •
          ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ ∑ x : V₁, μ x • Pi.single x 1) := by
          simp_rw [smul_comm _ (Real.sqrt 2 : ℂ), ← Finset.smul_sum, Matrix.mulVec_sum,
            Matrix.mulVec_smul]
    _ = (Real.sqrt 2 : ℂ) • ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ μ) := by
          rw [← hdecomp]

/-- Intertwining `U_G(t) (μ - f(μ)) = branchLiftVec ι₁ ι₂ (U_{X₁}(t) μ)` for isomorphic
branches `ι₁, ι₂`. -/
theorem IsIsomorphicBranches.quantumWalk_mulVec_branchLiftVec {V₁ V : Type*} [Fintype V₁]
    [Fintype V] [DecidableEq V₁] [DecidableEq V] {X₁ : SimpleGraph V₁} {G : SimpleGraph V}
    [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) (t : ℝ) (μ : V₁ → ℂ) :
    G.quantumWalk t *ᵥ branchLiftVec ι₁ ι₂ μ = branchLiftVec ι₁ ι₂ (X₁.quantumWalk t *ᵥ μ) := by
  rw [branchLiftVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec h.disj μ,
    branchLiftVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec h.disj (X₁.quantumWalk t *ᵥ μ),
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, h.quantumWalk_mul_branchAntiMatrix t,
    ← Matrix.mulVec_mulVec]

/-- **Theorem `2t9`**: if `X₁, X₂` are isomorphic branches of `G` and `X₁` exhibits perfect vector
state transfer from `μ` to `ζ` at time `τ`, then `G` exhibits perfect vector state transfer from
`branchLiftVec ι₁ ι₂ μ` to `branchLiftVec ι₁ ι₂ ζ` at time `τ`. -/
theorem IsIsomorphicBranches.hasPerfectVecStateTransferAt {V₁ V : Type*} [Fintype V₁]
    [Fintype V] [DecidableEq V₁] [DecidableEq V] {X₁ : SimpleGraph V₁} {G : SimpleGraph V}
    [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {μ ζ : V₁ → ℂ} {τ : ℝ}
    (hpst : HasPerfectVecStateTransferAt X₁ μ ζ τ) :
    HasPerfectVecStateTransferAt G (branchLiftVec ι₁ ι₂ μ) (branchLiftVec ι₁ ι₂ ζ) τ := by
  rw [hasPerfectVecStateTransferAt_def] at hpst ⊢
  obtain ⟨hτ, γ, hγ, hmul⟩ := hpst
  exact ⟨hτ, γ, hγ, by rw [h.quantumWalk_mulVec_branchLiftVec, hmul, branchLiftVec_smul]⟩

/-- Existence form of **Theorem `2t9`**. -/
theorem IsIsomorphicBranches.hasPerfectVecStateTransfer {V₁ V : Type*} [Fintype V₁]
    [Fintype V] [DecidableEq V₁] [DecidableEq V] {X₁ : SimpleGraph V₁} {G : SimpleGraph V}
    [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {μ ζ : V₁ → ℂ}
    (hpst : HasPerfectVecStateTransfer X₁ μ ζ) :
    HasPerfectVecStateTransfer G (branchLiftVec ι₁ ι₂ μ) (branchLiftVec ι₁ ι₂ ζ) := by
  rw [hasPerfectVecStateTransfer_def] at hpst ⊢
  obtain ⟨τ, hτ⟩ := hpst
  exact ⟨τ, h.hasPerfectVecStateTransferAt hτ⟩

/-- Perfect vector state transfer on `C_6` at time `π` between `e_2 + (1/2) e_4` and
`e_0 + (1/2) e_4` (vertices `a_1 + (1/2) b_1` and `c_1 + (1/2) b_1` in Figure `2Fig7`). -/
theorem hasPerfectVecStateTransferAt_cycleGraph_six :
    HasPerfectVecStateTransferAt (SimpleGraph.cycleGraph 6)
      (Pi.single 2 1 + (1 / 2 : ℂ) • Pi.single 4 1)
      (Pi.single 0 1 + (1 / 2 : ℂ) • Pi.single 4 1) Real.pi := by
  rw [hasPerfectVecStateTransferAt_def]
  refine ⟨Real.pi_pos, 1, by simp, ?_⟩
  let v2 : Fin 6 → ℝ := fun u ↦ ((![1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) u : ℝ)
  let vm2 : Fin 6 → ℝ := fun u ↦ ((![1, -1, 1, -1, 1, -1] : Fin 6 → ℤ) u : ℝ)
  let v1 : Fin 6 → ℝ := fun u ↦ ((![1, 0, -1, -1, 0, 1] : Fin 6 → ℤ) u : ℝ)
  let vm1 : Fin 6 → ℝ := fun u ↦ ((![1, 0, -1, 1, 0, -1] : Fin 6 → ℤ) u : ℝ)
  have hlift {v : Fin 6 → ℤ} {k : ℤ} (h : (SimpleGraph.cycleGraph 6).adjMatrix ℤ *ᵥ v = k • v) :
      (SimpleGraph.cycleGraph 6).adjMatrix ℝ *ᵥ (fun u ↦ (v u : ℝ)) =
        (k : ℝ) • (fun u ↦ (v u : ℝ)) := by
    funext i
    simpa [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply] using
      congrArg ((↑) : ℤ → ℝ) (congrFun h i)
  have hv2 := hlift (v := ![1, 1, 1, 1, 1, 1]) (k := 2) (by decide)
  have hvm2 := hlift (v := ![1, -1, 1, -1, 1, -1]) (k := -2) (by decide)
  have hv1 := hlift (v := ![1, 0, -1, -1, 0, 1]) (k := 1) (by decide)
  have hvm1 := hlift (v := ![1, 0, -1, 1, 0, -1]) (k := -1) (by decide)
  have hdecomp : (Pi.single (2 : Fin 6) 1 + (1 / 2 : ℂ) • Pi.single 4 1) =
      (1 / 4 : ℂ) • (fun u ↦ (v2 u : ℂ)) + (1 / 4 : ℂ) • (fun u ↦ (vm2 u : ℂ)) -
        (1 / 4 : ℂ) • (fun u ↦ (v1 u : ℂ)) - (1 / 4 : ℂ) • (fun u ↦ (vm1 u : ℂ)) := by
    funext i; fin_cases i <;> simp [v2, vm2, v1, vm1] <;> norm_num
  have hexp2 : Complex.exp (Complex.I * (Real.pi : ℂ) * ((2 : ℤ) : ℝ)) = 1 := by
    rw [show Complex.I * (Real.pi : ℂ) * (((2 : ℤ) : ℝ) : ℂ) =
      (1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  have hexpm2 : Complex.exp (Complex.I * (Real.pi : ℂ) * (((-2 : ℤ) : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * (Real.pi : ℂ) * (((-2 : ℤ) : ℝ) : ℂ) =
      (-1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  have hexp1 : Complex.exp (Complex.I * (Real.pi : ℂ) * (((1 : ℤ) : ℝ) : ℂ)) = -1 := by
    rw [show Complex.I * (Real.pi : ℂ) * (((1 : ℤ) : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hexpm1 : Complex.exp (Complex.I * (Real.pi : ℂ) * (((-1 : ℤ) : ℝ) : ℂ)) = -1 := by
    rw [show Complex.I * (Real.pi : ℂ) * (((-1 : ℤ) : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hdecomp, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
    SimpleGraph.quantumWalk_mulVec_of_adjMatrix_mulVec (SimpleGraph.cycleGraph 6) hv2,
    SimpleGraph.quantumWalk_mulVec_of_adjMatrix_mulVec (SimpleGraph.cycleGraph 6) hvm2,
    SimpleGraph.quantumWalk_mulVec_of_adjMatrix_mulVec (SimpleGraph.cycleGraph 6) hv1,
    SimpleGraph.quantumWalk_mulVec_of_adjMatrix_mulVec (SimpleGraph.cycleGraph 6) hvm1,
    hexp2, hexpm2, hexp1, hexpm1]
  funext i; fin_cases i <;> simp <;> norm_num

/-- Existence form of perfect vector state transfer on `C_6`. -/
theorem hasPerfectVecStateTransfer_cycleGraph_six :
    HasPerfectVecStateTransfer (SimpleGraph.cycleGraph 6)
      (Pi.single 2 1 + (1 / 2 : ℂ) • Pi.single 4 1)
      (Pi.single 0 1 + (1 / 2 : ℂ) • Pi.single 4 1) :=
  ⟨Real.pi, hasPerfectVecStateTransferAt_cycleGraph_six⟩

/-- One 13-vertex component of `G \ {w}` in Figure `2Fig7`: two disjoint `C_6` cycles joined via
their `2`-vertices `(0, 2)` and `(1, 2)` to a single hub vertex `Sum.inr ()`. -/
def twoCycleHubGraph : SimpleGraph ((Fin 2 × Fin 6) ⊕ Unit) where
  Adj x y := match x, y with
    | Sum.inl (k₁, r₁), Sum.inl (k₂, r₂) => k₁ = k₂ ∧ (SimpleGraph.cycleGraph 6).Adj r₁ r₂
    | Sum.inl (_, r), Sum.inr () => r = 2
    | Sum.inr (), Sum.inl (_, r) => r = 2
    | Sum.inr (), Sum.inr () => False
  symm := ⟨fun x y h ↦ by
    rcases x with ⟨k₁, r₁⟩ | ⟨⟩ <;> rcases y with ⟨k₂, r₂⟩ | ⟨⟩ <;>
      first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with ⟨k, r⟩ | ⟨⟩ <;> first | exact (SimpleGraph.cycleGraph 6).loopless.irrefl r h.2 |
      exact h⟩

theorem twoCycleHubGraph_def :
    twoCycleHubGraph.Adj = fun x y ↦ match x, y with
      | Sum.inl (k₁, r₁), Sum.inl (k₂, r₂) => k₁ = k₂ ∧ (SimpleGraph.cycleGraph 6).Adj r₁ r₂
      | Sum.inl (_, r), Sum.inr () => r = 2
      | Sum.inr (), Sum.inl (_, r) => r = 2
      | Sum.inr (), Sum.inr () => False := by rfl

@[simp, grind =]
theorem twoCycleHubGraph_adj_inl_inl (k₁ k₂ : Fin 2) (r₁ r₂ : Fin 6) :
    twoCycleHubGraph.Adj (Sum.inl (k₁, r₁)) (Sum.inl (k₂, r₂)) ↔
      k₁ = k₂ ∧ (SimpleGraph.cycleGraph 6).Adj r₁ r₂ := Iff.rfl

@[simp, grind =]
theorem twoCycleHubGraph_adj_inl_inr (k : Fin 2) (r : Fin 6) (u : Unit) :
    twoCycleHubGraph.Adj (Sum.inl (k, r)) (Sum.inr u) ↔ r = 2 := by cases u; rfl

@[simp, grind =]
theorem twoCycleHubGraph_adj_inr_inl (u : Unit) (k : Fin 2) (r : Fin 6) :
    twoCycleHubGraph.Adj (Sum.inr u) (Sum.inl (k, r)) ↔ r = 2 := by cases u; rfl

theorem twoCycleHubGraph_adj_inr_inr (u v : Unit) :
    ¬ twoCycleHubGraph.Adj (Sum.inr u) (Sum.inr v) := by cases u; cases v; exact id

instance instDecidableRelTwoCycleHubGraphAdj : DecidableRel twoCycleHubGraph.Adj
  | Sum.inl (k₁, r₁), Sum.inl (k₂, r₂) => decidable_of_iff
      (k₁ = k₂ ∧ (SimpleGraph.cycleGraph 6).Adj r₁ r₂)
      (twoCycleHubGraph_adj_inl_inl k₁ k₂ r₁ r₂).symm
  | Sum.inl (k, r), Sum.inr u =>
      decidable_of_iff (r = 2) (twoCycleHubGraph_adj_inl_inr k r u).symm
  | Sum.inr u, Sum.inl (k, r) =>
      decidable_of_iff (r = 2) (twoCycleHubGraph_adj_inr_inl u k r).symm
  | Sum.inr u, Sum.inr v => isFalse (twoCycleHubGraph_adj_inr_inr u v)

/-- The two `C_6` cycles form isomorphic branches of `twoCycleHubGraph`. -/
theorem isIsomorphicBranches_twoCycleHubGraph :
    IsIsomorphicBranches (SimpleGraph.cycleGraph 6) twoCycleHubGraph
      (fun r ↦ Sum.inl (0, r)) (fun r ↦ Sum.inl (1, r)) := by
  rw [isIsomorphicBranches_def]
  refine ⟨fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2,
    fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2, fun _ _ h ↦ by simp at h,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ hadj ↦ by simp at hadj, ?_⟩
  rintro x (⟨k, s⟩ | u) hy₁ hy₂
  · fin_cases k <;> first | exact absurd rfl (hy₁ s) | exact absurd rfl (hy₂ s)
  · simp

/-- Perfect vector state transfer in `twoCycleHubGraph` at time `π`. -/
theorem hasPerfectVecStateTransferAt_twoCycleHubGraph :
    HasPerfectVecStateTransferAt twoCycleHubGraph
      (Pi.single (Sum.inl (0, 2)) 1 - Pi.single (Sum.inl (1, 2)) 1 +
        (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1))
      (Pi.single (Sum.inl (0, 0)) 1 - Pi.single (Sum.inl (1, 0)) 1 +
        (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1))
      Real.pi := by
  simpa only [branchLiftVec_add, branchLiftVec_smul, branchLiftVec_single] using
    isIsomorphicBranches_twoCycleHubGraph.hasPerfectVecStateTransferAt
      hasPerfectVecStateTransferAt_cycleGraph_six

/-- Existence form of perfect vector state transfer in `twoCycleHubGraph`. -/
theorem hasPerfectVecStateTransfer_twoCycleHubGraph :
    HasPerfectVecStateTransfer twoCycleHubGraph
      (Pi.single (Sum.inl (0, 2)) 1 - Pi.single (Sum.inl (1, 2)) 1 +
        (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1))
      (Pi.single (Sum.inl (0, 0)) 1 - Pi.single (Sum.inl (1, 0)) 1 +
        (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1)) :=
  ⟨Real.pi, hasPerfectVecStateTransferAt_twoCycleHubGraph⟩

/-- The 26-vertex graph `G \ {w}` obtained by deleting `w` from Figure `2Fig7`. -/
def twentySevenGraphMinusW : SimpleGraph ((Fin 4 × Fin 6) ⊕ Fin 2) where
  Adj x y := match x, y with
    | Sum.inl (k₁, r₁), Sum.inl (k₂, r₂) => k₁ = k₂ ∧ (SimpleGraph.cycleGraph 6).Adj r₁ r₂
    | Sum.inl (k, r), Sum.inr i =>
        r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3)))
    | Sum.inr i, Sum.inl (k, r) =>
        r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3)))
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with ⟨k₁, r₁⟩ | i <;> rcases y with ⟨k₂, r₂⟩ | j <;>
      first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with ⟨k, r⟩ | i <;> first | exact (SimpleGraph.cycleGraph 6).loopless.irrefl r h.2 |
      exact h⟩

theorem twentySevenGraphMinusW_def :
    twentySevenGraphMinusW.Adj = fun x y ↦ match x, y with
      | Sum.inl (k₁, r₁), Sum.inl (k₂, r₂) => k₁ = k₂ ∧ (SimpleGraph.cycleGraph 6).Adj r₁ r₂
      | Sum.inl (k, r), Sum.inr i =>
          r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3)))
      | Sum.inr i, Sum.inl (k, r) =>
          r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3)))
      | Sum.inr _, Sum.inr _ => False := by rfl

@[simp, grind =]
theorem twentySevenGraphMinusW_adj_inl_inl (k₁ k₂ : Fin 4) (r₁ r₂ : Fin 6) :
    twentySevenGraphMinusW.Adj (Sum.inl (k₁, r₁)) (Sum.inl (k₂, r₂)) ↔
      k₁ = k₂ ∧ (SimpleGraph.cycleGraph 6).Adj r₁ r₂ := Iff.rfl

@[simp, grind =]
theorem twentySevenGraphMinusW_adj_inl_inr (k : Fin 4) (r : Fin 6) (i : Fin 2) :
    twentySevenGraphMinusW.Adj (Sum.inl (k, r)) (Sum.inr i) ↔
      r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3))) := Iff.rfl

@[simp, grind =]
theorem twentySevenGraphMinusW_adj_inr_inl (i : Fin 2) (k : Fin 4) (r : Fin 6) :
    twentySevenGraphMinusW.Adj (Sum.inr i) (Sum.inl (k, r)) ↔
      r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3))) := Iff.rfl

@[simp]
theorem twentySevenGraphMinusW_adj_inr_inr (i j : Fin 2) :
    ¬ twentySevenGraphMinusW.Adj (Sum.inr i) (Sum.inr j) := id

instance instDecidableRelTwentySevenGraphMinusWAdj : DecidableRel twentySevenGraphMinusW.Adj
  | Sum.inl (k₁, r₁), Sum.inl (k₂, r₂) => decidable_of_iff
      (k₁ = k₂ ∧ (SimpleGraph.cycleGraph 6).Adj r₁ r₂)
      (twentySevenGraphMinusW_adj_inl_inl k₁ k₂ r₁ r₂).symm
  | Sum.inl (k, r), Sum.inr i => decidable_of_iff
      (r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3))))
      (twentySevenGraphMinusW_adj_inl_inr k r i).symm
  | Sum.inr i, Sum.inl (k, r) => decidable_of_iff
      (r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3))))
      (twentySevenGraphMinusW_adj_inr_inl i k r).symm
  | Sum.inr i, Sum.inr j => isFalse (twentySevenGraphMinusW_adj_inr_inr i j)

/-- The first two `C_6` copies form isomorphic branches of `twentySevenGraphMinusW`
(`G \ {w}`). -/
theorem isIsomorphicBranches_twentySevenGraphMinusW :
    IsIsomorphicBranches (SimpleGraph.cycleGraph 6) twentySevenGraphMinusW
      (fun r ↦ Sum.inl (0, r)) (fun r ↦ Sum.inl (1, r)) := by
  rw [isIsomorphicBranches_def]
  refine ⟨fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2,
    fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2, fun _ _ h ↦ by simp at h,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ hadj ↦ by simp at hadj, ?_⟩
  rintro x (⟨k, s⟩ | i) hy₁ hy₂
  · fin_cases k <;> first | exact absurd rfl (hy₁ s) | exact absurd rfl (hy₂ s) | simp
  · fin_cases i <;> simp

/-- Perfect vector state transfer in `G \ {w}` (`twentySevenGraphMinusW`) at time `π` between
`e_{a_1} - e_{a_2} + (1/2)(e_{b_1} - e_{b_2})` and
`e_{c_1} - e_{c_2} + (1/2)(e_{b_1} - e_{b_2})`. -/
theorem hasPerfectVecStateTransferAt_twentySevenGraphMinusW :
    HasPerfectVecStateTransferAt twentySevenGraphMinusW
      (Pi.single (Sum.inl (0, 2)) 1 - Pi.single (Sum.inl (1, 2)) 1 +
        (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1))
      (Pi.single (Sum.inl (0, 0)) 1 - Pi.single (Sum.inl (1, 0)) 1 +
        (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1))
      Real.pi := by
  simpa only [branchLiftVec_add, branchLiftVec_smul, branchLiftVec_single] using
    isIsomorphicBranches_twentySevenGraphMinusW.hasPerfectVecStateTransferAt
      hasPerfectVecStateTransferAt_cycleGraph_six

/-- Existence form of perfect vector state transfer in `G \ {w}` (`twentySevenGraphMinusW`). -/
theorem hasPerfectVecStateTransfer_twentySevenGraphMinusW :
    HasPerfectVecStateTransfer twentySevenGraphMinusW
      (Pi.single (Sum.inl (0, 2)) 1 - Pi.single (Sum.inl (1, 2)) 1 +
        (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1))
      (Pi.single (Sum.inl (0, 0)) 1 - Pi.single (Sum.inl (1, 0)) 1 +
        (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1)) :=
  ⟨Real.pi, hasPerfectVecStateTransferAt_twentySevenGraphMinusW⟩

/-- The 27-vertex graph `G` from Figure `2Fig7`: four copies of `C_6` (`Fin 4 × Fin 6`) plus
three bridge vertices `Sum.inr 0 = u`, `Sum.inr 1 = v`, `Sum.inr 2 = w`, with `u ~ (0, 2),
(1, 2), w` and `v ~ (2, 2), (3, 2), w`. -/
def twentySevenGraph : SimpleGraph ((Fin 4 × Fin 6) ⊕ Fin 3) where
  Adj x y := match x, y with
    | Sum.inl (k₁, r₁), Sum.inl (k₂, r₂) => k₁ = k₂ ∧ (SimpleGraph.cycleGraph 6).Adj r₁ r₂
    | Sum.inl (k, r), Sum.inr i =>
        r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3)))
    | Sum.inr i, Sum.inl (k, r) =>
        r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3)))
    | Sum.inr i, Sum.inr j => (i = 2 ∧ (j = 0 ∨ j = 1)) ∨ (j = 2 ∧ (i = 0 ∨ i = 1))
  symm := ⟨fun x y h ↦ by
    rcases x with ⟨k₁, r₁⟩ | i <;> rcases y with ⟨k₂, r₂⟩ | j <;>
      first | exact h | exact h.symm | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with ⟨k, r⟩ | i
    · exact (SimpleGraph.cycleGraph 6).loopless.irrefl r h.2
    · fin_cases i <;> simp at h⟩

theorem twentySevenGraph_def :
    twentySevenGraph.Adj = fun x y ↦ match x, y with
      | Sum.inl (k₁, r₁), Sum.inl (k₂, r₂) => k₁ = k₂ ∧ (SimpleGraph.cycleGraph 6).Adj r₁ r₂
      | Sum.inl (k, r), Sum.inr i =>
          r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3)))
      | Sum.inr i, Sum.inl (k, r) =>
          r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3)))
      | Sum.inr i, Sum.inr j =>
          (i = 2 ∧ (j = 0 ∨ j = 1)) ∨ (j = 2 ∧ (i = 0 ∨ i = 1)) := by rfl

@[simp, grind =]
theorem twentySevenGraph_adj_inl_inl (k₁ k₂ : Fin 4) (r₁ r₂ : Fin 6) :
    twentySevenGraph.Adj (Sum.inl (k₁, r₁)) (Sum.inl (k₂, r₂)) ↔
      k₁ = k₂ ∧ (SimpleGraph.cycleGraph 6).Adj r₁ r₂ := Iff.rfl

@[simp, grind =]
theorem twentySevenGraph_adj_inl_inr (k : Fin 4) (r : Fin 6) (i : Fin 3) :
    twentySevenGraph.Adj (Sum.inl (k, r)) (Sum.inr i) ↔
      r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3))) := Iff.rfl

@[simp, grind =]
theorem twentySevenGraph_adj_inr_inl (i : Fin 3) (k : Fin 4) (r : Fin 6) :
    twentySevenGraph.Adj (Sum.inr i) (Sum.inl (k, r)) ↔
      r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3))) := Iff.rfl

@[simp, grind =]
theorem twentySevenGraph_adj_inr_inr (i j : Fin 3) :
    twentySevenGraph.Adj (Sum.inr i) (Sum.inr j) ↔
      (i = 2 ∧ (j = 0 ∨ j = 1)) ∨ (j = 2 ∧ (i = 0 ∨ i = 1)) := Iff.rfl

instance instDecidableRelTwentySevenGraphAdj : DecidableRel twentySevenGraph.Adj
  | Sum.inl (k₁, r₁), Sum.inl (k₂, r₂) => decidable_of_iff
      (k₁ = k₂ ∧ (SimpleGraph.cycleGraph 6).Adj r₁ r₂)
      (twentySevenGraph_adj_inl_inl k₁ k₂ r₁ r₂).symm
  | Sum.inl (k, r), Sum.inr i => decidable_of_iff
      (r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3))))
      (twentySevenGraph_adj_inl_inr k r i).symm
  | Sum.inr i, Sum.inl (k, r) => decidable_of_iff
      (r = 2 ∧ ((i = 0 ∧ (k = 0 ∨ k = 1)) ∨ (i = 1 ∧ (k = 2 ∨ k = 3))))
      (twentySevenGraph_adj_inr_inl i k r).symm
  | Sum.inr i, Sum.inr j => decidable_of_iff
      ((i = 2 ∧ (j = 0 ∨ j = 1)) ∨ (j = 2 ∧ (i = 0 ∨ i = 1)))
      (twentySevenGraph_adj_inr_inr i j).symm

/-- Branch 1 of `twoCycleHubGraph` in `twentySevenGraph` (cycles `0, 1`, hub `u`). -/
def twentySevenBranch₁ : (Fin 2 × Fin 6) ⊕ Unit → (Fin 4 × Fin 6) ⊕ Fin 3
  | Sum.inl (k, r) => Sum.inl (⟨k.1, by omega⟩, r)
  | Sum.inr () => Sum.inr 0

@[simp] theorem twentySevenBranch₁_inl (k : Fin 2) (r : Fin 6) :
    twentySevenBranch₁ (Sum.inl (k, r)) = Sum.inl (⟨k.1, by omega⟩, r) := by rfl

@[simp] theorem twentySevenBranch₁_inr (u : Unit) :
    twentySevenBranch₁ (Sum.inr u) = Sum.inr 0 := by rfl

/-- Branch 2 of `twoCycleHubGraph` in `twentySevenGraph` (cycles `2, 3`, hub `v`). -/
def twentySevenBranch₂ : (Fin 2 × Fin 6) ⊕ Unit → (Fin 4 × Fin 6) ⊕ Fin 3
  | Sum.inl (k, r) => Sum.inl (⟨k.1 + 2, by omega⟩, r)
  | Sum.inr () => Sum.inr 1

@[simp] theorem twentySevenBranch₂_inl (k : Fin 2) (r : Fin 6) :
    twentySevenBranch₂ (Sum.inl (k, r)) = Sum.inl (⟨k.1 + 2, by omega⟩, r) := by rfl

@[simp] theorem twentySevenBranch₂_inr (u : Unit) :
    twentySevenBranch₂ (Sum.inr u) = Sum.inr 1 := by rfl

/-- Two copies of `twoCycleHubGraph` form isomorphic branches of `twentySevenGraph`. -/
theorem isIsomorphicBranches_twentySevenGraph :
    IsIsomorphicBranches twoCycleHubGraph twentySevenGraph
      twentySevenBranch₁ twentySevenBranch₂ := by
  rw [isIsomorphicBranches_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨k₁, r₁⟩ | u) (⟨k₂, r₂⟩ | v) h
    · simp only [twentySevenBranch₁_inl, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at h
      exact congrArg Sum.inl (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    · simp at h
    · simp at h
    · rfl
  · rintro (⟨k₁, r₁⟩ | u) (⟨k₂, r₂⟩ | v) h
    · simp only [twentySevenBranch₂_inl, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at h
      have hk : k₁.1 = k₂.1 := by omega
      exact congrArg Sum.inl (Prod.ext (Fin.ext hk) (Fin.ext h.2))
    · simp at h
    · simp at h
    · rfl
  · rintro (⟨k₁, r₁⟩ | u) (⟨k₂, r₂⟩ | v) h
    · simp only [twentySevenBranch₁_inl, twentySevenBranch₂_inl, Sum.inl.injEq, Prod.mk.injEq,
        Fin.ext_iff] at h; omega
    · simp at h
    · simp at h
    · simp at h
  · rintro (⟨k₁, r₁⟩ | u) (⟨k₂, r₂⟩ | v)
    · simp [Fin.ext_iff]
    · simp only [twentySevenBranch₁_inl, twentySevenBranch₁_inr, twentySevenGraph_adj_inl_inr,
        twoCycleHubGraph_adj_inl_inr]; fin_cases k₁ <;> simp
    · simp only [twentySevenBranch₁_inr, twentySevenBranch₁_inl, twentySevenGraph_adj_inr_inl,
        twoCycleHubGraph_adj_inr_inl]; fin_cases k₂ <;> simp
    · simp
  · rintro (⟨k₁, r₁⟩ | u) (⟨k₂, r₂⟩ | v)
    · simp [Fin.ext_iff]
    · simp only [twentySevenBranch₂_inl, twentySevenBranch₂_inr, twentySevenGraph_adj_inl_inr,
        twoCycleHubGraph_adj_inl_inr]; fin_cases k₁ <;> simp
    · simp only [twentySevenBranch₂_inr, twentySevenBranch₂_inl, twentySevenGraph_adj_inr_inl,
        twoCycleHubGraph_adj_inr_inl]; fin_cases k₂ <;> simp
    · simp
  · rintro (⟨k₁, r₁⟩ | u) (⟨k₂, r₂⟩ | v)
    · simp only [twentySevenBranch₁_inl, twentySevenBranch₂_inl, twentySevenGraph_adj_inl_inl,
        Fin.ext_iff]; omega
    · simp only [twentySevenBranch₁_inl, twentySevenBranch₂_inr, twentySevenGraph_adj_inl_inr]
      fin_cases k₁ <;> simp
    · simp only [twentySevenBranch₁_inr, twentySevenBranch₂_inl, twentySevenGraph_adj_inr_inl]
      fin_cases k₂ <;> simp
    · simp
  · intro x y hy₁ hy₂
    rcases y with ⟨k', s⟩ | i
    · fin_cases k' <;> first | exact absurd rfl (hy₁ (Sum.inl (0, s))) |
        exact absurd rfl (hy₁ (Sum.inl (1, s))) | exact absurd rfl (hy₂ (Sum.inl (0, s))) |
        exact absurd rfl (hy₂ (Sum.inl (1, s)))
    · fin_cases i <;> first | exact absurd rfl (hy₁ (Sum.inr ())) |
        exact absurd rfl (hy₂ (Sum.inr ())) | (rcases x with ⟨k, r⟩ | u <;> simp)

/-- Perfect vector state transfer in the 27-vertex graph `2Fig7` (`twentySevenGraph`) at time `π`
between `e_{a_1} - e_{a_2} - e_{a_3} + e_{a_4} + (1/2)(e_{b_1} - e_{b_2} - e_{b_3} + e_{b_4})`
and `e_{c_1} - e_{c_2} - e_{c_3} + e_{c_4} + (1/2)(e_{b_1} - e_{b_2} - e_{b_3} + e_{b_4})`. -/
theorem hasPerfectVecStateTransferAt_twentySevenGraph :
    HasPerfectVecStateTransferAt twentySevenGraph
      ((Pi.single (Sum.inl (0, 2)) 1 - Pi.single (Sum.inl (1, 2)) 1 -
          Pi.single (Sum.inl (2, 2)) 1 + Pi.single (Sum.inl (3, 2)) 1) +
        (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1 -
          Pi.single (Sum.inl (2, 4)) 1 + Pi.single (Sum.inl (3, 4)) 1))
      ((Pi.single (Sum.inl (0, 0)) 1 - Pi.single (Sum.inl (1, 0)) 1 -
          Pi.single (Sum.inl (2, 0)) 1 + Pi.single (Sum.inl (3, 0)) 1) +
        (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1 -
          Pi.single (Sum.inl (2, 4)) 1 + Pi.single (Sum.inl (3, 4)) 1))
      Real.pi := by
  have h := isIsomorphicBranches_twentySevenGraph.hasPerfectVecStateTransferAt
    hasPerfectVecStateTransferAt_twoCycleHubGraph
  have h00 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 4) = 0 := rfl
  have h01 : (⟨(1 : Fin 2).1, by omega⟩ : Fin 4) = 1 := rfl
  have h10 : (⟨(0 : Fin 2).1 + 2, by omega⟩ : Fin 4) = 2 := rfl
  have h11 : (⟨(1 : Fin 2).1 + 2, by omega⟩ : Fin 4) = 3 := rfl
  have hlift (r : Fin 6) :
      branchLiftVec twentySevenBranch₁ twentySevenBranch₂
          (Pi.single (Sum.inl (0, r)) 1 - Pi.single (Sum.inl (1, r)) 1 +
            (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1)) =
        (Pi.single (Sum.inl (0, r)) 1 - Pi.single (Sum.inl (1, r)) 1 -
            Pi.single (Sum.inl (2, r)) 1 + Pi.single (Sum.inl (3, r)) 1) +
          (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1 -
            Pi.single (Sum.inl (2, 4)) 1 + Pi.single (Sum.inl (3, 4)) 1) := by
    simp only [branchLiftVec_add, branchLiftVec_sub, branchLiftVec_smul, branchLiftVec_single,
      twentySevenBranch₁_inl, twentySevenBranch₂_inl, h00, h01, h10, h11]
    congr 1 <;> [abel; (congr 1; abel)]
  simpa only [hlift 2, hlift 0] using h

/-- Existence form of perfect vector state transfer in `twentySevenGraph` (`2Fig7`). -/
theorem hasPerfectVecStateTransfer_twentySevenGraph :
    HasPerfectVecStateTransfer twentySevenGraph
      ((Pi.single (Sum.inl (0, 2)) 1 - Pi.single (Sum.inl (1, 2)) 1 -
          Pi.single (Sum.inl (2, 2)) 1 + Pi.single (Sum.inl (3, 2)) 1) +
        (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1 -
          Pi.single (Sum.inl (2, 4)) 1 + Pi.single (Sum.inl (3, 4)) 1))
      ((Pi.single (Sum.inl (0, 0)) 1 - Pi.single (Sum.inl (1, 0)) 1 -
          Pi.single (Sum.inl (2, 0)) 1 + Pi.single (Sum.inl (3, 0)) 1) +
        (1 / 2 : ℂ) • (Pi.single (Sum.inl (0, 4)) 1 - Pi.single (Sum.inl (1, 4)) 1 -
          Pi.single (Sum.inl (2, 4)) 1 + Pi.single (Sum.inl (3, 4)) 1)) :=
  ⟨Real.pi, hasPerfectVecStateTransferAt_twentySevenGraph⟩

end BranchLiftAndTwentySeven

end Papers.arxiv_2402_07078
