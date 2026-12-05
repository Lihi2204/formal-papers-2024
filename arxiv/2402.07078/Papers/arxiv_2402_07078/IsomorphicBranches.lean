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
public import Papers.arxiv_2402_07078.EquitablePart

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Pair State Transfer on Isomorphic Branches

This module formalizes isomorphic branches in weighted and simple graphs, the switching
involution `\hat{f}`, the antisymmetric branch-state basis `\mathcal{B}`, the spectral evolution
formula (`\label{2t1}`, Eq. `\eqref{e00}`), block-diagonalization of the quantum walk along
orbit-compatible equitable partitions, forward and converse bridges for PPST and
pair-PGST, sedentary pair-state obstructions, and pair fractional
revival (including the `P_9` witness from `P_4`) from Sections 3 and 5 of Hiranmoy Pal and Sarojini
Mohapatra, *Quantum pair state transfer on isomorphic branches* (`arXiv:2402.07078`), proved under
standard Lean axioms.

## Main declarations

- **Isomorphic branches**: `IsWeightedIsomorphicBranches`, `IsIsomorphicBranches`,
  `IsIsomorphicBranches.weighted`, `isIsomorphicBranches_iff_weighted`,
  `IsIsomorphicBranches.of_iso`, `IsWeightedIsomorphicBranches.symm_branches`,
  `IsIsomorphicBranches.symm_branches`.
- **Switching involution & antisymmetric basis**: `branchSwapFun`, `branchSwapEquiv`,
  `IsWeightedIsomorphicBranches.isWeightAut_branchSwapEquiv`,
  `IsIsomorphicBranches.branchSwapIso`, `branchSwapMatrix`, `branchAntiMatrix`,
  `transpose_branchAntiMatrix_mul_self`, `IsWeightedIsomorphicBranches.mul_branchAntiMatrix`,
  `IsWeightedIsomorphicBranches.quantumWalk_mul_branchAntiMatrix`,
  `IsIsomorphicBranches.quantumWalk_mul_branchAntiMatrix`.
- **Evolution & block-diagonalization**:
  `branchEmbeddedSpectralProj`,
  `IsIsomorphicBranches.quantumWalk_mulVec_pairDiffVec_eq_sub_perm_sum_spectralProj`,
  `branchEquitableMatrix`, `transpose_branchEquitableMatrix_mul_self`,
  `IsWeightedIsomorphicBranches.conj_branchEquitableMatrix_quantumWalk`,
  `IsIsomorphicBranches.conj_branchEquitableMatrix_quantumWalk`, `branchOrbitMap`,
  `isEquitablePartition_branchOrbitMap`.
- **PPST & pair-PGST transfer**:
  `IsIsomorphicBranches.hasPerfectPairStateTransferAt`,
  `IsIsomorphicBranches.hasPerfectPairStateTransfer`,
  `IsIsomorphicBranches.hasPrettyGoodPairStateTransferWith`,
  `IsIsomorphicBranches.hasPrettyGoodPairStateTransfer`,
  `IsIsomorphicBranches.exists_hasPrettyGoodStateTransfer_of_pair`.
- **Sedentariness & fractional revival**: `IsSedentaryVertex`,
  `isSedentaryVertex_iff_le_csInf`, `IsSedentaryVertex.not_hasPrettyGoodStateTransfer`,
  `IsIsomorphicBranches.not_hasPrettyGoodPairStateTransfer_of_sedentary`,
  `HasPairFractionalRevivalAt`, `HasPairFractionalRevival`,
  `IsIsomorphicBranches.hasPairFractionalRevivalAt`,
  `IsIsomorphicBranches.hasPairFractionalRevival`,
  `hasPairFractionalRevivalAt_pathGraph_nine`, `hasPairFractionalRevival_pathGraph_nine`.

## Source correspondence

Corresponds to `QPST_on_isomrphic_branches.tex`, Section 3
(`\label{2s_3}`, lines 195–244 and 348–365) and Section 5 (`\label{2l4}`, lines 582–590):
- Lemma 4 (`\label{2t1}`, Eq. `\eqref{e00}`, lines 198–218):
  `IsIsomorphicBranches.quantumWalk_mulVec_pairDiffVec_eq_sub_perm_sum_spectralProj`.
- Theorem 2 (`\label{2c2}`, lines 222–243):
  `IsWeightedIsomorphicBranches.conj_branchEquitableMatrix_quantumWalk`,
  `IsIsomorphicBranches.conj_branchEquitableMatrix_quantumWalk`.
- Corollary 6 (`\label{3c3}`, lines 348–354): `IsSedentaryVertex`,
  `IsIsomorphicBranches.not_hasPrettyGoodPairStateTransfer_of_sedentary`.
- Corollary 7 & `P_9` revival (lines 358–364): `HasPairFractionalRevivalAt`,
  `IsIsomorphicBranches.hasPairFractionalRevivalAt`, `hasPairFractionalRevivalAt_pathGraph_nine`.
- Lemma 8 (`\label{2l4}`, lines 587–589):
  `IsIsomorphicBranches.exists_hasPrettyGoodStateTransfer_of_pair`.

## Formalization notes

None.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2402_07078

/-! ### 1. Isomorphic Branches in Weighted and Simple Graphs -/

section BranchDefs

/-- Two embeddings `ι₁ ι₂ : V₁ → V` exhibit `A₁ : Matrix V₁ V₁ ℝ` as **weighted isomorphic
branches** of `A : Matrix V V ℝ` if `ι₁, ι₂` are injective with disjoint images, both induce `A₁`,
have zero cross-weights `A (ι₁ x) (ι₂ y) = 0`, and share identical weights `A (ι₁ x) y = A (ι₂ x) y`
to every vertex `y` outside `range ι₁ ∪ range ι₂`. -/
def IsWeightedIsomorphicBranches {V₁ V : Type*} (A₁ : Matrix V₁ V₁ ℝ) (A : Matrix V V ℝ)
    (ι₁ ι₂ : V₁ → V) : Prop :=
  Function.Injective ι₁ ∧ Function.Injective ι₂ ∧ (∀ x y : V₁, ι₁ x ≠ ι₂ y) ∧
    (∀ x y : V₁, A (ι₁ x) (ι₁ y) = A₁ x y) ∧
    (∀ x y : V₁, A (ι₂ x) (ι₂ y) = A₁ x y) ∧
    (∀ x y : V₁, A (ι₁ x) (ι₂ y) = 0) ∧
    (∀ (x : V₁) (y : V),
      (∀ z : V₁, y ≠ ι₁ z) → (∀ z : V₁, y ≠ ι₂ z) → A (ι₁ x) y = A (ι₂ x) y)

theorem isWeightedIsomorphicBranches_def {V₁ V : Type*} (A₁ : Matrix V₁ V₁ ℝ)
    (A : Matrix V V ℝ) (ι₁ ι₂ : V₁ → V) :
    IsWeightedIsomorphicBranches A₁ A ι₁ ι₂ ↔
      Function.Injective ι₁ ∧ Function.Injective ι₂ ∧ (∀ x y : V₁, ι₁ x ≠ ι₂ y) ∧
        (∀ x y : V₁, A (ι₁ x) (ι₁ y) = A₁ x y) ∧
        (∀ x y : V₁, A (ι₂ x) (ι₂ y) = A₁ x y) ∧
        (∀ x y : V₁, A (ι₁ x) (ι₂ y) = 0) ∧
        (∀ (x : V₁) (y : V),
          (∀ z : V₁, y ≠ ι₁ z) → (∀ z : V₁, y ≠ ι₂ z) → A (ι₁ x) y = A (ι₂ x) y) := Iff.rfl

theorem IsWeightedIsomorphicBranches.inj₁ {V₁ V : Type*} {A₁ : Matrix V₁ V₁ ℝ}
    {A : Matrix V V ℝ} {ι₁ ι₂ : V₁ → V} (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂) :
    Function.Injective ι₁ := h.1

theorem IsWeightedIsomorphicBranches.inj₂ {V₁ V : Type*} {A₁ : Matrix V₁ V₁ ℝ}
    {A : Matrix V V ℝ} {ι₁ ι₂ : V₁ → V} (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂) :
    Function.Injective ι₂ := h.2.1

theorem IsWeightedIsomorphicBranches.disj {V₁ V : Type*} {A₁ : Matrix V₁ V₁ ℝ}
    {A : Matrix V V ℝ} {ι₁ ι₂ : V₁ → V} (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂) :
    ∀ x y : V₁, ι₁ x ≠ ι₂ y := h.2.2.1

theorem IsWeightedIsomorphicBranches.apply_ι₂_ι₁ {V₁ V : Type*} {A₁ : Matrix V₁ V₁ ℝ}
    {A : Matrix V V ℝ} {ι₁ ι₂ : V₁ → V} (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂)
    (hA : A.IsSymm) (x y : V₁) : A (ι₂ x) (ι₁ y) = 0 := by
  have hsym : A (ι₂ x) (ι₁ y) = A (ι₁ y) (ι₂ x) := congrFun (congrFun hA (ι₁ y)) (ι₂ x)
  rw [hsym, h.2.2.2.2.2.1 y x]

theorem IsWeightedIsomorphicBranches.apply_outside_left {V₁ V : Type*} {A₁ : Matrix V₁ V₁ ℝ}
    {A : Matrix V V ℝ} {ι₁ ι₂ : V₁ → V} (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂)
    (hA : A.IsSymm) (x : V₁) (y : V) (h₁ : ∀ z : V₁, y ≠ ι₁ z) (h₂ : ∀ z : V₁, y ≠ ι₂ z) :
    A y (ι₁ x) = A y (ι₂ x) := by
  have h1 : A y (ι₁ x) = A (ι₁ x) y := congrFun (congrFun hA (ι₁ x)) y
  have h2 : A y (ι₂ x) = A (ι₂ x) y := congrFun (congrFun hA (ι₂ x)) y
  rw [h1, h2, h.2.2.2.2.2.2 x y h₁ h₂]

theorem IsWeightedIsomorphicBranches.symm_branches {V₁ V : Type*} {A₁ : Matrix V₁ V₁ ℝ}
    {A : Matrix V V ℝ} {ι₁ ι₂ : V₁ → V} (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂)
    (hA : A.IsSymm) : IsWeightedIsomorphicBranches A₁ A ι₂ ι₁ :=
  ⟨h.2.1, h.1, fun x y ↦ (h.2.2.1 y x).symm, h.2.2.2.2.1, h.2.2.2.1,
    fun x y ↦ h.apply_ι₂_ι₁ hA x y, fun x y h₂ h₁ ↦ (h.2.2.2.2.2.2 x y h₁ h₂).symm⟩

/-- Two embeddings `ι₁ ι₂ : V₁ → V` exhibit `X₁ : SimpleGraph V₁` as **isomorphic branches** of
`G : SimpleGraph V` if `ι₁, ι₂` are injective with disjoint images, both induce `X₁`, have no
edges between `range ι₁` and `range ι₂`, and have identical adjacencies to every vertex outside
`range ι₁ ∪ range ι₂`. -/
def IsIsomorphicBranches {V₁ V : Type*} (X₁ : SimpleGraph V₁) (G : SimpleGraph V)
    (ι₁ ι₂ : V₁ → V) : Prop :=
  Function.Injective ι₁ ∧ Function.Injective ι₂ ∧ (∀ x y : V₁, ι₁ x ≠ ι₂ y) ∧
    (∀ x y : V₁, G.Adj (ι₁ x) (ι₁ y) ↔ X₁.Adj x y) ∧
    (∀ x y : V₁, G.Adj (ι₂ x) (ι₂ y) ↔ X₁.Adj x y) ∧
    (∀ x y : V₁, ¬ G.Adj (ι₁ x) (ι₂ y)) ∧
    (∀ (x : V₁) (y : V),
      (∀ z : V₁, y ≠ ι₁ z) → (∀ z : V₁, y ≠ ι₂ z) → (G.Adj (ι₁ x) y ↔ G.Adj (ι₂ x) y))

theorem isIsomorphicBranches_def {V₁ V : Type*} (X₁ : SimpleGraph V₁) (G : SimpleGraph V)
    (ι₁ ι₂ : V₁ → V) :
    IsIsomorphicBranches X₁ G ι₁ ι₂ ↔
      Function.Injective ι₁ ∧ Function.Injective ι₂ ∧ (∀ x y : V₁, ι₁ x ≠ ι₂ y) ∧
        (∀ x y : V₁, G.Adj (ι₁ x) (ι₁ y) ↔ X₁.Adj x y) ∧
        (∀ x y : V₁, G.Adj (ι₂ x) (ι₂ y) ↔ X₁.Adj x y) ∧
        (∀ x y : V₁, ¬ G.Adj (ι₁ x) (ι₂ y)) ∧
        (∀ (x : V₁) (y : V),
          (∀ z : V₁, y ≠ ι₁ z) → (∀ z : V₁, y ≠ ι₂ z) → (G.Adj (ι₁ x) y ↔ G.Adj (ι₂ x) y)) :=
  Iff.rfl

theorem IsIsomorphicBranches.inj₁ {V₁ V : Type*} {X₁ : SimpleGraph V₁} {G : SimpleGraph V}
    {ι₁ ι₂ : V₁ → V} (h : IsIsomorphicBranches X₁ G ι₁ ι₂) : Function.Injective ι₁ := h.1

theorem IsIsomorphicBranches.inj₂ {V₁ V : Type*} {X₁ : SimpleGraph V₁} {G : SimpleGraph V}
    {ι₁ ι₂ : V₁ → V} (h : IsIsomorphicBranches X₁ G ι₁ ι₂) : Function.Injective ι₂ := h.2.1

theorem IsIsomorphicBranches.disj {V₁ V : Type*} {X₁ : SimpleGraph V₁} {G : SimpleGraph V}
    {ι₁ ι₂ : V₁ → V} (h : IsIsomorphicBranches X₁ G ι₁ ι₂) : ∀ x y : V₁, ι₁ x ≠ ι₂ y := h.2.2.1

theorem IsIsomorphicBranches.symm_branches {V₁ V : Type*} {X₁ : SimpleGraph V₁}
    {G : SimpleGraph V} {ι₁ ι₂ : V₁ → V} (h : IsIsomorphicBranches X₁ G ι₁ ι₂) :
    IsIsomorphicBranches X₁ G ι₂ ι₁ :=
  ⟨h.2.1, h.1, fun x y ↦ (h.2.2.1 y x).symm, h.2.2.2.2.1, h.2.2.2.1,
    fun x y hadj ↦ h.2.2.2.2.2.1 y x hadj.symm, fun x y h₂ h₁ ↦ (h.2.2.2.2.2.2 x y h₁ h₂).symm⟩

/-- Build `IsIsomorphicBranches` from an explicit graph isomorphism `f : X₁ ≃g X₂` between two
embedded copies `e₁ : V₁ → V` and `e₂ : V₂ → V`. -/
theorem IsIsomorphicBranches.of_iso {V₁ V₂ V : Type*} {X₁ : SimpleGraph V₁} {X₂ : SimpleGraph V₂}
    {G : SimpleGraph V} (f : X₁ ≃g X₂) (e₁ : V₁ → V) (e₂ : V₂ → V)
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (hdisj : ∀ (x : V₁) (y : V₂), e₁ x ≠ e₂ y)
    (hind₁ : ∀ x y : V₁, G.Adj (e₁ x) (e₁ y) ↔ X₁.Adj x y)
    (hind₂ : ∀ x y : V₂, G.Adj (e₂ x) (e₂ y) ↔ X₂.Adj x y)
    (hno : ∀ (x : V₁) (y : V₂), ¬ G.Adj (e₁ x) (e₂ y))
    (hout : ∀ (x : V₁) (y : V),
      (∀ z₁ : V₁, y ≠ e₁ z₁) → (∀ z₂ : V₂, y ≠ e₂ z₂) → (G.Adj (e₁ x) y ↔ G.Adj (e₂ (f x)) y)) :
    IsIsomorphicBranches X₁ G e₁ (e₂ ∘ f) :=
  ⟨he₁, he₂.comp f.injective, fun x y ↦ hdisj x (f y), hind₁,
    fun x y ↦ (hind₂ (f x) (f y)).trans f.map_rel_iff, fun x y ↦ hno x (f y),
    fun x y hz₁ hz₂ ↦ hout x y hz₁ fun z₂ ↦ hz₂ (f.symm z₂) ∘ fun hy ↦ by simp [hy]⟩

/-- Equivalence between simple-graph `IsIsomorphicBranches` and adjacency-matrix
`IsWeightedIsomorphicBranches`. -/
theorem isIsomorphicBranches_iff_weighted {V₁ V : Type*} (X₁ : SimpleGraph V₁)
    (G : SimpleGraph V) [DecidableRel X₁.Adj] [DecidableRel G.Adj] (ι₁ ι₂ : V₁ → V) :
    IsIsomorphicBranches X₁ G ι₁ ι₂ ↔
      IsWeightedIsomorphicBranches (X₁.adjMatrix ℝ) (G.adjMatrix ℝ) ι₁ ι₂ := by
  rw [isIsomorphicBranches_def, isWeightedIsomorphicBranches_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hadj_iff (u v : V) (x y : V₁) :
      G.adjMatrix ℝ u v = X₁.adjMatrix ℝ x y ↔ (G.Adj u v ↔ X₁.Adj x y) := by
    by_cases h1 : G.Adj u v <;> by_cases h2 : X₁.Adj x y <;>
      simp [SimpleGraph.adjMatrix_apply, h1, h2]
  have hzero_iff (u v : V) : G.adjMatrix ℝ u v = 0 ↔ ¬ G.Adj u v := by
    by_cases h1 : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, h1]
  have heq_iff (u₁ v₁ u₂ v₂ : V) :
      G.adjMatrix ℝ u₁ v₁ = G.adjMatrix ℝ u₂ v₂ ↔ (G.Adj u₁ v₁ ↔ G.Adj u₂ v₂) := by
    by_cases h1 : G.Adj u₁ v₁ <;> by_cases h2 : G.Adj u₂ v₂ <;>
      simp [SimpleGraph.adjMatrix_apply, h1, h2]
  exact and_congr (forall₂_congr fun x y ↦ (hadj_iff _ _ x y).symm) <|
    and_congr (forall₂_congr fun x y ↦ (hadj_iff _ _ x y).symm) <|
      and_congr (forall₂_congr fun x y ↦ (hzero_iff _ _).symm) <|
        forall₂_congr fun x y ↦
          forall_congr' fun _ ↦ forall_congr' fun _ ↦ (heq_iff _ _ _ _).symm

theorem IsIsomorphicBranches.weighted {V₁ V : Type*} {X₁ : SimpleGraph V₁} {G : SimpleGraph V}
    [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) :
    IsWeightedIsomorphicBranches (X₁.adjMatrix ℝ) (G.adjMatrix ℝ) ι₁ ι₂ :=
  (isIsomorphicBranches_iff_weighted X₁ G ι₁ ι₂).mp h

end BranchDefs

/-! ### 2. Branch-Switching Involution and Antisymmetric Basis Matrix -/

section BranchOperators

variable {V₁ V : Type*}

/-- Branch-switching map `\hat{f} : V → V` swapping `ι₁ x ↔ ι₂ x` and fixing all vertices
outside `range ι₁ ∪ range ι₂`. -/
noncomputable def branchSwapFun (ι₁ ι₂ : V₁ → V) (v : V) : V := by
  classical
  exact if h₁ : ∃ x : V₁, ι₁ x = v then ι₂ (Classical.choose h₁)
    else if h₂ : ∃ x : V₁, ι₂ x = v then ι₁ (Classical.choose h₂)
    else v

theorem branchSwapFun_apply_ι₁ {ι₁ ι₂ : V₁ → V} (h₁ : Function.Injective ι₁) (x : V₁) :
    branchSwapFun ι₁ ι₂ (ι₁ x) = ι₂ x := by
  classical
  have hex : ∃ z : V₁, ι₁ z = ι₁ x := ⟨x, rfl⟩
  rw [branchSwapFun]
  simp only [hex, ↓reduceDIte]
  exact congrArg ι₂ (h₁ (Classical.choose_spec hex))

theorem branchSwapFun_apply_ι₂ {ι₁ ι₂ : V₁ → V} (h₂ : Function.Injective ι₂)
    (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) (x : V₁) :
    branchSwapFun ι₁ ι₂ (ι₂ x) = ι₁ x := by
  classical
  have hnot : ¬ ∃ z : V₁, ι₁ z = ι₂ x := fun ⟨z, hz⟩ ↦ hdisj z x hz
  have hex : ∃ z : V₁, ι₂ z = ι₂ x := ⟨x, rfl⟩
  rw [branchSwapFun]
  simp only [hnot, hex, ↓reduceDIte]
  exact congrArg ι₁ (h₂ (Classical.choose_spec hex))

theorem branchSwapFun_apply_outside (ι₁ ι₂ : V₁ → V) (y : V) (hy₁ : ∀ x : V₁, y ≠ ι₁ x)
    (hy₂ : ∀ x : V₁, y ≠ ι₂ x) : branchSwapFun ι₁ ι₂ y = y := by
  classical
  have h1 : ¬ ∃ x : V₁, ι₁ x = y := fun ⟨x, hx⟩ ↦ hy₁ x hx.symm
  have h2 : ¬ ∃ x : V₁, ι₂ x = y := fun ⟨x, hx⟩ ↦ hy₂ x hx.symm
  rw [branchSwapFun]
  simp only [h1, h2, ↓reduceDIte]

theorem branchSwapFun_involutive {ι₁ ι₂ : V₁ → V} (h₁ : Function.Injective ι₁)
    (h₂ : Function.Injective ι₂) (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) :
    Function.Involutive (branchSwapFun ι₁ ι₂) := by
  intro v
  by_cases hv₁ : ∃ x : V₁, ι₁ x = v
  · obtain ⟨x, rfl⟩ := hv₁
    rw [branchSwapFun_apply_ι₁ h₁, branchSwapFun_apply_ι₂ h₂ hdisj]
  · by_cases hv₂ : ∃ x : V₁, ι₂ x = v
    · obtain ⟨x, rfl⟩ := hv₂
      rw [branchSwapFun_apply_ι₂ h₂ hdisj, branchSwapFun_apply_ι₁ h₁]
    · push Not at hv₁ hv₂
      rw [branchSwapFun_apply_outside ι₁ ι₂ v (fun x ↦ (hv₁ x).symm) (fun x ↦ (hv₂ x).symm),
        branchSwapFun_apply_outside ι₁ ι₂ v (fun x ↦ (hv₁ x).symm) (fun x ↦ (hv₂ x).symm)]

/-- The branch-switching bijection `\hat{f} : V ≃ V`. -/
noncomputable def branchSwapEquiv {ι₁ ι₂ : V₁ → V} (h₁ : Function.Injective ι₁)
    (h₂ : Function.Injective ι₂) (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) : V ≃ V where
  toFun := branchSwapFun ι₁ ι₂
  invFun := branchSwapFun ι₁ ι₂
  left_inv := branchSwapFun_involutive h₁ h₂ hdisj
  right_inv := branchSwapFun_involutive h₁ h₂ hdisj

@[simp]
theorem branchSwapEquiv_apply_ι₁ {ι₁ ι₂ : V₁ → V} (h₁ : Function.Injective ι₁)
    (h₂ : Function.Injective ι₂) (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) (x : V₁) :
    branchSwapEquiv h₁ h₂ hdisj (ι₁ x) = ι₂ x := branchSwapFun_apply_ι₁ h₁ x

@[simp]
theorem branchSwapEquiv_apply_ι₂ {ι₁ ι₂ : V₁ → V} (h₁ : Function.Injective ι₁)
    (h₂ : Function.Injective ι₂) (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) (x : V₁) :
    branchSwapEquiv h₁ h₂ hdisj (ι₂ x) = ι₁ x := branchSwapFun_apply_ι₂ h₂ hdisj x

theorem branchSwapEquiv_apply_outside {ι₁ ι₂ : V₁ → V} (h₁ : Function.Injective ι₁)
    (h₂ : Function.Injective ι₂) (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) (y : V)
    (hy₁ : ∀ x : V₁, y ≠ ι₁ x) (hy₂ : ∀ x : V₁, y ≠ ι₂ x) :
    branchSwapEquiv h₁ h₂ hdisj y = y := branchSwapFun_apply_outside ι₁ ι₂ y hy₁ hy₂

@[simp]
theorem branchSwapEquiv_symm {ι₁ ι₂ : V₁ → V} (h₁ : Function.Injective ι₁)
    (h₂ : Function.Injective ι₂) (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) :
    (branchSwapEquiv h₁ h₂ hdisj).symm = branchSwapEquiv h₁ h₂ hdisj := by
  ext v; rfl

private lemma branch_vertex_cases (ι₁ ι₂ : V₁ → V) (v : V) :
    (∃ x : V₁, v = ι₁ x) ∨ (∃ x : V₁, v = ι₂ x) ∨
      ((∀ x : V₁, v ≠ ι₁ x) ∧ (∀ x : V₁, v ≠ ι₂ x)) := by
  by_cases h₁ : ∃ x : V₁, v = ι₁ x
  · exact Or.inl h₁
  · by_cases h₂ : ∃ x : V₁, v = ι₂ x
    · exact Or.inr (Or.inl h₂)
    · push Not at h₁ h₂; exact Or.inr (Or.inr ⟨h₁, h₂⟩)

/-- `branchSwapEquiv` is a weight automorphism of `A` whenever `A` is symmetric and `ι₁, ι₂`
are weighted isomorphic branches. -/
theorem IsWeightedIsomorphicBranches.isWeightAut_branchSwapEquiv {A₁ : Matrix V₁ V₁ ℝ}
    {A : Matrix V V ℝ} {ι₁ ι₂ : V₁ → V} (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂)
    (hA : A.IsSymm) : IsWeightAut A (branchSwapEquiv h.inj₁ h.inj₂ h.disj) := by
  rw [isWeightAut_def]
  intro u v
  rcases branch_vertex_cases ι₁ ι₂ u with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨hu₁, hu₂⟩ <;>
    rcases branch_vertex_cases ι₁ ι₂ v with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨hv₁, hv₂⟩
  · simp [h.2.2.2.1, h.2.2.2.2.1]
  · simp [h.2.2.2.2.2.1, h.apply_ι₂_ι₁ hA]
  · rw [branchSwapEquiv_apply_ι₁, branchSwapEquiv_apply_outside _ _ _ v hv₁ hv₂,
      ← h.2.2.2.2.2.2 x v hv₁ hv₂]
  · simp [h.2.2.2.2.2.1, h.apply_ι₂_ι₁ hA]
  · simp [h.2.2.2.1, h.2.2.2.2.1]
  · rw [branchSwapEquiv_apply_ι₂, branchSwapEquiv_apply_outside _ _ _ v hv₁ hv₂,
      h.2.2.2.2.2.2 x v hv₁ hv₂]
  · rw [branchSwapEquiv_apply_outside _ _ _ u hu₁ hu₂, branchSwapEquiv_apply_ι₁,
      ← h.apply_outside_left hA y u hu₁ hu₂]
  · rw [branchSwapEquiv_apply_outside _ _ _ u hu₁ hu₂, branchSwapEquiv_apply_ι₂,
      h.apply_outside_left hA y u hu₁ hu₂]
  · rw [branchSwapEquiv_apply_outside _ _ _ u hu₁ hu₂,
      branchSwapEquiv_apply_outside _ _ _ v hv₁ hv₂]

/-- Branch-switching graph automorphism `\hat{f} : G ≃g G` on simple graphs. -/
noncomputable def IsIsomorphicBranches.branchSwapIso {X₁ : SimpleGraph V₁} {G : SimpleGraph V}
    {ι₁ ι₂ : V₁ → V} (h : IsIsomorphicBranches X₁ G ι₁ ι₂) : G ≃g G where
  toEquiv := branchSwapEquiv h.inj₁ h.inj₂ h.disj
  map_rel_iff' := by
    intro u v
    rcases branch_vertex_cases ι₁ ι₂ u with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨hu₁, hu₂⟩ <;>
      rcases branch_vertex_cases ι₁ ι₂ v with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨hv₁, hv₂⟩
    · simp [h.2.2.2.1, h.2.2.2.2.1]
    · simp only [branchSwapEquiv_apply_ι₁, branchSwapEquiv_apply_ι₂]
      exact ⟨fun hadj ↦ absurd hadj.symm (h.2.2.2.2.2.1 y x),
        fun hadj ↦ absurd hadj (h.2.2.2.2.2.1 x y)⟩
    · rw [branchSwapEquiv_apply_ι₁, branchSwapEquiv_apply_outside _ _ _ v hv₁ hv₂]
      exact (h.2.2.2.2.2.2 x v hv₁ hv₂).symm
    · simp only [branchSwapEquiv_apply_ι₂, branchSwapEquiv_apply_ι₁]
      exact ⟨fun hadj ↦ absurd hadj (h.2.2.2.2.2.1 x y),
        fun hadj ↦ absurd hadj.symm (h.2.2.2.2.2.1 y x)⟩
    · simp [h.2.2.2.1, h.2.2.2.2.1]
    · rw [branchSwapEquiv_apply_ι₂, branchSwapEquiv_apply_outside _ _ _ v hv₁ hv₂]
      exact h.2.2.2.2.2.2 x v hv₁ hv₂
    · rw [branchSwapEquiv_apply_outside _ _ _ u hu₁ hu₂, branchSwapEquiv_apply_ι₁]
      exact ⟨fun hadj ↦ ((h.2.2.2.2.2.2 y u hu₁ hu₂).mpr hadj.symm).symm,
        fun hadj ↦ ((h.2.2.2.2.2.2 y u hu₁ hu₂).mp hadj.symm).symm⟩
    · rw [branchSwapEquiv_apply_outside _ _ _ u hu₁ hu₂, branchSwapEquiv_apply_ι₂]
      exact ⟨fun hadj ↦ ((h.2.2.2.2.2.2 y u hu₁ hu₂).mp hadj.symm).symm,
        fun hadj ↦ ((h.2.2.2.2.2.2 y u hu₁ hu₂).mpr hadj.symm).symm⟩
    · rw [branchSwapEquiv_apply_outside _ _ _ u hu₁ hu₂,
        branchSwapEquiv_apply_outside _ _ _ v hv₁ hv₂]

/-- Permutation matrix `P` of the branch-switching map `\hat{f}`. -/
noncomputable def branchSwapMatrix [DecidableEq V] (ι₁ ι₂ : V₁ → V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if u = branchSwapFun ι₁ ι₂ v then 1 else 0

theorem branchSwapMatrix_def [DecidableEq V] (ι₁ ι₂ : V₁ → V) :
    branchSwapMatrix ι₁ ι₂ = Matrix.of fun u v ↦ if u = branchSwapFun ι₁ ι₂ v then 1 else 0 := by
  rfl

theorem branchSwapMatrix_map_mulVec_apply [Fintype V] [DecidableEq V] {ι₁ ι₂ : V₁ → V}
    (hinv : Function.Involutive (branchSwapFun ι₁ ι₂)) (z : V → ℂ) (u : V) :
    ((branchSwapMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ z) u = z (branchSwapFun ι₁ ι₂ u) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (branchSwapFun ι₁ ι₂ u)]
  · simp [branchSwapMatrix_def, hinv u]
  · intro v _ hv
    have hne : u ≠ branchSwapFun ι₁ ι₂ v := fun heq ↦ hv (by rw [heq, hinv v])
    simp [branchSwapMatrix_def, hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

theorem sub_branchSwapMatrix_map_mulVec_apply [Fintype V] [DecidableEq V] {ι₁ ι₂ : V₁ → V}
    (hinv : Function.Involutive (branchSwapFun ι₁ ι₂)) (z : V → ℂ) (u : V) :
    ((1 - (branchSwapMatrix ι₁ ι₂).map Complex.ofRealHom) *ᵥ z) u =
      z u - z (branchSwapFun ι₁ ι₂ u) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, branchSwapMatrix_map_mulVec_apply hinv]

/-- Matrix `B : Matrix V V₁ ℝ` whose columns are the normalized antisymmetric branch states
`(1 / √2) (e_{ι₁ x} - e_{ι₂ x})` for `x : V₁`. -/
noncomputable def branchAntiMatrix [DecidableEq V] (ι₁ ι₂ : V₁ → V) : Matrix V V₁ ℝ :=
  Matrix.of fun v x ↦
    if v = ι₁ x then 1 / Real.sqrt 2 else if v = ι₂ x then -(1 / Real.sqrt 2) else 0

theorem branchAntiMatrix_def [DecidableEq V] (ι₁ ι₂ : V₁ → V) :
    branchAntiMatrix ι₁ ι₂ = Matrix.of fun v x ↦
      if v = ι₁ x then 1 / Real.sqrt 2 else if v = ι₂ x then -(1 / Real.sqrt 2) else 0 := by rfl

@[simp, grind =]
theorem branchAntiMatrix_apply [DecidableEq V] (ι₁ ι₂ : V₁ → V) (v : V) (x : V₁) :
    branchAntiMatrix ι₁ ι₂ v x =
      if v = ι₁ x then 1 / Real.sqrt 2 else if v = ι₂ x then -(1 / Real.sqrt 2) else 0 := by rfl

theorem branchAntiMatrix_apply_ι₁ [DecidableEq V] (ι₁ ι₂ : V₁ → V) (x : V₁) :
    branchAntiMatrix ι₁ ι₂ (ι₁ x) x = 1 / Real.sqrt 2 := by simp

theorem branchAntiMatrix_apply_ι₂ [DecidableEq V] {ι₁ ι₂ : V₁ → V}
    (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) (x : V₁) :
    branchAntiMatrix ι₁ ι₂ (ι₂ x) x = -(1 / Real.sqrt 2) := by
  simp [(hdisj x x).symm]

theorem branchAntiMatrix_apply_of_ne [DecidableEq V] (ι₁ ι₂ : V₁ → V) {v : V} {x : V₁}
    (hv₁ : v ≠ ι₁ x) (hv₂ : v ≠ ι₂ x) : branchAntiMatrix ι₁ ι₂ v x = 0 := by
  simp [hv₁, hv₂]

/-- Multiplying `(branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom` by `e_x` yields
`pairStateVec (ι₁ x) (ι₂ x)`. -/
theorem branchAntiMatrix_map_mulVec_single [Fintype V₁] [DecidableEq V₁] [DecidableEq V]
    {ι₁ ι₂ : V₁ → V} (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) (x : V₁) :
    (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ Pi.single x 1 =
      pairStateVec (ι₁ x) (ι₂ x) := by
  ext v
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, Matrix.map_apply, branchAntiMatrix_apply, pairStateVec_apply,
    pairDiffVec_apply]
  by_cases hv₁ : v = ι₁ x
  · subst hv₁
    have hv₂ : ι₁ x ≠ ι₂ x := hdisj x x
    simp [hv₂]
  · by_cases hv₂ : v = ι₂ x
    · subst hv₂
      have hv₂' : ι₂ x ≠ ι₁ x := (hdisj x x).symm
      simp [hv₂']
    · simp [hv₁, hv₂]

/-- Unnormalized `pairDiffVec (ι₁ x) (ι₂ x)` in terms of `branchAntiMatrix`. -/
theorem pairDiffVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec [Fintype V₁] [DecidableEq V₁]
    [DecidableEq V] {ι₁ ι₂ : V₁ → V} (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) (x : V₁) :
    (pairDiffVec (ι₁ x) (ι₂ x) : V → ℂ) =
      (Real.sqrt 2 : ℂ) • ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ Pi.single x 1) := by
  rw [branchAntiMatrix_map_mulVec_single hdisj]
  ext v
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [Pi.smul_apply, pairStateVec_apply, smul_eq_mul]
  push_cast
  field_simp [hsqrt]

/-- Orthonormality `Bᵀ * B = 1` of the antisymmetric branch-state matrix `B`. -/
theorem transpose_branchAntiMatrix_mul_self [Fintype V] [DecidableEq V₁] [DecidableEq V]
    {ι₁ ι₂ : V₁ → V} (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) :
    (branchAntiMatrix ι₁ ι₂)ᵀ * branchAntiMatrix ι₁ ι₂ = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsupp : ∀ v ∈ (Finset.univ : Finset V), v ∉ ({ι₁ x, ι₂ x} : Finset V) →
      (branchAntiMatrix ι₁ ι₂)ᵀ x v * branchAntiMatrix ι₁ ι₂ v y = 0 := by
    intro v _ hv
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rw [Matrix.transpose_apply, branchAntiMatrix_apply_of_ne ι₁ ι₂ hv.1 hv.2, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ({ι₁ x, ι₂ x} : Finset V)) hsupp,
    Finset.sum_pair (hdisj x x)]
  simp only [Matrix.transpose_apply, branchAntiMatrix_apply_ι₁, branchAntiMatrix_apply_ι₂ hdisj]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, branchAntiMatrix_apply_ι₁, branchAntiMatrix_apply_ι₂ hdisj]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  · have h11 : ι₁ x ≠ ι₁ y := h₁.ne hxy
    have h22 : ι₂ x ≠ ι₂ y := h₂.ne hxy
    rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ h11 (hdisj x y),
      branchAntiMatrix_apply_of_ne ι₁ ι₂ (hdisj y x).symm h22]
    simp [hxy]

/-- Matrix intertwining `A * B = B * A₁` on weighted isomorphic branches. -/
theorem IsWeightedIsomorphicBranches.mul_branchAntiMatrix [Fintype V₁] [Fintype V]
    [DecidableEq V] {A₁ : Matrix V₁ V₁ ℝ} {A : Matrix V V ℝ} {ι₁ ι₂ : V₁ → V}
    (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂) (hA : A.IsSymm) :
    A * branchAntiMatrix ι₁ ι₂ = branchAntiMatrix ι₁ ι₂ * A₁ := by
  ext v x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hsuppL : ∀ w ∈ (Finset.univ : Finset V), w ∉ ({ι₁ x, ι₂ x} : Finset V) →
      A v w * branchAntiMatrix ι₁ ι₂ w x = 0 := by
    intro w _ hw
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ hw.1 hw.2, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({ι₁ x, ι₂ x} : Finset V)) hsuppL,
    Finset.sum_pair (h.2.2.1 x x), branchAntiMatrix_apply_ι₁,
    branchAntiMatrix_apply_ι₂ h.2.2.1]
  rcases branch_vertex_cases ι₁ ι₂ v with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨hv₁, hv₂⟩
  · have hsuppR : ∀ z ∈ (Finset.univ : Finset V₁), z ∉ ({y} : Finset V₁) →
        branchAntiMatrix ι₁ ι₂ (ι₁ y) z * A₁ z x = 0 := by
      intro z _ hz
      rw [Finset.mem_singleton] at hz
      rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ (h.1.ne (Ne.symm hz)) (h.2.2.1 y z), zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ ({y} : Finset V₁)) hsuppR, Finset.sum_singleton,
      branchAntiMatrix_apply_ι₁, h.2.2.2.1 y x, h.2.2.2.2.2.1 y x]
    ring
  · have hsuppR : ∀ z ∈ (Finset.univ : Finset V₁), z ∉ ({y} : Finset V₁) →
        branchAntiMatrix ι₁ ι₂ (ι₂ y) z * A₁ z x = 0 := by
      intro z _ hz
      rw [Finset.mem_singleton] at hz
      rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ (h.2.2.1 z y).symm (h.2.1.ne (Ne.symm hz)),
        zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ ({y} : Finset V₁)) hsuppR, Finset.sum_singleton,
      branchAntiMatrix_apply_ι₂ h.2.2.1, h.apply_ι₂_ι₁ hA y x, h.2.2.2.2.1 y x]
    ring
  · have hsumR : ∑ z : V₁, branchAntiMatrix ι₁ ι₂ v z * A₁ z x = 0 :=
      Finset.sum_eq_zero fun z _ ↦ by
        rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ (hv₁ z) (hv₂ z), zero_mul]
    rw [hsumR, h.apply_outside_left hA x v hv₁ hv₂]
    ring

/-- Quantum walk intertwining `U_A(t) * B = B * U_{A₁}(t)` on weighted isomorphic branches. -/
theorem IsWeightedIsomorphicBranches.quantumWalk_mul_branchAntiMatrix [Fintype V₁]
    [Fintype V] [DecidableEq V₁] [DecidableEq V] {A₁ : Matrix V₁ V₁ ℝ} {A : Matrix V V ℝ}
    {ι₁ ι₂ : V₁ → V} (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂) (hA : A.IsSymm) (t : ℝ) :
    A.quantumWalk t * (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom =
      (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom * A₁.quantumWalk t := by
  rw [Matrix.quantumWalk_def, Matrix.quantumWalk_def]
  let B : Matrix V V₁ ℂ := (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom
  let M₁ : Matrix V V ℂ := (Complex.I * (t : ℂ)) • A.map Complex.ofRealHom
  let M₂ : Matrix V₁ V₁ ℂ := (Complex.I * (t : ℂ)) • A₁.map Complex.ofRealHom
  have hbase : M₁ * B = B * M₂ := by
    have hm := congrArg (Matrix.map · Complex.ofRealHom) (h.mul_branchAntiMatrix hA)
    rw [Matrix.map_mul, Matrix.map_mul] at hm
    simp only [M₁, M₂, B, Matrix.smul_mul, Matrix.mul_smul, hm]
  have hpow (n : ℕ) : M₁ ^ n * B = B * M₂ ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, hbase, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  open scoped Matrix.Norms.Operator in
  have hs₁ : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • M₁ ^ n) (NormedSpace.exp M₁) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M₁
  open scoped Matrix.Norms.Operator in
  have hs₂ : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • M₂ ^ n) (NormedSpace.exp M₂) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M₂
  let f₁ : Matrix V V ℂ →+ Matrix V V₁ ℂ :=
    { toFun := (· * B), map_zero' := Matrix.zero_mul B, map_add' := fun X Y ↦ Matrix.add_mul X Y B }
  let f₂ : Matrix V₁ V₁ ℂ →+ Matrix V V₁ ℂ :=
    { toFun := (B * ·), map_zero' := Matrix.mul_zero B, map_add' := Matrix.mul_add B }
  have hm₁ := hs₁.map f₁ (Continuous.matrix_mul continuous_id continuous_const)
  have hm₂ := hs₂.map f₂ (Continuous.matrix_mul continuous_const continuous_id)
  have hfn : (f₁ ∘ fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • M₁ ^ n) =
      (f₂ ∘ fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • M₂ ^ n) := funext fun n ↦ by
    change (((n.factorial : ℂ)⁻¹) • M₁ ^ n) * B = B * (((n.factorial : ℂ)⁻¹) • M₂ ^ n)
    rw [Matrix.smul_mul, Matrix.mul_smul, hpow n]
  rw [hfn] at hm₁; exact hm₁.unique hm₂

/-- Quantum walk intertwining `U_G(t) * B = B * U_{X₁}(t)` on simple-graph isomorphic branches. -/
theorem IsIsomorphicBranches.quantumWalk_mul_branchAntiMatrix [Fintype V₁] [Fintype V]
    [DecidableEq V₁] [DecidableEq V] {X₁ : SimpleGraph V₁} {G : SimpleGraph V}
    [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) (t : ℝ) :
    G.quantumWalk t * (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom =
      (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom * X₁.quantumWalk t := by
  rw [← SimpleGraph.adjMatrix_quantumWalk G, ← SimpleGraph.adjMatrix_quantumWalk X₁]
  exact h.weighted.quantumWalk_mul_branchAntiMatrix G.isSymm_adjMatrix t

end BranchOperators

/-! ### 3. Spectral Evolution (Lemma `2t1`) and Block-Diagonalization (Theorem `2c2`) -/

section BranchSpectralAndBlock

variable {V₁ V : Type*}

/-- Evolution of `pairDiffVec (ι₁ a) (ι₂ a)` along `A.quantumWalk t` via `A₁`. -/
theorem IsWeightedIsomorphicBranches.quantumWalk_mulVec_pairDiffVec
    [Fintype V₁] [Fintype V] [DecidableEq V₁] [DecidableEq V]
    {A₁ : Matrix V₁ V₁ ℝ} {A : Matrix V V ℝ} {ι₁ ι₂ : V₁ → V}
    (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂) (hA : A.IsSymm) (t : ℝ) (a : V₁) :
    A.quantumWalk t *ᵥ pairDiffVec (ι₁ a) (ι₂ a) =
      (Real.sqrt 2 : ℂ) •
        ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ
          (A₁.quantumWalk t *ᵥ Pi.single a 1)) := by
  rw [pairDiffVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec h.2.2.1, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, h.quantumWalk_mul_branchAntiMatrix hA t, ← Matrix.mulVec_mulVec]

/-- Evolution of `pairDiffVec (ι₁ a) (ι₂ a)` along `G.quantumWalk t` via `X₁`. -/
theorem IsIsomorphicBranches.quantumWalk_mulVec_pairDiffVec
    [Fintype V₁] [Fintype V] [DecidableEq V₁] [DecidableEq V]
    {X₁ : SimpleGraph V₁} {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj]
    {ι₁ ι₂ : V₁ → V} (h : IsIsomorphicBranches X₁ G ι₁ ι₂) (t : ℝ) (a : V₁) :
    G.quantumWalk t *ᵥ pairDiffVec (ι₁ a) (ι₂ a) =
      (Real.sqrt 2 : ℂ) •
        ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ
          (X₁.quantumWalk t *ᵥ Pi.single a 1)) := by
  rw [← SimpleGraph.adjMatrix_quantumWalk G, ← SimpleGraph.adjMatrix_quantumWalk X₁]
  exact h.weighted.quantumWalk_mulVec_pairDiffVec G.isSymm_adjMatrix t a

/-- Embedded branch eigenprojector `E_θ = B F_θ Bᵀ`, having block form
`(1 / 2) [[F_θ, -F_θ, 0], [-F_θ, F_θ, 0], [0, 0, 0]]`. -/
noncomputable def branchEmbeddedSpectralProj [Fintype V₁] [DecidableEq V₁] [DecidableEq V]
    (X₁ : SimpleGraph V₁) [DecidableRel X₁.Adj] (ι₁ ι₂ : V₁ → V) (θ : ℝ) : Matrix V V ℝ :=
  branchAntiMatrix ι₁ ι₂ * X₁.spectralProj θ * (branchAntiMatrix ι₁ ι₂)ᵀ

theorem branchEmbeddedSpectralProj_def [Fintype V₁] [DecidableEq V₁] [DecidableEq V]
    (X₁ : SimpleGraph V₁) [DecidableRel X₁.Adj] (ι₁ ι₂ : V₁ → V) (θ : ℝ) :
    branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ =
      branchAntiMatrix ι₁ ι₂ * X₁.spectralProj θ * (branchAntiMatrix ι₁ ι₂)ᵀ := by rfl

private lemma branchEmbeddedSpectralProj_apply_aux [Fintype V₁] [DecidableEq V₁] [DecidableEq V]
    (X₁ : SimpleGraph V₁) [DecidableRel X₁.Adj] (ι₁ ι₂ : V₁ → V) (θ : ℝ) (u v : V) :
    branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ u v =
      ∑ x : V₁, ∑ y : V₁,
        branchAntiMatrix ι₁ ι₂ u x * X₁.spectralProj θ x y * branchAntiMatrix ι₁ ι₂ v y := by
  rw [branchEmbeddedSpectralProj_def, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply]

theorem branchEmbeddedSpectralProj_apply_ι₁_ι₁ [Fintype V₁] [DecidableEq V₁] [DecidableEq V]
    (X₁ : SimpleGraph V₁) [DecidableRel X₁.Adj] {ι₁ ι₂ : V₁ → V}
    (h₁ : Function.Injective ι₁) (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y)
    (θ : ℝ) (a b : V₁) :
    branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ (ι₁ a) (ι₁ b) = (1 / 2) * X₁.spectralProj θ a b := by
  rw [branchEmbeddedSpectralProj_apply_aux, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [branchAntiMatrix_apply_ι₁, branchAntiMatrix_apply_ι₁]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc (1 / Real.sqrt 2) * X₁.spectralProj θ a b * (1 / Real.sqrt 2)
          = (1 / (Real.sqrt 2 * Real.sqrt 2)) * X₁.spectralProj θ a b := by ring
        _ = (1 / 2) * X₁.spectralProj θ a b := by rw [hsq]
    · intro y _ hyb
      rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ (h₁.ne (Ne.symm hyb)) (hdisj b y)]
      simp
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro x _ hxa
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ (h₁.ne (Ne.symm hxa)) (hdisj a x)]
    simp
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem branchEmbeddedSpectralProj_apply_ι₁_ι₂ [Fintype V₁] [DecidableEq V₁] [DecidableEq V]
    (X₁ : SimpleGraph V₁) [DecidableRel X₁.Adj] {ι₁ ι₂ : V₁ → V}
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) (θ : ℝ) (a b : V₁) :
    branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ (ι₁ a) (ι₂ b) = -(1 / 2) * X₁.spectralProj θ a b := by
  rw [branchEmbeddedSpectralProj_apply_aux, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [branchAntiMatrix_apply_ι₁, branchAntiMatrix_apply_ι₂ hdisj]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc (1 / Real.sqrt 2) * X₁.spectralProj θ a b * (-(1 / Real.sqrt 2))
          = -(1 / (Real.sqrt 2 * Real.sqrt 2)) * X₁.spectralProj θ a b := by ring
        _ = -(1 / 2) * X₁.spectralProj θ a b := by rw [hsq]
    · intro y _ hyb
      rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ (hdisj y b).symm (h₂.ne (Ne.symm hyb))]
      simp
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro x _ hxa
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ (h₁.ne (Ne.symm hxa)) (hdisj a x)]
    simp
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem branchEmbeddedSpectralProj_apply_ι₂_ι₁ [Fintype V₁] [DecidableEq V₁] [DecidableEq V]
    (X₁ : SimpleGraph V₁) [DecidableRel X₁.Adj] {ι₁ ι₂ : V₁ → V}
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) (θ : ℝ) (a b : V₁) :
    branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ (ι₂ a) (ι₁ b) = -(1 / 2) * X₁.spectralProj θ a b := by
  rw [branchEmbeddedSpectralProj_apply_aux, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [branchAntiMatrix_apply_ι₂ hdisj, branchAntiMatrix_apply_ι₁]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc (-(1 / Real.sqrt 2)) * X₁.spectralProj θ a b * (1 / Real.sqrt 2)
          = -(1 / (Real.sqrt 2 * Real.sqrt 2)) * X₁.spectralProj θ a b := by ring
        _ = -(1 / 2) * X₁.spectralProj θ a b := by rw [hsq]
    · intro y _ hyb
      rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ (h₁.ne (Ne.symm hyb)) (hdisj b y)]
      simp
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro x _ hxa
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ (hdisj x a).symm (h₂.ne (Ne.symm hxa))]
    simp
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem branchEmbeddedSpectralProj_apply_ι₂_ι₂ [Fintype V₁] [DecidableEq V₁] [DecidableEq V]
    (X₁ : SimpleGraph V₁) [DecidableRel X₁.Adj] {ι₁ ι₂ : V₁ → V}
    (h₂ : Function.Injective ι₂) (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y)
    (θ : ℝ) (a b : V₁) :
    branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ (ι₂ a) (ι₂ b) = (1 / 2) * X₁.spectralProj θ a b := by
  rw [branchEmbeddedSpectralProj_apply_aux, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [branchAntiMatrix_apply_ι₂ hdisj, branchAntiMatrix_apply_ι₂ hdisj]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc (-(1 / Real.sqrt 2)) * X₁.spectralProj θ a b * (-(1 / Real.sqrt 2))
          = (1 / (Real.sqrt 2 * Real.sqrt 2)) * X₁.spectralProj θ a b := by ring
        _ = (1 / 2) * X₁.spectralProj θ a b := by rw [hsq]
    · intro y _ hyb
      rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ (hdisj y b).symm (h₂.ne (Ne.symm hyb))]
      simp
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro x _ hxa
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ (hdisj x a).symm (h₂.ne (Ne.symm hxa))]
    simp
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem branchEmbeddedSpectralProj_apply_outside_left [Fintype V₁] [DecidableEq V₁] [DecidableEq V]
    (X₁ : SimpleGraph V₁) [DecidableRel X₁.Adj] (ι₁ ι₂ : V₁ → V) (θ : ℝ) (u v : V)
    (hu₁ : ∀ x : V₁, u ≠ ι₁ x) (hu₂ : ∀ x : V₁, u ≠ ι₂ x) :
    branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ u v = 0 := by
  rw [branchEmbeddedSpectralProj_apply_aux]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  rw [branchAntiMatrix_apply_of_ne ι₁ ι₂ (hu₁ x) (hu₂ x)]
  simp

private lemma branchEmbeddedSpectralProj_map_mulVec_single_apply
    [Fintype V₁] [Fintype V] [DecidableEq V₁] [DecidableEq V]
    (X₁ : SimpleGraph V₁) [DecidableRel X₁.Adj] (ι₁ ι₂ : V₁ → V) (θ : ℝ) (a : V₁) (u : V) :
    ((branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ).map Complex.ofRealHom *ᵥ
      Pi.single (ι₁ a) 1) u =
      ((branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ u (ι₁ a) : ℝ) : ℂ) := by
  rw [Matrix.mulVec_single_one]; simp

/-- **Lemma `2t1` (Equation `\eqref{e00}`)**: evolution of `e_{ι₁ a} - e_{ι₂ a}` on isomorphic
branches expressed via `(I - P) ∑_{θ ∈ σ(X₁)} exp(i t θ) E_θ e_{ι₁ a}`. -/
theorem IsIsomorphicBranches.quantumWalk_mulVec_pairDiffVec_eq_sub_perm_sum_spectralProj
    [Fintype V₁] [Fintype V] [DecidableEq V₁] [DecidableEq V]
    {X₁ : SimpleGraph V₁} {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj]
    {ι₁ ι₂ : V₁ → V} (h : IsIsomorphicBranches X₁ G ι₁ ι₂) (t : ℝ) (a : V₁) :
    G.quantumWalk t *ᵥ pairDiffVec (ι₁ a) (ι₂ a) =
      (1 - (branchSwapMatrix ι₁ ι₂).map Complex.ofRealHom) *ᵥ
        ∑ θ ∈ X₁.spectrumMultiset.toFinset,
          Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) •
            ((branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ).map Complex.ofRealHom *ᵥ
              Pi.single (ι₁ a) 1) := by
  have hinv := branchSwapFun_involutive h.1 h.2.1 h.2.2.1
  rw [h.quantumWalk_mulVec_pairDiffVec t a]
  ext u
  rw [sub_branchSwapMatrix_map_mulVec_apply hinv]
  simp only [Finset.sum_apply, Pi.smul_apply, branchEmbeddedSpectralProj_map_mulVec_single_apply,
    smul_eq_mul]
  rcases branch_vertex_cases ι₁ ι₂ u with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨hu₁, hu₂⟩
  · rw [branchSwapFun_apply_ι₁ h.1]
    have hsum :
        (∑ θ ∈ X₁.spectrumMultiset.toFinset,
          Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) *
            ((branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ (ι₁ x) (ι₁ a) : ℝ) : ℂ)) -
        (∑ θ ∈ X₁.spectrumMultiset.toFinset,
          Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) *
            ((branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ (ι₂ x) (ι₁ a) : ℝ) : ℂ)) =
          X₁.quantumWalk t x a := by
      rw [← Finset.sum_sub_distrib, X₁.quantumWalk_apply_eq_sum_spectralProj t x a]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [branchEmbeddedSpectralProj_apply_ι₁_ι₁ X₁ h.1 h.2.2.1 θ x a,
        branchEmbeddedSpectralProj_apply_ι₂_ι₁ X₁ h.1 h.2.1 h.2.2.1 θ x a]
      push_cast; ring
    rw [hsum]
    have hL : ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ
        (X₁.quantumWalk t *ᵥ Pi.single a 1)) (ι₁ x) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * X₁.quantumWalk t x a := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
      · rw [Matrix.map_apply, branchAntiMatrix_apply_ι₁, Matrix.mulVec_single_one]
        simp
      · intro z _ hzx
        rw [Matrix.map_apply, branchAntiMatrix_apply_of_ne ι₁ ι₂ (h.1.ne (Ne.symm hzx))
          (h.2.2.1 x z)]
        simp
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hL]
    have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast; field_simp [hsqrt]
  · rw [branchSwapFun_apply_ι₂ h.2.1 h.2.2.1]
    have hsum :
        (∑ θ ∈ X₁.spectrumMultiset.toFinset,
          Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) *
            ((branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ (ι₂ x) (ι₁ a) : ℝ) : ℂ)) -
        (∑ θ ∈ X₁.spectrumMultiset.toFinset,
          Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) *
            ((branchEmbeddedSpectralProj X₁ ι₁ ι₂ θ (ι₁ x) (ι₁ a) : ℝ) : ℂ)) =
          -X₁.quantumWalk t x a := by
      rw [← Finset.sum_sub_distrib, X₁.quantumWalk_apply_eq_sum_spectralProj t x a,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [branchEmbeddedSpectralProj_apply_ι₂_ι₁ X₁ h.1 h.2.1 h.2.2.1 θ x a,
        branchEmbeddedSpectralProj_apply_ι₁_ι₁ X₁ h.1 h.2.2.1 θ x a]
      push_cast; ring
    rw [hsum]
    have hL : ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ
        (X₁.quantumWalk t *ᵥ Pi.single a 1)) (ι₂ x) =
        -((1 / Real.sqrt 2 : ℝ) : ℂ) * X₁.quantumWalk t x a := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
      · rw [Matrix.map_apply, branchAntiMatrix_apply_ι₂ h.2.2.1, Matrix.mulVec_single_one]
        simp
      · intro z _ hzx
        rw [Matrix.map_apply, branchAntiMatrix_apply_of_ne ι₁ ι₂ (h.2.2.1 z x).symm
          (h.2.1.ne (Ne.symm hzx))]
        simp
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hL]
    have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast; field_simp [hsqrt]
  · rw [branchSwapFun_apply_outside ι₁ ι₂ u hu₁ hu₂]
    have hL : ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ
        (X₁.quantumWalk t *ᵥ Pi.single a 1)) u = 0 := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [Matrix.map_apply, branchAntiMatrix_apply_of_ne ι₁ ι₂ (hu₁ z) (hu₂ z)]
      simp
    rw [hL, mul_zero, sub_self]

/-- Block-orthogonal matrix `Q = [B | \mathcal{C}] : Matrix V (V₁ ⊕ K) ℝ` combining the
antisymmetric branch basis `B` with the normalized characteristic matrix `\mathcal{C}` of a
partition `π : V → K`. -/
noncomputable def branchEquitableMatrix {K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
    (ι₁ ι₂ : V₁ → V) (π : V → K) : Matrix V (V₁ ⊕ K) ℝ :=
  Matrix.of fun v i ↦ Sum.elim (branchAntiMatrix ι₁ ι₂ v) (equitableCharMatrix π v) i

theorem branchEquitableMatrix_def {K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
    (ι₁ ι₂ : V₁ → V) (π : V → K) :
    branchEquitableMatrix ι₁ ι₂ π =
      Matrix.of fun v i ↦ Sum.elim (branchAntiMatrix ι₁ ι₂ v) (equitableCharMatrix π v) i := by
  rfl

@[simp, grind =]
theorem branchEquitableMatrix_apply_inl {K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
    (ι₁ ι₂ : V₁ → V) (π : V → K) (v : V) (x : V₁) :
    branchEquitableMatrix ι₁ ι₂ π v (Sum.inl x) = branchAntiMatrix ι₁ ι₂ v x := by rfl

@[simp, grind =]
theorem branchEquitableMatrix_apply_inr {K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
    (ι₁ ι₂ : V₁ → V) (π : V → K) (v : V) (k : K) :
    branchEquitableMatrix ι₁ ι₂ π v (Sum.inr k) = equitableCharMatrix π v k := by rfl

/-- Orthonormality `Qᵀ * Q = 1` of `branchEquitableMatrix ι₁ ι₂ π` whenever `π` is surjective
and constant on each branch pair `{ι₁ x, ι₂ x}`. -/
theorem transpose_branchEquitableMatrix_mul_self {K : Type*} [Fintype V]
    [DecidableEq V₁] [DecidableEq V] [DecidableEq K] {ι₁ ι₂ : V₁ → V}
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) {π : V → K} (hπ : Function.Surjective π)
    (hcell : ∀ x : V₁, π (ι₁ x) = π (ι₂ x)) :
    (branchEquitableMatrix ι₁ ι₂ π)ᵀ * branchEquitableMatrix ι₁ ι₂ π = 1 := by
  have hBB := transpose_branchAntiMatrix_mul_self (V := V) h₁ h₂ hdisj
  have hCC := transpose_equitableCharMatrix_mul_self hπ
  have hBC : (branchAntiMatrix ι₁ ι₂)ᵀ * equitableCharMatrix π = 0 := by
    ext x k
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hsupp : ∀ v ∈ (Finset.univ : Finset V), v ∉ ({ι₁ x, ι₂ x} : Finset V) →
        (branchAntiMatrix ι₁ ι₂)ᵀ x v * equitableCharMatrix π v k = 0 := by
      intro v _ hv
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [hv.1, hv.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({ι₁ x, ι₂ x} : Finset V)) hsupp,
      Finset.sum_pair (hdisj x x)]
    simp only [Matrix.transpose_apply, branchAntiMatrix_apply_ι₁, branchAntiMatrix_apply_ι₂ hdisj,
      equitableCharMatrix_apply, hcell x]
    ring
  ext (x | k) (y | l)
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hBB x) y
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hBC x) l
  · have hCB := congrArg Matrix.transpose hBC
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at hCB
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hCB k) y
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hCC k) l

/-- **Theorem `2c2` (weighted version)**: `Qᵀ U_A(t) Q = diag(U_{A₁}(t), U_{A_\Pi}(t))` for any
surjective equitable partition `π` constant on `{ι₁ x, ι₂ x}`. -/
theorem IsWeightedIsomorphicBranches.conj_branchEquitableMatrix_quantumWalk
    {K : Type*} [Fintype V₁] [Fintype V] [DecidableEq V₁] [DecidableEq V] [Fintype K]
    [DecidableEq K] {A₁ : Matrix V₁ V₁ ℝ} {A : Matrix V V ℝ} {ι₁ ι₂ : V₁ → V}
    (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂) (hA : A.IsSymm)
    {π : V → K} (hπ_surj : Function.Surjective π) {M : Matrix K K ℝ}
    (hπ : Matrix.IsEquitablePartition π M A) (hcell : ∀ x : V₁, π (ι₁ x) = π (ι₂ x)) (t : ℝ) :
    ((branchEquitableMatrix ι₁ ι₂ π).map Complex.ofRealHom)ᵀ *
        A.quantumWalk t *
        (branchEquitableMatrix ι₁ ι₂ π).map Complex.ofRealHom =
      Matrix.fromBlocks (A₁.quantumWalk t) 0 0
        ((Matrix.symmetrizedEquitableQuotient π M).quantumWalk t) := by
  let Q : Matrix V (V₁ ⊕ K) ℂ := (branchEquitableMatrix ι₁ ι₂ π).map Complex.ofRealHom
  let B : Matrix V V₁ ℂ := (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom
  let C : Matrix V K ℂ := (equitableCharMatrix π).map Complex.ofRealHom
  let D : Matrix (V₁ ⊕ K) (V₁ ⊕ K) ℂ :=
    Matrix.fromBlocks (A₁.quantumWalk t) 0 0
      ((Matrix.symmetrizedEquitableQuotient π M).quantumWalk t)
  have hUQ : A.quantumWalk t * Q = Q * D := by
    ext v (x | k)
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL : ∑ w : V, A.quantumWalk t v w * Q w (Sum.inl x) =
          (A.quantumWalk t * B) v x := by
        rw [Matrix.mul_apply]; rfl
      have hR : ∑ i : V₁ ⊕ K, Q v i * D i (Sum.inl x) = (B * A₁.quantumWalk t) v x := by
        rw [Fintype.sum_sum_type, Matrix.mul_apply]
        have hzero : ∑ l : K, Q v (Sum.inr l) * D (Sum.inr l) (Sum.inl x) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [D]
        rw [hzero, add_zero]
        rfl
      rw [hL, hR, h.quantumWalk_mul_branchAntiMatrix hA t]
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL : ∑ w : V, A.quantumWalk t v w * Q w (Sum.inr k) =
          (A.quantumWalk t * C) v k := by
        rw [Matrix.mul_apply]; rfl
      have hR : ∑ i : V₁ ⊕ K, Q v i * D i (Sum.inr k) =
          (C * (Matrix.symmetrizedEquitableQuotient π M).quantumWalk t) v k := by
        rw [Fintype.sum_sum_type, Matrix.mul_apply]
        have hzero : ∑ y : V₁, Q v (Sum.inl y) * D (Sum.inl y) (Sum.inr k) = 0 :=
          Finset.sum_eq_zero fun y _ ↦ by simp [D]
        rw [hzero, zero_add]
        rfl
      rw [hL, hR, quantumWalk_mul_equitableCharMatrix hπ_surj hπ t]
  have hQQ : Qᵀ * Q = 1 := by
    have hreal := congrArg (Matrix.map · Complex.ofRealHom)
      (transpose_branchEquitableMatrix_mul_self h.1 h.2.1 h.2.2.1 hπ_surj hcell)
    rw [Matrix.map_mul, Matrix.transpose_map] at hreal
    ext i j
    have hij := congrFun (congrFun hreal i) j
    simpa [Q, Matrix.one_apply] using hij
  change Qᵀ * A.quantumWalk t * Q = D
  rw [Matrix.mul_assoc, hUQ, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]

/-- **Theorem `2c2` (simple-graph version)**: `Qᵀ U_G(t) Q = diag(U_{X₁}(t), U_{G/\Pi}(t))`. -/
theorem IsIsomorphicBranches.conj_branchEquitableMatrix_quantumWalk
    {K : Type*} [Fintype V₁] [Fintype V] [DecidableEq V₁] [DecidableEq V] [Fintype K]
    [DecidableEq K] {X₁ : SimpleGraph V₁} {G : SimpleGraph V}
    [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {π : V → K} (hπ_surj : Function.Surjective π)
    {M : Matrix K K ℝ} (hπ : Matrix.IsEquitablePartition π M (G.adjMatrix ℝ))
    (hcell : ∀ x : V₁, π (ι₁ x) = π (ι₂ x)) (t : ℝ) :
    ((branchEquitableMatrix ι₁ ι₂ π).map Complex.ofRealHom)ᵀ *
        G.quantumWalk t *
        (branchEquitableMatrix ι₁ ι₂ π).map Complex.ofRealHom =
      Matrix.fromBlocks (X₁.quantumWalk t) 0 0
        ((Matrix.symmetrizedEquitableQuotient π M).quantumWalk t) := by
  rw [← SimpleGraph.adjMatrix_quantumWalk G, ← SimpleGraph.adjMatrix_quantumWalk X₁]
  exact h.weighted.conj_branchEquitableMatrix_quantumWalk G.isSymm_adjMatrix
    hπ_surj hπ hcell t

/-- Canonical orbit quotient map `\pi_{\hat{f}} : V → V₁ ⊕ {y // y ∉ range ι₁ ∪ range ι₂}`
sending `{ι₁ x, ι₂ x} ↦ Sum.inl x` and each remaining vertex `y` to a singleton `Sum.inr y`. -/
noncomputable def branchOrbitMap (ι₁ ι₂ : V₁ → V) (v : V) :
    V₁ ⊕ {y : V // (∀ x : V₁, y ≠ ι₁ x) ∧ (∀ x : V₁, y ≠ ι₂ x)} := by
  classical
  exact if h₁ : ∃ x : V₁, ι₁ x = v then Sum.inl (Classical.choose h₁)
    else if h₂ : ∃ x : V₁, ι₂ x = v then Sum.inl (Classical.choose h₂)
    else Sum.inr ⟨v, ⟨fun x hv ↦ h₁ ⟨x, hv.symm⟩, fun x hv ↦ h₂ ⟨x, hv.symm⟩⟩⟩

theorem branchOrbitMap_apply_ι₁ {ι₁ ι₂ : V₁ → V} (h₁ : Function.Injective ι₁) (x : V₁) :
    branchOrbitMap ι₁ ι₂ (ι₁ x) = Sum.inl x := by
  classical
  by_cases h1 : ∃ z : V₁, ι₁ z = ι₁ x
  · rw [branchOrbitMap]
    simp only [h1, ↓reduceDIte]
    exact congrArg Sum.inl (h₁ (Classical.choose_spec h1))
  · exact absurd ⟨x, rfl⟩ h1

theorem branchOrbitMap_apply_ι₂ {ι₁ ι₂ : V₁ → V} (h₂ : Function.Injective ι₂)
    (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) (x : V₁) :
    branchOrbitMap ι₁ ι₂ (ι₂ x) = Sum.inl x := by
  classical
  have h1 : ¬ ∃ z : V₁, ι₁ z = ι₂ x := fun ⟨z, hz⟩ ↦ hdisj z x hz
  by_cases h2 : ∃ z : V₁, ι₂ z = ι₂ x
  · rw [branchOrbitMap]
    simp only [h1, h2, ↓reduceDIte]
    exact congrArg Sum.inl (h₂ (Classical.choose_spec h2))
  · exact absurd ⟨x, rfl⟩ h2

theorem branchOrbitMap_apply_outside (ι₁ ι₂ : V₁ → V)
    (y : {y : V // (∀ x : V₁, y ≠ ι₁ x) ∧ (∀ x : V₁, y ≠ ι₂ x)}) :
    branchOrbitMap ι₁ ι₂ y.1 = Sum.inr y := by
  classical
  have h1 : ¬ ∃ x : V₁, ι₁ x = y.1 := fun ⟨x, hx⟩ ↦ y.2.1 x hx.symm
  have h2 : ¬ ∃ x : V₁, ι₂ x = y.1 := fun ⟨x, hx⟩ ↦ y.2.2 x hx.symm
  rw [branchOrbitMap]
  simp only [h1, h2, ↓reduceDIte]

theorem branchOrbitMap_surjective {ι₁ ι₂ : V₁ → V} (h₁ : Function.Injective ι₁) :
    Function.Surjective (branchOrbitMap ι₁ ι₂) := by
  rintro (x | y)
  · exact ⟨ι₁ x, branchOrbitMap_apply_ι₁ h₁ x⟩
  · exact ⟨y.1, branchOrbitMap_apply_outside ι₁ ι₂ y⟩

/-- The orbit partition `branchOrbitMap ι₁ ι₂` of `\hat{f}` is equitable for `A`. -/
theorem IsWeightedIsomorphicBranches.isEquitablePartition_branchOrbitMap
    [Fintype V] [DecidableEq V₁] [DecidableEq V]
    {A₁ : Matrix V₁ V₁ ℝ} {A : Matrix V V ℝ} {ι₁ ι₂ : V₁ → V}
    (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂) (hA : A.IsSymm) :
    ∃ M : Matrix (V₁ ⊕ {y : V // (∀ x : V₁, y ≠ ι₁ x) ∧ (∀ x : V₁, y ≠ ι₂ x)})
      (V₁ ⊕ {y : V // (∀ x : V₁, y ≠ ι₁ x) ∧ (∀ x : V₁, y ≠ ι₂ x)}) ℝ,
      Matrix.IsEquitablePartition (branchOrbitMap ι₁ ι₂) M A := by
  classical
  let K := V₁ ⊕ {y : V // (∀ x : V₁, y ≠ ι₁ x) ∧ (∀ x : V₁, y ≠ ι₂ x)}
  let M : Matrix K K ℝ := Matrix.of fun i j ↦ match i, j with
    | Sum.inl x, Sum.inl z => A₁ x z
    | Sum.inl x, Sum.inr y => A (ι₁ x) y.1
    | Sum.inr y, Sum.inl z => 2 * A y.1 (ι₁ z)
    | Sum.inr y, Sum.inr y' => A y.1 y'.1
  refine ⟨M, fun u j ↦ ?_⟩
  have hfilt_inl (z : V₁) :
      Finset.univ.filter (fun v : V ↦ branchOrbitMap ι₁ ι₂ v = Sum.inl z) = {ι₁ z, ι₂ z} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases branch_vertex_cases ι₁ ι₂ v with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨hv₁, hv₂⟩
    · rw [branchOrbitMap_apply_ι₁ h.1]
      refine ⟨fun heq ↦ Or.inl (congrArg ι₁ (Sum.inl.inj heq)), fun heq ↦ ?_⟩
      rcases heq with heq | heq
      · rw [h.1 heq]
      · exact absurd heq (h.2.2.1 w z)
    · rw [branchOrbitMap_apply_ι₂ h.2.1 h.2.2.1]
      refine ⟨fun heq ↦ Or.inr (congrArg ι₂ (Sum.inl.inj heq)), fun heq ↦ ?_⟩
      rcases heq with heq | heq
      · exact absurd heq.symm (h.2.2.1 z w)
      · rw [h.2.1 heq]
    · rw [branchOrbitMap_apply_outside ι₁ ι₂ ⟨v, hv₁, hv₂⟩]
      constructor
      · intro heq; cases heq
      · intro heq
        rcases heq with heq | heq
        · exact absurd heq (hv₁ z)
        · exact absurd heq (hv₂ z)
  have hfilt_inr (y : {y : V // (∀ x : V₁, y ≠ ι₁ x) ∧ (∀ x : V₁, y ≠ ι₂ x)}) :
      Finset.univ.filter (fun v : V ↦ branchOrbitMap ι₁ ι₂ v = Sum.inr y) = {y.1} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases branch_vertex_cases ι₁ ι₂ v with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨hv₁, hv₂⟩
    · rw [branchOrbitMap_apply_ι₁ h.1]
      constructor
      · intro heq; cases heq
      · intro heq; exact absurd (Eq.symm heq) (y.2.1 w)
    · rw [branchOrbitMap_apply_ι₂ h.2.1 h.2.2.1]
      constructor
      · intro heq; cases heq
      · intro heq; exact absurd (Eq.symm heq) (y.2.2 w)
    · rw [branchOrbitMap_apply_outside ι₁ ι₂ ⟨v, hv₁, hv₂⟩]
      exact ⟨fun heq ↦ congrArg Subtype.val (Sum.inr.inj heq),
        fun heq ↦ congrArg Sum.inr (Subtype.ext heq)⟩
  rcases branch_vertex_cases ι₁ ι₂ u with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨hu₁, hu₂⟩ <;>
    rcases j with z | y
  · rw [hfilt_inl z, Finset.sum_pair (h.2.2.1 z z), branchOrbitMap_apply_ι₁ h.1]
    simp [M, h.2.2.2.1 x z, h.2.2.2.2.2.1 x z]
  · rw [hfilt_inr y, Finset.sum_singleton, branchOrbitMap_apply_ι₁ h.1]
    simp [M]
  · rw [hfilt_inl z, Finset.sum_pair (h.2.2.1 z z), branchOrbitMap_apply_ι₂ h.2.1 h.2.2.1]
    simp [M, h.apply_ι₂_ι₁ hA x z, h.2.2.2.2.1 x z]
  · rw [hfilt_inr y, Finset.sum_singleton, branchOrbitMap_apply_ι₂ h.2.1 h.2.2.1]
    simp [M, (h.2.2.2.2.2.2 x y.1 y.2.1 y.2.2).symm]
  · rw [hfilt_inl z, Finset.sum_pair (h.2.2.1 z z),
      branchOrbitMap_apply_outside ι₁ ι₂ ⟨u, hu₁, hu₂⟩]
    simp only [M, Matrix.of_apply, ← h.apply_outside_left hA z u hu₁ hu₂]
    ring
  · rw [hfilt_inr y, Finset.sum_singleton, branchOrbitMap_apply_outside ι₁ ι₂ ⟨u, hu₁, hu₂⟩]
    simp [M]

end BranchSpectralAndBlock

/-! ### 4. State Transfer Bridges and Converse (Lemma `2l4`) -/

section BranchTransferBridges

variable {V₁ V : Type*}

private lemma areLinearlyIndependentPairs_branch {ι₁ ι₂ : V₁ → V} (h₁ : Function.Injective ι₁)
    (hdisj : ∀ x y : V₁, ι₁ x ≠ ι₂ y) {a b : V₁} (hab : a ≠ b) :
    AreLinearlyIndependentPairs (ι₁ a) (ι₂ a) (ι₁ b) (ι₂ b) := by
  rw [areLinearlyIndependentPairs_def]
  refine ⟨hdisj a a, hdisj b b, fun heq ↦ ?_⟩
  have hmem : ι₁ a ∈ ({ι₁ b, ι₂ b} : Set V) := by
    rw [← heq]; exact Set.mem_insert (ι₁ a) _
  rcases hmem with h1 | h2
  · exact hab (h₁ h1)
  · exact hdisj a b h2

variable [Fintype V₁] [Fintype V] [DecidableEq V₁] [DecidableEq V]

/-- Vertex PST in `X₁` between `a` and `b` at time `τ` induces PPST in `G` between
`(ι₁ a, ι₂ a)` and `(ι₁ b, ι₂ b)` at time `τ`. -/
theorem IsIsomorphicBranches.hasPerfectPairStateTransferAt {X₁ : SimpleGraph V₁}
    {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {a b : V₁} {τ : ℝ}
    (hpst : X₁.HasPerfectStateTransferAt a b τ) :
    HasPerfectPairStateTransferAt G (ι₁ a) (ι₂ a) (ι₁ b) (ι₂ b) τ := by
  rw [X₁.hasPerfectStateTransferAt_def] at hpst
  obtain ⟨hab, _, γ, _, hmul⟩ := hpst
  rw [hasPerfectPairStateTransferAt_def]
  refine ⟨areLinearlyIndependentPairs_branch h.1 h.2.2.1 hab, γ, ?_⟩
  rw [h.quantumWalk_mulVec_pairDiffVec τ a, hmul, Matrix.mulVec_smul, smul_comm,
    ← pairDiffVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec h.2.2.1]

/-- Vertex PST in `X₁` between `a` and `b` induces PPST in `G` between `(ι₁ a, ι₂ a)` and
`(ι₁ b, ι₂ b)`. -/
theorem IsIsomorphicBranches.hasPerfectPairStateTransfer {X₁ : SimpleGraph V₁}
    {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {a b : V₁} (hpst : X₁.HasPerfectStateTransfer a b) :
    HasPerfectPairStateTransfer G (ι₁ a) (ι₂ a) (ι₁ b) (ι₂ b) := by
  rw [X₁.hasPerfectStateTransfer_def] at hpst
  obtain ⟨τ, hτ⟩ := hpst
  rw [hasPerfectPairStateTransfer_def]
  exact ⟨τ, h.hasPerfectPairStateTransferAt hτ⟩

/-- Vertex PGST in `X₁` between `a` and `b` induces pair-PGST in `G` between `(ι₁ a, ι₂ a)` and
`(ι₁ b, ι₂ b)`. -/
theorem IsIsomorphicBranches.hasPrettyGoodPairStateTransferWith {X₁ : SimpleGraph V₁}
    {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {a b : V₁} {γ : ℂ} {t : ℕ → ℝ}
    (hpgst : X₁.HasPGSTWith a b γ t) :
    HasPrettyGoodPairStateTransferWith G (ι₁ a) (ι₂ a) (ι₁ b) (ι₂ b) γ t := by
  obtain ⟨hab, htend⟩ := (X₁.hasPGSTWith_iff_tendsto_mulVec a b γ t).mp hpgst
  rw [hasPrettyGoodPairStateTransferWith_def]
  refine ⟨areLinearlyIndependentPairs_branch h.1 h.2.2.1 hab, ?_⟩
  let L : (V₁ → ℂ) → (V → ℂ) :=
    fun x ↦ (Real.sqrt 2 : ℂ) • ((branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom *ᵥ x)
  have hcont : Continuous L := by
    refine continuous_const_smul (Real.sqrt 2 : ℂ) |>.comp (continuous_pi fun v ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have heq : (fun k ↦ G.quantumWalk (t k) *ᵥ pairDiffVec (ι₁ a) (ι₂ a)) =
      fun k ↦ L (X₁.quantumWalk (t k) *ᵥ Pi.single a 1) :=
    funext fun k ↦ h.quantumWalk_mulVec_pairDiffVec (t k) a
  have hrhs : L (γ • Pi.single b 1) = γ • (pairDiffVec (ι₁ b) (ι₂ b) : V → ℂ) := by
    dsimp only [L]
    rw [Matrix.mulVec_smul, smul_comm,
      ← pairDiffVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec h.2.2.1]
  rw [heq, ← hrhs]
  exact (hcont.tendsto _).comp htend

/-- Vertex PGST in `X₁` between `a` and `b` induces pair-PGST in `G` between `(ι₁ a, ι₂ a)` and
`(ι₁ b, ι₂ b)`. -/
theorem IsIsomorphicBranches.hasPrettyGoodPairStateTransfer {X₁ : SimpleGraph V₁}
    {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {a b : V₁} (hpgst : X₁.HasPrettyGoodStateTransfer a b) :
    HasPrettyGoodPairStateTransfer G (ι₁ a) (ι₂ a) (ι₁ b) (ι₂ b) := by
  rw [X₁.hasPrettyGoodStateTransfer_def] at hpgst
  obtain ⟨γ, t, ht⟩ := hpgst
  rw [hasPrettyGoodPairStateTransfer_def]
  exact ⟨γ, t, h.hasPrettyGoodPairStateTransferWith ht⟩

/-- **Lemma `2l4` (weighted version)**: if weighted pair-PGST occurs from `(ι₁ a, ι₂ a)` to
`(c, d)` in `A`, then `{c, d} = {ι₁ b, ι₂ b}` for some `b : V₁` and `(U_{A₁}(t_k))_{b, a}`
converges to a unit phase. -/
theorem IsWeightedIsomorphicBranches.exists_tendsto_of_weightedPairPGST
    {A₁ : Matrix V₁ V₁ ℝ} {A : Matrix V V ℝ} {ι₁ ι₂ : V₁ → V}
    (h : IsWeightedIsomorphicBranches A₁ A ι₁ ι₂) (hA : A.IsSymm) {a : V₁} {c d : V}
    (hpgst : HasWeightedPairPGST A (ι₁ a) (ι₂ a) c d) :
    ∃ b : V₁, ((c = ι₁ b ∧ d = ι₂ b) ∨ (c = ι₂ b ∧ d = ι₁ b)) ∧
      HasWeightedPairPGST A (ι₁ a) (ι₂ a) (ι₁ b) (ι₂ b) ∧
      ∃ γ : ℂ, ∃ t : ℕ → ℝ, ‖γ‖ = 1 ∧
        Filter.Tendsto (fun k ↦ A₁.quantumWalk (t k) *ᵥ Pi.single a 1) Filter.atTop
          (𝓝 (γ • Pi.single b 1)) := by
  rw [hasWeightedPairPGST_def] at hpgst
  obtain ⟨γ₀, t, hpgst₀⟩ := hpgst
  have hγ₀ : ‖γ₀‖ = 1 := hpgst₀.norm_phase_eq_one hA
  have hγ₀_ne : γ₀ ≠ 0 := norm_ne_zero_iff.mp (hγ₀.symm ▸ one_ne_zero)
  have hc_in : (∃ b : V₁, c = ι₁ b) ∨ (∃ b : V₁, c = ι₂ b) := by
    by_contra hnot
    push Not at hnot
    rw [hasWeightedPairPGSTWith_def] at hpgst₀
    have hc_tend := (tendsto_pi_nhds.mp hpgst₀.2) c
    have hzero (k : ℕ) : (A.quantumWalk (t k) *ᵥ pairDiffVec (ι₁ a) (ι₂ a)) c = 0 := by
      rw [h.quantumWalk_mulVec_pairDiffVec hA (t k) a, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct]
      have hsum0 : ∑ z : V₁, (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom c z *
          (A₁.quantumWalk (t k) *ᵥ Pi.single a 1) z = 0 :=
        Finset.sum_eq_zero fun z _ ↦ by
          rw [Matrix.map_apply, branchAntiMatrix_apply_of_ne ι₁ ι₂ (hnot.1 z) (hnot.2 z)]
          simp
      rw [hsum0, mul_zero]
    simp_rw [hzero] at hc_tend
    have hlim0 : γ₀ • (pairDiffVec c d : V → ℂ) c = 0 :=
      tendsto_nhds_unique hc_tend tendsto_const_nhds
    have hcd : c ≠ d := ((areLinearlyIndependentPairs_def _ _ _ _).mp hpgst₀.1).2.1
    simp only [smul_eq_mul, pairDiffVec_apply, ↓reduceIte, hcd, sub_zero, mul_one] at hlim0
    exact hγ₀_ne hlim0
  let f := branchSwapEquiv h.1 h.2.1 h.2.2.1
  have hf : IsWeightAut A f := h.isWeightAut_branchSwapEquiv hA
  have hpgst_orig : HasWeightedPairPGST A (ι₁ a) (ι₂ a) c d := by
    rw [hasWeightedPairPGST_def]; exact ⟨γ₀, t, hpgst₀⟩
  have hset_eq : ({f c, f d} : Set V) = {c, d} := by
    refine (HasWeightedPairPGST.aut_pair_set_eq_iff hA hf hpgst_orig).mp ?_
    simp [f, Set.pair_comm]
  have hfc_ne : f c ≠ c := by
    rcases hc_in with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simp only [f, branchSwapEquiv_apply_ι₁]; exact (h.2.2.1 b b).symm
    · simp only [f, branchSwapEquiv_apply_ι₂]; exact h.2.2.1 b b
  have hfc_mem : f c = c ∨ f c = d := by
    simpa using (Set.ext_iff.mp hset_eq (f c)).mp (Set.mem_insert (f c) _)
  have hfcd : f c = d := hfc_mem.resolve_left hfc_ne
  obtain ⟨b, hcases, γ, hpgst_b⟩ : ∃ b : V₁, ((c = ι₁ b ∧ d = ι₂ b) ∨ (c = ι₂ b ∧ d = ι₁ b)) ∧
      ∃ γ : ℂ, HasWeightedPairPGSTWith A (ι₁ a) (ι₂ a) (ι₁ b) (ι₂ b) γ t := by
    rcases hc_in with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have hd : d = ι₂ b := by simpa [f] using hfcd.symm
      subst hd
      exact ⟨b, Or.inl ⟨rfl, rfl⟩, γ₀, hpgst₀⟩
    · have hd : d = ι₁ b := by simpa [f] using hfcd.symm
      subst hd
      rw [hasWeightedPairPGSTWith_def] at hpgst₀
      refine ⟨b, Or.inr ⟨rfl, rfl⟩, -γ₀, ?_⟩
      rw [hasWeightedPairPGSTWith_def]
      refine ⟨hpgst₀.1.swap_right, ?_⟩
      simpa [pairDiffVec_swap (ι₂ b) (ι₁ b), smul_neg, neg_smul] using hpgst₀.2.neg
  have hγ : ‖γ‖ = 1 := hpgst_b.norm_phase_eq_one hA
  let B : Matrix V V₁ ℂ := (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom
  have hBB : Bᵀ * B = 1 := by
    have hreal := congrArg (Matrix.map · Complex.ofRealHom)
      (transpose_branchAntiMatrix_mul_self (V := V) h.1 h.2.1 h.2.2.1)
    rw [Matrix.map_mul, Matrix.transpose_map] at hreal
    ext i j
    have hij := congrFun (congrFun hreal i) j
    simpa [B, Matrix.one_apply] using hij
  have hinv_sqrt : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
    have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast; field_simp [hsqrt]
  let L : (V → ℂ) → (V₁ → ℂ) := fun z ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Bᵀ *ᵥ z)
  have hcont : Continuous L := by
    refine continuous_const_smul _ |>.comp (continuous_pi fun x ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hL_step (k : ℕ) : L (A.quantumWalk (t k) *ᵥ pairDiffVec (ι₁ a) (ι₂ a)) =
      A₁.quantumWalk (t k) *ᵥ Pi.single a 1 := by
    dsimp only [L]
    rw [h.quantumWalk_mulVec_pairDiffVec hA (t k) a, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec, smul_smul, hinv_sqrt, one_smul]
  have hL_rhs : L (γ • pairDiffVec (ι₁ b) (ι₂ b)) = γ • Pi.single b 1 := by
    dsimp only [L]
    rw [pairDiffVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec h.2.2.1, smul_comm γ,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec,
      smul_smul, hinv_sqrt, one_smul]
  have hpgst_b_ex : HasWeightedPairPGST A (ι₁ a) (ι₂ a) (ι₁ b) (ι₂ b) := by
    rw [hasWeightedPairPGST_def]; exact ⟨γ, t, hpgst_b⟩
  rw [hasWeightedPairPGSTWith_def] at hpgst_b
  refine ⟨b, hcases, hpgst_b_ex, γ, t, hγ, ?_⟩
  have htend := (hcont.tendsto _).comp hpgst_b.2
  simp_rw [Function.comp_def, hL_step] at htend
  rwa [hL_rhs] at htend

/-- **Lemma `2l4` (simple-graph version)**: if pretty good pair state transfer occurs from
`(ι₁ a, ι₂ a)` in `G`, then there exists `b : V₁` such that it occurs between `(ι₁ a, ι₂ a)`
and `(ι₁ b, ι₂ b)` and `X₁` admits pretty good state transfer between `a` and `b`. -/
theorem IsIsomorphicBranches.exists_hasPrettyGoodStateTransfer_of_pair
    {X₁ : SimpleGraph V₁} {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj]
    {ι₁ ι₂ : V₁ → V} (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {a : V₁} {c d : V}
    (hpgst : HasPrettyGoodPairStateTransfer G (ι₁ a) (ι₂ a) c d) :
    ∃ b : V₁, ((c = ι₁ b ∧ d = ι₂ b) ∨ (c = ι₂ b ∧ d = ι₁ b)) ∧
      HasPrettyGoodPairStateTransfer G (ι₁ a) (ι₂ a) (ι₁ b) (ι₂ b) ∧
      X₁.HasPrettyGoodStateTransfer a b := by
  rw [hasPrettyGoodPairStateTransfer_iff_weighted] at hpgst
  obtain ⟨b, hcases, hpgst_b, γ, t, _, htend⟩ :=
    h.weighted.exists_tendsto_of_weightedPairPGST G.isSymm_adjMatrix hpgst
  have hab : a ≠ b := by
    rintro rfl
    rw [hasWeightedPairPGST_def] at hpgst_b
    obtain ⟨γ', t', hpgst_b'⟩ := hpgst_b
    rw [hasWeightedPairPGSTWith_def] at hpgst_b'
    obtain ⟨hlin, _⟩ := hpgst_b'
    rw [areLinearlyIndependentPairs_def] at hlin
    exact hlin.2.2 rfl
  simp_rw [SimpleGraph.adjMatrix_quantumWalk X₁] at htend
  refine ⟨b, hcases, (hasPrettyGoodPairStateTransfer_iff_weighted G _ _ _ _).mpr hpgst_b, ?_⟩
  rw [X₁.hasPrettyGoodStateTransfer_def]
  exact ⟨γ, t, (X₁.hasPGSTWith_iff_tendsto_mulVec a b γ t).mpr ⟨hab, htend⟩⟩

end BranchTransferBridges

/-! ### 5. Sedentary Vertices (Corollary `3c3`) and Pair Fractional Revival -/

section SedentaryAndFractionalRevival

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex `a` in a simple graph `G` is **`C`-sedentary** if `0 < C ≤ 1` and
`|e_a^T U_G(t) e_a| ≥ C` for all `t > 0`. -/
def IsSedentaryVertex (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 1 ∧ ∀ t : ℝ, 0 < t → C ≤ ‖G.quantumWalk t a a‖

theorem isSedentaryVertex_def (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (C : ℝ) :
    IsSedentaryVertex G a C ↔ 0 < C ∧ C ≤ 1 ∧ ∀ t : ℝ, 0 < t → C ≤ ‖G.quantumWalk t a a‖ :=
  Iff.rfl

/-- Characterization of `C`-sedentariness in terms of `\inf_{t > 0} |e_a^T U_G(t) e_a| ≥ C`. -/
theorem isSedentaryVertex_iff_le_csInf (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (C : ℝ) :
    IsSedentaryVertex G a C ↔
      0 < C ∧ C ≤ 1 ∧ C ≤ sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = ‖G.quantumWalk t a a‖} := by
  let S : Set ℝ := {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = ‖G.quantumWalk t a a‖}
  have hne : S.Nonempty := ⟨‖G.quantumWalk 1 a a‖, 1, zero_lt_one, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro r ⟨t, _, rfl⟩; exact norm_nonneg _⟩
  rw [isSedentaryVertex_def, le_csInf_iff hbdd hne]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro h r ⟨t, ht, rfl⟩; exact h t ht
  · intro h t ht; exact h _ ⟨t, ht, rfl⟩

/-- `C`-sedentariness implies `C ≤ ‖G.quantumWalk t a a‖` for all `t : ℝ`. -/
theorem IsSedentaryVertex.le_norm_quantumWalk_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : V} {C : ℝ} (h : IsSedentaryVertex G a C) (t : ℝ) :
    C ≤ ‖G.quantumWalk t a a‖ := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hneg := h.2.2 (-t) (neg_pos.mpr hlt)
    have hconj : G.quantumWalk t a a = star (G.quantumWalk (-t) a a) := by
      have hc := congrFun (congrFun (G.quantumWalk_conjTranspose (-t)) a) a
      simpa using hc.symm
    rwa [hconj, norm_star]
  · simp [h.2.1]
  · exact h.2.2 t hgt

/-- A `C`-sedentary vertex in `G` admits no pretty good state transfer to any other vertex. -/
theorem IsSedentaryVertex.not_hasPrettyGoodStateTransfer {G : SimpleGraph V} [DecidableRel G.Adj]
    {a : V} {C : ℝ} (h : IsSedentaryVertex G a C) (b : V) :
    ¬ G.HasPrettyGoodStateTransfer a b := by
  rw [G.hasPrettyGoodStateTransfer_def]
  rintro ⟨γ, t, hpgst⟩
  obtain ⟨hab, htend⟩ := (G.hasPGSTWith_iff_tendsto_mulVec a b γ t).mp hpgst
  have ha_tend := ((tendsto_pi_nhds.mp htend) a).norm
  have h0 : ‖(γ • (Pi.single b 1 : V → ℂ)) a‖ = 0 := by
    simp [Pi.single_eq_of_ne hab]
  rw [h0] at ha_tend
  have hle : Filter.Tendsto (fun _ : ℕ ↦ C) Filter.atTop (𝓝 C) := tendsto_const_nhds
  have hC0 : C ≤ 0 := le_of_tendsto_of_tendsto' hle ha_tend fun k ↦ by
    simpa [Matrix.mulVec_single_one] using h.le_norm_quantumWalk_apply (t k)
  linarith [h.1]

/-- **Corollary `3c3`**: if `X₁` and `G` are isomorphic branches and `a` is `C`-sedentary in
`X₁`, then `G` admits no pretty good pair state transfer from `(ι₁ a, ι₂ a)`. -/
theorem IsIsomorphicBranches.not_hasPrettyGoodPairStateTransfer_of_sedentary
    {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {X₁ : SimpleGraph V₁} {G : SimpleGraph V}
    [DecidableRel X₁.Adj] [DecidableRel G.Adj] {ι₁ ι₂ : V₁ → V}
    (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {a : V₁} {C : ℝ} (hsed : IsSedentaryVertex X₁ a C)
    (c d : V) : ¬ HasPrettyGoodPairStateTransfer G (ι₁ a) (ι₂ a) c d := by
  intro hpgst
  obtain ⟨b, _, _, hpgst_X₁⟩ := h.exists_hasPrettyGoodStateTransfer_of_pair hpgst
  exact hsed.not_hasPrettyGoodStateTransfer b hpgst_X₁

/-- `G` admits **pair fractional revival** at time `τ > 0` between `(a, b)` and `(c, d)` with
amplitudes `α, β : ℂ` (`β ≠ 0`) if `AreLinearlyIndependentPairs a b c d` and
`U_G(τ) pairStateVec a b = α • pairStateVec a b + β • pairStateVec c d`. -/
def HasPairFractionalRevivalAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V) (τ : ℝ) (α β : ℂ) : Prop :=
  AreLinearlyIndependentPairs a b c d ∧ 0 < τ ∧ β ≠ 0 ∧
    G.quantumWalk τ *ᵥ pairStateVec a b = α • pairStateVec a b + β • pairStateVec c d

theorem hasPairFractionalRevivalAt_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V) (τ : ℝ) (α β : ℂ) :
    HasPairFractionalRevivalAt G a b c d τ α β ↔
      AreLinearlyIndependentPairs a b c d ∧ 0 < τ ∧ β ≠ 0 ∧
        G.quantumWalk τ *ᵥ pairStateVec a b = α • pairStateVec a b + β • pairStateVec c d := Iff.rfl

theorem hasPairFractionalRevivalAt_iff_pairDiffVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c d : V) (τ : ℝ) (α β : ℂ) :
    HasPairFractionalRevivalAt G a b c d τ α β ↔
      AreLinearlyIndependentPairs a b c d ∧ 0 < τ ∧ β ≠ 0 ∧
        G.quantumWalk τ *ᵥ pairDiffVec a b = α • pairDiffVec a b + β • pairDiffVec c d := by
  rw [hasPairFractionalRevivalAt_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hinv : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  simp only [pairStateVec_def, Matrix.mulVec_smul, ← smul_add,
    smul_comm _ ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  exact ⟨fun h ↦ smul_right_injective _ hinv h, congrArg _⟩

/-- `G` admits **pair fractional revival** between `(a, b)` and `(c, d)`. -/
def HasPairFractionalRevival (G : SimpleGraph V) [DecidableRel G.Adj] (a b c d : V) : Prop :=
  ∃ τ : ℝ, ∃ α β : ℂ, HasPairFractionalRevivalAt G a b c d τ α β

theorem hasPairFractionalRevival_def (G : SimpleGraph V) [DecidableRel G.Adj] (a b c d : V) :
    HasPairFractionalRevival G a b c d ↔
      ∃ τ : ℝ, ∃ α β : ℂ, HasPairFractionalRevivalAt G a b c d τ α β := Iff.rfl

/-- **Pair fractional revival corollary**: proper vertex fractional revival in `X₁` between `a`
and `b` induces pair fractional revival in `G` between `(ι₁ a, ι₂ a)` and `(ι₁ b, ι₂ b)`. -/
theorem IsIsomorphicBranches.hasPairFractionalRevivalAt {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    {X₁ : SimpleGraph V₁} {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj]
    {ι₁ ι₂ : V₁ → V} (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {a b : V₁} {τ : ℝ} {α β : ℂ}
    (hfr : (X₁.adjMatrix ℝ).HasProperFractionalRevivalWithAt a b α β τ) :
    HasPairFractionalRevivalAt G (ι₁ a) (ι₂ a) (ι₁ b) (ι₂ b) τ α β := by
  rw [Matrix.hasProperFractionalRevivalWithAt_def, Matrix.hasFractionalRevivalWithAt_def,
    SimpleGraph.adjMatrix_quantumWalk X₁ τ] at hfr
  obtain ⟨⟨hab, hτ, _, hmul⟩, hβ⟩ := hfr
  rw [hasPairFractionalRevivalAt_iff_pairDiffVec]
  refine ⟨areLinearlyIndependentPairs_branch h.1 h.2.2.1 hab, hτ, hβ, ?_⟩
  rw [h.quantumWalk_mulVec_pairDiffVec τ a, hmul, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, smul_add, smul_comm (Real.sqrt 2 : ℂ) α, smul_comm (Real.sqrt 2 : ℂ) β,
    ← pairDiffVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec h.2.2.1,
    ← pairDiffVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec h.2.2.1]

/-- Unparameterized pair fractional revival corollary on isomorphic branches. -/
theorem IsIsomorphicBranches.hasPairFractionalRevival {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    {X₁ : SimpleGraph V₁} {G : SimpleGraph V} [DecidableRel X₁.Adj] [DecidableRel G.Adj]
    {ι₁ ι₂ : V₁ → V} (h : IsIsomorphicBranches X₁ G ι₁ ι₂) {a b : V₁}
    (hfr : (X₁.adjMatrix ℝ).HasProperFractionalRevival a b) :
    HasPairFractionalRevival G (ι₁ a) (ι₂ a) (ι₁ b) (ι₂ b) := by
  rw [Matrix.hasProperFractionalRevival_def] at hfr
  simp_rw [Matrix.hasProperFractionalRevivalAt_def] at hfr
  obtain ⟨τ, α, β, hτ⟩ := hfr
  exact ⟨τ, α, β, h.hasPairFractionalRevivalAt hτ⟩

/-- **`P_9` pair fractional revival**: embedding two disjoint copies of `P_4` (`0..3` and
`8..5`) as isomorphic branches of `P_9` yields `(-cos(π/√5), -i sin(π/√5))`-pair fractional
revival between `(0, 8)` and `(3, 5)` (1-indexed `(1, 9)` and `(4, 6)`) at `2π / √5`. -/
theorem hasPairFractionalRevivalAt_pathGraph_nine :
    HasPairFractionalRevivalAt (SimpleGraph.pathGraph 9) 0 8 3 5 (2 * Real.pi / Real.sqrt 5)
      (-Complex.cos (Real.pi / Real.sqrt 5))
      (-Complex.I * Complex.sin (Real.pi / Real.sqrt 5)) := by
  let ι₁ : Fin 4 → Fin 9 := fun i ↦ ⟨i.1, by omega⟩
  let ι₂ : Fin 4 → Fin 9 := fun i ↦ ⟨8 - i.1, by omega⟩
  have hbr : IsIsomorphicBranches (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 9) ι₁ ι₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy; exact Fin.ext (Fin.mk.inj hxy)
    · intro x y hxy; have hval := Fin.mk.inj hxy; ext; omega
    · intro x y hxy; have hval := Fin.mk.inj hxy; omega
    · intro x y; simp only [SimpleGraph.pathGraph_adj, ι₁]
    · intro x y; simp only [SimpleGraph.pathGraph_adj, ι₂]; omega
    · intro x y; simp only [SimpleGraph.pathGraph_adj, ι₁, ι₂]; omega
    · intro x y hy₁ hy₂
      have hy4 : y = 4 := by
        have h0 := hy₁ 0; have h1 := hy₁ 1; have h2 := hy₁ 2; have h3 := hy₁ 3
        have h5 := hy₂ 3; have h6 := hy₂ 2; have h7 := hy₂ 1; have h8 := hy₂ 0
        fin_cases y <;> simp_all [ι₁, ι₂]
      subst hy4
      fin_cases x <;> decide
  exact hbr.hasPairFractionalRevivalAt SimpleGraph.hasProperFractionalRevivalWithAt_pathGraph_four

theorem hasPairFractionalRevival_pathGraph_nine :
    HasPairFractionalRevival (SimpleGraph.pathGraph 9) 0 8 3 5 :=
  ⟨_, _, _, hasPairFractionalRevivalAt_pathGraph_nine⟩

end SedentaryAndFractionalRevival

end Papers.arxiv_2402_07078
