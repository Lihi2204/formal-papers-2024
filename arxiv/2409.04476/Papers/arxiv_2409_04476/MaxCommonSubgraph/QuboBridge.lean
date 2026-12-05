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

public import Papers.arxiv_2409_04476.MaxCommonSubgraph.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical QUBO Matrix Realizations for Induced Subgraph and MCIS

Variable-count identities and canonical `Optimization.Qubo.quboObj` and
`Optimization.Qubo.IsQUBOMinSol` matrix realizations for the Induced Sub-graph QUBO formulation
(`(V₁ × V₂) ⊕ V₂`) and the Maximum Common Induced Sub-graph (MCIS) and penalized-MCIS QUBO
formulations (`(V₁ × V₂) ⊕ V₁ ⊕ V₂`) from Fuidio, Canale, and Sotelo, *"QUBO formulation for
the Snake-in-the-box and Coil-in-the-box problems"*, `arXiv:2409.04476v1`.

## Main declarations

- **Variable-count lemmas**: `card_inducedVars`, `card_mcisVars`.
- **Induced Sub-graph QUBO bridge**: `packInducedVars`, `packInducedVars_inl`,
  `packInducedVars_inr`, `isBinaryVec_packInducedVars_iff`, `unpackInducedX`,
  `unpackInducedX_apply`, `unpackInducedS`, `unpackInducedS_apply`, `packInducedVars_unpack`,
  `hbPairCoeff`, `hbPairCoeff_def`, `hbPairCoeff_symm`, `inducedQuboMatrix`,
  `inducedQuboMatrix_def`, `inducedQuboLinear`, `inducedQuboLinear_inl`,
  `inducedQuboLinear_inr`, `inducedQuboConst`, `inducedQuboConst_def`,
  `isSymm_inducedQuboMatrix`, `quboObj_packInducedVars_eq_quboInduced`,
  `isQUBOMinSol_packInducedVars_iff_induced`.
- **MCIS and penalized-MCIS QUBO bridge**: `packMcisVars`, `packMcisVars_inl`,
  `packMcisVars_inr_inl`, `packMcisVars_inr_inr`, `isBinaryVec_packMcisVars_iff`, `unpackMcisX`,
  `unpackMcisP`, `unpackMcisS`, `unpackMcisX_apply`, `unpackMcisP_apply`, `unpackMcisS_apply`,
  `packMcisVars_unpack`, `mcisPenalizedQuboMatrix`, `mcisPenalizedQuboMatrix_def`,
  `mcisPenalizedQuboLinear`, `mcisPenalizedQuboLinear_inl`, `mcisPenalizedQuboLinear_inr_inl`,
  `mcisPenalizedQuboLinear_inr_inr`, `isSymm_mcisPenalizedQuboMatrix`, `mcisQuboMatrix`,
  `mcisQuboMatrix_def`, `mcisQuboLinear`, `mcisQuboLinear_def`, `mcisQuboConst`,
  `mcisQuboConst_def`, `isSymm_mcisQuboMatrix`, `quboObj_mcisPenalized_packMcisVars`,
  `isQUBOMinSol_mcisPenalized_packMcisVars_iff`, `quboObj_packMcisVars_eq_quboMcis`,
  `isQUBOMinSol_packMcisVars_iff_isMcisMin`, `exists_isMcisMin`.

## Source correspondence

- Section III-A:
  `card_inducedVars`, `inducedQuboMatrix`, `inducedQuboLinear`, `inducedQuboConst`,
  `quboObj_packInducedVars_eq_quboInduced`, and `isQUBOMinSol_packInducedVars_iff_induced`.
- Section III-B:
  `card_mcisVars`, `mcisQuboMatrix`, `mcisQuboLinear`, `mcisQuboConst`,
  `quboObj_packMcisVars_eq_quboMcis`, `isQUBOMinSol_packMcisVars_iff_isMcisMin`, and
  `exists_isMcisMin`.
-/

public section

namespace Papers.arxiv_2409_04476

open PaperLib

/-! ### Section 1: Variable-Count Identities -/

section VariableCounts

/-- Total number of binary variables `|V₁| |V₂| + |V₂|` in the Induced Sub-graph QUBO
formulation on `(V₁ × V₂) ⊕ V₂`. -/
theorem card_inducedVars (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    Fintype.card ((V₁ × V₂) ⊕ V₂) = Fintype.card V₁ * Fintype.card V₂ + Fintype.card V₂ := by
  simp [Fintype.card_sum, Fintype.card_prod]

/-- Total number of binary variables `|V₁| |V₂| + |V₁| + |V₂|` in the Maximum Common Induced
Sub-graph (MCIS) QUBO formulation on `(V₁ × V₂) ⊕ V₁ ⊕ V₂`. -/
theorem card_mcisVars (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    Fintype.card ((V₁ × V₂) ⊕ V₁ ⊕ V₂) =
      Fintype.card V₁ * Fintype.card V₂ + Fintype.card V₁ + Fintype.card V₂ := by
  simp [Fintype.card_sum, Fintype.card_prod, add_assoc]

end VariableCounts

/-! ### Section 2: Induced Sub-graph Packing and QUBO Bridge -/

section InducedQuboBridge

variable {V₁ V₂ : Type*}

/-- Packs `(x, s)` into a single vector indexed by `(V₁ × V₂) ⊕ V₂`. -/
def packInducedVars (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) : (V₁ × V₂) ⊕ V₂ → ℝ
  | Sum.inl ui => x ui.1 ui.2
  | Sum.inr i => s i
@[simp, grind =] lemma packInducedVars_inl (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) (u : V₁) (i : V₂) :
    packInducedVars x s (Sum.inl (u, i)) = x u i := by rfl
@[simp, grind =] lemma packInducedVars_inr (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) (i : V₂) :
    packInducedVars x s (Sum.inr i) = s i := by rfl

/-- `packInducedVars x s` is binary iff `x` is a binary matrix and `s` is a binary vector. -/
theorem isBinaryVec_packInducedVars_iff (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) :
    UnitCommitment.IsBinaryVec (packInducedVars x s) ↔
      UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec s := by
  simp only [UnitCommitment.isBinaryVec_iff, UnitCommitment.isBinaryMatrix_iff,
    Matrix.of_apply, Sum.forall, Prod.forall, packInducedVars_inl, packInducedVars_inr]

/-- Unpacks the `x` block from a vector `z : (V₁ × V₂) ⊕ V₂ → ℝ`. -/
def unpackInducedX (z : (V₁ × V₂) ⊕ V₂ → ℝ) : V₁ → V₂ → ℝ := fun u i ↦ z (Sum.inl (u, i))
@[simp] lemma unpackInducedX_apply (z : (V₁ × V₂) ⊕ V₂ → ℝ) (u : V₁) (i : V₂) :
    unpackInducedX z u i = z (Sum.inl (u, i)) := by rfl

/-- Unpacks the `s` block from a vector `z : (V₁ × V₂) ⊕ V₂ → ℝ`. -/
def unpackInducedS (z : (V₁ × V₂) ⊕ V₂ → ℝ) : V₂ → ℝ := fun i ↦ z (Sum.inr i)
@[simp] lemma unpackInducedS_apply (z : (V₁ × V₂) ⊕ V₂ → ℝ) (i : V₂) :
    unpackInducedS z i = z (Sum.inr i) := by rfl

@[simp] lemma packInducedVars_unpack (z : (V₁ × V₂) ⊕ V₂ → ℝ) :
    packInducedVars (unpackInducedX z) (unpackInducedS z) = z := by
  ext v; rcases v with ⟨u, i⟩ | i <;> rfl

/-- Half-weight coupling coefficient `1 / 2` for ordered adjacency mismatches between `(u, v)`
in `G₁` and `(i, j)` in `G₂`, used to form symmetric QUBO matrices for `hbTerm`. -/
noncomputable def hbPairCoeff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u v : V₁) (i j : V₂) : ℝ :=
  @ite ℝ ((G₁.Adj u v ∧ (G₂ᶜ).Adj i j) ∨ ((G₁ᶜ).Adj u v ∧ G₂.Adj i j))
    (Classical.propDecidable _) (1 / 2 : ℝ) 0
lemma hbPairCoeff_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u v : V₁) (i j : V₂) :
    hbPairCoeff G₁ G₂ u v i j =
      @ite ℝ ((G₁.Adj u v ∧ (G₂ᶜ).Adj i j) ∨ ((G₁ᶜ).Adj u v ∧ G₂.Adj i j))
        (Classical.propDecidable _) (1 / 2 : ℝ) 0 := by rfl

/-- Symmetry of `hbPairCoeff` under simultaneously swapping `(u, v)` and `(i, j)`. -/
lemma hbPairCoeff_symm (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u v : V₁) (i j : V₂) :
    hbPairCoeff G₁ G₂ u v i j = hbPairCoeff G₁ G₂ v u j i := by
  rw [hbPairCoeff_def, hbPairCoeff_def]
  have hiff : ((G₁.Adj u v ∧ (G₂ᶜ).Adj i j) ∨ ((G₁ᶜ).Adj u v ∧ G₂.Adj i j)) ↔
      ((G₁.Adj v u ∧ (G₂ᶜ).Adj j i) ∨ ((G₁ᶜ).Adj v u ∧ G₂.Adj j i)) := by
    simp only [G₁.adj_comm, (G₁ᶜ).adj_comm, G₂.adj_comm, (G₂ᶜ).adj_comm]
  split_ifs with h1 h2 h2 <;>
    first | rfl | exact absurd (hiff.mp h1) h2 | exact absurd (hiff.mpr h2) h1

private lemma sum_hbPairCoeff_eq_hbTerm [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) :
    (∑ ui : V₁ × V₂, ∑ vj : V₁ × V₂,
      hbPairCoeff G₁ G₂ ui.1 vj.1 ui.2 vj.2 * x ui.1 ui.2 * x vj.1 vj.2) =
      hbTerm G₁ G₂ x := by
  classical
  have h2 : 2 * (∑ ui : V₁ × V₂, ∑ vj : V₁ × V₂,
      hbPairCoeff G₁ G₂ ui.1 vj.1 ui.2 vj.2 * x ui.1 ui.2 * x vj.1 vj.2) = 2 * hbTerm G₁ G₂ x := by
    rw [hbTerm_mul_two_eq_ordered_sum, hbOrderedTerm_def, Finset.mul_sum]
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbPairCoeff_def]
    by_cases h1 : G₁.Adj u v ∧ (G₂ᶜ).Adj i j
    · have h2' : ¬((G₁ᶜ).Adj u v ∧ G₂.Adj i j) := fun hc ↦ hc.1.2 h1.1
      split_ifs with h12 <;> [ring; exact absurd (Or.inl h1) h12]
    · by_cases h2' : (G₁ᶜ).Adj u v ∧ G₂.Adj i j
      · split_ifs with h12 <;> [ring; exact absurd (Or.inr h2') h12]
      · split_ifs with h12
        · rcases h12 with h | h <;> contradiction
        · ring
  linarith

private lemma ite_eq_comm {α : Type*} (a b : α) (c d : ℝ) :
    @ite ℝ (a = b) (Classical.propDecidable _) c d =
      @ite ℝ (b = a) (Classical.propDecidable _) c d := by
  split_ifs with h1 h2 h3 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h3.symm h1

private lemma sum_sub_sum_sq_expand {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : ι → κ → ℝ) :
    (∑ u : ι, (a u - ∑ i : κ, b u i) ^ 2) =
      (∑ u : ι, a u * a u) + (∑ u : ι, ∑ i : κ, (-2 : ℝ) * a u * b u i) +
        (∑ u : ι, ∑ i : κ, ∑ j : κ, b u i * b u j) := by
  have hterm (u : ι) : (a u - ∑ i : κ, b u i) ^ 2 =
      a u * a u + (∑ i : κ, (-2 : ℝ) * a u * b u i) + ∑ i : κ, ∑ j : κ, b u i * b u j := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sub_sq]; ring
  simp_rw [hterm, Finset.sum_add_distrib]

private lemma sum_ite_diag_mul {ι : Type*} [Fintype ι] (v : ι → ℝ) (α : ℝ) :
    (∑ i : ι, ∑ j : ι, (@ite ℝ (i = j) (Classical.propDecidable _) α 0) * v i * v j) =
      α * ∑ i : ι, v i * v i := by
  classical
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]

private lemma sum_mcis_block_mul [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β : ℝ) (x : V₁ → V₂ → ℝ) :
    (∑ ui : V₁ × V₂, ∑ vj : V₁ × V₂,
      (α * ((@ite ℝ (ui.1 = vj.1) (Classical.propDecidable _) 1 0) +
        (@ite ℝ (ui.2 = vj.2) (Classical.propDecidable _) 1 0)) +
        β * hbPairCoeff G₁ G₂ ui.1 vj.1 ui.2 vj.2) * x ui.1 ui.2 * x vj.1 vj.2) =
    α * (∑ u : V₁, ∑ i : V₂, ∑ j : V₂, x u i * x u j) +
      α * (∑ i : V₂, ∑ u : V₁, ∑ v : V₁, x u i * x v i) + β * hbTerm G₁ G₂ x := by
  classical
  have h1 : ∀ (c : ℝ) (f : (V₁ × V₂) → (V₁ × V₂) → ℝ),
      (∑ a, ∑ b, c * f a b * x a.1 a.2 * x b.1 b.2) =
        c * ∑ a, ∑ b, f a b * x a.1 a.2 * x b.1 b.2 := fun c f ↦ by
    simp_rw [Finset.mul_sum, mul_assoc]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib, h1, sum_hbPairCoeff_eq_hbTerm]
  congr 1; congr 1 <;> congr 1
  · simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  · simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ by simp

private lemma sum_ite_fst_cross [Fintype V₁] [Fintype V₂]
    (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (α : ℝ) :
    (∑ ui : V₁ × V₂, ∑ v : V₁,
      (@ite ℝ (ui.1 = v) (Classical.propDecidable _) (-α) 0) * x ui.1 ui.2 * p v) =
      (α * ∑ u : V₁, ∑ i : V₂, (-1 : ℝ) * p u * x u i) ∧
    (∑ v : V₁, ∑ ui : V₁ × V₂,
      (@ite ℝ (ui.1 = v) (Classical.propDecidable _) (-α) 0) * p v * x ui.1 ui.2) =
      α * ∑ u : V₁, ∑ i : V₂, (-1 : ℝ) * p u * x u i := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [ite_eq_comm]; ring

private lemma sum_ite_snd_cross [Fintype V₁] [Fintype V₂]
    (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) (α : ℝ) :
    (∑ ui : V₁ × V₂, ∑ j : V₂,
      (@ite ℝ (ui.2 = j) (Classical.propDecidable _) (-α) 0) * x ui.1 ui.2 * s j) =
      (α * ∑ i : V₂, ∑ u : V₁, (-1 : ℝ) * s i * x u i) ∧
    (∑ j : V₂, ∑ ui : V₁ × V₂,
      (@ite ℝ (ui.2 = j) (Classical.propDecidable _) (-α) 0) * s j * x ui.1 ui.2) =
      α * ∑ i : V₂, ∑ u : V₁, (-1 : ℝ) * s i * x u i := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by simp; ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by simp; ring

private lemma sum_two_mul_cross {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : ι → κ → ℝ) :
    (∑ u : ι, ∑ i : κ, (-2 : ℝ) * a u * b u i) =
      (∑ u : ι, ∑ i : κ, (-1 : ℝ) * a u * b u i) +
        ∑ u : ι, ∑ i : κ, (-1 : ℝ) * a u * b u i := by
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Symmetric QUBO quadratic matrix for `quboInduced G₁ G₂` on `(V₁ × V₂) ⊕ V₂`. -/
noncomputable def inducedQuboMatrix (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    Matrix ((V₁ × V₂) ⊕ V₂) ((V₁ × V₂) ⊕ V₂) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl (u, i), Sum.inl (v, j) =>
        @ite ℝ (u = v) (Classical.propDecidable _) 1 0 +
          @ite ℝ (i = j) (Classical.propDecidable _) 1 0 + hbPairCoeff G₁ G₂ u v i j
    | Sum.inl (_, i), Sum.inr j => @ite ℝ (i = j) (Classical.propDecidable _) (-1) 0
    | Sum.inr j, Sum.inl (_, i) => @ite ℝ (i = j) (Classical.propDecidable _) (-1) 0
    | Sum.inr i, Sum.inr j => @ite ℝ (i = j) (Classical.propDecidable _) 1 0
lemma inducedQuboMatrix_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    inducedQuboMatrix G₁ G₂ = Matrix.of fun a b ↦ match a, b with
      | Sum.inl (u, i), Sum.inl (v, j) =>
          @ite ℝ (u = v) (Classical.propDecidable _) 1 0 +
            @ite ℝ (i = j) (Classical.propDecidable _) 1 0 + hbPairCoeff G₁ G₂ u v i j
      | Sum.inl (_, i), Sum.inr j => @ite ℝ (i = j) (Classical.propDecidable _) (-1) 0
      | Sum.inr j, Sum.inl (_, i) => @ite ℝ (i = j) (Classical.propDecidable _) (-1) 0
      | Sum.inr i, Sum.inr j => @ite ℝ (i = j) (Classical.propDecidable _) 1 0 := by rfl

/-- Linear term for `quboInduced G₁ G₂` on `(V₁ × V₂) ⊕ V₂`. -/
def inducedQuboLinear : ((V₁ × V₂) ⊕ V₂) → ℝ
  | Sum.inl _ => -2
  | Sum.inr _ => 0
@[simp, grind =] lemma inducedQuboLinear_inl (ui : V₁ × V₂) :
    (inducedQuboLinear (Sum.inl ui) : ℝ) = -2 := by rfl
@[simp, grind =] lemma inducedQuboLinear_inr (i : V₂) :
    (inducedQuboLinear (V₁ := V₁) (Sum.inr i) : ℝ) = 0 := by rfl

/-- Constant offset `|V₁|` for `quboInduced G₁ G₂`. -/
def inducedQuboConst (V₁ : Type*) [Fintype V₁] : ℝ := (Fintype.card V₁ : ℝ)
lemma inducedQuboConst_def (V₁ : Type*) [Fintype V₁] :
    inducedQuboConst V₁ = (Fintype.card V₁ : ℝ) := by rfl

/-- `inducedQuboMatrix G₁ G₂` is symmetric. -/
theorem isSymm_inducedQuboMatrix (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (inducedQuboMatrix G₁ G₂).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, inducedQuboMatrix_def, Matrix.of_apply, Matrix.of_apply]
  rcases a with ⟨u, i⟩ | i <;> rcases b with ⟨v, j⟩ | j <;> dsimp only
  · rw [ite_eq_comm v u, ite_eq_comm j i, hbPairCoeff_symm]
  · exact ite_eq_comm j i _ _

/-- Exact equality between `Optimization.Qubo.quboObj` and `quboInduced` on `(V₁ × V₂) ⊕ V₂`. -/
theorem quboObj_packInducedVars_eq_quboInduced [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) :
    Optimization.Qubo.quboObj (inducedQuboMatrix G₁ G₂) inducedQuboLinear (inducedQuboConst V₁)
        (packInducedVars x s) =
      quboInduced G₁ G₂ x s := by
  classical
  rw [Optimization.Qubo.quboObj_eq_sum]
  simp only [Fintype.sum_sum_type, inducedQuboMatrix_def, Matrix.of_apply, inducedQuboLinear_inr,
    inducedQuboConst_def, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
  simp_rw [show ∀ ui : V₁ × V₂, packInducedVars x s (Sum.inl ui) = x ui.1 ui.2 from
    fun ⟨_, _⟩ ↦ rfl, packInducedVars_inr]
  have h11 := sum_mcis_block_mul G₁ G₂ 1 1 x
  have h12 := (sum_ite_snd_cross x s 1).1
  have h21 := (sum_ite_snd_cross x s 1).2
  have h22 := sum_ite_diag_mul s 1
  simp only [one_mul] at h11 h12 h21 h22
  have hlin : (∑ ui : V₁ × V₂, inducedQuboLinear (Sum.inl ui) * x ui.1 ui.2) =
      ∑ u : V₁, ∑ i : V₂, (-2 : ℝ) * (1 : ℝ) * x u i := by
    rw [Fintype.sum_prod_type]; simp [inducedQuboLinear_inl]
  have hc : (∑ _u : V₁, (1 : ℝ) * 1) = (Fintype.card V₁ : ℝ) := by simp
  rw [h11, h12, h21, h22, hlin, quboInduced_def, haInduced_def,
    sum_sub_sum_sq_expand (fun _ ↦ (1 : ℝ)) x, sum_sub_sum_sq_expand s (fun i u ↦ x u i),
    hc, sum_two_mul_cross s (fun i u ↦ x u i)]
  ring

/-- `Optimization.Qubo.IsQUBOMinSol` for `(inducedQuboMatrix G₁ G₂, inducedQuboLinear,
inducedQuboConst V₁)` at `packInducedVars x s` is equivalent to global binary minimization of
`quboInduced G₁ G₂`. -/
theorem isQUBOMinSol_packInducedVars_iff_induced [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x : V₁ → V₂ → ℝ) (s : V₂ → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (inducedQuboMatrix G₁ G₂) inducedQuboLinear
        (inducedQuboConst V₁) (packInducedVars x s) ↔
      UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec s ∧
        ∀ x' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') → UnitCommitment.IsBinaryVec s' →
          quboInduced G₁ G₂ x s ≤ quboInduced G₁ G₂ x' s' := by
  rw [Optimization.Qubo.isQUBOMinSol_iff, isBinaryVec_packInducedVars_iff]
  refine ⟨fun ⟨⟨hx, hs⟩, hmin⟩ ↦ ⟨hx, hs, fun x' s' hx' hs' ↦ ?_⟩,
    fun ⟨hx, hs, hmin⟩ ↦ ⟨⟨hx, hs⟩, fun z hz ↦ ?_⟩⟩
  · have h := hmin (packInducedVars x' s') ((isBinaryVec_packInducedVars_iff x' s').mpr ⟨hx', hs'⟩)
    rwa [quboObj_packInducedVars_eq_quboInduced, quboObj_packInducedVars_eq_quboInduced] at h
  · rw [← packInducedVars_unpack z] at hz ⊢
    obtain ⟨hx', hs'⟩ := (isBinaryVec_packInducedVars_iff _ _).mp hz
    rw [quboObj_packInducedVars_eq_quboInduced, quboObj_packInducedVars_eq_quboInduced]
    exact hmin _ _ hx' hs'

end InducedQuboBridge

/-! ### Section 3: MCIS Packing and Penalized QUBO Bridge -/

section McisQuboBridge

variable {V₁ V₂ : Type*}

/-- Packs `(x, p, s)` into a single vector indexed by `(V₁ × V₂) ⊕ V₁ ⊕ V₂`. -/
def packMcisVars (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) : (V₁ × V₂) ⊕ V₁ ⊕ V₂ → ℝ
  | Sum.inl ui => x ui.1 ui.2
  | Sum.inr (Sum.inl u) => p u
  | Sum.inr (Sum.inr i) => s i
@[simp, grind =] lemma packMcisVars_inl (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ)
    (u : V₁) (i : V₂) : packMcisVars x p s (Sum.inl (u, i)) = x u i := by rfl
@[simp, grind =] lemma packMcisVars_inr_inl (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ)
    (u : V₁) : packMcisVars x p s (Sum.inr (Sum.inl u)) = p u := by rfl
@[simp, grind =] lemma packMcisVars_inr_inr (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ)
    (i : V₂) : packMcisVars x p s (Sum.inr (Sum.inr i)) = s i := by rfl

/-- `packMcisVars x p s` is binary iff `x`, `p`, `s` are binary. -/
theorem isBinaryVec_packMcisVars_iff (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) :
    UnitCommitment.IsBinaryVec (packMcisVars x p s) ↔
      UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec p ∧
        UnitCommitment.IsBinaryVec s := by
  simp only [UnitCommitment.isBinaryVec_iff, UnitCommitment.isBinaryMatrix_iff,
    Matrix.of_apply, Sum.forall, Prod.forall, packMcisVars_inl, packMcisVars_inr_inl,
    packMcisVars_inr_inr]

/-- Unpacks the `x` block from a vector `z : (V₁ × V₂) ⊕ V₁ ⊕ V₂ → ℝ`. -/
def unpackMcisX (z : (V₁ × V₂) ⊕ V₁ ⊕ V₂ → ℝ) : V₁ → V₂ → ℝ := fun u i ↦ z (Sum.inl (u, i))
/-- Unpacks the `p` block from a vector `z : (V₁ × V₂) ⊕ V₁ ⊕ V₂ → ℝ`. -/
def unpackMcisP (z : (V₁ × V₂) ⊕ V₁ ⊕ V₂ → ℝ) : V₁ → ℝ := fun u ↦ z (Sum.inr (Sum.inl u))
/-- Unpacks the `s` block from a vector `z : (V₁ × V₂) ⊕ V₁ ⊕ V₂ → ℝ`. -/
def unpackMcisS (z : (V₁ × V₂) ⊕ V₁ ⊕ V₂ → ℝ) : V₂ → ℝ := fun i ↦ z (Sum.inr (Sum.inr i))

@[simp] lemma unpackMcisX_apply (z : (V₁ × V₂) ⊕ V₁ ⊕ V₂ → ℝ) (u : V₁) (i : V₂) :
    unpackMcisX z u i = z (Sum.inl (u, i)) := by rfl
@[simp] lemma unpackMcisP_apply (z : (V₁ × V₂) ⊕ V₁ ⊕ V₂ → ℝ) (u : V₁) :
    unpackMcisP z u = z (Sum.inr (Sum.inl u)) := by rfl
@[simp] lemma unpackMcisS_apply (z : (V₁ × V₂) ⊕ V₁ ⊕ V₂ → ℝ) (i : V₂) :
    unpackMcisS z i = z (Sum.inr (Sum.inr i)) := by rfl
@[simp] lemma packMcisVars_unpack (z : (V₁ × V₂) ⊕ V₁ ⊕ V₂ → ℝ) :
    packMcisVars (unpackMcisX z) (unpackMcisP z) (unpackMcisS z) = z := by
  ext v; rcases v with ⟨u, i⟩ | u | i <;> rfl

/-- Symmetric QUBO quadratic matrix for `quboMcis` augmented with an arbitrary penalty matrix
`Ap : Matrix V₁ V₁ ℝ` acting on the `p` block. -/
noncomputable def mcisPenalizedQuboMatrix (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (α β : ℝ) (Ap : Matrix V₁ V₁ ℝ) :
    Matrix ((V₁ × V₂) ⊕ V₁ ⊕ V₂) ((V₁ × V₂) ⊕ V₁ ⊕ V₂) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl (u, i), Sum.inl (v, j) =>
        α * ((@ite ℝ (u = v) (Classical.propDecidable _) 1 0) +
          (@ite ℝ (i = j) (Classical.propDecidable _) 1 0)) + β * hbPairCoeff G₁ G₂ u v i j
    | Sum.inl (u, _), Sum.inr (Sum.inl v) => @ite ℝ (u = v) (Classical.propDecidable _) (-α) 0
    | Sum.inr (Sum.inl v), Sum.inl (u, _) => @ite ℝ (u = v) (Classical.propDecidable _) (-α) 0
    | Sum.inl (_, i), Sum.inr (Sum.inr j) => @ite ℝ (i = j) (Classical.propDecidable _) (-α) 0
    | Sum.inr (Sum.inr j), Sum.inl (_, i) => @ite ℝ (i = j) (Classical.propDecidable _) (-α) 0
    | Sum.inr (Sum.inl u), Sum.inr (Sum.inl v) =>
        (@ite ℝ (u = v) (Classical.propDecidable _) α 0) + Ap u v
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => @ite ℝ (i = j) (Classical.propDecidable _) α 0
    | _, _ => 0
lemma mcisPenalizedQuboMatrix_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (α β : ℝ) (Ap : Matrix V₁ V₁ ℝ) :
    mcisPenalizedQuboMatrix G₁ G₂ α β Ap = Matrix.of fun a b ↦ match a, b with
      | Sum.inl (u, i), Sum.inl (v, j) =>
          α * ((@ite ℝ (u = v) (Classical.propDecidable _) 1 0) +
            (@ite ℝ (i = j) (Classical.propDecidable _) 1 0)) + β * hbPairCoeff G₁ G₂ u v i j
      | Sum.inl (u, _), Sum.inr (Sum.inl v) => @ite ℝ (u = v) (Classical.propDecidable _) (-α) 0
      | Sum.inr (Sum.inl v), Sum.inl (u, _) => @ite ℝ (u = v) (Classical.propDecidable _) (-α) 0
      | Sum.inl (_, i), Sum.inr (Sum.inr j) => @ite ℝ (i = j) (Classical.propDecidable _) (-α) 0
      | Sum.inr (Sum.inr j), Sum.inl (_, i) => @ite ℝ (i = j) (Classical.propDecidable _) (-α) 0
      | Sum.inr (Sum.inl u), Sum.inr (Sum.inl v) =>
          (@ite ℝ (u = v) (Classical.propDecidable _) α 0) + Ap u v
      | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => @ite ℝ (i = j) (Classical.propDecidable _) α 0
      | _, _ => 0 := by rfl

/-- Linear term for `quboMcis` augmented with a linear vector `bp : V₁ → ℝ` on the `p` block. -/
def mcisPenalizedQuboLinear (γ : ℝ) (bp : V₁ → ℝ) : ((V₁ × V₂) ⊕ V₁ ⊕ V₂) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl u) => -γ + bp u
  | Sum.inr (Sum.inr _) => 0
@[simp] lemma mcisPenalizedQuboLinear_inl (γ : ℝ) (bp : V₁ → ℝ) (ui : V₁ × V₂) :
    mcisPenalizedQuboLinear γ bp (Sum.inl ui) = 0 := by rfl
@[simp] lemma mcisPenalizedQuboLinear_inr_inl (γ : ℝ) (bp : V₁ → ℝ) (u : V₁) :
    (mcisPenalizedQuboLinear (V₂ := V₂) γ bp (Sum.inr (Sum.inl u))) = -γ + bp u := by rfl
@[simp] lemma mcisPenalizedQuboLinear_inr_inr (γ : ℝ) (bp : V₁ → ℝ) (i : V₂) :
    mcisPenalizedQuboLinear γ bp (Sum.inr (Sum.inr i)) = 0 := by rfl

/-- `mcisPenalizedQuboMatrix` is symmetric whenever `Ap` is symmetric. -/
theorem isSymm_mcisPenalizedQuboMatrix (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (α β : ℝ) {Ap : Matrix V₁ V₁ ℝ} (hAp : Ap.IsSymm) :
    (mcisPenalizedQuboMatrix G₁ G₂ α β Ap).IsSymm := by
  have hAp_eq : ∀ u v : V₁, Ap v u = Ap u v := fun u v ↦
    (show Ap u v = Ap v u by simpa [Matrix.transpose_apply] using congrFun (congrFun hAp v) u).symm
  ext a b
  rw [Matrix.transpose_apply, mcisPenalizedQuboMatrix_def, Matrix.of_apply, Matrix.of_apply]
  rcases a with ⟨u, i⟩ | u | i <;> rcases b with ⟨v, j⟩ | v | j <;> dsimp only
  · rw [ite_eq_comm v u, ite_eq_comm j i, hbPairCoeff_symm]
  · rw [ite_eq_comm v u, hAp_eq u v]
  · exact ite_eq_comm j i _ _

/-- Symmetric QUBO quadratic matrix for `quboMcis G₁ G₂ α β γ`. -/
noncomputable def mcisQuboMatrix (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β : ℝ) :
    Matrix ((V₁ × V₂) ⊕ V₁ ⊕ V₂) ((V₁ × V₂) ⊕ V₁ ⊕ V₂) ℝ :=
  mcisPenalizedQuboMatrix G₁ G₂ α β 0
lemma mcisQuboMatrix_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β : ℝ) :
    mcisQuboMatrix G₁ G₂ α β = mcisPenalizedQuboMatrix G₁ G₂ α β 0 := by rfl

/-- Linear term for `quboMcis G₁ G₂ α β γ`. -/
def mcisQuboLinear (γ : ℝ) : ((V₁ × V₂) ⊕ V₁ ⊕ V₂) → ℝ := mcisPenalizedQuboLinear γ 0
lemma mcisQuboLinear_def (γ : ℝ) :
    (mcisQuboLinear γ : ((V₁ × V₂) ⊕ V₁ ⊕ V₂) → ℝ) = mcisPenalizedQuboLinear γ 0 := by rfl

/-- Constant offset `0` for `quboMcis G₁ G₂ α β γ`. -/
def mcisQuboConst : ℝ := 0
lemma mcisQuboConst_def : mcisQuboConst = 0 := by rfl

/-- `mcisQuboMatrix G₁ G₂ α β` is symmetric. -/
theorem isSymm_mcisQuboMatrix (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β : ℝ) :
    (mcisQuboMatrix G₁ G₂ α β).IsSymm := by
  rw [mcisQuboMatrix_def]; exact isSymm_mcisPenalizedQuboMatrix G₁ G₂ α β (by ext _ _; rfl)

/-- Exact identity expressing `quboMcis G₁ G₂ α β γ x p s + quboObj Ap bp cp p` as
`Optimization.Qubo.quboObj` on `(V₁ × V₂) ⊕ V₁ ⊕ V₂`. -/
theorem quboObj_mcisPenalized_packMcisVars [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β γ : ℝ)
    (Ap : Matrix V₁ V₁ ℝ) (bp : V₁ → ℝ) (cp : ℝ)
    (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) :
    Optimization.Qubo.quboObj (mcisPenalizedQuboMatrix G₁ G₂ α β Ap)
        (mcisPenalizedQuboLinear γ bp) cp (packMcisVars x p s) =
      quboMcis G₁ G₂ α β γ x p s + Optimization.Qubo.quboObj Ap bp cp p := by
  classical
  rw [Optimization.Qubo.quboObj_eq_sum, Optimization.Qubo.quboObj_eq_sum]
  simp only [Fintype.sum_sum_type, mcisPenalizedQuboMatrix_def, Matrix.of_apply,
    mcisPenalizedQuboLinear_inl, mcisPenalizedQuboLinear_inr_inl,
    mcisPenalizedQuboLinear_inr_inr, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
    Finset.sum_add_distrib]
  simp_rw [show ∀ ui : V₁ × V₂, packMcisVars x p s (Sum.inl ui) = x ui.1 ui.2 from
    fun ⟨_, _⟩ ↦ rfl, packMcisVars_inr_inl, packMcisVars_inr_inr]
  have hpp : (∑ u, ∑ v, ((@ite ℝ (u = v) (Classical.propDecidable _) α 0) + Ap u v) *
        p u * p v) = α * (∑ u : V₁, p u * p u) + ∑ u : V₁, ∑ v : V₁, Ap u v * p u * p v := by
    simp_rw [add_mul, Finset.sum_add_distrib, sum_ite_diag_mul]
  have hlinp : (∑ u : V₁, (-γ + bp u) * p u) = γ * hoTerm p + ∑ u : V₁, bp u * p u := by
    rw [hoTerm_def, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [sum_mcis_block_mul, (sum_ite_fst_cross x p α).1, (sum_ite_fst_cross x p α).2,
    (sum_ite_snd_cross x s α).1, (sum_ite_snd_cross x s α).2, hpp, sum_ite_diag_mul s α,
    hlinp, quboMcis_def, haMcis_def, sum_sub_sum_sq_expand p x,
    sum_sub_sum_sq_expand s (fun i u ↦ x u i), sum_two_mul_cross p x,
    sum_two_mul_cross s (fun i u ↦ x u i)]
  ring

/-- Equivalence between `Optimization.Qubo.IsQUBOMinSol` for the penalized MCIS QUBO matrix and
global binary minimization of `quboMcis + quboObj Ap bp cp`. -/
theorem isQUBOMinSol_mcisPenalized_packMcisVars_iff [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β γ : ℝ)
    (Ap : Matrix V₁ V₁ ℝ) (bp : V₁ → ℝ) (cp : ℝ)
    (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (mcisPenalizedQuboMatrix G₁ G₂ α β Ap)
        (mcisPenalizedQuboLinear γ bp) cp (packMcisVars x p s) ↔
      UnitCommitment.IsBinaryMatrix (Matrix.of x) ∧ UnitCommitment.IsBinaryVec p ∧
        UnitCommitment.IsBinaryVec s ∧
        ∀ x' p' s', UnitCommitment.IsBinaryMatrix (Matrix.of x') →
          UnitCommitment.IsBinaryVec p' → UnitCommitment.IsBinaryVec s' →
          quboMcis G₁ G₂ α β γ x p s + Optimization.Qubo.quboObj Ap bp cp p ≤
            quboMcis G₁ G₂ α β γ x' p' s' + Optimization.Qubo.quboObj Ap bp cp p' := by
  rw [Optimization.Qubo.isQUBOMinSol_iff, isBinaryVec_packMcisVars_iff]
  refine ⟨fun ⟨⟨hx, hp, hs⟩, hmin⟩ ↦ ⟨hx, hp, hs, fun x' p' s' hx' hp' hs' ↦ ?_⟩,
    fun ⟨hx, hp, hs, hmin⟩ ↦ ⟨⟨hx, hp, hs⟩, fun z hz ↦ ?_⟩⟩
  · have h := hmin (packMcisVars x' p' s')
      ((isBinaryVec_packMcisVars_iff x' p' s').mpr ⟨hx', hp', hs'⟩)
    rwa [quboObj_mcisPenalized_packMcisVars, quboObj_mcisPenalized_packMcisVars] at h
  · rw [← packMcisVars_unpack z] at hz ⊢
    obtain ⟨hx', hp', hs'⟩ := (isBinaryVec_packMcisVars_iff _ _ _).mp hz
    rw [quboObj_mcisPenalized_packMcisVars, quboObj_mcisPenalized_packMcisVars]
    exact hmin _ _ _ hx' hp' hs'

/-- Exact equality between `Optimization.Qubo.quboObj` and `quboMcis` on `(V₁ × V₂) ⊕ V₁ ⊕ V₂`. -/
theorem quboObj_packMcisVars_eq_quboMcis [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β γ : ℝ)
    (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) :
    Optimization.Qubo.quboObj (mcisQuboMatrix G₁ G₂ α β) (mcisQuboLinear γ) mcisQuboConst
        (packMcisVars x p s) =
      quboMcis G₁ G₂ α β γ x p s := by
  have h0 : Optimization.Qubo.quboObj (0 : Matrix V₁ V₁ ℝ) 0 0 p = 0 := by simp
  rw [mcisQuboMatrix_def, mcisQuboLinear_def, mcisQuboConst_def,
    quboObj_mcisPenalized_packMcisVars, h0, add_zero]

/-- `Optimization.Qubo.IsQUBOMinSol` for `(mcisQuboMatrix, mcisQuboLinear, mcisQuboConst)` at
`packMcisVars x p s` is equivalent to `IsMcisMin G₁ G₂ α β γ x p s`. -/
theorem isQUBOMinSol_packMcisVars_iff_isMcisMin [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β γ : ℝ)
    (x : V₁ → V₂ → ℝ) (p : V₁ → ℝ) (s : V₂ → ℝ) :
    Optimization.Qubo.IsQUBOMinSol (mcisQuboMatrix G₁ G₂ α β) (mcisQuboLinear γ) mcisQuboConst
        (packMcisVars x p s) ↔
      IsMcisMin G₁ G₂ α β γ x p s := by
  have h0 : ∀ q : V₁ → ℝ, Optimization.Qubo.quboObj (0 : Matrix V₁ V₁ ℝ) 0 0 q = 0 :=
    fun q ↦ by simp
  rw [mcisQuboMatrix_def, mcisQuboLinear_def, mcisQuboConst_def,
    isQUBOMinSol_mcisPenalized_packMcisVars_iff, isMcisMin_iff]
  simp_rw [h0, add_zero]

/-- Existence of a global binary minimizer `IsMcisMin G₁ G₂ α β γ` on finite graphs. -/
theorem exists_isMcisMin [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (α β γ : ℝ) :
    ∃ x p s, IsMcisMin G₁ G₂ α β γ x p s := by
  obtain ⟨z, hz⟩ := Optimization.Qubo.exists_isQUBOMinSol
    (mcisQuboMatrix G₁ G₂ α β) (mcisQuboLinear γ) mcisQuboConst
  refine ⟨unpackMcisX z, unpackMcisP z, unpackMcisS z,
    (isQUBOMinSol_packMcisVars_iff_isMcisMin G₁ G₂ α β γ _ _ _).mp ?_⟩
  simpa using hz

end McisQuboBridge

end Papers.arxiv_2409_04476
