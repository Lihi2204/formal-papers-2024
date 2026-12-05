module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, S. Nirmala Jenifer,
   Paulsamy Muruganandam, Dibakar Ghosh, Timoteo Carletti, "Synchronization in adaptive
   higher-order networks", arXiv:2408.12235 (v1), https://arxiv.org/abs/2408.12235v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Definitions for Adaptive Higher-Order Networks

Core network-theoretic, Laplacian, and row-stacking incidence operators for dynamical systems
with pairwise and three-body (triadic) interactions (`arXiv:2408.12235v1`, Sections 2–3 and
Appendices A–B).

## Main declarations

- `IsBinaryPairwiseAdj`, `IsSymmetricBinaryTriad`: binary loopless pairwise adjacency matrices
  $a^{(1)}_{ij}$ and symmetric binary loopless triadic adjacency tensors $a^{(2)}_{ijp}$.
- `HasRegularPairwiseDegree`, `HasRegularTriadicDegree`: constant degree conditions
  $\sum_j a^{(1)}_{ij} = r^{(1)}$ and $\sum_{j, p} a^{(2)}_{ijp} = 2 r^{(2)}$.
- `IsNoninvasivePairwise`, `IsNoninvasiveTriadic`: synchronization non-invasive coupling
  conditions $g^{(1)}(s, s) = 0$ and $g^{(2)}(s, s, s) = 0$.
- `pairwiseLaplacian`, `triadicLaplacian`: pairwise and higher-order Laplacian matrices
  $L^{(1)}$ and $L^{(2)}$ (Eqs. (8)–(9)), with row-sum, symmetry, and all-to-all identities.
- `pairwiseIncidenceB`, `pairwiseTargetD`, `pairwiseDiffC`: row-stacking incidence matrices
  $B^{(1)}$, $D^{(1)}$, $C^{(1)} = B^{(1)\top} - D^{(1)}$ (Eqs. (B9)–(B11)), satisfying
  $B^{(1)} B^{(1)\top} = r^{(1)} I$ and $B^{(1)} C^{(1)} = L^{(1)}$.
- `triadicIncidenceB`, `triadicTargetD1`, `triadicTargetD2`, `triadicDiffC`: triadic
  row-stacking incidence matrices $B^{(2)}$, $D^{(2)}_1$, $D^{(2)}_2$,
  $C^{(2)} = 2 B^{(2)\top} - D^{(2)}_1 - D^{(2)}_2$ (Eqs. (B30)–(B34)), satisfying
  $B^{(2)} B^{(2)\top} = 2 r^{(2)} I$ and $B^{(2)} C^{(2)} = 2 L^{(2)}$.
- `allToAllAdj`, `allToAllTriad`, `allToAllTriadDegenerate`: complete pairwise and triadic
  interaction structures.

## Source correspondence

- Pairwise and triadic adjacency and constant degrees (`CarlettiEtAl.tex`, lines 71–91).
- Pairwise and higher-order Laplacians $L^{(1)}, L^{(2)}$ (`CarlettiEtAl.tex`, Eqs. (8)–(9),
  (B4)–(B5)).
- Row-stacking matrices $B^{(1)}, D^{(1)}, C^{(1)}$ and $B^{(2)}, D^{(2)}_1, D^{(2)}_2, C^{(2)}$
  (`CarlettiEtAl.tex`, Eqs. (B9)–(B11), (B30)–(B34)).
- All-to-all topology (`CarlettiEtAl.tex`, Section 2.1.1, lines 179–193).

## Formalization Notes

- For binary symmetric loopless triadic tensors $a^{(2)}_{ijp}$, the exact identity is
  $B^{(2)} C^{(2)} = 2 L^{(2)}$ rather than $B^{(2)} C^{(2)} = L^{(2)}$ as stated in
  `CarlettiEtAl.tex`, line 1043 (see `triadicIncidenceB_mul_diffC` and
  `README.md#formalization-notes`).
- For simple all-to-all triads ($a^{(2)}_{ijp} = 1$ iff $i, j, p$ are pairwise distinct),
  $L^{(2)} = (N - 2) L^{(1)}$, whereas allowing $j = p \neq i$ yields $L^{(2)} = (N - 1) L^{(1)}$
  as written in `CarlettiEtAl.tex`, line 180 (both identities are proved below).
-/

@[expose] public section

namespace Papers.arxiv_2408_12235

open scoped Matrix BigOperators

section AdjacencyAndDegrees

/-- A binary loopless pairwise adjacency matrix: entries lie in `{0, 1}` and diagonal entries
vanish (`a₁ i i = 0`). -/
def IsBinaryPairwiseAdj {V : Type*} (a₁ : Matrix V V ℝ) : Prop :=
  (∀ i, a₁ i i = 0) ∧ ∀ i j, a₁ i j = 0 ∨ a₁ i j = 1

theorem isBinaryPairwiseAdj_def {V : Type*} (a₁ : Matrix V V ℝ) :
    IsBinaryPairwiseAdj a₁ =
      ((∀ i, a₁ i i = 0) ∧ ∀ i j, a₁ i j = 0 ∨ a₁ i j = 1) := rfl

lemma IsBinaryPairwiseAdj.diag_zero {V : Type*} {a₁ : Matrix V V ℝ}
    (ha : IsBinaryPairwiseAdj a₁) (i : V) :
    a₁ i i = 0 := ha.1 i

lemma IsBinaryPairwiseAdj.sq_eq {V : Type*} {a₁ : Matrix V V ℝ}
    (ha : IsBinaryPairwiseAdj a₁) (i j : V) :
    a₁ i j * a₁ i j = a₁ i j := by
  rcases ha.2 i j with h | h <;> simp [h]

/-- A binary loopless symmetric three-body (triadic) adjacency tensor: entries lie in `{0, 1}`,
vanish whenever any two indices coincide, and are symmetric under permutations of `(i, j, p)`. -/
def IsSymmetricBinaryTriad {V : Type*} (a₂ : V → V → V → ℝ) : Prop :=
  (∀ i j p, (i = j ∨ i = p ∨ j = p) → a₂ i j p = 0) ∧
  (∀ i j p, a₂ i j p = 0 ∨ a₂ i j p = 1) ∧
  (∀ i j p, a₂ i j p = a₂ i p j) ∧
  (∀ i j p, a₂ i j p = a₂ j i p)

theorem isSymmetricBinaryTriad_def {V : Type*} (a₂ : V → V → V → ℝ) :
    IsSymmetricBinaryTriad a₂ =
      ((∀ i j p, (i = j ∨ i = p ∨ j = p) → a₂ i j p = 0) ∧
       (∀ i j p, a₂ i j p = 0 ∨ a₂ i j p = 1) ∧
       (∀ i j p, a₂ i j p = a₂ i p j) ∧
       (∀ i j p, a₂ i j p = a₂ j i p)) := rfl

lemma IsSymmetricBinaryTriad.sq_eq {V : Type*} {a₂ : V → V → V → ℝ}
    (ha : IsSymmetricBinaryTriad a₂) (i j p : V) :
    a₂ i j p * a₂ i j p = a₂ i j p := by
  rcases ha.2.1 i j p with h | h <;> simp [h]

lemma IsSymmetricBinaryTriad.zero_of_eq_left {V : Type*} {a₂ : V → V → V → ℝ}
    (ha : IsSymmetricBinaryTriad a₂) (i p : V) : a₂ i i p = 0 :=
  ha.1 i i p (Or.inl rfl)

lemma IsSymmetricBinaryTriad.zero_of_eq_mid {V : Type*} {a₂ : V → V → V → ℝ}
    (ha : IsSymmetricBinaryTriad a₂) (i j : V) : a₂ i j i = 0 :=
  ha.1 i j i (Or.inr (Or.inl rfl))

lemma IsSymmetricBinaryTriad.swap_right {V : Type*} {a₂ : V → V → V → ℝ}
    (ha : IsSymmetricBinaryTriad a₂) (i j p : V) : a₂ i j p = a₂ i p j :=
  ha.2.2.1 i j p

lemma IsSymmetricBinaryTriad.swap_left {V : Type*} {a₂ : V → V → V → ℝ}
    (ha : IsSymmetricBinaryTriad a₂) (i j p : V) : a₂ i j p = a₂ j i p :=
  ha.2.2.2 i j p

/-- Constant pairwise degree `r₁`: every node `i` satisfies `∑ j, a₁ i j = r₁`. -/
def HasRegularPairwiseDegree {V : Type*} [Fintype V] (a₁ : Matrix V V ℝ) (r₁ : ℝ) : Prop :=
  ∀ i, ∑ j, a₁ i j = r₁

theorem hasRegularPairwiseDegree_def {V : Type*} [Fintype V] (a₁ : Matrix V V ℝ) (r₁ : ℝ) :
    HasRegularPairwiseDegree a₁ r₁ = (∀ i, ∑ j, a₁ i j = r₁) := rfl

/-- Constant generalized triadic degree `r₂`: every node `i` satisfies
`∑ j, ∑ p, a₂ i j p = 2 * r₂`. -/
def HasRegularTriadicDegree {V : Type*} [Fintype V] (a₂ : V → V → V → ℝ) (r₂ : ℝ) : Prop :=
  ∀ i, ∑ j, ∑ p, a₂ i j p = 2 * r₂

theorem hasRegularTriadicDegree_def {V : Type*} [Fintype V] (a₂ : V → V → V → ℝ) (r₂ : ℝ) :
    HasRegularTriadicDegree a₂ r₂ = (∀ i, ∑ j, ∑ p, a₂ i j p = 2 * r₂) := rfl

/-- Synchronization non-invasive pairwise coupling: `g₁ s s = 0` for all states `s`. -/
def IsNoninvasivePairwise {α β : Type*} [Zero β] (g₁ : α → α → β) : Prop :=
  ∀ s, g₁ s s = 0

theorem isNoninvasivePairwise_def {α β : Type*} [Zero β] (g₁ : α → α → β) :
    IsNoninvasivePairwise g₁ = (∀ s, g₁ s s = 0) := rfl

/-- Synchronization non-invasive three-body coupling: `g₂ s s s = 0` for all states `s`. -/
def IsNoninvasiveTriadic {α β : Type*} [Zero β] (g₂ : α → α → α → β) : Prop :=
  ∀ s, g₂ s s s = 0

theorem isNoninvasiveTriadic_def {α β : Type*} [Zero β] (g₂ : α → α → α → β) :
    IsNoninvasiveTriadic g₂ = (∀ s, g₂ s s s = 0) := rfl

end AdjacencyAndDegrees

section Laplacians

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pairwise Laplacian matrix `L⁽¹⁾` (Eq. (8)): `L⁽¹⁾ i i = ∑ k, a₁ i k` and
`L⁽¹⁾ i j = -a₁ i j` for `i ≠ j`. -/
def pairwiseLaplacian (a₁ : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j ↦ if i = j then ∑ k, a₁ i k else -a₁ i j

theorem pairwiseLaplacian_def (a₁ : Matrix V V ℝ) :
    pairwiseLaplacian a₁ = fun i j ↦ if i = j then ∑ k, a₁ i k else -a₁ i j := rfl

@[simp]
theorem pairwiseLaplacian_apply_diag (a₁ : Matrix V V ℝ) (i : V) :
    pairwiseLaplacian a₁ i i = ∑ k, a₁ i k := by simp [pairwiseLaplacian]

@[simp]
theorem pairwiseLaplacian_apply_ne (a₁ : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    pairwiseLaplacian a₁ i j = -a₁ i j := by simp [pairwiseLaplacian, hij]

theorem pairwiseLaplacian_apply_of_diag_zero (a₁ : Matrix V V ℝ) (hdiag : ∀ i, a₁ i i = 0)
    (i j : V) :
    pairwiseLaplacian a₁ i j = (if i = j then ∑ k, a₁ i k else 0) - a₁ i j := by
  by_cases hij : i = j
  · subst hij
    simp [hdiag i]
  · simp [hij]

theorem pairwiseLaplacian_isSymm {a₁ : Matrix V V ℝ} (hsym : a₁.IsSymm) :
    (pairwiseLaplacian a₁).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, hsym.apply i j]

theorem pairwiseLaplacian_sum_row (a₁ : Matrix V V ℝ) (hdiag : ∀ i, a₁ i i = 0) (i : V) :
    ∑ j, pairwiseLaplacian a₁ i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), pairwiseLaplacian_apply_diag]
  have hrest : ∑ j ∈ Finset.univ.erase i, pairwiseLaplacian a₁ i j =
      -∑ j ∈ Finset.univ.erase i, a₁ i j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact pairwiseLaplacian_apply_ne a₁ (Finset.ne_of_mem_erase hj).symm
  rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
  ring

/-- Higher-order (triadic) Laplacian matrix `L⁽²⁾` (Eq. (9)):
`L⁽²⁾ i i = ∑ q, ∑ p, a₂ i q p` and `L⁽²⁾ i j = -∑ p, a₂ i j p` for `i ≠ j`. -/
def triadicLaplacian (a₂ : V → V → V → ℝ) : Matrix V V ℝ :=
  fun i j ↦ if i = j then ∑ q, ∑ p, a₂ i q p else -∑ p, a₂ i j p

theorem triadicLaplacian_def (a₂ : V → V → V → ℝ) :
    triadicLaplacian a₂ =
      fun i j ↦ if i = j then ∑ q, ∑ p, a₂ i q p else -∑ p, a₂ i j p := rfl

@[simp]
theorem triadicLaplacian_apply_diag (a₂ : V → V → V → ℝ) (i : V) :
    triadicLaplacian a₂ i i = ∑ q, ∑ p, a₂ i q p := by simp [triadicLaplacian]

@[simp]
theorem triadicLaplacian_apply_ne (a₂ : V → V → V → ℝ) {i j : V} (hij : i ≠ j) :
    triadicLaplacian a₂ i j = -∑ p, a₂ i j p := by simp [triadicLaplacian, hij]

theorem triadicLaplacian_isSymm {a₂ : V → V → V → ℝ} (ha : IsSymmetricBinaryTriad a₂) :
    (triadicLaplacian a₂).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [Matrix.transpose_apply, triadicLaplacian_apply_ne _ hij,
      triadicLaplacian_apply_ne _ hji, neg_inj]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact ha.swap_left j i p

theorem triadicLaplacian_sum_row {a₂ : V → V → V → ℝ} (ha : IsSymmetricBinaryTriad a₂) (i : V) :
    ∑ j, triadicLaplacian a₂ i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), triadicLaplacian_apply_diag]
  have hrest : ∑ j ∈ Finset.univ.erase i, triadicLaplacian a₂ i j =
      -∑ j ∈ Finset.univ.erase i, ∑ p, a₂ i j p := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact triadicLaplacian_apply_ne a₂ (Finset.ne_of_mem_erase hj).symm
  rw [hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hdiag : ∑ p, a₂ i i p = 0 := Finset.sum_eq_zero fun p _ ↦ ha.zero_of_eq_left i p
  rw [hdiag]
  ring

end Laplacians

section IncidenceMatrices

section CoreIncidence

variable {V : Type*} [DecidableEq V]

/-- Row-stacking pairwise incidence matrix `B⁽¹⁾` of dimension `|V| × (|V| × |V|)` (Eq. (B10)):
`B⁽¹⁾ i (k, j) = if i = k then a₁ i j else 0`. -/
def pairwiseIncidenceB (a₁ : Matrix V V ℝ) : Matrix V (V × V) ℝ :=
  fun i kj ↦ if i = kj.1 then a₁ i kj.2 else 0

theorem pairwiseIncidenceB_def (a₁ : Matrix V V ℝ) :
    pairwiseIncidenceB a₁ = fun i kj ↦ if i = kj.1 then a₁ i kj.2 else 0 := rfl

@[simp]
theorem pairwiseIncidenceB_apply (a₁ : Matrix V V ℝ) (i k j : V) :
    pairwiseIncidenceB a₁ i (k, j) = if i = k then a₁ i j else 0 := rfl

/-- Target-index pairwise incidence matrix `D⁽¹⁾` of dimension `(|V| × |V|) × |V|` (Eq. (B10)):
`D⁽¹⁾ (i, j) k = if j = k then a₁ i j else 0`. -/
def pairwiseTargetD (a₁ : Matrix V V ℝ) : Matrix (V × V) V ℝ :=
  fun ij k ↦ if ij.2 = k then a₁ ij.1 ij.2 else 0

theorem pairwiseTargetD_def (a₁ : Matrix V V ℝ) :
    pairwiseTargetD a₁ = fun ij k ↦ if ij.2 = k then a₁ ij.1 ij.2 else 0 := rfl

@[simp]
theorem pairwiseTargetD_apply (a₁ : Matrix V V ℝ) (i j k : V) :
    pairwiseTargetD a₁ (i, j) k = if j = k then a₁ i j else 0 := rfl

/-- Pairwise edge-difference incidence matrix `C⁽¹⁾ = B⁽¹⁾ᵀ - D⁽¹⁾` (Eq. (B11)):
`C⁽¹⁾ (i, j) k = ((if k = i then 1 else 0) - (if j = k then 1 else 0)) * a₁ i j`. -/
def pairwiseDiffC (a₁ : Matrix V V ℝ) : Matrix (V × V) V ℝ :=
  (pairwiseIncidenceB a₁)ᵀ - pairwiseTargetD a₁

theorem pairwiseDiffC_def (a₁ : Matrix V V ℝ) :
    pairwiseDiffC a₁ = (pairwiseIncidenceB a₁)ᵀ - pairwiseTargetD a₁ := rfl

@[simp]
theorem pairwiseDiffC_apply (a₁ : Matrix V V ℝ) (i j k : V) :
    pairwiseDiffC a₁ (i, j) k =
      ((if k = i then (1 : ℝ) else 0) - (if j = k then 1 else 0)) * a₁ i j := by
  simp only [pairwiseDiffC_def, Matrix.sub_apply, Matrix.transpose_apply,
    pairwiseIncidenceB_apply, pairwiseTargetD_apply]
  by_cases hki : k = i <;> by_cases hjk : j = k
  · subst hki; subst hjk; simp
  · subst hki; simp [hjk]
  · subst hjk; simp [hki]
  · simp [hki, hjk]

/-- Row-stacking triadic incidence matrix `B⁽²⁾` of dimension `|V| × (|V| × |V| × |V|)`
(Eq. (B31)): `B⁽²⁾ i (k, j, p) = if i = k then a₂ i j p else 0`. -/
def triadicIncidenceB (a₂ : V → V → V → ℝ) : Matrix V (V × V × V) ℝ :=
  fun i kjp ↦ if i = kjp.1 then a₂ i kjp.2.1 kjp.2.2 else 0

theorem triadicIncidenceB_def (a₂ : V → V → V → ℝ) :
    triadicIncidenceB a₂ = fun i kjp ↦ if i = kjp.1 then a₂ i kjp.2.1 kjp.2.2 else 0 := rfl

@[simp]
theorem triadicIncidenceB_apply (a₂ : V → V → V → ℝ) (i k j p : V) :
    triadicIncidenceB a₂ i (k, j, p) = if i = k then a₂ i j p else 0 := rfl

/-- First target-index triadic incidence matrix `D⁽²⁾₁` (Eq. (B32)):
`D⁽²⁾₁ (i, j, p) m = if j = m then a₂ i j p else 0`. -/
def triadicTargetD1 (a₂ : V → V → V → ℝ) : Matrix (V × V × V) V ℝ :=
  fun ijp m ↦ if ijp.2.1 = m then a₂ ijp.1 ijp.2.1 ijp.2.2 else 0

theorem triadicTargetD1_def (a₂ : V → V → V → ℝ) :
    triadicTargetD1 a₂ = fun ijp m ↦ if ijp.2.1 = m then a₂ ijp.1 ijp.2.1 ijp.2.2 else 0 := rfl

@[simp]
theorem triadicTargetD1_apply (a₂ : V → V → V → ℝ) (i j p m : V) :
    triadicTargetD1 a₂ (i, j, p) m = if j = m then a₂ i j p else 0 := rfl

/-- Second target-index triadic incidence matrix `D⁽²⁾₂` (Eq. (B32)):
`D⁽²⁾₂ (i, j, p) m = if p = m then a₂ i j p else 0`. -/
def triadicTargetD2 (a₂ : V → V → V → ℝ) : Matrix (V × V × V) V ℝ :=
  fun ijp m ↦ if ijp.2.2 = m then a₂ ijp.1 ijp.2.1 ijp.2.2 else 0

theorem triadicTargetD2_def (a₂ : V → V → V → ℝ) :
    triadicTargetD2 a₂ = fun ijp m ↦ if ijp.2.2 = m then a₂ ijp.1 ijp.2.1 ijp.2.2 else 0 := rfl

@[simp]
theorem triadicTargetD2_apply (a₂ : V → V → V → ℝ) (i j p m : V) :
    triadicTargetD2 a₂ (i, j, p) m = if p = m then a₂ i j p else 0 := rfl

/-- Triadic difference incidence matrix `C⁽²⁾ = 2 • B⁽²⁾ᵀ - D⁽²⁾₁ - D⁽²⁾₂` (Eq. (B31)):
`C⁽²⁾ (i, j, p) m = (2 * (if m = i then 1 else 0) - (if j = m then 1 else 0) -
(if p = m then 1 else 0)) * a₂ i j p`. -/
def triadicDiffC (a₂ : V → V → V → ℝ) : Matrix (V × V × V) V ℝ :=
  (2 : ℝ) • (triadicIncidenceB a₂)ᵀ - triadicTargetD1 a₂ - triadicTargetD2 a₂

theorem triadicDiffC_def (a₂ : V → V → V → ℝ) :
    triadicDiffC a₂ =
      (2 : ℝ) • (triadicIncidenceB a₂)ᵀ - triadicTargetD1 a₂ - triadicTargetD2 a₂ := rfl

@[simp]
theorem triadicDiffC_apply (a₂ : V → V → V → ℝ) (i j p m : V) :
    triadicDiffC a₂ (i, j, p) m =
      (2 * (if m = i then (1 : ℝ) else 0) - (if j = m then 1 else 0) -
        (if p = m then 1 else 0)) * a₂ i j p := by
  simp only [triadicDiffC_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
    triadicIncidenceB_apply, triadicTargetD1_apply, triadicTargetD2_apply, smul_eq_mul]
  by_cases hmi : m = i <;> by_cases hjm : j = m <;> by_cases hpm : p = m
  · subst hmi; subst hjm; subst hpm; simp; ring
  · subst hmi; subst hjm; simp [hpm]; ring
  · subst hmi; subst hpm; simp [hjm]; ring
  · subst hmi; simp [hjm, hpm]
  · subst hjm; subst hpm; simp [hmi]; ring
  · subst hjm; simp [hmi, hpm]
  · subst hpm; simp [hmi, hjm]
  · simp [hmi, hjm, hpm]

end CoreIncidence

section IncidenceIdentities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Action of `B⁽¹⁾` on an edge vector `χ`: `(B⁽¹⁾ *ᵥ χ) i = ∑ j, a₁ i j * χ (i, j)`. -/
theorem pairwiseIncidenceB_mulVec (a₁ : Matrix V V ℝ) (χ : V × V → ℝ) (i : V) :
    (pairwiseIncidenceB a₁).mulVec χ i = ∑ j, a₁ i j * χ (i, j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, pairwiseIncidenceB_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Action of `C⁽¹⁾` on a node vector `ξ`:
`(C⁽¹⁾ *ᵥ ξ) (i, j) = a₁ i j * (ξ i - ξ j)`. -/
theorem pairwiseDiffC_mulVec (a₁ : Matrix V V ℝ) (ξ : V → ℝ) (i j : V) :
    (pairwiseDiffC a₁).mulVec ξ (i, j) = a₁ i j * (ξ i - ξ j) := by
  simp only [Matrix.mulVec, dotProduct, pairwiseDiffC_apply]
  have h1 : ∀ k : V, ((if k = i then (1 : ℝ) else 0) - (if j = k then 1 else 0)) * a₁ i j * ξ k =
      a₁ i j * ((if k = i then (1 : ℝ) else 0) * ξ k -
        (if j = k then (1 : ℝ) else 0) * ξ k) := fun k ↦ by ring
  simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

/-- Identity `B⁽¹⁾ * B⁽¹⁾ᵀ = r₁ • 1` for a binary `r₁`-regular pairwise adjacency matrix
(Eq. (B12) / line 152). -/
theorem pairwiseIncidenceB_mul_transpose {a₁ : Matrix V V ℝ} {r₁ : ℝ}
    (ha : IsBinaryPairwiseAdj a₁) (hreg : HasRegularPairwiseDegree a₁ r₁) :
    pairwiseIncidenceB a₁ * (pairwiseIncidenceB a₁)ᵀ = r₁ • (1 : Matrix V V ℝ) := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pairwiseIncidenceB_apply,
    Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hii' : i = i'
  · subst hii'
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      have hsq : ∑ j, a₁ i j * a₁ i j = ∑ j, a₁ i j :=
        Finset.sum_congr rfl fun j _ ↦ ha.sq_eq i j
      rw [hsq, hreg i]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · simp only [hii', ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      simp [Ne.symm hii']
    · simp [hik]

/-- Identity `B⁽¹⁾ * C⁽¹⁾ = L⁽¹⁾` for a binary loopless pairwise adjacency matrix
(Eq. (B12) / line 152). -/
theorem pairwiseIncidenceB_mul_diffC {a₁ : Matrix V V ℝ} (ha : IsBinaryPairwiseAdj a₁) :
    pairwiseIncidenceB a₁ * pairwiseDiffC a₁ = pairwiseLaplacian a₁ := by
  ext i k
  simp only [Matrix.mul_apply, pairwiseIncidenceB_apply, pairwiseDiffC_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    by_cases hik : i = k
    · subst hik
      rw [pairwiseLaplacian_apply_diag]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [ha.diag_zero j]
      · simp [hji, ha.sq_eq i j]
    · rw [pairwiseLaplacian_apply_ne _ hik]
      have hki : k ≠ i := Ne.symm hik
      have hinner : ∑ j : V, a₁ i j *
          (((if k = i then (1 : ℝ) else 0) - (if j = k then 1 else 0)) * a₁ i j) =
          -∑ j : V, (if j = k then (1 : ℝ) else 0) * a₁ i j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsq := ha.sq_eq i j
        by_cases hjk : j = k
        · subst hjk
          simp only [hki, ↓reduceIte, zero_sub]
          calc
            a₁ i j * (-1 * a₁ i j) = -(a₁ i j * a₁ i j) := by ring
            _ = -(1 * a₁ i j) := by rw [hsq, one_mul]
        · simp [hki, hjk]
      rw [hinner, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro m _ hmi
    simp [Ne.symm hmi]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Action of `B⁽²⁾` on a triadic tensor vector `η`:
`(B⁽²⁾ *ᵥ η) i = ∑ j, ∑ p, a₂ i j p * η (i, j, p)`. -/
theorem triadicIncidenceB_mulVec (a₂ : V → V → V → ℝ) (η : V × V × V → ℝ) (i : V) :
    (triadicIncidenceB a₂).mulVec η i = ∑ j, ∑ p, a₂ i j p * η (i, j, p) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, triadicIncidenceB_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Action of `C⁽²⁾` on a node vector `ξ`:
`(C⁽²⁾ *ᵥ ξ) (i, j, p) = a₂ i j p * (2 * ξ i - ξ j - ξ p)`. -/
theorem triadicDiffC_mulVec (a₂ : V → V → V → ℝ) (ξ : V → ℝ) (i j p : V) :
    (triadicDiffC a₂).mulVec ξ (i, j, p) = a₂ i j p * (2 * ξ i - ξ j - ξ p) := by
  simp only [Matrix.mulVec, dotProduct, triadicDiffC_apply]
  have h1 : ∀ m : V, (2 * (if m = i then (1 : ℝ) else 0) - (if j = m then 1 else 0) -
        (if p = m then 1 else 0)) * a₂ i j p * ξ m =
      a₂ i j p * (2 * ((if m = i then (1 : ℝ) else 0) * ξ m) -
        (if j = m then (1 : ℝ) else 0) * ξ m -
        (if p = m then (1 : ℝ) else 0) * ξ m) := fun m ↦ by ring
  simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

/-- Identity `B⁽²⁾ * B⁽²⁾ᵀ = (2 * r₂) • 1` for a symmetric binary `r₂`-regular triadic tensor
(Eq. (B35) / line 400). -/
theorem triadicIncidenceB_mul_transpose {a₂ : V → V → V → ℝ} {r₂ : ℝ}
    (ha : IsSymmetricBinaryTriad a₂) (hreg : HasRegularTriadicDegree a₂ r₂) :
    triadicIncidenceB a₂ * (triadicIncidenceB a₂)ᵀ = (2 * r₂) • (1 : Matrix V V ℝ) := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, triadicIncidenceB_apply,
    Fintype.sum_prod_type, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hii' : i = i'
  · subst hii'
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      have hsq : ∑ j, ∑ p, a₂ i j p * a₂ i j p = ∑ j, ∑ p, a₂ i j p :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ha.sq_eq i j p
      rw [hsq, hreg i]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · simp only [hii', ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      simp [Ne.symm hii']
    · simp [hik]

/-- Exact identity `B⁽²⁾ * C⁽²⁾ = (2 : ℝ) • L⁽²⁾` for a symmetric binary loopless triadic
adjacency tensor (correcting the missing factor of `2` in `CarlettiEtAl.tex`, line 1043). -/
theorem triadicIncidenceB_mul_diffC {a₂ : V → V → V → ℝ} (ha : IsSymmetricBinaryTriad a₂) :
    triadicIncidenceB a₂ * triadicDiffC a₂ = (2 : ℝ) • triadicLaplacian a₂ := by
  ext i m
  simp only [Matrix.mul_apply, triadicIncidenceB_apply, triadicDiffC_apply,
    Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    by_cases him : i = m
    · subst him
      rw [triadicLaplacian_apply_diag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [ha.zero_of_eq_left j p]
      · by_cases hpi : p = i
        · subst hpi; simp [ha.zero_of_eq_mid p j]
        · have hsq := ha.sq_eq i j p
          simp only [↓reduceIte, hji, hpi, sub_zero, mul_one]
          rw [show a₂ i j p * (2 * a₂ i j p) = 2 * (a₂ i j p * a₂ i j p) by ring, hsq]
    · rw [triadicLaplacian_apply_ne _ him]
      have hmi : m ≠ i := Ne.symm him
      have hsplit : ∑ j, ∑ p, a₂ i j p * ((2 * (if m = i then (1 : ℝ) else 0) -
          (if j = m then 1 else 0) - (if p = m then 1 else 0)) * a₂ i j p) =
          -(∑ j, ∑ p, (if j = m then (1 : ℝ) else 0) * a₂ i j p) -
          (∑ j, ∑ p, (if p = m then (1 : ℝ) else 0) * a₂ i j p) := by
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hsq := ha.sq_eq i j p
        simp only [hmi, ↓reduceIte, mul_zero, zero_sub]
        by_cases hjm : j = m <;> by_cases hpm : p = m
        · subst hjm; subst hpm; simp [ha.1 i p p (Or.inr (Or.inr rfl))]
        · subst hjm; simp only [↓reduceIte, hpm, sub_zero, one_mul, zero_mul, neg_zero, add_zero]
          rw [show a₂ i j p * (-1 * a₂ i j p) = -(a₂ i j p * a₂ i j p) by ring, hsq]
        · subst hpm; simp only [hjm, ↓reduceIte, one_mul, zero_mul, neg_zero, zero_add]
          rw [show a₂ i j p * ((0 - 1) * a₂ i j p) = -(a₂ i j p * a₂ i j p) by ring, hsq]
        · simp [hjm, hpm]
      rw [hsplit]
      have hs1 : ∑ j, ∑ p, (if j = m then (1 : ℝ) else 0) * a₂ i j p = ∑ p, a₂ i m p := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hjm; simp [hjm]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      have hs2 : ∑ j, ∑ p, (if p = m then (1 : ℝ) else 0) * a₂ i j p = ∑ j, a₂ i m j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single m]
        · simp [ha.swap_right i j m]
        · intro p _ hpm; simp [hpm]
        · intro hm; exact (hm (Finset.mem_univ m)).elim
      rw [hs1, hs2]
      ring
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end IncidenceIdentities

end IncidenceMatrices

section AllToAllTopology

section AllToAllDefs

variable (V : Type*) [DecidableEq V]

/-- Complete (all-to-all) loopless pairwise adjacency matrix on `V`: `1` for `i ≠ j`, `0` on
the diagonal. -/
def allToAllAdj : Matrix V V ℝ :=
  fun i j ↦ if i = j then 0 else 1

/-- Simple complete (all-to-all) loopless triadic adjacency tensor on `V`: `1` when `i, j, p`
are pairwise distinct, and `0` otherwise. -/
def allToAllTriad : V → V → V → ℝ :=
  fun i j p ↦ if i ≠ j ∧ i ≠ p ∧ j ≠ p then 1 else 0

/-- Degenerate-diagonal all-to-all triadic adjacency tensor on `V` (`1` whenever `i ≠ j` and
`i ≠ p`, allowing `j = p`), matching the scaling `L⁽²⁾ = (N - 1) L⁽¹⁾` in
`CarlettiEtAl.tex`, line 180. -/
def allToAllTriadDegenerate : V → V → V → ℝ :=
  fun i j p ↦ if i ≠ j ∧ i ≠ p then 1 else 0

variable {V}

@[simp]
theorem allToAllAdj_apply (i j : V) :
    allToAllAdj V i j = if i = j then 0 else 1 := rfl

@[simp]
theorem allToAllTriad_apply (i j p : V) :
    allToAllTriad V i j p = if i ≠ j ∧ i ≠ p ∧ j ≠ p then 1 else 0 := rfl

@[simp]
theorem allToAllTriadDegenerate_apply (i j p : V) :
    allToAllTriadDegenerate V i j p = if i ≠ j ∧ i ≠ p then 1 else 0 := rfl

theorem allToAllAdj_isBinary : IsBinaryPairwiseAdj (allToAllAdj V) := by
  refine ⟨fun i ↦ by simp, fun i j ↦ ?_⟩
  by_cases hij : i = j <;> simp [hij]

theorem allToAllAdj_isSymm : (allToAllAdj V).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

theorem allToAllTriad_isSymmetricBinary : IsSymmetricBinaryTriad (allToAllTriad V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j p h
    simp only [allToAllTriad_apply, ite_eq_right_iff]
    intro ⟨hij, hip, hjp⟩
    rcases h with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact absurd rfl hip
    · exact absurd rfl hjp
  · intro i j p
    by_cases h : i ≠ j ∧ i ≠ p ∧ j ≠ p <;> simp [h]
  · intro i j p
    by_cases h1 : i ≠ j ∧ i ≠ p ∧ j ≠ p
    · have h2 : i ≠ p ∧ i ≠ j ∧ p ≠ j := ⟨h1.2.1, h1.1, h1.2.2.symm⟩
      simp [h1, h2]
    · have h2 : ¬ (i ≠ p ∧ i ≠ j ∧ p ≠ j) := fun h ↦ h1 ⟨h.2.1, h.1, h.2.2.symm⟩
      simp [h1, h2]
  · intro i j p
    by_cases h1 : i ≠ j ∧ i ≠ p ∧ j ≠ p
    · have h2 : j ≠ i ∧ j ≠ p ∧ i ≠ p := ⟨h1.1.symm, h1.2.2, h1.2.1⟩
      simp [h1, h2]
    · have h2 : ¬ (j ≠ i ∧ j ≠ p ∧ i ≠ p) := fun h ↦ h1 ⟨h.1.symm, h.2.2, h.2.1⟩
      simp [h1, h2]

end AllToAllDefs

section AllToAllLaplacians

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem allToAllAdj_regular :
    HasRegularPairwiseDegree (allToAllAdj V) ((Fintype.card V : ℝ) - 1) := by
  intro i
  simp only [allToAllAdj_apply]
  have h1 : ∑ j : V, (if i = j then (0 : ℝ) else 1) =
      ∑ j ∈ Finset.univ.erase i, (1 : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [(Finset.ne_of_mem_erase hj).symm]
  rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]

/-- For simple all-to-all triads on `N = |V|` nodes, `L⁽²⁾ = (N - 2) • L⁽¹⁾`. -/
theorem triadicLaplacian_allToAllTriad_eq :
    triadicLaplacian (allToAllTriad V) =
      ((Fintype.card V : ℝ) - 2) • pairwiseLaplacian (allToAllAdj V) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [triadicLaplacian_apply_diag, pairwiseLaplacian_apply_diag]
    have hpair : ∑ k : V, allToAllAdj V i k = (Fintype.card V : ℝ) - 1 :=
      allToAllAdj_regular i
    rw [hpair, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hzero : ∑ p : V, allToAllTriad V i i p = 0 := by simp
    rw [hzero, zero_add]
    have hinner : ∀ k ∈ Finset.univ.erase i,
        ∑ p : V, allToAllTriad V i k p = (Fintype.card V : ℝ) - 2 := by
      intro k hk
      have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
      have hcard : 2 ≤ Fintype.card V :=
        Finset.one_lt_card.mpr ⟨i, Finset.mem_univ i, k, Finset.mem_univ k, hik⟩
      have hsum : ∑ p : V, allToAllTriad V i k p =
          ∑ p ∈ (Finset.univ.erase i).erase k, (1 : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [allToAllTriad_apply, ne_eq, not_true_eq_false, false_and, and_false]
        have hkmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
        rw [show (if False then (1 : ℝ) else 0) = 0 from rfl, zero_add,
          ← Finset.add_sum_erase _ _ hkmem]
        simp only [not_true_eq_false, and_false, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpk : p ≠ k := Finset.ne_of_mem_erase hp
        have hpi : p ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
        simp [hik, hpi.symm, hpk.symm]
      rw [hsum, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Nat.le_sub_of_add_le hcard), Nat.cast_sub (Nat.le_trans (by omega) hcard),
        Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
    ring
  · rw [triadicLaplacian_apply_ne _ hij, pairwiseLaplacian_apply_ne _ hij, allToAllAdj_apply]
    simp only [hij, ↓reduceIte]
    have hji : j ≠ i := Ne.symm hij
    have hcard : 2 ≤ Fintype.card V :=
      Finset.one_lt_card.mpr ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hij⟩
    have hsum : ∑ p : V, allToAllTriad V i j p =
        ∑ p ∈ (Finset.univ.erase i).erase j, (1 : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [allToAllTriad_apply, ne_eq, not_true_eq_false, false_and, and_false]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      rw [show (if False then (1 : ℝ) else 0) = 0 from rfl, zero_add,
        ← Finset.add_sum_erase _ _ hjmem]
      simp only [not_true_eq_false, and_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpj : p ≠ j := Finset.ne_of_mem_erase hp
      have hpi : p ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
      simp [hij, hpi.symm, hpj.symm]
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (Nat.le_sub_of_add_le hcard), Nat.cast_sub (Nat.le_trans (by omega) hcard),
      Nat.cast_one]
    ring

/-- For degenerate-diagonal all-to-all triads on `N = |V|` nodes, `L⁽²⁾ = (N - 1) • L⁽¹⁾`,
matching `CarlettiEtAl.tex`, line 180. -/
theorem triadicLaplacian_allToAllTriadDegenerate_eq :
    triadicLaplacian (allToAllTriadDegenerate V) =
      ((Fintype.card V : ℝ) - 1) • pairwiseLaplacian (allToAllAdj V) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [triadicLaplacian_apply_diag, pairwiseLaplacian_apply_diag]
    have hpair : ∑ k : V, allToAllAdj V i k = (Fintype.card V : ℝ) - 1 :=
      allToAllAdj_regular i
    rw [hpair, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hzero : ∑ p : V, allToAllTriadDegenerate V i i p = 0 := by simp
    rw [hzero, zero_add]
    have hinner : ∀ k ∈ Finset.univ.erase i,
        ∑ p : V, allToAllTriadDegenerate V i k p = (Fintype.card V : ℝ) - 1 := by
      intro k hk
      have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
      have hsum : ∑ p : V, allToAllTriadDegenerate V i k p =
          ∑ p ∈ Finset.univ.erase i, (1 : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [allToAllTriadDegenerate_apply, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
          zero_add]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpi : p ≠ i := Finset.ne_of_mem_erase hp
        simp [hik, hpi.symm]
      rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        nsmul_eq_mul, mul_one, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  · rw [triadicLaplacian_apply_ne _ hij, pairwiseLaplacian_apply_ne _ hij, allToAllAdj_apply]
    simp only [hij, ↓reduceIte]
    have hsum : ∑ p : V, allToAllTriadDegenerate V i j p =
        ∑ p ∈ Finset.univ.erase i, (1 : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [allToAllTriadDegenerate_apply, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        zero_add]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpi : p ≠ i := Finset.ne_of_mem_erase hp
      simp [hij, hpi.symm]
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
    ring

end AllToAllLaplacians

end AllToAllTopology

end Papers.arxiv_2408_12235
