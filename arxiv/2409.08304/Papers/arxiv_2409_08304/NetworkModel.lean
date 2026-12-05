module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajasekhar Anguluri, "Resilient
   Infrastructure Network: Sparse Edge Change Identification via L1-Regularized Least Squares",
   arXiv:2409.08304 (v1), https://arxiv.org/abs/2409.08304. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.TransferCurrent
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Order.Star.Real

/-!
# Steady-State Infrastructure Network Model, Weighted Laplacians, and Edge Changes

This module formalizes Section II of Rajasekhar Anguluri,
*Resilient Infrastructure Network: Sparse Edge Change Identification via $\ell_1$-Regularized
Least Squares* (`arXiv:2409.08304v1`) on canonical `SimpleGraph`, `ElectricalNetwork`, and
`SimpleGraph.weightedLapMatrix` carriers:

1. **Oriented incidence matrices (Section II-A)**:
   oriented incidence matrices $A \in \{-1, 0, 1\}^{E \times V}$ built directly from
   `ElectricalNetwork.directedIncidenceMatrix` (and `SimpleGraph.edgeIncidenceMatrix`), proving
   $A_{e,\mathrm{src}(e)} = -1$, $A_{e,\mathrm{dst}(e)} = +1$, $(A u)_e = u(\mathrm{dst}(e)) -
   u(\mathrm{src}(e))$, and $A \mathbf{1} = 0$.
2. **Kirchhoff laws, constitutive laws, and weighted symmetric Laplacians (Section II-A)**:
   diagonal edge-weight matrices $C = \mathrm{diag}(c)$, Kirchhoff's flow and potential laws,
   Ohm/Hooke constitutive relations $w = C e$, the steady-state equilibrium Equation (1) $f(t) =
   A^\top C A u(t) = L u(t)$ (plus a concrete
   counterexample and both standard sign repairs for the sign convention in line 348 of
   `main.tex`), orientation independence $A^\top C A = G.\mathrm{weightedLapMatrix}\,w$, the
   entrywise Laplacian formula Equation (2), symmetry,
   $L \mathbf{1} = 0$, Dirichlet energy, positive semidefiniteness, unweighted specialization to
   `SimpleGraph.lapMatrix`, and off-diagonal sparsity-topology equivalence.
3. **Edge changes identification setup (Section II-B)**:
   the Laplacian perturbation $\Delta L = L_1 - L_0$, the post-change equilibrium Equation (3)
   $f(t) = L_1 u(t) = (L_0 + \Delta L) u(t)$,
   pointwise noisy error-in-variables equilibrium, and the exact algebraic characterization of
   $\Delta L$ under edge removals `SimpleGraph.deleteEdges`.

## Main declarations

- `Papers.arxiv_2409_08304.networkIncidenceMatrix`: oriented $E \times V$ incidence matrix
  $A = (\mathrm{directedIncidenceMatrix}\;\mathrm{src}\;\mathrm{dst})^\top$.
- `Papers.arxiv_2409_08304.networkIncidenceMatrix_mulVec_ones`: $A \mathbf{1} = 0$.
- `Papers.arxiv_2409_08304.weightMatrix`: diagonal edge-weight matrix $C = \mathrm{diag}(c)$.
- `Papers.arxiv_2409_08304.equilibrium_from_kirchhoff`,
  `Papers.arxiv_2409_08304.equilibrium_from_kirchhoff_neg`,
  `Papers.arxiv_2409_08304.kirchhoff_sign_discrepancy_counterexample`: Equation (1) and sign
  convention analysis.
- `Papers.arxiv_2409_08304.transpose_edgeIncidenceMatrix_mul_eq_weightedLapMatrix`,
  `Papers.arxiv_2409_08304.busSusceptanceMatrix_eq_weightedLapMatrix`: $A^\top C A = L$ for
  both canonical and arbitrary edge orientations.
- `Papers.arxiv_2409_08304.edgeWeight`, `Papers.arxiv_2409_08304.weightedLapMatrix_apply_eq`:
  Equation (2) entrywise formula.
- `Papers.arxiv_2409_08304.posSemidef_weightedLapMatrix`,
  `Papers.arxiv_2409_08304.weightedLapMatrix_ones_eq_lapMatrix`,
  `Papers.arxiv_2409_08304.weightedLapMatrix_ne_zero_iff_adj`.
- `Papers.arxiv_2409_08304.laplacianDiff`,
  `Papers.arxiv_2409_08304.postChange_equilibrium_eq`,
  `Papers.arxiv_2409_08304.noisy_postChange_equilibrium_eq`,
  `Papers.arxiv_2409_08304.laplacianDiff_deleteEdges_eq`: Equation (3) and edge removals.

## Source correspondence

- `\label{sec: prelims}` (Section II, lines 325–420 of `main.tex`).
- `\label{eq: Laplacian equation}` (Equation (1), line 367): `equilibrium_from_kirchhoff`,
  `equilibrium_from_kirchhoff_neg`,
  `transpose_edgeIncidenceMatrix_mul_eq_weightedLapMatrix`,
  `busSusceptanceMatrix_eq_weightedLapMatrix`.
- `\label{eq: edge assignment}` (Equation (2), line 374): `edgeWeight`,
  `weightedLapMatrix_apply_eq`, `weightedLapMatrix_ne_zero_iff_adj`.
- `\label{eq: Laplacian equation after change}` (Equation (3), line 404) and
  `\label{assmp: problem setup}` (Assumption II.1, line 408): `laplacianDiff`,
  `postChange_equilibrium_eq`, `noisy_postChange_equilibrium_eq`, `laplacianDiff_deleteEdges_eq`.

## Formalization notes

In Subsection II-A (lines 331, 347–349, and Equation (1), line 367), writing $e = -A u$ alongside
$A^\top w = f$ and $w = C e$ yields $f = -A^\top C A u$ rather than $f = A^\top C A u$. See
`kirchhoff_sign_discrepancy_counterexample`, `equilibrium_from_kirchhoff`,
`equilibrium_from_kirchhoff_neg`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_08304

open Finset Matrix SimpleGraph ElectricalNetwork

/-! ### 1. Oriented Incidence Matrices (Section II-A) -/

/-- Oriented $E \times V$ incidence matrix $A \in \{-1, 0, 1\}^{E \times V}$ associated with
starting/ending node maps `src dst : E → V` (Section II-A, line 331), defined as the transpose of
`ElectricalNetwork.directedIncidenceMatrix src dst`: row `e` has `-1` in column `src e` and `+1`
in column `dst e` whenever `src e ≠ dst e`. -/
def networkIncidenceMatrix {V E : Type*} [DecidableEq V] (src dst : E → V) : Matrix E V ℝ :=
  (directedIncidenceMatrix src dst)ᵀ

theorem networkIncidenceMatrix_def {V E : Type*} [DecidableEq V] (src dst : E → V) :
    networkIncidenceMatrix src dst = (directedIncidenceMatrix src dst)ᵀ := by rfl

@[simp, grind =]
theorem networkIncidenceMatrix_apply {V E : Type*} [DecidableEq V] (src dst : E → V)
    (e : E) (v : V) :
    networkIncidenceMatrix src dst e v =
      (if v = dst e then (1 : ℝ) else 0) - (if v = src e then 1 else 0) := by
  rfl

/-- Entry of the incidence matrix $A$ at edge `e` and starting node `src e` is `-1`. -/
theorem networkIncidenceMatrix_apply_src {V E : Type*} [DecidableEq V] {src dst : E → V} {e : E}
    (hne : src e ≠ dst e) :
    networkIncidenceMatrix src dst e (src e) = -1 := by
  simp [networkIncidenceMatrix_apply, hne]

/-- Entry of the incidence matrix $A$ at edge `e` and ending node `dst e` is `+1`. -/
theorem networkIncidenceMatrix_apply_dst {V E : Type*} [DecidableEq V] {src dst : E → V} {e : E}
    (hne : src e ≠ dst e) :
    networkIncidenceMatrix src dst e (dst e) = 1 := by
  simp [networkIncidenceMatrix_apply, Ne.symm hne]

/-- Entry of the incidence matrix $A$ at edge `e` and any non-incident node `v` is `0`. -/
theorem networkIncidenceMatrix_apply_of_ne {V E : Type*} [DecidableEq V] {src dst : E → V} {e : E}
    {v : V} (hsrc : v ≠ src e) (hdst : v ≠ dst e) :
    networkIncidenceMatrix src dst e v = 0 := by
  simp [networkIncidenceMatrix_apply, hsrc, hdst]

/-- Every entry of the oriented incidence matrix $A$ lies in $\{-1, 0, 1\}$. -/
theorem networkIncidenceMatrix_apply_mem {V E : Type*} [DecidableEq V] (src dst : E → V)
    (e : E) (v : V) :
    networkIncidenceMatrix src dst e v ∈ ({-1, 0, 1} : Set ℝ) := by
  simp only [networkIncidenceMatrix_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs <;> norm_num

/-- Action of the oriented incidence matrix $A$ on a node potential vector $u : V \to \mathbb{R}$:
$(A u)_e = u(\mathrm{dst}(e)) - u(\mathrm{src}(e))$. -/
@[simp]
theorem networkIncidenceMatrix_mulVec_apply {V E : Type*} [Fintype V] [DecidableEq V]
    (src dst : E → V) (u : V → ℝ) (e : E) :
    (networkIncidenceMatrix src dst *ᵥ u) e = u (dst e) - u (src e) := by
  rw [networkIncidenceMatrix_def]
  exact directedIncidenceMatrix_transpose_mulVec_apply src dst u e

/-- The constant all-ones vector lies in the kernel of the oriented incidence matrix:
$A \mathbf{1}_n = 0$ (Section II-A, line 331). -/
@[simp]
theorem networkIncidenceMatrix_mulVec_ones {V E : Type*} [Fintype V] [DecidableEq V]
    (src dst : E → V) :
    networkIncidenceMatrix src dst *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
  ext e
  simp

/-! ### 2. Edge Weights, Kirchhoff Laws, and Equation (1) (Section II-A) -/

/-- Diagonal edge-weight (conductance) matrix $C = \mathrm{diag}(c)$ (Section II-A, line 345). -/
def weightMatrix {E : Type*} [DecidableEq E] (c : E → ℝ) : Matrix E E ℝ :=
  Matrix.diagonal c

theorem weightMatrix_def {E : Type*} [DecidableEq E] (c : E → ℝ) :
    weightMatrix c = Matrix.diagonal c := by rfl

@[simp, grind =]
theorem weightMatrix_apply {E : Type*} [DecidableEq E] (c : E → ℝ) (e₁ e₂ : E) :
    weightMatrix c e₁ e₂ = if e₁ = e₂ then c e₁ else 0 := by
  simp [weightMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem isSymm_weightMatrix {E : Type*} [DecidableEq E] (c : E → ℝ) :
    (weightMatrix c).IsSymm := by
  rw [weightMatrix_def]
  exact isSymm_diagonal c

/-- Kirchhoff's flow conservation law $A^\top w = f$ (Section II-A, line 347). -/
def KirchhoffFlowLaw {V E : Type*} [Fintype E] [DecidableEq V] (src dst : E → V)
    (w : E → ℝ) (f : V → ℝ) : Prop :=
  (networkIncidenceMatrix src dst)ᵀ *ᵥ w = f

theorem kirchhoffFlowLaw_iff {V E : Type*} [Fintype E] [DecidableEq V] (src dst : E → V)
    (w : E → ℝ) (f : V → ℝ) :
    KirchhoffFlowLaw src dst w f ↔ (networkIncidenceMatrix src dst)ᵀ *ᵥ w = f := by rfl

/-- Kirchhoff's potential difference law $e = A u$ (oriented from `src` to `dst`). -/
def KirchhoffPotentialLaw {V E : Type*} [Fintype V] [DecidableEq V] (src dst : E → V)
    (u : V → ℝ) (e : E → ℝ) : Prop :=
  e = networkIncidenceMatrix src dst *ᵥ u

theorem kirchhoffPotentialLaw_iff {V E : Type*} [Fintype V] [DecidableEq V] (src dst : E → V)
    (u : V → ℝ) (e : E → ℝ) :
    KirchhoffPotentialLaw src dst u e ↔ e = networkIncidenceMatrix src dst *ᵥ u := by rfl

/-- Constitutive relation (Ohm's or Hooke's law) $w = C e$ (Section II-A, line 349). -/
def ConstitutiveLaw {E : Type*} [Fintype E] [DecidableEq E] (c : E → ℝ) (e w : E → ℝ) : Prop :=
  w = weightMatrix c *ᵥ e

theorem constitutiveLaw_iff {E : Type*} [Fintype E] [DecidableEq E] (c : E → ℝ) (e w : E → ℝ) :
    ConstitutiveLaw c e w ↔ w = weightMatrix c *ᵥ e := by rfl

/-- The $V \times V$ matrix product $A^\top C A$ equals `ElectricalNetwork.busSusceptanceMatrix`. -/
theorem transpose_networkIncidenceMatrix_mul_weightMatrix_mul {V E : Type*} [Fintype E]
    [DecidableEq V] [DecidableEq E] (src dst : E → V) (c : E → ℝ) :
    (networkIncidenceMatrix src dst)ᵀ * weightMatrix c * networkIncidenceMatrix src dst =
      busSusceptanceMatrix src dst c := by
  rw [busSusceptanceMatrix_def, lineSusceptanceMatrix_def, networkIncidenceMatrix_def,
    weightMatrix_def, transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Matrix.mul_assoc]

/-- Combining $A^\top w = f$, $w = C e$, and $e = A u$ yields the steady-state equilibrium
Equation (1) (`\label{eq: Laplacian equation}`, line 367): $f = A^\top C A u$. -/
theorem equilibrium_from_kirchhoff {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (src dst : E → V) (c : E → ℝ)
    {u f : V → ℝ} {e w : E → ℝ}
    (hflow : KirchhoffFlowLaw src dst w f) (hpot : KirchhoffPotentialLaw src dst u e)
    (hconst : ConstitutiveLaw c e w) :
    f = ((networkIncidenceMatrix src dst)ᵀ * weightMatrix c *
      networkIncidenceMatrix src dst) *ᵥ u := by
  rw [kirchhoffFlowLaw_iff] at hflow
  rw [kirchhoffPotentialLaw_iff] at hpot
  rw [constitutiveLaw_iff] at hconst
  rw [← hflow, hconst, hpot, mulVec_mulVec, mulVec_mulVec]

/-- Equally, pairing the potential drop $e = -A u$ (line 348) with outward flow balance
$-A^\top w = f$ and $w = C e$ yields the steady-state equilibrium Equation (1)
$f = A^\top C A u$. -/
theorem equilibrium_from_kirchhoff_neg {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (src dst : E → V) (c : E → ℝ)
    {u f : V → ℝ} {e w : E → ℝ}
    (hflow : -((networkIncidenceMatrix src dst)ᵀ *ᵥ w) = f)
    (hpot : e = -(networkIncidenceMatrix src dst *ᵥ u))
    (hconst : ConstitutiveLaw c e w) :
    f = ((networkIncidenceMatrix src dst)ᵀ * weightMatrix c *
      networkIncidenceMatrix src dst) *ᵥ u := by
  rw [constitutiveLaw_iff] at hconst
  rw [← hflow, hconst, hpot, mulVec_neg, mulVec_neg, neg_neg, mulVec_mulVec, mulVec_mulVec]

/-- Pairing $A^\top w = f$ and $w = C e$ with $e = -A u$ (lines 347–349) produces
$f = -A^\top C A u$. -/
theorem neg_equilibrium_of_neg_potential {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (src dst : E → V) (c : E → ℝ)
    {u f : V → ℝ} {e w : E → ℝ}
    (hflow : KirchhoffFlowLaw src dst w f)
    (hpot : e = -(networkIncidenceMatrix src dst *ᵥ u))
    (hconst : ConstitutiveLaw c e w) :
    f = -(((networkIncidenceMatrix src dst)ᵀ * weightMatrix c *
      networkIncidenceMatrix src dst) *ᵥ u) := by
  rw [kirchhoffFlowLaw_iff] at hflow
  rw [constitutiveLaw_iff] at hconst
  rw [← hflow, hconst, hpot, mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec]

/-- Concrete 2-node, 1-edge counterexample with positive conductance $c = 1 > 0$ witnessing the sign
discrepancy between lines 347–349 ($A^\top w = f$, $e = -A u$, $w = C e$) and Equation (1)
($f = A^\top C A u$): all three laws hold while $f \neq A^\top C A u$. -/
theorem kirchhoff_sign_discrepancy_counterexample :
    let src : Fin 1 → Fin 2 := fun _ ↦ 0
    let dst : Fin 1 → Fin 2 := fun _ ↦ 1
    let c : Fin 1 → ℝ := fun _ ↦ 1
    let u : Fin 2 → ℝ := ![0, 1]
    let e : Fin 1 → ℝ := -(networkIncidenceMatrix src dst *ᵥ u)
    let w : Fin 1 → ℝ := weightMatrix c *ᵥ e
    let f : Fin 2 → ℝ := (networkIncidenceMatrix src dst)ᵀ *ᵥ w
    (∀ k : Fin 1, src k ≠ dst k) ∧
      Function.Injective (fun k : Fin 1 ↦ s(src k, dst k)) ∧
      (∀ k : Fin 1, 0 < c k) ∧
      KirchhoffFlowLaw src dst w f ∧
      e = -(networkIncidenceMatrix src dst *ᵥ u) ∧
      ConstitutiveLaw c e w ∧
      f ≠ ((networkIncidenceMatrix src dst)ᵀ * weightMatrix c *
        networkIncidenceMatrix src dst) *ᵥ u := by
  intro src dst c u e w f
  refine ⟨by decide, fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ zero_lt_one,
    (kirchhoffFlowLaw_iff _ _ _ _).mpr rfl, rfl, (constitutiveLaw_iff _ _ _).mpr rfl, ?_⟩
  intro heq
  have h1 := congr_fun heq 1
  have hneg := congr_fun (neg_equilibrium_of_neg_potential src dst c
    ((kirchhoffFlowLaw_iff _ _ _ _).mpr rfl) rfl
    ((constitutiveLaw_iff _ _ _).mpr rfl) : f = _) 1
  have hval : (((networkIncidenceMatrix src dst)ᵀ * weightMatrix c *
      networkIncidenceMatrix src dst) *ᵥ u) 1 = 1 := by
    simp [networkIncidenceMatrix_def, directedIncidenceMatrix_apply, weightMatrix_def, mulVec,
      dotProduct, Matrix.mul_apply, src, dst, c, u]
  rw [hneg, Pi.neg_apply, hval] at h1
  norm_num at h1

/-! ### 3. Weighted Symmetric Laplacian and Equation (2) (Section II-A) -/

/-- Pairwise edge weight $l_{i,j}$ read off from `G : SimpleGraph V` and `w : Sym2 V → ℝ`
(Section II-A, lines 372–376): equals `w s(i, j)` when `G.Adj i j` and `0` otherwise. -/
def edgeWeight {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (i j : V) : ℝ :=
  if G.Adj i j then w s(i, j) else 0

theorem edgeWeight_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (i j : V) :
    edgeWeight G w i j = if G.Adj i j then w s(i, j) else 0 := by rfl

theorem edgeWeight_symm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (i j : V) :
    edgeWeight G w i j = edgeWeight G w j i := by
  simp only [edgeWeight_def, Sym2.eq_swap]
  exact if_congr (G.adj_comm i j) rfl rfl

@[simp]
theorem edgeWeight_self {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (i : V) :
    edgeWeight G w i i = 0 := by
  simp [edgeWeight_def]

theorem edgeWeight_of_adj {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    {i j : V} (h : G.Adj i j) :
    edgeWeight G w i j = w s(i, j) := by
  simp [edgeWeight_def, h]

theorem edgeWeight_of_not_adj {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    {i j : V} (h : ¬G.Adj i j) :
    edgeWeight G w i j = 0 := by
  simp [edgeWeight_def, h]

/-- Equation (1) (`\label{eq: Laplacian equation}`, line 367) on `G : SimpleGraph V`:
for the canonical oriented incidence matrix $A = G.\mathrm{edgeIncidenceMatrix}^\top$,
$A^\top C A = G.\mathrm{weightedLapMatrix}\,w$. -/
theorem transpose_edgeIncidenceMatrix_mul_eq_weightedLapMatrix {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] (w : Sym2 V → ℝ) :
    (G.edgeIncidenceMatrixᵀ)ᵀ * weightMatrix (fun e : G.edgeFinset ↦ w e.1) *
        G.edgeIncidenceMatrixᵀ =
      G.weightedLapMatrix w := by
  rw [transpose_transpose, weightMatrix_def, G.weightedLapMatrix_eq_edgeIncidence_mul w]

/-- Orientation independence of Equation (1): for ANY simple edge orientation `src dst : E → V`
(no self-loops, no parallel edges) whose undirected edge set is `G : SimpleGraph V`, the weighted
Laplacian $A^\top C A$ equals `G.weightedLapMatrix w`. -/
theorem busSusceptanceMatrix_eq_weightedLapMatrix {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : SimpleGraph V)
    (src dst : E → V) (hne : ∀ e : E, src e ≠ dst e)
    (hinj : Function.Injective (fun e : E ↦ s(src e, dst e)))
    (hadj : ∀ i j : V, G.Adj i j ↔ ∃ e : E, s(src e, dst e) = s(i, j))
    (w : Sym2 V → ℝ) :
    (networkIncidenceMatrix src dst)ᵀ *
        weightMatrix (fun e : E ↦ w s(src e, dst e)) * networkIncidenceMatrix src dst =
      G.weightedLapMatrix w := by
  classical
  have hsum : ∀ i j : V,
      ((networkIncidenceMatrix src dst)ᵀ *
        weightMatrix (fun e : E ↦ w s(src e, dst e)) * networkIncidenceMatrix src dst) i j =
      ∑ e : E, w s(src e, dst e) *
        (networkIncidenceMatrix src dst e i * networkIncidenceMatrix src dst e j) := by
    intro i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [transpose_apply, weightMatrix_def, Matrix.diagonal_mul]
    ring
  have hprod_ne : ∀ (e : E) {i j : V}, i ≠ j →
      networkIncidenceMatrix src dst e i * networkIncidenceMatrix src dst e j =
        if s(src e, dst e) = s(i, j) then -1 else 0 := by
    intro e i j hij
    by_cases h : s(src e, dst e) = s(i, j)
    · simp only [h, ↓reduceIte]
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2, networkIncidenceMatrix_apply_src (hne e),
          networkIncidenceMatrix_apply_dst (hne e)]
        ring
      · rw [← h1, ← h2, networkIncidenceMatrix_apply_dst (hne e),
          networkIncidenceMatrix_apply_src (hne e)]
        ring
    · simp only [h, ↓reduceIte, networkIncidenceMatrix_apply]
      rw [Sym2.eq_iff] at h
      push Not at h
      by_cases hi1 : i = src e
      · have hj2 : j ≠ dst e := fun h' ↦ (h.1 hi1.symm) h'.symm
        have hj1 : j ≠ src e := fun h' ↦ hij (hi1.trans h'.symm)
        simp [hi1, hj1, hj2]
      · by_cases hi2 : i = dst e
        · have hj1 : j ≠ src e := fun h' ↦ (h.2 h'.symm) hi2.symm
          have hj2 : j ≠ dst e := fun h' ↦ hij (hi2.trans h'.symm)
          simp [hi2, (hne e).symm, hj1, hj2]
        · simp [hi1, hi2]
  have hrow0 : ∀ i : V,
      ∑ j : V, ((networkIncidenceMatrix src dst)ᵀ *
        weightMatrix (fun e : E ↦ w s(src e, dst e)) * networkIncidenceMatrix src dst) i j = 0 := by
    intro i
    have hones := congr_fun
      (show ((networkIncidenceMatrix src dst)ᵀ *
          weightMatrix (fun e : E ↦ w s(src e, dst e)) * networkIncidenceMatrix src dst) *ᵥ
            (fun _ : V ↦ (1 : ℝ)) = 0 by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
          networkIncidenceMatrix_mulVec_ones, mulVec_zero, mulVec_zero]) i
    simpa [mulVec, dotProduct] using hones
  have hoff : ∀ {i j : V}, i ≠ j →
      ((networkIncidenceMatrix src dst)ᵀ *
        weightMatrix (fun e : E ↦ w s(src e, dst e)) * networkIncidenceMatrix src dst) i j =
      G.weightedLapMatrix w i j := by
    intro i j hij
    rw [hsum, G.weightedLapMatrix_apply_of_ne w hij]
    by_cases hG : G.Adj i j
    · simp only [hG, ↓reduceIte]
      rcases (hadj i j).mp hG with ⟨e₀, he₀⟩
      rw [sum_eq_single e₀]
      · rw [hprod_ne e₀ hij]; simp [he₀]
      · intro e _ he
        have hne_s : s(src e, dst e) ≠ s(i, j) := fun h' ↦ he (hinj (h'.trans he₀.symm))
        rw [hprod_ne e hij]; simp [hne_s]
      · simp
    · simp only [hG, ↓reduceIte]
      refine sum_eq_zero fun e _ ↦ ?_
      have hne_s : s(src e, dst e) ≠ s(i, j) := fun h' ↦ hG ((hadj i j).mpr ⟨e, h'⟩)
      rw [hprod_ne e hij]; simp [hne_s]
  ext i j
  by_cases hij : i = j
  · subst hij
    have h0 := hrow0 i
    rw [← add_sum_erase _ _ (mem_univ i)] at h0
    have hsum_off : ∑ k ∈ univ.erase i,
        ((networkIncidenceMatrix src dst)ᵀ *
          weightMatrix (fun e : E ↦ w s(src e, dst e)) * networkIncidenceMatrix src dst) i k =
        -∑ k ∈ G.neighborFinset i, w s(i, k) := by
      have h1 : ∑ k ∈ univ.erase i,
          ((networkIncidenceMatrix src dst)ᵀ *
            weightMatrix (fun e : E ↦ w s(src e, dst e)) * networkIncidenceMatrix src dst) i k =
          ∑ k ∈ univ.erase i, G.weightedLapMatrix w i k :=
        sum_congr rfl fun k hk ↦ hoff (ne_of_mem_erase hk).symm
      rw [h1]
      have h2 : ∑ k ∈ univ.erase i, G.weightedLapMatrix w i k =
          ∑ k ∈ univ.erase i, if G.Adj i k then -w s(i, k) else 0 :=
        sum_congr rfl fun k hk ↦ G.weightedLapMatrix_apply_of_ne w (ne_of_mem_erase hk).symm
      rw [h2, ← sum_filter, ← sum_neg_distrib]
      refine sum_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h) (fun k hk ↦ ?_)
        (fun _ _ ↦ rfl)
      · exact (mem_neighborFinset G i k).mpr (mem_filter.mp hk).2
      · have hkadj : G.Adj i k := (mem_neighborFinset G i k).mp hk
        exact ⟨k, mem_filter.mpr ⟨mem_erase.mpr ⟨(G.ne_of_adj hkadj).symm, mem_univ k⟩, hkadj⟩,
          rfl⟩
    rw [G.weightedLapMatrix_apply_self]
    linarith
  · exact hoff hij

/-- Full entrywise characterization of the weighted symmetric Laplacian (Equation (2), line 374):
$$L_{i,j} = \begin{cases} -l_{i,j} & \text{if } i \neq j \\
\sum_{k \neq i} l_{i,k} & \text{if } i = j. \end{cases}$$ -/
theorem weightedLapMatrix_apply_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (i j : V) :
    G.weightedLapMatrix w i j =
      if i = j then ∑ k ∈ univ.erase i, edgeWeight G w i k else -edgeWeight G w i j := by
  split_ifs with hij
  · subst hij
    rw [G.weightedLapMatrix_apply_self]
    simp only [edgeWeight_def, ← sum_filter]
    refine sum_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h) (fun k hk ↦ ?_)
      (fun _ _ ↦ rfl)
    · have hkadj : G.Adj i k := (mem_neighborFinset G i k).mp hk
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨(G.ne_of_adj hkadj).symm, mem_univ k⟩, hkadj⟩
    · exact ⟨k, (mem_neighborFinset G i k).mpr (mem_filter.mp hk).2, rfl⟩
  · rw [G.weightedLapMatrix_apply_of_ne w hij, edgeWeight_def]
    split_ifs <;> ring

/-- Symmetry of the weighted Laplacian matrix $L = L^\top$ (Section II-A, line 369). -/
@[simp]
theorem isSymm_weightedLapMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    (G.weightedLapMatrix w).IsSymm := by
  classical
  ext i j
  rw [transpose_apply, weightedLapMatrix_apply_eq, weightedLapMatrix_apply_eq]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, edgeWeight_symm]

/-- Action of the weighted Laplacian on a potential vector $u : V \to \mathbb{R}$:
$(L u)_i = \sum_{k \neq i} l_{i,k} (u_i - u_k)$. -/
theorem weightedLapMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (u : V → ℝ) (i : V) :
    (G.weightedLapMatrix w *ᵥ u) i = ∑ k ∈ univ.erase i, edgeWeight G w i k * (u i - u k) := by
  simp only [mulVec, dotProduct]
  rw [← add_sum_erase _ _ (mem_univ i), weightedLapMatrix_apply_eq G w i i]
  simp only [↓reduceIte]
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hik : i ≠ k := (ne_of_mem_erase hk).symm
  rw [weightedLapMatrix_apply_eq G w i k, ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
  ring

/-- The constant all-ones vector lies in the kernel of the weighted Laplacian:
$L \mathbf{1} = 0$. -/
@[simp]
theorem weightedLapMatrix_mulVec_ones {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    G.weightedLapMatrix w *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
  classical
  ext i
  simp [weightedLapMatrix_mulVec_apply]

/-- Dirichlet energy identity for `G.weightedLapMatrix w`:
$u^\top L u = \sum_{e \in E(G)} w(e) (u(\mathrm{dst}(e)) - u(\mathrm{src}(e)))^2$. -/
theorem dotProduct_weightedLapMatrix_mulVec {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : Sym2 V → ℝ) (u : V → ℝ) :
    u ⬝ᵥ (G.weightedLapMatrix w *ᵥ u) =
      ∑ e : G.edgeFinset, w e.1 * (u (edgeDst e.1) - u (edgeSrc e.1)) ^ 2 := by
  classical
  rw [G.weightedLapMatrix_eq_edgeIncidence_mul w, Matrix.mul_assoc, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec]
  simp only [dotProduct, mulVec_diagonal, G.edgeIncidenceMatrix_def,
    directedIncidenceMatrix_transpose_mulVec_apply]
  refine sum_congr rfl fun e _ ↦ by ring

/-- When all edge weights are nonnegative, the weighted Laplacian $L = A^\top C A$ is positive
semidefinite. -/
theorem posSemidef_weightedLapMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    (G.weightedLapMatrix w).PosSemidef := by
  classical
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun u ↦ ?_)
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, isSymm_weightedLapMatrix G w]
  · rw [star_trivial, dotProduct_weightedLapMatrix_mulVec G w u]
    exact sum_nonneg fun e _ ↦ mul_nonneg (hw e.1 (G.mem_edgeFinset.mp e.2)) (sq_nonneg _)

/-- When all edge weights equal `1`, `G.weightedLapMatrix (fun _ ↦ 1)` coincides with Mathlib's
unweighted graph Laplacian `G.lapMatrix ℝ`. -/
theorem weightedLapMatrix_ones_eq_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.weightedLapMatrix (fun _ ↦ (1 : ℝ)) = G.lapMatrix ℝ := by
  ext i j
  have h1 : (G.weightedLapMatrix (fun _ ↦ (1 : ℝ)) *ᵥ Pi.single j 1) i =
      G.weightedLapMatrix (fun _ ↦ (1 : ℝ)) i j := by
    rw [Matrix.mulVec_single_one]; rfl
  have h2 : (G.lapMatrix ℝ *ᵥ Pi.single j 1) i = G.lapMatrix ℝ i j := by
    rw [Matrix.mulVec_single_one]; rfl
  rw [← h1, ← h2, weightedLapMatrix_mulVec_apply, SimpleGraph.lapMatrix_mulVec_apply']
  simp only [edgeWeight_def, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine sum_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h) (fun k hk ↦ ?_)
    (fun _ _ ↦ rfl)
  · exact (mem_neighborFinset G i k).mpr (mem_filter.mp hk).2
  · have hkadj : G.Adj i k := (mem_neighborFinset G i k).mp hk
    exact ⟨k, mem_filter.mpr ⟨mem_erase.mpr ⟨(G.ne_of_adj hkadj).symm, mem_univ k⟩, hkadj⟩, rfl⟩

/-- For strictly positive edge weights $w(e) > 0$ and distinct nodes $i \neq j$, the off-diagonal
Laplacian entry $L_{i,j}$ is nonzero if and only if `G.Adj i j` (Section II-A, line 376). -/
theorem weightedLapMatrix_ne_zero_iff_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hij : i ≠ j) :
    G.weightedLapMatrix w i j ≠ 0 ↔ G.Adj i j := by
  classical
  rw [G.weightedLapMatrix_apply_of_ne w hij]
  by_cases h : G.Adj i j
  · simp [h, (hw s(i, j) h).ne']
  · simp [h]

/-! ### 4. Edge Changes Identification Setup and Edge Removals (Section II-B) -/

/-- The Laplacian difference matrix $\Delta L = L_1 - L_0$ between the post-change Laplacian $L_1$
and the pre-change reference Laplacian $L_0$ (Section II-B, line 402). -/
def laplacianDiff {V : Type*} (L₀ L₁ : Matrix V V ℝ) : Matrix V V ℝ :=
  L₁ - L₀

theorem laplacianDiff_def {V : Type*} (L₀ L₁ : Matrix V V ℝ) :
    laplacianDiff L₀ L₁ = L₁ - L₀ := by rfl

@[simp]
theorem add_laplacianDiff {V : Type*} (L₀ L₁ : Matrix V V ℝ) :
    L₀ + laplacianDiff L₀ L₁ = L₁ := by
  rw [laplacianDiff_def]
  exact add_sub_cancel L₀ L₁

theorem isSymm_laplacianDiff {V : Type*} {L₀ L₁ : Matrix V V ℝ}
    (h₀ : L₀.IsSymm) (h₁ : L₁.IsSymm) : (laplacianDiff L₀ L₁).IsSymm := by
  rw [laplacianDiff_def]
  exact h₁.sub h₀

/-- Post-change equilibrium Equation (3) (`\label{eq: Laplacian equation after change}`, line 404):
$f(t) = L_1 u(t) = (L_0 + \Delta L) u(t)$. -/
theorem postChange_equilibrium_eq {V : Type*} [Fintype V] (L₀ L₁ : Matrix V V ℝ) (u : V → ℝ) :
    L₁ *ᵥ u = (L₀ + laplacianDiff L₀ L₁) *ᵥ u := by
  rw [add_laplacianDiff]

/-- Pointwise post-change error-in-variables equilibrium relation (Section II-B, lines 404–408):
given $f = L_1 u$ with noisy observations $\tilde{u} = u - \Delta u$ and $\tilde{f} = f - \Delta f$,
$\tilde{f} + \Delta f = (L_0 + \Delta L)(\tilde{u} + \Delta u)$. -/
theorem noisy_postChange_equilibrium_eq {V : Type*} [Fintype V]
    {L₀ L₁ : Matrix V V ℝ} {u f deltaU deltaF : V → ℝ}
    (heq : f = L₁ *ᵥ u) :
    (f - deltaF) + deltaF = (L₀ + laplacianDiff L₀ L₁) *ᵥ ((u - deltaU) + deltaU) := by
  rw [sub_add_cancel, sub_add_cancel, add_laplacianDiff, heq]

/-- When a set of edges `R ⊆ G.edgeFinset` is removed from `G : SimpleGraph V` (yielding Mathlib's
`G.deleteEdges R`), the Laplacian change $\Delta L = L_1 - L_0$ equals minus the weighted Laplacian
of the removed subgraph `SimpleGraph.fromEdgeSet (R : Set (Sym2 V))`. -/
theorem laplacianDiff_deleteEdges_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    {R : Finset (Sym2 V)} (hR : R ⊆ G.edgeFinset) :
    laplacianDiff (G.weightedLapMatrix w)
        ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w) =
      -(SimpleGraph.fromEdgeSet (R : Set (Sym2 V))).weightedLapMatrix w := by
  classical
  have hmem_nodiag : ∀ {i j : V}, s(i, j) ∈ R → i ≠ j := by
    intro i j hij
    exact G.ne_of_adj (G.mem_edgeFinset.mp (hR hij))
  have hadj_del : ∀ i j : V, (G.deleteEdges (R : Set (Sym2 V))).Adj i j ↔
      G.Adj i j ∧ s(i, j) ∉ R := by
    intro i j
    simp [SimpleGraph.deleteEdges_adj]
  have hadj_rem : ∀ i j : V, (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))).Adj i j ↔
      s(i, j) ∈ R := by
    intro i j
    simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hmem_nodiag h⟩⟩
  have hedge_split : ∀ i j : V,
      edgeWeight (G.deleteEdges (R : Set (Sym2 V))) w i j - edgeWeight G w i j =
        -edgeWeight (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))) w i j := by
    intro i j
    simp only [edgeWeight_def, hadj_del, hadj_rem]
    by_cases hG : G.Adj i j
    · by_cases hmem : s(i, j) ∈ R <;> simp [hG, hmem]
    · have hnot : s(i, j) ∉ R := fun hm ↦ hG (G.mem_edgeFinset.mp (hR hm))
      simp [hG, hnot]
  ext i j
  rw [laplacianDiff_def, Matrix.sub_apply, Matrix.neg_apply,
    weightedLapMatrix_apply_eq, weightedLapMatrix_apply_eq, weightedLapMatrix_apply_eq]
  split_ifs with hij
  · rw [← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ ↦ hedge_split i k
  · linarith [hedge_split i j]

/-- Off-diagonal entry of $\Delta L = L_1 - L_0$ under removal of `R ⊆ G.edgeFinset`:
for $i \neq j$, $(\Delta L)_{i,j} = w(s(i, j))$ if $s(i, j) \in R$, and $0$ otherwise. -/
theorem laplacianDiff_deleteEdges_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    {R : Finset (Sym2 V)} (hR : R ⊆ G.edgeFinset) {i j : V} (hij : i ≠ j) :
    laplacianDiff (G.weightedLapMatrix w)
        ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w) i j =
      if s(i, j) ∈ R then w s(i, j) else 0 := by
  classical
  rw [laplacianDiff_deleteEdges_eq G w hR, Matrix.neg_apply,
    SimpleGraph.weightedLapMatrix_apply_of_ne _ w hij]
  by_cases hm : s(i, j) ∈ R
  · simp [SimpleGraph.fromEdgeSet_adj, hm, hij]
  · simp [SimpleGraph.fromEdgeSet_adj, hm]

/-- Diagonal entry of $\Delta L = L_1 - L_0$ under removal of `R ⊆ G.edgeFinset`:
$(\Delta L)_{i,i} = -\sum_{k \neq i, s(i, k) \in R} w(s(i, k))$. -/
theorem laplacianDiff_deleteEdges_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    {R : Finset (Sym2 V)} (hR : R ⊆ G.edgeFinset) (i : V) :
    laplacianDiff (G.weightedLapMatrix w)
        ((G.deleteEdges (R : Set (Sym2 V))).weightedLapMatrix w) i i =
      -∑ k ∈ univ.erase i, if s(i, k) ∈ R then w s(i, k) else 0 := by
  classical
  rw [laplacianDiff_deleteEdges_eq G w hR, Matrix.neg_apply,
    weightedLapMatrix_apply_eq]
  simp only [↓reduceIte]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have hik : i ≠ k := (ne_of_mem_erase hk).symm
  by_cases hm : s(i, k) ∈ R
  · simp [edgeWeight_def, SimpleGraph.fromEdgeSet_adj, hm, hik]
  · simp [edgeWeight_def, SimpleGraph.fromEdgeSet_adj, hm]

end Papers.arxiv_2409_08304
