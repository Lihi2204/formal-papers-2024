module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón-Kojakhmetov, Christian Kuehn, "Networks of Pendula with
Diffusive Interactions", arXiv:2408.02352 (v1), https://arxiv.org/abs/2408.02352. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.02352/README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2408_02352.System

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Complete Synchrony Spectrum and Origin Bifurcations of Coupled Pendula

Formalization of the complete synchrony invariant subspace, weighted graph Laplacians, the exact
Fréchet derivative (Jacobian matrix) of the coupled-pendula vector field, the synchronous spectrum
formula, absence of Hamiltonian--Hopf bifurcations, and bifurcations of the equilibrium at the
origin from Section 3 (`sections/general_theory.tex`, lines 197--304) and Section 5.1 of Bonetto,
Jardón-Kojakhmetov, and Kuehn, *Networks of Pendula with Diffusive Interactions*
(`arXiv:2408.02352v1`).

## Main declarations

- **Complete synchrony subspace and simple-pendulum reduction**:
  - `Papers.arxiv_2408_02352.synchronySubspace`, `Papers.arxiv_2408_02352.synchronyState`,
    `Papers.arxiv_2408_02352.vectorField_synchronyState`,
    `Papers.arxiv_2408_02352.mapsTo_vectorField_synchronySubspace`.
- **Weighted Laplacians and Jacobian matrix**:
  - `Papers.arxiv_2408_02352.weightedLapMatrix`,
    `Papers.arxiv_2408_02352.weightedLapMatrix_mulVec_apply`,
    `Papers.arxiv_2408_02352.weightedLapMatrix_const`,
    `Papers.arxiv_2408_02352.jacobianMatrix`,
    `Papers.arxiv_2408_02352.hasFDerivAt_vectorField_eq_jacobianMatrix`,
    `Papers.arxiv_2408_02352.fderiv_vectorField_conj_eq_jacobianMatrix`,
    `Papers.arxiv_2408_02352.jacobianMatrix_synchronyState`.
- **Synchronous characteristic polynomial and spectrum**:
  - `Papers.arxiv_2408_02352.charpoly_real_jacobianMatrix_synchronyState`,
    `Papers.arxiv_2408_02352.charpoly_jacobianMatrix_synchronyState`,
    `Papers.arxiv_2408_02352.mem_spectrum_jacobianMatrix_synchronyState_iff`,
    `Papers.arxiv_2408_02352.hasEigenvalue_jacobianMatrix_synchronyState_iff`,
    `Papers.arxiv_2408_02352.jacobianMatrix_synchronyState_purely_real_or_imag`,
    `Papers.arxiv_2408_02352.mem_spectrum_jacobianMatrix_synchronyState_of_sq_eq_neg_cos`,
    `Papers.arxiv_2408_02352.mem_spectrum_jacobianMatrix_origin_iff`,
    `Papers.arxiv_2408_02352.I_mem_spectrum_jacobianMatrix_origin`,
    `Papers.arxiv_2408_02352.neg_I_mem_spectrum_jacobianMatrix_origin`.
- **Origin bifurcations and center-subspace structure**:
  - `Papers.arxiv_2408_02352.originEigSq`, `Papers.arxiv_2408_02352.modeSubspace`,
    `Papers.arxiv_2408_02352.jacobianMatrix_origin_mulVec_sumElim`,
    `Papers.arxiv_2408_02352.zero_eigenspace_critKappa_c10`,
    `Papers.arxiv_2408_02352.zero_eigenspace_critKappa_c01`,
    `Papers.arxiv_2408_02352.origin_eigenvalue_sq_sign_change_c10`,
    `Papers.arxiv_2408_02352.origin_eigenvalue_sq_sign_change_c01`,
    `Papers.arxiv_2408_02352.degenerate_c10_eq_c01_no_sign_change`,
    `Papers.arxiv_2408_02352.degenerate_c10_eq_c01_completeGraph_two`,
    `Papers.arxiv_2408_02352.jacobianMatrix_origin_mulVec_diag_ne_zero`,
    `Papers.arxiv_2408_02352.complete_two_antiSynchrony_transversal_eigenvalues`.

## Source correspondence

From `sections/general_theory.tex`:
- Synchrony invariance (line 197): `synchronySubspace`, `synchronyState`,
  `vectorField_synchronyState`, `mapsTo_vectorField_synchronySubspace`.
- Weighted Laplacians and Jacobian matrix (lines 208--248): `weightedLapMatrix`,
  `jacobianMatrix`, `hasFDerivAt_vectorField_eq_jacobianMatrix`, `jacobianMatrix_synchronyState`.
- Proposition 4 (`\label{prop:synch_eig}`, `\label{eq:eig}`, lines 199--271):
  `charpoly_jacobianMatrix_synchronyState`, `mem_spectrum_jacobianMatrix_synchronyState_iff`,
  `jacobianMatrix_synchronyState_purely_real_or_imag`.
- Remark 3 (`\label{eq:eig_simp}`, `\label{eq:eig_or}`, lines 273--285):
  `mem_spectrum_jacobianMatrix_synchronyState_of_sq_eq_neg_cos`,
  `mem_spectrum_jacobianMatrix_origin_iff`, `I_mem_spectrum_jacobianMatrix_origin`,
  `neg_I_mem_spectrum_jacobianMatrix_origin`.
- Lemma 2 (`\label{lm:bif_origin}`, `\label{eq:crit_origin}`, lines 291--299):
  `zero_eigenspace_critKappa_c10`, `zero_eigenspace_critKappa_c01`,
  `origin_eigenvalue_sq_sign_change_c10`, `origin_eigenvalue_sq_sign_change_c01`.

From `sections/simulations.tex` (Section 5.1, line 64):
- Two-node complete graph $K_2$ transversal spectrum:
  `complete_two_antiSynchrony_transversal_eigenvalues`.
-/

@[expose] public section

namespace Papers.arxiv_2408_02352

open Finset Matrix Polynomial SimpleGraph

/-! ### Complete synchrony subspace $\mathcal{S}$ -/

section SynchronySubspace

/-- The complete synchrony subspace
$\mathcal{S} = \{(q, p) \mid \forall i, j,\; q_i = q_j \text{ and } p_i = p_j\}$ of phase space. -/
def synchronySubspace (V : Type*) : Submodule ℝ ((V → ℝ) × (V → ℝ)) where
  carrier := {z | (∀ i j : V, z.1 i = z.1 j) ∧ (∀ i j : V, z.2 i = z.2 j)}
  add_mem' hx hy := ⟨fun i j ↦ by simp [hx.1 i j, hy.1 i j],
    fun i j ↦ by simp [hx.2 i j, hy.2 i j]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  smul_mem' c _ hx := ⟨fun i j ↦ by simp [hx.1 i j], fun i j ↦ by simp [hx.2 i j]⟩

@[simp]
theorem mem_synchronySubspace_iff {V : Type*} {z : (V → ℝ) × (V → ℝ)} :
    z ∈ synchronySubspace V ↔ (∀ i j : V, z.1 i = z.1 j) ∧ (∀ i j : V, z.2 i = z.2 j) :=
  Iff.rfl

/-- The spatially uniform synchronous phase-space state $(q^{\mathrm{synch}} \mathbf{1},
p^{\mathrm{synch}} \mathbf{1})$. -/
def synchronyState {V : Type*} (qs ps : ℝ) : (V → ℝ) × (V → ℝ) :=
  (fun _ ↦ qs, fun _ ↦ ps)

/-- Definitional unfolding of `Papers.arxiv_2408_02352.synchronyState`. -/
lemma synchronyState_def {V : Type*} (qs ps : ℝ) :
    synchronyState (V := V) qs ps = (fun _ ↦ qs, fun _ ↦ ps) := rfl

@[simp]
lemma synchronyState_fst {V : Type*} (qs ps : ℝ) (i : V) :
    (synchronyState qs ps).1 i = qs := rfl

@[simp]
lemma synchronyState_snd {V : Type*} (qs ps : ℝ) (i : V) :
    (synchronyState qs ps).2 i = ps := rfl

@[simp]
lemma synchronyState_zero_zero (V : Type*) :
    synchronyState (V := V) 0 0 = 0 := rfl

/-- Every uniform synchronous state `synchronyState qs ps` lies in `synchronySubspace V`. -/
theorem synchronyState_mem_synchronySubspace {V : Type*} (qs ps : ℝ) :
    synchronyState (V := V) qs ps ∈ synchronySubspace V :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- On a nonempty vertex set, a phase-space point lies in `synchronySubspace V` if and only if it
is of the form `synchronyState qs ps`. -/
theorem mem_synchronySubspace_iff_exists_synchronyState {V : Type*} [Nonempty V]
    {z : (V → ℝ) × (V → ℝ)} :
    z ∈ synchronySubspace V ↔ ∃ qs ps : ℝ, z = synchronyState qs ps := by
  constructor
  · intro hz
    obtain ⟨i₀⟩ := ‹Nonempty V›
    refine ⟨z.1 i₀, z.2 i₀, ?_⟩
    ext i
    · exact hz.1 i i₀
    · exact hz.2 i i₀
  · rintro ⟨qs, ps, rfl⟩
    exact synchronyState_mem_synchronySubspace qs ps

/-- On any synchronous state `(qs, ps)`, all diffusive coupling terms vanish and the coupled
equations of motion reduce to those of a single uncoupled simple pendulum
$(\dot{q}, \dot{p}) = (p, -\sin q)$, independent of $\kappa$, $G$, and $\Gamma$. -/
theorem vectorField_synchronyState {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (κ qs ps : ℝ) :
    vectorField Γ G κ (synchronyState qs ps) = synchronyState ps (-Real.sin qs) := by
  ext i
  · simp [vectorFieldQ_def]
  · simp [vectorFieldP_def]

/-- The complete synchrony subspace $\mathcal{S}$ is invariant under the coupled-pendula
Hamiltonian vector field for every graph $\Gamma$, interaction $G$, and coupling $\kappa$. -/
theorem mapsTo_vectorField_synchronySubspace {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (κ : ℝ) :
    Set.MapsTo (vectorField Γ G κ) (synchronySubspace V) (synchronySubspace V) := by
  intro z hz
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
  · obtain ⟨qs, ps, rfl⟩ := mem_synchronySubspace_iff_exists_synchronyState.mp hz
    rw [vectorField_synchronyState]
    exact synchronyState_mem_synchronySubspace ps (-Real.sin qs)

end SynchronySubspace

/-! ### Weighted Laplacians and exact Jacobian matrix -/

private lemma hasFDerivAt_partialX_pair (G : DiffusiveInteraction) (x y : ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ G.partialX w.1 w.2)
      (G.partialXX x y • ContinuousLinearMap.fst ℝ ℝ ℝ +
        G.partialXY x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have hd := G.contDiff_partialX.differentiable (by simp)
  have h1 : fderiv ℝ (fun w : ℝ × ℝ ↦ G.partialX w.1 w.2) (x, y) (1, 0) = G.partialXX x y := by
    have hp : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) x :=
      HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x y)
    exact (hd.differentiableAt.hasFDerivAt.comp_hasDerivAt x hp).deriv.symm.trans
      (G.partialXX_def x y).symm
  have h2 : fderiv ℝ (fun w : ℝ × ℝ ↦ G.partialX w.1 w.2) (x, y) (0, 1) = G.partialXY x y := by
    have hp : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) y :=
      HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id' y)
    exact (hd.differentiableAt.hasFDerivAt.comp_hasDerivAt y hp).deriv.symm.trans
      (G.partialXY_def x y).symm
  convert (hd.differentiableAt (x := (x, y))).hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  have huv : (u, v) = u • (1, 0) + v • (0, 1) := by ext <;> simp
  conv_rhs => rw [huv]
  rw [map_add, map_smul, map_smul, h1, h2]
  simp [smul_eq_mul, mul_comm]

private lemma hasFDerivAt_partialY_pair (G : DiffusiveInteraction) (x y : ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ G.partialY w.1 w.2)
      (G.partialXY x y • ContinuousLinearMap.fst ℝ ℝ ℝ +
        G.partialYY x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have hd := G.contDiff_partialY.differentiable (by simp)
  have h1 : fderiv ℝ (fun w : ℝ × ℝ ↦ G.partialY w.1 w.2) (x, y) (1, 0) = G.partialXY x y := by
    have hp : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) x :=
      HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x y)
    exact (hd.differentiableAt.hasFDerivAt.comp_hasDerivAt x hp).deriv.symm.trans
      ((G.partialYX_def x y).symm.trans (G.partialXY_eq_partialYX x y).symm)
  have h2 : fderiv ℝ (fun w : ℝ × ℝ ↦ G.partialY w.1 w.2) (x, y) (0, 1) = G.partialYY x y := by
    have hp : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) y :=
      HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id' y)
    exact (hd.differentiableAt.hasFDerivAt.comp_hasDerivAt y hp).deriv.symm.trans
      (G.partialYY_def x y).symm
  convert (hd.differentiableAt (x := (x, y))).hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  have huv : (u, v) = u • (1, 0) + v • (0, 1) := by ext <;> simp
  conv_rhs => rw [huv]
  rw [map_add, map_smul, map_smul, h1, h2]
  simp [smul_eq_mul, mul_comm]

private lemma hasFDerivAt_adj_sum {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] {F F₁ F₂ : ℝ → ℝ → ℝ}
    (hF : ∀ x y : ℝ, HasFDerivAt (fun w : ℝ × ℝ ↦ F w.1 w.2)
      (F₁ x y • ContinuousLinearMap.fst ℝ ℝ ℝ + F₂ x y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y))
    (z : (V → ℝ) × (V → ℝ)) (i : V) :
    let qProj : V → ((V → ℝ) × (V → ℝ)) →L[ℝ] ℝ := fun k ↦
      (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (V → ℝ) (V → ℝ))
    let pProj : V → ((V → ℝ) × (V → ℝ)) →L[ℝ] ℝ := fun k ↦
      (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (V → ℝ) (V → ℝ))
    HasFDerivAt
      (fun w : (V → ℝ) × (V → ℝ) ↦
        ∑ j : V, if Γ.Adj i j then F (w.1 i - w.1 j) (w.2 i - w.2 j) else 0)
      (∑ j : V, if Γ.Adj i j then
        F₁ (z.1 i - z.1 j) (z.2 i - z.2 j) • (qProj i - qProj j) +
        F₂ (z.1 i - z.1 j) (z.2 i - z.2 j) • (pProj i - pProj j) else 0) z := by
  intro qProj pProj
  have hterm : ∀ j : V, HasFDerivAt
      (fun w : (V → ℝ) × (V → ℝ) ↦
        if Γ.Adj i j then F (w.1 i - w.1 j) (w.2 i - w.2 j) else 0)
      (if Γ.Adj i j then
        F₁ (z.1 i - z.1 j) (z.2 i - z.2 j) • (qProj i - qProj j) +
        F₂ (z.1 i - z.1 j) (z.2 i - z.2 j) • (pProj i - pProj j) else 0) z := by
    intro j
    by_cases hij : Γ.Adj i j
    · simp only [hij, ↓reduceIte]
      have hdiff : HasFDerivAt (fun w : (V → ℝ) × (V → ℝ) ↦ (w.1 i - w.1 j, w.2 i - w.2 j))
          ((qProj i - qProj j).prod (pProj i - pProj j)) z :=
        ((qProj i).hasFDerivAt.sub (qProj j).hasFDerivAt).prodMk
          ((pProj i).hasFDerivAt.sub (pProj j).hasFDerivAt)
      refine ((hF (z.1 i - z.1 j) (z.2 i - z.2 j)).comp z hdiff).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨dq, dp⟩
      simp
    · simp only [hij, ↓reduceIte]
      exact hasFDerivAt_const 0 z
  have hfn : (fun w : (V → ℝ) × (V → ℝ) ↦
      ∑ j : V, if Γ.Adj i j then F (w.1 i - w.1 j) (w.2 i - w.2 j) else 0) =
      ∑ j ∈ Finset.univ, fun w : (V → ℝ) × (V → ℝ) ↦
        if Γ.Adj i j then F (w.1 i - w.1 j) (w.2 i - w.2 j) else 0 := by
    ext w; simp
  rw [hfn]
  exact HasFDerivAt.sum fun j _ ↦ hterm j

section Jacobian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted graph Laplacian matrix $L^{(w)}$ on a finite simple graph $\Gamma$ with edge weights
$w : V \to V \to \mathbb{R}$: diagonal entries $\sum_{k \in N(i)} w_{ik}$ and off-diagonal entries
$-w_{ij}$ for adjacent vertices ($0$ otherwise). -/
def weightedLapMatrix (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ k ∈ Γ.neighborFinset i, w i k
    else if Γ.Adj i j then -w i j else 0

/-- Definitional unfolding of `Papers.arxiv_2408_02352.weightedLapMatrix`. -/
lemma weightedLapMatrix_def (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (w : V → V → ℝ) :
    weightedLapMatrix Γ w = Matrix.of fun i j ↦
      if i = j then ∑ k ∈ Γ.neighborFinset i, w i k
      else if Γ.Adj i j then -w i j else 0 := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2408_02352.weightedLapMatrix`. -/
lemma weightedLapMatrix_apply (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (w : V → V → ℝ) (i j : V) :
    weightedLapMatrix Γ w i j =
      if i = j then ∑ k ∈ Γ.neighborFinset i, w i k
      else if Γ.Adj i j then -w i j else 0 := rfl

@[simp]
lemma weightedLapMatrix_apply_same (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (w : V → V → ℝ) (i : V) :
    weightedLapMatrix Γ w i i = ∑ k ∈ Γ.neighborFinset i, w i k := by
  simp [weightedLapMatrix_apply]

/-- Off-diagonal entry of `CoupledPendula.weightedLapMatrix`. -/
lemma weightedLapMatrix_apply_ne (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (w : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    weightedLapMatrix Γ w i j = if Γ.Adj i j then -w i j else 0 := by
  simp [weightedLapMatrix_apply, hij]

/-- Symmetric edge weights induce a symmetric weighted Laplacian matrix. -/
theorem isSymm_weightedLapMatrix (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {w : V → V → ℝ}
    (hw : ∀ i j, w i j = w j i) :
    (weightedLapMatrix Γ w).IsSymm := by
  ext i j
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [transpose_apply, weightedLapMatrix_apply_ne Γ w hij,
      weightedLapMatrix_apply_ne Γ w hji, Γ.adj_comm j i, hw j i]

/-- A constant weight $w_{ij} = c$ yields $c$ times the combinatorial graph Laplacian
$\Gamma.\mathrm{lapMatrix}\;\mathbb{R}$. -/
theorem weightedLapMatrix_const (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (c : ℝ) :
    weightedLapMatrix Γ (fun _ _ ↦ c) = c • Γ.lapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, mul_comm]
  · simp only [weightedLapMatrix_apply_ne Γ _ hij, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij,
      SimpleGraph.adjMatrix_apply, zero_sub, smul_eq_mul]
    split_ifs <;> ring

@[simp]
lemma weightedLapMatrix_zero (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    weightedLapMatrix Γ (fun _ _ ↦ 0) = 0 := by
  simpa using weightedLapMatrix_const Γ 0

/-- Action of `weightedLapMatrix Γ w` on a vector `v`:
$(L^{(w)} v)_i = \sum_{j : \Gamma.\mathrm{Adj}\;i\;j} w_{ij} (v_i - v_j)$. -/
theorem weightedLapMatrix_mulVec_apply (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (w : V → V → ℝ) (v : V → ℝ) (i : V) :
    (weightedLapMatrix Γ w *ᵥ v) i =
      ∑ j : V, if Γ.Adj i j then w i j * (v i - v j) else 0 := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    weightedLapMatrix_apply_same]
  have hdiag : (∑ k ∈ Γ.neighborFinset i, w i k) * v i =
      ∑ j : V, if Γ.Adj i j then w i j * v i else 0 := by
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [SimpleGraph.mem_neighborFinset]
  have hoff : (∑ j ∈ Finset.univ.erase i, weightedLapMatrix Γ w i j * v j) =
      ∑ j : V, if Γ.Adj i j then -(w i j * v j) else 0 := by
    rw [← Finset.add_sum_erase _ (fun j ↦ if Γ.Adj i j then -(w i j * v j) else 0)
      (Finset.mem_univ i)]
    simp only [SimpleGraph.irrefl, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [weightedLapMatrix_apply_ne Γ w (Ne.symm (Finset.mem_erase.mp hj).1)]
    split_ifs <;> ring
  rw [hdiag, hoff, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

/-- Exact $2|V| \times 2|V|$ block Jacobian matrix of `vectorField Γ G κ` at `z = (q, p)`,
indexed by `V ⊕ V`:
$$J(q, p) = \begin{pmatrix} \kappa L^{(11)} & I + \kappa L^{(02)} \\
-\mathrm{diag}(\cos q) - \kappa L^{(20)} & -\kappa L^{(11)} \end{pmatrix}.$$ -/
noncomputable def jacobianMatrix (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) :
    Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  let L11 := weightedLapMatrix Γ fun i j ↦ G.partialXY (z.1 i - z.1 j) (z.2 i - z.2 j)
  let L02 := weightedLapMatrix Γ fun i j ↦ G.partialYY (z.1 i - z.1 j) (z.2 i - z.2 j)
  let L20 := weightedLapMatrix Γ fun i j ↦ G.partialXX (z.1 i - z.1 j) (z.2 i - z.2 j)
  Matrix.fromBlocks (κ • L11) (1 + κ • L02)
    (-Matrix.diagonal (fun i ↦ Real.cos (z.1 i)) - κ • L20) (-κ • L11)

/-- Definitional unfolding of `Papers.arxiv_2408_02352.jacobianMatrix`. -/
lemma jacobianMatrix_def (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) :
    jacobianMatrix Γ G κ z =
      Matrix.fromBlocks
        (κ • weightedLapMatrix Γ fun i j ↦ G.partialXY (z.1 i - z.1 j) (z.2 i - z.2 j))
        (1 + κ • weightedLapMatrix Γ fun i j ↦ G.partialYY (z.1 i - z.1 j) (z.2 i - z.2 j))
        (-Matrix.diagonal (fun i ↦ Real.cos (z.1 i)) -
          κ • weightedLapMatrix Γ fun i j ↦ G.partialXX (z.1 i - z.1 j) (z.2 i - z.2 j))
        (-κ • weightedLapMatrix Γ fun i j ↦ G.partialXY (z.1 i - z.1 j) (z.2 i - z.2 j)) :=
  rfl

/-- The matrix `jacobianMatrix Γ G κ z` represents the exact Fréchet derivative of
`vectorField Γ G κ` at `z` under the canonical linear isomorphism
`((V → ℝ) × (V → ℝ)) ≃ₗ[ℝ] (V ⊕ V → ℝ)` given by
`(LinearEquiv.sumArrowLequivProdArrow V V ℝ ℝ).symm`. -/
theorem hasFDerivAt_vectorField_eq_jacobianMatrix (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) :
    HasFDerivAt (vectorField Γ G κ)
      (LinearMap.toContinuousLinearMap
        ((LinearEquiv.sumArrowLequivProdArrow V V ℝ ℝ).conj
          (Matrix.toLin' (jacobianMatrix Γ G κ z)))) z := by
  let qProj : V → ((V → ℝ) × (V → ℝ)) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (V → ℝ) (V → ℝ))
  let pProj : V → ((V → ℝ) × (V → ℝ)) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (V → ℝ) (V → ℝ))
  have hQ_i : ∀ i : V, HasFDerivAt (fun w ↦ vectorFieldQ Γ G κ w i)
      (pProj i + κ • ∑ j : V, if Γ.Adj i j then
        G.partialXY (z.1 i - z.1 j) (z.2 i - z.2 j) • (qProj i - qProj j) +
        G.partialYY (z.1 i - z.1 j) (z.2 i - z.2 j) • (pProj i - pProj j) else 0) z := by
    intro i
    have hfn : (fun w ↦ vectorFieldQ Γ G κ w i) =
        ⇑(pProj i) + κ • fun w : (V → ℝ) × (V → ℝ) ↦
          ∑ j : V, if Γ.Adj i j then G.partialY (w.1 i - w.1 j) (w.2 i - w.2 j) else 0 := by
      ext w; exact vectorFieldQ_def Γ G κ w i
    rw [hfn]
    exact (pProj i).hasFDerivAt.add
      ((hasFDerivAt_adj_sum Γ (hasFDerivAt_partialY_pair G) z i).const_smul κ)
  have hP_i : ∀ i : V, HasFDerivAt (fun w ↦ vectorFieldP Γ G κ w i)
      ((-Real.cos (z.1 i)) • qProj i - κ • ∑ j : V, if Γ.Adj i j then
        G.partialXX (z.1 i - z.1 j) (z.2 i - z.2 j) • (qProj i - qProj j) +
        G.partialXY (z.1 i - z.1 j) (z.2 i - z.2 j) • (pProj i - pProj j) else 0) z := by
    intro i
    have hsin : HasFDerivAt (fun w : (V → ℝ) × (V → ℝ) ↦ -Real.sin (w.1 i))
        ((-Real.cos (z.1 i)) • qProj i) z :=
      (((Real.hasDerivAt_sin (qProj i z)).comp_hasFDerivAt z (qProj i).hasFDerivAt).fun_neg
        ).congr_fderiv (neg_smul (Real.cos (z.1 i)) (qProj i)).symm
    have hfn : (fun w ↦ vectorFieldP Γ G κ w i) =
        (fun w : (V → ℝ) × (V → ℝ) ↦ -Real.sin (w.1 i)) -
          κ • fun w : (V → ℝ) × (V → ℝ) ↦
            ∑ j : V, if Γ.Adj i j then G.partialX (w.1 i - w.1 j) (w.2 i - w.2 j) else 0 := by
      ext w; exact vectorFieldP_def Γ G κ w i
    rw [hfn]
    exact hsin.sub ((hasFDerivAt_adj_sum Γ (hasFDerivAt_partialX_pair G) z i).const_smul κ)
  refine ((hasFDerivAt_pi.mpr hQ_i).prodMk (hasFDerivAt_pi.mpr hP_i)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dq, dp⟩
  have hsymm' : ((LinearEquiv.sumArrowLequivProdArrow V V ℝ ℝ).symm (dq, dp)) = Sum.elim dq dp := by
    ext (i | i) <;> rfl
  have hq_eval : ∀ k : V, qProj k (dq, dp) = dq k := fun _ ↦ rfl
  have hp_eval : ∀ k : V, pProj k (dq, dp) = dp k := fun _ ↦ rfl
  ext i
  · have hsplit :
        (∑ j : V, (if Γ.Adj i j then
            G.partialXY (z.1 i - z.1 j) (z.2 i - z.2 j) • (qProj i - qProj j) +
            G.partialYY (z.1 i - z.1 j) (z.2 i - z.2 j) • (pProj i - pProj j) else 0) (dq, dp)) =
        (∑ j : V, if Γ.Adj i j then
            G.partialXY (z.1 i - z.1 j) (z.2 i - z.2 j) * (dq i - dq j) else 0) +
        (∑ j : V, if Γ.Adj i j then
            G.partialYY (z.1 i - z.1 j) (z.2 i - z.2 j) * (dp i - dp j) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [hq_eval, hp_eval, smul_eq_mul]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.conj_apply, LinearMap.comp_apply,
      hsymm', Matrix.toLin'_apply, jacobianMatrix_def, Matrix.fromBlocks_mulVec,
      LinearEquiv.coe_coe, LinearEquiv.sumArrowLequivProdArrow_apply_fst, Sum.elim_inl,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, weightedLapMatrix_mulVec_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      sum_apply, hp_eval]
    rw [hsplit]
    simp only [smul_eq_mul]
    ring
  · have hsplit :
        (∑ j : V, (if Γ.Adj i j then
            G.partialXX (z.1 i - z.1 j) (z.2 i - z.2 j) • (qProj i - qProj j) +
            G.partialXY (z.1 i - z.1 j) (z.2 i - z.2 j) • (pProj i - pProj j) else 0) (dq, dp)) =
        (∑ j : V, if Γ.Adj i j then
            G.partialXX (z.1 i - z.1 j) (z.2 i - z.2 j) * (dq i - dq j) else 0) +
        (∑ j : V, if Γ.Adj i j then
            G.partialXY (z.1 i - z.1 j) (z.2 i - z.2 j) * (dp i - dp j) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [hq_eval, hp_eval, smul_eq_mul]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearEquiv.conj_apply, LinearMap.comp_apply,
      hsymm', Matrix.toLin'_apply, jacobianMatrix_def, Matrix.fromBlocks_mulVec,
      LinearEquiv.coe_coe, LinearEquiv.sumArrowLequivProdArrow_apply_snd, Sum.elim_inr,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Matrix.sub_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_diagonal, Matrix.smul_mulVec, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      weightedLapMatrix_mulVec_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, sub_apply, smul_apply, sum_apply, hq_eval]
    rw [hsplit]
    simp only [smul_eq_mul]
    ring

/-- Conjugating the Fréchet derivative `fderiv ℝ (vectorField Γ G κ) z` by the canonical linear
equivalence `((V → ℝ) × (V → ℝ)) ≃ₗ[ℝ] (V ⊕ V → ℝ)` yields
`Matrix.toLin' (jacobianMatrix Γ G κ z)`. -/
theorem fderiv_vectorField_conj_eq_jacobianMatrix (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ : ℝ) (z : (V → ℝ) × (V → ℝ)) :
    ((LinearEquiv.sumArrowLequivProdArrow V V ℝ ℝ).symm).conj
      (fderiv ℝ (vectorField Γ G κ) z).toLinearMap =
      Matrix.toLin' (jacobianMatrix Γ G κ z) := by
  ext v
  have hf := ContinuousLinearMap.ext_iff.mp
    (hasFDerivAt_vectorField_eq_jacobianMatrix Γ G κ z).fderiv
  simp [LinearEquiv.conj_apply, hf]

/-- Restriction of the Jacobian matrix to a synchronous state `synchronyState qs ps`:
$$J(q^{\mathrm{synch}}, p^{\mathrm{synch}}) =
\begin{pmatrix} 0 & I + 2\kappa c_{01} L \\ -\cos(q^{\mathrm{synch}}) I - 2\kappa c_{10} L & 0
\end{pmatrix}.$$ -/
theorem jacobianMatrix_synchronyState (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ qs ps : ℝ) :
    jacobianMatrix Γ G κ (synchronyState qs ps) =
      Matrix.fromBlocks 0 (1 + (2 * κ * G.c01) • Γ.lapMatrix ℝ)
        (-Real.cos qs • 1 - (2 * κ * G.c10) • Γ.lapMatrix ℝ) 0 := by
  rw [jacobianMatrix_def]
  simp only [synchronyState_fst, synchronyState_snd, sub_self, G.partialXY_zero_zero,
    weightedLapMatrix_zero, smul_zero, G.partialYY_zero_zero, G.partialXX_zero_zero,
    weightedLapMatrix_const, smul_smul]
  have hcos : -Matrix.diagonal (fun _ : V ↦ Real.cos qs) = -Real.cos qs • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hcos, show κ * (2 * G.c01) = 2 * κ * G.c01 by ring,
    show κ * (2 * G.c10) = 2 * κ * G.c10 by ring]

/-! ### Characteristic polynomial and spectrum of synchronous states -/

private def finTwoProdEquivSum (V : Type*) : Fin 2 × V ≃ V ⊕ V where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun s := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i)) s
  left_inv := by rintro ⟨a, i⟩; fin_cases a <;> rfl
  right_inv := by rintro (i | i) <;> rfl

private lemma charpoly_fromBlocks_zero_diagonal {R : Type*} [CommRing R] (d₁ d₂ : V → R) :
    (Matrix.fromBlocks (0 : Matrix V V R) (Matrix.diagonal d₁)
      (Matrix.diagonal d₂) (0 : Matrix V V R)).charpoly =
      ∏ i : V, (Polynomial.X ^ 2 - Polynomial.C (d₁ i * d₂ i)) := by
  let blk : V → Matrix (Fin 2) (Fin 2) R := fun i ↦
    Matrix.of fun a b ↦
      if a = 0 ∧ b = 1 then d₁ i else if a = 1 ∧ b = 0 then d₂ i else 0
  have hre : Matrix.fromBlocks (0 : Matrix V V R) (Matrix.diagonal d₁)
      (Matrix.diagonal d₂) (0 : Matrix V V R) =
      Matrix.reindex (finTwoProdEquivSum V) (finTwoProdEquivSum V) (Matrix.blockDiagonal blk) := by
    ext (i | i) (j | j) <;>
      simp [finTwoProdEquivSum, Matrix.blockDiagonal_apply, blk, Matrix.diagonal_apply]
  have hcm : (Matrix.blockDiagonal blk).charmatrix =
      Matrix.blockDiagonal (fun i ↦ (blk i).charmatrix) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hij : i = j
    · subst hij
      by_cases hab : a = b <;> simp [Matrix.blockDiagonal_apply, hab]
    · simp [Matrix.blockDiagonal_apply, hij]
  rw [hre, Matrix.charpoly_reindex, Matrix.charpoly, hcm, Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Matrix.det_fin_two]
  simp [blk, sq, mul_comm]

/-- Exact characteristic polynomial over $\mathbb{R}$ of `jacobianMatrix` at any synchronous state
`synchronyState qs ps`. -/
theorem charpoly_real_jacobianMatrix_synchronyState (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ qs ps : ℝ) :
    (jacobianMatrix Γ G κ (synchronyState qs ps)).charpoly =
      ∏ i : V, (Polynomial.X ^ 2 +
        Polynomial.C ((1 + 2 * κ * G.c01 * (Γ.isHermitian_lapMatrix ℝ).eigenvalues i) *
          (Real.cos qs + 2 * κ * G.c10 * (Γ.isHermitian_lapMatrix ℝ).eigenvalues i))) := by
  let hL := Γ.isHermitian_lapMatrix ℝ
  let U : Matrix V V ℝ := (hL.eigenvectorUnitary : Matrix V V ℝ)
  let Uinv : Matrix V V ℝ := star U
  have hU_left : Uinv * U = 1 := Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hU_right : U * Uinv = 1 := Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have hU_diag : Uinv * Γ.lapMatrix ℝ * U = Matrix.diagonal hL.eigenvalues := by
    simpa [U, Uinv, Unitary.conjStarAlgAut_apply] using hL.conjStarAlgAut_star_eigenvectorUnitary
  let P : Matrix (V ⊕ V) (V ⊕ V) ℝ := Matrix.fromBlocks U 0 0 U
  let Pinv : Matrix (V ⊕ V) (V ⊕ V) ℝ := Matrix.fromBlocks Uinv 0 0 Uinv
  have hcomm : ∀ M : Matrix (V ⊕ V) (V ⊕ V) ℝ, (Pinv * M * P).charpoly = M.charpoly := fun M ↦ by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp [P, Pinv, Matrix.fromBlocks_multiply, hU_right]
  rw [← hcomm (jacobianMatrix Γ G κ (synchronyState qs ps)), jacobianMatrix_synchronyState]
  have hB : Uinv * (1 + (2 * κ * G.c01) • Γ.lapMatrix ℝ) * U =
      Matrix.diagonal (fun i ↦ 1 + 2 * κ * G.c01 * hL.eigenvalues i) := by
    calc
      Uinv * (1 + (2 * κ * G.c01) • Γ.lapMatrix ℝ) * U
          = Uinv * U + (2 * κ * G.c01) • (Uinv * Γ.lapMatrix ℝ * U) := by
            simp [Matrix.mul_add, Matrix.add_mul]
      _ = 1 + (2 * κ * G.c01) • Matrix.diagonal hL.eigenvalues := by rw [hU_left, hU_diag]
      _ = Matrix.diagonal (fun i ↦ 1 + 2 * κ * G.c01 * hL.eigenvalues i) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
  have hC : Uinv * (-Real.cos qs • 1 - (2 * κ * G.c10) • Γ.lapMatrix ℝ) * U =
      Matrix.diagonal (fun i ↦ -(Real.cos qs + 2 * κ * G.c10 * hL.eigenvalues i)) := by
    calc
      Uinv * (-Real.cos qs • 1 - (2 * κ * G.c10) • Γ.lapMatrix ℝ) * U
          = (-Real.cos qs) • (Uinv * U) - (2 * κ * G.c10) • (Uinv * Γ.lapMatrix ℝ * U) := by
            simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = (-Real.cos qs) • 1 - (2 * κ * G.c10) • Matrix.diagonal hL.eigenvalues := by
            rw [hU_left, hU_diag]
      _ = Matrix.diagonal (fun i ↦ -(Real.cos qs + 2 * κ * G.c10 * hL.eigenvalues i)) := by
            ext i j
            rcases eq_or_ne i j with rfl | hij
            · simp; ring
            · simp [hij]
  have hconj : Pinv * Matrix.fromBlocks 0 (1 + (2 * κ * G.c01) • Γ.lapMatrix ℝ)
        (-Real.cos qs • 1 - (2 * κ * G.c10) • Γ.lapMatrix ℝ) 0 * P =
      Matrix.fromBlocks 0
        (Matrix.diagonal (fun i ↦ 1 + 2 * κ * G.c01 * hL.eigenvalues i))
        (Matrix.diagonal (fun i ↦ -(Real.cos qs + 2 * κ * G.c10 * hL.eigenvalues i))) 0 := by
    simp only [P, Pinv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, hB, hC]
  rw [hconj, charpoly_fromBlocks_zero_diagonal]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_neg, map_neg, sub_neg_eq_add]

/-- Exact characteristic polynomial over $\mathbb{C}$ of the complexified synchronous Jacobian
matrix `(jacobianMatrix Γ G κ (synchronyState qs ps)).map Complex.ofReal`. -/
theorem charpoly_jacobianMatrix_synchronyState (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ qs ps : ℝ) :
    ((jacobianMatrix Γ G κ (synchronyState qs ps)).map Complex.ofReal).charpoly =
      ∏ i : V, (Polynomial.X ^ 2 +
        Polynomial.C (((1 + 2 * κ * G.c01 * (Γ.isHermitian_lapMatrix ℝ).eigenvalues i) *
          (Real.cos qs + 2 * κ * G.c10 * (Γ.isHermitian_lapMatrix ℝ).eigenvalues i) : ℝ) : ℂ)) := by
  have hmap : (jacobianMatrix Γ G κ (synchronyState qs ps)).map Complex.ofReal =
      (jacobianMatrix Γ G κ (synchronyState qs ps)).map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map, charpoly_real_jacobianMatrix_synchronyState, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Root characterization for the characteristic polynomial of the complexified synchronous
Jacobian matrix in terms of the real Laplacian spectrum `spectrum ℝ (Γ.lapMatrix ℝ)`. -/
theorem isRoot_charpoly_jacobianMatrix_synchronyState_iff (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ qs ps : ℝ) (μ : ℂ) :
    Polynomial.IsRoot
        ((jacobianMatrix Γ G κ (synchronyState qs ps)).map Complex.ofReal).charpoly μ ↔
      ∃ lam ∈ spectrum ℝ (Γ.lapMatrix ℝ),
        μ ^ 2 = -(((1 + 2 * κ * G.c01 * lam) * (Real.cos qs + 2 * κ * G.c10 * lam) : ℝ) : ℂ) := by
  rw [Polynomial.IsRoot.def, charpoly_jacobianMatrix_synchronyState, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff, (Γ.isHermitian_lapMatrix ℝ).spectrum_real_eq_range_eigenvalues]
  constructor
  · rintro ⟨i, _, hi⟩
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      add_eq_zero_iff_eq_neg] at hi
    exact ⟨(Γ.isHermitian_lapMatrix ℝ).eigenvalues i, ⟨i, rfl⟩, hi⟩
  · rintro ⟨lam, ⟨i, rfl⟩, hμ⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    simp [hμ]

/-- Synchronous spectrum formula: the complex eigenvalues of the Jacobian at a synchronous state
`(qs, ps)` are precisely those $\mu \in \mathbb{C}$ satisfying
$\mu^2 = -(1 + 2\kappa c_{01}\lambda)(\cos q^{\mathrm{synch}} + 2\kappa c_{10}\lambda)$ for some
$\lambda \in \mathrm{Spec}_{\mathbb{R}}(L)$. -/
theorem mem_spectrum_jacobianMatrix_synchronyState_iff (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ qs ps : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((jacobianMatrix Γ G κ (synchronyState qs ps)).map Complex.ofReal) ↔
      ∃ lam ∈ spectrum ℝ (Γ.lapMatrix ℝ),
        μ ^ 2 = -(((1 + 2 * κ * G.c01 * lam) * (Real.cos qs + 2 * κ * G.c10 * lam) : ℝ) : ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    isRoot_charpoly_jacobianMatrix_synchronyState_iff]

/-- Linear-endomorphism eigenvalue (`Module.End.HasEigenvalue`) form of the synchronous spectrum
formula. -/
theorem hasEigenvalue_jacobianMatrix_synchronyState_iff (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ qs ps : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((jacobianMatrix Γ G κ (synchronyState qs ps)).map Complex.ofReal)) μ ↔
      ∃ lam ∈ spectrum ℝ (Γ.lapMatrix ℝ),
        μ ^ 2 = -(((1 + 2 * κ * G.c01 * lam) * (Real.cos qs + 2 * κ * G.c10 * lam) : ℝ) : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
    mem_spectrum_jacobianMatrix_synchronyState_iff]

/-- Absence of Hamiltonian--Hopf bifurcations along the synchrony subspace: every eigenvalue of
the synchronous Jacobian is either purely imaginary ($\mathrm{Re}(\mu) = 0$) or purely real
($\mathrm{Im}(\mu) = 0$). -/
theorem jacobianMatrix_synchronyState_purely_real_or_imag (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ qs ps : ℝ) :
    ∀ μ ∈ spectrum ℂ ((jacobianMatrix Γ G κ (synchronyState qs ps)).map Complex.ofReal),
      μ.re = 0 ∨ μ.im = 0 := by
  intro μ hμ
  obtain ⟨lam, _, hsq⟩ := (mem_spectrum_jacobianMatrix_synchronyState_iff Γ G κ qs ps μ).mp hμ
  have him : (μ ^ 2).im = 0 := by rw [hsq]; simp
  rw [sq, Complex.mul_im] at him
  exact mul_eq_zero.mp (by linarith : μ.re * μ.im = 0)

/-- On any nonempty graph, the coupling-independent simple-pendulum pair $\mu^2 = -\cos q$
associated with $\lambda = 0 \in \mathrm{Spec}_{\mathbb{R}}(L)$ always belongs to the synchronous
spectrum. -/
theorem mem_spectrum_jacobianMatrix_synchronyState_of_sq_eq_neg_cos [Nonempty V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (κ qs ps : ℝ)
    {μ : ℂ} (hμ : μ ^ 2 = -(Real.cos qs : ℂ)) :
    μ ∈ spectrum ℂ ((jacobianMatrix Γ G κ (synchronyState qs ps)).map Complex.ofReal) := by
  rw [mem_spectrum_jacobianMatrix_synchronyState_iff]
  refine ⟨0, Γ.zero_mem_spectrum_lapMatrix ℝ, ?_⟩
  simpa using hμ

/-- Spectrum of the Jacobian matrix at the origin `(0, 0)`:
$\mu^2 = -(1 + 2\kappa c_{01}\lambda)(1 + 2\kappa c_{10}\lambda)$ for
$\lambda \in \mathrm{Spec}_{\mathbb{R}}(L)$. -/
theorem mem_spectrum_jacobianMatrix_origin_iff (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((jacobianMatrix Γ G κ 0).map Complex.ofReal) ↔
      ∃ lam ∈ spectrum ℝ (Γ.lapMatrix ℝ),
        μ ^ 2 = -(((1 + 2 * κ * G.c01 * lam) * (1 + 2 * κ * G.c10 * lam) : ℝ) : ℂ) := by
  rw [← synchronyState_zero_zero V, mem_spectrum_jacobianMatrix_synchronyState_iff]
  simp

/-- On any nonempty graph, $+i$ is always an eigenvalue of the Jacobian at the origin, independent
of the coupling strength $\kappa$ and diffusive potential $G$. -/
theorem I_mem_spectrum_jacobianMatrix_origin [Nonempty V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (κ : ℝ) :
    Complex.I ∈ spectrum ℂ ((jacobianMatrix Γ G κ 0).map Complex.ofReal) := by
  rw [← synchronyState_zero_zero V]
  exact mem_spectrum_jacobianMatrix_synchronyState_of_sq_eq_neg_cos Γ G κ 0 0 (by simp)

/-- On any nonempty graph, $-i$ is always an eigenvalue of the Jacobian at the origin, independent
of the coupling strength $\kappa$ and diffusive potential $G$. -/
theorem neg_I_mem_spectrum_jacobianMatrix_origin [Nonempty V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (G : DiffusiveInteraction) (κ : ℝ) :
    -Complex.I ∈ spectrum ℂ ((jacobianMatrix Γ G κ 0).map Complex.ofReal) := by
  rw [← synchronyState_zero_zero V]
  exact mem_spectrum_jacobianMatrix_synchronyState_of_sq_eq_neg_cos Γ G κ 0 0 (by simp)

end Jacobian

/-! ### Origin bifurcations, critical couplings, and center-subspace structure -/

section OriginScalar

/-- Real squared-eigenvalue function
$\varphi(\kappa) = -(1 + 2\kappa c_{01}\lambda)(1 + 2\kappa c_{10}\lambda)$ governing the mode
with Laplacian eigenvalue $\lambda$ at the origin. -/
noncomputable def originEigSq (G : DiffusiveInteraction) (lam κ : ℝ) : ℝ :=
  -((1 + 2 * κ * G.c01 * lam) * (1 + 2 * κ * G.c10 * lam))

/-- Definitional unfolding of `Papers.arxiv_2408_02352.originEigSq`. -/
lemma originEigSq_def (G : DiffusiveInteraction) (lam κ : ℝ) :
    originEigSq G lam κ = -((1 + 2 * κ * G.c01 * lam) * (1 + 2 * κ * G.c10 * lam)) := rfl

private lemma quadFactor_sign_change {a b lam : ℝ} (ha : a < 0) (hlam : 0 < lam) (hab : a ≠ b) :
    let κc := critKappa a lam
    let φ : ℝ → ℝ := fun κ ↦ -((1 + 2 * κ * b * lam) * (1 + 2 * κ * a * lam))
    0 < κc ∧
    φ κc = 0 ∧
    deriv φ κc = -2 * a * lam * (1 - b / a) ∧
    deriv φ κc ≠ 0 ∧
    ∃ δ > 0,
      ((∀ κ ∈ Set.Ioo (κc - δ) κc, φ κ < 0) ∧ (∀ κ ∈ Set.Ioo κc (κc + δ), 0 < φ κ)) ∨
      ((∀ κ ∈ Set.Ioo (κc - δ) κc, 0 < φ κ) ∧ (∀ κ ∈ Set.Ioo κc (κc + δ), φ κ < 0)) := by
  intro κc φ
  have ha_ne : a ≠ 0 := ne_of_lt ha
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hκc_pos : 0 < κc := critKappa_pos ha hlam
  have hzero_a : 1 + 2 * κc * a * lam = 0 := one_add_two_mul_critKappa ha_ne hlam_ne
  have hφ_zero : φ κc = 0 := by simp [φ, hzero_a]
  have h1b : 1 + 2 * κc * b * lam = 1 - b / a := by
    change 1 + 2 * (-1 / (2 * a * lam)) * b * lam = 1 - b / a
    field_simp
    ring
  have hlin_deriv : ∀ c : ℝ, HasDerivAt (fun κ : ℝ ↦ 1 + 2 * κ * c * lam) (2 * c * lam) κc := by
    intro c
    convert (hasDerivAt_const κc (1 : ℝ)).add
      (((hasDerivAt_id' κc).const_mul (2 : ℝ)).mul_const (c * lam)) using 1
    · ext κ; dsimp only [Pi.add_apply]; ring
    · ring
  have hd : HasDerivAt φ (-2 * a * lam * (1 - b / a)) κc := by
    convert ((hlin_deriv b).mul (hlin_deriv a)).neg using 1
    rw [hzero_a, h1b]
    ring
  have hderiv_eq : deriv φ κc = -2 * a * lam * (1 - b / a) := hd.deriv
  have hderiv_val : -2 * a * lam * (1 - b / a) = 2 * lam * (b - a) := by field_simp; ring
  have hderiv_ne : deriv φ κc ≠ 0 := by
    rw [hderiv_eq, hderiv_val]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hlam_ne) (sub_ne_zero.mpr hab.symm)
  let A : ℝ → ℝ := fun κ ↦ -2 * a * lam * (1 + 2 * κ * b * lam)
  have hφ_fac : ∀ κ : ℝ, φ κ = A κ * (κ - κc) := fun κ ↦ by
    have hlin : 1 + 2 * κ * a * lam = 2 * a * lam * (κ - κc) := by linarith [hzero_a]
    simp only [φ, A, hlin]; ring
  have hA_cont : Continuous A := by fun_prop
  have hA_κc : A κc = 2 * lam * (b - a) := by simp only [A, h1b, hderiv_val]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hA_pos : 0 < A κc := by
      rw [hA_κc]; exact mul_pos (mul_pos zero_lt_two hlam) (sub_pos.mpr hlt)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_lt continuous_const hA_cont).mem_nhds hA_pos)
    refine ⟨hκc_pos, hφ_zero, hderiv_eq, hderiv_ne, δ, hδ_pos,
      Or.inl ⟨fun κ hκ ↦ ?_, fun κ hκ ↦ ?_⟩⟩
    · have hAκ : 0 < A κ := hδ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
        linarith [hκ.1, hκ.2])
      rw [hφ_fac κ]; exact mul_neg_of_pos_of_neg hAκ (by linarith [hκ.2])
    · have hAκ : 0 < A κ := hδ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
        linarith [hκ.1, hκ.2])
      rw [hφ_fac κ]; exact mul_pos hAκ (by linarith [hκ.1])
  · have hA_neg : A κc < 0 := by
      rw [hA_κc]; exact mul_neg_of_pos_of_neg (mul_pos zero_lt_two hlam) (sub_neg.mpr hgt)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_lt hA_cont continuous_const).mem_nhds hA_neg)
    refine ⟨hκc_pos, hφ_zero, hderiv_eq, hderiv_ne, δ, hδ_pos,
      Or.inr ⟨fun κ hκ ↦ ?_, fun κ hκ ↦ ?_⟩⟩
    · have hAκ : A κ < 0 := hδ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
        linarith [hκ.1, hκ.2])
      rw [hφ_fac κ]; exact mul_pos_of_neg_of_neg hAκ (by linarith [hκ.2])
    · have hAκ : A κ < 0 := hδ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
        linarith [hκ.1, hκ.2])
      rw [hφ_fac κ]; exact mul_neg_of_neg_of_pos hAκ (by linarith [hκ.1])

/-- Transversal sign change (elliptic-to-mixed or mixed-to-elliptic bifurcation) at
$\kappa^{\mathrm{crit}}(c_{10}, \lambda) > 0$ when $c_{10} < 0$, $\lambda > 0$, and
$c_{10} \ne c_{01}$: the real eigenvalue-squared function `originEigSq G lam` vanishes with
nonzero derivative $-2 c_{10} \lambda (1 - c_{01} / c_{10}) \ne 0$, strictly reversing sign across
$\kappa^{\mathrm{crit}}$. -/
theorem origin_eigenvalue_sq_sign_change_c10 (G : DiffusiveInteraction) {lam : ℝ}
    (hc : G.c10 < 0) (hlam : 0 < lam) (hne : G.c10 ≠ G.c01) :
    let κc := critKappa G.c10 lam
    let φ := originEigSq G lam
    0 < κc ∧
    φ κc = 0 ∧
    deriv φ κc = -2 * G.c10 * lam * (1 - G.c01 / G.c10) ∧
    deriv φ κc ≠ 0 ∧
    ∃ δ > 0,
      ((∀ κ ∈ Set.Ioo (κc - δ) κc, φ κ < 0) ∧ (∀ κ ∈ Set.Ioo κc (κc + δ), 0 < φ κ)) ∨
      ((∀ κ ∈ Set.Ioo (κc - δ) κc, 0 < φ κ) ∧ (∀ κ ∈ Set.Ioo κc (κc + δ), φ κ < 0)) :=
  quadFactor_sign_change hc hlam hne

/-- Transversal sign change (elliptic-to-mixed or mixed-to-elliptic bifurcation) at
$\kappa^{\mathrm{crit}}(c_{01}, \lambda) > 0$ when $c_{01} < 0$, $\lambda > 0$, and
$c_{01} \ne c_{10}$: the real eigenvalue-squared function `originEigSq G lam` vanishes with
nonzero derivative $-2 c_{01} \lambda (1 - c_{10} / c_{01}) \ne 0$, strictly reversing sign across
$\kappa^{\mathrm{crit}}$. -/
theorem origin_eigenvalue_sq_sign_change_c01 (G : DiffusiveInteraction) {lam : ℝ}
    (hc : G.c01 < 0) (hlam : 0 < lam) (hne : G.c01 ≠ G.c10) :
    let κc := critKappa G.c01 lam
    let φ := originEigSq G lam
    0 < κc ∧
    φ κc = 0 ∧
    deriv φ κc = -2 * G.c01 * lam * (1 - G.c10 / G.c01) ∧
    deriv φ κc ≠ 0 ∧
    ∃ δ > 0,
      ((∀ κ ∈ Set.Ioo (κc - δ) κc, φ κ < 0) ∧ (∀ κ ∈ Set.Ioo κc (κc + δ), 0 < φ κ)) ∨
      ((∀ κ ∈ Set.Ioo (κc - δ) κc, 0 < φ κ) ∧ (∀ κ ∈ Set.Ioo κc (κc + δ), φ κ < 0)) := by
  have hsymm : originEigSq G lam =
      fun κ ↦ -((1 + 2 * κ * G.c10 * lam) * (1 + 2 * κ * G.c01 * lam)) := by
    ext κ; rw [originEigSq_def]; ring
  simpa only [hsymm] using quadFactor_sign_change hc hlam hne

end OriginScalar

section OriginCenterSubspace

/-- Two-dimensional phase-space mode subspace
$E_v = \{(a v, b v) \mid a, b \in \mathbb{R}\} \subseteq (V \oplus V \to \mathbb{R})$ associated
with a vertex vector $v : V \to \mathbb{R}$. -/
def modeSubspace {V : Type*} (v : V → ℝ) : Submodule ℝ (V ⊕ V → ℝ) where
  carrier := {w | ∃ a b : ℝ, w = Sum.elim (a • v) (b • v)}
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    ext (i | i) <;> simp [add_smul]
  zero_mem' := ⟨0, 0, by ext (i | i) <;> simp⟩
  smul_mem' := by
    rintro r _ ⟨a, b, rfl⟩
    refine ⟨r * a, r * b, ?_⟩
    ext (i | i) <;> simp [mul_smul]

@[simp]
theorem mem_modeSubspace_iff {V : Type*} {v : V → ℝ} {w : V ⊕ V → ℝ} :
    w ∈ modeSubspace v ↔ ∃ a b : ℝ, w = Sum.elim (a • v) (b • v) := Iff.rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Action of `jacobianMatrix Γ G κ 0` on `Sum.elim (a • v) (b • v)` for any Laplacian eigenvector
`Γ.lapMatrix ℝ *ᵥ v = lam • v`. -/
theorem jacobianMatrix_origin_mulVec_sumElim (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ : ℝ) {v : V → ℝ} {lam : ℝ}
    (hv : Γ.lapMatrix ℝ *ᵥ v = lam • v) (a b : ℝ) :
    jacobianMatrix Γ G κ 0 *ᵥ Sum.elim (a • v) (b • v) =
      Sum.elim ((b * (1 + 2 * κ * G.c01 * lam)) • v)
        ((-(a * (1 + 2 * κ * G.c10 * lam))) • v) := by
  rw [← synchronyState_zero_zero V, jacobianMatrix_synchronyState, Real.cos_zero,
    Matrix.fromBlocks_mulVec]
  ext (i | i)
  · simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, hv,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  · simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, hv,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring

/-- The two-dimensional mode subspace `modeSubspace v` associated with any Laplacian eigenvector
`v` is invariant under `jacobianMatrix Γ G κ 0`. -/
theorem mapsTo_jacobianMatrix_origin_modeSubspace (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) (κ : ℝ) {v : V → ℝ} {lam : ℝ}
    (hv : Γ.lapMatrix ℝ *ᵥ v = lam • v) :
    Set.MapsTo (jacobianMatrix Γ G κ 0 *ᵥ ·) (modeSubspace v) (modeSubspace v) := by
  rintro _ ⟨a, b, rfl⟩
  dsimp only
  rw [jacobianMatrix_origin_mulVec_sumElim Γ G κ hv]
  exact ⟨b * (1 + 2 * κ * G.c01 * lam), -(a * (1 + 2 * κ * G.c10 * lam)), rfl⟩

private lemma mem_spectrum_lapMatrix_of_eigenvector (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {v : V → ℝ} {lam : ℝ} (hv_ne : v ≠ 0) (hv : Γ.lapMatrix ℝ *ᵥ v = lam • v) :
    lam ∈ spectrum ℝ (Γ.lapMatrix ℝ) := by
  rw [← Matrix.spectrum_toLin']
  exact (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hv, hv_ne⟩).mem_spectrum

/-- At the critical coupling $\kappa = \kappa^{\mathrm{crit}}(c_{10}, \lambda)$ for $c_{10} < 0$
and $\lambda > 0$, $0$ lies in the complex spectrum of the origin's Jacobian, `(v, 0)` lies in
$\ker J_0$, and `(v, v)` lies in the generalized $0$-eigenspace $\ker J_0^2$. -/
theorem zero_eigenspace_critKappa_c10 (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) {lam : ℝ} {v : V → ℝ} (hc : G.c10 < 0) (hlam : 0 < lam)
    (hv_ne : v ≠ 0) (hv : Γ.lapMatrix ℝ *ᵥ v = lam • v) :
    let κc := critKappa G.c10 lam
    let J₀ := jacobianMatrix Γ G κc 0
    (0 : ℂ) ∈ spectrum ℂ (J₀.map Complex.ofReal) ∧
    J₀ *ᵥ Sum.elim v 0 = 0 ∧
    J₀ *ᵥ (J₀ *ᵥ Sum.elim v v) = 0 ∧
    Sum.elim v v ∈ Module.End.genEigenspace (Matrix.toLin' J₀) 0 2 := by
  intro κc J₀
  have hzero : 1 + 2 * κc * G.c10 * lam = 0 :=
    one_add_two_mul_critKappa (ne_of_lt hc) (ne_of_gt hlam)
  have hspec : (0 : ℂ) ∈ spectrum ℂ (J₀.map Complex.ofReal) := by
    rw [mem_spectrum_jacobianMatrix_origin_iff]
    exact ⟨lam, mem_spectrum_lapMatrix_of_eigenvector Γ hv_ne hv, by simp [hzero]⟩
  have hker : J₀ *ᵥ Sum.elim v 0 = 0 := by
    have heq : Sum.elim v (0 : V → ℝ) = Sum.elim ((1 : ℝ) • v) ((0 : ℝ) • v) := by
      ext (i | i) <;> simp
    rw [heq, jacobianMatrix_origin_mulVec_sumElim Γ G κc hv, hzero]
    ext (i | i) <;> simp
  have hsq : J₀ *ᵥ (J₀ *ᵥ Sum.elim v v) = 0 := by
    have heq : Sum.elim v v = Sum.elim ((1 : ℝ) • v) ((1 : ℝ) • v) := by
      ext (i | i) <;> simp
    rw [heq, jacobianMatrix_origin_mulVec_sumElim Γ G κc hv, hzero, mul_zero, neg_zero,
      jacobianMatrix_origin_mulVec_sumElim Γ G κc hv, hzero]
    ext (i | i) <;> simp
  have hgen : Sum.elim v v ∈ Module.End.genEigenspace (Matrix.toLin' J₀) 0 2 := by
    rw [Module.End.mem_genEigenspace]
    exact ⟨2, le_rfl, by simpa [sq] using hsq⟩
  exact ⟨hspec, hker, hsq, hgen⟩

/-- At the critical coupling $\kappa = \kappa^{\mathrm{crit}}(c_{01}, \lambda)$ for $c_{01} < 0$
and $\lambda > 0$, $0$ lies in the complex spectrum of the origin's Jacobian, `(0, v)` lies in
$\ker J_0$, and `(v, v)` lies in the generalized $0$-eigenspace $\ker J_0^2$. -/
theorem zero_eigenspace_critKappa_c01 (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : DiffusiveInteraction) {lam : ℝ} {v : V → ℝ} (hc : G.c01 < 0) (hlam : 0 < lam)
    (hv_ne : v ≠ 0) (hv : Γ.lapMatrix ℝ *ᵥ v = lam • v) :
    let κc := critKappa G.c01 lam
    let J₀ := jacobianMatrix Γ G κc 0
    (0 : ℂ) ∈ spectrum ℂ (J₀.map Complex.ofReal) ∧
    J₀ *ᵥ Sum.elim 0 v = 0 ∧
    J₀ *ᵥ (J₀ *ᵥ Sum.elim v v) = 0 ∧
    Sum.elim v v ∈ Module.End.genEigenspace (Matrix.toLin' J₀) 0 2 := by
  intro κc J₀
  have hzero : 1 + 2 * κc * G.c01 * lam = 0 :=
    one_add_two_mul_critKappa (ne_of_lt hc) (ne_of_gt hlam)
  have hspec : (0 : ℂ) ∈ spectrum ℂ (J₀.map Complex.ofReal) := by
    rw [mem_spectrum_jacobianMatrix_origin_iff]
    exact ⟨lam, mem_spectrum_lapMatrix_of_eigenvector Γ hv_ne hv, by simp [hzero]⟩
  have hker : J₀ *ᵥ Sum.elim 0 v = 0 := by
    have heq : Sum.elim (0 : V → ℝ) v = Sum.elim ((0 : ℝ) • v) ((1 : ℝ) • v) := by
      ext (i | i) <;> simp
    rw [heq, jacobianMatrix_origin_mulVec_sumElim Γ G κc hv, hzero]
    ext (i | i) <;> simp
  have hsq : J₀ *ᵥ (J₀ *ᵥ Sum.elim v v) = 0 := by
    have heq : Sum.elim v v = Sum.elim ((1 : ℝ) • v) ((1 : ℝ) • v) := by
      ext (i | i) <;> simp
    rw [heq, jacobianMatrix_origin_mulVec_sumElim Γ G κc hv, hzero, mul_zero,
      jacobianMatrix_origin_mulVec_sumElim Γ G κc hv, hzero]
    ext (i | i) <;> simp
  have hgen : Sum.elim v v ∈ Module.End.genEigenspace (Matrix.toLin' J₀) 0 2 := by
    rw [Module.End.mem_genEigenspace]
    exact ⟨2, le_rfl, by simpa [sq] using hsq⟩
  exact ⟨hspec, hker, hsq, hgen⟩

/-- Center-subspace versus kernel distinction at $\kappa^{\mathrm{crit}}(-1, \lambda)$ for
`doubleWellInteraction` ($c_{10} = -1$, $c_{01} = 0$): for any nonzero Laplacian eigenvector `v`
with eigenvalue $\lambda > 0$, the diagonal phase-space vector `Sum.elim v v = (v, v)` satisfies
$J_0 (v, v) = (v, 0) \ne 0$ while $J_0^2 (v, v) = 0$, so `(v, v)` belongs to the generalized
$0$-eigenspace $\ker J_0^2$ rather than $\ker J_0$. -/
theorem jacobianMatrix_origin_mulVec_diag_ne_zero (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {lam : ℝ} {v : V → ℝ} (hlam : 0 < lam) (hv_ne : v ≠ 0)
    (hv : Γ.lapMatrix ℝ *ᵥ v = lam • v) :
    let κc := critKappa doubleWellInteraction.c10 lam
    let J₀ := jacobianMatrix Γ doubleWellInteraction κc 0
    J₀ *ᵥ Sum.elim v v = Sum.elim v 0 ∧
    J₀ *ᵥ Sum.elim v v ≠ 0 ∧
    J₀ *ᵥ (J₀ *ᵥ Sum.elim v v) = 0 := by
  intro κc J₀
  have hc10 : doubleWellInteraction.c10 < 0 := by rw [doubleWellInteraction_c10]; norm_num
  have hzero : 1 + 2 * κc * doubleWellInteraction.c10 * lam = 0 :=
    one_add_two_mul_critKappa (ne_of_lt hc10) (ne_of_gt hlam)
  have hmul : J₀ *ᵥ Sum.elim v v = Sum.elim v 0 := by
    have heq : Sum.elim v v = Sum.elim ((1 : ℝ) • v) ((1 : ℝ) • v) := by
      ext (i | i) <;> simp
    rw [heq, jacobianMatrix_origin_mulVec_sumElim Γ doubleWellInteraction κc hv,
      doubleWellInteraction_c01, hzero]
    ext (i | i) <;> simp
  have hne : J₀ *ᵥ Sum.elim v v ≠ 0 := by
    rw [hmul]
    intro h0
    apply hv_ne
    ext i
    exact congrFun h0 (Sum.inl i)
  have hsq : J₀ *ᵥ (J₀ *ᵥ Sum.elim v v) = 0 :=
    (zero_eigenspace_critKappa_c10 Γ doubleWellInteraction hc10 hlam hv_ne hv).2.2.1
  exact ⟨hmul, hne, hsq⟩

end OriginCenterSubspace

section DegenerateCounterexample

/-- Degenerate equal-coefficient counterexample ($c_{10} = c_{01} = -1 < 0$, realized by
`doubleWellMomentumInteraction`): for every $\lambda > 0$ and every $\kappa \in \mathbb{R}$,
$\varphi(\kappa) = -(1 - 2\kappa\lambda)^2 \le 0$ (strictly negative for all
$\kappa \ne \kappa^{\mathrm{crit}}$), and for every finite simple graph $\Gamma$ and every
$\kappa \in \mathbb{R}$, all eigenvalues of the origin's Jacobian remain purely imaginary
($\mathrm{Re}(\mu) = 0$). -/
theorem degenerate_c10_eq_c01_no_sign_change :
    (doubleWellMomentumInteraction.c10 < 0 ∧ doubleWellMomentumInteraction.c01 < 0) ∧
    (∀ lam : ℝ, 0 < lam → ∀ κ : ℝ,
      originEigSq doubleWellMomentumInteraction lam κ = -(1 - 2 * κ * lam) ^ 2 ∧
      originEigSq doubleWellMomentumInteraction lam κ ≤ 0 ∧
      (κ ≠ critKappa doubleWellMomentumInteraction.c10 lam →
        originEigSq doubleWellMomentumInteraction lam κ < 0)) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (κ : ℝ),
      ∀ μ ∈ spectrum ℂ ((jacobianMatrix Γ doubleWellMomentumInteraction κ 0).map Complex.ofReal),
        μ.re = 0) := by
  refine ⟨⟨by rw [doubleWellMomentumInteraction_c10]; norm_num,
    by rw [doubleWellMomentumInteraction_c01]; norm_num⟩, ?_, ?_⟩
  · intro lam hlam κ
    have hsq : originEigSq doubleWellMomentumInteraction lam κ = -(1 - 2 * κ * lam) ^ 2 := by
      rw [originEigSq_def, doubleWellMomentumInteraction_c01, doubleWellMomentumInteraction_c10]
      ring
    refine ⟨hsq, by rw [hsq]; linarith [sq_nonneg (1 - 2 * κ * lam)], fun hκ ↦ ?_⟩
    rw [hsq]
    have hne0 : 1 - 2 * κ * lam ≠ 0 := by
      intro h0
      apply hκ
      rw [critKappa_def, doubleWellMomentumInteraction_c10]
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam
      field_simp
      linarith
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero hne0)
  · intro V _ _ Γ _ κ μ hμ
    obtain ⟨lam, _, hsq⟩ :=
      (mem_spectrum_jacobianMatrix_origin_iff Γ doubleWellMomentumInteraction κ μ).mp hμ
    rw [doubleWellMomentumInteraction_c01, doubleWellMomentumInteraction_c10] at hsq
    have hre_or_im :=
      jacobianMatrix_synchronyState_purely_real_or_imag Γ doubleWellMomentumInteraction κ 0 0 μ
        (by simpa [synchronyState_zero_zero V] using hμ)
    rcases hre_or_im with hre | him
    · exact hre
    · have hre_eq : μ.re ^ 2 = -((1 - 2 * κ * lam) ^ 2) := by
        have h := congrArg Complex.re hsq
        simp only [sq, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, him, mul_zero,
          sub_zero] at h
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (1 - 2 * κ * lam)])
        (sq_nonneg μ.re))

/-- Concrete non-degenerate connected graph witness (`completeGraph (Fin 2)`) for
`degenerate_c10_eq_c01_no_sign_change`: `(2 : ℝ)` is a positive Laplacian eigenvalue, yet for
`doubleWellMomentumInteraction` and every $\kappa \ne \kappa^{\mathrm{crit}} = 1/4$ on both sides
of the critical coupling, every eigenvalue of the origin's Jacobian is strictly purely imaginary
($\mathrm{Re}(\mu) = 0$ and $\mathrm{Im}(\mu) \ne 0$). -/
theorem degenerate_c10_eq_c01_completeGraph_two :
    (completeGraph (Fin 2)).Connected ∧
    (2 : ℝ) ∈ spectrum ℝ ((completeGraph (Fin 2)).lapMatrix ℝ) ∧
    (∀ κ : ℝ,
      ∀ μ ∈ spectrum ℂ
        ((jacobianMatrix (completeGraph (Fin 2)) doubleWellMomentumInteraction κ 0).map
          Complex.ofReal),
        μ.re = 0) ∧
    (∀ κ : ℝ, κ ≠ critKappa doubleWellMomentumInteraction.c10 2 →
      ∀ μ ∈ spectrum ℂ
        ((jacobianMatrix (completeGraph (Fin 2)) doubleWellMomentumInteraction κ 0).map
          Complex.ofReal),
        μ.re = 0 ∧ μ.im ≠ 0) := by
  have hconn : (completeGraph (Fin 2)).Connected :=
    ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact Reachable.refl _ | exact Adj.reachable (by decide)⟩
  let v : Fin 2 → ℝ := ![1, -1]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [v] at h0
  have hv_eig : (completeGraph (Fin 2)).lapMatrix ℝ *ᵥ v = (2 : ℝ) • v := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.ofNat_apply, v]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.ofNat_apply, v]
      norm_num
  have h2_mem : (2 : ℝ) ∈ spectrum ℝ ((completeGraph (Fin 2)).lapMatrix ℝ) := by
    rw [← Matrix.spectrum_toLin']
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hv_eig, hv_ne⟩).mem_spectrum
  have hre_all := degenerate_c10_eq_c01_no_sign_change.2.2 (completeGraph (Fin 2))
  refine ⟨hconn, h2_mem, hre_all, fun κ hκ μ hμ ↦ ⟨hre_all κ μ hμ, ?_⟩⟩
  intro him
  have hμ0 : μ = 0 := Complex.ext (hre_all κ μ hμ) him
  subst hμ0
  obtain ⟨lam, hlam_spec, hsq⟩ :=
    (mem_spectrum_jacobianMatrix_origin_iff (completeGraph (Fin 2))
      doubleWellMomentumInteraction κ 0).mp hμ
  rw [doubleWellMomentumInteraction_c01, doubleWellMomentumInteraction_c10] at hsq
  have hreal0 : (1 + 2 * κ * (-1) * lam) * (1 + 2 * κ * (-1) * lam) = 0 := by
    have h := congrArg Complex.re hsq
    simpa using h.symm
  have hfac : 1 - 2 * κ * lam = 0 := by
    rcases mul_eq_zero.mp hreal0 with h1 | h1 <;> linarith
  have hlam_cases : lam = 0 ∨ lam = 2 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      Matrix.eval_charpoly] at hlam_spec
    have hdet : (Matrix.scalar (Fin 2) lam - (completeGraph (Fin 2)).lapMatrix ℝ).det =
        lam * (lam - 2) := by
      rw [Matrix.det_fin_two]
      simp [SimpleGraph.lapMatrix_top, Matrix.ofNat_apply]
      ring
    rw [hdet, mul_eq_zero, sub_eq_zero] at hlam_spec
    exact hlam_spec
  rcases hlam_cases with rfl | rfl
  · norm_num at hfac
  · apply hκ
    rw [critKappa_def, doubleWellMomentumInteraction_c10]
    linarith

/-- Two-node complete graph $K_2$ (`completeGraph (Fin 2)`) transversal stability along the
anti-synchrony subspace: for `doubleWellInteraction` ($G(u, v) = \frac{1}{4} - u^2 + u^4$) and any
anti-synchrony state $z = (![x, -x], ![y, -y])$, the synchrony mode subspace
$\mathrm{span}\{((1, 1), 0), (0, (1, 1))\}$ is invariant under `jacobianMatrix` with action
$J (a \mathbf{1}, b \mathbf{1}) = (b \mathbf{1}, -(a \cos x) \mathbf{1})$, giving the transversal
eigenvalues $\mu^2 = -\cos x$ ($\mu = \pm i \sqrt{\cos x}$ when $\cos x \ge 0$). -/
theorem complete_two_antiSynchrony_transversal_eigenvalues (κ x y : ℝ) :
    let Γ : SimpleGraph (Fin 2) := completeGraph (Fin 2)
    let z : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![x, -x], ![y, -y])
    let ones : Fin 2 → ℝ := ![1, 1]
    (∀ a b : ℝ,
      jacobianMatrix Γ doubleWellInteraction κ z *ᵥ Sum.elim (a • ones) (b • ones) =
        Sum.elim (b • ones) (-(a * Real.cos x) • ones)) ∧
    (∀ μ : ℂ, μ ^ 2 = -(Real.cos x : ℂ) →
      μ ∈ spectrum ℂ ((jacobianMatrix Γ doubleWellInteraction κ z).map Complex.ofReal)) := by
  intro Γ z ones
  have hrow_sum : ∀ w : Fin 2 → Fin 2 → ℝ,
      weightedLapMatrix Γ w *ᵥ ones = 0 := fun w ↦ by
    ext i
    rw [weightedLapMatrix_mulVec_apply]
    fin_cases i <;> simp [ones]
  have hmul : ∀ a b : ℝ,
      jacobianMatrix Γ doubleWellInteraction κ z *ᵥ Sum.elim (a • ones) (b • ones) =
        Sum.elim (b • ones) (-(a * Real.cos x) • ones) := fun a b ↦ by
    have hdiag : Matrix.diagonal (fun i : Fin 2 ↦ Real.cos (z.1 i)) *ᵥ ones =
        Real.cos x • ones := by
      ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal, z, ones, Real.cos_neg]
    rw [jacobianMatrix_def, Matrix.fromBlocks_mulVec]
    ext (i | i)
    · simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, hrow_sum, smul_zero,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring
    · simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.sub_mulVec,
        Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, hrow_sum, hdiag, smul_zero,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring
  refine ⟨hmul, fun μ hμsq ↦ ?_⟩
  let onesC : Fin 2 → ℂ := fun i ↦ (ones i : ℂ)
  let u : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim onesC (μ • onesC)
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 (Sum.inl 0)
    simp [u, onesC, ones] at h
  have heig : ((jacobianMatrix Γ doubleWellInteraction κ z).map Complex.ofReal) *ᵥ u = μ • u := by
    have h1 := hmul 1 0
    have h2 := hmul 0 1
    simp only [one_smul, zero_smul, one_mul, zero_mul, neg_zero] at h1 h2
    have hmap_mul : ∀ w : Fin 2 ⊕ Fin 2 → ℝ,
        ((jacobianMatrix Γ doubleWellInteraction κ z).map Complex.ofReal) *ᵥ (Complex.ofReal ∘ w) =
          Complex.ofReal ∘ (jacobianMatrix Γ doubleWellInteraction κ z *ᵥ w) := fun w ↦ by
      ext k; simp [Matrix.mulVec, dotProduct]
    have hexp : u = Complex.ofReal ∘ Sum.elim ones 0 +
        μ • (Complex.ofReal ∘ Sum.elim 0 ones) := by
      ext k; rcases k with i | i <;> simp [u, onesC]
    rw [hexp, Matrix.mulVec_add, Matrix.mulVec_smul, hmap_mul, hmap_mul, h1, h2]
    ext k; rcases k with i | i
    · simp
    · simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, Sum.elim_inr, Pi.zero_apply,
        Complex.ofReal_zero, mul_zero, add_zero, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_neg]
      rw [← hμsq]
      ring
  rw [← Matrix.spectrum_toLin']
  exact (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr heig, hu_ne⟩).mem_spectrum

end DegenerateCounterexample

end Papers.arxiv_2408_02352
