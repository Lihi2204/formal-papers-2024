module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Guy Caputo, Adel Hamdi, "Tracking
   disturbances in transmission networks", arXiv:2411.05462 (v1),
   https://arxiv.org/abs/2411.05462, DOI: https://doi.org/10.1088/1361-6420/ade4f8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Finset.Sort
public import TauCeti.Analysis.ODE.Caratheodory

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Network Dynamical Model, Laplacian Spectrum, and Observation Conditions

This module formalizes the mathematical model and spectral notation from Sections 2 and 3.1 of
Jean-Guy Caputo and Adel Hamdi, *"Tracking disturbances in transmission networks"*
(`arXiv:2411.05462v1`), under standard Lean axioms:

1. **Graph Laplacian matrix and operator**: `laplacianMatrix` (`Δ = -G.lapMatrix ℝ`), symmetry,
   negative semidefiniteness, entrywise formulas, row/column zero-sum properties, kernel
   characterization, and the continuous linear operator `laplacianToCLM` on `EuclideanSpace ℝ V`.
2. **Spectral properties of `Δ`**: eigenspaces `laplacianEigenspace` for `-μ`, zero-eigenvalue
   multiplicity matching the number of connected components (and `1` when connected), the finite
   nonnegative spectrum `laplacianEigSpectrum` of `-Δ`, strictly increasing sorted eigenvalues
   `omegaSq`, and orthogonal eigenspace decomposition.
3. **Network forward problem and regularity**: phase-space operator `networkPhaseCLM`, the
   Carathéodory integral equation `IsNetworkSolOn`, Picard fixed-point equivalence, existence and
   uniqueness for integrable and `L²(a, b)` sources, linearity and interval restriction,
   differentiability and `H²(a, b)` regularity (`TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2`),
   classical homogeneous solutions `IsHomogNetworkSol` / `IsHomogNetworkSolOn` with local-to-global
   extension via `NormedSpace.exp`, and the observation operator `observationOp`.
4. **Observation sets, absorbency, and disturbance conditions**: complement sets `nonObsSet` and
   `nonObsFinset`, `IsAbsorbent` (`G.IsDominatingSet`) and `IsTotalAbsorbent`
   (`G.IsTotalDominatingSet`), the Laplacian non-zero column condition, and disturbance conditions
   `SatisfiesC1` and `SatisfiesC2`.

## Main declarations

* `laplacianMatrix`, `laplacianToCLM`, `neg_laplacianMatrix_posSemidef`,
  `inner_laplacianToCLM_self_nonpos`: negative semidefinite graph Laplacian matrix and operator.
* `laplacianEigenspace`, `laplacianEigSpectrum`, `omegaSq`,
  `finrank_laplacianEigenspace_zero_eq_card_connectedComponent`,
  `finrank_laplacianEigenspace_zero_eq_one`, `eq_sum_starProjection_laplacianEigenspace`:
  spectral properties and orthogonal eigenspace decomposition.
* `networkPhaseCLM`, `IsNetworkSolOn`, `isNetworkSolOn_iff_picard`,
  `forwardProblem_existsUnique`, `forwardProblem_existsUnique_of_memLp`,
  `mem_wkp_two_of_isNetworkSolOn`, `IsHomogNetworkSol`, `IsHomogNetworkSolOn`,
  `homogNetworkSol`, `isNetworkSolOn_of_isHomogNetworkSolOn`, `observationOp`:
  forward problem well-posedness, `H²` regularity, and homogeneous ODE extension.
* `nonObsSet`, `nonObsFinset`, `IsAbsorbent`, `IsTotalAbsorbent`, `SatisfiesC1`, `SatisfiesC2`:
  observation geometry and disturbance hypotheses.

## Source correspondence

* `ch.tex`:
  * Section 2,
  * Section 3.1,
  * Section 3.2.

## Formalization Notes

* Definition 2.3 (`\label{absorbent}`, `ch.tex`, lines 298–302) states that *every* vertex of `G`
  is adjacent to `S` (`IsTotalAbsorbent` / `G.IsTotalDominatingSet`), whereas Eq. `(4.1)` and
  Proposition 4.2 use domination of
  non-observation vertices (`IsAbsorbent` / `G.IsDominatingSet`); both are formalized below.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2411_05462

open Matrix SimpleGraph

/-! ### 1. Graph Laplacian Matrix and Operator -/

section Laplacian

variable {V : Type*}

/-- The graph Laplacian matrix `Δ = -G.lapMatrix ℝ` of a finite simple graph `G`, so that
`Δ_{kk} = -deg(k)` and `Δ_{kl} = 1` for adjacent vertices `k ≠ l` and `0` otherwise. -/
def laplacianMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  -G.lapMatrix ℝ

theorem laplacianMatrix_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    laplacianMatrix G = -G.lapMatrix ℝ := rfl

@[simp]
theorem neg_laplacianMatrix_eq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    -laplacianMatrix G = G.lapMatrix ℝ := by
  rw [laplacianMatrix_def, neg_neg]

theorem isSymm_laplacianMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (laplacianMatrix G).IsSymm := by
  rw [laplacianMatrix_def]
  exact (G.isSymm_lapMatrix ℝ).neg

theorem isHermitian_laplacianMatrix (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (laplacianMatrix G).IsHermitian := by
  rw [laplacianMatrix_def]
  exact (G.isHermitian_lapMatrix ℝ).neg

theorem neg_laplacianMatrix_posSemidef (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (-laplacianMatrix G).PosSemidef := by
  rw [neg_laplacianMatrix_eq]
  exact G.posSemidef_lapMatrix ℝ

theorem dotProduct_laplacianMatrix_mulVec_nonpos (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (laplacianMatrix G *ᵥ x) ≤ 0 := by
  have hpsd := (neg_laplacianMatrix_posSemidef G).dotProduct_mulVec_nonneg x
  rw [star_trivial, neg_laplacianMatrix_eq] at hpsd
  have hneg : x ⬝ᵥ (laplacianMatrix G *ᵥ x) = -(x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) := by
    rw [laplacianMatrix_def, Matrix.neg_mulVec, dotProduct_neg]
  linarith

@[simp]
theorem laplacianMatrix_apply_self (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    laplacianMatrix G v v = -(G.degree v : ℝ) := by
  rw [laplacianMatrix_def, Matrix.neg_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply]
  simp

theorem laplacianMatrix_apply_ne (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) :
    laplacianMatrix G u v = if G.Adj u v then 1 else 0 := by
  rw [laplacianMatrix_def, Matrix.neg_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ huv, zero_sub, neg_neg,
    SimpleGraph.adjMatrix_apply]

theorem laplacianMatrix_mulVec_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) (vec : V → ℝ) :
    (laplacianMatrix G *ᵥ vec) v = (∑ u ∈ G.neighborFinset v, vec u) - G.degree v * vec v := by
  rw [laplacianMatrix_def, Matrix.neg_mulVec, Pi.neg_apply, G.lapMatrix_mulVec_apply]
  ring

@[simp]
theorem laplacianMatrix_mulVec_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    laplacianMatrix G *ᵥ 1 = 0 := by
  rw [laplacianMatrix_def, Matrix.neg_mulVec, G.lapMatrix_mulVec_one_eq_zero ℝ, neg_zero]

theorem sum_laplacianMatrix_col (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (n : V) :
    ∑ m : V, laplacianMatrix G m n = 0 := by
  have hrow : ∑ m : V, laplacianMatrix G n m = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun (laplacianMatrix_mulVec_one G) n
  have hsymm : ∀ m : V, laplacianMatrix G m n = laplacianMatrix G n m :=
    fun m ↦ congrFun (congrFun (isSymm_laplacianMatrix G).eq n) m
  simp_rw [hsymm]
  exact hrow

theorem laplacianMatrix_mulVec_eq_zero_iff_forall_reachable (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {x : V → ℝ} :
    laplacianMatrix G *ᵥ x = 0 ↔ ∀ i j : V, G.Reachable i j → x i = x j := by
  rw [laplacianMatrix_def, Matrix.neg_mulVec, neg_eq_zero,
    G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]

/-- The continuous linear operator on `EuclideanSpace ℝ V` induced by `laplacianMatrix G`. -/
def laplacianToCLM (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  (laplacianMatrix G).toEuclideanLin.toContinuousLinearMap

theorem laplacianToCLM_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    laplacianToCLM G = (laplacianMatrix G).toEuclideanLin.toContinuousLinearMap := rfl

@[simp]
theorem laplacianToCLM_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (x : EuclideanSpace ℝ V) (v : V) :
    laplacianToCLM G x v = (laplacianMatrix G *ᵥ ⇑x) v := by
  rw [laplacianToCLM_def]
  rfl

theorem isSymmetric_laplacianToCLM (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    (laplacianToCLM G).toLinearMap.IsSymmetric := by
  rw [laplacianToCLM_def]
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_laplacianMatrix G)

theorem inner_laplacianToCLM_self_nonpos (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (x : EuclideanSpace ℝ V) :
    ⟪laplacianToCLM G x, x⟫_ℝ ≤ 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hof : WithLp.ofLp (laplacianToCLM G x) = laplacianMatrix G *ᵥ WithLp.ofLp x := by
    ext v
    exact laplacianToCLM_apply G x v
  rw [hof]
  exact dotProduct_laplacianMatrix_mulVec_nonpos G (WithLp.ofLp x)

end Laplacian

/-! ### 2. Spectral Properties of the Graph Laplacian -/

section Spectrum

variable {V : Type*}

/-- The eigenspace of `laplacianMatrix G` associated to eigenvalue `-μ` (so `Δ v = -μ v`). -/
def laplacianEigenspace (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (μ : ℝ) : Submodule ℝ (EuclideanSpace ℝ V) :=
  Module.End.eigenspace (laplacianMatrix G).toEuclideanLin (-μ)

theorem laplacianEigenspace_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (μ : ℝ) :
    laplacianEigenspace G μ = Module.End.eigenspace (laplacianMatrix G).toEuclideanLin (-μ) := rfl

theorem mem_laplacianEigenspace_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (μ : ℝ) (v : EuclideanSpace ℝ V) :
    v ∈ laplacianEigenspace G μ ↔ laplacianToCLM G v = (-μ) • v := by
  rw [laplacianEigenspace_def, Module.End.mem_eigenspace_iff]
  rfl

theorem mem_laplacianEigenspace_iff_mulVec (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (μ : ℝ) (v : EuclideanSpace ℝ V) :
    v ∈ laplacianEigenspace G μ ↔ laplacianMatrix G *ᵥ ⇑v = (-μ) • ⇑v := by
  rw [mem_laplacianEigenspace_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · simpa [laplacianToCLM_apply] using congrFun (congrArg WithLp.ofLp h) i
  · apply PiLp.ext
    intro i
    simpa [laplacianToCLM_apply] using congrFun h i

theorem nonneg_of_laplacianEigenspace_ne_bot (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {μ : ℝ} (hμ : laplacianEigenspace G μ ≠ ⊥) :
    0 ≤ μ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have heig : laplacianToCLM G v = (-μ) • v := (mem_laplacianEigenspace_iff G μ v).mp hv
  have hinner : ⟪laplacianToCLM G v, v⟫_ℝ = (-μ) * ‖v‖ ^ 2 := by
    rw [heig, inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
  have hle := inner_laplacianToCLM_self_nonpos G v
  rw [hinner] at hle
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  nlinarith

theorem finrank_laplacianEigenspace_zero_eq_card_connectedComponent (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Module.finrank ℝ (laplacianEigenspace G 0) = Fintype.card G.ConnectedComponent := by
  let e : laplacianEigenspace G 0 ≃ₗ[ℝ] LinearMap.ker (G.lapMatrix ℝ).toLin' :=
    { toFun := fun x ↦ ⟨WithLp.ofLp x.1, by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply]
        have hx : laplacianMatrix G *ᵥ ⇑x.1 = 0 := by
          simpa using (mem_laplacianEigenspace_iff_mulVec G 0 x.1).mp x.2
        rw [laplacianMatrix_def, Matrix.neg_mulVec, neg_eq_zero] at hx
        exact hx⟩
      invFun := fun y ↦ ⟨WithLp.toLp 2 y.1, by
        rw [mem_laplacianEigenspace_iff_mulVec, neg_zero, zero_smul]
        have hy : G.lapMatrix ℝ *ᵥ y.1 = 0 := by
          have hy' := LinearMap.mem_ker.mp y.2
          rwa [Matrix.toLin'_apply] at hy'
        rw [laplacianMatrix_def, Matrix.neg_mulVec, neg_eq_zero]
        exact hy⟩
      left_inv := fun x ↦ Subtype.ext (by ext i; rfl)
      right_inv := fun y ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]

theorem finrank_laplacianEigenspace_zero_eq_one (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hG : G.Connected) :
    Module.finrank ℝ (laplacianEigenspace G 0) = 1 := by
  rw [finrank_laplacianEigenspace_zero_eq_card_connectedComponent, ← Nat.card_eq_fintype_card,
    G.card_connectedComponent_eq_one_iff.mpr hG]

/-- The finite set of distinct nonnegative eigenvalues `ω_k²` of `-Δ`. -/
def laplacianEigSpectrum (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Finset ℝ :=
  Finset.image (G.isHermitian_lapMatrix ℝ).eigenvalues Finset.univ

theorem laplacianEigSpectrum_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    laplacianEigSpectrum G = Finset.image (G.isHermitian_lapMatrix ℝ).eigenvalues Finset.univ := rfl

theorem mem_laplacianEigSpectrum_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (μ : ℝ) :
    μ ∈ laplacianEigSpectrum G ↔ laplacianEigenspace G μ ≠ ⊥ := by
  rw [laplacianEigSpectrum_def, Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    let v := (G.isHermitian_lapMatrix ℝ).eigenvectorBasis i
    have hv0 : v ≠ 0 := (G.isHermitian_lapMatrix ℝ).eigenvectorBasis.orthonormal.ne_zero i
    have hv : v ∈ laplacianEigenspace G ((G.isHermitian_lapMatrix ℝ).eigenvalues i) := by
      rw [mem_laplacianEigenspace_iff_mulVec, laplacianMatrix_def, Matrix.neg_mulVec,
        (G.isHermitian_lapMatrix ℝ).mulVec_eigenvectorBasis i, neg_smul]
    exact fun hbot ↦ hv0 (by simpa [hbot] using hv)
  · intro hne
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hmul : G.lapMatrix ℝ *ᵥ ⇑v = μ • ⇑v := by
      have h1 := (mem_laplacianEigenspace_iff_mulVec G μ v).mp hv
      rw [laplacianMatrix_def, Matrix.neg_mulVec, neg_eq_iff_eq_neg, neg_smul, neg_neg] at h1
      exact h1
    have hv' : (⇑v : V → ℝ) ≠ 0 := fun h ↦ hv0 (PiLp.ext fun i ↦ congrFun h i)
    have heig : Module.End.HasEigenvalue (G.lapMatrix ℝ).toLin' μ :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using hmul), hv'⟩
    have hspec : μ ∈ spectrum ℝ (G.lapMatrix ℝ) := by
      rw [← Matrix.spectrum_toLin']
      exact heig.mem_spectrum
    rw [(G.isHermitian_lapMatrix ℝ).spectrum_real_eq_range_eigenvalues] at hspec
    obtain ⟨i, hi⟩ := hspec
    exact ⟨i, Finset.mem_univ i, hi⟩

theorem nonneg_of_mem_laplacianEigSpectrum (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {μ : ℝ} (hμ : μ ∈ laplacianEigSpectrum G) :
    0 ≤ μ :=
  nonneg_of_laplacianEigenspace_ne_bot G ((mem_laplacianEigSpectrum_iff G μ).mp hμ)

theorem zero_mem_laplacianEigSpectrum (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Nonempty V] :
    (0 : ℝ) ∈ laplacianEigSpectrum G := by
  rw [mem_laplacianEigSpectrum_iff]
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (1 : V → ℝ)
  have hmem : ones ∈ laplacianEigenspace G 0 := by
    rw [mem_laplacianEigenspace_iff_mulVec, neg_zero, zero_smul]
    exact laplacianMatrix_mulVec_one G
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : ones ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) v₀
    simp [ones] at h0
  exact fun hbot ↦ hne (by simpa [hbot] using hmem)

theorem laplacianEigSpectrum_nonempty (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Nonempty V] :
    (laplacianEigSpectrum G).Nonempty :=
  ⟨0, zero_mem_laplacianEigSpectrum G⟩

/-- Positive cardinality of the distinct eigenvalue spectrum of `-Δ` on a nonempty graph. -/
instance instNeZeroCardLaplacianEigSpectrum (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Nonempty V] :
    NeZero (laplacianEigSpectrum G).card :=
  ⟨(Finset.card_pos.mpr (laplacianEigSpectrum_nonempty G)).ne'⟩

/-- The distinct eigenvalues `0 = ω_1² < ω_2² < ... < ω_K²` of `-Δ` in strictly increasing
order. -/
def omegaSq (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Fin (laplacianEigSpectrum G).card → ℝ :=
  (laplacianEigSpectrum G).orderEmbOfFin rfl

theorem omegaSq_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    omegaSq G = (laplacianEigSpectrum G).orderEmbOfFin rfl := rfl

theorem omegaSq_strictMono (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    StrictMono (omegaSq G) := by
  rw [omegaSq_def]
  exact ((laplacianEigSpectrum G).orderEmbOfFin rfl).strictMono

@[simp]
theorem omegaSq_mem_laplacianEigSpectrum (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : Fin (laplacianEigSpectrum G).card) :
    omegaSq G k ∈ laplacianEigSpectrum G := by
  rw [omegaSq_def]
  exact Finset.orderEmbOfFin_mem (laplacianEigSpectrum G) rfl k

theorem mem_laplacianEigSpectrum_iff_exists_omegaSq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (μ : ℝ) :
    μ ∈ laplacianEigSpectrum G ↔ ∃ k, omegaSq G k = μ := by
  rw [omegaSq_def]
  constructor
  · intro hμ
    have hmem : μ ∈ Set.range ((laplacianEigSpectrum G).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hμ
    exact hmem
  · rintro ⟨k, rfl⟩
    exact Finset.orderEmbOfFin_mem (laplacianEigSpectrum G) rfl k

theorem omegaSq_nonneg (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : Fin (laplacianEigSpectrum G).card) :
    0 ≤ omegaSq G k :=
  nonneg_of_mem_laplacianEigSpectrum G (omegaSq_mem_laplacianEigSpectrum G k)

@[simp]
theorem omegaSq_zero_eq_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Nonempty V] :
    omegaSq G 0 = 0 := by
  have hpos : 0 < (laplacianEigSpectrum G).card :=
    Finset.card_pos.mpr (laplacianEigSpectrum_nonempty G)
  change omegaSq G ⟨0, hpos⟩ = 0
  rw [omegaSq_def, Finset.orderEmbOfFin_zero rfl hpos]
  exact le_antisymm
    (Finset.min'_le _ _ (zero_mem_laplacianEigSpectrum G))
    (nonneg_of_mem_laplacianEigSpectrum G (Finset.min'_mem _ _))

theorem omegaSq_zero_eq_zero_of_connected (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] [Nonempty V] (_hG : G.Connected) :
    omegaSq G 0 = 0 :=
  omegaSq_zero_eq_zero G

theorem omegaSq_pos_of_pos (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Nonempty V] {k : Fin (laplacianEigSpectrum G).card} (hk : 0 < k) :
    0 < omegaSq G k :=
  omegaSq_zero_eq_zero G ▸ omegaSq_strictMono G hk

theorem orthogonal_laplacianEigenspace (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {μ ν : ℝ} (hμν : μ ≠ ν) :
    laplacianEigenspace G μ ⟂ laplacianEigenspace G ν := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  have hsymm := isSymmetric_laplacianToCLM G u v
  simp only [ContinuousLinearMap.coe_coe] at hsymm
  rw [(mem_laplacianEigenspace_iff G μ u).mp hu, (mem_laplacianEigenspace_iff G ν v).mp hv,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial] at hsymm
  have hdiff : (-μ - -ν) * ⟪u, v⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (neg_inj.ne.mpr hμν))

theorem laplacianToCLM_starProjection (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (μ : ℝ) (x : EuclideanSpace ℝ V) :
    laplacianToCLM G ((laplacianEigenspace G μ).starProjection x) =
      (-μ) • (laplacianEigenspace G μ).starProjection x :=
  (mem_laplacianEigenspace_iff G μ _).mp ((laplacianEigenspace G μ).starProjection_apply_mem x)

theorem eq_sum_starProjection_laplacianEigenspace (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (x : EuclideanSpace ℝ V) :
    x = ∑ μ ∈ laplacianEigSpectrum G, (laplacianEigenspace G μ).starProjection x := by
  set b := (G.isHermitian_lapMatrix ℝ).eigenvectorBasis
  set s : EuclideanSpace ℝ V :=
    ∑ μ ∈ laplacianEigSpectrum G, (laplacianEigenspace G μ).starProjection x
  suffices hbot : x - s = 0 from (sub_eq_zero.mp hbot)
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  have hbasis : ∀ i : V, ⟪x - s, b i⟫_ℝ = 0 := by
    intro i
    set ν : ℝ := (G.isHermitian_lapMatrix ℝ).eigenvalues i
    have hν : ν ∈ laplacianEigSpectrum G := by
      rw [laplacianEigSpectrum_def]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hbi : b i ∈ laplacianEigenspace G ν := by
      rw [mem_laplacianEigenspace_iff_mulVec, laplacianMatrix_def, Matrix.neg_mulVec,
        (G.isHermitian_lapMatrix ℝ).mulVec_eigenvectorBasis i, neg_smul]
    have hsum_inner : ⟪s, b i⟫_ℝ = ⟪x, b i⟫_ℝ := by
      simp only [s, sum_inner]
      rw [Finset.sum_eq_single ν]
      · have hproj := (laplacianEigenspace G ν).starProjection_inner_eq_zero x (b i) hbi
        rw [inner_sub_left, sub_eq_zero] at hproj
        exact hproj.symm
      · intro μ _ hμν
        exact (Submodule.isOrtho_iff_inner_eq.mp (orthogonal_laplacianEigenspace G hμν)) _
          ((laplacianEigenspace G μ).starProjection_apply_mem x) _ hbi
      · intro hnot
        exact absurd hν hnot
    rw [inner_sub_left, hsum_inner, sub_self]
  have hx_s : x - s = ∑ i : V, ⟪b i, x - s⟫_ℝ • b i := (b.sum_repr' (x - s)).symm
  calc
    ⟪x - s, x - s⟫_ℝ = ⟪x - s, ∑ i : V, ⟪b i, x - s⟫_ℝ • b i⟫_ℝ := by
        nth_rw 2 [hx_s]
    _ = ∑ i : V, ⟪b i, x - s⟫_ℝ * ⟪x - s, b i⟫_ℝ := by
        simp only [inner_sum, inner_smul_right]
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hbasis i, mul_zero]

theorem eq_sum_starProjection_omegaSq (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (x : EuclideanSpace ℝ V) :
    x = ∑ k : Fin (laplacianEigSpectrum G).card,
      (laplacianEigenspace G (omegaSq G k)).starProjection x := by
  conv_lhs => rw [eq_sum_starProjection_laplacianEigenspace G x]
  symm
  refine Finset.sum_bij (fun k _ ↦ omegaSq G k) (fun k _ ↦ omegaSq_mem_laplacianEigSpectrum G k)
    (fun k₁ _ k₂ _ h ↦ (omegaSq_strictMono G).injective h) (fun μ hμ ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨k, rfl⟩ := (mem_laplacianEigSpectrum_iff_exists_omegaSq G μ).mp hμ
  exact ⟨k, Finset.mem_univ k, rfl⟩

theorem iSup_laplacianEigenspace_eq_top (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    ⨆ μ ∈ laplacianEigSpectrum G, laplacianEigenspace G μ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [eq_sum_starProjection_laplacianEigenspace G x]
  exact Submodule.sum_mem _ fun μ hμ ↦ Submodule.mem_iSup_of_mem μ
    (Submodule.mem_iSup_of_mem hμ ((laplacianEigenspace G μ).starProjection_apply_mem x))

theorem norm_sq_eq_sum_starProjection_laplacianEigenspace (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ μ ∈ laplacianEigSpectrum G, ‖(laplacianEigenspace G μ).starProjection x‖ ^ 2 := by
  let p : ℝ → EuclideanSpace ℝ V := fun μ ↦ (laplacianEigenspace G μ).starProjection x
  have hsum : x = ∑ μ ∈ laplacianEigSpectrum G, p μ :=
    eq_sum_starProjection_laplacianEigenspace G x
  calc
    ‖x‖ ^ 2 = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_sq x).symm
    _ = ∑ μ ∈ laplacianEigSpectrum G, ∑ ν ∈ laplacianEigSpectrum G, ⟪p μ, p ν⟫_ℝ := by
        conv_lhs => rw [hsum]
        simp only [sum_inner, inner_sum]
        rw [Finset.sum_comm]
    _ = ∑ μ ∈ laplacianEigSpectrum G, ⟪p μ, p μ⟫_ℝ := by
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        exact Finset.sum_eq_single μ (fun ν _ hνμ ↦
          (Submodule.isOrtho_iff_inner_eq.mp (orthogonal_laplacianEigenspace G hνμ.symm)) _
            ((laplacianEigenspace G μ).starProjection_apply_mem x) _
            ((laplacianEigenspace G ν).starProjection_apply_mem x))
          (fun hnot ↦ absurd hμ hnot)
    _ = ∑ μ ∈ laplacianEigSpectrum G, ‖p μ‖ ^ 2 :=
        Finset.sum_congr rfl fun μ _ ↦ real_inner_self_eq_norm_sq (p μ)

end Spectrum

/-! ### 3. Network Forward Problem, Regularity, and Homogeneous ODEs -/

section ForwardProblem

variable {V : Type*}

/-- Phase-space operator `(x, v) ↦ (v, Δ x - η v)` for the second-order network system. -/
def networkPhaseCLM (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η : ℝ) :
    (EuclideanSpace ℝ V × EuclideanSpace ℝ V) →L[ℝ]
      (EuclideanSpace ℝ V × EuclideanSpace ℝ V) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V))
    ((laplacianToCLM G).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V)) -
      η • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V))

theorem networkPhaseCLM_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η : ℝ) :
    networkPhaseCLM G η =
      ContinuousLinearMap.prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V))
        ((laplacianToCLM G).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V)) -
          η • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V)) := rfl

@[simp]
theorem networkPhaseCLM_apply (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η : ℝ) (z : EuclideanSpace ℝ V × EuclideanSpace ℝ V) :
    networkPhaseCLM G η z = (z.2, laplacianToCLM G z.1 - η • z.2) := rfl

/-- Carathéodory integral solution predicate for `X'' + η X' - Δ X = F` on `[a, b]`. -/
def IsNetworkSolOn (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η : ℝ) (F : ℝ → EuclideanSpace ℝ V) (a b : ℝ)
    (X Vdot : ℝ → EuclideanSpace ℝ V) : Prop :=
  ContinuousOn X (Icc a b) ∧
  ContinuousOn Vdot (Icc a b) ∧
  (∀ t ∈ Icc a b, X t = X a + ∫ s in a..t, Vdot s) ∧
  (∀ t ∈ Icc a b, Vdot t = Vdot a +
    ∫ s in a..t, (laplacianToCLM G (X s) - η • Vdot s + F s))

theorem isNetworkSolOn_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η : ℝ) (F : ℝ → EuclideanSpace ℝ V) (a b : ℝ) (X Vdot : ℝ → EuclideanSpace ℝ V) :
    IsNetworkSolOn G η F a b X Vdot ↔
      ContinuousOn X (Icc a b) ∧
      ContinuousOn Vdot (Icc a b) ∧
      (∀ t ∈ Icc a b, X t = X a + ∫ s in a..t, Vdot s) ∧
      (∀ t ∈ Icc a b, Vdot t = Vdot a +
        ∫ s in a..t, (laplacianToCLM G (X s) - η • Vdot s + F s)) :=
  Iff.rfl

private lemma intervalIntegrable_rhs_of_continuousOn (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (η : ℝ) {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → EuclideanSpace ℝ V} (hF : IntegrableOn F (Ioo a b))
    {X Vdot : ℝ → EuclideanSpace ℝ V} (hX : ContinuousOn X (Icc a b))
    (hV : ContinuousOn Vdot (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s ↦ laplacianToCLM G (X s) - η • Vdot s + F s) volume a t := by
  have hcont : ContinuousOn (fun s ↦ laplacianToCLM G (X s) - η • Vdot s) (Icc a b) :=
    ((laplacianToCLM G).continuous.comp_continuousOn hX).sub (ContinuousOn.const_smul hV η)
  have hsub : uIcc a t ⊆ Icc a b := uIcc_subset_Icc ⟨le_rfl, hab⟩ ht
  have hi1 : IntervalIntegrable (fun s ↦ laplacianToCLM G (X s) - η • Vdot s) volume a t :=
    (hcont.mono hsub).intervalIntegrable
  have hFab : IntervalIntegrable F volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hF
  have hi2 : IntervalIntegrable F volume a t :=
    hFab.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht))
  exact hi1.add hi2

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {a b : ℝ} {f : ℝ → E}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ L (f s)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma integral_prod_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a t : ℝ} {f₁ f₂ : ℝ → E} (hf₁ : IntervalIntegrable f₁ volume a t)
    (hf₂ : IntervalIntegrable f₂ volume a t) :
    ∫ s in a..t, (f₁ s, f₂ s) = (∫ s in a..t, f₁ s, ∫ s in a..t, f₂ s) := by
  have hpair : IntervalIntegrable (fun s ↦ (f₁ s, f₂ s)) volume a t := by
    have heq : (fun s ↦ (f₁ s, f₂ s)) =
        fun s ↦ ContinuousLinearMap.inl ℝ E E (f₁ s) + ContinuousLinearMap.inr ℝ E E (f₂ s) :=
      funext fun s ↦ by simp
    rw [heq]
    exact (intervalIntegrable_clm_comp (ContinuousLinearMap.inl ℝ E E) hf₁).add
      (intervalIntegrable_clm_comp (ContinuousLinearMap.inr ℝ E E) hf₂)
  ext
  · simpa using ((ContinuousLinearMap.fst ℝ E E).intervalIntegral_comp_comm hpair).symm
  · simpa using ((ContinuousLinearMap.snd ℝ E E).intervalIntegral_comp_comm hpair).symm

theorem isNetworkSolOn_iff_picard {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η a b : ℝ} (hab : a ≤ b) {F : ℝ → EuclideanSpace ℝ V}
    (hF : IntegrableOn F (Ioo a b)) {X Vdot : ℝ → EuclideanSpace ℝ V} :
    IsNetworkSolOn G η F a b X Vdot ↔
      ContinuousOn (fun t ↦ (X t, Vdot t)) (Icc a b) ∧
      ∀ t ∈ Icc a b, (X t, Vdot t) =
        ODE.picard (fun s z ↦ networkPhaseCLM G η z + (0, F s)) a (X a, Vdot a)
          (fun s ↦ (X s, Vdot s)) t := by
  rw [isNetworkSolOn_def]
  constructor
  · rintro ⟨hX, hV, hIx, hIv⟩
    refine ⟨hX.prodMk hV, fun t ht ↦ ?_⟩
    rw [ODE.picard_apply]
    have hf₁ : IntervalIntegrable Vdot volume a t :=
      (hV.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht)).intervalIntegrable
    have hf₂ : IntervalIntegrable
        (fun s ↦ laplacianToCLM G (X s) - η • Vdot s + F s) volume a t :=
      intervalIntegrable_rhs_of_continuousOn G η hab hF hX hV ht
    have hprod : ∫ s in a..t, (networkPhaseCLM G η (X s, Vdot s) + (0, F s)) =
        (∫ s in a..t, Vdot s,
          ∫ s in a..t, (laplacianToCLM G (X s) - η • Vdot s + F s)) := by
      simpa only [networkPhaseCLM_apply, Prod.mk_add_mk, add_zero] using integral_prod_pair hf₁ hf₂
    rw [hprod, Prod.mk_add_mk]
    exact Prod.ext (hIx t ht) (hIv t ht)
  · rintro ⟨hZ, hpic⟩
    have hX : ContinuousOn X (Icc a b) := continuous_fst.comp_continuousOn hZ
    have hV : ContinuousOn Vdot (Icc a b) := continuous_snd.comp_continuousOn hZ
    refine ⟨hX, hV, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have ht' := hpic t ht
      rw [ODE.picard_apply] at ht'
      have hf₁ : IntervalIntegrable Vdot volume a t :=
        (hV.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht)).intervalIntegrable
      have hf₂ : IntervalIntegrable
          (fun s ↦ laplacianToCLM G (X s) - η • Vdot s + F s) volume a t :=
        intervalIntegrable_rhs_of_continuousOn G η hab hF hX hV ht
      have hprod : ∫ s in a..t, (networkPhaseCLM G η (X s, Vdot s) + (0, F s)) =
          (∫ s in a..t, Vdot s,
            ∫ s in a..t, (laplacianToCLM G (X s) - η • Vdot s + F s)) := by
        simpa only [networkPhaseCLM_apply, Prod.mk_add_mk, add_zero] using
          integral_prod_pair hf₁ hf₂
      rw [hprod, Prod.mk_add_mk] at ht'
      exact congrArg Prod.fst ht'
    · have ht' := hpic t ht
      rw [ODE.picard_apply] at ht'
      have hf₁ : IntervalIntegrable Vdot volume a t :=
        (hV.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ ht)).intervalIntegrable
      have hf₂ : IntervalIntegrable
          (fun s ↦ laplacianToCLM G (X s) - η • Vdot s + F s) volume a t :=
        intervalIntegrable_rhs_of_continuousOn G η hab hF hX hV ht
      have hprod : ∫ s in a..t, (networkPhaseCLM G η (X s, Vdot s) + (0, F s)) =
          (∫ s in a..t, Vdot s,
            ∫ s in a..t, (laplacianToCLM G (X s) - η • Vdot s + F s)) := by
        simpa only [networkPhaseCLM_apply, Prod.mk_add_mk, add_zero] using
          integral_prod_pair hf₁ hf₂
      rw [hprod, Prod.mk_add_mk] at ht'
      exact congrArg Prod.snd ht'

theorem eqOn_of_isNetworkSolOn {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η a b : ℝ} (hab : a ≤ b) {F : ℝ → EuclideanSpace ℝ V}
    (hF : IntegrableOn F (Ioo a b)) {X₁ Vdot₁ X₂ Vdot₂ : ℝ → EuclideanSpace ℝ V}
    (h₁ : IsNetworkSolOn G η F a b X₁ Vdot₁) (h₂ : IsNetworkSolOn G η F a b X₂ Vdot₂)
    (hX : X₁ a = X₂ a) (hV : Vdot₁ a = Vdot₂ a) :
    EqOn X₁ X₂ (Icc a b) ∧ EqOn Vdot₁ Vdot₂ (Icc a b) := by
  obtain ⟨hc₁, hp₁⟩ := (isNetworkSolOn_iff_picard hab hF).mp h₁
  obtain ⟨hc₂, hp₂⟩ := (isNetworkSolOn_iff_picard hab hF).mp h₂
  have hp₂' : ∀ t ∈ Icc a b, (X₂ t, Vdot₂ t) =
      ODE.picard (fun s z ↦ networkPhaseCLM G η z + (0, F s)) a (X₁ a, Vdot₁ a)
        (fun s ↦ (X₂ s, Vdot₂ s)) t := by
    rw [hX, hV]
    exact hp₂
  have hFinr : IntegrableOn (fun s ↦ ((0 : EuclideanSpace ℝ V), F s)) (Ioo a b) := by
    have heq : (fun s ↦ ((0 : EuclideanSpace ℝ V), F s)) =
        fun s ↦ ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V) (F s) :=
      funext fun s ↦ rfl
    rw [heq]
    exact (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V)).integrable_comp hF
  have heq := TauCeti.eqOn_of_forall_mem_Icc_eq_picard
    (M := fun _ ↦ networkPhaseCLM G η) (K := ‖networkPhaseCLM G η‖)
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ le_rfl) hFinr hc₁ hc₂ hp₁ hp₂'
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

theorem forwardProblem_existsUnique (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (η : ℝ) {a b : ℝ} (hab : a ≤ b) {F : ℝ → EuclideanSpace ℝ V}
    (hF : IntegrableOn F (Ioo a b)) (X₀ Xbar₀ : EuclideanSpace ℝ V) :
    ∃ X Vdot : ℝ → EuclideanSpace ℝ V,
      IsNetworkSolOn G η F a b X Vdot ∧ X a = X₀ ∧ Vdot a = Xbar₀ ∧
      ∀ X' Vdot', IsNetworkSolOn G η F a b X' Vdot' → X' a = X₀ → Vdot' a = Xbar₀ →
        EqOn X' X (Icc a b) ∧ EqOn Vdot' Vdot (Icc a b) := by
  have hFinr : IntegrableOn (fun s ↦ ((0 : EuclideanSpace ℝ V), F s)) (Ioo a b) := by
    have heq : (fun s ↦ ((0 : EuclideanSpace ℝ V), F s)) =
        fun s ↦ ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V) (F s) :=
      funext fun s ↦ rfl
    rw [heq]
    exact (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V)).integrable_comp hF
  obtain ⟨Z, hZc, hZa, hZpic⟩ := TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard
    (M := fun _ ↦ networkPhaseCLM G η) (K := ‖networkPhaseCLM G η‖)
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ le_rfl) hFinr (X₀, Xbar₀)
  refine ⟨fun t ↦ (Z t).1, fun t ↦ (Z t).2, ?_, congrArg Prod.fst hZa, congrArg Prod.snd hZa,
    fun X' Vdot' hsol' hX' hV' ↦ ?_⟩
  · rw [isNetworkSolOn_iff_picard hab hF, hZa]
    exact ⟨hZc, hZpic⟩
  · refine eqOn_of_isNetworkSolOn hab hF hsol' ?_ (hX'.trans (congrArg Prod.fst hZa).symm)
      (hV'.trans (congrArg Prod.snd hZa).symm)
    rw [isNetworkSolOn_iff_picard hab hF, hZa]
    exact ⟨hZc, hZpic⟩

theorem memLp_of_forall_memLp [Fintype V] {a b : ℝ} {F : ℝ → EuclideanSpace ℝ V}
    (hF : ∀ n : V, MemLp (fun t ↦ F t n) 2 (volume.restrict (Ioo a b))) :
    MemLp F 2 (volume.restrict (Ioo a b)) := by
  classical
  let e : V → EuclideanSpace ℝ V := EuclideanSpace.basisFun V ℝ
  have hsum : F = ∑ n : V, fun t ↦ (F t n) • e n := by
    ext t i
    simp only [e, Finset.sum_apply, EuclideanSpace.basisFun_apply]
    simp [Pi.single_apply]
  rw [hsum]
  have hmem : ∀ s : Finset V,
      MemLp (∑ n ∈ s, fun t ↦ (F t n) • e n) 2 (volume.restrict (Ioo a b)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        simp [MemLp.zero]
    | @insert n s hn ih =>
        rw [Finset.sum_insert hn]
        exact ((ContinuousLinearMap.toSpanSingleton ℝ (e n)).comp_memLp' (hF n)).add ih
  exact hmem Finset.univ

theorem integrableOn_of_memLp [Fintype V] {a b : ℝ} {F : ℝ → EuclideanSpace ℝ V}
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) :
    IntegrableOn F (Ioo a b) :=
  hF.integrable (by norm_num)

theorem integrableOn_of_forall_memLp [Fintype V] {a b : ℝ} {F : ℝ → EuclideanSpace ℝ V}
    (hF : ∀ n : V, MemLp (fun t ↦ F t n) 2 (volume.restrict (Ioo a b))) :
    IntegrableOn F (Ioo a b) :=
  integrableOn_of_memLp (memLp_of_forall_memLp hF)

theorem forwardProblem_existsUnique_of_memLp (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (η : ℝ) {a b : ℝ} (hab : a ≤ b) {F : ℝ → EuclideanSpace ℝ V}
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (X₀ Xbar₀ : EuclideanSpace ℝ V) :
    ∃ X Vdot : ℝ → EuclideanSpace ℝ V,
      IsNetworkSolOn G η F a b X Vdot ∧ X a = X₀ ∧ Vdot a = Xbar₀ ∧
      ∀ X' Vdot', IsNetworkSolOn G η F a b X' Vdot' → X' a = X₀ → Vdot' a = Xbar₀ →
        EqOn X' X (Icc a b) ∧ EqOn Vdot' Vdot (Icc a b) :=
  forwardProblem_existsUnique G η hab (integrableOn_of_memLp hF) X₀ Xbar₀

theorem forwardProblem_existsUnique_of_forall_memLp (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (η : ℝ) {a b : ℝ} (hab : a ≤ b) {F : ℝ → EuclideanSpace ℝ V}
    (hF : ∀ n : V, MemLp (fun t ↦ F t n) 2 (volume.restrict (Ioo a b)))
    (X₀ Xbar₀ : EuclideanSpace ℝ V) :
    ∃ X Vdot : ℝ → EuclideanSpace ℝ V,
      IsNetworkSolOn G η F a b X Vdot ∧ X a = X₀ ∧ Vdot a = Xbar₀ ∧
      ∀ X' Vdot', IsNetworkSolOn G η F a b X' Vdot' → X' a = X₀ → Vdot' a = Xbar₀ →
        EqOn X' X (Icc a b) ∧ EqOn Vdot' Vdot (Icc a b) :=
  forwardProblem_existsUnique G η hab (integrableOn_of_forall_memLp hF) X₀ Xbar₀

theorem IsNetworkSolOn.zero (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η a b : ℝ) :
    IsNetworkSolOn G η 0 a b 0 0 := by
  rw [isNetworkSolOn_def]
  refine ⟨continuousOn_const, continuousOn_const, fun t _ ↦ by simp, fun t _ ↦ by simp⟩

theorem IsNetworkSolOn.smul {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {η a b : ℝ} {F X Vdot : ℝ → EuclideanSpace ℝ V} (c : ℝ)
    (h : IsNetworkSolOn G η F a b X Vdot) :
    IsNetworkSolOn G η (c • F) a b (c • X) (c • Vdot) := by
  rw [isNetworkSolOn_def] at h ⊢
  rcases h with ⟨hX, hV, hIx, hIv⟩
  refine ⟨hX.const_smul c, hV.const_smul c, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [Pi.smul_apply]
    rw [hIx t ht, smul_add, intervalIntegral.integral_smul]
  · simp only [Pi.smul_apply]
    rw [hIv t ht, smul_add, ← intervalIntegral.integral_smul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [map_smul, smul_comm η c (Vdot s), ← smul_sub, ← smul_add]

theorem IsNetworkSolOn.neg {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {η a b : ℝ} {F X Vdot : ℝ → EuclideanSpace ℝ V}
    (h : IsNetworkSolOn G η F a b X Vdot) :
    IsNetworkSolOn G η (-F) a b (-X) (-Vdot) := by
  simpa using h.smul (-1 : ℝ)

theorem IsNetworkSolOn.add {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {η a b : ℝ} {F₁ F₂ X₁ V₁ X₂ V₂ : ℝ → EuclideanSpace ℝ V}
    (hF₁ : IntegrableOn F₁ (Ioo a b)) (hF₂ : IntegrableOn F₂ (Ioo a b))
    (h₁ : IsNetworkSolOn G η F₁ a b X₁ V₁) (h₂ : IsNetworkSolOn G η F₂ a b X₂ V₂) :
    IsNetworkSolOn G η (F₁ + F₂) a b (X₁ + X₂) (V₁ + V₂) := by
  rw [isNetworkSolOn_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨hX₁, hV₁, hIx₁, hIv₁⟩
  rcases h₂ with ⟨hX₂, hV₂, hIx₂, hIv₂⟩
  refine ⟨hX₁.add hX₂, hV₁.add hV₂, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hab : a ≤ b := ht.1.trans ht.2
    have hsub : uIcc a t ⊆ Icc a b := uIcc_subset_Icc ⟨le_rfl, hab⟩ ht
    have hi₁ : IntervalIntegrable V₁ volume a t := (hV₁.mono hsub).intervalIntegrable
    have hi₂ : IntervalIntegrable V₂ volume a t := (hV₂.mono hsub).intervalIntegrable
    simp only [Pi.add_apply]
    rw [hIx₁ t ht, hIx₂ t ht, intervalIntegral.integral_add hi₁ hi₂]
    abel
  · have hab : a ≤ b := ht.1.trans ht.2
    have hi₁ := intervalIntegrable_rhs_of_continuousOn G η hab hF₁ hX₁ hV₁ ht
    have hi₂ := intervalIntegrable_rhs_of_continuousOn G η hab hF₂ hX₂ hV₂ ht
    simp only [Pi.add_apply, map_add, smul_add]
    rw [hIv₁ t ht, hIv₂ t ht, add_add_add_comm, ← intervalIntegral.integral_add hi₁ hi₂]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    abel

theorem IsNetworkSolOn.sub {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {η a b : ℝ} {F₁ F₂ X₁ V₁ X₂ V₂ : ℝ → EuclideanSpace ℝ V}
    (hF₁ : IntegrableOn F₁ (Ioo a b)) (hF₂ : IntegrableOn F₂ (Ioo a b))
    (h₁ : IsNetworkSolOn G η F₁ a b X₁ V₁) (h₂ : IsNetworkSolOn G η F₂ a b X₂ V₂) :
    IsNetworkSolOn G η (F₁ - F₂) a b (X₁ - X₂) (V₁ - V₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  exact h₁.add (G := G) hF₁ hF₂.neg h₂.neg

theorem IsNetworkSolOn.congr_ae_forcing {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η a b : ℝ} {F₁ F₂ X Vdot : ℝ → EuclideanSpace ℝ V}
    (hF : F₁ =ᵐ[volume.restrict (Ioo a b)] F₂) (h : IsNetworkSolOn G η F₁ a b X Vdot) :
    IsNetworkSolOn G η F₂ a b X Vdot := by
  rw [isNetworkSolOn_def] at h ⊢
  rcases h with ⟨hX, hV, hIx, hIv⟩
  refine ⟨hX, hV, hIx, fun t ht ↦ ?_⟩
  rw [hIv t ht]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hIoc : ∀ᵐ s ∂volume.restrict (Ioc a b), F₁ s = F₂ s :=
    (Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b))).symm ▸ hF
  rw [ae_restrict_iff' measurableSet_Ioc] at hIoc
  filter_upwards [hIoc] with s hs hst
  rw [uIoc_of_le ht.1] at hst
  rw [hs ⟨hst.1, hst.2.trans ht.2⟩]

theorem IsNetworkSolOn.mono {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {η a b c d : ℝ} (hsub : Icc c d ⊆ Icc a b) {F : ℝ → EuclideanSpace ℝ V}
    (hF : IntegrableOn F (Ioo a b)) {X Vdot : ℝ → EuclideanSpace ℝ V}
    (h : IsNetworkSolOn G η F a b X Vdot) :
    IsNetworkSolOn G η F c d X Vdot := by
  rw [isNetworkSolOn_def] at h ⊢
  rcases h with ⟨hX, hV, hIx, hIv⟩
  refine ⟨hX.mono hsub, hV.mono hsub, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hc : c ∈ Icc a b := hsub ⟨le_rfl, ht.1.trans ht.2⟩
    have ht' : t ∈ Icc a b := hsub ht
    have hab : a ≤ b := hc.1.trans hc.2
    have hi_ac : IntervalIntegrable Vdot volume a c :=
      (hV.mono (uIcc_subset_Icc ⟨le_rfl, hab⟩ hc)).intervalIntegrable
    have hi_ct : IntervalIntegrable Vdot volume c t :=
      (hV.mono (uIcc_subset_Icc hc ht')).intervalIntegrable
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_ac hi_ct
    rw [hIx t ht', hIx c hc, ← hsplit]
    abel
  · have hc : c ∈ Icc a b := hsub ⟨le_rfl, ht.1.trans ht.2⟩
    have ht' : t ∈ Icc a b := hsub ht
    have hab : a ≤ b := hc.1.trans hc.2
    have hi_ac := intervalIntegrable_rhs_of_continuousOn G η hab hF hX hV hc
    have hct : IntervalIntegrable
        (fun s ↦ laplacianToCLM G (X s) - η • Vdot s + F s) volume c t := by
      have hcont : ContinuousOn (fun s ↦ laplacianToCLM G (X s) - η • Vdot s) (Icc a b) :=
        ((laplacianToCLM G).continuous.comp_continuousOn hX).sub (ContinuousOn.const_smul hV η)
      have hi1 : IntervalIntegrable (fun s ↦ laplacianToCLM G (X s) - η • Vdot s) volume c t :=
        (hcont.mono (uIcc_subset_Icc hc ht')).intervalIntegrable
      have hFab : IntervalIntegrable F volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hF
      have hi2 : IntervalIntegrable F volume c t :=
        hFab.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hc) (Icc_subset_uIcc ht'))
      exact hi1.add hi2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_ac hct
    rw [hIv t ht', hIv c hc, ← hsplit]
    abel

theorem hasDerivWithinAt_of_isNetworkSolOn {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η a b : ℝ} (hab : a < b) {F X Vdot : ℝ → EuclideanSpace ℝ V}
    (h : IsNetworkSolOn G η F a b X Vdot) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt X (Vdot t) (Icc a b) t := by
  rw [isNetworkSolOn_def] at h
  rcases h with ⟨_, hV, hIx, _⟩
  have hI : IntervalIntegrable Vdot volume a t :=
    (hV.mono (uIcc_subset_Icc ⟨le_rfl, hab.le⟩ ht)).intervalIntegrable
  have hfact : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hd : HasDerivWithinAt (fun s ↦ X a + ∫ u in a..s, Vdot u) (Vdot t) (Icc a b) t := by
    have hcont : ContinuousWithinAt Vdot (Icc a b) t := hV t ht
    have hmeas : StronglyMeasurableAtFilter Vdot (𝓝[Icc a b] t) volume :=
      hV.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    exact (intervalIntegral.integral_hasDerivWithinAt_right hI hmeas hcont).const_add (X a)
  exact hd.congr (fun s hs ↦ hIx s hs) (hIx t ht)

theorem hasDerivAt_of_isNetworkSolOn {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η a b : ℝ} {F X Vdot : ℝ → EuclideanSpace ℝ V}
    (h : IsNetworkSolOn G η F a b X Vdot) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt X (Vdot t) t := by
  have hab : a < b := ht.1.trans ht.2
  exact (hasDerivWithinAt_of_isNetworkSolOn hab h (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

theorem mem_wkp_two_of_isNetworkSolOn {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η a b : ℝ} (hab : a < b) {F : ℝ → EuclideanSpace ℝ V}
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) {X Vdot : ℝ → EuclideanSpace ℝ V}
    (h : IsNetworkSolOn G η F a b X Vdot) (n : V) :
    ∃ w : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ X t n) ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo a b)] (fun t ↦ Vdot t n) ∧
      (fun t ↦ TauCeti.Wkp.iteratedGradient 1 w t 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun t ↦ (laplacianToCLM G (X t) - η • Vdot t + F t) n) := by
  have hFint : IntegrableOn F (Ioo a b) := integrableOn_of_memLp hF
  rw [isNetworkSolOn_def] at h
  rcases h with ⟨hX, hV, hIx, hIv⟩
  let proj : EuclideanSpace ℝ V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : V ↦ ℝ) n
  let u : ℝ → ℝ := fun t ↦ X t n
  let u' : ℝ → ℝ := fun t ↦ Vdot t n
  let u'' : ℝ → ℝ := fun t ↦ (laplacianToCLM G (X t) - η • Vdot t + F t) n
  have hu_mem : MemLp u 2 (volume.restrict (Ioo a b)) :=
    (proj.continuous.comp_continuousOn hX).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hu'_mem : MemLp u' 2 (volume.restrict (Ioo a b)) :=
    (proj.continuous.comp_continuousOn hV).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hu''_mem : MemLp u'' 2 (volume.restrict (Ioo a b)) := by
    have hcont : ContinuousOn (fun t ↦ laplacianToCLM G (X t) - η • Vdot t) (Icc a b) :=
      ((laplacianToCLM G).continuous.comp_continuousOn hX).sub (ContinuousOn.const_smul hV η)
    have hmem1 : MemLp (fun t ↦ laplacianToCLM G (X t) - η • Vdot t) 2
        (volume.restrict (Ioo a b)) :=
      hcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2
    exact proj.comp_memLp' (hmem1.add hF)
  have hu'_int : IntegrableOn u' (Ioo a b) := hu'_mem.integrable (by norm_num)
  have hu''_int : IntegrableOn u'' (Ioo a b) := hu''_mem.integrable (by norm_num)
  have hd₁ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1 := by
    have hprim := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
      (v := (1 : ℝ)) (u a)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hu'_int)
    refine (hprim.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add u'))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hi : IntervalIntegrable Vdot volume a t :=
      (hV.mono (uIcc_subset_Icc ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self ht))).intervalIntegrable
    have hcomm := proj.intervalIntegral_comp_comm hi
    change proj (X a) + ∫ s in a..t, proj (Vdot s) = proj (X t)
    rw [hcomm, ← map_add, ← hIx t (Ioo_subset_Icc_self ht)]
  have hd₂ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u' u'' 1 := by
    have hprim := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
      (v := (1 : ℝ)) (u' a)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hu''_int)
    refine (hprim.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add u''))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hi :=
      intervalIntegrable_rhs_of_continuousOn G η hab.le hFint hX hV (Ioo_subset_Icc_self ht)
    have hcomm := proj.intervalIntegral_comp_comm hi
    change proj (Vdot a) + ∫ s in a..t, proj (laplacianToCLM G (X s) - η • Vdot s + F s) =
      proj (Vdot t)
    rw [hcomm, ← map_add, ← hIv t (Ioo_subset_Icc_self ht)]
  exact TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hu_mem hu'_mem hu''_mem hd₁ hd₂

theorem mem_wkp_two_of_isNetworkSolOn_of_forall_memLp {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {η a b : ℝ} (hab : a < b)
    {F : ℝ → EuclideanSpace ℝ V}
    (hF : ∀ m : V, MemLp (fun t ↦ F t m) 2 (volume.restrict (Ioo a b)))
    {X Vdot : ℝ → EuclideanSpace ℝ V} (h : IsNetworkSolOn G η F a b X Vdot) (n : V) :
    ∃ w : TauCeti.Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo a b)] (fun t ↦ X t n) ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo a b)] (fun t ↦ Vdot t n) ∧
      (fun t ↦ TauCeti.Wkp.iteratedGradient 1 w t 1) =ᵐ[volume.restrict (Ioo a b)]
        (fun t ↦ (laplacianToCLM G (X t) - η • Vdot t + F t) n) :=
  mem_wkp_two_of_isNetworkSolOn hab (memLp_of_forall_memLp hF) h n

/-- Global classical `C²` solution predicate for the homogeneous equation
`X'' + η X' - Δ X = 0`. -/
def IsHomogNetworkSol (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η : ℝ) (X : ℝ → EuclideanSpace ℝ V) : Prop :=
  ContDiff ℝ 2 X ∧ ∀ t : ℝ, iteratedDeriv 2 X t + η • deriv X t - laplacianToCLM G (X t) = 0

theorem isHomogNetworkSol_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (η : ℝ) (X : ℝ → EuclideanSpace ℝ V) :
    IsHomogNetworkSol G η X ↔
      ContDiff ℝ 2 X ∧ ∀ t : ℝ, iteratedDeriv 2 X t + η • deriv X t - laplacianToCLM G (X t) = 0 :=
  Iff.rfl

/-- Local classical `C²` solution predicate on a set `s ⊆ ℝ` for `X'' + η X' - Δ X = 0`. -/
def IsHomogNetworkSolOn (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η : ℝ) (s : Set ℝ) (X : ℝ → EuclideanSpace ℝ V) : Prop :=
  (∀ t ∈ s, ContDiffAt ℝ 2 X t) ∧
  ∀ t ∈ s, iteratedDeriv 2 X t + η • deriv X t - laplacianToCLM G (X t) = 0

theorem isHomogNetworkSolOn_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (η : ℝ) (s : Set ℝ) (X : ℝ → EuclideanSpace ℝ V) :
    IsHomogNetworkSolOn G η s X ↔
      (∀ t ∈ s, ContDiffAt ℝ 2 X t) ∧
      ∀ t ∈ s, iteratedDeriv 2 X t + η • deriv X t - laplacianToCLM G (X t) = 0 :=
  Iff.rfl

/-- Explicit global homogeneous solution `t ↦ (exp(t • A) (X₀, Xbar₀)).1` with initial
state `(X₀, Xbar₀)`. -/
def homogNetworkSol (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η : ℝ) (X₀ Xbar₀ : EuclideanSpace ℝ V) (t : ℝ) : EuclideanSpace ℝ V :=
  (NormedSpace.exp (t • networkPhaseCLM G η) (X₀, Xbar₀)).1

theorem homogNetworkSol_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η : ℝ) (X₀ Xbar₀ : EuclideanSpace ℝ V) (t : ℝ) :
    homogNetworkSol G η X₀ Xbar₀ t =
      (NormedSpace.exp (t • networkPhaseCLM G η) (X₀, Xbar₀)).1 := rfl

@[simp]
theorem homogNetworkSol_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (η : ℝ) (X₀ Xbar₀ : EuclideanSpace ℝ V) :
    homogNetworkSol G η X₀ Xbar₀ 0 = X₀ := by
  rw [homogNetworkSol_def, zero_smul, NormedSpace.exp_zero]
  rfl

private lemma hasDerivAt_exp_phase_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (z₀ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) z₀) (A (NormedSpace.exp (t • A) z₀)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have h2 := h1.clm_apply (hasDerivAt_const t z₀)
  simpa using h2

private lemma contDiff_exp_phase_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (z₀ : E) :
    ContDiff ℝ 2 (fun s : ℝ ↦ NormedSpace.exp (s • A) z₀) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) z₀)
      (A (NormedSpace.exp (t • A) z₀)) t :=
    hasDerivAt_exp_phase_apply A z₀
  have h0 : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A) z₀) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have h1 : ContDiff ℝ 1 (fun s : ℝ ↦ NormedSpace.exp (s • A) z₀) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hd t).differentiableAt, by simp, ?_⟩
    rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiff_zero]
    have hderiv_eq : deriv (fun s : ℝ ↦ NormedSpace.exp (s • A) z₀) =
        fun t ↦ A (NormedSpace.exp (t • A) z₀) :=
      funext fun t ↦ (hd t).deriv
    rw [hderiv_eq]
    exact A.continuous.comp h0
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hd t).differentiableAt, by simp, ?_⟩
  have hderiv_eq : deriv (fun s : ℝ ↦ NormedSpace.exp (s • A) z₀) =
      fun t ↦ A (NormedSpace.exp (t • A) z₀) :=
    funext fun t ↦ (hd t).deriv
  rw [hderiv_eq]
  exact A.contDiff.comp h1

private lemma exp_smul_mul_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  have hcomm : Commute (t • A) ((-t) • A) := (Commute.refl A).smul_left t |>.smul_right (-t)
  have hrad : ∀ x : E →L[ℝ] E,
      x ∈ Metric.eball (0 : E →L[ℝ] E) (NormedSpace.expSeries ℝ (E →L[ℝ] E)).radius := fun x ↦
    (NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball hcomm (hrad _) (hrad _),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

theorem hasDerivAt_homogNetworkSol (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (η : ℝ) (X₀ Xbar₀ : EuclideanSpace ℝ V) (t : ℝ) :
    HasDerivAt (homogNetworkSol G η X₀ Xbar₀)
      (NormedSpace.exp (t • networkPhaseCLM G η) (X₀, Xbar₀)).2 t := by
  have hd := hasDerivAt_exp_phase_apply (networkPhaseCLM G η) (X₀, Xbar₀) t
  exact (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ V)
    (EuclideanSpace ℝ V)).hasFDerivAt.comp_hasDerivAt t hd

theorem deriv_homogNetworkSol (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (η : ℝ) (X₀ Xbar₀ : EuclideanSpace ℝ V) (t : ℝ) :
    deriv (homogNetworkSol G η X₀ Xbar₀) t =
      (NormedSpace.exp (t • networkPhaseCLM G η) (X₀, Xbar₀)).2 :=
  (hasDerivAt_homogNetworkSol G η X₀ Xbar₀ t).deriv

@[simp]
theorem deriv_homogNetworkSol_zero (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (η : ℝ) (X₀ Xbar₀ : EuclideanSpace ℝ V) :
    deriv (homogNetworkSol G η X₀ Xbar₀) 0 = Xbar₀ := by
  rw [deriv_homogNetworkSol, zero_smul, NormedSpace.exp_zero]
  rfl

theorem isHomogNetworkSol_homogNetworkSol (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (η : ℝ) (X₀ Xbar₀ : EuclideanSpace ℝ V) :
    IsHomogNetworkSol G η (homogNetworkSol G η X₀ Xbar₀) := by
  rw [isHomogNetworkSol_def]
  have hC2 : ContDiff ℝ 2 (homogNetworkSol G η X₀ Xbar₀) := by
    change ContDiff ℝ 2
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V)) ∘
        fun s : ℝ ↦ NormedSpace.exp (s • networkPhaseCLM G η) (X₀, Xbar₀))
    exact (ContinuousLinearMap.fst ℝ _ _).contDiff.comp
      (contDiff_exp_phase_apply (networkPhaseCLM G η) (X₀, Xbar₀))
  refine ⟨hC2, fun t ↦ ?_⟩
  have hd2 : HasDerivAt (deriv (homogNetworkSol G η X₀ Xbar₀))
      (laplacianToCLM G (homogNetworkSol G η X₀ Xbar₀ t) -
        η • deriv (homogNetworkSol G η X₀ Xbar₀) t) t := by
    have heq : deriv (homogNetworkSol G η X₀ Xbar₀) =
        fun s ↦ (NormedSpace.exp (s • networkPhaseCLM G η) (X₀, Xbar₀)).2 :=
      funext (deriv_homogNetworkSol G η X₀ Xbar₀)
    rw [heq]
    have hd := hasDerivAt_exp_phase_apply (networkPhaseCLM G η) (X₀, Xbar₀) t
    exact (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ V)
      (EuclideanSpace ℝ V)).hasFDerivAt.comp_hasDerivAt t hd
  have hiter : iteratedDeriv 2 (homogNetworkSol G η X₀ Xbar₀) t =
      laplacianToCLM G (homogNetworkSol G η X₀ Xbar₀ t) -
        η • deriv (homogNetworkSol G η X₀ Xbar₀) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]
  rw [hiter]
  abel

theorem eqOn_homogNetworkSol_of_isHomogNetworkSolOn {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {η T0 : ℝ} (hT0 : 0 < T0)
    {X : ℝ → EuclideanSpace ℝ V} {Xbar0 : EuclideanSpace ℝ V}
    (hcont : ContinuousOn X (Ico 0 T0)) (hderiv0 : HasDerivWithinAt X Xbar0 (Ici 0) 0)
    (hsol : IsHomogNetworkSolOn G η (Ioo 0 T0) X) :
    EqOn X (homogNetworkSol G η (X 0) Xbar0) (Ico 0 T0) ∧
      ∀ t ∈ Ioo 0 T0, deriv X t = deriv (homogNetworkSol G η (X 0) Xbar0) t := by
  rw [isHomogNetworkSolOn_def] at hsol
  rcases hsol with ⟨hC2, hode⟩
  have hC2_on : ContDiffOn ℝ 2 X (Ioo 0 T0) := fun t ht ↦ (hC2 t ht).contDiffWithinAt
  have hdX_on : ContDiffOn ℝ 1 (deriv X) (Ioo 0 T0) :=
    hC2_on.deriv_of_isOpen isOpen_Ioo (by norm_num)
  set A := networkPhaseCLM G η
  let Z : ℝ → EuclideanSpace ℝ V × EuclideanSpace ℝ V := fun t ↦ (X t, deriv X t)
  let W : ℝ → EuclideanSpace ℝ V × EuclideanSpace ℝ V :=
    fun t ↦ NormedSpace.exp ((-t) • A) (Z t)
  have hWderiv : ∀ t ∈ Ioo 0 T0, HasDerivAt W 0 t := by
    intro t ht
    have htC2 : ContDiffAt ℝ 2 X t := hC2 t ht
    have hX_d : HasDerivAt X (deriv X t) t :=
      (htC2.differentiableAt (by norm_num)).hasDerivAt
    have hdX_C1 : ContDiffAt ℝ 1 (deriv X) t :=
      (hdX_on t ht).contDiffAt (isOpen_Ioo.mem_nhds ht)
    have hdX_d : HasDerivAt (deriv X) (iteratedDeriv 2 X t) t := by
      have hdiff : DifferentiableAt ℝ (deriv X) t := hdX_C1.differentiableAt one_ne_zero
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdiff.hasDerivAt
    have hZ_d : HasDerivAt Z (A (Z t)) t := by
      have hode_t : iteratedDeriv 2 X t = laplacianToCLM G (X t) - η • deriv X t :=
        eq_sub_of_add_eq (sub_eq_zero.mp (hode t ht))
      change HasDerivAt Z (deriv X t, laplacianToCLM G (X t) - η • deriv X t) t
      rw [← hode_t]
      exact hX_d.prodMk hdX_d
    have hexp_d : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A))
        (-(NormedSpace.exp ((-t) • A) * A)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
          (NormedSpace.exp ((-t) • A) * A) (-t) :=
        hasDerivAt_exp_smul_const A (-t)
      have h2 := HasDerivAt.scomp t h1 (hasDerivAt_id t).neg
      simpa only [Function.comp_def, id_eq, neg_smul, one_smul] using h2
    have hprod := hexp_d.clm_apply hZ_d
    have hzero : (-(NormedSpace.exp ((-t) • A) * A)) (Z t) +
        NormedSpace.exp ((-t) • A) (A (Z t)) = 0 :=
      neg_add_cancel _
    exact hzero ▸ hprod
  have hWconst : ∀ t ∈ Ioo 0 T0, W t = W (T0 / 2) := by
    intro t ht
    have hconv : Convex ℝ (Ioo 0 T0) := convex_Ioo 0 T0
    exact hconv.is_const_of_fderivWithin_eq_zero
      (fun x hx ↦ (hWderiv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hWderiv x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_Ioo.uniqueDiffWithinAt hx)]
        simp only [ContinuousLinearMap.toSpanSingleton_zero])
      ht ⟨by linarith, by linarith⟩
  set Z₀ := W (T0 / 2)
  have hZeq : ∀ t ∈ Ioo 0 T0, Z t = NormedSpace.exp (t • A) Z₀ := by
    intro t ht
    have hinv : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 :=
      exp_smul_mul_exp_neg_smul A t
    calc
      Z t = (1 : (EuclideanSpace ℝ V × EuclideanSpace ℝ V) →L[ℝ] _) (Z t) := rfl
      _ = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) (Z t) := by rw [hinv]
      _ = NormedSpace.exp (t • A) (W t) := rfl
      _ = NormedSpace.exp (t • A) Z₀ := by rw [hWconst t ht]
  have hX_Ioo : ∀ t ∈ Ioo 0 T0, X t = (NormedSpace.exp (t • A) Z₀).1 :=
    fun t ht ↦ congrArg Prod.fst (hZeq t ht)
  have hZ₀_fst : Z₀.1 = X 0 := by
    have htend1 : Tendsto (fun t : ℝ ↦ (NormedSpace.exp (t • A) Z₀).1) (𝓝[>] 0) (𝓝 Z₀.1) := by
      have hc : Continuous (fun t : ℝ ↦ (NormedSpace.exp (t • A) Z₀).1) :=
        continuous_fst.comp (contDiff_exp_phase_apply A Z₀).continuous
      simpa only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have htend2 : Tendsto X (𝓝[>] 0) (𝓝 (X 0)) :=
      (hcont 0 (left_mem_Ico.mpr hT0)).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hT0) Ioo_subset_Ico_self))
    have hev : (fun t : ℝ ↦ (NormedSpace.exp (t • A) Z₀).1) =ᶠ[𝓝[>] 0] X := by
      filter_upwards [Ioo_mem_nhdsGT hT0] with t ht
      exact (hX_Ioo t ht).symm
    exact tendsto_nhds_unique (htend1.congr' hev) htend2
  have hZ₀_snd : Z₀.2 = Xbar0 := by
    let g : ℝ → EuclideanSpace ℝ V := fun t ↦ (NormedSpace.exp (t • A) Z₀).1
    have hg_d : HasDerivAt g Z₀.2 0 := by
      have hd := hasDerivAt_exp_phase_apply A Z₀ 0
      have hfst := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ V)
        (EuclideanSpace ℝ V)).hasFDerivAt.comp_hasDerivAt 0 hd
      rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hfst
      exact hfst
    have hg_ev : g =ᶠ[𝓝[≥] 0] X := by
      filter_upwards [Ico_mem_nhdsGE hT0] with t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · simp [g, hZ₀_fst]
      · exact (hX_Ioo t ⟨hpos, ht.2⟩).symm
    have hX_d' : HasDerivWithinAt X Z₀.2 (Ici 0) 0 :=
      hg_d.hasDerivWithinAt.congr_of_eventuallyEq hg_ev.symm (by simp [g, hZ₀_fst])
    exact (hX_d'.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hderiv0.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hZ₀ : Z₀ = (X 0, Xbar0) := Prod.ext hZ₀_fst hZ₀_snd
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simp [homogNetworkSol_zero]
    · rw [homogNetworkSol_def, ← hZ₀]
      exact hX_Ioo t ⟨hpos, ht.2⟩
  · have hZ_snd := congrArg Prod.snd (hZeq t ht)
    rw [hZ₀] at hZ_snd
    rw [deriv_homogNetworkSol]
    exact hZ_snd

theorem eq_homogNetworkSol_of_isHomogNetworkSol {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η : ℝ} {X : ℝ → EuclideanSpace ℝ V}
    (hsol : IsHomogNetworkSol G η X) :
    X = homogNetworkSol G η (X 0) (deriv X 0) := by
  rw [isHomogNetworkSol_def] at hsol
  rcases hsol with ⟨hC2, hode⟩
  have hdX_C1 : ContDiff ℝ 1 (deriv X) :=
    contDiffOn_univ.mp (hC2.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num))
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ (X s, deriv X s))
      (networkPhaseCLM G η (X t, deriv X t)) t := fun t ↦ by
    have hX_d : HasDerivAt X (deriv X t) t :=
      ((hC2.contDiffAt (x := t)).differentiableAt (by norm_num)).hasDerivAt
    have hdX_d : HasDerivAt (deriv X) (iteratedDeriv 2 X t) t := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using
        ((hdX_C1.contDiffAt (x := t)).differentiableAt one_ne_zero).hasDerivAt
    have hode_t : iteratedDeriv 2 X t = laplacianToCLM G (X t) - η • deriv X t :=
      eq_sub_of_add_eq (sub_eq_zero.mp (hode t))
    change HasDerivAt (fun s ↦ (X s, deriv X s))
      (deriv X t, laplacianToCLM G (X t) - η • deriv X t) t
    rw [← hode_t]
    exact hX_d.prodMk hdX_d
  have hd_glob : ∀ t : ℝ, HasDerivAt
      (fun s ↦ NormedSpace.exp (s • networkPhaseCLM G η) (X 0, deriv X 0))
      (networkPhaseCLM G η (NormedSpace.exp (t • networkPhaseCLM G η) (X 0, deriv X 0))) t :=
    hasDerivAt_exp_phase_apply (networkPhaseCLM G η) (X 0, deriv X 0)
  have heq := Continuous.eq_of_hasDerivAt_clm_apply
    (B := fun _ ↦ networkPhaseCLM G η) continuous_const hd hd_glob (t₀ := 0)
    (by simp)
  funext t
  exact congrArg Prod.fst (congrFun heq t)

theorem IsHomogNetworkSol.isNetworkSolOn {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η a b : ℝ} {X : ℝ → EuclideanSpace ℝ V}
    (hsol : IsHomogNetworkSol G η X) :
    IsNetworkSolOn G η 0 a b X (deriv X) := by
  rw [isHomogNetworkSol_def] at hsol
  rcases hsol with ⟨hC2, hode⟩
  rw [isNetworkSolOn_def]
  have hXcont : Continuous X := hC2.continuous
  have hdX_C1 : ContDiff ℝ 1 (deriv X) :=
    contDiffOn_univ.mp (hC2.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num))
  have hdXcont : Continuous (deriv X) := hdX_C1.continuous
  refine ⟨hXcont.continuousOn, hdXcont.continuousOn, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := t)
      (fun s _ ↦ ((hC2.contDiffAt (x := s)).differentiableAt (by norm_num)).hasDerivAt)
      (hdXcont.intervalIntegrable a t)
    rw [h1]
    abel
  · have hd2 : ∀ s : ℝ, HasDerivAt (deriv X)
        (laplacianToCLM G (X s) - η • deriv X s + (0 : ℝ → EuclideanSpace ℝ V) s) s :=
      fun s ↦ by
        have hode_s : iteratedDeriv 2 X s =
            laplacianToCLM G (X s) - η • deriv X s + (0 : ℝ → EuclideanSpace ℝ V) s := by
          have := hode s
          simp only [Pi.zero_apply, add_zero]
          exact eq_sub_of_add_eq (sub_eq_zero.mp this)
        rw [← hode_s, iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hdX_C1.contDiffAt (x := s)).differentiableAt one_ne_zero).hasDerivAt
    have hrhs_cont : Continuous (fun s ↦ laplacianToCLM G (X s) - η • deriv X s +
        (0 : ℝ → EuclideanSpace ℝ V) s) := by
      have h1 : Continuous (fun s ↦ laplacianToCLM G (X s) - η • deriv X s) :=
        ((laplacianToCLM G).continuous.comp hXcont).sub (hdXcont.const_smul η)
      simpa only [Pi.zero_apply, add_zero] using h1
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := t)
      (fun s _ ↦ hd2 s) (hrhs_cont.intervalIntegrable a t)
    rw [h2]
    abel

theorem isNetworkSolOn_of_isHomogNetworkSolOn {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {η T0 : ℝ} (hT0 : 0 < T0) {X : ℝ → EuclideanSpace ℝ V}
    {Xbar0 : EuclideanSpace ℝ V} (hcont : ContinuousOn X (Icc 0 T0))
    (hderiv0 : HasDerivWithinAt X Xbar0 (Ici 0) 0)
    (hsol : IsHomogNetworkSolOn G η (Ioo 0 T0) X) :
    EqOn X (homogNetworkSol G η (X 0) Xbar0) (Icc 0 T0) ∧
      IsNetworkSolOn G η 0 0 T0 X (deriv (homogNetworkSol G η (X 0) Xbar0)) := by
  have heq_Ico := (eqOn_homogNetworkSol_of_isHomogNetworkSolOn hT0
    (hcont.mono Ico_subset_Icc_self) hderiv0 hsol).1
  set Xg := homogNetworkSol G η (X 0) Xbar0
  have hXg_cont : Continuous Xg :=
    (isHomogNetworkSol_homogNetworkSol G η (X 0) Xbar0).1.continuous
  have heq_T0 : X T0 = Xg T0 := by
    have ht1 : Tendsto X (𝓝[<] T0) (𝓝 (X T0)) :=
      (hcont T0 (right_mem_Icc.mpr hT0.le)).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hT0) Ioo_subset_Icc_self))
    have ht2 : Tendsto Xg (𝓝[<] T0) (𝓝 (Xg T0)) :=
      hXg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : X =ᶠ[𝓝[<] T0] Xg := by
      filter_upwards [Ioo_mem_nhdsLT hT0] with t ht
      exact heq_Ico (Ioo_subset_Ico_self ht)
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  have heq_Icc : EqOn X Xg (Icc 0 T0) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact heq_T0
    · exact heq_Ico ⟨ht.1, hlt⟩
  refine ⟨heq_Icc, ?_⟩
  have hXg_sol := (isHomogNetworkSol_homogNetworkSol G η (X 0) Xbar0).isNetworkSolOn
    (a := 0) (b := T0)
  rw [isNetworkSolOn_def] at hXg_sol ⊢
  rcases hXg_sol with ⟨_, hV, hIx, hIv⟩
  refine ⟨hcont, hV, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [heq_Icc ht, heq_Icc (left_mem_Icc.mpr hT0.le)]
    exact hIx t ht
  · rw [hIv t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc 0 T0 := uIcc_subset_Icc (left_mem_Icc.mpr hT0.le) ht hs
    rw [heq_Icc hs_Icc]

/-- The observation operator `M[F]`, restricting a state trajectory `X` to the observation
vertices `n ∈ S`. -/
def observationOp (S : Set V) (X : ℝ → EuclideanSpace ℝ V) : {n // n ∈ S} → ℝ → ℝ :=
  fun n t ↦ X t n.1

theorem observationOp_def (S : Set V) (X : ℝ → EuclideanSpace ℝ V) :
    observationOp S X = fun n t ↦ X t n.1 := rfl

@[simp]
theorem observationOp_apply (S : Set V) (X : ℝ → EuclideanSpace ℝ V) (n : {n // n ∈ S}) (t : ℝ) :
    observationOp S X n t = X t n.1 := rfl

end ForwardProblem

/-! ### 4. Observation Sets, Absorbency, and Conditions `(C1)` and `(C2)` -/

section ObservationAndConditions

variable {V : Type*}

/-- The set `ℰ = V \ S` of non-observation vertices. -/
def nonObsSet (S : Set V) : Set V := Sᶜ

theorem nonObsSet_def (S : Set V) : nonObsSet S = Sᶜ := rfl

@[simp]
theorem mem_nonObsSet_iff (S : Set V) (v : V) : v ∈ nonObsSet S ↔ v ∉ S := Iff.rfl

/-- The finite set `ℰ = V \ S` of non-observation vertices in a finite vertex type `V`. -/
def nonObsFinset [Fintype V] [DecidableEq V] (S : Finset V) : Finset V := Finset.univ \ S

theorem nonObsFinset_def [Fintype V] [DecidableEq V] (S : Finset V) :
    nonObsFinset S = Finset.univ \ S := rfl

@[simp]
theorem mem_nonObsFinset_iff [Fintype V] [DecidableEq V] (S : Finset V) (v : V) :
    v ∈ nonObsFinset S ↔ v ∉ S := by
  simp [nonObsFinset_def]

@[simp, norm_cast]
theorem coe_nonObsFinset [Fintype V] [DecidableEq V] (S : Finset V) :
    (nonObsFinset S : Set V) = nonObsSet (S : Set V) := by
  ext v
  simp

theorem disjoint_nonObsFinset [Fintype V] [DecidableEq V] (S : Finset V) :
    Disjoint S (nonObsFinset S) := by
  rw [nonObsFinset_def]
  exact disjoint_sdiff_self_right

theorem card_add_card_nonObsFinset [Fintype V] [DecidableEq V] (S : Finset V) :
    S.card + (nonObsFinset S).card = Fintype.card V := by
  rw [nonObsFinset_def, add_comm]
  nth_rw 2 [← Finset.univ_inter S]
  rw [Finset.card_sdiff_add_card_inter, Finset.card_univ]

/-- An observation set `S` is **absorbent** if every non-observation vertex is adjacent to at
least one vertex of `S` (i.e., `S` is a dominating set of `G`). -/
def IsAbsorbent (G : SimpleGraph V) (S : Set V) : Prop := G.IsDominatingSet S

theorem isAbsorbent_def (G : SimpleGraph V) (S : Set V) :
    IsAbsorbent G S ↔ G.IsDominatingSet S := Iff.rfl

theorem isAbsorbent_iff (G : SimpleGraph V) (S : Set V) :
    IsAbsorbent G S ↔ ∀ m, m ∉ S → ∃ n ∈ S, G.Adj m n :=
  G.isDominatingSet_iff S

theorem isAbsorbent_iff_necessary_observ (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (S : Set V) :
    IsAbsorbent G S ↔ ∀ m ∉ S, ∃ n ∈ S, laplacianMatrix G n m ≠ 0 := by
  rw [isAbsorbent_iff]
  refine forall₂_congr fun m hm ↦ exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
  have hne : n ≠ m := fun h ↦ hm (h ▸ hn)
  rw [laplacianMatrix_apply_ne G hne, G.adj_comm]
  split_ifs with hadj <;> simp [hadj]

/-- Total dominating set of a simple graph `G`: every vertex has a neighbor in `S`. -/
abbrev _root_.SimpleGraph.IsTotalDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u : V, ∃ v ∈ S, G.Adj u v

/-- Strong (total) absorbency corresponding to the literal wording of Definition 2.3: every vertex
of `G` (including vertices in `S`) has an adjacent neighbor in `S`. -/
def IsTotalAbsorbent (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsTotalDominatingSet S

theorem isTotalAbsorbent_def (G : SimpleGraph V) (S : Set V) :
    IsTotalAbsorbent G S ↔ G.IsTotalDominatingSet S := Iff.rfl

theorem isTotalAbsorbent_iff (G : SimpleGraph V) (S : Set V) :
    IsTotalAbsorbent G S ↔ ∀ u : V, ∃ v ∈ S, G.Adj u v :=
  Iff.rfl

theorem IsTotalAbsorbent.isAbsorbent {G : SimpleGraph V} {S : Set V}
    (h : IsTotalAbsorbent G S) : IsAbsorbent G S :=
  (isAbsorbent_iff G S).mpr fun m _ ↦ h m

/-- Condition `(C1)`: the disturbance `Fdis` vanishes almost everywhere on the initial healthy
window `(0, T0)`. -/
def SatisfiesC1 (T0 : ℝ) (Fdis : ℝ → EuclideanSpace ℝ V) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioo 0 T0), Fdis t = 0

theorem satisfiesC1_def (T0 : ℝ) (Fdis : ℝ → EuclideanSpace ℝ V) :
    SatisfiesC1 T0 Fdis ↔ ∀ᵐ t ∂volume.restrict (Ioo 0 T0), Fdis t = 0 := Iff.rfl

theorem SatisfiesC1.zero (T0 : ℝ) : SatisfiesC1 T0 (0 : ℝ → EuclideanSpace ℝ V) :=
  ae_of_all _ fun _ ↦ rfl

theorem SatisfiesC1.of_eqOn {T0 : ℝ} {Fdis : ℝ → EuclideanSpace ℝ V}
    (h : EqOn Fdis 0 (Ioo 0 T0)) : SatisfiesC1 T0 Fdis := by
  rw [satisfiesC1_def, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun t ht ↦ h ht

theorem SatisfiesC1.sub {T0 : ℝ} {F₁ F₂ : ℝ → EuclideanSpace ℝ V}
    (h₁ : SatisfiesC1 T0 F₁) (h₂ : SatisfiesC1 T0 F₂) :
    SatisfiesC1 T0 (F₁ - F₂) := by
  rw [satisfiesC1_def] at h₁ h₂ ⊢
  filter_upwards [h₁, h₂] with t ht₁ ht₂
  simp [ht₁, ht₂]

/-- Condition `(C2)`: the disturbance `Fdis` vanishes almost everywhere on `(0, T)` at every
observation vertex `n ∈ S`. -/
def SatisfiesC2 (S : Set V) (T : ℝ) (Fdis : ℝ → EuclideanSpace ℝ V) : Prop :=
  ∀ n ∈ S, ∀ᵐ t ∂volume.restrict (Ioo 0 T), Fdis t n = 0

theorem satisfiesC2_def (S : Set V) (T : ℝ) (Fdis : ℝ → EuclideanSpace ℝ V) :
    SatisfiesC2 S T Fdis ↔ ∀ n ∈ S, ∀ᵐ t ∂volume.restrict (Ioo 0 T), Fdis t n = 0 := Iff.rfl

theorem SatisfiesC2.zero (S : Set V) (T : ℝ) : SatisfiesC2 S T (0 : ℝ → EuclideanSpace ℝ V) :=
  fun _ _ ↦ ae_of_all _ fun _ ↦ rfl

theorem SatisfiesC2.of_eqOn {S : Set V} {T : ℝ} {Fdis : ℝ → EuclideanSpace ℝ V}
    (h : ∀ n ∈ S, ∀ t ∈ Ioo 0 T, Fdis t n = 0) : SatisfiesC2 S T Fdis := by
  rw [satisfiesC2_def]
  intro n hn
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun t ht ↦ h n hn t ht

theorem SatisfiesC2.sub {S : Set V} {T : ℝ} {F₁ F₂ : ℝ → EuclideanSpace ℝ V}
    (h₁ : SatisfiesC2 S T F₁) (h₂ : SatisfiesC2 S T F₂) :
    SatisfiesC2 S T (F₁ - F₂) := by
  rw [satisfiesC2_def] at h₁ h₂ ⊢
  intro n hn
  filter_upwards [h₁ n hn, h₂ n hn] with t ht₁ ht₂
  simp [ht₁, ht₂]

end ObservationAndConditions

end Papers.arxiv_2411_05462

end
