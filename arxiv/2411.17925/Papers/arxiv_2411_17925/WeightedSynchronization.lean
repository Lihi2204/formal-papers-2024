module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiram Gorle, "Stability and
   Synchronization of Kuramoto Oscillators", arXiv:2411.17925, https://arxiv.org/abs/2411.17925.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2411_17925.GraphKuramotoDynamics
public import Papers.arxiv_2411_17925.GraphLaplacianSetup
public import Papers.arxiv_2411_17925.OrderParameter

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Notions of Synchronization, Jacobian Stability, and Exponential Synchronization on Graphs

Formalizes Sections 3.1 and 3.2 (Res. 1 and Res. 2) of Abhiram Gorle, *Stability and
Synchronization of Kuramoto Oscillators* (`arXiv:2411.17925`, `main.tex` lines 863–933), including
local exponential stability of rotational equilibrium orbits both on lifted graph-cohesive sets
(`local_exponential_stability_equilibrium_orbit`) and modulo `2π` on torus edge-cohesive sets
(`local_exponential_stability_equilibrium_orbit_mod_two_pi`,
`local_exponential_stability_graphKuramotoFlow_mod_two_pi`).
-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2411_17925

/-! ### 1. Notions of Synchronization and Phase Cohesiveness (Section 3.1) -/

section NotionsOfSynchronization

/-- Frequency synchronization: `deriv (fun s ↦ θ s i) t = deriv (fun s ↦ θ s j) t` for `t ≥ 0`. -/
def IsFrequencySynchronized {V : Type*} (θ : ℝ → V → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ i j : V, deriv (fun s ↦ θ s i) t = deriv (fun s ↦ θ s j) t

/-- Exact phase synchronization in lifted coordinates: `θ t i = θ t j` for all `t ≥ 0`. -/
def IsPhaseSynchronized {V : Type*} (θ : ℝ → V → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ i j : V, θ t i = θ t j

/-- Circle-angle phase synchronization on `AddCircle (2 * Real.pi)` for all `t ≥ 0`. -/
def IsPhaseSynchronizedModTwoPi {V : Type*} (θ : ℝ → V → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ i j : V, (θ t i : AddCircle (2 * Real.pi)) = (θ t j : AddCircle (2 * Real.pi))

/-- Characterization of `IsPhaseSynchronizedModTwoPi` by integer multiples of `2 * Real.pi`. -/
theorem isPhaseSynchronizedModTwoPi_iff_exists_int {V : Type*} (θ : ℝ → V → ℝ) :
    IsPhaseSynchronizedModTwoPi θ ↔
      ∀ t ≥ 0, ∀ i j : V, ∃ k : ℤ, θ t i - θ t j = 2 * Real.pi * k := by
  simp only [IsPhaseSynchronizedModTwoPi, QuotientAddGroup.eq_iff_sub_mem,
    AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_comm _ (2 * Real.pi), eq_comm]

/-- Closed arc-cohesive subset $\bar{\Gamma}_{\mathrm{arc}}(\gamma)$. -/
def arcCohesiveSet (V : Type*) (γ : ℝ) : Set (V → ℝ) :=
  {θ | ∃ c : ℝ, ∀ i : V, θ i ∈ Set.Icc c (c + γ)}

@[simp, grind =]
theorem mem_arcCohesiveSet_iff {V : Type*} (γ : ℝ) (θ : V → ℝ) :
    θ ∈ arcCohesiveSet V γ ↔ ∃ c : ℝ, ∀ i : V, θ i ∈ Set.Icc c (c + γ) := Iff.rfl

/-- Open arc-cohesive subset $\Gamma_{\mathrm{arc}}(\gamma)$. -/
def openArcCohesiveSet (V : Type*) (γ : ℝ) : Set (V → ℝ) :=
  {θ | ∃ c : ℝ, ∀ i : V, θ i ∈ Set.Ioo c (c + γ)}

@[simp, grind =]
theorem mem_openArcCohesiveSet_iff {V : Type*} (γ : ℝ) (θ : V → ℝ) :
    θ ∈ openArcCohesiveSet V γ ↔ ∃ c : ℝ, ∀ i : V, θ i ∈ Set.Ioo c (c + γ) := Iff.rfl

/-- Graph-cohesive subset $\Delta^G(\gamma)$ of configurations with `|θ i - θ j| ≤ γ` on edges. -/
def graphCohesiveSet {V : Type*} (G : SimpleGraph V) (γ : ℝ) : Set (V → ℝ) :=
  {θ | ∀ i j : V, G.Adj i j → |θ i - θ j| ≤ γ}

@[simp, grind =]
theorem mem_graphCohesiveSet_iff {V : Type*} (G : SimpleGraph V) (γ : ℝ) (θ : V → ℝ) :
    θ ∈ graphCohesiveSet G γ ↔ ∀ i j : V, G.Adj i j → |θ i - θ j| ≤ γ := Iff.rfl

/-- Arc phase cohesiveness: `θ t ∈ openArcCohesiveSet V γ` for all `t ≥ 0`. -/
def IsPhaseCohesiveArc {V : Type*} (γ : ℝ) (θ : ℝ → V → ℝ) : Prop :=
  ∀ t ≥ 0, θ t ∈ openArcCohesiveSet V γ

/-- Graph phase cohesiveness: `θ t ∈ graphCohesiveSet G γ` for all `t ≥ 0`. -/
def IsPhaseCohesiveGraph {V : Type*} (G : SimpleGraph V) (γ : ℝ) (θ : ℝ → V → ℝ) : Prop :=
  ∀ t ≥ 0, θ t ∈ graphCohesiveSet G γ

/-- Asymptotic phase synchronization: `|θ t i - θ t j| → 0` as `t → ∞`. -/
def IsAsymptoticallyPhaseSynchronized {V : Type*} (θ : ℝ → V → ℝ) : Prop :=
  ∀ i j : V, Filter.Tendsto (fun t ↦ |θ t i - θ t j|) Filter.atTop (nhds 0)

/-- Asymptotic frequency synchronization: `|θ̇_i(t) - θ̇_j(t)| → 0` as `t → ∞`. -/
def IsAsymptoticallyFrequencySynchronized {V : Type*} (θ : ℝ → V → ℝ) : Prop :=
  ∀ i j : V,
    Filter.Tendsto (fun t ↦ |deriv (fun s ↦ θ s i) t - deriv (fun s ↦ θ s j) t|)
      Filter.atTop (nhds 0)

/-- Exact phase synchronization implies circle-angle phase synchronization modulo `2 * Real.pi`. -/
theorem isPhaseSynchronized_imp_isPhaseSynchronizedModTwoPi {V : Type*} {θ : ℝ → V → ℝ}
    (h : IsPhaseSynchronized θ) : IsPhaseSynchronizedModTwoPi θ :=
  fun t ht i j ↦ by rw [h t ht i j]

/-- Exact phase synchronization on `[0, ∞)` implies equal derivatives at all `t > 0`. -/
theorem isPhaseSynchronized_imp_deriv_eq_of_pos {V : Type*} {θ : ℝ → V → ℝ}
    (h : IsPhaseSynchronized θ) {t : ℝ} (ht : 0 < t) (i j : V) :
    deriv (fun s ↦ θ s i) t = deriv (fun s ↦ θ s j) t :=
  (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ h s hs.le i j).deriv_eq

/-- Global phase synchronization on `ℝ` implies frequency synchronization at all `t ≥ 0`. -/
theorem isPhaseSynchronized_imp_isFrequencySynchronized {V : Type*} {θ : ℝ → V → ℝ}
    (h : ∀ t : ℝ, ∀ i j : V, θ t i = θ t j) : IsFrequencySynchronized θ :=
  fun t _ i j ↦ by rw [show (fun s ↦ θ s i) = (fun s ↦ θ s j) from funext fun s ↦ h s i j]

/-- Every open arc-cohesive configuration lies in the closed arc-cohesive set. -/
theorem openArcCohesiveSet_subset_arcCohesiveSet (V : Type*) (γ : ℝ) :
    openArcCohesiveSet V γ ⊆ arcCohesiveSet V γ :=
  fun _ ⟨c, hc⟩ ↦ ⟨c, fun i ↦ Set.Ioo_subset_Icc_self (hc i)⟩

/-- Every closed arc-cohesive configuration lies in `graphCohesiveSet G γ` for every graph `G`. -/
theorem arcCohesiveSet_subset_graphCohesiveSet {V : Type*} (G : SimpleGraph V) (γ : ℝ) :
    arcCohesiveSet V γ ⊆ graphCohesiveSet G γ := by
  rintro θ ⟨c, hc⟩ i j _; rw [abs_le]
  constructor <;> linarith [(hc i).1, (hc i).2, (hc j).1, (hc j).2]

/-- Arc phase cohesiveness implies graph phase cohesiveness on any graph `G`. -/
theorem isPhaseCohesiveArc_imp_isPhaseCohesiveGraph {V : Type*} (G : SimpleGraph V) {γ : ℝ}
    {θ : ℝ → V → ℝ} (h : IsPhaseCohesiveArc γ θ) : IsPhaseCohesiveGraph G γ θ :=
  fun t ht ↦ arcCohesiveSet_subset_graphCohesiveSet G γ
    (openArcCohesiveSet_subset_arcCohesiveSet V γ (h t ht))

/-- Exact phase synchronization implies asymptotic phase synchronization. -/
theorem isPhaseSynchronized_imp_isAsymptoticallyPhaseSynchronized {V : Type*} {θ : ℝ → V → ℝ}
    (h : IsPhaseSynchronized θ) : IsAsymptoticallyPhaseSynchronized θ := fun i j ↦
  tendsto_const_nhds.congr' <| by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht; simp [h t ht i j]

/-- Exact frequency synchronization implies asymptotic frequency synchronization. -/
theorem isFrequencySynchronized_imp_isAsymptoticallyFrequencySynchronized {V : Type*}
    {θ : ℝ → V → ℝ} (h : IsFrequencySynchronized θ) :
    IsAsymptoticallyFrequencySynchronized θ := fun i j ↦
  tendsto_const_nhds.congr' <| by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht; simp [h t ht i j]

/-- `graphCohesiveSet G γ` is closed in `V → ℝ`. -/
theorem isClosed_graphCohesiveSet {V : Type*} (G : SimpleGraph V) (γ : ℝ) :
    IsClosed (graphCohesiveSet G γ) := by
  rw [show graphCohesiveSet G γ =
      ⋂ (i : V) (j : V) (_ : G.Adj i j), {θ : V → ℝ | |θ i - θ j| ≤ γ} by ext θ; simp]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le ((continuous_apply i).sub (continuous_apply j)).abs continuous_const

end NotionsOfSynchronization

/-! ### 2. Synchronization Frequency (Section 3.2, Res. 1) -/

section SynchronizationFrequency

/-- **Section 3.2, Result 1 (weighted network)**: any frequency-synchronized solution of the
weighted Kuramoto equations with symmetric coupling `A` oscillates at `meanFrequency ω`. -/
theorem synchronization_frequency_eq_average_weighted {V : Type*} [Fintype V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (ω : V → ℝ) (θ : ℝ → V → ℝ)
    (hθ : ∀ t ≥ 0, ∀ i : V,
      HasDerivAt (fun s ↦ θ s i) (weightedGraphVectorField A ω (θ t) i) t)
    (hsync : IsFrequencySynchronized θ) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    deriv (fun s ↦ θ s i) t = meanFrequency ω := by
  have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (Fintype.card V : ℝ) * deriv (fun s ↦ θ s i) t = ∑ j : V, ω j := by
    calc
      (Fintype.card V : ℝ) * deriv (fun s ↦ θ s i) t
          = ∑ _j : V, deriv (fun s ↦ θ s i) t := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ j : V, deriv (fun s ↦ θ s j) t := Finset.sum_congr rfl fun j _ ↦ hsync t ht i j
      _ = ∑ j : V, weightedGraphVectorField A ω (θ t) j :=
            Finset.sum_congr rfl fun j _ ↦ (hθ t ht j).deriv
      _ = ∑ j : V, ω j := sum_weightedGraphVectorField hA ω (θ t)
  rw [meanFrequency_def]; exact (eq_div_iff hN0).mpr (by simpa [mul_comm] using hsum)

/-- **Section 3.2, Result 1 (all-to-all network)**: any frequency-synchronized solution of the
all-to-all Kuramoto equations oscillates at `meanFrequency ω`. -/
theorem synchronization_frequency_eq_average_allToAll {V : Type*} [Fintype V] [Nonempty V]
    (ω : V → ℝ) (K : ℝ) (θ : ℝ → V → ℝ)
    (hθ : ∀ t ≥ 0, ∀ i : V,
      HasDerivAt (fun s ↦ θ s i) (kuramotoVectorField ω K (θ t) i) t)
    (hsync : IsFrequencySynchronized θ) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    deriv (fun s ↦ θ s i) t = meanFrequency ω := by
  classical
  refine synchronization_frequency_eq_average_weighted
    (by ext; rfl : (Matrix.of fun _ _ : V ↦ K / Fintype.card V).IsSymm)
    ω θ (fun s hs j ↦ ?_) hsync ht i
  convert hθ s hs j using 1
  rw [← graphKuramotoVectorField_top_eq]
  simp only [weightedGraphVectorField_apply, graphKuramotoVectorField_apply, Matrix.of_apply,
    ← Finset.mul_sum]
  congr 2
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
  have hjk : j = k := (by simpa [SimpleGraph.mem_neighborFinset] using hk : k = j).symm
  rw [hjk, sub_self, Real.sin_zero]

end SynchronizationFrequency

/-! ### 3. Jacobian Matrix and Fréchet Derivative (Section 3.2, Res. 2, Item 1) -/

section Jacobian

/-- Cosine-weighted coupling weights `a_{ij} cos(θ_i - θ_j)` associated with configuration `θ`. -/
noncomputable def cosineEdgeWeights {V : Type*} (A : Matrix V V ℝ) (θ : V → ℝ)
    (e : V × V) : ℝ :=
  A e.1 e.2 * Real.cos (θ e.1 - θ e.2)

@[simp, grind =]
theorem cosineEdgeWeights_apply {V : Type*} (A : Matrix V V ℝ) (θ : V → ℝ) (e : V × V) :
    cosineEdgeWeights A θ e = A e.1 e.2 * Real.cos (θ e.1 - θ e.2) := rfl

private lemma isSymm_cosineMatrix {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm)
    (θ : V → ℝ) : (Matrix.of fun i j ↦ cosineEdgeWeights A θ (i, j)).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, cosineEdgeWeights_apply]
  rw [hA.apply i j, show θ j - θ i = -(θ i - θ j) by ring, Real.cos_neg]

/-- Jacobian matrix `J(θ)` of the weighted network Kuramoto vector field at `θ`. -/
noncomputable def weightedGraphJacobianMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (θ : V → ℝ) : Matrix V V ℝ :=
  -((Matrix.of fun i j ↦ cosineEdgeWeights A θ (i, j)).outLaplacian)

theorem weightedGraphJacobianMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (θ : V → ℝ) :
    weightedGraphJacobianMatrix A θ =
      -((Matrix.of fun i j ↦ cosineEdgeWeights A θ (i, j)).outLaplacian) := rfl

/-- Diagonal entry `J(θ)_{ii} = -∑_{k ≠ i} A_{ik} cos(θ_i - θ_k)`. -/
theorem weightedGraphJacobianMatrix_diag {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (θ : V → ℝ) (i : V) :
    weightedGraphJacobianMatrix A θ i i =
      -∑ k ∈ Finset.univ.erase i, A i k * Real.cos (θ i - θ k) := by
  rw [weightedGraphJacobianMatrix_def, Matrix.neg_apply, Matrix.outLaplacian_diag]
  simp only [Matrix.outWeight_def, Matrix.of_apply, cosineEdgeWeights_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ A i k * Real.cos (θ i - θ k)) (Finset.mem_univ i)]
  ring

/-- Off-diagonal entry `J(θ)_{ij} = A_{ij} cos(θ_i - θ_j)` for `i ≠ j`. -/
theorem weightedGraphJacobianMatrix_offDiag {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (θ : V → ℝ) {i j : V} (hij : i ≠ j) :
    weightedGraphJacobianMatrix A θ i j = A i j * Real.cos (θ i - θ j) := by
  rw [weightedGraphJacobianMatrix_def, Matrix.neg_apply, Matrix.outLaplacian_apply_of_ne _ hij]
  simp [cosineEdgeWeights_apply]

/-- Directional action `(J(θ) *ᵥ h) i = -∑ j, A i j * cos(θ i - θ j) * (h i - h j)`. -/
theorem weightedGraphJacobianMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (θ : V → ℝ) (h : V → ℝ) (i : V) :
    (weightedGraphJacobianMatrix A θ *ᵥ h) i =
      -∑ j : V, A i j * Real.cos (θ i - θ j) * (h i - h j) := by
  rw [weightedGraphJacobianMatrix_def, Matrix.neg_mulVec, Pi.neg_apply,
    Matrix.outLaplacian_mulVec_apply]
  simp [cosineEdgeWeights_apply]

/-- Symmetry of `weightedGraphJacobianMatrix A θ` when `A` is symmetric. -/
theorem isSymm_weightedGraphJacobianMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (θ : V → ℝ) :
    (weightedGraphJacobianMatrix A θ).IsSymm := by
  rw [weightedGraphJacobianMatrix_def, Matrix.IsSymm, Matrix.transpose_neg,
    ((Matrix.isSymm_outLaplacian_iff _).mpr (isSymm_cosineMatrix hA θ)).eq]

/-- **Section 3.2, Result 2, Item 1**: for any orientation `D` of `G` and symmetric `A` supported on
`G`, `weightedGraphJacobianMatrix A θ = -weightedIncidenceLaplacian D (cosineEdgeWeights A θ)`. -/
theorem weightedGraphJacobianMatrix_eq_neg_weightedIncidenceLaplacian
    {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hsupp : ∀ i j, ¬G.Adj i j → A i j = 0) (θ : V → ℝ) :
    weightedGraphJacobianMatrix A θ =
      -weightedIncidenceLaplacian D (cosineEdgeWeights A θ) := by
  rw [weightedGraphJacobianMatrix_def]; congr 1
  exact (weightedIncidenceLaplacian_eq_outLaplacian hD (isSymm_cosineMatrix hA θ)
    fun i j hij ↦ by simp [cosineEdgeWeights_apply, hsupp i j hij]).symm

/-- Fréchet differentiability of `weightedGraphField A ω` with derivative represented by
`weightedGraphJacobianMatrix A θ`. -/
theorem hasFDerivAt_weightedGraphField {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (ω : V → ℝ) (θ : EuclideanSpace ℝ V) :
    HasFDerivAt (weightedGraphField A ω)
      (Matrix.toEuclideanLin (weightedGraphJacobianMatrix A θ)).toContinuousLinearMap θ := by
  have hcoord : ∀ i : V,
      HasFDerivAt (fun x : EuclideanSpace ℝ V ↦ weightedGraphField A ω x i)
        (∑ j : V, -(A i j * Real.cos (θ i - θ j)) •
          ((EuclideanSpace.proj i : EuclideanSpace ℝ V →L[ℝ] ℝ) -
            (EuclideanSpace.proj j : EuclideanSpace ℝ V →L[ℝ] ℝ))) θ := fun i ↦ by
    have hterm : ∀ j : V,
        HasFDerivAt (fun x : EuclideanSpace ℝ V ↦ A i j * Real.sin (x i - x j))
          ((A i j * Real.cos (θ i - θ j)) •
            ((EuclideanSpace.proj i : EuclideanSpace ℝ V →L[ℝ] ℝ) -
              (EuclideanSpace.proj j : EuclideanSpace ℝ V →L[ℝ] ℝ))) θ := fun j ↦ by
      have hsub := ((EuclideanSpace.proj i : EuclideanSpace ℝ V →L[ℝ] ℝ).hasFDerivAt (x := θ)).sub
        ((EuclideanSpace.proj j : EuclideanSpace ℝ V →L[ℝ] ℝ).hasFDerivAt (x := θ))
      simpa [mul_comm, smul_smul] using
        ((Real.hasDerivAt_sin (θ i - θ j)).comp_hasFDerivAt θ hsub).const_mul (A i j)
    convert (hasFDerivAt_const (ω i) θ).sub
      (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j) using 1
    · ext x; simp [weightedGraphField_apply]
    · rw [zero_sub, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_smul]
  convert HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ)) using 2
  · ext i; simp [Pi.single_apply]
  · ext h i
    simp [LinearMap.coe_toContinuousLinearMap', weightedGraphJacobianMatrix_mulVec_apply,
      Pi.single_apply, Finset.sum_neg_distrib, mul_comm]

/-- Identification of `fderiv ℝ (weightedGraphField A ω) θ` with
`-weightedIncidenceLaplacian D (cosineEdgeWeights A θ)`. -/
theorem fderiv_weightedGraphField_eq_neg_weightedIncidenceLaplacian
    {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hsupp : ∀ i j, ¬G.Adj i j → A i j = 0) (ω : V → ℝ) (θ : EuclideanSpace ℝ V) :
    fderiv ℝ (weightedGraphField A ω) θ =
      (Matrix.toEuclideanLin
        (-weightedIncidenceLaplacian D (cosineEdgeWeights A θ))).toContinuousLinearMap := by
  rw [(hasFDerivAt_weightedGraphField A ω θ).fderiv,
    weightedGraphJacobianMatrix_eq_neg_weightedIncidenceLaplacian hD hA hsupp]

end Jacobian

/-! ### 4. Local Exponential Stability of Phase-Cohesive Equilibria (Section 3.2, Res. 2, Item 2) -/

section LocalStability

/-- **Section 3.2, Result 2, Item 2(a)**: at `θ_star ∈ graphCohesiveSet G γ`
(`0 ≤ γ < Real.pi / 2`), `-J(θ*)` is a symmetric weighted graph Laplacian with strictly positive
edge weights on `G`. -/
theorem neg_jacobian_isWeightedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel D.Adj]
    (hD : D.IsOrientationOf G) {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hsupp : ∀ i j, ¬G.Adj i j → A i j = 0) (hpos : ∀ i j, G.Adj i j → 0 < A i j)
    {γ : ℝ} (_hγ_nonneg : 0 ≤ γ) (hγ_lt : γ < Real.pi / 2)
    {θ_star : V → ℝ} (hcoh : θ_star ∈ graphCohesiveSet G γ) :
    -weightedGraphJacobianMatrix A θ_star =
        weightedIncidenceLaplacian D (cosineEdgeWeights A θ_star) ∧
      (weightedIncidenceLaplacian D (cosineEdgeWeights A θ_star)).IsSymm ∧
      (∀ e : V × V, D.Adj e.1 e.2 → 0 < cosineEdgeWeights A θ_star e) ∧
      (-weightedGraphJacobianMatrix A θ_star).PosSemidef := by
  have heq : -weightedGraphJacobianMatrix A θ_star =
      weightedIncidenceLaplacian D (cosineEdgeWeights A θ_star) := by
    rw [weightedGraphJacobianMatrix_eq_neg_weightedIncidenceLaplacian hD hA hsupp, neg_neg]
  have hw_pos : ∀ e : V × V, D.Adj e.1 e.2 → 0 < cosineEdgeWeights A θ_star e := fun e he ↦ by
    have hadj : G.Adj e.1 e.2 := hD.adj_of_adj he
    have hdiff := abs_le.mp (hcoh e.1 e.2 hadj)
    rw [cosineEdgeWeights_apply]
    exact mul_pos (hpos e.1 e.2 hadj) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  refine ⟨heq, isSymm_weightedIncidenceLaplacian D _, hw_pos, ?_⟩
  rw [heq]; exact posSemidef_weightedIncidenceLaplacian D fun e he ↦ (hw_pos e he.1).le

private lemma two_mul_rayleigh_lapMatrix_le_weighted {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w : V → V → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hw_supp : ∀ i j, ¬G.Adj i j → w i j = 0) (hw_ge : ∀ i j, G.Adj i j → c ≤ w i j)
    {x : V → ℝ} (hx : ∑ i : V, x i = 0) :
    2 * (c * G.algebraicConnectivity * (x ⬝ᵥ x)) ≤
      ∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2 := by
  classical
  have h1 : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      ∑ i : V, ∑ j : V, if G.Adj i j then x i * (x i - x j) else 0 := by
    simp only [dotProduct, SimpleGraph.lapMatrix_mulVec_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
  have h2 : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      ∑ i : V, ∑ j : V, if G.Adj i j then x j * (x j - x i) else 0 := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : G.Adj j i
    · simp [hij, hij.symm]
    · have hji : ¬G.Adj i j := fun h ↦ hij h.symm; simp [hij, hji]
  have hlap_quad : 2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) =
      ∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 := by
    calc
      2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x))
          = (∑ i : V, ∑ j : V, if G.Adj i j then x i * (x i - x j) else 0) +
              (∑ i : V, ∑ j : V, if G.Adj i j then x j * (x j - x i) else 0) := by
            rw [← h1, ← h2]; ring
      _ = ∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring
  have hmul_ray : 2 * (c * G.algebraicConnectivity * (x ⬝ᵥ x)) ≤
      c * ∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0 := by
    rw [← hlap_quad, show 2 * (c * G.algebraicConnectivity * (x ⬝ᵥ x)) =
      (2 * c) * (G.algebraicConnectivity * (x ⬝ᵥ x)) by ring,
      show c * (2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x))) =
        (2 * c) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) by ring]
    exact mul_le_mul_of_nonneg_left (G.lapMatrix_rayleigh_sandwich hx).1 (by positivity)
  refine hmul_ray.trans ?_; simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : G.Adj i j
  · simp only [hij, ↓reduceIte]; exact mul_le_mul_of_nonneg_right (hw_ge i j hij) (sq_nonneg _)
  · simp [hij, hw_supp i j hij]

/-- **Section 3.2, Result 2, Item 2(b) (reduced Jacobian negative definiteness)**: for any
`(n - 1) × n` matrix `Q` satisfying `Q *ᵥ 1 = 0` and `Q * Qᵀ = 1`, the reduced Jacobian
`Q * weightedGraphJacobianMatrix A θ* * Qᵀ` is symmetric and strictly negative definite. -/
theorem reduced_jacobian_negDef {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V) (hG : G.Connected)
    {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hsupp : ∀ i j, ¬G.Adj i j → A i j = 0) (hpos : ∀ i j, G.Adj i j → 0 < A i j)
    {γ : ℝ} (_hγ_nonneg : 0 ≤ γ) (hγ_lt : γ < Real.pi / 2)
    {θ_star : V → ℝ} (hcoh : θ_star ∈ graphCohesiveSet G γ)
    (Q : Matrix (Fin (Fintype.card V - 1)) V ℝ)
    (hQ_one : Q *ᵥ (fun _ ↦ 1) = 0) (hQ_orth : Q * Qᵀ = 1) :
    (Q * weightedGraphJacobianMatrix A θ_star * Qᵀ).IsSymm ∧
      ∀ v : Fin (Fintype.card V - 1) → ℝ, v ≠ 0 →
        v ⬝ᵥ ((Q * weightedGraphJacobianMatrix A θ_star * Qᵀ) *ᵥ v) < 0 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_weightedGraphJacobianMatrix hA θ_star).eq, Matrix.mul_assoc]
  let x : V → ℝ := Qᵀ *ᵥ v
  have hx_ne : x ≠ 0 := fun hx0 ↦ hv <| by
    rw [← Matrix.one_mulVec v, ← hQ_orth, ← Matrix.mulVec_mulVec]; change Q *ᵥ x = 0
    rw [hx0, Matrix.mulVec_zero]
  have hx_sum : ∑ i : V, x i = 0 := by
    have h1 : ∑ i : V, x i = (1 : V → ℝ) ⬝ᵥ (Qᵀ *ᵥ v) := by simp [dotProduct, x]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change (Q *ᵥ (fun _ ↦ 1)) ⬝ᵥ v = 0; rw [hQ_one, zero_dotProduct]
  have hx_dot_pos : 0 < x ⬝ᵥ x := by
    refine lt_of_le_of_ne
      (by simpa [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))
      fun h0 ↦ hx_ne ?_
    have hsum0 : ∑ i : V, x i ^ 2 = 0 := by simpa [dotProduct, sq] using h0.symm
    ext i; exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i))
  have hquad_eq : v ⬝ᵥ ((Q * weightedGraphJacobianMatrix A θ_star * Qᵀ) *ᵥ v) =
      -(2 : ℝ)⁻¹ * ∑ i : V, ∑ j : V,
        A i j * Real.cos (θ_star i - θ_star j) * (x i - x j) ^ 2 := by
    have hvx : v ⬝ᵥ ((Q * weightedGraphJacobianMatrix A θ_star * Qᵀ) *ᵥ v) =
        x ⬝ᵥ (weightedGraphJacobianMatrix A θ_star *ᵥ x) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hvx, weightedGraphJacobianMatrix_def, Matrix.neg_mulVec, dotProduct_neg,
      Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet
        (isSymm_cosineMatrix hA θ_star).isWeightBalanced x]
    simp [cosineEdgeWeights_apply]
  let e_fin : Finset (V × V) := Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2
  have he_ne : e_fin.Nonempty := by
    obtain ⟨u, w, huw⟩ := exists_pair_ne V; obtain ⟨p⟩ := hG u w
    cases p with
    | nil => exact False.elim (huw rfl)
    | @cons _ z _ h _ => exact ⟨(u, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  let c : ℝ := e_fin.inf' he_ne fun e ↦ A e.1 e.2 * Real.cos (θ_star e.1 - θ_star e.2)
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]; intro e he
    have hadj : G.Adj e.1 e.2 := (Finset.mem_filter.mp he).2
    have hdiff := abs_le.mp (hcoh e.1 e.2 hadj)
    exact mul_pos (hpos e.1 e.2 hadj) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hlow := two_mul_rayleigh_lapMatrix_le_weighted hc_pos.le
    (fun i j hij ↦ by simp [hsupp i j hij])
    (fun i j hij ↦ Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)) hx_sum
  have ha_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  have hpos_rhs : 0 < 2 * (c * G.algebraicConnectivity * (x ⬝ᵥ x)) := by positivity
  rw [hquad_eq]; linarith

/-- Euclidean distance from `θ` to the rotational equilibrium orbit `[θ*] = {θ* + c • 1}`. -/
noncomputable def distToEquilibriumOrbit {V : Type*} [Fintype V]
    (θ_star θ : V → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (fun i : V ↦ (θ i - θ_star i) - meanFrequency (fun j ↦ θ j - θ_star j))‖

private lemma two_mul_sum_mul_skew_eq {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) (x : V → ℝ) (f : V → V → ℝ)
    (hf : ∀ i j, f j i = -f i j) :
    2 * ∑ i : V, ∑ j : V, A i j * x i * f i j =
      ∑ i : V, ∑ j : V, A i j * (x i - x j) * f i j := by
  have hcomm : (∑ i : V, ∑ j : V, A i j * x i * f i j) =
      -(∑ i : V, ∑ j : V, A i j * x j * f i j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA.apply i j, hf j i]; ring
  calc
    2 * ∑ i : V, ∑ j : V, A i j * x i * f i j
        = (∑ i : V, ∑ j : V, A i j * x i * f i j) +
            (∑ i : V, ∑ j : V, A i j * x i * f i j) := by ring
    _ = (∑ i : V, ∑ j : V, A i j * x i * f i j) -
          (∑ i : V, ∑ j : V, A i j * x j * f i j) := by
          conv_lhs => rhs; rw [hcomm]
          rw [← sub_eq_add_neg]
    _ = ∑ i : V, ∑ j : V, A i j * (x i - x j) * f i j := by
          simp_rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_sq_le_exp_of_energy_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {x x' : ℝ → V → ℝ}
    (hx_deriv : ∀ s i, HasDerivAt (fun r ↦ x r i) (x' s i) s)
    (hx_sum : ∀ s, ∑ i : V, x s i = 0)
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (w : ℝ → V → V → ℝ)
    (hw_supp : ∀ s ∈ Set.Icc 0 t, ∀ i j, ¬G.Adj i j → w s i j = 0)
    (hw_ge : ∀ s ∈ Set.Icc 0 t, ∀ i j, G.Adj i j → c ≤ w s i j)
    (hstep : ∀ s ∈ Set.Icc 0 t,
      2 * ∑ i : V, x s i * x' s i ≤ -∑ i : V, ∑ j : V, w s i j * (x s i - x s j) ^ 2) :
    ‖WithLp.toLp 2 (x t)‖ ^ 2 ≤
      Real.exp (-2 * (c * G.algebraicConnectivity) * t) * ‖WithLp.toLp 2 (x 0)‖ ^ 2 := by
  let α : ℝ := c * G.algebraicConnectivity
  let E : ℝ → ℝ := fun s ↦ ∑ i : V, x s i ^ 2
  let E' : ℝ → ℝ := fun s ↦ 2 * ∑ i : V, x s i * x' s i
  have hE : ∀ s, HasDerivAt E (E' s) s := fun s ↦ by
    convert HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hx_deriv s i).pow 2 using 1
    simp only [E', Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * α * s) * E s
  have hg : ∀ s, HasDerivAt g (Real.exp (2 * α * s) * (2 * α * E s + E' s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (2 * α * r)) (2 * α * Real.exp (2 * α * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * α)).exp
    convert hexp.mul (hE s) using 1; ring
  have hant : AntitoneOn g (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (continuous_iff_continuousAt.2 fun s ↦ (hg s).continuousAt).continuousOn
      (fun s _ ↦ (hg s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hg s).deriv]
    have hs_mem : s ∈ Set.Icc 0 t := ⟨hs.1.le, hs.2.le⟩
    have hray := two_mul_rayleigh_lapMatrix_le_weighted hc
      (hw_supp s hs_mem) (hw_ge s hs_mem) (hx_sum s)
    have hdot : x s ⬝ᵥ x s = E s := by simp [dotProduct, E, sq]
    have hs_step := hstep s hs_mem; rw [hdot] at hray
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by dsimp [α]; linarith)
  have hmul : Real.exp (-2 * α * t) * g t ≤ Real.exp (-2 * α * t) * g 0 :=
    mul_le_mul_of_nonneg_left (hant ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (Real.exp_pos _).le
  have hc1 : Real.exp (-2 * α * t) * Real.exp (2 * α * t) = 1 := by rw [← Real.exp_add]; simp
  dsimp [g] at hmul; rw [← mul_assoc, hc1, one_mul, mul_zero, Real.exp_zero, one_mul] at hmul
  simpa [EuclideanSpace.real_norm_sq_eq, E, α] using hmul

private lemma cos_bound_sin_sub_sin {γ₁ u v : ℝ} (hγ₁_nonneg : 0 ≤ γ₁)
    (hγ₁_pi : γ₁ ≤ Real.pi) (hu : |u| ≤ γ₁) (hv : |v| ≤ γ₁) :
    Real.cos γ₁ * (u - v) ^ 2 ≤ (u - v) * (Real.sin u - Real.sin v) := by
  have hmvt : ∃ ξ : ℝ, |ξ| ≤ γ₁ ∧ Real.sin u - Real.sin v = Real.cos ξ * (u - v) := by
    rcases le_total v u with hvu | huv
    · rcases eq_or_lt_of_le hvu with heq_vu | hlt
      · exact ⟨u, hu, by rw [heq_vu]; simp⟩
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
          Real.continuous_sin.continuousOn (fun x _ ↦ Real.hasDerivAt_sin x)
        rw [abs_le] at hu hv
        exact ⟨ξ, abs_le.mpr ⟨by linarith [hξ_mem.1, hv.1], by linarith [hξ_mem.2, hu.2]⟩,
          (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm⟩
    · rcases eq_or_lt_of_le huv with heq_uv | hlt
      · exact ⟨u, hu, by rw [heq_uv]; simp⟩
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
          Real.continuous_sin.continuousOn (fun x _ ↦ Real.hasDerivAt_sin x)
        rw [abs_le] at hu hv
        have h1 := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
        exact ⟨ξ, abs_le.mpr ⟨by linarith [hξ_mem.1, hu.1], by linarith [hξ_mem.2, hv.2]⟩,
          by linarith⟩
  obtain ⟨ξ, hξ_abs, hsin_eq⟩ := hmvt
  have hcos_le : Real.cos γ₁ ≤ Real.cos ξ := by
    rw [← Real.cos_abs ξ]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hξ_abs.trans hγ₁_pi⟩ ⟨hγ₁_nonneg, hγ₁_pi⟩ hξ_abs
  rw [hsin_eq]
  have hprod := mul_le_mul_of_nonneg_right hcos_le (sq_nonneg (u - v))
  linarith [show Real.cos ξ * (u - v) ^ 2 = (u - v) * (Real.cos ξ * (u - v)) by ring]

/-- **Section 3.2, Result 2, Item 2(b) (local exponential stability of `[θ*]`)**: for an
equilibrium `θ* ∈ graphCohesiveSet G γ` (`0 ≤ γ < Real.pi / 2`) on a connected symmetric graph `G`
with edge weights `≥ a_min > 0`, there exists `δ > 0` such that any trajectory with
`distToEquilibriumOrbit θ* θ₀ < δ` stays in `graphCohesiveSet G ((γ + Real.pi / 2) / 2)` for all
`t ≥ 0` and converges exponentially to `θ* + meanFrequency (θ₀ - θ*) • 1 ∈ [θ*]`. -/
theorem local_exponential_stability_equilibrium_orbit {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V) (hG : G.Connected)
    {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hsupp : ∀ i j, ¬G.Adj i j → A i j = 0)
    {a_min : ℝ} (ha_pos : 0 < a_min) (ha_le : ∀ i j, G.Adj i j → a_min ≤ A i j)
    (ω : V → ℝ) {θ_star : V → ℝ} (heq : weightedGraphVectorField A ω θ_star = 0)
    {γ : ℝ} (_hγ_nonneg : 0 ≤ γ) (hγ_lt : γ < Real.pi / 2)
    (hcoh : θ_star ∈ graphCohesiveSet G γ) :
    ∃ δ > 0, ∀ θ₀ : EuclideanSpace ℝ V, distToEquilibriumOrbit θ_star θ₀ < δ →
      let θ : ℝ → EuclideanSpace ℝ V := fun t ↦ weightedGraphFlow A ω t θ₀
      let γ₁ : ℝ := (γ + Real.pi / 2) / 2
      let α₁ : ℝ := a_min * Real.cos γ₁ * G.algebraicConnectivity
      let c : ℝ := meanFrequency (fun j ↦ θ₀ j - θ_star j)
      0 < α₁ ∧
        (∀ t ≥ 0, (θ t : V → ℝ) ∈ graphCohesiveSet G γ₁) ∧
        (∀ t ≥ 0,
          distToEquilibriumOrbit θ_star (θ t) ≤
            Real.exp (-α₁ * t) * distToEquilibriumOrbit θ_star θ₀) ∧
        (∀ t ≥ 0,
          ‖θ t - WithLp.toLp 2 (fun i ↦ θ_star i + c)‖ ≤
            Real.exp (-α₁ * t) * distToEquilibriumOrbit θ_star θ₀) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  set γ₁ : ℝ := (γ + Real.pi / 2) / 2
  have hγ_lt_γ₁ : γ < γ₁ := by dsimp [γ₁]; linarith
  have hγ₁_nonneg : 0 ≤ γ₁ := by dsimp [γ₁]; linarith
  have hγ₁_lt : γ₁ < Real.pi / 2 := by dsimp [γ₁]; linarith
  have hcos_pos : 0 < Real.cos γ₁ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγ₁_lt⟩
  have ha2_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  set α₁ : ℝ := a_min * Real.cos γ₁ * G.algebraicConnectivity
  have hα₁_pos : 0 < α₁ := by dsimp [α₁]; positivity
  have hsum_ω : ∑ i : V, ω i = 0 := by
    rw [← sum_weightedGraphVectorField hA ω θ_star]
    simp only [heq, Pi.zero_apply, Finset.sum_const_zero]
  refine ⟨(γ₁ - γ) / 2, by linarith, fun θ₀ hδ ↦ ?_⟩; dsimp only
  let θ : ℝ → EuclideanSpace ℝ V := fun t ↦ weightedGraphFlow A ω t θ₀
  set c : ℝ := meanFrequency (fun j ↦ θ₀ j - θ_star j)
  have hθ_deriv : ∀ t i, HasDerivAt (fun s ↦ θ s i) (weightedGraphVectorField A ω (θ t) i) t :=
    fun t i ↦ hasDerivAt_weightedGraphFlow_coord A ω θ₀ t i
  have hmean_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ meanFrequency (fun j ↦ θ s j - θ_star j)) 0 t := fun t ↦ by
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hθ_deriv t j).sub_const (θ_star j)
    rw [sum_weightedGraphVectorField hA, hsum_ω] at hsum_d
    simpa [meanFrequency_def] using hsum_d.div_const (Fintype.card V : ℝ)
  have hmean_eq : ∀ t : ℝ, meanFrequency (fun j ↦ θ t j - θ_star j) = c := by
    let m : ℝ → ℝ := fun s ↦ meanFrequency (fun j ↦ θ s j - θ_star j)
    have hmc : Continuous m := continuous_iff_continuousAt.2 fun s ↦ (hmean_deriv s).continuousAt
    have hmd : DifferentiableOn ℝ m (interior Set.univ) :=
      fun s _ ↦ (hmean_deriv s).differentiableAt.differentiableWithinAt
    have hmono : Monotone m := monotone_iff_forall_lt.mpr fun a b hab ↦
      monotoneOn_of_deriv_nonneg convex_univ hmc.continuousOn hmd
        (fun s _ ↦ by rw [(hmean_deriv s).deriv]) (Set.mem_univ a) (Set.mem_univ b) hab.le
    have hanti : Antitone m := antitone_iff_forall_lt.mpr fun a b hab ↦
      antitoneOn_of_deriv_nonpos convex_univ hmc.continuousOn hmd
        (fun s _ ↦ by rw [(hmean_deriv s).deriv]) (Set.mem_univ a) (Set.mem_univ b) hab.le
    intro t; have h0 : m 0 = c := by simp [m, c, θ]
    rcases le_total 0 t with ht | ht
    · exact le_antisymm (h0 ▸ hanti ht) (h0 ▸ hmono ht)
    · exact le_antisymm (h0 ▸ hmono ht) (h0 ▸ hanti ht)
  let e : ℝ → V → ℝ := fun s i ↦
    (θ s i - θ_star i) - meanFrequency (fun j ↦ θ s j - θ_star j)
  have he_diff : ∀ s i j, e s i - e s j = (θ s i - θ s j) - (θ_star i - θ_star j) := by
    intro s i j; dsimp [e]; ring
  have he_deriv : ∀ s i, HasDerivAt (fun r ↦ e r i) (weightedGraphVectorField A ω (θ s) i) s :=
    fun s i ↦ by convert ((hθ_deriv s i).sub_const (θ_star i)).sub (hmean_deriv s) using 1; ring
  have hstep : ∀ s : ℝ, (θ s : V → ℝ) ∈ graphCohesiveSet G γ₁ →
      2 * ∑ i : V, e s i * weightedGraphVectorField A ω (θ s) i ≤
        -∑ i : V, ∑ j : V,
          (if G.Adj i j then a_min * Real.cos γ₁ else 0) * (e s i - e s j) ^ 2 := by
    intro s hs_coh
    have hvf_diff : ∀ i : V, weightedGraphVectorField A ω (θ s) i =
        -∑ j : V, A i j * (Real.sin (θ s i - θ s j) - Real.sin (θ_star i - θ_star j)) := by
      intro i
      have heq_i : weightedGraphVectorField A ω θ_star i = 0 := congr_fun heq i
      have hsub : weightedGraphVectorField A ω (θ s) i - weightedGraphVectorField A ω θ_star i =
          weightedGraphVectorField A ω (θ s) i := by rw [heq_i, sub_zero]
      rw [← hsub, weightedGraphVectorField_apply, weightedGraphVectorField_apply]
      have hgrp : (ω i - ∑ j : V, A i j * Real.sin (θ s i - θ s j)) -
          (ω i - ∑ j : V, A i j * Real.sin (θ_star i - θ_star j)) =
          -(∑ j : V, A i j * Real.sin (θ s i - θ s j) -
            ∑ j : V, A i j * Real.sin (θ_star i - θ_star j)) := by ring
      rw [hgrp, ← Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hexp : 2 * ∑ i : V, e s i * weightedGraphVectorField A ω (θ s) i =
        -(2 * ∑ i : V, ∑ j : V,
          A i j * e s i * (Real.sin (θ s i - θ s j) - Real.sin (θ_star i - θ_star j))) := by
      simp only [hvf_diff, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, two_mul_sum_mul_skew_eq hA (e s)
      (fun i j ↦ Real.sin (θ s i - θ s j) - Real.sin (θ_star i - θ_star j)) fun i j ↦ by
        rw [show θ s i - θ s j = -(θ s j - θ s i) by ring,
          show θ_star i - θ_star j = -(θ_star j - θ_star i) by ring, Real.sin_neg, Real.sin_neg]
        ring,
      neg_le_neg_iff]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : G.Adj i j
    · simp only [hij, ↓reduceIte]
      have hcb := cos_bound_sin_sub_sin hγ₁_nonneg (by linarith [Real.pi_pos])
        (hs_coh i j hij) ((hcoh i j hij).trans hγ_lt_γ₁.le)
      rw [← he_diff s i j] at hcb
      have hle_mid : (a_min * Real.cos γ₁) * (e s i - e s j) ^ 2 ≤
          A i j * (Real.cos γ₁ * (e s i - e s j) ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ha_le i j hij) hcos_pos.le) (sq_nonneg _)
      have hle_rhs : A i j * (Real.cos γ₁ * (e s i - e s j) ^ 2) ≤
          A i j * (e s i - e s j) *
            (Real.sin (θ s i - θ s j) - Real.sin (θ_star i - θ_star j)) :=
        (mul_le_mul_of_nonneg_left hcb (ha_pos.le.trans (ha_le i j hij))).trans_eq (by ring)
      exact hle_mid.trans hle_rhs
    · simp [hij, hsupp i j hij]
  have hdecay : ∀ T ≥ 0, (∀ s ∈ Set.Icc 0 T, (θ s : V → ℝ) ∈ graphCohesiveSet G γ₁) →
      ‖WithLp.toLp 2 (e T)‖ ≤ Real.exp (-α₁ * T) * ‖WithLp.toLp 2 (e 0)‖ := by
    intro T hT hT_coh
    have hE := norm_sq_le_exp_of_energy_le he_deriv (fun _ ↦ sum_sub_meanFrequency _)
      (by positivity : 0 ≤ a_min * Real.cos γ₁) hT
      (fun _ i j ↦ if G.Adj i j then a_min * Real.cos γ₁ else 0)
      (fun _ _ i j hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij)
      (fun _ _ i j hij ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hij h).ge)
      fun s hs ↦ hstep s (hT_coh s hs)
    rw [show -2 * (a_min * Real.cos γ₁ * G.algebraicConnectivity) * T =
      (-α₁ * T) + (-α₁ * T) by dsimp [α₁]; ring, Real.exp_add, ← sq, ← mul_pow] at hE
    exact (abs_le_of_sq_le_sq' hE (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).2
  have hnorm_coh : ∀ s : ℝ,
      ‖WithLp.toLp 2 (e s)‖ ≤ (γ₁ - γ) / 2 → (θ s : V → ℝ) ∈ graphCohesiveSet G γ₁ := by
    intro s hs_le i j hij
    have hi := PiLp.norm_apply_le (WithLp.toLp 2 (e s)) i
    have hj := PiLp.norm_apply_le (WithLp.toLp 2 (e s)) j
    rw [Real.norm_eq_abs] at hi hj
    change |e s i| ≤ _ at hi; change |e s j| ≤ _ at hj
    have hstar := hcoh i j hij; dsimp [γ₁] at hs_le ⊢
    rw [show θ s i - θ s j = (θ_star i - θ_star j) + (e s i - e s j) by linarith [he_diff s i j]]
    linarith [abs_add_le (θ_star i - θ_star j) (e s i - e s j), abs_sub (e s i) (e s j)]
  have hball : ∀ t ≥ 0, ‖WithLp.toLp 2 (e t)‖ ≤ (γ₁ - γ) / 2 := by
    intro t ht; by_contra hgt; push Not at hgt
    let S : Set ℝ := {s ∈ Set.Icc 0 t | (γ₁ - γ) / 2 ≤ ‖WithLp.toLp 2 (e s)‖}
    have he_cont : Continuous fun s ↦ ‖WithLp.toLp 2 (e s)‖ := by
      have hsq_cont : Continuous fun s ↦ ∑ i : V, e s i ^ 2 :=
        continuous_iff_continuousAt.2 fun s ↦
          (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (he_deriv s i).pow 2).continuousAt
      convert Real.continuous_sqrt.comp hsq_cont using 2 with s
      dsimp only [Function.comp_apply]
      rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (e s))), EuclideanSpace.real_norm_sq_eq]
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const he_cont)
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    set t_star : ℝ := sInf S
    have ht_star_mem : t_star ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hgt.le⟩ hS_bdd
    have ht0 : ‖WithLp.toLp 2 (e 0)‖ < (γ₁ - γ) / 2 := by
      simpa [e, θ, distToEquilibriumOrbit] using hδ
    have ht_star_pos : 0 < t_star := lt_of_le_of_ne ht_star_mem.1.1 fun h0 ↦ by
      rw [← h0] at ht_star_mem; linarith [ht_star_mem.2]
    have hIcc_le : ∀ s ∈ Set.Icc 0 t_star, ‖WithLp.toLp 2 (e s)‖ ≤ (γ₁ - γ) / 2 := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hseq : Filter.Tendsto (fun n : ℕ ↦ t_star - t_star / ((n : ℝ) + 2))
            Filter.atTop (nhds t_star) := by
          have hdiv : Filter.Tendsto (fun n : ℕ ↦ t_star / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub hdiv
        refine le_of_tendsto (he_cont.continuousAt.tendsto.comp hseq) ?_
        filter_upwards with n
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hdiv_pos : 0 < t_star / ((n : ℝ) + 2) := div_pos ht_star_pos hn_pos
        by_contra hnot_le; push Not at hnot_le; dsimp at hnot_le
        linarith [csInf_le hS_bdd
          (⟨⟨by linarith [div_le_self ht_star_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)],
            (by linarith : t_star - t_star / ((n : ℝ) + 2) ≤ t_star).trans ht_star_mem.1.2⟩,
            hnot_le.le⟩ : t_star - t_star / ((n : ℝ) + 2) ∈ S)]
      · by_contra hnot_le; push Not at hnot_le
        linarith [csInf_le hS_bdd (⟨⟨hs.1, hlt.le.trans ht_star_mem.1.2⟩, hnot_le.le⟩ : s ∈ S)]
    have hle := hdecay t_star ht_star_mem.1.1 fun s hs ↦ hnorm_coh s (hIcc_le s hs)
    have hexp_le1 : Real.exp (-α₁ * t_star) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    have hle0 : ‖WithLp.toLp 2 (e t_star)‖ ≤ ‖WithLp.toLp 2 (e 0)‖ :=
      hle.trans (mul_le_of_le_one_left (norm_nonneg _) hexp_le1)
    linarith [ht_star_mem.2]
  have hcoh_all : ∀ t ≥ 0, (θ t : V → ℝ) ∈ graphCohesiveSet G γ₁ :=
    fun t ht ↦ hnorm_coh t (hball t ht)
  have hrate : ∀ t ≥ 0, distToEquilibriumOrbit θ_star (θ t) ≤
      Real.exp (-α₁ * t) * distToEquilibriumOrbit θ_star θ₀ := fun t ht ↦ by
    simpa [e, θ, distToEquilibriumOrbit] using hdecay t ht fun s hs ↦ hcoh_all s hs.1
  refine ⟨hα₁_pos, hcoh_all, hrate, fun t ht ↦ ?_⟩
  have heq_vec : θ t - WithLp.toLp 2 (fun i ↦ θ_star i + c) = WithLp.toLp 2 (e t) := by
    ext i; simp only [PiLp.sub_apply, e, hmean_eq t]; ring
  rw [heq_vec]; exact hrate t ht

/-- Local exponential stability of the rotational equilibrium orbit `[θ*]` for any equilibrium
whose edge phase differences lie within `γ < Real.pi / 2` of integer multiples of `2 * Real.pi`
(covering both lifted-cohesive equilibria and twisted equilibria on cycles of length `≥ 5`). -/
theorem local_exponential_stability_equilibrium_orbit_mod_two_pi {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V) (hG : G.Connected)
    {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hsupp : ∀ i j, ¬G.Adj i j → A i j = 0)
    {a_min : ℝ} (ha_pos : 0 < a_min) (ha_le : ∀ i j, G.Adj i j → a_min ≤ A i j)
    (ω : V → ℝ) {θ_star : V → ℝ} (heq : weightedGraphVectorField A ω θ_star = 0)
    {γ : ℝ} (_hγ_nonneg : 0 ≤ γ) (hγ_lt : γ < Real.pi / 2)
    (hcoh : ∀ i j : V, G.Adj i j → ∃ k : ℤ, |θ_star i - θ_star j - 2 * Real.pi * k| ≤ γ) :
    ∃ δ > 0, ∀ θ₀ : EuclideanSpace ℝ V, distToEquilibriumOrbit θ_star θ₀ < δ →
      let θ : ℝ → EuclideanSpace ℝ V := fun t ↦ weightedGraphFlow A ω t θ₀
      let γ₁ : ℝ := (γ + Real.pi / 2) / 2
      let α₁ : ℝ := a_min * Real.cos γ₁ * G.algebraicConnectivity
      let c : ℝ := meanFrequency (fun j ↦ θ₀ j - θ_star j)
      0 < α₁ ∧
        (∀ t ≥ 0,
          distToEquilibriumOrbit θ_star (θ t) ≤
            Real.exp (-α₁ * t) * distToEquilibriumOrbit θ_star θ₀) ∧
        (∀ t ≥ 0,
          ‖θ t - WithLp.toLp 2 (fun i ↦ θ_star i + c)‖ ≤
            Real.exp (-α₁ * t) * distToEquilibriumOrbit θ_star θ₀) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  set γ₁ : ℝ := (γ + Real.pi / 2) / 2
  have hγ_lt_γ₁ : γ < γ₁ := by dsimp [γ₁]; linarith
  have hγ₁_nonneg : 0 ≤ γ₁ := by dsimp [γ₁]; linarith
  have hγ₁_lt : γ₁ < Real.pi / 2 := by dsimp [γ₁]; linarith
  have hcos_pos : 0 < Real.cos γ₁ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγ₁_lt⟩
  have ha2_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  set α₁ : ℝ := a_min * Real.cos γ₁ * G.algebraicConnectivity
  have hα₁_pos : 0 < α₁ := by dsimp [α₁]; positivity
  have hsum_ω : ∑ i : V, ω i = 0 := by
    rw [← sum_weightedGraphVectorField hA ω θ_star]
    simp only [heq, Pi.zero_apply, Finset.sum_const_zero]
  refine ⟨(γ₁ - γ) / 2, by linarith, fun θ₀ hδ ↦ ?_⟩; dsimp only
  let θ : ℝ → EuclideanSpace ℝ V := fun t ↦ weightedGraphFlow A ω t θ₀
  set c : ℝ := meanFrequency (fun j ↦ θ₀ j - θ_star j)
  have hθ_deriv : ∀ t i, HasDerivAt (fun s ↦ θ s i) (weightedGraphVectorField A ω (θ t) i) t :=
    fun t i ↦ hasDerivAt_weightedGraphFlow_coord A ω θ₀ t i
  have hmean_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ meanFrequency (fun j ↦ θ s j - θ_star j)) 0 t := fun t ↦ by
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hθ_deriv t j).sub_const (θ_star j)
    rw [sum_weightedGraphVectorField hA, hsum_ω] at hsum_d
    simpa [meanFrequency_def] using hsum_d.div_const (Fintype.card V : ℝ)
  have hmean_eq : ∀ t : ℝ, meanFrequency (fun j ↦ θ t j - θ_star j) = c := by
    let m : ℝ → ℝ := fun s ↦ meanFrequency (fun j ↦ θ s j - θ_star j)
    have hmc : Continuous m := continuous_iff_continuousAt.2 fun s ↦ (hmean_deriv s).continuousAt
    have hmd : DifferentiableOn ℝ m (interior Set.univ) :=
      fun s _ ↦ (hmean_deriv s).differentiableAt.differentiableWithinAt
    have hmono : Monotone m := monotone_iff_forall_lt.mpr fun a b hab ↦
      monotoneOn_of_deriv_nonneg convex_univ hmc.continuousOn hmd
        (fun s _ ↦ by rw [(hmean_deriv s).deriv]) (Set.mem_univ a) (Set.mem_univ b) hab.le
    have hanti : Antitone m := antitone_iff_forall_lt.mpr fun a b hab ↦
      antitoneOn_of_deriv_nonpos convex_univ hmc.continuousOn hmd
        (fun s _ ↦ by rw [(hmean_deriv s).deriv]) (Set.mem_univ a) (Set.mem_univ b) hab.le
    intro t; have h0 : m 0 = c := by simp [m, c, θ]
    rcases le_total 0 t with ht | ht
    · exact le_antisymm (h0 ▸ hanti ht) (h0 ▸ hmono ht)
    · exact le_antisymm (h0 ▸ hmono ht) (h0 ▸ hanti ht)
  let e : ℝ → V → ℝ := fun s i ↦
    (θ s i - θ_star i) - meanFrequency (fun j ↦ θ s j - θ_star j)
  have he_diff : ∀ s i j, e s i - e s j = (θ s i - θ s j) - (θ_star i - θ_star j) := by
    intro s i j; dsimp [e]; ring
  have he_deriv : ∀ s i, HasDerivAt (fun r ↦ e r i) (weightedGraphVectorField A ω (θ s) i) s :=
    fun s i ↦ by convert ((hθ_deriv s i).sub_const (θ_star i)).sub (hmean_deriv s) using 1; ring
  have hstep : ∀ s : ℝ, ‖WithLp.toLp 2 (e s)‖ ≤ (γ₁ - γ) / 2 →
      2 * ∑ i : V, e s i * weightedGraphVectorField A ω (θ s) i ≤
        -∑ i : V, ∑ j : V,
          (if G.Adj i j then a_min * Real.cos γ₁ else 0) * (e s i - e s j) ^ 2 := by
    intro s hs_le
    have hvf_diff : ∀ i : V, weightedGraphVectorField A ω (θ s) i =
        -∑ j : V, A i j * (Real.sin (θ s i - θ s j) - Real.sin (θ_star i - θ_star j)) := by
      intro i
      have heq_i : weightedGraphVectorField A ω θ_star i = 0 := congr_fun heq i
      have hsub : weightedGraphVectorField A ω (θ s) i - weightedGraphVectorField A ω θ_star i =
          weightedGraphVectorField A ω (θ s) i := by rw [heq_i, sub_zero]
      rw [← hsub, weightedGraphVectorField_apply, weightedGraphVectorField_apply]
      have hgrp : (ω i - ∑ j : V, A i j * Real.sin (θ s i - θ s j)) -
          (ω i - ∑ j : V, A i j * Real.sin (θ_star i - θ_star j)) =
          -(∑ j : V, A i j * Real.sin (θ s i - θ s j) -
            ∑ j : V, A i j * Real.sin (θ_star i - θ_star j)) := by ring
      rw [hgrp, ← Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hexp : 2 * ∑ i : V, e s i * weightedGraphVectorField A ω (θ s) i =
        -(2 * ∑ i : V, ∑ j : V,
          A i j * e s i * (Real.sin (θ s i - θ s j) - Real.sin (θ_star i - θ_star j))) := by
      simp only [hvf_diff, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, two_mul_sum_mul_skew_eq hA (e s)
      (fun i j ↦ Real.sin (θ s i - θ s j) - Real.sin (θ_star i - θ_star j)) fun i j ↦ by
        rw [show θ s i - θ s j = -(θ s j - θ s i) by ring,
          show θ_star i - θ_star j = -(θ_star j - θ_star i) by ring, Real.sin_neg, Real.sin_neg]
        ring,
      neg_le_neg_iff]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : G.Adj i j
    · simp only [hij, ↓reduceIte]
      obtain ⟨k, hk⟩ := hcoh i j hij
      let v' : ℝ := θ_star i - θ_star j - 2 * Real.pi * k
      let u' : ℝ := θ s i - θ s j - 2 * Real.pi * k
      have hi_le : |e s i| ≤ ‖WithLp.toLp 2 (e s)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (e s)) i
      have hj_le : |e s j| ≤ ‖WithLp.toLp 2 (e s)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (e s)) j
      have huv_diff : u' - v' = e s i - e s j := by dsimp [u', v']; linarith [he_diff s i j]
      have hu'_abs : |u'| ≤ γ₁ := by
        have hsum_uv : u' = v' + (e s i - e s j) := by linarith [huv_diff]
        rw [hsum_uv]
        have hv'_le : |v'| ≤ γ := hk
        linarith [abs_add_le v' (e s i - e s j), abs_sub (e s i) (e s j)]
      have hsin_u : Real.sin (θ s i - θ s j) = Real.sin u' := by
        rw [show θ s i - θ s j = u' + (k : ℝ) * (2 * Real.pi) by dsimp [u']; ring,
          Real.sin_add_int_mul_two_pi]
      have hsin_v : Real.sin (θ_star i - θ_star j) = Real.sin v' := by
        rw [show θ_star i - θ_star j = v' + (k : ℝ) * (2 * Real.pi) by dsimp [v']; ring,
          Real.sin_add_int_mul_two_pi]
      have hcb := cos_bound_sin_sub_sin hγ₁_nonneg (by linarith [Real.pi_pos])
        hu'_abs (hk.trans hγ_lt_γ₁.le)
      rw [huv_diff, ← hsin_u, ← hsin_v] at hcb
      have hle_mid : (a_min * Real.cos γ₁) * (e s i - e s j) ^ 2 ≤
          A i j * (Real.cos γ₁ * (e s i - e s j) ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ha_le i j hij) hcos_pos.le) (sq_nonneg _)
      have hle_rhs : A i j * (Real.cos γ₁ * (e s i - e s j) ^ 2) ≤
          A i j * (e s i - e s j) *
            (Real.sin (θ s i - θ s j) - Real.sin (θ_star i - θ_star j)) :=
        (mul_le_mul_of_nonneg_left hcb (ha_pos.le.trans (ha_le i j hij))).trans_eq (by ring)
      exact hle_mid.trans hle_rhs
    · simp [hij, hsupp i j hij]
  have hdecay : ∀ T ≥ 0, (∀ s ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (e s)‖ ≤ (γ₁ - γ) / 2) →
      ‖WithLp.toLp 2 (e T)‖ ≤ Real.exp (-α₁ * T) * ‖WithLp.toLp 2 (e 0)‖ := by
    intro T hT hT_ball
    have hE := norm_sq_le_exp_of_energy_le he_deriv (fun _ ↦ sum_sub_meanFrequency _)
      (by positivity : 0 ≤ a_min * Real.cos γ₁) hT
      (fun _ i j ↦ if G.Adj i j then a_min * Real.cos γ₁ else 0)
      (fun _ _ i j hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij)
      (fun _ _ i j hij ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hij h).ge)
      fun s hs ↦ hstep s (hT_ball s hs)
    rw [show -2 * (a_min * Real.cos γ₁ * G.algebraicConnectivity) * T =
      (-α₁ * T) + (-α₁ * T) by dsimp [α₁]; ring, Real.exp_add, ← sq, ← mul_pow] at hE
    exact (abs_le_of_sq_le_sq' hE (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).2
  have hball : ∀ t ≥ 0, ‖WithLp.toLp 2 (e t)‖ ≤ (γ₁ - γ) / 2 := by
    intro t ht; by_contra hgt; push Not at hgt
    let S : Set ℝ := {s ∈ Set.Icc 0 t | (γ₁ - γ) / 2 ≤ ‖WithLp.toLp 2 (e s)‖}
    have he_cont : Continuous fun s ↦ ‖WithLp.toLp 2 (e s)‖ := by
      have hsq_cont : Continuous fun s ↦ ∑ i : V, e s i ^ 2 :=
        continuous_iff_continuousAt.2 fun s ↦
          (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (he_deriv s i).pow 2).continuousAt
      convert Real.continuous_sqrt.comp hsq_cont using 2 with s
      dsimp only [Function.comp_apply]
      rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (e s))), EuclideanSpace.real_norm_sq_eq]
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const he_cont)
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    set t_star : ℝ := sInf S
    have ht_star_mem : t_star ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hgt.le⟩ hS_bdd
    have ht0 : ‖WithLp.toLp 2 (e 0)‖ < (γ₁ - γ) / 2 := by
      simpa [e, θ, distToEquilibriumOrbit] using hδ
    have ht_star_pos : 0 < t_star := lt_of_le_of_ne ht_star_mem.1.1 fun h0 ↦ by
      rw [← h0] at ht_star_mem; linarith [ht_star_mem.2]
    have hIcc_le : ∀ s ∈ Set.Icc 0 t_star, ‖WithLp.toLp 2 (e s)‖ ≤ (γ₁ - γ) / 2 := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hseq : Filter.Tendsto (fun n : ℕ ↦ t_star - t_star / ((n : ℝ) + 2))
            Filter.atTop (nhds t_star) := by
          have hdiv : Filter.Tendsto (fun n : ℕ ↦ t_star / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub hdiv
        refine le_of_tendsto (he_cont.continuousAt.tendsto.comp hseq) ?_
        filter_upwards with n
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hdiv_pos : 0 < t_star / ((n : ℝ) + 2) := div_pos ht_star_pos hn_pos
        by_contra hnot_le; push Not at hnot_le; dsimp at hnot_le
        linarith [csInf_le hS_bdd
          (⟨⟨by linarith [div_le_self ht_star_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)],
            (by linarith : t_star - t_star / ((n : ℝ) + 2) ≤ t_star).trans ht_star_mem.1.2⟩,
            hnot_le.le⟩ : t_star - t_star / ((n : ℝ) + 2) ∈ S)]
      · by_contra hnot_le; push Not at hnot_le
        linarith [csInf_le hS_bdd (⟨⟨hs.1, hlt.le.trans ht_star_mem.1.2⟩, hnot_le.le⟩ : s ∈ S)]
    have hle := hdecay t_star ht_star_mem.1.1 hIcc_le
    have hexp_le1 : Real.exp (-α₁ * t_star) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    have hle0 : ‖WithLp.toLp 2 (e t_star)‖ ≤ ‖WithLp.toLp 2 (e 0)‖ :=
      hle.trans (mul_le_of_le_one_left (norm_nonneg _) hexp_le1)
    linarith [ht_star_mem.2]
  have hrate : ∀ t ≥ 0, distToEquilibriumOrbit θ_star (θ t) ≤
      Real.exp (-α₁ * t) * distToEquilibriumOrbit θ_star θ₀ := fun t ht ↦ by
    simpa [e, θ, distToEquilibriumOrbit] using hdecay t ht fun s hs ↦ hball s hs.1
  refine ⟨hα₁_pos, hrate, fun t ht ↦ ?_⟩
  have heq_vec : θ t - WithLp.toLp 2 (fun i ↦ θ_star i + c) = WithLp.toLp 2 (e t) := by
    ext i; simp only [PiLp.sub_apply, e, hmean_eq t]; ring
  rw [heq_vec]; exact hrate t ht

private lemma weightedGraphVectorField_uniform_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) :
    weightedGraphVectorField
        (Matrix.of fun i j ↦ if G.Adj i j then K / Fintype.card V else 0) ω θ =
      graphKuramotoVectorField G ω K θ := by
  ext i
  simp only [weightedGraphVectorField_apply, graphKuramotoVectorField_apply, Matrix.of_apply]
  congr 1
  have hite : ∀ j : V,
      (if G.Adj i j then K / Fintype.card V else 0) * Real.sin (θ i - θ j) =
        if G.Adj i j then (K / Fintype.card V) * Real.sin (θ i - θ j) else 0 :=
    fun _ ↦ by split_ifs <;> ring
  simp_rw [hite, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_congr (by ext j; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl

private lemma graphKuramotoFlow_eq_weightedGraphFlow_uniform {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ω : V → ℝ) (K : ℝ)
    (θ₀ : EuclideanSpace ℝ V) (t : ℝ) :
    graphKuramotoFlow G ω K t θ₀ =
      weightedGraphFlow
        (Matrix.of fun i j ↦ if G.Adj i j then K / Fintype.card V else 0) ω t θ₀ := by
  have h := eq_weightedGraphFlow_of_coord
    (Matrix.of fun i j ↦ if G.Adj i j then K / Fintype.card V else 0) ω
    (γ := fun s ↦ graphKuramotoFlow G ω K s θ₀)
    (fun s i ↦ by
      rw [weightedGraphVectorField_uniform_eq]
      exact hasDerivAt_graphKuramotoFlow_coord G ω K θ₀ s i) t
  rwa [congrFun (Flow.map_zero (graphKuramotoFlow G ω K)) θ₀] at h

/-- Local exponential stability of the rotational equilibrium orbit `[θ*]` under the unweighted
network flow `graphKuramotoFlow G ω K` for any equilibrium whose edge phase differences lie within
`γ < Real.pi / 2` of integer multiples of `2 * Real.pi`. -/
theorem local_exponential_stability_graphKuramotoFlow_mod_two_pi {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) (hG : G.Connected)
    {K : ℝ} (hK : 0 < K) (ω : V → ℝ) {θ_star : V → ℝ}
    (heq : graphKuramotoVectorField G ω K θ_star = 0)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_lt : γ < Real.pi / 2)
    (hcoh : ∀ i j : V, G.Adj i j → ∃ k : ℤ, |θ_star i - θ_star j - 2 * Real.pi * k| ≤ γ) :
    ∃ δ > 0, ∀ θ₀ : EuclideanSpace ℝ V, distToEquilibriumOrbit θ_star θ₀ < δ →
      let θ : ℝ → EuclideanSpace ℝ V := fun t ↦ graphKuramotoFlow G ω K t θ₀
      let γ₁ : ℝ := (γ + Real.pi / 2) / 2
      let α₁ : ℝ := (K / Fintype.card V) * Real.cos γ₁ * G.algebraicConnectivity
      let c : ℝ := meanFrequency (fun j ↦ θ₀ j - θ_star j)
      0 < α₁ ∧
        (∀ t ≥ 0,
          distToEquilibriumOrbit θ_star (θ t) ≤
            Real.exp (-α₁ * t) * distToEquilibriumOrbit θ_star θ₀) ∧
        (∀ t ≥ 0,
          ‖θ t - WithLp.toLp 2 (fun i ↦ θ_star i + c)‖ ≤
            Real.exp (-α₁ * t) * distToEquilibriumOrbit θ_star θ₀) := by
  have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  let A : Matrix V V ℝ := Matrix.of fun i j ↦ if G.Adj i j then K / Fintype.card V else 0
  have hA_symm : A.IsSymm := by
    ext i j; simp only [A, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : G.Adj j i
    · simp [hij, hij.symm]
    · have hji : ¬G.Adj i j := fun h ↦ hij h.symm; simp [hij, hji]
  have hsupp : ∀ i j, ¬G.Adj i j → A i j = 0 := fun i j hij ↦ by simp [A, hij]
  have ha_le : ∀ i j, G.Adj i j → K / Fintype.card V ≤ A i j := fun i j hij ↦ by simp [A, hij]
  have heqA : weightedGraphVectorField A ω θ_star = 0 := by
    rwa [weightedGraphVectorField_uniform_eq]
  obtain ⟨δ, hδ_pos, hstab⟩ := local_exponential_stability_equilibrium_orbit_mod_two_pi
    hV hG hA_symm hsupp (div_pos hK hNpos) ha_le ω heqA hγ_nonneg hγ_lt hcoh
  refine ⟨δ, hδ_pos, fun θ₀ hθ₀ ↦ ?_⟩
  have h := hstab θ₀ hθ₀
  dsimp only at h ⊢
  refine ⟨h.1, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [graphKuramotoFlow_eq_weightedGraphFlow_uniform]; exact h.2.1 t ht
  · rw [graphKuramotoFlow_eq_weightedGraphFlow_uniform]; exact h.2.2 t ht

end LocalStability

/-! ### 5. Exponential Frequency Synchronization on `Δ^G(γ)` (Section 3.2, Res. 2, Item 3) -/

section ExponentialFrequencySynchronization

private lemma exists_tendsto_of_deriv_norm_le_exp {V : Type*} [Fintype V]
    {Φ Φ' : ℝ → EuclideanSpace ℝ V} (hΦ : ∀ t, HasDerivAt Φ (Φ' t) t)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hbound : ∀ t ≥ 0, ‖Φ' t‖ ≤ C * Real.exp (-α * t)) :
    ∃ θ_lim : EuclideanSpace ℝ V,
      Filter.Tendsto (fun n : ℕ ↦ Φ (n : ℝ)) Filter.atTop (nhds θ_lim) ∧
      ∀ t ≥ 0, ‖Φ t - θ_lim‖ ≤ (C / α) * Real.exp (-α * t) := by
  have hΦ_coord : ∀ t i, HasDerivAt (fun r ↦ Φ r i) (Φ' t i) t := fun t i ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ V →L[ℝ] ℝ).hasFDerivAt (x := Φ t)).comp_hasDerivAt
      t (hΦ t)
  have hseg : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      ‖WithLp.toLp 2 (fun i ↦ Φ t i - Φ s i)‖ ≤ (C / α) * Real.exp (-α * s) := by
    intro s t hs hst
    let u : V → ℝ := fun i ↦ Φ t i - Φ s i
    let nu : ℝ := ‖WithLp.toLp 2 u‖
    change nu ≤ (C / α) * Real.exp (-α * s)
    rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 u)) with hnu0 | hnu_pos
    · change 0 = nu at hnu0; rw [← hnu0]; positivity
    · let g : ℝ → ℝ := fun τ ↦ (∑ i : V, u i * Φ τ i) + nu * (C / α) * Real.exp (-α * τ)
      have hg : ∀ τ : ℝ,
          HasDerivAt g ((∑ i : V, u i * Φ' τ i) - nu * (C * Real.exp (-α * τ))) τ := fun τ ↦ by
        have hexp : HasDerivAt (fun r ↦ Real.exp (-α * r)) (-α * Real.exp (-α * τ)) τ := by
          simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-α)).exp
        have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
          (hΦ_coord τ i).const_mul (u i)
        convert hsum_d.add (hexp.const_mul (nu * (C / α))) using 1
        have hα0 : α ≠ 0 := hα.ne'; field_simp [hα0]; ring
      have hant : AntitoneOn g (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (continuous_iff_continuousAt.2 fun τ ↦ (hg τ).continuousAt).continuousOn
          (fun τ _ ↦ (hg τ).differentiableAt.differentiableWithinAt) fun τ hτ ↦ ?_
        rw [interior_Ici] at hτ; rw [(hg τ).deriv]
        have hcs : ∑ i : V, u i * Φ' τ i ≤ nu * ‖Φ' τ‖ := by
          have hin := (abs_le.mp (abs_real_inner_le_norm (WithLp.toLp 2 u) (Φ' τ))).2
          simpa [PiLp.inner_apply, nu, mul_comm] using hin
        have hb := mul_le_mul_of_nonneg_left (hbound τ hτ.le) hnu_pos.le
        linarith
      have hgt_le : g t ≤ g s := hant hs (hs.trans hst) hst
      have hdiff_sum : (∑ i : V, u i * Φ t i) - (∑ i : V, u i * Φ s i) = nu ^ 2 := by
        rw [← Finset.sum_sub_distrib, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [u]; ring
      have hnonneg : 0 ≤ nu * (C / α) * Real.exp (-α * t) := by positivity
      dsimp [g] at hgt_le
      have hsq_le : nu ^ 2 ≤ nu * ((C / α) * Real.exp (-α * s)) := by linarith
      exact le_of_mul_le_mul_left (by simpa [sq] using hsq_le) hnu_pos
  have hcauchy : CauchySeq (fun n : ℕ ↦ Φ (n : ℝ)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have htend0 :
        Filter.Tendsto (fun n : ℕ ↦ (C / α) * Real.exp (-α * (n : ℝ))) Filter.atTop (nhds 0) := by
      have hlin := Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
        tendsto_natCast_atTop_atTop
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (C / α)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend0.eventually (gt_mem_nhds hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [dist_comm, dist_eq_norm, show Φ (n : ℝ) - Φ (m : ℝ) =
        WithLp.toLp 2 (fun i ↦ Φ (n : ℝ) i - Φ (m : ℝ) i) by ext i; rfl]
      exact (hseg (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn)).trans_lt (hN m hm)
    · rw [dist_eq_norm, show Φ (m : ℝ) - Φ (n : ℝ) =
        WithLp.toLp 2 (fun i ↦ Φ (m : ℝ) i - Φ (n : ℝ) i) by ext i; rfl]
      exact (hseg (Nat.cast_nonneg n) (Nat.cast_le.mpr hnm)).trans_lt (hN n hn)
  obtain ⟨θ_lim, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨θ_lim, hlim, fun t ht ↦ ?_⟩
  have hlim_vec :
      Filter.Tendsto (fun n : ℕ ↦ WithLp.toLp 2 (fun i ↦ Φ (n : ℝ) i - Φ t i))
        Filter.atTop (nhds (θ_lim - Φ t)) := by
    convert hlim.sub tendsto_const_nhds using 1; ext n i; rfl
  refine le_of_tendsto (by simpa [norm_sub_rev] using hlim_vec.norm) ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil t)] with n hn
  exact hseg ht (Nat.le_of_ceil_le hn)

/-- **Section 3.2, Result 2, Item 3**: for a connected graph `G` (`2 ≤ Fintype.card V`), symmetric
coupling `A` supported on `G` with `∀ i j, G.Adj i j → a_min ≤ A i j` (`0 < a_min`), and
`∑ i, ω i = 0`, any trajectory remaining in `graphCohesiveSet G γ` (`0 ≤ γ < Real.pi / 2`)
satisfies exponential decay of `weightedGraphVectorField A ω (θ t)` at rate
`α = a_min * Real.cos γ * G.algebraicConnectivity > 0` and converges exponentially to a
phase-cohesive equilibrium `θ* ∈ graphCohesiveSet G γ`. -/
theorem exponential_frequencySync_of_mem_graphCohesiveSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V) (hG : G.Connected)
    {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hsupp : ∀ i j, ¬G.Adj i j → A i j = 0)
    {a_min : ℝ} (ha_pos : 0 < a_min) (ha_le : ∀ i j, G.Adj i j → a_min ≤ A i j)
    {ω : V → ℝ} (hω : ∑ i : V, ω i = 0)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_lt : γ < Real.pi / 2)
    (θ₀ : EuclideanSpace ℝ V)
    (hcoh : ∀ t ≥ 0, (weightedGraphFlow A ω t θ₀ : V → ℝ) ∈ graphCohesiveSet G γ) :
    let θ : ℝ → EuclideanSpace ℝ V := fun t ↦ weightedGraphFlow A ω t θ₀
    let α : ℝ := a_min * Real.cos γ * G.algebraicConnectivity
    0 < α ∧
      (∀ t ≥ 0,
        ‖WithLp.toLp 2 (weightedGraphVectorField A ω (θ t))‖ ≤
          Real.exp (-α * t) * ‖WithLp.toLp 2 (weightedGraphVectorField A ω θ₀)‖) ∧
      ∃ θ_star : EuclideanSpace ℝ V,
        (θ_star : V → ℝ) ∈ graphCohesiveSet G γ ∧
        weightedGraphVectorField A ω θ_star = 0 ∧
        ∀ t ≥ 0,
          ‖θ t - θ_star‖ ≤
            (‖WithLp.toLp 2 (weightedGraphVectorField A ω θ₀)‖ / α) * Real.exp (-α * t) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcos_pos : 0 < Real.cos γ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hγ_lt⟩
  have ha2_pos : 0 < G.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mpr hG
  set α : ℝ := a_min * Real.cos γ * G.algebraicConnectivity
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let θ : ℝ → EuclideanSpace ℝ V := fun t ↦ weightedGraphFlow A ω t θ₀
  let v : ℝ → V → ℝ := fun t ↦ weightedGraphVectorField A ω (θ t)
  have hθ_deriv : ∀ t i, HasDerivAt (fun s ↦ θ s i) (v t i) t :=
    fun t i ↦ hasDerivAt_weightedGraphFlow_coord A ω θ₀ t i
  have hv_deriv : ∀ t i,
      HasDerivAt (fun s ↦ v s i) ((weightedGraphJacobianMatrix A (θ t) *ᵥ v t) i) t := by
    intro t i
    have hterm : ∀ j : V,
        HasDerivAt (fun s ↦ A i j * Real.sin (θ s i - θ s j))
          (A i j * Real.cos (θ t i - θ t j) * (v t i - v t j)) t := fun j ↦ by
      have hsub := (hθ_deriv t i).sub (hθ_deriv t j)
      simpa [mul_assoc] using ((Real.hasDerivAt_sin (θ t i - θ t j)).comp t hsub).const_mul (A i j)
    have hfull := (hasDerivAt_const t (ω i)).sub
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j)
    rw [weightedGraphJacobianMatrix_mulVec_apply]
    convert hfull using 1
    · ext s; simp [v, weightedGraphVectorField_apply]
    · simp
  have hrate : ∀ t ≥ 0,
      ‖WithLp.toLp 2 (weightedGraphVectorField A ω (θ t))‖ ≤
        Real.exp (-α * t) * ‖WithLp.toLp 2 (weightedGraphVectorField A ω θ₀)‖ := by
    intro t ht
    have hE_bound := norm_sq_le_exp_of_energy_le hv_deriv
      (fun s ↦ by rw [sum_weightedGraphVectorField hA, hω])
      (by positivity : 0 ≤ a_min * Real.cos γ) ht
      (fun s i j ↦ A i j * Real.cos (θ s i - θ s j))
      (fun _ _ i j hij ↦ by simp [hsupp i j hij])
      (fun s hs i j hij ↦ by
        have hdiff : |θ s i - θ s j| ≤ γ := hcoh s hs.1 i j hij
        have hcos_le : Real.cos γ ≤ Real.cos (θ s i - θ s j) := by
          rw [← Real.cos_abs (θ s i - θ s j)]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg _, hdiff.trans (by linarith [Real.pi_pos])⟩
            ⟨hγ_nonneg, by linarith [Real.pi_pos]⟩ hdiff
        exact mul_le_mul (ha_le i j hij) hcos_le hcos_pos.le (by linarith [ha_le i j hij]))
      (fun s _ ↦ by
        have hexp : 2 * ∑ i : V, v s i * (weightedGraphJacobianMatrix A (θ s) *ᵥ v s) i =
            -(2 * ∑ i : V, ∑ j : V,
              A i j * v s i * (Real.cos (θ s i - θ s j) * (v s i - v s j))) := by
          simp only [weightedGraphJacobianMatrix_mulVec_apply, mul_neg, Finset.sum_neg_distrib,
            Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hexp, two_mul_sum_mul_skew_eq hA (v s)
          (fun i j ↦ Real.cos (θ s i - θ s j) * (v s i - v s j)) fun i j ↦ by
            rw [show θ s i - θ s j = -(θ s j - θ s i) by ring, Real.cos_neg]; ring]
        refine le_of_eq ?_
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    have h0_eq : θ 0 = θ₀ := congrFun (Flow.map_zero (weightedGraphFlow A ω)) θ₀
    have hv0 : v 0 = weightedGraphVectorField A ω θ₀ := by simp [v, h0_eq]
    rw [hv0, show -2 * (a_min * Real.cos γ * G.algebraicConnectivity) * t =
      (-α * t) + (-α * t) by dsimp [α]; ring, Real.exp_add, ← sq, ← mul_pow] at hE_bound
    exact (abs_le_of_sq_le_sq' hE_bound
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).2
  obtain ⟨θ_star, hlim, hdist_star⟩ :=
    exists_tendsto_of_deriv_norm_le_exp (hasDerivAt_weightedGraphFlow A ω θ₀)
      (norm_nonneg _) hα_pos fun t ht ↦ (hrate t ht).trans_eq (mul_comm _ _)
  have hθ_star_coh : (θ_star : V → ℝ) ∈ graphCohesiveSet G γ := by
    refine ((isClosed_graphCohesiveSet G γ).preimage
      (continuous_pi fun i ↦
        (EuclideanSpace.proj i : EuclideanSpace ℝ V →L[ℝ] ℝ).continuous)).mem_of_tendsto hlim ?_
    filter_upwards with n; exact hcoh (n : ℝ) (Nat.cast_nonneg n)
  have hθ_star_eq : weightedGraphVectorField A ω θ_star = 0 := by
    have hfield_lim :=
      (lipschitzWith_weightedGraphField A ω).continuous.continuousAt.tendsto.comp hlim
    have hfield_zero :
        Filter.Tendsto (fun n : ℕ ↦ weightedGraphField A ω (θ (n : ℝ))) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound0 :
          Filter.Tendsto
            (fun n : ℕ ↦
              Real.exp (-α * (n : ℝ)) * ‖WithLp.toLp 2 (weightedGraphVectorField A ω θ₀)‖)
            Filter.atTop (nhds 0) := by
        have hlin := Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos)
          tendsto_natCast_atTop_atTop
        simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const
          ‖WithLp.toLp 2 (weightedGraphVectorField A ω θ₀)‖
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hrate (n : ℝ) (Nat.cast_nonneg n)) hbound0
    exact congrArg WithLp.ofLp (tendsto_nhds_unique hfield_lim hfield_zero)
  exact ⟨hα_pos, hrate, θ_star, hθ_star_coh, hθ_star_eq, hdist_star⟩

/-- Corollary: any trajectory remaining in `graphCohesiveSet G γ` (`0 ≤ γ < Real.pi / 2`) on a
connected symmetric weighted network with `∑ i, ω i = 0` achieves asymptotic frequency
synchronization. -/
theorem asymptoticFrequencySync_of_mem_graphCohesiveSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hV : 2 ≤ Fintype.card V) (hG : G.Connected)
    {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hsupp : ∀ i j, ¬G.Adj i j → A i j = 0)
    {a_min : ℝ} (ha_pos : 0 < a_min) (ha_le : ∀ i j, G.Adj i j → a_min ≤ A i j)
    {ω : V → ℝ} (hω : ∑ i : V, ω i = 0)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ) (hγ_lt : γ < Real.pi / 2)
    (θ₀ : EuclideanSpace ℝ V)
    (hcoh : ∀ t ≥ 0, (weightedGraphFlow A ω t θ₀ : V → ℝ) ∈ graphCohesiveSet G γ) :
    IsAsymptoticallyFrequencySynchronized
      (fun t i ↦ weightedGraphFlow A ω t θ₀ i) := by
  obtain ⟨hα_pos, hrate, _⟩ :=
    exponential_frequencySync_of_mem_graphCohesiveSet hV hG hA hsupp ha_pos ha_le hω
      hγ_nonneg hγ_lt θ₀ hcoh
  let θ : ℝ → EuclideanSpace ℝ V := fun t ↦ weightedGraphFlow A ω t θ₀
  have hbound0 :
      Filter.Tendsto
        (fun t : ℝ ↦
          Real.exp (-(a_min * Real.cos γ * G.algebraicConnectivity) * t) *
            ‖WithLp.toLp 2 (weightedGraphVectorField A ω θ₀)‖)
        Filter.atTop (nhds 0) := by
    have hlin := Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos) Filter.tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const
      ‖WithLp.toLp 2 (weightedGraphVectorField A ω θ₀)‖
  intro i j
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (by simpa using hbound0.const_mul 2)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [(hasDerivAt_weightedGraphFlow_coord A ω θ₀ t i).deriv,
    (hasDerivAt_weightedGraphFlow_coord A ω θ₀ t j).deriv]
  have hi := PiLp.norm_apply_le (WithLp.toLp 2 (weightedGraphVectorField A ω (θ t))) i
  have hj := PiLp.norm_apply_le (WithLp.toLp 2 (weightedGraphVectorField A ω (θ t))) j
  rw [Real.norm_eq_abs] at hi hj
  change |weightedGraphVectorField A ω (θ t) i| ≤ _ at hi
  change |weightedGraphVectorField A ω (θ t) j| ≤ _ at hj
  have hr := hrate t ht
  rw [neg_mul] at hr
  exact (abs_sub _ _).trans (by linarith)

end ExponentialFrequencySynchronization

end Papers.arxiv_2411_17925
