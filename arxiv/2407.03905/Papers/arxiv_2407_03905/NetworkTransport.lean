module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia S. Brennan, Alain Goriely, "A
   network aggregation model for the dynamics and treatment of neurodegenerative diseases at the
   brain scale", arXiv:2407.03905 (v1), https://arxiv.org/abs/2407.03905v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import Papers.arxiv_2407_03905.Defs
public import Papers.arxiv_2407_03905.SizeDependent

import Papers.arxiv_2407_03905.LocalClearance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connectome Transport, Network Moment Closure, and Aducanumab Modelling

Formalization of Sections 2.4 and 3 of Georgia S. Brennan and Alain Goriely, *A network
aggregation model for the dynamics and treatment of neurodegenerative diseases at the brain scale*
(`arXiv:2407.03905v1`), proved under standard Lean axioms.

## Main declarations

- **Connectome graph Laplacian and spectral bridge**: `connectomeLaplacian_eq_outLaplacian`,
  `connectomeLaplacian_eq_weightedGraph_laplacian`, `connectomeLaplacian_mulVec_const`,
  `connectomeLaplacian_rowSum_zero`, `connectomeLaplacian_colSum_zero`,
  `sum_connectomeLaplacian_mulVec_eq_zero`, `connectomeLaplacian_isSymm`,
  `connectomeLaplacian_isHermitian`, `connectomeLaplacian_posSemidef`,
  `connectomeLaplacian_dotProduct_eq_dirichlet`, `connectomeLaplacian_ker_const_of_connected`,
  `connectomeLaplacian_spectral_diagonalization`.
- **Network conservation, homogeneous reduction, and moment closure**:
  `network_monomer_mass_conservation`, `network_pure_transport_conservation`,
  `network_uniform_sol_iff_local`, `network_moment_closure`,
  `network_moment_sum_diffusion_zero`, `network_total_aggMass_conservation`.
- **Aducanumab therapeutic modelling**: `critClearance_strictMono_k2`, `critClearance_drug_lt`,
  `invCritClearance_strictMono_k2`, `vivoAggMassEq_strictAnti_lam`, `vivoAggMassEq_strictMono_k2`,
  `isVivoMomentSol_const_iff`, `aducanumab_local_moment_closure`,
  `aducanumab_therapeutic_window`, `aducanumab_subcrit_reduction`,
  `aducanumab_enhanced_clearance_window`.

## Source correspondence

Corresponds to `drug_model_paper.tex` (`arXiv:2407.03905v1`):
- Section 2.4 (lines 472–522): connectome graph Laplacian, `\eqref{super_general_system}`, and
  the network moment closure equations `\eqref{eq:brainwide_M}`–`\eqref{Mj}` (replacing the
  misprinted node-indexed diffusivity $\rho_j$ with size-independent $\rho_0$).
- Section 3 (lines 543–610): kinetic inhibition $\tilde{k}_2 = \Delta k \, k_2$, enhanced
  clearance `\eqref{eq:pharam_clearance}`, modified system `\eqref{eq:vivo4_adu}`, and the
  therapeutic clearance window $\tilde{\lambda}_{\mathrm{crit}} < \lambda <
  \lambda_{\mathrm{crit}}$.
-/

public section

namespace Papers.arxiv_2407_03905

open PaperLib
open scoped Matrix

/-! ### Section 2.4: Connectome Graph Laplacian and Spectral Bridge -/

/-- The connectome Laplacian matrix coincides with the directed out-Laplacian of `Matrix.of A`. -/
theorem connectomeLaplacian_eq_outLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) :
    connectomeLaplacian A = (Matrix.of A).outLaplacian := by
  ext i j
  rw [connectomeLaplacian_apply, Matrix.outLaplacian_apply, Matrix.outWeight_def]
  simp only [Matrix.of_apply]

/-- For any finite weighted undirected graph, `connectomeLaplacian X.weight` agrees with
`X.laplacian`. -/
theorem connectomeLaplacian_eq_weightedGraph_laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph.WeightedGraph V) :
    connectomeLaplacian X.weight = X.laplacian := by
  rw [connectomeLaplacian_eq_outLaplacian, X.laplacian_def, X.weightMatrix_def]

/-- Constant concentration vectors lie in the right kernel of the connectome Laplacian, so no
diffusive transport occurs between regions of equal concentration. -/
theorem connectomeLaplacian_mulVec_const {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (c : ℝ) :
    (connectomeLaplacian A).mulVec (fun _ ↦ c) = 0 := by
  rw [connectomeLaplacian_eq_outLaplacian]
  exact (Matrix.of A).outLaplacian_mulVec_const c

/-- Every row of `connectomeLaplacian A` sums to zero. -/
theorem connectomeLaplacian_rowSum_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (i : V) :
    ∑ j : V, connectomeLaplacian A i j = 0 := by
  have h := congrFun (connectomeLaplacian_mulVec_const A 1) i
  simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] using h

/-- For a symmetric adjacency weight matrix `A`, every column of `connectomeLaplacian A` sums to
zero. -/
theorem connectomeLaplacian_colSum_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → ℝ} (hA : ∀ i j, A i j = A j i) (j : V) :
    ∑ i : V, connectomeLaplacian A i j = 0 := by
  have hsymm : (Matrix.of A).IsSymm := Matrix.ext fun i k ↦ hA k i
  have hbal : (Matrix.of A).IsWeightBalanced := hsymm.isWeightBalanced
  have h0 :=
    congrFun ((Matrix.isWeightBalanced_iff_vecMul_one_outLaplacian (Matrix.of A)).mp hbal) j
  have hcol : ∑ i : V, (Matrix.of A).outLaplacian i j = 0 := by
    simpa only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply] using h0
  simpa only [connectomeLaplacian_eq_outLaplacian] using hcol

/-- For symmetric adjacency weights `A`, the connectome Laplacian preserves total nodal mass under
matrix multiplication. -/
theorem sum_connectomeLaplacian_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → ℝ} (hA : ∀ i j, A i j = A j i) (v : V → ℝ) :
    ∑ i : V, (connectomeLaplacian A).mulVec v i = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_mul, connectomeLaplacian_colSum_zero hA j, zero_mul]

/-- The connectome Laplacian of a weighted undirected graph is symmetric. -/
theorem connectomeLaplacian_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph.WeightedGraph V) :
    (connectomeLaplacian X.weight).IsSymm := by
  rw [connectomeLaplacian_eq_weightedGraph_laplacian]
  exact X.isSymm_laplacian

/-- The connectome Laplacian of a weighted undirected graph is Hermitian. -/
theorem connectomeLaplacian_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph.WeightedGraph V) :
    (connectomeLaplacian X.weight).IsHermitian := by
  rw [connectomeLaplacian_eq_weightedGraph_laplacian]
  exact X.isHermitian_laplacian

/-- The connectome Laplacian of a weighted undirected graph is positive semidefinite. -/
theorem connectomeLaplacian_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph.WeightedGraph V) :
    (connectomeLaplacian X.weight).PosSemidef := by
  rw [connectomeLaplacian_eq_weightedGraph_laplacian]
  exact X.posSemidef_laplacian

/-- Dirichlet energy identity for the connectome Laplacian of a weighted undirected graph. -/
theorem connectomeLaplacian_dotProduct_eq_dirichlet {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph.WeightedGraph V) (v : V → ℝ) :
    v ⬝ᵥ (connectomeLaplacian X.weight).mulVec v =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, X.weight i j * (v i - v j) ^ 2 := by
  rw [connectomeLaplacian_eq_weightedGraph_laplacian]
  exact X.dotProduct_laplacian_mulVec_eq_dirichlet v

/-- On a connected weighted graph, the kernel of the connectome Laplacian has dimension one and
consists precisely of constant vertex functions. -/
theorem connectomeLaplacian_ker_const_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph.WeightedGraph V) (hconn : X.graph.Connected) :
    Module.finrank ℝ (LinearMap.ker (connectomeLaplacian X.weight).toLin') = 1 ∧
      ∀ v : V → ℝ, ((connectomeLaplacian X.weight).mulVec v = 0 ↔ ∀ i j : V, v i = v j) := by
  rw [connectomeLaplacian_eq_weightedGraph_laplacian]
  refine ⟨X.finrank_ker_toLin'_laplacian_eq_one hconn, fun v ↦ ⟨fun hv ↦ ?_, fun hconst ↦ ?_⟩⟩
  · refine (X.laplacian_quad_eq_zero_iff_const hconn v).mp ?_
    rw [hv, dotProduct_zero]
  · obtain ⟨i₀⟩ := hconn.nonempty
    have hv_eq : v = fun _ ↦ v i₀ := funext fun i ↦ hconst i i₀
    rw [hv_eq]
    exact X.laplacian_mulVec_const (v i₀)

/-- Orthogonal spectral diagonalization of the connectome Laplacian for a connected weighted
graph on at least two vertices, identifying its least nonzero eigenvalue with the weighted
algebraic connectivity. -/
theorem connectomeLaplacian_spectral_diagonalization {V : Type*} [Fintype V] [DecidableEq V]
    (X : SimpleGraph.WeightedGraph V) (hconn : X.graph.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    let hH := connectomeLaplacian_isHermitian X
    let U : Matrix V V ℝ := hH.eigenvectorUnitary
    connectomeLaplacian X.weight = U * Matrix.diagonal hH.eigenvalues * Uᵀ ∧
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i : V, 0 ≤ hH.eigenvalues i) ∧
      IsLeast {μ : ℝ | μ ≠ 0 ∧ μ ∈ Set.range hH.eigenvalues} X.algebraicConnectivity ∧
      0 < X.algebraicConnectivity := by
  intro hH U
  have hU_mem : U ∈ Matrix.unitaryGroup V ℝ := hH.eigenvectorUnitary.2
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : U * Uᵀ = 1 := by
    simpa only [hstar] using (Matrix.mem_unitaryGroup_iff.mp hU_mem)
  have hUUt : Uᵀ * U = 1 := by
    simpa only [hstar] using (Matrix.mem_unitaryGroup_iff'.mp hU_mem)
  have hspec : connectomeLaplacian X.weight = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hth := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hth
    simpa only [U, hstar, Function.id_comp] using hth
  have heig_nn : ∀ i : V, 0 ≤ hH.eigenvalues i := fun i ↦
    (connectomeLaplacian_posSemidef X).eigenvalues_nonneg i
  have heig_eq : hH.eigenvalues = X.isHermitian_laplacian.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hH X.isHermitian_laplacian).mpr
      (congrArg Matrix.charpoly (connectomeLaplacian_eq_weightedGraph_laplacian X))
  have hleast :
      IsLeast {μ : ℝ | μ ≠ 0 ∧ μ ∈ Set.range hH.eigenvalues} X.algebraicConnectivity := by
    rw [heig_eq]
    exact X.isLeast_nonzero_eigenvalue_algebraicConnectivity hconn hcard
  exact ⟨hspec, hUU, hUUt, heig_nn, hleast, X.algebraicConnectivity_pos hconn hcard⟩

/-! ### Section 2.4: Network Conservation, Homogeneous Reduction, and Moment Closure -/

/-- Total monomer mass across all connectome nodes is conserved along any network aggregation
solution with symmetric adjacency weights. -/
theorem network_monomer_mass_conservation {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → ℝ} (hA : ∀ i j, A i j = A j i)
    {rho : ℕ → ℝ} {kN k2 KM kPlus : ℝ} {lam : ℕ → V → ℝ}
    {m : ℝ → V → ℝ} {p : ℝ → ℕ → V → ℝ}
    (hsol : IsNetworkAggregationSol A rho kN k2 KM kPlus lam m p) (t : ℝ) :
    ∑ j : V, m t j = ∑ j : V, m 0 j := by
  rw [isNetworkAggregationSol_def] at hsol
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ ∑ j : V, m τ j) 0 s := fun s ↦ by
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hsol s j).1
    have hzero : (∑ j : V, -rho 1 * (connectomeLaplacian A).mulVec (m s) j) = 0 := by
      rw [← Finset.mul_sum, sum_connectomeLaplacian_mulVec_eq_zero hA (m s), mul_zero]
    exact hzero ▸ hsum
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Under pure transport without nucleation, elongation, or clearance, total concentration of
every aggregate species `i ≥ 2` across all connectome nodes is conserved in time. -/
theorem network_pure_transport_conservation {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → ℝ} (hA : ∀ i j, A i j = A j i)
    {rho : ℕ → ℝ} {kN k2 KM kPlus : ℝ} {lam : ℕ → V → ℝ}
    {m : ℝ → V → ℝ} {p : ℝ → ℕ → V → ℝ}
    (hsol : IsNetworkAggregationSol A rho kN k2 KM kPlus lam m p)
    (hkN : kN = 0) (hk2 : k2 = 0) (hkPlus : kPlus = 0) (hlam : ∀ i j, lam i j = 0)
    {i : ℕ} (hi : 2 ≤ i) (t : ℝ) :
    ∑ j : V, p t i j = ∑ j : V, p 0 i j := by
  rw [isNetworkAggregationSol_def] at hsol
  have hderiv_node : ∀ s : ℝ, ∀ j : V,
      HasDerivAt (fun τ ↦ p τ i j) (-rho i * (connectomeLaplacian A).mulVec (p s i) j) s := by
    intro s j
    rcases eq_or_lt_of_le hi with rfl | hi3
    · simpa only [hkN, hk2, hkPlus, hlam 2 j, zero_mul, mul_zero, sub_zero, add_zero] using
        (hsol s j).2.1
    · simpa only [hkPlus, hlam i j, zero_mul, mul_zero, sub_zero, add_zero] using
        (hsol s j).2.2 i hi3
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ ∑ j : V, p τ i j) 0 s := fun s ↦ by
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hderiv_node s j
    have hzero : (∑ j : V, -rho i * (connectomeLaplacian A).mulVec (p s i) j) = 0 := by
      rw [← Finset.mul_sum, sum_connectomeLaplacian_mulVec_eq_zero hA (p s i), mul_zero]
    exact hzero ▸ hsum
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- On a nonempty connectome, a spatially uniform state solves the network aggregation system
if and only if its common nodal profile solves the local aggregation system. -/
theorem network_uniform_sol_iff_local {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : V → V → ℝ) (rho : ℕ → ℝ) (kN k2 KM kPlus m0 : ℝ)
    (lam : ℕ → V → ℝ) (lamLoc : ℕ → ℝ)
    (m : ℝ → V → ℝ) (p : ℝ → ℕ → V → ℝ) (pLoc : ℝ → ℕ → ℝ)
    (hm : ∀ t j, m t j = m0) (hp : ∀ t i j, p t i j = pLoc t i)
    (hlam : ∀ i j, lam i j = lamLoc i) :
    IsNetworkAggregationSol A rho kN k2 KM kPlus lam m p ↔
      IsVivoLocalSol m0 kN k2 KM kPlus lamLoc pLoc := by
  rw [isNetworkAggregationSol_def, isVivoLocalSol_def]
  have hm_fun : ∀ j, (fun s ↦ m s j) = fun _ ↦ m0 := fun j ↦ funext fun s ↦ hm s j
  have hp_fun : ∀ i j, (fun s ↦ p s i j) = fun s ↦ pLoc s i :=
    fun i j ↦ funext fun s ↦ hp s i j
  have hm_vec : ∀ t, m t = fun _ ↦ m0 := fun t ↦ funext fun j ↦ hm t j
  have hp_vec : ∀ t i, p t i = fun _ ↦ pLoc t i := fun t i ↦ funext fun j ↦ hp t i j
  have hp_agg : ∀ t j, (fun i ↦ p t i j) = pLoc t := fun t j ↦ funext fun i ↦ hp t i j
  have hLm : ∀ t j, (connectomeLaplacian A).mulVec (m t) j = 0 := fun t j ↦ by
    rw [hm_vec t, connectomeLaplacian_mulVec_const]; rfl
  have hLp : ∀ t i j, (connectomeLaplacian A).mulVec (p t i) j = 0 := fun t i j ↦ by
    rw [hp_vec t i, connectomeLaplacian_mulVec_const]; rfl
  constructor
  · intro hnet t
    obtain ⟨j₀⟩ := ‹Nonempty V›
    obtain ⟨_, hp2, hpi⟩ := hnet t j₀
    rw [hp_fun 2 j₀, hLp t 2 j₀, mul_zero, zero_sub, ← neg_mul, hlam 2 j₀, hm t j₀,
      hp t 2 j₀, hp_agg t j₀] at hp2
    refine ⟨hp2, fun i hi ↦ ?_⟩
    have hi' := hpi i hi
    rw [hp_fun i j₀, hLp t i j₀, mul_zero, zero_sub, ← neg_mul, hlam i j₀, hm t j₀,
      hp t i j₀, hp t (i - 1) j₀] at hi'
    exact hi'
  · intro hloc t j
    obtain ⟨hp2, hpi⟩ := hloc t
    refine ⟨?_, ?_, fun i hi ↦ ?_⟩
    · rw [hm_fun j, hLm t j, mul_zero]
      exact hasDerivAt_const t m0
    · rw [hp_fun 2 j, hLp t 2 j, mul_zero, zero_sub, ← neg_mul, hlam 2 j, hm t j,
        hp t 2 j, hp_agg t j]
      exact hp2
    · rw [hp_fun i j, hLp t i j, mul_zero, zero_sub, ← neg_mul, hlam i j, hm t j,
        hp t i j, hp t (i - 1) j]
      exact hpi i hi

private noncomputable def networkRhs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) (rho0 kN k2 KM kPlus : ℝ) (lam : ℕ → V → ℝ)
    (m : ℝ → V → ℝ) (p : ℝ → ℕ → V → ℝ) (j : V) (k : ℕ) (t : ℝ) : ℝ :=
  match k with
  | 0 => -rho0 * (connectomeLaplacian A).mulVec (p t 2) j - lam 2 j * p t 2 j +
      kN * m t j ^ 2 - 2 * kPlus * m t j * p t 2 j +
      k2 * satFactor KM (aggMass (fun i ↦ p t i j)) * m t j ^ 2 *
        aggMass (fun i ↦ p t i j)
  | n + 1 => -rho0 * (connectomeLaplacian A).mulVec (p t (n + 3)) j -
      lam (n + 3) j * p t (n + 3) j + 2 * kPlus * m t j * (p t (n + 2) j - p t (n + 3) j)

private theorem network_hasDerivAt {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → ℝ} {rho : ℕ → ℝ} {rho0 kN k2 KM kPlus : ℝ}
    {lam : ℕ → V → ℝ} {m : ℝ → V → ℝ} {p : ℝ → ℕ → V → ℝ}
    (hsol : IsNetworkAggregationSol A rho kN k2 KM kPlus lam m p)
    (hrho : ∀ i ≥ 2, rho i = rho0) (j : V) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ p s (k + 2) j)
      (networkRhs A rho0 kN k2 KM kPlus lam m p j k t) t := by
  rw [isNetworkAggregationSol_def] at hsol
  rcases hsol t j with ⟨_, h2, hi⟩
  cases k with
  | zero => simpa only [networkRhs, hrho 2 (le_refl 2)] using h2
  | succ n =>
    have hsucc : n + 1 + 2 = n + 3 := by omega
    have hsub : n + 3 - 1 = n + 2 := by omega
    simpa only [networkRhs, hsucc, hsub, hrho (n + 3) (by omega)] using hi (n + 3) (by omega)

private theorem summable_of_local_hasDerivAt {f f' : ℕ → ℝ → ℝ}
    (hderiv : ∀ k t, HasDerivAt (f k) (f' k t) t)
    (hloc : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ, ‖f' k s‖ ≤ u k)
    {t₀ : ℝ} (hs0 : Summable fun k : ℕ ↦ f k t₀) (t : ℝ) :
    Summable fun k : ℕ ↦ f k t := by
  let S : Set ℝ := {x | Summable fun k : ℕ ↦ f k x}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hloc x with ⟨r, hr, u, hu, hle⟩
    have hx_mem : x ∈ Set.Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx_mem) fun y hy ↦ ?_
    exact summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun k s _ ↦ hderiv k s) (fun k s hs ↦ hle s hs k) hx_mem hx hy
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hloc x with ⟨r, hr, u, hu, hle⟩
    have hx_mem : x ∈ Set.Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx_mem) fun y hy hyS ↦ ?_
    exact hx (summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun k s _ ↦ hderiv k s) (fun k s hs ↦ hle s hs k) hy hyS hx_mem)
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hne : S ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨t₀, hs0⟩
  have huniv : S = Set.univ := (isClopen_iff.mp hclopen).resolve_left hne
  exact show t ∈ S by rw [huniv]; trivial

/-- Termwise moment closure for the network aggregation system under size-independent aggregate
diffusivity, weighted initial summability, local uniform derivative domination, and bounded nodal
clearance rates. -/
theorem network_moment_closure {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → ℝ} {rho : ℕ → ℝ} {rho0 kN k2 KM kPlus : ℝ}
    {lam : ℕ → V → ℝ} {m : ℝ → V → ℝ} {p : ℝ → ℕ → V → ℝ}
    (hsol : IsNetworkAggregationSol A rho kN k2 KM kPlus lam m p)
    (hrho : ∀ i ≥ 2, rho i = rho0)
    {t₀ : ℝ}
    (hm0 : ∀ j : V, Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t₀ (k + 2) j)
    (hdom : ∀ (j : V) (t : ℝ), ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ,
        ‖((k + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ (k + 2) j) s‖ ≤ u k)
    (hlam_bdd : ∀ j : V, ∃ L : ℝ, ∀ i ≥ 2, |lam i j| ≤ L) :
    ∀ (t : ℝ) (j : V),
      HasDerivAt (fun s ↦ aggNumber (fun i ↦ p s i j))
        (-∑' k : ℕ, lam (k + 2) j * p t (k + 2) j -
          rho0 * (connectomeLaplacian A).mulVec (fun k ↦ aggNumber (fun i ↦ p t i k)) j +
          kN * m t j ^ 2 +
          k2 * satFactor KM (aggMass (fun i ↦ p t i j)) * m t j ^ 2 *
            aggMass (fun i ↦ p t i j)) t ∧
      HasDerivAt (fun s ↦ aggMass (fun i ↦ p s i j))
        (-∑' k : ℕ, lam (k + 2) j * ((k + 2 : ℕ) : ℝ) * p t (k + 2) j -
          rho0 * (connectomeLaplacian A).mulVec (fun k ↦ aggMass (fun i ↦ p t i k)) j +
          2 * kN * m t j ^ 2 + 2 * kPlus * m t j * aggNumber (fun i ↦ p t i j) +
          2 * k2 * satFactor KM (aggMass (fun i ↦ p t i j)) * m t j ^ 2 *
            aggMass (fun i ↦ p t i j)) t := by
  let dp := networkRhs A rho0 kN k2 KM kPlus lam m p
  have hloc_m : ∀ (j : V) (t : ℝ), ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ, ‖((k + 2 : ℕ) : ℝ) * dp j k s‖ ≤ u k := by
    intro j t
    rcases hdom j t with ⟨r, hr, u, hu, hle⟩
    refine ⟨r, hr, u, hu, fun s hs k ↦ ?_⟩
    dsimp [dp]; rw [← (network_hasDerivAt hsol hrho j k s).deriv]; exact hle s hs k
  have hm_sum : ∀ (k : V) (t : ℝ), Summable fun i : ℕ ↦ ((i + 2 : ℕ) : ℝ) * p t (i + 2) k :=
    fun k t ↦ summable_of_local_hasDerivAt (f := fun i s ↦ ((i + 2 : ℕ) : ℝ) * p s (i + 2) k)
      (fun i y ↦ (network_hasDerivAt hsol hrho k i y).const_mul ((i + 2 : ℕ) : ℝ))
      (hloc_m k) (hm0 k) t
  have hp_sum : ∀ (k : V) (t : ℝ), Summable fun i : ℕ ↦ p t (i + 2) k := fun k t ↦ by
    refine Summable.of_norm_bounded (hm_sum k t).norm fun i ↦ ?_
    have hi1 : (1 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by norm_cast; omega
    calc ‖p t (i + 2) k‖
        ≤ ((i + 2 : ℕ) : ℝ) * ‖p t (i + 2) k‖ := le_mul_of_one_le_left (norm_nonneg _) hi1
      _ = ‖((i + 2 : ℕ) : ℝ) * p t (i + 2) k‖ := by
          rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg (i + 2))]
  intro t j
  rcases hloc_m j t with ⟨r, hr, u, hu, hle_m⟩
  have ht_mem : t ∈ Set.Ioo (t - r) (t + r) := ⟨by linarith, by linarith⟩
  have hle_p : ∀ k s, s ∈ Set.Ioo (t - r) (t + r) → ‖dp j k s‖ ≤ u k := fun k s hs ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
    have hmul : ‖dp j k s‖ ≤ ((k + 2 : ℕ) : ℝ) * ‖dp j k s‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hk1
    rw [← Real.norm_of_nonneg (Nat.cast_nonneg (k + 2)), ← norm_mul] at hmul
    exact hmul.trans (hle_m s hs k)
  have hP_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ network_hasDerivAt hsol hrho j k y) hle_p ht_mem (hp_sum j t) ht_mem
  have hM_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ (network_hasDerivAt hsol hrho j k y).const_mul ((k + 2 : ℕ) : ℝ))
    (fun k s hs ↦ hle_m s hs k) ht_mem (hm_sum j t) ht_mem
  have hdp_sum : Summable fun k : ℕ ↦ dp j k t :=
    Summable.of_norm_bounded hu fun k ↦ hle_p k t ht_mem
  have hdm_sum : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * dp j k t :=
    Summable.of_norm_bounded hu fun k ↦ hle_m t ht_mem k
  obtain ⟨L, hL⟩ := hlam_bdd j
  have hlp_sum : Summable fun k : ℕ ↦ lam (k + 2) j * p t (k + 2) j := by
    refine Summable.of_norm_bounded ((hp_sum j t).norm.mul_left L) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hL (k + 2) (by omega)) (abs_nonneg _)
  have hlm_sum : Summable fun k : ℕ ↦ lam (k + 2) j * ((k + 2 : ℕ) : ℝ) * p t (k + 2) j := by
    refine Summable.of_norm_bounded ((hm_sum j t).norm.mul_left L) fun k ↦ ?_
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (hL (k + 2) (by omega)) (abs_nonneg _)
  have hLp_comp : ∀ k : V, Summable fun i : ℕ ↦ connectomeLaplacian A j k * p t (i + 2) k :=
    fun k ↦ (hp_sum k t).mul_left (connectomeLaplacian A j k)
  have hLm_comp : ∀ k : V,
      Summable fun i : ℕ ↦ connectomeLaplacian A j k * (((i + 2 : ℕ) : ℝ) * p t (i + 2) k) :=
    fun k ↦ (hm_sum k t).mul_left (connectomeLaplacian A j k)
  have hLp_sum : Summable fun i : ℕ ↦ (connectomeLaplacian A).mulVec (p t (i + 2)) j := by
    simp only [Matrix.mulVec, dotProduct]
    exact summable_sum fun k _ ↦ hLp_comp k
  have hLm_sum : Summable fun i : ℕ ↦
      ((i + 2 : ℕ) : ℝ) * (connectomeLaplacian A).mulVec (p t (i + 2)) j := by
    have hfun : (fun i : ℕ ↦ ((i + 2 : ℕ) : ℝ) * (connectomeLaplacian A).mulVec (p t (i + 2)) j) =
        fun i ↦ ∑ k : V, connectomeLaplacian A j k * (((i + 2 : ℕ) : ℝ) * p t (i + 2) k) := by
      ext i; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun]
    exact summable_sum fun k _ ↦ hLm_comp k
  have hLp_tsum : (∑' i : ℕ, (connectomeLaplacian A).mulVec (p t (i + 2)) j) =
      (connectomeLaplacian A).mulVec (fun k ↦ aggNumber (fun i ↦ p t i k)) j := by
    simp only [Matrix.mulVec, dotProduct, aggNumber_def]
    rw [(hasSum_sum fun k _ ↦ (hLp_comp k).hasSum).tsum_eq]
    exact Finset.sum_congr rfl fun k _ ↦ tsum_mul_left
  have hLm_tsum : (∑' i : ℕ, ((i + 2 : ℕ) : ℝ) * (connectomeLaplacian A).mulVec (p t (i + 2)) j) =
      (connectomeLaplacian A).mulVec (fun k ↦ aggMass (fun i ↦ p t i k)) j := by
    simp only [Matrix.mulVec, dotProduct, aggMass_def, Finset.mul_sum]
    have hfun : (fun i : ℕ ↦ ∑ k : V, ((i + 2 : ℕ) : ℝ) *
        (connectomeLaplacian A j k * p t (i + 2) k)) =
        fun i ↦ ∑ k : V, connectomeLaplacian A j k * (((i + 2 : ℕ) : ℝ) * p t (i + 2) k) := by
      ext i; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun, (hasSum_sum fun k _ ↦ (hLm_comp k).hasSum).tsum_eq]
    exact Finset.sum_congr rfl fun k _ ↦ tsum_mul_left
  have hp_shift := (summable_nat_add_iff 1).2 (hp_sum j t)
  have hm_shift := (summable_nat_add_iff 1).2 (hm_sum j t)
  have hlp_shift := (summable_nat_add_iff 1).2 hlp_sum
  have hlm_shift := (summable_nat_add_iff 1).2 hlm_sum
  have hLp_shift := (summable_nat_add_iff 1).2 hLp_sum
  have hLm_shift := (summable_nat_add_iff 1).2 hLm_sum
  have hP_tail : (∑' n : ℕ, dp j (n + 1) t) =
      -rho0 * (∑' n : ℕ, (connectomeLaplacian A).mulVec (p t (n + 3)) j) -
        (∑' n : ℕ, lam (n + 3) j * p t (n + 3) j) +
        2 * kPlus * m t j * ((∑' n : ℕ, p t (n + 2) j) - ∑' n : ℕ, p t (n + 3) j) := by
    have hterm : (fun n : ℕ ↦ dp j (n + 1) t) = fun n : ℕ ↦
        (-rho0 * (connectomeLaplacian A).mulVec (p t (n + 3)) j -
          lam (n + 3) j * p t (n + 3) j) +
          2 * kPlus * m t j * (p t (n + 2) j - p t (n + 3) j) := by
      ext n; dsimp [dp, networkRhs]
    have hs1 := (hLp_shift.mul_left (-rho0)).sub hlp_shift
    have hs2 := ((hp_sum j t).sub hp_shift).mul_left (2 * kPlus * m t j)
    rw [hterm, hs1.tsum_add hs2, (hLp_shift.mul_left (-rho0)).tsum_sub hlp_shift,
      tsum_mul_left, tsum_mul_left, (hp_sum j t).tsum_sub hp_shift]
  have hP_eq : (∑' k : ℕ, dp j k t) =
      -∑' k : ℕ, lam (k + 2) j * p t (k + 2) j -
        rho0 * (connectomeLaplacian A).mulVec (fun k ↦ aggNumber (fun i ↦ p t i k)) j +
        kN * m t j ^ 2 +
        k2 * satFactor KM (aggMass (fun i ↦ p t i j)) * m t j ^ 2 *
          aggMass (fun i ↦ p t i j) := by
    rw [hdp_sum.tsum_eq_zero_add, hP_tail, ← hLp_tsum, hLp_sum.tsum_eq_zero_add,
      hlp_sum.tsum_eq_zero_add, (hp_sum j t).tsum_eq_zero_add]
    dsimp [dp, networkRhs]; ring
  have hM_tail : (∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * dp j (n + 1) t) =
      -rho0 * (∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * (connectomeLaplacian A).mulVec (p t (n + 3)) j) -
        (∑' n : ℕ, lam (n + 3) j * ((n + 3 : ℕ) : ℝ) * p t (n + 3) j) +
        2 * kPlus * m t j * (((∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * p t (n + 2) j) -
          ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * p t (n + 3) j) + ∑' n : ℕ, p t (n + 2) j) := by
    have hterm : (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) * dp j (n + 1) t) = fun n : ℕ ↦
        (-rho0 * (((n + 3 : ℕ) : ℝ) * (connectomeLaplacian A).mulVec (p t (n + 3)) j) -
          lam (n + 3) j * ((n + 3 : ℕ) : ℝ) * p t (n + 3) j) +
          2 * kPlus * m t j * ((((n + 2 : ℕ) : ℝ) * p t (n + 2) j -
            ((n + 3 : ℕ) : ℝ) * p t (n + 3) j) + p t (n + 2) j) := by
      ext n; dsimp [dp, networkRhs]; push_cast; ring
    have hs1 := (hLm_shift.mul_left (-rho0)).sub hlm_shift
    have hs2 := (((hm_sum j t).sub hm_shift).add (hp_sum j t)).mul_left (2 * kPlus * m t j)
    rw [hterm, hs1.tsum_add hs2, (hLm_shift.mul_left (-rho0)).tsum_sub hlm_shift,
      tsum_mul_left, tsum_mul_left, ((hm_sum j t).sub hm_shift).tsum_add (hp_sum j t),
      (hm_sum j t).tsum_sub hm_shift]
  have hM_eq : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * dp j k t) =
      -∑' k : ℕ, lam (k + 2) j * ((k + 2 : ℕ) : ℝ) * p t (k + 2) j -
        rho0 * (connectomeLaplacian A).mulVec (fun k ↦ aggMass (fun i ↦ p t i k)) j +
        2 * kN * m t j ^ 2 + 2 * kPlus * m t j * aggNumber (fun i ↦ p t i j) +
        2 * k2 * satFactor KM (aggMass (fun i ↦ p t i j)) * m t j ^ 2 *
          aggMass (fun i ↦ p t i j) := by
    rw [hdm_sum.tsum_eq_zero_add, hM_tail, ← hLm_tsum, hLm_sum.tsum_eq_zero_add,
      hlm_sum.tsum_eq_zero_add, (hm_sum j t).tsum_eq_zero_add, aggNumber_def]
    dsimp [dp, networkRhs]
    simp only [Nat.add_assoc]
    push_cast; ring
  have hP_fun : (fun s ↦ aggNumber (fun i ↦ p s i j)) = fun s ↦ ∑' k : ℕ, p s (k + 2) j :=
    funext fun s ↦ aggNumber_def (fun i ↦ p s i j)
  have hM_fun : (fun s ↦ aggMass (fun i ↦ p s i j)) =
      fun s ↦ ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * p s (k + 2) j :=
    funext fun s ↦ aggMass_def (fun i ↦ p s i j)
  exact ⟨hP_fun ▸ hP_eq ▸ hP_deriv, hM_fun ▸ hM_eq ▸ hM_deriv⟩

/-- For symmetric connectome weights, the sum of the diffusive moment transport terms over all
nodes vanishes identically. -/
theorem network_moment_sum_diffusion_zero {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → ℝ} (hA : ∀ i j, A i j = A j i) (rho0 : ℝ)
    (p : ℝ → ℕ → V → ℝ) (t : ℝ) :
    ∑ j : V, (-rho0 * (connectomeLaplacian A).mulVec
      (fun k ↦ aggMass (fun i ↦ p t i k)) j) = 0 := by
  rw [← Finset.mul_sum, sum_connectomeLaplacian_mulVec_eq_zero hA, mul_zero]

/-- Under pure network transport (`kN = 0`, `k2 = 0`, `kPlus = 0`, `lam = 0`, size-independent
diffusivity, and symmetric weights), total brain-wide aggregate mass is conserved in time. -/
theorem network_total_aggMass_conservation {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → ℝ} (hA : ∀ i j, A i j = A j i)
    {rho : ℕ → ℝ} {rho0 kN k2 KM kPlus : ℝ}
    {lam : ℕ → V → ℝ} {m : ℝ → V → ℝ} {p : ℝ → ℕ → V → ℝ}
    (hsol : IsNetworkAggregationSol A rho kN k2 KM kPlus lam m p)
    (hrho : ∀ i ≥ 2, rho i = rho0)
    (hkN : kN = 0) (hk2 : k2 = 0) (hkPlus : kPlus = 0) (hlam : ∀ i j, lam i j = 0)
    {t₀ : ℝ}
    (hm0 : ∀ j : V, Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t₀ (k + 2) j)
    (hdom : ∀ (j : V) (t : ℝ), ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ,
        ‖((k + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ (k + 2) j) s‖ ≤ u k)
    (t : ℝ) :
    ∑ j : V, aggMass (fun i ↦ p t i j) = ∑ j : V, aggMass (fun i ↦ p 0 i j) := by
  have hlam_bdd : ∀ j : V, ∃ L : ℝ, ∀ i ≥ 2, |lam i j| ≤ L := fun j ↦
    ⟨0, fun i _ ↦ by simp [hlam i j]⟩
  have hclos := network_moment_closure hsol hrho hm0 hdom hlam_bdd
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ ∑ j : V, aggMass (fun i ↦ p τ i j)) 0 s := fun s ↦ by
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ (hclos s j).2
    have hrhs : (∑ j : V, (-∑' k : ℕ, lam (k + 2) j * ((k + 2 : ℕ) : ℝ) * p s (k + 2) j -
        rho0 * (connectomeLaplacian A).mulVec (fun k ↦ aggMass (fun i ↦ p s i k)) j +
        2 * kN * m s j ^ 2 + 2 * kPlus * m s j * aggNumber (fun i ↦ p s i j) +
        2 * k2 * satFactor KM (aggMass (fun i ↦ p s i j)) * m s j ^ 2 *
          aggMass (fun i ↦ p s i j))) = 0 := by
      have hcongr : (∑ j : V, (-∑' k : ℕ, lam (k + 2) j * ((k + 2 : ℕ) : ℝ) * p s (k + 2) j -
          rho0 * (connectomeLaplacian A).mulVec (fun k ↦ aggMass (fun i ↦ p s i k)) j +
          2 * kN * m s j ^ 2 + 2 * kPlus * m s j * aggNumber (fun i ↦ p s i j) +
          2 * k2 * satFactor KM (aggMass (fun i ↦ p s i j)) * m s j ^ 2 *
            aggMass (fun i ↦ p s i j))) =
          ∑ j : V, (-rho0 * (connectomeLaplacian A).mulVec
            (fun k ↦ aggMass (fun i ↦ p s i k)) j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [hlam, hkN, hk2, hkPlus, zero_mul, tsum_zero, neg_zero, zero_sub,
          mul_zero, add_zero]
        ring
      rw [hcongr, network_moment_sum_diffusion_zero hA rho0 p s]
    exact hrhs ▸ hsum
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-! ### Section 3: Aducanumab Kinetic Inhibition and Clearance Window -/

private lemma critClearance_strictMonoOn_Ici {kPlus m0 : ℝ} (hkPlus : 0 ≤ kPlus) (hm0 : 0 < m0) :
    StrictMonoOn (fun k2 ↦ critClearance k2 kPlus m0) (Set.Ici 0) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  have hk₁_nn : 0 ≤ k₁ := hk₁
  have hk₂_pos : 0 < k₂ := hk₁_nn.trans_lt hlt
  dsimp only
  rw [critClearance_def, critClearance_def]
  have hlin : k₁ * m0 ^ 2 < k₂ * m0 ^ 2 := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hm0)
  have hrad : k₁ * m0 ^ 3 * (k₁ * m0 + 2 * kPlus) < k₂ * m0 ^ 3 * (k₂ * m0 + 2 * kPlus) := by
    have hm3 : 0 < m0 ^ 3 := pow_pos hm0 3
    have hfac1 : k₁ * m0 ^ 3 < k₂ * m0 ^ 3 := mul_lt_mul_of_pos_right hlt hm3
    have hfac2 : k₁ * m0 + 2 * kPlus < k₂ * m0 + 2 * kPlus := by nlinarith
    calc k₁ * m0 ^ 3 * (k₁ * m0 + 2 * kPlus)
        ≤ k₁ * m0 ^ 3 * (k₂ * m0 + 2 * kPlus) :=
          mul_le_mul_of_nonneg_left hfac2.le (by positivity)
      _ < k₂ * m0 ^ 3 * (k₂ * m0 + 2 * kPlus) :=
          mul_lt_mul_of_pos_right hfac1 (by positivity)
  have hsqrt : Real.sqrt (k₁ * m0 ^ 3 * (k₁ * m0 + 2 * kPlus)) <
      Real.sqrt (k₂ * m0 ^ 3 * (k₂ * m0 + 2 * kPlus)) :=
    Real.sqrt_lt_sqrt (by positivity) hrad
  linarith

/-- For fixed `kPlus ≥ 0` and `m0 > 0`, the constant-clearance critical threshold `critClearance`
is strictly increasing in the secondary nucleation rate `k2 > 0`. -/
theorem critClearance_strictMono_k2 {kPlus m0 : ℝ} (hkPlus : 0 ≤ kPlus) (hm0 : 0 < m0) :
    StrictMonoOn (fun k2 ↦ critClearance k2 kPlus m0) (Set.Ioi 0) :=
  (critClearance_strictMonoOn_Ici hkPlus hm0).mono Set.Ioi_subset_Ici_self

/-- Kinetic inhibition of secondary nucleation by a factor `0 ≤ deltaK < 1` strictly lowers the
critical clearance threshold. -/
theorem critClearance_drug_lt {k2 kPlus m0 deltaK : ℝ}
    (hk2 : 0 < k2) (hm0 : 0 < m0) (hkPlus : 0 ≤ kPlus)
    (hdelta0 : 0 ≤ deltaK) (hdelta1 : deltaK < 1) :
    critClearance (deltaK * k2) kPlus m0 < critClearance k2 kPlus m0 :=
  critClearance_strictMonoOn_Ici hkPlus hm0 (mul_nonneg hdelta0 hk2.le) hk2.le (by nlinarith)

/-- For fixed `kPlus > 0` and `m0 > 0`, the inverse-size critical clearance `invCritClearance`
is strictly increasing in the secondary nucleation rate `k2 > 0`. -/
theorem invCritClearance_strictMono_k2 {kPlus m0 : ℝ} (hkPlus : 0 < kPlus) (hm0 : 0 < m0) :
    StrictMonoOn (fun k2 ↦ invCritClearance k2 kPlus m0) (Set.Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  have hk₁_pos : 0 < k₁ := hk₁
  have hk₂_pos : 0 < k₂ := hk₂
  dsimp only
  rw [invCritClearance_def, invCritClearance_def]
  set a : ℝ := 2 * kPlus * m0
  have ha : 0 < a := by positivity
  set eps1 : ℝ := k₁ * m0 ^ 2 / a
  set eps2 : ℝ := k₂ * m0 ^ 2 / a
  have heps1 : 0 < eps1 := by positivity
  have heps_lt : eps1 < eps2 := by dsimp [eps1, eps2]; gcongr
  have hD1_eq : (3 + 4 * eps1) ^ 2 - 8 * (1 + eps1) = 16 * eps1 ^ 2 + 16 * eps1 + 1 := by ring
  have hD2_eq : (3 + 4 * eps2) ^ 2 - 8 * (1 + eps2) = 16 * eps2 ^ 2 + 16 * eps2 + 1 := by ring
  have hD_lt : (3 + 4 * eps1) ^ 2 - 8 * (1 + eps1) < (3 + 4 * eps2) ^ 2 - 8 * (1 + eps2) := by
    rw [hD1_eq, hD2_eq]; nlinarith
  have hsqrt_lt : Real.sqrt ((3 + 4 * eps1) ^ 2 - 8 * (1 + eps1)) <
      Real.sqrt ((3 + 4 * eps2) ^ 2 - 8 * (1 + eps2)) :=
    Real.sqrt_lt_sqrt (by rw [hD1_eq]; positivity) hD_lt
  change a * ((3 + 4 * eps1 + Real.sqrt ((3 + 4 * eps1) ^ 2 - 8 * (1 + eps1))) / 2) <
    a * ((3 + 4 * eps2 + Real.sqrt ((3 + 4 * eps2) ^ 2 - 8 * (1 + eps2))) / 2)
  exact mul_lt_mul_of_pos_left (by linarith) ha

private lemma critClearance_quad_pos {lam k2 kPlus m0 : ℝ}
    (hlam : 0 < lam) (hk2 : 0 < k2) (hm0 : 0 < m0) (hkPlus : 0 ≤ kPlus)
    (hcrit : lam < critClearance k2 kPlus m0) :
    0 < -lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3 := by
  let A := k2 * m0 ^ 2
  let D := k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus)
  have hD_ge : A ^ 2 ≤ D := by
    dsimp [A, D]; nlinarith [show 0 ≤ 2 * kPlus * k2 * m0 ^ 3 by positivity]
  have hA_le_sqrt := Real.le_sqrt_of_sq_le hD_ge
  have hfac : -lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3 =
      (A + Real.sqrt D - lam) * (lam - A + Real.sqrt D) := by
    have hD_eq : D = A ^ 2 + 2 * kPlus * k2 * m0 ^ 3 := by dsimp [A, D]; ring
    calc -lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3
        = Real.sqrt D ^ 2 - (lam - A) ^ 2 := by
          rw [Real.sq_sqrt ((sq_nonneg A).trans hD_ge), hD_eq]; dsimp [A]; ring
      _ = (A + Real.sqrt D - lam) * (lam - A + Real.sqrt D) := by ring
  rw [critClearance_def] at hcrit
  rw [hfac]
  exact mul_pos (by dsimp [A, D]; linarith) (by dsimp [A, D]; linarith)

/-- The positive equilibrium toxic mass `vivoAggMassEq` is strictly decreasing in clearance rate
`lam` across the subcritical interval `(0, critClearance)`. -/
theorem vivoAggMassEq_strictAnti_lam {k2 KM m0 kPlus : ℝ}
    (hk2 : 0 < k2) (hKM : 0 < KM) (hm0 : 0 < m0) (hkPlus : 0 ≤ kPlus) :
    StrictAntiOn (fun lam ↦ vivoAggMassEq k2 KM kPlus m0 lam)
      (Set.Ioo 0 (critClearance k2 kPlus m0)) := by
  intro lam1 hlam1 lam2 hlam2 hlt
  have hlam1_pos : 0 < lam1 := hlam1.1
  have hlam2_pos : 0 < lam2 := hlam2.1
  have hq2 := critClearance_quad_pos hlam2_pos hk2 hm0 hkPlus hlam2.2
  have hinv_lt : lam2⁻¹ < lam1⁻¹ := (inv_lt_inv₀ hlam2_pos hlam1_pos).mpr hlt
  have hinv_sq_lt : (lam2⁻¹) ^ 2 < (lam1⁻¹) ^ 2 := by nlinarith [inv_pos.mpr hlam2_pos]
  have hpoly_lt :
      -1 + 2 * k2 * m0 ^ 2 * lam2⁻¹ + 2 * kPlus * k2 * m0 ^ 3 * (lam2⁻¹) ^ 2 <
        -1 + 2 * k2 * m0 ^ 2 * lam1⁻¹ + 2 * kPlus * k2 * m0 ^ 3 * (lam1⁻¹) ^ 2 := by
    have h1 : 2 * k2 * m0 ^ 2 * lam2⁻¹ < 2 * k2 * m0 ^ 2 * lam1⁻¹ :=
      mul_lt_mul_of_pos_left hinv_lt (by positivity)
    have h2 : 2 * kPlus * k2 * m0 ^ 3 * (lam2⁻¹) ^ 2 ≤
        2 * kPlus * k2 * m0 ^ 3 * (lam1⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left hinv_sq_lt.le (by positivity)
    linarith
  have hsq1 : vivoAggMassEq k2 KM kPlus m0 lam1 ^ 2 =
      KM * (-1 + 2 * k2 * m0 ^ 2 * lam1⁻¹ + 2 * kPlus * k2 * m0 ^ 3 * (lam1⁻¹) ^ 2) := by
    have hq1 := critClearance_quad_pos hlam1_pos hk2 hm0 hkPlus hlam1.2
    rw [vivoAggMassEq_def, div_pow, Real.sq_sqrt (mul_nonneg hKM.le hq1.le)]
    field_simp [hlam1_pos.ne']
  have hsq2 : vivoAggMassEq k2 KM kPlus m0 lam2 ^ 2 =
      KM * (-1 + 2 * k2 * m0 ^ 2 * lam2⁻¹ + 2 * kPlus * k2 * m0 ^ 3 * (lam2⁻¹) ^ 2) := by
    rw [vivoAggMassEq_def, div_pow, Real.sq_sqrt (mul_nonneg hKM.le hq2.le)]
    field_simp [hlam2_pos.ne']
  have hsq_lt : vivoAggMassEq k2 KM kPlus m0 lam2 ^ 2 <
      vivoAggMassEq k2 KM kPlus m0 lam1 ^ 2 := by
    rw [hsq1, hsq2]; exact mul_lt_mul_of_pos_left hpoly_lt hKM
  have hm1_nn : 0 ≤ vivoAggMassEq k2 KM kPlus m0 lam1 := by rw [vivoAggMassEq_def]; positivity
  have hm2_nn : 0 ≤ vivoAggMassEq k2 KM kPlus m0 lam2 := by rw [vivoAggMassEq_def]; positivity
  nlinarith

/-- For fixed positive clearance `lam > 0`, the positive equilibrium toxic mass `vivoAggMassEq` is
strictly increasing in `k2` over `{k2 | 0 < k2 ∧ lam < critClearance k2 kPlus m0}`. -/
theorem vivoAggMassEq_strictMono_k2 {lam KM m0 kPlus : ℝ}
    (hlam : 0 < lam) (hKM : 0 < KM) (hm0 : 0 < m0) (hkPlus : 0 ≤ kPlus) :
    StrictMonoOn (fun k2 ↦ vivoAggMassEq k2 KM kPlus m0 lam)
      {k2 : ℝ | 0 < k2 ∧ lam < critClearance k2 kPlus m0} := by
  intro k₁ hk₁ k₂ hk₂ hlt
  have hq1 := critClearance_quad_pos hlam hk₁.1 hm0 hkPlus hk₁.2
  have hrad_lt :
      KM * (-lam ^ 2 + 2 * lam * k₁ * m0 ^ 2 + 2 * kPlus * k₁ * m0 ^ 3) <
        KM * (-lam ^ 2 + 2 * lam * k₂ * m0 ^ 2 + 2 * kPlus * k₂ * m0 ^ 3) := by
    refine mul_lt_mul_of_pos_left ?_ hKM
    have hdiff : (-lam ^ 2 + 2 * lam * k₂ * m0 ^ 2 + 2 * kPlus * k₂ * m0 ^ 3) -
        (-lam ^ 2 + 2 * lam * k₁ * m0 ^ 2 + 2 * kPlus * k₁ * m0 ^ 3) =
        (k₂ - k₁) * (2 * lam * m0 ^ 2 + 2 * kPlus * m0 ^ 3) := by ring
    have hpos : 0 < (k₂ - k₁) * (2 * lam * m0 ^ 2 + 2 * kPlus * m0 ^ 3) := by positivity
    linarith
  dsimp only
  rw [vivoAggMassEq_def, vivoAggMassEq_def]
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (mul_nonneg hKM.le hq1.le) hrad_lt) hlam

/-- Constant `(P, M)` pairs solve the zero-nucleation closed moment system if and only if they
satisfy the algebraic equilibrium equations. -/
theorem isVivoMomentSol_const_iff {lam m0 k2 KM kPlus P M : ℝ} :
    IsVivoMomentSol lam m0 0 k2 KM kPlus (fun _ ↦ P) (fun _ ↦ M) ↔
      (-lam * P + k2 * satFactor KM M * m0 ^ 2 * M = 0 ∧
        -lam * M + 2 * kPlus * m0 * P + 2 * k2 * satFactor KM M * m0 ^ 2 * M = 0) := by
  rw [isVivoMomentSol_def]
  constructor
  · intro h
    rcases h 0 with ⟨hP, hM⟩
    refine ⟨?_, ?_⟩
    · have hu := hP.unique (hasDerivAt_const (0 : ℝ) P)
      simpa only [zero_mul, add_zero] using hu
    · have hu := hM.unique (hasDerivAt_const (0 : ℝ) M)
      simpa only [mul_zero, zero_mul, add_zero] using hu
  · rintro ⟨hP, hM⟩ t
    refine ⟨?_, ?_⟩
    · have hd := hasDerivAt_const t P
      simpa only [zero_mul, add_zero, hP] using hd
    · have hd := hasDerivAt_const t M
      simpa only [mul_zero, zero_mul, add_zero, hM] using hd

/-- Moment closure under kinetic inhibition and pharmacodynamic clearance enhancement for constant
background clearance and negligible primary nucleation. -/
theorem aducanumab_local_moment_closure {m0 k2 KM kPlus deltaK lam L Cp : ℝ}
    {p : ℝ → ℕ → ℝ}
    (hp : IsVivoLocalSol m0 0 (deltaK * k2) KM kPlus (fun _ ↦ lam + L * Cp) p)
    {t₀ : ℝ} (hm0 : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t₀ (k + 2))
    (hdom : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ,
        ‖((k + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ (k + 2)) s‖ ≤ u k) :
    IsVivoMomentSol (lam + L * Cp) m0 0 (deltaK * k2) KM kPlus
      (fun t ↦ aggNumber (p t)) (fun t ↦ aggMass (p t)) :=
  vivo_moment_closure hp hm0 hdom

/-- Aducanumab therapeutic clearance window: when `lam` lies strictly between the drug-inhibited
critical clearance `critClearance (deltaK * k2)` and the untreated threshold `critClearance k2`
(which holds for a nonempty range whenever `0 ≤ deltaK < 1`), the untreated system possesses a
positive toxic equilibrium with an unstable zero state, whereas kinetic inhibition eliminates all
positive equilibria and renders `(0, 0)` linearly stable. -/
theorem aducanumab_therapeutic_window {k2 KM kPlus m0 deltaK lam : ℝ}
    (hk2 : 0 < k2) (hKM : 0 < KM) (hm0 : 0 < m0) (hkPlus : 0 ≤ kPlus)
    (hdelta0 : 0 < deltaK)
    (hwin : critClearance (deltaK * k2) kPlus m0 < lam ∧ lam < critClearance k2 kPlus m0) :
    let mu1 := critClearance k2 kPlus m0 - lam
    let mu1Drug := critClearance (deltaK * k2) kPlus m0 - lam
    let mu2Drug := (deltaK * k2) * m0 ^ 2 - lam -
      Real.sqrt ((deltaK * k2) * m0 ^ 3 * ((deltaK * k2) * m0 + 2 * kPlus))
    (0 < vivoAggNumEq k2 KM kPlus m0 lam ∧ 0 < vivoAggMassEq k2 KM kPlus m0 lam ∧
      IsVivoMomentSol lam m0 0 k2 KM kPlus
        (fun _ ↦ vivoAggNumEq k2 KM kPlus m0 lam)
        (fun _ ↦ vivoAggMassEq k2 KM kPlus m0 lam) ∧
      0 < mu1) ∧
    ((∀ P M : ℝ, 0 ≤ M →
        (IsVivoMomentSol lam m0 0 (deltaK * k2) KM kPlus (fun _ ↦ P) (fun _ ↦ M) ↔
          P = 0 ∧ M = 0)) ∧
      mu1Drug < 0 ∧ mu2Drug < 0) := by
  have hkDrug : 0 < deltaK * k2 := mul_pos hdelta0 hk2
  have hcrit_pos : 0 < critClearance (deltaK * k2) kPlus m0 := by
    rw [critClearance_def]; positivity
  have hlam : 0 < lam := hcrit_pos.trans hwin.1
  have hq : 0 < -lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3 :=
    critClearance_quad_pos hlam hk2 hm0 hkPlus hwin.2
  have hM_pos : 0 < vivoAggMassEq k2 KM kPlus m0 lam := by
    rw [vivoAggMassEq_def]; exact div_pos (Real.sqrt_pos.mpr (mul_pos hKM hq)) hlam
  have hP_pos : 0 < vivoAggNumEq k2 KM kPlus m0 lam := by
    rw [vivoAggNumEq_def]; exact div_pos (mul_pos hlam hM_pos) (by positivity)
  have heq_pos : IsVivoMomentSol lam m0 0 k2 KM kPlus
      (fun _ ↦ vivoAggNumEq k2 KM kPlus m0 lam)
      (fun _ ↦ vivoAggMassEq k2 KM kPlus m0 lam) := by
    rw [isVivoMomentSol_const_iff]
    exact (vivoMoment_equilibria_iff hlam hKM hk2 hm0 hkPlus hM_pos.le).mpr
      (Or.inr ⟨hwin.2, rfl, rfl⟩)
  have hstab_untreated := vivoMoment_trivial_stability hlam hkPlus hk2.le hm0.le
  have hmu1_pos : 0 < critClearance k2 kPlus m0 - lam := hstab_untreated.2.2.mpr hwin.2
  have hstab_drug := vivoMoment_trivial_stability hlam hkPlus hkDrug.le hm0.le
  have hmu_drug_neg := hstab_drug.2.1.mpr hwin.1
  have honly_zero : ∀ P M : ℝ, 0 ≤ M →
      (IsVivoMomentSol lam m0 0 (deltaK * k2) KM kPlus (fun _ ↦ P) (fun _ ↦ M) ↔
        P = 0 ∧ M = 0) := by
    intro P M hM
    rw [isVivoMomentSol_const_iff, vivoMoment_equilibria_iff hlam hKM hkDrug hm0 hkPlus hM]
    constructor
    · rintro (h0 | ⟨hlt, _⟩)
      · exact h0
      · exact absurd hlt (not_lt.mpr hwin.1.le)
    · exact fun h0 ↦ Or.inl h0
  exact ⟨⟨hP_pos, hM_pos, heq_pos, hmu1_pos⟩, ⟨honly_zero, hmu_drug_neg⟩⟩

/-- Even when clearance remains below the inhibited critical threshold, kinetic inhibition by
`0 < deltaK < 1` strictly decreases the nontrivial equilibrium toxic aggregate mass. -/
theorem aducanumab_subcrit_reduction {k2 KM kPlus m0 deltaK lam : ℝ}
    (hk2 : 0 < k2) (hKM : 0 < KM) (hm0 : 0 < m0) (hkPlus : 0 ≤ kPlus)
    (hdelta0 : 0 < deltaK) (hdelta1 : deltaK < 1)
    (hlam0 : 0 < lam) (hlam_crit : lam < critClearance (deltaK * k2) kPlus m0) :
    vivoAggMassEq (deltaK * k2) KM kPlus m0 lam < vivoAggMassEq k2 KM kPlus m0 lam := by
  have hkDrug : 0 < deltaK * k2 := mul_pos hdelta0 hk2
  have hlt_k2 : deltaK * k2 < k2 := by nlinarith
  have hlam_crit2 : lam < critClearance k2 kPlus m0 :=
    hlam_crit.trans (critClearance_drug_lt hk2 hm0 hkPlus hdelta0.le hdelta1)
  exact vivoAggMassEq_strictMono_k2 hlam0 hKM hm0 hkPlus ⟨hkDrug, hlam_crit⟩ ⟨hk2, hlam_crit2⟩
    hlt_k2

/-- Combined kinetic inhibition and antibody-mediated clearance enhancement `lamDrug = L * Cp`:
if the effective clearance `lam + L * Cp` exceeds `critClearance (deltaK * k2)`, only the trivial
equilibrium `(0, 0)` persists and it is linearly stable; otherwise, if `0 < lam`, the steady-state
toxic mass is strictly reduced relative to the untreated state. -/
theorem aducanumab_enhanced_clearance_window {k2 KM kPlus m0 deltaK lam L Cp : ℝ}
    (hk2 : 0 < k2) (hKM : 0 < KM) (hm0 : 0 < m0) (hkPlus : 0 ≤ kPlus)
    (hdelta0 : 0 < deltaK) (hdelta1 : deltaK ≤ 1)
    (hlam0 : 0 ≤ lam) (hL : 0 < L) (hCp : 0 < Cp) :
    let lamDrug := L * Cp
    let mu1 := critClearance (deltaK * k2) kPlus m0 - (lam + lamDrug)
    let mu2 := (deltaK * k2) * m0 ^ 2 - (lam + lamDrug) -
      Real.sqrt ((deltaK * k2) * m0 ^ 3 * ((deltaK * k2) * m0 + 2 * kPlus))
    (critClearance (deltaK * k2) kPlus m0 < lam + lamDrug →
      (∀ P M : ℝ, 0 ≤ M →
        (IsVivoMomentSol (lam + lamDrug) m0 0 (deltaK * k2) KM kPlus
          (fun _ ↦ P) (fun _ ↦ M) ↔ P = 0 ∧ M = 0)) ∧
        mu1 < 0 ∧ mu2 < 0) ∧
    (0 < lam → lam + lamDrug < critClearance (deltaK * k2) kPlus m0 →
      vivoAggMassEq (deltaK * k2) KM kPlus m0 (lam + lamDrug) <
        vivoAggMassEq k2 KM kPlus m0 lam) := by
  intro lamDrug mu1 mu2
  have hkDrug : 0 < deltaK * k2 := mul_pos hdelta0 hk2
  have hlamDrug_pos : 0 < lamDrug := mul_pos hL hCp
  have hlamEff_pos : 0 < lam + lamDrug := by linarith
  refine ⟨fun hsuper ↦ ?_, fun hlam_pos hsub ↦ ?_⟩
  · have hstab := vivoMoment_trivial_stability hlamEff_pos hkPlus hkDrug.le hm0.le
    have hmu_neg := hstab.2.1.mpr hsuper
    refine ⟨fun P M hM ↦ ?_, hmu_neg⟩
    rw [isVivoMomentSol_const_iff, vivoMoment_equilibria_iff hlamEff_pos hKM hkDrug hm0 hkPlus hM]
    constructor
    · rintro (h0 | ⟨hlt, _⟩)
      · exact h0
      · exact absurd hlt (not_lt.mpr hsuper.le)
    · exact fun h0 ↦ Or.inl h0
  · have hlt_eff :
        vivoAggMassEq (deltaK * k2) KM kPlus m0 (lam + lamDrug) <
          vivoAggMassEq (deltaK * k2) KM kPlus m0 lam :=
      vivoAggMassEq_strictAnti_lam hkDrug hKM hm0 hkPlus
        ⟨hlam_pos, by linarith⟩ ⟨hlamEff_pos, hsub⟩ (by linarith)
    rcases eq_or_lt_of_le hdelta1 with rfl | hdelta_lt
    · simpa only [one_mul] using hlt_eff
    · have hlt_k2 := aducanumab_subcrit_reduction hk2 hKM hm0 hkPlus hdelta0 hdelta_lt
        hlam_pos (by linarith)
      exact hlt_eff.trans hlt_k2

end Papers.arxiv_2407_03905
