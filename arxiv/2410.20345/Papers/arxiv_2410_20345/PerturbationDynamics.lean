module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Sérgio
   Pequito, "Logarithmically Quantized Distributed Optimization over Dynamic Multi-Agent
   Networks", arXiv:2410.20345 (v1), https://arxiv.org/abs/2410.20345. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2410_20345.ProblemAndGraphs
public import Papers.arxiv_2410_20345.Quantization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Perturbation Dynamics, Linearized Matrix Decomposition, and Errata Counterexamples

Formalization of the continuous-time logarithmically quantized distributed gradient-tracking
dynamics (`\eqref{eq_xdot_g}`–`\eqref{eq_ydot_g}`), conserved gradient-tracking sum invariants
(`\eqref{eq_sumxdot}`), linearized matrix perturbation decomposition (`\eqref{eq_xydot1}`–
`\eqref{eq_M_g}`, repaired Lemma `\ref{lem_M}`), and compiling counterexamples for Errata 2, 3,
and 4 under standard Lean axioms. Common quadratic Lyapunov stability and switched convergence
proofs (repaired Theorem `\ref{thm_zeroeig}`) build on this module in
`Papers.«arxiv-2410.20345».LyapunovStability` and
`Papers.«arxiv-2410.20345».SwitchedConvergence`.

## Main declarations

- **Distributed gradient-tracking ODEs & conserved sum invariant**:
  `Papers.«arxiv-2410.20345».logQuantAgent`,
  `Papers.«arxiv-2410.20345».IsLogQuantDynamicsSolution`,
  `Papers.«arxiv-2410.20345».IsUnquantizedDynamicsSolution`,
  `Papers.«arxiv-2410.20345».sum_sub_gradVec_const_of_isLogQuantDynamicsSolution`,
  `Papers.«arxiv-2410.20345».sum_sub_gradVec_const_of_isUnquantizedDynamicsSolution`,
  `Papers.«arxiv-2410.20345».not_tendsto_consensus_of_sum_init_ne`,
  `Papers.«arxiv-2410.20345».not_tendsto_consensus_of_sum_init_ne_unquantized`.
- **Linearized block-matrix decomposition (repaired Lemma `\ref{lem_M}`)**:
  `Papers.«arxiv-2410.20345».quantRatioVec`,
  `Papers.«arxiv-2410.20345».laplacianKron`,
  `Papers.«arxiv-2410.20345».unperturbedMatrix`,
  `Papers.«arxiv-2410.20345».unperturbedQuantMatrix`,
  `Papers.«arxiv-2410.20345».perturbationMatrix`,
  `Papers.«arxiv-2410.20345».systemMatrix`,
  `Papers.«arxiv-2410.20345».systemMatrix_eq_add`,
  `Papers.«arxiv-2410.20345».unperturbedQuantMatrix_eq_mul_diag`,
  `Papers.«arxiv-2410.20345».diagonal_quantRatioVec_loewner`,
  `Papers.«arxiv-2410.20345».systemMatrix_mulVec_inl_ker`.
- **Erratum 2, 3, and 4 counterexamples**:
  `Papers.«arxiv-2410.20345».erratum_lemM_left_mul_ne`,
  `Papers.«arxiv-2410.20345».erratum_lemM_loewner_false`,
  `Papers.«arxiv-2410.20345».erratum_bin_equilibrium_counterexample`,
  `Papers.«arxiv-2410.20345».erratum_zero_y_init_counterexample`,
  `Papers.«arxiv-2410.20345».erratum_nonconvex_pos_eigenvalue_counterexample`,
  `Papers.«arxiv-2410.20345».erratum_euclidean_lyapunov_pos_quad_form`.

## Source correspondence

- Section III.A (`\label{sec_dyn_sol}`, `\eqref{eq_xdot_g}`–`\eqref{eq_ydot_g}`): `logQuantAgent`,
  `IsLogQuantDynamicsSolution`, `IsUnquantizedDynamicsSolution`.
- Section III.B (`\label{sec_dyn_conv}`, `\eqref{eq_sumxdot}`–`\eqref{eq_Mlmi}`,
  Lemma `\ref{lem_M}`): conserved sum invariants, initialization obstructions, linearized
  block-matrix factorization, and counterexamples to the un-repaired statements in Lemma
  `\ref{lem_M}` and Theorem `\ref{thm_zeroeig}`.

## Formalization notes

- **Erratum 2** (Section III.B, Lemma `\ref{lem_M}`, `\eqref{eq_Mg2}` and `\eqref{eq_Mlmi}`,
  `arXiv:2410.20345v1`): `M_q^0` factors by right multiplication `M^0 * diag(q_x, q_y)` rather
  than left multiplication `diag(q, q) * M^0` (`erratum_lemM_left_mul_ne`), and the asymmetric
  matrices `M^0` and `M_q^0` do not satisfy `(1 - ρ / 2) • M^0 ≤ M_q^0 ≤ (1 + ρ / 2) • M^0`
  in the Loewner order or as quadratic forms (`erratum_lemM_loewner_false`).
- **Erratum 3** (Section III.B, `\eqref{eq_sumxdot}` and Theorem `\ref{thm_zeroeig}`,
  `arXiv:2410.20345v1`): Initializing `y(0) = 0` without `∑ i, y 0 i = ∑ i, gradVec (f i) (x 0 i)`
  leaves a nonzero conserved sum `∑ i, (y t i - gradVec (f i) (x t i))` that prevents consensus
  convergence (`not_tendsto_consensus_of_sum_init_ne`, `erratum_zero_y_init_counterexample`).
  Moreover, when the consensus optimum `xBar*` is nonzero, distinct local states sharing a
  logarithmic quantization bin form spurious equilibria even when `y(0) = 0 = ∑ i, ∇f_i(x_i(0))`
  (`erratum_bin_equilibrium_counterexample`).
- **Erratum 4** (Section III.B, proof of Theorem `\ref{thm_zeroeig}`, Steps I–III,
  `\eqref{eq_dmalpha}`–`\eqref{eq_Re2}`, `arXiv:2410.20345v1`): Under Assumption 1 allowing locally
  non-convex costs with `∑ i, H_i ≻ 0`, large quantization levels `ρ` can weight negative local
  Hessians and push an eigenvalue of `M_q` into the open right-half plane for every small `α > 0`
  (`erratum_nonconvex_pos_eigenvalue_counterexample`); furthermore, even for unquantized strongly
  convex costs, the unweighted Euclidean quadratic form `(1 / 2) * δᵀ δ` can have strictly
  positive derivative (`erratum_euclidean_lyapunov_pos_quad_form`).
-/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace Kronecker MatrixOrder Topology

namespace Papers.arxiv_2410_20345

/-! ### Continuous-time distributed gradient-tracking dynamics -/

section Dynamics

/-- Componentwise logarithmic quantization of an agent state vector in `AgentVec m`. -/
noncomputable def logQuantAgent {m : ℕ} (ρ : ℝ) (z : AgentVec m) : AgentVec m :=
  WithLp.toLp 2 (fun k => logQuant ρ (z.ofLp k))

lemma logQuantAgent_def {m : ℕ} (ρ : ℝ) (z : AgentVec m) :
    logQuantAgent ρ z = WithLp.toLp 2 (fun k => logQuant ρ (z.ofLp k)) :=
  rfl

@[simp]
lemma logQuantAgent_apply {m : ℕ} (ρ : ℝ) (z : AgentVec m) (k : Fin m) :
    (logQuantAgent ρ z).ofLp k = logQuant ρ (z.ofLp k) :=
  rfl

@[simp]
lemma logQuantAgent_zero {m : ℕ} (ρ : ℝ) : logQuantAgent ρ (0 : AgentVec m) = 0 := by
  ext k
  simp

lemma logQuantAgent_neg {m : ℕ} (ρ : ℝ) (z : AgentVec m) :
    logQuantAgent ρ (-z) = -logQuantAgent ρ z := by
  ext k
  simp [logQuant_neg]

/-- Solution predicate for the continuous-time logarithmically quantized distributed
gradient-tracking ODEs under switching signal `θ`. -/
def IsLogQuantDynamicsSolution {n m M : ℕ} (G : Fin M → WeightedDigraph n) (θ : ℝ → Fin M)
    (f : Fin n → AgentVec m → ℝ) (α ρ : ℝ) (x y : ℝ → Fin n → AgentVec m) : Prop :=
  ∀ (t : ℝ) (i : Fin n),
    HasDerivAt (fun s => x s i)
      (-(∑ j : Fin n, (G (θ t)).weight i j •
          (logQuantAgent ρ (x t i) - logQuantAgent ρ (x t j))) - α • y t i) t ∧
    HasDerivAt (fun s => y s i)
      (-(∑ j : Fin n, (G (θ t)).weight i j •
          (logQuantAgent ρ (y t i) - logQuantAgent ρ (y t j))) +
        deriv (fun s => gradVec (f i) (x s i)) t) t

lemma isLogQuantDynamicsSolution_def {n m M : ℕ} (G : Fin M → WeightedDigraph n) (θ : ℝ → Fin M)
    (f : Fin n → AgentVec m → ℝ) (α ρ : ℝ) (x y : ℝ → Fin n → AgentVec m) :
    IsLogQuantDynamicsSolution G θ f α ρ x y ↔
      ∀ (t : ℝ) (i : Fin n),
        HasDerivAt (fun s => x s i)
          (-(∑ j : Fin n, (G (θ t)).weight i j •
              (logQuantAgent ρ (x t i) - logQuantAgent ρ (x t j))) - α • y t i) t ∧
        HasDerivAt (fun s => y s i)
          (-(∑ j : Fin n, (G (θ t)).weight i j •
              (logQuantAgent ρ (y t i) - logQuantAgent ρ (y t j))) +
            deriv (fun s => gradVec (f i) (x s i)) t) t :=
  Iff.rfl

@[simp, grind =]
lemma isLogQuantDynamicsSolution_iff {n m M : ℕ} (G : Fin M → WeightedDigraph n) (θ : ℝ → Fin M)
    (f : Fin n → AgentVec m → ℝ) (α ρ : ℝ) (x y : ℝ → Fin n → AgentVec m) :
    IsLogQuantDynamicsSolution G θ f α ρ x y ↔
      ∀ (t : ℝ) (i : Fin n),
        HasDerivAt (fun s => x s i)
          (-(∑ j : Fin n, (G (θ t)).weight i j •
              (logQuantAgent ρ (x t i) - logQuantAgent ρ (x t j))) - α • y t i) t ∧
        HasDerivAt (fun s => y s i)
          (-(∑ j : Fin n, (G (θ t)).weight i j •
              (logQuantAgent ρ (y t i) - logQuantAgent ρ (y t j))) +
            deriv (fun s => gradVec (f i) (x s i)) t) t :=
  Iff.rfl

/-- Solution predicate for the unquantized continuous-time distributed gradient-tracking
dynamics obtained by replacing `logQuantAgent ρ` with `id`. -/
def IsUnquantizedDynamicsSolution {n m M : ℕ} (G : Fin M → WeightedDigraph n) (θ : ℝ → Fin M)
    (f : Fin n → AgentVec m → ℝ) (α : ℝ) (x y : ℝ → Fin n → AgentVec m) : Prop :=
  ∀ (t : ℝ) (i : Fin n),
    HasDerivAt (fun s => x s i)
      (-(∑ j : Fin n, (G (θ t)).weight i j • (x t i - x t j)) - α • y t i) t ∧
    HasDerivAt (fun s => y s i)
      (-(∑ j : Fin n, (G (θ t)).weight i j • (y t i - y t j)) +
        deriv (fun s => gradVec (f i) (x s i)) t) t

lemma isUnquantizedDynamicsSolution_def {n m M : ℕ} (G : Fin M → WeightedDigraph n)
    (θ : ℝ → Fin M) (f : Fin n → AgentVec m → ℝ) (α : ℝ) (x y : ℝ → Fin n → AgentVec m) :
    IsUnquantizedDynamicsSolution G θ f α x y ↔
      ∀ (t : ℝ) (i : Fin n),
        HasDerivAt (fun s => x s i)
          (-(∑ j : Fin n, (G (θ t)).weight i j • (x t i - x t j)) - α • y t i) t ∧
        HasDerivAt (fun s => y s i)
          (-(∑ j : Fin n, (G (θ t)).weight i j • (y t i - y t j)) +
            deriv (fun s => gradVec (f i) (x s i)) t) t :=
  Iff.rfl

@[simp, grind =]
lemma isUnquantizedDynamicsSolution_iff {n m M : ℕ} (G : Fin M → WeightedDigraph n)
    (θ : ℝ → Fin M) (f : Fin n → AgentVec m → ℝ) (α : ℝ) (x y : ℝ → Fin n → AgentVec m) :
    IsUnquantizedDynamicsSolution G θ f α x y ↔
      ∀ (t : ℝ) (i : Fin n),
        HasDerivAt (fun s => x s i)
          (-(∑ j : Fin n, (G (θ t)).weight i j • (x t i - x t j)) - α • y t i) t ∧
        HasDerivAt (fun s => y s i)
          (-(∑ j : Fin n, (G (θ t)).weight i j • (y t i - y t j)) +
            deriv (fun s => gradVec (f i) (x s i)) t) t :=
  Iff.rfl

private lemma sum_weight_smul_sub_eq_zero {n m : ℕ} {G : WeightedDigraph n}
    (hbal : G.IsWeightBalanced) (z : Fin n → AgentVec m) :
    ∑ i : Fin n, ∑ j : Fin n, G.weight i j • (z i - z j) = 0 := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, G.weight i j • (z i - z j) =
      (∑ i : Fin n, ∑ j : Fin n, G.weight i j • z i) -
        (∑ i : Fin n, ∑ j : Fin n, G.weight i j • z j) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, G.weight i j • z j =
      ∑ i : Fin n, ∑ j : Fin n, G.weight i j • z i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, ← hbal j, Finset.sum_smul]
  rw [h1, h2, sub_self]

private lemma sum_sub_gradVec_const_of_protocol {n m M : ℕ} {G : Fin M → WeightedDigraph n}
    {θ : ℝ → Fin M} {f : Fin n → AgentVec m → ℝ} {x y : ℝ → Fin n → AgentVec m}
    (hf : IsSmoothCost f) (hbal : ∀ idx, (G idx).IsWeightBalanced)
    (φ : ℝ → AgentVec m → AgentVec m)
    (hx : ∀ (t : ℝ) (i : Fin n), DifferentiableAt ℝ (fun s => x s i) t)
    (hy : ∀ (t : ℝ) (i : Fin n),
      HasDerivAt (fun s => y s i)
        (-(∑ j : Fin n, (G (θ t)).weight i j • (φ t (y t i) - φ t (y t j))) +
          deriv (fun s => gradVec (f i) (x s i)) t) t) (t : ℝ) :
    ∑ i : Fin n, (y t i - gradVec (f i) (x t i)) =
      ∑ i : Fin n, (y 0 i - gradVec (f i) (x 0 i)) := by
  let S : ℝ → AgentVec m := fun s => ∑ i : Fin n, (y s i - gradVec (f i) (x s i))
  have hS : ∀ s : ℝ, HasDerivAt S 0 s := by
    intro s
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun r => y r i - gradVec (f i) (x r i))
          (-(∑ j : Fin n, (G (θ s)).weight i j • (φ s (y s i) - φ s (y s j)))) s := by
      intro i _
      have hgrad := hasDerivAt_gradient_comp (hf i) (hx s i).hasDerivAt
      have hgrad' : HasDerivAt (fun r => gradVec (f i) (x r i))
          (deriv (fun r => gradVec (f i) (x r i)) s) s := by
        simpa [gradVec_def, hgrad.deriv] using hgrad
      convert (hy s i).sub hgrad' using 1
      abel
    have hsum := HasDerivAt.sum (𝕜 := ℝ) (u := Finset.univ) hterm
    have hzero : ∑ i : Fin n,
        (-(∑ j : Fin n, (G (θ s)).weight i j • (φ s (y s i) - φ s (y s j)))) = 0 := by
      rw [Finset.sum_neg_distrib, sum_weight_smul_sub_eq_zero (hbal (θ s)), neg_zero]
    rw [hzero] at hsum
    convert hsum using 1
    ext r
    simp [S]
  have hdiff : Differentiable ℝ S := fun s => (hS s).differentiableAt
  exact is_const_of_fderiv_eq_zero hdiff (fun s => by
    ext v
    simp [(hS s).hasFDerivAt.fderiv]) t 0

/-- Conserved sum invariant along the logarithmically quantized dynamics: under smoothness and
weight balance, `∑ i, (y t i - gradVec (f i) (x t i))` is constant in `t`. -/
theorem sum_sub_gradVec_const_of_isLogQuantDynamicsSolution {n m M : ℕ}
    {G : Fin M → WeightedDigraph n} {θ : ℝ → Fin M} {f : Fin n → AgentVec m → ℝ}
    {α ρ : ℝ} {x y : ℝ → Fin n → AgentVec m}
    (hsol : IsLogQuantDynamicsSolution G θ f α ρ x y)
    (hf : IsSmoothCost f) (hbal : ∀ idx, (G idx).IsWeightBalanced) (t : ℝ) :
    ∑ i : Fin n, (y t i - gradVec (f i) (x t i)) =
      ∑ i : Fin n, (y 0 i - gradVec (f i) (x 0 i)) :=
  sum_sub_gradVec_const_of_protocol hf hbal (fun _ z => logQuantAgent ρ z)
    (fun s i => (hsol s i).1.differentiableAt) (fun s i => (hsol s i).2) t

/-- Conserved sum invariant along the unquantized gradient-tracking dynamics: under smoothness and
weight balance, `∑ i, (y t i - gradVec (f i) (x t i))` is constant in `t`. -/
theorem sum_sub_gradVec_const_of_isUnquantizedDynamicsSolution {n m M : ℕ}
    {G : Fin M → WeightedDigraph n} {θ : ℝ → Fin M} {f : Fin n → AgentVec m → ℝ}
    {α : ℝ} {x y : ℝ → Fin n → AgentVec m}
    (hsol : IsUnquantizedDynamicsSolution G θ f α x y)
    (hf : IsSmoothCost f) (hbal : ∀ idx, (G idx).IsWeightBalanced) (t : ℝ) :
    ∑ i : Fin n, (y t i - gradVec (f i) (x t i)) =
      ∑ i : Fin n, (y 0 i - gradVec (f i) (x 0 i)) :=
  sum_sub_gradVec_const_of_protocol hf hbal (fun _ z => z)
    (fun s i => (hsol s i).1.differentiableAt) (fun s i => (hsol s i).2) t

private lemma continuous_gradVec {m : ℕ} {g : AgentVec m → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (gradVec g) := by
  have hdiff : Continuous (fderiv ℝ g) := (hg.fderiv_right (m := 1) le_rfl).continuous
  let e : (AgentVec m →L[ℝ] ℝ) →L[ℝ] AgentVec m :=
    (InnerProductSpace.toDual ℝ (AgentVec m)).symm.toContinuousLinearMap
  exact e.continuous.comp hdiff

private lemma tendsto_sum_univ {α : Type*} {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {n : ℕ} (g : Fin n → α → E) (l : Filter α) (c : Fin n → E)
    (hg : ∀ i : Fin n, Filter.Tendsto (g i) l (nhds (c i))) :
    Filter.Tendsto (fun t => ∑ i : Fin n, g i t) l (nhds (∑ i : Fin n, c i)) := by
  have h : ∀ s : Finset (Fin n),
      Filter.Tendsto (fun t => ∑ i ∈ s, g i t) l (nhds (∑ i ∈ s, c i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a).add ih
  exact h Finset.univ

private lemma not_tendsto_consensus_of_sum_const {n m : ℕ}
    {f : Fin n → AgentVec m → ℝ} {x y : ℝ → Fin n → AgentVec m} {xBar : AgentVec m}
    (hf : IsSmoothCost f)
    (hconst_sum : ∀ t : ℝ, ∑ i : Fin n, (y t i - gradVec (f i) (x t i)) =
      ∑ i : Fin n, (y 0 i - gradVec (f i) (x 0 i)))
    (hne : ∑ i : Fin n, y 0 i ≠ ∑ i : Fin n, gradVec (f i) (x 0 i))
    (hopt : ∑ i : Fin n, gradVec (f i) xBar = 0) :
    ¬ Filter.Tendsto (fun t => (x t, y t)) Filter.atTop (nhds (consensusVec xBar, 0)) := by
  intro hlim
  have hx_lim : Filter.Tendsto x Filter.atTop (nhds (consensusVec xBar)) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hy_lim : Filter.Tendsto y Filter.atTop (nhds 0) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  have hsum_lim : Filter.Tendsto (fun t => ∑ i : Fin n, (y t i - gradVec (f i) (x t i)))
      Filter.atTop (nhds (∑ i : Fin n, ((0 : Fin n → AgentVec m) i -
        gradVec (f i) (consensusVec xBar i)))) := by
    refine tendsto_sum_univ _ _ _ fun i => ?_
    have hyi := (continuous_apply i).continuousAt.tendsto.comp hy_lim
    have hxi := (continuous_apply i).continuousAt.tendsto.comp hx_lim
    exact hyi.sub ((continuous_gradVec (hf i)).continuousAt.tendsto.comp hxi)
  have hlim_zero : ∑ i : Fin n, ((0 : Fin n → AgentVec m) i -
      gradVec (f i) (consensusVec xBar i)) = 0 := by
    simp [hopt]
  rw [hlim_zero] at hsum_lim
  have hconst : (fun t => ∑ i : Fin n, (y t i - gradVec (f i) (x t i))) =
      fun _ => ∑ i : Fin n, (y 0 i - gradVec (f i) (x 0 i)) :=
    funext hconst_sum
  rw [hconst] at hsum_lim
  have heq : ∑ i : Fin n, (y 0 i - gradVec (f i) (x 0 i)) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hsum_lim
  rw [Finset.sum_sub_distrib, sub_eq_zero] at heq
  exact hne heq

/-- Initialization obstruction for logarithmically quantized gradient tracking: if
`∑ i, y 0 i ≠ ∑ i, gradVec (f i) (x 0 i)`, then `(x t, y t)` cannot converge to
`(consensusVec xBar, 0)` for any stationary consensus point `xBar`. -/
theorem not_tendsto_consensus_of_sum_init_ne {n m M : ℕ}
    {G : Fin M → WeightedDigraph n} {θ : ℝ → Fin M} {f : Fin n → AgentVec m → ℝ}
    {α ρ : ℝ} {x y : ℝ → Fin n → AgentVec m} {xBar : AgentVec m}
    (hsol : IsLogQuantDynamicsSolution G θ f α ρ x y)
    (hf : IsSmoothCost f) (hbal : ∀ idx, (G idx).IsWeightBalanced)
    (hne : ∑ i : Fin n, y 0 i ≠ ∑ i : Fin n, gradVec (f i) (x 0 i))
    (hopt : ∑ i : Fin n, gradVec (f i) xBar = 0) :
    ¬ Filter.Tendsto (fun t => (x t, y t)) Filter.atTop (nhds (consensusVec xBar, 0)) :=
  not_tendsto_consensus_of_sum_const hf
    (sum_sub_gradVec_const_of_isLogQuantDynamicsSolution hsol hf hbal) hne hopt

/-- Initialization obstruction for unquantized gradient tracking. -/
theorem not_tendsto_consensus_of_sum_init_ne_unquantized {n m M : ℕ}
    {G : Fin M → WeightedDigraph n} {θ : ℝ → Fin M} {f : Fin n → AgentVec m → ℝ}
    {α : ℝ} {x y : ℝ → Fin n → AgentVec m} {xBar : AgentVec m}
    (hsol : IsUnquantizedDynamicsSolution G θ f α x y)
    (hf : IsSmoothCost f) (hbal : ∀ idx, (G idx).IsWeightBalanced)
    (hne : ∑ i : Fin n, y 0 i ≠ ∑ i : Fin n, gradVec (f i) (x 0 i))
    (hopt : ∑ i : Fin n, gradVec (f i) xBar = 0) :
    ¬ Filter.Tendsto (fun t => (x t, y t)) Filter.atTop (nhds (consensusVec xBar, 0)) :=
  not_tendsto_consensus_of_sum_const hf
    (sum_sub_gradVec_const_of_isUnquantizedDynamicsSolution hsol hf hbal) hne hopt

end Dynamics

/-! ### Linearized matrix form and right-multiplied diagonal factorization -/

section LinearizedMatrix

/-- Entrywise multiplicative sector gain vector `q_p = logQuantGain ρ (v_p)` on
`Fin n × Fin m → ℝ`. -/
noncomputable def quantRatioVec {n m : ℕ} (ρ : ℝ) (v : Fin n × Fin m → ℝ) :
    Fin n × Fin m → ℝ :=
  fun p => logQuantGain ρ (v p)

lemma quantRatioVec_def {n m : ℕ} (ρ : ℝ) (v : Fin n × Fin m → ℝ) :
    quantRatioVec ρ v = fun p => logQuantGain ρ (v p) :=
  rfl

@[simp]
lemma quantRatioVec_apply {n m : ℕ} (ρ : ℝ) (v : Fin n × Fin m → ℝ) (p : Fin n × Fin m) :
    quantRatioVec ρ v p = logQuantGain ρ (v p) :=
  rfl

lemma quantRatioVec_mul_self {n m : ℕ} (ρ : ℝ) (v : Fin n × Fin m → ℝ) (p : Fin n × Fin m) :
    quantRatioVec ρ v p * v p = logQuant ρ (v p) :=
  logQuantGain_mul_self ρ (v p)

lemma quantRatioVec_mem_Icc {n m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (v : Fin n × Fin m → ℝ)
    (p : Fin n × Fin m) :
    quantRatioVec ρ v p ∈ Set.Icc (Real.exp (-ρ / 2)) (Real.exp (ρ / 2)) :=
  logQuantGain_mem_Icc hρ (v p)

lemma quantRatioVec_pos {n m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (v : Fin n × Fin m → ℝ)
    (p : Fin n × Fin m) :
    0 < quantRatioVec ρ v p :=
  logQuantGain_pos hρ (v p)

/-- Kronecker-lifted graph Laplacian `L ⊗ₖ I_m` acting on stacked agent states in
`Fin n × Fin m → ℝ`. -/
def laplacianKron {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  L ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)

lemma laplacianKron_def {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    laplacianKron L = L ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) :=
  rfl

@[simp]
lemma laplacianKron_apply {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (k l : Fin m) :
    laplacianKron L (i, k) (j, l) = L i j * (1 : Matrix (Fin m) (Fin m) ℝ) k l :=
  rfl

lemma laplacianKron_mulVec_apply {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n × Fin m → ℝ) (i : Fin n) (k : Fin m) :
    (laplacianKron L *ᵥ v) (i, k) = (L *ᵥ fun j => v (j, k)) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  have hrest : ∑ l ∈ Finset.univ.erase k, laplacianKron L (i, k) (j, l) * v (j, l) = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
    simp [laplacianKron, hkl]
  rw [hrest, add_zero]
  simp [laplacianKron]

lemma laplacianKron_mulVec_const_agent {n m : ℕ} (G : WeightedDigraph n) (c : Fin m → ℝ) :
    laplacianKron G.laplacian *ᵥ (fun p : Fin n × Fin m => c p.2) = 0 := by
  ext ⟨i, k⟩
  rw [laplacianKron_mulVec_apply, Pi.zero_apply]
  have h1 : (fun j : Fin n => c k) = c k • (1 : Fin n → ℝ) := by ext j; simp
  rw [h1, Matrix.mulVec_smul, laplacian_mulVec_one, smul_zero, Pi.zero_apply]

lemma sum_laplacianKron_mulVec_eq_zero {n m : ℕ} {G : WeightedDigraph n}
    (hbal : G.IsWeightBalanced) (v : Fin n × Fin m → ℝ) (k : Fin m) :
    ∑ i : Fin n, (laplacianKron G.laplacian *ᵥ v) (i, k) = 0 := by
  simp_rw [laplacianKron_mulVec_apply]
  have hdot : ∑ i : Fin n, (G.laplacian *ᵥ fun j => v (j, k)) i =
      dotProduct (1 : Fin n → ℝ) (G.laplacian *ᵥ fun j => v (j, k)) := by
    simp [dotProduct]
  rw [hdot, Matrix.dotProduct_mulVec, one_vecMul_laplacian hbal, zero_dotProduct]

/-- Unperturbed block system matrix `M^0` in the linearized gradient-tracking decomposition. -/
def unperturbedMatrix {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ :=
  Matrix.fromBlocks (laplacianKron L) 0 (H * laplacianKron L) (laplacianKron L)

/-- Quantized unperturbed block matrix `M_q^0` with entrywise sector gains `qx, qy`. -/
def unperturbedQuantMatrix {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (qx qy : Fin n × Fin m → ℝ) :
    Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ :=
  Matrix.fromBlocks (laplacianKron L * Matrix.diagonal qx) 0
    (H * (laplacianKron L * Matrix.diagonal qx)) (laplacianKron L * Matrix.diagonal qy)

/-- Gradient-tracking perturbation matrix `M^1` multiplying the step size `α`. -/
def perturbationMatrix {n m : ℕ} (H : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ :=
  Matrix.fromBlocks 0 (-1) 0 (-H)

/-- Linearized system matrix `M_q(t, α, θ)` of the logarithmically quantized gradient-tracking
dynamics. -/
def systemMatrix {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (qx qy : Fin n × Fin m → ℝ) (α : ℝ) :
    Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ :=
  Matrix.fromBlocks (laplacianKron L * Matrix.diagonal qx) (-(α • 1))
    (H * (laplacianKron L * Matrix.diagonal qx))
    (laplacianKron L * Matrix.diagonal qy - α • H)

lemma systemMatrix_def {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (qx qy : Fin n × Fin m → ℝ) (α : ℝ) :
    systemMatrix L H qx qy α =
      Matrix.fromBlocks (laplacianKron L * Matrix.diagonal qx) (-(α • 1))
        (H * (laplacianKron L * Matrix.diagonal qx))
        (laplacianKron L * Matrix.diagonal qy - α • H) :=
  rfl

lemma systemMatrix_mulVec {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (qx qy : Fin n × Fin m → ℝ) (α : ℝ)
    (δx δy : Fin n × Fin m → ℝ) :
    systemMatrix L H qx qy α *ᵥ Sum.elim δx δy =
      Sum.elim
        ((laplacianKron L * Matrix.diagonal qx) *ᵥ δx - α • δy)
        ((H * (laplacianKron L * Matrix.diagonal qx)) *ᵥ δx +
          (laplacianKron L * Matrix.diagonal qy - α • H) *ᵥ δy) := by
  rw [systemMatrix, Matrix.fromBlocks_mulVec]
  ext (p | p)
  · simp [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_add_neg]
  · rfl

lemma systemMatrix_one_one_mulVec {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (α : ℝ)
    (δx δy : Fin n × Fin m → ℝ) :
    systemMatrix L H 1 1 α *ᵥ Sum.elim δx δy =
      Sum.elim
        (laplacianKron L *ᵥ δx - α • δy)
        (H *ᵥ (laplacianKron L *ᵥ δx) + laplacianKron L *ᵥ δy - α • (H *ᵥ δy)) := by
  have hdiag : Matrix.diagonal (1 : Fin n × Fin m → ℝ) = 1 := by
    ext p q; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [systemMatrix_mulVec, hdiag, Matrix.mul_one]
  ext (p | p)
  · rfl
  · simp only [Sum.elim_inr, Matrix.neg_mulVec, Matrix.smul_mulVec,
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec, sub_eq_add_neg, add_assoc]

/-- Perturbation splitting of the linearized system matrix: `M_q = M_q^0 + α • M^1`. -/
theorem systemMatrix_eq_add {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (qx qy : Fin n × Fin m → ℝ) (α : ℝ) :
    systemMatrix L H qx qy α = unperturbedQuantMatrix L H qx qy + α • perturbationMatrix H := by
  rw [systemMatrix, unperturbedQuantMatrix, perturbationMatrix, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_add]
  simp [sub_eq_add_neg]

/-- Right-multiplied factorization of `M_q^0`: `M_q^0` factors as `M^0 * diag(qx, qy)`. -/
theorem unperturbedQuantMatrix_eq_mul_diag {n m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (qx qy : Fin n × Fin m → ℝ) :
    unperturbedQuantMatrix L H qx qy =
      unperturbedMatrix L H * Matrix.fromBlocks (Matrix.diagonal qx) 0 0 (Matrix.diagonal qy) := by
  rw [unperturbedQuantMatrix, unperturbedMatrix, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- Exact Loewner sector bounds for the diagonal quantization gain matrix:
`exp (-ρ / 2) • 1 ≤ diag(quantRatioVec ρ v) ≤ exp (ρ / 2) • 1`. -/
theorem diagonal_quantRatioVec_loewner {n m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (v : Fin n × Fin m → ℝ) :
    Real.exp (-ρ / 2) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) ≤
      Matrix.diagonal (quantRatioVec ρ v) ∧
    Matrix.diagonal (quantRatioVec ρ v) ≤
      Real.exp (ρ / 2) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) := by
  have hdiag_psd : ∀ d : Fin n × Fin m → ℝ, (∀ p, 0 ≤ d p) →
      (Matrix.diagonal d).PosSemidef := by
    intro d hd
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.diagonal_transpose]
    · simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_nonneg fun p _ => by
        have hsq : 0 ≤ x p * x p := mul_self_nonneg (x p)
        nlinarith [hd p]
  have h1 : Matrix.diagonal (quantRatioVec ρ v) -
      Real.exp (-ρ / 2) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) =
      Matrix.diagonal (fun p => quantRatioVec ρ v p - Real.exp (-ρ / 2)) := by
    ext p q
    by_cases hpq : p = q <;> simp [Matrix.diagonal, hpq]
  have h2 : Real.exp (ρ / 2) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) -
      Matrix.diagonal (quantRatioVec ρ v) =
      Matrix.diagonal (fun p => Real.exp (ρ / 2) - quantRatioVec ρ v p) := by
    ext p q
    by_cases hpq : p = q <;> simp [Matrix.diagonal, hpq]
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, h1]
    exact hdiag_psd _ fun p => sub_nonneg.mpr (quantRatioVec_mem_Icc hρ v p).1
  · rw [Matrix.le_iff, h2]
    exact hdiag_psd _ fun p => sub_nonneg.mpr (quantRatioVec_mem_Icc hρ v p).2

/-- Right-kernel characterization for the first block of `systemMatrix`: for any `c : Fin m → ℝ`
and nonzero quantization ratios `qx`, `Sum.elim (fun p => (qx p)⁻¹ * c p.2) 0` lies in the kernel
of `systemMatrix G.laplacian H qx qy α`. -/
theorem systemMatrix_mulVec_inl_ker {n m : ℕ} (G : WeightedDigraph n)
    (H : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    {qx : Fin n × Fin m → ℝ} (hqx : ∀ p, qx p ≠ 0) (qy : Fin n × Fin m → ℝ)
    (α : ℝ) (c : Fin m → ℝ) :
    systemMatrix G.laplacian H qx qy α *ᵥ
      Sum.elim (fun p : Fin n × Fin m => (qx p)⁻¹ * c p.2) 0 = 0 := by
  have hdiag : (laplacianKron G.laplacian * Matrix.diagonal qx) *ᵥ
      (fun p : Fin n × Fin m => (qx p)⁻¹ * c p.2) = 0 := by
    rw [← Matrix.mulVec_mulVec]
    have hv : Matrix.diagonal qx *ᵥ (fun p : Fin n × Fin m => (qx p)⁻¹ * c p.2) =
        fun p : Fin n × Fin m => c p.2 := by
      ext p
      rw [Matrix.mulVec_diagonal, ← mul_assoc, mul_inv_cancel₀ (hqx p), one_mul]
    rw [hv, laplacianKron_mulVec_const_agent]
  have hzero : (fun _ : Fin n × Fin m => (0 : ℝ)) = 0 := rfl
  rw [systemMatrix, Matrix.fromBlocks_mulVec]
  ext q
  rcases q with p | p
  · simp [Function.comp_def, hdiag, hzero]
  · simp [Function.comp_def, ← Matrix.mulVec_mulVec, hdiag, hzero]

end LinearizedMatrix

/-! ### Errata 2, 3, and 4 counterexamples -/

section Errata

/-- Unit-weight complete graph $K_2$ on `2` vertices. -/
def completeGraph2 : WeightedDigraph 2 where
  weight i j := if i = j then 0 else 1
  weight_nonneg i j := by
    by_cases h : i = j <;> simp [h]
  diag_zero i := by simp

theorem completeGraph2_isWeightBalanced : completeGraph2.IsWeightBalanced := by
  intro i
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> simp [completeGraph2]

theorem completeGraph2_isStronglyConnected : completeGraph2.IsStronglyConnected := by
  have h01 : DirectedReach completeGraph2 0 1 :=
    .step (by simp [completeGraph2]) (.refl 1)
  have h10 : DirectedReach completeGraph2 1 0 :=
    .step (by simp [completeGraph2]) (.refl 0)
  intro i j
  fin_cases i <;> fin_cases j
  · exact .refl 0
  · exact h01
  · exact h10
  · exact .refl 1

private lemma logQuantGain_one_exp_of_abs_lt {c : ℝ} (hc : |c| < 1 / 2) :
    logQuantGain 1 (Real.exp c) = Real.exp (-c) := by
  have hpos : 0 < Real.exp c := Real.exp_pos _
  have hlog : Real.log |Real.exp c| / (1 : ℝ) = c := by
    rw [abs_of_pos hpos, Real.log_exp, div_one]
  have hn : nearestInt (Real.log |Real.exp c| / (1 : ℝ)) = 0 := by
    rw [hlog]
    exact nearestInt_eq_zero_of_abs_lt hc
  have hq : logQuant 1 (Real.exp c) = 1 := by
    rw [logQuant_def, logQuantWith_apply_of_ne_zero nearestInt 1 hpos.ne',
      Real.sign_of_pos hpos, one_mul, hn, Int.cast_zero, mul_zero, Real.exp_zero]
  rw [logQuantGain_def, logQuantGainWith_apply_of_ne_zero nearestInt 1 hpos.ne', ← logQuant_def,
    hq, one_div, ← Real.exp_neg]

private lemma logQuantGain_one_exp_neg_quarter :
    logQuantGain 1 (Real.exp (-1 / 4)) = Real.exp (1 / 4) := by
  rw [logQuantGain_one_exp_of_abs_lt (by norm_num)]
  norm_num

private lemma logQuantGain_one_exp_quarter :
    logQuantGain 1 (Real.exp (1 / 4)) = Real.exp (-1 / 4) := by
  rw [logQuantGain_one_exp_of_abs_lt (by norm_num)]
  norm_num

/-- **Erratum 2 (left vs. right diagonal factor in `M_q^0`)**: on `n = 2, m = 1`, `K_2`
with unit weight, `H = 1`, `ρ = 1`, and `x = (exp (-1 / 4), exp (1 / 4))`, left multiplication
`diag(q, q) * M^0` differs from `M_q^0 = M^0 * diag(q, q)`. -/
theorem erratum_lemM_left_mul_ne :
    let H : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
    let x : Fin 2 × Fin 1 → ℝ := fun p => if p.1 = 0 then Real.exp (-1 / 4) else Real.exp (1 / 4)
    let q : Fin 2 × Fin 1 → ℝ := quantRatioVec 1 x
    Matrix.fromBlocks (Matrix.diagonal q) 0 0 (Matrix.diagonal q) *
        unperturbedMatrix completeGraph2.laplacian H ≠
      unperturbedQuantMatrix completeGraph2.laplacian H q q := by
  dsimp only
  let H : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
  let x : Fin 2 × Fin 1 → ℝ := fun p => if p.1 = 0 then Real.exp (-1 / 4) else Real.exp (1 / 4)
  let q : Fin 2 × Fin 1 → ℝ := quantRatioVec 1 x
  let Dq : Matrix ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1))
      ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal q) 0 0 (Matrix.diagonal q)
  intro heq
  have hentry : (Dq * unperturbedMatrix completeGraph2.laplacian H)
      (Sum.inl (0, 0)) (Sum.inl (1, 0)) =
      unperturbedQuantMatrix completeGraph2.laplacian H q q
        (Sum.inl (0, 0)) (Sum.inl (1, 0)) :=
    congrFun (congrFun heq (Sum.inl (0, 0))) (Sum.inl (1, 0))
  have hq0 : q (0, 0) = Real.exp (1 / 4) := by
    simpa [q, x, quantRatioVec] using logQuantGain_one_exp_neg_quarter
  have hq1 : q (1, 0) = Real.exp (-1 / 4) := by
    simpa [q, x, quantRatioVec] using logQuantGain_one_exp_quarter
  have hlhs : (Dq * unperturbedMatrix completeGraph2.laplacian H)
      (Sum.inl (0, 0)) (Sum.inl (1, 0)) = Real.exp (1 / 4) := by
    rw [unperturbedMatrix, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, laplacianKron,
      completeGraph2, WeightedDigraph.laplacian_apply, hq0]
  have hrhs : unperturbedQuantMatrix completeGraph2.laplacian H q q
      (Sum.inl (0, 0)) (Sum.inl (1, 0)) = Real.exp (-1 / 4) := by
    rw [unperturbedQuantMatrix]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, laplacianKron,
      completeGraph2, WeightedDigraph.laplacian_apply, hq1]
  rw [hlhs, hrhs] at hentry
  linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 / 4 : ℝ) < 1 / 4)]

/-- **Erratum 2 (Loewner and quadratic-form failure for `M_q^0`)**: on `n = 2, m = 1`,
`K_2` with unit weight, `H = 1`, `ρ = 1`, and `x = (exp (-1 / 4), exp (1 / 4))`, neither
`(1 - 1 / 2) • M^0 ≤ M_q^0` nor `M_q^0 ≤ (1 + 1 / 2) • M^0` holds, and explicit test vectors
`v₁, v₂` violate both quadratic-form inequalities. -/
theorem erratum_lemM_loewner_false :
    let H : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
    let x : Fin 2 × Fin 1 → ℝ := fun p => if p.1 = 0 then Real.exp (-1 / 4) else Real.exp (1 / 4)
    let q : Fin 2 × Fin 1 → ℝ := quantRatioVec 1 x
    let M0 := unperturbedMatrix completeGraph2.laplacian H
    let Mq0 := unperturbedQuantMatrix completeGraph2.laplacian H q q
    ¬ ((1 - 1 / 2 : ℝ) • M0 ≤ Mq0) ∧
    ¬ (Mq0 ≤ (1 + 1 / 2 : ℝ) • M0) ∧
    ∃ v₁ v₂ : (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) → ℝ,
      dotProduct v₁ (Mq0 *ᵥ v₁) < dotProduct v₁ (((1 - 1 / 2 : ℝ) • M0) *ᵥ v₁) ∧
      dotProduct v₂ (((1 + 1 / 2 : ℝ) • M0) *ᵥ v₂) < dotProduct v₂ (Mq0 *ᵥ v₂) := by
  dsimp only
  let x : Fin 2 × Fin 1 → ℝ := fun p => if p.1 = 0 then Real.exp (-1 / 4) else Real.exp (1 / 4)
  let q : Fin 2 × Fin 1 → ℝ := quantRatioVec 1 x
  let M0 :=
    unperturbedMatrix completeGraph2.laplacian (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
  let Mq0 := unperturbedQuantMatrix completeGraph2.laplacian 1 q q
  have hq0 : q (0, 0) = Real.exp (1 / 4) := by
    simpa [q, x, quantRatioVec] using logQuantGain_one_exp_neg_quarter
  have hq1 : q (1, 0) = Real.exp (-1 / 4) := by
    simpa [q, x, quantRatioVec] using logQuantGain_one_exp_quarter
  let v₁ : (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) → ℝ :=
    Sum.elim (fun p => if p.1 = 0 then 1 else 0) 0
  let v₂ : (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) → ℝ :=
    Sum.elim (fun p => if p.1 = 0 then Real.exp (-1 / 4) else Real.exp (1 / 4)) 0
  have hv₁_mq : dotProduct v₁ (Mq0 *ᵥ v₁) = -Real.exp (1 / 4) := by
    simp [v₁, Mq0, unperturbedQuantMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, completeGraph2, WeightedDigraph.laplacian_apply, hq0]
  have hv₁_m0 : dotProduct v₁ (((1 - 1 / 2 : ℝ) • M0) *ᵥ v₁) = -1 / 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul]
    have hbase : dotProduct v₁ (M0 *ᵥ v₁) = -1 := by
      simp [v₁, M0, unperturbedMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, completeGraph2, WeightedDigraph.laplacian_apply]
    rw [hbase]
    norm_num
  have hv₁_lt : dotProduct v₁ (Mq0 *ᵥ v₁) < dotProduct v₁ (((1 - 1 / 2 : ℝ) • M0) *ᵥ v₁) := by
    rw [hv₁_mq, hv₁_m0]
    linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1 / 4)]
  have hv₂_mq : dotProduct v₂ (Mq0 *ᵥ v₂) = 0 := by
    simp [v₂, Mq0, unperturbedQuantMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, completeGraph2, WeightedDigraph.laplacian_apply, hq0, hq1]
    ring
  have hv₂_m0 : dotProduct v₂ (((1 + 1 / 2 : ℝ) • M0) *ᵥ v₂) =
      -(3 / 2 : ℝ) * (Real.exp (-1 / 4) - Real.exp (1 / 4)) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul]
    have hbase : dotProduct v₂ (M0 *ᵥ v₂) = -(Real.exp (-1 / 4) - Real.exp (1 / 4)) ^ 2 := by
      simp [v₂, M0, unperturbedMatrix, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, completeGraph2, WeightedDigraph.laplacian_apply]
      ring
    rw [hbase]
    simp only [smul_eq_mul]
    ring
  have hv₂_lt : dotProduct v₂ (((1 + 1 / 2 : ℝ) • M0) *ᵥ v₂) < dotProduct v₂ (Mq0 *ᵥ v₂) := by
    rw [hv₂_mq, hv₂_m0]
    have hsq : 0 < (Real.exp (-1 / 4) - Real.exp (1 / 4)) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by norm_num)).ne)
    linarith
  have hle_quad : ∀ {A B : Matrix ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1))
      ((Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1)) ℝ}
      (v : (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) → ℝ),
      A ≤ B → dotProduct v (A *ᵥ v) ≤ dotProduct v (B *ᵥ v) := by
    intro A B v hAB
    rw [Matrix.le_iff] at hAB
    have hnn := hAB.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
    exact hnn
  dsimp only [M0, Mq0, q, x] at hv₁_lt hv₂_lt
  refine ⟨fun h => ?_, fun h => ?_, v₁, v₂, hv₁_lt, hv₂_lt⟩
  · linarith [hle_quad v₁ h]
  · linarith [hle_quad v₂ h]

private lemma gradVec_sq_sub_oneDim (a : ℝ) (z : AgentVec 1) :
    gradVec (fun w : AgentVec 1 => (1 / 2 : ℝ) * (w.ofLp 0 - a) ^ 2) z =
      (z.ofLp 0 - a) • EuclideanSpace.single 0 (1 : ℝ) := by
  let e₀ : AgentVec 1 := EuclideanSpace.single 0 (1 : ℝ)
  have hcoord : ∀ w : AgentVec 1, w.ofLp 0 = ⟪e₀, w⟫_ℝ := by
    intro w; simp [e₀, EuclideanSpace.inner_single_left]
  have hf1 : HasFDerivAt (fun w : AgentVec 1 => ⟪e₀, w⟫_ℝ - a) (innerSL ℝ e₀) z :=
    (innerSL ℝ e₀).hasFDerivAt.sub_const a
  have hf2 : HasFDerivAt (fun w : AgentVec 1 => (⟪e₀, w⟫_ℝ - a) ^ 2)
      ((2 * (⟪e₀, z⟫_ℝ - a)) • innerSL ℝ e₀) z := by
    simpa using hf1.pow 2
  have hf3 : HasFDerivAt (fun w : AgentVec 1 => (1 / 2 : ℝ) * (⟪e₀, w⟫_ℝ - a) ^ 2)
      ((1 / 2 : ℝ) • ((2 * (⟪e₀, z⟫_ℝ - a)) • innerSL ℝ e₀)) z :=
    hf2.const_mul (1 / 2 : ℝ)
  have hfun : (fun w : AgentVec 1 => (1 / 2 : ℝ) * (⟪e₀, w⟫_ℝ - a) ^ 2) =
      (fun w : AgentVec 1 => (1 / 2 : ℝ) * (w.ofLp 0 - a) ^ 2) := by
    ext w; rw [hcoord w]
  rw [hfun] at hf3
  have hdual : (1 / 2 : ℝ) • ((2 * (⟪e₀, z⟫_ℝ - a)) • innerSL ℝ e₀) =
      InnerProductSpace.toDual ℝ (AgentVec 1) ((z.ofLp 0 - a) • e₀) := by
    ext w
    rw [hcoord z]
    simp only [smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, innerSL_apply_apply]
    ring
  rw [hdual] at hf3
  rw [gradVec_def]
  simpa using hf3.hasGradientAt.gradient

private lemma contDiff_sq_sub_oneDim (a : ℝ) :
    ContDiff ℝ 2 (fun w : AgentVec 1 => (1 / 2 : ℝ) * (w.ofLp 0 - a) ^ 2) := by
  let e₀ : AgentVec 1 := EuclideanSpace.single 0 (1 : ℝ)
  have hfun : (fun w : AgentVec 1 => (1 / 2 : ℝ) * (w.ofLp 0 - a) ^ 2) =
      (fun w : AgentVec 1 => (1 / 2 : ℝ) * (⟪e₀, w⟫_ℝ - a) ^ 2) := by
    ext w; simp [e₀, EuclideanSpace.inner_single_left]
  rw [hfun]
  exact contDiff_const.mul (((innerSL ℝ e₀).contDiff.sub contDiff_const).pow 2)

private lemma exp_five_eighths_lt : Real.exp (5 / 8 : ℝ) < 19 / 10 := by
  have hb := Real.exp_bound' (x := (5 / 8 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

private lemma twenty_one_tenths_lt_exp_seven_eighths : (21 / 10 : ℝ) < Real.exp (7 / 8 : ℝ) := by
  have hb := Real.sum_le_exp_of_nonneg (x := (7 / 8 : ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

/-- **Erratum 3 (quantization bin equilibrium trap for nonzero optimizer)**: on `n = 2, m = 1`,
`K_2` with unit weight, `f 0 z = (1 / 2) * (z.ofLp 0 - 19 / 10) ^ 2`,
`f 1 z = (1 / 2) * (z.ofLp 0 - 21 / 10) ^ 2`, `ρ = 1 / 4`, and any `α > 0`, the constant
trajectory `x t = (19 / 10, 21 / 10), y t = 0` is an exact solution of
`IsLogQuantDynamicsSolution` satisfying `y 0 = 0` and `∀ i, y 0 i = gradVec (f i) (x 0 i)`, yet
`∀ t, x t 0 ≠ xBar*`, where `xBar* = 2` is the unique consensus minimizer. -/
theorem erratum_bin_equilibrium_counterexample {α : ℝ} (hα : 0 < α) :
    let G : Fin 1 → WeightedDigraph 2 := fun _ => completeGraph2
    let θ : ℝ → Fin 1 := fun _ => 0
    let f : Fin 2 → AgentVec 1 → ℝ := fun i z =>
      if i = 0 then (1 / 2 : ℝ) * (z.ofLp 0 - 19 / 10) ^ 2
      else (1 / 2 : ℝ) * (z.ofLp 0 - 21 / 10) ^ 2
    let x : ℝ → Fin 2 → AgentVec 1 := fun _ i =>
      WithLp.toLp 2 (fun _ => if i = 0 then (19 / 10 : ℝ) else 21 / 10)
    let y : ℝ → Fin 2 → AgentVec 1 := fun _ _ => 0
    let xBarStar : AgentVec 1 := WithLp.toLp 2 (fun _ => (2 : ℝ))
    0 < α ∧
      IsLogQuantDynamicsSolution G θ f α (1 / 4) x y ∧
      y 0 = 0 ∧
      (∀ i : Fin 2, y 0 i = gradVec (f i) (x 0 i)) ∧
      (∀ z : AgentVec 1,
        globalObjective f (consensusVec xBarStar) ≤ globalObjective f (consensusVec z)) ∧
      (∀ t : ℝ, x t 0 ≠ xBarStar) := by
  dsimp only
  let G : Fin 1 → WeightedDigraph 2 := fun _ => completeGraph2
  let θ : ℝ → Fin 1 := fun _ => 0
  let f : Fin 2 → AgentVec 1 → ℝ := fun i z =>
    if i = 0 then (1 / 2 : ℝ) * (z.ofLp 0 - 19 / 10) ^ 2
    else (1 / 2 : ℝ) * (z.ofLp 0 - 21 / 10) ^ 2
  let x : ℝ → Fin 2 → AgentVec 1 := fun _ i =>
    WithLp.toLp 2 (fun _ => if i = 0 then (19 / 10 : ℝ) else 21 / 10)
  let y : ℝ → Fin 2 → AgentVec 1 := fun _ _ => 0
  let xBarStar : AgentVec 1 := WithLp.toLp 2 (fun _ => (2 : ℝ))
  have hlo : Real.exp (((3 : ℤ) - 1 / 2 : ℝ) * (1 / 4)) = Real.exp (5 / 8) := by congr 1; norm_num
  have hhi : Real.exp (((3 : ℤ) + 1 / 2 : ℝ) * (1 / 4)) = Real.exp (7 / 8) := by congr 1; norm_num
  have hq19 : logQuant (1 / 4) (19 / 10) = Real.exp ((3 : ℤ) * (1 / 4)) :=
    logQuant_eq_exp_of_mem_Ioo (k := 3) (by norm_num)
      (by rw [hlo]; exact exp_five_eighths_lt)
      (by rw [hhi]; linarith [twenty_one_tenths_lt_exp_seven_eighths])
  have hq21 : logQuant (1 / 4) (21 / 10) = Real.exp ((3 : ℤ) * (1 / 4)) :=
    logQuant_eq_exp_of_mem_Ioo (k := 3) (by norm_num)
      (by rw [hlo]; linarith [exp_five_eighths_lt])
      (by rw [hhi]; exact twenty_one_tenths_lt_exp_seven_eighths)
  have hq_agent : ∀ i : Fin 2, logQuantAgent (1 / 4) (x 0 i) =
      WithLp.toLp 2 (fun _ => Real.exp ((3 : ℤ) * (1 / 4))) := by
    intro i; ext k; fin_cases k; fin_cases i
    · simpa [x, logQuantAgent] using hq19
    · simpa [x, logQuantAgent] using hq21
  refine ⟨hα, fun t i => ?_, rfl, fun i => ?_, fun z => ?_, fun t h => ?_⟩
  · have hq_eq : ∀ j : Fin 2,
        logQuantAgent (1 / 4) (x t i) - logQuantAgent (1 / 4) (x t j) = 0 := by
      intro j
      change logQuantAgent (1 / 4) (x 0 i) - logQuantAgent (1 / 4) (x 0 j) = 0
      rw [hq_agent i, hq_agent j, sub_self]
    have hderiv0 : deriv (fun s : ℝ => gradVec (f i) (x s i)) t = 0 := by
      have hc : (fun s : ℝ => gradVec (f i) (x s i)) = fun _ => gradVec (f i) (x 0 i) := rfl
      rw [hc, deriv_const]
    refine ⟨?_, ?_⟩
    · have hrhs : -(∑ j : Fin 2, (G (θ t)).weight i j •
          (logQuantAgent (1 / 4) (x t i) - logQuantAgent (1 / 4) (x t j))) - α • y t i = 0 := by
        simp_rw [hq_eq]; simp [y]
      rw [hrhs]; exact hasDerivAt_const t (x 0 i)
    · have hrhs : -(∑ j : Fin 2, (G (θ t)).weight i j •
          (logQuantAgent (1 / 4) (y t i) - logQuantAgent (1 / 4) (y t j))) +
          deriv (fun s => gradVec (f i) (x s i)) t = 0 := by simp [y, hderiv0]
      rw [hrhs]; exact hasDerivAt_const t (0 : AgentVec 1)
  · rcases i with ⟨_ | _ | i, hi⟩
    · have hf0 : f 0 = fun w : AgentVec 1 => (1 / 2 : ℝ) * (w.ofLp 0 - 19 / 10) ^ 2 := rfl
      change y 0 0 = gradVec (f 0) (x 0 0)
      rw [hf0, gradVec_sq_sub_oneDim]; simp [x, y]
    · have hf1 : f 1 = fun w : AgentVec 1 => (1 / 2 : ℝ) * (w.ofLp 0 - 21 / 10) ^ 2 := rfl
      change y 0 1 = gradVec (f 1) (x 0 1)
      rw [hf1, gradVec_sq_sub_oneDim]; simp [x, y]
    · omega
  · rw [globalObjective_consensusVec, globalObjective_consensusVec,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [ite_true, h10, ite_false]
    nlinarith [sq_nonneg (z.ofLp 0 - 2)]
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp at h0; norm_num at h0

/-- **Erratum 3 (insufficiency of `y(0) = 0` without `∑ i, y_i(0) = ∑ i, ∇f_i(x_i(0))`)**: on
`n = 2, m = 1`, `K_2` with unit weight, and `f 0 z = f 1 z = (1 / 2) * (z.ofLp 0 - 1) ^ 2`,
the constant trajectory `x t = 0, y t = 0` satisfies `IsUnquantizedDynamicsSolution` with
`y 0 = 0`, yet `x t 0` never reaches the unique consensus minimizer `xBar* = 1`. -/
theorem erratum_zero_y_init_counterexample (α : ℝ) :
    let G : Fin 1 → WeightedDigraph 2 := fun _ => completeGraph2
    let θ : ℝ → Fin 1 := fun _ => 0
    let f : Fin 2 → AgentVec 1 → ℝ := fun _ z => (1 / 2 : ℝ) * (z.ofLp 0 - 1) ^ 2
    let x : ℝ → Fin 2 → AgentVec 1 := fun _ _ => 0
    let y : ℝ → Fin 2 → AgentVec 1 := fun _ _ => 0
    let xBarStar : AgentVec 1 := WithLp.toLp 2 (fun _ => (1 : ℝ))
    IsUnquantizedDynamicsSolution G θ f α x y ∧
      y 0 = 0 ∧
      (∀ z : AgentVec 1,
        globalObjective f (consensusVec xBarStar) ≤ globalObjective f (consensusVec z)) ∧
      (∀ t : ℝ, x t 0 ≠ xBarStar) := by
  dsimp only
  refine ⟨fun t i => ?_, rfl, fun z => ?_, fun t h => ?_⟩
  · have hderiv0 : deriv (fun _ : ℝ =>
        gradVec (fun z : AgentVec 1 => (1 / 2 : ℝ) * (z.ofLp 0 - 1) ^ 2) 0) t = 0 :=
      deriv_const t _
    refine ⟨?_, ?_⟩
    · simp only [sub_self, smul_zero, Finset.sum_const_zero, neg_zero]
      exact hasDerivAt_const t (0 : AgentVec 1)
    · simp only [sub_self, smul_zero, Finset.sum_const_zero, neg_zero, hderiv0, add_zero]
      exact hasDerivAt_const t (0 : AgentVec 1)
  · rw [globalObjective_consensusVec, globalObjective_consensusVec,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only
    nlinarith [sq_nonneg (z.ofLp 0 - 1)]
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp at h0

private def equivFin4Sum : Fin 4 ≃ (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) where
  toFun
    | 0 => Sum.inl (0, 0)
    | 1 => Sum.inl (1, 0)
    | 2 => Sum.inr (0, 0)
    | 3 => Sum.inr (1, 0)
  invFun
    | Sum.inl (0, 0) => 0
    | Sum.inl (1, 0) => 1
    | Sum.inr (0, 0) => 2
    | Sum.inr (1, 0) => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv q := by
    rcases q with ⟨i, k⟩ | ⟨i, k⟩ <;> fin_cases i <;> fin_cases k <;> rfl

private lemma logQuantGain_one_exp_nine_twentieths :
    logQuantGain 1 (Real.exp (9 / 20)) = Real.exp (-9 / 20) := by
  rw [logQuantGain_one_exp_of_abs_lt (by norm_num)]
  norm_num

private lemma logQuantGain_one_exp_neg_nine_twentieths :
    logQuantGain 1 (Real.exp (-9 / 20)) = Real.exp (9 / 20) := by
  rw [logQuantGain_one_exp_of_abs_lt (by norm_num)]
  norm_num

/-- **Erratum 4 (unstable positive eigenvalue under locally non-convex costs)**: on `n = 2, m = 1`,
`K_2` with unit weight, `ρ = 1`, `H = agentBlockDiag (-1, 6 / 5)` (whose aggregate Hessian
`1 / 5 > 0` is positive definite), and `x = (exp (9 / 20), exp (-9 / 20))`, for every
`0 < α < 1 / 10`, `M_q` admits a strictly positive real eigenvalue `λ > 0`. -/
theorem erratum_nonconvex_pos_eigenvalue_counterexample {α : ℝ} (hα : 0 < α ∧ α < 1 / 10) :
    let H_local : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i => if i = 0 then (-1 : Matrix (Fin 1) (Fin 1) ℝ) else (6 / 5 : Matrix (Fin 1) (Fin 1) ℝ)
    let H : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := agentBlockDiag H_local
    let x : Fin 2 × Fin 1 → ℝ :=
      fun p => if p.1 = 0 then Real.exp (9 / 20) else Real.exp (-9 / 20)
    let q : Fin 2 × Fin 1 → ℝ := quantRatioVec 1 x
    let M_q := systemMatrix completeGraph2.laplacian H q q α
    (∑ i : Fin 2, H_local i).PosDef ∧
      ∃ lam : ℝ, 0 < lam ∧ ∃ v : (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) → ℝ,
        v ≠ 0 ∧ M_q *ᵥ v = lam • v := by
  dsimp only
  let H_local : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun i => if i = 0 then (-1 : Matrix (Fin 1) (Fin 1) ℝ) else (6 / 5 : Matrix (Fin 1) (Fin 1) ℝ)
  let H : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := agentBlockDiag H_local
  let x : Fin 2 × Fin 1 → ℝ :=
    fun p => if p.1 = 0 then Real.exp (9 / 20) else Real.exp (-9 / 20)
  let q : Fin 2 × Fin 1 → ℝ := quantRatioVec 1 x
  let M_q := systemMatrix completeGraph2.laplacian H q q α
  have h5_eq : (5 : Matrix (Fin 1) (Fin 1) ℝ) = (5 : ℝ) • 1 := by
    have h15 : (5 : Matrix (Fin 1) (Fin 1) ℝ) = 1 + 1 + 1 + 1 + 1 := by norm_num
    rw [h15]; ext k l; fin_cases k; fin_cases l; simp; norm_num
  have h6_eq : (6 : Matrix (Fin 1) (Fin 1) ℝ) = (6 : ℝ) • 1 := by
    have h16 : (6 : Matrix (Fin 1) (Fin 1) ℝ) = 1 + 1 + 1 + 1 + 1 + 1 := by norm_num
    rw [h16]; ext k l; fin_cases k; fin_cases l; simp; norm_num
  have h5_inv : (5 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = (1 / 5 : ℝ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [h5_eq, smul_mul_smul_comm, mul_one]; norm_num
  have h65_eq : (6 / 5 : Matrix (Fin 1) (Fin 1) ℝ) = (6 / 5 : ℝ) • 1 := by
    rw [div_eq_mul_inv, h6_eq, h5_inv, smul_mul_smul_comm, mul_one]; norm_num
  have hsum_pd : (∑ i : Fin 2, H_local i).PosDef := by
    have heq : ∑ i : Fin 2, H_local i = (1 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext k l; fin_cases k; fin_cases l
      rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [H_local, h10, h65_eq]; norm_num
    rw [heq]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 5)
  have hq0 : q (0, 0) = Real.exp (-9 / 20) := by
    simpa [q, x, quantRatioVec] using logQuantGain_one_exp_nine_twentieths
  have hq1 : q (1, 0) = Real.exp (9 / 20) := by
    simpa [q, x, quantRatioVec] using logQuantGain_one_exp_neg_nine_twentieths
  let q₀ : ℝ := Real.exp (-9 / 20)
  let q₁ : ℝ := Real.exp (9 / 20)
  let S : ℝ := q₀ + q₁
  let P : ℝ → ℝ := fun lam =>
    (S + 2 * lam) * (S * lam + α * ((6 / 5 : ℝ) * q₀ - q₁)) +
      lam * (lam - α) * (lam + (6 / 5 : ℝ) * α)
  have hdet_eq : ∀ lam : ℝ, (M_q - lam • 1).det = lam * P lam := by
    intro lam
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![-q₀ - lam, q₁, -α, 0],
        ![q₀, -q₁ - lam, 0, -α],
        ![q₀, -q₁, -q₀ + α - lam, q₁],
        ![(6 / 5 : ℝ) * q₀, -(6 / 5 : ℝ) * q₁, q₀, -q₁ - (6 / 5 : ℝ) * α - lam]]
    have hmat : (M_q - lam • 1).submatrix equivFin4Sum equivFin4Sum = A := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, equivFin4Sum, M_q, systemMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, H, H_local, h65_eq, agentBlockDiag_apply, laplacianKron,
          completeGraph2, WeightedDigraph.laplacian_apply, hq0, hq1, q₀, q₁]
      ring
    rw [← Matrix.det_submatrix_equiv_self equivFin4Sum (M_q - lam • 1), hmat,
      Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [A, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succAbove, P, S]
    norm_num
    ring
  have hq₀_pos : 0 < q₀ := Real.exp_pos _
  have hq₁_pos : 0 < q₁ := Real.exp_pos _
  have hS_gt_two : 2 < S := by
    have h1 : 1 < q₁ := Real.one_lt_exp_iff.mpr (by norm_num)
    have h2 : q₀ * q₁ = 1 := by
      dsimp only [q₀, q₁]
      rw [← Real.exp_add]
      norm_num
    have hsq : 0 < (q₁ - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr h1)
    have hmul : q₁ * (q₀ + q₁ - 2) = (q₁ - 1) ^ 2 := by
      linear_combination h2
    have hpos : 0 < q₀ + q₁ - 2 := pos_of_mul_pos_right (hmul.symm ▸ hsq) hq₁_pos.le
    dsimp only [S]
    linarith
  have hq₀_lt_one : q₀ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hq₁_lt_two : q₁ < 2 := by
    have hb :=
      Real.exp_bound' (x := (9 / 20 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    dsimp only [q₁]
    linarith
  have hdiff_neg : (6 / 5 : ℝ) * q₀ - q₁ < 0 := by
    have hexp : (19 / 10 : ℝ) < Real.exp (9 / 10 : ℝ) := by
      linarith [Real.add_one_lt_exp (by norm_num : (9 / 10 : ℝ) ≠ 0)]
    have hprod : q₀ * Real.exp (9 / 10 : ℝ) = q₁ := by
      dsimp only [q₀, q₁]
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hP0 : P 0 < 0 := by
    simp only [P, mul_zero, add_zero, zero_mul, zero_add]
    have hS_pos : 0 < S := by linarith
    exact mul_neg_of_pos_of_neg hS_pos (mul_neg_of_pos_of_neg hα.1 hdiff_neg)
  have hP1 : 0 < P 1 := by
    dsimp only [P]
    have hlin : 0 < S * 1 + α * ((6 / 5 : ℝ) * q₀ - q₁) := by
      nlinarith [hα.1, hα.2]
    have hquad : 0 < 1 * (1 - α) * (1 + (6 / 5 : ℝ) * α) := by
      nlinarith [hα.1, hα.2]
    nlinarith
  have hcont : Continuous P := by
    dsimp only [P]
    fun_prop
  obtain ⟨lam, hlam_mem, hPlam⟩ :=
    intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn ⟨hP0.le, hP1.le⟩
  have hlam_pos : 0 < lam := by
    rcases eq_or_lt_of_le hlam_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hdet0 : (M_q - lam • 1).det = 0 := by
    rw [hdet_eq, hPlam, mul_zero]
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  refine ⟨hsum_pd, lam, hlam_pos, v, hv_ne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
  exact hv_eq

/-- **Erratum 4 (failure of unweighted Euclidean quadratic form)**: on
`n = 2, m = 1`, `K_2` with unit weight, `H = 10 • 1`, `α = 1 / 10`, and `δ = (-1, 1, 1, -1)`,
the Euclidean quadratic form
`dotProduct δ (systemMatrix completeGraph2.laplacian H 1 1 (1 / 10) *ᵥ δ)` equals `151 / 5 > 0`. -/
theorem erratum_euclidean_lyapunov_pos_quad_form :
    let H : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := (10 : ℝ) • 1
    let δ : (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) → ℝ :=
      Sum.elim (fun p => if p.1 = 0 then -1 else 1) (fun p => if p.1 = 0 then 1 else -1)
    dotProduct δ (systemMatrix completeGraph2.laplacian H 1 1 (1 / 10) *ᵥ δ) = 151 / 5 ∧
      0 < dotProduct δ (systemMatrix completeGraph2.laplacian H 1 1 (1 / 10) *ᵥ δ) := by
  dsimp only
  have hval : dotProduct
      (Sum.elim (fun p : Fin 2 × Fin 1 => if p.1 = 0 then (-1 : ℝ) else 1)
        (fun p : Fin 2 × Fin 1 => if p.1 = 0 then (1 : ℝ) else -1))
      (systemMatrix completeGraph2.laplacian ((10 : ℝ) • 1) 1 1 (1 / 10) *ᵥ
        Sum.elim (fun p : Fin 2 × Fin 1 => if p.1 = 0 then (-1 : ℝ) else 1)
          (fun p : Fin 2 × Fin 1 => if p.1 = 0 then (1 : ℝ) else -1)) = 151 / 5 := by
    simp [systemMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, completeGraph2, WeightedDigraph.laplacian_apply]
    norm_num
  exact ⟨hval, by linarith⟩

end Errata

end Papers.arxiv_2410_20345
