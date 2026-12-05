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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2410_20345.LyapunovStability
public import Papers.arxiv_2410_20345.PerturbationDynamics
public import Papers.arxiv_2410_20345.ProblemAndGraphs
public import Papers.arxiv_2410_20345.Quantization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Switched Trajectory Convergence and Non-Vacuous Multi-Agent Instantiation

Formalization of global exponential convergence of unquantized switched gradient tracking
(`unquantized_switched_exp_convergence`), practical exponential convergence and exact origin
convergence under logarithmic quantization (`logQuant_practical_and_origin_convergence`,
repaired Theorem `\ref{thm_zeroeig}`, Step III), and concrete non-vacuous instantiations on the
3-agent directed cycle `directedCycle3` with both locally non-convex heterogeneous quadratic costs
(`directedCycle3_heterogeneousQuadCost_origin_exp_convergence`) and strongly convex nonzero-optimum
weighted quadratic costs (`directedCycle3_weightedQuadCost_exp_convergence`) in Lean with standard
axioms.

## Main declarations

- **Quadratic local cost functions**:
  `Papers.«arxiv-2410.20345».quadCost`,
  `Papers.«arxiv-2410.20345».contDiff_quadCost`,
  `Papers.«arxiv-2410.20345».gradVec_quadCost`,
  `Papers.«arxiv-2410.20345».hessianMatrix_quadCost`,
  `Papers.«arxiv-2410.20345».weightedQuadCost`,
  `Papers.«arxiv-2410.20345».sum_hessianMatrix_weightedQuadCost_posDef`.
- **Switched convergence theorems (repaired Theorem `\ref{thm_zeroeig}`, Step III)**:
  `Papers.«arxiv-2410.20345».unquantized_switched_exp_convergence`,
  `Papers.«arxiv-2410.20345».logQuant_practical_and_origin_convergence`.
- **Non-vacuous intended-domain witnesses**:
  `Papers.«arxiv-2410.20345».directedCycle3_heterogeneousQuadCost_origin_exp_convergence`,
  `Papers.«arxiv-2410.20345».directedCycle3_weightedQuadCost_exp_convergence`,
  `Papers.«arxiv-2410.20345».directedCycle3_weightedQuadCost_unquantized_exp_convergence`.

## Source correspondence

- Section III.B (`\label{sec_dyn_conv}`, Theorem `\ref{thm_zeroeig}`, Step III,
  `\eqref{eq_ddelta}`–`\eqref{eq_Re2}`): switched trajectory convergence for quadratic objectives
  under arbitrary switching weight-balanced strongly connected digraphs, using `commonLyapunov`
  and accounting for the nonzero-optimum quantization bin obstruction (Erratum 3) and the
  non-Euclidean Lyapunov geometry (Erratum 4).

## Formalization notes

- **Quadratic local-objective scope restriction**: Trajectory-level switched convergence in this
  module (`unquantized_switched_exp_convergence` and `logQuant_practical_and_origin_convergence`)
  is proved for **quadratic** local objectives `quadCost (H i) (q i) (r_const i)` (where local
  Hessians `H i` are state-independent, including locally non-convex indefinite `H i` with
  `(∑ i, H i).PosDef`), rather than general non-quadratic $C^2$ objectives satisfying Assumption 1
  (such as the smooth hinge-loss SVM in `DistributedSVM`). For general $C^2$ objectives,
  `LyapunovStability` establishes the linearized `commonLyapunov` decay bound and left-half-plane
  spectral stability.
- **Errata 3–4** (Section III.B, `\eqref{eq_sumxdot}`, Theorem `\ref{thm_zeroeig}`, Step III,
  `arXiv:2410.20345v1`): requires the invariant-manifold initialization
  $\sum_{i=1}^n (y_i(0) - \nabla f_i(x_i(0))) = 0$, establishes practical convergence into an
  $O(((\exp(\rho/2) - 1)/\alpha)^2 \|\overline{x}^*\|_2^2)$ neighborhood for nonzero consensus
  optima $\overline{x}^* \neq 0$ (and exact origin convergence when $\overline{x}^* = 0$), and
  requires $\rho$ sufficiently small relative to $\alpha$ when local Hessians are non-convex
  (see `erratum_zero_y_init_counterexample`, `erratum_bin_equilibrium_counterexample`, and
  `erratum_nonconvex_pos_eigenvalue_counterexample` in `PerturbationDynamics`).
-/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace Kronecker MatrixOrder Topology

namespace Papers.arxiv_2410_20345

/-! ### Quadratic Cost Functions and Exact Derivatives -/

section QuadraticCosts

/-- Quadratic local objective $f_i(z) = \frac{1}{2} z^\top P z + q^\top z + r$ on `AgentVec m`. -/
noncomputable def quadCost {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ) (r : ℝ)
    (z : AgentVec m) : ℝ :=
  (1 / 2 : ℝ) * dotProduct z.ofLp (P *ᵥ z.ofLp) + dotProduct q z.ofLp + r

lemma quadCost_def {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ) (r : ℝ)
    (z : AgentVec m) :
    quadCost P q r z = (1 / 2 : ℝ) * dotProduct z.ofLp (P *ᵥ z.ofLp) + dotProduct q z.ofLp + r :=
  rfl

@[simp, grind =]
lemma quadCost_apply {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ) (r : ℝ)
    (z : AgentVec m) :
    quadCost P q r z = (1 / 2 : ℝ) * dotProduct z.ofLp (P *ᵥ z.ofLp) + dotProduct q z.ofLp + r :=
  rfl

private noncomputable def agentCoordCLM {m : ℕ} (k : Fin m) : AgentVec m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin m) (φ := fun _ => ℝ) k).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toContinuousLinearMap

private lemma agentCoordCLM_apply {m : ℕ} (k : Fin m) (z : AgentVec m) :
    agentCoordCLM k z = z.ofLp k :=
  rfl

/-- Every quadratic objective `quadCost P q r` is $C^2$-smooth on `AgentVec m`. -/
theorem contDiff_quadCost {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ) (r : ℝ) :
    ContDiff ℝ 2 (quadCost P q r) := by
  have hcoord : ∀ k : Fin m, ContDiff ℝ 2 (fun z : AgentVec m => z.ofLp k) := fun k =>
    (agentCoordCLM k).contDiff
  have hhalf : ContDiff ℝ 2 (fun _ : AgentVec m => (1 / 2 : ℝ)) := contDiff_const
  have hconst_r : ContDiff ℝ 2 (fun _ : AgentVec m => r) := contDiff_const
  have hquad : ContDiff ℝ 2 (fun z : AgentVec m => dotProduct z.ofLp (P *ᵥ z.ofLp)) := by
    simp_rw [dotProduct, Matrix.mulVec, dotProduct]
    refine ContDiff.sum fun k _ => (hcoord k).mul ?_
    exact ContDiff.sum fun l _ => (contDiff_const (c := P k l)).mul (hcoord l)
  have hlin : ContDiff ℝ 2 (fun z : AgentVec m => dotProduct q z.ofLp) := by
    simp_rw [dotProduct]
    exact ContDiff.sum fun k _ => (contDiff_const (c := q k)).mul (hcoord k)
  exact ((hhalf.mul hquad).add hlin).add hconst_r

private lemma hasFDerivAt_quadCost {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.IsSymm)
    (q : Fin m → ℝ) (r : ℝ) (z : AgentVec m) :
    HasFDerivAt (quadCost P q r)
      (∑ k : Fin m, ((P *ᵥ z.ofLp + q) k) • agentCoordCLM k) z := by
  have hc : ∀ k : Fin m, HasFDerivAt (fun w : AgentVec m => w.ofLp k) (agentCoordCLM k) z :=
    fun k => (agentCoordCLM k).hasFDerivAt
  have hquad : HasFDerivAt (fun w : AgentVec m => dotProduct w.ofLp (P *ᵥ w.ofLp))
      (∑ k : Fin m, ∑ l : Fin m,
        ((P k l * z.ofLp l) • agentCoordCLM k + (P k l * z.ofLp k) • agentCoordCLM l)) z := by
    simp_rw [dotProduct, Matrix.mulVec, dotProduct]
    refine HasFDerivAt.fun_sum fun k _ => ?_
    have hinner : HasFDerivAt (fun w : AgentVec m => ∑ l : Fin m, P k l * w.ofLp l)
        (∑ l : Fin m, P k l • agentCoordCLM l) z :=
      HasFDerivAt.fun_sum fun l _ => (hc l).const_mul (P k l)
    refine ((hc k).fun_mul hinner).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have hadd_apply : ∀ (f g : AgentVec m →L[ℝ] ℝ), (f + g) v = f v + g v := fun _ _ => rfl
    have hsmul_apply : ∀ (a : ℝ) (f : AgentVec m →L[ℝ] ℝ), (a • f) v = a * f v := fun _ _ => rfl
    simp only [hadd_apply, hsmul_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, agentCoordCLM_apply, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hlin : HasFDerivAt (fun w : AgentVec m => dotProduct q w.ofLp)
      (∑ k : Fin m, q k • agentCoordCLM k) z := by
    simp_rw [dotProduct]
    exact HasFDerivAt.fun_sum fun k _ => (hc k).const_mul (q k)
  have htot : HasFDerivAt (quadCost P q r)
      ((1 / 2 : ℝ) • (∑ k : Fin m, ∑ l : Fin m,
        ((P k l * z.ofLp l) • agentCoordCLM k + (P k l * z.ofLp k) • agentCoordCLM l)) +
        (∑ k : Fin m, q k • agentCoordCLM k) + 0) z :=
    ((hquad.const_mul (1 / 2 : ℝ)).fun_add hlin).fun_add (hasFDerivAt_const r z)
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hadd_apply : ∀ (f g : AgentVec m →L[ℝ] ℝ), (f + g) v = f v + g v := fun _ _ => rfl
  have hsmul_apply : ∀ (a : ℝ) (f : AgentVec m →L[ℝ] ℝ), (a • f) v = a * f v := fun _ _ => rfl
  simp only [hadd_apply, hsmul_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero, agentCoordCLM_apply]
  have hsym : ∀ k l : Fin m, P l k = P k l := fun k l => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hP k) l
  have hswap : (∑ k : Fin m, ∑ l : Fin m, P k l * z.ofLp k * v.ofLp l) =
      ∑ k : Fin m, ∑ l : Fin m, P k l * z.ofLp l * v.ofLp k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hsym k l]
  have hsplit : (∑ k : Fin m, ∑ l : Fin m,
      (P k l * z.ofLp l * v.ofLp k + P k l * z.ofLp k * v.ofLp l)) =
      2 * ∑ k : Fin m, ∑ l : Fin m, P k l * z.ofLp l * v.ofLp k := by
    simp_rw [Finset.sum_add_distrib]
    rw [hswap]
    ring
  rw [hsplit]
  have hrhs : ∑ k : Fin m, ((P *ᵥ z.ofLp + q) k * v.ofLp k) =
      (∑ k : Fin m, ∑ l : Fin m, P k l * z.ofLp l * v.ofLp k) + ∑ k : Fin m, q k * v.ofLp k := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
  rw [hrhs]
  ring

/-- Exact gradient of `quadCost P q r` for symmetric `P`: `∇(quadCost P q r)(z) = P z + q`. -/
theorem gradVec_quadCost {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.IsSymm)
    (q : Fin m → ℝ) (r : ℝ) (z : AgentVec m) :
    (gradVec (quadCost P q r) z).ofLp = P *ᵥ z.ofLp + q := by
  ext k
  have hk : (gradVec (quadCost P q r) z).ofLp k =
      ⟪EuclideanSpace.single k (1 : ℝ), gradVec (quadCost P q r) z⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [hk, real_inner_comm, gradVec_def, gradient, InnerProductSpace.toDual_symm_apply,
    (hasFDerivAt_quadCost P hP q r z).fderiv]
  simp [agentCoordCLM_apply, PiLp.single_apply]

/-- Exact Hessian of `quadCost P q r` for symmetric `P`: `∇²(quadCost P q r)(z) = P`. -/
theorem hessianMatrix_quadCost {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.IsSymm)
    (q : Fin m → ℝ) (r : ℝ) (z : AgentVec m) :
    hessianMatrix (quadCost P q r) z = P := by
  ext k l
  rw [hessianMatrix_apply]
  have hfun : (fun y : AgentVec m => fderiv ℝ (quadCost P q r) y (EuclideanSpace.single l 1)) =
      fun y : AgentVec m => (∑ j : Fin m, P l j * agentCoordCLM j y) + q l := by
    ext y
    rw [(hasFDerivAt_quadCost P hP q r y).fderiv]
    simp [agentCoordCLM_apply, PiLp.single_apply, Matrix.mulVec, dotProduct]
  have hdf1 : HasFDerivAt (fun y : AgentVec m => ∑ j : Fin m, P l j * agentCoordCLM j y)
      (∑ j : Fin m, P l j • agentCoordCLM j) z :=
    HasFDerivAt.fun_sum fun j _ => (agentCoordCLM j).hasFDerivAt.const_mul (P l j)
  have hdf : HasFDerivAt
      (fun y : AgentVec m => fderiv ℝ (quadCost P q r) y (EuclideanSpace.single l 1))
      (∑ j : Fin m, P l j • agentCoordCLM j) z := by
    rw [hfun]
    exact hdf1.add_const (q l)
  rw [hdf.fderiv]
  have hsym : P l k = P k l := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hP k) l
  simp [agentCoordCLM_apply, PiLp.single_apply, hsym]

/-- Heterogeneous family of strongly convex quadratic agent objectives on `AgentVec m`:
$f_i(z) = \frac{1}{2} w_i \|z - c_i\|_2^2 = \frac{1}{2} z^\top (w_i I_m) z - (w_i c_i)^\top z +
\frac{1}{2} w_i \|c_i\|_2^2$, with positive curvatures $w_i > 0$ and local centers $c_i$. -/
noncomputable def weightedQuadCost {n m : ℕ} (w : Fin n → ℝ) (c : Fin n → Fin m → ℝ)
    (i : Fin n) (z : AgentVec m) : ℝ :=
  quadCost (w i • (1 : Matrix (Fin m) (Fin m) ℝ)) (-(w i • c i))
    ((1 / 2 : ℝ) * w i * dotProduct (c i) (c i)) z

lemma weightedQuadCost_def {n m : ℕ} (w : Fin n → ℝ) (c : Fin n → Fin m → ℝ)
    (i : Fin n) (z : AgentVec m) :
    weightedQuadCost w c i z =
      quadCost (w i • (1 : Matrix (Fin m) (Fin m) ℝ)) (-(w i • c i))
        ((1 / 2 : ℝ) * w i * dotProduct (c i) (c i)) z :=
  rfl

@[simp, grind =]
lemma weightedQuadCost_apply {n m : ℕ} (w : Fin n → ℝ) (c : Fin n → Fin m → ℝ)
    (i : Fin n) (z : AgentVec m) :
    weightedQuadCost w c i z =
      quadCost (w i • (1 : Matrix (Fin m) (Fin m) ℝ)) (-(w i • c i))
        ((1 / 2 : ℝ) * w i * dotProduct (c i) (c i)) z :=
  rfl

theorem contDiff_weightedQuadCost {n m : ℕ} (w : Fin n → ℝ) (c : Fin n → Fin m → ℝ) :
    IsSmoothCost (weightedQuadCost w c) :=
  fun _ => contDiff_quadCost _ _ _

theorem gradVec_weightedQuadCost {n m : ℕ} (w : Fin n → ℝ) (c : Fin n → Fin m → ℝ)
    (i : Fin n) (z : AgentVec m) :
    (gradVec (weightedQuadCost w c i) z).ofLp = w i • (z.ofLp - c i) := by
  have hsym : (w i • (1 : Matrix (Fin m) (Fin m) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hfn : weightedQuadCost w c i =
      quadCost (w i • (1 : Matrix (Fin m) (Fin m) ℝ)) (-(w i • c i))
        ((1 / 2 : ℝ) * w i * dotProduct (c i) (c i)) := rfl
  rw [hfn, gradVec_quadCost _ hsym]
  ext k
  simp [Matrix.smul_mulVec, Matrix.one_mulVec]
  ring

theorem hessianMatrix_weightedQuadCost {n m : ℕ} (w : Fin n → ℝ) (c : Fin n → Fin m → ℝ)
    (i : Fin n) (z : AgentVec m) :
    hessianMatrix (weightedQuadCost w c i) z = w i • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hsym : (w i • (1 : Matrix (Fin m) (Fin m) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  exact hessianMatrix_quadCost _ hsym _ _ z

theorem sum_hessianMatrix_weightedQuadCost_posDef {n m : ℕ} (w : Fin n → ℝ)
    (c : Fin n → Fin m → ℝ) (hw : 0 < ∑ i : Fin n, w i)
    (x : Fin n → AgentVec m) :
    (∑ i : Fin n, hessianMatrix (weightedQuadCost w c i) (x i)).PosDef := by
  have hsum : (∑ i : Fin n, hessianMatrix (weightedQuadCost w c i) (x i)) =
      (∑ i : Fin n, w i) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    simp_rw [hessianMatrix_weightedQuadCost, ← Finset.sum_smul]
  rw [hsum]
  exact Matrix.PosDef.one.smul hw

end QuadraticCosts

/-! ### Switched Exponential and Practical Convergence -/

section SwitchedConvergence

private lemma neg_sum_weight_mul_sub_eq_laplacianKron {n m : ℕ} (G : WeightedDigraph n)
    (u : Fin n × Fin m → ℝ) (i : Fin n) (k : Fin m) :
    -(∑ j : Fin n, G.weight i j * (u (i, k) - u (j, k))) =
      (laplacianKron G.laplacian *ᵥ u) (i, k) := by
  rw [laplacianKron_mulVec_apply, G.laplacian_mulVec_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma gronwall_exp_bound {V V' : ℝ → ℝ} {κ B : ℝ}
    (hV : ∀ t : ℝ, HasDerivAt V (V' t) t)
    (hle : ∀ t : ℝ, 0 ≤ t → V' t ≤ -κ * V t + κ * B) :
    ∀ t : ℝ, 0 ≤ t → V t ≤ Real.exp (-κ * t) * (V 0 - B) + B := by
  let g : ℝ → ℝ := fun s => Real.exp (κ * s) * (V s - B)
  let g' : ℝ → ℝ := fun s => Real.exp (κ * s) * (κ * (V s - B) + V' s)
  have hg : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hexp : HasDerivAt (fun u => Real.exp (κ * u)) (Real.exp (κ * s) * κ) s :=
      ((Real.hasDerivAt_exp (κ * s)).comp s ((hasDerivAt_id s).const_mul κ)).congr_deriv
        (by ring)
    have hsub : HasDerivAt (fun u => V u - B) (V' s) s := (hV s).sub_const B
    exact (hexp.mul hsub).congr_deriv (by dsimp only [g']; ring)
  have hant : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s hs => (hg s).hasDerivWithinAt) (fun s hs => ?_)
    have hs_nonneg : 0 ≤ s := (interior_Ici (a := (0 : ℝ)) ▸ hs).le
    dsimp only [g']
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle s hs_nonneg])
  intro t ht
  have hle_t : g t ≤ g 0 := hant (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  dsimp only [g] at hle_t
  simp only [mul_zero, Real.exp_zero, one_mul] at hle_t
  have hmul := mul_le_mul_of_nonneg_left hle_t (Real.exp_pos (-κ * t)).le
  rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul,
    ← neg_mul] at hmul
  linarith

private lemma gronwall_lyapunov_sandwich {V V' normSq : ℝ → ℝ} {c_lo c_hi κ B : ℝ}
    (hclo_pos : 0 < c_lo) (hB_nn : 0 ≤ B)
    (hnorm : ∀ s : ℝ, c_lo * normSq s ≤ V s ∧ V s ≤ c_hi * normSq s)
    (hV : ∀ s : ℝ, HasDerivAt V (V' s) s)
    (hle : ∀ s : ℝ, 0 ≤ s → V' s ≤ -κ * V s + κ * B) :
    ∀ t : ℝ, 0 ≤ t →
      normSq t ≤ (c_hi / c_lo) * Real.exp (-κ * t) * normSq 0 + B / c_lo := by
  intro t ht
  have hgron := gronwall_exp_bound hV hle t ht
  have hexp_nn : 0 ≤ Real.exp (-κ * t) := (Real.exp_pos _).le
  have hV_bound : V t ≤ Real.exp (-κ * t) * V 0 + B := by
    have hsub : Real.exp (-κ * t) * (V 0 - B) ≤ Real.exp (-κ * t) * V 0 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hB_nn) hexp_nn
    linarith
  have hlo := (hnorm t).1
  have hhi := (hnorm 0).2
  have htot : c_lo * normSq t ≤ c_hi * Real.exp (-κ * t) * normSq 0 + B := by
    calc
      c_lo * normSq t ≤ V t := hlo
      _ ≤ Real.exp (-κ * t) * V 0 + B := hV_bound
      _ ≤ Real.exp (-κ * t) * (c_hi * normSq 0) + B :=
          add_le_add_left (mul_le_mul_of_nonneg_left hhi hexp_nn) B
      _ = c_hi * Real.exp (-κ * t) * normSq 0 + B := by ring
  have htot' : normSq t * c_lo ≤ c_hi * Real.exp (-κ * t) * normSq 0 + B := by linarith [htot]
  have hdiv : normSq t ≤ (c_hi * Real.exp (-κ * t) * normSq 0 + B) / c_lo :=
    (le_div_iff₀ hclo_pos).mpr htot'
  have hdiv_eq : (c_hi * Real.exp (-κ * t) * normSq 0 + B) / c_lo =
      (c_hi / c_lo) * Real.exp (-κ * t) * normSq 0 + B / c_lo := by ring
  linarith

private lemma invariantSubspace_of_sum_sub_gradVec_zero {n m : ℕ}
    (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (hH_symm : ∀ i : Fin n, (H i).IsSymm)
    (q : Fin n → Fin m → ℝ) (r_const : Fin n → ℝ)
    (xStar : AgentVec m)
    (hopt : ∑ i : Fin n, gradVec (quadCost (H i) (q i) (r_const i)) xStar = 0)
    (x y : Fin n → AgentVec m)
    (hsum : ∀ k : Fin m, ∑ i : Fin n, ((y i).ofLp k -
      (gradVec (quadCost (H i) (q i) (r_const i)) (x i)).ofLp k) = 0) :
    InvariantSubspace H (fun p => stackAgents x p - stackAgents (consensusVec xStar) p)
      (stackAgents y) := by
  intro k
  have hopt_k : ∑ i : Fin n, (H i *ᵥ xStar.ofLp + q i) k = 0 := by
    have hk := congrArg (fun v : AgentVec m => v.ofLp k) hopt
    have hsum_ofLp : ∀ s : Finset (Fin n),
        (∑ i ∈ s, gradVec (quadCost (H i) (q i) (r_const i)) xStar).ofLp k =
          ∑ i ∈ s, (gradVec (quadCost (H i) (q i) (r_const i)) xStar).ofLp k := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hzero_ofLp : (0 : AgentVec m).ofLp k = 0 := rfl
    rw [hsum_ofLp, hzero_ofLp] at hk
    simpa only [gradVec_quadCost _ (hH_symm _)] using hk
  have hk_sum := hsum k
  have hterm : ∀ i : Fin n,
      (stackAgents y (i, k) -
          (H i *ᵥ fun l => stackAgents x (i, l) - stackAgents (consensusVec xStar) (i, l)) k) =
        ((y i).ofLp k - (gradVec (quadCost (H i) (q i) (r_const i)) (x i)).ofLp k) +
          (H i *ᵥ xStar.ofLp + q i) k := by
    intro i
    rw [gradVec_quadCost _ (hH_symm i)]
    have hvec : (fun l => stackAgents x (i, l) - stackAgents (consensusVec xStar) (i, l)) =
        (x i).ofLp - xStar.ofLp := rfl
    rw [hvec, Matrix.mulVec_sub]
    simp only [stackAgents_apply, Pi.sub_apply, Pi.add_apply]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, hk_sum, hopt_k, add_zero]

private lemma hasDerivAt_commonLyapunov_along_map {n m M : ℕ}
    {G : Fin M → WeightedDigraph n} {θ : ℝ → Fin M}
    (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (hH_symm : ∀ i : Fin n, (H i).IsSymm)
    (q : Fin n → Fin m → ℝ) (r_const : Fin n → ℝ)
    (xStar : AgentVec m)
    {α : ℝ} (ε : ℝ) (Φ ψ : AgentVec m → AgentVec m)
    {x y : ℝ → Fin n → AgentVec m}
    (hsol : ∀ (t : ℝ) (i : Fin n),
      HasDerivAt (fun s => x s i)
        (-(∑ j : Fin n, (G (θ t)).weight i j • (Φ (x t i) - Φ (x t j))) - α • ψ (y t i)) t ∧
      HasDerivAt (fun s => y s i)
        (-(∑ j : Fin n, (G (θ t)).weight i j • (Φ (y t i) - Φ (y t j))) +
          deriv (fun s => gradVec (quadCost (H i) (q i) (r_const i)) (x s i)) t) t)
    (s : ℝ) :
    let δx : ℝ → Fin n × Fin m → ℝ :=
      fun u => stackAgents (x u) - stackAgents (consensusVec xStar)
    let δy : ℝ → Fin n × Fin m → ℝ := fun u => stackAgents (y u)
    let dx : Fin n × Fin m → ℝ := fun p =>
      (laplacianKron (G (θ s)).laplacian *ᵥ fun r => (Φ (x s r.1)).ofLp r.2) p -
        α * (ψ (y s p.1)).ofLp p.2
    let dy : Fin n × Fin m → ℝ := fun p =>
      (laplacianKron (G (θ s)).laplacian *ᵥ fun r => (Φ (y s r.1)).ofLp r.2) p +
        (H p.1 *ᵥ fun l => dx (p.1, l)) p.2
    HasDerivAt (fun u => commonLyapunov H ε (δx u) (δy u))
      (2 * commonLyapunovBilin H ε (δx s) (δy s) dx dy) s := by
  dsimp only
  let f : Fin n → AgentVec m → ℝ := fun i => quadCost (H i) (q i) (r_const i)
  let dx : Fin n × Fin m → ℝ := fun p =>
    (laplacianKron (G (θ s)).laplacian *ᵥ fun r => (Φ (x s r.1)).ofLp r.2) p -
      α * (ψ (y s p.1)).ofLp p.2
  let dy : Fin n × Fin m → ℝ := fun p =>
    (laplacianKron (G (θ s)).laplacian *ᵥ fun r => (Φ (y s r.1)).ofLp r.2) p +
      (H p.1 *ᵥ fun l => dx (p.1, l)) p.2
  have hx_deriv : ∀ p : Fin n × Fin m,
      HasDerivAt (fun u => stackAgents (x u) p - stackAgents (consensusVec xStar) p)
        (dx p) s := by
    rintro ⟨i, k⟩
    have hxi := (hsol s i).1
    have hcoord := (agentCoordCLM k).hasFDerivAt.comp_hasDerivAt s hxi
    have hsub := hcoord.sub_const (xStar.ofLp k)
    refine hsub.congr_deriv ?_
    dsimp only [dx]
    rw [← neg_sum_weight_mul_sub_eq_laplacianKron (G (θ s))
      (fun r => (Φ (x s r.1)).ofLp r.2) i k]
    simp [agentCoordCLM_apply]
  have hy_deriv : ∀ p : Fin n × Fin m,
      HasDerivAt (fun u => stackAgents (y u) p) (dy p) s := by
    rintro ⟨i, k⟩
    have hxi := (hsol s i).1
    have hyi := (hsol s i).2
    have hcoord := (agentCoordCLM k).hasFDerivAt.comp_hasDerivAt s hyi
    have hgrad_comp := hasDerivAt_gradient_comp (contDiff_quadCost (H i) (q i) (r_const i)) hxi
    have hgrad_deriv : deriv (fun u => gradVec (f i) (x u i)) s =
        WithLp.toLp 2 (hessianMatrix (f i) (x s i) *ᵥ
          (-(∑ j : Fin n, (G (θ s)).weight i j • (Φ (x s i) - Φ (x s j))) -
            α • ψ (y s i)).ofLp) := by
      simpa only [gradVec_def] using hgrad_comp.deriv
    have hhess : hessianMatrix (f i) (x s i) = H i :=
      hessianMatrix_quadCost (H i) (hH_symm i) (q i) (r_const i) (x s i)
    have hv_eq : (-(∑ j : Fin n, (G (θ s)).weight i j • (Φ (x s i) - Φ (x s j))) -
        α • ψ (y s i)).ofLp = fun l => dx (i, l) := by
      ext l
      dsimp only [dx]
      rw [← neg_sum_weight_mul_sub_eq_laplacianKron (G (θ s))
        (fun r => (Φ (x s r.1)).ofLp r.2) i l]
      simp
    refine hcoord.congr_deriv ?_
    dsimp only [dy]
    rw [← neg_sum_weight_mul_sub_eq_laplacianKron (G (θ s))
      (fun r => (Φ (y s r.1)).ofLp r.2) i k]
    have h1 : (agentCoordCLM k)
        (-(∑ j : Fin n, (G (θ s)).weight i j • (Φ (y s i) - Φ (y s j))) +
          deriv (fun u => gradVec (f i) (x u i)) s) =
        -(∑ j : Fin n, (G (θ s)).weight i j * ((Φ (y s i)).ofLp k - (Φ (y s j)).ofLp k)) +
          (deriv (fun u => gradVec (f i) (x u i)) s).ofLp k := by
      rw [agentCoordCLM_apply]
      change -(∑ j : Fin n, (G (θ s)).weight i j • (Φ (y s i) - Φ (y s j))).ofLp k +
          (deriv (fun u => gradVec (f i) (x u i)) s).ofLp k = _
      congr 2
      have hsum_ofLp : ∀ (S : Finset (Fin n)) (g : Fin n → AgentVec m),
          (∑ j ∈ S, g j).ofLp k = ∑ j ∈ S, (g j).ofLp k := by
        intro S g
        induction S using Finset.induction_on with
        | empty => rfl
        | @insert a S ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congrArg₂ (· + ·) rfl ih
      rw [hsum_ofLp]
      refine Finset.sum_congr rfl fun j _ => rfl
    rw [h1, hgrad_deriv, hhess, hv_eq]
  exact hasDerivAt_commonLyapunov H ε hx_deriv hy_deriv

/-- **Global exponential convergence of unquantized switched gradient tracking (quadratic costs)**:
restricted to **quadratic** local objectives `quadCost (H i) (q i) (r_const i)` (so that local
Hessians `H i` are state-independent; general non-quadratic $C^2$ costs satisfying Assumption 1 are
not covered at the trajectory level here). For `2 ≤ n`, strongly connected weight-balanced
topologies `G : Fin M → WeightedDigraph n`, symmetric `H i` with `(∑ i, H i).PosDef`, there exist
`α₀ > 0`, `C₀ > 0`, `c₀ > 0` such that for every `0 < α ≤ α₀`, every switching signal
`θ : ℝ → Fin M`, and every solution `(x, y)` initialized on the invariant manifold
`∑ i, (y 0 i - ∇f_i(x 0 i)) = 0`, the stacked perturbation from `(consensusVec xStar, 0)` decays
exponentially at rate `c₀ * α`. -/
theorem unquantized_switched_exp_convergence {n m M : ℕ} (hn : 2 ≤ n) (hM : 0 < M)
    {G : Fin M → WeightedDigraph n}
    (hconn : ∀ idx : Fin M, (G idx).IsStronglyConnected)
    (hbal : ∀ idx : Fin M, (G idx).IsWeightBalanced)
    (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (hH_symm : ∀ i : Fin n, (H i).IsSymm)
    (hH_pd : (∑ i : Fin n, H i).PosDef)
    (q : Fin n → Fin m → ℝ) (r_const : Fin n → ℝ)
    (xStar : AgentVec m)
    (hopt : ∑ i : Fin n, gradVec (quadCost (H i) (q i) (r_const i)) xStar = 0) :
    ∃ α₀ > 0, ∃ C₀ > 0, ∃ c₀ > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α₀ →
        ∀ {θ : ℝ → Fin M} {x y : ℝ → Fin n → AgentVec m},
          IsUnquantizedDynamicsSolution G θ
            (fun i => quadCost (H i) (q i) (r_const i)) α x y →
          (∀ k : Fin m, ∑ i : Fin n, ((y 0 i).ofLp k -
              (gradVec (quadCost (H i) (q i) (r_const i)) (x 0 i)).ofLp k) = 0) →
          ∀ t : ℝ, 0 ≤ t →
            dotProduct (stackAgents (x t) - stackAgents (consensusVec xStar))
                (stackAgents (x t) - stackAgents (consensusVec xStar)) +
              dotProduct (stackAgents (y t)) (stackAgents (y t)) ≤
              C₀ * Real.exp (-(c₀ * α) * t) *
                (dotProduct (stackAgents (x 0) - stackAgents (consensusVec xStar))
                    (stackAgents (x 0) - stackAgents (consensusVec xStar)) +
                  dotProduct (stackAgents (y 0)) (stackAgents (y 0))) := by
  obtain ⟨α₀, hα₀_pos, ε, hε_pos, c, hc_pos, c_lo, hclo_pos, c_hi, hchi_pos, hnorm_eq, hdecay⟩ :=
    exists_common_lyapunov_decay_bound hn hM G hconn hbal H hH_pd
  refine ⟨α₀, hα₀_pos, c_hi / c_lo, div_pos hchi_pos hclo_pos, c, hc_pos, ?_⟩
  intro α hα_pos hα_le θ x y hsol hinit t ht
  let f : Fin n → AgentVec m → ℝ := fun i => quadCost (H i) (q i) (r_const i)
  let δx : ℝ → Fin n × Fin m → ℝ :=
    fun s => stackAgents (x s) - stackAgents (consensusVec xStar)
  let δy : ℝ → Fin n × Fin m → ℝ := fun s => stackAgents (y s)
  let V : ℝ → ℝ := fun s => commonLyapunov H ε (δx s) (δy s)
  have hf_smooth : IsSmoothCost f := fun i => contDiff_quadCost _ _ _
  have hsum_const := sum_sub_gradVec_const_of_isUnquantizedDynamicsSolution hsol hf_smooth hbal
  have hinv : ∀ s : ℝ, InvariantSubspace H (δx s) (δy s) := by
    intro s
    have h0 := invariantSubspace_of_sum_sub_gradVec_zero H hH_symm q r_const xStar hopt (x s) (y s)
      fun k => ?_
    · exact h0
    · have hs := congrArg (fun v : AgentVec m => v.ofLp k) (hsum_const s)
      have hadd_ofLp : ∀ u v : AgentVec m, (u + v).ofLp k = u.ofLp k + v.ofLp k :=
        fun _ _ => rfl
      have hgen : ∀ (u : Fin n → AgentVec m) (S : Finset (Fin n)),
          (∑ i ∈ S, (u i - gradVec (f i) (x s i))).ofLp k =
            ∑ i ∈ S, ((u i).ofLp k - (gradVec (f i) (x s i)).ofLp k) := by
        intro u S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
            rw [Finset.sum_insert ha, hadd_ofLp, ih, Finset.sum_insert ha]
            rfl
      have hgen0 : ∀ S : Finset (Fin n),
          (∑ i ∈ S, (y 0 i - gradVec (f i) (x 0 i))).ofLp k =
            ∑ i ∈ S, ((y 0 i).ofLp k - (gradVec (f i) (x 0 i)).ofLp k) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
            rw [Finset.sum_insert ha, hadd_ofLp, ih, Finset.sum_insert ha]
            rfl
      rw [hgen (y s) Finset.univ, hgen0 Finset.univ] at hs
      exact hs.trans (hinit k)
  let V' : ℝ → ℝ := fun s =>
    2 * commonLyapunovBilin H ε (δx s) (δy s)
      ((systemMatrix (G (θ s)).laplacian (agentBlockDiag H) 1 1 α *ᵥ
        Sum.elim (δx s) (δy s)) ∘ Sum.inl)
      ((systemMatrix (G (θ s)).laplacian (agentBlockDiag H) 1 1 α *ᵥ
        Sum.elim (δx s) (δy s)) ∘ Sum.inr)
  have hV_deriv : ∀ s : ℝ, HasDerivAt V (V' s) s := by
    intro s
    have hsol_id : ∀ (u : ℝ) (i : Fin n),
        HasDerivAt (fun r => x r i)
          (-(∑ j : Fin n, (G (θ u)).weight i j • (id (x u i) - id (x u j))) - α • id (y u i)) u ∧
        HasDerivAt (fun r => y r i)
          (-(∑ j : Fin n, (G (θ u)).weight i j • (id (y u i) - id (y u j))) +
            deriv (fun r => gradVec (f i) (x r i)) u) u := hsol
    have hd := hasDerivAt_commonLyapunov_along_map H hH_symm q r_const xStar ε id id hsol_id s
    dsimp only at hd
    have hdx_match : (fun p : Fin n × Fin m =>
        (laplacianKron (G (θ s)).laplacian *ᵥ fun r => (x s r.1).ofLp r.2) p -
          α * (y s p.1).ofLp p.2) =
        ((systemMatrix (G (θ s)).laplacian (agentBlockDiag H) 1 1 α *ᵥ
          Sum.elim (δx s) (δy s)) ∘ Sum.inl) := by
      rw [systemMatrix_one_one_mulVec]
      ext p
      simp only [Function.comp_apply, Sum.elim_inl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hL : (laplacianKron (G (θ s)).laplacian *ᵥ fun r => (x s r.1).ofLp r.2) p =
          (laplacianKron (G (θ s)).laplacian *ᵥ δx s) p := by
        have hsplit : (fun r : Fin n × Fin m => (x s r.1).ofLp r.2) =
            δx s + fun r : Fin n × Fin m => xStar.ofLp r.2 := by
          ext r; simp [δx, stackAgents_apply, consensusVec_apply]
        rw [hsplit, Matrix.mulVec_add, laplacianKron_mulVec_const_agent, add_zero]
      rw [hL]
      rfl
    have hdy_match : (fun p : Fin n × Fin m =>
        (laplacianKron (G (θ s)).laplacian *ᵥ fun r => (y s r.1).ofLp r.2) p +
          (H p.1 *ᵥ fun l =>
            (laplacianKron (G (θ s)).laplacian *ᵥ fun r => (x s r.1).ofLp r.2) (p.1, l) -
              α * (y s p.1).ofLp l) p.2) =
        ((systemMatrix (G (θ s)).laplacian (agentBlockDiag H) 1 1 α *ᵥ
          Sum.elim (δx s) (δy s)) ∘ Sum.inr) := by
      rw [systemMatrix_one_one_mulVec]
      ext ⟨i, k⟩
      have hrow_dx : (fun l =>
          (laplacianKron (G (θ s)).laplacian *ᵥ fun r => (x s r.1).ofLp r.2) (i, l) -
            α * (y s i).ofLp l) =
          (fun l => (laplacianKron (G (θ s)).laplacian *ᵥ δx s) (i, l)) -
            α • (fun l => δy s (i, l)) := by
        ext l
        have := congrFun hdx_match (i, l)
        rw [systemMatrix_one_one_mulVec] at this
        exact this
      rw [hrow_dx, Matrix.mulVec_sub, Matrix.mulVec_smul]
      simp only [Function.comp_apply, Sum.elim_inr, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, agentBlockDiag_mulVec]
      have hy_eq : (fun r : Fin n × Fin m => (y s r.1).ofLp r.2) = δy s := rfl
      rw [hy_eq]
      ring
    simpa only [V, V', hdx_match, hdy_match, id_eq] using hd
  have hV_le : ∀ s : ℝ, 0 ≤ s → V' s ≤ -(c * α) * V s + (c * α) * 0 := by
    intro s _
    have hdec := hdecay hα_pos hα_le (θ s) (δx s) (δy s) (hinv s)
    dsimp only at hdec
    simpa only [V', V, mul_zero, add_zero, neg_mul] using hdec
  have hsand := gronwall_lyapunov_sandwich (V := V) (V' := V')
    (normSq := fun s => dotProduct (δx s) (δx s) + dotProduct (δy s) (δy s))
    hclo_pos le_rfl (fun s => hnorm_eq (δx s) (δy s)) hV_deriv hV_le t ht
  simpa only [zero_div, add_zero] using hsand

private lemma logQuant_error_norm_sq_le {n m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x y : Fin n × Fin m → ℝ) (xStar : Fin m → ℝ) :
    let δx : Fin n × Fin m → ℝ := fun p => x p - xStar p.2
    let qx : Fin n × Fin m → ℝ := fun p => logQuant ρ (x p) - x p
    let qy : Fin n × Fin m → ℝ := fun p => logQuant ρ (y p) - y p
    dotProduct qx qx + dotProduct qy qy ≤
      2 * (Real.exp (ρ / 2) - 1) ^ 2 * (dotProduct δx δx + dotProduct y y) +
        2 * (Real.exp (ρ / 2) - 1) ^ 2 * (n : ℝ) * dotProduct xStar xStar := by
  dsimp only
  let γ : ℝ := Real.exp (ρ / 2) - 1
  have hγ_nn : 0 ≤ γ := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hqx_p : ∀ p : Fin n × Fin m,
      (logQuant ρ (x p) - x p) * (logQuant ρ (x p) - x p) ≤
        2 * γ ^ 2 * ((x p - xStar p.2) * (x p - xStar p.2)) +
          2 * γ ^ 2 * (xStar p.2 * xStar p.2) := by
    intro p
    have habs : |logQuant ρ (x p) - x p| ≤ γ * |x p| := abs_logQuant_sub_le hρ (x p)
    have hsq1 : (logQuant ρ (x p) - x p) ^ 2 ≤ (γ * |x p|) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq2 : (x p) ^ 2 ≤ 2 * (x p - xStar p.2) ^ 2 + 2 * (xStar p.2) ^ 2 := by
      nlinarith [sq_nonneg (x p - 2 * xStar p.2)]
    have hγ_sq : 0 ≤ γ ^ 2 := sq_nonneg γ
    calc
      (logQuant ρ (x p) - x p) * (logQuant ρ (x p) - x p)
          = (logQuant ρ (x p) - x p) ^ 2 := (sq _).symm
      _ ≤ (γ * |x p|) ^ 2 := hsq1
      _ = γ ^ 2 * (x p) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ γ ^ 2 * (2 * (x p - xStar p.2) ^ 2 + 2 * (xStar p.2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 hγ_sq
      _ = 2 * γ ^ 2 * ((x p - xStar p.2) * (x p - xStar p.2)) +
            2 * γ ^ 2 * (xStar p.2 * xStar p.2) := by ring
  have hqy_p : ∀ p : Fin n × Fin m,
      (logQuant ρ (y p) - y p) * (logQuant ρ (y p) - y p) ≤
        2 * γ ^ 2 * (y p * y p) := by
    intro p
    have habs : |logQuant ρ (y p) - y p| ≤ γ * |y p| := abs_logQuant_sub_le hρ (y p)
    have hsq1 : (logQuant ρ (y p) - y p) ^ 2 ≤ (γ * |y p|) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hnn : 0 ≤ γ ^ 2 * (y p * y p) := mul_nonneg (sq_nonneg γ) (mul_self_nonneg _)
    calc
      (logQuant ρ (y p) - y p) * (logQuant ρ (y p) - y p)
          = (logQuant ρ (y p) - y p) ^ 2 := (sq _).symm
      _ ≤ (γ * |y p|) ^ 2 := hsq1
      _ = γ ^ 2 * (y p * y p) := by rw [mul_pow, sq_abs, sq (y p)]
      _ ≤ 2 * γ ^ 2 * (y p * y p) := by linarith
  have hsum_x : dotProduct (fun p => logQuant ρ (x p) - x p) (fun p => logQuant ρ (x p) - x p) ≤
      2 * γ ^ 2 * dotProduct (fun p => x p - xStar p.2) (fun p => x p - xStar p.2) +
        2 * γ ^ 2 * (n : ℝ) * dotProduct xStar xStar := by
    have hstar : ∑ p : Fin n × Fin m, xStar p.2 * xStar p.2 =
        (n : ℝ) * dotProduct xStar xStar := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, dotProduct, Finset.mul_sum]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [dotProduct, dotProduct]
    calc
      ∑ p : Fin n × Fin m, (logQuant ρ (x p) - x p) * (logQuant ρ (x p) - x p)
          ≤ ∑ p : Fin n × Fin m,
              (2 * γ ^ 2 * ((x p - xStar p.2) * (x p - xStar p.2)) +
                2 * γ ^ 2 * (xStar p.2 * xStar p.2)) :=
            Finset.sum_le_sum fun p _ => hqx_p p
      _ = 2 * γ ^ 2 * (∑ p : Fin n × Fin m, (x p - xStar p.2) * (x p - xStar p.2)) +
            2 * γ ^ 2 * (∑ p : Fin n × Fin m, xStar p.2 * xStar p.2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * γ ^ 2 * (∑ p : Fin n × Fin m, (x p - xStar p.2) * (x p - xStar p.2)) +
            2 * γ ^ 2 * (n : ℝ) * dotProduct xStar xStar := by
          rw [hstar]; ring
  have hsum_y : dotProduct (fun p => logQuant ρ (y p) - y p) (fun p => logQuant ρ (y p) - y p) ≤
      2 * γ ^ 2 * dotProduct y y := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => hqy_p p
  linarith

private lemma matrix_mulVec_norm_sq_bound {n m M : ℕ}
    (G : Fin M → WeightedDigraph n) (H : Fin n → Matrix (Fin m) (Fin m) ℝ) :
    ∃ C_M > 0, ∀ (idx : Fin M) (qx qy : Fin n × Fin m → ℝ),
      let ex : Fin n × Fin m → ℝ := laplacianKron (G idx).laplacian *ᵥ qx
      let ey : Fin n × Fin m → ℝ := (laplacianKron (G idx).laplacian *ᵥ qy) +
        fun p : Fin n × Fin m => (H p.1 *ᵥ fun l => ex (p.1, l)) p.2
      dotProduct ex ex + dotProduct ey ey ≤ C_M * (dotProduct qx qx + dotProduct qy qy) := by
  let C_L_sq : ℝ := 1 + ∑ idx : Fin M, ∑ i : Fin n, ∑ j : Fin n, (G idx).laplacian i j ^ 2
  let C_H_sq : ℝ := 1 + ∑ i : Fin n, ∑ k : Fin m, ∑ l : Fin m, H i k l ^ 2
  have hCL_pos : 0 < C_L_sq := by
    have : 0 ≤ ∑ idx : Fin M, ∑ i : Fin n, ∑ j : Fin n, (G idx).laplacian i j ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hCH_pos : 0 < C_H_sq := by
    have : 0 ≤ ∑ i : Fin n, ∑ k : Fin m, ∑ l : Fin m, H i k l ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  let C_M : ℝ := C_L_sq + 2 * C_H_sq * C_L_sq + 2 * C_L_sq + 1
  refine ⟨C_M, by positivity, fun idx qx qy => ?_⟩
  dsimp only
  have hL_bound : ∀ u : Fin n × Fin m → ℝ,
      dotProduct (laplacianKron (G idx).laplacian *ᵥ u)
        (laplacianKron (G idx).laplacian *ᵥ u) ≤ C_L_sq * dotProduct u u := by
    intro u
    rw [dotProduct, Fintype.sum_prod_type]
    have hrow : ∀ i : Fin n,
        ∑ k : Fin m, (laplacianKron (G idx).laplacian *ᵥ u) (i, k) *
          (laplacianKron (G idx).laplacian *ᵥ u) (i, k) ≤
          (∑ j : Fin n, (G idx).laplacian i j ^ 2) *
            ∑ j : Fin n, ∑ k : Fin m, u (j, k) * u (j, k) := by
      intro i
      have hcomm : ∑ j : Fin n, ∑ k : Fin m, u (j, k) * u (j, k) =
          ∑ k : Fin m, ∑ j : Fin n, u (j, k) * u (j, k) := Finset.sum_comm
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [laplacianKron_mulVec_apply, Matrix.mulVec, dotProduct, ← sq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun j => (G idx).laplacian i j) (fun j => u (j, k))
      simpa [sq] using hcs
    have hsum_i : ∑ i : Fin n, ∑ k : Fin m,
        (laplacianKron (G idx).laplacian *ᵥ u) (i, k) *
          (laplacianKron (G idx).laplacian *ᵥ u) (i, k) ≤
        (∑ i : Fin n, ∑ j : Fin n, (G idx).laplacian i j ^ 2) * dotProduct u u := by
      rw [dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hrow i
    have hle_CL : ∑ i : Fin n, ∑ j : Fin n, (G idx).laplacian i j ^ 2 ≤ C_L_sq := by
      have hsingle : ∑ i : Fin n, ∑ j : Fin n, (G idx).laplacian i j ^ 2 ≤
          ∑ idx' : Fin M, ∑ i : Fin n, ∑ j : Fin n, (G idx').laplacian i j ^ 2 :=
        Finset.single_le_sum
          (f := fun idx' : Fin M => ∑ i : Fin n, ∑ j : Fin n, (G idx').laplacian i j ^ 2)
          (fun idx' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ idx)
      linarith
    have hu_nn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact hsum_i.trans (mul_le_mul_of_nonneg_right hle_CL hu_nn)
  have hH_bound : ∀ u : Fin n × Fin m → ℝ,
      dotProduct (fun p : Fin n × Fin m => (H p.1 *ᵥ fun l => u (p.1, l)) p.2)
        (fun p : Fin n × Fin m => (H p.1 *ᵥ fun l => u (p.1, l)) p.2) ≤
        C_H_sq * dotProduct u u := by
    intro u
    rw [dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi_le : ∑ k : Fin m, ∑ l : Fin m, H i k l ^ 2 ≤ C_H_sq := by
      have hsingle : ∑ k : Fin m, ∑ l : Fin m, H i k l ^ 2 ≤
          ∑ i' : Fin n, ∑ k : Fin m, ∑ l : Fin m, H i' k l ^ 2 :=
        Finset.single_le_sum
          (f := fun i' : Fin n => ∑ k : Fin m, ∑ l : Fin m, H i' k l ^ 2)
          (fun i' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      linarith
    have hk_sum : ∑ k : Fin m, (H i *ᵥ fun l => u (i, l)) k * (H i *ᵥ fun l => u (i, l)) k ≤
        (∑ k : Fin m, ∑ l : Fin m, H i k l ^ 2) * ∑ l : Fin m, u (i, l) * u (i, l) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Matrix.mulVec, dotProduct, ← sq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun l => H i k l) (fun l => u (i, l))
      simpa [sq] using hcs
    have hu_i_nn : 0 ≤ ∑ l : Fin m, u (i, l) * u (i, l) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact hk_sum.trans (mul_le_mul_of_nonneg_right hi_le hu_i_nn)
  let ex : Fin n × Fin m → ℝ := laplacianKron (G idx).laplacian *ᵥ qx
  let ey : Fin n × Fin m → ℝ := (laplacianKron (G idx).laplacian *ᵥ qy) +
    fun p : Fin n × Fin m => (H p.1 *ᵥ fun l => ex (p.1, l)) p.2
  have hex_le : dotProduct ex ex ≤ C_L_sq * dotProduct qx qx := hL_bound qx
  have hey_le :
      dotProduct ey ey ≤ 2 * C_L_sq * dotProduct qy qy + 2 * C_H_sq * dotProduct ex ex := by
    have hsum : dotProduct ey ey ≤
        2 * dotProduct (laplacianKron (G idx).laplacian *ᵥ qy)
          (laplacianKron (G idx).laplacian *ᵥ qy) +
        2 * dotProduct (fun p : Fin n × Fin m => (H p.1 *ᵥ fun l => ex (p.1, l)) p.2)
          (fun p : Fin n × Fin m => (H p.1 *ᵥ fun l => ex (p.1, l)) p.2) := by
      rw [dotProduct, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      dsimp only [ey]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg ((laplacianKron (G idx).laplacian *ᵥ qy) p -
        (H p.1 *ᵥ fun l => ex (p.1, l)) p.2)]
    have hLqy := hL_bound qy
    have hHex := hH_bound ex
    linarith
  have hqx_nn : 0 ≤ dotProduct qx qx := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hqy_nn : 0 ≤ dotProduct qy qy := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hey_le2 : dotProduct ey ey ≤ 2 * C_L_sq * dotProduct qy qy +
      2 * C_H_sq * (C_L_sq * dotProduct qx qx) :=
    hey_le.trans (add_le_add_right (mul_le_mul_of_nonneg_left hex_le (by positivity)) _)
  have h1 : (C_L_sq + 2 * C_H_sq * C_L_sq) * dotProduct qx qx ≤ C_M * dotProduct qx qx :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_M]; linarith [hCL_pos, hCH_pos]) hqx_nn
  have h2 : 2 * C_L_sq * dotProduct qy qy ≤ C_M * dotProduct qy qy :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_M]; nlinarith [hCL_pos, hCH_pos]) hqy_nn
  change dotProduct ex ex + dotProduct ey ey ≤ C_M * (dotProduct qx qx + dotProduct qy qy)
  linarith [hex_le, hey_le2, h1, h2]

private lemma logQuant_lyapunov_drift_bound {n m M : ℕ}
    {G : Fin M → WeightedDigraph n}
    (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    {α₀ ε c c_lo c_hi C_M α ρ : ℝ}
    (hε_pos : 0 < ε) (hc_pos : 0 < c) (hclo_pos : 0 < c_lo) (hchi_pos : 0 < c_hi)
    (hCM_pos : 0 < C_M) (hα_pos : 0 < α) (hα_le_α₀ : α ≤ α₀)
    (hρ_pos : 0 < ρ)
    (hγ_sq : (Real.exp (ρ / 2) - 1) ^ 2 ≤ (c * α) ^ 2 * (c_lo / (16 * (c_hi * C_M))))
    (hnorm_eq : ∀ δx δy : Fin n × Fin m → ℝ,
      c_lo * (dotProduct δx δx + dotProduct δy δy) ≤ commonLyapunov H ε δx δy ∧
      commonLyapunov H ε δx δy ≤ c_hi * (dotProduct δx δx + dotProduct δy δy))
    (hdecay : ∀ {α' : ℝ}, 0 < α' → α' ≤ α₀ → ∀ idx : Fin M, ∀ δx δy : Fin n × Fin m → ℝ,
      InvariantSubspace H δx δy →
        let d := systemMatrix (G idx).laplacian (agentBlockDiag H) 1 1 α' *ᵥ Sum.elim δx δy
        2 * commonLyapunovBilin H ε δx δy (d ∘ Sum.inl) (d ∘ Sum.inr) ≤
          -c * α' * commonLyapunov H ε δx δy)
    (hCM : ∀ (idx : Fin M) (qx qy : Fin n × Fin m → ℝ),
      let ex : Fin n × Fin m → ℝ := laplacianKron (G idx).laplacian *ᵥ qx
      let ey : Fin n × Fin m → ℝ := (laplacianKron (G idx).laplacian *ᵥ qy) +
        fun p : Fin n × Fin m => (H p.1 *ᵥ fun l => ex (p.1, l)) p.2
      dotProduct ex ex + dotProduct ey ey ≤ C_M * (dotProduct qx qx + dotProduct qy qy))
    (idx : Fin M) (x y : Fin n → AgentVec m) (xStar : AgentVec m)
    (hinv : InvariantSubspace H
      (stackAgents x - stackAgents (consensusVec xStar)) (stackAgents y)) :
    let δx : Fin n × Fin m → ℝ := stackAgents x - stackAgents (consensusVec xStar)
    let δy : Fin n × Fin m → ℝ := stackAgents y
    let dx_q : Fin n × Fin m → ℝ := fun p =>
      (laplacianKron (G idx).laplacian *ᵥ fun r => (logQuantAgent ρ (x r.1)).ofLp r.2) p -
        α * (y p.1).ofLp p.2
    let dy_q : Fin n × Fin m → ℝ := fun p =>
      (laplacianKron (G idx).laplacian *ᵥ fun r => (logQuantAgent ρ (y r.1)).ofLp r.2) p +
        (H p.1 *ᵥ fun l => dx_q (p.1, l)) p.2
    2 * commonLyapunovBilin H ε δx δy dx_q dy_q ≤
      -((c / 4) * α) * commonLyapunov H ε δx δy +
        ((c / 4) * α) * ((16 * (c_hi * C_M) * (n : ℝ) / c ^ 2) *
          ((Real.exp (ρ / 2) - 1) / α) ^ 2 * dotProduct xStar.ofLp xStar.ofLp) := by
  dsimp only
  let K_q : ℝ := c_hi * C_M
  have hKq_pos : 0 < K_q := mul_pos hchi_pos hCM_pos
  let γ : ℝ := Real.exp (ρ / 2) - 1
  let δx : Fin n × Fin m → ℝ := stackAgents x - stackAgents (consensusVec xStar)
  let δy : Fin n × Fin m → ℝ := stackAgents y
  let dx_q : Fin n × Fin m → ℝ := fun p =>
    (laplacianKron (G idx).laplacian *ᵥ fun r => (logQuantAgent ρ (x r.1)).ofLp r.2) p -
      α * (y p.1).ofLp p.2
  let dy_q : Fin n × Fin m → ℝ := fun p =>
    (laplacianKron (G idx).laplacian *ᵥ fun r => (logQuantAgent ρ (y r.1)).ofLp r.2) p +
      (H p.1 *ᵥ fun l => dx_q (p.1, l)) p.2
  let d_nom := systemMatrix (G idx).laplacian (agentBlockDiag H) 1 1 α *ᵥ Sum.elim δx δy
  let dx_nom : Fin n × Fin m → ℝ := d_nom ∘ Sum.inl
  let dy_nom : Fin n × Fin m → ℝ := d_nom ∘ Sum.inr
  let qx : Fin n × Fin m → ℝ := fun p => logQuant ρ (stackAgents x p) - stackAgents x p
  let qy : Fin n × Fin m → ℝ := fun p => logQuant ρ (stackAgents y p) - stackAgents y p
  let ex : Fin n × Fin m → ℝ := laplacianKron (G idx).laplacian *ᵥ qx
  let ey : Fin n × Fin m → ℝ := (laplacianKron (G idx).laplacian *ᵥ qy) +
    fun p : Fin n × Fin m => (H p.1 *ᵥ fun l => ex (p.1, l)) p.2
  have hsplit_x : dx_q = dx_nom + ex := by
    have hqx_eq : qx = (fun r : Fin n × Fin m => (logQuantAgent ρ (x r.1)).ofLp r.2) -
        (δx + fun r : Fin n × Fin m => xStar.ofLp r.2) := by
      ext r; simp [qx, δx, stackAgents_apply, consensusVec_apply]
    have hLqx : laplacianKron (G idx).laplacian *ᵥ qx =
        (laplacianKron (G idx).laplacian *ᵥ fun r => (logQuantAgent ρ (x r.1)).ofLp r.2) -
          laplacianKron (G idx).laplacian *ᵥ δx := by
      rw [hqx_eq, Matrix.mulVec_sub, Matrix.mulVec_add, laplacianKron_mulVec_const_agent, add_zero]
    ext p
    dsimp only [dx_q, dx_nom, ex, d_nom]
    rw [hLqx, systemMatrix_one_one_mulVec]
    simp only [Function.comp_apply, Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, δy, stackAgents_apply]
    ring
  have hsplit_y : dy_q = dy_nom + ey := by
    ext ⟨i, k⟩
    have hrow_dx : (fun l => dx_q (i, l)) = (fun l => dx_nom (i, l)) + (fun l => ex (i, l)) := by
      ext l; exact congrFun hsplit_x (i, l)
    have hqy_eq : qy = (fun r : Fin n × Fin m => (logQuantAgent ρ (y r.1)).ofLp r.2) - δy := rfl
    have hdy_nom_ik : dy_nom (i, k) =
        (laplacianKron (G idx).laplacian *ᵥ δy) (i, k) +
          (H i *ᵥ fun l => dx_nom (i, l)) k := by
      dsimp only [dy_nom, d_nom]
      rw [systemMatrix_one_one_mulVec]
      simp only [Function.comp_apply, Sum.elim_inr, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, agentBlockDiag_mulVec]
      have hdx_ik : (H i *ᵥ fun l => dx_nom (i, l)) k =
          (H i *ᵥ fun l => (laplacianKron (G idx).laplacian *ᵥ δx) (i, l)) k -
            α * (H i *ᵥ fun l => δy (i, l)) k := by
        have hvec : (fun l => dx_nom (i, l)) =
            (fun l => (laplacianKron (G idx).laplacian *ᵥ δx) (i, l)) -
              α • (fun l => δy (i, l)) := by
          ext l; dsimp only [dx_nom, d_nom]; rw [systemMatrix_one_one_mulVec]; rfl
        rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_smul]
        rfl
      rw [hdx_ik]
      ring
    dsimp only [dy_q, ey]
    rw [hrow_dx, Matrix.mulVec_add, hqy_eq, Matrix.mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hdy_nom_ik]
    ring
  have hbilin_split : 2 * commonLyapunovBilin H ε δx δy dx_q dy_q =
      2 * commonLyapunovBilin H ε δx δy dx_nom dy_nom +
        2 * commonLyapunovBilin H ε δx δy ex ey := by
    rw [hsplit_x, hsplit_y, commonLyapunovBilin_add_right]
    ring
  have hnom_le : 2 * commonLyapunovBilin H ε δx δy dx_nom dy_nom ≤
      -(c * α) * commonLyapunov H ε δx δy := by
    have hdec := hdecay hα_pos hα_le_α₀ idx δx δy hinv
    dsimp only at hdec
    simpa only [dx_nom, dy_nom, d_nom, neg_mul] using hdec
  have hyoung := commonLyapunovBilin_young H hε_pos (half_pos (mul_pos hc_pos hα_pos)) δx δy ex ey
  have hVe_le : commonLyapunov H ε ex ey ≤
      K_q * (2 * γ ^ 2 / c_lo * commonLyapunov H ε δx δy +
        2 * γ ^ 2 * (n : ℝ) * dotProduct xStar.ofLp xStar.ofLp) := by
    have h1 := (hnorm_eq ex ey).2
    have h2 := hCM idx qx qy
    have h3 := logQuant_error_norm_sq_le hρ_pos (stackAgents x) (stackAgents y) xStar.ofLp
    have h4 := (hnorm_eq δx δy).1
    have hδx_eq : (fun p : Fin n × Fin m => stackAgents x p - xStar.ofLp p.2) = δx := rfl
    rw [hδx_eq] at h3
    have hnorm_div : dotProduct δx δx + dotProduct δy δy ≤ commonLyapunov H ε δx δy / c_lo :=
      (le_div_iff₀ hclo_pos).mpr (by simpa [mul_comm] using h4)
    have hγ_nn2 : 0 ≤ 2 * γ ^ 2 := by positivity
    calc
      commonLyapunov H ε ex ey
          ≤ c_hi * (dotProduct ex ex + dotProduct ey ey) := h1
      _ ≤ c_hi * (C_M * (dotProduct qx qx + dotProduct qy qy)) :=
          mul_le_mul_of_nonneg_left h2 hchi_pos.le
      _ = K_q * (dotProduct qx qx + dotProduct qy qy) := by dsimp only [K_q]; ring
      _ ≤ K_q * (2 * γ ^ 2 * (dotProduct δx δx + dotProduct δy δy) +
            2 * γ ^ 2 * (n : ℝ) * dotProduct xStar.ofLp xStar.ofLp) :=
          mul_le_mul_of_nonneg_left h3 hKq_pos.le
      _ ≤ K_q * (2 * γ ^ 2 * (commonLyapunov H ε δx δy / c_lo) +
            2 * γ ^ 2 * (n : ℝ) * dotProduct xStar.ofLp xStar.ofLp) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_left (mul_le_mul_of_nonneg_left hnorm_div hγ_nn2) _) hKq_pos.le
      _ = K_q * (2 * γ ^ 2 / c_lo * commonLyapunov H ε δx δy +
            2 * γ ^ 2 * (n : ℝ) * dotProduct xStar.ofLp xStar.ofLp) := by ring
  have hcoeff_V : (c * α / 2)⁻¹ * (K_q * (2 * γ ^ 2 / c_lo)) ≤ c * α / 4 := by
    have hca_pos : 0 < c * α := mul_pos hc_pos hα_pos
    have hmul := mul_le_mul_of_nonneg_left hγ_sq
      (by positivity : 0 ≤ (c * α / 2)⁻¹ * (K_q * (2 / c_lo)))
    have heq_lhs : (c * α / 2)⁻¹ * (K_q * (2 * γ ^ 2 / c_lo)) =
        (c * α / 2)⁻¹ * (K_q * (2 / c_lo)) * γ ^ 2 := by ring
    have heq_rhs : (c * α / 2)⁻¹ * (K_q * (2 / c_lo)) * ((c * α) ^ 2 * (c_lo / (16 * K_q))) =
        c * α / 4 := by
      field_simp
      ring
    linarith
  have hcoeff_B : (c * α / 2)⁻¹ * (K_q * (2 * γ ^ 2 * (n : ℝ) *
      dotProduct xStar.ofLp xStar.ofLp)) =
      ((c / 4) * α) * ((16 * K_q * (n : ℝ) / c ^ 2) *
        (γ / α) ^ 2 * dotProduct xStar.ofLp xStar.ofLp) := by
    have hca_ne : c * α ≠ 0 := (mul_pos hc_pos hα_pos).ne'
    field_simp
    ring
  have hV_nn : 0 ≤ commonLyapunov H ε δx δy := commonLyapunov_nonneg H hε_pos δx δy
  have hinv_nn : 0 ≤ (c * α / 2)⁻¹ := inv_nonneg.mpr (by positivity)
  have h2_bound : (c * α / 2)⁻¹ * commonLyapunov H ε ex ey ≤
      (c * α / 4) * commonLyapunov H ε δx δy +
        ((c / 4) * α) * ((16 * K_q * (n : ℝ) / c ^ 2) *
          (γ / α) ^ 2 * dotProduct xStar.ofLp xStar.ofLp) := by
    calc
      (c * α / 2)⁻¹ * commonLyapunov H ε ex ey
          ≤ (c * α / 2)⁻¹ * (K_q * (2 * γ ^ 2 / c_lo * commonLyapunov H ε δx δy +
              2 * γ ^ 2 * (n : ℝ) * dotProduct xStar.ofLp xStar.ofLp)) :=
            mul_le_mul_of_nonneg_left hVe_le hinv_nn
      _ = ((c * α / 2)⁻¹ * (K_q * (2 * γ ^ 2 / c_lo))) * commonLyapunov H ε δx δy +
            (c * α / 2)⁻¹ * (K_q * (2 * γ ^ 2 * (n : ℝ) *
              dotProduct xStar.ofLp xStar.ofLp)) := by ring
      _ ≤ (c * α / 4) * commonLyapunov H ε δx δy +
            ((c / 4) * α) * ((16 * K_q * (n : ℝ) / c ^ 2) *
              (γ / α) ^ 2 * dotProduct xStar.ofLp xStar.ofLp) := by
            rw [hcoeff_B]
            exact add_le_add_left (mul_le_mul_of_nonneg_right hcoeff_V hV_nn) _
  linarith [hbilin_split, hnom_le, hyoung, h2_bound]

/-- **Practical exponential convergence and exact origin convergence under logarithmic
quantization (quadratic costs)**:
restricted to **quadratic** local objectives `quadCost (H i) (q i) (r_const i)` (so that local
Hessians `H i` are state-independent; general non-quadratic $C^2$ costs satisfying Assumption 1 are
not covered at the trajectory level here). For `2 ≤ n`, strongly connected weight-balanced
topologies `G : Fin M → WeightedDigraph n`, symmetric `H i` with `(∑ i, H i).PosDef`, there exist
`α₁ > 0`, `C₀ > 0`, `C₁ > 0`, `c₀ > 0` such that for every `0 < α ≤ α₁`, there exists `ρ₀ > 0`
such that for every `0 < ρ ≤ ρ₀`, every switching signal `θ : ℝ → Fin M`, and every solution
`(x, y)` of the logarithmically quantized gradient-tracking dynamics initialized on
`∑ i, (y 0 i - ∇f_i(x 0 i)) = 0`, the squared perturbation from `(consensusVec xStar, 0)` decays
exponentially at rate `c₀ * α` into an explicit neighborhood of radius
`C₁ * ((exp (ρ / 2) - 1) / α) ^ 2 * ‖xStar‖₂²`. In particular, when `xStar = 0`, the residual
vanishes identically and `(x t, y t)` converges globally exponentially to `(0, 0)`. -/
theorem logQuant_practical_and_origin_convergence {n m M : ℕ} (hn : 2 ≤ n) (hM : 0 < M)
    {G : Fin M → WeightedDigraph n}
    (hconn : ∀ idx : Fin M, (G idx).IsStronglyConnected)
    (hbal : ∀ idx : Fin M, (G idx).IsWeightBalanced)
    (H : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (hH_symm : ∀ i : Fin n, (H i).IsSymm)
    (hH_pd : (∑ i : Fin n, H i).PosDef)
    (q : Fin n → Fin m → ℝ) (r_const : Fin n → ℝ)
    (xStar : AgentVec m)
    (hopt : ∑ i : Fin n, gradVec (quadCost (H i) (q i) (r_const i)) xStar = 0) :
    ∃ α₁ > 0, ∃ C₀ > 0, ∃ C₁ > 0, ∃ c₀ > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α₁ →
        ∃ ρ₀ > 0, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ₀ →
          ∀ {θ : ℝ → Fin M} {x y : ℝ → Fin n → AgentVec m},
            IsLogQuantDynamicsSolution G θ
              (fun i => quadCost (H i) (q i) (r_const i)) α ρ x y →
            (∀ k : Fin m, ∑ i : Fin n, ((y 0 i).ofLp k -
                (gradVec (quadCost (H i) (q i) (r_const i)) (x 0 i)).ofLp k) = 0) →
            ∀ t : ℝ, 0 ≤ t →
              dotProduct (stackAgents (x t) - stackAgents (consensusVec xStar))
                  (stackAgents (x t) - stackAgents (consensusVec xStar)) +
                dotProduct (stackAgents (y t)) (stackAgents (y t)) ≤
                C₀ * Real.exp (-(c₀ * α) * t) *
                  (dotProduct (stackAgents (x 0) - stackAgents (consensusVec xStar))
                      (stackAgents (x 0) - stackAgents (consensusVec xStar)) +
                    dotProduct (stackAgents (y 0)) (stackAgents (y 0))) +
                  C₁ * ((Real.exp (ρ / 2) - 1) / α) ^ 2 *
                    dotProduct xStar.ofLp xStar.ofLp := by
  obtain ⟨α₀, hα₀_pos, ε, hε_pos, c, hc_pos, c_lo, hclo_pos, c_hi, hchi_pos, hnorm_eq, hdecay⟩ :=
    exists_common_lyapunov_decay_bound hn hM G hconn hbal H hH_pd
  obtain ⟨C_M, hCM_pos, hCM⟩ := matrix_mulVec_norm_sq_bound G H
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨α₀, hα₀_pos, c_hi / c_lo, div_pos hchi_pos hclo_pos,
    16 * (c_hi * C_M) * (n : ℝ) / (c ^ 2 * c_lo), by positivity, c / 4, by positivity, ?_⟩
  intro α hα_pos hα_le₀
  let K_q : ℝ := c_hi * C_M
  have hKq_pos : 0 < K_q := mul_pos hchi_pos hCM_pos
  let ρ₀ : ℝ := 2 * Real.log (1 + c * α * Real.sqrt (c_lo / (16 * K_q)))
  have hρ₀_pos : 0 < ρ₀ := by
    have harg : 0 < c * α * Real.sqrt (c_lo / (16 * K_q)) := by positivity
    have hlog : 0 < Real.log (1 + c * α * Real.sqrt (c_lo / (16 * K_q))) :=
      Real.log_pos (by linarith)
    linarith
  refine ⟨ρ₀, hρ₀_pos, fun {ρ} hρ_pos hρ_le θ x y hsol hinit t ht => ?_⟩
  have hγ_nn : 0 ≤ Real.exp (ρ / 2) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hγ_le : Real.exp (ρ / 2) - 1 ≤ c * α * Real.sqrt (c_lo / (16 * K_q)) := by
    have hhalf : ρ / 2 ≤ Real.log (1 + c * α * Real.sqrt (c_lo / (16 * K_q))) := by
      dsimp only [ρ₀] at hρ_le; linarith
    have hexp := Real.exp_le_exp.mpr hhalf
    rw [Real.exp_log (by positivity)] at hexp
    linarith
  have hγ_sq : (Real.exp (ρ / 2) - 1) ^ 2 ≤ (c * α) ^ 2 * (c_lo / (16 * K_q)) := by
    have hsq := pow_le_pow_left₀ hγ_nn hγ_le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  let f : Fin n → AgentVec m → ℝ := fun i => quadCost (H i) (q i) (r_const i)
  let δx : ℝ → Fin n × Fin m → ℝ :=
    fun s => stackAgents (x s) - stackAgents (consensusVec xStar)
  let δy : ℝ → Fin n × Fin m → ℝ := fun s => stackAgents (y s)
  let V : ℝ → ℝ := fun s => commonLyapunov H ε (δx s) (δy s)
  have hf_smooth : IsSmoothCost f := fun i => contDiff_quadCost _ _ _
  have hsum_const := sum_sub_gradVec_const_of_isLogQuantDynamicsSolution hsol hf_smooth hbal
  have hinv : ∀ s : ℝ, InvariantSubspace H (δx s) (δy s) := by
    intro s
    have h0 := invariantSubspace_of_sum_sub_gradVec_zero H hH_symm q r_const xStar hopt (x s) (y s)
      fun k => ?_
    · exact h0
    · have hs := congrArg (fun v : AgentVec m => v.ofLp k) (hsum_const s)
      have hadd_ofLp : ∀ u v : AgentVec m, (u + v).ofLp k = u.ofLp k + v.ofLp k :=
        fun _ _ => rfl
      have hgen : ∀ (u : Fin n → AgentVec m) (S : Finset (Fin n)),
          (∑ i ∈ S, (u i - gradVec (f i) (x s i))).ofLp k =
            ∑ i ∈ S, ((u i).ofLp k - (gradVec (f i) (x s i)).ofLp k) := by
        intro u S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
            rw [Finset.sum_insert ha, hadd_ofLp, ih, Finset.sum_insert ha]
            rfl
      have hgen0 : ∀ S : Finset (Fin n),
          (∑ i ∈ S, (y 0 i - gradVec (f i) (x 0 i))).ofLp k =
            ∑ i ∈ S, ((y 0 i).ofLp k - (gradVec (f i) (x 0 i)).ofLp k) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
            rw [Finset.sum_insert ha, hadd_ofLp, ih, Finset.sum_insert ha]
            rfl
      rw [hgen (y s) Finset.univ, hgen0 Finset.univ] at hs
      exact hs.trans (hinit k)
  let dx_q : ℝ → Fin n × Fin m → ℝ := fun s p =>
    (laplacianKron (G (θ s)).laplacian *ᵥ fun r => (logQuantAgent ρ (x s r.1)).ofLp r.2) p -
      α * (y s p.1).ofLp p.2
  let dy_q : ℝ → Fin n × Fin m → ℝ := fun s p =>
    (laplacianKron (G (θ s)).laplacian *ᵥ fun r => (logQuantAgent ρ (y s r.1)).ofLp r.2) p +
      (H p.1 *ᵥ fun l => dx_q s (p.1, l)) p.2
  let V' : ℝ → ℝ := fun s => 2 * commonLyapunovBilin H ε (δx s) (δy s) (dx_q s) (dy_q s)
  have hV_deriv : ∀ s : ℝ, HasDerivAt V (V' s) s := fun s =>
    hasDerivAt_commonLyapunov_along_map H hH_symm q r_const xStar ε (logQuantAgent ρ) id hsol s
  let B : ℝ := (16 * K_q * (n : ℝ) / c ^ 2) *
    ((Real.exp (ρ / 2) - 1) / α) ^ 2 * dotProduct xStar.ofLp xStar.ofLp
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ dotProduct xStar.ofLp xStar.ofLp :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    positivity
  have hV_le : ∀ s : ℝ, 0 ≤ s → V' s ≤ -((c / 4) * α) * V s + ((c / 4) * α) * B := fun s _ =>
    logQuant_lyapunov_drift_bound H hε_pos hc_pos hclo_pos hchi_pos hCM_pos hα_pos hα_le₀
      hρ_pos hγ_sq hnorm_eq hdecay hCM (θ s) (x s) (y s) xStar (hinv s)
  have hsand := gronwall_lyapunov_sandwich (V := V) (V' := V')
    (normSq := fun s => dotProduct (δx s) (δx s) + dotProduct (δy s) (δy s))
    hclo_pos hB_nn (fun s => hnorm_eq (δx s) (δy s)) hV_deriv hV_le t ht
  exact hsand.trans_eq (by dsimp only [B, K_q]; ring)

/-! ### Non-Vacuous Intended-Domain Witnesses on `directedCycle3` -/

/-- **Non-vacuous intended-domain witness with locally non-convex agents**:
on the asymmetric 3-agent directed cycle `directedCycle3` ($n = 3$, $m = 2$) with the locally
non-convex heterogeneous quadratic objective `heterogeneousQuadCost` ($f_0(z) = f_1(z) = \|z\|^2$,
$f_2(z) = -\frac{1}{2}\|z\|^2$, where agent 2 is strictly concave while $\sum_i \nabla^2 f_i = 3 I_2
\succ 0$), logarithmically quantized gradient tracking converges globally exponentially to `(0, 0)`
for every `0 < α ≤ α₁` and `0 < ρ ≤ ρ₀`. -/
theorem directedCycle3_heterogeneousQuadCost_origin_exp_convergence :
    let G : Fin 1 → WeightedDigraph 3 := fun _ => directedCycle3
    ∃ α₁ > 0, ∃ C₀ > 0, ∃ c₀ > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α₁ →
        ∃ ρ₀ > 0, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ₀ →
          ∀ {θ : ℝ → Fin 1} {x y : ℝ → Fin 3 → AgentVec 2},
            IsLogQuantDynamicsSolution G θ heterogeneousQuadCost α ρ x y →
            (∀ k : Fin 2, ∑ i : Fin 3, ((y 0 i).ofLp k -
                (gradVec (heterogeneousQuadCost i) (x 0 i)).ofLp k) = 0) →
            ∀ t : ℝ, 0 ≤ t →
              dotProduct (stackAgents (x t)) (stackAgents (x t)) +
                dotProduct (stackAgents (y t)) (stackAgents (y t)) ≤
                C₀ * Real.exp (-(c₀ * α) * t) *
                  (dotProduct (stackAgents (x 0)) (stackAgents (x 0)) +
                    dotProduct (stackAgents (y 0)) (stackAgents (y 0))) := by
  let G : Fin 1 → WeightedDigraph 3 := fun _ => directedCycle3
  let H : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i =>
    if i = 2 then (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    else (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hH_symm : ∀ i : Fin 3, (H i).IsSymm := fun i => by
    fin_cases i <;> simp [H, Matrix.IsSymm]
  have hH_pd : (∑ i : Fin 3, H i).PosDef := by
    rw [Fin.sum_univ_three]
    have h0 : H 0 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [H]
    have h1 : H 1 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [H]
    have h2 : H 2 = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [H]
    have hsum : H 0 + H 1 + H 2 = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [h0, h1, h2, ← add_smul, ← add_smul]
      norm_num
    rw [hsum]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3)
  have hf_eq : (fun i : Fin 3 => quadCost (H i) 0 0) = heterogeneousQuadCost := by
    ext i z
    have hnorm : ‖z‖ ^ 2 = dotProduct z.ofLp z.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
      refine Finset.sum_congr rfl fun k _ => sq (z.ofLp k)
    have hmv : ∀ (a : ℝ) (v : Fin 2 → ℝ), (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v = a • v :=
      fun a v => by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have hhet0 : heterogeneousQuadCost 0 z = (1 : ℝ) * ‖z‖ ^ 2 := rfl
    have hhet1 : heterogeneousQuadCost 1 z = (1 : ℝ) * ‖z‖ ^ 2 := rfl
    have hhet2 : heterogeneousQuadCost 2 z = -(1 / 2 : ℝ) * ‖z‖ ^ 2 := rfl
    fin_cases i <;>
      simp [H, hhet0, hhet1, hhet2, quadCost, hnorm, hmv, Matrix.neg_mulVec,
        dotProduct_smul, smul_eq_mul]
    ring
  have hopt : ∑ i : Fin 3, gradVec (quadCost (H i) 0 0) (0 : AgentVec 2) = 0 := by
    rw [Fin.sum_univ_three]
    ext k
    have hsum_ofLp : ∀ u v z : AgentVec 2, (u + v + z).ofLp k = u.ofLp k + v.ofLp k + z.ofLp k :=
      fun _ _ _ => rfl
    rw [hsum_ofLp, gradVec_quadCost _ (hH_symm 0), gradVec_quadCost _ (hH_symm 1),
      gradVec_quadCost _ (hH_symm 2)]
    simp
  obtain ⟨α₁, hα₁, C₀, hC₀, _, _, c₀, hc₀, hconv⟩ :=
    logQuant_practical_and_origin_convergence (by decide : 2 ≤ 3) zero_lt_one
      (fun _ => directedCycle3_isStronglyConnected) (fun _ => directedCycle3_isWeightBalanced)
      H hH_symm hH_pd 0 0 0 hopt
  refine ⟨α₁, hα₁, C₀, hC₀, c₀, hc₀, fun {α} hα1 hα2 => ?_⟩
  obtain ⟨ρ₀, hρ₀, hinner⟩ := hconv hα1 hα2
  refine ⟨ρ₀, hρ₀, fun {ρ} hρ1 hρ2 {θ} {x} {y} hsol hinit t ht => ?_⟩
  have hsol' : IsLogQuantDynamicsSolution G θ (fun i => quadCost (H i) 0 0) α ρ x y := by
    rw [hf_eq]
    exact hsol
  have hinit' : ∀ k : Fin 2, ∑ i : Fin 3, ((y 0 i).ofLp k -
      (gradVec (quadCost (H i) 0 0) (x 0 i)).ofLp k) = 0 := by
    intro k
    have hk := hinit k
    have hf_i : ∀ i : Fin 3, quadCost (H i) 0 0 = heterogeneousQuadCost i :=
      fun i => congrFun hf_eq i
    simp_rw [hf_i]
    exact hk
  have h := hinner hρ1 hρ2 hsol' hinit' t ht
  have hcons0 : stackAgents (consensusVec (0 : AgentVec 2)) = (0 : Fin 3 × Fin 2 → ℝ) := by
    ext ⟨i, k⟩; rfl
  have hdot0 : dotProduct (0 : AgentVec 2).ofLp (0 : AgentVec 2).ofLp = 0 := by
    simp [dotProduct]
  simp only [hcons0, sub_zero, hdot0, mul_zero, add_zero] at h
  exact h

/-- **Non-vacuous intended-domain witness with nonzero consensus optimum**:
on the asymmetric 3-agent directed cycle `directedCycle3` ($n = 3$, $m = 2$) with genuinely
heterogeneous strongly convex quadratic costs $f_i(z) = \frac{1}{2} w_i \|z - c_i\|_2^2$
($w = (2, 1, 3)$, $c_0 = c_1 = (3, -3)$, $c_2 = (-1, 1)$), the local gradients at the nonzero
global consensus optimum $x^* = (1, -1)$ are pairwise nonzero ($\nabla f_0(x^*) = (-4, 4)$,
$\nabla f_1(x^*) = (-2, 2)$, $\nabla f_2(x^*) = (6, -6)$) while summing to zero, and
logarithmically quantized switched gradient tracking satisfies the full hypotheses and practical
convergence conclusion of `logQuant_practical_and_origin_convergence`. -/
theorem directedCycle3_weightedQuadCost_exp_convergence :
    let w : Fin 3 → ℝ := ![2, 1, 3]
    let c : Fin 3 → Fin 2 → ℝ := fun i =>
      if i = 0 then ![3, -3] else if i = 1 then ![3, -3] else ![-1, 1]
    let xStar : AgentVec 2 := WithLp.toLp 2 ![1, -1]
    let G : Fin 1 → WeightedDigraph 3 := fun _ => directedCycle3
    (∑ i : Fin 3, gradVec (weightedQuadCost w c i) xStar = 0) ∧
    (∀ i : Fin 3, gradVec (weightedQuadCost w c i) xStar ≠ 0) ∧
    (∃ α₁ > 0, ∃ C₀ > 0, ∃ C₁ > 0, ∃ c₀ > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α₁ →
        ∃ ρ₀ > 0, ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ₀ →
          ∀ {θ : ℝ → Fin 1} {x y : ℝ → Fin 3 → AgentVec 2},
            IsLogQuantDynamicsSolution G θ (weightedQuadCost w c) α ρ x y →
            (∀ k : Fin 2, ∑ i : Fin 3, ((y 0 i).ofLp k -
                (gradVec (weightedQuadCost w c i) (x 0 i)).ofLp k) = 0) →
            ∀ t : ℝ, 0 ≤ t →
              dotProduct (stackAgents (x t) - stackAgents (consensusVec xStar))
                  (stackAgents (x t) - stackAgents (consensusVec xStar)) +
                dotProduct (stackAgents (y t)) (stackAgents (y t)) ≤
                C₀ * Real.exp (-(c₀ * α) * t) *
                  (dotProduct (stackAgents (x 0) - stackAgents (consensusVec xStar))
                      (stackAgents (x 0) - stackAgents (consensusVec xStar)) +
                    dotProduct (stackAgents (y 0)) (stackAgents (y 0))) +
                  C₁ * ((Real.exp (ρ / 2) - 1) / α) ^ 2 *
                    dotProduct xStar.ofLp xStar.ofLp) := by
  let w : Fin 3 → ℝ := ![2, 1, 3]
  let c : Fin 3 → Fin 2 → ℝ := fun i =>
    if i = 0 then ![3, -3] else if i = 1 then ![3, -3] else ![-1, 1]
  let xStar : AgentVec 2 := WithLp.toLp 2 ![1, -1]
  let H : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i => w i • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let q : Fin 3 → Fin 2 → ℝ := fun i => -(w i • c i)
  let r_const : Fin 3 → ℝ := fun i => (1 / 2 : ℝ) * w i * dotProduct (c i) (c i)
  have hH_symm : ∀ i : Fin 3, (H i).IsSymm := fun i => by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hopt_H : ∑ i : Fin 3, gradVec (quadCost (H i) (q i) (r_const i)) xStar = 0 := by
    ext k
    rw [Fin.sum_univ_three]
    have hsum_ofLp : ∀ u v z : AgentVec 2, (u + v + z).ofLp k = u.ofLp k + v.ofLp k + z.ofLp k :=
      fun _ _ _ => rfl
    have hgrad_i : ∀ i : Fin 3,
        (gradVec (quadCost (H i) (q i) (r_const i)) xStar).ofLp = w i • (xStar.ofLp - c i) :=
      fun i => gradVec_weightedQuadCost w c i xStar
    rw [hsum_ofLp, hgrad_i 0, hgrad_i 1, hgrad_i 2]
    fin_cases k <;> simp [w, c, xStar] <;> norm_num
  have hgrad_ne : ∀ i : Fin 3, gradVec (weightedQuadCost w c i) xStar ≠ 0 := by
    intro i hi
    have h0 := congrArg (fun v : AgentVec 2 => v.ofLp 0) hi
    rw [gradVec_weightedQuadCost] at h0
    fin_cases i <;> simp [w, c, xStar] at h0 <;> norm_num at h0
  have hw_sum : 0 < ∑ i : Fin 3, w i := by
    rw [Fin.sum_univ_three]; norm_num [w]
  have hH_pd : (∑ i : Fin 3, H i).PosDef := by
    have hsum : (∑ i : Fin 3, H i) = (∑ i : Fin 3, w i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [H]; rw [← Finset.sum_smul]
    rw [hsum]
    exact Matrix.PosDef.one.smul hw_sum
  refine ⟨hopt_H, hgrad_ne, ?_⟩
  exact logQuant_practical_and_origin_convergence (by decide : 2 ≤ 3) zero_lt_one
    (fun _ => directedCycle3_isStronglyConnected) (fun _ => directedCycle3_isWeightBalanced)
    H hH_symm hH_pd q r_const xStar hopt_H

/-- **Non-vacuous unquantized benchmark witness with nonzero consensus optimum**:
on `directedCycle3` ($n = 3$, $m = 2$) with the heterogeneous strongly convex quadratic costs
`weightedQuadCost w c` ($w = (2, 1, 3)$, $c_0 = c_1 = (3, -3)$, $c_2 = (-1, 1)$) and nonzero
global consensus optimum $x^* = (1, -1)$, unquantized switched gradient tracking satisfies the
full hypotheses and global exponential convergence conclusion of
`unquantized_switched_exp_convergence`. -/
theorem directedCycle3_weightedQuadCost_unquantized_exp_convergence :
    let w : Fin 3 → ℝ := ![2, 1, 3]
    let c : Fin 3 → Fin 2 → ℝ := fun i =>
      if i = 0 then ![3, -3] else if i = 1 then ![3, -3] else ![-1, 1]
    let xStar : AgentVec 2 := WithLp.toLp 2 ![1, -1]
    let G : Fin 1 → WeightedDigraph 3 := fun _ => directedCycle3
    ∃ α₀ > 0, ∃ C₀ > 0, ∃ c₀ > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ α₀ →
        ∀ {θ : ℝ → Fin 1} {x y : ℝ → Fin 3 → AgentVec 2},
          IsUnquantizedDynamicsSolution G θ (weightedQuadCost w c) α x y →
          (∀ k : Fin 2, ∑ i : Fin 3, ((y 0 i).ofLp k -
              (gradVec (weightedQuadCost w c i) (x 0 i)).ofLp k) = 0) →
          ∀ t : ℝ, 0 ≤ t →
            dotProduct (stackAgents (x t) - stackAgents (consensusVec xStar))
                (stackAgents (x t) - stackAgents (consensusVec xStar)) +
              dotProduct (stackAgents (y t)) (stackAgents (y t)) ≤
              C₀ * Real.exp (-(c₀ * α) * t) *
                (dotProduct (stackAgents (x 0) - stackAgents (consensusVec xStar))
                    (stackAgents (x 0) - stackAgents (consensusVec xStar)) +
                  dotProduct (stackAgents (y 0)) (stackAgents (y 0))) := by
  let w : Fin 3 → ℝ := ![2, 1, 3]
  let c : Fin 3 → Fin 2 → ℝ := fun i =>
    if i = 0 then ![3, -3] else if i = 1 then ![3, -3] else ![-1, 1]
  let xStar : AgentVec 2 := WithLp.toLp 2 ![1, -1]
  let H : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i => w i • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let q : Fin 3 → Fin 2 → ℝ := fun i => -(w i • c i)
  let r_const : Fin 3 → ℝ := fun i => (1 / 2 : ℝ) * w i * dotProduct (c i) (c i)
  have hH_symm : ∀ i : Fin 3, (H i).IsSymm := fun i => by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hopt_H : ∑ i : Fin 3, gradVec (quadCost (H i) (q i) (r_const i)) xStar = 0 := by
    ext k
    rw [Fin.sum_univ_three]
    have hsum_ofLp : ∀ u v z : AgentVec 2, (u + v + z).ofLp k = u.ofLp k + v.ofLp k + z.ofLp k :=
      fun _ _ _ => rfl
    have hgrad_i : ∀ i : Fin 3,
        (gradVec (quadCost (H i) (q i) (r_const i)) xStar).ofLp = w i • (xStar.ofLp - c i) :=
      fun i => gradVec_weightedQuadCost w c i xStar
    rw [hsum_ofLp, hgrad_i 0, hgrad_i 1, hgrad_i 2]
    fin_cases k <;> simp [w, c, xStar] <;> norm_num
  have hw_sum : 0 < ∑ i : Fin 3, w i := by
    rw [Fin.sum_univ_three]; norm_num [w]
  have hH_pd : (∑ i : Fin 3, H i).PosDef := by
    have hsum : (∑ i : Fin 3, H i) = (∑ i : Fin 3, w i) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp only [H]; rw [← Finset.sum_smul]
    rw [hsum]
    exact Matrix.PosDef.one.smul hw_sum
  exact unquantized_switched_exp_convergence (by decide : 2 ≤ 3) zero_lt_one
    (fun _ => directedCycle3_isStronglyConnected) (fun _ => directedCycle3_isWeightBalanced)
    H hH_symm hH_pd q r_const xStar hopt_H

end SwitchedConvergence

end Papers.arxiv_2410_20345
