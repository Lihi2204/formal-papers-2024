module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Rader, Terry Lyons, and Patrick Kidger,
   "Optimistix: modular optimisation in JAX and Equinox", arXiv:2402.09983 (v1),
   https://arxiv.org/abs/2402.09983. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2402_09983.ProblemConversions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Implicit Differentiation, Checkpointing, and Online Treeverse

This module formalizes the automatic differentiation theory for iterative nonlinear solvers from
*Optimistix: modular optimisation in JAX and Equinox* (`arXiv:2402.09983v1`), covering implicit
differentiation via the implicit function theorem across root-finding, fixed-point iteration,
scalar minimisation, and nonlinear least-squares, forward-mode (JVP) and reverse-mode (VJP)
linear-solve characterizations, naive unrolled iterative differentiation without implicit-function
regularity, fixed-schedule checkpointed recomputation, and binomial / online treeverse step
horizons.

## Main declarations

* `Optimization.scalarIftCounterexampleMap`, `Optimization.scalarIftBranch`,
  `Optimization.exists_scalar_ift_nonunique_branches_fin2`: scalar-valued counterexample on
  `Fin 2 → ℝ` showing that $F : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}$ with surjective
  state derivative admits infinitely many smooth local zero branches with distinct Jacobians at `0`.
* `Optimization.exists_rootFind_implicitSensitivity`, `Optimization.rootFindImplicitChart`,
  `Optimization.exists_fixedPoint_implicitSensitivity`,
  `Optimization.partialGradX_eq_zero_of_isLocalMin`,
  `Optimization.contDiff_one_uncurry_partialGradX_of_contDiff_two`,
  `Optimization.exists_criticalPoint_implicitSensitivity`,
  `Optimization.exists_minimiser_implicitSensitivity`, `Optimization.paramLeastSquaresObj`,
  `Optimization.exists_leastSquares_implicitSensitivity`: repaired vector-valued $C^1$ implicit
  function theorem and specializations to root-finding, fixed-point iteration, critical-point and
  local-minimiser sensitivity, and nonlinear least-squares.
* `Optimization.jvp_sensitivityMatrix_iff_linearSolve`, `Optimization.existsUnique_jvp_linearSolve`,
  `Optimization.fderiv_implicitBranch_eq_forwardTangent`,
  `Optimization.existsUnique_vjp_adjointSolve`,
  `Optimization.vjp_sensitivityMatrix_eq_neg_transpose_partialJacU`,
  `Optimization.vjp_implicitBranch_of_adjointSolve`,
  `Optimization.coordGrad_comp_implicitBranch_of_adjointSolve`,
  `Optimization.coupledNonlinearRootFin2`,
  `Optimization.exists_coupledNonlinear_ift_jvp_vjp_fin2`: forward-mode JVP and reverse-mode VJP
  single-linear-solve characterizations and coupled nonlinear witness on `Fin 2 → ℝ`.
* `Optimization.unrolledIter`, `Optimization.unrolledSegment`, `Optimization.unrolledSegment_add`,
  `Optimization.unrolledSegment_unrolledIter`, `Optimization.differentiableAt_unrolledIter`,
  `Optimization.contDiff_unrolledIter`, `Optimization.degenerateFixedPointMap`,
  `Optimization.exists_unrolledIter_diff_where_ift_fails`: parametric unrolled solver iterations,
  segment propagators, differentiability without IFT regularity, and a `Fin 2 → ℝ` fixed-point map
  with singular state Jacobian whose unrolled iterates are smooth and globally convergent.
* `Optimization.checkpointTable`, `Optimization.checkpointState`,
  `Optimization.checkpointTerminal`, `Optimization.checkpointCount_le_horizon`,
  `Optimization.existsUnique_checkpoint_segment`,
  `Optimization.checkpointState_checkpointTable_eq_unrolledIter`,
  `Optimization.checkpointTerminal_checkpointTable_eq_unrolledIter`,
  `Optimization.fderiv_checkpointTerminal_eq_fderiv_unrolledIter`,
  `Optimization.coordJacobian_checkpointTerminal_eq`,
  `Optimization.vjp_checkpointTerminal_eq`: order-embedded $N$-checkpoint schedules, exact segment
  state recovery, and exact Fréchet / coordinate-Jacobian / VJP equivalence using $N$ stored states.
* `Optimization.treeverseMaxSteps`, `Optimization.treeverseMaxSteps_succ_succ`,
  `Optimization.strictMono_treeverseMaxSteps`, `Optimization.exists_treeverseMaxSteps_ge`,
  `Optimization.exists_online_checkpoint_schedule_and_exact_fderiv`: Griewank–Walther /
  Stumm–Walther binomial treeverse step capacity, optimal splitting recurrence, strict monotonicity,
  and unbounded online horizon with a fixed positive checkpoint budget.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.09983v1`), Section 5
(`\label{sec:diff}`, lines 641–682):
* Section 5.1 (lines 651–674), `\label{eqn:IFTassumptions1}`, `\label{eqn:IFTassumptions2}`,
  `\label{eqn:IFTdiff}`: implicit function theorem assumptions, implicit sensitivity formula
  $\frac{\partial x^*}{\partial \theta} = -(\frac{\partial F}{\partial x})^{-1}
  \frac{\partial F}{\partial \theta}$, task lowerings for root-finding, fixed-point iteration
  $F(x, \theta) = f(x, \theta) - x$, and minimisation / least-squares
  $F(x, \theta) = \frac{\partial f}{\partial x}(x, \theta)$, plus forward JVP and reverse VJP.
* Section 5.2 (lines 675–682): naive backpropagation through $K$ solver iterations without IFT
  assumptions, memory-saving $N$-checkpoint recomputation over $[0, K]$, and online treeverse
  binomial checkpointing for loops of a-priori unknown length $K$ with fixed checkpoint count $c$.

-/

@[expose] public section

namespace Papers.arxiv_2402_09983

open Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Implicit Function Theorem, Scalar-Codomain Discrepancy & Task Specializations -/

section ScalarCodomainDiscrepancy

/-- Linear scalar map `(x, θ) ↦ x 0 + x 1 - θ 0` on `(Fin 2 → ℝ) × (Fin 1 → ℝ)` witnessing
non-uniqueness of local implicit branches when the codomain is `ℝ` rather than `Fin 2 → ℝ`. -/
def scalarIftCounterexampleMap (xθ : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  xθ.1 0 + xθ.1 1 - xθ.2 0

lemma scalarIftCounterexampleMap_def :
    scalarIftCounterexampleMap = fun xθ : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ xθ.1 0 + xθ.1 1 - xθ.2 0 :=
  rfl

@[simp, grind =] lemma scalarIftCounterexampleMap_apply (xθ : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    scalarIftCounterexampleMap xθ = xθ.1 0 + xθ.1 1 - xθ.2 0 := rfl

/-- Smooth family of zero branches `θ ↦ ![(1 / 2 + c) * θ 0, (1 / 2 - c) * θ 0]` for
`scalarIftCounterexampleMap` indexed by `c : ℝ`. -/
noncomputable def scalarIftBranch (c : ℝ) (θ : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![(1 / 2 + c) * θ 0, (1 / 2 - c) * θ 0]

lemma scalarIftBranch_def (c : ℝ) (θ : Fin 1 → ℝ) :
    scalarIftBranch c θ = ![(1 / 2 + c) * θ 0, (1 / 2 - c) * θ 0] := rfl

@[simp, grind =] lemma scalarIftBranch_apply_zero (c : ℝ) (θ : Fin 1 → ℝ) :
    scalarIftBranch c θ 0 = (1 / 2 + c) * θ 0 := rfl

@[simp, grind =] lemma scalarIftBranch_apply_one (c : ℝ) (θ : Fin 1 → ℝ) :
    scalarIftBranch c θ 1 = (1 / 2 - c) * θ 0 := rfl

/-- `scalarIftCounterexampleMap` is `ContDiff ℝ n` of arbitrary smoothness `n : ℕ∞ω`. -/
theorem contDiff_scalarIftCounterexampleMap {n : ℕ∞ω} :
    ContDiff ℝ n scalarIftCounterexampleMap := by
  rw [scalarIftCounterexampleMap_def]
  exact ((contDiff_pi.mp contDiff_fst 0).add (contDiff_pi.mp contDiff_fst 1)).sub
    (contDiff_pi.mp contDiff_snd 0)

/-- `scalarIftCounterexampleMap` vanishes at the base point `(0, 0)`. -/
theorem scalarIftCounterexampleMap_zero : scalarIftCounterexampleMap (0, 0) = 0 := by
  simp [scalarIftCounterexampleMap_apply]

private lemma hasFDerivAt_slice_scalarIftCounterexampleMap :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ scalarIftCounterexampleMap (x, 0))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) 0 := by
  simpa [scalarIftCounterexampleMap_apply] using
    (((hasFDerivAt_apply (0 : Fin 2) (0 : Fin 2 → ℝ)).fun_add
      (hasFDerivAt_apply (1 : Fin 2) (0 : Fin 2 → ℝ))).fun_sub
      (hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)))

/-- The state coordinate gradient of `scalarIftCounterexampleMap` at `(0, 0)` equals `![1, 1]`. -/
theorem coordGrad_slice_scalarIftCounterexampleMap :
    AdjointSensitivity.coordGrad (fun x : Fin 2 → ℝ ↦ scalarIftCounterexampleMap (x, 0)) 0 =
      ![1, 1] := by
  ext i
  rw [AdjointSensitivity.coordGrad_apply, hasFDerivAt_slice_scalarIftCounterexampleMap.fderiv]
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp

/-- The partial Fréchet derivative of `x ↦ scalarIftCounterexampleMap (x, 0)` at `0` is surjective
onto `ℝ`. -/
theorem surjective_fderiv_slice_scalarIftCounterexampleMap :
    Function.Surjective
      (fderiv ℝ (fun x : Fin 2 → ℝ ↦ scalarIftCounterexampleMap (x, 0)) 0) := fun y ↦
  ⟨![y, 0], by rw [hasFDerivAt_slice_scalarIftCounterexampleMap.fderiv]; simp⟩

/-- Every branch `scalarIftBranch c` is `ContDiff ℝ n` of arbitrary smoothness `n : ℕ∞ω`. -/
theorem contDiff_scalarIftBranch (c : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (scalarIftBranch c) := by
  rw [contDiff_pi]
  exact Fin.forall_fin_two.mpr
    ⟨(contDiff_const (c := 1 / 2 + c)).mul (contDiff_pi.mp contDiff_id 0),
      (contDiff_const (c := 1 / 2 - c)).mul (contDiff_pi.mp contDiff_id 0)⟩

@[simp] theorem scalarIftBranch_zero (c : ℝ) : scalarIftBranch c 0 = 0 := by
  ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp

/-- Every branch `scalarIftBranch c` satisfies `scalarIftCounterexampleMap (xBranch c θ, θ) = 0`. -/
theorem scalarIftCounterexampleMap_branch (c : ℝ) (θ : Fin 1 → ℝ) :
    scalarIftCounterexampleMap (scalarIftBranch c θ, θ) = 0 := by
  simp only [scalarIftCounterexampleMap_apply, scalarIftBranch_apply_zero,
    scalarIftBranch_apply_one]; ring

/-- Distinct branch parameters `c₁ ≠ c₂` produce distinct coordinate Jacobians of `scalarIftBranch`
at `0 : Fin 1 → ℝ`. -/
theorem coordJacobian_scalarIftBranch_ne_of_ne {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    AdjointSensitivity.coordJacobian (scalarIftBranch c₁) 0 ≠
      AdjointSensitivity.coordJacobian (scalarIftBranch c₂) 0 := by
  have hd : ∀ c : ℝ, HasFDerivAt (fun θ : Fin 1 → ℝ ↦ scalarIftBranch c θ 0)
      ((1 / 2 + c) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) 0 := fun c ↦
    (hasFDerivAt_apply (0 : Fin 1) (0 : Fin 1 → ℝ)).const_mul (1 / 2 + c)
  intro heq
  have h00 := congr_fun (congr_fun heq 0) 0
  rw [AdjointSensitivity.coordJacobian_apply, AdjointSensitivity.coordJacobian_apply,
    (hd c₁).fderiv, (hd c₂).fderiv] at h00
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one] at h00
  exact hc (by linarith)

/-- **Scalar-codomain IFT non-uniqueness on `Fin 2 → ℝ`**: there exist a real-analytic scalar map
`F : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) → ℝ` and an infinite family `xBranch : ℝ → (Fin 1 → ℝ) →
(Fin 2 → ℝ)` of real-analytic branches through `(0, 0)` such that `F (0, 0) = 0`, the partial
derivative `fderiv ℝ (fun x ↦ F (x, 0)) 0` is surjective with nonzero gradient `![1, 1]`, every
`xBranch c` satisfies `F (xBranch c θ, θ) = 0` globally, distinct parameters `c₁ ≠ c₂` have
distinct Jacobians at `0`, and on every pair of open neighborhoods `U` of `0 : Fin 1 → ℝ` and `V`
of `0 : Fin 2 → ℝ` the branches `xBranch 0` and `xBranch 1` disagree inside `V` at some `θ ∈ U`. -/
theorem exists_scalar_ift_nonunique_branches_fin2 :
    ∃ (F : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) → ℝ)
      (xBranch : ℝ → (Fin 1 → ℝ) → (Fin 2 → ℝ)),
      ContDiff ℝ ⊤ F ∧ F (0, 0) = 0 ∧
      Function.Surjective (fderiv ℝ (fun x : Fin 2 → ℝ ↦ F (x, 0)) 0) ∧
      AdjointSensitivity.coordGrad (fun x : Fin 2 → ℝ ↦ F (x, 0)) 0 ≠ 0 ∧
      (∀ c : ℝ, ContDiff ℝ ⊤ (xBranch c) ∧ xBranch c 0 = 0 ∧ ∀ θ, F (xBranch c θ, θ) = 0) ∧
      (∀ ⦃c₁ c₂ : ℝ⦄, c₁ ≠ c₂ →
        AdjointSensitivity.coordJacobian (xBranch c₁) 0 ≠
          AdjointSensitivity.coordJacobian (xBranch c₂) 0) ∧
      (∀ (U : Set (Fin 1 → ℝ)) (V : Set (Fin 2 → ℝ)),
        IsOpen U → (0 : Fin 1 → ℝ) ∈ U → IsOpen V → (0 : Fin 2 → ℝ) ∈ V →
        ∃ θ ∈ U, xBranch 0 θ ∈ V ∧ xBranch 1 θ ∈ V ∧ xBranch 0 θ ≠ xBranch 1 θ) := by
  refine ⟨scalarIftCounterexampleMap, scalarIftBranch, contDiff_scalarIftCounterexampleMap,
    scalarIftCounterexampleMap_zero, surjective_fderiv_slice_scalarIftCounterexampleMap, ?_,
    fun c ↦ ⟨contDiff_scalarIftBranch c, scalarIftBranch_zero c,
      scalarIftCounterexampleMap_branch c⟩,
    fun _ _ hc ↦ coordJacobian_scalarIftBranch_ne_of_ne hc, ?_⟩
  · rw [coordGrad_slice_scalarIftCounterexampleMap]
    intro hzero; have h0 := congr_fun hzero 0; norm_num at h0
  · intro U V hU h0U hV h0V
    let W : Set (Fin 1 → ℝ) := U ∩ (scalarIftBranch 0 ⁻¹' V ∩ scalarIftBranch 1 ⁻¹' V)
    have hW_open : IsOpen W :=
      hU.inter ((hV.preimage (contDiff_scalarIftBranch 0 (n := 1)).continuous).inter
        (hV.preimage (contDiff_scalarIftBranch 1 (n := 1)).continuous))
    have h0W : (0 : Fin 1 → ℝ) ∈ W := by refine ⟨h0U, ?_, ?_⟩ <;> simp [h0V]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
    let θ : Fin 1 → ℝ := fun _ ↦ ε / 2
    have hθW : θ ∈ W := hball <| by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i; simp only [θ, Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    refine ⟨θ, hθW.1, hθW.2.1, hθW.2.2, fun heq ↦ ?_⟩
    have h0 := congr_fun heq 0; simp only [scalarIftBranch_apply_zero, θ] at h0; linarith

end ScalarCodomainDiscrepancy

section ImplicitTaskSensitivity

/-- **Root-finding implicit sensitivity**: for a $C^1$ map `F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)`
satisfying `F x₀ θ₀ = 0` and `(partialJacX F x₀ θ₀).det ≠ 0`, there exist open neighborhoods `U` of
`θ₀` and `V` of `x₀` and a $C^1$ solution map `xStar : (κ → ℝ) → (ι → ℝ)` on `U` uniquely solving
`F x θ = 0` for `x ∈ V` and `θ ∈ U`, with `xStar θ₀ = x₀` and coordinate Jacobian
`-(partialJacX F x₀ θ₀)⁻¹ * partialJacU F x₀ θ₀` at `θ₀`. -/
theorem exists_rootFind_implicitSensitivity
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {θ₀ : κ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (hzero : F x₀ θ₀ = 0)
    (hdet : (AdjointSensitivity.partialJacX F x₀ θ₀).det ≠ 0) :
    ∃ (U : Set (κ → ℝ)) (V : Set (ι → ℝ)) (xStar : (κ → ℝ) → (ι → ℝ)),
      IsOpen U ∧ θ₀ ∈ U ∧ IsOpen V ∧ x₀ ∈ V ∧
      ContDiffOn ℝ 1 xStar U ∧ DifferentiableAt ℝ xStar θ₀ ∧ xStar θ₀ = x₀ ∧
      (∀ θ ∈ U, xStar θ ∈ V ∧ F (xStar θ) θ = 0) ∧
      (∀ θ ∈ U, ∀ x ∈ V, F x θ = 0 → x = xStar θ) ∧
      AdjointSensitivity.coordJacobian xStar θ₀ =
        -((AdjointSensitivity.partialJacX F x₀ θ₀)⁻¹ *
          AdjointSensitivity.partialJacU F x₀ θ₀) := by
  have hJ : IsUnit (AdjointSensitivity.partialJacX F x₀ θ₀) :=
    (AdjointSensitivity.isUnit_partialJacX_iff_det_ne_zero F x₀ θ₀).mpr hdet
  obtain ⟨W, Vprod, xStar, hW_open, hVprod_open, hmemV, _, hθ₀W, hx₀, hcdW, hsolW, huniq⟩ :=
    AdjointSensitivity.exists_implicitStateMap isOpen_univ hF.contDiffOn one_ne_zero
      (Set.mem_univ (x₀, θ₀)) hzero hJ
  obtain ⟨V, U₁, hV_open, hU₁_open, hx₀V, hθ₀U₁, hprod_sub⟩ :=
    isOpen_prod_iff.mp hVprod_open x₀ θ₀ hmemV
  let U : Set (κ → ℝ) := (W ∩ U₁) ∩ xStar ⁻¹' V
  have hU_open : IsOpen U :=
    (hcdW.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage
      (hW_open.inter hU₁_open) hV_open
  have hθ₀U : θ₀ ∈ U := ⟨⟨hθ₀W, hθ₀U₁⟩, by simpa [hx₀] using hx₀V⟩
  have hcdU : ContDiffOn ℝ 1 xStar U := hcdW.mono fun _ hθ ↦ hθ.1.1
  have hdiff_θ₀ : DifferentiableAt ℝ xStar θ₀ :=
    (hcdU.contDiffAt (hU_open.mem_nhds hθ₀U)).differentiableAt one_ne_zero
  have hev : ∀ᶠ θ in 𝓝 θ₀, F (xStar θ) θ = 0 :=
    Filter.Eventually.mono (hU_open.mem_nhds hθ₀U) fun θ hθ ↦ (hsolW θ hθ.1.1).2.1
  have hF_diff : DifferentiableAt ℝ (Function.uncurry F) (xStar θ₀, θ₀) :=
    hF.contDiffAt.differentiableAt one_ne_zero
  have hJ_star : IsUnit (AdjointSensitivity.partialJacX F (xStar θ₀) θ₀) := by rwa [hx₀]
  have hjac : AdjointSensitivity.coordJacobian xStar θ₀ =
      -((AdjointSensitivity.partialJacX F x₀ θ₀)⁻¹ *
        AdjointSensitivity.partialJacU F x₀ θ₀) := by
    rw [AdjointSensitivity.coordJacobian_eq_sensitivityMatrix hev hF_diff hdiff_θ₀ hJ_star, hx₀,
      AdjointSensitivity.sensitivityMatrix_def, Matrix.neg_mul]
  refine ⟨U, V, xStar, hU_open, hθ₀U, hV_open, hx₀V, hcdU, hdiff_θ₀, hx₀,
    fun θ hθ ↦ ⟨hθ.2, (hsolW θ hθ.1.1).2.1⟩,
    fun θ hθ x hx hFx ↦ ((huniq x θ (hprod_sub ⟨hx, hθ.1.2⟩)).mp hFx).2, hjac⟩

/-- Canonical $C^1$ `AdjointSensitivity.ImplicitStateChart` around a regular root `(x₀, θ₀)`
satisfying `F x₀ θ₀ = 0` and `(partialJacX F x₀ θ₀).det ≠ 0`. -/
noncomputable def rootFindImplicitChart
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {θ₀ : κ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (hzero : F x₀ θ₀ = 0)
    (hdet : (AdjointSensitivity.partialJacX F x₀ θ₀).det ≠ 0) :
    AdjointSensitivity.ImplicitStateChart F 1 :=
  AdjointSensitivity.ImplicitStateChart.ofRegularZero isOpen_univ hF.contDiffOn one_ne_zero
    (Set.mem_univ (x₀, θ₀)) hzero
    ((AdjointSensitivity.isUnit_partialJacX_iff_det_ne_zero F x₀ θ₀).mpr hdet)

/-- Specification of `rootFindImplicitChart`: `θ₀` lies in `chart.domain`, `chart.stateMap θ₀ = x₀`,
and `coordJacobian chart.stateMap θ₀ = sensitivityMatrix F x₀ θ₀`. -/
theorem rootFindImplicitChart_spec
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {θ₀ : κ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (hzero : F x₀ θ₀ = 0)
    (hdet : (AdjointSensitivity.partialJacX F x₀ θ₀).det ≠ 0) :
    let chart := rootFindImplicitChart hF hzero hdet
    θ₀ ∈ chart.domain ∧ chart.stateMap θ₀ = x₀ ∧
      AdjointSensitivity.coordJacobian chart.stateMap θ₀ =
        AdjointSensitivity.sensitivityMatrix F x₀ θ₀ := by
  intro chart
  have hJ := (AdjointSensitivity.isUnit_partialJacX_iff_det_ne_zero F x₀ θ₀).mpr hdet
  have hmem : θ₀ ∈ chart.domain := AdjointSensitivity.ImplicitStateChart.mem_domain_ofRegularZero
    isOpen_univ hF.contDiffOn one_ne_zero (Set.mem_univ (x₀, θ₀)) hzero hJ
  have hself : chart.stateMap θ₀ = x₀ :=
    AdjointSensitivity.ImplicitStateChart.stateMap_ofRegularZero_self isOpen_univ
      hF.contDiffOn one_ne_zero (Set.mem_univ (x₀, θ₀)) hzero hJ
  have h1 := AdjointSensitivity.coordJacobian_eq_sensitivityMatrix
    (chart.eventually_eq_zero hmem) (hF.contDiffAt.differentiableAt one_ne_zero)
    (chart.differentiableAt_stateMap hmem one_ne_zero) (chart.isUnit_jacX θ₀ hmem)
  rw [hself] at h1
  exact ⟨hmem, hself, h1⟩

/-- **Fixed-point implicit sensitivity**: for a $C^1$ parametric map
`f : ((ι → ℝ) × (κ → ℝ)) → (ι → ℝ)` with fixed point `f (x₀, θ₀) = x₀` and
`(partialJacX (Function.curry f) x₀ θ₀ - 1).det ≠ 0`, lowering via `paramFixedPointToRootMap f`
yields a $C^1$ fixed-point branch `xStar` with `xStar θ₀ = x₀` and Jacobian
`-(∂_x f - I)⁻¹ ∂_θ f = (I - ∂_x f)⁻¹ ∂_θ f`. -/
theorem exists_fixedPoint_implicitSensitivity
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : ((ι → ℝ) × (κ → ℝ)) → (ι → ℝ)} {x₀ : ι → ℝ} {θ₀ : κ → ℝ}
    (hf : ContDiff ℝ 1 f)
    (hfp : Function.IsFixedPt (fun x ↦ f (x, θ₀)) x₀)
    (hdet : (AdjointSensitivity.partialJacX (Function.curry f) x₀ θ₀ - 1).det ≠ 0) :
    ∃ (U : Set (κ → ℝ)) (V : Set (ι → ℝ)) (xStar : (κ → ℝ) → (ι → ℝ)),
      IsOpen U ∧ θ₀ ∈ U ∧ IsOpen V ∧ x₀ ∈ V ∧
      ContDiffOn ℝ 1 xStar U ∧ DifferentiableAt ℝ xStar θ₀ ∧ xStar θ₀ = x₀ ∧
      (∀ θ ∈ U, xStar θ ∈ V ∧ Function.IsFixedPt (fun x ↦ f (x, θ)) (xStar θ)) ∧
      (∀ θ ∈ U, ∀ x ∈ V, Function.IsFixedPt (fun y ↦ f (y, θ)) x → x = xStar θ) ∧
      AdjointSensitivity.coordJacobian xStar θ₀ =
        -((AdjointSensitivity.partialJacX (Function.curry f) x₀ θ₀ - 1)⁻¹ *
          AdjointSensitivity.partialJacU (Function.curry f) x₀ θ₀) ∧
      AdjointSensitivity.coordJacobian xStar θ₀ =
        (1 - AdjointSensitivity.partialJacX (Function.curry f) x₀ θ₀)⁻¹ *
          AdjointSensitivity.partialJacU (Function.curry f) x₀ θ₀ := by
  let F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ) := Function.curry (paramFixedPointToRootMap f)
  have hF_cd : ContDiff ℝ 1 (Function.uncurry F) := by
    change ContDiff ℝ 1 (paramFixedPointToRootMap f)
    rw [paramFixedPointToRootMap_def]; exact hf.sub contDiff_fst
  have hF_zero : F x₀ θ₀ = 0 := (paramFixedPointToRootMap_eq_zero_iff f x₀ θ₀).mpr hfp
  have hf_diff : DifferentiableAt ℝ f (x₀, θ₀) := hf.contDiffAt.differentiableAt one_ne_zero
  have hfX : DifferentiableAt ℝ (fun y ↦ f (y, θ₀)) x₀ :=
    DifferentiableAt.comp (g := f) (f := fun y ↦ (y, θ₀)) x₀ hf_diff
      (differentiableAt_id.prodMk (differentiableAt_const θ₀))
  have hfU : DifferentiableAt ℝ (fun θ' ↦ f (x₀, θ')) θ₀ :=
    DifferentiableAt.comp (g := f) (f := fun θ' ↦ (x₀, θ')) θ₀ hf_diff
      ((differentiableAt_const x₀).prodMk differentiableAt_id)
  have hJX := partialJacX_curry_paramFixedPointToRootMap hfX
  have hJU := partialJacU_curry_paramFixedPointToRootMap hfU
  obtain ⟨U, V, xStar, hUo, hθ₀U, hVo, hx₀V, hcd, hdiff, hx₀, hsol, huniq, hjac⟩ :=
    exists_rootFind_implicitSensitivity hF_cd hF_zero (by rwa [hJX])
  rw [hJX, hJU] at hjac
  have hinv_neg :
      (1 - AdjointSensitivity.partialJacX (Function.curry f) x₀ θ₀)⁻¹ =
        -((AdjointSensitivity.partialJacX (Function.curry f) x₀ θ₀ - 1)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have hsub : (1 : Matrix ι ι ℝ) - AdjointSensitivity.partialJacX (Function.curry f) x₀ θ₀ =
        -(AdjointSensitivity.partialJacX (Function.curry f) x₀ θ₀ - 1) := by abel
    rw [hsub, neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
  refine ⟨U, V, xStar, hUo, hθ₀U, hVo, hx₀V, hcd, hdiff, hx₀,
    fun θ hθ ↦ ⟨(hsol θ hθ).1,
      (paramFixedPointToRootMap_eq_zero_iff f (xStar θ) θ).mp (hsol θ hθ).2⟩,
    fun θ hθ x hx hfix ↦
      huniq θ hθ x hx ((paramFixedPointToRootMap_eq_zero_iff f x θ).mpr hfix),
    hjac, by rw [hjac, hinv_neg, Matrix.neg_mul]⟩

/-- First-order stationarity for parametric scalar objectives: if `x₀` is a differentiable local
minimiser of `x ↦ f x θ₀`, then `partialGradX f x₀ θ₀ = 0`. -/
theorem partialGradX_eq_zero_of_isLocalMin
    {ι κ : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → ℝ) → (κ → ℝ) → ℝ} {x₀ : ι → ℝ} {θ₀ : κ → ℝ}
    (hmin : IsLocalMin (fun x ↦ f x θ₀) x₀)
    (hdiff : DifferentiableAt ℝ (fun x ↦ f x θ₀) x₀) :
    AdjointSensitivity.partialGradX f x₀ θ₀ = 0 := by
  cases nonempty_fintype ι
  have hzero := hmin.hasFDerivAt_eq_zero hdiff.hasFDerivAt
  ext i
  rw [AdjointSensitivity.partialGradX_apply, hdiff.hasFDerivAt.fderiv, hzero, zero_apply,
    Pi.zero_apply]

/-- Positive definiteness of `partialJacX G x₀ θ₀` implies nonvanishing of its determinant. -/
theorem det_partialJacX_ne_zero_of_posDef
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {G : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {θ₀ : κ → ℝ}
    (hpos : (AdjointSensitivity.partialJacX G x₀ θ₀).PosDef) :
    (AdjointSensitivity.partialJacX G x₀ θ₀).det ≠ 0 :=
  (AdjointSensitivity.isUnit_partialJacX_iff_det_ne_zero G x₀ θ₀).mp hpos.isUnit

/-- If `f : (ι → ℝ) → (κ → ℝ) → ℝ` is jointly $C^2$, then `partialGradX f` is jointly $C^1$. -/
theorem contDiff_one_uncurry_partialGradX_of_contDiff_two
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {f : (ι → ℝ) → (κ → ℝ) → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (AdjointSensitivity.partialGradX f)) := by
  classical
  let ev : ι → (((ι → ℝ) × (κ → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ), (0 : κ → ℝ))
  have heq : Function.uncurry (AdjointSensitivity.partialGradX f) =
      fun p i ↦ ev i (fderiv ℝ (Function.uncurry f) p) := by
    ext p i
    have hdiff : DifferentiableAt ℝ (Function.uncurry f) p :=
      hf.contDiffAt.differentiableAt (by norm_num)
    have hsc := AdjointSensitivity.fderiv_uncurry_scalar hdiff (Pi.single i 1) 0
    simp [ev, Function.uncurry, hsc, dotProduct, Pi.single_apply]
  rw [heq, contDiff_pi]
  exact fun i ↦ (ev i).contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))

/-- **Critical-point implicit sensitivity**: for `f : (ι → ℝ) → (κ → ℝ) → ℝ` whose state gradient
`G := partialGradX f` is jointly $C^1$, vanishes at `(x₀, θ₀)`, and has `(partialJacX G x₀ θ₀).det
≠ 0`, there exist open `U ∋ θ₀` and `V ∋ x₀` and a $C^1$ stationary branch `xStar` satisfying
`coordGrad (fun y ↦ f y θ) (xStar θ) = 0` on `U` and the IFT Jacobian formula at `θ₀`. -/
theorem exists_criticalPoint_implicitSensitivity
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : (ι → ℝ) → (κ → ℝ) → ℝ} {x₀ : ι → ℝ} {θ₀ : κ → ℝ}
    (hG : ContDiff ℝ 1 (Function.uncurry (AdjointSensitivity.partialGradX f)))
    (hcrit : AdjointSensitivity.partialGradX f x₀ θ₀ = 0)
    (hdet : (AdjointSensitivity.partialJacX (AdjointSensitivity.partialGradX f) x₀ θ₀).det ≠ 0) :
    ∃ (U : Set (κ → ℝ)) (V : Set (ι → ℝ)) (xStar : (κ → ℝ) → (ι → ℝ)),
      IsOpen U ∧ θ₀ ∈ U ∧ IsOpen V ∧ x₀ ∈ V ∧
      ContDiffOn ℝ 1 xStar U ∧ DifferentiableAt ℝ xStar θ₀ ∧ xStar θ₀ = x₀ ∧
      (∀ θ ∈ U, xStar θ ∈ V ∧ AdjointSensitivity.coordGrad (fun y ↦ f y θ) (xStar θ) = 0) ∧
      (∀ θ ∈ U, ∀ x ∈ V, AdjointSensitivity.coordGrad (fun y ↦ f y θ) x = 0 → x = xStar θ) ∧
      AdjointSensitivity.coordJacobian xStar θ₀ =
        -((AdjointSensitivity.partialJacX (AdjointSensitivity.partialGradX f) x₀ θ₀)⁻¹ *
          AdjointSensitivity.partialJacU (AdjointSensitivity.partialGradX f) x₀ θ₀) := by
  obtain ⟨U, V, xStar, hUo, hθ₀U, hVo, hx₀V, hcd, hdiff, hx₀, hsol, huniq, hjac⟩ :=
    exists_rootFind_implicitSensitivity hG hcrit hdet
  refine ⟨U, V, xStar, hUo, hθ₀U, hVo, hx₀V, hcd, hdiff, hx₀, ?_, ?_, hjac⟩
  · intro θ hθ; obtain ⟨hxV, h0⟩ := hsol θ hθ; rw [AdjointSensitivity.partialGradX_def] at h0
    exact ⟨hxV, h0⟩
  · intro θ hθ x hx h0; apply huniq θ hθ x hx; rwa [AdjointSensitivity.partialGradX_def]

/-- **Minimiser implicit sensitivity**: if `x₀` is a differentiable local minimiser of
`x ↦ f x θ₀`, `partialGradX f` is jointly $C^1$, and `partialJacX (partialGradX f) x₀ θ₀` is
positive definite, then stationarity and Hessian invertibility hold automatically and yield a $C^1$
critical-point branch `xStar` around `θ₀`. -/
theorem exists_minimiser_implicitSensitivity
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : (ι → ℝ) → (κ → ℝ) → ℝ} {x₀ : ι → ℝ} {θ₀ : κ → ℝ}
    (hmin : IsLocalMin (fun x ↦ f x θ₀) x₀)
    (hf₀ : DifferentiableAt ℝ (fun x ↦ f x θ₀) x₀)
    (hG : ContDiff ℝ 1 (Function.uncurry (AdjointSensitivity.partialGradX f)))
    (hpos : (AdjointSensitivity.partialJacX (AdjointSensitivity.partialGradX f) x₀ θ₀).PosDef) :
    ∃ (U : Set (κ → ℝ)) (V : Set (ι → ℝ)) (xStar : (κ → ℝ) → (ι → ℝ)),
      IsOpen U ∧ θ₀ ∈ U ∧ IsOpen V ∧ x₀ ∈ V ∧
      ContDiffOn ℝ 1 xStar U ∧ DifferentiableAt ℝ xStar θ₀ ∧ xStar θ₀ = x₀ ∧
      (∀ θ ∈ U, xStar θ ∈ V ∧ AdjointSensitivity.coordGrad (fun y ↦ f y θ) (xStar θ) = 0) ∧
      (∀ θ ∈ U, ∀ x ∈ V, AdjointSensitivity.coordGrad (fun y ↦ f y θ) x = 0 → x = xStar θ) ∧
      AdjointSensitivity.coordJacobian xStar θ₀ =
        -((AdjointSensitivity.partialJacX (AdjointSensitivity.partialGradX f) x₀ θ₀)⁻¹ *
          AdjointSensitivity.partialJacU (AdjointSensitivity.partialGradX f) x₀ θ₀) :=
  exists_criticalPoint_implicitSensitivity hG
    (partialGradX_eq_zero_of_isLocalMin hmin hf₀) (det_partialJacX_ne_zero_of_posDef hpos)

/-- Parametric nonlinear least-squares objective `(x, θ) ↦ ∑ k, (r x θ k) ^ 2` defined via
`Optimization.rootToLeastSquaresObj`. -/
noncomputable def paramLeastSquaresObj {ι κ μ : Type*} [Fintype μ]
    (r : (ι → ℝ) → (κ → ℝ) → (μ → ℝ)) (x : ι → ℝ) (θ : κ → ℝ) : ℝ :=
  rootToLeastSquaresObj (fun y ↦ r y θ) x

lemma paramLeastSquaresObj_def {ι κ μ : Type*} [Fintype μ]
    (r : (ι → ℝ) → (κ → ℝ) → (μ → ℝ)) :
    paramLeastSquaresObj r = fun x θ ↦ rootToLeastSquaresObj (fun y ↦ r y θ) x := rfl

@[simp, grind =] lemma paramLeastSquaresObj_apply {ι κ μ : Type*} [Fintype μ]
    (r : (ι → ℝ) → (κ → ℝ) → (μ → ℝ)) (x : ι → ℝ) (θ : κ → ℝ) :
    paramLeastSquaresObj r x θ = rootToLeastSquaresObj (fun y ↦ r y θ) x := rfl

/-- Normal-equation gradient formula `∇_x (∑_k r_k(x, θ)^2) = 2 (∂_x r(x, θ))ᵀ r(x, θ)`. -/
theorem partialGradX_paramLeastSquaresObj {ι κ μ : Type*} [Finite ι] [DecidableEq ι] [Fintype μ]
    {r : (ι → ℝ) → (κ → ℝ) → (μ → ℝ)} {x : ι → ℝ} {θ : κ → ℝ}
    (hr : DifferentiableAt ℝ (fun y ↦ r y θ) x) :
    AdjointSensitivity.partialGradX (paramLeastSquaresObj r) x θ =
      2 • ((AdjointSensitivity.partialJacX r x θ)ᵀ *ᵥ r x θ) := by
  cases nonempty_fintype ι
  have hpi : ∀ k : μ, DifferentiableAt ℝ (fun y ↦ r y θ k) x := differentiableAt_pi.mp hr
  rw [AdjointSensitivity.partialGradX_def, paramLeastSquaresObj_def,
    coordGrad_rootToLeastSquaresObj hpi, AdjointSensitivity.partialJacX_def]

/-- **Nonlinear least-squares implicit sensitivity**: for a jointly $C^2$ residual `r` such that
`x₀` locally minimises `rootToLeastSquaresObj (fun y ↦ r y θ₀)` with nonsingular least-squares
Hessian at `(x₀, θ₀)`, there exists a $C^1$ branch `xStar` satisfying both zero least-squares
gradient and `(partialJacX r (xStar θ) θ)ᵀ *ᵥ r (xStar θ) θ = 0` on `U`, with the IFT Jacobian
formula at `θ₀`. -/
theorem exists_leastSquares_implicitSensitivity
    {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    {r : (ι → ℝ) → (κ → ℝ) → (μ → ℝ)} {x₀ : ι → ℝ} {θ₀ : κ → ℝ}
    (hr : ContDiff ℝ 2 (Function.uncurry r))
    (hmin : IsLocalMin (rootToLeastSquaresObj (fun y ↦ r y θ₀)) x₀)
    (hdet :
      (AdjointSensitivity.partialJacX
        (AdjointSensitivity.partialGradX (paramLeastSquaresObj r)) x₀ θ₀).det ≠ 0) :
    ∃ (U : Set (κ → ℝ)) (V : Set (ι → ℝ)) (xStar : (κ → ℝ) → (ι → ℝ)),
      IsOpen U ∧ θ₀ ∈ U ∧ IsOpen V ∧ x₀ ∈ V ∧
      ContDiffOn ℝ 1 xStar U ∧ DifferentiableAt ℝ xStar θ₀ ∧ xStar θ₀ = x₀ ∧
      (∀ θ ∈ U, xStar θ ∈ V ∧
        AdjointSensitivity.coordGrad (rootToLeastSquaresObj (fun y ↦ r y θ)) (xStar θ) = 0 ∧
        (AdjointSensitivity.partialJacX r (xStar θ) θ)ᵀ *ᵥ r (xStar θ) θ = 0) ∧
      AdjointSensitivity.coordJacobian xStar θ₀ =
        -((AdjointSensitivity.partialJacX
            (AdjointSensitivity.partialGradX (paramLeastSquaresObj r)) x₀ θ₀)⁻¹ *
          AdjointSensitivity.partialJacU
            (AdjointSensitivity.partialGradX (paramLeastSquaresObj r)) x₀ θ₀) := by
  have hls_cd : ContDiff ℝ 2 (Function.uncurry (paramLeastSquaresObj r)) := by
    have heq : Function.uncurry (paramLeastSquaresObj r) =
        fun p : (ι → ℝ) × (κ → ℝ) ↦ ∑ k : μ, (Function.uncurry r p k) ^ 2 := by
      ext p; rw [Function.uncurry, paramLeastSquaresObj_apply, rootToLeastSquaresObj_apply]; rfl
    rw [heq]; exact ContDiff.sum fun k _ ↦ (contDiff_pi.mp hr k).pow 2
  have hG := contDiff_one_uncurry_partialGradX_of_contDiff_two hls_cd
  have hls_diff : DifferentiableAt ℝ (fun x ↦ paramLeastSquaresObj r x θ₀) x₀ :=
    DifferentiableAt.comp (g := Function.uncurry (paramLeastSquaresObj r))
      (f := fun x ↦ (x, θ₀)) x₀ (hls_cd.contDiffAt.differentiableAt (by norm_num))
      (differentiableAt_id.prodMk (differentiableAt_const θ₀))
  obtain ⟨U, V, xStar, hUo, hθ₀U, hVo, hx₀V, hcd, hdiff, hx₀, hsol, _, hjac⟩ :=
    exists_criticalPoint_implicitSensitivity hG
      (partialGradX_eq_zero_of_isLocalMin hmin hls_diff) hdet
  refine ⟨U, V, xStar, hUo, hθ₀U, hVo, hx₀V, hcd, hdiff, hx₀, fun θ hθ ↦ ?_, hjac⟩
  obtain ⟨hxV, hgrad⟩ := hsol θ hθ
  have hr_diff : DifferentiableAt ℝ (fun y ↦ r y θ) (xStar θ) :=
    DifferentiableAt.comp (g := Function.uncurry r) (f := fun y ↦ (y, θ)) (xStar θ)
      (hr.contDiffAt.differentiableAt (by norm_num))
      (differentiableAt_id.prodMk (differentiableAt_const θ))
  have h2 : AdjointSensitivity.coordGrad (rootToLeastSquaresObj (fun y ↦ r y θ)) (xStar θ) = 0 :=
    hgrad
  rw [coordGrad_rootToLeastSquaresObj (differentiableAt_pi.mp hr_diff),
    ← AdjointSensitivity.partialJacX_def] at h2
  exact ⟨hxV, hgrad, (nsmul_eq_zero_iff_right (by norm_num : (2 : ℕ) ≠ 0)).mp h2⟩

end ImplicitTaskSensitivity

section ForwardAndReverseAutodiff

/-- Equivalence between `AdjointSensitivity.IsForwardTangent` and the linear tangent solve
`partialJacX F x₀ θ₀ *ᵥ dx = -(partialJacU F x₀ θ₀ *ᵥ dθ)`. -/
private lemma isForwardTangent_iff_linearSolve
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (θ₀ dθ : κ → ℝ) (dx : ι → ℝ) :
    AdjointSensitivity.IsForwardTangent F x₀ θ₀ dθ dx ↔
      AdjointSensitivity.partialJacX F x₀ θ₀ *ᵥ dx =
        -(AdjointSensitivity.partialJacU F x₀ θ₀ *ᵥ dθ) := by
  rw [AdjointSensitivity.isForwardTangent_iff, add_eq_zero_iff_eq_neg]

/-- **Forward-mode JVP linear-solve characterization**: when `(partialJacX F x₀ θ₀).det ≠ 0`,
`dx = sensitivityMatrix F x₀ θ₀ *ᵥ dθ` iff
`partialJacX F x₀ θ₀ *ᵥ dx = -(partialJacU F x₀ θ₀ *ᵥ dθ)`. -/
theorem jvp_sensitivityMatrix_iff_linearSolve
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {θ₀ : κ → ℝ}
    (hdet : (AdjointSensitivity.partialJacX F x₀ θ₀).det ≠ 0) (dθ : κ → ℝ) (dx : ι → ℝ) :
    dx = AdjointSensitivity.sensitivityMatrix F x₀ θ₀ *ᵥ dθ ↔
      AdjointSensitivity.partialJacX F x₀ θ₀ *ᵥ dx =
        -(AdjointSensitivity.partialJacU F x₀ θ₀ *ᵥ dθ) := by
  have hJ := (AdjointSensitivity.isUnit_partialJacX_iff_det_ne_zero F x₀ θ₀).mpr hdet
  rw [AdjointSensitivity.eq_sensitivityMatrix_mulVec_iff_isForwardTangent hJ,
    isForwardTangent_iff_linearSolve]

/-- Unique solvability of the forward-mode JVP linear system when
`(partialJacX F x₀ θ₀).det ≠ 0`. -/
theorem existsUnique_jvp_linearSolve
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {θ₀ : κ → ℝ}
    (hdet : (AdjointSensitivity.partialJacX F x₀ θ₀).det ≠ 0) (dθ : κ → ℝ) :
    ∃! dx : ι → ℝ,
      AdjointSensitivity.partialJacX F x₀ θ₀ *ᵥ dx =
        -(AdjointSensitivity.partialJacU F x₀ θ₀ *ᵥ dθ) := by
  have hJ := (AdjointSensitivity.isUnit_partialJacX_iff_det_ne_zero F x₀ θ₀).mpr hdet
  simpa only [isForwardTangent_iff_linearSolve] using
    AdjointSensitivity.existsUnique_isForwardTangent hJ dθ

/-- Along any differentiable implicit branch `xStar` solving `F (xStar θ) θ = 0` near `θ₀` with
`xStar θ₀ = x₀` and `(partialJacX F x₀ θ₀).det ≠ 0`, `fderiv ℝ xStar θ₀ dθ` equals
`forwardTangent F x₀ θ₀ dθ`. -/
theorem fderiv_implicitBranch_eq_forwardTangent
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {xStar : (κ → ℝ) → (ι → ℝ)}
    {x₀ : ι → ℝ} {θ₀ dθ : κ → ℝ}
    (hev : ∀ᶠ θ in 𝓝 θ₀, F (xStar θ) θ = 0) (hx₀ : xStar θ₀ = x₀)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x₀, θ₀))
    (hx : DifferentiableAt ℝ xStar θ₀)
    (hdet : (AdjointSensitivity.partialJacX F x₀ θ₀).det ≠ 0) :
    fderiv ℝ xStar θ₀ dθ = AdjointSensitivity.forwardTangent F x₀ θ₀ dθ := by
  have hJ : IsUnit (AdjointSensitivity.partialJacX F (xStar θ₀) θ₀) := by
    rw [hx₀]; exact (AdjointSensitivity.isUnit_partialJacX_iff_det_ne_zero F x₀ θ₀).mpr hdet
  have hF' : DifferentiableAt ℝ (Function.uncurry F) (xStar θ₀, θ₀) := by rwa [hx₀]
  rw [← AdjointSensitivity.coordJacobian_mulVec hx dθ,
    AdjointSensitivity.coordJacobian_eq_sensitivityMatrix hev hF' hx hJ, hx₀,
    AdjointSensitivity.forwardTangent_def]

/-- Unique solvability of the transposed VJP linear system `(partialJacX F x₀ θ₀)ᵀ *ᵥ w = v` when
`(partialJacX F x₀ θ₀).det ≠ 0`. -/
theorem existsUnique_vjp_adjointSolve
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {θ₀ : κ → ℝ}
    (hdet : (AdjointSensitivity.partialJacX F x₀ θ₀).det ≠ 0) (v : ι → ℝ) :
    ∃! w : ι → ℝ, (AdjointSensitivity.partialJacX F x₀ θ₀)ᵀ *ᵥ w = v := by
  have hdetT : IsUnit ((AdjointSensitivity.partialJacX F x₀ θ₀)ᵀ).det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet
  refine ⟨((AdjointSensitivity.partialJacX F x₀ θ₀)ᵀ)⁻¹ *ᵥ v, ?_, fun w hw ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  · calc
      w = (1 : Matrix ι ι ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = (((AdjointSensitivity.partialJacX F x₀ θ₀)ᵀ)⁻¹ *
            (AdjointSensitivity.partialJacX F x₀ θ₀)ᵀ) *ᵥ w := by
          rw [Matrix.nonsing_inv_mul _ hdetT]
      _ = ((AdjointSensitivity.partialJacX F x₀ θ₀)ᵀ)⁻¹ *ᵥ v := by
          rw [← Matrix.mulVec_mulVec, hw]

/-- **Reverse-mode VJP linear-solve characterization (matrix form)**: when
`(partialJacX F x₀ θ₀).det ≠ 0` and `(partialJacX F x₀ θ₀)ᵀ *ᵥ w = v`,
`(sensitivityMatrix F x₀ θ₀)ᵀ *ᵥ v = -((partialJacU F x₀ θ₀)ᵀ *ᵥ w)`. -/
theorem vjp_sensitivityMatrix_eq_neg_transpose_partialJacU
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {x₀ v w : ι → ℝ} {θ₀ : κ → ℝ}
    (hdet : (AdjointSensitivity.partialJacX F x₀ θ₀).det ≠ 0)
    (hw : (AdjointSensitivity.partialJacX F x₀ θ₀)ᵀ *ᵥ w = v) :
    (AdjointSensitivity.sensitivityMatrix F x₀ θ₀)ᵀ *ᵥ v =
      -((AdjointSensitivity.partialJacU F x₀ θ₀)ᵀ *ᵥ w) := by
  have hJ := (AdjointSensitivity.isUnit_partialJacX_iff_det_ne_zero F x₀ θ₀).mpr hdet
  have hmul : (AdjointSensitivity.sensitivityMatrix F x₀ θ₀)ᵀ *
      (AdjointSensitivity.partialJacX F x₀ θ₀)ᵀ = -(AdjointSensitivity.partialJacU F x₀ θ₀)ᵀ := by
    rw [← Matrix.transpose_mul, AdjointSensitivity.partialJacX_mul_sensitivityMatrix hJ,
      Matrix.transpose_neg]
  rw [← hw, Matrix.mulVec_mulVec, hmul, Matrix.neg_mulVec]

/-- **Reverse-mode VJP along an implicit branch** via
`AdjointSensitivity.transpose_coordJacobian_reduced_mulVec`: if `F (xStar θ) θ = 0` near `θ₀`,
`xStar θ₀ = x₀`, and `(partialJacX F x₀ θ₀)ᵀ *ᵥ w = v`, then
`(coordJacobian xStar θ₀)ᵀ *ᵥ v = -((partialJacU F x₀ θ₀)ᵀ *ᵥ w)`. -/
theorem vjp_implicitBranch_of_adjointSolve
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
    {F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)} {xStar : (κ → ℝ) → (ι → ℝ)}
    {x₀ v w : ι → ℝ} {θ₀ : κ → ℝ}
    (hev : ∀ᶠ θ in 𝓝 θ₀, F (xStar θ) θ = 0) (hx₀ : xStar θ₀ = x₀)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x₀, θ₀))
    (hx : DifferentiableAt ℝ xStar θ₀)
    (hw : (AdjointSensitivity.partialJacX F x₀ θ₀)ᵀ *ᵥ w = v) :
    (AdjointSensitivity.coordJacobian xStar θ₀)ᵀ *ᵥ v =
      -((AdjointSensitivity.partialJacU F x₀ θ₀)ᵀ *ᵥ w) := by
  cases nonempty_fintype κ
  let r : (ι → ℝ) → (κ → ℝ) → (ι → ℝ) := fun x _ ↦ x
  have hr : DifferentiableAt ℝ (Function.uncurry r) (xStar θ₀, θ₀) := differentiableAt_fst
  have hF' : DifferentiableAt ℝ (Function.uncurry F) (xStar θ₀, θ₀) := by rwa [hx₀]
  have hr_jacX : AdjointSensitivity.partialJacX r x₀ θ₀ = 1 := by
    have hid : HasFDerivAt (fun x' : ι → ℝ ↦ r x' θ₀) (ContinuousLinearMap.id ℝ (ι → ℝ)) x₀ :=
      hasFDerivAt_id x₀
    ext i j
    rw [AdjointSensitivity.partialJacX_def,
      AdjointSensitivity.coordJacobian_apply_eq_fderiv hid.differentiableAt, hid.fderiv,
      ContinuousLinearMap.id_apply]
    simp [Matrix.one_apply, Pi.single_apply]
  have hξ : (AdjointSensitivity.partialJacX F (xStar θ₀) θ₀)ᵀ *ᵥ (-w) =
      -(AdjointSensitivity.partialJacX r (xStar θ₀) θ₀)ᵀ *ᵥ v := by
    rw [hx₀, Matrix.mulVec_neg, hw, hr_jacX, Matrix.transpose_one, Matrix.neg_mulVec,
      Matrix.one_mulVec]
  have hred := AdjointSensitivity.transpose_coordJacobian_reduced_mulVec hev hr hF' hx hξ
  have hgradU : AdjointSensitivity.partialGradU (fun x' _ ↦ r x' θ₀ ⬝ᵥ v) (xStar θ₀) θ₀ = 0 := by
    rw [AdjointSensitivity.partialGradU_def]
    exact AdjointSensitivity.coordGrad_const (xStar θ₀ ⬝ᵥ v) θ₀
  change (AdjointSensitivity.coordJacobian (fun θ' ↦ r (xStar θ') θ') θ₀)ᵀ *ᵥ v = _
  rw [hred, hgradU, zero_add, hx₀, Matrix.mulVec_neg]

/-- **Backpropagation of a scalar loss `L : (ι → ℝ) → ℝ` through an implicit branch** via
`AdjointSensitivity.IsFirstOrderAdjoint`: if `(partialJacX F x₀ θ₀)ᵀ *ᵥ w = coordGrad L x₀`, then
`-w` satisfies `IsFirstOrderAdjoint` and
`coordGrad (L ∘ xStar) θ₀ = -((partialJacU F x₀ θ₀)ᵀ *ᵥ w)`. -/
theorem coordGrad_comp_implicitBranch_of_adjointSolve
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
    {L : (ι → ℝ) → ℝ} {F : (ι → ℝ) → (κ → ℝ) → (ι → ℝ)}
    {xStar : (κ → ℝ) → (ι → ℝ)} {x₀ w : ι → ℝ} {θ₀ : κ → ℝ}
    (hev : ∀ᶠ θ in 𝓝 θ₀, F (xStar θ) θ = 0) (hx₀ : xStar θ₀ = x₀)
    (hL : DifferentiableAt ℝ L x₀)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x₀, θ₀))
    (hx : DifferentiableAt ℝ xStar θ₀)
    (hw : (AdjointSensitivity.partialJacX F x₀ θ₀)ᵀ *ᵥ w = AdjointSensitivity.coordGrad L x₀) :
    AdjointSensitivity.IsFirstOrderAdjoint (fun x (_ : κ → ℝ) ↦ L x) F x₀ θ₀ (-w) ∧
      AdjointSensitivity.coordGrad (L ∘ xStar) θ₀ =
        -((AdjointSensitivity.partialJacU F x₀ θ₀)ᵀ *ᵥ w) := by
  cases nonempty_fintype κ
  let c : (ι → ℝ) → (κ → ℝ) → ℝ := fun x _ ↦ L x
  have hadj₀ : AdjointSensitivity.IsFirstOrderAdjoint c F x₀ θ₀ (-w) := by
    rw [AdjointSensitivity.isFirstOrderAdjoint_iff, Matrix.mulVec_neg, hw,
      AdjointSensitivity.partialGradX_def]
  refine ⟨hadj₀, ?_⟩
  have hadj : AdjointSensitivity.IsFirstOrderAdjoint c F (xStar θ₀) θ₀ (-w) := by rwa [hx₀]
  have hL' : DifferentiableAt ℝ L (xStar θ₀) := by rwa [hx₀]
  have hc : DifferentiableAt ℝ (Function.uncurry c) (xStar θ₀, θ₀) :=
    hL'.comp (xStar θ₀, θ₀) differentiableAt_fst
  have hF' : DifferentiableAt ℝ (Function.uncurry F) (xStar θ₀, θ₀) := by rwa [hx₀]
  have hred := AdjointSensitivity.coordGrad_reduced_of_isFirstOrderAdjoint hev hc hF' hx hadj
  have hcU : AdjointSensitivity.partialGradU c (xStar θ₀) θ₀ = 0 := by
    rw [AdjointSensitivity.partialGradU_def]; exact AdjointSensitivity.coordGrad_const _ θ₀
  change AdjointSensitivity.coordGrad (fun θ' ↦ c (xStar θ') θ') θ₀ = _
  rw [hred, hcU, zero_add, hx₀, Matrix.mulVec_neg]

/-- Coupled nonlinear root-finding map `![2 * x 0 + x 1 + x 0 ^ 2 - θ 0, x 0 + 2 * x 1 - θ 1]` on
`Fin 2 → ℝ` with nonsingular state Jacobian of determinant `3` at `(0, 0)`. -/
def coupledNonlinearRootFin2 (x θ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * x 0 + x 1 + x 0 ^ 2 - θ 0, x 0 + 2 * x 1 - θ 1]

lemma coupledNonlinearRootFin2_def (x θ : Fin 2 → ℝ) :
    coupledNonlinearRootFin2 x θ = ![2 * x 0 + x 1 + x 0 ^ 2 - θ 0, x 0 + 2 * x 1 - θ 1] := rfl

@[simp, grind =] lemma coupledNonlinearRootFin2_apply_zero (x θ : Fin 2 → ℝ) :
    coupledNonlinearRootFin2 x θ 0 = 2 * x 0 + x 1 + x 0 ^ 2 - θ 0 := rfl

@[simp, grind =] lemma coupledNonlinearRootFin2_apply_one (x θ : Fin 2 → ℝ) :
    coupledNonlinearRootFin2 x θ 1 = x 0 + 2 * x 1 - θ 1 := rfl

/-- Non-vacuity witness on `Fin 2 → ℝ`: `coupledNonlinearRootFin2` simultaneously satisfies all
hypotheses of `exists_rootFind_implicitSensitivity` at `(0, 0)` with `(partialJacX F 0 0).det = 3`,
nontrivial forward JVP, and nontrivial reverse VJP. -/
theorem exists_coupledNonlinear_ift_jvp_vjp_fin2 :
    ContDiff ℝ 1 (Function.uncurry coupledNonlinearRootFin2) ∧
    coupledNonlinearRootFin2 0 0 = 0 ∧
    (AdjointSensitivity.partialJacX coupledNonlinearRootFin2 0 0).det = 3 ∧
    (∃ (U V : Set (Fin 2 → ℝ)) (xStar : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsOpen U ∧ (0 : Fin 2 → ℝ) ∈ U ∧ IsOpen V ∧ (0 : Fin 2 → ℝ) ∈ V ∧
      ContDiffOn ℝ 1 xStar U ∧ xStar 0 = 0 ∧
      (∀ θ ∈ U, xStar θ ∈ V ∧ coupledNonlinearRootFin2 (xStar θ) θ = 0) ∧
      fderiv ℝ xStar 0 ![3, 0] = ![2, -1] ∧
      (AdjointSensitivity.coordJacobian xStar 0)ᵀ *ᵥ ![3, 0] = ![2, -1]) := by
  have hcd : ContDiff ℝ 1 (Function.uncurry coupledNonlinearRootFin2) := by
    have hfst : ContDiff ℝ 1 (Prod.fst : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) := contDiff_fst
    have hsnd : ContDiff ℝ 1 (Prod.snd : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) := contDiff_snd
    rw [contDiff_pi]
    exact Fin.forall_fin_two.mpr
      ⟨((((contDiff_const (c := (2 : ℝ))).mul (contDiff_pi.mp hfst 0)).add
          (contDiff_pi.mp hfst 1)).add ((contDiff_pi.mp hfst 0).pow 2)).sub
          (contDiff_pi.mp hsnd 0),
        ((contDiff_pi.mp hfst 0).add
          ((contDiff_const (c := (2 : ℝ))).mul (contDiff_pi.mp hfst 1))).sub
          (contDiff_pi.mp hsnd 1)⟩
  have hzero : coupledNonlinearRootFin2 0 0 = 0 := by
    ext i; revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp
  have hdX0 : ∀ z : Fin 2 → ℝ,
      HasFDerivAt (fun x : Fin 2 → ℝ ↦ coupledNonlinearRootFin2 x 0 0)
        (((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) +
          (z 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            z 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) - 0) z := by
    intro z
    have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) z
    have hp1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z
    have hfn : (fun x : Fin 2 → ℝ ↦ coupledNonlinearRootFin2 x 0 0) =
        fun x ↦ (2 * x 0 + x 1 + x 0 * x 0) - (0 : Fin 2 → ℝ) 0 := by
      ext x; rw [coupledNonlinearRootFin2_apply_zero, sq]
    rw [hfn]
    exact (((hp0.const_mul (2 : ℝ)).fun_add hp1).fun_add (hp0.fun_mul hp0)).fun_sub
      (hasFDerivAt_const ((0 : Fin 2 → ℝ) 0) z)
  have hdX1 : ∀ z : Fin 2 → ℝ,
      HasFDerivAt (fun x : Fin 2 → ℝ ↦ coupledNonlinearRootFin2 x 0 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) - 0) z := by
    intro z
    exact (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) z).fun_add
      ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z).const_mul (2 : ℝ))).fun_sub
      (hasFDerivAt_const ((0 : Fin 2 → ℝ) 1) z))
  have hJX_apply : ∀ i j : Fin 2,
      AdjointSensitivity.partialJacX coupledNonlinearRootFin2 0 0 i j =
        if i = j then 2 else 1 := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [AdjointSensitivity.partialJacX_apply, (hdX0 0).fderiv]; simp
    · rw [AdjointSensitivity.partialJacX_apply, (hdX0 0).fderiv]; simp
    · rw [AdjointSensitivity.partialJacX_apply, (hdX1 0).fderiv]; simp
    · rw [AdjointSensitivity.partialJacX_apply, (hdX1 0).fderiv]; simp
  have hdet : (AdjointSensitivity.partialJacX coupledNonlinearRootFin2 0 0).det = 3 := by
    rw [Matrix.det_fin_two]; simp only [hJX_apply]; norm_num
  have hJU : AdjointSensitivity.partialJacU coupledNonlinearRootFin2 0 0 = -1 := by
    have hdU0 : ∀ w : Fin 2 → ℝ,
        HasFDerivAt (fun θ : Fin 2 → ℝ ↦ coupledNonlinearRootFin2 0 θ 0)
          (0 - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) w := fun w ↦ by
      have hfn : (fun θ : Fin 2 → ℝ ↦ coupledNonlinearRootFin2 0 θ 0) = fun θ ↦ 0 - θ 0 := by
        ext θ; simp
      rw [hfn]
      exact (hasFDerivAt_const (0 : ℝ) w).fun_sub (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) w)
    have hdU1 : ∀ w : Fin 2 → ℝ,
        HasFDerivAt (fun θ : Fin 2 → ℝ ↦ coupledNonlinearRootFin2 0 θ 1)
          (0 - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) w := fun w ↦ by
      have hfn : (fun θ : Fin 2 → ℝ ↦ coupledNonlinearRootFin2 0 θ 1) = fun θ ↦ 0 - θ 1 := by
        ext θ; simp
      rw [hfn]
      exact (hasFDerivAt_const (0 : ℝ) w).fun_sub (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) w)
    ext i j; revert i j
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [AdjointSensitivity.partialJacU_apply, (hdU0 0).fderiv]; simp
    · rw [AdjointSensitivity.partialJacU_apply, (hdU0 0).fderiv]; simp
    · rw [AdjointSensitivity.partialJacU_apply, (hdU1 0).fderiv]; simp
    · rw [AdjointSensitivity.partialJacU_apply, (hdU1 0).fderiv]; simp
  have hdet_ne : (AdjointSensitivity.partialJacX coupledNonlinearRootFin2 0 0).det ≠ 0 := by
    rw [hdet]; norm_num
  obtain ⟨U, V, xStar, hUo, h0U, hVo, h0V, hcdU, hdiff0, hx0, hsol, _, _⟩ :=
    exists_rootFind_implicitSensitivity hcd hzero hdet_ne
  have hev : ∀ᶠ θ in 𝓝 (0 : Fin 2 → ℝ), coupledNonlinearRootFin2 (xStar θ) θ = 0 :=
    Filter.Eventually.mono (hUo.mem_nhds h0U) fun θ hθ ↦ (hsol θ hθ).2
  have hF_diff : DifferentiableAt ℝ (Function.uncurry coupledNonlinearRootFin2) (0, 0) :=
    hcd.contDiffAt.differentiableAt one_ne_zero
  have hlin : AdjointSensitivity.partialJacX coupledNonlinearRootFin2 0 0 *ᵥ ![2, -1] =
      -(AdjointSensitivity.partialJacU coupledNonlinearRootFin2 0 0 *ᵥ ![3, 0]) := by
    rw [hJU, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]; ext i; revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hJX_apply]; norm_num
  have hjvp : fderiv ℝ xStar 0 ![3, 0] = ![2, -1] := by
    rw [fderiv_implicitBranch_eq_forwardTangent hev hx0 hF_diff hdiff0 hdet_ne,
      AdjointSensitivity.forwardTangent_def]
    exact ((jvp_sensitivityMatrix_iff_linearSolve hdet_ne ![3, 0] ![2, -1]).mpr hlin).symm
  have hadj : (AdjointSensitivity.partialJacX coupledNonlinearRootFin2 0 0)ᵀ *ᵥ ![2, -1] =
      ![3, 0] := by
    ext i; revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, hJX_apply]
      norm_num
  have hvjp : (AdjointSensitivity.coordJacobian xStar 0)ᵀ *ᵥ ![3, 0] = ![2, -1] := by
    rw [vjp_implicitBranch_of_adjointSolve hev hx0 hF_diff hdiff0 hadj, hJU, Matrix.transpose_neg,
      Matrix.transpose_one, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
  exact ⟨hcd, hzero, hdet, U, V, xStar, hUo, h0U, hVo, h0V, hcdU, hx0, hsol, hjvp, hvjp⟩

end ForwardAndReverseAutodiff

/-! ### 2. Unrolled Iterative Differentiation & Checkpointing -/

section UnrolledPropagation

/-- Parametric unrolled solver trajectory `k ↦ x_k(θ)` starting from `x₀` under step operators
`Φ : ℕ → E → P → E`. -/
def unrolledIter {E P : Type*} (Φ : ℕ → E → P → E) (x₀ : E) (θ : P) : ℕ → E
  | 0 => x₀
  | k + 1 => Φ k (unrolledIter Φ x₀ θ k) θ

lemma unrolledIter_def {E P : Type*} (Φ : ℕ → E → P → E) (x₀ : E) (θ : P) (k : ℕ) :
    unrolledIter Φ x₀ θ k = Nat.rec x₀ (fun n x ↦ Φ n x θ) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congr_arg (fun x ↦ Φ k x θ) ih

@[simp, grind =] theorem unrolledIter_zero {E P : Type*} (Φ : ℕ → E → P → E) (x₀ : E) (θ : P) :
    unrolledIter Φ x₀ θ 0 = x₀ := rfl

@[simp, grind =] theorem unrolledIter_succ {E P : Type*} (Φ : ℕ → E → P → E) (x₀ : E) (θ : P)
    (k : ℕ) :
    unrolledIter Φ x₀ θ (k + 1) = Φ k (unrolledIter Φ x₀ θ k) θ := rfl

/-- For a stationary step operator `step : E → P → E`, `unrolledIter (fun _ ↦ step) x₀ θ k`
coincides with the `k`-fold iterate `(fun x ↦ step x θ)^[k] x₀`. -/
theorem unrolledIter_const_eq_iterate {E P : Type*} (step : E → P → E) (x₀ : E) (θ : P) (k : ℕ) :
    unrolledIter (fun _ ↦ step) x₀ θ k = (fun x ↦ step x θ)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [unrolledIter_succ, Function.iterate_succ_apply', ih]

/-- Segment propagator advancing a solver state `x` across `m` iterations `[s, s + m)` starting at
step index `s`. -/
def unrolledSegment {E P : Type*} (Φ : ℕ → E → P → E) (θ : P) (s : ℕ) : ℕ → E → E
  | 0, x => x
  | m + 1, x => Φ (s + m) (unrolledSegment Φ θ s m x) θ

lemma unrolledSegment_def {E P : Type*} (Φ : ℕ → E → P → E) (θ : P) (s m : ℕ) (x : E) :
    unrolledSegment Φ θ s m x = Nat.rec x (fun n y ↦ Φ (s + n) y θ) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congr_arg (fun y ↦ Φ (s + m) y θ) ih

@[simp, grind =] theorem unrolledSegment_zero {E P : Type*} (Φ : ℕ → E → P → E) (θ : P) (s : ℕ)
    (x : E) :
    unrolledSegment Φ θ s 0 x = x := rfl

@[simp, grind =] theorem unrolledSegment_succ {E P : Type*} (Φ : ℕ → E → P → E) (θ : P) (s m : ℕ)
    (x : E) :
    unrolledSegment Φ θ s (m + 1) x = Φ (s + m) (unrolledSegment Φ θ s m x) θ := rfl

/-- Propagating `m` steps from step `0` starting at `x₀` reproduces `unrolledIter Φ x₀ θ m`. -/
theorem unrolledSegment_zero_start {E P : Type*} (Φ : ℕ → E → P → E) (x₀ : E) (θ : P) (m : ℕ) :
    unrolledSegment Φ θ 0 m x₀ = unrolledIter Φ x₀ θ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ih]

/-- Semigroup splitting law for `unrolledSegment`: advancing `m₁ + m₂` steps from `s` equals
advancing `m₁` steps from `s` followed by `m₂` steps from `s + m₁`. -/
theorem unrolledSegment_add {E P : Type*} (Φ : ℕ → E → P → E) (θ : P) (s m₁ m₂ : ℕ) (x : E) :
    unrolledSegment Φ θ s (m₁ + m₂) x =
      unrolledSegment Φ θ (s + m₁) m₂ (unrolledSegment Φ θ s m₁ x) := by
  induction m₂ with
  | zero => rfl
  | succ m₂ ih =>
    rw [Nat.add_succ, unrolledSegment_succ, unrolledSegment_succ, ih, Nat.add_assoc]

/-- Propagating `m` steps from `unrolledIter Φ x₀ θ s` at step `s` yields
`unrolledIter Φ x₀ θ (s + m)`. -/
theorem unrolledSegment_unrolledIter {E P : Type*} (Φ : ℕ → E → P → E) (x₀ : E) (θ : P)
    (s m : ℕ) :
    unrolledSegment Φ θ s m (unrolledIter Φ x₀ θ s) = unrolledIter Φ x₀ θ (s + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [unrolledSegment_succ, ih, Nat.add_succ, unrolledIter_succ]

end UnrolledPropagation

section UnrolledDifferentiability

/-- **Differentiability of unrolled solver iterations without IFT assumptions**: if for every step
`k < K` the update `Function.uncurry (Φ k)` is differentiable over `ℝ` at
`(unrolledIter Φ x₀ θ k, θ)`, then `θ' ↦ unrolledIter Φ x₀ θ' K` is differentiable at `θ`. -/
theorem differentiableAt_unrolledIter {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : ℕ → E → P → E} {x₀ : E} {θ : P} {K : ℕ}
    (hΦ : ∀ k < K, DifferentiableAt ℝ (Function.uncurry (Φ k)) (unrolledIter Φ x₀ θ k, θ)) :
    DifferentiableAt ℝ (fun θ' ↦ unrolledIter Φ x₀ θ' K) θ := by
  induction K with
  | zero => exact differentiableAt_const x₀
  | succ K ih =>
    exact DifferentiableAt.comp (g := Function.uncurry (Φ K))
      (f := fun θ' ↦ (unrolledIter Φ x₀ θ' K, θ')) θ (hΦ K (Nat.lt_succ_self K))
      ((ih fun k hk ↦ hΦ k (Nat.lt_succ_of_lt hk)).prodMk differentiableAt_id)

/-- Smoothness (`ContDiff ℝ n`) of `θ ↦ unrolledIter Φ x₀ θ K` whenever each step `k < K` is
jointly `ContDiff ℝ n`. -/
theorem contDiff_unrolledIter {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : ℕ → E → P → E} {x₀ : E} {K : ℕ} {n : ℕ∞ω}
    (hΦ : ∀ k < K, ContDiff ℝ n (Function.uncurry (Φ k))) :
    ContDiff ℝ n (fun θ ↦ unrolledIter Φ x₀ θ K) := by
  induction K with
  | zero => exact contDiff_const
  | succ K ih =>
    exact (hΦ K (Nat.lt_succ_self K)).comp
      ((ih fun k hk ↦ hΦ k (Nat.lt_succ_of_lt hk)).prodMk contDiff_id)

/-- Stepwise Fréchet chain rule for naive unrolled differentiation at iteration `k`. -/
theorem fderiv_unrolledIter_succ {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : ℕ → E → P → E} {x₀ : E} {θ : P} {k : ℕ}
    (hstep : DifferentiableAt ℝ (Function.uncurry (Φ k)) (unrolledIter Φ x₀ θ k, θ))
    (hprev : DifferentiableAt ℝ (fun θ' ↦ unrolledIter Φ x₀ θ' k) θ) :
    fderiv ℝ (fun θ' ↦ unrolledIter Φ x₀ θ' (k + 1)) θ =
      (fderiv ℝ (Function.uncurry (Φ k)) (unrolledIter Φ x₀ θ k, θ)).comp
        ((fderiv ℝ (fun θ' ↦ unrolledIter Φ x₀ θ' k) θ).prod (ContinuousLinearMap.id ℝ P)) :=
  (HasFDerivAt.comp (g := Function.uncurry (Φ k))
    (f := fun θ' ↦ (unrolledIter Φ x₀ θ' k, θ')) θ
    hstep.hasFDerivAt (hprev.hasFDerivAt.prodMk (hasFDerivAt_id θ))).fderiv

/-- Smooth parametric map `![θ 0 + (x 0 - θ 0) / (1 + (x 0 - θ 0) ^ 2), (1 / 2) * (x 1 + θ 1)]`
on `Fin 2 → ℝ` whose unique fixed point `x = θ` violates the IFT determinant condition everywhere,
yet whose unrolled fixed-point iterations are real-analytic and globally convergent. -/
noncomputable def degenerateFixedPointMap (xp : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  ![xp.2 0 + (xp.1 0 - xp.2 0) / (1 + (xp.1 0 - xp.2 0) ^ 2),
    (1 / 2 : ℝ) * (xp.1 1 + xp.2 1)]

lemma degenerateFixedPointMap_def (xp : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    degenerateFixedPointMap xp =
      ![xp.2 0 + (xp.1 0 - xp.2 0) / (1 + (xp.1 0 - xp.2 0) ^ 2),
        (1 / 2 : ℝ) * (xp.1 1 + xp.2 1)] := rfl

@[simp, grind =] lemma degenerateFixedPointMap_apply_zero (xp : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    degenerateFixedPointMap xp 0 = xp.2 0 + (xp.1 0 - xp.2 0) / (1 + (xp.1 0 - xp.2 0) ^ 2) :=
  rfl

@[simp, grind =] lemma degenerateFixedPointMap_apply_one (xp : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    degenerateFixedPointMap xp 1 = (1 / 2 : ℝ) * (xp.1 1 + xp.2 1) := rfl

/-- `degenerateFixedPointMap` is `ContDiff ℝ n` of arbitrary smoothness `n : ℕ∞ω`. -/
theorem contDiff_degenerateFixedPointMap {n : ℕ∞ω} : ContDiff ℝ n degenerateFixedPointMap := by
  rw [contDiff_pi]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have hdiff : ContDiff ℝ n (fun xp : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ xp.1 0 - xp.2 0) :=
      (contDiff_pi.mp contDiff_fst 0).sub (contDiff_pi.mp contDiff_snd 0)
    exact (contDiff_pi.mp contDiff_snd 0).add
      (hdiff.div ((contDiff_const (c := (1 : ℝ))).add (hdiff.pow 2)) fun _ ↦ by positivity)
  · exact (contDiff_const (c := (1 / 2 : ℝ))).mul
      ((contDiff_pi.mp contDiff_fst 1).add (contDiff_pi.mp contDiff_snd 1))

/-- For every `θ : Fin 2 → ℝ`, `θ` is the unique fixed point of
`x ↦ degenerateFixedPointMap (x, θ)`. -/
theorem isFixedPt_degenerateFixedPointMap_iff (x θ : Fin 2 → ℝ) :
    Function.IsFixedPt (fun y ↦ degenerateFixedPointMap (y, θ)) x ↔ x = θ := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have h0 : degenerateFixedPointMap (x, θ) 0 = x 0 := congr_fun h 0
    have h1 : degenerateFixedPointMap (x, θ) 1 = x 1 := congr_fun h 1
    rw [degenerateFixedPointMap_apply_zero] at h0
    rw [degenerateFixedPointMap_apply_one] at h1
    have hpos : (0 : ℝ) < 1 + (x 0 - θ 0) ^ 2 := by positivity
    have hmul : x 0 - θ 0 = (x 0 - θ 0) * (1 + (x 0 - θ 0) ^ 2) :=
      (div_eq_iff hpos.ne').mp (by linarith)
    have hcube : (x 0 - θ 0) ^ 3 = 0 := by linarith
    ext i; revert i
    exact Fin.forall_fin_two.mpr
      ⟨sub_eq_zero.mp (pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp hcube), by linarith⟩
  · subst hx; change degenerateFixedPointMap (x, x) = x
    ext i; revert i; exact Fin.forall_fin_two.mpr ⟨by simp, by simp; ring⟩

/-- At every fixed point `(θ, θ)`, the IFT state Jacobian determinant of `degenerateFixedPointMap`
vanishes (`det = 0`), violating assumption `(partialJacX F θ θ).det ≠ 0`. -/
theorem det_partialJacX_degenerateFixedPointMap_eq_zero (θ : Fin 2 → ℝ) :
    (AdjointSensitivity.partialJacX
      (Function.curry (paramFixedPointToRootMap degenerateFixedPointMap)) θ θ).det = 0 := by
  let g₁ : (Fin 2 → ℝ) → ℝ := fun z ↦ -((z 0 - θ 0) * (z 0 - θ 0))
  let g₂ : (Fin 2 → ℝ) → ℝ := fun z ↦ degenerateFixedPointMap (z, θ) 0 - θ 0
  have hp : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0 - θ 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) θ := by
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) θ).fun_sub (hasFDerivAt_const (θ 0) θ)
  have hg₁ : HasFDerivAt g₁ (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) θ := by
    simpa [g₁] using (hp.fun_mul hp).fun_neg
  have hg₂_diff : DifferentiableAt ℝ g₂ θ := by
    have hcd : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ degenerateFixedPointMap (z, θ) 0) :=
      (contDiff_pi.mp (contDiff_degenerateFixedPointMap (n := 1)) 0).comp
        (contDiff_id.prodMk contDiff_const)
    exact (hcd.contDiffAt.differentiableAt one_ne_zero).sub (differentiableAt_const (θ 0))
  have hd0 : HasFDerivAt
      (fun z : Fin 2 → ℝ ↦ paramFixedPointToRootMap degenerateFixedPointMap (z, θ) 0)
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) θ := by
    have hmul : HasFDerivAt (fun z ↦ g₁ z * g₂ z) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) θ := by
      simpa [g₁, g₂] using hg₁.fun_mul hg₂_diff.hasFDerivAt
    have hfn : (fun z : Fin 2 → ℝ ↦ paramFixedPointToRootMap degenerateFixedPointMap (z, θ) 0) =
        fun z ↦ g₁ z * g₂ z := by
      ext z
      have hpos : (1 : ℝ) + (z 0 - θ 0) ^ 2 ≠ 0 := by positivity
      rw [paramFixedPointToRootMap_pi_apply, degenerateFixedPointMap_apply_zero]
      dsimp only [g₁, g₂]; rw [degenerateFixedPointMap_apply_zero]
      field_simp [hpos]; ring
    rwa [hfn]
  rw [Matrix.det_fin_two, AdjointSensitivity.partialJacX_apply,
    AdjointSensitivity.partialJacX_apply (i := 0) (j := 1)]
  change (fderiv ℝ (fun x' ↦ paramFixedPointToRootMap degenerateFixedPointMap (x', θ) 0) θ
      (Pi.single 0 1)) * _ -
    (fderiv ℝ (fun x' ↦ paramFixedPointToRootMap degenerateFixedPointMap (x', θ) 0) θ
      (Pi.single 1 1)) * _ = 0
  rw [hd0.fderiv]; simp

/-- From every initial state `x₀ : Fin 2 → ℝ` and parameter `θ : Fin 2 → ℝ`, unrolled fixed-point
iteration of `degenerateFixedPointMap` converges to `θ` as `K → ∞`. -/
theorem tendsto_unrolledIter_degenerateFixedPointMap (x₀ θ : Fin 2 → ℝ) :
    Tendsto (fun K ↦ unrolledIter (fun _ x θ' ↦ degenerateFixedPointMap (x, θ')) x₀ θ K)
      atTop (𝓝 θ) := by
  let xSeq : ℕ → Fin 2 → ℝ :=
    fun K ↦ unrolledIter (fun _ x θ' ↦ degenerateFixedPointMap (x, θ')) x₀ θ K
  rw [tendsto_pi_nhds]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · let a : ℕ → ℝ := fun k ↦ |xSeq k 0 - θ 0|
    have ha_step : ∀ k : ℕ, a (k + 1) = a k / (1 + (a k) ^ 2) := fun k ↦ by
      have hpos : (0 : ℝ) < 1 + (xSeq k 0 - θ 0) ^ 2 := by positivity
      have hsub : xSeq (k + 1) 0 - θ 0 = (xSeq k 0 - θ 0) / (1 + (xSeq k 0 - θ 0) ^ 2) := by
        simp [xSeq, degenerateFixedPointMap_apply_zero]
      simp only [a, hsub, abs_div, abs_of_pos hpos, sq_abs]
    have ha_anti : Antitone a := antitone_nat_of_succ_le fun k ↦ by
      rw [ha_step k]; exact div_le_self (abs_nonneg _) (by linarith [sq_nonneg (a k)])
    let L : ℝ := ⨅ k, a k
    have hL_tendsto : Tendsto a atTop (𝓝 L) :=
      tendsto_atTop_ciInf ha_anti ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩
    have hL_rhs : Tendsto (fun k ↦ a k / (1 + a k ^ 2)) atTop (𝓝 (L / (1 + L ^ 2))) :=
      hL_tendsto.div (tendsto_const_nhds.add (hL_tendsto.pow 2)) (by positivity)
    have hL_eq : L = L / (1 + L ^ 2) :=
      tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hL_tendsto)
        (hL_rhs.congr fun k ↦ (ha_step k).symm)
    have hL_mul : L = L * (1 + L ^ 2) := (div_eq_iff (by positivity)).mp hL_eq.symm
    have hL_zero : L = 0 := pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.mp (by linarith)
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Real.dist_eq, a, hL_zero] using hL_tendsto
  · have h1_eq : ∀ k : ℕ, xSeq k 1 - θ 1 = (1 / 2 : ℝ) ^ k * (x₀ 1 - θ 1) := fun k ↦ by
      induction k with
      | zero => simp [xSeq]
      | succ k ih =>
        have hstep : xSeq (k + 1) 1 - θ 1 = (1 / 2 : ℝ) * (xSeq k 1 - θ 1) := by
          simp [xSeq, degenerateFixedPointMap_apply_one]; ring
        rw [hstep, ih, pow_succ']; ring
    have hhalf : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsub : Tendsto (fun k ↦ xSeq k 1 - θ 1) atTop (𝓝 0) := by
      simpa only [h1_eq] using (by simpa using hhalf.mul_const (x₀ 1 - θ 1))
    simpa using hsub.add (tendsto_const_nhds (x := θ 1))

/-- **Unrolled differentiation succeeds where IFT fails**: there exists a real-analytic fixed-point
map `f : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin 2 → ℝ)` with unique fixed point `x*(θ) = θ` whose IFT
Jacobian determinant vanishes at `(θ, θ)` for every `θ`, yet every `K`-step unrolled solver map is
real-analytic (`ContDiff ℝ ⊤`) and converges globally to `θ` as `K → ∞`. -/
theorem exists_unrolledIter_diff_where_ift_fails :
    ∃ f : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin 2 → ℝ),
      ContDiff ℝ ⊤ f ∧
      (∀ x θ : Fin 2 → ℝ, Function.IsFixedPt (fun y ↦ f (y, θ)) x ↔ x = θ) ∧
      (∀ θ : Fin 2 → ℝ,
        (AdjointSensitivity.partialJacX
          (Function.curry (paramFixedPointToRootMap f)) θ θ).det = 0) ∧
      (∀ (x₀ : Fin 2 → ℝ) (K : ℕ),
        ContDiff ℝ ⊤ (fun θ ↦ unrolledIter (fun _ x θ' ↦ f (x, θ')) x₀ θ K)) ∧
      (∀ x₀ θ : Fin 2 → ℝ,
        Tendsto (fun K ↦ unrolledIter (fun _ x θ' ↦ f (x, θ')) x₀ θ K) atTop (𝓝 θ)) :=
  ⟨degenerateFixedPointMap, contDiff_degenerateFixedPointMap,
    isFixedPt_degenerateFixedPointMap_iff, det_partialJacX_degenerateFixedPointMap_eq_zero,
    fun _ _ ↦ contDiff_unrolledIter fun _ _ ↦ contDiff_degenerateFixedPointMap,
    tendsto_unrolledIter_degenerateFixedPointMap⟩

end UnrolledDifferentiability

section CheckpointedRecomputation

/-- Stored table of `N` solver states `j ↦ unrolledIter Φ x₀ θ (sched j.castSucc)` at the left
endpoints of an order-embedded checkpoint schedule `sched : Fin (N + 1) ↪o ℕ`. -/
def checkpointTable {E P : Type*} (Φ : ℕ → E → P → E) (x₀ : E) (θ : P) {N : ℕ}
    (sched : Fin (N + 1) ↪o ℕ) : Fin N → E :=
  fun j ↦ unrolledIter Φ x₀ θ (sched j.castSucc)

lemma checkpointTable_def {E P : Type*} (Φ : ℕ → E → P → E) (x₀ : E) (θ : P) {N : ℕ}
    (sched : Fin (N + 1) ↪o ℕ) :
    checkpointTable Φ x₀ θ sched = fun j ↦ unrolledIter Φ x₀ θ (sched j.castSucc) := rfl

@[simp, grind =] lemma checkpointTable_apply {E P : Type*} (Φ : ℕ → E → P → E) (x₀ : E) (θ : P)
    {N : ℕ} (sched : Fin (N + 1) ↪o ℕ) (j : Fin N) :
    checkpointTable Φ x₀ θ sched j = unrolledIter Φ x₀ θ (sched j.castSucc) := rfl

/-- Solver state recomputed `offset` steps forward from stored checkpoint `j` via
`unrolledSegment`. -/
def checkpointState {E P : Type*} (Φ : ℕ → E → P → E) (θ : P) {N : ℕ}
    (sched : Fin (N + 1) ↪o ℕ) (stored : Fin N → E) (j : Fin N) (offset : ℕ) : E :=
  unrolledSegment Φ θ (sched j.castSucc) offset (stored j)

lemma checkpointState_def {E P : Type*} (Φ : ℕ → E → P → E) (θ : P) {N : ℕ}
    (sched : Fin (N + 1) ↪o ℕ) (stored : Fin N → E) (j : Fin N) (offset : ℕ) :
    checkpointState Φ θ sched stored j offset =
      unrolledSegment Φ θ (sched j.castSucc) offset (stored j) := rfl

@[simp, grind =] lemma checkpointState_apply {E P : Type*} (Φ : ℕ → E → P → E) (θ : P) {N : ℕ}
    (sched : Fin (N + 1) ↪o ℕ) (stored : Fin N → E) (j : Fin N) (offset : ℕ) :
    checkpointState Φ θ sched stored j offset =
      unrolledSegment Φ θ (sched j.castSucc) offset (stored j) := rfl

/-- Terminal state at `sched (Fin.last N)` recomputed from the final stored checkpoint `N - 1` when
`0 < N` (`[NeZero N]`). -/
def checkpointTerminal {E P : Type*} (Φ : ℕ → E → P → E) (θ : P) {N : ℕ} [NeZero N]
    (sched : Fin (N + 1) ↪o ℕ) (stored : Fin N → E) : E :=
  let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  checkpointState Φ θ sched stored lastIdx (sched (Fin.last N) - sched lastIdx.castSucc)

lemma checkpointTerminal_def {E P : Type*} (Φ : ℕ → E → P → E) (θ : P) {N : ℕ} [NeZero N]
    (sched : Fin (N + 1) ↪o ℕ) (stored : Fin N → E) :
    checkpointTerminal Φ θ sched stored =
      let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
      checkpointState Φ θ sched stored lastIdx (sched (Fin.last N) - sched lastIdx.castSucc) := rfl

private lemma val_le_sched {N : ℕ} (sched : Fin (N + 1) ↪o ℕ) :
    ∀ (m : ℕ) (hm : m < N + 1), m ≤ sched ⟨m, hm⟩
  | 0, _ => Nat.zero_le _
  | m + 1, hm => by
    have hm' : m < N + 1 := Nat.lt_of_succ_lt hm
    have hih := val_le_sched sched m hm'
    have hlt := sched.strictMono
      (show (⟨m, hm'⟩ : Fin (N + 1)) < ⟨m + 1, hm⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    omega

/-- Any order-embedded `N`-checkpoint schedule ending at `sched (Fin.last N) = K` has `N ≤ K`
stored checkpoints, with index cardinality `Fintype.card (Fin N) = N` strictly less than
`Fintype.card (Fin K) = K` whenever `N < K`. -/
theorem checkpointCount_le_horizon {N K : ℕ} (sched : Fin (N + 1) ↪o ℕ)
    (hK : sched (Fin.last N) = K) :
    N ≤ K ∧ Fintype.card (Fin N) = N ∧
      (N < K → Fintype.card (Fin N) < Fintype.card (Fin K)) := by
  have h := val_le_sched sched N (Nat.lt_succ_self N)
  rw [show (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N from rfl, hK] at h
  exact ⟨h, Fintype.card_fin N, fun hlt ↦ by simpa [Fintype.card_fin] using hlt⟩

/-- Every solver step `k < K` belongs to a unique checkpoint segment
`[sched j.castSucc, sched j.succ)` when `sched 0 = 0` and `sched (Fin.last N) = K`. -/
theorem existsUnique_checkpoint_segment {N K : ℕ} (sched : Fin (N + 1) ↪o ℕ)
    (h0 : sched 0 = 0) (hK : sched (Fin.last N) = K) {k : ℕ} (hk : k < K) :
    ∃! j : Fin N, sched j.castSucc ≤ k ∧ k < sched j.succ := by
  have hex : ∃ j : Fin N, sched j.castSucc ≤ k ∧ k < sched j.succ := by
    induction N generalizing K with
    | zero => have := hK.symm.trans h0; omega
    | succ M ih =>
      let splitPt := sched (Fin.castSucc (Fin.last M))
      by_cases hge : splitPt ≤ k
      · exact ⟨Fin.last M, hge, by rwa [Fin.succ_last, hK]⟩
      · push Not at hge
        let subSched : Fin (M + 1) ↪o ℕ := Fin.castSuccOrderEmb.trans sched
        obtain ⟨j', hj'1, hj'2⟩ := ih subSched (by simpa [subSched] using h0) rfl hge
        exact ⟨j'.castSucc, hj'1, by simpa [subSched, Fin.castSucc_succ] using hj'2⟩
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  rcases lt_trichotomy j' j with hlt | rfl | hgt
  · have := sched.monotone (Fin.succ_le_castSucc_iff.mpr hlt); omega
  · rfl
  · have := sched.monotone (Fin.succ_le_castSucc_iff.mpr hgt); omega

/-- **Exact segment state recovery**: for any step `k` with `sched j.castSucc ≤ k`, recomputing
`k - sched j.castSucc` steps from `checkpointTable Φ x₀ θ sched` at segment `j` recovers
`unrolledIter Φ x₀ θ k` identically. -/
theorem checkpointState_checkpointTable_eq_unrolledIter {E P : Type*}
    (Φ : ℕ → E → P → E) (x₀ : E) (θ : P) {N : ℕ} (sched : Fin (N + 1) ↪o ℕ)
    (j : Fin N) {k : ℕ} (hk : sched j.castSucc ≤ k) :
    checkpointState Φ θ sched (checkpointTable Φ x₀ θ sched) j (k - sched j.castSucc) =
      unrolledIter Φ x₀ θ k := by
  rw [checkpointState_apply, checkpointTable_apply, unrolledSegment_unrolledIter,
    Nat.add_sub_of_le hk]

/-- **Exact terminal state recovery**: for `0 < N` (`[NeZero N]`) and `sched (Fin.last N) = K`,
`checkpointTerminal` applied to `checkpointTable Φ x₀ θ sched` equals `unrolledIter Φ x₀ θ K`. -/
theorem checkpointTerminal_checkpointTable_eq_unrolledIter {E P : Type*}
    (Φ : ℕ → E → P → E) (x₀ : E) (θ : P) {N K : ℕ} [NeZero N]
    (sched : Fin (N + 1) ↪o ℕ) (hK : sched (Fin.last N) = K) :
    checkpointTerminal Φ θ sched (checkpointTable Φ x₀ θ sched) = unrolledIter Φ x₀ θ K := by
  let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  have hle : sched lastIdx.castSucc ≤ K := by
    rw [← hK]; exact (sched.strictMono (Fin.castSucc_lt_last lastIdx)).le
  rw [checkpointTerminal_def, hK]
  exact checkpointState_checkpointTable_eq_unrolledIter Φ x₀ θ sched lastIdx hle

/-- Exact `HasFDerivAt` equivalence between checkpointed terminal recomputation and full `K`-step
unrolled iteration. -/
theorem hasFDerivAt_checkpointTerminal_iff {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Φ : ℕ → E → P → E) (x₀ : E) (θ₀ : P) {N K : ℕ} [NeZero N]
    (sched : Fin (N + 1) ↪o ℕ) (hK : sched (Fin.last N) = K) (L : P →L[ℝ] E) :
    HasFDerivAt (fun θ ↦ checkpointTerminal Φ θ sched (checkpointTable Φ x₀ θ sched)) L θ₀ ↔
      HasFDerivAt (fun θ ↦ unrolledIter Φ x₀ θ K) L θ₀ := by
  rw [show (fun θ ↦ checkpointTerminal Φ θ sched (checkpointTable Φ x₀ θ sched)) =
      fun θ ↦ unrolledIter Φ x₀ θ K from
    funext fun θ ↦ checkpointTerminal_checkpointTable_eq_unrolledIter Φ x₀ θ sched hK]

/-- Checkpointed terminal recomputation is differentiable at `θ₀` whenever each step `k < K` is
differentiable along the trajectory. -/
theorem differentiableAt_checkpointTerminal {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : ℕ → E → P → E} {x₀ : E} {θ₀ : P} {N K : ℕ} [NeZero N]
    (sched : Fin (N + 1) ↪o ℕ) (hK : sched (Fin.last N) = K)
    (hΦ : ∀ k < K, DifferentiableAt ℝ (Function.uncurry (Φ k)) (unrolledIter Φ x₀ θ₀ k, θ₀)) :
    DifferentiableAt ℝ
      (fun θ ↦ checkpointTerminal Φ θ sched (checkpointTable Φ x₀ θ sched)) θ₀ :=
  ((hasFDerivAt_checkpointTerminal_iff Φ x₀ θ₀ sched hK _).mpr
    (differentiableAt_unrolledIter hΦ).hasFDerivAt).differentiableAt

/-- **Exact Fréchet derivative equivalence** between `checkpointTerminal` (storing `N` checkpoints)
and naive `K`-step `unrolledIter`. -/
theorem fderiv_checkpointTerminal_eq_fderiv_unrolledIter {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Φ : ℕ → E → P → E) (x₀ : E) (θ₀ : P) {N K : ℕ} [NeZero N]
    (sched : Fin (N + 1) ↪o ℕ) (hK : sched (Fin.last N) = K) :
    fderiv ℝ (fun θ ↦ checkpointTerminal Φ θ sched (checkpointTable Φ x₀ θ sched)) θ₀ =
      fderiv ℝ (fun θ ↦ unrolledIter Φ x₀ θ K) θ₀ := by
  rw [show (fun θ ↦ checkpointTerminal Φ θ sched (checkpointTable Φ x₀ θ sched)) =
      fun θ ↦ unrolledIter Φ x₀ θ K from
    funext fun θ ↦ checkpointTerminal_checkpointTable_eq_unrolledIter Φ x₀ θ sched hK]

/-- **Exact coordinate Jacobian equivalence** on `(κ → ℝ) → (ι → ℝ)` between `checkpointTerminal`
and `unrolledIter`. -/
theorem coordJacobian_checkpointTerminal_eq {ι κ : Type*} [DecidableEq κ]
    (Φ : ℕ → (ι → ℝ) → (κ → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (θ₀ : κ → ℝ)
    {N K : ℕ} [NeZero N] (sched : Fin (N + 1) ↪o ℕ) (hK : sched (Fin.last N) = K) :
    AdjointSensitivity.coordJacobian
      (fun θ ↦ checkpointTerminal Φ θ sched (checkpointTable Φ x₀ θ sched)) θ₀ =
      AdjointSensitivity.coordJacobian (fun θ ↦ unrolledIter Φ x₀ θ K) θ₀ := by
  rw [show (fun θ ↦ checkpointTerminal Φ θ sched (checkpointTable Φ x₀ θ sched)) =
      fun θ ↦ unrolledIter Φ x₀ θ K from
    funext fun θ ↦ checkpointTerminal_checkpointTable_eq_unrolledIter Φ x₀ θ sched hK]

/-- **Exact backpropagation (VJP) equivalence** on `(κ → ℝ) → (ι → ℝ)` between `checkpointTerminal`
and `unrolledIter` for every output cotangent `v : ι → ℝ`. -/
theorem vjp_checkpointTerminal_eq {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (Φ : ℕ → (ι → ℝ) → (κ → ℝ) → (ι → ℝ)) (x₀ v : ι → ℝ) (θ₀ : κ → ℝ)
    {N K : ℕ} [NeZero N] (sched : Fin (N + 1) ↪o ℕ) (hK : sched (Fin.last N) = K) :
    (AdjointSensitivity.coordJacobian
      (fun θ ↦ checkpointTerminal Φ θ sched (checkpointTable Φ x₀ θ sched)) θ₀)ᵀ *ᵥ v =
      (AdjointSensitivity.coordJacobian (fun θ ↦ unrolledIter Φ x₀ θ K) θ₀)ᵀ *ᵥ v := by
  rw [coordJacobian_checkpointTerminal_eq Φ x₀ θ₀ sched hK]

end CheckpointedRecomputation

/-! ### 3. Online Treeverse / Binomial Checkpointing Horizon -/

section OnlineTreeverse

/-- Griewank–Walther / Stumm–Walther binomial treeverse step capacity `Nat.choose (c + d) c`:
maximum number of solver steps differentiated using at most `c` stored checkpoints and maximum
recomputation depth `d`. -/
def treeverseMaxSteps (c d : ℕ) : ℕ :=
  Nat.choose (c + d) c

lemma treeverseMaxSteps_def (c d : ℕ) : treeverseMaxSteps c d = Nat.choose (c + d) c := rfl

@[simp, grind =] theorem treeverseMaxSteps_zero_left (d : ℕ) : treeverseMaxSteps 0 d = 1 := by
  simp [treeverseMaxSteps_def]

@[simp, grind =] theorem treeverseMaxSteps_zero_right (c : ℕ) : treeverseMaxSteps c 0 = 1 := by
  simp [treeverseMaxSteps_def]

/-- Symmetry `treeverseMaxSteps c d = treeverseMaxSteps d c` between checkpoint count `c` and
recomputation depth `d`. -/
theorem treeverseMaxSteps_symm (c d : ℕ) : treeverseMaxSteps c d = treeverseMaxSteps d c := by
  rw [treeverseMaxSteps_def, treeverseMaxSteps_def, Nat.add_comm c d, ← Nat.choose_symm_add]

/-- Every binomial treeverse step capacity `treeverseMaxSteps c d` is strictly positive. -/
theorem treeverseMaxSteps_pos (c d : ℕ) : 0 < treeverseMaxSteps c d :=
  Nat.choose_pos (Nat.le_add_right c d)

/-- With a single checkpoint `c = 1` and recomputation depth `d`, treeverse differentiates up to
`d + 1` steps. -/
theorem treeverseMaxSteps_one_left (d : ℕ) : treeverseMaxSteps 1 d = d + 1 := by
  rw [treeverseMaxSteps_def, Nat.add_comm 1 d, Nat.choose_one_right]

/-- At unit recomputation depth `d = 1` and `c` checkpoints, treeverse differentiates up to `c + 1`
steps. -/
theorem treeverseMaxSteps_one_right (c : ℕ) : treeverseMaxSteps c 1 = c + 1 := by
  rw [treeverseMaxSteps_symm, treeverseMaxSteps_one_left]

/-- **Optimal treeverse splitting recurrence**: splitting a loop with `c + 1` checkpoints and depth
`d + 1` at the first placed checkpoint partitions the horizon into capacities
`treeverseMaxSteps c (d + 1)` and `treeverseMaxSteps (c + 1) d`. -/
theorem treeverseMaxSteps_succ_succ (c d : ℕ) :
    treeverseMaxSteps (c + 1) (d + 1) =
      treeverseMaxSteps c (d + 1) + treeverseMaxSteps (c + 1) d := by
  rw [treeverseMaxSteps_def, treeverseMaxSteps_def, treeverseMaxSteps_def,
    show (c + 1) + (d + 1) = (c + d + 1) + 1 by omega,
    show c + (d + 1) = c + d + 1 by omega, show (c + 1) + d = c + d + 1 by omega,
    Nat.choose_succ_succ]

/-- For every positive checkpoint budget `1 ≤ c`, `d + 1 ≤ treeverseMaxSteps c d`. -/
theorem add_one_le_treeverseMaxSteps {c : ℕ} (hc : 1 ≤ c) (d : ℕ) :
    d + 1 ≤ treeverseMaxSteps c d := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  induction c' generalizing d with
  | zero => simp [treeverseMaxSteps_one_left]
  | succ c' ih =>
    cases d with
    | zero => simp
    | succ d => rw [treeverseMaxSteps_succ_succ]; have := ih (d + 1); omega

/-- **Strict online horizon growth**: for any fixed checkpoint budget `1 ≤ c`,
`treeverseMaxSteps c` is strictly increasing in the recomputation depth `d`. -/
theorem strictMono_treeverseMaxSteps {c : ℕ} (hc : 1 ≤ c) : StrictMono (treeverseMaxSteps c) := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  refine strictMono_nat_of_lt_succ fun d ↦ ?_
  rw [treeverseMaxSteps_succ_succ]
  exact Nat.lt_add_of_pos_left (treeverseMaxSteps_pos c' (d + 1))

/-- Hypothesis sharpness: at `c = 0` stored checkpoints, `treeverseMaxSteps 0` is constant `1` and
not strictly monotone. -/
theorem not_strictMono_treeverseMaxSteps_zero : ¬ StrictMono (treeverseMaxSteps 0) := fun h ↦ by
  have hlt : treeverseMaxSteps 0 0 < treeverseMaxSteps 0 1 := h Nat.zero_lt_one; simp at hlt

/-- **Unbounded online step horizon**: a fixed positive number `1 ≤ c` of checkpoints covers any
a-priori unknown solver iteration count `K` at sufficiently large recomputation depth `d`. -/
theorem exists_treeverseMaxSteps_ge {c : ℕ} (hc : 1 ≤ c) (K : ℕ) :
    ∃ d : ℕ, K ≤ treeverseMaxSteps c d :=
  ⟨K, (strictMono_treeverseMaxSteps hc).id_le K⟩

/-- **Unified online checkpointing theorem**: for any positive checkpoint budget `c` (`[NeZero c]`)
and any iteration horizon `K` with `c ≤ K`, there exist a treeverse depth `d` covering `K` and an
explicit order-embedded `c`-checkpoint schedule `sched : Fin (c + 1) ↪o ℕ` with `sched 0 = 0` and
`sched (Fin.last c) = K` whose checkpointed terminal map stores `c` states and reproduces both
`unrolledIter Φ x₀ θ K` and its Fréchet derivative identically. -/
theorem exists_online_checkpoint_schedule_and_exact_fderiv {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Φ : ℕ → E → P → E) (x₀ : E) (θ₀ : P) {c K : ℕ} [NeZero c] (hcK : c ≤ K) :
    ∃ (d : ℕ) (sched : Fin (c + 1) ↪o ℕ),
      K ≤ treeverseMaxSteps c d ∧ sched 0 = 0 ∧ sched (Fin.last c) = K ∧
      Fintype.card (Fin c) = c ∧
      (∀ θ : P, checkpointTerminal Φ θ sched (checkpointTable Φ x₀ θ sched) =
        unrolledIter Φ x₀ θ K) ∧
      fderiv ℝ (fun θ ↦ checkpointTerminal Φ θ sched (checkpointTable Φ x₀ θ sched)) θ₀ =
        fderiv ℝ (fun θ ↦ unrolledIter Φ x₀ θ K) θ₀ := by
  have hc : 1 ≤ c := NeZero.one_le
  obtain ⟨d, hd⟩ := exists_treeverseMaxSteps_ge hc K
  let fn : Fin (c + 1) → ℕ := fun i ↦ if i = Fin.last c then K else i.val
  have hmono : StrictMono fn := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    have hj_le : j.val ≤ c := Fin.is_le j
    dsimp only [fn]; split_ifs with h1 h2 h2
    · subst h1; simp [Fin.val_last] at hij_val; omega
    · subst h1; simp [Fin.val_last] at hij_val; omega
    · subst h2; simp [Fin.val_last] at hij_val; omega
    · exact hij_val
  let sched : Fin (c + 1) ↪o ℕ := OrderEmbedding.ofStrictMono fn hmono
  have h0 : sched 0 = 0 := by
    change fn 0 = 0
    have hne : (0 : Fin (c + 1)) ≠ Fin.last c := by
      intro h; have hv := congr_arg Fin.val h; simp at hv; omega
    simp [fn, hne]
  have hlast : sched (Fin.last c) = K := by change fn (Fin.last c) = K; simp [fn]
  exact ⟨d, sched, hd, h0, hlast, Fintype.card_fin c,
    fun θ ↦ checkpointTerminal_checkpointTable_eq_unrolledIter Φ x₀ θ sched hlast,
    fderiv_checkpointTerminal_eq_fderiv_unrolledIter Φ x₀ θ₀ sched hlast⟩

end OnlineTreeverse

end Papers.arxiv_2402_09983
