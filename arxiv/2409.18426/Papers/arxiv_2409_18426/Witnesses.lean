module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngsik Hwang, Dong-Young Lim, "Dual Cone
   Gradient Descent for Training Physics-Informed Neural Networks", arXiv:2409.18426 (v2),
   https://arxiv.org/abs/2409.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2409_18426.Convergence
public import Papers.arxiv_2409_18426.Unification

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.Gradient

/-!
# Benchmark PINNs, Toy Example, and Errata Witnesses for Dual Cone Gradient Descent

Formalizes under standard Lean axioms concrete PINN benchmarks, a nonlinear `Real.tanh` network
witness, the Appendix toy example, and compiling counterexamples documenting the source
discrepancies.

## Main declarations

- **2D Helmholtz PINN benchmark**: `helmholtzTarget`, `helmholtzRHS`, `helmholtzLaplacian`,
  `helmholtzLaplacian_add_sq_target`, `helmholtzTarget_eq_zero_of_boundary`, `helmholtzAnsatz`,
  `helmholtzPdeOp`, `helmholtzBdyOp`, `helmholtzCollocPts`, `helmholtzBdyPts`, `helmholtzLossR`,
  `helmholtzLossB`, `helmholtzLossR_exact_zero`, `helmholtzLossB_exact_zero`,
  `differentiable_helmholtzLossR`, `differentiable_helmholtzLossB`,
  `bddBelow_range_helmholtzTotalLoss`, `helmholtzSmoothConst`, `lipschitz_grad_helmholtzTotalLoss`,
  `helmholtz_conflicting_witness`, `helmholtz_dcgd_convergence_and_summability`.
- **Nonlinear `tanh` PINN witness**: `tanhNet`, `tanhResR`, `tanhResB`, `tanhCollocPts`,
  `tanhBdyPts`, `tanhLossR`, `tanhLossB`, `deriv_tanhNet`, `differentiable_tanhLossR`,
  `differentiable_tanhLossB`, `tanh_pinn_conflicting_witness`.
- **Appendix toy example**: `toyF1`, `toyF2`, `toyG1`, `toyG2`, `toyC1`, `toyC2`, `toyL1`,
  `toyL2`, `toyL0`, `bddBelow_range_toyL0`, `differentiableOn_toyL1_neg`,
  `differentiableOn_toyL2_neg`, `differentiableOn_toyL0_neg`, `toy_example_neg_witness`.
- **Compiling errata counterexamples**: `exists_paretoOptimal_literal_vacuous`,
  `exists_counterexample_paper_thm_4_5_subConeG`, `exists_nonattained_inf_smooth_loss`,
  `exists_differentiable_dcgdCenterDir_notMem_subConeG`, `algProjPseudocodeDir`,
  `not_mem_dualCone_and_inner_left_neg`, `not_mem_dualCone_and_inner_right_neg`,
  `algProjPseudocodeDir_eq_add`, `exists_algProjPseudocodeDir_notMem_dualCone`,
  `cor_convergence_algorithm_sharpness_alpha_zero`, `not_abs_cos_sub_pi_lt`,
  `exists_proj_angle_lt_phi_sub_half_pi`.

## Source correspondence

Anchored to `main_neurips.tex` (arXiv:2409.18426v2): Appendix C.3, Appendix C.2, Section 4.2,
Section 4.3, Appendix A, and Appendix E.

## Formalization Notes

- `\label{def:pareto}`: omits strict improvement (`exists_paretoOptimal_literal_vacuous`).
- `\label{thm:convergence_nonconvex}`: reversed Cauchy-Schwarz yields `2 / (\lambda M (T + 1))`
  (`exists_counterexample_paper_thm_4_5_subConeG`), and conflates `\inf \mathcal{L}` with an
  attained `\mathcal{L}(\theta^*)` (`exists_nonattained_inf_smooth_loss`).
- `\label{prop: DCGD(center)}`: fails for nonzero positively collinear gradients
  (`exists_differentiable_dcgdCenterDir_notMem_subConeG`).
- `\label{alg:proj}`: swapped dual-cone guards (`algProjPseudocodeDir_eq_add`,
  `exists_algProjPseudocodeDir_notMem_dualCone`).
- `\label{cor:convergence_algorithm}` and App. A: `\alpha \ge 0` permits `M = 0` at `\alpha = 0`
  (`cor_convergence_algorithm_sharpness_alpha_zero`), stopping rule `|\cos(\phi_t) - \pi| < \alpha`
  fails for `\alpha \le \pi - 1` (`not_abs_cos_sub_pi_lt`), and `\psi_t = \phi_t - \pi/2` can be
  strict (`exists_proj_angle_lt_phi_sub_half_pi`).
-/

@[expose] public section

namespace Papers.arxiv_2409_18426

open Filter Topology
open scoped RealInnerProductSpace Gradient

/-! ### Shared Euclidean coordinate and gradient helpers -/

section SharedHelpers

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev e0 : E2 := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable abbrev e1 : E2 := EuclideanSpace.single 1 (1 : ℝ)

private lemma e0_e1_apply0 (a b : ℝ) : (a • e0 + b • e1) 0 = a := by simp
private lemma e0_e1_apply1 (a b : ℝ) : (a • e0 + b • e1) 1 = b := by simp

private lemma inner_fin2 (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

private lemma inner_e0_e1 (a b c d : ℝ) :
    ⟪a • e0 + b • e1, c • e0 + d • e1⟫ = a * c + b * d := by
  rw [inner_fin2, e0_e1_apply0, e0_e1_apply1, e0_e1_apply0, e0_e1_apply1]

private lemma norm_sq_fin2 (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma hasFDerivAt_coord0 (x : E2) :
    HasFDerivAt (fun y : E2 ↦ y 0) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt

private lemma hasFDerivAt_coord1 (x : E2) :
    HasFDerivAt (fun y : E2 ↦ y 1) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt

private lemma hasGradientAt_of_proj2 {f : E2 → ℝ} {a b : ℝ} {x : E2}
    (hf : HasFDerivAt f
      (a • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        b • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x) :
    HasGradientAt f (a • e0 + b • e1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma hasDerivAt_real_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine hd.congr_deriv ?_
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hden : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos x).ne'
  field_simp [hden]; linarith [sq (Real.cosh x), sq (Real.sinh x)]

private lemma hasFDerivAt_real_tanh_comp {f : E2 → ℝ} {f' : StrongDual ℝ E2} {θ : E2}
    (hf : HasFDerivAt f f' θ) :
    HasFDerivAt (fun y ↦ Real.tanh (f y)) ((1 / Real.cosh (f θ) ^ 2) • f') θ :=
  (hasDerivAt_real_tanh (f θ)).comp_hasFDerivAt θ hf

private lemma real_tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    (add_pos (Real.exp_pos _) (Real.exp_pos _))

private lemma real_tanh_neg_of_neg {x : ℝ} (hx : x < 0) : Real.tanh x < 0 := by
  rw [show x = -(-x) from (neg_neg x).symm, Real.tanh_neg]
  exact neg_neg_of_pos (real_tanh_pos_of_pos (neg_pos.mpr hx))

private lemma dualCone_six_dirs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (gR gB : E) :
    dcgdProjDir gR gB ∈ dualCone (gradRayCone gR gB) ∧
      dcgdAvgDir gR gB ∈ dualCone (gradRayCone gR gB) ∧
      dcgdCenterDir gR gB ∈ dualCone (gradRayCone gR gB) ∧
      mgdaGrad gR gB ∈ dualCone (gradRayCone gR gB) ∧
      pcGradDir gR gB ∈ dualCone (gradRayCone gR gB) ∧
      nashMTLGrad gR gB ∈ dualCone (gradRayCone gR gB) :=
  ⟨dcgdProjDir_mem_dualCone gR gB, dcgdAvgDir_mem_dualCone gR gB,
    dcgdCenterDir_mem_dualCone gR gB, mgdaGrad_mem_dualCone gR gB,
    pcGradDir_mem_dualCone gR gB, nashMTLGrad_mem_dualCone gR gB⟩

private lemma lt_of_sq_lt_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by nlinarith

private lemma le_of_sq_le_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

private lemma norm_eq_of_sq_eq {E : Type*} [SeminormedAddCommGroup E] {v : E} {c : ℝ}
    (hc : 0 ≤ c) (h : ‖v‖ ^ 2 = c ^ 2) : ‖v‖ = c :=
  le_antisymm (by nlinarith [norm_nonneg v]) (by nlinarith [norm_nonneg v])

end SharedHelpers

/-! ### 1. 2D Helmholtz PINN benchmark -/

section HelmholtzPINN

/-- Exact solution `u^*(x, y) = sin(π x) sin(4 π y)` of the 2D Helmholtz benchmark problem. -/
noncomputable def helmholtzTarget (x : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * x.1) * Real.sin (4 * Real.pi * x.2)

/-- Evaluation formula for `helmholtzTarget`. -/
@[simp, grind =] theorem helmholtzTarget_apply (x : ℝ × ℝ) :
    helmholtzTarget x = Real.sin (Real.pi * x.1) * Real.sin (4 * Real.pi * x.2) := rfl

/-- Forcing function `f(x, y) = (1 - 17 π²) sin(π x) sin(4 π y)` of the 2D Helmholtz benchmark. -/
noncomputable def helmholtzRHS (x : ℝ × ℝ) : ℝ :=
  (1 - 17 * Real.pi ^ 2) * Real.sin (Real.pi * x.1) * Real.sin (4 * Real.pi * x.2)

/-- Evaluation formula for `helmholtzRHS`. -/
@[simp, grind =] theorem helmholtzRHS_apply (x : ℝ × ℝ) : helmholtzRHS x =
    (1 - 17 * Real.pi ^ 2) * Real.sin (Real.pi * x.1) * Real.sin (4 * Real.pi * x.2) := rfl

/-- Coordinatewise 2D Laplacian `Δu(x, y) = ∂_x² u + ∂_y² u` defined via iterated `deriv`. -/
noncomputable def helmholtzLaplacian (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ deriv (fun t ↦ u (t, x.2)) s) x.1 +
    deriv (fun s ↦ deriv (fun t ↦ u (x.1, t)) s) x.2

/-- Evaluation formula for `helmholtzLaplacian`. -/
@[simp, grind =] theorem helmholtzLaplacian_apply (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    helmholtzLaplacian u x =
      deriv (fun s ↦ deriv (fun t ↦ u (t, x.2)) s) x.1 +
        deriv (fun s ↦ deriv (fun t ↦ u (x.1, t)) s) x.2 := rfl

private lemma helmholtzLaplacian_affine (a b : ℝ) (x : ℝ × ℝ) :
    helmholtzLaplacian (fun y ↦ a * Real.sin (Real.pi * y.1) * Real.sin (4 * Real.pi * y.2) + b) x =
      -(17 * Real.pi ^ 2) * a * Real.sin (Real.pi * x.1) * Real.sin (4 * Real.pi * x.2) := by
  rw [helmholtzLaplacian_apply]
  have hf1 : (fun s ↦ deriv (fun t ↦
      a * Real.sin (Real.pi * t) * Real.sin (4 * Real.pi * x.2) + b) s) =
      fun s ↦ a * Real.pi * Real.sin (4 * Real.pi * x.2) * Real.cos (Real.pi * s) :=
    funext fun s ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi s := by
        simpa using (hasDerivAt_id s).const_mul Real.pi
      rw [(((hlin.sin.const_mul a).mul_const (Real.sin (4 * Real.pi * x.2))).add_const b).deriv]
      ring
  have hf2 : (fun s ↦ deriv (fun t ↦
      a * Real.sin (Real.pi * x.1) * Real.sin (4 * Real.pi * t) + b) s) =
      fun s ↦ a * (4 * Real.pi) * Real.sin (Real.pi * x.1) * Real.cos (4 * Real.pi * s) :=
    funext fun s ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (4 * Real.pi) * t) (4 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (4 * Real.pi)
      have heq : (fun t ↦ a * Real.sin (Real.pi * x.1) * Real.sin (4 * Real.pi * t) + b) =
          fun t ↦ (a * Real.sin (Real.pi * x.1)) * Real.sin (4 * Real.pi * t) + b := by ext t; ring
      rw [heq, ((hlin.sin.const_mul (a * Real.sin (Real.pi * x.1))).add_const b).deriv]; ring
  have hl1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi x.1 := by
    simpa using (hasDerivAt_id x.1).const_mul Real.pi
  have hl2 : HasDerivAt (fun s : ℝ ↦ (4 * Real.pi) * s) (4 * Real.pi) x.2 := by
    simpa using (hasDerivAt_id x.2).const_mul (4 * Real.pi)
  rw [hf1, hf2, (hl1.cos.const_mul (a * Real.pi * Real.sin (4 * Real.pi * x.2))).deriv,
    (hl2.cos.const_mul (a * (4 * Real.pi) * Real.sin (Real.pi * x.1))).deriv]; ring

/-- The exact solution `helmholtzTarget` satisfies `Δu + 1² u = helmholtzRHS` everywhere. -/
theorem helmholtzLaplacian_add_sq_target : ∀ x : ℝ × ℝ,
    helmholtzLaplacian helmholtzTarget x + 1 ^ 2 * helmholtzTarget x = helmholtzRHS x := by
  intro x
  have hfun : helmholtzTarget =
      fun y : ℝ × ℝ ↦ (1 : ℝ) * Real.sin (Real.pi * y.1) * Real.sin (4 * Real.pi * y.2) + 0 := by
    ext y; simp [helmholtzTarget]
  rw [hfun, helmholtzLaplacian_affine 1 0 x, helmholtzRHS_apply]; ring

/-- Boundary vanishing of `helmholtzTarget` on `∂([-1, 1] × [-1, 1])`. -/
theorem helmholtzTarget_eq_zero_of_boundary : ∀ x : ℝ × ℝ,
    (x.1 = 1 ∨ x.1 = -1 ∨ x.2 = 1 ∨ x.2 = -1) → helmholtzTarget x = 0 := by
  have h4 : Real.sin (4 * Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 4
  rintro ⟨x1, x2⟩ (rfl | rfl | rfl | rfl) <;> simp [helmholtzTarget_apply, h4]

/-- Two-parameter PINN ansatz for the 2D Helmholtz equation on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def helmholtzAnsatz (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ × ℝ) : ℝ :=
  θ 0 * Real.sin (Real.pi * x.1) * Real.sin (4 * Real.pi * x.2) + θ 1

/-- Definitional equality for `helmholtzAnsatz`. -/
theorem helmholtzAnsatz_def (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ × ℝ) :
    helmholtzAnsatz θ x = θ 0 * Real.sin (Real.pi * x.1) * Real.sin (4 * Real.pi * x.2) + θ 1 :=
  rfl

/-- At `θ* = (1, 0)`, `helmholtzAnsatz` recovers `helmholtzTarget` identically. -/
theorem helmholtzAnsatz_exact :
    helmholtzAnsatz (WithLp.toLp 2 ![(1 : ℝ), 0]) = helmholtzTarget := by
  ext x; simp [helmholtzAnsatz, helmholtzTarget]

/-- PDE residual operator `Δu + k² u - f` with `k = 1` for the 2D Helmholtz benchmark. -/
noncomputable def helmholtzPdeOp (u : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ × ℝ) : ℝ :=
  helmholtzLaplacian (u θ) x + 1 ^ 2 * u θ x - helmholtzRHS x

/-- Definitional equality for `helmholtzPdeOp`. -/
theorem helmholtzPdeOp_def (u : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ × ℝ) :
    helmholtzPdeOp u θ x = helmholtzLaplacian (u θ) x + 1 ^ 2 * u θ x - helmholtzRHS x := rfl

/-- Boundary residual operator `u(x)` for homogeneous Dirichlet boundary conditions. -/
def helmholtzBdyOp (u : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ × ℝ) : ℝ := u θ x

/-- Definitional equality for `helmholtzBdyOp`. -/
theorem helmholtzBdyOp_def (u : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ × ℝ) : helmholtzBdyOp u θ x = u θ x := rfl

/-- Interior collocation point `(1/2, 1/8)` in `[-1, 1] × [-1, 1]`. -/
noncomputable def helmholtzCollocPts : Fin 1 → ℝ × ℝ := fun _ ↦ (1 / 2, 1 / 8)

/-- Definitional equality for `helmholtzCollocPts`. -/
theorem helmholtzCollocPts_def : helmholtzCollocPts = fun _ : Fin 1 ↦ ((1 / 2 : ℝ), (1 / 8 : ℝ)) :=
  rfl

/-- Boundary sample point `(1, 0)` on `∂([-1, 1] × [-1, 1])`. -/
noncomputable def helmholtzBdyPts : Fin 1 → ℝ × ℝ := fun _ ↦ (1, 0)

/-- Definitional equality for `helmholtzBdyPts`. -/
theorem helmholtzBdyPts_def : helmholtzBdyPts = fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ)) := rfl

/-- Empirical PDE residual loss for the 2D Helmholtz PINN benchmark via `pinnMeanSqLoss`. -/
noncomputable def helmholtzLossR : EuclideanSpace ℝ (Fin 2) → ℝ :=
  pinnMeanSqLoss helmholtzCollocPts helmholtzPdeOp helmholtzAnsatz

/-- Definitional equality for `helmholtzLossR`. -/
theorem helmholtzLossR_def :
    helmholtzLossR = pinnMeanSqLoss helmholtzCollocPts helmholtzPdeOp helmholtzAnsatz := rfl

/-- Empirical boundary residual loss for the 2D Helmholtz PINN benchmark via `pinnMeanSqLoss`. -/
noncomputable def helmholtzLossB : EuclideanSpace ℝ (Fin 2) → ℝ :=
  pinnMeanSqLoss helmholtzBdyPts helmholtzBdyOp helmholtzAnsatz

/-- Definitional equality for `helmholtzLossB`. -/
theorem helmholtzLossB_def :
    helmholtzLossB = pinnMeanSqLoss helmholtzBdyPts helmholtzBdyOp helmholtzAnsatz := rfl

/-- Closed-form evaluation of `helmholtzLossR`. -/
@[simp, grind =] theorem helmholtzLossR_apply (θ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzLossR θ = ((1 - 17 * Real.pi ^ 2) * (θ 0 - 1) + θ 1) ^ 2 := by
  rw [helmholtzLossR_def, pinnMeanSqLoss_apply]
  simp only [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, helmholtzCollocPts, helmholtzPdeOp,
    helmholtzRHS_apply]
  have hlap : helmholtzLaplacian (helmholtzAnsatz θ) (1 / 2, 1 / 8) =
      -(17 * Real.pi ^ 2) * θ 0 * Real.sin (Real.pi * (1 / 2 : ℝ)) *
        Real.sin (4 * Real.pi * (1 / 8 : ℝ)) := by
    simpa [helmholtzAnsatz] using helmholtzLaplacian_affine (θ 0) (θ 1) (1 / 2, 1 / 8)
  have h1 : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have h2 : Real.sin (4 * Real.pi * (1 / 8 : ℝ)) = 1 := by
    rw [show 4 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [hlap, helmholtzAnsatz_def, h1, h2]; ring_nf

/-- Closed-form evaluation of `helmholtzLossB`. -/
@[simp, grind =] theorem helmholtzLossB_apply (θ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzLossB θ = (θ 1) ^ 2 := by
  rw [helmholtzLossB_def, pinnMeanSqLoss_apply]
  simp [helmholtzBdyPts, helmholtzBdyOp, helmholtzAnsatz]

/-- At the exact solution parameters `(1, 0)`, the Helmholtz PDE residual loss vanishes. -/
theorem helmholtzLossR_exact_zero : helmholtzLossR (WithLp.toLp 2 ![(1 : ℝ), 0]) = 0 := by
  simp [helmholtzLossR_apply]

/-- At the exact solution parameters `(1, 0)`, the Helmholtz boundary loss vanishes. -/
theorem helmholtzLossB_exact_zero : helmholtzLossB (WithLp.toLp 2 ![(1 : ℝ), 0]) = 0 := by
  simp [helmholtzLossB_apply]

private lemma hasGradientAt_helmholtzLossR (θ : E2) :
    HasGradientAt helmholtzLossR
      ((2 * ((1 - 17 * Real.pi ^ 2) * (θ 0 - 1) + θ 1) * (1 - 17 * Real.pi ^ 2)) • e0 +
        (2 * ((1 - 17 * Real.pi ^ 2) * (θ 0 - 1) + θ 1)) • e1) θ := by
  have hfun : helmholtzLossR = fun y : E2 ↦ ((1 - 17 * Real.pi ^ 2) * (y 0 - 1) + y 1) ^ 2 :=
    funext helmholtzLossR_apply
  rw [hfun]
  have hr : HasFDerivAt (fun y : E2 ↦ (1 - 17 * Real.pi ^ 2) * (y 0 - 1) + y 1)
      ((1 - 17 * Real.pi ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) θ := by
    simpa [one_smul] using
      (((hasFDerivAt_coord0 θ).sub_const 1).const_mul (1 - 17 * Real.pi ^ 2)).fun_add
        (hasFDerivAt_coord1 θ)
  refine hasGradientAt_of_proj2 ((hr.pow 2).congr_fderiv ?_)
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma hasGradientAt_helmholtzLossB (θ : E2) :
    HasGradientAt helmholtzLossB ((0 : ℝ) • e0 + (2 * θ 1) • e1) θ := by
  have hfun : helmholtzLossB = fun y : E2 ↦ (y 1) ^ 2 := funext helmholtzLossB_apply
  rw [hfun]
  refine hasGradientAt_of_proj2 (((hasFDerivAt_coord1 θ).pow 2).congr_fderiv ?_)
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Global differentiability of `helmholtzLossR`. -/
theorem differentiable_helmholtzLossR : Differentiable ℝ helmholtzLossR :=
  fun θ ↦ (hasGradientAt_helmholtzLossR θ).differentiableAt

/-- Global differentiability of `helmholtzLossB`. -/
theorem differentiable_helmholtzLossB : Differentiable ℝ helmholtzLossB :=
  fun θ ↦ (hasGradientAt_helmholtzLossB θ).differentiableAt

/-- The total Helmholtz PINN loss `helmholtzLossR + helmholtzLossB` is bounded below by `0`. -/
theorem bddBelow_range_helmholtzTotalLoss :
    BddBelow (Set.range (helmholtzLossR + helmholtzLossB)) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; simp only [Pi.add_apply, helmholtzLossR_apply, helmholtzLossB_apply]
         positivity⟩

/-- Explicit global smoothness constant `2 * ((17 * 16)² + 2)` for the Helmholtz PINN loss. -/
def helmholtzSmoothConst : ℝ := 2 * ((17 * 16) ^ 2 + 2)

/-- Definitional equality for `helmholtzSmoothConst`. -/
theorem helmholtzSmoothConst_def : helmholtzSmoothConst = 2 * ((17 * 16) ^ 2 + 2) := rfl

/-- Global gradient Lipschitz bound for `helmholtzLossR + helmholtzLossB` with constant
`helmholtzSmoothConst`. -/
theorem lipschitz_grad_helmholtzTotalLoss :
    ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖∇ (helmholtzLossR + helmholtzLossB) x - ∇ (helmholtzLossR + helmholtzLossB) y‖ ≤
        helmholtzSmoothConst * ‖x - y‖ := by
  intro x y
  set a : ℝ := 1 - 17 * Real.pi ^ 2
  have ha_abs : |a| ≤ 17 * 16 := by
    have hsq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    rw [abs_le]; constructor <;> nlinarith
  have ha2 : a ^ 2 ≤ (17 * 16 : ℝ) ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) ha_abs 2
  have hg : ∀ z : E2, ∇ (helmholtzLossR + helmholtzLossB) z =
      (2 * a * (a * (z 0 - 1) + z 1)) • e0 +
        (2 * (a * (z 0 - 1) + z 1) + 2 * z 1) • e1 := fun z ↦ by
    rw [TauCeti.gradient_add (differentiable_helmholtzLossR z) (differentiable_helmholtzLossB z),
      (hasGradientAt_helmholtzLossR z).gradient, (hasGradientAt_helmholtzLossB z).gradient]
    ext i; fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, a]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, a]
      ring
  have hc0 : (∇ (helmholtzLossR + helmholtzLossB) x - ∇ (helmholtzLossR + helmholtzLossB) y) 0 =
      2 * a ^ 2 * (x 0 - y 0) + 2 * a * (x 1 - y 1) := by
    rw [PiLp.sub_apply, hg x, hg y, e0_e1_apply0, e0_e1_apply0]; ring
  have hc1 : (∇ (helmholtzLossR + helmholtzLossB) x - ∇ (helmholtzLossR + helmholtzLossB) y) 1 =
      2 * a * (x 0 - y 0) + 4 * (x 1 - y 1) := by
    rw [PiLp.sub_apply, hg x, hg y, e0_e1_apply1, e0_e1_apply1]; ring
  refine le_of_sq_le_nonneg (by rw [helmholtzSmoothConst_def]; positivity) ?_
  rw [norm_sq_fin2, hc0, hc1, mul_pow, norm_sq_fin2, PiLp.sub_apply, PiLp.sub_apply]
  set dx0 : ℝ := x 0 - y 0; set dx1 : ℝ := x 1 - y 1
  have hcs1 : (2 * a ^ 2 * dx0 + 2 * a * dx1) ^ 2 ≤
      ((2 * a ^ 2) ^ 2 + (2 * a) ^ 2) * (dx0 ^ 2 + dx1 ^ 2) := by
    nlinarith [sq_nonneg ((2 * a ^ 2) * dx1 - (2 * a) * dx0)]
  have hcs2 : (2 * a * dx0 + 4 * dx1) ^ 2 ≤ ((2 * a) ^ 2 + 4 ^ 2) * (dx0 ^ 2 + dx1 ^ 2) := by
    nlinarith [sq_nonneg ((2 * a) * dx1 - 4 * dx0)]
  have hcoeff : ((2 * a ^ 2) ^ 2 + (2 * a) ^ 2) + ((2 * a) ^ 2 + 4 ^ 2) ≤
      helmholtzSmoothConst ^ 2 := by
    rw [helmholtzSmoothConst_def]; nlinarith [sq_nonneg (a ^ 2), ha2]
  calc
    (2 * a ^ 2 * dx0 + 2 * a * dx1) ^ 2 + (2 * a * dx0 + 4 * dx1) ^ 2
        ≤ (((2 * a ^ 2) ^ 2 + (2 * a) ^ 2) + ((2 * a) ^ 2 + 4 ^ 2)) * (dx0 ^ 2 + dx1 ^ 2) := by
          linarith
    _ ≤ helmholtzSmoothConst ^ 2 * (dx0 ^ 2 + dx1 ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)

/-- Joint non-vacuity witness on the 2D Helmholtz PINN benchmark at `θ₀ = (2, 1)`. -/
theorem helmholtz_conflicting_witness :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 1]
    AreConflicting (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀) ∧
      ∇ (pinnTotalLoss 1 1 helmholtzLossR helmholtzLossB) θ₀ ∉
        dualCone (gradRayCone (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀)) ∧
      dcgdProjDir (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀) ∈
        dualCone (gradRayCone (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀)) ∧
      dcgdAvgDir (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀) ∈
        dualCone (gradRayCone (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀)) ∧
      dcgdCenterDir (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀) ∈
        dualCone (gradRayCone (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀)) ∧
      mgdaGrad (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀) ∈
        dualCone (gradRayCone (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀)) ∧
      pcGradDir (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀) ∈
        dualCone (gradRayCone (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀)) ∧
      nashMTLGrad (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀) ∈
        dualCone (gradRayCone (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀)) := by
  intro θ₀
  set a : ℝ := 1 - 17 * Real.pi ^ 2
  have ha_le : a ≤ -67 := by nlinarith [Real.two_le_pi]
  have hgR : ∇ helmholtzLossR θ₀ = (2 * (a + 1) * a) • e0 + (2 * (a + 1)) • e1 := by
    rw [(hasGradientAt_helmholtzLossR θ₀).gradient]
    have h0 : θ₀ 0 = 2 := by simp [θ₀]
    have h1 : θ₀ 1 = 1 := by simp [θ₀]
    rw [h0, h1]; congr 2 <;> [dsimp [a]; dsimp [a]] <;> ring
  have hgB : ∇ helmholtzLossB θ₀ = (0 : ℝ) • e0 + (2 : ℝ) • e1 := by
    rw [(hasGradientAt_helmholtzLossB θ₀).gradient]
    have h1 : θ₀ 1 = 1 := by simp [θ₀]
    rw [h1]; congr 2; ring
  have hconf : AreConflicting (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀) := by
    rw [areConflicting_iff, hgR, hgB, inner_e0_e1]; linarith
  have hnot : ∇ (pinnTotalLoss 1 1 helmholtzLossR helmholtzLossB) θ₀ ∉
      dualCone (gradRayCone (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀)) := by
    rw [gradient_pinnTotalLoss_unit (differentiable_helmholtzLossR θ₀)
      (differentiable_helmholtzLossB θ₀), mem_dualCone_gradRayCone_iff]
    rintro ⟨-, h2⟩
    have hcalc : ⟪∇ helmholtzLossR θ₀ + ∇ helmholtzLossB θ₀, ∇ helmholtzLossB θ₀⟫ =
        4 * (a + 2) := by
      have hsum : ∇ helmholtzLossR θ₀ + ∇ helmholtzLossB θ₀ =
          (2 * (a + 1) * a) • e0 + (2 * (a + 1) + 2) • e1 := by rw [hgR, hgB]; module
      rw [hsum, hgB, inner_e0_e1]; ring
    linarith
  exact ⟨hconf, hnot, dualCone_six_dirs (∇ helmholtzLossR θ₀) (∇ helmholtzLossB θ₀)⟩

/-- Instantiation of the finite-horizon convergence dichotomies and unconditional squared-step
summability on the 2D Helmholtz PINN benchmark. -/
theorem helmholtz_dcgd_convergence_and_summability (T : ℕ) :
    let lam : ℝ := 1 / (2 * helmholtzSmoothConst)
    let eps : ℝ := 1 / 100
    let alpha : ℝ := 1 / 4
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 1]
    ((∃ t ≤ T, IsParetoStationary helmholtzLossR helmholtzLossB
          (dcgdProjRollout helmholtzLossR helmholtzLossB lam eps alpha θ₀ t) ∨
        IsDCGDStopCond helmholtzLossR helmholtzLossB eps alpha
          (dcgdProjRollout helmholtzLossR helmholtzLossB lam eps alpha θ₀ t)) ∨
        ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1),
            ‖∇ (helmholtzLossR + helmholtzLossB)
              (dcgdProjRollout helmholtzLossR helmholtzLossB lam eps alpha θ₀ t)‖ ^ 2 ≤
          4 * ((helmholtzLossR + helmholtzLossB) θ₀ - ⨅ x, (helmholtzLossR + helmholtzLossB) x) /
            (lam * (Real.cos (Real.pi / 2 - alpha)) ^ 2 * (T + 1))) ∧
    ((∃ t ≤ T, IsParetoStationary helmholtzLossR helmholtzLossB
          (dcgdAvgRollout helmholtzLossR helmholtzLossB lam eps alpha θ₀ t) ∨
        IsDCGDStopCond helmholtzLossR helmholtzLossB eps alpha
          (dcgdAvgRollout helmholtzLossR helmholtzLossB lam eps alpha θ₀ t)) ∨
        ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1),
            ‖∇ (helmholtzLossR + helmholtzLossB)
              (dcgdAvgRollout helmholtzLossR helmholtzLossB lam eps alpha θ₀ t)‖ ^ 2 ≤
          4 * ((helmholtzLossR + helmholtzLossB) θ₀ - ⨅ x, (helmholtzLossR + helmholtzLossB) x) /
            (lam * (1 / 2 * Real.cos (Real.pi / 2 - alpha)) ^ 2 * (T + 1))) ∧
    ((∃ t ≤ T, IsParetoStationary helmholtzLossR helmholtzLossB
          (dcgdCenterRollout helmholtzLossR helmholtzLossB lam eps alpha θ₀ t) ∨
        IsDCGDStopCond helmholtzLossR helmholtzLossB eps alpha
          (dcgdCenterRollout helmholtzLossR helmholtzLossB lam eps alpha θ₀ t)) ∨
        ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1),
            ‖∇ (helmholtzLossR + helmholtzLossB)
              (dcgdCenterRollout helmholtzLossR helmholtzLossB lam eps alpha θ₀ t)‖ ^ 2 ≤
          4 * ((helmholtzLossR + helmholtzLossB) θ₀ - ⨅ x, (helmholtzLossR + helmholtzLossB) x) /
            (lam * (Real.cos ((Real.pi - alpha) / 2)) ^ 2 * (T + 1))) ∧
    Summable (fun t ↦ ‖dcgdProjDir
      (∇ helmholtzLossR (dcgdProjRollout helmholtzLossR helmholtzLossB lam 0 0 θ₀ t))
      (∇ helmholtzLossB (dcgdProjRollout helmholtzLossR helmholtzLossB lam 0 0 θ₀ t))‖ ^ 2) ∧
    Summable (fun t ↦ ‖dcgdAvgDir
      (∇ helmholtzLossR (dcgdAvgRollout helmholtzLossR helmholtzLossB lam 0 0 θ₀ t))
      (∇ helmholtzLossB (dcgdAvgRollout helmholtzLossR helmholtzLossB lam 0 0 θ₀ t))‖ ^ 2) ∧
    Summable (fun t ↦ ‖dcgdCenterDir
      (∇ helmholtzLossR (dcgdCenterRollout helmholtzLossR helmholtzLossB lam 0 0 θ₀ t))
      (∇ helmholtzLossB (dcgdCenterRollout helmholtzLossR helmholtzLossB lam 0 0 θ₀ t))‖ ^ 2) := by
  intro lam eps alpha θ₀
  have hL : 0 < helmholtzSmoothConst := by rw [helmholtzSmoothConst_def]; positivity
  have hlam : 0 < lam := by positivity
  have hα0 : 0 < alpha := by norm_num [alpha]
  have hαpi : alpha ≤ Real.pi / 2 := by linarith [Real.two_le_pi, show alpha = 1 / 4 from rfl]
  have hr := differentiable_helmholtzLossR; have hb := differentiable_helmholtzLossB
  have hlp := lipschitz_grad_helmholtzTotalLoss; have hbd := bddBelow_range_helmholtzTotalLoss
  exact ⟨dcgdProjRollout_convergence_nonconvex hr hb hL hlp hlam le_rfl hα0 hαpi hbd,
    dcgdAvgRollout_convergence_nonconvex hr hb hL hlp hlam le_rfl hα0 hαpi hbd,
    dcgdCenterRollout_convergence_nonconvex hr hb hL hlp hlam le_rfl hα0 hαpi hbd,
    dcgdProj_summable_dir_sq hr hb hL hlp hlam le_rfl hbd
      (dcgdProjRollout_succ_zero_threshold _ _ lam θ₀),
    dcgdAvg_summable_dir_sq hr hb hL hlp hlam le_rfl hbd
      (dcgdAvgRollout_succ_zero_threshold _ _ lam θ₀),
    dcgdCenter_summable_dir_sq hr hb hL hlp hlam le_rfl hbd
      (dcgdCenterRollout_succ_zero_threshold _ _ lam θ₀)⟩

end HelmholtzPINN

/-! ### 2. Nonlinear hyperbolic-tangent PINN witness -/

section TanhPINN

/-- Single-unit hyperbolic-tangent neural network `u_θ(x) = θ₁ tanh(θ₀ x)`. -/
noncomputable def tanhNet (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ := θ 1 * Real.tanh (θ 0 * x)

/-- Evaluation formula for `tanhNet`. -/
@[simp, grind =] theorem tanhNet_apply (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    tanhNet θ x = θ 1 * Real.tanh (θ 0 * x) := rfl

/-- First-order ODE residual `u_θ'(x) - 1` computed via `deriv`. -/
noncomputable def tanhResR (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ := deriv (u θ) x - 1

/-- Definitional equality for `tanhResR`. -/
theorem tanhResR_def (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : tanhResR u θ x = deriv (u θ) x - 1 := rfl

/-- Homogeneous Dirichlet boundary residual `u_θ(x)`. -/
def tanhResB (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : ℝ := u θ x

/-- Definitional equality for `tanhResB`. -/
theorem tanhResB_def (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) : tanhResB u θ x = u θ x := rfl

/-- Collocation point `x = 1` for the hyperbolic-tangent PINN witness. -/
noncomputable def tanhCollocPts : Fin 1 → ℝ := fun _ ↦ 1

/-- Definitional equality for `tanhCollocPts`. -/
theorem tanhCollocPts_def : tanhCollocPts = fun _ : Fin 1 ↦ (1 : ℝ) := rfl

/-- Boundary point `x = 1` for the hyperbolic-tangent PINN witness. -/
noncomputable def tanhBdyPts : Fin 1 → ℝ := fun _ ↦ 1

/-- Definitional equality for `tanhBdyPts`. -/
theorem tanhBdyPts_def : tanhBdyPts = fun _ : Fin 1 ↦ (1 : ℝ) := rfl

/-- Residual loss for the hyperbolic-tangent PINN via `pinnMeanSqLoss`. -/
noncomputable def tanhLossR : EuclideanSpace ℝ (Fin 2) → ℝ :=
  pinnMeanSqLoss tanhCollocPts tanhResR tanhNet

/-- Definitional equality for `tanhLossR`. -/
theorem tanhLossR_def : tanhLossR = pinnMeanSqLoss tanhCollocPts tanhResR tanhNet := rfl

/-- Boundary loss for the hyperbolic-tangent PINN via `pinnMeanSqLoss`. -/
noncomputable def tanhLossB : EuclideanSpace ℝ (Fin 2) → ℝ :=
  pinnMeanSqLoss tanhBdyPts tanhResB tanhNet

/-- Definitional equality for `tanhLossB`. -/
theorem tanhLossB_def : tanhLossB = pinnMeanSqLoss tanhBdyPts tanhResB tanhNet := rfl

/-- Exact spatial derivative `u_θ'(x) = θ₁ θ₀ / cosh²(θ₀ x)` of `tanhNet`. -/
theorem deriv_tanhNet (θ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    deriv (tanhNet θ) x = θ 1 * (θ 0 / Real.cosh (θ 0 * x) ^ 2) := by
  have hfun : tanhNet θ = fun t ↦ θ 1 * Real.tanh (θ 0 * t) := funext (tanhNet_apply θ)
  have hlin : HasDerivAt (fun t : ℝ ↦ θ 0 * t) (θ 0) x := by
    simpa using (hasDerivAt_id x).const_mul (θ 0)
  have htanh : HasDerivAt (fun t : ℝ ↦ θ 1 * Real.tanh (θ 0 * t))
      (θ 1 * (1 / Real.cosh (θ 0 * x) ^ 2 * θ 0)) x :=
    ((hasDerivAt_real_tanh (θ 0 * x)).comp x hlin).const_mul (θ 1)
  rw [hfun, htanh.deriv]; ring

private lemma tanhLossR_eq (θ : E2) :
    tanhLossR θ = (θ 1 * (θ 0 / Real.cosh (θ 0) ^ 2) - 1) ^ 2 := by
  rw [tanhLossR_def, pinnMeanSqLoss_apply]; simp [tanhCollocPts, tanhResR, deriv_tanhNet]

private lemma tanhLossB_eq (θ : E2) :
    tanhLossB θ = (θ 1 * Real.tanh (θ 0)) ^ 2 := by
  rw [tanhLossB_def, pinnMeanSqLoss_apply]; simp [tanhBdyPts, tanhResB, tanhNet_apply]

private lemma hasGradientAt_tanhLossR (θ : E2) :
    HasGradientAt tanhLossR
      ((2 * (θ 1 * (θ 0 / Real.cosh (θ 0) ^ 2) - 1) *
          (θ 1 * ((Real.cosh (θ 0) ^ 2 -
            θ 0 * (2 * Real.cosh (θ 0) * Real.sinh (θ 0))) / Real.cosh (θ 0) ^ 4))) • e0 +
        (2 * (θ 1 * (θ 0 / Real.cosh (θ 0) ^ 2) - 1) * (θ 0 / Real.cosh (θ 0) ^ 2)) • e1) θ := by
  have hfun : tanhLossR = fun y : E2 ↦ (y 1 * (y 0 / Real.cosh (y 0) ^ 2) - 1) ^ 2 :=
    funext tanhLossR_eq
  rw [hfun]
  have h1d : HasDerivAt (fun t : ℝ ↦ t / Real.cosh t ^ 2)
      ((1 * Real.cosh (θ 0) ^ 2 - θ 0 * (2 * Real.cosh (θ 0) * Real.sinh (θ 0))) /
        (Real.cosh (θ 0) ^ 2) ^ 2) (θ 0) := by
    have hcosh2 : HasDerivAt (fun t : ℝ ↦ Real.cosh t ^ 2)
        (2 * Real.cosh (θ 0) * Real.sinh (θ 0)) (θ 0) := by
      have hd := (Real.hasDerivAt_cosh (θ 0)).pow 2
      refine hd.congr_deriv ?_; simp
    exact (hasDerivAt_id (θ 0)).fun_div hcosh2 (pow_ne_zero 2 (Real.cosh_pos _).ne')
  have hdiv : HasFDerivAt (fun y : E2 ↦ y 0 / Real.cosh (y 0) ^ 2)
      (((1 * Real.cosh (θ 0) ^ 2 - θ 0 * (2 * Real.cosh (θ 0) * Real.sinh (θ 0))) /
          (Real.cosh (θ 0) ^ 2) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) θ :=
    (h1d.comp_hasFDerivAt θ (hasFDerivAt_coord0 θ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hres := ((hasFDerivAt_coord1 θ).fun_mul hdiv).sub_const 1
  refine hasGradientAt_of_proj2 ((hres.pow 2).congr_fderiv ?_)
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have h4 : (Real.cosh (θ 0) ^ 2) ^ 2 = Real.cosh (θ 0) ^ 4 := by ring
  rw [h4]; ring

private lemma hasGradientAt_tanhLossB (θ : E2) :
    HasGradientAt tanhLossB
      ((2 * (θ 1 * Real.tanh (θ 0)) * (θ 1 / Real.cosh (θ 0) ^ 2)) • e0 +
        (2 * (θ 1 * Real.tanh (θ 0)) * Real.tanh (θ 0)) • e1) θ := by
  have hfun : tanhLossB = fun y : E2 ↦ (y 1 * Real.tanh (y 0)) ^ 2 := funext tanhLossB_eq
  rw [hfun]
  have hprod := (hasFDerivAt_coord1 θ).fun_mul (hasFDerivAt_real_tanh_comp (hasFDerivAt_coord0 θ))
  refine hasGradientAt_of_proj2 ((hprod.pow 2).congr_fderiv ?_)
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Global differentiability of `tanhLossR`. -/
theorem differentiable_tanhLossR : Differentiable ℝ tanhLossR :=
  fun θ ↦ (hasGradientAt_tanhLossR θ).differentiableAt

/-- Global differentiability of `tanhLossB`. -/
theorem differentiable_tanhLossB : Differentiable ℝ tanhLossB :=
  fun θ ↦ (hasGradientAt_tanhLossB θ).differentiableAt

private lemma cosh_log_two : Real.cosh (Real.log 2) = 5 / 4 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

private lemma sinh_log_two : Real.sinh (Real.log 2) = 3 / 4 := by
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

private lemma tanh_log_two : Real.tanh (Real.log 2) = 3 / 5 := by
  rw [Real.tanh_eq_sinh_div_cosh, sinh_log_two, cosh_log_two]; norm_num

/-- Non-vacuity witness for the nonlinear `Real.tanh` PINN at `θ₀ = (log 2, 1)`. -/
theorem tanh_pinn_conflicting_witness :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 2, (1 : ℝ)]
    DifferentiableAt ℝ tanhLossR θ₀ ∧ DifferentiableAt ℝ tanhLossB θ₀ ∧
      AreConflicting (∇ tanhLossR θ₀) (∇ tanhLossB θ₀) ∧
      ¬ IsParetoStationary tanhLossR tanhLossB θ₀ ∧
      ∇ (pinnTotalLoss 1 1 tanhLossR tanhLossB) θ₀ ∉
        dualCone (gradRayCone (∇ tanhLossR θ₀) (∇ tanhLossB θ₀)) ∧
      dcgdProjDir (∇ tanhLossR θ₀) (∇ tanhLossB θ₀) ∈
        dualCone (gradRayCone (∇ tanhLossR θ₀) (∇ tanhLossB θ₀)) ∧
      dcgdAvgDir (∇ tanhLossR θ₀) (∇ tanhLossB θ₀) ∈
        dualCone (gradRayCone (∇ tanhLossR θ₀) (∇ tanhLossB θ₀)) ∧
      dcgdCenterDir (∇ tanhLossR θ₀) (∇ tanhLossB θ₀) ∈
        dualCone (gradRayCone (∇ tanhLossR θ₀) (∇ tanhLossB θ₀)) ∧
      mgdaGrad (∇ tanhLossR θ₀) (∇ tanhLossB θ₀) ∈
        dualCone (gradRayCone (∇ tanhLossR θ₀) (∇ tanhLossB θ₀)) ∧
      pcGradDir (∇ tanhLossR θ₀) (∇ tanhLossB θ₀) ∈
        dualCone (gradRayCone (∇ tanhLossR θ₀) (∇ tanhLossB θ₀)) ∧
      nashMTLGrad (∇ tanhLossR θ₀) (∇ tanhLossB θ₀) ∈
        dualCone (gradRayCone (∇ tanhLossR θ₀) (∇ tanhLossB θ₀)) := by
  intro θ₀
  set a : ℝ := Real.log 2
  have ha_gt : (0.693 : ℝ) < a := lt_trans (by norm_num) Real.log_two_gt_d9
  have ha_lt : a < (0.694 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hθ0 : θ₀ 0 = a := by simp [θ₀, a]
  have hθ1 : θ₀ 1 = 1 := by simp [θ₀]
  set gR0 : ℝ := 2 * ((16 / 25 : ℝ) * a - 1) * (16 / 25 : ℝ) * (1 - (6 / 5 : ℝ) * a)
  set gR1 : ℝ := 2 * ((16 / 25 : ℝ) * a - 1) * (16 / 25 : ℝ) * a
  have hgradR : ∇ tanhLossR θ₀ = gR0 • e0 + gR1 • e1 := by
    rw [(hasGradientAt_tanhLossR θ₀).gradient, hθ0, hθ1, cosh_log_two, sinh_log_two]
    congr 2 <;> [dsimp [gR0]; dsimp [gR1]] <;> ring
  have hgradB : ∇ tanhLossB θ₀ = (96 / 125 : ℝ) • e0 + (18 / 25 : ℝ) • e1 := by
    rw [(hasGradientAt_tanhLossB θ₀).gradient, hθ0, hθ1, cosh_log_two, tanh_log_two]
    congr 2 <;> norm_num
  have hp_hi : ((16 / 25 : ℝ) * a - 1) * a < (-0.555) * 0.693 := by nlinarith
  have hp_lo : (-0.557) * 0.694 < ((16 / 25 : ℝ) * a - 1) * a := by nlinarith
  have hgR0_hi : gR0 < -0.118 := by dsimp [gR0]; nlinarith
  have hgR0_lo : -0.121 < gR0 := by dsimp [gR0]; nlinarith
  have hgR1_hi : gR1 < -0.492 := by dsimp [gR1]; linarith
  have hgR1_lo : -0.495 < gR1 := by dsimp [gR1]; linarith
  have hconf : AreConflicting (∇ tanhLossR θ₀) (∇ tanhLossB θ₀) := by
    rw [areConflicting_iff, hgradR, hgradB, inner_e0_e1]; nlinarith
  have hnot_stat : ¬ IsParetoStationary tanhLossR tanhLossB θ₀ := by
    rintro ⟨α₁, α₂, _, _, hsum, hzero⟩
    have hc0 := congrArg (fun v : E2 ↦ v 0) hzero
    have hc1 := congrArg (fun v : E2 ↦ v 1) hzero
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hgradR, hgradB,
      e0_e1_apply0, e0_e1_apply0, PiLp.zero_apply] at hc0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hgradR, hgradB,
      e0_e1_apply1, e0_e1_apply1, PiLp.zero_apply] at hc1
    have hcomb : α₁ * (gR0 * (18 / 25 : ℝ) - gR1 * (96 / 125 : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hcomb with hα1 | hdet0
    · have hα2 : α₂ = 1 := by linarith
      rw [hα1, hα2, zero_mul, one_mul, zero_add] at hc0; norm_num at hc0
    · nlinarith
  have hnot_dual : ∇ (pinnTotalLoss 1 1 tanhLossR tanhLossB) θ₀ ∉
      dualCone (gradRayCone (∇ tanhLossR θ₀) (∇ tanhLossB θ₀)) := by
    rw [gradient_pinnTotalLoss_unit (differentiable_tanhLossR θ₀) (differentiable_tanhLossB θ₀),
      mem_dualCone_gradRayCone_iff]
    rintro ⟨hleft, -⟩
    have hsum : ∇ tanhLossR θ₀ + ∇ tanhLossB θ₀ =
        (gR0 + 96 / 125) • e0 + (gR1 + 18 / 25) • e1 := by rw [hgradR, hgradB]; module
    rw [hsum, hgradR, inner_e0_e1] at hleft; nlinarith
  exact ⟨differentiable_tanhLossR θ₀, differentiable_tanhLossB θ₀, hconf, hnot_stat, hnot_dual,
    dualCone_six_dirs (∇ tanhLossR θ₀) (∇ tanhLossB θ₀)⟩

end TanhPINN

/-! ### 3. Appendix C.2 Toy Example -/

section ToyExample

/-- First smooth-branch log-barrier objective `f₁` of the Appendix toy example. -/
noncomputable def toyF1 (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (max ((1 / 2 : ℝ) * (-θ 0 - 7) - Real.tanh (-θ 1)) (5 / 1000000 : ℝ)) + 6

/-- Definitional equality for `toyF1`. -/
theorem toyF1_def (θ : EuclideanSpace ℝ (Fin 2)) : toyF1 θ =
    Real.log (max ((1 / 2 : ℝ) * (-θ 0 - 7) - Real.tanh (-θ 1)) (5 / 1000000 : ℝ)) + 6 := rfl

/-- Second smooth-branch log-barrier objective `f₂` of the Appendix toy example. -/
noncomputable def toyF2 (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (max ((1 / 2 : ℝ) * (-θ 0 + 3) - Real.tanh (-θ 1) + 2) (5 / 1000000 : ℝ)) + 6

/-- Definitional equality for `toyF2`. -/
theorem toyF2_def (θ : EuclideanSpace ℝ (Fin 2)) : toyF2 θ =
    Real.log (max ((1 / 2 : ℝ) * (-θ 0 + 3) - Real.tanh (-θ 1) + 2) (5 / 1000000 : ℝ)) + 6 := rfl

/-- First quadratic valley `g₁` of the Appendix toy example. -/
noncomputable def toyG1 (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((-θ 0 + 7) ^ 2 + (1 / 10 : ℝ) * (-θ 1 - 8) ^ 2) / 10 - 20

/-- Definitional equality for `toyG1`. -/
theorem toyG1_def (θ : EuclideanSpace ℝ (Fin 2)) :
    toyG1 θ = ((-θ 0 + 7) ^ 2 + (1 / 10 : ℝ) * (-θ 1 - 8) ^ 2) / 10 - 20 := rfl

/-- Second quadratic valley `g₂` of the Appendix toy example. -/
noncomputable def toyG2 (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((-θ 0 - 7) ^ 2 + (1 / 10 : ℝ) * (-θ 1 - 8) ^ 2) / 10 - 20

/-- Definitional equality for `toyG2`. -/
theorem toyG2_def (θ : EuclideanSpace ℝ (Fin 2)) :
    toyG2 θ = ((-θ 0 - 7) ^ 2 + (1 / 10 : ℝ) * (-θ 1 - 8) ^ 2) / 10 - 20 := rfl

/-- Upper-half-plane weight `c₁(θ) = max(tanh(θ₂ / 2), 0)` of the Appendix toy example. -/
noncomputable def toyC1 (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := max (Real.tanh ((1 / 2 : ℝ) * θ 1)) 0

/-- Definitional equality for `toyC1`. -/
theorem toyC1_def (θ : EuclideanSpace ℝ (Fin 2)) :
    toyC1 θ = max (Real.tanh ((1 / 2 : ℝ) * θ 1)) 0 := rfl

/-- Lower-half-plane weight `c₂(θ) = max(tanh(-θ₂ / 2), 0)` of the Appendix toy example. -/
noncomputable def toyC2 (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := max (Real.tanh (-(1 / 2 : ℝ) * θ 1)) 0

/-- Definitional equality for `toyC2`. -/
theorem toyC2_def (θ : EuclideanSpace ℝ (Fin 2)) :
    toyC2 θ = max (Real.tanh (-(1 / 2 : ℝ) * θ 1)) 0 := rfl

/-- First component loss `L₁ = 2 c₁ f₁ + c₂ g₁` of the Appendix toy example. -/
noncomputable def toyL1 (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * toyC1 θ * toyF1 θ + toyC2 θ * toyG1 θ

/-- Definitional equality for `toyL1`. -/
theorem toyL1_def (θ : EuclideanSpace ℝ (Fin 2)) :
    toyL1 θ = 2 * toyC1 θ * toyF1 θ + toyC2 θ * toyG1 θ := rfl

/-- Second component loss `L₂ = c₁ f₂ + c₂ g₂` of the Appendix toy example. -/
noncomputable def toyL2 (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := toyC1 θ * toyF2 θ + toyC2 θ * toyG2 θ

/-- Definitional equality for `toyL2`. -/
theorem toyL2_def (θ : EuclideanSpace ℝ (Fin 2)) :
    toyL2 θ = toyC1 θ * toyF2 θ + toyC2 θ * toyG2 θ := rfl

/-- Total loss `L₀ = pinnTotalLoss 1 1 L₁ L₂` of the Appendix toy example. -/
noncomputable def toyL0 (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := pinnTotalLoss 1 1 toyL1 toyL2 θ

/-- Definitional equality for `toyL0`. -/
theorem toyL0_def (θ : EuclideanSpace ℝ (Fin 2)) : toyL0 θ = pinnTotalLoss 1 1 toyL1 toyL2 θ := rfl

/-- Global lower boundedness `BddBelow (Set.range toyL0)` for the Appendix toy example. -/
theorem bddBelow_range_toyL0 : BddBelow (Set.range toyL0) := by
  let mf : ℝ := min (Real.log (5 / 1000000 : ℝ) + 6) 0
  refine ⟨3 * mf - 40, ?_⟩; rintro _ ⟨θ, rfl⟩
  have hc1_nonneg : 0 ≤ toyC1 θ := le_max_right _ _
  have hc1_le : toyC1 θ ≤ 1 := max_le (Real.tanh_lt_one _).le zero_le_one
  have hc2_nonneg : 0 ≤ toyC2 θ := le_max_right _ _
  have hc2_le : toyC2 θ ≤ 1 := max_le (Real.tanh_lt_one _).le zero_le_one
  have hf1_ge : mf ≤ toyF1 θ := le_trans (min_le_left _ _) <| by
    rw [toyF1_def]; linarith [Real.log_le_log (by positivity)
      (le_max_right ((1 / 2 : ℝ) * (-θ 0 - 7) - Real.tanh (-θ 1)) (5 / 1000000 : ℝ))]
  have hf2_ge : mf ≤ toyF2 θ := le_trans (min_le_left _ _) <| by
    rw [toyF2_def]; linarith [Real.log_le_log (by positivity)
      (le_max_right ((1 / 2 : ℝ) * (-θ 0 + 3) - Real.tanh (-θ 1) + 2) (5 / 1000000 : ℝ))]
  have hmf_nonpos : mf ≤ 0 := min_le_right _ _
  have hg1_ge : (-20 : ℝ) ≤ toyG1 θ := by rw [toyG1_def]; linarith
    [show 0 ≤ ((-θ 0 + 7) ^ 2 + (1 / 10 : ℝ) * (-θ 1 - 8) ^ 2) / 10 by positivity]
  have hg2_ge : (-20 : ℝ) ≤ toyG2 θ := by rw [toyG2_def]; linarith
    [show 0 ≤ ((-θ 0 - 7) ^ 2 + (1 / 10 : ℝ) * (-θ 1 - 8) ^ 2) / 10 by positivity]
  rw [toyL0_def, pinnTotalLoss_apply, toyL1_def, toyL2_def]; nlinarith

private lemma isOpen_coord1_neg : IsOpen {θ : E2 | θ 1 < 0} :=
  isOpen_Iio.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous

private lemma hasFDerivAt_toyG_gen (s : ℝ) (θ : E2) :
    HasFDerivAt (fun y : E2 ↦ ((-y 0 + s) ^ 2 + (1 / 10 : ℝ) * (-y 1 - 8) ^ 2) / 10 - 20)
      (((θ 0 - s) / 5 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (((θ 1 + 8) / 50 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) θ := by
  have h0 := ((hasFDerivAt_coord0 θ).neg.add_const s).pow 2
  have h1 := (((hasFDerivAt_coord1 θ).neg.sub_const 8).pow 2).const_mul (1 / 10 : ℝ)
  have hsum := ((h0.fun_add h1).const_mul (1 / 10 : ℝ)).sub_const 20
  have heq : (fun y : E2 ↦ ((-y 0 + s) ^ 2 + (1 / 10 : ℝ) * (-y 1 - 8) ^ 2) / 10 - 20) =
      fun y : E2 ↦ (1 / 10 : ℝ) * ((-y 0 + s) ^ 2 + (1 / 10 : ℝ) * (-y 1 - 8) ^ 2) - 20 := by
    ext y; ring
  rw [heq]; refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

private lemma hasGradientAt_toyL_neg (s : ℝ) {L : E2 → ℝ}
    (hL : ∀ {θ : E2}, θ 1 < 0 →
      L θ = Real.tanh (-(1 / 2 : ℝ) * θ 1) *
        (((-θ 0 + s) ^ 2 + (1 / 10 : ℝ) * (-θ 1 - 8) ^ 2) / 10 - 20))
    {θ : E2} (hθ : θ 1 < 0) :
    HasGradientAt L
      ((Real.tanh (-(1 / 2 : ℝ) * θ 1) * ((θ 0 - s) / 5)) • e0 +
        (Real.tanh (-(1 / 2 : ℝ) * θ 1) * ((θ 1 + 8) / 50) -
          (1 / 2 : ℝ) / Real.cosh (-(1 / 2 : ℝ) * θ 1) ^ 2 *
            (((-θ 0 + s) ^ 2 + (1 / 10 : ℝ) * (-θ 1 - 8) ^ 2) / 10 - 20)) • e1) θ := by
  have hc2 := hasFDerivAt_real_tanh_comp ((hasFDerivAt_coord1 θ).const_mul (-(1 / 2 : ℝ)))
  have hprod := hc2.fun_mul (hasFDerivAt_toyG_gen s θ)
  have hmem : ∀ᶠ y in 𝓝 θ, L y = Real.tanh (-(1 / 2 : ℝ) * y 1) *
      (((-y 0 + s) ^ 2 + (1 / 10 : ℝ) * (-y 1 - 8) ^ 2) / 10 - 20) :=
    Filter.eventually_of_mem (isOpen_coord1_neg.mem_nhds hθ) fun y hy ↦ hL hy
  refine hasGradientAt_of_proj2 ((hprod.congr_of_eventuallyEq hmem).congr_fderiv ?_)
  ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma toyL1_eq_on_neg {θ : E2} (hθ : θ 1 < 0) :
    toyL1 θ = Real.tanh (-(1 / 2 : ℝ) * θ 1) *
      (((-θ 0 + 7) ^ 2 + (1 / 10 : ℝ) * (-θ 1 - 8) ^ 2) / 10 - 20) := by
  have hc1 : toyC1 θ = 0 := max_eq_right (real_tanh_neg_of_neg (by linarith)).le
  have hc2 : toyC2 θ = Real.tanh (-(1 / 2 : ℝ) * θ 1) :=
    max_eq_left (real_tanh_pos_of_pos (by linarith)).le
  rw [toyL1_def, hc1, hc2, toyG1_def]; ring

private lemma toyL2_eq_on_neg {θ : E2} (hθ : θ 1 < 0) :
    toyL2 θ = Real.tanh (-(1 / 2 : ℝ) * θ 1) *
      (((-θ 0 + (-7)) ^ 2 + (1 / 10 : ℝ) * (-θ 1 - 8) ^ 2) / 10 - 20) := by
  have hc1 : toyC1 θ = 0 := max_eq_right (real_tanh_neg_of_neg (by linarith)).le
  have hc2 : toyC2 θ = Real.tanh (-(1 / 2 : ℝ) * θ 1) :=
    max_eq_left (real_tanh_pos_of_pos (by linarith)).le
  rw [toyL2_def, hc1, hc2, toyG2_def]; ring

/-- `toyL1` is differentiable on `{θ | θ 1 < 0}`. -/
theorem differentiableOn_toyL1_neg :
    DifferentiableOn ℝ toyL1 {θ : EuclideanSpace ℝ (Fin 2) | θ 1 < 0} := fun _ hθ ↦
  (hasGradientAt_toyL_neg 7 toyL1_eq_on_neg hθ).differentiableAt.differentiableWithinAt

/-- `toyL2` is differentiable on `{θ | θ 1 < 0}`. -/
theorem differentiableOn_toyL2_neg :
    DifferentiableOn ℝ toyL2 {θ : EuclideanSpace ℝ (Fin 2) | θ 1 < 0} := fun _ hθ ↦
  (hasGradientAt_toyL_neg (-7) toyL2_eq_on_neg hθ).differentiableAt.differentiableWithinAt

/-- `toyL0` is differentiable on `{θ | θ 1 < 0}`. -/
theorem differentiableOn_toyL0_neg :
    DifferentiableOn ℝ toyL0 {θ : EuclideanSpace ℝ (Fin 2) | θ 1 < 0} := by
  have hfun : toyL0 = fun θ ↦ 1 * toyL1 θ + 1 * toyL2 θ := by
    ext θ; simp [toyL0_def, pinnTotalLoss_apply]
  rw [hfun]
  exact (differentiableOn_toyL1_neg.const_mul 1).add (differentiableOn_toyL2_neg.const_mul 1)

/-- Concrete witness on the Appendix toy example at `θ₀ = (2, -8)` (`θ₀ 1 < 0`). -/
theorem toy_example_neg_witness :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), -8]
    θ₀ 1 < 0 ∧
      DifferentiableAt ℝ toyL1 θ₀ ∧ DifferentiableAt ℝ toyL2 θ₀ ∧ DifferentiableAt ℝ toyL0 θ₀ ∧
      AreConflicting (∇ toyL1 θ₀) (∇ toyL2 θ₀) ∧
      ∇ toyL0 θ₀ ∉ dualCone (gradRayCone (∇ toyL1 θ₀) (∇ toyL2 θ₀)) ∧
      dcgdProjDir (∇ toyL1 θ₀) (∇ toyL2 θ₀) ∈
        dualCone (gradRayCone (∇ toyL1 θ₀) (∇ toyL2 θ₀)) ∧
      dcgdAvgDir (∇ toyL1 θ₀) (∇ toyL2 θ₀) ∈
        dualCone (gradRayCone (∇ toyL1 θ₀) (∇ toyL2 θ₀)) ∧
      dcgdCenterDir (∇ toyL1 θ₀) (∇ toyL2 θ₀) ∈
        dualCone (gradRayCone (∇ toyL1 θ₀) (∇ toyL2 θ₀)) ∧
      mgdaGrad (∇ toyL1 θ₀) (∇ toyL2 θ₀) ∈
        dualCone (gradRayCone (∇ toyL1 θ₀) (∇ toyL2 θ₀)) ∧
      pcGradDir (∇ toyL1 θ₀) (∇ toyL2 θ₀) ∈
        dualCone (gradRayCone (∇ toyL1 θ₀) (∇ toyL2 θ₀)) ∧
      nashMTLGrad (∇ toyL1 θ₀) (∇ toyL2 θ₀) ∈
        dualCone (gradRayCone (∇ toyL1 θ₀) (∇ toyL2 θ₀)) := by
  intro θ₀
  have hθ0 : θ₀ 0 = 2 := by simp [θ₀]
  have hθ1 : θ₀ 1 = -8 := by simp [θ₀]
  have hneg : θ₀ 1 < 0 := by rw [hθ1]; norm_num
  have hd1 := (hasGradientAt_toyL_neg 7 toyL1_eq_on_neg hneg).differentiableAt
  have hd2 := (hasGradientAt_toyL_neg (-7) toyL2_eq_on_neg hneg).differentiableAt
  have hd0 : DifferentiableAt ℝ toyL0 θ₀ := by
    rw [show toyL0 = pinnTotalLoss 1 1 toyL1 toyL2 from rfl]
    exact differentiableAt_pinnTotalLoss hd1 hd2
  set t : ℝ := Real.tanh 4; set s : ℝ := Real.cosh 4 ^ 2
  have hgrad1 : ∇ toyL1 θ₀ = (-t) • e0 + ((35 / 4 : ℝ) / s) • e1 := by
    rw [(hasGradientAt_toyL_neg 7 toyL1_eq_on_neg hneg).gradient, hθ0, hθ1]
    rw [show -(1 / 2 : ℝ) * (-8 : ℝ) = 4 by norm_num]; congr 2 <;> [ring; (dsimp [s]; ring)]
  have hgrad2 : ∇ toyL2 θ₀ = ((9 / 5 : ℝ) * t) • e0 + ((119 / 20 : ℝ) / s) • e1 := by
    rw [(hasGradientAt_toyL_neg (-7) toyL2_eq_on_neg hneg).gradient, hθ0, hθ1]
    rw [show -(1 / 2 : ℝ) * (-8 : ℝ) = 4 by norm_num]; congr 2 <;> [ring; (dsimp [s]; ring)]
  have hexp4 : (16 : ℝ) < Real.exp 4 := by
    have he2 : (4 : ℝ) < Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_two]
    rw [show (4 : ℝ) = ↑(4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith
  have ht_gt : (9 / 10 : ℝ) < t := by
    dsimp [t]; rw [Real.tanh_eq, Real.exp_neg, lt_div_iff₀ (by positivity)]
    have hinv : (Real.exp 4)⁻¹ < 1 / 16 :=
      (inv_lt_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    nlinarith
  have hs_gt : (64 : ℝ) < s := by
    dsimp [s]; rw [Real.cosh_eq, Real.exp_neg]
    have hinv : 0 < (Real.exp 4)⁻¹ := by positivity
    have hc4 : (8 : ℝ) < (Real.exp 4 + (Real.exp 4)⁻¹) / 2 := by linarith
    nlinarith
  have hinv_s : 0 < 1 / s ∧ 1 / s < 1 / 64 :=
    ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) hs_gt⟩
  have h1s : (35 / 4 : ℝ) / s < 1 / 4 := by rw [div_eq_mul_one_div]; linarith
  have h2s : (119 / 20 : ℝ) / s < 1 / 4 := by rw [div_eq_mul_one_div]; linarith
  have hps1 : 0 < (35 / 4 : ℝ) / s := by positivity
  have hps2 : 0 < (119 / 20 : ℝ) / s := by positivity
  have hconf : AreConflicting (∇ toyL1 θ₀) (∇ toyL2 θ₀) := by
    rw [areConflicting_iff, hgrad1, hgrad2, inner_e0_e1]; nlinarith
  have hnot_dual : ∇ toyL0 θ₀ ∉ dualCone (gradRayCone (∇ toyL1 θ₀) (∇ toyL2 θ₀)) := by
    rw [show toyL0 = pinnTotalLoss 1 1 toyL1 toyL2 from rfl,
      gradient_pinnTotalLoss_unit hd1 hd2, mem_dualCone_gradRayCone_iff]
    rintro ⟨h1, -⟩
    have hsum : ∇ toyL1 θ₀ + ∇ toyL2 θ₀ =
        (-t + (9 / 5 : ℝ) * t) • e0 + ((35 / 4 : ℝ) / s + (119 / 20 : ℝ) / s) • e1 := by
      rw [hgrad1, hgrad2]; module
    rw [hsum, hgrad1, inner_e0_e1] at h1; nlinarith
  exact ⟨hneg, hd1, hd2, hd0, hconf, hnot_dual, dualCone_six_dirs (∇ toyL1 θ₀) (∇ toyL2 θ₀)⟩

end ToyExample

/-! ### 4. Compiling errata counterexamples -/

section ErrataWitnesses

/-- Counterexample showing that the literal Pareto-optimality wording without a strict-improvement
clause is vacuous at `θ' = θ`. -/
theorem exists_paretoOptimal_literal_vacuous :
    ∃ (L_r L_b : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)),
      IsParetoOptimal L_r L_b θ ∧
      ¬ (¬ ∃ θ', L_r θ' ≤ L_r θ ∧ L_b θ' ≤ L_b θ) := by
  let L_r : E2 → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2
  let L_b : E2 → ℝ := fun x ↦ (x 0 - 1) ^ 2 + (x 1) ^ 2
  refine ⟨L_r, L_b, 0, ?_, not_forall_le_and_le_of_refl L_r L_b 0⟩
  rw [isParetoOptimal_iff]; rintro ⟨θ', hR, hB, hlt⟩
  have hR0 : L_r 0 = 0 := by simp [L_r]
  have hB0 : L_b 0 = 1 := by simp [L_b]
  have hθ0 : θ' 0 = 0 := sq_eq_zero_iff.mp <| le_antisymm
    (by linarith [sq_nonneg (θ' 1), show L_r θ' = (θ' 0) ^ 2 + (θ' 1) ^ 2 from rfl]) (sq_nonneg _)
  have hθ1 : θ' 1 = 0 := sq_eq_zero_iff.mp <| le_antisymm
    (by linarith [sq_nonneg (θ' 0), show L_r θ' = (θ' 0) ^ 2 + (θ' 1) ^ 2 from rfl]) (sq_nonneg _)
  have hL_r_eq : L_r θ' = 0 := by simp [L_r, hθ0, hθ1]
  have hL_b_eq : L_b θ' = 1 := by simp [L_b, hθ0, hθ1]
  rcases hlt with h | h <;> linarith

private lemma hasGradientAt_quad_shift (c0 c1 s : ℝ) (x : E2) :
    HasGradientAt (fun y : E2 ↦ c0 * (y 0) ^ 2 + c1 * (y 1 + s) ^ 2)
      ((2 * c0 * x 0) • e0 + (2 * c1 * (x 1 + s)) • e1) x := by
  have h0 := ((hasFDerivAt_coord0 x).pow 2).const_mul c0
  have h1 := (((hasFDerivAt_coord1 x).add_const s).pow 2).const_mul c1
  refine hasGradientAt_of_proj2 ((h0.fun_add h1).congr_fderiv ?_)
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

private lemma quad_shift_perpProj_ne_zero {x : E2} (hx : x 0 ≠ 0) (s : ℝ) (hs : s ≠ 0) :
    let g := ((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 + s)) • e1
    let sum := ((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 + s)) • e1 +
      (((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 - s)) • e1)
    perpProj g sum ≠ 0 := by
  intro g sum hp0
  have hsub := perpProj_eq_sub g sum; rw [hp0, eq_comm, sub_eq_zero] at hsub
  set r : ℝ := ⟪sum, g⟫ / ‖g‖ ^ 2
  have hc0 := congrArg (fun u : E2 ↦ u 0) hsub; have hc1 := congrArg (fun u : E2 ↦ u 1) hsub
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, g, sum] at hc0 hc1
  have hr2 : r = 2 := by
    rcases mul_eq_zero.mp (show (2 - r) * (x 0 / 2) = 0 by linarith) with h2r | hx2
    · linarith
    · exact absurd (by linarith) hx
  rw [hr2] at hc1; exact hs (by linarith)

private lemma subConeG_of_quad_shift_mem_dualCone {x v : E2} (hx : x 0 ≠ 0)
    (hv : v ∈ dualCone (gradRayCone
      (((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 + 1 / 2)) • e1)
      (((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 - 1 / 2)) • e1))) :
    v ∈ subConeG
      (((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 + 1 / 2)) • e1)
      (((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 - 1 / 2)) • e1) := by
  set gR : E2 := ((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 + 1 / 2)) • e1
  set gB : E2 := ((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 - 1 / 2)) • e1
  set p1 : E2 := perpProj gR (gR + gB); set p2 : E2 := perpProj gB (gR + gB)
  have hv' := mem_dualCone_gradRayCone_iff.mp hv
  have hp1_ne : p1 ≠ 0 := quad_shift_perpProj_ne_zero hx (1 / 2) (by norm_num)
  have hp2_ne : p2 ≠ 0 := by
    have h := quad_shift_perpProj_ne_zero hx (-1 / 2) (by norm_num)
    have hgB : gB = ((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 + -1 / 2)) • e1 := by
      dsimp [gB]; congr 2; ring
    have hgR : gR = ((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 - -1 / 2)) • e1 := by
      dsimp [gR]; congr 2; ring
    simpa [p2, hgB, hgR, add_comm] using h
  have hp1_sq_pos : 0 < ‖p1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp1_ne)
  have hp2_sq_pos : 0 < ‖p2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp2_ne)
  set c1 : ℝ := ⟪v, gB⟫ / ‖p1‖ ^ 2; set c2 : ℝ := ⟪v, gR⟫ / ‖p2‖ ^ 2
  refine ⟨c1, c2, div_nonneg hv'.2 hp1_sq_pos.le, div_nonneg hv'.1 hp2_sq_pos.le, ?_⟩
  set w : E2 := v - (c1 • p1 + c2 • p2)
  have hwR : ⟪w, gR⟫ = 0 := by
    have hp1R : ⟪p1, gR⟫ = 0 := inner_perpProj_self gR (gR + gB)
    have hp2R : ⟪p2, gR⟫ = ‖p2‖ ^ 2 := by
      dsimp [p2]; rw [add_comm gR gB, perpProj_add_left, inner_perpProj_left]
    rw [show w = v - (c1 • p1 + c2 • p2) from rfl, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hp1R, hp2R, mul_zero, zero_add]
    dsimp [c2]; field_simp [hp2_sq_pos.ne']; ring
  have hwB : ⟪w, gB⟫ = 0 := by
    have hp2B : ⟪p2, gB⟫ = 0 := inner_perpProj_self gB (gR + gB)
    have hp1B : ⟪p1, gB⟫ = ‖p1‖ ^ 2 := by dsimp [p1]; rw [perpProj_add_left, inner_perpProj_left]
    rw [show w = v - (c1 • p1 + c2 • p2) from rfl, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hp1B, hp2B, mul_zero, add_zero]
    dsimp [c1]; field_simp [hp1_sq_pos.ne']; ring
  have hw1 : w 1 = 0 := by
    have hdiff : ⟪w, gR - gB⟫ = 0 := by rw [inner_sub_right, hwR, hwB, sub_zero]
    have hsub : gR - gB = (1 / 2 : ℝ) • e1 := by
      dsimp [gR, gB]; ext i; fin_cases i
      · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, Fin.isValue]; ring
      · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, Fin.isValue]; ring
    rw [hsub, real_inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial] at hdiff
    linarith
  have hw0 : w 0 = 0 := by
    have hsum : ⟪w, gR + gB⟫ = 0 := by rw [inner_add_right, hwR, hwB, add_zero]
    have hadd : gR + gB = (x 0) • e0 + (x 1) • e1 := by
      dsimp [gR, gB]; ext i; fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          Fin.isValue]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          Fin.isValue]; ring
    rw [hadd, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, conj_trivial,
      conj_trivial] at hsum
    simp only [hw1, one_mul, mul_zero, add_zero] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hx
  exact sub_eq_zero.mp (by ext i; fin_cases i <;> assumption)

/-- Counterexample falsifying the paper's `2 * ((L_r + L_b)(θ₀) - inf (L_r + L_b)) / (λ M (T + 1))`
bound even when `gDual t ∈ subConeG (∇ L_r (θ t)) (∇ L_b (θ t)) ⊆ dualCone` at every step
`t ≤ T`. -/
theorem exists_counterexample_paper_thm_4_5_subConeG :
    ∃ (L_r L_b : EuclideanSpace ℝ (Fin 2) → ℝ) (θ gDual : ℕ → EuclideanSpace ℝ (Fin 2))
      (L_smooth lam M : ℝ) (T : ℕ),
      Differentiable ℝ L_r ∧ Differentiable ℝ L_b ∧ 0 < L_smooth ∧
        (∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ L_smooth * ‖x - y‖) ∧
        0 < lam ∧ lam ≤ 1 / (2 * L_smooth) ∧ 0 < M ∧ BddBelow (Set.range (L_r + L_b)) ∧
        (∀ t ≤ T, θ (t + 1) = θ t - lam • gDual t) ∧
        (∀ t ≤ T, gDual t ∈ subConeG (∇ L_r (θ t)) (∇ L_b (θ t))) ∧
        (∀ t ≤ T, gDual t ∈ dualCone (gradRayCone (∇ L_r (θ t)) (∇ L_b (θ t)))) ∧
        (∀ t ≤ T, 0 ≤ 2 * ⟪∇ (L_r + L_b) (θ t), gDual t⟫ - ‖gDual t‖ ^ 2) ∧
        (∀ t ≤ T, M * ‖∇ (L_r + L_b) (θ t)‖ ≤ ‖gDual t‖) ∧
        (∀ t ≤ T, ¬ IsParetoStationary L_r L_b (θ t)) ∧
        2 * ((L_r + L_b) (θ 0) - ⨅ x, (L_r + L_b) x) / (lam * M * (T + 1)) <
          ((T + 1 : ℝ)⁻¹) * ∑ t ∈ Finset.range (T + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2 := by
  let L_r : E2 → ℝ := fun x ↦ (1 / 4 : ℝ) * (x 0) ^ 2 + (1 / 4 : ℝ) * (x 1 + 1 / 2) ^ 2
  let L_b : E2 → ℝ := fun x ↦ (1 / 4 : ℝ) * (x 0) ^ 2 + (1 / 4 : ℝ) * (x 1 - 1 / 2) ^ 2
  let rotDir : E2 → E2 := fun v ↦
    ((2 / 5 : ℝ) * v 0 - (7 / 10 : ℝ) * v 1) • e0 + ((7 / 10 : ℝ) * v 0 + (2 / 5 : ℝ) * v 1) • e1
  let θ₀ : E2 := WithLp.toLp 2 ![(4 : ℝ), 0]
  let θ : ℕ → E2 := Nat.rec θ₀ fun _ v ↦ v - (1 / 2 : ℝ) • rotDir v
  let gDual : ℕ → E2 := fun t ↦ rotDir (θ t)
  have hLb_eq : L_b = fun y : E2 ↦ (1 / 4 : ℝ) * (y 0) ^ 2 + (1 / 4 : ℝ) * (y 1 + (-1 / 2)) ^ 2 :=
    by ext y; simp only [L_b]; ring
  have hr : Differentiable ℝ L_r := fun x ↦
    (hasGradientAt_quad_shift (1 / 4) (1 / 4) (1 / 2) x).differentiableAt
  have hb : Differentiable ℝ L_b := fun x ↦ by
    rw [hLb_eq]; exact (hasGradientAt_quad_shift (1 / 4) (1 / 4) (-1 / 2) x).differentiableAt
  have hgrad_r : ∀ x : E2, ∇ L_r x =
      ((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 + 1 / 2)) • e1 := fun x ↦ by
    rw [(hasGradientAt_quad_shift (1 / 4) (1 / 4) (1 / 2) x).gradient]; congr 2 <;> ring
  have hgrad_b : ∀ x : E2, ∇ L_b x =
      ((1 / 2 : ℝ) * x 0) • e0 + ((1 / 2 : ℝ) * (x 1 - 1 / 2)) • e1 := fun x ↦ by
    rw [hLb_eq, (hasGradientAt_quad_shift (1 / 4) (1 / 4) (-1 / 2) x).gradient]; congr 2 <;> ring
  have hgrad_add : ∀ x : E2, ∇ (L_r + L_b) x = x := fun x ↦ by
    rw [TauCeti.gradient_add (hr x) (hb x), hgrad_r x, hgrad_b x]
    ext i; fin_cases i <;> simp <;> ring
  have hlip : ∀ x y : E2, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ (1 : ℝ) * ‖x - y‖ :=
    fun x y ↦ by rw [hgrad_add x, hgrad_add y, one_mul]
  have hadd_eval : ∀ x : E2, (L_r + L_b) x =
      (1 / 2 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2 + 1 / 8 := fun x ↦ by
    simp only [Pi.add_apply, L_r, L_b]; ring
  have hbdd : BddBelow (Set.range (L_r + L_b)) :=
    ⟨1 / 8, by rintro _ ⟨x, rfl⟩; rw [hadd_eval]; linarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  have hinf : ⨅ x, (L_r + L_b) x = 1 / 8 := le_antisymm
    ((ciInf_le hbdd 0).trans_eq (by rw [hadd_eval]; simp))
    (le_ciInf fun x ↦ by rw [hadd_eval]; linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  have hrot_inner : ∀ v : E2, ⟪v, rotDir v⟫ = (2 / 5 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
    rw [inner_fin2, norm_sq_fin2]; simp [rotDir]; ring
  have hrot_norm_sq : ∀ v : E2, ‖rotDir v‖ ^ 2 = (13 / 20 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
    rw [norm_sq_fin2, norm_sq_fin2]; simp [rotDir]; ring
  have hstep_norm_sq : ∀ t : ℕ, ‖θ (t + 1)‖ ^ 2 = (61 / 80 : ℝ) * ‖θ t‖ ^ 2 := fun t ↦ by
    rw [show θ (t + 1) = θ t - (1 / 2 : ℝ) • rotDir (θ t) from rfl, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_pow,
      hrot_inner, hrot_norm_sq]; ring
  have hnorm_pow : ∀ t : ℕ, ‖θ t‖ ^ 2 = 16 * (61 / 80 : ℝ) ^ t := fun t ↦ by
    induction t with
    | zero => rw [show θ 0 = θ₀ from rfl, norm_sq_fin2, pow_zero, mul_one]; simp [θ₀]; norm_num
    | succ t ih => rw [hstep_norm_sq t, ih, pow_succ]; ring
  have hx0_pos : ∀ t ≤ 3, 0 < (θ t) 0 := by
    have hθ1 : θ 1 = WithLp.toLp 2 ![(16 / 5 : ℝ), -7 / 5] := by
      ext i; fin_cases i <;> simp [θ, θ₀, rotDir] <;> norm_num
    have hθ2 : θ 2 = WithLp.toLp 2 ![(207 / 100 : ℝ), -56 / 25] := by
      rw [show θ 2 = θ 1 - (1 / 2 : ℝ) • rotDir (θ 1) from rfl, hθ1]
      ext i; fin_cases i <;> simp [rotDir] <;> norm_num
    have hθ3 : θ 3 = WithLp.toLp 2 ![(109 / 125 : ℝ), -5033 / 2000] := by
      rw [show θ 3 = θ 2 - (1 / 2 : ℝ) • rotDir (θ 2) from rfl, hθ2]
      ext i; fin_cases i <;> simp [rotDir] <;> norm_num
    intro t ht; interval_cases t
    · simp [θ, θ₀]
    · rw [hθ1]; simp
    · rw [hθ2]; simp
    · rw [hθ3]; simp
  have hgDual_sub : ∀ t ≤ 3, gDual t ∈ subConeG (∇ L_r (θ t)) (∇ L_b (θ t)) := by
    intro t ht; rw [hgrad_r (θ t), hgrad_b (θ t)]
    refine subConeG_of_quad_shift_mem_dualCone (hx0_pos t ht).ne' ?_
    rw [mem_dualCone_gradRayCone_iff]
    have hnorm_ge : (25 / 16 : ℝ) ≤ ‖θ t‖ ^ 2 := by rw [hnorm_pow t]; interval_cases t <;> norm_num
    have hrot_le : |(rotDir (θ t)) 1| ≤ ‖θ t‖ := le_of_sq_le_nonneg (norm_nonneg _)
      (by rw [sq_abs]; linarith [norm_sq_fin2 (rotDir (θ t)),
        sq_nonneg ((rotDir (θ t)) 0), hrot_norm_sq (θ t), sq_nonneg ‖θ t‖])
    have hn : (5 / 4 : ℝ) ≤ ‖θ t‖ := le_of_sq_le_nonneg (norm_nonneg _) (by linarith)
    have hbound : |(gDual t) 1| ≤ (4 / 5 : ℝ) * ‖θ t‖ ^ 2 := by
      change |(rotDir (θ t)) 1| ≤ (4 / 5 : ℝ) * ‖θ t‖ ^ 2
      nlinarith [abs_nonneg ((rotDir (θ t)) 1), norm_nonneg (θ t)]
    have hdot : ⟪gDual t, θ t⟫ = (2 / 5 : ℝ) * ‖θ t‖ ^ 2 := by
      change ⟪rotDir (θ t), θ t⟫ = _; rw [real_inner_comm, hrot_inner]
    have hg_in : ∀ s : ℝ, ⟪gDual t, ((1 / 2 : ℝ) * (θ t) 0) • e0 +
        ((1 / 2 : ℝ) * ((θ t) 1 + s)) • e1⟫ =
        (1 / 2 : ℝ) * ⟪gDual t, θ t⟫ + (s / 2) * (gDual t) 1 := fun s ↦ by
      rw [inner_fin2, inner_fin2]; simp; ring
    have habs := abs_le.mp hbound
    exact ⟨by rw [hg_in (1 / 2), hdot]; linarith [habs.1],
      by rw [show (θ t) 1 - 1 / 2 = (θ t) 1 + (-1 / 2) by ring, hg_in (-1 / 2), hdot]; linarith
        [habs.2]⟩
  refine ⟨L_r, L_b, θ, gDual, 1, 1 / 2, 4 / 5, 3, hr, hb, one_pos, hlip, by norm_num, by norm_num,
    by norm_num, hbdd, fun _ _ ↦ rfl, hgDual_sub,
    fun t ht ↦ subConeG_subset_dualCone _ _ (hgDual_sub t ht), ?_, ?_, ?_, ?_⟩
  · intro t _; rw [hgrad_add (θ t)]; change 0 ≤ 2 * ⟪θ t, rotDir (θ t)⟫ - ‖rotDir (θ t)‖ ^ 2
    rw [hrot_inner, hrot_norm_sq]; nlinarith [sq_nonneg ‖θ t‖]
  · intro t _; rw [hgrad_add (θ t)]; change (4 / 5 : ℝ) * ‖θ t‖ ≤ ‖rotDir (θ t)‖
    exact le_of_sq_le_nonneg (norm_nonneg _)
      (by rw [mul_pow, hrot_norm_sq]; nlinarith [sq_nonneg ‖θ t‖])
  · intro t ht ⟨α₁, α₂, _, _, hsum, hzero⟩
    have hc0 := congrArg (fun v : E2 ↦ v 0) hzero
    rw [hgrad_r (θ t), hgrad_b (θ t)] at hc0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, PiLp.zero_apply] at hc0
    have hcomb : (α₁ + α₂) * ((1 / 2 : ℝ) * (θ t) 0) = 0 := by linarith
    rw [hsum, one_mul] at hcomb; linarith [hx0_pos t ht]
  · have hL0 : (L_r + L_b) (θ 0) = 65 / 8 := by rw [hadd_eval]; simp [θ, θ₀]; norm_num
    have hsum_eq : ∑ t ∈ Finset.range (3 + 1), ‖∇ (L_r + L_b) (θ t)‖ ^ 2 =
        ∑ t ∈ Finset.range 4, (16 * (61 / 80 : ℝ) ^ t) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [hgrad_add (θ t), hnorm_pow t]
    rw [hinf, hL0, hsum_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; norm_num

/-- Smooth loss counterexample showing `BddBelow (Set.range (L_r + L_b))` and global
`1`-Lipschitz gradient do not imply attainment of `⨅ x, (L_r + L_b) x`. -/
theorem exists_nonattained_inf_smooth_loss :
    ∃ (L_r L_b : EuclideanSpace ℝ (Fin 2) → ℝ),
      Differentiable ℝ L_r ∧ Differentiable ℝ L_b ∧
      (∀ x y, ‖∇ (L_r + L_b) x - ∇ (L_r + L_b) y‖ ≤ (1 : ℝ) * ‖x - y‖) ∧
      BddBelow (Set.range (L_r + L_b)) ∧ (⨅ x, (L_r + L_b) x) = 0 ∧
      ∀ x, (L_r + L_b) x ≠ 0 := by
  let L_r : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.log (1 + Real.exp (-x 0))
  let g1d : ℝ → ℝ := fun s ↦ -(1 + Real.exp s)⁻¹
  have hg1d_diff : Differentiable ℝ g1d :=
    fun s ↦ (Real.differentiableAt_exp.const_add 1).inv (by positivity) |>.neg
  have hg1d_deriv : ∀ s : ℝ, HasDerivAt g1d (Real.exp s / (1 + Real.exp s) ^ 2) s := fun s ↦
    (((Real.hasDerivAt_exp s).const_add 1).inv (by positivity) |>.neg).congr_deriv (by ring)
  have hg1d_lip : ∀ u v : ℝ, |g1d u - g1d v| ≤ |u - v| := fun u v ↦ by
    have hbound : ∀ s ∈ (Set.univ : Set ℝ), ‖deriv g1d s‖ ≤ (1 : ℝ) := fun s _ ↦ by
      rw [(hg1d_deriv s).deriv, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      nlinarith [sq_nonneg (Real.exp s - 1), Real.exp_pos s]
    simpa [Real.norm_eq_abs, abs_sub_comm] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ hg1d_diff s) hbound
        (Set.mem_univ v) (Set.mem_univ u)
  have hhas_r : ∀ x : E2, HasGradientAt L_r (((1 / 2 : ℝ) * g1d (x 0)) • e0 + (0 : ℝ) • e1) x :=
    fun x ↦ by
      have hd := (((hasFDerivAt_coord0 x).neg.exp.const_add 1).log (by positivity)).const_mul
        (1 / 2 : ℝ)
      refine hasGradientAt_of_proj2 (hd.congr_fderiv ?_); ext v
      have heq : -Real.exp (-x 0) / (1 + Real.exp (-x 0)) = g1d (x 0) := by
        dsimp [g1d]; rw [Real.exp_neg]
        field_simp [(Real.exp_pos (x 0)).ne', (by positivity : 1 + Real.exp (x 0) ≠ 0)]; ring
      simp only [add_apply, smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul, zero_mul, add_zero]
      rw [← heq]; ring
  have hr : Differentiable ℝ L_r := fun x ↦ (hhas_r x).differentiableAt
  have hgrad_add : ∀ x : E2, ∇ (L_r + L_r) x = g1d (x 0) • e0 := fun x ↦ by
    rw [TauCeti.gradient_add (hr x) (hr x), (hhas_r x).gradient, zero_smul, add_zero, ← add_smul]
    congr 1; ring
  have hlip : ∀ x y : E2, ‖∇ (L_r + L_r) x - ∇ (L_r + L_r) y‖ ≤ (1 : ℝ) * ‖x - y‖ :=
    fun x y ↦ by
      have he0 : ‖e0‖ = 1 := norm_eq_of_sq_eq zero_le_one (by rw [norm_sq_fin2]; simp)
      rw [hgrad_add x, hgrad_add y, ← sub_smul, norm_smul, Real.norm_eq_abs, he0, mul_one, one_mul]
      exact (hg1d_lip (x 0) (y 0)).trans
        (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (p := 2) (x - y) 0)
  have hpos_val : ∀ x : E2, 0 < (L_r + L_r) x := fun x ↦ by
    have hlog := Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos (-x 0)))
    simp only [Pi.add_apply, L_r]; linarith
  have hbdd : BddBelow (Set.range (L_r + L_r)) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (hpos_val x).le⟩
  have hinf : (⨅ x, (L_r + L_r) x) = 0 := by
    refine le_antisymm ?_ (le_ciInf fun x ↦ (hpos_val x).le)
    have htend : Tendsto (fun n : ℕ ↦ (L_r + L_r) (WithLp.toLp 2 ![(n : ℝ), 0]))
        atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (L_r + L_r) (WithLp.toLp 2 ![(n : ℝ), 0])) =
          Real.log ∘ fun n : ℕ ↦ 1 + Real.exp (-(n : ℝ)) := by
        ext n; simp only [Pi.add_apply, L_r, Matrix.cons_val_zero, Function.comp_apply]; ring
      rw [heq]
      have harg : Tendsto (fun n : ℕ ↦ 1 + Real.exp (-(n : ℝ))) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
      simpa using (Real.continuousAt_log (by norm_num)).tendsto.comp harg
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Eventually.of_forall fun n ↦ ciInf_le hbdd _)
  exact ⟨L_r, L_r, hr, hr, hlip, hbdd, hinf, fun x ↦ (hpos_val x).ne'⟩

/-- Differentiable counterexample falsifying `dcgdCenterDir ∈ subConeG` when gradients are
nonzero and positively collinear. -/
theorem exists_differentiable_dcgdCenterDir_notMem_subConeG :
    ∃ (L_r L_b : EuclideanSpace ℝ (Fin 2) → ℝ) (θ : EuclideanSpace ℝ (Fin 2)),
      Differentiable ℝ L_r ∧ Differentiable ℝ L_b ∧ ∇ L_r θ ≠ 0 ∧ ∇ L_b θ ≠ 0 ∧
      dcgdCenterDir (∇ L_r θ) (∇ L_b θ) ∉ subConeG (∇ L_r θ) (∇ L_b θ) := by
  let L_r : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2; let θ : E2 := e0
  have hr : Differentiable ℝ L_r := fun x ↦
    (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 x).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [L_r])
  have hgrad : ∇ L_r θ = θ := by
    rw [show L_r = fun y : E2 ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 by ext y; simp [L_r],
      TauCeti.gradient_mul_norm_sq_add 1 0 θ, one_smul]
  have hne : θ ≠ 0 := by intro h0; have hc := congrArg (fun v : E2 ↦ v 0) h0; simp [θ] at hc
  refine ⟨L_r, L_r, θ, hr, hr, by rwa [hgrad], by rwa [hgrad], ?_⟩
  rw [dcgdCenterDir_mem_subConeG_iff, hgrad, InnerProductGeometry.angle_self hne]
  exact not_not.mpr rfl

/-- Literal Algorithm 3 pseudocode direction from Appendix E. -/
noncomputable def algProjPseudocodeDir {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (gR gB : E) : E :=
  @ite E (gR + gB ∉ dualCone (gradRayCone gR gB)) (Classical.propDecidable _) (gR + gB)
    (@ite E (gR + gB ∈ dualCone (gradRayCone gR gB) ∧ ⟪gR + gB, gR⟫ < 0)
      (Classical.propDecidable _) (perpProj gR (gR + gB))
      (@ite E (gR + gB ∈ dualCone (gradRayCone gR gB) ∧ ⟪gR + gB, gB⟫ < 0)
        (Classical.propDecidable _) (perpProj gB (gR + gB)) (gR + gB)))

/-- Definitional equality for `algProjPseudocodeDir`. -/
theorem algProjPseudocodeDir_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (gR gB : E) :
    algProjPseudocodeDir gR gB =
      @ite E (gR + gB ∉ dualCone (gradRayCone gR gB)) (Classical.propDecidable _) (gR + gB)
        (@ite E (gR + gB ∈ dualCone (gradRayCone gR gB) ∧ ⟪gR + gB, gR⟫ < 0)
          (Classical.propDecidable _) (perpProj gR (gR + gB))
          (@ite E (gR + gB ∈ dualCone (gradRayCone gR gB) ∧ ⟪gR + gB, gB⟫ < 0)
            (Classical.propDecidable _) (perpProj gB (gR + gB)) (gR + gB))) := rfl

/-- The first `ELSIF` branch of `algProjPseudocodeDir` is unsatisfiable. -/
theorem not_mem_dualCone_and_inner_left_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (gR gB : E) :
    ¬ (gR + gB ∈ dualCone (gradRayCone gR gB) ∧ ⟪gR + gB, gR⟫ < 0) :=
  fun ⟨hmem, hneg⟩ ↦ absurd (mem_dualCone_gradRayCone_iff.mp hmem).1 (not_le_of_gt hneg)

/-- The second `ELSIF` branch of `algProjPseudocodeDir` is unsatisfiable. -/
theorem not_mem_dualCone_and_inner_right_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (gR gB : E) :
    ¬ (gR + gB ∈ dualCone (gradRayCone gR gB) ∧ ⟪gR + gB, gB⟫ < 0) :=
  fun ⟨hmem, hneg⟩ ↦ absurd (mem_dualCone_gradRayCone_iff.mp hmem).2 (not_le_of_gt hneg)

/-- Because both `ELSIF` branches are unsatisfiable, `algProjPseudocodeDir` returns `gR + gB`. -/
theorem algProjPseudocodeDir_eq_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (gR gB : E) : algProjPseudocodeDir gR gB = gR + gB := by
  rw [algProjPseudocodeDir_def]
  by_cases h1 : gR + gB ∈ dualCone (gradRayCone gR gB)
  · have h1' : ¬ (gR + gB ∉ dualCone (gradRayCone gR gB)) := not_not.mpr h1
    simp only [h1', ↓reduceIte, not_mem_dualCone_and_inner_left_neg gR gB,
      not_mem_dualCone_and_inner_right_neg gR gB]
  · simp only [h1, not_false_eq_true, ↓reduceIte]

/-- On every nontrivial complete real inner product space, `algProjPseudocodeDir` fails dual-cone
membership. -/
theorem exists_algProjPseudocodeDir_notMem_dualCone (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ gR gB : E, algProjPseudocodeDir gR gB ∉ dualCone (gradRayCone gR gB) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E); refine ⟨(-2 : ℝ) • v, v, ?_⟩
  rw [algProjPseudocodeDir_eq_add, mem_dualCone_gradRayCone_iff]; rintro ⟨-, h2⟩
  have hcalc : ⟪(-2 : ℝ) • v + v, v⟫ = -‖v‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]

/-- Sharpness at `α = 0`: for every `M > 0`, there exist nonzero gradients `gR, gB` with
`gR + gB ≠ 0`, `angle gR gB < π`, and `‖dir gR gB‖ < M * ‖gR + gB‖` for all three DCGD rules. -/
theorem cor_convergence_algorithm_sharpness_alpha_zero :
    ∀ M : ℝ, 0 < M → ∃ gR gB : EuclideanSpace ℝ (Fin 2),
      gR ≠ 0 ∧ gB ≠ 0 ∧ gR + gB ≠ 0 ∧
      InnerProductGeometry.angle gR gB < Real.pi ∧
      ‖dcgdProjDir gR gB‖ < M * ‖gR + gB‖ ∧
      ‖dcgdAvgDir gR gB‖ < M * ‖gR + gB‖ ∧
      ‖dcgdCenterDir gR gB‖ < M * ‖gR + gB‖ := by
  intro M hM
  let eps : ℝ := min (1 / 2) (M / 4)
  have heps_pos : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps_half : eps ≤ 1 / 2 := min_le_left _ _; have heps_M : eps ≤ M / 4 := min_le_right _ _
  let gR : E2 := WithLp.toLp 2 ![(1 : ℝ), 0]; let gB : E2 := WithLp.toLp 2 ![(-2 : ℝ), 2 * eps]
  have hgR_ne : gR ≠ 0 := by intro h0; have hc := congrArg (fun v : E2 ↦ v 0) h0; simp [gR] at hc
  have hgB_ne : gB ≠ 0 := by intro h0; have hc := congrArg (fun v : E2 ↦ v 0) h0; simp [gB] at hc
  have hsum_ne : gR + gB ≠ 0 := by
    intro h0; have hc := congrArg (fun v : E2 ↦ v 0) h0; simp [gR, gB] at hc; norm_num at hc
  have hang_lt : InnerProductGeometry.angle gR gB < Real.pi := by
    refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi gR gB) fun hpi ↦ ?_
    obtain ⟨-, r, -, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hpi
    have hc1 := congrArg (fun v : E2 ↦ v 1) hr; simp [gR, gB] at hc1; linarith
  have hsum_norm_ge : (1 : ℝ) ≤ ‖gR + gB‖ := le_of_sq_le_nonneg (norm_nonneg _)
    (by rw [norm_sq_fin2]; simp [gR, gB]; nlinarith [sq_nonneg eps])
  have hinner_add_R : ⟪gR + gB, gR⟫ = -1 := by rw [inner_fin2]; simp [gR, gB]; norm_num
  have hpR : perpProj gR (gR + gB) = WithLp.toLp 2 ![(0 : ℝ), 2 * eps] := by
    have hnR : ‖gR‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [gR]
    rw [perpProj_eq_sub, hinner_add_R, hnR]; ext i; fin_cases i <;> simp [gR, gB]; norm_num
  have hproj_norm : ‖dcgdProjDir gR gB‖ = 2 * eps := by
    rw [dcgdProjDir_of_inner_left_neg (by linarith [hinner_add_R]), hpR]
    exact norm_eq_of_sq_eq (by positivity) (by rw [norm_sq_fin2]; simp)
  have hnB_sq : ‖gB‖ ^ 2 = 4 * (1 + eps ^ 2) := by rw [norm_sq_fin2]; simp [gB]; ring
  have hpB_norm : ‖perpProj gB (gR + gB)‖ ≤ eps := by
    rw [perpProj_add_right]
    have hsq : ‖perpProj gB gR‖ ^ 2 = eps ^ 2 / (1 + eps ^ 2) := by
      have hin : ⟪gR, gB⟫ = -2 := by rw [inner_fin2]; simp [gR, gB]
      have hnR : ‖gR‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [gR]
      rw [norm_sq_perpProj, hnR, hin, hnB_sq]; field_simp [(by positivity : 1 + eps ^ 2 ≠ 0)]; ring
    exact le_of_sq_le_nonneg heps_pos.le
      (hsq ▸ div_le_self (sq_nonneg _) (by linarith [sq_nonneg eps]))
  have hnot_dual : gR + gB ∉ dualCone (gradRayCone gR gB) := by
    rw [mem_dualCone_gradRayCone_iff]; rintro ⟨h1, -⟩; linarith [hinner_add_R]
  have havg_norm : ‖dcgdAvgDir gR gB‖ ≤ (3 / 2 : ℝ) * eps := by
    rw [dcgdAvgDir_of_notMem_dualCone hnot_dual, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num)]
    have hpR_norm : ‖perpProj gR (gR + gB)‖ = 2 * eps := by
      rw [← dcgdProjDir_of_inner_left_neg (by linarith [hinner_add_R]), hproj_norm]
    calc (1 / 2 : ℝ) * ‖perpProj gR (gR + gB) + perpProj gB (gR + gB)‖
        ≤ (1 / 2 : ℝ) * (‖perpProj gR (gR + gB)‖ + ‖perpProj gB (gR + gB)‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (2 * eps + eps) := by linarith
      _ = (3 / 2 : ℝ) * eps := by ring
  have hcenter_norm : ‖dcgdCenterDir gR gB‖ < 3 * eps := by
    set s : ℝ := Real.sqrt (1 + eps ^ 2)
    have hs_gt : 1 < s := by
      simpa [s] using Real.sqrt_lt_sqrt (by norm_num) (by linarith [sq_pos_of_pos heps_pos] :
        (1 : ℝ) < 1 + eps ^ 2)
    have hs_lt : s < 2 := by
      have h4 := Real.sqrt_lt_sqrt (by positivity) (by nlinarith [heps_pos, heps_half] :
        1 + eps ^ 2 < (2 : ℝ) ^ 2)
      rwa [Real.sqrt_sq (by norm_num)] at h4
    have hs_sq : s ^ 2 = 1 + eps ^ 2 := Real.sq_sqrt (by positivity)
    have hnR : ‖gR‖ = 1 := norm_eq_of_sq_eq zero_le_one (by rw [norm_sq_fin2]; simp [gR])
    have hnB : ‖gB‖ = 2 * s := norm_eq_of_sq_eq (by positivity)
      (by rw [hnB_sq, mul_pow, hs_sq]; ring)
    have hbis : dcgdBisector gR gB = WithLp.toLp 2 ![1 - 1 / s, eps / s] := by
      rw [dcgdBisector_def, hnR, hnB]
      ext i; fin_cases i <;> simp [gR, gB] <;> field_simp [hs_gt.ne']; ring
    have hbis_sq : ‖dcgdBisector gR gB‖ ^ 2 = 2 * (s - 1) / s := by
      rw [hbis, norm_sq_fin2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have heps_sq : eps ^ 2 = s ^ 2 - 1 := by linarith
      field_simp [hs_gt.ne']; linarith
    have hbis_in : ⟪dcgdBisector gR gB, gR + gB⟫ = (s - 1) * (2 * s + 1) / s := by
      rw [hbis, inner_fin2]
      simp only [PiLp.add_apply, gR, gB, Matrix.cons_val_zero, Matrix.cons_val_one]
      have heps_sq : eps ^ 2 = s ^ 2 - 1 := by linarith
      field_simp [hs_gt.ne']; linarith
    have hcent_sq : ‖dcgdCenterDir gR gB‖ ^ 2 = (s - 1) * (2 * s + 1) ^ 2 / (2 * s) := by
      rw [dcgdCenterDir_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hbis_in, hbis_sq]
      field_simp [(by linarith : s ≠ 0), (by linarith : s - 1 ≠ 0)]
    have hs_sub : s - 1 < eps ^ 2 / 2 := by
      have hfac : (s - 1) * (s + 1) = eps ^ 2 := by linarith
      nlinarith [show (2 : ℝ) < s + 1 by linarith]
    have hfac_lt : (2 * s + 1) ^ 2 / (2 * s) < 25 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [sq_nonneg (s - 2), hs_gt, hs_lt]
    refine lt_of_sq_lt_nonneg (by positivity) ?_; rw [hcent_sq]
    calc (s - 1) * (2 * s + 1) ^ 2 / (2 * s)
        = (s - 1) * ((2 * s + 1) ^ 2 / (2 * s)) := by ring
      _ < (eps ^ 2 / 2) * (25 / 2) := mul_lt_mul' hs_sub.le hfac_lt (by positivity) (by positivity)
      _ < (3 * eps) ^ 2 := by nlinarith [sq_pos_of_pos heps_pos]
  have h3eps_lt : 3 * eps < M * ‖gR + gB‖ := by nlinarith [hM, heps_M, hsum_norm_ge]
  exact ⟨gR, gB, hgR_ne, hgB_ne, hsum_ne, hang_lt, by linarith, by linarith, by linarith⟩

/-- The paper's stopping condition `|cos φ - π| < α` in Appendix A is never satisfied whenever
`α ≤ π - 1`. -/
theorem not_abs_cos_sub_pi_lt :
    ∀ φ α : ℝ, α ≤ Real.pi - 1 → ¬ |Real.cos φ - Real.pi| < α := fun φ α hα hlt ↦ by
  have habs : Real.pi - Real.cos φ ≤ |Real.cos φ - Real.pi| := by
    rw [abs_sub_comm]; exact le_abs_self _
  linarith [Real.cos_le_one φ, Real.two_le_pi]

/-- Counterexample showing `ψ_t < φ_t - π/2` strictly (refuting `ψ_t = φ_t - π/2` in App. A). -/
theorem exists_proj_angle_lt_phi_sub_half_pi :
    ∃ gR gB : EuclideanSpace ℝ (Fin 2),
      ⟪gR + gB, gB⟫ < 0 ∧
      let g_dual := perpProj gB (gR + gB)
      dcgdProjDir gR gB = g_dual ∧
      InnerProductGeometry.angle (gR + gB) g_dual <
        InnerProductGeometry.angle gR gB - Real.pi / 2 := by
  let gR : E2 := WithLp.toLp 2 ![(-2 : ℝ), 2]; let gB : E2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hinner_add_B : ⟪gR + gB, gB⟫ = -1 := by rw [inner_fin2]; simp [gR, gB]; norm_num
  refine ⟨gR, gB, by linarith, dcgdProjDir_of_inner_right_neg (by linarith), ?_⟩
  set g_dual : E2 := perpProj gB (gR + gB)
  have hg_dual : g_dual = WithLp.toLp 2 ![(0 : ℝ), 2] := by
    have hnB : ‖gB‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [gB]
    rw [show g_dual = perpProj gB (gR + gB) from rfl, perpProj_eq_sub, hinner_add_B, hnB]
    ext i; fin_cases i <;> simp [gR, gB]; norm_num
  have hphi : InnerProductGeometry.angle gR gB = 3 * Real.pi / 4 := by
    have hnB : ‖gB‖ = 1 := norm_eq_of_sq_eq zero_le_one (by rw [norm_sq_fin2]; simp [gB])
    have hnR : ‖gR‖ = 2 * Real.sqrt 2 := norm_eq_of_sq_eq (by positivity)
      (by rw [norm_sq_fin2, mul_pow, Real.sq_sqrt (by norm_num)]; simp [gR]; norm_num)
    have hin : ⟪gR, gB⟫ = -2 := by rw [inner_fin2]; simp [gR, gB]
    have hcos_phi : Real.cos (InnerProductGeometry.angle gR gB) = -Real.sqrt 2 / 2 := by
      rw [InnerProductGeometry.cos_angle, hin, hnR, hnB]
      field_simp [(Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 2).ne']
      rw [Real.sq_sqrt (by norm_num)]
    have hcos_34 : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]; ring
    exact Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (hcos_phi.trans hcos_34.symm)
  rw [hphi, show 3 * Real.pi / 4 - Real.pi / 2 = Real.pi / 4 by ring]
  have hn_sum : ‖gR + gB‖ = Real.sqrt 5 := norm_eq_of_sq_eq (by positivity)
    (by rw [norm_sq_fin2, Real.sq_sqrt (by norm_num)]; simp [gR, gB]; norm_num)
  have hn_dual : ‖g_dual‖ = 2 :=
    norm_eq_of_sq_eq (by norm_num) (by rw [hg_dual, norm_sq_fin2]; simp)
  have hin_psi : ⟪gR + gB, g_dual⟫ = 4 := by rw [inner_fin2, hg_dual]; simp [gR, gB]; norm_num
  have hcos_psi : Real.cos (InnerProductGeometry.angle (gR + gB) g_dual) = 2 / Real.sqrt 5 := by
    rw [InnerProductGeometry.cos_angle, hin_psi, hn_sum, hn_dual]
    field_simp [(Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 5).ne']; norm_num
  have hcos_lt :
      Real.cos (Real.pi / 4) < Real.cos (InnerProductGeometry.angle (gR + gB) g_dual) := by
    rw [Real.cos_pi_div_four, hcos_psi]
    exact lt_of_sq_lt_nonneg (by positivity)
      (by rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
  exact (Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩).mp hcos_lt

end ErrataWitnesses

end Papers.arxiv_2409_18426
