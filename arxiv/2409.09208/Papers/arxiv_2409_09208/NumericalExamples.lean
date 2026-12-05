

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kiessling, Sven Leyffer, Charlie
   Vanaret, "A Unified Funnel Restoration SQP Algorithm", arXiv:2409.09208,
   https://arxiv.org/abs/2409.09208. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09208.FunnelMechanism
public import Papers.arxiv_2409_09208.ProblemFormulation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Numerical Parameters, Unconstrained Equivalence, and Case Studies (`powellbs`, `maratos`)

Formalization of Section 6 (*Simulation Results*) of David Kiessling, Sven Leyffer, and Charlie
Vanaret, *A Unified Funnel Restoration SQP Algorithm* (`arXiv:2409.09208`):

1. **Default `Uno` Parameters & Unconstrained (`m = 0`) Equivalence** (`06-results.tex:7, 20-34`,
   `03-unified-abstraction.tex:405-414`): default parameter table (`unoTauBar`, `unoKappaBar`,
   `unoKappa`, `unoDelta`, `unoSigma`, `unoBeta`, `unoFilterBeta`), global feasibility-convergence
   instantiation, contraction factor `199 / 200`, and proof that when `m = 0`, constraint violation
   and models vanish, switching reduces to `0 ≤ predObjRed`, and both funnel-SQP and filter-SQP
   reduce to the unconstrained Armijo test `σ * predObjRed ≤ actualObjRed`.
2. **Case Study 1 — `powellbs`** (`06-results.tex:179-189`): smooth formulation (`powellbsObj`,
   `powellbsCon`, `powellbsConFun`), gradients, linear independence at `powellbsInit = (0, 1)`,
   initial `ℓ₁` infeasibility `1 + (exp(-1) - 10⁻⁴) > 1`, unique linearized Newton step
   `powellbsNewtonStep` (`d₀ = 10⁻⁴`), failure of switching at every infeasible point when
   `0 ≤ dᵀ W d` (only `h`-type steps occur), and residual `< 1 / 50` at `(1.1 × 10⁻⁵, 9.1)`.
3. **Case Study 2 — `maratos` Effect & Iteration Tables** (`06-results.tex:198-256`,
   `02-preliminary.tex:8, 23`): smooth formulation (`maratosObj`, `maratosCon`, `maratosConFun`),
   gradients, Hessians, and scaled Lagrangian Hessian `(4 - 2λ) I` (`I` at KKT multiplier
   `λ = 3 / 2` of `x* = (1, 0)` and `7 I` at `λ = -3 / 2`), symbolic Maratos effect along the unit
   circle `(cos t, sin t)` for `sin t ≠ 0`, exact damped-step polynomials and Armijo thresholds in
   `α`, and concrete verification of the iteration tables at `(√2 / 2, √2 / 2)` (`l = 0, 1`
   rejected vs `l ≥ 2` accepted for `W = I`, while `10⁻⁴` Hessian regularization makes `α = 1 / 2`
   acceptable).

## Main declarations

- **Default `Uno` parameters and unconstrained (`m = 0`) equivalence**:
  `Optimization.unoTauBar`, `Optimization.unoKappaBar`, `Optimization.unoKappa`,
  `Optimization.unoDelta`, `Optimization.unoSigma`, `Optimization.unoBeta`,
  `Optimization.unoFilterBeta`, `Optimization.uno_funnel_contraction_factor`,
  `Optimization.uno_max_funnel_contraction_factor`,
  `Optimization.uno_tendsto_violation_zero_of_optimality_accepted_seq`,
  `Optimization.funnelViolation_fin_zero`, `Optimization.ncoInfeasibility_fin_zero`,
  `Optimization.funnelSwitching_fin_zero_iff`, `Optimization.funnelSwitching_fin_zero_of_model_le`,
  `Optimization.funnelOptimalityAccepted_fin_zero_iff`,
  `Optimization.funnelOptimalityAccepted_fin_zero_iff_armijo`,
  `Optimization.funnelNextWidth_fin_zero_of_nonneg_pred`,
  `Optimization.funnel_iff_filter_armijo_fin_zero`.
- **Case study 1 (`powellbs`)**:
  `Optimization.powellbsObj`, `Optimization.powellbsCon`, `Optimization.powellbsConFun`,
  `Optimization.powellbsInit`, `Optimization.powellbsNewtonStep`, `Optimization.powellbsApproxOpt`,
  `Optimization.contDiff_powellbsObj`, `Optimization.contDiff_powellbsCon`,
  `Optimization.gradient_powellbsConFun_zero`, `Optimization.gradient_powellbsConFun_one`,
  `Optimization.linearIndependent_gradient_powellbsConFun_init`,
  `Optimization.ncoInfeasibility_powellbsInit`, `Optimization.one_lt_ncoInfeasibility_powellbsInit`,
  `Optimization.powellbs_linearized_eq_zero_iff`,
  `Optimization.not_funnelSwitching_powellbs_of_infeasible`,
  `Optimization.ncoInfeasibility_powellbsApproxOpt_lt`.
- **Case study 2 (`maratos`) and concrete table verification**:
  `Optimization.maratosObj`, `Optimization.maratosCon`, `Optimization.maratosConFun`,
  `Optimization.maratosCirclePt`, `Optimization.maratosUnitStep`, `Optimization.maratosInit`,
  `Optimization.maratosInitStep`, `Optimization.contDiff_maratosObj`,
  `Optimization.contDiff_maratosCon`, `Optimization.gradient_maratosObj`,
  `Optimization.hessianMatrix_maratosObj`, `Optimization.gradient_maratosConFun`,
  `Optimization.hessianMatrix_maratosConFun`, `Optimization.scaledLagrangianHessian_maratos`,
  `Optimization.scaledLagrangianHessian_maratos_three_halves`,
  `Optimization.scaledLagrangianHessian_maratos_neg_three_halves`,
  `Optimization.isNCOKKT_maratos_opt`, `Optimization.isMinOn_maratosObj_opt`,
  `Optimization.funnelObjModel_maratosCirclePt_sub`,
  `Optimization.isMinOn_funnelObjModel_maratosUnitStep`,
  `Optimization.maratosUnitStep_eq_of_model_le`, `Optimization.norm_maratosUnitStep`,
  `Optimization.funnelPredObjRed_maratosUnitStep`, `Optimization.funnelSwitching_maratosUnitStep`,
  `Optimization.funnelViolation_maratos_fullStep`,
  `Optimization.funnelActualObjRed_maratosUnitStep`,
  `Optimization.not_funnelOptimalityAccepted_maratosUnitStep`,
  `Optimization.not_funnelStepAccepted_maratosUnitStep`,
  `Optimization.maratos_quad_armijo_iff`, `Optimization.maratos_ls_armijo_iff`,
  `Optimization.norm_scaledLagrangianGrad_maratosInit`, `Optimization.maratosInit_fullStep_values`,
  `Optimization.maratosInit_half_and_quarter_step_values`,
  `Optimization.maratosInit_dyadic_accepted_iff`,
  `Optimization.maratosInit_regularized_halfStep_accepted`.

## Source correspondence

- `06-results.tex`: line 7 (unconstrained `m = 0` equivalence),
  lines 20–34 (`\label{tab:implementation_parameters}`), lines 179–189 (`powellbs`), and
  lines 198–256 (`maratos`, `\label{tab:maratos_tr_funnel_sqp}`,
  `\label{tab:maratos_ls_funnel_sqp}`).
- `02-preliminary.tex`: lines 8, 23
  (`\label{eq:lagrangian-hessian}`).

## Formalization notes

In `06-results.tex` (lines 203, 205, 208), two typographical slips appear in prose/display (neither
affecting the numerical logs in Tables 2–3):
1. Line 203 writes $x_1^2 + x_1^2 - 1 = 0$ for the unit-circle constraint $x_1^2 + x_2^2 - 1 = 0$
   of Fletcher, Leyffer, and Toint (2006), confirmed by lines 202 and 205.
2. Lines 205 and 208 write $\lambda = -3 / 2$ ("with our notation"), matching Fletcher et al.'s
   $+ \lambda^\top c$ convention rather than `02-preliminary.tex` lines 8 and 23
   ($\mathcal{L} = \rho f - \lambda^\top c - \mu^\top x$), where the KKT multiplier at
   $x^* = (1, 0)$ is $\lambda^* = +3 / 2$ ($W_1(x, 3 / 2) = I$, matching `7.65e-01` in Tables 2–3,
   whereas $\lambda = -3 / 2$ gives $W_1(x, -3 / 2) = 7 I$).
-/

@[expose] public section

open Filter Matrix Optimization Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2409_09208

section PlanarCalculusHelpers

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev R1 := EuclideanSpace ℝ (Fin 1)

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i

private lemma toDual_vec2 (a b : ℝ) :
    InnerProductSpace.toDual ℝ R2 !₂[a, b] = a • proj2 0 + b • proj2 1 := by
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, add_apply, smul_apply, proj2, EuclideanSpace.proj,
    PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  ring

private lemma gradient_of_hasFDerivAt2 {φ : R2 → ℝ} {a b : ℝ} {x : R2}
    (h : HasFDerivAt φ (a • proj2 0 + b • proj2 1) x) : ∇ φ x = !₂[a, b] := by
  rw [← toDual_vec2] at h; exact (hasGradientAt_iff_hasFDerivAt.2 h).gradient

private def isoQuad2 (a b₀ b₁ c₀ : ℝ) (y : R2) : ℝ :=
  a * (y 0 ^ 2 + y 1 ^ 2) + b₀ * y 0 + b₁ * y 1 + c₀

private lemma contDiff_isoQuad2 (a b₀ b₁ c₀ : ℝ) : ContDiff ℝ ⊤ (isoQuad2 a b₀ b₁ c₀) :=
  ((contDiff_const.mul (((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2))).add
    (contDiff_const.mul (proj2 0).contDiff) |>.add
    (contDiff_const.mul (proj2 1).contDiff)).add contDiff_const

private lemma hasFDerivAt_coord_sq2 (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ y i ^ 2) ((2 * x i) • proj2 i) x := by
  have hfun : (fun y : R2 ↦ y i ^ 2) = fun y : R2 ↦ y i * y i := funext fun y ↦ sq (y i)
  rw [hfun]
  refine ((proj2 i).hasFDerivAt.mul (proj2 i).hasFDerivAt).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, proj2, EuclideanSpace.proj, PiLp.proj_apply,
    smul_eq_mul]; ring

private lemma hasFDerivAt_isoQuad2 (a b₀ b₁ c₀ : ℝ) (x : R2) :
    HasFDerivAt (isoQuad2 a b₀ b₁ c₀)
      ((2 * a * x 0 + b₀) • proj2 0 + (2 * a * x 1 + b₁) • proj2 1) x := by
  have htot := ((((hasFDerivAt_coord_sq2 0 x).add (hasFDerivAt_coord_sq2 1 x)).const_mul a).add
    ((proj2 0).hasFDerivAt.const_mul b₀) |>.add ((proj2 1).hasFDerivAt.const_mul b₁)).add_const c₀
  refine htot.congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, proj2, EuclideanSpace.proj, PiLp.proj_apply,
    smul_eq_mul]; ring

private lemma gradient_isoQuad2 (a b₀ b₁ c₀ : ℝ) (x : R2) :
    ∇ (isoQuad2 a b₀ b₁ c₀) x = !₂[2 * a * x 0 + b₀, 2 * a * x 1 + b₁] :=
  gradient_of_hasFDerivAt2 (hasFDerivAt_isoQuad2 a b₀ b₁ c₀ x)

private lemma hessianMatrix_isoQuad2 (a b₀ b₁ c₀ : ℝ) (x : R2) :
    hessianMatrix (isoQuad2 a b₀ b₁ c₀) x = (2 * a) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let L : R2 →L[ℝ] StrongDual ℝ R2 :=
    (2 * a) • (InnerProductSpace.toDual ℝ R2).toContinuousLinearMap
  have hfd : fderiv ℝ (isoQuad2 a b₀ b₁ c₀) =
      fun y : R2 ↦ L y + InnerProductSpace.toDual ℝ R2 !₂[b₀, b₁] := by
    ext y v; rw [(hasFDerivAt_isoQuad2 a b₀ b₁ c₀ y).fderiv]
    change ((2 * a * y 0 + b₀) • proj2 0 + (2 * a * y 1 + b₁) • proj2 1) v =
      (2 * a) * (InnerProductSpace.toDual ℝ R2 y v) + InnerProductSpace.toDual ℝ R2 !₂[b₀, b₁] v
    simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      proj2, EuclideanSpace.proj, PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]; ring
  have hfd2 : fderiv ℝ (fderiv ℝ (isoQuad2 a b₀ b₁ c₀)) x = L := by
    rw [hfd]; exact (L.hasFDerivAt.add_const _).fderiv
  ext j k; rw [hessianMatrix_apply, hfd2]
  fin_cases j <;> fin_cases k <;>
    simp [L, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

end PlanarCalculusHelpers

/-! ### 1. Default `Uno` Parameters and Unconstrained (`m = 0`) Equivalence -/

section UnoParametersAndUnconstrained

/-- Default `Uno` initial funnel width floor `τ̄ = 100`. -/
def unoTauBar : ℝ := 100
theorem unoTauBar_def : unoTauBar = 100 := rfl
theorem unoTauBar_pos : 0 < unoTauBar := by norm_num [unoTauBar_def]

/-- Default `Uno` initial funnel inflation factor `κ̄ = 1.25 = 5 / 4`. -/
noncomputable def unoKappaBar : ℝ := 5 / 4
theorem unoKappaBar_def : unoKappaBar = 5 / 4 := rfl
theorem one_lt_unoKappaBar : 1 < unoKappaBar := by norm_num [unoKappaBar_def]

/-- Default `Uno` funnel width convex-combination parameter `κ = 0.5 = 1 / 2`. -/
noncomputable def unoKappa : ℝ := 1 / 2
theorem unoKappa_def : unoKappa = 1 / 2 := rfl
theorem unoKappa_pos : 0 < unoKappa := by norm_num [unoKappa_def]
theorem unoKappa_lt_one : unoKappa < 1 := by norm_num [unoKappa_def]
theorem unoKappa_mem_Ioo : unoKappa ∈ Set.Ioo (0 : ℝ) 1 := ⟨unoKappa_pos, unoKappa_lt_one⟩

/-- Default `Uno` switching parameter `δ = 0.999 = 999 / 1000`. -/
noncomputable def unoDelta : ℝ := 999 / 1000
theorem unoDelta_def : unoDelta = 999 / 1000 := rfl
theorem unoDelta_pos : 0 < unoDelta := by norm_num [unoDelta_def]
theorem unoDelta_lt_one : unoDelta < 1 := by norm_num [unoDelta_def]
theorem unoDelta_mem_Ioo : unoDelta ∈ Set.Ioo (0 : ℝ) 1 := ⟨unoDelta_pos, unoDelta_lt_one⟩

/-- Default `Uno` Armijo sufficient-decrease slope `σ = 10⁻⁴ = 1 / 10000`. -/
noncomputable def unoSigma : ℝ := 1 / 10000
theorem unoSigma_def : unoSigma = 1 / 10000 := rfl
theorem unoSigma_pos : 0 < unoSigma := by norm_num [unoSigma_def]
theorem unoSigma_lt_one : unoSigma < 1 := by norm_num [unoSigma_def]
theorem unoSigma_mem_Ioo : unoSigma ∈ Set.Ioo (0 : ℝ) 1 := ⟨unoSigma_pos, unoSigma_lt_one⟩

/-- Default `Uno` funnel sufficient-decrease factor `β = 0.99 = 99 / 100`. -/
noncomputable def unoBeta : ℝ := 99 / 100
theorem unoBeta_def : unoBeta = 99 / 100 := rfl
theorem unoBeta_pos : 0 < unoBeta := by norm_num [unoBeta_def]
theorem unoBeta_lt_one : unoBeta < 1 := by norm_num [unoBeta_def]
theorem unoBeta_mem_Ioo : unoBeta ∈ Set.Ioo (0 : ℝ) 1 := ⟨unoBeta_pos, unoBeta_lt_one⟩

/-- Default `Uno` filter envelope factor `β_filter = 0.999 = 999 / 1000`. -/
noncomputable def unoFilterBeta : ℝ := 999 / 1000
theorem unoFilterBeta_def : unoFilterBeta = 999 / 1000 := rfl
theorem unoFilterBeta_mem_Ioo : unoFilterBeta ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor <;> norm_num [unoFilterBeta_def]

/-- Exact funnel contraction factor `1 - (1 - unoBeta) * (1 - unoKappa) = 199 / 200` (`0.995`). -/
theorem uno_funnel_contraction_factor :
    1 - (1 - unoBeta) * (1 - unoKappa) = 199 / 200 := by norm_num [unoBeta_def, unoKappa_def]

/-- Exact Gould-type envelope contraction factor `max unoBeta (1 - unoKappa * (1 - unoBeta)) =
199 / 200`. -/
theorem uno_max_funnel_contraction_factor :
    max unoBeta (1 - unoKappa * (1 - unoBeta)) = 199 / 200 := by
  norm_num [unoBeta_def, unoKappa_def]

/-- Global convergence to feasibility instantiated directly at `Uno`'s default parameters. -/
theorem uno_tendsto_violation_zero_of_optimality_accepted_seq {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ → ℝ}
    (hτ0 : τ 0 = funnelInitWidth unoTauBar unoKappaBar (funnelViolation c (x 0)))
    (hx_step : ∀ k, x (k + 1) = x k + d k)
    (h_acc : ∀ k, funnelOptimalityAccepted unoBeta unoDelta unoSigma (τ k)
      (funnelViolation c (x k)) (funnelViolation c (x (k + 1)))
      (funnelPredObjRed f (W k) (x k) (d k)) (funnelActualObjRed f (x k) (d k)))
    (h_f_width : ∀ k, funnelSwitching unoDelta (funnelPredObjRed f (W k) (x k) (d k))
      (funnelViolation c (x k)) → τ (k + 1) = τ k)
    (h_h_width : ∀ k, ¬ funnelSwitching unoDelta (funnelPredObjRed f (W k) (x k) (d k))
      (funnelViolation c (x k)) →
      τ (k + 1) = funnelUpdateWidth unoKappa (τ k) (funnelViolation c (x (k + 1))))
    (hf_bdd : BddBelow (Set.range fun k ↦ f (x k))) :
    Filter.Tendsto (fun k ↦ funnelViolation c (x k)) Filter.atTop (nhds 0) :=
  tendsto_violation_zero_of_optimality_accepted_seq unoBeta_pos unoBeta_lt_one unoKappa_pos
    unoKappa_lt_one unoSigma_pos unoDelta_pos one_lt_unoKappaBar.le hτ0 hx_step h_acc
    h_f_width h_h_width hf_bdd

theorem funnelViolation_fin_zero {E : Type*} (c : Fin 0 → E → ℝ) (x : E) :
    funnelViolation c x = 0 := by simp [funnelViolation_apply]

@[simp, grind =]
theorem ncoInfeasibility_fin_zero {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 0)) (x : EuclideanSpace ℝ (Fin n)) :
    ncoInfeasibility c x = 0 := by simp [ncoInfeasibility_def, l1VecNorm_def]

theorem funnelConstraintModel_fin_zero {n : ℕ}
    (c : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    funnelConstraintModel c x d = 0 := by simp [funnelConstraintModel_apply]

theorem funnelPredViolationRed_fin_zero {n : ℕ}
    (c : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    funnelPredViolationRed c x d = 0 := by simp [funnelPredViolationRed_eq]

theorem funnelActualViolationRed_fin_zero {E : Type*} [Add E] (c : Fin 0 → E → ℝ) (x d : E) :
    funnelActualViolationRed c x d = 0 := by simp [funnelActualViolationRed_apply]

/-- When `m = 0`, the funnel switching condition reduces to `0 ≤ predObjRed` for any `δ`. -/
theorem funnelSwitching_fin_zero_iff {E : Type*} (c : Fin 0 → E → ℝ) (δ predObjRed : ℝ) (x : E) :
    funnelSwitching δ predObjRed (funnelViolation c x) ↔ 0 ≤ predObjRed := by
  simp [funnelSwitching_iff]

/-- When `m = 0`, any step `d` satisfying `funnelObjModel f W x d ≤ funnelObjModel f W x 0` has
`0 ≤ funnelPredObjRed f W x d` and satisfies `funnelSwitching` for every `δ : ℝ`. -/
theorem funnelSwitching_fin_zero_of_model_le {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin 0 → EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ) {x d : EuclideanSpace ℝ (Fin n)}
    (hmod : funnelObjModel f W x d ≤ funnelObjModel f W x 0) :
    0 ≤ funnelPredObjRed f W x d ∧
      funnelSwitching δ (funnelPredObjRed f W x d) (funnelViolation c x) := by
  have hpred : 0 ≤ funnelPredObjRed f W x d := by rw [funnelPredObjRed_def]; linarith
  exact ⟨hpred, (funnelSwitching_fin_zero_iff c δ _ x).2 hpred⟩

/-- Exact characterization of `Optimization.funnelOptimalityAccepted` when `m = 0` and `0 ≤ τ`. -/
theorem funnelOptimalityAccepted_fin_zero_iff {E : Type*} [Add E]
    (c : Fin 0 → E → ℝ) {β δ σ τ predObjRed actualObjRed : ℝ} (hτ : 0 ≤ τ) (x d : E) :
    funnelOptimalityAccepted β δ σ τ (funnelViolation c x) (funnelViolation c (x + d))
        predObjRed actualObjRed ↔
      (0 ≤ predObjRed ∧ σ * predObjRed ≤ actualObjRed) ∨ (predObjRed < 0 ∧ 0 ≤ β * τ) := by
  simp [funnelOptimalityAccepted_iff, hτ]

/-- When `m = 0`, `0 ≤ τ`, and `0 ≤ predObjRed`, funnel optimality acceptance reduces identically
to the unconstrained Armijo condition `σ * predObjRed ≤ actualObjRed`. -/
theorem funnelOptimalityAccepted_fin_zero_iff_armijo {E : Type*} [Add E]
    (c : Fin 0 → E → ℝ) {β δ σ τ predObjRed actualObjRed : ℝ} (hτ : 0 ≤ τ)
    (hpred : 0 ≤ predObjRed) (x d : E) :
    funnelOptimalityAccepted β δ σ τ (funnelViolation c x) (funnelViolation c (x + d))
        predObjRed actualObjRed ↔ σ * predObjRed ≤ actualObjRed := by
  rw [funnelOptimalityAccepted_fin_zero_iff c hτ x d]
  simp [hpred, not_lt_of_ge hpred]

/-- When `m = 0` and `0 ≤ predObjRed`, `Optimization.funnelNextWidth` in `.optimality` leaves `τ`
unchanged. -/
theorem funnelNextWidth_fin_zero_of_nonneg_pred {E : Type*} [Add E]
    (c : Fin 0 → E → ℝ) (subFeas : Prop) (β δ κ dNorm τ hResto : ℝ) {predObjRed : ℝ}
    (hpred : 0 ≤ predObjRed) (x d : E) :
    funnelNextWidth .optimality subFeas β δ κ dNorm τ hResto (funnelViolation c x)
        (funnelViolation c (x + d)) predObjRed = τ :=
  funnelNextWidth_of_f_step subFeas ((funnelSwitching_fin_zero_iff c δ predObjRed x).2 hpred)

/-- Unconstrained (`m = 0`) equivalence between funnel-SQP and filter-SQP step acceptance when
`0 ≤ τ`, `0 ≤ βFilter * hMax`, and `0 ≤ predObjRed`. -/
theorem funnel_iff_filter_armijo_fin_zero {E : Type*} [Add E]
    (c : Fin 0 → E → ℝ) {β δ σ τ βFilter γ hMax predObjRed actualObjRed fTrial : ℝ}
    (hτ : 0 ≤ τ) (hhMax : 0 ≤ βFilter * hMax) (hpred : 0 ≤ predObjRed) (x d : E) :
    funnelOptimalityAccepted β δ σ τ (funnelViolation c x) (funnelViolation c (x + d))
        predObjRed actualObjRed ↔
      filterAcceptable βFilter γ ∅ (funnelViolation c (x + d)) fTrial ∧
        filterHMaxAcceptable βFilter hMax (funnelViolation c (x + d)) ∧
        σ * predObjRed ≤ actualObjRed := by
  rw [funnelOptimalityAccepted_fin_zero_iff_armijo c hτ hpred x d]
  simp [filterHMaxAcceptable_iff, hhMax]

end UnoParametersAndUnconstrained

/-! ### 2. Case Study 1: `powellbs` (`06-results.tex:179-189`) -/

section PowellBadlyScaled

/-- Constant zero objective `f(x) = 0` of the `powellbs` test problem on `ℝ²`. -/
def powellbsObj : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
theorem powellbsObj_def : powellbsObj = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) := rfl
@[simp, grind =] theorem powellbsObj_apply (x : EuclideanSpace ℝ (Fin 2)) : powellbsObj x = 0 := rfl

/-- Equality constraint map `c(x) = (10000 x₀ x₁ - 1, exp(-x₀) + exp(-x₁) - 1.0001)` of
`powellbs`. -/
noncomputable def powellbsCon (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[10000 * x 0 * x 1 - 1, Real.exp (-x 0) + Real.exp (-x 1) - 10001 / 10000]
theorem powellbsCon_def (x : EuclideanSpace ℝ (Fin 2)) :
    powellbsCon x =
      !₂[10000 * x 0 * x 1 - 1, Real.exp (-x 0) + Real.exp (-x 1) - 10001 / 10000] := rfl
@[simp, grind =] theorem powellbsCon_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    powellbsCon x 0 = 10000 * x 0 * x 1 - 1 := rfl
@[simp, grind =] theorem powellbsCon_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    powellbsCon x 1 = Real.exp (-x 0) + Real.exp (-x 1) - 10001 / 10000 := rfl

/-- Indexed scalar equality constraints `j ↦ (x ↦ powellbsCon x j)` of `powellbs`. -/
noncomputable def powellbsConFun : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j x ↦ powellbsCon x j
theorem powellbsConFun_def (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    powellbsConFun j x = powellbsCon x j := rfl
@[simp, grind =] theorem powellbsConFun_apply (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    powellbsConFun j x = powellbsCon x j := rfl

/-- Identification of `funnelViolation powellbsConFun` with `ncoInfeasibility powellbsCon`. -/
theorem funnelViolation_powellbsConFun_eq (x : EuclideanSpace ℝ (Fin 2)) :
    funnelViolation powellbsConFun x = ncoInfeasibility powellbsCon x := by
  simp [funnelViolation_apply, ncoInfeasibility_def, l1VecNorm_def]

/-- Initial iterate `x⁽⁰⁾ = (0, 1)` of `powellbs`. -/
noncomputable def powellbsInit : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
theorem powellbsInit_def : powellbsInit = !₂[(0 : ℝ), 1] := rfl
@[simp, grind =] theorem powellbsInit_apply_zero : powellbsInit 0 = 0 := rfl
@[simp, grind =] theorem powellbsInit_apply_one : powellbsInit 1 = 1 := rfl

/-- Exact linearized Newton step `d = (10⁻⁴, 1 - e / 5000)` of `powellbs` at `powellbsInit`. -/
noncomputable def powellbsNewtonStep : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / 10000, 1 - Real.exp 1 / 5000]
theorem powellbsNewtonStep_def :
    powellbsNewtonStep = !₂[(1 / 10000 : ℝ), 1 - Real.exp 1 / 5000] := rfl
@[simp, grind =] theorem powellbsNewtonStep_apply_zero : powellbsNewtonStep 0 = 1 / 10000 := rfl
@[simp, grind =] theorem powellbsNewtonStep_apply_one :
    powellbsNewtonStep 1 = 1 - Real.exp 1 / 5000 := rfl

/-- Approximate optimal point `(1.1 × 10⁻⁵, 9.1)` of `powellbs`. -/
noncomputable def powellbsApproxOpt : EuclideanSpace ℝ (Fin 2) := !₂[11 / 1000000, 91 / 10]
theorem powellbsApproxOpt_def : powellbsApproxOpt = !₂[(11 / 1000000 : ℝ), 91 / 10] := rfl
@[simp, grind =] theorem powellbsApproxOpt_apply_zero : powellbsApproxOpt 0 = 11 / 1000000 := rfl
@[simp, grind =] theorem powellbsApproxOpt_apply_one : powellbsApproxOpt 1 = 91 / 10 := rfl

/-- `powellbsObj` is smooth (`C^∞`). -/
theorem contDiff_powellbsObj : ContDiff ℝ ⊤ powellbsObj := contDiff_const

/-- `powellbsCon` is smooth (`C^∞`) on `ℝ²`. -/
theorem contDiff_powellbsCon : ContDiff ℝ ⊤ powellbsCon := by
  refine contDiff_euclidean_iff.2 fun j ↦ ?_
  fin_cases j
  · exact ((contDiff_const.mul (proj2 0).contDiff).mul (proj2 1).contDiff).sub contDiff_const
  · exact ((Real.contDiff_exp.comp (proj2 0).contDiff.neg).add
      (Real.contDiff_exp.comp (proj2 1).contDiff.neg)).sub contDiff_const

/-- Each scalar constraint `powellbsConFun j` is smooth (`C^∞`). -/
theorem contDiff_powellbsConFun (j : Fin 2) : ContDiff ℝ ⊤ (powellbsConFun j) :=
  (contDiff_euclidean_iff.1 contDiff_powellbsCon) j

@[simp]
theorem gradient_powellbsObj (x : EuclideanSpace ℝ (Fin 2)) : ∇ powellbsObj x = 0 := by
  have heq : powellbsObj = isoQuad2 0 0 0 0 := by ext y; simp [isoQuad2]
  rw [heq, gradient_isoQuad2]; ext i; fin_cases i <;> simp

/-- Exact gradient `∇ (powellbsConFun 0) x = (10000 x₁, 10000 x₀)`. -/
theorem gradient_powellbsConFun_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (powellbsConFun 0) x = !₂[10000 * x 1, 10000 * x 0] := by
  have hd := (((proj2 0).hasFDerivAt (x := x).const_mul 10000).mul
    ((proj2 1).hasFDerivAt (x := x))).sub_const (1 : ℝ)
  refine gradient_of_hasFDerivAt2 (hd.congr_fderiv ?_)
  ext v; simp only [add_apply, smul_apply, proj2, EuclideanSpace.proj, PiLp.proj_apply,
    smul_eq_mul]; ring

/-- Exact gradient `∇ (powellbsConFun 1) x = (-exp(-x₀), -exp(-x₁))`. -/
theorem gradient_powellbsConFun_one (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (powellbsConFun 1) x = !₂[-Real.exp (-x 0), -Real.exp (-x 1)] := by
  have he0 : HasFDerivAt (fun y : R2 ↦ Real.exp (-y 0)) ((-Real.exp (-x 0)) • proj2 0) x := by
    refine ((Real.hasDerivAt_exp (-x 0)).comp_hasFDerivAt x
      ((proj2 0).hasFDerivAt.neg)).congr_fderiv ?_
    ext v; simp only [smul_apply, neg_apply, proj2, smul_eq_mul]; ring
  have he1 : HasFDerivAt (fun y : R2 ↦ Real.exp (-y 1)) ((-Real.exp (-x 1)) • proj2 1) x := by
    refine ((Real.hasDerivAt_exp (-x 1)).comp_hasFDerivAt x
      ((proj2 1).hasFDerivAt.neg)).congr_fderiv ?_
    ext v; simp only [smul_apply, neg_apply, proj2, smul_eq_mul]; ring
  exact gradient_of_hasFDerivAt2 ((he0.add he1).sub_const (10001 / 10000 : ℝ))

/-- At `powellbsInit = (0, 1)`, `∇ (powellbsConFun 0) powellbsInit = (10000, 0)`. -/
theorem gradient_powellbsConFun_zero_init :
    ∇ (powellbsConFun 0) powellbsInit = !₂[10000, 0] := by
  rw [gradient_powellbsConFun_zero]; ext i; fin_cases i <;> simp

/-- At `powellbsInit = (0, 1)`, `∇ (powellbsConFun 1) powellbsInit = (-1, -exp(-1))`. -/
theorem gradient_powellbsConFun_one_init :
    ∇ (powellbsConFun 1) powellbsInit = !₂[-1, -Real.exp (-1)] := by
  rw [gradient_powellbsConFun_one]; ext i; fin_cases i <;> simp

/-- Linear independence of the constraint gradients of `powellbs` at `powellbsInit = (0, 1)`. -/
theorem linearIndependent_gradient_powellbsConFun_init :
    LinearIndependent ℝ (fun j : Fin 2 ↦ ∇ (powellbsConFun j) powellbsInit) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h1 : a 1 = 0 := by
    have hc1 := congr_arg (fun v : R2 ↦ v 1) ha
    simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      gradient_powellbsConFun_zero_init, gradient_powellbsConFun_one_init, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, mul_zero, zero_add, mul_neg, neg_eq_zero] at hc1
    exact (mul_eq_zero.mp hc1).resolve_right (Real.exp_ne_zero _)
  have h0 : a 0 = 0 := by
    have hc0 := congr_arg (fun v : R2 ↦ v 0) ha
    simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      gradient_powellbsConFun_zero_init, gradient_powellbsConFun_one_init, Matrix.cons_val_zero,
      smul_eq_mul, h1, zero_mul, add_zero] at hc0
    linarith
  intro j; fin_cases j <;> assumption

private lemma one_fourth_le_exp_neg_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf
  rw [← Real.exp_add] at hsq; norm_num at hsq; exact hsq

/-- Exact initial `ℓ₁` infeasibility `1 + (exp(-1) - 1 / 10000)` at `powellbsInit`. -/
theorem ncoInfeasibility_powellbsInit :
    ncoInfeasibility powellbsCon powellbsInit = 1 + (Real.exp (-1) - 1 / 10000) := by
  rw [ncoInfeasibility_def, l1VecNorm_def, Fin.sum_univ_two]
  have h0 : powellbsCon powellbsInit 0 = -1 := by simp
  have h1 : powellbsCon powellbsInit 1 = Real.exp (-1) - 1 / 10000 := by simp; ring
  rw [h0, h1, abs_neg, abs_one, abs_of_nonneg (by linarith [one_fourth_le_exp_neg_one])]

/-- Initial infeasibility of `powellbs` at `(0, 1)` strictly exceeds `1`. -/
theorem one_lt_ncoInfeasibility_powellbsInit :
    1 < ncoInfeasibility powellbsCon powellbsInit := by
  rw [ncoInfeasibility_powellbsInit]; linarith [one_fourth_le_exp_neg_one]

/-- Unique solution of the linearized equality constraints of `powellbs` at `powellbsInit`:
`c_j(x⁽⁰⁾) + ⟨∇c_j(x⁽⁰⁾), d⟩ = 0` for `j = 0, 1` holds iff `d = powellbsNewtonStep`. -/
theorem powellbs_linearized_eq_zero_iff (d : EuclideanSpace ℝ (Fin 2)) :
    (∀ j : Fin 2, powellbsConFun j powellbsInit + ⟪∇ (powellbsConFun j) powellbsInit, d⟫_ℝ = 0) ↔
      d = powellbsNewtonStep := by
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    rw [powellbsConFun_apply, powellbsCon_apply_zero, gradient_powellbsConFun_zero_init,
      EuclideanSpace.inner_eq_star_dotProduct] at h0
    simp only [powellbsInit_apply_zero, powellbsInit_apply_one, mul_zero, zero_mul, zero_sub,
      star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_zero] at h0
    have hd0 : d 0 = 1 / 10000 := by linarith
    rw [powellbsConFun_apply, powellbsCon_apply_one, gradient_powellbsConFun_one_init,
      EuclideanSpace.inner_eq_star_dotProduct] at h1
    simp only [powellbsInit_apply_zero, powellbsInit_apply_one, neg_zero, Real.exp_zero,
      star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hd0] at h1
    have hmul : Real.exp (-1) * d 1 = Real.exp (-1) - 1 / 5000 := by linarith
    have hd1 : d 1 = 1 - Real.exp 1 / 5000 := by
      linear_combination Real.exp 1 * hmul + (1 - d 1) * hexp
    ext i; fin_cases i <;> simp [hd0, hd1]
  · rintro rfl j
    fin_cases j
    · change powellbsConFun 0 powellbsInit +
        ⟪∇ (powellbsConFun 0) powellbsInit, powellbsNewtonStep⟫_ℝ = 0
      rw [powellbsConFun_apply, powellbsCon_apply_zero, gradient_powellbsConFun_zero_init,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]
    · change powellbsConFun 1 powellbsInit +
        ⟪∇ (powellbsConFun 1) powellbsInit, powellbsNewtonStep⟫_ℝ = 0
      rw [powellbsConFun_apply, powellbsCon_apply_one, gradient_powellbsConFun_one_init,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [powellbsInit_apply_zero, powellbsInit_apply_one, neg_zero, Real.exp_zero,
        star_trivial, dotProduct, Fin.sum_univ_two, powellbsNewtonStep_apply_zero,
        powellbsNewtonStep_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (1 / 5000 : ℝ) * hexp

/-- At `powellbsInit`, `powellbsNewtonStep` predicts full violation reduction. -/
theorem funnelPredViolationRed_powellbsNewtonStep :
    funnelPredViolationRed powellbsConFun powellbsInit powellbsNewtonStep =
      ncoInfeasibility powellbsCon powellbsInit := by
  rw [funnelPredViolationRed_eq_funnelViolation_of_linearized powellbsConFun
    ((powellbs_linearized_eq_zero_iff powellbsNewtonStep).2 rfl),
    funnelViolation_powellbsConFun_eq]

/-- Because `powellbsObj = 0`, at every infeasible point `x` and step `d` with `0 ≤ dᵀ W d` and
`0 < δ`, switching fails (`¬ funnelSwitching`): only `h`-type steps can be accepted. -/
theorem not_funnelSwitching_powellbs_of_infeasible {W : Matrix (Fin 2) (Fin 2) ℝ}
    {x d : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hδ : 0 < δ)
    (hW : 0 ≤ d.ofLp ⬝ᵥ (W *ᵥ d.ofLp)) (hinf : ncoInfeasibility powellbsCon x ≠ 0) :
    ¬ funnelSwitching δ (funnelPredObjRed powellbsObj W x d)
        (funnelViolation powellbsConFun x) := by
  rw [funnelSwitching_iff, funnelViolation_powellbsConFun_eq, funnelPredObjRed_eq,
    gradient_powellbsObj, inner_zero_left, sub_zero]
  have hpos : 0 < ncoInfeasibility powellbsCon x :=
    lt_of_le_of_ne (ncoInfeasibility_nonneg powellbsCon x) (Ne.symm hinf)
  nlinarith [mul_pos hδ (sq_pos_of_pos hpos)]

/-- At `powellbsApproxOpt = (1.1 × 10⁻⁵, 9.1)`, `powellbsApproxOpt ∈ nonnegOrthant 2` and
`ncoInfeasibility powellbsCon powellbsApproxOpt < 1 / 50`. -/
theorem ncoInfeasibility_powellbsApproxOpt_lt :
    powellbsApproxOpt ∈ nonnegOrthant 2 ∧
      ncoInfeasibility powellbsCon powellbsApproxOpt < 1 / 50 := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [powellbsApproxOpt_def], ?_⟩
  rw [ncoInfeasibility_def, l1VecNorm_def, Fin.sum_univ_two]
  have hc0 : powellbsCon powellbsApproxOpt 0 = 1 / 1000 := by
    simp [powellbsCon_apply_zero]; norm_num
  have hexp0_lo : 1 - 11 / 1000000 ≤ Real.exp (-(11 / 1000000 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(11 / 1000000 : ℝ))]
  have hexp0_hi : Real.exp (-(11 / 1000000 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hexp1_pos : 0 < Real.exp (-(91 / 10 : ℝ)) := Real.exp_pos _
  have hexp1_hi : Real.exp (-(91 / 10 : ℝ)) ≤ 1 / 512 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : (2 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) h2 9
    have he9 : (Real.exp 1) ^ 9 = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
    have h91 : (512 : ℝ) ≤ Real.exp (91 / 10) :=
      (by linarith [show (2 : ℝ) ^ 9 = 512 by norm_num] : (512 : ℝ) ≤ Real.exp 9).trans
        (Real.exp_le_exp.2 (by norm_num))
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 h91
  have hc1_abs : |powellbsCon powellbsApproxOpt 1| < 1 / 500 := by
    rw [powellbsCon_apply_one, powellbsApproxOpt_apply_zero, powellbsApproxOpt_apply_one, abs_lt]
    constructor <;> linarith
  rw [hc0, show |(1 / 1000 : ℝ)| = 1 / 1000 by norm_num]; linarith

end PowellBadlyScaled

/-! ### 3. Case Study 2: `maratos` Effect and Iteration Tables (`06-results.tex:198-256`) -/

section MaratosEffect

/-- Objective function `f(x) = 2 (x₀² + x₁² - 1) - x₀` of the `maratos` test problem on `ℝ²`. -/
def maratosObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * (x 0 ^ 2 + x 1 ^ 2 - 1) - x 0
theorem maratosObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    maratosObj x = 2 * (x 0 ^ 2 + x 1 ^ 2 - 1) - x 0 := rfl
@[simp, grind =] theorem maratosObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    maratosObj x = 2 * (x 0 ^ 2 + x 1 ^ 2 - 1) - x 0 := rfl

/-- Unit-circle equality constraint map `c(x) = (x₀² + x₁² - 1)` of `maratos` valued in `ℝ¹`. -/
noncomputable def maratosCon (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2 - 1]
theorem maratosCon_def (x : EuclideanSpace ℝ (Fin 2)) :
    maratosCon x = WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2 - 1] := rfl
@[simp, grind =] theorem maratosCon_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    maratosCon x 0 = x 0 ^ 2 + x 1 ^ 2 - 1 := rfl

/-- Indexed scalar equality constraint `fun _ x ↦ x₀² + x₁² - 1` of `maratos`. -/
def maratosConFun : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0 ^ 2 + x 1 ^ 2 - 1
theorem maratosConFun_def (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    maratosConFun j x = x 0 ^ 2 + x 1 ^ 2 - 1 := rfl
@[simp, grind =] theorem maratosConFun_apply (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    maratosConFun j x = x 0 ^ 2 + x 1 ^ 2 - 1 := rfl

/-- Evaluation `funnelViolation maratosConFun x = |x₀² + x₁² - 1|`. -/
theorem funnelViolation_maratosConFun_eq (x : EuclideanSpace ℝ (Fin 2)) :
    funnelViolation maratosConFun x = |x 0 ^ 2 + x 1 ^ 2 - 1| := by simp [funnelViolation_apply]

/-- Bridge `funnelViolation maratosConFun x = ncoInfeasibility maratosCon x`. -/
theorem funnelViolation_maratosConFun_eq_ncoInfeasibility (x : EuclideanSpace ℝ (Fin 2)) :
    funnelViolation maratosConFun x = ncoInfeasibility maratosCon x := by
  simp [funnelViolation_apply, ncoInfeasibility_def, l1VecNorm_def]

private lemma maratosObj_eq_isoQuad2 : maratosObj = isoQuad2 2 (-1) 0 (-2) := by
  ext x; simp only [maratosObj_apply, isoQuad2]; ring

private lemma maratosConFun_zero_eq_isoQuad2 : maratosConFun 0 = isoQuad2 1 0 0 (-1) := by
  ext x; simp only [maratosConFun_apply, isoQuad2]; ring

/-- `maratosObj` is smooth (`C^∞`) on `ℝ²`. -/
theorem contDiff_maratosObj : ContDiff ℝ ⊤ maratosObj := by
  rw [maratosObj_eq_isoQuad2]; exact contDiff_isoQuad2 2 (-1) 0 (-2)

/-- `maratosCon` is smooth (`C^∞`) on `ℝ²`. -/
theorem contDiff_maratosCon : ContDiff ℝ ⊤ maratosCon := by
  refine contDiff_euclidean_iff.2 fun j ↦ ?_
  fin_cases j; change ContDiff ℝ ⊤ (maratosConFun 0)
  rw [maratosConFun_zero_eq_isoQuad2]; exact contDiff_isoQuad2 1 0 0 (-1)

/-- Exact gradient `∇ maratosObj x = (4 x₀ - 1, 4 x₁)`. -/
theorem gradient_maratosObj (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ maratosObj x = !₂[4 * x 0 - 1, 4 * x 1] := by
  rw [maratosObj_eq_isoQuad2, gradient_isoQuad2]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]; ring
  · change 2 * 2 * x 1 + 0 = 4 * x 1; ring

/-- Exact Hessian `hessianMatrix maratosObj x = 4 • I₂`. -/
theorem hessianMatrix_maratosObj (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix maratosObj x = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [maratosObj_eq_isoQuad2, hessianMatrix_isoQuad2]; norm_num

/-- Exact gradient `∇ (maratosConFun 0) x = (2 x₀, 2 x₁)`. -/
theorem gradient_maratosConFun (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (maratosConFun 0) x = !₂[2 * x 0, 2 * x 1] := by
  rw [maratosConFun_zero_eq_isoQuad2, gradient_isoQuad2]; ext i; fin_cases i <;> simp

/-- Exact Hessian `hessianMatrix (maratosConFun 0) x = 2 • I₂`. -/
theorem hessianMatrix_maratosConFun (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (maratosConFun 0) x = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [maratosConFun_zero_eq_isoQuad2, hessianMatrix_isoQuad2]; norm_num

/-- Exact scaled Lagrangian Hessian `W₁(x, λ) = (4 - 2λ) • I₂` of `maratos`. -/
theorem scaledLagrangianHessian_maratos (x : EuclideanSpace ℝ (Fin 2)) (lam : ℝ) :
    scaledLagrangianHessian maratosObj maratosCon x 1 (WithLp.toLp 2 ![lam]) =
      (4 - 2 * lam) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hc0 : (fun y : R2 ↦ maratosCon y 0) = maratosConFun 0 := rfl
  rw [scaledLagrangianHessian_def, Fintype.sum_unique, Fin.default_eq_zero, hc0,
    hessianMatrix_maratosObj, hessianMatrix_maratosConFun]
  change (1 : ℝ) • (4 : ℝ) • 1 - lam • (2 : ℝ) • 1 = (4 - 2 * lam) • 1
  rw [one_smul, smul_smul, mul_comm lam 2, ← sub_smul]

/-- At `λ = 3 / 2`, the scaled Lagrangian Hessian of `maratos` equals `I₂`. -/
theorem scaledLagrangianHessian_maratos_three_halves (x : EuclideanSpace ℝ (Fin 2)) :
    scaledLagrangianHessian maratosObj maratosCon x 1 (WithLp.toLp 2 ![3 / 2]) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [scaledLagrangianHessian_maratos]; norm_num

/-- At `λ = -3 / 2`, the scaled Lagrangian Hessian of `maratos` equals `7 • I₂`. -/
theorem scaledLagrangianHessian_maratos_neg_three_halves (x : EuclideanSpace ℝ (Fin 2)) :
    scaledLagrangianHessian maratosObj maratosCon x 1 (WithLp.toLp 2 ![-3 / 2]) =
      (7 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [scaledLagrangianHessian_maratos]; norm_num

/-- `x* = (1, 0)` satisfies `IsNCOKKT` for `maratos` with `λ* = 3 / 2` and `μ* = 0`, together with
`IsNCOMFCQ`. -/
theorem isNCOKKT_maratos_opt :
    IsNCOKKT maratosObj maratosCon !₂[1, 0] (WithLp.toLp 2 ![3 / 2]) 0 ∧
      IsNCOMFCQ maratosCon !₂[1, 0] := by
  have hc0 : (fun y : R2 ↦ maratosCon y 0) = maratosConFun 0 := rfl
  have hfeas : IsNCOFeasible maratosCon !₂[1, 0] := by
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num⟩
    ext j; fin_cases j; simp
  have hstat : scaledLagrangianGrad maratosObj maratosCon !₂[1, 0] 1 (WithLp.toLp 2 ![3 / 2]) 0 =
      0 := by
    rw [scaledLagrangianGrad_def, Fintype.sum_unique, Fin.default_eq_zero, hc0,
      gradient_maratosObj, gradient_maratosConFun]
    ext i; fin_cases i <;> simp; norm_num
  have hkkt : IsNCOKKT maratosObj maratosCon !₂[1, 0] (WithLp.toLp 2 ![3 / 2]) 0 :=
    ⟨hstat, hfeas.1, hfeas.2, fun _ ↦ le_rfl, by ext i; simp⟩
  have hmfcq : IsNCOMFCQ maratosCon !₂[1, 0] := by
    refine ⟨hfeas, ?_, !₂[0, 1], fun j ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro a ha j; fin_cases j; dsimp
      have hv0 := congr_arg (fun v : R2 ↦ v 0) ha
      simp only [Fintype.sum_unique, Fin.default_eq_zero, hc0, gradient_maratosConFun,
        PiLp.smul_apply, PiLp.zero_apply, Matrix.cons_val_zero, smul_eq_mul] at hv0
      linarith
    · fin_cases j
      change ⟪∇ (maratosConFun 0) !₂[1, 0], !₂[0, 1]⟫_ℝ = 0
      rw [gradient_maratosConFun, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]
    · fin_cases i
      · exact False.elim (by simp at hi)
      · simp
  exact ⟨hkkt, hmfcq⟩

/-- `x* = (1, 0)` globally minimizes `maratosObj` over `ncoFeasibleSet maratosCon`. -/
theorem isMinOn_maratosObj_opt :
    IsMinOn maratosObj (ncoFeasibleSet maratosCon) !₂[1, 0] := by
  intro x hx
  have hcircle : x 0 ^ 2 + x 1 ^ 2 - 1 = 0 := by
    simpa using congr_arg (fun z : R1 ↦ z 0) hx.1
  have hx0_le : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1)]
  change maratosObj !₂[1, 0] ≤ maratosObj x
  simp only [maratosObj_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hcircle]; linarith

/-! #### General Symbolic Maratos Effect on the Unit Circle -/

/-- Feasible unit-circle point `x(t) = (cos t, sin t)`. -/
noncomputable def maratosCirclePt (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos t, Real.sin t]
theorem maratosCirclePt_def (t : ℝ) : maratosCirclePt t = !₂[Real.cos t, Real.sin t] := rfl
@[simp, grind =] theorem maratosCirclePt_apply_zero (t : ℝ) :
    maratosCirclePt t 0 = Real.cos t := rfl
@[simp, grind =] theorem maratosCirclePt_apply_one (t : ℝ) :
    maratosCirclePt t 1 = Real.sin t := rfl

/-- Exact unit SQP step `d(t) = (sin² t, -sin t cos t)` at `maratosCirclePt t` with `W = I₂`. -/
noncomputable def maratosUnitStep (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin t ^ 2, -Real.sin t * Real.cos t]
theorem maratosUnitStep_def (t : ℝ) :
    maratosUnitStep t = !₂[Real.sin t ^ 2, -Real.sin t * Real.cos t] := rfl
@[simp, grind =] theorem maratosUnitStep_apply_zero (t : ℝ) :
    maratosUnitStep t 0 = Real.sin t ^ 2 := rfl
@[simp, grind =] theorem maratosUnitStep_apply_one (t : ℝ) :
    maratosUnitStep t 1 = -Real.sin t * Real.cos t := rfl

theorem maratosConFun_circlePt (j : Fin 1) (t : ℝ) :
    maratosConFun j (maratosCirclePt t) = 0 := by simp [Real.cos_sq_add_sin_sq]

theorem funnelViolation_maratosCirclePt (t : ℝ) :
    funnelViolation maratosConFun (maratosCirclePt t) = 0 := by simp [funnelViolation_apply]

theorem maratosObj_circlePt (t : ℝ) :
    maratosObj (maratosCirclePt t) = -Real.cos t := by simp [Real.cos_sq_add_sin_sq]

/-- `maratosUnitStep t` satisfies the linearized equality constraint at `maratosCirclePt t`. -/
theorem maratos_linearized_unitStep (t : ℝ) :
    maratosConFun 0 (maratosCirclePt t) +
      ⟪∇ (maratosConFun 0) (maratosCirclePt t), maratosUnitStep t⟫_ℝ = 0 := by
  rw [maratosConFun_circlePt, zero_add, gradient_maratosConFun,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [maratosCirclePt_apply_zero, maratosCirclePt_apply_one, star_trivial, dotProduct,
    Fin.sum_univ_two, maratosUnitStep_apply_zero, maratosUnitStep_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Completing-the-square identity on the linearized constraint hyperplane at `maratosCirclePt t`:
`m_f(q) - m_f(d(t)) = (1 / 2) ‖q - d(t)‖²` for every linearized-feasible `q`. -/
theorem funnelObjModel_maratosCirclePt_sub (t : ℝ) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : maratosConFun 0 (maratosCirclePt t) +
      ⟪∇ (maratosConFun 0) (maratosCirclePt t), q⟫_ℝ = 0) :
    funnelObjModel maratosObj 1 (maratosCirclePt t) q -
        funnelObjModel maratosObj 1 (maratosCirclePt t) (maratosUnitStep t) =
      (1 / 2 : ℝ) * ‖q - maratosUnitStep t‖ ^ 2 := by
  rw [maratosConFun_circlePt, zero_add, gradient_maratosConFun,
    EuclideanSpace.inner_eq_star_dotProduct] at hq
  simp only [maratosCirclePt_apply_zero, maratosCirclePt_apply_one, star_trivial, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hq
  have horth : Real.cos t * q 0 + Real.sin t * q 1 = 0 := by linarith
  rw [funnelObjModel_apply, funnelObjModel_apply, gradient_maratosObj,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.norm_sq_eq]
  simp only [Matrix.one_mulVec, star_trivial, dotProduct, Fin.sum_univ_two,
    maratosCirclePt_apply_zero, maratosCirclePt_apply_one, maratosUnitStep_apply_zero,
    maratosUnitStep_apply_one, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  linear_combination (4 - Real.cos t) * horth +
    (q 0 - Real.sin t ^ 2) * Real.cos_sq_add_sin_sq t

/-- `maratosUnitStep t` minimizes `funnelObjModel maratosObj 1 (maratosCirclePt t)` over the
linearized equality-constraint hyperplane. -/
theorem isMinOn_funnelObjModel_maratosUnitStep (t : ℝ) :
    IsMinOn (funnelObjModel maratosObj 1 (maratosCirclePt t))
      {q | maratosConFun 0 (maratosCirclePt t) +
        ⟪∇ (maratosConFun 0) (maratosCirclePt t), q⟫_ℝ = 0}
      (maratosUnitStep t) := by
  intro q hq
  change funnelObjModel maratosObj 1 (maratosCirclePt t) (maratosUnitStep t) ≤
    funnelObjModel maratosObj 1 (maratosCirclePt t) q
  linarith [funnelObjModel_maratosCirclePt_sub t hq, sq_nonneg ‖q - maratosUnitStep t‖]

/-- Strict uniqueness of `maratosUnitStep t` on the linearized constraint hyperplane. -/
theorem maratosUnitStep_eq_of_model_le (t : ℝ) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : maratosConFun 0 (maratosCirclePt t) +
      ⟪∇ (maratosConFun 0) (maratosCirclePt t), q⟫_ℝ = 0)
    (hle : funnelObjModel maratosObj 1 (maratosCirclePt t) q ≤
      funnelObjModel maratosObj 1 (maratosCirclePt t) (maratosUnitStep t)) :
    q = maratosUnitStep t := by
  have hsub := funnelObjModel_maratosCirclePt_sub t hq
  have hzero : ‖q - maratosUnitStep t‖ = 0 :=
    sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 hzero)

/-- Euclidean norm `‖maratosUnitStep t‖ = |sin t|`. -/
theorem norm_maratosUnitStep (t : ℝ) : ‖maratosUnitStep t‖ = |Real.sin t| := by
  have hsq : ‖maratosUnitStep t‖ ^ 2 = |Real.sin t| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [maratosUnitStep_apply_zero, maratosUnitStep_apply_one, Real.norm_eq_abs, sq_abs]
    linear_combination Real.sin t ^ 2 * Real.cos_sq_add_sin_sq t
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq

/-- Exact trial constraint violation `h(x(t) + α d(t)) = α² sin² t` along `α • d(t)`. -/
theorem funnelViolation_maratos_smul (t α : ℝ) :
    funnelViolation maratosConFun (maratosCirclePt t + α • maratosUnitStep t) =
      α ^ 2 * Real.sin t ^ 2 := by
  rw [funnelViolation_maratosConFun_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, maratosCirclePt_apply_zero,
    maratosCirclePt_apply_one, maratosUnitStep_apply_zero, maratosUnitStep_apply_one, smul_eq_mul]
  have hpoly : (Real.cos t + α * Real.sin t ^ 2) ^ 2 +
      (Real.sin t + α * (-Real.sin t * Real.cos t)) ^ 2 - 1 = α ^ 2 * Real.sin t ^ 2 := by
    linear_combination (1 + α ^ 2 * Real.sin t ^ 2) * Real.cos_sq_add_sin_sq t
  rw [hpoly, abs_of_nonneg (mul_nonneg (sq_nonneg α) (sq_nonneg (Real.sin t)))]

/-- Exact actual objective reduction `Δf(α d(t)) = α (1 - 2α) sin² t` along `α • d(t)`. -/
theorem funnelActualObjRed_maratos_smul (t α : ℝ) :
    funnelActualObjRed maratosObj (maratosCirclePt t) (α • maratosUnitStep t) =
      α * (1 - 2 * α) * Real.sin t ^ 2 := by
  rw [funnelActualObjRed_apply, maratosObj_circlePt, maratosObj_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, maratosCirclePt_apply_zero,
    maratosCirclePt_apply_one, maratosUnitStep_apply_zero, maratosUnitStep_apply_one, smul_eq_mul]
  linear_combination (-2 - 2 * α ^ 2 * Real.sin t ^ 2) * Real.cos_sq_add_sin_sq t

/-- Exact predicted objective reduction `Δm_f(α d(t)) = α (1 - α / 2) sin² t` for `W = I₂`. -/
theorem funnelPredObjRed_maratos_smul (t α : ℝ) :
    funnelPredObjRed maratosObj 1 (maratosCirclePt t) (α • maratosUnitStep t) =
      α * (1 - α / 2) * Real.sin t ^ 2 := by
  rw [funnelPredObjRed_eq, gradient_maratosObj, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.one_mulVec, star_trivial, dotProduct, Fin.sum_univ_two, PiLp.smul_apply,
    maratosCirclePt_apply_zero, maratosCirclePt_apply_one, maratosUnitStep_apply_zero,
    maratosUnitStep_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  linear_combination -(1 / 2 : ℝ) * α ^ 2 * Real.sin t ^ 2 * Real.cos_sq_add_sin_sq t

/-- Exact predicted objective reduction `(1 / 2) sin² t` of the full unit SQP step `d(t)`. -/
theorem funnelPredObjRed_maratosUnitStep (t : ℝ) :
    funnelPredObjRed maratosObj 1 (maratosCirclePt t) (maratosUnitStep t) =
      (1 / 2 : ℝ) * Real.sin t ^ 2 := by
  have h := funnelPredObjRed_maratos_smul t 1; rw [one_smul] at h; linarith

/-- When `sin t ≠ 0`, `maratosUnitStep t` has strictly positive predicted objective reduction. -/
theorem funnelPredObjRed_maratosUnitStep_pos {t : ℝ} (ht : Real.sin t ≠ 0) :
    0 < funnelPredObjRed maratosObj 1 (maratosCirclePt t) (maratosUnitStep t) := by
  rw [funnelPredObjRed_maratosUnitStep]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero ht)

/-- For every `δ` and `t`, the switching condition holds at `maratosCirclePt t` along `d(t)`. -/
theorem funnelSwitching_maratosUnitStep (δ t : ℝ) :
    funnelSwitching δ (funnelPredObjRed maratosObj 1 (maratosCirclePt t) (maratosUnitStep t))
      (funnelViolation maratosConFun (maratosCirclePt t)) := by
  rw [funnelSwitching_iff, funnelViolation_maratosCirclePt, funnelPredObjRed_maratosUnitStep]
  nlinarith [sq_nonneg (Real.sin t)]

/-- At the full unit step `x(t) + d(t)`, constraint violation equals `sin² t`. -/
theorem funnelViolation_maratos_fullStep (t : ℝ) :
    funnelViolation maratosConFun (maratosCirclePt t + maratosUnitStep t) = Real.sin t ^ 2 := by
  have h := funnelViolation_maratos_smul t 1; rw [one_smul] at h; linarith

/-- At the full unit step `x(t) + d(t)`, `f(x + d) - f(x) = sin² t` and `Δf(d(t)) = -sin² t`. -/
theorem funnelActualObjRed_maratosUnitStep (t : ℝ) :
    maratosObj (maratosCirclePt t + maratosUnitStep t) - maratosObj (maratosCirclePt t) =
        Real.sin t ^ 2 ∧
      funnelActualObjRed maratosObj (maratosCirclePt t) (maratosUnitStep t) =
        -Real.sin t ^ 2 := by
  have h := funnelActualObjRed_maratos_smul t 1; rw [one_smul] at h
  have hact : funnelActualObjRed maratosObj (maratosCirclePt t) (maratosUnitStep t) =
      -Real.sin t ^ 2 := by linarith
  refine ⟨?_, hact⟩; rw [funnelActualObjRed_apply] at hact; linarith

/-- Symbolic Maratos effect: for every `t` with `sin t ≠ 0`, every `σ > 0`, and any `β, δ, τ : ℝ`,
the unit SQP step `maratosUnitStep t` violates Armijo decrease and is rejected by
`Optimization.funnelOptimalityAccepted`. -/
theorem not_funnelOptimalityAccepted_maratosUnitStep {t σ : ℝ} (ht : Real.sin t ≠ 0)
    (hσ : 0 < σ) (β δ τ : ℝ) :
    ¬ (σ * funnelPredObjRed maratosObj 1 (maratosCirclePt t) (maratosUnitStep t) ≤
        funnelActualObjRed maratosObj (maratosCirclePt t) (maratosUnitStep t)) ∧
      ¬ funnelOptimalityAccepted β δ σ τ
        (funnelViolation maratosConFun (maratosCirclePt t))
        (funnelViolation maratosConFun (maratosCirclePt t + maratosUnitStep t))
        (funnelPredObjRed maratosObj 1 (maratosCirclePt t) (maratosUnitStep t))
        (funnelActualObjRed maratosObj (maratosCirclePt t) (maratosUnitStep t)) := by
  have hpred := funnelPredObjRed_maratosUnitStep t
  have hact := (funnelActualObjRed_maratosUnitStep t).2
  have hno_arm : ¬ (σ * funnelPredObjRed maratosObj 1 (maratosCirclePt t) (maratosUnitStep t) ≤
      funnelActualObjRed maratosObj (maratosCirclePt t) (maratosUnitStep t)) := by
    rw [hpred, hact]; nlinarith [mul_pos hσ (sq_pos_of_ne_zero ht)]
  refine ⟨hno_arm, ?_⟩
  rw [funnelOptimalityAccepted_iff, funnelViolation_maratosCirclePt]
  rintro ⟨_, ⟨_, harm⟩ | ⟨hlt, _⟩⟩
  · exact hno_arm harm
  · rw [hpred] at hlt; nlinarith [sq_nonneg (Real.sin t)]

/-- Full restoration-funnel acceptance test rejection of `maratosUnitStep t` when `sin t ≠ 0` and
`0 < σ`. -/
theorem not_funnelStepAccepted_maratosUnitStep {t σ : ℝ} (ht : Real.sin t ≠ 0) (hσ : 0 < σ)
    (subFeas : Prop) (β δ τ hResto : ℝ) :
    ¬ funnelStepAccepted .optimality subFeas β δ σ ‖maratosUnitStep t‖ τ hResto
        (funnelViolation maratosConFun (maratosCirclePt t))
        (funnelViolation maratosConFun (maratosCirclePt t + maratosUnitStep t))
        (funnelPredObjRed maratosObj 1 (maratosCirclePt t) (maratosUnitStep t))
        (funnelActualObjRed maratosObj (maratosCirclePt t) (maratosUnitStep t))
        (funnelPredViolationRed maratosConFun (maratosCirclePt t) (maratosUnitStep t))
        (funnelActualViolationRed maratosConFun (maratosCirclePt t) (maratosUnitStep t)) := by
  have hd_ne : ‖maratosUnitStep t‖ ≠ 0 := by rw [norm_maratosUnitStep]; exact abs_ne_zero.2 ht
  rw [funnelStepAccepted_optimality_iff subFeas β δ σ hd_ne]
  exact (not_funnelOptimalityAccepted_maratosUnitStep ht hσ β δ τ).2

/-- Necessary and sufficient step-size bound `(2 - σ / 2) * α ≤ 1 - σ` for quadratic-model Armijo
decrease along `α • maratosUnitStep t` when `sin t ≠ 0` and `0 < α`. -/
theorem maratos_quad_armijo_iff {t α σ : ℝ} (ht : Real.sin t ≠ 0) (hα : 0 < α) :
    σ * funnelPredObjRed maratosObj 1 (maratosCirclePt t) (α • maratosUnitStep t) ≤
        funnelActualObjRed maratosObj (maratosCirclePt t) (α • maratosUnitStep t) ↔
      (2 - σ / 2) * α ≤ 1 - σ := by
  rw [funnelPredObjRed_maratos_smul, funnelActualObjRed_maratos_smul]
  have hpos : 0 < α * Real.sin t ^ 2 := mul_pos hα (sq_pos_of_ne_zero ht)
  constructor <;> intro h <;> nlinarith

/-- Necessary and sufficient step-size bound `2 * α ≤ 1 - σ / 2` for line-search linear-scaling
Armijo decrease along `α • maratosUnitStep t` when `sin t ≠ 0` and `0 < α`. -/
theorem maratos_ls_armijo_iff {t α σ : ℝ} (ht : Real.sin t ≠ 0) (hα : 0 < α) :
    σ * α * funnelPredObjRed maratosObj 1 (maratosCirclePt t) (maratosUnitStep t) ≤
        funnelActualObjRed maratosObj (maratosCirclePt t) (α • maratosUnitStep t) ↔
      2 * α ≤ 1 - σ / 2 := by
  rw [funnelPredObjRed_maratosUnitStep, funnelActualObjRed_maratos_smul]
  have hpos : 0 < α * Real.sin t ^ 2 := mul_pos hα (sq_pos_of_ne_zero ht)
  constructor <;> intro h <;> nlinarith

/-! #### Concrete Iteration Verification at `x⁽⁰⁾ = (√2 / 2, √2 / 2)` (`t = π / 4`) -/

/-- Initial point `x⁽⁰⁾ = (√2 / 2, √2 / 2)` of the `maratos` iteration tables. -/
noncomputable def maratosInit : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2]
theorem maratosInit_def : maratosInit = !₂[Real.sqrt 2 / 2, Real.sqrt 2 / 2] := rfl
@[simp, grind =] theorem maratosInit_apply_zero : maratosInit 0 = Real.sqrt 2 / 2 := rfl
@[simp, grind =] theorem maratosInit_apply_one : maratosInit 1 = Real.sqrt 2 / 2 := rfl

/-- Unit SQP step `d⁽⁰⁾ = (1 / 2, -1 / 2)` of `maratos` at `maratosInit`. -/
noncomputable def maratosInitStep : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, -1 / 2]
theorem maratosInitStep_def : maratosInitStep = !₂[(1 / 2 : ℝ), -1 / 2] := rfl
@[simp, grind =] theorem maratosInitStep_apply_zero : maratosInitStep 0 = 1 / 2 := rfl
@[simp, grind =] theorem maratosInitStep_apply_one : maratosInitStep 1 = -1 / 2 := rfl

/-- Identification `maratosInit = maratosCirclePt (π / 4)`. -/
theorem maratosInit_eq_circlePt : maratosInit = maratosCirclePt (Real.pi / 4) := by
  ext i; fin_cases i <;> simp [Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Identification `maratosInitStep = maratosUnitStep (π / 4)`. -/
theorem maratosInitStep_eq_unitStep : maratosInitStep = maratosUnitStep (Real.pi / 4) := by
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext i; fin_cases i
  · simp [Real.sin_pi_div_four, hsq]
  · simp only [Fin.mk_one, maratosInitStep_apply_one, maratosUnitStep_apply_one,
      Real.sin_pi_div_four, Real.cos_pi_div_four]; nlinarith

/-- `maratosInit = (√2 / 2, √2 / 2)` is `(NCO)`-feasible and satisfies `IsNCOMFCQ`. -/
theorem isNCOMFCQ_maratosInit :
    IsNCOFeasible maratosCon maratosInit ∧ IsNCOMFCQ maratosCon maratosInit := by
  have hc0 : (fun y : R2 ↦ maratosCon y 0) = maratosConFun 0 := rfl
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt 2 / 2 := div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)
  have hfeas : IsNCOFeasible maratosCon maratosInit := by
    refine ⟨?_, fun i ↦ by fin_cases i <;> simp [hpos.le]⟩
    ext j; fin_cases j; simp only [Fin.zero_eta, maratosCon_apply_zero, maratosInit_apply_zero,
      maratosInit_apply_one, PiLp.zero_apply, hsq]; norm_num
  refine ⟨hfeas, hfeas, ?_, 0, fun _ ↦ inner_zero_right _, fun i hi ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha j; fin_cases j; dsimp
    have hv0 := congr_arg (fun v : R2 ↦ v 0) ha
    simp only [Fintype.sum_unique, Fin.default_eq_zero, hc0, gradient_maratosConFun,
      maratosInit_apply_zero, PiLp.smul_apply, PiLp.zero_apply, Matrix.cons_val_zero,
      smul_eq_mul] at hv0
    exact (mul_eq_zero.mp hv0).resolve_right (by linarith)
  · exfalso; fin_cases i
    · change maratosInit 0 = 0 at hi; rw [maratosInit_apply_zero] at hi; linarith
    · change maratosInit 1 = 0 at hi; rw [maratosInit_apply_one] at hi; linarith

/-- Exact initial quantities at `k = 0` (`maratosInit`, `λ = 3 / 2`):
`h⁽⁰⁾ = 0`, `τ⁽⁰⁾ = 100`, `f⁽⁰⁾ = -√2 / 2`, and `‖∇ₓ L(x⁽⁰⁾, 1, 3/2, 0)‖₂ = √(2 - √2)`. -/
theorem norm_scaledLagrangianGrad_maratosInit :
    funnelViolation maratosConFun maratosInit = 0 ∧
      funnelInitWidth unoTauBar unoKappaBar (funnelViolation maratosConFun maratosInit) = 100 ∧
      maratosObj maratosInit = -Real.sqrt 2 / 2 ∧
      ‖scaledLagrangianGrad maratosObj maratosCon maratosInit 1 (WithLp.toLp 2 ![3 / 2]) 0‖ =
        Real.sqrt (2 - Real.sqrt 2) := by
  have hc0 : (fun y : R2 ↦ maratosCon y 0) = maratosConFun 0 := rfl
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv : funnelViolation maratosConFun maratosInit = 0 := by
    rw [maratosInit_eq_circlePt, funnelViolation_maratosCirclePt]
  refine ⟨hv, ?_, ?_, ?_⟩
  · rw [hv, funnelInitWidth_apply, unoTauBar_def, unoKappaBar_def]; norm_num
  · rw [maratosInit_eq_circlePt, maratosObj_circlePt, Real.cos_pi_div_four]; ring
  · have hnorm_sq :
        ‖scaledLagrangianGrad maratosObj maratosCon maratosInit 1 (WithLp.toLp 2 ![3 / 2]) 0‖ ^ 2 =
          2 - Real.sqrt 2 := by
      rw [scaledLagrangianGrad_def, Fintype.sum_unique, Fin.default_eq_zero, hc0,
        gradient_maratosObj, gradient_maratosConFun, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [maratosInit_apply_zero, maratosInit_apply_one, one_smul, PiLp.sub_apply,
        PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, sub_zero,
        Real.norm_eq_abs, sq_abs]
      linear_combination (1 / 2 : ℝ) * hsq2
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]

/-- Exact step norms and full-step (`α = 1`, `l = 0`) values at `maratosInit`. -/
theorem maratosInit_fullStep_values :
    linfVecNorm maratosInitStep = 1 / 2 ∧
      ‖maratosInitStep‖ = Real.sqrt 2 / 2 ∧
      funnelPredObjRed maratosObj 1 maratosInit maratosInitStep = 1 / 4 ∧
      maratosObj (maratosInit + maratosInitStep) = 1 / 2 - Real.sqrt 2 / 2 ∧
      funnelActualObjRed maratosObj maratosInit maratosInitStep = -1 / 2 ∧
      funnelViolation maratosConFun (maratosInit + maratosInitStep) = 1 / 2 := by
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hpos : 0 ≤ Real.sqrt 2 / 2 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hact : funnelActualObjRed maratosObj maratosInit maratosInitStep = -1 / 2 := by
    rw [maratosInit_eq_circlePt, maratosInitStep_eq_unitStep,
      (funnelActualObjRed_maratosUnitStep _).2, Real.sin_pi_div_four, hsq]; ring
  refine ⟨?_, ?_, ?_, ?_, hact, ?_⟩
  · refine le_antisymm ?_ (by simpa using abs_apply_le_linfVecNorm maratosInitStep 0)
    rw [linfVecNorm_le_iff]
    exact ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num [maratosInitStep_def]⟩
  · rw [maratosInitStep_eq_unitStep, norm_maratosUnitStep, Real.sin_pi_div_four,
      abs_of_nonneg hpos]
  · rw [maratosInit_eq_circlePt, maratosInitStep_eq_unitStep, funnelPredObjRed_maratosUnitStep,
      Real.sin_pi_div_four, hsq]; norm_num
  · have hact' := hact
    rw [funnelActualObjRed_apply, norm_scaledLagrangianGrad_maratosInit.2.2.1] at hact'; linarith
  · rw [maratosInit_eq_circlePt, maratosInitStep_eq_unitStep, funnelViolation_maratos_fullStep,
      Real.sin_pi_div_four, hsq]

/-- Exact half-step (`α = 1 / 2`, `l = 1`) and quarter-step (`α = 1 / 4`, `l = 2`) values at
`maratosInit`. -/
theorem maratosInit_half_and_quarter_step_values :
    (linfVecNorm ((1 / 2 : ℝ) • maratosInitStep) = 1 / 4 ∧
      maratosObj (maratosInit + (1 / 2 : ℝ) • maratosInitStep) = -Real.sqrt 2 / 2 ∧
      funnelActualObjRed maratosObj maratosInit ((1 / 2 : ℝ) • maratosInitStep) = 0 ∧
      funnelViolation maratosConFun (maratosInit + (1 / 2 : ℝ) • maratosInitStep) = 1 / 8) ∧
    (linfVecNorm ((1 / 4 : ℝ) • maratosInitStep) = 1 / 8 ∧
      maratosObj (maratosInit + (1 / 4 : ℝ) • maratosInitStep) = -Real.sqrt 2 / 2 - 1 / 16 ∧
      funnelActualObjRed maratosObj maratosInit ((1 / 4 : ℝ) • maratosInitStep) = 1 / 16 ∧
      funnelPredObjRed maratosObj 1 maratosInit ((1 / 4 : ℝ) • maratosInitStep) = 7 / 64 ∧
      funnelViolation maratosConFun (maratosInit + (1 / 4 : ℝ) • maratosInitStep) = 1 / 32) := by
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hact_half :
      funnelActualObjRed maratosObj maratosInit ((1 / 2 : ℝ) • maratosInitStep) = 0 := by
    rw [maratosInit_eq_circlePt, maratosInitStep_eq_unitStep, funnelActualObjRed_maratos_smul,
      Real.sin_pi_div_four, hsq]; norm_num
  have hact_quarter :
      funnelActualObjRed maratosObj maratosInit ((1 / 4 : ℝ) • maratosInitStep) = 1 / 16 := by
    rw [maratosInit_eq_circlePt, maratosInitStep_eq_unitStep, funnelActualObjRed_maratos_smul,
      Real.sin_pi_div_four, hsq]; norm_num
  refine ⟨⟨?_, ?_, hact_half, ?_⟩, ⟨?_, ?_, hact_quarter, ?_, ?_⟩⟩
  · refine le_antisymm ?_ ?_
    · rw [linfVecNorm_le_iff]
      exact ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num [maratosInitStep_def]⟩
    · have h0 := abs_apply_le_linfVecNorm ((1 / 2 : ℝ) • maratosInitStep) 0
      simp only [PiLp.smul_apply, maratosInitStep_apply_zero, smul_eq_mul] at h0
      norm_num at h0; exact h0
  · have hh := hact_half
    rw [funnelActualObjRed_apply, norm_scaledLagrangianGrad_maratosInit.2.2.1] at hh; linarith
  · rw [maratosInit_eq_circlePt, maratosInitStep_eq_unitStep, funnelViolation_maratos_smul,
      Real.sin_pi_div_four, hsq]; norm_num
  · refine le_antisymm ?_ ?_
    · rw [linfVecNorm_le_iff]
      exact ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num [maratosInitStep_def]⟩
    · have h0 := abs_apply_le_linfVecNorm ((1 / 4 : ℝ) • maratosInitStep) 0
      simp only [PiLp.smul_apply, maratosInitStep_apply_zero, smul_eq_mul] at h0
      norm_num at h0; exact h0
  · have hq := hact_quarter
    rw [funnelActualObjRed_apply, norm_scaledLagrangianGrad_maratosInit.2.2.1] at hq; linarith
  · rw [maratosInit_eq_circlePt, maratosInitStep_eq_unitStep, funnelPredObjRed_maratos_smul,
      Real.sin_pi_div_four, hsq]; norm_num
  · rw [maratosInit_eq_circlePt, maratosInitStep_eq_unitStep, funnelViolation_maratos_smul,
      Real.sin_pi_div_four, hsq]; norm_num

/-- Dyadic backtracking classification at `maratosInit` under `Uno`'s default parameters:
`((1 / 2) ^ l) • maratosInitStep` is accepted by `Optimization.funnelOptimalityAccepted` if and
only if `2 ≤ l` (`l = 0, 1` rejected; `l ≥ 2` accepted). -/
theorem maratosInit_dyadic_accepted_iff (l : ℕ) :
    funnelOptimalityAccepted unoBeta unoDelta unoSigma unoTauBar
        (funnelViolation maratosConFun maratosInit)
        (funnelViolation maratosConFun (maratosInit + ((1 / 2 : ℝ) ^ l) • maratosInitStep))
        (funnelPredObjRed maratosObj 1 maratosInit (((1 / 2 : ℝ) ^ l) • maratosInitStep))
        (funnelActualObjRed maratosObj maratosInit (((1 / 2 : ℝ) ^ l) • maratosInitStep)) ↔
      2 ≤ l := by
  have hsin_ne : Real.sin (Real.pi / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four]
    exact div_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num)) (by norm_num)
  have hsq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hα_pos : 0 < (1 / 2 : ℝ) ^ l := pow_pos (by norm_num) l
  have hα_le_one : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [maratosInit_eq_circlePt, maratosInitStep_eq_unitStep, funnelOptimalityAccepted_iff,
    funnelViolation_maratosCirclePt, funnelViolation_maratos_smul, funnelPredObjRed_maratos_smul,
    hsq]
  have hfun : ((1 / 2 : ℝ) ^ l) ^ 2 * (1 / 2) ≤ unoTauBar := by rw [unoTauBar_def]; nlinarith
  have hsw : unoDelta * 0 ^ 2 ≤ (1 / 2 : ℝ) ^ l * (1 - (1 / 2 : ℝ) ^ l / 2) * (1 / 2) := by
    nlinarith
  have harm_iff : unoSigma * ((1 / 2 : ℝ) ^ l * (1 - (1 / 2 : ℝ) ^ l / 2) * (1 / 2)) ≤
      funnelActualObjRed maratosObj (maratosCirclePt (Real.pi / 4))
        (((1 / 2 : ℝ) ^ l) • maratosUnitStep (Real.pi / 4)) ↔
      (2 - unoSigma / 2) * (1 / 2 : ℝ) ^ l ≤ 1 - unoSigma := by
    have hq := maratos_quad_armijo_iff (t := Real.pi / 4) (α := (1 / 2 : ℝ) ^ l) (σ := unoSigma)
      hsin_ne hα_pos
    rwa [funnelPredObjRed_maratos_smul, hsq] at hq
  have hlhs : (((1 / 2 : ℝ) ^ l) ^ 2 * (1 / 2) ≤ unoTauBar ∧
      (unoDelta * 0 ^ 2 ≤ (1 / 2 : ℝ) ^ l * (1 - (1 / 2 : ℝ) ^ l / 2) * (1 / 2) ∧
          unoSigma * ((1 / 2 : ℝ) ^ l * (1 - (1 / 2 : ℝ) ^ l / 2) * (1 / 2)) ≤
            funnelActualObjRed maratosObj (maratosCirclePt (Real.pi / 4))
              (((1 / 2 : ℝ) ^ l) • maratosUnitStep (Real.pi / 4)) ∨
        (1 / 2 : ℝ) ^ l * (1 - (1 / 2 : ℝ) ^ l / 2) * (1 / 2) < unoDelta * 0 ^ 2 ∧
          ((1 / 2 : ℝ) ^ l) ^ 2 * (1 / 2) ≤ unoBeta * unoTauBar)) ↔
      (2 - unoSigma / 2) * (1 / 2 : ℝ) ^ l ≤ 1 - unoSigma := by
    rw [harm_iff]
    refine ⟨?_, fun ha ↦ ⟨hfun, Or.inl ⟨hsw, ha⟩⟩⟩
    rintro ⟨_, ⟨_, ha⟩ | ⟨hlt, _⟩⟩
    · exact ha
    · exfalso; linarith
  rw [hlhs, unoSigma_def]
  constructor
  · intro h; by_contra hlt; interval_cases l <;> norm_num at h
  · intro h2
    have hα_le : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
    nlinarith [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]

/-- With line-search Hessian regularization `W_reg = (1 + unoSigma) • I₂` (`10⁻⁴` shift), the
regularized SQP step is `d_reg = (1 + unoSigma)⁻¹ • maratosInitStep`, and its damped half-step
`(1 / 2) • d_reg` satisfies both linear-scaling and quadratic-model Armijo conditions and is
accepted by `Optimization.funnelOptimalityAccepted`. -/
theorem maratosInit_regularized_halfStep_accepted :
    let dReg : EuclideanSpace ℝ (Fin 2) := (1 + unoSigma)⁻¹ • maratosInitStep
    unoSigma * (1 / 2) *
        funnelPredObjRed maratosObj ((1 + unoSigma) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          maratosInit dReg ≤
      funnelActualObjRed maratosObj maratosInit ((1 / 2 : ℝ) • dReg) ∧
    funnelOptimalityAccepted unoBeta unoDelta unoSigma unoTauBar
      (funnelViolation maratosConFun maratosInit)
      (funnelViolation maratosConFun (maratosInit + (1 / 2 : ℝ) • dReg))
      (funnelPredObjRed maratosObj ((1 + unoSigma) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        maratosInit ((1 / 2 : ℝ) • dReg))
      (funnelActualObjRed maratosObj maratosInit ((1 / 2 : ℝ) • dReg)) := by
  intro dReg
  have hsq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hhalf_eq : (1 / 2 : ℝ) • dReg = (5000 / 10001 : ℝ) • maratosInitStep := by
    dsimp [dReg]; rw [smul_smul, unoSigma_def]; congr 1; norm_num
  have hdReg_eq : dReg = (10000 / 10001 : ℝ) • maratosInitStep := by
    dsimp [dReg]; rw [unoSigma_def]; congr 1; norm_num
  have hact : funnelActualObjRed maratosObj maratosInit ((1 / 2 : ℝ) • dReg) =
      2500 / 100020001 := by
    rw [hhalf_eq, maratosInit_eq_circlePt, maratosInitStep_eq_unitStep,
      funnelActualObjRed_maratos_smul, hsq]; norm_num
  have hviol : funnelViolation maratosConFun (maratosInit + (1 / 2 : ℝ) • dReg) =
      12500000 / 100020001 := by
    rw [hhalf_eq, maratosInit_eq_circlePt, maratosInitStep_eq_unitStep,
      funnelViolation_maratos_smul, hsq]; norm_num
  have hpred_full : funnelPredObjRed maratosObj
      ((1 + unoSigma) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) maratosInit dReg = 2500 / 10001 := by
    rw [hdReg_eq, funnelPredObjRed_eq, gradient_maratosObj,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [unoSigma_def, Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct,
      Fin.sum_univ_two, Pi.smul_apply, PiLp.smul_apply, maratosInit_apply_zero,
      maratosInit_apply_one, maratosInitStep_apply_zero, maratosInitStep_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  have hpred_half : funnelPredObjRed maratosObj
      ((1 + unoSigma) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) maratosInit ((1 / 2 : ℝ) • dReg) =
        1875 / 10001 := by
    rw [hhalf_eq, funnelPredObjRed_eq, gradient_maratosObj,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [unoSigma_def, Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct,
      Fin.sum_univ_two, Pi.smul_apply, PiLp.smul_apply, maratosInit_apply_zero,
      maratosInit_apply_one, maratosInitStep_apply_zero, maratosInitStep_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  refine ⟨?_, funnelOptimalityAccepted_f_step ?_ ?_ ?_⟩
  · rw [hpred_full, hact, unoSigma_def]; norm_num
  · rw [hviol, unoTauBar_def]; norm_num
  · rw [funnelSwitching_iff, norm_scaledLagrangianGrad_maratosInit.1, hpred_half]; norm_num
  · rw [hpred_half, hact, unoSigma_def]; norm_num

end MaratosEffect

end Papers.arxiv_2409_09208
