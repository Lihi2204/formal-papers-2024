module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v2, https://arxiv.org/abs/2408.09661v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2408_09661.Defs

/-!
# SBAL Smoothing Primitives, Operators, and Regularity Hypotheses

Smoothing barrier augmented Lagrangian (SBAL) primitives, smoothing KKT perturbation operators,
rescaled sensitivity linear-system operators, upper-level Rockafellar-Hestenes-Powell augmented
Lagrangian, and uniform inverse-operator, lower-level Lipschitz/boundedness, and upper-level
regularity hypotheses.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.sbalAugLagrangian`, `sbalZ`, `sbalKappa`,
  `sbalReducedObj`, `sbalPhi`, `sbalPsi`, `sbalMapC`, `sbalWeight`, `sbalDiagW`,
  `sbalOperatorB`, `sbalOperatorRhs`, `upperAugLagrangian`: SBAL smoothing mappings, rescaled
  linear-system operators, and upper-level augmented Lagrangian.
- `Papers.arxiv_2408_09661.BilevelProblem.HasUniformInverseBound`, `HasLowerSmoothnessBounds`,
  `HasUpperRegularity`: uniform operator-inverse, lower-level smoothness/boundedness, and
  upper-level regularity hypotheses.

## Source correspondence

- `arXiv:2408.09661v2`, Section 2.2 (`\label{minmax}`, lines 795-865).
- `arXiv:2408.09661v2`, Section 3 (`\label{kkt1}`, lines 1066-1075, 1575-1630).
- `arXiv:2408.09661v2`, Section 4 (`\label{Fass}`, lines 1944-1960, 2109-2120).

## Formalization Notes

None in this file.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators
open scoped Gradient

namespace BilevelProblem

variable {d l m p q : ℕ}

/-! ### SBAL Functions and Smoothing Operators -/

/-- Augmented Lagrangian $f_r^\rho(x, y, z, s)$ of the logarithmic-barrier lower-level problem
$(P_x^r)$. -/
noncomputable def sbalAugLagrangian (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (z s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.lowerObj x y +
    ∑ i : Fin m,
      (-r * Real.log (z i) + s i * (z i + P.lowerIneq x y i) +
        (1 / (2 * ρ)) * (z i + P.lowerIneq x y i) ^ 2)

theorem sbalAugLagrangian_def (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (z s : EuclideanSpace ℝ (Fin m)) :
    P.sbalAugLagrangian r ρ x y z s =
      P.lowerObj x y +
        ∑ i : Fin m,
          (-r * Real.log (z i) + s i * (z i + P.lowerIneq x y i) +
            (1 / (2 * ρ)) * (z i + P.lowerIneq x y i) ^ 2) := by
  rfl

/-- Closed-form optimal barrier slack vector $z(x, y, s, r, \rho) \in \mathbb{R}^m$ with
$z_i = \frac{1}{2}(\sqrt{(\rho s_i + g_i(x, y))^2 + 4 r \rho} - (\rho s_i + g_i(x, y)))$. -/
noncomputable def sbalZ (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦
    (1 / 2 : ℝ) *
      (Real.sqrt ((ρ * s i + P.lowerIneq x y i) ^ 2 + 4 * r * ρ) -
        (ρ * s i + P.lowerIneq x y i))

theorem sbalZ_def (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    P.sbalZ r ρ x y s =
      WithLp.toLp 2 fun i : Fin m ↦
        (1 / 2 : ℝ) *
          (Real.sqrt ((ρ * s i + P.lowerIneq x y i) ^ 2 + 4 * r * ρ) -
            (ρ * s i + P.lowerIneq x y i)) := by
  rfl

@[simp, grind =]
theorem sbalZ_apply (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.sbalZ r ρ x y s i =
      (1 / 2 : ℝ) *
        (Real.sqrt ((ρ * s i + P.lowerIneq x y i) ^ 2 + 4 * r * ρ) -
          (ρ * s i + P.lowerIneq x y i)) := by
  rfl

/-- Auxiliary dual-scaled mapping
$\kappa_i(x, y, s_i, r, \rho) = z_i(x, y, s_i, r, \rho) + g_i(x, y) + \rho s_i$. -/
noncomputable def sbalKappa (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦
    P.sbalZ r ρ x y s i + P.lowerIneq x y i + ρ * s i

theorem sbalKappa_def (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    P.sbalKappa r ρ x y s =
      WithLp.toLp 2 fun i : Fin m ↦
        P.sbalZ r ρ x y s i + P.lowerIneq x y i + ρ * s i := by
  rfl

@[simp, grind =]
theorem sbalKappa_apply (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.sbalKappa r ρ x y s i = P.sbalZ r ρ x y s i + P.lowerIneq x y i + ρ * s i := by
  rfl

/-- Reduced SBAL function $\tilde{f}_r^\rho(x, y, s) = f_r^\rho(x, y, z(x, y, s, r, \rho), s)$. -/
noncomputable def sbalReducedObj (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.sbalAugLagrangian r ρ x y (P.sbalZ r ρ x y s) s

theorem sbalReducedObj_def (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    P.sbalReducedObj r ρ x y s = P.sbalAugLagrangian r ρ x y (P.sbalZ r ρ x y s) s := by
  rfl

/-- Primal SBAL stationarity map
$\phi^{r,\rho}(x, y, s) = \nabla_y f(x, y) +
\sum_{i=1}^m \frac{\kappa_i}{\rho} \nabla_y g_i(x, y)$. -/
noncomputable def sbalPhi (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin l) :=
  ∇ (P.lowerObj x) y +
    ∑ i : Fin m, (P.sbalKappa r ρ x y s i / ρ) • ∇ (fun y' ↦ P.lowerIneq x y' i) y

theorem sbalPhi_def (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    P.sbalPhi r ρ x y s =
      ∇ (P.lowerObj x) y +
        ∑ i : Fin m, (P.sbalKappa r ρ x y s i / ρ) • ∇ (fun y' ↦ P.lowerIneq x y' i) y := by
  rfl

/-- Dual SBAL stationarity map $\psi^{r,\rho}(x, y, s) = z(x, y, s, r, \rho) + g(x, y)$. -/
noncomputable def sbalPsi (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  P.sbalZ r ρ x y s + P.lowerIneq x y

theorem sbalPsi_def (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    P.sbalPsi r ρ x y s = P.sbalZ r ρ x y s + P.lowerIneq x y := by
  rfl

@[simp, grind =]
theorem sbalPsi_apply (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.sbalPsi r ρ x y s i = P.sbalZ r ρ x y s i + P.lowerIneq x y i := by
  rfl

/-- Combined SBAL KKT perturbation mapping
$C^{r,\rho}(x, y, s) = (\phi^{r,\rho}(x, y, s), \psi^{r,\rho}(x, y, s))$. -/
noncomputable def sbalMapC (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 (P.sbalPhi r ρ x y s, P.sbalPsi r ρ x y s)

theorem sbalMapC_def (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    P.sbalMapC r ρ x y s = WithLp.toLp 2 (P.sbalPhi r ρ x y s, P.sbalPsi r ρ x y s) := by
  rfl

@[simp, grind =]
theorem sbalMapC_ofLp (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.sbalMapC r ρ x y s).ofLp = (P.sbalPhi r ρ x y s, P.sbalPsi r ρ x y s) := by
  rfl

theorem sbalMapC_fst (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.sbalMapC r ρ x y s).ofLp.1 = P.sbalPhi r ρ x y s := by
  rfl

theorem sbalMapC_snd (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    (P.sbalMapC r ρ x y s).ofLp.2 = P.sbalPsi r ρ x y s := by
  rfl

/-- Diagonal weight $w_i^{r,\rho}(x, y, s) = \frac{z_i}{z_i + \kappa_i / \rho} \in [0, 1]$. -/
noncomputable def sbalWeight (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ℝ :=
  P.sbalZ r ρ x y s i / (P.sbalZ r ρ x y s i + P.sbalKappa r ρ x y s i / ρ)

theorem sbalWeight_def (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.sbalWeight r ρ x y s i =
      P.sbalZ r ρ x y s i / (P.sbalZ r ρ x y s i + P.sbalKappa r ρ x y s i / ρ) := by
  rfl

/-- Diagonal operator $W^{r,\rho}(x, y, s) = \mathrm{diag}(w_1^{r,\rho}(x, y, s), \dots,
w_m^{r,\rho}(x, y, s))$. -/
noncomputable def sbalDiagW (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  diagEuclideanCLM (P.sbalWeight r ρ x y s)

theorem sbalDiagW_def (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    P.sbalDiagW r ρ x y s = diagEuclideanCLM (P.sbalWeight r ρ x y s) := by
  rfl

@[simp, grind =]
theorem sbalDiagW_apply (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.sbalDiagW r ρ x y s v i = P.sbalWeight r ρ x y s i * v i :=
  diagEuclideanCLM_apply _ _ _

/-- Rescaled SBAL sensitivity operator $\tilde{B}^{r,\rho}(x, y, s)$. -/
noncomputable def sbalOperatorB (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
  let κDiv := WithLp.toLp 2 fun i : Fin m ↦ P.sbalKappa r ρ x y s i / ρ
  let W := P.sbalDiagW r ρ x y s
  blockCLM
    (P.lowerLagrangianHessianYY x y κDiv)
    (fderiv ℝ (P.lowerIneq x) y).adjoint
    ((W - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).comp
      (fderiv ℝ (P.lowerIneq x) y))
    W

theorem sbalOperatorB_def (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    P.sbalOperatorB r ρ x y s =
      let κDiv := WithLp.toLp 2 fun i : Fin m ↦ P.sbalKappa r ρ x y s i / ρ
      let W := P.sbalDiagW r ρ x y s
      blockCLM
        (P.lowerLagrangianHessianYY x y κDiv)
        (fderiv ℝ (P.lowerIneq x) y).adjoint
        ((W - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).comp
          (fderiv ℝ (P.lowerIneq x) y))
        W := by
  rfl

@[simp, grind =]
theorem sbalOperatorB_apply (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m))
    (v : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) :
    P.sbalOperatorB r ρ x y s v =
      WithLp.toLp 2
        (P.lowerLagrangianHessianYY x y
              (WithLp.toLp 2 fun i : Fin m ↦ P.sbalKappa r ρ x y s i / ρ) v.ofLp.1 +
            (fderiv ℝ (P.lowerIneq x) y).adjoint v.ofLp.2,
          (P.sbalDiagW r ρ x y s - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
              (fderiv ℝ (P.lowerIneq x) y v.ofLp.1) +
            P.sbalDiagW r ρ x y s v.ofLp.2) := by
  rw [sbalOperatorB_def]
  simp only [blockCLM_apply, ContinuousLinearMap.comp_apply]

/-- Rescaled SBAL sensitivity right-hand-side operator $\tilde{b}^{r,\rho}(x, y, s)$. -/
noncomputable def sbalOperatorRhs (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
  let κDiv := WithLp.toLp 2 fun i : Fin m ↦ P.sbalKappa r ρ x y s i / ρ
  let W := P.sbalDiagW r ρ x y s
  colCLM
    (P.lowerLagrangianHessianXY x y κDiv)
    ((W - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).comp
      (fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x))

theorem sbalOperatorRhs_def (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    P.sbalOperatorRhs r ρ x y s =
      let κDiv := WithLp.toLp 2 fun i : Fin m ↦ P.sbalKappa r ρ x y s i / ρ
      let W := P.sbalDiagW r ρ x y s
      colCLM
        (P.lowerLagrangianHessianXY x y κDiv)
        ((W - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).comp
          (fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x)) := by
  rfl

@[simp, grind =]
theorem sbalOperatorRhs_apply (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin d)) :
    P.sbalOperatorRhs r ρ x y s dx =
      WithLp.toLp 2
        (P.lowerLagrangianHessianXY x y
            (WithLp.toLp 2 fun i : Fin m ↦ P.sbalKappa r ρ x y s i / ρ) dx,
          (P.sbalDiagW r ρ x y s - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
            (fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x dx)) := by
  rw [sbalOperatorRhs_def]
  simp only [colCLM_apply, ContinuousLinearMap.comp_apply]

/-- Upper-level Rockafellar-Hestenes-Powell augmented Lagrangian
$\theta_{\lambda, \mu}^c(x, y)$. -/
noncomputable def upperAugLagrangian (P : BilevelProblem d l m p q)
    (c : ℝ) (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q))
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) : ℝ :=
  P.upperObj x y +
    (1 / (2 * c)) *
      ∑ i : Fin p, (max (0 : ℝ) (lam i + c * P.upperIneq x y i) ^ 2 - lam i ^ 2) +
    ∑ j : Fin q, (mu j * P.upperEq x y j + (c / 2) * P.upperEq x y j ^ 2)

theorem upperAugLagrangian_def (P : BilevelProblem d l m p q)
    (c : ℝ) (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q))
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    P.upperAugLagrangian c lam mu x y =
      P.upperObj x y +
        (1 / (2 * c)) *
          ∑ i : Fin p, (max (0 : ℝ) (lam i + c * P.upperIneq x y i) ^ 2 - lam i ^ 2) +
        ∑ j : Fin q, (mu j * P.upperEq x y j + (c / 2) * P.upperEq x y j ^ 2) := by
  rfl

/-! ### Uniform Inverse, Smoothness, and Upper-Level Regularity Hypotheses -/

/-- Uniform inverse-operator bound assumption on $\mathcal{A}(x, W)^{-1}$,
$\nabla_{(y,s)} C^{r,\rho}(x, y, s)^{-1}$, and $\tilde{B}^{r,\rho}(x, y, s)^{-1}$ on a
$\delta$-ball around $(0, \bar{\rho})$ and $(\bar{x}, y(\bar{x}), u(\bar{x}))$. -/
def HasUniformInverseBound (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d))
    (ySol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l))
    (uSol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (δ ρBar μ : ℝ) : Prop :=
  0 < δ ∧ 0 < ρBar ∧ 0 < μ ∧
    (∀ x ∈ Metric.ball xBar δ,
      ∀ W ∈ VariationalAnalysis.clarkeJacobian (negOrthantProj m)
          (uSol x + P.lowerIneq x (ySol x)),
        HasBoundedInverseCLM (P.kktOperatorA x (ySol x) (uSol x) W) μ) ∧
    (∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
      ∀ xys : WithLp 2 (EuclideanSpace ℝ (Fin d) ×
          WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))),
        xys ∈ Metric.ball
            (WithLp.toLp 2 (xBar, WithLp.toLp 2 (ySol xBar, uSol xBar))) δ →
        HasBoundedInverseCLM
          (fderiv ℝ (fun ys : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ↦
              P.sbalMapC r ρ xys.ofLp.1 ys.ofLp.1 ys.ofLp.2) xys.ofLp.2) μ ∧
        HasBoundedInverseCLM
          (P.sbalOperatorB r ρ xys.ofLp.1 xys.ofLp.2.ofLp.1 xys.ofLp.2.ofLp.2) μ)

theorem hasUniformInverseBound_def (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d))
    (ySol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l))
    (uSol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (δ ρBar μ : ℝ) :
    P.HasUniformInverseBound xBar ySol uSol δ ρBar μ =
      (0 < δ ∧ 0 < ρBar ∧ 0 < μ ∧
        (∀ x ∈ Metric.ball xBar δ,
          ∀ W ∈ VariationalAnalysis.clarkeJacobian (negOrthantProj m)
              (uSol x + P.lowerIneq x (ySol x)),
            HasBoundedInverseCLM (P.kktOperatorA x (ySol x) (uSol x) W) μ) ∧
        (∀ r ρ : ℝ, 0 < r → 0 < ρ →
          WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ →
          ∀ xys : WithLp 2 (EuclideanSpace ℝ (Fin d) ×
              WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))),
            xys ∈ Metric.ball
                (WithLp.toLp 2 (xBar, WithLp.toLp 2 (ySol xBar, uSol xBar))) δ →
            HasBoundedInverseCLM
              (fderiv ℝ (fun ys : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ↦
                  P.sbalMapC r ρ xys.ofLp.1 ys.ofLp.1 ys.ofLp.2) xys.ofLp.2) μ ∧
            HasBoundedInverseCLM
              (P.sbalOperatorB r ρ xys.ofLp.1 xys.ofLp.2.ofLp.1 xys.ofLp.2.ofLp.2) μ)) := by
  rfl

/-- Global Lipschitz continuity (with constant $L$) and uniform norm bounds (with constant $C$)
on the lower-level mappings $f$ and $g$ and their first and second derivatives. -/
def HasLowerSmoothnessBounds (P : BilevelProblem d l m p q) (L C : ℝ) : Prop :=
  0 ≤ L ∧ 0 < C ∧
    (∀ xy₁ xy₂ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)),
      let dxy := ‖xy₁ - xy₂‖
      let x₁ := xy₁.ofLp.1; let y₁ := xy₁.ofLp.2
      let x₂ := xy₂.ofLp.1; let y₂ := xy₂.ofLp.2
      ‖∇ (P.lowerObj x₁) y₁ - ∇ (P.lowerObj x₂) y₂‖ ≤ L * dxy ∧
      ‖fderiv ℝ (fun x' ↦ ∇ (P.lowerObj x') y₁) x₁ -
          fderiv ℝ (fun x' ↦ ∇ (P.lowerObj x') y₂) x₂‖ ≤ L * dxy ∧
      ‖fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x₁) y') y₁ -
          fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x₂) y') y₂‖ ≤ L * dxy ∧
      ‖P.lowerIneq x₁ y₁ - P.lowerIneq x₂ y₂‖ ≤ L * dxy ∧
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' y₁) x₁ -
          fderiv ℝ (fun x' ↦ P.lowerIneq x' y₂) x₂‖ ≤ L * dxy ∧
      ‖fderiv ℝ (P.lowerIneq x₁) y₁ - fderiv ℝ (P.lowerIneq x₂) y₂‖ ≤ L * dxy ∧
      (∀ i : Fin m,
        ‖fderiv ℝ (fun x' ↦ ∇ (fun z ↦ P.lowerIneq x' z i) y₁) x₁ -
            fderiv ℝ (fun x' ↦ ∇ (fun z ↦ P.lowerIneq x' z i) y₂) x₂‖ ≤ L * dxy) ∧
      (∀ i : Fin m,
        ‖fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x₁ z i) y') y₁ -
            fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x₂ z i) y') y₂‖ ≤ L * dxy)) ∧
    (∀ (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)),
      ‖fderiv ℝ (fun x' ↦ ∇ (P.lowerObj x') y) x‖ ≤ C ∧
      ‖P.lowerIneq x y‖ ≤ C ∧
      ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x‖ ≤ C ∧
      ‖fderiv ℝ (P.lowerIneq x) y‖ ≤ C ∧
      (∀ i : Fin m, ‖fderiv ℝ (fun x' ↦ ∇ (fun z ↦ P.lowerIneq x' z i) y) x‖ ≤ C) ∧
      (∀ i : Fin m, ‖fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y‖ ≤ C))

theorem hasLowerSmoothnessBounds_def (P : BilevelProblem d l m p q) (L C : ℝ) :
    P.HasLowerSmoothnessBounds L C =
      (0 ≤ L ∧ 0 < C ∧
        (∀ xy₁ xy₂ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)),
          let dxy := ‖xy₁ - xy₂‖
          let x₁ := xy₁.ofLp.1; let y₁ := xy₁.ofLp.2
          let x₂ := xy₂.ofLp.1; let y₂ := xy₂.ofLp.2
          ‖∇ (P.lowerObj x₁) y₁ - ∇ (P.lowerObj x₂) y₂‖ ≤ L * dxy ∧
          ‖fderiv ℝ (fun x' ↦ ∇ (P.lowerObj x') y₁) x₁ -
              fderiv ℝ (fun x' ↦ ∇ (P.lowerObj x') y₂) x₂‖ ≤ L * dxy ∧
          ‖fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x₁) y') y₁ -
              fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x₂) y') y₂‖ ≤ L * dxy ∧
          ‖P.lowerIneq x₁ y₁ - P.lowerIneq x₂ y₂‖ ≤ L * dxy ∧
          ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' y₁) x₁ -
              fderiv ℝ (fun x' ↦ P.lowerIneq x' y₂) x₂‖ ≤ L * dxy ∧
          ‖fderiv ℝ (P.lowerIneq x₁) y₁ - fderiv ℝ (P.lowerIneq x₂) y₂‖ ≤ L * dxy ∧
          (∀ i : Fin m,
            ‖fderiv ℝ (fun x' ↦ ∇ (fun z ↦ P.lowerIneq x' z i) y₁) x₁ -
                fderiv ℝ (fun x' ↦ ∇ (fun z ↦ P.lowerIneq x' z i) y₂) x₂‖ ≤ L * dxy) ∧
          (∀ i : Fin m,
            ‖fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x₁ z i) y') y₁ -
                fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x₂ z i) y') y₂‖ ≤ L * dxy)) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)),
          ‖fderiv ℝ (fun x' ↦ ∇ (P.lowerObj x') y) x‖ ≤ C ∧
          ‖P.lowerIneq x y‖ ≤ C ∧
          ‖fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x‖ ≤ C ∧
          ‖fderiv ℝ (P.lowerIneq x) y‖ ≤ C ∧
          (∀ i : Fin m, ‖fderiv ℝ (fun x' ↦ ∇ (fun z ↦ P.lowerIneq x' z i) y) x‖ ≤ C) ∧
          (∀ i : Fin m, ‖fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y‖ ≤ C))) := by
  rfl

/-- Upper-level twice continuous differentiability and lower-boundedness of the augmented
Lagrangian $\theta_{\lambda, \mu}^c(x, y)$ for fixed $c > 0$. -/
def HasUpperRegularity (P : BilevelProblem d l m p q) : Prop :=
  ContDiff ℝ 2
      (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.upperObj xy.ofLp.1 xy.ofLp.2) ∧
    ContDiff ℝ 2
      (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.upperIneq xy.ofLp.1 xy.ofLp.2) ∧
    ContDiff ℝ 2
      (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.upperEq xy.ofLp.1 xy.ofLp.2) ∧
    ∀ (c : ℝ) (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q)),
      0 < c →
      BddBelow (Set.range fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
        P.upperAugLagrangian c lam mu xy.1 xy.2)

theorem hasUpperRegularity_def (P : BilevelProblem d l m p q) :
    P.HasUpperRegularity =
      (ContDiff ℝ 2
          (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
            P.upperObj xy.ofLp.1 xy.ofLp.2) ∧
        ContDiff ℝ 2
          (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
            P.upperIneq xy.ofLp.1 xy.ofLp.2) ∧
        ContDiff ℝ 2
          (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
            P.upperEq xy.ofLp.1 xy.ofLp.2) ∧
        ∀ (c : ℝ) (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q)),
          0 < c →
          BddBelow (Set.range fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l) ↦
            P.upperAugLagrangian c lam mu xy.1 xy.2)) := by
  rfl

end BilevelProblem

end Papers.arxiv_2408_09661
