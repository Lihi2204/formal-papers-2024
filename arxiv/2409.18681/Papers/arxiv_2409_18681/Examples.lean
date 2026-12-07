module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Glaz, "Efficient pseudometrics for
   data-driven comparisons of nonlinear dynamical systems", arXiv:2409.18681v6,
   https://arxiv.org/abs/2409.18681, DOI: https://doi.org/10.1007/s11071-025-11085-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2409_18681.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Benchmarking and Engineering Examples for Deviation from Conjugacy

This module formalizes the mathematical constructions and exact analytical properties of the two
application systems in Section 5 of Bryan Glaz, *Efficient pseudometrics for
data-driven comparisons of nonlinear dynamical systems* (`arXiv:2409.18681v6`).

## Main declarations

- `benchFieldF`, `benchFieldG`, `benchHomeoMat`, `benchHomeo`: the two-parameter nonlinear ODE
  systems and linear homeomorphism $h$.
- `benchHomeo_intertwines_fields`, `benchHomeo_maps_ode_solutions`, `benchFlowF`, `benchFlowG`,
  `benchFlowF_hasDerivAt`, `benchFlowG_hasDerivAt`, `benchHomeo_isTopologicalConjugacy_flow`,
  `benchHomeo_isTopologicalConjugacy`: exact vector-field intertwining, continuous-time ODE
  solution equivalence and explicit 1-parameter flow conjugacy, and discrete-time forward-Euler
  topological conjugacy at $\alpha = 1, \beta = 1$.
- `benchObsF`, `benchObsG`, `benchKoopmanF`, `benchKoopmanG`, `benchObsLiftMat`: finite
  three-observable Koopman generator representations, exact Lie-derivative closure
  (`benchKoopmanF_closure`,
  `benchKoopmanG_closure`), exact similarity at $\alpha = \beta = 1$
  (`benchKoopman_similar_at_one`), and non-unitarity of the observable similarity transform
  (`benchObsLiftMat_not_unitary`).
- `hoppingAccel`, `discreteMutualInfo`, `morphologicalComputation`: piecewise flight/ground-contact
  hopping dynamics, discrete empirical mutual information, and
  state-dependent morphological computation.

## Source correspondence

- `metrics_paper_arxiv.tex`:
  - Eqs. (45)–(47) (lines 754–795)
  - Eqs. (48)–(49) (lines 799–821)
  - Eqs. (51) and (53) (lines 930–952)
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2409_18681

section BenchmarkingExample

/-- Vector field of the reference nonlinear system $f$:
$\dot{x}_1 = \mu x_1$, $\dot{x}_2 = \lambda (x_2 - x_1^2)$. -/
@[expose] def benchFieldF (mu lam : ℂ) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![mu * x 0, lam * (x 1 - x 0 ^ 2)]

@[simp]
theorem benchFieldF_zero (mu lam : ℂ) (x : Fin 2 → ℂ) :
    benchFieldF mu lam x 0 = mu * x 0 :=
  rfl

@[simp]
theorem benchFieldF_one (mu lam : ℂ) (x : Fin 2 → ℂ) :
    benchFieldF mu lam x 1 = lam * (x 1 - x 0 ^ 2) :=
  rfl

/-- Vector field of the two-parameter perturbed nonlinear system $g_{\alpha,\beta}$. -/
@[expose] def benchFieldG (mu lam alpha beta : ℂ) (y : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![(2 * alpha * mu - beta * lam) * y 0 + 2 * (alpha * mu - beta * lam) * y 1 +
      beta * lam * (y 0 + y 1) ^ 2,
    (beta * lam - alpha * mu) * y 0 + (2 * beta * lam - alpha * mu) * y 1 -
      beta * lam * (y 0 + y 1) ^ 2]

@[simp]
theorem benchFieldG_zero (mu lam alpha beta : ℂ) (y : Fin 2 → ℂ) :
    benchFieldG mu lam alpha beta y 0 =
      (2 * alpha * mu - beta * lam) * y 0 + 2 * (alpha * mu - beta * lam) * y 1 +
        beta * lam * (y 0 + y 1) ^ 2 :=
  rfl

@[simp]
theorem benchFieldG_one (mu lam alpha beta : ℂ) (y : Fin 2 → ℂ) :
    benchFieldG mu lam alpha beta y 1 =
      (beta * lam - alpha * mu) * y 0 + (2 * beta * lam - alpha * mu) * y 1 -
        beta * lam * (y 0 + y 1) ^ 2 :=
  rfl

/-- Linear conjugacy matrix $H = \begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix}$. -/
@[expose] def benchHomeoMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2, -1; -1, 1]

/-- Inverse linear conjugacy matrix $H^{-1} = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$. -/
@[expose] def benchHomeoInvMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; 1, 2]

theorem benchHomeoMat_mul_inv : benchHomeoMat * benchHomeoInvMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [benchHomeoMat, benchHomeoInvMat] <;> norm_num

theorem benchHomeoInvMat_mul : benchHomeoInvMat * benchHomeoMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [benchHomeoMat, benchHomeoInvMat] <;> norm_num

/-- Invertible linear homeomorphism $h : \mathbb{C}^2 \simeqₜ \mathbb{C}^2$ induced by $H$. -/
@[expose] def benchHomeo : (Fin 2 → ℂ) ≃ₜ (Fin 2 → ℂ) where
  toFun x := benchHomeoMat *ᵥ x
  invFun y := benchHomeoInvMat *ᵥ y
  left_inv x := by
    dsimp only
    rw [Matrix.mulVec_mulVec, benchHomeoInvMat_mul, Matrix.one_mulVec]
  right_inv y := by
    dsimp only
    rw [Matrix.mulVec_mulVec, benchHomeoMat_mul_inv, Matrix.one_mulVec]
  continuous_toFun := LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin benchHomeoMat)
  continuous_invFun := LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin benchHomeoInvMat)

@[simp]
theorem benchHomeo_apply (x : Fin 2 → ℂ) :
    benchHomeo x = benchHomeoMat *ᵥ x :=
  rfl

/-- At $\alpha = 1$ and $\beta = 1$, $H$ intertwines the nonlinear vector fields $F_f$ and
$F_{g_{1,1}}$: $H \cdot F_f(x) = F_{g_{1,1}}(H x)$. -/
theorem benchHomeo_intertwines_fields (mu lam : ℂ) (x : Fin 2 → ℂ) :
    benchHomeoMat *ᵥ benchFieldF mu lam x = benchFieldG mu lam 1 1 (benchHomeo x) := by
  ext i
  fin_cases i
  · simp [benchHomeo, benchHomeoMat, benchFieldF, benchFieldG, Matrix.mulVec, dotProduct]
    ring
  · simp [benchHomeo, benchHomeoMat, benchFieldF, benchFieldG, Matrix.mulVec, dotProduct]
    ring

/-- Forward-Euler discrete-time step $x_{n+1} = x_n + \Delta t \, F(x_n)$ for a vector field $F$. -/
@[expose] def eulerStep (dt : ℂ) (F : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  x + dt • F x

/-- At $\alpha = 1$ and $\beta = 1$, `benchHomeo` is a topological conjugacy between the
discrete-time Euler flows of `benchFieldF` and `benchFieldG` for every time step $\Delta t$. -/
theorem benchHomeo_isTopologicalConjugacy (mu lam dt : ℂ) :
    benchHomeo.IsTopologicalConjugacy
      (eulerStep dt (benchFieldF mu lam))
      (eulerStep dt (benchFieldG mu lam 1 1)) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro x
  simp only [benchHomeo_apply, eulerStep, Matrix.mulVec_add, Matrix.mulVec_smul,
    benchHomeo_intertwines_fields]

private lemma benchHomeo_hasDerivAt_comp {x : ℝ → Fin 2 → ℂ} {x' : Fin 2 → ℂ} {t : ℝ}
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ benchHomeo (x s)) (benchHomeoMat *ᵥ x') t := by
  rw [hasDerivAt_pi] at hx ⊢
  intro i
  fin_cases i <;> dsimp
  · have hfun : (fun s ↦ (benchHomeoMat *ᵥ x s) 0) = (fun s ↦ 2 * x s 0 - x s 1) := by
      ext s
      simp [benchHomeoMat, dotProduct]
      ring
    have hd : (benchHomeoMat *ᵥ x') 0 = 2 * x' 0 - x' 1 := by
      simp [benchHomeoMat, dotProduct]
      ring
    rw [hfun, hd]
    exact ((hx 0).const_mul 2).sub (hx 1)
  · have hfun : (fun s ↦ (benchHomeoMat *ᵥ x s) 1) = (fun s ↦ -(x s 0) + x s 1) := by
      ext s
      simp [benchHomeoMat, dotProduct]
    have hd : (benchHomeoMat *ᵥ x') 1 = -(x' 0) + x' 1 := by
      simp [benchHomeoMat, dotProduct]
    rw [hfun, hd]
    exact (hx 0).neg.add (hx 1)

private lemma benchHomeo_symm_hasDerivAt_comp {y : ℝ → Fin 2 → ℂ} {y' : Fin 2 → ℂ} {t : ℝ}
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ benchHomeo.symm (y s)) (benchHomeoInvMat *ᵥ y') t := by
  rw [hasDerivAt_pi] at hy ⊢
  intro i
  fin_cases i <;> dsimp
  · have hfun : (fun s ↦ benchHomeo.symm (y s) 0) = (fun s ↦ y s 0 + y s 1) := by
      ext s
      simp [benchHomeo, benchHomeoInvMat, dotProduct]
    have hd : (benchHomeoInvMat *ᵥ y') 0 = y' 0 + y' 1 := by
      simp [benchHomeoInvMat, dotProduct]
    rw [hfun, hd]
    exact (hy 0).add (hy 1)
  · have hfun : (fun s ↦ benchHomeo.symm (y s) 1) = (fun s ↦ y s 0 + 2 * y s 1) := by
      ext s
      simp [benchHomeo, benchHomeoInvMat, dotProduct]
    have hd : (benchHomeoInvMat *ᵥ y') 1 = y' 0 + 2 * y' 1 := by
      simp [benchHomeoInvMat, dotProduct]
    rw [hfun, hd]
    exact (hy 0).add ((hy 1).const_mul 2)

/-- At $\alpha = 1$ and $\beta = 1$, `benchHomeo` maps differentiable ODE solution curves of
`benchFieldF` bijectively onto differentiable ODE solution curves of `benchFieldG`. -/
theorem benchHomeo_maps_ode_solutions (mu lam : ℂ) (x : ℝ → Fin 2 → ℂ) :
    (∀ t : ℝ, HasDerivAt x (benchFieldF mu lam (x t)) t) ↔
      (∀ t : ℝ, HasDerivAt (fun s ↦ benchHomeo (x s))
        (benchFieldG mu lam 1 1 (benchHomeo (x t))) t) := by
  constructor
  · intro hx t
    rw [← benchHomeo_intertwines_fields]
    exact benchHomeo_hasDerivAt_comp (hx t)
  · intro hy t
    have hinv := benchHomeo_symm_hasDerivAt_comp (hy t)
    have hfun : (fun s ↦ benchHomeo.symm (benchHomeo (x s))) = x := by
      ext s i
      rw [Homeomorph.symm_apply_apply]
    have hderiv : benchHomeoInvMat *ᵥ benchFieldG mu lam 1 1 (benchHomeo (x t)) =
        benchFieldF mu lam (x t) := by
      rw [← benchHomeo_intertwines_fields, Matrix.mulVec_mulVec, benchHomeoInvMat_mul,
        Matrix.one_mulVec]
    rwa [hfun, hderiv] at hinv

/-- Closed-form continuous-time ODE flow map of `benchFieldF` at time $t \in \mathbb{R}$. -/
@[expose] noncomputable def benchFlowFFun (mu lam : ℂ) (t : ℝ) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![x 0 * Complex.exp (mu * t),
    if lam = 2 * mu then
      (x 1 - lam * (t : ℂ) * x 0 ^ 2) * Complex.exp (lam * t)
    else
      x 1 * Complex.exp (lam * t) +
        (lam * x 0 ^ 2 / (lam - 2 * mu)) *
          (Complex.exp (2 * mu * t) - Complex.exp (lam * t))]

theorem benchFlowFFun_zero (mu lam : ℂ) (x : Fin 2 → ℂ) :
    benchFlowFFun mu lam 0 x = x := by
  ext i
  fin_cases i
  · simp [benchFlowFFun]
  · by_cases h : lam = 2 * mu <;> simp [benchFlowFFun, h]

theorem benchFlowFFun_add (mu lam : ℂ) (s t : ℝ) (x : Fin 2 → ℂ) :
    benchFlowFFun mu lam s (benchFlowFFun mu lam t x) = benchFlowFFun mu lam (s + t) x := by
  ext i
  fin_cases i
  · simp only [benchFlowFFun, Fin.zero_eta, Matrix.cons_val_zero, Complex.ofReal_add]
    rw [mul_add, Complex.exp_add, mul_assoc, mul_comm (Complex.exp (mu * s)) (Complex.exp (mu * t))]
  · dsimp [benchFlowFFun]
    have hexp2 : (Complex.exp (mu * (t : ℂ))) ^ 2 = Complex.exp (2 * mu * (t : ℂ)) := by
      rw [sq, ← Complex.exp_add]
      ring_nf
    by_cases h : lam = 2 * mu
    · simp only [h, ↓reduceIte, Complex.ofReal_add]
      have hsq : (x 0 * Complex.exp (mu * (t : ℂ))) ^ 2 =
          x 0 ^ 2 * Complex.exp (2 * mu * (t : ℂ)) := by
        rw [mul_pow, hexp2]
      rw [hsq, show 2 * mu * (s + t : ℂ) = 2 * mu * (s : ℂ) + 2 * mu * (t : ℂ) by ring,
        Complex.exp_add]
      ring
    · simp only [h, ↓reduceIte, Complex.ofReal_add]
      have hsq : (x 0 * Complex.exp (mu * (t : ℂ))) ^ 2 =
          x 0 ^ 2 * Complex.exp (2 * mu * (t : ℂ)) := by
        rw [mul_pow, hexp2]
      rw [hsq, show lam * (s + t : ℂ) = lam * (s : ℂ) + lam * (t : ℂ) by ring,
        show 2 * mu * (s + t : ℂ) = 2 * mu * (s : ℂ) + 2 * mu * (t : ℂ) by ring,
        Complex.exp_add, Complex.exp_add]
      ring

theorem continuous_benchFlowFFun (mu lam : ℂ) (t : ℝ) :
    Continuous (benchFlowFFun mu lam t) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · dsimp [benchFlowFFun]
    exact (continuous_apply 0).mul continuous_const
  · dsimp [benchFlowFFun]
    by_cases h : lam = 2 * mu
    · simp only [h, ↓reduceIte]
      exact (((continuous_apply 1).sub
        (continuous_const.mul ((continuous_apply 0).pow 2))).mul continuous_const)
    · simp only [h, ↓reduceIte]
      exact ((continuous_apply 1).mul continuous_const).add
        ((continuous_const.mul ((continuous_apply 0).pow 2)).div_const _ |>.mul continuous_const)

/-- Continuous-time ODE flow homeomorphism $\phi_f^t : \mathbb{C}^2 \simeqₜ \mathbb{C}^2$ of
`benchFieldF` at time $t \in \mathbb{R}$. -/
@[expose] noncomputable def benchFlowF (mu lam : ℂ) (t : ℝ) : (Fin 2 → ℂ) ≃ₜ (Fin 2 → ℂ) where
  toFun := benchFlowFFun mu lam t
  invFun := benchFlowFFun mu lam (-t)
  left_inv x := by
    rw [benchFlowFFun_add, neg_add_cancel, benchFlowFFun_zero]
  right_inv x := by
    rw [benchFlowFFun_add, add_neg_cancel, benchFlowFFun_zero]
  continuous_toFun := continuous_benchFlowFFun mu lam t
  continuous_invFun := continuous_benchFlowFFun mu lam (-t)

@[simp]
theorem benchFlowF_apply (mu lam : ℂ) (t : ℝ) (x : Fin 2 → ℂ) :
    benchFlowF mu lam t x = benchFlowFFun mu lam t x :=
  rfl

/-- Continuous-time ODE flow homeomorphism $\phi_g^t = h \circ \phi_f^t \circ h^{-1}$ of
`benchFieldG` at $\alpha = 1, \beta = 1$ and time $t \in \mathbb{R}$. -/
@[expose] noncomputable def benchFlowG (mu lam : ℂ) (t : ℝ) : (Fin 2 → ℂ) ≃ₜ (Fin 2 → ℂ) :=
  benchHomeo.symm.trans ((benchFlowF mu lam t).trans benchHomeo)

@[simp]
theorem benchFlowG_apply (mu lam : ℂ) (t : ℝ) (y : Fin 2 → ℂ) :
    benchFlowG mu lam t y = benchHomeo (benchFlowF mu lam t (benchHomeo.symm y)) :=
  rfl

private lemma hasDerivAt_real_mul_const (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * (s : ℂ)) a t := by
  convert (hasDerivAt_id t).smul_const a using 1
  · ext s
    simp [Complex.real_smul, mul_comm]
  · simp

private lemma hasDerivAt_cexp_const_mul_real (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (a * (s : ℂ))) (a * Complex.exp (a * (t : ℂ))) t := by
  simpa only [mul_comm (Complex.exp _)] using (hasDerivAt_real_mul_const a t).cexp

/-- `benchFlowF` satisfies the continuous-time ODE $\frac{d}{dt} \phi_f^t(x) = F_f(\phi_f^t(x))$
for all $\mu, \lambda \in \mathbb{C}$ and $t \in \mathbb{R}$. -/
theorem benchFlowF_hasDerivAt (mu lam : ℂ) (t : ℝ) (x : Fin 2 → ℂ) :
    HasDerivAt (fun s : ℝ ↦ benchFlowF mu lam s x)
      (benchFieldF mu lam (benchFlowF mu lam t x)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · dsimp [benchFlowF, benchFlowFFun, benchFieldF]
    have h0 := (hasDerivAt_cexp_const_mul_real mu t).const_mul (x 0)
    simpa only [mul_assoc, mul_left_comm] using h0
  · dsimp only
    have hexp2 : (Complex.exp (mu * (t : ℂ))) ^ 2 = Complex.exp (2 * mu * (t : ℂ)) := by
      rw [sq, ← Complex.exp_add]
      ring_nf
    by_cases h : lam = 2 * mu
    · have hfun : (fun s : ℝ ↦ benchFlowF mu lam s x 1) =
          (fun s : ℝ ↦ (x 1 - lam * (s : ℂ) * x 0 ^ 2) * Complex.exp (lam * (s : ℂ))) := by
        ext s
        simp [benchFlowF, benchFlowFFun, h]
      change HasDerivAt (fun s : ℝ ↦ benchFlowF mu lam s x 1)
        (benchFieldF mu lam (benchFlowF mu lam t x) 1) t
      rw [hfun]
      have hlin : HasDerivAt (fun s : ℝ ↦ x 1 - lam * (s : ℂ) * x 0 ^ 2)
          (-(lam * x 0 ^ 2)) t := by
        have hmul : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ) * x 0 ^ 2) (lam * x 0 ^ 2) t := by
          simpa using (hasDerivAt_real_mul_const lam t).mul_const (x 0 ^ 2)
        have hneg : HasDerivAt (fun s : ℝ ↦ x 1 + -(lam * (s : ℂ) * x 0 ^ 2))
            (-(lam * x 0 ^ 2)) t :=
          hmul.neg.const_add (x 1)
        simpa only [← sub_eq_add_neg] using hneg
      have hprod := hlin.mul (hasDerivAt_cexp_const_mul_real lam t)
      convert hprod using 1
      dsimp [benchFlowF, benchFlowFFun, benchFieldF]
      simp only [h, ↓reduceIte]
      rw [mul_pow, hexp2]
      ring
    · have hsub : lam - 2 * mu ≠ 0 := sub_ne_zero.mpr h
      have hfun : (fun s : ℝ ↦ benchFlowF mu lam s x 1) =
          (fun s : ℝ ↦ x 1 * Complex.exp (lam * (s : ℂ)) +
            (lam * x 0 ^ 2 / (lam - 2 * mu)) *
              (Complex.exp (2 * mu * (s : ℂ)) - Complex.exp (lam * (s : ℂ)))) := by
        ext s
        simp [benchFlowF, benchFlowFFun, h]
      change HasDerivAt (fun s : ℝ ↦ benchFlowF mu lam s x 1)
        (benchFieldF mu lam (benchFlowF mu lam t x) 1) t
      rw [hfun]
      have hd1 := (hasDerivAt_cexp_const_mul_real lam t).const_mul (x 1)
      have hd2 := ((hasDerivAt_cexp_const_mul_real (2 * mu) t).sub
        (hasDerivAt_cexp_const_mul_real lam t)).const_mul (lam * x 0 ^ 2 / (lam - 2 * mu))
      have hsum := hd1.add hd2
      convert hsum using 1
      dsimp [benchFlowF, benchFlowFFun, benchFieldF]
      simp only [h, ↓reduceIte]
      rw [mul_pow, hexp2]
      field_simp [hsub]
      ring

/-- `benchFlowG` satisfies the continuous-time ODE
$\frac{d}{dt} \phi_g^t(y) = F_{g_{1,1}}(\phi_g^t(y))$ for all $\mu, \lambda \in \mathbb{C}$
and $t \in \mathbb{R}$. -/
theorem benchFlowG_hasDerivAt (mu lam : ℂ) (t : ℝ) (y : Fin 2 → ℂ) :
    HasDerivAt (fun s : ℝ ↦ benchFlowG mu lam s y)
      (benchFieldG mu lam 1 1 (benchFlowG mu lam t y)) t := by
  have hF := benchFlowF_hasDerivAt mu lam t (benchHomeo.symm y)
  have hcomp := benchHomeo_hasDerivAt_comp hF
  rw [benchHomeo_intertwines_fields] at hcomp
  simpa only [benchFlowG_apply] using hcomp

/-- At $\alpha = 1$ and $\beta = 1$, `benchHomeo` is a topological conjugacy between the
continuous-time ODE flows `benchFlowF mu lam t` and `benchFlowG mu lam t` for every
$t \in \mathbb{R}$. -/
theorem benchHomeo_isTopologicalConjugacy_flow (mu lam : ℂ) (t : ℝ) :
    benchHomeo.IsTopologicalConjugacy (benchFlowF mu lam t) (benchFlowG mu lam t) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro x
  rw [benchFlowG_apply, Homeomorph.symm_apply_apply]

/-- Nonlinear Koopman observable lifting $\Psi_f(x) = [x_1, x_2, x_1^2]^T$ for system $f$. -/
@[expose] def benchObsF (x : Fin 2 → ℂ) : Fin 3 → ℂ :=
  ![x 0, x 1, x 0 ^ 2]

/-- Nonlinear Koopman observable lifting $\Psi_g(y) = [y_1, y_2, (y_1 + y_2)^2]^T$ for system
$g$. -/
@[expose] def benchObsG (y : Fin 2 → ℂ) : Fin 3 → ℂ :=
  ![y 0, y 1, (y 0 + y 1) ^ 2]

/-- Exact finite-dimensional Koopman generator $K_f$. -/
@[expose] def benchKoopmanF (mu lam : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![mu, 0, 0; 0, lam, -lam; 0, 0, 2 * mu]

/-- Exact finite-dimensional Koopman generator $K_g(\alpha, \beta)$. -/
@[expose] def benchKoopmanG (mu lam alpha beta : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2 * alpha * mu - beta * lam, 2 * alpha * mu - 2 * beta * lam, beta * lam;
     beta * lam - alpha * mu, 2 * beta * lam - alpha * mu, -beta * lam;
     0, 0, 2 * alpha * mu]

/-- Exact Lie-derivative closure $K_f \Psi_f(x) = [\mu x_1, \lambda(x_2 - x_1^2), 2\mu x_1^2]^T$. -/
theorem benchKoopmanF_closure (mu lam : ℂ) (x : Fin 2 → ℂ) :
    benchKoopmanF mu lam *ᵥ benchObsF x = ![mu * x 0, lam * (x 1 - x 0 ^ 2), 2 * mu * x 0 ^ 2] := by
  ext i
  fin_cases i
  · simp [benchKoopmanF, benchObsF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [benchKoopmanF, benchObsF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [benchKoopmanF, benchObsF, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact Lie-derivative closure
$K_g \Psi_g(y) = [F_{g,1}(y), F_{g,2}(y), 2\alpha\mu(y_1+y_2)^2]^T$. -/
theorem benchKoopmanG_closure (mu lam alpha beta : ℂ) (y : Fin 2 → ℂ) :
    benchKoopmanG mu lam alpha beta *ᵥ benchObsG y =
      ![benchFieldG mu lam alpha beta y 0, benchFieldG mu lam alpha beta y 1,
        2 * alpha * mu * (y 0 + y 1) ^ 2] := by
  ext i
  fin_cases i
  · dsimp [benchKoopmanG, benchObsG, benchFieldG, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_three]
    dsimp
    ring
  · dsimp [benchKoopmanG, benchObsG, benchFieldG, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_three]
    dsimp
    ring
  · simp [benchKoopmanG, benchObsG, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Lifted observable-space similarity matrix $S = \mathrm{diag}(H, 1)$ intertwining $\Psi_f$ and
$\Psi_g$. -/
@[expose] def benchObsLiftMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2, -1, 0; -1, 1, 0; 0, 0, 1]

/-- Inverse of `benchObsLiftMat`. -/
@[expose] def benchObsLiftInvMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 1, 0; 1, 2, 0; 0, 0, 1]

theorem benchObsLiftMat_mul_inv : benchObsLiftMat * benchObsLiftInvMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [benchObsLiftMat, benchObsLiftInvMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem benchObsLiftInvMat_mul : benchObsLiftInvMat * benchObsLiftMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [benchObsLiftMat, benchObsLiftInvMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- At $\alpha = 1, \beta = 1$, $S$ maps $\Psi_f(x)$ directly to $\Psi_g(h(x))$. -/
theorem benchObsLiftMat_intertwines_obs (x : Fin 2 → ℂ) :
    benchObsLiftMat *ᵥ benchObsF x = benchObsG (benchHomeo x) := by
  ext i
  fin_cases i
  · simp [benchObsLiftMat, benchObsF, benchObsG, benchHomeo, benchHomeoMat,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [benchObsLiftMat, benchObsF, benchObsG, benchHomeo, benchHomeoMat,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [benchObsLiftMat, benchObsF, benchObsG, benchHomeo, benchHomeoMat,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- At $\alpha = 1$ and $\beta = 1$, the Koopman generators $K_f$ and $K_g(1, 1)$ are similar via
$S$: $K_f = S^{-1} K_g(1, 1) S$ (Section 5.1). -/
theorem benchKoopman_similar_at_one (mu lam : ℂ) :
    benchKoopmanF mu lam = benchObsLiftInvMat * benchKoopmanG mu lam 1 1 * benchObsLiftMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [benchKoopmanF, benchKoopmanG, benchObsLiftMat, benchObsLiftInvMat,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The observable-space similarity matrix $S$ is not unitary ($S^* S \ne I$), illustrating
Remark 5 and Section 5.1. -/
theorem benchObsLiftMat_not_unitary :
    benchObsLiftMat ∉ Matrix.unitaryGroup (Fin 3) ℂ := by
  intro hU
  have h00 : (benchObsLiftMatᴴ * benchObsLiftMat) 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0 := by
    have hmul : benchObsLiftMatᴴ * benchObsLiftMat = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using hU.1
    rw [hmul]
  simp [benchObsLiftMat, Matrix.mul_apply, Fin.sum_univ_three] at h00

end BenchmarkingExample

section EngineeringExample

/-- Piecewise flight / ground-contact vertical acceleration $\ddot{y}$ for the
single-degree-of-freedom hopping actuator: $\ddot{y} = -g$ in flight
($y > l_0$) and $\ddot{y} = -g + F_L(y, \dot{y}, u) / m$ during ground contact ($y \le l_0$). -/
@[expose] noncomputable def hoppingAccel (m g l₀ : ℝ) (F_L : ℝ → ℝ → ℝ → ℝ) (y dy u : ℝ) : ℝ :=
  if l₀ < y then -g else -g + F_L y dy u / m

theorem hoppingAccel_flight {m g l₀ : ℝ} {F_L : ℝ → ℝ → ℝ → ℝ} {y dy u : ℝ} (hy : l₀ < y) :
    hoppingAccel m g l₀ F_L y dy u = -g :=
  ite_eq_left_iff.mpr fun h ↦ absurd hy h

theorem hoppingAccel_ground {m g l₀ : ℝ} {F_L : ℝ → ℝ → ℝ → ℝ} {y dy u : ℝ} (hy : y ≤ l₀) :
    hoppingAccel m g l₀ F_L y dy u = -g + F_L y dy u / m :=
  ite_eq_right_iff.mpr fun h ↦ absurd hy (not_le.mpr h)

/-- Discrete base-2 mutual information $I(X; Y) = \sum_{x, y} p(x, y) \log_2 \frac{p(x, y)}
{p_X(x) p_Y(y)}$ for a finite joint distribution
$p : \alpha \times \beta \to \mathbb{R}$, with zero contribution when $p(x, y) = 0$. -/
@[expose] noncomputable def discreteMutualInfo {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) : ℝ :=
  ∑ x : α, ∑ y : β,
    if p (x, y) = 0 then 0
    else p (x, y) * Real.logb 2 (p (x, y) / ((∑ y' : β, p (x, y')) * (∑ x' : α, p (x', y))))

theorem discreteMutualInfo_def {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) :
    discreteMutualInfo p =
      ∑ x : α, ∑ y : β,
        if p (x, y) = 0 then 0
        else p (x, y) * Real.logb 2 (p (x, y) / ((∑ y' : β, p (x, y')) * (∑ x' : α, p (x', y)))) :=
  rfl

/-- State-dependent morphological computation $MC = I(w_{n+1}; w_n) - I(u; s)$ defined as the
difference between consecutive world-state mutual information
and actuator-sensor mutual information. -/
@[expose] noncomputable def morphologicalComputation
    {W U S : Type*} [Fintype W] [Fintype U] [Fintype S]
    (pWorld : W × W → ℝ) (pActSensor : U × S → ℝ) : ℝ :=
  discreteMutualInfo pWorld - discreteMutualInfo pActSensor

theorem morphologicalComputation_def
    {W U S : Type*} [Fintype W] [Fintype U] [Fintype S]
    (pWorld : W × W → ℝ) (pActSensor : U × S → ℝ) :
    morphologicalComputation pWorld pActSensor =
      discreteMutualInfo pWorld - discreteMutualInfo pActSensor :=
  rfl

/-- For a product joint distribution $p(x, y) = p_X(x) p_Y(y)$ of two probability distributions
($\sum_x p_X(x) = 1$, $\sum_y p_Y(y) = 1$), the discrete mutual information vanishes. -/
theorem discreteMutualInfo_eq_zero_of_prod {α β : Type*} [Fintype α] [Fintype β]
    (pX : α → ℝ) (pY : β → ℝ) (hpX : ∑ x, pX x = 1) (hpY : ∑ y, pY y = 1) :
    discreteMutualInfo (fun xy : α × β ↦ pX xy.1 * pY xy.2) = 0 := by
  unfold discreteMutualInfo
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  split_ifs with h0
  · rfl
  · have hm1 : (∑ y' : β, pX x * pY y') = pX x := by
      rw [← Finset.mul_sum, hpY, mul_one]
    have hm2 : (∑ x' : α, pX x' * pY y) = pY y := by
      rw [← Finset.sum_mul, hpX, one_mul]
    rw [hm1, hm2, div_self h0, Real.logb_one, mul_zero]

/-- Nonzero evaluation witness for `hoppingAccel` during ground contact. -/
theorem hoppingAccel_ground_nonzero :
    hoppingAccel 2 10 1 (fun _ _ _ ↦ 30) 0 0 0 = 5 := by
  rw [hoppingAccel_ground (by norm_num)]
  norm_num

/-- Nonzero evaluation witness for `discreteMutualInfo`: for two maximally correlated uniform binary
variables $p(x, y) = \frac{1}{2} \mathbf{1}_{x = y}$, $I(X; Y) = 1$. -/
theorem discreteMutualInfo_diag_two_eq_one :
    discreteMutualInfo (fun xy : Fin 2 × Fin 2 ↦ if xy.1 = xy.2 then (1 / 2 : ℝ) else 0) = 1 := by
  rw [discreteMutualInfo_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  norm_num

/-- Nonzero evaluation witness for `morphologicalComputation`: a deterministic binary world
transition coupled with an independent actuator-sensor product distribution gives $MC = 1$. -/
theorem morphologicalComputation_nonzero_witness :
    morphologicalComputation
      (fun xy : Fin 2 × Fin 2 ↦ if xy.1 = xy.2 then (1 / 2 : ℝ) else 0)
      (fun _ : Fin 2 × Fin 2 ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ)) = 1 := by
  rw [morphologicalComputation_def, discreteMutualInfo_diag_two_eq_one,
    discreteMutualInfo_eq_zero_of_prod (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (by norm_num) (by norm_num),
    sub_zero]

end EngineeringExample

end Papers.arxiv_2409_18681
