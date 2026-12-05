module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Glaz, "Efficient pseudometrics for
   data-driven comparisons of nonlinear dynamical systems", arXiv:2409.18681,
   https://arxiv.org/abs/2409.18681, DOI: https://doi.org/10.1007/s11071-025-11085-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18681.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Benchmarking and Engineering Examples for Deviation from Conjugacy

This module formalizes the mathematical constructions and exact analytical properties of the two
application systems in Section 5 of Bryan Glaz, *Efficient pseudometrics for
data-driven comparisons of nonlinear dynamical systems* (`arXiv:2409.18681`).

## Main declarations

- `benchFieldF`, `benchFieldG`, `benchHomeoMat`, `benchHomeo`: the two-parameter nonlinear ODE
  systems and linear homeomorphism $h$.
- `benchHomeo_intertwines_fields`, `benchHomeo_isTopologicalConjugacy`: exact vector-field and
  discrete-step topological conjugacy at $\alpha = 1, \beta = 1$.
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
  - Eqs. `\label{sys_f}`, `\label{h_xy}` (lines 754–795)
  - Eqs. `\label{K_f_example}`, `\label{K_g_example}` (lines 799–821)
  - Eqs. `\label{hopping}`, `\label{MI}` (lines 930–952)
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
Remark `\ref{phi_advantage}` and Section 5.1. -/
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
noncomputable def discreteMutualInfo {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) : ℝ :=
  ∑ x : α, ∑ y : β,
    if p (x, y) = 0 then 0
    else p (x, y) * Real.logb 2 (p (x, y) / ((∑ y' : β, p (x, y')) * (∑ x' : α, p (x', y))))

/-- State-dependent morphological computation $MC = I(w_{n+1}; w_n) - I(u; s)$ defined as the
difference between consecutive world-state mutual information
and actuator-sensor mutual information. -/
noncomputable def morphologicalComputation
    {W U S : Type*} [Fintype W] [Fintype U] [Fintype S]
    (pWorld : W × W → ℝ) (pActSensor : U × S → ℝ) : ℝ :=
  discreteMutualInfo pWorld - discreteMutualInfo pActSensor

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

end EngineeringExample

end Papers.arxiv_2409_18681
