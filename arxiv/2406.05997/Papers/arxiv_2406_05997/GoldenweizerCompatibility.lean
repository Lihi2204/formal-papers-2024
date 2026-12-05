module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "Symmetries in the linear
   theory of the deformation of thin shells", arXiv:2406.05997 (v2),
   https://arxiv.org/abs/2406.05997. Original paper copyright (c) 2024 Yoshiki Jikumaru, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05997.DeformationStrains

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gol'denweizer's Compatibility Conditions and Equivalence with Novozhilov's Equations

This module formalizes the linearized Gauss–Weingarten system, the explicit strain-based
perturbation matrices $L'$ and $M'$, Gol'denweizer's compatibility conditions as the first-order
zero-curvature equation $L'_\beta - M'_\alpha = [L', M] + [L, M']$, and their equivalence with
Novozhilov's compatibility equations from Yoshiki Jikumaru, *Symmetries in the linear theory of the
deformation of thin shells*, `arXiv:2406.05997v2`, in Lean with standard Lean axioms:

1. **Lemma 6.1 (linearized Gauss–Weingarten formulas & first-order zero curvature)**: defines
   $L' = \Omega_\alpha + [L, \Omega]$ and $M' = \Omega_\beta + [M, \Omega]$, proves the exact
   second-order residual identity for the scaled family $\Phi_t = \Phi(E + t\Omega)$ and its
   vanishing first derivative at $t = 0$, and derives the first-order zero-curvature compatibility
   equation $L'_\beta - M'_\alpha = [L', M] + [L, M']$ from $L_\beta - M_\alpha = [L, M]$.
2. **Lemma 6.2 (explicit strain-based $L'$ and $M'$)**: computes $\Omega_\alpha + [L, \Omega]$
   and $\Omega_\beta + [M, \Omega]$ explicitly for $\Omega = \Omega(\omega_1, \omega_2, \vartheta,
   \psi)$ and establishes their strain-based matrix forms both abstractly and for $C^2$
   displacements on a curvature-line surface.
3. **Theorem 6.3 (Gol'denweizer's compatibility conditions)**: establishes every intermediate matrix
   expression ($L'_\beta$, $M'_\alpha$, $L'_\beta - M'_\alpha$, $[L', M]$, $[L, M']$,
   $[L', M] + [L, M']$), proves the pointwise and domain equivalences between
   $L'_\beta - M'_\alpha = [L', M] + [L, M']$ and the three Gol'denweizer scalar equations, and
   proves that displacement-induced strains of a $C^4$ curvature-line surface under $C^3$
   displacements automatically satisfy `IsGoldenweizerStrainsOn`.
4. **Appendix (Novozhilov's equations (5.6'), (5.6''), (5.6'''))**: proves the rewritten formulas
   for $P$ and $Q$ and the exact equivalences between Gol'denweizer's three equations and
   Novozhilov's equations.

## Main declarations

- Lemma 6.1: `linMatL`, `linMatM`, `lem_6_1_scaled_partialX`, `lem_6_1_scaled_partialY`,
  `lem_6_1_hasDerivAt_residualX`, `lem_6_1_hasDerivAt_residualY`, `lem_6_1_firstOrder_algebra`,
  `linZeroCurvature_of_matGMC`.
- Lemma 6.2: `goldenweizerH0'`, `goldenweizerK0'`, `strainMatL'`, `strainMatM'`,
  `linMatL_connMatL_omegaMat`, `linMatM_connMatM_omegaMat`, `lem_6_2_linMatL_eq`,
  `lem_6_2_linMatM_eq`, `lem_6_2_surface_linMatL_eq`, `lem_6_2_surface_linMatM_eq`.
- Theorem 6.3: `IsGoldenweizerSystemOn`, `IsGoldenweizerStrainsOn`, `matPartialY_strainMatL'`,
  `matPartialX_strainMatM'`, `matPartialY_strainMatL'_sub_matPartialX_strainMatM'`,
  `matComm_strainMatL'_connMatM`, `matComm_connMatL_strainMatM'`,
  `matComm_strainMatL'_add_connMatL_strainMatM'`, `theorem_6_3_goldenweizer_at_iff`,
  `theorem_6_3_goldenweizer_iff`, `isGoldenweizerStrainsOn_of_displacements`.
- Appendix: `strainP_novozhilov_eq`, `strainQ_novozhilov_eq`, `novozhilov_eq_5_6_iii_iff`,
  `novozhilov_eq_5_6_iii_radius_iff`, `novozhilov_eq_5_6_i_iff`, `novozhilov_eq_5_6_ii_iff`.

## Source correspondence

Corresponds to Section 6 (*The compatibility condition of the strains*, Lemma 6.1, Lemma 6.2,
Theorem 6.3, eqs. (25)–(38)) and the compiled Appendix (eq. (69) and Novozhilov's equations
(5.6'), (5.6''), (5.6''')) of `arXiv:2406.05997v2`.

## Formalization Notes

Two minor typographical slips in `arXiv:2406.05997v2` are repaired here:
1. In Lemma 6.2 (`M'` matrix, `main_2nd.tex:429`), the `(1, 2)` entry is printed as $K_\circ$
   instead of $K_\circ'$ (the proof on line 460 and eq. (33) on line 494 both use the correct
   $K_\circ'$).
2. In the Appendix (`main_2nd.tex:744`), the curvature-change terms of Novozhilov's eq. (5.6''')
   are printed as $(-k_1)/R_1 + (-k_2)/R_2$ instead of $(-k_1)/R_2 + (-k_2)/R_1$ (from
   $H_\circ' K_\circ + H_\circ K_\circ' = (-k_1 A_1)(A_2 / R_2) + (A_1 / R_1)(-k_2 A_2)$).
-/

public section

open Matrix Set WithLp
open scoped EuclideanSpace Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2406_05997

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Lemma 6.1: Linearized Gauss–Weingarten formulas and first-order zero curvature -/

section Lemma61

/-- First linearized Gauss–Weingarten perturbation matrix
$L' = \Omega_\alpha + [L, \Omega]$ (Lemma 6.1, eq. (28)). -/
def linMatL (L Ω : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  matPartialX Ω x + matComm (L x) (Ω x)

/-- Second linearized Gauss–Weingarten perturbation matrix
$M' = \Omega_\beta + [M, \Omega]$ (Lemma 6.1, eq. (28)). -/
def linMatM (M Ω : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  matPartialY Ω x + matComm (M x) (Ω x)

theorem linMatL_def (L Ω : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) :
    linMatL L Ω = fun x ↦ matPartialX Ω x + matComm (L x) (Ω x) := by rfl
@[simp, grind =] theorem linMatL_apply (L Ω : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) :
    linMatL L Ω x = matPartialX Ω x + matComm (L x) (Ω x) := by rfl
theorem linMatM_def (M Ω : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) :
    linMatM M Ω = fun x ↦ matPartialY Ω x + matComm (M x) (Ω x) := by rfl
@[simp, grind =] theorem linMatM_apply (M Ω : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²) :
    linMatM M Ω x = matPartialY Ω x + matComm (M x) (Ω x) := by rfl

/-- Exact algebraic identity underlying Lemma 6.1 (lines 408–410):
$(E - \Omega)(L + L\Omega + \Omega_\alpha) = L + (\Omega_\alpha + [L, \Omega]) -
\Omega(L\Omega + \Omega_\alpha)$. -/
theorem lem_6_1_firstOrder_algebra (L Ω Ωα : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 - Ω) * (L + L * Ω + Ωα) = L + (Ωα + matComm L Ω) - Ω * (L * Ω + Ωα) := by
  simp only [matComm_def, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul]
  abel

/-- **Lemma 6.1 (exact scaled $\alpha$-derivative identity)**: if $\Phi_\alpha = \Phi L$ at $x$,
then the scaled deformed frame $\Phi_t = \Phi(E + t\Omega)$ satisfies
$(\Phi_t)_\alpha - \Phi_t(L + t L') = -t^2 \Phi \Omega L'$. -/
theorem lem_6_1_scaled_partialX {Φ L Ω : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hΦ : ∀ i j, DifferentiableAt ℝ (fun y ↦ Φ y i j) x)
    (hΩ : ∀ i j, DifferentiableAt ℝ (fun y ↦ Ω y i j) x)
    (hGW : matPartialX Φ x = Φ x * L x) (t : ℝ) :
    matPartialX (fun y ↦ Φ y * (1 + t • Ω y)) x -
        Φ x * (1 + t • Ω x) * (L x + t • linMatL L Ω x) =
      -(t ^ 2) • (Φ x * (Ω x * linMatL L Ω x)) := by
  have h1Ω : ∀ i j, DifferentiableAt ℝ (fun y ↦ (1 + t • Ω y) i j) x := fun i j ↦
    (differentiableAt_const _).fun_add ((hΩ i j).const_mul t)
  have hpart : matPartialX (fun y ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) + t • Ω y) x =
      t • matPartialX Ω x := by
    ext i j
    simp only [matPartialX_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [MinimalSurface.partialX_add (differentiableAt_const _) ((hΩ i j).const_mul t),
      MinimalSurface.partialX_const, zero_add, MinimalSurface.partialX_const_mul]
  rw [matPartialX_mul hΦ h1Ω, hGW, hpart]
  ext i j
  simp only [linMatL_apply, matComm_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_eq_mul]
  ring

/-- **Lemma 6.1 (exact scaled $\beta$-derivative identity)**: if $\Phi_\beta = \Phi M$ at $x$,
then the scaled deformed frame $\Phi_t = \Phi(E + t\Omega)$ satisfies
$(\Phi_t)_\beta - \Phi_t(M + t M') = -t^2 \Phi \Omega M'$. -/
theorem lem_6_1_scaled_partialY {Φ M Ω : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hΦ : ∀ i j, DifferentiableAt ℝ (fun y ↦ Φ y i j) x)
    (hΩ : ∀ i j, DifferentiableAt ℝ (fun y ↦ Ω y i j) x)
    (hGW : matPartialY Φ x = Φ x * M x) (t : ℝ) :
    matPartialY (fun y ↦ Φ y * (1 + t • Ω y)) x -
        Φ x * (1 + t • Ω x) * (M x + t • linMatM M Ω x) =
      -(t ^ 2) • (Φ x * (Ω x * linMatM M Ω x)) := by
  have h1Ω : ∀ i j, DifferentiableAt ℝ (fun y ↦ (1 + t • Ω y) i j) x := fun i j ↦
    (differentiableAt_const _).fun_add ((hΩ i j).const_mul t)
  have hpart : matPartialY (fun y ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) + t • Ω y) x =
      t • matPartialY Ω x := by
    ext i j
    simp only [matPartialY_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [MinimalSurface.partialY_add (differentiableAt_const _) ((hΩ i j).const_mul t),
      MinimalSurface.partialY_const, zero_add, MinimalSurface.partialY_const_mul]
  rw [matPartialY_mul hΦ h1Ω, hGW, hpart]
  ext i j
  simp only [linMatM_apply, matComm_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_eq_mul]
  ring

/-- **Lemma 6.1 (first-order vanishing of the $\alpha$-residual)**: the residual
$(\Phi_t)_\alpha - \Phi_t(L + t L')$ has derivative $0$ at $t = 0$. -/
theorem lem_6_1_hasDerivAt_residualX {Φ L Ω : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hΦ : ∀ i j, DifferentiableAt ℝ (fun y ↦ Φ y i j) x)
    (hΩ : ∀ i j, DifferentiableAt ℝ (fun y ↦ Ω y i j) x)
    (hGW : matPartialX Φ x = Φ x * L x) :
    HasDerivAt (fun t : ℝ ↦ matPartialX (fun y ↦ Φ y * (1 + t • Ω y)) x -
        Φ x * (1 + t • Ω x) * (L x + t • linMatL L Ω x)) 0 0 := by
  have hfun : (fun t : ℝ ↦ matPartialX (fun y ↦ Φ y * (1 + t • Ω y)) x -
      Φ x * (1 + t • Ω x) * (L x + t • linMatL L Ω x)) =
      fun t ↦ -(t ^ 2) • (Φ x * (Ω x * linMatL L Ω x)) :=
    funext fun t ↦ lem_6_1_scaled_partialX hΦ hΩ hGW t
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).fun_neg
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  simpa [Matrix.smul_apply, smul_eq_mul] using
    hd.mul_const ((Φ x * (Ω x * linMatL L Ω x)) i j)

/-- **Lemma 6.1 (first-order vanishing of the $\beta$-residual)**: the residual
$(\Phi_t)_\beta - \Phi_t(M + t M')$ has derivative $0$ at $t = 0$. -/
theorem lem_6_1_hasDerivAt_residualY {Φ M Ω : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hΦ : ∀ i j, DifferentiableAt ℝ (fun y ↦ Φ y i j) x)
    (hΩ : ∀ i j, DifferentiableAt ℝ (fun y ↦ Ω y i j) x)
    (hGW : matPartialY Φ x = Φ x * M x) :
    HasDerivAt (fun t : ℝ ↦ matPartialY (fun y ↦ Φ y * (1 + t • Ω y)) x -
        Φ x * (1 + t • Ω x) * (M x + t • linMatM M Ω x)) 0 0 := by
  have hfun : (fun t : ℝ ↦ matPartialY (fun y ↦ Φ y * (1 + t • Ω y)) x -
      Φ x * (1 + t • Ω x) * (M x + t • linMatM M Ω x)) =
      fun t ↦ -(t ^ 2) • (Φ x * (Ω x * linMatM M Ω x)) :=
    funext fun t ↦ lem_6_1_scaled_partialY hΦ hΩ hGW t
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).fun_neg
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  simpa [Matrix.smul_apply, smul_eq_mul] using
    hd.mul_const ((Φ x * (Ω x * linMatM M Ω x)) i j)

private lemma diffAt_matMul {A B : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (hB : ∀ i j, DifferentiableAt ℝ (fun y ↦ B y i j) x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ (A y * B y) i j) x := by
  simpa only [Matrix.mul_apply] using
    DifferentiableAt.fun_sum fun k _ ↦ (hA i k).fun_mul (hB k j)

private lemma diffAt_matComm {A B : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (hB : ∀ i j, DifferentiableAt ℝ (fun y ↦ B y i j) x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ matComm (A y) (B y) i j) x :=
  (diffAt_matMul hA hB i j).fun_sub (diffAt_matMul hB hA i j)

/-- **First-order zero-curvature compatibility equation** (eq. (27)): if $L, M$ satisfy the
zero-curvature GMC equation $L_\beta - M_\alpha = [L, M]$ at $x$ and $\Omega$ is entrywise $C^2$
at $x$, then $L' = \Omega_\alpha + [L, \Omega]$ and $M' = \Omega_\beta + [M, \Omega]$ satisfy
$L'_\beta - M'_\alpha = [L', M] + [L, M']$. -/
theorem linZeroCurvature_of_matGMC {L M Ω : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hL : ∀ i j, DifferentiableAt ℝ (fun y ↦ L y i j) x)
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hΩ : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ Ω y i j) x)
    (hGMC : matPartialY L x - matPartialX M x = matComm (L x) (M x)) :
    matPartialY (linMatL L Ω) x - matPartialX (linMatM M Ω) x =
      matComm (linMatL L Ω x) (M x) + matComm (L x) (linMatM M Ω x) := by
  have hΩd : ∀ i j, DifferentiableAt ℝ (fun y ↦ Ω y i j) x :=
    fun i j ↦ (hΩ i j).differentiableAt (by norm_num)
  have hΩX : ∀ i j, DifferentiableAt ℝ (fun y ↦ matPartialX Ω y i j) x := fun i j ↦ by
    simpa only [matPartialX_apply] using (MinimalSurface.differentiableAt_partials_of_contDiffAt
      (hΩ i j)).1
  have hΩY : ∀ i j, DifferentiableAt ℝ (fun y ↦ matPartialY Ω y i j) x := fun i j ↦ by
    simpa only [matPartialY_apply] using (MinimalSurface.differentiableAt_partials_of_contDiffAt
      (hΩ i j)).2
  have hLY : matPartialY (linMatL L Ω) x =
      matPartialY (matPartialX Ω) x +
        (matPartialY L x * Ω x + L x * matPartialY Ω x -
          (matPartialY Ω x * L x + Ω x * matPartialY L x)) := by
    rw [linMatL_def, matPartialY_add hΩX (diffAt_matComm hL hΩd)]
    congr 1
    rw [show (fun y ↦ matComm (L y) (Ω y)) = fun y ↦ L y * Ω y - Ω y * L y from rfl,
      matPartialY_sub (diffAt_matMul hL hΩd) (diffAt_matMul hΩd hL),
      matPartialY_mul hL hΩd, matPartialY_mul hΩd hL]
  have hMX : matPartialX (linMatM M Ω) x =
      matPartialX (matPartialY Ω) x +
        (matPartialX M x * Ω x + M x * matPartialX Ω x -
          (matPartialX Ω x * M x + Ω x * matPartialX M x)) := by
    rw [linMatM_def, matPartialX_add hΩY (diffAt_matComm hM hΩd)]
    congr 1
    rw [show (fun y ↦ matComm (M y) (Ω y)) = fun y ↦ M y * Ω y - Ω y * M y from rfl,
      matPartialX_sub (diffAt_matMul hM hΩd) (diffAt_matMul hΩd hM),
      matPartialX_mul hM hΩd, matPartialX_mul hΩd hM]
  have hcomm_GMC : (matPartialY L x - matPartialX M x) * Ω x -
      Ω x * (matPartialY L x - matPartialX M x) =
      matComm (matComm (L x) (M x)) (Ω x) := by
    rw [hGMC]; rfl
  have hjac := matComm_jacobi (L x) (M x) (Ω x)
  rw [hLY, hMX, matPartialX_matPartialY_eq hΩ]
  simp only [linMatL_apply, linMatM_apply, matComm_def, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc] at hcomm_GMC hjac ⊢
  ext i j
  have h1 := congrFun (congrFun hcomm_GMC i) j
  have h2 := congrFun (congrFun hjac i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h1 h2 ⊢
  linarith

end Lemma61

/-! ### 2. Lemma 6.2: Explicit strain-based forms of `L'` and `M'` -/

section Lemma62

/-- Scaled first curvature change $H_\circ' = -k_1 A_1$ (Lemma 6.2). -/
def goldenweizerH0' (A₁ k₁ : ℝ² → ℝ) (x : ℝ²) : ℝ := -k₁ x * A₁ x

/-- Scaled second curvature change $K_\circ' = -k_2 A_2$ (Lemma 6.2). -/
def goldenweizerK0' (A₂ k₂ : ℝ² → ℝ) (x : ℝ²) : ℝ := -k₂ x * A₂ x

theorem goldenweizerH0'_def (A₁ k₁ : ℝ² → ℝ) :
    goldenweizerH0' A₁ k₁ = fun x ↦ -k₁ x * A₁ x := by rfl
@[simp, grind =] theorem goldenweizerH0'_apply (A₁ k₁ : ℝ² → ℝ) (x : ℝ²) :
    goldenweizerH0' A₁ k₁ x = -k₁ x * A₁ x := by rfl
theorem goldenweizerK0'_def (A₂ k₂ : ℝ² → ℝ) :
    goldenweizerK0' A₂ k₂ = fun x ↦ -k₂ x * A₂ x := by rfl
@[simp, grind =] theorem goldenweizerK0'_apply (A₂ k₂ : ℝ² → ℝ) (x : ℝ²) :
    goldenweizerK0' A₂ k₂ x = -k₂ x * A₂ x := by rfl

/-- Explicit strain-based first perturbation matrix $L'$ (Lemma 6.2, eq. (29)). -/
def strainMatL' (A₁ p H0 P ω ωα H0' τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![p * ω, P + ωα, H0'], ![-P, -(p * ω), τ * A₁ - H0 * ω], ![-H0', -(τ * A₁), 0]]

/-- Explicit strain-based second perturbation matrix $M'$ (Lemma 6.2, eq. (29), repairing the
printed `(1, 2)` entry $K_\circ$ to $K_\circ'$). -/
def strainMatM' (A₂ q K0 Q ω ωβ K0' τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-(q * ω), -Q, τ * A₂ - K0 * ω], ![Q + ωβ, q * ω, K0'], ![-(τ * A₂), -K0', 0]]

theorem strainMatL'_def (A₁ p H0 P ω ωα H0' τ : ℝ) :
    strainMatL' A₁ p H0 P ω ωα H0' τ =
      Matrix.of ![![p * ω, P + ωα, H0'], ![-P, -(p * ω), τ * A₁ - H0 * ω],
        ![-H0', -(τ * A₁), 0]] := by rfl
theorem strainMatM'_def (A₂ q K0 Q ω ωβ K0' τ : ℝ) :
    strainMatM' A₂ q K0 Q ω ωβ K0' τ =
      Matrix.of ![![-(q * ω), -Q, τ * A₂ - K0 * ω], ![Q + ωβ, q * ω, K0'],
        ![-(τ * A₂), -K0', 0]] := by rfl

@[simp, grind =] theorem strainMatL'_00 (A₁ p H0 P ω ωα H0' τ : ℝ) :
    strainMatL' A₁ p H0 P ω ωα H0' τ 0 0 = p * ω := by rfl
@[simp, grind =] theorem strainMatL'_01 (A₁ p H0 P ω ωα H0' τ : ℝ) :
    strainMatL' A₁ p H0 P ω ωα H0' τ 0 1 = P + ωα := by rfl
@[simp, grind =] theorem strainMatL'_02 (A₁ p H0 P ω ωα H0' τ : ℝ) :
    strainMatL' A₁ p H0 P ω ωα H0' τ 0 2 = H0' := by rfl
@[simp, grind =] theorem strainMatL'_10 (A₁ p H0 P ω ωα H0' τ : ℝ) :
    strainMatL' A₁ p H0 P ω ωα H0' τ 1 0 = -P := by rfl
@[simp, grind =] theorem strainMatL'_11 (A₁ p H0 P ω ωα H0' τ : ℝ) :
    strainMatL' A₁ p H0 P ω ωα H0' τ 1 1 = -(p * ω) := by rfl
@[simp, grind =] theorem strainMatL'_12 (A₁ p H0 P ω ωα H0' τ : ℝ) :
    strainMatL' A₁ p H0 P ω ωα H0' τ 1 2 = τ * A₁ - H0 * ω := by rfl
@[simp, grind =] theorem strainMatL'_20 (A₁ p H0 P ω ωα H0' τ : ℝ) :
    strainMatL' A₁ p H0 P ω ωα H0' τ 2 0 = -H0' := by rfl
@[simp, grind =] theorem strainMatL'_21 (A₁ p H0 P ω ωα H0' τ : ℝ) :
    strainMatL' A₁ p H0 P ω ωα H0' τ 2 1 = -(τ * A₁) := by rfl
@[simp, grind =] theorem strainMatL'_22 (A₁ p H0 P ω ωα H0' τ : ℝ) :
    strainMatL' A₁ p H0 P ω ωα H0' τ 2 2 = 0 := by rfl

@[simp, grind =] theorem strainMatM'_00 (A₂ q K0 Q ω ωβ K0' τ : ℝ) :
    strainMatM' A₂ q K0 Q ω ωβ K0' τ 0 0 = -(q * ω) := by rfl
@[simp, grind =] theorem strainMatM'_01 (A₂ q K0 Q ω ωβ K0' τ : ℝ) :
    strainMatM' A₂ q K0 Q ω ωβ K0' τ 0 1 = -Q := by rfl
@[simp, grind =] theorem strainMatM'_02 (A₂ q K0 Q ω ωβ K0' τ : ℝ) :
    strainMatM' A₂ q K0 Q ω ωβ K0' τ 0 2 = τ * A₂ - K0 * ω := by rfl
@[simp, grind =] theorem strainMatM'_10 (A₂ q K0 Q ω ωβ K0' τ : ℝ) :
    strainMatM' A₂ q K0 Q ω ωβ K0' τ 1 0 = Q + ωβ := by rfl
@[simp, grind =] theorem strainMatM'_11 (A₂ q K0 Q ω ωβ K0' τ : ℝ) :
    strainMatM' A₂ q K0 Q ω ωβ K0' τ 1 1 = q * ω := by rfl
@[simp, grind =] theorem strainMatM'_12 (A₂ q K0 Q ω ωβ K0' τ : ℝ) :
    strainMatM' A₂ q K0 Q ω ωβ K0' τ 1 2 = K0' := by rfl
@[simp, grind =] theorem strainMatM'_20 (A₂ q K0 Q ω ωβ K0' τ : ℝ) :
    strainMatM' A₂ q K0 Q ω ωβ K0' τ 2 0 = -(τ * A₂) := by rfl
@[simp, grind =] theorem strainMatM'_21 (A₂ q K0 Q ω ωβ K0' τ : ℝ) :
    strainMatM' A₂ q K0 Q ω ωβ K0' τ 2 1 = -K0' := by rfl
@[simp, grind =] theorem strainMatM'_22 (A₂ q K0 Q ω ωβ K0' τ : ℝ) :
    strainMatM' A₂ q K0 Q ω ωβ K0' τ 2 2 = 0 := by rfl

/-- Explicit entrywise computation of $L' = \Omega_\alpha + [L, \Omega]$ (Lemma 6.2 proof,
eq. (30)₁). -/
theorem linMatL_connMatL_omegaMat (p H0 ω₁ ω₂ ϑ ψ : ℝ² → ℝ) (x : ℝ²) :
    linMatL (fun y ↦ connMatL (p y) (H0 y))
        (fun y ↦ omegaMat (ω₁ y) (ω₂ y) (ϑ y) (ψ y)) x =
      Matrix.of
        ![![p x * (ω₁ x + ω₂ x), MinimalSurface.partialX ω₂ x - H0 x * ψ x,
            MinimalSurface.partialX ϑ x + p x * ψ x],
          ![MinimalSurface.partialX ω₁ x + H0 x * ψ x, -(p x * (ω₁ x + ω₂ x)),
            MinimalSurface.partialX ψ x - p x * ϑ x - H0 x * ω₁ x],
          ![-(MinimalSurface.partialX ϑ x + p x * ψ x),
            -MinimalSurface.partialX ψ x + p x * ϑ x - H0 x * ω₂ x, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm_def, Matrix.mul_apply, Fin.sum_univ_three,
      show (fun y ↦ -ϑ y) = -ϑ from rfl, show (fun y ↦ -ψ y) = -ψ from rfl] <;> ring

/-- Explicit entrywise computation of $M' = \Omega_\beta + [M, \Omega]$ (Lemma 6.2 proof,
eq. (30)₂). -/
theorem linMatM_connMatM_omegaMat (q K0 ω₁ ω₂ ϑ ψ : ℝ² → ℝ) (x : ℝ²) :
    linMatM (fun y ↦ connMatM (q y) (K0 y))
        (fun y ↦ omegaMat (ω₁ y) (ω₂ y) (ϑ y) (ψ y)) x =
      Matrix.of
        ![![-(q x * (ω₁ x + ω₂ x)), MinimalSurface.partialY ω₂ x + K0 x * ϑ x,
            MinimalSurface.partialY ϑ x - q x * ψ x - K0 x * ω₂ x],
          ![MinimalSurface.partialY ω₁ x - K0 x * ϑ x, q x * (ω₁ x + ω₂ x),
            MinimalSurface.partialY ψ x + q x * ϑ x],
          ![-MinimalSurface.partialY ϑ x + q x * ψ x - K0 x * ω₁ x,
            -(MinimalSurface.partialY ψ x + q x * ϑ x), 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm_def, Matrix.mul_apply, Fin.sum_univ_three,
      show (fun y ↦ -ϑ y) = -ϑ from rfl, show (fun y ↦ -ψ y) = -ψ from rfl] <;> ring

/-- **Lemma 6.2 (abstract form for $L'$)**: given the identities relating $(P, \omega, H_\circ',
\tau)$ to $(\omega_1, \omega_2, \vartheta, \psi)$, the matrix $\Omega_\alpha + [L, \Omega]$
equals `strainMatL'`. -/
theorem lem_6_2_linMatL_eq {A₁ p H0 P ω ω₁ ω₂ ϑ ψ H0' τ : ℝ² → ℝ} {x : ℝ²}
    (hω₁ : DifferentiableAt ℝ ω₁ x) (hω₂ : DifferentiableAt ℝ ω₂ x)
    (hω : ω = fun y ↦ ω₁ y + ω₂ y)
    (hP : P x = -(MinimalSurface.partialX ω₁ x + H0 x * ψ x))
    (hH0' : H0' x = MinimalSurface.partialX ϑ x + p x * ψ x)
    (hτ : τ x * A₁ x = MinimalSurface.partialX ψ x - p x * ϑ x + H0 x * ω₂ x) :
    linMatL (fun y ↦ connMatL (p y) (H0 y))
        (fun y ↦ omegaMat (ω₁ y) (ω₂ y) (ϑ y) (ψ y)) x =
      strainMatL' (A₁ x) (p x) (H0 x) (P x) (ω x) (MinimalSurface.partialX ω x) (H0' x) (τ x) := by
  rw [linMatL_connMatL_omegaMat]
  have hωx : ω x = ω₁ x + ω₂ x := congrFun hω x
  have hωα : MinimalSurface.partialX ω x =
      MinimalSurface.partialX ω₁ x + MinimalSurface.partialX ω₂ x := by
    rw [hω, MinimalSurface.partialX_add hω₁ hω₂]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hωx, hωα, hP, hH0', hτ] <;> ring

/-- **Lemma 6.2 (abstract form for $M'$)**: given the identities relating $(Q, \omega, K_\circ',
\tau)$ to $(\omega_1, \omega_2, \vartheta, \psi)$, the matrix $\Omega_\beta + [M, \Omega]$
equals `strainMatM'`. -/
theorem lem_6_2_linMatM_eq {A₂ q K0 Q ω ω₁ ω₂ ϑ ψ K0' τ : ℝ² → ℝ} {x : ℝ²}
    (hω₁ : DifferentiableAt ℝ ω₁ x) (hω₂ : DifferentiableAt ℝ ω₂ x)
    (hω : ω = fun y ↦ ω₁ y + ω₂ y)
    (hQ : Q x = -(MinimalSurface.partialY ω₂ x + K0 x * ϑ x))
    (hK0' : K0' x = MinimalSurface.partialY ψ x + q x * ϑ x)
    (hτ : τ x * A₂ x = MinimalSurface.partialY ϑ x - q x * ψ x + K0 x * ω₁ x) :
    linMatM (fun y ↦ connMatM (q y) (K0 y))
        (fun y ↦ omegaMat (ω₁ y) (ω₂ y) (ϑ y) (ψ y)) x =
      strainMatM' (A₂ x) (q x) (K0 x) (Q x) (ω x) (MinimalSurface.partialY ω x) (K0' x) (τ x) := by
  rw [linMatM_connMatM_omegaMat]
  have hωx : ω x = ω₁ x + ω₂ x := congrFun hω x
  have hωβ : MinimalSurface.partialY ω x =
      MinimalSurface.partialY ω₁ x + MinimalSurface.partialY ω₂ x := by
    rw [hω, MinimalSurface.partialY_add hω₁ hω₂]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hωx, hωβ, hQ, hK0', hτ] <;> ring

/-- **Lemma 6.2 (surface form for $L'$)**: for $C^2$ displacements $u, v, w$ on a curvature-line
domain `U`, `linMatL (surfaceL r) Ω x` equals `strainMatL'` evaluated on the surface strains. -/
theorem lem_6_2_surface_linMatL_eq {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    {x : ℝ²} (hx : x ∈ U) :
    linMatL (surfaceL r)
        (fun y ↦ omegaMat (omega1 r u v y) (omega2 r u v y)
          (thetaDefl r u w y) (psiDefl r v w y)) x =
      strainMatL' (metricA1 r x) (coeffP r x) (coeffH0 r x)
        (strainP (metricA1 r) (metricA2 r) (eps1 r u v w) (eps2 r u v w) (shearOmega r u v) x)
        (shearOmega r u v x) (MinimalSurface.partialX (shearOmega r u v) x)
        (goldenweizerH0' (metricA1 r) (shellK1 r u v w) x) (shellTau1 r u v w x) := by
  have hA1 : metricA1 r x ≠ 0 := (hr.metricA1_pos hx).ne'
  have hω₁ := ((contDiffOn_omega1 hr hu hv).contDiffAt (hr.1.mem_nhds hx)).differentiableAt
    one_ne_zero
  have hω₂ := ((contDiffOn_omega2 hr hu hv).contDiffAt (hr.1.mem_nhds hx)).differentiableAt
    one_ne_zero
  have hH0' : goldenweizerH0' (metricA1 r) (shellK1 r u v w) x =
      MinimalSurface.partialX (thetaDefl r u w) x + coeffP r x * psiDefl r v w x := by
    rw [goldenweizerH0'_apply, shellK1_apply]; field_simp [hA1]
  have hτ : shellTau1 r u v w x * metricA1 r x =
      MinimalSurface.partialX (psiDefl r v w) x - coeffP r x * thetaDefl r u w x +
        coeffH0 r x * omega2 r u v x := by
    rw [shellTau1_apply]; field_simp [hA1]
  exact lem_6_2_linMatL_eq hω₁ hω₂ (shearOmega_def r u v)
    (strainP_eq_neg_partialX_omega1_add hr hu hv hw hx) hH0' hτ

/-- **Lemma 6.2 (surface form for $M'$)**: for $C^2$ displacements $u, v, w$ on a curvature-line
domain `U`, `linMatM (surfaceM r) Ω x` equals `strainMatM'` evaluated on the surface strains. -/
theorem lem_6_2_surface_linMatM_eq {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U)
    {x : ℝ²} (hx : x ∈ U) :
    linMatM (surfaceM r)
        (fun y ↦ omegaMat (omega1 r u v y) (omega2 r u v y)
          (thetaDefl r u w y) (psiDefl r v w y)) x =
      strainMatM' (metricA2 r x) (coeffQ r x) (coeffK0 r x)
        (strainQ (metricA1 r) (metricA2 r) (eps1 r u v w) (eps2 r u v w) (shearOmega r u v) x)
        (shearOmega r u v x) (MinimalSurface.partialY (shearOmega r u v) x)
        (goldenweizerK0' (metricA2 r) (shellK2 r u v w) x) (shellTau1 r u v w x) := by
  have hA2 : metricA2 r x ≠ 0 := (hr.metricA2_pos hx).ne'
  have hω₁ := ((contDiffOn_omega1 hr hu hv).contDiffAt (hr.1.mem_nhds hx)).differentiableAt
    one_ne_zero
  have hω₂ := ((contDiffOn_omega2 hr hu hv).contDiffAt (hr.1.mem_nhds hx)).differentiableAt
    one_ne_zero
  have hK0' : goldenweizerK0' (metricA2 r) (shellK2 r u v w) x =
      MinimalSurface.partialY (psiDefl r v w) x + coeffQ r x * thetaDefl r u w x := by
    rw [goldenweizerK0'_apply, shellK2_apply]; field_simp [hA2]
  have hτ : shellTau1 r u v w x * metricA2 r x =
      MinimalSurface.partialY (thetaDefl r u w) x - coeffQ r x * psiDefl r v w x +
        coeffK0 r x * omega1 r u v x := by
    rw [shellTau1_eq_shellTau2 hr hu hv hw hx, shellTau2_apply]; field_simp [hA2]
  exact lem_6_2_linMatM_eq hω₁ hω₂ (shearOmega_def r u v)
    (strainQ_eq_neg_partialY_omega2_add hr hu hv hw hx) hK0' hτ

end Lemma62

/-! ### 3. Theorem 6.3: Gol'denweizer's compatibility condition -/

section Theorem63

/-- **Gol'denweizer compatibility system** (`\eqref{eq:Goldenweizer}`) on a domain
$U \subseteq \mathbb{R}^2$ in terms of $(A_1, A_2, p, q, H_\circ, K_\circ, P, Q, \omega,
H_\circ', K_\circ', \tau)$. -/
def IsGoldenweizerSystemOn
    (A₁ A₂ p q H0 K0 P Q ω H0' K0' τ : ℝ² → ℝ) (U : Set ℝ²) : Prop :=
  (∀ x ∈ U, MinimalSurface.partialY P x + MinimalSurface.partialX Q x +
      MinimalSurface.partialXY ω x + H0' x * K0 x + H0 x * K0' x = 0) ∧
    (∀ x ∈ U, MinimalSurface.partialY H0' x - (P x * K0 x + p x * K0' x) =
      MinimalSurface.partialX (fun y ↦ τ y * A₂ y) x + τ x * MinimalSurface.partialX A₂ x -
        ω x * MinimalSurface.partialX K0 x) ∧
    (∀ x ∈ U, MinimalSurface.partialX K0' x - (Q x * H0 x + q x * H0' x) =
      MinimalSurface.partialY (fun y ↦ τ y * A₁ y) x + τ x * MinimalSurface.partialY A₁ x -
        ω x * MinimalSurface.partialY H0 x)

theorem isGoldenweizerSystemOn_def
    (A₁ A₂ p q H0 K0 P Q ω H0' K0' τ : ℝ² → ℝ) (U : Set ℝ²) :
    IsGoldenweizerSystemOn A₁ A₂ p q H0 K0 P Q ω H0' K0' τ U ↔
      (∀ x ∈ U, MinimalSurface.partialY P x + MinimalSurface.partialX Q x +
          MinimalSurface.partialXY ω x + H0' x * K0 x + H0 x * K0' x = 0) ∧
        (∀ x ∈ U, MinimalSurface.partialY H0' x - (P x * K0 x + p x * K0' x) =
          MinimalSurface.partialX (fun y ↦ τ y * A₂ y) x + τ x * MinimalSurface.partialX A₂ x -
            ω x * MinimalSurface.partialX K0 x) ∧
        (∀ x ∈ U, MinimalSurface.partialX K0' x - (Q x * H0 x + q x * H0' x) =
          MinimalSurface.partialY (fun y ↦ τ y * A₁ y) x + τ x * MinimalSurface.partialY A₁ x -
            ω x * MinimalSurface.partialY H0 x) := by rfl

@[simp, grind =] theorem isGoldenweizerSystemOn_iff
    (A₁ A₂ p q H0 K0 P Q ω H0' K0' τ : ℝ² → ℝ) (U : Set ℝ²) :
    IsGoldenweizerSystemOn A₁ A₂ p q H0 K0 P Q ω H0' K0' τ U ↔
      (∀ x ∈ U, MinimalSurface.partialY P x + MinimalSurface.partialX Q x +
          MinimalSurface.partialXY ω x + H0' x * K0 x + H0 x * K0' x = 0) ∧
        (∀ x ∈ U, MinimalSurface.partialY H0' x - (P x * K0 x + p x * K0' x) =
          MinimalSurface.partialX (fun y ↦ τ y * A₂ y) x + τ x * MinimalSurface.partialX A₂ x -
            ω x * MinimalSurface.partialX K0 x) ∧
        (∀ x ∈ U, MinimalSurface.partialX K0' x - (Q x * H0 x + q x * H0' x) =
          MinimalSurface.partialY (fun y ↦ τ y * A₁ y) x + τ x * MinimalSurface.partialY A₁ x -
            ω x * MinimalSurface.partialY H0 x) := by rfl

/-- **Intrinsic Gol'denweizer strain compatibility predicate** on
$(A_1, A_2, \kappa_1, \kappa_2, \varepsilon_1, \varepsilon_2, \omega, k_1, k_2, \tau)$ over `U`. -/
def IsGoldenweizerStrainsOn
    (A₁ A₂ κ₁ κ₂ ε₁ ε₂ ω k₁ k₂ τ : ℝ² → ℝ) (U : Set ℝ²) : Prop :=
  IsGoldenweizerSystemOn A₁ A₂ (ffP A₁ A₂) (ffQ A₁ A₂) (ffH0 A₁ κ₁) (ffK0 A₂ κ₂)
    (strainP A₁ A₂ ε₁ ε₂ ω) (strainQ A₁ A₂ ε₁ ε₂ ω) ω
    (goldenweizerH0' A₁ k₁) (goldenweizerK0' A₂ k₂) τ U

theorem isGoldenweizerStrainsOn_def
    (A₁ A₂ κ₁ κ₂ ε₁ ε₂ ω k₁ k₂ τ : ℝ² → ℝ) (U : Set ℝ²) :
    IsGoldenweizerStrainsOn A₁ A₂ κ₁ κ₂ ε₁ ε₂ ω k₁ k₂ τ U ↔
      IsGoldenweizerSystemOn A₁ A₂ (ffP A₁ A₂) (ffQ A₁ A₂) (ffH0 A₁ κ₁) (ffK0 A₂ κ₂)
        (strainP A₁ A₂ ε₁ ε₂ ω) (strainQ A₁ A₂ ε₁ ε₂ ω) ω
        (goldenweizerH0' A₁ k₁) (goldenweizerK0' A₂ k₂) τ U := by rfl

@[simp, grind =] theorem isGoldenweizerStrainsOn_iff
    (A₁ A₂ κ₁ κ₂ ε₁ ε₂ ω k₁ k₂ τ : ℝ² → ℝ) (U : Set ℝ²) :
    IsGoldenweizerStrainsOn A₁ A₂ κ₁ κ₂ ε₁ ε₂ ω k₁ k₂ τ U ↔
      IsGoldenweizerSystemOn A₁ A₂ (ffP A₁ A₂) (ffQ A₁ A₂) (ffH0 A₁ κ₁) (ffK0 A₂ κ₂)
        (strainP A₁ A₂ ε₁ ε₂ ω) (strainQ A₁ A₂ ε₁ ε₂ ω) ω
        (goldenweizerH0' A₁ k₁) (goldenweizerK0' A₂ k₂) τ U := by rfl

/-- Explicit computation of $L'_\beta$ using $(H_\circ)_\beta = p K_\circ$ (eq. (32)). -/
theorem matPartialY_strainMatL' {A₁ p H0 P ω H0' τ : ℝ² → ℝ} {x : ℝ²} {K0_val : ℝ}
    (hA₁ : DifferentiableAt ℝ A₁ x) (hp : DifferentiableAt ℝ p x)
    (hH0 : DifferentiableAt ℝ H0 x) (hP : DifferentiableAt ℝ P x)
    (hω : ContDiffAt ℝ 2 ω x) (hτ : DifferentiableAt ℝ τ x)
    (hMC1 : MinimalSurface.partialY H0 x = p x * K0_val) :
    matPartialY (fun y ↦ strainMatL' (A₁ y) (p y) (H0 y) (P y) (ω y)
        (MinimalSurface.partialX ω y) (H0' y) (τ y)) x =
      Matrix.of
        ![![MinimalSurface.partialY p x * ω x + p x * MinimalSurface.partialY ω x,
            MinimalSurface.partialY P x + MinimalSurface.partialXY ω x,
            MinimalSurface.partialY H0' x],
          ![-MinimalSurface.partialY P x,
            -(MinimalSurface.partialY p x * ω x + p x * MinimalSurface.partialY ω x),
            MinimalSurface.partialY (fun y ↦ τ y * A₁ y) x - p x * ω x * K0_val -
              H0 x * MinimalSurface.partialY ω x],
          ![-MinimalSurface.partialY H0' x,
            -MinimalSurface.partialY (fun y ↦ τ y * A₁ y) x, 0]] := by
  have hωd : DifferentiableAt ℝ ω x := hω.differentiableAt (by norm_num)
  have hωX : DifferentiableAt ℝ (MinimalSurface.partialX ω) x :=
    (MinimalSurface.differentiableAt_partials_of_contDiffAt hω).1
  ext i j
  fin_cases i <;> fin_cases j
  · simp [partialY_mul hp hωd]
  · simp [MinimalSurface.partialY_add hP hωX, MinimalSurface.partialXY_def]
  · simp
  · simp [show (fun y ↦ -P y) = -P from rfl]
  · simp [show (fun y ↦ -(p y * ω y)) = -(fun y ↦ p y * ω y) from rfl, partialY_mul hp hωd]
  · simp [MinimalSurface.partialY_sub (hτ.fun_mul hA₁) (hH0.fun_mul hωd),
      partialY_mul hH0 hωd, hMC1]; ring
  · simp [show (fun y ↦ -H0' y) = -H0' from rfl]
  · simp [show (fun y ↦ -(τ y * A₁ y)) = -(fun y ↦ τ y * A₁ y) from rfl]
  · simp

/-- Explicit computation of $M'_\alpha$ using $(K_\circ)_\alpha = q H_\circ$ (eq. (33)). -/
theorem matPartialX_strainMatM' {A₂ q K0 Q ω K0' τ : ℝ² → ℝ} {x : ℝ²} {H0_val : ℝ}
    (hA₂ : DifferentiableAt ℝ A₂ x) (hq : DifferentiableAt ℝ q x)
    (hK0 : DifferentiableAt ℝ K0 x) (hQ : DifferentiableAt ℝ Q x)
    (hω : ContDiffAt ℝ 2 ω x) (hτ : DifferentiableAt ℝ τ x)
    (hMC2 : MinimalSurface.partialX K0 x = q x * H0_val) :
    matPartialX (fun y ↦ strainMatM' (A₂ y) (q y) (K0 y) (Q y) (ω y)
        (MinimalSurface.partialY ω y) (K0' y) (τ y)) x =
      Matrix.of
        ![![-(MinimalSurface.partialX q x * ω x + q x * MinimalSurface.partialX ω x),
            -MinimalSurface.partialX Q x,
            MinimalSurface.partialX (fun y ↦ τ y * A₂ y) x - q x * ω x * H0_val -
              K0 x * MinimalSurface.partialX ω x],
          ![MinimalSurface.partialX Q x + MinimalSurface.partialXY ω x,
            MinimalSurface.partialX q x * ω x + q x * MinimalSurface.partialX ω x,
            MinimalSurface.partialX K0' x],
          ![-MinimalSurface.partialX (fun y ↦ τ y * A₂ y) x,
            -MinimalSurface.partialX K0' x, 0]] := by
  have hωd : DifferentiableAt ℝ ω x := hω.differentiableAt (by norm_num)
  have hωY : DifferentiableAt ℝ (MinimalSurface.partialY ω) x :=
    (MinimalSurface.differentiableAt_partials_of_contDiffAt hω).2
  ext i j
  fin_cases i <;> fin_cases j
  · simp [show (fun y ↦ -(q y * ω y)) = -(fun y ↦ q y * ω y) from rfl, partialX_mul hq hωd]
  · simp [show (fun y ↦ -Q y) = -Q from rfl]
  · simp [MinimalSurface.partialX_sub (hτ.fun_mul hA₂) (hK0.fun_mul hωd),
      partialX_mul hK0 hωd, hMC2]; ring
  · simp [MinimalSurface.partialX_add hQ hωY, MinimalSurface.partialX_partialY_eq_partialXY hω]
  · simp [partialX_mul hq hωd]
  · simp
  · simp [show (fun y ↦ -(τ y * A₂ y)) = -(fun y ↦ τ y * A₂ y) from rfl]
  · simp [show (fun y ↦ -K0' y) = -K0' from rfl]
  · simp

/-- Explicit computation of $L'_\beta - M'_\alpha$ using the GMC system
(`\eqref{eq:Goldenweizer1}`). -/
theorem matPartialY_strainMatL'_sub_matPartialX_strainMatM'
    {A₁ A₂ p q H0 K0 P Q ω H0' K0' τ : ℝ² → ℝ} {x : ℝ²}
    (hA₁ : DifferentiableAt ℝ A₁ x) (hA₂ : DifferentiableAt ℝ A₂ x)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hH0 : DifferentiableAt ℝ H0 x) (hK0 : DifferentiableAt ℝ K0 x)
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x)
    (hω : ContDiffAt ℝ 2 ω x) (hτ : DifferentiableAt ℝ τ x)
    (hG : MinimalSurface.partialY p x + MinimalSurface.partialX q x + H0 x * K0 x = 0)
    (hMC1 : MinimalSurface.partialY H0 x = p x * K0 x)
    (hMC2 : MinimalSurface.partialX K0 x = q x * H0 x) :
    matPartialY (fun y ↦ strainMatL' (A₁ y) (p y) (H0 y) (P y) (ω y)
          (MinimalSurface.partialX ω y) (H0' y) (τ y)) x -
        matPartialX (fun y ↦ strainMatM' (A₂ y) (q y) (K0 y) (Q y) (ω y)
          (MinimalSurface.partialY ω y) (K0' y) (τ y)) x =
      Matrix.of
        ![![p x * MinimalSurface.partialY ω x + q x * MinimalSurface.partialX ω x -
              H0 x * K0 x * ω x,
            MinimalSurface.partialY P x + MinimalSurface.partialX Q x +
              MinimalSurface.partialXY ω x,
            MinimalSurface.partialY H0' x + MinimalSurface.partialX ω x * K0 x -
              MinimalSurface.partialX (fun y ↦ τ y * A₂ y) x + q x * ω x * H0 x],
          ![-(MinimalSurface.partialY P x + MinimalSurface.partialX Q x +
              MinimalSurface.partialXY ω x),
            H0 x * K0 x * ω x - p x * MinimalSurface.partialY ω x -
              q x * MinimalSurface.partialX ω x,
            MinimalSurface.partialY (fun y ↦ τ y * A₁ y) x - p x * ω x * K0 x -
              H0 x * MinimalSurface.partialY ω x - MinimalSurface.partialX K0' x],
          ![MinimalSurface.partialX (fun y ↦ τ y * A₂ y) x - MinimalSurface.partialY H0' x,
            MinimalSurface.partialX K0' x - MinimalSurface.partialY (fun y ↦ τ y * A₁ y) x,
            0]] := by
  rw [matPartialY_strainMatL' hA₁ hp hH0 hP hω hτ hMC1,
    matPartialX_strainMatM' hA₂ hq hK0 hQ hω hτ hMC2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk] <;>
    (first | linear_combination ω x * hG | linear_combination -ω x * hG | ring)

/-- Explicit commutator $[L', M]$ (Section 6, Theorem 6.3 proof). -/
theorem matComm_strainMatL'_connMatM (A₁ p q H0 K0 P ω ωα H0' τ : ℝ) :
    matComm (strainMatL' A₁ p H0 P ω ωα H0' τ) (connMatM q K0) =
      Matrix.of
        ![![q * ωα, -H0' * K0 - 2 * p * q * ω, K0 * (P + ωα) - q * (H0 * ω - τ * A₁)],
          ![H0' * K0 - 2 * p * q * ω, H0 * K0 * ω - q * ωα, -(p * ω * K0) - q * H0'],
          ![-(q * τ * A₁) - P * K0, q * H0' - p * ω * K0, -(H0 * K0 * ω)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Explicit commutator $[L, M']$ (Section 6, Theorem 6.3 proof). -/
theorem matComm_connMatL_strainMatM' (A₂ p q H0 K0 Q ω ωβ K0' τ : ℝ) :
    matComm (connMatL p H0) (strainMatM' A₂ q K0 Q ω ωβ K0' τ) =
      Matrix.of
        ![![p * ωβ - H0 * K0 * ω, 2 * p * q * ω - H0 * K0', p * K0' + q * ω * H0],
          ![2 * p * q * ω + H0 * K0', -(p * ωβ), p * (K0 * ω - τ * A₂) - H0 * (Q + ωβ)],
          ![q * ω * H0 - p * K0', Q * H0 + p * τ * A₂, H0 * K0 * ω]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Explicit sum $[L', M] + [L, M']$ in terms of $h = Q H_\circ + q H_\circ' + p \tau A_2$ and
$k = P K_\circ + p K_\circ' + q \tau A_1$ (`\eqref{eq:Goldenweizer2}`). -/
theorem matComm_strainMatL'_add_connMatL_strainMatM'
    (A₁ A₂ p q H0 K0 P Q ω ωα ωβ H0' K0' τ : ℝ) :
    let h := Q * H0 + q * H0' + p * τ * A₂
    let k := P * K0 + p * K0' + q * τ * A₁
    matComm (strainMatL' A₁ p H0 P ω ωα H0' τ) (connMatM q K0) +
        matComm (connMatL p H0) (strainMatM' A₂ q K0 Q ω ωβ K0' τ) =
      Matrix.of
        ![![p * ωβ + q * ωα - H0 * K0 * ω, -H0' * K0 - H0 * K0', k + ωα * K0],
          ![H0' * K0 + H0 * K0', H0 * K0 * ω - p * ωβ - q * ωα, -h - ωβ * H0],
          ![q * ω * H0 - k, h - p * ω * K0, 0]] := by
  dsimp only
  rw [matComm_strainMatL'_connMatM, matComm_connMatL_strainMatM']
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Theorem 6.3 (Gol'denweizer's compatibility condition, pointwise form)**: under the background
GMC equations and $(A_1)_\beta = p A_2$, $(A_2)_\alpha = q A_1$, the linearized zero-curvature
equation $L'_\beta - M'_\alpha = [L', M] + [L, M']$ at $x$ holds if and only if the three scalar
Gol'denweizer compatibility equations `\eqref{eq:Goldenweizer}` hold at $x$. -/
theorem theorem_6_3_goldenweizer_at_iff {A₁ A₂ p q H0 K0 P Q ω H0' K0' τ : ℝ² → ℝ} {x : ℝ²}
    (hA₁ : DifferentiableAt ℝ A₁ x) (hA₂ : DifferentiableAt ℝ A₂ x)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hH0 : DifferentiableAt ℝ H0 x) (hK0 : DifferentiableAt ℝ K0 x)
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x)
    (hω : ContDiffAt ℝ 2 ω x) (hτ : DifferentiableAt ℝ τ x)
    (hpA : MinimalSurface.partialY A₁ x = p x * A₂ x)
    (hqA : MinimalSurface.partialX A₂ x = q x * A₁ x)
    (hG : MinimalSurface.partialY p x + MinimalSurface.partialX q x + H0 x * K0 x = 0)
    (hMC1 : MinimalSurface.partialY H0 x = p x * K0 x)
    (hMC2 : MinimalSurface.partialX K0 x = q x * H0 x) :
    matPartialY (fun y ↦ strainMatL' (A₁ y) (p y) (H0 y) (P y) (ω y)
          (MinimalSurface.partialX ω y) (H0' y) (τ y)) x -
        matPartialX (fun y ↦ strainMatM' (A₂ y) (q y) (K0 y) (Q y) (ω y)
          (MinimalSurface.partialY ω y) (K0' y) (τ y)) x =
      matComm (strainMatL' (A₁ x) (p x) (H0 x) (P x) (ω x)
          (MinimalSurface.partialX ω x) (H0' x) (τ x)) (connMatM (q x) (K0 x)) +
        matComm (connMatL (p x) (H0 x)) (strainMatM' (A₂ x) (q x) (K0 x) (Q x) (ω x)
          (MinimalSurface.partialY ω x) (K0' x) (τ x)) ↔
      (MinimalSurface.partialY P x + MinimalSurface.partialX Q x +
          MinimalSurface.partialXY ω x + H0' x * K0 x + H0 x * K0' x = 0) ∧
      (MinimalSurface.partialY H0' x - (P x * K0 x + p x * K0' x) =
        MinimalSurface.partialX (fun y ↦ τ y * A₂ y) x + τ x * MinimalSurface.partialX A₂ x -
          ω x * MinimalSurface.partialX K0 x) ∧
      (MinimalSurface.partialX K0' x - (Q x * H0 x + q x * H0' x) =
        MinimalSurface.partialY (fun y ↦ τ y * A₁ y) x + τ x * MinimalSurface.partialY A₁ x -
          ω x * MinimalSurface.partialY H0 x) := by
  rw [matPartialY_strainMatL'_sub_matPartialX_strainMatM' hA₁ hA₂ hp hq hH0 hK0 hP hQ hω hτ
      hG hMC1 hMC2,
    matComm_strainMatL'_add_connMatL_strainMatM']
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h02 := congrFun (congrFun h 0) 2
    have h12 := congrFun (congrFun h 1) 2
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue] at h01 h02 h12
    refine ⟨by linear_combination h01, ?_, ?_⟩
    · linear_combination h02 - τ x * hqA + ω x * hMC2
    · linear_combination -h12 - τ x * hpA + ω x * hMC1
  · rintro ⟨he1, he2, he3⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;>
      first
      | linear_combination he1
      | linear_combination -he1
      | linear_combination he2 + τ x * hqA - ω x * hMC2
      | linear_combination -he2 - τ x * hqA + ω x * hMC2
      | linear_combination he3 + τ x * hpA - ω x * hMC1
      | linear_combination -he3 - τ x * hpA + ω x * hMC1

/-- **Theorem 6.3 (Gol'denweizer's compatibility condition, domain form)**: on a domain `U`
carrying a background GMC system with $(A_1)_\beta = p A_2$, $(A_2)_\alpha = q A_1$, the
linearized zero-curvature equation holds everywhere on `U` if and only if
`IsGoldenweizerSystemOn` holds on `U`. -/
theorem theorem_6_3_goldenweizer_iff {A₁ A₂ p q H0 K0 P Q ω H0' K0' τ : ℝ² → ℝ} {U : Set ℝ²}
    (hA₁ : ∀ x ∈ U, DifferentiableAt ℝ A₁ x) (hA₂ : ∀ x ∈ U, DifferentiableAt ℝ A₂ x)
    (hp : ∀ x ∈ U, DifferentiableAt ℝ p x) (hq : ∀ x ∈ U, DifferentiableAt ℝ q x)
    (hH0 : ∀ x ∈ U, DifferentiableAt ℝ H0 x) (hK0 : ∀ x ∈ U, DifferentiableAt ℝ K0 x)
    (hP : ∀ x ∈ U, DifferentiableAt ℝ P x) (hQ : ∀ x ∈ U, DifferentiableAt ℝ Q x)
    (hω : ∀ x ∈ U, ContDiffAt ℝ 2 ω x) (hτ : ∀ x ∈ U, DifferentiableAt ℝ τ x)
    (hpA : ∀ x ∈ U, MinimalSurface.partialY A₁ x = p x * A₂ x)
    (hqA : ∀ x ∈ U, MinimalSurface.partialX A₂ x = q x * A₁ x)
    (hGMC : IsGMCSystemOn p q H0 K0 U) :
    (∀ x ∈ U,
        matPartialY (fun y ↦ strainMatL' (A₁ y) (p y) (H0 y) (P y) (ω y)
              (MinimalSurface.partialX ω y) (H0' y) (τ y)) x -
            matPartialX (fun y ↦ strainMatM' (A₂ y) (q y) (K0 y) (Q y) (ω y)
              (MinimalSurface.partialY ω y) (K0' y) (τ y)) x =
          matComm (strainMatL' (A₁ x) (p x) (H0 x) (P x) (ω x)
              (MinimalSurface.partialX ω x) (H0' x) (τ x)) (connMatM (q x) (K0 x)) +
            matComm (connMatL (p x) (H0 x)) (strainMatM' (A₂ x) (q x) (K0 x) (Q x) (ω x)
              (MinimalSurface.partialY ω x) (K0' x) (τ x))) ↔
      IsGoldenweizerSystemOn A₁ A₂ p q H0 K0 P Q ω H0' K0' τ U := by
  rw [isGoldenweizerSystemOn_iff]
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact ((theorem_6_3_goldenweizer_at_iff (hA₁ x hx) (hA₂ x hx) (hp x hx) (hq x hx)
        (hH0 x hx) (hK0 x hx) (hP x hx) (hQ x hx) (hω x hx) (hτ x hx)
        (hpA x hx) (hqA x hx) (hGMC.1 x hx) (hGMC.2.1 x hx) (hGMC.2.2 x hx)).mp (h x hx)).1
    · exact ((theorem_6_3_goldenweizer_at_iff (hA₁ x hx) (hA₂ x hx) (hp x hx) (hq x hx)
        (hH0 x hx) (hK0 x hx) (hP x hx) (hQ x hx) (hω x hx) (hτ x hx)
        (hpA x hx) (hqA x hx) (hGMC.1 x hx) (hGMC.2.1 x hx) (hGMC.2.2 x hx)).mp (h x hx)).2.1
    · exact ((theorem_6_3_goldenweizer_at_iff (hA₁ x hx) (hA₂ x hx) (hp x hx) (hq x hx)
        (hH0 x hx) (hK0 x hx) (hP x hx) (hQ x hx) (hω x hx) (hτ x hx)
        (hpA x hx) (hqA x hx) (hGMC.1 x hx) (hGMC.2.1 x hx) (hGMC.2.2 x hx)).mp (h x hx)).2.2
  · rintro ⟨h1, h2, h3⟩ x hx
    exact (theorem_6_3_goldenweizer_at_iff (hA₁ x hx) (hA₂ x hx) (hp x hx) (hq x hx)
      (hH0 x hx) (hK0 x hx) (hP x hx) (hQ x hx) (hω x hx) (hτ x hx)
      (hpA x hx) (hqA x hx) (hGMC.1 x hx) (hGMC.2.1 x hx) (hGMC.2.2 x hx)).mpr
      ⟨h1 x hx, h2 x hx, h3 x hx⟩

/-! #### Higher regularity and automatic compatibility for displacement-induced strains -/

private lemma contDiffOn_cross3_n {V W : ℝ² → ℝ³} {U : Set ℝ²} {n : WithTop ℕ∞}
    (hV : ContDiffOn ℝ n V U) (hW : ContDiffOn ℝ n W U) :
    ContDiffOn ℝ n (fun x ↦ InnerProductGeometry.cross3 (V x) (W x)) U := by
  have hfun : (fun x ↦ InnerProductGeometry.cross3 (V x) (W x)) = fun x ↦
      (((V x).ofLp 1 * (W x).ofLp 2 - (V x).ofLp 2 * (W x).ofLp 1) •
        EuclideanSpace.single 0 (1 : ℝ)) +
      (((V x).ofLp 2 * (W x).ofLp 0 - (V x).ofLp 0 * (W x).ofLp 2) •
        EuclideanSpace.single 1 (1 : ℝ)) +
      (((V x).ofLp 0 * (W x).ofLp 1 - (V x).ofLp 1 * (W x).ofLp 0) •
        EuclideanSpace.single 2 (1 : ℝ)) := by
    funext x; ext k; fin_cases k <;> simp [InnerProductGeometry.cross3_apply_zero,
      InnerProductGeometry.cross3_apply_one, InnerProductGeometry.cross3_apply_two]
  rw [hfun]
  have pV (k : Fin 3) : ContDiffOn ℝ n (fun x ↦ (V x).ofLp k) U :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn hV
  have pW (k : Fin 3) : ContDiffOn ℝ n (fun x ↦ (W x).ofLp k) U :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn hW
  exact (((((pV 1).mul (pW 2)).sub ((pV 2).mul (pW 1))).smul contDiffOn_const).add
    ((((pV 2).mul (pW 0)).sub ((pV 0).mul (pW 2))).smul contDiffOn_const)).add
    ((((pV 0).mul (pW 1)).sub ((pV 1).mul (pW 0))).smul contDiffOn_const)

private lemma contDiffOn_surface_coeffs_two {r : ℝ² → ℝ³} {U : Set ℝ²}
    (hr : IsCurvatureLineOn r U) (hr4 : ContDiffOn ℝ 4 r U) :
    ContDiffOn ℝ 2 (coeffP r) U ∧ ContDiffOn ℝ 2 (coeffQ r) U ∧
      ContDiffOn ℝ 2 (coeffH0 r) U ∧ ContDiffOn ℝ 2 (coeffK0 r) U := by
  have ht (i : Fin 2) : ContDiffOn ℝ 3 (fun x ↦ ParametricSurface.paramTangent r x i) U :=
    (hr4.fderiv_of_isOpen hr.1 (by norm_num)).clm_apply contDiffOn_const
  have hA1 : ContDiffOn ℝ 3 (metricA1 r) U := by
    have hfun : metricA1 r = fun x ↦ √(‖ParametricSurface.paramTangent r x 0‖ ^ 2) := by
      funext x; rw [metricA1_def, Real.sqrt_sq (norm_nonneg _)]
    have hsq : ContDiffOn ℝ 3 (fun x ↦ ‖ParametricSurface.paramTangent r x 0‖ ^ 2) U := by
      simpa only [real_inner_self_eq_norm_sq] using (ht 0).inner ℝ (ht 0)
    rw [hfun]; exact hsq.sqrt fun _ hx ↦ pow_ne_zero 2 (hr.metricA1_pos hx).ne'
  have hA2 : ContDiffOn ℝ 3 (metricA2 r) U := by
    have hfun : metricA2 r = fun x ↦ √(‖ParametricSurface.paramTangent r x 1‖ ^ 2) := by
      funext x; rw [metricA2_def, Real.sqrt_sq (norm_nonneg _)]
    have hsq : ContDiffOn ℝ 3 (fun x ↦ ‖ParametricSurface.paramTangent r x 1‖ ^ 2) U := by
      simpa only [real_inner_self_eq_norm_sq] using (ht 1).inner ℝ (ht 1)
    rw [hfun]; exact hsq.sqrt fun _ hx ↦ pow_ne_zero 2 (hr.metricA2_pos hx).ne'
  have he1 : ContDiffOn ℝ 3 (unitTan1 r) U :=
    (hA1.inv fun _ hx ↦ (hr.metricA1_pos hx).ne').smul (ht 0)
  have he2 : ContDiffOn ℝ 3 (unitTan2 r) U :=
    (hA2.inv fun _ hx ↦ (hr.metricA2_pos hx).ne').smul (ht 1)
  have hN : ContDiffOn ℝ 3 (ParametricSurface.unitNormal r) U :=
    (contDiffOn_cross3_n he1 he2).congr fun _ hx ↦ hr.unitNormal_eq_cross3 hx
  have hN0 : ContDiffOn ℝ 2 (fun x ↦ ParametricSurface.paramTangent
      (ParametricSurface.unitNormal r) x 0) U :=
    (hN.fderiv_of_isOpen hr.1 (by norm_num)).clm_apply contDiffOn_const
  have hN1 : ContDiffOn ℝ 2 (fun x ↦ ParametricSurface.paramTangent
      (ParametricSurface.unitNormal r) x 1) U :=
    (hN.fderiv_of_isOpen hr.1 (by norm_num)).clm_apply contDiffOn_const
  refine ⟨?_, ?_, hN0.inner ℝ (he1.of_le (by norm_num)), hN1.inner ℝ (he2.of_le (by norm_num))⟩
  · exact ((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hA1 (m := (2 : WithTop ℕ∞))
      (by norm_num)).2).div (hA2.of_le (by norm_num)) fun _ hx ↦ (hr.metricA2_pos hx).ne'
  · exact ((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hA2 (m := (2 : WithTop ℕ∞))
      (by norm_num)).1).div (hA1.of_le (by norm_num)) fun _ hx ↦ (hr.metricA1_pos hx).ne'

/-- **Automatic Gol'denweizer compatibility for displacement-induced strains**: on any $C^4$
curvature-line surface `r` over `U`, the six strains $(\varepsilon_1, \varepsilon_2, \omega,
k_1, k_2, \tau)$ induced by any $C^3$ displacement fields $(u, v, w)$ automatically satisfy
`IsGoldenweizerStrainsOn`. -/
theorem isGoldenweizerStrainsOn_of_displacements {r : ℝ² → ℝ³} {U : Set ℝ²} {u v w : ℝ² → ℝ}
    (hr : IsCurvatureLineOn r U) (hr4 : ContDiffOn ℝ 4 r U)
    (hu : ContDiffOn ℝ 3 u U) (hv : ContDiffOn ℝ 3 v U) (hw : ContDiffOn ℝ 3 w U) :
    IsGoldenweizerStrainsOn (metricA1 r) (metricA2 r) (principalCurv1 r) (principalCurv2 r)
      (eps1 r u v w) (eps2 r u v w) (shearOmega r u v)
      (shellK1 r u v w) (shellK2 r u v w) (shellTau1 r u v w) U := by
  have hu2 : ContDiffOn ℝ 2 u U := hu.of_le (by norm_num)
  have hv2 : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hw2 : ContDiffOn ℝ 2 w U := hw.of_le (by norm_num)
  rcases contDiffOn_surface_coeffs_two hr hr4 with ⟨hp2, hq2, hH2, hK2⟩
  have hinvA1 : ContDiffOn ℝ 2 (fun x ↦ 1 / metricA1 r x) U :=
    contDiffOn_const.div hr.contDiffOn_metricA1 fun _ hx ↦ (hr.metricA1_pos hx).ne'
  have hinvA2 : ContDiffOn ℝ 2 (fun x ↦ 1 / metricA2 r x) U :=
    contDiffOn_const.div hr.contDiffOn_metricA2 fun _ hx ↦ (hr.metricA2_pos hx).ne'
  have hω1_2 : ContDiffOn ℝ 2 (omega1 r u v) U := by
    rw [omega1_def, strainOmega1_def]
    exact hinvA1.mul (((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hv
      (m := (2 : WithTop ℕ∞)) (by norm_num)).1).sub (hp2.mul hu2))
  have hω2_2 : ContDiffOn ℝ 2 (omega2 r u v) U := by
    rw [omega2_def, strainOmega2_def]
    exact hinvA2.mul (((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hu
      (m := (2 : WithTop ℕ∞)) (by norm_num)).2).sub (hq2.mul hv2))
  have hω_2 : ContDiffOn ℝ 2 (shearOmega r u v) U := by
    rw [shearOmega_def]; exact hω1_2.add hω2_2
  have hϑ_2 : ContDiffOn ℝ 2 (thetaDefl r u w) U := by
    rw [thetaDefl_def, deflectTheta_def]
    exact hinvA1.mul ((((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hw
      (m := (2 : WithTop ℕ∞)) (by norm_num)).1).neg).add (hH2.mul hu2))
  have hψ_2 : ContDiffOn ℝ 2 (psiDefl r v w) U := by
    rw [psiDefl_def, deflectPsi_def]
    exact hinvA2.mul ((((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hw
      (m := (2 : WithTop ℕ∞)) (by norm_num)).2).neg).add (hK2.mul hv2))
  set P := strainP (metricA1 r) (metricA2 r) (eps1 r u v w) (eps2 r u v w) (shearOmega r u v)
  set Q := strainQ (metricA1 r) (metricA2 r) (eps1 r u v w) (eps2 r u v w) (shearOmega r u v)
  set H0' := goldenweizerH0' (metricA1 r) (shellK1 r u v w)
  set K0' := goldenweizerK0' (metricA2 r) (shellK2 r u v w)
  set τ := shellTau1 r u v w
  set Ω : ℝ² → Matrix (Fin 3) (Fin 3) ℝ :=
    fun y ↦ omegaMat (omega1 r u v y) (omega2 r u v y) (thetaDefl r u w y) (psiDefl r v w y)
  have hP1 : ContDiffOn ℝ 1 P U := by
    have hP_rhs : ContDiffOn ℝ 1
        (fun y ↦ -(MinimalSurface.partialX (omega1 r u v) y + coeffH0 r y * psiDefl r v w y)) U :=
      (((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hω1_2 (m := (1 : WithTop ℕ∞))
        (by norm_num)).1).add (hr.contDiffOn_coeffH0.mul (hψ_2.of_le (by norm_num)))).neg
    exact hP_rhs.congr fun y hy ↦ strainP_eq_neg_partialX_omega1_add hr hu2 hv2 hw2 hy
  have hQ1 : ContDiffOn ℝ 1 Q U := by
    have hQ_rhs : ContDiffOn ℝ 1
        (fun y ↦ -(MinimalSurface.partialY (omega2 r u v) y + coeffK0 r y * thetaDefl r u w y)) U :=
      (((MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hω2_2 (m := (1 : WithTop ℕ∞))
        (by norm_num)).2).add (hr.contDiffOn_coeffK0.mul (hϑ_2.of_le (by norm_num)))).neg
    exact hQ_rhs.congr fun y hy ↦ strainQ_eq_neg_partialY_omega2_add hr hu2 hv2 hw2 hy
  have hτ1 : ContDiffOn ℝ 1 τ U := by
    rw [show τ = shellTau1 r u v w from rfl, shellTau1_def, twistTau1_def]
    have hψX := (MinimalSurface.contDiffOn_partials_of_isOpen hr.1 hψ_2 (m := (1 : WithTop ℕ∞))
      (by norm_num)).1
    exact ((hψX.sub (hr.contDiffOn_coeffP.mul (hϑ_2.of_le (by norm_num)))).div
      (hr.contDiffOn_metricA1.of_le (by norm_num)) fun _ hx ↦ (hr.metricA1_pos hx).ne').add
      ((hr.contDiffOn_coeffH0.div (hr.contDiffOn_metricA1.of_le (by norm_num))
        fun _ hx ↦ (hr.metricA1_pos hx).ne').mul (hω2_2.of_le (by norm_num)))
  have hsys : IsGoldenweizerSystemOn (metricA1 r) (metricA2 r) (coeffP r) (coeffQ r)
      (coeffH0 r) (coeffK0 r) P Q (shearOmega r u v) H0' K0' τ U := by
    refine (theorem_6_3_goldenweizer_iff
      (fun x hx ↦ (hr.contDiffOn_metricA1.contDiffAt (hr.1.mem_nhds hx)).differentiableAt
        (by norm_num))
      (fun x hx ↦ (hr.contDiffOn_metricA2.contDiffAt (hr.1.mem_nhds hx)).differentiableAt
        (by norm_num))
      (fun x hx ↦
        (hr.contDiffOn_coeffP.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero)
      (fun x hx ↦
        (hr.contDiffOn_coeffQ.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero)
      (fun x hx ↦
        (hr.contDiffOn_coeffH0.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero)
      (fun x hx ↦
        (hr.contDiffOn_coeffK0.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero)
      (fun x hx ↦ (hP1.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero)
      (fun x hx ↦ (hQ1.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero)
      (fun x hx ↦ hω_2.contDiffAt (hr.1.mem_nhds hx))
      (fun x hx ↦ (hτ1.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero)
      (fun _ hx ↦ hr.partialY_metricA1 hx) (fun _ hx ↦ hr.partialX_metricA2 hx)
      hr.isGMCSystemOn).mp fun x hx ↦ ?_
    have hLd : ∀ i j, DifferentiableAt ℝ (fun y ↦ surfaceL r y i j) x := by
      have hp' := (hr.contDiffOn_coeffP.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero
      have hH' := (hr.contDiffOn_coeffH0.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero
      intro i j; fin_cases i <;> fin_cases j <;>
        first
        | exact differentiableAt_const _ | exact hp' | exact hp'.neg
        | exact hH' | exact hH'.neg
    have hMd : ∀ i j, DifferentiableAt ℝ (fun y ↦ surfaceM r y i j) x := by
      have hq' := (hr.contDiffOn_coeffQ.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero
      have hK' := (hr.contDiffOn_coeffK0.contDiffAt (hr.1.mem_nhds hx)).differentiableAt one_ne_zero
      intro i j; fin_cases i <;> fin_cases j <;>
        first
        | exact differentiableAt_const _ | exact hq' | exact hq'.neg
        | exact hK' | exact hK'.neg
    have hΩc : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ Ω y i j) x := by
      have c1 := hω1_2.contDiffAt (hr.1.mem_nhds hx)
      have c2 := hω2_2.contDiffAt (hr.1.mem_nhds hx)
      have ct := hϑ_2.contDiffAt (hr.1.mem_nhds hx)
      have cp := hψ_2.contDiffAt (hr.1.mem_nhds hx)
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [Ω, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          omegaMat_zero_zero, omegaMat_zero_one, omegaMat_zero_two,
          omegaMat_one_zero, omegaMat_one_one, omegaMat_one_two,
          omegaMat_two_zero, omegaMat_two_one, omegaMat_two_two] <;>
        first | exact contDiffAt_const | exact c1 | exact c2 | exact ct | exact cp |
          exact ct.neg | exact cp.neg
    have hzc := linZeroCurvature_of_matGMC hLd hMd hΩc (hr.matGMC hx)
    have hevL : (fun y ↦ strainMatL' (metricA1 r y) (coeffP r y) (coeffH0 r y) (P y)
        (shearOmega r u v y) (MinimalSurface.partialX (shearOmega r u v) y) (H0' y) (τ y)) =ᶠ[𝓝 x]
        linMatL (surfaceL r) Ω :=
      Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦
        (lem_6_2_surface_linMatL_eq hr hu2 hv2 hw2 hy).symm
    have hevM : (fun y ↦ strainMatM' (metricA2 r y) (coeffQ r y) (coeffK0 r y) (Q y)
        (shearOmega r u v y) (MinimalSurface.partialY (shearOmega r u v) y) (K0' y) (τ y)) =ᶠ[𝓝 x]
        linMatM (surfaceM r) Ω :=
      Filter.eventually_of_mem (hr.1.mem_nhds hx) fun y hy ↦
        (lem_6_2_surface_linMatM_eq hr hu2 hv2 hw2 hy).symm
    rw [matPartialY_congr_nhds hevL, matPartialX_congr_nhds hevM,
      ← lem_6_2_surface_linMatL_eq hr hu2 hv2 hw2 hx,
      ← lem_6_2_surface_linMatM_eq hr hu2 hv2 hw2 hx]
    exact hzc
  rw [isGoldenweizerStrainsOn_iff, isGoldenweizerSystemOn_iff]
  rcases hsys with ⟨hs1, hs2, hs3⟩
  have hH_eq : ∀ y ∈ U, ffH0 (metricA1 r) (principalCurv1 r) y = coeffH0 r y :=
    fun _ hy ↦ (hr.coeffH0_eq_ffH0 hy).symm
  have hK_eq : ∀ y ∈ U, ffK0 (metricA2 r) (principalCurv2 r) y = coeffK0 r y :=
    fun _ hy ↦ (hr.coeffK0_eq_ffK0 hy).symm
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hH_eq x hx, hK_eq x hx]; exact hs1 x hx
  · rw [hK_eq x hx, MinimalSurface.partialX_congr_nhds
      (Filter.eventually_of_mem (hr.1.mem_nhds hx) hK_eq)]
    exact hs2 x hx
  · rw [hH_eq x hx, MinimalSurface.partialY_congr_nhds
      (Filter.eventually_of_mem (hr.1.mem_nhds hx) hH_eq)]
    exact hs3 x hx

end Theorem63

/-! ### 4. Appendix: Equivalence with Novozhilov's equations (5.6'), (5.6''), (5.6''') -/

section NovozhilovAppendix

/-- **Appendix eq. (69)₁**: rewritten formula for $P$ isolating $-\frac{1}{2}\omega_\alpha$. -/
theorem strainP_novozhilov_eq {A₁ A₂ ε₁ ε₂ ω : ℝ² → ℝ} {x : ℝ²}
    (hA₁ : DifferentiableAt ℝ A₁ x) (hA₂ : DifferentiableAt ℝ A₂ x)
    (hε₁ : DifferentiableAt ℝ ε₁ x) (hω : DifferentiableAt ℝ ω x) (hA₂0 : A₂ x ≠ 0) :
    strainP A₁ A₂ ε₁ ε₂ ω x =
      (1 / A₂ x) *
        (A₁ x * MinimalSurface.partialY ε₁ x + MinimalSurface.partialY A₁ x * (ε₁ x - ε₂ x) -
          (1 / 2) * A₂ x * MinimalSurface.partialX ω x - MinimalSurface.partialX A₂ x * ω x) -
        (1 / 2) * MinimalSurface.partialX ω x := by
  rw [strainP_apply, partialY_mul hA₁ hε₁, partialX_mul hA₂ hω]
  field_simp [hA₂0]; ring

/-- **Appendix eq. (69)₂**: rewritten formula for $Q$ isolating $-\frac{1}{2}\omega_\beta$. -/
theorem strainQ_novozhilov_eq {A₁ A₂ ε₁ ε₂ ω : ℝ² → ℝ} {x : ℝ²}
    (hA₁ : DifferentiableAt ℝ A₁ x) (hA₂ : DifferentiableAt ℝ A₂ x)
    (hε₂ : DifferentiableAt ℝ ε₂ x) (hω : DifferentiableAt ℝ ω x) (hA₁0 : A₁ x ≠ 0) :
    strainQ A₁ A₂ ε₁ ε₂ ω x =
      (1 / A₁ x) *
        (A₂ x * MinimalSurface.partialX ε₂ x + MinimalSurface.partialX A₂ x * (ε₂ x - ε₁ x) -
          (1 / 2) * A₁ x * MinimalSurface.partialY ω x - MinimalSurface.partialY A₁ x * ω x) -
        (1 / 2) * MinimalSurface.partialY ω x := by
  rw [strainQ_apply, partialX_mul hA₂ hε₂, partialY_mul hA₁ hω]
  field_simp [hA₁0]; ring

/-- **Appendix equivalence for Novozhilov's eq. (5.6''')** (principal-curvature form):
Gol'denweizer's first compatibility equation is equivalent to Novozhilov's (5.6''') with
$(-k_1, -k_2)$ paired against $(-\kappa_2, -\kappa_1)$. -/
theorem novozhilov_eq_5_6_iii_iff {A₁ A₂ κ₁ κ₂ ε₁ ε₂ ω k₁ k₂ : ℝ² → ℝ} {x : ℝ²}
    (hA₁0 : A₁ x ≠ 0) (hA₂0 : A₂ x ≠ 0)
    (hP : DifferentiableAt ℝ (strainP A₁ A₂ ε₁ ε₂ ω) x)
    (hQ : DifferentiableAt ℝ (strainQ A₁ A₂ ε₁ ε₂ ω) x)
    (hω : ContDiffAt ℝ 2 ω x) :
    MinimalSurface.partialY (strainP A₁ A₂ ε₁ ε₂ ω) x +
        MinimalSurface.partialX (strainQ A₁ A₂ ε₁ ε₂ ω) x +
        MinimalSurface.partialXY ω x +
        goldenweizerH0' A₁ k₁ x * ffK0 A₂ κ₂ x + ffH0 A₁ κ₁ x * goldenweizerK0' A₂ k₂ x = 0 ↔
      (-k₁ x) * (-κ₂ x) + (-k₂ x) * (-κ₁ x) +
        (1 / (A₁ x * A₂ x)) *
          (MinimalSurface.partialX
              (fun y ↦ strainQ A₁ A₂ ε₁ ε₂ ω y + (1 / 2) * MinimalSurface.partialY ω y) x +
            MinimalSurface.partialY
              (fun y ↦ strainP A₁ A₂ ε₁ ε₂ ω y + (1 / 2) * MinimalSurface.partialX ω y) x) = 0 := by
  have hωX := (MinimalSurface.differentiableAt_partials_of_contDiffAt hω).1
  have hωY := (MinimalSurface.differentiableAt_partials_of_contDiffAt hω).2
  rw [MinimalSurface.partialX_add hQ (hωY.const_mul (1 / 2)),
    MinimalSurface.partialY_add hP (hωX.const_mul (1 / 2)),
    MinimalSurface.partialX_const_mul, MinimalSurface.partialY_const_mul,
    MinimalSurface.partialX_partialY_eq_partialXY hω, ← MinimalSurface.partialXY_def,
    goldenweizerH0'_apply, goldenweizerK0'_apply, ffH0_def, ffK0_def]
  constructor <;> intro h
  · have hdiv := congrArg (fun t ↦ t / (A₁ x * A₂ x)) h
    simp only [zero_div] at hdiv
    have hid :
        (MinimalSurface.partialY (strainP A₁ A₂ ε₁ ε₂ ω) x +
          MinimalSurface.partialX (strainQ A₁ A₂ ε₁ ε₂ ω) x +
          MinimalSurface.partialXY ω x +
          -k₁ x * A₁ x * (-κ₂ x * A₂ x) +
          -κ₁ x * A₁ x * (-k₂ x * A₂ x)) / (A₁ x * A₂ x) =
        (-k₁ x) * (-κ₂ x) + (-k₂ x) * (-κ₁ x) +
          1 / (A₁ x * A₂ x) *
            (MinimalSurface.partialX (strainQ A₁ A₂ ε₁ ε₂ ω) x +
                1 / 2 * MinimalSurface.partialXY ω x +
              (MinimalSurface.partialY (strainP A₁ A₂ ε₁ ε₂ ω) x +
                1 / 2 * MinimalSurface.partialXY ω x)) := by
      field_simp [hA₁0, hA₂0]; ring
    rw [← hid]; exact hdiv
  · have hmul := congrArg (fun t ↦ A₁ x * A₂ x * t) h
    simp only [mul_zero] at hmul
    have hid :
        A₁ x * A₂ x * ((-k₁ x) * (-κ₂ x) + (-k₂ x) * (-κ₁ x) +
          1 / (A₁ x * A₂ x) *
            (MinimalSurface.partialX (strainQ A₁ A₂ ε₁ ε₂ ω) x +
                1 / 2 * MinimalSurface.partialXY ω x +
              (MinimalSurface.partialY (strainP A₁ A₂ ε₁ ε₂ ω) x +
                1 / 2 * MinimalSurface.partialXY ω x))) =
        MinimalSurface.partialY (strainP A₁ A₂ ε₁ ε₂ ω) x +
          MinimalSurface.partialX (strainQ A₁ A₂ ε₁ ε₂ ω) x +
          MinimalSurface.partialXY ω x +
          -k₁ x * A₁ x * (-κ₂ x * A₂ x) +
          -κ₁ x * A₁ x * (-k₂ x * A₂ x) := by
      field_simp [hA₁0, hA₂0]; ring
    rw [← hid]; exact hmul

/-- **Appendix equivalence for Novozhilov's eq. (5.6''')** (repaired curvature-radius form,
with $(-k_1)/R_2 + (-k_2)/R_1$, correcting the printed swap $R_1 \leftrightarrow R_2$ at
`main_2nd.tex:744`). -/
theorem novozhilov_eq_5_6_iii_radius_iff {A₁ A₂ R₁ R₂ H0 K0 ε₁ ε₂ ω k₁ k₂ : ℝ² → ℝ} {x : ℝ²}
    (hA₁0 : A₁ x ≠ 0) (hA₂0 : A₂ x ≠ 0)
    (hH0 : H0 x = A₁ x / R₁ x) (hK0 : K0 x = A₂ x / R₂ x)
    (hP : DifferentiableAt ℝ (strainP A₁ A₂ ε₁ ε₂ ω) x)
    (hQ : DifferentiableAt ℝ (strainQ A₁ A₂ ε₁ ε₂ ω) x)
    (hω : ContDiffAt ℝ 2 ω x) :
    MinimalSurface.partialY (strainP A₁ A₂ ε₁ ε₂ ω) x +
        MinimalSurface.partialX (strainQ A₁ A₂ ε₁ ε₂ ω) x +
        MinimalSurface.partialXY ω x +
        goldenweizerH0' A₁ k₁ x * K0 x + H0 x * goldenweizerK0' A₂ k₂ x = 0 ↔
      (-k₁ x) / R₂ x + (-k₂ x) / R₁ x +
        (1 / (A₁ x * A₂ x)) *
          (MinimalSurface.partialX
              (fun y ↦ strainQ A₁ A₂ ε₁ ε₂ ω y + (1 / 2) * MinimalSurface.partialY ω y) x +
            MinimalSurface.partialY
              (fun y ↦ strainP A₁ A₂ ε₁ ε₂ ω y + (1 / 2) * MinimalSurface.partialX ω y) x) = 0 := by
  have hωX := (MinimalSurface.differentiableAt_partials_of_contDiffAt hω).1
  have hωY := (MinimalSurface.differentiableAt_partials_of_contDiffAt hω).2
  rw [MinimalSurface.partialX_add hQ (hωY.const_mul (1 / 2)),
    MinimalSurface.partialY_add hP (hωX.const_mul (1 / 2)),
    MinimalSurface.partialX_const_mul, MinimalSurface.partialY_const_mul,
    MinimalSurface.partialX_partialY_eq_partialXY hω, ← MinimalSurface.partialXY_def,
    goldenweizerH0'_apply, goldenweizerK0'_apply, hH0, hK0]
  have hprod : A₁ x * A₂ x ≠ 0 := mul_ne_zero hA₁0 hA₂0
  constructor <;> intro h
  · have hdiv := congrArg (fun t ↦ t / (A₁ x * A₂ x)) h
    simp only [zero_div] at hdiv
    have hid :
        (-k₁ x * A₁ x * (A₂ x / R₂ x) + A₁ x / R₁ x * (-k₂ x * A₂ x) +
          (MinimalSurface.partialY (strainP A₁ A₂ ε₁ ε₂ ω) x +
            MinimalSurface.partialX (strainQ A₁ A₂ ε₁ ε₂ ω) x +
            MinimalSurface.partialXY ω x)) / (A₁ x * A₂ x) =
        (-k₁ x) / R₂ x + (-k₂ x) / R₁ x +
          1 / (A₁ x * A₂ x) *
            (MinimalSurface.partialX (strainQ A₁ A₂ ε₁ ε₂ ω) x +
                1 / 2 * MinimalSurface.partialXY ω x +
              (MinimalSurface.partialY (strainP A₁ A₂ ε₁ ε₂ ω) x +
                1 / 2 * MinimalSurface.partialXY ω x)) := by
      field_simp [hA₁0, hA₂0]; ring
    rw [← hid]; linear_combination hdiv
  · have hmul := congrArg (fun t ↦ A₁ x * A₂ x * t) h
    simp only [mul_zero] at hmul
    have hid :
        A₁ x * A₂ x * ((-k₁ x) / R₂ x + (-k₂ x) / R₁ x +
          1 / (A₁ x * A₂ x) *
            (MinimalSurface.partialX (strainQ A₁ A₂ ε₁ ε₂ ω) x +
                1 / 2 * MinimalSurface.partialXY ω x +
              (MinimalSurface.partialY (strainP A₁ A₂ ε₁ ε₂ ω) x +
                1 / 2 * MinimalSurface.partialXY ω x))) =
        MinimalSurface.partialY (strainP A₁ A₂ ε₁ ε₂ ω) x +
          MinimalSurface.partialX (strainQ A₁ A₂ ε₁ ε₂ ω) x +
          MinimalSurface.partialXY ω x +
          -k₁ x * A₁ x * (A₂ x / R₂ x) + A₁ x / R₁ x * (-k₂ x * A₂ x) := by
      field_simp [hA₁0, hA₂0]; ring
    rw [← hid]; exact hmul

/-- **Appendix equivalence for Novozhilov's eq. (5.6')** (`main_2nd.tex:753–754`):
Gol'denweizer's second compatibility equation is equivalent to Novozhilov's eq. (5.6'). -/
theorem novozhilov_eq_5_6_i_iff {A₁ A₂ R₁ R₂ H0 K0 ε₁ ε₂ ω k₁ k₂ τ : ℝ² → ℝ} {x : ℝ²}
    (hA₁0 : A₁ x ≠ 0) (hA₂0 : A₂ x ≠ 0)
    (hH0 : H0 x = A₁ x / R₁ x) (hK0 : K0 x = A₂ x / R₂ x)
    (hMC2 : MinimalSurface.partialX K0 x = ffQ A₁ A₂ x * H0 x) :
    MinimalSurface.partialY (goldenweizerH0' A₁ k₁) x -
        (strainP A₁ A₂ ε₁ ε₂ ω x * K0 x + ffP A₁ A₂ x * goldenweizerK0' A₂ k₂ x) =
      MinimalSurface.partialX (fun y ↦ τ y * A₂ y) x + τ x * MinimalSurface.partialX A₂ x -
        ω x * MinimalSurface.partialX K0 x ↔
      MinimalSurface.partialY (fun y ↦ A₁ y * (-k₁ y)) x -
        (-k₂ x) * MinimalSurface.partialY A₁ x -
        MinimalSurface.partialX (fun y ↦ A₂ y * τ y) x -
        τ x * MinimalSurface.partialX A₂ x +
        (ω x / R₁ x) * MinimalSurface.partialX A₂ x -
        (1 / R₂ x) *
          (MinimalSurface.partialY (fun y ↦ A₁ y * ε₁ y) x -
            MinimalSurface.partialX (fun y ↦ A₂ y * ω y) x -
            ε₂ x * MinimalSurface.partialY A₁ x) = 0 := by
  have h1 : goldenweizerH0' A₁ k₁ = fun y ↦ A₁ y * (-k₁ y) := by
    funext y; rw [goldenweizerH0'_apply]; ring
  have h2 : (fun y ↦ τ y * A₂ y) = fun y ↦ A₂ y * τ y := by funext y; ring
  rw [h1, h2, strainP_apply, ffP_def, goldenweizerK0'_apply, hMC2, ffQ_def, hH0, hK0]
  have hid :
      (MinimalSurface.partialY (fun y ↦ A₁ y * -k₁ y) x -
          (1 / A₂ x * (MinimalSurface.partialY (fun y ↦ A₁ y * ε₁ y) x -
              MinimalSurface.partialX (fun y ↦ A₂ y * ω y) x -
              ε₂ x * MinimalSurface.partialY A₁ x) * (A₂ x / R₂ x) +
            MinimalSurface.partialY A₁ x / A₂ x * (-k₂ x * A₂ x))) -
        (MinimalSurface.partialX (fun y ↦ A₂ y * τ y) x + τ x * MinimalSurface.partialX A₂ x -
          ω x * (MinimalSurface.partialX A₂ x / A₁ x * (A₁ x / R₁ x))) =
      MinimalSurface.partialY (fun y ↦ A₁ y * -k₁ y) x -
        -k₂ x * MinimalSurface.partialY A₁ x -
        MinimalSurface.partialX (fun y ↦ A₂ y * τ y) x -
        τ x * MinimalSurface.partialX A₂ x +
        ω x / R₁ x * MinimalSurface.partialX A₂ x -
        1 / R₂ x * (MinimalSurface.partialY (fun y ↦ A₁ y * ε₁ y) x -
          MinimalSurface.partialX (fun y ↦ A₂ y * ω y) x -
          ε₂ x * MinimalSurface.partialY A₁ x) := by
    field_simp [hA₁0, hA₂0]; ring
  rw [← sub_eq_zero, hid]

/-- **Appendix equivalence for Novozhilov's eq. (5.6'')** (`main_2nd.tex:755–756`):
Gol'denweizer's third compatibility equation is equivalent to Novozhilov's eq. (5.6''). -/
theorem novozhilov_eq_5_6_ii_iff {A₁ A₂ R₁ R₂ H0 K0 ε₁ ε₂ ω k₁ k₂ τ : ℝ² → ℝ} {x : ℝ²}
    (hA₁0 : A₁ x ≠ 0) (hA₂0 : A₂ x ≠ 0)
    (hH0 : H0 x = A₁ x / R₁ x) (hK0 : K0 x = A₂ x / R₂ x)
    (hMC1 : MinimalSurface.partialY H0 x = ffP A₁ A₂ x * K0 x) :
    MinimalSurface.partialX (goldenweizerK0' A₂ k₂) x -
        (strainQ A₁ A₂ ε₁ ε₂ ω x * H0 x + ffQ A₁ A₂ x * goldenweizerH0' A₁ k₁ x) =
      MinimalSurface.partialY (fun y ↦ τ y * A₁ y) x + τ x * MinimalSurface.partialY A₁ x -
        ω x * MinimalSurface.partialY H0 x ↔
      MinimalSurface.partialX (fun y ↦ A₂ y * (-k₂ y)) x -
        (-k₁ x) * MinimalSurface.partialX A₂ x -
        MinimalSurface.partialY (fun y ↦ A₁ y * τ y) x -
        τ x * MinimalSurface.partialY A₁ x +
        (ω x / R₂ x) * MinimalSurface.partialY A₁ x -
        (1 / R₁ x) *
          (MinimalSurface.partialX (fun y ↦ A₂ y * ε₂ y) x -
            MinimalSurface.partialY (fun y ↦ A₁ y * ω y) x -
            ε₁ x * MinimalSurface.partialX A₂ x) = 0 := by
  have h1 : goldenweizerK0' A₂ k₂ = fun y ↦ A₂ y * (-k₂ y) := by
    funext y; rw [goldenweizerK0'_apply]; ring
  have h2 : (fun y ↦ τ y * A₁ y) = fun y ↦ A₁ y * τ y := by funext y; ring
  rw [h1, h2, strainQ_apply, ffQ_def, goldenweizerH0'_apply, hMC1, ffP_def, hH0, hK0]
  have hid :
      (MinimalSurface.partialX (fun y ↦ A₂ y * -k₂ y) x -
          (1 / A₁ x * (MinimalSurface.partialX (fun y ↦ A₂ y * ε₂ y) x -
              MinimalSurface.partialY (fun y ↦ A₁ y * ω y) x -
              ε₁ x * MinimalSurface.partialX A₂ x) * (A₁ x / R₁ x) +
            MinimalSurface.partialX A₂ x / A₁ x * (-k₁ x * A₁ x))) -
        (MinimalSurface.partialY (fun y ↦ A₁ y * τ y) x + τ x * MinimalSurface.partialY A₁ x -
          ω x * (MinimalSurface.partialY A₁ x / A₂ x * (A₂ x / R₂ x))) =
      MinimalSurface.partialX (fun y ↦ A₂ y * -k₂ y) x -
        -k₁ x * MinimalSurface.partialX A₂ x -
        MinimalSurface.partialY (fun y ↦ A₁ y * τ y) x -
        τ x * MinimalSurface.partialY A₁ x +
        ω x / R₂ x * MinimalSurface.partialY A₁ x -
        1 / R₁ x * (MinimalSurface.partialX (fun y ↦ A₂ y * ε₂ y) x -
          MinimalSurface.partialY (fun y ↦ A₁ y * ω y) x -
          ε₁ x * MinimalSurface.partialX A₂ x) := by
    field_simp [hA₁0, hA₂0]; ring
  rw [← sub_eq_zero, hid]

end NovozhilovAppendix

end Papers.arxiv_2406_05997
