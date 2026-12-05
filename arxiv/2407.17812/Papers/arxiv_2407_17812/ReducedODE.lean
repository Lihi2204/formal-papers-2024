module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Moeckel, "Partially rigid motions
   in the n-body problem", arXiv:2407.17812 (v1), https://arxiv.org/abs/2407.17812. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17812.Defs
public import Papers.arxiv_2407_17812.MatrixReps
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reduced Lagrange–Albouy–Chenciner Differential Equations and Mutual-Distance Constraints

Time derivatives of the Gram matrices $B, C, D, G, R$, Proposition 1
for the standard reduced coordinates $(b_{ij}, g_{ij}, d_{ij}, \rho_{ij})$, balanced
configurations and reduced equilibria, the mutual-distance ODE $\dot{r}_{ij} = g_{ij} / r_{ij}$,
equation `\label{eq_Gddot}` for $\ddot{g}_{ij}$, and polynomial-root constancy.

## Main declarations

- `Papers.arxiv_2407_17812.velCurve`, `Papers.arxiv_2407_17812.hasDerivAt_gramB`,
  `Papers.arxiv_2407_17812.hasDerivAt_gramC`, `Papers.arxiv_2407_17812.hasDerivAt_gramG`,
  `Papers.arxiv_2407_17812.hasDerivAt_gramD`, `Papers.arxiv_2407_17812.hasDerivAt_gramR`.
- `Papers.arxiv_2407_17812.hasDerivAt_coordB`, `Papers.arxiv_2407_17812.hasDerivAt_coordG`,
  `Papers.arxiv_2407_17812.hasDerivAt_coordD`, `Papers.arxiv_2407_17812.hasDerivAt_coordRho`.
- `Papers.arxiv_2407_17812.IsBalancedConfig`, `Papers.arxiv_2407_17812.IsReducedEquilibriumOn`,
  `Papers.arxiv_2407_17812.coordRho_deriv_eq_zero_iff_isBalancedConfig`,
  `Papers.arxiv_2407_17812.IsCentralConfig.isBalancedConfig`.
- `Papers.arxiv_2407_17812.hasDerivAt_dist`,
  `Papers.arxiv_2407_17812.hasConstantDistanceOn_iff_coordG_eq_zero`,
  `Papers.arxiv_2407_17812.hasDerivAt_albouyChencinerA`,
  `Papers.arxiv_2407_17812.hasDerivAt_deriv_coordG`,
  `Papers.arxiv_2407_17812.coordGDdotRHS_eq_zero_of_hasConstantDistanceOn`,
  `Papers.arxiv_2407_17812.eq_of_isPreconnected_of_eval_eq_zero`.

## Source correspondence

From `Unhinged8.tex` (`arXiv:2407.17812v1`):
- `\label{eq_matrixODE}` (`Unhinged8.tex:294-315`): `velCurve`, `hasDerivAt_gramB`,
  `hasDerivAt_gramC`, `hasDerivAt_gramG`, `hasDerivAt_gramD`, `hasDerivAt_gramR`.
- Proposition 1 (`Unhinged8.tex:348-375`):
  `hasDerivAt_coordB`, `hasDerivAt_coordG`, `hasDerivAt_coordD`, `hasDerivAt_coordRho`.
- `\label{eq_balanced}` (`Unhinged8.tex:378-383`): `IsBalancedConfig`, `IsReducedEquilibriumOn`,
  `IsReducedEquilibriumOn.isRelativeEquilibriumDistOn`,
  `coordRho_deriv_eq_zero_iff_isBalancedConfig`, `IsReducedEquilibriumOn.isBalancedConfig`,
  `IsCentralConfigWith.isBalancedConfig`, `IsCentralConfig.isBalancedConfig`.
- `\label{eq_rijdot}`, `\label{eq_Gddot}` (`Unhinged8.tex:387-402, 426-429, 500`):
  `hasDerivAt_dist`, `hasConstantDistanceOn_iff_coordG_eq_zero`, `hasDerivAt_albouyChencinerA`,
  `hasDerivAt_deriv_coordG`, `coordGDdotRHS_eq_zero_of_hasConstantDistanceOn`,
  `eq_of_isPreconnected_of_eval_eq_zero`, `hasConstantDistanceOn_of_eval_dist_eq_zero`,
  `hasConstantDistanceOn_of_eval_inv_dist_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_17812

open Dynamics
open scoped InnerProductSpace Matrix

/-! ### Velocity curve and Gram matrix differential equations -/

section VelocityAndGramODE

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

section Velocity

variable [NormedSpace ℝ E]

/-- Velocity curve $V(t)_k = \dot{q}_k(t)$ of $q : \mathbb{R} \to \mathrm{Fin}\, n \to E$. -/
noncomputable def velCurve (q : ℝ → Fin n → E) (t : ℝ) (k : Fin n) : E :=
  deriv (fun s ↦ q s k) t

lemma velCurve_def (q : ℝ → Fin n → E) (t : ℝ) : velCurve q t = fun k ↦ deriv (q · k) t := by rfl

@[simp, grind =]
lemma velCurve_apply (q : ℝ → Fin n → E) (t : ℝ) (k : Fin n) :
    velCurve q t k = deriv (fun s ↦ q s k) t := by rfl

/-- First-order ODE $\dot{X} = V$ along any `Dynamics.IsNewtonianSolutionOn`. -/
lemma hasDerivAt_pos_of_isNewtonianSolutionOn {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (k : Fin n) :
    HasDerivAt (fun s ↦ q s k) (velCurve q t k) t :=
  (hsol.differentiableAt ht k).hasDerivAt

/-- Second-order ODE $\dot{V} = \nabla_M U_m(q)$ along any `Dynamics.IsNewtonianSolutionOn`. -/
lemma hasDerivAt_velCurve_of_isNewtonianSolutionOn {m : Fin n → ℝ} {q : ℝ → Fin n → E}
    {I : Set ℝ} (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (k : Fin n) :
    HasDerivAt (fun s ↦ velCurve q s k) (newtonianGrad m (q t) k) t :=
  hsol.hasDerivAt_deriv ht k

end Velocity

variable [InnerProductSpace ℝ E]

private lemma gramB_mul_apply_swap (q : Fin n → E) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (gramB q * A) j i = (Aᵀ * gramB q) i j := by
  calc (gramB q * A) j i = (gramB q * A)ᵀ i j := rfl
    _ = (Aᵀ * (gramB q)ᵀ) i j := by rw [Matrix.transpose_mul]
    _ = (Aᵀ * gramB q) i j := by rw [gramB_isSymm]

/-- First equation of `\label{eq_matrixODE}`: $\dot{B} = 2 G$ entrywise. -/
theorem hasDerivAt_gramB {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (i j : Fin n) :
    HasDerivAt (fun s ↦ gramB (q s) i j) ((2 • gramG (q t) (velCurve q t)) i j) t := by
  simp_rw [gramB_apply]
  refine ((hasDerivAt_pos_of_isNewtonianSolutionOn hsol ht i).inner ℝ
    (hasDerivAt_pos_of_isNewtonianSolutionOn hsol ht j)).congr_deriv ?_
  simp only [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, gramG_apply, real_inner_comm (q t j)]
  ring

/-- Mixed Gram derivative $\dot{C} = D + B A$ entrywise along any Newtonian $n$-body solution. -/
theorem hasDerivAt_gramC {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (i j : Fin n) :
    HasDerivAt (fun s ↦ gramC (q s) (velCurve q s) i j)
      ((gramD (velCurve q t) + gramB (q t) * albouyChencinerA m (q t)) i j) t := by
  simp_rw [gramC_apply]
  refine ((hasDerivAt_pos_of_isNewtonianSolutionOn hsol ht i).inner ℝ
    (hasDerivAt_velCurve_of_isNewtonianSolutionOn hsol ht j)).congr_deriv ?_
  rw [newtonianGrad_eq_sum_albouyChencinerA m (q t) j, inner_sum]
  simp only [Matrix.add_apply, Matrix.mul_apply, gramD_apply, gramB_apply, real_inner_smul_right]
  exact (add_comm _ _).trans (congrArg (⟪velCurve q t i, velCurve q t j⟫_ℝ + ·)
    (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _))

/-- Second equation of `\label{eq_matrixODE}`: $\dot{G} = D + \frac{1}{2}(B A + A^T B)$. -/
theorem hasDerivAt_gramG {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (i j : Fin n) :
    HasDerivAt (fun s ↦ gramG (q s) (velCurve q s) i j)
      ((gramD (velCurve q t) + (1 / 2 : ℝ) • (gramB (q t) * albouyChencinerA m (q t) +
        (albouyChencinerA m (q t))ᵀ * gramB (q t))) i j) t := by
  have hd := ((hasDerivAt_gramC hsol ht i j).add (hasDerivAt_gramC hsol ht j i)).const_mul
    (1 / 2 : ℝ)
  refine (hd.congr_of_eventuallyEq (.of_forall fun s ↦ by simp)).congr_deriv ?_
  have hDsym : gramD (velCurve q t) j i = gramD (velCurve q t) i j :=
    congrFun (congrFun (gramD_isSymm (velCurve q t)) i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hDsym,
    gramB_mul_apply_swap (q t) (albouyChencinerA m (q t)) i j]; ring

/-- Third equation of `\label{eq_matrixODE}`: $\dot{D} = (G A + A^T G) + (A^T R - R A)$. -/
theorem hasDerivAt_gramD {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (i j : Fin n) :
    HasDerivAt (fun s ↦ gramD (velCurve q s) i j)
      (((gramG (q t) (velCurve q t) * albouyChencinerA m (q t) +
          (albouyChencinerA m (q t))ᵀ * gramG (q t) (velCurve q t)) +
        ((albouyChencinerA m (q t))ᵀ * gramR (q t) (velCurve q t) -
          gramR (q t) (velCurve q t) * albouyChencinerA m (q t))) i j) t := by
  simp_rw [gramD_apply]
  refine ((hasDerivAt_velCurve_of_isNewtonianSolutionOn hsol ht i).inner ℝ
    (hasDerivAt_velCurve_of_isNewtonianSolutionOn hsol ht j)).congr_deriv ?_
  set A := albouyChencinerA m (q t); set C := gramC (q t) (velCurve q t)
  have hleft : ⟪velCurve q t i, newtonianGrad m (q t) j⟫_ℝ = (Cᵀ * A) i j := by
    rw [newtonianGrad_eq_sum_albouyChencinerA m (q t) j, inner_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [real_inner_smul_right, Matrix.transpose_apply, C, A, gramC_apply,
        real_inner_comm (velCurve q t i), mul_comm]
  have hright : ⟪newtonianGrad m (q t) i, velCurve q t j⟫_ℝ = (Aᵀ * C) i j := by
    rw [newtonianGrad_eq_sum_albouyChencinerA m (q t) i, sum_inner, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [real_inner_smul_left, Matrix.transpose_apply, C, A, gramC_apply]
  have hC : C = gramG (q t) (velCurve q t) + gramR (q t) (velCurve q t) :=
    (gramG_add_gramR (q t) (velCurve q t)).symm
  have hCt : Cᵀ = gramG (q t) (velCurve q t) - gramR (q t) (velCurve q t) := by
    rw [hC, Matrix.transpose_add, gramG_isSymm, gramR_isSkew, sub_eq_add_neg]
  rw [hleft, hright, hCt, hC, Matrix.sub_mul, Matrix.mul_add]
  simp only [Matrix.add_apply, Matrix.sub_apply]; ring

/-- Fourth equation of `\label{eq_matrixODE}`: $\dot{R} = \frac{1}{2}(B A - A^T B)$ entrywise. -/
theorem hasDerivAt_gramR {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (i j : Fin n) :
    HasDerivAt (fun s ↦ gramR (q s) (velCurve q s) i j)
      (((1 / 2 : ℝ) • (gramB (q t) * albouyChencinerA m (q t) -
        (albouyChencinerA m (q t))ᵀ * gramB (q t))) i j) t := by
  have hd := ((hasDerivAt_gramC hsol ht i j).sub (hasDerivAt_gramC hsol ht j i)).const_mul
    (1 / 2 : ℝ)
  refine (hd.congr_of_eventuallyEq (.of_forall fun s ↦ by simp)).congr_deriv ?_
  have hDsym : gramD (velCurve q t) j i = gramD (velCurve q t) i j :=
    congrFun (congrFun (gramD_isSymm (velCurve q t)) i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hDsym,
    gramB_mul_apply_swap (q t) (albouyChencinerA m (q t)) i j]; ring

end VelocityAndGramODE

/-! ### Proposition 1: Differential equations for the standard coordinates -/

section StandardCoordinateODE

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasDerivAt_dotProduct_mulVec {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hM : ∀ a b, HasDerivAt (fun s ↦ M s a b) (M' a b) t) (u v : Fin n → ℝ) :
    HasDerivAt (fun s ↦ u ⬝ᵥ M s *ᵥ v) (u ⬝ᵥ M' *ᵥ v) t := by
  simp only [dotProduct, Matrix.mulVec]
  exact HasDerivAt.fun_sum fun a _ ↦
    (HasDerivAt.fun_sum fun b _ ↦ (hM a b).mul_const (v b)).const_mul (u a)

/-- **Proposition 1 (`\label{eq_reducedODE}`, equation 1)**: $\dot{b}_{ij} = 2 g_{ij}$. -/
theorem hasDerivAt_coordB {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (i j : Fin n) :
    HasDerivAt (fun s ↦ coordB (q s) i j) (2 * coordG (q t) (velCurve q t) i j) t := by
  simp_rw [coordB_def]
  refine (hasDerivAt_dotProduct_mulVec (hasDerivAt_gramB hsol ht) (eVec i j)
    (eVec i j)).congr_deriv ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat, coordG_def]

/-- **Proposition 1 (`\label{eq_reducedODE}`, equation 2)**:
$\dot{g}_{ij} = d_{ij} + \frac{1}{2} e_{ij}^T (\hat{B} A + A^T \hat{B}) e_{ij}$. -/
theorem hasDerivAt_coordG {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (i j : Fin n) :
    HasDerivAt (fun s ↦ coordG (q s) (velCurve q s) i j)
      (coordD (velCurve q t) i j + (1 / 2 : ℝ) * (eVec i j ⬝ᵥ
        (symmRep (gramB (q t)) * albouyChencinerA m (q t) +
          (albouyChencinerA m (q t))ᵀ * symmRep (gramB (q t))) *ᵥ eVec i j)) t := by
  simp_rw [coordG_def]
  refine (hasDerivAt_dotProduct_mulVec (hasDerivAt_gramG hsol ht) (eVec i j)
    (eVec i j)).congr_deriv ?_
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← coordD_def]
  exact congrArg (coordD (velCurve q t) i j + ·) (congrArg ((1 / 2 : ℝ) * ·)
    (dotProduct_symm_add_transpose_replace
      (matrixEquivOnDeltaStar_symm (symmRep_equivOnDeltaStar (gramB (q t)))) (gramB_isSymm (q t))
      (symmRep_isSymm (gramB_isSymm (q t))) (eVec_mem_deltaStar i j) (eVec_mem_deltaStar i j)
      (mulVec_albouyChencinerA_mem_deltaStar m (q t) _)
      (mulVec_albouyChencinerA_mem_deltaStar m (q t) _)))

/-- **Proposition 1 (`\label{eq_reducedODE}`, equation 3)**:
$\dot{d}_{ij} = e_{ij}^T (\hat{G} A + A^T \hat{G}) e_{ij} +
e_{ij}^T (A^T \hat{R} - \hat{R} A) e_{ij}$. -/
theorem hasDerivAt_coordD [NeZero n] {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (i j : Fin n) :
    HasDerivAt (fun s ↦ coordD (velCurve q s) i j)
      ((eVec i j ⬝ᵥ (symmRep (gramG (q t) (velCurve q t)) * albouyChencinerA m (q t) +
          (albouyChencinerA m (q t))ᵀ * symmRep (gramG (q t) (velCurve q t))) *ᵥ eVec i j) +
        (eVec i j ⬝ᵥ ((albouyChencinerA m (q t))ᵀ * skewRep (gramR (q t) (velCurve q t)) -
          skewRep (gramR (q t) (velCurve q t)) * albouyChencinerA m (q t)) *ᵥ eVec i j)) t := by
  simp_rw [coordD_def]
  refine (hasDerivAt_dotProduct_mulVec (hasDerivAt_gramD hsol ht) (eVec i j)
    (eVec i j)).congr_deriv ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  exact congrArg₂ (· + ·)
    (dotProduct_symm_add_transpose_replace
      (matrixEquivOnDeltaStar_symm (symmRep_equivOnDeltaStar (gramG (q t) (velCurve q t))))
      (gramG_isSymm (q t) (velCurve q t)) (symmRep_isSymm (gramG_isSymm (q t) (velCurve q t)))
      (eVec_mem_deltaStar i j) (eVec_mem_deltaStar i j)
      (mulVec_albouyChencinerA_mem_deltaStar m (q t) _)
      (mulVec_albouyChencinerA_mem_deltaStar m (q t) _))
    (dotProduct_transpose_skew_sub_replace
      (matrixEquivOnDeltaStar_symm (skewRep_equivOnDeltaStar (gramR (q t) (velCurve q t))))
      (eVec_mem_deltaStar i j) (eVec_mem_deltaStar i j)
      (mulVec_albouyChencinerA_mem_deltaStar m (q t) _)
      (mulVec_albouyChencinerA_mem_deltaStar m (q t) _))

/-- **Proposition 1 (`\label{eq_reducedODE}`, equation 4)**:
$\dot{\rho}_{ij} = \frac{1}{2} e_{i, n-1}^T (\hat{B} A - A^T \hat{B}) e_{j, n-1}$. -/
theorem hasDerivAt_coordRho [NeZero n] {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (i j : Fin n) :
    HasDerivAt (fun s ↦ coordRho (q s) (velCurve q s) i j)
      ((1 / 2 : ℝ) * (eVec i (lastIdx n) ⬝ᵥ
        (symmRep (gramB (q t)) * albouyChencinerA m (q t) -
          (albouyChencinerA m (q t))ᵀ * symmRep (gramB (q t))) *ᵥ eVec j (lastIdx n))) t := by
  simp_rw [coordRho_def]
  refine (hasDerivAt_dotProduct_mulVec (hasDerivAt_gramR hsol ht)
    (eVec i (lastIdx n)) (eVec j (lastIdx n))).congr_deriv ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact congrArg ((1 / 2 : ℝ) * ·) (dotProduct_symm_sub_transpose_replace
    (matrixEquivOnDeltaStar_symm (symmRep_equivOnDeltaStar (gramB (q t))))
    (gramB_isSymm (q t)) (symmRep_isSymm (gramB_isSymm (q t))) (eVec_mem_deltaStar i (lastIdx n))
    (eVec_mem_deltaStar j (lastIdx n)) (mulVec_albouyChencinerA_mem_deltaStar m (q t) _)
    (mulVec_albouyChencinerA_mem_deltaStar m (q t) _))

end StandardCoordinateODE

/-! ### Relative equilibrium states and balanced configurations -/

section BalancedAndEquilibrium

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A collision-free configuration $q$ is **balanced** if $B A$ and
$A^T B$ define the same bilinear form on $\Delta^*$. -/
def IsBalancedConfig (m : Fin n → ℝ) (q : Fin n → E) : Prop :=
  IsCollisionFree q ∧
    MatrixEquivOnDeltaStar (gramB q * albouyChencinerA m q) ((albouyChencinerA m q)ᵀ * gramB q)

lemma isBalancedConfig_def (m : Fin n → ℝ) (q : Fin n → E) :
    IsBalancedConfig m q = (IsCollisionFree q ∧
      MatrixEquivOnDeltaStar (gramB q * albouyChencinerA m q)
        ((albouyChencinerA m q)ᵀ * gramB q)) := by rfl

@[simp, grind =]
lemma isBalancedConfig_iff {m : Fin n → ℝ} {q : Fin n → E} :
    IsBalancedConfig m q ↔ IsCollisionFree q ∧
      MatrixEquivOnDeltaStar (gramB q * albouyChencinerA m q)
        ((albouyChencinerA m q)ᵀ * gramB q) := by rfl

lemma IsBalancedConfig.isCollisionFree {m : Fin n → ℝ} {q : Fin n → E}
    (hq : IsBalancedConfig m q) : IsCollisionFree q := hq.1

/-- A Newtonian trajectory $q$ on $I$ is a **reduced equilibrium** (`Unhinged8.tex:378`) if all
standard reduced coordinates $(b_{ij}, g_{ij}, d_{ij}, \rho_{ij})$ are constant on $I$. -/
def IsReducedEquilibriumOn [NeZero n] (m : Fin n → ℝ) (q : ℝ → Fin n → E) (I : Set ℝ) : Prop :=
  IsNewtonianSolutionOn m q I ∧
    (∀ i j, ∀ s ∈ I, ∀ t ∈ I, coordB (q s) i j = coordB (q t) i j) ∧
    (∀ i j, ∀ s ∈ I, ∀ t ∈ I, coordG (q s) (velCurve q s) i j = coordG (q t) (velCurve q t) i j) ∧
    (∀ i j, ∀ s ∈ I, ∀ t ∈ I, coordD (velCurve q s) i j = coordD (velCurve q t) i j) ∧
    (∀ i j, ∀ s ∈ I, ∀ t ∈ I,
      coordRho (q s) (velCurve q s) i j = coordRho (q t) (velCurve q t) i j)

lemma isReducedEquilibriumOn_def [NeZero n] (m : Fin n → ℝ) (q : ℝ → Fin n → E) (I : Set ℝ) :
    IsReducedEquilibriumOn m q I = (IsNewtonianSolutionOn m q I ∧
      (∀ i j, ∀ s ∈ I, ∀ t ∈ I, coordB (q s) i j = coordB (q t) i j) ∧
      (∀ i j, ∀ s ∈ I, ∀ t ∈ I,
        coordG (q s) (velCurve q s) i j = coordG (q t) (velCurve q t) i j) ∧
      (∀ i j, ∀ s ∈ I, ∀ t ∈ I, coordD (velCurve q s) i j = coordD (velCurve q t) i j) ∧
      (∀ i j, ∀ s ∈ I, ∀ t ∈ I,
        coordRho (q s) (velCurve q s) i j = coordRho (q t) (velCurve q t) i j)) := by rfl

@[simp, grind =]
lemma isReducedEquilibriumOn_iff [NeZero n] {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ} :
    IsReducedEquilibriumOn m q I ↔ IsNewtonianSolutionOn m q I ∧
      (∀ i j, ∀ s ∈ I, ∀ t ∈ I, coordB (q s) i j = coordB (q t) i j) ∧
      (∀ i j, ∀ s ∈ I, ∀ t ∈ I,
        coordG (q s) (velCurve q s) i j = coordG (q t) (velCurve q t) i j) ∧
      (∀ i j, ∀ s ∈ I, ∀ t ∈ I, coordD (velCurve q s) i j = coordD (velCurve q t) i j) ∧
      (∀ i j, ∀ s ∈ I, ∀ t ∈ I,
        coordRho (q s) (velCurve q s) i j = coordRho (q t) (velCurve q t) i j) := by rfl

/-- Every reduced equilibrium on $I$ has constant pairwise distances on $I$. -/
theorem IsReducedEquilibriumOn.isRelativeEquilibriumDistOn [NeZero n] {m : Fin n → ℝ}
    {q : ℝ → Fin n → E} {I : Set ℝ} (heq : IsReducedEquilibriumOn m q I) :
    IsRelativeEquilibriumDistOn q I := by
  simp only [isRelativeEquilibriumDistOn_iff, hasConstantDistanceOn_iff]
  intro i j s hs t ht
  have hb := heq.2.1 i j s hs t ht; simp only [coordB_eq_norm_sq] at hb
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hb

/-- Vanishing of the reduced $\dot{\rho}_{ij}$ right-hand sides for a collision-free configuration
is equivalent to the balanced configuration condition `\label{eq_balanced}`. -/
theorem coordRho_deriv_eq_zero_iff_isBalancedConfig [NeZero n] {m : Fin n → ℝ} {q : Fin n → E}
    (hq : IsCollisionFree q) :
    (∀ i j : Fin n, (1 / 2 : ℝ) * (eVec i (lastIdx n) ⬝ᵥ
        (symmRep (gramB q) * albouyChencinerA m q -
          (albouyChencinerA m q)ᵀ * symmRep (gramB q)) *ᵥ eVec j (lastIdx n)) = 0) ↔
      IsBalancedConfig m q := by
  rw [isBalancedConfig_iff, matrixEquivOnDeltaStar_def]
  set B := gramB q; set A := albouyChencinerA m q; set M := symmRep B * A - Aᵀ * symmRep B
  have hrep : ∀ {u v : Fin n → ℝ}, u ∈ deltaStar n → v ∈ deltaStar n →
      u ⬝ᵥ M *ᵥ v = u ⬝ᵥ (B * A) *ᵥ v - u ⬝ᵥ (Aᵀ * B) *ᵥ v := fun hu hv ↦ by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    exact dotProduct_symm_sub_transpose_replace (symmRep_equivOnDeltaStar B)
      (symmRep_isSymm (gramB_isSymm q)) (gramB_isSymm q) hu hv
      (mulVec_albouyChencinerA_mem_deltaStar m q _) (mulVec_albouyChencinerA_mem_deltaStar m q _)
  refine ⟨fun hzero ↦ ⟨hq, fun u hu v hv ↦ ?_⟩, fun ⟨_, hbal⟩ i j ↦ ?_⟩
  · have hbasis : ∀ i j : Fin n, eVec i (lastIdx n) ⬝ᵥ M *ᵥ eVec j (lastIdx n) = 0 :=
      fun i j ↦ by linarith [hzero i j]
    have hMuv : u ⬝ᵥ M *ᵥ v = 0 := by
      conv_lhs =>
        rw [eq_sum_smul_eVec_of_mem_deltaStar hu (lastIdx n),
          eq_sum_smul_eVec_of_mem_deltaStar hv (lastIdx n)]
      rw [Matrix.mulVec_sum, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [smul_dotProduct, dotProduct_sum]
      simp only [Matrix.mulVec_smul, dotProduct_smul, hbasis, smul_zero, Finset.sum_const_zero]
    exact sub_eq_zero.mp ((hrep hu hv).symm.trans hMuv)
  · rw [hrep (eVec_mem_deltaStar _ _) (eVec_mem_deltaStar _ _),
      hbal _ (eVec_mem_deltaStar _ _) _ (eVec_mem_deltaStar _ _), sub_self, mul_zero]

/-- Along a reduced equilibrium on an open set $I$, every snapshot $q(t)$ ($t \in I$) is balanced.
-/
theorem IsReducedEquilibriumOn.isBalancedConfig [NeZero n] {m : Fin n → ℝ}
    {q : ℝ → Fin n → E} {I : Set ℝ} (hopen : IsOpen I)
    (heq : IsReducedEquilibriumOn m q I) {t : ℝ} (ht : t ∈ I) :
    IsBalancedConfig m (q t) := by
  refine (coordRho_deriv_eq_zero_iff_isBalancedConfig (heq.1.isCollisionFree ht)).mp fun i j ↦ ?_
  have hev : (fun s ↦ coordRho (q s) (velCurve q s) i j) =ᶠ[nhds t]
      fun _ ↦ coordRho (q t) (velCurve q t) i j := by
    filter_upwards [hopen.mem_nhds ht] with s hs using heq.2.2.2.2 i j s hs t ht
  exact (hasDerivAt_coordRho heq.1 ht i j).unique
    ((hasDerivAt_const t (coordRho (q t) (velCurve q t) i j)).congr_of_eventuallyEq hev)

/-- Every unnormalized central configuration `Dynamics.IsCentralConfigWith` is balanced. -/
theorem IsCentralConfigWith.isBalancedConfig {m : Fin n → ℝ} {q : Fin n → E} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) : IsBalancedConfig m q := by
  rw [isBalancedConfig_iff, matrixEquivOnDeltaStar_def]
  refine ⟨hq.isCollisionFree, fun u hu v hv ↦ ?_⟩
  rw [mem_deltaStar_iff] at hu hv; set c := barycenter m q
  have hBA : ∀ i j : Fin n,
      (gramB q * albouyChencinerA m q) i j = -lam * ⟪q i, q j⟫_ℝ + lam * ⟪q i, c⟫_ℝ := fun i j ↦ by
    have h1 : (gramB q * albouyChencinerA m q) i j = ⟪q i, newtonianGrad m q j⟫_ℝ := by
      rw [newtonianGrad_eq_sum_albouyChencinerA m q j, inner_sum, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [gramB_apply, real_inner_smul_right, mul_comm]
    rw [h1, hq.newtonianGrad_eq j, inner_neg_right, real_inner_smul_right, inner_sub_right]; ring
  have hdiff : ∀ i j : Fin n,
      (gramB q * albouyChencinerA m q - (albouyChencinerA m q)ᵀ * gramB q) i j =
        lam * ⟪q i, c⟫_ℝ - lam * ⟪q j, c⟫_ℝ := fun i j ↦ by
    rw [Matrix.sub_apply, ← gramB_mul_apply_swap q (albouyChencinerA m q) i j, hBA i j, hBA j i,
      real_inner_comm (q j)]; ring
  rw [← sub_eq_zero, ← dotProduct_sub, ← Matrix.sub_mulVec]
  simp only [dotProduct, Matrix.mulVec, hdiff, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hv, mul_zero, zero_sub, mul_neg, Finset.sum_neg_distrib,
    ← Finset.sum_mul, hu, zero_mul, neg_zero]

/-- Every central configuration `Dynamics.IsCentralConfig` is balanced (`Unhinged8.tex:382`). -/
theorem IsCentralConfig.isBalancedConfig {m : Fin n → ℝ} {q : Fin n → E}
    (hq : IsCentralConfig m q) : IsBalancedConfig m q :=
  let ⟨_, h⟩ := isCentralConfig_iff.mp hq; IsCentralConfigWith.isBalancedConfig h

end BalancedAndEquilibrium

/-! ### Mutual-distance ODE, second derivative `\label{eq_Gddot}`, and polynomial constancy -/

section DistanceODEAndPolynomialConstancy

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mutual-distance ODE `\label{eq_rijdot}` (`Unhinged8.tex:390`): $\dot{r}_{ij} = g_{ij}/r_{ij}$.
-/
theorem hasDerivAt_dist {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) {i j : Fin n} (hij : i ≠ j) :
    HasDerivAt (fun s ↦ ‖q s i - q s j‖)
      (coordG (q t) (velCurve q t) i j / ‖q t i - q t j‖) t := by
  have hr_pos : 0 < ‖q t i - q t j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr ((hsol.isCollisionFree ht).ne hij))
  have hb_ne : coordB (q t) i j ≠ 0 := by rw [coordB_eq_norm_sq]; exact pow_ne_zero 2 hr_pos.ne'
  refine ((hasDerivAt_coordB hsol ht i j).sqrt hb_ne |>.congr_of_eventuallyEq
    (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only; rw [coordB_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  · rw [coordB_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero]

/-- Along a Newtonian solution on an open preconnected set $I$, $r_{ij}$ is constant on $I$ iff
$g_{ij}(t) = 0$ for all $t \in I$ (`Unhinged8.tex:392`). -/
theorem hasConstantDistanceOn_iff_coordG_eq_zero {m : Fin n → ℝ} {q : ℝ → Fin n → E}
    {I : Set ℝ} (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hsol : IsNewtonianSolutionOn m q I) (i j : Fin n) :
    HasConstantDistanceOn q I i j ↔ ∀ t ∈ I, coordG (q t) (velCurve q t) i j = 0 := by
  rw [hasConstantDistanceOn_iff]
  refine ⟨fun hconst t ht ↦ ?_, fun hG s hs t ht ↦ ?_⟩
  · have hev : (fun s ↦ coordB (q s) i j) =ᶠ[nhds t] fun _ ↦ coordB (q t) i j := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      simp only [coordB_eq_norm_sq, hconst s hs t ht]
    linarith [(hasDerivAt_coordB hsol ht i j).unique
      ((hasDerivAt_const t (coordB (q t) i j)).congr_of_eventuallyEq hev)]
  · have hd0 : ∀ u ∈ I, HasDerivAt (fun w ↦ coordB (q w) i j) 0 u := fun u hu ↦ by
      simpa only [hG u hu, mul_zero] using hasDerivAt_coordB hsol hu i j
    have heq := hopen.is_const_of_deriv_eq_zero hconn
      (fun u hu ↦ (hd0 u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd0 u hu).deriv) hs ht
    simp only [coordB_eq_norm_sq] at heq
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt heq

private lemma hasDerivAt_mass_div_dist_cube {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) {a b : Fin n} (hab : a ≠ b) :
    HasDerivAt (fun s ↦ m a / ‖q s a - q s b‖ ^ 3)
      (-(3 * m a * coordG (q t) (velCurve q t) a b / ‖q t a - q t b‖ ^ 5)) t := by
  have hr_ne : ‖q t a - q t b‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hsol.isCollisionFree ht).ne hab))
  have hd : HasDerivAt (fun s ↦ m a / ‖q s a - q s b‖ ^ 3) _ t :=
    (hasDerivAt_const t (m a)).div ((hasDerivAt_dist hsol ht hab).pow 3) (pow_ne_zero 3 hr_ne)
  exact hd.congr_deriv (by field_simp [hr_ne]; ring)

/-- Entrywise time derivative $\dot{A} = \mathrm{albouyChencinerADot}(m, q, V)$
(`Unhinged8.tex:399`). -/
theorem hasDerivAt_albouyChencinerA {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (i j : Fin n) :
    HasDerivAt (fun s ↦ albouyChencinerA m (q s) i j)
      (albouyChencinerADot m (q t) (velCurve q t) i j) t := by
  by_cases hij : i = j
  · subst hij
    have hsum := HasDerivAt.fun_sum (u := Finset.univ.erase i) fun k hk ↦
      hasDerivAt_mass_div_dist_cube hsol ht (Finset.mem_erase.mp hk).1
    refine (hsum.neg.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)).congr_deriv ?_
    · rw [albouyChencinerA_apply_self]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by rw [norm_sub_rev])
    · rw [albouyChencinerADot_apply_self, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [neg_neg, coordG_comm (q t) (velCurve q t) k i, norm_sub_rev (q t k) (q t i)]
  · exact ((hasDerivAt_mass_div_dist_cube hsol ht hij).congr_of_eventuallyEq
      (.of_forall fun s ↦ albouyChencinerA_apply_ne m (q s) hij)).congr_deriv
      (albouyChencinerADot_apply_ne m (q t) (velCurve q t) hij).symm

private lemma hasDerivAt_matrix_mul {M N : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' N' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hM : ∀ a b, HasDerivAt (fun s ↦ M s a b) (M' a b) t)
    (hN : ∀ a b, HasDerivAt (fun s ↦ N s a b) (N' a b) t) (a b : Fin n) :
    HasDerivAt (fun s ↦ (M s * N s) a b) ((M' * N t + M t * N') a b) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hM a k).mul (hN k b)

private lemma hasDerivAt_symmRep_gramB {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ}
    (hsol : IsNewtonianSolutionOn m q I) {t : ℝ} (ht : t ∈ I) (a b : Fin n) :
    HasDerivAt (fun s ↦ symmRep (gramB (q s)) a b)
      (((2 : ℝ) • symmRep (gramG (q t) (velCurve q t))) a b) t := by
  refine (((hasDerivAt_coordB hsol ht a b).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
    (.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only; rw [symmRep_apply_eq_neg_half_eVec (gramB_isSymm (q s)), ← coordB_def]
  · simp only [Matrix.smul_apply, smul_eq_mul, symmRep_gramG_apply]; ring

/-- Second-derivative equation `\label{eq_Gddot}` (`Unhinged8.tex:396`): along any Newtonian
solution on an open set $I$, $\ddot{g}_{ij} = \mathrm{coordGDdotRHS}(m, q, V, i, j)$. -/
theorem hasDerivAt_deriv_coordG [NeZero n] {m : Fin n → ℝ} {q : ℝ → Fin n → E}
    {I : Set ℝ} (hopen : IsOpen I) (hsol : IsNewtonianSolutionOn m q I)
    {t : ℝ} (ht : t ∈ I) (i j : Fin n) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ coordG (q u) (velCurve q u) i j) s)
      (coordGDdotRHS m (q t) (velCurve q t) i j) t := by
  have hev : (fun s ↦ deriv (fun u ↦ coordG (q u) (velCurve q u) i j) s) =ᶠ[nhds t]
      fun s ↦ coordD (velCurve q s) i j + (1 / 2 : ℝ) * (eVec i j ⬝ᵥ
        (symmRep (gramB (q s)) * albouyChencinerA m (q s) +
          (albouyChencinerA m (q s))ᵀ * symmRep (gramB (q s))) *ᵥ eVec i j) := by
    filter_upwards [hopen.mem_nhds ht] with s hs using (hasDerivAt_coordG hsol hs i j).deriv
  have hBhat := hasDerivAt_symmRep_gramB hsol ht; have hA := hasDerivAt_albouyChencinerA hsol ht
  have hprod : ∀ a b, HasDerivAt
      (fun s ↦ (symmRep (gramB (q s)) * albouyChencinerA m (q s) +
        (albouyChencinerA m (q s))ᵀ * symmRep (gramB (q s))) a b)
      ((((2 : ℝ) • symmRep (gramG (q t) (velCurve q t)) * albouyChencinerA m (q t) +
          symmRep (gramB (q t)) * albouyChencinerADot m (q t) (velCurve q t)) +
        ((albouyChencinerADot m (q t) (velCurve q t))ᵀ * symmRep (gramB (q t)) +
          (albouyChencinerA m (q t))ᵀ * ((2 : ℝ) • symmRep (gramG (q t) (velCurve q t))))) a b)
      t := fun a b ↦ (hasDerivAt_matrix_mul hBhat hA a b).add
    (hasDerivAt_matrix_mul (fun x y ↦ hA y x) hBhat a b)
  refine (((hasDerivAt_coordD hsol ht i j).add
    ((hasDerivAt_dotProduct_mulVec hprod (eVec i j) (eVec i j)).const_mul
      (1 / 2 : ℝ))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [coordGDdotRHS_def]
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

/-- If $r_{ij}$ is constant along a Newtonian solution on an open set $I$, then both
$g_{ij}(t) = 0$ and $\ddot{g}_{ij}(t) = \mathrm{coordGDdotRHS}(m, q(t), V(t), i, j) = 0$ on $I$.
-/
theorem coordGDdotRHS_eq_zero_of_hasConstantDistanceOn [NeZero n] {m : Fin n → ℝ}
    {q : ℝ → Fin n → E} {I : Set ℝ} (hopen : IsOpen I) (hsol : IsNewtonianSolutionOn m q I)
    {i j : Fin n} (hconst : HasConstantDistanceOn q I i j) {t : ℝ} (ht : t ∈ I) :
    coordG (q t) (velCurve q t) i j = 0 ∧ coordGDdotRHS m (q t) (velCurve q t) i j = 0 := by
  rw [hasConstantDistanceOn_iff] at hconst
  have hG_zero : ∀ s ∈ I, coordG (q s) (velCurve q s) i j = 0 := fun s hs ↦ by
    have hev : (fun u ↦ coordB (q u) i j) =ᶠ[nhds s] fun _ ↦ coordB (q s) i j := by
      filter_upwards [hopen.mem_nhds hs] with u hu
      simp only [coordB_eq_norm_sq, hconst u hu s hs]
    linarith [(hasDerivAt_coordB hsol hs i j).unique
      ((hasDerivAt_const s (coordB (q s) i j)).congr_of_eventuallyEq hev)]
  refine ⟨hG_zero t ht, ?_⟩
  have hev2 : (fun s ↦ deriv (fun u ↦ coordG (q u) (velCurve q u) i j) s) =ᶠ[nhds t]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds ht] with s hs
    have hev : (fun u ↦ coordG (q u) (velCurve q u) i j) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hs] with u hu using hG_zero u hu
    exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  exact (hasDerivAt_deriv_coordG hopen hsol ht i j).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev2)

/-- A continuous real function on a preconnected set $J \subseteq \mathbb{R}$ taking values in the
root set of a nonzero polynomial $P \in \mathbb{R}[X]$ is constant on $J$. -/
theorem eq_of_isPreconnected_of_eval_eq_zero {J : Set ℝ} (hJ : IsPreconnected J)
    {f : ℝ → ℝ} (hf : ContinuousOn f J) {P : Polynomial ℝ} (hP : P ≠ 0)
    (hroot : ∀ t ∈ J, P.eval (f t) = 0) : ∀ s ∈ J, ∀ t ∈ J, f s = f t := by
  have hfin : (f '' J).Finite :=
    (Polynomial.finite_setOfPred_isRoot hP).subset fun _ ⟨t, ht, hy⟩ ↦ hy ▸ hroot t ht
  intro s hs t ht
  rcases lt_trichotomy (f s) (f t) with hlt | heq | hgt
  · exact False.elim <| (Set.Icc_infinite hlt) (hfin.subset (hJ.intermediate_value hs ht hf))
  · exact heq
  · exact False.elim <| (Set.Icc_infinite hgt) (hfin.subset (hJ.intermediate_value ht hs hf))

private lemma hasConstantDistanceOn_of_eval_fn_eq_zero {m : Fin n → ℝ} {q : ℝ → Fin n → E}
    {I : Set ℝ} (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hsol : IsNewtonianSolutionOn m q I) {i j : Fin n} {f : ℝ → ℝ} (hf_cont : ContinuousOn f I)
    (hf_inj : ∀ s ∈ I, ∀ t ∈ I, f s = f t → ‖q s i - q s j‖ = ‖q t i - q t j‖)
    {P : Polynomial ℝ} (hP : P ≠ 0)
    (hroot : ∀ t ∈ I, coordG (q t) (velCurve q t) i j ≠ 0 → P.eval (f t) = 0) :
    HasConstantDistanceOn q I i j := by
  rw [hasConstantDistanceOn_iff_coordG_eq_zero hopen hconn hsol i j]
  intro t₀ ht₀; by_contra hG0
  have hcontG : ContinuousAt (fun s ↦ coordG (q s) (velCurve q s) i j) t₀ := by
    simp only [coordG_eq_inner]
    exact (((hasDerivAt_pos_of_isNewtonianSolutionOn hsol ht₀ i).continuousAt.sub
      (hasDerivAt_pos_of_isNewtonianSolutionOn hsol ht₀ j).continuousAt).inner
      ((hasDerivAt_velCurve_of_isNewtonianSolutionOn hsol ht₀ i).continuousAt.sub
        (hasDerivAt_velCurve_of_isNewtonianSolutionOn hsol ht₀ j).continuousAt))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hopen.mem_nhds ht₀) (hcontG.eventually_ne hG0))
  have hJ : Set.Ioo (t₀ - ε) (t₀ + ε) = Metric.ball t₀ ε := (Real.ball_eq_Ioo t₀ ε).symm
  have hJsub : Set.Ioo (t₀ - ε) (t₀ + ε) ⊆ I := fun s hs ↦ (hball (hJ ▸ hs)).1
  have hfeq := eq_of_isPreconnected_of_eval_eq_zero isPreconnected_Ioo (hf_cont.mono hJsub) hP
    (fun s hs ↦ hroot s (hJsub hs) (hball (hJ ▸ hs)).2)
  have hconstJ : HasConstantDistanceOn q (Set.Ioo (t₀ - ε) (t₀ + ε)) i j :=
    hasConstantDistanceOn_iff.mpr fun s hs t ht ↦ hf_inj s (hJsub hs) t (hJsub ht) (hfeq s hs t ht)
  exact hG0 ((hasConstantDistanceOn_iff_coordG_eq_zero isOpen_Ioo isPreconnected_Ioo
    (hsol.mono hJsub) i j).mp hconstJ t₀ ⟨by linarith, by linarith⟩)

/-- Polynomial-root constancy criterion for $r_{ij}(t) = \|q_i(t) - q_j(t)\|$
(`Unhinged8.tex:426-429`) when $g_{ij}(t) \ne 0 \implies P(r_{ij}(t)) = 0$ on $I$. -/
theorem hasConstantDistanceOn_of_eval_dist_eq_zero {m : Fin n → ℝ} {q : ℝ → Fin n → E}
    {I : Set ℝ} (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hsol : IsNewtonianSolutionOn m q I) {i j : Fin n} {P : Polynomial ℝ} (hP : P ≠ 0)
    (hroot : ∀ t ∈ I, coordG (q t) (velCurve q t) i j ≠ 0 → P.eval ‖q t i - q t j‖ = 0) :
    HasConstantDistanceOn q I i j :=
  hasConstantDistanceOn_of_eval_fn_eq_zero hopen hconn hsol
    (fun _ ht ↦ ((hasDerivAt_pos_of_isNewtonianSolutionOn hsol ht i).continuousAt.sub
      (hasDerivAt_pos_of_isNewtonianSolutionOn hsol ht j).continuousAt).norm.continuousWithinAt)
    (fun _ _ _ _ h ↦ h) hP hroot

/-- Polynomial-root constancy criterion for $x(t) = \|q_i(t) - q_j(t)\|^{-1}$ (`Unhinged8.tex:500`)
when $i \ne j$ and $g_{ij}(t) \ne 0 \implies P(\|q_i(t) - q_j(t)\|^{-1}) = 0$ on $I$. -/
theorem hasConstantDistanceOn_of_eval_inv_dist_eq_zero {m : Fin n → ℝ} {q : ℝ → Fin n → E}
    {I : Set ℝ} (hopen : IsOpen I) (hconn : IsPreconnected I)
    (hsol : IsNewtonianSolutionOn m q I) {i j : Fin n} (hij : i ≠ j)
    {P : Polynomial ℝ} (hP : P ≠ 0)
    (hroot : ∀ t ∈ I, coordG (q t) (velCurve q t) i j ≠ 0 → P.eval (‖q t i - q t j‖⁻¹) = 0) :
    HasConstantDistanceOn q I i j :=
  hasConstantDistanceOn_of_eval_fn_eq_zero hopen hconn hsol
    (fun _ ht ↦ (((hasDerivAt_pos_of_isNewtonianSolutionOn hsol ht i).continuousAt.sub
      (hasDerivAt_pos_of_isNewtonianSolutionOn hsol ht j).continuousAt).norm.inv₀
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((hsol.isCollisionFree ht).ne hij)))
      |>.continuousWithinAt))
    (fun _ _ _ _ h ↦ inv_inj.mp h) hP hroot

end DistanceODEAndPolynomialConstancy

end Papers.arxiv_2407_17812
