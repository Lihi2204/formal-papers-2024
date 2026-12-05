module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Cubic-Regularized Subproblem and Convex Dual Formulation

Formalizes the cubic-regularized quadratic subproblem `(19)`, its convex dual
`(21)`, pointwise weak duality, the exact algebraic duality-gap identity `(20)`, resolvent
quadratic differentiation, the `w`-derivative and concavity of the
dual objective (Remark 6.2), convexity and nonemptiness of the dual domain (Corollary 6.3, part 1),
and errata counterexamples in Section 6 (`\label{sec:4}`, lines 1135–1255) of Yassine Nabou and Ion
Necoara, *Moving higher-order Taylor approximations method for smooth constrained minimization
problems* (`arXiv:2402.15022`, `ex_article_rev2.tex`).

## Main declarations

- Definitions: `euclidQuadForm`, `cubicModelTerm`, `cubicSubproblemFeasibleSet`,
  `cubicSubproblemL`, `cubicSubproblemG`, `cubicSubproblemH0`, `cubicSubproblemH`,
  `cubicSubproblemM`, `cubicPrimalLagrangian`, `cubicDualObj`, `cubicDualDomain`,
  `cubicPrimalPoint` (all in `Papers.arxiv_2402_15022`).
- Duality & concavity: `cubicPrimalLagrangian_eq_sum_cubicModelTerm`,
  `cubicSubproblemM_pos_of_mem_cubicDualDomain`, `cubic_conjugate_gap_identity`,
  `cubic_conjugate_le`, `cubic_conjugate_eq`, `cubic_weak_duality_pointwise`,
  `cubic_duality_gap_identity`, `exists_posDef_and_inv_bound_add_smul`,
  `hasDerivAt_neg_half_euclidQuadForm_inv`, `hasDerivAt_cubicDualObj_w`,
  `cubicDualDomain_nonempty`, `convex_cubicDualDomain`, `concaveOn_cubicDualObj`,
  `counterexample_cubic_dual_pos_M0_needed`.

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Section 6 (`\label{sec:4}`, lines 1135–1190): `euclidQuadForm`,
  `cubicModelTerm`, `cubicSubproblemFeasibleSet`, `cubicSubproblemL`, `cubicSubproblemG`,
  `cubicSubproblemH0`, `cubicSubproblemH`, `cubicSubproblemM`, `cubicPrimalLagrangian`,
  `cubicPrimalLagrangian_eq_sum_cubicModelTerm`, `cubicDualObj`, `cubicDualDomain`,
  `cubicPrimalPoint`.
- Theorem 6.1 (lines 1192–1237): `cubic_conjugate_gap_identity`,
  `cubic_conjugate_le`, `cubic_conjugate_eq`, `cubic_weak_duality_pointwise`,
  `cubic_duality_gap_identity`, `hasDerivAt_cubicDualObj_w`.
- Remark 6.2 (`\label{eq:d-sbp}`, lines 1240–1250): `concaveOn_cubicDualObj`.
- Corollary 6.3, part 1 (lines 1252–1255): `cubicDualDomain_nonempty`, `convex_cubicDualDomain`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 6.1 / Corollary 6.3:
`counterexample_cubic_dual_pos_M0_needed` shows `∃ i, M i > 0` permits `M̃(e_0) = 0` on `D`;
requiring `M 0 > 0` and `∀ i, M i ≥ 0` ensures `M̃(u) ≥ M 0 > 0` on `D` (see also
`counterexample_cubic_unattained_dual_max` in `CubicDualRecovery.lean`).
-/

public section

open Set Finset Matrix Filter
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2402_15022

/-! ### 1. Cubic Subproblem and Convex Dual Definitions -/

section CubicSubproblemDefs
variable {n m : ℕ}

/-- Euclidean quadratic form `v ↦ vᵀ A v` on `EuclideanSpace ℝ (Fin n)`. -/
def euclidQuadForm (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct v.ofLp (A.mulVec v.ofLp)
theorem euclidQuadForm_def (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    euclidQuadForm A v = dotProduct v.ofLp (A.mulVec v.ofLp) := by rfl
@[simp, grind =] theorem euclidQuadForm_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : euclidQuadForm A v = dotProduct v.ofLp (A.mulVec v.ofLp) := by
  rfl

/-- Cubic-regularized second-order model around `x_k` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def cubicModelTerm (f : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) (x_k x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f + ⟪g, x - x_k⟫ + (1 / 2 : ℝ) * euclidQuadForm A (x - x_k) + (M / 6) * ‖x - x_k‖ ^ 3
theorem cubicModelTerm_def (f : ℝ) (g : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (M : ℝ) (x_k x : EuclideanSpace ℝ (Fin n)) : cubicModelTerm f g A M x_k x =
      f + ⟪g, x - x_k⟫ + (1 / 2 : ℝ) * euclidQuadForm A (x - x_k) + (M / 6) * ‖x - x_k‖ ^ 3 := by
  rfl
@[simp, grind =] theorem cubicModelTerm_apply (f : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) (x_k x : EuclideanSpace ℝ (Fin n)) :
    cubicModelTerm f g A M x_k x = f + ⟪g, x - x_k⟫ +
      (1 / 2 : ℝ) * dotProduct (x - x_k).ofLp (A.mulVec (x - x_k).ofLp) +
      (M / 6) * ‖x - x_k‖ ^ 3 := by rfl

/-- Feasible set of the cubic-regularized constrained subproblem. -/
def cubicSubproblemFeasibleSet (f : Fin (m + 1) → ℝ)
    (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin (m + 1) → ℝ) (x_k : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j : Fin m, cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k x ≤ 0}
theorem cubicSubproblemFeasibleSet_def (f : Fin (m + 1) → ℝ)
    (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin (m + 1) → ℝ) (x_k : EuclideanSpace ℝ (Fin n)) :
    cubicSubproblemFeasibleSet f grad A M x_k =
      {x | ∀ j : Fin m, cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k x ≤ 0} :=
  by rfl
@[simp, grind =] theorem mem_cubicSubproblemFeasibleSet_iff {f : Fin (m + 1) → ℝ}
    {grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin (m + 1) → ℝ} {x_k x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cubicSubproblemFeasibleSet f grad A M x_k ↔
      ∀ j : Fin m, cubicModelTerm (f j.succ) (grad j.succ) (A j.succ) (M j.succ) x_k x ≤ 0 := by rfl

/-- Multiplier-weighted constant term `l(u) = ∑ i : Fin (m + 1), u i * f i`. -/
def cubicSubproblemL (f u : Fin (m + 1) → ℝ) : ℝ := ∑ i, u i * f i
theorem cubicSubproblemL_def (f u : Fin (m + 1) → ℝ) : cubicSubproblemL f u = ∑ i, u i * f i := by
  rfl
@[simp, grind =] theorem cubicSubproblemL_apply (f u : Fin (m + 1) → ℝ) :
    cubicSubproblemL f u = ∑ i, u i * f i := by rfl

/-- Multiplier-weighted gradient `g(u) = ∑ i : Fin (m + 1), u i • grad i`. -/
def cubicSubproblemG (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin (m + 1) → ℝ) : EuclideanSpace ℝ (Fin n) := ∑ i, u i • grad i
theorem cubicSubproblemG_def (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin (m + 1) → ℝ) : cubicSubproblemG grad u = ∑ i, u i • grad i := by rfl
@[simp, grind =] theorem cubicSubproblemG_apply (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin (m + 1) → ℝ) : cubicSubproblemG grad u = ∑ i, u i • grad i := by rfl

/-- Multiplier-weighted Hessian matrix `H₀(u) = ∑ i : Fin (m + 1), u i • A i`. -/
def cubicSubproblemH0 (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (u : Fin (m + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ := ∑ i, u i • A i
theorem cubicSubproblemH0_def (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (u : Fin (m + 1) → ℝ) : cubicSubproblemH0 A u = ∑ i, u i • A i := by rfl
@[simp, grind =] theorem cubicSubproblemH0_eq (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (u : Fin (m + 1) → ℝ) : cubicSubproblemH0 A u = ∑ i, u i • A i := by rfl

/-- Shift-regularized weighted Hessian matrix `H(u, w) = H₀(u) + (w / 2) • 1`. -/
noncomputable def cubicSubproblemH (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (u : Fin (m + 1) → ℝ) (w : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  cubicSubproblemH0 A u + (w / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
theorem cubicSubproblemH_def (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (u : Fin (m + 1) → ℝ) (w : ℝ) :
    cubicSubproblemH A u w = cubicSubproblemH0 A u + (w / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl
@[simp, grind =] theorem cubicSubproblemH_eq (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (u : Fin (m + 1) → ℝ) (w : ℝ) :
    cubicSubproblemH A u w = (∑ i, u i • A i) + (w / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Multiplier-weighted cubic regularization parameter `M̃(u) = ∑ i : Fin (m + 1), u i * M i`. -/
def cubicSubproblemM (M u : Fin (m + 1) → ℝ) : ℝ := ∑ i, u i * M i
theorem cubicSubproblemM_def (M u : Fin (m + 1) → ℝ) : cubicSubproblemM M u = ∑ i, u i * M i := by
  rfl
@[simp, grind =] theorem cubicSubproblemM_apply (M u : Fin (m + 1) → ℝ) :
    cubicSubproblemM M u = ∑ i, u i * M i := by rfl

/-- Primal Lagrangian `θ(x, u)` of the cubic-regularized subproblem. -/
noncomputable def cubicPrimalLagrangian (f : Fin (m + 1) → ℝ)
    (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin (m + 1) → ℝ) (x_k x : EuclideanSpace ℝ (Fin n)) (u : Fin (m + 1) → ℝ) : ℝ :=
  cubicSubproblemL f u + ⟪cubicSubproblemG grad u, x - x_k⟫ +
    (1 / 2 : ℝ) * euclidQuadForm (cubicSubproblemH0 A u) (x - x_k) +
    (cubicSubproblemM M u / 6) * ‖x - x_k‖ ^ 3
theorem cubicPrimalLagrangian_def (f : Fin (m + 1) → ℝ)
    (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin (m + 1) → ℝ) (x_k x : EuclideanSpace ℝ (Fin n)) (u : Fin (m + 1) → ℝ) :
    cubicPrimalLagrangian f grad A M x_k x u =
      cubicSubproblemL f u + ⟪cubicSubproblemG grad u, x - x_k⟫ +
        (1 / 2 : ℝ) * euclidQuadForm (cubicSubproblemH0 A u) (x - x_k) +
        (cubicSubproblemM M u / 6) * ‖x - x_k‖ ^ 3 := by rfl
@[simp, grind =] theorem cubicPrimalLagrangian_apply (f : Fin (m + 1) → ℝ)
    (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin (m + 1) → ℝ) (x_k x : EuclideanSpace ℝ (Fin n)) (u : Fin (m + 1) → ℝ) :
    cubicPrimalLagrangian f grad A M x_k x u =
      (∑ i, u i * f i) + ⟪∑ i, u i • grad i, x - x_k⟫ +
        (1 / 2 : ℝ) * dotProduct (x - x_k).ofLp ((∑ i, u i • A i).mulVec (x - x_k).ofLp) +
        ((∑ i, u i * M i) / 6) * ‖x - x_k‖ ^ 3 := by rfl

/-- Dual objective `β(u, w) = l(u) - (1 / 2) * g(u)ᵀ H(u, w)⁻¹ g(u) - w ^ 3 / (12 * M̃(u) ^ 2)`. -/
noncomputable def cubicDualObj (f : Fin (m + 1) → ℝ)
    (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ) (w : ℝ) : ℝ :=
  cubicSubproblemL f u -
    (1 / 2 : ℝ) * euclidQuadForm (cubicSubproblemH A u w)⁻¹ (cubicSubproblemG grad u) -
    w ^ 3 / (12 * (cubicSubproblemM M u) ^ 2)
theorem cubicDualObj_def (f : Fin (m + 1) → ℝ)
    (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ) (w : ℝ) :
    cubicDualObj f grad A M u w = cubicSubproblemL f u -
      (1 / 2 : ℝ) * euclidQuadForm (cubicSubproblemH A u w)⁻¹ (cubicSubproblemG grad u) -
      w ^ 3 / (12 * (cubicSubproblemM M u) ^ 2) := by rfl
@[simp, grind =] theorem cubicDualObj_apply (f : Fin (m + 1) → ℝ)
    (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin (m + 1) → ℝ) (u : Fin (m + 1) → ℝ) (w : ℝ) :
    cubicDualObj f grad A M u w = (∑ i, u i * f i) -
      (1 / 2 : ℝ) * dotProduct (∑ i, u i • grad i).ofLp
        (((∑ i, u i • A i) + (w / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.mulVec
          (∑ i, u i • grad i).ofLp) -
      w ^ 3 / (12 * (∑ i, u i * M i) ^ 2) := by rfl

/-- Positive-definite dual domain `{(u, w) | u ≥ 0 ∧ w ≥ 0 ∧ u 0 = 1 ∧ H(u, w).PosDef}`. -/
def cubicDualDomain (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    Set ((Fin (m + 1) → ℝ) × ℝ) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2 ∧ p.1 0 = 1 ∧ (cubicSubproblemH A p.1 p.2).PosDef}
theorem cubicDualDomain_def (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) : cubicDualDomain A =
    {p | (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2 ∧ p.1 0 = 1 ∧ (cubicSubproblemH A p.1 p.2).PosDef} := by rfl
@[simp, grind =] theorem mem_cubicDualDomain_iff {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {p : (Fin (m + 1) → ℝ) × ℝ} : p ∈ cubicDualDomain A ↔
      (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2 ∧ p.1 0 = 1 ∧ (cubicSubproblemH A p.1 p.2).PosDef := by rfl

/-- Primal recovery map `x(u, w) = x_k - H(u, w)⁻¹ g(u)`. -/
noncomputable def cubicPrimalPoint (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (x_k : EuclideanSpace ℝ (Fin n))
    (u : Fin (m + 1) → ℝ) (w : ℝ) : EuclideanSpace ℝ (Fin n) :=
  x_k - (WithLp.toLp 2 ((cubicSubproblemH A u w)⁻¹.mulVec (cubicSubproblemG grad u).ofLp))
theorem cubicPrimalPoint_def (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (x_k : EuclideanSpace ℝ (Fin n))
    (u : Fin (m + 1) → ℝ) (w : ℝ) : cubicPrimalPoint grad A x_k u w =
      x_k - (WithLp.toLp 2 ((cubicSubproblemH A u w)⁻¹.mulVec (cubicSubproblemG grad u).ofLp)) := by
  rfl
@[simp, grind =] theorem cubicPrimalPoint_apply (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (x_k : EuclideanSpace ℝ (Fin n))
    (u : Fin (m + 1) → ℝ) (w : ℝ) : cubicPrimalPoint grad A x_k u w =
      x_k - WithLp.toLp 2 (((∑ i, u i • A i) + (w / 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.mulVec
        (∑ i, u i • grad i).ofLp) := by rfl

/-- Decomposition of `cubicPrimalLagrangian` as the multiplier-weighted sum of `cubicModelTerm`. -/
theorem cubicPrimalLagrangian_eq_sum_cubicModelTerm (f : Fin (m + 1) → ℝ)
    (grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)) (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin (m + 1) → ℝ) (x_k x : EuclideanSpace ℝ (Fin n)) (u : Fin (m + 1) → ℝ) :
    cubicPrimalLagrangian f grad A M x_k x u =
      ∑ i : Fin (m + 1), u i * cubicModelTerm (f i) (grad i) (A i) (M i) x_k x := by
  set d := x - x_k
  have hg : ⟪cubicSubproblemG grad u, d⟫ = ∑ i, u i * ⟪grad i, d⟫ := by
    rw [cubicSubproblemG_def, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
  have hH : euclidQuadForm (cubicSubproblemH0 A u) d = ∑ i, u i * euclidQuadForm (A i) d := by
    simp only [cubicSubproblemH0_def, euclidQuadForm_def, dotProduct, Matrix.mulVec,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ r, d.ofLp r * ∑ s, (∑ i, u i * A i r s) * d.ofLp s
        = ∑ r, ∑ i, u i * (d.ofLp r * ∑ s, A i r s * d.ofLp s) := Finset.sum_congr rfl fun r _ ↦ by
          have h1 : (∑ s, (∑ i, u i * A i r s) * d.ofLp s) = ∑ i, u i * ∑ s, A i r s * d.ofLp s :=
            by simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
          rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, u i * ∑ r, d.ofLp r * ∑ s, A i r s * d.ofLp s := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [cubicPrimalLagrangian_def, hg, hH, cubicSubproblemL_def, cubicSubproblemM_def,
    Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  simp only [cubicModelTerm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Positivity `0 < cubicSubproblemM M u` on `cubicDualDomain A` when `0 < M 0` and `M ≥ 0`. -/
theorem cubicSubproblemM_pos_of_mem_cubicDualDomain
    {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ} {M : Fin (m + 1) → ℝ} (hM0 : 0 < M 0)
    (hM : ∀ i, 0 ≤ M i) {u : Fin (m + 1) → ℝ} {w : ℝ} (hD : (u, w) ∈ cubicDualDomain A) :
    0 < cubicSubproblemM M u := by
  simp only [mem_cubicDualDomain_iff] at hD; rw [cubicSubproblemM_def]
  have hle := Finset.single_le_sum (fun i _ ↦ mul_nonneg (hD.1 i) (hM i)) (Finset.mem_univ 0)
  rw [hD.2.2.1, one_mul] at hle; exact hM0.trans_le hle

end CubicSubproblemDefs

/-! ### 2. Weak Duality, Duality-Gap Identity, Concavity, and Dual Domain Geometry -/

section CubicDualityTheorems
variable {n m : ℕ}

private lemma isUnit_det_of_posDef {H : Matrix (Fin n) (Fin n) ℝ} (hpos : H.PosDef) :
    IsUnit H.det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_ne, hHv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (hpos.mulVec_injective (by rw [hHv, Matrix.mulVec_zero]))
private lemma transpose_eq_of_isHermitian {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) :
    Hᵀ = H := by ext i j; simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH i) j
private lemma isHermitian_smul_real {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (c : ℝ) :
    (c • H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.eq]
private lemma posDef_one_real : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩
  rw [Matrix.one_mulVec]; simp only [star_trivial, dotProduct]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
private lemma posDef_smul_real {H : Matrix (Fin n) (Fin n) ℝ} (hpos : H.PosDef) {c : ℝ}
    (hc : 0 < c) : (c • H).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hpos ⊢
  refine ⟨isHermitian_smul_real hpos.1 c, fun v hv ↦ ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_pos hc (hpos.2 hv)
private lemma posDef_add_real {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (A + B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA hB ⊢
  refine ⟨hA.1.add hB.1, fun v hv ↦ ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]; exact add_pos (hA.2 hv) (hB.2 hv)
private lemma euclidQuadForm_one (v : EuclideanSpace ℝ (Fin n)) :
    euclidQuadForm (1 : Matrix (Fin n) (Fin n) ℝ) v = ‖v‖ ^ 2 := by
  rw [euclidQuadForm_def, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq]
  exact Finset.sum_congr rfl fun i _ ↦ (abs_mul_abs_self (v.ofLp i)).symm
private lemma euclidQuadForm_add (A B : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    euclidQuadForm (A + B) v = euclidQuadForm A v + euclidQuadForm B v := by
  simp only [euclidQuadForm_def, Matrix.add_mulVec, dotProduct_add]
private lemma euclidQuadForm_smul (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : euclidQuadForm (c • A) v = c * euclidQuadForm A v := by
  simp only [euclidQuadForm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
private lemma inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ = dotProduct u.ofLp v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

private lemma abs_euclidQuadForm_le_sum_abs (B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    |euclidQuadForm B v| ≤ (∑ i : Fin n, ∑ j : Fin n, |B i j|) * ‖v‖ ^ 2 := by
  rw [euclidQuadForm_def, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, show |v.ofLp i| * (|B i j| * |v.ofLp j|) = |B i j| * (|v.ofLp i| * |v.ofLp j|)
    by ring]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi : |v.ofLp i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hj : |v.ofLp j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  nlinarith [abs_nonneg (v.ofLp i), abs_nonneg (v.ofLp j)]

private lemma quad_neg_inv_eq {H : Matrix (Fin n) (Fin n) ℝ} (hpos : H.PosDef)
    (g : EuclideanSpace ℝ (Fin n)) :
    let d : EuclideanSpace ℝ (Fin n) := -WithLp.toLp 2 (H⁻¹.mulVec g.ofLp)
    H.mulVec d.ofLp = -g.ofLp ∧ ⟪g, d⟫ = -euclidQuadForm H⁻¹ g ∧
      euclidQuadForm H d = euclidQuadForm H⁻¹ g := by
  intro d
  have hHd : H.mulVec d.ofLp = -g.ofLp := by
    simp only [d, WithLp.ofLp_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv H (isUnit_det_of_posDef hpos), Matrix.one_mulVec]
  refine ⟨hHd, by rw [inner_eq_dotProduct]; simp [d], ?_⟩
  rw [euclidQuadForm_def, hHd]; simp [d, dotProduct_comm]

private lemma quad_min_bound {H : Matrix (Fin n) (Fin n) ℝ} (hpos : H.PosDef)
    (g d : EuclideanSpace ℝ (Fin n)) :
    -(1 / 2 : ℝ) * euclidQuadForm H⁻¹ g ≤ ⟪g, d⟫ + (1 / 2 : ℝ) * euclidQuadForm H d := by
  set dStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (H⁻¹.mulVec g.ofLp)
  have hHdStar : H.mulVec dStar.ofLp = g.ofLp := by
    simp only [dStar, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv H (isUnit_det_of_posDef hpos), Matrix.one_mulVec]
  have hnn : 0 ≤ euclidQuadForm H (d + dStar) := by
    rw [euclidQuadForm_def]
    simpa [star_trivial] using hpos.posSemidef.dotProduct_mulVec_nonneg (d + dStar).ofLp
  have hsym : dotProduct dStar.ofLp (H.mulVec d.ofLp) = dotProduct d.ofLp (H.mulVec dStar.ofLp) :=
    by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        transpose_eq_of_isHermitian hpos.isHermitian, dotProduct_comm]
  have hexp : euclidQuadForm H (d + dStar) =
      euclidQuadForm H d + 2 * ⟪g, d⟫ + euclidQuadForm H⁻¹ g := by
    simp only [euclidQuadForm_def]
    rw [show (d + dStar).ofLp = d.ofLp + dStar.ofLp from rfl, Matrix.mulVec_add, dotProduct_add,
      add_dotProduct, add_dotProduct, hsym, hHdStar, inner_eq_dotProduct]
    simp only [dStar, dotProduct_comm]; ring
  linarith

private lemma cubicSubproblemH_linear_comb (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (a b : ℝ) (u₁ u₂ : Fin (m + 1) → ℝ) (w₁ w₂ : ℝ) :
    cubicSubproblemH A (a • u₁ + b • u₂) (a * w₁ + b * w₂) =
      a • cubicSubproblemH A u₁ w₁ + b • cubicSubproblemH A u₂ w₂ := by
  ext r s
  simp only [cubicSubproblemH_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ k, (a * u₁ k + b * u₂ k) * A k r s =
      a * (∑ k, u₁ k * A k r s) + b * (∑ k, u₂ k * A k r s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

/-- Exact algebraic cubic conjugate gap identity for `Mtilde > 0`. -/
theorem cubic_conjugate_gap_identity {Mtilde r w : ℝ} (hM : 0 < Mtilde) :
    (Mtilde / 6) * r ^ 3 - ((w / 4) * r ^ 2 - w ^ 3 / (12 * Mtilde ^ 2)) =
      (Mtilde / 12) * (w / Mtilde + 2 * r) * (r - w / Mtilde) ^ 2 := by
  have hM0 : Mtilde ≠ 0 := hM.ne'; field_simp [hM0]; ring

/-- Nonnegativity of the cubic conjugate gap when `Mtilde > 0`, `r ≥ 0`, and `w ≥ 0`. -/
theorem cubic_conjugate_le {Mtilde r w : ℝ} (hM : 0 < Mtilde) (hr : 0 ≤ r) (hw : 0 ≤ w) :
    (w / 4) * r ^ 2 - w ^ 3 / (12 * Mtilde ^ 2) ≤ (Mtilde / 6) * r ^ 3 := by
  linarith [cubic_conjugate_gap_identity (Mtilde := Mtilde) (r := r) (w := w) hM,
    show 0 ≤ (Mtilde / 12) * (w / Mtilde + 2 * r) * (r - w / Mtilde) ^ 2 by positivity]

/-- Equality in the cubic conjugate inequality at `w = Mtilde * r`. -/
theorem cubic_conjugate_eq {Mtilde r : ℝ} (hM : 0 < Mtilde) :
    (Mtilde * r / 4) * r ^ 2 - (Mtilde * r) ^ 3 / (12 * Mtilde ^ 2) = (Mtilde / 6) * r ^ 3 := by
  have hM0 : Mtilde ≠ 0 := hM.ne'; field_simp [hM0]; ring

/-- Pointwise weak duality `cubicDualObj ≤ cubicPrimalLagrangian` on `cubicDualDomain A`. -/
theorem cubic_weak_duality_pointwise {f : Fin (m + 1) → ℝ}
    {grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin (m + 1) → ℝ} {x_k : EuclideanSpace ℝ (Fin n)} {u : Fin (m + 1) → ℝ} {w : ℝ}
    (hD : (u, w) ∈ cubicDualDomain A) (hM : 0 < cubicSubproblemM M u)
    (x : EuclideanSpace ℝ (Fin n)) :
    cubicDualObj f grad A M u w ≤ cubicPrimalLagrangian f grad A M x_k x u := by
  simp only [mem_cubicDualDomain_iff] at hD
  have hH_split : euclidQuadForm (cubicSubproblemH A u w) (x - x_k) =
      euclidQuadForm (cubicSubproblemH0 A u) (x - x_k) + (w / 2) * ‖x - x_k‖ ^ 2 := by
    rw [cubicSubproblemH_def, euclidQuadForm_add, euclidQuadForm_smul, euclidQuadForm_one]
  rw [cubicDualObj_def, cubicPrimalLagrangian_def]
  linarith [quad_min_bound hD.2.2.2 (cubicSubproblemG grad u) (x - x_k),
    cubic_conjugate_le hM (norm_nonneg (x - x_k)) hD.2.1]

/-- Exact algebraic duality-gap identity at `x = cubicPrimalPoint grad A x_k u w`. -/
theorem cubic_duality_gap_identity {f : Fin (m + 1) → ℝ}
    {grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin (m + 1) → ℝ} {x_k : EuclideanSpace ℝ (Fin n)} {u : Fin (m + 1) → ℝ} {w : ℝ}
    (hD : (u, w) ∈ cubicDualDomain A) (hM : 0 < cubicSubproblemM M u) :
    let x := cubicPrimalPoint grad A x_k u w
    let r := ‖x - x_k‖
    0 ≤ cubicPrimalLagrangian f grad A M x_k x u - cubicDualObj f grad A M u w ∧
    cubicPrimalLagrangian f grad A M x_k x u - cubicDualObj f grad A M u w =
      (cubicSubproblemM M u / 12) * (w / cubicSubproblemM M u + 2 * r) *
        (r - w / cubicSubproblemM M u) ^ 2 := by
  intro x r; simp only [mem_cubicDualDomain_iff] at hD
  obtain ⟨_, hinner_g, hquad_H⟩ := quad_neg_inv_eq hD.2.2.2 (cubicSubproblemG grad u)
  have hdx : x - x_k = -WithLp.toLp 2 ((cubicSubproblemH A u w)⁻¹.mulVec
      (cubicSubproblemG grad u).ofLp) := by simp [x]
  rw [← hdx] at hinner_g hquad_H
  have hsplit : euclidQuadForm (cubicSubproblemH A u w) (x - x_k) =
      euclidQuadForm (cubicSubproblemH0 A u) (x - x_k) + (w / 2) * r ^ 2 := by
    dsimp only [r]; rw [cubicSubproblemH_def, euclidQuadForm_add, euclidQuadForm_smul,
      euclidQuadForm_one]
  have heq : cubicPrimalLagrangian f grad A M x_k x u - cubicDualObj f grad A M u w =
      (cubicSubproblemM M u / 12) * (w / cubicSubproblemM M u + 2 * r) *
        (r - w / cubicSubproblemM M u) ^ 2 := by
    rw [cubicPrimalLagrangian_def, cubicDualObj_def]
    linarith [cubic_conjugate_gap_identity (Mtilde := cubicSubproblemM M u) (r := r) (w := w) hM]
  refine ⟨?_, heq⟩
  rw [heq]; have hr : 0 ≤ r := norm_nonneg _; have hw : 0 ≤ w := hD.2.1; positivity

/-- Openness of positive definiteness and uniform operator-norm bound on `(H₀ + t • B)⁻¹` for small
symmetric perturbations `t • B` of a positive-definite real matrix `H₀`. -/
theorem exists_posDef_and_inv_bound_add_smul {H₀ B : Matrix (Fin n) (Fin n) ℝ} (hH₀ : H₀.PosDef)
    (hB : B.IsHermitian) : ∃ (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ t : ℝ, |t| < δ → (H₀ + t • B).PosDef ∧
      ∀ y : EuclideanSpace ℝ (Fin n),
        ‖WithLp.toLp 2 ((H₀ + t • B)⁻¹.mulVec y.ofLp)‖ ≤ K * ‖y‖ := by
  by_cases hn : n = 0
  · subst hn; refine ⟨1, 0, zero_lt_one, le_rfl, fun t _ ↦ ⟨?_, fun y ↦ ?_⟩⟩
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      exact ⟨by ext i; exact Fin.elim0 i, fun v hv ↦ absurd (Subsingleton.elim v 0) hv⟩
    · rw [Subsingleton.elim (WithLp.toLp 2 ((H₀ + t • B)⁻¹.mulVec y.ofLp)) 0, norm_zero, zero_mul]
  · have hsph_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
      ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, by simp⟩
    have hcont_q : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ euclidQuadForm H₀ v) := by
      simp only [euclidQuadForm_def, dotProduct, Matrix.mulVec]
      exact continuous_finsetSum _ fun i _ ↦ (EuclideanSpace.proj i).continuous.mul
        (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (EuclideanSpace.proj j).continuous)
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      (isCompact_sphere 0 1).exists_isMinOn hsph_ne hcont_q.continuousOn
    let lam : ℝ := euclidQuadForm H₀ v₀
    have hv₀_ne : v₀.ofLp ≠ 0 := fun h0 ↦ by
      have hv0 : v₀ = 0 := by ext i; exact congr_fun h0 i
      rw [Metric.mem_sphere, dist_zero_right, hv0, norm_zero] at hv₀_mem; norm_num at hv₀_mem
    have hlam_pos : 0 < lam := by
      dsimp only [lam]; rw [euclidQuadForm_def]
      simpa [star_trivial] using hH₀.dotProduct_mulVec_pos hv₀_ne
    have hH₀_lb : ∀ v : EuclideanSpace ℝ (Fin n), lam * ‖v‖ ^ 2 ≤ euclidQuadForm H₀ v := fun v ↦ by
      by_cases hv : v = 0
      · subst hv; simp
      · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have huE_mem : (‖v‖⁻¹) • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
        have hqu : lam ≤ (‖v‖ ^ 2)⁻¹ * euclidQuadForm H₀ v := (hv₀_min huE_mem).trans_eq (by
          simp only [euclidQuadForm_def, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
            smul_dotProduct, smul_eq_mul]; field_simp [hnorm_pos.ne'])
        have hsq_pos : 0 < ‖v‖ ^ 2 := pow_pos hnorm_pos 2
        have := mul_le_mul_of_nonneg_left hqu hsq_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul, mul_comm] at this
    let B_norm : ℝ := ∑ r : Fin n, ∑ s : Fin n, |B r s|
    have hB_nn : 0 ≤ B_norm := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let δ : ℝ := lam / (2 * (B_norm + 1)); let K : ℝ := 2 / lam
    refine ⟨δ, K, div_pos hlam_pos (by positivity), div_nonneg zero_le_two hlam_pos.le,
      fun t ht ↦ ?_⟩
    have ht_mul : |t| * B_norm ≤ lam / 2 := by
      nlinarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (B_norm + 1))).mp ht, abs_nonneg t]
    have hpert_lb : ∀ v : EuclideanSpace ℝ (Fin n),
        (lam / 2) * ‖v‖ ^ 2 ≤ euclidQuadForm (H₀ + t • B) v := fun v ↦ by
      have habs : |t * euclidQuadForm B v| ≤ (lam / 2) * ‖v‖ ^ 2 := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_euclidQuadForm_le_sum_abs B v)
          (abs_nonneg t)).trans (by nlinarith [sq_nonneg ‖v‖])
      rw [euclidQuadForm_add, euclidQuadForm_smul]; linarith [hH₀_lb v, (abs_le.mp habs).1]
    have hpos_t : (H₀ + t • B).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hH₀.isHermitian.add (isHermitian_smul_real hB t), fun v hv ↦ ?_⟩
      let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
      have hvE_ne : vE ≠ 0 := fun h0 ↦ hv (by ext i; exact congr_fun (congrArg WithLp.ofLp h0) i)
      have hsq_pos : 0 < ‖vE‖ ^ 2 := pow_pos (norm_pos_iff.mpr hvE_ne) 2
      have hlb := hpert_lb vE; simp only [euclidQuadForm_def, vE] at hlb
      simp only [star_trivial]; nlinarith
    refine ⟨hpos_t, fun y ↦ ?_⟩
    set wE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((H₀ + t • B)⁻¹.mulVec y.ofLp)
    have hq_eq : euclidQuadForm (H₀ + t • B) wE = ⟪wE, y⟫ := by
      rw [euclidQuadForm_def, show (H₀ + t • B).mulVec wE.ofLp = y.ofLp by
        simp [wE, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef hpos_t)],
        inner_eq_dotProduct]
    have hcs : (lam / 2) * ‖wE‖ ^ 2 ≤ ‖wE‖ * ‖y‖ :=
      (hpert_lb wE).trans (hq_eq.le.trans (real_inner_le_norm wE y))
    by_cases hw0 : ‖wE‖ = 0
    · rw [hw0]; positivity
    · have hw_pos : 0 < ‖wE‖ := lt_of_le_of_ne (norm_nonneg wE) (Ne.symm hw0)
      rw [show ‖wE‖ = K * ((lam / 2) * ‖wE‖) by dsimp [K]; field_simp [hlam_pos.ne']]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (div_nonneg zero_le_two hlam_pos.le)

/-- Directional derivative of `t ↦ -(1 / 2) * (g₀ + t • g₁)ᵀ (H₀ + t • B)⁻¹ (g₀ + t • g₁)` at `0`.
-/
theorem hasDerivAt_neg_half_euclidQuadForm_inv {H₀ B : Matrix (Fin n) (Fin n) ℝ} (hH₀ : H₀.PosDef)
    (hB : B.IsHermitian) (g₀ g₁ : EuclideanSpace ℝ (Fin n)) :
    let d : EuclideanSpace ℝ (Fin n) := -WithLp.toLp 2 (H₀⁻¹.mulVec g₀.ofLp)
    HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * euclidQuadForm (H₀ + t • B)⁻¹ (g₀ + t • g₁))
      (⟪g₁, d⟫ + (1 / 2 : ℝ) * euclidQuadForm B d) 0 := by
  intro d; obtain ⟨δ, K, hδ_pos, _, hpert⟩ := exists_posDef_and_inv_bound_add_smul hH₀ hB
  let q : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * euclidQuadForm (H₀ + t • B)⁻¹ (g₀ + t • g₁)
  let D_q : ℝ := ⟪g₁, d⟫ + (1 / 2 : ℝ) * euclidQuadForm B d
  obtain ⟨hH₀d, hg0_d, hqH₀_d⟩ := quad_neg_inv_eq hH₀ g₀
  have hq0_eq : q 0 = ⟪g₀, d⟫ + (1 / 2 : ℝ) * euclidQuadForm H₀ d := by
    dsimp only [q]; simp only [zero_smul, add_zero]; linarith
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (B.mulVec d.ofLp) + g₁
  have hrem : ∀ t : ℝ, |t| < δ → q t - q 0 - t * D_q =
      -(1 / 2 : ℝ) * (t ^ 2 * ⟪WithLp.toLp 2 ((H₀ + t • B)⁻¹.mulVec z.ofLp), z⟫) := by
    intro t ht; obtain ⟨hHt_pos, _⟩ := hpert t ht
    set H_t := H₀ + t • B; set g_t := g₀ + t • g₁
    let d_t : EuclideanSpace ℝ (Fin n) := -WithLp.toLp 2 (H_t⁻¹.mulVec g_t.ofLp)
    obtain ⟨hHt_dt, hgt_dt, hqHt_dt⟩ := quad_neg_inv_eq hHt_pos g_t
    have hqt_eq : q t = ⟪g_t, d_t⟫ + (1 / 2 : ℝ) * euclidQuadForm H_t d_t := by
      dsimp only [q]; linarith
    let Δ : EuclideanSpace ℝ (Fin n) := d - d_t
    have hsym_cross : dotProduct Δ.ofLp (H_t.mulVec d_t.ofLp) =
        dotProduct d_t.ofLp (H_t.mulVec Δ.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        transpose_eq_of_isHermitian hHt_pos.isHermitian, dotProduct_comm]
    have hsquare : ⟪g_t, d⟫ + (1 / 2 : ℝ) * euclidQuadForm H_t d =
        q t + (1 / 2 : ℝ) * euclidQuadForm H_t Δ := by
      conv_lhs => rw [show d = d_t + Δ by simp [Δ]]
      rw [inner_add_right, hqt_eq]
      have hquad_exp : euclidQuadForm H_t (d_t + Δ) =
          euclidQuadForm H_t d_t + 2 * dotProduct Δ.ofLp (H_t.mulVec d_t.ofLp) +
            euclidQuadForm H_t Δ := by
        simp only [euclidQuadForm_def]
        rw [show (d_t + Δ).ofLp = d_t.ofLp + Δ.ofLp from rfl, Matrix.mulVec_add, dotProduct_add,
          add_dotProduct, add_dotProduct, hsym_cross]; ring
      rw [hquad_exp, show dotProduct Δ.ofLp (H_t.mulVec d_t.ofLp) = -⟪g_t, Δ⟫ by
        rw [hHt_dt, dotProduct_neg, inner_eq_dotProduct, dotProduct_comm]]; ring
    have hlin_lhs : ⟪g_t, d⟫ + (1 / 2 : ℝ) * euclidQuadForm H_t d = q 0 + t * D_q := by
      simp only [H_t, g_t, inner_add_left, real_inner_smul_left, euclidQuadForm_add,
        euclidQuadForm_smul]; rw [hq0_eq]; dsimp only [D_q]; ring
    have hHt_Δ : H_t.mulVec Δ.ofLp = t • z.ofLp := by
      have hH₀d' : H₀.mulVec d.ofLp = -g₀.ofLp := hH₀d
      rw [show Δ.ofLp = d.ofLp - d_t.ofLp from rfl, Matrix.mulVec_sub, hHt_dt]
      simp only [H_t, Matrix.add_mulVec, Matrix.smul_mulVec, hH₀d']
      ext r; simp only [g_t, z, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]; ring
    have hΔ_eq : Δ.ofLp = t • (H_t⁻¹.mulVec z.ofLp) := by
      calc Δ.ofLp = (H_t⁻¹ * H_t).mulVec Δ.ofLp := by
            rw [Matrix.nonsing_inv_mul H_t (isUnit_det_of_posDef hHt_pos), Matrix.one_mulVec]
        _ = t • (H_t⁻¹.mulVec z.ofLp) := by rw [← Matrix.mulVec_mulVec, hHt_Δ, Matrix.mulVec_smul]
    have hquad_Δ : euclidQuadForm H_t Δ =
        t ^ 2 * ⟪WithLp.toLp 2 (H_t⁻¹.mulVec z.ofLp), z⟫ := by
      rw [euclidQuadForm_def, hHt_Δ, hΔ_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, inner_eq_dotProduct]; ring
    linarith
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff,
    tendsto_zero_iff_norm_tendsto_zero]
  let bound_fn : ℝ → ℝ := fun t ↦ ((1 / 2 : ℝ) * K * ‖z‖ ^ 2) * |t|
  have hbound_ev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ‖t⁻¹ • (q (0 + t) - q 0) - D_q‖ ≤ bound_fn t := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos),
      self_mem_nhdsWithin] with t ht (ht_ne : t ≠ 0)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [show t⁻¹ • (q (0 + t) - q 0) - D_q = t⁻¹ * (q t - q 0 - t * D_q) by
      rw [zero_add, smul_eq_mul]; field_simp [ht_ne], hrem t ht,
      show t⁻¹ * (-(1 / 2 : ℝ) * (t ^ 2 * ⟪WithLp.toLp 2 ((H₀ + t • B)⁻¹.mulVec z.ofLp), z⟫)) =
        -(1 / 2 : ℝ) * t * ⟪WithLp.toLp 2 ((H₀ + t • B)⁻¹.mulVec z.ofLp), z⟫ by field_simp [ht_ne],
      Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hcs : |⟪WithLp.toLp 2 ((H₀ + t • B)⁻¹.mulVec z.ofLp), z⟫| ≤ K * ‖z‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right ((hpert t ht).2 z) (norm_nonneg z)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by dsimp [bound_fn]; ring)
  have hlim : Tendsto bound_fn (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto bound_fn (𝓝 0) (𝓝 (bound_fn 0)) :=
      (continuous_const.mul continuous_abs).continuousAt.tendsto
    simp only [bound_fn, abs_zero, mul_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev hlim

/-- Partial derivative of `t ↦ cubicDualObj f grad A M u t` at `w` on `cubicDualDomain A`. -/
theorem hasDerivAt_cubicDualObj_w {f : Fin (m + 1) → ℝ}
    {grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin (m + 1) → ℝ} (x_k : EuclideanSpace ℝ (Fin n)) {u : Fin (m + 1) → ℝ} {w : ℝ}
    (hD : (u, w) ∈ cubicDualDomain A) (hM : 0 < cubicSubproblemM M u) :
    let r := ‖cubicPrimalPoint grad A x_k u w - x_k‖
    HasDerivAt (fun t : ℝ ↦ cubicDualObj f grad A M u t)
      ((1 / 4 : ℝ) * (r + w / cubicSubproblemM M u) * (r - w / cubicSubproblemM M u)) w := by
  intro r; simp only [mem_cubicDualDomain_iff] at hD
  let B : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hq_w := (hasDerivAt_neg_half_euclidQuadForm_inv hD.2.2.2
    (isHermitian_smul_real Matrix.isHermitian_one (1 / 2)) (cubicSubproblemG grad u) 0).comp_of_eq
    w ((hasDerivAt_id' w).sub_const w) (sub_self w).symm
  have hq_fun : ((fun s : ℝ ↦ -(1 / 2 : ℝ) * euclidQuadForm
        (cubicSubproblemH A u w + s • B)⁻¹ (cubicSubproblemG grad u + s • 0)) ∘
      fun t : ℝ ↦ t - w) = fun t : ℝ ↦ -(1 / 2 : ℝ) *
        euclidQuadForm (cubicSubproblemH A u t)⁻¹ (cubicSubproblemG grad u) := by
    ext t; simp only [Function.comp_apply, smul_zero, add_zero]
    rw [show cubicSubproblemH A u w + (t - w) • B = cubicSubproblemH A u t by
      ext i j; simp only [cubicSubproblemH_eq, B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring]
  have hd_norm : ‖-WithLp.toLp 2 ((cubicSubproblemH A u w)⁻¹.mulVec
      (cubicSubproblemG grad u).ofLp)‖ = r := by simp [r]
  rw [hq_fun, show (⟪(0 : EuclideanSpace ℝ (Fin n)),
        -WithLp.toLp 2 ((cubicSubproblemH A u w)⁻¹.mulVec (cubicSubproblemG grad u).ofLp)⟫ +
      (1 / 2 : ℝ) * euclidQuadForm B
        (-WithLp.toLp 2 ((cubicSubproblemH A u w)⁻¹.mulVec (cubicSubproblemG grad u).ofLp))) * 1 =
      (1 / 4 : ℝ) * r ^ 2 by
    simp only [inner_zero_left, zero_add, B, euclidQuadForm_smul, euclidQuadForm_one, hd_norm]
    ring] at hq_w
  have hcub_d : HasDerivAt (fun t : ℝ ↦ t ^ 3 / (12 * (cubicSubproblemM M u) ^ 2))
      (w ^ 2 / (4 * (cubicSubproblemM M u) ^ 2)) w := by
    convert ((hasDerivAt_pow 3 w).div_const (12 * (cubicSubproblemM M u) ^ 2)) using 1
    have hM0 : cubicSubproblemM M u ≠ 0 := hM.ne'; field_simp [hM0]; ring
  convert ((hasDerivAt_const w (cubicSubproblemL f u)).fun_add hq_w).fun_sub hcub_d using 1
  · ext t; simp only [cubicDualObj_def]; ring
  · have hM0 : cubicSubproblemM M u ≠ 0 := hM.ne'; field_simp [hM0]; ring

/-- Nonemptiness of `cubicDualDomain A` whenever `A 0` is real symmetric (`IsHermitian`). -/
theorem cubicDualDomain_nonempty {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i, (A i).IsHermitian) : (cubicDualDomain A).Nonempty := by
  let u₀ : Fin (m + 1) → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hH0 : cubicSubproblemH0 A u₀ = A 0 := by
    rw [cubicSubproblemH0_def, Finset.sum_eq_single 0]
    · simp [u₀]
    · intro i _ hi; simp [u₀, hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin n, |A 0 i j|; let w₀ : ℝ := 2 * (B + 1)
  have hw₀_pos : 0 < w₀ := by
    dsimp only [w₀]
    linarith [show 0 ≤ B from Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  refine ⟨(u₀, w₀), mem_cubicDualDomain_iff.mpr
    ⟨fun i ↦ by dsimp [u₀]; split_ifs <;> norm_num, hw₀_pos.le, by simp [u₀], ?_⟩⟩
  change (cubicSubproblemH A u₀ w₀).PosDef
  rw [cubicSubproblemH_def, hH0, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(hA 0).add (isHermitian_smul_real Matrix.isHermitian_one (w₀ / 2)), fun v hv ↦ ?_⟩
  let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hvE_ne : vE ≠ 0 := fun h0 ↦ hv (by ext i; exact congr_fun (congrArg WithLp.ofLp h0) i)
  have hnorm_sq_pos : 0 < ‖vE‖ ^ 2 := pow_pos (norm_pos_iff.mpr hvE_ne) 2
  rw [show dotProduct (star v) ((A 0 + (w₀ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec v) =
      euclidQuadForm (A 0) vE + (B + 1) * ‖vE‖ ^ 2 by
    rw [show dotProduct (star v) ((A 0 + (w₀ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec v) =
      euclidQuadForm (A 0 + (w₀ / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) vE by simp [vE],
      euclidQuadForm_add, euclidQuadForm_smul, euclidQuadForm_one]; dsimp only [w₀]; ring]
  linarith [(abs_le.mp (abs_euclidQuadForm_le_sum_abs (A 0) vE)).1]

/-- Convexity of the positive-definite dual domain `cubicDualDomain A`. -/
theorem convex_cubicDualDomain (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    Convex ℝ (cubicDualDomain A) := by
  rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ a b ha hb hab; simp only [mem_cubicDualDomain_iff] at h₁ h₂ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (h₁.1 i)) (mul_nonneg hb (h₂.1 i)),
    add_nonneg (mul_nonneg ha h₁.2.1) (mul_nonneg hb h₂.2.1),
    by change a * u₁ 0 + b * u₂ 0 = 1; rw [h₁.2.2.1, h₂.2.2.1]; linarith, ?_⟩
  change (cubicSubproblemH A (a • u₁ + b • u₂) (a * w₁ + b * w₂)).PosDef
  rw [cubicSubproblemH_linear_comb]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using h₂.2.2.2
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simpa using h₁.2.2.2
    · exact posDef_add_real (posDef_smul_real h₁.2.2.2 ha_pos) (posDef_smul_real h₂.2.2.2 hb_pos)

/-- Joint concavity of `(u, w) ↦ cubicDualObj f grad A M u w` on `cubicDualDomain A` when
`0 < M 0` and `∀ i, 0 ≤ M i`. -/
theorem concaveOn_cubicDualObj {f : Fin (m + 1) → ℝ}
    {grad : Fin (m + 1) → EuclideanSpace ℝ (Fin n)} {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {M : Fin (m + 1) → ℝ} (hM0 : 0 < M 0) (hM : ∀ i, 0 ≤ M i) :
    ConcaveOn ℝ (cubicDualDomain A)
      (fun p : (Fin (m + 1) → ℝ) × ℝ ↦ cubicDualObj f grad A M p.1 p.2) := by
  refine ⟨convex_cubicDualDomain A, ?_⟩; rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ a b ha hb hab
  set u := a • u₁ + b • u₂; set w := a * w₁ + b * w₂
  have hp : (u, w) ∈ cubicDualDomain A := convex_cubicDualDomain A h₁ h₂ ha hb hab
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ → (Fin (m + 1) → ℝ) → ℝ → ℝ := fun d r u' w' ↦
    cubicSubproblemL f u' + ⟪cubicSubproblemG grad u', d⟫ +
      (1 / 2 : ℝ) * euclidQuadForm (cubicSubproblemH A u' w') d +
      (cubicSubproblemM M u' / 6) * r ^ 3 - (w' / 4) * r ^ 2
  have hΦ_ge : ∀ (u' : Fin (m + 1) → ℝ) (w' : ℝ), (u', w') ∈ cubicDualDomain A →
      ∀ (d : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 ≤ r →
        cubicDualObj f grad A M u' w' ≤ Φ d r u' w' := fun u' w' hD d r hr ↦ by
    have hMu := cubicSubproblemM_pos_of_mem_cubicDualDomain hM0 hM hD
    simp only [mem_cubicDualDomain_iff] at hD; dsimp only [Φ]; rw [cubicDualObj_def]
    linarith [quad_min_bound hD.2.2.2 (cubicSubproblemG grad u') d,
      cubic_conjugate_le hMu hr hD.2.1]
  have hMu : 0 < cubicSubproblemM M u := cubicSubproblemM_pos_of_mem_cubicDualDomain hM0 hM hp
  have hp_mem := mem_cubicDualDomain_iff.mp hp; dsimp only at hp_mem
  let dStar : EuclideanSpace ℝ (Fin n) :=
    -(WithLp.toLp 2 ((cubicSubproblemH A u w)⁻¹.mulVec (cubicSubproblemG grad u).ofLp))
  let rStar : ℝ := w / cubicSubproblemM M u
  have hrStar_nn : 0 ≤ rStar := div_nonneg hp_mem.2.1 hMu.le
  obtain ⟨_, hinner, hquad⟩ := quad_neg_inv_eq hp_mem.2.2.2 (cubicSubproblemG grad u)
  have hΦ_eq : Φ dStar rStar u w = cubicDualObj f grad A M u w := by
    have hcub : (cubicSubproblemM M u / 6) * rStar ^ 3 - (w / 4) * rStar ^ 2 =
        -(w ^ 3 / (12 * cubicSubproblemM M u ^ 2)) := by
      dsimp only [rStar]; have hne : cubicSubproblemM M u ≠ 0 := hMu.ne'; field_simp [hne]; ring
    dsimp only [Φ, dStar]; rw [cubicDualObj_def]; linarith
  have hΦ_lin : Φ dStar rStar u w = a * Φ dStar rStar u₁ w₁ + b * Φ dStar rStar u₂ w₂ := by
    have hL : cubicSubproblemL f u = a * cubicSubproblemL f u₁ + b * cubicSubproblemL f u₂ := by
      simp only [u, cubicSubproblemL_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hG : cubicSubproblemG grad u =
        a • cubicSubproblemG grad u₁ + b • cubicSubproblemG grad u₂ := by
      simp only [u, cubicSubproblemG_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_smul, mul_smul, mul_smul]
    have hM_lin : cubicSubproblemM M u =
        a * cubicSubproblemM M u₁ + b * cubicSubproblemM M u₂ := by
      simp only [u, cubicSubproblemM_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [Φ]
    rw [hL, hG, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      show cubicSubproblemH A u w = a • cubicSubproblemH A u₁ w₁ + b • cubicSubproblemH A u₂ w₂
        from cubicSubproblemH_linear_comb A a b u₁ u₂ w₁ w₂,
      euclidQuadForm_add, euclidQuadForm_smul, euclidQuadForm_smul, hM_lin]; dsimp only [w]; ring
  change a * cubicDualObj f grad A M u₁ w₁ + b * cubicDualObj f grad A M u₂ w₂ ≤
    cubicDualObj f grad A M u w
  rw [← hΦ_eq, hΦ_lin]
  nlinarith [hΦ_ge u₁ w₁ h₁ dStar rStar hrStar_nn, hΦ_ge u₂ w₂ h₂ dStar rStar hrStar_nn]

/-- On `ℝ¹` with `m = 1`, `M = ![0, 1]` satisfies `∃ i, 0 < M i`, yet `u = ![1, 0]` with `w = 1`
belongs to `cubicDualDomain A` (for `A_0 = A_1 = 1`) and has `cubicSubproblemM M u = 0`. -/
theorem counterexample_cubic_dual_pos_M0_needed :
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let M : Fin 2 → ℝ := ![0, 1]
    let u : Fin 2 → ℝ := ![1, 0]
    (∃ i : Fin 2, 0 < M i) ∧ (u, (1 : ℝ)) ∈ cubicDualDomain A ∧ cubicSubproblemM M u = 0 := by
  refine ⟨⟨1, by norm_num⟩, ?_, by simp [Fin.sum_univ_two]⟩; rw [mem_cubicDualDomain_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num, by norm_num, ?_⟩
  rw [show cubicSubproblemH (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ![1, 0] 1 =
      ((3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) by
    ext i j; fin_cases i; fin_cases j; simp [cubicSubproblemH_eq, Fin.sum_univ_two]; norm_num]
  exact posDef_smul_real posDef_one_real (by norm_num)

end CubicDualityTheorems

end Papers.arxiv_2402_15022
