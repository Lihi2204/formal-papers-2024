module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon vom Dahl, Christian Kanzow, "An
   Inexact Regularized Proximal Newton Method without Line Search", arXiv:2404.02635,
   https://arxiv.org/abs/2404.02635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2404_02635.Prelims

import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Coercivity
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Regularized Proximal Newton Subproblems, Algorithm 1, and Basic Properties

Section 3 definitions and basic structural properties of the inexact regularized proximal Newton
method without line search (IRPNM), following vom Dahl–Kanzow (`arXiv:2404.02635`).

## Main declarations

- Regularized subproblem model: `CompositeProblem.regLambda`, `CompositeProblem.regH`,
  `CompositeProblem.regG`, `CompositeProblem.quadSubproblemObj`,
  `CompositeProblem.regSubproblemObj`, `CompositeProblem.subproblemRes`,
  `CompositeProblem.exactSubproblemSol`, `CompositeProblem.InexactCriterion`,
  `CompositeProblem.ared`, `CompositeProblem.pred`, `CompositeProblem.rho`.
- Algorithm specification: `AlgorithmParams`, `AlgorithmParams.Admissible`, `AlgorithmRun`,
  `AlgorithmRun.d`, `IsUnsuccessful`, `IsHighlySuccessful`, `KSet`, `AlgorithmRun.Follows`.
- Basic invariants and Section 3 lemmas: `CompositeProblem.le_pred_of_inexact`,
  `CompositeProblem.isStationary_of_eq_inexact`,
  `CompositeProblem.pred_pos_of_not_isStationary`, `AlgorithmRun.Follows.rBar_antitone`,
  `AlgorithmRun.Follows.eta_mul_rBar_lt_norm_proxRes`,
  `AlgorithmRun.Follows.min_norm_proxRes_le_rBar`, `AlgorithmRun.Follows.nuMin_le_nu`,
  `AlgorithmRun.Follows.unsuccessful_step_prop`, `AlgorithmRun.Follows.not_unsuccessful_step_prop`,
  `AlgorithmRun.Follows.mem_KSet_props`, `AlgorithmRun.Follows.rBar_kSet_succ_le`,
  `AlgorithmRun.Follows.tfae_KSet_infinite`.

## Source correspondence

Compiled source `RegProxNewton_PP.tex` (`arXiv:2404.02635`):
- `\eqref{Eq:Gk}`, `\eqref{Eq:Lambdak}`: `CompositeProblem.regLambda`, `CompositeProblem.regH`,
  `CompositeProblem.regG`.
- `\eqref{proximal_newton_cvx}`, `\eqref{reg_proximal_newton_cvx}`:
  `CompositeProblem.quadSubproblemObj`, `CompositeProblem.regSubproblemObj`,
  `CompositeProblem.exactSubproblemSol`.
- `\eqref{eq_inexactness}`: `CompositeProblem.InexactCriterion`, `CompositeProblem.subproblemRes`.
- `\eqref{reg_pred_red_cvx}`–`\eqref{eq_pred}`: `CompositeProblem.ared`, `CompositeProblem.pred`,
  `CompositeProblem.rho`, `CompositeProblem.le_pred_of_inexact`.
- `Remark 2`: `CompositeProblem.isStationary_of_eq_inexact`,
  `CompositeProblem.pred_pos_of_not_isStationary`.
- `Algorithm 1`: `AlgorithmParams`,
  `AlgorithmParams.Admissible`, `AlgorithmRun`, `AlgorithmRun.Follows`, `IsUnsuccessful`,
  `IsHighlySuccessful`, `KSet`.
- `Lemma 3`: `AlgorithmRun.Follows.rBar_antitone`,
  `AlgorithmRun.Follows.eta_mul_rBar_lt_norm_proxRes`,
  `AlgorithmRun.Follows.min_norm_proxRes_le_rBar`.
- `Lemma 4`: `AlgorithmRun.Follows.nuMin_le_nu`,
  `AlgorithmRun.Follows.unsuccessful_step_prop`,
  `AlgorithmRun.Follows.not_unsuccessful_step_prop`.
- `Lemma 5`: `AlgorithmRun.Follows.mem_KSet_props`.
- `Lemma 6`: `AlgorithmRun.Follows.rBar_kSet_succ_le`,
  `AlgorithmRun.Follows.tfae_KSet_infinite`.

## Formalization Notes

Algorithm 1 includes no stopping check when `r(x^k) = 0`. Once `r(x^k) = 0` at any iterate,
`rBar` and `mu` drop to `0`, so the strict positivity assertions in `Remark 2`, `Lemma 3(b)`,
`Lemma 4(b)` (`mu_{k+1} > mu_k`), `Lemma 5(c)–(d)`, and `(iii) -> (i)` in `Lemma 6` require that
no iterate is already stationary (`∀ j, P.proxRes (run.x j) ≠ 0`, or the finite-prefix version
up to `k`). See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02635

section SubproblemObjects

variable {m n : ℕ} (P : CompositeProblem m n)

/-- Regularization shift `Λ(x) = a * max 0 (-λ_min(∇²ψ(Ax - b)))`. -/
noncomputable def CompositeProblem.regLambda (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  a * max 0 (-Matrix.minEigenvalue (P.hessPsiMat (P.affineMap x)))

lemma CompositeProblem.regLambda_def (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.regLambda a x = a * max 0 (-Matrix.minEigenvalue (P.hessPsiMat (P.affineMap x))) := rfl

lemma CompositeProblem.regLambda_nonneg {a : ℝ} (ha : 0 ≤ a) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ P.regLambda a x :=
  mul_nonneg ha (le_max_left _ _)

/-- Curvature-regularized Hessian `H(x) = ∇²f(x) + Λ(x) Aᵀ A`. -/
noncomputable def CompositeProblem.regH (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  P.hessFMat x + P.regLambda a x • (P.Aᵀ * P.A)

lemma CompositeProblem.regH_def (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.regH a x = P.hessFMat x + P.regLambda a x • (P.Aᵀ * P.A) := rfl

/-- Regularized subproblem Hessian `G(x) = H(x) + μ I`. -/
noncomputable def CompositeProblem.regG (a μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  P.regH a x + μ • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma CompositeProblem.regG_def (a μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.regG a μ x = P.regH a x + μ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- Unregularized proximal-Newton quadratic model
`q(x, y) = f(x) + ⟪∇f(x), y - x⟫ + (1/2) ⟪y - x, ∇²f(x) (y - x)⟫ + φ(y)`. -/
noncomputable def CompositeProblem.quadSubproblemObj
    (x y : EuclideanSpace ℝ (Fin n)) : EReal :=
  P.f x + ((⟪P.gradF x, y - x⟫_ℝ +
    (1 / 2 : ℝ) * ⟪y - x, (P.hessFMat x).toEuclideanLin (y - x)⟫_ℝ : ℝ) : EReal) + P.φ y

lemma CompositeProblem.quadSubproblemObj_def (x y : EuclideanSpace ℝ (Fin n)) :
    P.quadSubproblemObj x y = P.f x + ((⟪P.gradF x, y - x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪y - x, (P.hessFMat x).toEuclideanLin (y - x)⟫_ℝ : ℝ) : EReal) +
      P.φ y := rfl

@[simp, grind =]
lemma CompositeProblem.quadSubproblemObj_self (x : EuclideanSpace ℝ (Fin n)) :
    P.quadSubproblemObj x x = P.obj x := by
  simp [P.quadSubproblemObj_def, P.obj_def]

/-- Regularized proximal-Newton subproblem objective
`\hat q(x, y) = f(x) + ⟪∇f(x), y - x⟫ + (1/2) ⟪y - x, G (y - x)⟫ + φ(y)`. -/
noncomputable def CompositeProblem.regSubproblemObj (a μ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : EReal :=
  P.f x + ((⟪P.gradF x, y - x⟫_ℝ +
    (1 / 2 : ℝ) * ⟪y - x, (P.regG a μ x).toEuclideanLin (y - x)⟫_ℝ : ℝ) : EReal) + P.φ y

lemma CompositeProblem.regSubproblemObj_def (a μ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    P.regSubproblemObj a μ x y = P.f x + ((⟪P.gradF x, y - x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪y - x, (P.regG a μ x).toEuclideanLin (y - x)⟫_ℝ : ℝ) : EReal) +
      P.φ y := rfl

@[simp, grind =]
lemma CompositeProblem.regSubproblemObj_self (a μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.regSubproblemObj a μ x x = P.obj x := by
  simp [P.regSubproblemObj_def, P.obj_def]

/-- Subproblem proximal residual `R(y) = y - prox_φ(y - ∇f(x) - G(y - x))`. -/
noncomputable def CompositeProblem.subproblemRes (a μ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y - P.prox (y - P.gradF x - (P.regG a μ x).toEuclideanLin (y - x))

lemma CompositeProblem.subproblemRes_def (a μ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    P.subproblemRes a μ x y =
      y - P.prox (y - P.gradF x - (P.regG a μ x).toEuclideanLin (y - x)) := rfl

@[simp, grind =]
lemma CompositeProblem.subproblemRes_self (a μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.subproblemRes a μ x x = P.proxRes x := by
  simp [P.subproblemRes_def, P.proxRes_def]

/-- Exact minimizer of the regularized quadratic subproblem `regSubproblemObj a μ x`.
Totalized via `0` when no minimizer exists (when `x ∈ Ω`, `1 ≤ a`, `0 < μ`, it is the unique
global minimizer). -/
noncomputable def CompositeProblem.exactSubproblemSol (a μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : ∃! y : EuclideanSpace ℝ (Fin n), IsMinOn (P.regSubproblemObj a μ x) Set.univ y
    then h.exists.choose else 0

lemma CompositeProblem.exactSubproblemSol_def (a μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.exactSubproblemSol a μ x =
      (by
        classical
        exact if h : ∃! y : EuclideanSpace ℝ (Fin n),
          IsMinOn (P.regSubproblemObj a μ x) Set.univ y
          then h.exists.choose else 0) := rfl

/-- Inexact subproblem optimality and sufficient-decrease criterion for candidate `xHat` at
`(x, μ)`: `‖R(xHat)‖ ≤ θ min{‖r(x)‖, ‖r(x)‖^{1+τ}}` and
`\hat q(xHat) + (α μ / 2) ‖xHat - x‖² ≤ F(x)`. -/
def CompositeProblem.InexactCriterion (α θ a τ μ : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖P.subproblemRes a μ x xHat‖ ≤
      θ * min ‖P.proxRes x‖ (‖P.proxRes x‖ ^ (1 + τ)) ∧
    P.regSubproblemObj a μ x xHat + (((α * μ / 2) * ‖xHat - x‖ ^ 2 : ℝ) : EReal) ≤ P.obj x

lemma CompositeProblem.inexactCriterion_def (α θ a τ μ : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) :
    P.InexactCriterion α θ a τ μ x xHat =
      (‖P.subproblemRes a μ x xHat‖ ≤
        θ * min ‖P.proxRes x‖ (‖P.proxRes x‖ ^ (1 + τ)) ∧
        P.regSubproblemObj a μ x xHat +
          (((α * μ / 2) * ‖xHat - x‖ ^ 2 : ℝ) : EReal) ≤ P.obj x) := rfl

@[simp, grind =]
lemma CompositeProblem.inexactCriterion_iff (α θ a τ μ : ℝ)
    (x xHat : EuclideanSpace ℝ (Fin n)) :
    P.InexactCriterion α θ a τ μ x xHat ↔
      ‖P.subproblemRes a μ x xHat‖ ≤
        θ * min ‖P.proxRes x‖ (‖P.proxRes x‖ ^ (1 + τ)) ∧
        P.regSubproblemObj a μ x xHat +
          (((α * μ / 2) * ‖xHat - x‖ ^ 2 : ℝ) : EReal) ≤ P.obj x := Iff.rfl

/-- Actual objective reduction `ared(x, y) = F(x) - F(y)`. -/
noncomputable def CompositeProblem.ared (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (P.obj x - P.obj y).toReal

lemma CompositeProblem.ared_def (x y : EuclideanSpace ℝ (Fin n)) :
    P.ared x y = (P.obj x - P.obj y).toReal := rfl

/-- Predicted reduction `pred(x, y) = F(x) - q(x, y)` using the unregularized quadratic model. -/
noncomputable def CompositeProblem.pred (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (P.obj x - P.quadSubproblemObj x y).toReal

lemma CompositeProblem.pred_def (x y : EuclideanSpace ℝ (Fin n)) :
    P.pred x y = (P.obj x - P.quadSubproblemObj x y).toReal := rfl

/-- Ratio `ρ(x, y) = ared(x, y) / pred(x, y)`. -/
noncomputable def CompositeProblem.rho (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.ared x y / P.pred x y

lemma CompositeProblem.rho_def (x y : EuclideanSpace ℝ (Fin n)) :
    P.rho x y = P.ared x y / P.pred x y := rfl

end SubproblemObjects

section SubproblemProperties

variable {m n : ℕ} {P : CompositeProblem m n} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma regH_eq_transpose_mul (hAss : AssumptionGeneral P Ω)
    {a : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    P.regH a x =
      P.Aᵀ * (P.hessPsiMat (P.affineMap x) + P.regLambda a x • (1 : Matrix (Fin m) (Fin m) ℝ)) *
        P.A := by
  rw [P.regH_def, P.hessFMat_eq_transpose_mul_hessPsiMat_mul hAss hx]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

lemma CompositeProblem.isSymm_regH (hAss : AssumptionGeneral P Ω)
    (a : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : (P.regH a x).IsSymm := by
  rw [P.regH_def]
  have h1 : (P.hessFMat x).IsSymm := P.isSymm_hessFMat_of_mem_omega hAss hx
  have h2 : (P.Aᵀ * P.A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact h1.add (h2.smul _)

lemma CompositeProblem.posSemidef_regH (hAss : AssumptionGeneral P Ω)
    {a : ℝ} (ha : 1 ≤ a) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (P.regH a x).PosSemidef := by
  rw [regH_eq_transpose_mul hAss hx]
  by_cases hm : m = 0
  · subst hm
    have hzero : P.Aᵀ * (P.hessPsiMat (P.affineMap x) +
        P.regLambda a x • (1 : Matrix (Fin 0) (Fin 0) ℝ)) * P.A = 0 := by
      ext i j; simp [Matrix.mul_apply]
    rw [hzero]
    exact Matrix.PosSemidef.zero
  · have hm_nz : NeZero m := ⟨hm⟩
    set M : Matrix (Fin m) (Fin m) ℝ :=
      P.hessPsiMat (P.affineMap x) + P.regLambda a x • (1 : Matrix (Fin m) (Fin m) ℝ)
    have hM_sym : M.IsSymm :=
      (P.isSymm_hessPsiMat_of_mem_omega hAss hx).add (Matrix.isSymm_one.smul _)
    have hM_eig : 0 ≤ Matrix.minEigenvalue M := by
      dsimp only [M]
      rw [Matrix.minEigenvalue_add_smul_one, P.regLambda_def]
      set lam : ℝ := Matrix.minEigenvalue (P.hessPsiMat (P.affineMap x))
      rcases le_or_gt 0 lam with hlam | hlam
      · rw [max_eq_left (neg_nonpos.mpr hlam), mul_zero, add_zero]
        exact hlam
      · rw [max_eq_right (neg_pos.mpr hlam).le]
        nlinarith [ha, hlam]
    have hM_psd : M.PosSemidef := (Matrix.minEigenvalue_nonneg_iff_posSemidef hM_sym).mp hM_eig
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hM_psd.mul_mul_conjTranspose_same P.Aᵀ

lemma CompositeProblem.inner_toEuclideanLin_regH_nonneg (hAss : AssumptionGeneral P Ω)
    {a : ℝ} (ha : 1 ≤ a) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪v, (P.regH a x).toEuclideanLin v⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simpa only [star_trivial] using (P.posSemidef_regH hAss ha hx).dotProduct_mulVec_nonneg v.ofLp

lemma CompositeProblem.isSymm_regG (hAss : AssumptionGeneral P Ω)
    (a μ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : (P.regG a μ x).IsSymm := by
  rw [P.regG_def]
  exact (P.isSymm_regH hAss a hx).add (Matrix.isSymm_one.smul _)

lemma CompositeProblem.mul_norm_sq_le_inner_toEuclideanLin_regG (hAss : AssumptionGeneral P Ω)
    {a : ℝ} (ha : 1 ≤ a) (μ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (v : EuclideanSpace ℝ (Fin n)) :
    μ * ‖v‖ ^ 2 ≤ ⟪v, (P.regG a μ x).toEuclideanLin v⟫_ℝ := by
  rw [P.regG_def, ← Matrix.toEuclideanCLM_apply, map_add, map_smul, map_one,
    add_apply, smul_apply, one_apply_eq_self,
    Matrix.toEuclideanCLM_apply, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linarith [P.inner_toEuclideanLin_regH_nonneg hAss ha hx v]

lemma CompositeProblem.posSemidef_regG (hAss : AssumptionGeneral P Ω)
    {a μ : ℝ} (ha : 1 ≤ a) (hμ : 0 ≤ μ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (P.regG a μ x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (P.isSymm_regG hAss a μ hx) fun v ↦ ?_
  rw [star_trivial]
  set w : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm v
  have h1 := P.mul_norm_sq_le_inner_toEuclideanLin_regG hAss ha μ hx w
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM] at h1
  have h0 : 0 ≤ μ * ‖w‖ ^ 2 := mul_nonneg hμ (sq_nonneg _)
  exact h0.trans h1

lemma CompositeProblem.norm_regG_le (a : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖P.regG a μ x‖ ≤ ‖P.regH a x‖ + μ := by
  rw [P.regG_def]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖μ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ μ := by
    calc ‖μ • (1 : Matrix (Fin n) (Fin n) ℝ)‖
        ≤ ‖μ‖ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := norm_smul_le μ _
      _ = μ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by rw [Real.norm_of_nonneg hμ]
      _ ≤ μ * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hμ
      _ = μ := mul_one μ
  linarith

lemma CompositeProblem.regSubproblemObj_ne_bot (hAss : AssumptionGeneral P Ω)
    (a μ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (y : EuclideanSpace ℝ (Fin n)) :
    P.regSubproblemObj a μ x y ≠ ⊥ := by
  rw [P.regSubproblemObj_def, P.f_eq_coe_of_mem_omega hAss hx, ← EReal.coe_add]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hAss.phi_proper.ne_bot y⟩

lemma CompositeProblem.regSubproblemObj_ne_top_iff (hAss : AssumptionGeneral P Ω)
    (a μ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {y : EuclideanSpace ℝ (Fin n)} :
    P.regSubproblemObj a μ x y ≠ ⊤ ↔ y ∈ P.domPhi := by
  rw [P.regSubproblemObj_def, P.f_eq_coe_of_mem_omega hAss hx, ← EReal.coe_add,
    P.mem_domPhi_iff_ne_top]
  exact ⟨fun h htop ↦ h (by rw [htop, EReal.coe_add_top]),
    fun hy ↦ EReal.add_ne_top (EReal.coe_ne_top _) hy⟩

lemma CompositeProblem.toReal_regSubproblemObj (hAss : AssumptionGeneral P Ω)
    (a μ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ P.domPhi) :
    (P.regSubproblemObj a μ x y).toReal =
      P.fReal x + ⟪P.gradF x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪y - x, (P.regG a μ x).toEuclideanLin (y - x)⟫_ℝ + (P.φ y).toReal := by
  conv_lhs =>
    rw [P.regSubproblemObj_def, P.f_eq_coe_of_mem_omega hAss hx, ← EReal.coe_add,
      ← EReal.coe_toReal (P.mem_domPhi_iff_ne_top.mp hy) (hAss.phi_proper.ne_bot y),
      ← EReal.coe_add, EReal.toReal_coe]
  ring

lemma CompositeProblem.quadSubproblemObj_ne_bot (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (y : EuclideanSpace ℝ (Fin n)) :
    P.quadSubproblemObj x y ≠ ⊥ := by
  rw [P.quadSubproblemObj_def, P.f_eq_coe_of_mem_omega hAss hx, ← EReal.coe_add]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hAss.phi_proper.ne_bot y⟩

lemma CompositeProblem.quadSubproblemObj_ne_top_iff (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {y : EuclideanSpace ℝ (Fin n)} :
    P.quadSubproblemObj x y ≠ ⊤ ↔ y ∈ P.domPhi := by
  rw [P.quadSubproblemObj_def, P.f_eq_coe_of_mem_omega hAss hx, ← EReal.coe_add,
    P.mem_domPhi_iff_ne_top]
  exact ⟨fun h htop ↦ h (by rw [htop, EReal.coe_add_top]),
    fun hy ↦ EReal.add_ne_top (EReal.coe_ne_top _) hy⟩

lemma CompositeProblem.toReal_quadSubproblemObj (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ P.domPhi) :
    (P.quadSubproblemObj x y).toReal =
      P.fReal x + ⟪P.gradF x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪y - x, (P.hessFMat x).toEuclideanLin (y - x)⟫_ℝ + (P.φ y).toReal := by
  conv_lhs =>
    rw [P.quadSubproblemObj_def, P.f_eq_coe_of_mem_omega hAss hx, ← EReal.coe_add,
      ← EReal.coe_toReal (P.mem_domPhi_iff_ne_top.mp hy) (hAss.phi_proper.ne_bot y),
      ← EReal.coe_add, EReal.toReal_coe]
  ring

lemma CompositeProblem.continuousOn_regSubproblemObj_toReal (hAss : AssumptionGeneral P Ω)
    (a μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun y ↦ (P.regSubproblemObj a μ x y).toReal) P.domPhi := by
  by_cases hx : x ∈ Ω
  · have hquad : Continuous fun y ↦ P.fReal x + ⟪P.gradF x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪y - x, (P.regG a μ x).toEuclideanLin (y - x)⟫_ℝ := by
      have hlin : Continuous (P.regG a μ x).toEuclideanLin :=
        LinearMap.continuous_of_finiteDimensional _
      fun_prop
    have hsum := hquad.continuousOn.add (P.phi_continuousOn_toReal hAss)
    exact hsum.congr fun y hy ↦ P.toReal_regSubproblemObj hAss a μ hx hy
  · intro y hy
    induction hfx : P.f x with
    | bot =>
      exact absurd hfx (hAss.psi_proper.ne_bot _)
    | top =>
      have hval : ∀ z, (P.regSubproblemObj a μ x z).toReal = 0 := fun z ↦ by
        rw [P.regSubproblemObj_def, hfx, EReal.top_add_coe,
          EReal.top_add_of_ne_bot (hAss.phi_proper.ne_bot z), EReal.toReal_top]
      simp_rw [hval]
      exact continuousWithinAt_const
    | coe r =>
      have hquad : Continuous fun z ↦ r + ⟪P.gradF x, z - x⟫_ℝ +
          (1 / 2 : ℝ) * ⟪z - x, (P.regG a μ x).toEuclideanLin (z - x)⟫_ℝ := by
        have hlin : Continuous (P.regG a μ x).toEuclideanLin :=
          LinearMap.continuous_of_finiteDimensional _
        fun_prop
      have hsum : ContinuousOn (fun z ↦ (r + ⟪P.gradF x, z - x⟫_ℝ +
          (1 / 2 : ℝ) * ⟪z - x, (P.regG a μ x).toEuclideanLin (z - x)⟫_ℝ) +
          (P.φ z).toReal) P.domPhi :=
        hquad.continuousOn.add (P.phi_continuousOn_toReal hAss)
      have hcongr : ContinuousOn (fun z ↦ (P.regSubproblemObj a μ x z).toReal) P.domPhi := by
        refine hsum.congr fun z hz ↦ ?_
        conv_lhs =>
          rw [P.regSubproblemObj_def, hfx, ← EReal.coe_add,
            ← EReal.coe_toReal (P.mem_domPhi_iff_ne_top.mp hz) (hAss.phi_proper.ne_bot z),
            ← EReal.coe_add, EReal.toReal_coe]
        ring
      exact hcongr y hy

lemma CompositeProblem.continuous_subproblemRes (hAss : AssumptionGeneral P Ω)
    (a μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (P.subproblemRes a μ x) := by
  have hlin : Continuous (P.regG a μ x).toEuclideanLin :=
    LinearMap.continuous_of_finiteDimensional _
  have hinner : Continuous fun y ↦
      y - P.gradF x - (P.regG a μ x).toEuclideanLin (y - x) := by
    fun_prop
  have hfun : P.subproblemRes a μ x = fun y ↦
      y - P.prox (y - P.gradF x - (P.regG a μ x).toEuclideanLin (y - x)) := by
    ext y; rw [P.subproblemRes_def]
  rw [hfun]
  exact continuous_id.sub ((P.continuous_prox hAss).comp hinner)

private lemma quad_comb_inner_identity {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hsym : G.IsSymmetric) (u v : EuclideanSpace ℝ (Fin n))
    {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) :
    c₁ * ⟪u, G u⟫_ℝ + c₂ * ⟪v, G v⟫_ℝ -
        ⟪c₁ • u + c₂ • v, G (c₁ • u + c₂ • v)⟫_ℝ =
      c₁ * c₂ * ⟪u - v, G (u - v)⟫_ℝ := by
  have hGu : ⟪v, G u⟫_ℝ = ⟪u, G v⟫_ℝ := by
    rw [real_inner_comm]
    exact hsym u v
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hGu]
  have hc1 : c₁ - c₁ ^ 2 = c₁ * c₂ := by linear_combination -c₁ * hc
  have hc2 : c₂ - c₂ ^ 2 = c₁ * c₂ := by linear_combination -c₂ * hc
  calc c₁ * ⟪u, G u⟫_ℝ + c₂ * ⟪v, G v⟫_ℝ -
        (c₁ * (c₁ * ⟪u, G u⟫_ℝ) + c₁ * (c₂ * ⟪u, G v⟫_ℝ) +
          (c₂ * (c₁ * ⟪u, G v⟫_ℝ) + c₂ * (c₂ * ⟪v, G v⟫_ℝ)))
      = (c₁ - c₁ ^ 2) * ⟪u, G u⟫_ℝ + (c₂ - c₂ ^ 2) * ⟪v, G v⟫_ℝ -
          2 * (c₁ * c₂) * ⟪u, G v⟫_ℝ := by ring
    _ = c₁ * c₂ * (⟪u, G u⟫_ℝ - ⟪u, G v⟫_ℝ - (⟪u, G v⟫_ℝ - ⟪v, G v⟫_ℝ)) := by
        rw [hc1, hc2]; ring

private lemma regSubproblemObj_quad_comb (hAss : AssumptionGeneral P Ω)
    {a : ℝ} (ha : 1 ≤ a) (μ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hc : c₁ + c₂ = 1) :
    let G := (P.regG a μ x).toEuclideanLin
    let ym := c₁ • y₁ + c₂ • y₂
    (P.fReal x + ⟪P.gradF x, ym - x⟫_ℝ + (1 / 2 : ℝ) * ⟪ym - x, G (ym - x)⟫_ℝ) +
        c₁ * c₂ * (μ / 2) * ‖y₁ - y₂‖ ^ 2 ≤
      c₁ * (P.fReal x + ⟪P.gradF x, y₁ - x⟫_ℝ + (1 / 2 : ℝ) * ⟪y₁ - x, G (y₁ - x)⟫_ℝ) +
        c₂ * (P.fReal x + ⟪P.gradF x, y₂ - x⟫_ℝ + (1 / 2 : ℝ) * ⟪y₂ - x, G (y₂ - x)⟫_ℝ) := by
  intro G ym
  have hsym : (G : _ →ₗ[ℝ] _).IsSymmetric := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff]
    exact Matrix.isHermitian_iff_isSymm.mpr (P.isSymm_regG hAss a μ hx)
  set u : EuclideanSpace ℝ (Fin n) := y₁ - x
  set v : EuclideanSpace ℝ (Fin n) := y₂ - x
  have hum : ym - x = c₁ • u + c₂ • v := by
    calc ym - x = (c₁ • y₁ + c₂ • y₂) - (c₁ + c₂) • x := by rw [hc, one_smul]
      _ = c₁ • u + c₂ • v := by dsimp [u, v]; module
  have huv : u - v = y₁ - y₂ := by dsimp [u, v]; abel
  have hlin : ⟪P.gradF x, ym - x⟫_ℝ =
      c₁ * ⟪P.gradF x, u⟫_ℝ + c₂ * ⟪P.gradF x, v⟫_ℝ := by
    rw [hum, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hquad_id := quad_comb_inner_identity G hsym u v hc
  have hG_lb := P.mul_norm_sq_le_inner_toEuclideanLin_regG hAss ha μ hx (y₁ - y₂)
  change μ * ‖y₁ - y₂‖ ^ 2 ≤ ⟪y₁ - y₂, G (y₁ - y₂)⟫_ℝ at hG_lb
  rw [← huv] at hG_lb
  have hmul := mul_le_mul_of_nonneg_left hG_lb (mul_nonneg hc₁ hc₂)
  have hf_id : c₁ * P.fReal x + c₂ * P.fReal x = P.fReal x := by
    rw [← add_mul, hc, one_mul]
  have hquad_half : c₁ * c₂ * (μ / 2) * ‖u - v‖ ^ 2 ≤
      (1 / 2 : ℝ) * (c₁ * ⟪u, G u⟫_ℝ + c₂ * ⟪v, G v⟫_ℝ -
        ⟪c₁ • u + c₂ • v, G (c₁ • u + c₂ • v)⟫_ℝ) := by
    rw [hquad_id]
    linarith
  rw [huv] at hquad_half
  calc (P.fReal x + ⟪P.gradF x, ym - x⟫_ℝ + (1 / 2 : ℝ) * ⟪ym - x, G (ym - x)⟫_ℝ) +
        c₁ * c₂ * (μ / 2) * ‖y₁ - y₂‖ ^ 2
      ≤ (c₁ * P.fReal x + c₂ * P.fReal x) +
          (c₁ * ⟪P.gradF x, u⟫_ℝ + c₂ * ⟪P.gradF x, v⟫_ℝ) +
          (1 / 2 : ℝ) * (c₁ * ⟪u, G u⟫_ℝ + c₂ * ⟪v, G v⟫_ℝ) := by
        rw [hlin, hum]
        linarith [hf_id, hquad_half]
    _ = c₁ * (P.fReal x + ⟪P.gradF x, u⟫_ℝ + (1 / 2 : ℝ) * ⟪u, G u⟫_ℝ) +
          c₂ * (P.fReal x + ⟪P.gradF x, v⟫_ℝ + (1 / 2 : ℝ) * ⟪v, G v⟫_ℝ) := by
        ring

/-- The regularized subproblem objective `\hat q_k` is `μ`-strongly convex whenever `x ∈ Ω` and
`1 ≤ a`. -/
theorem CompositeProblem.isStronglyConvexWith_regSubproblemObj (hAss : AssumptionGeneral P Ω)
    {a : ℝ} (ha : 1 ≤ a) (μ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    VariationalAnalysis.IsStronglyConvexWith μ (P.regSubproblemObj a μ x) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff_forall_comb
    (P.regSubproblemObj_ne_bot hAss a μ hx)]
  intro y₁ y₂ hy₁ hy₂ c₁ c₂ hc₁ hc₂ hc
  have hy₁_dom : y₁ ∈ P.domPhi := (P.regSubproblemObj_ne_top_iff hAss a μ hx).mp hy₁
  have hy₂_dom : y₂ ∈ P.domPhi := (P.regSubproblemObj_ne_top_iff hAss a μ hx).mp hy₂
  have hym_dom : c₁ • y₁ + c₂ • y₂ ∈ P.domPhi :=
    P.convex_domPhi hAss hy₁_dom hy₂_dom hc₁ hc₂ hc
  have hym_nt : P.regSubproblemObj a μ x (c₁ • y₁ + c₂ • y₂) ≠ ⊤ :=
    (P.regSubproblemObj_ne_top_iff hAss a μ hx).mpr hym_dom
  have hphi_le : (P.φ (c₁ • y₁ + c₂ • y₂)).toReal ≤
      c₁ * (P.φ y₁).toReal + c₂ * (P.φ y₂).toReal := by
    have hconv := TauCeti.convexOn_toReal hAss.phi_convex hAss.phi_proper.ne_bot
    simpa only [smul_eq_mul] using
      hconv.2 (P.mem_domPhi_iff_ne_top.mp hy₁_dom) (P.mem_domPhi_iff_ne_top.mp hy₂_dom)
        hc₁ hc₂ hc
  have hq := regSubproblemObj_quad_comb hAss ha μ hx y₁ y₂ hc₁ hc₂ hc
  rw [← EReal.coe_toReal hym_nt (P.regSubproblemObj_ne_bot hAss a μ hx _), ← EReal.coe_add,
    EReal.coe_le_coe_iff,
    P.toReal_regSubproblemObj hAss a μ hx hym_dom,
    P.toReal_regSubproblemObj hAss a μ hx hy₁_dom,
    P.toReal_regSubproblemObj hAss a μ hx hy₂_dom]
  linarith

private lemma lowerSemicontinuous_regSubproblemObj (hAss : AssumptionGeneral P Ω)
    (a μ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    LowerSemicontinuous (P.regSubproblemObj a μ x) := by
  have hg_cont : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
      ((P.fReal x + ⟪P.gradF x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪y - x, (P.regG a μ x).toEuclideanLin (y - x)⟫_ℝ : ℝ) : EReal) := by
    have hlin : Continuous (P.regG a μ x).toEuclideanLin :=
      LinearMap.continuous_of_finiteDimensional _
    exact continuous_coe_real_ereal.comp (by fun_prop)
  have heq : P.regSubproblemObj a μ x = fun y ↦
      ((P.fReal x + ⟪P.gradF x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪y - x, (P.regG a μ x).toEuclideanLin (y - x)⟫_ℝ : ℝ) : EReal) + P.φ y := by
    ext y
    rw [P.regSubproblemObj_def, P.f_eq_coe_of_mem_omega hAss hx, ← EReal.coe_add]
    congr 1; simp only [add_assoc]
  rw [heq]
  exact hg_cont.lowerSemicontinuous.add' hAss.phi_lsc fun y ↦
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))

/-- Existence and uniqueness of the exact subproblem minimizer `\overline x` when `x ∈ Ω`,
`1 ≤ a`, and `0 < μ`. -/
theorem CompositeProblem.existsUnique_isMinOn_regSubproblemObj (hAss : AssumptionGeneral P Ω)
    {a μ : ℝ} (ha : 1 ≤ a) (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ∃! y : EuclideanSpace ℝ (Fin n), IsMinOn (P.regSubproblemObj a μ x) Set.univ y := by
  obtain ⟨z₀, hz₀⟩ := hAss.phi_proper.exists_ne_top
  have hsc := P.isStronglyConvexWith_regSubproblemObj hAss ha μ hx
  have hsc_ind : VariationalAnalysis.IsStronglyConvexWith μ
      (fun y ↦ P.regSubproblemObj a μ x y + VariationalAnalysis.charIndicator Set.univ y) := by
    simpa only [VariationalAnalysis.charIndicator_univ, Pi.zero_apply, add_zero] using hsc
  have hsqc :=
    PaperLib.VariationalAnalysis.isStronglyQuasiconvexERealOn_of_isStronglyConvexWith
      hμ.le (P.regSubproblemObj_ne_bot hAss a μ hx) hsc_ind
  obtain ⟨y, ⟨_, hy_min⟩, hy_uniq⟩ := hsqc.existsUnique_isMinOn hμ isClosed_univ
    ((lowerSemicontinuous_regSubproblemObj hAss a μ hx).lowerSemicontinuousOn Set.univ)
    (fun y _ ↦ P.regSubproblemObj_ne_bot hAss a μ hx y)
    ⟨z₀, Set.mem_univ z₀, (P.regSubproblemObj_ne_top_iff hAss a μ hx).mpr
      (P.mem_domPhi_iff_ne_top.mpr hz₀)⟩
  exact ⟨y, hy_min, fun z hz ↦ hy_uniq z ⟨Set.mem_univ z, hz⟩⟩

lemma CompositeProblem.exactSubproblemSol_isMinOn (hAss : AssumptionGeneral P Ω)
    {a μ : ℝ} (ha : 1 ≤ a) (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    IsMinOn (P.regSubproblemObj a μ x) Set.univ (P.exactSubproblemSol a μ x) := by
  classical
  have h := P.existsUnique_isMinOn_regSubproblemObj hAss ha hμ hx
  rw [P.exactSubproblemSol_def]
  simp only [h, ↓reduceDIte]
  exact h.exists.choose_spec

lemma CompositeProblem.exactSubproblemSol_eq_of_isMinOn (hAss : AssumptionGeneral P Ω)
    {a μ : ℝ} (ha : 1 ≤ a) (hμ : 0 < μ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hy : IsMinOn (P.regSubproblemObj a μ x) Set.univ y) :
    y = P.exactSubproblemSol a μ x := by
  have hu := P.existsUnique_isMinOn_regSubproblemObj hAss ha hμ hx
  exact hu.unique hy (P.exactSubproblemSol_isMinOn hAss ha hμ hx)

lemma CompositeProblem.exactSubproblemSol_mem_domPhi (hAss : AssumptionGeneral P Ω)
    {a μ : ℝ} (ha : 1 ≤ a) (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    P.exactSubproblemSol a μ x ∈ P.domPhi := by
  obtain ⟨z₀, hz₀⟩ := hAss.phi_proper.exists_ne_top
  have hz₀_dom : z₀ ∈ P.domPhi := P.mem_domPhi_iff_ne_top.mpr hz₀
  have hmin := P.exactSubproblemSol_isMinOn hAss ha hμ hx (Set.mem_univ z₀)
  refine (P.regSubproblemObj_ne_top_iff hAss a μ hx).mp ?_
  exact ne_top_of_le_ne_top ((P.regSubproblemObj_ne_top_iff hAss a μ hx).mpr hz₀_dom) hmin

/-- Vanishing of the subproblem proximal residual `R(y) = 0` is equivalent to
`-∇f(x) - G(y - x) ∈ ∂φ(y)`. -/
theorem CompositeProblem.subproblemRes_eq_zero_iff_mem_subdifferential
    (hAss : AssumptionGeneral P Ω) (a μ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    P.subproblemRes a μ x y = 0 ↔
      -P.gradF x - (P.regG a μ x).toEuclideanLin (y - x) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ y := by
  rw [P.subproblemRes_def, sub_eq_zero, P.eq_prox_iff_mem_subdifferential hAss]
  have heq : (y - P.gradF x - (P.regG a μ x).toEuclideanLin (y - x)) - y =
      -P.gradF x - (P.regG a μ x).toEuclideanLin (y - x) := by abel
  rw [heq]

/-- Fermat subdifferential optimality characterization of global minimizers of the regularized
subproblem `\hat q(x, ·)`. -/
theorem CompositeProblem.mem_subdifferential_iff_isMinOn_regSubproblemObj
    (hAss : AssumptionGeneral P Ω) {a μ : ℝ} (ha : 1 ≤ a) (hμ : 0 ≤ μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (y : EuclideanSpace ℝ (Fin n)) :
    -P.gradF x - (P.regG a μ x).toEuclideanLin (y - x) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ y ↔
      IsMinOn (P.regSubproblemObj a μ x) Set.univ y := by
  set G := (P.regG a μ x).toEuclideanLin
  have hG_sym : (G : _ →ₗ[ℝ] _).IsSymmetric := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff]
    exact Matrix.isHermitian_iff_isSymm.mpr (P.isSymm_regG hAss a μ hx)
  have hG_psd : ∀ v, 0 ≤ ⟪v, G v⟫_ℝ := fun v ↦
    P.mul_norm_sq_le_inner_toEuclideanLin_regG hAss ha μ hx v |>.trans'
      (mul_nonneg hμ (sq_nonneg _))
  have hquad_diff : ∀ w z : EuclideanSpace ℝ (Fin n),
      (P.fReal x + ⟪P.gradF x, w - x⟫_ℝ + (1 / 2 : ℝ) * ⟪w - x, G (w - x)⟫_ℝ) -
        (P.fReal x + ⟪P.gradF x, z - x⟫_ℝ + (1 / 2 : ℝ) * ⟪z - x, G (z - x)⟫_ℝ) =
      ⟪P.gradF x + G (z - x), w - z⟫_ℝ + (1 / 2 : ℝ) * ⟪w - z, G (w - z)⟫_ℝ := by
    intro w z
    have hwz : w - x = (w - z) + (z - x) := by abel
    have hsym_zw : ⟪z - x, G (w - z)⟫_ℝ = ⟪G (z - x), w - z⟫_ℝ := (hG_sym (z - x) (w - z)).symm
    rw [hwz, map_add, inner_add_right, inner_add_left, inner_add_right, inner_add_right, hsym_zw,
      real_inner_comm (w - z) (G (z - x)), inner_add_left]
    rw [real_inner_comm (w - z) (G (z - x))]
    ring
  constructor
  · intro hsub
    refine isMinOn_univ_iff.mpr fun z ↦ ?_
    rcases eq_or_ne (P.φ z) ⊤ with hz_top | hz_top
    · simp_rw [P.regSubproblemObj_def]
      rw [hz_top, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
        ⟨by rw [P.f_def]; exact hAss.psi_proper.ne_bot _, EReal.coe_ne_bot _⟩)]
      exact le_top
    · have hy_dom : y ∈ P.domPhi :=
        P.mem_domPhi_iff_ne_top.mpr (TauCeti.ne_top_of_mem_subdifferential _ hsub)
      have hz_dom : z ∈ P.domPhi := P.mem_domPhi_iff_ne_top.mpr hz_top
      have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hsub hz_top
      rw [innerₗ_apply_apply, inner_sub_right, inner_neg_right] at hineq
      have hq_lb := hquad_diff z y
      rw [inner_add_left, real_inner_comm (z - y) (P.gradF x),
        real_inner_comm (z - y) (G (y - x))] at hq_lb
      have hpsd := hG_psd (z - y)
      rw [← EReal.coe_toReal ((P.regSubproblemObj_ne_top_iff hAss a μ hx).mpr hy_dom)
          (P.regSubproblemObj_ne_bot hAss a μ hx y),
        ← EReal.coe_toReal ((P.regSubproblemObj_ne_top_iff hAss a μ hx).mpr hz_dom)
          (P.regSubproblemObj_ne_bot hAss a μ hx z),
        EReal.coe_le_coe_iff,
        P.toReal_regSubproblemObj hAss a μ hx hy_dom,
        P.toReal_regSubproblemObj hAss a μ hx hz_dom]
      linarith
  · intro hmin
    obtain ⟨z₀, hz₀⟩ := hAss.phi_proper.exists_ne_top
    have hz₀_dom : z₀ ∈ P.domPhi := P.mem_domPhi_iff_ne_top.mpr hz₀
    have hy_top : P.regSubproblemObj a μ x y ≠ ⊤ :=
      ne_top_of_le_ne_top ((P.regSubproblemObj_ne_top_iff hAss a μ hx).mpr hz₀_dom)
        (hmin (Set.mem_univ z₀))
    have hy_dom : y ∈ P.domPhi := (P.regSubproblemObj_ne_top_iff hAss a μ hx).mp hy_top
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ _)
      hAss.phi_proper.ne_bot (P.mem_domPhi_iff_ne_top.mp hy_dom)).mpr fun z hz_top ↦ ?_
    have hz_dom : z ∈ P.domPhi := P.mem_domPhi_iff_ne_top.mpr hz_top
    rw [innerₗ_apply_apply]
    have hstep {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
        (P.φ y).toReal + ⟪z - y, -P.gradF x - G (y - x)⟫_ℝ ≤
          (P.φ z).toReal + (t / 2) * ⟪z - y, G (z - y)⟫_ℝ := by
      set w : EuclideanSpace ℝ (Fin n) := (1 - t) • y + t • z
      have hw_dom : w ∈ P.domPhi :=
        P.convex_domPhi hAss hy_dom hz_dom (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hphi_conv : (P.φ w).toReal ≤ (1 - t) * (P.φ y).toReal + t * (P.φ z).toReal := by
        have hconv := TauCeti.convexOn_toReal hAss.phi_convex hAss.phi_proper.ne_bot
        simpa only [smul_eq_mul] using
          hconv.2 (P.mem_domPhi_iff_ne_top.mp hy_dom) (P.mem_domPhi_iff_ne_top.mp hz_dom)
            (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hminw := isMinOn_univ_iff.mp hmin w
      rw [← EReal.coe_toReal hy_top (P.regSubproblemObj_ne_bot hAss a μ hx y),
        ← EReal.coe_toReal ((P.regSubproblemObj_ne_top_iff hAss a μ hx).mpr hw_dom)
          (P.regSubproblemObj_ne_bot hAss a μ hx w),
        EReal.coe_le_coe_iff,
        P.toReal_regSubproblemObj hAss a μ hx hy_dom,
        P.toReal_regSubproblemObj hAss a μ hx hw_dom] at hminw
      have hwy : w - y = t • (z - y) := by dsimp [w]; module
      have hqd := hquad_diff w y
      rw [hwy, real_inner_smul_right, map_smul, real_inner_smul_left, real_inner_smul_right] at hqd
      have hmul : 0 ≤ t * ((P.φ z).toReal - (P.φ y).toReal +
          ⟪P.gradF x + G (y - x), z - y⟫_ℝ + (t / 2) * ⟪z - y, G (z - y)⟫_ℝ) := by
        calc 0 ≤ (P.fReal x + ⟪P.gradF x, w - x⟫_ℝ + (1 / 2 : ℝ) * ⟪w - x, G (w - x)⟫_ℝ +
                (P.φ w).toReal) -
              (P.fReal x + ⟪P.gradF x, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪y - x, G (y - x)⟫_ℝ +
                (P.φ y).toReal) := sub_nonneg.mpr hminw
          _ = (P.φ w).toReal - (P.φ y).toReal +
                (t * ⟪P.gradF x + G (y - x), z - y⟫_ℝ +
                  (1 / 2 : ℝ) * (t * (t * ⟪z - y, G (z - y)⟫_ℝ))) := by
              linear_combination hqd
          _ ≤ ((1 - t) * (P.φ y).toReal + t * (P.φ z).toReal) - (P.φ y).toReal +
                (t * ⟪P.gradF x + G (y - x), z - y⟫_ℝ +
                  (1 / 2 : ℝ) * (t * (t * ⟪z - y, G (z - y)⟫_ℝ))) := by
              linarith [hphi_conv]
          _ = t * ((P.φ z).toReal - (P.φ y).toReal +
                ⟪P.gradF x + G (y - x), z - y⟫_ℝ + (t / 2) * ⟪z - y, G (z - y)⟫_ℝ) := by
              ring
      have hnn := nonneg_of_mul_nonneg_right hmul ht0
      rw [inner_add_left, real_inner_comm (z - y) (P.gradF x),
        real_inner_comm (z - y) (G (y - x))] at hnn
      rw [inner_sub_right, inner_neg_right]
      linarith
    have hlim : Tendsto (fun t : ℝ ↦ (P.φ z).toReal + (t / 2) * ⟪z - y, G (z - y)⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 ((P.φ z).toReal + (0 / 2) * ⟪z - y, G (z - y)⟫_ℝ)) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (P.φ y).toReal + ⟪z - y, -P.gradF x - G (y - x)⟫_ℝ ≤
          (P.φ z).toReal + (t / 2) * ⟪z - y, G (z - y)⟫_ℝ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hstep ht.1 ht.2
    simpa using ge_of_tendsto hlim hev

/-- The subproblem proximal residual vanishes at the exact subproblem minimizer when `x ∈ Ω`,
`1 ≤ a`, and `0 < μ`. -/
theorem CompositeProblem.subproblemRes_exactSubproblemSol_eq_zero (hAss : AssumptionGeneral P Ω)
    {a μ : ℝ} (ha : 1 ≤ a) (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    P.subproblemRes a μ x (P.exactSubproblemSol a μ x) = 0 := by
  rw [P.subproblemRes_eq_zero_iff_mem_subdifferential hAss,
    P.mem_subdifferential_iff_isMinOn_regSubproblemObj hAss ha hμ.le hx]
  exact P.exactSubproblemSol_isMinOn hAss ha hμ hx

/-- First-order subdifferential optimality condition at the exact subproblem minimizer when
`x ∈ Ω`, `1 ≤ a`, and `0 < μ`. -/
theorem CompositeProblem.exactSubproblemSol_fermat (hAss : AssumptionGeneral P Ω)
    {a μ : ℝ} (ha : 1 ≤ a) (hμ : 0 < μ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    -P.gradF x - (P.regG a μ x).toEuclideanLin (P.exactSubproblemSol a μ x - x) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ
        (P.exactSubproblemSol a μ x) :=
  (P.mem_subdifferential_iff_isMinOn_regSubproblemObj hAss ha hμ.le hx _).mpr
    (P.exactSubproblemSol_isMinOn hAss ha hμ hx)

lemma CompositeProblem.mem_domPhi_of_inexact (hAss : AssumptionGeneral P Ω)
    {α θ a τ μ : ℝ} {x xHat : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ P.domPhi) (hin : P.InexactCriterion α θ a τ μ x xHat) :
    xHat ∈ P.domPhi := by
  have hxΩ : x ∈ Ω := hAss.domPhi_subset_omega hx
  refine (P.regSubproblemObj_ne_top_iff hAss a μ hxΩ).mp ?_
  intro htop
  have hle := hin.2
  rw [htop, EReal.top_add_coe, top_le_iff] at hle
  exact (P.obj_ne_top_iff_mem_domPhi hAss).mpr hx hle

/-- Quadratic lower bound `(μ / 2) ‖xHat - x‖² ≤ pred(x, xHat)` for any inexact subproblem step
from `x ∈ dom φ` when `1 ≤ a`, `0 ≤ α`, and `0 ≤ μ`. -/
theorem CompositeProblem.le_pred_of_inexact (hAss : AssumptionGeneral P Ω)
    {α θ a τ μ : ℝ} (ha : 1 ≤ a) (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    {x xHat : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.domPhi)
    (hin : P.InexactCriterion α θ a τ μ x xHat) :
    (μ / 2) * ‖xHat - x‖ ^ 2 ≤ P.pred x xHat := by
  have hxΩ : x ∈ Ω := hAss.domPhi_subset_omega hx
  have hxHat : xHat ∈ P.domPhi := P.mem_domPhi_of_inexact hAss hx hin
  have hobj_x := P.obj_eq_coe_of_mem_domPhi hAss hx
  have hqhat_ne_top := (P.regSubproblemObj_ne_top_iff hAss a μ hxΩ).mpr hxHat
  have hq_ne_top := (P.quadSubproblemObj_ne_top_iff hAss hxΩ).mpr hxHat
  have hin2 := hin.2
  rw [← EReal.coe_toReal hqhat_ne_top (P.regSubproblemObj_ne_bot hAss a μ hxΩ xHat),
    ← EReal.coe_add, hobj_x, EReal.coe_le_coe_iff] at hin2
  have hAtA : ⟪xHat - x, (P.Aᵀ * P.A).toEuclideanLin (xHat - x)⟫_ℝ =
      ‖P.A.toEuclideanLin (xHat - x)‖ ^ 2 := by
    have h1 : (P.Aᵀ * P.A).toEuclideanLin (xHat - x) =
        P.Aᵀ.toEuclideanLin (P.A.toEuclideanLin (xHat - x)) := by
      ext i
      change ((P.Aᵀ * P.A) *ᵥ (xHat - x).ofLp) i = (P.Aᵀ *ᵥ (P.A *ᵥ (xHat - x).ofLp)) i
      rw [Matrix.mulVec_mulVec]
    rw [h1, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  have hgap : (P.regSubproblemObj a μ x xHat).toReal - (P.quadSubproblemObj x xHat).toReal =
      (1 / 2 : ℝ) * (P.regLambda a x * ‖P.A.toEuclideanLin (xHat - x)‖ ^ 2 +
        μ * ‖xHat - x‖ ^ 2) := by
    rw [P.toReal_regSubproblemObj hAss a μ hxΩ hxHat,
      P.toReal_quadSubproblemObj hAss hxΩ hxHat,
      P.regG_def, P.regH_def, ← Matrix.toEuclideanCLM_apply,
      map_add, map_add, map_smul, map_smul, map_one,
      add_apply, add_apply, smul_apply, smul_apply, one_apply_eq_self,
      Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
      inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hAtA]
    ring
  have hpred_eq : P.pred x xHat =
      (P.fReal x + (P.φ x).toReal) - (P.quadSubproblemObj x xHat).toReal := by
    conv_lhs =>
      rw [P.pred_def, hobj_x,
        ← EReal.coe_toReal hq_ne_top (P.quadSubproblemObj_ne_bot hAss hxΩ xHat),
        ← EReal.coe_sub, EReal.toReal_coe]
  have hlam : 0 ≤ P.regLambda a x := P.regLambda_nonneg (by linarith) x
  have haA : 0 ≤ P.regLambda a x * ‖P.A.toEuclideanLin (xHat - x)‖ ^ 2 :=
    mul_nonneg hlam (sq_nonneg _)
  have hαμ : 0 ≤ (α * μ / 2) * ‖xHat - x‖ ^ 2 := by positivity
  rw [hpred_eq]
  linarith [hin2, hgap, haA, hαμ]

/-- If an inexact subproblem candidate satisfies `xHat = x` with `θ < 1`, then `x` is
stationary. -/
theorem CompositeProblem.isStationary_of_eq_inexact (hAss : AssumptionGeneral P Ω)
    {α θ a τ μ : ℝ} (hθ : θ < 1) {x xHat : EuclideanSpace ℝ (Fin n)}
    (hin : P.InexactCriterion α θ a τ μ x xHat) (heq : xHat = x) : P.IsStationary x := by
  have hR := hin.1
  rw [heq, P.subproblemRes_self] at hR
  have hmin : min ‖P.proxRes x‖ (‖P.proxRes x‖ ^ (1 + τ)) ≤ ‖P.proxRes x‖ := min_le_left _ _
  have hle : ‖P.proxRes x‖ ≤ θ * ‖P.proxRes x‖ := by
    by_cases hθ0 : 0 ≤ θ
    · exact hR.trans (mul_le_mul_of_nonneg_left hmin hθ0)
    · have hmin0 : 0 ≤ min ‖P.proxRes x‖ (‖P.proxRes x‖ ^ (1 + τ)) :=
        le_min (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      have hneg : θ * min ‖P.proxRes x‖ (‖P.proxRes x‖ ^ (1 + τ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hθ0) hmin0
      have hzero : ‖P.proxRes x‖ = 0 := le_antisymm (hR.trans hneg) (norm_nonneg _)
      simp [hzero]
  have hr0 : ‖P.proxRes x‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖P.proxRes x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  exact (P.isStationary_iff_proxRes_eq_zero hAss).mpr (norm_eq_zero.mp hr0)

/-- Strict positivity `0 < pred(x, xHat)` for any inexact subproblem candidate at a non-stationary
point `x ∈ dom φ` when `θ < 1`, `1 ≤ a`, `0 ≤ α`, and `0 < μ`. -/
theorem CompositeProblem.pred_pos_of_not_isStationary (hAss : AssumptionGeneral P Ω)
    {α θ a τ μ : ℝ} (hθ : θ < 1) (ha : 1 ≤ a) (hα : 0 ≤ α) (hμ : 0 < μ)
    {x xHat : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.domPhi)
    (hin : P.InexactCriterion α θ a τ μ x xHat) (hnstat : ¬ P.IsStationary x) :
    0 < P.pred x xHat := by
  have hne : xHat ≠ x := fun heq ↦ hnstat (P.isStationary_of_eq_inexact hAss hθ hin heq)
  have hnorm_pos : 0 < ‖xHat - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlb := P.le_pred_of_inexact hAss ha hα hμ.le hx hin
  have hpos : 0 < (μ / 2) * ‖xHat - x‖ ^ 2 := by positivity
  exact hpos.trans_le hlb

end SubproblemProperties

section AlgorithmDefinitions

/-- Scalar parameter bundle for the inexact regularized proximal Newton method without line
search. -/
@[ext]
structure AlgorithmParams where
  /-- Primary acceptance ratio threshold `c₁ ∈ (0, 1)`. -/
  c1 : ℝ
  /-- Highly-successful acceptance ratio threshold `c₂ ∈ (c₁, 1)`. -/
  c2 : ℝ
  /-- Regularization decrease factor `σ₁ ∈ (0, 1)`. -/
  sigma1 : ℝ
  /-- Regularization increase factor `σ₂ > 1`. -/
  sigma2 : ℝ
  /-- Residual safeguard decrease factor `η ∈ (0, 1)`. -/
  eta : ℝ
  /-- Subproblem residual tolerance factor `θ ∈ (0, 1)`. -/
  theta : ℝ
  /-- Subproblem quadratic-model decrease factor `α ∈ (0, 1)`. -/
  alpha : ℝ
  /-- Negative-curvature shift multiplier `a ≥ 1`. -/
  a : ℝ
  /-- Lower bound `ν_min > 0` on the regularization factor `ν_k`. -/
  nuMin : ℝ
  /-- Initial regularization factor `ν_0 ∈ [ν_min, ν̄]`. -/
  nu0 : ℝ
  /-- Upper reset bound `ν̄ ≥ ν_0` on `ν_k` after successful steps. -/
  nuBar : ℝ
  /-- Residual exponent `δ ∈ (0, 1]`. -/
  delta : ℝ
  /-- Superlinear inexactness exponent `τ ≥ δ`. -/
  tau : ℝ
  /-- Predicted-reduction safeguard constant `p_min ∈ (0, 1/2)`. -/
  pMin : ℝ
  /-- Predicted-reduction exponent `κ > 1 + δ`. -/
  kappa : ℝ

/-- Positivity and ordering admissibility conditions on `AlgorithmParams`. -/
structure AlgorithmParams.Admissible (p : AlgorithmParams) : Prop where
  /-- `0 < c₁`. -/
  c1_pos : 0 < p.c1
  /-- `c₁ < 1`. -/
  c1_lt_one : p.c1 < 1
  /-- `c₁ < c₂`. -/
  c1_lt_c2 : p.c1 < p.c2
  /-- `c₂ < 1`. -/
  c2_lt_one : p.c2 < 1
  /-- `0 < σ₁`. -/
  sigma1_pos : 0 < p.sigma1
  /-- `σ₁ < 1`. -/
  sigma1_lt_one : p.sigma1 < 1
  /-- `1 < σ₂`. -/
  one_lt_sigma2 : 1 < p.sigma2
  /-- `0 < η`. -/
  eta_pos : 0 < p.eta
  /-- `η < 1`. -/
  eta_lt_one : p.eta < 1
  /-- `0 < θ`. -/
  theta_pos : 0 < p.theta
  /-- `θ < 1`. -/
  theta_lt_one : p.theta < 1
  /-- `0 < α`. -/
  alpha_pos : 0 < p.alpha
  /-- `α < 1`. -/
  alpha_lt_one : p.alpha < 1
  /-- `1 ≤ a`. -/
  one_le_a : 1 ≤ p.a
  /-- `0 < ν_min`. -/
  nuMin_pos : 0 < p.nuMin
  /-- `ν_min ≤ ν_0`. -/
  nuMin_le_nu0 : p.nuMin ≤ p.nu0
  /-- `ν_0 ≤ ν̄`. -/
  nu0_le_nuBar : p.nu0 ≤ p.nuBar
  /-- `0 < δ`. -/
  delta_pos : 0 < p.delta
  /-- `δ ≤ 1`. -/
  delta_le_one : p.delta ≤ 1
  /-- `δ ≤ τ`. -/
  delta_le_tau : p.delta ≤ p.tau
  /-- `0 < p_min`. -/
  pMin_pos : 0 < p.pMin
  /-- `p_min < 1/2`. -/
  pMin_lt_half : p.pMin < 1 / 2
  /-- `1 + δ < κ`. -/
  one_add_delta_lt_kappa : 1 + p.delta < p.kappa

/-- Iteration sequences of outer iterates `x^k`, inexact subproblem candidates `\hat x^k`, adaptive
scaling factors `ν_k`, safeguarded residuals `\overline r_k`, and regularization weights `μ_k`. -/
@[ext]
structure AlgorithmRun (m n : ℕ) where
  /-- Outer iterate sequence `{x^k}`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Inexact subproblem solution sequence `{\hat x^k}`. -/
  xHat : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Adaptive scaling factors `{ν_k}`. -/
  nu : ℕ → ℝ
  /-- Safeguarded decreasing residual reference `{\overline r_k}`. -/
  rBar : ℕ → ℝ
  /-- Subproblem regularization parameters `{μ_k}`. -/
  mu : ℕ → ℝ

/-- Trial step vector `d^k = \hat x^k - x^k`. -/
def AlgorithmRun.d {m n : ℕ} (run : AlgorithmRun m n) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  run.xHat k - run.x k

lemma AlgorithmRun.d_def {m n : ℕ} (run : AlgorithmRun m n) (k : ℕ) :
    run.d k = run.xHat k - run.x k := rfl

/-- Unsuccessful iteration predicate: either the predicted reduction fails the residual safeguard
or `ρ_k ≤ c₁`. -/
def IsUnsuccessful {m n : ℕ} (P : CompositeProblem m n) (p : AlgorithmParams)
    (run : AlgorithmRun m n) (k : ℕ) : Prop :=
  P.pred (run.x k) (run.xHat k) ≤
      p.pMin * (1 - p.theta) * ‖run.d k‖ *
        min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa) ∨
    P.rho (run.x k) (run.xHat k) ≤ p.c1

lemma isUnsuccessful_def {m n : ℕ} (P : CompositeProblem m n) (p : AlgorithmParams)
    (run : AlgorithmRun m n) (k : ℕ) :
    IsUnsuccessful P p run k =
      (P.pred (run.x k) (run.xHat k) ≤
          p.pMin * (1 - p.theta) * ‖run.d k‖ *
            min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa) ∨
        P.rho (run.x k) (run.xHat k) ≤ p.c1) := rfl

@[simp, grind =]
lemma isUnsuccessful_iff {m n : ℕ} (P : CompositeProblem m n) (p : AlgorithmParams)
    (run : AlgorithmRun m n) (k : ℕ) :
    IsUnsuccessful P p run k ↔
      P.pred (run.x k) (run.xHat k) ≤
          p.pMin * (1 - p.theta) * ‖run.d k‖ *
            min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa) ∨
        P.rho (run.x k) (run.xHat k) ≤ p.c1 := Iff.rfl

/-- Highly successful iteration predicate: step `k` is not unsuccessful and `c₂ < ρ_k`. -/
def IsHighlySuccessful {m n : ℕ} (P : CompositeProblem m n) (p : AlgorithmParams)
    (run : AlgorithmRun m n) (k : ℕ) : Prop :=
  ¬ IsUnsuccessful P p run k ∧ p.c2 < P.rho (run.x k) (run.xHat k)

lemma isHighlySuccessful_def {m n : ℕ} (P : CompositeProblem m n) (p : AlgorithmParams)
    (run : AlgorithmRun m n) (k : ℕ) :
    IsHighlySuccessful P p run k =
      (¬ IsUnsuccessful P p run k ∧ p.c2 < P.rho (run.x k) (run.xHat k)) := rfl

/-- Index set `\mathcal K` of iterations where the safeguarded residual decreases (`k = 0` or
`‖r(x^k)‖ ≤ η \overline r_{k-1}`). -/
def KSet {m n : ℕ} (P : CompositeProblem m n) (p : AlgorithmParams)
    (run : AlgorithmRun m n) : Set ℕ :=
  {0} ∪ {k : ℕ | 0 < k ∧ ‖P.proxRes (run.x k)‖ ≤ p.eta * run.rBar (k - 1)}

lemma kSet_def {m n : ℕ} (P : CompositeProblem m n) (p : AlgorithmParams)
    (run : AlgorithmRun m n) :
    KSet P p run =
      {0} ∪ {k : ℕ | 0 < k ∧ ‖P.proxRes (run.x k)‖ ≤ p.eta * run.rBar (k - 1)} := rfl

@[simp]
lemma zero_mem_KSet {m n : ℕ} (P : CompositeProblem m n) (p : AlgorithmParams)
    (run : AlgorithmRun m n) : 0 ∈ KSet P p run :=
  Or.inl rfl

@[simp, grind =]
lemma succ_mem_KSet_iff {m n : ℕ} (P : CompositeProblem m n) (p : AlgorithmParams)
    (run : AlgorithmRun m n) (k : ℕ) :
    k + 1 ∈ KSet P p run ↔ ‖P.proxRes (run.x (k + 1))‖ ≤ p.eta * run.rBar k := by
  rw [kSet_def]
  simp

/-- Predicate stating that `run` obeys the initialization and iteration update rules of the
inexact regularized proximal Newton method on `P` with parameters `p`. -/
structure AlgorithmRun.Follows {m n : ℕ} (P : CompositeProblem m n) (p : AlgorithmParams)
    (run : AlgorithmRun m n) : Prop where
  /-- `x^0 ∈ dom φ`. -/
  x0_mem_domPhi : run.x 0 ∈ P.domPhi
  /-- `ν_0 = p.nu0`. -/
  nu0_eq : run.nu 0 = p.nu0
  /-- `\overline r_0 = ‖r(x^0)‖`. -/
  rBar0_eq : run.rBar 0 = ‖P.proxRes (run.x 0)‖
  /-- `μ_0 = ν_0 \overline r_0^δ`. -/
  mu0_eq : run.mu 0 = run.nu 0 * run.rBar 0 ^ p.delta
  /-- Subproblem inexactness criterion at every iteration. -/
  inexact_step : ∀ k : ℕ,
    P.InexactCriterion p.alpha p.theta p.a p.tau (run.mu k) (run.x k) (run.xHat k)
  /-- Iterate rejection `x^{k+1} = x^k` on unsuccessful steps. -/
  x_succ_of_unsuccessful : ∀ k : ℕ,
    IsUnsuccessful P p run k → run.x (k + 1) = run.x k
  /-- Iterate acceptance `x^{k+1} = \hat x^k` on successful or highly successful steps. -/
  x_succ_of_not_unsuccessful : ∀ k : ℕ,
    ¬ IsUnsuccessful P p run k → run.x (k + 1) = run.xHat k
  /-- Regularization factor expansion `ν_{k+1} = σ_2 ν_k` on unsuccessful steps. -/
  nu_succ_of_unsuccessful : ∀ k : ℕ,
    IsUnsuccessful P p run k → run.nu (k + 1) = p.sigma2 * run.nu k
  /-- Regularization factor cap `ν_{k+1} = min(ν_k, \overline ν)` on moderately successful steps. -/
  nu_succ_of_successful : ∀ k : ℕ,
    ¬ IsUnsuccessful P p run k → P.rho (run.x k) (run.xHat k) ≤ p.c2 →
      run.nu (k + 1) = min (run.nu k) p.nuBar
  /-- Regularization factor contraction `ν_{k+1} = min(max(σ_1 ν_k, ν_{min}), \overline ν)` on
  highly successful steps. -/
  nu_succ_of_highlySuccessful : ∀ k : ℕ,
    IsHighlySuccessful P p run k →
      run.nu (k + 1) = min (max (p.sigma1 * run.nu k) p.nuMin) p.nuBar
  /-- Safeguarded residual update `\overline r_{k+1} = ‖r(x^{k+1})‖` when
  `‖r(x^{k+1})‖ ≤ η \overline r_k`. -/
  rBar_succ_of_le : ∀ k : ℕ,
    ‖P.proxRes (run.x (k + 1))‖ ≤ p.eta * run.rBar k →
      run.rBar (k + 1) = ‖P.proxRes (run.x (k + 1))‖
  /-- Safeguarded residual hold `\overline r_{k+1} = \overline r_k` when
  `η \overline r_k < ‖r(x^{k+1})‖`. -/
  rBar_succ_of_gt : ∀ k : ℕ,
    p.eta * run.rBar k < ‖P.proxRes (run.x (k + 1))‖ →
      run.rBar (k + 1) = run.rBar k
  /-- Regularization parameter update `μ_{k+1} = ν_{k+1} \overline r_{k+1}^δ`. -/
  mu_succ : ∀ k : ℕ, run.mu (k + 1) = run.nu (k + 1) * run.rBar (k + 1) ^ p.delta

end AlgorithmDefinitions

section BasicAlgorithmLemmas

namespace AlgorithmRun.Follows

variable {m n : ℕ} {P : CompositeProblem m n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {p : AlgorithmParams} {run : AlgorithmRun m n}

lemma x_mem_domPhi (hAss : AssumptionGeneral P Ω)
    (hrun : run.Follows P p) (k : ℕ) : run.x k ∈ P.domPhi := by
  induction k with
  | zero => exact hrun.x0_mem_domPhi
  | succ k ih =>
    by_cases hk : IsUnsuccessful P p run k
    · rw [hrun.x_succ_of_unsuccessful k hk]
      exact ih
    · rw [hrun.x_succ_of_not_unsuccessful k hk]
      exact P.mem_domPhi_of_inexact hAss ih (hrun.inexact_step k)

lemma xHat_mem_domPhi (hAss : AssumptionGeneral P Ω)
    (hrun : run.Follows P p) (k : ℕ) : run.xHat k ∈ P.domPhi :=
  P.mem_domPhi_of_inexact hAss (hrun.x_mem_domPhi hAss k) (hrun.inexact_step k)

lemma x_mem_omega (hAss : AssumptionGeneral P Ω)
    (hrun : run.Follows P p) (k : ℕ) : run.x k ∈ Ω :=
  hAss.domPhi_subset_omega (hrun.x_mem_domPhi hAss k)

lemma xHat_mem_omega (hAss : AssumptionGeneral P Ω)
    (hrun : run.Follows P p) (k : ℕ) : run.xHat k ∈ Ω :=
  hAss.domPhi_subset_omega (hrun.xHat_mem_domPhi hAss k)

lemma rBar_nonneg (hrun : run.Follows P p) (k : ℕ) : 0 ≤ run.rBar k := by
  induction k with
  | zero => rw [hrun.rBar0_eq]; exact norm_nonneg _
  | succ k ih =>
    rcases le_or_gt ‖P.proxRes (run.x (k + 1))‖ (p.eta * run.rBar k) with hle | hgt
    · rw [hrun.rBar_succ_of_le k hle]
      exact norm_nonneg _
    · rw [hrun.rBar_succ_of_gt k hgt]
      exact ih

lemma mu_eq (hrun : run.Follows P p) (k : ℕ) :
    run.mu k = run.nu k * run.rBar k ^ p.delta := by
  cases k with
  | zero => exact hrun.mu0_eq
  | succ k => exact hrun.mu_succ k

/-- The safeguarded residual sequence `{\overline r_k}` is monotonically nonincreasing. -/
theorem rBar_antitone (hpar : p.Admissible) (hrun : run.Follows P p) :
    Antitone run.rBar := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases le_or_gt ‖P.proxRes (run.x (k + 1))‖ (p.eta * run.rBar k) with hle | hgt
  · rw [hrun.rBar_succ_of_le k hle]
    exact hle.trans (mul_le_of_le_one_left (hrun.rBar_nonneg k) hpar.eta_lt_one.le)
  · rw [hrun.rBar_succ_of_gt k hgt]

/-- At every iteration `k`, `\overline r_k` dominates `‖r(x^j)‖` for at least one index `j ≤ k`. -/
theorem min_norm_proxRes_le_rBar (hrun : run.Follows P p) (k : ℕ) :
    ∃ j ≤ k, ‖P.proxRes (run.x j)‖ ≤ run.rBar k := by
  induction k with
  | zero => exact ⟨0, le_rfl, hrun.rBar0_eq.ge⟩
  | succ k ih =>
    rcases le_or_gt ‖P.proxRes (run.x (k + 1))‖ (p.eta * run.rBar k) with hle | hgt
    · rw [hrun.rBar_succ_of_le k hle]
      exact ⟨k + 1, le_rfl, le_rfl⟩
    · rw [hrun.rBar_succ_of_gt k hgt]
      obtain ⟨j, hj_le, hj⟩ := ih
      exact ⟨j, hj_le.trans (Nat.le_succ k), hj⟩

/-- Strict lower bound `η \overline r_k < ‖r(x^k)‖` whenever `r(x^j) ≠ 0` for all `j ≤ k`. -/
theorem eta_mul_rBar_lt_norm_proxRes (hpar : p.Admissible)
    (hrun : run.Follows P p) (k : ℕ)
    (hne : ∀ j ≤ k, P.proxRes (run.x j) ≠ 0) :
    p.eta * run.rBar k < ‖P.proxRes (run.x k)‖ := by
  induction k with
  | zero =>
    rw [hrun.rBar0_eq]
    have hpos : 0 < ‖P.proxRes (run.x 0)‖ := norm_pos_iff.mpr (hne 0 le_rfl)
    nlinarith [hpar.eta_lt_one]
  | succ k ih =>
    have hne_le : ∀ j ≤ k, P.proxRes (run.x j) ≠ 0 := fun j hj ↦
      hne j (hj.trans (Nat.le_succ k))
    have ihk := ih hne_le
    rcases le_or_gt ‖P.proxRes (run.x (k + 1))‖ (p.eta * run.rBar k) with hle | hgt
    · rw [hrun.rBar_succ_of_le k hle]
      have hpos : 0 < ‖P.proxRes (run.x (k + 1))‖ := norm_pos_iff.mpr (hne (k + 1) le_rfl)
      nlinarith [hpar.eta_lt_one]
    · rw [hrun.rBar_succ_of_gt k hgt]
      exact hgt

lemma rBar_pos_of_forall_ne_zero (hrun : run.Follows P p) (k : ℕ)
    (hne : ∀ j ≤ k, P.proxRes (run.x j) ≠ 0) : 0 < run.rBar k := by
  obtain ⟨j, hj_le, hj⟩ := hrun.min_norm_proxRes_le_rBar k
  exact lt_of_lt_of_le (norm_pos_iff.mpr (hne j hj_le)) hj

/-- Lower bound `ν_min ≤ ν_k` on the adaptive scaling factor for all `k : ℕ`. -/
theorem nuMin_le_nu (hpar : p.Admissible) (hrun : run.Follows P p) (k : ℕ) :
    p.nuMin ≤ run.nu k := by
  induction k with
  | zero => rw [hrun.nu0_eq]; exact hpar.nuMin_le_nu0
  | succ k ih =>
    by_cases hk : IsUnsuccessful P p run k
    · rw [hrun.nu_succ_of_unsuccessful k hk]
      have h1 : p.nuMin ≤ 1 * run.nu k := by simpa using ih
      exact h1.trans (mul_le_mul_of_nonneg_right hpar.one_lt_sigma2.le
        (hpar.nuMin_pos.le.trans ih))
    · rcases le_or_gt (P.rho (run.x k) (run.xHat k)) p.c2 with hrho | hrho
      · rw [hrun.nu_succ_of_successful k hk hrho]
        exact le_min ih (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar)
      · rw [hrun.nu_succ_of_highlySuccessful k ⟨hk, hrho⟩]
        exact le_min (le_max_right _ _) (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar)

lemma nu_pos (hpar : p.Admissible) (hrun : run.Follows P p) (k : ℕ) :
    0 < run.nu k :=
  hpar.nuMin_pos.trans_le (hrun.nuMin_le_nu hpar k)

lemma mu_nonneg (hpar : p.Admissible) (hrun : run.Follows P p) (k : ℕ) :
    0 ≤ run.mu k := by
  rw [hrun.mu_eq]
  exact mul_nonneg (hrun.nu_pos hpar k).le (Real.rpow_nonneg (hrun.rBar_nonneg k) _)

lemma mu_pos_of_forall_ne_zero (hpar : p.Admissible) (hrun : run.Follows P p)
    (k : ℕ) (hne : ∀ j ≤ k, P.proxRes (run.x j) ≠ 0) : 0 < run.mu k := by
  rw [hrun.mu_eq]
  exact mul_pos (hrun.nu_pos hpar k)
    (Real.rpow_pos_of_pos (hrun.rBar_pos_of_forall_ne_zero k hne) _)

lemma rBar_eq_zero_of_proxRes_eq_zero (hpar : p.Admissible)
    (hrun : run.Follows P p) {j : ℕ} (hj : P.proxRes (run.x j) = 0) :
    run.rBar j = 0 := by
  cases j with
  | zero => rw [hrun.rBar0_eq, hj, norm_zero]
  | succ m =>
    have hcond : ‖P.proxRes (run.x (m + 1))‖ ≤ p.eta * run.rBar m := by
      rw [hj, norm_zero]
      exact mul_nonneg hpar.eta_pos.le (hrun.rBar_nonneg m)
    rw [hrun.rBar_succ_of_le m hcond, hj, norm_zero]

/-- On an unsuccessful step `k`, `x^{k+1} = x^k`, `ν_{k+1} = σ₂ ν_k > ν_k`, and
`μ_{k+1} = σ₂ μ_k`. -/
theorem unsuccessful_step_prop (hpar : p.Admissible) (hrun : run.Follows P p)
    {k : ℕ} (hk : IsUnsuccessful P p run k) :
    run.x (k + 1) = run.x k ∧ run.nu (k + 1) = p.sigma2 * run.nu k ∧
      run.nu k < run.nu (k + 1) ∧ run.mu (k + 1) = p.sigma2 * run.mu k := by
  have hx : run.x (k + 1) = run.x k := hrun.x_succ_of_unsuccessful k hk
  have hnu : run.nu (k + 1) = p.sigma2 * run.nu k := hrun.nu_succ_of_unsuccessful k hk
  have hnu_gt : run.nu k < run.nu (k + 1) := by
    rw [hnu]
    nlinarith [hpar.one_lt_sigma2, hrun.nu_pos hpar k]
  have hrBar : run.rBar (k + 1) = run.rBar k := by
    by_cases hr0 : run.rBar k = 0
    · exact (le_antisymm (hr0 ▸ hrun.rBar_antitone hpar (Nat.le_succ k))
        (hrun.rBar_nonneg _)).trans hr0.symm
    · have hne_all : ∀ j ≤ k, P.proxRes (run.x j) ≠ 0 := fun j hj heq ↦ by
        have hrk : run.rBar k ≤ 0 :=
          (hrun.rBar_antitone hpar hj).trans_eq (hrun.rBar_eq_zero_of_proxRes_eq_zero hpar heq)
        exact hr0 (le_antisymm hrk (hrun.rBar_nonneg k))
      have hgt : p.eta * run.rBar k < ‖P.proxRes (run.x (k + 1))‖ := by
        rw [hx]
        exact hrun.eta_mul_rBar_lt_norm_proxRes hpar k hne_all
      exact hrun.rBar_succ_of_gt k hgt
  have hmu : run.mu (k + 1) = p.sigma2 * run.mu k := by
    rw [hrun.mu_eq, hrun.mu_eq, hnu, hrBar]
    ring
  exact ⟨hx, hnu, hnu_gt, hmu⟩

/-- Strict regularization growth `μ_k < μ_{k+1}` on an unsuccessful step when `r(x^j) ≠ 0`
for all `j ≤ k`. -/
theorem mu_lt_mu_succ_of_unsuccessful (hpar : p.Admissible)
    (hrun : run.Follows P p) {k : ℕ} (hk : IsUnsuccessful P p run k)
    (hne : ∀ j ≤ k, P.proxRes (run.x j) ≠ 0) :
    run.mu k < run.mu (k + 1) := by
  rw [(hrun.unsuccessful_step_prop hpar hk).2.2.2]
  nlinarith [hpar.one_lt_sigma2, hrun.mu_pos_of_forall_ne_zero hpar k hne]

/-- On a successful or highly successful step `k`, `x^{k+1} = \hat x^k`, `ν_{k+1} ≤ ν_k`, and
`μ_{k+1} ≤ μ_k`. -/
theorem not_unsuccessful_step_prop (hpar : p.Admissible) (hrun : run.Follows P p)
    {k : ℕ} (hk : ¬ IsUnsuccessful P p run k) :
    run.x (k + 1) = run.xHat k ∧ run.nu (k + 1) ≤ run.nu k ∧
      run.mu (k + 1) ≤ run.mu k := by
  have hx : run.x (k + 1) = run.xHat k := hrun.x_succ_of_not_unsuccessful k hk
  have hnu : run.nu (k + 1) ≤ run.nu k := by
    rcases le_or_gt (P.rho (run.x k) (run.xHat k)) p.c2 with hrho | hrho
    · rw [hrun.nu_succ_of_successful k hk hrho]
      exact min_le_left _ _
    · rw [hrun.nu_succ_of_highlySuccessful k ⟨hk, hrho⟩]
      refine (min_le_left _ _).trans (max_le ?_ (hrun.nuMin_le_nu hpar k))
      nlinarith [hpar.sigma1_lt_one, hrun.nu_pos hpar k]
  have hmu : run.mu (k + 1) ≤ run.mu k := by
    rw [hrun.mu_eq, hrun.mu_eq]
    have hrpow : run.rBar (k + 1) ^ p.delta ≤ run.rBar k ^ p.delta :=
      Real.rpow_le_rpow (hrun.rBar_nonneg _) ((hrun.rBar_antitone hpar) (Nat.le_succ k))
        hpar.delta_pos.le
    exact mul_le_mul hnu hrpow (Real.rpow_nonneg (hrun.rBar_nonneg _) _) (hrun.nu_pos hpar k).le
  exact ⟨hx, hnu, hmu⟩

lemma obj_antitone (hAss : AssumptionGeneral P Ω) (hpar : p.Admissible)
    (hrun : run.Follows P p) :
    Antitone (fun k ↦ (P.obj (run.x k)).toReal) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  by_cases hk : IsUnsuccessful P p run k
  · rw [(hrun.unsuccessful_step_prop hpar hk).1]
  · have hx_succ := (hrun.not_unsuccessful_step_prop hpar hk).1
    rw [isUnsuccessful_iff, not_or] at hk
    have hmin_nn : 0 ≤ p.pMin * (1 - p.theta) * ‖run.d k‖ *
        min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa) := by
      have h1 : 0 ≤ 1 - p.theta := sub_nonneg.mpr hpar.theta_lt_one.le
      have h2 : 0 ≤ min ‖P.proxRes (run.x k)‖ (‖P.proxRes (run.x k)‖ ^ p.kappa) :=
        le_min (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      exact mul_nonneg (mul_nonneg (mul_nonneg hpar.pMin_pos.le h1) (norm_nonneg _)) h2
    have hpred_pos : 0 < P.pred (run.x k) (run.xHat k) := lt_of_le_of_lt hmin_nn (lt_of_not_ge hk.1)
    have hrho_gt : p.c1 < P.rho (run.x k) (run.xHat k) := lt_of_not_ge hk.2
    rw [P.rho_def, lt_div_iff₀ hpred_pos] at hrho_gt
    have hared_pos : 0 < P.ared (run.x k) (run.xHat k) :=
      (mul_pos hpar.c1_pos hpred_pos).trans hrho_gt
    have hx_dom := hrun.x_mem_domPhi hAss k
    have hxHat_dom := hrun.xHat_mem_domPhi hAss k
    have hared_eq : P.ared (run.x k) (run.xHat k) =
        (P.obj (run.x k)).toReal - (P.obj (run.xHat k)).toReal := by
      conv_lhs =>
        rw [P.ared_def, P.obj_eq_coe_of_mem_domPhi hAss hx_dom,
          P.obj_eq_coe_of_mem_domPhi hAss hxHat_dom, ← EReal.coe_sub, EReal.toReal_coe]
      rw [P.toReal_obj_of_mem_domPhi hAss hx_dom, P.toReal_obj_of_mem_domPhi hAss hxHat_dom]
    rw [hx_succ]
    linarith

lemma nu_le_nuBar_of_not_unsuccessful (hrun : run.Follows P p) {k : ℕ}
    (hk : ¬ IsUnsuccessful P p run k) :
    run.nu (k + 1) ≤ p.nuBar := by
  rcases le_or_gt (P.rho (run.x k) (run.xHat k)) p.c2 with hrho | hrho
  · rw [hrun.nu_succ_of_successful k hk hrho]
    exact min_le_right _ _
  · rw [hrun.nu_succ_of_highlySuccessful k ⟨hk, hrho⟩]
    exact min_le_right _ _

/-- For any positive index `k ∈ \mathcal K`, `‖r(x^k)‖ ≤ η \overline r_{k-1}`,
`\overline r_k = ‖r(x^k)‖`, and `μ_k ≤ \overline ν ‖r(x^k)‖^δ`; if `r(x^j) ≠ 0` for all `j < k`,
then step `k - 1` is accepted and `ν_k ≤ \overline ν`. -/
theorem mem_KSet_props (hpar : p.Admissible) (hrun : run.Follows P p)
    {k : ℕ} (hk : k ∈ KSet P p run) (hk_pos : 0 < k) :
    ‖P.proxRes (run.x k)‖ ≤ p.eta * run.rBar (k - 1) ∧
      run.rBar k = ‖P.proxRes (run.x k)‖ ∧
      run.mu k ≤ p.nuBar * ‖P.proxRes (run.x k)‖ ^ p.delta ∧
      ((∀ j < k, P.proxRes (run.x j) ≠ 0) →
        ¬ IsUnsuccessful P p run (k - 1) ∧ run.nu k ≤ p.nuBar) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  rw [succ_mem_KSet_iff] at hk
  have hrBar : run.rBar (m + 1) = ‖P.proxRes (run.x (m + 1))‖ := hrun.rBar_succ_of_le m hk
  have hcond : (∀ j < m + 1, P.proxRes (run.x j) ≠ 0) →
      ¬ IsUnsuccessful P p run m ∧ run.nu (m + 1) ≤ p.nuBar := fun hne ↦ by
    have hnot : ¬ IsUnsuccessful P p run m := by
      intro huns
      have hx := (hrun.unsuccessful_step_prop hpar huns).1
      have hlt := hrun.eta_mul_rBar_lt_norm_proxRes hpar m
        (fun j hj ↦ hne j (Nat.lt_succ_of_le hj))
      rw [hx] at hk
      linarith
    exact ⟨hnot, hrun.nu_le_nuBar_of_not_unsuccessful hnot⟩
  have hmu : run.mu (m + 1) ≤ p.nuBar * ‖P.proxRes (run.x (m + 1))‖ ^ p.delta := by
    by_cases hne : ∀ j < m + 1, P.proxRes (run.x j) ≠ 0
    · rw [hrun.mu_eq, hrBar]
      exact mul_le_mul_of_nonneg_right (hcond hne).2 (Real.rpow_nonneg (norm_nonneg _) _)
    · push Not at hne
      obtain ⟨j, hj_lt, hj0⟩ := hne
      have hrBar_m : run.rBar m = 0 := le_antisymm
        ((hrun.rBar_antitone hpar (Nat.le_of_lt_succ hj_lt)).trans_eq
          (hrun.rBar_eq_zero_of_proxRes_eq_zero hpar hj0)) (hrun.rBar_nonneg m)
      have hrBar_s : run.rBar (m + 1) = 0 := le_antisymm
        ((hrun.rBar_antitone hpar (Nat.le_succ m)).trans_eq hrBar_m) (hrun.rBar_nonneg (m + 1))
      have hmu0 : run.mu (m + 1) = 0 := by
        rw [hrun.mu_eq, hrBar_s, Real.zero_rpow hpar.delta_pos.ne', mul_zero]
      rw [hmu0]
      exact mul_nonneg (hpar.nuMin_pos.le.trans (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar))
        (Real.rpow_nonneg (norm_nonneg _) _)
  exact ⟨hk, hrBar, hmu, hcond⟩

/-- Geometric decay `\overline r_{k₂} ≤ η \overline r_{k₁}` across indices `k₁ < k₂` with
`k₂ ∈ \mathcal K`. -/
theorem rBar_kSet_succ_le (hpar : p.Admissible) (hrun : run.Follows P p)
    {k₁ k₂ : ℕ} (hk₂ : k₂ ∈ KSet P p run) (hlt : k₁ < k₂) :
    run.rBar k₂ ≤ p.eta * run.rBar k₁ := by
  have hk₂_pos : 0 < k₂ := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hmem := hrun.mem_KSet_props hpar hk₂ hk₂_pos
  have hk₁_le : k₁ ≤ k₂ - 1 := Nat.le_pred_of_lt hlt
  have hr_mono := hrun.rBar_antitone hpar hk₁_le
  rw [hmem.2.1]
  exact hmem.1.trans (mul_le_mul_of_nonneg_left hr_mono hpar.eta_pos.le)

/-- When `r(x^k) ≠ 0` for all `k`, infinitude of `\mathcal K`, infinitude of `\mathcal K` with
`‖r(x^k)‖ → 0` along `\mathcal K`, and `\liminf_{k → ∞} ‖r(x^k)‖ = 0` (in `EReal`) are
equivalent. -/
theorem tfae_KSet_infinite (hpar : p.Admissible) (hrun : run.Follows P p)
    (hnonstat : ∀ k : ℕ, P.proxRes (run.x k) ≠ 0) :
    List.TFAE
      [(KSet P p run).Infinite,
       (KSet P p run).Infinite ∧ Tendsto (fun k ↦ ‖P.proxRes (run.x k)‖)
         (atTop ⊓ Filter.principal (KSet P p run)) (𝓝 0),
       Filter.liminf (fun k ↦ (‖P.proxRes (run.x k)‖ : EReal)) atTop = 0] := by
  have h12 : (KSet P p run).Infinite →
      (KSet P p run).Infinite ∧ Tendsto (fun k ↦ ‖P.proxRes (run.x k)‖)
        (atTop ⊓ Filter.principal (KSet P p run)) (𝓝 0) := by
    intro hinf
    refine ⟨hinf, ?_⟩
    have heta_pow : Tendsto (fun i : ℕ ↦ p.eta ^ i * run.rBar 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hpar.eta_pos.le
        hpar.eta_lt_one).mul_const (run.rBar 0)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp heta_pow ε hε).exists_forall_of_atTop
    have hN' : p.eta ^ N * run.rBar 0 < ε := by
      have hNN := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (pow_nonneg hpar.eta_pos.le _) (hrun.rBar_nonneg 0))] at hNN
      exact hNN
    let enum : ℕ → ℕ := Nat.nth (· ∈ KSet P p run)
    have henum_mem : ∀ i : ℕ, enum i ∈ KSet P p run := fun i ↦
      Nat.nth_mem_of_infinite hinf i
    have henum_mono : StrictMono enum := Nat.nth_strictMono hinf
    have hrBar_enum : ∀ i : ℕ, run.rBar (enum i) ≤ p.eta ^ i * run.rBar 0 := by
      intro i
      induction i with
      | zero =>
        simpa [pow_zero, one_mul] using hrun.rBar_antitone hpar (Nat.zero_le (enum 0))
      | succ i ih =>
        have hstep := hrun.rBar_kSet_succ_le hpar (henum_mem (i + 1))
          (henum_mono (Nat.lt_succ_self i))
        calc run.rBar (enum (i + 1))
            ≤ p.eta * run.rBar (enum i) := hstep
          _ ≤ p.eta * (p.eta ^ i * run.rBar 0) := mul_le_mul_of_nonneg_left ih hpar.eta_pos.le
          _ = p.eta ^ (i + 1) * run.rBar 0 := by rw [pow_succ']; ring
    have hev_ge : ∀ᶠ k in atTop ⊓ Filter.principal (KSet P p run),
        max 1 (enum N) ≤ k ∧ k ∈ KSet P p run := by
      rw [Filter.eventually_inf_principal]
      refine Filter.eventually_atTop.mpr ⟨max 1 (enum N), fun k hk hkmem ↦ ⟨hk, hkmem⟩⟩
    refine hev_ge.mono fun k ⟨hk_ge, hkmem⟩ ↦ ?_
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hk_ge)
    have hkenum : enum N ≤ k := (le_max_right 1 _).trans hk_ge
    have hrk : ‖P.proxRes (run.x k)‖ = run.rBar k :=
      (hrun.mem_KSet_props hpar hkmem hk_pos).2.1.symm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hrk]
    exact ((hrun.rBar_antitone hpar hkenum).trans (hrBar_enum N)).trans_lt hN'
  have h23 : ((KSet P p run).Infinite ∧ Tendsto (fun k ↦ ‖P.proxRes (run.x k)‖)
      (atTop ⊓ Filter.principal (KSet P p run)) (𝓝 0)) →
      Filter.liminf (fun k ↦ (‖P.proxRes (run.x k)‖ : EReal)) atTop = 0 := by
    rintro ⟨hinf, htend⟩
    have hge0 : 0 ≤ Filter.liminf (fun k ↦ (‖P.proxRes (run.x k)‖ : EReal)) atTop := by
      rw [← EReal.coe_zero]
      exact Filter.le_liminf_of_le (by isBoundedDefault)
        (Filter.Eventually.of_forall fun _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _))
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        Filter.liminf (fun k ↦ (‖P.proxRes (run.x k)‖ : EReal)) atTop ≤ (ε : EReal) := by
      intro ε hε
      have hev := Metric.tendsto_nhds.mp htend ε hε
      rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      have hfreq : ∃ᶠ k in atTop, (‖P.proxRes (run.x k)‖ : EReal) ≤ (ε : EReal) := by
        rw [Filter.frequently_atTop]
        intro a
        obtain ⟨k, hkmem, hkle⟩ := hinf.exists_gt (max a N)
        refine ⟨k, le_trans (le_max_left _ _) hkle.le, EReal.coe_le_coe_iff.mpr ?_⟩
        have hdist := hN k (le_trans (le_max_right _ _) hkle.le) hkmem
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
        exact hdist.le
      exact Filter.liminf_le_of_frequently_le hfreq (by isBoundedDefault)
    cases hL : Filter.liminf (fun k ↦ (‖P.proxRes (run.x k)‖ : EReal)) atTop with
    | bot => rw [hL] at hge0; exact absurd hge0 (by simp)
    | top =>
      have htop := hle_eps 1 zero_lt_one
      rw [hL, top_le_iff] at htop
      exact absurd htop (EReal.coe_ne_top 1)
    | coe r =>
      have hr0 : 0 ≤ r := by simpa [hL] using hge0
      have hr_le : r ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
        rw [zero_add]
        simpa [hL] using hle_eps ε hε
      rw [le_antisymm hr_le hr0, EReal.coe_zero]
  have h31 : Filter.liminf (fun k ↦ (‖P.proxRes (run.x k)‖ : EReal)) atTop = 0 →
      (KSet P p run).Infinite := by
    intro hlim
    by_contra hfin
    obtain ⟨kBar, hkBar⟩ := (Set.not_infinite.mp hfin).bddAbove
    have hrBar_const : ∀ k, kBar ≤ k → run.rBar k = run.rBar kBar := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => rfl
      | succ d ih =>
        have hk_not : kBar + d + 1 ∉ KSet P p run := fun hmem ↦ by
          have := hkBar hmem; omega
        rw [succ_mem_KSet_iff, not_le] at hk_not
        rw [← add_assoc, hrun.rBar_succ_of_gt (kBar + d) hk_not, ih (Nat.le_add_right _ _)]
    have hlb : ((p.eta * run.rBar kBar : ℝ) : EReal) ≤
        Filter.liminf (fun k ↦ (‖P.proxRes (run.x k)‖ : EReal)) atTop := by
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      rw [Filter.eventually_atTop]
      refine ⟨kBar, fun k hk ↦ EReal.coe_le_coe_iff.mpr ?_⟩
      rw [← hrBar_const k hk]
      exact (hrun.eta_mul_rBar_lt_norm_proxRes hpar k (fun j _ ↦ hnonstat j)).le
    have hpos : (0 : EReal) < ((p.eta * run.rBar kBar : ℝ) : EReal) :=
      EReal.coe_pos.mpr
        (mul_pos hpar.eta_pos (hrun.rBar_pos_of_forall_ne_zero kBar (fun j _ ↦ hnonstat j)))
    rw [hlim] at hlb
    exact not_lt_of_ge hlb hpos
  refine List.tfae_of_forall (b := (KSet P p run).Infinite) fun a ha ↦ ?_
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Iff.rfl
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨fun h ↦ h31 (h23 h), h12⟩
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨h31, fun h ↦ h23 (h12 h)⟩

end AlgorithmRun.Follows

end BasicAlgorithmLemmas

end Papers.arxiv_2404_02635

end
