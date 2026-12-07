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

public import Papers.arxiv_2408_09661.SBAL

import PaperLib.Analysis.Calculus.StrongRademacher
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# SBAL Jacobian Factorization, Uniform Nonsingularity, and Residual Bounds

Continuous differentiability and exact block-upper-triangular Jacobian factorization of
$C^{r,\rho}$, uniform punctured-ball bounded invertibility of $\nabla_{(y,s)} C^{r,\rho}$ and
$\tilde{B}^{r,\rho}$ under lower-level strong regularity, and KKT residual bounds with dimensional
factor $\sqrt{m}$.

## Source correspondence

- `arXiv:2408.09661v2`, Section 3.1 (`\label{gamma-inverse}`, lines 1330-1442, 1524-1592).
- `arXiv:2408.09661v2`, Section 3.2 (`\label{constrainterr}`, lines 1819-1894).

## Formalization Notes

- In `arXiv:2408.09661v2`, Section 3.2, Lemma 3.2 (`\label{constrainterr}`, line 1825) and
  `\label{bou1}` (line 1857), coordinatewise bounds
  $0 \le z_i^{y,u} + g_i(x, y(x)) \le \sqrt{r\rho}$ are summed in Euclidean norm without $\sqrt{m}$,
  stating $\|z^{y,u} + g(x, y(x))\| \le \sqrt{r\rho}$ and
  $\|C^{r,\rho}(x, y(x), u(x))\| \le (1 + m C / \rho)\sqrt{r\rho}$. For $m \ge 2$, the sharp bound
  is $\|C^{r,\rho}(x, y(x), u(x))\| \le (\sqrt{m} + m C / \rho)\sqrt{r\rho}$
  (`norm_sbalMapC_le_of_isLowerKKT`), with an explicit $m = 2$ counterexample in
  `exists_counterexample_lemma_3_2`. All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators
open scoped Gradient

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev YS (l m : ℕ) := WithLp 2 (Euc l × Euc m)

namespace BilevelProblem

variable {d l m p q : ℕ}

/-! ### Section 1: Smoothness and Block-Triangular Jacobian Factorization -/

section SliceHelpers
variable {A B C D E₁ E₂ : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private noncomputable def pairLP (A : D →L[ℝ] E₁) (B : D →L[ℝ] E₂) : D →L[ℝ] WithLp 2 (E₁ × E₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp (A.prod B)

private lemma fderiv_sliceY_eq {Φ : WithLp 2 (A × B) → C} {k : WithTop ℕ∞} (hΦ : ContDiff ℝ k Φ)
    (hk : k ≠ 0) : (fun ab : WithLp 2 (A × B) ↦
        fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (ab.ofLp.1, b'))) ab.ofLp.2) =
      ⇑((ContinuousLinearMap.compL ℝ B (WithLp 2 (A × B)) C).flip (pairLP 0 (.id ℝ B))) ∘
        fderiv ℝ Φ :=
  funext fun ab ↦ ((hΦ.differentiable hk ab).hasFDerivAt.comp ab.ofLp.2
    ((WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm.hasFDerivAt.comp ab.ofLp.2
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)))).fderiv

private lemma contDiff_sliceY {Φ : WithLp 2 (A × B) → C} (hΦ : ContDiff ℝ 2 Φ) : ContDiff ℝ 1
    (fun ab : WithLp 2 (A × B) ↦ fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (ab.ofLp.1, b'))) ab.ofLp.2) :=
  (fderiv_sliceY_eq hΦ (by norm_num)).symm ▸
    ((ContinuousLinearMap.compL ℝ B (WithLp 2 (A × B)) C).flip (pairLP 0 (.id ℝ B))).contDiff.comp
      (hΦ.fderiv_right (m := 1) (by norm_num))

private lemma diffAt_sliceY {Φ : WithLp 2 (A × B) → C} (hΦ : ContDiff ℝ 1 Φ) (a : A) (b : B) :
    DifferentiableAt ℝ (fun b' ↦ Φ (WithLp.toLp 2 (a, b'))) b :=
  ((hΦ.differentiable one_ne_zero (WithLp.toLp 2 (a, b))).hasFDerivAt.comp b
    ((WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm.hasFDerivAt.comp b
      ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)))).differentiableAt

private lemma diffAt_sliceX {Φ : WithLp 2 (A × B) → C} (hΦ : ContDiff ℝ 1 Φ) (a : A) (b : B) :
    DifferentiableAt ℝ (fun a' ↦ Φ (WithLp.toLp 2 (a', b))) a :=
  ((hΦ.differentiable one_ne_zero (WithLp.toLp 2 (a, b))).hasFDerivAt.comp a
    ((WithLp.prodContinuousLinearEquiv 2 ℝ A B).symm.hasFDerivAt.comp a
      ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)))).differentiableAt
end SliceHelpers

private lemma contDiff_grad_lowerObj_y (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) :
    ContDiff ℝ 1 (fun xy : WithLp 2 (Euc d × Euc l) ↦ ∇ (P.lowerObj xy.ofLp.1) xy.ofLp.2) :=
  (InnerProductSpace.toDual ℝ (Euc l)).symm.toLinearIsometry.contDiff.comp
    (contDiff_sliceY (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.1)

private lemma contDiff_grad_lowerIneq_y (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) (i : Fin m) :
    ContDiff ℝ 1 (fun xy : WithLp 2 (Euc d × Euc l) ↦
      ∇ (fun y' ↦ P.lowerIneq xy.ofLp.1 y' i) xy.ofLp.2) :=
  (InnerProductSpace.toDual ℝ (Euc l)).symm.toLinearIsometry.contDiff.comp (contDiff_sliceY
    ((EuclideanSpace.proj i : Euc m →L[ℝ] ℝ).contDiff.comp
      (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2))

/-- Global $C^1$ smoothness of $(x, y, s) \mapsto C^{r,\rho}(x, y, s)$ when $r > 0, \rho > 0$. -/
theorem contDiff_sbalMapC (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hsmooth : P.HasStandingSmoothness) :
    ContDiff ℝ 1
      (fun xys : WithLp 2 (EuclideanSpace ℝ (Fin d) ×
          WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) ↦
        P.sbalMapC r ρ xys.ofLp.1 xys.ofLp.2.ofLp.1 xys.ofLp.2.ofLp.2) := by
  let E := WithLp 2 (Euc d × YS l m)
  let pXY : E →L[ℝ] WithLp 2 (Euc d × Euc l) :=
    pairLP (WithLp.fstL 2 ℝ _ _) ((WithLp.fstL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _))
  let πS : Fin m → E →L[ℝ] ℝ := fun i ↦
    (EuclideanSpace.proj i : _ →L[ℝ] ℝ).comp ((WithLp.sndL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _))
  have hg (i) : ContDiff ℝ 1 (fun xys : E ↦ P.lowerIneq xys.ofLp.1 xys.ofLp.2.ofLp.1 i) :=
    (((EuclideanSpace.proj i : Euc m →L[ℝ] ℝ).contDiff.comp
      (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2).of_le (m := 1) (by norm_num)).comp
      pXY.contDiff
  have hz (i) : ContDiff ℝ 1
      (fun xys : E ↦ P.sbalZ r ρ xys.ofLp.1 xys.ofLp.2.ofLp.1 xys.ofLp.2.ofLp.2 i) := by
    have ht : ContDiff ℝ 1 (fun xys : E ↦
        ρ * xys.ofLp.2.ofLp.2 i + P.lowerIneq xys.ofLp.1 xys.ofLp.2.ofLp.1 i) :=
      (contDiff_const.mul (πS i).contDiff).add (hg i)
    simp_rw [P.sbalZ_apply]
    exact contDiff_const.mul ((contDiff_iff_contDiffAt.mpr fun _ ↦
      ((ht.pow 2).add (contDiff_const : ContDiff ℝ 1 _)).contDiffAt.sqrt (by positivity)).sub ht)
  have hκ (i) : ContDiff ℝ 1 (fun xys : E ↦
      P.sbalKappa r ρ xys.ofLp.1 xys.ofLp.2.ofLp.1 xys.ofLp.2.ofLp.2 i) := by
    simp_rw [P.sbalKappa_apply]; exact ((hz i).add (hg i)).add (contDiff_const.mul (πS i).contDiff)
  have hphi : ContDiff ℝ 1 (fun xys : E ↦ P.sbalPhi r ρ xys.ofLp.1 xys.ofLp.2.ofLp.1
      xys.ofLp.2.ofLp.2) := by
    simp_rw [P.sbalPhi_def]; exact ((P.contDiff_grad_lowerObj_y hsmooth).comp pXY.contDiff).add
      (ContDiff.sum fun i _ ↦ ((hκ i).div_const ρ).smul
        ((P.contDiff_grad_lowerIneq_y hsmooth i).comp pXY.contDiff))
  have hpsi : ContDiff ℝ 1 (fun xys : E ↦ P.sbalPsi r ρ xys.ofLp.1 xys.ofLp.2.ofLp.1
      xys.ofLp.2.ofLp.2) := by
    simp_rw [P.sbalPsi_def]
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr hz)).add
      (((P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2.of_le (m := 1) (by norm_num)).comp
        pXY.contDiff)
  simp_rw [P.sbalMapC_def]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.contDiff.comp (hphi.prodMk hpsi)

/-- Pointwise $C^1$ smoothness of $(x, (y, s)) \mapsto C^{r,\rho}(x, y, s)$ for $r, \rho > 0$. -/
theorem contDiffAt_sbalMapC (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hsmooth : P.HasStandingSmoothness)
    (x : EuclideanSpace ℝ (Fin d))
    (ys : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) :
    ContDiffAt ℝ 1
      (fun xys : EuclideanSpace ℝ (Fin d) ×
          WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ↦
        P.sbalMapC r ρ xys.1 xys.2.ofLp.1 xys.2.ofLp.2) (x, ys) :=
  ((P.contDiff_sbalMapC hr hρ hsmooth).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.contDiff).contDiffAt

/-- Diagonal scaling entries $d_i^{r,\rho}(x, y, s) = (\rho z_i + \kappa_i) / (z_i + \kappa_i)$. -/
noncomputable def sbalScaleDiag (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ℝ :=
  (ρ * P.sbalZ r ρ x y s i + P.sbalKappa r ρ x y s i) /
    (P.sbalZ r ρ x y s i + P.sbalKappa r ρ x y s i)

theorem sbalScaleDiag_def (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    P.sbalScaleDiag r ρ x y s i =
      (ρ * P.sbalZ r ρ x y s i + P.sbalKappa r ρ x y s i) /
        (P.sbalZ r ρ x y s i + P.sbalKappa r ρ x y s i) := by rfl

/-- Convex-combination bounds $\min(1, \rho) \le d_i^{r,\rho}(x, y, s) \le \max(1, \rho)$. -/
theorem sbalScaleDiag_bounds (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    min 1 ρ ≤ P.sbalScaleDiag r ρ x y s i ∧ P.sbalScaleDiag r ρ x y s i ≤ max 1 ρ := by
  have hden := add_pos (P.sbalZ_pos hr hρ x y s i) (P.sbalKappa_pos hr hρ x y s i)
  rw [sbalScaleDiag_def, le_div_iff₀ hden, div_le_iff₀ hden]
  exact ⟨by nlinarith [min_le_left (1 : ℝ) ρ, min_le_right (1 : ℝ) ρ,
      P.sbalZ_pos hr hρ x y s i, P.sbalKappa_pos hr hρ x y s i],
    by nlinarith [le_max_left (1 : ℝ) ρ, le_max_right (1 : ℝ) ρ,
      P.sbalZ_pos hr hρ x y s i, P.sbalKappa_pos hr hρ x y s i]⟩

/-- Strict positivity $d_i^{r,\rho}(x, y, s) > 0$ for $r > 0, \rho > 0$. -/
theorem sbalScaleDiag_pos (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin l)) (s : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 < P.sbalScaleDiag r ρ x y s i :=
  (lt_min zero_lt_one hρ).trans_le (P.sbalScaleDiag_bounds hr hρ x y s i).1

/-- Block-upper-triangular equivalence from $(\tilde{B}^{r,\rho}, \tilde{b}^{r,\rho})$ to
$(\nabla_{(y,s)} C^{r,\rho}, \nabla_x C^{r,\rho})$. -/
noncomputable def sbalScaleEquiv (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (hr : 0 < r) (hρ : 0 < ρ) :
    WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
  let dV := P.sbalScaleDiag r ρ x y s; let A := (fderiv ℝ (P.lowerIneq x) y).adjoint
  let hd : ∀ i, dV i ≠ 0 := fun i ↦ (P.sbalScaleDiag_pos hr hρ x y s i).ne'
  ContinuousLinearEquiv.equivOfInverse
    (blockCLM (.id ℝ _) (-((1 / ρ) • A.comp (diagEuclideanCLM dV))) 0 (-diagEuclideanCLM dV))
    (blockCLM (.id ℝ _) (-((1 / ρ) • A)) 0 (-diagEuclideanCLM (fun i ↦ (dV i)⁻¹)))
    (fun v ↦ WithLp.ofLp_injective 2 <| by
      simp only [blockCLM_apply, WithLp.ofLp_toLp, ContinuousLinearMap.id_apply, zero_apply,
        zero_add, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, map_neg, neg_neg]
      exact Prod.ext (neg_add_cancel_right _ _) (by ext i; simp [inv_mul_cancel_left₀ (hd i)]))
    (fun u ↦ WithLp.ofLp_injective 2 <| by
      have hinv : diagEuclideanCLM dV (diagEuclideanCLM (fun i ↦ (dV i)⁻¹) u.ofLp.2) = u.ofLp.2 :=
        by ext i; simp [mul_inv_cancel_left₀ (hd i)]
      simp only [blockCLM_apply, WithLp.ofLp_toLp, ContinuousLinearMap.id_apply, zero_apply,
        zero_add, neg_apply, smul_apply, ContinuousLinearMap.comp_apply, map_neg, neg_neg, hinv,
        neg_add_cancel_right])

@[simp, grind =]
theorem sbalScaleEquiv_apply (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (hr : 0 < r) (hρ : 0 < ρ)
    (v : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) :
    P.sbalScaleEquiv r ρ x y s hr hρ v =
      WithLp.toLp 2 (v.ofLp.1 - (1 / ρ) • (fderiv ℝ (P.lowerIneq x) y).adjoint
        (diagEuclideanCLM (P.sbalScaleDiag r ρ x y s) v.ofLp.2),
        -diagEuclideanCLM (P.sbalScaleDiag r ρ x y s) v.ofLp.2) := by
  change (ContinuousLinearEquiv.equivOfInverse _ _ _ _) v = _; simp [blockCLM_apply, sub_eq_add_neg]

@[simp, grind =]
theorem sbalScaleEquiv_symm_apply (P : BilevelProblem d l m p q)
    (r ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) (hr : 0 < r) (hρ : 0 < ρ)
    (u : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) :
    (P.sbalScaleEquiv r ρ x y s hr hρ).symm u =
      WithLp.toLp 2 (u.ofLp.1 - (1 / ρ) • (fderiv ℝ (P.lowerIneq x) y).adjoint u.ofLp.2,
        -diagEuclideanCLM (fun i ↦ (P.sbalScaleDiag r ρ x y s i)⁻¹) u.ofLp.2) := by
  change (ContinuousLinearEquiv.equivOfInverse _ _ _ _).symm u = _
  simp [blockCLM_apply, sub_eq_add_neg]

private lemma fderiv_lowerIneq_y_eq_inner_grad (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) (x : Euc d) (y dy : Euc l) (i : Fin m) :
    fderiv ℝ (P.lowerIneq x) y dy i = inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy := by
  have hd : DifferentiableAt ℝ (P.lowerIneq x) y := by
    simpa only [WithLp.ofLp_toLp] using
      diffAt_sliceY ((P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2.of_le (m := 1)
        (by norm_num)) x y
  rw [inner_gradient_left]; exact (DFunLike.congr_fun
    ((EuclideanSpace.proj i : _ →L[ℝ] ℝ).hasFDerivAt.comp y hd.hasFDerivAt).fderiv dy).symm

private lemma fderiv_lowerIneq_adjoint_eq_sum (P : BilevelProblem d l m p q)
    (hsmooth : P.HasStandingSmoothness) (x : Euc d) (y : Euc l) (u : Euc m) :
    (fderiv ℝ (P.lowerIneq x) y).adjoint u =
      ∑ i : Fin m, u i • ∇ (fun y' ↦ P.lowerIneq x y' i) y := by
  refine ext_inner_right ℝ fun dy ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, sum_inner, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, real_inner_smul_left,
      P.fderiv_lowerIneq_y_eq_inner_grad hsmooth x y dy i, mul_comm]

private lemma hasFDerivAt_sbalMapC_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : BilevelProblem d l m p q) (hsmooth : P.HasStandingSmoothness)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) {x : E → Euc d} {y : E → Euc l} {s : E → Euc m} {p₀ : E}
    {Dg Ds : E →L[ℝ] Euc m} {Dgf : E →L[ℝ] Euc l} {Dgi : Fin m → E →L[ℝ] Euc l}
    (hg : HasFDerivAt (fun p ↦ P.lowerIneq (x p) (y p)) Dg p₀) (hs : HasFDerivAt s Ds p₀)
    (hgf : HasFDerivAt (fun p ↦ ∇ (P.lowerObj (x p)) (y p)) Dgf p₀)
    (hgi : ∀ i, HasFDerivAt (fun p ↦ ∇ (fun z ↦ P.lowerIneq (x p) z i) (y p)) (Dgi i) p₀) :
    HasFDerivAt (fun p ↦ P.sbalMapC r ρ (x p) (y p) (s p))
      ((P.sbalScaleEquiv r ρ (x p₀) (y p₀) (s p₀) hr hρ).toContinuousLinearMap.comp (colCLM
        (Dgf + ∑ i : Fin m, (P.sbalKappa r ρ (x p₀) (y p₀) (s p₀) i / ρ) • Dgi i +
          (fderiv ℝ (P.lowerIneq (x p₀)) (y p₀)).adjoint.comp Ds)
        ((P.sbalDiagW r ρ (x p₀) (y p₀) (s p₀) - .id ℝ _).comp Dg +
          (P.sbalDiagW r ρ (x p₀) (y p₀) (s p₀)).comp Ds))) p₀ := by
  let x₀ := x p₀; let y₀ := y p₀; let s₀ := s p₀
  let z := P.sbalZ r ρ x₀ y₀ s₀; let κ := P.sbalKappa r ρ x₀ y₀ s₀
  let π : Fin m → Euc m →L[ℝ] ℝ := EuclideanSpace.proj
  let L_t : Fin m → E →L[ℝ] ℝ := fun i ↦ ρ • (π i).comp Ds + (π i).comp Dg
  have hzκ (i : Fin m) : HasFDerivAt (fun p ↦ P.sbalZ r ρ (x p) (y p) (s p) i)
      ((-z i / (z i + κ i)) • L_t i) p₀ ∧
      HasFDerivAt (fun p ↦ P.sbalKappa r ρ (x p) (y p) (s p) i)
        ((κ i / (z i + κ i)) • L_t i) p₀ := by
    set t₀ := ρ * s₀ i + P.lowerIneq x₀ y₀ i; have hpos : 0 < t₀ ^ 2 + 4 * r * ρ := by positivity
    have hne : Real.sqrt (t₀ ^ 2 + 4 * r * ρ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsqrt := (by simpa using (hasDerivAt_pow 2 t₀).add_const (4 * r * ρ) :
      HasDerivAt (fun u : ℝ ↦ u ^ 2 + 4 * r * ρ) (2 * t₀) t₀).sqrt hpos.ne'
    have ht := (((π i).hasFDerivAt.comp p₀ hs).const_mul ρ).add ((π i).hasFDerivAt.comp p₀ hg)
    exact ⟨(((hsqrt.sub (hasDerivAt_id t₀)).const_mul (1 / 2 : ℝ)).congr_deriv (by
        rw [P.sbalZ_add_sbalKappa_apply, P.sbalZ_apply]; field_simp [hne]; ring)
        |>.comp_hasFDerivAt p₀ ht).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ P.sbalZ_apply _ _ _ _ _ _),
      (((hsqrt.add (hasDerivAt_id t₀)).const_mul (1 / 2 : ℝ)).congr_deriv (by
        rw [P.sbalZ_add_sbalKappa_apply, P.sbalKappa_apply_eq_half_sqrt_add]
        field_simp [hne]; ring) |>.comp_hasFDerivAt p₀ ht).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ P.sbalKappa_apply_eq_half_sqrt_add _ _ _ _ _ _)⟩
  have hpsi : HasFDerivAt (fun p ↦ P.sbalPsi r ρ (x p) (y p) (s p))
      ((∑ i : Fin m, ContinuousLinearMap.smulRight ((-z i / (z i + κ i)) • L_t i)
        (EuclideanSpace.single i (1 : ℝ))) + Dg) p₀ :=
    (((HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ (hzκ i).1.smul_const
      (EuclideanSpace.single i (1 : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      ext i; simp [Finset.sum_apply, Pi.single_apply])).add hg).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ P.sbalPsi_def _ _ _ _ _)
  have hterm (i : Fin m) : HasFDerivAt
      (fun p ↦ (P.sbalKappa r ρ (x p) (y p) (s p) i / ρ) •
        ∇ (fun q ↦ P.lowerIneq (x p) q i) (y p))
      ((κ i / ρ) • Dgi i + ContinuousLinearMap.smulRight
        ((1 / ρ) • ((κ i / (z i + κ i)) • L_t i)) (∇ (fun q ↦ P.lowerIneq x₀ q i) y₀)) p₀ :=
    ((((hzκ i).2.mul_const ρ⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ div_eq_mul_inv _ _)).smul (hgi i)).congr_fderiv <| by
      ext v
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      dsimp only [κ, x₀, y₀, s₀]; simp only [one_div]
  have hphi : HasFDerivAt (fun p ↦ P.sbalPhi r ρ (x p) (y p) (s p))
      (Dgf + ∑ i : Fin m, ((κ i / ρ) • Dgi i + ContinuousLinearMap.smulRight
        ((1 / ρ) • ((κ i / (z i + κ i)) • L_t i)) (∇ (fun q ↦ P.lowerIneq x₀ q i) y₀))) p₀ :=
    (hgf.add (HasFDerivAt.sum fun i _ ↦ hterm i)).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by simp only [Pi.add_apply, Finset.sum_apply, P.sbalPhi_def])
  refine (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.hasFDerivAt.comp p₀
    (hphi.prodMk hpsi)).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ P.sbalMapC_def _ _ _ _ _)).congr_fderiv ?_
  have hd (i) : z i + κ i ≠ 0 ∧ z i + κ i / ρ ≠ 0 ∧ ρ * z i + κ i ≠ 0 ∧ z i * ρ + κ i ≠ 0 :=
    have hz := P.sbalZ_pos hr hρ x₀ y₀ s₀ i; have hκ := P.sbalKappa_pos hr hρ x₀ y₀ s₀ i
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  ext v : 1; apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, colCLM_apply,
      sbalScaleEquiv_apply, ContinuousLinearEquiv.coe_coe, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, sub_eq_add_neg, neg_apply,
      ContinuousLinearMap.id_apply, L_t, EuclideanSpace.coe_proj, smul_eq_mul, π]
    rw [Finset.sum_add_distrib, ← add_assoc, add_assoc (Dgf v + ∑ i, _),
      P.fderiv_lowerIneq_adjoint_eq_sum hsmooth x₀ y₀,
      P.fderiv_lowerIneq_adjoint_eq_sum hsmooth x₀ y₀, Finset.smul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine congrArg ((Dgf v + ∑ i, (κ i / ρ) • Dgi i v) + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [diagEuclideanCLM_apply, PiLp.add_apply, PiLp.neg_apply, sbalDiagW_apply,
      sbalScaleDiag_def, sbalWeight_def, smul_smul, ← neg_smul, ← add_smul]
    refine congrArg (· • ∇ (fun q ↦ P.lowerIneq x₀ q i) y₀) ?_; rcases hd i with ⟨h1, h2, h3, h3'⟩
    dsimp only [z, κ, x₀, y₀, s₀] at h1 h2 h3 h3' ⊢; field_simp [hρ.ne', h1, h2, h3, h3']; ring
  · ext i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, colCLM_apply,
      sbalScaleEquiv_apply, ContinuousLinearEquiv.coe_coe, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, diagEuclideanCLM_apply, PiLp.neg_apply, PiLp.add_apply,
      PiLp.sub_apply, sub_apply, ContinuousLinearMap.id_apply, sbalDiagW_apply, smul_eq_mul, L_t,
      EuclideanSpace.coe_proj, sbalScaleDiag_def, sbalWeight_def, π]
    have hsum_i : (∑ j : Fin m, ((-z j / (z j + κ j)) * (ρ * (Ds v).ofLp j + (Dg v).ofLp j)) •
        EuclideanSpace.single j (1 : ℝ)).ofLp i =
        (-z i / (z i + κ i)) * (ρ * (Ds v).ofLp i + (Dg v).ofLp i) := by
      have h1 : (∑ j : Fin m, ((-z j / (z j + κ j)) * (ρ * (Ds v).ofLp j + (Dg v).ofLp j)) •
            EuclideanSpace.single j (1 : ℝ)).ofLp i =
          inner ℝ (∑ j : Fin m, ((-z j / (z j + κ j)) * (ρ * (Ds v).ofLp j + (Dg v).ofLp j)) •
            EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := by
        simp [EuclideanSpace.inner_single_right]
      rw [h1, sum_inner]
      simp [inner_smul_left, EuclideanSpace.inner_single_left, PiLp.single_apply]
    rw [hsum_i]; rcases hd i with ⟨h1, h2, h3, h3'⟩
    dsimp only [z, κ, x₀, y₀, s₀] at h1 h2 h3 h3' ⊢; field_simp [hρ.ne', h1, h2, h3, h3']; ring

/-- Exact block-triangular factorization of $\nabla_{(y,s)} C^{r,\rho}(x, y, s)$. -/
theorem fderiv_sbalMapC_ys_eq (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hsmooth : P.HasStandingSmoothness) (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun ys : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ↦
        P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2) (WithLp.toLp 2 (y, s)) =
      (P.sbalScaleEquiv r ρ x y s hr hρ).toContinuousLinearMap.comp
        (P.sbalOperatorB r ρ x y s) := by
  let ys₀ : YS l m := WithLp.toLp 2 (y, s)
  let fstYS : YS l m →L[ℝ] Euc l := WithLp.fstL 2 ℝ _ _
  let sndYS : YS l m →L[ℝ] Euc m := WithLp.sndL 2 ℝ _ _
  have hdgf : DifferentiableAt ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y := by
    simpa only [WithLp.ofLp_toLp] using
      diffAt_sliceY (P.contDiff_grad_lowerObj_y hsmooth) x y
  have hgf : HasFDerivAt (fun ys : YS l m ↦ ∇ (P.lowerObj x) (fstYS ys))
      ((fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y).comp fstYS) ys₀ := by
    change HasFDerivAt ((fun y' ↦ ∇ (P.lowerObj x) y') ∘ fstYS) _ ys₀
    exact hdgf.hasFDerivAt.comp ys₀ (fstYS.hasFDerivAt (x := ys₀))
  have hdgi (i : Fin m) : DifferentiableAt ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y := by
    simpa only [WithLp.ofLp_toLp] using
      diffAt_sliceY (P.contDiff_grad_lowerIneq_y hsmooth i) x y
  have hgi (i : Fin m) : HasFDerivAt (fun ys : YS l m ↦ ∇ (fun z ↦ P.lowerIneq x z i) (fstYS ys))
      ((fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y).comp fstYS) ys₀ := by
    change HasFDerivAt ((fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') ∘ fstYS) _ ys₀
    exact (hdgi i).hasFDerivAt.comp ys₀ (fstYS.hasFDerivAt (x := ys₀))
  have hdg : DifferentiableAt ℝ (P.lowerIneq x) y := by
    simpa only [WithLp.ofLp_toLp] using
      diffAt_sliceY ((P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2.of_le (m := 1)
        (by norm_num)) x y
  have hf := P.hasFDerivAt_sbalMapC_factor hsmooth hr hρ (p₀ := ys₀)
    (hdg.hasFDerivAt.comp ys₀ fstYS.hasFDerivAt) sndYS.hasFDerivAt hgf hgi
  change fderiv ℝ (fun ys : YS l m ↦ P.sbalMapC r ρ x (fstYS ys) (sndYS ys)) ys₀ = _
  rw [hf.fderiv]; congr 1; ext v : 1; apply WithLp.ofLp_injective 2; rw [sbalOperatorB_apply]
  simp only [colCLM_apply, WithLp.ofLp_toLp, add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, fstYS, sndYS, ys₀,
    P.lowerLagrangianHessianYY_apply]; rfl

/-- Exact block-triangular factorization of $\nabla_x C^{r,\rho}(x, y, s)$. -/
theorem fderiv_sbalMapC_x_eq (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hsmooth : P.HasStandingSmoothness) (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin d) ↦ P.sbalMapC r ρ x' y s) x =
      (P.sbalScaleEquiv r ρ x y s hr hρ).toContinuousLinearMap.comp
        (P.sbalOperatorRhs r ρ x y s) := by
  have hdg : DifferentiableAt ℝ (fun a' ↦ P.lowerIneq a' y) x := by
    simpa only [WithLp.ofLp_toLp] using
      diffAt_sliceX ((P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2.of_le (m := 1)
        (by norm_num)) x y
  have hdgf : DifferentiableAt ℝ (fun a' ↦ ∇ (P.lowerObj a') y) x := by
    simpa only [WithLp.ofLp_toLp] using
      diffAt_sliceX (P.contDiff_grad_lowerObj_y hsmooth) x y
  have hdgi (i : Fin m) : DifferentiableAt ℝ (fun a' ↦ ∇ (fun z ↦ P.lowerIneq a' z i) y) x := by
    simpa only [WithLp.ofLp_toLp] using
      diffAt_sliceX (P.contDiff_grad_lowerIneq_y hsmooth i) x y
  have hf := P.hasFDerivAt_sbalMapC_factor hsmooth hr hρ (p₀ := x)
    hdg.hasFDerivAt (hasFDerivAt_const s x) hdgf.hasFDerivAt fun i ↦ (hdgi i).hasFDerivAt
  rw [hf.fderiv]; congr 1; ext dx : 1; apply WithLp.ofLp_injective 2
  simp [colCLM_apply, sbalOperatorRhs_apply]

/-- Equivalence of bijectivity between $\nabla_{(y,s)} C^{r,\rho}$ and $\tilde{B}^{r,\rho}$. -/
theorem bijective_fderiv_sbalMapC_ys_iff_sbalOperatorB (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hsmooth : P.HasStandingSmoothness) (hr : 0 < r) (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (s : EuclideanSpace ℝ (Fin m)) :
    Function.Bijective
        (fderiv ℝ (fun ys : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ↦
            P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2) (WithLp.toLp 2 (y, s))) ↔
      Function.Bijective (P.sbalOperatorB r ρ x y s) := by
  rw [P.fderiv_sbalMapC_ys_eq hsmooth hr hρ x y s]
  exact (P.sbalScaleEquiv r ρ x y s hr hρ).bijective.of_comp_iff' _

/-- Cancellation of `sbalScaleEquiv` in `(eB.trans (sbalScaleEquiv ...)).symm.comp fderiv_x`. -/
theorem sbalScaleEquiv_symm_comp_fderiv_sbalMapC_x (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hsmooth : P.HasStandingSmoothness) (hr : 0 < r) (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)}
    {eB : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))} :
    ((eB.trans (P.sbalScaleEquiv r ρ x y s hr hρ)).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin d) ↦ P.sbalMapC r ρ x' y s) x) =
      eB.symm.toContinuousLinearMap.comp (P.sbalOperatorRhs r ρ x y s) := by
  rw [P.fderiv_sbalMapC_x_eq hsmooth hr hρ x y s]; ext dx
  change eB.symm ((P.sbalScaleEquiv r ρ x y s hr hρ).symm
    (P.sbalScaleEquiv r ρ x y s hr hρ (P.sbalOperatorRhs r ρ x y s dx))) = _
  rw [(P.sbalScaleEquiv r ρ x y s hr hρ).symm_apply_apply]; rfl

/-- Equivalence of implicit sensitivity solves $e_C^{-1} \nabla_x C^{r,\rho} =
e_B^{-1} \tilde{b}^{r,\rho}$ whenever `eC` and `eB` invert $\nabla_{(y,s)} C^{r,\rho}$ and
$\tilde{B}^{r,\rho}$. -/
theorem inv_fderiv_sbalMapC_comp_x_eq_sbalOperator (P : BilevelProblem d l m p q)
    {r ρ : ℝ} (hsmooth : P.HasStandingSmoothness) (hr : 0 < r) (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {s : EuclideanSpace ℝ (Fin m)}
    {eC eB : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))}
    (heC : eC.toContinuousLinearMap =
      fderiv ℝ (fun ys : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ↦
          P.sbalMapC r ρ x ys.ofLp.1 ys.ofLp.2) (WithLp.toLp 2 (y, s)))
    (heB : eB.toContinuousLinearMap = P.sbalOperatorB r ρ x y s) :
    eC.symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun x' : EuclideanSpace ℝ (Fin d) ↦ P.sbalMapC r ρ x' y s) x) =
      eB.symm.toContinuousLinearMap.comp (P.sbalOperatorRhs r ρ x y s) := by
  have hclm : eC.toContinuousLinearMap =
      (eB.trans (P.sbalScaleEquiv r ρ x y s hr hρ)).toContinuousLinearMap := by
    rw [heC, P.fderiv_sbalMapC_ys_eq hsmooth hr hρ x y s, ← heB]; rfl
  have heq : eC = eB.trans (P.sbalScaleEquiv r ρ x y s hr hρ) := by
    ext v; exact DFunLike.congr_fun hclm v
  rw [heq]; exact P.sbalScaleEquiv_symm_comp_fderiv_sbalMapC_x hsmooth hr hρ

/-! ### Section 2: Uniform Punctured-Ball Bounded Invertibility -/

private lemma norm_diagEuclideanCLM_apply_le {n : ℕ} {a : Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (ha : ∀ i : Fin n, |a i| ≤ K) (w : Euc n) : ‖diagEuclideanCLM a w‖ ≤ K * ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simp only [diagEuclideanCLM_apply, Real.norm_eq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg hK] using ha i))
      (sq_nonneg _)

private lemma norm_fst_le_of_withLp {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (u : WithLp 2 (E₁ × E₂)) : ‖u.ofLp.1‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma norm_snd_le_of_withLp {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (u : WithLp 2 (E₁ × E₂)) : ‖u.ofLp.2‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Uniform punctured-ball bounded invertibility of $\nabla_{(y,s)} C^{r,\rho}(x, y, s)$ and
$\tilde{B}^{r,\rho}(x, y, s)$ around a KKT pair satisfying lower-level strong regularity. -/
theorem exists_uniform_sbal_inverse_bound (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar) :
    ∃ δ₁ > (0 : ℝ), ∃ μ₁ > (0 : ℝ),
      ∀ r ρ : ℝ, 0 < r → 0 < ρ →
        WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₁ →
        ∀ xys : WithLp 2 (EuclideanSpace ℝ (Fin d) ×
            WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))),
          xys ∈ Metric.ball (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))) δ₁ →
          HasBoundedInverseCLM
            (fderiv ℝ (fun ys : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ↦
                P.sbalMapC r ρ xys.ofLp.1 ys.ofLp.1 ys.ofLp.2) xys.ofLp.2) μ₁ ∧
          HasBoundedInverseCLM
            (P.sbalOperatorB r ρ xys.ofLp.1 xys.ofLp.2.ofLp.1 xys.ofLp.2.ofLp.2) μ₁ := by
  have hcoercive : ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ r ρ : ℝ, 0 < r → 0 < ρ →
      WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₀ →
      ∀ xys : WithLp 2 (Euc d × YS l m),
        xys ∈ Metric.ball (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))) δ₀ →
        ∀ v : YS l m, c * ‖v‖ ≤
          ‖P.sbalOperatorB r ρ xys.ofLp.1 xys.ofLp.2.ofLp.1 xys.ofLp.2.ofLp.2 v‖ := by
    let xysBar : WithLp 2 (Euc d × YS l m) := WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))
    let rρBar : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), ρBar)
    by_contra hnot; push Not at hnot
    have hseq (k : ℕ) : ∃ (r ρ : ℝ) (xys : WithLp 2 (Euc d × YS l m)) (u : YS l m), 0 < r ∧
        0 < ρ ∧ WithLp.toLp 2 (r, ρ) ∈ Metric.ball rρBar (min (ρBar / 2) ((k + 1 : ℝ)⁻¹)) ∧
        xys ∈ Metric.ball xysBar (min (ρBar / 2) ((k + 1 : ℝ)⁻¹)) ∧ ‖u‖ = 1 ∧
        ‖P.sbalOperatorB r ρ xys.ofLp.1 xys.ofLp.2.ofLp.1 xys.ofLp.2.ofLp.2 u‖ <
          (k + 1 : ℝ)⁻¹ := by
      obtain ⟨r, ρ, hr, hρ, hrρ, xys, hxys, v, hv⟩ := hnot (min (ρBar / 2) ((k + 1 : ℝ)⁻¹))
        (lt_min (half_pos hρBar) (by positivity)) ((k + 1 : ℝ)⁻¹) (by positivity)
      have hv_pos : 0 < ‖v‖ := by_contra fun hv0 ↦ by
        rw [norm_eq_zero.mp (le_antisymm (not_lt.mp hv0) (norm_nonneg _)), map_zero, norm_zero,
          mul_zero] at hv; exact lt_irrefl _ hv
      refine ⟨r, ρ, xys, ‖v‖⁻¹ • v, hr, hρ, hrρ, hxys, by rw [norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne'], ?_⟩
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
      exact (inv_mul_lt_iff₀ hv_pos).mpr (by linarith)
    choose rs ρs xyss us hrs hρs hrρs hxyss hus hBs using hseq
    let ws : ℕ → Fin m → ℝ := fun k ↦
      P.sbalWeight (rs k) (ρs k) (xyss k).ofLp.1 (xyss k).ofLp.2.ofLp.1 (xyss k).ofLp.2.ofLp.2
    obtain ⟨⟨u₀, w₀⟩, huw_mem, φ, hφ, huw_lim⟩ := ((isCompact_sphere (0 : YS l m) 1).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).tendsto_subseq (x := fun k ↦ (us k, ws k))
      fun k ↦ ⟨mem_sphere_zero_iff_norm.mpr (hus k),
        fun i _ ↦ P.sbalWeight_mem_Icc (hrs k) (hρs k) _ _ _ i⟩
    have hu₀_norm : ‖u₀‖ = 1 := by simpa using huw_mem.1
    have hw₀_Icc (i : Fin m) : w₀ i ∈ Set.Icc (0 : ℝ) 1 := huw_mem.2 i (Set.mem_univ i)
    have hinv_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hball {Z : Type} [PseudoMetricSpace Z] {f : ℕ → Z} {z₀ : Z}
        (hf : ∀ k : ℕ, f k ∈ Metric.ball z₀ (min (ρBar / 2) ((k + 1 : ℝ)⁻¹))) :
        Tendsto (fun k ↦ f (φ k)) atTop (𝓝 z₀) := Metric.tendsto_nhds.mpr fun ε hε ↦
      ((hinv_zero.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hε)).mono fun k hk ↦
        (Metric.mem_ball.mp (hf (φ k))).trans ((min_le_right _ _).trans_lt hk)
    let xk (k : ℕ) : Euc d := (xyss (φ k)).ofLp.1
    let yk (k : ℕ) : Euc l := (xyss (φ k)).ofLp.2.ofLp.1
    let sk (k : ℕ) : Euc m := (xyss (φ k)).ofLp.2.ofLp.2
    have hρ_lim : Tendsto (fun k ↦ ρs (φ k)) atTop (𝓝 ρBar) :=
      ((WithLp.sndL 2 ℝ ℝ ℝ).continuous.tendsto rρBar).comp (hball hrρs)
    have hxy_lim : Tendsto (fun k ↦ WithLp.toLp 2 (xk k, yk k)) atTop
        (𝓝 (WithLp.toLp 2 (xBar, yBar))) :=
      ((pairLP (WithLp.fstL 2 ℝ _ _) ((WithLp.fstL 2 ℝ _ _).comp
        (WithLp.sndL 2 ℝ _ _))).continuous.tendsto _).comp (hball hxyss)
    have hs_lim : Tendsto sk atTop (𝓝 uBar) := (((WithLp.sndL 2 ℝ (Euc l) (Euc m)).comp
      (WithLp.sndL 2 ℝ (Euc d) (YS l m))).continuous.tendsto xysBar).comp (hball hxyss)
    have hu_lim : Tendsto (fun k ↦ us (φ k)) atTop (𝓝 u₀) :=
      (continuous_fst.tendsto _).comp huw_lim
    have hw_lim (i : Fin m) : Tendsto (fun k ↦ ws (φ k) i) atTop (𝓝 (w₀ i)) :=
      ((continuous_apply i).tendsto w₀).comp ((continuous_snd.tendsto _).comp huw_lim)
    rcases (P.isLowerKKT_iff_gradient).mp hkkt with ⟨hg_le, hu_nn, hcompl, hstat⟩
    have hg_lim (i : Fin m) : Tendsto (fun k ↦ P.lowerIneq (xk k) (yk k) i) atTop
        (𝓝 (P.lowerIneq xBar yBar i)) :=
      (((EuclideanSpace.proj i : Euc m →L[ℝ] ℝ).contDiff.comp
        (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2).continuous.tendsto _).comp hxy_lim
    have hs_i (i : Fin m) : Tendsto (fun k ↦ sk k i) atTop (𝓝 (uBar i)) :=
      ((EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous.tendsto uBar).comp hs_lim
    have hz_lim (i : Fin m) : Tendsto
        (fun k ↦ P.sbalZ (rs (φ k)) (ρs (φ k)) (xk k) (yk k) (sk k) i)
        atTop (𝓝 (-P.lowerIneq xBar yBar i)) := by
      have ht_i := (hρ_lim.mul (hs_i i)).add (hg_lim i)
      have hval : (1 / 2 : ℝ) *
          (Real.sqrt ((ρBar * uBar i + P.lowerIneq xBar yBar i) ^ 2 +
            4 * (WithLp.fstL 2 ℝ ℝ ℝ rρBar) * ρBar) -
            (ρBar * uBar i + P.lowerIneq xBar yBar i)) = -P.lowerIneq xBar yBar i := by
        change (1 / 2 : ℝ) * (Real.sqrt ((ρBar * uBar i + P.lowerIneq xBar yBar i) ^ 2 +
          4 * 0 * ρBar) - (ρBar * uBar i + P.lowerIneq xBar yBar i)) = _
        rw [mul_zero, zero_mul, add_zero, Real.sqrt_sq_eq_abs]
        rcases (hg_le i).lt_or_eq with hgi | hgi
        · rw [(mul_eq_zero.mp (hcompl i)).resolve_right hgi.ne, mul_zero, zero_add, abs_of_neg hgi]
          ring
        · rw [hgi, add_zero, abs_of_nonneg (mul_nonneg hρBar.le (hu_nn i))]; ring
      have hsub := ((Real.continuous_sqrt.continuousAt.tendsto.comp ((ht_i.pow 2).add
        (((tendsto_const_nhds (x := (4 : ℝ))).mul
          (((WithLp.fstL 2 ℝ ℝ ℝ).continuous.tendsto rρBar).comp (hball hrρs))).mul
            hρ_lim))).sub ht_i).const_mul (1 / 2)
      rw [hval] at hsub; exact hsub.congr fun k ↦ (P.sbalZ_apply _ _ _ _ _ _).symm
    have hκdiv_lim (i : Fin m) : Tendsto
        (fun k ↦ P.sbalKappa (rs (φ k)) (ρs (φ k)) (xk k) (yk k) (sk k) i / ρs (φ k))
        atTop (𝓝 (uBar i)) := by
      have hκ := (((hz_lim i).add (hg_lim i)).add (hρ_lim.mul (hs_i i))).congr
        fun k ↦ (P.sbalKappa_apply _ _ _ _ _ _).symm
      rw [show -P.lowerIneq xBar yBar i + P.lowerIneq xBar yBar i + ρBar * uBar i = ρBar * uBar i
        from by ring] at hκ
      have hdiv := hκ.div hρ_lim hρBar.ne'; rwa [mul_div_cancel_left₀ _ hρBar.ne'] at hdiv
    have hw₀_strict (i) (hui : 0 < uBar i) : w₀ i = 0 := by
      have hz0 : Tendsto (fun k ↦ P.sbalZ (rs (φ k)) (ρs (φ k)) (xk k) (yk k) (sk k) i)
          atTop (𝓝 0) := by
        simpa [(mul_eq_zero.mp (hcompl i)).resolve_left hui.ne'] using hz_lim i
      have hdiv := hz0.div (hz0.add (hκdiv_lim i)) (by positivity : (0 : ℝ) + uBar i ≠ 0)
      rw [zero_div] at hdiv; exact tendsto_nhds_unique (hw_lim i)
        (hdiv.congr fun k ↦ (P.sbalWeight_def _ _ _ _ _ i).symm)
    have hw₀_inact (i) (hgi : P.lowerIneq xBar yBar i < 0) : w₀ i = 1 := by
      have hui := (mul_eq_zero.mp (hcompl i)).resolve_right hgi.ne
      have hne : -P.lowerIneq xBar yBar i ≠ 0 := neg_ne_zero.mpr hgi.ne
      have hdiv := (hz_lim i).div ((hz_lim i).add (hκdiv_lim i))
        (by simpa [hui] using hne : -P.lowerIneq xBar yBar i + uBar i ≠ 0)
      rw [hui, add_zero, div_self hne] at hdiv; exact tendsto_nhds_unique (hw_lim i)
        (hdiv.congr fun k ↦ (P.sbalWeight_def _ _ _ _ _ i).symm)
    have hB_zero : Tendsto (fun k ↦
        P.sbalOperatorB (rs (φ k)) (ρs (φ k)) (xk k) (yk k) (sk k) (us (φ k))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hBs (φ k)).le) (hinv_zero.comp hφ.tendsto_atTop)
    let α := u₀.ofLp.1; let β := u₀.ofLp.2
    have hα_lim : Tendsto (fun k ↦ (us (φ k)).ofLp.1) atTop (𝓝 α) :=
      ((WithLp.fstL 2 ℝ (Euc l) (Euc m)).continuous.tendsto u₀).comp hu_lim
    have hβ_lim : Tendsto (fun k ↦ (us (φ k)).ofLp.2) atTop (𝓝 β) :=
      ((WithLp.sndL 2 ℝ (Euc l) (Euc m)).continuous.tendsto u₀).comp hu_lim
    have hg_cont (i : Fin m) : Tendsto (fun k ↦ ∇ (fun y' ↦ P.lowerIneq (xk k) y' i) (yk k))
        atTop (𝓝 (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar)) := by
      simpa only [Function.comp_def, WithLp.ofLp_toLp] using
        ((P.contDiff_grad_lowerIneq_y hsmooth i).continuous.tendsto
          (WithLp.toLp 2 (xBar, yBar))).comp hxy_lim
    have hrow2_lim (i : Fin m) :
        (w₀ i - 1) * inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) α + w₀ i * β i = 0 := by
      have h0 : Tendsto (fun k ↦ (P.sbalOperatorB (rs (φ k)) (ρs (φ k)) (xk k) (yk k) (sk k)
          (us (φ k))).ofLp.2 i) atTop (𝓝 0) :=
        ((((EuclideanSpace.proj i : _ →L[ℝ] ℝ).comp
          (WithLp.sndL 2 ℝ (Euc l) (Euc m))).continuous.tendsto 0).comp hB_zero).congr'
          (Eventually.of_forall fun _ ↦ rfl)
      refine tendsto_nhds_unique ((((hw_lim i).sub tendsto_const_nhds).mul
        ((hg_cont i).inner hα_lim)).add ((hw_lim i).mul
          (((EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous.tendsto β).comp hβ_lim)) |>.congr
        fun k ↦ by
          dsimp only [ws, xk, yk, sk, Function.comp_apply, EuclideanSpace.coe_proj]
          simp only [sbalOperatorB_apply, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.sub_apply,
            sub_apply, ContinuousLinearMap.id_apply, sbalDiagW_apply,
            P.fderiv_lowerIneq_y_eq_inner_grad hsmooth]
          ring) h0
    have hrow1_lim : P.lowerLagrangianHessianYY xBar yBar uBar α +
        ∑ i : Fin m, β i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar = 0 := by
      have h0 : Tendsto (fun k ↦ (P.sbalOperatorB (rs (φ k)) (ρs (φ k)) (xk k) (yk k) (sk k)
          (us (φ k))).ofLp.1) atTop (𝓝 0) :=
        (((WithLp.fstL 2 ℝ (Euc l) (Euc m)).continuous.tendsto 0).comp hB_zero).congr'
          (Eventually.of_forall fun _ ↦ rfl)
      have htend {Φ : WithLp 2 (Euc d × Euc l) → Euc l} (hΦ : ContDiff ℝ 1 Φ) :
          Tendsto (fun k ↦ fderiv ℝ (fun y' ↦ Φ (WithLp.toLp 2 (xk k, y'))) (yk k)
            (us (φ k)).ofLp.1) atTop
            (𝓝 (fderiv ℝ (fun y' ↦ Φ (WithLp.toLp 2 (xBar, y'))) yBar α)) := by
        have hcont : Continuous (fun ab : WithLp 2 (Euc d × Euc l) ↦
            fderiv ℝ (fun b' ↦ Φ (WithLp.toLp 2 (ab.ofLp.1, b'))) ab.ofLp.2) := by
          rw [fderiv_sliceY_eq hΦ one_ne_zero]
          exact ((ContinuousLinearMap.compL ℝ (Euc l) (WithLp 2 (Euc d × Euc l)) (Euc l)).flip
            (pairLP 0 (.id ℝ (Euc l)))).continuous.comp (hΦ.continuous_fderiv one_ne_zero)
        exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp
          (((hcont.tendsto (WithLp.toLp 2 (xBar, yBar))).comp hxy_lim).prodMk_nhds hα_lim)
      have hHf := by
        simpa only [WithLp.ofLp_toLp] using htend (P.contDiff_grad_lowerObj_y hsmooth)
      have hHg (i : Fin m) : Tendsto (fun k ↦ (P.sbalKappa (rs (φ k)) (ρs (φ k)) (xk k) (yk k)
          (sk k) i / ρs (φ k)) • fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq (xk k) z i) y') (yk k)
            (us (φ k)).ofLp.1) atTop
          (𝓝 (uBar i • fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq xBar z i) y') yBar α)) :=
        (hκdiv_lim i).smul (by
          simpa only [WithLp.ofLp_toLp] using htend
            (Φ := fun xy : WithLp 2 (Euc d × Euc l) ↦ ∇ (fun z ↦ P.lowerIneq xy.ofLp.1 z i)
              xy.ofLp.2)
            (P.contDiff_grad_lowerIneq_y hsmooth i))
      have hadj (i : Fin m) : Tendsto (fun k ↦ ((us (φ k)).ofLp.2 i) •
          ∇ (fun y' ↦ P.lowerIneq (xk k) y' i) (yk k)) atTop
          (𝓝 (β i • ∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar)) :=
        (((EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous.tendsto β).comp hβ_lim).smul (hg_cont i)
      have hsum_lim := (hHf.add (tendsto_finsetSum Finset.univ fun i _ ↦ hHg i)).add
        (tendsto_finsetSum Finset.univ fun i _ ↦ hadj i)
      rw [← P.lowerLagrangianHessianYY_apply xBar yBar uBar α] at hsum_lim
      refine tendsto_nhds_unique (hsum_lim.congr fun k ↦ ?_) h0
      simp only [sbalOperatorB_apply, WithLp.ofLp_toLp, lowerLagrangianHessianYY_apply,
        P.fderiv_lowerIneq_adjoint_eq_sum hsmooth]
    rcases (P.hasLowerStrongRegularity_iff).mp hsr with ⟨hlicq, hssosc⟩
    have hα_aff : α ∈ (affineSpan ℝ (P.criticalCone xBar yBar) : Set (Euc l)) := by
      classical
      let A_act : Finset (Fin m) := Finset.univ.filter fun i ↦ P.lowerIneq xBar yBar i = 0
      let v : A_act → Euc l := fun i ↦ ∇ (fun y' ↦ P.lowerIneq xBar y' i.1) yBar
      let S_op : EuclideanSpace ℝ A_act →L[ℝ] Euc l :=
        ∑ i : A_act, ContinuousLinearMap.smulRight (EuclideanSpace.proj i) (v i)
      have horth : (LinearMap.range S_op.adjoint.toLinearMap)ᗮ = ⊥ := eq_bot_iff.mpr fun c hc ↦ by
        have h0 := (Submodule.mem_orthogonal' _ c).mp hc _ ⟨S_op c, rfl⟩
        change inner ℝ c (S_op.adjoint (S_op c)) = 0 at h0
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at h0
        have hker : S_op c = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
        let lam : Fin m → ℝ := fun j ↦ if hj : j ∈ A_act then c ⟨j, hj⟩ else 0
        have hsum : ∑ j : Fin m, lam j • ∇ (fun y' ↦ P.lowerIneq xBar y' j) yBar = 0 := by
          rw [show (∑ j : Fin m, lam j • ∇ (fun y' ↦ P.lowerIneq xBar y' j) yBar) = S_op c from by
            simp only [S_op, sum_apply, ContinuousLinearMap.smulRight_apply,
              EuclideanSpace.coe_proj]
            rw [← Finset.sum_subset (Finset.subset_univ A_act) (fun j _ hj ↦ by simp [lam, hj]),
              ← Finset.sum_attach (s := A_act)]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [lam, i.2, v], hker]
        ext i; simpa [lam, i.2] using (P.lowerLevelNLP_hasLICQ_iff xBar yBar).mp hlicq lam
          (fun j hj ↦ by simp [lam, A_act, hj]) hsum i.1
      obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Euc l, S_op.adjoint z₀ =
          WithLp.toLp 2 fun i : A_act ↦ if 0 < uBar i.1 then 0 else -|inner ℝ (v i) α| :=
        LinearMap.mem_range.mp <| by
          rw [← (LinearMap.range S_op.adjoint.toLinearMap).orthogonal_orthogonal, horth,
            Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top
      have hz₀_coord (i : A_act) :
          inner ℝ (v i) z₀ = if 0 < uBar i.1 then 0 else -|inner ℝ (v i) α| := by
        have hinner := congrArg (inner ℝ · (EuclideanSpace.single i (1 : ℝ))) hz₀
        rw [ContinuousLinearMap.adjoint_inner_left,
          show S_op (EuclideanSpace.single i (1 : ℝ)) = v i from by
            simp [S_op, sum_apply, PiLp.single_apply], real_inner_comm] at hinner
        simpa [EuclideanSpace.inner_single_right] using hinner
      have hα_strict (i : Fin m) (hui : 0 < uBar i) :
          inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) α = 0 := by
        have hr2 := hrow2_lim i; rw [hw₀_strict i hui] at hr2; linarith
      have hz₀_strict (i : Fin m) (hui : 0 < uBar i) :
          inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) z₀ = 0 := by
        simpa [v, hui] using
          hz₀_coord ⟨i, by simp [A_act, (mul_eq_zero.mp (hcompl i)).resolve_left hui.ne']⟩
      have hobj_orth (z) (hz : ∀ i, 0 < uBar i →
          inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) z = 0) :
          inner ℝ (∇ (P.lowerObj xBar) yBar) z = 0 := by
        rw [eq_neg_of_add_eq_zero_left hstat, inner_neg_left, sum_inner, neg_eq_zero]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [real_inner_smul_left]
          rcases (hu_nn i).eq_or_lt with h | h <;> [simp [← h]; simp [hz i h]]
      have hdir : (α + z₀) -ᵥ z₀ ∈ (affineSpan ℝ (P.criticalCone xBar yBar)).direction := by
        rw [direction_affineSpan]; refine vsub_mem_vectorSpan ℝ
          ((mem_criticalCone_iff _).mpr ⟨fun i hgi ↦ by
            have hc := hz₀_coord ⟨i, by simp [A_act, hgi]⟩; dsimp only [v] at hc
            rw [inner_add_right, hc]; split_ifs with hui
            · simp [hα_strict i hui]
            · linarith [le_abs_self (inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) α)],
            (hobj_orth (α + z₀) fun i hui ↦ by
              rw [inner_add_right, hα_strict i hui, hz₀_strict i hui, add_zero]).le⟩)
          ((mem_criticalCone_iff _).mpr ⟨fun i hgi ↦ by
            have hc := hz₀_coord ⟨i, by simp [A_act, hgi]⟩; dsimp only [v] at hc; rw [hc]
            split_ifs <;> simp [abs_nonneg], (hobj_orth z₀ hz₀_strict).le⟩)
      simpa using AffineSubspace.vadd_mem_of_mem_direction hdir
        (subset_affineSpan ℝ _ (P.zero_mem_criticalCone xBar yBar))
    have hprod_nn (i : Fin m) :
        0 ≤ β i * inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) α := by
      have hr2 := hrow2_lim i
      rcases (hw₀_Icc i).1.eq_or_lt with hw0 | hw_pos
      · simp [show inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) α = 0 by
          rw [← hw0] at hr2; linarith]
      · have hβ_eq : β i = ((1 - w₀ i) / w₀ i) *
            inner ℝ (∇ (fun y' ↦ P.lowerIneq xBar y' i) yBar) α := by
          field_simp [hw_pos.ne']; linarith
        rw [hβ_eq, mul_assoc]
        exact mul_nonneg (div_nonneg (by linarith [(hw₀_Icc i).2]) hw_pos.le) (mul_self_nonneg _)
    have hα_zero : α = 0 := by_contra fun hα_ne ↦ by
      have h0 := congrArg (inner ℝ · α) hrow1_lim
      simp only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left] at h0
      linarith [hssosc α hα_aff hα_ne, Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hprod_nn i]
    have hβ_zero : β = 0 := by
      ext i; exact (P.lowerLevelNLP_hasLICQ_iff xBar yBar).mp hlicq β (fun j hgj_ne ↦ by
        have hr2 := hrow2_lim j
        rw [hw₀_inact j (lt_of_le_of_ne (hg_le j) hgj_ne)] at hr2; linarith)
        (by simpa [hα_zero] using hrow1_lim) i
    rw [show u₀ = 0 from WithLp.ofLp_injective 2 (Prod.ext hα_zero hβ_zero),
      norm_zero] at hu₀_norm; linarith
  obtain ⟨δ₀, hδ₀, c, hc, hcoercive⟩ := hcoercive
  obtain ⟨M_g, hMg_bound⟩ := (isCompact_closedBall (WithLp.toLp 2 (xBar, yBar)) 1).bddAbove_image
    (continuous_norm.comp
      (contDiff_sliceY (P.hasStandingSmoothness_def.mp hsmooth).2.2.2.2).continuous).continuousOn
  let c_d := min 1 (ρBar / 2); let M_g' := max 0 M_g
  have hcd_pos : 0 < c_d := lt_min zero_lt_one (half_pos hρBar)
  have hK_ge_one : 1 ≤ 1 + (2 / ρBar) * M_g' + c_d⁻¹ := by
    have : 0 ≤ (2 / ρBar) * M_g' + c_d⁻¹ := by positivity
    linarith
  refine ⟨min δ₀ (min 1 (ρBar / 2)), lt_min hδ₀ (lt_min zero_lt_one (half_pos hρBar)),
    c⁻¹ * (1 + (2 / ρBar) * M_g' + c_d⁻¹),
    mul_pos (inv_pos.mpr hc) (zero_lt_one.trans_le hK_ge_one),
    fun r ρ hr hρ hrρ xys hxys ↦ ?_⟩
  let x := xys.ofLp.1; let y := xys.ofLp.2.ofLp.1; let s := xys.ofLp.2.ofLp.2
  have hρ_half : ρBar / 2 ≤ ρ := by
    have h1 := norm_snd_le_of_withLp (WithLp.toLp 2 (r, ρ) - WithLp.toLp 2 ((0 : ℝ), ρBar))
    have h2 : ‖WithLp.toLp 2 (r, ρ) - WithLp.toLp 2 ((0 : ℝ), ρBar)‖ < ρBar / 2 :=
      (Metric.mem_ball.mp hrρ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [show (WithLp.toLp 2 (r, ρ) - WithLp.toLp 2 ((0 : ℝ), ρBar)).ofLp.2 = ρ - ρBar from rfl,
      Real.norm_eq_abs] at h1; linarith [(abs_lt.mp (h1.trans_lt h2)).1]
  have hxy_ball : WithLp.toLp 2 (x, y) ∈ Metric.closedBall (WithLp.toLp 2 (xBar, yBar)) 1 := by
    let δ := xys - WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))
    have h1 : ‖δ.ofLp.1‖ ^ 2 + ‖δ.ofLp.2‖ ^ 2 = ‖δ‖ ^ 2 := (WithLp.prod_norm_sq_eq_of_L2 δ).symm
    have h2 : ‖δ.ofLp.2.ofLp.1‖ ^ 2 ≤ ‖δ.ofLp.2‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_fst_le_of_withLp δ.ofLp.2)
    have h3 : ‖δ‖ ^ 2 ≤ 1 := by
      have hle : ‖δ‖ ≤ 1 :=
        (Metric.mem_ball.mp hxys).le.trans ((min_le_right _ _).trans (min_le_left _ _))
      nlinarith [norm_nonneg δ]
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖δ.ofLp.1‖ ^ 2 + ‖δ.ofLp.2.ofLp.1‖ ^ 2 ≤ 1; linarith
  have hDg_le : ‖fderiv ℝ (P.lowerIneq x) y‖ ≤ M_g' :=
    (hMg_bound ⟨_, hxy_ball, rfl⟩).trans (le_max_right 0 M_g)
  have hScale_symm : ‖(P.sbalScaleEquiv r ρ x y s hr hρ).symm.toContinuousLinearMap‖ ≤
      1 + (2 / ρBar) * M_g' + c_d⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have hdInv (i : Fin m) : |(P.sbalScaleDiag r ρ x y s i)⁻¹| ≤ c_d⁻¹ := by
      have hcd_le := (min_le_min_left 1 hρ_half).trans (P.sbalScaleDiag_bounds hr hρ x y s i).1
      rw [abs_of_pos (inv_pos.mpr (hcd_pos.trans_le hcd_le))]; exact inv_anti₀ hcd_pos hcd_le
    have hadj : ‖(1 / ρ) • (fderiv ℝ (P.lowerIneq x) y).adjoint u.ofLp.2‖ ≤
        (2 / ρBar) * M_g' * ‖u‖ := by
      have hρ_inv : 1 / ρ ≤ 2 / ρBar := by rw [div_le_div_iff₀ hρ hρBar]; linarith
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hρ.le)]
      calc _ ≤ (2 / ρBar) * (‖(fderiv ℝ (P.lowerIneq x) y).adjoint‖ * ‖u.ofLp.2‖) :=
            mul_le_mul hρ_inv (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)
        _ ≤ (2 / ρBar) * (M_g' * ‖u‖) := mul_le_mul_of_nonneg_left (mul_le_mul
            (by rw [LinearIsometryEquiv.norm_map]; exact hDg_le) (norm_snd_le_of_withLp u)
            (norm_nonneg _) (le_max_left 0 M_g)) (by positivity)
        _ = _ := by ring
    have h2 : ‖-diagEuclideanCLM (fun i ↦ (P.sbalScaleDiag r ρ x y s i)⁻¹) u.ofLp.2‖ ≤
        c_d⁻¹ * ‖u‖ := by
      rw [norm_neg]; exact (norm_diagEuclideanCLM_apply_le (inv_nonneg.mpr hcd_pos.le) hdInv
        u.ofLp.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le_of_withLp u) (by positivity))
    change ‖(P.sbalScaleEquiv r ρ x y s hr hρ).symm u‖ ≤ _; rw [sbalScaleEquiv_symm_apply]
    have hadd (a : Euc l) (b : Euc m) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
      change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2; nlinarith [norm_nonneg a, norm_nonneg b]
    exact (hadd _ _).trans (by
      linarith [norm_sub_le u.ofLp.1 ((1 / ρ) • (fderiv ℝ (P.lowerIneq x) y).adjoint u.ofLp.2),
        norm_fst_le_of_withLp u, hadj, h2])
  have hB_bound := hcoercive r ρ hr hρ (Metric.ball_subset_ball (min_le_left _ _) hrρ) xys
    (Metric.ball_subset_ball (min_le_left _ _) hxys)
  let B := P.sbalOperatorB r ρ x y s
  have hinj : Function.Injective B.toLinearMap := fun u v huv ↦ by
    have hle := hB_bound (u - v)
    rw [show B (u - v) = 0 from by rw [B.map_sub]; exact sub_eq_zero.mpr huv, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc)
      (norm_nonneg _)))
  let eB : YS l m ≃L[ℝ] YS l m := (LinearEquiv.ofBijective B.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have heB_norm : ‖eB.symm.toContinuousLinearMap‖ ≤ c⁻¹ := ContinuousLinearMap.opNorm_le_bound _
    (inv_nonneg.mpr hc.le) fun w ↦ by
      have hb := hB_bound (eB.symm w)
      rw [show B (eB.symm w) = w from eB.apply_symm_apply w] at hb
      calc ‖eB.symm.toContinuousLinearMap w‖ = ‖eB.symm w‖ := rfl
        _ ≤ c⁻¹ * (c * ‖eB.symm w‖) := by rw [inv_mul_cancel_left₀ hc.ne']
        _ ≤ c⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hc.le)
  set eScale := P.sbalScaleEquiv r ρ x y s hr hρ
  refine ⟨(hasBoundedInverseCLM_iff).mpr ⟨eB.trans eScale, ?_, ?_⟩,
    (hasBoundedInverseCLM_iff).mpr
      ⟨eB, rfl, heB_norm.trans (le_mul_of_one_le_right (inv_nonneg.mpr hc.le) hK_ge_one)⟩⟩
  · rw [show (eB.trans eScale).toContinuousLinearMap =
      eScale.toContinuousLinearMap.comp eB.toContinuousLinearMap from by ext v; simp,
      show xys.ofLp.2 = WithLp.toLp 2 (y, s) from rfl,
      P.fderiv_sbalMapC_ys_eq hsmooth hr hρ x y s]; rfl
  · rw [show (eB.trans eScale).symm.toContinuousLinearMap =
      eB.symm.toContinuousLinearMap.comp eScale.symm.toContinuousLinearMap from by ext v; simp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul heB_norm hScale_symm (norm_nonneg _) (inv_nonneg.mpr hc.le))

/-- Punctured-ball nonsingularity of $\nabla_{(y,s)} C^{r,\rho}(x, y, s)$ and
$\tilde{B}^{r,\rho}(x, y, s)$ around a KKT point satisfying lower-level strong regularity. -/
theorem exists_ball_bijective_fderiv_sbalMapC_ys (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {ρBar : ℝ}
    (hsmooth : P.HasStandingSmoothness) (hkkt : P.IsLowerKKT xBar yBar uBar)
    (hsr : P.HasLowerStrongRegularity xBar yBar uBar) (hρBar : 0 < ρBar) :
    ∃ δ₁ > (0 : ℝ),
      ∀ r ρ : ℝ, 0 < r → 0 < ρ →
        WithLp.toLp 2 (r, ρ) ∈ Metric.ball (WithLp.toLp 2 ((0 : ℝ), ρBar)) δ₁ →
        ∀ xys : WithLp 2 (EuclideanSpace ℝ (Fin d) ×
            WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))),
          xys ∈ Metric.ball (WithLp.toLp 2 (xBar, WithLp.toLp 2 (yBar, uBar))) δ₁ →
          Function.Bijective
            (fderiv ℝ (fun ys : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ↦
                P.sbalMapC r ρ xys.ofLp.1 ys.ofLp.1 ys.ofLp.2) xys.ofLp.2) ∧
          Function.Bijective
            (P.sbalOperatorB r ρ xys.ofLp.1 xys.ofLp.2.ofLp.1 xys.ofLp.2.ofLp.2) := by
  obtain ⟨δ₁, hδ₁, _, _, hbound⟩ := P.exists_uniform_sbal_inverse_bound hsmooth hkkt hsr hρBar
  refine ⟨δ₁, hδ₁, fun r ρ hr hρ hrρ xys hxys ↦ ?_⟩
  obtain ⟨hC, hB⟩ := hbound r ρ hr hρ hrρ xys hxys
  rw [hasBoundedInverseCLM_iff] at hC hB; rcases hC with ⟨eC, heC, _⟩; rcases hB with ⟨eB, heB, _⟩
  exact ⟨heC ▸ eC.bijective, heB ▸ eB.bijective⟩

/-! ### Section 3: KKT Perturbation Residual Bounds and Counterexample -/

/-- Coordinatewise bounds $0 \le \psi_i^{r,\rho}(x, y, u) \le \sqrt{r \rho}$ at a KKT pair. -/
theorem sbalPsi_mem_Icc_of_isLowerKKT (P : BilevelProblem d l m p q)
    {r ρ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)}
    (hkkt : P.IsLowerKKT x y u) (hr : 0 ≤ r) (hρ : 0 < ρ) (i : Fin m) :
    0 ≤ P.sbalPsi r ρ x y u i ∧ P.sbalPsi r ρ x y u i ≤ Real.sqrt (r * ρ) := by
  rcases (P.isLowerKKT_iff_gradient).mp hkkt with ⟨hg_le, hu_nn, hcompl, _⟩
  rw [sbalPsi_apply, sbalZ_apply]
  have hrρ : 0 ≤ r * ρ := mul_nonneg hr hρ.le
  have hrad (a : ℝ) (ha : 0 ≤ a) : a ≤ Real.sqrt (a ^ 2 + 4 * r * ρ) ∧
      Real.sqrt (a ^ 2 + 4 * r * ρ) ≤ a + 2 * Real.sqrt (r * ρ) :=
    ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [Real.sq_sqrt hrρ, mul_nonneg ha (Real.sqrt_nonneg (r * ρ))]⟩⟩
  rcases mul_eq_zero.mp (hcompl i) with hui | hgi
  · obtain ⟨h1, h2⟩ := hrad (-P.lowerIneq x y i) (neg_nonneg.mpr (hg_le i))
    rw [show (-P.lowerIneq x y i) ^ 2 = P.lowerIneq x y i ^ 2 from by ring] at h1 h2
    simp only [hui, mul_zero, zero_add]; exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hrad (ρ * u i) (mul_nonneg hρ.le (hu_nn i))
    simp only [hgi, add_zero]; exact ⟨by linarith, by linarith⟩

/-- Euclidean norm bound $\|\psi^{r,\rho}(x, y, u)\| \le \sqrt{m}\sqrt{r\rho}$ at a KKT pair. -/
theorem norm_sbalPsi_le_of_isLowerKKT (P : BilevelProblem d l m p q)
    {r ρ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)}
    (hkkt : P.IsLowerKKT x y u) (hr : 0 ≤ r) (hρ : 0 < ρ) :
    ‖P.sbalPsi r ρ x y u‖ ≤ Real.sqrt m * Real.sqrt (r * ρ) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg m)]
  calc ∑ i : Fin m, ‖P.sbalPsi r ρ x y u i‖ ^ 2
      ≤ ∑ _i : Fin m, (Real.sqrt (r * ρ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨h0, h1⟩ := P.sbalPsi_mem_Icc_of_isLowerKKT hkkt hr hρ i
        rw [Real.norm_of_nonneg h0]; exact (sq_le_sq₀ h0 (Real.sqrt_nonneg _)).mpr h1
    _ = m * (Real.sqrt (r * ρ)) ^ 2 := by simp [nsmul_eq_mul]

/-- Primal residual bound $\|\phi^{r,\rho}(x, y, u)\| \le (m C / \rho)\sqrt{r\rho}$. -/
theorem norm_sbalPhi_le_of_isLowerKKT (P : BilevelProblem d l m p q) {L C : ℝ}
    (hbounds : P.HasLowerSmoothnessBounds L C)
    {r ρ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)}
    (hkkt : P.IsLowerKKT x y u) (hr : 0 ≤ r) (hρ : 0 < ρ) :
    ‖P.sbalPhi r ρ x y u‖ ≤ (m * C / ρ) * Real.sqrt (r * ρ) := by
  rw [hasLowerSmoothnessBounds_def] at hbounds; have hC_nn : 0 ≤ C := hbounds.2.1.le
  have hCLip := lipschitzWith_of_ae_norm_fderiv_le (μ := MeasureTheory.volume)
    ((LipschitzWith.of_dist_le_mul (K := ⟨L, hbounds.1⟩) fun y₁ y₂ ↦ by
      have h2 : ‖WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₂)‖ = ‖y₁ - y₂‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        change ‖x - x‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 = ‖y₁ - y₂‖ ^ 2; simp
      rw [dist_eq_norm, dist_eq_norm]
      exact (hbounds.2.2.1 (WithLp.toLp 2 (x, y₁)) (WithLp.toLp 2 (x, y₂))).2.2.2.1.trans_eq
        (congrArg (L * ·) h2)).isLipschitz) hC_nn
    (Eventually.of_forall fun y' ↦ (hbounds.2.2.2 x y').2.2.2.1)
  have hgrad_le (i : Fin m) : ‖∇ (fun y' ↦ P.lowerIneq x y' i) y‖ ≤ C := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ
      (LipschitzWith.of_dist_le_mul (K := ⟨C, hC_nn⟩) fun y₁ y₂ ↦
        (PiLp.norm_apply_le (P.lowerIneq x y₁ - P.lowerIneq x y₂) i).trans
          (by simpa [dist_eq_norm] using hCLip.dist_le_mul y₁ y₂))
  rcases (P.isLowerKKT_iff_gradient).mp hkkt with ⟨_, _, _, hstat⟩
  have hphi_eq : P.sbalPhi r ρ x y u =
      ∑ i : Fin m, (P.sbalPsi r ρ x y u i / ρ) • ∇ (fun y' ↦ P.lowerIneq x y' i) y := by
    rw [sbalPhi_def, eq_neg_of_add_eq_zero_left hstat, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← sub_smul]; congr 1
    rw [sbalPsi_apply, P.sbalZ_add_lowerIneq_eq_sub r ρ x y u i]; field_simp [hρ.ne']
  rw [hphi_eq]
  calc ‖∑ i : Fin m, (P.sbalPsi r ρ x y u i / ρ) • ∇ (fun y' ↦ P.lowerIneq x y' i) y‖
      ≤ ∑ i : Fin m, ‖(P.sbalPsi r ρ x y u i / ρ) • ∇ (fun y' ↦ P.lowerIneq x y' i) y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, (Real.sqrt (r * ρ) / ρ) * C := Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨h0, h1⟩ := P.sbalPsi_mem_Icc_of_isLowerKKT hkkt hr hρ i
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg h0 hρ.le)]
        exact mul_le_mul (div_le_div_of_nonneg_right h1 hρ.le) (hgrad_le i) (norm_nonneg _)
          (by positivity)
    _ = (m * C / ρ) * Real.sqrt (r * ρ) := by simp [nsmul_eq_mul]; ring

/-- Repaired KKT residual bound
$\|C^{r,\rho}(x, y, u)\| \le (\sqrt{m} + m C / \rho)\sqrt{r\rho}$. -/
theorem norm_sbalMapC_le_of_isLowerKKT (P : BilevelProblem d l m p q) {L C : ℝ}
    (hbounds : P.HasLowerSmoothnessBounds L C)
    {r ρ : ℝ} {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)}
    (hkkt : P.IsLowerKKT x y u) (hr : 0 ≤ r) (hρ : 0 < ρ) :
    ‖P.sbalMapC r ρ x y u‖ ≤ (Real.sqrt m + m * C / ρ) * Real.sqrt (r * ρ) := by
  rw [sbalMapC_def]
  have hadd : ‖WithLp.toLp 2 (P.sbalPhi r ρ x y u, P.sbalPsi r ρ x y u)‖ ≤
      ‖P.sbalPhi r ρ x y u‖ + ‖P.sbalPsi r ρ x y u‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    change ‖P.sbalPhi r ρ x y u‖ ^ 2 + ‖P.sbalPsi r ρ x y u‖ ^ 2 ≤
      (‖P.sbalPhi r ρ x y u‖ + ‖P.sbalPsi r ρ x y u‖) ^ 2
    nlinarith [norm_nonneg (P.sbalPhi r ρ x y u), norm_nonneg (P.sbalPsi r ρ x y u)]
  calc ‖WithLp.toLp 2 (P.sbalPhi r ρ x y u, P.sbalPsi r ρ x y u)‖
      ≤ ‖P.sbalPhi r ρ x y u‖ + ‖P.sbalPsi r ρ x y u‖ := hadd
    _ ≤ (m * C / ρ) * Real.sqrt (r * ρ) + Real.sqrt m * Real.sqrt (r * ρ) :=
        add_le_add (P.norm_sbalPhi_le_of_isLowerKKT hbounds hkkt hr hρ)
          (P.norm_sbalPsi_le_of_isLowerKKT hkkt hr hρ)
    _ = (Real.sqrt m + m * C / ρ) * Real.sqrt (r * ρ) := by ring

end BilevelProblem

/-- Explicit smooth strongly regular counterexample showing the necessity of $\sqrt{m}$ in the
dual and combined KKT residual bounds for $m = 2$. -/
theorem exists_counterexample_lemma_3_2 :
    ∃ (P : BilevelProblem 1 2 2 1 1) (L : ℝ),
      P.HasStandingSmoothness ∧
      P.HasLowerSmoothnessBounds L (1 / 5 : ℝ) ∧
      P.IsLowerKKT 0 0 0 ∧
      P.HasLowerStrongRegularity 0 0 0 ∧
      ‖P.sbalPsi 1 1 0 0 0‖ = Real.sqrt 2 ∧
      ‖P.sbalMapC 1 1 0 0 0‖ = Real.sqrt (101 / 50 : ℝ) ∧
      (1 + (2 : ℝ) * (1 / 5 : ℝ) / 1) * Real.sqrt (1 * 1) < ‖P.sbalMapC 1 1 0 0 0‖ := by
  let P : BilevelProblem 1 2 2 1 1 :=
    { upperObj := fun _ _ ↦ 0, upperIneq := fun _ _ ↦ 0, upperEq := fun _ _ ↦ 0
      lowerObj := fun _ y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
      lowerIneq := fun _ y ↦ WithLp.toLp 2 fun i : Fin 2 ↦ (1 / 10 : ℝ) * Real.sin (y i) }
  let pr : Fin 2 → Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj
  let ei : Fin 2 → Euc 2 := fun i ↦ EuclideanSpace.single i 1
  have hgrad_f (x : Euc 1) (y : Euc 2) : ∇ (P.lowerObj x) y = y := by
    have hf := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; simp [InnerProductSpace.toDual_apply_apply] :
        (1 / 2 : ℝ) • (2 • innerSL ℝ y) = (InnerProductSpace.toDual ℝ (Euc 2)) y)
    rw [gradient, hf.fderiv, LinearIsometryEquiv.symm_apply_apply]
  have hg_fd (y : Euc 2) (i : Fin 2) : HasFDerivAt (fun z : Euc 2 ↦ (1 / 10 : ℝ) * Real.sin (z i))
      (((1 / 10 : ℝ) * Real.cos (y i)) • pr i) y :=
    (((Real.hasDerivAt_sin (y i)).comp_hasFDerivAt y (pr i).hasFDerivAt).const_mul
      (1 / 10 : ℝ)).congr_fderiv (by ext v; simp [smul_smul])
  have hfderiv_g (x : Euc 1) (y : Euc 2) : fderiv ℝ (P.lowerIneq x) y =
      diagEuclideanCLM (fun i : Fin 2 ↦ (1 / 10 : ℝ) * Real.cos (y i)) := by
    have hg' := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp y
      (hasFDerivAt_pi.mpr (hg_fd y))).fderiv
    change fderiv ℝ (P.lowerIneq x) y = _ at hg'
    rw [hg']; ext v j; simp [diagEuclideanCLM_apply, pr]
  have hgrad_g (x : Euc 1) (y : Euc 2) (i : Fin 2) : ∇ (fun z ↦ P.lowerIneq x z i) y =
      ((1 / 10 : ℝ) * Real.cos (y i)) • ei i := by
    have h1 := (hg_fd y i).congr_fderiv (by
      ext v; simp only [smul_apply, pr, ei, EuclideanSpace.coe_proj, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
        EuclideanSpace.inner_single_left, one_mul] :
      ((1 / 10 : ℝ) * Real.cos (y i)) • pr i =
        (InnerProductSpace.toDual ℝ (Euc 2)) (((1 / 10 : ℝ) * Real.cos (y i)) • ei i))
    rw [gradient]; exact (congrArg _ h1.fderiv).trans (LinearIsometryEquiv.symm_apply_apply _ _)
  have hfderiv_grad_g (x : Euc 1) (y : Euc 2) (i : Fin 2) :
      fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y =
      ContinuousLinearMap.smulRight ((-(1 / 10 : ℝ) * Real.sin (y i)) • pr i) (ei i) := by
    have hcos := ((((Real.hasDerivAt_cos (y i)).comp_hasFDerivAt y
      (pr i).hasFDerivAt).const_mul (1 / 10 : ℝ)).congr_fderiv (by ext v; simp; ring :
      (1 / 10 : ℝ) • (-Real.sin (y i) • pr i) =
        (-(1 / 10 : ℝ) * Real.sin (y i)) • pr i)).smul_const (ei i)
    rw [show (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') =
      fun y' ↦ (1 / 10 * (Real.cos ∘ ⇑(pr i)) y') • ei i from funext fun y' ↦ hgrad_g x y' i,
      hcos.fderiv]
  have hfg_y (x' : Euc 1) (y' : Euc 2) :
      fderiv ℝ (fun z ↦ ∇ (P.lowerObj x') z) y' = ContinuousLinearMap.id ℝ (Euc 2) := by
    rw [show (fun z ↦ ∇ (P.lowerObj x') z) = ⇑(ContinuousLinearMap.id ℝ (Euc 2))
      from funext fun z ↦ hgrad_f x' z, ContinuousLinearMap.fderiv]
  have hsmooth : P.HasStandingSmoothness := by
    rw [BilevelProblem.hasStandingSmoothness_def]
    let sndP := WithLp.sndL 2 ℝ (Euc 1) (Euc 2)
    refine ⟨contDiff_const, contDiff_const, contDiff_const,
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp sndP.contDiff)).of_le le_top,
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp (contDiff_pi.mpr
        fun i ↦ (contDiff_const.mul (Real.contDiff_sin.comp
          (((pr i).comp sndP).contDiff))).of_le le_top)⟩
  have h0fx (x' : Euc 1) (y' : Euc 2) : fderiv ℝ (fun x'' ↦ ∇ (P.lowerObj x'') y') x' = 0 := by
    rw [show (fun x'' ↦ ∇ (P.lowerObj x'') y') = fun _ ↦ y' from funext fun x'' ↦ hgrad_f x'' y']
    simp
  have h0gx (i : Fin 2) (x' : Euc 1) (y' : Euc 2) :
      fderiv ℝ (fun x'' ↦ ∇ (fun z ↦ P.lowerIneq x'' z i) y') x' = 0 := by simp [hgrad_g]
  have hsmul_norm (a : ℝ) (i : Fin 2) :
      ‖ContinuousLinearMap.smulRight (a • pr i) (ei i)‖ ≤ |a| :=
    ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ by
      dsimp only [pr, ei]
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, PiLp.norm_single,
        norm_one, mul_one, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (abs_nonneg _)
  have htrig (f : ℝ → ℝ) (hf : LipschitzWith 1 f) (i : Fin 2) (u v : Euc 2) :
      |(1 / 10 : ℝ) * f (u i) - (1 / 10 : ℝ) * f (v i)| ≤ (1 / 10 : ℝ) * ‖u - v‖ := by
    have h := hf.dist_le_mul (u i) (v i); simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    have hc : |u i - v i| ≤ ‖u - v‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    exact mul_le_mul_of_nonneg_left (h.trans hc) (by norm_num)
  have hbounds : P.HasLowerSmoothnessBounds (1 : ℝ) (1 / 5 : ℝ) := by
    rw [BilevelProblem.hasLowerSmoothnessBounds_def]
    refine ⟨by norm_num, by norm_num, fun xy₁ xy₂ ↦ ?_, fun x y ↦ ?_⟩
    · have hy_le := BilevelProblem.norm_snd_le_of_withLp (xy₁ - xy₂)
      have hsin (i : Fin 2) : |(1 / 10 : ℝ) * Real.sin (xy₁.ofLp.2 i) -
          (1 / 10 : ℝ) * Real.sin (xy₂.ofLp.2 i)| ≤ (1 / 10 : ℝ) * ‖xy₁ - xy₂‖ :=
        (htrig Real.sin Real.lipschitzWith_sin i xy₁.ofLp.2 xy₂.ofLp.2).trans
          (mul_le_mul_of_nonneg_left hy_le (by norm_num))
      have hcos (i : Fin 2) : |(1 / 10 : ℝ) * Real.cos (xy₁.ofLp.2 i) -
          (1 / 10 : ℝ) * Real.cos (xy₂.ofLp.2 i)| ≤ (1 / 10 : ℝ) * ‖xy₁ - xy₂‖ :=
        (htrig Real.cos Real.lipschitzWith_cos i xy₁.ofLp.2 xy₂.ofLp.2).trans
          (mul_le_mul_of_nonneg_left hy_le (by norm_num))
      refine ⟨by simpa [hgrad_f] using hy_le, by simp [h0fx], by simp [hfg_y], ?_,
        by simp [P], ?_, fun i ↦ by simp [h0gx], fun i ↦ ?_⟩
      · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two]
        have hs2 (i : Fin 2) : ‖(P.lowerIneq xy₁.ofLp.1 xy₁.ofLp.2 -
            P.lowerIneq xy₂.ofLp.1 xy₂.ofLp.2) i‖ ^ 2 ≤ ((1 / 10 : ℝ) * ‖xy₁ - xy₂‖) ^ 2 := by
          simpa [P, Real.norm_eq_abs, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
            (hsin i)
        nlinarith [hs2 0, hs2 1, sq_nonneg ‖xy₁ - xy₂‖]
      · rw [hfderiv_g, hfderiv_g]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        rw [show (diagEuclideanCLM (fun i ↦ (1 / 10 : ℝ) * Real.cos (xy₁.ofLp.2 i)) -
              diagEuclideanCLM (fun i ↦ (1 / 10 : ℝ) * Real.cos (xy₂.ofLp.2 i))) v =
            diagEuclideanCLM (fun i ↦ (1 / 10 : ℝ) * Real.cos (xy₁.ofLp.2 i) -
              (1 / 10 : ℝ) * Real.cos (xy₂.ofLp.2 i)) v from by
          ext i; simp [diagEuclideanCLM_apply]; ring]
        exact (BilevelProblem.norm_diagEuclideanCLM_apply_le (by positivity) hcos v).trans
          (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (xy₁ - xy₂)]) (norm_nonneg v))
      · rw [hfderiv_grad_g, hfderiv_grad_g, show ContinuousLinearMap.smulRight
            ((-(1 / 10 : ℝ) * Real.sin (xy₁.ofLp.2 i)) • pr i) (ei i) -
            ContinuousLinearMap.smulRight
            ((-(1 / 10 : ℝ) * Real.sin (xy₂.ofLp.2 i)) • pr i) (ei i) =
            ContinuousLinearMap.smulRight ((-((1 / 10 : ℝ) * Real.sin (xy₁.ofLp.2 i) -
              (1 / 10 : ℝ) * Real.sin (xy₂.ofLp.2 i))) • pr i) (ei i) from by
          ext v; simp; ring]
        refine (hsmul_norm _ i).trans ?_; rw [abs_neg]
        linarith [hsin i, norm_nonneg (xy₁ - xy₂)]
    · refine ⟨by rw [h0fx, norm_zero]; norm_num, ?_, by simp [P], ?_,
        fun i ↦ by rw [h0gx, norm_zero]; norm_num, fun i ↦ ?_⟩
      · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two]
        have ha (i : Fin 2) : ‖P.lowerIneq x y i‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
          simpa [P, Real.norm_eq_abs, sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr
            (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
                nlinarith [Real.abs_sin_le_one (y i)] : |(1 / 10 : ℝ) * Real.sin (y i)| ≤ 1 / 10)
        linarith [ha 0, ha 1]
      · rw [hfderiv_g]; exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦
          BilevelProblem.norm_diagEuclideanCLM_apply_le (by norm_num) (fun i ↦ by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
            nlinarith [Real.abs_cos_le_one (y i)]) v
      · rw [hfderiv_grad_g]; refine (hsmul_norm _ i).trans ?_
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
        exact (mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one (y i))).trans
          (by norm_num)
  have hkkt : P.IsLowerKKT 0 0 0 := (BilevelProblem.isLowerKKT_iff_gradient _).mpr
    ⟨fun i ↦ by simp [P], fun i ↦ by simp, fun i ↦ by simp, by simp [hgrad_f]⟩
  have hsr : P.HasLowerStrongRegularity 0 0 0 := by
    rw [BilevelProblem.hasLowerStrongRegularity_iff, BilevelProblem.lowerLevelNLP_hasLICQ_iff]
    refine ⟨fun lam _ hsum i ↦ ?_, fun dy _ hdy ↦ ?_⟩
    · have h0 := congr_arg (inner ℝ · (ei i)) hsum
      simp only [sum_inner, hgrad_g, ei, PiLp.zero_apply, Real.cos_zero, mul_one, inner_smul_left,
        RCLike.conj_to_real, EuclideanSpace.inner_single_right, one_mul, inner_zero_left] at h0
      have h1 : (∑ x : Fin 2, lam x * (1 / 10 * if x = i then (1 : ℝ) else 0)) = 0 := by
        simpa [PiLp.single_apply, Pi.single_apply] using h0
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      linarith
    · rw [BilevelProblem.lowerLagrangianHessianYY_apply, hfg_y, ContinuousLinearMap.id_apply,
        Finset.sum_eq_zero (fun i _ ↦ by simp), add_zero, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hdy)
  have hg0 (i : Fin 2) : P.lowerIneq 0 0 i = 0 := by simp [P]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpsi_val : ‖P.sbalPsi 1 1 0 0 0‖ = Real.sqrt 2 := by
    have hc (i : Fin 2) : P.sbalPsi 1 1 0 0 0 i = 1 := by
      rw [BilevelProblem.sbalPsi_apply, BilevelProblem.sbalZ_apply, hg0 i]; norm_num [hsqrt4]
    rw [← Real.sqrt_sq (norm_nonneg (P.sbalPsi 1 1 0 0 0)), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    change Real.sqrt (‖P.sbalPsi 1 1 0 0 0 0‖ ^ 2 + ‖P.sbalPsi 1 1 0 0 0 1‖ ^ 2) = Real.sqrt 2
    rw [hc 0, hc 1]; norm_num
  have hC_val : ‖P.sbalMapC 1 1 0 0 0‖ = Real.sqrt (101 / 50 : ℝ) := by
    have hκj (j : Fin 2) : P.sbalKappa 1 1 0 0 0 j = 1 := by
      rw [BilevelProblem.sbalKappa_apply, BilevelProblem.sbalZ_apply, hg0 j]; norm_num [hsqrt4]
    have hphi_c (i : Fin 2) : P.sbalPhi 1 1 0 0 0 i = 1 / 10 := by
      rw [BilevelProblem.sbalPhi_def, hgrad_f, zero_add]
      simp only [Fin.sum_univ_two, hκj, hgrad_g, ei, PiLp.zero_apply, Real.cos_zero, mul_one,
        div_one, one_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      fin_cases i <;> norm_num
    have hphi_sq : ‖P.sbalPhi 1 1 0 0 0‖ ^ 2 = (1 / 50 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖P.sbalPhi 1 1 0 0 0 0‖ ^ 2 + ‖P.sbalPhi 1 1 0 0 0 1‖ ^ 2 = 1 / 50
      rw [hphi_c 0, hphi_c 1]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg (P.sbalMapC 1 1 0 0 0)), show ‖P.sbalMapC 1 1 0 0 0‖ ^ 2 =
        101 / 50 from by
      rw [BilevelProblem.sbalMapC_def, WithLp.prod_norm_sq_eq_of_L2]
      change ‖P.sbalPhi 1 1 0 0 0‖ ^ 2 + ‖P.sbalPsi 1 1 0 0 0‖ ^ 2 = 101 / 50
      rw [hphi_sq, show ‖P.sbalPsi 1 1 0 0 0‖ ^ 2 = 2 from by
        rw [hpsi_val, Real.sq_sqrt (by norm_num)]]
      norm_num]
  refine ⟨P, 1, hsmooth, hbounds, hkkt, hsr, hpsi_val, hC_val, ?_⟩
  rw [hC_val, show (1 + (2 : ℝ) * (1 / 5 : ℝ) / 1) * Real.sqrt (1 * 1) = (7 / 5 : ℝ) from by
    norm_num, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Papers.arxiv_2408_09661
