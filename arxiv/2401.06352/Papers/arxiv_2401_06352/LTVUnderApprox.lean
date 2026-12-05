module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Liu, Chris Manzie, Peter M. Dower,
   "A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable Sets for
   Linear Time-Varying Systems", arXiv:2401.06352 (v2), https://arxiv.org/abs/2401.06352, DOI:
   https://doi.org/10.1109/TAC.2024.3512619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06352.ApproximateReachability
public import Papers.arxiv_2401_06352.EllipsoidCalculus

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Section 4.1: LTV Setup, Ellipsoidal Under-Approximations, Tightness, and Algorithm 1

This module formalizes Section 4.1 (`text/LTV_reachability.tex:22-324`) and Algorithm 1
(`text/LTV_reachability.tex:532-562`) of Vincent Liu, Chris Manzie, and Peter M. Dower,
*A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable Sets for Linear
Time-Varying Systems*, `arXiv:2401.06352v2`. All results are proved under standard Lean axioms.

## Main declarations

* `isControlFlowFieldOn_ltvField`, `hasConvexVelocitySetOn_ltvField`,
  `isClassZ_underApproxEllipsoidVal`, `isClassZ_ellipsoidQuad`, `isClassZ_neg_ellipsoidQuad`:
  Assumptions 1–2 and Lemma 8 (class-`Z` regularity of ellipsoidal value functions).
* `qStarOp`, `posSemidef_qStarOp`, `underForcingOp`, `IsUnderApproxFVP`,
  `HasUniqueUnderApproxFVPSol`, `continuousOn_ellipsoidQuad_of_isUnderApproxFVP`,
  `contDiffOn_ellipsoidQuad_of_isUnderApproxFVP`: FVP operators, Assumption 3, and `C⁰`/`C¹`.
* `underApprox_brs_ltv`, `underApprox_brs_ltv_of_assumption3`,
  `mem_ellipsoidSet_underApprox_of_orthog_align`: Theorem 5(a) and 5(b).
* `singleIntegrator_neg_one_fvp_solution_not_posDef`,
  `singleIntegrator_pos_one_fvp_posDef_witness`: Remark 5 degeneracy and `PosDef` witness.
* `hasDerivAt_pmpAdjoint`, `mem_frontier_underApprox_and_brs_of_pmp`: Corollary 3 (PMP tightness).
* `orthogonalAlign_satisfies_underApprox_eq`, `minEigenvalue`, `alg1StepOrthog`,
  `alg1StepOrthog_spec`, `ellipsoidMaximizer_pmp_isMax`: Remark 6 bridge and Algorithm 1 rules.

## Source correspondence

- `eq: ellipsoidal approx: linear system` (`text/LTV_reachability.tex:22-33`):
  `isControlFlowFieldOn_ltvField`, `hasConvexVelocitySetOn_ltvField`.
- `lemma: ellipsoidal approx: min over quadratics attached sublevel set`:
  `isClassZ_underApproxEllipsoidVal`, `isClassZ_ellipsoidQuad`.
- `eq: ellipsoidal approx: under approx BRS dynamics + terminal condition`,
  `eq: ellipsoidal approx: under approx BRS Qu matrix`,
  `eq: ellipsoidal approx: under approx BRS Q star matrix`,
  `assumption: ellipsoidal approx: S matrix choice for positive definiteness`:
  `qStarOp`, `underForcingOp`, `IsUnderApproxFVP`, `HasUniqueUnderApproxFVPSol`.
- `theorem: ellipsoidal approx: under-approx BRS`: `underApprox_brs_ltv`,
  `underApprox_brs_ltv_of_assumption3`, `mem_ellipsoidSet_underApprox_of_orthog_align`.
- `remark: ellipsoidal approx: positive definiteness of ellipsoid shape`:
  `singleIntegrator_neg_one_fvp_solution_not_posDef`, `singleIntegrator_pos_one_fvp_posDef_witness`.
- `eq: ellipsoidal approx: PMP backwards dynamics for LTV system`,
  `corollary: ellipsoidal approx: tight under-approx of BRS`: `hasDerivAt_pmpAdjoint`,
  `mem_frontier_underApprox_and_brs_of_pmp`.
- `remark: ellipsoidal approx: rodrigues rotation formula`,
  `alg: tight under-approximating union` (steps 13–18, `text/LTV_reachability.tex:548-554`),
  `eq: ellipsoidal approx: maximising control for boundary solutions`:
  `orthogonalAlign_satisfies_underApprox_eq`, `minEigenvalue`, `alg1StepOrthog`,
  `alg1StepOrthog_spec`, `ellipsoidMaximizer_pmp_isMax`.
-/

public section

namespace Papers.arxiv_2401_06352

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder NNReal Topology ContDiff

private lemma toEuclideanLin_one (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.toEuclideanLin (1 : Matrix n n ℝ) = LinearMap.id := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

private lemma toEuclideanLin_mul {m k n : Type*} [Fintype k] [DecidableEq k] [Fintype n]
    [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma inner_toEuclideanLin_eq_transpose {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪z, B.toEuclideanLin u⟫_ℝ = ⟪Bᵀ.toEuclideanLin z, u⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma isSymm_inv_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    Q⁻¹.IsSymm := by
  simpa only [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
    hQ.inv.isHermitian.eq

private lemma isSymm_inv_sqrt_any {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ((CFC.sqrt Q)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_sqrt Q).eq]

private lemma continuous_matrix_transpose (n : ℕ) :
    Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ Mᵀ :=
  ((Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap).continuous_of_finiteDimensional

/-! ### 1. LTV Setup and Class-Z Regularity (Lemma 8) -/

section LTVSetupAndClassZ

section L2OpSetup
open scoped Matrix.Norms.L2Operator

private noncomputable def toEuclideanCLM_mat (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  ({ toFun := fun M ↦ (Matrix.toEuclideanLin M).toContinuousLinearMap
     map_add' := fun M N ↦ by ext v; simp
     map_smul' := fun c M ↦ by ext v; simp } :
    Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))).toContinuousLinearMap

private lemma continuousOn_toEuclideanLin_apply {α : Type*} [TopologicalSpace α] {n m : ℕ}
    {M : α → Matrix (Fin n) (Fin m) ℝ} {v : α → EuclideanSpace ℝ (Fin m)} {s : Set α}
    (hM : ContinuousOn M s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ (M x).toEuclideanLin (v x)) s :=
  isBoundedBilinearMap_apply.continuous.comp_continuousOn
    (((toEuclideanCLM_mat n m).continuous.comp_continuousOn hM).prodMk hv)

private lemma continuousOn_ltvField_aux {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {T : ℝ} (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (U : Set (EuclideanSpace ℝ (Fin m))) :
    ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin m) ↦
        ltvField A B q.1.1 q.1.2 q.2) ((Icc 0 T ×ˢ Set.univ) ×ˢ U) := by
  let dom : Set ((ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin m)) :=
    (Icc 0 T ×ˢ Set.univ) ×ˢ U
  have hA_on := continuousOn_toEuclideanLin_apply (s := dom) (hA.comp
    (continuous_fst.comp continuous_fst).continuousOn fun q (hq : q ∈ dom) ↦ hq.1.1)
    (continuous_snd.comp continuous_fst).continuousOn
  have hB_on := continuousOn_toEuclideanLin_apply (s := dom) (hB.comp
    (continuous_fst.comp continuous_fst).continuousOn fun q (hq : q ∈ dom) ↦ hq.1.1)
    continuous_snd.continuousOn
  simp_rw [ltvField_apply]; exact continuous_add.comp_continuousOn (hA_on.prodMk hB_on)

private lemma exists_bound_toEuclideanCLM_on {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} (hA : ContinuousOn A (Icc 0 T)) :
    ∃ Lf : ℝ, 0 ≤ Lf ∧ ∀ s ∈ Icc 0 T, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖(A s).toEuclideanLin (x - y)‖ ≤ Lf * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((toEuclideanCLM_mat n n).continuous.comp_continuousOn hA).norm
  refine ⟨max C 0, le_max_right _ _, fun s hs x y ↦
    (ContinuousLinearMap.le_opNorm (toEuclideanCLM_mat n n (A s)) (x - y)).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have hb := hC s hs
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hb; exact hb.trans (le_max_left _ _)

end L2OpSetup

/-- **Assumption 1** (`text/LTV_reachability.tex:32`): for `0 ≤ T` and continuous matrices
`A : [0, T] → ℝ^{n × n}`, `B : [0, T] → ℝ^{n × m}`, the LTV dynamics `ltvField A B` satisfies
`Dynamics.IsControlFlowFieldOn` on `[0, T]` with control set `ellipsoidSet p P`. -/
theorem isControlFlowFieldOn_ltvField {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (p : EuclideanSpace ℝ (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) :
    ∃ Lf : ℝ, Dynamics.IsControlFlowFieldOn (ltvField A B) (ellipsoidSet p P) 0 T Lf := by
  obtain ⟨Lf, _, hLf_lip⟩ := exists_bound_toEuclideanCLM_on hA
  refine ⟨Lf, Dynamics.isControlFlowFieldOn_iff.mpr
    ⟨hT, ‹0 ≤ Lf›, continuousOn_ltvField_aux hA hB (ellipsoidSet p P), fun s hs u _ x y ↦ ?_⟩⟩
  simp only [ltvField_apply, add_sub_add_right_eq_sub, ← map_sub]; exact hLf_lip s hs x y

/-- **Assumption 2** (`text/LTV_reachability.tex:32`): for `P.PosDef`, the LTV dynamics
`ltvField A B` has convex velocity sets over the ellipsoidal control set `ellipsoidSet p P`. -/
theorem hasConvexVelocitySetOn_ltvField {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef) (T : ℝ) :
    Dynamics.HasConvexVelocitySetOn (ltvField A B) (ellipsoidSet p P) 0 T := by
  simpa only [ltvField_def] using
    hasConvexVelocitySetOn_controlAffine_euclidean (f₁ := fun s x ↦ (A s).toEuclideanLin x)
      (F₂ := fun s _ ↦ (B s).toEuclideanLin) (convex_ellipsoidSet p hP)

/-- **Lemma 8** (`lemma: ellipsoidal approx: min over quadratics attached sublevel set`): if
`(Q i t).PosDef` for all `i : Fin n_q`, then `underApproxEllipsoidVal q Q t` belongs to
class `Z`. -/
theorem isClassZ_underApproxEllipsoidVal {n n_q : ℕ} [NeZero n_q]
    (q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n))
    (Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hQ : ∀ i : Fin n_q, (Q i t).PosDef) : IsClassZ (underApproxEllipsoidVal q Q t) :=
  isClassZ_iff.mpr fun _ hx r hr ↦ exists_ball_lt_zero_underApproxEllipsoidVal q Q t hQ hx r hr

/-- Single-ellipsoid specialization of Lemma 8: for `Q.PosDef`, `ellipsoidQuad q Q` belongs to
class `Z`. -/
theorem isClassZ_ellipsoidQuad {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) : IsClassZ (ellipsoidQuad q Q) := by
  have hz := isClassZ_underApproxEllipsoidVal (fun (_ : Fin 1) (_ : ℝ) ↦ q)
    (fun (_ : Fin 1) (_ : ℝ) ↦ Q) 0 fun _ ↦ hQ
  rwa [show underApproxEllipsoidVal (fun (_ : Fin 1) (_ : ℝ) ↦ q)
    (fun (_ : Fin 1) (_ : ℝ) ↦ Q) 0 = ellipsoidQuad q Q from
    funext fun x ↦ by rw [underApproxEllipsoidVal_apply, ciInf_unique]] at hz

/-- Dual zero-regularity of a single positive-definite ellipsoid quadratic:
`fun x ↦ -ellipsoidQuad q Q x` belongs to class `Z`. -/
theorem isClassZ_neg_ellipsoidQuad {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) : IsClassZ (fun x ↦ -ellipsoidQuad q Q x) := by
  rw [isClassZ_iff]; intro x_bar hx r hr
  have hnorm_one : ‖((CFC.sqrt Q)⁻¹).toEuclideanLin (x_bar - q)‖ = 1 := by
    have h0 : ellipsoidQuad q Q x_bar = 0 := by linarith
    rw [ellipsoidQuad_apply, inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq hQ, sub_eq_zero,
      sq_eq_one_iff] at h0
    exact h0.resolve_right fun hneg ↦
      by linarith [norm_nonneg (((CFC.sqrt Q)⁻¹).toEuclideanLin (x_bar - q))]
  have hd_pos : 0 < ‖x_bar - q‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, map_zero, norm_zero] at hnorm_one; norm_num at hnorm_one
  let c : ℝ := r / (2 * ‖x_bar - q‖)
  have hc_pos : 0 < c := div_pos hr (mul_pos two_pos hd_pos)
  refine ⟨x_bar + c • (x_bar - q), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hc_pos.le,
      show c * ‖x_bar - q‖ = r / 2 by dsimp only [c]; field_simp [hd_pos.ne']]; linarith
  · have hshift : x_bar + c • (x_bar - q) - q = (1 + c) • (x_bar - q) := by
      rw [add_smul, one_smul]; abel
    rw [neg_lt_zero, ellipsoidQuad_apply, inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq hQ,
      hshift, map_smul, norm_smul, hnorm_one, mul_one,
      Real.norm_of_nonneg (add_pos zero_lt_one hc_pos).le, sub_pos]; nlinarith

end LTVSetupAndClassZ

/-! ### 2. Under-Approximation FVP Operators, Assumption 3, and Regularity -/

section UnderApproxFVP

/-- Parameterized matrix operator `Q_*(t, Q) = Q^{-1/2} B(t) P B(t)ᵀ Q^{-1/2}`
(`eq: ellipsoidal approx: under approx BRS Q star matrix`, `text/LTV_reachability.tex:119`). -/
noncomputable def qStarOp {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (CFC.sqrt Q)⁻¹ * B t * P * (B t)ᵀ * (CFC.sqrt Q)⁻¹

/-- Function-level unfolding of `qStarOp`. -/
theorem qStarOp_def {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) :
    qStarOp B P = fun t Q ↦ (CFC.sqrt Q)⁻¹ * B t * P * (B t)ᵀ * (CFC.sqrt Q)⁻¹ := by rfl

/-- Pointwise evaluation of `qStarOp`. -/
@[simp, grind =]
theorem qStarOp_apply {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    qStarOp B P t Q = (CFC.sqrt Q)⁻¹ * B t * P * (B t)ᵀ * (CFC.sqrt Q)⁻¹ := by rfl

/-- For positive-semidefinite `P`, `qStarOp B P t Q` is positive semidefinite. -/
theorem posSemidef_qStarOp {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosSemidef) (t : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (qStarOp B P t Q).PosSemidef := by
  rw [show qStarOp B P t Q = ((CFC.sqrt Q)⁻¹ * B t) * P * ((CFC.sqrt Q)⁻¹ * B t).conjTranspose by
    rw [qStarOp_apply, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      (isSymm_inv_sqrt_any Q).eq]; simp only [Matrix.mul_assoc]]
  exact hP.mul_mul_conjTranspose_same ((CFC.sqrt Q)⁻¹ * B t)

/-- Parameterized under-approximation forcing operator
`R_i(t, Q) = Q^{1/2} (Q_*(t, Q)^{1/2} S(t) + S(t)ᵀ Q_*(t, Q)^{1/2}) Q^{1/2}`
(`eq: ellipsoidal approx: under approx BRS Qu matrix`, `text/LTV_reachability.tex:117-118`). -/
noncomputable def underForcingOp {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt Q * (CFC.sqrt (qStarOp B P t Q) * S t + (S t)ᵀ * CFC.sqrt (qStarOp B P t Q)) *
    CFC.sqrt Q

/-- Function-level unfolding of `underForcingOp`. -/
theorem underForcingOp_def {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    underForcingOp B P S = fun t Q ↦ CFC.sqrt Q * (CFC.sqrt (qStarOp B P t Q) * S t +
      (S t)ᵀ * CFC.sqrt (qStarOp B P t Q)) * CFC.sqrt Q := by rfl

/-- Pointwise evaluation of `underForcingOp`. -/
@[simp, grind =]
theorem underForcingOp_apply {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    underForcingOp B P S t Q = CFC.sqrt Q * (CFC.sqrt (qStarOp B P t Q) * S t +
      (S t)ᵀ * CFC.sqrt (qStarOp B P t Q)) * CFC.sqrt Q := by rfl

/-- The matrix `underForcingOp B P S t Q` is always symmetric. -/
theorem isSymm_underForcingOp {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : (underForcingOp B P S t Q).IsSymm := by
  rw [Matrix.IsSymm, underForcingOp_apply]
  simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose,
    (isSymm_sqrt _).eq, Matrix.mul_assoc]; rw [add_comm]

/-- Under-approximating final value problem (FVP)
(`eq: ellipsoidal approx: under approx BRS dynamics + terminal condition`,
`eq: ellipsoidal approx: under approx BRS Qu matrix`,
`eq: ellipsoidal approx: under approx BRS Q star matrix`, `text/LTV_reachability.tex:106-121`)
for a single ellipsoid trajectory `(q, Q)` parameterized by continuous orthogonal matrix function
`S`. -/
def IsUnderApproxFVP {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ)
    (x_e : EuclideanSpace ℝ (Fin n)) (X_e : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ContinuousOn S (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, S t ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
    ContinuousOn q (Icc 0 T) ∧ ContinuousOn Q (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, (Q t).PosDef) ∧
    q T = x_e ∧ Q T = X_e ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt q ((A t).toEuclideanLin (q t) + (B t).toEuclideanLin p) t) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt Q (A t * Q t + Q t * (A t)ᵀ - underForcingOp B P S t (Q t)) t)

/-- Definitional unfolding of `IsUnderApproxFVP`. -/
theorem isUnderApproxFVP_def {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ)
    (x_e : EuclideanSpace ℝ (Fin n)) (X_e : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsUnderApproxFVP A B p P x_e X_e T S q Q =
      (ContinuousOn S (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, S t ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
        ContinuousOn q (Icc 0 T) ∧ ContinuousOn Q (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, (Q t).PosDef) ∧
        q T = x_e ∧ Q T = X_e ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt q ((A t).toEuclideanLin (q t) + (B t).toEuclideanLin p) t) ∧
        (∀ t ∈ Ioo 0 T,
          HasDerivAt Q (A t * Q t + Q t * (A t)ᵀ - underForcingOp B P S t (Q t)) t)) := by rfl

/-- Equivalence characterization of `IsUnderApproxFVP`. -/
@[simp, grind =]
theorem isUnderApproxFVP_iff {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsUnderApproxFVP A B p P x_e X_e T S q Q ↔
      ContinuousOn S (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, S t ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
        ContinuousOn q (Icc 0 T) ∧ ContinuousOn Q (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, (Q t).PosDef) ∧
        q T = x_e ∧ Q T = X_e ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt q ((A t).toEuclideanLin (q t) + (B t).toEuclideanLin p) t) ∧
        (∀ t ∈ Ioo 0 T,
          HasDerivAt Q (A t * Q t + Q t * (A t)ᵀ - underForcingOp B P S t (Q t)) t) := by rfl

/-- **Assumption 3** (`assumption: ellipsoidal approx: S matrix choice for positive definiteness`,
`text/LTV_reachability.tex:122-124`): `S` is chosen so that a unique positive-definite solution
`(q, Q)` to the under-approximation FVP exists on `[0, T]`. -/
def HasUniqueUnderApproxFVPSol {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ)
    (x_e : EuclideanSpace ℝ (Fin n)) (X_e : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ q Q, IsUnderApproxFVP A B p P x_e X_e T S q Q ∧
    ∀ q' Q', IsUnderApproxFVP A B p P x_e X_e T S q' Q' → EqOn q' q (Icc 0 T) ∧ EqOn Q' Q (Icc 0 T)

/-- Definitional unfolding of `HasUniqueUnderApproxFVPSol`. -/
theorem hasUniqueUnderApproxFVPSol_def {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ)
    (x_e : EuclideanSpace ℝ (Fin n)) (X_e : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    HasUniqueUnderApproxFVPSol A B p P x_e X_e T S =
      (∃ q Q, IsUnderApproxFVP A B p P x_e X_e T S q Q ∧
        ∀ q' Q', IsUnderApproxFVP A B p P x_e X_e T S q' Q' →
          EqOn q' q (Icc 0 T) ∧ EqOn Q' Q (Icc 0 T)) := by rfl

/-- Equivalence characterization of `HasUniqueUnderApproxFVPSol`. -/
@[simp, grind =]
theorem hasUniqueUnderApproxFVPSol_iff {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    HasUniqueUnderApproxFVPSol A B p P x_e X_e T S ↔
      ∃ q Q, IsUnderApproxFVP A B p P x_e X_e T S q Q ∧
        ∀ q' Q', IsUnderApproxFVP A B p P x_e X_e T S q' Q' →
          EqOn q' q (Icc 0 T) ∧ EqOn Q' Q (Icc 0 T) := Iff.rfl

section CFCSqrtRegularity
open scoped Matrix.Norms.L2Operator

/-- Continuity of the matrix square root `t ↦ CFC.sqrt (M t)` on any set `s` where `M` is
continuous and pointwise positive semidefinite. -/
theorem continuousOn_cfcSqrt_of_posSemidef {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : Set ℝ} (hMc : ContinuousOn M s) (hMp : ∀ t ∈ s, (M t).PosSemidef) :
    ContinuousOn (fun t ↦ CFC.sqrt (M t)) s := by
  simp_rw [CFC.sqrt_eq_cfc]
  exact hMc.cfc_nnreal_of_mem_nhdsSet _ Filter.univ_mem (fun t ht ↦ (hMp t ht).nonneg)
    NNReal.continuous_sqrt.continuousOn

end CFCSqrtRegularity

section MatrixInvRegularity
open scoped Matrix.Norms.Operator

private noncomputable def toEuclideanCLM_op (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  { toLinearMap :=
      { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M
        map_add' := fun M N ↦ map_add (Matrix.toEuclideanCLM (𝕜 := ℝ)) M N
        map_smul' := fun c M ↦ map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) c M }
    cont := Matrix.continuous_toEuclideanCLM }

private lemma toEuclideanCLM_op_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : toEuclideanCLM_op n M v = M.toEuclideanLin v := by
  simp [toEuclideanCLM_op, Matrix.toEuclideanCLM_apply]

private lemma continuousOn_inv_of_isUnit {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : Set ℝ} (hMc : ContinuousOn M s) (hMu : ∀ t ∈ s, IsUnit (M t)) :
    ContinuousOn (fun t ↦ (M t)⁻¹) s :=
  (Matrix.contDiffOn_inv_isUnit (n := Fin n) (𝕜 := ℝ) (m := 1)).continuousOn.comp hMc hMu

private lemma contDiffOn_one_of_hasDerivAt_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} {a b : ℝ} (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Ioo a b)) : ContDiffOn ℝ 1 f (Ioo a b) := by
  change ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) f (Ioo a b)
  rw [contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  refine fun x hx ↦ ⟨Ioo a b, mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx),
    fun h ↦ by simp at h, fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' t),
    fun t ht ↦ (hf t ht).hasDerivWithinAt.hasFDerivWithinAt, (contDiffOn_zero.mpr
      (((ContinuousLinearMap.smulRightL ℝ ℝ F)
        (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn hf')).congr
      fun _ _ ↦ rfl⟩

private lemma contDiffOn_ellipsoidQuad_aux {n : ℕ}
    {q q' : ℝ → EuclideanSpace ℝ (Fin n)} {Q Q' : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hq_d : ∀ t ∈ Ioo 0 T, HasDerivAt q (q' t) t) (hq' : ContinuousOn q' (Ioo 0 T))
    (hQ_d : ∀ t ∈ Ioo 0 T, HasDerivAt Q (Q' t) t) (hQ' : ContinuousOn Q' (Ioo 0 T))
    (hQ_u : ∀ t ∈ Ioo 0 T, IsUnit (Q t)) :
    ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ ellipsoidQuad (q t) (Q t) x)
      (Ioo 0 T ×ˢ Set.univ) := by
  have hQinv_c1 : ContDiffOn ℝ 1 (fun t ↦ (Q t)⁻¹) (Ioo 0 T) :=
    (Matrix.contDiffOn_inv_isUnit (n := Fin n) (𝕜 := ℝ) (m := 1)).comp
      (contDiffOn_one_of_hasDerivAt_Ioo hQ_d hQ') hQ_u
  let dom : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Ioo 0 T ×ˢ Set.univ
  have hM_c1 := (toEuclideanCLM_op n).contDiff.comp_contDiffOn
    (hQinv_c1.comp (contDiff_fst.contDiffOn (s := dom)) fun p (hp : p ∈ dom) ↦ hp.1)
  have hv_c1 : ContDiffOn ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ p.2 - q p.1) dom :=
    contDiff_snd.contDiffOn.sub
      ((contDiffOn_one_of_hasDerivAt_Ioo hq_d hq').comp (contDiff_fst.contDiffOn (s := dom))
        fun p (hp : p ∈ dom) ↦ hp.1)
  rw [show Function.uncurry (fun t x ↦ ellipsoidQuad (q t) (Q t) x) = fun p ↦
      ⟪p.2 - q p.1, toEuclideanCLM_op n (Q p.1)⁻¹ (p.2 - q p.1)⟫_ℝ - 1 from
    funext fun ⟨t, x⟩ ↦ by simp [ellipsoidQuad_apply, toEuclideanCLM_op_apply]]
  exact (hv_c1.inner ℝ (hM_c1.clm_apply hv_c1)).sub contDiffOn_const

end MatrixInvRegularity

/-- Joint continuity on `[0, T] × Set.univ` of the time-varying ellipsoidal quadratic function
associated to any `IsUnderApproxFVP` solution. -/
theorem continuousOn_ellipsoidQuad_of_isUnderApproxFVP {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hFVP : IsUnderApproxFVP A B p P x_e X_e T S q Q) :
    ContinuousOn (Function.uncurry fun t x ↦ ellipsoidQuad (q t) (Q t) x)
      (Icc 0 T ×ˢ Set.univ) := by
  let dom : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc 0 T ×ˢ Set.univ
  have hQinv := continuousOn_inv_of_isUnit hFVP.2.2.2.1 fun t ht ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr (hFVP.2.2.2.2.1 t ht).det_pos.ne'.isUnit
  have hv := continuous_snd.continuousOn.sub
    (hFVP.2.2.1.comp (continuous_fst.continuousOn (s := dom)) fun r (hr : r ∈ dom) ↦ hr.1)
  have hM := Matrix.continuous_toEuclideanCLM.comp_continuousOn
    (hQinv.comp (continuous_fst.continuousOn (s := dom)) fun r (hr : r ∈ dom) ↦ hr.1)
  rw [show Function.uncurry (fun t x ↦ ellipsoidQuad (q t) (Q t) x) = fun r ↦
      ⟪r.2 - q r.1, (Matrix.toEuclideanCLM (𝕜 := ℝ) ((Q r.1)⁻¹)) (r.2 - q r.1)⟫_ℝ - 1 from
    funext fun ⟨t, x⟩ ↦ by simp [ellipsoidQuad_apply, Matrix.toEuclideanCLM_apply]]
  exact (hv.inner (isBoundedBilinearMap_apply.continuous.comp_continuousOn
    (hM.prodMk hv))).sub continuousOn_const

private lemma continuousOn_fvpDeriv_q {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (p : EuclideanSpace ℝ (Fin m)) {q : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hq : ContinuousOn q (Icc 0 T)) :
    ContinuousOn (fun t ↦ (A t).toEuclideanLin (q t) + (B t).toEuclideanLin p) (Icc 0 T) :=
  (continuousOn_toEuclideanLin_apply hA hq).add
    (continuousOn_toEuclideanLin_apply hB (continuousOn_const (c := p)))

private lemma continuousOn_matrix_mul {a b c : ℕ}
    {f : ℝ → Matrix (Fin a) (Fin b) ℝ} {g : ℝ → Matrix (Fin b) (Fin c) ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ f t * g t) s :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hf.prodMk hg)

private lemma continuousOn_fvpDeriv_Q {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosSemidef)
    {S Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ} (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) (hS : ContinuousOn S (Icc 0 T))
    (hQ : ContinuousOn Q (Icc 0 T)) (hQ_pos : ∀ t ∈ Icc 0 T, (Q t).PosDef) :
    ContinuousOn (fun t ↦ A t * Q t + Q t * (A t)ᵀ - underForcingOp B P S t (Q t))
      (Icc 0 T) := by
  have hQsqrt := continuousOn_cfcSqrt_of_posSemidef hQ fun t ht ↦ (hQ_pos t ht).posSemidef
  have hQinvSqrt := continuousOn_inv_of_isUnit hQsqrt fun t ht ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr (posDef_sqrt (hQ_pos t ht)).det_pos.ne'.isUnit
  have hBT : ContinuousOn (fun t ↦ (B t)ᵀ) (Icc 0 T) :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin m) ℝ ℝ).toLinearMap.continuous_of_finiteDimensional
      |>.comp_continuousOn hB
  let cm {a b c : ℕ} := @continuousOn_matrix_mul a b c
  have hQstar : ContinuousOn (fun t ↦ qStarOp B P t (Q t)) (Icc 0 T) := by
    simp_rw [qStarOp_apply]
    exact cm (cm (cm (cm hQinvSqrt hB) continuousOn_const) hBT) hQinvSqrt
  have hQstarSqrt := continuousOn_cfcSqrt_of_posSemidef hQstar
    fun t _ ↦ posSemidef_qStarOp B hP t (Q t)
  have hR : ContinuousOn (fun t ↦ underForcingOp B P S t (Q t)) (Icc 0 T) := by
    simp_rw [underForcingOp_apply]
    exact cm (cm hQsqrt ((cm hQstarSqrt hS).add
      (cm ((continuous_matrix_transpose n).comp_continuousOn hS) hQstarSqrt))) hQsqrt
  exact ((cm hA hQ).add (cm hQ ((continuous_matrix_transpose n).comp_continuousOn hA))).sub hR

/-- Continuous differentiability (`ContDiffOn ℝ 1`) on `(0, T) × Set.univ` of the time-varying
ellipsoidal quadratic function associated to any `IsUnderApproxFVP` solution. -/
theorem contDiffOn_ellipsoidQuad_of_isUnderApproxFVP {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosSemidef)
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hFVP : IsUnderApproxFVP A B p P x_e X_e T S q Q) :
    ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ ellipsoidQuad (q t) (Q t) x)
      (Ioo 0 T ×ˢ Set.univ) :=
  contDiffOn_ellipsoidQuad_aux hFVP.2.2.2.2.2.2.2.1
    ((continuousOn_fvpDeriv_q p hA hB hFVP.2.2.1).mono Ioo_subset_Icc_self)
    hFVP.2.2.2.2.2.2.2.2 ((continuousOn_fvpDeriv_Q hP hA hB hFVP.1 hFVP.2.2.2.1
      hFVP.2.2.2.2.1).mono Ioo_subset_Icc_self) fun t ht ↦ (Matrix.isUnit_iff_isUnit_det _).mpr
        (hFVP.2.2.2.2.1 t (Ioo_subset_Icc_self ht)).det_pos.ne'.isUnit

end UnderApproxFVP

/-! ### 3. Under-Approximation of Backwards Reachable Sets (Theorem 5) -/

section UnderApproxBRS

private lemma hasGradientAt_ellipsoidQuad {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (ellipsoidQuad q Q) ((2 : ℝ) • Q⁻¹.toEuclideanLin (x - q)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L := (Q⁻¹.toEuclideanLin).toContinuousLinearMap
  have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const q
  refine (((h1.inner ℝ (L.hasFDerivAt.comp x h1)).sub_const 1).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by simp [ellipsoidQuad_apply, L])).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    L, LinearMap.coe_toContinuousLinearMap', Function.comp_def, id_eq]
  rw [inner_toEuclideanLin_eq_transpose, (isSymm_inv_of_posDef hQ).eq,
    real_inner_smul_left, real_inner_comm v]; ring

section InvTimeDeriv
open scoped Matrix.Norms.Operator

private lemma hasDerivAt_inv_of_posDef {n : ℕ}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {Q' : Matrix (Fin n) (Fin n) ℝ}
    {s : ℝ} (hQ_d : HasDerivAt Q Q' s) (hQ_pos : (Q s).PosDef) :
    HasDerivAt (fun τ ↦ (Q τ)⁻¹) (-((Q s)⁻¹ * Q' * (Q s)⁻¹)) s :=
  ((Matrix.hasFDerivAt_inv_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr hQ_pos.det_pos.ne'.isUnit)).comp_hasDerivAt s
      hQ_d).congr_deriv (by simp [ContinuousLinearMap.mulLeftRight_apply])

private lemma hasDerivAt_ellipsoidQuad_time {n : ℕ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {q' : EuclideanSpace ℝ (Fin n)}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {Q' : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hq_d : HasDerivAt q q' s) (hQ_d : HasDerivAt Q Q' s) (hQ_pos : (Q s).PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun τ ↦ ellipsoidQuad (q τ) (Q τ) x)
      (-2 * ⟪x - q s, (Q s)⁻¹.toEuclideanLin q'⟫_ℝ -
        ⟪x - q s, ((Q s)⁻¹ * Q' * (Q s)⁻¹).toEuclideanLin (x - q s)⟫_ℝ) s := by
  have hv : HasDerivAt (fun τ ↦ x - q τ) (-q') s :=
    (((hasDerivAt_const s x).sub hq_d).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (zero_sub q')
  have hL : HasDerivAt (fun τ ↦ toEuclideanCLM_op n (Q τ)⁻¹)
      (toEuclideanCLM_op n (-((Q s)⁻¹ * Q' * (Q s)⁻¹))) s :=
    (toEuclideanCLM_op n).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_inv_of_posDef hQ_d hQ_pos)
  refine (((hv.inner ℝ (hL.clm_apply hv)).sub_const 1).congr_of_eventuallyEq (Eventually.of_forall
    fun τ ↦ by simp [ellipsoidQuad_apply, toEuclideanCLM_op_apply])).congr_deriv ?_
  simp_rw [toEuclideanCLM_op_apply]
  rw [show ⟪-q', (Q s)⁻¹.toEuclideanLin (x - q s)⟫_ℝ = ⟪x - q s, (Q s)⁻¹.toEuclideanLin (-q')⟫_ℝ
    by rw [inner_toEuclideanLin_eq_transpose, (isSymm_inv_of_posDef hQ_pos).eq, real_inner_comm]]
  simp only [map_neg, LinearMap.neg_apply, inner_add_right, inner_neg_right]; ring

private lemma ac_of_hasDerivAt_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f f' : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_d : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hf'_cont : ContinuousOn f' (Icc a b)) : AbsolutelyContinuousOnInterval f a b := by
  refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
    hf'_cont.integrableOn_Icc).mpr fun r hr ↦ ?_).1
  rcases hr.1.eq_or_lt with rfl | har; · simp
  have ha : Tendsto f (nhdsWithin a (Ioi a)) (𝓝 (f a)) :=
    (hf_cont a ⟨le_rfl, hab⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr (mem_of_superset
      (inter_mem_nhdsWithin (Ioi a) (Iio_mem_nhds har)) fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans hr.2⟩))
  have hb : Tendsto f (nhdsWithin r (Iio r)) (𝓝 (f r)) := (hf_cont r hr).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (inter_mem_nhdsWithin (Iio r) (Ioi_mem_nhds har))
      fun _ hx ↦ ⟨hx.2.le, hx.1.le.trans hr.2⟩))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto har
    (fun x hx ↦ hf_d x ⟨hx.1, hx.2.trans_le hr.2⟩)
    ((hf'_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc har.le) ha hb,
    add_sub_cancel]

private lemma ac_ellipsoidQuad_along_traj {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {x_star : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) (hP : P.PosSemidef)
    (hFVP : IsUnderApproxFVP A B p P x_e X_e T S q Q)
    (hx_ac : AbsolutelyContinuousOnInterval x_star t T) :
    AbsolutelyContinuousOnInterval (fun s ↦ ellipsoidQuad (q s) (Q s) (x_star s)) t T := by
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht0
  have hq_ac := ac_of_hasDerivAt_Ioo htT (hFVP.2.2.1.mono hsub)
    (fun s hs ↦ hFVP.2.2.2.2.2.2.2.1 s ⟨ht0.trans_lt hs.1, hs.2⟩)
    ((continuousOn_fvpDeriv_q p hA hB hFVP.2.2.1).mono hsub)
  have hQ_ac := ac_of_hasDerivAt_Ioo htT (hFVP.2.2.2.1.mono hsub)
    (fun s hs ↦ hFVP.2.2.2.2.2.2.2.2 s ⟨ht0.trans_lt hs.1, hs.2⟩)
    ((continuousOn_fvpDeriv_Q hP hA hB hFVP.1 hFVP.2.2.2.1 hFVP.2.2.2.2.1).mono hsub)
  have hQinv_ac : AbsolutelyContinuousOnInterval (fun s ↦ (Q s)⁻¹) t T := by
    refine hQ_ac.comp_of_contDiffAt fun M hM ↦ ?_
    rw [uIcc_of_le htT] at hM; rcases hM with ⟨s, hs, rfl⟩
    exact Matrix.contDiffAt_inv_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (hFVP.2.2.2.2.1 s (hsub hs)).det_pos.ne'.isUnit)
  have hφ_c1 : ContDiff ℝ 1 (fun r : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      ⟪r.1, toEuclideanCLM_op n r.2 r.1⟫_ℝ - 1) := (contDiff_fst.inner ℝ
    (((toEuclideanCLM_op n).contDiff.comp contDiff_snd).clm_apply contDiff_fst)).sub contDiff_const
  exact (((hx_ac.sub hq_ac).prodMk hQinv_ac).comp_of_contDiffAt fun _ _ ↦
    hφ_c1.contDiffAt).congr fun s _ ↦ by simp [toEuclideanCLM_op_apply, ellipsoidQuad_apply]

end InvTimeDeriv

private lemma integrableOn_clm_admissible {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef)
    {L : ℝ → (EuclideanSpace ℝ (Fin m) →L[ℝ] F)} {u : ℝ → EuclideanSpace ℝ (Fin m)} {t T : ℝ}
    (hL : ContinuousOn L (Icc t T))
    (hu : Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) t T u) :
    IntegrableOn (fun s ↦ L s (u s)) (Icc t T) := by
  obtain ⟨C_L, hC_L⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨M_u, hM_u⟩ := (isCompact_ellipsoidSet p hP).isBounded.exists_norm_le
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max C_L 0 * max M_u 0)).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hL.aestronglyMeasurable measurableSet_Icc).prodMk hu.aestronglyMeasurable)) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun s hs ↦ (ContinuousLinearMap.le_opNorm (L s) (u s)).trans
    (mul_le_mul ((hC_L s hs).trans (le_max_left _ _))
      ((hM_u (u s) (hu.mem_of_mem_Icc hs)).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _))

private lemma mayerHamiltonian_ltvField_ellipsoid {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef)
    (s : ℝ) (x g : EuclideanSpace ℝ (Fin n)) :
    Dynamics.mayerHamiltonian (ltvField A B) (ellipsoidSet p P) s x g =
      ⟪-g, (A s).toEuclideanLin x⟫_ℝ + ⟪-((B s)ᵀ.toEuclideanLin g), p⟫_ℝ +
        √⟪(B s)ᵀ.toEuclideanLin g, P.toEuclideanLin ((B s)ᵀ.toEuclideanLin g)⟫_ℝ := by
  let l := (B s)ᵀ.toEuclideanLin g; let u_max := ellipsoidMaximizer p P l
  have hval : ∀ u, ⟪-g, ltvField A B s x u⟫_ℝ = ⟪-g, (A s).toEuclideanLin x⟫_ℝ + ⟪-l, u⟫_ℝ :=
    fun u ↦ by
      rw [ltvField_apply, inner_add_right]; congr 1
      rw [inner_neg_left, inner_toEuclideanLin_eq_transpose, ← inner_neg_left]
  rw [Dynamics.mayerHamiltonian_apply]; apply IsGreatest.csSup_eq
  refine ⟨⟨u_max, ellipsoidMaximizer_mem_ellipsoidSet p hP l, ?_⟩, ?_⟩
  · dsimp only; rw [hval u_max, inner_neg_ellipsoidMaximizer_eq_sqrt p hP l, add_assoc]
  · rintro _ ⟨u, hu, rfl⟩; dsimp only
    have hle := inner_neg_le_ellipsoidMaximizer p hP l hu
    rw [inner_neg_ellipsoidMaximizer_eq_sqrt p hP l] at hle; rw [hval u]; linarith

private lemma inner_inv_left {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪Q⁻¹.toEuclideanLin v, w⟫_ℝ = ⟪v, Q⁻¹.toEuclideanLin w⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_eq_transpose, (isSymm_inv_of_posDef hQ).eq,
    real_inner_comm]

private lemma inner_sqrt_symm_eq {n : ℕ} (Q S : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪w, (CFC.sqrt Q * S + Sᵀ * CFC.sqrt Q).toEuclideanLin w⟫_ℝ =
      2 * ⟪(CFC.sqrt Q).toEuclideanLin w, S.toEuclideanLin w⟫_ℝ := by
  rw [map_add, LinearMap.add_apply, inner_add_right, toEuclideanLin_mul, toEuclideanLin_mul,
    inner_toEuclideanLin_eq_transpose (CFC.sqrt Q), (isSymm_sqrt Q).eq,
    inner_toEuclideanLin_eq_transpose Sᵀ, Matrix.transpose_transpose, real_inner_comm]; ring

private lemma hjbResidual_ellipsoidQuad_of_isUnderApproxFVP {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef)
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hFVP : IsUnderApproxFVP A B p P x_e X_e T S q Q)
    {s : ℝ} (hs : s ∈ Ioo 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    let w_hat := ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x - q s)
    let Qstar := qStarOp B P s (Q s)
    Dynamics.hjbResidual (Dynamics.mayerHamiltonian (ltvField A B) (ellipsoidSet p P))
        (fun τ y ↦ ellipsoidQuad (q τ) (Q τ) y) s x =
      2 * ‖(CFC.sqrt Qstar).toEuclideanLin w_hat‖ -
        ⟪w_hat, (CFC.sqrt Qstar * S s + (S s)ᵀ * CFC.sqrt Qstar).toEuclideanLin w_hat⟫_ℝ := by
  intro w_hat Qstar
  have hQs := hFVP.2.2.2.2.1 s (Ioo_subset_Icc_self hs)
  rw [Dynamics.hjbResidual_apply,
    (hasDerivAt_ellipsoidQuad_time (hFVP.2.2.2.2.2.2.2.1 s hs)
      (hFVP.2.2.2.2.2.2.2.2 s hs) hQs x).deriv,
    (hasGradientAt_ellipsoidQuad (q s) hQs x).gradient,
    mayerHamiltonian_ltvField_ellipsoid A B p hP s x ((2 : ℝ) • (Q s)⁻¹.toEuclideanLin (x - q s))]
  set z := (Q s)⁻¹.toEuclideanLin (x - q s); set l := (B s)ᵀ.toEuclideanLin z
  have hB2z : (B s)ᵀ.toEuclideanLin ((2 : ℝ) • z) = (2 : ℝ) • l := map_smul _ _ _
  have hQi_eq : (Q s)⁻¹ = (CFC.sqrt (Q s))⁻¹ * (CFC.sqrt (Q s))⁻¹ := by
    rw [hQs.posSemidef.inv_sqrt, sqrt_mul_sqrt_of_posDef hQs.inv]
  have hsqrt_l : √⟪(2 : ℝ) • l, P.toEuclideanLin ((2 : ℝ) • l)⟫_ℝ =
      2 * ‖(CFC.sqrt Qstar).toEuclideanLin w_hat‖ := by
    have hzw : z = ((CFC.sqrt (Q s))⁻¹).toEuclideanLin w_hat := by
      dsimp only [z, w_hat]; rw [← toEuclideanLin_mul, ← hQi_eq]
    have hl_w : l = ((CFC.sqrt (Q s))⁻¹ * B s)ᵀ.toEuclideanLin w_hat := by
      dsimp only [l]; rw [hzw, Matrix.transpose_mul, (isSymm_inv_sqrt hQs).eq, toEuclideanLin_mul]
    have hl_eq : ⟪l, P.toEuclideanLin l⟫_ℝ = ‖(CFC.sqrt Qstar).toEuclideanLin w_hat‖ ^ 2 := by
      rw [hl_w, ← inner_toEuclideanLin_eq_transpose, ← toEuclideanLin_mul, ← toEuclideanLin_mul,
        Matrix.transpose_mul, (isSymm_inv_sqrt hQs).eq]
      rw [show (CFC.sqrt (Q s))⁻¹ * B s * P * ((B s)ᵀ * (CFC.sqrt (Q s))⁻¹) = Qstar by
          dsimp only [Qstar]; rw [qStarOp_apply]; simp only [Matrix.mul_assoc],
        inner_toEuclideanLin_eq_norm_sqrt_sq (posSemidef_qStarOp B hP.posSemidef s (Q s))]
    rw [map_smul, real_inner_smul_left, inner_smul_right, hl_eq,
      show (2 : ℝ) * (2 * ‖(CFC.sqrt Qstar).toEuclideanLin w_hat‖ ^ 2) =
        (2 * ‖(CFC.sqrt Qstar).toEuclideanLin w_hat‖) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hquad_R : ⟪x - q s, ((Q s)⁻¹ * (A s * Q s + Q s * (A s)ᵀ - underForcingOp B P S s (Q s)) *
      (Q s)⁻¹).toEuclideanLin (x - q s)⟫_ℝ =
      2 * ⟪x - q s, ((Q s)⁻¹ * A s).toEuclideanLin (x - q s)⟫_ℝ -
        ⟪w_hat, (CFC.sqrt Qstar * S s + (S s)ᵀ * CFC.sqrt Qstar).toEuclideanLin w_hat⟫_ℝ := by
    have hmat_split : (Q s)⁻¹ * (A s * Q s + Q s * (A s)ᵀ - underForcingOp B P S s (Q s)) *
        (Q s)⁻¹ = (Q s)⁻¹ * A s + (A s)ᵀ * (Q s)⁻¹ -
          (Q s)⁻¹ * underForcingOp B P S s (Q s) * (Q s)⁻¹ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv _ hQs.det_pos.ne'.isUnit, Matrix.mul_one,
        ← Matrix.mul_assoc (Q s)⁻¹ (Q s), Matrix.nonsing_inv_mul _ hQs.det_pos.ne'.isUnit,
        Matrix.one_mul]
    have hsym_A : ⟪x - q s, ((A s)ᵀ * (Q s)⁻¹).toEuclideanLin (x - q s)⟫_ℝ =
        ⟪x - q s, ((Q s)⁻¹ * A s).toEuclideanLin (x - q s)⟫_ℝ := by
      rw [toEuclideanLin_mul, inner_toEuclideanLin_eq_transpose, Matrix.transpose_transpose,
        real_inner_comm, inner_inv_left hQs, ← toEuclideanLin_mul]
    have hQ_inv_sqrt : (Q s)⁻¹ * underForcingOp B P S s (Q s) * (Q s)⁻¹ =
        (CFC.sqrt (Q s))⁻¹ * (CFC.sqrt Qstar * S s + (S s)ᵀ * CFC.sqrt Qstar) *
          (CFC.sqrt (Q s))⁻¹ := by
      rw [underForcingOp_apply, hQi_eq]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt (Q s)) (CFC.sqrt (Q s))⁻¹,
        Matrix.mul_nonsing_inv _ (posDef_sqrt hQs).det_pos.ne'.isUnit, Matrix.one_mul,
        ← Matrix.mul_assoc (CFC.sqrt (Q s))⁻¹ (CFC.sqrt (Q s)),
        Matrix.nonsing_inv_mul _ (posDef_sqrt hQs).det_pos.ne'.isUnit, Matrix.one_mul,
        ← Matrix.mul_assoc]
    have hR_w : ⟪x - q s, ((Q s)⁻¹ * underForcingOp B P S s (Q s) * (Q s)⁻¹).toEuclideanLin
        (x - q s)⟫_ℝ =
        ⟪w_hat, (CFC.sqrt Qstar * S s + (S s)ᵀ * CFC.sqrt Qstar).toEuclideanLin w_hat⟫_ℝ := by
      rw [hQ_inv_sqrt, toEuclideanLin_mul, toEuclideanLin_mul, inner_toEuclideanLin_eq_transpose,
        (isSymm_inv_sqrt hQs).eq]
    rw [hmat_split, map_sub Matrix.toEuclideanLin, map_add Matrix.toEuclideanLin,
      LinearMap.sub_apply, LinearMap.add_apply, inner_sub_right, inner_add_right, hsym_A, hR_w]
    ring
  have hx_split : (A s).toEuclideanLin x = (A s).toEuclideanLin (x - q s) +
      (A s).toEuclideanLin (q s) := by rw [← map_add, sub_add_cancel]
  have ha1 : ⟪z, (A s).toEuclideanLin (x - q s)⟫_ℝ =
      ⟪x - q s, ((Q s)⁻¹ * A s).toEuclideanLin (x - q s)⟫_ℝ := by
    dsimp only [z]; rw [inner_inv_left hQs, ← toEuclideanLin_mul]
  rw [hB2z, hsqrt_l, inner_neg_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
    hx_split, inner_add_right, ha1, inner_inv_left hQs (x - q s) ((A s).toEuclideanLin (q s)),
    show ⟪l, p⟫_ℝ = ⟪x - q s, (Q s)⁻¹.toEuclideanLin ((B s).toEuclideanLin p)⟫_ℝ by
      dsimp only [l, z]; rw [← inner_toEuclideanLin_eq_transpose, inner_inv_left hQs],
    map_add, inner_add_right, hquad_R]; ring

/-- **Theorem 5(a)** (`theorem: ellipsoidal approx: under-approx BRS`, assertion (a)): for any
finite family `(S i, q i, Q i)` (`i : Fin n_q`, `[NeZero n_q]`) solving the under-approximation FVP
on `[0, T]`, the union `⋃ i, ellipsoidSet (q i t) (Q i t)` is an under-approximation of the
backward reachable set `Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
(ellipsoidSet x_e X_e)` for every `t ∈ [0, T]`. -/
theorem underApprox_brs_ltv {n m n_q : ℕ} [NeZero n_q]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} (hT : 0 < T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hXe : X_e.PosDef)
    {S : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n)} {Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hFVP : ∀ i : Fin n_q, IsUnderApproxFVP A B p P x_e X_e T (S i) (q i) (Q i)) :
    ∀ t ∈ Icc 0 T, (⋃ i : Fin n_q, ellipsoidSet (q i t) (Q i t)) ⊆
      Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
        (ellipsoidSet x_e X_e) := by
  obtain ⟨Lf, hflow⟩ := isControlFlowFieldOn_ltvField p P hT.le hA hB
  let v_bar := underApproxEllipsoidVal q Q
  have hv_cont : ContinuousOn (Function.uncurry v_bar) (Icc 0 T ×ˢ Set.univ) := by
    rw [show Function.uncurry v_bar = fun r : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ⨅ i : Fin n_q, Function.uncurry (fun τ y ↦ ellipsoidQuad (q i τ) (Q i τ) y) r from
      funext fun ⟨t, x⟩ ↦ underApproxEllipsoidVal_apply q Q t x]
    exact continuousOn_iInf_fin fun i ↦ continuousOn_ellipsoidQuad_of_isUnderApproxFVP (hFVP i)
  have hv_super : Dynamics.IsBackwardHJBViscositySupersolOn
      (Dynamics.mayerHamiltonian (ltvField A B) (ellipsoidSet p P))
      {r ∈ Ioo 0 T ×ˢ Set.univ | v_bar r.1 r.2 < 0} v_bar := by
    rw [show v_bar = fun t x ↦ ⨅ i : Fin n_q, ellipsoidQuad (q i t) (Q i t) x from
      underApproxEllipsoidVal_def q Q]
    refine isBackwardHJBViscositySupersolOn_iInf _
      (fun i ↦ contDiffOn_ellipsoidQuad_of_isUnderApproxFVP hP.posSemidef hA hB (hFVP i))
      fun i r hr hlt ↦ ?_
    rw [hjbResidual_ellipsoidQuad_of_isUnderApproxFVP hP (hFVP i) hr.1 r.2]
    have hQs := (hFVP i).2.2.2.2.1 r.1 (Ioo_subset_Icc_self hr.1)
    have hw : ‖((CFC.sqrt (Q i r.1))⁻¹).toEuclideanLin (r.2 - q i r.1)‖ ≤ 1 := by
      rw [ellipsoidQuad_apply, inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq hQs, sub_lt_zero] at hlt
      nlinarith [norm_nonneg (((CFC.sqrt (Q i r.1))⁻¹).toEuclideanLin (r.2 - q i r.1))]
    linarith [half_inner_sqrt_orthog_le_norm (posSemidef_qStarOp B hP.posSemidef r.1 (Q i r.1))
      ((hFVP i).2.1 r.1 (Ioo_subset_Icc_self hr.1)) hw]
  have hv_term : ∀ x : EuclideanSpace ℝ (Fin n), v_bar T x = ellipsoidQuad x_e X_e x := fun x ↦ by
    dsimp only [v_bar]; rw [underApproxEllipsoidVal_apply,
      show (fun i : Fin n_q ↦ ellipsoidQuad (q i T) (Q i T) x) = fun _ ↦ ellipsoidQuad x_e X_e x
        from funext fun i ↦ by rw [(hFVP i).2.2.2.2.2.1, (hFVP i).2.2.2.2.2.2.1], ciInf_const]
  have hvZ : ∀ t ∈ Icc 0 T, IsClassZ (v_bar t) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with htT | _
    · rw [htT, show v_bar T = ellipsoidQuad x_e X_e from funext hv_term]
      exact isClassZ_ellipsoidQuad x_e hXe
    · exact isClassZ_underApproxEllipsoidVal q Q t fun i ↦ (hFVP i).2.2.2.2.1 t ht
  have hsub := underApprox_brs_subset hflow (isCompact_ellipsoidSet p hP)
    (nonempty_ellipsoidSet p P) (hasConvexVelocitySetOn_ltvField A B p hP T)
    (isClosed_ellipsoidSet x_e X_e) hv_cont hv_super hv_term hvZ
    fun _ hx ↦ not_le.mp fun hle ↦ hx (mem_ellipsoidSet_iff_ellipsoidQuad_nonpos.mpr hle)
  intro t ht; rw [iUnion_ellipsoidSet_eq_sublevel]; exact hsub t ht

/-- Wrapper for **Theorem 5(a)** under **Assumption 3** (`HasUniqueUnderApproxFVPSol`). -/
theorem underApprox_brs_ltv_of_assumption3 {n m n_q : ℕ} [NeZero n_q]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} (hT : 0 < T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hXe : X_e.PosDef) {S : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hAssump : ∀ i : Fin n_q, HasUniqueUnderApproxFVPSol A B p P x_e X_e T (S i)) :
    ∃ (q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n))
      (Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ i : Fin n_q, IsUnderApproxFVP A B p P x_e X_e T (S i) (q i) (Q i)) ∧
      ∀ t ∈ Icc 0 T, (⋃ i : Fin n_q, ellipsoidSet (q i t) (Q i t)) ⊆
        Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
          (ellipsoidSet x_e X_e) := by
  choose q Q hFVP _ using hAssump; exact ⟨q, Q, hFVP, underApprox_brs_ltv hT hA hB hP hXe hFVP⟩

/-- **Theorem 5(b)** (`theorem: ellipsoidal approx: under-approx BRS`, assertion (b)): if `(q, Q)`
solves the under-approximation FVP with orthogonal matrix function `S` satisfying the alignment
condition (`eq: ellipsoidal approx: under approx BRS orthogonal matrix`,
`text/LTV_reachability.tex:128-131`) along an LTV trajectory `(x_star, u_star)` on `[t, T]`
ending in `ellipsoidSet x_e X_e`, then `x_star t ∈ ellipsoidSet (q t) (Q t)`. -/
theorem mem_ellipsoidSet_underApprox_of_orthog_align {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {t : ℝ} (ht : t ∈ Icc 0 T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hFVP : IsUnderApproxFVP A B p P x_e X_e T S q Q)
    {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_adm : Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) t T u_star)
    {x_star : ℝ → EuclideanSpace ℝ (Fin n)} (hx_ac : AbsolutelyContinuousOnInterval x_star t T)
    (hx_deriv : ∀ᵐ s ∂volume.restrict (Icc t T),
      HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s)
    (hxT : x_star T ∈ ellipsoidSet x_e X_e)
    (halign : ∀ s ∈ Icc t T,
      let w_hat := ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      let q_w := (CFC.sqrt (qStarOp B P s (Q s))).toEuclideanLin w_hat
      q_w ≠ 0 → (‖w_hat‖)⁻¹ • (S s).toEuclideanLin w_hat = (‖q_w‖)⁻¹ • q_w) :
    x_star t ∈ ellipsoidSet (q t) (Q t) := by
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · rwa [hFVP.2.2.2.2.2.1, hFVP.2.2.2.2.2.2.1]
  obtain ⟨Lf, hflow⟩ := isControlFlowFieldOn_ltvField p P (ht.1.trans htT.le) hA hB
  rw [mem_ellipsoidSet_iff_ellipsoidQuad_nonpos]; by_contra hpos; push Not at hpos
  let e : ℝ → ℝ := fun s ↦ ellipsoidQuad (q s) (Q s) (x_star s)
  have hx_cont : ContinuousOn x_star (Icc t T) := by
    simpa only [uIcc_of_le htT.le] using hx_ac.continuousOn'
  have he_cont : ContinuousOn e (Icc t T) :=
    (continuousOn_ellipsoidQuad_of_isUnderApproxFVP hFVP).comp (continuousOn_id.prodMk hx_cont)
      fun s hs ↦ ⟨Icc_subset_Icc_left ht.1 hs, mem_univ _⟩
  let K : Set ℝ := {s ∈ Icc t T | e s ≤ 0}
  have hKT : T ∈ K := ⟨right_mem_Icc.mpr htT.le, by
    change ellipsoidQuad (q T) (Q T) (x_star T) ≤ 0
    rwa [hFVP.2.2.2.2.2.1, hFVP.2.2.2.2.2.2.1, ← mem_ellipsoidSet_iff_ellipsoidQuad_nonpos]⟩
  have hK_bdd : BddBelow K := ⟨t, fun _ hs ↦ hs.1.1⟩
  let s₂ : ℝ := sInf K
  have hs₂_mem : s₂ ∈ K :=
    (he_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem ⟨T, hKT⟩ hK_bdd
  have hs₂_lt : t < s₂ :=
    lt_of_le_of_ne hs₂_mem.1.1 fun hteq ↦ absurd hpos (not_lt.mpr (hteq ▸ hs₂_mem.2))
  have he_ac_s₂ : AbsolutelyContinuousOnInterval e t s₂ :=
    (ac_ellipsoidQuad_along_traj ht.1 htT.le hA hB hP.posSemidef hFVP hx_ac).mono
      (by rw [uIcc_of_le hs₂_lt.le, uIcc_of_le htT.le]; exact Icc_subset_Icc_right hs₂_mem.1.2)
  have hsub_0T : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
  let q' := fun s ↦ (A s).toEuclideanLin (q s) + (B s).toEuclideanLin p
  let Q' := fun s ↦ A s * Q s + Q s * (A s)ᵀ - underForcingOp B P S s (Q s)
  let g : ℝ → ℝ := fun s ↦
    -2 * ⟪x_star s - q s, (Q s)⁻¹.toEuclideanLin (q' s)⟫_ℝ -
      ⟪x_star s - q s, ((Q s)⁻¹ * Q' s * (Q s)⁻¹).toEuclideanLin (x_star s - q s)⟫_ℝ +
      ⟪(2 : ℝ) • (Q s)⁻¹.toEuclideanLin (x_star s - q s), ltvField A B s (x_star s) (u_star s)⟫_ℝ
  have hg_int_s₂ : IntegrableOn g (Icc t s₂) := by
    have hQinv_tT := (continuousOn_inv_of_isUnit hFVP.2.2.2.1 fun s hs ↦
      (Matrix.isUnit_iff_isUnit_det _).mpr (hFVP.2.2.2.2.1 s hs).det_pos.ne'.isUnit).mono hsub_0T
    have hdiff_cont := hx_cont.sub (hFVP.2.2.1.mono hsub_0T)
    have hz_cont := (continuousOn_toEuclideanLin_apply hQinv_tT hdiff_cont).const_smul (2 : ℝ)
    have hg₁_cont := ((continuousOn_const (c := (-2 : ℝ)).mul (hdiff_cont.inner
      (continuousOn_toEuclideanLin_apply hQinv_tT
        ((continuousOn_fvpDeriv_q p hA hB hFVP.2.2.1).mono hsub_0T)))).sub
      (hdiff_cont.inner (continuousOn_toEuclideanLin_apply (continuousOn_matrix_mul
        (continuousOn_matrix_mul hQinv_tT ((continuousOn_fvpDeriv_Q hP.posSemidef hA hB
          hFVP.1 hFVP.2.2.2.1 hFVP.2.2.2.2.1).mono hsub_0T)) hQinv_tT) hdiff_cont))).add
      (hz_cont.inner (continuousOn_toEuclideanLin_apply (hA.mono hsub_0T) hx_cont))
    let transL := (Matrix.transposeLinearEquiv (Fin n) (Fin m) ℝ ℝ).toLinearMap
    let L_vec := fun s ↦ (B s)ᵀ.toEuclideanLin ((2 : ℝ) • (Q s)⁻¹.toEuclideanLin (x_star s - q s))
    have hL_cont : ContinuousOn L_vec (Icc t T) := continuousOn_toEuclideanLin_apply
      (transL.continuous_of_finiteDimensional.comp_continuousOn (hB.mono hsub_0T)) hz_cont
    have hg₂_int := (integrableOn_clm_admissible hP
      ((InnerProductSpace.toDual ℝ _).continuous.comp_continuousOn hL_cont) hu_adm).congr_fun
      (fun _ _ ↦ rfl) measurableSet_Icc
    exact ((hg₁_cont.integrableOn_Icc.add hg₂_int).congr_fun (fun s _ ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Function.comp_apply,
        InnerProductSpace.toDual_apply_apply]
      dsimp only [g, q', Q', L_vec]
      rw [ltvField_apply, inner_add_right, ← inner_toEuclideanLin_eq_transpose]; ring)
      measurableSet_Icc).mono_set (Icc_subset_Icc_right hs₂_mem.1.2)
  have hIoo_ae : ∀ᵐ s ∂volume.restrict (Icc t s₂), s ∈ Ioo t s₂ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact ae_restrict_mem measurableSet_Ioo
  have hQ_c1 := contDiffOn_ellipsoidQuad_of_isUnderApproxFVP hP.posSemidef hA hB hFVP
  have he_deriv_s₂ : ∀ᵐ s ∂volume.restrict (Icc t s₂), HasDerivAt e (g s) s := by
    filter_upwards [hIoo_ae,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs₂_mem.1.2) hx_deriv] with
      s hs_Ioo hx_ds
    have hs_0T : s ∈ Ioo 0 T := ⟨ht.1.trans_lt hs_Ioo.1, hs_Ioo.2.trans_le hs₂_mem.1.2⟩
    have hQs := hFVP.2.2.2.2.1 s (Ioo_subset_Icc_self hs_0T)
    refine (Dynamics.hasDerivAt_comp_spaceTime ((hQ_c1.contDiffAt (x := (s, x_star s))
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs_0T, mem_univ _⟩)).differentiableAt
      one_ne_zero) hx_ds).congr_deriv ?_
    dsimp only [g, q', Q']
    rw [(hasDerivAt_ellipsoidQuad_time (hFVP.2.2.2.2.2.2.2.1 s hs_0T)
      (hFVP.2.2.2.2.2.2.2.2 s hs_0T) hQs (x_star s)).deriv,
      (hasGradientAt_ellipsoidQuad (q s) hQs (x_star s)).gradient]
  have hg_nonneg : ∀ᵐ s ∂volume.restrict (Icc t s₂), 0 ≤ g s := by
    filter_upwards [hIoo_ae] with s hs_Ioo
    have hs_0T : s ∈ Ioo 0 T := ⟨ht.1.trans_lt hs_Ioo.1, hs_Ioo.2.trans_le hs₂_mem.1.2⟩
    have hs_tT : s ∈ Icc t T := ⟨hs_Ioo.1.le, hs_Ioo.2.le.trans hs₂_mem.1.2⟩
    have hQs := hFVP.2.2.2.2.1 s (Ioo_subset_Icc_self hs_0T)
    have hham := Dynamics.inner_neg_le_mayerHamiltonian hflow (isCompact_ellipsoidSet p hP)
      (Ioo_subset_Icc_self hs_0T) (x_star s)
      ((2 : ℝ) • (Q s)⁻¹.toEuclideanLin (x_star s - q s)) (hu_adm.mem_of_mem_Icc hs_tT)
    have hge_neg_res : -Dynamics.hjbResidual
        (Dynamics.mayerHamiltonian (ltvField A B) (ellipsoidSet p P))
        (fun τ y ↦ ellipsoidQuad (q τ) (Q τ) y) s (x_star s) ≤ g s := by
      rw [Dynamics.hjbResidual_apply,
        (hasDerivAt_ellipsoidQuad_time (hFVP.2.2.2.2.2.2.2.1 s hs_0T)
          (hFVP.2.2.2.2.2.2.2.2 s hs_0T) hQs (x_star s)).deriv,
        (hasGradientAt_ellipsoidQuad (q s) hQs (x_star s)).gradient]
      rw [inner_neg_left] at hham; dsimp only [g, q', Q']; linarith
    have hres_nonpos : Dynamics.hjbResidual
        (Dynamics.mayerHamiltonian (ltvField A B) (ellipsoidSet p P))
        (fun τ y ↦ ellipsoidQuad (q τ) (Q τ) y) s (x_star s) ≤ 0 := by
      rw [hjbResidual_ellipsoidQuad_of_isUnderApproxFVP hP hFVP hs_0T (x_star s)]
      set w_hat := ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      set Qstar := qStarOp B P s (Q s); set q_w := (CFC.sqrt Qstar).toEuclideanLin w_hat
      rw [inner_sqrt_symm_eq Qstar (S s) w_hat]
      by_cases hqw : q_w = 0
      · change 2 * ‖q_w‖ - 2 * ⟪q_w, (S s).toEuclideanLin w_hat⟫_ℝ ≤ 0; simp [hqw]
      · have hes_pos : 0 < e s := not_le.mp fun hle ↦
          absurd (csInf_le hK_bdd ⟨hs_tT, hle⟩) (not_le.mpr hs_Ioo.2)
        have hw_gt : 1 < ‖w_hat‖ := by
          dsimp only [e, w_hat] at hes_pos ⊢
          rw [ellipsoidQuad_apply, inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq hQs,
            sub_pos] at hes_pos
          nlinarith [norm_nonneg w_hat]
        have hS_eq : (S s).toEuclideanLin w_hat = (‖w_hat‖ * (‖q_w‖)⁻¹) • q_w := by
          have ha := congrArg (fun v ↦ ‖w_hat‖ • v) (halign s hs_tT hqw)
          rwa [smul_smul, smul_smul, mul_inv_cancel₀ (zero_lt_one.trans hw_gt).ne',
            one_smul] at ha
        have hinn : ⟪q_w, (S s).toEuclideanLin w_hat⟫_ℝ = ‖w_hat‖ * ‖q_w‖ := by
          rw [hS_eq, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [norm_ne_zero_iff.mpr hqw]
        rw [hinn]; nlinarith [norm_nonneg q_w]
    linarith
  have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hs₂_lt.le hg_int_s₂).mp ⟨he_ac_s₂, he_deriv_s₂⟩ s₂ (right_mem_Icc.mpr hs₂_lt.le)
  have hint_nn := intervalIntegral.integral_nonneg_of_ae_restrict hs₂_lt.le hg_nonneg
  linarith [hs₂_mem.2]

end UnderApproxBRS

/-! ### 4. Degeneracy Example and Positive-Definite Witness (Remark 5) -/

section Remark5

private lemma finOne_of_eq_smul (a : ℝ) : !![a] = a • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma hasDerivAt_finOne_smul_one {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ !![f τ]) (f' • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t := by
  let L : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
    ({ toFun := fun c ↦ c • (1 : Matrix (Fin 1) (Fin 1) ℝ)
       map_add' := fun a b ↦ add_smul a b 1
       map_smul' := fun c a ↦ by simp [smul_smul] } :
      ℝ →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℝ).toContinuousLinearMap
  have h1 := (L.hasFDerivAt.comp t hf.hasFDerivAt).hasDerivAt
  rw [show L.comp (ContinuousLinearMap.toSpanSingleton ℝ f') 1 = f' • 1 by simp [L]] at h1
  rwa [show (fun τ ↦ !![f τ]) = L ∘ f from funext fun _ ↦ finOne_of_eq_smul _]

private lemma singleIntegrator_sqrt_sq_smul_one {a : ℝ} (ha : 0 ≤ a) :
    CFC.sqrt (a ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = a • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have ha2 : (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ a ^ 2 • 1 :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (sq_nonneg a))
  have ha1 : (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ a • 1 :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul ha)
  rw [CFC.sqrt_eq_iff (a ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (a • 1) ha2 ha1]
  ext i j; fin_cases i; fin_cases j; simp [sq]

private lemma singleIntegrator_underForcingOp (k : ℝ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    underForcingOp (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ ↦ k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t (a ^ 2 • 1) =
      (2 * k) • CFC.sqrt (a ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  rw [underForcingOp_apply, singleIntegrator_sqrt_sq_smul_one ha]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have hinv : (a • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = a⁻¹ • 1 := Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i; fin_cases j; simp [inv_mul_cancel₀ ha_pos.ne'])
    have hqstar : qStarOp (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 t (a ^ 2 • 1) =
        (a⁻¹ ^ 2) • 1 := by
      rw [qStarOp_apply, singleIntegrator_sqrt_sq_smul_one ha, hinv]
      ext i j; fin_cases i; fin_cases j; simp [sq]
    rw [hqstar, singleIntegrator_sqrt_sq_smul_one (inv_nonneg.mpr ha)]
    ext i j; fin_cases i; fin_cases j; simp; field_simp [ha_pos.ne']; ring

private lemma hasDerivAt_max_sub_sq (t : ℝ) :
    HasDerivAt (fun τ ↦ (max (τ - (0.9 : ℝ)) 0) ^ 2) (2 * max (t - (0.9 : ℝ)) 0) t := by
  rcases lt_trichotomy t (0.9 : ℝ) with hlt | rfl | hgt
  · have hev : (fun τ ↦ (max (τ - (0.9 : ℝ)) 0) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Eventually.mono (Iio_mem_nhds hlt) fun τ hτ ↦ by
        dsimp only; rw [max_eq_right (sub_nonpos.mpr hτ.le)]; norm_num
    rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero,
      Asymptotics.isLittleO_iff]
    intro c hc; filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [add_sub_cancel_left, sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, smul_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    have hle : max h 0 ≤ |h| := max_le (le_abs_self h) (abs_nonneg h)
    nlinarith [abs_nonneg h, le_max_right h 0, mul_le_mul_of_nonneg_left hh.le (abs_nonneg h)]
  · have hev : (fun τ ↦ (max (τ - (0.9 : ℝ)) 0) ^ 2) =ᶠ[𝓝 t] fun τ ↦ (τ - (0.9 : ℝ)) ^ 2 :=
      Eventually.mono (Ioi_mem_nhds hgt) fun τ hτ ↦ by
        dsimp only; rw [max_eq_left (sub_nonneg.mpr hτ.le)]
    rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    exact ((((hasDerivAt_id t).sub_const (0.9 : ℝ)).pow 2).congr_deriv
      (by dsimp; ring)).congr_of_eventuallyEq hev

/-- **Remark 5** (`remark: ellipsoidal approx: positive definiteness of ellipsoid shape`):
on the 1D single integrator `ẋ = u` with `U = E(0, 1)` and `X = E(0, 0.01)` on `[0, 1]`,
choosing `S(t) ≡ -1` admits the explicit degenerate solution `Q_deg(t) = !![(max (t - 0.9) 0)^2]`
satisfying the reduced FVP (`eq: ellipsoidal approx: remark regarding existence of positive
definite Q`, `text/LTV_reachability.tex:237-240`) on `(0, 1)` and `Q_deg 1 = X_e`, yet
`¬ (Q_deg 0).PosDef`. -/
theorem singleIntegrator_neg_one_fvp_solution_not_posDef :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X_e : Matrix (Fin 1) (Fin 1) ℝ := !![(0.01 : ℝ)]
    let S : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let Q_deg : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ !![(max (t - (0.9 : ℝ)) 0) ^ 2]
    ContinuousOn S (Icc 0 1) ∧
      (∀ t ∈ Icc 0 1, S t ∈ Matrix.orthogonalGroup (Fin 1) ℝ) ∧
      ContinuousOn Q_deg (Icc 0 1) ∧
      Q_deg 1 = X_e ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt Q_deg ((2 : ℝ) • CFC.sqrt (Q_deg t)) t) ∧
      (∀ t ∈ Ioo 0 1,
        A t * Q_deg t + Q_deg t * (A t)ᵀ - underForcingOp B P S t (Q_deg t) =
          (2 : ℝ) • CFC.sqrt (Q_deg t)) ∧
      ¬ (Q_deg 0).PosDef := by
  dsimp only
  refine ⟨continuousOn_const, fun _ _ ↦ by rw [Matrix.mem_orthogonalGroup_iff']; simp, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [show (fun t : ℝ ↦ !![(max (t - (0.9 : ℝ)) 0) ^ 2]) =
        fun t ↦ ((max (t - (0.9 : ℝ)) 0) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from
      funext fun _ ↦ finOne_of_eq_smul _]
    exact (((continuous_id.sub continuous_const).max continuous_const).pow 2).smul
      continuous_const |>.continuousOn
  · ext i j; fin_cases i; fin_cases j; norm_num
  · intro t _
    have hd := hasDerivAt_finOne_smul_one (hasDerivAt_max_sub_sq t)
    rwa [show (2 * max (t - (0.9 : ℝ)) 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (2 : ℝ) • CFC.sqrt !![max (t - (0.9 : ℝ)) 0 ^ 2] by
      rw [finOne_of_eq_smul, singleIntegrator_sqrt_sq_smul_one (le_max_right _ _), smul_smul]] at hd
  · intro t _
    rw [Matrix.zero_mul, Matrix.transpose_zero, mul_zero, zero_add, zero_sub, finOne_of_eq_smul,
      show (-1 : Matrix (Fin 1) (Fin 1) ℝ) = (-1 : ℝ) • 1 by simp,
      singleIntegrator_underForcingOp (-1) (le_max_right _ _)]
    ext i j; fin_cases i; fin_cases j; simp
  · intro hpos
    have h0 := hpos.re_dotProduct_pos (x := fun _ ↦ (1 : ℝ)) (fun h ↦ one_ne_zero (congrFun h 0))
    norm_num [dotProduct, Matrix.mulVec] at h0

/-- Non-vacuity witness for `IsUnderApproxFVP`: on the 1D single integrator with `S(t) ≡ 1` and
`Q_pos(t) = !![(1.1 - t)^2]`, all conditions of `IsUnderApproxFVP` hold on `[0, 1]`. -/
theorem singleIntegrator_pos_one_fvp_posDef_witness :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 1) := 0; let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x_e : EuclideanSpace ℝ (Fin 1) := 0; let X_e : Matrix (Fin 1) (Fin 1) ℝ := !![(0.01 : ℝ)]
    let S : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let q : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let Q_pos : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ !![((1.1 : ℝ) - t) ^ 2]
    IsUnderApproxFVP A B p P x_e X_e 1 S q Q_pos := by
  dsimp only
  refine ⟨continuousOn_const, fun _ _ ↦ Submonoid.one_mem _, continuousOn_const, ?_, ?_, rfl,
    ?_, fun t _ ↦ by simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1)), fun t ht ↦ ?_⟩
  · rw [show (fun t : ℝ ↦ !![((1.1 : ℝ) - t) ^ 2]) =
        fun t ↦ (((1.1 : ℝ) - t) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from
      funext fun _ ↦ finOne_of_eq_smul _]
    exact (((continuous_const.sub continuous_id).pow 2).smul continuous_const).continuousOn
  · intro t ht; dsimp only
    rw [show !![((1.1 : ℝ) - t) ^ 2] = Matrix.diagonal (fun _ : Fin 1 ↦ ((1.1 : ℝ) - t) ^ 2) by
      ext i j; fin_cases i; fin_cases j; simp]
    exact Matrix.PosDef.diagonal fun _ ↦ sq_pos_of_pos (by linarith [ht.2])
  · ext i j; fin_cases i; fin_cases j; norm_num
  · have hsq : HasDerivAt (fun τ : ℝ ↦ ((1.1 : ℝ) - τ) ^ 2) (-2 * ((1.1 : ℝ) - t)) t :=
      (((hasDerivAt_const t (1.1 : ℝ)).sub (hasDerivAt_id t)).pow 2).congr_deriv (by dsimp; ring)
    have hd := hasDerivAt_finOne_smul_one hsq
    have hderiv_eq : (-2 * ((1.1 : ℝ) - t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (0 : Matrix (Fin 1) (Fin 1) ℝ) * !![((1.1 : ℝ) - t) ^ 2] +
          !![((1.1 : ℝ) - t) ^ 2] * (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ -
          underForcingOp (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1
            (fun _ ↦ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) t (((1.1 : ℝ) - t) ^ 2 • 1) := by
      rw [Matrix.zero_mul, Matrix.transpose_zero, mul_zero, zero_add, zero_sub,
        singleIntegrator_underForcingOp 1 (by linarith [ht.2.le]),
        singleIntegrator_sqrt_sq_smul_one (by linarith [ht.2.le])]
      ext i j; fin_cases i; fin_cases j; simp
    simp only [one_smul] at hderiv_eq
    rw [← finOne_of_eq_smul (((1.1 : ℝ) - t) ^ 2)] at hderiv_eq
    exact hderiv_eq ▸ hd

end Remark5

/-! ### 5. Tightness via Pontryagin's Maximum Principle (Corollary 3) -/

section Corollary3
open scoped Matrix.Norms.L2Operator

/-- **Adjoint state derivative** (`eq: ellipsoidal approx: PMP backwards dynamics for LTV system`):
for `0 ≤ T` and `ContinuousOn A (Icc 0 T)`, the backward adjoint state
`lam s = (ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s T).toEuclideanLin lam_T` solves
`HasDerivAt lam (-(A s)ᵀ.toEuclideanLin (lam s)) s` at every `s ∈ [0, T]`. -/
theorem hasDerivAt_pmpAdjoint {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (lam_T : EuclideanSpace ℝ (Fin n))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivAt (fun τ ↦ (ltvPropagator (fun σ ↦ -(A σ)ᵀ) T τ T).toEuclideanLin lam_T)
      (-((A s)ᵀ.toEuclideanLin
        ((ltvPropagator (fun σ ↦ -(A σ)ᵀ) T s T).toEuclideanLin lam_T))) s := by
  have hnegAT : ContinuousOn (fun σ ↦ -(A σ)ᵀ) (Icc 0 T) :=
    ((continuous_matrix_transpose n).comp_continuousOn hA).neg
  have hd := hasDerivAt_ltvPropagator_left hT hnegAT hs T
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) lam_T).comp (toEuclideanCLM_mat n n)
  refine ((L.hasFDerivAt.comp_hasDerivAt s hd).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by simp [L, toEuclideanCLM_mat])).congr_deriv ?_
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    toEuclideanCLM_mat, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.neg_mul, map_neg, toEuclideanLin_mul]

/-- **Corollary 3** (`corollary: ellipsoidal approx: tight under-approx of BRS`): if `(q, Q)`
solves the under-approximation FVP with orthogonal matrix `S` satisfying the alignment condition
(`eq: ellipsoidal approx: under approx BRS orthogonal matrix`,
`text/LTV_reachability.tex:128-131`) along an LTV trajectory `(x_star, u_star)` on `[t, T]`
terminating on `frontier (ellipsoidSet x_e X_e)` and satisfying Pontryagin's maximum principle
(`eq: ellipsoidal approx: PMP backwards dynamics for LTV system`,
`text/LTV_reachability.tex:251-260`) a.e. on `[t, T]`, then `x_star t` lies on the intersection
of the boundaries of `ellipsoidSet (q t) (Q t)` and
`Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T (ellipsoidSet x_e X_e)`. -/
theorem mem_frontier_underApprox_and_brs_of_pmp {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc 0 T)) (hP : P.PosDef) (hXe : X_e.PosDef)
    (hFVP : IsUnderApproxFVP A B p P x_e X_e T S q Q) {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_adm : Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) t T u_star)
    {x_star : ℝ → EuclideanSpace ℝ (Fin n)} (hx_ac : AbsolutelyContinuousOnInterval x_star t T)
    (hx_deriv : ∀ᵐ s ∂volume.restrict (Icc t T),
      HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s)
    (hxT : x_star T ∈ frontier (ellipsoidSet x_e X_e))
    (hmax : let lam := fun s ↦ (ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s T).toEuclideanLin
              ((2 : ℝ) • X_e⁻¹.toEuclideanLin (x_star T - x_e));
      ∀ᵐ s ∂volume.restrict (Icc t T), ∀ u ∈ ellipsoidSet p P,
        ⟪-lam s, (B s).toEuclideanLin u⟫_ℝ ≤ ⟪-lam s, (B s).toEuclideanLin (u_star s)⟫_ℝ)
    (halign : ∀ s ∈ Icc t T,
      let w_hat := ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      let q_w := (CFC.sqrt (qStarOp B P s (Q s))).toEuclideanLin w_hat
      q_w ≠ 0 → (‖w_hat‖)⁻¹ • (S s).toEuclideanLin w_hat = (‖q_w‖)⁻¹ • q_w) :
    x_star t ∈ frontier (ellipsoidSet (q t) (Q t)) ∩
      frontier (Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
        (ellipsoidSet x_e X_e)) := by
  let E := ellipsoidSet (q t) (Q t)
  let G := Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
    (ellipsoidSet x_e X_e)
  have hxT_mem : x_star T ∈ ellipsoidSet x_e X_e :=
    ((isClosed_ellipsoidSet x_e X_e).frontier_eq ▸ hxT).1
  have hxE : x_star t ∈ E := mem_ellipsoidSet_underApprox_of_orthog_align ht hA hB hP hFVP
    hu_adm hx_ac hx_deriv hxT_mem halign
  have hEG : E ⊆ G := fun _ hx ↦
    underApprox_brs_ltv hT hA hB hP hXe (fun (_ : Fin 1) ↦ hFVP) t ht (mem_iUnion.mpr ⟨0, hx⟩)
  have hxG : x_star t ∈ G := hEG hxE
  obtain ⟨Lf, hflow⟩ := isControlFlowFieldOn_ltvField p P hT.le hA hB
  have hG_closed : IsClosed G := Dynamics.isClosed_backwardReachableSet
    (hflow.mono ht.1 ht.2 le_rfl) (isCompact_ellipsoidSet p hP) (nonempty_ellipsoidSet p P)
    ((hasConvexVelocitySetOn_ltvField A B p hP T).mono ht.1 le_rfl) (isClosed_ellipsoidSet x_e X_e)
  let lam_T := (2 : ℝ) • X_e⁻¹.toEuclideanLin (x_star T - x_e)
  let lam : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ (ltvPropagator (fun τ ↦ -(A τ)ᵀ) T s T).toEuclideanLin lam_T
  have hquad_one : ⟪x_star T - x_e, X_e⁻¹.toEuclideanLin (x_star T - x_e)⟫_ℝ = 1 :=
    (mem_frontier_ellipsoidSet_iff hXe).mp hxT
  have hlamT_ne : lam_T ≠ 0 := fun h0 ↦ by
    have h1 : X_e⁻¹.toEuclideanLin (x_star T - x_e) = 0 := by
      simpa [lam_T, smul_smul] using congrArg ((2 : ℝ)⁻¹ • ·) h0
    rw [h1, inner_zero_right] at hquad_one; norm_num at hquad_one
  have hlam_ne : lam t ≠ 0 := fun h0 ↦ by
    have hmul := congrArg (fun M ↦ M.toEuclideanLin lam_T) (ltvPropagator_mul_swap hT.le
      (((continuous_matrix_transpose n).comp_continuousOn hA).neg) T t)
    simp only [toEuclideanLin_mul, toEuclideanLin_one, LinearMap.id_apply] at hmul
    change (ltvPropagator (fun σ ↦ -(A σ)ᵀ) T T t).toEuclideanLin (lam t) = lam_T at hmul
    rw [h0, map_zero] at hmul; exact hlamT_ne hmul.symm
  have hsupport : ∀ y ∈ G, ⟪lam t, y - x_star t⟫_ℝ ≤ 0 := by
    intro y hy
    obtain ⟨u_hat, hu_hat, hyT⟩ := Dynamics.mem_backwardReachableSet_iff.mp hy
    let x_hat := fun τ ↦ Dynamics.controlFlow (ltvField A B) τ t y u_hat
    have hterm_le : ⟪lam_T, x_hat T - x_star T⟫_ℝ ≤ 0 := by
      let δ := x_hat T - x_star T; let w := x_star T - x_e
      have hq := (mem_ellipsoidSet_iff).mp hyT
      change ⟪x_hat T - x_e, X_e⁻¹.toEuclideanLin (x_hat T - x_e)⟫_ℝ ≤ 1 at hq
      rw [show x_hat T - x_e = δ + w by dsimp [δ, w]; abel, map_add, inner_add_left,
        inner_add_right, inner_add_right, ← inner_inv_left hXe w δ,
        real_inner_comm δ (X_e⁻¹.toEuclideanLin w)] at hq
      have h2w : 2 * ⟪δ, X_e⁻¹.toEuclideanLin w⟫_ℝ = ⟪lam_T, δ⟫_ℝ := by
        dsimp only [lam_T]; rw [real_inner_smul_left, real_inner_comm δ]
      have hnn : 0 ≤ ⟪δ, X_e⁻¹.toEuclideanLin δ⟫_ℝ :=
        (inner_toEuclideanLin_eq_norm_sqrt_sq hXe.inv.posSemidef δ).symm ▸ sq_nonneg _
      linarith
    obtain ⟨M_u, hM_u⟩ := (isCompact_ellipsoidSet p hP).isBounded.exists_norm_le
    have hflow_tT := hflow.mono ht.1 ht.2 le_rfl
    have hvoc_hat := ltv_variation_of_constants ht.1 ht.2 hA hB hu_hat.aestronglyMeasurable
      ⟨M_u, fun s hs ↦ hM_u (u_hat s) (hu_hat.mem_of_mem_Icc hs)⟩
      (Dynamics.absolutelyContinuousOnInterval_controlFlow_forward hflow_tT
        (isCompact_ellipsoidSet p hP) hu_hat (left_mem_Icc.mpr ht.2) y)
      (Dynamics.ae_hasDerivAt_controlFlow_forward hflow_tT
        (isCompact_ellipsoidSet p hP) hu_hat (left_mem_Icc.mpr ht.2) y)
    have hvoc_star := ltv_variation_of_constants ht.1 ht.2 hA hB hu_adm.aestronglyMeasurable
      ⟨M_u, fun s hs ↦ hM_u (u_star s) (hu_adm.mem_of_mem_Icc hs)⟩ hx_ac hx_deriv
    let L_B : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun s ↦ (toEuclideanCLM_mat n n (ltvPropagator A T T s)).comp (toEuclideanCLM_mat n m (B s))
    have hLB_cont : ContinuousOn L_B (Icc t T) := ((toEuclideanCLM_mat n n).continuous
      |>.comp_continuousOn ((continuous_ltvPropagator hT.le hA).comp
        (continuous_const.prodMk continuous_id)).continuousOn).clm_comp
      ((toEuclideanCLM_mat n m).continuous.comp_continuousOn (hB.mono (Icc_subset_Icc_left ht.1)))
    have hLB_eq : ∀ s u, L_B s u = (ltvPropagator A T T s * B s).toEuclideanLin u :=
      fun s u ↦ by simp [L_B, toEuclideanCLM_mat]
    have hg₁_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (integrableOn_clm_admissible hP hLB_cont hu_hat)
    have hg₂_int := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (integrableOn_clm_admissible hP hLB_cont hu_adm)
    have hdiff_eq : x_hat T - x_star T = (ltvPropagator A T T t).toEuclideanLin (y - x_star t) +
        ∫ s in t..T, (L_B s (u_hat s) - L_B s (u_star s)) := by
      dsimp only [x_hat]; rw [hvoc_hat, hvoc_star, Dynamics.controlFlow_self]
      simp_rw [← hLB_eq]
      rw [add_sub_add_comm, ← intervalIntegral.integral_sub hg₁_int hg₂_int, ← map_sub]
    have hinner_eq : ⟪lam_T, x_hat T - x_star T⟫_ℝ = ⟪lam t, y - x_star t⟫_ℝ +
        ∫ s in t..T, (⟪-lam s, (B s).toEuclideanLin (u_star s)⟫_ℝ -
          ⟪-lam s, (B s).toEuclideanLin (u_hat s)⟫_ℝ) := by
      rw [hdiff_eq, inner_add_right]; congr 1
      · rw [inner_toEuclideanLin_eq_transpose, ltvPropagator_transpose hT.le hA T t]
      · have hcomm := (innerSL ℝ lam_T).intervalIntegral_comp_comm (hg₁_int.sub hg₂_int)
        simp only [innerSL_apply_apply] at hcomm; rw [← hcomm]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [hLB_eq, ← map_sub, toEuclideanLin_mul]
        rw [inner_toEuclideanLin_eq_transpose (ltvPropagator A T T s),
          ltvPropagator_transpose hT.le hA T s]
        change ⟪lam s, (B s).toEuclideanLin (u_hat s - u_star s)⟫_ℝ = _
        rw [map_sub, inner_sub_right, inner_neg_left, inner_neg_left]; ring
    have hint_nn : 0 ≤ ∫ s in t..T, (⟪-lam s, (B s).toEuclideanLin (u_star s)⟫_ℝ -
        ⟪-lam s, (B s).toEuclideanLin (u_hat s)⟫_ℝ) := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict ht.2 ?_
      filter_upwards [hmax, ae_restrict_mem measurableSet_Icc] with s hs_max hs_Icc
      exact sub_nonneg.mpr (hs_max (u_hat s) (hu_hat.mem_of_mem_Icc hs_Icc))
    linarith
  have hx_not_intG : x_star t ∉ interior G := fun hx_int ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (x_star t) hx_int
    have hnorm_pos : 0 < ‖lam t‖ := norm_pos_iff.mpr hlam_ne
    let y := x_star t + (r / (2 * ‖lam t‖)) • lam t
    have hsub : y - x_star t = (r / (2 * ‖lam t‖)) • lam t := by dsimp [y]; abel
    have hy_ball : y ∈ Metric.ball (x_star t) r := by
      rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity),
        show r / (2 * ‖lam t‖) * ‖lam t‖ = r / 2 by field_simp [hnorm_pos.ne']]; linarith
    have hle := hsupport y (interior_subset (hball hy_ball))
    rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    exact absurd hle (not_le.mpr (by positivity))
  exact ⟨((isClosed_ellipsoidSet (q t) (Q t)).frontier_eq).symm ▸
      ⟨hxE, fun h ↦ hx_not_intG (interior_mono hEG h)⟩,
    hG_closed.frontier_eq.symm ▸ ⟨hxG, hx_not_intG⟩⟩

end Corollary3

/-! ### 6. Orthogonal Alignment Bridge and Algorithm 1 Step Selection -/

section Remark6AndAlg1

/-- **Remark 6 bridge** (`remark: ellipsoidal approx: rodrigues rotation formula`): whenever
`q_w := Q_*(s, Q)^{1/2} w_hat ≠ 0`, `orthogonalAlign ((‖w_hat‖)⁻¹ • w_hat) ((‖q_w‖)⁻¹ • q_w)`
is an orthogonal matrix satisfying the alignment equation
(`eq: ellipsoidal approx: under approx BRS orthogonal matrix`,
`text/LTV_reachability.tex:128-131`). -/
theorem orthogonalAlign_satisfies_underApprox_eq {n m : ℕ}
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ) (s : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (w_hat : EuclideanSpace ℝ (Fin n))
    (hqw : (CFC.sqrt (qStarOp B P s Q)).toEuclideanLin w_hat ≠ 0) :
    let q_w := (CFC.sqrt (qStarOp B P s Q)).toEuclideanLin w_hat
    let S := orthogonalAlign ((‖w_hat‖)⁻¹ • w_hat) ((‖q_w‖)⁻¹ • q_w)
    S ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (‖w_hat‖)⁻¹ • S.toEuclideanLin w_hat = (‖q_w‖)⁻¹ • q_w := by
  intro q_w S
  have hw_u : ‖(‖w_hat‖)⁻¹ • w_hat‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h0 ↦ hqw (by rw [h0, map_zero]))]
  have hqw_u : ‖(‖q_w‖)⁻¹ • q_w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hqw)]
  obtain ⟨hS_orth, hS_map⟩ := orthogonalAlign_spec hw_u hqw_u
  exact ⟨hS_orth, by rwa [map_smul] at hS_map⟩

/-- Minimum eigenvalue `\underline{\Lambda}(Q)` when `0 < n` and `Q.IsHermitian`, and `0`
otherwise (used in Algorithm 1 step 14, `text/LTV_reachability.tex:550`). -/
noncomputable def minEigenvalue {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n ∧ Q.IsHermitian then ⨅ i : Fin n, h.2.eigenvalues i else 0

/-- Unfolded definition of `minEigenvalue`. -/
theorem minEigenvalue_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    minEigenvalue Q =
      if h : 0 < n ∧ Q.IsHermitian then ⨅ i : Fin n, h.2.eigenvalues i else 0 := by rfl

/-- For `0 < n` and positive-definite `Q`, `minEigenvalue Q = ⨅ i : Fin n, hQ.1.eigenvalues i`. -/
theorem minEigenvalue_of_posDef {n : ℕ} (hn : 0 < n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) : minEigenvalue Q = ⨅ i : Fin n, hQ.1.eigenvalues i := by
  rw [minEigenvalue_def]; split_ifs with h <;> [rfl; exact absurd ⟨hn, hQ.1⟩ h]

/-- For `0 < n` and positive-definite `Q`, `0 < minEigenvalue Q`. -/
theorem minEigenvalue_pos_of_posDef {n : ℕ} (hn : 0 < n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) : 0 < minEigenvalue Q := by
  rw [minEigenvalue_of_posDef hn hQ]; let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin n ↦ hQ.1.eigenvalues i)
  rw [← hi]; exact hQ.eigenvalues_pos i

/-- **Algorithm 1 steps 14–18** (`alg: tight under-approximating union`,
`text/LTV_reachability.tex:550-554`): selects `1` when `Q_*(s, Q)^{1/2} w_hat = 0` or
`minEigenvalue Q < Q_min`, and otherwise returns the orthogonal alignment matrix
`orthogonalAlign ((‖w_hat‖)⁻¹ • w_hat) ((‖q_w‖)⁻¹ • q_w)`. -/
noncomputable def alg1StepOrthog {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (w_hat : EuclideanSpace ℝ (Fin n)) (Q_min : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let q_w := (CFC.sqrt (qStarOp B P s Q)).toEuclideanLin w_hat
  if q_w = 0 ∨ minEigenvalue Q < Q_min then 1
  else orthogonalAlign ((‖w_hat‖)⁻¹ • w_hat) ((‖q_w‖)⁻¹ • q_w)

/-- Function-level unfolding of `alg1StepOrthog`. -/
theorem alg1StepOrthog_def {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (w_hat : EuclideanSpace ℝ (Fin n)) (Q_min : ℝ) :
    alg1StepOrthog B P s Q w_hat Q_min =
      let q_w := (CFC.sqrt (qStarOp B P s Q)).toEuclideanLin w_hat
      if q_w = 0 ∨ minEigenvalue Q < Q_min then 1
      else orthogonalAlign ((‖w_hat‖)⁻¹ • w_hat) ((‖q_w‖)⁻¹ • q_w) := by rfl

/-- Entrywise evaluation of `alg1StepOrthog`. -/
@[simp, grind =]
theorem alg1StepOrthog_apply {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (w_hat : EuclideanSpace ℝ (Fin n)) (Q_min : ℝ) (i j : Fin n) :
    alg1StepOrthog B P s Q w_hat Q_min i j =
      (let q_w := (CFC.sqrt (qStarOp B P s Q)).toEuclideanLin w_hat
       if q_w = 0 ∨ minEigenvalue Q < Q_min then (1 : Matrix (Fin n) (Fin n) ℝ)
       else orthogonalAlign ((‖w_hat‖)⁻¹ • w_hat) ((‖q_w‖)⁻¹ • q_w)) i j := by rfl

/-- Specification of `alg1StepOrthog`: it always returns an orthogonal matrix, and in the `else`
branch (`q_w ≠ 0` and `Q_min ≤ minEigenvalue Q`) it satisfies the alignment condition
(`eq: ellipsoidal approx: under approx BRS orthogonal matrix`,
`text/LTV_reachability.tex:128-131`). -/
theorem alg1StepOrthog_spec {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (w_hat : EuclideanSpace ℝ (Fin n)) (Q_min : ℝ) :
    let q_w := (CFC.sqrt (qStarOp B P s Q)).toEuclideanLin w_hat
    let S := alg1StepOrthog B P s Q w_hat Q_min
    S ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (q_w ≠ 0 → Q_min ≤ minEigenvalue Q →
        (‖w_hat‖)⁻¹ • S.toEuclideanLin w_hat = (‖q_w‖)⁻¹ • q_w) := by
  intro q_w S; dsimp only [S, alg1StepOrthog]; split_ifs with hcond
  · exact ⟨Submonoid.one_mem _, fun hqw hmin ↦ absurd hcond (not_or.mpr ⟨hqw, not_lt.mpr hmin⟩)⟩
  · have hbr := orthogonalAlign_satisfies_underApprox_eq B P s Q w_hat fun h0 ↦ hcond (Or.inl h0)
    exact ⟨hbr.1, fun _ _ ↦ hbr.2⟩

/-- **Algorithm 1 step 13** (`alg: tight under-approximating union`,
`text/LTV_reachability.tex:548`; `eq: ellipsoidal approx: maximising control for boundary
solutions`, `text/LTV_reachability.tex:594-600`): for `P.PosDef`,
`B : Matrix (Fin n) (Fin m) ℝ`, and adjoint vector `lam : EuclideanSpace ℝ (Fin n)`,
`ellipsoidMaximizer p P (Bᵀ.toEuclideanLin lam)` belongs to `ellipsoidSet p P` and maximizes
`u ↦ ⟪-lam, B.toEuclideanLin u⟫_ℝ` over `ellipsoidSet p P`. -/
theorem ellipsoidMaximizer_pmp_isMax {n m : ℕ} (p : EuclideanSpace ℝ (Fin m))
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef) (B : Matrix (Fin n) (Fin m) ℝ)
    (lam : EuclideanSpace ℝ (Fin n)) :
    let u_star := ellipsoidMaximizer p P (Bᵀ.toEuclideanLin lam)
    u_star ∈ ellipsoidSet p P ∧
      ∀ u ∈ ellipsoidSet p P,
        ⟪-lam, B.toEuclideanLin u⟫_ℝ ≤ ⟪-lam, B.toEuclideanLin u_star⟫_ℝ := by
  refine ⟨ellipsoidMaximizer_mem_ellipsoidSet p hP _, fun u hu ↦ ?_⟩
  simpa only [inner_neg_left, ← inner_toEuclideanLin_eq_transpose] using
    inner_neg_le_ellipsoidMaximizer p hP (Bᵀ.toEuclideanLin lam) hu

end Remark6AndAlg1

end Papers.arxiv_2401_06352
