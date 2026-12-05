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

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 4.2 & 4.3: Ellipsoidal Over-Approximation of Backwards Reachable Sets

This module formalizes Subsection 4.2 (`text/LTV_reachability.tex:325-452`) and the
over-approximating step-selection rule of Algorithm 2 (`text/LTV_reachability.tex:564-591`) from
Vincent Liu, Chris Manzie, and Peter M. Dower, *A Hamilton-Jacobi-Bellman Approach to Ellipsoidal
Approximations of Reachable Sets for Linear Time-Varying Systems*, `arXiv:2401.06352v2`. All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.06352».overForcingOp`, `Papers.«arxiv-2401.06352».IsOverApproxFVP`:
  over-approximating forcing operator (`eq: ellipsoidal approx: over approx BRS forcing matrix`)
  and final value problem (`eq: ellipsoidal approx: over approx BRS dynamics + terminal
  condition`).
* `Papers.«arxiv-2401.06352».overApproxShiftA`, `Papers.«arxiv-2401.06352».overApproxCenter`,
  `Papers.«arxiv-2401.06352».overApproxShape`: shifted generator
  (`eq: ellipsoidal approx: over-approx BRS proof 0`) and explicit Duhamel center and shape
  solutions (`eq: ellipsoidal approx: over-approx BRS proof 1`).
* `Papers.«arxiv-2401.06352».existsUnique_overApproxFVP`: Theorem 6(a) (existence, uniqueness, and
  positive definiteness of solutions to the over-approximating FVP on `[0, T]`).
* `Papers.«arxiv-2401.06352».brs_subset_overApprox_ltv`,
  `Papers.«arxiv-2401.06352».recursive_infeasibility_overApprox_ltv`: Theorem 6(b) and
  Corollary 2 specialization (over-approximation of the backward reachable set and recursive
  infeasibility outside the over-approximating intersection).
* `Papers.«arxiv-2401.06352».mem_frontier_overApprox_and_brs_of_boundary_sol`: Corollary 4 (tight
  over-approximation along boundary solutions satisfying
  `eq: ellipsoidal approx: over approx BRS kappa choice` and
  `eq: ellipsoidal approx: over approx boundary soln dynamics`).
* `Papers.«arxiv-2401.06352».singleIntegrator_tight_overApprox_witness`: non-vacuity witness on
  `Fin 1` showing all hypotheses of Corollary 4 hold jointly.
* `Papers.«arxiv-2401.06352».alg2StepKappa`, `Papers.«arxiv-2401.06352».alg2StepKappa_spec`,
  `Papers.«arxiv-2401.06352».ellipsoidMaximizer_alg2_spec`: Algorithm 2 scalar parameter selection
  and support maximizer verification (`text/LTV_reachability.tex:579-584`).

## Source correspondence

- `eq: ellipsoidal approx: over approx BRS dynamics + terminal condition`,
  `eq: ellipsoidal approx: over approx BRS forcing matrix`: `overForcingOp`, `IsOverApproxFVP`.
- `eq: ellipsoidal approx: over-approx BRS proof 0`,
  `eq: ellipsoidal approx: over-approx BRS proof 1`: `overApproxShiftA`, `overApproxCenter`,
  `overApproxShape`.
- `theorem: ellipsoidal approx: over-approx BRS`: `existsUnique_overApproxFVP`,
  `brs_subset_overApprox_ltv`, `recursive_infeasibility_overApprox_ltv`.
- `eq: ellipsoidal approx: over approx BRS kappa choice`,
  `eq: ellipsoidal approx: over approx boundary soln dynamics`,
  `corollary: ellipsoidal approx: tight over-approx of BRS`:
  `mem_frontier_overApprox_and_brs_of_boundary_sol`.
- `alg: tight over-approximating intersection` (steps 12–17, `text/LTV_reachability.tex:579-584`),
  `eq: ellipsoidal approx: maximising control for boundary solutions`: `alg2StepKappa`,
  `alg2StepKappa_spec`, `ellipsoidMaximizer_alg2_spec`.

## Formalization notes

None for Section 4.2.
-/

public section

namespace Papers.arxiv_2401_06352

open Set Filter MeasureTheory intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology ContDiff

/-! ### Private Matrix, Calculus, and LTV Flow Helpers -/

private lemma toEuclideanLin_one (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix.toEuclideanLin (1 : Matrix n n ℝ) = LinearMap.id := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

private lemma toEuclideanLin_mul {m k n : Type*} [Fintype k] [DecidableEq k]
    [Fintype n] [DecidableEq n] (A : Matrix m k ℝ) (B : Matrix k n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma inner_toEuclideanLin_eq_transpose {m n : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, B.toEuclideanLin y⟫_ℝ = ⟪Bᵀ.toEuclideanLin x, y⟫_ℝ := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint B
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h; rw [h, LinearMap.adjoint_inner_left]

private lemma inv_sqrt_mul_inv_sqrt {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    (CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹ = Q⁻¹ := by
  rw [hQ.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self Q⁻¹ hQ.inv.posSemidef.nonneg]

private noncomputable def toEuclideanCLMNM (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  ({ toFun := fun M ↦ (Matrix.toEuclideanLin M).toContinuousLinearMap
     map_add' := fun _ _ ↦ by ext; simp
     map_smul' := fun _ _ ↦ by ext; simp } : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))).toContinuousLinearMap

private noncomputable def toEuclideanCLMMap (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  toEuclideanCLMNM n n

private noncomputable def transposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap

private noncomputable def dotMulVecCLM (n : ℕ) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ star v ⬝ᵥ (M *ᵥ v)
     map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
     map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] } :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma hasDerivAt_matrix_inv {n : ℕ} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Q' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hQt : IsUnit (Q t)) (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun τ ↦ (Q τ)⁻¹) (-(Q t)⁻¹ * Q' * (Q t)⁻¹) t := by
  obtain ⟨u, hu⟩ := hQt
  have hinv : (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) = Ring.inverse :=
    funext Matrix.nonsing_inv_eq_ringInverse
  have hf := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [← Ring.inverse_unit u, hu, ← hinv] at hf
  exact ((hf.comp_hasDerivAt t hQ).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by simp [hinv])).congr_deriv (by simp)

private lemma continuousOn_matrix_inv {n : ℕ} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {s : Set ℝ} (hQ : ContinuousOn Q s) (hU : ∀ t ∈ s, IsUnit (Q t)) :
    ContinuousOn (fun t ↦ (Q t)⁻¹) s := by
  intro t ht; obtain ⟨u, hu⟩ := hU t ht
  have hinv : (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) = Ring.inverse :=
    funext Matrix.nonsing_inv_eq_ringInverse
  have hc : ContinuousAt (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      (Q t) := by
    rw [hinv, ← hu]; exact (hasFDerivAt_ringInverse (𝕜 := ℝ) u).continuousAt
  exact hc.continuousWithinAt.comp (hQ t ht) fun _ _ ↦ mem_univ _

private lemma hasDerivAt_toEuclideanCLM {n : ℕ} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Q' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun τ ↦ toEuclideanCLMMap n (Q τ)) (toEuclideanCLMMap n Q') t :=
  (toEuclideanCLMMap n).hasFDerivAt.comp_hasDerivAt t hQ

private lemma hasDerivAt_transpose {n : ℕ} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Q' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hQ : HasDerivAt Q Q' t) :
    HasDerivAt (fun τ ↦ (Q τ)ᵀ) Q'ᵀ t :=
  (transposeCLM n).hasFDerivAt.comp_hasDerivAt t hQ

private lemma continuousOn_matrix_mul {l k r : ℕ} {f : ℝ → Matrix (Fin l) (Fin k) ℝ}
    {g : ℝ → Matrix (Fin k) (Fin r) ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun t ↦ f t * g t) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hf hg ⊢; exact hf.matrix_mul hg

private lemma continuousOn_matrix_transpose {l k : ℕ} {f : ℝ → Matrix (Fin l) (Fin k) ℝ}
    {s : Set ℝ} (hf : ContinuousOn f s) : ContinuousOn (fun t ↦ (f t)ᵀ) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hf ⊢; exact hf.matrix_transpose

private lemma contDiffOn_one_Ioo_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {f f' : ℝ → E}
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Ioo a b)) :
    ContDiffOn ℝ 1 f (Ioo a b) := by
  change ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) f (Ioo a b)
  rw [contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro x hx
  refine ⟨Ioo a b, mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx), fun h ↦ by simp at h,
    fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' t),
    fun t ht ↦ (hf t ht).hasDerivWithinAt.hasFDerivWithinAt, ?_⟩
  rw [contDiffOn_zero]
  exact ((ContinuousLinearMap.continuous
    (ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ))).comp_continuousOn
    hf').congr fun _ _ ↦ rfl

private lemma eq_of_continuousOn_Icc_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} {f : ℝ → E}
    (hcont : ContinuousOn f (Icc 0 T)) (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t)
    (t : ℝ) (htIcc : t ∈ Icc 0 T) : f t = f T := by
  have hsub : Set.uIcc t T ⊆ Icc 0 T := by
    rw [Set.uIcc_of_le htIcc.2]; exact Icc_subset_Icc_left htIcc.1
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hcont.mono hsub)
    (fun s hs ↦ by
      rw [min_eq_left htIcc.2, max_eq_right htIcc.2] at hs
      exact (hderiv s ⟨htIcc.1.trans_lt hs.1, hs.2⟩).hasDerivWithinAt)
    IntervalIntegrable.zero
  simp only [Pi.zero_apply, intervalIntegral.integral_zero] at hint
  exact (sub_eq_zero.mp hint.symm).symm

private lemma isControlFlowFieldOn_ltvField {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) :
    ∃ Lf ≥ 0, Dynamics.IsControlFlowFieldOn (ltvField A B) U 0 T Lf := by
  have hAclm : ContinuousOn (fun s ↦ toEuclideanCLMMap n (A s)) (Icc 0 T) :=
    (toEuclideanCLMMap n).continuous.comp_continuousOn hA
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hAclm
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  rw [Dynamics.isControlFlowFieldOn_iff]
  refine ⟨hT, le_max_right C 0, ?_, ?_⟩
  · let S : Set ((ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin m)) :=
      (Icc 0 T ×ˢ Set.univ) ×ˢ U
    have h1 := (hAclm.comp (s := S)
      (continuous_fst.comp continuous_fst).continuousOn fun _ hq ↦ hq.1.1).clm_apply
      (continuous_snd.comp continuous_fst).continuousOn
    have hBclm := (toEuclideanCLMNM n m).continuous.comp_continuousOn hB
    have h2 := (hBclm.comp (s := S)
      (continuous_fst.comp continuous_fst).continuousOn fun _ hq ↦ hq.1.1).clm_apply
      (continuousOn_snd : ContinuousOn Prod.snd S)
    exact (continuous_add.comp_continuousOn (h1.prodMk h2)).congr
      fun _ _ ↦ by rw [ltvField_apply]; rfl
  · intro s hs u _ x y; rw [ltvField_apply, ltvField_apply]
    have hsub : (A s).toEuclideanLin x + (B s).toEuclideanLin u -
        ((A s).toEuclideanLin y + (B s).toEuclideanLin u) =
        toEuclideanCLMMap n (A s) (x - y) := by
      change _ = (A s).toEuclideanLin (x - y); simp only [add_sub_add_right_eq_sub, map_sub]
    rw [hsub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left C 0)) (norm_nonneg _))

/-! ### 1. Over-Approximating Forcing Operator, FVP, and Duhamel Constructions -/

section OverApproxFVP

/-- **Over-approximating forcing operator**
(`eq: ellipsoidal approx: over approx BRS forcing matrix`, `text/LTV_reachability.tex:337-340`):
`overForcingOp B P κ t Q = (κ t)⁻¹ • (B t * P * (B t)ᵀ) + κ t • Q`. -/
noncomputable def overForcingOp {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ → ℝ) (t : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (κ t)⁻¹ • (B t * P * (B t)ᵀ) + κ t • Q

/-- Unfolded formula for `overForcingOp`. -/
theorem overForcingOp_def {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ → ℝ) :
    overForcingOp B P κ = fun t Q ↦ (κ t)⁻¹ • (B t * P * (B t)ᵀ) + κ t • Q := by rfl

@[simp, grind =]
theorem overForcingOp_apply {n m : ℕ} (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ → ℝ) (t : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    overForcingOp B P κ t Q = (κ t)⁻¹ • (B t * P * (B t)ᵀ) + κ t • Q := by rfl

/-- **Over-approximating Final Value Problem**
(`eq: ellipsoidal approx: over approx BRS dynamics + terminal condition`,
`text/LTV_reachability.tex:327-335`): `q, Q` are continuous on `[0, T]`, `Q t` is positive
definite on `[0, T]`, `q T = x_e`, `Q T = X_e`, and on `(0, T)` they satisfy `q̇ = A q + B p`
and `Q̇ = A Q + Q Aᵀ - overForcingOp B P κ t Q`. -/
def IsOverApproxFVP {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (p : EuclideanSpace ℝ (Fin m))
    (P : Matrix (Fin m) (Fin m) ℝ) (x_e : EuclideanSpace ℝ (Fin n))
    (X_e : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (κ : ℝ → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ContinuousOn q (Icc 0 T) ∧ ContinuousOn Q (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, (Q t).PosDef) ∧ q T = x_e ∧ Q T = X_e ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt q ((A t).toEuclideanLin (q t) + (B t).toEuclideanLin p) t) ∧
    (∀ t ∈ Ioo 0 T,
      HasDerivAt Q (A t * Q t + Q t * (A t)ᵀ - overForcingOp B P κ t (Q t)) t)

/-- Unfolded definition of `IsOverApproxFVP`. -/
theorem isOverApproxFVP_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (p : EuclideanSpace ℝ (Fin m))
    (P : Matrix (Fin m) (Fin m) ℝ) (x_e : EuclideanSpace ℝ (Fin n))
    (X_e : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (κ : ℝ → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsOverApproxFVP A B p P x_e X_e T κ q Q =
      (ContinuousOn q (Icc 0 T) ∧ ContinuousOn Q (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, (Q t).PosDef) ∧ q T = x_e ∧ Q T = X_e ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt q ((A t).toEuclideanLin (q t) + (B t).toEuclideanLin p) t) ∧
        (∀ t ∈ Ioo 0 T,
          HasDerivAt Q (A t * Q t + Q t * (A t)ᵀ - overForcingOp B P κ t (Q t)) t)) := by rfl

@[simp, grind =]
theorem isOverApproxFVP_iff {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {p : EuclideanSpace ℝ (Fin m)}
    {P : Matrix (Fin m) (Fin m) ℝ} {x_e : EuclideanSpace ℝ (Fin n)}
    {X_e : Matrix (Fin n) (Fin n) ℝ} {T : ℝ} {κ : ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsOverApproxFVP A B p P x_e X_e T κ q Q ↔
      ContinuousOn q (Icc 0 T) ∧ ContinuousOn Q (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, (Q t).PosDef) ∧ q T = x_e ∧ Q T = X_e ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt q ((A t).toEuclideanLin (q t) + (B t).toEuclideanLin p) t) ∧
        (∀ t ∈ Ioo 0 T,
          HasDerivAt Q (A t * Q t + Q t * (A t)ᵀ - overForcingOp B P κ t (Q t)) t) := by rfl

/-- Shifted generator `A(t) - (1 / 2) κ(t) I` for the over-approximating Lyapunov FVP
(`eq: ellipsoidal approx: over-approx BRS proof 0`, `text/LTV_reachability.tex:356-359`). -/
noncomputable def overApproxShiftA {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (κ : ℝ → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A t - ((1 : ℝ) / 2 * κ t) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Function-level unfolding of `overApproxShiftA`. -/
theorem overApproxShiftA_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (κ : ℝ → ℝ) :
    overApproxShiftA A κ = fun t ↦ A t - ((1 : ℝ) / 2 * κ t) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  by rfl

@[simp, grind =]
theorem overApproxShiftA_apply {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (κ : ℝ → ℝ) (t : ℝ) :
    overApproxShiftA A κ t = A t - ((1 : ℝ) / 2 * κ t) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Explicit Duhamel center trajectory `q(t)` solving the over-approximating FVP on `[0, T]`. -/
noncomputable def overApproxCenter {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (p : EuclideanSpace ℝ (Fin m))
    (x_e : EuclideanSpace ℝ (Fin n)) (T t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (ltvPropagator A T t T).toEuclideanLin x_e -
    ∫ s in t..T, (ltvPropagator A T t s * B s).toEuclideanLin p

/-- Function-level unfolding of `overApproxCenter`. -/
theorem overApproxCenter_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (p : EuclideanSpace ℝ (Fin m))
    (x_e : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    overApproxCenter A B p x_e T = fun t ↦ (ltvPropagator A T t T).toEuclideanLin x_e -
      ∫ s in t..T, (ltvPropagator A T t s * B s).toEuclideanLin p := by rfl

@[simp, grind =]
theorem overApproxCenter_apply {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (p : EuclideanSpace ℝ (Fin m))
    (x_e : EuclideanSpace ℝ (Fin n)) (T t : ℝ) :
    overApproxCenter A B p x_e T t = (ltvPropagator A T t T).toEuclideanLin x_e -
      ∫ s in t..T, (ltvPropagator A T t s * B s).toEuclideanLin p := by rfl

/-- Explicit Duhamel shape matrix trajectory `Q(t)` solving the over-approximating FVP on `[0, T]`
(`eq: ellipsoidal approx: over-approx BRS proof 1`, `text/LTV_reachability.tex:361-364`). -/
noncomputable def overApproxShape {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (X_e : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ → ℝ) (T t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let Φ := ltvPropagator (overApproxShiftA A κ) T
  Φ t T * X_e * (Φ t T)ᵀ + ∫ s in t..T, (κ s)⁻¹ • (Φ t s * B s * P * (B s)ᵀ * (Φ t s)ᵀ)

/-- Function-level unfolding of `overApproxShape`. -/
theorem overApproxShape_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (X_e : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ → ℝ) (T : ℝ) :
    overApproxShape A B P X_e κ T = fun t ↦
      let Φ := ltvPropagator (overApproxShiftA A κ) T
      Φ t T * X_e * (Φ t T)ᵀ +
        ∫ s in t..T, (κ s)⁻¹ • (Φ t s * B s * P * (B s)ᵀ * (Φ t s)ᵀ) := by rfl

@[simp, grind =]
theorem overApproxShape_apply {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (X_e : Matrix (Fin n) (Fin n) ℝ) (κ : ℝ → ℝ) (T t : ℝ) :
    overApproxShape A B P X_e κ T t =
      let Φ := ltvPropagator (overApproxShiftA A κ) T
      Φ t T * X_e * (Φ t T)ᵀ +
        ∫ s in t..T, (κ s)⁻¹ • (Φ t s * B s * P * (B s)ᵀ * (Φ t s)ᵀ) := by rfl

end OverApproxFVP

/-! ### 2. Theorem 6(a): Existence, Uniqueness, and Positive Definiteness -/

section Theorem6a

private lemma continuousOn_overApproxShiftA {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {κ : ℝ → ℝ} {T : ℝ} (hA : ContinuousOn A (Icc 0 T)) (hκ : ContinuousOn κ (Icc 0 T)) :
    ContinuousOn (overApproxShiftA A κ) (Icc 0 T) := by
  rw [overApproxShiftA_def]; exact hA.sub ((continuousOn_const.mul hκ).smul continuousOn_const)

private lemma continuousOn_overApproxCenter_integrand {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (p : EuclideanSpace ℝ (Fin m)) {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) :
    ContinuousOn (fun s ↦ (ltvPropagator A T T s * B s).toEuclideanLin p) (Icc 0 T) :=
  ((toEuclideanCLMNM n m).continuous.comp_continuousOn (continuousOn_matrix_mul
    ((continuous_ltvPropagator hT hA).comp (continuous_const.prodMk continuous_id)).continuousOn
    hB)).clm_apply continuousOn_const

private lemma continuousOn_overApproxShape_integrand {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (P : Matrix (Fin m) (Fin m) ℝ) {κ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hκ : ContinuousOn κ (Icc 0 T)) (hκ_pos : ∀ s ∈ Icc 0 T, 0 < κ s) (t : ℝ) :
    let Φ := ltvPropagator (overApproxShiftA A κ) T
    ContinuousOn (fun s ↦ (κ s)⁻¹ • (Φ t s * B s * P * (B s)ᵀ * (Φ t s)ᵀ)) (Icc 0 T) := by
  intro Φ
  have hΦ : Continuous fun s ↦ Φ t s :=
    (continuous_ltvPropagator hT (continuousOn_overApproxShiftA hA hκ)).comp
      (continuous_const.prodMk continuous_id)
  have hinvκ := hκ.inv₀ fun s hs ↦ (hκ_pos s hs).ne'
  have hΦ_t : Continuous fun s ↦ (Φ t s)ᵀ := (transposeCLM n).continuous.comp hΦ
  exact hinvκ.smul (continuousOn_matrix_mul (continuousOn_matrix_mul (continuousOn_matrix_mul
    (continuousOn_matrix_mul hΦ.continuousOn hB)
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ P) (Icc 0 T)))
    (continuousOn_matrix_transpose hB)) hΦ_t.continuousOn)

private lemma overApproxCenter_eq_factored {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {p : EuclideanSpace ℝ (Fin m)}
    {x_e : EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let g_ext := TauCeti.extendIcc 0 T hT
      fun s ↦ (ltvPropagator A T T s * B s).toEuclideanLin p
    overApproxCenter A B p x_e T t =
      (ltvPropagator A T t T).toEuclideanLin (x_e - ∫ s in t..T, g_ext s) := by
  intro g_ext
  have hg_cont := TauCeti.continuous_extendIcc_of_continuousOn hT
    (continuousOn_overApproxCenter_integrand p hT hA hB)
  have hint_eq : ∫ s in t..T, (ltvPropagator A T t s * B s).toEuclideanLin p =
      (ltvPropagator A T t T).toEuclideanLin (∫ s in t..T, g_ext s) := by
    rw [show ∫ s in t..T, (ltvPropagator A T t s * B s).toEuclideanLin p =
        ∫ s in t..T, toEuclideanCLMMap n (ltvPropagator A T t T) (g_ext s) from
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht.2] at hs
        change (ltvPropagator A T t s * B s).toEuclideanLin p =
          (ltvPropagator A T t T).toEuclideanLin (g_ext s)
        dsimp only [g_ext]
        rw [TauCeti.extendIcc_of_mem hT _ (Icc_subset_Icc_left ht.1 hs), ← toEuclideanLin_mul,
          ← Matrix.mul_assoc, ltvPropagator_mul hT hA t T s],
      (toEuclideanCLMMap n (ltvPropagator A T t T)).intervalIntegral_comp_comm
        (hg_cont.intervalIntegrable t T)]
    rfl
  rw [overApproxCenter_apply, hint_eq, map_sub]

private lemma overApproxShape_eq_factored {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
    {X_e : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hκ : ContinuousOn κ (Icc 0 T)) (hκ_pos : ∀ s ∈ Icc 0 T, 0 < κ s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let Φ := ltvPropagator (overApproxShiftA A κ) T
    let G_ext := TauCeti.extendIcc 0 T hT
      fun s ↦ (κ s)⁻¹ • (Φ T s * B s * P * (B s)ᵀ * (Φ T s)ᵀ)
    overApproxShape A B P X_e κ T t = Φ t T * (X_e + ∫ s in t..T, G_ext s) * (Φ t T)ᵀ := by
  intro Φ G_ext
  have hAκ := continuousOn_overApproxShiftA hA hκ
  have hG_cont := TauCeti.continuous_extendIcc_of_continuousOn hT
    (continuousOn_overApproxShape_integrand P hT hA hB hκ hκ_pos T)
  let L := ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) (Φ t T) (Φ t T)ᵀ
  have hint_eq : ∫ s in t..T, (κ s)⁻¹ • (Φ t s * B s * P * (B s)ᵀ * (Φ t s)ᵀ) =
      Φ t T * (∫ s in t..T, G_ext s) * (Φ t T)ᵀ := by
    rw [show ∫ s in t..T, (κ s)⁻¹ • (Φ t s * B s * P * (B s)ᵀ * (Φ t s)ᵀ) =
        ∫ s in t..T, L (G_ext s) from intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht.2] at hs
      change (κ s)⁻¹ • (Φ t s * B s * P * (B s)ᵀ * (Φ t s)ᵀ) = Φ t T * G_ext s * (Φ t T)ᵀ
      dsimp only [G_ext]
      rw [TauCeti.extendIcc_of_mem hT _ (Icc_subset_Icc_left ht.1 hs), Matrix.mul_smul,
        Matrix.smul_mul]
      have hΦ_mul : Φ t T * Φ T s = Φ t s := ltvPropagator_mul hT hAκ t T s
      congr 1; rw [← hΦ_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc],
      L.intervalIntegral_comp_comm (hG_cont.intervalIntegrable t T)]
    rfl
  rw [overApproxShape_apply]; dsimp only; rw [hint_eq, Matrix.mul_add, Matrix.add_mul]

private lemma posDef_overApproxShape {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
    {X_e : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hX_e : X_e.PosDef) (hκ : ContinuousOn κ (Icc 0 T))
    (hκ_pos : ∀ s ∈ Icc 0 T, 0 < κ s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (overApproxShape A B P X_e κ T t).PosDef := by
  let Φ := ltvPropagator (overApproxShiftA A κ) T
  have hAκ := continuousOn_overApproxShiftA hA hκ
  have hterm1 : (Φ t T * X_e * (Φ t T)ᵀ).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hX_e.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr
        (isUnit_ltvPropagator hT hAκ t T))
  let F : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s ↦ (κ s)⁻¹ • (Φ t s * B s * P * (B s)ᵀ * (Φ t s)ᵀ)
  have hF_int : IntervalIntegrable F volume t T :=
    ((continuousOn_overApproxShape_integrand P hT hA hB hκ hκ_pos t).mono
      (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
  let S : Matrix (Fin n) (Fin n) ℝ := ∫ s in t..T, F s
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      show Sᵀ = ∫ s in t..T, (F s)ᵀ from
        ((transposeCLM n).intervalIntegral_comp_comm hF_int).symm]
    have hP_symm : Pᵀ = P := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [F, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP_symm, Matrix.mul_assoc]
  have hS_psd : S.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hS_herm, fun v ↦ ?_⟩
    change 0 ≤ dotMulVecCLM n v S
    rw [((dotMulVecCLM n v).intervalIntegral_comp_comm hF_int).symm]
    refine intervalIntegral.integral_nonneg ht.2 fun s hs ↦ ?_
    have hM : (Φ t s * B s * P * (B s)ᵀ * (Φ t s)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.mul_assoc] using hP.posSemidef.mul_mul_conjTranspose_same (Φ t s * B s)
    exact (hM.smul (inv_pos.mpr
      (hκ_pos s (Icc_subset_Icc_left ht.1 hs))).le).dotProduct_mulVec_nonneg v
  rw [overApproxShape_apply]; exact hterm1.add_posSemidef hS_psd

/-- **Theorem 6(a)** (`theorem: ellipsoidal approx: over-approx BRS`, assertion (a),
`text/LTV_reachability.tex:342-366`): for `0 < T`, continuous `A, B, κ` with `κ > 0`, and
positive-definite `P, X_e`, the Duhamel pair `(overApproxCenter A B p x_e T, overApproxShape A B P
X_e κ T)` is the unique solution to `IsOverApproxFVP` on `[0, T]`, and satisfies
`(overApproxShape A B P X_e κ T t).PosDef` for all `t ∈ [0, T]`. -/
theorem existsUnique_overApproxFVP {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {κ : ℝ → ℝ}
    (hT : 0 < T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hX_e : X_e.PosDef)
    (hκ_cont : ContinuousOn κ (Icc 0 T)) (hκ_pos : ∀ t ∈ Icc 0 T, 0 < κ t) :
    IsOverApproxFVP A B p P x_e X_e T κ
        (overApproxCenter A B p x_e T) (overApproxShape A B P X_e κ T) ∧
      ∀ (q : ℝ → EuclideanSpace ℝ (Fin n)) (Q : ℝ → Matrix (Fin n) (Fin n) ℝ),
        IsOverApproxFVP A B p P x_e X_e T κ q Q →
          ∀ t ∈ Icc 0 T,
            q t = overApproxCenter A B p x_e T t ∧ Q t = overApproxShape A B P X_e κ T t := by
  have hT_nn := hT.le; have hAκ := continuousOn_overApproxShiftA hA hκ_cont
  let q_star := overApproxCenter A B p x_e T; let Q_star := overApproxShape A B P X_e κ T
  let Φ_A := ltvPropagator A T; let Φ_κ := ltvPropagator (overApproxShiftA A κ) T
  let g_ext := TauCeti.extendIcc 0 T hT_nn fun s ↦ (Φ_A T s * B s).toEuclideanLin p
  have hg_cont := TauCeti.continuous_extendIcc_of_continuousOn hT_nn
    (continuousOn_overApproxCenter_integrand p hT_nn hA hB)
  let k_q : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x_e - ∫ s in t..T, g_ext s
  have hk_q_deriv : ∀ t : ℝ, HasDerivAt k_q (g_ext t) t := fun t ↦
    ((intervalIntegral.integral_hasDerivAt_left (hg_cont.intervalIntegrable t T)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).const_sub
      x_e).congr_deriv (neg_neg _)
  have hk_q_cont : Continuous k_q :=
    continuous_iff_continuousAt.mpr fun t ↦ (hk_q_deriv t).continuousAt
  have hq_fact : EqOn q_star (fun t ↦ (Φ_A t T).toEuclideanLin (k_q t)) (Icc 0 T) :=
    fun _ ht ↦ overApproxCenter_eq_factored hT_nn hA hB ht
  have hq_cont : ContinuousOn q_star (Icc 0 T) :=
    (((toEuclideanCLMMap n).continuous.comp ((continuous_ltvPropagator hT_nn hA).comp
      (continuous_id.prodMk continuous_const))).clm_apply hk_q_cont).continuousOn.congr hq_fact
  have hq_term : q_star T = x_e := by
    dsimp only [q_star]
    rw [overApproxCenter_apply, ltvPropagator_self hT_nn hA T, toEuclideanLin_one]; simp
  have hq_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt q_star ((A t).toEuclideanLin (q_star t) + (B t).toEuclideanLin p) t := by
    intro t ht; have htIcc := Ioo_subset_Icc_self ht
    have hΦ_d := hasDerivAt_toEuclideanCLM (hasDerivAt_ltvPropagator_left hT_nn hA htIcc T)
    refine ((hΦ_d.clm_apply (hk_q_deriv t)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ hs ↦
        hq_fact (Ioo_subset_Icc_self hs))).congr_deriv ?_
    have hq_t : q_star t = (Φ_A t T).toEuclideanLin (k_q t) := hq_fact htIcc
    change (A t * Φ_A t T).toEuclideanLin (k_q t) + (Φ_A t T).toEuclideanLin (g_ext t) =
      (A t).toEuclideanLin (q_star t) + (B t).toEuclideanLin p
    dsimp only [g_ext]; rw [TauCeti.extendIcc_of_mem hT_nn _ htIcc, toEuclideanLin_mul,
      ← hq_t, ← toEuclideanLin_mul, ← Matrix.mul_assoc,
      ltvPropagator_mul_swap hT_nn hA t T, Matrix.one_mul]
  let G_ext := TauCeti.extendIcc 0 T hT_nn
    fun s ↦ (κ s)⁻¹ • (Φ_κ T s * B s * P * (B s)ᵀ * (Φ_κ T s)ᵀ)
  have hG_cont := TauCeti.continuous_extendIcc_of_continuousOn hT_nn
    (continuousOn_overApproxShape_integrand P hT_nn hA hB hκ_cont hκ_pos T)
  let K_Q : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ X_e + ∫ s in t..T, G_ext s
  have hK_Q_deriv : ∀ t : ℝ, HasDerivAt K_Q (-G_ext t) t := fun t ↦
    ((intervalIntegral.integral_hasDerivAt_left (hG_cont.intervalIntegrable t T)
      (hG_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hG_cont.continuousAt).const_add
      X_e).congr_deriv rfl
  have hK_Q_cont : Continuous K_Q :=
    continuous_iff_continuousAt.mpr fun t ↦ (hK_Q_deriv t).continuousAt
  have hQ_fact : EqOn Q_star (fun t ↦ Φ_κ t T * K_Q t * (Φ_κ t T)ᵀ) (Icc 0 T) :=
    fun _ ht ↦ overApproxShape_eq_factored hT_nn hA hB hκ_cont hκ_pos ht
  have hQ_cont : ContinuousOn Q_star (Icc 0 T) := by
    have hΦ : Continuous fun t ↦ Φ_κ t T :=
      (continuous_ltvPropagator hT_nn hAκ).comp (continuous_id.prodMk continuous_const)
    exact ((hΦ.matrix_mul hK_Q_cont).matrix_mul
      ((transposeCLM n).continuous.comp hΦ)).continuousOn.congr hQ_fact
  have hQ_pd : ∀ t ∈ Icc 0 T, (Q_star t).PosDef :=
    fun _ ht ↦ posDef_overApproxShape hT_nn hA hB hP hX_e hκ_cont hκ_pos ht
  have hQ_term : Q_star T = X_e := by
    dsimp only [Q_star]; rw [overApproxShape_apply]; dsimp only
    rw [ltvPropagator_self hT_nn hAκ T]; simp
  have hQ_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt Q_star (A t * Q_star t + Q_star t * (A t)ᵀ -
        overForcingOp B P κ t (Q_star t)) t := by
    intro t ht; have htIcc := Ioo_subset_Icc_self ht
    have hΦ_d := hasDerivAt_ltvPropagator_left hT_nn hAκ htIcc T
    refine (((hΦ_d.mul (hK_Q_deriv t)).mul (hasDerivAt_transpose hΦ_d)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ hs ↦
        hQ_fact (Ioo_subset_Icc_self hs))).congr_deriv ?_
    have hmid : Φ_κ t T * (-G_ext t) * (Φ_κ t T)ᵀ = -((κ t)⁻¹ • (B t * P * (B t)ᵀ)) := by
      dsimp only [G_ext]; rw [TauCeti.extendIcc_of_mem hT_nn _ htIcc, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 2
      have hswap := ltvPropagator_mul_swap hT_nn hAκ t T
      have hswapT : (Φ_κ T t)ᵀ * (Φ_κ t T)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hswap, Matrix.transpose_one]
      rw [show Φ_κ t T * (Φ_κ T t * B t * P * (B t)ᵀ * (Φ_κ T t)ᵀ) * (Φ_κ t T)ᵀ =
          (Φ_κ t T * Φ_κ T t) * (B t * P * (B t)ᵀ) * ((Φ_κ T t)ᵀ * (Φ_κ t T)ᵀ) by
        simp only [Matrix.mul_assoc], hswap, hswapT, Matrix.one_mul, Matrix.mul_one]
    have hQ_t : Q_star t = Φ_κ t T * K_Q t * (Φ_κ t T)ᵀ := hQ_fact htIcc
    dsimp only [Pi.mul_apply]
    rw [show ltvPropagator (overApproxShiftA A κ) T = Φ_κ from rfl, Matrix.transpose_mul,
      Matrix.add_mul, show overApproxShiftA A κ t * Φ_κ t T * K_Q t * (Φ_κ t T)ᵀ +
        Φ_κ t T * (-G_ext t) * (Φ_κ t T)ᵀ +
        Φ_κ t T * K_Q t * ((Φ_κ t T)ᵀ * (overApproxShiftA A κ t)ᵀ) =
        overApproxShiftA A κ t * (Φ_κ t T * K_Q t * (Φ_κ t T)ᵀ) +
          (Φ_κ t T * K_Q t * (Φ_κ t T)ᵀ) * (overApproxShiftA A κ t)ᵀ +
          Φ_κ t T * (-G_ext t) * (Φ_κ t T)ᵀ by simp only [Matrix.mul_assoc]; abel,
      ← hQ_t, hmid, overForcingOp_apply, overApproxShiftA_apply, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_add_sub_comm,
      ← add_smul, show (1 : ℝ) / 2 * κ t + 1 / 2 * κ t = κ t by ring]
    abel
  refine ⟨⟨hq_cont, hQ_cont, hQ_pd, hq_term, hQ_term, hq_deriv, hQ_deriv⟩, fun q Q hFVP ↦ ?_⟩
  rcases hFVP with ⟨hq'_cont, hQ'_cont, _, hq'_term, hQ'_term, hq'_deriv, hQ'_deriv⟩
  have hq_uniq : ∀ t ∈ Icc 0 T, q t = q_star t := by
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (Φ_A T t).toEuclideanLin (q t - q_star t)
    have hz_cont : ContinuousOn z (Icc 0 T) :=
      ((toEuclideanCLMMap n).continuous.comp ((continuous_ltvPropagator hT_nn hA).comp
        (continuous_const.prodMk continuous_id))).continuousOn.clm_apply (hq'_cont.sub hq_cont)
    have hz_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt z 0 t := fun t ht ↦ by
      have hdiff_d : HasDerivAt (fun τ ↦ q τ - q_star τ)
          ((A t).toEuclideanLin (q t - q_star t)) t :=
        ((hq'_deriv t ht).sub (hq_deriv t ht)).congr_deriv (by rw [map_sub]; abel)
      refine ((hasDerivAt_toEuclideanCLM (hasDerivAt_ltvPropagator_right hT_nn hA T
        (Ioo_subset_Icc_self ht))).clm_apply hdiff_d).congr_deriv ?_
      change (-(Φ_A T t * A t)).toEuclideanLin (q t - q_star t) +
        (Φ_A T t).toEuclideanLin ((A t).toEuclideanLin (q t - q_star t)) = 0
      rw [map_neg, LinearMap.neg_apply, toEuclideanLin_mul, neg_add_cancel]
    intro t ht
    have hmul := congrArg (Φ_A t T).toEuclideanLin
      ((eq_of_continuousOn_Icc_of_hasDerivAt_zero hz_cont hz_deriv t ht).trans
        (show z T = 0 by simp [z, hq'_term, hq_term]))
    rw [← toEuclideanLin_mul, ltvPropagator_mul_swap hT_nn hA t T, toEuclideanLin_one,
      LinearMap.id_apply, map_zero] at hmul
    exact sub_eq_zero.mp hmul
  have hQ_uniq : ∀ t ∈ Icc 0 T, Q t = Q_star t := by
    let Z : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ Φ_κ T t * (Q t - Q_star t) * (Φ_κ T t)ᵀ
    have hΦ : Continuous fun t ↦ Φ_κ T t :=
      (continuous_ltvPropagator hT_nn hAκ).comp (continuous_const.prodMk continuous_id)
    have hZ_cont : ContinuousOn Z (Icc 0 T) := continuousOn_matrix_mul
      (continuousOn_matrix_mul hΦ.continuousOn (hQ'_cont.sub hQ_cont))
      ((transposeCLM n).continuous.comp hΦ).continuousOn
    have hZ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt Z 0 t := fun t ht ↦ by
      have hΦ_d := hasDerivAt_ltvPropagator_right hT_nn hAκ T (Ioo_subset_Icc_self ht)
      have hΔ_d : HasDerivAt (fun τ ↦ Q τ - Q_star τ) (overApproxShiftA A κ t * (Q t - Q_star t) +
          (Q t - Q_star t) * (overApproxShiftA A κ t)ᵀ) t := by
        refine ((hQ'_deriv t ht).sub (hQ_deriv t ht)).congr_deriv ?_
        have half_sum : ∀ M : Matrix (Fin n) (Fin n) ℝ,
            ((1 : ℝ) / 2 * κ t) • M + ((1 : ℝ) / 2 * κ t) • M = κ t • M := fun M ↦ by
          rw [← add_smul]; congr 1; ring
        simp only [overForcingOp_apply, overApproxShiftA_apply, Matrix.transpose_sub,
          Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_sub, Matrix.one_mul, Matrix.mul_one]
        rw [← half_sum (Q t), ← half_sum (Q_star t)]; abel
      refine ((hΦ_d.mul hΔ_d).mul (hasDerivAt_transpose hΦ_d)).congr_deriv ?_
      dsimp only [Pi.mul_apply]
      simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    intro t ht
    have hmul := congrArg (fun M ↦ Φ_κ t T * M * (Φ_κ t T)ᵀ)
      ((eq_of_continuousOn_Icc_of_hasDerivAt_zero hZ_cont hZ_deriv t ht).trans
        (show Z T = 0 by simp [Z, hQ'_term, hQ_term]))
    have h1 := ltvPropagator_mul_swap hT_nn hAκ t T
    have h2 : (Φ_κ T t)ᵀ * (Φ_κ t T)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    rw [show Φ_κ t T * (Φ_κ T t * (Q t - Q_star t) * (Φ_κ T t)ᵀ) * (Φ_κ t T)ᵀ =
        (Φ_κ t T * Φ_κ T t) * (Q t - Q_star t) * ((Φ_κ T t)ᵀ * (Φ_κ t T)ᵀ) by
      simp only [Matrix.mul_assoc], h1, h2, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul] at hmul
    exact sub_eq_zero.mp hmul
  exact fun t ht ↦ ⟨hq_uniq t ht, hQ_uniq t ht⟩

end Theorem6a

/-! ### 3. Ellipsoid Quadratic Calculus and Theorem 6(b) -/

section Theorem6b

private lemma contDiffOn_ellipsoidQuad_of_isOverApproxFVP {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {κ : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin n)}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hκ : ContinuousOn κ (Icc 0 T)) (hκ_pos : ∀ t ∈ Icc 0 T, 0 < κ t)
    (hFVP : IsOverApproxFVP A B p P x_e X_e T κ q Q) :
    ContinuousOn (Function.uncurry fun t x ↦ ellipsoidQuad (q t) (Q t) x)
        (Icc 0 T ×ˢ Set.univ) ∧
      ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ ellipsoidQuad (q t) (Q t) x)
        (Ioo 0 T ×ˢ Set.univ) := by
  rcases hFVP with ⟨hq_cont, hQ_cont, hQ_pd, _, _, hq_deriv, hQ_deriv⟩
  have hQinv_cont := continuousOn_matrix_inv hQ_cont fun t ht ↦ (hQ_pd t ht).isUnit
  have hcont : ContinuousOn (Function.uncurry fun t x ↦ ellipsoidQuad (q t) (Q t) x)
      (Icc 0 T ×ˢ Set.univ) := by
    let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc 0 T ×ˢ Set.univ
    have hdiff := (continuousOn_snd : ContinuousOn Prod.snd S).sub
      (hq_cont.comp (s := S) continuousOn_fst fun _ hr ↦ hr.1)
    have hL := ((toEuclideanCLMMap n).continuous.comp_continuousOn hQinv_cont).comp
      (s := S) continuousOn_fst fun _ hr ↦ hr.1
    exact ((continuous_inner.comp_continuousOn (hdiff.prodMk (hL.clm_apply hdiff))).sub
      (continuousOn_const (c := (1 : ℝ)))).congr fun _ _ ↦ by
        simp [Function.uncurry, ellipsoidQuad_apply, toEuclideanCLMMap, toEuclideanCLMNM]
  have hq'_cont : ContinuousOn
      (fun t ↦ (A t).toEuclideanLin (q t) + (B t).toEuclideanLin p) (Ioo 0 T) := by
    have h1 := ((toEuclideanCLMMap n).continuous.comp_continuousOn
      (hA.mono Ioo_subset_Icc_self)).clm_apply (hq_cont.mono Ioo_subset_Icc_self)
    have h2 := ((toEuclideanCLMNM n m).continuous.comp_continuousOn
      (hB.mono Ioo_subset_Icc_self)).clm_apply (continuousOn_const (c := p))
    exact (continuous_add.comp_continuousOn (h1.prodMk h2)).congr fun _ _ ↦ rfl
  have hQ'_cont : ContinuousOn
      (fun t ↦ A t * Q t + Q t * (A t)ᵀ - overForcingOp B P κ t (Q t)) (Ioo 0 T) := by
    have hAI := hA.mono Ioo_subset_Icc_self; have hBI := hB.mono Ioo_subset_Icc_self
    have hQI := hQ_cont.mono Ioo_subset_Icc_self; have hκI := hκ.mono Ioo_subset_Icc_self
    have hBPBt := continuousOn_matrix_mul (continuousOn_matrix_mul hBI
      (continuousOn_const (c := P))) (continuousOn_matrix_transpose hBI)
    have hR := ((hκI.inv₀ fun t ht ↦ (hκ_pos t (Ioo_subset_Icc_self ht)).ne').smul hBPBt).add
      (hκI.smul hQI)
    exact ((continuousOn_matrix_mul hAI hQI).add
      (continuousOn_matrix_mul hQI (continuousOn_matrix_transpose hAI))).sub
        (hR.congr fun _ _ ↦ rfl)
  have hQinv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun τ ↦ (Q τ)⁻¹)
      (-(Q t)⁻¹ * (A t * Q t + Q t * (A t)ᵀ - overForcingOp B P κ t (Q t)) * (Q t)⁻¹) t :=
    fun t ht ↦ hasDerivAt_matrix_inv (hQ_pd t (Ioo_subset_Icc_self ht)).isUnit (hQ_deriv t ht)
  have hQinv_deriv_cont : ContinuousOn
      (fun t ↦ -(Q t)⁻¹ * (A t * Q t + Q t * (A t)ᵀ - overForcingOp B P κ t (Q t)) * (Q t)⁻¹)
      (Ioo 0 T) :=
    continuousOn_matrix_mul (continuousOn_matrix_mul
      (hQinv_cont.mono Ioo_subset_Icc_self).neg hQ'_cont) (hQinv_cont.mono Ioo_subset_Icc_self)
  have hq_c1 := contDiffOn_one_Ioo_of_hasDerivAt hq_deriv hq'_cont
  have hQinv_c1 := contDiffOn_one_Ioo_of_hasDerivAt hQinv_deriv hQinv_deriv_cont
  have hc1 : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ ellipsoidQuad (q t) (Q t) x)
      (Ioo 0 T ×ˢ Set.univ) := by
    let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Ioo 0 T ×ˢ Set.univ
    have hdiff := (contDiff_snd.contDiffOn : ContDiffOn ℝ 1 Prod.snd S).sub
      (hq_c1.comp (s := S) contDiff_fst.contDiffOn fun _ hr ↦ hr.1)
    have hL := (toEuclideanCLMMap n).contDiff.comp_contDiffOn
      (hQinv_c1.comp (s := S) contDiff_fst.contDiffOn fun _ hr ↦ hr.1)
    exact ((hdiff.inner ℝ (hL.clm_apply hdiff)).sub
      (contDiffOn_const (c := (1 : ℝ)))).congr fun _ _ ↦ by
        simp [Function.uncurry, ellipsoidQuad_apply, toEuclideanCLMMap, toEuclideanCLMNM]
  exact ⟨hcont, hc1⟩

private lemma hasDerivAt_ellipsoidQuad_time {n : ℕ} {q : ℝ → EuclideanSpace ℝ (Fin n)}
    {q'_t : EuclideanSpace ℝ (Fin n)} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Q'_t : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hQt : (Q t).PosDef) (hq : HasDerivAt q q'_t t) (hQ : HasDerivAt Q Q'_t t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun τ ↦ ellipsoidQuad (q τ) (Q τ) x)
      (-((2 : ℝ) * ⟪q'_t, (Q t)⁻¹.toEuclideanLin (x - q t)⟫_ℝ +
        ⟪x - q t, ((Q t)⁻¹ * Q'_t * (Q t)⁻¹).toEuclideanLin (x - q t)⟫_ℝ)) t := by
  have hdiff := hq.const_sub x
  have hMv := (hasDerivAt_toEuclideanCLM (hasDerivAt_matrix_inv hQt.isUnit hQ)).clm_apply hdiff
  refine (((hdiff.inner ℝ hMv).const_add (-1 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ by
      simp [ellipsoidQuad_apply, toEuclideanCLMMap, toEuclideanCLMNM]; ring)).congr_deriv ?_
  have hQinv_symm : ((Q t)⁻¹)ᵀ = (Q t)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQt.inv.isHermitian.eq
  have hadj : ⟪x - q t, (Q t)⁻¹.toEuclideanLin (-q'_t)⟫_ℝ =
      -⟪q'_t, (Q t)⁻¹.toEuclideanLin (x - q t)⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_transpose, hQinv_symm, real_inner_comm, inner_neg_left]
  change ⟪x - q t, (-(Q t)⁻¹ * Q'_t * (Q t)⁻¹).toEuclideanLin (x - q t) +
      (Q t)⁻¹.toEuclideanLin (-q'_t)⟫_ℝ + ⟪-q'_t, (Q t)⁻¹.toEuclideanLin (x - q t)⟫_ℝ = _
  rw [inner_add_right, hadj, Matrix.neg_mul, Matrix.neg_mul, map_neg, LinearMap.neg_apply,
    inner_neg_right, inner_neg_left]; ring

private lemma hasFDerivAt_ellipsoidQuad_space {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ ellipsoidQuad q Q y)
      (innerSL ℝ ((2 : ℝ) • Q⁻¹.toEuclideanLin (x - q))) x := by
  have hdiff := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const q
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ toEuclideanCLMMap n Q⁻¹ (y - q))
      (toEuclideanCLMMap n Q⁻¹) x := by
    have hcomp := (toEuclideanCLMMap n Q⁻¹).hasFDerivAt.comp x hdiff
    rwa [ContinuousLinearMap.comp_id] at hcomp
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.inv.isHermitian.eq
  refine (((hdiff.inner ℝ hL).sub (hasFDerivAt_const (1 : ℝ) x)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by
      simp [ellipsoidQuad_apply, toEuclideanCLMMap, toEuclideanCLMNM])).congr_fderiv ?_
  ext h
  rw [sub_apply, zero_apply, sub_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial]
  change ⟪x - q, Q⁻¹.toEuclideanLin h⟫_ℝ + ⟪h, Q⁻¹.toEuclideanLin (x - q)⟫_ℝ = _
  rw [inner_toEuclideanLin_eq_transpose, hQinv_symm,
    real_inner_comm h (Q⁻¹.toEuclideanLin (x - q))]; ring

private lemma gradient_ellipsoidQuad {n : ℕ} (q : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y ↦ ellipsoidQuad q Q y) x = (2 : ℝ) • Q⁻¹.toEuclideanLin (x - q) :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_ellipsoidQuad_space q hQ x)).gradient

private lemma hjbResidual_ellipsoidQuad_eq {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {κ : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin n)}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hFVP : IsOverApproxFVP A B p P x_e X_e T κ q Q)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    let w := ((CFC.sqrt (Q t))⁻¹).toEuclideanLin (x - q t)
    let Q_star := (CFC.sqrt (Q t))⁻¹ * B t * P * (B t)ᵀ * (CFC.sqrt (Q t))⁻¹
    Dynamics.hjbResidual (Dynamics.mayerHamiltonian (ltvField A B) (ellipsoidSet p P))
      (fun τ y ↦ ellipsoidQuad (q τ) (Q τ) y) t x =
      2 * ‖(CFC.sqrt Q_star).toEuclideanLin w‖ -
        ⟪w, ((κ t)⁻¹ • Q_star + κ t • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin w⟫_ℝ := by
  intro w Q_star
  rcases hFVP with ⟨_, _, hQ_pd, _, _, hq_deriv, hQ_deriv⟩
  have hQt := hQ_pd t (Ioo_subset_Icc_self ht)
  rw [Dynamics.hjbResidual_apply,
    (hasDerivAt_ellipsoidQuad_time hQt (hq_deriv t ht) (hQ_deriv t ht) x).deriv,
    gradient_ellipsoidQuad (q t) hQt x]
  let l : EuclideanSpace ℝ (Fin m) := (B t)ᵀ.toEuclideanLin ((Q t)⁻¹.toEuclideanLin (x - q t))
  have hH_eq :
      Dynamics.mayerHamiltonian (ltvField A B) (ellipsoidSet p P) t x
        ((2 : ℝ) • (Q t)⁻¹.toEuclideanLin (x - q t)) =
        -(2 : ℝ) * ⟪(Q t)⁻¹.toEuclideanLin (x - q t), (A t).toEuclideanLin x⟫_ℝ +
          2 * (⟪-l, p⟫_ℝ + √⟪l, P.toEuclideanLin l⟫_ℝ) := by
    have himg : ∀ u : EuclideanSpace ℝ (Fin m),
        ⟪-((2 : ℝ) • (Q t)⁻¹.toEuclideanLin (x - q t)), ltvField A B t x u⟫_ℝ =
          -(2 : ℝ) * ⟪(Q t)⁻¹.toEuclideanLin (x - q t), (A t).toEuclideanLin x⟫_ℝ +
            2 * ⟪-l, u⟫_ℝ := fun u ↦ by
      have hb : ⟪(Q t)⁻¹.toEuclideanLin (x - q t), (B t).toEuclideanLin u⟫_ℝ = ⟪l, u⟫_ℝ :=
        inner_toEuclideanLin_eq_transpose _ _ _
      rw [ltvField_apply, inner_add_right, inner_neg_left, inner_neg_left, inner_smul_left,
        inner_smul_left, starRingEnd_apply, star_trivial, hb, inner_neg_left]; ring
    have hgr : IsGreatest
        ((fun u ↦ ⟪-((2 : ℝ) • (Q t)⁻¹.toEuclideanLin (x - q t)), ltvField A B t x u⟫_ℝ) ''
          ellipsoidSet p P)
        (-(2 : ℝ) * ⟪(Q t)⁻¹.toEuclideanLin (x - q t), (A t).toEuclideanLin x⟫_ℝ +
          2 * ⟪-l, ellipsoidMaximizer p P l⟫_ℝ) := by
      refine ⟨⟨ellipsoidMaximizer p P l, ellipsoidMaximizer_mem_ellipsoidSet p hP l, himg _⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩; dsimp only; rw [himg u]
      linarith [inner_neg_le_ellipsoidMaximizer p hP l hu]
    rw [Dynamics.mayerHamiltonian_apply, hgr.csSup_eq,
      inner_neg_ellipsoidMaximizer_eq_sqrt p hP l]
  rw [hH_eq]
  set v := x - q t; set z := (Q t)⁻¹.toEuclideanLin v
  have hQinv_symm : ((Q t)⁻¹)ᵀ = (Q t)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQt.inv.isHermitian.eq
  have hQQinv : Q t * (Q t)⁻¹ = 1 := Matrix.mul_nonsing_inv (Q t) hQt.det_pos.ne'.isUnit
  have hQinvQ : (Q t)⁻¹ * Q t = 1 := Matrix.nonsing_inv_mul (Q t) hQt.det_pos.ne'.isUnit
  have hA_term1 : ⟪v, ((Q t)⁻¹ * (A t * Q t) * (Q t)⁻¹).toEuclideanLin v⟫_ℝ =
      ⟪z, (A t).toEuclideanLin v⟫_ℝ := by
    rw [show (Q t)⁻¹ * (A t * Q t) * (Q t)⁻¹ = (Q t)⁻¹ * A t by
      simp only [Matrix.mul_assoc, hQQinv, Matrix.mul_one],
      toEuclideanLin_mul, inner_toEuclideanLin_eq_transpose, hQinv_symm]
  have hA_term2 : ⟪v, ((Q t)⁻¹ * (Q t * (A t)ᵀ) * (Q t)⁻¹).toEuclideanLin v⟫_ℝ =
      ⟪z, (A t).toEuclideanLin v⟫_ℝ := by
    rw [show (Q t)⁻¹ * (Q t * (A t)ᵀ) * (Q t)⁻¹ = (A t)ᵀ * (Q t)⁻¹ by
      rw [← Matrix.mul_assoc ((Q t)⁻¹), hQinvQ, Matrix.one_mul],
      toEuclideanLin_mul, inner_toEuclideanLin_eq_transpose, Matrix.transpose_transpose,
      real_inner_comm]
  have hA_cancel : 2 * ⟪(A t).toEuclideanLin (q t), z⟫_ℝ +
      (⟪z, (A t).toEuclideanLin v⟫_ℝ + ⟪z, (A t).toEuclideanLin v⟫_ℝ) -
      2 * ⟪z, (A t).toEuclideanLin x⟫_ℝ = 0 := by
    rw [show x = q t + v by simp [v], map_add, inner_add_right,
      real_inner_comm z ((A t).toEuclideanLin (q t))]; ring
  have hp_term : ⟪(B t).toEuclideanLin p, z⟫_ℝ = ⟪l, p⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_eq_transpose, real_inner_comm]
  have hQinv_sqrt := inv_sqrt_mul_inv_sqrt hQt
  have hz_w : (Q t)⁻¹.toEuclideanLin v = ((CFC.sqrt (Q t))⁻¹).toEuclideanLin w := by
    dsimp only [w]; rw [← toEuclideanLin_mul, ← hQinv_sqrt]
  have his_symm : ((CFC.sqrt (Q t))⁻¹)ᵀ = (CFC.sqrt (Q t))⁻¹ := (isSymm_inv_sqrt hQt).eq
  have hl_w : l = ((B t)ᵀ * (CFC.sqrt (Q t))⁻¹).toEuclideanLin w := by
    dsimp only [l]; rw [hz_w, ← toEuclideanLin_mul]
  have hQ_star_psd : Q_star.PosSemidef := by
    simpa only [Q_star, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      his_symm, Matrix.mul_assoc] using
      hP.posSemidef.mul_mul_conjTranspose_same ((CFC.sqrt (Q t))⁻¹ * B t)
  have hsqrt_l : √⟪l, P.toEuclideanLin l⟫_ℝ = ‖(CFC.sqrt Q_star).toEuclideanLin w‖ := by
    have hmat : ((B t)ᵀ * (CFC.sqrt (Q t))⁻¹)ᵀ = (CFC.sqrt (Q t))⁻¹ * B t := by
      rw [Matrix.transpose_mul, his_symm, Matrix.transpose_transpose]
    have hl_eq : ⟪l, P.toEuclideanLin l⟫_ℝ = ⟪w, Q_star.toEuclideanLin w⟫_ℝ := by
      rw [hl_w, ← toEuclideanLin_mul P _,
        ← Matrix.transpose_transpose ((B t)ᵀ * (CFC.sqrt (Q t))⁻¹),
        ← inner_toEuclideanLin_eq_transpose, Matrix.transpose_transpose, hmat,
        ← toEuclideanLin_mul]
      simp only [Q_star, Matrix.mul_assoc]
    rw [hl_eq, inner_toEuclideanLin_eq_norm_sqrt_sq hQ_star_psd, Real.sqrt_sq (norm_nonneg _)]
  have hR_split :
      ⟪v, ((Q t)⁻¹ * overForcingOp B P κ t (Q t) * (Q t)⁻¹).toEuclideanLin v⟫_ℝ =
        ⟪w, ((κ t)⁻¹ • Q_star + κ t • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin w⟫_ℝ := by
    have h1 : ⟪v, ((Q t)⁻¹ * B t * P * (B t)ᵀ * (Q t)⁻¹).toEuclideanLin v⟫_ℝ =
        ⟪w, Q_star.toEuclideanLin w⟫_ℝ := by
      rw [← hQinv_sqrt]; simp only [Q_star, Matrix.mul_assoc, toEuclideanLin_mul]
      rw [inner_toEuclideanLin_eq_transpose, his_symm]
    have h2 : ⟪v, (Q t)⁻¹.toEuclideanLin v⟫_ℝ =
        ⟪w, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin w⟫_ℝ := by
      rw [← hQinv_sqrt, toEuclideanLin_mul, inner_toEuclideanLin_eq_transpose, his_symm,
        toEuclideanLin_one, LinearMap.id_apply]
    rw [show (Q t)⁻¹ * overForcingOp B P κ t (Q t) * (Q t)⁻¹ =
        (κ t)⁻¹ • ((Q t)⁻¹ * B t * P * (B t)ᵀ * (Q t)⁻¹) + κ t • (Q t)⁻¹ by
      rw [overForcingOp_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, hQinvQ, Matrix.one_mul]; simp only [Matrix.mul_assoc]]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right, h1, h2]
  have hQ_mat_split :
      ⟪v, ((Q t)⁻¹ * (A t * Q t + Q t * (A t)ᵀ - overForcingOp B P κ t (Q t)) *
          (Q t)⁻¹).toEuclideanLin v⟫_ℝ =
        ⟪z, (A t).toEuclideanLin v⟫_ℝ + ⟪z, (A t).toEuclideanLin v⟫_ℝ -
          ⟪w, ((κ t)⁻¹ • Q_star + κ t • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin w⟫_ℝ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      inner_sub_right, inner_add_right, hA_term1, hA_term2, hR_split]
  rw [inner_add_left, hp_term, hQ_mat_split, hsqrt_l, inner_neg_left]; linarith [hA_cancel]

private lemma overApproxEllipsoidVal_continuousOn_and_subsol {n m n_q : ℕ} [NeZero n_q]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    {κ : Fin n_q → ℝ → ℝ}
    {q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n)}
    {Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) (hP : P.PosDef)
    (hκ_cont : ∀ i : Fin n_q, ContinuousOn (κ i) (Icc 0 T))
    (hκ_pos : ∀ i : Fin n_q, ∀ t ∈ Icc 0 T, 0 < κ i t)
    (hFVP : ∀ i : Fin n_q, IsOverApproxFVP A B p P x_e X_e T (κ i) (q i) (Q i)) :
    ContinuousOn (Function.uncurry (overApproxEllipsoidVal q Q)) (Icc 0 T ×ˢ Set.univ) ∧
      Dynamics.IsBackwardHJBViscositySubsolOn
        (Dynamics.mayerHamiltonian (ltvField A B) (ellipsoidSet p P))
        {r ∈ Ioo 0 T ×ˢ Set.univ | 0 < overApproxEllipsoidVal q Q r.1 r.2}
        (overApproxEllipsoidVal q Q) := by
  let v_under : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := overApproxEllipsoidVal q Q
  have hv_i := fun i ↦
    contDiffOn_ellipsoidQuad_of_isOverApproxFVP hA hB (hκ_cont i) (hκ_pos i) (hFVP i)
  have hv_cont : ContinuousOn (Function.uncurry v_under) (Icc 0 T ×ˢ Set.univ) :=
    (continuousOn_iSup_fin fun i ↦ (hv_i i).1).congr fun r _ ↦
      overApproxEllipsoidVal_apply q Q r.1 r.2
  have hv_sub : Dynamics.IsBackwardHJBViscositySubsolOn
      (Dynamics.mayerHamiltonian (ltvField A B) (ellipsoidSet p P))
      {r ∈ Ioo 0 T ×ˢ Set.univ | 0 < v_under r.1 r.2} v_under := by
    have hsub_sup := isBackwardHJBViscositySubsolOn_iSup
      (Dynamics.mayerHamiltonian (ltvField A B) (ellipsoidSet p P))
      (fun i ↦ (hv_i i).2) fun i r hr hr_pos ↦ ?_
    · convert hsub_sup using 1 <;> [ext r; ext t x] <;>
        simp [v_under, overApproxEllipsoidVal_apply]
    · rw [hjbResidual_ellipsoidQuad_eq hP (hFVP i) hr.1 r.2]
      rcases hFVP i with ⟨_, _, hQ_pd, _, _, _, _⟩
      have hQt := hQ_pd r.1 (Ioo_subset_Icc_self hr.1)
      set w := ((CFC.sqrt (Q i r.1))⁻¹).toEuclideanLin (r.2 - q i r.1)
      set Q_star := (CFC.sqrt (Q i r.1))⁻¹ * B r.1 * P * (B r.1)ᵀ * (CFC.sqrt (Q i r.1))⁻¹
      have hQ_star_psd : Q_star.PosSemidef := by
        simpa only [Q_star, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          (isSymm_inv_sqrt hQt).eq, Matrix.mul_assoc] using
          hP.posSemidef.mul_mul_conjTranspose_same ((CFC.sqrt (Q i r.1))⁻¹ * B r.1)
      have hw_gt : 1 ≤ ‖w‖ := by
        nlinarith [norm_nonneg w, show 1 < ‖w‖ ^ 2 by
          rwa [ellipsoidQuad_apply, inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq hQt, sub_pos] at
            hr_pos]
      linarith [norm_sqrt_le_half_inner_scaled hQ_star_psd
        (hκ_pos i r.1 (Ioo_subset_Icc_self hr.1)) hw_gt]
  exact ⟨hv_cont, hv_sub⟩

/-- **Theorem 6(b)** (`theorem: ellipsoidal approx: over-approx BRS`, assertion (b),
`text/LTV_reachability.tex:342-389`): for any finite nonempty family of over-approximating FVP
solutions `{(q i, Q i)}` on `[0, T]`, the intersection `⋂ i, ellipsoidSet (q i t) (Q i t)`
contains the backward reachable set `Dynamics.backwardReachableSet (ltvField A B)
(ellipsoidSet p P) t T (ellipsoidSet x_e X_e)` for every `t ∈ [0, T]`. -/
theorem brs_subset_overApprox_ltv {n m n_q : ℕ} [NeZero n_q]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    {κ : Fin n_q → ℝ → ℝ}
    {q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n)}
    {Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 < T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (_hX_e : X_e.PosDef)
    (hκ_cont : ∀ i : Fin n_q, ContinuousOn (κ i) (Icc 0 T))
    (hκ_pos : ∀ i : Fin n_q, ∀ t ∈ Icc 0 T, 0 < κ i t)
    (hFVP : ∀ i : Fin n_q, IsOverApproxFVP A B p P x_e X_e T (κ i) (q i) (Q i)) :
    ∀ t ∈ Icc 0 T,
      Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
          (ellipsoidSet x_e X_e) ⊆
        ⋂ i : Fin n_q, ellipsoidSet (q i t) (Q i t) := by
  obtain ⟨Lf, _, hflow⟩ := isControlFlowFieldOn_ltvField (U := ellipsoidSet p P) hT.le hA hB
  obtain ⟨hv_cont, hv_sub⟩ :=
    overApproxEllipsoidVal_continuousOn_and_subsol hA hB hP hκ_cont hκ_pos hFVP
  have hv_term : ∀ x : EuclideanSpace ℝ (Fin n),
      overApproxEllipsoidVal q Q T x = ellipsoidQuad x_e X_e x := fun x ↦ by
    have hconst : (fun i : Fin n_q ↦ ellipsoidQuad (q i T) (Q i T) x) =
        fun _ ↦ ellipsoidQuad x_e X_e x := by
      ext i; rcases hFVP i with ⟨_, _, _, hqT, hQT, _, _⟩; rw [hqT, hQT]
    simp only [overApproxEllipsoidVal_apply, hconst, ciSup_const]
  have hbrs := brs_subset_overApprox hflow (isCompact_ellipsoidSet p hP)
    (nonempty_ellipsoidSet p P) hv_cont hv_sub hv_term
    (fun _ hx ↦ mem_ellipsoidSet_iff_ellipsoidQuad_nonpos.mp hx)
  intro t ht; rw [iInter_ellipsoidSet_eq_sublevel]; exact hbrs t ht

/-- **Theorem 6 + Corollary 2 (recursive infeasibility for LTV over-approximation)**
(`corollary: approx reach: recursive infeasibility for over-approximate BRS`,
`text/LTV_reachability.tex:342-389`): under the hypotheses of Theorem 6, any trajectory under an
admissible control `u` on `[t₁, t₂] ⊆ [0, T]` starting outside
`⋂ i, ellipsoidSet (q i t₁) (Q i t₁)` remains outside `⋂ i, ellipsoidSet (q i t₂) (Q i t₂)`. -/
theorem recursive_infeasibility_overApprox_ltv {n m n_q : ℕ} [NeZero n_q]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    {κ : Fin n_q → ℝ → ℝ}
    {q : Fin n_q → ℝ → EuclideanSpace ℝ (Fin n)}
    {Q : Fin n_q → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 < T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef)
    (hκ_cont : ∀ i : Fin n_q, ContinuousOn (κ i) (Icc 0 T))
    (hκ_pos : ∀ i : Fin n_q, ∀ t ∈ Icc 0 T, 0 < κ i t)
    (hFVP : ∀ i : Fin n_q, IsOverApproxFVP A B p P x_e X_e T (κ i) (q i) (Q i))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (ht₁₂ : t₁ ≤ t₂)
    {x_bar : EuclideanSpace ℝ (Fin n)}
    (hx_bar : x_bar ∉ ⋂ i : Fin n_q, ellipsoidSet (q i t₁) (Q i t₁))
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) t₁ t₂ u) :
    Dynamics.controlFlow (ltvField A B) t₂ t₁ x_bar u ∉
      ⋂ i : Fin n_q, ellipsoidSet (q i t₂) (Q i t₂) := by
  obtain ⟨Lf, _, hflow⟩ := isControlFlowFieldOn_ltvField (U := ellipsoidSet p P) hT.le hA hB
  obtain ⟨hv_cont, hv_sub⟩ :=
    overApproxEllipsoidVal_continuousOn_and_subsol hA hB hP hκ_cont hκ_pos hFVP
  rw [iInter_ellipsoidSet_eq_sublevel] at hx_bar ⊢
  exact recursive_infeasibility_overApprox hflow (isCompact_ellipsoidSet p hP)
    (nonempty_ellipsoidSet p P) hv_cont hv_sub ht₁ ht₂ ht₁₂ hx_bar hu

end Theorem6b

/-! ### 4. Corollary 4: Tight Over-Approximation along Boundary Solutions -/

section Corollary4

/-- **Corollary 4** (`corollary: ellipsoidal approx: tight over-approx of BRS`,
`text/LTV_reachability.tex:391-452`): under the hypotheses of Theorem 6 for a single
over-approximating ellipsoid trajectory `(κ, q, Q)`, if `(x_star, u_star)` solves the LTV system
(`eq: ellipsoidal approx: linear system`, `text/LTV_reachability.tex:23-29`) on `[t, T]` with
`x_star T ∈ frontier (ellipsoidSet x_e X_e)` and satisfies the scalar matching rule
(`eq: ellipsoidal approx: over approx BRS kappa choice`, `text/LTV_reachability.tex:392-395`)
and boundary-solution maximizing condition (`eq: ellipsoidal approx: over approx boundary soln
dynamics`, `text/LTV_reachability.tex:397-404`) on `[t, T]`, then
`x_star t ∈ frontier (ellipsoidSet (q t) (Q t)) ∩
  frontier (Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
    (ellipsoidSet x_e X_e))`. -/
theorem mem_frontier_overApprox_and_brs_of_boundary_sol {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m)} {P : Matrix (Fin m) (Fin m) ℝ}
    {x_e : EuclideanSpace ℝ (Fin n)} {X_e : Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {κ : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin n)}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 < T) (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hP : P.PosDef) (hX_e : X_e.PosDef)
    (hκ_cont : ContinuousOn κ (Icc 0 T)) (hκ_pos : ∀ s ∈ Icc 0 T, 0 < κ s)
    (hFVP : IsOverApproxFVP A B p P x_e X_e T κ q Q)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    {x_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_adm : Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) t T u_star)
    (hx_ac : AbsolutelyContinuousOnInterval x_star t T)
    (hx_deriv : ∀ᵐ s ∂volume.restrict (Icc t T),
      HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s)
    (hx_term : x_star T ∈ frontier (ellipsoidSet x_e X_e))
    (hκ_eq :
      let w_hat := fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      let Q_star := fun s ↦ (CFC.sqrt (Q s))⁻¹ * B s * P * (B s)ᵀ * (CFC.sqrt (Q s))⁻¹
      ∀ s ∈ Icc t T, w_hat s ≠ 0 →
        κ s = ‖(CFC.sqrt (Q_star s)).toEuclideanLin (w_hat s)‖ / ‖w_hat s‖)
    (hu_max :
      let w_hat := fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      ∀ᵐ s ∂volume.restrict (Icc t T), ∀ u ∈ ellipsoidSet p P,
        ⟪-((B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s))), u⟫_ℝ ≤
          ⟪-((B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s))),
            u_star s⟫_ℝ) :
    x_star t ∈
      frontier (ellipsoidSet (q t) (Q t)) ∩
        frontier (Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
          (ellipsoidSet x_e X_e)) := by
  rcases ht.2.eq_or_lt with htT_eq | htT
  · subst htT_eq; rcases hFVP with ⟨_, _, _, hqT, hQT, _, _⟩
    rw [hqT, hQT, Dynamics.backwardReachableSet_self (ltvField A B) (nonempty_ellipsoidSet p P) t
      (ellipsoidSet x_e X_e)]
    exact ⟨hx_term, hx_term⟩
  · have ⟨_, _, hQ_pd, hqT, hQT, _, _⟩ := hFVP
    have hx_term_mem : x_star T ∈ ellipsoidSet x_e X_e :=
      (isClosed_ellipsoidSet x_e X_e).closure_subset (frontier_subset_closure hx_term)
    obtain ⟨Lf, _, hflow⟩ := isControlFlowFieldOn_ltvField (U := ellipsoidSet p P) hT.le hA hB
    have hflow_tT := hflow.mono ht.1 htT.le le_rfl
    have hx_cont_tT : ContinuousOn x_star (Icc t T) := by
      simpa only [Set.uIcc_of_le htT.le] using hx_ac.continuousOn
    have heq_int :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral htT.le
        ((hflow_tT.isCaratheodoryLipschitzOn (isCompact_ellipsoidSet p hP)
          hu_adm).integrableOn_comp hx_cont_tT)).mp ⟨hx_ac, hx_deriv⟩
    have hflow_T := Dynamics.eq_controlFlow_of_eq_add_intervalIntegral hflow_tT
      (isCompact_ellipsoidSet p hP) hu_adm (left_mem_Icc.mpr htT.le) hx_cont_tT heq_int T
      (right_mem_Icc.mpr htT.le)
    have hx_brs : x_star t ∈ Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
        (ellipsoidSet x_e X_e) :=
      Dynamics.mem_backwardReachableSet_iff.mpr ⟨u_star, hu_adm, hflow_T ▸ hx_term_mem⟩
    have hBRS_sub : Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) t T
        (ellipsoidSet x_e X_e) ⊆ ellipsoidSet (q t) (Q t) := fun _ hx ↦
      mem_iInter.mp (brs_subset_overApprox_ltv (n_q := 1) hT hA hB hP hX_e
        (fun _ ↦ hκ_cont) (fun _ ↦ hκ_pos) (fun _ ↦ hFVP) t ht hx) 0
    obtain ⟨hqQ_cont, hqQ_c1⟩ :=
      contDiffOn_ellipsoidQuad_of_isOverApproxFVP hA hB hκ_cont hκ_pos hFVP
    let e : ℝ → ℝ := fun s ↦ ellipsoidQuad (q s) (Q s) (x_star s)
    have he_cont : ContinuousOn e (Icc t T) :=
      hqQ_cont.comp (continuousOn_id.prodMk hx_cont_tT)
        fun _ hs ↦ ⟨Icc_subset_Icc_left ht.1 hs, mem_univ _⟩
    have he_T : e T = 0 := by
      change ellipsoidQuad (q T) (Q T) (x_star T) = 0; rw [hqT, hQT]
      rwa [frontier_ellipsoidSet_eq x_e hX_e] at hx_term
    have he_nonneg : 0 ≤ e t := by
      by_contra hneg; push Not at hneg
      have hne_s1 : ∃ s₁' ∈ Ioo t T, e s₁' < 0 := by
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
          (he_cont t (left_mem_Icc.mpr htT.le)) (-e t / 2) (by linarith)
        let s₁' := min (t + δ / 2) ((t + T) / 2)
        have hs₁'_gt : t < s₁' := lt_min (by linarith) (by linarith)
        have hs₁'_lt : s₁' < T := (min_le_right _ _).trans_lt (by linarith)
        have hlt_e := hδ ⟨hs₁'_gt.le, hs₁'_lt.le⟩ (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁'_gt)]
          linarith [min_le_left (t + δ / 2) ((t + T) / 2)])
        rw [Real.dist_eq, abs_lt] at hlt_e; exact ⟨s₁', ⟨hs₁'_gt, hs₁'_lt⟩, by linarith⟩
      obtain ⟨s₁', hs₁', he_s₁'⟩ := hne_s1
      let S : Set ℝ := {s ∈ Icc s₁' T | 0 ≤ e s}
      have he_cont_s1 := he_cont.mono (Icc_subset_Icc_left hs₁'.1.le)
      have hS_closed : IsClosed S :=
        he_cont_s1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS_bdd : BddBelow S := ⟨s₁', fun _ hs ↦ hs.1.1⟩
      let s₂ := sInf S
      have hs₂_mem := hS_closed.csInf_mem ⟨T, ⟨hs₁'.2.le, le_rfl⟩, he_T.ge⟩ hS_bdd
      have hs₁'_lt_s₂ : s₁' < s₂ :=
        lt_of_le_of_ne hs₂_mem.1.1 fun h_eq ↦ by linarith [hs₂_mem.2, h_eq ▸ he_s₁']
      have he_neg_Ico : ∀ s ∈ Ico s₁' s₂, e s < 0 := fun s hs ↦ by
        by_contra hge; push Not at hge
        exact hs.2.not_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hs₂_mem.1.2⟩, hge⟩)
      have hle_on_Ioo : ∀ b ∈ Ioo s₁' s₂, e b ≤ e s₁' := by
        intro b hb
        have hb_Icc : Icc s₁' b ⊆ Ioo 0 T := fun _ hs ↦
          ⟨ht.1.trans_lt (hs₁'.1.trans_le hs.1), (hs.2.trans_lt hb.2).trans_le hs₂_mem.1.2⟩
        have hb_Icc_tT : Icc s₁' b ⊆ Icc t T :=
          Icc_subset_Icc hs₁'.1.le (hb.2.le.trans hs₂_mem.1.2)
        have hopen : IsOpen (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :=
          isOpen_Ioo.prod isOpen_univ
        have he_ac : AbsolutelyContinuousOnInterval e s₁' b := by
          have hx_ac_sub := hx_ac.mono
            (by rw [Set.uIcc_of_le hb.1.le, Set.uIcc_of_le htT.le]; exact hb_Icc_tT)
          refine ((LipschitzWith.id (α := ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
            |>.prodMk hx_ac_sub).comp_of_contDiffAt
            (φ := Function.uncurry fun t x ↦ ellipsoidQuad (q t) (Q t) x) ?_
          rintro _ ⟨s, hs, rfl⟩; rw [Set.uIcc_of_le hb.1.le] at hs
          exact hqQ_c1.contDiffAt (hopen.mem_nhds ⟨hb_Icc hs, mem_univ _⟩)
        have hderiv_ae : ∀ᵐ s ∂volume.restrict (Icc s₁' b), 0 ≤ -deriv e s := by
          have hsub_meas := Measure.restrict_mono hb_Icc_tT (le_rfl : volume ≤ volume)
          have hx_deriv_sub := hx_deriv.filter_mono (MeasureTheory.ae_mono hsub_meas)
          have hu_max_sub := hu_max.filter_mono (MeasureTheory.ae_mono hsub_meas)
          rw [ae_restrict_iff' measurableSet_Icc] at hx_deriv_sub hu_max_sub ⊢
          filter_upwards [hx_deriv_sub, hu_max_sub] with s hxs hus hs
          have hs_Ioo := hb_Icc hs; have hs_Icc0T := Ioo_subset_Icc_self hs_Ioo
          have hs_Icc_tT := hb_Icc_tT hs; have hQs := hQ_pd s hs_Icc0T
          have hΦ_diff := (hqQ_c1.contDiffAt (hopen.mem_nhds (x := (s, x_star s))
            ⟨hs_Ioo, mem_univ _⟩)).differentiableAt one_ne_zero
          have he_deriv := Dynamics.hasDerivAt_comp_spaceTime hΦ_diff (hxs hs)
          let grad_s := gradient (fun y ↦ ellipsoidQuad (q s) (Q s) y) (x_star s)
          let w := ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
          have hgrad_eq : grad_s = (2 : ℝ) • ((CFC.sqrt (Q s))⁻¹).toEuclideanLin w := by
            change gradient (fun y ↦ ellipsoidQuad (q s) (Q s) y) (x_star s) = _
            rw [gradient_ellipsoidQuad (q s) hQs (x_star s), ← inv_sqrt_mul_inv_sqrt hQs,
              toEuclideanLin_mul]
          have hH_eq : Dynamics.mayerHamiltonian (ltvField A B) (ellipsoidSet p P) s (x_star s)
              grad_s = ⟪-grad_s, ltvField A B s (x_star s) (u_star s)⟫_ℝ := by
            rw [Dynamics.mayerHamiltonian_apply]; apply IsGreatest.csSup_eq
            refine ⟨⟨u_star s, hu_adm.mem_of_mem_Icc hs_Icc_tT, rfl⟩, ?_⟩
            rintro _ ⟨u, hu, rfl⟩; dsimp only
            have hB_eq : ∀ v : EuclideanSpace ℝ (Fin m), ⟪-grad_s, (B s).toEuclideanLin v⟫_ℝ =
                2 * ⟪-((B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin w)), v⟫_ℝ :=
              fun v ↦ by
                rw [hgrad_eq, ← smul_neg, inner_smul_left, starRingEnd_apply, star_trivial,
                  inner_toEuclideanLin_eq_transpose, map_neg]
            rw [ltvField_apply, ltvField_apply, inner_add_right, inner_add_right,
              hB_eq u, hB_eq (u_star s)]
            linarith [mul_le_mul_of_nonneg_left (hus hs u hu) (by norm_num : (0 : ℝ) ≤ 2)]
          have hneg_de : -deriv e s =
              Dynamics.hjbResidual (Dynamics.mayerHamiltonian (ltvField A B) (ellipsoidSet p P))
                (fun τ y ↦ ellipsoidQuad (q τ) (Q τ) y) s (x_star s) := by
            rw [Dynamics.hjbResidual_apply, hH_eq, inner_neg_left, he_deriv.deriv]; ring
          rw [hneg_de, hjbResidual_ellipsoidQuad_eq hP hFVP hs_Ioo (x_star s)]
          let Q_star := (CFC.sqrt (Q s))⁻¹ * B s * P * (B s)ᵀ * (CFC.sqrt (Q s))⁻¹
          have hQ_star_psd : Q_star.PosSemidef := by
            simpa only [Q_star, Matrix.conjTranspose_eq_transpose_of_trivial,
              Matrix.transpose_mul, (isSymm_inv_sqrt hQs).eq, Matrix.mul_assoc] using
              hP.posSemidef.mul_mul_conjTranspose_same ((CFC.sqrt (Q s))⁻¹ * B s)
          have hw_lt : ‖w‖ < 1 := by
            have hsq : ‖w‖ ^ 2 < 1 := by
              simpa only [e, w, ellipsoidQuad_apply,
                inner_inv_toEuclideanLin_eq_norm_inv_sqrt_sq hQs, sub_neg] using
                he_neg_Ico s ⟨hs.1, hs.2.trans_lt hb.2⟩
            nlinarith [norm_nonneg w]
          by_cases hw0 : w = 0
          · change 0 ≤ 2 * ‖(CFC.sqrt Q_star).toEuclideanLin w‖ -
              ⟪w, ((κ s)⁻¹ • Q_star + κ s • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin w⟫_ℝ
            rw [hw0, map_zero, norm_zero, inner_zero_left, mul_zero, sub_zero]
          · set r := ‖w‖; have hr_pos : 0 < r := norm_pos_iff.mpr hw0; let w_unit := r⁻¹ • w
            have hw_unit_norm : ‖w_unit‖ = 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
                inv_mul_cancel₀ hr_pos.ne']
            have hκs : κ s = ‖(CFC.sqrt Q_star).toEuclideanLin w_unit‖ := by
              rw [hκ_eq s hs_Icc_tT hw0]
              simp only [w_unit, map_smul, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
              dsimp only [r]; ring
            have hne_Qw : (CFC.sqrt Q_star).toEuclideanLin w_unit ≠ 0 := fun h0 ↦ by
              rw [h0, norm_zero] at hκs; linarith [hκ_pos s hs_Icc0T]
            have hnorm_eq := norm_sqrt_eq_half_inner_scaled hQ_star_psd hw_unit_norm hne_Qw hκs
            let M := (κ s)⁻¹ • Q_star + κ s • (1 : Matrix (Fin n) (Fin n) ℝ)
            have hw_eq : w = r • w_unit := (smul_inv_smul₀ hr_pos.ne' w).symm
            have hM_unit : ⟪w_unit, M.toEuclideanLin w_unit⟫_ℝ = 2 * κ s := by
              dsimp only [M]; linarith [hnorm_eq, hκs]
            have hnorm_w : ‖(CFC.sqrt Q_star).toEuclideanLin w‖ = r * κ s := by
              rw [show (CFC.sqrt Q_star).toEuclideanLin w =
                  r • (CFC.sqrt Q_star).toEuclideanLin w_unit from by rw [hw_eq, map_smul],
                norm_smul, Real.norm_of_nonneg hr_pos.le, ← hκs]
            have hM_w : ⟪w, M.toEuclideanLin w⟫_ℝ = r ^ 2 * (2 * κ s) := by
              rw [show M.toEuclideanLin w = r • M.toEuclideanLin w_unit from by
                  rw [hw_eq, map_smul],
                show w = r • w_unit from hw_eq, inner_smul_left, inner_smul_right,
                starRingEnd_apply, star_trivial, hM_unit]; ring
            rw [hnorm_w, hM_w, show 2 * (r * κ s) - r ^ 2 * (2 * κ s) = 2 * r * (1 - r) * κ s by
              ring]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr_pos.le) (by linarith))
              (hκ_pos s hs_Icc0T).le
        have hint_neg := intervalIntegral.integral_nonneg_of_ae_restrict hb.1.le hderiv_ae
        rw [intervalIntegral.integral_neg, he_ac.integral_deriv_eq_sub] at hint_neg; linarith
      have hmem_nhds : Ioo s₁' s₂ ∈ 𝓝[<] s₂ := Ioo_mem_nhdsLT hs₁'_lt_s₂
      have htend : Tendsto e (𝓝[<] s₂) (𝓝 (e s₂)) := (he_cont_s1 s₂ hs₂_mem.1).mono_left
        (le_inf inf_le_left (le_principal_iff.mpr
          (Eventually.mono hmem_nhds fun _ hs ↦ ⟨hs.1.le, hs.2.le.trans hs₂_mem.1.2⟩)))
      linarith [le_of_tendsto htend (Eventually.mono hmem_nhds hle_on_Ioo), hs₂_mem.2]
    refine ⟨?_, ⟨subset_closure hx_brs, fun h_int ↦ ?_⟩⟩
    · rw [frontier_ellipsoidSet_eq (q t) (hQ_pd t ht), mem_ofPred_eq]
      exact le_antisymm
        (mem_ellipsoidSet_iff_ellipsoidQuad_nonpos.mp (hBRS_sub hx_brs)) he_nonneg
    · have h_int_E := interior_mono hBRS_sub h_int
      rw [interior_ellipsoidSet_eq (q t) (hQ_pd t ht), mem_ofPred_eq] at h_int_E; linarith

end Corollary4

/-! ### 5. Non-Vacuity Witness: 1D Single Integrator Tight Over-Approximation -/

section Witness

/-- Concrete `Fin 1` non-vacuity witness for Corollary 4 (`text/LTV_reachability.tex:391-452`):
with `A = 0`, `B = 1`, `p = 0`, `P = 1`, `x_e = 0`, `X_e = 1`, `T = 1`, `q _ = 0`,
`Q s = !![((2 - s) ^ 2)]`, `κ s = (2 - s)⁻¹`, `x_star s = EuclideanSpace.single 0 (2 - s)`,
and `u_star _ = EuclideanSpace.single 0 (-1)`, every hypothesis of Corollary 4 holds jointly on
`[0, 1]` and `x_star 0` belongs to both frontiers. -/
theorem singleIntegrator_tight_overApprox_witness :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 1) := 0
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x_e : EuclideanSpace ℝ (Fin 1) := 0
    let X_e : Matrix (Fin 1) (Fin 1) ℝ := 1
    let T : ℝ := 1
    let κ : ℝ → ℝ := fun s ↦ (2 - s)⁻¹
    let q : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s ↦ !![((2 - s) ^ 2)]
    let x_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ EuclideanSpace.single 0 (2 - s)
    let u_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (-1)
    let w_hat : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
    let Q_star : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun s ↦ (CFC.sqrt (Q s))⁻¹ * B s * P * (B s)ᵀ * (CFC.sqrt (Q s))⁻¹
    ContinuousOn κ (Icc 0 T) ∧ (∀ s ∈ Icc 0 T, 0 < κ s) ∧
      IsOverApproxFVP A B p P x_e X_e T κ q Q ∧
      Dynamics.IsAdmissibleControlOn (ellipsoidSet p P) 0 T u_star ∧
      AbsolutelyContinuousOnInterval x_star 0 T ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T),
        HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s) ∧
      x_star T ∈ frontier (ellipsoidSet x_e X_e) ∧
      (∀ s ∈ Icc 0 T, w_hat s ≠ 0 →
        κ s = ‖(CFC.sqrt (Q_star s)).toEuclideanLin (w_hat s)‖ / ‖w_hat s‖) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ u ∈ ellipsoidSet p P,
        ⟪-((B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s))), u⟫_ℝ ≤
          ⟪-((B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s))),
            u_star s⟫_ℝ) ∧
      x_star 0 ∈
        frontier (ellipsoidSet (q 0) (Q 0)) ∩
          frontier (Dynamics.backwardReachableSet (ltvField A B) (ellipsoidSet p P) 0 T
            (ellipsoidSet x_e X_e)) := by
  dsimp only
  set A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  set B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set p : EuclideanSpace ℝ (Fin 1) := 0; set P : Matrix (Fin 1) (Fin 1) ℝ := 1
  set x_e : EuclideanSpace ℝ (Fin 1) := 0; set X_e : Matrix (Fin 1) (Fin 1) ℝ := 1
  set T : ℝ := 1; set κ : ℝ → ℝ := fun s ↦ (2 - s)⁻¹
  set q : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  set Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s ↦ !![((2 - s) ^ 2)]
  set x_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ EuclideanSpace.single 0 (2 - s)
  set u_star : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (-1)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single]
  have he₀_apply : e₀.ofLp 0 = 1 := by simp [e₀, EuclideanSpace.single]
  have hsingle_smul : ∀ c : ℝ, EuclideanSpace.single (0 : Fin 1) c = c • e₀ := fun c ↦ by
    ext i; fin_cases i; simp [e₀, EuclideanSpace.single]
  have hQ_eq : ∀ s : ℝ, Q s = ((2 - s) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun s ↦ by
    ext i j; fin_cases i; fin_cases j; simp [Q]
  have h1_pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hnn_smul : ∀ {c : ℝ}, 0 ≤ c → 0 ≤ c • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    fun hc ↦ Matrix.nonneg_iff_posSemidef.mpr (h1_pd.posSemidef.smul hc)
  have hκ_pos : ∀ s ∈ Icc 0 T, 0 < κ s := fun _ hs ↦ inv_pos.mpr (by linarith [hs.2])
  have hκ_cont : ContinuousOn κ (Icc 0 T) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun _ hs ↦ by dsimp; linarith [hs.2]
  have hQ_pd : ∀ s ∈ Icc 0 T, (Q s).PosDef := fun s hs ↦ by
    rw [hQ_eq s]; exact h1_pd.smul (sq_pos_of_pos (by linarith [hs.2]))
  have hQ_cont : ContinuousOn Q (Icc 0 T) :=
    (((continuousOn_const.sub continuousOn_id).pow 2).smul continuousOn_const).congr
      fun s _ ↦ hQ_eq s
  have hQ_term : Q T = X_e := by rw [hQ_eq T]; norm_num [T, X_e]
  have hQ_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt Q (A s * Q s + Q s * (A s)ᵀ - overForcingOp B P κ s (Q s)) s := fun s hs ↦ by
    have hpoly : HasDerivAt (fun τ : ℝ ↦ (2 - τ) ^ 2) (-2 * (2 - s)) s :=
      (((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s)).pow 2).congr_deriv (by dsimp; ring)
    refine ((hpoly.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hQ_eq)).congr_deriv ?_
    have hne : 2 - s ≠ 0 := by linarith [hs.2]
    rw [overForcingOp_apply, hQ_eq s]
    simp only [A, B, P, κ, Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero, add_zero,
      zero_sub, Matrix.transpose_one, Matrix.mul_one, inv_inv, smul_smul, ← add_smul, ← neg_smul]
    congr 1; field_simp [hne]; ring
  have hFVP : IsOverApproxFVP A B p P x_e X_e T κ q Q :=
    ⟨continuousOn_const, hQ_cont, hQ_pd, rfl, hQ_term, fun s _ ↦ by
      simpa [A, B, p, q] using hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 1)), hQ_deriv⟩
  have hu_adm := Dynamics.isAdmissibleControlOn_const 0 T (show u_star 0 ∈ ellipsoidSet p P by
    dsimp only [u_star]; rw [mem_ellipsoidSet_iff, hsingle_smul (-1)]
    simp [p, P, inv_one, he₀_norm])
  have hx_ac : AbsolutelyContinuousOnInterval x_star 0 T := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := 1) ?_
    rw [lipschitzOnWith_iff_dist_le_mul]; intro a _ b _
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, x_star, hsingle_smul, ← sub_smul,
      norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    rw [show 2 - a - (2 - b) = -(a - b) by ring, abs_neg]
  have hx_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt x_star (ltvField A B s (x_star s) (u_star s)) s :=
    Eventually.of_forall fun s ↦ by
      have hd := ((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s)).smul_const e₀
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
        hsingle_smul (2 - τ))).congr_deriv (by simp [ltvField_apply, A, B, u_star, hsingle_smul])
  have hx_term : x_star T ∈ frontier (ellipsoidSet x_e X_e) := by
    rw [frontier_ellipsoidSet_eq x_e h1_pd, mem_ofPred_eq, ellipsoidQuad_apply,
      show x_star T - x_e = e₀ by simp [x_star, x_e, T, hsingle_smul]; norm_num]
    simp [inv_one, he₀_norm]
  have hinv_sqrt_Q :
      ∀ s ∈ Icc 0 T, (CFC.sqrt (Q s))⁻¹ = (2 - s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro s hs
    rw [show Q s = ((2 - s) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2 by
      ext i j; fin_cases i; fin_cases j; simp [Q, sq, Matrix.smul_apply],
      CFC.sqrt_sq _ (hnn_smul (by linarith [hs.2]))]
    exact Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        mul_inv_cancel₀ (by linarith [hs.2] : 2 - s ≠ 0), one_smul])
  have hw_hat_eq : ∀ s ∈ Icc 0 T, ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s) = e₀ := by
    intro s hs; rw [hinv_sqrt_Q s hs]
    simp only [x_star, q, sub_zero, hsingle_smul (2 - s), map_smul, LinearMap.smul_apply,
      toEuclideanLin_one, LinearMap.id_apply, smul_smul]
    rw [mul_inv_cancel₀ (by linarith [hs.2] : 2 - s ≠ 0), one_smul]
  have hQ_star_eq : ∀ s ∈ Icc 0 T,
      CFC.sqrt ((CFC.sqrt (Q s))⁻¹ * B s * P * (B s)ᵀ * (CFC.sqrt (Q s))⁻¹) =
        (2 - s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun s hs ↦ by
    rw [hinv_sqrt_Q s hs, show (2 - s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) * B s * P * (B s)ᵀ *
        ((2 - s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
        ((2 - s)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2 by
      simp only [B, P, Matrix.transpose_one, Matrix.mul_one, sq],
      CFC.sqrt_sq _ (hnn_smul (hκ_pos s hs).le)]
  have hκ_eq :
      let w_hat := fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      let Q_star := fun s ↦ (CFC.sqrt (Q s))⁻¹ * B s * P * (B s)ᵀ * (CFC.sqrt (Q s))⁻¹
      ∀ s ∈ Icc 0 T, w_hat s ≠ 0 →
        κ s = ‖(CFC.sqrt (Q_star s)).toEuclideanLin (w_hat s)‖ / ‖w_hat s‖ := by
    intro w_hat Q_star s hs _; dsimp only [w_hat, Q_star]
    rw [hw_hat_eq s hs, hQ_star_eq s hs, map_smul, LinearMap.smul_apply, toEuclideanLin_one,
      LinearMap.id_apply, norm_smul, he₀_norm, mul_one, div_one,
      Real.norm_of_nonneg (hκ_pos s hs).le]
  have hu_max :
      let w_hat := fun s ↦ ((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s)
      ∀ᵐ s ∂volume.restrict (Icc 0 T), ∀ u ∈ ellipsoidSet p P,
        ⟪-((B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s))), u⟫_ℝ ≤
          ⟪-((B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (w_hat s))),
            u_star s⟫_ℝ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s hs u hu ↦ ?_
    have hl_eq : (B s)ᵀ.toEuclideanLin (((CFC.sqrt (Q s))⁻¹).toEuclideanLin
        (((CFC.sqrt (Q s))⁻¹).toEuclideanLin (x_star s - q s))) = (2 - s)⁻¹ • e₀ := by
      rw [hw_hat_eq s hs, hinv_sqrt_Q s hs]; simp [B]
    rw [hl_eq, ← smul_neg, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_neg_left, inner_neg_left]
    have hu_sq : (u.ofLp 0) ^ 2 ≤ 1 := by
      rw [mem_ellipsoidSet_iff] at hu
      simp only [p, P, sub_zero, inv_one, toEuclideanLin_one, LinearMap.id_apply] at hu
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hu; simpa [dotProduct, sq] using hu
    have hu0_ge : -1 ≤ u.ofLp 0 := by nlinarith
    have hin_u : ⟪e₀, u⟫_ℝ = u.ofLp 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, he₀_apply]
    have hin_us : ⟪e₀, u_star s⟫_ℝ = -1 := by
      rw [show u_star s = -e₀ by simp [u_star, hsingle_smul (-1)], inner_neg_right,
        real_inner_self_eq_norm_sq, he₀_norm]; norm_num
    rw [hin_u, hin_us]; exact mul_le_mul_of_nonneg_left (by linarith) (hκ_pos s hs).le
  exact ⟨hκ_cont, hκ_pos, hFVP, hu_adm, hx_ac, hx_deriv, hx_term, hκ_eq, hu_max,
    mem_frontier_overApprox_and_brs_of_boundary_sol (by norm_num : (0 : ℝ) < T)
      continuousOn_const continuousOn_const h1_pd h1_pd hκ_cont hκ_pos hFVP
      (left_mem_Icc.mpr zero_le_one) hu_adm hx_ac hx_deriv hx_term hκ_eq hu_max⟩

end Witness

/-! ### 6. Algorithm 2 Step Selection and Support Maximizer -/

section Algorithm2

/-- Scalar step-selection parameter `κ_i` from Algorithm 2 (`alg: tight over-approximating
intersection`, steps 13–17, `text/LTV_reachability.tex:580-584`): sets `κ_i = κ_min` when
`Q_star^{1/2} w_hat = 0` and `‖Q_star^{1/2} w_hat‖ / ‖w_hat‖` otherwise. -/
noncomputable def alg2StepKappa {n : ℕ} (Q_star : Matrix (Fin n) (Fin n) ℝ)
    (w_hat : EuclideanSpace ℝ (Fin n)) (κ_min : ℝ) : ℝ :=
  if (CFC.sqrt Q_star).toEuclideanLin w_hat = 0 then κ_min
  else ‖(CFC.sqrt Q_star).toEuclideanLin w_hat‖ / ‖w_hat‖

/-- Unfolded definition of `alg2StepKappa`. -/
theorem alg2StepKappa_def {n : ℕ} (Q_star : Matrix (Fin n) (Fin n) ℝ)
    (w_hat : EuclideanSpace ℝ (Fin n)) (κ_min : ℝ) :
    alg2StepKappa Q_star w_hat κ_min =
      if (CFC.sqrt Q_star).toEuclideanLin w_hat = 0 then κ_min
      else ‖(CFC.sqrt Q_star).toEuclideanLin w_hat‖ / ‖w_hat‖ := by rfl

@[simp, grind =]
theorem alg2StepKappa_apply {n : ℕ} (Q_star : Matrix (Fin n) (Fin n) ℝ)
    (w_hat : EuclideanSpace ℝ (Fin n)) (κ_min : ℝ) :
    alg2StepKappa Q_star w_hat κ_min =
      if (CFC.sqrt Q_star).toEuclideanLin w_hat = 0 then κ_min
      else ‖(CFC.sqrt Q_star).toEuclideanLin w_hat‖ / ‖w_hat‖ := by rfl

/-- Correctness of the Algorithm 2 scalar selection `alg2StepKappa`: for `0 < κ_min`,
`alg2StepKappa Q_star w_hat κ_min` is strictly positive, and whenever `Q_star^{1/2} w_hat ≠ 0`,
necessarily `w_hat ≠ 0` and `alg2StepKappa` satisfies the scalar matching rule
(`eq: ellipsoidal approx: over approx BRS kappa choice`, `text/LTV_reachability.tex:392-395`). -/
theorem alg2StepKappa_spec {n : ℕ} (Q_star : Matrix (Fin n) (Fin n) ℝ)
    (w_hat : EuclideanSpace ℝ (Fin n)) {κ_min : ℝ} (hκ_min : 0 < κ_min) :
    0 < alg2StepKappa Q_star w_hat κ_min ∧
      ((CFC.sqrt Q_star).toEuclideanLin w_hat ≠ 0 →
        w_hat ≠ 0 ∧
          alg2StepKappa Q_star w_hat κ_min =
            ‖(CFC.sqrt Q_star).toEuclideanLin w_hat‖ / ‖w_hat‖) := by
  rw [alg2StepKappa_apply]
  split_ifs with h0
  · exact ⟨hκ_min, fun hne ↦ absurd h0 hne⟩
  · have hw_ne : w_hat ≠ 0 := fun hw0 ↦ h0 (by rw [hw0, map_zero])
    exact ⟨div_pos (norm_pos_iff.mpr h0) (norm_pos_iff.mpr hw_ne), fun _ ↦ ⟨hw_ne, rfl⟩⟩

/-- Verification of Algorithm 2 step 12 (`alg: tight over-approximating intersection`,
`text/LTV_reachability.tex:579`), the boundary-solution condition
(`eq: ellipsoidal approx: over approx boundary soln dynamics`,
`text/LTV_reachability.tex:397-404`), and the closed-form maximizer formula
(`eq: ellipsoidal approx: maximising control for boundary solutions`,
`text/LTV_reachability.tex:594-600`): `ellipsoidMaximizer p P l` with
`l = B_tᵀ Q_t^{-1/2} w_hat` belongs to `ellipsoidSet p P` and maximizes `u ↦ ⟪-l, u⟫_ℝ` over
`ellipsoidSet p P`. -/
theorem ellipsoidMaximizer_alg2_spec {n m : ℕ} (B_t : Matrix (Fin n) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef)
    (q_t x_star : EuclideanSpace ℝ (Fin n)) (Q_t : Matrix (Fin n) (Fin n) ℝ) :
    let w_hat := ((CFC.sqrt Q_t)⁻¹).toEuclideanLin (x_star - q_t)
    let l := B_tᵀ.toEuclideanLin (((CFC.sqrt Q_t)⁻¹).toEuclideanLin w_hat)
    let u_star := ellipsoidMaximizer p P l
    u_star ∈ ellipsoidSet p P ∧ ∀ u ∈ ellipsoidSet p P, ⟪-l, u⟫_ℝ ≤ ⟪-l, u_star⟫_ℝ :=
  ⟨ellipsoidMaximizer_mem_ellipsoidSet p hP _,
    fun _ hu ↦ inner_neg_le_ellipsoidMaximizer p hP _ hu⟩

end Algorithm2

end Papers.arxiv_2401_06352
