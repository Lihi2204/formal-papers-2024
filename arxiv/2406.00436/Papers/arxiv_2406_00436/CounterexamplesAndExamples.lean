module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaguang Yang, "A computationally efficient
   arc-search interior-point algorithm for nonlinear constrained optimization", arXiv:2406.00436
   (v1), https://arxiv.org/abs/2406.00436. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2406_00436.ArcSearch
public import Papers.arxiv_2406_00436.BlockInverse
public import Papers.arxiv_2406_00436.Defs
public import Papers.arxiv_2406_00436.IterateBounds
public import Papers.arxiv_2406_00436.LocalKKT

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Counterexamples, Problem `(LD1)`, and Non-Vacuity Witness (`arxiv-2406.00436`)

Concrete, machine-checked counterexamples for the ten source-statement discrepancies noted in
`Papers/arxiv_2406_00436/README.md` (`## Formalization Notes`) for Yaguang Yang's arc-search
interior-point paper, the Section 5 test problem `(LD1)` violating Assumption `(B3)`
(Remark 4.2), and a joint non-vacuity witness for Proposition 2.1 and Remark 2.1. All proofs
use only standard Lean axioms.

## Main declarations

- `counterexample_theorem3_1_sign`: sign discrepancy in the ellipse parameterization formula.
- `counterexample_lemma3_2_tmp0_and_remark3_4`: missing factor `p` in the merit derivative
  formula `(tmp0)` (both for `σ₁ ∈ [0, 1)` in Lemma 3.2 and for `σ₂ > 0` in Remark 3.4).
- `counterexample_lemma4_3_literal_B2`: unbounded dual multipliers under literal pointwise
  active-set `(B2)` without accumulation-point LICQ.
- `counterexample_lemma4_7_indefinite_Lbar`: singular `H̄(v)` and `k'(v)` when `L̄(v)` is
  invertible but indefinite.
- `paperHInv`, `counterexample_lemma4_7_Hinv_signs`: sign errors in the printed block inverse
  of `H(v)` versus the repaired `schurBlockHInv` (with `n = 2 > m = 1 ≥ 0`, `p = 1`).
- `counterexample_lemma4_9_tildeAlpha_sign`: sign error in the printed lower bound on `α̃_k`.
- `counterexample_lemma4_10_barAlpha_without_s_le_g`: failure of a uniform positive lower bound
  `ᾱ > 0` preserving `g(x(α)) > 0` in Lemma 4.10 when `0 < g(x^k) < s^k`.
- `counterexample_lemma4_11_fixed_delta2`: emptiness of the fixed-`δ₂` step-size interval.
- `counterexample_warmstart_slack_merit_increase`: merit increase after the slack reset.
- `counterexample_prop3_1_global_uniqueness`: failure of global uniqueness on `(0, 1]` for
  the homotopy system `(KKTcurve)` in Proposition 3.1 under `(B1)`–`(B4)` and `v₀ ∈ Ω(ε)`.
- `ld1Program`, `ld1_schurMatrixL_eq`, `ld1_violates_B3`: Section 5 test problem `(LD1)` and
  singularity of `L̄(v)` in `Ω(ε)`.
- `nonvacProgram`, `nonvacKKTState`, `prop2_1_nonvacuous`: joint non-vacuity witness for
  Proposition 2.1 and Remark 2.1.
-/

public section

namespace Papers.arxiv_2406_00436

open scoped BigOperators Matrix Gradient
open Matrix Optimization

/-! ### 0. Private Calculus and Linear-Algebra Helpers -/

private noncomputable def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma coordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM i x = x.ofLp i := rfl

private lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt

private lemma hasFDerivAt_coord_sq {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y.ofLp i) ^ 2)
      ((2 * x.ofLp i) • coordCLM i) x := by
  have h := (hasFDerivAt_coord i x).pow 2
  have hEq : ((2 : ℕ) • x.ofLp i ^ (2 - 1)) • coordCLM i = (2 * x.ofLp i) • coordCLM i := by
    ext v; simp [coordCLM_apply, smul_eq_mul]
  rwa [hEq] at h

private lemma hasFDerivAt_div_const {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : HasFDerivAt φ L x) (c : ℝ) :
    HasFDerivAt (fun y ↦ φ y / c) (c⁻¹ • L) x := by
  have hfun : (fun y ↦ φ y / c) = fun y ↦ c⁻¹ * φ y := by ext y; rw [div_eq_inv_mul]
  rw [hfun]
  exact h.const_mul c⁻¹

private lemma contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ 3 (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i) :=
  (coordCLM i).contDiff

private lemma grad_ofLp_eq_of_hasFDerivAt {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : HasFDerivAt φ L x) (i : Fin n) :
    (∇ φ x).ofLp i = L (EuclideanSpace.single i (1 : ℝ)) := by
  have hinner : inner ℝ (∇ φ x) (EuclideanSpace.single i (1 : ℝ)) =
      L (EuclideanSpace.single i (1 : ℝ)) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply, h.fderiv]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
  simpa [dotProduct, Pi.single_apply] using hinner

private lemma hessianMatrix_of_fderiv_const {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (hL : ∀ x, HasFDerivAt φ L x)
    (x : EuclideanSpace ℝ (Fin n)) : hessianMatrix φ x = 0 := by
  have hfun : fderiv ℝ φ = fun _ ↦ L := funext fun y ↦ (hL y).fderiv
  ext j k; rw [hessianMatrix_apply, hfun, (hasFDerivAt_const L x).fderiv]; simp

private lemma hessianMatrix_of_fderiv_affine {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
    (c : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
    (hL : ∀ x, HasFDerivAt φ (A x + c) x) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix φ x =
      Matrix.of fun j k ↦
        A (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) := by
  have hfun : fderiv ℝ φ = fun y ↦ A y + c := funext fun y ↦ (hL y).fderiv
  have h2 : HasFDerivAt (fun y ↦ A y + c) A x := by
    simpa [add_zero] using A.hasFDerivAt.fun_add (hasFDerivAt_const c x)
  ext j k; rw [hessianMatrix_apply, hfun, h2.fderiv]; rfl

private lemma not_isUnit_of_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {u : ι → ℝ} (hu : u ≠ 0) (hMu : M *ᵥ u = 0) : ¬ IsUnit M := by
  intro hunit
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have h0 : u = 0 := by
    calc
      u = (1 : Matrix ι ι ℝ) *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (M⁻¹ * M) *ᵥ u := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹ *ᵥ (M *ᵥ u) := (Matrix.mulVec_mulVec u M⁻¹ M).symm
      _ = 0 := by rw [hMu, Matrix.mulVec_zero]
  exact hu h0

private lemma matrix_one_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix ι ι ℝ))

private lemma isStrictlyPositive_ones {n m p : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) :
    IsStrictlyPositive (⟨x, y, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩ : State n m p) :=
  (isStrictlyPositive_iff _).mpr ⟨fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos⟩

/-! ### 1. Erratum 1: Sign in Theorem 3.1 (`ellipseVec` vs. `arcEval`) -/

/-- Counterexample showing that an ellipse passing through `v` at `α = 0` with first derivative
`+v̇` and second derivative `+v̈` does not match `arcEval v vdot vddot` (whose first derivative
at `0` is `-v̇`). -/
theorem counterexample_theorem3_1_sign :
    ∃ (a b c : BlockIdx 1 0 1 → ℝ) (v vdot vddot : State 1 0 1),
      ellipseVec a b c 0 = stateToVec v ∧
      (∀ idx, HasDerivAt (fun α ↦ ellipseVec a b c α idx) (stateToVec vdot idx) 0) ∧
      (∀ idx, HasDerivAt (fun α ↦ deriv (fun t ↦ ellipseVec a b c t idx) α)
        (stateToVec vddot idx) 0) ∧
      ellipseVec a b c (Real.pi / 2) ≠ stateToVec (arcEval v vdot vddot (Real.pi / 2)) := by
  let a : BlockIdx 1 0 1 → ℝ := fun _ ↦ 0
  let b : BlockIdx 1 0 1 → ℝ := fun _ ↦ 1
  let c : BlockIdx 1 0 1 → ℝ := fun _ ↦ 0
  let v : State 1 0 1 := vecToState (fun _ ↦ 0)
  let vdot : State 1 0 1 := vecToState (fun _ ↦ 1)
  let vddot : State 1 0 1 := vecToState (fun _ ↦ 0)
  have hsin : ∀ idx, (fun α ↦ ellipseVec a b c α idx) = Real.sin := fun idx ↦ by
    ext α; simp [ellipseVec_apply, a, b, c]
  refine ⟨a, b, c, v, vdot, vddot, ?_, ?_, ?_, ?_⟩
  · ext idx; simp [ellipseVec_apply, a, b, c, v]
  · intro idx; rw [hsin idx]; simpa [vdot] using Real.hasDerivAt_sin 0
  · intro idx
    have hderiv : (fun α ↦ deriv (fun t ↦ ellipseVec a b c t idx) α) = Real.cos := by
      ext α; rw [hsin idx]; exact (Real.hasDerivAt_sin α).deriv
    rw [hderiv]; simpa [vddot] using Real.hasDerivAt_cos 0
  · intro hEq
    have h0 := congr_fun hEq (Sum.inl (Sum.inl 0))
    simp [ellipseVec_apply, Real.sin_pi_div_two, a, b, c, v, vdot, vddot] at h0
    norm_num at h0

/-! ### 2. Erratum 2: Missing Factor `p` in Lemma 3.2 Proof `(tmp0)` and Remark 3.4 -/

/-- Counterexample showing that for `p = 2`, the printed `(tmp0)` formula
`-2 φ(v) + 2 σ μ² / 2` omits the factor `p`:
1. For `σ₁ = 1 / 2 ∈ [0, 1)` (Lemma 3.2), the true derivative is `-2`, whereas `(tmp0)` evaluates
   to `-7 / 2 ≠ -2`.
2. For `σ₂ = 2 > 0` (Remark 3.4), the true derivative is `+4 > 0`, whereas `(tmp0)` evaluates to
   `-2 ≠ 4` and the printed Remark 3.4 condition `σ₂ < 2 φ(v) / μ²` holds. -/
theorem counterexample_lemma3_2_tmp0_and_remark3_4 :
    ∃ (P : NLP 1 0 2) (v vdot₁ vdot₂ vddot : State 1 0 2) (σ₁ σ₂ : ℝ),
      ContDiff ℝ 3 P.obj ∧
      (∀ j, ContDiff ℝ 3 (P.eqCon j)) ∧
      (∀ i, ContDiff ℝ 3 (P.ineqCon i)) ∧
      IsStrictlyPositive v ∧
      merit P v = 2 ∧
      dualMeasure v = 1 ∧
      σ₁ ∈ Set.Ico (0 : ℝ) 1 ∧
      FirstOrderSystem P v σ₁ vdot₁ ∧
      HasDerivAt (fun α ↦ merit P (arcEval v vdot₁ vddot α)) (-2) 0 ∧
      -2 * merit P v + 2 * σ₁ * (dualMeasure v) ^ 2 / 2 = -7 / 2 ∧
      (-7 / 2 : ℝ) ≠ -2 ∧
      0 < σ₂ ∧
      FirstOrderSystem P v σ₂ vdot₂ ∧
      HasDerivAt (fun α ↦ merit P (arcEval v vdot₂ vddot α)) 4 0 ∧
      -2 * merit P v + 2 * σ₂ * (dualMeasure v) ^ 2 / 2 = -2 ∧
      (-2 : ℝ) ≠ 4 ∧
      σ₂ < merit P v * 2 / (dualMeasure v) ^ 2 := by
  let P : NLP 1 0 2 := ⟨fun _ ↦ 0, Fin.elim0, fun _ _ ↦ 1⟩
  let v : State 1 0 2 := ⟨0, Fin.elim0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let vdot₁ : State 1 0 2 := ⟨0, Fin.elim0, fun _ ↦ 1 / 2, fun _ ↦ 0, fun _ ↦ 1 / 2⟩
  let vdot₂ : State 1 0 2 := ⟨0, Fin.elim0, fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ -1⟩
  let vddot : State 1 0 2 := ⟨0, Fin.elim0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
  let σ₁ : ℝ := 1 / 2
  let σ₂ : ℝ := 2
  have hf : ContDiff ℝ 3 P.obj := contDiff_const
  have hEq : ∀ j, ContDiff ℝ 3 (P.eqCon j) := fun j ↦ j.elim0
  have hIneq : ∀ i, ContDiff ℝ 3 (P.ineqCon i) := fun _ ↦ contDiff_const
  have hgradObj : ∀ x i, (∇ P.obj x).ofLp i = 0 := fun x i ↦ by
    rw [grad_ofLp_eq_of_hasFDerivAt (hasFDerivAt_const (0 : ℝ) x) i]; rfl
  have hgradIneq : ∀ i x k, (∇ (P.ineqCon i) x).ofLp k = 0 := fun i x k ↦ by
    rw [grad_ofLp_eq_of_hasFDerivAt (hasFDerivAt_const (1 : ℝ) x) k]; rfl
  have hdual : dualMeasure v = 1 := by rw [dualMeasure_def]; simp [dotProduct, v]
  have hmerit : merit P v = 2 := by
    rw [merit_eq_sum_blocks]; simp [lagGradX_apply, P, v]
  have h1₁ : FirstOrderSystem P v σ₁ vdot₁ := by
    rw [firstOrderSystem_def]
    ext idx
    rcases idx with (i | j) | (i | (i | i))
    · rw [kktJacobian_mulVec_x, firstOrderRHS_def]
      simp [Matrix.mulVec, dotProduct, eqJac_apply, ineqJac_apply, hgradObj, hgradIneq,
        lagGradX_apply, vdot₁]
    · exact j.elim0
    · rw [kktJacobian_mulVec_w, firstOrderRHS_def]
      simp [Matrix.mulVec, dotProduct, ineqJac_apply, P, v, vdot₁]
    · rw [kktJacobian_mulVec_s, firstOrderRHS_def]; simp [v, vdot₁]
    · rw [kktJacobian_mulVec_z, firstOrderRHS_def, hdual]; simp [v, vdot₁, σ₁]; norm_num
  have h1₂ : FirstOrderSystem P v σ₂ vdot₂ := by
    rw [firstOrderSystem_def]
    ext idx
    rcases idx with (i | j) | (i | (i | i))
    · rw [kktJacobian_mulVec_x, firstOrderRHS_def]
      simp [Matrix.mulVec, dotProduct, eqJac_apply, ineqJac_apply, hgradObj, hgradIneq,
        lagGradX_apply, vdot₂]
    · exact j.elim0
    · rw [kktJacobian_mulVec_w, firstOrderRHS_def]
      simp [Matrix.mulVec, dotProduct, ineqJac_apply, P, v, vdot₂]
    · rw [kktJacobian_mulVec_s, firstOrderRHS_def]; simp [v, vdot₂]
    · rw [kktJacobian_mulVec_z, firstOrderRHS_def, hdual]; simp [v, vdot₂, σ₂]; norm_num
  have hderiv₁ : HasDerivAt (fun α ↦ merit P (arcEval v vdot₁ vddot α)) (-2) 0 := by
    have hd := hasDerivAt_merit_arcEval P v vdot₁ vddot (hf.contDiffAt.of_le (by norm_num))
      (fun j ↦ (hEq j).contDiffAt.of_le (by norm_num))
      (fun i ↦ (hIneq i).contDiffAt.of_le (by norm_num))
    rw [merit_arcEval_deriv_eq (by decide : 0 < 2) h1₁, hmerit, hdual] at hd
    convert hd using 1; norm_num [σ₁]
  have hderiv₂ : HasDerivAt (fun α ↦ merit P (arcEval v vdot₂ vddot α)) 4 0 := by
    have hd := hasDerivAt_merit_arcEval P v vdot₂ vddot (hf.contDiffAt.of_le (by norm_num))
      (fun j ↦ (hEq j).contDiffAt.of_le (by norm_num))
      (fun i ↦ (hIneq i).contDiffAt.of_le (by norm_num))
    rw [merit_arcEval_deriv_eq (by decide : 0 < 2) h1₂, hmerit, hdual] at hd
    convert hd using 1; norm_num [σ₂]
  refine ⟨P, v, vdot₁, vdot₂, vddot, σ₁, σ₂, hf, hEq, hIneq,
    isStrictlyPositive_ones 0 Fin.elim0, hmerit, hdual, ⟨by norm_num [σ₁], by norm_num [σ₁]⟩,
    h1₁, hderiv₁, ?_, by norm_num, by norm_num [σ₂], h1₂, hderiv₂, ?_, by norm_num, ?_⟩
  · rw [hmerit, hdual]; norm_num [σ₁]
  · rw [hmerit, hdual]; norm_num [σ₂]
  · rw [hmerit, hdual]; norm_num [σ₂]

/-! ### 3. Erratum 3: Literal Pointwise `(B2)` Fails to Bound Multipliers (Lemma 4.3) -/

/-- Counterexample showing that if Assumption `(B2)` is read pointwise at active indices
`{i | s_i^k = 0}` rather than at accumulation points, then `(B1)`, strict positivity,
`w^k = z^k`, `s^k ≠ 0` (vacuous pointwise active set), and nonincreasing merit `φ(v^k)` all
hold while `{z^k}` diverges to `+∞`. -/
theorem counterexample_lemma4_3_literal_B2 :
    ∃ (P : NLP 1 0 1) (v : ℕ → State 1 0 1),
      ContDiff ℝ 3 P.obj ∧
      (∀ j, ContDiff ℝ 3 (P.eqCon j)) ∧
      (∀ i, ContDiff ℝ 3 (P.ineqCon i)) ∧
      AssumptionB1 v ∧
      (∀ k, IsStrictlyPositive (v k)) ∧
      (∀ k, (v k).w = (v k).z) ∧
      (∀ k, (v k).s 0 ≠ 0) ∧
      (∀ k, merit P (v (k + 1)) ≤ merit P (v k)) ∧
      ¬ ∃ M : ℝ, ∀ k, |(v k).z 0| ≤ M := by
  let P : NLP 1 0 1 := ⟨fun _ ↦ 0, Fin.elim0, fun _ x ↦ (x.ofLp 0) ^ 2⟩
  let v : ℕ → State 1 0 1 := fun k ↦
    { x := WithLp.toLp 2 (fun _ ↦ 1 / ((k : ℝ) + 1))
      y := Fin.elim0
      w := fun _ ↦ (k : ℝ) + 1
      s := fun _ ↦ 1 / ((k : ℝ) + 1) ^ 2
      z := fun _ ↦ (k : ℝ) + 1 }
  have hB1 : AssumptionB1 v := (assumptionB1_iff v).mpr ⟨1, fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, v, sq_abs]
    rw [Real.sqrt_sq (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (le_of_lt hk)⟩
  have hpos : ∀ k, IsStrictlyPositive (v k) := fun k ↦
    (isStrictlyPositive_iff _).mpr
      ⟨fun _ ↦ by positivity, fun _ ↦ by positivity, fun _ ↦ by positivity⟩
  have hgradObj : ∀ x, (∇ P.obj x).ofLp 0 = 0 := fun x ↦ by
    rw [grad_ofLp_eq_of_hasFDerivAt (hasFDerivAt_const (0 : ℝ) x) 0]; rfl
  have hgradG : ∀ x, (∇ (P.ineqCon 0) x).ofLp 0 = 2 * x.ofLp 0 := fun x ↦ by
    rw [grad_ofLp_eq_of_hasFDerivAt (hasFDerivAt_coord_sq 0 x) 0]; simp [coordCLM_apply]
  have hmerit : ∀ k, merit P (v k) = 4 + 1 / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [merit_eq_sum_blocks]
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, lagGradX_apply, hgradObj, hgradG, P, v,
      add_zero, sub_self, zero_pow (by decide : 2 ≠ 0)]
    field_simp [hk]; ring
  refine ⟨P, v, contDiff_const, fun j ↦ j.elim0, fun _ ↦ (contDiff_coord 0).pow 2, hB1, hpos,
    fun _ ↦ rfl, fun k ↦ ne_of_gt (((isStrictlyPositive_iff _).mp (hpos k)).2.1 0), ?_, ?_⟩
  · intro k
    rw [hmerit (k + 1), hmerit k]; push_cast
    have hk1 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    have hle : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1 + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [one_div_le_one_div_of_le hk1 hle]
  · rintro ⟨M, hM⟩
    obtain ⟨k, hk⟩ := exists_nat_gt M
    have hle := hM k
    simp only [v, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] at hle
    linarith

/-! ### 4. Erratum 4: Indefinite Invertible `L̄(v)` Yields Singular `H̄(v)` and `k'(v)` -/

/-- Counterexample showing that invertibility of `L̄(v)` together with full column rank of `∇h(x)`
does not imply invertibility of `H̄(v) = (∇h(x))ᵀ L̄(v)⁻¹ ∇h(x)` or of `k'(v)` when `L̄(v)` is
indefinite. -/
theorem counterexample_lemma4_7_indefinite_Lbar :
    ∃ (P : NLP 2 1 1) (v : State 2 1 1),
      ContDiff ℝ 3 P.obj ∧
      (∀ j, ContDiff ℝ 3 (P.eqCon j)) ∧
      (∀ i, ContDiff ℝ 3 (P.ineqCon i)) ∧
      IsStrictlyPositive v ∧
      IsUnit (schurMatrixL P v) ∧
      (eqJac P v.x)ᵀ * eqJac P v.x = Matrix.of ![![(2 : ℝ)]] ∧
      ¬ IsUnit (schurMatrixH P v) ∧
      ¬ IsUnit (kktJacobian P v) := by
  let P : NLP 2 1 1 :=
    { obj := fun x ↦ ((x.ofLp 0) ^ 2 - (x.ofLp 1) ^ 2) / 2
      eqCon := fun _ x ↦ x.ofLp 0 + x.ofLp 1
      ineqCon := fun _ _ ↦ 1 }
  let v : State 2 1 1 := ⟨0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  have hf : ContDiff ℝ 3 P.obj :=
    (((contDiff_coord 0).pow 2).sub ((contDiff_coord 1).pow 2)).div_const 2
  have hEq : ∀ j, ContDiff ℝ 3 (P.eqCon j) := fun _ ↦ (contDiff_coord 0).add (contDiff_coord 1)
  have hIneq : ∀ i, ContDiff ℝ 3 (P.ineqCon i) := fun _ ↦ contDiff_const
  have hfdH : ∀ y, HasFDerivAt (P.eqCon 0) (coordCLM (0 : Fin 2) + coordCLM 1) y := fun y ↦
    (hasFDerivAt_coord 0 y).fun_add (hasFDerivAt_coord 1 y)
  have hgradH : ∀ x, (∇ (P.eqCon 0) x).ofLp 0 = 1 ∧ (∇ (P.eqCon 0) x).ofLp 1 = 1 := fun x ↦
    ⟨by rw [grad_ofLp_eq_of_hasFDerivAt (hfdH x) 0]; simp [coordCLM_apply],
     by rw [grad_ofLp_eq_of_hasFDerivAt (hfdH x) 1]; simp [coordCLM_apply]⟩
  have hgradG : ∀ x i, (∇ (P.ineqCon 0) x).ofLp i = 0 := fun x i ↦ by
    rw [grad_ofLp_eq_of_hasFDerivAt (hasFDerivAt_const (1 : ℝ) x) i]; rfl
  let Aobj : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (coordCLM (0 : Fin 2)).smulRight (coordCLM 0) - (coordCLM (1 : Fin 2)).smulRight (coordCLM 1)
  have hfdObj : ∀ y, HasFDerivAt P.obj (Aobj y + 0) y := fun y ↦ by
    have hsub := hasFDerivAt_div_const
      ((hasFDerivAt_coord_sq (0 : Fin 2) y).fun_sub (hasFDerivAt_coord_sq 1 y)) 2
    have hEqL : (2 : ℝ)⁻¹ • ((2 * y.ofLp 0) • coordCLM (0 : Fin 2) -
        (2 * y.ofLp 1) • coordCLM 1) = Aobj y + 0 := by
      ext w; simp [Aobj, coordCLM_apply, smul_eq_mul]; ring
    rwa [hEqL] at hsub
  have hhessObj : hessianMatrix P.obj v.x = Matrix.diagonal ![(1 : ℝ), -1] := by
    rw [hessianMatrix_of_fderiv_affine Aobj 0 hfdObj v.x]
    ext j k; fin_cases j <;> fin_cases k <;> simp [Aobj, coordCLM_apply]
  have hhessLag : P.lagrangianHessianMatrix v.x v.y v.w = Matrix.diagonal ![(1 : ℝ), -1] := by
    rw [P.lagrangianHessianMatrix_eq_sub v.y v.w (hf.contDiffAt.of_le (by norm_num))
      (fun j ↦ (hEq j).contDiffAt.of_le (by norm_num))
      (fun i ↦ (hIneq i).contDiffAt.of_le (by norm_num))]
    simp [hhessObj, hessianMatrix_of_fderiv_const _ hfdH,
      hessianMatrix_of_fderiv_const (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (fun y ↦ hasFDerivAt_const (1 : ℝ) y), P]
  have hL_eq : schurMatrixL P v = Matrix.diagonal ![(1 : ℝ), -1] := by
    rw [schurMatrixL_def, hhessLag]
    have hineq0 : ineqJac P v.x = 0 := by
      ext i j; fin_cases j; simp [ineqJac_apply, hgradG]
    simp [hineq0]
  have hL_sq : schurMatrixL P v * schurMatrixL P v = 1 := by
    rw [hL_eq]; ext j k; fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hL_inv : (schurMatrixL P v)⁻¹ = Matrix.diagonal ![(1 : ℝ), -1] := by
    rw [← hL_eq]; exact Matrix.inv_eq_right_inv hL_sq
  have heqJac : eqJac P v.x = Matrix.of ![![(1 : ℝ)], ![1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [eqJac_apply, (hgradH v.x).1, (hgradH v.x).2]
  have hgram : (eqJac P v.x)ᵀ * eqJac P v.x = Matrix.of ![![(2 : ℝ)]] := by
    rw [heqJac]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hHbar : schurMatrixH P v = 0 := by
    rw [schurMatrixH_def, heqJac, hL_inv]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨P, v, hf, hEq, hIneq, isStrictlyPositive_ones 0 (fun _ ↦ 0),
    isUnit_iff_exists.mpr ⟨schurMatrixL P v, hL_sq, hL_sq⟩, hgram, ?_, ?_⟩
  · rw [hHbar]
    exact not_isUnit_of_mulVec_eq_zero (u := fun _ ↦ 1) (fun h ↦ by simpa using congr_fun h 0)
      (by simp)
  · let d : State 2 1 1 := ⟨WithLp.toLp 2 ![1, -1], fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
    refine not_isUnit_of_mulVec_eq_zero (u := stateToVec d) ?_ ?_
    · intro h; have hy := congr_fun h (Sum.inl (Sum.inr 0)); simp [d] at hy
    · ext idx
      rcases idx with (i | j) | (i | (i | i))
      · rw [kktJacobian_mulVec_x, hhessLag, heqJac]
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ineqJac_apply, d]
      · rw [kktJacobian_mulVec_y, heqJac]; fin_cases j
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, d]
      · rw [kktJacobian_mulVec_w]; fin_cases i
        simp [Matrix.mulVec, dotProduct, ineqJac_apply, hgradG, d]
      · rw [kktJacobian_mulVec_s]; simp [d]
      · rw [kktJacobian_mulVec_z]; simp [d]

/-! ### 5. Erratum 5: Sign Errors in the Printed Formula for `(H^k)⁻¹` (Lemma 4.7) -/

/-- The paper's printed formula for `(H^k)⁻¹` in Lemma 4.7, which contains `+` signs in the
`(1, 1)` and `(2, 1)` blocks instead of `-`. -/
noncomputable def paperHInv {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  let Linv := (schurMatrixL P v)⁻¹
  let Hinv := (schurMatrixH P v)⁻¹
  let J := eqJac P v.x
  Matrix.fromBlocks (Linv + Linv * J * Hinv * Jᵀ * Linv) (Linv * J * Hinv) (Hinv * Jᵀ * Linv) Hinv

theorem paperHInv_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    paperHInv P v =
      Matrix.fromBlocks
        ((schurMatrixL P v)⁻¹ +
          (schurMatrixL P v)⁻¹ * eqJac P v.x * (schurMatrixH P v)⁻¹ *
            (eqJac P v.x)ᵀ * (schurMatrixL P v)⁻¹)
        ((schurMatrixL P v)⁻¹ * eqJac P v.x * (schurMatrixH P v)⁻¹)
        ((schurMatrixH P v)⁻¹ * (eqJac P v.x)ᵀ * (schurMatrixL P v)⁻¹)
        (schurMatrixH P v)⁻¹ := by rfl

/-- Counterexample showing on `NLP 2 1 1` (`n = 2 > m = 1 ≥ 0`, `p = 1 ≥ 1`) that the paper's
printed `paperHInv` fails to invert `schurBlockH` (its `(Sum.inr 0, Sum.inl 0)` entry is `2 ≠ 0`),
while the repaired `schurBlockHInv` satisfies `schurBlockH P v * schurBlockHInv P v = 1`. -/
theorem counterexample_lemma4_7_Hinv_signs :
    ∃ (P : NLP 2 1 1) (v : State 2 1 1),
      ContDiff ℝ 3 P.obj ∧
      (∀ j, ContDiff ℝ 3 (P.eqCon j)) ∧
      (∀ i, ContDiff ℝ 3 (P.ineqCon i)) ∧
      IsStrictlyPositive v ∧
      IsUnit (schurMatrixL P v) ∧
      IsUnit (schurMatrixH P v) ∧
      (schurBlockH P v * paperHInv P v) (Sum.inr 0) (Sum.inl 0) = 2 ∧
      schurBlockH P v * paperHInv P v ≠ 1 ∧
      schurBlockH P v * schurBlockHInv P v = 1 := by
  let P : NLP 2 1 1 :=
    { obj := fun x ↦ ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) / 2
      eqCon := fun _ x ↦ x.ofLp 0
      ineqCon := fun _ _ ↦ 1 }
  let v : State 2 1 1 := ⟨0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  have hf : ContDiff ℝ 3 P.obj :=
    (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).div_const 2
  have hEq : ∀ j, ContDiff ℝ 3 (P.eqCon j) := fun _ ↦ contDiff_coord 0
  have hIneq : ∀ i, ContDiff ℝ 3 (P.ineqCon i) := fun _ ↦ contDiff_const
  have heqJac : eqJac P v.x = Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0 := by
    ext i j; fin_cases j
    simp only [eqJac_apply, Matrix.of_apply]
    rw [grad_ofLp_eq_of_hasFDerivAt (hasFDerivAt_coord 0 v.x) i]
    fin_cases i <;> simp [coordCLM_apply]
  have hineqJac : ineqJac P v.x = 0 := by
    ext i j; fin_cases j
    rw [ineqJac_apply, grad_ofLp_eq_of_hasFDerivAt (hasFDerivAt_const (1 : ℝ) v.x) i]; rfl
  let Aobj : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (coordCLM (0 : Fin 2)).smulRight (coordCLM 0) + (coordCLM (1 : Fin 2)).smulRight (coordCLM 1)
  have hfdObj : ∀ y, HasFDerivAt P.obj (Aobj y + 0) y := fun y ↦ by
    have hsq := hasFDerivAt_div_const
      ((hasFDerivAt_coord_sq (0 : Fin 2) y).fun_add (hasFDerivAt_coord_sq 1 y)) 2
    have hEqL : (2 : ℝ)⁻¹ • ((2 * y.ofLp 0) • coordCLM (0 : Fin 2) +
        (2 * y.ofLp 1) • coordCLM 1) = Aobj y + 0 := by
      ext w; simp [Aobj, coordCLM_apply, smul_eq_mul]; ring
    rwa [hEqL] at hsq
  have hhessObj : hessianMatrix P.obj v.x = 1 := by
    rw [hessianMatrix_of_fderiv_affine Aobj 0 hfdObj v.x]
    ext j k; fin_cases j <;> fin_cases k <;> simp [Aobj, coordCLM_apply]
  have hL_eq : schurMatrixL P v = 1 := by
    rw [schurMatrixL_def, hineqJac,
      P.lagrangianHessianMatrix_eq_sub v.y v.w (hf.contDiffAt.of_le (by norm_num))
        (fun j ↦ (hEq j).contDiffAt.of_le (by norm_num))
        (fun i ↦ (hIneq i).contDiffAt.of_le (by norm_num))]
    simp [hhessObj, P,
      hessianMatrix_of_fderiv_const (coordCLM (0 : Fin 2)) (hasFDerivAt_coord 0),
      hessianMatrix_of_fderiv_const (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (fun y ↦ hasFDerivAt_const (1 : ℝ) y)]
  have hL_unit : IsUnit (schurMatrixL P v) := by rw [hL_eq]; exact isUnit_one
  have hH_eq : schurMatrixH P v = 1 := by
    rw [schurMatrixH_def, heqJac, hL_eq, matrix_one_inv]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hH_unit : IsUnit (schurMatrixH P v) := by rw [hH_eq]; exact isUnit_one
  have h21 : (schurBlockH P v * paperHInv P v) (Sum.inr 0) (Sum.inl 0) = 2 := by
    rw [schurBlockH_def, paperHInv_def, hL_eq, hH_eq, matrix_one_inv,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_apply₂₁, heqJac]
    simp [Matrix.mul_apply]
    norm_num
  refine ⟨P, v, hf, hEq, hIneq, isStrictlyPositive_ones 0 (fun _ ↦ 0), hL_unit, hH_unit, h21,
    ?_, schurBlockH_mul_inv P v hL_unit hH_unit⟩
  intro hEq1
  have h0 := congr_fun (congr_fun hEq1 (Sum.inr 0)) (Sum.inl 0)
  rw [h21] at h0
  simp at h0

/-! ### 6. Erratum 6: Sign Error in the Lower Bound on `α̃_k` (Lemma 4.9) -/

/-- Counterexample showing that the paper's printed formula
`(ζ₁ + √(ζ₁² + 4(1 - δ₁)ζ₀ζ₂)) / (2ζ₂)` in Lemma 4.9 can exceed `π / 2` and admits a step
`α = 1 / 2` strictly below it at which `(arcEval v vdot vddot α).w 0 < δ₁ * v.w 0`. -/
theorem counterexample_lemma4_9_tildeAlpha_sign :
    ∃ (δ₁ ζ₀ ζ₁ ζ₂ : ℝ) (v vdot vddot : State 1 0 1),
      δ₁ = 1 / 2 ∧ ζ₀ = 1 ∧ ζ₁ = 2 ∧ ζ₂ = 1 ∧
      IsStrictlyPositive v ∧
      (∀ i, ζ₀ ≤ v.w i ∧ ζ₀ ≤ v.s i ∧ ζ₀ ≤ v.z i) ∧
      (∀ i, |vdot.w i| ≤ ζ₁ ∧ |vdot.s i| ≤ ζ₁ ∧ |vdot.z i| ≤ ζ₁) ∧
      (∀ i, |vddot.w i| ≤ ζ₂ ∧ |vddot.s i| ≤ ζ₂ ∧ |vddot.z i| ≤ ζ₂) ∧
      let α_paper := (ζ₁ + Real.sqrt (ζ₁ ^ 2 + 4 * (1 - δ₁) * ζ₀ * ζ₂)) / (2 * ζ₂)
      Real.pi / 2 < α_paper ∧
      (1 / 2 : ℝ) < α_paper ∧
      (arcEval v vdot vddot (1 / 2)).w 0 < δ₁ * v.w 0 := by
  let δ₁ : ℝ := 1 / 2
  let ζ₀ : ℝ := 1
  let ζ₁ : ℝ := 2
  let ζ₂ : ℝ := 1
  let v : State 1 0 1 := ⟨0, Fin.elim0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let vdot : State 1 0 1 := ⟨0, Fin.elim0, fun _ ↦ 2, fun _ ↦ 0, fun _ ↦ 0⟩
  let vddot : State 1 0 1 := ⟨0, Fin.elim0, fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 0⟩
  have hsqrt : (2 : ℝ) < Real.sqrt (2 ^ 2 + 4 * (1 - (1 / 2 : ℝ)) * 1 * 1) := by
    rw [show (2 : ℝ) ^ 2 + 4 * (1 - (1 / 2 : ℝ)) * 1 * 1 = 6 by norm_num,
      Real.lt_sqrt (by norm_num)]
    norm_num
  have hgt2 : (2 : ℝ) < (ζ₁ + Real.sqrt (ζ₁ ^ 2 + 4 * (1 - δ₁) * ζ₀ * ζ₂)) / (2 * ζ₂) := by
    dsimp only [δ₁, ζ₀, ζ₁, ζ₂]; linarith
  have hviol : (arcEval v vdot vddot (1 / 2)).w 0 < δ₁ * v.w 0 := by
    rw [arcEval_w]
    have hsin : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 / 6 < Real.sin (1 / 2) :=
      Real.sin_gt_sub_cube (by norm_num)
    have hcos : Real.cos (1 / 2) ≤ 1 := Real.cos_le_one (1 / 2)
    dsimp only [δ₁, v, vdot, vddot]; linarith
  refine ⟨δ₁, ζ₀, ζ₁, ζ₂, v, vdot, vddot, rfl, rfl, rfl, rfl,
    isStrictlyPositive_ones 0 Fin.elim0, fun _ ↦ by norm_num [ζ₀, v],
    fun _ ↦ by norm_num [ζ₁, vdot], fun _ ↦ by norm_num [ζ₂, vddot],
    by linarith [Real.pi_lt_four], by linarith, hviol⟩

/-! ### 7. Erratum 7: Emptiness of the Fixed-`δ₂` Step-Size Set (Eq. `(alphaCheck)` & Lemma 4.11) -/

/-- Counterexample showing that a fixed threshold `δ₂` satisfying the Lemma 4.11 upper bound
`δ₂ ≤ 2 ε² (1 - σ)² / L` can make the step-size condition `φ(α) < φ(0) - δ₂` empty on
`(0, ᾱ]` when `ᾱ` is smaller than the unconstrained minimizer. -/
theorem counterexample_lemma4_11_fixed_delta2 :
    ∃ (φ : ℝ → ℝ) (ε σ L δ₂ αbar : ℝ),
      φ = (fun α ↦ 1 - 2 * α + α ^ 2) ∧
      ε = 1 ∧ σ = 0 ∧ L = 2 ∧ δ₂ = 3 / 4 ∧ αbar = 1 / 4 ∧
      0 < δ₂ ∧
      δ₂ ≤ 2 * ε ^ 2 * (1 - σ) ^ 2 / L ∧
      0 < αbar ∧
      (∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2), HasDerivAt φ (-2 + 2 * α) α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2), (-2 + 2 * α) - (-2) ≤ L * α) ∧
      (∀ α ∈ Set.Ioc (0 : ℝ) αbar, ¬ (φ α < φ 0 - δ₂)) := by
  let φ : ℝ → ℝ := fun α ↦ 1 - 2 * α + α ^ 2
  refine ⟨φ, 1, 0, 2, 3 / 4, 1 / 4, rfl, rfl, rfl, rfl, rfl, rfl,
    by norm_num, by norm_num, by norm_num, ?_, fun α _ ↦ by linarith,
    fun α hα ↦ by dsimp only [φ]; nlinarith [hα.1, hα.2]⟩
  intro α _
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - 2 * t) (0 - 2 * 1) α :=
    (hasDerivAt_const α (1 : ℝ)).sub ((hasDerivAt_id α).const_mul 2)
  convert h1.add (hasDerivAt_pow 2 α) using 1; ring

/-! ### 8. Erratum 8: Warm-Start Slack Reset Can Increase the Merit Function -/

/-- Counterexample showing that resetting `s' := g(x)` while keeping `(x, y, w, z)` fixed
preserves strict positivity (when `g(x) > 0`) yet can strictly increase the merit function
`φ(v) = ‖k(v)‖₂²` (here from `201` to `500`). -/
theorem counterexample_warmstart_slack_merit_increase :
    ∃ (P : NLP 1 0 1) (v : State 1 0 1),
      ContDiff ℝ 3 P.obj ∧
      (∀ j, ContDiff ℝ 3 (P.eqCon j)) ∧
      (∀ i, ContDiff ℝ 3 (P.ineqCon i)) ∧
      let v' : State 1 0 1 := { v with s := fun i ↦ P.ineqCon i v.x }
      IsStrictlyPositive v ∧
      IsStrictlyPositive v' ∧
      merit P v = 201 ∧
      merit P v' = 500 ∧
      merit P v < merit P v' := by
  let P : NLP 1 0 1 := ⟨fun _ ↦ 0, Fin.elim0, fun _ x ↦ x.ofLp 0 + 2⟩
  let v : State 1 0 1 := ⟨0, Fin.elim0, fun _ ↦ 10, fun _ ↦ 1, fun _ ↦ 10⟩
  let v' : State 1 0 1 := { v with s := fun i ↦ P.ineqCon i v.x }
  have hgradObj : (∇ P.obj v.x).ofLp 0 = 0 := by
    rw [grad_ofLp_eq_of_hasFDerivAt (hasFDerivAt_const (0 : ℝ) v.x) 0]; rfl
  have hgradG : (∇ (P.ineqCon 0) v.x).ofLp 0 = 1 := by
    have hd : HasFDerivAt (P.ineqCon 0) (coordCLM (0 : Fin 1)) v.x :=
      (hasFDerivAt_coord 0 v.x).add_const (2 : ℝ)
    rw [grad_ofLp_eq_of_hasFDerivAt hd 0]; simp [coordCLM_apply]
  have hmv : merit P v = 201 := by
    rw [merit_eq_sum_blocks]
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, lagGradX_apply, hgradObj, hgradG, P, v]
    norm_num
  have hmv' : merit P v' = 500 := by
    rw [merit_eq_sum_blocks]
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, lagGradX_apply, hgradObj, hgradG, P, v', v]
    norm_num
  exact ⟨P, v, contDiff_const, fun j ↦ j.elim0, fun _ ↦ (contDiff_coord 0).add contDiff_const,
    (isStrictlyPositive_iff _).mpr ⟨fun _ ↦ by norm_num [v], fun _ ↦ by norm_num [v],
      fun _ ↦ by norm_num [v]⟩,
    (isStrictlyPositive_iff _).mpr ⟨fun _ ↦ by norm_num [v', v], fun _ ↦ by norm_num [v', v, P],
      fun _ ↦ by norm_num [v', v]⟩,
    hmv, hmv', by linarith⟩

/-! ### 9. Section 5 Problem `(LD1)` and Remark 4.2 (Violation of Assumption `(B3)`) -/

/-- Test problem `(LD1)` from Section 5:
minimize `x₀` subject to `x₀² - x₁ - 1 = 0`, `x₀ - x₂ - 2 = 0`, `x₁ ≥ 0`, `x₂ ≥ 0`. -/
def ld1Program : NLP 3 2 2 where
  obj x := x.ofLp 0
  eqCon j x := match j with
    | ⟨0, _⟩ => (x.ofLp 0) ^ 2 - x.ofLp 1 - 1
    | ⟨1, _⟩ => x.ofLp 0 - x.ofLp 2 - 2
  ineqCon i x := match i with
    | ⟨0, _⟩ => x.ofLp 1
    | ⟨1, _⟩ => x.ofLp 2

@[simp] theorem ld1Program_obj (x : EuclideanSpace ℝ (Fin 3)) :
    ld1Program.obj x = x.ofLp 0 := by rfl

@[simp] theorem ld1Program_eqCon_zero (x : EuclideanSpace ℝ (Fin 3)) :
    ld1Program.eqCon 0 x = (x.ofLp 0) ^ 2 - x.ofLp 1 - 1 := by rfl

@[simp] theorem ld1Program_eqCon_one (x : EuclideanSpace ℝ (Fin 3)) :
    ld1Program.eqCon 1 x = x.ofLp 0 - x.ofLp 2 - 2 := by rfl

@[simp] theorem ld1Program_ineqCon_zero (x : EuclideanSpace ℝ (Fin 3)) :
    ld1Program.ineqCon 0 x = x.ofLp 1 := by rfl

@[simp] theorem ld1Program_ineqCon_one (x : EuclideanSpace ℝ (Fin 3)) :
    ld1Program.ineqCon 1 x = x.ofLp 2 := by rfl

/-- Explicit diagonal form of `L̄(v)` for problem `(LD1)`:
`L̄(v) = diag(-2 y₀, z₀ / s₀, z₁ / s₁)`. -/
theorem ld1_schurMatrixL_eq (v : State 3 2 2) :
    schurMatrixL ld1Program v =
      Matrix.diagonal ![(-2 * v.y 0), v.z 0 / v.s 0, v.z 1 / v.s 1] := by
  have hf : ContDiff ℝ 3 ld1Program.obj := contDiff_coord 0
  have hEq : ∀ j, ContDiff ℝ 3 (ld1Program.eqCon j) := fun j ↦ by
    fin_cases j
    · exact (((contDiff_coord 0).pow 2).sub (contDiff_coord 1)).sub contDiff_const
    · exact ((contDiff_coord 0).sub (contDiff_coord 2)).sub contDiff_const
  have hIneq : ∀ i, ContDiff ℝ 3 (ld1Program.ineqCon i) := fun i ↦ by
    fin_cases i
    · exact contDiff_coord 1
    · exact contDiff_coord 2
  let Aeq0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ((2 : ℝ) • coordCLM (0 : Fin 3)).smulRight (coordCLM 0)
  have hfdEq0 : ∀ y, HasFDerivAt (ld1Program.eqCon 0) (Aeq0 y + -(coordCLM (1 : Fin 3))) y :=
    fun y ↦ by
      have hd := ((hasFDerivAt_coord_sq (0 : Fin 3) y).fun_sub (hasFDerivAt_coord 1 y)).fun_sub
        (hasFDerivAt_const (1 : ℝ) y)
      have hEqL : (2 * y.ofLp 0) • coordCLM (0 : Fin 3) - coordCLM 1 - 0 =
          Aeq0 y + -(coordCLM (1 : Fin 3)) := by
        ext w; simp [Aeq0, coordCLM_apply, smul_eq_mul]; ring
      rwa [hEqL] at hd
  have hhessEq0 : hessianMatrix (ld1Program.eqCon 0) v.x =
      Matrix.of fun j k ↦ if j = 0 ∧ k = 0 then (2 : ℝ) else 0 := by
    rw [hessianMatrix_of_fderiv_affine Aeq0 (-(coordCLM 1)) hfdEq0 v.x]
    ext j k; fin_cases j <;> fin_cases k <;> simp [Aeq0, coordCLM_apply]
  have hfdEq1 : ∀ y, HasFDerivAt (ld1Program.eqCon 1) (coordCLM (0 : Fin 3) - coordCLM 2) y :=
    fun y ↦ ((hasFDerivAt_coord (0 : Fin 3) y).fun_sub (hasFDerivAt_coord 2 y)).sub_const (2 : ℝ)
  have hgradG0 : ∀ k, (∇ (ld1Program.ineqCon 0) v.x).ofLp k = if k = 1 then 1 else 0 := fun k ↦ by
    have hd : HasFDerivAt (ld1Program.ineqCon 0) (coordCLM (1 : Fin 3)) v.x :=
      hasFDerivAt_coord 1 v.x
    rw [grad_ofLp_eq_of_hasFDerivAt hd k]; fin_cases k <;> simp [coordCLM_apply]
  have hgradG1 : ∀ k, (∇ (ld1Program.ineqCon 1) v.x).ofLp k = if k = 2 then 1 else 0 := fun k ↦ by
    have hd : HasFDerivAt (ld1Program.ineqCon 1) (coordCLM (2 : Fin 3)) v.x :=
      hasFDerivAt_coord 2 v.x
    rw [grad_ofLp_eq_of_hasFDerivAt hd k]; fin_cases k <;> simp [coordCLM_apply]
  rw [schurMatrixL_def,
    ld1Program.lagrangianHessianMatrix_eq_sub v.y v.w (hf.contDiffAt.of_le (by norm_num))
      (fun j ↦ (hEq j).contDiffAt.of_le (by norm_num))
      (fun i ↦ (hIneq i).contDiffAt.of_le (by norm_num))]
  have hhessObj : hessianMatrix ld1Program.obj v.x = 0 :=
    hessianMatrix_of_fderiv_const (coordCLM 0) (hasFDerivAt_coord 0) v.x
  have hhessEq1 : hessianMatrix (ld1Program.eqCon 1) v.x = 0 :=
    hessianMatrix_of_fderiv_const _ hfdEq1 v.x
  have hhessIneq0 : hessianMatrix (ld1Program.ineqCon 0) v.x = 0 :=
    hessianMatrix_of_fderiv_const (coordCLM 1) (hasFDerivAt_coord 1) v.x
  have hhessIneq1 : hessianMatrix (ld1Program.ineqCon 1) v.x = 0 :=
    hessianMatrix_of_fderiv_const (coordCLM 2) (hasFDerivAt_coord 2) v.x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hhessObj, hhessEq0, hhessEq1,
      hhessIneq0, hhessIneq1, ineqJac_apply, hgradG0, hgradG1, div_eq_inv_mul]; ring

/-- Problem `(LD1)` violates Assumption `(B3)` on `Ω(ε)`: there exist a strictly positive
initial state `v₀` and `ε > 0` with `v₀ ∈ omegaSet ld1Program v₀ ε` such that
`schurMatrixL ld1Program v₀` is singular. -/
theorem ld1_violates_B3 :
    ∃ (v₀ : State 3 2 2) (ε : ℝ),
      0 < ε ∧
      IsStrictlyPositive v₀ ∧
      v₀ ∈ omegaSet ld1Program v₀ ε ∧
      ¬ IsUnit (schurMatrixL ld1Program v₀) := by
  let v₀ : State 3 2 2 := ⟨0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  have hv₀ : IsStrictlyPositive v₀ := isStrictlyPositive_ones 0 (fun _ ↦ 0)
  have hmerit1 : (1 : ℝ) ≤ merit ld1Program v₀ := by
    rw [merit_def]
    have hle := Finset.single_le_sum
      (f := fun idx : BlockIdx 3 2 2 ↦ (kktMap ld1Program v₀ idx) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Sum.inr (Sum.inr (Sum.inr (0 : Fin 2)))))
    simpa [v₀] using hle
  refine ⟨v₀, 1, one_pos, hv₀, init_mem_omegaSet ld1Program hv₀ one_pos hmerit1, ?_⟩
  rw [ld1_schurMatrixL_eq]
  refine not_isUnit_of_mulVec_eq_zero (u := ![1, 0, 0]) ?_ ?_
  · intro h; have h0 := congr_fun h 0; simp at h0
  · ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal, v₀]

/-! ### 10. Joint Non-Vacuity Witness for Proposition 2.1 and Remark 2.1 -/

/-- Concrete `C²` nonlinear program witnessing joint satisfiability of `(A1)`–`(A5)`:
minimize `((x₀)² + (x₁ + 1)²) / 2` subject to `x₀ - 1 = 0` and `x₁ ≥ 0`. -/
noncomputable def nonvacProgram : NLP 2 1 1 where
  obj x := ((x.ofLp 0) ^ 2 + (x.ofLp 1 + 1) ^ 2) / 2
  eqCon _ x := x.ofLp 0 - 1
  ineqCon _ x := x.ofLp 1

@[simp] theorem nonvacProgram_obj (x : EuclideanSpace ℝ (Fin 2)) :
    nonvacProgram.obj x = ((x.ofLp 0) ^ 2 + (x.ofLp 1 + 1) ^ 2) / 2 := by rfl

@[simp] theorem nonvacProgram_eqCon (j : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    nonvacProgram.eqCon j x = x.ofLp 0 - 1 := by rfl

@[simp] theorem nonvacProgram_ineqCon (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    nonvacProgram.ineqCon i x = x.ofLp 1 := by rfl

/-- Strictly complementary KKT state `(x = (1, 0), y = 1, w = 1, s = 0, z = 1)` for
`nonvacProgram`. -/
def nonvacKKTState : State 2 1 1 where
  x := WithLp.toLp 2 ![1, 0]
  y := fun _ ↦ 1
  w := fun _ ↦ 1
  s := fun _ ↦ 0
  z := fun _ ↦ 1

theorem nonvacKKTState_def :
    nonvacKKTState =
      { x := WithLp.toLp 2 ![1, 0]
        y := fun _ ↦ 1
        w := fun _ ↦ 1
        s := fun _ ↦ 0
        z := fun _ ↦ 1 } := by rfl

/-- Joint non-vacuity witness for Proposition 2.1 (`kktJacobian_isUnit_of_A1_A5`) and Remark 2.1
(`isIsolatedLocalMinOn_of_A1_A5`): `nonvacProgram` and `nonvacKKTState` satisfy `(A1)`, `(A2)`
(`ContDiffAt ℝ 2` smoothness), `(A3)`, `(A4)`, and `(A5)`, yielding both nonsingularity of the
KKT Jacobian and that `(1, 0)` is an isolated local minimizer. -/
theorem prop2_1_nonvacuous :
    ContDiffAt ℝ 2 nonvacProgram.obj nonvacKKTState.x ∧
    (∀ j, ContDiffAt ℝ 2 (nonvacProgram.eqCon j) nonvacKKTState.x) ∧
    (∀ i, ContDiffAt ℝ 2 (nonvacProgram.ineqCon i) nonvacKKTState.x) ∧
    (kktMap nonvacProgram nonvacKKTState = 0 ∧ IsNonneg nonvacKKTState) ∧
    nonvacProgram.HasLICQ nonvacKKTState.x ∧
    (∀ η : Fin 2 → ℝ, η ≠ 0 →
      0 < η ⬝ᵥ (nonvacProgram.lagrangianHessianMatrix nonvacKKTState.x
        nonvacKKTState.y nonvacKKTState.w *ᵥ η)) ∧
    (∀ i : Fin 1, 0 < nonvacKKTState.z i + nonvacKKTState.s i ∧
      nonvacKKTState.z i * nonvacKKTState.s i = 0) ∧
    IsUnit (kktJacobian nonvacProgram nonvacKKTState) ∧
    IsIsolatedLocalMinOn nonvacProgram.obj nonvacProgram.feasibleSet nonvacKKTState.x := by
  have hf : ContDiff ℝ 2 nonvacProgram.obj :=
    ((((contDiff_coord 0).pow 2).add (((contDiff_coord 1).add contDiff_const).pow 2)).div_const
      2).of_le (by norm_num)
  have hEq : ∀ j, ContDiff ℝ 2 (nonvacProgram.eqCon j) := fun _ ↦
    ((contDiff_coord 0).sub contDiff_const).of_le (by norm_num)
  have hIneq : ∀ i, ContDiff ℝ 2 (nonvacProgram.ineqCon i) := fun _ ↦
    (contDiff_coord 1).of_le (by norm_num)
  let Aobj : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (coordCLM (0 : Fin 2)).smulRight (coordCLM 0) + (coordCLM (1 : Fin 2)).smulRight (coordCLM 1)
  have hfdObj : ∀ y, HasFDerivAt nonvacProgram.obj (Aobj y + coordCLM (1 : Fin 2)) y := fun y ↦ by
    have ha : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1 + 1)
        (coordCLM (1 : Fin 2)) y := by
      simpa [add_zero] using (hasFDerivAt_coord (1 : Fin 2) y).fun_add (hasFDerivAt_const (1 : ℝ) y)
    have hsum := hasFDerivAt_div_const ((hasFDerivAt_coord_sq (0 : Fin 2) y).fun_add (ha.pow 2)) 2
    have hEqL : (2 : ℝ)⁻¹ • ((2 * y.ofLp 0) • coordCLM (0 : Fin 2) +
        ((2 : ℕ) • (y.ofLp 1 + 1) ^ (2 - 1)) • coordCLM 1) =
        Aobj y + coordCLM (1 : Fin 2) := by
      ext w; simp [Aobj, coordCLM_apply, smul_eq_mul]; ring
    rwa [hEqL] at hsum
  have hfdEq : ∀ y, HasFDerivAt (nonvacProgram.eqCon 0) (coordCLM (0 : Fin 2)) y := fun y ↦
    (hasFDerivAt_coord (0 : Fin 2) y).sub_const (1 : ℝ)
  have hfdIneq : ∀ y, HasFDerivAt (nonvacProgram.ineqCon 0) (coordCLM (1 : Fin 2)) y :=
    hasFDerivAt_coord (1 : Fin 2)
  have hA1 : kktMap nonvacProgram nonvacKKTState = 0 ∧ IsNonneg nonvacKKTState := by
    refine ⟨?_, (isNonneg_iff _).mpr ⟨fun _ ↦ by norm_num [nonvacKKTState],
      fun _ ↦ by norm_num [nonvacKKTState], fun _ ↦ by norm_num [nonvacKKTState]⟩⟩
    ext idx
    rcases idx with (i | j) | (i | (i | i))
    · simp only [kktMap_x, lagGradX_apply, Fin.sum_univ_one, Pi.zero_apply]
      rw [grad_ofLp_eq_of_hasFDerivAt (hfdObj _) i, grad_ofLp_eq_of_hasFDerivAt (hfdEq _) i,
        grad_ofLp_eq_of_hasFDerivAt (hfdIneq _) i]
      fin_cases i <;> simp [Aobj, coordCLM_apply, nonvacKKTState]
    · fin_cases j; simp [nonvacKKTState]
    · fin_cases i; simp [nonvacKKTState]
    · fin_cases i; simp [nonvacKKTState]
    · fin_cases i; simp [nonvacKKTState]
  have hA3 : nonvacProgram.HasLICQ nonvacKKTState.x := by
    rw [nonvacProgram.hasLICQ_iff_forall_sum_eq_zero]
    intro y w _ hsum
    simp only [Fin.sum_univ_one, (hfdEq _).fderiv, (hfdIneq _).fderiv] at hsum
    have h0 : y 0 = 0 := by
      have h := congr_arg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single 0 (1 : ℝ))) hsum
      simpa [coordCLM_apply] using h
    have h1 : w 0 = 0 := by
      have h := congr_arg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single 1 (1 : ℝ))) hsum
      simpa [coordCLM_apply] using h
    exact ⟨funext fun j ↦ by fin_cases j; exact h0, funext fun i ↦ by fin_cases i; exact h1⟩
  have hhessLag : nonvacProgram.lagrangianHessianMatrix nonvacKKTState.x
      nonvacKKTState.y nonvacKKTState.w = 1 := by
    have hhessObj : hessianMatrix nonvacProgram.obj nonvacKKTState.x = 1 := by
      rw [hessianMatrix_of_fderiv_affine Aobj (coordCLM 1) hfdObj nonvacKKTState.x]
      ext j k; fin_cases j <;> fin_cases k <;> simp [Aobj, coordCLM_apply]
    rw [nonvacProgram.lagrangianHessianMatrix_eq_sub nonvacKKTState.y nonvacKKTState.w
      hf.contDiffAt (fun j ↦ (hEq j).contDiffAt) (fun i ↦ (hIneq i).contDiffAt)]
    simp [hhessObj, hessianMatrix_of_fderiv_const _ hfdEq,
      hessianMatrix_of_fderiv_const _ hfdIneq]
  have hA4 : ∀ η : Fin 2 → ℝ, η ≠ 0 →
      0 < η ⬝ᵥ (nonvacProgram.lagrangianHessianMatrix nonvacKKTState.x
        nonvacKKTState.y nonvacKKTState.w *ᵥ η) := by
    intro η hη
    rw [hhessLag, Matrix.one_mulVec]
    simp only [dotProduct, Fin.sum_univ_two]
    have hne : η 0 ≠ 0 ∨ η 1 ≠ 0 := by
      by_contra h; push Not at h; apply hη; ext i; fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg (η 1))
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg (η 0)) (mul_self_pos.mpr h1)
  have hA5 : ∀ i : Fin 1, 0 < nonvacKKTState.z i + nonvacKKTState.s i ∧
      nonvacKKTState.z i * nonvacKKTState.s i = 0 := fun _ ↦ by norm_num [nonvacKKTState]
  exact ⟨hf.contDiffAt, fun j ↦ (hEq j).contDiffAt, fun i ↦ (hIneq i).contDiffAt,
    hA1, hA3, hA4, hA5,
    (kktJacobian_isUnit_of_A1_A5 nonvacProgram nonvacKKTState hf.contDiffAt
      (fun j ↦ (hEq j).contDiffAt) (fun i ↦ (hIneq i).contDiffAt) hA1 hA3 hA4 hA5).1,
    isIsolatedLocalMinOn_of_A1_A5 nonvacProgram nonvacKKTState hf.contDiffAt
      (fun j ↦ (hEq j).contDiffAt) (fun i ↦ (hIneq i).contDiffAt) hA1 hA3 hA4 hA5⟩

/-! ### 11. Note 9: Failure of Global Uniqueness in Proposition 3.1 -/

/-- Counterexample showing that Proposition 3.1 (`\label{yiy22}`, `2nArc.tex:443-449`) does not
hold globally on `(0, 1]`: for the smooth program `min (x₀^2 - 4)^2` subject to `1 ≥ 0`, with
`v₀ = (2, 1, 1, 1)` and `ε = 1 / 2`, we have `v₀ ∈ Ω(ε)`, uniform boundedness of `x` on `Ω(ε)`
(`(B1)`), `s₀ ≥ 1 / 32` everywhere on `Ω(ε)` (vacuous active set with `m = 0`, so both pointwise
`(B2)` and accumulation-point `AssumptionB2LimitLICQ` hold for every sequence in `Ω(ε)`), uniform
invertibility of `L̄(v)` on `Ω(ε)` with `|(L̄(v))⁻¹ 0 0| ≤ 1 / 15` (`(B3)`), and one-sided
Lipschitz merit derivative along any elliptic arc (`(B4)`), yet for every `t ∈ (0, 1]` there are
two distinct strictly positive solutions `v₁(t) ≠ v₂(t)` of `k(v(t)) = t • k(v₀)` (with
`v₁(1) = v₀` and `v₂(1) ∈ Ω(ε)`). -/
theorem counterexample_prop3_1_global_uniqueness :
    ∃ (P : NLP 1 0 1) (v₀ : State 1 0 1) (ε : ℝ),
      ContDiff ℝ 3 P.obj ∧
      (∀ j, ContDiff ℝ 3 (P.eqCon j)) ∧
      (∀ i, ContDiff ℝ 3 (P.ineqCon i)) ∧
      0 < ε ∧
      v₀ ∈ omegaSet P v₀ ε ∧
      (∀ v ∈ omegaSet P v₀ ε, ‖v.x‖ ≤ 3) ∧
      (∀ v ∈ omegaSet P v₀ ε, (1 / 32 : ℝ) ≤ v.s 0) ∧
      (∀ v ∈ omegaSet P v₀ ε,
        IsUnit (schurMatrixL P v) ∧ |(schurMatrixL P v)⁻¹ 0 0| ≤ (1 / 15 : ℝ)) ∧
      (∀ vseq : ℕ → State 1 0 1, (∀ k, vseq k ∈ omegaSet P v₀ ε) →
        AssumptionB1 vseq ∧ AssumptionB2LimitLICQ P vseq) ∧
      (∀ v vdot vddot : State 1 0 1, ∃ L > 0, ∃ φ' : ℝ → ℝ,
        (∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun t ↦ merit P (arcEval v vdot vddot t)) (φ' α) α) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2), φ' α - φ' 0 ≤ L * α)) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ∃ v₁ v₂ : State 1 0 1,
          v₁ ≠ v₂ ∧
          IsStrictlyPositive v₁ ∧ IsStrictlyPositive v₂ ∧
          kktMap P v₁ = t • kktMap P v₀ ∧
          kktMap P v₂ = t • kktMap P v₀) ∧
      (∃ v₂ : State 1 0 1, v₂ ≠ v₀ ∧ v₂ ∈ omegaSet P v₀ ε ∧ kktMap P v₂ = kktMap P v₀) := by
  let P : NLP 1 0 1 := ⟨fun x ↦ ((x.ofLp 0) ^ 2 - 4) ^ 2, Fin.elim0, fun _ _ ↦ 1⟩
  let v₀ : State 1 0 1 :=
    { x := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
      y := Fin.elim0
      w := fun _ ↦ 1
      s := fun _ ↦ 1
      z := fun _ ↦ 1 }
  let ε : ℝ := 1 / 2
  have hf : ContDiff ℝ 3 P.obj :=
    (((contDiff_coord (0 : Fin 1)).pow 2).sub contDiff_const).pow 2
  have hEq : ∀ j, ContDiff ℝ 3 (P.eqCon j) := fun j ↦ j.elim0
  have hIneq : ∀ i, ContDiff ℝ 3 (P.ineqCon i) := fun _ ↦ contDiff_const
  have hfdObj : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt P.obj ((4 * x.ofLp 0 * ((x.ofLp 0) ^ 2 - 4)) • coordCLM (0 : Fin 1)) x :=
    fun x ↦ by
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y.ofLp 0) ^ 2 - 4)
          ((2 * x.ofLp 0) • coordCLM (0 : Fin 1)) x :=
        (hasFDerivAt_coord_sq (0 : Fin 1) x).sub_const 4
      have hpow := hsub.pow 2
      have hEqL : ((2 : ℕ) • ((x.ofLp 0) ^ 2 - 4) ^ (2 - 1)) •
            ((2 * x.ofLp 0) • coordCLM (0 : Fin 1)) =
          (4 * x.ofLp 0 * ((x.ofLp 0) ^ 2 - 4)) • coordCLM (0 : Fin 1) := by
        ext u; simp [coordCLM_apply, smul_eq_mul]; ring
      rwa [hEqL] at hpow
  have hfdIneq : ∀ (i : Fin 1) (x : EuclideanSpace ℝ (Fin 1)),
      HasFDerivAt (P.ineqCon i) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
    fun _ x ↦ hasFDerivAt_const (1 : ℝ) x
  have hgradObj : ∀ (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1),
      (∇ P.obj x).ofLp i = 4 * x.ofLp 0 * ((x.ofLp 0) ^ 2 - 4) := fun x i ↦ by
    fin_cases i
    change (∇ P.obj x).ofLp 0 = 4 * x.ofLp 0 * ((x.ofLp 0) ^ 2 - 4)
    rw [grad_ofLp_eq_of_hasFDerivAt (hfdObj x) 0]
    simp [coordCLM_apply]
  have hgradIneq : ∀ (i : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) (k : Fin 1),
      (∇ (P.ineqCon i) x).ofLp k = 0 := fun i x k ↦ by
    rw [grad_ofLp_eq_of_hasFDerivAt (hfdIneq i x) k]; rfl
  have hhessObj : ∀ x : EuclideanSpace ℝ (Fin 1),
      hessianMatrix P.obj x = Matrix.of fun _ _ ↦ 12 * (x.ofLp 0) ^ 2 - 16 := fun x ↦ by
    have hfun : fderiv ℝ P.obj =
        fun y : EuclideanSpace ℝ (Fin 1) ↦
          (4 * y.ofLp 0 * ((y.ofLp 0) ^ 2 - 4)) • coordCLM (0 : Fin 1) :=
      funext fun y ↦ (hfdObj y).fderiv
    have hpoly : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ 4 * y.ofLp 0 * ((y.ofLp 0) ^ 2 - 4))
        ((12 * (x.ofLp 0) ^ 2 - 16) • coordCLM (0 : Fin 1)) x := by
      have hrewrite :
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ 4 * y.ofLp 0 * ((y.ofLp 0) ^ 2 - 4)) =
            fun y ↦ 4 * (y.ofLp 0) ^ 3 - 16 * y.ofLp 0 := by ext y; ring
      rw [hrewrite]
      have h3 := ((hasFDerivAt_coord (0 : Fin 1) x).pow 3).const_mul (4 : ℝ)
      have h1 := (hasFDerivAt_coord (0 : Fin 1) x).const_mul (16 : ℝ)
      have hdiff := h3.fun_sub h1
      have hEqL : (4 : ℝ) • (((3 : ℕ) • (x.ofLp 0) ^ (3 - 1)) • coordCLM (0 : Fin 1)) -
          (16 : ℝ) • coordCLM (0 : Fin 1) = (12 * (x.ofLp 0) ^ 2 - 16) • coordCLM (0 : Fin 1) := by
        ext u; simp [coordCLM_apply, smul_eq_mul]; ring
      rwa [hEqL] at hdiff
    have h2 : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 1) ↦
          (4 * y.ofLp 0 * ((y.ofLp 0) ^ 2 - 4)) • coordCLM (0 : Fin 1))
        (((12 * (x.ofLp 0) ^ 2 - 16) • coordCLM (0 : Fin 1)).smulRight (coordCLM (0 : Fin 1))) x :=
      hpoly.smul_const (coordCLM (0 : Fin 1))
    ext j k
    fin_cases j; fin_cases k
    change hessianMatrix P.obj x 0 0 = 12 * (x.ofLp 0) ^ 2 - 16
    rw [hessianMatrix_apply, hfun, h2.fderiv]
    simp [coordCLM_apply]
  have hLbar : ∀ v : State 1 0 1,
      schurMatrixL P v = Matrix.of fun _ _ ↦ 12 * (v.x.ofLp 0) ^ 2 - 16 := fun v ↦ by
    have hineqZero : ineqJac P v.x = 0 := by
      ext j i; simp [ineqJac_apply, hgradIneq]
    have hlag : P.lagrangianHessianMatrix v.x v.y v.w = hessianMatrix P.obj v.x := by
      rw [P.lagrangianHessianMatrix_eq_sub v.y v.w (hf.contDiffAt.of_le (by norm_num))
        (fun j ↦ (hEq j).contDiffAt.of_le (by norm_num))
        (fun i ↦ (hIneq i).contDiffAt.of_le (by norm_num))]
      simp [hessianMatrix_of_fderiv_const 0 (hfdIneq 0)]
    rw [schurMatrixL_def, hlag, hhessObj, hineqZero]
    simp
  have hmerit : ∀ v : State 1 0 1,
      merit P v = (4 * v.x.ofLp 0 * ((v.x.ofLp 0) ^ 2 - 4)) ^ 2 +
        (1 - v.s 0) ^ 2 + (v.w 0 - v.z 0) ^ 2 + (v.z 0 * v.s 0) ^ 2 := fun v ↦ by
    rw [merit_eq_sum_blocks]
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, lagGradX_apply, hgradObj,
      hgradIneq, sub_zero]
    simp only [P]
    ring
  have hmerit0 : merit P v₀ = 1 := by
    rw [hmerit]; norm_num [v₀]
  have hv₀_pos : IsStrictlyPositive v₀ := isStrictlyPositive_ones v₀.x Fin.elim0
  have hv₀_mem : v₀ ∈ omegaSet P v₀ ε :=
    init_mem_omegaSet P hv₀_pos (by norm_num [ε]) (by rw [hmerit0]; norm_num [ε])
  have hmin0 : minCompl v₀ = 1 := by simp [minCompl_def, v₀]
  have hx_bound : ∀ v ∈ omegaSet P v₀ ε, ‖v.x‖ ≤ 3 := fun v hv ↦ by
    rw [mem_omegaSet_iff] at hv
    have hφle : merit P v ≤ 1 := by rw [← hmerit0]; exact hv.2.2.1
    have hsq : (4 * v.x.ofLp 0 * ((v.x.ofLp 0) ^ 2 - 4)) ^ 2 ≤ 1 := by
      rw [hmerit] at hφle
      nlinarith [sq_nonneg (1 - v.s 0), sq_nonneg (v.w 0 - v.z 0), sq_nonneg (v.z 0 * v.s 0)]
    have habs : |v.x.ofLp 0| ≤ 3 := by
      by_contra hgt
      push Not at hgt
      have hmul : 1 < |4 * v.x.ofLp 0 * ((v.x.ofLp 0) ^ 2 - 4)| := by
        have hx2 : 9 < (v.x.ofLp 0) ^ 2 := by nlinarith [sq_abs (v.x.ofLp 0)]
        have hpos : 0 < (v.x.ofLp 0) ^ 2 - 4 := by linarith
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hpos]
        nlinarith
      have hsqgt : 1 < (4 * v.x.ofLp 0 * ((v.x.ofLp 0) ^ 2 - 4)) ^ 2 := by
        nlinarith [sq_abs (4 * v.x.ofLp 0 * ((v.x.ofLp 0) ^ 2 - 4))]
      linarith
    have hnorm : ‖v.x‖ = |v.x.ofLp 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    linarith
  have hs_bound : ∀ v ∈ omegaSet P v₀ ε, (1 / 32 : ℝ) ≤ v.s 0 := fun v hv ↦ by
    rw [mem_omegaSet_iff] at hv
    have hφge : (1 / 2 : ℝ) ≤ merit P v := hv.2.1
    have hφle : merit P v ≤ 1 := by rw [← hmerit0]; exact hv.2.2.1
    have hzs : (1 / 4 : ℝ) ≤ v.z 0 * v.s 0 := by
      have hmc := hv.2.2.2
      rw [hmin0, hmerit0, div_one, mul_one] at hmc
      have hle := minCompl_le v 0
      linarith
    have hsq : (1 - v.s 0) ^ 2 ≤ 15 / 16 := by
      rw [hmerit] at hφle
      nlinarith [sq_nonneg (4 * v.x.ofLp 0 * ((v.x.ofLp 0) ^ 2 - 4)),
        sq_nonneg (v.w 0 - v.z 0)]
    nlinarith
  have hB3 : ∀ v ∈ omegaSet P v₀ ε,
      IsUnit (schurMatrixL P v) ∧ |(schurMatrixL P v)⁻¹ 0 0| ≤ (1 / 15 : ℝ) := fun v hv ↦ by
    rw [mem_omegaSet_iff] at hv
    have hφle : merit P v ≤ 1 := by rw [← hmerit0]; exact hv.2.2.1
    have hsq : (4 * v.x.ofLp 0 * ((v.x.ofLp 0) ^ 2 - 4)) ^ 2 ≤ 1 := by
      rw [hmerit] at hφle
      nlinarith [sq_nonneg (1 - v.s 0), sq_nonneg (v.w 0 - v.z 0), sq_nonneg (v.z 0 * v.s 0)]
    set u : ℝ := |v.x.ofLp 0|
    have hu0 : 0 ≤ u := abs_nonneg _
    have hu2 : u ^ 2 = (v.x.ofLp 0) ^ 2 := sq_abs _
    have hband : u ≤ 1 / 4 ∨ 7 / 4 ≤ u := by
      by_contra hmid
      push Not at hmid
      have hgt1 : 1 < 4 * u * (4 - u ^ 2) := by
        rcases le_or_gt u (3 / 2) with hle | hgt
        · nlinarith [hmid.1, hle]
        · nlinarith [hmid.2, hgt]
      have habs : |4 * v.x.ofLp 0 * ((v.x.ofLp 0) ^ 2 - 4)| = 4 * u * (4 - u ^ 2) := by
        have hneg : (v.x.ofLp 0) ^ 2 - 4 < 0 := by nlinarith [hmid.2, hu2]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_neg hneg, ← hu2]
        ring
      have : 1 < (4 * v.x.ofLp 0 * ((v.x.ofLp 0) ^ 2 - 4)) ^ 2 := by
        nlinarith [sq_abs (4 * v.x.ofLp 0 * ((v.x.ofLp 0) ^ 2 - 4)), habs]
      linarith
    have hdiag : (15 : ℝ) ≤ |12 * (v.x.ofLp 0) ^ 2 - 16| := by
      rcases hband with hlo | hhi
      · have hneg : 12 * (v.x.ofLp 0) ^ 2 - 16 ≤ -15 := by nlinarith [hu0, hlo, hu2]
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hpos : 15 ≤ 12 * (v.x.ofLp 0) ^ 2 - 16 := by nlinarith [hu0, hhi, hu2]
        rw [abs_of_nonneg (by linarith)]; linarith
    have hne : 12 * (v.x.ofLp 0) ^ 2 - 16 ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hdiag; linarith
    have hdet : (schurMatrixL P v).det = 12 * (v.x.ofLp 0) ^ 2 - 16 := by
      rw [hLbar, Matrix.det_fin_one]; rfl
    have hunit : IsUnit (schurMatrixL P v) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet]
      exact isUnit_iff_ne_zero.mpr hne
    have hinv00 : (schurMatrixL P v)⁻¹ 0 0 = (12 * (v.x.ofLp 0) ^ 2 - 16)⁻¹ := by
      have hmul := Matrix.mul_nonsing_inv (schurMatrixL P v)
        ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
      have h00 := congr_fun (congr_fun hmul 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h00
      have hL00 : schurMatrixL P v 0 0 = 12 * (v.x.ofLp 0) ^ 2 - 16 := by rw [hLbar]; rfl
      rw [hL00] at h00
      exact eq_inv_of_mul_eq_one_right h00
    refine ⟨hunit, ?_⟩
    rw [hinv00, abs_inv]
    simpa [one_div] using inv_anti₀ (by norm_num) hdiag
  have hB12 : ∀ vseq : ℕ → State 1 0 1, (∀ k, vseq k ∈ omegaSet P v₀ ε) →
      AssumptionB1 vseq ∧ AssumptionB2LimitLICQ P vseq := fun vseq hvseq ↦ by
    rw [assumptionB1_iff, assumptionB2LimitLICQ_def]
    refine ⟨⟨3, fun k ↦ hx_bound (vseq k) (hvseq k)⟩, ⟨?_, 1, by norm_num, fun _ y ↦ ?_⟩⟩
    · intro φ xBar sBar _ _ hs y w hw _
      have hs0 : (1 / 32 : ℝ) ≤ sBar 0 :=
        ge_of_tendsto ((tendsto_pi_nhds.mp hs) 0)
          (Filter.Eventually.of_forall fun k ↦ hs_bound (vseq (φ k)) (hvseq (φ k)))
      refine ⟨funext fun j ↦ j.elim0, funext fun i ↦ ?_⟩
      fin_cases i
      exact hw 0 (by linarith)
    · simp [dotProduct]
  have hB4 : ∀ v vdot vddot : State 1 0 1, ∃ L > 0, ∃ φ' : ℝ → ℝ,
      (∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun t ↦ merit P (arcEval v vdot vddot t)) (φ' α) α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2), φ' α - φ' 0 ≤ L * α) := fun v vdot vddot ↦ by
    let g : ℝ → ℝ := fun t ↦ merit P (arcEval v vdot vddot t)
    have hcoord_cd : ∀ (a b c : ℝ),
        ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ a - b * Real.sin t + c * (1 - Real.cos t)) :=
      fun a b c ↦
        (contDiff_const.sub (contDiff_const.mul Real.contDiff_sin)).add
          (contDiff_const.mul (contDiff_const.sub Real.contDiff_cos))
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
      have hg_eq : g = fun t ↦
          (4 * (v.x.ofLp 0 - vdot.x.ofLp 0 * Real.sin t + vddot.x.ofLp 0 * (1 - Real.cos t)) *
            ((v.x.ofLp 0 - vdot.x.ofLp 0 * Real.sin t +
              vddot.x.ofLp 0 * (1 - Real.cos t)) ^ 2 - 4)) ^ 2 +
          (1 - (v.s 0 - vdot.s 0 * Real.sin t + vddot.s 0 * (1 - Real.cos t))) ^ 2 +
          ((v.w 0 - vdot.w 0 * Real.sin t + vddot.w 0 * (1 - Real.cos t)) -
            (v.z 0 - vdot.z 0 * Real.sin t + vddot.z 0 * (1 - Real.cos t))) ^ 2 +
          ((v.z 0 - vdot.z 0 * Real.sin t + vddot.z 0 * (1 - Real.cos t)) *
            (v.s 0 - vdot.s 0 * Real.sin t + vddot.s 0 * (1 - Real.cos t))) ^ 2 := by
        ext t
        dsimp only [g]
        rw [hmerit]
        simp
      rw [hg_eq]
      have hx := hcoord_cd (v.x.ofLp 0) (vdot.x.ofLp 0) (vddot.x.ofLp 0)
      have hs := hcoord_cd (v.s 0) (vdot.s 0) (vddot.s 0)
      have hw := hcoord_cd (v.w 0) (vdot.w 0) (vddot.w 0)
      have hz := hcoord_cd (v.z 0) (vdot.z 0) (vddot.z 0)
      exact (((((contDiff_const.mul hx).mul ((hx.pow 2).sub contDiff_const)).pow 2).add
        ((contDiff_const.sub hs).pow 2)).add ((hw.sub hz).pow 2)).add ((hz.mul hs).pow 2)
    have hderiv_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := by
      simpa using hg_cd.iterate_deriv 1
    have hcont2 : Continuous (deriv (deriv g)) :=
      hderiv_cd.continuous_deriv (by simp)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont2.continuousOn : ContinuousOn (deriv (deriv g)) (Set.Icc 0 (Real.pi / 2)))
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), deriv g,
      fun α _ ↦ (hg_cd.differentiable (by simp) α).hasDerivAt, fun α hα ↦ ?_⟩
    have hnorm := (convex_Icc (0 : ℝ) (Real.pi / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hderiv_cd.differentiable (by simp) x)
      (fun x hx ↦ le_trans (hM x hx) (le_max_left M (1 : ℝ)))
      (Set.left_mem_Icc.mpr (by positivity)) hα
    exact le_trans (le_abs_self _)
      (by simpa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hα.1] using hnorm)
  let mkState : ℝ → ℝ → State 1 0 1 := fun x₀ t ↦
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ x₀), Fin.elim0, fun _ ↦ t, fun _ ↦ 1, fun _ ↦ t⟩
  have hkkt : ∀ (x₀ t : ℝ), x₀ ^ 2 = 4 → kktMap P (mkState x₀ t) = t • kktMap P v₀ :=
    fun x₀ t hx4 ↦ by
      ext idx
      rcases idx with (i | j) | (i | (i | i))
      · fin_cases i
        change kktMap P (mkState x₀ t) (Sum.inl (Sum.inl 0)) =
          (t • kktMap P v₀) (Sum.inl (Sum.inl 0))
        simp only [kktMap_x, lagGradX_apply, hgradObj, hgradIneq, Fin.sum_univ_one,
          Fin.sum_univ_zero, Pi.smul_apply, smul_eq_mul, mkState, v₀]
        simp [hx4]; norm_num
      · exact j.elim0
      · fin_cases i
        simp [P, mkState, v₀]
      · fin_cases i
        simp [kktMap_s, mkState, v₀]
      · fin_cases i
        simp [kktMap_z, mkState, v₀]
  refine ⟨P, v₀, ε, hf, hEq, hIneq, by norm_num [ε], hv₀_mem, hx_bound, hs_bound, hB3, hB12, hB4,
    ?_, ?_⟩
  · intro t ht
    refine ⟨mkState 2 t, mkState (-2) t, ?_, ?_, ?_, ?_, ?_⟩
    · intro hEqv
      have hx := congr_arg (fun v : State 1 0 1 ↦ v.x.ofLp 0) hEqv
      norm_num [mkState] at hx
    · exact (isStrictlyPositive_iff _).mpr ⟨fun _ ↦ ht.1, fun _ ↦ zero_lt_one, fun _ ↦ ht.1⟩
    · exact (isStrictlyPositive_iff _).mpr ⟨fun _ ↦ ht.1, fun _ ↦ zero_lt_one, fun _ ↦ ht.1⟩
    · exact hkkt 2 t (by norm_num)
    · exact hkkt (-2) t (by norm_num)
  · refine ⟨mkState (-2) 1, ?_, ?_, ?_⟩
    · intro hEqv
      have hx := congr_arg (fun v : State 1 0 1 ↦ v.x.ofLp 0) hEqv
      norm_num [mkState, v₀] at hx
    · rw [mem_omegaSet_iff]
      refine ⟨isStrictlyPositive_ones (mkState (-2) 1).x Fin.elim0, ?_, ?_, ?_⟩
      · rw [hmerit]; norm_num [mkState, ε]
      · rw [hmerit, hmerit0]; norm_num [mkState]
      · rw [hmerit, hmerit0, hmin0]; norm_num [mkState, minCompl_def]
    · simpa using hkkt (-2) 1 (by norm_num)

/-! ### 12. Note 10: Failure of Uniform `ᾱ > 0` Without `s ≤ g(x)` (Lemma 4.10) -/

/-- Counterexample showing that Lemma 4.10 (`\label{barAlpha}`, `2nArc.tex:1620-1634`) cannot
hold without assuming `(v k).s i ≤ P.ineqCon i (v k).x` (which is not implied by
`v k ∈ Ω(ε)`): under `ContDiff ℝ 3` smoothness, `0 < ε`, `v₀ > 0`, `v k ∈ Ω(ε)`, `(B1)`,
`(B2)` (`AssumptionB2LimitLICQ`), `(B3)` (`IsUnit L̄` and `IsUnit H̄`), `(v k).w = (v k).z`,
`0 < P.ineqCon 0 (v k).x < (v k).s 0`, `FirstOrderSystem P (v k) 0 (vdot k)`, and
`SecondOrderSystem alg P (v k) (vdot k) (vddot k)` for every `alg`, no uniform `α_bar > 0`
preserves `0 < P.ineqCon 0 (arcEval (v k) (vdot k) (vddot k) α).x` for all `k` and
`α ∈ (0, α_bar]`. -/
theorem counterexample_lemma4_10_barAlpha_without_s_le_g :
    ∃ (P : NLP 2 1 1) (v₀ : State 2 1 1) (ε : ℝ) (v vdot vddot : ℕ → State 2 1 1),
      ContDiff ℝ 3 P.obj ∧
      (∀ j, ContDiff ℝ 3 (P.eqCon j)) ∧
      (∀ i, ContDiff ℝ 3 (P.ineqCon i)) ∧
      0 < ε ∧
      IsStrictlyPositive v₀ ∧
      (∀ k, v k ∈ omegaSet P v₀ ε) ∧
      AssumptionB1 v ∧
      AssumptionB2LimitLICQ P v ∧
      (∀ k, IsUnit (schurMatrixL P (v k)) ∧ IsUnit (schurMatrixH P (v k))) ∧
      (∀ k, (v k).w = (v k).z ∧
        0 < P.ineqCon 0 (v k).x ∧ P.ineqCon 0 (v k).x < (v k).s 0) ∧
      (∀ k, FirstOrderSystem P (v k) 0 (vdot k) ∧
        ∀ alg, SecondOrderSystem alg P (v k) (vdot k) (vddot k)) ∧
      ¬ ∃ α_bar > 0, ∀ k, ∀ α ∈ Set.Ioc (0 : ℝ) α_bar,
        0 < P.ineqCon 0 (arcEval (v k) (vdot k) (vddot k) α).x := by
  let P : NLP 2 1 1 :=
    { obj := fun x ↦ ((x.ofLp 0) ^ 2 + (x.ofLp 1 + 2) ^ 2) / 2
      eqCon := fun _ x ↦ x.ofLp 0
      ineqCon := fun _ x ↦ x.ofLp 1 }
  let v₀ : State 2 1 1 := ⟨WithLp.toLp 2 ![0, 1 / 2], fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 1⟩
  let ε : ℝ := 1
  let v : ℕ → State 2 1 1 := fun k ↦
    ⟨WithLp.toLp 2 ![0, 1 / ((k : ℝ) + 2)], fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1⟩
  let vdot : ℕ → State 2 1 1 := fun k ↦
    ⟨WithLp.toLp 2 ![0, 1 / ((k : ℝ) + 2) + 1 / 2], fun _ ↦ 0,
      fun _ ↦ -1 / 2, fun _ ↦ 3 / 2, fun _ ↦ -1 / 2⟩
  let vddot : ℕ → State 2 1 1 := fun _ ↦
    ⟨WithLp.toLp 2 ![0, 3 / 4], fun _ ↦ 0, fun _ ↦ 3 / 4, fun _ ↦ 3 / 4, fun _ ↦ 3 / 4⟩
  have hf : ContDiff ℝ 3 P.obj :=
    (((contDiff_coord 0).pow 2).add (((contDiff_coord 1).add contDiff_const).pow 2)).div_const 2
  have hEq : ∀ j, ContDiff ℝ 3 (P.eqCon j) := fun _ ↦ contDiff_coord 0
  have hIneq : ∀ i, ContDiff ℝ 3 (P.ineqCon i) := fun _ ↦ contDiff_coord 1
  let Aobj : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (coordCLM (0 : Fin 2)).smulRight (coordCLM 0) + (coordCLM (1 : Fin 2)).smulRight (coordCLM 1)
  have hfdObj : ∀ y, HasFDerivAt P.obj (Aobj y + (2 : ℝ) • coordCLM (1 : Fin 2)) y := fun y ↦ by
    have ha : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1 + 2)
        (coordCLM (1 : Fin 2)) y := by
      simpa [add_zero] using (hasFDerivAt_coord (1 : Fin 2) y).fun_add (hasFDerivAt_const (2 : ℝ) y)
    have hsum := hasFDerivAt_div_const ((hasFDerivAt_coord_sq (0 : Fin 2) y).fun_add (ha.pow 2)) 2
    have hEqL : (2 : ℝ)⁻¹ • ((2 * y.ofLp 0) • coordCLM (0 : Fin 2) +
        ((2 : ℕ) • (y.ofLp 1 + 2) ^ (2 - 1)) • coordCLM 1) =
        Aobj y + (2 : ℝ) • coordCLM (1 : Fin 2) := by
      ext w; simp [Aobj, coordCLM_apply, smul_eq_mul]; ring
    rwa [hEqL] at hsum
  have hgradObj : ∀ x, (∇ P.obj x).ofLp 0 = x.ofLp 0 ∧
      (∇ P.obj x).ofLp 1 = x.ofLp 1 + 2 := fun x ↦
    ⟨by rw [grad_ofLp_eq_of_hasFDerivAt (hfdObj x) 0]; simp [Aobj, coordCLM_apply],
     by rw [grad_ofLp_eq_of_hasFDerivAt (hfdObj x) 1]; simp [Aobj, coordCLM_apply]⟩
  have hgradEq : ∀ x, (∇ (P.eqCon 0) x).ofLp 0 = 1 ∧ (∇ (P.eqCon 0) x).ofLp 1 = 0 := fun x ↦
    ⟨by rw [grad_ofLp_eq_of_hasFDerivAt (hasFDerivAt_coord 0 x) 0]; simp [coordCLM_apply],
     by rw [grad_ofLp_eq_of_hasFDerivAt (hasFDerivAt_coord 0 x) 1]; simp [coordCLM_apply]⟩
  have hgradIneq : ∀ x, (∇ (P.ineqCon 0) x).ofLp 0 = 0 ∧
      (∇ (P.ineqCon 0) x).ofLp 1 = 1 := fun x ↦
    ⟨by rw [grad_ofLp_eq_of_hasFDerivAt (hasFDerivAt_coord 1 x) 0]; simp [coordCLM_apply],
     by rw [grad_ofLp_eq_of_hasFDerivAt (hasFDerivAt_coord 1 x) 1]; simp [coordCLM_apply]⟩
  have heqJac : ∀ x, eqJac P x = Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0 := fun x ↦ by
    ext i j; fin_cases j; fin_cases i <;> simp [eqJac_apply, (hgradEq x).1, (hgradEq x).2]
  have hineqJac : ∀ x, ineqJac P x = Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0 := fun x ↦ by
    ext i j; fin_cases j; fin_cases i <;> simp [ineqJac_apply, (hgradIneq x).1, (hgradIneq x).2]
  have hhessObj : ∀ x, hessianMatrix P.obj x = 1 := fun x ↦ by
    rw [hessianMatrix_of_fderiv_affine Aobj ((2 : ℝ) • coordCLM 1) hfdObj x]
    ext j k; fin_cases j <;> fin_cases k <;> simp [Aobj, coordCLM_apply]
  have hhessEq0 : ∀ x j, hessianMatrix (P.eqCon j) x = 0 := fun x j ↦ by
    fin_cases j
    exact hessianMatrix_of_fderiv_const (coordCLM (0 : Fin 2)) (hasFDerivAt_coord 0) x
  have hhessIneq0 : ∀ x i, hessianMatrix (P.ineqCon i) x = 0 := fun x i ↦ by
    fin_cases i
    exact hessianMatrix_of_fderiv_const (coordCLM (1 : Fin 2)) (hasFDerivAt_coord 1) x
  have hhessLag : ∀ x y w, P.lagrangianHessianMatrix x y w = 1 := fun x y w ↦ by
    rw [P.lagrangianHessianMatrix_eq_sub y w (hf.contDiffAt.of_le (by norm_num))
      (fun j ↦ (hEq j).contDiffAt.of_le (by norm_num))
      (fun i ↦ (hIneq i).contDiffAt.of_le (by norm_num))]
    simp [hhessObj, hhessEq0, hhessIneq0]
  have ha_bounds : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 2) ∧ 1 / ((k : ℝ) + 2) ≤ 1 / 2 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hk⟩
  have hv₀_pos : IsStrictlyPositive v₀ := (isStrictlyPositive_iff _).mpr
    ⟨fun _ ↦ one_pos, fun _ ↦ by norm_num [v₀], fun _ ↦ one_pos⟩
  have hmerit0 : merit P v₀ = 17 / 2 := by
    rw [merit_eq_sum_blocks]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, lagGradX_apply, hgradObj, hgradEq, hgradIneq,
      P, v₀]
    norm_num
  have hmin0 : minCompl v₀ = 2 := by simp [minCompl_def, v₀]
  have hmerit_k : ∀ k, merit P (v k) = 2 * (1 / ((k : ℝ) + 2)) ^ 2 + 3 := fun k ↦ by
    rw [merit_eq_sum_blocks]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, lagGradX_apply, hgradObj, hgradEq, hgradIneq,
      P, v]
    norm_num; field_simp; ring
  have hOmega : ∀ k, v k ∈ omegaSet P v₀ ε := fun k ↦ by
    rw [mem_omegaSet_iff]
    have ha := ha_bounds k
    have hmk : merit P (v k) ≤ merit P v₀ := by
      rw [hmerit_k, hmerit0]; nlinarith [ha.1, ha.2]
    have hdiv : merit P (v k) / merit P v₀ ≤ 1 :=
      div_le_one_of_le₀ hmk (by rw [hmerit0]; norm_num)
    refine ⟨isStrictlyPositive_ones (v k).x (fun _ ↦ 0), ?_, hmk, ?_⟩
    · rw [hmerit_k]; dsimp only [ε]; nlinarith [sq_nonneg (1 / ((k : ℝ) + 2))]
    · rw [hmin0, show minCompl (v k) = 1 from by simp [minCompl_def, v]]
      linarith
  have hB1 : AssumptionB1 v := (assumptionB1_iff v).mpr ⟨1, fun k ↦ by
    have ha := ha_bounds k
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, v, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0), zero_add]
    rw [Real.sqrt_sq (le_of_lt ha.1)]
    linarith [ha.2]⟩
  have hB2 : AssumptionB2LimitLICQ P v := by
    rw [assumptionB2LimitLICQ_def]
    refine ⟨fun _ xBar _ _ _ _ y w _ hLin ↦ ?_, 1, one_pos, fun k y ↦ ?_⟩
    · rw [heqJac, hineqJac] at hLin
      have hy0 : y 0 = 0 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hLin 0
      have hw0 : w 0 = 0 := by simpa [Matrix.mulVec, dotProduct] using congr_fun hLin 1
      exact ⟨funext fun j ↦ by fin_cases j; exact hy0, funext fun i ↦ by fin_cases i; exact hw0⟩
    · rw [heqJac]
      simp [Matrix.mulVec, dotProduct]
  have hB3 : ∀ k, IsUnit (schurMatrixL P (v k)) ∧ IsUnit (schurMatrixH P (v k)) := fun k ↦ by
    have hLk : schurMatrixL P (v k) = Matrix.diagonal ![1, (2 : ℝ)] := by
      rw [schurMatrixL_def, hhessLag, hineqJac]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, v]; norm_num
    have hLmul : schurMatrixL P (v k) * Matrix.diagonal ![1, (1 / 2 : ℝ)] = 1 := by
      rw [hLk]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hLmul' : Matrix.diagonal ![1, (1 / 2 : ℝ)] * schurMatrixL P (v k) = 1 := by
      rw [hLk]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hLinv : (schurMatrixL P (v k))⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ)] :=
      Matrix.inv_eq_right_inv hLmul
    have hHk : schurMatrixH P (v k) = 1 := by
      rw [schurMatrixH_def, heqJac, hLinv]
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    exact ⟨isUnit_iff_exists.mpr ⟨_, hLmul, hLmul'⟩, by rw [hHk]; exact isUnit_one⟩
  have hSys : ∀ k, FirstOrderSystem P (v k) 0 (vdot k) ∧
      ∀ alg, SecondOrderSystem alg P (v k) (vdot k) (vddot k) := fun k ↦ by
    have hThird : lagThirdDerivVec P (v k) (vdot k) = 0 := by
      rw [lagThirdDerivVec_def]
      have hfun : (fun x' ↦ P.lagrangianHessianMatrix x' (v k).y (v k).w *ᵥ (vdot k).x.ofLp) =
          fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (vdot k).x.ofLp := by
        ext x' i; rw [hhessLag]
      rw [hfun, (hasFDerivAt_const _ (v k).x).fderiv]
      rfl
    have hz2 : ∀ i : Fin 1, -(2 * (vdot k).z i * (vdot k).s i) = 3 / 2 := fun i ↦ by
      fin_cases i; simp [vdot]; norm_num
    have hExact : secondOrderRHSExact P (v k) (vdot k) =
        Sum.elim (Sum.elim (0 : Fin 2 → ℝ) (0 : Fin 1 → ℝ))
          (Sum.elim (0 : Fin 1 → ℝ) (Sum.elim (0 : Fin 1 → ℝ) fun _ ↦ (3 / 2 : ℝ))) := by
      ext (⟨i | j⟩ | ⟨i | ⟨i | i⟩⟩) <;>
        simp [secondOrderRHSExact_def, eqHessMulVec_def, ineqHessMulVec_def, eqHessQuad_def,
          ineqHessQuad_def, hhessEq0, hhessIneq0, hThird, hz2]
    have hApprox : secondOrderRHSApprox P (v k) (vdot k) =
        Sum.elim (Sum.elim (0 : Fin 2 → ℝ) (0 : Fin 1 → ℝ))
          (Sum.elim (0 : Fin 1 → ℝ) (Sum.elim (0 : Fin 1 → ℝ) fun _ ↦ (3 / 2 : ℝ))) := by
      ext (⟨i | j⟩ | ⟨i | ⟨i | i⟩⟩) <;>
        simp [secondOrderRHSApprox_def, eqHessMulVec_def, ineqHessMulVec_def, eqHessQuad_def,
          ineqHessQuad_def, hhessEq0, hhessIneq0, hz2]
    have hRHS2 : ∀ alg, secondOrderRHS alg P (v k) (vdot k) =
        Sum.elim (Sum.elim (0 : Fin 2 → ℝ) (0 : Fin 1 → ℝ))
          (Sum.elim (0 : Fin 1 → ℝ) (Sum.elim (0 : Fin 1 → ℝ) fun _ ↦ (3 / 2 : ℝ))) :=
      fun alg ↦ by cases alg <;> simp [secondOrderRHS_def, hExact, hApprox]
    refine ⟨?_, fun alg ↦ ?_⟩
    · rw [firstOrderSystem_def]
      ext idx
      rcases idx with (i | j) | (i | (i | i))
      · rw [kktJacobian_mulVec_x, firstOrderRHS_def, hhessLag, Matrix.one_mulVec, heqJac,
          hineqJac]
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, lagGradX_apply, hgradObj, hgradIneq, v, vdot]; ring
      · fin_cases j
        rw [kktJacobian_mulVec_y, firstOrderRHS_def, heqJac]
        simp [Matrix.mulVec, dotProduct, P, v, vdot]
      · fin_cases i
        rw [kktJacobian_mulVec_w, firstOrderRHS_def, hineqJac]
        simp [Matrix.mulVec, dotProduct, P, v, vdot]; ring
      · fin_cases i
        rw [kktJacobian_mulVec_s, firstOrderRHS_def]; simp [v, vdot]
      · fin_cases i
        rw [kktJacobian_mulVec_z, firstOrderRHS_def]; simp [v, vdot]; norm_num
    · rw [secondOrderSystem_def, hRHS2]
      ext idx
      rcases idx with (i | j) | (i | (i | i))
      · rw [kktJacobian_mulVec_x, hhessLag, Matrix.one_mulVec, heqJac, hineqJac]
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, vddot]
      · fin_cases j
        rw [kktJacobian_mulVec_y, heqJac]
        simp [Matrix.mulVec, dotProduct, vddot]
      · fin_cases i
        rw [kktJacobian_mulVec_w, hineqJac]
        simp [Matrix.mulVec, dotProduct, vddot]
      · fin_cases i
        rw [kktJacobian_mulVec_s]; simp [vddot]
      · fin_cases i
        rw [kktJacobian_mulVec_z]; simp [v, vddot]; norm_num
  refine ⟨P, v₀, ε, v, vdot, vddot, hf, hEq, hIneq, by norm_num [ε], hv₀_pos, hOmega, hB1, hB2,
    hB3, fun k ↦ ⟨rfl, (ha_bounds k).1, by
      have hk2 : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by simpa [one_div] using (ha_bounds k).2
      simp [P, v]; linarith⟩,
    hSys, ?_⟩
  rintro ⟨α_bar, hα_pos, hAll⟩
  let β : ℝ := min α_bar (1 / 8)
  have hβ_pos : 0 < β := lt_min hα_pos (by norm_num)
  have hβ_le_bar : β ≤ α_bar := min_le_left _ _
  have hβ_le_8 : β ≤ 1 / 8 := min_le_right _ _
  have hsin_gt : β / 2 < Real.sin β := by
    have hcube := Real.sin_gt_sub_cube hβ_pos
    have hpow : β ^ 3 / 6 ≤ β / 384 := by nlinarith [sq_nonneg β]
    linarith
  have hcos_le : 1 - Real.cos β ≤ β ^ 2 := by
    have hcos_nn : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
    have hsin_sq : (Real.sin β) ^ 2 ≤ β ^ 2 := by
      have h : |Real.sin β| ≤ |β| := Real.abs_sin_le_abs
      have hsq : |Real.sin β| ^ 2 ≤ |β| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using hsq
    have hsq : (1 - Real.cos β) * (1 + Real.cos β) = (Real.sin β) ^ 2 := by
      rw [Real.sin_sq]; ring
    have hnn : 0 ≤ 1 - Real.cos β := sub_nonneg.mpr (Real.cos_le_one β)
    have hmul : 0 ≤ (1 - Real.cos β) * Real.cos β := mul_nonneg hnn hcos_nn
    linarith
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (5 / 32) * β by positivity)
  have hpos_g := hAll k β ⟨hβ_pos, hβ_le_bar⟩
  have hsin_pos : 0 < Real.sin β := by linarith
  have hak_lt : 1 / ((k : ℝ) + 2) < (5 / 32) * β := by
    have hle : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hshift : (5 / 32 : ℝ) * β < (1 / 2) * Real.sin β - (3 / 4) * (1 - Real.cos β) := by
    nlinarith [sq_nonneg β]
  have ha_sin : 0 < (1 / ((k : ℝ) + 2)) * Real.sin β := mul_pos (ha_bounds k).1 hsin_pos
  have hg_eval : P.ineqCon 0 (arcEval (v k) (vdot k) (vddot k) β).x =
      1 / ((k : ℝ) + 2) - (1 / ((k : ℝ) + 2) + 1 / 2) * Real.sin β +
        (3 / 4) * (1 - Real.cos β) := by
    simp [P, v, vdot, vddot]
  linarith

end Papers.arxiv_2406_00436
