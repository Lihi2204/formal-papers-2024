module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Luca Saluzzi, and Tizian
   Wenzel, "A comparison study of supervised learning techniques for the approximation of high
   dimensional functions and feedback control", arXiv:2402.01402 (v1, 2024-02-02),
   https://arxiv.org/abs/2402.01402. Original paper copyright (c) 2024 Mathias Oster, Luca Saluzzi,
   and Tizian Wenzel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_2402_01402.HJBVerification
public import Papers.arxiv_2402_01402.RiccatiLQR

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# State-Dependent Riccati Equation (SDRE), Surrogate Feedback, and Two-Boxes Stabilization

Lean 4 formalization of the state-dependent Riccati equation (SDRE) feedback law, pointwise
existence and uniqueness, surrogate value-function gradient feedback error bounds, and Two-Boxes
(TB) local exponential stabilization from Subsection 2.1, Subsection 3.2.2, and Subsection 4.4 of
Mathias Oster, Luca Saluzzi, and Tizian Wenzel, *A comparison study of supervised learning
techniques for the approximation of high dimensional functions and feedback control*
(`arXiv:2402.01402v1`).

## Main declarations

* `Papers.arxiv_2402_01402.OptimalControl.sdreFeedback`,
  `Papers.arxiv_2402_01402.OptimalControl.IsPointwiseStabilizingSDRE`,
  `Papers.arxiv_2402_01402.OptimalControl.existsUnique_isPointwiseStabilizingSDRE`,
  `Papers.arxiv_2402_01402.OptimalControl.isPointwiseStabilizingSDRE_const_iff`,
  `Papers.arxiv_2402_01402.OptimalControl.sdre_duplicated_stateWeight_fin_one_witness`,
  `Papers.arxiv_2402_01402.OptimalControl.surrogateFeedback`,
  `Papers.arxiv_2402_01402.OptimalControl.norm_surrogateFeedback_sub_optimalFeedback_le`,
  `Papers.arxiv_2402_01402.OptimalControl.twoBoxesFeedback`,
  `Papers.arxiv_2402_01402.OptimalControl.hasFDerivAt_twoBoxesClosedLoop_zero`,
  `Papers.arxiv_2402_01402.OptimalControl.twoBoxes_locally_exponentially_stable`.

## Source correspondence

* `main.tex` (`arXiv:2402.01402v1`):
  - Subsection 2.1 (`\label{control_sdre_feed}`, lines 262–276):
    `sdreFeedback` through `sdre_duplicated_stateWeight_fin_one_witness`.
  - Subsection 3.2.2 (lines 477–486) and Subsection 4.4 (lines 1050–1063): `surrogateFeedback`
    through `twoBoxes_locally_exponentially_stable`.

## Formalization Notes

* Equation (10) (`\label{sdre}`, line 269) duplicates `+ Q = -Q(y)`; pointwise SDRE uses `+ Q(y) =
  0` (`IsPointwiseStabilizingSDRE`, `sdre_duplicated_stateWeight_fin_one_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2402_01402.OptimalControl

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix MatrixOrder Topology

section SDRE
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- The **state-dependent Riccati equation (SDRE) feedback law**
`u(y) = -(R⁻¹ * (B y)ᵀ * P y) *ᵥ y`. -/
noncomputable def sdreFeedback (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : (n → ℝ) → Matrix n n ℝ) (y : n → ℝ) : m → ℝ := -(R⁻¹ * (B y)ᵀ * P y) *ᵥ y

/-- Definitional formula for `OptimalControl.sdreFeedback`. -/
theorem sdreFeedback_def (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : (n → ℝ) → Matrix n n ℝ) (y : n → ℝ) :
    sdreFeedback B R P y = -(R⁻¹ * (B y)ᵀ * P y) *ᵥ y := rfl

@[simp, grind =]
theorem sdreFeedback_apply (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : (n → ℝ) → Matrix n n ℝ) (y : n → ℝ) (j : m) :
    sdreFeedback B R P y j = -((R⁻¹ * (B y)ᵀ * P y) *ᵥ y) j := by
  simp [sdreFeedback_def, Matrix.neg_mulVec]

/-- Pointwise identification of `OptimalControl.sdreFeedback` with `Matrix.careGain`. -/
theorem sdreFeedback_eq_neg_careGain_mulVec (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : (n → ℝ) → Matrix n n ℝ) (y : n → ℝ) :
    sdreFeedback B R P y = -(Matrix.careGain (B y) R (P y) *ᵥ y) := by
  rw [sdreFeedback_def, Matrix.careGain_def, Matrix.neg_mulVec]

section WithDecidableEqN
variable [DecidableEq n]

/-- `P : (n → ℝ) → Matrix n n ℝ` is a **pointwise stabilizing SDRE solution** for `(A y, B y, R,
Q y)` if `(P y).PosSemidef` and `Matrix.IsStabilizingCARE (A y) (B y) R (Q y) (P y)` hold at every
state `y`. -/
def IsPointwiseStabilizingSDRE (A : (n → ℝ) → Matrix n n ℝ) (B : (n → ℝ) → Matrix n m ℝ)
    (R : Matrix m m ℝ) (Q P : (n → ℝ) → Matrix n n ℝ) : Prop :=
  ∀ y : n → ℝ, (P y).PosSemidef ∧ Matrix.IsStabilizingCARE (A y) (B y) R (Q y) (P y)

/-- Definitional formula for `OptimalControl.IsPointwiseStabilizingSDRE`. -/
theorem isPointwiseStabilizingSDRE_def (A : (n → ℝ) → Matrix n n ℝ)
    (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ) (Q P : (n → ℝ) → Matrix n n ℝ) :
    IsPointwiseStabilizingSDRE A B R Q P =
      (∀ y : n → ℝ, (P y).PosSemidef ∧ Matrix.IsStabilizingCARE (A y) (B y) R (Q y) (P y)) := rfl

@[simp, grind =]
theorem isPointwiseStabilizingSDRE_iff {A : (n → ℝ) → Matrix n n ℝ}
    {B : (n → ℝ) → Matrix n m ℝ} {R : Matrix m m ℝ} {Q P : (n → ℝ) → Matrix n n ℝ} :
    IsPointwiseStabilizingSDRE A B R Q P ↔
      ∀ y : n → ℝ, (P y).PosSemidef ∧ Matrix.IsStabilizingCARE (A y) (B y) R (Q y) (P y) := Iff.rfl

/-- **Pointwise existence and uniqueness of the stabilizing SDRE solution**: under `R.PosDef`,
pointwise `Q(y).PosSemidef`, pointwise Hurwitz stabilizability of `(A y, B y)`, and pointwise
Hurwitz detectability of `(A y, CFC.sqrt (Q y))`, there exists a unique matrix field `P` satisfying
`IsPointwiseStabilizingSDRE A B R Q P`. -/
theorem existsUnique_isPointwiseStabilizingSDRE {A : (n → ℝ) → Matrix n n ℝ}
    {B : (n → ℝ) → Matrix n m ℝ} {R : Matrix m m ℝ} {Q : (n → ℝ) → Matrix n n ℝ}
    (hQ : ∀ y, (Q y).PosSemidef) (hR : R.PosDef)
    (hstab : ∀ y, LQR.IsHurwitzStabilizable (A y) (B y))
    (hdet : ∀ y, LQR.IsHurwitzDetectable (A y) (CFC.sqrt (Q y))) :
    ∃! P : (n → ℝ) → Matrix n n ℝ, IsPointwiseStabilizingSDRE A B R Q P := by
  have hpt : ∀ y : n → ℝ,
      ∃! Py : Matrix n n ℝ, Py.PosSemidef ∧ Matrix.IsStabilizingCARE (A y) (B y) R (Q y) Py := by
    intro y
    obtain ⟨⟨Py, hPy_stab, hPy_uniq⟩, hPy_psd⟩ :=
      LQR.existsUnique_isStabilizingCARE (hQ y) hR (hstab y) (hdet y)
    exact ⟨Py, ⟨hPy_psd Py hPy_stab, hPy_stab⟩, fun P' ⟨_, hP'_stab⟩ ↦ hPy_uniq P' hP'_stab⟩
  choose P hP hP_uniq using hpt
  exact ⟨P, hP, fun P' hP' ↦ funext fun y ↦ hP_uniq y (P' y) (hP' y)⟩

/-- **Constant-coefficient LQR reduction of SDRE**: when `A`, `B`, and `Q` are constant and
`R.IsSymm`, `IsPointwiseStabilizingSDRE` holds iff `P` is a constant positive semidefinite
stabilizing CARE solution `P₀`. -/
theorem isPointwiseStabilizingSDRE_const_iff {A₀ Q₀ : Matrix n n ℝ} {B₀ : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hR : R.IsSymm) {P : (n → ℝ) → Matrix n n ℝ} :
    IsPointwiseStabilizingSDRE (fun _ ↦ A₀) (fun _ ↦ B₀) R (fun _ ↦ Q₀) P ↔
      ∃ P₀ : Matrix n n ℝ, P₀.PosSemidef ∧ Matrix.IsStabilizingCARE A₀ B₀ R Q₀ P₀ ∧
        P = fun _ ↦ P₀ :=
  ⟨fun hP ↦ ⟨P 0, (hP 0).1, (hP 0).2, funext fun y ↦
    Matrix.eq_of_isStabilizingCARE hR (hP y).2 (hP 0).2⟩,
   fun ⟨_, hP₀_psd, hP₀_stab, hP⟩ ↦ hP ▸ fun _ ↦ ⟨hP₀_psd, hP₀_stab⟩⟩
end WithDecidableEqN
end SDRE

section SDREWitness

/-- **Scalar `Fin 1` comparison witness for the duplicated `+ Q = -Q(y)` term in Eq. (10)**:
for `A = 0`, `B = 1`, `R = (1 / 2) • 1`, and `Q = c • 1` (`c > 0`) on `Fin 1`, the unique positive
semidefinite CARE solution (`Aᵀ P + P A - P B R⁻¹ Bᵀ P + Q = 0`) is `P_care = √(c / 2) • 1`, whereas
the literal equation `Aᵀ P + P A - P B R⁻¹ Bᵀ P + Q = -Q` has positive semidefinite solution
`P_dup = √c • 1 ≠ P_care`. -/
theorem sdre_duplicated_stateWeight_fin_one_witness {c : ℝ} (hc : 0 < c) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := c • 1
    let P_care : Matrix (Fin 1) (Fin 1) ℝ := Real.sqrt (c / 2) • 1
    let P_dup : Matrix (Fin 1) (Fin 1) ℝ := Real.sqrt c • 1
    P_care.PosSemidef ∧ Matrix.IsStabilizingCARE A B R Q P_care ∧
      P_dup.PosSemidef ∧ (Aᵀ * P_dup + P_dup * A - P_dup * B * R⁻¹ * Bᵀ * P_dup + Q = -Q) ∧
      P_dup ≠ P_care := by
  intro A B R Q P_care P_dup
  have hRinv : R⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.inv_eq_left_inv (by ext i j; fin_cases i; fin_cases j; simp [R])
  have hPcare_psd : P_care.PosSemidef := Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)
  have hPdup_psd : P_dup.PosSemidef := Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)
  have hcare : Matrix.IsContinuousARE A B R Q P_care := by
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, ?_⟩
    rw [Matrix.careResidual_def, hRinv]
    have hPmul : P_care * 1 * ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * 1ᵀ * P_care = Q := by
      have hsq : Real.sqrt (c / 2) * Real.sqrt (c / 2) = c / 2 :=
        Real.mul_self_sqrt (by positivity)
      ext i j; fin_cases i; fin_cases j
      simp only [P_care, Q, Matrix.transpose_one, Matrix.mul_smul, smul_smul, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]; linarith
    dsimp only [A, B]
    rw [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_sub, hPmul,
      neg_add_cancel]
  have hstab : Matrix.IsStabilizingCARE A B R Q P_care := by
    refine ⟨hcare, ?_⟩
    rw [show Matrix.careClosedLoop A B R P_care = -(2 * Real.sqrt (c / 2)) • 1 by
      rw [Matrix.careClosedLoop_def, Matrix.careGain_def, hRinv]
      ext i j; fin_cases i; fin_cases j; simp [A, B, P_care]; ring]
    exact Matrix.isHurwitzStable_of_add_offDiagRowSum_neg fun i ↦ by
      fin_cases i; simp [Matrix.offDiagRowSum_def]
      linarith [Real.sqrt_pos.mpr (by positivity : 0 < c / 2)]
  have hdup : Aᵀ * P_dup + P_dup * A - P_dup * B * R⁻¹ * Bᵀ * P_dup + Q = -Q := by
    rw [hRinv]; ext i j; fin_cases i; fin_cases j
    have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    simp [A, B, Q, P_dup]; linarith
  have hne : P_dup ≠ P_care := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0
    simp only [P_dup, P_care, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    linarith [show c = c / 2 by
      calc c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt hc.le).symm
        _ = Real.sqrt (c / 2) * Real.sqrt (c / 2) := by rw [h00]
        _ = c / 2 := Real.mul_self_sqrt (by positivity)]
  exact ⟨hPcare_psd, hstab, hPdup_psd, hdup, hne⟩
end SDREWitness

section SurrogateAndTwoBoxes
/-- The **surrogate gradient feedback law** `-(1 / 2) • (R⁻¹ *ᵥ ((B x)ᵀ *ᵥ gradV_surr x))`
synthesized from a learned value-function gradient approximation `gradV_surr` (Section 3.2.2). -/
noncomputable def surrogateFeedback {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ)
    (gradV_surr : (n → ℝ) → (n → ℝ)) (x : n → ℝ) : m → ℝ :=
  -(1 / 2 : ℝ) • (R⁻¹ *ᵥ ((B x)ᵀ *ᵥ gradV_surr x))

/-- Definitional formula for `OptimalControl.surrogateFeedback`. -/
theorem surrogateFeedback_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ) (gradV_surr : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    surrogateFeedback B R gradV_surr x = -(1 / 2 : ℝ) • (R⁻¹ *ᵥ ((B x)ᵀ *ᵥ gradV_surr x)) := rfl

@[simp, grind =]
theorem surrogateFeedback_apply {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ) (gradV_surr : (n → ℝ) → (n → ℝ))
    (x : n → ℝ) (j : m) :
    surrogateFeedback B R gradV_surr x j =
      -((1 / 2 : ℝ) * (R⁻¹ *ᵥ ((B x)ᵀ *ᵥ gradV_surr x)) j) := by simp [surrogateFeedback_def]

open scoped Matrix.Norms.L2Operator in
/-- **Euclidean `ℓ²` error bound for surrogate feedback**: the Euclidean discrepancy between
`surrogateFeedback B R gradV_surr x` and `optimalFeedback B R gradV x` is bounded by
`(1 / 2) * ‖R⁻¹ * (B x)ᵀ‖ * ‖gradV_surr x - gradV x‖₂`. -/
theorem norm_surrogateFeedback_sub_optimalFeedback_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (B : (n → ℝ) → Matrix n m ℝ) (R : Matrix m m ℝ)
    (gradV_surr gradV : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    ‖WithLp.toLp 2 (surrogateFeedback B R gradV_surr x - optimalFeedback B R gradV x)‖ ≤
      (1 / 2 : ℝ) * ‖R⁻¹ * (B x)ᵀ‖ * ‖WithLp.toLp 2 (gradV_surr x - gradV x)‖ := by
  rw [show surrogateFeedback B R gradV_surr x - optimalFeedback B R gradV x =
    -(1 / 2 : ℝ) • ((R⁻¹ * (B x)ᵀ) *ᵥ (gradV_surr x - gradV x)) by
      rw [surrogateFeedback_def, optimalFeedback_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← smul_sub, ← Matrix.mulVec_sub],
    WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((R⁻¹ * (B x)ᵀ).l2_opNorm_mulVec (WithLp.toLp 2 (gradV_surr x - gradV x))) (by norm_num)

/-- The **Two-Boxes (TB) hybrid feedback law** (Section 4.4): inside `‖x‖₂ ≤ a_TB` it applies LQR
feedback `-(careGain B₀ R P₀ *ᵥ x)` and outside `‖x‖₂ > a_TB` it applies `surrogateFeedback`. -/
noncomputable def twoBoxesFeedback {d m : ℕ} (a_TB : ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin d) (Fin m) ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (gradV_surr : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : Fin m → ℝ :=
  if ‖WithLp.toLp 2 x‖ ≤ a_TB then -(Matrix.careGain B₀ R P₀ *ᵥ x)
  else surrogateFeedback B R gradV_surr x

/-- Definitional formula for `OptimalControl.twoBoxesFeedback`. -/
theorem twoBoxesFeedback_def {d m : ℕ} (a_TB : ℝ) (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (B₀ : Matrix (Fin d) (Fin m) ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (gradV_surr : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    twoBoxesFeedback a_TB B R B₀ P₀ gradV_surr x =
      if ‖WithLp.toLp 2 x‖ ≤ a_TB then -(Matrix.careGain B₀ R P₀ *ᵥ x)
      else surrogateFeedback B R gradV_surr x := rfl

@[simp, grind =]
theorem twoBoxesFeedback_of_norm_le {d m : ℕ} {a_TB : ℝ}
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin d) (Fin m) ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (gradV_surr : (Fin d → ℝ) → (Fin d → ℝ)) {x : Fin d → ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ a_TB) :
    twoBoxesFeedback a_TB B R B₀ P₀ gradV_surr x = -(Matrix.careGain B₀ R P₀ *ᵥ x) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp, grind =]
theorem twoBoxesFeedback_of_lt_norm {d m : ℕ} {a_TB : ℝ}
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin d) (Fin m) ℝ) (P₀ : Matrix (Fin d) (Fin d) ℝ)
    (gradV_surr : (Fin d → ℝ) → (Fin d → ℝ)) {x : Fin d → ℝ} (hx : a_TB < ‖WithLp.toLp 2 x‖) :
    twoBoxesFeedback a_TB B R B₀ P₀ gradV_surr x = surrogateFeedback B R gradV_surr x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- **Closed-loop linearization of the Two-Boxes vector field at the origin**: if `0 < a_TB`,
`f 0 = 0`, `f` has Euclidean Fréchet derivative `Matrix.toEuclideanCLM A₀` at `0`, `B 0 = B₀`, and
`ContinuousAt B 0`, then the Two-Boxes closed-loop vector field vanishes at `0` and has Fréchet
derivative `Matrix.toEuclideanCLM (careClosedLoop A₀ B₀ R P₀)` at `0` (independent of
`gradV_surr`). -/
theorem hasFDerivAt_twoBoxesClosedLoop_zero {d m : ℕ} {a_TB : ℝ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {A₀ P₀ : Matrix (Fin d) (Fin d) ℝ}
    {B₀ : Matrix (Fin d) (Fin m) ℝ} (gradV_surr : (Fin d → ℝ) → (Fin d → ℝ))
    (ha : 0 < a_TB) (hf0 : f 0 = 0)
    (hfderiv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (f x.ofLp))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A₀) 0)
    (hB0 : B 0 = B₀) (hBcont : ContinuousAt B 0) :
    let F_TB : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
      WithLp.toLp 2 (f x.ofLp + B x.ofLp *ᵥ twoBoxesFeedback a_TB B R B₀ P₀ gradV_surr x.ofLp)
    F_TB 0 = 0 ∧
      HasFDerivAt F_TB (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.careClosedLoop A₀ B₀ R P₀)) 0 := by
  intro F_TB
  refine ⟨by
    dsimp only [F_TB]
    rw [WithLp.ofLp_zero, hf0,
      twoBoxesFeedback_of_norm_le _ _ _ _ _ (by simp [ha.le] : ‖WithLp.toLp 2 (0 : Fin d → ℝ)‖ ≤ _),
      Matrix.mulVec_zero, neg_zero, Matrix.mulVec_zero, add_zero, WithLp.toLp_zero], ?_⟩
  let K₀ : Matrix (Fin m) (Fin d) ℝ := Matrix.careGain B₀ R P₀
  let L_BK : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (B₀ * K₀)
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    WithLp.toLp 2 (f x.ofLp - (B x.ofLp * K₀) *ᵥ x.ofLp)
  have hFG_eq : F_TB =ᶠ[𝓝 0] G := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) ha] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx; dsimp only [F_TB, G, K₀]
    rw [twoBoxesFeedback_of_norm_le _ _ _ _ _ hx.le, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec,
      sub_eq_add_neg]
  suffices hG_deriv : HasFDerivAt G (Matrix.toEuclideanCLM (𝕜 := ℝ) A₀ - L_BK) 0 by
    rw [Matrix.careClosedLoop_def, map_sub]
    exact hG_deriv.congr_of_eventuallyEq hFG_eq
  let Δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    WithLp.toLp 2 (((B x.ofLp - B₀) * K₀) *ᵥ x.ofLp)
  have hΔ_deriv :
      HasFDerivAt Δ (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let L : Matrix (Fin d) (Fin m) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M * K₀)
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mul, map_add]
        map_smul' := fun c M ↦ by rw [Matrix.smul_mul, map_smul, RingHom.id_apply] }
    have hL_at0 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin d) ↦ L (B x.ofLp - B₀)) 0 := by
      have hofLp0 : ContinuousAt (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) 0 :=
        (PiLp.continuous_ofLp 2 _).continuousAt
      have hB_eucl : ContinuousAt (fun x : EuclideanSpace ℝ (Fin d) ↦ B x.ofLp) 0 :=
        ContinuousAt.comp (g := B) (f := WithLp.ofLp) (by simpa [WithLp.ofLp_zero] using hBcont)
          hofLp0
      exact L.continuous_of_finiteDimensional.continuousAt.comp (hB_eucl.sub continuousAt_const)
    have hnorm_tendsto : Tendsto
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖L (B x.ofLp - B₀)‖) (𝓝 0) (𝓝 0) := by
      simpa [L, WithLp.ofLp_zero, hB0] using hL_at0.norm.tendsto
    filter_upwards [hnorm_tendsto.eventually (gt_mem_nhds hε)] with x hx
    have hbound : ‖Δ x‖ ≤ ‖L (B x.ofLp - B₀)‖ * ‖x‖ := by
      rw [show Δ x = L (B x.ofLp - B₀) x by ext i; rfl]
      exact (L (B x.ofLp - B₀)).le_opNorm x
    rw [zero_add, show Δ 0 = 0 by ext i; simp [Δ, WithLp.ofLp_zero], sub_zero, zero_apply, sub_zero]
    exact hbound.trans (mul_le_mul_of_nonneg_right hx.le (norm_nonneg x))
  have hG_split : G =
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (f x.ofLp)) - ⇑L_BK) - Δ := by
    ext x i
    change (f x.ofLp - (B x.ofLp * K₀) *ᵥ x.ofLp) i =
      f x.ofLp i - ((B₀ * K₀) *ᵥ x.ofLp) i - (((B x.ofLp - B₀) * K₀) *ᵥ x.ofLp) i
    rw [Matrix.sub_mul, Matrix.sub_mulVec]; simp only [Pi.sub_apply]; ring
  rw [hG_split]; simpa [sub_zero] using (hfderiv.sub L_BK.hasFDerivAt).sub hΔ_deriv

/-- **Two-Boxes nonlinear local exponential stabilization theorem** (Section 4.4): if `0 < a_TB`,
`f 0 = 0`, `f` has Euclidean Fréchet derivative `Matrix.toEuclideanCLM A₀` at `0`, `B 0 = B₀`,
`ContinuousAt B 0`, and `Matrix.IsStabilizingCARE A₀ B₀ R Q₀ P₀`, then for every `r > 0` and
**arbitrary** surrogate gradient map `gradV_surr`, solutions starting sufficiently close to `0`
remain in the `r`-ball and decay exponentially to `0`. -/
theorem twoBoxes_locally_exponentially_stable {d m : ℕ} {a_TB r : ℝ}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {A₀ Q₀ P₀ : Matrix (Fin d) (Fin d) ℝ}
    {B₀ : Matrix (Fin d) (Fin m) ℝ} (gradV_surr : (Fin d → ℝ) → (Fin d → ℝ))
    (ha : 0 < a_TB) (hr : 0 < r) (hf0 : f 0 = 0)
    (hfderiv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (f x.ofLp))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A₀) 0)
    (hB0 : B 0 = B₀) (hBcont : ContinuousAt B 0)
    (hcare : Matrix.IsStabilizingCARE A₀ B₀ R Q₀ P₀) :
    let F_TB : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
      WithLp.toLp 2 (f x.ofLp + B x.ofLp *ᵥ twoBoxesFeedback a_TB B R B₀ P₀ gradV_surr x.ofLp)
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F_TB (x t)) (Set.Ici 0) t) →
        ‖x 0‖ < δ → ∀ t ≥ (0 : ℝ), ‖x t‖ < r ∧ ‖x t‖ ≤ K * Real.exp (-α * t) * ‖x 0‖ := by
  intro F_TB
  obtain ⟨hF0, hFderiv⟩ :=
    hasFDerivAt_twoBoxesClosedLoop_zero gradV_surr ha hf0 hfderiv hB0 hBcont (R := R) (P₀ := P₀)
  set Acl := Matrix.careClosedLoop A₀ B₀ R P₀
  have hHurw_clm : (Matrix.toEuclideanCLM (𝕜 := ℝ) Acl).IsHurwitzStable := by
    let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
    rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) Acl =
      (e : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).comp
        ((LinearMap.toContinuousLinearMap Acl.mulVecLin).comp
          (e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ))) by ext x i; rfl,
      ContinuousLinearMap.isHurwitzStable_conj_iff,
      Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff]
    exact hcare.2
  obtain ⟨δ, hδ, K, hK, α, hα, hdecay⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr hF0 hFderiv hHurw_clm
  exact ⟨δ, hδ, K, hK, α, hα, fun x hx_cont hx_deriv hx0 t ht ↦ by
    simpa only [sub_zero] using hdecay x hx_cont hx_deriv (by simpa only [sub_zero] using hx0) t ht⟩
end SurrogateAndTwoBoxes

end Papers.arxiv_2402_01402.OptimalControl
