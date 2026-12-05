module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiao Xiong, Fangyu Zong, Huigen Ye, Hua
   Xu, "NeuralQP: A General Hypergraph-based Optimization Framework for Large-scale QCQPs",
   arXiv:2410.03720, https://arxiv.org/abs/2410.03720. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ThreeTermCG
public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import Papers.arxiv_2410_03720.Defs

/-!
# Barrier Interior-Point Methods and Schur-Complement Conjugate Gradient for QPs

Formalizes the nonlinear logarithmic-barrier interior-point systems, inequality-form QP barrier
KKT and Schur-complement Newton reductions, negative-residual Hestenes--Stiefel conjugate
gradient, steplength rules, and damped IPM iteration from `arXiv:2410.03720v1`
(`main.tex`, Appendix B.1--B.2) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.03720».nlpBarrierObj`, `Papers.«arxiv-2410.03720».IsNLPBarrierKKT`,
  `Papers.«arxiv-2410.03720».IsNLPNewtonSystem`, `Papers.«arxiv-2410.03720».IsNLPReducedKKT`,
  `Papers.«arxiv-2410.03720».nlpIPMUpdate`.
- `Papers.«arxiv-2410.03720».QPIterate`, `Papers.«arxiv-2410.03720».IsQPBarrierKKT`,
  `Papers.«arxiv-2410.03720».IsQPReducedKKT`, `Papers.«arxiv-2410.03720».qpSchurMatrix`,
  `Papers.«arxiv-2410.03720».posDef_qpSchurMatrix`,
  `Papers.«arxiv-2410.03720».isQPReducedKKT_iff_schur`,
  `Papers.«arxiv-2410.03720».isQPReducedKKT_iff_altPrimal`.
- `Papers.«arxiv-2410.03720».qpBarrierMu`, `Papers.«arxiv-2410.03720».qpCGIter`,
  `Papers.«arxiv-2410.03720».qpCGOutput`,
  `Papers.«arxiv-2410.03720».qpCGOutput_solves_reducedKKT`,
  `Papers.«arxiv-2410.03720».qpPositivityStep`, `Papers.«arxiv-2410.03720».qpIPMStepWithMu`,
  `Papers.«arxiv-2410.03720».qpIPMIter`, `Papers.«arxiv-2410.03720».isInterior_qpIPMIter`.

## Source correspondence

- Appendix B.1 (`main.tex:470-609`, Eqs. 5--13, `\label{eq:kkt}`, `\label{eq:primal-dual}`,
  `\label{eq:Newton-system}`): `nlpBarrierObj`, `nlpBarrierLagrangian`, `IsNLPBarrierKKT`,
  `IsNLPPrimalDualSystem`, `isNLPBarrierKKT_iff_isNLPPrimalDualSystem`, `IsNLPNewtonSystem`,
  `IsNLPSymNewtonSystem`, `IsNLPReducedKKT`, `isNLPNewtonSystem_iff_isNLPSymNewtonSystem`,
  `isNLPSymNewtonSystem_iff_isNLPReducedKKT`, `nlpIPMUpdate`.
- Appendix B.2 (`main.tex:610-740`, Eqs. 14--26, `\label{eq:QP-KKT}`,
  `\label{eq:QP-reduced-KKT}`, `\label{eq:practical-steplength-rule}`): `QPIterate`,
  `QPIterate.IsInterior`, `qpBarrierObj`, `qpBarrierLagrangian`, `IsQPBarrierKKT`,
  `IsQPLinearizedNewton`, `IsQPReducedKKT`, `isQPLinearizedNewton_iff_isQPReducedKKT`,
  `qpPrimalMatrix`, `qpDualDiag`, `qpSchurMatrix`, `qpSchurRhs`, `qpDeltaX`, `qpDeltaZ`,
  `qpDeltaW`, `posDef_qpPrimalMatrix`, `posDef_qpSchurMatrix`, `isQPReducedKKT_iff_schur`,
  `qpAltDualStep`, `qpAltPrimalMatrix`, `qpAltPrimalRhs`, `isQPReducedKKT_iff_altPrimal`,
  `qpProductStepSet`.
- Appendix B.2.4 (`main.tex:745-801`, `\label{alg:CG}`, `\label{alg:IPM}`): `qpBarrierMu`,
  `qpCGIter`, `qpCGOutput`, `qpCGOutput_solves_reducedKKT`, `coordBoundaryStep`, `varNodeStep`,
  `conNodeStep`, `qpPositivityStep`, `qpPositivityStep_eq_min_inf'`,
  `qpPositivityStep_mem_qpProductStepSet`, `qpIPMStepWithMu`, `qpIPMIter`,
  `isInterior_qpIPMIter`, `qpIPMIter_solves_reducedKKT`.
-/

public section

namespace Papers.arxiv_2410_03720

open Matrix Optimization.InteriorPoint
open scoped InnerProductSpace

/-! ### 1. General Nonlinear Logarithmic-Barrier Interior-Point Systems -/

section NonlinearIPM
variable {n m : ℕ}

/-- Logarithmic-barrier objective `f(x) - μ ∑ᵢ log(wᵢ)` with slack vector `w`. -/
noncomputable def nlpBarrierObj (f : (Fin n → ℝ) → ℝ) (μ : ℝ) (x : Fin n → ℝ) (w : Fin m → ℝ) :
    ℝ := f x - μ * ∑ i : Fin m, Real.log (w i)
@[simp, grind =] theorem nlpBarrierObj_apply (f : (Fin n → ℝ) → ℝ) (μ x) (w : Fin m → ℝ) :
    nlpBarrierObj f μ x w = f x - μ * ∑ i : Fin m, Real.log (w i) := by rfl
/-- Lagrangian `f(x) - μ ∑ᵢ log(wᵢ) - yᵀ (h(x) - w)` of the nonlinear barrier problem. -/
noncomputable def nlpBarrierLagrangian (f : (Fin n → ℝ) → ℝ) (h : (Fin n → ℝ) → Fin m → ℝ)
    (x : Fin n → ℝ) (w y : Fin m → ℝ) (μ : ℝ) : ℝ :=
  f x - μ * (∑ i : Fin m, Real.log (w i)) - y ⬝ᵥ (h x - w)
@[simp, grind =] theorem nlpBarrierLagrangian_apply (f : (Fin n → ℝ) → ℝ)
    (h : (Fin n → ℝ) → Fin m → ℝ) (x w y μ) : nlpBarrierLagrangian f h x w y μ =
      f x - μ * (∑ i : Fin m, Real.log (w i)) - y ⬝ᵥ (h x - w) := by rfl

/-- First-order barrier KKT stationarity conditions for nonlinear inequality constraints. -/
def IsNLPBarrierKKT (gradF : Fin n → ℝ) (jacH : Matrix (Fin m) (Fin n) ℝ)
    (hx w y : Fin m → ℝ) (μ : ℝ) : Prop :=
  gradF - jacHᵀ *ᵥ y = 0 ∧ (∀ i, -(μ / w i) + y i = 0) ∧ hx - w = 0
@[simp, grind =] theorem isNLPBarrierKKT_iff {gradF : Fin n → ℝ} {jacH : Matrix (Fin m) (Fin n) ℝ}
    {hx w y μ} : IsNLPBarrierKKT gradF jacH hx w y μ ↔
      gradF - jacHᵀ *ᵥ y = 0 ∧ (∀ i, -(μ / w i) + y i = 0) ∧ hx - w = 0 := by rfl
/-- Primal-dual barrier system `∇f(x) - ∇h(x)ᵀ y = 0`, `-μ + wᵢ yᵢ = 0`, `h(x) - w = 0`. -/
def IsNLPPrimalDualSystem (gradF : Fin n → ℝ) (jacH : Matrix (Fin m) (Fin n) ℝ)
    (hx w y : Fin m → ℝ) (μ : ℝ) : Prop :=
  gradF - jacHᵀ *ᵥ y = 0 ∧ (∀ i, -μ + w i * y i = 0) ∧ hx - w = 0
@[simp, grind =] theorem isNLPPrimalDualSystem_iff {gradF : Fin n → ℝ}
    {jacH : Matrix (Fin m) (Fin n) ℝ} {hx w y μ} : IsNLPPrimalDualSystem gradF jacH hx w y μ ↔
      gradF - jacHᵀ *ᵥ y = 0 ∧ (∀ i, -μ + w i * y i = 0) ∧ hx - w = 0 := by rfl
/-- Equivalence of `IsNLPBarrierKKT` and `IsNLPPrimalDualSystem` when `∀ i, w i ≠ 0`. -/
theorem isNLPBarrierKKT_iff_isNLPPrimalDualSystem {gradF : Fin n → ℝ}
    {jacH : Matrix (Fin m) (Fin n) ℝ} {hx w y : Fin m → ℝ} {μ : ℝ} (hw : ∀ i, w i ≠ 0) :
    IsNLPBarrierKKT gradF jacH hx w y μ ↔ IsNLPPrimalDualSystem gradF jacH hx w y μ := by
  rw [isNLPBarrierKKT_iff, isNLPPrimalDualSystem_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  have := hw i; exact ⟨fun h ↦ by field_simp at h; linarith, fun h ↦ by field_simp; linarith⟩

/-- Unreduced `3 × 3` Newton system for the nonlinear primal-dual barrier equations. -/
def IsNLPNewtonSystem (H : Matrix (Fin n) (Fin n) ℝ) (jacH : Matrix (Fin m) (Fin n) ℝ)
    (gradF : Fin n → ℝ) (hx w y : Fin m → ℝ) (μ : ℝ) (dx : Fin n → ℝ) (dw dy : Fin m → ℝ) :
    Prop := H *ᵥ dx - jacHᵀ *ᵥ dy = -gradF + jacHᵀ *ᵥ y ∧
      (∀ i, y i * dw i + w i * dy i = μ - w i * y i) ∧ jacH *ᵥ dx - dw = -hx + w
@[simp, grind =] theorem isNLPNewtonSystem_iff {H : Matrix (Fin n) (Fin n) ℝ}
    {jacH : Matrix (Fin m) (Fin n) ℝ} {gradF hx w y μ dx dw dy} :
    IsNLPNewtonSystem H jacH gradF hx w y μ dx dw dy ↔
      H *ᵥ dx - jacHᵀ *ᵥ dy = -gradF + jacHᵀ *ᵥ y ∧
        (∀ i, y i * dw i + w i * dy i = μ - w i * y i) ∧ jacH *ᵥ dx - dw = -hx + w := by rfl
/-- Symmetrized `3 × 3` nonlinear Newton system scaling complementarity by `-W⁻¹`. -/
def IsNLPSymNewtonSystem (H : Matrix (Fin n) (Fin n) ℝ) (jacH : Matrix (Fin m) (Fin n) ℝ)
    (gradF : Fin n → ℝ) (hx w y : Fin m → ℝ) (μ : ℝ) (dx : Fin n → ℝ) (dw dy : Fin m → ℝ) :
    Prop := -(H *ᵥ dx) + jacHᵀ *ᵥ dy = gradF - jacHᵀ *ᵥ y ∧
      (∀ i, -(y i / w i) * dw i - dy i = -(μ / w i - y i)) ∧ jacH *ᵥ dx - dw = w - hx
@[simp, grind =] theorem isNLPSymNewtonSystem_iff {H : Matrix (Fin n) (Fin n) ℝ}
    {jacH : Matrix (Fin m) (Fin n) ℝ} {gradF hx w y μ dx dw dy} :
    IsNLPSymNewtonSystem H jacH gradF hx w y μ dx dw dy ↔
      -(H *ᵥ dx) + jacHᵀ *ᵥ dy = gradF - jacHᵀ *ᵥ y ∧
        (∀ i, -(y i / w i) * dw i - dy i = -(μ / w i - y i)) ∧ jacH *ᵥ dx - dw = w - hx := by rfl
/-- Reduced `2 × 2` KKT Newton system in `(dx, dy)` after eliminating `dw`. -/
def IsNLPReducedKKT (H : Matrix (Fin n) (Fin n) ℝ) (jacH : Matrix (Fin m) (Fin n) ℝ)
    (gradF : Fin n → ℝ) (hx w y : Fin m → ℝ) (μ : ℝ) (dx : Fin n → ℝ) (dy : Fin m → ℝ) : Prop :=
  -(H *ᵥ dx) + jacHᵀ *ᵥ dy = gradF - jacHᵀ *ᵥ y ∧
    jacH *ᵥ dx + Matrix.diagonal (fun i ↦ w i / y i) *ᵥ dy =
      (w - hx) + fun i ↦ (w i / y i) * (μ / w i - y i)
@[simp, grind =] theorem isNLPReducedKKT_iff {H : Matrix (Fin n) (Fin n) ℝ}
    {jacH : Matrix (Fin m) (Fin n) ℝ} {gradF hx w y μ dx dy} :
    IsNLPReducedKKT H jacH gradF hx w y μ dx dy ↔
      -(H *ᵥ dx) + jacHᵀ *ᵥ dy = gradF - jacHᵀ *ᵥ y ∧
        jacH *ᵥ dx + Matrix.diagonal (fun i ↦ w i / y i) *ᵥ dy =
          (w - hx) + fun i ↦ (w i / y i) * (μ / w i - y i) := by rfl

/-- Equivalence of unreduced and symmetrized nonlinear Newton systems when `∀ i, w i ≠ 0`. -/
theorem isNLPNewtonSystem_iff_isNLPSymNewtonSystem {H : Matrix (Fin n) (Fin n) ℝ}
    {jacH : Matrix (Fin m) (Fin n) ℝ} {gradF : Fin n → ℝ} {hx w y : Fin m → ℝ} {μ : ℝ}
    {dx : Fin n → ℝ} {dw dy : Fin m → ℝ} (hw : ∀ i, w i ≠ 0) :
    IsNLPNewtonSystem H jacH gradF hx w y μ dx dw dy ↔
      IsNLPSymNewtonSystem H jacH gradF hx w y μ dx dw dy := by
  rw [isNLPNewtonSystem_iff, isNLPSymNewtonSystem_iff, show -hx + w = w - hx by abel]
  refine and_congr ?_ (and_congr (forall_congr' fun i ↦ ?_) Iff.rfl)
  · simp only [funext_iff, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have := hw i; exact ⟨fun h ↦ by field_simp; linarith, fun h ↦ by field_simp at h; linarith⟩

/-- Equivalence of `IsNLPSymNewtonSystem` and `IsNLPReducedKKT` with slack recovery
(`w, y ≠ 0`). -/
theorem isNLPSymNewtonSystem_iff_isNLPReducedKKT {H : Matrix (Fin n) (Fin n) ℝ}
    {jacH : Matrix (Fin m) (Fin n) ℝ} {gradF : Fin n → ℝ} {hx w y : Fin m → ℝ} {μ : ℝ}
    {dx : Fin n → ℝ} {dw dy : Fin m → ℝ} (hwy : ∀ i, w i ≠ 0 ∧ y i ≠ 0) :
    IsNLPSymNewtonSystem H jacH gradF hx w y μ dx dw dy ↔
      IsNLPReducedKKT H jacH gradF hx w y μ dx dy ∧
        dw = fun i ↦ (w i / y i) * ((μ / w i - y i) - dy i) := by
  rw [isNLPSymNewtonSystem_iff, isNLPReducedKKT_iff]
  have hdw_iff : (∀ i, -(y i / w i) * dw i - dy i = -(μ / w i - y i)) ↔
      dw = fun i ↦ (w i / y i) * ((μ / w i - y i) - dy i) := by
    rw [funext_iff]; refine forall_congr' fun i ↦ ?_; obtain ⟨hwi, hyi⟩ := hwy i
    exact ⟨fun h ↦ by field_simp at h ⊢; linarith, fun h ↦ by rw [h]; field_simp; ring⟩
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, ?_⟩, hdw_iff.mp h2⟩,
    fun ⟨⟨h1, hred⟩, hdw⟩ ↦ ⟨h1, hdw_iff.mpr hdw, ?_⟩⟩
  · ext i; have h3i := congrFun h3 i; rw [hdw_iff.mp h2] at h3i
    simp only [Pi.sub_apply, Pi.add_apply, mulVec_diagonal] at h3i ⊢; linarith
  · ext i; have hredi := congrFun hred i
    simp only [Pi.sub_apply, Pi.add_apply, mulVec_diagonal] at hredi ⊢; rw [hdw]; linarith

/-- Primal-slack-multiplier step update `(x + α • dx, w + α • dw, y + α • dy)`. -/
def nlpIPMUpdate (x : Fin n → ℝ) (w y : Fin m → ℝ) (α : ℝ) (dx : Fin n → ℝ)
    (dw dy : Fin m → ℝ) : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) :=
  (x + α • dx, w + α • dw, y + α • dy)
theorem nlpIPMUpdate_def (x : Fin n → ℝ) (w y : Fin m → ℝ) (α dx dw dy) :
    nlpIPMUpdate x w y α dx dw dy = (x + α • dx, w + α • dw, y + α • dy) := by rfl
@[simp, grind =] theorem nlpIPMUpdate_fst (x : Fin n → ℝ) (w y : Fin m → ℝ) (α dx dw dy) :
    (nlpIPMUpdate x w y α dx dw dy).1 = x + α • dx := by rfl
@[simp, grind =] theorem nlpIPMUpdate_snd_fst (x : Fin n → ℝ) (w y : Fin m → ℝ) (α dx dw dy) :
    (nlpIPMUpdate x w y α dx dw dy).2.1 = w + α • dw := by rfl
@[simp, grind =] theorem nlpIPMUpdate_snd_snd (x : Fin n → ℝ) (w y : Fin m → ℝ) (α dx dw dy) :
    (nlpIPMUpdate x w y α dx dw dy).2.2 = y + α • dy := by rfl
end NonlinearIPM

/-! ### 2. Quadratic Programming Barrier KKT, Reduced Newton, and Schur Systems -/

/-- Primal-dual-slack iterate `(x, y, z, w)` for an inequality-form quadratic program. -/
@[ext] structure QPIterate (n m : ℕ) : Type where
  /-- Primal variable vector `x ∈ ℝⁿ`. -/ x : Fin n → ℝ
  /-- Inequality-constraint multiplier vector `y ∈ ℝᵐ`. -/ y : Fin m → ℝ
  /-- Variable-bound multiplier vector `z ∈ ℝⁿ`. -/ z : Fin n → ℝ
  /-- Inequality-constraint slack vector `w ∈ ℝᵐ`. -/ w : Fin m → ℝ

namespace QPIterate
variable {n m : ℕ}
/-- Strict coordinatewise positivity `x > 0`, `y > 0`, `z > 0`, and `w > 0`. -/
def IsInterior (it : QPIterate n m) : Prop :=
  (∀ i, 0 < it.x i) ∧ (∀ j, 0 < it.y j) ∧ (∀ i, 0 < it.z i) ∧ ∀ j, 0 < it.w j
theorem isInterior_def (it : QPIterate n m) : it.IsInterior =
    ((∀ i, 0 < it.x i) ∧ (∀ j, 0 < it.y j) ∧ (∀ i, 0 < it.z i) ∧ ∀ j, 0 < it.w j) := by rfl
@[simp, grind =] theorem isInterior_iff {it : QPIterate n m} : it.IsInterior ↔
    (∀ i, 0 < it.x i) ∧ (∀ j, 0 < it.y j) ∧ (∀ i, 0 < it.z i) ∧ ∀ j, 0 < it.w j := by rfl
theorem IsInterior.x_pos {it : QPIterate n m} (h : it.IsInterior) (i) : 0 < it.x i := h.1 i
theorem IsInterior.y_pos {it : QPIterate n m} (h : it.IsInterior) (j) : 0 < it.y j := h.2.1 j
theorem IsInterior.z_pos {it : QPIterate n m} (h : it.IsInterior) (i) : 0 < it.z i := h.2.2.1 i
theorem IsInterior.w_pos {it : QPIterate n m} (h : it.IsInterior) (j) : 0 < it.w j := h.2.2.2 j
end QPIterate

section QPSystems
variable {n m : ℕ}
/-- Logarithmic-barrier objective `I.evalObj x - μ (∑ⱼ log(wⱼ) + ∑ᵢ log(xᵢ))` for a QP. -/
noncomputable def qpBarrierObj (I : QPInstance n m) (μ : ℝ) (x : Fin n → ℝ) (w : Fin m → ℝ) : ℝ :=
  I.evalObj x - μ * ((∑ j : Fin m, Real.log (w j)) + ∑ i : Fin n, Real.log (x i))
@[simp, grind =] theorem qpBarrierObj_apply (I : QPInstance n m) (μ x w) : qpBarrierObj I μ x w =
    I.evalObj x - μ * ((∑ j : Fin m, Real.log (w j)) + ∑ i : Fin n, Real.log (x i)) := by rfl
/-- Barrier Lagrangian `qpBarrierObj I μ x w + yᵀ (b - A x + w)` for a QP. -/
noncomputable def qpBarrierLagrangian (I : QPInstance n m) (μ : ℝ) (x : Fin n → ℝ)
    (w y : Fin m → ℝ) : ℝ := qpBarrierObj I μ x w + y ⬝ᵥ (I.b - I.A *ᵥ x + w)
@[simp, grind =] theorem qpBarrierLagrangian_apply (I : QPInstance n m) (μ x w y) :
    qpBarrierLagrangian I μ x w y = qpBarrierObj I μ x w + y ⬝ᵥ (I.b - I.A *ᵥ x + w) := by rfl
/-- First-order QP barrier KKT conditions `Aᵀ y + z - Q x = c`, `A x - w = b`, `xᵢ zᵢ = μ`,
`yⱼ wⱼ = μ`. -/
def IsQPBarrierKKT (I : QPInstance n m) (it : QPIterate n m) (μ : ℝ) : Prop :=
  I.Aᵀ *ᵥ it.y + it.z - I.Q *ᵥ it.x = I.c ∧ I.A *ᵥ it.x - it.w = I.b ∧
    (∀ i, it.x i * it.z i = μ) ∧ ∀ j, it.y j * it.w j = μ
@[simp, grind =] theorem isQPBarrierKKT_iff {I : QPInstance n m} {it μ} : IsQPBarrierKKT I it μ ↔
    I.Aᵀ *ᵥ it.y + it.z - I.Q *ᵥ it.x = I.c ∧ I.A *ᵥ it.x - it.w = I.b ∧
      (∀ i, it.x i * it.z i = μ) ∧ ∀ j, it.y j * it.w j = μ := by rfl
/-- Bound-multiplier Newton recovery `Δzᵢ = (μ - xᵢ zᵢ - zᵢ Δxᵢ) / xᵢ`. -/
noncomputable def qpDeltaZ (it : QPIterate n m) (μ : ℝ) (dx : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (μ - it.x i * it.z i - it.z i * dx i) / it.x i
theorem qpDeltaZ_def (it : QPIterate n m) (μ dx) :
    qpDeltaZ it μ dx = fun i ↦ (μ - it.x i * it.z i - it.z i * dx i) / it.x i := by rfl
@[simp, grind =] theorem qpDeltaZ_apply (it : QPIterate n m) (μ dx i) :
    qpDeltaZ it μ dx i = (μ - it.x i * it.z i - it.z i * dx i) / it.x i := by rfl
/-- Slack Newton recovery `Δwⱼ = (μ - yⱼ wⱼ - wⱼ Δyⱼ) / yⱼ`. -/
noncomputable def qpDeltaW (it : QPIterate n m) (μ : ℝ) (dy : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ (μ - it.y j * it.w j - it.w j * dy j) / it.y j
theorem qpDeltaW_def (it : QPIterate n m) (μ dy) :
    qpDeltaW it μ dy = fun j ↦ (μ - it.y j * it.w j - it.w j * dy j) / it.y j := by rfl
@[simp, grind =] theorem qpDeltaW_apply (it : QPIterate n m) (μ dy j) :
    qpDeltaW it μ dy j = (μ - it.y j * it.w j - it.w j * dy j) / it.y j := by rfl

/-- Linearized primal-dual-slack Newton system for `IsQPBarrierKKT`. -/
def IsQPLinearizedNewton (I : QPInstance n m) (it : QPIterate n m) (μ : ℝ)
    (dx : Fin n → ℝ) (dw dy : Fin m → ℝ) (dz : Fin n → ℝ) : Prop :=
  I.Aᵀ *ᵥ dy + dz - I.Q *ᵥ dx = I.c - I.Aᵀ *ᵥ it.y - it.z + I.Q *ᵥ it.x ∧
    I.A *ᵥ dx - dw = I.b - I.A *ᵥ it.x + it.w ∧
    (∀ i, it.z i * dx i + it.x i * dz i = μ - it.x i * it.z i) ∧
    ∀ j, it.w j * dy j + it.y j * dw j = μ - it.y j * it.w j
@[simp, grind =] theorem isQPLinearizedNewton_iff {I : QPInstance n m} {it μ dx dw dy dz} :
    IsQPLinearizedNewton I it μ dx dw dy dz ↔
      I.Aᵀ *ᵥ dy + dz - I.Q *ᵥ dx = I.c - I.Aᵀ *ᵥ it.y - it.z + I.Q *ᵥ it.x ∧
        I.A *ᵥ dx - dw = I.b - I.A *ᵥ it.x + it.w ∧
        (∀ i, it.z i * dx i + it.x i * dz i = μ - it.x i * it.z i) ∧
        ∀ j, it.w j * dy j + it.y j * dw j = μ - it.y j * it.w j := by rfl
/-- Reduced `2 × 2` block KKT Newton system in `(dx, dy)` for a quadratic program. -/
def IsQPReducedKKT (I : QPInstance n m) (it : QPIterate n m) (μ : ℝ)
    (dx : Fin n → ℝ) (dy : Fin m → ℝ) : Prop :=
  -((ipmScalingInvDiag it.x it.z + I.Q) *ᵥ dx) + I.Aᵀ *ᵥ dy =
      I.c - I.Aᵀ *ᵥ it.y - (fun i ↦ μ / it.x i) + I.Q *ᵥ it.x ∧
    I.A *ᵥ dx + ipmScalingInvDiag it.y it.w *ᵥ dy = I.b - I.A *ᵥ it.x + fun j ↦ μ / it.y j
@[simp, grind =] theorem isQPReducedKKT_iff {I : QPInstance n m} {it μ dx dy} :
    IsQPReducedKKT I it μ dx dy ↔
      -((ipmScalingInvDiag it.x it.z + I.Q) *ᵥ dx) + I.Aᵀ *ᵥ dy =
          I.c - I.Aᵀ *ᵥ it.y - (fun i ↦ μ / it.x i) + I.Q *ᵥ it.x ∧
        I.A *ᵥ dx + ipmScalingInvDiag it.y it.w *ᵥ dy =
          I.b - I.A *ᵥ it.x + fun j ↦ μ / it.y j := by rfl
private lemma comp_step_split {μ u s du : ℝ} (hu : u ≠ 0) :
    (μ - u * s - s * du) / u = μ / u - s - (s / u) * du := by field_simp
private lemma add_mul_eq_iff_div {a b c x : ℝ} (hx : x ≠ 0) :
    a + x * b = c ↔ b = (c - a) / x :=
  ⟨fun h ↦ by field_simp; linarith, fun h ↦ by field_simp at h; linarith⟩
/-- Equivalence between `IsQPLinearizedNewton` and `IsQPReducedKKT` paired with `qpDeltaZ` and
`qpDeltaW` when `∀ i, it.x i ≠ 0` and `∀ j, it.y j ≠ 0`. -/
theorem isQPLinearizedNewton_iff_isQPReducedKKT {I : QPInstance n m} {it : QPIterate n m}
    {μ : ℝ} {dx : Fin n → ℝ} {dw dy : Fin m → ℝ} {dz : Fin n → ℝ}
    (hx : ∀ i, it.x i ≠ 0) (hy : ∀ j, it.y j ≠ 0) :
    IsQPLinearizedNewton I it μ dx dw dy dz ↔
      IsQPReducedKKT I it μ dx dy ∧ dz = qpDeltaZ it μ dx ∧ dw = qpDeltaW it μ dy := by
  rw [isQPLinearizedNewton_iff, isQPReducedKKT_iff]
  have hdz_iff : (∀ i, it.z i * dx i + it.x i * dz i = μ - it.x i * it.z i) ↔
      dz = qpDeltaZ it μ dx := by
    rw [funext_iff]; exact forall_congr' fun i ↦ by
      rw [add_mul_eq_iff_div (hx i), qpDeltaZ_apply, sub_sub, add_comm (it.x i * it.z i)]
  have hdw_iff : (∀ j, it.w j * dy j + it.y j * dw j = μ - it.y j * it.w j) ↔
      dw = qpDeltaW it μ dy := by
    rw [funext_iff]; exact forall_congr' fun j ↦ by
      rw [add_mul_eq_iff_div (hy j), qpDeltaW_apply, sub_sub, add_comm (it.y j * it.w j)]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨?_, ?_⟩, hdz_iff.mp h3, hdw_iff.mp h4⟩,
    fun ⟨⟨hr1, hr2⟩, hdz, hdw⟩ ↦ ⟨?_, ?_, hdz_iff.mpr hdz, hdw_iff.mpr hdw⟩⟩
  · ext i; have h1i := congrFun h1 i; rw [hdz_iff.mp h3] at h1i
    simp only [add_mulVec, ipmScalingInvDiag_def, mulVec_diagonal, Pi.neg_apply, Pi.add_apply,
      Pi.sub_apply, qpDeltaZ_apply, comp_step_split (hx i)] at h1i ⊢; linarith
  · ext j; have h2j := congrFun h2 j; rw [hdw_iff.mp h4] at h2j
    simp only [ipmScalingInvDiag_def, mulVec_diagonal, Pi.add_apply, Pi.sub_apply, qpDeltaW_apply,
      comp_step_split (hy j)] at h2j ⊢; linarith
  · ext i; have hr1i := congrFun hr1 i; rw [hdz]
    simp only [add_mulVec, ipmScalingInvDiag_def, mulVec_diagonal, Pi.neg_apply, Pi.add_apply,
      Pi.sub_apply, qpDeltaZ_apply, comp_step_split (hx i)] at hr1i ⊢; linarith
  · ext j; have hr2j := congrFun hr2 j; rw [hdw]
    simp only [ipmScalingInvDiag_def, mulVec_diagonal, Pi.add_apply, Pi.sub_apply, qpDeltaW_apply,
      comp_step_split (hy j)] at hr2j ⊢; linarith

/-- Primal barrier-Hessian block `X⁻¹ Z + Q` of the QP reduced KKT system. -/
noncomputable def qpPrimalMatrix (I : QPInstance n m) (it : QPIterate n m) :
    Matrix (Fin n) (Fin n) ℝ := ipmScalingInvDiag it.x it.z + I.Q
theorem qpPrimalMatrix_def (I : QPInstance n m) (it : QPIterate n m) :
    qpPrimalMatrix I it = ipmScalingInvDiag it.x it.z + I.Q := by rfl
@[simp, grind =] theorem qpPrimalMatrix_apply (I : QPInstance n m) (it i j) :
    qpPrimalMatrix I it i j = ipmScalingInvDiag it.x it.z i j + I.Q i j := by rfl
/-- Dual diagonal scaling matrix `Y⁻¹ W` of the QP reduced KKT system. -/
noncomputable def qpDualDiag (it : QPIterate n m) : Matrix (Fin m) (Fin m) ℝ :=
  ipmScalingInvDiag it.y it.w
theorem qpDualDiag_def (it : QPIterate n m) :
    qpDualDiag it = ipmScalingInvDiag it.y it.w := by rfl
@[simp, grind =] theorem qpDualDiag_apply_same (it : QPIterate n m) (j : Fin m) :
    qpDualDiag it j j = it.w j / it.y j := ipmScalingInvDiag_apply_same it.y it.w j
@[simp, grind =] theorem qpDualDiag_mulVec_apply (it : QPIterate n m) (v : Fin m → ℝ)
    (j : Fin m) : (qpDualDiag it *ᵥ v) j = (it.w j / it.y j) * v j := by
  rw [qpDualDiag_def, ipmScalingInvDiag_def, mulVec_diagonal]
/-- Dual Schur-complement matrix `P = A (X⁻¹ Z + Q)⁻¹ Aᵀ + Y⁻¹ W`. -/
noncomputable def qpSchurMatrix (I : QPInstance n m) (it : QPIterate n m) :
    Matrix (Fin m) (Fin m) ℝ := I.A * (qpPrimalMatrix I it)⁻¹ * I.Aᵀ + qpDualDiag it
theorem qpSchurMatrix_def (I : QPInstance n m) (it : QPIterate n m) :
    qpSchurMatrix I it = I.A * (qpPrimalMatrix I it)⁻¹ * I.Aᵀ + qpDualDiag it := by rfl
@[simp, grind =] theorem qpSchurMatrix_apply (I : QPInstance n m) (it j k) :
    qpSchurMatrix I it j k =
      (I.A * (qpPrimalMatrix I it)⁻¹ * I.Aᵀ) j k + qpDualDiag it j k := by rfl
/-- Factored matrix-vector product `P *ᵥ p = A *ᵥ ((X⁻¹ Z + Q)⁻¹ *ᵥ (Aᵀ *ᵥ p)) + Y⁻¹ W *ᵥ p`. -/
theorem qpSchurMatrix_mulVec (I : QPInstance n m) (it : QPIterate n m) (p : Fin m → ℝ) :
    qpSchurMatrix I it *ᵥ p =
      I.A *ᵥ ((qpPrimalMatrix I it)⁻¹ *ᵥ (I.Aᵀ *ᵥ p)) + qpDualDiag it *ᵥ p := by
  rw [qpSchurMatrix_def, add_mulVec, mulVec_mulVec, mulVec_mulVec]
/-- Right-hand side vector of the dual Schur-complement system `P Δy = rhs`. -/
noncomputable def qpSchurRhs (I : QPInstance n m) (it : QPIterate n m) (μ : ℝ) : Fin m → ℝ :=
  (fun j ↦ I.b j - (I.A *ᵥ it.x) j + μ / it.y j) + I.A *ᵥ ((qpPrimalMatrix I it)⁻¹ *ᵥ
    (fun i ↦ I.c i - (I.Aᵀ *ᵥ it.y) i + (I.Q *ᵥ it.x) i - μ / it.x i))
theorem qpSchurRhs_def (I : QPInstance n m) (it μ) : qpSchurRhs I it μ =
    (fun j ↦ I.b j - (I.A *ᵥ it.x) j + μ / it.y j) + I.A *ᵥ ((qpPrimalMatrix I it)⁻¹ *ᵥ
      (fun i ↦ I.c i - (I.Aᵀ *ᵥ it.y) i + (I.Q *ᵥ it.x) i - μ / it.x i)) := by rfl
@[simp, grind =] theorem qpSchurRhs_apply (I : QPInstance n m) (it μ j) : qpSchurRhs I it μ j =
    I.b j - (I.A *ᵥ it.x) j + μ / it.y j + (I.A *ᵥ ((qpPrimalMatrix I it)⁻¹ *ᵥ
      (fun i ↦ I.c i - (I.Aᵀ *ᵥ it.y) i + (I.Q *ᵥ it.x) i - μ / it.x i))) j := by rfl
/-- Primal Newton step `Δx = (X⁻¹ Z + Q)⁻¹ (Aᵀ Δy - c - Q x + Aᵀ y + μ X⁻¹ e)`. -/
noncomputable def qpDeltaX (I : QPInstance n m) (it : QPIterate n m) (μ : ℝ) (dy : Fin m → ℝ) :
    Fin n → ℝ :=
  (qpPrimalMatrix I it)⁻¹ *ᵥ (I.Aᵀ *ᵥ dy - I.c - I.Q *ᵥ it.x + I.Aᵀ *ᵥ it.y + fun i ↦ μ / it.x i)
theorem qpDeltaX_def (I : QPInstance n m) (it μ dy) : qpDeltaX I it μ dy =
    (qpPrimalMatrix I it)⁻¹ *ᵥ
      (I.Aᵀ *ᵥ dy - I.c - I.Q *ᵥ it.x + I.Aᵀ *ᵥ it.y + fun i ↦ μ / it.x i) := by rfl
@[simp, grind =] theorem qpDeltaX_apply (I : QPInstance n m) (it μ dy i) : qpDeltaX I it μ dy i =
    ((qpPrimalMatrix I it)⁻¹ *ᵥ
      (I.Aᵀ *ᵥ dy - I.c - I.Q *ᵥ it.x + I.Aᵀ *ᵥ it.y + fun k ↦ μ / it.x k)) i := by rfl
/-- On the strict interior, `qpPrimalMatrix I it` is positive definite when `I.Q.PosSemidef`. -/
theorem posDef_qpPrimalMatrix {I : QPInstance n m} {it : QPIterate n m}
    (hQ : I.Q.PosSemidef) (hit : it.IsInterior) : (qpPrimalMatrix I it).PosDef := by
  rw [qpPrimalMatrix_def, add_comm]
  exact posDef_add_ipmScalingInvDiag hQ fun i ↦ ⟨hit.x_pos i, hit.z_pos i⟩
/-- On the strict interior, `qpDualDiag it` is positive definite. -/
theorem posDef_qpDualDiag {it : QPIterate n m} (hit : it.IsInterior) : (qpDualDiag it).PosDef :=
  ipmScalingInvDiag_posDef fun j ↦ ⟨hit.y_pos j, hit.w_pos j⟩
/-- On the strict interior and for every `I.A`, `qpSchurMatrix I it` is positive definite when
`I.Q.PosSemidef`. -/
theorem posDef_qpSchurMatrix {I : QPInstance n m} {it : QPIterate n m}
    (hQ : I.Q.PosSemidef) (hit : it.IsInterior) : (qpSchurMatrix I it).PosDef := by
  rw [qpSchurMatrix_def]
  have hADA : (I.A * (qpPrimalMatrix I it)⁻¹ * I.Aᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posDef_qpPrimalMatrix hQ hit).inv.posSemidef.mul_mul_conjTranspose_same I.A
  exact (posDef_qpDualDiag hit).posSemidef_add hADA

private lemma isUnit_mulVec_eq_iff {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : IsUnit M)
    {u v : Fin k → ℝ} : M *ᵥ u = v ↔ u = M⁻¹ *ᵥ v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  exact ⟨fun h ↦ by rw [← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec],
    fun h ↦ by rw [h, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩
private lemma neg_add_eq_iff {α : Type*} [AddCommGroup α] {a b c : α} : -a + b = c ↔ a = b - c :=
  ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
private lemma add_eq_iff_eq_sub {α : Type*} [AddCommGroup α] {a b c : α} :
    a + b = c ↔ b = c - a := ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩

/-- When `I.Q.PosSemidef` and `it.IsInterior`, `IsQPReducedKKT` is equivalent to the dual
Schur-complement system `qpSchurMatrix I it *ᵥ dy = qpSchurRhs I it μ` with `dx = qpDeltaX`. -/
theorem isQPReducedKKT_iff_schur {I : QPInstance n m} {it : QPIterate n m}
    (hQ : I.Q.PosSemidef) (hit : it.IsInterior) (μ : ℝ) (dx : Fin n → ℝ) (dy : Fin m → ℝ) :
    IsQPReducedKKT I it μ dx dy ↔
      qpSchurMatrix I it *ᵥ dy = qpSchurRhs I it μ ∧ dx = qpDeltaX I it μ dy := by
  rw [isQPReducedKKT_iff, ← qpPrimalMatrix_def, ← qpDualDiag_def, neg_add_eq_iff,
    isUnit_mulVec_eq_iff (posDef_qpPrimalMatrix hQ hit).isUnit]
  have hsub : I.Aᵀ *ᵥ dy - (I.c - I.Aᵀ *ᵥ it.y - (fun i ↦ μ / it.x i) + I.Q *ᵥ it.x) =
      I.Aᵀ *ᵥ dy - I.c - I.Q *ᵥ it.x + I.Aᵀ *ᵥ it.y + fun i ↦ μ / it.x i := by abel
  have hsub' : I.Aᵀ *ᵥ dy - I.c - I.Q *ᵥ it.x + I.Aᵀ *ᵥ it.y + (fun i ↦ μ / it.x i) =
      I.Aᵀ *ᵥ dy - (fun i ↦ I.c i - (I.Aᵀ *ᵥ it.y) i + (I.Q *ᵥ it.x) i - μ / it.x i) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hsub, ← qpDeltaX_def]
  refine ⟨fun ⟨hdx, h2⟩ ↦ ⟨?_, hdx⟩, fun ⟨hschur, hdx⟩ ↦ ⟨hdx, ?_⟩⟩
  · rw [hdx, qpDeltaX_def, hsub', mulVec_sub, mulVec_sub] at h2
    ext j; have h2j := congrFun h2 j; have hmul := congrFun (qpSchurMatrix_mulVec I it dy) j
    simp only [Pi.sub_apply, Pi.add_apply, qpSchurRhs_apply] at h2j hmul ⊢; linarith
  · rw [hdx, qpDeltaX_def, hsub', mulVec_sub, mulVec_sub]
    have hmul := qpSchurMatrix_mulVec I it dy; rw [hschur, qpSchurRhs_def] at hmul
    ext j; have hmj := congrFun hmul j; simp only [Pi.sub_apply, Pi.add_apply] at hmj ⊢; linarith

/-- Alternative dual step recovery `Δy = Y W⁻¹ (b - A x + μ Y⁻¹ e - A Δx)`. -/
noncomputable def qpAltDualStep (I : QPInstance n m) (it : QPIterate n m) (μ : ℝ)
    (dx : Fin n → ℝ) : Fin m → ℝ :=
  ipmScalingDiag it.y it.w *ᵥ (I.b - I.A *ᵥ it.x + (fun j ↦ μ / it.y j) - I.A *ᵥ dx)
theorem qpAltDualStep_def (I : QPInstance n m) (it μ dx) : qpAltDualStep I it μ dx =
    ipmScalingDiag it.y it.w *ᵥ (I.b - I.A *ᵥ it.x + (fun j ↦ μ / it.y j) - I.A *ᵥ dx) := by rfl
/-- Alternative primal Schur matrix `T = -(X⁻¹ Z + Q + Aᵀ Y W⁻¹ A)`. -/
noncomputable def qpAltPrimalMatrix (I : QPInstance n m) (it : QPIterate n m) :
    Matrix (Fin n) (Fin n) ℝ := -(qpPrimalMatrix I it + I.Aᵀ * ipmScalingDiag it.y it.w * I.A)
theorem qpAltPrimalMatrix_def (I : QPInstance n m) (it : QPIterate n m) : qpAltPrimalMatrix I it =
    -(qpPrimalMatrix I it + I.Aᵀ * ipmScalingDiag it.y it.w * I.A) := by rfl
/-- Repaired right-hand side `c - Aᵀ y + Q x - μ X⁻¹ e - Aᵀ Y W⁻¹ (b - A x + μ Y⁻¹ e)`. -/
noncomputable def qpAltPrimalRhs (I : QPInstance n m) (it : QPIterate n m) (μ : ℝ) : Fin n → ℝ :=
  I.c - I.Aᵀ *ᵥ it.y + I.Q *ᵥ it.x - (fun i ↦ μ / it.x i) -
    I.Aᵀ *ᵥ (ipmScalingDiag it.y it.w *ᵥ (I.b - I.A *ᵥ it.x + fun j ↦ μ / it.y j))
theorem qpAltPrimalRhs_def (I : QPInstance n m) (it μ) : qpAltPrimalRhs I it μ =
    I.c - I.Aᵀ *ᵥ it.y + I.Q *ᵥ it.x - (fun i ↦ μ / it.x i) -
      I.Aᵀ *ᵥ (ipmScalingDiag it.y it.w *ᵥ (I.b - I.A *ᵥ it.x + fun j ↦ μ / it.y j)) := by rfl

/-- On the strict interior, `IsQPReducedKKT` is equivalent to the primal Schur system
`qpAltPrimalMatrix I it *ᵥ dx = qpAltPrimalRhs I it μ` with `dy = qpAltDualStep I it μ dx`. -/
theorem isQPReducedKKT_iff_altPrimal {I : QPInstance n m} {it : QPIterate n m}
    (hit : it.IsInterior) (μ : ℝ) (dx : Fin n → ℝ) (dy : Fin m → ℝ) :
    IsQPReducedKKT I it μ dx dy ↔
      qpAltPrimalMatrix I it *ᵥ dx = qpAltPrimalRhs I it μ ∧ dy = qpAltDualStep I it μ dx := by
  have hyw : ∀ j, it.y j ≠ 0 ∧ it.w j ≠ 0 := fun j ↦ ⟨(hit.y_pos j).ne', (hit.w_pos j).ne'⟩
  have hD : IsUnit (ipmScalingInvDiag it.y it.w) := by
    simpa only [qpDualDiag_def] using (posDef_qpDualDiag hit).isUnit
  rw [isQPReducedKKT_iff, ← qpPrimalMatrix_def, add_eq_iff_eq_sub (a := I.A *ᵥ dx),
    isUnit_mulVec_eq_iff hD, inv_ipmScalingInvDiag hyw, ← qpAltDualStep_def]
  have hAdy : -(qpPrimalMatrix I it *ᵥ dx) + I.Aᵀ *ᵥ qpAltDualStep I it μ dx =
      qpAltPrimalMatrix I it *ᵥ dx +
        I.Aᵀ *ᵥ (ipmScalingDiag it.y it.w *ᵥ (I.b - I.A *ᵥ it.x + fun j ↦ μ / it.y j)) := by
    rw [qpAltDualStep_def, mulVec_sub, mulVec_sub, qpAltPrimalMatrix_def, neg_mulVec,
      add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; abel_nf
  refine ⟨fun ⟨h1, hdy⟩ ↦ ⟨?_, hdy⟩, fun ⟨halt, hdy⟩ ↦ ⟨?_, hdy⟩⟩
  · rw [hdy, hAdy] at h1; rw [qpAltPrimalRhs_def]
    ext i; have h1i := congrFun h1 i; simp only [Pi.add_apply, Pi.sub_apply] at h1i ⊢; linarith
  · rw [hdy, hAdy, halt, qpAltPrimalRhs_def]; ext i
    simp only [Pi.add_apply, Pi.sub_apply]; ring
end QPSystems

/-! ### 3. Schur-Complement Conjugate Gradient, Steplength Rules, and IPM Iteration -/

section Algorithms
variable {n m : ℕ}
/-- Complementarity barrier parameter `μ = (zᵀ x + yᵀ w) / (n + m)`. -/
noncomputable def qpBarrierMu (it : QPIterate n m) : ℝ :=
  (it.z ⬝ᵥ it.x + it.y ⬝ᵥ it.w) / ((n : ℝ) + (m : ℝ))
theorem qpBarrierMu_def (it : QPIterate n m) :
    qpBarrierMu it = (it.z ⬝ᵥ it.x + it.y ⬝ᵥ it.w) / ((n : ℝ) + (m : ℝ)) := by rfl
@[simp, grind =] theorem qpBarrierMu_apply (it : QPIterate n m) :
    qpBarrierMu it = (it.z ⬝ᵥ it.x + it.y ⬝ᵥ it.w) / ((n : ℝ) + (m : ℝ)) := by rfl
/-- When `n > 0` or `m > 0`, any strictly interior iterate satisfies `0 < qpBarrierMu it`. -/
theorem qpBarrierMu_pos {it : QPIterate n m} (hnm : 0 < n ∨ 0 < m) (hit : it.IsInterior) :
    0 < qpBarrierMu it := by
  rw [qpBarrierMu_def]
  have hzx : 0 ≤ it.z ⬝ᵥ it.x :=
    Finset.sum_nonneg fun i _ ↦ (mul_pos (hit.z_pos i) (hit.x_pos i)).le
  have hyw : 0 ≤ it.y ⬝ᵥ it.w :=
    Finset.sum_nonneg fun j _ ↦ (mul_pos (hit.y_pos j) (hit.w_pos j)).le
  rcases hnm with hn | hm
  · exact div_pos (add_pos_of_pos_of_nonneg (Finset.sum_pos (fun i _ ↦
        mul_pos (hit.z_pos i) (hit.x_pos i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩) hyw)
      (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hn) (Nat.cast_nonneg m))
  · exact div_pos (add_pos_of_nonneg_of_pos hzx (Finset.sum_pos (fun j _ ↦
        mul_pos (hit.y_pos j) (hit.w_pos j)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩))
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (Nat.cast_pos.mpr hm))
/-- Negative-residual Hestenes--Stiefel CG state at step `k` for `qpSchurMatrix *ᵥ Δy = rhs`. -/
noncomputable def qpCGIter (I : QPInstance n m) (it : QPIterate n m) (μ : ℝ)
    (k : ℕ) : Matrix.HestenesStiefelIter (Fin m) :=
  (qpSchurMatrix I it).hestenesStiefelNegResIter (WithLp.toLp 2 (qpSchurRhs I it μ)) 0 k
theorem qpCGIter_def (I : QPInstance n m) (it μ k) : qpCGIter I it μ k =
    (qpSchurMatrix I it).hestenesStiefelNegResIter (WithLp.toLp 2 (qpSchurRhs I it μ)) 0 k := by
  rfl
theorem qpCGIter_zero (I : QPInstance n m) (it μ) : qpCGIter I it μ 0 =
    (qpSchurMatrix I it).hestenesStiefelNegResInit (WithLp.toLp 2 (qpSchurRhs I it μ)) 0 := by
  rw [qpCGIter_def, Matrix.hestenesStiefelNegResIter_zero]
theorem qpCGIter_succ (I : QPInstance n m) (it μ k) : qpCGIter I it μ (k + 1) =
    (qpSchurMatrix I it).hestenesStiefelNegResStep (qpCGIter I it μ k) := by
  rw [qpCGIter_def, Matrix.hestenesStiefelNegResIter_succ, ← qpCGIter_def]
@[simp, grind =] theorem qpCGIter_zero_x_ofLp (I : QPInstance n m) (it μ) :
    (qpCGIter I it μ 0).x.ofLp = 0 := by simp [qpCGIter_def]
@[simp, grind =] theorem qpCGIter_zero_r_ofLp (I : QPInstance n m) (it μ) :
    (qpCGIter I it μ 0).r.ofLp = -qpSchurRhs I it μ := by simp [qpCGIter_def]
@[simp, grind =] theorem qpCGIter_zero_p_ofLp (I : QPInstance n m) (it μ) :
    (qpCGIter I it μ 0).p.ofLp = qpSchurRhs I it μ := by simp [qpCGIter_def]
private lemma inner_eq_ofLp_dotProduct {k : ℕ} (u w : EuclideanSpace ℝ (Fin k)) :
    ⟪u, w⟫_ℝ = u.ofLp ⬝ᵥ w.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
@[simp, grind =] theorem qpCGIter_succ_x_ofLp (I : QPInstance n m) (it μ k) :
    (qpCGIter I it μ (k + 1)).x.ofLp = (qpCGIter I it μ k).x.ofLp +
      (((qpCGIter I it μ k).r.ofLp ⬝ᵥ (qpCGIter I it μ k).r.ofLp) /
        ((qpCGIter I it μ k).p.ofLp ⬝ᵥ (qpSchurMatrix I it *ᵥ (qpCGIter I it μ k).p.ofLp))) •
        (qpCGIter I it μ k).p.ofLp := by
  rw [qpCGIter_succ, Matrix.hestenesStiefelNegResStep_x, WithLp.ofLp_add, WithLp.ofLp_smul,
    inner_eq_ofLp_dotProduct, inner_eq_ofLp_dotProduct]; rfl
@[simp, grind =] theorem qpCGIter_succ_r_ofLp (I : QPInstance n m) (it μ k) :
    (qpCGIter I it μ (k + 1)).r.ofLp = (qpCGIter I it μ k).r.ofLp +
      (((qpCGIter I it μ k).r.ofLp ⬝ᵥ (qpCGIter I it μ k).r.ofLp) /
        ((qpCGIter I it μ k).p.ofLp ⬝ᵥ (qpSchurMatrix I it *ᵥ (qpCGIter I it μ k).p.ofLp))) •
        (qpSchurMatrix I it *ᵥ (qpCGIter I it μ k).p.ofLp) := by
  rw [qpCGIter_succ, Matrix.hestenesStiefelNegResStep_r, WithLp.ofLp_add, WithLp.ofLp_smul,
    inner_eq_ofLp_dotProduct, inner_eq_ofLp_dotProduct]; rfl
@[simp, grind =] theorem qpCGIter_succ_p_ofLp (I : QPInstance n m) (it μ k) :
    (qpCGIter I it μ (k + 1)).p.ofLp = -(qpCGIter I it μ (k + 1)).r.ofLp +
      (((qpCGIter I it μ (k + 1)).r.ofLp ⬝ᵥ (qpCGIter I it μ (k + 1)).r.ofLp) /
        ((qpCGIter I it μ k).r.ofLp ⬝ᵥ (qpCGIter I it μ k).r.ofLp)) •
        (qpCGIter I it μ k).p.ofLp := by
  rw [qpCGIter_succ, Matrix.hestenesStiefelNegResStep_p, WithLp.ofLp_add, WithLp.ofLp_neg,
    WithLp.ofLp_smul, inner_eq_ofLp_dotProduct, inner_eq_ofLp_dotProduct, ← qpCGIter_succ]
/-- Output vector `Δy = (qpCGIter I it μ m).x.ofLp` after `m` conjugate gradient steps. -/
noncomputable def qpCGOutput (I : QPInstance n m) (it : QPIterate n m) (μ : ℝ) : Fin m → ℝ :=
  (qpCGIter I it μ m).x.ofLp
theorem qpCGOutput_def (I : QPInstance n m) (it μ) :
    qpCGOutput I it μ = (qpCGIter I it μ m).x.ofLp := by rfl
@[simp, grind =] theorem qpCGOutput_apply (I : QPInstance n m) (it μ j) :
    qpCGOutput I it μ j = (qpCGIter I it μ m).x.ofLp j := by rfl
/-- When `I.Q.PosSemidef` and `it.IsInterior`, `qpCGOutput` solves the Schur-complement system and
together with `qpDeltaX` satisfies `IsQPReducedKKT`. -/
theorem qpCGOutput_solves_reducedKKT {I : QPInstance n m} {it : QPIterate n m}
    (hQ : I.Q.PosSemidef) (hit : it.IsInterior) (μ : ℝ) :
    qpSchurMatrix I it *ᵥ qpCGOutput I it μ = qpSchurRhs I it μ ∧
      IsQPReducedKKT I it μ (qpDeltaX I it μ (qpCGOutput I it μ)) (qpCGOutput I it μ) := by
  have hfin := Matrix.mulVec_hestenesStiefelIter_x_of_card_le (posDef_qpSchurMatrix hQ hit)
    (qpSchurRhs I it μ) 0 (by simp : Fintype.card (Fin m) ≤ m)
  have hmul : qpSchurMatrix I it *ᵥ qpCGOutput I it μ = qpSchurRhs I it μ := by
    rw [qpCGOutput_def, qpCGIter_def, Matrix.hestenesStiefelNegResIter_x, ← WithLp.toLp_zero]
    exact hfin.2
  exact ⟨hmul, (isQPReducedKKT_iff_schur hQ hit μ _ _).mpr ⟨hmul, rfl⟩⟩

/-- Raw pairwise-product steplength set keeping primal-dual products nonnegative. -/
def qpProductStepSet (it : QPIterate n m) (dx : Fin n → ℝ) (dy : Fin m → ℝ)
    (dz : Fin n → ℝ) (dw : Fin m → ℝ) : Set ℝ :=
  {α | 0 < α ∧ (∀ i, 0 ≤ (it.x i + α * dx i) * (it.z i + α * dz i)) ∧
    ∀ j, 0 ≤ (it.y j + α * dy j) * (it.w j + α * dw j)}
theorem qpProductStepSet_def (it : QPIterate n m) (dx dy dz dw) :
    qpProductStepSet it dx dy dz dw =
      {α | 0 < α ∧ (∀ i, 0 ≤ (it.x i + α * dx i) * (it.z i + α * dz i)) ∧
        ∀ j, 0 ≤ (it.y j + α * dy j) * (it.w j + α * dw j)} := by rfl
@[simp, grind =] theorem mem_qpProductStepSet_iff {it : QPIterate n m} {dx dy dz dw α} :
    α ∈ qpProductStepSet it dx dy dz dw ↔ 0 < α ∧
      (∀ i, 0 ≤ (it.x i + α * dx i) * (it.z i + α * dz i)) ∧
      ∀ j, 0 ≤ (it.y j + α * dy j) * (it.w j + α * dw j) := by rfl
/-- Coordinatewise unit-capped step to the boundary `if du < 0 then min 1 (-u / du) else 1`. -/
noncomputable def coordBoundaryStep (u du : ℝ) : ℝ := if du < 0 then min 1 (-u / du) else 1
theorem coordBoundaryStep_def (u du : ℝ) :
    coordBoundaryStep u du = if du < 0 then min 1 (-u / du) else 1 := by rfl
@[simp, grind =] theorem coordBoundaryStep_of_neg (u : ℝ) {du : ℝ} (hdu : du < 0) :
    coordBoundaryStep u du = min 1 (-u / du) := by simp [coordBoundaryStep_def, hdu]
@[simp, grind =] theorem coordBoundaryStep_of_nonneg (u : ℝ) {du : ℝ} (hdu : 0 ≤ du) :
    coordBoundaryStep u du = 1 := by simp [coordBoundaryStep_def, not_lt.mpr hdu]
theorem coordBoundaryStep_le_one (u du : ℝ) : coordBoundaryStep u du ≤ 1 := by
  rw [coordBoundaryStep_def]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
/-- Variable-node boundary step `min (coordBoundaryStep xᵢ Δxᵢ) (coordBoundaryStep zᵢ Δzᵢ)`. -/
noncomputable def varNodeStep (it : QPIterate n m) (dx dz : Fin n → ℝ) (i : Fin n) : ℝ :=
  min (coordBoundaryStep (it.x i) (dx i)) (coordBoundaryStep (it.z i) (dz i))
theorem varNodeStep_def (it : QPIterate n m) (dx dz) : varNodeStep it dx dz =
    fun i ↦ min (coordBoundaryStep (it.x i) (dx i)) (coordBoundaryStep (it.z i) (dz i)) := by rfl
@[simp, grind =] theorem varNodeStep_apply (it : QPIterate n m) (dx dz i) : varNodeStep it dx dz i =
    min (coordBoundaryStep (it.x i) (dx i)) (coordBoundaryStep (it.z i) (dz i)) := by rfl
/-- Constraint-node boundary step `min (coordBoundaryStep yⱼ Δyⱼ) (coordBoundaryStep wⱼ Δwⱼ)`. -/
noncomputable def conNodeStep (it : QPIterate n m) (dy dw : Fin m → ℝ) (j : Fin m) : ℝ :=
  min (coordBoundaryStep (it.y j) (dy j)) (coordBoundaryStep (it.w j) (dw j))
theorem conNodeStep_def (it : QPIterate n m) (dy dw) : conNodeStep it dy dw =
    fun j ↦ min (coordBoundaryStep (it.y j) (dy j)) (coordBoundaryStep (it.w j) (dw j)) := by rfl
@[simp, grind =] theorem conNodeStep_apply (it : QPIterate n m) (dy dw j) : conNodeStep it dy dw j =
    min (coordBoundaryStep (it.y j) (dy j)) (coordBoundaryStep (it.w j) (dw j)) := by rfl
/-- Global unit-capped fraction-to-the-boundary stepsize across `(x, z, y, w)`. -/
noncomputable def qpPositivityStep (it : QPIterate n m) (dx : Fin n → ℝ) (dy : Fin m → ℝ)
    (dz : Fin n → ℝ) (dw : Fin m → ℝ) : ℝ :=
  min (min 1 (min (stepToBoundary it.x dx) (stepToBoundary it.z dz)))
    (min 1 (min (stepToBoundary it.y dy) (stepToBoundary it.w dw)))
theorem qpPositivityStep_def (it : QPIterate n m) (dx dy dz dw) :
    qpPositivityStep it dx dy dz dw =
      min (min 1 (min (stepToBoundary it.x dx) (stepToBoundary it.z dz)))
        (min 1 (min (stepToBoundary it.y dy) (stepToBoundary it.w dw))) := by rfl
private lemma min_one_stepToBoundary_eq_inf' {ι : Type*} [Fintype ι]
    (hι : (Finset.univ : Finset ι).Nonempty) (u du : ι → ℝ) : min 1 (stepToBoundary u du) =
      Finset.univ.inf' hι (fun i ↦ coordBoundaryStep (u i) (du i)) := by
  by_cases hneg : ∃ i, du i < 0
  · refine le_antisymm (Finset.le_inf' hι _ fun i _ ↦ ?_) ?_
    · by_cases hi : du i < 0
      · rw [coordBoundaryStep_of_neg _ hi]; exact min_le_min_left 1 (stepToBoundary_le_neg_div hi)
      · rw [coordBoundaryStep_of_nonneg _ (not_lt.mp hi)]; exact min_le_left _ _
    · rcases hneg with ⟨i₀, hi₀⟩
      refine le_min ((Finset.inf'_le _ (Finset.mem_univ i₀)).trans (coordBoundaryStep_le_one _ _))
        ?_
      rw [stepToBoundary_def]; split_ifs with h
      · refine Finset.le_inf' _ _ fun i hi ↦ (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
        rw [coordBoundaryStep_of_neg _ (Finset.mem_filter.mp hi).2]; exact min_le_right _ _
      · exact False.elim (h ⟨i₀, hi₀⟩)
  · have hnonneg : ∀ i, 0 ≤ du i := fun i ↦ not_lt.mp fun h ↦ hneg ⟨i, h⟩
    rw [stepToBoundary_of_nonneg hnonneg, min_self,
      show (fun i ↦ coordBoundaryStep (u i) (du i)) = fun _ ↦ (1 : ℝ) from
        funext fun i ↦ coordBoundaryStep_of_nonneg (u i) (hnonneg i), Finset.inf'_const]
private lemma min_inf'_eq_inf'_min {ι : Type*} [Fintype ι]
    (hι : (Finset.univ : Finset ι).Nonempty) (f g : ι → ℝ) :
    min (Finset.univ.inf' hι f) (Finset.univ.inf' hι g) =
      Finset.univ.inf' hι (fun i ↦ min (f i) (g i)) :=
  le_antisymm (Finset.le_inf' hι _ fun _ hi ↦
      le_min (min_le_of_left_le (Finset.inf'_le f hi)) (min_le_of_right_le (Finset.inf'_le g hi)))
    (le_min (Finset.le_inf' hι _ fun _ hi ↦ (Finset.inf'_le _ hi).trans (min_le_left _ _))
      (Finset.le_inf' hι _ fun _ hi ↦ (Finset.inf'_le _ hi).trans (min_le_right _ _)))
/-- Nodewise `min` aggregation formula for `qpPositivityStep` over `Fin n` and `Fin m`. -/
theorem qpPositivityStep_eq_min_inf' (hN : (Finset.univ : Finset (Fin n)).Nonempty)
    (hM : (Finset.univ : Finset (Fin m)).Nonempty) (it : QPIterate n m)
    (dx : Fin n → ℝ) (dy : Fin m → ℝ) (dz : Fin n → ℝ) (dw : Fin m → ℝ) :
    qpPositivityStep it dx dy dz dw = min (Finset.univ.inf' hN (varNodeStep it dx dz))
      (Finset.univ.inf' hM (conNodeStep it dy dw)) := by
  have hdist : ∀ a b : ℝ, min 1 (min a b) = min (min 1 a) (min 1 b) := fun a b ↦ by
    simp [min_def]; split_ifs <;> linarith
  rw [qpPositivityStep_def, hdist, hdist, min_one_stepToBoundary_eq_inf' hN,
    min_one_stepToBoundary_eq_inf' hN, min_one_stepToBoundary_eq_inf' hM,
    min_one_stepToBoundary_eq_inf' hM, min_inf'_eq_inf'_min hN, min_inf'_eq_inf'_min hM]; rfl
/-- `qpPositivityStep` never exceeds `1`. -/
theorem qpPositivityStep_le_one (it : QPIterate n m) (dx : Fin n → ℝ) (dy : Fin m → ℝ)
    (dz : Fin n → ℝ) (dw : Fin m → ℝ) : qpPositivityStep it dx dy dz dw ≤ 1 :=
  min_le_of_left_le (min_le_left _ _)
/-- On the strict interior, `qpPositivityStep` is strictly positive. -/
theorem qpPositivityStep_pos {it : QPIterate n m} (hit : it.IsInterior) (dx : Fin n → ℝ)
    (dy : Fin m → ℝ) (dz : Fin n → ℝ) (dw : Fin m → ℝ) : 0 < qpPositivityStep it dx dy dz dw := by
  rw [qpPositivityStep_def]
  exact lt_min (lt_min zero_lt_one (lt_min (stepToBoundary_pos hit.x_pos)
      (stepToBoundary_pos hit.z_pos)))
    (lt_min zero_lt_one (lt_min (stepToBoundary_pos hit.y_pos) (stepToBoundary_pos hit.w_pos)))
private lemma qpPositivityStep_le_bounds (it : QPIterate n m) (dx dy dz dw) :
    let α := qpPositivityStep it dx dy dz dw
    α ≤ stepToBoundary it.x dx ∧ α ≤ stepToBoundary it.y dy ∧
      α ≤ stepToBoundary it.z dz ∧ α ≤ stepToBoundary it.w dw :=
  ⟨(min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
   (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
   (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
   (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
private lemma add_smul_nonneg_of_le_stepToBoundary {k : ℕ} {u du : Fin k → ℝ}
    (hu : ∀ i, 0 < u i) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ stepToBoundary u du) (i : Fin k) :
    0 ≤ u i + α * du i := by
  by_cases hi : du i < 0
  · have hmul := mul_le_mul_of_nonneg_right (hα.trans (stepToBoundary_le_neg_div hi))
      (neg_nonneg.mpr hi.le)
    have : du i ≠ 0 := hi.ne; have : (-u i / du i) * (-du i) = u i := by field_simp
    linarith
  · linarith [hu i, mul_nonneg hα0 (not_lt.mp hi)]
/-- On the strict interior, `qpPositivityStep` belongs to `qpProductStepSet`. -/
theorem qpPositivityStep_mem_qpProductStepSet {it : QPIterate n m} (hit : it.IsInterior)
    (dx : Fin n → ℝ) (dy : Fin m → ℝ) (dz : Fin n → ℝ) (dw : Fin m → ℝ) :
    qpPositivityStep it dx dy dz dw ∈ qpProductStepSet it dx dy dz dw := by
  have hα : 0 < qpPositivityStep it dx dy dz dw := qpPositivityStep_pos hit dx dy dz dw
  obtain ⟨hx, hy, hz, hw⟩ := qpPositivityStep_le_bounds it dx dy dz dw
  exact ⟨hα, fun i ↦ mul_nonneg (add_smul_nonneg_of_le_stepToBoundary hit.x_pos hα.le hx i)
      (add_smul_nonneg_of_le_stepToBoundary hit.z_pos hα.le hz i),
    fun j ↦ mul_nonneg (add_smul_nonneg_of_le_stepToBoundary hit.y_pos hα.le hy j)
      (add_smul_nonneg_of_le_stepToBoundary hit.w_pos hα.le hw j)⟩

/-- One damped interior-point step updating `(it, μ)` via `qpCGOutput`, `0.99 * qpPositivityStep`,
and `μ' = δ * μ`. -/
noncomputable def qpIPMStepWithMu (I : QPInstance n m) (δ : ℝ)
    (st : QPIterate n m × ℝ) : QPIterate n m × ℝ :=
  let dy := qpCGOutput I st.1 st.2; let dx := qpDeltaX I st.1 st.2 dy
  let dz := qpDeltaZ st.1 st.2 dx; let dw := qpDeltaW st.1 st.2 dy
  let step := (99 / 100 : ℝ) * qpPositivityStep st.1 dx dy dz dw
  (⟨st.1.x + step • dx, st.1.y + step • dy, st.1.z + step • dz, st.1.w + step • dw⟩, δ * st.2)
theorem qpIPMStepWithMu_def (I : QPInstance n m) (δ st) : qpIPMStepWithMu I δ st =
    let dy := qpCGOutput I st.1 st.2; let dx := qpDeltaX I st.1 st.2 dy
    let dz := qpDeltaZ st.1 st.2 dx; let dw := qpDeltaW st.1 st.2 dy
    let step := (99 / 100 : ℝ) * qpPositivityStep st.1 dx dy dz dw
    (⟨st.1.x + step • dx, st.1.y + step • dy, st.1.z + step • dz, st.1.w + step • dw⟩,
      δ * st.2) := by rfl
@[simp, grind =] theorem qpIPMStepWithMu_fst_x (I : QPInstance n m) (δ st) :
    (qpIPMStepWithMu I δ st).1.x = (let dy := qpCGOutput I st.1 st.2
      let dx := qpDeltaX I st.1 st.2 dy
      st.1.x + ((99 / 100 : ℝ) * qpPositivityStep st.1 dx dy (qpDeltaZ st.1 st.2 dx)
        (qpDeltaW st.1 st.2 dy)) • dx) := by rfl
@[simp, grind =] theorem qpIPMStepWithMu_fst_y (I : QPInstance n m) (δ st) :
    (qpIPMStepWithMu I δ st).1.y = (let dy := qpCGOutput I st.1 st.2
      let dx := qpDeltaX I st.1 st.2 dy
      st.1.y + ((99 / 100 : ℝ) * qpPositivityStep st.1 dx dy (qpDeltaZ st.1 st.2 dx)
        (qpDeltaW st.1 st.2 dy)) • dy) := by rfl
@[simp, grind =] theorem qpIPMStepWithMu_fst_z (I : QPInstance n m) (δ st) :
    (qpIPMStepWithMu I δ st).1.z = (let dy := qpCGOutput I st.1 st.2
      let dx := qpDeltaX I st.1 st.2 dy; let dz := qpDeltaZ st.1 st.2 dx
      st.1.z + ((99 / 100 : ℝ) * qpPositivityStep st.1 dx dy dz
        (qpDeltaW st.1 st.2 dy)) • dz) := by rfl
@[simp, grind =] theorem qpIPMStepWithMu_fst_w (I : QPInstance n m) (δ st) :
    (qpIPMStepWithMu I δ st).1.w = (let dy := qpCGOutput I st.1 st.2
      let dx := qpDeltaX I st.1 st.2 dy; let dw := qpDeltaW st.1 st.2 dy
      st.1.w + ((99 / 100 : ℝ) * qpPositivityStep st.1 dx dy (qpDeltaZ st.1 st.2 dx)
        dw) • dw) := by rfl
@[simp, grind =] theorem qpIPMStepWithMu_snd (I : QPInstance n m) (δ st) :
    (qpIPMStepWithMu I δ st).2 = δ * st.2 := by rfl
/-- Full `t`-step interior-point trajectory starting from `(it₀, qpBarrierMu it₀)`. -/
noncomputable def qpIPMIter (I : QPInstance n m) (δ : ℝ) (it₀ : QPIterate n m) (t : ℕ) :
    QPIterate n m × ℝ := (qpIPMStepWithMu I δ)^[t] (it₀, qpBarrierMu it₀)
theorem qpIPMIter_def (I : QPInstance n m) (δ it₀ t) :
    qpIPMIter I δ it₀ t = (qpIPMStepWithMu I δ)^[t] (it₀, qpBarrierMu it₀) := by rfl
@[simp, grind =] theorem qpIPMIter_zero (I : QPInstance n m) (δ it₀) :
    qpIPMIter I δ it₀ 0 = (it₀, qpBarrierMu it₀) := by rfl
@[simp, grind =] theorem qpIPMIter_succ (I : QPInstance n m) (δ it₀ t) :
    qpIPMIter I δ it₀ (t + 1) = qpIPMStepWithMu I δ (qpIPMIter I δ it₀ t) :=
  Function.iterate_succ_apply' (qpIPMStepWithMu I δ) t (it₀, qpBarrierMu it₀)
private lemma step99_pos {k : ℕ} {u du : Fin k → ℝ} (hu : ∀ i, 0 < u i) {α : ℝ} (hα : 0 < α)
    (hle : α ≤ stepToBoundary u du) : ∀ i, 0 < u i + ((99 / 100 : ℝ) * α) * du i :=
  add_smul_pos_of_lt_stepToBoundary hu (by positivity)
    ((by linarith : (99 / 100 : ℝ) * α < α).trans_le hle)
/-- Every iterate `qpIPMIter I δ it₀ t` remains strictly interior with strictly positive barrier
parameter whenever `n > 0`, `δ > 0`, and `it₀.IsInterior`. -/
theorem isInterior_qpIPMIter [NeZero n] (I : QPInstance n m) {δ : ℝ} (hδ : 0 < δ)
    {it₀ : QPIterate n m} (hit₀ : it₀.IsInterior) (t : ℕ) :
    (qpIPMIter I δ it₀ t).1.IsInterior ∧ 0 < (qpIPMIter I δ it₀ t).2 := by
  induction t with
  | zero => exact ⟨hit₀, qpBarrierMu_pos (Or.inl (NeZero.pos n)) hit₀⟩
  | succ t ih =>
    rw [qpIPMIter_succ]; rcases ih with ⟨hit, hμ⟩; set st := qpIPMIter I δ it₀ t
    set dy := qpCGOutput I st.1 st.2; set dx := qpDeltaX I st.1 st.2 dy
    set dz := qpDeltaZ st.1 st.2 dx; set dw := qpDeltaW st.1 st.2 dy
    have hα := qpPositivityStep_pos hit dx dy dz dw
    obtain ⟨hx, hy, hz, hw⟩ := qpPositivityStep_le_bounds st.1 dx dy dz dw
    exact ⟨⟨step99_pos hit.x_pos hα hx, step99_pos hit.y_pos hα hy,
      step99_pos hit.z_pos hα hz, step99_pos hit.w_pos hα hw⟩, mul_pos hδ hμ⟩
/-- Convex-QP loop invariant: under `I.Q.PosSemidef`, `δ > 0`, and `it₀.IsInterior`, every iterate
`t` stays strictly interior with `μₜ > 0` and `qpCGOutput` solves `IsQPReducedKKT`. -/
theorem qpIPMIter_solves_reducedKKT [NeZero n] {I : QPInstance n m}
    (hQ : I.Q.PosSemidef) {δ : ℝ} (hδ : 0 < δ) {it₀ : QPIterate n m}
    (hit₀ : it₀.IsInterior) (t : ℕ) :
    let st := qpIPMIter I δ it₀ t; let dy := qpCGOutput I st.1 st.2
    st.1.IsInterior ∧ 0 < st.2 ∧ IsQPReducedKKT I st.1 st.2 (qpDeltaX I st.1 st.2 dy) dy := by
  obtain ⟨hit, hμ⟩ := isInterior_qpIPMIter I hδ hit₀ t
  exact ⟨hit, hμ, (qpCGOutput_solves_reducedKKT hQ hit (qpIPMIter I δ it₀ t).2).2⟩
end Algorithms
end Papers.arxiv_2410_03720
