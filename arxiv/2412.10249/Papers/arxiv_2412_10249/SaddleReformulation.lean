module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Perelli, Carola-Bibiane
   Schonlieb, Matthias J. Ehrhardt, "Stochastic Multiresolution Image Sketching for Inverse
   Imaging Problems", arXiv:2412.10249, https://arxiv.org/abs/2412.10249. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alessandro Perelli, Carola-Bibiane Schönlieb, and Matthias J. Ehrhardt,
"Stochastic Multiresolution Image Sketching for Inverse Imaging Problems",
arXiv:2412.10249 (v1), https://arxiv.org/abs/2412.10249.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2412_10249/README.md.
-/

public import Papers.arxiv_2412_10249.StronglyConvex
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Saddle-Point Reformulation, SAGA Transitions, and Strong-Convexity Normalization

This module formalizes the composite primal optimization problem, its Fenchel–Moreau saddle-point
reformulation, primal and primal-dual SAGA step transitions, and the strong-convexity normalization
from Section 3 (`Sec3_Convergence_Analysis.tex`, Sections 3.1–3.3) of `arXiv:2412.10249v1`.

## Main declarations

* `primalObjective`, `primalObjective_sum`: composite objective `x ↦ f (A x) + g x`.
* `iSup_sub_fenchelConjugate_add_eq_primalObjective`,
  `iSup_sum_sub_fenchelConjugate_add_eq_primalObjective`: Fenchel–Moreau dual supremum
  representation of `primalObjective`.
* `IsSaddlePoint`, `isSaddlePoint_iff_forall_le`, `isMinOn_primalObjective_of_isSaddlePoint`:
  first-order subdifferential KKT saddle-point condition, equivalence with real minimax
  inequalities, and global primal optimality of saddle points.
* `sagaPrimalStep`, `sagaSaddleStep`: single-step transitions of primal SAGA and primal-dual
  saddle-point SAGA.
* `rescaleFunc`, `rescaleOp`, `isStronglyConvex_one_rescaleFunc_iff`, `proximalMap_rescaleFunc`,
  `isSaddlePoint_rescale_iff`, `normalizedSagaPrimalDualStep`: rescaling of `(f^*, g, A)` to
  `1`-strong convexity and normalized primal-dual SAGA iteration.

## Source correspondence

Read against `Sec3_Convergence_Analysis.tex` of `arXiv:2412.10249v1`:

* `\label{sec:saddle-point}`–`\label{table:SAGA_mres}` (lines 1–71): `primalObjective`,
  `iSup_sub_fenchelConjugate_add_eq_primalObjective`,
  `iSup_sum_sub_fenchelConjugate_add_eq_primalObjective`, `IsSaddlePoint`,
  `isSaddlePoint_iff_forall_le`, `isMinOn_primalObjective_of_isSaddlePoint`, `sagaPrimalStep`,
  `sagaSaddleStep`.
* `\label{A:scaling}`–`\label{alg:NImaSk}` (lines 79–120): `rescaleFunc`, `rescaleOp`,
  `isStronglyConvex_one_rescaleFunc_iff`, `norm_rescaleOp_sq`, `isSaddlePoint_rescale_iff`,
  `proximalMap_rescaleFunc`, `normalizedSagaPrimalDualStep`.

## Formalization Notes

In `Sec3_Convergence_Analysis.tex`, Algorithm 3.2 (`\label{table:SAGA_mres}`, lines 60, 65 vs.
67–68), `φ` and `ψ` are swapped between update (`φ_i = A_i^* y ∈ X`, `ψ_i = A_i x ∈ Y`) and use in
the proximal steps; we follow Algorithm 3.3 (`\label{alg:NImaSk}`, lines 110, 114–116) with
`φ_i ∈ Y` (`A_i x`) and `ψ_i ∈ X` (`A_i^* y`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace InnerProduct

namespace Papers.arxiv_2412_10249

/-! ### Composite primal objective and Fenchel–Moreau saddle-point formulation -/

section PrimalObjectiveDefs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Composite primal objective `x ↦ f (A x) + g x`. -/
def primalObjective (f : Y → EReal) (g : X → EReal) (A : X →L[ℝ] Y) (x : X) : EReal := f (A x) + g x

@[simp, grind =] theorem primalObjective_apply (f : Y → EReal) (g : X → EReal) (A : X →L[ℝ] Y)
    (x : X) : primalObjective f g A x = f (A x) + g x := (rfl)

/-- Finite-sum operator decomposition of the composite primal objective for `A = ∑ i, A i`. -/
theorem primalObjective_sum {n : ℕ} (f : Y → EReal) (g : X → EReal) (A : Fin n → X →L[ℝ] Y)
    (x : X) : primalObjective f g (∑ i : Fin n, A i) x = f (∑ i : Fin n, A i x) + g x := by simp

end PrimalObjectiveDefs

section FenchelMoreauPrimal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Fenchel–Moreau dual supremum representation of `primalObjective f g A x`. -/
theorem iSup_sub_fenchelConjugate_add_eq_primalObjective {f : Y → EReal}
    (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hf_bot : ∀ y, f y ≠ ⊥) (g : X → EReal) (A : X →L[ℝ] Y) (x : X) :
    (⨆ y : Y, (((⟪y, A x⟫ : ℝ) : EReal) - TauCeti.fenchelConjugate (innerₗ Y) f y)) + g x =
      primalObjective f g A x := by
  have hfm := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf_conv hf_lsc
    hf_bot) (A x)
  rw [TauCeti.fenchelConjugate_apply] at hfm; simp only [innerₗ_apply_apply] at hfm
  rw [primalObjective_apply, ← hfm]

/-- Fenchel–Moreau dual supremum representation for a finite operator sum `A = ∑ i, A i`. -/
theorem iSup_sum_sub_fenchelConjugate_add_eq_primalObjective {n : ℕ} {f : Y → EReal}
    (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hf_bot : ∀ y, f y ≠ ⊥) (g : X → EReal) (A : Fin n → X →L[ℝ] Y) (x : X) :
    (⨆ y : Y, (((∑ i : Fin n, ⟪y, A i x⟫ : ℝ) : EReal) -
      TauCeti.fenchelConjugate (innerₗ Y) f y)) + g x =
      primalObjective f g (∑ i : Fin n, A i) x := by
  rw [← iSup_sub_fenchelConjugate_add_eq_primalObjective hf_conv hf_lsc hf_bot g (∑ i, A i) x]
  simp [inner_sum]

end FenchelMoreauPrimal

section SaddlePoint

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- First-order subdifferential KKT saddle-point condition: `-((A†) yStar) ∈ ∂g(xStar)` and
`A xStar ∈ ∂fStar(yStar)`. -/
def IsSaddlePoint (fStar : Y → EReal) (g : X → EReal) (A : X →L[ℝ] Y) (xStar : X) (yStar : Y) :
    Prop :=
  -((A†) yStar) ∈ TauCeti.subdifferential (innerₗ X) g xStar ∧
    A xStar ∈ TauCeti.subdifferential (innerₗ Y) fStar yStar

@[simp, grind =] theorem isSaddlePoint_iff {fStar : Y → EReal} {g : X → EReal} {A : X →L[ℝ] Y}
    {xStar : X} {yStar : Y} : IsSaddlePoint fStar g A xStar yStar ↔
      -((A†) yStar) ∈ TauCeti.subdifferential (innerₗ X) g xStar ∧
        A xStar ∈ TauCeti.subdifferential (innerₗ Y) fStar yStar := (Iff.rfl)

/-- Equivalence between `IsSaddlePoint` and the real minimax saddle-point inequalities across the
effective domains of `g` and `fStar`. -/
theorem isSaddlePoint_iff_forall_le {fStar : Y → EReal} {g : X → EReal}
    (hfStar : TauCeti.IsProper fStar) (hg : TauCeti.IsProper g) (A : X →L[ℝ] Y)
    (xStar : X) (yStar : Y) :
    IsSaddlePoint fStar g A xStar yStar ↔
      g xStar ≠ ⊥ ∧ g xStar ≠ ⊤ ∧ fStar yStar ≠ ⊥ ∧ fStar yStar ≠ ⊤ ∧
        (∀ y, fStar y ≠ ⊤ →
          ⟪y, A xStar⟫ - (fStar y).toReal + (g xStar).toReal ≤
            ⟪yStar, A xStar⟫ - (fStar yStar).toReal + (g xStar).toReal) ∧
        (∀ x, g x ≠ ⊤ →
          ⟪yStar, A xStar⟫ - (fStar yStar).toReal + (g xStar).toReal ≤
            ⟪yStar, A x⟫ - (fStar yStar).toReal + (g x).toReal) := by
  rw [isSaddlePoint_iff]
  refine ⟨fun ⟨hx, hy⟩ ↦ ⟨TauCeti.ne_bot_of_mem_subdifferential _ hx,
      TauCeti.ne_top_of_mem_subdifferential _ hx, TauCeti.ne_bot_of_mem_subdifferential _ hy,
      TauCeti.ne_top_of_mem_subdifferential _ hy, fun y hy_top ↦ ?_, fun x hx_top ↦ ?_⟩,
    fun ⟨_, hx_top, _, hy_top, hmax, hmin⟩ ↦
      ⟨(TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ X) hg.ne_bot hx_top).2
          fun x hx' ↦ ?_,
        (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ Y) hfStar.ne_bot hy_top).2
          fun y hy' ↦ ?_⟩⟩
  · have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hy hy_top
    rw [innerₗ_apply_apply, inner_sub_left] at h; linarith
  · have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hx hx_top
    rw [innerₗ_apply_apply, inner_neg_right, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm yStar (A x), real_inner_comm yStar (A xStar)] at h; linarith
  · have h := hmin x hx'
    rw [innerₗ_apply_apply, inner_neg_right, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm yStar (A x), real_inner_comm yStar (A xStar)]; linarith
  · have h := hmax y hy'; rw [innerₗ_apply_apply, inner_sub_left]; linarith

/-- Primal optimality of saddle points: if `f` is proper, lower semicontinuous, and has convex real
epigraph, and `(xStar, yStar)` is a saddle point for `(f^*, g, A)`, then `xStar` globally minimizes
`primalObjective f g A`. -/
theorem isMinOn_primalObjective_of_isSaddlePoint {f : Y → EReal} {g : X → EReal}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : Y × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {A : X →L[ℝ] Y} {xStar : X} {yStar : Y}
    (hs : IsSaddlePoint (TauCeti.fenchelConjugate (innerₗ Y) f) g A xStar yStar) :
    IsMinOn (primalObjective f g A) Set.univ xStar := by
  rw [isMinOn_univ_iff]; intro x; rw [isSaddlePoint_iff] at hs; rcases hs with ⟨hx_sub, hy_sub⟩
  have hy_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) hy_sub
  have hy_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hy_sub
  have hx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ X) hx_sub
  have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hx_sub
  have hfyeq := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ Y)).1 hy_sub
  have hfm := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf_conv hf_lsc
    hf.ne_bot) (A xStar)
  rw [hfm, innerₗ_apply_apply, ← EReal.coe_toReal hy_top hy_bot] at hfyeq
  set rStar := (TauCeti.fenchelConjugate (innerₗ Y) f yStar).toReal
  have hf_xStar : f (A xStar) = ((⟪yStar, A xStar⟫ - rStar : ℝ) : EReal) := by
    rw [EReal.coe_sub, ← hfyeq, add_comm, EReal.add_sub_cancel_right]
  have hfy_le := TauCeti.le_add_fenchelConjugate (innerₗ Y) (hf.ne_bot (A x)) hy_bot
  rw [innerₗ_apply_apply, real_inner_comm yStar (A x), ← EReal.coe_toReal hy_top hy_bot] at hfy_le
  have hf_le : ((⟪yStar, A x⟫ - rStar : ℝ) : EReal) ≤ f (A x) := by
    rw [EReal.coe_sub]; exact EReal.sub_le_of_le_add hfy_le
  have hg_le := TauCeti.add_le_of_mem_subdifferential (innerₗ X) hx_sub x
  rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add, innerₗ_apply_apply, inner_neg_right,
    inner_sub_left, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm yStar (A x),
    real_inner_comm yStar (A xStar)] at hg_le
  rw [primalObjective_apply, primalObjective_apply, hf_xStar, ← EReal.coe_toReal hx_top hx_bot,
    show ((⟪yStar, A xStar⟫ - rStar : ℝ) : EReal) + ((g xStar).toReal : EReal) =
      ((⟪yStar, A x⟫ - rStar : ℝ) : EReal) +
        (((g xStar).toReal + -(⟪yStar, A x⟫ - ⟪yStar, A xStar⟫) : ℝ) : EReal)
      by rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring]
  exact add_le_add hf_le hg_le

end SaddlePoint

/-! ### Primal SAGA and primal-dual saddle-point SAGA transitions -/

section SagaPrimal

variable {X : Type*} [NormedAddCommGroup X] [Module ℝ X]

/-- Single-step transition of primal SAGA for composite finite-sum minimization. -/
def sagaPrimalStep {n : ℕ} (g : X → EReal) (gradF : Fin n → X → X) (p : Fin n → ℝ) (σ : ℝ≥0)
    (state : X × (Fin n → X)) (idx : Fin n) : X × (Fin n → X) :=
  let φ' := Function.update state.2 idx (gradF idx state.1)
  (TauCeti.proximalMap g σ
    (state.1 - (σ : ℝ) • ((p idx)⁻¹ • (φ' idx - state.2 idx) + ∑ i : Fin n, state.2 i)), φ')

@[simp, grind =] theorem sagaPrimalStep_fst {n : ℕ} (g : X → EReal) (gradF : Fin n → X → X)
    (p : Fin n → ℝ) (σ : ℝ≥0) (state : X × (Fin n → X)) (idx : Fin n) :
    (sagaPrimalStep g gradF p σ state idx).1 = TauCeti.proximalMap g σ
      (state.1 - (σ : ℝ) • ((p idx)⁻¹ • (gradF idx state.1 - state.2 idx) +
        ∑ i : Fin n, state.2 i)) := by simp [sagaPrimalStep]

@[simp, grind =] theorem sagaPrimalStep_snd {n : ℕ} (g : X → EReal) (gradF : Fin n → X → X)
    (p : Fin n → ℝ) (σ : ℝ≥0) (state : X × (Fin n → X)) (idx : Fin n) :
    (sagaPrimalStep g gradF p σ state idx).2 = Function.update state.2 idx (gradF idx state.1) :=
  (rfl)

end SagaPrimal

section SagaSaddle

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Single-step transition of primal-dual saddle-point SAGA with primal step size `σx`, dual step
size `σy`, forward memory `φ : Fin n → Y` (`A_i x`), and adjoint memory `ψ : Fin n → X`
(`(A_i†) y`). -/
def sagaSaddleStep {n : ℕ} (g : X → EReal) (fStar : Y → EReal) (A : Fin n → X →L[ℝ] Y)
    (p : Fin n → ℝ) (σx σy : ℝ≥0) (state : X × Y × (Fin n → Y) × (Fin n → X)) (idx : Fin n) :
    X × Y × (Fin n → Y) × (Fin n → X) :=
  let φ' := Function.update state.2.2.1 idx (A idx state.1)
  let ψ' := Function.update state.2.2.2 idx (((A idx)†) state.2.1)
  (TauCeti.proximalMap g σx
      (state.1 - (σx : ℝ) • ((p idx)⁻¹ • (ψ' idx - state.2.2.2 idx) + ∑ i : Fin n, state.2.2.2 i)),
    TauCeti.proximalMap fStar σy
      (state.2.1 + (σy : ℝ) • ((p idx)⁻¹ • (φ' idx - state.2.2.1 idx) +
        ∑ i : Fin n, state.2.2.1 i)), φ', ψ')

@[simp, grind =] theorem sagaSaddleStep_fst {n : ℕ} (g : X → EReal) (fStar : Y → EReal)
    (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σx σy : ℝ≥0)
    (state : X × Y × (Fin n → Y) × (Fin n → X)) (idx : Fin n) :
    (sagaSaddleStep g fStar A p σx σy state idx).1 = TauCeti.proximalMap g σx
      (state.1 - (σx : ℝ) • ((p idx)⁻¹ • ((((A idx)†) state.2.1) - state.2.2.2 idx) +
        ∑ i : Fin n, state.2.2.2 i)) := by simp [sagaSaddleStep]

@[simp, grind =] theorem sagaSaddleStep_snd_fst {n : ℕ} (g : X → EReal) (fStar : Y → EReal)
    (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σx σy : ℝ≥0)
    (state : X × Y × (Fin n → Y) × (Fin n → X)) (idx : Fin n) :
    (sagaSaddleStep g fStar A p σx σy state idx).2.1 = TauCeti.proximalMap fStar σy
      (state.2.1 + (σy : ℝ) • ((p idx)⁻¹ • (A idx state.1 - state.2.2.1 idx) +
        ∑ i : Fin n, state.2.2.1 i)) := by simp [sagaSaddleStep]

@[simp, grind =] theorem sagaSaddleStep_snd_snd_fst {n : ℕ} (g : X → EReal) (fStar : Y → EReal)
    (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σx σy : ℝ≥0)
    (state : X × Y × (Fin n → Y) × (Fin n → X)) (idx : Fin n) :
    (sagaSaddleStep g fStar A p σx σy state idx).2.2.1 =
      Function.update state.2.2.1 idx (A idx state.1) := (rfl)

@[simp, grind =] theorem sagaSaddleStep_snd_snd_snd {n : ℕ} (g : X → EReal) (fStar : Y → EReal)
    (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σx σy : ℝ≥0)
    (state : X × Y × (Fin n → Y) × (Fin n → X)) (idx : Fin n) :
    (sagaSaddleStep g fStar A p σx σy state idx).2.2.2 =
      Function.update state.2.2.2 idx (((A idx)†) state.2.1) := (rfl)

end SagaSaddle

/-! ### Strong-convexity normalization and rescaled proximal operator -/

section NormalizationFunc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Argument rescaling `x ↦ φ ((√μ)⁻¹ • x)` normalizing a `μ`-strongly convex functional to `1`. -/
def rescaleFunc (μ : ℝ) (φ : H → EReal) (x : H) : EReal := φ ((Real.sqrt μ)⁻¹ • x)

@[simp, grind =] theorem rescaleFunc_apply (μ : ℝ) (φ : H → EReal) (x : H) :
    rescaleFunc μ φ x = φ ((Real.sqrt μ)⁻¹ • x) := (rfl)

/-- Evaluating `rescaleFunc μ φ` at `√μ • x` recovers `φ x` when `0 < μ`. -/
theorem rescaleFunc_smul_sqrt {μ : ℝ} (hμ : 0 < μ) (φ : H → EReal) (x : H) :
    rescaleFunc μ φ (Real.sqrt μ • x) = φ x := by
  rw [rescaleFunc_apply, inv_smul_smul₀ (Real.sqrt_pos.2 hμ).ne']

/-- Properness is preserved and reflected under `rescaleFunc μ` for `0 < μ`. -/
theorem isProper_rescaleFunc_iff {μ : ℝ} (hμ : 0 < μ) (φ : H → EReal) :
    TauCeti.IsProper (rescaleFunc μ φ) ↔ TauCeti.IsProper φ := by
  have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  rw [TauCeti.isProper_iff, TauCeti.isProper_iff]
  refine ⟨fun ⟨hbot, x₀, htop⟩ ↦ ⟨fun x ↦ ?_, (Real.sqrt μ)⁻¹ • x₀, htop⟩,
    fun ⟨hbot, x₀, htop⟩ ↦ ⟨fun _ ↦ hbot _, Real.sqrt μ • x₀, ?_⟩⟩
  · simpa [rescaleFunc_apply, inv_smul_smul₀ hs] using hbot (Real.sqrt μ • x)
  · simpa [rescaleFunc_apply, inv_smul_smul₀ hs] using htop

/-- Lower semicontinuity is preserved and reflected under `rescaleFunc μ` for `0 < μ`. -/
theorem lowerSemicontinuous_rescaleFunc_iff {μ : ℝ} (hμ : 0 < μ) (φ : H → EReal) :
    LowerSemicontinuous (rescaleFunc μ φ) ↔ LowerSemicontinuous φ := by
  have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  refine ⟨fun hlsc ↦ ?_, fun hlsc ↦ hlsc.comp (continuous_const.smul continuous_id)⟩
  have hcomp : LowerSemicontinuous (fun x : H ↦ rescaleFunc μ φ (Real.sqrt μ • x)) :=
    hlsc.comp (continuous_const.smul continuous_id)
  rwa [show (fun x : H ↦ rescaleFunc μ φ (Real.sqrt μ • x)) = φ from
    funext fun x ↦ by simp [rescaleFunc_apply, inv_smul_smul₀ hs]] at hcomp

/-- Convexity of the real epigraph is preserved and reflected under `rescaleFunc μ` for `0 < μ`. -/
theorem convex_epigraph_rescaleFunc_iff {μ : ℝ} (hμ : 0 < μ) (φ : H → EReal) :
    Convex ℝ {p : H × ℝ | rescaleFunc μ φ p.1 ≤ p.2} ↔ Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := by
  have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  let L₁ : H × ℝ →ₗ[ℝ] H × ℝ := ((Real.sqrt μ)⁻¹ • LinearMap.fst ℝ H ℝ).prod (LinearMap.snd ℝ H ℝ)
  let L₂ : H × ℝ →ₗ[ℝ] H × ℝ := (Real.sqrt μ • LinearMap.fst ℝ H ℝ).prod (LinearMap.snd ℝ H ℝ)
  refine ⟨fun hconv ↦ ?_, fun hconv ↦ ?_⟩
  · convert hconv.linear_preimage L₂ using 1; ext ⟨x, r⟩; simp [L₂, inv_smul_smul₀ hs]
  · convert hconv.linear_preimage L₁ using 1; ext ⟨x, r⟩; simp [L₁]

/-- Normalization of strong convexity: for `0 < μ`, `rescaleFunc μ φ` is `1`-strongly convex iff
`φ` is `μ`-strongly convex. -/
theorem isStronglyConvex_one_rescaleFunc_iff {μ : ℝ} (hμ : 0 < μ) (φ : H → EReal) :
    IsStronglyConvex 1 (rescaleFunc μ φ) ↔ IsStronglyConvex μ φ := by
  have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  let L₁ : H × ℝ →ₗ[ℝ] H × ℝ := ((Real.sqrt μ)⁻¹ • LinearMap.fst ℝ H ℝ).prod (LinearMap.snd ℝ H ℝ)
  let L₂ : H × ℝ →ₗ[ℝ] H × ℝ := (Real.sqrt μ • LinearMap.fst ℝ H ℝ).prod (LinearMap.snd ℝ H ℝ)
  rw [isStronglyConvex_iff, isStronglyConvex_iff]
  refine ⟨fun hconv ↦ ?_, fun hconv ↦ ?_⟩
  · convert hconv.linear_preimage L₂ using 1; ext ⟨x, r⟩
    change φ x - ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≤ r ↔
      φ ((Real.sqrt μ)⁻¹ • (Real.sqrt μ • x)) - ((1 / 2 * ‖Real.sqrt μ • x‖ ^ 2 : ℝ) : EReal) ≤ r
    rw [inv_smul_smul₀ hs, show (1 : ℝ) / 2 * ‖Real.sqrt μ • x‖ ^ 2 = μ / 2 * ‖x‖ ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg μ), mul_pow, Real.sq_sqrt hμ.le]; ring]
  · convert hconv.linear_preimage L₁ using 1; ext ⟨x, r⟩
    change φ ((Real.sqrt μ)⁻¹ • x) - ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≤ r ↔
      φ ((Real.sqrt μ)⁻¹ • x) - ((μ / 2 * ‖(Real.sqrt μ)⁻¹ • x‖ ^ 2 : ℝ) : EReal) ≤ r
    rw [show μ / 2 * ‖(Real.sqrt μ)⁻¹ • x‖ ^ 2 = (1 : ℝ) / 2 * ‖x‖ ^ 2 by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg μ)), mul_pow, inv_pow,
        Real.sq_sqrt hμ.le]; field_simp]

/-- Subdifferential scaling rule for `rescaleFunc μ φ` when `0 < μ`. -/
theorem mem_subdifferential_rescaleFunc_iff {μ : ℝ} (hμ : 0 < μ) (φ : H → EReal) (x u : H) :
    u ∈ TauCeti.subdifferential (innerₗ H) (rescaleFunc μ φ) x ↔
      Real.sqrt μ • u ∈ TauCeti.subdifferential (innerₗ H) φ ((Real.sqrt μ)⁻¹ • x) := by
  have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  simp only [TauCeti.mem_subdifferential_iff, rescaleFunc_apply, innerₗ_apply_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h z ↦ ?_, fun h x' ↦ ?_⟩
  · have hz := h (Real.sqrt μ • z)
    rwa [inv_smul_smul₀ hs, show Real.sqrt μ • z - x = Real.sqrt μ • (z - (Real.sqrt μ)⁻¹ • x) by
      rw [smul_sub, smul_inv_smul₀ hs], real_inner_smul_left, ← real_inner_smul_right] at hz
  · have hx' := h ((Real.sqrt μ)⁻¹ • x')
    rwa [← smul_sub, real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hs] at hx'

/-- Rescaled proximal operator formula on a complete real Hilbert space `H`: for `0 < μ` and
`0 < σ`, `proximalMap (rescaleFunc μ φ) σ p = √μ • proximalMap φ (σ μ⁻¹) ((√μ)⁻¹ • p)`. -/
theorem proximalMap_rescaleFunc [CompleteSpace H] {μ : ℝ} (hμ : 0 < μ) {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) {σ : ℝ≥0} (hσ : 0 < σ) (p : H) :
    TauCeti.proximalMap (rescaleFunc μ φ) σ p =
      Real.sqrt μ • TauCeti.proximalMap φ (σ * ⟨μ⁻¹, inv_nonneg.2 hμ.le⟩)
        ((Real.sqrt μ)⁻¹ • p) := by
  have hs_pos : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  set τ' : ℝ≥0 := σ * ⟨μ⁻¹, inv_nonneg.2 hμ.le⟩
  have hτ'_pos : 0 < τ' := mul_pos hσ (NNReal.coe_pos.1 (inv_pos.2 hμ))
  have hφ_res := (isProper_rescaleFunc_iff hμ φ).2 hφ
  have hconv_res := (convex_epigraph_rescaleFunc_iff hμ φ).2 hconv
  have hlsc_res := (lowerSemicontinuous_rescaleFunc_iff hμ φ).2 hlsc
  set q := TauCeti.proximalMap φ τ' ((Real.sqrt μ)⁻¹ • p); symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ_res hconv_res hlsc_res hσ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ_res hconv_res hσ,
    mem_subdifferential_rescaleFunc_iff hμ, inv_smul_smul₀ hs_pos.ne']
  have hvec : Real.sqrt μ • ((σ : ℝ)⁻¹ • (p - Real.sqrt μ • q)) =
      (τ' : ℝ)⁻¹ • ((Real.sqrt μ)⁻¹ • p - q) := by
    have hτ'_coe : (τ' : ℝ)⁻¹ = μ * (σ : ℝ)⁻¹ := by
      change ((σ : ℝ) * μ⁻¹)⁻¹ = μ * (σ : ℝ)⁻¹; rw [mul_inv, inv_inv, mul_comm]
    conv_lhs => rw [← smul_inv_smul₀ hs_pos.ne' p]
    rw [← smul_sub, smul_comm (σ : ℝ)⁻¹, smul_smul, Real.mul_self_sqrt hμ.le, ← mul_smul, hτ'_coe]
  rw [hvec]; exact TauCeti.smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ'_pos _

end NormalizationFunc

section RescaleOpBasic

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Operator rescaling `(√(μg * μf))⁻¹ • A`. -/
def rescaleOp (μg μf : ℝ) (A : X →L[ℝ] Y) : X →L[ℝ] Y := (Real.sqrt (μg * μf))⁻¹ • A

@[simp, grind =] theorem rescaleOp_apply (μg μf : ℝ) (A : X →L[ℝ] Y) (x : X) :
    rescaleOp μg μf A x = (Real.sqrt (μg * μf))⁻¹ • A x := (rfl)

@[simp] theorem rescaleOp_sum {n : ℕ} (μg μf : ℝ) (A : Fin n → X →L[ℝ] Y) :
    rescaleOp μg μf (∑ i : Fin n, A i) = ∑ i : Fin n, rescaleOp μg μf (A i) := by
  simp [rescaleOp, Finset.smul_sum]

/-- Operator norm of `rescaleOp μg μf A` for `0 < μg` and `0 < μf`. -/
theorem norm_rescaleOp {μg μf : ℝ} (hμg : 0 < μg) (hμf : 0 < μf) (A : X →L[ℝ] Y) :
    ‖rescaleOp μg μf A‖ = (Real.sqrt (μg * μf))⁻¹ * ‖A‖ := by
  rw [rescaleOp, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- Squared operator norm `‖rescaleOp μg μf A‖ ^ 2 = ‖A‖ ^ 2 / (μg * μf)`. -/
theorem norm_rescaleOp_sq {μg μf : ℝ} (hμg : 0 < μg) (hμf : 0 < μf) (A : X →L[ℝ] Y) :
    ‖rescaleOp μg μf A‖ ^ 2 = ‖A‖ ^ 2 / (μg * μf) := by
  rw [norm_rescaleOp hμg hμf, mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]

end RescaleOpBasic

section NormalizationOp

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

@[simp] theorem adjoint_rescaleOp (μg μf : ℝ) (A : X →L[ℝ] Y) :
    (rescaleOp μg μf A)† = (Real.sqrt (μg * μf))⁻¹ • (A†) := by
  rw [rescaleOp, map_smulₛₗ]; simp

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Bilinear pairing invariance `⟪rescaleOp μg μf A (√μg • x), √μf • y⟫ = ⟪A x, y⟫`. -/
theorem inner_rescaleOp_smul_sqrt {μg μf : ℝ} (hμg : 0 < μg) (hμf : 0 < μf)
    (A : X →L[ℝ] Y) (x : X) (y : Y) :
    ⟪rescaleOp μg μf A (Real.sqrt μg • x), Real.sqrt μf • y⟫ = ⟪A x, y⟫ := by
  have hsg : Real.sqrt μg ≠ 0 := (Real.sqrt_pos.2 hμg).ne'
  have hsf : Real.sqrt μf ≠ 0 := (Real.sqrt_pos.2 hμf).ne'
  rw [rescaleOp_apply, map_smul, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, Real.sqrt_mul hμg.le]; field_simp

/-- Saddle-point recovery equivalence between `(f̃^*, g̃, Ã)` and `(f^*, g, A)` via
`x^* = (√μg)⁻¹ • x̃^*` and `y^* = (√μf)⁻¹ • ỹ^*`. -/
theorem isSaddlePoint_rescale_iff {μg μf : ℝ} (hμg : 0 < μg) (hμf : 0 < μf)
    (fStar : Y → EReal) (g : X → EReal) (A : X →L[ℝ] Y) (xTilde : X) (yTilde : Y) :
    IsSaddlePoint (rescaleFunc μf fStar) (rescaleFunc μg g) (rescaleOp μg μf A) xTilde yTilde ↔
      IsSaddlePoint fStar g A ((Real.sqrt μg)⁻¹ • xTilde) ((Real.sqrt μf)⁻¹ • yTilde) := by
  have hsg : Real.sqrt μg ≠ 0 := (Real.sqrt_pos.2 hμg).ne'
  have hsf : Real.sqrt μf ≠ 0 := (Real.sqrt_pos.2 hμf).ne'
  rw [isSaddlePoint_iff, isSaddlePoint_iff, mem_subdifferential_rescaleFunc_iff hμg,
    mem_subdifferential_rescaleFunc_iff hμf, adjoint_rescaleOp]
  have hx_eq : Real.sqrt μg • -(((Real.sqrt (μg * μf))⁻¹ • (A†)) yTilde) =
      -((A†) ((Real.sqrt μf)⁻¹ • yTilde)) := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_neg, map_smul, Real.sqrt_mul hμg.le,
      mul_inv, smul_smul]; congr 2; field_simp
  have hy_eq : Real.sqrt μf • rescaleOp μg μf A xTilde = A ((Real.sqrt μg)⁻¹ • xTilde) := by
    rw [rescaleOp_apply, map_smul, Real.sqrt_mul hμg.le, mul_inv, smul_smul]; congr 1; field_simp
  rw [hx_eq, hy_eq]

/-- Single-step transition of normalized primal-dual SAGA with common step size `σ`. -/
def normalizedSagaPrimalDualStep {n : ℕ} (gTilde : X → EReal) (fStarTilde : Y → EReal)
    (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (state : X × Y × (Fin n → Y) × (Fin n → X)) (idx : Fin n) :
    X × Y × (Fin n → Y) × (Fin n → X) := sagaSaddleStep gTilde fStarTilde A p σ σ state idx

@[simp, grind =] theorem normalizedSagaPrimalDualStep_fst {n : ℕ} (gTilde : X → EReal)
    (fStarTilde : Y → EReal) (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (state : X × Y × (Fin n → Y) × (Fin n → X)) (idx : Fin n) :
    (normalizedSagaPrimalDualStep gTilde fStarTilde A p σ state idx).1 =
      TauCeti.proximalMap gTilde σ
        (state.1 - (σ : ℝ) • ((p idx)⁻¹ • ((((A idx)†) state.2.1) - state.2.2.2 idx) +
          ∑ i : Fin n, state.2.2.2 i)) := by simp [normalizedSagaPrimalDualStep]

@[simp, grind =] theorem normalizedSagaPrimalDualStep_snd_fst {n : ℕ} (gTilde : X → EReal)
    (fStarTilde : Y → EReal) (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (state : X × Y × (Fin n → Y) × (Fin n → X)) (idx : Fin n) :
    (normalizedSagaPrimalDualStep gTilde fStarTilde A p σ state idx).2.1 =
      TauCeti.proximalMap fStarTilde σ
        (state.2.1 + (σ : ℝ) • ((p idx)⁻¹ • (A idx state.1 - state.2.2.1 idx) +
          ∑ i : Fin n, state.2.2.1 i)) := by simp [normalizedSagaPrimalDualStep]

@[simp, grind =] theorem normalizedSagaPrimalDualStep_snd_snd_fst {n : ℕ} (gTilde : X → EReal)
    (fStarTilde : Y → EReal) (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (state : X × Y × (Fin n → Y) × (Fin n → X)) (idx : Fin n) :
    (normalizedSagaPrimalDualStep gTilde fStarTilde A p σ state idx).2.2.1 =
      Function.update state.2.2.1 idx (A idx state.1) := (rfl)

@[simp, grind =] theorem normalizedSagaPrimalDualStep_snd_snd_snd {n : ℕ} (gTilde : X → EReal)
    (fStarTilde : Y → EReal) (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (σ : ℝ≥0)
    (state : X × Y × (Fin n → Y) × (Fin n → X)) (idx : Fin n) :
    (normalizedSagaPrimalDualStep gTilde fStarTilde A p σ state idx).2.2.2 =
      Function.update state.2.2.2 idx (((A idx)†) state.2.1) := (rfl)

end NormalizationOp

end Papers.arxiv_2412_10249

end

end
