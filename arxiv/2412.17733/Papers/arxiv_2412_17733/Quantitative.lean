module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.ParametricContraction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Antilipschitz
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Quantitative Bifurcation Theory on Hilbert Scales

This module formalizes under standard Lean axioms the abstract quantitative contraction mapping
lemma and the abstract quantitative Lyapunov–Schmidt bifurcation theory on Hilbert scales from
Section 6.1 of Faver, Hupkes, and Wright (`arXiv:2412.17733v1`).

## Main declarations

* `Papers.arxiv_2412_17733.abstract_fixed_point`, `abstract_fixed_point_lip`: uniform-in-`ε`
  parametric Banach contraction existence, uniqueness, linear amplitude bound, and parameter
  Lipschitz stability for `0 < ε < ε₀`.
* `Papers.arxiv_2412_17733.HilbertScale`: decreasing Hilbert/Banach scale `{X r}_{r ∈ ℝ}` with
  coherent injective continuous linear embeddings `X t →L[ℝ] X r` (`r ≤ t`).
* `Papers.arxiv_2412_17733.quantLinOp`, `quantLinDeriv`, `quantHessian`, `quantProjPi`,
  `quantXInfty`, `quantYInfty`, `quantLinearProjP`, `quantRemainderR`, `quantMapPsi`, `quantMapXi`:
  linearized operators, cokernel projections, complement subspaces, integral Taylor remainder, and
  modified Lyapunov–Schmidt fixed-point maps.
* `Papers.arxiv_2412_17733.taylor_expansion_Phib`, `exists_quantLinEquiv`, `quantLinInv`,
  `inner_quantLinDeriv_mu2_eq_zero`, `quant_fixedPoint_solves_Phib`: integral Taylor expansion,
  uniform Fredholm invertibility between `quantXInfty` and `quantYInfty`, secondary transversality
  orthogonality, and exact cancellation of the second cokernel equation via skew-symmetric
  symmetry operators.

## Source correspondence

* `arXiv:2412.17733v1`, Section 6.1, Lemma 6.1 (`lem: abstract fp`): `abstract_fixed_point`,
  `abstract_fixed_point_lip`.
* `arXiv:2412.17733v1`, Section 6.1, Theorem 6.2 (`thm: quant`, Steps 1–5): `HilbertScale`,
  `taylor_expansion_Phib`, `exists_quantLinEquiv`, `quantLinInv`,
  `inner_quantLinDeriv_mu2_eq_zero`, `quant_fixedPoint_solves_Phib`. (Step 6 fixed-point estimates
  and main bifurcation theorems are formalized in `QuantitativeBifurcation`.)

## Formalization Notes

* In Hypothesis `(viii)` (`hypo: miracle`) of `thm: quant`, the second bullet is repaired from
  `T_ε ν^ε = μ₁^ε` (which forces `⟪D²_{φω} Φ_ε(0, ω_ε) ν^ε, μ₁^ε⟫ = 0` and contradicts uniform
  transversality `(iv)`, see `ErrataCounterexamples.thmQuant_hyp_viii_inconsistent`) to
  `T_ε ν^ε = (σ * τ_ε) • μ₂^ε` aligned with `T_ε μ₁^ε = (σ * τ_ε) • μ₂^ε` and skew-symmetry of
  `T_ε` on `(μ₁^ε, μ₂^ε)`, matching `T_ε = ∂_x` in the dimer FPUT application.
* For general operators satisfying only `(i)`–`(viii)` without subcritical nonlinear structure,
  the amplitude threshold `a_⋆(r) > 0` depends on `r` (matching
  `ErrataQuantitative.thmQuant_no_uniform_amplitude_bound`), whereas base existence at `r = ρ`,
  per-regularity lifting, and uniform-in-`r` semilinear bootstrapping are proved in
  `QuantitativeBifurcation`.
-/

public section

noncomputable section

open Filter FixedPoint MeasureTheory Real Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2412_17733

/-! ### Abstract quantitative contraction lemma -/

section AbstractFixedPoint

universe u

variable {X : ℝ → Type u} [∀ ε, NormedAddCommGroup (X ε)] [∀ ε, CompleteSpace (X ε)]

/-- Uniform-in-`ε` quantitative contraction existence, uniqueness, and linear amplitude bound for
families of maps `F ε : X ε → ℝ → X ε` (`0 < ε < ε₀`). -/
theorem abstract_fixed_point {F : (ε : ℝ) → X ε → ℝ → X ε} {ε₀ C₀ a₀ b₀ : ℝ}
    (hC₀ : 0 < C₀) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hMap : ∀ ε, 0 < ε → ε < ε₀ → ∀ (x : X ε) (a : ℝ),
      ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F ε x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ ε, 0 < ε → ε < ε₀ → ∀ (x x' : X ε) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
        ‖F ε x a - F ε x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖) :
    ∃ a₁ > 0, ∃ r₁ > 0, a₁ ≤ a₀ ∧ r₁ ≤ b₀ ∧
      (∀ ε, 0 < ε → ε < ε₀ → ∀ a : ℝ, |a| ≤ a₁ →
        ∃! x : X ε, x = F ε x a ∧ ‖x‖ ≤ r₁) ∧
      (∀ ε, 0 < ε → ε < ε₀ → ∀ (a : ℝ) (x : X ε),
        |a| ≤ a₁ → x = F ε x a → ‖x‖ ≤ r₁ → ‖x‖ ≤ 4 * C₀ * |a|) := by
  have hMap' : ∀ ε ∈ Ioo 0 ε₀, ∀ (x : X ε) (a : ℝ),
      ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F ε x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2) :=
    fun ε hε ↦ hMap ε hε.1 hε.2
  have hLip' : ∀ ε ∈ Ioo 0 ε₀, ∀ (x x' : X ε) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
        ‖F ε x a - F ε x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖ :=
    fun ε hε ↦ hLip ε hε.1 hε.2
  refine ⟨parametricContractionParamBound C₀ a₀ b₀,
    parametricContractionParamBound_pos hC₀ ha₀ hb₀,
    parametricContractionRadius C₀ b₀,
    parametricContractionRadius_pos hC₀ hb₀,
    parametricContractionParamBound_le C₀ a₀ b₀,
    parametricContractionRadius_le C₀ b₀, ?_, ?_⟩
  · intro ε hε0 hε1 a ha
    obtain ⟨x, ⟨hx_norm, hx_fix⟩, hx_uniq⟩ :=
      parametricContraction_existsUnique_fixedPoint_at (ι := Ioo 0 ε₀) (X := fun i ↦ X i.1)
        (F := fun i ↦ F i.1) hC₀ hb₀ (fun i ↦ hMap' i.1 i.2) (fun i ↦ hLip' i.1 i.2)
        ⟨ε, hε0, hε1⟩ ha
    exact ⟨x, ⟨hx_fix.symm, hx_norm⟩, fun y ⟨hy_fix, hy_norm⟩ ↦ hx_uniq y ⟨hy_norm, hy_fix.symm⟩⟩
  · intro ε hε0 hε1 a x ha hx_fix hx_norm
    exact parametricContraction_norm_fixedPt_le (ι := Ioo 0 ε₀) (X := fun i ↦ X i.1)
      (F := fun i ↦ F i.1) hC₀ (fun i ↦ hMap' i.1 i.2) (i := ⟨ε, hε0, hε1⟩) ha hx_norm hx_fix.symm

/-- Full uniform-in-`ε` quantitative contraction fixed-point theorem with parameter-Lipschitz
stability `‖x - x'‖ ≤ L₁ * |a - a'|` (`0 < ε < ε₀`). -/
theorem abstract_fixed_point_lip {F : (ε : ℝ) → X ε → ℝ → X ε} {ε₀ C₀ a₀ b₀ L₀ : ℝ}
    (hC₀ : 0 < C₀) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hL₀ : 0 < L₀)
    (hMap : ∀ ε, 0 < ε → ε < ε₀ → ∀ (x : X ε) (a : ℝ),
      ‖x‖ ≤ b₀ → |a| ≤ a₀ → ‖F ε x a‖ ≤ C₀ * (|a| + ‖x‖ ^ 2))
    (hLip : ∀ ε, 0 < ε → ε < ε₀ → ∀ (x x' : X ε) (a : ℝ),
      ‖x‖ ≤ b₀ → ‖x'‖ ≤ b₀ → |a| ≤ a₀ →
        ‖F ε x a - F ε x' a‖ ≤ C₀ * (‖x‖ + ‖x'‖ + |a|) * ‖x - x'‖)
    (hLipA : ∀ ε, 0 < ε → ε < ε₀ → ∀ (x : X ε) (a a' : ℝ),
      ‖x‖ ≤ b₀ → |a| ≤ a₀ → |a'| ≤ a₀ → ‖F ε x a - F ε x a'‖ ≤ L₀ * |a - a'|) :
    ∃ a₁ > 0, ∃ r₁ > 0, ∃ L₁ > 0, a₁ ≤ a₀ ∧ r₁ ≤ b₀ ∧
      (∀ ε, 0 < ε → ε < ε₀ → ∀ a : ℝ, |a| ≤ a₁ →
        ∃! x : X ε, x = F ε x a ∧ ‖x‖ ≤ r₁) ∧
      (∀ ε, 0 < ε → ε < ε₀ → ∀ (a : ℝ) (x : X ε),
        |a| ≤ a₁ → x = F ε x a → ‖x‖ ≤ r₁ → ‖x‖ ≤ 4 * C₀ * |a|) ∧
      (∀ ε, 0 < ε → ε < ε₀ → ∀ (a a' : ℝ) (x x' : X ε),
        |a| ≤ a₁ → |a'| ≤ a₁ → x = F ε x a → ‖x‖ ≤ r₁ → x' = F ε x' a' → ‖x'‖ ≤ r₁ →
          ‖x - x'‖ ≤ L₁ * |a - a'|) := by
  obtain ⟨a₁, ha₁, r₁, hr₁, L₁, hL₁, ha₁_le, hr₁_le, hfp, hamp, hlip⟩ :=
    parametricContraction_existsUnique_fixedPoint_on_lip (s := Ioo 0 ε₀) hC₀ ha₀ hb₀ hL₀
      (fun ε hε ↦ hMap ε hε.1 hε.2) (fun ε hε ↦ hLip ε hε.1 hε.2) (fun ε hε ↦ hLipA ε hε.1 hε.2)
  refine ⟨a₁, ha₁, r₁, hr₁, L₁, hL₁, ha₁_le, hr₁_le, ?_, ?_, ?_⟩
  · intro ε hε0 hε1 a ha
    obtain ⟨x, ⟨hx_norm, hx_fix⟩, hx_uniq⟩ := hfp ε ⟨hε0, hε1⟩ a ha
    exact ⟨x, ⟨hx_fix.symm, hx_norm⟩, fun y ⟨hy_fix, hy_norm⟩ ↦ hx_uniq y ⟨hy_norm, hy_fix.symm⟩⟩
  · intro ε hε0 hε1 a x ha hx_fix hx_norm
    exact hamp ε ⟨hε0, hε1⟩ a x ha hx_norm hx_fix.symm
  · intro ε hε0 hε1 a a' x x' ha ha' hx_fix hx_norm hx'_fix hx'_norm
    exact hlip ε ⟨hε0, hε1⟩ a a' x x' ha ha' hx_norm hx_fix.symm hx'_norm hx'_fix.symm

end AbstractFixedPoint

/-! ### Hilbert scales and Lyapunov–Schmidt operators -/

section HilbertScaleAndOperators

universe u

/-- A decreasing scale of normed spaces `{X r}_{r ∈ ℝ}` equipped with coherent injective continuous
linear embeddings `incl hrt : X t →L[ℝ] X r` whenever `r ≤ t`. -/
structure HilbertScale (X : ℝ → Type u) [∀ r, NormedAddCommGroup (X r)]
    [∀ r, NormedSpace ℝ (X r)] where
  /-- Continuous linear embedding `X t →L[ℝ] X r` for `r ≤ t`. -/
  incl : ∀ {r t : ℝ}, r ≤ t → (X t →L[ℝ] X r)
  /-- Self-embedding is the identity map. -/
  incl_refl : ∀ r : ℝ, incl (le_rfl : r ≤ r) = ContinuousLinearMap.id ℝ (X r)
  /-- Embeddings compose coherently across `r ≤ s ≤ t`. -/
  incl_comp : ∀ {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t),
    (incl hrs).comp (incl hst) = incl (hrs.trans hst)
  /-- Every embedding in the scale is injective. -/
  incl_injective : ∀ {r t : ℝ} (hrt : r ≤ t), Function.Injective (incl hrt)

/-- Applying `HilbertScale.incl` at `le_rfl` returns the input vector unchanged. -/
@[simp]
theorem HilbertScale.incl_refl_apply {X : ℝ → Type u} [∀ r, NormedAddCommGroup (X r)]
    [∀ r, NormedSpace ℝ (X r)] (S : HilbertScale X) (r : ℝ) (x : X r) :
    S.incl (le_rfl : r ≤ r) x = x := by
  rw [S.incl_refl]; rfl

/-- Pointwise composition identity for `HilbertScale.incl`. -/
@[simp]
theorem HilbertScale.incl_comp_apply {X : ℝ → Type u} [∀ r, NormedAddCommGroup (X r)]
    [∀ r, NormedSpace ℝ (X r)] (S : HilbertScale X) {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t)
    (x : X t) :
    S.incl hrs (S.incl hst x) = S.incl (hrs.trans hst) x := by
  rw [← ContinuousLinearMap.comp_apply, S.incl_comp]

/-- Linearized spatial operator `D_φ Φ_ε(0, ω) : E →L[ℝ] F` at the trivial branch `φ = 0`. -/
def quantLinOp {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : ℝ → E → ℝ → F) (ε ω : ℝ) : E →L[ℝ] F :=
  fderiv ℝ (fun φ ↦ Φ ε φ ω) 0

/-- Definitional unfolding of `quantLinOp`. -/
theorem quantLinOp_def {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : ℝ → E → ℝ → F) (ε ω : ℝ) :
    quantLinOp Φ ε ω = fderiv ℝ (fun φ ↦ Φ ε φ ω) 0 := by
  rfl

/-- Mixed derivative `D²_{φω} Φ_ε(0, ω) : E →L[ℝ] F` along the trivial branch `φ = 0`. -/
def quantLinDeriv {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : ℝ → E → ℝ → F) (ε ω : ℝ) : E →L[ℝ] F :=
  deriv (fun ω' ↦ quantLinOp Φ ε ω') ω

/-- Definitional unfolding of `quantLinDeriv`. -/
theorem quantLinDeriv_def {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : ℝ → E → ℝ → F) (ε ω : ℝ) :
    quantLinDeriv Φ ε ω = deriv (fun ω' ↦ quantLinOp Φ ε ω') ω := by
  rfl

/-- Second spatial Fréchet derivative `D²_{φφ} Φ_ε(φ, ω) : E →L[ℝ] E →L[ℝ] F`. -/
def quantHessian {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : ℝ → E → ℝ → F) (ε : ℝ) (φ : E) (ω : ℝ) :
    E →L[ℝ] E →L[ℝ] F :=
  fderiv ℝ (fun ψ ↦ fderiv ℝ (fun χ ↦ Φ ε χ ω) ψ) φ

/-- Definitional unfolding of `quantHessian`. -/
theorem quantHessian_def {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : ℝ → E → ℝ → F) (ε : ℝ) (φ : E) (ω : ℝ) :
    quantHessian Φ ε φ ω = fderiv ℝ (fun ψ ↦ fderiv ℝ (fun χ ↦ Φ ε χ ω) ψ) φ := by
  rfl

/-- Finite-rank cokernel projection `Π(η) = ⟪η, μ₁⟫ μ₁ + ⟪η, μ₂⟫ μ₂` on an inner product space. -/
def quantProjPi {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (μ₁ μ₂ : F) :
    F →L[ℝ] F :=
  (InnerProductSpace.toDualMap ℝ F μ₁).smulRight μ₁ +
    (InnerProductSpace.toDualMap ℝ F μ₂).smulRight μ₂

/-- Definitional unfolding of `quantProjPi`. -/
theorem quantProjPi_def {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (μ₁ μ₂ : F) :
    quantProjPi μ₁ μ₂ =
      (InnerProductSpace.toDualMap ℝ F μ₁).smulRight μ₁ +
        (InnerProductSpace.toDualMap ℝ F μ₂).smulRight μ₂ := by
  rfl

/-- Pointwise formula for `quantProjPi`. -/
@[simp]
theorem quantProjPi_apply {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ₁ μ₂ η : F) :
    quantProjPi μ₁ μ₂ η = inner ℝ η μ₁ • μ₁ + inner ℝ η μ₂ • μ₂ := by
  simp [quantProjPi, real_inner_comm]

/-- Self-adjointness of `quantProjPi` with respect to the real inner product. -/
theorem inner_quantProjPi_left {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ₁ μ₂ η ζ : F) :
    inner ℝ (quantProjPi μ₁ μ₂ η) ζ = inner ℝ η (quantProjPi μ₁ μ₂ ζ) := by
  simp only [quantProjPi_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm μ₁ ζ, real_inner_comm μ₂ ζ]
  ring

/-- Complement subspace `{ψ ∈ E : ⟪ι ψ, v₁⟫ = 0 ∧ ⟪ι ψ, v₂⟫ = 0}` orthogonal to two reference
vectors in `F` via a continuous embedding `ι : E →L[ℝ] F`. -/
def quantXInfty {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ι : E →L[ℝ] F) (v₁ v₂ : F) :
    Submodule ℝ E :=
  LinearMap.ker ((InnerProductSpace.toDualMap ℝ F v₁).comp ι).toLinearMap ⊓
    LinearMap.ker ((InnerProductSpace.toDualMap ℝ F v₂).comp ι).toLinearMap

/-- Definitional unfolding of `quantXInfty`. -/
theorem quantXInfty_def {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ι : E →L[ℝ] F) (v₁ v₂ : F) :
    quantXInfty ι v₁ v₂ =
      LinearMap.ker ((InnerProductSpace.toDualMap ℝ F v₁).comp ι).toLinearMap ⊓
        LinearMap.ker ((InnerProductSpace.toDualMap ℝ F v₂).comp ι).toLinearMap := by
  rfl

/-- Membership characterization for `quantXInfty`. -/
@[simp]
theorem mem_quantXInfty {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ι : E →L[ℝ] F) (v₁ v₂ : F) (ψ : E) :
    ψ ∈ quantXInfty ι v₁ v₂ ↔ inner ℝ (ι ψ) v₁ = 0 ∧ inner ℝ (ι ψ) v₂ = 0 := by
  simp [quantXInfty, real_inner_comm]

/-- Cokernel complement subspace `{η ∈ F : ⟪η, μ₁⟫ = 0 ∧ ⟪η, μ₂⟫ = 0}` in `F`. -/
def quantYInfty {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (μ₁ μ₂ : F) :
    Submodule ℝ F :=
  quantXInfty (ContinuousLinearMap.id ℝ F) μ₁ μ₂

/-- Definitional unfolding of `quantYInfty`. -/
theorem quantYInfty_def {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (μ₁ μ₂ : F) :
    quantYInfty μ₁ μ₂ = quantXInfty (ContinuousLinearMap.id ℝ F) μ₁ μ₂ := by
  rfl

/-- Membership characterization for `quantYInfty`. -/
@[simp]
theorem mem_quantYInfty {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ₁ μ₂ η : F) :
    η ∈ quantYInfty μ₁ μ₂ ↔ inner ℝ η μ₁ = 0 ∧ inner ℝ η μ₂ = 0 := by
  simp [quantYInfty]

private theorem isClosed_quantXInfty {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ι : E →L[ℝ] F) (v₁ v₂ : F) :
    IsClosed (quantXInfty ι v₁ v₂ : Set E) := by
  have h1 : IsClosed (LinearMap.ker ((InnerProductSpace.toDualMap ℝ F v₁).comp ι).toLinearMap :
      Set E) := isClosed_eq (((InnerProductSpace.toDualMap ℝ F v₁).comp ι).continuous)
    continuous_const
  have h2 : IsClosed (LinearMap.ker ((InnerProductSpace.toDualMap ℝ F v₂).comp ι).toLinearMap :
      Set E) := isClosed_eq (((InnerProductSpace.toDualMap ℝ F v₂).comp ι).continuous)
    continuous_const
  exact h1.inter h2

/-- Subtracting `quantProjPi μ₁ μ₂ η` lands in `quantYInfty μ₁ μ₂` whenever `μ₁, μ₂` are
orthonormal (allowing `μ₂ = 0`). -/
theorem sub_quantProjPi_mem_quantYInfty {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ₁ μ₂ : F} (hμ₁ : ‖μ₁‖ = 1) (hortho : inner ℝ μ₁ μ₂ = 0)
    (hμ₂ : μ₂ = 0 ∨ ‖μ₂‖ = 1) (η : F) :
    η - quantProjPi μ₁ μ₂ η ∈ quantYInfty μ₁ μ₂ := by
  have h11 : inner ℝ μ₁ μ₁ = 1 := by rw [real_inner_self_eq_norm_sq, hμ₁, one_pow]
  have h21 : inner ℝ μ₂ μ₁ = 0 := by rwa [real_inner_comm]
  rw [mem_quantYInfty]
  constructor
  · simp only [quantProjPi_apply, inner_sub_left, inner_add_left, real_inner_smul_left, h11, h21,
      mul_one, mul_zero, add_zero, sub_self]
  · rcases hμ₂ with rfl | h2
    · simp
    · have h22 : inner ℝ μ₂ μ₂ = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
      simp only [quantProjPi_apply, inner_sub_left, inner_add_left, real_inner_smul_left, hortho,
        h22, mul_zero, mul_one, zero_add, sub_self]

/-- Continuous linear projection `I - Π : F →L[ℝ] quantYInfty μ₁ μ₂` onto the cokernel
complement. -/
def quantProjYCompl {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ₁ μ₂ : F}
    (hμ₁ : ‖μ₁‖ = 1) (hortho : inner ℝ μ₁ μ₂ = 0) (hμ₂ : μ₂ = 0 ∨ ‖μ₂‖ = 1) :
    F →L[ℝ] quantYInfty μ₁ μ₂ :=
  (ContinuousLinearMap.id ℝ F - quantProjPi μ₁ μ₂).codRestrict (quantYInfty μ₁ μ₂)
    (sub_quantProjPi_mem_quantYInfty hμ₁ hortho hμ₂)

/-- Definitional unfolding of `quantProjYCompl`. -/
theorem quantProjYCompl_def {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ₁ μ₂ : F} (hμ₁ : ‖μ₁‖ = 1) (hortho : inner ℝ μ₁ μ₂ = 0) (hμ₂ : μ₂ = 0 ∨ ‖μ₂‖ = 1) :
    quantProjYCompl hμ₁ hortho hμ₂ =
      (ContinuousLinearMap.id ℝ F - quantProjPi μ₁ μ₂).codRestrict (quantYInfty μ₁ μ₂)
        (sub_quantProjPi_mem_quantYInfty hμ₁ hortho hμ₂) := by
  rfl

/-- Coercion formula for `quantProjYCompl`. -/
@[simp]
theorem coe_quantProjYCompl_apply {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ₁ μ₂ : F} (hμ₁ : ‖μ₁‖ = 1) (hortho : inner ℝ μ₁ μ₂ = 0) (hμ₂ : μ₂ = 0 ∨ ‖μ₂‖ = 1)
    (η : F) :
    (quantProjYCompl hμ₁ hortho hμ₂ η : F) = η - quantProjPi μ₁ μ₂ η := by
  rfl

private theorem norm_sub_quantProjPi_le {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ₁ μ₂ : F} (hμ₁ : ‖μ₁‖ = 1) (hortho : inner ℝ μ₁ μ₂ = 0)
    (hμ₂ : μ₂ = 0 ∨ ‖μ₂‖ = 1) (η : F) :
    ‖η - quantProjPi μ₁ μ₂ η‖ ≤ ‖η‖ := by
  have hmem := sub_quantProjPi_mem_quantYInfty hμ₁ hortho hμ₂ η
  rw [mem_quantYInfty] at hmem
  have hperp : inner ℝ (η - quantProjPi μ₁ μ₂ η) (quantProjPi μ₁ μ₂ η) = 0 := by
    nth_rw 2 [quantProjPi_apply]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hmem.1, hmem.2]
    ring
  have hdecomp : η = (η - quantProjPi μ₁ μ₂ η) + quantProjPi μ₁ μ₂ η := (sub_add_cancel _ _).symm
  have hsq : ‖η‖ ^ 2 = ‖η - quantProjPi μ₁ μ₂ η‖ ^ 2 + ‖quantProjPi μ₁ μ₂ η‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, hperp, mul_zero, add_zero]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  linarith [sq_nonneg ‖quantProjPi μ₁ μ₂ η‖]

/-- Scalar transversality functional `P_ε(η) = ⟪ι_cod η, μ₁⟫ / ⟪L' ν, μ₁⟫`. -/
def quantLinearProjP {F F₀ : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] (ι_cod : F →L[ℝ] F₀) (denom : ℝ) (μ₁ : F₀)
    (η : F) : ℝ :=
  inner ℝ (ι_cod η) μ₁ / denom

/-- Definitional unfolding of `quantLinearProjP`. -/
theorem quantLinearProjP_def {F F₀ : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] (ι_cod : F →L[ℝ] F₀) (denom : ℝ) (μ₁ : F₀) :
    quantLinearProjP ι_cod denom μ₁ = fun η ↦ inner ℝ (ι_cod η) μ₁ / denom := by
  rfl

/-- Pointwise formula for `quantLinearProjP`. -/
@[simp]
theorem quantLinearProjP_apply {F F₀ : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] (ι_cod : F →L[ℝ] F₀) (denom : ℝ) (μ₁ : F₀)
    (η : F) :
    quantLinearProjP ι_cod denom μ₁ η = inner ℝ (ι_cod η) μ₁ / denom := by
  rfl

/-- Nonlinear integral Taylor remainder `R_ε(ψ, ξ, a)` at a general domain-codomain pair `(E, F)`
given the mixed derivative family `Ã(ω)` and second spatial derivative family `B(φ, ω)`. -/
def quantRemainderR {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    (ω₀ : ℝ) (ν : E) (ψ : E) (ξ a : ℝ) : F :=
  -(ξ • A ω₀ ψ) -
    a • (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      t • B ((s * t * a) • (ν + ψ)) (ω₀ + ξ) (ν + ψ) (ν + ψ)) -
    ξ • (∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ) (ν + ψ) - A ω₀ (ν + ψ)))

/-- Definitional unfolding of `quantRemainderR`. -/
theorem quantRemainderR_def {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    (ω₀ : ℝ) (ν : E) (ψ : E) (ξ a : ℝ) :
    quantRemainderR A B ω₀ ν ψ ξ a =
      -(ξ • A ω₀ ψ) -
        a • (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          t • B ((s * t * a) • (ν + ψ)) (ω₀ + ξ) (ν + ψ) (ν + ψ)) -
        ξ • (∫ t in (0 : ℝ)..1, (A (ω₀ + t * ξ) (ν + ψ) - A ω₀ (ν + ψ))) := by
  rfl

end HilbertScaleAndOperators

/-! ### Taylor expansion, Fredholm bijection, and symmetry cancellation -/

section LyapunovSchmidtSteps

universe u

/-- Integral Taylor expansion of `Φ ε (a • (ν + ψ)) (ω₀ + ξ)` around `(0, ω₀)` when `Φ ε 0 ω = 0`
and `ν ∈ ker (D_φ Φ_ε(0, ω₀))`. -/
theorem taylor_expansion_Phib {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Φ : ℝ → E → ℝ → F) (ε ω₀ : ℝ) (ν ψ : E) (ξ a : ℝ)
    (h_triv : ∀ ω : ℝ, Φ ε 0 ω = 0)
    (hd1 : ∀ (φ : E) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ Φ ε χ ω) φ)
    (hd2 : ∀ (φ : E) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ fderiv ℝ (fun ζ ↦ Φ ε ζ ω) χ) φ)
    (hc2 : Continuous (fun p : E × ℝ ↦ quantHessian Φ ε p.1 p.2))
    (hdω : ∀ ω : ℝ, DifferentiableAt ℝ (fun ω' ↦ quantLinOp Φ ε ω') ω)
    (hcω : Continuous (fun ω : ℝ ↦ quantLinDeriv Φ ε ω))
    (hν_ker : quantLinOp Φ ε ω₀ ν = 0) :
    Φ ε (a • (ν + ψ)) (ω₀ + ξ) =
      a • quantLinOp Φ ε ω₀ ψ + (a * ξ) • quantLinDeriv Φ ε ω₀ ν -
        a • quantRemainderR (quantLinDeriv Φ ε) (quantHessian Φ ε) ω₀ ν ψ ξ a := by
  set u : E := ν + ψ
  set φ : E := a • u
  set ω : ℝ := ω₀ + ξ
  set df : E → (E →L[ℝ] F) := fun χ ↦ fderiv ℝ (fun ζ ↦ Φ ε ζ ω) χ
  have hdf_cont : Continuous df := continuous_iff_continuousAt.mpr fun χ ↦ (hd2 χ ω).continuousAt
  have h1_deriv : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ Φ ε (τ • φ) ω) (df (t • φ) φ) t := by
    intro t
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ • φ) φ t := by
      simpa using (hasDerivAt_id t).smul_const φ
    simpa [df, Function.comp_def] using (hd1 (t • φ) ω).hasFDerivAt.comp_hasDerivAt t hlin
  have h1_int : IntervalIntegrable (fun t : ℝ ↦ df (t • φ) φ) volume 0 1 := by
    have hc : Continuous (fun t : ℝ ↦ df (t • φ) φ) :=
      ContinuousLinearMap.apply ℝ F φ |>.continuous.comp
        (hdf_cont.comp (continuous_id.smul continuous_const))
    exact hc.intervalIntegrable 0 1
  have hΦ_eq : Φ ε φ ω = ∫ t in (0 : ℝ)..1, df (t • φ) φ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ h1_deriv t) h1_int
    simpa [h_triv ω] using hftc.symm
  have h2_eq : ∀ t : ℝ, df (t • φ) φ = df 0 φ +
      ∫ s in (0 : ℝ)..1, t • quantHessian Φ ε ((s * t) • φ) ω φ φ := by
    intro t
    have hs_deriv : ∀ s : ℝ, HasDerivAt (fun σ : ℝ ↦ df ((σ * t) • φ) φ)
        (t • quantHessian Φ ε ((s * t) • φ) ω φ φ) s := by
      intro s
      have hlin : HasDerivAt (fun σ : ℝ ↦ (σ * t) • φ) (t • φ) s := by
        simpa [mul_smul] using ((hasDerivAt_id s).mul_const t).smul_const φ
      have hdf_s : HasDerivAt (fun σ : ℝ ↦ df ((σ * t) • φ))
          (quantHessian Φ ε ((s * t) • φ) ω (t • φ)) s := by
        simpa [df, quantHessian_def, Function.comp_def] using
          (hd2 ((s * t) • φ) ω).hasFDerivAt.comp_hasDerivAt s hlin
      have happ := (ContinuousLinearMap.apply ℝ F φ).hasFDerivAt.comp_hasDerivAt s hdf_s
      simpa [Function.comp_def, map_smul] using happ
    have hs_cont : Continuous (fun s : ℝ ↦ t • quantHessian Φ ε ((s * t) • φ) ω φ φ) := by
      have hcB : Continuous (fun s : ℝ ↦ quantHessian Φ ε ((s * t) • φ) ω) :=
        hc2.comp (((continuous_id.mul continuous_const).smul continuous_const).prodMk
          continuous_const)
      have hcB1 : Continuous (fun s : ℝ ↦ quantHessian Φ ε ((s * t) • φ) ω φ) :=
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] F) φ).continuous.comp hcB
      exact continuous_const.smul ((ContinuousLinearMap.apply ℝ F φ).continuous.comp hcB1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hs_deriv s) (hs_cont.intervalIntegrable 0 1)
    simp only [one_mul, zero_mul, zero_smul] at hftc
    rw [hftc]; abel
  have h2_inner_cont : Continuous (fun t : ℝ ↦
      ∫ s in (0 : ℝ)..1, t • quantHessian Φ ε ((s * t) • φ) ω φ φ) := by
    have hdiff : ∀ t : ℝ, ∫ s in (0 : ℝ)..1, t • quantHessian Φ ε ((s * t) • φ) ω φ φ =
        df (t • φ) φ - df 0 φ := fun t ↦ eq_sub_of_add_eq' (h2_eq t).symm
    simp_rw [hdiff]
    exact (ContinuousLinearMap.apply ℝ F φ |>.continuous.comp
      (hdf_cont.comp (continuous_id.smul continuous_const))).sub continuous_const
  have hΦ_taylor : Φ ε φ ω = quantLinOp Φ ε ω φ +
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, t • quantHessian Φ ε ((s * t) • φ) ω φ φ := by
    rw [hΦ_eq]
    simp_rw [h2_eq]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (h2_inner_cont.intervalIntegrable 0 1)]
    simp [df, quantLinOp_def]
  have hω_deriv : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ quantLinOp Φ ε (ω₀ + τ * ξ) u)
      (ξ • quantLinDeriv Φ ε (ω₀ + t * ξ) u) t := by
    intro t
    have hlin : HasDerivAt (fun τ : ℝ ↦ ω₀ + τ * ξ) ξ t := by
      simpa using ((hasDerivAt_id t).mul_const ξ).const_add ω₀
    have hdL : HasDerivAt (fun τ : ℝ ↦ quantLinOp Φ ε (ω₀ + τ * ξ))
        (ξ • quantLinDeriv Φ ε (ω₀ + t * ξ)) t := by
      simpa [quantLinDeriv_def, Function.comp_def] using
        (hdω (ω₀ + t * ξ)).hasDerivAt.scomp t hlin
    simpa [Function.comp_def, map_smul] using
      (ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp_hasDerivAt t hdL
  have hω_cont : Continuous (fun t : ℝ ↦ quantLinDeriv Φ ε (ω₀ + t * ξ) u) :=
    (ContinuousLinearMap.apply ℝ F u).continuous.comp
      (hcω.comp (continuous_const.add (continuous_id.mul continuous_const)))
  have hL_ftc : quantLinOp Φ ε ω u = quantLinOp Φ ε ω₀ u + ξ • quantLinDeriv Φ ε ω₀ u +
      ξ • ∫ t in (0 : ℝ)..1, (quantLinDeriv Φ ε (ω₀ + t * ξ) u - quantLinDeriv Φ ε ω₀ u) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hω_deriv t) ((continuous_const.smul hω_cont).intervalIntegrable 0 1)
    simp only [one_mul, zero_mul, add_zero] at hftc
    have hsplit : (∫ t in (0 : ℝ)..1, ξ • quantLinDeriv Φ ε (ω₀ + t * ξ) u) =
        ξ • quantLinDeriv Φ ε ω₀ u +
          ξ • ∫ t in (0 : ℝ)..1, (quantLinDeriv Φ ε (ω₀ + t * ξ) u - quantLinDeriv Φ ε ω₀ u) := by
      rw [intervalIntegral.integral_smul,
        intervalIntegral.integral_sub (hω_cont.intervalIntegrable 0 1) intervalIntegrable_const]
      simp [smul_sub]
    have hsub : quantLinOp Φ ε ω u - quantLinOp Φ ε ω₀ u =
        ξ • quantLinDeriv Φ ε ω₀ u +
          ξ • ∫ t in (0 : ℝ)..1, (quantLinDeriv Φ ε (ω₀ + t * ξ) u - quantLinDeriv Φ ε ω₀ u) :=
      hftc.symm.trans hsplit
    rw [← add_sub_cancel (quantLinOp Φ ε ω₀ u) (quantLinOp Φ ε ω u), hsub, add_assoc]
  have hLin_u : quantLinOp Φ ε ω₀ u = quantLinOp Φ ε ω₀ ψ := by
    simp [u, map_add, hν_ker]
  have hB_scale : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      t • quantHessian Φ ε ((s * t) • φ) ω φ φ) =
      (a * a) • ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        t • quantHessian Φ ε ((s * t * a) • u) ω u u := by
    have hinner : ∀ t : ℝ, (∫ s in (0 : ℝ)..1, t • quantHessian Φ ε ((s * t) • φ) ω φ φ) =
        (a * a) • ∫ s in (0 : ℝ)..1, t • quantHessian Φ ε ((s * t * a) • u) ω u u := by
      intro t
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [φ, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul]
      congr 1
      ring
    simp_rw [hinner, intervalIntegral.integral_smul]
  rw [hΦ_taylor, show quantLinOp Φ ε ω φ = a • quantLinOp Φ ε ω u by simp [φ, map_smul],
    hL_ftc, hLin_u, hB_scale, quantRemainderR_def]
  have hdu : quantLinDeriv Φ ε ω₀ u = quantLinDeriv Φ ε ω₀ ν + quantLinDeriv Φ ε ω₀ ψ := by
    simp [u, map_add]
  have hIntA :
      (∫ t in (0 : ℝ)..1, (quantLinDeriv Φ ε (ω₀ + t * ξ) u - quantLinDeriv Φ ε ω₀ u)) =
      ∫ t in (0 : ℝ)..1, (quantLinDeriv Φ ε (ω₀ + t * ξ) (ν + ψ) -
        quantLinDeriv Φ ε ω₀ (ν + ψ)) := rfl
  have hIntB :
      (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, t • quantHessian Φ ε ((s * t * a) • u) ω u u) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        t • quantHessian Φ ε ((s * t * a) • (ν + ψ)) (ω₀ + ξ) (ν + ψ) (ν + ψ) := rfl
  rw [hIntA, hIntB, hdu]
  simp only [smul_add, smul_sub, smul_neg, smul_smul]
  abel

private theorem exists_decomp_quantXInfty {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ι : E →L[ℝ] F) {ν₁ ν₂ : E}
    (hν₁ : ‖ι ν₁‖ = 1) (φ : E) :
    ∃ ν ∈ Submodule.span ℝ ({ν₁, ν₂} : Set E), φ - ν ∈ quantXInfty ι (ι ν₁) (ι ν₂) := by
  set w₂ : E := ν₂ - inner ℝ (ι ν₂) (ι ν₁) • ν₁
  have hw₂_mem : w₂ ∈ Submodule.span ℝ ({ν₁, ν₂} : Set E) :=
    sub_mem (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hw₂_ortho : inner ℝ (ι w₂) (ι ν₁) = 0 := by
    simp [w₂, inner_sub_left, real_inner_smul_left, hν₁]
  by_cases hw₂0 : ι w₂ = 0
  · refine ⟨inner ℝ (ι φ) (ι ν₁) • ν₁,
      Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), ?_⟩
    rw [mem_quantXInfty]
    have hι₂ : ι ν₂ = inner ℝ (ι ν₂) (ι ν₁) • ι ν₁ :=
      sub_eq_zero.1 (by simpa [w₂, map_sub, map_smul] using hw₂0)
    have h_orth1 : inner ℝ (ι (φ - inner ℝ (ι φ) (ι ν₁) • ν₁)) (ι ν₁) = 0 := by
      simp [inner_sub_left, real_inner_smul_left, hν₁]
    exact ⟨h_orth1, by rw [hι₂, real_inner_smul_right, h_orth1, mul_zero]⟩
  · have hnorm_pos : 0 < ‖ι w₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₂0)
    set c₁ : ℝ := inner ℝ (ι φ) (ι ν₁)
    set c₂ : ℝ := inner ℝ (ι φ) (ι w₂) / ‖ι w₂‖ ^ 2
    refine ⟨c₁ • ν₁ + c₂ • w₂,
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ hw₂_mem), ?_⟩
    rw [mem_quantXInfty]
    have h_orth1 : inner ℝ (ι (φ - (c₁ • ν₁ + c₂ • w₂))) (ι ν₁) = 0 := by
      simp [c₁, inner_sub_left, inner_add_left, real_inner_smul_left, hν₁, hw₂_ortho]
    have h_orthw : inner ℝ (ι (φ - (c₁ • ν₁ + c₂ • w₂))) (ι w₂) = 0 := by
      have h1w : inner ℝ (ι ν₁) (ι w₂) = 0 := by rw [real_inner_comm]; exact hw₂_ortho
      have hww : inner ℝ (ι w₂) (ι w₂) = ‖ι w₂‖ ^ 2 := real_inner_self_eq_norm_sq (ι w₂)
      simp only [map_sub, map_add, map_smul, inner_sub_left, inner_add_left,
        real_inner_smul_left, h1w, hww, mul_zero, zero_add]
      rw [div_mul_cancel₀ _ hnorm_pos.ne', sub_self]
    have hι₂ : ι ν₂ = ι w₂ + inner ℝ (ι ν₂) (ι ν₁) • ι ν₁ := by simp [w₂]
    exact ⟨h_orth1, by
      rw [hι₂, inner_add_right, real_inner_smul_right, h_orthw, h_orth1, mul_zero, add_zero]⟩

/-- Continuous linear equivalence `L|_{X_ε^∞} : X_ε^∞ ≃L[ℝ] Y_ε^∞` obtained from kernel/cokernel
spanning and uniform coercivity, together with the inverse bound `‖L⁻¹ η‖ ≤ C₀ * ‖η‖`. -/
theorem exists_quantLinEquiv {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (ι : E →L[ℝ] F) (L : E →L[ℝ] F) {ν₁ ν₂ : E} {μ₁ μ₂ : F}
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hν₁ : ‖ι ν₁‖ = 1)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ ({ν₁, ν₂} : Set E))
    (hcoker : LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap =
      Submodule.span ℝ ({μ₁, μ₂} : Set F))
    (hcoerc : ∀ ψ ∈ quantXInfty ι (ι ν₁) (ι ν₂), ‖ψ‖ ≤ C₀ * ‖L ψ‖) :
    ∃ e : quantXInfty ι (ι ν₁) (ι ν₂) ≃L[ℝ] quantYInfty μ₁ μ₂,
      (∀ ψ : quantXInfty ι (ι ν₁) (ι ν₂), (e ψ : F) = L ψ.1) ∧
      (∀ η : quantYInfty μ₁ μ₂, ‖(e.symm η : E)‖ ≤ C₀ * ‖(η : F)‖) := by
  let Xinf := quantXInfty ι (ι ν₁) (ι ν₂)
  let Yinf := quantYInfty μ₁ μ₂
  have : CompleteSpace Xinf := (isClosed_quantXInfty ι (ι ν₁) (ι ν₂)).completeSpace_coe
  have hrange_le : LinearMap.range L.toLinearMap ≤ Yinf := by
    rintro _ ⟨φ, rfl⟩
    have hμ₁_ker : ContinuousLinearMap.adjoint L μ₁ = 0 := by
      have : μ₁ ∈ LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap := by
        rw [hcoker]; exact Submodule.subset_span (by simp)
      exact this
    have hμ₂_ker : ContinuousLinearMap.adjoint L μ₂ = 0 := by
      have : μ₂ ∈ LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap := by
        rw [hcoker]; exact Submodule.subset_span (by simp)
      exact this
    rw [mem_quantYInfty]
    change inner ℝ (L φ) μ₁ = 0 ∧ inner ℝ (L φ) μ₂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right,
      hμ₁_ker, hμ₂_ker]
    simp
  let Lsub : Xinf →L[ℝ] F := L.comp Xinf.subtypeL
  have hrange_eq : LinearMap.range Lsub.toLinearMap = LinearMap.range L.toLinearMap := by
    apply le_antisymm
    · rintro _ ⟨ψ, rfl⟩; exact ⟨ψ.1, rfl⟩
    · rintro _ ⟨φ, rfl⟩
      obtain ⟨ν, hν_span, hψ_mem⟩ := exists_decomp_quantXInfty ι hν₁ φ
      have hLν : L ν = 0 := by
        have : ν ∈ LinearMap.ker L.toLinearMap := hker ▸ hν_span
        exact this
      refine ⟨⟨φ - ν, hψ_mem⟩, ?_⟩
      simp [Lsub, map_sub, hLν]
  have hanti : AntilipschitzWith (Real.toNNReal C₀) Lsub := by
    refine AddMonoidHomClass.antilipschitz_of_bound Lsub fun ψ ↦ ?_
    rw [Real.coe_toNNReal C₀ hC₀.le]
    exact hcoerc ψ.1 ψ.2
  have hclosed : IsClosed (LinearMap.range L.toLinearMap : Set F) := by
    rw [← hrange_eq]
    exact hanti.isClosed_range Lsub.uniformContinuous
  have : (LinearMap.range L.toLinearMap).HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_iff_isClosed.mpr hclosed
  have hortho_eq : (LinearMap.range L.toLinearMap)ᗮ = Submodule.span ℝ ({μ₁, μ₂} : Set F) := by
    rw [← hcoker]
    ext η
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h
      change ContinuousLinearMap.adjoint L η = 0
      apply inner_self_eq_zero (𝕜 := ℝ) |>.1
      have h0 := h (L (ContinuousLinearMap.adjoint L η)) ⟨_, rfl⟩
      rwa [← ContinuousLinearMap.adjoint_inner_right] at h0
    · rintro h _ ⟨φ, rfl⟩
      change inner ℝ (L φ) η = 0
      rw [← ContinuousLinearMap.adjoint_inner_right,
        show ContinuousLinearMap.adjoint L η = 0 from h, inner_zero_right]
  have hY_eq_ortho : Yinf = (Submodule.span ℝ ({μ₁, μ₂} : Set F))ᗮ := by
    ext η
    rw [mem_quantYInfty, Submodule.mem_orthogonal]
    constructor
    · rintro ⟨h1, h2⟩ u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx2
        · rw [real_inner_comm]; exact h1
        · rw [Set.mem_singleton_iff.mp hx2, real_inner_comm]; exact h2
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [real_inner_smul_left, hx, mul_zero]
    · intro h
      exact ⟨by rw [real_inner_comm]; exact h μ₁ (Submodule.subset_span (by simp)),
        by rw [real_inner_comm]; exact h μ₂ (Submodule.subset_span (by simp))⟩
  have hrange_Y : LinearMap.range Lsub.toLinearMap = Yinf := by
    rw [hrange_eq]
    have hsup := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hrange_le
    rw [hortho_eq, hY_eq_ortho, Submodule.inf_orthogonal_eq_bot, sup_bot_eq] at hsup
    rw [hY_eq_ortho]
    exact hsup
  let Lcod : Xinf →L[ℝ] Yinf := Lsub.codRestrict Yinf fun ψ ↦ by
    rw [← hrange_Y]; exact ⟨ψ, rfl⟩
  have hinj : Function.Injective Lcod := by
    intro ψ₁ ψ₂ h
    have hsub : L (ψ₁.1 - ψ₂.1) = 0 := by
      have hc : (Lcod ψ₁ : F) = (Lcod ψ₂ : F) := congrArg Subtype.val h
      simpa [Lcod, Lsub, map_sub] using sub_eq_zero.mpr hc
    have h0 : ‖ψ₁.1 - ψ₂.1‖ ≤ 0 := by
      have := hcoerc (ψ₁.1 - ψ₂.1) (sub_mem ψ₁.2 ψ₂.2)
      simpa [hsub] using this
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _))))
  have hsurj : Function.Surjective Lcod := by
    intro η
    have hmem : (η : F) ∈ LinearMap.range Lsub.toLinearMap := hrange_Y.symm ▸ η.2
    obtain ⟨ψ, hψ⟩ := hmem
    exact ⟨ψ, Subtype.ext hψ⟩
  let linEquiv : Xinf ≃ₗ[ℝ] Yinf := LinearEquiv.ofBijective Lcod.toLinearMap ⟨hinj, hsurj⟩
  have hbound_inv : ∀ η : Yinf, ‖linEquiv.symm η‖ ≤ C₀ * ‖η‖ := by
    intro η
    set ψ := linEquiv.symm η
    have hLψ : L ψ.1 = η.1 := congrArg Subtype.val (linEquiv.apply_symm_apply η)
    simpa [hLψ] using hcoerc ψ.1 ψ.2
  let invCLM : Yinf →L[ℝ] Xinf := linEquiv.symm.toLinearMap.mkContinuous C₀ hbound_inv
  let e : Xinf ≃L[ℝ] Yinf :=
    { linEquiv with
      continuous_toFun := Lcod.continuous
      continuous_invFun := invCLM.continuous }
  exact ⟨e, fun _ ↦ rfl, hbound_inv⟩

/-- Noncomputable bounded inverse `Y_ε^∞ →L[ℝ] X_ε^∞` chosen from `exists_quantLinEquiv`. -/
def quantLinInv {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (ι : E →L[ℝ] F) (L : E →L[ℝ] F) {ν₁ ν₂ : E} {μ₁ μ₂ : F}
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hν₁ : ‖ι ν₁‖ = 1)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ ({ν₁, ν₂} : Set E))
    (hcoker : LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap =
      Submodule.span ℝ ({μ₁, μ₂} : Set F))
    (hcoerc : ∀ ψ ∈ quantXInfty ι (ι ν₁) (ι ν₂), ‖ψ‖ ≤ C₀ * ‖L ψ‖) :
    quantYInfty μ₁ μ₂ →L[ℝ] quantXInfty ι (ι ν₁) (ι ν₂) :=
  (Classical.choose
    (exists_quantLinEquiv ι L hC₀ hν₁ hker hcoker hcoerc)).symm.toContinuousLinearMap

/-- Definitional unfolding of `quantLinInv`. -/
theorem quantLinInv_def {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (ι : E →L[ℝ] F) (L : E →L[ℝ] F) {ν₁ ν₂ : E} {μ₁ μ₂ : F}
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hν₁ : ‖ι ν₁‖ = 1)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ ({ν₁, ν₂} : Set E))
    (hcoker : LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap =
      Submodule.span ℝ ({μ₁, μ₂} : Set F))
    (hcoerc : ∀ ψ ∈ quantXInfty ι (ι ν₁) (ι ν₂), ‖ψ‖ ≤ C₀ * ‖L ψ‖) :
    quantLinInv ι L hC₀ hν₁ hker hcoker hcoerc =
      (Classical.choose
        (exists_quantLinEquiv ι L hC₀ hν₁ hker hcoker hcoerc)).symm.toContinuousLinearMap := by
  rfl

/-- Right-inverse identity `L (quantLinInv ... η) = η` on `quantYInfty`. -/
@[simp]
theorem apply_quantLinInv {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (ι : E →L[ℝ] F) (L : E →L[ℝ] F) {ν₁ ν₂ : E} {μ₁ μ₂ : F}
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hν₁ : ‖ι ν₁‖ = 1)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ ({ν₁, ν₂} : Set E))
    (hcoker : LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap =
      Submodule.span ℝ ({μ₁, μ₂} : Set F))
    (hcoerc : ∀ ψ ∈ quantXInfty ι (ι ν₁) (ι ν₂), ‖ψ‖ ≤ C₀ * ‖L ψ‖)
    (η : quantYInfty μ₁ μ₂) :
    L (quantLinInv ι L hC₀ hν₁ hker hcoker hcoerc η).1 = η.1 := by
  set spec := Classical.choose_spec (exists_quantLinEquiv ι L hC₀ hν₁ hker hcoker hcoerc)
  set e := Classical.choose (exists_quantLinEquiv ι L hC₀ hν₁ hker hcoker hcoerc)
  have h1 := spec.1 (e.symm η)
  rw [e.apply_symm_apply] at h1
  exact h1.symm

/-- Norm bound `‖quantLinInv ... η‖ ≤ C₀ * ‖η‖` on `quantYInfty`. -/
theorem norm_quantLinInv_le {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (ι : E →L[ℝ] F) (L : E →L[ℝ] F) {ν₁ ν₂ : E} {μ₁ μ₂ : F}
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hν₁ : ‖ι ν₁‖ = 1)
    (hker : LinearMap.ker L.toLinearMap = Submodule.span ℝ ({ν₁, ν₂} : Set E))
    (hcoker : LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap =
      Submodule.span ℝ ({μ₁, μ₂} : Set F))
    (hcoerc : ∀ ψ ∈ quantXInfty ι (ι ν₁) (ι ν₂), ‖ψ‖ ≤ C₀ * ‖L ψ‖)
    (η : quantYInfty μ₁ μ₂) :
    ‖quantLinInv ι L hC₀ hν₁ hker hcoker hcoerc η‖ ≤ C₀ * ‖η‖ :=
  (Classical.choose_spec (exists_quantLinEquiv ι L hC₀ hν₁ hker hcoker hcoerc)).2 η

/-- Secondary transversality orthogonality `⟪D²_{φω} Φ_ε(0, ω₀) ν, μ₂⟫ = 0` derived from the
repaired operator `T` satisfying `⟪Φ_ε(φ, ω), T φ⟫ = 0` and `T ν = (σ * τ) • μ₂`. -/
theorem inner_quantLinDeriv_mu2_eq_zero {E F W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : ℝ → E → ℝ → F) (ε ω₀ : ℝ) (ν : E) (μ₂ : F) (iW : E →L[ℝ] W) (T : W →ₗ[ℝ] F)
    {σ τ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ ≠ 0)
    (h_triv : ∀ ω : ℝ, Φ ε 0 ω = 0)
    (hd1 : ∀ ω : ℝ, DifferentiableAt ℝ (fun φ ↦ Φ ε φ ω) 0)
    (hdω : DifferentiableAt ℝ (fun ω' ↦ quantLinOp Φ ε ω') ω₀)
    (h_ortho : ∀ (φ : E) (ω : ℝ), inner ℝ (Φ ε φ ω) (T (iW φ)) = 0)
    (h_Tν : T (iW ν) = (σ * τ) • μ₂) :
    inner ℝ (quantLinDeriv Φ ε ω₀ ν) μ₂ = 0 := by
  have hστ : σ * τ ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hτ
  have h_lin_zero (ω : ℝ) : inner ℝ (quantLinOp Φ ε ω ν) μ₂ = 0 := by
    let g : ℝ → ℝ := fun t ↦ inner ℝ (Φ ε (t • ν) ω) μ₂
    have hg_zero : ∀ t : ℝ, g t = 0 := fun t ↦ by
      by_cases ht : t = 0
      · subst ht; simp [g, h_triv ω]
      · have h0 := h_ortho (t • ν) ω
        rw [map_smul, map_smul, h_Tν, smul_smul, real_inner_smul_right] at h0
        exact (mul_eq_zero.1 h0).resolve_left (mul_ne_zero ht hστ)
    have hline : HasDerivAt (fun t : ℝ ↦ t • ν) ν 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ν
    have hd_Φ : HasDerivAt (fun t : ℝ ↦ Φ ε (t • ν) ω) (quantLinOp Φ ε ω ν) 0 := by
      have hf0 : HasFDerivAt (fun φ ↦ Φ ε φ ω) (quantLinOp Φ ε ω) ((0 : ℝ) • ν) := by
        simpa [quantLinOp_def] using (hd1 ω).hasFDerivAt
      simpa [Function.comp_def] using hf0.comp_hasDerivAt 0 hline
    have hd_g : HasDerivAt g (inner ℝ (quantLinOp Φ ε ω ν) μ₂) 0 := by
      simpa [g, Function.comp_def, real_inner_comm] using
        (InnerProductSpace.toDualMap ℝ F μ₂).hasFDerivAt.comp_hasDerivAt 0 hd_Φ
    exact hd_g.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hg_zero))
  let h : ℝ → ℝ := fun ω ↦ inner ℝ (quantLinOp Φ ε ω ν) μ₂
  have hh_deriv : HasDerivAt h (inner ℝ (quantLinDeriv Φ ε ω₀ ν) μ₂) ω₀ := by
    simpa [h, quantLinDeriv_def, Function.comp_def, real_inner_comm] using
      ((InnerProductSpace.toDualMap ℝ F μ₂).comp
        (ContinuousLinearMap.apply ℝ F ν)).hasFDerivAt.comp_hasDerivAt ω₀ hdω.hasDerivAt
  exact hh_deriv.unique ((hasDerivAt_const ω₀ (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall h_lin_zero))

/-- Modified infinite-dimensional Lyapunov–Schmidt map `Ψ_ε(ψ, ξ, a)` on `quantXInfty`. -/
def quantMapPsi {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantYInfty μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantYInfty μ₁₀ μ₂₀)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    (ω₀ denom : ℝ) (ν : E) (ψ : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ a : ℝ) :
    quantXInfty ι_dom ν₁₀ ν₂₀ :=
  let r := quantRemainderR A B ω₀ ν ψ.1 ξ a
  Linv (projY (r - quantLinearProjP ι_cod denom μ₁₀ r • A ω₀ ν))

/-- Definitional unfolding of `quantMapPsi`. -/
theorem quantMapPsi_def {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantYInfty μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantYInfty μ₁₀ μ₂₀)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    (ω₀ denom : ℝ) (ν : E) (ψ : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ a : ℝ) :
    quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a =
      Linv (projY (quantRemainderR A B ω₀ ν ψ.1 ξ a -
        quantLinearProjP ι_cod denom μ₁₀ (quantRemainderR A B ω₀ ν ψ.1 ξ a) • A ω₀ ν)) := by
  rfl

/-- Modified scalar frequency Lyapunov–Schmidt map `Ξ_ε(ψ, ξ, a) = P_ε R_ε(Ψ_ε(ψ, ξ, a), ξ, a)`. -/
def quantMapXi {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantYInfty μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantYInfty μ₁₀ μ₂₀)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    (ω₀ denom : ℝ) (ν : E) (ψ : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ a : ℝ) : ℝ :=
  quantLinearProjP ι_cod denom μ₁₀
    (quantRemainderR A B ω₀ ν (quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a).1 ξ a)

/-- Definitional unfolding of `quantMapXi`. -/
theorem quantMapXi_def {E F F₀ : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]
    (ι_dom : E →L[ℝ] F₀) (ι_cod : F →L[ℝ] F₀) {ν₁₀ ν₂₀ μ₁₀ μ₂₀ : F₀}
    (Linv : quantYInfty μ₁₀ μ₂₀ →L[ℝ] quantXInfty ι_dom ν₁₀ ν₂₀)
    (projY : F →L[ℝ] quantYInfty μ₁₀ μ₂₀)
    (A : ℝ → (E →L[ℝ] F)) (B : E → ℝ → (E →L[ℝ] E →L[ℝ] F))
    (ω₀ denom : ℝ) (ν : E) (ψ : quantXInfty ι_dom ν₁₀ ν₂₀) (ξ a : ℝ) :
    quantMapXi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a =
      quantLinearProjP ι_cod denom μ₁₀
        (quantRemainderR A B ω₀ ν
          (quantMapPsi ι_dom ι_cod Linv projY A B ω₀ denom ν ψ ξ a).1 ξ a) := by
  rfl

/-- Any fixed point `(ψ, ξ)` of the modified Lyapunov–Schmidt system `(quantMapPsi, quantMapXi)`
solves the full nonlinear problem `Φ ε (a • (ν₁ + ψ)) (ω₀ + ξ) = 0`. -/
theorem quant_fixedPoint_solves_Phib {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (ι : E →L[ℝ] F) (Φ : ℝ → E → ℝ → F) (ε ω₀ : ℝ) {ν₁ ν₂ μ₁ μ₂ : E}
    (h_triv : ∀ ω : ℝ, Φ ε 0 ω = 0)
    (hd1 : ∀ (φ : E) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ Φ ε χ ω) φ)
    (hd2 : ∀ (φ : E) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ fderiv ℝ (fun ζ ↦ Φ ε ζ ω) χ) φ)
    (hc2 : Continuous (fun p : E × ℝ ↦ quantHessian Φ ε p.1 p.2))
    (hdω : ∀ ω : ℝ, DifferentiableAt ℝ (fun ω' ↦ quantLinOp Φ ε ω') ω)
    (hcω : Continuous (fun ω : ℝ ↦ quantLinDeriv Φ ε ω))
    (hker : LinearMap.ker (quantLinOp Φ ε ω₀).toLinearMap = Submodule.span ℝ ({ν₁, ν₂} : Set E))
    (hcoker : LinearMap.ker (ContinuousLinearMap.adjoint (quantLinOp Φ ε ω₀)).toLinearMap =
      Submodule.span ℝ ({ι μ₁, ι μ₂} : Set F))
    (hν₁_norm : ‖ι ν₁‖ = 1) (hμ₁_norm : ‖ι μ₁‖ = 1)
    (hμ_ortho : inner ℝ (ι μ₁) (ι μ₂) = 0) (hμ₂_norm : μ₂ = 0 ∨ ‖ι μ₂‖ = 1)
    (h_transv : inner ℝ (quantLinDeriv Φ ε ω₀ ν₁) (ι μ₁) ≠ 0)
    {Linv : quantYInfty (ι μ₁) (ι μ₂) →L[ℝ] quantXInfty ι (ι ν₁) (ι ν₂)}
    (hLinv : ∀ η : quantYInfty (ι μ₁) (ι μ₂), quantLinOp Φ ε ω₀ (Linv η).1 = η.1)
    (h_sym : μ₂ ≠ 0 →
      ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
        (iW : E →L[ℝ] W) (jW : W →L[ℝ] F) (T : W →ₗ[ℝ] F),
        jW.comp iW = ι ∧ Function.Injective jW ∧
        (∀ (φ : E) (ω : ℝ), inner ℝ (Φ ε φ ω) (T (iW φ)) = 0) ∧
        (∀ φ : E,
          inner ℝ (T (iW φ)) (ι μ₁) = -inner ℝ (ι φ) (T (iW μ₁)) ∧
          inner ℝ (T (iW φ)) (ι μ₂) = -inner ℝ (ι φ) (T (iW μ₂))) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ τ : ℝ, τ ≠ 0 ∧
          T (iW ν₁) = (σ * τ) • ι μ₂ ∧
          T (iW μ₁) = (σ * τ) • ι μ₂ ∧
          T (iW μ₂) = -(σ * τ) • ι μ₁)
    {ψ : quantXInfty ι (ι ν₁) (ι ν₂)} {ξ a : ℝ}
    (hψ_fix : ψ = quantMapPsi ι (ContinuousLinearMap.id ℝ F) Linv
      (quantProjYCompl hμ₁_norm hμ_ortho (hμ₂_norm.imp (fun h ↦ by simp [h]) id))
      (quantLinDeriv Φ ε) (quantHessian Φ ε) ω₀
      (inner ℝ (quantLinDeriv Φ ε ω₀ ν₁) (ι μ₁)) ν₁ ψ ξ a)
    (hξ_fix : ξ = quantMapXi ι (ContinuousLinearMap.id ℝ F) Linv
      (quantProjYCompl hμ₁_norm hμ_ortho (hμ₂_norm.imp (fun h ↦ by simp [h]) id))
      (quantLinDeriv Φ ε) (quantHessian Φ ε) ω₀
      (inner ℝ (quantLinDeriv Φ ε ω₀ ν₁) (ι μ₁)) ν₁ ψ ξ a) :
    Φ ε (a • (ν₁ + ψ.1)) (ω₀ + ξ) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [h_triv]
  set denom := inner ℝ (quantLinDeriv Φ ε ω₀ ν₁) (ι μ₁)
  set r := quantRemainderR (quantLinDeriv Φ ε) (quantHessian Φ ε) ω₀ ν₁ ψ.1 ξ a
  have hξ_pre : ξ = quantLinearProjP (ContinuousLinearMap.id ℝ F) denom (ι μ₁) r := by
    rw [quantMapXi_def, ← hψ_fix] at hξ_fix
    exact hξ_fix
  have hLψ : quantLinOp Φ ε ω₀ ψ.1 =
      (r - ξ • quantLinDeriv Φ ε ω₀ ν₁) -
        quantProjPi (ι μ₁) (ι μ₂) (r - ξ • quantLinDeriv Φ ε ω₀ ν₁) := by
    have h1 := congrArg (fun z : quantXInfty ι (ι ν₁) (ι ν₂) ↦ quantLinOp Φ ε ω₀ z.1) hψ_fix
    rw [quantMapPsi_def, hLinv, coe_quantProjYCompl_apply] at h1
    rwa [← hξ_pre] at h1
  have hν₁_ker : quantLinOp Φ ε ω₀ ν₁ = 0 := by
    have : ν₁ ∈ LinearMap.ker (quantLinOp Φ ε ω₀).toLinearMap := by
      rw [hker]; exact Submodule.subset_span (by simp)
    exact this
  have htaylor := taylor_expansion_Phib Φ ε ω₀ ν₁ ψ.1 ξ a h_triv hd1 hd2 hc2 hdω hcω hν₁_ker
  have hLψ_μ1 : inner ℝ (quantLinOp Φ ε ω₀ ψ.1) (ι μ₁) = 0 := by
    have hker1 : ContinuousLinearMap.adjoint (quantLinOp Φ ε ω₀) (ι μ₁) = 0 := by
      have : ι μ₁ ∈
          LinearMap.ker (ContinuousLinearMap.adjoint (quantLinOp Φ ε ω₀)).toLinearMap := by
        rw [hcoker]; exact Submodule.subset_span (by simp)
      exact this
    rw [← ContinuousLinearMap.adjoint_inner_right, hker1, inner_zero_right]
  have hLψ_μ2 : inner ℝ (quantLinOp Φ ε ω₀ ψ.1) (ι μ₂) = 0 := by
    have hker2 : ContinuousLinearMap.adjoint (quantLinOp Φ ε ω₀) (ι μ₂) = 0 := by
      have : ι μ₂ ∈
          LinearMap.ker (ContinuousLinearMap.adjoint (quantLinOp Φ ε ω₀)).toLinearMap := by
        rw [hcoker]; exact Submodule.subset_span (by simp)
      exact this
    rw [← ContinuousLinearMap.adjoint_inner_right, hker2, inner_zero_right]
  have hPi_Lψ : quantProjPi (ι μ₁) (ι μ₂) (quantLinOp Φ ε ω₀ ψ.1) = 0 := by
    simp [quantProjPi_apply, hLψ_μ1, hLψ_μ2]
  set w := Φ ε (a • (ν₁ + ψ.1)) (ω₀ + ξ)
  have hw_eq_Pi : w = quantProjPi (ι μ₁) (ι μ₂) w := by
    have hsub : w - quantProjPi (ι μ₁) (ι μ₂) w = 0 := by
      have hlin : w - quantProjPi (ι μ₁) (ι μ₂) w =
          a • (quantLinOp Φ ε ω₀ ψ.1 - quantProjPi (ι μ₁) (ι μ₂) (quantLinOp Φ ε ω₀ ψ.1)) -
            a • ((r - ξ • quantLinDeriv Φ ε ω₀ ν₁) -
              quantProjPi (ι μ₁) (ι μ₂) (r - ξ • quantLinDeriv Φ ε ω₀ ν₁)) := by
        simp only [w, htaylor, map_sub, map_add, map_smul, smul_sub, smul_smul]
        abel
      rw [hlin, hPi_Lψ, sub_zero, hLψ, sub_self]
    exact sub_eq_zero.1 hsub
  have hw_μ1 : inner ℝ w (ι μ₁) = 0 := by
    have hr_μ1 : inner ℝ r (ι μ₁) = ξ * denom := by
      rw [hξ_pre, quantLinearProjP_apply, ContinuousLinearMap.id_apply, div_mul_cancel₀ _ h_transv]
    simp only [w, htaylor, inner_sub_left, inner_add_left, real_inner_smul_left, hLψ_μ1,
      mul_zero, zero_add]
    change (a * ξ) * denom - a * inner ℝ r (ι μ₁) = 0
    rw [hr_μ1]; ring
  have hw_μ2 : inner ℝ w (ι μ₂) = 0 := by
    rcases eq_or_ne μ₂ 0 with rfl | hμ₂_ne
    · simp
    · have hμ₂_unit : ‖ι μ₂‖ = 1 := hμ₂_norm.resolve_left hμ₂_ne
      obtain ⟨W, _, _, _, iW, _, T, _, _, h_ortho, h_skew, σ, hσ, τ, hτ, hTν₁, hTμ₁, hTμ₂⟩ :=
        h_sym hμ₂_ne
      let _ : NormedAddCommGroup W := ‹_›
      let _ : NormedSpace ℝ W := ‹_›
      have hστ : σ * τ ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hτ
      have hν₁_μ₁_inner : inner ℝ (ι ν₁) (ι μ₁) = 1 := by
        have h1 : inner ℝ (T (iW ν₁)) (ι μ₂) = σ * τ := by
          rw [hTν₁, real_inner_smul_left, real_inner_self_eq_norm_sq, hμ₂_unit, one_pow, mul_one]
        have h2 : inner ℝ (T (iW ν₁)) (ι μ₂) = (σ * τ) * inner ℝ (ι ν₁) (ι μ₁) := by
          rw [(h_skew ν₁).2, hTμ₂, neg_smul, inner_neg_right, real_inner_smul_right, neg_neg]
        have h3 : (σ * τ) * inner ℝ (ι ν₁) (ι μ₁) = (σ * τ) * 1 := by
          rw [mul_one]; exact h2.symm.trans h1
        exact mul_left_cancel₀ hστ h3
      have hν₁_eq_μ₁ : ι ν₁ = ι μ₁ := by
        have hsq : ‖ι ν₁ - ι μ₁‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hν₁_norm, hμ₁_norm, hν₁_μ₁_inner]; ring
        exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq))
      have hψ_μ1 : inner ℝ (ι ψ.1) (ι μ₁) = 0 := by
        rw [← hν₁_eq_μ₁]
        exact (mem_quantXInfty ι (ι ν₁) (ι ν₂) ψ.1 |>.1 ψ.2).1
      set φ := a • (ν₁ + ψ.1)
      have hφ_μ1 : inner ℝ (ι φ) (ι μ₁) = a := by
        simp [φ, inner_add_left, real_inner_smul_left, hν₁_μ₁_inner, hψ_μ1]
      have hPi_T : quantProjPi (ι μ₁) (ι μ₂) (T (iW φ)) =
          (a * (σ * τ)) • ι μ₂ - (inner ℝ (ι φ) (ι μ₂) * (σ * τ)) • ι μ₁ := by
        rw [quantProjPi_apply, (h_skew φ).1, (h_skew φ).2, hTμ₁, hTμ₂]
        simp only [neg_smul, inner_neg_right, real_inner_smul_right, neg_neg, hφ_μ1]
        module
      have h0 : 0 = inner ℝ (quantProjPi (ι μ₁) (ι μ₂) w) (T (iW φ)) := by
        rw [← hw_eq_Pi]
        exact (h_ortho φ (ω₀ + ξ)).symm
      rw [inner_quantProjPi_left, hPi_T, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, hw_μ1, mul_zero, sub_zero] at h0
      exact (mul_eq_zero.1 h0.symm).resolve_left (mul_ne_zero ha hστ)
  rw [hw_eq_Pi, quantProjPi_apply, hw_μ1, hw_μ2, zero_smul, zero_smul, add_zero]

end LyapunovSchmidtSteps

end Papers.arxiv_2412_17733
