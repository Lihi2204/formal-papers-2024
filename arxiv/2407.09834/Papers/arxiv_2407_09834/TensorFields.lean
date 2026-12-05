module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Ciarlet, Axel Modave, "Analysis of
   time-harmonic electromagnetic problems with elliptic material coefficients",
   arXiv:2407.09834, https://arxiv.org/abs/2407.09834. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# General Elliptic Complex Tensor Fields

This module formalizes the general theory of $L^\infty$ elliptic complex $d \times d$ tensor fields
on three-dimensional Euclidean space `Euclid3` with respect to an arbitrary measure `μ` (and its
specialization `volume.restrict D` on subsets $D \subseteq \mathbb{R}^3$). It covers $L^\infty$
measurability, operator essential-supremum norms, ellipticity directions, $\Theta$-sets,
simultaneous ellipticity, pointwise invertibility, one-dimensional scalar reduction, inversion,
complex scaling, eigenvalue sector localization, and $L^2$ coercivity and boundedness in Lean
with standard axioms.

## Main declarations

* `Papers.arxiv_2407_09834.vecCOf`, `Papers.arxiv_2407_09834.toVecC`:
  $d$-dimensional complex Euclidean vectors and the `WithLp.toLp 2` coercion.
* `Papers.arxiv_2407_09834.MemTensorLInfOn`, `Papers.arxiv_2407_09834.MemTensorLInf`,
  `Papers.arxiv_2407_09834.tensorLInfNormOn`, `Papers.arxiv_2407_09834.tensorLInfNorm`:
  $L^\infty$ measurability and operator-norm essential supremum bounds.
* `Papers.arxiv_2407_09834.IsEllipticityDirectionWithOn`,
  `Papers.arxiv_2407_09834.IsEllipticityDirectionOn`,
  `Papers.arxiv_2407_09834.IsEllipticTensorOn`,
  `Papers.arxiv_2407_09834.thetaSetOn`,
  `Papers.arxiv_2407_09834.IsSimultaneouslyEllipticOn` (with `volume.restrict D` abbreviations):
  general tensor ellipticity, $\Theta$-sets, and simultaneous ellipticity.
* `Papers.arxiv_2407_09834.ae_isUnit_of_isEllipticityDirectionWithOn`,
  `Papers.arxiv_2407_09834.isEllipticTensorOn_one_iff_scalar`:
  almost-everywhere invertibility and scalar reduction.
* `Papers.arxiv_2407_09834.isEllipticityDirectionWithOn_inv`,
  `Papers.arxiv_2407_09834.thetaSetOn_inv`,
  `Papers.arxiv_2407_09834.isEllipticityDirectionWithOn_smul`,
  `Papers.arxiv_2407_09834.eigenvalue_bounds_of_isEllipticityDirectionWithOn`,
  `Papers.arxiv_2407_09834.l2_coercivity_and_boundedness`:
  inversion, complex scaling, eigenvalue bounds, and $L^2$ coercivity and boundedness.

## Source correspondence

Corresponds to `3_fields.tex`:
* Section 3.1 (`3_fields.tex` lines 1–54): $L^\infty$ tensor norms, elliptic tensor fields,
  ellipticity directions, $\Theta$-sets, and simultaneous ellipticity.
* Section 3.3.2 (`3_fields.tex` lines 428–510): Propositions 3.13–3.16 on inversion, complex
  scaling, eigenvalue half-plane and angular localization, and $L^2$ coercivity/boundedness.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_09834

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ENNReal NNReal

section VectorHelpers

/-- Complex $d$-dimensional Euclidean space $\mathbb{C}^d$ with the $\ell^2$ inner product. -/
abbrev vecCOf (d : ℕ) : Type := EuclideanSpace ℂ (Fin d)

/-- Coercion of a coordinate vector `Fin d → ℂ` into `EuclideanSpace ℂ (Fin d)`. -/
def toVecC {d : ℕ} (v : Fin d → ℂ) : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 v

/-- Definitional `WithLp.toLp 2` unfolding of `toVecC`. -/
lemma toVecC_def {d : ℕ} (v : Fin d → ℂ) : toVecC v = WithLp.toLp 2 v := rfl

/-- Coordinate evaluation of `toVecC`. -/
@[simp, grind =] lemma toVecC_apply {d : ℕ} (v : Fin d → ℂ) (i : Fin d) : toVecC v i = v i := rfl

/-- Round-trip identity `toVecC z.ofLp = z`. -/
@[simp] lemma toVecC_ofLp {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) : toVecC z.ofLp = z := rfl

/-- Round-trip identity `(toVecC v).ofLp = v`. -/
@[simp] lemma ofLp_toVecC {d : ℕ} (v : Fin d → ℂ) : (toVecC v).ofLp = v := rfl

/-- `toVecC` sends the zero vector to zero. -/
@[simp] lemma toVecC_zero {d : ℕ} : toVecC (0 : Fin d → ℂ) = 0 := rfl

/-- `toVecC` preserves vector addition. -/
@[simp] lemma toVecC_add {d : ℕ} (u v : Fin d → ℂ) : toVecC (u + v) = toVecC u + toVecC v := rfl

/-- `toVecC` preserves vector subtraction. -/
@[simp] lemma toVecC_sub {d : ℕ} (u v : Fin d → ℂ) : toVecC (u - v) = toVecC u - toVecC v := rfl

/-- `toVecC` preserves vector negation. -/
@[simp] lemma toVecC_neg {d : ℕ} (v : Fin d → ℂ) : toVecC (-v) = -toVecC v := rfl

/-- `toVecC` preserves complex scalar multiplication. -/
@[simp] lemma toVecC_smul {d : ℕ} (c : ℂ) (v : Fin d → ℂ) : toVecC (c • v) = c • toVecC v := rfl

/-- Inner product representation `⟪z, toVecC w⟫_ℂ = w ⬝ᵥ star z.ofLp`. -/
lemma inner_toVecC {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (w : Fin d → ℂ) :
    ⟪z, toVecC w⟫_ℂ = w ⬝ᵥ star z.ofLp := by
  rw [PiLp.inner_apply]; simp [dotProduct]

/-- Left inner product representation `⟪toVecC w, z⟫_ℂ = z.ofLp ⬝ᵥ star w`. -/
lemma inner_toVecC_left {d : ℕ} (w : Fin d → ℂ) (z : EuclideanSpace ℂ (Fin d)) :
    ⟪toVecC w, z⟫_ℂ = z.ofLp ⬝ᵥ star w := by
  rw [PiLp.inner_apply]; simp [dotProduct]

/-- Euclidean $\ell^2$ operator bound for matrix-vector multiplication. -/
lemma norm_toVecC_mulVec_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (z : EuclideanSpace ℂ (Fin d)) : ‖toVecC (A *ᵥ z.ofLp)‖ ≤ ‖A‖ * ‖z‖ := by
  rw [toVecC_def]; exact A.l2_opNorm_mulVec z

/-- Operator norm upper bound from a uniform vector action inequality. -/
lemma opNorm_le_of_mulVec_bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z : EuclideanSpace ℂ (Fin d), ‖toVecC (A *ᵥ z.ofLp)‖ ≤ C * ‖z‖) : ‖A‖ ≤ C := by
  rw [Matrix.cstar_norm_def]
  exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A).opNorm_le_bound hC fun z ↦ h z

/-- For positive dimension `0 < d`, the $\ell^2$ operator norm of the identity matrix is `1`. -/
lemma l2_opNorm_one_eq_one {d : ℕ} (hd : 0 < d) : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ = 1 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp

end VectorHelpers

section LInfTensor

/-- A complex $d \times d$ tensor field belongs to $L^\infty(\mu)$ when it is a.e. strongly
measurable with respect to `μ` and its operator essential supremum is finite. -/
def MemTensorLInfOn (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  AEStronglyMeasurable Ξ μ ∧ essSup (fun x ↦ (‖Ξ x‖₊ : ℝ≥0∞)) μ < ⊤

/-- Specialization of `MemTensorLInfOn` to `volume.restrict D`. -/
abbrev MemTensorLInf (D : Set Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  MemTensorLInfOn (volume.restrict D) Ξ

/-- Essential-supremum $L^\infty(\mu)$ norm of a complex $d \times d$ tensor field. -/
def tensorLInfNormOn (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (essSup (fun x ↦ (‖Ξ x‖₊ : ℝ≥0∞)) μ).toReal

/-- Specialization of `tensorLInfNormOn` to `volume.restrict D`. -/
abbrev tensorLInfNorm (D : Set Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  tensorLInfNormOn (volume.restrict D) Ξ

/-- Unfolding lemma for `MemTensorLInfOn`. -/
lemma memTensorLInfOn_def (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) :
    MemTensorLInfOn μ Ξ ↔
      AEStronglyMeasurable Ξ μ ∧ essSup (fun x ↦ (‖Ξ x‖₊ : ℝ≥0∞)) μ < ⊤ := Iff.rfl

/-- Unfolding lemma for `MemTensorLInf`. -/
lemma memTensorLInf_def (D : Set Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) :
    MemTensorLInf D Ξ ↔ MemTensorLInfOn (volume.restrict D) Ξ := Iff.rfl

/-- Unfolding lemma for `tensorLInfNormOn`. -/
lemma tensorLInfNormOn_def (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) :
    tensorLInfNormOn μ Ξ = (essSup (fun x ↦ (‖Ξ x‖₊ : ℝ≥0∞)) μ).toReal := rfl

/-- Unfolding lemma for `tensorLInfNorm`. -/
lemma tensorLInfNorm_def (D : Set Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) :
    tensorLInfNorm D Ξ = tensorLInfNormOn (volume.restrict D) Ξ := rfl

/-- The essential-supremum tensor norm is always nonnegative. -/
lemma tensorLInfNormOn_nonneg (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) : 0 ≤ tensorLInfNormOn μ Ξ :=
  ENNReal.toReal_nonneg

/-- Pointwise operator norm bound by `tensorLInfNormOn` a.e. when the essential supremum is
finite. -/
lemma ae_norm_le_tensorLInfNormOn_of_essSup_lt_top {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ}
    (h : essSup (fun x ↦ (‖Ξ x‖₊ : ℝ≥0∞)) μ < ⊤) :
    ∀ᵐ x ∂μ, ‖Ξ x‖ ≤ tensorLInfNormOn μ Ξ := by
  filter_upwards [ENNReal.ae_le_essSup (fun x ↦ (‖Ξ x‖₊ : ℝ≥0∞)) (μ := μ)] with x hx
  simpa [tensorLInfNormOn] using ENNReal.toReal_mono h.ne hx

/-- Pointwise operator norm bound by `tensorLInfNormOn` a.e. for `MemTensorLInfOn`. -/
lemma ae_norm_le_tensorLInfNormOn {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hΞ : MemTensorLInfOn μ Ξ) :
    ∀ᵐ x ∂μ, ‖Ξ x‖ ≤ tensorLInfNormOn μ Ξ :=
  ae_norm_le_tensorLInfNormOn_of_essSup_lt_top hΞ.2

/-- Pointwise operator norm bound by `tensorLInfNorm` almost everywhere on `D`. -/
lemma ae_norm_le_tensorLInfNorm {D : Set Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hΞ : MemTensorLInf D Ξ) :
    ∀ᵐ x ∂(volume.restrict D), ‖Ξ x‖ ≤ tensorLInfNorm D Ξ :=
  ae_norm_le_tensorLInfNormOn hΞ

/-- An a.e. nonnegative upper bound on the operator norm bounds `tensorLInfNormOn`. -/
lemma tensorLInfNormOn_le_of_ae_le {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖Ξ x‖ ≤ C) : tensorLInfNormOn μ Ξ ≤ C := by
  have hae : (fun x ↦ (‖Ξ x‖₊ : ℝ≥0∞)) ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal C := by
    filter_upwards [h] with x hx
    simpa [eNorm_eq_nnNorm] using ENNReal.ofReal_le_ofReal hx
  calc
    tensorLInfNormOn μ Ξ ≤ (ENNReal.ofReal C).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (essSup_le_of_ae_le _ hae)
    _ = C := ENNReal.toReal_ofReal hC

/-- If `μ ≠ 0` and `Ξ ∈ L^∞(μ)`, any a.e. lower bound `c ≤ ‖Ξ x‖` satisfies
`c ≤ tensorLInfNormOn μ Ξ`. -/
lemma le_tensorLInfNormOn_of_ae_ge {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hΞ : MemTensorLInfOn μ Ξ) {c : ℝ}
    (hc : ∀ᵐ x ∂μ, c ≤ ‖Ξ x‖) : c ≤ tensorLInfNormOn μ Ξ := by
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨x, hcx, hnx⟩ := (hc.and (ae_norm_le_tensorLInfNormOn hΞ)).exists
  exact hcx.trans hnx

/-- Characterization of `MemTensorLInfOn` via an almost-everywhere real bound. -/
lemma memTensorLInfOn_iff_exists_ae_le {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} :
    MemTensorLInfOn μ Ξ ↔ AEStronglyMeasurable Ξ μ ∧ ∃ C : ℝ, ∀ᵐ x ∂μ, ‖Ξ x‖ ≤ C := by
  constructor
  · intro h; exact ⟨h.1, tensorLInfNormOn μ Ξ, ae_norm_le_tensorLInfNormOn h⟩
  · rintro ⟨hm, C, hC⟩
    refine ⟨hm, ?_⟩
    have hae : (fun x ↦ (‖Ξ x‖₊ : ℝ≥0∞)) ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal (max C 0) := by
      filter_upwards [hC] with x hx
      simpa [eNorm_eq_nnNorm] using ENNReal.ofReal_le_ofReal (hx.trans (le_max_left C 0))
    exact (essSup_le_of_ae_le _ hae).trans_lt ENNReal.ofReal_lt_top

/-- Equivalence between `MemTensorLInfOn μ Ξ` and `MemLp Ξ ⊤ μ`. -/
lemma memTensorLInfOn_iff_memLp_top {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} :
    MemTensorLInfOn μ Ξ ↔ MemLp Ξ ⊤ μ := by
  constructor
  · intro h
    rw [MemLp, eLpNorm_exponent_top h.1]
    simpa [eLpNormEssSup, eNorm_eq_nnNorm] using h.2
  · intro h
    refine ⟨h.aestronglyMeasurable, ?_⟩
    have hlt := h.eLpNorm_lt_top
    rw [eLpNorm_exponent_top h.aestronglyMeasurable] at hlt
    simpa [eLpNormEssSup, eNorm_eq_nnNorm] using hlt

/-- Congruence of `MemTensorLInfOn` under almost-everywhere equality. -/
lemma memTensorLInfOn_congr_ae {μ : Measure Euclid3} {d : ℕ}
    {Ξ₁ Ξ₂ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (h : Ξ₁ =ᵐ[μ] Ξ₂) :
    MemTensorLInfOn μ Ξ₁ ↔ MemTensorLInfOn μ Ξ₂ := by
  have hnorm : (fun x ↦ (‖Ξ₁ x‖₊ : ℝ≥0∞)) =ᵐ[μ] fun x ↦ (‖Ξ₂ x‖₊ : ℝ≥0∞) :=
    h.mono fun x hx ↦ by simp [hx]
  simp only [MemTensorLInfOn, aestronglyMeasurable_congr h, essSup_congr_ae hnorm]

/-- Congruence of `tensorLInfNormOn` under almost-everywhere equality. -/
lemma tensorLInfNormOn_congr_ae {μ : Measure Euclid3} {d : ℕ}
    {Ξ₁ Ξ₂ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (h : Ξ₁ =ᵐ[μ] Ξ₂) :
    tensorLInfNormOn μ Ξ₁ = tensorLInfNormOn μ Ξ₂ := by
  have hnorm : (fun x ↦ (‖Ξ₁ x‖₊ : ℝ≥0∞)) =ᵐ[μ] fun x ↦ (‖Ξ₂ x‖₊ : ℝ≥0∞) :=
    h.mono fun x hx ↦ by simp [hx]
  simp [tensorLInfNormOn, essSup_congr_ae hnorm]

/-- Restriction preserves `MemTensorLInfOn`. -/
lemma memTensorLInfOn_restrict {μ : Measure Euclid3} {s : Set Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hΞ : MemTensorLInfOn μ Ξ) :
    MemTensorLInfOn (μ.restrict s) Ξ :=
  ⟨hΞ.1.restrict, (essSup_mono_measure' Measure.restrict_le_self).trans_lt hΞ.2⟩

/-- Restriction cannot increase `tensorLInfNormOn`. -/
lemma tensorLInfNormOn_restrict_le {μ : Measure Euclid3} {s : Set Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hΞ : MemTensorLInfOn μ Ξ) :
    tensorLInfNormOn (μ.restrict s) Ξ ≤ tensorLInfNormOn μ Ξ :=
  ENNReal.toReal_mono hΞ.2.ne (essSup_mono_measure' Measure.restrict_le_self)

/-- Any constant tensor field belongs to $L^\infty(\mu)$. -/
lemma memTensorLInfOn_const (μ : Measure Euclid3) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    MemTensorLInfOn μ (fun _ ↦ A) :=
  memTensorLInfOn_iff_exists_ae_le.mpr ⟨aestronglyMeasurable_const, ‖A‖, ae_of_all _ fun _ ↦ le_rfl⟩

/-- The $L^\infty(\mu)$ norm of a constant tensor field for a nonzero measure `μ`. -/
lemma tensorLInfNormOn_const {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) : tensorLInfNormOn μ (fun _ ↦ A) = ‖A‖ := by
  simp [tensorLInfNormOn, essSup_const _ hμ]

/-- The zero tensor field belongs to $L^\infty(\mu)$. -/
lemma memTensorLInfOn_zero (μ : Measure Euclid3) (d : ℕ) :
    MemTensorLInfOn μ (fun _ : Euclid3 ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) :=
  memTensorLInfOn_const μ 0

/-- The $L^\infty(\mu)$ norm of the zero tensor field is zero. -/
lemma tensorLInfNormOn_zero (μ : Measure Euclid3) (d : ℕ) :
    tensorLInfNormOn μ (fun _ : Euclid3 ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) = 0 :=
  le_antisymm (tensorLInfNormOn_le_of_ae_le le_rfl (ae_of_all _ fun _ ↦ by simp))
    (tensorLInfNormOn_nonneg μ _)

/-- Negation preserves $L^\infty(\mu)$ membership. -/
lemma memTensorLInfOn_neg {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} :
    MemTensorLInfOn μ (-Ξ) ↔ MemTensorLInfOn μ Ξ := by
  have hmeas : AEStronglyMeasurable (-Ξ) μ ↔ AEStronglyMeasurable Ξ μ :=
    ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  simp [MemTensorLInfOn, hmeas]

/-- Negation preserves the $L^\infty(\mu)$ tensor norm. -/
lemma tensorLInfNormOn_neg (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) :
    tensorLInfNormOn μ (-Ξ) = tensorLInfNormOn μ Ξ := by
  simp [tensorLInfNormOn]

/-- Sum of two $L^\infty(\mu)$ tensor fields belongs to $L^\infty(\mu)$. -/
lemma memTensorLInfOn_add {μ : Measure Euclid3} {d : ℕ}
    {Ξ₁ Ξ₂ : Euclid3 → Matrix (Fin d) (Fin d) ℂ}
    (h₁ : MemTensorLInfOn μ Ξ₁) (h₂ : MemTensorLInfOn μ Ξ₂) :
    MemTensorLInfOn μ (Ξ₁ + Ξ₂) := by
  refine memTensorLInfOn_iff_exists_ae_le.mpr ⟨h₁.1.add h₂.1,
    tensorLInfNormOn μ Ξ₁ + tensorLInfNormOn μ Ξ₂, ?_⟩
  filter_upwards [ae_norm_le_tensorLInfNormOn h₁, ae_norm_le_tensorLInfNormOn h₂] with x hx₁ hx₂
  exact (norm_add_le (Ξ₁ x) (Ξ₂ x)).trans (add_le_add hx₁ hx₂)

/-- Triangle inequality for the $L^\infty(\mu)$ tensor norm. -/
lemma tensorLInfNormOn_add_le {μ : Measure Euclid3} {d : ℕ}
    {Ξ₁ Ξ₂ : Euclid3 → Matrix (Fin d) (Fin d) ℂ}
    (h₁ : MemTensorLInfOn μ Ξ₁) (h₂ : MemTensorLInfOn μ Ξ₂) :
    tensorLInfNormOn μ (Ξ₁ + Ξ₂) ≤ tensorLInfNormOn μ Ξ₁ + tensorLInfNormOn μ Ξ₂ := by
  refine tensorLInfNormOn_le_of_ae_le
    (add_nonneg (tensorLInfNormOn_nonneg μ Ξ₁) (tensorLInfNormOn_nonneg μ Ξ₂)) ?_
  filter_upwards [ae_norm_le_tensorLInfNormOn h₁, ae_norm_le_tensorLInfNormOn h₂] with x hx₁ hx₂
  exact (norm_add_le (Ξ₁ x) (Ξ₂ x)).trans (add_le_add hx₁ hx₂)

end LInfTensor

section EllipticityDefs

/-- The angle `θ` is an ellipticity direction of `Ξ` with coercivity constant `ξ_minus > 0`
almost everywhere with respect to `μ`. -/
def IsEllipticityDirectionWithOn (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) (θ ξ_minus : ℝ) : Prop :=
  0 < ξ_minus ∧ ∀ᵐ x ∂μ, ∀ z : EuclideanSpace ℂ (Fin d),
    ξ_minus * ‖z‖ ^ 2 ≤
      Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (Ξ x *ᵥ z.ofLp)⟫_ℂ)

/-- Specialization of `IsEllipticityDirectionWithOn` to `volume.restrict D`. -/
abbrev IsEllipticityDirectionWith (D : Set Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) (θ ξ_minus : ℝ) : Prop :=
  IsEllipticityDirectionWithOn (volume.restrict D) Ξ θ ξ_minus

/-- The angle `θ` is an ellipticity direction of `Ξ` with respect to `μ`. -/
def IsEllipticityDirectionOn (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) : Prop :=
  ∃ ξ_minus : ℝ, IsEllipticityDirectionWithOn μ Ξ θ ξ_minus

/-- Specialization of `IsEllipticityDirectionOn` to `volume.restrict D`. -/
abbrev IsEllipticityDirection (D : Set Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) : Prop :=
  IsEllipticityDirectionOn (volume.restrict D) Ξ θ

/-- A tensor field `Ξ` is elliptic with respect to `μ` when it belongs to $L^\infty(\mu)$ and
admits at least one ellipticity direction. -/
def IsEllipticTensorOn (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  MemTensorLInfOn μ Ξ ∧ ∃ θ : ℝ, IsEllipticityDirectionOn μ Ξ θ

/-- Specialization of `IsEllipticTensorOn` to `volume.restrict D`. -/
abbrev IsEllipticTensor (D : Set Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsEllipticTensorOn (volume.restrict D) Ξ

/-- The $\Theta$-set of `Ξ` with respect to `μ`: all ellipticity directions in `[-\pi, \pi]`. -/
def thetaSetOn (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) : Set ℝ :=
  {θ ∈ Set.Icc (-Real.pi) Real.pi | IsEllipticityDirectionOn μ Ξ θ}

/-- Specialization of `thetaSetOn` to `volume.restrict D`. -/
abbrev thetaSet (D : Set Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) : Set ℝ :=
  thetaSetOn (volume.restrict D) Ξ

/-- Two tensor fields `Ξ₁` (on `μ₁`) and `Ξ₂` (on `μ₂`) are simultaneously elliptic when both
are elliptic and share an ellipticity direction in `[-\pi, \pi]`. -/
def IsSimultaneouslyEllipticOn (μ₁ μ₂ : Measure Euclid3) {d₁ d₂ : ℕ}
    (Ξ₁ : Euclid3 → Matrix (Fin d₁) (Fin d₁) ℂ)
    (Ξ₂ : Euclid3 → Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  IsEllipticTensorOn μ₁ Ξ₁ ∧ IsEllipticTensorOn μ₂ Ξ₂ ∧
    (thetaSetOn μ₁ Ξ₁ ∩ thetaSetOn μ₂ Ξ₂).Nonempty

/-- Same-measure specialization of `IsSimultaneouslyEllipticOn` to `volume.restrict D`. -/
abbrev IsSimultaneouslyElliptic (D : Set Euclid3) {d₁ d₂ : ℕ}
    (Ξ₁ : Euclid3 → Matrix (Fin d₁) (Fin d₁) ℂ)
    (Ξ₂ : Euclid3 → Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  IsSimultaneouslyEllipticOn (volume.restrict D) (volume.restrict D) Ξ₁ Ξ₂

/-- Unfolding lemma for `IsEllipticityDirectionWithOn`. -/
lemma isEllipticityDirectionWithOn_def (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) (θ ξ_minus : ℝ) :
    IsEllipticityDirectionWithOn μ Ξ θ ξ_minus ↔
      0 < ξ_minus ∧ ∀ᵐ x ∂μ, ∀ z : EuclideanSpace ℂ (Fin d),
        ξ_minus * ‖z‖ ^ 2 ≤
          Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (Ξ x *ᵥ z.ofLp)⟫_ℂ) := Iff.rfl

/-- Unfolding lemma for `IsEllipticityDirectionWith`. -/
lemma isEllipticityDirectionWith_def (D : Set Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) (θ ξ_minus : ℝ) :
    IsEllipticityDirectionWith D Ξ θ ξ_minus ↔
      IsEllipticityDirectionWithOn (volume.restrict D) Ξ θ ξ_minus := Iff.rfl

/-- Unfolding lemma for `IsEllipticityDirectionOn`. -/
lemma isEllipticityDirectionOn_def (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    IsEllipticityDirectionOn μ Ξ θ ↔
      ∃ ξ_minus : ℝ, IsEllipticityDirectionWithOn μ Ξ θ ξ_minus := Iff.rfl

/-- Unfolding lemma for `IsEllipticityDirection`. -/
lemma isEllipticityDirection_def (D : Set Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    IsEllipticityDirection D Ξ θ ↔ IsEllipticityDirectionOn (volume.restrict D) Ξ θ := Iff.rfl

/-- Unfolding lemma for `IsEllipticTensorOn`. -/
lemma isEllipticTensorOn_def (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) :
    IsEllipticTensorOn μ Ξ ↔
      MemTensorLInfOn μ Ξ ∧ ∃ θ : ℝ, IsEllipticityDirectionOn μ Ξ θ := Iff.rfl

/-- Unfolding lemma for `IsEllipticTensor`. -/
lemma isEllipticTensor_def (D : Set Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) :
    IsEllipticTensor D Ξ ↔ IsEllipticTensorOn (volume.restrict D) Ξ := Iff.rfl

/-- Unfolding lemma for `thetaSetOn`. -/
lemma thetaSetOn_def (μ : Measure Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) :
    thetaSetOn μ Ξ = {θ ∈ Set.Icc (-Real.pi) Real.pi | IsEllipticityDirectionOn μ Ξ θ} := rfl

/-- Unfolding lemma for `thetaSet`. -/
lemma thetaSet_def (D : Set Euclid3) {d : ℕ}
    (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) :
    thetaSet D Ξ = thetaSetOn (volume.restrict D) Ξ := rfl

/-- Membership characterization for `thetaSetOn`. -/
@[simp, grind =] lemma mem_thetaSetOn_iff {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ : ℝ} :
    θ ∈ thetaSetOn μ Ξ ↔
      θ ∈ Set.Icc (-Real.pi) Real.pi ∧ IsEllipticityDirectionOn μ Ξ θ := Iff.rfl

/-- Membership characterization for `thetaSet`. -/
@[grind =] lemma mem_thetaSet_iff {D : Set Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ : ℝ} :
    θ ∈ thetaSet D Ξ ↔
      θ ∈ Set.Icc (-Real.pi) Real.pi ∧ IsEllipticityDirection D Ξ θ := Iff.rfl

/-- Unfolding lemma for `IsSimultaneouslyEllipticOn`. -/
lemma isSimultaneouslyEllipticOn_def (μ₁ μ₂ : Measure Euclid3) {d₁ d₂ : ℕ}
    (Ξ₁ : Euclid3 → Matrix (Fin d₁) (Fin d₁) ℂ)
    (Ξ₂ : Euclid3 → Matrix (Fin d₂) (Fin d₂) ℂ) :
    IsSimultaneouslyEllipticOn μ₁ μ₂ Ξ₁ Ξ₂ ↔
      IsEllipticTensorOn μ₁ Ξ₁ ∧ IsEllipticTensorOn μ₂ Ξ₂ ∧
        (thetaSetOn μ₁ Ξ₁ ∩ thetaSetOn μ₂ Ξ₂).Nonempty := Iff.rfl

/-- Unfolding lemma for `IsSimultaneouslyElliptic`. -/
lemma isSimultaneouslyElliptic_def (D : Set Euclid3) {d₁ d₂ : ℕ}
    (Ξ₁ : Euclid3 → Matrix (Fin d₁) (Fin d₁) ℂ)
    (Ξ₂ : Euclid3 → Matrix (Fin d₂) (Fin d₂) ℂ) :
    IsSimultaneouslyElliptic D Ξ₁ Ξ₂ ↔
      IsSimultaneouslyEllipticOn (volume.restrict D) (volume.restrict D) Ξ₁ Ξ₂ := Iff.rfl

/-- Monotonicity of `IsEllipticityDirectionWithOn` in the lower coercivity constant. -/
lemma isEllipticityDirectionWithOn_mono_const {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ξ₁ ξ₂ : ℝ} (hpos : 0 < ξ₁)
    (hle : ξ₁ ≤ ξ₂) (h : IsEllipticityDirectionWithOn μ Ξ θ ξ₂) :
    IsEllipticityDirectionWithOn μ Ξ θ ξ₁ :=
  ⟨hpos, h.2.mono fun _ hx z ↦ (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖z‖)).trans (hx z)⟩

/-- Every element of `thetaSetOn μ Ξ` is an ellipticity direction of `Ξ`. -/
lemma isEllipticityDirectionOn_of_mem_thetaSetOn {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ : ℝ} (hθ : θ ∈ thetaSetOn μ Ξ) :
    IsEllipticityDirectionOn μ Ξ θ := hθ.2

/-- Congruence of `IsEllipticityDirectionWithOn` under almost-everywhere equality. -/
lemma isEllipticityDirectionWithOn_congr_ae {μ : Measure Euclid3} {d : ℕ}
    {Ξ₁ Ξ₂ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ} (h : Ξ₁ =ᵐ[μ] Ξ₂) :
    IsEllipticityDirectionWithOn μ Ξ₁ θ ξ_minus ↔
      IsEllipticityDirectionWithOn μ Ξ₂ θ ξ_minus :=
  and_congr_right fun _ ↦
    ⟨fun h₁ ↦ (h₁.and h).mono fun _ ⟨hx, heq⟩ z ↦ by simpa [heq] using hx z,
     fun h₂ ↦ (h₂.and h).mono fun _ ⟨hx, heq⟩ z ↦ by simpa [← heq] using hx z⟩

/-- Congruence of `IsEllipticityDirectionOn` under almost-everywhere equality. -/
lemma isEllipticityDirectionOn_congr_ae {μ : Measure Euclid3} {d : ℕ}
    {Ξ₁ Ξ₂ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ : ℝ} (h : Ξ₁ =ᵐ[μ] Ξ₂) :
    IsEllipticityDirectionOn μ Ξ₁ θ ↔ IsEllipticityDirectionOn μ Ξ₂ θ :=
  exists_congr fun _ ↦ isEllipticityDirectionWithOn_congr_ae h

/-- Congruence of `IsEllipticTensorOn` under almost-everywhere equality. -/
lemma isEllipticTensorOn_congr_ae {μ : Measure Euclid3} {d : ℕ}
    {Ξ₁ Ξ₂ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (h : Ξ₁ =ᵐ[μ] Ξ₂) :
    IsEllipticTensorOn μ Ξ₁ ↔ IsEllipticTensorOn μ Ξ₂ :=
  and_congr (memTensorLInfOn_congr_ae h)
    (exists_congr fun _ ↦ isEllipticityDirectionOn_congr_ae h)

/-- Congruence of `thetaSetOn` under almost-everywhere equality. -/
lemma thetaSetOn_congr_ae {μ : Measure Euclid3} {d : ℕ}
    {Ξ₁ Ξ₂ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (h : Ξ₁ =ᵐ[μ] Ξ₂) :
    thetaSetOn μ Ξ₁ = thetaSetOn μ Ξ₂ := by
  ext θ; simp [isEllipticityDirectionOn_congr_ae h]

end EllipticityDefs

section BasicProperties

private lemma exp_I_mul_add_two_pi_mul_int (θ : ℝ) (m : ℤ) :
    Complex.exp (Complex.I * ((θ + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * θ) := by
  push_cast
  rw [mul_add, Complex.exp_add]
  have heq : Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ)) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [heq, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Periodicity of `IsEllipticityDirectionWithOn` under shifts by integer multiples of $2\pi$. -/
lemma isEllipticityDirectionWithOn_add_two_pi_mul_int {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ} (m : ℤ)
    (h : IsEllipticityDirectionWithOn μ Ξ θ ξ_minus) :
    IsEllipticityDirectionWithOn μ Ξ (θ + 2 * Real.pi * (m : ℝ)) ξ_minus := by
  unfold IsEllipticityDirectionWithOn
  rwa [exp_I_mul_add_two_pi_mul_int]

/-- `IsEllipticityDirectionWithOn` is invariant under shifts by integer multiples of $2\pi$. -/
lemma isEllipticityDirectionWithOn_add_two_pi_mul_int_iff {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ} (m : ℤ) :
    IsEllipticityDirectionWithOn μ Ξ (θ + 2 * Real.pi * (m : ℝ)) ξ_minus ↔
      IsEllipticityDirectionWithOn μ Ξ θ ξ_minus := by
  unfold IsEllipticityDirectionWithOn
  rw [exp_I_mul_add_two_pi_mul_int]

/-- `IsEllipticityDirectionOn` is invariant under shifts by integer multiples of $2\pi$. -/
lemma isEllipticityDirectionOn_add_two_pi_mul_int_iff {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ : ℝ} (m : ℤ) :
    IsEllipticityDirectionOn μ Ξ (θ + 2 * Real.pi * (m : ℝ)) ↔
      IsEllipticityDirectionOn μ Ξ θ :=
  exists_congr fun _ ↦ isEllipticityDirectionWithOn_add_two_pi_mul_int_iff m

/-- Any real angle can be shifted by an integer multiple of $2\pi$ into $[-\pi, \pi]$. -/
lemma exists_mem_Icc_pi_sub_add_two_pi_mul_int (θ : ℝ) :
    ∃ m : ℤ, θ + 2 * Real.pi * (m : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos θ (-Real.pi)
  rw [zsmul_eq_mul, mul_comm (m : ℝ) (2 * Real.pi)] at hm
  exact ⟨m, hm.1.le, by linarith [hm.2]⟩

/-- Every elliptic tensor field has a nonempty $\Theta$-set. -/
lemma thetaSetOn_nonempty_of_isEllipticTensorOn {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hΞ : IsEllipticTensorOn μ Ξ) :
    (thetaSetOn μ Ξ).Nonempty := by
  obtain ⟨θ, hθ⟩ := hΞ.2
  obtain ⟨m, hm⟩ := exists_mem_Icc_pi_sub_add_two_pi_mul_int θ
  exact ⟨θ + 2 * Real.pi * m, hm, (isEllipticityDirectionOn_add_two_pi_mul_int_iff m).mpr hθ⟩

/-- Every elliptic tensor field on `D` has a nonempty $\Theta$-set. -/
lemma thetaSet_nonempty_of_isEllipticTensor {D : Set Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hΞ : IsEllipticTensor D Ξ) :
    (thetaSet D Ξ).Nonempty :=
  thetaSetOn_nonempty_of_isEllipticTensorOn hΞ

/-- Characterization of simultaneous ellipticity via existence of a shared real direction. -/
lemma isSimultaneouslyEllipticOn_iff_exists_direction {μ₁ μ₂ : Measure Euclid3} {d₁ d₂ : ℕ}
    {Ξ₁ : Euclid3 → Matrix (Fin d₁) (Fin d₁) ℂ}
    {Ξ₂ : Euclid3 → Matrix (Fin d₂) (Fin d₂) ℂ} :
    IsSimultaneouslyEllipticOn μ₁ μ₂ Ξ₁ Ξ₂ ↔
      MemTensorLInfOn μ₁ Ξ₁ ∧ MemTensorLInfOn μ₂ Ξ₂ ∧
        ∃ θ : ℝ, IsEllipticityDirectionOn μ₁ Ξ₁ θ ∧ IsEllipticityDirectionOn μ₂ Ξ₂ θ := by
  constructor
  · rintro ⟨h₁, h₂, θ, hθ₁, hθ₂⟩; exact ⟨h₁.1, h₂.1, θ, hθ₁.2, hθ₂.2⟩
  · rintro ⟨hm₁, hm₂, θ, hθ₁, hθ₂⟩
    obtain ⟨m, hm⟩ := exists_mem_Icc_pi_sub_add_two_pi_mul_int θ
    refine ⟨⟨hm₁, θ, hθ₁⟩, ⟨hm₂, θ, hθ₂⟩, θ + 2 * Real.pi * m, ⟨hm, ?_⟩, ⟨hm, ?_⟩⟩
    · exact (isEllipticityDirectionOn_add_two_pi_mul_int_iff m).mpr hθ₁
    · exact (isEllipticityDirectionOn_add_two_pi_mul_int_iff m).mpr hθ₂

private lemma norm_exp_I_mul_real (θ : ℝ) : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_mulVec_ge_of_pointwise {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ}
    (h : ∀ z : EuclideanSpace ℂ (Fin d), ξ_minus * ‖z‖ ^ 2 ≤
      Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (A *ᵥ z.ofLp)⟫_ℂ))
    (z : EuclideanSpace ℂ (Fin d)) : ξ_minus * ‖z‖ ≤ ‖toVecC (A *ᵥ z.ofLp)‖ := by
  by_cases hz : z = 0
  · subst hz; simp
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : ξ_minus * ‖z‖ ^ 2 ≤ ‖z‖ * ‖toVecC (A *ᵥ z.ofLp)‖ := by
    calc
      ξ_minus * ‖z‖ ^ 2 ≤
          Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (A *ᵥ z.ofLp)⟫_ℂ) := h z
      _ ≤ ‖Complex.exp (Complex.I * θ) * ⟪z, toVecC (A *ᵥ z.ofLp)⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖⟪z, toVecC (A *ᵥ z.ofLp)⟫_ℂ‖ := by
        rw [norm_mul, norm_exp_I_mul_real, one_mul]
      _ ≤ ‖z‖ * ‖toVecC (A *ᵥ z.ofLp)‖ := norm_inner_le_norm _ _
  exact le_of_mul_le_mul_right (by nlinarith [h1]) hz_pos

private lemma isUnit_of_pointwise {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ}
    (hpos : 0 < ξ_minus)
    (h : ∀ z : EuclideanSpace ℂ (Fin d), ξ_minus * ‖z‖ ^ 2 ≤
      Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (A *ᵥ z.ofLp)⟫_ℂ)) :
    IsUnit A := by
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hnorm := norm_mulVec_ge_of_pointwise h (toVecC v)
    have hv0 : A *ᵥ (toVecC v).ofLp = 0 := hv
    rw [hv0, toVecC_zero, norm_zero] at hnorm
    exact congrArg WithLp.ofLp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hnorm hpos))
  exact Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.injective_iff_surjective.mp hinj)

/-- Almost-everywhere lower bound `ξ_minus * ‖z‖ ≤ ‖Ξ x *ᵥ z‖` from ellipticity. -/
lemma ae_norm_mulVec_ge_of_isEllipticityDirectionWithOn {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ}
    (h : IsEllipticityDirectionWithOn μ Ξ θ ξ_minus) :
    ∀ᵐ x ∂μ, ∀ z : EuclideanSpace ℂ (Fin d), ξ_minus * ‖z‖ ≤ ‖toVecC (Ξ x *ᵥ z.ofLp)‖ :=
  h.2.mono fun _ hx z ↦ norm_mulVec_ge_of_pointwise hx z

/-- Almost-everywhere invertibility (`IsUnit (Ξ x)`) from an ellipticity direction. -/
lemma ae_isUnit_of_isEllipticityDirectionWithOn {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ}
    (h : IsEllipticityDirectionWithOn μ Ξ θ ξ_minus) :
    ∀ᵐ x ∂μ, IsUnit (Ξ x) :=
  h.2.mono fun _ hx ↦ isUnit_of_pointwise h.1 hx

/-- Almost-everywhere invertibility (`IsUnit (Ξ x)`) of any elliptic tensor field. -/
lemma ae_isUnit_of_isEllipticTensorOn {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hΞ : IsEllipticTensorOn μ Ξ) :
    ∀ᵐ x ∂μ, IsUnit (Ξ x) := by
  obtain ⟨_, ξ_minus, h⟩ := hΞ.2
  exact ae_isUnit_of_isEllipticityDirectionWithOn h

/-- Almost-everywhere right-inverse identity `Ξ x * (Ξ x)⁻¹ = 1`. -/
lemma ae_mul_inv_eq_one_of_isEllipticityDirectionWithOn {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ}
    (h : IsEllipticityDirectionWithOn μ Ξ θ ξ_minus) :
    ∀ᵐ x ∂μ, Ξ x * (Ξ x)⁻¹ = 1 :=
  (ae_isUnit_of_isEllipticityDirectionWithOn h).mono fun _ hx ↦
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hx)

/-- Almost-everywhere left-inverse identity `(Ξ x)⁻¹ * Ξ x = 1`. -/
lemma ae_inv_mul_eq_one_of_isEllipticityDirectionWithOn {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ}
    (h : IsEllipticityDirectionWithOn μ Ξ θ ξ_minus) :
    ∀ᵐ x ∂μ, (Ξ x)⁻¹ * Ξ x = 1 :=
  (ae_isUnit_of_isEllipticityDirectionWithOn h).mono fun _ hx ↦
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hx)

/-- When `μ ≠ 0` and `0 < d`, any coercivity constant `ξ_minus ≤ tensorLInfNormOn μ Ξ`. -/
lemma le_tensorLInfNormOn_of_isEllipticityDirectionWithOn {μ : Measure Euclid3} (hμ : μ ≠ 0)
    {d : ℕ} (hd : 0 < d) {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ}
    (hmem : MemTensorLInfOn μ Ξ) (hdir : IsEllipticityDirectionWithOn μ Ξ θ ξ_minus) :
    ξ_minus ≤ tensorLInfNormOn μ Ξ := by
  let e : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hae : ∀ᵐ x ∂μ, ξ_minus ≤ ‖Ξ x‖ := by
    filter_upwards [ae_norm_mulVec_ge_of_isEllipticityDirectionWithOn hdir] with x hx
    have h1 : ξ_minus * ‖e‖ ≤ ‖toVecC (Ξ x *ᵥ e.ofLp)‖ := hx e
    simpa [he] using h1.trans (norm_toVecC_mulVec_le (Ξ x) e)
  exact le_tensorLInfNormOn_of_ae_ge hμ hmem hae

/-- When `μ ≠ 0` and `0 < d`, every elliptic tensor field has strictly positive $L^\infty$ norm. -/
lemma tensorLInfNormOn_pos_of_isEllipticTensorOn {μ : Measure Euclid3} (hμ : μ ≠ 0)
    {d : ℕ} (hd : 0 < d) {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ}
    (hΞ : IsEllipticTensorOn μ Ξ) : 0 < tensorLInfNormOn μ Ξ := by
  obtain ⟨θ, ξ_minus, hdir⟩ := hΞ.2
  exact hdir.1.trans_le (le_tensorLInfNormOn_of_isEllipticityDirectionWithOn hμ hd hΞ.1 hdir)

section ScalarReduction

private lemma matrix_one_eq_diagonal (A : Matrix (Fin 1) (Fin 1) ℂ) :
    A = Matrix.diagonal (fun _ ↦ A 0 0) := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma norm_matrix_one (A : Matrix (Fin 1) (Fin 1) ℂ) : ‖A‖ = ‖A 0 0‖ := by
  conv_lhs => rw [matrix_one_eq_diagonal A, Matrix.l2_opNorm_diagonal]
  simp [Pi.norm_def]

private lemma nnnorm_matrix_one (A : Matrix (Fin 1) (Fin 1) ℂ) : ‖A‖₊ = ‖A 0 0‖₊ :=
  Subtype.ext (norm_matrix_one A)

private lemma inner_matrix_one_eq (A : Matrix (Fin 1) (Fin 1) ℂ) (z : EuclideanSpace ℂ (Fin 1)) :
    ⟪z, toVecC (A *ᵥ z.ofLp)⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) * A 0 0 := by
  rw [inner_toVecC, dotProduct, Fin.sum_univ_one]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.star_apply]
  have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = z.ofLp 0 * star (z.ofLp 0) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
  rw [hnorm]; ring

/-- Equivalence between `1 × 1` tensor ellipticity direction and the scalar condition. -/
lemma isEllipticityDirectionWithOn_one_iff {μ : Measure Euclid3}
    (Ξ : Euclid3 → Matrix (Fin 1) (Fin 1) ℂ) (θ ξ_minus : ℝ) :
    IsEllipticityDirectionWithOn μ Ξ θ ξ_minus ↔
      0 < ξ_minus ∧ ∀ᵐ x ∂μ, ξ_minus ≤ Complex.re (Complex.exp (Complex.I * θ) * Ξ x 0 0) := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with x hx
    let e : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    simpa [inner_matrix_one_eq, he] using hx e
  · filter_upwards [h] with x hx z
    rw [inner_matrix_one_eq]
    have hmul : Complex.exp (Complex.I * θ) * (((‖z‖ ^ 2 : ℝ) : ℂ) * Ξ x 0 0) =
        ((‖z‖ ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * θ) * Ξ x 0 0) := by ring
    rw [hmul, Complex.re_ofReal_mul, mul_comm (‖z‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg ‖z‖)

/-- Equivalence between `1 × 1` `MemTensorLInfOn` and scalar $L^\infty(\mu)$ membership. -/
lemma memTensorLInfOn_one_iff {μ : Measure Euclid3}
    (Ξ : Euclid3 → Matrix (Fin 1) (Fin 1) ℂ) :
    MemTensorLInfOn μ Ξ ↔
      AEStronglyMeasurable (fun x ↦ Ξ x 0 0) μ ∧
        essSup (fun x ↦ (‖Ξ x 0 0‖₊ : ℝ≥0∞)) μ < ⊤ := by
  have hmeas : AEStronglyMeasurable Ξ μ ↔ AEStronglyMeasurable (fun x ↦ Ξ x 0 0) μ := by
    refine ⟨fun h ↦ (continuous_apply_apply 0 0).comp_aestronglyMeasurable h, fun h ↦ ?_⟩
    have hcont : Continuous (fun c : ℂ ↦ Matrix.of fun _ _ : Fin 1 ↦ c) :=
      continuous_matrix fun _ _ ↦ continuous_id
    refine (hcont.comp_aestronglyMeasurable h).congr (ae_of_all _ fun x ↦ ?_)
    ext i j; fin_cases i; fin_cases j; rfl
  have hsup : essSup (fun x ↦ (‖Ξ x‖₊ : ℝ≥0∞)) μ =
      essSup (fun x ↦ (‖Ξ x 0 0‖₊ : ℝ≥0∞)) μ := by
    congr 1 with x; rw [nnnorm_matrix_one]
  rw [MemTensorLInfOn, hmeas, hsup]

/-- For $1 \times 1$ tensors, `tensorLInfNormOn` equals the scalar essential-supremum norm. -/
lemma tensorLInfNormOn_one {μ : Measure Euclid3} (Ξ : Euclid3 → Matrix (Fin 1) (Fin 1) ℂ) :
    tensorLInfNormOn μ Ξ = (essSup (fun x ↦ (‖Ξ x 0 0‖₊ : ℝ≥0∞)) μ).toReal := by
  simp only [tensorLInfNormOn, nnnorm_matrix_one]

/-- Equivalence between `1 × 1` tensor ellipticity and the scalar ellipticity condition. -/
lemma isEllipticTensorOn_one_iff {μ : Measure Euclid3} (Ξ : Euclid3 → Matrix (Fin 1) (Fin 1) ℂ) :
    IsEllipticTensorOn μ Ξ ↔
      AEStronglyMeasurable (fun x ↦ Ξ x 0 0) μ ∧
        essSup (fun x ↦ (‖Ξ x 0 0‖₊ : ℝ≥0∞)) μ < ⊤ ∧
        ∃ θ ξ_minus : ℝ, 0 < ξ_minus ∧
          ∀ᵐ x ∂μ, ξ_minus ≤ (Complex.exp (Complex.I * θ) * Ξ x 0 0).re := by
  rw [IsEllipticTensorOn, memTensorLInfOn_one_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [IsEllipticityDirectionOn, isEllipticityDirectionWithOn_one_iff]

/-- Equivalence between $1 \times 1$ tensor ellipticity of `fun x _ _ ↦ ξ x` and scalar
ellipticity of `ξ : Euclid3 → ℂ`. -/
lemma isEllipticTensorOn_one_iff_scalar {μ : Measure Euclid3} (ξ : Euclid3 → ℂ) :
    IsEllipticTensorOn μ (fun x (_ _ : Fin 1) ↦ ξ x) ↔
      AEStronglyMeasurable ξ μ ∧ essSup (fun x ↦ (‖ξ x‖₊ : ℝ≥0∞)) μ < ⊤ ∧
        ∃ θ ξ_minus : ℝ, 0 < ξ_minus ∧
          ∀ᵐ x ∂μ, ξ_minus ≤ (Complex.exp (Complex.I * θ) * ξ x).re :=
  isEllipticTensorOn_one_iff (fun x (_ _ : Fin 1) ↦ ξ x)

end ScalarReduction

end BasicProperties

section InversionAndNegation

private lemma aestronglyMeasurable_matrix_inv {μ : Measure Euclid3} {d : ℕ}
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hζ : AEStronglyMeasurable ζ μ) :
    AEStronglyMeasurable (fun x ↦ (ζ x)⁻¹) μ := by
  have hdet : AEStronglyMeasurable (fun x ↦ (ζ x).det) μ :=
    continuous_id.matrix_det.comp_aestronglyMeasurable hζ
  have hadj : AEStronglyMeasurable (fun x ↦ (ζ x).adjugate) μ :=
    continuous_id.matrix_adjugate.comp_aestronglyMeasurable hζ
  exact (hdet.inv₀.smul hadj).congr
    (ae_of_all _ fun x ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv'])

private lemma ae_norm_inv_le_of_isEllipticityDirectionWithOn {μ : Measure Euclid3} {d : ℕ}
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ζ_minus : ℝ}
    (hdir : IsEllipticityDirectionWithOn μ ζ θ ζ_minus) :
    ∀ᵐ x ∂μ, ‖(ζ x)⁻¹‖ ≤ ζ_minus⁻¹ := by
  filter_upwards [ae_norm_mulVec_ge_of_isEllipticityDirectionWithOn hdir,
    ae_mul_inv_eq_one_of_isEllipticityDirectionWithOn hdir] with x hx hmul
  refine opNorm_le_of_mulVec_bound (inv_nonneg.mpr hdir.1.le) fun y ↦ ?_
  let z : EuclideanSpace ℂ (Fin d) := toVecC ((ζ x)⁻¹ *ᵥ y.ofLp)
  have hact : ζ x *ᵥ z.ofLp = y.ofLp := by simp [z, Matrix.mulVec_mulVec, hmul]
  have hlow : ζ_minus * ‖z‖ ≤ ‖y‖ := by
    have := hx z; rwa [hact, toVecC_ofLp] at this
  calc
    ‖z‖ = ζ_minus⁻¹ * (ζ_minus * ‖z‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hdir.1.ne', one_mul]
    _ ≤ ζ_minus⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hdir.1.le)

/-- The pointwise inverse of an elliptic tensor field belongs to $L^\infty(\mu)$. -/
lemma memTensorLInfOn_inv_of_isEllipticTensorOn {μ : Measure Euclid3} {d : ℕ}
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hζ : IsEllipticTensorOn μ ζ) :
    MemTensorLInfOn μ (fun x ↦ (ζ x)⁻¹) := by
  obtain ⟨θ, ζ_minus, hdir⟩ := hζ.2
  exact memTensorLInfOn_iff_exists_ae_le.mpr ⟨aestronglyMeasurable_matrix_inv hζ.1.1,
    ζ_minus⁻¹, ae_norm_inv_le_of_isEllipticityDirectionWithOn hdir⟩

/-- Upper bound `‖ζ⁻¹‖_{L^\infty} ≤ ζ_-⁻¹` for the inverse of an elliptic tensor field. -/
lemma tensorLInfNormOn_inv_le {μ : Measure Euclid3} {d : ℕ}
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ζ_minus : ℝ}
    (hdir : IsEllipticityDirectionWithOn μ ζ θ ζ_minus) :
    tensorLInfNormOn μ (fun x ↦ (ζ x)⁻¹) ≤ ζ_minus⁻¹ :=
  tensorLInfNormOn_le_of_ae_le (inv_nonneg.mpr hdir.1.le)
    (ae_norm_inv_le_of_isEllipticityDirectionWithOn hdir)

/-- Lower bound `‖ζ‖_{L^\infty}⁻¹ ≤ ‖ζ⁻¹‖_{L^\infty}` when `μ ≠ 0` and `0 < d`. -/
lemma inv_tensorLInfNormOn_le {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d)
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hζ : IsEllipticTensorOn μ ζ) :
    (tensorLInfNormOn μ ζ)⁻¹ ≤ tensorLInfNormOn μ (fun x ↦ (ζ x)⁻¹) := by
  have hpos : 0 < tensorLInfNormOn μ ζ := tensorLInfNormOn_pos_of_isEllipticTensorOn hμ hd hζ
  have hinv_mem := memTensorLInfOn_inv_of_isEllipticTensorOn hζ
  obtain ⟨θ, ζ_minus, hdir⟩ := hζ.2
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨x, hmul, hle_ζ, hle_inv⟩ := ((ae_mul_inv_eq_one_of_isEllipticityDirectionWithOn hdir).and
    ((ae_norm_le_tensorLInfNormOn hζ.1).and (ae_norm_le_tensorLInfNormOn hinv_mem))).exists
  have hone : (1 : ℝ) ≤ tensorLInfNormOn μ ζ * tensorLInfNormOn μ (fun y ↦ (ζ y)⁻¹) := by
    calc
      (1 : ℝ) = ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ := (l2_opNorm_one_eq_one hd).symm
      _ = ‖ζ x * (ζ x)⁻¹‖ := by rw [hmul]
      _ ≤ ‖ζ x‖ * ‖(ζ x)⁻¹‖ := norm_mul_le _ _
      _ ≤ tensorLInfNormOn μ ζ * tensorLInfNormOn μ (fun y ↦ (ζ y)⁻¹) :=
        mul_le_mul hle_ζ hle_inv (norm_nonneg _) hpos.le
  exact (inv_le_iff_one_le_mul₀' hpos).mpr hone

/-- Inversion of an elliptic tensor field flips `θ ↦ -θ` with coercivity constant
`ζ_minus * (tensorLInfNormOn μ ζ) ^ (-2 : ℤ)`. -/
lemma isEllipticityDirectionWithOn_inv {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d)
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ζ_minus : ℝ} (hmem : MemTensorLInfOn μ ζ)
    (hdir : IsEllipticityDirectionWithOn μ ζ θ ζ_minus) :
    IsEllipticityDirectionWithOn μ (fun x ↦ (ζ x)⁻¹) (-θ)
      (ζ_minus * (tensorLInfNormOn μ ζ) ^ (-2 : ℤ)) := by
  have hζ_plus_ge := le_tensorLInfNormOn_of_isEllipticityDirectionWithOn hμ hd hmem hdir
  have hζ_plus_pos : 0 < tensorLInfNormOn μ ζ := hdir.1.trans_le hζ_plus_ge
  refine ⟨mul_pos hdir.1 (zpow_pos hζ_plus_pos (-2)), ?_⟩
  filter_upwards [ae_norm_le_tensorLInfNormOn hmem, hdir.2,
    ae_mul_inv_eq_one_of_isEllipticityDirectionWithOn hdir] with x hnorm hcoer hmul y
  let z : EuclideanSpace ℂ (Fin d) := toVecC ((ζ x)⁻¹ *ᵥ y.ofLp)
  have hact : toVecC (ζ x *ᵥ z.ofLp) = y := by
    apply WithLp.ofLp_injective; simp [z, Matrix.mulVec_mulVec, hmul]
  have hy_le : ‖y‖ ≤ tensorLInfNormOn μ ζ * ‖z‖ := by
    rw [← hact]
    exact (norm_toVecC_mulVec_le (ζ x) z).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg z))
  have hz_ge : (tensorLInfNormOn μ ζ)⁻¹ * ‖y‖ ≤ ‖z‖ :=
    (inv_mul_le_iff₀ hζ_plus_pos).mpr hy_le
  have hz_sq_ge : (tensorLInfNormOn μ ζ) ^ (-2 : ℤ) * ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have hsq : ((tensorLInfNormOn μ ζ)⁻¹ * ‖y‖) ^ 2 ≤ ‖z‖ ^ 2 :=
      (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hζ_plus_pos.le) (norm_nonneg y))
        (norm_nonneg z)).mpr hz_ge
    simpa [zpow_neg, zpow_two, inv_pow, mul_pow] using hsq
  have hconj :
      Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (ζ x *ᵥ z.ofLp)⟫_ℂ) =
        Complex.re (Complex.exp (Complex.I * (-θ : ℝ)) * ⟪y, toVecC ((ζ x)⁻¹ *ᵥ y.ofLp)⟫_ℂ) := by
    rw [hact]
    have hinner : ⟪z, y⟫_ℂ = star ⟪y, toVecC ((ζ x)⁻¹ *ᵥ y.ofLp)⟫_ℂ := by simp [z, inner_conj_symm]
    have hexp : Complex.exp (Complex.I * θ) = star (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) := by
      rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I, mul_neg]
    rw [hinner, hexp, ← star_mul, RCLike.star_def, Complex.conj_re, mul_comm]
  calc
    (ζ_minus * (tensorLInfNormOn μ ζ) ^ (-2 : ℤ)) * ‖y‖ ^ 2 =
        ζ_minus * ((tensorLInfNormOn μ ζ) ^ (-2 : ℤ) * ‖y‖ ^ 2) := by ring
    _ ≤ ζ_minus * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hz_sq_ge hdir.1.le
    _ ≤ Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (ζ x *ᵥ z.ofLp)⟫_ℂ) := hcoer z
    _ = Complex.re (Complex.exp (Complex.I * (-θ : ℝ)) * ⟪y, toVecC ((ζ x)⁻¹ *ᵥ y.ofLp)⟫_ℂ) :=
        hconj

/-- The pointwise inverse of an elliptic tensor field is elliptic when `μ ≠ 0` and `0 < d`. -/
lemma isEllipticTensorOn_inv {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d)
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hζ : IsEllipticTensorOn μ ζ) :
    IsEllipticTensorOn μ (fun x ↦ (ζ x)⁻¹) := by
  obtain ⟨θ, ζ_minus, hdir⟩ := hζ.2
  exact ⟨memTensorLInfOn_inv_of_isEllipticTensorOn hζ, -θ, _,
    isEllipticityDirectionWithOn_inv hμ hd hζ.1 hdir⟩

/-- Characterization of ellipticity directions of `ζ⁻¹` in terms of `ζ`. -/
lemma isEllipticityDirectionOn_inv_iff {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d)
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hζ : IsEllipticTensorOn μ ζ) (θ : ℝ) :
    IsEllipticityDirectionOn μ (fun x ↦ (ζ x)⁻¹) θ ↔ IsEllipticityDirectionOn μ ζ (-θ) := by
  constructor
  · rintro ⟨c, hc⟩
    have hinv_dir := isEllipticityDirectionWithOn_inv hμ hd
      (memTensorLInfOn_inv_of_isEllipticTensorOn hζ) hc
    have hae : (fun x ↦ (ζ x)⁻¹⁻¹) =ᵐ[μ] ζ := by
      filter_upwards [ae_isUnit_of_isEllipticTensorOn hζ] with x hx
      cases hx.nonempty_invertible
      exact Matrix.inv_inv_of_invertible (ζ x)
    exact ⟨_, (isEllipticityDirectionWithOn_congr_ae hae).mp hinv_dir⟩
  · rintro ⟨c, hc⟩
    have hdir := isEllipticityDirectionWithOn_inv hμ hd hζ.1 hc
    rw [neg_neg] at hdir
    exact ⟨_, hdir⟩

/-- Membership characterization for `thetaSetOn μ (fun x ↦ (ζ x)⁻¹)`. -/
lemma mem_thetaSetOn_inv_iff {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d)
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hζ : IsEllipticTensorOn μ ζ) {θ : ℝ} :
    θ ∈ thetaSetOn μ (fun x ↦ (ζ x)⁻¹) ↔ -θ ∈ thetaSetOn μ ζ := by
  simp only [mem_thetaSetOn_iff, Set.mem_Icc]
  rw [isEllipticityDirectionOn_inv_iff hμ hd hζ]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩

/-- Equality `thetaSetOn μ ζ⁻¹ = -thetaSetOn μ ζ` when `μ ≠ 0` and `0 < d`. -/
lemma thetaSetOn_inv {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d)
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hζ : IsEllipticTensorOn μ ζ) :
    thetaSetOn μ (fun x ↦ (ζ x)⁻¹) = Neg.neg '' thetaSetOn μ ζ := by
  ext θ
  constructor
  · intro hθ; exact ⟨-θ, (mem_thetaSetOn_inv_iff hμ hd hζ).mp hθ, neg_neg θ⟩
  · rintro ⟨φ, hφ, rfl⟩; exact (mem_thetaSetOn_inv_iff hμ hd hζ).mpr (by simpa using hφ)

private lemma exp_I_mul_add_pi (θ : ℝ) :
    Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * θ) := by
  push_cast
  rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  ring

private lemma exp_I_mul_sub_pi (θ : ℝ) :
    Complex.exp (Complex.I * ((θ - Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * θ) := by
  push_cast
  rw [mul_sub, Complex.exp_sub, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  ring

/-- Negation shifts ellipticity directions by $+\pi$ without changing the coercivity constant. -/
lemma isEllipticityDirectionWithOn_neg {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ}
    (h : IsEllipticityDirectionWithOn μ Ξ θ ξ_minus) :
    IsEllipticityDirectionWithOn μ (-Ξ) (θ + Real.pi) ξ_minus := by
  refine ⟨h.1, h.2.mono fun x hx z ↦ ?_⟩
  have hneg : Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) *
      ⟪z, toVecC ((-Ξ) x *ᵥ z.ofLp)⟫_ℂ =
      Complex.exp (Complex.I * θ) * ⟪z, toVecC (Ξ x *ᵥ z.ofLp)⟫_ℂ := by
    rw [exp_I_mul_add_pi]
    change -Complex.exp (Complex.I * θ) * ⟪z, toVecC ((-Ξ x) *ᵥ z.ofLp)⟫_ℂ = _
    rw [Matrix.neg_mulVec, toVecC_neg, inner_neg_right]; ring
  have hxz := hx z
  rw [← hneg] at hxz
  exact hxz

/-- Negation shifts ellipticity directions by $-\pi$ without changing the coercivity constant. -/
lemma isEllipticityDirectionWithOn_neg_sub_pi {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ}
    (h : IsEllipticityDirectionWithOn μ Ξ θ ξ_minus) :
    IsEllipticityDirectionWithOn μ (-Ξ) (θ - Real.pi) ξ_minus := by
  refine ⟨h.1, h.2.mono fun x hx z ↦ ?_⟩
  have hneg : Complex.exp (Complex.I * ((θ - Real.pi : ℝ) : ℂ)) *
      ⟪z, toVecC ((-Ξ) x *ᵥ z.ofLp)⟫_ℂ =
      Complex.exp (Complex.I * θ) * ⟪z, toVecC (Ξ x *ᵥ z.ofLp)⟫_ℂ := by
    rw [exp_I_mul_sub_pi]
    change -Complex.exp (Complex.I * θ) * ⟪z, toVecC ((-Ξ x) *ᵥ z.ofLp)⟫_ℂ = _
    rw [Matrix.neg_mulVec, toVecC_neg, inner_neg_right]; ring
  have hxz := hx z
  rw [← hneg] at hxz
  exact hxz

/-- Equivalence for ellipticity directions of `-Ξ` at `θ` in terms of `Ξ` at `θ + π`. -/
lemma isEllipticityDirectionWithOn_neg_iff {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ξ_minus : ℝ} :
    IsEllipticityDirectionWithOn μ (-Ξ) θ ξ_minus ↔
      IsEllipticityDirectionWithOn μ Ξ (θ + Real.pi) ξ_minus := by
  constructor
  · intro h; have h1 := isEllipticityDirectionWithOn_neg h; rwa [neg_neg] at h1
  · intro h; simpa [add_sub_cancel_right] using isEllipticityDirectionWithOn_neg_sub_pi h

/-- Equivalence of ellipticity directions for `-Ξ` at angle `θ`. -/
lemma isEllipticityDirectionOn_neg_iff {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ : ℝ} :
    IsEllipticityDirectionOn μ (-Ξ) θ ↔ IsEllipticityDirectionOn μ Ξ (θ + Real.pi) :=
  exists_congr fun _ ↦ isEllipticityDirectionWithOn_neg_iff

/-- Negation preserves tensor ellipticity. -/
lemma isEllipticTensorOn_neg_iff {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} :
    IsEllipticTensorOn μ (-Ξ) ↔ IsEllipticTensorOn μ Ξ := by
  refine and_congr memTensorLInfOn_neg ⟨?_, ?_⟩
  · rintro ⟨θ, hθ⟩; exact ⟨θ + Real.pi, isEllipticityDirectionOn_neg_iff.mp hθ⟩
  · rintro ⟨θ, hθ⟩; exact ⟨θ - Real.pi, isEllipticityDirectionOn_neg_iff.mpr (by simpa using hθ)⟩

/-- Membership characterization for `thetaSetOn μ (-Ξ)`. -/
lemma mem_thetaSetOn_neg_iff {μ : Measure Euclid3} {d : ℕ}
    {Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ : ℝ} :
    θ ∈ thetaSetOn μ (-Ξ) ↔
      θ ∈ Set.Icc (-Real.pi) Real.pi ∧ IsEllipticityDirectionOn μ Ξ (θ + Real.pi) := by
  simp [isEllipticityDirectionOn_neg_iff]

/-- Description of `thetaSetOn μ (-Ξ)` as `{θ ∈ [-π, π] | IsEllipticityDirectionOn μ Ξ (θ + π)}`. -/
lemma thetaSetOn_neg {μ : Measure Euclid3} {d : ℕ} (Ξ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) :
    thetaSetOn μ (-Ξ) =
      {θ ∈ Set.Icc (-Real.pi) Real.pi | IsEllipticityDirectionOn μ Ξ (θ + Real.pi)} := by
  ext θ; exact mem_thetaSetOn_neg_iff

/-- Negated inverse `-ζ⁻¹` satisfies the ellipticity condition at angle `π - θ` with constant
`ζ_minus * (tensorLInfNormOn μ ζ) ^ (-2 : ℤ)` when `μ ≠ 0` and `0 < d`. -/
lemma isEllipticityDirectionWithOn_neg_inv {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ}
    (hd : 0 < d) {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ζ_minus : ℝ}
    (hmem : MemTensorLInfOn μ ζ) (hdir : IsEllipticityDirectionWithOn μ ζ θ ζ_minus) :
    IsEllipticityDirectionWithOn μ (fun x ↦ -(ζ x)⁻¹) (Real.pi - θ)
      (ζ_minus * (tensorLInfNormOn μ ζ) ^ (-2 : ℤ)) := by
  have h2 := isEllipticityDirectionWithOn_neg (isEllipticityDirectionWithOn_inv hμ hd hmem hdir)
  have hfn : -(fun x ↦ (ζ x)⁻¹) = fun x ↦ -(ζ x)⁻¹ := rfl
  have hang : -θ + Real.pi = Real.pi - θ := by ring
  rwa [hfn, hang] at h2

/-- Equivalence for ellipticity directions of `-ζ⁻¹` at `θ` in terms of `ζ` at `π - θ`. -/
lemma isEllipticityDirectionOn_neg_inv_iff {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ}
    (hd : 0 < d) {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hζ : IsEllipticTensorOn μ ζ)
    (θ : ℝ) :
    IsEllipticityDirectionOn μ (fun x ↦ -(ζ x)⁻¹) θ ↔
      IsEllipticityDirectionOn μ ζ (Real.pi - θ) := by
  change IsEllipticityDirectionOn μ (-(fun x ↦ (ζ x)⁻¹)) θ ↔ _
  rw [isEllipticityDirectionOn_neg_iff, isEllipticityDirectionOn_inv_iff hμ hd hζ]
  have hper : -(θ + Real.pi) + 2 * Real.pi * ((1 : ℤ) : ℝ) = Real.pi - θ := by push_cast; ring
  rw [← isEllipticityDirectionOn_add_two_pi_mul_int_iff (1 : ℤ), hper]

/-- The negated inverse `-ζ⁻¹` is an elliptic tensor field when `μ ≠ 0` and `0 < d`. -/
lemma isEllipticTensorOn_neg_inv {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ} (hd : 0 < d)
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hζ : IsEllipticTensorOn μ ζ) :
    IsEllipticTensorOn μ (fun x ↦ -(ζ x)⁻¹) :=
  isEllipticTensorOn_neg_iff.mpr (isEllipticTensorOn_inv hμ hd hζ)

end InversionAndNegation

section ComplexScaling

/-- Complex scaling preserves $L^\infty(\mu)$ membership. -/
lemma memTensorLInfOn_smul {μ : Measure Euclid3} {d : ℕ} (α : ℂ)
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hζ : MemTensorLInfOn μ ζ) :
    MemTensorLInfOn μ (fun x ↦ α • ζ x) := by
  refine ⟨hζ.1.const_smul α, ?_⟩
  have hnorm : (fun x ↦ (‖α • ζ x‖₊ : ℝ≥0∞)) =
      fun x ↦ (‖α‖₊ : ℝ≥0∞) * (‖ζ x‖₊ : ℝ≥0∞) := by ext x; simp [nnNorm_smul]
  rw [hnorm, ENNReal.essSup_const_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hζ.2

/-- Complex scaling scales `tensorLInfNormOn` by `‖α‖`. -/
lemma tensorLInfNormOn_smul (μ : Measure Euclid3) {d : ℕ} (α : ℂ)
    (ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ) :
    tensorLInfNormOn μ (fun x ↦ α • ζ x) = ‖α‖ * tensorLInfNormOn μ ζ := by
  unfold tensorLInfNormOn
  have hnorm : (fun x ↦ (‖α • ζ x‖₊ : ℝ≥0∞)) =
      fun x ↦ (‖α‖₊ : ℝ≥0∞) * (‖ζ x‖₊ : ℝ≥0∞) := by ext x; simp [nnNorm_smul]
  rw [hnorm, ENNReal.essSup_const_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm]

private lemma exp_sub_arg_mul_self (α : ℂ) (θ : ℝ) :
    Complex.exp (Complex.I * ((θ - Complex.arg α : ℝ) : ℂ)) * α =
      (‖α‖ : ℂ) * Complex.exp (Complex.I * θ) := by
  have h1 : Complex.exp (Complex.I * ((θ - Complex.arg α : ℝ) : ℂ)) * α =
      (‖α‖ : ℂ) * Complex.exp (Complex.I * θ) *
        (Complex.exp (-(Complex.I * Complex.arg α)) * Complex.exp (Complex.I * Complex.arg α)) := by
    push_cast; conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I α]
    rw [mul_sub, sub_eq_add_neg, Complex.exp_add, mul_comm (Complex.arg α : ℂ) Complex.I]; ring
  rwa [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at h1

/-- Scaling an elliptic tensor field by `α ≠ 0` shifts the angle by `-Complex.arg α` and scales
the coercivity constant by `‖α‖`. -/
lemma isEllipticityDirectionWithOn_smul {μ : Measure Euclid3} {d : ℕ}
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {α : ℂ} (hα : α ≠ 0) {θ ζ_minus : ℝ}
    (hdir : IsEllipticityDirectionWithOn μ ζ θ ζ_minus) :
    IsEllipticityDirectionWithOn μ (fun x ↦ α • ζ x) (θ - Complex.arg α) (‖α‖ * ζ_minus) := by
  refine ⟨mul_pos (norm_pos_iff.mpr hα) hdir.1, hdir.2.mono fun x hx z ↦ ?_⟩
  have hmul : Complex.exp (Complex.I * ((θ - Complex.arg α : ℝ) : ℂ)) *
      ⟪z, toVecC ((α • ζ x) *ᵥ z.ofLp)⟫_ℂ =
      (‖α‖ : ℂ) * (Complex.exp (Complex.I * θ) * ⟪z, toVecC (ζ x *ᵥ z.ofLp)⟫_ℂ) := by
    rw [Matrix.smul_mulVec, toVecC_smul, inner_smul_right, ← mul_assoc, exp_sub_arg_mul_self]; ring
  rw [hmul, Complex.re_ofReal_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx z) (norm_nonneg α)

/-- Characterization of ellipticity direction under nonzero complex scaling. -/
lemma isEllipticityDirectionOn_smul_iff {μ : Measure Euclid3} {d : ℕ}
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {α : ℂ} (hα : α ≠ 0) (θ : ℝ) :
    IsEllipticityDirectionOn μ (fun x ↦ α • ζ x) (θ - Complex.arg α) ↔
      IsEllipticityDirectionOn μ ζ θ := by
  constructor
  · rintro ⟨c, hc, hae⟩
    refine ⟨c / ‖α‖, div_pos hc (norm_pos_iff.mpr hα), hae.mono fun x hx z ↦ ?_⟩
    have hxz := hx z
    have hmul : Complex.exp (Complex.I * ((θ - Complex.arg α : ℝ) : ℂ)) *
        ⟪z, toVecC ((α • ζ x) *ᵥ z.ofLp)⟫_ℂ =
        (‖α‖ : ℂ) * (Complex.exp (Complex.I * θ) * ⟪z, toVecC (ζ x *ᵥ z.ofLp)⟫_ℂ) := by
      rw [Matrix.smul_mulVec, toVecC_smul, inner_smul_right, ← mul_assoc, exp_sub_arg_mul_self]
      ring
    rw [hmul, Complex.re_ofReal_mul] at hxz
    rw [div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.mpr hα)]
    linarith [hxz]
  · rintro ⟨c, hc⟩; exact ⟨‖α‖ * c, isEllipticityDirectionWithOn_smul hα hc⟩

/-- Scaling by a nonzero complex number preserves tensor ellipticity. -/
lemma isEllipticTensorOn_smul {μ : Measure Euclid3} {d : ℕ} {α : ℂ} (hα : α ≠ 0)
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hζ : IsEllipticTensorOn μ ζ) :
    IsEllipticTensorOn μ (fun x ↦ α • ζ x) := by
  obtain ⟨θ, ζ_minus, hdir⟩ := hζ.2
  exact ⟨memTensorLInfOn_smul α hζ.1, θ - Complex.arg α, _,
    isEllipticityDirectionWithOn_smul hα hdir⟩

end ComplexScaling

section Eigenvalues

/-- The angular half-plane margin $\eta := \pi/2 - \arccos(\zeta_- / \zeta_+)$ lies in $(0, \pi/2]$
when `μ ≠ 0` and `0 < d`. -/
lemma eta_mem_Ioc_of_isEllipticityDirectionWithOn {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ}
    (hd : 0 < d) {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ζ_minus : ℝ}
    (hmem : MemTensorLInfOn μ ζ) (hdir : IsEllipticityDirectionWithOn μ ζ θ ζ_minus) :
    Real.pi / 2 - Real.arccos (ζ_minus / tensorLInfNormOn μ ζ) ∈ Set.Ioc 0 (Real.pi / 2) := by
  have hle := le_tensorLInfNormOn_of_isEllipticityDirectionWithOn hμ hd hmem hdir
  have hpos : 0 < tensorLInfNormOn μ ζ := hdir.1.trans_le hle
  have harccos_lt := Real.arccos_lt_pi_div_two.mpr (div_pos hdir.1 hpos)
  exact ⟨sub_pos.mpr harccos_lt, sub_le_self _ (Real.arccos_nonneg _)⟩

private lemma abs_le_of_cos_le_cos_of_abs_le_pi {ψ δ : ℝ}
    (hψ : ψ ∈ Set.Icc (-Real.pi) Real.pi) (hδ : δ ∈ Set.Icc 0 Real.pi)
    (hcos : Real.cos δ ≤ Real.cos ψ) : ψ ∈ Set.Icc (-δ) δ := by
  rcases le_total 0 ψ with h0 | h0
  · exact ⟨(neg_nonpos.mpr hδ.1).trans h0,
      (Real.strictAntiOn_cos.le_iff_ge hδ ⟨h0, hψ.2⟩).mp hcos⟩
  · have hneg : -ψ ∈ Set.Icc 0 Real.pi := ⟨neg_nonneg.mpr h0, by linarith [hψ.1]⟩
    have hcos_neg : Real.cos δ ≤ Real.cos (-ψ) := by simpa [Real.cos_neg] using hcos
    have hle : -ψ ≤ δ := (Real.strictAntiOn_cos.le_iff_ge hδ hneg).mp hcos_neg
    exact ⟨by linarith, h0.trans hδ.1⟩

/-- Half-plane, modulus, and angular sector localization for eigenvalues of an elliptic tensor
field almost everywhere when `μ ≠ 0` and `0 < d`. -/
lemma eigenvalue_bounds_of_isEllipticityDirectionWithOn {μ : Measure Euclid3} (hμ : μ ≠ 0) {d : ℕ}
    (hd : 0 < d) {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ζ_minus : ℝ}
    (hmem : MemTensorLInfOn μ ζ) (hdir : IsEllipticityDirectionWithOn μ ζ θ ζ_minus) :
    let η : ℝ := Real.pi / 2 - Real.arccos (ζ_minus / tensorLInfNormOn μ ζ)
    η ∈ Set.Ioc 0 (Real.pi / 2) ∧
      ∀ᵐ x ∂μ, ∀ (lam : ℂ) (v : EuclideanSpace ℂ (Fin d)),
        v ≠ 0 → ζ x *ᵥ v.ofLp = lam • v.ofLp →
          ζ_minus ≤ (Complex.exp (Complex.I * θ) * lam).re ∧
          ζ_minus ≤ ‖lam‖ ∧
          ‖lam‖ ≤ tensorLInfNormOn μ ζ ∧
          ∃ n : ℤ, θ + Complex.arg lam ∈
            Set.Icc (2 * (n : ℝ) * Real.pi - (Real.pi / 2 - η))
              (2 * (n : ℝ) * Real.pi + (Real.pi / 2 - η)) := by
  intro η
  have hη := eta_mem_Ioc_of_isEllipticityDirectionWithOn hμ hd hmem hdir
  refine ⟨hη, ?_⟩
  have hle_top := le_tensorLInfNormOn_of_isEllipticityDirectionWithOn hμ hd hmem hdir
  have hpos_top : 0 < tensorLInfNormOn μ ζ := hdir.1.trans_le hle_top
  filter_upwards [ae_norm_le_tensorLInfNormOn hmem, hdir.2] with x hnorm hcoer lam v hv heig
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
  have hact : toVecC (ζ x *ᵥ v.ofLp) = lam • v := by
    apply WithLp.ofLp_injective; simpa using heig
  have hupper : ‖lam‖ ≤ tensorLInfNormOn μ ζ := by
    have hmul : ‖lam‖ * ‖v‖ ≤ tensorLInfNormOn μ ζ * ‖v‖ := by
      calc
        ‖lam‖ * ‖v‖ = ‖lam • v‖ := (norm_smul lam v).symm
        _ = ‖toVecC (ζ x *ᵥ v.ofLp)‖ := by rw [hact]
        _ ≤ ‖ζ x‖ * ‖v‖ := norm_toVecC_mulVec_le (ζ x) v
        _ ≤ tensorLInfNormOn μ ζ * ‖v‖ := mul_le_mul_of_nonneg_right hnorm hv_pos.le
    exact le_of_mul_le_mul_right hmul hv_pos
  have hre_ge : ζ_minus ≤ (Complex.exp (Complex.I * θ) * lam).re := by
    have hcoer_v := hcoer v
    have hinner : ⟪v, toVecC (ζ x *ᵥ v.ofLp)⟫_ℂ = lam * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [hact, inner_smul_right, inner_self_eq_norm_sq_to_K]; simp
    have hexp_re : Complex.re (Complex.exp (Complex.I * θ) * ⟪v, toVecC (ζ x *ᵥ v.ofLp)⟫_ℂ) =
        ‖v‖ ^ 2 * (Complex.exp (Complex.I * θ) * lam).re := by
      rw [hinner]
      have hcomm : Complex.exp (Complex.I * θ) * (lam * ((‖v‖ ^ 2 : ℝ) : ℂ)) =
          ((‖v‖ ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * θ) * lam) := by ring
      rw [hcomm, Complex.re_ofReal_mul]
    rw [hexp_re] at hcoer_v
    exact le_of_mul_le_mul_right (by linarith [hcoer_v]) hv_sq_pos
  have hnorm_ge : ζ_minus ≤ ‖lam‖ := by
    calc
      ζ_minus ≤ (Complex.exp (Complex.I * θ) * lam).re := hre_ge
      _ ≤ ‖Complex.exp (Complex.I * θ) * lam‖ := Complex.re_le_norm _
      _ = ‖lam‖ := by rw [norm_mul, norm_exp_I_mul_real, one_mul]
  have hlam_pos : 0 < ‖lam‖ := hdir.1.trans_le hnorm_ge
  refine ⟨hre_ge, hnorm_ge, hupper, ?_⟩
  have hexp_re_lam :
      (Complex.exp (Complex.I * θ) * lam).re = ‖lam‖ * Real.cos (θ + Complex.arg lam) := by
    have h1 : Complex.exp (Complex.I * θ) * lam =
        ((‖lam‖ : ℂ) * Complex.exp (((θ + Complex.arg lam : ℝ) : ℂ) * Complex.I)) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I lam]
      push_cast; rw [mul_comm Complex.I (θ : ℂ), add_mul, Complex.exp_add]; ring
    rw [h1, Complex.re_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
  have hcos_ge : ζ_minus / tensorLInfNormOn μ ζ ≤ Real.cos (θ + Complex.arg lam) := by
    have hcos_ge_lam : ζ_minus / ‖lam‖ ≤ Real.cos (θ + Complex.arg lam) := by
      rw [div_le_iff₀ hlam_pos, mul_comm, ← hexp_re_lam]; exact hre_ge
    exact (div_le_div_of_nonneg_left hdir.1.le hlam_pos hupper).trans hcos_ge_lam
  let δ : ℝ := Real.pi / 2 - η
  have hδ_eq : δ = Real.arccos (ζ_minus / tensorLInfNormOn μ ζ) := by dsimp [δ, η]; ring
  have hδ_mem : δ ∈ Set.Icc 0 Real.pi := by
    rw [hδ_eq]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_δ : Real.cos δ ≤ Real.cos (θ + Complex.arg lam) := by
    rw [hδ_eq, Real.cos_arccos (by linarith [div_pos hdir.1 hpos_top])
      ((div_le_one hpos_top).mpr hle_top)]
    exact hcos_ge
  obtain ⟨m, hm⟩ := exists_mem_Icc_pi_sub_add_two_pi_mul_int (θ + Complex.arg lam)
  let n : ℤ := -m
  have hψ_eq : θ + Complex.arg lam - 2 * (n : ℝ) * Real.pi =
      θ + Complex.arg lam + 2 * Real.pi * (m : ℝ) := by dsimp [n]; push_cast; ring
  have hcos_ψ : Real.cos δ ≤ Real.cos (θ + Complex.arg lam - 2 * (n : ℝ) * Real.pi) := by
    have hper : Real.cos (θ + Complex.arg lam - 2 * (n : ℝ) * Real.pi) =
        Real.cos (θ + Complex.arg lam) := by
      have heq : θ + Complex.arg lam - 2 * (n : ℝ) * Real.pi =
          θ + Complex.arg lam - (n : ℝ) * (2 * Real.pi) := by ring
      rw [heq, Real.cos_sub_int_mul_two_pi]
    rwa [hper]
  have hψ_Icc := abs_le_of_cos_le_cos_of_abs_le_pi (by rwa [← hψ_eq] at hm) hδ_mem hcos_ψ
  dsimp only [δ] at hψ_Icc
  exact ⟨n, by constructor <;> linarith [hψ_Icc.1, hψ_Icc.2]⟩

/-- Algebraic-spectrum variant of eigenvalue localization when `μ ≠ 0` and `0 < d`. -/
lemma eigenvalue_spectrum_bounds_of_isEllipticityDirectionWithOn {μ : Measure Euclid3} (hμ : μ ≠ 0)
    {d : ℕ} (hd : 0 < d) {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ζ_minus : ℝ}
    (hmem : MemTensorLInfOn μ ζ) (hdir : IsEllipticityDirectionWithOn μ ζ θ ζ_minus) :
    let η : ℝ := Real.pi / 2 - Real.arccos (ζ_minus / tensorLInfNormOn μ ζ)
    η ∈ Set.Ioc 0 (Real.pi / 2) ∧
      ∀ᵐ x ∂μ, ∀ lam ∈ spectrum ℂ (ζ x),
        ζ_minus ≤ (Complex.exp (Complex.I * θ) * lam).re ∧
        ζ_minus ≤ ‖lam‖ ∧
        ‖lam‖ ≤ tensorLInfNormOn μ ζ ∧
        ∃ n : ℤ, θ + Complex.arg lam ∈
          Set.Icc (2 * (n : ℝ) * Real.pi - (Real.pi / 2 - η))
            (2 * (n : ℝ) * Real.pi + (Real.pi / 2 - η)) := by
  intro η
  obtain ⟨hη, hae⟩ := eigenvalue_bounds_of_isEllipticityDirectionWithOn hμ hd hmem hdir
  refine ⟨hη, hae.mono fun x hx lam hlam ↦ ?_⟩
  have hnu : ¬ IsUnit (lam • (1 : Matrix (Fin d) (Fin d) ℂ) - ζ x) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hlam
  have hninj : ¬ Function.Injective (Matrix.mulVecLin (lam • 1 - ζ x)) :=
    mt (fun h ↦ Matrix.mulVec_surjective_iff_isUnit.mp
      (LinearMap.injective_iff_surjective.mp h)) hnu
  rw [injective_iff_map_eq_zero] at hninj
  push Not at hninj
  obtain ⟨v, hveq, hv0⟩ := hninj
  have heig : ζ x *ᵥ (toVecC v).ofLp = lam • (toVecC v).ofLp := by
    have hv' : (lam • (1 : Matrix (Fin d) (Fin d) ℂ) - ζ x) *ᵥ v = 0 := hveq
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv'
    simpa using hv'.symm
  exact hx lam (toVecC v) (fun h ↦ hv0 (congrArg WithLp.ofLp h)) heig

end Eigenvalues

section L2Coercivity

/-- For `ζ ∈ L^∞(μ)` and `u ∈ L^2(μ)`, `x ↦ toVecC (ζ x *ᵥ (u x).ofLp)` belongs to `L^2(μ)`
with bounded $L^2$ norm. -/
lemma memLp_toVecC_mulVec_of_memTensorLInfOn {μ : Measure Euclid3} {d : ℕ}
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hmem : MemTensorLInfOn μ ζ)
    (u : Lp (EuclideanSpace ℂ (Fin d)) 2 μ) :
    MemLp (fun x ↦ toVecC (ζ x *ᵥ (u x).ofLp)) 2 μ ∧
      eLpNorm (fun x ↦ toVecC (ζ x *ᵥ (u x).ofLp)) 2 μ ≤
        ENNReal.ofReal (tensorLInfNormOn μ ζ) * eLpNorm u 2 μ := by
  have haes : AEStronglyMeasurable (fun x ↦ toVecC (ζ x *ᵥ (u x).ofLp)) μ :=
    Matrix.continuous_uncurry_toEuclideanCLM.comp_aestronglyMeasurable
      (hmem.1.prodMk (Lp.aestronglyMeasurable u))
  let c : ℝ≥0 := ⟨tensorLInfNormOn μ ζ, tensorLInfNormOn_nonneg μ ζ⟩
  have hae_nn : ∀ᵐ x ∂μ, ‖toVecC (ζ x *ᵥ (u x).ofLp)‖₊ ≤ c * ‖u x‖₊ := by
    filter_upwards [ae_norm_le_tensorLInfNormOn hmem] with x hx
    exact (norm_toVecC_mulVec_le (ζ x) (u x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg (u x)))
  have hle : eLpNorm (fun x ↦ toVecC (ζ x *ᵥ (u x).ofLp)) 2 μ ≤
      ENNReal.ofReal (tensorLInfNormOn μ ζ) * eLpNorm u 2 μ := by
    have hmul := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul haes hae_nn 2
    rw [ENNReal.smul_def, ← ENNReal.ofReal_coe_nnreal] at hmul
    exact hmul
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u)), hle⟩

/-- For `ζ ∈ L^∞(μ)` and `u, v ∈ L^2(μ)`, `x ↦ ⟪v x, toVecC (ζ x *ᵥ (u x).ofLp)⟫_ℂ` is
`μ`-integrable. -/
lemma integrable_inner_mulVec_of_memTensorLInfOn {μ : Measure Euclid3} {d : ℕ}
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hmem : MemTensorLInfOn μ ζ)
    (u v : Lp (EuclideanSpace ℂ (Fin d)) 2 μ) :
    Integrable (fun x ↦ ⟪v x, toVecC (ζ x *ᵥ (u x).ofLp)⟫_ℂ) μ := by
  obtain ⟨hmem_w, _⟩ := memLp_toVecC_mulVec_of_memTensorLInfOn hmem u
  let w : Lp (EuclideanSpace ℂ (Fin d)) 2 μ := hmem_w.toLp _
  refine (L2.integrable_inner (𝕜 := ℂ) v w).congr ?_
  filter_upwards [MemLp.coeFn_toLp hmem_w] with x hx
  simp [w, hx]

/-- Cauchy–Schwarz $L^2$ upper bound for the tensor sesquilinear integral. -/
lemma norm_integral_inner_mulVec_le {μ : Measure Euclid3} {d : ℕ}
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hmem : MemTensorLInfOn μ ζ)
    (u v : Lp (EuclideanSpace ℂ (Fin d)) 2 μ) :
    ‖∫ x, ⟪v x, toVecC (ζ x *ᵥ (u x).ofLp)⟫_ℂ ∂μ‖ ≤ tensorLInfNormOn μ ζ * ‖u‖ * ‖v‖ := by
  obtain ⟨hmem_w, hnorm_w⟩ := memLp_toVecC_mulVec_of_memTensorLInfOn hmem u
  let w : Lp (EuclideanSpace ℂ (Fin d)) 2 μ := hmem_w.toLp _
  have hint_eq : ∫ x, ⟪v x, toVecC (ζ x *ᵥ (u x).ofLp)⟫_ℂ ∂μ = ⟪v, w⟫_ℂ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((MemLp.coeFn_toLp hmem_w).mono fun x hx ↦ by simp [w, hx])
  have hw_le : ‖w‖ ≤ tensorLInfNormOn μ ζ * ‖u‖ := by
    rw [Lp.norm_toLp]
    have he := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hnorm_w
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (tensorLInfNormOn_nonneg μ ζ),
      ← Lp.norm_def] using he
  calc
    ‖∫ x, ⟪v x, toVecC (ζ x *ᵥ (u x).ofLp)⟫_ℂ ∂μ‖ = ‖⟪v, w⟫_ℂ‖ := by rw [hint_eq]
    _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm v w
    _ ≤ ‖v‖ * (tensorLInfNormOn μ ζ * ‖u‖) := mul_le_mul_of_nonneg_left hw_le (norm_nonneg v)
    _ = tensorLInfNormOn μ ζ * ‖u‖ * ‖v‖ := by ring

/-- $L^2$ coercivity lower bound for an elliptic tensor field. -/
lemma re_exp_mul_integral_inner_mulVec_ge {μ : Measure Euclid3} {d : ℕ}
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ζ_minus : ℝ} (hmem : MemTensorLInfOn μ ζ)
    (hdir : IsEllipticityDirectionWithOn μ ζ θ ζ_minus)
    (v : Lp (EuclideanSpace ℂ (Fin d)) 2 μ) :
    ζ_minus * ‖v‖ ^ 2 ≤ Complex.re (Complex.exp (Complex.I * θ) *
      ∫ x, ⟪v x, toVecC (ζ x *ᵥ (v x).ofLp)⟫_ℂ ∂μ) := by
  have hint_rot : Integrable
      (fun x ↦ Complex.exp (Complex.I * θ) * ⟪v x, toVecC (ζ x *ᵥ (v x).ofLp)⟫_ℂ) μ :=
    (integrable_inner_mulVec_of_memTensorLInfOn hmem v v).const_mul _
  have hint_re :
      Complex.re (Complex.exp (Complex.I * θ) * ∫ x, ⟪v x, toVecC (ζ x *ᵥ (v x).ofLp)⟫_ℂ ∂μ) =
        ∫ x, Complex.re (Complex.exp (Complex.I * θ) *
          ⟪v x, toVecC (ζ x *ᵥ (v x).ofLp)⟫_ℂ) ∂μ := by
    rw [← integral_const_mul]
    exact (integral_re hint_rot).symm
  have hint_norm_sq : ∫ x, ζ_minus * ‖v x‖ ^ 2 ∂μ = ζ_minus * ‖v‖ ^ 2 := by
    have hnorm_v : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
      have hre : ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ := norm_sq_eq_re_inner v
      rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow])
    rw [integral_const_mul, ← hnorm_v]
  rw [← hint_norm_sq, hint_re]
  exact integral_mono_ae ((Lp.memLp v).norm.integrable_sq.const_mul ζ_minus) hint_rot.re
    (hdir.2.mono fun x hx ↦ hx (v x))

/-- $L^2$ quadratic form upper bound `‖(ζ v, v)‖ ≤ ‖ζ‖_{L^\infty} ‖v‖^2`. -/
lemma norm_integral_inner_mulVec_self_le {μ : Measure Euclid3} {d : ℕ}
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} (hmem : MemTensorLInfOn μ ζ)
    (v : Lp (EuclideanSpace ℂ (Fin d)) 2 μ) :
    ‖∫ x, ⟪v x, toVecC (ζ x *ᵥ (v x).ofLp)⟫_ℂ ∂μ‖ ≤ tensorLInfNormOn μ ζ * ‖v‖ ^ 2 := by
  simpa [sq, mul_assoc] using norm_integral_inner_mulVec_le hmem v v

/-- Full $L^2$ coercivity and boundedness chain for an elliptic tensor field. -/
lemma l2_coercivity_and_boundedness {μ : Measure Euclid3} {d : ℕ}
    {ζ : Euclid3 → Matrix (Fin d) (Fin d) ℂ} {θ ζ_minus : ℝ} (hmem : MemTensorLInfOn μ ζ)
    (hdir : IsEllipticityDirectionWithOn μ ζ θ ζ_minus)
    (v : Lp (EuclideanSpace ℂ (Fin d)) 2 μ) :
    ζ_minus * ‖v‖ ^ 2 ≤
      Complex.re (Complex.exp (Complex.I * θ) *
        ∫ x, ⟪v x, toVecC (ζ x *ᵥ (v x).ofLp)⟫_ℂ ∂μ) ∧
    Complex.re (Complex.exp (Complex.I * θ) *
        ∫ x, ⟪v x, toVecC (ζ x *ᵥ (v x).ofLp)⟫_ℂ ∂μ) ≤
      ‖∫ x, ⟪v x, toVecC (ζ x *ᵥ (v x).ofLp)⟫_ℂ ∂μ‖ ∧
    ‖∫ x, ⟪v x, toVecC (ζ x *ᵥ (v x).ofLp)⟫_ℂ ∂μ‖ ≤
      tensorLInfNormOn μ ζ * ‖v‖ ^ 2 := by
  refine ⟨re_exp_mul_integral_inner_mulVec_ge hmem hdir v, ?_,
    norm_integral_inner_mulVec_self_le hmem v⟩
  calc
    Complex.re (Complex.exp (Complex.I * θ) *
        ∫ x, ⟪v x, toVecC (ζ x *ᵥ (v x).ofLp)⟫_ℂ ∂μ) ≤
      ‖Complex.exp (Complex.I * θ) * ∫ x, ⟪v x, toVecC (ζ x *ᵥ (v x).ofLp)⟫_ℂ ∂μ‖ :=
      Complex.re_le_norm _
    _ = ‖∫ x, ⟪v x, toVecC (ζ x *ᵥ (v x).ofLp)⟫_ℂ ∂μ‖ := by
      rw [norm_mul, norm_exp_I_mul_real, one_mul]

end L2Coercivity

section Witnesses

private lemma restrict_ball_zero_one_ne_zero :
    volume.restrict (Metric.ball (0 : Euclid3) 1) ≠ 0 := by
  rw [ne_eq, Measure.restrict_eq_zero]
  exact (Metric.measure_ball_pos volume (0 : Euclid3) zero_lt_one).ne'

/-- Constant identity tensor on the unit ball belongs to $L^\infty$. -/
lemma memTensorLInf_ball_one :
    MemTensorLInf (Metric.ball (0 : Euclid3) 1) (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) :=
  memTensorLInfOn_const _ 1

/-- Constant identity tensor on the unit ball has $L^\infty$ norm equal to `1`. -/
lemma tensorLInfNorm_ball_one :
    tensorLInfNorm (Metric.ball (0 : Euclid3) 1) (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1 := by
  rw [tensorLInfNorm_def, tensorLInfNormOn_const restrict_ball_zero_one_ne_zero,
    l2_opNorm_one_eq_one (by norm_num)]

/-- Constant identity tensor on the unit ball satisfies ellipticity at `θ = 0` with constant `1`. -/
lemma isEllipticityDirectionWith_ball_one :
    IsEllipticityDirectionWith (Metric.ball (0 : Euclid3) 1)
      (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) 0 1 := by
  refine ⟨zero_lt_one, ae_of_all _ fun _ z ↦ ?_⟩
  have h1 : toVecC ((1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ z.ofLp) = z := by
    apply WithLp.ofLp_injective; simp
  rw [h1]
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

/-- Constant identity tensor on the unit ball is elliptic. -/
lemma isEllipticTensor_ball_one :
    IsEllipticTensor (Metric.ball (0 : Euclid3) 1) (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) :=
  ⟨memTensorLInf_ball_one, 0, 1, isEllipticityDirectionWith_ball_one⟩

/-- Zero belongs to the $\Theta$-set of the constant identity tensor on the unit ball. -/
lemma mem_thetaSet_ball_one_zero :
    (0 : ℝ) ∈ thetaSet (Metric.ball (0 : Euclid3) 1)
      (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) :=
  ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, 1, isEllipticityDirectionWith_ball_one⟩

/-- Non-Hermitian, non-normal upper-triangular $2 \times 2$ matrix witnessing general tensor
ellipticity beyond the normal/Hermitian regime. -/
def upperTriangular2x2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 2

/-- Definitional unfolding of `upperTriangular2x2`. -/
lemma upperTriangular2x2_def : upperTriangular2x2 = Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 2 := rfl

/-- Coordinate evaluation of `upperTriangular2x2`. -/
@[simp, grind =] lemma upperTriangular2x2_apply (i j : Fin 2) : upperTriangular2x2 i j =
    match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 2 := rfl

/-- `upperTriangular2x2` is not Hermitian. -/
lemma upperTriangular2x2_not_isHermitian : ¬ upperTriangular2x2.IsHermitian := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

/-- `upperTriangular2x2` is not normal. -/
lemma upperTriangular2x2_not_normal :
    upperTriangular2x2 * upperTriangular2x2ᴴ ≠ upperTriangular2x2ᴴ * upperTriangular2x2 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofNat] at h00

/-- `upperTriangular2x2` defines an elliptic $2 \times 2$ tensor field on the unit ball with
direction `0` and coercivity constant `3 / 2`. -/
lemma isEllipticityDirectionWith_ball_upperTriangular2x2 :
    IsEllipticityDirectionWith (Metric.ball (0 : Euclid3) 1) (fun _ ↦ upperTriangular2x2) 0
      (3 / 2) := by
  refine ⟨by norm_num, ae_of_all _ fun _ z ↦ ?_⟩
  have hre : Complex.re (Complex.exp (Complex.I * (0 : ℝ)) *
      ⟪z, toVecC (upperTriangular2x2 *ᵥ z.ofLp)⟫_ℂ) =
      2 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) + (z 1 * star (z 0)).re := by
    rw [inner_toVecC, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, dotProduct,
      Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      upperTriangular2x2_apply]
    have hz (k : Fin 2) : (2 * z.ofLp k * star (z.ofLp k)).re = 2 * ‖z k‖ ^ 2 := by
      have h : 2 * z.ofLp k * star (z.ofLp k) = ((2 * ‖z k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, mul_comm (z.ofLp k), Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [h, Complex.ofReal_re]
    simp only [Complex.add_re, add_mul, zero_mul, one_mul, zero_add]
    linarith [hz 0, hz 1]
  have hcross : -(z 1 * star (z 0)).re ≤ (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) / 2 := by
    have h1 : -(z 1 * star (z 0)).re ≤ ‖z 1 * star (z 0)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h2 : ‖z 1 * star (z 0)‖ = ‖z 0‖ * ‖z 1‖ := by
      rw [norm_mul, norm_star, mul_comm]
    exact h1.trans (h2.le.trans (by nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖)]))
  have hnorm_sq : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [hre, hnorm_sq]; linarith

/-- `upperTriangular2x2` defines an elliptic tensor field on the unit ball. -/
lemma isEllipticTensor_ball_upperTriangular2x2 :
    IsEllipticTensor (Metric.ball (0 : Euclid3) 1) (fun _ ↦ upperTriangular2x2) :=
  ⟨memTensorLInfOn_const _ upperTriangular2x2, 0, 3 / 2,
    isEllipticityDirectionWith_ball_upperTriangular2x2⟩

/-- The constant identity $3 \times 3$ tensor and `upperTriangular2x2` are simultaneously
elliptic on the unit ball. -/
lemma isSimultaneouslyElliptic_ball_one_upperTriangular2x2 :
    IsSimultaneouslyElliptic (Metric.ball (0 : Euclid3) 1)
      (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) (fun _ ↦ upperTriangular2x2) :=
  ⟨isEllipticTensor_ball_one, isEllipticTensor_ball_upperTriangular2x2, 0,
    mem_thetaSet_ball_one_zero, ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, 3 / 2,
      isEllipticityDirectionWith_ball_upperTriangular2x2⟩⟩

end Witnesses

end Papers.arxiv_2407_09834
