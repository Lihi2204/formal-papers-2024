module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyan Ma, Lipeng Zhu, Rui Zhang, "Movable
   Antenna Enhanced Wireless Sensing Via Antenna Position Optimization", arXiv:2405.01215 (v1),
   https://arxiv.org/abs/2405.01215. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Papers.arxiv_2405_01215.Defs

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Alternating SCA Optimization Subproblems (P3) and (P4) for 2D MA Arrays

Standard quadratic form matrix representation, first-order Taylor minorization `\bar{G}_1`,
perspective convexity of the bilinear ratio constraint `\eqref{loglog}` via
`TauCeti.convexOn_realPerspective`, Cauchy–Schwarz linearized inter-antenna separation
constraints, and convexity, soundness, and maximizer existence for the alternating SCA subproblems
(P3) and (P4), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.01215».centeringBMatrix`, `isSymm_centeringBMatrix`,
  `dotProduct_centeringBMatrix_mulVec`, `posSemidef_centeringBMatrix`: symmetric PSD matrix
  `B = (1 / N) I_N - (1 / N^2) 1_N 1_N^T` representing empirical covariance and variance.
* `Papers.«arxiv-2405.01215».g1Quad`, `g2Ratio`, `gObj`, `g1Taylor`, `g1QuadFDeriv`,
  `hasFDerivAt_g1Quad`, `g1Taylor_le_g1Quad`, `convexOn_g1Quad`, `convexOn_g2Ratio`,
  `concaveOn_g1Taylor_sub_g2Ratio`: objective components, exact quadratic Taylor lower bound,
  and concavity of the surrogate difference `\bar{G}_1 - G_2`.
* `Papers.«arxiv-2405.01215».perspCrossRatio`, `convexOn_perspCrossRatio`,
  `gObj_ge_iff_persp_le`, `gObj_ge_of_sq_le_mul_g1Taylor`: perspective equivalence `\eqref{loglog}`
  and joint convexity via `TauCeti.convexOn_realPerspective`.
* `Papers.«arxiv-2405.01215».combineCoords`, `swapPoint`, `norm_sub_ge_of_linearSep`: 2D coordinate
  packing, coordinate swap isometry, and Cauchy–Schwarz separation soundness `\eqref{38}`.
* `Papers.«arxiv-2405.01215».IsFeasibleP3`, `IsFeasibleP4`, `convex_isFeasibleP3`,
  `convex_isFeasibleP4`, `isFeasibleP3_self_min_gObj`, `IsFeasibleP3.to_isFeasibleP2`,
  `IsP3Maximizer`, `IsP4Maximizer`, `exists_isP3Maximizer_of_isFeasibleP2`,
  `exists_isP4Maximizer_of_isFeasibleP2`: convexity, self-feasibility, P2-soundness, and
  maximizer existence for subproblems (P3) and (P4).

## Source correspondence

* Wenyan Ma, Lipeng Zhu, and Rui Zhang, `arXiv:2405.01215v1` (`manuscript.tex`): Section IV-A
  (`315–371`, `\eqref{xBx}`–`\eqref{P4a}`) and Section IV-B (`373–385`,
  `\eqref{P5a}`–`\eqref{P5d}`).
-/

public section

namespace Papers.arxiv_2405_01215

open ProbabilityTheory Matrix
open scoped Topology InnerProductSpace

/-! ### Positive Semidefinite Centering Matrix `B` and Empirical Moment Forms -/

/-- Positive semidefinite centering matrix `B = (1 / N) I_N - (1 / N^2) 1_N 1_N^T`. -/
noncomputable def centeringBMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (if i = j then (N : ℝ)⁻¹ else 0) - ((N : ℝ) ^ 2)⁻¹

theorem centeringBMatrix_def (N : ℕ) :
    centeringBMatrix N =
      Matrix.of fun i j ↦ (if i = j then (N : ℝ)⁻¹ else 0) - ((N : ℝ) ^ 2)⁻¹ := by rfl

@[simp]
theorem centeringBMatrix_apply (N : ℕ) (i j : Fin N) :
    centeringBMatrix N i j = (if i = j then (N : ℝ)⁻¹ else 0) - ((N : ℝ) ^ 2)⁻¹ := by rfl

/-- `centeringBMatrix N` is symmetric (`B^T = B`). -/
theorem isSymm_centeringBMatrix (N : ℕ) : (centeringBMatrix N).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, centeringBMatrix_apply, eq_comm]

/-- `centeringBMatrix N` is Hermitian. -/
theorem isHermitian_centeringBMatrix (N : ℕ) : (centeringBMatrix N).IsHermitian := by
  ext i j; simp [eq_comm]

/-- Exact bilinear identity `x^T B y = cov(x, y)` for all `x, y : Fin N → ℝ`. -/
theorem dotProduct_centeringBMatrix_mulVec {N : ℕ} (x y : Fin N → ℝ) :
    x ⬝ᵥ (centeringBMatrix N *ᵥ y) = sampleCovariance x y := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [dotProduct, sampleCovariance_of_isEmpty]
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [sampleCovariance_eq_mean_mul_sub_mul, sampleMean_apply, sampleMean_apply, Fintype.card_fin]
    simp only [dotProduct, Matrix.mulVec, centeringBMatrix_apply]
    have hrow : ∀ i : Fin N, ∑ j : Fin N, ((if i = j then (N : ℝ)⁻¹ else 0) - ((N : ℝ) ^ 2)⁻¹) *
        y j = (N : ℝ)⁻¹ * y i - ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin N, y j := fun i ↦ by
      simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    simp_rw [hrow, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin N, x i * ((N : ℝ)⁻¹ * y i) = (N : ℝ)⁻¹ * ∑ i : Fin N, x i * y i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i : Fin N, x i * (((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin N, y j) =
        ((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, x i) * (∑ j : Fin N, y j) := by
      rw [← Finset.sum_mul]; ring
    rw [h1, h2]; field_simp [hN0]

/-- Quadratic specialization `x^T B x = var(x)` for all `x : Fin N → ℝ`. -/
theorem dotProduct_centeringBMatrix_mulVec_self {N : ℕ} (x : Fin N → ℝ) :
    x ⬝ᵥ (centeringBMatrix N *ᵥ x) = sampleVariance x :=
  (dotProduct_centeringBMatrix_mulVec x x).trans (sampleCovariance_self x)

/-- Symmetry `x^T B y = y^T B x` of the centering bilinear form. -/
theorem dotProduct_centeringBMatrix_mulVec_comm {N : ℕ} (x y : Fin N → ℝ) :
    x ⬝ᵥ (centeringBMatrix N *ᵥ y) = y ⬝ᵥ (centeringBMatrix N *ᵥ x) := by
  rw [dotProduct_centeringBMatrix_mulVec, sampleCovariance_comm, dotProduct_centeringBMatrix_mulVec]

/-- Bilinear expansion `(x + z)^T B (x + z) = x^T B x + 2 x^T B z + z^T B z`. -/
theorem dotProduct_centeringBMatrix_add {N : ℕ} (x z : Fin N → ℝ) :
    (x + z) ⬝ᵥ (centeringBMatrix N *ᵥ (x + z)) =
      x ⬝ᵥ (centeringBMatrix N *ᵥ x) + 2 * (x ⬝ᵥ (centeringBMatrix N *ᵥ z)) +
        z ⬝ᵥ (centeringBMatrix N *ᵥ z) := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_centeringBMatrix_mulVec_comm z x]; ring

/-- Positive semidefiniteness of `centeringBMatrix N`. -/
theorem posSemidef_centeringBMatrix (N : ℕ) : (centeringBMatrix N).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_centeringBMatrix N, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_centeringBMatrix_mulVec_self]
  exact sampleVariance_nonneg x

/-! ### Quadratic Functions `G₁`, `G₂`, `G`, and First-Order Taylor Surrogate `\bar{G}₁` -/

/-- Quadratic variance functional `G₁(x) = x^T B x`. -/
noncomputable def g1Quad {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  x ⬝ᵥ (centeringBMatrix N *ᵥ x)

theorem g1Quad_def {N : ℕ} (x : Fin N → ℝ) :
    g1Quad x = x ⬝ᵥ (centeringBMatrix N *ᵥ x) := by rfl

@[simp]
theorem g1Quad_eq_sampleVariance {N : ℕ} (x : Fin N → ℝ) :
    g1Quad x = sampleVariance x :=
  dotProduct_centeringBMatrix_mulVec_self x

theorem g1Quad_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ g1Quad x := by
  rw [g1Quad_eq_sampleVariance]; exact sampleVariance_nonneg x

/-- Coupled ratio term `G₂(x, y) = (x^T B y)^2 / (y^T B y)`. -/
noncomputable def g2Ratio {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  (x ⬝ᵥ (centeringBMatrix N *ᵥ y)) ^ 2 / g1Quad y

theorem g2Ratio_def {N : ℕ} (x y : Fin N → ℝ) :
    g2Ratio x y = (x ⬝ᵥ (centeringBMatrix N *ᵥ y)) ^ 2 / g1Quad y := by rfl

theorem g2Ratio_eq_sampleCovariance {N : ℕ} (x y : Fin N → ℝ) :
    g2Ratio x y = sampleCovariance x y ^ 2 / sampleVariance y := by
  rw [g2Ratio_def, dotProduct_centeringBMatrix_mulVec, g1Quad_eq_sampleVariance]

theorem g2Ratio_nonneg {N : ℕ} (x y : Fin N → ℝ) : 0 ≤ g2Ratio x y := by
  rw [g2Ratio_def]; exact div_nonneg (sq_nonneg _) (g1Quad_nonneg y)

/-- Conditional variance objective `G(x, y) = G₁(x) - G₂(x, y)` in quadratic form. -/
noncomputable def gObj {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  g1Quad x - g2Ratio x y

theorem gObj_def {N : ℕ} (x y : Fin N → ℝ) : gObj x y = g1Quad x - g2Ratio x y := by rfl

@[simp]
theorem gObj_eq_condSampleVar {N : ℕ} (x y : Fin N → ℝ) :
    gObj x y = condSampleVar x y := by
  rw [gObj_def, condSampleVar_def, g1Quad_eq_sampleVariance, g2Ratio_eq_sampleCovariance]

theorem gObj_nonneg {N : ℕ} (x y : Fin N → ℝ) : 0 ≤ gObj x y := by
  rw [gObj_eq_condSampleVar]; exact condSampleVar_nonneg x y

/-- First-order Taylor surrogate `\bar{G}₁(x | x^p) = 2 (x^p)^T B x - G₁(x^p)` of `G₁`. -/
noncomputable def g1Taylor {N : ℕ} (x xp : Fin N → ℝ) : ℝ :=
  2 * (xp ⬝ᵥ (centeringBMatrix N *ᵥ x)) - g1Quad xp

theorem g1Taylor_def {N : ℕ} (x xp : Fin N → ℝ) :
    g1Taylor x xp = 2 * (xp ⬝ᵥ (centeringBMatrix N *ᵥ x)) - g1Quad xp := by rfl

/-- Expanded first-order Taylor identity `\bar{G}₁(x | x^p) = G₁(x^p) + 2 (x^p)^T B (x - x^p)`. -/
theorem g1Taylor_eq_add_sub {N : ℕ} (x xp : Fin N → ℝ) :
    g1Taylor x xp = g1Quad xp + 2 * (xp ⬝ᵥ (centeringBMatrix N *ᵥ (x - xp))) := by
  rw [g1Taylor_def, g1Quad_def, Matrix.mulVec_sub, dotProduct_sub]; ring

@[simp]
theorem g1Taylor_self {N : ℕ} (xp : Fin N → ℝ) : g1Taylor xp xp = g1Quad xp := by
  rw [g1Taylor_eq_add_sub, sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero]

/-- Exact quadratic remainder `G₁(x) - \bar{G}₁(x | x^p) = G₁(x - x^p)`. -/
theorem g1Quad_sub_g1Taylor_eq {N : ℕ} (x xp : Fin N → ℝ) :
    g1Quad x - g1Taylor x xp = g1Quad (x - xp) := by
  have h : x = xp + (x - xp) := by abel
  conv_lhs => enter [1]; rw [h, g1Quad_def, dotProduct_centeringBMatrix_add]
  rw [g1Taylor_eq_add_sub, g1Quad_def, g1Quad_def]; ring

/-- Global Taylor minorization `\bar{G}₁(x | x^p) ≤ G₁(x)`. -/
theorem g1Taylor_le_g1Quad {N : ℕ} (x xp : Fin N → ℝ) : g1Taylor x xp ≤ g1Quad x := by
  linarith [g1Quad_sub_g1Taylor_eq x xp, g1Quad_nonneg (x - xp)]

/-- Continuous linear functional `dx ↦ 2 (x^p)^T B dx` giving the Fréchet derivative of `G₁`. -/
noncomputable def g1QuadFDeriv {N : ℕ} (xp : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ where
  toFun dx := 2 * (xp ⬝ᵥ (centeringBMatrix N *ᵥ dx))
  map_add' a b := by rw [Matrix.mulVec_add, dotProduct_add]; ring
  map_smul' c a := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring
  cont := continuous_const.mul <| continuous_finsetSum Finset.univ fun _ _ ↦
    continuous_const.mul <| continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)

theorem g1QuadFDeriv_def {N : ℕ} (xp : Fin N → ℝ) :
    (g1QuadFDeriv xp : (Fin N → ℝ) → ℝ) = fun dx ↦ 2 * (xp ⬝ᵥ (centeringBMatrix N *ᵥ dx)) := by
  rfl

@[simp]
theorem g1QuadFDeriv_apply {N : ℕ} (xp dx : Fin N → ℝ) :
    g1QuadFDeriv xp dx = 2 * (xp ⬝ᵥ (centeringBMatrix N *ᵥ dx)) := by rfl

/-- Fréchet differentiability of `g1Quad` at `xp` with derivative `g1QuadFDeriv xp`. -/
theorem hasFDerivAt_g1Quad {N : ℕ} (xp : Fin N → ℝ) :
    HasFDerivAt (g1Quad (N := N)) (g1QuadFDeriv xp) xp := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem (h : Fin N → ℝ) : g1Quad (xp + h) - g1Quad xp - g1QuadFDeriv xp h = g1Quad h := by
    rw [g1Quad_def, g1Quad_def, g1QuadFDeriv_apply, dotProduct_centeringBMatrix_add, g1Quad_def]
    ring
  simp_rw [hrem]
  have hbound : ∀ h : Fin N → ℝ, ‖g1Quad h‖ ≤ ‖h‖ * ‖h‖ := fun h ↦ by
    rw [Real.norm_of_nonneg (g1Quad_nonneg h), g1Quad_eq_sampleVariance]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [sampleVariance_of_isEmpty]
      exact mul_nonneg (norm_nonneg h) (norm_nonneg h)
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hvar_le : sampleVariance h ≤ (∑ i : Fin N, h i ^ 2) / (N : ℝ) := by
        rw [sampleVariance_eq_mean_sq_sub_sq, Fintype.card_fin]
        linarith [sq_nonneg (sampleMean h)]
      have hsum_le : ∑ i : Fin N, h i ^ 2 ≤ (N : ℝ) * ‖h‖ ^ 2 := by
        calc ∑ i : Fin N, h i ^ 2
            ≤ ∑ _i : Fin N, ‖h‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              simpa only [Real.norm_eq_abs, sq_abs] using
                pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm h i) 2
          _ = (N : ℝ) * ‖h‖ ^ 2 := by simp [nsmul_eq_mul]
      calc sampleVariance h
          ≤ (∑ i : Fin N, h i ^ 2) / (N : ℝ) := hvar_le
        _ ≤ ((N : ℝ) * ‖h‖ ^ 2) / (N : ℝ) := div_le_div_of_nonneg_right hsum_le hNpos.le
        _ = ‖h‖ * ‖h‖ := by field_simp [hNpos.ne']
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Fin N → ℝ) hε) fun h hh ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hh
  calc ‖g1Quad h‖
      ≤ ‖h‖ * ‖h‖ := hbound h
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

/-- Convexity of `g1Quad` on `Set.univ`. -/
theorem convexOn_g1Quad {N : ℕ} : ConvexOn ℝ Set.univ (g1Quad (N := N)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : a * g1Quad x + b * g1Quad y - g1Quad (a • x + b • y) =
      a * b * g1Quad (x - y) := by
    simp_rw [g1Quad_def, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_centeringBMatrix_mulVec_comm y x, show a = 1 - b from eq_sub_of_add_eq hab]
    ring
  have hnn : 0 ≤ a * b * g1Quad (x - y) := mul_nonneg (mul_nonneg ha hb) (g1Quad_nonneg (x - y))
  simp only [smul_eq_mul]; linarith

/-- Convexity of `x ↦ G₂(x, y)` on `Set.univ` for every fixed `y : Fin N → ℝ`. -/
theorem convexOn_g2Ratio {N : ℕ} (y : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (fun x : Fin N → ℝ ↦ g2Ratio x y) := by
  let L : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x ⬝ᵥ (centeringBMatrix N *ᵥ y)
      map_add' := fun a b ↦ add_dotProduct a b _
      map_smul' := fun c a ↦ smul_dotProduct c a _ }
  have hsq : ConvexOn ℝ Set.univ (fun x : Fin N → ℝ ↦ (L x) ^ 2) :=
    (Even.convexOn_pow (𝕜 := ℝ) even_two).comp_linearMap L
  simpa only [g2Ratio_def, div_eq_inv_mul, L, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] using
    hsq.smul (inv_nonneg.mpr (g1Quad_nonneg y))

/-- Global lower bound `\bar{G}₁(x | x^p) - G₂(x, y) ≤ G(x, y)` (`manuscript.tex` (27)). -/
theorem g1Taylor_sub_g2Ratio_le_gObj {N : ℕ} (x xp y : Fin N → ℝ) :
    g1Taylor x xp - g2Ratio x y ≤ gObj x y := by
  rw [gObj_def]; linarith [g1Taylor_le_g1Quad x xp]

theorem g1Taylor_sub_g2Ratio_self {N : ℕ} (xp y : Fin N → ℝ) :
    g1Taylor xp xp - g2Ratio xp y = gObj xp y := by
  rw [g1Taylor_self, gObj_def]

/-- Concavity of the surrogate difference `x ↦ \bar{G}₁(x | x^p) - G₂(x, y)` on `Set.univ`. -/
theorem concaveOn_g1Taylor_sub_g2Ratio {N : ℕ} (xp y : Fin N → ℝ) :
    ConcaveOn ℝ Set.univ (fun x : Fin N → ℝ ↦ g1Taylor x xp - g2Ratio x y) := by
  refine ⟨convex_univ, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hlin : g1Taylor (a • x₁ + b • x₂) xp = a * g1Taylor x₁ xp + b * g1Taylor x₂ xp := by
    rw [g1Taylor_def, g1Taylor_def, g1Taylor_def, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
    have hg : (a + b) * g1Quad xp = g1Quad xp := by rw [hab, one_mul]
    simp only [smul_eq_mul]; linarith
  have hconv := (convexOn_g2Ratio y).2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at hconv ⊢; linarith

/-! ### Perspective Equivalence `\eqref{loglog}` and Joint Convexity -/

/-- Perspective quadratic-over-linear ratio `(y^T B x)^2 / (G₁(y) - δ)` in `\eqref{loglog}`. -/
noncomputable def perspCrossRatio {N : ℕ} (y : Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) : ℝ :=
  (y ⬝ᵥ (centeringBMatrix N *ᵥ p.1)) ^ 2 / (g1Quad y - p.2)

theorem perspCrossRatio_def {N : ℕ} (y : Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) :
    perspCrossRatio y p = (y ⬝ᵥ (centeringBMatrix N *ᵥ p.1)) ^ 2 / (g1Quad y - p.2) := by rfl

@[simp]
theorem perspCrossRatio_apply {N : ℕ} (y : Fin N → ℝ) (x : Fin N → ℝ) (δ : ℝ) :
    perspCrossRatio y (x, δ) = (y ⬝ᵥ (centeringBMatrix N *ᵥ x)) ^ 2 / (g1Quad y - δ) := by rfl

/-- Exact equivalence `\eqref{loglog}` between `G(y, x) ≥ δ` and `perspCrossRatio y (x, δ) ≤ G₁(x)`
on the open domain `0 < G₁(x)` and `δ < G₁(y)`. -/
theorem gObj_ge_iff_persp_le {N : ℕ} {x y : Fin N → ℝ} {δ : ℝ}
    (hx : 0 < g1Quad x) (hδ : δ < g1Quad y) :
    δ ≤ gObj y x ↔ perspCrossRatio y (x, δ) ≤ g1Quad x := by
  have hden : 0 < g1Quad y - δ := sub_pos.mpr hδ
  rw [gObj_def, g2Ratio_def, perspCrossRatio_apply, le_sub_iff_add_le, add_comm,
    ← le_sub_iff_add_le, div_le_iff₀ hx, div_le_iff₀ hden, mul_comm (g1Quad y - δ) (g1Quad x)]

/-- Cleared-denominator rotated-SOCP equivalence `δ ≤ G(y, x) ↔ (y^T B x)^2 ≤ (G₁(y) - δ) G₁(x)`
on `0 < G₁(x)` and `δ ≤ G₁(y)`. -/
theorem gObj_ge_iff_sq_le_mul {N : ℕ} {x y : Fin N → ℝ} {δ : ℝ} (hx : 0 < g1Quad x) :
    δ ≤ gObj y x ↔ (y ⬝ᵥ (centeringBMatrix N *ᵥ x)) ^ 2 ≤ (g1Quad y - δ) * g1Quad x := by
  rw [gObj_def, g2Ratio_def, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hx]

/-- On `p.2 < G₁(y)`, `perspCrossRatio y p` coincides with `TauCeti.realPerspective (· ^ 2)`. -/
theorem perspCrossRatio_eq_realPerspective {N : ℕ} {y : Fin N → ℝ} {p : (Fin N → ℝ) × ℝ}
    (hp : p.2 < g1Quad y) :
    perspCrossRatio y p =
      TauCeti.realPerspective (fun z : ℝ ↦ z ^ 2)
        (y ⬝ᵥ (centeringBMatrix N *ᵥ p.1), g1Quad y - p.2) := by
  have hpos : 0 < g1Quad y - p.2 := sub_pos.mpr hp
  rw [perspCrossRatio_def, TauCeti.realPerspective_of_pos _ hpos]
  simp only [smul_eq_mul]; field_simp [hpos.ne']

/-- Joint convexity of `perspCrossRatio y` in `(x, δ)` on `{p | p.2 < G₁(y)}` via
`TauCeti.convexOn_realPerspective`. -/
theorem convexOn_perspCrossRatio {N : ℕ} (y : Fin N → ℝ) :
    ConvexOn ℝ {p : (Fin N → ℝ) × ℝ | p.2 < g1Quad y} (perspCrossRatio y) := by
  have hcone := TauCeti.convexOn_realPerspective (Even.convexOn_pow (𝕜 := ℝ) even_two)
  have hS : Convex ℝ {p : (Fin N → ℝ) × ℝ | p.2 < g1Quad y} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp₁ hp₂ ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hp₂
    · nlinarith [mul_pos ha' (sub_pos.mpr hp₁), mul_nonneg hb (sub_pos.mpr hp₂).le,
        show a * g1Quad y + b * g1Quad y = g1Quad y by rw [← add_mul, hab, one_mul]]
  refine ⟨hS, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hp_mem : (a • p₁ + b • p₂).2 < g1Quad y := hS hp₁ hp₂ ha hb hab
  rw [perspCrossRatio_eq_realPerspective hp_mem, perspCrossRatio_eq_realPerspective hp₁,
    perspCrossRatio_eq_realPerspective hp₂]
  let q₁ : ℝ × ℝ := (y ⬝ᵥ (centeringBMatrix N *ᵥ p₁.1), g1Quad y - p₁.2)
  let q₂ : ℝ × ℝ := (y ⬝ᵥ (centeringBMatrix N *ᵥ p₂.1), g1Quad y - p₂.2)
  have hq₁ : q₁ ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ Set.univ} :=
    ⟨sub_pos.mpr hp₁, Set.mem_univ _⟩
  have hq₂ : q₂ ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ Set.univ} :=
    ⟨sub_pos.mpr hp₂, Set.mem_univ _⟩
  have haff : (y ⬝ᵥ (centeringBMatrix N *ᵥ (a • p₁ + b • p₂).1),
      g1Quad y - (a • p₁ + b • p₂).2) = a • q₁ + b • q₂ := by
    ext <;> simp only [q₁, q₂, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [show g1Quad y - (a * p₁.2 + b * p₂.2) = a * (g1Quad y - p₁.2) + b * (g1Quad y - p₂.2) by
      nlinarith [show a * g1Quad y + b * g1Quad y = g1Quad y by rw [← add_mul, hab, one_mul]]]
  rw [haff]
  exact hcone.2 hq₁ hq₂ ha hb hab

/-- Soundness of `\eqref{36}`: on `0 < \bar{G}₁(x | x^p)` and `δ < G₁(y)`,
`perspCrossRatio y (x, δ) ≤ \bar{G}₁(x | x^p)` implies `0 < G₁(x)` and `δ ≤ G(y, x)`. -/
theorem gObj_ge_of_persp_le_g1Taylor {N : ℕ} {xp y x : Fin N → ℝ} {δ : ℝ}
    (hx_bar : 0 < g1Taylor x xp) (hδ : δ < g1Quad y)
    (hpersp : perspCrossRatio y (x, δ) ≤ g1Taylor x xp) :
    0 < g1Quad x ∧ δ ≤ gObj y x := by
  have hx : 0 < g1Quad x := lt_of_lt_of_le hx_bar (g1Taylor_le_g1Quad x xp)
  exact ⟨hx, (gObj_ge_iff_persp_le hx hδ).mpr (hpersp.trans (g1Taylor_le_g1Quad x xp))⟩

/-- Rotated-SOCP soundness: if `0 < \bar{G}₁(x | x^p)` and
`(y^T B x)^2 ≤ (G₁(y) - δ) \bar{G}₁(x | x^p)`, then `0 < G₁(x)` and `δ ≤ G(y, x)`. -/
theorem gObj_ge_of_sq_le_mul_g1Taylor {N : ℕ} {xp y x : Fin N → ℝ} {δ : ℝ}
    (hx_bar : 0 < g1Taylor x xp)
    (hsq : (y ⬝ᵥ (centeringBMatrix N *ᵥ x)) ^ 2 ≤ (g1Quad y - δ) * g1Taylor x xp) :
    0 < g1Quad x ∧ δ ≤ gObj y x := by
  have hx : 0 < g1Quad x := lt_of_lt_of_le hx_bar (g1Taylor_le_g1Quad x xp)
  have hδ_le : δ ≤ g1Quad y := by
    nlinarith [sq_nonneg (y ⬝ᵥ (centeringBMatrix N *ᵥ x)), hx_bar]
  have hrhs : (g1Quad y - δ) * g1Taylor x xp ≤ (g1Quad y - δ) * g1Quad x :=
    mul_le_mul_of_nonneg_left (g1Taylor_le_g1Quad x xp) (sub_nonneg.mpr hδ_le)
  exact ⟨hx, (gObj_ge_iff_sq_le_mul hx).mpr (hsq.trans hrhs)⟩

/-! ### 2D Coordinate Packing, Swapping Isometry, and Linearized Separation `\eqref{38}` -/

/-- Pack horizontal and vertical APVs `x, y : Fin N → ℝ` into 2D positions `r_n = [x_n, y_n]^T`. -/
noncomputable def combineCoords {N : ℕ} (x y : Fin N → ℝ) (n : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x n, y n]

theorem combineCoords_def {N : ℕ} (x y : Fin N → ℝ) :
    combineCoords x y = fun n ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x n, y n] := by rfl

@[simp]
theorem combineCoords_apply_zero {N : ℕ} (x y : Fin N → ℝ) (n : Fin N) :
    combineCoords x y n 0 = x n := by rfl

@[simp]
theorem combineCoords_apply_one {N : ℕ} (x y : Fin N → ℝ) (n : Fin N) :
    combineCoords x y n 1 = y n := by rfl

@[simp]
theorem xCoord_combineCoords {N : ℕ} (x y : Fin N → ℝ) :
    xCoord (combineCoords x y) = x := by ext n; simp

@[simp]
theorem yCoord_combineCoords {N : ℕ} (x y : Fin N → ℝ) :
    yCoord (combineCoords x y) = y := by ext n; simp

@[simp]
theorem combineCoords_xCoord_yCoord {N : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin 2)) :
    combineCoords (xCoord r) (yCoord r) = r := by
  ext n i; fin_cases i <;> simp

/-- Linear isometric coordinate involution `(x, y) ↦ (y, x)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def swapPoint : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 1, p 0]
  invFun p := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 1, p 0]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [norm_sq_euclideanSpace_fin2]; change p 1 ^ 2 + p 0 ^ 2 = p 0 ^ 2 + p 1 ^ 2; ring

@[simp]
theorem swapPoint_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : swapPoint p 0 = p 1 := by rfl

@[simp]
theorem swapPoint_apply_one (p : EuclideanSpace ℝ (Fin 2)) : swapPoint p 1 = p 0 := by rfl

@[simp]
theorem swapPoint_combineCoords {N : ℕ} (x y : Fin N → ℝ) (n : Fin N) :
    swapPoint (combineCoords x y n) = combineCoords y x n := by
  ext i; fin_cases i <;> simp

/-- Soundness of the linearized Cauchy–Schwarz separation constraint `\eqref{38}`:
if `D ‖r^p_k - r^p_l‖ ≤ ⟪r^p_k - r^p_l, r_k - r_l⟫` and `r^p_k ≠ r^p_l`, then `D ≤ ‖r_k - r_l‖`. -/
theorem norm_sub_ge_of_linearSep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : ℝ} {rpk rpl rk rl : E} (hne : rpk ≠ rpl)
    (hlin : D * ‖rpk - rpl‖ ≤ inner ℝ (rpk - rpl) (rk - rl)) :
    D ≤ ‖rk - rl‖ := by
  have hpos : 0 < ‖rpk - rpl‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hcs : inner ℝ (rpk - rpl) (rk - rl) ≤ ‖rpk - rpl‖ * ‖rk - rl‖ :=
    real_inner_le_norm _ _
  nlinarith [show D * ‖rpk - rpl‖ ≤ ‖rk - rl‖ * ‖rpk - rpl‖ by linarith]

/-- Division form of Cauchy–Schwarz separation soundness directly matching `\eqref{38}`. -/
theorem norm_sub_ge_of_div_linearSep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : ℝ} {rpk rpl rk rl : E} (hne : rpk ≠ rpl)
    (hdiv : D ≤ inner ℝ (rpk - rpl) (rk - rl) / ‖rpk - rpl‖) :
    D ≤ ‖rk - rl‖ :=
  norm_sub_ge_of_linearSep hne ((le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mp hdiv)

/-! ### Convex Subproblems (P3) and (P4): Feasibility, Soundness, and Maximizers -/

/-- Feasibility predicate for subproblem (P3) optimizing `(x, δ)` at iterate `xp` with fixed `y`,
encoding `\eqref{30}`, `\eqref{36}` (with domain guard), `\eqref{P2d}`, and `\eqref{38}`. -/
def IsFeasibleP3 {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (xp y x : Fin N → ℝ) (δ : ℝ) : Prop :=
  0 < g1Taylor x xp ∧
    δ ≤ g1Taylor x xp - g2Ratio x y ∧
    δ ≤ g1Quad y ∧
    (y ⬝ᵥ (centeringBMatrix N *ᵥ x)) ^ 2 ≤ (g1Quad y - δ) * g1Taylor x xp ∧
    (∀ n : Fin N, combineCoords x y n ∈ C) ∧
    ∀ k l : Fin N, k ≠ l →
      D * ‖combineCoords xp y k - combineCoords xp y l‖ ≤
        inner ℝ (combineCoords xp y k - combineCoords xp y l)
          (combineCoords x y k - combineCoords x y l)

theorem isFeasibleP3_def {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (xp y x : Fin N → ℝ) (δ : ℝ) :
    IsFeasibleP3 C D xp y x δ =
      (0 < g1Taylor x xp ∧
        δ ≤ g1Taylor x xp - g2Ratio x y ∧
        δ ≤ g1Quad y ∧
        (y ⬝ᵥ (centeringBMatrix N *ᵥ x)) ^ 2 ≤ (g1Quad y - δ) * g1Taylor x xp ∧
        (∀ n : Fin N, combineCoords x y n ∈ C) ∧
        ∀ k l : Fin N, k ≠ l →
          D * ‖combineCoords xp y k - combineCoords xp y l‖ ≤
            inner ℝ (combineCoords xp y k - combineCoords xp y l)
              (combineCoords x y k - combineCoords x y l)) := by rfl

@[simp]
theorem isFeasibleP3_iff {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (xp y x : Fin N → ℝ) (δ : ℝ) :
    IsFeasibleP3 C D xp y x δ ↔
      0 < g1Taylor x xp ∧
        δ ≤ g1Taylor x xp - g2Ratio x y ∧
        δ ≤ g1Quad y ∧
        (y ⬝ᵥ (centeringBMatrix N *ᵥ x)) ^ 2 ≤ (g1Quad y - δ) * g1Taylor x xp ∧
        (∀ n : Fin N, combineCoords x y n ∈ C) ∧
        ∀ k l : Fin N, k ≠ l →
          D * ‖combineCoords xp y k - combineCoords xp y l‖ ≤
            inner ℝ (combineCoords xp y k - combineCoords xp y l)
              (combineCoords x y k - combineCoords x y l) := by rfl

/-- Exact equivalence of `IsFeasibleP3` with the explicit literal fraction form `\eqref{36}` and
`\eqref{38}` whenever `δ < G₁(y)` and all reference points `r^p_k` are distinct. -/
theorem isFeasibleP3_iff_div {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    {xp y x : Fin N → ℝ} {δ : ℝ} (hδ : δ < g1Quad y)
    (hne : ∀ k l : Fin N, k ≠ l → combineCoords xp y k ≠ combineCoords xp y l) :
    IsFeasibleP3 C D xp y x δ ↔
      0 < g1Taylor x xp ∧
        δ ≤ g1Taylor x xp - g2Ratio x y ∧
        perspCrossRatio y (x, δ) ≤ g1Taylor x xp ∧
        (∀ n : Fin N, combineCoords x y n ∈ C) ∧
        ∀ k l : Fin N, k ≠ l →
          D ≤ inner ℝ (combineCoords xp y k - combineCoords xp y l)
            (combineCoords x y k - combineCoords x y l) /
            ‖combineCoords xp y k - combineCoords xp y l‖ := by
  have hden : 0 < g1Quad y - δ := sub_pos.mpr hδ
  rw [isFeasibleP3_iff]; constructor
  · rintro ⟨h1, h2, _, h4, h5, h6⟩
    refine ⟨h1, h2, (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using h4), h5,
      fun k l hkl ↦ ?_⟩
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k l hkl)))).mpr (h6 k l hkl)
  · rintro ⟨h1, h2, h4, h5, h6⟩
    refine ⟨h1, h2, hδ.le, by simpa only [mul_comm] using (div_le_iff₀ hden).mp h4, h5,
      fun k l hkl ↦ ?_⟩
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k l hkl)))).mp (h6 k l hkl)

/-- Feasibility predicate for subproblem (P4) optimizing `(y, δ)` at iterate `yq` with fixed `x`,
encoding `\eqref{P5b}`–`\eqref{P5d}` and `\eqref{P2d}`. -/
def IsFeasibleP4 {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (yq x y : Fin N → ℝ) (δ : ℝ) : Prop :=
  0 < g1Taylor y yq ∧
    δ ≤ g1Taylor y yq - g2Ratio y x ∧
    δ ≤ g1Quad x ∧
    (x ⬝ᵥ (centeringBMatrix N *ᵥ y)) ^ 2 ≤ (g1Quad x - δ) * g1Taylor y yq ∧
    (∀ n : Fin N, combineCoords x y n ∈ C) ∧
    ∀ k l : Fin N, k ≠ l →
      D * ‖combineCoords x yq k - combineCoords x yq l‖ ≤
        inner ℝ (combineCoords x yq k - combineCoords x yq l)
          (combineCoords x y k - combineCoords x y l)

theorem isFeasibleP4_def {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (yq x y : Fin N → ℝ) (δ : ℝ) :
    IsFeasibleP4 C D yq x y δ =
      (0 < g1Taylor y yq ∧
        δ ≤ g1Taylor y yq - g2Ratio y x ∧
        δ ≤ g1Quad x ∧
        (x ⬝ᵥ (centeringBMatrix N *ᵥ y)) ^ 2 ≤ (g1Quad x - δ) * g1Taylor y yq ∧
        (∀ n : Fin N, combineCoords x y n ∈ C) ∧
        ∀ k l : Fin N, k ≠ l →
          D * ‖combineCoords x yq k - combineCoords x yq l‖ ≤
            inner ℝ (combineCoords x yq k - combineCoords x yq l)
              (combineCoords x y k - combineCoords x y l)) := by rfl

@[simp]
theorem isFeasibleP4_iff {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (yq x y : Fin N → ℝ) (δ : ℝ) :
    IsFeasibleP4 C D yq x y δ ↔
      0 < g1Taylor y yq ∧
        δ ≤ g1Taylor y yq - g2Ratio y x ∧
        δ ≤ g1Quad x ∧
        (x ⬝ᵥ (centeringBMatrix N *ᵥ y)) ^ 2 ≤ (g1Quad x - δ) * g1Taylor y yq ∧
        (∀ n : Fin N, combineCoords x y n ∈ C) ∧
        ∀ k l : Fin N, k ≠ l →
          D * ‖combineCoords x yq k - combineCoords x yq l‖ ≤
            inner ℝ (combineCoords x yq k - combineCoords x yq l)
              (combineCoords x y k - combineCoords x y l) := by rfl

/-- Exact symmetry bridge reducing `(P4)` over `C` to `(P3)` over `swapPoint ⁻¹' C`. -/
theorem isFeasibleP4_iff_isFeasibleP3_preimage {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ) (yq x y : Fin N → ℝ) (δ : ℝ) :
    IsFeasibleP4 C D yq x y δ ↔ IsFeasibleP3 (swapPoint ⁻¹' C) D yq x y δ := by
  have hnorm : ∀ k l : Fin N,
      ‖combineCoords x yq k - combineCoords x yq l‖ =
        ‖combineCoords yq x k - combineCoords yq x l‖ := fun k l ↦ by
    rw [← swapPoint.norm_map, map_sub, swapPoint_combineCoords, swapPoint_combineCoords]
  have hinner : ∀ k l : Fin N,
      inner ℝ (combineCoords x yq k - combineCoords x yq l)
        (combineCoords x y k - combineCoords x y l) =
      inner ℝ (combineCoords yq x k - combineCoords yq x l)
        (combineCoords y x k - combineCoords y x l) := fun k l ↦ by
    rw [← swapPoint.inner_map_map, map_sub, map_sub, swapPoint_combineCoords,
      swapPoint_combineCoords, swapPoint_combineCoords, swapPoint_combineCoords]
  have hmem : (∀ n : Fin N, combineCoords x y n ∈ C) ↔
      (∀ n : Fin N, combineCoords y x n ∈ swapPoint ⁻¹' C) :=
    forall_congr' fun n ↦ by simp only [Set.mem_preimage, swapPoint_combineCoords]
  simp only [isFeasibleP4_iff, isFeasibleP3_iff, hnorm, hinner, hmem]

private lemma rotated_socp_convex {z₁ z₂ t₁ t₂ s₁ s₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h₁ : z₁ ^ 2 ≤ t₁ * s₁) (h₂ : z₂ ^ 2 ≤ t₂ * s₂) :
    (a * z₁ + b * z₂) ^ 2 ≤ (a * t₁ + b * t₂) * (a * s₁ + b * s₂) := by
  have hcross_sq : (2 * (z₁ * z₂)) ^ 2 ≤ (t₁ * s₂ + t₂ * s₁) ^ 2 := by
    have hmul : z₁ ^ 2 * z₂ ^ 2 ≤ (t₁ * s₁) * (t₂ * s₂) :=
      mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg ht₁ hs₁)
    nlinarith [sq_nonneg (t₁ * s₂ - t₂ * s₁)]
  have hcross : 2 * (z₁ * z₂) ≤ t₁ * s₂ + t₂ * s₁ := by
    nlinarith [mul_nonneg ht₁ hs₂, mul_nonneg ht₂ hs₁, hcross_sq]
  calc (a * z₁ + b * z₂) ^ 2
      = a ^ 2 * z₁ ^ 2 + b ^ 2 * z₂ ^ 2 + a * b * (2 * (z₁ * z₂)) := by ring
    _ ≤ a ^ 2 * (t₁ * s₁) + b ^ 2 * (t₂ * s₂) + a * b * (t₁ * s₂ + t₂ * s₁) := by
        nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]
    _ = (a * t₁ + b * t₂) * (a * s₁ + b * s₂) := by ring

/-- Convexity of the feasible region of subproblem (P3) whenever `C` is convex. -/
theorem convex_isFeasibleP3 {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (D : ℝ) (xp y : Fin N → ℝ) :
    Convex ℝ {p : (Fin N → ℝ) × ℝ | IsFeasibleP3 C D xp y p.1 p.2} := by
  rintro ⟨x₁, δ₁⟩ h₁ ⟨x₂, δ₂⟩ h₂ a b ha hb hab
  rcases (isFeasibleP3_iff C D xp y x₁ δ₁).mp h₁ with
    ⟨ht₁, h30₁, hδ₁, h36₁, hC₁, h38₁⟩
  rcases (isFeasibleP3_iff C D xp y x₂ δ₂).mp h₂ with
    ⟨ht₂, h30₂, hδ₂, h36₂, hC₂, h38₂⟩
  have hlin_taylor (u v : Fin N → ℝ) :
      g1Taylor (a • u + b • v) xp = a * g1Taylor u xp + b * g1Taylor v xp := by
    rw [g1Taylor_def, g1Taylor_def, g1Taylor_def, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
    have hg : (a + b) * g1Quad xp = g1Quad xp := by rw [hab, one_mul]
    simp only [smul_eq_mul]; linarith
  have hlin_cov (u v : Fin N → ℝ) :
      y ⬝ᵥ (centeringBMatrix N *ᵥ (a • u + b • v)) =
        a * (y ⬝ᵥ (centeringBMatrix N *ᵥ u)) + b * (y ⬝ᵥ (centeringBMatrix N *ᵥ v)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_smul, dotProduct_smul]; rfl
  have hcomb_r (n : Fin N) :
      combineCoords (a • x₁ + b • x₂) y n =
        a • combineCoords x₁ y n + b • combineCoords x₂ y n := by
    ext i; fin_cases i
    · change combineCoords (a • x₁ + b • x₂) y n 0 =
        a * combineCoords x₁ y n 0 + b * combineCoords x₂ y n 0
      simp only [combineCoords_apply_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · change combineCoords (a • x₁ + b • x₂) y n 1 =
        a * combineCoords x₁ y n 1 + b * combineCoords x₂ y n 1
      simp only [combineCoords_apply_one]
      rw [← add_mul, hab, one_mul]
  rw [Set.mem_ofPred_eq, isFeasibleP3_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Prod.fst_add, Prod.smul_fst]; rw [hlin_taylor]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' ht₁) (mul_nonneg hb ht₂.le)
  · dsimp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have hconc := (concaveOn_g1Taylor_sub_g2Ratio xp y).2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb
      hab
    simp only [smul_eq_mul] at hconc; nlinarith
  · dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hδ₁), mul_nonneg hb (sub_nonneg.mpr hδ₂),
      show (a + b) * g1Quad y = g1Quad y by rw [hab, one_mul]]
  · dsimp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have hgy : g1Quad y - (a * δ₁ + b * δ₂) = a * (g1Quad y - δ₁) + b * (g1Quad y - δ₂) := by
      nlinarith [show a * g1Quad y + b * g1Quad y = g1Quad y by rw [← add_mul, hab, one_mul]]
    rw [hlin_cov, hlin_taylor, hgy]
    exact rotated_socp_convex ha hb (sub_nonneg.mpr hδ₁) (sub_nonneg.mpr hδ₂) ht₁.le ht₂.le
      h36₁ h36₂
  · intro n; dsimp only [Prod.fst_add, Prod.smul_fst]; rw [hcomb_r n]
    exact hC (hC₁ n) (hC₂ n) ha hb hab
  · intro k l hkl; dsimp only [Prod.fst_add, Prod.smul_fst]; rw [hcomb_r k, hcomb_r l]
    have hexp : a • combineCoords x₁ y k + b • combineCoords x₂ y k -
        (a • combineCoords x₁ y l + b • combineCoords x₂ y l) =
        a • (combineCoords x₁ y k - combineCoords x₁ y l) +
          b • (combineCoords x₂ y k - combineCoords x₂ y l) := by module
    rw [hexp, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith [h38₁ k l hkl, h38₂ k l hkl, mul_nonneg ha (norm_nonneg
      (combineCoords xp y k - combineCoords xp y l)),
      mul_nonneg hb (norm_nonneg (combineCoords xp y k - combineCoords xp y l)),
      show (a + b) * (D * ‖combineCoords xp y k - combineCoords xp y l‖) =
        D * ‖combineCoords xp y k - combineCoords xp y l‖ by rw [hab, one_mul]]

/-- Convexity of the feasible region of subproblem (P4) whenever `C` is convex. -/
theorem convex_isFeasibleP4 {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (D : ℝ) (yq x : Fin N → ℝ) :
    Convex ℝ {p : (Fin N → ℝ) × ℝ | IsFeasibleP4 C D yq x p.1 p.2} := by
  simp_rw [isFeasibleP4_iff_isFeasibleP3_preimage]
  exact convex_isFeasibleP3 (hC.linear_preimage swapPoint.toLinearMap) D yq x

/-- Self-feasibility of `(xp, min (gObj xp y) (gObj y xp))` for subproblem (P3) whenever
`(combineCoords xp y, δ₀)` is feasible for (P2). -/
theorem isFeasibleP3_self_min_gObj {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} {D δ₀ : ℝ}
    {xp y : Fin N → ℝ} (hfeas : IsFeasibleP2 C D (combineCoords xp y) δ₀) :
    IsFeasibleP3 C D xp y xp (min (gObj xp y) (gObj y xp)) := by
  rw [isFeasibleP2_iff, xCoord_combineCoords, yCoord_combineCoords] at hfeas
  rcases hfeas with ⟨hvx, hvy, _, _, hC, hsep⟩
  have hxp : 0 < g1Quad xp := by rwa [g1Quad_eq_sampleVariance]
  have hy : 0 < g1Quad y := by rwa [g1Quad_eq_sampleVariance]
  rw [isFeasibleP3_iff]
  refine ⟨by simpa using hxp, ?_, ?_, ?_, hC, fun k l hkl ↦ ?_⟩
  · rw [g1Taylor_sub_g2Ratio_self]; exact min_le_left _ _
  · refine (min_le_right _ _).trans ?_
    rw [gObj_eq_condSampleVar, g1Quad_eq_sampleVariance]
    exact condSampleVar_le_sampleVariance y xp
  · rw [g1Taylor_self]
    exact (gObj_ge_iff_sq_le_mul hxp).mp (min_le_right _ _)
  · rw [real_inner_self_eq_norm_sq, sq]
    exact mul_le_mul_of_nonneg_right (hsep k l hkl) (norm_nonneg _)

/-- Self-feasibility of `(yq, min (gObj x yq) (gObj yq x))` for subproblem (P4) whenever
`(combineCoords x yq, δ₀)` is feasible for (P2). -/
theorem isFeasibleP4_self_min_gObj {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} {D δ₀ : ℝ}
    {x yq : Fin N → ℝ} (hfeas : IsFeasibleP2 C D (combineCoords x yq) δ₀) :
    IsFeasibleP4 C D yq x yq (min (gObj x yq) (gObj yq x)) := by
  rw [isFeasibleP4_iff_isFeasibleP3_preimage, min_comm]
  exact isFeasibleP3_self_min_gObj
    ((isFeasibleP2_iff (swapPoint ⁻¹' C) D _ δ₀).mpr <| by
      rw [isFeasibleP2_iff, xCoord_combineCoords, yCoord_combineCoords] at hfeas
      rw [xCoord_combineCoords, yCoord_combineCoords]
      refine ⟨hfeas.2.1, hfeas.1, hfeas.2.2.2.1, hfeas.2.2.1, fun n ↦ ?_, fun k l hkl ↦ ?_⟩
      · rw [Set.mem_preimage, swapPoint_combineCoords]; exact hfeas.2.2.2.2.1 n
      · have h := hfeas.2.2.2.2.2 k l hkl
        rwa [← swapPoint_combineCoords yq x k, ← swapPoint_combineCoords yq x l, ← map_sub,
          swapPoint.norm_map] at h)

/-- Soundness of (P3): every feasible `(x, δ)` of (P3) with `0 < G₁(y)` and distinct reference
points yields a valid feasible pair `(combineCoords x y, δ)` for problem (P2). -/
theorem IsFeasibleP3.to_isFeasibleP2 {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    {xp y x : Fin N → ℝ} {δ : ℝ} (hhy : 0 < g1Quad y)
    (hne : ∀ k l : Fin N, k ≠ l → combineCoords xp y k ≠ combineCoords xp y l)
    (hfeas : IsFeasibleP3 C D xp y x δ) :
    IsFeasibleP2 C D (combineCoords x y) δ := by
  rcases (isFeasibleP3_iff C D xp y x δ).mp hfeas with ⟨ht, h30, _, h36, hC, h38⟩
  have h1 := gObj_ge_of_sq_le_mul_g1Taylor ht h36
  have h0 : δ ≤ gObj x y := h30.trans (g1Taylor_sub_g2Ratio_le_gObj x xp y)
  rw [isFeasibleP2_iff, xCoord_combineCoords, yCoord_combineCoords]
  exact ⟨by rw [← g1Quad_eq_sampleVariance]; exact h1.1,
    by rw [← g1Quad_eq_sampleVariance]; exact hhy,
    by rw [← gObj_eq_condSampleVar]; exact h0,
    by rw [← gObj_eq_condSampleVar]; exact h1.2, hC,
    fun k l hkl ↦ norm_sub_ge_of_linearSep (hne k l hkl) (h38 k l hkl)⟩

/-- Soundness of (P4): every feasible `(y, δ)` of (P4) with `0 < G₁(x)` and distinct reference
points yields a valid feasible pair `(combineCoords x y, δ)` for problem (P2). -/
theorem IsFeasibleP4.to_isFeasibleP2 {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    {yq x y : Fin N → ℝ} {δ : ℝ} (hhx : 0 < g1Quad x)
    (hne : ∀ k l : Fin N, k ≠ l → combineCoords x yq k ≠ combineCoords x yq l)
    (hfeas : IsFeasibleP4 C D yq x y δ) :
    IsFeasibleP2 C D (combineCoords x y) δ := by
  have hne' : ∀ k l : Fin N, k ≠ l → combineCoords yq x k ≠ combineCoords yq x l :=
    fun k l hkl h ↦ hne k l hkl
      (by rw [← swapPoint_combineCoords yq x k, ← swapPoint_combineCoords yq x l, h])
  have h2 := ((isFeasibleP4_iff_isFeasibleP3_preimage C D yq x y δ).mp hfeas).to_isFeasibleP2 hhx
    hne'
  rw [isFeasibleP2_iff, xCoord_combineCoords, yCoord_combineCoords] at h2 ⊢
  refine ⟨h2.2.1, h2.1, h2.2.2.2.1, h2.2.2.1, fun n ↦ ?_, fun k l hkl ↦ ?_⟩
  · have hn := h2.2.2.2.2.1 n
    rwa [Set.mem_preimage, swapPoint_combineCoords] at hn
  · have h := h2.2.2.2.2.2 k l hkl
    rw [← swapPoint_combineCoords y x k, ← swapPoint_combineCoords y x l, ← map_sub,
      swapPoint.norm_map]
    exact h

/-- Specification that `(xStar, δStar)` is a global maximizer of subproblem (P3). -/
def IsP3Maximizer {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (xp y xStar : Fin N → ℝ) (δStar : ℝ) : Prop :=
  IsFeasibleP3 C D xp y xStar δStar ∧ ∀ x δ, IsFeasibleP3 C D xp y x δ → δ ≤ δStar

theorem isP3Maximizer_def {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (xp y xStar : Fin N → ℝ) (δStar : ℝ) :
    IsP3Maximizer C D xp y xStar δStar =
      (IsFeasibleP3 C D xp y xStar δStar ∧ ∀ x δ, IsFeasibleP3 C D xp y x δ → δ ≤ δStar) := by rfl

@[simp]
theorem isP3Maximizer_iff {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (xp y xStar : Fin N → ℝ) (δStar : ℝ) :
    IsP3Maximizer C D xp y xStar δStar ↔
      IsFeasibleP3 C D xp y xStar δStar ∧ ∀ x δ, IsFeasibleP3 C D xp y x δ → δ ≤ δStar := by rfl

/-- Specification that `(yStar, δStar)` is a global maximizer of subproblem (P4). -/
def IsP4Maximizer {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (yq x yStar : Fin N → ℝ) (δStar : ℝ) : Prop :=
  IsFeasibleP4 C D yq x yStar δStar ∧ ∀ y δ, IsFeasibleP4 C D yq x y δ → δ ≤ δStar

theorem isP4Maximizer_def {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (yq x yStar : Fin N → ℝ) (δStar : ℝ) :
    IsP4Maximizer C D yq x yStar δStar =
      (IsFeasibleP4 C D yq x yStar δStar ∧ ∀ y δ, IsFeasibleP4 C D yq x y δ → δ ≤ δStar) := by rfl

@[simp]
theorem isP4Maximizer_iff {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (yq x yStar : Fin N → ℝ) (δStar : ℝ) :
    IsP4Maximizer C D yq x yStar δStar ↔
      IsFeasibleP4 C D yq x yStar δStar ∧ ∀ y δ, IsFeasibleP4 C D yq x y δ → δ ≤ δStar := by rfl

theorem isP4Maximizer_iff_isP3Maximizer_preimage {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ) (yq x yStar : Fin N → ℝ) (δStar : ℝ) :
    IsP4Maximizer C D yq x yStar δStar ↔
      IsP3Maximizer (swapPoint ⁻¹' C) D yq x yStar δStar := by
  simp only [isP4Maximizer_iff, isP3Maximizer_iff, isFeasibleP4_iff_isFeasibleP3_preimage]

private lemma continuous_combineCoords {N : ℕ} (y : Fin N → ℝ) (n : Fin N) :
    Continuous fun x : Fin N → ℝ ↦ combineCoords x y n := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_apply n
  · exact continuous_const

private lemma isCompact_coordSlice {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsCompact C) (y : Fin N → ℝ) :
    IsCompact {x : Fin N → ℝ | ∀ n : Fin N, combineCoords x y n ∈ C} := by
  have hpi : IsCompact {r : Fin N → EuclideanSpace ℝ (Fin 2) | ∀ n : Fin N, r n ∈ C} :=
    isCompact_pi_infinite fun _ ↦ hC
  have hx_cont : Continuous (xCoord (N := N)) := by
    rw [show (xCoord (N := N)) = fun r n ↦ r n 0 from funext xCoord_def]
    exact continuous_pi fun n ↦ ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).comp
      (continuous_apply n)
  have himg : IsCompact (xCoord '' {r : Fin N → EuclideanSpace ℝ (Fin 2) | ∀ n, r n ∈ C}) :=
    hpi.image hx_cont
  have hsub : {x : Fin N → ℝ | ∀ n : Fin N, combineCoords x y n ∈ C} ⊆
      xCoord '' {r : Fin N → EuclideanSpace ℝ (Fin 2) | ∀ n, r n ∈ C} := fun x hx ↦
    ⟨combineCoords x y, hx, xCoord_combineCoords x y⟩
  have hclosed : IsClosed {x : Fin N → ℝ | ∀ n : Fin N, combineCoords x y n ∈ C} := by
    rw [show {x : Fin N → ℝ | ∀ n : Fin N, combineCoords x y n ∈ C} =
        ⋂ n : Fin N, (fun x ↦ combineCoords x y n) ⁻¹' C by ext x; simp]
    exact isClosed_iInter fun n ↦ hC.isClosed.preimage (continuous_combineCoords y n)
  exact himg.of_isClosed_subset hclosed hsub

private lemma continuous_g1Taylor {N : ℕ} (xp : Fin N → ℝ) :
    Continuous fun x : Fin N → ℝ ↦ g1Taylor x xp := by
  simp_rw [g1Taylor_def, dotProduct, Matrix.mulVec]
  exact (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
    (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul
      (continuous_apply j)))).sub continuous_const

private lemma continuous_g2Ratio {N : ℕ} (y : Fin N → ℝ) :
    Continuous fun x : Fin N → ℝ ↦ g2Ratio x y := by
  simp_rw [g2Ratio_def, dotProduct, Matrix.mulVec]
  exact ((continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul
    continuous_const).pow 2).div_const _

private def p3CompactSlice {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D c : ℝ)
    (xp y : Fin N → ℝ) : Set ((Fin N → ℝ) × ℝ) :=
  {p | IsFeasibleP3 C D xp y p.1 p.2 ∧ c ≤ p.2}

private lemma isCompact_p3CompactSlice {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsCompact C) (D : ℝ) {c : ℝ} (hc : 0 < c) (xp y : Fin N → ℝ) :
    IsCompact (p3CompactSlice C D c xp y) := by
  let Kx : Set (Fin N → ℝ) := {x | ∀ n, combineCoords x y n ∈ C}
  let K₁ : Set ((Fin N → ℝ) × ℝ) := {p | p.2 ≤ g1Taylor p.1 xp - g2Ratio p.1 y}
  let K₂ : Set ((Fin N → ℝ) × ℝ) :=
    {p | (y ⬝ᵥ (centeringBMatrix N *ᵥ p.1)) ^ 2 ≤ (g1Quad y - p.2) * g1Taylor p.1 xp}
  let K₃ : Set ((Fin N → ℝ) × ℝ) :=
    ⋂ k : Fin N, ⋂ l : Fin N, {p | k ≠ l → D * ‖combineCoords xp y k - combineCoords xp y l‖ ≤
      inner ℝ (combineCoords xp y k - combineCoords xp y l)
        (combineCoords p.1 y k - combineCoords p.1 y l)}
  let K : Set ((Fin N → ℝ) × ℝ) := (Kx ×ˢ Set.Icc c (g1Quad y)) ∩ K₁ ∩ K₂ ∩ K₃
  have hK_prod : IsCompact (Kx ×ˢ Set.Icc c (g1Quad y)) :=
    (isCompact_coordSlice hC y).prod isCompact_Icc
  have hcont_cov : Continuous fun x : Fin N → ℝ ↦ y ⬝ᵥ (centeringBMatrix N *ᵥ x) := by
    simp_rw [dotProduct, Matrix.mulVec]
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j))
  have hK₁_closed : IsClosed K₁ := isClosed_le continuous_snd
    (((continuous_g1Taylor xp).comp continuous_fst).sub
      ((continuous_g2Ratio y).comp continuous_fst))
  have hK₂_closed : IsClosed K₂ := isClosed_le
    ((hcont_cov.comp continuous_fst).pow 2)
    ((continuous_const.sub continuous_snd).mul ((continuous_g1Taylor xp).comp continuous_fst))
  have hK₃_closed : IsClosed K₃ := by
    refine isClosed_iInter fun k ↦ isClosed_iInter fun l ↦ ?_
    by_cases hkl : k = l
    · simp [hkl, isClosed_univ]
    · rw [show {p : (Fin N → ℝ) × ℝ | k ≠ l →
          D * ‖combineCoords xp y k - combineCoords xp y l‖ ≤
            inner ℝ (combineCoords xp y k - combineCoords xp y l)
              (combineCoords p.1 y k - combineCoords p.1 y l)} =
          {p : (Fin N → ℝ) × ℝ | D * ‖combineCoords xp y k - combineCoords xp y l‖ ≤
            inner ℝ (combineCoords xp y k - combineCoords xp y l)
              (combineCoords p.1 y k - combineCoords p.1 y l)} by
        ext p; simp [hkl]]
      exact isClosed_le continuous_const <| Continuous.inner continuous_const <|
        ((continuous_combineCoords y k).comp continuous_fst).sub
          ((continuous_combineCoords y l).comp continuous_fst)
  have hK_compact : IsCompact K := hK_prod.of_isClosed_subset
    (((hK_prod.isClosed.inter hK₁_closed).inter hK₂_closed).inter hK₃_closed)
    (fun p hp ↦ hp.1.1.1)
  have hEq : p3CompactSlice C D c xp y = K := by
    ext ⟨x, δ⟩; constructor
    · rintro ⟨hp, hδc⟩
      rcases (isFeasibleP3_iff C D xp y x δ).mp hp with ⟨_, h30, hδg, h36, hxC, h38⟩
      refine ⟨⟨⟨⟨hxC, ⟨hδc, hδg⟩⟩, h30⟩, h36⟩, ?_⟩
      simpa only [K₃, Set.mem_iInter, Set.mem_ofPred_eq] using h38
    · rintro ⟨⟨⟨⟨hxC, ⟨hδc, hδg⟩⟩, h30⟩, h36⟩, h38⟩
      dsimp only [Kx, K₁, K₂, K₃, Set.mem_ofPred_eq] at hxC h30 h36 h38
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h38
      exact ⟨⟨by linarith [g2Ratio_nonneg x y, hc, hδc, h30], h30, hδg, h36, hxC, h38⟩, hδc⟩
  rw [hEq]; exact hK_compact

/-- Existence of a global maximizer for subproblem (P3) when `C` is compact and
`IsFeasibleP3 C D xp y x₀ δ₀` holds for some `(x₀, δ₀)` with `0 ≤ δ₀`. -/
theorem exists_isP3Maximizer_of_nonneg {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsCompact C) (D : ℝ) {xp y x₀ : Fin N → ℝ} {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hfeas₀ : IsFeasibleP3 C D xp y x₀ δ₀) :
    ∃ xStar δStar, IsP3Maximizer C D xp y xStar δStar ∧ δ₀ ≤ δStar := by
  let S : Set ((Fin N → ℝ) × ℝ) := {p | IsFeasibleP3 C D xp y p.1 p.2}
  have hS_ne : S.Nonempty := ⟨(x₀, δ₀), hfeas₀⟩
  have hS_bdd : BddAbove (Prod.snd '' S) := ⟨g1Quad y, by rintro _ ⟨p, hp, rfl⟩; exact hp.2.2.1⟩
  let δmax : ℝ := sSup (Prod.snd '' S)
  have hδ₀_le : δ₀ ≤ δmax := le_csSup hS_bdd ⟨(x₀, δ₀), hfeas₀, rfl⟩
  rcases eq_or_lt_of_le hδ₀_le with hEq | hLt
  · refine ⟨x₀, δ₀, ⟨hfeas₀, fun x δ hx ↦ ?_⟩, le_rfl⟩
    exact (le_csSup hS_bdd ⟨(x, δ), hx, rfl⟩).trans hEq.symm.le
  · obtain ⟨_, ⟨p_c, hp_c, rfl⟩, hpc_gt⟩ :=
      exists_lt_of_lt_csSup (hS_ne.image _) (show (δ₀ + δmax) / 2 < δmax by dsimp [δmax]; linarith)
    have hc_pos : 0 < (δ₀ + δmax) / 2 := by dsimp [δmax] at *; linarith
    have hK := isCompact_p3CompactSlice hC D hc_pos xp y
    obtain ⟨⟨xStar, δStar⟩, hmem, hmax⟩ := hK.exists_isMaxOn
      ⟨p_c, hp_c, hpc_gt.le⟩ continuous_snd.continuousOn
    refine ⟨xStar, δStar, ⟨hmem.1, fun x δ hx ↦ ?_⟩, ?_⟩
    · by_cases hδ_gt : (δ₀ + δmax) / 2 ≤ δ
      · exact hmax (show (x, δ) ∈ p3CompactSlice C D ((δ₀ + δmax) / 2) xp y from ⟨hx, hδ_gt⟩)
      · exact (not_le.mp hδ_gt).le.trans hmem.2
    · exact (by linarith : δ₀ ≤ (δ₀ + δmax) / 2).trans hmem.2

/-- Existence of a global maximizer of (P3) exceeding `min(G(x^p, y), G(y, x^p))` whenever
`C` is compact and `(combineCoords xp y, δ₀)` is feasible for problem (P2). -/
theorem exists_isP3Maximizer_of_isFeasibleP2 {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsCompact C) {D δ₀ : ℝ} {xp y : Fin N → ℝ}
    (hfeas : IsFeasibleP2 C D (combineCoords xp y) δ₀) :
    ∃ xStar δStar, IsP3Maximizer C D xp y xStar δStar ∧ min (gObj xp y) (gObj y xp) ≤ δStar :=
  exists_isP3Maximizer_of_nonneg hC D (le_min (gObj_nonneg xp y) (gObj_nonneg y xp))
    (isFeasibleP3_self_min_gObj hfeas)

/-- Existence of a global maximizer of (P4) exceeding `min(G(x, y^q), G(y^q, x))` whenever
`C` is compact and `(combineCoords x yq, δ₀)` is feasible for problem (P2). -/
theorem exists_isP4Maximizer_of_isFeasibleP2 {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsCompact C) {D δ₀ : ℝ} {yq x : Fin N → ℝ}
    (hfeas : IsFeasibleP2 C D (combineCoords x yq) δ₀) :
    ∃ yStar δStar, IsP4Maximizer C D yq x yStar δStar ∧ min (gObj x yq) (gObj yq x) ≤ δStar := by
  have hfeas' : IsFeasibleP2 (swapPoint ⁻¹' C) D (combineCoords yq x) δ₀ := by
    rw [isFeasibleP2_iff, xCoord_combineCoords, yCoord_combineCoords] at hfeas ⊢
    refine ⟨hfeas.2.1, hfeas.1, hfeas.2.2.2.1, hfeas.2.2.1, fun n ↦ ?_, fun k l hkl ↦ ?_⟩
    · rw [Set.mem_preimage, swapPoint_combineCoords]; exact hfeas.2.2.2.2.1 n
    · have h := hfeas.2.2.2.2.2 k l hkl
      rwa [← swapPoint_combineCoords yq x k, ← swapPoint_combineCoords yq x l, ← map_sub,
        swapPoint.norm_map] at h
  have hC' : IsCompact (swapPoint ⁻¹' C) := swapPoint.toHomeomorph.isCompact_preimage.mpr hC
  obtain ⟨yStar, δStar, hmax, hmin⟩ := exists_isP3Maximizer_of_isFeasibleP2 hC' hfeas'
  exact ⟨yStar, δStar, (isP4Maximizer_iff_isP3Maximizer_preimage C D yq x yStar δStar).mpr hmax,
    by simpa only [min_comm] using hmin⟩

end Papers.arxiv_2405_01215
