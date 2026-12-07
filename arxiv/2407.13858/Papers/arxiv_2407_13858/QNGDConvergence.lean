module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Aamir Sohail, Mohsen Heidari, S.
   Sandeep Pradhan, "Quantum Natural Stochastic Pairwise Coordinate Descent", arXiv:2407.13858
   (v2), https://arxiv.org/abs/2407.13858v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2407_13858.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Convergence Analysis of Quantum Natural Gradient Descent (Supplementary Notes 2–3)

This module formalizes Supplementary Notes 2 and 3 of Sohail, Heidari, and Pradhan,
*Quantum Natural Stochastic Pairwise Coordinate Descent* (`arXiv:2407.13858v2`):

1. **PL and QGI inequalities, quadratic-norm smoothness, and Theorem A.1** (Supplementary Note 2):
   `SatisfiesPL` (bridged to `TauCeti.IsPolyakLojasiewicz` on `EuclideanSpace ℝ (Fin c)`),
   `SatisfiesQGI`, `quadNormSq` (bridged to `Matrix.quadOverLin`), `IsQuadSmooth`, `qngdIterate`,
   `qngd_one_step`, `qngd_mu_le_L`, `qngd_convergence`, and the two Supplementary Note 2
   counterexamples (`unsquared_quadSmooth_and_qgi_forces_const`, `qngd_ratio_eq_one_attained`).
2. **Polar-coordinate non-convex loss** (Supplementary Note 2, Example 1): `polarLoss`,
   `polarGrad`, `polarMetric`, partial derivatives, stationary points, failure of PL, exact QGI
   identity, saddle-point limits equal to `1`, and QGI on `r > 0` for `μ ∈ (0, 1]`.
3. **One-qubit Pauli-X VQE example** (Supplementary Note 3): `vqeUnitary`, `vqeInitState`,
   `vqeState`, `vqeGrad`, exact expectation `cos θ cos φ`, exact Fubini–Study metric
   `diag(cos² φ / 4, 1 / 4)`, singular boundary global-phase identities on `B₁` and `B₂`, failure
   of PL, exact QGI quadratic form `4 (1 - cos² θ cos² φ)`, saddle-point limits equal to `4`,
   failure of uniform QGI on `[0, π) × [π/2, 3π/2]`, and the sharp repaired QGI bound on every
   subrectangle `[0, θ₀] × [π/2, 3π/2]` (`θ₀ < π`).

## Source correspondence

- `SupplementMaterial_npj.tex` lines 203–291 (Supplementary Note 2: Definitions 3–4, Example 1,
  Quadratic-Norm Smoothness Assumption, Theorem A.1)
- `SupplementMaterial_npj.tex` lines 293–398 (Supplementary Note 3: 1-qubit Pauli-X VQE example)

## Formalization Notes

See `README.md#formalization-notes` for details on `arXiv:2407.13858v2`:
- Supplementary Note 2 (`SupplementMaterial_npj.tex:250,288`): Eq. (A.5) omits the square on the
  quadratic norm (forcing any differentiable QGI function on `ℝ` to be constant), and `μ / L = 1`
  is attained on a non-constant quadratic loss.
- Supplementary Note 3 (`SupplementMaterial_npj.tex:395-397`): the saddle-point limits of
  `∇Lᵀ F⁻¹ ∇L` equal `4` rather than `1`, and uniform QGI fails on `[0, π) × [π/2, 3π/2]` near
  `(π, π)`, while holding on `[0, θ₀] × [π/2, 3π/2]` (`0 ≤ θ₀ < π`) with
  `μ₀ = 2 (1 + min(0, cos θ₀))`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix BigOperators

namespace Papers.arxiv_2407_13858

/-! ### Supplementary Note 2: PL, QGI, Quadratic-Norm Smoothness, and Theorem A.1 -/

section QNGDTheory

/-- Polyak–Łojasiewicz (PL) inequality on coordinate vectors (Supplementary Note 2, Definition 3,
`def:PLinequality`, `eqn:PLinequality`). -/
@[expose]
def SatisfiesPL {κ : Type*} [Fintype κ] (μ : ℝ) (θStar : κ → ℝ)
    (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) : Prop :=
  ∀ θ, μ * (L θ - L θStar) ≤ (1 / 2 : ℝ) * (gradL θ ⬝ᵥ gradL θ)

/-- Bridge between `SatisfiesPL` on `Fin c → ℝ` and `TauCeti.IsPolyakLojasiewicz` on
`EuclideanSpace ℝ (Fin c)`. -/
theorem satisfiesPL_iff_isPolyakLojasiewicz {c : ℕ} {μ : ℝ} {θStar : Fin c → ℝ}
    {L : (Fin c → ℝ) → ℝ} {gradL : (Fin c → ℝ) → (Fin c → ℝ)}
    (hμ : 0 < μ) (hmin : ∀ θ, L θStar ≤ L θ) :
    SatisfiesPL μ θStar L gradL ↔
      TauCeti.IsPolyakLojasiewicz μ (L θStar)
        (fun x : EuclideanSpace ℝ (Fin c) ↦ L x.ofLp)
        (fun x : EuclideanSpace ℝ (Fin c) ↦ WithLp.toLp 2 (gradL x.ofLp)) := by
  have hnorm : ∀ v : Fin c → ℝ, ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨fun hPL ↦ ⟨hμ, fun x ↦ ⟨hmin x.ofLp, by rw [hnorm]; linarith [hPL x.ofLp]⟩⟩,
    fun ⟨_, h⟩ θ ↦ ?_⟩
  have hθ := (h (WithLp.toLp 2 θ)).2
  rw [hnorm] at hθ; linarith

/-- Quadratic Geometric Information (QGI) inequality with respect to a metric tensor `F`
(Supplementary Note 2, Definition 4, `eqn:QGI_inequality`). -/
def SatisfiesQGI {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → ℝ) → Matrix κ κ ℝ) (μ : ℝ) (θStar : κ → ℝ)
    (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) : Prop :=
  ∀ θ, μ * (L θ - L θStar) ≤ (1 / 2 : ℝ) * (gradL θ ⬝ᵥ (F θ)⁻¹.mulVec (gradL θ))

/-- Definitional characterization of `SatisfiesQGI`. -/
lemma SatisfiesQGI_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → ℝ) → Matrix κ κ ℝ) (μ : ℝ) (θStar : κ → ℝ)
    (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) :
    SatisfiesQGI F μ θStar L gradL ↔
      ∀ θ, μ * (L θ - L θStar) ≤ (1 / 2 : ℝ) * (gradL θ ⬝ᵥ (F θ)⁻¹.mulVec (gradL θ)) := by
  unfold SatisfiesQGI; rfl

/-- Squared quadratic norm `‖v‖_F² = vᵀ F v` induced by a matrix `F`. -/
def quadNormSq {κ : Type*} [Fintype κ] (F : Matrix κ κ ℝ) (v : κ → ℝ) : ℝ :=
  v ⬝ᵥ F.mulVec v

/-- Definitional unfolding of `quadNormSq`. -/
lemma quadNormSq_def {κ : Type*} [Fintype κ] (F : Matrix κ κ ℝ) (v : κ → ℝ) :
    quadNormSq F v = v ⬝ᵥ F.mulVec v := by rfl

/-- Bridge connecting `quadNormSq F⁻¹ v` to the `(0, 0)` entry of `Matrix.quadOverLin`. -/
lemma quadNormSq_inv_eq_quadOverLin {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : Matrix κ κ ℝ) (v : κ → ℝ) :
    quadNormSq F⁻¹ v =
      Matrix.quadOverLin (Matrix.of fun i (_ : Fin 1) ↦ v i) F 0 0 := by
  simp only [quadNormSq, Matrix.quadOverLin_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic-norm `L`-smoothness assumption (`SupplementMaterial_npj.tex:246-253`), with the
quadratic norm squared in (a) as used in the proof of Theorem A.1 (`eqn:LsmoothQuadratic1`,
`eqn:LsmoothQuadratic2`). -/
def IsQuadSmooth {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → ℝ) → Matrix κ κ ℝ) (Ls : ℝ) (θStar : κ → ℝ)
    (L : (κ → ℝ) → ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) : Prop :=
  0 < Ls ∧
    (∀ θ₁ θ₂, L θ₂ ≤ L θ₁ + gradL θ₁ ⬝ᵥ (θ₂ - θ₁) +
      (Ls / 2) * quadNormSq (F θ₁) (θ₂ - θ₁)) ∧
    (∀ θ, quadNormSq (F θ)⁻¹ (gradL θ) ≤ 2 * Ls * (L θ - L θStar))

/-- For positive definite `F`, `‖F⁻¹ v‖_F² = ‖v‖_{F⁻¹}²`. -/
lemma quadNormSq_inv_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : Matrix κ κ ℝ} (hF : F.PosDef) (v : κ → ℝ) :
    quadNormSq F (F⁻¹.mulVec v) = quadNormSq F⁻¹ v := by
  have hunit : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).1 hF.isUnit
  unfold quadNormSq
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv F hunit, Matrix.one_mulVec, dotProduct_comm]

/-- Quantum Natural Gradient Descent (QNGD) iterates `θ_{t+1} = θ_t - η F(θ_t)⁻¹ ∇L(θ_t)`
(Supplementary Note 2, Theorem A.1). -/
def qngdIterate {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → ℝ) → Matrix κ κ ℝ) (gradL : (κ → ℝ) → (κ → ℝ))
    (η : ℝ) (θ₀ : κ → ℝ) : ℕ → (κ → ℝ)
  | 0 => θ₀
  | t + 1 =>
    let θt := qngdIterate F gradL η θ₀ t
    θt - η • (F θt)⁻¹.mulVec (gradL θt)

@[simp]
lemma qngdIterate_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → ℝ) → Matrix κ κ ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) (η : ℝ) (θ₀ : κ → ℝ) :
    qngdIterate F gradL η θ₀ 0 = θ₀ := by rfl

@[simp]
lemma qngdIterate_succ {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : (κ → ℝ) → Matrix κ κ ℝ) (gradL : (κ → ℝ) → (κ → ℝ)) (η : ℝ) (θ₀ : κ → ℝ) (t : ℕ) :
    qngdIterate F gradL η θ₀ (t + 1) =
      qngdIterate F gradL η θ₀ t -
        η • (F (qngdIterate F gradL η θ₀ t))⁻¹.mulVec (gradL (qngdIterate F gradL η θ₀ t)) := by
  rfl

/-- One-step QNGD contraction inequality at step size `η = Ls⁻¹`
(`SupplementMaterial_npj.tex:274-285`). -/
theorem qngd_one_step {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : (κ → ℝ) → Matrix κ κ ℝ} {Ls μ : ℝ} {θStar : κ → ℝ}
    {L : (κ → ℝ) → ℝ} {gradL : (κ → ℝ) → (κ → ℝ)}
    (hF : ∀ θ, (F θ).PosDef)
    (hSmooth : IsQuadSmooth F Ls θStar L gradL)
    (hQGI : SatisfiesQGI F μ θStar L gradL) (θ : κ → ℝ) :
    L (θ - Ls⁻¹ • (F θ)⁻¹.mulVec (gradL θ)) - L θStar ≤
      (1 - μ / Ls) * (L θ - L θStar) := by
  obtain ⟨hLs, hUpper, _⟩ := hSmooth
  set d := (F θ)⁻¹.mulVec (gradL θ)
  have hstep := hUpper θ (θ - Ls⁻¹ • d)
  rw [show θ - Ls⁻¹ • d - θ = -(Ls⁻¹ • d) by abel] at hstep
  have hdot : gradL θ ⬝ᵥ -(Ls⁻¹ • d) = -(Ls⁻¹ * (gradL θ ⬝ᵥ d)) := by
    rw [dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have hquad : quadNormSq (F θ) (-(Ls⁻¹ • d)) = Ls⁻¹ ^ 2 * (gradL θ ⬝ᵥ d) := by
    have hneg : quadNormSq (F θ) (-(Ls⁻¹ • d)) = Ls⁻¹ ^ 2 * quadNormSq (F θ) d := by
      simp only [quadNormSq, Matrix.mulVec_neg, Matrix.mulVec_smul, neg_dotProduct,
        dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rw [hneg, quadNormSq_inv_mulVec (hF θ) (gradL θ), quadNormSq_def]
  rw [hdot, hquad] at hstep
  have hcoef : -(Ls⁻¹ * (gradL θ ⬝ᵥ d)) + Ls / 2 * (Ls⁻¹ ^ 2 * (gradL θ ⬝ᵥ d)) =
      -(1 / (2 * Ls)) * (gradL θ ⬝ᵥ d) := by
    have hne : Ls ≠ 0 := hLs.ne'; field_simp; ring
  have hscale : (μ / Ls) * (L θ - L θStar) ≤ (1 / (2 * Ls)) * (gradL θ ⬝ᵥ d) := by
    have hmul := mul_le_mul_of_nonneg_left (hQGI θ) (inv_nonneg.2 hLs.le)
    have hlhs : Ls⁻¹ * (μ * (L θ - L θStar)) = (μ / Ls) * (L θ - L θStar) := by ring
    have hrhs : Ls⁻¹ * ((1 / 2 : ℝ) * (gradL θ ⬝ᵥ d)) = (1 / (2 * Ls)) * (gradL θ ⬝ᵥ d) := by
      ring
    linarith
  linarith

/-- Sharp ratio bound from `IsQuadSmooth` and `SatisfiesQGI`: `0 < μ / Ls`, and either `L` is
constant or `μ / Ls ≤ 1` (repaired form of `SupplementMaterial_npj.tex:288`). -/
theorem qngd_mu_le_L {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : (κ → ℝ) → Matrix κ κ ℝ} {Ls μ : ℝ} {θStar : κ → ℝ}
    {L : (κ → ℝ) → ℝ} {gradL : (κ → ℝ) → (κ → ℝ)}
    (hSmooth : IsQuadSmooth F Ls θStar L gradL)
    (hQGI : SatisfiesQGI F μ θStar L gradL)
    (hμ : 0 < μ) (hmin : ∀ θ, L θStar ≤ L θ) :
    0 < μ / Ls ∧ ((∀ θ, L θ = L θStar) ∨ μ / Ls ≤ 1) := by
  obtain ⟨hLs, _, hLower⟩ := hSmooth
  refine ⟨div_pos hμ hLs, ?_⟩
  by_cases hconst : ∀ θ, L θ = L θStar
  · exact Or.inl hconst
  · right
    push Not at hconst
    obtain ⟨θ, hne⟩ := hconst
    have hpos : 0 < L θ - L θStar := sub_pos.2 (lt_of_le_of_ne (hmin θ) (Ne.symm hne))
    have h1 := hQGI θ
    have h2 := hLower θ
    rw [quadNormSq_def] at h2
    exact (div_le_one hLs).2 (le_of_mul_le_mul_right (by linarith) hpos)

/-- **Theorem A.1 (`thm:QNGDconv`, `eq:SQNGDconvergence_rate`)**: global exponential convergence
of QNGD with fixed learning rate `η = Ls⁻¹` under `IsQuadSmooth` and `SatisfiesQGI`. -/
theorem qngd_convergence {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : (κ → ℝ) → Matrix κ κ ℝ} {Ls μ : ℝ} {θStar : κ → ℝ}
    {L : (κ → ℝ) → ℝ} {gradL : (κ → ℝ) → (κ → ℝ)}
    (hF : ∀ θ, (F θ).PosDef)
    (hSmooth : IsQuadSmooth F Ls θStar L gradL)
    (hQGI : SatisfiesQGI F μ θStar L gradL)
    (hμ : 0 < μ) (hmin : ∀ θ, L θStar ≤ L θ) (θ₀ : κ → ℝ) :
    0 < μ / Ls ∧
      ∀ t : ℕ, L (qngdIterate F gradL Ls⁻¹ θ₀ t) - L θStar ≤
        (1 - μ / Ls) ^ t * (L θ₀ - L θStar) := by
  obtain ⟨hpos, hcase⟩ := qngd_mu_le_L hSmooth hQGI hμ hmin
  refine ⟨hpos, fun t ↦ ?_⟩
  rcases hcase with hconst | hle
  · rw [hconst (qngdIterate F gradL Ls⁻¹ θ₀ t), hconst θ₀, sub_self, mul_zero]
  · have hnonneg : 0 ≤ 1 - μ / Ls := sub_nonneg.2 hle
    induction t with
    | zero => simp
    | succ k ih =>
      rw [qngdIterate_succ, pow_succ', mul_assoc]
      exact (qngd_one_step hF hSmooth hQGI _).trans (mul_le_mul_of_nonneg_left ih hnonneg)

/-! #### Erratum 2: Unsquared Eq. (A.5) and attainment of `μ / Ls = 1` -/

private lemma exists_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {a b d : ℝ}
    (hab : a < b) (hd : HasDerivAt f d a) (hd_pos : 0 < d) :
    ∃ t ∈ Set.Ioo a b, f a < f t := by
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd.hasDerivWithinAt
  obtain ⟨t, ht_slope, ht_ioo⟩ :=
    ((hlim.eventually (Ioi_mem_nhds hd_pos)).and (Ioo_mem_nhdsGT hab)).exists
  refine ⟨t, ht_ioo, ?_⟩
  rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.2 ht_ioo.1)] at ht_slope
  linarith

private lemma exists_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {a b d : ℝ}
    (hab : a < b) (hd : HasDerivAt f d b) (hd_neg : d < 0) :
    ∃ t ∈ Set.Ioo a b, f b < f t := by
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1 hd.hasDerivWithinAt
  obtain ⟨t, ht_slope, ht_ioo⟩ :=
    ((hlim.eventually (Iio_mem_nhds hd_neg)).and (Ioo_mem_nhdsLT hab)).exists
  refine ⟨t, ht_ioo, ?_⟩
  rw [slope_def_field, div_neg_iff] at ht_slope
  rcases ht_slope with ⟨hnum, _⟩ | ⟨_, hden⟩
  · linarith
  · linarith [ht_ioo.2]

private lemma unsquared_contradiction_of_pos_deriv
    {f f' : ℝ → ℝ} {Ls μ xStar x₀ : ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hμ : 0 < μ)
    (hQGI : ∀ x, μ * (f x - f xStar) ≤ (1 / 2 : ℝ) * (f' x) ^ 2)
    (hbdd : ∀ x, f x - f xStar ≤ Ls ^ 2 / (8 * μ))
    (hgt : f xStar < f x₀) (hd0 : 0 < f' x₀) : False := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hderiv x).continuousAt
  have hne0 : ∀ x, f xStar < f x → f' x ≠ 0 := fun x hx h0 ↦ by
    have hq := hQGI x; rw [h0] at hq; nlinarith [mul_pos hμ (sub_pos.2 hx)]
  have hno_interior_max : ∀ b, x₀ < b →
      (∀ m ∈ Set.Icc x₀ b, IsMaxOn f (Set.Icc x₀ b) m → m ≠ b) → False := by
    intro b hab hnb
    obtain ⟨m, hmIcc, hmMax⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab.le) hcont.continuousOn
    have hm_ne_x0 : m ≠ x₀ := by
      intro h; rw [h] at hmMax
      obtain ⟨t, htIoo, hft⟩ := exists_gt_of_hasDerivAt_pos hab (hderiv x₀) hd0
      exact not_lt_of_ge (hmMax (Set.Ioo_subset_Icc_self htIoo)) hft
    have hmIoo : m ∈ Set.Ioo x₀ b :=
      ⟨lt_of_le_of_ne hmIcc.1 (Ne.symm hm_ne_x0), lt_of_le_of_ne hmIcc.2 (hnb m hmIcc hmMax)⟩
    have hfm0 := (hmMax.isLocalMax (Icc_mem_nhds hmIoo.1 hmIoo.2)).hasDerivAt_eq_zero (hderiv m)
    exact hne0 m (lt_of_lt_of_le hgt (hmMax (Set.left_mem_Icc.2 hab.le))) hfm0
  have hge : ∀ x, x₀ ≤ x → f x₀ ≤ f x := by
    intro b hb; by_contra hlt; push Not at hlt
    have hab : x₀ < b := lt_of_le_of_ne hb (by rintro rfl; exact lt_irrefl _ hlt)
    exact hno_interior_max b hab fun m _ hmMax hmb ↦ by
      rw [hmb] at hmMax; exact not_lt_of_ge (hmMax (Set.left_mem_Icc.2 hb)) hlt
  have hd_pos_all : ∀ x, x₀ ≤ x → 0 < f' x := by
    intro b hb
    rcases eq_or_lt_of_le hb with rfl | hab
    · exact hd0
    · by_contra hle; push Not at hle
      have hneg : f' b < 0 := lt_of_le_of_ne hle (hne0 b (lt_of_lt_of_le hgt (hge b hb)))
      exact hno_interior_max b hab fun m _ hmMax hmb ↦ by
        rw [hmb] at hmMax
        obtain ⟨t, htIoo, hft⟩ := exists_gt_of_hasDerivAt_neg hab (hderiv b) hneg
        exact not_lt_of_ge (hmMax (Set.Ioo_subset_Icc_self htIoo)) hft
  set c := Real.sqrt (2 * μ * (f x₀ - f xStar))
  have hc_pos : 0 < c := Real.sqrt_pos.2 (mul_pos (mul_pos two_pos hμ) (sub_pos.2 hgt))
  have hd_ge : ∀ x, x₀ ≤ x → c ≤ f' x := fun x hx ↦ by
    have hsq : c ^ 2 ≤ (f' x) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hμ.le) (sub_nonneg.2 hgt.le))]
      nlinarith [hQGI x, hge x hx]
    nlinarith [(hd_pos_all x hx).le]
  set T := (Ls ^ 2 / (8 * μ) + 1) / c
  have hT_pos : 0 < T := div_pos (by positivity) hc_pos
  obtain ⟨ξ, hξIoo, hslope⟩ :=
    exists_hasDerivAt_eq_slope f f' (by linarith : x₀ < x₀ + T) hcont.continuousOn
      (fun x _ ↦ hderiv x)
  have hcξ : c ≤ f' ξ := hd_ge ξ hξIoo.1.le
  rw [hslope, add_sub_cancel_left] at hcξ
  have hgrow : c * T ≤ f (x₀ + T) - f x₀ := (le_div_iff₀ hT_pos).1 hcξ
  have hcT : c * T = Ls ^ 2 / (8 * μ) + 1 := mul_div_cancel₀ _ hc_pos.ne'
  linarith [hbdd (x₀ + T)]

/-- **Erratum 2 (Part 1)**: If a differentiable function `f : ℝ → ℝ` with global minimum at
`xStar` satisfies QGI with `μ > 0` and the literal unsquared Eq. (A.5)
(`SupplementMaterial_npj.tex:250`), then `f` is necessarily constant. -/
theorem unsquared_quadSmooth_and_qgi_forces_const
    {f f' : ℝ → ℝ} {Ls μ xStar : ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hmin : ∀ x, f xStar ≤ f x)
    (hμ : 0 < μ)
    (hQGI : ∀ x, μ * (f x - f xStar) ≤ (1 / 2 : ℝ) * (f' x) ^ 2)
    (hUnsq : ∀ x y, f y ≤ f x + f' x * (y - x) + (Ls / 2) * |y - x|) :
    ∀ x, f x = f xStar := by
  have hray : ∀ x s : ℝ, |s| = 1 → -(Ls / 2) ≤ s * f' x := by
    intro x s hs
    by_contra hlt; push Not at hlt
    set c := -(s * f' x + Ls / 2)
    have hc : 0 < c := by simp only [c]; linarith
    set R := max 1 ((f x - f xStar) / c + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hprod : f x - f xStar < R * c :=
      (div_lt_iff₀ hc).1 (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
    have hstep := hUnsq x (x + s * R)
    rw [add_sub_cancel_left, abs_mul, hs, one_mul, abs_of_pos hR_pos] at hstep
    have hmin' := hmin (x + s * R)
    simp only [c] at hprod; linarith
  have hbdd : ∀ x, f x - f xStar ≤ Ls ^ 2 / (8 * μ) := fun x ↦ by
    have hlo : -(Ls / 2) ≤ f' x := by simpa using hray x 1 (by norm_num)
    have hhi : f' x ≤ Ls / 2 := by
      have := hray x (-1) (by norm_num); linarith
    have hsq : (f' x) ^ 2 ≤ (Ls / 2) ^ 2 := by nlinarith
    have hmul : μ * (f x - f xStar) ≤ Ls ^ 2 / 8 := by nlinarith [hQGI x]
    rw [le_div_iff₀ (by positivity)]; linarith
  intro x₀; by_contra hne
  have hgt : f xStar < f x₀ := lt_of_le_of_ne (hmin x₀) (Ne.symm hne)
  have hd_ne : f' x₀ ≠ 0 := fun h0 ↦ by
    have hq := hQGI x₀; rw [h0] at hq; nlinarith [mul_pos hμ (sub_pos.2 hgt)]
  rcases lt_or_gt_of_ne hd_ne with hneg | hpos
  · let g : ℝ → ℝ := fun x ↦ f (-x)
    let g' : ℝ → ℝ := fun x ↦ -f' (-x)
    have hg_deriv : ∀ x, HasDerivAt g (g' x) x := fun x ↦ by
      have h : HasDerivAt (fun t ↦ f (-t)) (f' (-x) * (-1)) x :=
        (hderiv (-x)).comp x (hasDerivAt_neg x)
      exact h.congr_deriv (by simp [g'])
    exact unsquared_contradiction_of_pos_deriv (xStar := -xStar) (x₀ := -x₀) hg_deriv hμ
      (fun x ↦ by simpa [g, g'] using hQGI (-x))
      (fun x ↦ by simpa [g] using hbdd (-x))
      (by simpa [g] using hgt) (by simp only [g', neg_neg, Left.neg_pos_iff]; exact hneg)
  · exact unsquared_contradiction_of_pos_deriv hderiv hμ hQGI hbdd hgt hpos

/-- **Erratum 2 (Part 2)**: On `Fin 1 → ℝ`, the non-constant quadratic loss `L(θ) = (1/2) (θ 0)²`
with `F = 1`, `μ = 1`, `Ls = 1` satisfies every hypothesis of Theorem A.1 with `μ / Ls = 1`,
refuting the strict inequality `μ / Ls < 1` at `SupplementMaterial_npj.tex:288`. -/
theorem qngd_ratio_eq_one_attained :
    let F : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let L : (Fin 1 → ℝ) → ℝ := fun θ ↦ (1 / 2 : ℝ) * (θ 0) ^ 2
    let gradL : (Fin 1 → ℝ) → (Fin 1 → ℝ) := id
    (∀ θ, (F θ).PosDef) ∧
      (∀ θ, L 0 ≤ L θ) ∧
      IsQuadSmooth F 1 0 L gradL ∧
      SatisfiesQGI F 1 0 L gradL ∧
      L ![1] ≠ L 0 ∧
      (1 : ℝ) / (1 : ℝ) = 1 := by
  have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := by simp
  refine ⟨fun _ ↦ Matrix.PosDef.one,
    fun θ ↦ by dsimp only; rw [Pi.zero_apply]; linarith [sq_nonneg (θ 0)],
    ?_, ?_, ?_, by norm_num⟩
  · refine ⟨one_pos, fun θ₁ θ₂ ↦ ?_, fun θ ↦ ?_⟩
    · simp only [quadNormSq, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply, id_eq]
      linarith [sq_nonneg (θ₂ 0 - θ₁ 0)]
    · simp only [quadNormSq, hinv1, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one,
        Pi.zero_apply, id_eq]
      linarith
  · intro θ
    simp only [hinv1, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.zero_apply, id_eq]
    linarith
  · norm_num

end QNGDTheory

/-! ### Supplementary Note 2, Example 1: Polar-Coordinate Non-Convex Loss -/

section PolarExample

/-- Polar-coordinate non-convex loss `L(r, θ) = (1/2) [(r cos θ - 1)² + r² sin² θ]`
(`SupplementMaterial_npj.tex:227`). -/
def polarLoss (r θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((r * Real.cos θ - 1) ^ 2 + r ^ 2 * Real.sin θ ^ 2)

/-- Simplified form `L(r, θ) = (1/2) (r² - 2 r cos θ + 1)`. -/
lemma polarLoss_eq (r θ : ℝ) :
    polarLoss r θ = (1 / 2 : ℝ) * (r ^ 2 - 2 * r * Real.cos θ + 1) := by
  unfold polarLoss
  linear_combination (1 / 2 : ℝ) * r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Euclidean gradient `∇L(r, θ) = (r - cos θ, r sin θ)` of `polarLoss`. -/
def polarGrad (r θ : ℝ) : Fin 2 → ℝ :=
  ![r - Real.cos θ, r * Real.sin θ]

/-- Riemannian metric tensor `F(r) = diag(1, r²)` in polar coordinates
(`SupplementMaterial_npj.tex:231-233`). -/
def polarMetric (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, r ^ 2]

/-- Partial derivative `∂L / ∂r = r - cos θ = (polarGrad r θ) 0`. -/
theorem polarLoss_hasPartialDeriv_r (r θ : ℝ) :
    HasDerivAt (fun r' ↦ polarLoss r' θ) (polarGrad r θ 0) r := by
  rw [show (fun r' ↦ polarLoss r' θ) =
      fun r' ↦ (1 / 2 : ℝ) * (r' ^ 2 - 2 * r' * Real.cos θ + 1) from funext (polarLoss_eq · θ)]
  have h1 := hasDerivAt_pow 2 r
  have h2 := ((hasDerivAt_id r).const_mul 2).mul_const (Real.cos θ)
  refine (((h1.sub h2).add_const 1).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [polarGrad, Matrix.cons_val_zero]; ring

/-- Partial derivative `∂L / ∂θ = r sin θ = (polarGrad r θ) 1`. -/
theorem polarLoss_hasPartialDeriv_theta (r θ : ℝ) :
    HasDerivAt (fun θ' ↦ polarLoss r θ') (polarGrad r θ 1) θ := by
  rw [show (fun θ' ↦ polarLoss r θ') =
      fun θ' ↦ (1 / 2 : ℝ) * (r ^ 2 - 2 * r * Real.cos θ' + 1) from funext (polarLoss_eq r)]
  have h1 := (Real.hasDerivAt_cos θ).const_mul (2 * r)
  refine ((((hasDerivAt_const θ (r ^ 2)).sub h1).add_const 1).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [polarGrad, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

/-- `polarLoss` is everywhere nonnegative. -/
theorem polarLoss_nonneg (r θ : ℝ) : 0 ≤ polarLoss r θ := by unfold polarLoss; positivity

/-- Global minimum value `polarLoss 1 0 = 0`. -/
@[simp]
theorem polarLoss_min_eq_zero : polarLoss 1 0 = 0 := by norm_num [polarLoss]

/-- Stationary points `(1, 0)`, `(0, π / 2)`, and `(0, -π / 2)` of `polarLoss`
(`SupplementMaterial_npj.tex:229`). -/
theorem polarGrad_stationary_points :
    polarGrad 1 0 = 0 ∧
      polarGrad 0 (Real.pi / 2) = 0 ∧
      polarGrad 0 (-(Real.pi / 2)) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [polarGrad, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- `polarLoss` fails the PL inequality for every `μ > 0` on `r ≥ 0, |θ| < π`
(`SupplementMaterial_npj.tex:235`). -/
theorem polarLoss_not_PL :
    ∀ μ > 0, ¬ (∀ r θ, 0 ≤ r → |θ| < Real.pi →
      μ * (polarLoss r θ - polarLoss 1 0) ≤ (1 / 2 : ℝ) * (polarGrad r θ ⬝ᵥ polarGrad r θ)) := by
  intro μ hμ hPL
  have hpi : |Real.pi / 2| < Real.pi := by
    rw [abs_of_pos (half_pos Real.pi_pos)]; linarith [Real.pi_pos]
  have h := hPL 0 (Real.pi / 2) le_rfl hpi
  rw [polarLoss_min_eq_zero, polarGrad_stationary_points.2.1,
    show polarLoss 0 (Real.pi / 2) = 1 / 2 by norm_num [polarLoss],
    sub_zero, dotProduct_zero, mul_zero] at h
  linarith

/-- Explicit inverse of `polarMetric r` for `r ≠ 0`. -/
lemma polarMetric_inv {r : ℝ} (hr : r ≠ 0) :
    (polarMetric r)⁻¹ = !![1, 0; 0, (r ^ 2)⁻¹] := by
  have hdet : (polarMetric r).det = r ^ 2 := by simp [polarMetric, Matrix.det_fin_two]
  rw [Matrix.inv_def, hdet, Ring.inverse_eq_inv']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [polarMetric, Matrix.adjugate_fin_two, inv_mul_cancel₀ (pow_ne_zero 2 hr)]

/-- Exact QGI quadratic form identity for `polarLoss`: for all `r ≠ 0`,
`∇L(r, θ)ᵀ F(r)⁻¹ ∇L(r, θ) = 2 L(r, θ)`. -/
theorem polarLoss_qgi_identity {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    polarGrad r θ ⬝ᵥ (polarMetric r)⁻¹.mulVec (polarGrad r θ) = 2 * polarLoss r θ := by
  rw [polarMetric_inv hr, polarLoss_eq]
  simp only [polarGrad, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply]
  have hcancel : r * Real.sin θ * ((r ^ 2)⁻¹ * (r * Real.sin θ)) = Real.sin θ ^ 2 := by
    field_simp [hr]
  linear_combination hcancel + Real.cos_sq_add_sin_sq θ

private lemma polarLoss_qgi_limit_at (θ₀ : ℝ) :
    Tendsto
      (fun p : ℝ × ℝ ↦ polarGrad p.1 p.2 ⬝ᵥ (polarMetric p.1)⁻¹.mulVec (polarGrad p.1 p.2))
      (𝓝[{p : ℝ × ℝ | p.1 ≠ 0}] (0, θ₀))
      (𝓝 1) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ 2 * polarLoss p.1 p.2) := by unfold polarLoss; fun_prop
  have ht := (hcont.continuousAt (x := (0, θ₀))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {p : ℝ × ℝ | p.1 ≠ 0}))
  rw [show 2 * polarLoss 0 θ₀ = 1 by norm_num [polarLoss]] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (polarLoss_qgi_identity hp p.2).symm

/-- Limit of `∇L(r, θ)ᵀ F(r)⁻¹ ∇L(r, θ)` as `(r, θ) → (0, π / 2)` (`r ≠ 0`) equals `1`
(`SupplementMaterial_npj.tex:239`). -/
theorem polarLoss_qgi_limit_saddle_pos :
    Tendsto
      (fun p : ℝ × ℝ ↦ polarGrad p.1 p.2 ⬝ᵥ (polarMetric p.1)⁻¹.mulVec (polarGrad p.1 p.2))
      (𝓝[{p : ℝ × ℝ | p.1 ≠ 0}] (0, Real.pi / 2)) (𝓝 1) :=
  polarLoss_qgi_limit_at (Real.pi / 2)

/-- Limit of `∇L(r, θ)ᵀ F(r)⁻¹ ∇L(r, θ)` as `(r, θ) → (0, -π / 2)` (`r ≠ 0`) equals `1`
(`SupplementMaterial_npj.tex:239`). -/
theorem polarLoss_qgi_limit_saddle_neg :
    Tendsto
      (fun p : ℝ × ℝ ↦ polarGrad p.1 p.2 ⬝ᵥ (polarMetric p.1)⁻¹.mulVec (polarGrad p.1 p.2))
      (𝓝[{p : ℝ × ℝ | p.1 ≠ 0}] (0, -(Real.pi / 2))) (𝓝 1) :=
  polarLoss_qgi_limit_at (-(Real.pi / 2))

/-- `polarLoss` satisfies the QGI inequality for every `μ ∈ (0, 1]` and `r > 0`
(`SupplementMaterial_npj.tex:241`). -/
theorem polarLoss_satisfies_QGI {μ : ℝ} (hμ : μ ∈ Set.Ioc 0 1) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    μ * (polarLoss r θ - polarLoss 1 0) ≤
      (1 / 2 : ℝ) * (polarGrad r θ ⬝ᵥ (polarMetric r)⁻¹.mulVec (polarGrad r θ)) := by
  rw [polarLoss_min_eq_zero, sub_zero, polarLoss_qgi_identity hr.ne']
  nlinarith [hμ.2, polarLoss_nonneg r θ]

end PolarExample

/-! ### Supplementary Note 3: One-Qubit Pauli-X VQE Example and Erratum 3 -/

section VQEExample

/-- Single-qubit parameterized unitary `U(θ, φ)` of Supplementary Note 3
(`SupplementMaterial_npj.tex:308-311`). -/
def vqeUnitary (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Complex.exp (Complex.I * φ) * Real.sin (θ / 2));
     (Real.sin (θ / 2) : ℂ), Complex.exp (Complex.I * φ) * Real.cos (θ / 2)]

/-- Initial single-qubit `|+⟩ = (|0⟩ + |1⟩) / √2` state (`SupplementMaterial_npj.tex:314`). -/
def vqeInitState : Fin 2 → ℂ :=
  ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]

/-- Parameterized VQE state `|ψ(θ, φ)⟩ = U(θ, φ) |+⟩`. -/
def vqeState (p : Fin 2 → ℝ) : Fin 2 → ℂ :=
  (vqeUnitary (p 0) (p 1)).mulVec vqeInitState

/-- Euclidean gradient `∇L(θ, φ) = (-sin θ cos φ, -cos θ sin φ)` of `L(θ, φ) = cos θ cos φ`. -/
def vqeGrad (θ φ : ℝ) : Fin 2 → ℝ :=
  ![-Real.sin θ * Real.cos φ, -Real.cos θ * Real.sin φ]

private lemma star_exp_I_mul_real (φ : ℝ) :
    star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-(Complex.I * (φ : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp

private lemma star_exp_neg_I_mul_real (φ : ℝ) :
    star (Complex.exp (-(Complex.I * (φ : ℂ)))) = Complex.exp (Complex.I * (φ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp

private lemma star_ofReal_complex (x : ℝ) : star (x : ℂ) = (x : ℂ) := by simp

private lemma star_I_complex : star Complex.I = -Complex.I := by simp

private lemma star_inv_sqrt_two : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  calc
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)
        = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ := (mul_inv _ _).symm
    _ = (2 : ℂ)⁻¹ := by rw [hsq]
    _ = (1 / 2 : ℂ) := by ring

/-- `vqeUnitary θ φ` is unitary for all `(θ, φ) ∈ ℝ²`. -/
theorem vqeUnitary_mem_unitaryGroup (θ φ : ℝ) :
    vqeUnitary θ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hcs : ((Real.cos (θ / 2) : ℂ)) ^ 2 + ((Real.sin (θ / 2) : ℂ)) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hexp : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vqeUnitary, Matrix.one_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, star_mul',
      star_exp_I_mul_real, star_ofReal_complex]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination ((Real.sin (θ / 2) : ℂ) ^ 2 + (Real.cos (θ / 2) : ℂ) ^ 2) * hexp + hcs

/-- `vqeInitState` is a normalized pure state (`‖|+⟩‖² = 1`). -/
theorem vqeInitState_norm : ∑ i : Fin 2, ‖vqeInitState i‖ ^ 2 = 1 := by
  simp only [Fin.sum_univ_two, vqeInitState, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma vqeState_zero (θ φ : ℝ) :
    vqeState ![θ, φ] 0 =
      (Real.sqrt 2 : ℂ)⁻¹ *
        ((Real.cos (θ / 2) : ℂ) - Complex.exp (Complex.I * φ) * Real.sin (θ / 2)) := by
  simp only [vqeState, vqeUnitary, vqeInitState, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma vqeState_one (θ φ : ℝ) :
    vqeState ![θ, φ] 1 =
      (Real.sqrt 2 : ℂ)⁻¹ *
        ((Real.sin (θ / 2) : ℂ) + Complex.exp (Complex.I * φ) * Real.cos (θ / 2)) := by
  simp only [vqeState, vqeUnitary, vqeInitState, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma vqeState_star0_mul_1 (θ φ : ℝ) :
    star (vqeState ![θ, φ] 0) * vqeState ![θ, φ] 1 =
      (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * φ) * (Real.cos (θ / 2) : ℂ) ^ 2 -
          Complex.exp (-(Complex.I * φ)) * (Real.sin (θ / 2) : ℂ) ^ 2) := by
  rw [vqeState_zero, vqeState_one]
  simp only [star_mul', star_sub, star_inv_sqrt_two, star_exp_I_mul_real, star_ofReal_complex]
  have hexp : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc
    _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
          ((Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) *
              (1 - Complex.exp (-(Complex.I * φ)) * Complex.exp (Complex.I * φ)) +
            Complex.exp (Complex.I * φ) * (Real.cos (θ / 2) : ℂ) ^ 2 -
            Complex.exp (-(Complex.I * φ)) * (Real.sin (θ / 2) : ℂ) ^ 2) := by ring
    _ = (1 / 2 : ℂ) *
          (Complex.exp (Complex.I * φ) * (Real.cos (θ / 2) : ℂ) ^ 2 -
            Complex.exp (-(Complex.I * φ)) * (Real.sin (θ / 2) : ℂ) ^ 2) := by
        rw [inv_sqrt_two_mul_self, hexp]; ring

/-- Exact VQE energy expectation `⟨ψ(θ, φ) | σ_X | ψ(θ, φ)⟩ = cos θ cos φ`
(`SupplementMaterial_npj.tex:314`). -/
theorem vqeLoss_eq_cos_mul_cos (θ φ : ℝ) :
    (star (vqeState ![θ, φ]) ⬝ᵥ (pauliMat .X).mulVec (vqeState ![θ, φ])).re =
      Real.cos θ * Real.cos φ := by
  have hX : pauliMat .X = !![(0 : ℂ), 1; 1, 0] := by
    change TauCeti.pauli ![1, 0, 0] = _
    rw [TauCeti.pauli_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdot : star (vqeState ![θ, φ]) ⬝ᵥ (pauliMat .X).mulVec (vqeState ![θ, φ]) =
      star (vqeState ![θ, φ] 0) * vqeState ![θ, φ] 1 +
        star (star (vqeState ![θ, φ] 0) * vqeState ![θ, φ] 1) := by
    rw [hX]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', star_star]
    ring
  have hre_star : (star (star (vqeState ![θ, φ] 0) * vqeState ![θ, φ] 1)).re =
      (star (vqeState ![θ, φ] 0) * vqeState ![θ, φ] 1).re := Complex.conj_re _
  rw [hdot, Complex.add_re, hre_star, vqeState_star0_mul_1]
  have hre1 : (Complex.exp (Complex.I * (φ : ℂ))).re = Real.cos φ := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hre2 : (Complex.exp (-(Complex.I * (φ : ℂ)))).re = Real.cos φ := by
    rw [show -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Real.cos_neg]; ring
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (θ / 2)
    rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
    ← Complex.ofReal_pow, hre1, hre2, mul_zero, sub_zero]
  rw [hcos]; ring

private lemma hasDerivAt_vqeState_theta (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ vqeState (Function.update ![θ, φ] 0 t) 0)
        (-(1 / 2 : ℂ) * vqeState ![θ, φ] 1) θ ∧
      HasDerivAt (fun t : ℝ ↦ vqeState (Function.update ![θ, φ] 0 t) 1)
        ((1 / 2 : ℂ) * vqeState ![θ, φ] 0) θ := by
  have hupd : ∀ t : ℝ, Function.update ![θ, φ] 0 t = ![t, φ] := fun t ↦ by
    ext i; fin_cases i <;> simp
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) θ := (hasDerivAt_id θ).div_const 2
  have hcosR : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (θ / 2)).comp θ hhalf
  have hsinR : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (θ / 2)).comp θ hhalf
  have hcos := hcosR.ofReal_comp
  have hsin := hsinR.ofReal_comp
  refine ⟨?_, ?_⟩
  · rw [show (fun t : ℝ ↦ vqeState (Function.update ![θ, φ] 0 t) 0) =
        fun t : ℝ ↦ (Real.sqrt 2 : ℂ)⁻¹ *
          ((Real.cos (t / 2) : ℂ) - Complex.exp (Complex.I * φ) * (Real.sin (t / 2) : ℂ)) from
        funext fun t ↦ by rw [hupd t, vqeState_zero]]
    refine ((hcos.sub (hsin.const_mul _)).const_mul _).congr_deriv ?_
    rw [vqeState_one]; push_cast; ring
  · rw [show (fun t : ℝ ↦ vqeState (Function.update ![θ, φ] 0 t) 1) =
        fun t : ℝ ↦ (Real.sqrt 2 : ℂ)⁻¹ *
          ((Real.sin (t / 2) : ℂ) + Complex.exp (Complex.I * φ) * (Real.cos (t / 2) : ℂ)) from
        funext fun t ↦ by rw [hupd t, vqeState_one]]
    refine ((hsin.add (hcos.const_mul _)).const_mul _).congr_deriv ?_
    rw [vqeState_zero]; push_cast; ring

private lemma hasDerivAt_vqeState_phi (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ vqeState (Function.update ![θ, φ] 1 t) 0)
        ((Real.sqrt 2 : ℂ)⁻¹ * (-(Complex.I * Complex.exp (Complex.I * φ) * Real.sin (θ / 2))))
        φ ∧
      HasDerivAt (fun t : ℝ ↦ vqeState (Function.update ![θ, φ] 1 t) 1)
        ((Real.sqrt 2 : ℂ)⁻¹ * (Complex.I * Complex.exp (Complex.I * φ) * Real.cos (θ / 2)))
        φ := by
  have hupd : ∀ t : ℝ, Function.update ![θ, φ] 1 t = ![θ, t] := fun t ↦ by
    ext i; fin_cases i <;> simp
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.exp (Complex.I * (φ : ℂ)) * Complex.I) φ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I φ := by
      simpa using ((hasDerivAt_id φ).ofReal_comp).const_mul Complex.I
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp (Complex.I * (φ : ℂ))).comp φ hlin
  refine ⟨?_, ?_⟩
  · rw [show (fun t : ℝ ↦ vqeState (Function.update ![θ, φ] 1 t) 0) =
        fun t : ℝ ↦ (Real.sqrt 2 : ℂ)⁻¹ *
          ((Real.cos (θ / 2) : ℂ) - Complex.exp (Complex.I * t) * (Real.sin (θ / 2) : ℂ)) from
        funext fun t ↦ by rw [hupd t, vqeState_zero]]
    exact (((hasDerivAt_const φ _).sub (hexp.mul_const _)).const_mul _).congr_deriv (by ring)
  · rw [show (fun t : ℝ ↦ vqeState (Function.update ![θ, φ] 1 t) 1) =
        fun t : ℝ ↦ (Real.sqrt 2 : ℂ)⁻¹ *
          ((Real.sin (θ / 2) : ℂ) + Complex.exp (Complex.I * t) * (Real.cos (θ / 2) : ℂ)) from
        funext fun t ↦ by rw [hupd t, vqeState_one]]
    exact (((hasDerivAt_const φ _).add (hexp.mul_const _)).const_mul _).congr_deriv (by ring)

private lemma vqeState_dot_self (θ φ : ℝ) :
    star (vqeState ![θ, φ]) ⬝ᵥ vqeState ![θ, φ] = 1 := by
  rw [dotProduct_star_self_eq]
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨vqeUnitary θ φ, vqeUnitary_mem_unitaryGroup θ φ⟩
  have hnorm : ∑ i : Fin 2, ‖vqeState ![θ, φ] i‖ ^ 2 = 1 := by
    simpa [vqeState, U] using (sum_norm_sq_mulVec_unitary U vqeInitState).trans vqeInitState_norm
  rw [hnorm, Complex.ofReal_one]

private lemma fubiniStudyMetric_apply_eq {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (φ : (κ → ℝ) → (ι → ℂ)) (θ : κ → ℝ) (i j : κ) :
    fubiniStudyMetric φ θ i j =
      ((star (fun r ↦ deriv (fun t ↦ φ (Function.update θ i t) r) (θ i)) ⬝ᵥ
          (fun r ↦ deriv (fun t ↦ φ (Function.update θ j t) r) (θ j))) -
        (star (fun r ↦ deriv (fun t ↦ φ (Function.update θ i t) r) (θ i)) ⬝ᵥ φ θ) *
          (star (φ θ) ⬝ᵥ
            (fun r ↦ deriv (fun t ↦ φ (Function.update θ j t) r) (θ j)))).re := rfl

/-- Exact Fubini–Study metric tensor of the 1-qubit Pauli-X VQE ansatz
(`SupplementMaterial_npj.tex:316-319`): `F(θ, φ) = diag(cos² φ / 4, 1 / 4)`. -/
theorem vqeFubiniStudy_eq (θ φ : ℝ) :
    fubiniStudyMetric vqeState ![θ, φ] = !![Real.cos φ ^ 2 / 4, 0; 0, 1 / 4] := by
  set ψ := vqeState ![θ, φ]
  set d0 : Fin 2 → ℂ := ![-(1 / 2 : ℂ) * ψ 1, (1 / 2 : ℂ) * ψ 0]
  set d1 : Fin 2 → ℂ :=
    ![(Real.sqrt 2 : ℂ)⁻¹ * (-(Complex.I * Complex.exp (Complex.I * φ) * Real.sin (θ / 2))),
      (Real.sqrt 2 : ℂ)⁻¹ * (Complex.I * Complex.exp (Complex.I * φ) * Real.cos (θ / 2))]
  have hd0 : (fun r ↦ deriv (fun t ↦ vqeState (Function.update ![θ, φ] 0 t) r) θ) = d0 := by
    ext r; fin_cases r
    · exact (hasDerivAt_vqeState_theta θ φ).1.deriv
    · exact (hasDerivAt_vqeState_theta θ φ).2.deriv
  have hd1 : (fun r ↦ deriv (fun t ↦ vqeState (Function.update ![θ, φ] 1 t) r) φ) = d1 := by
    ext r; fin_cases r
    · exact (hasDerivAt_vqeState_phi θ φ).1.deriv
    · exact (hasDerivAt_vqeState_phi θ φ).2.deriv
  have hcs : ((Real.cos (θ / 2) : ℂ)) ^ 2 + ((Real.sin (θ / 2) : ℂ)) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hexp_inv : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hexp_sub : Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (-(Complex.I * (φ : ℂ))) =
      2 * Complex.I * (Real.sin φ : ℂ) := by
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I,
      show -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]; ring
  have hd0_d0 : star d0 ⬝ᵥ d0 = (1 / 4 : ℂ) := by
    have h1 := vqeState_dot_self θ φ
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, d0, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_neg, star_mul', star_div₀, star_one, star_ofNat] at h1 ⊢
    linear_combination (1 / 4 : ℂ) * h1
  have hd0_psi : star d0 ⬝ᵥ ψ = (Complex.I / 2 : ℂ) * (Real.sin φ : ℂ) := by
    have h01 := vqeState_star0_mul_1 θ φ
    have h10 : star (ψ 1) * ψ 0 = star (star (ψ 0) * ψ 1) := by simp [mul_comm]
    have hcalc : star d0 ⬝ᵥ ψ = (1 / 2 : ℂ) * (star (ψ 0) * ψ 1 - star (ψ 1) * ψ 0) := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, d0, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_neg, star_mul', star_div₀, star_one, star_ofNat]; ring
    rw [hcalc, h10, h01]
    simp only [star_mul', star_sub, star_div₀, star_one, star_ofNat, star_exp_I_mul_real,
      star_exp_neg_I_mul_real, star_pow, star_ofReal_complex]
    calc
      _ = (1 / 4 : ℂ) * ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) *
            (Complex.exp (Complex.I * φ) - Complex.exp (-(Complex.I * φ))) := by ring
      _ = (Complex.I / 2 : ℂ) * (Real.sin φ : ℂ) := by rw [hcs, hexp_sub]; ring
  have hpsi_d0 : star ψ ⬝ᵥ d0 = -(Complex.I / 2 : ℂ) * (Real.sin φ : ℂ) := by
    rw [show star ψ ⬝ᵥ d0 = star (star d0 ⬝ᵥ ψ) by simp [dotProduct, Fin.sum_univ_two, mul_comm],
      hd0_psi, star_mul', star_div₀, star_I_complex, star_ofNat, star_ofReal_complex]; ring
  have hd1_d1 : star d1 ⬝ᵥ d1 = (1 / 2 : ℂ) := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, d1, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_neg, star_mul', star_inv_sqrt_two, star_exp_I_mul_real,
      star_I_complex, star_ofReal_complex]
    calc
      _ = -Complex.I ^ 2 * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (Complex.exp (-(Complex.I * φ)) * Complex.exp (Complex.I * φ)) *
            ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) := by ring
      _ = (1 / 2 : ℂ) := by rw [Complex.I_sq, inv_sqrt_two_mul_self, hexp_inv, hcs]; ring
  have hd1_psi : star d1 ⬝ᵥ ψ = -(Complex.I / 2 : ℂ) := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, d1, ψ, Matrix.cons_val_zero,
      Matrix.cons_val_one, vqeState_zero, vqeState_one, star_neg, star_mul', star_inv_sqrt_two,
      star_exp_I_mul_real, star_I_complex, star_ofReal_complex]
    calc
      _ = -Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (Complex.exp (-(Complex.I * φ)) * Complex.exp (Complex.I * φ)) *
            ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) := by ring
      _ = -(Complex.I / 2 : ℂ) := by rw [inv_sqrt_two_mul_self, hexp_inv, hcs]; ring
  have hpsi_d1 : star ψ ⬝ᵥ d1 = (Complex.I / 2 : ℂ) := by
    rw [show star ψ ⬝ᵥ d1 = star (star d1 ⬝ᵥ ψ) by simp [dotProduct, Fin.sum_univ_two, mul_comm],
      hd1_psi, star_neg, star_div₀, star_I_complex, star_ofNat]; ring
  have hd0_d1 : star d0 ⬝ᵥ d1 = (Complex.I / 4 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, d0, d1, ψ, Matrix.cons_val_zero,
      Matrix.cons_val_one, vqeState_zero, vqeState_one, star_neg, star_mul', star_add, star_sub,
      star_div₀, star_one, star_ofNat, star_inv_sqrt_two, star_exp_I_mul_real, star_ofReal_complex]
    calc
      _ = (Complex.I / 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            Complex.exp (Complex.I * φ) *
            ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) := by ring
      _ = (Complex.I / 4 : ℂ) * Complex.exp (Complex.I * φ) := by
          rw [inv_sqrt_two_mul_self, hcs]; ring
  have hd1_d0 : star d1 ⬝ᵥ d0 = -(Complex.I / 4 : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) := by
    rw [show star d1 ⬝ᵥ d0 = star (star d0 ⬝ᵥ d1) by simp [dotProduct, Fin.sum_univ_two, mul_comm],
      hd0_d1, star_mul', star_div₀, star_I_complex, star_ofNat, star_exp_I_mul_real]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [fubiniStudyMetric_apply_eq] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · rw [hd0, hd0_d0, hd0_psi, hpsi_d0]
    have htrig : Real.cos φ ^ 2 / 4 = 1 / 4 - Real.sin φ ^ 2 / 4 := by
      linarith [Real.cos_sq_add_sin_sq φ]
    rw [htrig, show (1 / 4 : ℂ) -
        (Complex.I / 2 : ℂ) * (Real.sin φ : ℂ) * (-(Complex.I / 2 : ℂ) * (Real.sin φ : ℂ)) =
        ((1 / 4 - Real.sin φ ^ 2 / 4 : ℝ) : ℂ) by
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      linear_combination (Real.sin φ : ℂ) ^ 2 / 4 * Complex.I_sq, Complex.ofReal_re]
  · rw [hd0, hd1, hd0_d1, hd0_psi, hpsi_d1,
      show (Complex.I / 4 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) -
        (Complex.I / 2 : ℂ) * (Real.sin φ : ℂ) * (Complex.I / 2 : ℂ) =
        (Complex.I / 4 : ℂ) * (Real.cos φ : ℂ) by
      rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]; ring]
    simp
  · rw [hd1, hd0, hd1_d0, hd1_psi, hpsi_d0,
      show -(Complex.I / 4 : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))) -
        -(Complex.I / 2 : ℂ) * (-(Complex.I / 2 : ℂ) * (Real.sin φ : ℂ)) =
        -(Complex.I / 4 : ℂ) * (Real.cos φ : ℂ) by
      rw [show -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      simp only [Complex.ofReal_neg]; ring]
    simp
  · rw [hd1, hd1_d1, hd1_psi, hpsi_d1,
      show (1 / 2 : ℂ) - -(Complex.I / 2 : ℂ) * (Complex.I / 2 : ℂ) = ((1 / 4 : ℝ) : ℂ) by
      push_cast; linear_combination (1 / 4 : ℂ) * Complex.I_sq, Complex.ofReal_re]

/-- On the singular top boundary `B₁` (`φ = 3π/2`), `|ψ(θ, 3π/2)⟩` varies only by the global phase
`exp(i θ / 2)` and the Fubini–Study metric is singular (`det F = 0`)
(`SupplementMaterial_npj.tex:342-344`). -/
theorem vqeBoundary_B1_phase (θ : ℝ) :
    vqeState ![θ, 3 * Real.pi / 2] =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) • vqeState ![0, 3 * Real.pi / 2] ∧
      (fubiniStudyMetric vqeState ![θ, 3 * Real.pi / 2]).det = 0 := by
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hexp3 : Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos3, hsin3]; simp
  have hexpθ : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  refine ⟨?_, by rw [vqeFubiniStudy_eq, Matrix.det_fin_two, hcos3]; norm_num⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, vqeState_zero, hexp3, hexpθ,
      zero_div, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero]; ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, vqeState_one, hexp3, hexpθ,
      zero_div, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero]
    linear_combination (Real.sqrt 2 : ℂ)⁻¹ * (Real.sin (θ / 2) : ℂ) * Complex.I_sq

/-- On the singular bottom boundary `B₂` (`φ = π/2`), `|ψ(θ, π/2)⟩` varies only by the global
phase `exp(-i θ / 2)` and the Fubini–Study metric is singular (`det F = 0`)
(`SupplementMaterial_npj.tex:342-344`). -/
theorem vqeBoundary_B2_phase (θ : ℝ) :
    vqeState ![θ, Real.pi / 2] =
      Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) • vqeState ![0, Real.pi / 2] ∧
      (fubiniStudyMetric vqeState ![θ, Real.pi / 2]).det = 0 := by
  have hexp1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hexpθ : Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I := by
    rw [show -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_neg]; ring
  refine ⟨?_, by rw [vqeFubiniStudy_eq, Matrix.det_fin_two, Real.cos_pi_div_two]; norm_num⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, vqeState_zero, hexp1, hexpθ,
      zero_div, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero]; ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, vqeState_one, hexp1, hexpθ,
      zero_div, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero]
    linear_combination (Real.sqrt 2 : ℂ)⁻¹ * (Real.sin (θ / 2) : ℂ) * Complex.I_sq

/-- Partial derivatives of the VQE loss `cos θ * cos φ` match `vqeGrad`. -/
theorem vqeLoss_hasPartialDeriv (θ φ : ℝ) :
    HasDerivAt (fun θ' ↦ Real.cos θ' * Real.cos φ) (vqeGrad θ φ 0) θ ∧
      HasDerivAt (fun φ' ↦ Real.cos θ * Real.cos φ') (vqeGrad θ φ 1) φ :=
  ⟨by simpa [vqeGrad] using (Real.hasDerivAt_cos θ).mul_const (Real.cos φ),
   by simpa [vqeGrad, mul_neg] using (Real.hasDerivAt_cos φ).const_mul (Real.cos θ)⟩

/-- Global minimum `(0, π)` (value `-1`) and saddle points `(π/2, π/2)`, `(π/2, 3π/2)` (value `0`)
of the VQE loss `cos θ cos φ` (`SupplementMaterial_npj.tex:314`). -/
theorem vqeLoss_global_min_and_saddles :
    (∀ θ φ, (-1 : ℝ) ≤ Real.cos θ * Real.cos φ) ∧
      Real.cos 0 * Real.cos Real.pi = -1 ∧
      vqeGrad 0 Real.pi = 0 ∧
      vqeGrad (Real.pi / 2) (Real.pi / 2) = 0 ∧
      vqeGrad (Real.pi / 2) (3 * Real.pi / 2) = 0 ∧
      Real.cos (Real.pi / 2) * Real.cos (Real.pi / 2) = 0 ∧
      Real.cos (Real.pi / 2) * Real.cos (3 * Real.pi / 2) = 0 := by
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  refine ⟨fun θ φ ↦ ?_, by simp, ?_, ?_, ?_, by simp, by simp⟩
  · have hmul : |Real.cos θ * Real.cos φ| ≤ 1 := by
      calc |Real.cos θ * Real.cos φ| = |Real.cos θ| * |Real.cos φ| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one θ) (Real.abs_cos_le_one φ)
            (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact (abs_le.1 hmul).1
  · ext i; fin_cases i <;> simp [vqeGrad]
  · ext i; fin_cases i <;> simp [vqeGrad]
  · ext i; fin_cases i <;> simp [vqeGrad, hcos3]

/-- The VQE loss fails the PL inequality for every `μ > 0` on `R = [0, π) × [π/2, 3π/2]`
(`SupplementMaterial_npj.tex:393`). -/
theorem vqeLoss_not_PL :
    ∀ μ > 0, ¬ (∀ θ ∈ Set.Ico 0 Real.pi, ∀ φ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2),
      μ * (Real.cos θ * Real.cos φ - (-1)) ≤ (1 / 2 : ℝ) * (vqeGrad θ φ ⬝ᵥ vqeGrad θ φ)) := by
  intro μ hμ hPL
  have h := hPL (Real.pi / 2) ⟨(half_pos Real.pi_pos).le, by linarith [Real.pi_pos]⟩
    (Real.pi / 2) ⟨le_rfl, by linarith [Real.pi_pos]⟩
  rw [vqeLoss_global_min_and_saddles.2.2.2.1, dotProduct_zero, mul_zero,
    Real.cos_pi_div_two, mul_zero] at h
  linarith

private lemma vqeFubiniStudy_inv (θ : ℝ) {φ : ℝ} (hcos : Real.cos φ ≠ 0) :
    (fubiniStudyMetric vqeState ![θ, φ])⁻¹ = !![4 / Real.cos φ ^ 2, 0; 0, 4] := by
  rw [vqeFubiniStudy_eq]
  have hdet : (!![Real.cos φ ^ 2 / 4, (0 : ℝ); 0, 1 / 4]).det = Real.cos φ ^ 2 / 16 := by
    simp [Matrix.det_fin_two]; ring
  rw [Matrix.inv_def, hdet, Ring.inverse_eq_inv']
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two] <;> field_simp [pow_ne_zero 2 hcos] <;> norm_num

/-- Exact QGI quadratic form for the 1-qubit VQE example: whenever `cos φ ≠ 0`,
`∇L(θ, φ)ᵀ F(θ, φ)⁻¹ ∇L(θ, φ) = 4 (1 - cos² θ cos² φ)`. -/
theorem vqe_qgi_identity (θ : ℝ) {φ : ℝ} (hcos : Real.cos φ ≠ 0) :
    vqeGrad θ φ ⬝ᵥ (fubiniStudyMetric vqeState ![θ, φ])⁻¹.mulVec (vqeGrad θ φ) =
      4 * (1 - Real.cos θ ^ 2 * Real.cos φ ^ 2) := by
  rw [vqeFubiniStudy_inv θ hcos]
  simp only [vqeGrad, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply]
  have hterm0 : -Real.sin θ * Real.cos φ * (4 / Real.cos φ ^ 2 * (-Real.sin θ * Real.cos φ)) =
      4 * Real.sin θ ^ 2 := by field_simp [hcos]
  linear_combination hterm0 + 4 * Real.cos_sq_add_sin_sq θ +
    4 * Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq φ

/-! #### Erratum 3: Saddle-point limit `4` (not `1`) and domain restriction for uniform QGI -/

private lemma vqe_saddle_limit_at (φ₀ : ℝ) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        vqeGrad p.1 p.2 ⬝ᵥ (fubiniStudyMetric vqeState ![p.1, p.2])⁻¹.mulVec (vqeGrad p.1 p.2))
      (𝓝[{p : ℝ × ℝ | Real.cos p.2 ≠ 0}] (Real.pi / 2, φ₀))
      (𝓝 4) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ 4 * (1 - Real.cos p.1 ^ 2 * Real.cos p.2 ^ 2)) := by
    fun_prop
  have ht := (hcont.continuousAt (x := (Real.pi / 2, φ₀))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {p : ℝ × ℝ | Real.cos p.2 ≠ 0}))
  rw [show 4 * (1 - Real.cos (Real.pi / 2) ^ 2 * Real.cos φ₀ ^ 2) = 4 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (vqe_qgi_identity p.1 hp).symm

/-- **Erratum 3 (Part 1a)**: The limit of `∇Lᵀ F⁻¹ ∇L` at the saddle `(π/2, π/2)` equals `4`
(rather than `1` as stated at `SupplementMaterial_npj.tex:396`). -/
theorem vqe_saddle_limit_eq_four_pos :
    Tendsto
      (fun p : ℝ × ℝ ↦
        vqeGrad p.1 p.2 ⬝ᵥ (fubiniStudyMetric vqeState ![p.1, p.2])⁻¹.mulVec (vqeGrad p.1 p.2))
      (𝓝[{p : ℝ × ℝ | Real.cos p.2 ≠ 0}] (Real.pi / 2, Real.pi / 2)) (𝓝 4) :=
  vqe_saddle_limit_at (Real.pi / 2)

/-- **Erratum 3 (Part 1b)**: The limit of `∇Lᵀ F⁻¹ ∇L` at the saddle `(π/2, 3π/2)` equals `4`
(rather than `1` as stated at `SupplementMaterial_npj.tex:396`). -/
theorem vqe_saddle_limit_eq_four_neg :
    Tendsto
      (fun p : ℝ × ℝ ↦
        vqeGrad p.1 p.2 ⬝ᵥ (fubiniStudyMetric vqeState ![p.1, p.2])⁻¹.mulVec (vqeGrad p.1 p.2))
      (𝓝[{p : ℝ × ℝ | Real.cos p.2 ≠ 0}] (Real.pi / 2, 3 * Real.pi / 2)) (𝓝 4) :=
  vqe_saddle_limit_at (3 * Real.pi / 2)

/-- **Erratum 3 (Part 2)**: No uniform positive constant `μ > 0` satisfies the QGI inequality on
the full domain `R = [0, π) × [π/2, 3π/2]` (refuting `SupplementMaterial_npj.tex:397`), because
the QGI ratio vanishes as `(θ, φ) → (π⁻, π)`. -/
theorem vqe_not_uniform_QGI_on_R :
    ∀ μ > 0, ∃ θ ∈ Set.Ico 0 Real.pi, ∃ φ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2),
      Real.cos φ ≠ 0 ∧
        (1 / 2 : ℝ) * (vqeGrad θ φ ⬝ᵥ
          (fubiniStudyMetric vqeState ![θ, φ])⁻¹.mulVec (vqeGrad θ φ)) <
          μ * (Real.cos θ * Real.cos φ - (-1)) := by
  intro μ hμ
  set t := min (Real.pi / 2) (Real.sqrt (μ / 2))
  have ht_pos : 0 < t := lt_min (half_pos Real.pi_pos) (Real.sqrt_pos.2 (half_pos hμ))
  have ht_le_pi2 : t ≤ Real.pi / 2 := min_le_left _ _
  have ht_le_sqrt : t ≤ Real.sqrt (μ / 2) := min_le_right _ _
  set θ := Real.pi - t
  have hcos_pi : Real.cos Real.pi ≠ 0 := by norm_num
  refine ⟨θ, ⟨by linarith [Real.pi_pos], by linarith⟩,
    Real.pi, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hcos_pi, ?_⟩
  rw [vqe_qgi_identity θ hcos_pi, Real.cos_pi]
  have hcosθ : Real.cos θ = -Real.cos t := Real.cos_pi_sub t
  have hcost_nonneg : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht_le_pi2⟩
  have h1sub_pos : 0 < 1 - Real.cos θ := by linarith
  have hsin_nonneg : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hdouble : 1 + Real.cos θ = 2 * Real.sin (t / 2) ^ 2 := by
    rw [hcosθ]
    have h2 := Real.cos_two_mul (t / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
    linarith [Real.cos_sq_add_sin_sq (t / 2)]
  have ht_sq : t ^ 2 ≤ μ / 2 := by
    have h1 := pow_le_pow_left₀ ht_pos.le ht_le_sqrt 2
    rwa [Real.sq_sqrt (half_pos hμ).le] at h1
  have hbound : 2 * (1 + Real.cos θ) < μ := by
    have hsin_sq := pow_le_pow_left₀ hsin_nonneg (Real.sin_le (by linarith)) 2
    nlinarith
  rw [show (1 / 2 : ℝ) * (4 * (1 - Real.cos θ ^ 2 * (-1 : ℝ) ^ 2)) =
      2 * (1 + Real.cos θ) * (1 - Real.cos θ) by ring,
    show μ * (Real.cos θ * (-1) - -1) = μ * (1 - Real.cos θ) by ring]
  exact mul_lt_mul_of_pos_right hbound h1sub_pos

/-- **Erratum 3 (Part 3)**: Repaired sharp QGI inequality on every closed subrectangle
`[0, θ₀] × [π/2, 3π/2]` (`0 ≤ θ₀ < π`) with positive constant `μ₀ = 2 (1 + min(0, cos θ₀))`
(in particular `μ₀ = 2` on `[0, π/2] × [π/2, 3π/2]`). -/
theorem vqe_repaired_QGI_on_subrect {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ico 0 Real.pi) :
    let μ₀ := 2 * (1 + min 0 (Real.cos θ₀))
    0 < μ₀ ∧
      ∀ θ ∈ Set.Icc 0 θ₀, ∀ φ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2),
        μ₀ * (Real.cos θ * Real.cos φ - (-1)) ≤ 2 * (1 - Real.cos θ ^ 2 * Real.cos φ ^ 2) := by
  intro μ₀
  have hcos_gt : -1 < Real.cos θ₀ := by
    simpa [Real.cos_pi] using
      Real.strictAntiOn_cos ⟨hθ₀.1, hθ₀.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ₀.2
  have hμ₀_pos : 0 < μ₀ := by
    have := lt_min (by norm_num : (-1 : ℝ) < 0) hcos_gt; simp only [μ₀]; linarith
  refine ⟨hμ₀_pos, fun θ hθ φ hφ ↦ ?_⟩
  have hcosφ_nonpos : Real.cos φ ≤ 0 := by
    have hnonneg : 0 ≤ Real.cos (φ - Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    rw [Real.cos_sub_pi] at hnonneg; linarith
  have hcosφ_ge : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
  have hcosθ_ge : Real.cos θ₀ ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, hθ.2.trans hθ₀.2.le⟩ ⟨hθ₀.1, hθ₀.2.le⟩ hθ.2
  have hprod_le : Real.cos θ * Real.cos φ ≤ -min 0 (Real.cos θ₀) := by
    by_cases hsign : 0 ≤ Real.cos θ
    · have := mul_nonpos_of_nonneg_of_nonpos hsign hcosφ_nonpos
      linarith [min_le_left (0 : ℝ) (Real.cos θ₀)]
    · push Not at hsign
      nlinarith [min_le_right (0 : ℝ) (Real.cos θ₀)]
  have hu_ge : 0 ≤ Real.cos θ * Real.cos φ + 1 := by
    linarith [vqeLoss_global_min_and_saddles.1 θ φ]
  rw [show 2 * (1 - Real.cos θ ^ 2 * Real.cos φ ^ 2) =
      2 * (1 - Real.cos θ * Real.cos φ) * (Real.cos θ * Real.cos φ + 1) by ring,
    show μ₀ * (Real.cos θ * Real.cos φ - (-1)) = μ₀ * (Real.cos θ * Real.cos φ + 1) by ring]
  exact mul_le_mul_of_nonneg_right (by simp only [μ₀]; linarith) hu_ge

/-- Corollary of `vqe_repaired_QGI_on_subrect` expressed directly in terms of the Fubini–Study
metric inverse whenever `cos φ ≠ 0`. -/
theorem vqe_repaired_QGI_on_subrect_metric {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ico 0 Real.pi)
    {θ φ : ℝ} (hθ : θ ∈ Set.Icc 0 θ₀) (hφ : φ ∈ Set.Icc (Real.pi / 2) (3 * Real.pi / 2))
    (hcos : Real.cos φ ≠ 0) :
    2 * (1 + min 0 (Real.cos θ₀)) * (Real.cos θ * Real.cos φ - (-1)) ≤
      (1 / 2 : ℝ) * (vqeGrad θ φ ⬝ᵥ
        (fubiniStudyMetric vqeState ![θ, φ])⁻¹.mulVec (vqeGrad θ φ)) := by
  rw [vqe_qgi_identity θ hcos]
  linarith [(vqe_repaired_QGI_on_subrect hθ₀).2 θ hθ φ hφ]

end VQEExample

end Papers.arxiv_2407_13858
