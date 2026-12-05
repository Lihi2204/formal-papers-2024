module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.Assumptions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Taming Maps and Inherited Properties for tIPLA

Uniform and coordinate-wise taming functions (`h_{λ,u}` and `h_{λ,c}`), continuity and
measurability, linear growth (Property 1), polynomial approximation error to `gradient U`
(Property 2), inherited dissipativity under strong convexity or coordinate-wise dissipativity
(Property 3), and an explicit counterexample showing that strong convexity plus polynomial
Lipschitz gradient alone does not yield Property 3 for `h_{λ,c}`, for Tim Johnston, Nikolaos
Makras, and Sotirios Sabanis, *Taming the Interacting Particle Langevin Algorithm: The Superlinear
case* (`arXiv:2403.19587`, `tIPLA_arxiv.tex`).

## Main declarations

* `Papers.arxiv_2403_19587.tameUniformGrad`,
  `Papers.arxiv_2403_19587.tameUniformGrad_def`,
  `Papers.arxiv_2403_19587.tameUniformGrad_tIplaExponent`,
  `Papers.arxiv_2403_19587.tIplaPairTheta_tameUniformGrad`,
  `Papers.arxiv_2403_19587.tIplaPairX_tameUniformGrad`,
  `Papers.arxiv_2403_19587.continuous_tameUniformGrad`,
  `Papers.arxiv_2403_19587.measurable_tameUniformGrad`.
* `Papers.arxiv_2403_19587.tameCoordGrad`,
  `Papers.arxiv_2403_19587.tameCoordGrad_def`,
  `Papers.arxiv_2403_19587.tameCoordGrad_apply`,
  `Papers.arxiv_2403_19587.tIplaPairTheta_tameCoordGrad`,
  `Papers.arxiv_2403_19587.tIplaPairX_tameCoordGrad`,
  `Papers.arxiv_2403_19587.continuous_tameCoordGrad`,
  `Papers.arxiv_2403_19587.measurable_tameCoordGrad`.
* `Papers.arxiv_2403_19587.norm_tameUniformGrad_le`,
  `Papers.arxiv_2403_19587.norm_sq_tameUniformGrad_le`,
  `Papers.arxiv_2403_19587.abs_tameCoordGrad_apply_le`,
  `Papers.arxiv_2403_19587.sq_tameCoordGrad_apply_le`,
  `Papers.arxiv_2403_19587.norm_sq_tameCoordGrad_le`,
  `Papers.arxiv_2403_19587.norm_tameCoordGrad_le_sqrt`,
  `Papers.arxiv_2403_19587.norm_tameCoordGrad_le`.
* `Papers.arxiv_2403_19587.tameApproxConst`,
  `Papers.arxiv_2403_19587.tameApproxConst_def`,
  `Papers.arxiv_2403_19587.norm_tameUniformGrad_sub_gradient_le`,
  `Papers.arxiv_2403_19587.norm_tameCoordGrad_sub_gradient_le`,
  `Papers.arxiv_2403_19587.norm_sq_tameUniformGrad_sub_gradient_le`,
  `Papers.arxiv_2403_19587.norm_sq_tameCoordGrad_sub_gradient_le`.
* `Papers.arxiv_2403_19587.inner_tameUniformGrad_ge`,
  `Papers.arxiv_2403_19587.coord_mul_tameCoordGrad_ge`,
  `Papers.arxiv_2403_19587.inner_tameCoordGrad_ge_of_hasCoordDissipativity`,
  `Papers.arxiv_2403_19587.coupled_coord_mul_tameCoordGrad_ge`,
  `Papers.arxiv_2403_19587.inner_tameCoordGrad_ge_of_hasCoupledCoordDissipativity`,
  `Papers.arxiv_2403_19587.not_inner_tameCoordGrad_ge_of_strongConvex_only`.

## Source correspondence

* `tIPLA_arxiv.tex`:
  * Section 2.2 (`\eqref{eq:05}`–`\eqref{eq:06}`, lines 156–160): `tameUniformGrad`,
    `tameCoordGrad`.
  * Section 3.1 (Properties 1–3, lines 220–238): `norm_tameUniformGrad_le`,
    `norm_tameCoordGrad_le`, `tameApproxConst`, `norm_tameUniformGrad_sub_gradient_le`,
    `norm_tameCoordGrad_sub_gradient_le`, `inner_tameUniformGrad_ge`,
    `inner_tameCoordGrad_ge_of_hasCoordDissipativity`.
  * Appendix A (Lemma 5 and Proofs of Propositions 5–6, lines 1185, 1243–1265, 1405):
    `norm_sq_tameUniformGrad_le`, `sq_tameCoordGrad_apply_le`,
    `norm_sq_tameUniformGrad_sub_gradient_le`, `norm_sq_tameCoordGrad_sub_gradient_le`,
    `coord_mul_tameCoordGrad_ge`, `coupled_coord_mul_tameCoordGrad_ge`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2403_19587

/-! ### Part 1: Taming maps and regularity -/

section TamingDefs

variable {dθ dx : ℕ}

/-- Uniformly tamed gradient drift `h_{λ,u}(v)` on `EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)`. -/
def tameUniformGrad (μ lam p : ℝ) (N : ℕ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) :=
  (1 / (1 + Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) * ‖gradient U v - μ • v‖)) •
      (gradient U v - μ • v) + μ • v

/-- Definitional formula for `tameUniformGrad`. -/
theorem tameUniformGrad_def (μ lam p : ℝ) (N : ℕ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tameUniformGrad μ lam p N U v =
      (1 / (1 + Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) * ‖gradient U v - μ • v‖)) •
          (gradient U v - μ • v) + μ • v := rfl

/-- Evaluation of `tameUniformGrad` at the canonical time-scaling exponent `tIplaExponent ℓ`. -/
theorem tameUniformGrad_tIplaExponent (μ lam ℓ : ℝ) (N : ℕ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tameUniformGrad μ lam (tIplaExponent ℓ) N U v =
      tameUniformGrad μ lam (2 * ℓ + 1) N U v := rfl

/-- Parameter-block projection of `tameUniformGrad μ lam p N U v`. -/
@[simp, grind =] theorem tIplaPairTheta_tameUniformGrad (μ lam p : ℝ) (N : ℕ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairTheta (tameUniformGrad μ lam p N U v) =
      (1 / (1 + Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) * ‖gradient U v - μ • v‖)) •
          (tIplaPairTheta (gradient U v) - μ • tIplaPairTheta v) + μ • tIplaPairTheta v := by
  simp [tameUniformGrad_def]

/-- Particle-block projection of `tameUniformGrad μ lam p N U v`. -/
@[simp, grind =] theorem tIplaPairX_tameUniformGrad (μ lam p : ℝ) (N : ℕ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairX (tameUniformGrad μ lam p N U v) =
      (1 / (1 + Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) * ‖gradient U v - μ • v‖)) •
          (tIplaPairX (gradient U v) - μ • tIplaPairX v) + μ • tIplaPairX v := by
  simp [tameUniformGrad_def]

/-- Coordinate-wise tamed gradient drift `h_{λ,c}(v)` on `EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)`. -/
def tameCoordGrad (μ lam : ℝ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) :=
  WithLp.toLp 2 fun i ↦
    (gradient U v i - μ * v i) / (1 + Real.sqrt lam * |gradient U v i - μ * v i|) + μ * v i

/-- Definitional formula for `tameCoordGrad`. -/
theorem tameCoordGrad_def (μ lam : ℝ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tameCoordGrad μ lam U v = WithLp.toLp 2 fun i ↦
      (gradient U v i - μ * v i) / (1 + Real.sqrt lam * |gradient U v i - μ * v i|) +
        μ * v i := rfl

/-- Coordinate evaluation of `tameCoordGrad`. -/
@[simp, grind =] theorem tameCoordGrad_apply (μ lam : ℝ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) (i : Fin dθ ⊕ Fin dx) :
    tameCoordGrad μ lam U v i =
      (gradient U v i - μ * v i) / (1 + Real.sqrt lam * |gradient U v i - μ * v i|) +
        μ * v i := rfl

/-- Parameter-block projection of `tameCoordGrad μ lam U v`. -/
theorem tIplaPairTheta_tameCoordGrad (μ lam : ℝ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairTheta (tameCoordGrad μ lam U v) = WithLp.toLp 2 fun i ↦
      (gradient U v (Sum.inl i) - μ * v (Sum.inl i)) /
          (1 + Real.sqrt lam * |gradient U v (Sum.inl i) - μ * v (Sum.inl i)|) +
        μ * v (Sum.inl i) := by
  ext i; rfl

/-- Particle-block projection of `tameCoordGrad μ lam U v`. -/
theorem tIplaPairX_tameCoordGrad (μ lam : ℝ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    tIplaPairX (tameCoordGrad μ lam U v) = WithLp.toLp 2 fun j ↦
      (gradient U v (Sum.inr j) - μ * v (Sum.inr j)) /
          (1 + Real.sqrt lam * |gradient U v (Sum.inr j) - μ * v (Sum.inr j)|) +
        μ * v (Sum.inr j) := by
  ext j; rfl

/-- Continuity of `tameUniformGrad μ lam p N U` whenever `U` is `C¹`. -/
theorem continuous_tameUniformGrad (μ lam p : ℝ) (N : ℕ)
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : ContDiff ℝ 1 U) :
    Continuous (tameUniformGrad μ lam p N U) := by
  have hw : Continuous (fun v ↦ gradient U v - μ • v) :=
    (hU.continuous_gradient one_ne_zero).sub (continuous_id.const_smul μ)
  have hden : Continuous
      (fun v ↦ 1 + Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) * ‖gradient U v - μ • v‖) :=
    continuous_const.add (continuous_const.mul hw.norm)
  have hne : ∀ v, 1 + Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) * ‖gradient U v - μ • v‖ ≠ 0 :=
    fun v ↦ ne_of_gt (by positivity)
  have hfun : tameUniformGrad μ lam p N U = fun v ↦
      (1 / (1 + Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) * ‖gradient U v - μ • v‖)) •
          (gradient U v - μ • v) + μ • v := funext fun _ ↦ rfl
  rw [hfun]
  exact ((continuous_const.div hden hne).smul hw).add (continuous_id.const_smul μ)

/-- Borel measurability of `tameUniformGrad μ lam p N U`. -/
theorem measurable_tameUniformGrad (μ lam p : ℝ) (N : ℕ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    Measurable (tameUniformGrad μ lam p N U) := by
  have hw : Measurable (fun v ↦ gradient U v - μ • v) :=
    (TauCeti.measurable_gradient U).sub (measurable_id.const_smul μ)
  have hden : Measurable
      (fun v ↦ 1 + Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) * ‖gradient U v - μ • v‖) :=
    measurable_const.add (measurable_const.mul hw.norm)
  have hfun : tameUniformGrad μ lam p N U = fun v ↦
      (1 / (1 + Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) * ‖gradient U v - μ • v‖)) •
          (gradient U v - μ • v) + μ • v := funext fun _ ↦ rfl
  rw [hfun]
  exact ((measurable_const.div hden).smul hw).add (measurable_id.const_smul μ)

/-- Continuity of `tameCoordGrad μ lam U` whenever `U` is `C¹`. -/
theorem continuous_tameCoordGrad (μ lam : ℝ)
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : ContDiff ℝ 1 U) :
    Continuous (tameCoordGrad μ lam U) := by
  have hg : Continuous (gradient U) := hU.continuous_gradient one_ne_zero
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hi : Continuous (fun v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) ↦ gradient U v i - μ * v i) :=
    ((PiLp.continuous_apply 2 _ i).comp hg).sub
      (continuous_const.mul (PiLp.continuous_apply 2 _ i))
  have hden : Continuous
      (fun v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) ↦
        1 + Real.sqrt lam * |gradient U v i - μ * v i|) :=
    continuous_const.add (continuous_const.mul hi.abs)
  have hne : ∀ v, 1 + Real.sqrt lam * |gradient U v i - μ * v i| ≠ 0 :=
    fun v ↦ ne_of_gt (by positivity)
  exact (hi.div hden hne).add (continuous_const.mul (PiLp.continuous_apply 2 _ i))

/-- Borel measurability of `tameCoordGrad μ lam U`. -/
theorem measurable_tameCoordGrad (μ lam : ℝ)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    Measurable (tameCoordGrad μ lam U) := by
  have hg : Measurable (gradient U) := TauCeti.measurable_gradient U
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hi : Measurable (fun v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) ↦ gradient U v i - μ * v i) :=
    ((PiLp.continuous_apply 2 _ i).measurable.comp hg).sub
      ((continuous_const.mul (PiLp.continuous_apply 2 _ i)).measurable)
  have hden : Measurable
      (fun v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) ↦
        1 + Real.sqrt lam * |gradient U v i - μ * v i|) :=
    measurable_const.add (hi.norm.const_mul _)
  exact (hi.div hden).add ((continuous_const.mul (PiLp.continuous_apply 2 _ i)).measurable)

end TamingDefs

/-! ### Part 2: Property 1 (Linear growth bounds) -/

section Property1

variable {dθ dx : ℕ}

private lemma div_one_add_mul_le_inv {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x / (1 + c * x) ≤ c⁻¹ := by
  rw [div_le_iff₀ (by positivity)]
  calc x = c⁻¹ * (c * x) := by field_simp [hc.ne']
    _ ≤ c⁻¹ * (1 + c * x) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (inv_nonneg.mpr hc.le)

/-- Property 1 for uniform taming: for `0 ≤ μ`, `0 < lam`, `0 < N`,
`‖tameUniformGrad μ lam p N U v‖ ≤ μ * ‖v‖ + (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2)`. -/
theorem norm_tameUniformGrad_le {μ lam : ℝ} (p : ℝ) {N : ℕ}
    (hμ : 0 ≤ μ) (hlam : 0 < lam) (hN : 0 < N)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tameUniformGrad μ lam p N U v‖ ≤ μ * ‖v‖ + (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2) := by
  let w := gradient U v - μ • v
  let c : ℝ := Real.sqrt lam * (N : ℝ) ^ (-(p / 2))
  have hsqrt : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hrpow : 0 < (N : ℝ) ^ (-(p / 2)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hc : 0 < c := mul_pos hsqrt hrpow
  have hc_inv : c⁻¹ = (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2) := by
    dsimp [c]; rw [mul_inv, Real.rpow_neg (Nat.cast_nonneg N), inv_inv]
  have hden_pos : 0 < 1 + c * ‖w‖ := by positivity
  have htame : ‖(1 / (1 + c * ‖w‖)) • w‖ ≤ (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
    exact (div_one_add_mul_le_inv hc (norm_nonneg w)).trans_eq hc_inv
  have hlin : ‖μ • v‖ = μ * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hμ]
  rw [tameUniformGrad_def]
  calc ‖(1 / (1 + c * ‖w‖)) • w + μ • v‖
      ≤ ‖(1 / (1 + c * ‖w‖)) • w‖ + ‖μ • v‖ := norm_add_le _ _
    _ ≤ (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2) + μ * ‖v‖ := add_le_add htame hlin.le
    _ = μ * ‖v‖ + (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2) := add_comm _ _

/-- Squared linear-growth bound for uniform taming:
`‖tameUniformGrad μ lam p N U v‖ ^ 2 ≤ 2 * μ ^ 2 * ‖v‖ ^ 2 + 2 * lam⁻¹ * (N : ℝ) ^ p`. -/
theorem norm_sq_tameUniformGrad_le (μ : ℝ) {lam : ℝ} (p : ℝ) {N : ℕ}
    (hlam : 0 < lam) (hN : 0 < N)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tameUniformGrad μ lam p N U v‖ ^ 2 ≤
      2 * μ ^ 2 * ‖v‖ ^ 2 + 2 * lam⁻¹ * (N : ℝ) ^ p := by
  let w := gradient U v - μ • v
  let c : ℝ := Real.sqrt lam * (N : ℝ) ^ (-(p / 2))
  have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr hlam) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _)
  have hc_inv : c⁻¹ = (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2) := by
    dsimp [c]; rw [mul_inv, Real.rpow_neg (Nat.cast_nonneg N), inv_inv]
  have htame : ‖(1 / (1 + c * ‖w‖)) • w‖ ≤ (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
    exact (div_one_add_mul_le_inv hc (norm_nonneg w)).trans_eq hc_inv
  have hnorm : ‖tameUniformGrad μ lam p N U v‖ ≤
      |μ| * ‖v‖ + (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2) := by
    have hlin : ‖μ • v‖ = |μ| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    rw [tameUniformGrad_def]
    calc ‖(1 / (1 + c * ‖w‖)) • w + μ • v‖
        ≤ ‖(1 / (1 + c * ‖w‖)) • w‖ + ‖μ • v‖ := norm_add_le _ _
      _ ≤ (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2) + |μ| * ‖v‖ := add_le_add htame hlin.le
      _ = |μ| * ‖v‖ + (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2) := add_comm _ _
  have hsq : ‖tameUniformGrad μ lam p N U v‖ ^ 2 ≤
      (|μ| * ‖v‖ + (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hsplit : (|μ| * ‖v‖ + (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2)) ^ 2 ≤
      2 * (|μ| * ‖v‖) ^ 2 + 2 * ((Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2)) ^ 2 := by
    nlinarith [sq_nonneg (|μ| * ‖v‖ - (Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2))]
  have hlam_sq : ((Real.sqrt lam)⁻¹) ^ 2 = lam⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hlam.le]
  have hrpow_sq : ((N : ℝ) ^ (p / 2)) ^ 2 = (N : ℝ) ^ p := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg N)]; congr 1; push_cast; ring
  calc ‖tameUniformGrad μ lam p N U v‖ ^ 2
      ≤ 2 * (|μ| * ‖v‖) ^ 2 + 2 * ((Real.sqrt lam)⁻¹ * (N : ℝ) ^ (p / 2)) ^ 2 := hsq.trans hsplit
    _ = 2 * μ ^ 2 * ‖v‖ ^ 2 + 2 * lam⁻¹ * (N : ℝ) ^ p := by
        rw [mul_pow, sq_abs, mul_pow, hlam_sq, hrpow_sq]; ring

/-- Coordinate-wise linear growth bound for `tameCoordGrad`:
`|tameCoordGrad μ lam U v i| ≤ μ * |v i| + (Real.sqrt lam)⁻¹`. -/
theorem abs_tameCoordGrad_apply_le {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) (i : Fin dθ ⊕ Fin dx) :
    |tameCoordGrad μ lam U v i| ≤ μ * |v i| + (Real.sqrt lam)⁻¹ := by
  let w : ℝ := gradient U v i - μ * v i
  have htame : |w / (1 + Real.sqrt lam * |w|)| ≤ (Real.sqrt lam)⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + Real.sqrt lam * |w|)]
    exact div_one_add_mul_le_inv (Real.sqrt_pos.mpr hlam) (abs_nonneg w)
  have hlin : |μ * v i| = μ * |v i| := by rw [abs_mul, abs_of_nonneg hμ]
  rw [tameCoordGrad_apply]
  calc |w / (1 + Real.sqrt lam * |w|) + μ * v i|
      ≤ |w / (1 + Real.sqrt lam * |w|)| + |μ * v i| := abs_add_le _ _
    _ ≤ (Real.sqrt lam)⁻¹ + μ * |v i| := add_le_add htame hlin.le
    _ = μ * |v i| + (Real.sqrt lam)⁻¹ := add_comm _ _

/-- Squared coordinate-wise linear growth bound for `tameCoordGrad`:
`(tameCoordGrad μ lam U v i) ^ 2 ≤ 2 * μ ^ 2 * (v i) ^ 2 + 2 * lam⁻¹`. -/
theorem sq_tameCoordGrad_apply_le (μ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) (i : Fin dθ ⊕ Fin dx) :
    (tameCoordGrad μ lam U v i) ^ 2 ≤ 2 * μ ^ 2 * (v i) ^ 2 + 2 * lam⁻¹ := by
  let w : ℝ := gradient U v i - μ * v i
  have htame : |w / (1 + Real.sqrt lam * |w|)| ≤ (Real.sqrt lam)⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + Real.sqrt lam * |w|)]
    exact div_one_add_mul_le_inv (Real.sqrt_pos.mpr hlam) (abs_nonneg w)
  have hlin : |μ * v i| = |μ| * |v i| := abs_mul μ (v i)
  have habs : |tameCoordGrad μ lam U v i| ≤ |μ| * |v i| + (Real.sqrt lam)⁻¹ := by
    rw [tameCoordGrad_apply]
    calc |w / (1 + Real.sqrt lam * |w|) + μ * v i|
        ≤ |w / (1 + Real.sqrt lam * |w|)| + |μ * v i| := abs_add_le _ _
      _ ≤ (Real.sqrt lam)⁻¹ + |μ| * |v i| := add_le_add htame hlin.le
      _ = |μ| * |v i| + (Real.sqrt lam)⁻¹ := add_comm _ _
  have hsq : (tameCoordGrad μ lam U v i) ^ 2 ≤ (|μ| * |v i| + (Real.sqrt lam)⁻¹) ^ 2 := by
    rw [← sq_abs (tameCoordGrad μ lam U v i)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsplit : (|μ| * |v i| + (Real.sqrt lam)⁻¹) ^ 2 ≤
      2 * (|μ| * |v i|) ^ 2 + 2 * ((Real.sqrt lam)⁻¹) ^ 2 := by
    nlinarith [sq_nonneg (|μ| * |v i| - (Real.sqrt lam)⁻¹)]
  calc (tameCoordGrad μ lam U v i) ^ 2
      ≤ 2 * (|μ| * |v i|) ^ 2 + 2 * ((Real.sqrt lam)⁻¹) ^ 2 := hsq.trans hsplit
    _ = 2 * μ ^ 2 * (v i) ^ 2 + 2 * lam⁻¹ := by
        rw [mul_pow, sq_abs, sq_abs, inv_pow, Real.sq_sqrt hlam.le]; ring

/-- Squared Euclidean norm linear-growth bound for `tameCoordGrad`:
`‖tameCoordGrad μ lam U v‖ ^ 2 ≤ 2 * μ ^ 2 * ‖v‖ ^ 2 + 2 * ((dθ + dx : ℕ) : ℝ) * lam⁻¹`. -/
theorem norm_sq_tameCoordGrad_le (μ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tameCoordGrad μ lam U v‖ ^ 2 ≤
      2 * μ ^ 2 * ‖v‖ ^ 2 + 2 * ((dθ + dx : ℕ) : ℝ) * lam⁻¹ := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin dθ ⊕ Fin dx, (tameCoordGrad μ lam U v i) ^ 2
      ≤ ∑ i : Fin dθ ⊕ Fin dx, (2 * μ ^ 2 * (v i) ^ 2 + 2 * lam⁻¹) :=
        Finset.sum_le_sum fun i _ ↦ sq_tameCoordGrad_apply_le μ hlam U v i
    _ = 2 * μ ^ 2 * ∑ i : Fin dθ ⊕ Fin dx, (v i) ^ 2 +
          2 * ((dθ + dx : ℕ) : ℝ) * lam⁻¹ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Sharp Property 1 for coordinate-wise taming:
`‖tameCoordGrad μ lam U v‖ ≤ μ * ‖v‖ + Real.sqrt (dθ + dx : ℝ) * (Real.sqrt lam)⁻¹`. -/
theorem norm_tameCoordGrad_le_sqrt {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tameCoordGrad μ lam U v‖ ≤
      μ * ‖v‖ + Real.sqrt (dθ + dx : ℝ) * (Real.sqrt lam)⁻¹ := by
  let t : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) := WithLp.toLp 2 fun i ↦
    (gradient U v i - μ * v i) / (1 + Real.sqrt lam * |gradient U v i - μ * v i|)
  have hdecomp : tameCoordGrad μ lam U v = t + μ • v := by
    ext i; simp [t, tameCoordGrad_apply]
  have ht_sq : ‖t‖ ^ 2 ≤ (Real.sqrt (dθ + dx : ℝ) * (Real.sqrt lam)⁻¹) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord (i : Fin dθ ⊕ Fin dx) : (t i) ^ 2 ≤ ((Real.sqrt lam)⁻¹) ^ 2 := by
      rw [← sq_abs (t i)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have hti : t i = (gradient U v i - μ * v i) /
          (1 + Real.sqrt lam * |gradient U v i - μ * v i|) := rfl
      have hden_pos : 0 < 1 + Real.sqrt lam * |gradient U v i - μ * v i| := by positivity
      rw [hti, abs_div, abs_of_pos hden_pos]
      exact div_one_add_mul_le_inv (Real.sqrt_pos.mpr hlam) (abs_nonneg _)
    calc ∑ i : Fin dθ ⊕ Fin dx, (t i) ^ 2
        ≤ ∑ _i : Fin dθ ⊕ Fin dx, ((Real.sqrt lam)⁻¹) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ((dθ + dx : ℕ) : ℝ) * ((Real.sqrt lam)⁻¹) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
      _ = (Real.sqrt (dθ + dx : ℝ) * (Real.sqrt lam)⁻¹) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  have ht_le : ‖t‖ ≤ Real.sqrt (dθ + dx : ℝ) * (Real.sqrt lam)⁻¹ :=
    (sq_le_sq₀ (norm_nonneg t) (by positivity)).mp ht_sq
  have hlin : ‖μ • v‖ = μ * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hμ]
  rw [hdecomp]
  calc ‖t + μ • v‖ ≤ ‖t‖ + ‖μ • v‖ := norm_add_le t (μ • v)
    _ ≤ Real.sqrt (dθ + dx : ℝ) * (Real.sqrt lam)⁻¹ + μ * ‖v‖ := add_le_add ht_le hlin.le
    _ = μ * ‖v‖ + Real.sqrt (dθ + dx : ℝ) * (Real.sqrt lam)⁻¹ := add_comm _ _

/-- Property 1 for coordinate-wise taming:
`‖tameCoordGrad μ lam U v‖ ≤ μ * ‖v‖ + ((dθ + dx : ℕ) : ℝ) * (Real.sqrt lam)⁻¹`. -/
theorem norm_tameCoordGrad_le {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tameCoordGrad μ lam U v‖ ≤
      μ * ‖v‖ + ((dθ + dx : ℕ) : ℝ) * (Real.sqrt lam)⁻¹ := by
  have hsqrt : Real.sqrt (dθ + dx : ℝ) ≤ ((dθ + dx : ℕ) : ℝ) := by
    rw [show (dθ + dx : ℝ) = ((dθ + dx : ℕ) : ℝ) by push_cast; rfl]
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (show dθ + dx ≤ (dθ + dx) ^ 2 by nlinarith)
  refine (norm_tameCoordGrad_le_sqrt hμ hlam U v).trans ?_
  gcongr

end Property1

/-! ### Part 3: Property 2 (Approximation error to `gradient U`) -/

section Property2

variable {dθ dx : ℕ}

/-- Explicit polynomial approximation error constant
`C₁ = 2 ^ (2 * (ℓ + 3 / 2)) * max ((tIplaGrowthConst L U) ^ 2) (μ ^ 2)`. -/
def tameApproxConst (L ℓ μ : ℝ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * (ℓ + 3 / 2)) * max ((tIplaGrowthConst L U) ^ 2) (μ ^ 2)

/-- Definitional formula for `tameApproxConst`. -/
theorem tameApproxConst_def (L ℓ μ : ℝ) (U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ) :
    tameApproxConst L ℓ μ U =
      (2 : ℝ) ^ (2 * (ℓ + 3 / 2)) * max ((tIplaGrowthConst L U) ^ 2) (μ ^ 2) := rfl

private lemma norm_sq_gradient_sub_smul_le {L ℓ : ℝ} (μ : ℝ)
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : HasPolyLipGrad L ℓ U)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖gradient U v - μ • v‖ ^ 2 ≤ tameApproxConst L ℓ μ U * (1 + ‖v‖ ^ (2 * (ℓ + 1))) := by
  have hℓ : 0 < ℓ := hU.2.2.1
  let K : ℝ := tIplaGrowthConst L U
  have hg : ‖gradient U v‖ ≤ K * (1 + ‖v‖ ^ (ℓ + 1)) :=
    norm_gradient_le_of_hasPolyLipGrad hU v
  have hv_le : ‖v‖ ≤ 1 + ‖v‖ ^ (ℓ + 1) := by
    rcases le_or_gt ‖v‖ 1 with hv1 | hv1
    · exact hv1.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg v) _))
    · have hr := Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith : (1 : ℝ) ≤ ℓ + 1)
      rw [Real.rpow_one] at hr; exact hr.trans (le_add_of_nonneg_left zero_le_one)
  have hlin : ‖μ • v‖ ≤ |μ| * (1 + ‖v‖ ^ (ℓ + 1)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hv_le (abs_nonneg μ)
  have hw_le : ‖gradient U v - μ • v‖ ≤ (K + |μ|) * (1 + ‖v‖ ^ (ℓ + 1)) := by
    calc ‖gradient U v - μ • v‖ ≤ ‖gradient U v‖ + ‖μ • v‖ := norm_sub_le _ _
      _ ≤ K * (1 + ‖v‖ ^ (ℓ + 1)) + |μ| * (1 + ‖v‖ ^ (ℓ + 1)) := add_le_add hg hlin
      _ = (K + |μ|) * (1 + ‖v‖ ^ (ℓ + 1)) := by ring
  have hw_sq : ‖gradient U v - μ • v‖ ^ 2 ≤
      (K + |μ|) ^ 2 * (1 + ‖v‖ ^ (ℓ + 1)) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hw_le 2
  have hcoef : (K + |μ|) ^ 2 ≤ 4 * max (K ^ 2) (μ ^ 2) := by
    have hK_le : K ^ 2 ≤ max (K ^ 2) (μ ^ 2) := le_max_left _ _
    have hμ_le : |μ| ^ 2 ≤ max (K ^ 2) (μ ^ 2) := by
      rw [sq_abs]; exact le_max_right _ _
    nlinarith [sq_nonneg (K - |μ|)]
  have hpoly : (1 + ‖v‖ ^ (ℓ + 1)) ^ 2 ≤ 2 * (1 + ‖v‖ ^ (2 * (ℓ + 1))) := by
    have hrpow : (‖v‖ ^ (ℓ + 1)) ^ 2 = ‖v‖ ^ (2 * (ℓ + 1)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg v)]; congr 1; push_cast; ring
    rw [← hrpow]
    nlinarith [sq_nonneg (1 - ‖v‖ ^ (ℓ + 1))]
  have hexp : (8 : ℝ) ≤ (2 : ℝ) ^ (2 * (ℓ + 3 / 2)) := by
    have h3 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h3]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hC_ge : 8 * max (K ^ 2) (μ ^ 2) ≤ tameApproxConst L ℓ μ U := by
    rw [tameApproxConst_def]
    exact mul_le_mul_of_nonneg_right hexp (le_trans (sq_nonneg _) (le_max_right _ _))
  calc ‖gradient U v - μ • v‖ ^ 2
      ≤ (K + |μ|) ^ 2 * (1 + ‖v‖ ^ (ℓ + 1)) ^ 2 := hw_sq
    _ ≤ (4 * max (K ^ 2) (μ ^ 2)) * (2 * (1 + ‖v‖ ^ (2 * (ℓ + 1)))) :=
        mul_le_mul hcoef hpoly (sq_nonneg _) (by positivity)
    _ = 8 * max (K ^ 2) (μ ^ 2) * (1 + ‖v‖ ^ (2 * (ℓ + 1))) := by ring
    _ ≤ tameApproxConst L ℓ μ U * (1 + ‖v‖ ^ (2 * (ℓ + 1))) :=
        mul_le_mul_of_nonneg_right hC_ge (by positivity)

private lemma norm_le_sum_abs (z : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖z‖ ≤ ∑ i : Fin dθ ⊕ Fin dx, |z i| := by
  refine (sq_le_sq₀ (norm_nonneg z) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum_sq (s : Finset (Fin dθ ⊕ Fin dx)) :
      ∑ i ∈ s, (z i) ^ 2 ≤ (∑ i ∈ s, |z i|) ^ 2 := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, sq_abs]
      have hcross : 0 ≤ 2 * |z a| * ∑ i ∈ s, |z i| :=
        mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      linarith
  exact hsum_sq Finset.univ

/-- Property 2 for uniform taming:
`‖tameUniformGrad μ lam p N U v - gradient U v‖ ≤`
`tameApproxConst L ℓ μ U * Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) * (1 + ‖v‖ ^ (2 * (ℓ + 1)))`. -/
theorem norm_tameUniformGrad_sub_gradient_le {L ℓ : ℝ} (μ lam p : ℝ) (N : ℕ)
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : HasPolyLipGrad L ℓ U)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tameUniformGrad μ lam p N U v - gradient U v‖ ≤
      tameApproxConst L ℓ μ U * Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) *
        (1 + ‖v‖ ^ (2 * (ℓ + 1))) := by
  let w := gradient U v - μ • v
  let c : ℝ := Real.sqrt lam * (N : ℝ) ^ (-(p / 2))
  have hc_nn : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg lam) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hden_ge : 1 ≤ 1 + c * ‖w‖ := le_add_of_nonneg_right (mul_nonneg hc_nn (norm_nonneg w))
  have hdiff : tameUniformGrad μ lam p N U v - gradient U v =
      (-(c * ‖w‖ / (1 + c * ‖w‖))) • w := by
    rw [tameUniformGrad_def, add_sub_assoc, show μ • v - gradient U v = -w by simp [w],
      ← neg_one_smul ℝ w]
    change (1 / (1 + c * ‖w‖)) • w + (-1 : ℝ) • w = _
    rw [← add_smul]; congr 1
    have hden_ne : 1 + c * ‖w‖ ≠ 0 := (zero_lt_one.trans_le hden_ge).ne'
    field_simp [hden_ne]; ring
  have hnorm_diff : ‖tameUniformGrad μ lam p N U v - gradient U v‖ ≤ c * ‖w‖ ^ 2 := by
    have hfrac_nn : 0 ≤ c * ‖w‖ / (1 + c * ‖w‖) :=
      div_nonneg (mul_nonneg hc_nn (norm_nonneg w)) (zero_lt_one.trans_le hden_ge).le
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hfrac_nn,
      div_mul_eq_mul_div, mul_assoc, ← sq]
    exact div_le_self (mul_nonneg hc_nn (sq_nonneg _)) hden_ge
  calc ‖tameUniformGrad μ lam p N U v - gradient U v‖
      ≤ c * ‖w‖ ^ 2 := hnorm_diff
    _ ≤ c * (tameApproxConst L ℓ μ U * (1 + ‖v‖ ^ (2 * (ℓ + 1)))) :=
        mul_le_mul_of_nonneg_left (norm_sq_gradient_sub_smul_le μ hU v) hc_nn
    _ = tameApproxConst L ℓ μ U * Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) *
          (1 + ‖v‖ ^ (2 * (ℓ + 1))) := by dsimp [c]; ring

/-- Property 2 for coordinate-wise taming (with no dimension factor):
`‖tameCoordGrad μ lam U v - gradient U v‖ ≤`
`tameApproxConst L ℓ μ U * Real.sqrt lam * (1 + ‖v‖ ^ (2 * (ℓ + 1)))`. -/
theorem norm_tameCoordGrad_sub_gradient_le {L ℓ : ℝ} (μ lam : ℝ)
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : HasPolyLipGrad L ℓ U)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tameCoordGrad μ lam U v - gradient U v‖ ≤
      tameApproxConst L ℓ μ U * Real.sqrt lam * (1 + ‖v‖ ^ (2 * (ℓ + 1))) := by
  let w := gradient U v - μ • v
  have hsqrt_nn : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg lam
  have hcoord (i : Fin dθ ⊕ Fin dx) :
      |(tameCoordGrad μ lam U v - gradient U v) i| ≤ Real.sqrt lam * (w i) ^ 2 := by
    have hwi : w i = gradient U v i - μ * v i := rfl
    have hden_ge : 1 ≤ 1 + Real.sqrt lam * |w i| :=
      le_add_of_nonneg_right (mul_nonneg hsqrt_nn (abs_nonneg _))
    have hden_ne : 1 + Real.sqrt lam * |w i| ≠ 0 := (zero_lt_one.trans_le hden_ge).ne'
    have hdiff_i : (tameCoordGrad μ lam U v - gradient U v) i =
        -(Real.sqrt lam * |w i| * w i) / (1 + Real.sqrt lam * |w i|) := by
      simp only [PiLp.sub_apply, tameCoordGrad_apply, ← hwi]
      field_simp [hden_ne]; rw [hwi]; ring
    rw [hdiff_i, abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg hsqrt_nn, abs_abs,
      abs_of_pos (zero_lt_one.trans_le hden_ge), mul_assoc, ← sq, sq_abs]
    exact div_le_self (mul_nonneg hsqrt_nn (sq_nonneg _)) hden_ge
  have hsum : ‖tameCoordGrad μ lam U v - gradient U v‖ ≤ Real.sqrt lam * ‖w‖ ^ 2 := by
    calc ‖tameCoordGrad μ lam U v - gradient U v‖
        ≤ ∑ i : Fin dθ ⊕ Fin dx, |(tameCoordGrad μ lam U v - gradient U v) i| :=
          norm_le_sum_abs _
      _ ≤ ∑ i : Fin dθ ⊕ Fin dx, Real.sqrt lam * (w i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = Real.sqrt lam * ‖w‖ ^ 2 := by
          rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
  calc ‖tameCoordGrad μ lam U v - gradient U v‖
      ≤ Real.sqrt lam * ‖w‖ ^ 2 := hsum
    _ ≤ Real.sqrt lam * (tameApproxConst L ℓ μ U * (1 + ‖v‖ ^ (2 * (ℓ + 1)))) :=
        mul_le_mul_of_nonneg_left (norm_sq_gradient_sub_smul_le μ hU v) hsqrt_nn
    _ = tameApproxConst L ℓ μ U * Real.sqrt lam * (1 + ‖v‖ ^ (2 * (ℓ + 1))) := by ring

/-- Squared Property 2 bound for uniform taming:
`‖tameUniformGrad μ lam p N U v - gradient U v‖ ^ 2 ≤`
`2 * (tameApproxConst L ℓ μ U) ^ 2 * lam * (N : ℝ) ^ (-p) * (1 + ‖v‖ ^ (4 * (ℓ + 1)))`. -/
theorem norm_sq_tameUniformGrad_sub_gradient_le {L ℓ : ℝ} (μ : ℝ) {lam : ℝ} (p : ℝ) (N : ℕ)
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : HasPolyLipGrad L ℓ U) (hlam : 0 ≤ lam)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tameUniformGrad μ lam p N U v - gradient U v‖ ^ 2 ≤
      2 * (tameApproxConst L ℓ μ U) ^ 2 * lam * (N : ℝ) ^ (-p) *
        (1 + ‖v‖ ^ (4 * (ℓ + 1))) := by
  have h1 := norm_tameUniformGrad_sub_gradient_le μ lam p N hU v
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hrpow_N : ((N : ℝ) ^ (-(p / 2))) ^ 2 = (N : ℝ) ^ (-p) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg N)]; congr 1; push_cast; ring
  have hrpow_v : (‖v‖ ^ (2 * (ℓ + 1))) ^ 2 = ‖v‖ ^ (4 * (ℓ + 1)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg v)]; congr 1; push_cast; ring
  have hpoly : (1 + ‖v‖ ^ (2 * (ℓ + 1))) ^ 2 ≤ 2 * (1 + ‖v‖ ^ (4 * (ℓ + 1))) := by
    rw [← hrpow_v]; nlinarith [sq_nonneg (1 - ‖v‖ ^ (2 * (ℓ + 1)))]
  have hlam_sq : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam
  calc ‖tameUniformGrad μ lam p N U v - gradient U v‖ ^ 2
      ≤ (tameApproxConst L ℓ μ U * Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) *
          (1 + ‖v‖ ^ (2 * (ℓ + 1)))) ^ 2 := hsq
    _ = (tameApproxConst L ℓ μ U) ^ 2 * lam * (N : ℝ) ^ (-p) *
          (1 + ‖v‖ ^ (2 * (ℓ + 1))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hlam_sq, hrpow_N]
    _ ≤ (tameApproxConst L ℓ μ U) ^ 2 * lam * (N : ℝ) ^ (-p) *
          (2 * (1 + ‖v‖ ^ (4 * (ℓ + 1)))) := by
        refine mul_le_mul_of_nonneg_left hpoly ?_
        exact mul_nonneg (mul_nonneg (sq_nonneg _) hlam) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    _ = 2 * (tameApproxConst L ℓ μ U) ^ 2 * lam * (N : ℝ) ^ (-p) *
          (1 + ‖v‖ ^ (4 * (ℓ + 1))) := by ring

/-- Squared Property 2 bound for coordinate-wise taming:
`‖tameCoordGrad μ lam U v - gradient U v‖ ^ 2 ≤`
`2 * (tameApproxConst L ℓ μ U) ^ 2 * lam * (1 + ‖v‖ ^ (4 * (ℓ + 1)))`. -/
theorem norm_sq_tameCoordGrad_sub_gradient_le {L ℓ : ℝ} (μ : ℝ) {lam : ℝ}
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : HasPolyLipGrad L ℓ U) (hlam : 0 ≤ lam)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    ‖tameCoordGrad μ lam U v - gradient U v‖ ^ 2 ≤
      2 * (tameApproxConst L ℓ μ U) ^ 2 * lam * (1 + ‖v‖ ^ (4 * (ℓ + 1))) := by
  have h1 := norm_tameCoordGrad_sub_gradient_le μ lam hU v
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hrpow_v : (‖v‖ ^ (2 * (ℓ + 1))) ^ 2 = ‖v‖ ^ (4 * (ℓ + 1)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg v)]; congr 1; push_cast; ring
  have hpoly : (1 + ‖v‖ ^ (2 * (ℓ + 1))) ^ 2 ≤ 2 * (1 + ‖v‖ ^ (4 * (ℓ + 1))) := by
    rw [← hrpow_v]; nlinarith [sq_nonneg (1 - ‖v‖ ^ (2 * (ℓ + 1)))]
  calc ‖tameCoordGrad μ lam U v - gradient U v‖ ^ 2
      ≤ (tameApproxConst L ℓ μ U * Real.sqrt lam * (1 + ‖v‖ ^ (2 * (ℓ + 1)))) ^ 2 := hsq
    _ = (tameApproxConst L ℓ μ U) ^ 2 * lam * (1 + ‖v‖ ^ (2 * (ℓ + 1))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hlam]
    _ ≤ (tameApproxConst L ℓ μ U) ^ 2 * lam * (2 * (1 + ‖v‖ ^ (4 * (ℓ + 1)))) :=
        mul_le_mul_of_nonneg_left hpoly (mul_nonneg (sq_nonneg _) hlam)
    _ = 2 * (tameApproxConst L ℓ μ U) ^ 2 * lam * (1 + ‖v‖ ^ (4 * (ℓ + 1))) := by ring

end Property2

/-! ### Part 4: Property 3 (Inherited dissipativity) and A2-only sharpness -/

section Property3

variable {dθ dx d : ℕ}

/-- Property 3 for uniform taming: `HasStrongConvexGrad μ U` implies
`(μ / 2) * ‖v‖ ^ 2 - tIplaDissipConst μ U ≤ ⟪v, tameUniformGrad μ lam p N U v⟫_ℝ`. -/
theorem inner_tameUniformGrad_ge {μ : ℝ} (lam p : ℝ) (N : ℕ)
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : HasStrongConvexGrad μ U)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    (μ / 2) * ‖v‖ ^ 2 - tIplaDissipConst μ U ≤ ⟪v, tameUniformGrad μ lam p N U v⟫_ℝ := by
  have hμ : 0 < μ := hU.2.1
  have hbase : (μ / 2) * ‖v‖ ^ 2 - tIplaDissipConst μ U ≤ ⟪v, gradient U v⟫_ℝ :=
    inner_gradient_ge_of_hasStrongConvexGrad hU v
  let α : ℝ := 1 / (1 + Real.sqrt lam * (N : ℝ) ^ (-(p / 2)) * ‖gradient U v - μ • v‖)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 := by
    dsimp [α]
    exact div_le_one_of_le₀
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _)))
      (by positivity)
  have htame : tameUniformGrad μ lam p N U v = α • gradient U v + (1 - α) • (μ • v) := by
    rw [tameUniformGrad_def]
    change α • (gradient U v - μ • v) + μ • v = α • gradient U v + (1 - α) • (μ • v)
    module
  have hinner : ⟪v, tameUniformGrad μ lam p N U v⟫_ℝ =
      α * ⟪v, gradient U v⟫_ℝ + (1 - α) * (μ * ‖v‖ ^ 2) := by
    rw [htame, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by
    rw [tIplaDissipConst_def]; positivity
  have h1 : α * ((μ / 2) * ‖v‖ ^ 2 - tIplaDissipConst μ U) ≤ α * ⟪v, gradient U v⟫_ℝ :=
    mul_le_mul_of_nonneg_left hbase hα_pos.le
  have h2 : (1 - α) * ((μ / 2) * ‖v‖ ^ 2) ≤ (1 - α) * (μ * ‖v‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hα_le)
    nlinarith [sq_nonneg ‖v‖]
  have h3 : α * tIplaDissipConst μ U ≤ tIplaDissipConst μ U :=
    mul_le_of_le_one_left hb_nn hα_le
  rw [hinner]; linarith

private lemma scalar_tame_dissip {μ a g x c : ℝ} (hμ : 0 < μ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd : (μ / 2) * x ^ 2 - c ≤ g * x) :
    (μ / 2) * x ^ 2 - c ≤ ((g - μ * x) / (1 + a) + μ * x) * x := by
  let α : ℝ := 1 / (1 + a)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right ha) (by positivity)
  have hdecomp : ((g - μ * x) / (1 + a) + μ * x) * x =
      α * (g * x) + (1 - α) * (μ * x ^ 2) := by
    dsimp [α]; ring
  have h1 : α * ((μ / 2) * x ^ 2 - c) ≤ α * (g * x) :=
    mul_le_mul_of_nonneg_left hd hα_pos.le
  have h2 : (1 - α) * ((μ / 2) * x ^ 2) ≤ (1 - α) * (μ * x ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hα_le)
    nlinarith [sq_nonneg x]
  have h3 : α * c ≤ c := mul_le_of_le_one_left hc hα_le
  rw [hdecomp]; linarith

/-- Coordinate-wise inherited dissipativity of `tameCoordGrad` under `HasCoordDissipativity`. -/
theorem coord_mul_tameCoordGrad_ge {μ : ℝ} (lam : ℝ)
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : HasCoordDissipativity μ U)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) (i : Fin dθ ⊕ Fin dx) :
    (μ / 2) * (v i) ^ 2 - (1 / (2 * μ)) * (gradient U 0 i) ^ 2 ≤
      tameCoordGrad μ lam U v i * v i := by
  rcases hU with ⟨hμ, hcoord⟩
  rw [tameCoordGrad_apply]
  exact scalar_tame_dissip hμ (mul_nonneg (Real.sqrt_nonneg lam) (abs_nonneg _))
    (by positivity) (hcoord v i)

/-- Property 3 for coordinate-wise taming under `HasCoordDissipativity`:
`(μ / 2) * ‖v‖ ^ 2 - tIplaDissipConst μ U ≤ ⟪v, tameCoordGrad μ lam U v⟫_ℝ`. -/
theorem inner_tameCoordGrad_ge_of_hasCoordDissipativity {μ : ℝ} (lam : ℝ)
    {U : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx) → ℝ} (hU : HasCoordDissipativity μ U)
    (v : EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)) :
    (μ / 2) * ‖v‖ ^ 2 - tIplaDissipConst μ U ≤ ⟪v, tameCoordGrad μ lam U v⟫_ℝ := by
  have hμ : 0 < μ := hU.1
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    coord_mul_tameCoordGrad_ge lam hU v i
  have hlhs : ∑ i : Fin dθ ⊕ Fin dx,
      ((μ / 2) * (v i) ^ 2 - (1 / (2 * μ)) * (gradient U 0 i) ^ 2) =
      (μ / 2) * ‖v‖ ^ 2 - tIplaDissipConst μ U := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, tIplaDissipConst_def]
    ring
  have hrhs : ∑ i : Fin dθ ⊕ Fin dx, tameCoordGrad μ lam U v i * v i =
      ⟪v, tameCoordGrad μ lam U v⟫_ℝ := by
    simp only [PiLp.inner_apply, Real.inner_apply, mul_comm]
  linarith

/-- Coupled coordinate-wise inherited dissipativity of `tameCoordGrad` under
`HasCoupledCoordDissipativity`. -/
theorem coupled_coord_mul_tameCoordGrad_ge {μ ρ : ℝ} (lam : ℝ)
    {U : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ} (hU : HasCoupledCoordDissipativity μ ρ U)
    (θ x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ((μ / 2) * (θ i) ^ 2 - ρ * (x i) ^ 2 -
        (1 / (2 * μ)) * (tIplaPairTheta (gradient U 0) i) ^ 2 ≤
      tIplaPairTheta (tameCoordGrad μ lam U (tIplaPair θ x)) i * θ i) ∧
    ((μ / 2) * (x i) ^ 2 - ρ * (θ i) ^ 2 -
        (1 / (2 * μ)) * (tIplaPairX (gradient U 0) i) ^ 2 ≤
      tIplaPairX (tameCoordGrad μ lam U (tIplaPair θ x)) i * x i) := by
  rcases hU with ⟨hμ, hρ, _, hcoupled⟩
  obtain ⟨hθ, hx⟩ := hcoupled θ x i
  constructor
  · have hc : 0 ≤ ρ * (x i) ^ 2 + (1 / (2 * μ)) * (tIplaPairTheta (gradient U 0) i) ^ 2 := by
      positivity
    have hd : (μ / 2) * (θ i) ^ 2 -
        (ρ * (x i) ^ 2 + (1 / (2 * μ)) * (tIplaPairTheta (gradient U 0) i) ^ 2) ≤
        tIplaPairTheta (gradient U (tIplaPair θ x)) i * θ i := by linarith
    have ha : 0 ≤ Real.sqrt lam * |tIplaPairTheta (gradient U (tIplaPair θ x)) i - μ * θ i| :=
      mul_nonneg (Real.sqrt_nonneg lam) (abs_nonneg _)
    have hres := scalar_tame_dissip hμ ha hc hd
    simpa only [tIplaPairTheta_apply, tameCoordGrad_apply, tIplaPair_apply_inl, sub_add_eq_sub_sub]
      using hres
  · have hc : 0 ≤ ρ * (θ i) ^ 2 + (1 / (2 * μ)) * (tIplaPairX (gradient U 0) i) ^ 2 := by
      positivity
    have hd : (μ / 2) * (x i) ^ 2 -
        (ρ * (θ i) ^ 2 + (1 / (2 * μ)) * (tIplaPairX (gradient U 0) i) ^ 2) ≤
        tIplaPairX (gradient U (tIplaPair θ x)) i * x i := by linarith
    have ha : 0 ≤ Real.sqrt lam * |tIplaPairX (gradient U (tIplaPair θ x)) i - μ * x i| :=
      mul_nonneg (Real.sqrt_nonneg lam) (abs_nonneg _)
    have hres := scalar_tame_dissip hμ ha hc hd
    simpa only [tIplaPairX_apply, tameCoordGrad_apply, tIplaPair_apply_inr, sub_add_eq_sub_sub]
      using hres

/-- Property 3 for coordinate-wise taming under `HasCoupledCoordDissipativity`:
`(μ / 2 - ρ) * ‖v‖ ^ 2 - tIplaDissipConst μ U ≤ ⟪v, tameCoordGrad μ lam U v⟫_ℝ`. -/
theorem inner_tameCoordGrad_ge_of_hasCoupledCoordDissipativity {μ ρ : ℝ} (lam : ℝ)
    {U : EuclideanSpace ℝ (Fin d ⊕ Fin d) → ℝ} (hU : HasCoupledCoordDissipativity μ ρ U)
    (v : EuclideanSpace ℝ (Fin d ⊕ Fin d)) :
    (μ / 2 - ρ) * ‖v‖ ^ 2 - tIplaDissipConst μ U ≤ ⟪v, tameCoordGrad μ lam U v⟫_ℝ := by
  let θ := tIplaPairTheta v
  let x := tIplaPairX v
  have hv : tIplaPair θ x = v := tIplaPair_tIplaPairTheta_tIplaPairX v
  have hθ_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (coupled_coord_mul_tameCoordGrad_ge lam hU θ x i).1
  have hx_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (coupled_coord_mul_tameCoordGrad_ge lam hU θ x i).2
  have hlhs :
      (∑ i : Fin d, ((μ / 2) * (θ i) ^ 2 - ρ * (x i) ^ 2 -
          (1 / (2 * μ)) * (tIplaPairTheta (gradient U 0) i) ^ 2)) +
      (∑ i : Fin d, ((μ / 2) * (x i) ^ 2 - ρ * (θ i) ^ 2 -
          (1 / (2 * μ)) * (tIplaPairX (gradient U 0) i) ^ 2)) =
      (μ / 2 - ρ) * ‖v‖ ^ 2 - tIplaDissipConst μ U := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    rw [tIplaDissipConst_def, norm_sq_eq_tIplaPairTheta_add_tIplaPairX v,
      norm_sq_eq_tIplaPairTheta_add_tIplaPairX (gradient U 0)]
    dsimp [θ, x]; ring
  have hrhs :
      (∑ i : Fin d, tIplaPairTheta (tameCoordGrad μ lam U (tIplaPair θ x)) i * θ i) +
      (∑ i : Fin d, tIplaPairX (tameCoordGrad μ lam U (tIplaPair θ x)) i * x i) =
      ⟪v, tameCoordGrad μ lam U v⟫_ℝ := by
    rw [hv, inner_eq_tIplaPairTheta_add_tIplaPairX]
    simp only [PiLp.inner_apply, Real.inner_apply, mul_comm, θ, x]
  linarith

private def sharpnessCounterPot (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ((v (Sum.inl 0) - 1000 * v (Sum.inr 0)) ^ 2 +
      v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2) +
    (1 / 4 : ℝ) * (v (Sum.inl 0) ^ 4 + v (Sum.inr 0) ^ 4)

private lemma contDiff_sharpnessCounterPot : ContDiff ℝ 1 sharpnessCounterPot := by
  let pL := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inl 0)
  let pR := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inr 0)
  have hL : ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (Sum.inl 0)) := pL.contDiff
  have hR : ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (Sum.inr 0)) := pR.contDiff
  have hfun : sharpnessCounterPot = fun v ↦
      (1 / 2 : ℝ) * ((v (Sum.inl 0) - 1000 * v (Sum.inr 0)) ^ 2 +
        v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2) +
      (1 / 4 : ℝ) * (v (Sum.inl 0) ^ 4 + v (Sum.inr 0) ^ 4) := funext fun _ ↦ rfl
  rw [hfun]
  exact ((contDiff_const (c := (1 / 2 : ℝ))).mul
      ((((hL.sub ((contDiff_const (c := (1000 : ℝ))).mul hR)).pow 2).add (hL.pow 2)).add
        (hR.pow 2))).add
    ((contDiff_const (c := (1 / 4 : ℝ))).mul ((hL.pow 4).add (hR.pow 4)))

private lemma gradient_sharpnessCounterPot (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    gradient sharpnessCounterPot v = tIplaPair
      (WithLp.toLp 2 fun _ : Fin 1 ↦
        2 * v (Sum.inl 0) - 1000 * v (Sum.inr 0) + v (Sum.inl 0) ^ 3)
      (WithLp.toLp 2 fun _ : Fin 1 ↦
        1000001 * v (Sum.inr 0) - 1000 * v (Sum.inl 0) + v (Sum.inr 0) ^ 3) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  let pL := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inl 0)
  let pR := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) (Sum.inr 0)
  have hpow (p : Fin 1 ⊕ Fin 1) (n : ℕ) :
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w p ^ n)
        (((n : ℝ) * v p ^ (n - 1)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) p)) v := by
    convert (hasDerivAt_pow n (v p)).comp_hasFDerivAt v
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1 ⊕ Fin 1) p).hasFDerivAt (x := v)) using 1
    rfl
  have hlin : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w (Sum.inl 0) - 1000 * w (Sum.inr 0))
      (pL - (1000 : ℝ) • pR) v :=
    (pL.hasFDerivAt (x := v)).sub ((pR.hasFDerivAt (x := v)).const_mul (1000 : ℝ))
  have hlin_sq : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (w (Sum.inl 0) - 1000 * w (Sum.inr 0)) ^ 2)
      ((2 * (v (Sum.inl 0) - 1000 * v (Sum.inr 0))) • (pL - (1000 : ℝ) • pR)) v := by
    convert (hasDerivAt_pow 2 (v (Sum.inl 0) - 1000 * v (Sum.inr 0))).comp_hasFDerivAt v
      hlin using 1
    · rfl
    · simp
  have hfd := ((hlin_sq.add (hpow (Sum.inl 0) 2)).add (hpow (Sum.inr 0) 2)).const_mul
      (1 / 2 : ℝ) |>.add
    (((hpow (Sum.inl 0) 4).add (hpow (Sum.inr 0) 4)).const_mul (1 / 4 : ℝ))
  refine (hfd.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext w
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fintype.sum_sum_type,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, tIplaPair_apply_inl,
    tIplaPair_apply_inr, Real.inner_apply, add_apply, sub_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, pL, pR]
  norm_num; ring

private lemma add_sq_le_two_mul_sq {a b : ℝ} : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma hasPolyLipGrad_sharpnessCounterPot :
    HasPolyLipGrad (3 * 10 ^ 6) 2 sharpnessCounterPot := by
  refine ⟨contDiff_sharpnessCounterPot, by norm_num, by norm_num, fun v v' ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  rw [mul_pow, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    PiLp.sub_apply, gradient_sharpnessCounterPot, tIplaPair_apply_inl, tIplaPair_apply_inr]
  have hnv : ‖v‖ ^ (2 : ℝ) = v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2 := by
    norm_cast; simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  have hnv' : ‖v'‖ ^ (2 : ℝ) = v' (Sum.inl 0) ^ 2 + v' (Sum.inr 0) ^ 2 := by
    norm_cast; simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  rw [hnv, hnv']
  set a := v (Sum.inl 0); set b := v (Sum.inr 0)
  set a' := v' (Sum.inl 0); set b' := v' (Sum.inr 0)
  set S : ℝ := a ^ 2 + b ^ 2 + (a' ^ 2 + b' ^ 2)
  set da2 : ℝ := (a - a') ^ 2; set db2 : ℝ := (b - b') ^ 2
  have hcub (x y : ℝ) (hx : x ^ 2 + y ^ 2 ≤ S) :
      (x ^ 3 - y ^ 3) ^ 2 ≤ (9 / 4 : ℝ) * S ^ 2 * (x - y) ^ 2 := by
    have hnonneg : 0 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]
    have hupp : x ^ 2 + x * y + y ^ 2 ≤ (3 / 2 : ℝ) * S := by
      have hxy : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
      linarith
    rw [show x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) by ring, mul_pow,
      mul_comm ((x - y) ^ 2)]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hnonneg hupp 2).trans_eq (by ring)) (sq_nonneg _)
  have hc1 : (a ^ 3 - a' ^ 3) ^ 2 ≤ (9 / 4 : ℝ) * S ^ 2 * da2 :=
    hcub a a' (by dsimp [S]; linarith [sq_nonneg b, sq_nonneg b'])
  have hc2 : (b ^ 3 - b' ^ 3) ^ 2 ≤ (9 / 4 : ℝ) * S ^ 2 * db2 :=
    hcub b b' (by dsimp [S]; linarith [sq_nonneg a, sq_nonneg a'])
  have hlin1 : (2 * (a - a') - 1000 * (b - b')) ^ 2 ≤ 8 * da2 + 2 * 10 ^ 6 * db2 := by
    have h := add_sq_le_two_mul_sq (a := 2 * (a - a')) (b := -(1000 * (b - b')))
    have heq : (2 * (a - a') - 1000 * (b - b')) ^ 2 =
        (2 * (a - a') + -(1000 * (b - b'))) ^ 2 := by ring
    rw [heq]; linarith [show 2 * (2 * (a - a')) ^ 2 + 2 * (-(1000 * (b - b'))) ^ 2 =
      8 * da2 + 2 * 10 ^ 6 * db2 by dsimp [da2, db2]; ring]
  have hlin2 : (1000001 * (b - b') - 1000 * (a - a')) ^ 2 ≤
      2 * 1000001 ^ 2 * db2 + 2 * 10 ^ 6 * da2 := by
    have h := add_sq_le_two_mul_sq (a := 1000001 * (b - b')) (b := -(1000 * (a - a')))
    have heq : (1000001 * (b - b') - 1000 * (a - a')) ^ 2 =
        (1000001 * (b - b') + -(1000 * (a - a'))) ^ 2 := by ring
    rw [heq]; linarith [show 2 * (1000001 * (b - b')) ^ 2 + 2 * (-(1000 * (a - a'))) ^ 2 =
      2 * 1000001 ^ 2 * db2 + 2 * 10 ^ 6 * da2 by dsimp [da2, db2]; ring]
  have hsp1 : (2 * a - 1000 * b + a ^ 3 - (2 * a' - 1000 * b' + a' ^ 3)) ^ 2 ≤
      2 * (2 * (a - a') - 1000 * (b - b')) ^ 2 + 2 * (a ^ 3 - a' ^ 3) ^ 2 := by
    rw [show 2 * a - 1000 * b + a ^ 3 - (2 * a' - 1000 * b' + a' ^ 3) =
      (2 * (a - a') - 1000 * (b - b')) + (a ^ 3 - a' ^ 3) by ring]
    exact add_sq_le_two_mul_sq
  have hsp2 : (1000001 * b - 1000 * a + b ^ 3 - (1000001 * b' - 1000 * a' + b' ^ 3)) ^ 2 ≤
      2 * (1000001 * (b - b') - 1000 * (a - a')) ^ 2 + 2 * (b ^ 3 - b' ^ 3) ^ 2 := by
    rw [show 1000001 * b - 1000 * a + b ^ 3 - (1000001 * b' - 1000 * a' + b' ^ 3) =
      (1000001 * (b - b') - 1000 * (a - a')) + (b ^ 3 - b' ^ 3) by ring]
    exact add_sq_le_two_mul_sq
  have hS_nn : 0 ≤ S := by positivity
  have hS_sq : S ^ 2 ≤ (1 + S) ^ 2 := pow_le_pow_left₀ hS_nn (by linarith) 2
  have h1S : (1 : ℝ) ≤ (1 + S) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (le_add_of_nonneg_right hS_nn) 2
  have hda_nn : 0 ≤ da2 := sq_nonneg _
  have hdb_nn : 0 ≤ db2 := sq_nonneg _
  have hcub_sum : 2 * (a ^ 3 - a' ^ 3) ^ 2 + 2 * (b ^ 3 - b' ^ 3) ^ 2 ≤
      5 * (1 + S) ^ 2 * (da2 + db2) := by
    have hstep1 : 2 * (a ^ 3 - a' ^ 3) ^ 2 + 2 * (b ^ 3 - b' ^ 3) ^ 2 ≤
        (9 / 2 : ℝ) * S ^ 2 * (da2 + db2) := by linarith
    have hstep2 : (9 / 2 : ℝ) * S ^ 2 * (da2 + db2) ≤ 5 * (1 + S) ^ 2 * (da2 + db2) :=
      mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hda_nn hdb_nn)
    exact hstep1.trans hstep2
  have hlin_sum : 2 * (2 * (a - a') - 1000 * (b - b')) ^ 2 +
      2 * (1000001 * (b - b') - 1000 * (a - a')) ^ 2 ≤ 5 * 10 ^ 12 * (da2 + db2) := by
    have hc_a : (16 : ℝ) + 4 * 10 ^ 6 ≤ 5 * 10 ^ 12 := by norm_num
    have hc_b : (4 : ℝ) * 10 ^ 6 + 4 * 1000001 ^ 2 ≤ 5 * 10 ^ 12 := by norm_num
    calc 2 * (2 * (a - a') - 1000 * (b - b')) ^ 2 +
          2 * (1000001 * (b - b') - 1000 * (a - a')) ^ 2
        ≤ 2 * (8 * da2 + 2 * 10 ^ 6 * db2) +
            2 * (2 * 1000001 ^ 2 * db2 + 2 * 10 ^ 6 * da2) :=
          add_le_add (mul_le_mul_of_nonneg_left hlin1 zero_le_two)
            (mul_le_mul_of_nonneg_left hlin2 zero_le_two)
      _ = (16 + 4 * 10 ^ 6) * da2 + (4 * 10 ^ 6 + 4 * 1000001 ^ 2) * db2 := by ring
      _ ≤ 5 * 10 ^ 12 * da2 + 5 * 10 ^ 12 * db2 :=
          add_le_add (mul_le_mul_of_nonneg_right hc_a hda_nn)
            (mul_le_mul_of_nonneg_right hc_b hdb_nn)
      _ = 5 * 10 ^ 12 * (da2 + db2) := by ring
  have hcomb : (5 * 10 ^ 12 + 5 * (1 + S) ^ 2) * (da2 + db2) ≤
      (3 * 10 ^ 6 : ℝ) ^ 2 * (1 + S) ^ 2 * (da2 + db2) := by
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hda_nn hdb_nn)
    have h5e12 : (5 * 10 ^ 12 : ℝ) ≤ 5 * 10 ^ 12 * (1 + S) ^ 2 :=
      le_mul_of_one_le_right (by norm_num) h1S
    have hcoef : (5 * 10 ^ 12 + 5 : ℝ) ≤ (3 * 10 ^ 6 : ℝ) ^ 2 := by norm_num
    calc (5 * 10 ^ 12 : ℝ) + 5 * (1 + S) ^ 2
        ≤ 5 * 10 ^ 12 * (1 + S) ^ 2 + 5 * (1 + S) ^ 2 := add_le_add h5e12 le_rfl
      _ = (5 * 10 ^ 12 + 5) * (1 + S) ^ 2 := by ring
      _ ≤ (3 * 10 ^ 6 : ℝ) ^ 2 * (1 + S) ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  calc (2 * a - 1000 * b + a ^ 3 - (2 * a' - 1000 * b' + a' ^ 3)) ^ 2 +
        (1000001 * b - 1000 * a + b ^ 3 - (1000001 * b' - 1000 * a' + b' ^ 3)) ^ 2
      ≤ (2 * (2 * (a - a') - 1000 * (b - b')) ^ 2 + 2 * (a ^ 3 - a' ^ 3) ^ 2) +
          (2 * (1000001 * (b - b') - 1000 * (a - a')) ^ 2 + 2 * (b ^ 3 - b' ^ 3) ^ 2) :=
        add_le_add hsp1 hsp2
    _ = (2 * (2 * (a - a') - 1000 * (b - b')) ^ 2 +
            2 * (1000001 * (b - b') - 1000 * (a - a')) ^ 2) +
          (2 * (a ^ 3 - a' ^ 3) ^ 2 + 2 * (b ^ 3 - b' ^ 3) ^ 2) := by ring
    _ ≤ 5 * 10 ^ 12 * (da2 + db2) + 5 * (1 + S) ^ 2 * (da2 + db2) :=
        add_le_add hlin_sum hcub_sum
    _ = (5 * 10 ^ 12 + 5 * (1 + S) ^ 2) * (da2 + db2) := by ring
    _ ≤ (3 * 10 ^ 6 : ℝ) ^ 2 * (1 + S) ^ 2 * (da2 + db2) := hcomb
    _ = (3 * 10 ^ 6 : ℝ) ^ 2 * (1 + (a ^ 2 + b ^ 2) + (a' ^ 2 + b' ^ 2)) ^ 2 *
          (da2 + db2) := by dsimp [S]; ring

/-- Sharpness counterexample showing that strong convexity (`HasStrongConvexGrad 1 U`) together
with polynomial Lipschitz gradient (`HasPolyLipGrad L 2 U`) does not imply Property 3 for
`tameCoordGrad` without coordinate-wise dissipativity (A3). -/
theorem not_inner_tameCoordGrad_ge_of_strongConvex_only :
    ∃ (U : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ) (L : ℝ),
      HasPolyLipGrad L 2 U ∧ HasStrongConvexGrad 1 U ∧ gradient U 0 = 0 ∧
        tIplaDissipConst 1 U = 0 ∧ ∃ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
          ⟪v, tameCoordGrad 1 1 U v⟫_ℝ < (1 / 2 : ℝ) * ‖v‖ ^ 2 - tIplaDissipConst 1 U := by
  have hsc : HasStrongConvexGrad 1 sharpnessCounterPot := by
    refine ⟨contDiff_sharpnessCounterPot, one_pos, fun v v' ↦ ?_⟩
    rw [one_mul, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      PiLp.sub_apply, gradient_sharpnessCounterPot, tIplaPair_apply_inl, tIplaPair_apply_inr,
      Real.inner_apply]
    nlinarith [sq_nonneg ((v (Sum.inl 0) - v' (Sum.inl 0)) -
        1000 * (v (Sum.inr 0) - v' (Sum.inr 0))),
      sq_nonneg (v (Sum.inl 0) + v' (Sum.inl 0) / 2), sq_nonneg (v' (Sum.inl 0)),
      sq_nonneg (v (Sum.inr 0) + v' (Sum.inr 0) / 2), sq_nonneg (v' (Sum.inr 0)),
      sq_nonneg (v (Sum.inl 0) - v' (Sum.inl 0)), sq_nonneg (v (Sum.inr 0) - v' (Sum.inr 0))]
  have hg0 : gradient sharpnessCounterPot 0 = 0 := by
    ext p; rcases p with i | i <;> fin_cases i <;> simp [gradient_sharpnessCounterPot]
  have hb0 : tIplaDissipConst 1 sharpnessCounterPot = 0 := by simp [tIplaDissipConst_def, hg0]
  let v₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    tIplaPair (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) (WithLp.toLp 2 fun _ ↦ (1 / 10 : ℝ))
  have hv₀_norm : ‖v₀‖ ^ 2 = 101 / 100 := by
    simp [v₀, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; norm_num
  have hgrad_v₀ : gradient sharpnessCounterPot v₀ =
      tIplaPair (WithLp.toLp 2 fun _ ↦ (-97 : ℝ))
        (WithLp.toLp 2 fun _ ↦ (99000101 / 1000 : ℝ)) := by
    rw [gradient_sharpnessCounterPot]; congr 1 <;> ext i <;> fin_cases i <;> simp [v₀] <;> norm_num
  have htame_v₀_inl : tameCoordGrad 1 1 sharpnessCounterPot v₀ (Sum.inl 0) = 1 / 99 := by
    rw [tameCoordGrad_apply, hgrad_v₀]; simp [v₀]; norm_num
  have htame_v₀_inr :
      tameCoordGrad 1 1 sharpnessCounterPot v₀ (Sum.inr 0) = 99000001 / 99001001 + 1 / 10 := by
    rw [tameCoordGrad_apply, hgrad_v₀]; simp [v₀]; norm_num
  have hlt : ⟪v₀, tameCoordGrad 1 1 sharpnessCounterPot v₀⟫_ℝ <
      (1 / 2 : ℝ) * ‖v₀‖ ^ 2 - tIplaDissipConst 1 sharpnessCounterPot := by
    rw [hb0, sub_zero, hv₀_norm, PiLp.inner_apply]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.inner_apply]
    rw [htame_v₀_inl, htame_v₀_inr]
    have hvL : v₀ (Sum.inl 0) = 1 := rfl
    have hvR : v₀ (Sum.inr 0) = 1 / 10 := rfl
    rw [hvL, hvR]
    norm_num
  exact ⟨sharpnessCounterPot, 3 * 10 ^ 6, hasPolyLipGrad_sharpnessCounterPot, hsc, hg0, hb0, v₀,
    hlt⟩

end Property3

end Papers.arxiv_2403_19587

end
end
