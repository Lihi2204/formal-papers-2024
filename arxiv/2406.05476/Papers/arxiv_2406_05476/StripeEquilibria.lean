module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabin Poudel, Yasemin Sengul, L. Angela
   Mihai, "Deformation localisation in stretched liquid crystal elastomers", arXiv:2406.05476
   (v2), https://arxiv.org/abs/2406.05476v2, DOI: https://doi.org/10.1007/s42558-024-00063-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05476.StripeStability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Striped Equilibrium Branches, Rank-One Compatibility, and Optimal Stripe Width

Closed-form striped equilibrium solutions `(±ε₀, ±θ₀)`, strict energy minimization relative to
both uniform states, rank-one geometric compatibility `rank(F₊ - F₋) = 1`, and Frank-augmented
optimal stripe width scaling laws following Section 3 and Section 3.1 of
Poudel, Şengül, and Mihai (`arXiv:2406.05476v2`).

## Main declarations

- `Papers.arxiv_2406_05476.stripeShearEq`,
  `Papers.arxiv_2406_05476.stripeAngleEq`,
  `Papers.arxiv_2406_05476.stripeShearEq_pos`,
  `Papers.arxiv_2406_05476.stripeAngleEq_bounds`,
  `Papers.arxiv_2406_05476.stripeEnergyDerivEps_eq_zero`,
  `Papers.arxiv_2406_05476.stripeEnergyDerivTheta_eq_formula`,
  `Papers.arxiv_2406_05476.stripeEnergyDerivEps_neg_eq_zero`,
  `Papers.arxiv_2406_05476.stripeEnergyDerivTheta_eq_counterexample`,
  `Papers.arxiv_2406_05476.stripeStrainEnergy_eq_drop`,
  `Papers.arxiv_2406_05476.stripeStrainEnergy_eq_lt_uniform`.
- `Papers.arxiv_2406_05476.stripeDeformationGrad_sub_neg`,
  `Papers.arxiv_2406_05476.stripeDeformationGrad_sub_neg_rank`.
- `Papers.arxiv_2406_05476.stripeEndEnergy`,
  `Papers.arxiv_2406_05476.stripeInterfaceEnergy`,
  `Papers.arxiv_2406_05476.stripeTotalEnergy`,
  `Papers.arxiv_2406_05476.optimalStripeWidth`,
  `Papers.arxiv_2406_05476.optimalStripeWidth_pos`,
  `Papers.arxiv_2406_05476.hasDerivAt_stripeTotalEnergy`,
  `Papers.arxiv_2406_05476.hasDerivAt_deriv_stripeTotalEnergy`,
  `Papers.arxiv_2406_05476.deriv_stripeTotalEnergy_optimalStripeWidth`,
  `Papers.arxiv_2406_05476.stripeTotalEnergy_optimalStripeWidth_lt`,
  `Papers.arxiv_2406_05476.optimalStripeWidth_unit_shear`,
  `Papers.arxiv_2406_05476.optimalStripeWidth_four_mul_length`,
  `Papers.arxiv_2406_05476.optimalStripeWidth_hundred_mul_frank`,
  `Papers.arxiv_2406_05476.optimalStripeWidth_thousand_mul_frank`,
  `Papers.arxiv_2406_05476.optimalStripeWidth_thousand_mul_frank_sqrt`.

## Source correspondence

- `LCE-localisation-2024.tex` (`arXiv:2406.05476v2`), Section 3
  (equations (32)–(33), line 328), Section 3.1 (equations (35)–(39)), and Section 4 (line 423).

## Formalization Notes

- Section 3, equations (19b) and (32)–(33) (lines 273–277, 322–326): the closed-form branch
  `(±ε₀, ±θ₀)` satisfies `∂w / ∂ε = 0` (`stripeEnergyDerivEps_eq_zero`) and strictly lowers the
  strain energy relative to `(0, 0)` and `(0, π / 2)` (`stripeStrainEnergy_eq_lt_uniform`), but
  does not satisfy `∂w / ∂θ = 0` identically (`stripeEnergyDerivTheta_eq_formula` and
  counterexample `stripeEnergyDerivTheta_eq_counterexample` at `η = 0`, `μ₂ = 1`, `a = 4`, `λ = 2`).
-/

public section

namespace Papers.arxiv_2406_05476

open Matrix
open scoped Topology

/-! ### 1. Closed-Form Equilibrium `(±ε₀, ±θ₀)` and Stationarity -/

/-- Positive equilibrium shear parameter `ε₀` in the striped phase (eq. (32)). -/
noncomputable def stripeShearEq (η a lam : ℝ) : ℝ :=
  Real.sqrt ((lam ^ 3 * (η + a) - a * (η + 1)) * (a * (η + a) - lam ^ 3 * (η + 1))) /
    (a * lam ^ (1 / 2 : ℝ) * (2 * η + a + 1))

theorem stripeShearEq_def (η a lam : ℝ) :
    stripeShearEq η a lam =
      Real.sqrt ((lam ^ 3 * (η + a) - a * (η + 1)) * (a * (η + a) - lam ^ 3 * (η + 1))) /
        (a * lam ^ (1 / 2 : ℝ) * (2 * η + a + 1)) := by
  simp [stripeShearEq]

/-- Positive equilibrium director rotation angle `θ₀` in the striped phase (eq. (33)). -/
noncomputable def stripeAngleEq (η a lam : ℝ) : ℝ :=
  Real.arctan (Real.sqrt ((lam ^ 3 * (η + a) - a * (η + 1)) /
    (a * (η + a) - lam ^ 3 * (η + 1))))

theorem stripeAngleEq_def (η a lam : ℝ) :
    stripeAngleEq η a lam =
      Real.arctan (Real.sqrt ((lam ^ 3 * (η + a) - a * (η + 1)) /
        (a * (η + a) - lam ^ 3 * (η + 1)))) := by
  simp [stripeAngleEq]

/-- Positivity of the equilibrium shear parameter `ε₀` inside the instability interval. -/
theorem stripeShearEq_pos {η a lam : ℝ} (ha : 1 < a) (hη : 0 ≤ η)
    (hlo : a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam)
    (hhi : lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ)) :
    0 < stripeShearEq η a lam := by
  obtain ⟨hlam, h1, h2⟩ := stripeBand_cubic_bounds ha hη hlo hhi
  rw [stripeShearEq_def]
  apply div_pos
  · exact Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2))
  · positivity

/-- Strict bounds `0 < θ₀ < π / 2` on the equilibrium director angle inside the instability
interval. -/
theorem stripeAngleEq_bounds {η a lam : ℝ} (ha : 1 < a) (hη : 0 ≤ η)
    (hlo : a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam)
    (hhi : lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ)) :
    0 < stripeAngleEq η a lam ∧ stripeAngleEq η a lam < Real.pi / 2 := by
  obtain ⟨_, h1, h2⟩ := stripeBand_cubic_bounds ha hη hlo hhi
  rw [stripeAngleEq_def]
  refine ⟨Real.arctan_pos.mpr ?_, Real.arctan_lt_pi_div_two _⟩
  exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr h1) (sub_pos.mpr h2))

private lemma stripeAngleEq_trig {η a lam : ℝ} (ha : 1 < a) (hη : 0 ≤ η)
    (hlo : a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam)
    (hhi : lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ)) :
    let P := lam ^ 3 * (η + a) - a * (η + 1)
    let Q := a * (η + a) - lam ^ 3 * (η + 1)
    let D := (a - 1) * (lam ^ 3 + a)
    Real.sin (stripeAngleEq η a lam) ^ 2 = P / D ∧
      Real.cos (stripeAngleEq η a lam) ^ 2 = Q / D ∧
      Real.sin (stripeAngleEq η a lam) * Real.cos (stripeAngleEq η a lam) =
        Real.sqrt (P * Q) / D := by
  intro P Q D
  obtain ⟨_, h1, h2⟩ := stripeBand_cubic_bounds ha hη hlo hhi
  have hP : 0 < P := sub_pos.mpr h1
  have hQ : 0 < Q := sub_pos.mpr h2
  have hPQ_sum : P + Q = D := by
    dsimp only [P, Q, D]
    ring
  have hD : 0 < D := hPQ_sum ▸ add_pos hP hQ
  set t := Real.sqrt (P / Q)
  have ht_sq : t ^ 2 = P / Q := Real.sq_sqrt (div_nonneg hP.le hQ.le)
  have h1t : 1 + t ^ 2 = D / Q := by
    rw [ht_sq, ← hPQ_sum]
    field_simp
    ring
  have hsin : Real.sin (stripeAngleEq η a lam) = t / Real.sqrt (1 + t ^ 2) := by
    rw [stripeAngleEq_def, Real.sin_arctan]
  have hcos : Real.cos (stripeAngleEq η a lam) = 1 / Real.sqrt (1 + t ^ 2) := by
    rw [stripeAngleEq_def, Real.cos_arctan]
  have hsqrt_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [hsin, div_pow, hsqrt_sq, h1t, ht_sq]
    field_simp
  · rw [hcos, div_pow, one_pow, hsqrt_sq, h1t]
    field_simp
  · rw [hsin, hcos, div_mul_div_comm, mul_one, ← sq, hsqrt_sq, h1t]
    have hsqrt_div : t = Real.sqrt P / Real.sqrt Q := Real.sqrt_div hP.le Q
    rw [hsqrt_div, div_div]
    field_simp [(Real.sqrt_pos.mpr hQ).ne', hD.ne']
    calc
      Real.sqrt P * Q = Real.sqrt P * (Real.sqrt Q * Real.sqrt Q) := by
        rw [Real.mul_self_sqrt hQ.le]
      _ = Real.sqrt Q * (Real.sqrt Q * Real.sqrt P) := by ring
      _ = Real.sqrt Q * Real.sqrt (Q * P) := by rw [← Real.sqrt_mul hQ.le P]

private lemma stripe_eq_setup {η a lam : ℝ} (ha : 1 < a) (hη : 0 ≤ η)
    (hlo : a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam)
    (hhi : lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ)) :
    let P := lam ^ 3 * (η + a) - a * (η + 1)
    let Q := a * (η + a) - lam ^ 3 * (η + 1)
    let D := (a - 1) * (lam ^ 3 + a)
    let M := a * lam ^ (1 / 2 : ℝ) * (2 * η + a + 1)
    let R := Real.sqrt (P * Q)
    0 < lam ∧ 0 < P ∧ 0 < Q ∧ D ≠ 0 ∧ M ≠ 0 ∧ lam ^ (1 / 2 : ℝ) ≠ 0 ∧
      R ^ 2 = P * Q ∧ lam ^ (-1 / 2 : ℝ) = (lam ^ (1 / 2 : ℝ))⁻¹ ∧
      (a ^ (1 / 2 : ℝ)) ^ 2 = a ∧ (lam ^ (1 / 2 : ℝ)) ^ 2 = lam := by
  intro P Q D M R
  obtain ⟨hlam, h1, h2⟩ := stripeBand_cubic_bounds ha hη hlo hhi
  have ha0 : 0 < a := by linarith
  have hP : 0 < P := sub_pos.mpr h1
  have hQ : 0 < Q := sub_pos.mpr h2
  have hD : 0 < D := by dsimp only [D]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hlam_inv : lam ^ (-1 / 2 : ℝ) = (lam ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hlam.le]
    norm_num
  exact ⟨hlam, hP, hQ, hD.ne', hM.ne', (Real.rpow_pos_of_pos hlam _).ne',
    Real.sq_sqrt (mul_pos hP hQ).le, hlam_inv, rpow_half_sq ha0, rpow_half_sq hlam⟩

/-- The positive striped branch `(ε₀, θ₀)` solves `∂w / ∂ε = 0` (eq. (19a)). -/
theorem stripeEnergyDerivEps_eq_zero {μ₁ μ₂ η a lam : ℝ} (ha : 1 < a) (hη : 0 ≤ η)
    (hμ₁ : μ₁ = η * μ₂)
    (hlo : a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam)
    (hhi : lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ)) :
    stripeEnergyDerivEps μ₁ μ₂ a lam (stripeShearEq η a lam) (stripeAngleEq η a lam) = 0 := by
  obtain ⟨_, _, _, hD0, hM0, hu0, hR_sq, hlam_inv, hs_sq, hu_sq⟩ :=
    stripe_eq_setup ha hη hlo hhi
  obtain ⟨hsin2, hcos2, hsincos⟩ := stripeAngleEq_trig ha hη hlo hhi
  set s := a ^ (1 / 2 : ℝ)
  set u := lam ^ (1 / 2 : ℝ)
  set P := lam ^ 3 * (η + a) - a * (η + 1)
  set Q := a * (η + a) - lam ^ 3 * (η + 1)
  set D := (a - 1) * (lam ^ 3 + a)
  set M := a * u * (2 * η + a + 1)
  set R := Real.sqrt (P * Q)
  rw [stripeEnergyDerivEps_def, hμ₁, stripeShearEq_def]
  change η * μ₂ * (R / M) + μ₂ * _ = 0
  simp only [mul_assoc]
  rw [hsin2, hcos2, hsincos, hlam_inv]
  field_simp
  dsimp only [M, D]
  have hR_unfold :
      Real.sqrt ((lam ^ 3 * (η + a) - a * (η + 1)) * (a * (η + a) - lam ^ 3 * (η + 1))) = R := rfl
  have hs_def : a ^ (1 / 2 : ℝ) = s := rfl
  have hu_def : lam ^ (1 / 2 : ℝ) = u := rfl
  have hP_def : P = lam ^ 3 * (η + a) - a * (η + 1) := rfl
  have hQ_def : Q = a * (η + a) - lam ^ 3 * (η + 1) := rfl
  have hRuR : R * u * R = u * (P * Q) := by
    calc
      R * u * R = u * R ^ 2 := by ring
      _ = u * (P * Q) := by rw [hR_sq]
  rw [hR_unfold, hs_def, hu_def]
  clear_value s u P Q D M R
  rw [hRuR, hP_def, hQ_def, ← hs_sq, ← hu_sq]
  ring

/-- Exact closed-form evaluation of `∂w / ∂θ` along the branch `(ε₀, θ₀)` inside the
instability interval:
`∂w / ∂θ (ε₀, θ₀) = μ₂ (a - 1) (√(P Q) / D) ((λ⁻¹ - a⁻¹ λ²) + λ^(-1/2) (P - Q) / M - P Q / M²)`. -/
theorem stripeEnergyDerivTheta_eq_formula {μ₂ η a lam : ℝ} (ha : 1 < a) (hη : 0 ≤ η)
    (hlo : a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam)
    (hhi : lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ)) :
    let P := lam ^ 3 * (η + a) - a * (η + 1)
    let Q := a * (η + a) - lam ^ 3 * (η + 1)
    let D := (a - 1) * (lam ^ 3 + a)
    let M := a * lam ^ (1 / 2 : ℝ) * (2 * η + a + 1)
    stripeEnergyDerivTheta μ₂ a lam (stripeShearEq η a lam) (stripeAngleEq η a lam) =
      μ₂ * (a - 1) * (Real.sqrt (P * Q) / D) *
        ((lam⁻¹ - a⁻¹ * lam ^ 2) + lam ^ (-1 / 2 : ℝ) * (P - Q) / M - (P * Q) / M ^ 2) := by
  intro P Q D M
  obtain ⟨hlam, _, _, hD0, hM0, hu0, hR_sq, hlam_inv, hs_sq, hu_sq⟩ :=
    stripe_eq_setup ha hη hlo hhi
  obtain ⟨hsin2, hcos2, hsincos⟩ := stripeAngleEq_trig ha hη hlo hhi
  have ha0 : 0 < a := by linarith
  have ha_ne : a ≠ 0 := ha0.ne'
  set s := a ^ (1 / 2 : ℝ)
  set u := lam ^ (1 / 2 : ℝ)
  set R := Real.sqrt (P * Q)
  set S := Real.sin (stripeAngleEq η a lam)
  set C := Real.cos (stripeAngleEq η a lam)
  have hu_inv_sq : u⁻¹ ^ 2 = lam⁻¹ := by
    rw [inv_pow, hu_sq]
  have hsc1 : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hsc_diff : S ^ 2 - C ^ 2 = (P - Q) / D := by
    rw [hsin2, hcos2]; ring
  have hRM_sq : (R / M) ^ 2 = P * Q / M ^ 2 := by
    rw [div_pow, hR_sq]
  rw [stripeEnergyDerivTheta_def, stripeShearEq_def]
  change μ₂ * ((s - 1) * (2 * lam ^ (-1 / 2 : ℝ) * S * C + (R / M) * (S ^ 2 - C ^ 2)) *
      (lam ^ (-1 / 2 : ℝ) * (s * S ^ 2 + C ^ 2) + (R / M) * (1 - s) * S * C) +
    (s - 1) * (lam ^ (-1 / 2 : ℝ) * (S ^ 2 - C ^ 2) - 2 * (R / M) * S * C) *
      (lam ^ (-1 / 2 : ℝ) * (1 - s) * S * C + (R / M) * (S ^ 2 + s * C ^ 2)) +
    lam ^ 2 * (a⁻¹ - 1) * S * C) =
    μ₂ * (a - 1) * (R / D) *
      ((lam⁻¹ - a⁻¹ * lam ^ 2) + lam ^ (-1 / 2 : ℝ) * (P - Q) / M - (P * Q) / M ^ 2)
  rw [hlam_inv]
  have hsplit :
      (s - 1) * (2 * u⁻¹ * S * C + (R / M) * (S ^ 2 - C ^ 2)) *
          (u⁻¹ * (s * S ^ 2 + C ^ 2) + (R / M) * (1 - s) * S * C) +
        (s - 1) * (u⁻¹ * (S ^ 2 - C ^ 2) - 2 * (R / M) * S * C) *
          (u⁻¹ * (1 - s) * S * C + (R / M) * (S ^ 2 + s * C ^ 2)) =
      u⁻¹ ^ 2 * (s ^ 2 - 1) * (S * C) * (S ^ 2 + C ^ 2) +
        (R / M) * u⁻¹ * (s ^ 2 - 1) * (S ^ 2 - C ^ 2) * (S ^ 2 + C ^ 2) -
        (R / M) ^ 2 * (s ^ 2 - 1) * (S * C) * (S ^ 2 + C ^ 2) := by
    ring
  have hsincos' : S * C = R / D := by dsimp only [S, C, D]; exact hsincos
  clear_value S C
  rw [hsplit, hsc1, mul_one, hs_sq, hu_inv_sq, hsc_diff, hRM_sq]
  simp only [mul_assoc, hsincos']
  have hlast : lam ^ 2 * (a⁻¹ - 1) * (R / D) = (a - 1) * (R / D) * (-a⁻¹ * lam ^ 2) := by
    field_simp [ha_ne]
    ring
  clear_value D
  calc
    _ = μ₂ * ((a - 1) * (R / D) * (lam⁻¹ + u⁻¹ * (P - Q) / M - P * Q / M ^ 2) +
          lam ^ 2 * (a⁻¹ - 1) * (R / D)) := by ring
    _ = μ₂ * ((a - 1) * (R / D) * (lam⁻¹ + u⁻¹ * (P - Q) / M - P * Q / M ^ 2) +
          (a - 1) * (R / D) * (-a⁻¹ * lam ^ 2)) := by rw [hlast]
    _ = _ := by ring

/-- Odd reflection symmetry `∂w/∂ε(-ε, -θ) = -∂w/∂ε(ε, θ)`. -/
theorem stripeEnergyDerivEps_neg (μ₁ μ₂ a lam ε θ : ℝ) :
    stripeEnergyDerivEps μ₁ μ₂ a lam (-ε) (-θ) = -stripeEnergyDerivEps μ₁ μ₂ a lam ε θ := by
  simp only [stripeEnergyDerivEps_def, Real.sin_neg, Real.cos_neg]
  ring

/-- Odd reflection symmetry `∂w/∂θ(-ε, -θ) = -∂w/∂θ(ε, θ)`. -/
theorem stripeEnergyDerivTheta_neg (μ₂ a lam ε θ : ℝ) :
    stripeEnergyDerivTheta μ₂ a lam (-ε) (-θ) = -stripeEnergyDerivTheta μ₂ a lam ε θ := by
  simp only [stripeEnergyDerivTheta_def, Real.sin_neg, Real.cos_neg]
  ring

/-- Even reflection symmetry `w(λ, -ε, -θ) = w(λ, ε, θ)`. -/
theorem stripeStrainEnergy_neg (μ₁ μ₂ a lam ε θ : ℝ) :
    stripeStrainEnergy μ₁ μ₂ a lam (-ε) (-θ) = stripeStrainEnergy μ₁ μ₂ a lam ε θ := by
  simp only [stripeStrainEnergy_def, Real.sin_neg, Real.cos_neg]
  ring

/-- The negative striped branch `(-ε₀, -θ₀)` also solves `∂w / ∂ε = 0` (eq. (19a)). -/
theorem stripeEnergyDerivEps_neg_eq_zero {μ₁ μ₂ η a lam : ℝ} (ha : 1 < a) (hη : 0 ≤ η)
    (hμ₁ : μ₁ = η * μ₂)
    (hlo : a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam)
    (hhi : lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ)) :
    stripeEnergyDerivEps μ₁ μ₂ a lam (-stripeShearEq η a lam) (-stripeAngleEq η a lam) = 0 := by
  rw [stripeEnergyDerivEps_neg, stripeEnergyDerivEps_eq_zero ha hη hμ₁ hlo hhi, neg_zero]

/-- Counterexample showing that the closed-form branch `(ε₀, θ₀)` of eqs. (32)–(33) does not
satisfy `∂w / ∂θ = 0` (eq. (19b)) identically: at `η = 0`, `μ₂ = 1`, `a = 4`, `λ = 2` (which
lies strictly inside the instability interval `(1, 4^(2/3))`), `∂w / ∂θ (ε₀, θ₀) < 0`. -/
theorem stripeEnergyDerivTheta_eq_counterexample :
    (1 : ℝ) < 4 ∧ (0 : ℝ) ≤ 0 ∧
      (4 : ℝ) ^ (1 / 3 : ℝ) * ((0 + 1) / (0 + 4)) ^ (1 / 3 : ℝ) < 2 ∧
      (2 : ℝ) < (4 : ℝ) ^ (1 / 3 : ℝ) * ((0 + 4) / (0 + 1)) ^ (1 / 3 : ℝ) ∧
      stripeEnergyDerivTheta 1 4 2 (stripeShearEq 0 4 2) (stripeAngleEq 0 4 2) < 0 := by
  have ha : (1 : ℝ) < 4 := by norm_num
  have hη : (0 : ℝ) ≤ 0 := le_rfl
  have h4 : ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hlo : (4 : ℝ) ^ (1 / 3 : ℝ) * ((0 + 1) / (0 + 4)) ^ (1 / 3 : ℝ) < 2 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    have h14 : (((0 + 1) / (0 + 4) : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 1 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [mul_pow, h4, h14]
    norm_num
  have hhi : (2 : ℝ) < (4 : ℝ) ^ (1 / 3 : ℝ) * ((0 + 4) / (0 + 1)) ^ (1 / 3 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    have h41 : (((0 + 4) / (0 + 1) : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [mul_pow, h4, h41]
    norm_num
  refine ⟨ha, hη, hlo, hhi, ?_⟩
  rw [stripeEnergyDerivTheta_eq_formula ha hη hlo hhi]
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hu_sq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := rpow_half_sq h2_pos
  have hM2 : (4 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 * 0 + 4 + 1)) ^ 2 = 800 := by
    calc
      (4 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 * 0 + 4 + 1)) ^ 2 =
          400 * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by ring
      _ = 400 * 2 := by rw [hu_sq]
      _ = 800 := by norm_num
  have hterm2 : (2 : ℝ) ^ (-1 / 2 : ℝ) *
      ((2 ^ 3 * (0 + 4) - 4 * (0 + 1)) - (4 * (0 + 4) - 2 ^ 3 * (0 + 1))) /
      (4 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 * 0 + 4 + 1)) = 1 / 2 := by
    have hinv : (2 : ℝ) ^ (-1 / 2 : ℝ) = ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg h2_pos.le]; norm_num
    have hu0 : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h2_pos _).ne'
    rw [hinv]
    field_simp
    rw [hu_sq]
    norm_num
  have h_num : (2 : ℝ) ^ 3 * (0 + 4) - 4 * (0 + 1) = 28 := by norm_num
  have h_num2 : (4 : ℝ) * (0 + 4) - (2 : ℝ) ^ 3 * (0 + 1) = 8 := by norm_num
  have h_den : ((4 : ℝ) - 1) * ((2 : ℝ) ^ 3 + 4) = 36 := by norm_num
  rw [hM2, hterm2, h_num, h_num2, h_den]
  have hlin : 1 * ((4 : ℝ) - 1) * (Real.sqrt (28 * 8) / 36) *
      ((2 : ℝ)⁻¹ - (4 : ℝ)⁻¹ * (2 : ℝ) ^ 2 + 1 / 2 - 28 * 8 / 800) =
      -(7 / 300 : ℝ) * Real.sqrt (28 * 8) := by ring
  rw [hlin]
  exact mul_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

/-! ### 2. Strict Energy Minimization and Rank-One Compatibility -/

private lemma stripe_energy_drop_alg (μ₂ η s u : ℝ) (hs : s ≠ 0) (hu : u ≠ 0)
    (hs1 : s ^ 2 - 1 ≠ 0) (hsu : u ^ 6 + s ^ 2 ≠ 0) (hηs : 2 * η + s ^ 2 + 1 ≠ 0) :
    let a := s ^ 2
    let lam := u ^ 2
    let P := lam ^ 3 * (η + a) - a * (η + 1)
    let Q := a * (η + a) - lam ^ 3 * (η + 1)
    let D := (a - 1) * (lam ^ 3 + a)
    let M := a * u * (2 * η + a + 1)
    let W := (η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ + P * Q / M ^ 2 - 3) +
      (μ₂ / 2) * (lam⁻¹ * ((a * P ^ 2 + Q ^ 2 + 2 * s * P * Q) + (1 - s) ^ 2 * P * Q) / D ^ 2 +
        2 * u⁻¹ * ((1 - s) * (P * Q) * (s * P + Q) + (1 - s) * (P * Q) * (P + s * Q)) /
          (M * D ^ 2) +
        (P * Q / M ^ 2) * ((1 - s) ^ 2 * P * Q + (P ^ 2 + a * Q ^ 2 + 2 * s * P * Q)) / D ^ 2 +
        lam ^ 2 * (a⁻¹ * P + Q) / D + lam⁻¹ - 3)
    W - ((η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) + (μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3)) =
      -(μ₂ * P ^ 2 / (2 * lam * a * (2 * η + a + 1) * (lam ^ 3 + a))) ∧
    W - ((η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) +
        (μ₂ / 2) * (lam⁻¹ * a + lam ^ 2 * a⁻¹ + lam⁻¹ - 3)) =
      -(μ₂ * Q ^ 2 / (2 * lam * a * (2 * η + a + 1) * (lam ^ 3 + a))) := by
  intro a lam P Q D M W
  have hlam_a : lam ^ 3 + a ≠ 0 := by
    dsimp only [lam, a]
    convert hsu using 1
    ring
  have hD : D ≠ 0 := mul_ne_zero hs1 hlam_a
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs) hu) hηs
  have ha : a ≠ 0 := pow_ne_zero 2 hs
  have hlam : lam ≠ 0 := pow_ne_zero 2 hu
  have hPQ : P + Q = D := by dsimp only [P, Q, D, lam, a]; ring
  have hN1 : (a * P ^ 2 + Q ^ 2 + 2 * s * P * Q) + (1 - s) ^ 2 * P * Q = (a * P + Q) * D := by
    rw [← hPQ]; dsimp only [a]; ring
  have hN2 : (1 - s) * (P * Q) * (s * P + Q) + (1 - s) * (P * Q) * (P + s * Q) =
      (1 - a) * P * Q * D := by
    rw [← hPQ]; dsimp only [a]; ring
  have hN3 : (1 - s) ^ 2 * P * Q + (P ^ 2 + a * Q ^ 2 + 2 * s * P * Q) = (P + a * Q) * D := by
    rw [← hPQ]; dsimp only [a]; ring
  have hW_simp : W = (η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ + P * Q / M ^ 2 - 3) +
      (μ₂ / 2) * (lam⁻¹ * (a * P + Q) / D + 2 * u⁻¹ * (1 - a) * P * Q / (M * D) +
        P * Q * (P + a * Q) / (M ^ 2 * D) + lam ^ 2 * (a⁻¹ * P + Q) / D + lam⁻¹ - 3) := by
    dsimp only [W]
    rw [hN1, hN2, hN3]
    congr 2
    field_simp
  rw [hW_simp]
  set C := 2 * lam * a ^ 2 * (2 * η + a + 1) ^ 2 * D
  have hC : C ≠ 0 := by
    dsimp only [C]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam) (pow_ne_zero 2 ha))
      (pow_ne_zero 2 (by dsimp only [a]; exact hηs))) hD
  have hM2 : M ^ 2 = a ^ 2 * lam * (2 * η + a + 1) ^ 2 := by dsimp only [M, lam]; ring
  have ht1 : (η * μ₂ / 2) * (P * Q / M ^ 2) * C = η * μ₂ * P * Q * D := by
    rw [show C = 2 * M ^ 2 * D by rw [hM2]; dsimp only [C]; ring]
    field_simp [hM]
  have ht2 : (μ₂ / 2) * (lam⁻¹ * (a * P + Q) / D) * C =
      μ₂ * (a * P + Q) * a ^ 2 * (2 * η + a + 1) ^ 2 := by
    dsimp only [C]; field_simp [hlam, hD]
  have ht3 : (μ₂ / 2) * (2 * u⁻¹ * (1 - a) * P * Q / (M * D)) * C =
      2 * μ₂ * (1 - a) * P * Q * a * (2 * η + a + 1) := by
    rw [show C = 2 * (u * M) * a * (2 * η + a + 1) * D by dsimp only [C, M, lam]; ring]
    field_simp [hu, hM, hD]
  have ht4 : (μ₂ / 2) * (P * Q * (P + a * Q) / (M ^ 2 * D)) * C =
      μ₂ * P * Q * (P + a * Q) := by
    rw [show C = 2 * M ^ 2 * D by rw [hM2]; dsimp only [C]; ring]
    field_simp [hM, hD]
  have ht5 : (μ₂ / 2) * (lam ^ 2 * (a⁻¹ * P + Q) / D) * C =
      μ₂ * lam ^ 3 * (P + a * Q) * a * (2 * η + a + 1) ^ 2 := by
    dsimp only [C]; field_simp [ha, hD]
  have ht6 : (μ₂ / 2) * lam⁻¹ * C = μ₂ * a ^ 2 * (2 * η + a + 1) ^ 2 * D := by
    dsimp only [C]; field_simp [hlam]
  have ht0 : (η * μ₂ / 2) * (2 * lam⁻¹) * C = 2 * η * μ₂ * a ^ 2 * (2 * η + a + 1) ^ 2 * D := by
    dsimp only [C]; field_simp [hlam]
  have hWC :
      ((η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ + P * Q / M ^ 2 - 3) +
        (μ₂ / 2) * (lam⁻¹ * (a * P + Q) / D + 2 * u⁻¹ * (1 - a) * P * Q / (M * D) +
          P * Q * (P + a * Q) / (M ^ 2 * D) + lam ^ 2 * (a⁻¹ * P + Q) / D + lam⁻¹ - 3)) * C =
      ((η * μ₂ / 2) * (lam ^ 2 - 3) - (3 / 2) * μ₂) * C +
        (2 * η * μ₂ * a ^ 2 * (2 * η + a + 1) ^ 2 * D +
          η * μ₂ * P * Q * D + μ₂ * (a * P + Q) * a ^ 2 * (2 * η + a + 1) ^ 2 +
          2 * μ₂ * (1 - a) * P * Q * a * (2 * η + a + 1) + μ₂ * P * Q * (P + a * Q) +
          μ₂ * lam ^ 3 * (P + a * Q) * a * (2 * η + a + 1) ^ 2 +
          μ₂ * a ^ 2 * (2 * η + a + 1) ^ 2 * D) := by
    calc
      ((η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ + P * Q / M ^ 2 - 3) +
          (μ₂ / 2) * (lam⁻¹ * (a * P + Q) / D + 2 * u⁻¹ * (1 - a) * P * Q / (M * D) +
            P * Q * (P + a * Q) / (M ^ 2 * D) + lam ^ 2 * (a⁻¹ * P + Q) / D + lam⁻¹ - 3)) * C
        = ((η * μ₂ / 2) * (lam ^ 2 - 3) - (3 / 2) * μ₂) * C +
            ((η * μ₂ / 2) * (2 * lam⁻¹) * C +
              (η * μ₂ / 2) * (P * Q / M ^ 2) * C + (μ₂ / 2) * (lam⁻¹ * (a * P + Q) / D) * C +
              (μ₂ / 2) * (2 * u⁻¹ * (1 - a) * P * Q / (M * D)) * C +
              (μ₂ / 2) * (P * Q * (P + a * Q) / (M ^ 2 * D)) * C +
              (μ₂ / 2) * (lam ^ 2 * (a⁻¹ * P + Q) / D) * C + (μ₂ / 2) * lam⁻¹ * C) := by ring
      _ = _ := by rw [ht0, ht1, ht2, ht3, ht4, ht5, ht6]
  refine ⟨mul_right_cancel₀ hC ?_, mul_right_cancel₀ hC ?_⟩
  · rw [sub_mul, hWC]
    have hW0C : ((η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) +
        (μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3)) * C =
        ((η * μ₂ / 2) * (lam ^ 2 - 3) - (3 / 2) * μ₂) * C +
          2 * η * μ₂ * a ^ 2 * (2 * η + a + 1) ^ 2 * D +
          (μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹) * C := by
      calc
        ((η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) +
            (μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3)) * C
          = ((η * μ₂ / 2) * (lam ^ 2 - 3) - (3 / 2) * μ₂) * C +
              (η * μ₂ / 2) * (2 * lam⁻¹) * C + (μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹) * C := by ring
        _ = _ := by rw [ht0]
    have ht8 : (μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹) * C =
        μ₂ * (lam ^ 3 + 2) * a ^ 2 * (2 * η + a + 1) ^ 2 * D := by
      dsimp only [C]; field_simp [hlam]
    have hrhs1 : -(μ₂ * P ^ 2 / (2 * lam * a * (2 * η + a + 1) * (lam ^ 3 + a))) * C =
        -(μ₂ * P ^ 2 * a * (2 * η + a + 1) * (a - 1)) := by
      dsimp only [C, D]; field_simp [hlam, ha, hηs, hlam_a]
    rw [hW0C, ht8, hrhs1]
    dsimp only [P, Q, D, C]
    ring
  · rw [sub_mul, hWC]
    have ht7 : (μ₂ / 2) * (lam⁻¹ * a + lam ^ 2 * a⁻¹ + lam⁻¹) * C =
        μ₂ * (a ^ 2 + lam ^ 3 + a) * a * (2 * η + a + 1) ^ 2 * D := by
      dsimp only [C]; field_simp [hlam, ha]
    have hrhs2 : -(μ₂ * Q ^ 2 / (2 * lam * a * (2 * η + a + 1) * (lam ^ 3 + a))) * C =
        -(μ₂ * Q ^ 2 * a * (2 * η + a + 1) * (a - 1)) := by
      dsimp only [C, D]; field_simp [hlam, ha, hηs, hlam_a]
    rw [hrhs2]
    have hsub2 : ((η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) +
        (μ₂ / 2) * (lam⁻¹ * a + lam ^ 2 * a⁻¹ + lam⁻¹ - 3)) * C =
        ((η * μ₂ / 2) * (lam ^ 2 - 3) - (3 / 2) * μ₂) * C +
          (η * μ₂ / 2) * (2 * lam⁻¹) * C +
          (μ₂ / 2) * (lam⁻¹ * a + lam ^ 2 * a⁻¹ + lam⁻¹) * C := by ring
    rw [hsub2, ht0, ht7]
    dsimp only [P, Q, D, C]
    ring

/-- Exact energy drop of the striped branch `(ε₀, θ₀)` below the undeformed-director state `(0, 0)`
and the perpendicular-director state `(0, π / 2)` inside the instability interval. -/
theorem stripeStrainEnergy_eq_drop {μ₁ μ₂ η a lam : ℝ} (ha : 1 < a) (hη : 0 ≤ η)
    (hμ₁ : μ₁ = η * μ₂)
    (hlo : a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam)
    (hhi : lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ)) :
    stripeStrainEnergy μ₁ μ₂ a lam (stripeShearEq η a lam) (stripeAngleEq η a lam) -
        stripeStrainEnergy μ₁ μ₂ a lam 0 0 =
      -(μ₂ * (lam ^ 3 * (η + a) - a * (η + 1)) ^ 2 /
        (2 * lam * a * (2 * η + a + 1) * (lam ^ 3 + a))) ∧
    stripeStrainEnergy μ₁ μ₂ a lam (stripeShearEq η a lam) (stripeAngleEq η a lam) -
        stripeStrainEnergy μ₁ μ₂ a lam 0 (Real.pi / 2) =
      -(μ₂ * (a * (η + a) - lam ^ 3 * (η + 1)) ^ 2 /
        (2 * lam * a * (2 * η + a + 1) * (lam ^ 3 + a))) := by
  obtain ⟨hlam, _, _, _, _, _, hR_sq, hlam_inv, hs_sq, hu_sq⟩ :=
    stripe_eq_setup ha hη hlo hhi
  obtain ⟨hsin2, hcos2, hsincos⟩ := stripeAngleEq_trig ha hη hlo hhi
  have ha0 : 0 < a := by linarith
  set s := a ^ (1 / 2 : ℝ)
  set u := lam ^ (1 / 2 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos ha0 _
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hlam _
  set P := lam ^ 3 * (η + a) - a * (η + 1)
  set Q := a * (η + a) - lam ^ 3 * (η + 1)
  set D := (a - 1) * (lam ^ 3 + a)
  set M := a * u * (2 * η + a + 1)
  set R := Real.sqrt (P * Q)
  set S := Real.sin (stripeAngleEq η a lam)
  set C := Real.cos (stripeAngleEq η a lam)
  have hlam_sq : (lam ^ (-1 / 2 : ℝ)) ^ 2 = lam⁻¹ := rpow_neg_half_sq hlam
  have ha_inv_sq : (a ^ (-1 / 2 : ℝ)) ^ 2 = a⁻¹ := rpow_neg_half_sq ha0
  have hW_eq :
      stripeStrainEnergy μ₁ μ₂ a lam (stripeShearEq η a lam) (stripeAngleEq η a lam) =
        (η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ + P * Q / M ^ 2 - 3) +
          (μ₂ / 2) * (lam⁻¹ * ((a * P ^ 2 + Q ^ 2 + 2 * s * P * Q) + (1 - s) ^ 2 * P * Q) / D ^ 2 +
            2 * u⁻¹ * ((1 - s) * (P * Q) * (s * P + Q) + (1 - s) * (P * Q) * (P + s * Q)) /
              (M * D ^ 2) +
            (P * Q / M ^ 2) * ((1 - s) ^ 2 * P * Q + (P ^ 2 + a * Q ^ 2 + 2 * s * P * Q)) / D ^ 2 +
            lam ^ 2 * (a⁻¹ * P + Q) / D + lam⁻¹ - 3) := by
    rw [stripeStrainEnergy_def, hμ₁, stripeShearEq_def]
    set ui := lam ^ (-1 / 2 : ℝ)
    set ai := a ^ (-1 / 2 : ℝ)
    have hui_sq : ui ^ 2 = lam⁻¹ := hlam_sq
    have hai_sq : ai ^ 2 = a⁻¹ := ha_inv_sq
    change (η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ + (R / M) ^ 2 - 3) +
      (μ₂ / 2) * ((ui * (s * S ^ 2 + C ^ 2) + (R / M) * (1 - s) * S * C) ^ 2 +
        (ui * (1 - s) * S * C + (R / M) * (S ^ 2 + s * C ^ 2)) ^ 2 +
        (lam * (ai - 1) * S * C) ^ 2 +
        (lam * (ai * S ^ 2 + C ^ 2)) ^ 2 + lam⁻¹ - 3) = _
    have hPQ_D : P + Q = D := by dsimp only [P, Q, D]; ring
    have hD0 : D ≠ 0 := by dsimp only [D]; positivity
    clear_value ui ai P Q D M R
    have hRM : (R / M) ^ 2 = P * Q / M ^ 2 := by rw [div_pow, hR_sq]
    rw [hRM]
    congr 2
    have hterm1 :
        (ui * (s * S ^ 2 + C ^ 2) + (R / M) * (1 - s) * S * C) ^ 2 =
          lam⁻¹ * (a * P ^ 2 + Q ^ 2 + 2 * s * P * Q) / D ^ 2 +
            2 * u⁻¹ * ((1 - s) * (P * Q) * (s * P + Q)) / (M * D ^ 2) +
            (P * Q / M ^ 2) * ((1 - s) ^ 2 * P * Q) / D ^ 2 := by
      have hsc : (ui * (s * S ^ 2 + C ^ 2) + (R / M) * (1 - s) * S * C) ^ 2 =
          ui ^ 2 * (s * S ^ 2 + C ^ 2) ^ 2 +
            2 * ui * (R / M) * (1 - s) * (s * S ^ 2 + C ^ 2) * (S * C) +
            (R / M) ^ 2 * (1 - s) ^ 2 * (S * C) ^ 2 := by ring
      rw [hsc, hsin2, hcos2, hsincos]
      calc
        _ = ui ^ 2 * (s ^ 2 * P ^ 2 + Q ^ 2 + 2 * s * P * Q) / D ^ 2 +
              2 * ui * ((1 - s) * R ^ 2 * (s * P + Q)) / (M * D ^ 2) +
              (R ^ 2 / M ^ 2) * ((1 - s) ^ 2 * R ^ 2) / D ^ 2 := by ring
        _ = _ := by rw [hui_sq, hs_sq, hlam_inv, hR_sq]; ring
    have hterm2 :
        (ui * (1 - s) * S * C + (R / M) * (S ^ 2 + s * C ^ 2)) ^ 2 =
          lam⁻¹ * ((1 - s) ^ 2 * P * Q) / D ^ 2 +
            2 * u⁻¹ * ((1 - s) * (P * Q) * (P + s * Q)) / (M * D ^ 2) +
            (P * Q / M ^ 2) * (P ^ 2 + a * Q ^ 2 + 2 * s * P * Q) / D ^ 2 := by
      have hsc : (ui * (1 - s) * S * C + (R / M) * (S ^ 2 + s * C ^ 2)) ^ 2 =
          ui ^ 2 * (1 - s) ^ 2 * (S * C) ^ 2 +
            2 * ui * (R / M) * (1 - s) * (S * C) * (S ^ 2 + s * C ^ 2) +
            (R / M) ^ 2 * (S ^ 2 + s * C ^ 2) ^ 2 := by ring
      rw [hsc, hsin2, hcos2, hsincos]
      calc
        _ = ui ^ 2 * ((1 - s) ^ 2 * R ^ 2) / D ^ 2 +
              2 * ui * ((1 - s) * R ^ 2 * (P + s * Q)) / (M * D ^ 2) +
              (R ^ 2 / M ^ 2) * (P ^ 2 + s ^ 2 * Q ^ 2 + 2 * s * P * Q) / D ^ 2 := by ring
        _ = _ := by rw [hui_sq, hs_sq, hlam_inv, hR_sq]; ring
    have hterm34 :
        (lam * (ai - 1) * S * C) ^ 2 + (lam * (ai * S ^ 2 + C ^ 2)) ^ 2 =
          lam ^ 2 * (a⁻¹ * P + Q) / D := by
      have hsc : (lam * (ai - 1) * S * C) ^ 2 + (lam * (ai * S ^ 2 + C ^ 2)) ^ 2 =
          lam ^ 2 * ((ai - 1) ^ 2 * (S * C) ^ 2 + (ai * S ^ 2 + C ^ 2) ^ 2) := by ring
      rw [hsc, hsin2, hcos2, hsincos]
      calc
        _ = lam ^ 2 * ((ai ^ 2 - 2 * ai + 1) * R ^ 2 +
              (ai ^ 2 * P ^ 2 + 2 * ai * P * Q + Q ^ 2)) / D ^ 2 := by ring
        _ = lam ^ 2 * ((a⁻¹ - 2 * ai + 1) * (P * Q) +
              (a⁻¹ * P ^ 2 + 2 * ai * P * Q + Q ^ 2)) / D ^ 2 := by rw [hai_sq, hR_sq]
        _ = lam ^ 2 * (a⁻¹ * P + Q) * (P + Q) / D ^ 2 := by ring
        _ = lam ^ 2 * (a⁻¹ * P + Q) * D / D ^ 2 := by rw [hPQ_D]
        _ = lam ^ 2 * (a⁻¹ * P + Q) / D := by field_simp
    rw [add_assoc ((ui * (s * S ^ 2 + C ^ 2) + (R / M) * (1 - s) * S * C) ^ 2 +
      (ui * (1 - s) * S * C + (R / M) * (S ^ 2 + s * C ^ 2)) ^ 2),
      hterm1, hterm2, hterm34]
    ring
  have hW00 :
      stripeStrainEnergy μ₁ μ₂ a lam 0 0 =
        (η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) +
          (μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) := by
    simp only [stripeStrainEnergy_def, hμ₁, Real.sin_zero, Real.cos_zero]
    calc
      _ = (η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) +
            (μ₂ / 2) * ((lam ^ (-1 / 2 : ℝ)) ^ 2 + lam ^ 2 + lam⁻¹ - 3) := by ring
      _ = _ := by rw [hlam_sq]; ring
  have hW0pi :
      stripeStrainEnergy μ₁ μ₂ a lam 0 (Real.pi / 2) =
        (η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) +
          (μ₂ / 2) * (lam⁻¹ * a + lam ^ 2 * a⁻¹ + lam⁻¹ - 3) := by
    simp only [stripeStrainEnergy_def, hμ₁, Real.sin_pi_div_two, Real.cos_pi_div_two]
    calc
      _ = (η * μ₂ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) +
            (μ₂ / 2) * ((lam ^ (-1 / 2 : ℝ)) ^ 2 * s ^ 2 +
              lam ^ 2 * (a ^ (-1 / 2 : ℝ)) ^ 2 + lam⁻¹ - 3) := by ring
      _ = _ := by rw [hlam_sq, hs_sq, ha_inv_sq]
  rw [hW_eq, hW00, hW0pi]
  have halg := stripe_energy_drop_alg μ₂ η s u hs_pos.ne' hu_pos.ne'
    (by rw [hs_sq]; linarith) (by positivity) (by rw [hs_sq]; positivity)
  simpa only [hs_sq, hu_sq] using halg

/-- Both striped equilibrium branches `(±ε₀, ±θ₀)` strictly minimize the strain energy relative to
both uniform branches `(0, 0)` and `(0, π / 2)` inside the instability interval. -/
theorem stripeStrainEnergy_eq_lt_uniform {μ₁ μ₂ η a lam : ℝ} (ha : 1 < a) (hμ₂ : 0 < μ₂)
    (hη : 0 ≤ η) (hμ₁ : μ₁ = η * μ₂)
    (hlo : a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam)
    (hhi : lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ)) :
    stripeStrainEnergy μ₁ μ₂ a lam (stripeShearEq η a lam) (stripeAngleEq η a lam) <
      stripeStrainEnergy μ₁ μ₂ a lam 0 0 ∧
    stripeStrainEnergy μ₁ μ₂ a lam (stripeShearEq η a lam) (stripeAngleEq η a lam) <
      stripeStrainEnergy μ₁ μ₂ a lam 0 (Real.pi / 2) ∧
    stripeStrainEnergy μ₁ μ₂ a lam (-stripeShearEq η a lam) (-stripeAngleEq η a lam) <
      stripeStrainEnergy μ₁ μ₂ a lam 0 0 ∧
    stripeStrainEnergy μ₁ μ₂ a lam (-stripeShearEq η a lam) (-stripeAngleEq η a lam) <
      stripeStrainEnergy μ₁ μ₂ a lam 0 (Real.pi / 2) := by
  obtain ⟨hlam, h1, h2⟩ := stripeBand_cubic_bounds ha hη hlo hhi
  obtain ⟨hdrop1, hdrop2⟩ := stripeStrainEnergy_eq_drop ha hη hμ₁ hlo hhi
  have ha0 : 0 < a := by linarith
  have hP : 0 < lam ^ 3 * (η + a) - a * (η + 1) := sub_pos.mpr h1
  have hQ : 0 < a * (η + a) - lam ^ 3 * (η + 1) := sub_pos.mpr h2
  have hlt1 : stripeStrainEnergy μ₁ μ₂ a lam (stripeShearEq η a lam) (stripeAngleEq η a lam) <
      stripeStrainEnergy μ₁ μ₂ a lam 0 0 := by
    rw [← sub_lt_zero, hdrop1, neg_lt_zero]
    positivity
  have hlt2 : stripeStrainEnergy μ₁ μ₂ a lam (stripeShearEq η a lam) (stripeAngleEq η a lam) <
      stripeStrainEnergy μ₁ μ₂ a lam 0 (Real.pi / 2) := by
    rw [← sub_lt_zero, hdrop2, neg_lt_zero]
    positivity
  rw [stripeStrainEnergy_neg]
  exact ⟨hlt1, hlt2, hlt1, hlt2⟩

/-- Rank-one difference representation `F₊ - F₋ = (0, 2 ε₀, 0)ᵀ ⊗ (1, 0, 0)ᵀ` (line 328). -/
theorem stripeDeformationGrad_sub_neg (lam ε₀ : ℝ) :
    stripeDeformationGrad lam ε₀ - stripeDeformationGrad lam (-ε₀) =
      Matrix.vecMulVec ![0, 2 * ε₀, 0] ![1, 0, 0] := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [stripeDeformationGrad_apply, Matrix.vecMulVec_apply]
  | 1, 0 =>
    simp only [Matrix.sub_apply, stripeDeformationGrad_apply, Matrix.vecMulVec_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    ring

/-- Adjacent stripe deformation gradients `F₊` and `F₋` with `ε₀ ≠ 0` are rank-one connected:
`rank(F₊ - F₋) = 1` (line 328). -/
theorem stripeDeformationGrad_sub_neg_rank (lam : ℝ) {ε₀ : ℝ} (hε : ε₀ ≠ 0) :
    (stripeDeformationGrad lam ε₀ - stripeDeformationGrad lam (-ε₀)).rank = 1 := by
  rw [stripeDeformationGrad_sub_neg]
  set M := Matrix.vecMulVec (![0, 2 * ε₀, 0] : Fin 3 → ℝ) (![1, 0, 0] : Fin 3 → ℝ)
  apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
  let sub : Matrix (Fin 1) (Fin 1) ℝ := M.submatrix (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0)
  have hsub_det : sub.det ≠ 0 := by
    simp only [sub, M, Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.vecMulVec_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    exact mul_ne_zero two_ne_zero hε
  have hsub_rank : sub.rank = 1 := by
    simpa using Matrix.rank_of_det_ne_zero hsub_det
  calc
    1 = sub.rank := hsub_rank.symm
    _ ≤ M.rank := Matrix.rank_submatrix_le M _ _

/-! ### 3. Section 3.1: Optimal Stripe Width -/

/-- Elastic end-region energy `E_end = μ γ² L₂ L₃ h` of stripe bands (eq. (36)). -/
noncomputable def stripeEndEnergy (μ γ L₂ L₃ h : ℝ) : ℝ :=
  μ * γ ^ 2 * L₂ * L₃ * h

theorem stripeEndEnergy_def (μ γ L₂ L₃ h : ℝ) :
    stripeEndEnergy μ γ L₂ L₃ h = μ * γ ^ 2 * L₂ * L₃ * h := by
  simp [stripeEndEnergy]

/-- Interfacial Frank-elastic energy `E_int = L₁ L₃ √(μ k) (L₂ / h - 1)` between adjacent stripes
(eq. (37)). -/
noncomputable def stripeInterfaceEnergy (μ k L₁ L₂ L₃ h : ℝ) : ℝ :=
  L₁ * L₃ * Real.sqrt (μ * k) * (L₂ / h - 1)

theorem stripeInterfaceEnergy_def (μ k L₁ L₂ L₃ h : ℝ) :
    stripeInterfaceEnergy μ k L₁ L₂ L₃ h = L₁ * L₃ * Real.sqrt (μ * k) * (L₂ / h - 1) := by
  simp [stripeInterfaceEnergy]

/-- Total stripe energy `E_stripe = E_end + E_int` (eq. (38)). -/
noncomputable def stripeTotalEnergy (μ k γ L₁ L₂ L₃ h : ℝ) : ℝ :=
  stripeEndEnergy μ γ L₂ L₃ h + stripeInterfaceEnergy μ k L₁ L₂ L₃ h

theorem stripeTotalEnergy_def (μ k γ L₁ L₂ L₃ h : ℝ) :
    stripeTotalEnergy μ k γ L₁ L₂ L₃ h =
      stripeEndEnergy μ γ L₂ L₃ h + stripeInterfaceEnergy μ k L₁ L₂ L₃ h := by
  simp [stripeTotalEnergy]

/-- Optimal stripe width `h_opt = |γ|⁻¹ (L₁ √(k / μ))^(1/2)` minimizing `E_stripe` (eq. (39)). -/
noncomputable def optimalStripeWidth (μ k γ L₁ : ℝ) : ℝ :=
  |γ|⁻¹ * (L₁ * Real.sqrt (k / μ)) ^ (1 / 2 : ℝ)

theorem optimalStripeWidth_def (μ k γ L₁ : ℝ) :
    optimalStripeWidth μ k γ L₁ = |γ|⁻¹ * (L₁ * Real.sqrt (k / μ)) ^ (1 / 2 : ℝ) := by
  simp [optimalStripeWidth]

/-- Positivity of the optimal stripe width `h_opt` for positive `μ, k, L₁` and nonzero shear `γ`. -/
theorem optimalStripeWidth_pos {μ k γ L₁ : ℝ} (hμ : 0 < μ) (hk : 0 < k) (hγ : γ ≠ 0)
    (hL₁ : 0 < L₁) :
    0 < optimalStripeWidth μ k γ L₁ := by
  rw [optimalStripeWidth_def]
  have h1 : 0 < |γ|⁻¹ := inv_pos.mpr (abs_pos.mpr hγ)
  have h2 : 0 < (L₁ * Real.sqrt (k / μ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (mul_pos hL₁ (Real.sqrt_pos.mpr (div_pos hk hμ))) _
  exact mul_pos h1 h2

/-- First derivative `dE_stripe / dh = μ γ² L₂ L₃ - L₁ L₂ L₃ √(μ k) / h²` for `h ≠ 0`. -/
theorem hasDerivAt_stripeTotalEnergy (μ k γ L₁ L₂ L₃ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (stripeTotalEnergy μ k γ L₁ L₂ L₃)
      (μ * γ ^ 2 * L₂ * L₃ - L₁ * L₂ * L₃ * Real.sqrt (μ * k) / h ^ 2) h := by
  have hend : HasDerivAt (fun s ↦ stripeEndEnergy μ γ L₂ L₃ s) (μ * γ ^ 2 * L₂ * L₃) h := by
    simpa [stripeEndEnergy_def] using (hasDerivAt_id h).const_mul (μ * γ ^ 2 * L₂ * L₃)
  have hdiv : HasDerivAt (fun s ↦ L₂ / s - 1) (-L₂ / h ^ 2) h := by
    have hinv := (hasDerivAt_inv hh).const_mul L₂
    refine (hinv.sub_const (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [div_eq_mul_inv]
    · ring
  have hint : HasDerivAt (fun s ↦ stripeInterfaceEnergy μ k L₁ L₂ L₃ s)
      (-(L₁ * L₂ * L₃ * Real.sqrt (μ * k) / h ^ 2)) h := by
    refine (hdiv.const_mul (L₁ * L₃ * Real.sqrt (μ * k))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [stripeInterfaceEnergy_def]
    · ring
  refine (hend.fun_add hint).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp [stripeTotalEnergy_def]
  · ring

/-- Second derivative `d²E_stripe / dh² = 2 L₁ L₂ L₃ √(μ k) / h³` for `h ≠ 0`. -/
theorem hasDerivAt_deriv_stripeTotalEnergy (μ k γ L₁ L₂ L₃ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (deriv (stripeTotalEnergy μ k γ L₁ L₂ L₃))
      (2 * L₁ * L₂ * L₃ * Real.sqrt (μ * k) / h ^ 3) h := by
  have hev : deriv (stripeTotalEnergy μ k γ L₁ L₂ L₃) =ᶠ[𝓝 h]
      fun s ↦ μ * γ ^ 2 * L₂ * L₃ - L₁ * L₂ * L₃ * Real.sqrt (μ * k) / s ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hh] with s hs
    exact (hasDerivAt_stripeTotalEnergy μ k γ L₁ L₂ L₃ hs).deriv
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (-2 : ℤ)) (-2 * h ^ (-3 : ℤ)) h := by
    simpa using hasDerivAt_zpow (-2 : ℤ) h (Or.inl hh)
  have hd : HasDerivAt
      (fun s ↦ μ * γ ^ 2 * L₂ * L₃ - L₁ * L₂ * L₃ * Real.sqrt (μ * k) / s ^ 2)
      (2 * L₁ * L₂ * L₃ * Real.sqrt (μ * k) / h ^ 3) h := by
    refine ((hpow.const_mul (L₁ * L₂ * L₃ * Real.sqrt (μ * k))).const_sub
      (μ * γ ^ 2 * L₂ * L₃)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [div_eq_mul_inv, _root_.zpow_neg]
    · simp only [_root_.zpow_neg, zpow_ofNat]
      field_simp
  exact hd.congr_of_eventuallyEq hev

private lemma optimalStripeWidth_sq {μ k γ L₁ : ℝ} (hμ : 0 < μ) (hk : 0 < k) (hγ : γ ≠ 0)
    (hL₁ : 0 < L₁) :
    optimalStripeWidth μ k γ L₁ ^ 2 =
      L₁ * Real.sqrt (μ * k) / (μ * γ ^ 2) := by
  rw [optimalStripeWidth_def, mul_pow, inv_pow, sq_abs, rpow_half_sq (by positivity)]
  have hsqrt : Real.sqrt (μ * k) = μ * Real.sqrt (k / μ) := by
    rw [Real.sqrt_div hk.le, mul_div_assoc', Real.sqrt_mul hμ.le]
    have hμsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
    calc
      Real.sqrt μ * Real.sqrt k = Real.sqrt μ * Real.sqrt μ * Real.sqrt k / Real.sqrt μ := by
          field_simp
      _ = μ * Real.sqrt k / Real.sqrt μ := by rw [hμsq]
  rw [hsqrt]
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hγ0 : γ ≠ 0 := hγ
  field_simp

/-- The derivative `dE_stripe / dh` vanishes at `h = optimalStripeWidth μ k γ L₁`. -/
theorem deriv_stripeTotalEnergy_optimalStripeWidth {μ k γ L₁ : ℝ} (L₂ L₃ : ℝ) (hμ : 0 < μ)
    (hk : 0 < k) (hγ : γ ≠ 0) (hL₁ : 0 < L₁) :
    deriv (stripeTotalEnergy μ k γ L₁ L₂ L₃) (optimalStripeWidth μ k γ L₁) = 0 := by
  have hopt_pos := optimalStripeWidth_pos hμ hk hγ hL₁
  rw [(hasDerivAt_stripeTotalEnergy μ k γ L₁ L₂ L₃ hopt_pos.ne').deriv,
    optimalStripeWidth_sq hμ hk hγ hL₁]
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hγ0 : γ ≠ 0 := hγ
  have hL₁0 : L₁ ≠ 0 := hL₁.ne'
  have hk0 : Real.sqrt (μ * k) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hμ hk)).ne'
  field_simp
  ring

/-- Global strict optimality of `h_opt = optimalStripeWidth μ k γ L₁` among all `h > 0`. -/
theorem stripeTotalEnergy_optimalStripeWidth_lt {μ k γ L₁ L₂ L₃ h : ℝ} (hμ : 0 < μ) (hk : 0 < k)
    (hγ : γ ≠ 0) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hL₃ : 0 < L₃) (hh : 0 < h)
    (hne : h ≠ optimalStripeWidth μ k γ L₁) :
    stripeTotalEnergy μ k γ L₁ L₂ L₃ (optimalStripeWidth μ k γ L₁) <
      stripeTotalEnergy μ k γ L₁ L₂ L₃ h := by
  set hopt := optimalStripeWidth μ k γ L₁
  have hopt_pos : 0 < hopt := optimalStripeWidth_pos hμ hk hγ hL₁
  have hsq : hopt ^ 2 = L₁ * Real.sqrt (μ * k) / (μ * γ ^ 2) :=
    optimalStripeWidth_sq hμ hk hγ hL₁
  have hB : L₁ * Real.sqrt (μ * k) = μ * γ ^ 2 * hopt ^ 2 := by
    rw [hsq]
    have hμ0 : μ ≠ 0 := hμ.ne'
    have hγ0 : γ ≠ 0 := hγ
    field_simp
  have hdiff :
      stripeTotalEnergy μ k γ L₁ L₂ L₃ h - stripeTotalEnergy μ k γ L₁ L₂ L₃ hopt =
        μ * γ ^ 2 * L₂ * L₃ * (h - hopt) ^ 2 / h := by
    simp only [stripeTotalEnergy_def, stripeEndEnergy_def, stripeInterfaceEnergy_def]
    have h1 : L₁ * L₃ * Real.sqrt (μ * k) * (L₂ / h - 1) -
        L₁ * L₃ * Real.sqrt (μ * k) * (L₂ / hopt - 1) =
        L₁ * Real.sqrt (μ * k) * L₂ * L₃ * (hopt - h) / (h * hopt) := by
      have hh0 : h ≠ 0 := hh.ne'
      have hopt0 : hopt ≠ 0 := hopt_pos.ne'
      field_simp
      ring
    have hh0 : h ≠ 0 := hh.ne'
    have hopt0 : hopt ≠ 0 := hopt_pos.ne'
    calc
      μ * γ ^ 2 * L₂ * L₃ * h + L₁ * L₃ * Real.sqrt (μ * k) * (L₂ / h - 1) -
          (μ * γ ^ 2 * L₂ * L₃ * hopt + L₁ * L₃ * Real.sqrt (μ * k) * (L₂ / hopt - 1)) =
        μ * γ ^ 2 * L₂ * L₃ * (h - hopt) +
          (L₁ * L₃ * Real.sqrt (μ * k) * (L₂ / h - 1) -
            L₁ * L₃ * Real.sqrt (μ * k) * (L₂ / hopt - 1)) := by ring
      _ = μ * γ ^ 2 * L₂ * L₃ * (h - hopt) +
            L₁ * Real.sqrt (μ * k) * L₂ * L₃ * (hopt - h) / (h * hopt) := by rw [h1]
      _ = μ * γ ^ 2 * L₂ * L₃ * (h - hopt) +
            (μ * γ ^ 2 * hopt ^ 2) * L₂ * L₃ * (hopt - h) / (h * hopt) := by rw [hB]
      _ = μ * γ ^ 2 * L₂ * L₃ * (h - hopt) ^ 2 / h := by
          field_simp
          ring
  rw [← sub_pos, hdiff]
  have hsub_ne : h - hopt ≠ 0 := sub_ne_zero.mpr hne
  positivity

/-- Unit-shear normalization `h_opt = (L₁ √(k / μ))^(1/2)` when `|γ| = 1` (eq. (39)). -/
theorem optimalStripeWidth_unit_shear (μ k : ℝ) {γ : ℝ} (hγ : |γ| = 1) (L₁ : ℝ) :
    optimalStripeWidth μ k γ L₁ = (L₁ * Real.sqrt (k / μ)) ^ (1 / 2 : ℝ) := by
  simp [optimalStripeWidth_def, hγ]

/-- Quadrupling sample length `L₁` doubles the optimal stripe width (lines 383–385, 423). -/
theorem optimalStripeWidth_four_mul_length (μ k γ : ℝ) {L₁ : ℝ} (hL₁ : 0 ≤ L₁) :
    optimalStripeWidth μ k γ (4 * L₁) = 2 * optimalStripeWidth μ k γ L₁ := by
  rw [optimalStripeWidth_def, optimalStripeWidth_def, mul_assoc,
    Real.mul_rpow (by norm_num) (mul_nonneg hL₁ (Real.sqrt_nonneg _))]
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h4]
  ring

private lemma optimalStripeWidth_scale_frank (μ γ L₁ : ℝ) {c k : ℝ} (hc : 0 ≤ c) (hL₁ : 0 ≤ L₁) :
    optimalStripeWidth μ (c * k) γ L₁ = c ^ (1 / 4 : ℝ) * optimalStripeWidth μ k γ L₁ := by
  rw [optimalStripeWidth_def, optimalStripeWidth_def, mul_div_assoc,
    Real.sqrt_mul hc (k / μ), Real.sqrt_eq_rpow,
    show L₁ * (c ^ (1 / 2 : ℝ) * Real.sqrt (k / μ)) =
      c ^ (1 / 2 : ℝ) * (L₁ * Real.sqrt (k / μ)) by ring,
    Real.mul_rpow (Real.rpow_nonneg hc _) (mul_nonneg hL₁ (Real.sqrt_nonneg _)),
    ← Real.rpow_mul hc]
  norm_num
  ring

/-- Increasing the Frank constant `k` by `100` scales the optimal stripe width by `√10`
(line 423). -/
theorem optimalStripeWidth_hundred_mul_frank (μ γ L₁ k : ℝ) (hL₁ : 0 ≤ L₁) :
    optimalStripeWidth μ (100 * k) γ L₁ = Real.sqrt 10 * optimalStripeWidth μ k γ L₁ := by
  rw [optimalStripeWidth_scale_frank μ γ L₁ (by norm_num) hL₁, Real.sqrt_eq_rpow]
  congr 1
  rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Increasing the Frank constant `k` by `1,000` scales the optimal stripe width by `1000^(1/4)`
(line 423). -/
theorem optimalStripeWidth_thousand_mul_frank (μ γ L₁ k : ℝ) (hL₁ : 0 ≤ L₁) :
    optimalStripeWidth μ (1000 * k) γ L₁ =
      (1000 : ℝ) ^ (1 / 4 : ℝ) * optimalStripeWidth μ k γ L₁ :=
  optimalStripeWidth_scale_frank μ γ L₁ (by norm_num) hL₁

/-- Equivalent nested-radical form `√(10 √10) * h_opt` for `1,000`-fold Frank-constant scaling
(line 423). -/
theorem optimalStripeWidth_thousand_mul_frank_sqrt (μ γ L₁ k : ℝ) (hL₁ : 0 ≤ L₁) :
    optimalStripeWidth μ (1000 * k) γ L₁ =
      Real.sqrt (10 * Real.sqrt 10) * optimalStripeWidth μ k γ L₁ := by
  rw [optimalStripeWidth_thousand_mul_frank μ γ L₁ k hL₁]
  congr 1
  have h1 : ((1000 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (Real.sqrt (10 * Real.sqrt 10)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (1 / 4 : ℝ) * (2 : ℕ) = (1 / 2 : ℝ) by norm_num,
      show (1000 : ℝ) = (10 : ℝ) ^ 2 * 10 by norm_num,
      Real.mul_rpow (by norm_num) (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  exact sq_eq_sq₀ (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _) |>.mp h1

end Papers.arxiv_2406_05476
