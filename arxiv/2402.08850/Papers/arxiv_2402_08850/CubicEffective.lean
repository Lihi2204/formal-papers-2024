module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard de Mathan, "Simultaneous
   Diophantine approximation with a divisibility condition", arXiv:2402.08850,
   https://arxiv.org/abs/2402.08850, DOI: https://doi.org/10.5802/jtnb.1303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08850.CubicBasis
public import Papers.arxiv_2402_08850.PadicTraces
public import Papers.arxiv_2402_08850.RecurrentWords

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Effective Simultaneous Divisibility Approximation in Cubic Number Fields

Effective simultaneous Diophantine approximation with divisibility conditions for bases
`(1, α, β)` of real-embedded cubic number fields, following Bernard de Mathan, *Simultaneous
Diophantine approximation with a divisibility condition* (`arXiv:2402.08850`,
`main.tex`, Section 1 and Section 3).

## Main declarations

- `theorem_1_5_a`: effective simultaneous divisibility approximation `(1.8)` with logarithmic
  height bound `(1.13)` `log Q ≪ ε⁻¹ ψ(D)` for cubic number fields with a unique real embedding.
- `theorem_1_5_b`: effective simultaneous divisibility approximation `(1.8)` with logarithmic
  height bound `(1.14)` `log Q ≪ ε⁻¹ ψ(D)²` for totally real cubic number fields.
- `satisfiesLittlewoodDiv2_of_cubic_basis`: unified corollary that every real-embedded cubic
  basis `(1, α, β)` satisfies `(Ldiv2)`.

## Source correspondence & errata

- `main.tex`, Section 1 (lines 154–160) and Section 3
  (lines 326–383): `(3.5)–(3.18)`, `(1.8)`, `(1.13)`, `(1.14)`, and Theorem 1.5(a)–(b).
- Source discrepancies: None.
-/

public section

open NumberField
open scoped NumberField

namespace Papers.arxiv_2402_08850

/-! ### 1. Shared trace-approximation framework `(3.5)–(3.12)` -/

section SharedTraceFramework

private lemma rpow_half_mul_neg_half_pos {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) = 1 := by
  rw [← Real.rpow_add hx]; norm_num

private lemma rpow_three_halves_mul_neg_half {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) = x := by
  rw [← Real.rpow_add hx]; norm_num

private lemma norm_exp_two_pi_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * x * Complex.I) - 1‖ ≤ 2 * Real.pi * Real.distInt x := by
  set n : ℤ := round x
  have hper : Complex.exp (2 * Real.pi * x * Complex.I) =
      Complex.exp (2 * Real.pi * (x - n) * Complex.I) := by
    have h1 : (2 * Real.pi * x * Complex.I : ℂ) =
        2 * Real.pi * (x - n) * Complex.I + n * (2 * Real.pi * Complex.I) := by
      ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper, Real.distInt_def]
  set θ : ℝ := Real.pi * (x - n)
  have hdiff : Complex.exp (2 * Real.pi * (x - n) * Complex.I) - 1 =
      Complex.exp (θ * Complex.I) * (2 * Complex.I * Complex.sin θ) := by
    rw [Complex.sin, show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring,
      show (2 * Real.pi * (x - n) * Complex.I : ℂ) =
        (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I by simp only [θ]; push_cast; ring,
      Complex.exp_add]
    have hmul : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    ring_nf
    rw [Complex.I_sq]
    linear_combination hmul
  rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, ← Complex.ofReal_sin, Complex.norm_real,
    Real.norm_eq_abs]
  calc
    2 * |Real.sin θ| ≤ 2 * |θ| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = 2 * Real.pi * |x - n| := by
        simp only [θ, abs_mul, abs_of_pos Real.pi_pos]; ring

private lemma abs_exp_neg_sub_one_le {x : ℝ} (hx : |x| ≤ 1) :
    |1 - Real.exp (-x)| ≤ 2 * |x| := by
  rw [abs_sub_comm]
  have h := Real.abs_exp_sub_one_le (x := -x) (by simpa using hx)
  simpa using h

/-- Unified trace-approximation step `(3.5)–(3.12)` for a cubic number field `E` equipped with
its real embedding `algebraMap E ℝ` and the two conjugate embeddings `σ₁, σ₂ : E →+* ℂ`. -/
private lemma trace_approx_of_unit {E : Type*} [Field E] [NumberField E] [Algebra E ℝ]
    (hdeg : Module.finrank ℚ E = 3) {α β : E} {γ γα γβ : 𝓞 E}
    (hγ_pos : 0 < algebraMap E ℝ (γ : E))
    (hγα : (γα : E) = (γ : E) * α) (hγβ : (γβ : E) = (γ : E) * β)
    (htrγ : Algebra.trace ℚ E (γ : E) = 0) (htrγα : Algebra.trace ℚ E (γα : E) = 0)
    (σ₁ σ₂ : E →+* ℂ)
    (htr_sum : ∀ x : E, (Algebra.trace ℚ E x : ℂ) = (algebraMap E ℝ x : ℂ) + σ₁ x + σ₂ x)
    {ζ : (𝓞 E)ˣ}
    (hnorm_ζ :
      |algebraMap E ℝ ((ζ : 𝓞 E) : E)| * ‖σ₁ ((ζ : 𝓞 E) : E)‖ * ‖σ₂ ((ζ : 𝓞 E) : E)‖ = 1)
    {C₄ K_diff ε : ℝ} (hC₄ : 1 < C₄) (hK_diff : 0 < K_diff) (hε : 0 < ε)
    (hKε : K_diff * ε ≤ 1 / 2)
    {D : ℕ} (hD : 0 < D)
    (hζ_ge : C₄ ≤ algebraMap E ℝ ((ζ : 𝓞 E) : E))
    (hdiff : ‖σ₁ (((ζ : 𝓞 E) : E) ^ psi D) - σ₂ (((ζ : 𝓞 E) : E) ^ psi D)‖ ≤
      K_diff * ε * ‖σ₁ (((ζ : 𝓞 E) : E) ^ psi D)‖)
    (hD_large : 4 * Real.sqrt 2 * max ‖σ₁ (γ : E)‖ ‖σ₂ (γ : E)‖ / algebraMap E ℝ (γ : E) ≤
      C₄ ^ ((3 : ℝ) * (psi D : ℝ) / 2)) :
    let Q : ℤ := Algebra.trace ℤ (𝓞 E) (γ * (ζ : 𝓞 E) ^ psi D)
    let R : ℤ := Algebra.trace ℤ (𝓞 E) (γα * (ζ : 𝓞 E) ^ psi D)
    let S : ℤ := Algebra.trace ℤ (𝓞 E) (γβ * (ζ : 𝓞 E) ^ psi D)
    let gR : ℝ := algebraMap E ℝ (γ : E)
    let zR : ℝ := algebraMap E ℝ ((ζ : 𝓞 E) : E)
    let αR : ℝ := algebraMap E ℝ α
    let βR : ℝ := algebraMap E ℝ β
    (D : ℤ) ∣ Q ∧ (D : ℤ) ∣ R ∧
      gR * zR ^ psi D / 2 ≤ (Q : ℝ) ∧ (Q : ℝ) ≤ 3 * gR * zR ^ psi D / 2 ∧
      |(Q : ℝ) * αR - R| ≤
        (‖σ₁ (γ : E)‖ * ‖(αR : ℂ) - σ₁ α‖ * K_diff * Real.sqrt 2 *
          (3 * gR / 2) ^ (1 / 2 : ℝ)) * ε * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
      |(Q : ℝ) * βR - S| ≤
        ((‖σ₁ (γ : E)‖ * ‖(βR : ℂ) - σ₁ β‖ + ‖σ₂ (γ : E)‖ * ‖(βR : ℂ) - σ₂ β‖) *
          Real.sqrt 2 * (3 * gR / 2) ^ (1 / 2 : ℝ)) * (Q : ℝ) ^ (-1 / 2 : ℝ) := by
  intro Q R S gR zR αR βR
  have hzR_pos : 0 < zR := (zero_lt_one.trans hC₄).trans_le hζ_ge
  have hzP_pos : 0 < zR ^ psi D := pow_pos hzR_pos _
  have hQ_dvd : (D : ℤ) ∣ Q := dvd_trace_mul_pow_psi hdeg γ htrγ ζ hD
  have hR_dvd : (D : ℤ) ∣ R := dvd_trace_mul_pow_psi hdeg γα htrγα ζ hD
  set w₁ : ℂ := σ₁ (((ζ : 𝓞 E) : E) ^ psi D)
  set w₂ : ℂ := σ₂ (((ζ : 𝓞 E) : E) ^ psi D)
  have hnorm_w : zR ^ psi D * ‖w₁‖ * ‖w₂‖ = 1 := by
    rw [show w₁ = (σ₁ ((ζ : 𝓞 E) : E)) ^ psi D by simp [w₁],
      show w₂ = (σ₂ ((ζ : 𝓞 E) : E)) ^ psi D by simp [w₂],
      norm_pow, norm_pow, ← mul_pow, ← mul_pow]
    rw [abs_of_pos hzR_pos] at hnorm_ζ
    rw [hnorm_ζ, one_pow]
  have hprod_w : ‖w₁‖ * ‖w₂‖ = (zR ^ psi D)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linarith [mul_assoc (zR ^ psi D) ‖w₁‖ ‖w₂‖])
  have hdiff_half : ‖w₁ - w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁‖ :=
    hdiff.trans (mul_le_mul_of_nonneg_right hKε (norm_nonneg w₁))
  have hw_lo : (1 / 2 : ℝ) * ‖w₁‖ ≤ ‖w₂‖ := by
    have htri : ‖w₁‖ ≤ ‖w₁ - w₂‖ + ‖w₂‖ := by
      simpa [sub_add_cancel] using norm_add_le (w₁ - w₂) w₂
    linarith
  have hw_hi : ‖w₂‖ ≤ (3 / 2 : ℝ) * ‖w₁‖ := by
    have htri : ‖w₂‖ ≤ ‖w₁ - w₂‖ + ‖w₁‖ := by
      have h1 : w₂ = -(w₁ - w₂) + w₁ := by ring
      calc ‖w₂‖ = ‖-(w₁ - w₂) + w₁‖ := congrArg (‖·‖) h1
        _ ≤ ‖-(w₁ - w₂)‖ + ‖w₁‖ := norm_add_le _ _
        _ = ‖w₁ - w₂‖ + ‖w₁‖ := by rw [norm_neg]
    linarith
  have hbound_nn : 0 ≤ Real.sqrt 2 * (zR ^ psi D) ^ (-1 / 2 : ℝ) := by positivity
  have hbound_sq : (Real.sqrt 2 * (zR ^ psi D) ^ (-1 / 2 : ℝ)) ^ 2 = 2 * (zR ^ psi D)⁻¹ := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, ← Real.rpow_natCast ((zR ^ psi D) ^ (-1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hzP_pos.le]
    norm_num
    rw [Real.rpow_neg_one]
  have hw₁_le : ‖w₁‖ ≤ Real.sqrt 2 * (zR ^ psi D) ^ (-1 / 2 : ℝ) := by
    have hsq : ‖w₁‖ ^ 2 ≤ (Real.sqrt 2 * (zR ^ psi D) ^ (-1 / 2 : ℝ)) ^ 2 := by
      rw [hbound_sq]; nlinarith [norm_nonneg w₁]
    nlinarith [norm_nonneg w₁]
  have hw₂_le : ‖w₂‖ ≤ Real.sqrt 2 * (zR ^ psi D) ^ (-1 / 2 : ℝ) := by
    have hsq : ‖w₂‖ ^ 2 ≤ (Real.sqrt 2 * (zR ^ psi D) ^ (-1 / 2 : ℝ)) ^ 2 := by
      rw [hbound_sq]
      have hinv_pos : 0 < (zR ^ psi D)⁻¹ := inv_pos.mpr hzP_pos
      nlinarith [norm_nonneg w₂]
    nlinarith [norm_nonneg w₂]
  have hC₄_pow : C₄ ^ ((3 : ℝ) * (psi D : ℝ) / 2) ≤ (zR ^ psi D) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast zR (psi D), ← Real.rpow_mul hzR_pos.le,
      show (psi D : ℝ) * (3 / 2 : ℝ) = (3 : ℝ) * (psi D : ℝ) / 2 by ring]
    exact Real.rpow_le_rpow (zero_lt_one.trans hC₄).le hζ_ge (by positivity)
  have htail_bound (c : ℝ) (hc : c ≤ max ‖σ₁ (γ : E)‖ ‖σ₂ (γ : E)‖) (hc0 : 0 ≤ c)
      {w : ℂ} (hw : ‖w‖ ≤ Real.sqrt 2 * (zR ^ psi D) ^ (-1 / 2 : ℝ)) :
      c * ‖w‖ ≤ gR * zR ^ psi D / 4 := by
    have h1 : 4 * Real.sqrt 2 * c ≤ gR * (zR ^ psi D) ^ (3 / 2 : ℝ) := by
      calc 4 * Real.sqrt 2 * c
          ≤ 4 * Real.sqrt 2 * max ‖σ₁ (γ : E)‖ ‖σ₂ (γ : E)‖ := by gcongr
        _ ≤ C₄ ^ ((3 : ℝ) * (psi D : ℝ) / 2) * gR :=
            (div_le_iff₀ hγ_pos).mp hD_large
        _ ≤ (zR ^ psi D) ^ (3 / 2 : ℝ) * gR := mul_le_mul_of_nonneg_right hC₄_pow hγ_pos.le
        _ = gR * (zR ^ psi D) ^ (3 / 2 : ℝ) := mul_comm _ _
    have h2 : c * Real.sqrt 2 ≤ (gR / 4) * (zR ^ psi D) ^ (3 / 2 : ℝ) := by linarith
    calc c * ‖w‖
        ≤ c * (Real.sqrt 2 * (zR ^ psi D) ^ (-1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hw hc0
      _ = (c * Real.sqrt 2) * (zR ^ psi D) ^ (-1 / 2 : ℝ) := by ring
      _ ≤ ((gR / 4) * (zR ^ psi D) ^ (3 / 2 : ℝ)) * (zR ^ psi D) ^ (-1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hzP_pos.le _)
      _ = (gR / 4) * ((zR ^ psi D) ^ (3 / 2 : ℝ) * (zR ^ psi D) ^ (-1 / 2 : ℝ)) := by ring
      _ = gR * zR ^ psi D / 4 := by rw [rpow_three_halves_mul_neg_half hzP_pos]; ring
  have htr_elem (θ : 𝓞 E) :
      ((Algebra.trace ℤ (𝓞 E) (θ * (ζ : 𝓞 E) ^ psi D) : ℤ) : ℂ) =
        (algebraMap E ℝ (θ : E) : ℂ) * ((zR : ℂ) ^ psi D) +
          σ₁ (θ : E) * w₁ + σ₂ (θ : E) * w₂ := by
    have hQ_rat : ((Algebra.trace ℤ (𝓞 E) (θ * (ζ : 𝓞 E) ^ psi D) : ℤ) : ℚ) =
        Algebra.trace ℚ E ((θ : E) * ((ζ : 𝓞 E) : E) ^ psi D) := by
      simpa using Algebra.coe_trace_int (θ * (ζ : 𝓞 E) ^ psi D)
    have hC := htr_sum ((θ : E) * ((ζ : 𝓞 E) : E) ^ psi D)
    rw [← hQ_rat, Rat.cast_intCast, map_mul (algebraMap E ℝ), map_pow (algebraMap E ℝ),
      map_mul σ₁, map_mul σ₂] at hC
    simpa [zR, w₁, w₂, Complex.ofReal_mul, Complex.ofReal_pow] using hC
  have hQ_eq := htr_elem γ
  have hR_eq := htr_elem γα
  have hS_eq := htr_elem γβ
  have hQ_diff : |(Q : ℝ) - gR * zR ^ psi D| ≤ gR * zR ^ psi D / 2 := by
    have hC_sub : (((Q : ℝ) - gR * zR ^ psi D : ℝ) : ℂ) = σ₁ (γ : E) * w₁ + σ₂ (γ : E) * w₂ := by
      push_cast; linear_combination hQ_eq
    have hnorm := congrArg (‖·‖) hC_sub
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [hnorm]
    calc ‖σ₁ (γ : E) * w₁ + σ₂ (γ : E) * w₂‖
        ≤ ‖σ₁ (γ : E) * w₁‖ + ‖σ₂ (γ : E) * w₂‖ := norm_add_le _ _
      _ = ‖σ₁ (γ : E)‖ * ‖w₁‖ + ‖σ₂ (γ : E)‖ * ‖w₂‖ := by rw [norm_mul, norm_mul]
      _ ≤ gR * zR ^ psi D / 4 + gR * zR ^ psi D / 4 :=
          add_le_add (htail_bound _ (le_max_left _ _) (norm_nonneg _) hw₁_le)
            (htail_bound _ (le_max_right _ _) (norm_nonneg _) hw₂_le)
      _ = gR * zR ^ psi D / 2 := by ring
  have hQ_lo : gR * zR ^ psi D / 2 ≤ (Q : ℝ) := by linarith [(abs_le.mp hQ_diff).1]
  have hQ_hi : (Q : ℝ) ≤ 3 * gR * zR ^ psi D / 2 := by linarith [(abs_le.mp hQ_diff).2]
  have hQ_pos_R : (0 : ℝ) < (Q : ℝ) := by linarith [mul_pos hγ_pos hzP_pos]
  have hzP_Q :
      (zR ^ psi D) ^ (-1 / 2 : ℝ) ≤ (3 * gR / 2) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (-1 / 2 : ℝ) := by
    have h3g : 0 < 3 * gR / 2 := by linarith
    have h1 := (Real.mul_rpow h3g.le hzP_pos.le).symm.trans_le
      (Real.rpow_le_rpow_of_nonpos hQ_pos_R (by linarith : (Q : ℝ) ≤ (3 * gR / 2) * zR ^ psi D)
        (by norm_num : (-1 / 2 : ℝ) ≤ 0))
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h3g.le (1 / 2 : ℝ))
    rwa [← mul_assoc, rpow_half_mul_neg_half_pos h3g, one_mul] at h2
  have hα_rel : σ₁ (γ : E) * ((αR : ℂ) - σ₁ α) + σ₂ (γ : E) * ((αR : ℂ) - σ₂ α) = 0 := by
    have h1 := htr_sum (γ : E); rw [htrγ, Rat.cast_zero] at h1
    have h2 := htr_sum (γα : E)
    rw [htrγα, Rat.cast_zero, hγα, map_mul (algebraMap E ℝ), map_mul σ₁, map_mul σ₂] at h2
    have h3 : ((algebraMap E ℝ (γ : E) * αR : ℝ) : ℂ) =
        (algebraMap E ℝ (γ : E) : ℂ) * (αR : ℂ) := by push_cast; rfl
    rw [h3] at h2
    linear_combination -(αR : ℂ) * h1 + h2
  have hQα_eq : (((Q : ℝ) * αR - R : ℝ) : ℂ) =
      σ₁ (γ : E) * ((αR : ℂ) - σ₁ α) * (w₁ - w₂) := by
    have hR' : (R : ℂ) = (gR : ℂ) * (αR : ℂ) * ((zR : ℂ) ^ psi D) +
        σ₁ (γ : E) * σ₁ α * w₁ + σ₂ (γ : E) * σ₂ α * w₂ := by
      simpa only [hγα, map_mul, Complex.ofReal_mul, gR, αR] using hR_eq
    push_cast
    linear_combination (αR : ℂ) * hQ_eq - hR' + w₂ * hα_rel
  have hQβ_eq : (((Q : ℝ) * βR - S : ℝ) : ℂ) =
      σ₁ (γ : E) * ((βR : ℂ) - σ₁ β) * w₁ + σ₂ (γ : E) * ((βR : ℂ) - σ₂ β) * w₂ := by
    have hS' : (S : ℂ) = (gR : ℂ) * (βR : ℂ) * ((zR : ℂ) ^ psi D) +
        σ₁ (γ : E) * σ₁ β * w₁ + σ₂ (γ : E) * σ₂ β * w₂ := by
      simpa only [hγβ, map_mul, Complex.ofReal_mul, gR, βR] using hS_eq
    push_cast
    linear_combination (βR : ℂ) * hQ_eq - hS'
  refine ⟨hQ_dvd, hR_dvd, hQ_lo, hQ_hi, ?_, ?_⟩
  · have hnorm := congrArg (‖·‖) hQα_eq
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul] at hnorm
    rw [hnorm]
    calc ‖σ₁ (γ : E)‖ * ‖(αR : ℂ) - σ₁ α‖ * ‖w₁ - w₂‖
        ≤ ‖σ₁ (γ : E)‖ * ‖(αR : ℂ) - σ₁ α‖ * (K_diff * ε * ‖w₁‖) := by gcongr
      _ ≤ ‖σ₁ (γ : E)‖ * ‖(αR : ℂ) - σ₁ α‖ *
            (K_diff * ε * (Real.sqrt 2 * (zR ^ psi D) ^ (-1 / 2 : ℝ))) := by gcongr
      _ ≤ ‖σ₁ (γ : E)‖ * ‖(αR : ℂ) - σ₁ α‖ * (K_diff * ε *
            (Real.sqrt 2 * ((3 * gR / 2) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (-1 / 2 : ℝ)))) := by
          gcongr
      _ = (‖σ₁ (γ : E)‖ * ‖(αR : ℂ) - σ₁ α‖ * K_diff * Real.sqrt 2 *
            (3 * gR / 2) ^ (1 / 2 : ℝ)) * ε * (Q : ℝ) ^ (-1 / 2 : ℝ) := by ring
  · have hnorm := congrArg (‖·‖) hQβ_eq
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [hnorm]
    calc ‖σ₁ (γ : E) * ((βR : ℂ) - σ₁ β) * w₁ + σ₂ (γ : E) * ((βR : ℂ) - σ₂ β) * w₂‖
        ≤ ‖σ₁ (γ : E) * ((βR : ℂ) - σ₁ β) * w₁‖ + ‖σ₂ (γ : E) * ((βR : ℂ) - σ₂ β) * w₂‖ :=
          norm_add_le _ _
      _ = ‖σ₁ (γ : E)‖ * ‖(βR : ℂ) - σ₁ β‖ * ‖w₁‖ +
            ‖σ₂ (γ : E)‖ * ‖(βR : ℂ) - σ₂ β‖ * ‖w₂‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul]
      _ ≤ ‖σ₁ (γ : E)‖ * ‖(βR : ℂ) - σ₁ β‖ * (Real.sqrt 2 * (zR ^ psi D) ^ (-1 / 2 : ℝ)) +
            ‖σ₂ (γ : E)‖ * ‖(βR : ℂ) - σ₂ β‖ * (Real.sqrt 2 * (zR ^ psi D) ^ (-1 / 2 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hw₁_le (by positivity))
            (mul_le_mul_of_nonneg_left hw₂_le (by positivity))
      _ = (‖σ₁ (γ : E)‖ * ‖(βR : ℂ) - σ₁ β‖ + ‖σ₂ (γ : E)‖ * ‖(βR : ℂ) - σ₂ β‖) *
            Real.sqrt 2 * (zR ^ psi D) ^ (-1 / 2 : ℝ) := by ring
      _ ≤ (‖σ₁ (γ : E)‖ * ‖(βR : ℂ) - σ₁ β‖ + ‖σ₂ (γ : E)‖ * ‖(βR : ℂ) - σ₂ β‖) *
            Real.sqrt 2 * ((3 * gR / 2) ^ (1 / 2 : ℝ) * (Q : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr
      _ = ((‖σ₁ (γ : E)‖ * ‖(βR : ℂ) - σ₁ β‖ + ‖σ₂ (γ : E)‖ * ‖(βR : ℂ) - σ₂ β‖) *
            Real.sqrt 2 * (3 * gR / 2) ^ (1 / 2 : ℝ)) * (Q : ℝ) ^ (-1 / 2 : ℝ) := by ring

/-- Common-divisor reduction step shared by both cases of the effective cubic approximation
theorem: divides `(Q, R, S)` by `g = gcd(Q, R, S) ∣ G`, preserving `1 < Q'`, `D ∣ Q'`, `D ∣ R'`,
the simultaneous approximation inequalities, and the upper bound on `log Q'`. -/
private lemma gcd_reduce_triple {αR βR ε C₂ B : ℝ} {G D : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hC₂ : 0 < C₂) (hG : 0 < G)
    (hgcd_dvd : ∀ Q R S : ℤ, Q ≠ 0 → |(Q : ℝ) * αR - R| ≤ |(Q : ℝ)| ^ (-1 / 2 : ℝ) →
      |(Q : ℝ) * βR - S| ≤ C₂ * |(Q : ℝ)| ^ (-1 / 2 : ℝ) → Int.gcd Q (Int.gcd R S) ∣ G)
    {Q R S : ℤ} (hQ_gt : (G : ℤ) < Q)
    (hα : |(Q : ℝ) * αR - R| ≤ ε * (Q : ℝ) ^ (-1 / 2 : ℝ))
    (hβ : |(Q : ℝ) * βR - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ))
    (hGD_Q : ((G * D : ℕ) : ℤ) ∣ Q) (hGD_R : ((G * D : ℕ) : ℤ) ∣ R)
    (hlog : Real.log (Q : ℝ) ≤ B) :
    ∃ Q' R' S' : ℤ, 1 < Q' ∧ Int.gcd Q' (Int.gcd R' S') = 1 ∧
      |(Q' : ℝ) * αR - R'| ≤ ε * (Q' : ℝ) ^ (-1 / 2 : ℝ) ∧
      |(Q' : ℝ) * βR - S'| ≤ C₂ * (Q' : ℝ) ^ (-1 / 2 : ℝ) ∧
      (D : ℤ) ∣ Q' ∧ (D : ℤ) ∣ R' ∧ Real.log (Q' : ℝ) ≤ B := by
  have hQ_pos : 0 < Q := lt_trans (Int.natCast_pos.mpr hG) hQ_gt
  have hQR_pos : (0 : ℝ) < Q := Int.cast_pos.mpr hQ_pos
  set g : ℕ := Int.gcd Q (Int.gcd R S)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hQ_pos.ne')
  have hg_dvd_G : g ∣ G := hgcd_dvd Q R S hQ_pos.ne'
    (by rw [abs_of_pos hQR_pos]; exact hα.trans ((mul_le_mul_of_nonneg_right hε1
      (Real.rpow_nonneg hQR_pos.le _)).trans_eq (one_mul _))) (by rwa [abs_of_pos hQR_pos])
  obtain ⟨Q', hQ_eq⟩ := Int.gcd_dvd_left Q (Int.gcd R S)
  obtain ⟨R', hR_eq⟩ := (Int.gcd_dvd_right Q (Int.gcd R S)).trans (Int.gcd_dvd_left R S)
  obtain ⟨S', hS_eq⟩ := (Int.gcd_dvd_right Q (Int.gcd R S)).trans (Int.gcd_dvd_right R S)
  have hg_le_G : g ≤ G := Nat.le_of_dvd hG hg_dvd_G
  have hQ'_gt1 : 1 < Q' := by nlinarith
  have hQ'_pos : 0 < Q' := lt_trans zero_lt_one hQ'_gt1
  have hQ'R_pos : (0 : ℝ) < Q' := Int.cast_pos.mpr hQ'_pos
  have hgR_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
  have hcop : Int.gcd Q' (Int.gcd R' S') = 1 := by
    set g' : ℕ := Int.gcd Q' (Int.gcd R' S')
    have hdvd {X X' : ℤ} (hX : X = (g : ℤ) * X') (hd : (g' : ℤ) ∣ X') : g * g' ∣ X.natAbs := by
      rw [hX, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_dvd_mul_left g (Int.natCast_dvd.mp hd)
    have hle := Nat.le_of_dvd hg_pos (Nat.dvd_gcd
      (hdvd hQ_eq (Int.gcd_dvd_left Q' (Int.gcd R' S')))
      (Nat.dvd_gcd (hdvd hR_eq ((Int.gcd_dvd_right Q' _).trans (Int.gcd_dvd_left R' S')))
        (hdvd hS_eq ((Int.gcd_dvd_right Q' _).trans (Int.gcd_dvd_right R' S')))))
    have : 0 < g' := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hQ'_pos.ne')
    nlinarith
  have hdvd_cancel {X' : ℤ} (hGD : ((G * D : ℕ) : ℤ) ∣ (g : ℤ) * X') : (D : ℤ) ∣ X' := by
    obtain ⟨kG, rfl⟩ := hg_dvd_G
    have hmul : (g : ℤ) * ((kG * D : ℕ) : ℤ) ∣ (g : ℤ) * X' := by
      simpa [Nat.cast_mul, mul_assoc] using hGD
    exact (dvd_mul_left (D : ℤ) (kG : ℤ)).trans (by simpa [Nat.cast_mul] using
      (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hg_pos.ne')).mp hmul)
  have hshrink {T' : ℤ} {γ K : ℝ} (hK : 0 ≤ K) (hbd : |(((g : ℤ) * Q' : ℤ) : ℝ) * γ -
      ((g : ℤ) * T' : ℤ)| ≤ K * (((g : ℤ) * Q' : ℤ) : ℝ) ^ (-1 / 2 : ℝ)) :
      |(Q' : ℝ) * γ - T'| ≤ K * (Q' : ℝ) ^ (-1 / 2 : ℝ) := by
    have hg_le : (g : ℝ) ^ (-1 / 2 : ℝ) ≤ g := (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast hg_pos) (by norm_num)).trans (by exact_mod_cast hg_pos)
    refine le_of_mul_le_mul_left ?_ hgR_pos
    calc (g : ℝ) * |(Q' : ℝ) * γ - T'|
        = |(((g : ℤ) * Q' : ℤ) : ℝ) * γ - ((g : ℤ) * T' : ℤ)| := by
          push_cast; rw [show (g : ℝ) * (Q' : ℝ) * γ - (g : ℝ) * T' =
            (g : ℝ) * ((Q' : ℝ) * γ - T') by ring, abs_mul, abs_of_pos hgR_pos]
      _ ≤ K * ((g : ℝ) ^ (-1 / 2 : ℝ) * (Q' : ℝ) ^ (-1 / 2 : ℝ)) := by
          simpa [Int.cast_mul, Int.cast_natCast, Real.mul_rpow hgR_pos.le hQ'R_pos.le] using hbd
      _ ≤ K * ((g : ℝ) * (Q' : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr
      _ = (g : ℝ) * (K * (Q' : ℝ) ^ (-1 / 2 : ℝ)) := by ring
  have hQ'_le_Q : (Q' : ℝ) ≤ (Q : ℝ) := by
    rw [hQ_eq]; push_cast
    exact le_mul_of_one_le_left hQ'R_pos.le (by exact_mod_cast hg_pos)
  exact ⟨Q', R', S', hQ'_gt1, hcop,
    hshrink hε.le (by rwa [← hQ_eq, ← hR_eq]),
    hshrink hC₂.le (by rwa [← hQ_eq, ← hS_eq]),
    hdvd_cancel (hQ_eq ▸ hGD_Q), hdvd_cancel (hR_eq ▸ hGD_R),
    (Real.log_le_log hQ'R_pos hQ'_le_Q).trans hlog⟩

end SharedTraceFramework

/-! ### 2. Unique real embedding case (Theorem 1.5(a)) -/

section UniqueRealEffective

/-- Effective simultaneous divisibility approximation for a basis `(1, α, β)` of a real-embedded
cubic number field `E` with a unique real infinite place (`nrRealPlaces E = 1`): there exist
constants `C₂, C₃ > 0` depending only on `α` and `β` such that for every `0 < ε ≤ 1` and every
positive integer `D`, some primitive triple `(Q, R, S)` with `Q > 1` satisfies
`|Q α - R| ≤ ε Q ^ (-1 / 2)`, `|Q β - S| ≤ C₂ Q ^ (-1 / 2)`, `D ∣ Q`, `D ∣ R`, and
`log Q ≤ C₃ ε⁻¹ ψ(D)`. -/
theorem theorem_1_5_a {E : Type*} [Field E] [NumberField E] [Algebra E ℝ]
    (hdeg : Module.finrank ℚ E = 3) (hr1 : NumberField.InfinitePlace.nrRealPlaces E = 1)
    {α β : E} (hbasis : LinearIndependent ℚ ![1, α, β]) :
    ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ D : ℕ, 0 < D →
        ∃ Q R S : ℤ, 1 < Q ∧ Int.gcd Q (Int.gcd R S) = 1 ∧
          |(Q : ℝ) * algebraMap E ℝ α - R| ≤ ε * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
          |(Q : ℝ) * algebraMap E ℝ β - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
          (D : ℤ) ∣ Q ∧ (D : ℤ) ∣ R ∧ Real.log (Q : ℝ) ≤ C₃ * ε⁻¹ * (psi D : ℝ) := by
  obtain ⟨γ, γα, γβ, hγ_pos, hγα, hγβ, htrγ, htrγα, -⟩ :=
    exists_cubic_trace_zero_multiplier hdeg hbasis
  obtain ⟨η, σ, hη_gt, -, -, -, htr_sum, hη_prod, -⟩ :=
    exists_uniqueReal_cubic_unit_and_embedding hdeg hr1 hbasis
  set αR : ℝ := algebraMap E ℝ α
  set βR : ℝ := algebraMap E ℝ β
  set gR : ℝ := algebraMap E ℝ (γ : E)
  set ηR : ℝ := algebraMap E ℝ ((η : 𝓞 E) : E)
  have hη_pos : 0 < ηR := zero_lt_one.trans hη_gt
  have hlogη_pos : 0 < Real.log ηR := Real.log_pos hη_gt
  let σ₁ : E →+* ℂ := σ.toRingHom
  let σ₂ : E →+* ℂ := NumberField.ComplexEmbedding.conjugate σ.toRingHom
  have htr_sum' : ∀ x : E, (Algebra.trace ℚ E x : ℂ) = (algebraMap E ℝ x : ℂ) + σ₁ x + σ₂ x :=
    fun x ↦ htr_sum x
  have hnorm_η_pow : ∀ k : ℕ,
      |algebraMap E ℝ (((η ^ k : (𝓞 E)ˣ) : 𝓞 E) : E)| *
        ‖σ₁ (((η ^ k : (𝓞 E)ˣ) : 𝓞 E) : E)‖ * ‖σ₂ (((η ^ k : (𝓞 E)ˣ) : 𝓞 E) : E)‖ = 1 := by
    intro k
    have hcoe : (((η ^ k : (𝓞 E)ˣ) : 𝓞 E) : E) = ((η : 𝓞 E) : E) ^ k := by push_cast; rfl
    rw [hcoe, map_pow, map_pow, map_pow, abs_pow, norm_pow, norm_pow,
      show ‖σ₂ ((η : 𝓞 E) : E)‖ = ‖σ₁ ((η : 𝓞 E) : E)‖ by
        change ‖star (σ ((η : 𝓞 E) : E))‖ = ‖σ ((η : 𝓞 E) : E)‖; exact norm_star _,
      abs_of_pos hη_pos, ← mul_pow, ← mul_pow, mul_assoc, ← sq]
    change (ηR * ‖σ ((η : 𝓞 E) : E)‖ ^ 2) ^ k = 1
    rw [hη_prod, one_pow]
  set K_diff : ℝ := 2 * Real.pi
  have hK_diff : 0 < K_diff := by positivity
  set C_α_raw : ℝ := ‖σ₁ (γ : E)‖ * ‖(αR : ℂ) - σ₁ α‖ * K_diff * Real.sqrt 2 *
    (3 * gR / 2) ^ (1 / 2 : ℝ)
  set C_β_raw : ℝ := (‖σ₁ (γ : E)‖ * ‖(βR : ℂ) - σ₁ β‖ + ‖σ₂ (γ : E)‖ * ‖(βR : ℂ) - σ₂ β‖) *
    Real.sqrt 2 * (3 * gR / 2) ^ (1 / 2 : ℝ)
  set C_α : ℝ := max 1 C_α_raw
  set C₂ : ℝ := max 1 C_β_raw
  have hC_α : 0 < C_α := lt_max_of_lt_left zero_lt_one
  have hC₂ : 0 < C₂ := lt_max_of_lt_left zero_lt_one
  have hBad : IsSimultaneouslyBadlyApproximable αR βR :=
    isSimultaneouslyBadlyApproximable_of_cubic_basis hdeg hbasis
  obtain ⟨G, hG_pos, hgcd_dvd⟩ := lemma_2_3_gcd_dvd hBad hC₂
  set B_γ : ℝ := 4 * Real.sqrt 2 * max ‖σ₁ (γ : E)‖ ‖σ₂ (γ : E)‖ / gR
  obtain ⟨D₁, hD₁⟩ := pow_unbounded_of_one_lt (max B_γ (4 * ((G : ℝ) + 1) / gR)) hη_gt
  set D_mult : ℕ := max 1 D₁
  have hD_mult_pos : 0 < D_mult := lt_max_of_lt_left Nat.zero_lt_one
  set scale_ε : ℝ := max C_α (2 * K_diff)
  have hscale_ε : 1 ≤ scale_ε := le_max_of_le_left (le_max_left 1 C_α_raw)
  have hscale_ε_pos : 0 < scale_ε := zero_lt_one.trans_le hscale_ε
  set C_log0 : ℝ := max 0 (Real.log (3 * gR / 2))
  set C₃ : ℝ := C_log0 + (scale_ε + 1) * (psi (D_mult * G) : ℝ) * Real.log ηR
  have hC₃ : 0 < C₃ := by
    have hpsi_pos : (0 : ℝ) < psi (D_mult * G) :=
      Nat.cast_pos.mpr (psi_pos (Nat.mul_pos hD_mult_pos hG_pos))
    have h1 : 0 < (scale_ε + 1) * (psi (D_mult * G) : ℝ) * Real.log ηR := by positivity
    linarith [le_max_left 0 (Real.log (3 * gR / 2))]
  refine ⟨C₂, C₃, hC₂, hC₃, fun ε hε hε1 D hD ↦ ?_⟩
  set D' : ℕ := D_mult * G * D
  have hD'_pos : 0 < D' := Nat.mul_pos (Nat.mul_pos hD_mult_pos hG_pos) hD
  have hD'_ge : D_mult ≤ D' := by
    have : 1 ≤ G * D := Nat.mul_pos hG_pos hD
    simpa [D', mul_assoc] using Nat.le_mul_of_pos_right D_mult this
  have hε'_pos : 0 < ε / scale_ε := div_pos hε hscale_ε_pos
  set N : ℕ := Nat.ceil ((ε / scale_ε)⁻¹)
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (inv_pos.mpr hε'_pos)
  set z : ℂ := σ₁ ((η : 𝓞 E) : E)
  have hz_norm_pos : 0 < ‖z‖ := by
    by_contra h0
    have hz0 : ‖σ ((η : 𝓞 E) : E)‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg z)
    rw [hz0] at hη_prod; norm_num at hη_prod
  set τ : ℝ := Complex.arg z
  have hz_polar : z = (‖z‖ : ℂ) * Complex.exp ((τ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  set θ₀ : ℝ := (psi D' : ℝ) * τ / Real.pi
  obtain ⟨m, hm_pos, hm_le, hm_dir⟩ := Real.exists_nat_abs_mul_sub_round_le θ₀ hN_pos
  set ζ : (𝓞 E)ˣ := η ^ m
  have hζ_coe : ((ζ : 𝓞 E) : E) = ((η : 𝓞 E) : E) ^ m := by rfl
  have hζR : algebraMap E ℝ ((ζ : 𝓞 E) : E) = ηR ^ m := by rw [hζ_coe, map_pow]
  have hζ_ge : ηR ≤ algebraMap E ℝ ((ζ : 𝓞 E) : E) := by
    rw [hζR]
    calc ηR = ηR ^ 1 := (pow_one ηR).symm
      _ ≤ ηR ^ m := pow_le_pow_right₀ hη_gt.le hm_pos
  have hKε : K_diff * (ε / scale_ε) ≤ 1 / 2 := by
    have h1 : 2 * K_diff ≤ scale_ε := le_max_right C_α (2 * K_diff)
    have h2 : K_diff * ε ≤ (1 / 2 : ℝ) * scale_ε := by nlinarith
    rw [mul_div_assoc', div_le_iff₀ hscale_ε_pos]; linarith
  have hdiff_unit :
      ‖σ₁ (((ζ : 𝓞 E) : E) ^ psi D') - σ₂ (((ζ : 𝓞 E) : E) ^ psi D')‖ ≤
        K_diff * (ε / scale_ε) * ‖σ₁ (((ζ : 𝓞 E) : E) ^ psi D')‖ := by
    set k : ℕ := m * psi D'
    have hpow_σ₁ : σ₁ (((ζ : 𝓞 E) : E) ^ psi D') = z ^ k := by
      rw [hζ_coe, ← pow_mul, map_pow]
    have hpow_σ₂ : σ₂ (((ζ : 𝓞 E) : E) ^ psi D') = star (z ^ k) := by
      change star (σ₁ (((ζ : 𝓞 E) : E) ^ psi D')) = _
      rw [hpow_σ₁]
    rw [hpow_σ₁, hpow_σ₂]
    have hzk : z ^ k = ((‖z‖ ^ k : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (τ : ℂ) * Complex.I) := by
      calc z ^ k
          = ((‖z‖ : ℂ) * Complex.exp ((τ : ℂ) * Complex.I)) ^ k := by rw [← hz_polar]
        _ = ((‖z‖ ^ k : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (τ : ℂ) * Complex.I) := by
            rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
            congr 1; congr 1; ring
    have hstar_zk : star (z ^ k) =
        ((‖z‖ ^ k : ℝ) : ℂ) * Complex.exp (-((k : ℂ) * (τ : ℂ) * Complex.I)) := by
      rw [hzk, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [Complex.conj_ofReal, Complex.conj_I]
    have hsub_eq : z ^ k - star (z ^ k) =
        ((‖z‖ ^ k : ℝ) : ℂ) * Complex.exp (-((k : ℂ) * (τ : ℂ) * Complex.I)) *
          (Complex.exp (2 * Real.pi * ((m : ℝ) * θ₀) * Complex.I) - 1) := by
      have hexp : (2 * Real.pi * ((m : ℝ) * θ₀) * Complex.I : ℂ) =
          (k : ℂ) * (τ : ℂ) * Complex.I - (-((k : ℂ) * (τ : ℂ) * Complex.I)) := by
        simp only [θ₀, k]; push_cast
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hpi]; ring
      rw [hstar_zk, hzk, hexp, Complex.exp_sub, mul_sub_one,
        mul_assoc ((‖z‖ ^ k : ℝ) : ℂ), mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
    rw [hsub_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos hz_norm_pos k),
      show -((k : ℂ) * (τ : ℂ) * Complex.I) = (((-(k : ℝ) * τ : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow]
    have hdist_le : Real.distInt ((m : ℝ) * θ₀) ≤ ε / scale_ε := by
      rw [Real.distInt_def]
      calc |(m : ℝ) * θ₀ - round ((m : ℝ) * θ₀)|
          ≤ 1 / ((N : ℝ) + 1) := hm_dir
        _ ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le (Nat.cast_pos.mpr hN_pos) (by linarith)
        _ ≤ ε / scale_ε := by
            rw [one_div, inv_le_comm₀ (Nat.cast_pos.mpr hN_pos) hε'_pos]
            exact Nat.le_ceil _
    have hne : ‖Complex.exp (2 * Real.pi * ((m : ℝ) * θ₀) * Complex.I) - 1‖ ≤
        K_diff * Real.distInt ((m : ℝ) * θ₀) := by
      simpa [K_diff, Complex.ofReal_mul, Complex.ofReal_natCast] using
        norm_exp_two_pi_mul_I_sub_one_le ((m : ℝ) * θ₀)
    calc ‖z‖ ^ k * ‖Complex.exp (2 * Real.pi * ((m : ℝ) * θ₀) * Complex.I) - 1‖
        ≤ ‖z‖ ^ k * (K_diff * Real.distInt ((m : ℝ) * θ₀)) :=
          mul_le_mul_of_nonneg_left hne (by positivity)
      _ ≤ ‖z‖ ^ k * (K_diff * (ε / scale_ε)) := by gcongr
      _ = K_diff * (ε / scale_ε) * ‖z‖ ^ k := by ring
  have hη_pow_D' : max B_γ (4 * ((G : ℝ) + 1) / gR) < ηR ^ psi D' := by
    have hD₁_le : D₁ ≤ psi D' := (le_max_right 1 D₁).trans (hD'_ge.trans (le_psi D'))
    exact hD₁.trans_le (pow_le_pow_right₀ hη_gt.le hD₁_le)
  have hD'_large : B_γ ≤ ηR ^ ((3 : ℝ) * (psi D' : ℝ) / 2) := by
    calc B_γ ≤ max B_γ (4 * ((G : ℝ) + 1) / gR) := le_max_left _ _
      _ ≤ ηR ^ psi D' := hη_pow_D'.le
      _ = ηR ^ (psi D' : ℝ) := (Real.rpow_natCast ηR (psi D')).symm
      _ ≤ ηR ^ ((3 : ℝ) * (psi D' : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hη_gt.le
            (by linarith [Nat.cast_nonneg (α := ℝ) (psi D')])
  have htr_res := trace_approx_of_unit hdeg hγ_pos hγα hγβ htrγ htrγα σ₁ σ₂ htr_sum'
    (ζ := ζ) (hnorm_η_pow m) hη_gt hK_diff hε'_pos hKε hD'_pos hζ_ge hdiff_unit hD'_large
  dsimp only at htr_res
  obtain ⟨hD'_Q, hD'_R, hQ_lo, hQ_hi, hα_bd, hβ_bd⟩ := htr_res
  set Q : ℤ := Algebra.trace ℤ (𝓞 E) (γ * (ζ : 𝓞 E) ^ psi D')
  set R : ℤ := Algebra.trace ℤ (𝓞 E) (γα * (ζ : 𝓞 E) ^ psi D')
  set S : ℤ := Algebra.trace ℤ (𝓞 E) (γβ * (ζ : 𝓞 E) ^ psi D')
  have hQ_gt_G : (G : ℤ) < Q := by
    have hG1 : 4 * ((G : ℝ) + 1) / gR < ηR ^ psi D' :=
      (le_max_right _ _).trans_lt hη_pow_D'
    have hG2 : 2 * ((G : ℝ) + 1) < gR * ηR ^ psi D' / 2 := by
      have := (div_lt_iff₀ hγ_pos).mp hG1; linarith
    have hpow_le : ηR ^ psi D' ≤ (algebraMap E ℝ ((ζ : 𝓞 E) : E)) ^ psi D' :=
      pow_le_pow_left₀ hη_pos.le hζ_ge (psi D')
    have hQR_gt : (G : ℝ) < (Q : ℝ) := by nlinarith
    exact_mod_cast hQR_gt
  have hQ_pos_R : (0 : ℝ) < (Q : ℝ) :=
    Int.cast_pos.mpr (lt_trans (Int.natCast_pos.mpr hG_pos) hQ_gt_G)
  have hα_final : |(Q : ℝ) * αR - R| ≤ ε * (Q : ℝ) ^ (-1 / 2 : ℝ) := by
    have h1 : C_α_raw / scale_ε ≤ 1 := by
      rw [div_le_one hscale_ε_pos]
      exact (le_max_right 1 C_α_raw).trans (le_max_left C_α (2 * K_diff))
    calc |(Q : ℝ) * αR - R|
        ≤ C_α_raw * (ε / scale_ε) * (Q : ℝ) ^ (-1 / 2 : ℝ) := hα_bd
      _ = (C_α_raw / scale_ε) * ε * (Q : ℝ) ^ (-1 / 2 : ℝ) := by ring
      _ ≤ 1 * ε * (Q : ℝ) ^ (-1 / 2 : ℝ) := by gcongr
      _ = ε * (Q : ℝ) ^ (-1 / 2 : ℝ) := by ring
  have hβ_final : |(Q : ℝ) * βR - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ) :=
    hβ_bd.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_β_raw)
      (Real.rpow_nonneg (Int.cast_nonneg (lt_trans (Int.natCast_pos.mpr hG_pos) hQ_gt_G).le) _))
  have hGD_dvd_D' : ((G * D : ℕ) : ℤ) ∣ (D' : ℤ) := by
    refine Int.natCast_dvd_natCast.mpr ⟨D_mult, ?_⟩
    simp only [D']; ring
  have hlog_Q : Real.log (Q : ℝ) ≤ C₃ * ε⁻¹ * (psi D : ℝ) := by
    have hQ_pos_R : (0 : ℝ) < (Q : ℝ) :=
      Int.cast_pos.mpr (lt_trans (Int.natCast_pos.mpr hG_pos) hQ_gt_G)
    have h3g : 0 < 3 * gR / 2 := by linarith
    have hQ_hi' : (Q : ℝ) ≤ (3 * gR / 2) * ηR ^ (m * psi D') := by
      rw [hζR, ← pow_mul] at hQ_hi; linarith
    have hm_ub : (m : ℝ) ≤ (scale_ε + 1) * ε⁻¹ := by
      have hN_lt : (N : ℝ) < (ε / scale_ε)⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr hε'_pos.le)
      have h1 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
      have hinv : (ε / scale_ε)⁻¹ = scale_ε * ε⁻¹ := by rw [inv_div, div_eq_mul_inv]
      calc (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm_le
        _ ≤ scale_ε * ε⁻¹ + 1 := by linarith
        _ ≤ scale_ε * ε⁻¹ + ε⁻¹ := by linarith
        _ = (scale_ε + 1) * ε⁻¹ := by ring
    have hpsi_ub : (psi D' : ℝ) ≤ (psi (D_mult * G) : ℝ) * (psi D : ℝ) := by
      exact_mod_cast psi_mul_le (Nat.mul_pos hD_mult_pos hG_pos) hD
    have h1_le : (1 : ℝ) ≤ ε⁻¹ * (psi D : ℝ) :=
      one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hε).mpr hε1)
        (by exact_mod_cast psi_pos hD)
    calc Real.log (Q : ℝ)
        ≤ Real.log ((3 * gR / 2) * ηR ^ (m * psi D')) := Real.log_le_log hQ_pos_R hQ_hi'
      _ = Real.log (3 * gR / 2) + ((m * psi D' : ℕ) : ℝ) * Real.log ηR := by
          rw [Real.log_mul h3g.ne' (pow_pos hη_pos _).ne', Real.log_pow]
      _ ≤ C_log0 + (m : ℝ) * (psi D' : ℝ) * Real.log ηR := by
          push_cast; linarith [le_max_right 0 (Real.log (3 * gR / 2))]
      _ ≤ C_log0 * (ε⁻¹ * (psi D : ℝ)) +
            ((scale_ε + 1) * ε⁻¹) * ((psi (D_mult * G) : ℝ) * (psi D : ℝ)) * Real.log ηR := by
          have hC0_nn : 0 ≤ C_log0 := le_max_left _ _
          have h1 := le_mul_of_one_le_right hC0_nn h1_le
          have h2 : (m : ℝ) * (psi D' : ℝ) * Real.log ηR ≤
              ((scale_ε + 1) * ε⁻¹) * ((psi (D_mult * G) : ℝ) * (psi D : ℝ)) * Real.log ηR := by
            gcongr
          linarith
      _ = C₃ * ε⁻¹ * (psi D : ℝ) := by simp only [C₃]; ring
  exact gcd_reduce_triple hε hε1 hC₂ hG_pos hgcd_dvd hQ_gt_G hα_final hβ_final
    (hGD_dvd_D'.trans hD'_Q) (hGD_dvd_D'.trans hD'_R) hlog_Q

end UniqueRealEffective

/-! ### 3. Totally real case (Theorem 1.5(b)) -/

section TotallyRealEffective

/-- Dirichlet construction `(3.14)–(3.18)` of a dominant unit `ζ = ε₁ ^ m₁ * ε₂ ^ m₂` in a totally
real cubic field `E`: balances the conjugate embeddings `σ₁(ζ^{ψ(D')})` and `σ₂(ζ^{ψ(D')})` while
controlling `log ζ` from both sides. -/
private lemma exists_totallyReal_dirichlet_unit {E : Type*} [Field E] [NumberField E] [Algebra E ℝ]
    {ε₁ ε₂ : (𝓞 E)ˣ} {σ₁ σ₂ : E →ₐ[ℚ] ℝ}
    (hε₁_gt : 1 < algebraMap E ℝ ((ε₁ : 𝓞 E) : E))
    (hε₂_gt : 1 < algebraMap E ℝ ((ε₂ : 𝓞 E) : E))
    (hσ₁_ε₁ : 0 < σ₁ ((ε₁ : 𝓞 E) : E)) (hσ₂_ε₁ : 0 < σ₂ ((ε₁ : 𝓞 E) : E))
    (hσ₁_ε₂ : 0 < σ₁ ((ε₂ : 𝓞 E) : E)) (hσ₂_ε₂ : 0 < σ₂ ((ε₂ : 𝓞 E) : E))
    (hsum_ε₁ : Real.log (algebraMap E ℝ ((ε₁ : 𝓞 E) : E)) +
      Real.log (σ₁ ((ε₁ : 𝓞 E) : E)) + Real.log (σ₂ ((ε₁ : 𝓞 E) : E)) = 0)
    (hsum_ε₂ : Real.log (algebraMap E ℝ ((ε₂ : 𝓞 E) : E)) +
      Real.log (σ₁ ((ε₂ : 𝓞 E) : E)) + Real.log (σ₂ ((ε₂ : 𝓞 E) : E)) = 0)
    {L₁ L₂ Δ_log M : ℝ}
    (hL₁_def : L₁ = Real.log (σ₁ ((ε₁ : 𝓞 E) : E)) - Real.log (σ₂ ((ε₁ : 𝓞 E) : E)))
    (hL₂_def : L₂ = Real.log (σ₁ ((ε₂ : 𝓞 E) : E)) - Real.log (σ₂ ((ε₂ : 𝓞 E) : E)))
    (hL₂_ne : L₂ ≠ 0)
    (hΔ_def : Δ_log = Real.log (algebraMap E ℝ ((ε₁ : 𝓞 E) : E)) * Real.log (σ₁ ((ε₂ : 𝓞 E) : E)) -
      Real.log (algebraMap E ℝ ((ε₂ : 𝓞 E) : E)) * Real.log (σ₁ ((ε₁ : 𝓞 E) : E)))
    (hΔ_ne : Δ_log ≠ 0) (hM_def : M = |Δ_log / L₂|)
    {D' : ℕ} (hD'_pos : 0 < D') {ε' : ℝ} (hε'_pos : 0 < ε') (hε'_le1 : ε' ≤ 1)
    (hL₂_eps : |L₂| * ε' ≤ 1)
    (hlog_div : Real.log (algebraMap E ℝ ((ε₂ : 𝓞 E) : E)) / (psi D' : ℝ) ≤ M) :
    let σ₁C : E →+* ℂ := Complex.ofRealHom.comp σ₁.toRingHom
    let σ₂C : E →+* ℂ := Complex.ofRealHom.comp σ₂.toRingHom
    ∃ ζ : (𝓞 E)ˣ, 0 < algebraMap E ℝ ((ζ : 𝓞 E) : E) ∧
      Real.exp M ≤ algebraMap E ℝ ((ζ : 𝓞 E) : E) ∧
      Real.log (algebraMap E ℝ ((ζ : 𝓞 E) : E)) ≤
        3 * M * (Nat.ceil ((psi D' : ℝ) / ε') : ℝ) ∧
      ‖σ₁C (((ζ : 𝓞 E) : E) ^ psi D') - σ₂C (((ζ : 𝓞 E) : E) ^ psi D')‖ ≤
        (2 * |L₂|) * ε' * ‖σ₁C (((ζ : 𝓞 E) : E) ^ psi D')‖ := by
  intro σ₁C σ₂C
  set e₁ : ℝ := algebraMap E ℝ ((ε₁ : 𝓞 E) : E)
  set e₂ : ℝ := algebraMap E ℝ ((ε₂ : 𝓞 E) : E)
  have he₁_pos : 0 < e₁ := zero_lt_one.trans hε₁_gt
  have he₂_pos : 0 < e₂ := zero_lt_one.trans hε₂_gt
  have hlog_e₂_pos : 0 < Real.log e₂ := Real.log_pos hε₂_gt
  have hM_pos : 0 < M := by rw [hM_def]; exact abs_pos.mpr (div_ne_zero hΔ_ne hL₂_ne)
  have hL₁_eq : L₁ = 2 * Real.log (σ₁ ((ε₁ : 𝓞 E) : E)) + Real.log e₁ := by
    rw [hL₁_def]; linarith [hsum_ε₁]
  have hL₂_eq : L₂ = 2 * Real.log (σ₁ ((ε₂ : 𝓞 E) : E)) + Real.log e₂ := by
    rw [hL₂_def]; linarith [hsum_ε₂]
  have hpsiD'_pos : (0 : ℝ) < psi D' := Nat.cast_pos.mpr (psi_pos hD'_pos)
  set N : ℕ := Nat.ceil ((psi D' : ℝ) / ε')
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (div_pos hpsiD'_pos hε'_pos)
  obtain ⟨m₁_nat, hm₁_pos, hm₁_le, hdir⟩ := Real.exists_nat_abs_mul_sub_round_le (L₁ / L₂) hN_pos
  set m₁_raw : ℤ := (m₁_nat : ℤ)
  set m₂_raw : ℤ := -round ((m₁_nat : ℝ) * (L₁ / L₂))
  have hdir_lin : |(m₁_raw : ℝ) * L₁ + (m₂_raw : ℝ) * L₂| ≤ |L₂| * (ε' / (psi D' : ℝ)) := by
    have hfac : (m₁_raw : ℝ) * L₁ + (m₂_raw : ℝ) * L₂ =
        L₂ * ((m₁_nat : ℝ) * (L₁ / L₂) - round ((m₁_nat : ℝ) * (L₁ / L₂))) := by
      simp only [m₁_raw, m₂_raw, Int.cast_natCast, Int.cast_neg]
      field_simp [hL₂_ne]; ring
    rw [hfac, abs_mul]
    have hinv_le : 1 / ((N : ℝ) + 1) ≤ ε' / (psi D' : ℝ) := by
      calc 1 / ((N : ℝ) + 1)
          ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le (Nat.cast_pos.mpr hN_pos) (by linarith)
        _ ≤ 1 / ((psi D' : ℝ) / ε') :=
            one_div_le_one_div_of_le (div_pos hpsiD'_pos hε'_pos) (Nat.le_ceil _)
        _ = ε' / (psi D' : ℝ) := one_div_div _ _
    exact mul_le_mul_of_nonneg_left (hdir.trans hinv_le) (abs_nonneg L₂)
  set sgn : ℤ := if 0 < Δ_log / L₂ then 1 else -1
  set m₁ : ℤ := sgn * m₁_raw
  set m₂ : ℤ := sgn * m₂_raw
  have hsgn_abs : |(sgn : ℝ)| = 1 := by
    by_cases h : 0 < Δ_log / L₂ <;> simp [sgn, h]
  have hm₁_abs : |(m₁ : ℝ)| = (m₁_nat : ℝ) := by
    simp only [m₁, m₁_raw, Int.cast_mul, Int.cast_natCast, abs_mul, hsgn_abs, one_mul]
    exact abs_of_pos (Nat.cast_pos (α := ℝ).mpr hm₁_pos)
  have hm₁_sign : (Δ_log / L₂) * (m₁ : ℝ) = M * |(m₁ : ℝ)| := by
    rw [hm₁_abs, hM_def]
    by_cases h : 0 < Δ_log / L₂
    · simp only [m₁, m₁_raw, sgn, h, ite_true, one_mul, Int.cast_natCast, abs_of_pos h]
    · have hlt : Δ_log / L₂ < 0 := lt_of_le_of_ne (not_lt.mp h) (div_ne_zero hΔ_ne hL₂_ne)
      simp only [m₁, m₁_raw, sgn, h, ite_false, Int.cast_mul, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, abs_of_neg hlt]
      ring
  have hδ_bound : |(m₁ : ℝ) * L₁ + (m₂ : ℝ) * L₂| ≤ |L₂| * (ε' / (psi D' : ℝ)) := by
    have hfac : (m₁ : ℝ) * L₁ + (m₂ : ℝ) * L₂ =
        (sgn : ℝ) * ((m₁_raw : ℝ) * L₁ + (m₂_raw : ℝ) * L₂) := by
      simp only [m₁, m₂, Int.cast_mul]; ring
    rw [hfac, abs_mul, hsgn_abs, one_mul]; exact hdir_lin
  set ζ : (𝓞 E)ˣ := ε₁ ^ m₁ * ε₂ ^ m₂
  have hzpow_real (ρ : E →+* ℝ) (u : (𝓞 E)ˣ) (k : ℤ) :
      ρ (((u ^ k : (𝓞 E)ˣ) : 𝓞 E) : E) = (ρ ((u : 𝓞 E) : E)) ^ k := by
    change ρ (algebraMap (𝓞 E) E ↑(u ^ k)) = _
    rw [NumberField.Units.coe_zpow, map_zpow₀]
  have hζ_val (ρ : E →+* ℝ) :
      ρ ((ζ : 𝓞 E) : E) = (ρ ((ε₁ : 𝓞 E) : E)) ^ m₁ * (ρ ((ε₂ : 𝓞 E) : E)) ^ m₂ := by
    have hcoe : ((ζ : 𝓞 E) : E) =
        (((ε₁ ^ m₁ : (𝓞 E)ˣ) : 𝓞 E) : E) * (((ε₂ ^ m₂ : (𝓞 E)ˣ) : 𝓞 E) : E) := by
      simp [ζ]
    rw [hcoe, map_mul, hzpow_real, hzpow_real]
  have hζR_pos : 0 < algebraMap E ℝ ((ζ : 𝓞 E) : E) := by
    rw [hζ_val]; exact mul_pos (zpow_pos he₁_pos m₁) (zpow_pos he₂_pos m₂)
  have hσ₁ζ_pos : 0 < σ₁ ((ζ : 𝓞 E) : E) := by
    change 0 < σ₁.toRingHom ((ζ : 𝓞 E) : E)
    rw [hζ_val]; exact mul_pos (zpow_pos hσ₁_ε₁ m₁) (zpow_pos hσ₁_ε₂ m₂)
  have hσ₂ζ_pos : 0 < σ₂ ((ζ : 𝓞 E) : E) := by
    change 0 < σ₂.toRingHom ((ζ : 𝓞 E) : E)
    rw [hζ_val]; exact mul_pos (zpow_pos hσ₂_ε₁ m₁) (zpow_pos hσ₂_ε₂ m₂)
  have hlog_ζR : Real.log (algebraMap E ℝ ((ζ : 𝓞 E) : E)) =
      (m₁ : ℝ) * Real.log e₁ + (m₂ : ℝ) * Real.log e₂ := by
    rw [hζ_val, Real.log_mul (zpow_pos he₁_pos m₁).ne' (zpow_pos he₂_pos m₂).ne',
      Real.log_zpow, Real.log_zpow]
  have hlog_id_316 : (m₁ : ℝ) * Real.log e₁ + (m₂ : ℝ) * Real.log e₂ =
      2 * (Δ_log / L₂) * (m₁ : ℝ) +
        (((m₁ : ℝ) * L₁ + (m₂ : ℝ) * L₂) / L₂) * Real.log e₂ := by
    have hnum : Real.log e₁ * L₂ - L₁ * Real.log e₂ = 2 * Δ_log := by
      rw [hL₁_eq, hL₂_eq, hΔ_def]; ring
    field_simp [hL₂_ne]
    linear_combination (m₁ : ℝ) * hnum
  have hm₁_ge1 : (1 : ℝ) ≤ |(m₁ : ℝ)| := by rw [hm₁_abs]; exact_mod_cast hm₁_pos
  have herr_316 : |(((m₁ : ℝ) * L₁ + (m₂ : ℝ) * L₂) / L₂) * Real.log e₂| ≤ M * |(m₁ : ℝ)| := by
    rw [abs_mul, abs_div, abs_of_pos hlog_e₂_pos]
    calc |(m₁ : ℝ) * L₁ + (m₂ : ℝ) * L₂| / |L₂| * Real.log e₂
        ≤ (|L₂| * (ε' / (psi D' : ℝ))) / |L₂| * Real.log e₂ := by gcongr
      _ = ε' * (Real.log e₂ / (psi D' : ℝ)) := by
          field_simp [(abs_pos.mpr hL₂_ne).ne']
      _ ≤ 1 * M := mul_le_mul hε'_le1 hlog_div (by positivity) zero_le_one
      _ = M := one_mul M
      _ ≤ M * |(m₁ : ℝ)| := le_mul_of_one_le_right hM_pos.le hm₁_ge1
  have hlog_ζ_lo : M ≤ Real.log (algebraMap E ℝ ((ζ : 𝓞 E) : E)) := by
    rw [hlog_ζR, hlog_id_316, mul_assoc, hm₁_sign]
    have h1 := (abs_le.mp herr_316).1
    nlinarith
  have hlog_ζ_hi : Real.log (algebraMap E ℝ ((ζ : 𝓞 E) : E)) ≤ 3 * M * (N : ℝ) := by
    have hhi1 : Real.log (algebraMap E ℝ ((ζ : 𝓞 E) : E)) ≤ 3 * M * (m₁_nat : ℝ) := by
      rw [hlog_ζR, hlog_id_316, mul_assoc, hm₁_sign, hm₁_abs]
      have h1 := (abs_le.mp herr_316).2
      rw [hm₁_abs] at h1
      linarith
    have hm₁_N : (m₁_nat : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm₁_le
    exact hhi1.trans (mul_le_mul_of_nonneg_left hm₁_N (by positivity))
  have hζ_ge : Real.exp M ≤ algebraMap E ℝ ((ζ : 𝓞 E) : E) := by
    simpa [Real.exp_log hζR_pos] using Real.exp_le_exp.mpr hlog_ζ_lo
  have hdiff_unit :
      ‖σ₁C (((ζ : 𝓞 E) : E) ^ psi D') - σ₂C (((ζ : 𝓞 E) : E) ^ psi D')‖ ≤
        (2 * |L₂|) * ε' * ‖σ₁C (((ζ : 𝓞 E) : E) ^ psi D')‖ := by
    set x : ℝ := (psi D' : ℝ) * ((m₁ : ℝ) * L₁ + (m₂ : ℝ) * L₂)
    have hx_abs : |x| ≤ |L₂| * ε' := by
      rw [abs_mul, abs_of_pos hpsiD'_pos]
      calc (psi D' : ℝ) * |(m₁ : ℝ) * L₁ + (m₂ : ℝ) * L₂|
          ≤ (psi D' : ℝ) * (|L₂| * (ε' / (psi D' : ℝ))) := by gcongr
        _ = |L₂| * ε' := by field_simp [hpsiD'_pos.ne']
    have hx_le1 : |x| ≤ 1 := hx_abs.trans hL₂_eps
    have hlog_ratio : Real.log (σ₂ ((ζ : 𝓞 E) : E) ^ psi D') -
        Real.log (σ₁ ((ζ : 𝓞 E) : E) ^ psi D') = -x := by
      rw [Real.log_pow, Real.log_pow]
      have h1 : Real.log (σ₁ ((ζ : 𝓞 E) : E)) =
          (m₁ : ℝ) * Real.log (σ₁ ((ε₁ : 𝓞 E) : E)) +
            (m₂ : ℝ) * Real.log (σ₁ ((ε₂ : 𝓞 E) : E)) := by
        change Real.log (σ₁.toRingHom ((ζ : 𝓞 E) : E)) = _
        rw [hζ_val]
        change Real.log (σ₁ ((ε₁ : 𝓞 E) : E) ^ m₁ * σ₁ ((ε₂ : 𝓞 E) : E) ^ m₂) = _
        rw [Real.log_mul (zpow_pos hσ₁_ε₁ m₁).ne' (zpow_pos hσ₁_ε₂ m₂).ne',
          Real.log_zpow, Real.log_zpow]
      have h2 : Real.log (σ₂ ((ζ : 𝓞 E) : E)) =
          (m₁ : ℝ) * Real.log (σ₂ ((ε₁ : 𝓞 E) : E)) +
            (m₂ : ℝ) * Real.log (σ₂ ((ε₂ : 𝓞 E) : E)) := by
        change Real.log (σ₂.toRingHom ((ζ : 𝓞 E) : E)) = _
        rw [hζ_val]
        change Real.log (σ₂ ((ε₁ : 𝓞 E) : E) ^ m₁ * σ₂ ((ε₂ : 𝓞 E) : E) ^ m₂) = _
        rw [Real.log_mul (zpow_pos hσ₂_ε₁ m₁).ne' (zpow_pos hσ₂_ε₂ m₂).ne',
          Real.log_zpow, Real.log_zpow]
      rw [h1, h2]; simp only [x, hL₁_def, hL₂_def]; ring
    have hσ₂_eq : σ₂ ((ζ : 𝓞 E) : E) ^ psi D' =
        σ₁ ((ζ : 𝓞 E) : E) ^ psi D' * Real.exp (-x) := by
      have h1 := congrArg Real.exp hlog_ratio
      rw [Real.exp_sub, Real.exp_log (pow_pos hσ₂ζ_pos _),
        Real.exp_log (pow_pos hσ₁ζ_pos _)] at h1
      rw [← h1, mul_div_cancel₀ _ (pow_pos hσ₁ζ_pos _).ne']
    have hσ₁C_pow : σ₁C (((ζ : 𝓞 E) : E) ^ psi D') = ((σ₁ ((ζ : 𝓞 E) : E) ^ psi D' : ℝ) : ℂ) := by
      simp [σ₁C]
    have hσ₂C_pow : σ₂C (((ζ : 𝓞 E) : E) ^ psi D') = ((σ₂ ((ζ : 𝓞 E) : E) ^ psi D' : ℝ) : ℂ) := by
      simp [σ₂C]
    have hnorm_lhs : ‖σ₁C (((ζ : 𝓞 E) : E) ^ psi D') - σ₂C (((ζ : 𝓞 E) : E) ^ psi D')‖ =
        σ₁ ((ζ : 𝓞 E) : E) ^ psi D' * |1 - Real.exp (-x)| := by
      rw [hσ₁C_pow, hσ₂C_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hσ₂_eq,
        show σ₁ ((ζ : 𝓞 E) : E) ^ psi D' - σ₁ ((ζ : 𝓞 E) : E) ^ psi D' * Real.exp (-x) =
          σ₁ ((ζ : 𝓞 E) : E) ^ psi D' * (1 - Real.exp (-x)) by ring,
        abs_mul, abs_of_pos (pow_pos hσ₁ζ_pos _)]
    have hnorm_rhs : ‖σ₁C (((ζ : 𝓞 E) : E) ^ psi D')‖ = σ₁ ((ζ : 𝓞 E) : E) ^ psi D' := by
      rw [hσ₁C_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hσ₁ζ_pos _)]
    rw [hnorm_lhs, hnorm_rhs]
    calc σ₁ ((ζ : 𝓞 E) : E) ^ psi D' * |1 - Real.exp (-x)|
        ≤ σ₁ ((ζ : 𝓞 E) : E) ^ psi D' * (2 * |x|) :=
          mul_le_mul_of_nonneg_left (abs_exp_neg_sub_one_le hx_le1) (pow_pos hσ₁ζ_pos _).le
      _ ≤ σ₁ ((ζ : 𝓞 E) : E) ^ psi D' * (2 * (|L₂| * ε')) := by gcongr
      _ = (2 * |L₂|) * ε' * σ₁ ((ζ : 𝓞 E) : E) ^ psi D' := by ring
  exact ⟨ζ, hζR_pos, hζ_ge, hlog_ζ_hi, hdiff_unit⟩

/-- Effective simultaneous divisibility approximation for a basis `(1, α, β)` of a real-embedded
totally real cubic number field `E`: there exist constants `C₂, C₃ > 0` depending only on `α` and
`β` such that for every `0 < ε ≤ 1` and every positive integer `D`, some primitive triple
`(Q, R, S)` with `Q > 1` satisfies `|Q α - R| ≤ ε Q ^ (-1 / 2)`, `|Q β - S| ≤ C₂ Q ^ (-1 / 2)`,
`D ∣ Q`, `D ∣ R`, and `log Q ≤ C₃ ε⁻¹ ψ(D) ^ 2`. -/
theorem theorem_1_5_b {E : Type*} [Field E] [NumberField E] [Algebra E ℝ]
    (hdeg : Module.finrank ℚ E = 3) (htr : NumberField.IsTotallyReal E)
    {α β : E} (hbasis : LinearIndependent ℚ ![1, α, β]) :
    ∃ C₂ C₃ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ D : ℕ, 0 < D →
        ∃ Q R S : ℤ, 1 < Q ∧ Int.gcd Q (Int.gcd R S) = 1 ∧
          |(Q : ℝ) * algebraMap E ℝ α - R| ≤ ε * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
          |(Q : ℝ) * algebraMap E ℝ β - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
          (D : ℤ) ∣ Q ∧ (D : ℤ) ∣ R ∧ Real.log (Q : ℝ) ≤ C₃ * ε⁻¹ * (psi D : ℝ) ^ 2 := by
  obtain ⟨γ, γα, γβ, hγ_pos, hγα, hγβ, htrγ, htrγα, -⟩ :=
    exists_cubic_trace_zero_multiplier hdeg hbasis
  obtain ⟨ε₁, ε₂, σ₁, σ₂, htr_sum_R, hnorm_prod_R, hε₁_gt, hε₂_gt,
      hσ₁_ε₁, hσ₂_ε₁, hσ₁_ε₂, hσ₂_ε₂, -, hε₂_ne, hlog_det_ne⟩ :=
    exists_totallyReal_cubic_units_and_embeddings hdeg htr
  set αR : ℝ := algebraMap E ℝ α
  set βR : ℝ := algebraMap E ℝ β
  set gR : ℝ := algebraMap E ℝ (γ : E)
  set e₁ : ℝ := algebraMap E ℝ ((ε₁ : 𝓞 E) : E)
  set e₂ : ℝ := algebraMap E ℝ ((ε₂ : 𝓞 E) : E)
  have he₁_pos : 0 < e₁ := zero_lt_one.trans hε₁_gt
  have he₂_pos : 0 < e₂ := zero_lt_one.trans hε₂_gt
  let σ₁C : E →+* ℂ := Complex.ofRealHom.comp σ₁.toRingHom
  let σ₂C : E →+* ℂ := Complex.ofRealHom.comp σ₂.toRingHom
  have htr_sum : ∀ x : E, (Algebra.trace ℚ E x : ℂ) = (algebraMap E ℝ x : ℂ) + σ₁C x + σ₂C x := by
    intro x
    have h := congrArg (Complex.ofReal : ℝ → ℂ) (htr_sum_R x)
    simpa [σ₁C, σ₂C] using h
  have hnorm_prod : ∀ u : (𝓞 E)ˣ,
      |algebraMap E ℝ ((u : 𝓞 E) : E)| * ‖σ₁C ((u : 𝓞 E) : E)‖ * ‖σ₂C ((u : 𝓞 E) : E)‖ = 1 := by
    intro u
    have hnm_abs : |(Algebra.norm ℚ ((u : 𝓞 E) : E) : ℝ)| = 1 := by
      exact_mod_cast NumberField.Units.norm E u
    have hprod := congrArg abs (hnorm_prod_R ((u : 𝓞 E) : E))
    rw [hnm_abs, abs_mul, abs_mul] at hprod
    simpa [σ₁C, σ₂C, Complex.norm_real, Real.norm_eq_abs] using hprod.symm
  have hlog_unit_sum (u : (𝓞 E)ˣ) (hu0 : 0 < algebraMap E ℝ ((u : 𝓞 E) : E))
      (hu1 : 0 < σ₁ ((u : 𝓞 E) : E)) (hu2 : 0 < σ₂ ((u : 𝓞 E) : E)) :
      Real.log (algebraMap E ℝ ((u : 𝓞 E) : E)) +
        Real.log (σ₁ ((u : 𝓞 E) : E)) + Real.log (σ₂ ((u : 𝓞 E) : E)) = 0 := by
    have hprod_eq :
        algebraMap E ℝ ((u : 𝓞 E) : E) * σ₁ ((u : 𝓞 E) : E) * σ₂ ((u : 𝓞 E) : E) = 1 := by
      have h := hnorm_prod u
      simpa [σ₁C, σ₂C, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0, abs_of_pos hu1,
        abs_of_pos hu2] using h
    have hlog := congrArg Real.log hprod_eq
    rw [Real.log_mul (mul_pos hu0 hu1).ne' hu2.ne', Real.log_mul hu0.ne' hu1.ne',
      Real.log_one] at hlog
    exact hlog
  have hsum_ε₁ := hlog_unit_sum ε₁ he₁_pos hσ₁_ε₁ hσ₂_ε₁
  have hsum_ε₂ := hlog_unit_sum ε₂ he₂_pos hσ₁_ε₂ hσ₂_ε₂
  set L₁ : ℝ := Real.log (σ₁ ((ε₁ : 𝓞 E) : E)) - Real.log (σ₂ ((ε₁ : 𝓞 E) : E))
  set L₂ : ℝ := Real.log (σ₁ ((ε₂ : 𝓞 E) : E)) - Real.log (σ₂ ((ε₂ : 𝓞 E) : E))
  have hL₂_ne : L₂ ≠ 0 := by
    intro h0
    have heq := Real.log_injOn_pos (Set.mem_Ioi.mpr hσ₁_ε₂) (Set.mem_Ioi.mpr hσ₂_ε₂)
      (sub_eq_zero.mp h0)
    exact hε₂_ne heq
  set Δ_log : ℝ := Real.log e₁ * Real.log (σ₁ ((ε₂ : 𝓞 E) : E)) -
    Real.log e₂ * Real.log (σ₁ ((ε₁ : 𝓞 E) : E))
  set M : ℝ := |Δ_log / L₂|
  have hM_pos : 0 < M := abs_pos.mpr (div_ne_zero hlog_det_ne hL₂_ne)
  set C₄ : ℝ := Real.exp M
  have hC₄ : 1 < C₄ := Real.one_lt_exp_iff.mpr hM_pos
  have hC₄_pos : 0 < C₄ := zero_lt_one.trans hC₄
  set K_diff : ℝ := 2 * |L₂|
  have hK_diff : 0 < K_diff := mul_pos two_pos (abs_pos.mpr hL₂_ne)
  set C_α_raw : ℝ := ‖σ₁C (γ : E)‖ * ‖(αR : ℂ) - σ₁C α‖ * K_diff * Real.sqrt 2 *
    (3 * gR / 2) ^ (1 / 2 : ℝ)
  set C_β_raw : ℝ := (‖σ₁C (γ : E)‖ * ‖(βR : ℂ) - σ₁C β‖ + ‖σ₂C (γ : E)‖ * ‖(βR : ℂ) - σ₂C β‖) *
    Real.sqrt 2 * (3 * gR / 2) ^ (1 / 2 : ℝ)
  set C_α : ℝ := max 1 C_α_raw
  set C₂ : ℝ := max 1 C_β_raw
  have hC₂ : 0 < C₂ := lt_max_of_lt_left zero_lt_one
  have hBad : IsSimultaneouslyBadlyApproximable αR βR :=
    isSimultaneouslyBadlyApproximable_of_cubic_basis hdeg hbasis
  obtain ⟨G, hG_pos, hgcd_dvd⟩ := lemma_2_3_gcd_dvd hBad hC₂
  set B_γ : ℝ := 4 * Real.sqrt 2 * max ‖σ₁C (γ : E)‖ ‖σ₂C (γ : E)‖ / gR
  obtain ⟨D₁, hD₁⟩ := pow_unbounded_of_one_lt (max B_γ (4 * ((G : ℝ) + 1) / gR)) hC₄
  set D₂ : ℕ := Nat.ceil (Real.log e₂ / M)
  set D_mult : ℕ := max 1 (max D₁ D₂)
  have hD_mult_pos : 0 < D_mult := lt_max_of_lt_left Nat.zero_lt_one
  set scale_ε : ℝ := max C_α (max (2 * K_diff) |L₂|)
  have hscale_ε : 1 ≤ scale_ε := le_max_of_le_left (le_max_left 1 C_α_raw)
  have hscale_ε_pos : 0 < scale_ε := zero_lt_one.trans_le hscale_ε
  set C_log0 : ℝ := max 0 (Real.log (3 * gR / 2))
  set C₃ : ℝ := C_log0 + 3 * M * (scale_ε + 1) * (psi (D_mult * G) : ℝ) ^ 2
  have hC₃ : 0 < C₃ := by
    have hpsi_pos : (0 : ℝ) < psi (D_mult * G) :=
      Nat.cast_pos.mpr (psi_pos (Nat.mul_pos hD_mult_pos hG_pos))
    have h1 : 0 < 3 * M * (scale_ε + 1) * (psi (D_mult * G) : ℝ) ^ 2 := by positivity
    linarith [le_max_left 0 (Real.log (3 * gR / 2))]
  refine ⟨C₂, C₃, hC₂, hC₃, fun ε hε hε1 D hD ↦ ?_⟩
  set D' : ℕ := D_mult * G * D
  have hD'_pos : 0 < D' := Nat.mul_pos (Nat.mul_pos hD_mult_pos hG_pos) hD
  have hD'_ge : D_mult ≤ D' := by
    have : 1 ≤ G * D := Nat.mul_pos hG_pos hD
    simpa [D', mul_assoc] using Nat.le_mul_of_pos_right D_mult this
  have hpsiD'_pos : (0 : ℝ) < psi D' := Nat.cast_pos.mpr (psi_pos hD'_pos)
  set ε' : ℝ := ε / scale_ε
  have hε'_pos : 0 < ε' := div_pos hε hscale_ε_pos
  have hε'_le1 : ε' ≤ 1 := (div_le_one hscale_ε_pos).mpr (hε1.trans hscale_ε)
  have hL₂_eps : |L₂| * ε' ≤ 1 := by
    have h1 : |L₂| ≤ scale_ε := (le_max_right _ _).trans (le_max_right _ _)
    simp only [ε']; rw [mul_div_assoc', div_le_one hscale_ε_pos]
    exact (mul_le_mul_of_nonneg_left hε1 (abs_nonneg _)).trans (by linarith)
  have hlog_div : Real.log e₂ / (psi D' : ℝ) ≤ M := by
    have hD₂_le : Real.log e₂ / M ≤ (psi D' : ℝ) := by
      have h1 : D₂ ≤ psi D' :=
        (le_max_right D₁ D₂).trans ((le_max_right 1 _).trans (hD'_ge.trans (le_psi D')))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hpsiD'_pos]
    have := (div_le_iff₀ hM_pos).mp hD₂_le; linarith
  obtain ⟨ζ, hζR_pos, hζ_ge, hlog_ζ_hi, hdiff_unit⟩ :=
    exists_totallyReal_dirichlet_unit hε₁_gt hε₂_gt hσ₁_ε₁ hσ₂_ε₁ hσ₁_ε₂ hσ₂_ε₂
      hsum_ε₁ hsum_ε₂ rfl rfl hL₂_ne rfl hlog_det_ne rfl hD'_pos hε'_pos hε'_le1 hL₂_eps hlog_div
  have hKε : K_diff * ε' ≤ 1 / 2 := by
    have h1 : 2 * K_diff ≤ scale_ε := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : K_diff * ε ≤ (1 / 2 : ℝ) * scale_ε := by
      calc K_diff * ε ≤ K_diff * 1 := mul_le_mul_of_nonneg_left hε1 hK_diff.le
        _ ≤ (1 / 2 : ℝ) * scale_ε := by linarith
    simp only [ε']; rw [mul_div_assoc', div_le_iff₀ hscale_ε_pos]; linarith
  have hC₄_pow_D' : max B_γ (4 * ((G : ℝ) + 1) / gR) < C₄ ^ psi D' := by
    have hD₁_le : D₁ ≤ psi D' :=
      (le_max_left D₁ D₂).trans ((le_max_right 1 _).trans (hD'_ge.trans (le_psi D')))
    exact hD₁.trans_le (pow_le_pow_right₀ hC₄.le hD₁_le)
  have hD'_large : B_γ ≤ C₄ ^ ((3 : ℝ) * (psi D' : ℝ) / 2) := by
    calc B_γ ≤ max B_γ (4 * ((G : ℝ) + 1) / gR) := le_max_left _ _
      _ ≤ C₄ ^ psi D' := hC₄_pow_D'.le
      _ = C₄ ^ (psi D' : ℝ) := (Real.rpow_natCast C₄ (psi D')).symm
      _ ≤ C₄ ^ ((3 : ℝ) * (psi D' : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hC₄.le
            (by linarith [Nat.cast_nonneg (α := ℝ) (psi D')])
  have htr_res := trace_approx_of_unit hdeg hγ_pos hγα hγβ htrγ htrγα σ₁C σ₂C htr_sum
    (ζ := ζ) (hnorm_prod ζ) hC₄ hK_diff hε'_pos hKε hD'_pos hζ_ge hdiff_unit hD'_large
  dsimp only at htr_res
  obtain ⟨hD'_Q, hD'_R, hQ_lo, hQ_hi, hα_bd, hβ_bd⟩ := htr_res
  set Q : ℤ := Algebra.trace ℤ (𝓞 E) (γ * (ζ : 𝓞 E) ^ psi D')
  set R : ℤ := Algebra.trace ℤ (𝓞 E) (γα * (ζ : 𝓞 E) ^ psi D')
  set S : ℤ := Algebra.trace ℤ (𝓞 E) (γβ * (ζ : 𝓞 E) ^ psi D')
  have hQ_gt_G : (G : ℤ) < Q := by
    have hG1 : 4 * ((G : ℝ) + 1) / gR < C₄ ^ psi D' :=
      (le_max_right _ _).trans_lt hC₄_pow_D'
    have hG2 : 2 * ((G : ℝ) + 1) < gR * C₄ ^ psi D' / 2 := by
      have := (div_lt_iff₀ hγ_pos).mp hG1; linarith
    have hpow_le : C₄ ^ psi D' ≤ (algebraMap E ℝ ((ζ : 𝓞 E) : E)) ^ psi D' :=
      pow_le_pow_left₀ hC₄_pos.le hζ_ge (psi D')
    have hmul_le : gR * C₄ ^ psi D' / 2 ≤
        gR * (algebraMap E ℝ ((ζ : 𝓞 E) : E)) ^ psi D' / 2 := by gcongr
    have hQR_gt : (G : ℝ) < (Q : ℝ) := by linarith
    exact_mod_cast hQR_gt
  have hQ_pos_R : (0 : ℝ) < (Q : ℝ) :=
    Int.cast_pos.mpr (lt_trans (Int.natCast_pos.mpr hG_pos) hQ_gt_G)
  have hα_final : |(Q : ℝ) * αR - R| ≤ ε * (Q : ℝ) ^ (-1 / 2 : ℝ) := by
    have h1 : C_α_raw / scale_ε ≤ 1 := by
      rw [div_le_one hscale_ε_pos]
      exact (le_max_right 1 C_α_raw).trans (le_max_left C_α _)
    calc |(Q : ℝ) * αR - R|
        ≤ C_α_raw * ε' * (Q : ℝ) ^ (-1 / 2 : ℝ) := hα_bd
      _ = (C_α_raw / scale_ε) * ε * (Q : ℝ) ^ (-1 / 2 : ℝ) := by simp only [ε']; ring
      _ ≤ 1 * ε * (Q : ℝ) ^ (-1 / 2 : ℝ) := by gcongr
      _ = ε * (Q : ℝ) ^ (-1 / 2 : ℝ) := by ring
  have hβ_final : |(Q : ℝ) * βR - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ) :=
    hβ_bd.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_β_raw)
      (Real.rpow_nonneg hQ_pos_R.le _))
  have hGD_dvd_D' : ((G * D : ℕ) : ℤ) ∣ (D' : ℤ) := by
    refine Int.natCast_dvd_natCast.mpr ⟨D_mult, ?_⟩
    simp only [D']; ring
  have hlog_Q : Real.log (Q : ℝ) ≤ C₃ * ε⁻¹ * (psi D : ℝ) ^ 2 := by
    have h3g : 0 < 3 * gR / 2 := by linarith
    set N : ℕ := Nat.ceil ((psi D' : ℝ) / ε')
    have hN_ub : (N : ℝ) ≤ (scale_ε + 1) * ε⁻¹ * (psi D' : ℝ) := by
      have hN_lt : (N : ℝ) < (psi D' : ℝ) / ε' + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hpsiD'_pos.le hε'_pos.le)
      have h1 : (1 : ℝ) ≤ ε⁻¹ * (psi D' : ℝ) :=
        one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hε).mpr hε1)
          (by exact_mod_cast psi_pos hD'_pos)
      have hdiv : (psi D' : ℝ) / ε' = scale_ε * ε⁻¹ * (psi D' : ℝ) := by
        simp only [ε']; field_simp [hε.ne', hscale_ε_pos.ne']
      linarith
    have hpsi_ub : (psi D' : ℝ) ≤ (psi (D_mult * G) : ℝ) * (psi D : ℝ) := by
      exact_mod_cast psi_mul_le (Nat.mul_pos hD_mult_pos hG_pos) hD
    have hpsi_sq : (psi D' : ℝ) ^ 2 ≤ (psi (D_mult * G) : ℝ) ^ 2 * (psi D : ℝ) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hpsiD'_pos.le hpsi_ub 2
    have h1_le : (1 : ℝ) ≤ ε⁻¹ * (psi D : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hε).mpr hε1)
        (one_le_pow₀ (by exact_mod_cast psi_pos hD))
    calc Real.log (Q : ℝ)
        ≤ Real.log ((3 * gR / 2) * (algebraMap E ℝ ((ζ : 𝓞 E) : E)) ^ psi D') :=
          Real.log_le_log hQ_pos_R (by linarith)
      _ = Real.log (3 * gR / 2) +
            (psi D' : ℝ) * Real.log (algebraMap E ℝ ((ζ : 𝓞 E) : E)) := by
          rw [Real.log_mul h3g.ne' (pow_pos hζR_pos _).ne', Real.log_pow]
      _ ≤ C_log0 + (psi D' : ℝ) * (3 * M * (N : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hlog_ζ_hi hpsiD'_pos.le
          linarith [le_max_right 0 (Real.log (3 * gR / 2))]
      _ ≤ C_log0 * (ε⁻¹ * (psi D : ℝ) ^ 2) +
            (psi D' : ℝ) * (3 * M * ((scale_ε + 1) * ε⁻¹ * (psi D' : ℝ))) := by
          have hC0_nn : 0 ≤ C_log0 := le_max_left _ _
          have h1 := le_mul_of_one_le_right hC0_nn h1_le
          have h2 : (psi D' : ℝ) * (3 * M * (N : ℝ)) ≤
              (psi D' : ℝ) * (3 * M * ((scale_ε + 1) * ε⁻¹ * (psi D' : ℝ))) := by gcongr
          linarith
      _ = C_log0 * (ε⁻¹ * (psi D : ℝ) ^ 2) +
            3 * M * (scale_ε + 1) * ε⁻¹ * (psi D' : ℝ) ^ 2 := by ring
      _ ≤ C_log0 * (ε⁻¹ * (psi D : ℝ) ^ 2) +
            3 * M * (scale_ε + 1) * ε⁻¹ * ((psi (D_mult * G) : ℝ) ^ 2 * (psi D : ℝ) ^ 2) := by
          gcongr
      _ = C₃ * ε⁻¹ * (psi D : ℝ) ^ 2 := by simp only [C₃]; ring
  exact gcd_reduce_triple hε hε1 hC₂ hG_pos hgcd_dvd hQ_gt_G hα_final hβ_final
    (hGD_dvd_D'.trans hD'_Q) (hGD_dvd_D'.trans hD'_R) hlog_Q

end TotallyRealEffective

/-! ### 4. Unified `(Ldiv2)` corollary for any real-embedded cubic basis -/

/-- Every basis `(1, α, β)` of a real-embedded cubic number field `E` satisfies `(Ldiv2)`. -/
theorem satisfiesLittlewoodDiv2_of_cubic_basis {E : Type*} [Field E] [NumberField E] [Algebra E ℝ]
    (hdeg : Module.finrank ℚ E = 3) {α β : E} (hbasis : LinearIndependent ℚ ![1, α, β]) :
    SatisfiesLittlewoodDiv2 (algebraMap E ℝ α) (algebraMap E ℝ β) := by
  have hfrom (h : ∃ C₂ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ D : ℕ, 0 < D →
      ∃ Q R S : ℤ, 1 < Q ∧ Int.gcd Q (Int.gcd R S) = 1 ∧
        |(Q : ℝ) * algebraMap E ℝ α - R| ≤ ε * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
        |(Q : ℝ) * algebraMap E ℝ β - S| ≤ C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ) ∧
        (D : ℤ) ∣ Q ∧ (D : ℤ) ∣ R) :
      SatisfiesLittlewoodDiv2 (algebraMap E ℝ α) (algebraMap E ℝ β) := by
    obtain ⟨C₂, hC₂, hmain⟩ := h
    rw [satisfiesLittlewoodDiv2_iff]
    intro ε hε D hD
    set ε₁ : ℝ := min 1 (ε / C₂)
    have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (div_pos hε hC₂)
    obtain ⟨Q, R, S, hQ1, hcop, hα_bd, hβ_bd, hDQ, hDR⟩ :=
      hmain ε₁ hε₁_pos (min_le_left _ _) D hD
    have hQ_pos : 0 < Q := lt_trans zero_lt_one hQ1
    have hQR_pos : (0 : ℝ) < Q := Int.cast_pos.mpr hQ_pos
    refine ⟨Q, R, S, hQ_pos, ?_, hDQ, hDR, hcop⟩
    calc (Q : ℝ) * |(Q : ℝ) * algebraMap E ℝ α - R| * |(Q : ℝ) * algebraMap E ℝ β - S|
        ≤ (Q : ℝ) * (ε₁ * (Q : ℝ) ^ (-1 / 2 : ℝ)) * (C₂ * (Q : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr
      _ = (ε₁ * C₂) * ((Q : ℝ) ^ (1 : ℝ) *
            ((Q : ℝ) ^ (-1 / 2 : ℝ) * (Q : ℝ) ^ (-1 / 2 : ℝ))) := by
          rw [Real.rpow_one]; ring
      _ = ε₁ * C₂ := by
          rw [← Real.rpow_add hQR_pos, ← Real.rpow_add hQR_pos]; norm_num
      _ ≤ (ε / C₂) * C₂ := mul_le_mul_of_nonneg_right (min_le_right _ _) hC₂.le
      _ = ε := div_mul_cancel₀ _ hC₂.ne'
  rcases cubic_nrRealPlaces_one_or_three hdeg with ⟨hr1, -, -⟩ | ⟨htr, -, -⟩
  · obtain ⟨C₂, _, hC₂, -, hmain⟩ := theorem_1_5_a hdeg hr1 hbasis
    exact hfrom ⟨C₂, hC₂, fun ε hε hε1 D hD ↦
      let ⟨Q, R, S, h1, h2, h3, h4, h5, h6, _⟩ := hmain ε hε hε1 D hD
      ⟨Q, R, S, h1, h2, h3, h4, h5, h6⟩⟩
  · obtain ⟨C₂, _, hC₂, -, hmain⟩ := theorem_1_5_b hdeg htr hbasis
    exact hfrom ⟨C₂, hC₂, fun ε hε hε1 D hD ↦
      let ⟨Q, R, S, h1, h2, h3, h4, h5, h6, _⟩ := hmain ε hε hε1 D hD
      ⟨Q, R, S, h1, h2, h3, h4, h5, h6⟩⟩

end Papers.arxiv_2402_08850
