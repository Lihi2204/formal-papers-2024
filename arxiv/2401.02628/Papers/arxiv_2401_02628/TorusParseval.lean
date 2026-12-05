module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_02628.ClassicalEvaluation

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Torus $L^2$ Parseval Identities, Skew-Symmetry, and Product Estimates

This module develops the $L^2$ Fourier Parseval identities on $\mathbb{T}^\nu$, $\mathbb{T}^d$,
and $\mathbb{T}^\nu \times \mathbb{T}^d$, together with fiberwise spatial integration by parts,
$L^2$ skew-symmetry identities for $\omega \cdot \nabla_\varphi$, $(\omega \cdot \nabla_\varphi)^2$,
$\Delta_x^2$, and $\Delta_x$, $L^\infty \times L^2 \to \ell^2$ product bounds, and the
$L^2$–$L^4$ Cauchy–Schwarz inequality on $\mathbb{T}^\nu$ used in the energy argument of
`Papers/arxiv_2401_02628/ResponseCounterexample.lean` (`arXiv:2401.02628v3`, Section 2).

## Main declarations

- `torus_parseval_complex`, `summable_norm_sq_of_summable_norm`, `torus_parseval_norm_sq`
- `integral_sq_evalAngle`, `fiberCoeff`, `fiberCoeff_def`, `summable_norm_fiberCoeff`,
  `evalSpace_complex_eq_tsum_fiberCoeff`, `integral_evalSpace_mul_spatial`,
  `integral_sq_evalSpace_spatial`, `integral_sq_evalSpace`
- `integral_spatialBiharmSpace_mul_eq_spatialLapSpace`
- `mulAngle_l2_le_of_sup`, `angle_l2_le_sup_mul_coeff_zero_re`, `smulAngleZeroMean_l2_le_of_sup`
- `tsum_mul_le_sqrt_mul_sqrt`, `summable_coeff_norm_sq_angle`,
  `summable_coeff_norm_sq_zeroMean`, `summable_spatialFreqSq_mul_norm_sq`,
  `norm_coeff_mulAngle_zero_le_sqrt_mul_sqrt`
- `integral_evalAngle_mul`, `integral_evalSpace_mul`
- `integral_omegaDerivAngle_mul_self`, `integral_omegaDerivSpace_mul_self`,
  `integral_omegaDerivSqSpace_mul_omegaDerivSpace`,
  `integral_spatialBiharmSpace_mul_omegaDerivSpace`,
  `integral_spatialLapSpace_mul_omegaDerivSpace`
- `integral_mulAngleSpace_self_nonneg`, `sq_integral_sq_evalAngle_le_integral_pow_four`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`):
- Section 2 (`\eqref{kirchhoff1}`, lines 188–235): Fourier series on
  $\mathbb{T}^\nu \times \mathbb{T}^d$, Parseval identities, $L^2$ skew-symmetry of
  $\omega \cdot \nabla_\varphi$, and energy-damping pairing estimates.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section TorusParseval

private lemma torusFourier_add_mode {m : ℕ} (a b : Fin m → ℤ) (φ : TwoPiTorus m) :
    torusFourier (a + b) φ = torusFourier a φ * torusFourier b φ := by
  simp only [torusFourier_apply, Pi.add_apply, fourier_add, Finset.prod_mul_distrib]

/-- Complex $L^2(\mathbb{T}^m)$ Parseval inner-product identity for absolutely convergent Fourier
series on `TwoPiTorus m`. -/
theorem torus_parseval_complex {m : ℕ} {c₁ c₂ : (Fin m → ℤ) → ℂ}
    (hc₁ : Summable fun k ↦ ‖c₁ k‖) (hc₂ : Summable fun k ↦ ‖c₂ k‖) :
    (∫ x : TwoPiTorus m,
      (∑' k : Fin m → ℤ, c₁ k * torusFourier k x) *
        star (∑' l : Fin m → ℤ, c₂ l * torusFourier l x)) =
      (((2 * Real.pi) ^ m : ℝ) : ℂ) * ∑' k : Fin m → ℤ, c₁ k * star (c₂ k) := by
  have hprod_norm : Summable fun p : (Fin m → ℤ) × (Fin m → ℤ) ↦ ‖c₁ p.1 * star (c₂ p.2)‖ := by
    simpa only [norm_mul, norm_star] using
      hc₁.mul_of_nonneg hc₂ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  let term (p : (Fin m → ℤ) × (Fin m → ℤ)) (x : TwoPiTorus m) : ℂ :=
    (c₁ p.1 * star (c₂ p.2)) * (torusFourier p.1 x * torusFourier (-p.2) x)
  have hpt : ∀ x : TwoPiTorus m,
      (∑' k : Fin m → ℤ, c₁ k * torusFourier k x) *
        star (∑' l : Fin m → ℤ, c₂ l * torusFourier l x) = ∑' p, term p x := fun x ↦ by
    have hs₁ : Summable fun k : Fin m → ℤ ↦ c₁ k * torusFourier k x :=
      .of_norm <| hc₁.congr fun k ↦ by rw [norm_mul, norm_torusFourier, mul_one]
    have hs₂_raw : Summable fun l : Fin m → ℤ ↦ c₂ l * torusFourier l x :=
      .of_norm <| hc₂.congr fun l ↦ by rw [norm_mul, norm_torusFourier, mul_one]
    have hs₂ : Summable fun l : Fin m → ℤ ↦ star (c₂ l) * torusFourier (-l) x :=
      .of_norm <| hc₂.congr fun l ↦ by rw [norm_mul, norm_star, norm_torusFourier, mul_one]
    have hstar : star (∑' l : Fin m → ℤ, c₂ l * torusFourier l x) =
        ∑' l : Fin m → ℤ, star (c₂ l) * torusFourier (-l) x := by
      have hm := ContinuousLinearMap.map_tsum ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) hs₂_raw
      change star (∑' l, c₂ l * torusFourier l x) = ∑' l, star (c₂ l * torusFourier l x) at hm
      rw [hm]
      refine tsum_congr fun l ↦ ?_
      rw [star_mul', torusFourier_neg, mul_comm]
    have hprod_x : Summable fun p : (Fin m → ℤ) × (Fin m → ℤ) ↦
        (c₁ p.1 * torusFourier p.1 x) * (star (c₂ p.2) * torusFourier (-p.2) x) :=
      .of_norm <| hprod_norm.congr fun p ↦ by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_torusFourier, norm_torusFourier,
          mul_one, mul_one]
    rw [hstar, hs₁.tsum_mul_tsum hs₂ hprod_x]
    exact tsum_congr fun p ↦ by dsimp only [term]; ring
  simp_rw [hpt]
  have htsum_int : (∫ x : TwoPiTorus m, ∑' p, term p x) = ∑' p, ∫ x : TwoPiTorus m, term p x := by
    refine integral_tsum
      (fun p ↦ (continuous_const.mul ((torusFourier p.1).continuous.mul
        (torusFourier (-p.2)).continuous)).aestronglyMeasurable) ?_
    have hterm : ∀ p, (∫⁻ x : TwoPiTorus m, ‖term p x‖ₑ) =
        ENNReal.ofReal ((2 * Real.pi) ^ m * ‖c₁ p.1 * star (c₂ p.2)‖) := fun p ↦ by
      have hconst : ∀ x, ‖term p x‖ₑ = ENNReal.ofReal ‖c₁ p.1 * star (c₂ p.2)‖ := fun x ↦ by
        rw [← ofReal_norm]; simp [term, norm_torusFourier]
      simp_rw [hconst]
      rw [lintegral_const, volume_twoPiTorus_univ, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hprod_norm.mul_left _)]
    exact ENNReal.ofReal_ne_top
  rw [htsum_int]
  have hsingle : ∀ p : (Fin m → ℤ) × (Fin m → ℤ),
      (∫ x : TwoPiTorus m, term p x) =
        if p.1 = p.2 then (((2 * Real.pi) ^ m : ℝ) : ℂ) * (c₁ p.1 * star (c₂ p.2)) else 0 :=
      fun ⟨k, l⟩ ↦ by
    dsimp only [term]
    have hmul : (fun x : TwoPiTorus m ↦ torusFourier k x * torusFourier (-l) x) =
        torusFourier (k + -l) := by ext x; rw [torusFourier_add_mode]
    rw [integral_const_mul, hmul, integral_torusFourier]
    by_cases hkl : k = l
    · subst hkl; simp; ring
    · have hne : k + -l ≠ 0 := fun h ↦ hkl (eq_of_sub_eq_zero h)
      simp [hkl, hne]
  simp_rw [hsingle]
  have hinj : Function.Injective (fun k : Fin m → ℤ ↦ (k, k)) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  rw [← hinj.tsum_eq, ← tsum_mul_left]
  · simp
  · rintro ⟨k, l⟩ hp
    simp only [Function.mem_support, ne_eq] at hp
    have hkl : k = l := by by_contra hne; exact hp (by simp [hne])
    exact Set.mem_range.mpr ⟨k, by rw [hkl]⟩

lemma summable_norm_sq_of_summable_norm {ι : Type*} {c : ι → ℂ} (hc : Summable fun i ↦ ‖c i‖) :
    Summable fun i ↦ ‖c i‖ ^ 2 := by
  have hprod := hc.mul_of_nonneg hc (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hinj : Function.Injective (fun i : ι ↦ (i, i)) := fun _ _ h ↦ (Prod.mk.inj h).1
  exact (hprod.comp_injective hinj).congr fun i ↦ (sq ‖c i‖).symm

/-- Squared-norm $L^2(\mathbb{T}^m)$ Parseval identity for absolutely convergent complex Fourier
series on `TwoPiTorus m`. -/
theorem torus_parseval_norm_sq {m : ℕ} {c : (Fin m → ℤ) → ℂ} (hc : Summable fun k ↦ ‖c k‖) :
    (∫ x : TwoPiTorus m, ‖∑' k : Fin m → ℤ, c k * torusFourier k x‖ ^ 2) =
      (2 * Real.pi) ^ m * ∑' k : Fin m → ℤ, ‖c k‖ ^ 2 := by
  have hF_cont : Continuous (fun x : TwoPiTorus m ↦ ∑' k : Fin m → ℤ, c k * torusFourier k x) :=
    continuous_tsum (fun k ↦ continuous_const.mul (torusFourier k).continuous) hc fun k x ↦ by
      rw [norm_mul, norm_torusFourier, mul_one]
  have hint_prod : Integrable (fun x : TwoPiTorus m ↦
      (∑' k : Fin m → ℤ, c k * torusFourier k x) *
        star (∑' l : Fin m → ℤ, c l * torusFourier l x)) :=
    (hF_cont.mul (continuous_star.comp hF_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre_int := congr_arg Complex.re (torus_parseval_complex hc hc)
  have hcomm := Complex.reCLM.integral_comp_comm hint_prod
  simp only [Complex.reCLM_apply] at hcomm
  rw [← hcomm] at hre_int
  have hpt : ∀ x : TwoPiTorus m,
      ((∑' k : Fin m → ℤ, c k * torusFourier k x) *
        star (∑' l : Fin m → ℤ, c l * torusFourier l x)).re =
      ‖∑' k : Fin m → ℤ, c k * torusFourier k x‖ ^ 2 := fun x ↦ by
    set z := ∑' k : Fin m → ℤ, c k * torusFourier k x
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hsum_c : Summable fun k : Fin m → ℤ ↦ c k * star (c k) := by
    refine .of_norm <| (summable_norm_sq_of_summable_norm hc).congr fun k ↦ ?_
    rw [norm_mul, norm_star, ← sq]
  have hrhs : ((((2 * Real.pi) ^ m : ℝ) : ℂ) * ∑' k : Fin m → ℤ, c k * star (c k)).re =
      (2 * Real.pi) ^ m * ∑' k : Fin m → ℤ, ‖c k‖ ^ 2 := by
    rw [Complex.re_ofReal_mul]
    have hre_tsum := ContinuousLinearMap.map_tsum Complex.reCLM hsum_c
    simp only [Complex.reCLM_apply] at hre_tsum
    rw [hre_tsum]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hpt] at hre_int
  exact hre_int.trans hrhs

/-- Angle-torus Parseval identity $\int_{\mathbb{T}^\nu} a(\varphi)^2\,\mathrm{d}\varphi =
(2\pi)^\nu \sum_{k \in \mathbb{Z}^\nu} |a_k|^2$ on `BeamAngleSpace ν 0 s` ($s > \nu/2$). -/
theorem integral_sq_evalAngle {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s)
    (a : BeamAngleSpace ν 0 s) :
    (∫ φ : TwoPiTorus ν, (evalAngle a φ) ^ 2) =
      (2 * Real.pi) ^ ν * ∑' k : Fin ν → ℤ, ‖a.coeff k‖ ^ 2 := by
  have hc := summable_norm_coeff_angle a (Or.inl ⟨le_rfl, hs⟩)
  have hpt : ∀ φ : TwoPiTorus ν,
      (evalAngle a φ) ^ 2 = ‖∑' k : Fin ν → ℤ, a.coeff k * torusFourier k φ‖ ^ 2 := fun φ ↦ by
    have heq : ∑' k : Fin ν → ℤ, a.coeff k * torusFourier k φ = ((evalAngle a φ : ℝ) : ℂ) :=
      Complex.ext rfl (evalAngle_series_im_eq_zero a (Or.inl ⟨le_rfl, hs⟩) φ)
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hpt]
  exact torus_parseval_norm_sq hc

/-- Spatial Fourier coefficient $\sum_{k \in \mathbb{Z}^\nu} u_{k,j} e^{\mathrm{i}k \cdot \varphi}$
of $u(\varphi, \cdot)$ at fixed angle $\varphi \in \mathbb{T}^\nu$. -/
noncomputable def fiberCoeff {ν d : ℕ} {s : ℝ} (u : BeamSpace ν d 0 s) (φ : TwoPiTorus ν)
    (j : Fin d → ℤ) : ℂ :=
  ∑' k : Fin ν → ℤ, u.coeff (k, j) * torusFourier k φ

lemma fiberCoeff_def {ν d : ℕ} {s : ℝ} (u : BeamSpace ν d 0 s) (φ : TwoPiTorus ν)
    (j : Fin d → ℤ) :
    fiberCoeff u φ j = ∑' k : Fin ν → ℤ, u.coeff (k, j) * torusFourier k φ := by rfl

lemma summable_norm_fiberCoeff {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (u : BeamSpace ν d 0 s) (φ : TwoPiTorus ν) :
    Summable fun j : Fin d → ℤ ↦ ‖fiberCoeff u φ j‖ := by
  have hsum_u := summable_norm_coeff_space u (Or.inl ⟨le_rfl, hs⟩)
  have hswap : Summable fun p : (Fin d → ℤ) × (Fin ν → ℤ) ↦ ‖u.coeff (p.2, p.1)‖ :=
    (Equiv.prodComm (Fin d → ℤ) (Fin ν → ℤ)).summable_iff.mpr hsum_u
  have hmaj : Summable fun j : Fin d → ℤ ↦ ∑' k : Fin ν → ℤ, ‖u.coeff (k, j)‖ :=
    ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hswap).2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hmaj
  have hrow : Summable fun k : Fin ν → ℤ ↦ ‖u.coeff (k, j) * torusFourier k φ‖ := by
    have hinj : Function.Injective (fun k : Fin ν → ℤ ↦ (k, j)) :=
      fun _ _ h ↦ (Prod.mk.inj h).1
    exact (hsum_u.comp_injective hinj).congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [norm_mul, norm_torusFourier, mul_one]
  calc ‖fiberCoeff u φ j‖
      ≤ ∑' k : Fin ν → ℤ, ‖u.coeff (k, j) * torusFourier k φ‖ :=
        norm_tsum_le_tsum_norm hrow
    _ = ∑' k : Fin ν → ℤ, ‖u.coeff (k, j)‖ :=
        tsum_congr fun k ↦ by rw [norm_mul, norm_torusFourier, mul_one]

lemma evalSpace_complex_eq_tsum_fiberCoeff {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (u : BeamSpace ν d 0 s) (φ : TwoPiTorus ν) (x : TwoPiTorus d) :
    ((evalSpace u (φ, x) : ℝ) : ℂ) =
      ∑' j : Fin d → ℤ, fiberCoeff u φ j * torusFourier j x := by
  have hsum_u := summable_norm_coeff_space u (Or.inl ⟨le_rfl, hs⟩)
  have hreal : ((evalSpace u (φ, x) : ℝ) : ℂ) =
      ∑' q : (Fin ν → ℤ) × (Fin d → ℤ), u.coeff q * (torusFourier q.1 φ * torusFourier q.2 x) :=
    Complex.ext rfl (evalSpace_series_im_eq_zero u (Or.inl ⟨le_rfl, hs⟩) (φ, x)).symm
  have hswap_sum : Summable fun p : (Fin d → ℤ) × (Fin ν → ℤ) ↦
      u.coeff (p.2, p.1) * (torusFourier p.2 φ * torusFourier p.1 x) := by
    refine .of_norm <| ((Equiv.prodComm (Fin d → ℤ) (Fin ν → ℤ)).summable_iff.mpr hsum_u).congr
      fun ⟨j, k⟩ ↦ ?_
    dsimp only [Equiv.prodComm_apply, Prod.swap, Function.comp_apply]
    rw [norm_mul, norm_mul, norm_torusFourier, norm_torusFourier, mul_one, mul_one]
  rw [hreal, ← (Equiv.prodComm (Fin d → ℤ) (Fin ν → ℤ)).tsum_eq]
  dsimp only [Equiv.prodComm_apply, Prod.swap]
  rw [hswap_sum.tsum_prod]
  refine tsum_congr fun j ↦ ?_
  dsimp only [fiberCoeff]
  rw [← tsum_mul_right]
  exact tsum_congr fun k ↦ by ring

/-- Fiberwise spatial Parseval identity on $\mathbb{T}^d$ at fixed angle
$\varphi \in \mathbb{T}^\nu$. -/
theorem integral_evalSpace_mul_spatial {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (u w : BeamSpace ν d 0 s) (φ : TwoPiTorus ν) :
    (∫ x : TwoPiTorus d, evalSpace u (φ, x) * evalSpace w (φ, x)) =
      (2 * Real.pi) ^ d *
        (∑' j : Fin d → ℤ, fiberCoeff u φ j * star (fiberCoeff w φ j)).re := by
  have hu := summable_norm_fiberCoeff hs u φ
  have hw := summable_norm_fiberCoeff hs w φ
  have hcont_u : Continuous (fun x : TwoPiTorus d ↦ evalSpace u (φ, x)) :=
    (continuous_evalSpace u (Or.inl ⟨le_rfl, hs⟩)).comp (continuous_const.prodMk continuous_id)
  have hcont_w : Continuous (fun x : TwoPiTorus d ↦ evalSpace w (φ, x)) :=
    (continuous_evalSpace w (Or.inl ⟨le_rfl, hs⟩)).comp (continuous_const.prodMk continuous_id)
  have hint_real : Integrable (fun x : TwoPiTorus d ↦ evalSpace u (φ, x) * evalSpace w (φ, x)) :=
    (hcont_u.mul hcont_w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_c : Integrable (fun x : TwoPiTorus d ↦
      ((evalSpace u (φ, x) * evalSpace w (φ, x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hint_real
  have hre_comm := Complex.reCLM.integral_comp_comm hint_c
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre_comm
  rw [hre_comm]
  have hcongr : (∫ x : TwoPiTorus d, ((evalSpace u (φ, x) * evalSpace w (φ, x) : ℝ) : ℂ)) =
      ∫ x : TwoPiTorus d,
        (∑' j : Fin d → ℤ, fiberCoeff u φ j * torusFourier j x) *
          star (∑' l : Fin d → ℤ, fiberCoeff w φ l * torusFourier l x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.ofReal_mul, ← evalSpace_complex_eq_tsum_fiberCoeff hs u φ x,
      ← evalSpace_complex_eq_tsum_fiberCoeff hs w φ x, Complex.star_def, Complex.conj_ofReal]
  rw [hcongr, torus_parseval_complex hu hw, Complex.re_ofReal_mul]

/-- Fiberwise spatial $L^2(\mathbb{T}^d)$ norm-square Parseval identity. -/
theorem integral_sq_evalSpace_spatial {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (u : BeamSpace ν d 0 s) (φ : TwoPiTorus ν) :
    (∫ x : TwoPiTorus d, (evalSpace u (φ, x)) ^ 2) =
      (2 * Real.pi) ^ d * ∑' j : Fin d → ℤ, ‖fiberCoeff u φ j‖ ^ 2 := by
  have heq : (fun x : TwoPiTorus d ↦ (evalSpace u (φ, x)) ^ 2) =
      fun x ↦ evalSpace u (φ, x) * evalSpace u (φ, x) := funext fun x ↦ sq _
  rw [heq, integral_evalSpace_mul_spatial hs u u φ]
  have hu := summable_norm_fiberCoeff hs u φ
  have hsum_c : Summable fun j : Fin d → ℤ ↦ fiberCoeff u φ j * star (fiberCoeff u φ j) := by
    refine .of_norm <| (summable_norm_sq_of_summable_norm hu).congr fun j ↦ ?_
    rw [norm_mul, norm_star, ← sq]
  have hre := ContinuousLinearMap.map_tsum Complex.reCLM hsum_c
  simp only [Complex.reCLM_apply] at hre
  rw [hre]
  congr 1; refine tsum_congr fun j ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Full spacetime Parseval identity $\int_{\mathbb{T}^\nu \times \mathbb{T}^d} u(\varphi, x)^2\,
\mathrm{d}\varphi\,\mathrm{d}x = (2\pi)^{\nu+d} \sum_{k, j} |u_{k,j}|^2$ on `BeamSpace ν d 0 s`
($s > (\nu + d)/2$). -/
theorem integral_sq_evalSpace {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (u : BeamSpace ν d 0 s) :
    (∫ p : TwoPiTorus ν × TwoPiTorus d, (evalSpace u p) ^ 2) =
      (2 * Real.pi) ^ (ν + d) * ∑' q : (Fin ν → ℤ) × (Fin d → ℤ), ‖u.coeff q‖ ^ 2 := by
  have hint_sq : Integrable (fun p : TwoPiTorus ν × TwoPiTorus d ↦ (evalSpace u p) ^ 2) :=
    ((continuous_evalSpace u (Or.inl ⟨le_rfl, hs⟩)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Measure.volume_eq_prod, integral_prod _ hint_sq]
  simp_rw [integral_sq_evalSpace_spatial hs u]
  rw [integral_const_mul]
  have hsum_u := summable_norm_coeff_space u (Or.inl ⟨le_rfl, hs⟩)
  have hswap : Summable fun p : (Fin d → ℤ) × (Fin ν → ℤ) ↦ ‖u.coeff (p.2, p.1)‖ :=
    (Equiv.prodComm (Fin d → ℤ) (Fin ν → ℤ)).summable_iff.mpr hsum_u
  have hrow_sum : ∀ j : Fin d → ℤ, Summable fun k : Fin ν → ℤ ↦ ‖u.coeff (k, j)‖ := fun j ↦
    hsum_u.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
  let majJ (j : Fin d → ℤ) : ℝ := (∑' k : Fin ν → ℤ, ‖u.coeff (k, j)‖) ^ 2
  have hmaj_sum : Summable majJ := by
    have h1 : Summable fun j : Fin d → ℤ ↦ ∑' k : Fin ν → ℤ, ‖u.coeff (k, j)‖ :=
      ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hswap).2
    have h1_c : Summable fun j : Fin d → ℤ ↦ ‖((∑' k : Fin ν → ℤ, ‖u.coeff (k, j)‖ : ℝ) : ℂ)‖ := by
      refine h1.congr fun j ↦ ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
    refine (summable_norm_sq_of_summable_norm h1_c).congr fun j ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
  have hfib_le : ∀ (j : Fin d → ℤ) (φ : TwoPiTorus ν), ‖fiberCoeff u φ j‖ ^ 2 ≤ majJ j :=
      fun j φ ↦ by
    have hle : ‖fiberCoeff u φ j‖ ≤ ∑' k : Fin ν → ℤ, ‖u.coeff (k, j)‖ := by
      have h1 : Summable fun k : Fin ν → ℤ ↦ ‖u.coeff (k, j) * torusFourier k φ‖ :=
        (hrow_sum j).congr fun k ↦ by rw [norm_mul, norm_torusFourier, mul_one]
      exact (norm_tsum_le_tsum_norm h1).trans_eq
        (tsum_congr fun k ↦ by rw [norm_mul, norm_torusFourier, mul_one])
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have htsum_int : (∫ φ : TwoPiTorus ν, ∑' j : Fin d → ℤ, ‖fiberCoeff u φ j‖ ^ 2) =
      ∑' j : Fin d → ℤ, ∫ φ : TwoPiTorus ν, ‖fiberCoeff u φ j‖ ^ 2 := by
    refine integral_tsum (fun j ↦ ?_) ?_
    · refine ((continuous_tsum (fun k ↦ continuous_const.mul (torusFourier k).continuous)
        (hrow_sum j) fun k φ ↦ by
          dsimp only [Pi.mul_apply]
          rw [norm_mul, norm_torusFourier, mul_one]).norm.pow 2).aestronglyMeasurable
    · have hterm_le : ∀ j : Fin d → ℤ,
          (∫⁻ φ : TwoPiTorus ν, ‖‖fiberCoeff u φ j‖ ^ 2‖ₑ) ≤
            ENNReal.ofReal ((2 * Real.pi) ^ ν * majJ j) := fun j ↦ by
        calc (∫⁻ φ : TwoPiTorus ν, ‖‖fiberCoeff u φ j‖ ^ 2‖ₑ)
            ≤ ∫⁻ _ : TwoPiTorus ν, ENNReal.ofReal (majJ j) :=
              lintegral_mono fun φ ↦ by
                rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
                exact ENNReal.ofReal_le_ofReal (hfib_le j φ)
          _ = ENNReal.ofReal ((2 * Real.pi) ^ ν * majJ j) := by
              rw [lintegral_const, volume_twoPiTorus_univ,
                ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm_le)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hmaj_sum.mul_left _)]
      exact ENNReal.ofReal_ne_top
  rw [htsum_int]
  have hj_eq : ∀ j : Fin d → ℤ,
      (∫ φ : TwoPiTorus ν, ‖fiberCoeff u φ j‖ ^ 2) =
        (2 * Real.pi) ^ ν * ∑' k : Fin ν → ℤ, ‖u.coeff (k, j)‖ ^ 2 :=
    fun j ↦ torus_parseval_norm_sq (hrow_sum j)
  simp_rw [hj_eq, tsum_mul_left, ← mul_assoc, ← pow_add, add_comm d ν]
  congr 1
  have hsq_swap : Summable fun p : (Fin d → ℤ) × (Fin ν → ℤ) ↦ ‖u.coeff (p.2, p.1)‖ ^ 2 :=
    (Equiv.prodComm (Fin d → ℤ) (Fin ν → ℤ)).summable_iff.mpr
      (summable_norm_sq_of_summable_norm hsum_u)
  rw [← hsq_swap.tsum_prod]
  exact (Equiv.prodComm (Fin d → ℤ) (Fin ν → ℤ)).tsum_eq fun q ↦ ‖u.coeff q‖ ^ 2

private lemma fiberCoeff_spatialLapSpace {ν d : ℕ} {s : ℝ} (u : BeamSpace ν d 0 (s + 2))
    (φ : TwoPiTorus ν) (j : Fin d → ℤ) :
    fiberCoeff (spatialLapSpace u) φ j = -((spatialFreqSq j : ℝ) : ℂ) * fiberCoeff u φ j := by
  dsimp only [fiberCoeff]
  rw [← tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [coeff_spatialLapSpace]; ring

private lemma fiberCoeff_spatialBiharmSpace {ν d : ℕ} {s : ℝ} (u : BeamSpace ν d 0 (s + 4))
    (φ : TwoPiTorus ν) (j : Fin d → ℤ) :
    fiberCoeff (spatialBiharmSpace u) φ j = ((spatialFreqSq j ^ 2 : ℝ) : ℂ) * fiberCoeff u φ j := by
  dsimp only [fiberCoeff]
  rw [← tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [coeff_spatialBiharmSpace]; ring

/-- Fiberwise spatial integration by parts: $\int_{\mathbb{T}^d} (\Delta_x^2 u)(\varphi, x)
w(\varphi, x)\,\mathrm{d}x = \int_{\mathbb{T}^d} (\Delta_x u)(\varphi, x)
(\Delta_x w)(\varphi, x)\,\mathrm{d}x$. -/
theorem integral_spatialBiharmSpace_mul_eq_spatialLapSpace {ν d : ℕ} {s : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (u : BeamSpace ν d 0 (s + 4))
    (w : BeamSpace ν d 0 (s + 2)) (φ : TwoPiTorus ν) :
    (∫ x : TwoPiTorus d,
      evalSpace (spatialBiharmSpace u) (φ, x) *
        evalSpace (inclusionSpace (s' := s) le_rfl (by linarith) w) (φ, x)) =
    ∫ x : TwoPiTorus d,
      evalSpace (spatialLapSpace (inclusionSpace (s' := s + 2) le_rfl (by linarith) u)) (φ, x) *
        evalSpace (spatialLapSpace w) (φ, x) := by
  rw [integral_evalSpace_mul_spatial hs, integral_evalSpace_mul_spatial hs]
  congr 2; refine tsum_congr fun j ↦ ?_
  rw [fiberCoeff_spatialBiharmSpace, fiberCoeff_spatialLapSpace, fiberCoeff_spatialLapSpace]
  have hu_eq : fiberCoeff (inclusionSpace (s' := s + 2) le_rfl (by linarith) u) φ j =
      fiberCoeff u φ j := rfl
  have hw_eq : fiberCoeff (inclusionSpace (s' := s) le_rfl (by linarith) w) φ j =
      fiberCoeff w φ j := rfl
  rw [hu_eq, hw_eq, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

/-- $L^\infty \times L^2 \to \ell^2$ product bound on `BeamAngleSpace ν 0 s` ($s > \nu/2$). -/
theorem mulAngle_l2_le_of_sup {ν : ℕ} {s B : ℝ} (hs : (ν : ℝ) / 2 < s) (hB : 0 ≤ B)
    (a w : BeamAngleSpace ν 0 s) (ha : ∀ φ : TwoPiTorus ν, |evalAngle a φ| ≤ B) :
    (∑' k : Fin ν → ℤ, ‖(mulAngle le_rfl hs a w).coeff k‖ ^ 2) ≤
      B ^ 2 * ∑' k : Fin ν → ℤ, ‖w.coeff k‖ ^ 2 := by
  have hint_prod : Integrable (fun φ : TwoPiTorus ν ↦ (evalAngle (mulAngle le_rfl hs a w) φ) ^ 2) :=
    ((continuous_evalAngle (mulAngle le_rfl hs a w)
      (Or.inl ⟨le_rfl, hs⟩)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_w : Integrable (fun φ : TwoPiTorus ν ↦ B ^ 2 * (evalAngle w φ) ^ 2) :=
    (continuous_const.mul ((continuous_evalAngle w
      (Or.inl ⟨le_rfl, hs⟩)).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle_int : (∫ φ : TwoPiTorus ν, (evalAngle (mulAngle le_rfl hs a w) φ) ^ 2) ≤
      ∫ φ : TwoPiTorus ν, B ^ 2 * (evalAngle w φ) ^ 2 := by
    refine integral_mono hint_prod hint_w fun φ ↦ ?_
    rw [evalAngle_mulAngle hs a w φ, mul_pow]
    have ha2 : (evalAngle a φ) ^ 2 ≤ B ^ 2 := by
      have habs : |evalAngle a φ| ≤ |B| := (ha φ).trans_eq (abs_of_nonneg hB).symm
      exact sq_le_sq.mpr habs
    exact mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
  rw [integral_sq_evalAngle hs, integral_const_mul, integral_sq_evalAngle hs] at hle_int
  have hmul : (2 * Real.pi) ^ ν * ∑' k : Fin ν → ℤ, ‖(mulAngle le_rfl hs a w).coeff k‖ ^ 2 ≤
      (2 * Real.pi) ^ ν * (B ^ 2 * ∑' k : Fin ν → ℤ, ‖w.coeff k‖ ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left hmul (pow_pos Real.two_pi_pos ν)

/-- For a nonnegative angle function $0 \le b(\varphi) \le B$, its $\ell^2$ Fourier energy is at
most $B \mathrm{Re}\,\widehat{b}(0)$. -/
theorem angle_l2_le_sup_mul_coeff_zero_re {ν : ℕ} {s B : ℝ} (hs : (ν : ℝ) / 2 < s)
    (b : BeamAngleSpace ν 0 s)
    (hnn : ∀ φ : TwoPiTorus ν, 0 ≤ evalAngle b φ)
    (hle : ∀ φ : TwoPiTorus ν, evalAngle b φ ≤ B) :
    (∑' k : Fin ν → ℤ, ‖b.coeff k‖ ^ 2) ≤ B * (b.coeff 0).re := by
  have hint_sq : Integrable (fun φ : TwoPiTorus ν ↦ (evalAngle b φ) ^ 2) :=
    ((continuous_evalAngle b (Or.inl ⟨le_rfl, hs⟩)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_lin : Integrable (fun φ : TwoPiTorus ν ↦ B * evalAngle b φ) :=
    (continuous_const.mul (continuous_evalAngle b
      (Or.inl ⟨le_rfl, hs⟩))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle_int : (∫ φ : TwoPiTorus ν, (evalAngle b φ) ^ 2) ≤
      ∫ φ : TwoPiTorus ν, B * evalAngle b φ :=
    integral_mono hint_sq hint_lin fun φ ↦ by nlinarith [hnn φ, hle φ]
  rw [integral_sq_evalAngle hs, integral_const_mul,
    integral_evalAngle b (Or.inl ⟨le_rfl, hs⟩)] at hle_int
  have hmul : (2 * Real.pi) ^ ν * ∑' k : Fin ν → ℤ, ‖b.coeff k‖ ^ 2 ≤
      (2 * Real.pi) ^ ν * (B * (b.coeff 0).re) := by linarith
  exact le_of_mul_le_mul_left hmul (pow_pos Real.two_pi_pos ν)

/-- $L^\infty_\varphi \times L^2_{\varphi, x} \to \ell^2$ product bound for `smulAngleZeroMean`. -/
theorem smulAngleZeroMean_l2_le_of_sup {ν d : ℕ} {s B : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (hs_nu : (ν : ℝ) / 2 < s) (hB : 0 ≤ B)
    (a : BeamAngleSpace ν 0 s) (w : BeamZeroMeanSpace ν d 0 s)
    (ha : ∀ φ : TwoPiTorus ν, |evalAngle a φ| ≤ B) :
    (∑' p : (Fin ν → ℤ) × (Fin d → ℤ), ‖(smulAngleZeroMean le_rfl hs_nu a w).coeff p‖ ^ 2) ≤
      B ^ 2 * ∑' p : (Fin ν → ℤ) × (Fin d → ℤ), ‖w.coeff p‖ ^ 2 := by
  have hmul_eq : (smulAngleZeroMean le_rfl hs_nu a w).toBeamSpace =
      mulAngleSpace le_rfl hs_nu a w.toBeamSpace := by
    ext ⟨k, j⟩
    rw [BeamZeroMeanSpace.coeff_toBeamSpace, coeff_smulAngleZeroMean, coeff_mulAngleSpace]
    have heq : (fun l : Fin ν → ℤ ↦ a.coeff (k - l) * w.coeff (l, j)) =
        (fun l : Fin ν → ℤ ↦ a.coeff l * w.toBeamSpace.coeff (k - l, j)) ∘ (fun l ↦ k - l) := by
      ext l; simp [sub_sub_cancel]
    rw [heq]
    exact (Equiv.subLeft k).tsum_eq
      (fun l : Fin ν → ℤ ↦ a.coeff l * w.toBeamSpace.coeff (k - l, j))
  let prodSpace := (smulAngleZeroMean le_rfl hs_nu a w).toBeamSpace
  have hint_prod : Integrable (fun p : TwoPiTorus ν × TwoPiTorus d ↦ (evalSpace prodSpace p) ^ 2) :=
    ((continuous_evalSpace prodSpace (Or.inl ⟨le_rfl, hs⟩)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_w : Integrable (fun p : TwoPiTorus ν × TwoPiTorus d ↦
      B ^ 2 * (evalSpace w.toBeamSpace p) ^ 2) :=
    (continuous_const.mul ((continuous_evalSpace w.toBeamSpace
      (Or.inl ⟨le_rfl, hs⟩)).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle_int : (∫ p : TwoPiTorus ν × TwoPiTorus d, (evalSpace prodSpace p) ^ 2) ≤
      ∫ p : TwoPiTorus ν × TwoPiTorus d, B ^ 2 * (evalSpace w.toBeamSpace p) ^ 2 := by
    refine integral_mono hint_prod hint_w fun p ↦ ?_
    dsimp only [prodSpace]
    rw [hmul_eq, evalSpace_mulAngleSpace hs_nu hs a w.toBeamSpace p, mul_pow]
    have ha2 : (evalAngle a p.1) ^ 2 ≤ B ^ 2 := by
      have habs : |evalAngle a p.1| ≤ |B| := (ha p.1).trans_eq (abs_of_nonneg hB).symm
      exact sq_le_sq.mpr habs
    exact mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
  rw [integral_sq_evalSpace hs prodSpace, integral_const_mul,
    integral_sq_evalSpace hs w.toBeamSpace] at hle_int
  simp only [prodSpace, BeamZeroMeanSpace.coeff_toBeamSpace] at hle_int
  have hmul : (2 * Real.pi) ^ (ν + d) *
        ∑' p : (Fin ν → ℤ) × (Fin d → ℤ), ‖(smulAngleZeroMean le_rfl hs_nu a w).coeff p‖ ^ 2 ≤
      (2 * Real.pi) ^ (ν + d) *
        (B ^ 2 * ∑' p : (Fin ν → ℤ) × (Fin d → ℤ), ‖w.coeff p‖ ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left hmul (pow_pos Real.two_pi_pos (ν + d))

/-- Countable $\ell^2$ Cauchy–Schwarz inequality for nonnegative real series. -/
theorem tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {f g : ι → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hg_nn : ∀ i, 0 ≤ g i)
    (hf : Summable fun i ↦ f i ^ 2) (hg : Summable fun i ↦ g i ^ 2) :
    Summable (fun i ↦ f i * g i) ∧
      (∑' i, f i * g i) ≤ Real.sqrt (∑' i, f i ^ 2) * Real.sqrt (∑' i, g i ^ 2) := by
  have hfg : Summable fun i ↦ f i * g i := by
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hf_nn i) (hg_nn i)) (fun i ↦ ?_)
      ((hf.add hg).mul_left (1 / 2 : ℝ))
    nlinarith [sq_nonneg (f i - g i)]
  refine ⟨hfg, ?_⟩
  set A := Real.sqrt (∑' i, f i ^ 2)
  set B := Real.sqrt (∑' i, g i ^ 2)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hsum_f_nn : 0 ≤ ∑' i, f i ^ 2 := tsum_nonneg fun i ↦ sq_nonneg (f i)
  have hsum_g_nn : 0 ≤ ∑' i, g i ^ 2 := tsum_nonneg fun i ↦ sq_nonneg (g i)
  have hA_sq : A ^ 2 = ∑' i, f i ^ 2 := Real.sq_sqrt hsum_f_nn
  have hB_sq : B ^ 2 = ∑' i, g i ^ 2 := Real.sq_sqrt hsum_g_nn
  by_cases hA0 : A = 0
  · have hf0 : ∀ i, f i = 0 := fun i ↦ by
      have hle : f i ^ 2 ≤ ∑' j, f j ^ 2 := hf.le_tsum i fun j _ ↦ sq_nonneg (f j)
      have hsq0 : ∑' j, f j ^ 2 = 0 := by nlinarith [hA_sq, hA0]
      nlinarith [hf_nn i, sq_nonneg (f i)]
    simp [hf0, hA0]
  · by_cases hB0 : B = 0
    · have hg0 : ∀ i, g i = 0 := fun i ↦ by
        have hle : g i ^ 2 ≤ ∑' j, g j ^ 2 := hg.le_tsum i fun j _ ↦ sq_nonneg (g j)
        have hsq0 : ∑' j, g j ^ 2 = 0 := by nlinarith [hB_sq, hB0]
        nlinarith [hg_nn i, sq_nonneg (g i)]
      simp [hg0, hB0]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hpt : ∀ i, 2 * A * B * (f i * g i) ≤ B ^ 2 * f i ^ 2 + A ^ 2 * g i ^ 2 := fun i ↦ by
        nlinarith [sq_nonneg (B * f i - A * g i)]
      have hsum_lhs : Summable fun i ↦ 2 * A * B * (f i * g i) := hfg.mul_left (2 * A * B)
      have hsum_rhs : Summable fun i ↦ B ^ 2 * f i ^ 2 + A ^ 2 * g i ^ 2 :=
        (hf.mul_left (B ^ 2)).add (hg.mul_left (A ^ 2))
      have hts := Summable.tsum_le_tsum hpt hsum_lhs hsum_rhs
      rw [tsum_mul_left, Summable.tsum_add (hf.mul_left (B ^ 2)) (hg.mul_left (A ^ 2)),
        tsum_mul_left, tsum_mul_left, ← hA_sq, ← hB_sq] at hts
      have hAB_pos : 0 < 2 * A * B := by positivity
      have hts' : (2 * A * B) * ∑' i, f i * g i ≤ (2 * A * B) * (A * B) := by
        calc (2 * A * B) * ∑' i, f i * g i
            ≤ B ^ 2 * A ^ 2 + A ^ 2 * B ^ 2 := hts
          _ = (2 * A * B) * (A * B) := by ring
      exact le_of_mul_le_mul_left hts' hAB_pos

lemma summable_coeff_norm_sq_angle {ν : ℕ} {s : ℝ} (hs : 0 ≤ s) (a : BeamAngleSpace ν 0 s) :
    Summable fun k : Fin ν → ℤ ↦ ‖a.coeff k‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) a.summable_norm_sq
  have hbr : 1 ≤ angleBracket k ^ (2 * s) :=
    Real.one_le_rpow (one_le_angleBracket k) (by linarith)
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  exact le_mul_of_one_le_right (sq_nonneg _) hbr

lemma summable_coeff_norm_sq_zeroMean {ν d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (w : BeamZeroMeanSpace ν d 0 s) :
    Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ‖w.coeff p‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun p ↦ ?_) w.summable_norm_sq
  have hbr : 1 ≤ spatiotemporalBracket p.1 p.2 ^ (2 * s) :=
    Real.one_le_rpow (one_le_spatiotemporalBracket p.1 p.2) (by linarith)
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  exact le_mul_of_one_le_right (sq_nonneg _) hbr

lemma summable_spatialFreqSq_mul_norm_sq {ν d : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (w : BeamZeroMeanSpace ν d 0 s) :
    Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ spatialFreqSq p.2 * ‖w.coeff p‖ ^ 2 := by
  refine Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (spatialFreqSq_nonneg p.2) (sq_nonneg _)) (fun p ↦ ?_) w.summable_norm_sq
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  have h1 : spatialFreqSq p.2 ≤ spatiotemporalBracket p.1 p.2 ^ (2 : ℝ) := by
    rw [Real.rpow_two, ← sq_spatialFreqNorm]
    exact pow_le_pow_left₀ (spatialFreqNorm_nonneg p.2)
      (spatialFreqNorm_le_spatiotemporalBracket p.1 p.2) 2
  have h2 : spatiotemporalBracket p.1 p.2 ^ (2 : ℝ) ≤
      spatiotemporalBracket p.1 p.2 ^ (2 * s) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_spatiotemporalBracket p.1 p.2) (by linarith)
  have hle := h1.trans h2
  nlinarith [sq_nonneg ‖w.coeff p‖]

/-- Single-mode $\ell^2$ Cauchy–Schwarz bound on the $0$-th Fourier mode of `mulAngle`. -/
theorem norm_coeff_mulAngle_zero_le_sqrt_mul_sqrt {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s)
    (a w : BeamAngleSpace ν 0 s) :
    ‖(mulAngle le_rfl hs a w).coeff 0‖ ≤
      Real.sqrt (∑' k : Fin ν → ℤ, ‖a.coeff k‖ ^ 2) *
        Real.sqrt (∑' k : Fin ν → ℤ, ‖w.coeff k‖ ^ 2) := by
  have hs0 : 0 ≤ s := le_trans (by positivity) hs.le
  have ha_sq : Summable fun l : Fin ν → ℤ ↦ ‖a.coeff (0 - l)‖ ^ 2 := by
    have heq : (fun l : Fin ν → ℤ ↦ ‖a.coeff (0 - l)‖ ^ 2) =
        (fun k : Fin ν → ℤ ↦ ‖a.coeff k‖ ^ 2) ∘ Equiv.subLeft (0 : Fin ν → ℤ) := rfl
    rw [heq]
    exact (Equiv.subLeft (0 : Fin ν → ℤ)).summable_iff.mpr (summable_coeff_norm_sq_angle hs0 a)
  have hw_sq := summable_coeff_norm_sq_angle hs0 w
  obtain ⟨hfg_sum, hcs⟩ := tsum_mul_le_sqrt_mul_sqrt
    (fun l ↦ norm_nonneg (a.coeff (0 - l))) (fun l ↦ norm_nonneg (w.coeff l)) ha_sq hw_sq
  have hnorm_sum : Summable fun l : Fin ν → ℤ ↦ ‖a.coeff (0 - l) * w.coeff l‖ :=
    hfg_sum.congr fun l ↦ (norm_mul _ _).symm
  rw [coeff_mulAngle]
  have hts_eq : (∑' l : Fin ν → ℤ, ‖a.coeff (0 - l)‖ ^ 2) = ∑' k : Fin ν → ℤ, ‖a.coeff k‖ ^ 2 :=
    (Equiv.subLeft (0 : Fin ν → ℤ)).tsum_eq fun k ↦ ‖a.coeff k‖ ^ 2
  calc ‖∑' l : Fin ν → ℤ, a.coeff (0 - l) * w.coeff l‖
      ≤ ∑' l : Fin ν → ℤ, ‖a.coeff (0 - l) * w.coeff l‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' l : Fin ν → ℤ, ‖a.coeff (0 - l)‖ * ‖w.coeff l‖ :=
        tsum_congr fun l ↦ norm_mul _ _
    _ ≤ Real.sqrt (∑' l : Fin ν → ℤ, ‖a.coeff (0 - l)‖ ^ 2) *
          Real.sqrt (∑' k : Fin ν → ℤ, ‖w.coeff k‖ ^ 2) := hcs
    _ = Real.sqrt (∑' k : Fin ν → ℤ, ‖a.coeff k‖ ^ 2) *
          Real.sqrt (∑' k : Fin ν → ℤ, ‖w.coeff k‖ ^ 2) := by rw [hts_eq]

private lemma summable_mul_star_of_summable_norm {ι : Type*} {c₁ c₂ : ι → ℂ}
    (hc₁ : Summable fun i ↦ ‖c₁ i‖) (hc₂ : Summable fun i ↦ ‖c₂ i‖) :
    Summable fun i ↦ c₁ i * star (c₂ i) := by
  have hprod := hc₁.mul_of_nonneg hc₂ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hinj : Function.Injective (fun i : ι ↦ (i, i)) := fun _ _ h ↦ (Prod.mk.inj h).1
  exact .of_norm <| (hprod.comp_injective hinj).congr fun i ↦ by
    dsimp only [Function.comp_apply]; rw [norm_mul, norm_star]

private lemma re_tsum_I_mul_ofReal_eq_zero {ι : Type*} {f : ι → ℝ}
    (hf : Summable fun i ↦ Complex.I * (f i : ℂ)) :
    (∑' i, Complex.I * (f i : ℂ)).re = 0 := by
  have hre := ContinuousLinearMap.map_tsum Complex.reCLM hf
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    one_mul, Complex.ofReal_im, sub_zero, Complex.ofReal_re, tsum_zero] at hre
  exact hre

/-- Full $L^2(\mathbb{T}^\nu)$ Parseval inner-product identity for `BeamAngleSpace ν 0 s`
($s > \nu/2$). -/
theorem integral_evalAngle_mul {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s)
    (a b : BeamAngleSpace ν 0 s) :
    (∫ φ : TwoPiTorus ν, evalAngle a φ * evalAngle b φ) =
      (2 * Real.pi) ^ ν * (∑' k : Fin ν → ℤ, a.coeff k * star (b.coeff k)).re := by
  have ha := summable_norm_coeff_angle a (Or.inl ⟨le_rfl, hs⟩)
  have hb := summable_norm_coeff_angle b (Or.inl ⟨le_rfl, hs⟩)
  have hcont_a : Continuous (evalAngle a) := continuous_evalAngle a (Or.inl ⟨le_rfl, hs⟩)
  have hcont_b : Continuous (evalAngle b) := continuous_evalAngle b (Or.inl ⟨le_rfl, hs⟩)
  have hint_real : Integrable (fun φ : TwoPiTorus ν ↦ evalAngle a φ * evalAngle b φ) :=
    (hcont_a.mul hcont_b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_c : Integrable (fun φ : TwoPiTorus ν ↦ ((evalAngle a φ * evalAngle b φ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.integrable_comp hint_real
  have hre_comm := Complex.reCLM.integral_comp_comm hint_c
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre_comm
  rw [hre_comm]
  have hreal_a : ∀ φ : TwoPiTorus ν,
      ((evalAngle a φ : ℝ) : ℂ) = ∑' k : Fin ν → ℤ, a.coeff k * torusFourier k φ := fun φ ↦
    Complex.ext rfl (evalAngle_series_im_eq_zero a (Or.inl ⟨le_rfl, hs⟩) φ).symm
  have hreal_b : ∀ φ : TwoPiTorus ν,
      ((evalAngle b φ : ℝ) : ℂ) = ∑' k : Fin ν → ℤ, b.coeff k * torusFourier k φ := fun φ ↦
    Complex.ext rfl (evalAngle_series_im_eq_zero b (Or.inl ⟨le_rfl, hs⟩) φ).symm
  have hcongr : (∫ φ : TwoPiTorus ν, ((evalAngle a φ * evalAngle b φ : ℝ) : ℂ)) =
      ∫ φ : TwoPiTorus ν,
        (∑' k : Fin ν → ℤ, a.coeff k * torusFourier k φ) *
          star (∑' l : Fin ν → ℤ, b.coeff l * torusFourier l φ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    dsimp only
    rw [Complex.ofReal_mul, ← hreal_a φ, ← hreal_b φ, Complex.star_def, Complex.conj_ofReal]
  rw [hcongr, torus_parseval_complex ha hb, Complex.re_ofReal_mul]

/-- Full spacetime $L^2(\mathbb{T}^\nu \times \mathbb{T}^d)$ Parseval inner-product identity
for `BeamSpace ν d 0 s` ($s > (\nu + d)/2$). -/
theorem integral_evalSpace_mul {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (u w : BeamSpace ν d 0 s) :
    (∫ p : TwoPiTorus ν × TwoPiTorus d, evalSpace u p * evalSpace w p) =
      (2 * Real.pi) ^ (ν + d) *
        (∑' q : (Fin ν → ℤ) × (Fin d → ℤ), u.coeff q * star (w.coeff q)).re := by
  have hu := summable_norm_coeff_space u (Or.inl ⟨le_rfl, hs⟩)
  have hw := summable_norm_coeff_space w (Or.inl ⟨le_rfl, hs⟩)
  have hcont_u : Continuous (evalSpace u) := continuous_evalSpace u (Or.inl ⟨le_rfl, hs⟩)
  have hcont_w : Continuous (evalSpace w) := continuous_evalSpace w (Or.inl ⟨le_rfl, hs⟩)
  have hint_real :
      Integrable (fun p : TwoPiTorus ν × TwoPiTorus d ↦ evalSpace u p * evalSpace w p) :=
    (hcont_u.mul hcont_w).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_c :
      Integrable (fun p : TwoPiTorus ν × TwoPiTorus d ↦ ((evalSpace u p * evalSpace w p : ℝ) : ℂ))
        :=
    Complex.ofRealCLM.integrable_comp hint_real
  have hre_comm := Complex.reCLM.integral_comp_comm hint_c
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre_comm
  rw [hre_comm]
  have hprod_norm :
      Summable fun r : ((Fin ν → ℤ) × (Fin d → ℤ)) × ((Fin ν → ℤ) × (Fin d → ℤ)) ↦
        ‖u.coeff r.1 * star (w.coeff r.2)‖ := by
    simpa only [norm_mul, norm_star] using
      hu.mul_of_nonneg hw (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  let term (r : ((Fin ν → ℤ) × (Fin d → ℤ)) × ((Fin ν → ℤ) × (Fin d → ℤ)))
      (p : TwoPiTorus ν × TwoPiTorus d) : ℂ :=
    (u.coeff r.1 * star (w.coeff r.2)) *
      (torusFourier (r.1.1 + -r.2.1) p.1 * torusFourier (r.1.2 + -r.2.2) p.2)
  have hpt : ∀ p : TwoPiTorus ν × TwoPiTorus d,
      ((evalSpace u p * evalSpace w p : ℝ) : ℂ) = ∑' r, term r p := fun p ↦ by
    have hs_u : Summable fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦
        u.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2) :=
      .of_norm <| hu.congr fun q ↦ by
        rw [norm_mul, norm_mul, norm_torusFourier, norm_torusFourier, mul_one, mul_one]
    have hs_w_raw : Summable fun l : (Fin ν → ℤ) × (Fin d → ℤ) ↦
        w.coeff l * (torusFourier l.1 p.1 * torusFourier l.2 p.2) :=
      .of_norm <| hw.congr fun l ↦ by
        rw [norm_mul, norm_mul, norm_torusFourier, norm_torusFourier, mul_one, mul_one]
    have hs_w : Summable fun l : (Fin ν → ℤ) × (Fin d → ℤ) ↦
        star (w.coeff l) * (torusFourier (-l.1) p.1 * torusFourier (-l.2) p.2) :=
      .of_norm <| hw.congr fun l ↦ by
        rw [norm_mul, norm_mul, norm_star, norm_torusFourier, norm_torusFourier, mul_one, mul_one]
    have hstar : star (∑' l : (Fin ν → ℤ) × (Fin d → ℤ),
          w.coeff l * (torusFourier l.1 p.1 * torusFourier l.2 p.2)) =
        ∑' l : (Fin ν → ℤ) × (Fin d → ℤ),
          star (w.coeff l) * (torusFourier (-l.1) p.1 * torusFourier (-l.2) p.2) := by
      have hm := ContinuousLinearMap.map_tsum ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) hs_w_raw
      change star (∑' l, w.coeff l * (torusFourier l.1 p.1 * torusFourier l.2 p.2)) =
        ∑' l, star (w.coeff l * (torusFourier l.1 p.1 * torusFourier l.2 p.2)) at hm
      rw [hm]
      refine tsum_congr fun l ↦ ?_
      rw [star_mul', star_mul', torusFourier_neg, torusFourier_neg, mul_comm, mul_assoc]
    have hprod_p :
        Summable fun r : ((Fin ν → ℤ) × (Fin d → ℤ)) × ((Fin ν → ℤ) × (Fin d → ℤ)) ↦
          (u.coeff r.1 * (torusFourier r.1.1 p.1 * torusFourier r.1.2 p.2)) *
            (star (w.coeff r.2) * (torusFourier (-r.2.1) p.1 * torusFourier (-r.2.2) p.2)) :=
      .of_norm <| hprod_norm.congr fun r ↦ by
        simp only [norm_mul, norm_star, norm_torusFourier, mul_one]
    have hreal_u : ((evalSpace u p : ℝ) : ℂ) =
        ∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
          u.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2) :=
      Complex.ext rfl (evalSpace_series_im_eq_zero u (Or.inl ⟨le_rfl, hs⟩) p).symm
    have hreal_w : ((evalSpace w p : ℝ) : ℂ) =
        ∑' l : (Fin ν → ℤ) × (Fin d → ℤ),
          w.coeff l * (torusFourier l.1 p.1 * torusFourier l.2 p.2) :=
      Complex.ext rfl (evalSpace_series_im_eq_zero w (Or.inl ⟨le_rfl, hs⟩) p).symm
    have hconj : ((evalSpace w p : ℝ) : ℂ) = star ((evalSpace w p : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [Complex.ofReal_mul, hconj, hreal_u, hreal_w, hstar, hs_u.tsum_mul_tsum hs_w hprod_p]
    refine tsum_congr fun r ↦ ?_
    dsimp only [term]
    rw [torusFourier_add_mode, torusFourier_add_mode]
    ring
  have hcongr : (∫ p : TwoPiTorus ν × TwoPiTorus d, ((evalSpace u p * evalSpace w p : ℝ) : ℂ)) =
      ∫ p : TwoPiTorus ν × TwoPiTorus d, ∑' r, term r p :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hcongr]
  have htsum_int : (∫ p : TwoPiTorus ν × TwoPiTorus d, ∑' r, term r p) =
      ∑' r, ∫ p : TwoPiTorus ν × TwoPiTorus d, term r p := by
    refine integral_tsum (fun r ↦ (continuous_const.mul
      (((torusFourier (r.1.1 + -r.2.1)).continuous.comp continuous_fst).mul
        ((torusFourier (r.1.2 + -r.2.2)).continuous.comp continuous_snd))).aestronglyMeasurable)
      ?_
    have hvol : (volume : Measure (TwoPiTorus ν × TwoPiTorus d)) Set.univ =
        ENNReal.ofReal ((2 * Real.pi) ^ (ν + d)) := by
      rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod, volume_twoPiTorus_univ,
        volume_twoPiTorus_univ, ← ENNReal.ofReal_mul (pow_nonneg Real.two_pi_pos.le ν), ← pow_add]
    have hterm : ∀ r, (∫⁻ p : TwoPiTorus ν × TwoPiTorus d, ‖term r p‖ₑ) =
        ENNReal.ofReal ((2 * Real.pi) ^ (ν + d) * ‖u.coeff r.1 * star (w.coeff r.2)‖) :=
        fun r ↦ by
      have hconst : ∀ p, ‖term r p‖ₑ = ENNReal.ofReal ‖u.coeff r.1 * star (w.coeff r.2)‖ :=
          fun p ↦ by
        rw [← ofReal_norm]; simp [term, norm_torusFourier]
      simp_rw [hconst]
      rw [lintegral_const, hvol, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hprod_norm.mul_left _)]
    exact ENNReal.ofReal_ne_top
  rw [htsum_int]
  have hsingle : ∀ r : ((Fin ν → ℤ) × (Fin d → ℤ)) × ((Fin ν → ℤ) × (Fin d → ℤ)),
      (∫ p : TwoPiTorus ν × TwoPiTorus d, term r p) =
        if r.1 = r.2 then
          (((2 * Real.pi) ^ (ν + d) : ℝ) : ℂ) * (u.coeff r.1 * star (w.coeff r.2))
        else 0 := fun ⟨⟨k₁, j₁⟩, ⟨k₂, j₂⟩⟩ ↦ by
    dsimp only [term]
    rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul, integral_torusFourier,
      integral_torusFourier]
    by_cases hk : k₁ = k₂ <;> by_cases hj : j₁ = j₂
    · subst hk hj; simp [pow_add]; ring
    · have hne : j₁ + -j₂ ≠ 0 := fun h ↦ hj (eq_of_sub_eq_zero h)
      simp [hk, hj, hne]
    · have hne : k₁ + -k₂ ≠ 0 := fun h ↦ hk (eq_of_sub_eq_zero h)
      simp [hk, hj, hne]
    · have hne1 : k₁ + -k₂ ≠ 0 := fun h ↦ hk (eq_of_sub_eq_zero h)
      have hne2 : j₁ + -j₂ ≠ 0 := fun h ↦ hj (eq_of_sub_eq_zero h)
      simp [hk, hj, hne1, hne2]
  simp_rw [hsingle]
  have hinj : Function.Injective (fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦ (q, q)) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  rw [← hinj.tsum_eq]
  · simp only [↓reduceIte]
    rw [tsum_mul_left, Complex.re_ofReal_mul]
  · rintro ⟨q₁, q₂⟩ hq
    simp only [Function.mem_support, ne_eq] at hq
    have hqq : q₁ = q₂ := by by_contra hne; exact hq (by simp [hne])
    exact Set.mem_range.mpr ⟨q₁, by rw [hqq]⟩

/-- $L^2(\mathbb{T}^\nu)$ skew-symmetry of $\omega \cdot \nabla_\varphi$ on
`BeamAngleSpace ν 0 (s + 1)`. -/
theorem integral_omegaDerivAngle_mul_self {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (a : BeamAngleSpace ν 0 (s + 1)) :
    (∫ φ : TwoPiTorus ν,
      evalAngle (omegaDerivAngle ω a) φ *
        evalAngle (inclusionAngle (s' := s) le_rfl (by linarith) a) φ) = 0 := by
  rw [integral_evalAngle_mul hs]
  have hsum := summable_mul_star_of_summable_norm
    (summable_norm_coeff_angle (omegaDerivAngle ω a) (Or.inl ⟨le_rfl, hs⟩))
    (summable_norm_coeff_angle (inclusionAngle (s' := s) le_rfl (by linarith) a)
      (Or.inl ⟨le_rfl, hs⟩))
  have hterm : ∀ k : Fin ν → ℤ,
      (omegaDerivAngle ω a).coeff k *
        star ((inclusionAngle (s' := s) le_rfl (by linarith) a).coeff k) =
        Complex.I * ((freqPairing k ω.ofLp * ‖a.coeff k‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
    rw [coeff_omegaDerivAngle, coeff_inclusionAngle]
    have hz : a.coeff k * star (a.coeff k) = ((‖a.coeff k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc Complex.I * (freqPairing k ω.ofLp : ℂ) * a.coeff k * star (a.coeff k)
        = Complex.I * (freqPairing k ω.ofLp : ℂ) * (a.coeff k * star (a.coeff k)) := by ring
      _ = Complex.I * ((freqPairing k ω.ofLp * ‖a.coeff k‖ ^ 2 : ℝ) : ℂ) := by
          rw [hz, Complex.ofReal_mul]; ring
  simp_rw [hterm] at hsum ⊢
  rw [re_tsum_I_mul_ofReal_eq_zero hsum, mul_zero]

/-- $L^2(\mathbb{T}^\nu \times \mathbb{T}^d)$ skew-symmetry of $\omega \cdot \nabla_\varphi$ on
`BeamSpace ν d 0 (s + 1)`. -/
theorem integral_omegaDerivSpace_mul_self {ν d : ℕ} {s : ℝ} (hs : ((ν + d : ℝ) / 2) < s)
    (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamSpace ν d 0 (s + 1)) :
    (∫ p : TwoPiTorus ν × TwoPiTorus d,
      evalSpace (omegaDerivSpace ω u) p *
        evalSpace (inclusionSpace (s' := s) le_rfl (by linarith) u) p) = 0 := by
  rw [integral_evalSpace_mul hs]
  have hsum := summable_mul_star_of_summable_norm
    (summable_norm_coeff_space (omegaDerivSpace ω u) (Or.inl ⟨le_rfl, hs⟩))
    (summable_norm_coeff_space (inclusionSpace (s' := s) le_rfl (by linarith) u)
      (Or.inl ⟨le_rfl, hs⟩))
  have hterm : ∀ q : (Fin ν → ℤ) × (Fin d → ℤ),
      (omegaDerivSpace ω u).coeff q *
        star ((inclusionSpace (s' := s) le_rfl (by linarith) u).coeff q) =
        Complex.I * ((freqPairing q.1 ω.ofLp * ‖u.coeff q‖ ^ 2 : ℝ) : ℂ) := fun q ↦ by
    rw [coeff_omegaDerivSpace, coeff_inclusionSpace]
    have hz : u.coeff q * star (u.coeff q) = ((‖u.coeff q‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc Complex.I * (freqPairing q.1 ω.ofLp : ℂ) * u.coeff q * star (u.coeff q)
        = Complex.I * (freqPairing q.1 ω.ofLp : ℂ) * (u.coeff q * star (u.coeff q)) := by ring
      _ = Complex.I * ((freqPairing q.1 ω.ofLp * ‖u.coeff q‖ ^ 2 : ℝ) : ℂ) := by
          rw [hz, Complex.ofReal_mul]; ring
  simp_rw [hterm] at hsum ⊢
  rw [re_tsum_I_mul_ofReal_eq_zero hsum, mul_zero]

private lemma integral_realMult_mul_omegaDerivSpace_eq_zero {ν d : ℕ} {s r : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d 0 r) (hr : s + 1 ≤ r)
    (v : BeamSpace ν d 0 s) (m : (Fin ν → ℤ) × (Fin d → ℤ) → ℝ)
    (hv : ∀ q, v.coeff q = (m q : ℂ) * u.coeff q) :
    (∫ p : TwoPiTorus ν × TwoPiTorus d,
      evalSpace v p *
        evalSpace (omegaDerivSpace (s := s) ω
          (inclusionSpace (s' := s + 1) le_rfl hr u)) p) = 0 := by
  rw [integral_evalSpace_mul hs]
  have hsum := summable_mul_star_of_summable_norm
    (summable_norm_coeff_space v (Or.inl ⟨le_rfl, hs⟩))
    (summable_norm_coeff_space
      (omegaDerivSpace (s := s) ω (inclusionSpace (s' := s + 1) le_rfl hr u))
      (Or.inl ⟨le_rfl, hs⟩))
  have hterm : ∀ q : (Fin ν → ℤ) × (Fin d → ℤ),
      v.coeff q *
        star ((omegaDerivSpace (s := s) ω
          (inclusionSpace (s' := s + 1) le_rfl hr u)).coeff q) =
        Complex.I *
          ((-(m q * freqPairing q.1 ω.ofLp * ‖u.coeff q‖ ^ 2) : ℝ) : ℂ) := fun q ↦ by
    have hst : star ((omegaDerivSpace (s := s) ω
          (inclusionSpace (s' := s + 1) le_rfl hr u)).coeff q) =
        -Complex.I * (freqPairing q.1 ω.ofLp : ℂ) * star (u.coeff q) := by
      simp only [coeff_omegaDerivSpace, coeff_inclusionSpace, star_mul', Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal]
    have hz : u.coeff q * star (u.coeff q) = ((‖u.coeff q‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hv q, hst]
    calc ((m q : ℂ) * u.coeff q) *
          (-Complex.I * (freqPairing q.1 ω.ofLp : ℂ) * star (u.coeff q))
        = Complex.I * (-((m q : ℂ) * (freqPairing q.1 ω.ofLp : ℂ))) *
            (u.coeff q * star (u.coeff q)) := by ring
      _ = Complex.I *
            ((-(m q * freqPairing q.1 ω.ofLp * ‖u.coeff q‖ ^ 2) : ℝ) : ℂ) := by
          rw [hz, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  simp_rw [hterm] at hsum ⊢
  rw [re_tsum_I_mul_ofReal_eq_zero hsum, mul_zero]

/-- $L^2(\mathbb{T}^\nu \times \mathbb{T}^d)$ skew-symmetry pairing
$\int (\omega \cdot \nabla_\varphi)^2 u \, (\omega \cdot \nabla_\varphi) u = 0$. -/
theorem integral_omegaDerivSqSpace_mul_omegaDerivSpace {ν d : ℕ} {s : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d 0 (s + 2)) :
    (∫ p : TwoPiTorus ν × TwoPiTorus d,
      evalSpace (omegaDerivSqSpace ω u) p *
        evalSpace (omegaDerivSpace (s := s) ω
          (inclusionSpace (s' := s + 1) le_rfl (by linarith) u)) p) = 0 :=
  integral_realMult_mul_omegaDerivSpace_eq_zero hs ω u (by linarith)
    (omegaDerivSqSpace ω u) (fun q ↦ -(freqPairing q.1 ω.ofLp ^ 2)) fun q ↦ by
      rw [coeff_omegaDerivSqSpace, Complex.ofReal_neg]

/-- $L^2(\mathbb{T}^\nu \times \mathbb{T}^d)$ skew-symmetry pairing
$\int (\Delta^2 u) \, (\omega \cdot \nabla_\varphi) u = 0$. -/
theorem integral_spatialBiharmSpace_mul_omegaDerivSpace {ν d : ℕ} {s : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d 0 (s + 4)) :
    (∫ p : TwoPiTorus ν × TwoPiTorus d,
      evalSpace (spatialBiharmSpace u) p *
        evalSpace (omegaDerivSpace (s := s) ω
          (inclusionSpace (s' := s + 1) le_rfl (by linarith) u)) p) = 0 :=
  integral_realMult_mul_omegaDerivSpace_eq_zero hs ω u (by linarith)
    (spatialBiharmSpace u) (fun q ↦ spatialFreqSq q.2 ^ 2) (coeff_spatialBiharmSpace u)

/-- $L^2(\mathbb{T}^\nu \times \mathbb{T}^d)$ skew-symmetry pairing
$\int (\Delta u) \, (\omega \cdot \nabla_\varphi) u = 0$. -/
theorem integral_spatialLapSpace_mul_omegaDerivSpace {ν d : ℕ} {s : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamSpace ν d 0 (s + 2)) :
    (∫ p : TwoPiTorus ν × TwoPiTorus d,
      evalSpace (spatialLapSpace u) p *
        evalSpace (omegaDerivSpace (s := s) ω
          (inclusionSpace (s' := s + 1) le_rfl (by linarith) u)) p) = 0 :=
  integral_realMult_mul_omegaDerivSpace_eq_zero hs ω u (by linarith)
    (spatialLapSpace u) (fun q ↦ -(spatialFreqSq q.2)) fun q ↦ by
      rw [coeff_spatialLapSpace, Complex.ofReal_neg]

/-- Nonnegativity of $\int_{\mathbb{T}^\nu \times \mathbb{T}^d} b(\varphi) w(\varphi, x)^2\,
\mathrm{d}\varphi\,\mathrm{d}x$ when $b(\varphi) \ge 0$ everywhere. -/
theorem integral_mulAngleSpace_self_nonneg {ν d : ℕ} {s : ℝ}
    (hs : ((ν + d : ℝ) / 2) < s) (hs_nu : (ν : ℝ) / 2 < s)
    (b : BeamAngleSpace ν 0 s) (hb : ∀ φ : TwoPiTorus ν, 0 ≤ evalAngle b φ)
    (w : BeamSpace ν d 0 s) :
    0 ≤ ∫ p : TwoPiTorus ν × TwoPiTorus d,
      evalSpace (mulAngleSpace le_rfl hs_nu b w) p * evalSpace w p := by
  refine integral_nonneg fun p ↦ ?_
  rw [evalSpace_mulAngleSpace hs_nu hs]
  have hsq : evalAngle b p.1 * evalSpace w p * evalSpace w p =
      evalAngle b p.1 * (evalSpace w p) ^ 2 := by ring
  rw [hsq]
  exact mul_nonneg (hb p.1) (sq_nonneg _)

/-- Cauchy–Schwarz $L^2$–$L^4$ inequality on `TwoPiTorus ν`:
$\bigl(\int_{\mathbb{T}^\nu} a(\varphi)^2\,\mathrm{d}\varphi\bigr)^2 \le (2\pi)^\nu
\int_{\mathbb{T}^\nu} a(\varphi)^4\,\mathrm{d}\varphi$. -/
theorem sq_integral_sq_evalAngle_le_integral_pow_four {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s)
    (a : BeamAngleSpace ν 0 s) :
    (∫ φ : TwoPiTorus ν, evalAngle a φ ^ 2) ^ 2 ≤
      (2 * Real.pi) ^ ν * ∫ φ : TwoPiTorus ν, evalAngle a φ ^ 4 := by
  have hcont : Continuous (evalAngle a) := continuous_evalAngle a (Or.inl ⟨le_rfl, hs⟩)
  have hint2 : Integrable (fun φ : TwoPiTorus ν ↦ evalAngle a φ ^ 2) :=
    (hcont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint4 : Integrable (fun φ : TwoPiTorus ν ↦ evalAngle a φ ^ 4) :=
    (hcont.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set I₂ : ℝ := ∫ φ : TwoPiTorus ν, evalAngle a φ ^ 2
  set I₄ : ℝ := ∫ φ : TwoPiTorus ν, evalAngle a φ ^ 4
  set V : ℝ := (2 * Real.pi) ^ ν
  have hV_pos : 0 < V := pow_pos Real.two_pi_pos ν
  set t : ℝ := I₂ / V
  have hnn : 0 ≤ ∫ φ : TwoPiTorus ν, (evalAngle a φ ^ 2 - t) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ φ : TwoPiTorus ν,
      (evalAngle a φ ^ 2 - t) ^ 2 = evalAngle a φ ^ 4 - 2 * t * evalAngle a φ ^ 2 + t ^ 2 :=
    fun φ ↦ by ring
  simp_rw [hexp] at hnn
  have hsub_int :
      Integrable (fun φ : TwoPiTorus ν ↦ evalAngle a φ ^ 4 - 2 * t * evalAngle a φ ^ 2) :=
    hint4.sub (hint2.const_mul (2 * t))
  rw [integral_add hsub_int (integrable_const (t ^ 2)),
    integral_sub hint4 (hint2.const_mul (2 * t)), integral_const_mul,
    integral_const_twoPiTorus, smul_eq_mul] at hnn
  have hmul : 0 ≤ V * (I₄ - 2 * t * I₂ + V * t ^ 2) := mul_nonneg hV_pos.le hnn
  have hid : V * (I₄ - 2 * t * I₂ + V * t ^ 2) = V * I₄ - I₂ ^ 2 := by
    dsimp only [t]; field_simp [hV_pos.ne']; ring
  linarith

end TorusParseval

end Papers.arxiv_2401_02628
