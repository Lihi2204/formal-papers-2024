module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogao Feng, Ruyue Tang, Ting Peng,
   "The extremal problem for weighted combined energy and the generalization of Nitsche inequality",
   arXiv:2401.09948 (staged source, 2024-01-18), https://arxiv.org/abs/2401.09948.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09948.Rigidity

/-!
# Rotational Uniqueness of Extremal Mappings for Weighted Combined Energy (`λ ≠ 1`)

This module formalizes the uniqueness-up-to-rotation characterization for Theorem 1.1(`I`)
(`λ ≠ 1`, display `(3.21)`) of Xiaogao Feng, Ruyue Tang, and Ting Peng, *The extremal problem for
weighted combined energy and the generalization of Nitsche inequality* (`arXiv:2401.09948`, staged
source 2024-01-18), together with shared polar-derivative rigidity helpers used for `λ = 1`.

All declarations live in `namespace Papers.arxiv_2401_09948`.

## Main declarations

* `eqOn_rotate_radialExtremal_of_weightedCombinedEnergy_eq`: any finite-energy annulus
  homeomorphism achieving the minimum `𝔼_λ[h]` coincides with a rotation
  `z ↦ exp(β * I) * radialExtremal a b lam r R z` throughout `closedAnnulusZero 1 r` (`(3.21)`).
* `weightedCombinedEnergy_eq_radialExtremal_iff_exists_rotation`: full equality-and-uniqueness
  equivalence for `𝔼_λ[h]` in `ℝ`.
* `weightedCombinedEnergyENNReal_eq_radialExtremal_iff_exists_rotation`: unconditional `ℝ≥0∞`
  equality-and-uniqueness equivalence for `weightedCombinedEnergyENNReal a b lam r`.

## Source correspondence

* Theorem 1.1(I) uniqueness up to rotation and display `(3.21)` (`main.tex`, Sections 1 & 3.1):
  `eqOn_rotate_radialExtremal_of_weightedCombinedEnergy_eq`,
  `weightedCombinedEnergy_eq_radialExtremal_iff_exists_rotation`,
  `weightedCombinedEnergyENNReal_eq_radialExtremal_iff_exists_rotation`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Real Topology

namespace Papers.arxiv_2401_09948

open Complex PaperLib.Complex

/-! ### 1. Shared algebraic and rotation-rigidity helpers -/

section Helpers

lemma radialNormDeriv_sq_le_norm_sq' (h : ℂ → ℂ) (z : ℂ) :
    radialNormDeriv h z ^ 2 ≤ ‖polarNormalDeriv h z‖ ^ 2 := by
  rw [← sq_abs (radialNormDeriv h z)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_radialNormDeriv_le_norm_polarNormalDeriv h z) 2

lemma norm_mul_angularPhaseDeriv_sq_le_norm_sq' (h : ℂ → ℂ) (z : ℂ) :
    (‖h z‖ * angularPhaseDeriv h z) ^ 2 ≤ ‖polarTangentialDeriv h z‖ ^ 2 := by
  rw [← sq_abs (‖h z‖ * angularPhaseDeriv h z), abs_mul, abs_norm]
  exact pow_le_pow_left₀ (by positivity) (norm_mul_abs_angularPhaseDeriv_le h z) 2

lemma polarTangentialDeriv_eq_of_zero_norm_and_phase {h : ℂ → ℂ} {z : ℂ}
    (_hz_pos : 0 < ‖z‖) (hhz_pos : 0 < ‖h z‖)
    (htan_re0 : tangentialNormDeriv h z = 0)
    (hang_eq : angularPhaseDeriv h z = 1 / ‖z‖) :
    polarTangentialDeriv h z = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z := by
  have hhz_ne : h z ≠ 0 := norm_pos_iff.mp hhz_pos
  have hnw : (‖h z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hhz_pos.ne'
  have hdiv_eq : polarTangentialDeriv h z / h z = I * ((1 / ‖z‖ : ℝ) : ℂ) := by
    have him_conj : ((conj (h z) / (‖h z‖ : ℂ)) * polarTangentialDeriv h z).re =
        ‖h z‖ * (polarTangentialDeriv h z / h z).re := by
      have halg : (conj (h z) / (‖h z‖ : ℂ)) * polarTangentialDeriv h z =
          (‖h z‖ : ℂ) * (polarTangentialDeriv h z / h z) := by
        apply mul_right_cancel₀ hhz_ne
        calc ((conj (h z) / (‖h z‖ : ℂ)) * polarTangentialDeriv h z) * h z
            = (polarTangentialDeriv h z / (‖h z‖ : ℂ)) * (h z * conj (h z)) := by ring
          _ = (polarTangentialDeriv h z / (‖h z‖ : ℂ)) * (‖h z‖ : ℂ) ^ 2 := by
              rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
          _ = (‖h z‖ : ℂ) * polarTangentialDeriv h z := by field_simp [hnw]
          _ = ((‖h z‖ : ℂ) * (polarTangentialDeriv h z / h z)) * h z := by
              field_simp [hhz_ne]
      rw [halg, re_ofReal_mul]
    rw [← tangentialNormDeriv_apply, htan_re0] at him_conj
    have hre_div : (polarTangentialDeriv h z / h z).re = 0 :=
      (mul_eq_zero.mp him_conj.symm).resolve_left hhz_pos.ne'
    apply Complex.ext
    · simp [hre_div]
    · simp [← angularPhaseDeriv_apply, hang_eq]
  calc polarTangentialDeriv h z = (polarTangentialDeriv h z / h z) * h z :=
        (div_mul_cancel₀ _ hhz_ne).symm
    _ = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z := by rw [hdiv_eq]

private lemma radialNormDeriv_eq_norm_of_jacobian_and_tangent {h : ℂ → ℂ} {z : ℂ}
    (hz_pos : 0 < ‖z‖) (hhz_pos : 0 < ‖h z‖)
    (hJ_eq : complexJacobian h z = ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖)
    (htan_vec : polarTangentialDeriv h z = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z)
    (htan_norm_eq : ‖polarTangentialDeriv h z‖ = ‖h z‖ / ‖z‖) :
    radialNormDeriv h z = ‖polarNormalDeriv h z‖ := by
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  rw [complexJacobian_eq_im_conj_polarNormalDeriv_mul_polarTangentialDeriv h hz_ne,
    htan_norm_eq, htan_vec] at hJ_eq
  have hconj_re : (conj (polarNormalDeriv h z) * h z).re =
      ‖h z‖ * ((conj (h z) / (‖h z‖ : ℂ)) * polarNormalDeriv h z).re := by
    have hconj_prod : conj (polarNormalDeriv h z) * h z =
        conj ((conj (h z) / (‖h z‖ : ℂ)) * polarNormalDeriv h z) * (‖h z‖ : ℂ) := by
      rw [map_mul, map_div₀, conj_conj, conj_ofReal]
      field_simp [ofReal_ne_zero.mpr hhz_pos.ne']
    rw [hconj_prod, re_mul_ofReal, conj_re]; ring
  have him_id : (conj (polarNormalDeriv h z) * (I * ((1 / ‖z‖ : ℝ) : ℂ) * h z)).im =
      (‖h z‖ / ‖z‖) * radialNormDeriv h z := by
    rw [radialNormDeriv_apply]
    have hfactor : conj (polarNormalDeriv h z) * (I * ((1 / ‖z‖ : ℝ) : ℂ) * h z) =
        ((1 / ‖z‖ : ℝ) : ℂ) * (I * (conj (polarNormalDeriv h z) * h z)) := by ring
    rw [hfactor, im_ofReal_mul]
    simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    rw [hconj_re]; ring
  rw [him_id] at hJ_eq
  exact mul_left_cancel₀ (div_pos hhz_pos hz_pos).ne' (hJ_eq.trans (mul_comm _ _))

private lemma eqOn_rotate_radialExtremal_of_pointwise_equations {a b lam r R : ℝ} {h : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hN : SatisfiesNitsche a b lam r R)
    (hh : IsAnnulusHomeo r R h)
    (hrad : ∀ z ∈ openAnnulusZero 1 r,
      radialNormDeriv h z =
        √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + nitscheAlphaParam a b lam r R) *
          ‖h z‖ ^ lam / (a * ‖z‖))
    (htan : ∀ z ∈ openAnnulusZero 1 r,
      polarTangentialDeriv h z = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z)
    (hdir : ∀ z ∈ openAnnulusZero 1 r, radialNormDeriv h z = ‖polarNormalDeriv h z‖) :
    ∃ β : ℝ, EqOn h (fun z ↦ exp ((β : ℂ) * I) * radialExtremal a b lam r R z)
      (closedAnnulusZero 1 r) := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  set α := nitscheAlphaParam a b lam r R
  set H := radialExtremalProfile a b lam α
  set H' : ℝ → ℝ := fun t ↦ H t / (a * t) * √(b ^ 2 + α * H t ^ (2 * lam - 2))
  have hnorm_ray := norm_eq_radialExtremalProfile_of_ode ha hb hlam hN hh hrad
  have hH_cont := (contDiffOn_radialExtremalProfile (n := 1) ha hb hlam hr hR hN).continuousOn
  have hH_deriv : ∀ t ∈ Ioo 1 r, HasDerivAt H (H' t) t := fun t ht ↦
    hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN (Ioo_subset_Icc_self ht)
  have hH1 : H 1 = 1 := radialExtremalProfile_one hb
    ((neg_sq_le_alphaLowerBound hR.le).trans (nitscheAlphaParam_ge ha hb hlam hr hR hN))
  have hH_pos : ∀ t ∈ Ioo 1 r, 0 < H' t := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hHt_pos := radialExtremalProfile_pos ha hb hlam hr hR hN (Ioo_subset_Icc_self ht)
    have hrad_pos : 0 < b ^ 2 + α * H t ^ (2 * lam - 2) := by
      have hz_t : (t : ℂ) ∈ openAnnulusZero 1 r := by
        rw [mem_openAnnulusZero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; exact ht
      have hρ_mem : H t ∈ Ioo 1 R := by
        have hm := hh.mapsTo_openAnnulusZero hz_t
        simpa [Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          hnorm_ray t (Ioo_subset_Icc_self ht)] using hm
      have hmul : H t ^ (2 * lam - 2) * (b ^ 2 * H t ^ (2 - 2 * lam) + α) =
          b ^ 2 + α * H t ^ (2 * lam - 2) := by
        calc H t ^ (2 * lam - 2) * (b ^ 2 * H t ^ (2 - 2 * lam) + α)
            = b ^ 2 * (H t ^ (2 * lam - 2) * H t ^ (2 - 2 * lam)) +
                α * H t ^ (2 * lam - 2) := by ring
          _ = b ^ 2 + α * H t ^ (2 * lam - 2) := by
              rw [← Real.rpow_add hHt_pos,
                show (2 * lam - 2) + (2 - 2 * lam) = 0 by ring, Real.rpow_zero, mul_one]
      have hrad2_pos : 0 < b ^ 2 * H t ^ (2 - 2 * lam) + α :=
        target_radicand_pos_of_mem_Ioo hb hlam hR
          (nitscheAlphaParam_ge ha hb hlam hr hR hN) hρ_mem
      rw [← hmul]
      exact mul_pos (Real.rpow_pos_of_pos hHt_pos _) hrad2_pos
    exact mul_pos (div_pos hHt_pos (mul_pos ha ht_pos)) (Real.sqrt_pos.mpr hrad_pos)
  obtain ⟨β, hβ⟩ := eqOn_rotate_of_polarDeriv_eq hh hH_cont hH_deriv hH1 hH_pos
    (fun z hz ↦ by
      have hmem := mem_openAnnulusZero_iff.mp hz
      have hnorm_z : ‖h z‖ = H ‖z‖ := by
        have hcirc := circle_profile_eq_of_polarTangentialDeriv_eq hh hmem htan (Complex.arg z)
        rw [Complex.norm_mul_exp_arg_mul_I] at hcirc
        rw [hcirc, norm_mul, norm_exp_ofReal_mul_I, mul_one]
        exact hnorm_ray ‖z‖ (Ioo_subset_Icc_self hmem)
      rw [hrad z hz, hnorm_z]
      have hHt_pos := radialExtremalProfile_pos ha hb hlam hr hR hN (Ioo_subset_Icc_self hmem)
      have hρ_mem : H ‖z‖ ∈ Ioo 1 R := by
        rw [← hnorm_z]; exact hh.mapsTo_openAnnulusZero hz
      have hrad2_pos := target_radicand_pos_of_mem_Ioo hb hlam hR
        (nitscheAlphaParam_ge ha hb hlam hr hR hN) hρ_mem
      have hpos1 : 0 ≤ b ^ 2 + α * H ‖z‖ ^ (2 * lam - 2) := by
        have hmul : H ‖z‖ ^ (2 * lam - 2) * (b ^ 2 * H ‖z‖ ^ (2 - 2 * lam) + α) =
            b ^ 2 + α * H ‖z‖ ^ (2 * lam - 2) := by
          calc H ‖z‖ ^ (2 * lam - 2) * (b ^ 2 * H ‖z‖ ^ (2 - 2 * lam) + α)
              = b ^ 2 * (H ‖z‖ ^ (2 * lam - 2) * H ‖z‖ ^ (2 - 2 * lam)) +
                  α * H ‖z‖ ^ (2 * lam - 2) := by ring
            _ = b ^ 2 + α * H ‖z‖ ^ (2 * lam - 2) := by
                rw [← Real.rpow_add hHt_pos,
                  show (2 * lam - 2) + (2 - 2 * lam) = 0 by ring, Real.rpow_zero, mul_one]
        rw [← hmul]; exact mul_nonneg (Real.rpow_nonneg hHt_pos.le _) hrad2_pos.le
      have hrad_id : √(b ^ 2 * H ‖z‖ ^ (2 - 2 * lam) + α) * H ‖z‖ ^ lam =
          H ‖z‖ * √(b ^ 2 + α * H ‖z‖ ^ (2 * lam - 2)) := by
        have hsq : (√(b ^ 2 * H ‖z‖ ^ (2 - 2 * lam) + α) * H ‖z‖ ^ lam) ^ 2 =
            (H ‖z‖ * √(b ^ 2 + α * H ‖z‖ ^ (2 * lam - 2))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hrad2_pos.le, Real.sq_sqrt hpos1,
            ← Real.rpow_natCast (H ‖z‖ ^ lam) 2, ← Real.rpow_mul hHt_pos.le]
          have hpow1 : H ‖z‖ ^ (2 : ℝ) * H ‖z‖ ^ (2 * lam - 2) =
              H ‖z‖ ^ (lam * (2 : ℕ)) := by rw [← Real.rpow_add hHt_pos]; congr 1; ring
          have hpow2 : H ‖z‖ ^ (2 - 2 * lam) * H ‖z‖ ^ (lam * (2 : ℕ)) =
              H ‖z‖ ^ (2 : ℝ) := by rw [← Real.rpow_add hHt_pos]; congr 1; ring
          calc (b ^ 2 * H ‖z‖ ^ (2 - 2 * lam) + α) * H ‖z‖ ^ (lam * (2 : ℕ))
              = b ^ 2 * (H ‖z‖ ^ (2 - 2 * lam) * H ‖z‖ ^ (lam * (2 : ℕ))) +
                  α * H ‖z‖ ^ (lam * (2 : ℕ)) := by ring
            _ = b ^ 2 * H ‖z‖ ^ (2 : ℝ) +
                  α * (H ‖z‖ ^ (2 : ℝ) * H ‖z‖ ^ (2 * lam - 2)) := by rw [hpow1, hpow2]
            _ = H ‖z‖ ^ (2 : ℝ) * (b ^ 2 + α * H ‖z‖ ^ (2 * lam - 2)) := by ring
            _ = H ‖z‖ ^ 2 * (b ^ 2 + α * H ‖z‖ ^ (2 * lam - 2)) := by rw [Real.rpow_two]
        exact (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hHt_pos.le _))
          (mul_nonneg hHt_pos.le (Real.sqrt_nonneg _))).mp hsq
      dsimp only [H']
      rw [div_mul_eq_mul_div, hrad_id])
    htan hdir
  refine ⟨β, fun z hz ↦ ?_⟩
  have hβz := hβ hz
  dsimp only at hβz ⊢
  rw [hβz, radialExtremal_def, radialExtremalMap_def]
  ring

lemma eqOn_rotate_logPowerExtremal_of_pointwise_equations {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h)
    (hrad : ∀ z ∈ openAnnulusZero 1 r,
      radialNormDeriv h z = (Real.log R / Real.log r) * ‖h z‖ / ‖z‖)
    (htan : ∀ z ∈ openAnnulusZero 1 r,
      polarTangentialDeriv h z = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z)
    (hdir : ∀ z ∈ openAnnulusZero 1 r, radialNormDeriv h z = ‖polarNormalDeriv h z‖) :
    ∃ β : ℝ, EqOn h (fun z ↦ exp ((β : ℂ) * I) * logPowerExtremal r R z)
      (closedAnnulusZero 1 r) := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hlogR : 0 < Real.log R := Real.log_pos hR
  set H := logPowerProfile r R
  set H' : ℝ → ℝ := fun t ↦ (Real.log R / Real.log r) * t ^ (Real.log R / Real.log r - 1)
  have hnorm_ray := norm_eq_logPowerProfile_of_ode hh hrad
  obtain ⟨β, hβ⟩ := eqOn_rotate_of_polarDeriv_eq hh
    (continuousOn_id.rpow_const fun t (ht : t ∈ Icc 1 r) ↦
      Or.inl (zero_lt_one.trans_le ht.1).ne')
    (fun t ht ↦ hasDerivAt_logPowerProfile (zero_lt_one.trans ht.1))
    (logPowerProfile_one r R)
    (fun t ht ↦ by
      have ht_pos : 0 < t := zero_lt_one.trans ht.1
      exact mul_pos (div_pos hlogR hlogr) (Real.rpow_pos_of_pos ht_pos _))
    (fun z hz ↦ by
      have hmem := mem_openAnnulusZero_iff.mp hz
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hmem.1
      have hnorm_z : ‖h z‖ = H ‖z‖ := by
        have hcirc := circle_profile_eq_of_polarTangentialDeriv_eq hh hmem htan (Complex.arg z)
        rw [Complex.norm_mul_exp_arg_mul_I] at hcirc
        rw [hcirc, norm_mul, norm_exp_ofReal_mul_I, mul_one]
        exact hnorm_ray ‖z‖ (Ioo_subset_Icc_self hmem)
      rw [hrad z hz, hnorm_z]
      dsimp only [H, H', logPowerProfile_def]
      calc (Real.log R / Real.log r) * ‖z‖ ^ (Real.log R / Real.log r) / ‖z‖
          = (Real.log R / Real.log r) * (‖z‖ ^ (Real.log R / Real.log r) / ‖z‖ ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
        _ = (Real.log R / Real.log r) * ‖z‖ ^ (Real.log R / Real.log r - 1) := by
              rw [← Real.rpow_sub hz_pos])
    htan hdir
  refine ⟨β, fun z hz ↦ ?_⟩
  have hβz := hβ hz
  dsimp only [id] at hβz ⊢
  rw [hβz, logPowerExtremal_def, logPowerProfile_def]
  ring

private lemma integrableOn_case1_lower_aux {a b lam r R α : ℝ} {h : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hα_nn : 0 ≤ α) (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume) :
    IntegrableOn
      (fun z : ℂ ↦
        (2 * a * α / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
            (radialNormDeriv h z / ‖z‖) * ‖h z‖ ^ (-lam) +
          2 * a * b ^ 2 *
            (‖h z‖ ^ (1 - 3 * lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
            complexJacobian h z -
          α / ‖z‖ ^ 2)
      (openAnnulusZero 1 r) volume := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  have hS_cont : ContinuousOn (fun τ ↦ √(b ^ 2 * τ ^ (2 - 2 * lam) + α)) (Icc 1 R) :=
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc 1 R) ↦
      Or.inl (zero_lt_one.trans_le hτ.1).ne')).add continuousOn_const).sqrt
  have hS_ne : ∀ τ ∈ Icc 1 R, √(b ^ 2 * τ ^ (2 - 2 * lam) + α) ≠ 0 := fun τ hτ ↦
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hb)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hτ.1) _)) hα_nn)).ne'
  have hφ₁_cont : ContinuousOn
      (fun τ ↦ (2 * a * α / √(b ^ 2 * τ ^ (2 - 2 * lam) + α)) * τ ^ (-lam)) (Icc 1 R) :=
    (continuousOn_const.div hS_cont hS_ne).mul
      (continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc 1 R) ↦ Or.inl (zero_lt_one.trans_le hτ.1).ne')
  have hφ₂_cont : ContinuousOn
      (fun τ ↦ 2 * a * b ^ 2 * (τ ^ (1 - 3 * lam) / √(b ^ 2 * τ ^ (2 - 2 * lam) + α)))
      (Icc 1 R) :=
    continuousOn_const.mul ((continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc 1 R) ↦
      Or.inl (zero_lt_one.trans_le hτ.1).ne').div hS_cont hS_ne)
  have hint₁_raw := integrableOn_openAnnulusZero_radialNormDeriv_div_norm zero_lt_one
    hh.differentiableOn_openAnnulusZero
    (hh.mapsTo_openAnnulusZero.mono_right (openAnnulusZero_subset_closedAnnulusZero 1 R))
    hφ₁_cont (integrableOn_norm_polarNormalDeriv ha hh hint)
  have hint₁ : IntegrableOn
      (fun z : ℂ ↦
        (2 * a * α / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
          (radialNormDeriv h z / ‖z‖) * ‖h z‖ ^ (-lam))
      (openAnnulusZero 1 r) volume :=
    IntegrableOn.congr_fun hint₁_raw (fun _ _ ↦ by ring) (measurableSet_openAnnulusZero 1 r)
  have hint₂_raw := (integrableOn_openAnnulusZero_comp_mul_complexJacobian_iff
    hh.bijOn_openAnnulusZero hh.differentiableOn_openAnnulusZero
    hh.complexJacobian_nonneg).mpr
    (integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hR.le hφ₂_cont)
  have hint₂ : IntegrableOn
      (fun z : ℂ ↦
        2 * a * b ^ 2 * (‖h z‖ ^ (1 - 3 * lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
          complexJacobian h z)
      (openAnnulusZero 1 r) volume :=
    IntegrableOn.congr_fun hint₂_raw (fun _ _ ↦ by ring) (measurableSet_openAnnulusZero 1 r)
  have hint₃ := integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hr.le
    (φ := fun t : ℝ ↦ α / t ^ 2) (continuousOn_const.div (continuousOn_id.pow 2)
      fun t ht ↦ (sq_pos_of_pos (zero_lt_one.trans_le ht.1)).ne')
  exact (hint₁.add hint₂).sub hint₃

private lemma continuousOn_case1_lower_aux {a b lam r R α : ℝ} {h : ℂ → ℂ}
    (hb : 0 < b) (hα_nn : 0 ≤ α) (hh : IsAnnulusHomeo r R h) :
    ContinuousOn
      (fun z : ℂ ↦
        (2 * a * α / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
            (radialNormDeriv h z / ‖z‖) * ‖h z‖ ^ (-lam) +
          2 * a * b ^ 2 *
            (‖h z‖ ^ (1 - 3 * lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
            complexJacobian h z -
          α / ‖z‖ ^ 2)
      (openAnnulusZero 1 r) := by
  have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
    hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
  have hS : ContinuousOn (fun z : ℂ ↦ √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α))
      (openAnnulusZero 1 r) :=
    (((continuousOn_const.mul (hh_op.norm.rpow_const fun z hz ↦ Or.inl
      (norm_ne_zero_iff.mpr (hh.ne_zero_of_mem_openAnnulusZero hz)))).add
      continuousOn_const)).sqrt
  have hS_ne : ∀ z ∈ openAnnulusZero 1 r, √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) ≠ 0 := by
    intro z hz
    have hρ_pos : 0 < ‖h z‖ := zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1
    exact (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_pos hb) (Real.rpow_pos_of_pos hρ_pos _)) hα_nn)).ne'
  have hc1 : ContinuousOn
      (fun z : ℂ ↦ (2 * a * α / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
        (radialNormDeriv h z / ‖z‖) * ‖h z‖ ^ (-lam))
      (openAnnulusZero 1 r) :=
    ((continuousOn_const.div hS hS_ne).mul
      ((continuousOn_radialNormDeriv_openAnnulusZero hh).div
        continuous_norm.continuousOn fun z hz ↦ (zero_lt_one.trans hz.1).ne')).mul
    (hh_op.norm.rpow_const fun z hz ↦ Or.inl
      (norm_ne_zero_iff.mpr (hh.ne_zero_of_mem_openAnnulusZero hz)))
  have hc2 : ContinuousOn
      (fun z : ℂ ↦ 2 * a * b ^ 2 *
        (‖h z‖ ^ (1 - 3 * lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
        complexJacobian h z)
      (openAnnulusZero 1 r) :=
    (continuousOn_const.mul ((hh_op.norm.rpow_const fun z hz ↦ Or.inl
      (norm_ne_zero_iff.mpr (hh.ne_zero_of_mem_openAnnulusZero hz))).div hS hS_ne)).mul
      (continuousOn_complexJacobian_openAnnulusZero hh)
  have hc3 : ContinuousOn (fun z : ℂ ↦ α / ‖z‖ ^ 2) (openAnnulusZero 1 r) :=
    continuousOn_const.div (continuous_norm.continuousOn.pow 2)
      fun z hz ↦ (sq_pos_of_pos (zero_lt_one.trans hz.1)).ne'
  exact (hc1.add hc2).sub hc3

end Helpers

/-! ### 2. Uniqueness up to rotation for Theorem 1.1(I) (`λ ≠ 1`) -/

section NonCriticalUniqueness

/-- Uniqueness up to rotation for Theorem 1.1(I) (`λ ≠ 1`): any finite-energy annulus
homeomorphism achieving the minimum weighted combined energy coincides with a rotation
`z ↦ exp(β * I) * radialExtremal a b lam r R z` throughout `closedAnnulusZero 1 r` (`(3.21)`). -/
theorem eqOn_rotate_radialExtremal_of_weightedCombinedEnergy_eq {a b lam r R : ℝ} {h : ℂ → ℂ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hN : SatisfiesNitsche a b lam r R)
    (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume)
    (heq : weightedCombinedEnergy a b lam r h =
      weightedCombinedEnergy a b lam r (radialExtremal a b lam r R)) :
    ∃ β : ℝ, EqOn h (fun z ↦ exp ((β : ℂ) * I) * radialExtremal a b lam r R z)
      (closedAnnulusZero 1 r) := by
  have hr : 1 < r := hh.one_lt_left
  have hR : 1 < R := hh.one_lt_right
  set α := nitscheAlphaParam a b lam r R
  rcases lt_trichotomy α 0 with hα_lt | hα_eq | hα_gt
  · -- Case `α < 0`
    set low : ℂ → ℝ := fun z ↦
      -2 * α * (angularPhaseDeriv h z / ‖z‖) +
        2 * a * (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) / ‖h z‖ ^ (lam + 1)) *
          complexJacobian h z + α / ‖z‖ ^ 2
    have hlow_int : IntegrableOn low (openAnnulusZero 1 r) volume := by
      have hint_phase :=
        integrableOn_openAnnulusZero_angularPhaseDeriv_div_norm zero_lt_one zero_lt_one
          (hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r))
          (hh.mapsTo_openAnnulusZero.mono_right (openAnnulusZero_subset_closedAnnulusZero 1 R))
          (integrableOn_norm_polarTangentialDeriv hb hh hint)
      have hφ₂_cont : ContinuousOn
          (fun τ ↦ 2 * a * (√(b ^ 2 * τ ^ (2 - 2 * lam) + α) / τ ^ (lam + 1))) (Icc 1 R) :=
        continuousOn_const.mul ((((continuousOn_const.mul (continuousOn_id.rpow_const fun τ
          (hτ : τ ∈ Icc 1 R) ↦ Or.inl (zero_lt_one.trans_le hτ.1).ne')).add
          continuousOn_const).sqrt).div (continuousOn_id.rpow_const fun τ (hτ : τ ∈ Icc 1 R) ↦
            Or.inl (zero_lt_one.trans_le hτ.1).ne')
          fun τ hτ ↦ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hτ.1) _).ne')
      have hint₂_raw := (integrableOn_openAnnulusZero_comp_mul_complexJacobian_iff
        hh.bijOn_openAnnulusZero hh.differentiableOn_openAnnulusZero
        hh.complexJacobian_nonneg).mpr
        (integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hR.le hφ₂_cont)
      have hint₂ : IntegrableOn
          (fun z : ℂ ↦ 2 * a * (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) / ‖h z‖ ^ (lam + 1)) *
            complexJacobian h z)
          (openAnnulusZero 1 r) volume :=
        IntegrableOn.congr_fun hint₂_raw (fun _ _ ↦ by ring) (measurableSet_openAnnulusZero 1 r)
      have hint₃ := integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one hr.le
        (φ := fun t : ℝ ↦ α / t ^ 2) (continuousOn_const.div (continuousOn_id.pow 2)
          fun t ht ↦ (sq_pos_of_pos (zero_lt_one.trans_le ht.1)).ne')
      exact ((hint_phase.const_mul (-2 * α)).add hint₂).add hint₃
    have hres_zero : ∀ z ∈ openAnnulusZero 1 r,
        weightedCombinedEnergyDensity a b lam h z - low z = 0 := by
      refine zero_of_integral_nonneg_continuousOn (hint.sub hlow_int) ?_ ?_ ?_
      · have hh_op : ContinuousOn h (openAnnulusZero 1 r) :=
          hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
        have hS : ContinuousOn (fun z : ℂ ↦ √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α))
            (openAnnulusZero 1 r) :=
          (((continuousOn_const.mul (hh_op.norm.rpow_const fun z hz ↦ Or.inl
            (norm_ne_zero_iff.mpr (hh.ne_zero_of_mem_openAnnulusZero hz)))).add
            continuousOn_const)).sqrt
        have hc1 : ContinuousOn (fun z : ℂ ↦ -2 * α * (angularPhaseDeriv h z / ‖z‖))
            (openAnnulusZero 1 r) :=
          continuousOn_const.mul ((continuousOn_angularPhaseDeriv_openAnnulusZero hh).div
            continuous_norm.continuousOn fun z hz ↦ (zero_lt_one.trans hz.1).ne')
        have hc2 : ContinuousOn
            (fun z : ℂ ↦ 2 * a * (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) / ‖h z‖ ^ (lam + 1)) *
              complexJacobian h z)
            (openAnnulusZero 1 r) :=
          (continuousOn_const.mul (hS.div (hh_op.norm.rpow_const fun z hz ↦ Or.inl
            (norm_ne_zero_iff.mpr (hh.ne_zero_of_mem_openAnnulusZero hz)))
            fun z hz ↦ (Real.rpow_pos_of_pos (zero_lt_one.trans
              (hh.mapsTo_openAnnulusZero hz).1) _).ne')).mul
            (continuousOn_complexJacobian_openAnnulusZero hh)
        have hc3 : ContinuousOn (fun z : ℂ ↦ α / ‖z‖ ^ 2) (openAnnulusZero 1 r) :=
          continuousOn_const.div (continuous_norm.continuousOn.pow 2)
            fun z hz ↦ (sq_pos_of_pos (zero_lt_one.trans hz.1)).ne'
        exact (continuousOn_weightedCombinedEnergyDensity_openAnnulusZero a b lam hh).sub
          ((hc1.add hc2).add hc3)
      · intro z hz
        rw [sub_nonneg]
        exact weightedCombinedEnergyDensity_ge_case2 ha hb hα_lt.le
          (norm_pos_iff.mp (zero_lt_one.trans hz.1))
          (hh.ne_zero_of_mem_openAnnulusZero hz)
          (target_radicand_pos_of_mem_Ioo hb hlam hR
            (nitscheAlphaParam_ge ha hb hlam hr hR hN) (hh.mapsTo_openAnnulusZero hz)).le
      · rw [integral_sub hint hlow_int, ← weightedCombinedEnergy_def, heq,
          setIntegral_case2_lowerBound_eq ha hb hlam hN hh hint, sub_self]
    have hpt : ∀ z ∈ openAnnulusZero 1 r,
        polarTangentialDeriv h z = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z ∧
          radialNormDeriv h z =
            √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖) ∧
          radialNormDeriv h z = ‖polarNormalDeriv h z‖ := by
      intro z hz
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz.1
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
      have hhz_pos : 0 < ‖h z‖ := zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1
      have hhz_ne : h z ≠ 0 := norm_pos_iff.mp hhz_pos
      have hrad_pos : 0 < b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α :=
        target_radicand_pos_of_mem_Ioo hb hlam hR
          (nitscheAlphaParam_ge ha hb hlam hr hR hN) (hh.mapsTo_openAnnulusZero hz)
      have hS_pos : 0 < √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) := Real.sqrt_pos.mpr hrad_pos
      have hsub := hres_zero z hz
      rw [weightedCombinedEnergyDensity_sub_case2_eq ha hb hz_ne hhz_ne hrad_pos.le] at hsub
      have hnum0 :
          (a * ‖polarNormalDeriv h z‖ -
            (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) / ‖h z‖ ^ (1 - lam)) *
              ‖polarTangentialDeriv h z‖) ^ 2 +
          (-α * ‖h z‖ ^ (2 * lam - 2)) *
            ((‖polarTangentialDeriv h z‖ ^ 2 - (‖h z‖ * angularPhaseDeriv h z) ^ 2) +
              (‖h z‖ * angularPhaseDeriv h z - ‖h z‖ / ‖z‖) ^ 2) +
          (2 * a * √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) / ‖h z‖ ^ (1 - lam)) *
            (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z) = 0 :=
        (div_eq_zero_iff.mp hsub).resolve_right (Real.rpow_pos_of_pos hhz_pos _).ne'
      have hc2_pos : 0 < -α * ‖h z‖ ^ (2 * lam - 2) :=
        mul_pos (neg_pos.mpr hα_lt) (Real.rpow_pos_of_pos hhz_pos _)
      have ht2_inner_nn : 0 ≤ (‖polarTangentialDeriv h z‖ ^ 2 -
          (‖h z‖ * angularPhaseDeriv h z) ^ 2) +
          (‖h z‖ * angularPhaseDeriv h z - ‖h z‖ / ‖z‖) ^ 2 :=
        add_nonneg (sub_nonneg.mpr (norm_mul_angularPhaseDeriv_sq_le_norm_sq' h z)) (sq_nonneg _)
      have hc3_pos : 0 < 2 * a * √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) / ‖h z‖ ^ (1 - lam) :=
        div_pos (mul_pos (by positivity) hS_pos) (Real.rpow_pos_of_pos hhz_pos _)
      have ht3_inner_nn : 0 ≤ ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ -
          complexJacobian h z := sub_nonneg.mpr (complexJacobian_le_mul h hz_ne)
      set T1 := (a * ‖polarNormalDeriv h z‖ -
          (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) / ‖h z‖ ^ (1 - lam)) *
            ‖polarTangentialDeriv h z‖) ^ 2
      set T2 := (-α * ‖h z‖ ^ (2 * lam - 2)) *
          ((‖polarTangentialDeriv h z‖ ^ 2 - (‖h z‖ * angularPhaseDeriv h z) ^ 2) +
            (‖h z‖ * angularPhaseDeriv h z - ‖h z‖ / ‖z‖) ^ 2)
      set T3 := (2 * a * √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) / ‖h z‖ ^ (1 - lam)) *
          (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z)
      have hT1_nn : 0 ≤ T1 := sq_nonneg _
      have hT2_nn : 0 ≤ T2 := mul_nonneg hc2_pos.le ht2_inner_nn
      have hT3_nn : 0 ≤ T3 := mul_nonneg hc3_pos.le ht3_inner_nn
      obtain ⟨hT12_0, hT3_0⟩ :=
        (add_eq_zero_iff_of_nonneg (add_nonneg hT1_nn hT2_nn) hT3_nn).mp hnum0
      obtain ⟨hT1_0, hT2_0⟩ := (add_eq_zero_iff_of_nonneg hT1_nn hT2_nn).mp hT12_0
      have ht1_0 : a * ‖polarNormalDeriv h z‖ =
          (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) / ‖h z‖ ^ (1 - lam)) *
            ‖polarTangentialDeriv h z‖ :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hT1_0)
      have ht2_0 : (‖polarTangentialDeriv h z‖ ^ 2 - (‖h z‖ * angularPhaseDeriv h z) ^ 2) +
          (‖h z‖ * angularPhaseDeriv h z - ‖h z‖ / ‖z‖) ^ 2 = 0 :=
        (mul_eq_zero.mp hT2_0).resolve_left hc2_pos.ne'
      have ht3_0 : complexJacobian h z =
          ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hT3_0).resolve_left hc3_pos.ne')).symm
      set S1 := ‖polarTangentialDeriv h z‖ ^ 2 - (‖h z‖ * angularPhaseDeriv h z) ^ 2
      set S2 := (‖h z‖ * angularPhaseDeriv h z - ‖h z‖ / ‖z‖) ^ 2
      have hS1_nn : 0 ≤ S1 := sub_nonneg.mpr (norm_mul_angularPhaseDeriv_sq_le_norm_sq' h z)
      have hS2_nn : 0 ≤ S2 := sq_nonneg _
      obtain ⟨hS1_0, hS2_0⟩ := (add_eq_zero_iff_of_nonneg hS1_nn hS2_nn).mp ht2_0
      have hmul_div_eq : ‖h z‖ * angularPhaseDeriv h z = ‖h z‖ / ‖z‖ :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hS2_0)
      have hang_eq : angularPhaseDeriv h z = 1 / ‖z‖ :=
        mul_left_cancel₀ hhz_pos.ne' (hmul_div_eq.trans (div_eq_mul_one_div _ _))
      have htan_norm_eq : ‖polarTangentialDeriv h z‖ = ‖h z‖ / ‖z‖ := by
        have hsq_eq : ‖polarTangentialDeriv h z‖ ^ 2 = (‖h z‖ / ‖z‖) ^ 2 :=
          (sub_eq_zero.mp hS1_0).trans (by rw [hmul_div_eq])
        exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg hhz_pos.le hz_pos.le)).mp hsq_eq
      have htan_re0 : tangentialNormDeriv h z = 0 := by
        have heq_ang : ‖h z‖ * angularPhaseDeriv h z = ‖polarTangentialDeriv h z‖ := by
          rw [hang_eq, htan_norm_eq]; ring
        exact ((norm_mul_angularPhaseDeriv_eq_iff hhz_ne).mp heq_ang).1
      have htan_vec :=
        polarTangentialDeriv_eq_of_zero_norm_and_phase hz_pos hhz_pos htan_re0 hang_eq
      have hnorm_N_eq : ‖polarNormalDeriv h z‖ =
          √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖) := by
        rw [htan_norm_eq] at ht1_0
        have hpow_id : ‖h z‖ / ‖h z‖ ^ (1 - lam) = ‖h z‖ ^ lam := by
          calc ‖h z‖ / ‖h z‖ ^ (1 - lam) = ‖h z‖ ^ (1 : ℝ) / ‖h z‖ ^ (1 - lam) := by
                rw [Real.rpow_one]
            _ = ‖h z‖ ^ lam := by rw [← Real.rpow_sub hhz_pos]; congr 1; ring
        have ha_eq : a * ‖polarNormalDeriv h z‖ =
            √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / ‖z‖ := by
          calc a * ‖polarNormalDeriv h z‖
              = (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) / ‖h z‖ ^ (1 - lam)) * (‖h z‖ / ‖z‖) :=
                  ht1_0
            _ = √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * (‖h z‖ / ‖h z‖ ^ (1 - lam)) / ‖z‖ := by
                  ring
            _ = √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / ‖z‖ := by rw [hpow_id]
        calc ‖polarNormalDeriv h z‖ = (a * ‖polarNormalDeriv h z‖) / a :=
              (mul_div_cancel_left₀ _ ha.ne').symm
          _ = (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / ‖z‖) / a := by rw [ha_eq]
          _ = √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖) := by
              rw [div_div, mul_comm ‖z‖ a]
      have hrad_eq := radialNormDeriv_eq_norm_of_jacobian_and_tangent hz_pos hhz_pos
        ht3_0 htan_vec htan_norm_eq
      exact ⟨htan_vec, hrad_eq.trans hnorm_N_eq, hrad_eq⟩
    exact eqOn_rotate_radialExtremal_of_pointwise_equations ha hb hlam hN hh
      (fun z hz ↦ (hpt z hz).2.1) (fun z hz ↦ (hpt z hz).1) (fun z hz ↦ (hpt z hz).2.2)
  · -- Case `α = 0`
    set low : ℂ → ℝ := fun z ↦
      (2 * a * α / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
          (radialNormDeriv h z / ‖z‖) * ‖h z‖ ^ (-lam) +
        2 * a * b ^ 2 *
          (‖h z‖ ^ (1 - 3 * lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
          complexJacobian h z -
        α / ‖z‖ ^ 2
    have hlow_int : IntegrableOn low (openAnnulusZero 1 r) volume :=
      integrableOn_case1_lower_aux ha hb (le_of_eq hα_eq.symm) hh hint
    have hres_zero : ∀ z ∈ openAnnulusZero 1 r,
        weightedCombinedEnergyDensity a b lam h z - low z = 0 := by
      refine zero_of_integral_nonneg_continuousOn (hint.sub hlow_int)
        ((continuousOn_weightedCombinedEnergyDensity_openAnnulusZero a b lam hh).sub
          (continuousOn_case1_lower_aux hb (le_of_eq hα_eq.symm) hh)) ?_ ?_
      · intro z hz
        rw [sub_nonneg]
        exact weightedCombinedEnergyDensity_ge_case1 ha hb (le_of_eq hα_eq.symm)
          (norm_pos_iff.mp (zero_lt_one.trans hz.1))
          (hh.ne_zero_of_mem_openAnnulusZero hz)
      · rw [integral_sub hint hlow_int, ← weightedCombinedEnergy_def, heq,
          setIntegral_case1_lowerBound_eq ha hb hlam hN (le_of_eq hα_eq.symm) hh hint, sub_self]
    have hcr : ∀ z ∈ openAnnulusZero 1 r,
        polarTangentialDeriv h z = I * ((a / b : ℝ) : ℂ) * polarNormalDeriv h z := by
      intro z hz
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz.1)
      have hhz_pos : 0 < ‖h z‖ := zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1
      have hhz_ne : h z ≠ 0 := norm_pos_iff.mp hhz_pos
      have hsub := hres_zero z hz
      rw [weightedCombinedEnergyDensity_sub_case1_eq ha hb (le_of_eq hα_eq.symm) hz_ne hhz_ne]
        at hsub
      have hS_eq : √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) = b * ‖h z‖ ^ (1 - lam) := by
        rw [hα_eq, add_zero]
        have hsq : b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) = (b * ‖h z‖ ^ (1 - lam)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (‖h z‖ ^ (1 - lam)) 2, ← Real.rpow_mul hhz_pos.le]
          congr 2; push_cast; ring
        rw [hsq, Real.sqrt_sq (mul_nonneg hb.le (Real.rpow_nonneg hhz_pos.le _))]
      have hS_pos : 0 < √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) := by
        rw [hS_eq]; exact mul_pos hb (Real.rpow_pos_of_pos hhz_pos _)
      have hnum0 :
          (b * (a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
              ‖polarNormalDeriv h z‖ - b * ‖polarTangentialDeriv h z‖) ^ 2 +
            (a ^ 2 * α / (b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
              ((‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) +
                (radialNormDeriv h z -
                  √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖)) ^ 2) +
            (2 * a * b ^ 2 * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
              (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z) = 0 :=
        (div_eq_zero_iff.mp hsub).resolve_right (Real.rpow_pos_of_pos hhz_pos _).ne'
      rw [hα_eq] at hnum0
      simp only [mul_zero, zero_div, zero_mul] at hnum0
      rw [add_zero] at hnum0
      have hc_pos : 0 < 2 * a * b ^ 2 * ‖h z‖ ^ (1 - lam) /
          √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + 0) :=
        div_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hhz_pos _))
          (by simpa [hα_eq] using hS_pos)
      have hJ_nn : 0 ≤ ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ -
          complexJacobian h z := sub_nonneg.mpr (complexJacobian_le_mul h hz_ne)
      set T1 := (b * (a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + 0)) *
          ‖polarNormalDeriv h z‖ - b * ‖polarTangentialDeriv h z‖) ^ 2
      set T2 := (2 * a * b ^ 2 * ‖h z‖ ^ (1 - lam) /
          √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + 0)) *
          (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z)
      have hT1_nn : 0 ≤ T1 := sq_nonneg _
      have hT2_nn : 0 ≤ T2 := mul_nonneg hc_pos.le hJ_nn
      obtain ⟨hT1_0, hT2_0⟩ := (add_eq_zero_iff_of_nonneg hT1_nn hT2_nn).mp hnum0
      have ht1_0 : b * (a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + 0)) *
          ‖polarNormalDeriv h z‖ = b * ‖polarTangentialDeriv h z‖ :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hT1_0)
      have hJ_eq : complexJacobian h z =
          ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hT2_0).resolve_left hc_pos.ne')).symm
      have hab_eq : a * ‖polarNormalDeriv h z‖ = b * ‖polarTangentialDeriv h z‖ := by
        have hS0 : √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + 0) = b * ‖h z‖ ^ (1 - lam) := by
          simpa [hα_eq] using hS_eq
        rw [hS0] at ht1_0
        have hρ_1m_ne : ‖h z‖ ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos hhz_pos _).ne'
        have hquot : a * ‖h z‖ ^ (1 - lam) / (b * ‖h z‖ ^ (1 - lam)) = a / b := by
          field_simp [hb.ne', hρ_1m_ne]
        rw [hquot, mul_div_cancel₀ a hb.ne'] at ht1_0
        exact ht1_0
      exact polarTangentialDeriv_eq_of_complexJacobian_eq hz_ne hb.ne' hJ_eq hab_eq
    obtain ⟨_, β, hβ⟩ := eqOn_power_rotate_of_polarTangentialDeriv_eq ha hb hh hcr
    refine ⟨β, fun z hz ↦ ?_⟩
    have hH0 : radialExtremalProfile a b lam 0 ‖z‖ = ‖z‖ ^ (b / a) := by
      rw [radialExtremalProfile_eq]
      have hμ : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
      simp only [zero_div, mul_zero, sub_zero, add_zero, Real.sqrt_one, one_add_one_eq_two]
      rw [← Real.rpow_add zero_lt_two,
        show (lam - 1)⁻¹ + (lam - 1)⁻¹ = 2 * (lam - 1)⁻¹ by ring,
        ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul zero_le_two,
        Nat.cast_ofNat, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos zero_lt_two _).ne']
    have hβz := hβ hz
    dsimp only at hβz ⊢
    rw [hβz, radialExtremal_def, radialExtremalMap_def]
    change ((‖z‖ ^ (b / a) : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) * exp ((β : ℂ) * I) =
      exp ((β : ℂ) * I) * (((radialExtremalProfile a b lam α ‖z‖ : ℝ) : ℂ) * (z / (‖z‖ : ℂ)))
    rw [hα_eq, hH0]; ring
  · -- Case `α > 0`
    set low : ℂ → ℝ := fun z ↦
      (2 * a * α / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
          (radialNormDeriv h z / ‖z‖) * ‖h z‖ ^ (-lam) +
        2 * a * b ^ 2 *
          (‖h z‖ ^ (1 - 3 * lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
          complexJacobian h z -
        α / ‖z‖ ^ 2
    have hlow_int : IntegrableOn low (openAnnulusZero 1 r) volume :=
      integrableOn_case1_lower_aux ha hb hα_gt.le hh hint
    have hres_zero : ∀ z ∈ openAnnulusZero 1 r,
        weightedCombinedEnergyDensity a b lam h z - low z = 0 := by
      refine zero_of_integral_nonneg_continuousOn (hint.sub hlow_int)
        ((continuousOn_weightedCombinedEnergyDensity_openAnnulusZero a b lam hh).sub
          (continuousOn_case1_lower_aux hb hα_gt.le hh)) ?_ ?_
      · intro z hz
        rw [sub_nonneg]
        exact weightedCombinedEnergyDensity_ge_case1 ha hb hα_gt.le
          (norm_pos_iff.mp (zero_lt_one.trans hz.1))
          (hh.ne_zero_of_mem_openAnnulusZero hz)
      · rw [integral_sub hint hlow_int, ← weightedCombinedEnergy_def, heq,
          setIntegral_case1_lowerBound_eq ha hb hlam hN hα_gt.le hh hint, sub_self]
    have hpt : ∀ z ∈ openAnnulusZero 1 r,
        polarTangentialDeriv h z = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z ∧
          radialNormDeriv h z =
            √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖) ∧
          radialNormDeriv h z = ‖polarNormalDeriv h z‖ := by
      intro z hz
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz.1
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
      have hhz_pos : 0 < ‖h z‖ := zero_lt_one.trans (hh.mapsTo_openAnnulusZero hz).1
      have hhz_ne : h z ≠ 0 := norm_pos_iff.mp hhz_pos
      have hrad_pos : 0 < b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α :=
        add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hb) (Real.rpow_pos_of_pos hhz_pos _))
          hα_gt.le
      have hS_pos : 0 < √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) := Real.sqrt_pos.mpr hrad_pos
      have hsub := hres_zero z hz
      rw [weightedCombinedEnergyDensity_sub_case1_eq ha hb hα_gt.le hz_ne hhz_ne] at hsub
      have hnum0 :
          (b * (a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
              ‖polarNormalDeriv h z‖ - b * ‖polarTangentialDeriv h z‖) ^ 2 +
            (a ^ 2 * α / (b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
              ((‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) +
                (radialNormDeriv h z -
                  √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖)) ^ 2) +
            (2 * a * b ^ 2 * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
              (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z) = 0 :=
        (div_eq_zero_iff.mp hsub).resolve_right (Real.rpow_pos_of_pos hhz_pos _).ne'
      have hc2_pos : 0 < a ^ 2 * α / (b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) :=
        div_pos (by positivity) hrad_pos
      have ht2_inner_nn : 0 ≤ (‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) +
          (radialNormDeriv h z -
            √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖)) ^ 2 :=
        add_nonneg (sub_nonneg.mpr (radialNormDeriv_sq_le_norm_sq' h z)) (sq_nonneg _)
      have hc3_pos : 0 < 2 * a * b ^ 2 * ‖h z‖ ^ (1 - lam) /
          √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) :=
        div_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hhz_pos _)) hS_pos
      have ht3_inner_nn : 0 ≤ ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ -
          complexJacobian h z := sub_nonneg.mpr (complexJacobian_le_mul h hz_ne)
      set T1 := (b * (a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
          ‖polarNormalDeriv h z‖ - b * ‖polarTangentialDeriv h z‖) ^ 2
      set T2 := (a ^ 2 * α / (b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
          ((‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) +
            (radialNormDeriv h z -
              √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖)) ^ 2)
      set T3 := (2 * a * b ^ 2 * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
          (‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ - complexJacobian h z)
      have hT1_nn : 0 ≤ T1 := sq_nonneg _
      have hT2_nn : 0 ≤ T2 := mul_nonneg hc2_pos.le ht2_inner_nn
      have hT3_nn : 0 ≤ T3 := mul_nonneg hc3_pos.le ht3_inner_nn
      obtain ⟨hT12_0, hT3_0⟩ :=
        (add_eq_zero_iff_of_nonneg (add_nonneg hT1_nn hT2_nn) hT3_nn).mp hnum0
      obtain ⟨hT1_0, hT2_0⟩ := (add_eq_zero_iff_of_nonneg hT1_nn hT2_nn).mp hT12_0
      have ht1_0 : b * (a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
          ‖polarNormalDeriv h z‖ = b * ‖polarTangentialDeriv h z‖ :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hT1_0)
      have ht2_0 : (‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2) +
          (radialNormDeriv h z -
            √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖)) ^ 2 = 0 :=
        (mul_eq_zero.mp hT2_0).resolve_left hc2_pos.ne'
      have ht3_0 : complexJacobian h z =
          ‖polarNormalDeriv h z‖ * ‖polarTangentialDeriv h z‖ :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hT3_0).resolve_left hc3_pos.ne')).symm
      set S1 := ‖polarNormalDeriv h z‖ ^ 2 - radialNormDeriv h z ^ 2
      set S2 := (radialNormDeriv h z -
          √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖)) ^ 2
      have hS1_nn : 0 ≤ S1 := sub_nonneg.mpr (radialNormDeriv_sq_le_norm_sq' h z)
      have hS2_nn : 0 ≤ S2 := sq_nonneg _
      obtain ⟨hS1_0, hS2_0⟩ := (add_eq_zero_iff_of_nonneg hS1_nn hS2_nn).mp ht2_0
      have hrad_eq : radialNormDeriv h z =
          √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖) :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hS2_0)
      have hnorm_N_eq : ‖polarNormalDeriv h z‖ = radialNormDeriv h z := by
        have hsq_eq : ‖polarNormalDeriv h z‖ ^ 2 = radialNormDeriv h z ^ 2 := sub_eq_zero.mp hS1_0
        have hrad_pos_val : 0 < radialNormDeriv h z := by
          rw [hrad_eq]
          exact div_pos (mul_pos hS_pos (Real.rpow_pos_of_pos hhz_pos _)) (mul_pos ha hz_pos)
        exact (sq_eq_sq₀ (norm_nonneg _) hrad_pos_val.le).mp hsq_eq
      have hN_vec : polarNormalDeriv h z =
          (‖polarNormalDeriv h z‖ : ℂ) * (h z / (‖h z‖ : ℂ)) :=
        (radialNormDeriv_eq_norm_polarNormalDeriv_iff hhz_ne).mp hnorm_N_eq.symm
      have hab_eq : (a * ‖h z‖ ^ (1 - lam)) * ‖polarNormalDeriv h z‖ =
          √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖polarTangentialDeriv h z‖ := by
        have hb_cancel : (a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
            ‖polarNormalDeriv h z‖ = ‖polarTangentialDeriv h z‖ :=
          mul_left_cancel₀ hb.ne' (by simpa only [mul_assoc] using ht1_0)
        calc (a * ‖h z‖ ^ (1 - lam)) * ‖polarNormalDeriv h z‖
            = √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) *
                ((a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
                  ‖polarNormalDeriv h z‖) := by field_simp [hS_pos.ne']
          _ = √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖polarTangentialDeriv h z‖ := by
              rw [hb_cancel]
      have htan_cr := polarTangentialDeriv_eq_of_complexJacobian_eq hz_ne hS_pos.ne' ht3_0 hab_eq
      have htan_vec : polarTangentialDeriv h z = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z := by
        rw [htan_cr, hN_vec, hnorm_N_eq, hrad_eq]
        have hpow_id : ‖h z‖ ^ (1 - lam) * ‖h z‖ ^ lam = ‖h z‖ := by
          rw [← Real.rpow_add hhz_pos, show (1 - lam) + lam = 1 by ring, Real.rpow_one]
        have hscalar : (a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
            (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖)) / ‖h z‖ =
            1 / ‖z‖ := by
          calc (a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
                (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖)) / ‖h z‖
              = (a * √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) *
                  (‖h z‖ ^ (1 - lam) * ‖h z‖ ^ lam)) /
                (a * √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ * ‖z‖) := by ring
            _ = (a * √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖) /
                (a * √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ * ‖z‖) := by rw [hpow_id]
            _ = 1 / ‖z‖ := by
                field_simp [ha.ne', hS_pos.ne', hhz_pos.ne', hz_pos.ne']
        calc I * ((a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) : ℝ) : ℂ) *
              (((√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖) : ℝ) : ℂ) *
                (h z / (‖h z‖ : ℂ)))
            = I * (((a * ‖h z‖ ^ (1 - lam) / √(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α)) *
                (√(b ^ 2 * ‖h z‖ ^ (2 - 2 * lam) + α) * ‖h z‖ ^ lam / (a * ‖z‖)) / ‖h z‖ : ℝ) : ℂ) *
              h z := by push_cast; ring
          _ = I * ((1 / ‖z‖ : ℝ) : ℂ) * h z := by rw [hscalar]
      exact ⟨htan_vec, hrad_eq, hnorm_N_eq.symm⟩
    exact eqOn_rotate_radialExtremal_of_pointwise_equations ha hb hlam hN hh
      (fun z hz ↦ (hpt z hz).2.1) (fun z hz ↦ (hpt z hz).1) (fun z hz ↦ (hpt z hz).2.2)

/-- Full equality-and-uniqueness characterization for Theorem 1.1(I) (`λ ≠ 1`) in `ℝ`. -/
theorem weightedCombinedEnergy_eq_radialExtremal_iff_exists_rotation {a b lam r R : ℝ}
    {h : ℂ → ℂ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hN : SatisfiesNitsche a b lam r R) (hh : IsAnnulusHomeo r R h)
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume) :
    weightedCombinedEnergy a b lam r h =
        weightedCombinedEnergy a b lam r (radialExtremal a b lam r R) ↔
      ∃ β : ℝ, EqOn h (fun z ↦ exp ((β : ℂ) * I) * radialExtremal a b lam r R z)
        (closedAnnulusZero 1 r) := by
  refine ⟨eqOn_rotate_radialExtremal_of_weightedCombinedEnergy_eq ha hb hlam hN hh hint, ?_⟩
  rintro ⟨β, hβ⟩
  rw [weightedCombinedEnergy_congr a b lam (hβ.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)),
    weightedCombinedEnergy_rotate]

/-- Unconditional `ℝ≥0∞` equality-and-uniqueness characterization for Theorem 1.1(I) (`λ ≠ 1`)
over all `IsAnnulusHomeo r R h`. -/
theorem weightedCombinedEnergyENNReal_eq_radialExtremal_iff_exists_rotation {a b lam r R : ℝ}
    {h : ℂ → ℂ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hN : SatisfiesNitsche a b lam r R) (hh : IsAnnulusHomeo r R h) :
    weightedCombinedEnergyENNReal a b lam r h =
        weightedCombinedEnergyENNReal a b lam r (radialExtremal a b lam r R) ↔
      ∃ β : ℝ, EqOn h (fun z ↦ exp ((β : ℂ) * I) * radialExtremal a b lam r R z)
        (closedAnnulusZero 1 r) := by
  have hint_ext := integrableOn_weightedCombinedEnergyDensity_radialExtremal ha hb hlam
    hh.one_lt_left hh.one_lt_right hN
  constructor
  · intro heq
    have hlt : weightedCombinedEnergyENNReal a b lam r h < ⊤ := by
      rw [heq, ← ofReal_weightedCombinedEnergy_eq hint_ext]
      exact ENNReal.ofReal_lt_top
    have hint := (integrableOn_weightedCombinedEnergyDensity_iff_lt_top hh a b lam).mpr hlt
    rw [← ofReal_weightedCombinedEnergy_eq hint, ← ofReal_weightedCombinedEnergy_eq hint_ext,
      ENNReal.ofReal_eq_ofReal_iff (weightedCombinedEnergy_nonneg a b lam r h)
        (weightedCombinedEnergy_nonneg a b lam r _)] at heq
    exact eqOn_rotate_radialExtremal_of_weightedCombinedEnergy_eq ha hb hlam hN hh hint heq
  · rintro ⟨β, hβ⟩
    rw [weightedCombinedEnergyENNReal_congr a b lam
        (hβ.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)),
      weightedCombinedEnergyENNReal_rotate]

end NonCriticalUniqueness

end Papers.arxiv_2401_09948
