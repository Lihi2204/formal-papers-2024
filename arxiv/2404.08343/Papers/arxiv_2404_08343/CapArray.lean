module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Boqun Zhao,
   Xingqi Zhang, Yuanwei Liu, "On the Impact of Reactive Region on the Near-Field Channel Gain",
   arXiv:2404.08343 (v1), https://arxiv.org/abs/2404.08343. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08343.DiskIntegrals
public import Papers.arxiv_2404_08343.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous-Aperture (CAP) Array Channel Gain Analysis (arXiv:2404.08343v1, Sections IV–V)

Formalizes Section IV and the analytical properties illustrated in Section V of Ouyang et al.
(arXiv:2404.08343v1), covering:
* Physical 2D CAP aperture integral and normalized coordinate reduction `G̃ₚ` (Theorem 3, eq. (26)).
* SPD-to-CAP occupation-ratio scaling `Gₚ / G̃ₚ = μ_{oc}` and coincidence at `μ_{oc} = 1`
  (Corollary 2, eq. (27), and Remark 5).
* Large-aperture asymptotic limits `G̃_{eva}^{upa}` and `G̃_{rad}^{upa}` as `(Lₓ, L_z) → (∞, ∞)`
  and invariance of the reactive-to-radiating ratio `r_{spd}` (Corollary 3, eqs. (28)–(30)).
* Finite-aperture CAP reactive-to-radiating gain ratio `< 1` for all aperture sizes (`Figure 3`,
  Section V) and joint satisfiability on the Section V benchmark configuration.

## Main declarations
* `Papers.arxiv_2404_08343.capApertureGain`, `capRadiatingChannelGain`: physical 2D CAP
  aperture integral and radiating-only normalized CAP channel gain.
* `Papers.arxiv_2404_08343.capApertureGain_eq_capChannelGain`: Theorem 3 physical-to-normalized
  coordinate reduction (eq. (26)).
* `Papers.arxiv_2404_08343.spdChannelGain_eq_mul_capChannelGain`,
  `spdChannelGain_div_capChannelGain`, `spdChannelGain_eq_capChannelGain_of_occupation_one`:
  Corollary 2 (eq. (27)) and Remark 5.
* `Papers.arxiv_2404_08343.tendsto_capChannelGain`, `tendsto_capRadiatingChannelGain`,
  `capAsymGainEva_div_capAsymGainRad`: Corollary 3 (eqs. (28)–(30)).
* `Papers.arxiv_2404_08343.capChannelGain_lt_capRadiatingChannelGain`: finite-aperture CAP
  reactive-to-radiating gain ordering (`Figure 3`).
* `Papers.arxiv_2404_08343.benchmarkConfig_satisfies_hypotheses`: joint satisfiability check on
  the Section V simulation parameters (`θ = π/6`, `φ = π/3`, `r = 5`, `d = 0.0628`, `λ = 2d`,
  `A = λ² / (4π)`).

## Source correspondence
* `Manuscript.tex`, Section IV (lines 404–467), Theorem 3,
  Corollary 2, Remark 5, Corollary 3, equations (26)–(30), and Section V (lines 468–503).
-/

public section

namespace Papers.arxiv_2404_08343

open Real MeasureTheory Set Filter
open scoped Topology

/-! ### Physical CAP Aperture Integral and Theorem 3 (Section IV, eq. (26)) -/

/-- Physical 2D aperture channel gain `P_R / P_S` of a CAP array integrated over the physical
aperture `[-Lₓ / 2, Lₓ / 2] × [-L_z / 2, L_z / 2]` (Section IV, Theorem 3, eq. (26)). -/
noncomputable def capApertureGain (η Rrad r k₀ φ θ Lx Lz : ℝ) : ℝ :=
  ∫ p in Icc (-Lx / 2) (Lx / 2) ×ˢ Icc (-Lz / 2) (Lz / 2),
    (1 / (2 * η)) *
      ‖scalarGreen k₀ η ‖WithLp.toLp 2 ![p.1, 0, p.2] - userPos r φ θ‖‖ ^ 2 *
      (inner ℝ unitNormalY (userPos r φ θ - WithLp.toLp 2 ![p.1, 0, p.2]) /
        ‖WithLp.toLp 2 ![p.1, 0, p.2] - userPos r φ θ‖) *
      ((2 * Real.pi / k₀) ^ 2 / (4 * Real.pi)) / Rrad

theorem capApertureGain_def (η Rrad r k₀ φ θ Lx Lz : ℝ) :
    capApertureGain η Rrad r k₀ φ θ Lx Lz =
      ∫ p in Icc (-Lx / 2) (Lx / 2) ×ˢ Icc (-Lz / 2) (Lz / 2),
        (1 / (2 * η)) *
          ‖scalarGreen k₀ η ‖WithLp.toLp 2 ![p.1, 0, p.2] - userPos r φ θ‖‖ ^ 2 *
          (inner ℝ unitNormalY (userPos r φ θ - WithLp.toLp 2 ![p.1, 0, p.2]) /
            ‖WithLp.toLp 2 ![p.1, 0, p.2] - userPos r φ θ‖) *
          ((2 * Real.pi / k₀) ^ 2 / (4 * Real.pi)) / Rrad := by
  unfold capApertureGain; rfl

/-- Radiating-only integral channel gain `G̃ₚ^{rad}` of a CAP array (Section IV, Corollary 3). -/
noncomputable def capRadiatingChannelGain (η Rrad r φ θ Lx Lz : ℝ) : ℝ :=
  let Φ := dirCosX φ θ
  let Ψ := dirCosY φ θ
  let Θ := dirCosZ θ
  (η / (8 * Rrad)) * (Ψ / (4 * Real.pi)) *
    ∫ p in capBox Lx Lz r, kernelFn Φ Ψ Θ 3 p.1 p.2

theorem capRadiatingChannelGain_def (η Rrad r φ θ Lx Lz : ℝ) :
    capRadiatingChannelGain η Rrad r φ θ Lx Lz =
      (η / (8 * Rrad)) * (dirCosY φ θ / (4 * Real.pi)) *
        ∫ p in capBox Lx Lz r,
          kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 3 p.1 p.2 := by
  unfold capRadiatingChannelGain; rfl

private lemma inner_unitNormalY_userPos_sub_surface (r φ θ x' z' : ℝ) :
    inner ℝ unitNormalY (userPos r φ θ - WithLp.toLp 2 ![x', 0, z']) = r * dirCosY φ θ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp

private lemma norm_scaled_surface_sub_userPos {r : ℝ} (hr : 0 < r) (φ θ x z : ℝ) :
    ‖WithLp.toLp 2 ![r * x, 0, r * z] - userPos r φ θ‖ =
      r * Real.sqrt ((x - dirCosX φ θ) ^ 2 + dirCosY φ θ ^ 2 + (z - dirCosZ θ) ^ 2) := by
  have hsq :
      ‖WithLp.toLp 2 ![r * x, 0, r * z] - userPos r φ θ‖ ^ 2 =
        (r * Real.sqrt ((x - dirCosX φ θ) ^ 2 + dirCosY φ θ ^ 2 + (z - dirCosZ θ) ^ 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by positivity)]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, userPos_zero, userPos_one, userPos_two]
    ring
  have hpos :
      0 ≤ r * Real.sqrt ((x - dirCosX φ θ) ^ 2 + dirCosY φ θ ^ 2 + (z - dirCosZ θ) ^ 2) := by
    positivity
  nlinarith [norm_nonneg (WithLp.toLp 2 ![r * x, 0, r * z] - userPos r φ θ)]

private lemma norm_surface_sub_userPos_pos {r : ℝ} (hr : 0 < r) {φ θ : ℝ}
    (hΨ : 0 < dirCosY φ θ) (x' z' : ℝ) :
    0 < ‖WithLp.toLp 2 ![x', 0, z'] - userPos r φ θ‖ := by
  have hrx : x' = r * (x' / r) := (mul_div_cancel₀ x' hr.ne').symm
  have hrz : z' = r * (z' / r) := (mul_div_cancel₀ z' hr.ne').symm
  rw [hrx, hrz, norm_scaled_surface_sub_userPos hr]
  positivity

private lemma continuous_capApertureIntegrand {r k₀ φ θ : ℝ} (hr : 0 < r)
    (hΨ : 0 < dirCosY φ θ) (η Rrad : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦
      (1 / (2 * η)) *
        ‖scalarGreen k₀ η ‖WithLp.toLp 2 ![p.1, 0, p.2] - userPos r φ θ‖‖ ^ 2 *
        (inner ℝ unitNormalY (userPos r φ θ - WithLp.toLp 2 ![p.1, 0, p.2]) /
          ‖WithLp.toLp 2 ![p.1, 0, p.2] - userPos r φ θ‖) *
        ((2 * Real.pi / k₀) ^ 2 / (4 * Real.pi)) / Rrad) := by
  have hdist_cont :
      Continuous (fun p : ℝ × ℝ ↦ ‖WithLp.toLp 2 ![p.1, 0, p.2] - userPos r φ θ‖) := by
    refine Continuous.norm ?_
    have hvec : Continuous (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, 0, p.2]) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> fun_prop
    exact hvec.sub continuous_const
  have hgreen_cont :
      Continuous (fun p : ℝ × ℝ ↦
        scalarGreen k₀ η ‖WithLp.toLp 2 ![p.1, 0, p.2] - userPos r φ θ‖) := by
    simp_rw [scalarGreen_def]
    refine Continuous.mul ?_ ?_
    · refine Continuous.div ?_ ?_ fun p ↦ ?_
      · fun_prop
      · fun_prop
      · exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          (Complex.ofReal_ne_zero.mpr (norm_surface_sub_userPos_pos hr hΨ p.1 p.2).ne')
    · refine Continuous.sub (Continuous.add continuous_const ?_) ?_
      · exact Continuous.div continuous_const (Complex.continuous_ofReal.comp hdist_cont)
          fun p ↦ Complex.ofReal_ne_zero.mpr (norm_surface_sub_userPos_pos hr hΨ p.1 p.2).ne'
      · exact Continuous.div continuous_const
          ((Complex.continuous_ofReal.comp hdist_cont).pow 2)
          fun p ↦ pow_ne_zero 2
            (Complex.ofReal_ne_zero.mpr (norm_surface_sub_userPos_pos hr hΨ p.1 p.2).ne')
  simp_rw [inner_unitNormalY_userPos_sub_surface]
  refine Continuous.div_const (Continuous.mul (Continuous.mul (Continuous.mul continuous_const
    (hgreen_cont.norm.pow 2)) ?_) continuous_const) Rrad
  exact continuous_const.div hdist_cont fun p ↦ (norm_surface_sub_userPos_pos hr hΨ p.1 p.2).ne'

private lemma rpow_seven_halves_eq {y : ℝ} (hy : 0 ≤ y) :
    y ^ ((7 : ℝ) / 2) = y ^ 3 * Real.sqrt y := by
  have hexp : ((7 : ℝ) / 2) = (3 : ℝ) + (1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_add_of_nonneg hy (by norm_num) (by norm_num),
    ← Real.rpow_natCast y 3, Real.sqrt_eq_rpow]
  norm_num

/-- Exact equivalence between the physical 2D CAP aperture integral and the normalized
channel gain `G̃ₚ` (Section IV, Theorem 3, `CAP_Power_Gain_Asym_Theorem`, eq. (26)). -/
theorem capApertureGain_eq_capChannelGain
    {r k₀ φ θ : ℝ} (hr : 0 < r) (hk₀ : 0 < k₀) (hφ : φ ∈ Ioo 0 Real.pi)
    (hθ : θ ∈ Ioo 0 Real.pi) (η Rrad Lx Lz : ℝ) :
    capApertureGain η Rrad r k₀ φ θ Lx Lz = capChannelGain η Rrad r k₀ φ θ Lx Lz := by
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  rw [capApertureGain_def, capChannelGain_def]
  by_cases hLx : Lx < 0
  · have h1 : Icc (-Lx / 2) (Lx / 2) = ∅ := Icc_eq_empty_of_lt (by linarith)
    have h2 : capBox Lx Lz r = ∅ := by
      rw [capBox_def,
        Icc_eq_empty_of_lt (div_lt_div_of_pos_right (by linarith : Lx < -Lx) (by positivity)),
        empty_prod]
    rw [h1, empty_prod, h2]
    simp
  by_cases hLz : Lz < 0
  · have h1 : Icc (-Lz / 2) (Lz / 2) = ∅ := Icc_eq_empty_of_lt (by linarith)
    have h2 : capBox Lx Lz r = ∅ := by
      rw [capBox_def,
        Icc_eq_empty_of_lt (div_lt_div_of_pos_right (by linarith : Lz < -Lz) (by positivity)),
        prod_empty]
    rw [h1, prod_empty, h2]
    simp
  push Not at hLx hLz
  have hx_le : -Lx / 2 ≤ Lx / 2 := by linarith
  have hz_le : -Lz / 2 ≤ Lz / 2 := by linarith
  have hrx_le : -Lx / (2 * r) ≤ Lx / (2 * r) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hrz_le : -Lz / (2 * r) ≤ Lz / (2 * r) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  set g : ℝ × ℝ → ℝ := fun p ↦
    (1 / (2 * η)) *
      ‖scalarGreen k₀ η ‖WithLp.toLp 2 ![p.1, 0, p.2] - userPos r φ θ‖‖ ^ 2 *
      (inner ℝ unitNormalY (userPos r φ θ - WithLp.toLp 2 ![p.1, 0, p.2]) /
        ‖WithLp.toLp 2 ![p.1, 0, p.2] - userPos r φ θ‖) *
      ((2 * Real.pi / k₀) ^ 2 / (4 * Real.pi)) / Rrad
  have hg_cont : Continuous g := continuous_capApertureIntegrand hr hΨ η Rrad
  have hg_int1 : IntegrableOn g (Icc (-Lx / 2) (Lx / 2) ×ˢ Icc (-Lz / 2) (Lz / 2)) :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hg_scaled_int :
      IntegrableOn (fun p : ℝ × ℝ ↦ r ^ 2 * g (r * p.1, r * p.2))
        (Icc (-Lx / (2 * r)) (Lx / (2 * r)) ×ˢ Icc (-Lz / (2 * r)) (Lz / (2 * r))) := by
    refine (Continuous.continuousOn ?_).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact continuous_const.mul (hg_cont.comp ((continuous_const.mul continuous_fst).prodMk
      (continuous_const.mul continuous_snd)))
  have hbox_int :
      ∫ p in capBox Lx Lz r, r ^ 2 * g (r * p.1, r * p.2) =
        ∫ p in Icc (-Lx / 2) (Lx / 2) ×ˢ Icc (-Lz / 2) (Lz / 2), g p := by
    rw [capBox_def, MeasureTheory.Measure.volume_eq_prod, setIntegral_prod _ hg_scaled_int,
      setIntegral_prod _ hg_int1, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hrx_le, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx_le]
    have hinner (x : ℝ) :
        ∫ z in (-Lz / (2 * r))..(Lz / (2 * r)), r ^ 2 * g (r * x, r * z) =
          r * ∫ z' in (-Lz / 2)..(Lz / 2), g (r * x, z') := by
      have hsq : ∀ z : ℝ, r ^ 2 * g (r * x, r * z) = r * (r * g (r * x, r * z)) := fun z ↦ by ring
      simp_rw [hsq]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun z' ↦ g (r * x, z')) hr.ne',
        smul_eq_mul, show r * (-Lz / (2 * r)) = -Lz / 2 by field_simp [hr.ne'],
        show r * (Lz / (2 * r)) = Lz / 2 by field_simp [hr.ne'], mul_inv_cancel_left₀ hr.ne']
    have hstep :
        (∫ x in (-Lx / (2 * r))..(Lx / (2 * r)),
          ∫ z in Icc (-Lz / (2 * r)) (Lz / (2 * r)), r ^ 2 * g (r * x, r * z)) =
        ∫ x in (-Lx / (2 * r))..(Lx / (2 * r)),
          r * ∫ z' in (-Lz / 2)..(Lz / 2), g (r * x, z') := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrz_le]
      exact hinner x
    rw [hstep, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left
        (fun x' ↦ ∫ z' in (-Lz / 2)..(Lz / 2), g (x', z')) hr.ne',
      smul_eq_mul, show r * (-Lx / (2 * r)) = -Lx / 2 by field_simp [hr.ne'],
      show r * (Lx / (2 * r)) = Lx / 2 by field_simp [hr.ne'], mul_inv_cancel_left₀ hr.ne']
    congr 1 with x'
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hz_le]
  rw [← hbox_int, ← integral_const_mul]
  congr 1 with p
  dsimp only [g]
  simp only [inner_unitNormalY_userPos_sub_surface, norm_scaled_surface_sub_userPos hr,
    normSq_scalarGreen]
  set D := (p.1 - dirCosX φ θ) ^ 2 + dirCosY φ θ ^ 2 + (p.2 - dirCosZ θ) ^ 2
  have hD : 0 < D := by positivity
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsqrt_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  rw [kernelFn_def, kernelFn_def, kernelFn_def]
  have hf3 : D ^ (-((3 : ℕ) : ℝ) / 2) = 1 / (D * Real.sqrt D) := by
    have hexp : -((3 : ℕ) : ℝ) / 2 = -((3 : ℝ) / 2) := by norm_num
    have hexp' : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hD.le, hexp',
      Real.rpow_add_of_nonneg hD.le zero_le_one (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
    norm_num
  have hf5 : D ^ (-((5 : ℕ) : ℝ) / 2) = 1 / (D ^ 2 * Real.sqrt D) := by
    have hexp : -((5 : ℕ) : ℝ) / 2 = -((5 : ℝ) / 2) := by norm_num
    have hexp' : ((5 : ℝ) / 2) = (2 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hD.le, hexp',
      Real.rpow_add_of_nonneg hD.le (by norm_num) (by norm_num), Real.rpow_two,
      Real.sqrt_eq_rpow]
    norm_num
  have hf7 : D ^ (-((7 : ℕ) : ℝ) / 2) = 1 / (D ^ 3 * Real.sqrt D) := by
    have hexp : -((7 : ℕ) : ℝ) / 2 = -((7 : ℝ) / 2) := by norm_num
    rw [hexp, Real.rpow_neg hD.le, rpow_seven_halves_eq hD.le, one_div]
  rw [hf3, hf5, hf7]
  by_cases hη : η = 0
  · subst hη
    simp
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hR2 : (r * Real.sqrt D) ^ 2 = r ^ 2 * D := by rw [mul_pow, hsqrt_sq]
    have hR4 : (r * Real.sqrt D) ^ 4 = r ^ 4 * D ^ 2 := by
      have : (r * Real.sqrt D) ^ 4 = ((r * Real.sqrt D) ^ 2) ^ 2 := by ring
      rw [this, hR2]
      ring
    rw [hR2, hR4]
    by_cases hRrad : Rrad = 0
    · subst hRrad
      simp
    · field_simp [hη, hk₀.ne', hpi, hr.ne', hD.ne', hsqrt.ne', hRrad]
      ring

/-! ### SPD-to-CAP Scaling and Asymptotic CAP Limits (Section IV, Corollaries 2–3) -/

/-- Equality of normalized SPD and CAP integration boxes when `Lₓ = Mₓ d` and `L_z = M_z d`
(Section IV, Corollary 2). -/
theorem spdBox_eq_capBox_of_length
    {Lx Lz d r : ℝ} {Mx Mz : ℕ} (hLx : Lx = (Mx : ℝ) * d) (hLz : Lz = (Mz : ℝ) * d) :
    spdBox Mx Mz (d / r) = capBox Lx Lz r := by
  rw [spdBox_def, capBox_def, hLx, hLz]
  congr 1 <;> congr 1 <;> ring

/-- Exact scaling relation `Gₚ = (A / d²) G̃ₚ` between SPD UPA and CAP channel gains when
`Lₓ = Mₓ d` and `L_z = M_z d` (Section IV, Corollary 2, eq. (27)). -/
theorem spdChannelGain_eq_mul_capChannelGain
    {η Rrad A d r k₀ φ θ Lx Lz : ℝ} {Mx Mz : ℕ}
    (hLx : Lx = (Mx : ℝ) * d) (hLz : Lz = (Mz : ℝ) * d) :
    spdChannelGain η Rrad A d r k₀ φ θ Mx Mz =
      (A / d ^ 2) * capChannelGain η Rrad r k₀ φ θ Lx Lz := by
  rw [spdChannelGain_def, capChannelGain_def, spdBox_eq_capBox_of_length hLx hLz]
  ring

/-- Channel gain ratio `Gₚ / G̃ₚ = A / d² = μ_{oc}` (Section IV, Corollary 2,
`corollary_power_gain_ratio`, eq. (27)). -/
theorem spdChannelGain_div_capChannelGain
    {η Rrad A d r k₀ φ θ Lx Lz : ℝ} {Mx Mz : ℕ}
    (hLx : Lx = (Mx : ℝ) * d) (hLz : Lz = (Mz : ℝ) * d)
    (hcap : capChannelGain η Rrad r k₀ φ θ Lx Lz ≠ 0) :
    spdChannelGain η Rrad A d r k₀ φ θ Mx Mz / capChannelGain η Rrad r k₀ φ θ Lx Lz =
      A / d ^ 2 := by
  rw [spdChannelGain_eq_mul_capChannelGain hLx hLz, mul_div_cancel_right₀ _ hcap]

/-- When the array occupation ratio equals one (`A = d²`, `d ≠ 0`), the SPD UPA channel gain
coincides with the CAP channel gain (Section IV, Remark 5, `SPD_CAP_Relation`). -/
theorem spdChannelGain_eq_capChannelGain_of_occupation_one
    {η Rrad A d r k₀ φ θ Lx Lz : ℝ} {Mx Mz : ℕ}
    (hLx : Lx = (Mx : ℝ) * d) (hLz : Lz = (Mz : ℝ) * d)
    (hA : A = d ^ 2) (hd : d ≠ 0) :
    spdChannelGain η Rrad A d r k₀ φ θ Mx Mz = capChannelGain η Rrad r k₀ φ θ Lx Lz := by
  rw [spdChannelGain_eq_mul_capChannelGain hLx hLz, hA, div_self (pow_ne_zero 2 hd), one_mul]

/-- Asymptotic CAP near-field channel gain `G̃_{eva}^{upa}` as `Lₓ, L_z → ∞`
(Section IV, Corollary 3, `CAP_Power_Gain_Asym_Corollary`, eq. (28)). -/
theorem tendsto_capChannelGain
    {φ θ r k₀ lam : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi) (hr : 0 < r)
    (hk₀ : k₀ = 2 * Real.pi / lam) (η Rrad : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ capChannelGain η Rrad r k₀ φ θ p.1 p.2)
      (atTop ×ˢ atTop) (nhds (capAsymGainEva η Rrad lam r φ θ)) := by
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  have h3 := tendsto_capBox_kernelFn_integral hφ hθ hr (n := 3) (by decide)
  have h5 := tendsto_capBox_kernelFn_integral hφ hθ hr (n := 5) (by decide)
  have h7 := tendsto_capBox_kernelFn_integral hφ hθ hr (n := 7) (by decide)
  have hlin :=
    ((h3.sub (h5.const_mul (1 / (k₀ ^ 2 * r ^ 2)))).add
      (h7.const_mul (1 / (k₀ ^ 4 * r ^ 4)))).const_mul
      ((η / (8 * Rrad)) * (dirCosY φ θ / (4 * Real.pi)))
  have hcongr :
      (fun p : ℝ × ℝ ↦ capChannelGain η Rrad r k₀ φ θ p.1 p.2) =
        fun p : ℝ × ℝ ↦
          ((η / (8 * Rrad)) * (dirCosY φ θ / (4 * Real.pi))) *
            ((∫ q in capBox p.1 p.2 r,
                kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 3 q.1 q.2) -
              (1 / (k₀ ^ 2 * r ^ 2)) *
                (∫ q in capBox p.1 p.2 r,
                  kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 5 q.1 q.2) +
              (1 / (k₀ ^ 4 * r ^ 4)) *
                (∫ q in capBox p.1 p.2 r,
                  kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 7 q.1 q.2)) := by
    ext p
    rw [capChannelGain_def]
    congr 1
    have hint (n : ℕ) :
        IntegrableOn (fun q : ℝ × ℝ ↦ kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) n q.1 q.2)
          (capBox p.1 p.2 r) := by
      rw [capBox_def]
      exact (continuous_kernelFn (dirCosX φ θ) hΨ.ne' (dirCosZ θ)
        n).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsub :
        ∫ q in capBox p.1 p.2 r,
          (kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 3 q.1 q.2 -
            (1 / (k₀ ^ 2 * r ^ 2)) *
              kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 5 q.1 q.2) =
          (∫ q in capBox p.1 p.2 r,
              kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 3 q.1 q.2) -
            (1 / (k₀ ^ 2 * r ^ 2)) *
              (∫ q in capBox p.1 p.2 r,
                kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 5 q.1 q.2) := by
      rw [integral_sub (hint 3) ((hint 5).const_mul _), integral_const_mul]
    rw [← hsub, ← integral_const_mul]
    exact integral_add ((hint 3).sub ((hint 5).const_mul _)) ((hint 7).const_mul _)
  rw [hcongr]
  convert hlin using 2
  rw [capAsymGainEva_def, spdAsymGainEva_def, hk₀]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hz3 : dirCosY φ θ ^ (2 - ((3 : ℕ) : ℤ)) = (dirCosY φ θ)⁻¹ := by norm_num
  have hz5 : dirCosY φ θ ^ (2 - ((5 : ℕ) : ℤ)) = (dirCosY φ θ ^ 3)⁻¹ := by norm_num
  have hz7 : dirCosY φ θ ^ (2 - ((7 : ℕ) : ℤ)) = (dirCosY φ θ ^ 5)⁻¹ := by norm_num
  rw [hz3, hz5, hz7]
  by_cases hlam : lam = 0
  · subst hlam
    simp
    norm_num
    field_simp [hpi, hΨ.ne']
    ring
  · norm_num
    field_simp [hpi, hr.ne', hlam, hΨ.ne']
    ring

/-- Asymptotic CAP radiating-only channel gain `G̃_{rad}^{upa}` as `Lₓ, L_z → ∞`
(Section IV, Corollary 3, eq. (30)). -/
theorem tendsto_capRadiatingChannelGain
    {φ θ r : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi) (hr : 0 < r)
    (η Rrad : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ capRadiatingChannelGain η Rrad r φ θ p.1 p.2)
      (atTop ×ˢ atTop) (nhds (capAsymGainRad η Rrad)) := by
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  have h3 := (tendsto_capBox_kernelFn_integral hφ hθ hr (n := 3) (by decide)).const_mul
    ((η / (8 * Rrad)) * (dirCosY φ θ / (4 * Real.pi)))
  convert h3 using 2 with p
  · rw [capRadiatingChannelGain_def]
  · rw [capAsymGainRad_def, spdAsymGainRad_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hz3 : dirCosY φ θ ^ (2 - ((3 : ℕ) : ℤ)) = (dirCosY φ θ)⁻¹ := by norm_num
    rw [hz3]
    norm_num
    field_simp [hpi, hΨ.ne']
    ring

/-- The asymptotic reactive-to-radiating channel gain ratio for CAP arrays equals the SPD UPA
ratio `r_{spd}` (Section IV, eq. (30)). -/
theorem capAsymGainEva_div_capAsymGainRad
    {η Rrad : ℝ} (hη : η ≠ 0) (hRrad : Rrad ≠ 0) (lam r φ θ : ℝ) :
    capAsymGainEva η Rrad lam r φ θ / capAsymGainRad η Rrad =
      spdReactiveRatio lam r φ θ := by
  rw [capAsymGainEva_def, capAsymGainRad_def, spdAsymGainEva_def, spdAsymGainRad_def,
    spdReactiveRatio_def]
  have hpre : (η * 1 / (8 * Rrad)) * (1 / 2 : ℝ) ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (mul_ne_zero hη one_ne_zero) ?_) (by norm_num)
    exact mul_ne_zero (by norm_num) hRrad
  field_simp [hpre]
  ring

/-! ### Finite-Aperture Reactive Gain Ordering and Benchmark Verification (Section V) -/

/-- For every non-degenerate finite CAP aperture `Lₓ, L_z > 0`, when `k₀ r Ψ > 1`, the channel
gain including the reactive region is strictly smaller than the radiating-only channel gain
(`G̃ₚ < G̃ₚ^{rad}`, confirming that the gain ratio stays strictly below `0` dB in `Figure 3`). -/
theorem capChannelGain_lt_capRadiatingChannelGain
    {η Rrad r k₀ φ θ Lx Lz : ℝ} (hη : 0 < η) (hRrad : 0 < Rrad)
    (hr : 0 < r) (hk₀ : 0 < k₀) (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi)
    (hLx : 0 < Lx) (hLz : 0 < Lz) (hfar : 1 < k₀ * r * dirCosY φ θ) :
    capChannelGain η Rrad r k₀ φ θ Lx Lz < capRadiatingChannelGain η Rrad r φ θ Lx Lz := by
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  set Φ := dirCosX φ θ
  set Ψ := dirCosY φ θ
  set Θ := dirCosZ θ
  have hcomp : IsCompact (capBox Lx Lz r) := by
    rw [capBox_def]
    exact isCompact_Icc.prod isCompact_Icc
  have hint_full :
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          kernelFn Φ Ψ Θ 3 p.1 p.2 - (1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 p.1 p.2 +
            (1 / (k₀ ^ 4 * r ^ 4)) * kernelFn Φ Ψ Θ 7 p.1 p.2)
        (capBox Lx Lz r) := by
    refine (((continuous_kernelFn Φ hΨ.ne' Θ 3).sub
      (continuous_const.mul (continuous_kernelFn Φ hΨ.ne' Θ 5))).add
      (continuous_const.mul (continuous_kernelFn Φ hΨ.ne' Θ 7))).continuousOn.integrableOn_compact
      hcomp
  have hint3 :
      IntegrableOn (fun p : ℝ × ℝ ↦ kernelFn Φ Ψ Θ 3 p.1 p.2) (capBox Lx Lz r) :=
    (continuous_kernelFn Φ hΨ.ne' Θ 3).continuousOn.integrableOn_compact hcomp
  have hdiff_int :
      IntegrableOn
        (fun p : ℝ × ℝ ↦
          (1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 p.1 p.2 -
            (1 / (k₀ ^ 4 * r ^ 4)) * kernelFn Φ Ψ Θ 7 p.1 p.2)
        (capBox Lx Lz r) :=
    ((continuous_const.mul (continuous_kernelFn Φ hΨ.ne' Θ 5)).sub
      (continuous_const.mul (continuous_kernelFn Φ hΨ.ne' Θ 7))).continuousOn.integrableOn_compact
      hcomp
  have hdiff_pos :
      ∀ p ∈ capBox Lx Lz r,
        0 < (1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 p.1 p.2 -
          (1 / (k₀ ^ 4 * r ^ 4)) * kernelFn Φ Ψ Θ 7 p.1 p.2 := by
    intro p _
    set u := (p.1 - Φ) ^ 2 + Ψ ^ 2 + (p.2 - Θ) ^ 2
    have hu : 0 < u := by positivity
    have hΨ_le_u : Ψ ^ 2 ≤ u := by nlinarith [sq_nonneg (p.1 - Φ), sq_nonneg (p.2 - Θ)]
    have hkru : 1 < k₀ ^ 2 * r ^ 2 * u := by
      have h1 : 1 < (k₀ * r * Ψ) ^ 2 := by nlinarith
      have h2 : (k₀ * r * Ψ) ^ 2 ≤ k₀ ^ 2 * r ^ 2 * u := by
        calc (k₀ * r * Ψ) ^ 2 = k₀ ^ 2 * r ^ 2 * Ψ ^ 2 := by ring
          _ ≤ k₀ ^ 2 * r ^ 2 * u := mul_le_mul_of_nonneg_left hΨ_le_u (by positivity)
      linarith
    have h7_eq : kernelFn Φ Ψ Θ 7 p.1 p.2 = kernelFn Φ Ψ Θ 5 p.1 p.2 * u⁻¹ := by
      rw [kernelFn_def, kernelFn_def]
      have hexp : -((7 : ℕ) : ℝ) / 2 = -((5 : ℕ) : ℝ) / 2 + (-1 : ℝ) := by norm_num
      rw [hexp, Real.rpow_add hu, Real.rpow_neg_one]
    rw [h7_eq]
    have hf5_pos : 0 < kernelFn Φ Ψ Θ 5 p.1 p.2 := kernelFn_pos Φ hΨ.ne' Θ 5 p.1 p.2
    have hsub_eq :
        (1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 p.1 p.2 -
          (1 / (k₀ ^ 4 * r ^ 4)) * (kernelFn Φ Ψ Θ 5 p.1 p.2 * u⁻¹) =
          kernelFn Φ Ψ Θ 5 p.1 p.2 * (k₀ ^ 2 * r ^ 2 * u - 1) / (k₀ ^ 4 * r ^ 4 * u) := by
      field_simp [hk₀.ne', hr.ne', hu.ne']
    rw [hsub_eq]
    exact div_pos (mul_pos hf5_pos (by linarith)) (by positivity)
  have hsupp_eq :
      Function.support
        (fun p : ℝ × ℝ ↦
          (1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 p.1 p.2 -
            (1 / (k₀ ^ 4 * r ^ 4)) * kernelFn Φ Ψ Θ 7 p.1 p.2) ∩ capBox Lx Lz r =
        capBox Lx Lz r := by
    ext p
    simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
    intro hp
    exact (hdiff_pos p hp).ne'
  have hmeas_pos : 0 < volume (capBox Lx Lz r) := by
    rw [capBox_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    have h1 : 0 < Lx / (2 * r) - -Lx / (2 * r) := by
      have : Lx / (2 * r) - -Lx / (2 * r) = Lx / r := by ring
      rw [this]
      exact div_pos hLx hr
    have h2 : 0 < Lz / (2 * r) - -Lz / (2 * r) := by
      have : Lz / (2 * r) - -Lz / (2 * r) = Lz / r := by ring
      rw [this]
      exact div_pos hLz hr
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1).ne' (ENNReal.ofReal_pos.mpr h2).ne'
  have hint_diff_pos :
      0 < ∫ p in capBox Lx Lz r,
        ((1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 p.1 p.2 -
          (1 / (k₀ ^ 4 * r ^ 4)) * kernelFn Φ Ψ Θ 7 p.1 p.2) := by
    have hmeas_box : MeasurableSet (capBox Lx Lz r) := by
      rw [capBox_def]
      exact measurableSet_Icc.prod measurableSet_Icc
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hmeas_box fun p hp ↦ (hdiff_pos p hp).le) hdiff_int, hsupp_eq]
    exact hmeas_pos
  have hint_lt :
      (∫ p in capBox Lx Lz r,
        (kernelFn Φ Ψ Θ 3 p.1 p.2 - (1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 p.1 p.2 +
          (1 / (k₀ ^ 4 * r ^ 4)) * kernelFn Φ Ψ Θ 7 p.1 p.2)) <
        ∫ p in capBox Lx Lz r, kernelFn Φ Ψ Θ 3 p.1 p.2 := by
    have heq :
        (∫ p in capBox Lx Lz r, kernelFn Φ Ψ Θ 3 p.1 p.2) -
          (∫ p in capBox Lx Lz r,
            (kernelFn Φ Ψ Θ 3 p.1 p.2 - (1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 p.1 p.2 +
              (1 / (k₀ ^ 4 * r ^ 4)) * kernelFn Φ Ψ Θ 7 p.1 p.2)) =
          ∫ p in capBox Lx Lz r,
            ((1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 p.1 p.2 -
              (1 / (k₀ ^ 4 * r ^ 4)) * kernelFn Φ Ψ Θ 7 p.1 p.2) := by
      rw [← integral_sub hint3 hint_full]
      congr 1 with p
      ring
    linarith
  rw [capChannelGain_def, capRadiatingChannelGain_def]
  have hpre : 0 < (η / (8 * Rrad)) * (Ψ / (4 * Real.pi)) := by positivity
  exact mul_lt_mul_of_pos_left hint_lt hpre

/-- Joint satisfiability witness for the Section V simulation benchmark (`θ = π/6`, `φ = π/3`,
`r = 5`, `d = 0.0628`, `λ = 2d`, `A = λ² / (4π)`): all domain hypotheses of Theorems 1–3 and
Corollaries 1–3 hold simultaneously, and the occupation ratio `μ_{oc} = 1 / π < 1`. -/
theorem benchmarkConfig_satisfies_hypotheses :
    let θ := Real.pi / 6
    let φ := Real.pi / 3
    let r : ℝ := 5
    let d : ℝ := 0.0628
    let lam := 2 * d
    let A := lam ^ 2 / (4 * Real.pi)
    let k₀ := 2 * Real.pi / lam
    φ ∈ Ioo 0 Real.pi ∧ θ ∈ Ioo 0 Real.pi ∧
      0 < d ∧ 0 < r ∧ 0 < k₀ ∧ 0 < A ∧
      0 < ulaTransverseSq φ θ ∧ A / d ^ 2 = 1 / Real.pi ∧ A / d ^ 2 < 1 := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hφ : Real.pi / 3 ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hθ : Real.pi / 6 ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have haSq : 0 < ulaTransverseSq (Real.pi / 3) (Real.pi / 6) := by
    rw [ulaTransverseSq_eq_dirCosY_sq_add_dirCosZ_sq]
    have hΨ := dirCosY_pos hφ hθ
    positivity
  have hratio : (2 * (0.0628 : ℝ)) ^ 2 / (4 * Real.pi) / (0.0628 : ℝ) ^ 2 = 1 / Real.pi := by
    field_simp [hpi.ne']
    ring
  refine ⟨hφ, hθ, by norm_num, by norm_num, by positivity, by positivity, haSq, hratio, ?_⟩
  rw [hratio, div_lt_one hpi]
  linarith

end Papers.arxiv_2404_08343
