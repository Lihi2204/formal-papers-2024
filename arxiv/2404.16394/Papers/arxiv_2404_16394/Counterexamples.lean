module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, "STAR-RIS-Assisted Communication Radar Coexistence: Analysis
   and Optimization", arXiv:2404.16394 (v1), https://arxiv.org/abs/2404.16394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16394.AchievableSINR
public import Papers.arxiv_2404_16394.RadarBeamforming
public import Papers.arxiv_2404_16394.RadarSINR
public import Papers.arxiv_2404_16394.StarRisGradients

/-!
# Joint Non-Vacuity Witness and Source Discrepancy Counterexamples

Concrete genuine-carrier non-vacuity instantiation of the full STAR-RIS coexistence system
(`M = 2`, `N = 2`, `Q = 2`, `K = 2`, `Z = 1`, `L = 2`) together with compiling counterexamples
demonstrating every mathematical error documented in `README.md#formalization-notes` for
`arXiv:2404.16394v1`.

## Main declarations

- `exists_genuine_system_nonvacuous`: non-vacuity of `PosSemidef` spatial correlations
  (`hoydisCorrMatrix`, `sincRisCorrMatrix`), `IsFeasibleP1`, positive SINRs, and nonzero gradient.
- `erratum_zeroPadded_hoydis_not_isHermitian`: `[A 0]` in `RIS_RADAR.tex` (`L152`) fails
  Hermitianity.
- `erratum_theorem1_theorem2_cascaded_strict_gap`: strict gap between Gaussian-equivalent SINRs
  and exact `fastFadingMeasure` SINRs in Theorems 1–2 (eqs. (15), (17)).
- `erratum_theorem2_literal_negative_sinr`: double subtraction of `\mathrm{tr}^2(\mathbf{R}_{BSk})`
  in eqs. (19), (49), and (38) yields negative denominator and SINR.
- `erratum_prop1_literal_gradient_mismatch`: literal Proposition 1
  gradient formula mismatches exact Wirtinger/real coordinate gradients.
- `erratum_algo1_armijo_repeated_phase_arg`: Algorithm 1 repeats `\theta^{n+1}` instead of
  `\beta^{n+1}` in `armijoQuadModel`.
- `erratum_eq27_armijo_amp_penalty_strict_decrease`: eq. (27)'s `-(1/\mu)` amplitude penalty in
  `armijoQuadModel` strictly accepts a PGAM step that strictly decreases a concave objective.
- `erratum_prop2_p4_min_vs_max`, `erratum_prop2_sherman_morrison_scalar_mismatch`,
  `erratum_prop2_eta2_numerator_suboptimal`, `erratum_appE_slackness_spurious_lam`: Prop. 2 and
  Appendix D–E (`(\mathcal{P}4)` sense, Sherman–Morrison factor, `\eta_{z,2}^\star` numerator,
  slackness numerator).
- `erratum_prop3_posDef_interference_floor`: Proposition 3 zero-interference
  limit fails for every budget `P_{\max}` when `\mathbf{R}_{RSk}` is positive definite.
-/

public section

namespace Papers.arxiv_2404_16394

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder BigOperators

noncomputable section

/-! ### 1. Concrete 2×2 Sinc Correlation PSD Helper and Genuine Non-Vacuity Witness -/

private lemma posSemidef_sincRisCorrMatrix_two :
    let pos : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦
      if i = 0 then 0 else (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 / 4, 0, 0]
    (sincRisCorrMatrix pos 1).PosSemidef := by
  intro pos
  let R := sincRisCorrMatrix pos 1
  have hH : R.IsHermitian := isHermitian_sincRisCorrMatrix pos 1
  have hdist : ‖pos 0 - pos 1‖ = 1 / 4 := by
    simp only [pos, Fin.isValue, ↓reduceIte, one_ne_zero, zero_sub, norm_neg,
      EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hsinc_val : Real.sinc (Real.pi * (2 * ‖pos 0 - pos 1‖ / 1)) = 2 / Real.pi := by
    rw [hdist, show Real.pi * (2 * (1 / 4 : ℝ) / 1) = Real.pi / 2 by ring,
      Real.sinc_of_ne_zero (by positivity [Real.pi_pos]), Real.sin_pi_div_two]
    ring
  have hs0 : 0 ≤ (2 / Real.pi : ℝ) := by positivity [Real.pi_pos]
  have hs1 : (2 / Real.pi : ℝ) ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
  have h00 : R 0 0 = 1 := sincRisCorrMatrix_diag pos 1 0
  have h11 : R 1 1 = 1 := sincRisCorrMatrix_diag pos 1 1
  have h01 : R 0 1 = ((2 / Real.pi : ℝ) : ℂ) := by
    simp only [R, sincRisCorrMatrix_def, Matrix.of_apply, hsinc_val]
  have h10 : R 1 0 = ((2 / Real.pi : ℝ) : ℂ) := by
    simp only [R, sincRisCorrMatrix_def, Matrix.of_apply, norm_sub_rev, hsinc_val]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x ↦ ?_⟩
  have hq : star x ⬝ᵥ (R *ᵥ x) =
      (((1 - 2 / Real.pi) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) +
        (2 / Real.pi) * ‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) := by
    have hns (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hns0 : star (x 0) * x 0 = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := hns (x 0)
    have hns1 : star (x 1) * x 1 = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := hns (x 1)
    have hnsp : star (x 0 + x 1) * (x 0 + x 1) = ((‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) := hns (x 0 + x 1)
    rw [star_add] at hnsp
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, h00, h01, h10, h11]
    have hexp : star (x 0) * (1 * x 0 + ((2 / Real.pi : ℝ) : ℂ) * x 1) +
        star (x 1) * (((2 / Real.pi : ℝ) : ℂ) * x 0 + 1 * x 1) =
        (1 - ((2 / Real.pi : ℝ) : ℂ)) * (star (x 0) * x 0 + star (x 1) * x 1) +
        ((2 / Real.pi : ℝ) : ℂ) * ((star (x 0) + star (x 1)) * (x 0 + x 1)) := by ring
    rw [hexp, hns0, hns1, hnsp]
    push_cast; ring
  rw [hq]
  have h1m : 0 ≤ 1 - 2 / Real.pi := sub_nonneg.mpr hs1
  exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, rfl⟩

/-- **Joint non-vacuity witness**: genuine `M = 2, N = 2, Q = 2, K = 2, Z = 1, L = 2` STAR-RIS
coexistence system with `hoydisCorrMatrix`, `sincRisCorrMatrix`, `ulaSteeringVec`, ES splitting
`β_t = β_r = √(1/2)`, `IsFeasibleP1`, positive radar/comm SINRs, and nonzero `S_0` gradient. -/
theorem exists_genuine_system_nonvacuous :
    let pos : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦
      if i = 0 then 0 else (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 / 4, 0, 0]
    let Rbs := hoydisCorrMatrix 2 1 0.3 (fun _ ↦ 0)
    let Rr := hoydisCorrMatrix 2 2 0.3 (fun p ↦ if p = 0 then -Real.pi / 2 else 0)
    let Rris := sincRisCorrMatrix pos 1
    let a : Fin 1 → Fin 2 → ℂ := fun _ ↦ ulaSteeringVec 2 0.5 1 0
    let α : Fin 1 → ℂ := fun _ ↦ 1
    let uBar : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ 1
    let wComb : Fin 1 → Fin 2 → ℂ := fun z ↦ optRadarCombiner 1 1 (α z) (a z) (uBar z)
    let wReg : Fin 2 → RisRegion := fun k ↦ if k = 0 then .trans else .refl
    let βt : Fin 2 → ℝ := fun _ ↦ Real.sqrt (1 / 2)
    let βr : Fin 2 → ℝ := fun _ ↦ Real.sqrt (1 / 2)
    let θt : Fin 2 → ℂ := fun _ ↦ 1
    let θr : Fin 2 → ℂ := fun n ↦ if n = 0 then 1 else Complex.I
    Rbs.PosSemidef ∧ Rr.PosSemidef ∧ Rris.PosSemidef ∧
      IsFeasibleP1 1 10 1 a α 1 wComb uBar θt θr βt βr ∧
      0 < closedFormRadarSINR (wComb 0) (uBar 0) (a 0) (α 0) 1 1 ∧
      0 < starRisSumSEGauss 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        Rbs Rris Rr uBar wReg 1 1 2 βt βr θt θr ∧
      realCoordGrad (fun b ↦ starRisSigPower (fun _ ↦ 1) (fun _ ↦ 1) Rbs Rris wReg
        b βr θt θr 0) βt 0 ≠ 0 := by
  intro pos Rbs Rr Rris a α uBar wComb wReg βt βr θt θr
  have hRbs : Rbs.PosSemidef := posSemidef_hoydisCorrMatrix 2 1 0.3 _
  have hRr : Rr.PosSemidef := posSemidef_hoydisCorrMatrix 2 2 0.3 _
  have hRris : Rris.PosSemidef := posSemidef_sincRisCorrMatrix_two
  have ha_val : a 0 = fun _ ↦ (1 : ℂ) := by
    ext q; simp [a, ulaSteeringVec_def]
  have hau : a 0 ⬝ᵥ uBar 0 ≠ 0 := by
    rw [ha_val]; simp [dotProduct, uBar]
  have ha0 : a 0 ≠ 0 := by
    intro h; have h1 : a 0 0 = 0 := congrFun h 0; rw [ha_val] at h1; simp at h1
  have hβ_sum : ∀ n : Fin 2, βt n ^ 2 + βr n ^ 2 = 1 := fun _ ↦ by
    dsimp [βt, βr]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hP1 : IsFeasibleP1 1 10 1 a α 1 wComb uBar θt θr βt βr := by
    refine isFeasibleP1_iff.mpr ⟨isFeasibleP3_iff.mpr ⟨fun z ↦ ?_, ?_⟩,
      isStarRisPhase_iff.mpr ⟨isUnitModulusPhase_iff.mpr fun _ ↦ by simp [θt],
        isUnitModulusPhase_iff.mpr fun n ↦ by fin_cases n <;> simp [θr]⟩,
      isEnergySplittingAmplitude_iff.mpr ⟨fun _ ↦ Real.sqrt_nonneg _,
        fun _ ↦ Real.sqrt_nonneg _, hβ_sum⟩⟩
    · fin_cases z
      have hrc := (closedFormRadarSINR_optRadarCombiner (σrSq := 1) (Q := 2) (by norm_num)
        Matrix.PosSemidef.one (show α 0 ≠ 0 by dsimp [α]; norm_num) ha0 hau).2
      dsimp only [wComb]; rw [hrc, ha_val]
      have htot : radarTotalCov (1 : ℝ) (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [radarTotalCov_def, Complex.ofReal_one, one_smul, two_smul]
      have hinv : (radarTotalCov (1 : ℝ) (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
          ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [htot]; exact Matrix.inv_eq_right_inv (by
          rw [smul_mul_smul_comm, one_mul, show (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 by norm_num,
            one_smul])
      rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      simp [α, uBar, dotProduct]
    · simp [uBar, vecNormSq_def]; norm_num
  have hrad_pos : 0 < closedFormRadarSINR (wComb 0) (uBar 0) (a 0) (α 0) 1 1 :=
    lt_of_lt_of_le (by norm_num) ((isFeasibleP3_iff.mp (isFeasibleP1_iff.mp hP1).1).1 0)
  have hRbs_all1 : ∀ i j : Fin 2, Rbs i j = 1 := fun i j ↦ by
    simp [Rbs, hoydisCorrMatrix_def, hoydisSteeringMatrix_def, Matrix.mul_apply]
  have hRris_diag : Rris 0 0 = 1 ∧ Rris 1 1 = 1 :=
    ⟨sincRisCorrMatrix_diag pos 1 0, sincRisCorrMatrix_diag pos 1 1⟩
  have hRris_off : 0 < (Rris 0 1).re ∧ 0 < (Rris 1 0).re := by
    have hdist : ‖pos 0 - pos 1‖ = 1 / 4 := by
      simp only [pos, Fin.isValue, ↓reduceIte, one_ne_zero, zero_sub, norm_neg,
        EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]
    have hs : 0 < Real.sinc (Real.pi / 2) := by
      rw [Real.sinc_of_ne_zero (by positivity [Real.pi_pos]), Real.sin_pi_div_two]
      positivity [Real.pi_pos]
    simp only [Rris, sincRisCorrMatrix_def, Matrix.of_apply, hdist,
      norm_sub_rev (pos 1) (pos 0), show Real.pi * (2 * (1 / 4 : ℝ) / 1) = Real.pi / 2 by ring,
      Complex.ofReal_re]
    exact ⟨hs, hs⟩
  have hRris_eq : Rris 0 1 = Rris 1 0 := by
    simp [Rris, sincRisCorrMatrix_def, norm_sub_rev]
  have hsum_pos : 0 < starRisSumSEGauss 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      Rbs Rris Rr uBar wReg 1 1 2 βt βr θt θr := by
    let Φ (u : RisRegion) := passiveBeamforming (modeSelect βt βr u) (modeSelect θt θr u)
    let Rbsi := userCovBSk (fun _ ↦ 1) (fun _ ↦ 1) Rbs Rris wReg βt βr θt θr
    have hqt : 0 ≤ risQuadTrace Rris (Φ .trans) := risQuadTrace_nonneg hRris _
    have hqt' : 0 ≤ risQuadTrace Rris (passiveBeamforming βt θt) := by simpa [Φ] using hqt
    have hRbs_tr : Rbs.trace.re = 2 := by
      simp [Matrix.trace, Matrix.diag, hRbs_all1]
    have hRbs_sq_tr : ((Rbs * Rbs).trace).re = 4 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, hRbs_all1]; norm_num
    have hRbsi_psd : ∀ i, (Rbsi i).PosSemidef := fun i ↦ by
      dsimp only [Rbsi]; rw [userCovBSk_def]
      exact posSemidef_covBSk (by norm_num) (by norm_num) hRbs hRris _
    have hlam_pos : 0 < normFactor Rbsi := by
      rw [normFactor_def, inv_pos]
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨0, Finset.mem_univ 0, ?_⟩
      · simpa using re_trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one (hRbsi_psd i)
      · simp only [Rbsi, userCovBSk_def, covBSk_def, wReg, ↓reduceIte, modeSelect_trans,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hRbs_tr]
        positivity
    have hRrsk_psd (k : Fin 2) :
        (userCovRSk (fun _ ↦ 1) (fun _ ↦ 1) Rr Rris wReg βt βr θt θr k).PosSemidef := by
      rw [userCovRSk_def]; exact posSemidef_covRSk (by norm_num) (by norm_num) hRr hRris _
    have hsinr_nonneg (k : Fin 2) : 0 ≤ commSINRGauss Rbsi
        (userCovRSk (fun _ ↦ 1) (fun _ ↦ 1) Rr Rris wReg βt βr θt θr k) uBar
        (normFactor Rbsi) 1 1 2 k := by
      rw [commSINRGauss_def, interfPowerGauss_def]
      refine div_nonneg (sigPower_nonneg _) ?_
      have h1 : 0 ≤ ((Rbsi k * Rbsi k).trace).re :=
        re_trace_mul_nonneg_of_posSemidef (hRbsi_psd k) (hRbsi_psd k)
      have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase k, ((Rbsi k * Rbsi i).trace).re :=
        Finset.sum_nonneg fun i _ ↦ re_trace_mul_nonneg_of_posSemidef (hRbsi_psd k) (hRbsi_psd i)
      have h3 : 0 ≤ radarInterfTerm uBar _ := radarInterfTerm_nonneg (hRrsk_psd k) uBar
      positivity
    have hden0_pos : 0 < interfPowerGauss Rbsi
        (userCovRSk (fun _ ↦ 1) (fun _ ↦ 1) Rr Rris wReg βt βr θt θr 0) uBar
        (normFactor Rbsi) 1 1 2 0 := by
      rw [interfPowerGauss_def]
      have h1 : 0 ≤ ((Rbsi 0 * Rbsi 0).trace).re :=
        re_trace_mul_nonneg_of_posSemidef (hRbsi_psd 0) (hRbsi_psd 0)
      have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase 0, ((Rbsi 0 * Rbsi i).trace).re :=
        Finset.sum_nonneg fun i _ ↦ re_trace_mul_nonneg_of_posSemidef (hRbsi_psd 0) (hRbsi_psd i)
      have h3 : 0 ≤ radarInterfTerm uBar _ := radarInterfTerm_nonneg (hRrsk_psd 0) uBar
      have h4 : 0 < 1 * ((2 : ℕ) : ℝ) / (normFactor Rbsi * 1) := by positivity
      have h5 : 0 ≤ ((2 : ℕ) : ℝ) / (normFactor Rbsi * 1 * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) *
          radarInterfTerm uBar (userCovRSk (fun _ ↦ 1) (fun _ ↦ 1) Rr Rris wReg βt βr θt θr 0) :=
        mul_nonneg (by positivity) h3
      linarith
    have hsig0_pos : 0 < sigPower (Rbsi 0) := by
      rw [sigPower_def]; refine sq_pos_of_pos ?_
      simp only [Rbsi, userCovBSk_def, covBSk_def, wReg, ↓reduceIte, modeSelect_trans,
        Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hRbs_tr]
      positivity
    have hsinr0_pos : 0 < commSINRGauss Rbsi
        (userCovRSk (fun _ ↦ 1) (fun _ ↦ 1) Rr Rris wReg βt βr θt θr 0) uBar
        (normFactor Rbsi) 1 1 2 0 := by
      rw [commSINRGauss_def]; exact div_pos hsig0_pos hden0_pos
    rw [starRisSumSEGauss_def, sumSE_def, div_one, one_mul, Fin.sum_univ_two]
    have hl0 : 0 < Real.logb 2 (1 + commSINRGauss Rbsi
        (userCovRSk (fun _ ↦ 1) (fun _ ↦ 1) Rr Rris wReg βt βr θt θr 0) uBar
        (normFactor Rbsi) 1 1 2 0) :=
      Real.logb_pos (by norm_num) (by linarith)
    have hl1 : 0 ≤ Real.logb 2 (1 + commSINRGauss Rbsi
        (userCovRSk (fun _ ↦ 1) (fun _ ↦ 1) Rr Rris wReg βt βr θt θr 1) uBar
        (normFactor Rbsi) 1 1 2 1) :=
      Real.logb_nonneg (by norm_num) (by linarith [hsinr_nonneg 1])
    linarith
  have hgrad_ne : realCoordGrad (fun b ↦ starRisSigPower (fun _ ↦ 1) (fun _ ↦ 1) Rbs Rris wReg
      b βr θt θr 0) βt 0 ≠ 0 := by
    rw [realCoordGrad_starRisSigPower_trans hRris.isHermitian]
    simp only [wReg, ↓reduceIte]
    have hRbs_tr : Rbs.trace.re = 2 := by
      simp [Matrix.trace, Matrix.diag, hRbs_all1]
    have hnu_pos : 0 < nuCoeff (fun _ ↦ 1)
        (userCovBSk (fun _ ↦ 1) (fun _ ↦ 1) Rbs Rris wReg βt βr θt θr) Rbs 0 := by
      rw [nuCoeff_def, userCovBSk_def, covBSk_def]
      simp only [wReg, ↓reduceIte, modeSelect_trans, Matrix.trace_smul, smul_eq_mul,
        Complex.re_ofReal_mul, hRbs_tr]
      have hqt := risQuadTrace_nonneg hRris (passiveBeamforming βt θt)
      positivity
    have haux_pos : 0 < ((risAuxMatrix Rris (passiveBeamforming βt θt))ᴴ 0 0 * θt 0).re := by
      have hθ0 : θt 0 = 1 := rfl
      rw [hθ0, mul_one, conjTranspose_apply, RCLike.star_def, Complex.conj_re, risAuxMatrix_def,
        Matrix.mul_apply]
      simp only [Fin.sum_univ_two, Matrix.mul_apply, passiveBeamforming_apply_same,
        passiveBeamforming_apply_ne _ _ (by decide : (0 : Fin 2) ≠ 1),
        passiveBeamforming_apply_ne _ _ (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero, zero_add]
      have hR10_re : Rris 1 0 = Rris 0 1 := hRris_eq.symm
      rw [hRris_diag.1, ← hR10_re]
      have h01r : ∃ r : ℝ, Rris 0 1 = (r : ℂ) ∧ 0 < r := by
        refine ⟨Real.sinc (Real.pi * (2 * ‖pos 0 - pos 1‖ / 1)),
          by simp only [Rris, sincRisCorrMatrix_def, Matrix.of_apply], ?_⟩
        rw [show ‖pos 0 - pos 1‖ = 1 / 4 by
          simp only [pos, Fin.isValue, ↓reduceIte, one_ne_zero, zero_sub, norm_neg,
            EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_three],
          show Real.pi * (2 * (1 / 4 : ℝ) / 1) = Real.pi / 2 by ring,
          Real.sinc_of_ne_zero (by positivity [Real.pi_pos]), Real.sin_pi_div_two]
        positivity [Real.pi_pos]
      rcases h01r with ⟨r, hr, hr_pos⟩
      have h01' : Rris 1 0 = (r : ℂ) := by rw [← hRris_eq, hr]
      rw [h01']
      have hθre : ∀ i : Fin 2, (θt i).re = 1 := fun _ ↦ rfl
      simp only [one_mul, mul_one, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, hθre]
      have hβ0 : 0 < βt 0 := Real.sqrt_pos.mpr (by norm_num)
      have hβ1 : 0 ≤ βt 1 := Real.sqrt_nonneg _
      nlinarith [sq_pos_of_pos hr_pos]
    exact ne_of_gt (mul_pos (mul_pos (by norm_num) hnu_pos) haux_pos)
  exact ⟨hRbs, hRr, hRris, hP1, hrad_pos, hsum_pos, hgrad_ne⟩

/-! ### 2. Section II.C (`RIS_RADAR.tex` L152): Zero-Padded Steering Matrix -/

/-- **Erratum (`RIS_RADAR.tex` L152)**: defining `\mathbf{R}_{\mathrm{BS}} = [\mathbf{A}\;
\mathbf{0}_{M \times (M-P)}]` directly from the zero-padded steering matrix rather than
`\mathbf{A}\mathbf{A}^{\mathsf{H}}` fails Hermitian symmetry (hence cannot be Hermitian PSD),
even for `M = 2, P = 1`. -/
theorem erratum_zeroPadded_hoydis_not_isHermitian :
    let A := hoydisSteeringMatrix 2 1 0.3 (fun _ ↦ 0)
    let Rpad : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if j.1 = 0 then A i 0 else 0
    ¬ Rpad.IsHermitian ∧ (hoydisCorrMatrix 2 1 0.3 (fun _ ↦ 0)).PosSemidef := by
  refine ⟨fun hH ↦ ?_, posSemidef_hoydisCorrMatrix 2 1 0.3 _⟩
  have h10 := congrFun (congrFun hH 1) 0
  simp [hoydisSteeringMatrix_def, Matrix.conjTranspose_apply] at h10

/-! ### 3. Theorems 1–2 (eqs. (15), (17)): Exact Cascaded vs. Gaussian SINRs -/

/-- **Erratum (Theorems 1–2 & Appendices A–B)**: exact `fastFadingMeasure` SINRs strictly differ
from the Gaussian-equivalent closed forms in Theorem 1 (eq. (15)) and Theorem 2 (eq. (17)) due to
non-vanishing fourth-moment BS–RIS coupling terms. -/
theorem erratum_theorem1_theorem2_cascaded_strict_gap :
    let βBk : Fin 1 → ℝ := 0
    let βSk : Fin 1 → ℝ := fun _ ↦ 1
    let βRk : Fin 1 → ℝ := 0
    let Φ : RisRegion → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let w : Fin 1 → RisRegion := fun _ ↦ .trans
    let uBar : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let uZero : Fin 1 → Fin 1 → ℂ := 0
    let Rbs : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Rris : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Rr : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Rbsi : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ :=
      fun i ↦ covBSk (βBk i) (1 * βSk i) Rbs Rris (Φ (w i))
    radarInterfScale 1 1 Rbsi Rbs 0 (1 * 1) Rris 1 <
      radarInterfScaleCascaded 1 1 Rbsi Rbs 0 1 1 βSk Rris Φ w 1 ∧
    stochRadarSINR (fastFadingMeasure 1 2 1 1)
      (fun _ ↦ 1) (uBar 0) (fun _ ↦ 1) 1 1 1 1
      (fastFadingHBR 0 Rbs Rr) (fastFadingHSR 1 Rris Rr)
      (fastFadingHBS 1 Rbs Rris) 1 (fastFadingEffBS βBk 1 βSk Rbs Rris Φ w) <
    stochRadarSINR (gaussChannelMeasure 2 Rbsi Rr)
      (fun _ ↦ 1) (uBar 0) (fun _ ↦ 1) 1 1 1 1
      (fun ω ↦ corrRayleighMatrix 0 Rbs (Matrix.of fun m q ↦ ω.2.1 (m, q)) Rr)
      (fun ω ↦ corrRayleighMatrix 1 Rris (Matrix.of fun m q ↦ ω.2.2.1 (m, q)) Rr)
      (fun ω ↦ corrRayleighMatrix 1 Rbs (Matrix.of fun m q ↦ ω.1 (m, q)) Rris)
      1 (fun i ω ↦ ω.2.2.2.1 i) ∧
    stochCommSINR (fastFadingMeasure 1 2 1 1) 0
      (fastFadingEffBS βBk 1 βSk Rbs Rris Φ w 0) (fastFadingEffBS βBk 1 βSk Rbs Rris Φ w)
      (fastFadingEffRS βRk 1 βSk Rr Rris Φ w 0) uZero (1 / 2) 1 1 1 <
    stochCommSINR (gaussChannelMeasure 2 Rbsi Rr) 0 (fun ω ↦ ω.2.2.2.1 0) (fun i ω ↦ ω.2.2.2.1 i)
      (fun ω ↦ ω.2.2.2.2) uZero (1 / 2) 1 1 1 := by
  intro βBk βSk βRk Φ w uBar uZero Rbs Rris Rr Rbsi
  have hqt : risQuadTrace Rris (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
    simp [risQuadTrace_def, Rris]
  have hRbsi0 : Rbsi 0 = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    simp [Rbsi, covBSk_def, Φ, Rbs, Rris, hqt, βBk, βSk]
  have hRbsi_psd : ∀ i : Fin 1, (Rbsi i).PosSemidef := fun i ↦ by
    fin_cases i; exact posSemidef_covBSk (by norm_num) (by norm_num)
      Matrix.PosSemidef.one Matrix.PosSemidef.one _
  have hrad_scale_g : radarInterfScale 1 1 Rbsi Rbs 0 (1 * 1) Rris 1 = 4 := by
    simp [radarInterfScale_def, hRbsi0, Rbs, Rris, hqt]; norm_num
  have hrad_scale_c : radarInterfScaleCascaded 1 1 Rbsi Rbs 0 1 1 βSk Rris Φ w 1 = 6 := by
    rw [radarInterfScaleCascaded_def, hrad_scale_g]
    simp [Rbs, Rris, Φ, βSk]; norm_num
  have hT1c := theorem1_radarSINR_cascaded (M := 1) (N := 2) (Q := 1) (K := 1) βBk βSk
    (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) (βBR := 0) (βBS := 1) (βSR := 1)
    le_rfl (by norm_num) (by norm_num) Matrix.PosSemidef.one Matrix.PosSemidef.one
    Matrix.PosSemidef.one Φ w 1 (fun _ ↦ 1) (uBar 0) (fun _ ↦ 1) 1 1 1 1
  have hT1g := theorem1_radarSINR_gauss (M := 1) (N := 2) (Q := 1) (K := 1) Rbsi Rr
    hRbsi_psd (βBR := 0) (βBS := 1) (βSR := 1) le_rfl (by norm_num) (by norm_num)
    Matrix.PosSemidef.one Matrix.PosSemidef.one Matrix.PosSemidef.one 1
    (fun _ ↦ 1) (uBar 0) (fun _ ↦ 1) 1 1 1 1
  have hT2c := theorem2_commSINR_cascaded (M := 1) (N := 2) (Q := 1) (K := 1) (Z := 1)
    (βBk := βBk) (βSk := βSk) (βRk := βRk) (βBS := 1) (βSR := 1) 0 (fun _ ↦ le_rfl)
    (by norm_num) (fun _ ↦ by norm_num) (by norm_num) le_rfl Matrix.PosSemidef.one
    Matrix.PosSemidef.one Matrix.PosSemidef.one Φ w uZero (1 / 2) 1 1 1
  have hT2g := theorem2_commSINR_gauss (M := 1) (N := 2) (Q := 1) (K := 1) (Z := 1) Rbsi Rr
    hRbsi_psd Matrix.PosSemidef.one uZero (1 / 2) 1 1 1 0
  have hsc_lt : (4 : ℝ) < 6 := by norm_num
  have hrad_sinr : stochRadarSINR (fastFadingMeasure 1 2 1 1)
      (fun _ ↦ 1) (uBar 0) (fun _ ↦ 1) 1 1 1 1
      (fastFadingHBR 0 Rbs Rr) (fastFadingHSR 1 Rris Rr)
      (fastFadingHBS 1 Rbs Rris) 1 (fastFadingEffBS βBk 1 βSk Rbs Rris Φ w) <
      stochRadarSINR (gaussChannelMeasure 2 Rbsi Rr)
        (fun _ ↦ 1) (uBar 0) (fun _ ↦ 1) 1 1 1 1
        (fun ω ↦ corrRayleighMatrix 0 Rbs (Matrix.of fun m q ↦ ω.2.1 (m, q)) Rr)
        (fun ω ↦ corrRayleighMatrix 1 Rris (Matrix.of fun m q ↦ ω.2.2.1 (m, q)) Rr)
        (fun ω ↦ corrRayleighMatrix 1 Rbs (Matrix.of fun m q ↦ ω.1 (m, q)) Rris)
        1 (fun i ω ↦ ω.2.2.2.1 i) := by
    rw [hT1c, hT1g, closedFormRadarSINR_def, closedFormRadarSINR_def, radarInterfMatrix_def,
      hrad_scale_c, hrad_scale_g]
    simp [uBar, vecNormSq_def, radarTargetMatrix_def, Matrix.mulVec, dotProduct]
    norm_num
  have hcomm_sinr : stochCommSINR (fastFadingMeasure 1 2 1 1) 0
      (fastFadingEffBS βBk 1 βSk Rbs Rris Φ w 0) (fastFadingEffBS βBk 1 βSk Rbs Rris Φ w)
      (fastFadingEffRS βRk 1 βSk Rr Rris Φ w 0) uZero (1 / 2) 1 1 1 <
      stochCommSINR (gaussChannelMeasure 2 Rbsi Rr) 0 (fun ω ↦ ω.2.2.2.1 0) (fun i ω ↦ ω.2.2.2.1 i)
        (fun ω ↦ ω.2.2.2.2) uZero (1 / 2) 1 1 1 := by
    rw [hT2c, hT2g]
    simp only [commSINRCascaded_def, commSINRGauss_def, interfPowerCascaded_def,
      interfPowerGauss_def, sigPower_def, radarInterfTerm_def, uZero, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.erase_singleton,
      Finset.sum_empty, hRbsi0, covBSk_def, risQuadTrace_def, Φ, βSk, w]
    norm_num
  exact ⟨hrad_scale_g.symm ▸ hrad_scale_c.symm ▸ hsc_lt, hrad_sinr, hcomm_sinr⟩

/-! ### 4. Theorem 2 (eq. (19)), Appendix B (eq. (49)), and Proposition 3 (eq. (38)) -/

/-- **Erratum (eqs. (19), (49), (38))**: subtracting
`\mathrm{tr}^2(\mathbf{R}_{BSk})` from `\mathrm{tr}(\mathbf{R}_{BSk}^2)` produces strictly
negative interference power and negative SINR when `\mathbf{R}_{BSk} = \mathbf{I}_2`, whereas the
Gaussian-equivalent SINR (equal to `stochCommSINR`) is strictly positive. -/
theorem erratum_theorem2_literal_negative_sinr :
    let Rbsi : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let uZero : Fin 1 → Fin 1 → ℂ := 0
    interfPowerLiteral Rbsi (1 : Matrix (Fin 1) (Fin 1) ℂ) uZero (1 / 2) 1 (1 / 10) 1 0 < 0 ∧
      commSINRLiteral Rbsi (1 : Matrix (Fin 1) (Fin 1) ℂ) uZero (1 / 2) 1 (1 / 10) 1 0 < 0 ∧
      commSINRNoRadarLiteral Rbsi (1 / 2) 1 (1 / 10) 0 < 0 ∧
      0 < commSINRGauss Rbsi (1 : Matrix (Fin 1) (Fin 1) ℂ) uZero (1 / 2) 1 (1 / 10) 1 0 ∧
      0 < stochCommSINR (gaussChannelMeasure 1 Rbsi (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0
        (fun ω ↦ ω.2.2.2.1 0) (fun i ω ↦ ω.2.2.2.1 i) (fun ω ↦ ω.2.2.2.2) uZero
        (1 / 2) 1 (1 / 10) 1 := by
  intro Rbsi uZero
  have hint_lit : interfPowerLiteral Rbsi (1 : Matrix (Fin 1) (Fin 1) ℂ) uZero
      (1 / 2) 1 (1 / 10) 1 0 = -9 / 5 := by
    simp [interfPowerLiteral_def, interfPowerGauss_def, sigPower_def, radarInterfTerm_def, Rbsi,
      uZero]
    norm_num
  have hsinr_lit : commSINRLiteral Rbsi (1 : Matrix (Fin 1) (Fin 1) ℂ) uZero
      (1 / 2) 1 (1 / 10) 1 0 = -20 / 9 := by
    rw [commSINRLiteral_def, hint_lit]
    simp [sigPower_def, Rbsi]; norm_num
  have hnorad_lit : commSINRNoRadarLiteral Rbsi (1 / 2) 1 (1 / 10) 0 = -20 / 9 := by
    simp [commSINRNoRadarLiteral_def, sigPower_def, Rbsi]; norm_num
  have hgauss : commSINRGauss Rbsi (1 : Matrix (Fin 1) (Fin 1) ℂ) uZero
      (1 / 2) 1 (1 / 10) 1 0 = 20 / 11 := by
    simp [commSINRGauss_def, interfPowerGauss_def, sigPower_def, radarInterfTerm_def, Rbsi, uZero]
    norm_num
  have hstoch := theorem2_commSINR_gauss (M := 2) (N := 1) (Q := 1) (K := 1) (Z := 1) Rbsi
    (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ Matrix.PosSemidef.one) Matrix.PosSemidef.one
    uZero (1 / 2) 1 (1 / 10) 1 0
  rw [hstoch, hgauss]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by norm_num⟩

/-! ### 5. Proposition 1 and Appendix C -/

/-- **Erratum (Proposition 1 & Appendix C)**: the literal
printed Prop. 1 formulas (with `-\mathrm{nuCoeff}` in `\bar{\nu}_k`, `i \in \mathcal{K}_u`, and
sign-flipped `-K/(\bar{\lambda}^2\rho)` in `\tilde{\nu}_{ki}`) have opposite sign from the exact
real/Wirtinger derivatives of both `starRisInterfLiteral` and `starRisSumSELiteral`, even at
`K = 1, M = 1, N = 1, \sigma_c^2 = 3`. -/
theorem erratum_prop1_literal_gradient_mismatch :
    let βBk : Fin 1 → ℝ := 0
    let βBSk : Fin 1 → ℝ := fun _ ↦ 1
    let βRk : Fin 1 → ℝ := 0
    let βRSk : Fin 1 → ℝ := 0
    let Rbs : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Rris : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Rr : Matrix (Fin 1) (Fin 1) ℂ := 1
    let uBar : Fin 1 → Fin 1 → ℂ := 0
    let w : Fin 1 → RisRegion := fun _ ↦ .trans
    let βt : Fin 1 → ℝ := fun _ ↦ 1
    let βr : Fin 1 → ℝ := 0
    let θt : Fin 1 → ℂ := fun _ ↦ 1
    let θr : Fin 1 → ℂ := fun _ ↦ 1
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    let lamBar := normFactor Rbsi
    let printedNuBar0 : ℝ := 2 * βBSk 0 * ((Rbsi 0 * Rbs).trace).re -
      2 * βBSk 0 * ((Rbsi 0).trace).re * (Rbs.trace).re
    let printedNuTilde00 : ℝ := βBSk 0 * ((Rbs * (Rbsi 0 + Rbsi 0)).trace).re -
      (1 / (lamBar ^ 2 * 1)) * βBSk 0 * (Rbs.trace).re * 3
    let printedCoeff := printedNuBar0 + printedNuTilde00
    realCoordGrad (fun b ↦ starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w 1 3 1
        b βr θt θr 0) βt 0 = 6 ∧
      2 * printedCoeff = -2 ∧
      Complex.conjWirtingerGrad (fun z ↦ (starRisSumSELiteral 1 βBk βBSk βRk βRSk Rbs Rris Rr
        uBar w 1 3 1 βt βr z θr : ℂ)) θt 0 ≠
      ((1 / (1 * Real.log 2) : ℝ) : ℂ) * (((3 : ℂ) * (2 : ℂ) - (1 : ℂ) * (printedCoeff : ℂ)) /
        (((1 + 1 / 3 : ℝ) : ℂ) * (3 : ℂ) ^ 2)) := by
  intro βBk βBSk βRk βRSk Rbs Rris Rr uBar w βt βr θt θr Rbsi lamBar
    printedNuBar0 printedNuTilde00 printedCoeff
  have hΦ : passiveBeamforming βt θt = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [passiveBeamforming_apply_same, βt, θt]
  have hRbsi0 : Rbsi 0 = 1 := by
    simp [Rbsi, userCovBSk_def, covBSk_def, risQuadTrace_def, βBk, βBSk, w, hΦ, Rbs, Rris]
  have hcov0 : userCovBSk βBk βBSk Rbs Rris w βt βr θt θr 0 = 1 := hRbsi0
  have hlam : lamBar = 1 := by
    simp [lamBar, normFactor_def, hRbsi0]
  have hnf0 : normFactor (userCovBSk βBk βBSk Rbs Rris w βt βr θt θr) = 1 := hlam
  have hpr : printedCoeff = -1 := by
    dsimp only [printedCoeff, printedNuBar0, printedNuTilde00]
    rw [hRbsi0, hlam]
    simp [βBSk, Rbs]; norm_num
  have hI_val (b : Fin 1 → ℝ) :
      starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w 1 3 1 b βr θt θr 0 =
        3 * (b 0) ^ 2 := by
    have hΦb : passiveBeamforming b θt = (b 0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [passiveBeamforming_apply_same, θt]
    have hcovb : userCovBSk βBk βBSk Rbs Rris w b βr θt θr 0 =
        ((b 0 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp [userCovBSk_def, covBSk_def, risQuadTrace_def, hΦb, w, βBk, βBSk, Rbs, Rris]
      simp [sq]
    have hnf : normFactor (userCovBSk βBk βBSk Rbs Rris w b βr θt θr) = (b 0 ^ 2)⁻¹ := by
      simp [normFactor_def, hcovb, sq]
    have hrad0 : radarInterfTerm uBar (userCovRSk βRk βRSk Rr Rris w b βr θt θr 0) = 0 := by
      simp [radarInterfTerm_def, uBar]
    simp only [starRisInterfLiteral_def, interfPowerLiteral_def, interfPowerGauss_def, sigPower_def,
      hrad0, hcovb, hnf]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.erase_singleton,
      Finset.sum_empty, Matrix.smul_mul, Matrix.mul_smul, one_mul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one, add_zero,
      div_inv_eq_mul, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hgradI : realCoordGrad (fun b ↦ starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr
      uBar w 1 3 1 b βr θt θr 0) βt 0 = 6 := by
    have hlam' : normFactor (userCovBSk βBk βBSk Rbs Rris w βt βr θt θr) ≠ 0 := by
      change lamBar ≠ 0; rw [hlam]; norm_num
    rw [(realCoordGrad_starRisInterfLiteral (βBk := βBk) (βBSk := βBSk) (βRk := βRk)
      (βRSk := βRSk) (Rbs := Rbs) (Rris := Rris) (Rr := Rr) (uBar := uBar) (w := w) (ρ := 1)
      (σcSq := 3) (L := 1) (βt := βt) (βr := βr) (θt := θt) (θr := θr) (k := 0) hlam'
      one_ne_zero one_ne_zero one_ne_zero Matrix.isHermitian_one).1]
    simp only [risTildeMatrixLiteral_def, interfDerivCoeffLiteral_def, interfDerivCoeffGauss_def,
      nuCoeff_def, risAuxMatrix_def, hΦ, hcov0, hnf0]
    simp [regionUsers_def, w, βBSk, βRSk, Rbs, Rris, θt, uBar, radarInterfTerm_def]
    norm_num
  have hSE : Complex.conjWirtingerGrad (fun z ↦ (starRisSumSELiteral 1 βBk βBSk βRk βRSk Rbs
      Rris Rr uBar w 1 3 1 βt βr z θr : ℂ)) θt 0 ≠
      ((1 / (1 * Real.log 2) : ℝ) : ℂ) * (((3 : ℂ) * (2 : ℂ) - (1 : ℂ) * (printedCoeff : ℂ)) /
        (((1 + 1 / 3 : ℝ) : ℂ) * (3 : ℂ) ^ 2)) := by
    have hlam' : normFactor (userCovBSk βBk βBSk Rbs Rris w βt βr θt θr) ≠ 0 := by
      change lamBar ≠ 0; rw [hlam]; norm_num
    have hS0 : starRisSigPower βBk βBSk Rbs Rris w βt βr θt θr 0 = 1 := by
      simp [starRisSigPower_def, sigPower_def, hcov0]
    have hI0 : starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w 1 3 1 βt βr θt θr 0 =
        3 := by
      rw [hI_val]; simp [βt]
    have hIpos : ∀ k : Fin 1, 0 < starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w
        1 3 1 βt βr θt θr k := fun k ↦ by
      fin_cases k
      change 0 < starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w 1 3 1 βt βr θt θr 0
      rw [hI0]; norm_num
    have hγpos : ∀ k : Fin 1, 0 < 1 + starRisSigPower βBk βBSk Rbs Rris w βt βr θt θr k /
        starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w 1 3 1 βt βr θt θr k := fun k ↦ by
      fin_cases k
      change 0 < 1 + starRisSigPower βBk βBSk Rbs Rris w βt βr θt θr 0 /
        starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w 1 3 1 βt βr θt θr 0
      rw [hS0, hI0]; norm_num
    rw [(conjWirtingerGrad_starRisSumSELiteral Matrix.isHermitian_one 1 βBk βBSk βRk βRSk Rbs Rr
      uBar w 1 3 1 βt βr θt θr one_ne_zero hlam' one_ne_zero one_ne_zero one_ne_zero
      hIpos hγpos).1]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, w,
      hS0, hI0, nuCoeff_def, risTildeMatrixLiteral_def, interfDerivCoeffLiteral_def,
      interfDerivCoeffGauss_def, risAuxMatrix_def, hcov0, hnf0, hΦ, Rbs, Rris, βt, θt, uBar,
      radarInterfTerm_def, regionUsers_def, βBSk, βRSk, hpr, Pi.zero_apply, star_zero]
    intro hEq
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpre_ne : ((1 / (1 * Real.log 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hcancel := mul_left_cancel₀ hpre_ne hEq
    simp at hcancel
    norm_num at hcancel
  refine ⟨hgradI, by rw [hpr]; norm_num, hSE⟩

/-! ### 6. Algorithm 1: Repeated `\theta^{n+1}` in Armijo Model -/

/-- **Erratum (Algorithm 1, L356, L359)**: repeating `\boldsymbol{\theta}^{n+1}` as the
fourth argument of `Q_{\mu_n}` instead of `\boldsymbol{\beta}^{n+1}` alters the quadratic model
whenever `\boldsymbol{\beta}^{n+1} \neq \mathrm{Re}(\boldsymbol{\theta}^{n+1})`. -/
theorem erratum_algo1_armijo_repeated_phase_arg :
    let θt : Fin 1 → ℂ := fun _ ↦ 1
    let θr : Fin 1 → ℂ := fun _ ↦ 1
    let βt : Fin 1 → ℝ := fun _ ↦ 0
    let βr : Fin 1 → ℝ := fun _ ↦ 1
    let gβt : Fin 1 → ℝ := fun _ ↦ 2
    armijoQuadModel 1 0 θt θr 0 0 βt βr gβt 0 θt θr
        (fun n ↦ (θt n).re) (fun n ↦ (θr n).re) ≠
      armijoQuadModel 1 0 θt θr 0 0 βt βr gβt 0 θt θr βt βr := by
  simp [armijoQuadModel_def, vecNormSq_def]; norm_num

/-- **Erratum (eq. (27) amplitude penalty)**: retaining `-(1/\mu)` on the real amplitude step
in `armijoQuadModel` instead of `-(1/(2\mu))` (`armijoQuadModelRepaired`) fails `f_n ≤ Q_{\mu_n}`
and allows the strict Armijo acceptance test `f(y) > Q_{\mu}(x; y)` to accept a PGAM amplitude
step `pgamNextAmplitude` that strictly decreases a smooth concave quadratic objective `f`. -/
theorem erratum_eq27_armijo_amp_penalty_strict_decrease :
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      fun bt br ↦ -(bt 0) + br 0 - (19 / 10 : ℝ) * ((bt 0 - 1) ^ 2 + (br 0) ^ 2)
    let θt : Fin 1 → ℂ := fun _ ↦ 1
    let θr : Fin 1 → ℂ := fun _ ↦ 1
    let βt : Fin 1 → ℝ := fun _ ↦ 1
    let βr : Fin 1 → ℝ := fun _ ↦ 0
    let gβt : Fin 1 → ℝ := fun _ ↦ -1
    let gβr : Fin 1 → ℝ := fun _ ↦ 1
    let y := pgamNextAmplitude (1 / 2) βt βr gβt gβr
    IsEnergySplittingAmplitude βt βr ∧
      IsEnergySplittingAmplitude y.1 y.2 ∧
      realCoordGrad (fun b ↦ f b βr) βt = gβt ∧
      realCoordGrad (fun b ↦ f βt b) βr = gβr ∧
      armijoQuadModel (1 / 2) (f βt βr) θt θr 0 0 βt βr gβt gβr θt θr y.1 y.2 < f y.1 y.2 ∧
      f y.1 y.2 < f βt βr := by
  intro f θt θr βt βr gβt gβr y
  have hy1 : y.1 0 = 1 / Real.sqrt 2 := by
    dsimp only [y]
    rw [pgamNextAmplitude_def, projStarRisAmplitude_def]
    dsimp only [βt, βr, gβt, gβr]
    rw [projUnitCirclePair_of_ne_zero (by norm_num)]
    have hsq : ((1 : ℝ) + 1 / 2 * -1) ^ 2 + (0 + 1 / 2 * 1) ^ 2 = 1 / 2 := by norm_num
    rw [hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hy2 : y.2 0 = 1 / Real.sqrt 2 := by
    dsimp only [y]
    rw [pgamNextAmplitude_def, projStarRisAmplitude_def]
    dsimp only [βt, βr, gβt, gβr]
    rw [projUnitCirclePair_of_ne_zero (by norm_num)]
    have hsq : ((1 : ℝ) + 1 / 2 * -1) ^ 2 + (0 + 1 / 2 * 1) ^ 2 = 1 / 2 := by norm_num
    rw [hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 71 / 50 := by
    have hlt : Real.sqrt 2 < Real.sqrt (5041 / 2500) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h5041 : Real.sqrt (5041 / 2500 : ℝ) = 71 / 50 := by
      rw [show (5041 / 2500 : ℝ) = (71 / 50) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hdist : (y.1 0 - 1) ^ 2 + (y.2 0) ^ 2 = 2 - Real.sqrt 2 := by
    rw [hy1, hy2]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]
    nlinarith [hsq2]
  have hf0 : f βt βr = -1 := by dsimp [f, βt, βr]; norm_num
  have hfy : f y.1 y.2 = -(19 / 10 : ℝ) * (2 - Real.sqrt 2) := by
    dsimp [f]; rw [hdist, hy1, hy2]; ring
  have hQ : armijoQuadModel (1 / 2) (f βt βr) θt θr 0 0 βt βr gβt gβr θt θr y.1 y.2 =
      -2 * (2 - Real.sqrt 2) := by
    rw [armijoQuadModel_def, hf0]
    simp only [Fin.sum_univ_one, sub_self, Pi.zero_apply, vecNormSq_def, norm_zero, sq,
      mul_zero, add_zero, sub_zero, Complex.zero_re]
    have h1 : (y.1 0 - βt 0) * (y.1 0 - βt 0) + (y.2 0 - βr 0) * (y.2 0 - βr 0) =
        2 - Real.sqrt 2 := by
      dsimp [βt, βr]; simpa [sq] using hdist
    have hlin : gβt 0 * (y.1 0 - βt 0) + gβr 0 * (y.2 0 - βr 0) = 1 := by
      dsimp [gβt, gβr, βt, βr]; rw [hy1, hy2]; ring
    rw [hlin, h1]; ring
  have hgβt : realCoordGrad (fun b ↦ f b βr) βt = gβt := by
    ext n; rw [Fin.eq_zero n]
    rw [realCoordGrad_apply]
    have hp : HasFDerivAt (fun b : Fin 1 → ℝ ↦ b 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) βt :=
      ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
    have h1 : HasFDerivAt (fun b : Fin 1 → ℝ ↦ -(b 0) + βr 0)
        (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) βt := by
      simpa using hp.neg.add_const (βr 0)
    have hsub : HasFDerivAt (fun b : Fin 1 → ℝ ↦ b 0 - 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) βt := hp.sub_const 1
    have hsq' : HasFDerivAt (fun b : Fin 1 → ℝ ↦ (b 0 - 1) ^ 2)
        ((2 * (βt 0 - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) βt := by
      simpa [pow_two, two_mul, add_smul] using hsub.fun_mul hsub
    have h2 : HasFDerivAt (fun b : Fin 1 → ℝ ↦ (19 / 10 : ℝ) * ((b 0 - 1) ^ 2 + (βr 0) ^ 2))
        (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) βt := by
      have hzero : 2 * (βt 0 - 1) = 0 := by simp [βt]
      rw [hzero, zero_smul] at hsq'
      simpa using (hsq'.add_const ((βr 0) ^ 2)).const_mul (19 / 10 : ℝ)
    have hfd : HasFDerivAt (fun b : Fin 1 → ℝ ↦ f b βr)
        ((-1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) βt := by
      simpa [f, neg_one_smul] using h1.fun_sub h2
    rw [hfd.fderiv]; simp [gβt]
  have hgβr : realCoordGrad (fun b ↦ f βt b) βr = gβr := by
    ext n; rw [Fin.eq_zero n]
    rw [realCoordGrad_apply]
    have hp : HasFDerivAt (fun b : Fin 1 → ℝ ↦ b 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) βr :=
      ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
    have h1 : HasFDerivAt (fun b : Fin 1 → ℝ ↦ -(βt 0) + b 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) βr := by
      simpa using hp.const_add (-(βt 0))
    have hsq' : HasFDerivAt (fun b : Fin 1 → ℝ ↦ (b 0) ^ 2)
        ((2 * βr 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) βr := by
      simpa [pow_two, two_mul, add_smul] using hp.fun_mul hp
    have h2 : HasFDerivAt (fun b : Fin 1 → ℝ ↦ (19 / 10 : ℝ) * ((βt 0 - 1) ^ 2 + (b 0) ^ 2))
        (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) βr := by
      have hzero : 2 * βr 0 = 0 := by simp [βr]
      rw [hzero, zero_smul] at hsq'
      simpa using (hsq'.const_add ((βt 0 - 1) ^ 2)).const_mul (19 / 10 : ℝ)
    have hfd : HasFDerivAt (fun b : Fin 1 → ℝ ↦ f βt b)
        ((1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) βr := by
      simpa [f, one_smul] using h1.fun_sub h2
    rw [hfd.fderiv]; simp [gβr]
  refine ⟨?_, ?_, hgβt, hgβr, ?_, ?_⟩
  · rw [isEnergySplittingAmplitude_iff]
    refine ⟨fun n ↦ by fin_cases n; simp [βt], fun n ↦ by fin_cases n; simp [βr],
      fun n ↦ by fin_cases n; simp [βt, βr]⟩
  · rw [isEnergySplittingAmplitude_iff]
    refine ⟨fun n ↦ by rw [Fin.eq_zero n, hy1]; positivity,
      fun n ↦ by rw [Fin.eq_zero n, hy2]; positivity,
      fun n ↦ by rw [Fin.eq_zero n, hy1, hy2]; field_simp; nlinarith [hsq2]⟩
  · rw [hQ, hfy]; nlinarith [hsqrt2_lt]
  · rw [hf0, hfy]; nlinarith [hsqrt2_lt]

/-! ### 7. Proposition 2 and Appendices D–E -/

/-- **Erratum (Appendix D `(\mathcal{P}4)`–`(\mathcal{P}5)` `\max` vs. `\min`)**: maximizing
`radarInterfTerm` strictly degrades `sumSE` when communication signals are active; maximizing
`sumSE` in `(\mathcal{P}3)` minimizes `radarInterfTerm`. -/
theorem erratum_prop2_p4_min_vs_max :
    let Rbsi : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let Rrsk : Matrix (Fin 1) (Fin 1) ℂ := 1
    let u₁ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let u₂ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 2
    radarInterfTerm u₁ Rrsk < radarInterfTerm u₂ Rrsk ∧
      sumSE 1 (fun k ↦ commSINRGauss Rbsi Rrsk u₂ 1 1 1 1 k) <
        sumSE 1 (fun k ↦ commSINRGauss Rbsi Rrsk u₁ 1 1 1 1 k) := by
  intro Rbsi Rrsk u₁ u₂
  have h1 : radarInterfTerm u₁ Rrsk = 1 := by simp [radarInterfTerm_def, u₁, Rrsk, dotProduct]
  have h2 : radarInterfTerm u₂ Rrsk = 4 := by
    simp [radarInterfTerm_def, u₂, Rrsk, dotProduct]; norm_num
  have hs1 : sumSE 1 (fun k ↦ commSINRGauss Rbsi Rrsk u₁ 1 1 1 1 k) = Real.logb 2 (4 / 3) := by
    simp [sumSE_def, commSINRGauss_def, interfPowerGauss_def, sigPower_def, h1, Rbsi]; norm_num
  have hs2 : sumSE 1 (fun k ↦ commSINRGauss Rbsi Rrsk u₂ 1 1 1 1 k) = Real.logb 2 (7 / 6) := by
    simp [sumSE_def, commSINRGauss_def, interfPowerGauss_def, sigPower_def, h2, Rbsi]; norm_num
  refine ⟨by linarith, ?_⟩
  rw [hs1, hs2]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- **Erratum (Prop. 2 `\bar{\gamma}^r` Sherman–Morrison factor)**: the literal scalar expression
`\frac{\gamma^r}{|\alpha_z|^2}(1 - \frac{\mathbf{a}^{\mathsf{H}}\mathbf{A}\mathbf{a}}
{\sigma_r^2 + \mathbf{A}})^{-1}` drops the factor `\sigma_r^2` from `radarGainThreshold`
(evaluated at `Q = 1, \sigma_r^2 = 2, \mathbf{c} = 1`). -/
theorem erratum_prop2_sherman_morrison_scalar_mismatch :
    let σrSq : ℝ := 2
    let c : Fin 1 → ℂ := 1
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.vecMulVec c (star c)
    let az : Fin 1 → ℂ := 1
    let printedScalarFormula :=
      (1 / ‖(1 : ℂ)‖ ^ 2) * (1 - ((star az ⬝ᵥ (A *ᵥ az)).re) / (σrSq + (A 0 0).re))⁻¹
    radarGainThreshold 1 1 σrSq A az ≠ printedScalarFormula := by
  intro σrSq c A az printedScalarFormula
  have hth : radarGainThreshold 1 1 σrSq A az = 3 := by
    rw [radarGainThreshold_def, radarTotalCov_inv_quadForm_vecMulVec (by norm_num)]
    simp [σrSq, c, az, vecNormSq_def]; norm_num
  have hpr : printedScalarFormula = 3 / 2 := by
    dsimp only [printedScalarFormula]
    simp [σrSq, A, c, az, Matrix.mulVec, dotProduct]; norm_num
  rw [hth, hpr]; norm_num

/-- **Erratum (Prop. 2 `\eta_{z,2}^\star` numerator)**: replacing `\mathbf{e}_z^{\mathsf{H}}
\mathbf{R}_{RSk}\mathbf{a}_z^*` by `\mathbf{a}_z^{\mathsf{T}}\mathbf{R}_{RSk}\mathbf{a}_z^*`
in `\eta_{z,2}^\star` fails optimality (`Q = 2`, `\mathbf{g} = [1, 2]^{\mathsf{T}}`,
`\mathbf{a} = [1, 0]^{\mathsf{T}}`, `\bar{\lambda}^\star = 0`), whereas `optRadarBeamformerRankOne`
achieves exact zero interference. -/
theorem erratum_prop2_eta2_numerator_suboptimal :
    let g : Fin 2 → ℂ := ![1, 2]
    let R := Matrix.vecMulVec g (star g)
    let a : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, 0]
    let ez := gramSchmidtOrthVec (a 0) g
    let uStar := optRadarBeamformerRankOne R (a 0) ez 1 0
    let eta2Lit : ℂ := -(a 0 ⬝ᵥ (R *ᵥ star (a 0))) /
      (((star ez ⬝ᵥ (R *ᵥ ez)).re + 0 : ℝ) : ℂ) * (Real.sqrt 1 : ℂ)
    let uLit : Fin 2 → ℂ := optRadarEta1 1 • star (a 0) + eta2Lit • ez
    IsFeasibleP4 (fun _ ↦ 1) (5 / 4) a (fun _ ↦ uStar) ∧
      IsFeasibleP4 (fun _ ↦ 1) (5 / 4) a (fun _ ↦ uLit) ∧
      radarInterfTerm (fun _ : Fin 1 ↦ uStar) R < radarInterfTerm (fun _ : Fin 1 ↦ uLit) R := by
  intro g R a ez uStar eta2Lit uLit
  have ha : vecNormSq (a 0) = 1 := by simp [a, vecNormSq_def]
  have hag : a 0 ⬝ᵥ g = 1 := by simp [a, g, dotProduct]
  have hv_eq : g - (a 0 ⬝ᵥ g) • star (a 0) = ![0, 2] := by
    rw [hag]; ext i; fin_cases i <;> simp [g, a]
  have hvn : vecNormSq (g - (a 0 ⬝ᵥ g) • star (a 0)) = 4 := by
    rw [hv_eq]; simp [vecNormSq_def]; norm_num
  have hez_eq : ez = ![0, 1] := by
    dsimp [ez]; rw [gramSchmidtOrthVec_def]; dsimp only
    rw [hvn, hv_eq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ext i; fin_cases i <;> simp
  have hRee : (star ez ⬝ᵥ (R *ᵥ ez)).re = 4 := by
    rw [hez_eq]; simp [R, g, Matrix.mulVec, dotProduct]; norm_num
  have hRea : star ez ⬝ᵥ (R *ᵥ star (a 0)) = 2 := by
    rw [hez_eq]; simp [R, g, a, Matrix.mulVec, dotProduct]
  have hRaa : a 0 ⬝ᵥ (R *ᵥ star (a 0)) = 1 := by
    simp [R, g, a, Matrix.mulVec, dotProduct]
  have huStar_eq : uStar = ![1, -1 / 2] := by
    dsimp only [uStar]
    rw [optRadarBeamformerRankOne_def, optRadarEta1_def, optRadarEta2_def,
      ite_eq_right_iff.mpr (fun h0 ↦ by linarith [hRee]), hRee, hRea, hez_eq]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
    fin_cases i <;> simp [a]; norm_num
  have huLit_eq : uLit = ![1, -1 / 4] := by
    dsimp only [uLit, eta2Lit]
    rw [optRadarEta1_def, hRaa, hRee, hez_eq]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
    fin_cases i <;> simp [a]
  refine ⟨isFeasibleP4_iff.mpr ⟨fun z ↦ ?_, ?_⟩, isFeasibleP4_iff.mpr ⟨fun z ↦ ?_, ?_⟩, ?_⟩
  · fin_cases z; dsimp only; rw [huStar_eq]; simp [a, dotProduct]
  · simp [huStar_eq, vecNormSq_def]; norm_num
  · fin_cases z; dsimp only; rw [huLit_eq]; simp [a, dotProduct]
  · simp [huLit_eq, vecNormSq_def]; norm_num
  · rw [radarInterfTerm_def, radarInterfTerm_def, Fin.sum_univ_one, Fin.sum_univ_one]
    rw [huStar_eq, huLit_eq]; simp [R, g, Matrix.mulVec, dotProduct, Complex.conj_ofNat]; norm_num

/-- **Erratum (Appendix E, eq. (76))**: the printed complementary slackness equation
adds a spurious `+\bar{\lambda}^\star` to the numerator of the power term
`(\mathbf{a}^{\mathsf{T}}\mathbf{R}\mathbf{a}^*)(\mathbf{e}^{\mathsf{H}}\mathbf{R}\mathbf{e})`. -/
theorem erratum_appE_slackness_spurious_lam :
    let g : Fin 2 → ℂ := ![1, 1]
    let R := Matrix.vecMulVec g (star g)
    let az : Fin 2 → ℂ := ![1, 0]
    let ez := gramSchmidtOrthVec az g
    let printedPowerTerm : ℝ :=
      1 * (1 + ((az ⬝ᵥ (R *ᵥ star az)).re * (star ez ⬝ᵥ (R *ᵥ ez)).re + 1) /
        ((star ez ⬝ᵥ (R *ᵥ ez)).re + 1) ^ 2)
    vecNormSq (optRadarBeamformerRankOne R az ez 1 1) ≠ printedPowerTerm := by
  intro g R az ez printedPowerTerm
  have haz : vecNormSq az = 1 := by simp [az, vecNormSq_def]
  have hag : az ⬝ᵥ g = 1 := by simp [az, g, dotProduct]
  have hv_eq : g - (az ⬝ᵥ g) • star az = ![0, 1] := by
    rw [hag]; ext i; fin_cases i <;> simp [g, az]
  have hvn : vecNormSq (g - (az ⬝ᵥ g) • star az) = 1 := by
    rw [hv_eq]; simp [vecNormSq_def]
  have hez_eq : ez = ![0, 1] := by
    dsimp [ez]; rw [gramSchmidtOrthVec_def]; dsimp only
    rw [hvn, Real.sqrt_one, one_div_one, Complex.ofReal_one, one_smul, hv_eq]; simp
  have hRee : (star ez ⬝ᵥ (R *ᵥ ez)).re = 1 := by
    rw [hez_eq]; simp [R, g, Matrix.mulVec, dotProduct]
  have hRaa : (az ⬝ᵥ (R *ᵥ star az)).re = 1 := by
    simp [R, g, az, Matrix.mulVec, dotProduct]
  rw [vecNormSq_optRadarBeamformerRankOne g haz (by norm_num) (by norm_num)
    (by rw [hRee]; norm_num)]
  dsimp only [printedPowerTerm]; rw [hRaa, hRee]; norm_num

/-! ### 8. Proposition 3: Positive-Definite Interference Floor -/

/-- **Erratum (Proposition 3, L489–494; Appendix E, L826)**: when
`\mathbf{R}_{RSk}` is positive definite (`\tilde{\beta}_{Rk} > 0`, `\mathbf{R}_{\mathrm{R}} > 0`),
no power budget `P_{\max}` can drive radar-to-UE interference to zero; `commSINRGauss` stays
uniformly strictly below `commSINRNoRadarGauss`. -/
theorem erratum_prop3_posDef_interference_floor :
    let Rr : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Rris : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Rbsi : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let Rrsk := covRSk 1 0 Rr Rris 1
    let a : Fin 1 → Fin 1 → ℂ := fun _ ↦ 1
    Rrsk.PosDef ∧
      ∀ pMax : ℝ, ∀ uBar : Fin 1 → Fin 1 → ℂ, IsFeasibleP4 (fun _ ↦ 1) pMax a uBar →
        1 ≤ radarInterfTerm uBar Rrsk ∧
        commSINRGauss Rbsi Rrsk uBar 1 1 1 1 0 < commSINRNoRadarGauss Rbsi 1 1 1 0 := by
  intro Rr Rris Rbsi Rrsk a
  have hRrsk : Rrsk = 1 := by
    simp [Rrsk, covRSk_def, Rr]
  refine ⟨hRrsk ▸ Matrix.PosDef.one, fun pMax uBar hu ↦ ?_⟩
  have hfloor := radarInterfTerm_pos_of_posDef (hRrsk ▸ Matrix.PosDef.one)
    (γBar := fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num) ⟨0, by norm_num⟩ (a := a)
    (fun z ↦ by fin_cases z; simp [a]) (isFeasibleP4_iff.mp hu).1
  have hval : (∑ z : Fin 1, (1 : ℝ) / (star (star (a z)) ⬝ᵥ (Rrsk⁻¹ *ᵥ star (a z))).re) = 1 := by
    rw [hRrsk]; simp [a, dotProduct]
  have hrad_ge : 1 ≤ radarInterfTerm uBar Rrsk := hval ▸ hfloor.2
  have hle : commSINRGauss Rbsi Rrsk uBar 1 1 1 1 0 ≤ commSINRNoRadarGauss Rbsi 1 1 1 0 :=
    commSINRGauss_le_commSINRNoRadarGauss Rbsi (hRrsk ▸ Matrix.PosDef.one.posSemidef) uBar
      (by norm_num) (by norm_num) 1 1 0 (by simp [Rbsi])
  have hne : commSINRGauss Rbsi Rrsk uBar 1 1 1 1 0 ≠ commSINRNoRadarGauss Rbsi 1 1 1 0 := by
    rw [show Rrsk = covRSk 1 0 Rr Rris 1 from rfl, ne_eq,
      commSINRGauss_eq_commSINRNoRadarGauss_iff (Rris := Rris)
        (Φ := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one uBar one_pos one_pos
        one_pos one_pos one_pos (by simp [risQuadTrace_def]) (by simp [sigPower_def, Rbsi])
        (by simp [Rbsi])]
    have hrad_rr : radarInterfTerm uBar Rr = radarInterfTerm uBar Rrsk := by rw [hRrsk]
    linarith
  exact ⟨hrad_ge, lt_of_le_of_ne hle hne⟩

end

end Papers.arxiv_2404_16394
