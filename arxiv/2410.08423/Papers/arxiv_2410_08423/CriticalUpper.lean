module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngwoo Kwon, Qian Qin, Guanyang Wang,
   Yuchen Wei, "A phase transition in sampling from Restricted Boltzmann Machines",
   arXiv:2410.08423, https://arxiv.org/abs/2410.08423, DOI: https://doi.org/10.1214/25-aap2265.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2410_08423.DynamicSystem
public import Papers.arxiv_2410_08423.SpectralConductance

import Mathlib.Analysis.Convex.Deriv

/-!
# Critical-Regime Close Coupling, Near-Log-Concavity, Isoperimetry, and `O(n^5)` Mixing

Formalizes the critical-threshold upper bound (`c = c_⋆`) of `arXiv:2410.08423` under standard
Lean axioms (`Sections 5.2.2–5.2.4` and `Appendix B.2.2`, `RBMv0.tex` lines 738–915, 1682–1766):
- `\label{lem:close}`: `probTvDist_gibbsKernel_sq_le_self`,
  `probTvDist_gibbsKernel_le_one_sub_pow`, `probTvDist_gibbsKernel_cStar_sq_le`.
- `\label{lem:n-infty}`, `\label{lem:logconc}`: `omegaCont`, `omegaCont_ofFinGrid`,
  `critical_second_deriv_limit_nonpos`, `one_div_le_polygamma_one`, `deriv_deriv_log_omegaCont`,
  `deriv_deriv_log_omegaCont_lt`, `iteratedDeriv_two_log_omegaCont_lt`.
- `\label{lem:iso}`: `gibbsStationary_cStar_isoperimetry`.
- `\label{pro:bound-critical}`, `\label{eq:thresholdmix2}`: `conductanceSq_cStar_ge`,
  `spectralGapSq_cStar_ge`, `probTvDist_comp_gibbsKernel_cStar_pow_le`,
  `sq_l2Norm_densityRatio_dirac_cStar_le`, `probTvDist_gibbsKernel_cStar_pow_le`,
  `mixingTime_cStar_isBigO`, `tau_critical_upper`.

## Formalization notes

All definitions and statements hold verbatim as printed in `RBMv0.tex`.
-/

public section

namespace Papers.arxiv_2410_08423

open Asymptotics Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma probReal_le_one' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (A : Set α) : μ.real A ≤ 1 :=
  (measureReal_mono (subset_univ A) (measure_ne_top μ _)).trans_eq probReal_univ

private lemma hasDerivAt_exp_const_mul (a y : ℝ) :
    HasDerivAt (fun z ↦ Real.exp (a * z)) (a * Real.exp (a * y)) y :=
  ((Real.hasDerivAt_exp (a * y)).comp y ((hasDerivAt_id' y).const_mul a)).congr_deriv (by ring)

private lemma hasDerivAt_grid_args (n : ℕ) (y : ℝ) {f : ℝ → ℝ} {d₁ d₂ : ℝ}
    (h1 : HasDerivAt f d₁ ((n : ℝ) * y + 1)) (h2 : HasDerivAt f d₂ ((n : ℝ) - (n : ℝ) * y + 1)) :
    HasDerivAt (fun z ↦ f ((n : ℝ) * z + 1)) ((n : ℝ) * d₁) y ∧
      HasDerivAt (fun z ↦ f ((n : ℝ) - (n : ℝ) * z + 1)) (-(n : ℝ) * d₂) y :=
  ⟨(h1.comp y (((hasDerivAt_id' y).const_mul (n : ℝ)).add_const 1)).congr_deriv (by ring),
   (h2.comp y ((((hasDerivAt_id' y).const_mul (n : ℝ)).const_sub (n : ℝ)).add_const
     1)).congr_deriv (by ring)⟩

/-! ### 1. Close coupling for `gibbsKernel cStar n ^ 2` -/

/-- Two-step total-variation contraction under `gibbsKernel c n`. -/
theorem probTvDist_gibbsKernel_sq_le_self (c : ℝ) (n : ℕ) (x x' : OmegaState n) :
    probTvDist ((gibbsKernel c n ^ 2) x) ((gibbsKernel c n ^ 2) x') ≤
      probTvDist (gibbsKernel c n x) (gibbsKernel c n x') := by
  let K := gibbsKernel c n; rw [probTvDist_eq_iSup_abs_measureReal_sub ((K ^ 2) x) ((K ^ 2) x')]
  refine ciSup_le fun A ↦ ?_; have hA : MeasurableSet A := (toFinite A).measurableSet
  rw [ciSup_pos hA]; let h : OmegaState n → ℝ := fun y ↦ markovStepOp K (A.indicator 1) y - 1 / 2
  have hh_le : ∀ y : OmegaState n, |h y| ≤ 1 / 2 := fun y ↦ by
    change |∫ z, A.indicator 1 z ∂(K y) - 1 / 2| ≤ 1 / 2; rw [integral_indicator_one hA, abs_le]
    exact ⟨by linarith [@measureReal_nonneg _ _ (K y) A], by linarith [probReal_le_one' (K y) A]⟩
  have hint_eq : ∀ z : OmegaState n, ∫ y, h y ∂(K z) = ((K ^ 2) z).real A - 1 / 2 := fun z ↦ by
    have hsq := congrFun (markovStepOp_gibbsKernel_sq c n (A.indicator 1)) z
    change ∫ y, (markovStepOp K (A.indicator 1) y - 1 / 2) ∂(K z) = _
    rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul, ← markovStepOp_apply, ← hsq, markovStepOp_apply, integral_indicator_one hA]
  have hb := abs_integral_sub_integral_le_two_mul_probTvDist (K x) (K x')
    (measurable_of_finite h) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (Eventually.of_forall hh_le) (Eventually.of_forall hh_le)
  rwa [hint_eq x, hint_eq x', show ((K ^ 2) x).real A - 1 / 2 - (((K ^ 2) x').real A - 1 / 2) =
      ((K ^ 2) x).real A - ((K ^ 2) x').real A by ring,
    show (2 : ℝ) * (1 / 2) * probTvDist (K x) (K x') = probTvDist (K x) (K x') by ring] at hb

/-- Synchronous binomial coupling bound on `OmegaState n` (`0 < n`). -/
theorem probTvDist_gibbsKernel_le_one_sub_pow {n : ℕ} (hn : 0 < n) (c : ℝ) (x x' : OmegaState n) :
    probTvDist (gibbsKernel c n x) (gibbsKernel c n x') ≤
      1 - (1 - |dynMap c x - dynMap c x'|) ^ n := by
  classical
  let μ := gibbsKernel c n x; let ν := gibbsKernel c n x'
  set p := dynMap c x; set q := dynMap c x'
  obtain ⟨hp0, hp1⟩ := dynMap_mem_Ioo c x; obtain ⟨hq0, hq1⟩ := dynMap_mem_Ioo c x'
  have hpq_eq : min p q + min (1 - p) (1 - q) = 1 - |p - q| := by
    rcases le_total p q with hle | hle
    · rw [min_eq_left hle, min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hle, min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
  have hsum_min : (1 - |p - q|) ^ n ≤ ∑ z : OmegaState n, min (μ.real {z}) (ν.real {z}) := by
    rw [← hpq_eq, add_pow, ← Fin.sum_univ_eq_sum_range _ (n + 1),
      ← (finEquivOmega hn).sum_comp fun z ↦ min (μ.real {z}) (ν.real {z})]
    refine Finset.sum_le_sum fun j _ ↦ ?_; simp only [finEquivOmega_apply]
    rw [gibbsKernel_real_singleton hn c x j, gibbsKernel_real_singleton hn c x' j]
    have hnn1 : 0 ≤ min p q := le_min hp0.le hq0.le
    have hnn2 : 0 ≤ min (1 - p) (1 - q) := le_min (by linarith) (by linarith)
    have hterm {r : ℝ} (hr0 : 0 ≤ r) (h1 : min p q ≤ r) (h2 : min (1 - p) (1 - q) ≤ 1 - r) :
        min p q ^ (j : ℕ) * min (1 - p) (1 - q) ^ (n - (j : ℕ)) * (n.choose j : ℝ) ≤
          (n.choose j : ℝ) * r ^ (j : ℕ) * (1 - r) ^ (n - (j : ℕ)) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hnn1 h1 _)
        (pow_le_pow_left₀ hnn2 h2 _) (pow_nonneg hnn2 _) (pow_nonneg hr0 _))
        (Nat.cast_nonneg _)).trans_eq (by ring)
    exact le_min (hterm hp0.le (min_le_left _ _) (min_le_left _ _))
      (hterm hq0.le (min_le_right _ _) (min_le_right _ _))
  have hev : ∀ (ρ σ : Measure (OmegaState n)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
      (B : Set (OmegaState n)),
      ρ.real B - σ.real B ≤ 1 - ∑ z : OmegaState n, min (ρ.real {z}) (σ.real {z}) :=
    fun ρ σ _ _ B ↦ by
      rw [← coe_toFinset B, ← MeasureTheory.sum_measureReal_singleton,
        ← MeasureTheory.sum_measureReal_singleton, ← Finset.sum_sub_distrib]
      exact ((Finset.sum_le_sum fun z _ ↦ sub_le_sub_left (min_le_right _ _) _).trans
        (Finset.sum_le_univ_sum_of_nonneg fun z ↦ sub_nonneg.mpr (min_le_left _ _))).trans_eq
        (by rw [Finset.sum_sub_distrib, MeasureTheory.sum_measureReal_singleton, Finset.coe_univ,
          probReal_univ])
  rw [probTvDist_eq_iSup_abs_measureReal_sub μ ν]
  refine (ciSup_le (c := 1 - ∑ z : OmegaState n, min (μ.real {z}) (ν.real {z})) fun B ↦ ?_).trans
    (by linarith)
  rw [ciSup_pos (toFinite B).measurableSet]
  exact abs_le.mpr ⟨by have h := hev ν μ B; simp_rw [min_comm (ν.real {_})] at h; linarith,
    hev μ ν B⟩

/-- Close coupling at `c = cStar` for `|(x : ℝ) - (x' : ℝ)| < 3 / (2 * n)` (`0 < n`, `Lemma 15`). -/
theorem probTvDist_gibbsKernel_cStar_sq_le {n : ℕ} (hn : 0 < n) {x x' : OmegaState n}
    (hxx' : |(x : ℝ) - (x' : ℝ)| < 3 / (2 * (n : ℝ))) :
    probTvDist ((gibbsKernel cStar n ^ 2) x) ((gibbsKernel cStar n ^ 2) x') ≤
      1 - Real.exp cStar := by
  rcases eq_or_ne x x' with rfl | hne
  · rw [probTvDist_self]; linarith [Real.exp_lt_one_iff.mpr cStar_neg]
  wlog hab : (x : ℝ) < (x' : ℝ) generalizing x x'
  · rw [probTvDist_comm]
    exact this (abs_sub_comm (x : ℝ) (x' : ℝ) ▸ hxx') hne.symm
      (lt_of_le_of_ne (not_lt.mp hab) fun h ↦ hne (Subtype.ext h.symm))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff : (x' : ℝ) - (x : ℝ) < 3 / (2 * (n : ℝ)) := by linarith [(abs_lt.mp hxx').1]
  obtain ⟨i, rfl⟩ := ofFinGrid_surjective n x; obtain ⟨j, rfl⟩ := ofFinGrid_surjective n x'
  have hij_lt : (i : ℕ) < (j : ℕ) := by
    exact_mod_cast (by simpa [coe_ofFinGrid, div_lt_div_iff_of_pos_right hn_pos] using hab :
      ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ))
  have hij_ub : 2 * (j : ℕ) < 2 * (i : ℕ) + 3 := by
    have hmul := mul_lt_mul_of_pos_right hdiff (show (0 : ℝ) < 2 * n by positivity)
    simp only [coe_ofFinGrid] at hmul; field_simp [hn_pos.ne'] at hmul
    exact_mod_cast (by linarith : (2 : ℝ) * (j : ℝ) < 2 * (i : ℝ) + 3)
  have hj_eq : (j : ℕ) = (i : ℕ) + 1 := (by omega); let x₀ : ℝ := (ofFinGrid n i : ℝ)
  let h : ℝ := 1 / (n : ℝ); have hh_pos : 0 < h := by positivity
  have hx₀_nn : 0 ≤ x₀ := coe_nonneg (ofFinGrid n i)
  have hb_eq : (ofFinGrid n j : ℝ) = x₀ + h := by
    dsimp [x₀, h]; simp only [coe_ofFinGrid, hj_eq]; push_cast; ring
  have hxh_pos : 0 < x₀ + h := (by linarith); have hconv := convexOn_dynMap_Icc cStar_neg
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hxh_mem : x₀ + h ∈ Icc (0 : ℝ) 1 := hb_eq ▸ coe_mem_Icc (ofFinGrid n j)
  have htsum : x₀ / (x₀ + h) + h / (x₀ + h) = 1 := by field_simp [hxh_pos.ne']
  have hc1 := hconv.2 h0_mem hxh_mem (div_nonneg hx₀_nn hxh_pos.le)
    (div_nonneg hh_pos.le hxh_pos.le) htsum
  have hc2 := hconv.2 h0_mem hxh_mem (div_nonneg hh_pos.le hxh_pos.le)
    (div_nonneg hx₀_nn hxh_pos.le) (by linarith)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hxh_pos.ne'] at hc1 hc2
  have hsec : dynMap cStar x₀ - dynMap cStar (x₀ + h) ≤ dynMap cStar 0 - dynMap cStar h := by
    have hrhs : x₀ / (x₀ + h) * dynMap cStar 0 + h / (x₀ + h) * dynMap cStar (x₀ + h) +
        (h / (x₀ + h) * dynMap cStar 0 + x₀ / (x₀ + h) * dynMap cStar (x₀ + h)) =
        dynMap cStar 0 + dynMap cStar (x₀ + h) := by
      linear_combination (dynMap cStar 0 + dynMap cStar (x₀ + h)) * htsum
    linarith [add_le_add hc1 hc2]
  have habs_m : |dynMap cStar (ofFinGrid n i) - dynMap cStar (ofFinGrid n j)| ≤
      1 / 2 - 1 / (1 + Real.exp (-cStar / (n : ℝ))) := by
    rw [abs_of_pos (sub_pos.mpr (dynMap_strictAnti_of_neg cStar_neg hab)), hb_eq]
    refine hsec.trans_eq ?_; dsimp [h]
    rw [dynMap_def, mul_zero, Real.sigmoid_zero, dynMap_def, Real.sigmoid_def,
      show -(cStar * (1 / (n : ℝ))) = -cStar / (n : ℝ) by ring, one_div]; ring
  set z : ℝ := -cStar / (n : ℝ); have hz_pos : 0 < z := div_pos (neg_pos.mpr cStar_neg) hn_pos
  have hexp_le : Real.exp (-z) ≤ 1 / 2 + 1 / (1 + Real.exp z) := by
    have hprod : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 * Real.exp z * (1 + Real.exp z) by positivity)
    have hlhs : 2 * Real.exp z * (1 + Real.exp z) * Real.exp (-z) = 2 + 2 * Real.exp z := by
      linear_combination (2 + 2 * Real.exp z) * hprod
    have hrhs : 2 * Real.exp z * (1 + Real.exp z) * (1 / 2 + 1 / (1 + Real.exp z)) =
        Real.exp z ^ 2 + 3 * Real.exp z := by
      field_simp [(by positivity : (1 + Real.exp z) ≠ 0)]; ring
    rw [hlhs, hrhs]; nlinarith [Real.one_lt_exp_iff.mpr hz_pos]
  have hp := pow_le_pow_left₀ (Real.exp_pos (-z)).le
    (show Real.exp (-z) ≤ 1 - |dynMap cStar (ofFinGrid n i) - dynMap cStar (ofFinGrid n j)| by
      linarith) n
  rw [← Real.exp_nat_mul, show (n : ℝ) * (-z) = cStar by dsimp [z]; field_simp [hn_pos.ne']] at hp
  exact (probTvDist_gibbsKernel_sq_le_self cStar n _ _).trans
    ((probTvDist_gibbsKernel_le_one_sub_pow hn cStar _ _).trans (by linarith))

/-! ### 2. Smooth Gamma continuation `ω_n` and near-log-concavity -/

/-- Smooth real continuation `ω_n` of `π_{c,n}` onto `[0, 1]`. -/
noncomputable def omegaCont (c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (gibbsStationaryNorm c n)⁻¹ * Real.Gamma ((n : ℝ) + 1) /
    (Real.Gamma ((n : ℝ) * x + 1) * Real.Gamma ((n : ℝ) - (n : ℝ) * x + 1)) *
    (1 + Real.exp (c * x)) ^ n

lemma omegaCont_def (c : ℝ) (n : ℕ) (x : ℝ) :
    omegaCont c n x = (gibbsStationaryNorm c n)⁻¹ * Real.Gamma ((n : ℝ) + 1) /
      (Real.Gamma ((n : ℝ) * x + 1) * Real.Gamma ((n : ℝ) - (n : ℝ) * x + 1)) *
      (1 + Real.exp (c * x)) ^ n := (rfl)

/-- Strict positivity `0 < omegaCont c n x` for every `x ∈ [0, 1]`. -/
theorem omegaCont_pos_of_mem_Icc (c : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < omegaCont c n x := by
  rw [omegaCont_def]
  have hG1 := Real.Gamma_pos_of_pos (by nlinarith [hx.1, Nat.cast_nonneg (α := ℝ) n] :
    0 < (n : ℝ) * x + 1)
  have hG2 := Real.Gamma_pos_of_pos (by nlinarith [hx.2, Nat.cast_nonneg (α := ℝ) n] :
    0 < (n : ℝ) - (n : ℝ) * x + 1)
  positivity [gibbsStationaryNorm_pos c n,
    Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]

/-- On grid points `ofFinGrid n j` (`0 < n`), `omegaCont c n` matches `gibbsStationary c n`. -/
theorem omegaCont_ofFinGrid {n : ℕ} (hn : 0 < n) (c : ℝ) (j : Fin (n + 1)) :
    omegaCont c n (ofFinGrid n j) = (gibbsStationary c n).real {ofFinGrid n j} := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; have hj_le : (j : ℕ) ≤ n := by omega
  rw [omegaCont_def, gibbsStationary_real_singleton hn, gibbsStationaryWeight_def, coe_ofFinGrid,
    mul_div_cancel₀ _ hn0, show (n : ℝ) - (j : ℝ) = ((n - (j : ℕ) : ℕ) : ℝ) from
      (Nat.cast_sub hj_le).symm,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hfact : (n.choose j : ℝ) * (((j : ℕ).factorial : ℝ) * ((n - (j : ℕ)).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    exact_mod_cast (mul_assoc _ _ _).symm.trans (Nat.choose_mul_factorial_mul_factorial hj_le)
  rw [← hfact]
  field_simp [(by positivity [Nat.factorial_pos (j : ℕ), Nat.factorial_pos (n - (j : ℕ))] :
    (((j : ℕ).factorial : ℝ) * ((n - (j : ℕ)).factorial : ℝ)) ≠ 0)]

/-- For every `x : OmegaState n` (`0 < n`), `omegaCont c n (x : ℝ)` equals singleton mass. -/
theorem omegaCont_coe_omegaState {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n) :
    omegaCont c n (x : ℝ) = (gibbsStationary c n).real {x} := by
  obtain ⟨j, rfl⟩ := ofFinGrid_surjective n x; exact omegaCont_ofFinGrid hn c j

/-- Critical limiting second-derivative inequality on `(0, 1)` (`Lemma 30`). -/
theorem critical_second_deriv_limit_nonpos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    cStar ^ 2 * Real.exp (cStar * x) / (1 + Real.exp (cStar * x)) ^ 2 -
      1 / (1 - x) - 1 / x ≤ 0 := by
  let x₀ := fixedPoint cStar
  let g : ℝ → ℝ := fun y ↦
    cStar ^ 2 * y * (1 - y) - (Real.exp (-cStar * y) + 2 + Real.exp (cStar * y))
  let g' : ℝ → ℝ := fun y ↦
    cStar ^ 2 * (1 - 2 * y) - cStar * (Real.exp (cStar * y) - Real.exp (-cStar * y))
  let g'' : ℝ → ℝ := fun y ↦
    -2 * cStar ^ 2 - cStar ^ 2 * (Real.exp (cStar * y) + Real.exp (-cStar * y))
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (g' y) y := fun y ↦
    let hid := hasDerivAt_id' y
    (((((hid.const_mul (cStar ^ 2)).mul (hid.const_sub 1))).congr_deriv
      (show cStar ^ 2 * 1 * (1 - y) + cStar ^ 2 * y * -1 = cStar ^ 2 * (1 - 2 * y) by ring)).sub
      (((hasDerivAt_exp_const_mul (-cStar) y).add_const 2).add
        (hasDerivAt_exp_const_mul cStar y))).congr_deriv (by dsimp [g']; ring)
  have hg'_deriv : ∀ y : ℝ, HasDerivAt g' (g'' y) y := fun y ↦
    ((((((hasDerivAt_id' y).const_mul 2).const_sub 1).const_mul (cStar ^ 2)).congr_deriv
      (show cStar ^ 2 * -(2 * 1) = -2 * cStar ^ 2 by ring)).sub
      (((hasDerivAt_exp_const_mul cStar y).sub
        (hasDerivAt_exp_const_mul (-cStar) y)).const_mul cStar)).congr_deriv
      (by dsimp [g'']; ring)
  have hg_x₀ : g x₀ = 0 := by
    dsimp [g, x₀]; rw [exp_cStar_mul_fixedPoint, exp_neg_cStar_mul_fixedPoint]
    linear_combination -cStar * cStar_fixedPoint_mul_one_sub
  have hg'_x₀ : g' x₀ = 0 := by
    dsimp [g', x₀]; rw [exp_cStar_mul_fixedPoint, exp_neg_cStar_mul_fixedPoint]; ring
  have hg'_anti : Antitone g' :=
    antitone_of_deriv_nonpos (fun y ↦ (hg'_deriv y).differentiableAt) fun y ↦ by
      rw [(hg'_deriv y).deriv]; dsimp [g'']
      nlinarith [sq_nonneg cStar, Real.exp_pos (cStar * y), Real.exp_pos (-cStar * y)]
  have hg_cd : Continuous g := continuous_iff_continuousAt.mpr fun y ↦ (hg_deriv y).continuousAt
  have hg_dd : Differentiable ℝ g := fun y ↦ (hg_deriv y).differentiableAt
  have hg_nonpos : g x ≤ 0 := by
    rcases le_total x x₀ with hle | hge
    · exact (monotoneOn_of_deriv_nonneg (convex_Iic x₀) hg_cd.continuousOn hg_dd.differentiableOn
        (fun y hy ↦ by rw [(hg_deriv y).deriv, ← hg'_x₀]; exact hg'_anti (interior_subset hy))
        hle le_rfl hle).trans_eq hg_x₀
    · exact (antitoneOn_of_deriv_nonpos (convex_Ici x₀) hg_cd.continuousOn hg_dd.differentiableOn
        (fun y hy ↦ by rw [(hg_deriv y).deriv, ← hg'_x₀]; exact hg'_anti (interior_subset hy))
        le_rfl hge hge).trans_eq hg_x₀
  let E := Real.exp (-cStar * x) + 2 + Real.exp (cStar * x); have hE_pos : 0 < E := by positivity
  have hE_mul : E * Real.exp (cStar * x) = (1 + Real.exp (cStar * x)) ^ 2 := by
    have hprod : Real.exp (-cStar * x) * Real.exp (cStar * x) = 1 := by
      rw [← Real.exp_add, show -cStar * x + cStar * x = 0 by ring, Real.exp_zero]
    dsimp [E]; linear_combination hprod
  have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  rw [← hE_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne',
    show cStar ^ 2 / E - 1 / (1 - x) - 1 / x = g x / (E * (x * (1 - x))) by
      dsimp [g, E]; field_simp [hE_pos.ne', hx0.ne', hx1.ne']; ring]
  exact div_nonpos_of_nonpos_of_nonneg hg_nonpos (by positivity)

/-- Trigamma lower bound `1 / x ≤ ψ^{(1)}(x)` for all `x > 0`. -/
theorem one_div_le_polygamma_one {x : ℝ} (hx : 0 < x) : 1 / x ≤ Real.polygamma 1 x := by
  have hpoly : HasSum (fun k : ℕ ↦ 1 / (x + (k : ℝ)) ^ 2) (Real.polygamma 1 x) :=
    (Real.hasSum_polygamma_of_pos (le_refl 1) hx).congr_fun fun k ↦ by simp
  let f : ℕ → ℝ := fun k ↦ 1 / (x + (k : ℝ)) - 1 / (x + (k : ℝ) + 1)
  have hf_le : ∀ k : ℕ, 0 ≤ f k ∧ f k ≤ 1 / (x + (k : ℝ)) ^ 2 := fun k ↦ by
    have h1 : 0 < x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : 0 < x + (k : ℝ) + 1 := by linarith
    rw [show f k = 1 / ((x + (k : ℝ)) * (x + (k : ℝ) + 1)) by
      dsimp [f]; field_simp [h1.ne', h2.ne']; ring]
    exact ⟨by positivity, div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos h1) (by nlinarith)⟩
  have hpart : ∀ m : ℕ, ∑ k ∈ Finset.range m, f k = 1 / x - 1 / (x + (m : ℝ)) := fun m ↦ by
    induction m with
    | zero => simp [f]
    | succ m ih => rw [Finset.sum_range_succ, ih]; dsimp [f]; push_cast; ring
  have htend_inv : Tendsto (fun m : ℕ ↦ 1 / (x + (m : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
  have htend : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, f k) atTop (𝓝 (1 / x)) := by
    simp_rw [hpart]; simpa using tendsto_const_nhds.sub htend_inv
  exact hasSum_le (fun k ↦ (hf_le k).2)
    ((hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ (hf_le k).1) (1 / x)).mpr htend) hpoly

private noncomputable abbrev omegaNhd (n : ℕ) : Set ℝ := Ioo (-1 / (2 * n)) (1 + 1 / (2 * n))

private lemma Icc_subset_omegaNhd {n : ℕ} (hn : 0 < n) : Icc (0 : ℝ) 1 ⊆ omegaNhd n := by
  have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity [Nat.cast_pos (α := ℝ).mpr hn]
  exact fun x hx ↦ ⟨by linarith [hx.1, show -1 / (2 * (n : ℝ)) = -(1 / (2 * (n : ℝ))) by ring],
    by linarith [hx.2]⟩

private lemma hasDerivAt_log_omegaCont_on_nhd {n : ℕ} (hn : 0 < n) (c : ℝ)
    {y : ℝ} (hy : y ∈ omegaNhd n) :
    HasDerivAt (fun z ↦ Real.log (omegaCont c n z))
      ((n : ℝ) * (c * dynMap c y + Real.digamma ((n : ℝ) - (n : ℝ) * y + 1) -
        Real.digamma ((n : ℝ) * y + 1))) y ∧
    HasDerivAt (fun z ↦ (n : ℝ) * (c * dynMap c z + Real.digamma ((n : ℝ) - (n : ℝ) * z + 1) -
        Real.digamma ((n : ℝ) * z + 1)))
      ((n : ℝ) * (c ^ 2 * Real.exp (c * y) / (1 + Real.exp (c * y)) ^ 2 -
        (n : ℝ) * Real.polygamma 1 ((n : ℝ) - (n : ℝ) * y + 1) -
        (n : ℝ) * Real.polygamma 1 ((n : ℝ) * y + 1))) y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hargs : ∀ z ∈ omegaNhd n, 0 < (n : ℝ) * z + 1 ∧ 0 < (n : ℝ) - (n : ℝ) * z + 1 :=
    fun z hz ↦ by
      have hmul1 := mul_lt_mul_of_pos_left hz.1 hn_pos
      have hmul2 := mul_lt_mul_of_pos_left hz.2 hn_pos
      have hhalf : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp [hn_pos.ne']
      rw [show -1 / (2 * (n : ℝ)) = -(1 / (2 * (n : ℝ))) by ring, mul_neg, hhalf] at hmul1
      rw [mul_add, mul_one, hhalf] at hmul2; exact ⟨by linarith, by linarith⟩
  obtain ⟨h1, h2⟩ := hargs y hy; refine ⟨?_, ?_⟩
  · obtain ⟨hdG1, hdG2⟩ := hasDerivAt_grid_args n y
      (Real.hasDerivAt_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
      (Real.hasDerivAt_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hdE : HasDerivAt (fun z ↦ (n : ℝ) * Real.log (1 + Real.exp (c * z)))
        ((n : ℝ) * (c * dynMap c y)) y :=
      ((((hasDerivAt_exp_const_mul c y).const_add 1).log (by positivity)).const_mul
        (n : ℝ)).congr_deriv (by rw [dynMap_def, sigmoid_eq_exp_div]; ring)
    let A := (gibbsStationaryNorm c n)⁻¹ * Real.Gamma ((n : ℝ) + 1)
    have hA : 0 < A := mul_pos (inv_pos.mpr (gibbsStationaryNorm_pos c n))
      (Real.Gamma_pos_of_pos (by positivity))
    have hev : (fun z ↦ Real.log (omegaCont c n z)) =ᶠ[𝓝 y] fun z ↦
        Real.log A - (Real.log ∘ Real.Gamma) ((n : ℝ) * z + 1) -
          (Real.log ∘ Real.Gamma) ((n : ℝ) - (n : ℝ) * z + 1) +
          (n : ℝ) * Real.log (1 + Real.exp (c * z)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      obtain ⟨hz1, hz2⟩ := hargs z hz
      have hG1 := Real.Gamma_pos_of_pos hz1; have hG2 := Real.Gamma_pos_of_pos hz2
      rw [omegaCont_def, Real.log_mul (div_pos hA (mul_pos hG1 hG2)).ne'
        (pow_pos (by positivity) n).ne', Real.log_div hA.ne' (mul_pos hG1 hG2).ne',
        Real.log_mul hG1.ne' hG2.ne', Real.log_pow]; simp only [Function.comp_apply]; ring
    exact (((((hasDerivAt_const y (Real.log A)).sub hdG1).sub hdG2).add
      hdE).congr_of_eventuallyEq hev).congr_deriv (by ring)
  · have hd_dig : ∀ {w : ℝ}, 0 < w → HasDerivAt Real.digamma (Real.polygamma 1 w) w :=
      fun hw ↦ by
        rw [← funext Real.polygamma_zero, Real.polygamma_succ]
        exact (Real.differentiableAt_polygamma 0 fun k ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt
    obtain ⟨hd3, hd2⟩ := hasDerivAt_grid_args n y (hd_dig h1) (hd_dig h2)
    have hd1 : HasDerivAt (fun z ↦ c * dynMap c z)
        (c ^ 2 * Real.exp (c * y) / (1 + Real.exp (c * y)) ^ 2) y :=
      ((hasDerivAt_dynMap c y).const_mul c).congr_deriv (by
        rw [dynMap_def, one_sub_sigmoid_eq, sigmoid_eq_exp_div]
        field_simp [(by positivity : (0 : ℝ) < 1 + Real.exp (c * y)).ne'])
    exact (((hd1.add hd2).sub hd3).const_mul (n : ℝ)).congr_deriv (by ring)

/-- Exact second derivative of `x ↦ log (omegaCont c n x)` on `[0, 1]` when `0 < n`. -/
theorem deriv_deriv_log_omegaCont {n : ℕ} (hn : 0 < n) (c : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    deriv (deriv (fun y ↦ Real.log (omegaCont c n y))) x =
      (n : ℝ) * (c ^ 2 * Real.exp (c * x) / (1 + Real.exp (c * x)) ^ 2 -
        (n : ℝ) * Real.polygamma 1 ((n : ℝ) - (n : ℝ) * x + 1) -
        (n : ℝ) * Real.polygamma 1 ((n : ℝ) * x + 1)) := by
  have hev : deriv (fun y ↦ Real.log (omegaCont c n y)) =ᶠ[𝓝 x] fun y ↦
      (n : ℝ) * (c * dynMap c y + Real.digamma ((n : ℝ) - (n : ℝ) * y + 1) -
        Real.digamma ((n : ℝ) * y + 1)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (Icc_subset_omegaNhd hn hx)] with y hy
    exact (hasDerivAt_log_omegaCont_on_nhd hn c hy).1.deriv
  exact ((hasDerivAt_log_omegaCont_on_nhd hn c
    (Icc_subset_omegaNhd hn hx)).2.congr_of_eventuallyEq hev).deriv

/-- Near-log-concavity at `c = cStar`: for `20 < n` and `x ∈ [0, 1]`,
`deriv (deriv (fun y ↦ Real.log (omegaCont cStar n y))) x < 800` (`Lemma 17`). -/
theorem deriv_deriv_log_omegaCont_lt {n : ℕ} (hn : 20 < n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    deriv (deriv (fun y ↦ Real.log (omegaCont cStar n y))) x < 800 := by
  have hn0 : 0 < n := (by omega); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  rw [deriv_deriv_log_omegaCont hn0 cStar hx]; set ε : ℝ := (n : ℝ)⁻¹
  have hε_lt : ε < 1 / 20 := by
    dsimp [ε]; rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hn)
  have htri_lb : ∀ {u : ℝ}, 0 ≤ u → 1 / (u + ε) ≤ (n : ℝ) * Real.polygamma 1 ((n : ℝ) * u + 1) :=
    fun {u} hu ↦ by
      have ha : 0 < (n : ℝ) * u + 1 := by nlinarith
      refine (le_of_eq ?_).trans
        (mul_le_mul_of_nonneg_left (one_div_le_polygamma_one ha) hn_pos.le)
      dsimp [ε]; field_simp [hn_pos.ne', ha.ne', (by linarith [inv_pos.mpr hn_pos] :
        0 < u + (n : ℝ)⁻¹).ne']
  have hp1 : 1 / (1 - x + ε) ≤ (n : ℝ) * Real.polygamma 1 ((n : ℝ) - (n : ℝ) * x + 1) := by
    simpa [mul_sub, mul_one] using htri_lb (sub_nonneg.mpr hx.2)
  set F : ℝ := cStar ^ 2 * Real.exp (cStar * x) / (1 + Real.exp (cStar * x)) ^ 2
  suffices hlt : F - 1 / (1 - x + ε) - 1 / (x + ε) < 800 * ε from
    (mul_le_mul_of_nonneg_left (by linarith [htri_lb hx.1]) hn_pos.le).trans_lt
      ((mul_lt_mul_of_pos_left hlt hn_pos).trans_eq (by dsimp [ε]; field_simp [hn_pos.ne']))
  have hF_lt10 : F < 10 := by
    obtain ⟨hc1, hc2⟩ := cStar_bounds
    rw [show F = cStar ^ 2 * (Real.sigmoid (cStar * x) * (1 - Real.sigmoid (cStar * x))) by
      dsimp [F]; rw [one_sub_sigmoid_eq, sigmoid_eq_exp_div]
      field_simp [(by positivity : (0 : ℝ) < 1 + Real.exp (cStar * x)).ne']]
    nlinarith [mul_le_mul_of_nonneg_left
      (show Real.sigmoid (cStar * x) * (1 - Real.sigmoid (cStar * x)) ≤ 1 / 4 by
        nlinarith [sq_nonneg (Real.sigmoid (cStar * x) - 1 / 2)]) (sq_nonneg cStar)]
  have hε_pos : 0 < ε := inv_pos.mpr hn_pos
  by_cases hx_left : x ≤ 1 / 20
  · linarith [(lt_one_div (by norm_num : (0 : ℝ) < 10) (by linarith [hx.1])).mpr
      (by linarith : x + ε < 1 / 10), one_div_pos.mpr (by linarith [hx.2] : 0 < 1 - x + ε)]
  · by_cases hx_right : 19 / 20 ≤ x
    · linarith [(lt_one_div (by norm_num : (0 : ℝ) < 10) (by linarith [hx.2])).mpr
        (by linarith : 1 - x + ε < 1 / 10), one_div_pos.mpr (by linarith [hx.1] : 0 < x + ε)]
    · push Not at hx_left hx_right
      have hdiff_bound : ∀ u : ℝ, 1 / 20 < u → 1 / u - 1 / (u + ε) < 400 * ε := fun u hu ↦ by
        rw [show 1 / u - 1 / (u + ε) = ε / (u * (u + ε)) by
          field_simp [(by linarith : 0 < u).ne', (by linarith : 0 < u + ε).ne']; ring,
          show (400 : ℝ) * ε = ε / (1 / 400) by ring]
        exact div_lt_div_of_pos_left hε_pos (by norm_num) (by nlinarith)
      linarith [critical_second_deriv_limit_nonpos (x := x) ⟨by linarith, by linarith⟩,
        hdiff_bound (1 - x) (by linarith), hdiff_bound x hx_left]

/-- Near-log-concavity stated via `iteratedDeriv 2` for `20 < n` and `x ∈ [0, 1]` (`Lemma 17`). -/
theorem iteratedDeriv_two_log_omegaCont_lt {n : ℕ} (hn : 20 < n) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDeriv 2 (fun y ↦ Real.log (omegaCont cStar n y)) x < 800 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact deriv_deriv_log_omegaCont_lt hn hx

/-! ### 3. Three-set isoperimetric inequality at `c = cStar` -/

/-- Three-set isoperimetric inequality at `c = cStar` (`20 < n`, `Lemma 16`). -/
theorem gibbsStationary_cStar_isoperimetry {n : ℕ} (hn : 20 < n)
    {S₁ S₂ S₃ : Set (OmegaState n)} (hpart : IsThreePartition S₁ S₂ S₃)
    (hsep : ∀ x ∈ S₁, ∀ x' ∈ S₂, 3 / (2 * (n : ℝ)) ≤ |(x : ℝ) - (x' : ℝ)|) :
    1 / (Real.exp 100 * (n : ℝ) ^ 2) *
        (gibbsStationary cStar n).real S₁ * (gibbsStationary cStar n).real S₂ ≤
      (gibbsStationary cStar n).real S₃ := by
  classical
  rcases S₁.eq_empty_or_nonempty with rfl | hne₁; · simp [measureReal_nonneg]
  rcases S₂.eq_empty_or_nonempty with rfl | hne₂; · simp [measureReal_nonneg]
  set π := gibbsStationary cStar n
  have hex_max : ∀ {S : Set (OmegaState n)}, S.Nonempty →
      ∃ a ∈ S, ∀ x ∈ S, π.real {x} ≤ π.real {a} := fun {S} hne ↦ by
    obtain ⟨a, ha, hm⟩ := S.toFinset.exists_max_image (fun x ↦ π.real {x})
      (toFinset_nonempty.mpr hne)
    exact ⟨a, mem_toFinset.mp ha, fun x hx ↦ hm x (mem_toFinset.mpr hx)⟩
  obtain ⟨a₁, ha₁, hmax₁⟩ := hex_max hne₁; obtain ⟨a₂, ha₂, hmax₂⟩ := hex_max hne₂
  clear hne₁ hne₂ hex_max
  wlog hab : (a₁ : ℝ) < (a₂ : ℝ) generalizing S₁ S₂ a₁ a₂
  · obtain ⟨hd12, hd13, hd23, huniv⟩ := (isThreePartition_iff S₁ S₂ S₃).mp hpart
    have hlt : (a₂ : ℝ) < (a₁ : ℝ) := lt_of_le_of_ne (not_lt.mp hab) fun h ↦
      hd12.le_bot ⟨ha₁, Subtype.ext h.symm ▸ ha₂⟩
    have hp' : IsThreePartition S₂ S₁ S₃ := (isThreePartition_iff S₂ S₁ S₃).mpr
      ⟨hd12.symm, hd23, hd13, union_comm S₂ S₁ ▸ huniv⟩
    have hs' : ∀ x ∈ S₂, ∀ x' ∈ S₁, 3 / (2 * (n : ℝ)) ≤ |(x : ℝ) - (x' : ℝ)| :=
      fun x hx x' hx' ↦ abs_sub_comm (x' : ℝ) (x : ℝ) ▸ hsep x' hx' x hx
    linarith [this hp' hs' a₂ ha₂ hmax₂ a₁ ha₁ hmax₁ hlt,
      show 1 / (Real.exp 100 * (n : ℝ) ^ 2) * π.real S₁ * π.real S₂ =
        1 / (Real.exp 100 * (n : ℝ) ^ 2) * π.real S₂ * π.real S₁ by ring]
  obtain ⟨hd12, hd13, hd23, huniv⟩ := (isThreePartition_iff S₁ S₂ S₃).mp hpart
  have hn0 : 0 < n := (by omega); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  let B : Finset (OmegaState n) := S₁.toFinset.filter fun x ↦ (x : ℝ) ≤ (a₂ : ℝ)
  have ha₁_B : a₁ ∈ B := Finset.mem_filter.mpr ⟨mem_toFinset.mpr ha₁, hab.le⟩
  let b₁ : OmegaState n := B.max' ⟨a₁, ha₁_B⟩
  have hb₁_flt := Finset.mem_filter.mp (Finset.max'_mem B ⟨a₁, ha₁_B⟩)
  have hb₁_S₁ : b₁ ∈ S₁ := mem_toFinset.mp hb₁_flt.1
  have ha₁_le_b₁ : (a₁ : ℝ) ≤ (b₁ : ℝ) := Subtype.coe_le_coe.mpr (Finset.le_max' B a₁ ha₁_B)
  obtain ⟨j₁, hbj₁⟩ := ofFinGrid_surjective n b₁; obtain ⟨j₂, haj₂⟩ := ofFinGrid_surjective n a₂
  have hj_gap : (j₁ : ℕ) + 2 ≤ (j₂ : ℕ) := by
    have hsep_b := hsep b₁ hb₁_S₁ a₂ ha₂
    rw [abs_of_nonpos (by linarith [hb₁_flt.2]), neg_sub, ← hbj₁, ← haj₂,
      coe_ofFinGrid, coe_ofFinGrid] at hsep_b
    have hmul := mul_le_mul_of_nonneg_right hsep_b (show (0 : ℝ) ≤ 2 * n by positivity)
    field_simp [hn_pos.ne'] at hmul
    have hle_j : (j₁ : ℕ) ≤ (j₂ : ℕ) := by exact_mod_cast (by linarith : (j₁ : ℝ) ≤ (j₂ : ℝ))
    have hcast : 3 ≤ 2 * ((j₂ : ℕ) - (j₁ : ℕ)) := by
      exact_mod_cast (by push_cast [Nat.cast_sub hle_j]; linarith :
        (3 : ℝ) ≤ (2 * ((j₂ : ℕ) - (j₁ : ℕ)) : ℕ))
    omega
  let a₃ : OmegaState n := ofFinGrid n ⟨(j₁ : ℕ) + 1, by omega⟩
  have hb₁_lt_a₃ : (b₁ : ℝ) < (a₃ : ℝ) := by
    rw [← hbj₁]; simp only [a₃, coe_ofFinGrid]
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self (j₁ : ℕ)) hn_pos
  have ha₃_lt_a₂ : (a₃ : ℝ) < (a₂ : ℝ) := by
    rw [← haj₂]; simp only [a₃, coe_ofFinGrid]
    exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : (j₁ : ℕ) + 1 < (j₂ : ℕ))) hn_pos
  have ha₃_not_S₁ : a₃ ∉ S₁ := fun hS₁ ↦
    hb₁_lt_a₃.not_ge (Subtype.coe_le_coe.mpr (Finset.le_max' B a₃
      (Finset.mem_filter.mpr ⟨mem_toFinset.mpr hS₁, ha₃_lt_a₂.le⟩)))
  have ha₃_not_S₂ : a₃ ∉ S₂ := fun hS₂ ↦ by
    have hsep_3 := hsep b₁ hb₁_S₁ a₃ hS₂
    rw [← hbj₁] at hsep_3; simp only [a₃, coe_ofFinGrid] at hsep_3; push_cast at hsep_3
    rw [show ((j₁ : ℕ) : ℝ) / n - (((j₁ : ℕ) : ℝ) + 1) / n = -(1 / (n : ℝ)) by ring,
      abs_neg, abs_of_pos (by positivity)] at hsep_3
    have hmul := mul_le_mul_of_nonneg_right hsep_3 (show (0 : ℝ) ≤ 2 * n by positivity)
    field_simp [hn_pos.ne'] at hmul; linarith
  have ha₃_S₃ : a₃ ∈ S₃ := (huniv.symm ▸ mem_univ a₃ : a₃ ∈ S₁ ∪ S₂ ∪ S₃).resolve_left
    (not_or.mpr ⟨ha₃_not_S₁, ha₃_not_S₂⟩)
  have hcard_sum : S₁.toFinset.card + S₂.toFinset.card + S₃.toFinset.card ≤ n + 1 := by
    have hle := Finset.card_le_univ ((S₁.toFinset ∪ S₂.toFinset) ∪ S₃.toFinset)
    rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨disjoint_toFinset.mpr hd13, disjoint_toFinset.mpr hd23⟩),
      Finset.card_union_of_disjoint (disjoint_toFinset.mpr hd12), card_omegaState hn0] at hle
  have hcard_prod : (S₁.toFinset.card : ℝ) * (S₂.toFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have := Finset.one_le_card.mpr ⟨a₃, mem_toFinset.mpr ha₃_S₃⟩
    simpa only [sq, Nat.cast_mul] using Nat.cast_le (α := ℝ).mpr
      (Nat.mul_le_mul (by omega : S₁.toFinset.card ≤ n) (by omega : S₂.toFinset.card ≤ n))
  have hπ_ub : ∀ (S : Set (OmegaState n)) (a : OmegaState n),
      (∀ x ∈ S, π.real {x} ≤ π.real {a}) → π.real S ≤ (S.toFinset.card : ℝ) * π.real {a} :=
    fun S a hm ↦ by
      rw [← coe_toFinset S, ← MeasureTheory.sum_measureReal_singleton]
      exact (Finset.sum_le_sum fun x hx ↦ hm x (mem_toFinset.mp hx)).trans_eq (by simp)
  have hπ_prod : π.real S₁ * π.real S₂ ≤ (n : ℝ) ^ 2 * (π.real {a₁} * π.real {a₂}) :=
    (mul_le_mul (hπ_ub S₁ a₁ hmax₁) (hπ_ub S₂ a₂ hmax₂) measureReal_nonneg (by positivity)).trans
      ((by ring : ((S₁.toFinset.card : ℝ) * π.real {a₁}) *
          ((S₂.toFinset.card : ℝ) * π.real {a₂}) =
        ((S₁.toFinset.card : ℝ) * (S₂.toFinset.card : ℝ)) * (π.real {a₁} * π.real {a₂})).le.trans
        (mul_le_mul_of_nonneg_right hcard_prod (by positivity)))
  let q : ℝ → ℝ := fun x ↦ 400 * (x - (a₁ : ℝ)) * (x - (a₂ : ℝ))
  let q' : ℝ → ℝ := fun x ↦ 400 * (2 * x - (a₁ : ℝ) - (a₂ : ℝ))
  let g : ℝ → ℝ := (fun x ↦ Real.log (omegaCont cStar n x)) - q
  have hq_d1 : ∀ x : ℝ, HasDerivAt q (q' x) x := fun x ↦
    (((((hasDerivAt_id' x).sub_const (a₁ : ℝ)).const_mul 400).mul
      ((hasDerivAt_id' x).sub_const (a₂ : ℝ)))).congr_deriv (by dsimp [q']; ring)
  have hq_d2 : ∀ x : ℝ, HasDerivAt q' 800 x := fun x ↦
    ((((((hasDerivAt_id' x).const_mul 2).sub_const (a₁ : ℝ)).sub_const
      (a₂ : ℝ)).const_mul 400)).congr_deriv (by ring)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := fun x hx ↦
    (((hasDerivAt_log_omegaCont_on_nhd hn0 cStar (Icc_subset_omegaNhd hn0 hx)).1).sub
      (hq_d1 x)).continuousAt.continuousWithinAt
  have hg_d2_neg : ∀ x ∈ Icc (0 : ℝ) 1, deriv^[2] g x < 0 := fun x hx ↦ by
    have hev1 : deriv g =ᶠ[𝓝 x] fun y ↦
        (n : ℝ) * (cStar * dynMap cStar y + Real.digamma ((n : ℝ) - (n : ℝ) * y + 1) -
          Real.digamma ((n : ℝ) * y + 1)) - q' y := by
      filter_upwards [isOpen_Ioo.mem_nhds (Icc_subset_omegaNhd hn0 hx)] with y hy
      exact (((hasDerivAt_log_omegaCont_on_nhd hn0 cStar hy).1).sub (hq_d1 y)).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one,
      ((((hasDerivAt_log_omegaCont_on_nhd hn0 cStar (Icc_subset_omegaNhd hn0 hx)).2).sub
        (hq_d2 x)).congr_of_eventuallyEq hev1).deriv,
      ← deriv_deriv_log_omegaCont hn0 cStar hx]
    linarith [deriv_deriv_log_omegaCont_lt hn hx]
  let t₁ : ℝ := ((a₂ : ℝ) - (a₃ : ℝ)) / ((a₂ : ℝ) - (a₁ : ℝ))
  let t₂ : ℝ := ((a₃ : ℝ) - (a₁ : ℝ)) / ((a₂ : ℝ) - (a₁ : ℝ))
  have hden_pos : 0 < (a₂ : ℝ) - (a₁ : ℝ) := sub_pos.mpr hab
  have ht₁_nn : 0 ≤ t₁ := div_nonneg (sub_pos.mpr ha₃_lt_a₂).le hden_pos.le
  have ht₂_nn : 0 ≤ t₂ := div_nonneg (sub_pos.mpr (ha₁_le_b₁.trans_lt hb₁_lt_a₃)).le hden_pos.le
  have ht_sum : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; field_simp [hden_pos.ne']; ring
  have hconc_ineq := (strictConcaveOn_of_deriv2_neg' (convex_Icc 0 1) hg_cont
    hg_d2_neg).concaveOn.2 (coe_mem_Icc a₁) (coe_mem_Icc a₂) ht₁_nn ht₂_nn ht_sum
  simp only [smul_eq_mul, show t₁ * (a₁ : ℝ) + t₂ * (a₂ : ℝ) = (a₃ : ℝ) by
    dsimp [t₁, t₂]; field_simp [hden_pos.ne']; ring] at hconc_ineq
  have hg_val : ∀ a : OmegaState n, g (a : ℝ) = Real.log (π.real {a}) - q (a : ℝ) := fun a ↦ by
    simp [g, π, omegaCont_coe_omegaState hn0 cStar a]
  simp only [hg_val, q, sub_self, mul_zero, zero_mul, sub_zero] at hconc_ineq
  let hp_s := gibbsStationary_real_singleton_pos hn0 cStar
  have hlog_le : ∀ (a : OmegaState n) {t : ℝ}, t ≤ 1 →
      Real.log (π.real {a}) ≤ t * Real.log (π.real {a}) := fun a {t} ht ↦ by
    have hnp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht)
      (Real.log_nonpos (hp_s a).le (probReal_le_one' π {a}))
    linarith [sub_mul 1 t (Real.log (π.real {a})), one_mul (Real.log (π.real {a}))]
  have hquad_lb : -100 ≤ 400 * ((a₃ : ℝ) - (a₁ : ℝ)) * ((a₃ : ℝ) - (a₂ : ℝ)) := by
    have hdiff_le1 : (a₂ : ℝ) - (a₁ : ℝ) ≤ 1 := by linarith [coe_nonneg a₁, coe_le_one a₂]
    have hsq_amgm : ((a₃ : ℝ) - (a₁ : ℝ)) * ((a₂ : ℝ) - (a₃ : ℝ)) ≤
        (((a₂ : ℝ) - (a₁ : ℝ)) / 2) ^ 2 := by
      nlinarith [sq_nonneg (((a₃ : ℝ) - (a₁ : ℝ)) - ((a₂ : ℝ) - (a₃ : ℝ)))]
    nlinarith [show (((a₂ : ℝ) - (a₁ : ℝ)) / 2) ^ 2 ≤ 1 / 4 by nlinarith]
  have hexp_ineq := Real.exp_le_exp.mpr
    (by linarith [hlog_le a₁ (by linarith : t₁ ≤ 1), hlog_le a₂ (by linarith : t₂ ≤ 1)] :
      Real.log (π.real {a₁}) + Real.log (π.real {a₂}) - 100 ≤ Real.log (π.real {a₃}))
  rw [Real.exp_sub, Real.exp_add, Real.exp_log (hp_s a₁), Real.exp_log (hp_s a₂),
    Real.exp_log (hp_s a₃), div_eq_mul_inv] at hexp_ineq
  have hpos_den : 0 < Real.exp 100 * (n : ℝ) ^ 2 := by positivity
  rw [show 1 / (Real.exp 100 * (n : ℝ) ^ 2) * π.real S₁ * π.real S₂ =
      (π.real S₁ * π.real S₂) / (Real.exp 100 * (n : ℝ) ^ 2) by ring, div_le_iff₀ hpos_den]
  exact hπ_prod.trans ((by field_simp [(Real.exp_pos 100).ne'] :
      (n : ℝ) ^ 2 * (π.real {a₁} * π.real {a₂}) =
        (π.real {a₁} * π.real {a₂} * (Real.exp 100)⁻¹) * (Real.exp 100 * (n : ℝ) ^ 2)).le.trans
    (mul_le_mul_of_nonneg_right (hexp_ineq.trans
      (measureReal_mono (singleton_subset_iff.mpr ha₃_S₃) (measure_ne_top _ _))) hpos_den.le))

/-! ### 4. Critical conductance, spectral gap, TV decay, and `O(n^5)` mixing time -/

/-- Conductance lower bound at `c = cStar` (`20 < n`). -/
theorem conductanceSq_cStar_ge {n : ℕ} (hn : 20 < n) :
    Real.exp cStar / (16 * Real.exp 100 * (n : ℝ) ^ 2) ≤ conductanceSq cStar n := by
  have hn0 : 0 < n := by omega
  have hcond := conductanceSq_ge_of_close_coupling_and_isoperimetry hn0 cStar
    (δ := 3 / (2 * (n : ℝ))) (ε := Real.exp cStar) (κ := 1 / (Real.exp 100 * (n : ℝ) ^ 2))
    ⟨Real.exp_pos cStar, (Real.exp_lt_one_iff.mpr cStar_neg).le⟩ (by positivity)
    (fun _ _ h ↦ probTvDist_gibbsKernel_cStar_sq_le hn0 h)
    (fun _ _ _ hp hs ↦ gibbsStationary_cStar_isoperimetry hn hp hs)
    (a := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hge1 : 1 ≤ Real.exp 100 * (n : ℝ) ^ 2 := by
    nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 100),
      (by exact_mod_cast hn0 : (1 : ℝ) ≤ n)]
  have hmin : min ((1 - (1 / 2 : ℝ)) / 2)
      ((1 / 2 : ℝ) ^ 2 * (1 / (Real.exp 100 * (n : ℝ) ^ 2)) / 4) =
      1 / (16 * Real.exp 100 * (n : ℝ) ^ 2) := by
    refine (min_eq_right ?_).trans (by ring)
    convert (show 1 / (16 * Real.exp 100 * (n : ℝ) ^ 2) ≤ 1 / 4 by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) using 1 <;> ring
  rwa [hmin, ← div_eq_mul_one_div] at hcond

/-- Spectral-gap lower bound at `c = cStar` (`20 < n`). -/
theorem spectralGapSq_cStar_ge {n : ℕ} (hn : 20 < n) :
    Real.exp (2 * cStar) / (2048 * Real.exp 200 * (n : ℝ) ^ 4) ≤ spectralGapSq cStar n := by
  have hsq := pow_le_pow_left₀ (by positivity) (conductanceSq_cStar_ge hn) 2
  have hident : (Real.exp cStar / (16 * Real.exp 100 * (n : ℝ) ^ 2)) ^ 2 / 8 =
      Real.exp (2 * cStar) / (2048 * Real.exp 200 * (n : ℝ) ^ 4) := by
    have he1 : Real.exp cStar ^ 2 = Real.exp (2 * cStar) := by rw [sq, ← Real.exp_add, two_mul]
    have he2 : Real.exp 100 ^ 2 = Real.exp 200 := by rw [sq, ← Real.exp_add]; norm_num
    rw [div_pow, mul_pow, mul_pow, he1, he2]; ring
  linarith [(cheeger_gibbsKernel_sq (by omega : 0 < n) cStar).1,
    div_le_div_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 8)]

/-- Total-variation upper bound at `c = cStar` for initial law `μ` (`20 < n`, `Proposition 18`). -/
theorem probTvDist_comp_gibbsKernel_cStar_pow_le {n : ℕ} (hn : 20 < n)
    (μ : Measure (OmegaState n)) [IsProbabilityMeasure μ] (t : ℕ) :
    probTvDist ((gibbsKernel cStar n ^ t) ∘ₘ μ) (gibbsStationary cStar n) ≤
      (1 / 2) * l2Norm cStar n (fun x ↦ densityRatio cStar n μ x - 1) *
        (1 - Real.exp (2 * cStar) / (2048 * Real.exp 200 * (n : ℝ) ^ 4)) ^ (t / 2) := by
  have hn0 : 0 < n := by omega
  exact (probTvDist_comp_gibbsKernel_pow_le hn0 cStar μ t).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr (spectralGapSq_mem_Icc hn0 cStar).2)
      (by linarith [spectralGapSq_cStar_ge hn]) (t / 2))
    (mul_nonneg (by norm_num) (l2Norm_nonneg cStar n _)))

/-- Point-mass chi-squared upper bound at `c = cStar` (`0 < n`). -/
theorem sq_l2Norm_densityRatio_dirac_cStar_le {n : ℕ} (hn : 0 < n) (x : OmegaState n) :
    l2Norm cStar n (fun y ↦ densityRatio cStar n (Measure.dirac x) y - 1) ^ 2 ≤ (4 : ℝ) ^ n := by
  obtain ⟨j, rfl⟩ := ofFinGrid_surjective n x
  rw [sq_l2Norm_densityRatio_dirac_sub_one hn cStar (ofFinGrid n j),
    gibbsStationary_real_singleton hn cStar j, mul_inv_rev, inv_inv]
  have hw_ge1 : 1 ≤ gibbsStationaryWeight cStar n j := by
    rw [gibbsStationaryWeight_def]; have hc_ge1 : (1 : ℝ) ≤ n.choose j := by
      exact_mod_cast Nat.choose_pos (by omega)
    nlinarith [one_le_pow₀ (n := n) (by linarith [Real.exp_pos (cStar * ((j : ℝ) / (n : ℝ)))] :
      (1 : ℝ) ≤ 1 + Real.exp (cStar * ((j : ℝ) / (n : ℝ))))]
  have hnorm_le : gibbsStationaryNorm cStar n ≤ (4 : ℝ) ^ n := by
    rw [gibbsStationaryNorm_def]
    have hterm : ∀ k : Fin (n + 1), gibbsStationaryWeight cStar n k ≤
        (n.choose k : ℝ) * (2 : ℝ) ^ n := fun k ↦ by
      rw [gibbsStationaryWeight_def]; have hexp_le1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg cStar_neg.le (by positivity : 0 ≤ (k : ℝ) / (n : ℝ)))
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) n) (Nat.cast_nonneg _)
    have hsum_bin : (∑ k : Fin (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (n.choose k : ℝ)) (n + 1)]
      exact_mod_cast Nat.sum_range_choose n
    exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq
      (by rw [← Finset.sum_mul, hsum_bin, ← mul_pow]; norm_num)
  linarith [(mul_le_mul (inv_le_one_of_one_le₀ hw_ge1) hnorm_le
    (gibbsStationaryNorm_pos cStar n).le zero_le_one).trans_eq (one_mul _)]

/-- Point-mass total-variation decay at `c = cStar` (`20 < n`). -/
theorem probTvDist_gibbsKernel_cStar_pow_le {n : ℕ} (hn : 20 < n) (x : OmegaState n) (t : ℕ) :
    probTvDist ((gibbsKernel cStar n ^ t) x) (gibbsStationary cStar n) ≤
      (2 : ℝ) ^ (n - 1) *
        (1 - Real.exp (2 * cStar) / (2048 * Real.exp 200 * (n : ℝ) ^ 4)) ^ (t / 2) := by
  have hn0 : 0 < n := by omega
  have hsqrt_le : Real.sqrt (((gibbsStationary cStar n).real {x})⁻¹ - 1) ≤ (2 : ℝ) ^ n := by
    rw [← sq_l2Norm_densityRatio_dirac_sub_one hn0 cStar x,
      Real.sqrt_sq (l2Norm_nonneg cStar n _)]
    exact le_of_sq_le_sq ((sq_l2Norm_densityRatio_dirac_cStar_le hn0 x).trans_eq
      (by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num)) (by positivity)
  have hhalf_two : (1 / 2 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hn0).symm, pow_succ]
    ring
  have h1_nn : 0 ≤ 1 - spectralGapSq cStar n := sub_nonneg.mpr (spectralGapSq_mem_Icc hn0 cStar).2
  have hpow := pow_le_pow_left₀ h1_nn (by linarith [spectralGapSq_cStar_ge hn] :
    1 - spectralGapSq cStar n ≤
      1 - Real.exp (2 * cStar) / (2048 * Real.exp 200 * (n : ℝ) ^ 4)) (t / 2)
  exact (probTvDist_gibbsKernel_pow_le hn0 cStar x t).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hpow
      (pow_nonneg h1_nn _) (by positivity)).trans_eq (by rw [hhalf_two]))

/-- For every `ε > 0`, `τ(ε, K_{c_⋆, n}) = O(n^5)` as `n → ∞`. -/
theorem mixingTime_cStar_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ (mixingTime ε (gibbsKernel cStar n) (gibbsStationary cStar n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 5) := by
  let α : ℝ := Real.exp (2 * cStar) / (2048 * Real.exp 200); have hα_pos : 0 < α := by positivity
  let C : ℝ := (Real.log 2 + |Real.log ε| + 1) / α
  have hC_pos : 0 < C := div_pos (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) hα_pos
  refine IsBigO.of_bound (2 * (C + 1)) ?_; filter_upwards [eventually_gt_atTop 20] with n hn
  have hn0 : 0 < n := (by omega); have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  let γ : ℝ := Real.exp (2 * cStar) / (2048 * Real.exp 200 * (n : ℝ) ^ 4)
  let m : ℕ := ⌈C * (n : ℝ) ^ 5⌉₊; have hγ_eq : γ = α / (n : ℝ) ^ 4 := by dsimp [γ, α]; ring
  have h1_nn : 0 ≤ 1 - γ := by
    linarith [spectralGapSq_cStar_ge hn, (spectralGapSq_mem_Icc hn0 cStar).2]
  have htv_lt : ∀ x : OmegaState n,
      probTvDist ((gibbsKernel cStar n ^ (2 * m)) x) (gibbsStationary cStar n) < ε := fun x ↦ by
    have hb := probTvDist_gibbsKernel_cStar_pow_le hn x (2 * m)
    rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)] at hb
    have hpow_exp : (1 - γ) ^ m ≤ Real.exp (-(m : ℝ) * γ) :=
      (pow_le_pow_left₀ h1_nn (show 1 - γ ≤ Real.exp (-γ) by
        linarith [Real.add_one_le_exp (-γ)]) m).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have h2pow : (2 : ℝ) ^ (n - 1) ≤ Real.exp ((n : ℝ) * Real.log 2) :=
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)).trans_eq
        (by rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), Real.log_pow])
    have hprod_le : (2 : ℝ) ^ (n - 1) * (1 - γ) ^ m ≤
        Real.exp ((n : ℝ) * Real.log 2 - (m : ℝ) * γ) :=
      (mul_le_mul h2pow hpow_exp (pow_nonneg h1_nn m) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    have hlog_ub : (n : ℝ) * Real.log 2 - Real.log ε <
        (Real.log 2 + |Real.log ε| + 1) * (n : ℝ) := by
      linarith [neg_le_abs (Real.log ε), le_mul_of_one_le_right (abs_nonneg (Real.log ε)) hn1]
    have hnum : ((n : ℝ) * Real.log 2 - Real.log ε) * (n : ℝ) ^ 4 <
        (Real.log 2 + |Real.log ε| + 1) * (n : ℝ) ^ 5 := by
      have := mul_lt_mul_of_pos_right hlog_ub (by positivity : (0 : ℝ) < (n : ℝ) ^ 4)
      linarith [show (Real.log 2 + |Real.log ε| + 1) * (n : ℝ) * (n : ℝ) ^ 4 =
        (Real.log 2 + |Real.log ε| + 1) * (n : ℝ) ^ 5 by ring]
    have hm_gt : ((n : ℝ) * Real.log 2 - Real.log ε) * (n : ℝ) ^ 4 / α < (m : ℝ) :=
      ((div_lt_div_of_pos_right hnum hα_pos).trans_eq (by dsimp [C]; ring)).trans_le
        (Nat.le_ceil _)
    have hdiv4 := div_lt_div_of_pos_right ((div_lt_iff₀ hα_pos).mp hm_gt)
      (by positivity : (0 : ℝ) < (n : ℝ) ^ 4)
    rw [mul_div_cancel_right₀ _ (by positivity), mul_div_assoc, ← hγ_eq] at hdiv4
    exact hb.trans_lt (hprod_le.trans_lt
      ((Real.exp_lt_exp.mpr (show (n : ℝ) * Real.log 2 - (m : ℝ) * γ < Real.log ε by
        linarith)).trans_eq (Real.exp_log hε)))
  have hmix_le : mixingTime ε (gibbsKernel cStar n) (gibbsStationary cStar n) ≤ 2 * m := by
    rw [mixingTime_def]; exact Finset.sup'_le _ _ fun x _ ↦ Nat.sInf_le (htv_lt x)
  have hm_ub : (m : ℝ) ≤ (C + 1) * (n : ℝ) ^ 5 := by
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ C * (n : ℝ) ^ 5)).le,
      (one_le_pow₀ hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 5)]
  have hcast : (mixingTime ε (gibbsKernel cStar n) (gibbsStationary cStar n) : ℝ) ≤
      (2 : ℝ) * (m : ℝ) := by exact_mod_cast hmix_le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by positivity)]; linarith

/-- Critical threshold mixing-time upper bound: `τ(K_{c_⋆, n}) = O(n^5)` as `n → ∞` (`Theorem
2`). -/
theorem tau_critical_upper :
    (fun n : ℕ ↦ (tau (gibbsKernel cStar n) (gibbsStationary cStar n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 5) := by
  simp_rw [tau_def]; exact mixingTime_cStar_isBigO (by norm_num : (0 : ℝ) < 1 / 4)

end Papers.arxiv_2410_08423
