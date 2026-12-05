module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators with $L$-mixing Time-series Data",
   arXiv:2410.02951, https://arxiv.org/abs/2410.02951v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02951.Defs
public import Papers.arxiv_2410_02951.LMixingCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# $L$-Mixing Integral and Discrete-Sum Moment Inequalities

Proves the continuous-time stochastic integral $L^{2m}$ bound (`lem:integral`) and the
discrete-time weighted-sum $L^{2q}$ corollary (`cor:sum`) for $L$-mixing processes taking values in
finite-dimensional inner product spaces, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_02951.lem_integral_sharp`,
  `Papers.arxiv_2410_02951.lem_integral`:
  continuous-time $L^{2m}$ integral bound for `∫ t in 0..T, f t • u t ω`.
- `Papers.arxiv_2410_02951.cor_sum_sharp`, `Papers.arxiv_2410_02951.cor_sum`:
  discrete-time $L^{2q}$ weighted sum inequalities via `floorEmbed`.
- `Papers.arxiv_2410_02951.cor_sum_sharp_real_toComplexVec`,
  `Papers.arxiv_2410_02951.cor_sum_real_toComplexVec`:
  complexified discrete-time weighted sum bounds for real Euclidean $L$-mixing processes.

## Source correspondence

Corresponds to Section 4.1 and Section 4.2 of
`main.tex` (`arXiv:2410.02951v2`).

## Formalization notes

Both the sharp constant versions (`lem_integral_sharp`, `cor_sum_sharp`) and the paper's constant
versions (`lem_integral`, `cor_sum`) are proved unconditionally.
-/

public section

namespace Papers.arxiv_2410_02951

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace

section IntegralProofHelpers

private lemma lpNorm_rpow_eq_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {g : Ω → E} {p : ℝ} (hp : 0 < p)
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ ‖g ω‖ ^ p) μ ∧ lpNorm μ p g ^ p = ∫ ω, ‖g ω‖ ^ p ∂μ := by
  have hint : Integrable (fun ω ↦ ‖g ω‖ ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp.le] using
      hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  refine ⟨hint, ?_⟩
  have h_enn : ENNReal.ofReal (lpNorm μ p g ^ p) = ENNReal.ofReal (∫ ω, ‖g ω‖ ^ p ∂μ) := by
    rw [lpNorm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne, eLpNorm_eq_eLpNorm'
        (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      eLpNorm', one_div, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
    conv_rhs =>
      arg 1; rw [show (fun ω ↦ ‖g ω‖ ^ p) = fun ω ↦ ‖‖g ω‖ ^ p‖ from funext fun ω ↦
        (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm]
    rw [ofReal_integral_norm_eq_lintegral_eNorm hint]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]
  have hto := congrArg ENNReal.toReal h_enn
  rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (lpNorm_nonneg μ p g) _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hto

private lemma aestronglyMeasurable_uncurry_integral {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) {f : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T)) :
    AEStronglyMeasurable (fun p : ℝ × Ω ↦ ∫ s in (0 : ℝ)..p.1, f s • u s p.2)
      ((volume.restrict (Set.Icc 0 T)).prod μ) := by
  let x : ℝ → Ω → E := fun t ω ↦ ∫ s in (0 : ℝ)..t, f s • u s ω
  let step : ℕ → ℝ := fun N ↦ T / (N + 1 : ℝ)
  let approx : ℕ → ℝ × Ω → E := fun N p ↦ ∑ k ∈ Finset.range (N + 2),
    (Set.Ico (k * step N) ((k + 1) * step N) ×ˢ Set.univ).indicator
      (fun q : ℝ × Ω ↦ x (min T (k * step N)) q.2) p
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := approx) (fun N ↦ ?_) ?_
  · refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    have hk_le : 0 ≤ min T (k * step N) := le_min hT.le (by positivity)
    have hmem := integral_smul_memLp hu le_rfl hf_meas hf_sq hk_le (min_le_left _ _)
    exact (hmem.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).indicator (measurableSet_Ico.prod MeasurableSet.univ)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae (integrableOn_integral_smul_slice hu hf_meas hf_sq)]
      with p hp hslice
    have hii : IntervalIntegrable (fun s ↦ f s • u s p.2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (hslice.mono_set Set.Ioc_subset_Icc_self)
    have hcont : ContinuousOn (fun t ↦ x t p.2) (Set.Icc 0 T) := by
      simpa [Set.uIcc_of_le hT.le] using
        intervalIntegral.continuousOn_primitive_interval' hii Set.left_mem_uIcc
    have heval : ∀ N : ℕ, approx N p = x (⌊p.1 / step N⌋₊ * step N) p.2 := fun N ↦ by
      have hspos : 0 < step N := by positivity
      let k₀ : ℕ := ⌊p.1 / step N⌋₊
      have hk0_le := (le_div_iff₀ hspos).mp (Nat.floor_le (div_nonneg hp.1 hspos.le))
      have hp_lt := (div_lt_iff₀ hspos).mp (Nat.lt_floor_add_one (p.1 / step N))
      have hk0_lt : k₀ < N + 2 := by
        have hdiv : p.1 / step N ≤ (N + 1 : ℕ) :=
          (div_le_div_of_nonneg_right hp.2 hspos.le).trans_eq (by
            simp only [step, Nat.cast_add, Nat.cast_one]; field_simp [hT.ne'])
        exact Nat.lt_succ_of_le (Nat.floor_le_of_le (by exact_mod_cast hdiv))
      simp only [approx]; rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_Ico.mpr ⟨hk0_le, hp_lt⟩)
            (Set.mem_univ _)), min_eq_right (hk0_le.trans hp.2)]
      · intro j _ hjk; refine Set.indicator_of_notMem ?_ _
        rintro ⟨⟨hj1, hj2⟩, _⟩; exact hjk ((Nat.floor_eq_iff (div_nonneg hp.1 hspos.le)).mpr
          ⟨(le_div_iff₀ hspos).mpr hj1, (div_lt_iff₀ hspos).mpr hj2⟩).symm
      · intro hnot; exact absurd (Finset.mem_range.mpr hk0_lt) hnot
    have hpt_tend : Tendsto (fun N ↦ (⌊p.1 / step N⌋₊ : ℝ) * step N) atTop
        (nhdsWithin p.1 (Set.Icc 0 T)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun N ↦ ?_)
      · rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (g := step) (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
          (((tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)).congr
            fun N ↦ by simp [step])
        have hspos : 0 < step N := by positivity
        have hk0_le := (le_div_iff₀ hspos).mp (Nat.floor_le (div_nonneg hp.1 hspos.le))
        have hp_lt := (div_lt_iff₀ hspos).mp (Nat.lt_floor_add_one (p.1 / step N))
        rw [norm_sub_rev, Real.norm_of_nonneg (sub_nonneg.mpr hk0_le)]; linarith
      · have hspos : 0 < step N := by positivity
        exact Set.mem_Icc.mpr ⟨by positivity, ((le_div_iff₀ hspos).mp
          (Nat.floor_le (div_nonneg hp.1 hspos.le))).trans hp.2⟩
    exact (hcont.continuousWithinAt hp |>.tendsto.comp hpt_tend).congr fun N ↦ (heval N).symm

private lemma inner_phiVecPowDeriv_bound {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) (hzero : IsZeroMeanCont μ u) {f : ℝ → ℂ} {T m : ℝ}
    (hm : 1 ≤ m) (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    let x : Ω → E := fun ω ↦ ∫ r in (0 : ℝ)..s, f r • u r ω
    let z : Ω → E := fun ω ↦ phiVecPowDeriv (𝕜 := ℂ) m (x ω) (f s • u s ω)
    MemLp z (ENNReal.ofReal (2 * m / (2 * m - 1))) μ ∧
      lpNorm μ (2 * m / (2 * m - 1)) z ≤
        (2 * m - 1) * ‖f s‖ * contMomentBound μ u (2 * m) * lpNorm μ (2 * m) x ^ (2 * m - 2) ∧
      ‖∫ ω, ⟪z ω, f t • u t ω⟫_ℂ ∂μ‖ ≤
        (2 * m - 1) * contMomentBound μ u (2 * m) *
          (contMixingCoeff μ ℱplus u (2 * m) (t - s) * ‖f t‖ * ‖f s‖) *
          lpNorm μ (2 * m) x ^ (2 * m - 2) := by
  intro x z
  have hsT : s ≤ T := hst.trans htT
  have hx_mem := integral_smul_memLp hu hm hf_meas hf_sq hs hsT
  have hu_s : MemLp (u s) (ENNReal.ofReal (2 * m)) μ :=
    memLp_of_isContLMixing hu (by linarith) hs
  let z' : Ω → E := fun ω ↦ phiVecPowDeriv (𝕜 := ℂ) m (μ[x | ℱ s] ω) (f s • u s ω)
  have hzz' : z =ᵐ[μ] z' := by
    filter_upwards [integral_smul_ae_eq_condExp hu hf_meas hf_sq hs hsT] with ω hω
    simp only [z, z', x, hω]
  have hz'_sm : StronglyMeasurable[ℱ s] z' :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_stronglyMeasurable
      (((continuous_phiVecPowDeriv (𝕜 := ℂ) (E := E) hm).comp_stronglyMeasurable
        stronglyMeasurable_condExp).prodMk ((hu.adapted s hs).const_smul (f s)))
  have hz_aem : AEStronglyMeasurable z μ :=
    (hz'_sm.mono (hu.pastFuture.le_past s hs)).aestronglyMeasurable.congr hzz'.symm
  let p : ℝ := 2 * m; let q : ℝ := 2 * m / (2 * m - 1)
  have hp1 : 1 ≤ p := by dsimp [p]; linarith
  have hp0 : 0 < p := by linarith
  have hq1 : 1 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by linarith)]; linarith
  have hpq : p⁻¹ + q⁻¹ = 1 := by
    dsimp [p, q]; field_simp [(by linarith : 2 * m - 1 ≠ 0), hp0.ne']; ring
  have hz_mem_and_le : MemLp z (ENNReal.ofReal q) μ ∧
      lpNorm μ q z ≤ (2 * m - 1) * ‖f s‖ * contMomentBound μ u p * lpNorm μ p x ^ (2 * m - 2) := by
    rcases eq_or_lt_of_le hm with rfl | hm1
    · have hp2 : p = 2 := by dsimp [p]; norm_num
      have hq2 : q = 2 := by dsimp [q]; norm_num
      have hz_eq : z = fun ω ↦ f s • u s ω := by ext ω; simp [z, phiVecPowDeriv_one]
      have hu_s2 : MemLp (u s) (ENNReal.ofReal 2) μ := by simpa [hp2] using hu_s
      refine ⟨by rw [hz_eq, hq2]; exact hu_s2.const_smul (f s), ?_⟩
      rw [hz_eq, hq2, hp2]
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hu_s2.eLpNorm_lt_top.ne)
        (eLpNorm_const_smul_le (c := f s))
      rw [ENNReal.toReal_mul, ← eNorm_norm (f s), Real.eNorm_eq_ofReal (norm_nonneg (f s)),
        ENNReal.toReal_ofReal (norm_nonneg (f s)), ← lpNorm_def, ← lpNorm_def] at hto
      rw [show (2 * (1 : ℝ) - 1) = 1 by norm_num, show (2 * (1 : ℝ) - 2) = 0 by norm_num,
        Real.rpow_zero, one_mul, mul_one]
      exact hto.trans (mul_le_mul_of_nonneg_left
        (lpNorm_le_contMomentBound hu.mBounded (by norm_num) hs) (norm_nonneg _))
    · let r : ℝ := 2 * m / (2 * m - 2)
      have h2m2 : 0 < 2 * m - 2 := by linarith
      have hr_pos : 0 < r := by positivity
      have _ := (⟨by dsimp [r, p, q]; field_simp [h2m2.ne', hp0.ne',
        (by linarith : 2 * m - 1 ≠ 0)]; ring, hr_pos, hp0⟩ :
        Real.HolderTriple r p q).ennrealOfReal
      let φ₁ : Ω → ℝ := fun ω ↦ ‖x ω‖ ^ (2 * m - 2)
      have hφ₁_norm : eLpNorm φ₁ (ENNReal.ofReal r) μ =
          eLpNorm x (ENNReal.ofReal p) μ ^ (2 * m - 2) := by
        have hφ₁_aem : AEStronglyMeasurable φ₁ μ :=
          (continuous_norm.rpow_const fun _ ↦ Or.inr h2m2.le).comp_aestronglyMeasurable
            hx_mem.aestronglyMeasurable
        rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top hφ₁_aem,
          eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
            hx_mem.aestronglyMeasurable, eLpNorm', eLpNorm', ENNReal.toReal_ofReal hr_pos.le,
          ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, show 1 / p * (2 * m - 2) = 1 / r by
            dsimp [p, r]; field_simp [hp0.ne', h2m2.ne']]
        congr 1; refine lintegral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp [φ₁]
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _), ← eNorm_norm (x ω),
          Real.eNorm_eq_ofReal (norm_nonneg _),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2m2.le, ← ENNReal.rpow_mul,
          mul_comm (2 * m - 2) r, show r * (2 * m - 2) = p by dsimp [p, r]; field_simp [h2m2.ne']]
      let c₀ : ℝ := (2 * m - 1) * ‖f s‖
      have hc₀ : 0 ≤ c₀ := mul_nonneg (by linarith) (norm_nonneg _)
      have hmul_le : eLpNorm (fun ω ↦ φ₁ ω * ‖u s ω‖) (ENNReal.ofReal q) μ ≤
          eLpNorm φ₁ (ENNReal.ofReal r) μ * eLpNorm (u s) (ENNReal.ofReal p) μ := by
        have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := μ) (fun a b : ℝ ↦ a * b) 1
          (continuous_fst.mul continuous_snd) (f := φ₁) (g := fun ω ↦ ‖u s ω‖)
          (p := ENNReal.ofReal r) (q := ENNReal.ofReal p) (r := ENNReal.ofReal q)
          (Filter.Eventually.of_forall fun ω ↦ by simp [norm_mul])
          (ENNReal.ofReal_pos.mpr (by linarith : 0 < q))
        rw [eLpNorm_norm (u s) hu_s.aestronglyMeasurable] at h; simpa using h
      have hz_enn : eLpNorm z (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal c₀ * eLpNorm x (ENNReal.ofReal p) μ ^ (2 * m - 2) *
            eLpNorm (u s) (ENNReal.ofReal p) μ := by
        calc eLpNorm z (ENNReal.ofReal q) μ
            ≤ eLpNorm (fun ω ↦ c₀ * (φ₁ ω * ‖u s ω‖)) (ENNReal.ofReal q) μ := by
              refine eLpNorm_mono_ae hz_aem (Filter.Eventually.of_forall fun ω ↦ ?_)
              rw [Real.norm_of_nonneg (mul_nonneg hc₀ (mul_nonneg
                (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)))]
              calc ‖z ω‖ ≤ ‖phiVecPowDeriv (𝕜 := ℂ) m (x ω)‖ * ‖f s • u s ω‖ :=
                    (phiVecPowDeriv (𝕜 := ℂ) m (x ω)).le_opNorm _
                _ ≤ ((2 * m - 1) * ‖x ω‖ ^ (2 * m - 2)) * (‖f s‖ * ‖u s ω‖) := by
                    rw [norm_smul]; exact mul_le_mul (norm_phiVecPowDeriv_le (𝕜 := ℂ) hm (x ω))
                      le_rfl (by positivity) (mul_nonneg (by linarith)
                        (Real.rpow_nonneg (norm_nonneg _) _))
                _ = c₀ * (φ₁ ω * ‖u s ω‖) := by dsimp [c₀, φ₁]; ring
          _ ≤ ‖c₀‖ₑ * eLpNorm (fun ω ↦ φ₁ ω * ‖u s ω‖) (ENNReal.ofReal q) μ :=
              eLpNorm_const_smul_le (c := c₀)
          _ ≤ ENNReal.ofReal c₀ * (eLpNorm φ₁ (ENNReal.ofReal r) μ *
                eLpNorm (u s) (ENNReal.ofReal p) μ) := by
              rw [Real.eNorm_eq_ofReal hc₀]; exact mul_le_mul_of_nonneg_left hmul_le (by positivity)
          _ = ENNReal.ofReal c₀ * eLpNorm x (ENNReal.ofReal p) μ ^ (2 * m - 2) *
                eLpNorm (u s) (ENNReal.ofReal p) μ := by rw [hφ₁_norm, mul_assoc]
      have hrhs_lt : ENNReal.ofReal c₀ * eLpNorm x (ENNReal.ofReal p) μ ^ (2 * m - 2) *
          eLpNorm (u s) (ENNReal.ofReal p) μ < ⊤ :=
        ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg h2m2.le hx_mem.eLpNorm_lt_top.ne)) hu_s.eLpNorm_lt_top
      refine ⟨(memLp_iff).mpr (hz_enn.trans_lt hrhs_lt), ?_⟩
      have hto := ENNReal.toReal_mono hrhs_lt.ne hz_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀,
        ← ENNReal.toReal_rpow, ← lpNorm_def, ← lpNorm_def, ← lpNorm_def] at hto
      calc lpNorm μ q z ≤ c₀ * lpNorm μ p x ^ (2 * m - 2) * lpNorm μ p (u s) := hto
        _ ≤ c₀ * lpNorm μ p x ^ (2 * m - 2) * contMomentBound μ u p :=
            mul_le_mul_of_nonneg_left (lpNorm_le_contMomentBound hu.mBounded hp1 hs)
              (mul_nonneg hc₀ (Real.rpow_nonneg (lpNorm_nonneg _ _ _) _))
        _ = (2 * m - 1) * ‖f s‖ * contMomentBound μ u p * lpNorm μ p x ^ (2 * m - 2) := by
            dsimp [c₀]; ring
  refine ⟨hz_mem_and_le.1, hz_mem_and_le.2, ?_⟩
  have hmix := lem_innerProd_sharp_ae (𝕜 := ℂ) hu hzero hs hst hzz' hz'_sm hp1 hq1 hpq
    hz_mem_and_le.1
  have hconj : ∫ ω, ⟪z ω, f t • u t ω⟫_ℂ ∂μ = f t * (starRingEnd ℂ) (∫ ω, ⟪u t ω, z ω⟫_ℂ ∂μ) := by
    calc ∫ ω, ⟪z ω, f t • u t ω⟫_ℂ ∂μ
        = ∫ ω, f t * (starRingEnd ℂ) ⟪u t ω, z ω⟫_ℂ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp only; rw [inner_smul_right, inner_conj_symm]
      _ = f t * ∫ ω, (starRingEnd ℂ) ⟪u t ω, z ω⟫_ℂ ∂μ := integral_const_mul _ _
      _ = f t * (starRingEnd ℂ) (∫ ω, ⟪u t ω, z ω⟫_ℂ ∂μ) := by
          congr 1; change ∫ ω, Complex.conjCLE ⟪u t ω, z ω⟫_ℂ ∂μ =
            Complex.conjCLE (∫ ω, ⟪u t ω, z ω⟫_ℂ ∂μ)
          exact Complex.conjCLE.integral_comp_comm (μ := μ) (fun ω ↦ ⟪u t ω, z ω⟫_ℂ)
  rw [hconj, norm_mul, RCLike.norm_conj]
  calc ‖f t‖ * ‖∫ ω, ⟪u t ω, z ω⟫_ℂ ∂μ‖
      ≤ ‖f t‖ * (contMixingCoeff μ ℱplus u p (t - s) * lpNorm μ q z) :=
        mul_le_mul_of_nonneg_left hmix (norm_nonneg _)
    _ ≤ ‖f t‖ * (contMixingCoeff μ ℱplus u p (t - s) *
          ((2 * m - 1) * ‖f s‖ * contMomentBound μ u p * lpNorm μ p x ^ (2 * m - 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_mem_and_le.2
          (contMixingCoeff_nonneg _ _ _ _ _)) (norm_nonneg _)
    _ = (2 * m - 1) * contMomentBound μ u (2 * m) *
          (contMixingCoeff μ ℱplus u (2 * m) (t - s) * ‖f t‖ * ‖f s‖) *
          lpNorm μ (2 * m) x ^ (2 * m - 2) := by ring

private noncomputable def convNorm {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℱplus : ℝ → MeasurableSpace Ω)
    (u : ℝ → Ω → E) (m : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℝ :=
  ‖f t‖ * ∫ s in (0 : ℝ)..t, contMixingCoeff μ ℱplus u (2 * m) (t - s) * ‖f s‖

private lemma convNorm_nonneg {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℱplus : ℝ → MeasurableSpace Ω)
    (u : ℝ → Ω → E) (m : ℝ) (f : ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ convNorm μ ℱplus u m f t :=
  mul_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg ht fun _ _ ↦
    mul_nonneg (contMixingCoeff_nonneg _ _ _ _ _) (norm_nonneg _))

private lemma exists_gammaPos {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) {m : ℝ} (hm : 1 ≤ m) :
    ∃ γ_pos : ℝ → ℝ, StronglyMeasurable γ_pos ∧ (∀ τ, 0 ≤ γ_pos τ) ∧
      contMixingCoeff μ ℱplus u (2 * m) =ᵐ[volume.restrict (Set.Ici 0)] γ_pos ∧
      (∀ᵐ τ ∂volume, 0 ≤ τ → contMixingCoeff μ ℱplus u (2 * m) τ = γ_pos τ) ∧
      (∀ r : ℝ, (fun s ↦ contMixingCoeff μ ℱplus u (2 * m) (r - s))
        =ᵐ[volume.restrict (Set.Ioc 0 r)] fun s ↦ γ_pos (r - s)) ∧
      ∫⁻ τ in Set.Ici 0, ‖γ_pos τ‖ₑ ∂volume =
        ENNReal.ofReal (contMixingSum μ ℱplus u (2 * m)) := by
  let γ := contMixingCoeff μ ℱplus u (2 * m)
  have hγ_int : IntegrableOn γ (Set.Ici 0) := hu.gammaIntegrable (2 * m) (by linarith)
  have hγ_aem : AEStronglyMeasurable γ (volume.restrict (Set.Ici 0)) := hγ_int.aestronglyMeasurable
  let γ_pos : ℝ → ℝ := fun τ ↦ max (hγ_aem.mk γ τ) 0
  have hγ_pos_nn : ∀ τ, 0 ≤ γ_pos τ := fun _ ↦ le_max_right _ _
  have hγ_ae : γ =ᵐ[volume.restrict (Set.Ici 0)] γ_pos := by
    filter_upwards [hγ_aem.ae_eq_mk] with τ hτ
    have hnn : 0 ≤ hγ_aem.mk γ τ := by rw [← hτ]; exact contMixingCoeff_nonneg μ ℱplus u (2 * m) τ
    exact hτ.trans (max_eq_left hnn).symm
  have hγ_all : ∀ᵐ τ ∂volume, 0 ≤ τ → γ τ = γ_pos τ := by
    change ∀ᵐ τ ∂volume, τ ∈ Set.Ici (0 : ℝ) → γ τ = γ_pos τ
    exact (ae_restrict_iff' measurableSet_Ici).mp hγ_ae
  have hγ_sub : ∀ r : ℝ,
      (fun s ↦ γ (r - s)) =ᵐ[volume.restrict (Set.Ioc 0 r)] fun s ↦ γ_pos (r - s) := fun r ↦ by
    have h_sub := (Measure.measurePreserving_sub_left
      (volume : Measure ℝ) r).quasiMeasurePreserving.ae hγ_all
    change ∀ᵐ s ∂volume.restrict (Set.Ioc 0 r), γ (r - s) = γ_pos (r - s)
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h_sub] with s hs hs_ioc; exact hs (sub_nonneg.mpr hs_ioc.2)
  refine ⟨γ_pos, (continuous_id.max continuous_const).comp_stronglyMeasurable
    hγ_aem.stronglyMeasurable_mk, hγ_pos_nn, hγ_ae, hγ_all, hγ_sub, ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hγ_int.congr_fun_ae hγ_ae), contMixingSum_def]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hγ_ae] with τ hτ; rw [Real.norm_of_nonneg (hγ_pos_nn τ), ← hτ]

private lemma integrable_triKernel {T Γ : ℝ} (hT : 0 ≤ T) (hΓ_nn : 0 ≤ Γ)
    {γ_pos : ℝ → ℝ} (hγ_sm : StronglyMeasurable γ_pos) (hγ_nonneg : ∀ τ, 0 ≤ γ_pos τ)
    (hγ_lint_sum : ∫⁻ τ in Set.Ici 0, ‖γ_pos τ‖ₑ ∂volume = ENNReal.ofReal Γ)
    {f : ℝ → ℂ} {f_mk : ℝ → ℂ} (hf_ae : f =ᵐ[volume.restrict (Set.Icc 0 T)] f_mk)
    (hf_sm : StronglyMeasurable f_mk)
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T)) :
    let μT : Measure ℝ := volume.restrict (Set.Icc 0 T)
    let H : ℝ × ℝ → ℝ := fun p ↦
      if p.2 ≤ p.1 then γ_pos (p.1 - p.2) * ‖f_mk p.1‖ * ‖f_mk p.2‖ else 0
    Integrable H (μT.prod μT) ∧
      ∫ p, H p ∂(μT.prod μT) ≤ Γ * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
  intro μT H
  let H₁ : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then γ_pos (p.1 - p.2) * (‖f_mk p.1‖ ^ 2 / 2) else 0
  let H₂ : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then γ_pos (p.1 - p.2) * (‖f_mk p.2‖ ^ 2 / 2) else 0
  have hle_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hγ_sub_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ γ_pos (p.1 - p.2)) :=
    hγ_sm.comp_measurable (measurable_fst.sub measurable_snd)
  have hf1_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ ‖f_mk p.1‖) :=
    (hf_sm.comp_measurable measurable_fst).norm
  have hf2_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ ‖f_mk p.2‖) :=
    (hf_sm.comp_measurable measurable_snd).norm
  have hH_sm : StronglyMeasurable H :=
    ((hγ_sub_sm.mul hf1_sm).mul hf2_sm).ite hle_meas stronglyMeasurable_const
  have hH₁_sm : StronglyMeasurable H₁ :=
    (hγ_sub_sm.mul ((hf1_sm.pow 2).mul_const (2 : ℝ)⁻¹)).ite hle_meas stronglyMeasurable_const
  have hH₂_sm : StronglyMeasurable H₂ :=
    (hγ_sub_sm.mul ((hf2_sm.pow 2).mul_const (2 : ℝ)⁻¹)).ite hle_meas stronglyMeasurable_const
  have hf_mk_sq : Integrable (fun t ↦ ‖f_mk t‖ ^ 2) μT :=
    hf_sq.congr_fun_ae (hf_ae.mono fun t ht ↦ by simp [ht])
  have hf_sq_enorm : ∫⁻ t, ‖‖f_mk t‖ ^ 2 / 2‖ₑ ∂μT =
      ENNReal.ofReal ((∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) / 2) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hf_mk_sq.div_const 2),
      intervalIntegral.integral_of_le hT, setIntegral_congr_set Ioc_ae_eq_Icc,
      show (fun x ↦ ‖‖f_mk x‖ ^ 2 / 2‖) = fun x ↦ ‖f_mk x‖ ^ 2 / 2 from funext fun x ↦
        Real.norm_of_nonneg (div_nonneg (sq_nonneg _) zero_le_two), integral_div]
    congr 1; congr 1; exact integral_congr_ae (hf_ae.mono fun t ht ↦ by simp [ht])
  have h_ic_left : ∀ t ∈ Set.Icc 0 T,
      ∫⁻ s, ‖H₁ (t, s)‖ₑ ∂μT ≤ ENNReal.ofReal Γ * ‖‖f_mk t‖ ^ 2 / 2‖ₑ := fun t ht ↦ by
    have h_ind : (fun s ↦ ‖H₁ (t, s)‖ₑ) =
        (Set.Iic t).indicator (fun s ↦ ‖γ_pos (t - s)‖ₑ * ‖‖f_mk t‖ ^ 2 / 2‖ₑ) := by
      ext s; dsimp [H₁]; simp only [Set.indicator_apply, Set.mem_Iic]; split_ifs
      · rw [eNorm_mul]
      · rw [eNorm_zero]
    have hiff : ∀ s : ℝ, s ∈ Set.Icc 0 t ↔ t - s ∈ Set.Icc 0 t := fun s ↦
      ⟨fun ⟨a, b⟩ ↦ ⟨sub_nonneg.mpr b, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, sub_nonneg.mp a⟩⟩
    rw [h_ind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      show Set.Iic t ∩ Set.Icc 0 T = Set.Icc 0 t by
        ext s; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht.2⟩⟩,
      lintegral_mul_const' _ _ eNorm_ne_top]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    calc ∫⁻ s in Set.Icc 0 t, ‖γ_pos (t - s)‖ₑ ∂volume
        = ∫⁻ s, (Set.Icc 0 t).indicator (fun τ ↦ ‖γ_pos τ‖ₑ) (t - s) ∂volume := by
          rw [← lintegral_indicator measurableSet_Icc]
          congr 1; ext s; by_cases hs : s ∈ Set.Icc 0 t
          · rw [Set.indicator_of_mem hs, Set.indicator_of_mem ((hiff s).mp hs)]
          · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt (hiff s).mpr hs)]
      _ = ∫⁻ τ in Set.Icc 0 t, ‖γ_pos τ‖ₑ ∂volume := by
          rw [lintegral_sub_left_eq_self, lintegral_indicator measurableSet_Icc]
      _ ≤ ENNReal.ofReal Γ := (lintegral_mono_set Set.Icc_subset_Ici_self).trans_eq hγ_lint_sum
  have h_ic_right : ∀ s ∈ Set.Icc 0 T,
      ∫⁻ t, ‖H₂ (t, s)‖ₑ ∂μT ≤ ENNReal.ofReal Γ * ‖‖f_mk s‖ ^ 2 / 2‖ₑ := fun s hs ↦ by
    have h_ind : (fun t ↦ ‖H₂ (t, s)‖ₑ) =
        (Set.Ici s).indicator (fun t ↦ ‖γ_pos (t - s)‖ₑ * ‖‖f_mk s‖ ^ 2 / 2‖ₑ) := by
      ext t; dsimp [H₂]; simp only [Set.indicator_apply, Set.mem_Ici]; split_ifs
      · rw [eNorm_mul]
      · rw [eNorm_zero]
    have hiff : ∀ t : ℝ, t ∈ Set.Icc s T ↔ t - s ∈ Set.Icc 0 (T - s) := fun t ↦
      ⟨fun ⟨a, b⟩ ↦ ⟨sub_nonneg.mpr a, sub_le_sub_right b s⟩,
        fun ⟨a, b⟩ ↦ ⟨le_of_sub_nonneg a, by linarith⟩⟩
    rw [h_ind, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      show Set.Ici s ∩ Set.Icc 0 T = Set.Icc s T by
        ext t; exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hs.1.trans h1, h2⟩⟩,
      lintegral_mul_const' _ _ eNorm_ne_top]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    calc ∫⁻ t in Set.Icc s T, ‖γ_pos (t - s)‖ₑ ∂volume
        = ∫⁻ t, (Set.Icc 0 (T - s)).indicator (fun τ ↦ ‖γ_pos τ‖ₑ) (t - s) ∂volume := by
          rw [← lintegral_indicator measurableSet_Icc]
          congr 1; ext t; by_cases hts : t ∈ Set.Icc s T
          · rw [Set.indicator_of_mem hts, Set.indicator_of_mem ((hiff t).mp hts)]
          · rw [Set.indicator_of_notMem hts, Set.indicator_of_notMem (mt (hiff t).mpr hts)]
      _ = ∫⁻ τ in Set.Icc 0 (T - s), ‖γ_pos τ‖ₑ ∂volume := by
          rw [lintegral_sub_right_eq_self, lintegral_indicator measurableSet_Icc]
      _ ≤ ENNReal.ofReal Γ := (lintegral_mono_set Set.Icc_subset_Ici_self).trans_eq hγ_lint_sum
  have hH_nn : ∀ p, 0 ≤ H p := fun p ↦ by
    dsimp [H]; split_ifs
    · exact mul_nonneg (mul_nonneg (hγ_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    · exact le_rfl
  have hH_le : ∀ p : ℝ × ℝ, ‖H p‖ₑ ≤ ‖H₁ p‖ₑ + ‖H₂ p‖ₑ := fun p ↦ by
    have h1 : 0 ≤ H₁ p := by
      dsimp [H₁]; split_ifs
      · exact mul_nonneg (hγ_nonneg _) (by positivity)
      · exact le_rfl
    have h2 : 0 ≤ H₂ p := by
      dsimp [H₂]; split_ifs
      · exact mul_nonneg (hγ_nonneg _) (by positivity)
      · exact le_rfl
    rw [Real.eNorm_eq_ofReal (hH_nn p), Real.eNorm_eq_ofReal h1, Real.eNorm_eq_ofReal h2,
      ← ENNReal.ofReal_add h1 h2]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [H, H₁, H₂]; split_ifs
    · have hsq : ‖f_mk p.1‖ * ‖f_mk p.2‖ ≤ ‖f_mk p.1‖ ^ 2 / 2 + ‖f_mk p.2‖ ^ 2 / 2 := by
        nlinarith [sq_nonneg (‖f_mk p.1‖ - ‖f_mk p.2‖)]
      calc γ_pos (p.1 - p.2) * ‖f_mk p.1‖ * ‖f_mk p.2‖
          = γ_pos (p.1 - p.2) * (‖f_mk p.1‖ * ‖f_mk p.2‖) := by ring
        _ ≤ γ_pos (p.1 - p.2) * (‖f_mk p.1‖ ^ 2 / 2 + ‖f_mk p.2‖ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hsq (hγ_nonneg _)
        _ = γ_pos (p.1 - p.2) * (‖f_mk p.1‖ ^ 2 / 2) +
              γ_pos (p.1 - p.2) * (‖f_mk p.2‖ ^ 2 / 2) := by ring
    · norm_num
  have hfsq_int : 0 ≤ ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hH_lint : ∫⁻ p, ‖H p‖ₑ ∂(μT.prod μT) ≤
      ENNReal.ofReal (Γ * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
    have hf2_aem : AEMeasurable (fun t ↦ ‖‖f_mk t‖ ^ 2 / 2‖ₑ) μT :=
      ((hf_sm.norm.pow 2).mul_const (2 : ℝ)⁻¹).eNorm.aemeasurable
    have h1_lint : ∫⁻ p, ‖H₁ p‖ₑ ∂(μT.prod μT) ≤
        ENNReal.ofReal (Γ * ((∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) / 2)) := by
      rw [lintegral_prod _ hH₁_sm.eNorm.aemeasurable]
      exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono h_ic_left)).trans_eq (by
        rw [lintegral_const_mul'' _ hf2_aem, hf_sq_enorm, ← ENNReal.ofReal_mul hΓ_nn])
    have h2_lint : ∫⁻ p, ‖H₂ p‖ₑ ∂(μT.prod μT) ≤
        ENNReal.ofReal (Γ * ((∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) / 2)) := by
      rw [lintegral_prod_symm _ hH₂_sm.eNorm.aemeasurable]
      exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono h_ic_right)).trans_eq (by
        rw [lintegral_const_mul'' _ hf2_aem, hf_sq_enorm, ← ENNReal.ofReal_mul hΓ_nn])
    calc ∫⁻ p, ‖H p‖ₑ ∂(μT.prod μT)
        ≤ ∫⁻ p, (‖H₁ p‖ₑ + ‖H₂ p‖ₑ) ∂(μT.prod μT) := lintegral_mono hH_le
      _ = ∫⁻ p, ‖H₁ p‖ₑ ∂(μT.prod μT) + ∫⁻ p, ‖H₂ p‖ₑ ∂(μT.prod μT) :=
          lintegral_add_left' hH₁_sm.eNorm.aemeasurable _
      _ ≤ ENNReal.ofReal (Γ * ((∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) / 2)) +
            ENNReal.ofReal (Γ * ((∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) / 2)) := add_le_add h1_lint h2_lint
      _ = ENNReal.ofReal (Γ * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hΓ_nn (div_nonneg hfsq_int zero_le_two))
            (mul_nonneg hΓ_nn (div_nonneg hfsq_int zero_le_two))]; ring_nf
  have hH_int : Integrable H (μT.prod μT) :=
    ⟨hH_sm.aestronglyMeasurable, hH_lint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hH_int, ?_⟩
  have h_enn_eq : ENNReal.ofReal (∫ p, H p ∂(μT.prod μT)) = ∫⁻ p, ‖H p‖ₑ ∂(μT.prod μT) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hH_int]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
      (Real.norm_of_nonneg (hH_nn p)).symm)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h_enn_eq.trans_le hH_lint)
  rwa [ENNReal.toReal_ofReal (integral_nonneg hH_nn),
    ENNReal.toReal_ofReal (mul_nonneg hΓ_nn hfsq_int)] at hto

private lemma integrableOn_convNorm {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) {f : ℝ → ℂ} {T m : ℝ} (hm : 1 ≤ m) (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T)) :
    IntegrableOn (convNorm μ ℱplus u m f) (Set.Icc 0 T) ∧
      ∫ t in (0 : ℝ)..T, convNorm μ ℱplus u m f t ≤
        contMixingSum μ ℱplus u (2 * m) * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
  obtain ⟨γ_pos, hγ_sm, hγ_nn, _, _, hγ_sub_ae, hγ_lint_sum⟩ := exists_gammaPos hu hm
  let μT : Measure ℝ := volume.restrict (Set.Icc 0 T)
  let H : ℝ × ℝ → ℝ := fun p ↦
    if p.2 ≤ p.1 then γ_pos (p.1 - p.2) * ‖hf_meas.mk f p.1‖ * ‖hf_meas.mk f p.2‖ else 0
  obtain ⟨hH_int, h_real_le⟩ := integrable_triKernel hT (contMixingSum_nonneg _ _ _ _)
    hγ_sm hγ_nn hγ_lint_sum hf_meas.ae_eq_mk hf_meas.stronglyMeasurable_mk hf_sq
  have hH_ae_eq : (fun t ↦ ∫ s, H (t, s) ∂μT) =ᵐ[μT] convNorm μ ℱplus u m f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_meas.ae_eq_mk] with t ht hft
    have h_ind : (fun s ↦ H (t, s)) =
        (Set.Iic t).indicator (fun s ↦ γ_pos (t - s) * ‖hf_meas.mk f t‖ * ‖hf_meas.mk f s‖) := by
      ext s; simp [H, Set.indicator_apply]
    rw [h_ind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      show Set.Iic t ∩ Set.Icc 0 T = Set.Icc 0 t by
        ext s; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht.2⟩⟩,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm]
    have hf_ioc : f =ᵐ[volume.restrict (Set.Ioc 0 t)] hf_meas.mk f :=
      hf_meas.ae_eq_mk.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)) le_rfl))
    have h_sub_eq : ∫ s in Set.Ioc 0 t, γ_pos (t - s) * ‖hf_meas.mk f t‖ * ‖hf_meas.mk f s‖ =
        ‖f t‖ * ∫ s in Set.Ioc 0 t, contMixingCoeff μ ℱplus u (2 * m) (t - s) * ‖f s‖ := by
      rw [← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hγ_sub_ae t, hf_ioc] with s hγs hfs; rw [hγs, hfs, hft]; ring
    rw [h_sub_eq, convNorm, intervalIntegral.integral_of_le ht.1]
  refine ⟨hH_int.integral_prod_left.congr hH_ae_eq, ?_⟩
  calc ∫ t in (0 : ℝ)..T, convNorm μ ℱplus u m f t
      = ∫ t in Set.Icc 0 T, convNorm μ ℱplus u m f t := by
        rw [intervalIntegral.integral_of_le hT, setIntegral_congr_set Ioc_ae_eq_Icc]
    _ = ∫ t, ∫ s, H (t, s) ∂μT ∂μT := (integral_congr_ae hH_ae_eq).symm
    _ = ∫ p, H p ∂(μT.prod μT) := (integral_prod H hH_int).symm
    _ ≤ contMixingSum μ ℱplus u (2 * m) * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := h_real_le

private lemma eLpNorm_integral_smul_real_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) {f : ℝ → ℂ} {m T : ℝ} (hm : 1 ≤ m)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T)) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ t ∈ Set.Icc 0 T,
      lpNorm μ (2 * m) (fun ω ↦ ∫ s in (0 : ℝ)..t, f s • u s ω) ≤ B₀ := by
  let B : ℝ≥0∞ := eLpNorm f 2 (volume.restrict (Set.Icc 0 T)) *
    (ENNReal.ofReal T) ^ (1 / (2 : ℝ) - 1 / (2 * m)) *
    (ENNReal.ofReal T) ^ (1 / (2 * m)) * contMomentBoundENN μ u (2 * m)
  have hB_lt : B < ⊤ := by
    have hf_2 : eLpNorm f 2 (volume.restrict (Set.Icc 0 T)) < ⊤ := by
      rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf_meas, eLpNorm',
        ENNReal.toReal_ofNat]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
      calc ∫⁻ s in Set.Icc 0 T, ‖f s‖ₑ ^ (2 : ℝ)
          = ∫⁻ s in Set.Icc 0 T, ‖‖f s‖ ^ 2‖ₑ :=
            setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
              rw [← eNorm_norm (f s), Real.eNorm_eq_ofReal (norm_nonneg _), ENNReal.rpow_two,
                ← ENNReal.ofReal_pow (norm_nonneg _), ← Real.eNorm_eq_ofReal (sq_nonneg _)]
        _ < ⊤ := hf_sq.hasFiniteIntegral
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hf_2
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_two
        (by linarith))) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
      (isContMBounded_iff.mp hu.mBounded (2 * m) (by linarith))
  refine ⟨B.toReal, ENNReal.toReal_nonneg, fun t ht ↦ ?_⟩
  rw [lpNorm_def]
  exact ENNReal.toReal_mono hB_lt.ne (eLpNorm_integral_smul_le hu hm hf_meas hf_sq ht.1 ht.2)

private lemma bihari_rpow_bound {T m A : ℝ} (hT : 0 ≤ T) (hm : 1 ≤ m) (hA : 0 ≤ A)
    {ψ c : ℝ → ℝ} (hψ_nn : ∀ r ∈ Set.Icc 0 T, 0 ≤ ψ r)
    (hc_nn : ∀ r ∈ Set.Icc 0 T, 0 ≤ c r)
    (hv_int : IntegrableOn (fun r ↦ ψ r ^ (2 * m - 2) * c r) (Set.Icc 0 T))
    (hc_int : IntegrableOn c (Set.Icc 0 T))
    (hineq : ∀ t ∈ Set.Icc 0 T,
      ψ t ^ (2 * m) ≤ 2 * m * A * ∫ r in (0 : ℝ)..t, ψ r ^ (2 * m - 2) * c r) :
    ψ T ^ 2 ≤ 2 * A * ∫ r in (0 : ℝ)..T, c r := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hc_int_nn : 0 ≤ ∫ r in (0 : ℝ)..T, c r :=
    intervalIntegral.integral_nonneg hT fun r hr ↦ hc_nn r ⟨hr.1, hr.2⟩
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have hT0 : ψ T ^ (2 * m) ≤ 0 := by simpa using hineq T ⟨hT, le_rfl⟩
    have hψT0 := le_antisymm hT0 (Real.rpow_nonneg (hψ_nn T ⟨hT, le_rfl⟩) _)
    have hzero : ψ T = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hψ_nn T ⟨hT, le_rfl⟩) (Ne.symm hne)) _).ne'
        hψT0
    rw [hzero]; simp
  · let v : ℝ → ℝ := fun r ↦ ψ r ^ (2 * m - 2) * c r
    let w : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, v r
    have hw_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ w t := fun t ht ↦
      intervalIntegral.integral_nonneg ht.1 fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (hψ_nn r ⟨hr.1, hr.2.trans ht.2⟩) _)
          (hc_nn r ⟨hr.1, hr.2.trans ht.2⟩)
    have hc_ii : IntervalIntegrable c volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hc_int.mono_set Set.Ioc_subset_Icc_self)
    have h_eps : ∀ ε : ℝ, 0 < ε →
        (ε + w T) ^ (1 / m) - ε ^ (1 / m) ≤
          (1 / m) * (2 * m * A) ^ ((m - 1) / m) * ∫ r in (0 : ℝ)..T, c r := by
      intro ε hε
      let Φ : ℝ → ℝ := fun u ↦
        if 0 ≤ u then (ε + u) ^ (1 / m) else ε ^ (1 / m) + (1 / m) * ε ^ (1 / m - 1) * u
      let Φ' : ℝ → ℝ := fun u ↦ (1 / m) * (ε + max u 0) ^ (1 / m - 1)
      have hΦ'_cont : Continuous Φ' :=
        continuous_const.mul ((continuous_const.add (continuous_id.max continuous_const)).rpow_const
          fun u ↦ Or.inl (by dsimp; linarith [le_max_right u 0]))
      have hΦ_deriv : ∀ u : ℝ, HasDerivAt Φ (Φ' u) u := fun u ↦ by
        rcases lt_trichotomy u 0 with hu_lt | rfl | hu_gt
        · have hev : Φ =ᶠ[nhds u] fun t ↦ ε ^ (1 / m) + (1 / m) * ε ^ (1 / m - 1) * t :=
            Filter.Eventually.mono (Iio_mem_nhds hu_lt) fun t ht ↦ by simp [Φ, not_le.mpr ht]
          simpa [Φ', max_eq_right hu_lt.le] using
            ((hasDerivAt_const u _).add ((hasDerivAt_id u).const_mul _)).congr_of_eventuallyEq hev
        · have hd_rpow : HasDerivAt (fun t : ℝ ↦ (ε + t) ^ (1 / m)) (Φ' 0) 0 := by
            simpa [Φ'] using (((hasDerivAt_id (0 : ℝ)).const_add ε).rpow_const
              (Or.inl (by linarith : ε + 0 ≠ 0)))
          have h_ici : HasDerivWithinAt Φ (Φ' 0) (Set.Ici 0) 0 :=
            hd_rpow.hasDerivWithinAt.congr (fun t ht ↦ by simp [Φ, show 0 ≤ t from ht])
              (by simp [Φ])
          have hd_lin : HasDerivAt (fun t : ℝ ↦ ε ^ (1 / m) + (1 / m) * ε ^ (1 / m - 1) * t)
              (0 + (1 / m) * ε ^ (1 / m - 1) * 1) 0 :=
            (hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).const_mul _)
          have h_iic : HasDerivWithinAt Φ (Φ' 0) (Set.Iic 0) 0 :=
            (hd_lin.hasDerivWithinAt.congr (fun t ht ↦ by
              rcases eq_or_lt_of_le (ht : t ≤ 0) with rfl | ht0
              · simp [Φ]
              · simp [Φ, not_le.mpr ht0]) (by simp [Φ])).congr_deriv (by simp [Φ'])
          rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
          exact h_iic.union h_ici
        · have hev : Φ =ᶠ[nhds u] fun t ↦ (ε + t) ^ (1 / m) :=
            Filter.Eventually.mono (Ioi_mem_nhds hu_gt) fun t ht ↦ by simp [Φ, ht.le]
          simpa [Φ', max_eq_left hu_gt.le] using
            (((hasDerivAt_id u).const_add ε).rpow_const
              (Or.inl (by linarith : ε + u ≠ 0))).congr_of_eventuallyEq hev
      let DΦ : ℝ → ℝ →L[ℝ] ℝ := fun u ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Φ' u)
      have hDΦ_cont : Continuous DΦ :=
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp hΦ'_cont
      have hftc := integral_comp_sub_eq_of_integrableOn hT hv_int (fun u ↦ (hΦ_deriv u).hasFDerivAt)
        hDΦ_cont le_rfl hT le_rfl
      have hw0 : w 0 = 0 := intervalIntegral.integral_same
      have hsub_eq : Φ (w T) - Φ (w 0) = (ε + w T) ^ (1 / m) - ε ^ (1 / m) := by
        simp [Φ, hw0, hw_nn T ⟨hT, le_rfl⟩]
      have h_rhs_eq :
          (∫ r in (0 : ℝ)..T, DΦ (w r) (v r)) = ∫ r in (0 : ℝ)..T, Φ' (w r) * v r :=
        intervalIntegral.integral_congr fun r _ ↦ by simp [DΦ, smul_eq_mul, mul_comm]
      change Φ (w T) - Φ (w 0) = ∫ r in (0 : ℝ)..T, DΦ (w r) (v r) at hftc
      rw [hsub_eq, h_rhs_eq] at hftc
      have hii_lhs : IntervalIntegrable (fun r ↦ Φ' (w r) * v r) volume 0 T := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ?_
        refine ((integrableOn_comp_fderiv hT hv_int hDΦ_cont).mono_set
          Set.Ioc_subset_Icc_self).congr_fun (fun r _ ↦ ?_) measurableSet_Ioc
        dsimp [DΦ, v, w]; simp only [one_apply_eq_self]; ring
      have hpt : ∀ r ∈ Set.Icc 0 T,
          Φ' (w r) * v r ≤ (1 / m) * (2 * m * A) ^ ((m - 1) / m) * c r := fun r hr ↦ by
        have hwr_nn : 0 ≤ w r := hw_nn r hr
        have h_pow_le : ψ r ^ (2 * m - 2) ≤
            (2 * m * A) ^ ((m - 1) / m) * (ε + w r) ^ ((m - 1) / m) := by
          have h_base := (hineq r hr).trans (mul_le_mul_of_nonneg_left
            (by linarith : w r ≤ ε + w r) (by positivity))
          have h_eq1 : (ψ r ^ (2 * m)) ^ ((m - 1) / m) = ψ r ^ (2 * m - 2) := by
            rw [← Real.rpow_mul (hψ_nn r hr), show 2 * m * ((m - 1) / m) = 2 * m - 2 by
              field_simp [hm0.ne']]
          calc ψ r ^ (2 * m - 2) = (ψ r ^ (2 * m)) ^ ((m - 1) / m) := h_eq1.symm
            _ ≤ (2 * m * A * (ε + w r)) ^ ((m - 1) / m) :=
                Real.rpow_le_rpow (Real.rpow_nonneg (hψ_nn r hr) _) h_base
                  (div_nonneg (by linarith) hm0.le)
            _ = (2 * m * A) ^ ((m - 1) / m) * (ε + w r) ^ ((m - 1) / m) :=
                Real.mul_rpow (by positivity) (by linarith)
        have h_cancel : (ε + w r) ^ (1 / m - 1) * (ε + w r) ^ ((m - 1) / m) = 1 := by
          rw [← Real.rpow_add (by linarith : 0 < ε + w r),
            show (1 / m - 1) + (m - 1) / m = 0 by field_simp [hm0.ne']; ring, Real.rpow_zero]
        rw [show Φ' (w r) = (1 / m) * (ε + w r) ^ (1 / m - 1) by simp [Φ', max_eq_left hwr_nn]]
        have h_pre : 0 ≤ (1 / m) * c r * (ε + w r) ^ (1 / m - 1) :=
          mul_nonneg (mul_nonneg (by positivity) (hc_nn r hr))
            (Real.rpow_nonneg (by linarith : 0 ≤ ε + w r) _)
        calc (1 / m) * (ε + w r) ^ (1 / m - 1) * v r
            = (1 / m) * c r * (ε + w r) ^ (1 / m - 1) * ψ r ^ (2 * m - 2) := by dsimp [v]; ring
          _ ≤ (1 / m) * c r * (ε + w r) ^ (1 / m - 1) *
                ((2 * m * A) ^ ((m - 1) / m) * (ε + w r) ^ ((m - 1) / m)) :=
              mul_le_mul_of_nonneg_left h_pow_le h_pre
          _ = (1 / m) * (2 * m * A) ^ ((m - 1) / m) * c r *
                ((ε + w r) ^ (1 / m - 1) * (ε + w r) ^ ((m - 1) / m)) := by ring
          _ = (1 / m) * (2 * m * A) ^ ((m - 1) / m) * c r := by rw [h_cancel, mul_one]
      rw [hftc]
      exact (intervalIntegral.integral_mono_on hT hii_lhs (hc_ii.const_mul _) hpt).trans_eq
        (intervalIntegral.integral_const_mul _ _)
    have h_tend : Tendsto (fun ε : ℝ ↦ (ε + w T) ^ (1 / m) - ε ^ (1 / m))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (w T ^ (1 / m))) := by
      have him_nn : (0 : ℝ) ≤ 1 / m := by positivity
      have h1 : Tendsto (fun ε : ℝ ↦ (ε + w T) ^ (1 / m))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 + w T) ^ (1 / m))) :=
        ((continuous_id.add continuous_const).continuousWithinAt.tendsto).rpow_const (Or.inr him_nn)
      have h2 : Tendsto (fun ε : ℝ ↦ ε ^ (1 / m))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ (1 / m))) :=
        (continuous_id.continuousWithinAt.tendsto).rpow_const (Or.inr him_nn)
      rw [zero_add] at h1; rw [Real.zero_rpow (by positivity)] at h2
      simpa using h1.sub h2
    have hwT_rpow : w T ^ (1 / m) ≤
        (1 / m) * (2 * m * A) ^ ((m - 1) / m) * ∫ r in (0 : ℝ)..T, c r :=
      le_of_tendsto h_tend (eventually_nhdsWithin_iff.mpr
        (Filter.Eventually.of_forall fun ε hε ↦ h_eps ε hε))
    have hwT_le : w T ≤ ((1 / m) * (2 * m * A) ^ ((m - 1) / m) * ∫ r in (0 : ℝ)..T, c r) ^ m := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hw_nn T ⟨hT, le_rfl⟩) _) hwT_rpow hm0.le
      rwa [← Real.rpow_mul (hw_nn T ⟨hT, le_rfl⟩), one_div_mul_cancel hm0.ne',
        Real.rpow_one] at hpow
    have h2mA_pos : 0 < 2 * m * A := by positivity
    have him_nn : (0 : ℝ) ≤ 1 / m := by positivity
    have h2A_nn : (0 : ℝ) ≤ 2 * A := by positivity
    have h_alg : ψ T ^ (2 * m) ≤ (2 * A * ∫ r in (0 : ℝ)..T, c r) ^ m := by
      calc ψ T ^ (2 * m) ≤ (2 * m * A) * w T := hineq T ⟨hT, le_rfl⟩
        _ ≤ (2 * m * A) *
              ((1 / m) * (2 * m * A) ^ ((m - 1) / m) * ∫ r in (0 : ℝ)..T, c r) ^ m :=
            mul_le_mul_of_nonneg_left hwT_le h2mA_pos.le
        _ = ((2 * m * A) ^ (1 : ℝ) * (2 * m * A) ^ (m - 1)) * (1 / m) ^ m *
              (∫ r in (0 : ℝ)..T, c r) ^ m := by
            rw [Real.mul_rpow (by positivity) hc_int_nn,
              Real.mul_rpow him_nn (Real.rpow_nonneg h2mA_pos.le _),
              ← Real.rpow_mul h2mA_pos.le, div_mul_cancel₀ _ hm0.ne', Real.rpow_one]; ring
        _ = (2 * A * ∫ r in (0 : ℝ)..T, c r) ^ m := by
            rw [← Real.rpow_add h2mA_pos, add_sub_cancel, ← Real.mul_rpow h2mA_pos.le him_nn,
              show 2 * m * A * (1 / m) = 2 * A by field_simp [hm0.ne'],
              ← Real.mul_rpow h2A_nn hc_int_nn]
    have hψ2 : (ψ T ^ 2) ^ m = ψ T ^ (2 * m) := by
      rw [← Real.rpow_natCast (ψ T) 2, ← Real.rpow_mul (hψ_nn T ⟨hT, le_rfl⟩), Nat.cast_ofNat]
    rw [← hψ2] at h_alg
    exact (Real.rpow_le_rpow_iff (sq_nonneg _) (mul_nonneg h2A_nn hc_int_nn) hm0).mp h_alg

end IntegralProofHelpers

section IntegralInequalities

/-- Sharp continuous-time $L^{2m}$ integral inequality (`\label{lem:integral}` in
`arXiv:2410.02951v2` with tighter leading factor `Real.sqrt 2`):
`lpNorm μ (2 * m) (fun ω ↦ ∫ t in 0..T, f t • u t ω) ≤
  √2 * √((2m - 1) * M_{2m}(u) * Γ_{2m}(u)) * (∫ 0..T ‖f‖²)^{1/2}`. -/
theorem lem_integral_sharp {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) (hzero : IsZeroMeanCont μ u)
    {f : ℝ → ℂ} {m T : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T))
    (hm : 1 ≤ m) (hT : 0 ≤ T) :
    lpNorm μ (2 * m) (fun ω ↦ ∫ t in (0 : ℝ)..T, f t • u t ω) ≤
      Real.sqrt 2 * Real.sqrt ((2 * m - 1) * contMomentBound μ u (2 * m) *
        contMixingSum μ ℱplus u (2 * m)) *
        Real.sqrt (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
  have h2m_pos : 0 < 2 * m := by linarith
  have h2m1_nn : 0 ≤ 2 * m - 1 := by linarith
  have hM_nn : 0 ≤ contMomentBound μ u (2 * m) := contMomentBound_nonneg _ _ _
  have hΓ_nn : 0 ≤ contMixingSum μ ℱplus u (2 * m) := contMixingSum_nonneg _ _ _ _
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have hlhs : lpNorm μ (2 * m) (fun ω ↦ ∫ t in (0 : ℝ)..0, f t • u t ω) = 0 := by
      simp [lpNorm_def]
    rw [hlhs]; positivity
  · let x : ℝ → Ω → E := fun t ω ↦ ∫ s in (0 : ℝ)..t, f s • u s ω
    let φ : ℝ → ℝ := fun t ↦ lpNorm μ (2 * m) (x t)
    obtain ⟨B₀, hB₀_nn, hB₀⟩ := eLpNorm_integral_smul_real_le hu hm hf_meas hf_sq
    let ψ : ℝ → ℝ := fun r ↦ sSup (φ '' Set.Icc 0 (min T (max 0 r)))
    have hS_ne : ∀ r : ℝ, (φ '' Set.Icc 0 (min T (max 0 r))).Nonempty := fun r ↦
      ⟨φ 0, 0, ⟨le_rfl, le_min hT (le_max_left _ _)⟩, rfl⟩
    have hS_bdd : ∀ r : ℝ, BddAbove (φ '' Set.Icc 0 (min T (max 0 r))) := fun r ↦
      ⟨B₀, fun y ⟨s, hs, hys⟩ ↦ hys ▸ hB₀ s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
    have hψ_nn : ∀ r : ℝ, 0 ≤ ψ r := fun r ↦ (lpNorm_nonneg μ (2 * m) (x 0)).trans
      (le_csSup (hS_bdd r) ⟨0, ⟨le_rfl, le_min hT (le_max_left _ _)⟩, rfl⟩)
    have hψ_le_B₀ : ∀ r : ℝ, ψ r ≤ B₀ := fun r ↦
      csSup_le (hS_ne r) fun y ⟨s, hs, hys⟩ ↦ hys ▸ hB₀ s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    have hψ_mono : Monotone ψ := fun r₁ r₂ hr ↦ csSup_le_csSup (hS_bdd r₂) (hS_ne r₁) <|
      Set.image_mono <| Set.Icc_subset_Icc_right (min_le_min_left T (max_le_max_left 0 hr))
    have hφ_le_ψ : ∀ t ∈ Set.Icc 0 T, φ t ≤ ψ t := fun t ht ↦ by
      refine le_csSup (hS_bdd t) ⟨t, ?_, rfl⟩
      rw [max_eq_right ht.1, min_eq_right ht.2]; exact ⟨ht.1, le_rfl⟩
    obtain ⟨hc_int, hc_le⟩ := integrableOn_convNorm hu hm hT hf_meas hf_sq
    let c : ℝ → ℝ := convNorm μ ℱplus u m f
    let A : ℝ := (2 * m - 1) * contMomentBound μ u (2 * m)
    have hA_nn : 0 ≤ A := mul_nonneg h2m1_nn hM_nn
    have hc_nn : ∀ r ∈ Set.Icc 0 T, 0 ≤ c r := fun r hr ↦ convNorm_nonneg _ _ _ _ _ hr.1
    have hv_int : IntegrableOn (fun r ↦ ψ r ^ (2 * m - 2) * c r) (Set.Icc 0 T) := by
      refine (hc_int.norm.const_mul (B₀ ^ (2 * m - 2))).mono'
        (((hψ_mono.measurable.pow_const _).aestronglyMeasurable).mul hc_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r _
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hψ_nn r) _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hψ_nn r) (hψ_le_B₀ r) (by linarith)) (norm_nonneg _)
    let γ := contMixingCoeff μ ℱplus u (2 * m)
    obtain ⟨γ_pos, hγ_sm, hγ_nonneg, _, hγ_all, hγ_sub_ae, hγ_lint_sum⟩ := exists_gammaPos hu hm
    let f_mk := hf_meas.mk f
    have hf_ae : f =ᵐ[volume.restrict (Set.Icc 0 T)] f_mk := hf_meas.ae_eq_mk
    let μT : Measure ℝ := volume.restrict (Set.Icc 0 T)
    let H : ℝ × ℝ → ℝ := fun p ↦
      if p.2 ≤ p.1 then γ_pos (p.1 - p.2) * ‖f_mk p.1‖ * ‖f_mk p.2‖ else 0
    obtain ⟨hH_int_T, _⟩ := integrable_triKernel hT hΓ_nn hγ_sm hγ_nonneg hγ_lint_sum
      hf_ae hf_meas.stronglyMeasurable_mk hf_sq
    have hφ_bound : ∀ t ∈ Set.Icc 0 T,
        φ t ^ (2 * m) ≤ 2 * m * A * ∫ r in (0 : ℝ)..t, ψ r ^ (2 * m - 2) * c r := by
      intro t ht
      have h_eq_int : φ t ^ (2 * m) = ∫ ω, ‖x t ω‖ ^ (2 * m) ∂μ :=
        (lpNorm_rpow_eq_integral h2m_pos (integral_smul_memLp hu hm hf_meas hf_sq ht.1 ht.2)).2
      let νt : Measure ℝ := volume.restrict (Set.Icc 0 t)
      let Z : ℝ → Ω → E := fun s ω ↦ phiVecPowDeriv (𝕜 := ℂ) m (x s ω) (f s • u s ω)
      let W : ℝ → Ω → E := fun r ω ↦ f r • u r ω
      let K : (ℝ × ℝ) → Ω → ℂ := fun p ω ↦ if p.2 ≤ p.1 then ⟪Z p.2 ω, W p.1 ω⟫_ℂ else 0
      have hνt_le : νt ≤ μT := Measure.restrict_mono (Set.Icc_subset_Icc_right ht.2) le_rfl
      have hW_prod : AEStronglyMeasurable (fun p : ℝ × Ω ↦ W p.1 p.2) (νt.prod μ) :=
        ((hf_meas.mono_measure hνt_le).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).smul (hu.jointMeasurable.mono_measure
            (Measure.prod_mono (Measure.restrict_mono
              ((Set.Icc_subset_Icc_right ht.2).trans Set.Icc_subset_Ici_self) le_rfl) le_rfl))
      have hZ_prod : AEStronglyMeasurable (fun p : ℝ × Ω ↦ Z p.1 p.2) (νt.prod μ) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E)).continuous
          |>.comp_aestronglyMeasurable₂
          ((continuous_phiVecPowDeriv (𝕜 := ℂ) (E := E) hm).comp_aestronglyMeasurable
            ((aestronglyMeasurable_uncurry_integral hu hT_pos hf_meas hf_sq).mono_measure
              (Measure.prod_mono hνt_le le_rfl))) hW_prod
      have hK_aem : AEStronglyMeasurable (fun q : (ℝ × ℝ) × Ω ↦ K q.1 q.2)
          ((νt.prod νt).prod μ) := by
        have h1 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × Ω ↦ Z q.1.2 q.2)
            ((νt.prod νt).prod μ) := hZ_prod.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.prodMap (MeasureTheory.QuasiMeasurePreserving.id μ))
        have h2 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × Ω ↦ W q.1.1 q.2)
            ((νt.prod νt).prod μ) := hW_prod.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.prodMap (MeasureTheory.QuasiMeasurePreserving.id μ))
        have hset : MeasurableSet {q : (ℝ × ℝ) × Ω | q.1.2 ≤ q.1.1} :=
          measurableSet_le (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst)
        exact ((continuous_inner.comp_aestronglyMeasurable₂ h1 h2).indicator hset).congr
          (Filter.Eventually.of_forall fun q ↦ by dsimp [K]; simp [Set.indicator_apply])
      let p0 : ℝ := 2 * m; let q0 : ℝ := 2 * m / (2 * m - 1)
      have hp0_1 : 1 ≤ p0 := by dsimp [p0]; linarith
      have hq0_1 : 1 ≤ q0 := by dsimp [q0]; rw [le_div_iff₀ (by linarith)]; linarith
      have hpq0 : p0⁻¹ + q0⁻¹ = 1 := by
        dsimp [p0, q0]; field_simp [(by linarith : 2 * m - 1 ≠ 0), h2m_pos.ne']; ring
      have _ : ENNReal.HolderTriple (ENNReal.ofReal q0) (ENNReal.ofReal p0) 1 :=
        holderTriple_ofReal_one hq0_1 hp0_1 ((add_comm _ _).trans hpq0)
      let CZ : ℝ := (2 * m - 1) * contMomentBound μ u (2 * m) * B₀ ^ (2 * m - 2)
      have hCZ_nn : 0 ≤ CZ := mul_nonneg hA_nn (Real.rpow_nonneg hB₀_nn _)
      let C_prod : ℝ≥0∞ := ENNReal.ofReal CZ * contMomentBoundENN μ u (2 * m)
      have hK_int : Integrable (fun q : (ℝ × ℝ) × Ω ↦ K q.1 q.2) ((νt.prod νt).prod μ) := by
        refine ⟨hK_aem, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hK_aem.eNorm]
        have hae_p : ∀ᵐ p : ℝ × ℝ ∂(νt.prod νt), p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 t :=
          (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
        have hf_int_t : IntegrableOn f (Set.Icc 0 t) :=
          (integrableOn_of_sq_integrableOn hf_meas hf_sq).mono_set (Set.Icc_subset_Icc_right ht.2)
        have h_prod_f_lt : ∫⁻ p : ℝ × ℝ, C_prod * (‖f p.1‖ₑ * ‖f p.2‖ₑ) ∂(νt.prod νt) < ⊤ := by
          have hf_νt : AEMeasurable (fun s ↦ ‖f s‖ₑ) νt := hf_int_t.aestronglyMeasurable.eNorm
          have hf_prod_m : AEMeasurable (fun p : ℝ × ℝ ↦ ‖f p.1‖ₑ * ‖f p.2‖ₑ) (νt.prod νt) :=
            (hf_νt.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
              (hf_νt.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
          rw [lintegral_const_mul'' C_prod hf_prod_m, lintegral_prod _ hf_prod_m]
          simp_rw [lintegral_const_mul'' _ hf_νt]
          rw [lintegral_mul_const' _ _ hf_int_t.hasFiniteIntegral.ne]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (isContMBounded_iff.mp hu.mBounded _ (by linarith)))
            (ENNReal.mul_lt_top hf_int_t.hasFiniteIntegral hf_int_t.hasFiniteIntegral)
        refine (lintegral_mono_ae ?_).trans_lt h_prod_f_lt
        filter_upwards [hae_p] with p ⟨hr, hs⟩
        by_cases hsr : p.2 ≤ p.1
        · have hbd := inner_phiVecPowDeriv_bound hu hzero hm hf_meas hf_sq hs.1 hsr
            (hr.2.trans ht.2)
          have hW_mem := (memLp_of_isContLMixing hu hp0_1 hr.1).const_smul (f p.1)
          have h_l1 : ∫⁻ ω, ‖K p ω‖ₑ ∂μ ≤
              eLpNorm (Z p.2) (ENNReal.ofReal q0) μ * eLpNorm (W p.1) (ENNReal.ofReal p0) μ := by
            have h_k : ∀ ω, K p ω = ⟪Z p.2 ω, W p.1 ω⟫_ℂ := fun ω ↦
              ite_eq_left_iff.mpr fun h ↦ absurd hsr h
            simp_rw [h_k]
            rw [← eLpNorm_one_eq_lintegral_eNorm (f := fun ω ↦ ⟪Z p.2 ω, W p.1 ω⟫_ℂ)
              (continuous_inner.comp_aestronglyMeasurable₂ hbd.1.aestronglyMeasurable
                hW_mem.aestronglyMeasurable)]
            simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun a b : E ↦ ⟪a, b⟫_ℂ) 1
              continuous_inner (Filter.Eventually.of_forall fun ω ↦ by
                simpa using norm_inner_le_norm (𝕜 := ℂ) (Z p.2 ω) (W p.1 ω)) zero_lt_one
          have hZ_enn : eLpNorm (Z p.2) (ENNReal.ofReal q0) μ ≤ ENNReal.ofReal CZ * ‖f p.2‖ₑ := by
            have h_xnn := lpNorm_nonneg μ (2 * m) (x p.2)
            have h_xle := hB₀ p.2 ⟨hs.1, hs.2.trans ht.2⟩
            have h_real_le : lpNorm μ q0 (Z p.2) ≤ CZ * ‖f p.2‖ := by
              calc lpNorm μ q0 (Z p.2)
                  ≤ (2 * m - 1) * ‖f p.2‖ * contMomentBound μ u (2 * m) *
                      lpNorm μ (2 * m) (x p.2) ^ (2 * m - 2) := hbd.2.1
                _ ≤ (2 * m - 1) * ‖f p.2‖ * contMomentBound μ u (2 * m) * B₀ ^ (2 * m - 2) := by
                    gcongr; linarith
                _ = CZ * ‖f p.2‖ := by dsimp [CZ]; ring
            rw [← ENNReal.ofReal_toReal hbd.1.eLpNorm_lt_top.ne, ← lpNorm_def,
              ← eNorm_norm (f p.2), Real.eNorm_eq_ofReal (norm_nonneg _),
              ← ENNReal.ofReal_mul hCZ_nn]
            exact ENNReal.ofReal_le_ofReal h_real_le
          have hW_enn : eLpNorm (W p.1) (ENNReal.ofReal p0) μ ≤
              ‖f p.1‖ₑ * contMomentBoundENN μ u (2 * m) := by
            refine (eLpNorm_const_smul_le (c := f p.1)).trans
              (mul_le_mul_of_nonneg_left ?_ bot_le)
            rw [contMomentBoundENN_def]
            exact le_iSup (fun r : Set.Ici (0 : ℝ) ↦
              eLpNorm (u r.1) (ENNReal.ofReal (2 * m)) μ) ⟨p.1, hr.1⟩
          calc ∫⁻ ω, ‖K p ω‖ₑ ∂μ
              ≤ eLpNorm (Z p.2) (ENNReal.ofReal q0) μ *
                  eLpNorm (W p.1) (ENNReal.ofReal p0) μ := h_l1
            _ ≤ (ENNReal.ofReal CZ * ‖f p.2‖ₑ) * (‖f p.1‖ₑ * contMomentBoundENN μ u (2 * m)) :=
                mul_le_mul' hZ_enn hW_enn
            _ = C_prod * (‖f p.1‖ₑ * ‖f p.2‖ₑ) := by dsimp [C_prod]; ring
        · simp [K, hsr]
      have h_fubini : ∫ ω, (∫ p : ℝ × ℝ, K p ω ∂(νt.prod νt)) ∂μ =
          ∫ p : ℝ × ℝ, (∫ ω, K p ω ∂μ) ∂(νt.prod νt) := (integral_integral_swap hK_int).symm
      have h_lhs_ae : ∀ᵐ ω ∂μ,
          2 * m * Complex.re (∫ p : ℝ × ℝ, K p ω ∂(νt.prod νt)) = ‖x t ω‖ ^ (2 * m) := by
        filter_upwards [hK_int.prod_left_ae, integrableOn_integral_smul_slice hu hf_meas hf_sq]
          with ω hK_ω h_slice
        have h_inner : ∀ r ∈ Set.Icc 0 t, ∫ s, K (r, s) ω ∂νt = ⟪phiVecPow m (x r ω), W r ω⟫_ℂ := by
          intro r hr
          have h_ind : (fun s ↦ K (r, s) ω) =
              (Set.Iic r).indicator (fun s ↦ ⟪Z s ω, W r ω⟫_ℂ) := by
            ext s; simp [K, Set.indicator_apply]
          rw [h_ind, integral_indicator measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic,
            show Set.Iic r ∩ Set.Icc 0 t = Set.Icc 0 r by
              ext s; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hr.2⟩⟩,
            setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hr.1]
          have hv_r := h_slice.mono_set (Set.Icc_subset_Icc_right (hr.2.trans ht.2))
          have hii_Z : IntervalIntegrable (fun s ↦ Z s ω) volume 0 r :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr
              ((integrableOn_comp_fderiv hr.1 hv_r
                (continuous_phiVecPowDeriv (𝕜 := ℂ) hm)).mono_set Set.Ioc_subset_Icc_self)
          let L : E →L[ℝ] ℂ :=
            (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := E)).toContinuousLinearMap.flip (W r ω)
          have h_ftc2 := integral_comp_sub_eq_of_integrableOn hr.1 hv_r
            (hasFDerivAt_phiVecPow (𝕜 := ℂ) hm) (continuous_phiVecPowDeriv (𝕜 := ℂ) hm)
            le_rfl hr.1 le_rfl
          have hphi0 : phiVecPow m (x 0 ω) = 0 := by
            rw [show x 0 ω = 0 from intervalIntegral.integral_same, phiVecPow_apply, smul_zero]
          rw [hphi0, sub_zero] at h_ftc2
          calc ∫ s in (0 : ℝ)..r, ⟪Z s ω, W r ω⟫_ℂ
              = ∫ s in (0 : ℝ)..r, L (Z s ω) := rfl
            _ = L (∫ s in (0 : ℝ)..r, Z s ω) := L.intervalIntegral_comp_comm hii_Z
            _ = ⟪phiVecPow m (x r ω), W r ω⟫_ℂ := by
                change ⟪∫ s in 0..r, Z s ω, _⟫_ℂ = _; rw [← h_ftc2]
        have h_prod_ω : ∫ p : ℝ × ℝ, K p ω ∂(νt.prod νt) =
            ∫ r in (0 : ℝ)..t, ⟪phiVecPow m (x r ω), W r ω⟫_ℂ := by
          rw [integral_prod _ hK_ω,
            integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono h_inner),
            setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le ht.1]
        have hv_t := h_slice.mono_set (Set.Icc_subset_Icc_right ht.2)
        have hii_inner :
            IntervalIntegrable (fun r ↦ ⟪phiVecPow m (x r ω), W r ω⟫_ℂ) volume 0 t := by
          have hii_W : IntervalIntegrable (fun r ↦ W r ω) volume 0 t :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
              (hv_t.mono_set Set.Ioc_subset_Icc_self)
          have hx_cont : ContinuousOn (fun r ↦ x r ω) (Set.Icc 0 t) := by
            simpa [Set.uIcc_of_le ht.1] using
              intervalIntegral.continuousOn_primitive_interval' hii_W Set.left_mem_uIcc
          have hphi_cont : Continuous (phiVecPow (E := E) m) := by
            rw [phiVecPow_def]
            exact (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)).smul continuous_id
          obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn
            (hphi_cont.comp_continuousOn hx_cont)).isBounded.exists_norm_le
          refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
            (IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self)
          refine (hv_t.norm.const_mul (max M₀ 0)).mono'
            (continuous_inner.comp_aestronglyMeasurable₂
              ((hphi_cont.comp_continuousOn hx_cont).aestronglyMeasurable measurableSet_Icc)
              hv_t.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            ((hM₀ _ ⟨r, hr, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
        have h_ftc1 := integral_comp_sub_eq_of_integrableOn ht.1 hv_t
          (hasFDerivAt_phiNormPow (𝕜 := ℂ) hm) (continuous_phiNormPowDeriv (𝕜 := ℂ) hm)
          le_rfl ht.1 le_rfl
        have hnorm0 : phiNormPow m (x 0 ω) = 0 := by
          rw [show x 0 ω = 0 from intervalIntegral.integral_same, phiNormPow_apply, norm_zero,
            Real.zero_rpow h2m_pos.ne']
        rw [hnorm0, sub_zero, phiNormPow_apply] at h_ftc1
        have hre_comm : (∫ r in (0 : ℝ)..t, ⟪phiVecPow m (x r ω), W r ω⟫_ℂ).re =
            ∫ r in (0 : ℝ)..t, (⟪phiVecPow m (x r ω), W r ω⟫_ℂ).re := by
          simpa [Complex.reCLM_apply] using
            (Complex.reCLM.intervalIntegral_comp_comm hii_inner).symm
        rw [h_prod_ω, hre_comm, ← intervalIntegral.integral_const_mul, h_ftc1]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [phiNormPowDeriv_apply, phiVecPow_apply,
          ← algebraMap_smul ℂ (‖x r ω‖ ^ (2 * m - 2)) (x r ω), inner_smul_left,
          RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
        change 2 * m * (↑(‖x r ω‖ ^ (2 * m - 2)) * ⟪x r ω, W r ω⟫_ℂ).re =
          2 * m * ‖x r ω‖ ^ (2 * m - 2) * (⟪x r ω, W r ω⟫_ℂ).re
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
      have h_lhs_eq : φ t ^ (2 * m) =
          2 * m * Complex.re (∫ ω, (∫ p : ℝ × ℝ, K p ω ∂(νt.prod νt)) ∂μ) := by
        rw [h_eq_int, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm hK_int.integral_prod_right, ← integral_const_mul]
        exact (integral_congr_ae h_lhs_ae).symm
      rw [h_lhs_eq, h_fubini, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm hK_int.integral_prod_left]
      have h_re_int := Complex.reCLM.integrable_comp hK_int.integral_prod_left
      let G : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then
        A * ψ p.1 ^ (2 * m - 2) * (γ_pos (p.1 - p.2) * ‖f_mk p.1‖ * ‖f_mk p.2‖) else 0
      have hH_int_t := hH_int_T.mono_measure (Measure.prod_mono hνt_le hνt_le)
      have hG_eq : G = fun p ↦ A * ψ p.1 ^ (2 * m - 2) * H p := by
        ext p; dsimp [G, H]; split_ifs <;> ring
      have hG_int : Integrable G (νt.prod νt) := by
        have hG_aem : AEStronglyMeasurable G (νt.prod νt) := by
          rw [hG_eq]
          exact (((hψ_mono.measurable.pow_const _).comp
            measurable_fst).aestronglyMeasurable.const_mul A).mul hH_int_t.aestronglyMeasurable
        refine (hH_int_t.norm.const_mul (A * B₀ ^ (2 * m - 2))).mono' hG_aem ?_
        filter_upwards with p
        rw [hG_eq, norm_mul,
          Real.norm_of_nonneg (mul_nonneg hA_nn (Real.rpow_nonneg (hψ_nn p.1) _))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hψ_nn p.1) (hψ_le_B₀ p.1) (by linarith)) hA_nn) (norm_nonneg _)
      have hf_ae_t : f =ᵐ[νt] f_mk := hf_ae.filter_mono (MeasureTheory.ae_mono hνt_le)
      have h_prod_le : ∫ p : ℝ × ℝ, Complex.reCLM (∫ ω, K p ω ∂μ) ∂(νt.prod νt) ≤
          ∫ p : ℝ × ℝ, G p ∂(νt.prod νt) := by
        rw [integral_prod _ h_re_int, integral_prod _ hG_int]
        refine integral_mono_ae h_re_int.integral_prod_left hG_int.integral_prod_left ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, h_re_int.prod_right_ae,
          hG_int.prod_right_ae, hf_ae_t] with r hr hre_r hG_r hfr
        refine integral_mono_ae hre_r hG_r ?_
        have h_sub_r : ∀ᵐ s ∂νt, s ≤ r → γ (r - s) = γ_pos (r - s) := by
          have h_sub := (Measure.measurePreserving_sub_left
            (volume : Measure ℝ) r).quasiMeasurePreserving.ae hγ_all
          filter_upwards [ae_restrict_of_ae h_sub] with s hs hsr; exact hs (sub_nonneg.mpr hsr)
        filter_upwards [ae_restrict_mem measurableSet_Icc, hf_ae_t, h_sub_r] with s hs hfs hγ_rs
        by_cases hsr : s ≤ r
        · have h_k_eq : (fun ω ↦ K (r, s) ω) = fun ω ↦ ⟪Z s ω, W r ω⟫_ℂ := funext fun ω ↦ by
            dsimp [K]; exact ite_eq_left_iff.mpr fun h ↦ absurd hsr h
          have hbd := (inner_phiVecPowDeriv_bound hu hzero hm hf_meas hf_sq hs.1 hsr
            (hr.2.trans ht.2)).2.2
          have h_φs_le : φ s ^ (2 * m - 2) ≤ ψ r ^ (2 * m - 2) := Real.rpow_le_rpow
            (lpNorm_nonneg _ _ _) ((hφ_le_ψ s ⟨hs.1, hs.2.trans ht.2⟩).trans (hψ_mono hsr))
            (by linarith)
          calc Complex.reCLM (∫ ω, K (r, s) ω ∂μ)
              ≤ ‖∫ ω, ⟪Z s ω, W r ω⟫_ℂ ∂μ‖ := by
                rw [h_k_eq, Complex.reCLM_apply]; exact Complex.re_le_norm _
            _ ≤ A * (γ (r - s) * ‖f r‖ * ‖f s‖) * φ s ^ (2 * m - 2) := hbd
            _ ≤ A * (γ (r - s) * ‖f r‖ * ‖f s‖) * ψ r ^ (2 * m - 2) :=
                mul_le_mul_of_nonneg_left h_φs_le (mul_nonneg hA_nn
                  (mul_nonneg (mul_nonneg (contMixingCoeff_nonneg _ _ _ _ _) (norm_nonneg _))
                    (norm_nonneg _)))
            _ = G (r, s) := by
                dsimp [G]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hsr h, hγ_rs hsr, hfr, hfs]; ring
        · simp [K, G, hsr]
      have hG_eval : ∫ p : ℝ × ℝ, G p ∂(νt.prod νt) =
          A * ∫ r in (0 : ℝ)..t, ψ r ^ (2 * m - 2) * c r := by
        rw [integral_prod _ hG_int]
        have h_congr :
            (fun r ↦ ∫ s, G (r, s) ∂νt) =ᵐ[νt] fun r ↦ A * (ψ r ^ (2 * m - 2) * c r) := by
          filter_upwards [ae_restrict_mem measurableSet_Icc, hf_ae_t] with r hr hfr
          have h_eq_s : (fun s ↦ G (r, s)) = fun s ↦ (A * ψ r ^ (2 * m - 2)) *
              (Set.Iic r).indicator (fun s ↦ γ_pos (r - s) * ‖f_mk r‖ * ‖f_mk s‖) s := by
            ext s; simp only [G, Set.indicator_apply, Set.mem_Iic]; split_ifs <;> ring
          rw [h_eq_s, integral_const_mul, integral_indicator measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic,
            show Set.Iic r ∩ Set.Icc 0 t = Set.Icc 0 r by
              ext s; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hr.2⟩⟩,
            setIntegral_congr_set Ioc_ae_eq_Icc.symm]
          have hf_ioc : f =ᵐ[volume.restrict (Set.Ioc 0 r)] f_mk :=
            hf_ae.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono
              (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (hr.2.trans ht.2))) le_rfl))
          have h_sub_eq : ∫ s in Set.Ioc 0 r, γ_pos (r - s) * ‖f_mk r‖ * ‖f_mk s‖ = c r := by
            have h_ioc_eq : ∫ s in Set.Ioc 0 r, γ_pos (r - s) * ‖f_mk r‖ * ‖f_mk s‖ =
                ‖f r‖ * ∫ s in Set.Ioc 0 r, γ (r - s) * ‖f s‖ := by
              rw [← integral_const_mul]; refine integral_congr_ae ?_
              filter_upwards [hγ_sub_ae r, hf_ioc] with s hγs hfs
              dsimp only [γ]; rw [hγs, hfs, hfr]; ring
            rw [h_ioc_eq, ← intervalIntegral.integral_of_le hr.1]; rfl
          rw [h_sub_eq]; ring
        rw [integral_congr_ae h_congr, integral_const_mul, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le ht.1]
      calc 2 * m * ∫ p : ℝ × ℝ, Complex.reCLM (∫ ω, K p ω ∂μ) ∂(νt.prod νt)
          ≤ 2 * m * ∫ p : ℝ × ℝ, G p ∂(νt.prod νt) := mul_le_mul_of_nonneg_left h_prod_le h2m_pos.le
        _ = 2 * m * A * ∫ r in (0 : ℝ)..t, ψ r ^ (2 * m - 2) * c r := by rw [hG_eval]; ring
    have hψ_bound : ∀ t ∈ Set.Icc 0 T,
        ψ t ^ (2 * m) ≤ 2 * m * A * ∫ r in (0 : ℝ)..t, ψ r ^ (2 * m - 2) * c r := fun t ht ↦ by
      let R_t : ℝ := 2 * m * A * ∫ r in (0 : ℝ)..t, ψ r ^ (2 * m - 2) * c r
      have h_int_nn : 0 ≤ ∫ r in (0 : ℝ)..t, ψ r ^ (2 * m - 2) * c r :=
        intervalIntegral.integral_nonneg ht.1 fun r hr ↦
          mul_nonneg (Real.rpow_nonneg (hψ_nn r) _) (hc_nn r ⟨hr.1, hr.2.trans ht.2⟩)
      have hR_nn : 0 ≤ R_t := mul_nonneg (mul_nonneg h2m_pos.le hA_nn) h_int_nn
      have h_s_le : ∀ s ∈ Set.Icc 0 t, φ s ≤ R_t ^ (1 / (2 * m)) := fun s hs ↦ by
        have hii_t : IntervalIntegrable (fun r ↦ ψ r ^ (2 * m - 2) * c r) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
            (hv_int.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)))
        have h_mono_int := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
            mul_nonneg (Real.rpow_nonneg (hψ_nn r) _) (hc_nn r ⟨hr.1.le, hr.2.trans ht.2⟩)) hii_t
        have hpow := (hφ_bound s ⟨hs.1, hs.2.trans ht.2⟩).trans
          (mul_le_mul_of_nonneg_left h_mono_int (by positivity))
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg _ _ _) _) hpow
          (by positivity : 0 ≤ 1 / (2 * m))
        rwa [← Real.rpow_mul (lpNorm_nonneg _ _ _), mul_one_div_cancel h2m_pos.ne',
          Real.rpow_one] at hrpow
      have hψ_le_R : ψ t ≤ R_t ^ (1 / (2 * m)) := by
        rw [show ψ t = sSup (φ '' Set.Icc 0 t) by
          dsimp [ψ]; rw [max_eq_right ht.1, min_eq_right ht.2]]
        exact csSup_le ⟨φ 0, 0, ⟨le_rfl, ht.1⟩, rfl⟩ fun y ⟨s, hs, hys⟩ ↦ hys ▸ h_s_le s hs
      have h_fin := Real.rpow_le_rpow (hψ_nn t) hψ_le_R h2m_pos.le
      rwa [← Real.rpow_mul hR_nn, one_div_mul_cancel h2m_pos.ne', Real.rpow_one] at h_fin
    have hψT_sq := bihari_rpow_bound hT hm hA_nn (fun r _ ↦ hψ_nn r) hc_nn hv_int hc_int hψ_bound
    have hφT_sq : φ T ^ 2 ≤ 2 * ((2 * m - 1) * contMomentBound μ u (2 * m) *
        contMixingSum μ ℱplus u (2 * m)) * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
      calc φ T ^ 2 ≤ ψ T ^ 2 := pow_le_pow_left₀ (lpNorm_nonneg _ _ _) (hφ_le_ψ T ⟨hT, le_rfl⟩) 2
        _ ≤ 2 * A * ∫ r in (0 : ℝ)..T, c r := hψT_sq
        _ ≤ 2 * A * (contMixingSum μ ℱplus u (2 * m) * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hc_le (by positivity)
        _ = 2 * ((2 * m - 1) * contMomentBound μ u (2 * m) *
              contMixingSum μ ℱplus u (2 * m)) * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 := by
            dsimp [A]; ring
    have h_sqrt := Real.sqrt_le_sqrt hφT_sq
    rwa [Real.sqrt_sq (lpNorm_nonneg _ _ _),
      Real.sqrt_mul (mul_nonneg zero_le_two (mul_nonneg hA_nn hΓ_nn)),
      Real.sqrt_mul zero_le_two] at h_sqrt

/-- Continuous-time $L^{2m}$ integral inequality (`\label{lem:integral}` in
`arXiv:2410.02951v2`). -/
theorem lem_integral {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) (hzero : IsZeroMeanCont μ u)
    {f : ℝ → ℂ} {m T : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T))
    (hm : 1 ≤ m) (hT : 0 ≤ T) :
    lpNorm μ (2 * m) (fun ω ↦ ∫ t in (0 : ℝ)..T, f t • u t ω) ≤
      2 * Real.sqrt ((2 * m - 1) * contMomentBound μ u (2 * m) *
        contMixingSum μ ℱplus u (2 * m)) *
        Real.sqrt (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) := by
  have hsqrt2 : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq zero_le_two)
  refine (lem_integral_sharp hu hzero hf_meas hf_sq hm hT).trans ?_
  rw [mul_assoc]; refine (mul_le_mul_of_nonneg_right hsqrt2 (by positivity)).trans_eq (by ring)

end IntegralInequalities

section DiscreteSumCorollaries

private noncomputable def finWeightExt {M : ℕ} (w : Fin M → ℂ) (k : ℕ) : ℂ :=
  if hk : k < M then w ⟨k, hk⟩ else 0

private lemma integral_floorEmbed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (M : ℕ) (h : ℕ → F) :
    ∫ t in (0 : ℝ)..(M : ℝ), floorEmbed h t = ∑ k ∈ Finset.range M, h k := by
  have h_ae : ∀ k : ℕ, (fun t : ℝ ↦ floorEmbed h t) =ᵐ[volume.restrict (Set.Ioc (k : ℝ) (k + 1))]
      fun _ ↦ h k := fun k ↦ by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [floorEmbed_apply, (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1.le)).mpr
      ⟨ht.1.le, ht.2⟩]
  have hii : ∀ k < M, IntervalIntegrable (floorEmbed h) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    fun k _ ↦ by
      push_cast; refine (intervalIntegrable_const (c := h k)).congr_ae ?_
      rw [Set.uIoc_of_le (by linarith : (k : ℝ) ≤ k + 1)]; exact (h_ae k).symm
  have hsum :=
    (intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ)) hii).symm
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hsum
  rw [hsum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  rw [intervalIntegral.integral_of_le hk_le, integral_congr_ae (h_ae k),
    ← intervalIntegral.integral_of_le hk_le, intervalIntegral.integral_const]; simp

private lemma sum_eq_integral_floorEmbed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [CompleteSpace E] (y : ℕ → E) {M : ℕ} (w : Fin M → ℂ) :
    AEStronglyMeasurable (floorEmbed (finWeightExt w)) (volume.restrict (Set.Icc 0 (M : ℝ))) ∧
      IntegrableOn (fun t ↦ ‖floorEmbed (finWeightExt w) t‖ ^ 2) (Set.Icc 0 (M : ℝ)) ∧
      (∫ t in (0 : ℝ)..(M : ℝ), floorEmbed (finWeightExt w) t • floorEmbed y t =
        ∑ k : Fin M, w k • y k) ∧
      (∫ t in (0 : ℝ)..(M : ℝ), ‖floorEmbed (finWeightExt w) t‖ ^ 2 = ∑ k : Fin M, ‖w k‖ ^ 2) := by
  let wExt := finWeightExt w
  let g : ℝ → ℂ := fun t ↦
    ∑ k ∈ Finset.range (M + 1), (Set.Ico (k : ℝ) (k + 1)).indicator (fun _ ↦ wExt k) t
  have hg_eq : ∀ t ∈ Set.Icc 0 (M : ℝ), floorEmbed wExt t = g t := fun t ht ↦ by
    rw [floorEmbed_apply]; dsimp only [g]; rw [Finset.sum_eq_single ⌊t⌋₊]
    · rw [Set.indicator_of_mem (Set.mem_Ico.mpr ⟨Nat.floor_le ht.1, Nat.lt_floor_add_one t⟩)]
    · intro k _ hkne; refine Set.indicator_of_notMem ?_ _
      rintro ⟨hk1, hk2⟩; exact hkne ((Nat.floor_eq_iff ht.1).mpr ⟨hk1, hk2⟩).symm
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le ht.2))) h
  have hw_aem : AEStronglyMeasurable (floorEmbed wExt) (volume.restrict (Set.Icc 0 (M : ℝ))) :=
    (Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦
      stronglyMeasurable_const.indicator measurableSet_Ico).aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ (hg_eq t ht).symm)
  have hw_sq_int : IntegrableOn (fun t ↦ ‖floorEmbed wExt t‖ ^ 2) (Set.Icc 0 (M : ℝ)) := by
    refine (integrableOn_const (C := ∑ k : Fin M, ‖w k‖ ^ 2)
      (hs := measure_Icc_lt_top.ne)).mono' (hw_aem.norm.pow 2)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), floorEmbed_apply]
    dsimp only [wExt, finWeightExt]; split_ifs with h
    · exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖w j‖) (Finset.mem_univ (⟨⌊t⌋₊, h⟩ : Fin M))
    · rw [norm_zero, zero_pow two_ne_zero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨hw_aem, hw_sq_int, ?_, ?_⟩
  · rw [show (fun t ↦ floorEmbed wExt t • floorEmbed y t) = floorEmbed (fun k ↦ wExt k • y k) from
      funext fun t ↦ by simp [floorEmbed_apply]]
    refine (integral_floorEmbed M _).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ wExt k • y k)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [wExt, finWeightExt, k.isLt]
  · rw [show (fun t ↦ ‖floorEmbed wExt t‖ ^ 2) = floorEmbed (fun k ↦ ‖wExt k‖ ^ 2) from
      funext fun t ↦ by simp [floorEmbed_apply]]
    refine (integral_floorEmbed M _).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ‖wExt k‖ ^ 2)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [wExt, finWeightExt, k.isLt]

private lemma eLpNorm_toComplexVec_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {z : Ω → EuclideanSpace ℝ (Fin n)} (hz : AEStronglyMeasurable z μ) (r : ℝ≥0∞) :
    eLpNorm (fun ω ↦ toComplexVec (z ω)) r μ = eLpNorm z r μ := by
  have hfn : (fun ω ↦ toComplexVec (z ω)) = fun ω ↦ toComplexVecₗᵢ n (z ω) :=
    funext fun ω ↦ (toComplexVecₗᵢ_apply n (z ω)).symm
  have hTc : AEStronglyMeasurable (fun ω ↦ toComplexVec (z ω)) μ := by
    rw [hfn]; exact (toComplexVecₗᵢ n).continuous.comp_aestronglyMeasurable hz
  exact le_antisymm
    (eLpNorm_mono_ae hTc (Filter.Eventually.of_forall fun ω ↦ by simp [norm_toComplexVec]))
    (eLpNorm_mono_ae hz (Filter.Eventually.of_forall fun ω ↦ by simp [norm_toComplexVec]))

private lemma discMixingCoeff_toComplexVec {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {n : ℕ} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (q : ℝ) (τ : ℕ) :
    discMixingCoeff μ ℱplus (fun k ω ↦ toComplexVec (y k ω)) q τ =
      discMixingCoeff μ ℱplus y q τ := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    (toComplexVecₗᵢ n).toContinuousLinearMap
  have hbd := isDiscMBounded_iff.mp hy.mBounded 1 le_rfl
  rw [discMomentBoundENN_def] at hbd
  have hy_int : ∀ k, Integrable (y k) μ := fun k ↦ memLp_one_iff_integrable.mp <| by
    rw [memLp_iff, ← ENNReal.ofReal_one]
    exact (le_iSup (fun j : ℕ ↦ eLpNorm (y j) (ENNReal.ofReal 1) μ) k).trans_lt hbd
  rw [discMixingCoeff_def, discMixingCoeff_def, discMixingCoeffENN_def, discMixingCoeffENN_def]
  refine congrArg ENNReal.toReal (iSup_congr fun k ↦ ?_)
  have hae : (fun ω ↦ toComplexVec (y k.1 ω) - (μ[fun ω ↦ toComplexVec (y k.1 ω) |
        ℱplus (k.1 - τ)]) ω) =ᵐ[μ]
      fun ω ↦ toComplexVec (y k.1 ω - (μ[y k.1 | ℱplus (k.1 - τ)]) ω) := by
    filter_upwards [ContinuousLinearMap.comp_condExp_comm (m := ℱplus (k.1 - τ)) (hy_int k.1) T]
      with ω hω
    have hfn : (fun ω ↦ toComplexVec (y k.1 ω)) = T ∘ y k.1 :=
      funext fun ω ↦ (toComplexVecₗᵢ_apply n (y k.1 ω)).symm
    have hT_eq : ∀ v, T v = toComplexVec v := fun v ↦ toComplexVecₗᵢ_apply n v
    rw [hfn, ← hω]; dsimp only [Function.comp_apply]; rw [← hT_eq (y k.1 ω), ← map_sub, hT_eq]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_toComplexVec_eq (((hy.adapted k.1).mono (hy.pastFuture.le_past k.1))
    |>.aestronglyMeasurable.sub ((stronglyMeasurable_condExp (m := ℱplus (k.1 - τ))).mono
      (hy.pastFuture.le_future (k.1 - τ))).aestronglyMeasurable) _

/-- `toComplexVec` preserves `IsDiscLMixing` for a discrete-time process in
`EuclideanSpace ℝ (Fin n)`. -/
lemma isDiscLMixing_toComplexVec {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {n : ℕ} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) :
    IsDiscLMixing μ ℱ ℱplus (fun k ω ↦ toComplexVec (y k ω)) := by
  refine ⟨hy.pastFuture, fun k ↦ ?_, isDiscMBounded_iff.mpr fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [show (fun ω ↦ toComplexVec (y k ω)) = fun ω ↦ toComplexVecₗᵢ n (y k ω) from
      funext fun ω ↦ (toComplexVecₗᵢ_apply n (y k ω)).symm]
    exact (toComplexVecₗᵢ n).continuous.comp_stronglyMeasurable (hy.adapted k)
  · rw [discMomentBoundENN_def, iSup_congr fun k ↦ eLpNorm_toComplexVec_eq
        ((hy.adapted k).mono (hy.pastFuture.le_past k)).aestronglyMeasurable _,
      ← discMomentBoundENN_def]
    exact isDiscMBounded_iff.mp hy.mBounded q hq
  · rw [show discMixingCoeff μ ℱplus (fun k ω ↦ toComplexVec (y k ω)) q =
      discMixingCoeff μ ℱplus y q from funext (discMixingCoeff_toComplexVec hy q)]
    exact hy.gammaSummable q hq

/-- `toComplexVec` preserves `IsZeroMeanDisc` for an integrable discrete-time process. -/
lemma isZeroMeanDisc_toComplexVec {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {n : ℕ} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y) :
    IsZeroMeanDisc μ (fun k ω ↦ toComplexVec (y k ω)) := by
  rw [isZeroMeanDisc_iff]; intro k
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    (toComplexVecₗᵢ n).toContinuousLinearMap
  have hbd := isDiscMBounded_iff.mp hy.mBounded 1 le_rfl
  rw [discMomentBoundENN_def] at hbd
  have hy_int : Integrable (y k) μ := memLp_one_iff_integrable.mp <| by
    rw [memLp_iff, ← ENNReal.ofReal_one]
    exact (le_iSup (fun j : ℕ ↦ eLpNorm (y j) (ENNReal.ofReal 1) μ) k).trans_lt hbd
  rw [show (fun ω ↦ toComplexVec (y k ω)) = fun ω ↦ T (y k ω) from
    funext fun ω ↦ (toComplexVecₗᵢ_apply n (y k ω)).symm, T.integral_comp_comm hy_int,
    isZeroMeanDisc_iff.mp hzero k, map_zero]

/-- `toComplexVec` preserves `discMomentBound`. -/
lemma discMomentBound_toComplexVec {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {n : ℕ} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (q : ℝ) :
    discMomentBound μ (fun k ω ↦ toComplexVec (y k ω)) q = discMomentBound μ y q := by
  rw [discMomentBound_def, discMomentBound_def, discMomentBoundENN_def, discMomentBoundENN_def]
  congr 1; exact iSup_congr fun k ↦
    eLpNorm_toComplexVec_eq ((hy.adapted k).mono (hy.pastFuture.le_past k)).aestronglyMeasurable _

/-- `toComplexVec` preserves `discMixingSum`. -/
lemma discMixingSum_toComplexVec {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {n : ℕ} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (q : ℝ) :
    discMixingSum μ ℱplus (fun k ω ↦ toComplexVec (y k ω)) q = discMixingSum μ ℱplus y q :=
  by rw [discMixingSum_def, discMixingSum_def]; exact tsum_congr fun τ ↦
    discMixingCoeff_toComplexVec hy q τ

/-- Sharp discrete-time $L^{2q}$ weighted sum inequality (`\label{cor:sum}` in `arXiv:2410.02951v2`
without the superfluous `Real.sqrt 2` factor). -/
theorem cor_sum_sharp {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {M : ℕ} (w : Fin M → ℂ) {q : ℝ} (hq : 1 ≤ q) :
    lpNorm μ (2 * q) (fun ω ↦ ∑ k : Fin M, w k • y k ω) ≤
      2 * Real.sqrt ((2 * q - 1) * discMomentBound μ y (2 * q) *
        discMixingSum μ ℱplus y (2 * q)) *
        Real.sqrt (∑ k : Fin M, ‖w k‖ ^ 2) := by
  have h_embed : (fun ω ↦ ∑ k : Fin M, w k • y k ω) =
      fun ω ↦ ∫ t in (0 : ℝ)..(M : ℝ), floorEmbed (finWeightExt w) t • floorEmbed y t ω :=
    funext fun ω ↦ by
      rw [← (sum_eq_integral_floorEmbed (fun k ↦ y k ω) w).2.2.1]
      congr 1; ext t; simp_rw [floorEmbed_apply]
  have h_prep := sum_eq_integral_floorEmbed (fun _ ↦ (0 : E)) w
  have hint_le := lem_integral_sharp (isContLMixing_floorEmbed hy)
    (isZeroMeanCont_floorEmbed hzero) h_prep.1 h_prep.2.1 hq (Nat.cast_nonneg M)
  rw [contMomentBound_floorEmbed, h_prep.2.2.2] at hint_le
  have hmix_le := contMixingSum_floorEmbed_le hy (by linarith : 1 ≤ 2 * q)
  have h2q1_nn : 0 ≤ 2 * q - 1 := by linarith
  have hM_nn : 0 ≤ discMomentBound μ y (2 * q) := discMomentBound_nonneg _ _ _
  have hsum_nn : 0 ≤ ∑ k : Fin M, ‖w k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [h_embed]; refine hint_le.trans ?_
  have h1 : Real.sqrt 2 * Real.sqrt ((2 * q - 1) * discMomentBound μ y (2 * q) *
      contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) (2 * q)) *
      Real.sqrt (∑ k : Fin M, ‖w k‖ ^ 2) ≤
      Real.sqrt 2 * Real.sqrt ((2 * q - 1) * discMomentBound μ y (2 * q) *
        (2 * discMixingSum μ ℱplus y (2 * q))) * Real.sqrt (∑ k : Fin M, ‖w k‖ ^ 2) := by gcongr
  refine h1.trans_eq ?_
  rw [show (2 * q - 1) * discMomentBound μ y (2 * q) * (2 * discMixingSum μ ℱplus y (2 * q)) =
    2 * ((2 * q - 1) * discMomentBound μ y (2 * q) * discMixingSum μ ℱplus y (2 * q)) by ring,
    Real.sqrt_mul zero_le_two, ← mul_assoc, Real.mul_self_sqrt zero_le_two]

/-- Discrete-time $L^{2q}$ weighted sum inequality (`\label{cor:sum}` in `arXiv:2410.02951v2`). -/
theorem cor_sum {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {M : ℕ} (w : Fin M → ℂ) {q : ℝ} (hq : 1 ≤ q) :
    lpNorm μ (2 * q) (fun ω ↦ ∑ k : Fin M, w k • y k ω) ≤
      2 * Real.sqrt (2 * (2 * q - 1) * discMomentBound μ y (2 * q) *
        discMixingSum μ ℱplus y (2 * q)) *
        Real.sqrt (∑ k : Fin M, ‖w k‖ ^ 2) := by
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
  have hprod_nn : 0 ≤ (2 * q - 1) * discMomentBound μ y (2 * q) *
      discMixingSum μ ℱplus y (2 * q) :=
    mul_nonneg (mul_nonneg (by linarith) (discMomentBound_nonneg _ _ _))
      (discMixingSum_nonneg _ _ _ _)
  refine (cor_sum_sharp hy hzero w hq).trans ?_
  have h1 : 2 * (1 * Real.sqrt ((2 * q - 1) * discMomentBound μ y (2 * q) *
      discMixingSum μ ℱplus y (2 * q))) * Real.sqrt (∑ k : Fin M, ‖w k‖ ^ 2) ≤
      2 * (Real.sqrt 2 * Real.sqrt ((2 * q - 1) * discMomentBound μ y (2 * q) *
        discMixingSum μ ℱplus y (2 * q))) * Real.sqrt (∑ k : Fin M, ‖w k‖ ^ 2) := by gcongr
  rw [one_mul] at h1; refine h1.trans_eq ?_
  rw [← Real.sqrt_mul zero_le_two, show 2 * ((2 * q - 1) * discMomentBound μ y (2 * q) *
    discMixingSum μ ℱplus y (2 * q)) = 2 * (2 * q - 1) * discMomentBound μ y (2 * q) *
      discMixingSum μ ℱplus y (2 * q) by ring]

/-- Sharp discrete-time $L^{2q}$ weighted sum inequality for complexified real Euclidean
$L$-mixing processes. -/
theorem cor_sum_sharp_real_toComplexVec {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {M : ℕ} (w : Fin M → ℂ) {q : ℝ} (hq : 1 ≤ q) :
    lpNorm μ (2 * q) (fun ω ↦ ∑ k : Fin M, w k • toComplexVec (y k ω)) ≤
      2 * Real.sqrt ((2 * q - 1) * discMomentBound μ y (2 * q) *
        discMixingSum μ ℱplus y (2 * q)) *
        Real.sqrt (∑ k : Fin M, ‖w k‖ ^ 2) := by
  have h :=
    cor_sum_sharp (isDiscLMixing_toComplexVec hy) (isZeroMeanDisc_toComplexVec hy hzero) w hq
  rwa [discMomentBound_toComplexVec hy, discMixingSum_toComplexVec hy] at h

/-- Discrete-time $L^{2q}$ weighted sum inequality (`\label{cor:sum}` in `arXiv:2410.02951v2`) for
complexified real Euclidean $L$-mixing processes. -/
theorem cor_sum_real_toComplexVec {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {M : ℕ} (w : Fin M → ℂ) {q : ℝ} (hq : 1 ≤ q) :
    lpNorm μ (2 * q) (fun ω ↦ ∑ k : Fin M, w k • toComplexVec (y k ω)) ≤
      2 * Real.sqrt (2 * (2 * q - 1) * discMomentBound μ y (2 * q) *
        discMixingSum μ ℱplus y (2 * q)) *
        Real.sqrt (∑ k : Fin M, ‖w k‖ ^ 2) := by
  have h := cor_sum (isDiscLMixing_toComplexVec hy) (isZeroMeanDisc_toComplexVec hy hzero) w hq
  rwa [discMomentBound_toComplexVec hy, discMixingSum_toComplexVec hy] at h

end DiscreteSumCorollaries

end Papers.arxiv_2410_02951
