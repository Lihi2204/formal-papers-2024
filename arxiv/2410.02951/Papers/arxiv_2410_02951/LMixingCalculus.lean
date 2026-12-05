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
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# $L$-Mixing Inner-Product Calculus and Stochastic Integral Regularity

Proves the inner-product mixing inequality (`lem:innerProd`), regularity and adaptedness of
continuous-time stochastic integrals `∫ s in 0..t, f s • u s ω`, and real Fréchet calculus for
`‖v‖ ^ (2 * m)` and `‖v‖ ^ (2 * m - 2) • v` in inner product spaces, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_02951.lem_innerProd_sharp`,
  `Papers.arxiv_2410_02951.lem_innerProd`:
  correlation bound `‖∫ ω, ⟪y t ω, z ω⟫_𝕜 ∂μ‖ ≤ γ_p(t - s, y) ‖z‖_{L^q}` (and `2 * ...`).
- `Papers.arxiv_2410_02951.integral_smul_memLp`,
  `Papers.arxiv_2410_02951.integral_smul_ae_eq_condExp`:
  `L^{2m}` integrability and `ℱ t`-adaptedness of `ω ↦ ∫ s in 0..t, f s • u s ω`.
- `Papers.arxiv_2410_02951.integral_comp_sub_eq_of_integrableOn`,
  `Papers.arxiv_2410_02951.hasFDerivAt_phiNormPow`,
  `Papers.arxiv_2410_02951.hasFDerivAt_phiVecPow`:
  fundamental theorem of calculus along `L¹([0, T], E)` integrals and derivatives of norm powers.

## Source correspondence

Corresponds to Section 4.1 (`\label{lem:innerProd}` and the derivative calculations in
`\label{lem:integral}`) of `main.tex` (`arXiv:2410.02951v2`).

## Formalization notes

In `main.tex:469`, the conjugate-exponent relation reads `1/p + 1/q`
with `= 1` omitted; formalized with `hpq : p⁻¹ + q⁻¹ = 1` in `lem_innerProd_sharp` and
`lem_innerProd`.
-/

public section

namespace Papers.arxiv_2410_02951

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace

section InnerProdLemma

/-- Real conjugate exponents `p, q ≥ 1` with `p⁻¹ + q⁻¹ = 1` form an `ENNReal.HolderTriple`
with exponent `1`. -/
lemma holderTriple_ofReal_one {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : p⁻¹ + q⁻¹ = 1) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hreal : Real.HolderTriple p q 1 := ⟨by simpa using hpq, hp0, hq0⟩
  simpa using hreal.ennrealOfReal

/-- Each time slice `y t` (`0 ≤ t`) of a continuous-time $L$-mixing process belongs to `L^p(μ)`
for `1 ≤ p`. -/
lemma memLp_of_isContLMixing {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ ℱplus : ℝ → MeasurableSpace Ω} {y : ℝ → Ω → E}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hy : IsContLMixing μ ℱ ℱplus y) {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (y t) (ENNReal.ofReal p) μ := by
  rw [memLp_iff]
  refine lt_of_le_of_lt ?_ (isContMBounded_iff.mp hy.mBounded p hp)
  rw [contMomentBoundENN_def]
  exact le_iSup (fun s : Set.Ici (0 : ℝ) ↦ eLpNorm (y s.1) (ENNReal.ofReal p) μ) ⟨t, ht⟩

/-- Sharp inner-product mixing inequality (Gerencsér Lemma 2.3 / paper `lem:innerProd` without
the superfluous factor of `2`):
`‖∫ ω, ⟪y t ω, z ω⟫_𝕜 ∂μ‖ ≤ contMixingCoeff μ ℱplus y p (t - s) * lpNorm μ q z`. -/
theorem lem_innerProd_sharp {Ω 𝕜 E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {y : ℝ → Ω → E}
    (hy : IsContLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanCont μ y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {z : Ω → E} (hz : StronglyMeasurable[ℱ s] z)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p⁻¹ + q⁻¹ = 1)
    (hz_mem : MemLp z (ENNReal.ofReal q) μ) :
    ‖∫ ω, ⟪y t ω, z ω⟫_𝕜 ∂μ‖ ≤ contMixingCoeff μ ℱplus y p (t - s) * lpNorm μ q z := by
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 :=
    holderTriple_ofReal_one hp hq hpq
  have ht : 0 ≤ t := hs.trans hst
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hy_mem : MemLp (y t) (ENNReal.ofReal p) μ := memLp_of_isContLMixing hy hp ht
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have _hy_int : Integrable (y t) μ :=
    memLp_one_iff_integrable.mp (hy_mem.mono_exponent hp1)
  have hz_int : Integrable z μ :=
    memLp_one_iff_integrable.mp (hz_mem.mono_exponent hq1)
  let c : Ω → E := μ[y t | ℱplus s]
  let e : Ω → E := fun ω ↦ y t ω - c ω
  have hc_mem : MemLp c (ENNReal.ofReal p) μ := MemLp.condExp hp1 hy_mem
  have he_mem : MemLp e (ENNReal.ofReal p) μ := hy_mem.sub hc_mem
  let B : E →L[ℝ] E →L[ℝ] 𝕜 := (isBoundedBilinearMap_inner (𝕜 := 𝕜) (E := E)).toContinuousLinearMap
  have hez_int : Integrable (fun ω ↦ ⟪e ω, z ω⟫_𝕜) μ := by
    have hmem : MemLp (fun ω ↦ B (e ω) (z ω)) 1 μ :=
      he_mem.of_bilin (fun a b ↦ B a b) ‖B‖₊ hz_mem B.continuous₂
        (Filter.Eventually.of_forall fun ω ↦ by
          simpa [← NNReal.coe_le_coe] using B.le_opNorm₂ (e ω) (z ω))
    exact memLp_one_iff_integrable.mp hmem
  have hcz_int : Integrable (fun ω ↦ ⟪c ω, z ω⟫_𝕜) μ := by
    have hmem : MemLp (fun ω ↦ B (c ω) (z ω)) 1 μ :=
      hc_mem.of_bilin (fun a b ↦ B a b) ‖B‖₊ hz_mem B.continuous₂
        (Filter.Eventually.of_forall fun ω ↦ by
          simpa [← NNReal.coe_le_coe] using B.le_opNorm₂ (c ω) (z ω))
    exact memLp_one_iff_integrable.mp hmem
  have hcz_zero : ∫ ω, ⟪c ω, z ω⟫_𝕜 ∂μ = 0 := by
    let _mE : MeasurableSpace E := borel E
    have _hbE : BorelSpace E := ⟨rfl⟩
    have hc_meas : Measurable[ℱplus s] c := stronglyMeasurable_condExp.measurable
    have hz_meas : Measurable[ℱ s] z := hz.measurable
    have h_indep_m : Indep (ℱplus s) (ℱ s) μ := (hy.pastFuture.indep s hs).symm
    have h_indep_cz : c ⟂ᵢ[μ] z := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right
        (indep_of_indep_of_le_left h_indep_m (measurable_iff_comap_le.mp hc_meas))
        (measurable_iff_comap_le.mp hz_meas)
    have hc_int : Integrable c μ := integrable_condExp
    have h_eq : ∫ ω, ⟪c ω, z ω⟫_𝕜 ∂μ = ⟪∫ ω, c ω ∂μ, ∫ ω, z ω ∂μ⟫_𝕜 :=
      h_indep_cz.integral_bilin hc_int hz_int B
    have hc_mean : ∫ ω, c ω ∂μ = 0 := by
      rw [integral_condExp (hy.pastFuture.le_future s hs), isZeroMeanCont_iff.mp hzero t ht]
    rw [h_eq, hc_mean, inner_zero_left]
  have hsplit : (fun ω ↦ ⟪y t ω, z ω⟫_𝕜) = fun ω ↦ ⟪e ω, z ω⟫_𝕜 + ⟪c ω, z ω⟫_𝕜 := by
    ext ω
    calc ⟪y t ω, z ω⟫_𝕜
        = ⟪(y t ω - c ω) + c ω, z ω⟫_𝕜 := by rw [sub_add_cancel]
      _ = ⟪e ω, z ω⟫_𝕜 + ⟪c ω, z ω⟫_𝕜 := inner_add_left _ _ _
  have hnorm_eq : ‖∫ ω, ⟪y t ω, z ω⟫_𝕜 ∂μ‖ = ‖∫ ω, ⟪e ω, z ω⟫_𝕜 ∂μ‖ := by
    rw [hsplit, integral_add hez_int hcz_int, hcz_zero, add_zero]
  have hez_lp : eLpNorm (fun ω ↦ ⟪e ω, z ω⟫_𝕜) 1 μ ≤
      eLpNorm e (ENNReal.ofReal p) μ * eLpNorm z (ENNReal.ofReal q) μ := by
    have hnorm_le : ∀ ω, ‖⟪e ω, z ω⟫_𝕜‖ ≤ (1 : ℝ≥0) * ‖e ω‖ * ‖z ω‖ := fun ω ↦ by
      simpa using norm_inner_le_norm (𝕜 := 𝕜) (e ω) (z ω)
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a b : E ↦ ⟪a, b⟫_𝕜) 1
      continuous_inner he_mem.aestronglyMeasurable hz_mem.aestronglyMeasurable
      (Filter.Eventually.of_forall hnorm_le)
  have hint_le : ‖∫ ω, ⟪e ω, z ω⟫_𝕜 ∂μ‖ ≤ lpNorm μ p e * lpNorm μ q z := by
    have h_l1 : ENNReal.ofReal ‖∫ ω, ⟪e ω, z ω⟫_𝕜 ∂μ‖ ≤
        eLpNorm (fun ω ↦ ⟪e ω, z ω⟫_𝕜) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hez_int.aestronglyMeasurable]
      calc ENNReal.ofReal ‖∫ ω, ⟪e ω, z ω⟫_𝕜 ∂μ‖
          ≤ ENNReal.ofReal (∫ ω, ‖⟪e ω, z ω⟫_𝕜‖ ∂μ) :=
            ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
        _ = ∫⁻ ω, ‖⟪e ω, z ω⟫_𝕜‖ₑ ∂μ := by
            rw [ofReal_integral_norm_eq_lintegral_eNorm hez_int]
    have h_fin1 : eLpNorm e (ENNReal.ofReal p) μ ≠ ⊤ := he_mem.eLpNorm_lt_top.ne
    have h_fin2 : eLpNorm z (ENNReal.ofReal q) μ ≠ ⊤ := hz_mem.eLpNorm_lt_top.ne
    have h_toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top h_fin1 h_fin2) (h_l1.trans hez_lp)
    rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul, ← lpNorm_def, ← lpNorm_def]
      at h_toReal
    exact h_toReal
  have he_le : lpNorm μ p e ≤ contMixingCoeff μ ℱplus y p (t - s) := by
    simpa [e, c, sub_sub_cancel] using
      lpNorm_sub_condExp_le_contMixingCoeff hy hp hts (sub_le_self t hs)
  rw [hnorm_eq]
  exact hint_le.trans (mul_le_mul_of_nonneg_right he_le (lpNorm_nonneg μ q z))

/-- Inner-product mixing inequality (`lem:innerProd` in `arXiv:2410.02951v2`):
`‖∫ ω, ⟪y t ω, z ω⟫_𝕜 ∂μ‖ ≤ 2 * contMixingCoeff μ ℱplus y p (t - s) * lpNorm μ q z`. -/
theorem lem_innerProd {Ω 𝕜 E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {y : ℝ → Ω → E}
    (hy : IsContLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanCont μ y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {z : Ω → E} (hz : StronglyMeasurable[ℱ s] z)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p⁻¹ + q⁻¹ = 1)
    (hz_mem : MemLp z (ENNReal.ofReal q) μ) :
    ‖∫ ω, ⟪y t ω, z ω⟫_𝕜 ∂μ‖ ≤ 2 * contMixingCoeff μ ℱplus y p (t - s) * lpNorm μ q z := by
  have hsharp := lem_innerProd_sharp (𝕜 := 𝕜) hy hzero hs hst hz hp hq hpq hz_mem
  have hnonneg : 0 ≤ contMixingCoeff μ ℱplus y p (t - s) * lpNorm μ q z :=
    mul_nonneg (contMixingCoeff_nonneg μ ℱplus y p (t - s)) (lpNorm_nonneg μ q z)
  linarith

/-- Variant of `lem_innerProd_sharp` where `z` is a.e. equal to an `ℱ s`-strongly measurable
process `z'`. -/
lemma lem_innerProd_sharp_ae {Ω 𝕜 E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {y : ℝ → Ω → E}
    (hy : IsContLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanCont μ y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {z z' : Ω → E} (hzz' : z =ᵐ[μ] z')
    (hz' : StronglyMeasurable[ℱ s] z')
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p⁻¹ + q⁻¹ = 1)
    (hz_mem : MemLp z (ENNReal.ofReal q) μ) :
    ‖∫ ω, ⟪y t ω, z ω⟫_𝕜 ∂μ‖ ≤ contMixingCoeff μ ℱplus y p (t - s) * lpNorm μ q z := by
  have hz'_mem : MemLp z' (ENNReal.ofReal q) μ := hz_mem.ae_eq hzz'
  have hint_eq : ∫ ω, ⟪y t ω, z ω⟫_𝕜 ∂μ = ∫ ω, ⟪y t ω, z' ω⟫_𝕜 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hzz'] with ω hω
    rw [hω]
  have hlp_eq : lpNorm μ q z = lpNorm μ q z' := by
    rw [lpNorm_def, lpNorm_def, eLpNorm_congr_ae hzz']
  rw [hint_eq, hlp_eq]
  exact lem_innerProd_sharp hy hzero hs hst hz' hp hq hpq hz'_mem

end InnerProdLemma

section RegularityAndAdaptedness

/-- Square-integrability of `‖f ·‖ ^ 2` on `[0, T]` implies integrability of `f` on `[0, T]`. -/
lemma integrableOn_of_sq_integrableOn {f : ℝ → ℂ} {T : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T)) :
    IntegrableOn f (Set.Icc 0 T) := by
  have hbound : IntegrableOn (fun t ↦ 1 + ‖f t‖ ^ 2) (Set.Icc 0 T) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hf_sq
  refine hbound.mono' hf_meas (Filter.Eventually.of_forall fun t ↦ ?_)
  have hn : 0 ≤ ‖f t‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖f t‖ - 1)]

/-- Product integrability of `(t, ω) ↦ f t • u t ω` on `[0, T] × Ω`. -/
lemma integrable_uncurry_smul {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) {f : ℝ → ℂ} {T : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T)) :
    Integrable (fun p : ℝ × Ω ↦ f p.1 • u p.1 p.2)
      ((volume.restrict (Set.Icc 0 T)).prod μ) := by
  have hf_int := integrableOn_of_sq_integrableOn hf_meas hf_sq
  have hf_prod : AEStronglyMeasurable (fun p : ℝ × Ω ↦ f p.1)
      ((volume.restrict (Set.Icc 0 T)).prod μ) :=
    hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hu_prod : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Icc 0 T)).prod μ) :=
    hu.jointMeasurable.mono_measure
      (Measure.prod_mono (Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl) le_rfl)
  have haesm : AEStronglyMeasurable (fun p : ℝ × Ω ↦ f p.1 • u p.1 p.2)
      ((volume.restrict (Set.Icc 0 T)).prod μ) := hf_prod.smul hu_prod
  refine ⟨haesm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ haesm.eNorm]
  have hm1 : contMomentBoundENN μ u 1 < ⊤ := isContMBounded_iff.mp hu.mBounded 1 le_rfl
  calc ∫⁻ t in Set.Icc 0 T, ∫⁻ ω, ‖f t • u t ω‖ₑ ∂μ
      ≤ ∫⁻ t in Set.Icc 0 T, ‖f t‖ₑ * contMomentBoundENN μ u 1 := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hu1 : ∫⁻ ω, ‖u t ω‖ₑ ∂μ ≤ contMomentBoundENN μ u 1 := by
          have hmem := memLp_of_isContLMixing hu le_rfl ht.1
          rw [← eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable, ← ENNReal.ofReal_one,
            contMomentBoundENN_def]
          exact le_iSup (fun s : Set.Ici (0 : ℝ) ↦ eLpNorm (u s.1) (ENNReal.ofReal 1) μ)
            ⟨t, ht.1⟩
        calc ∫⁻ ω, ‖f t • u t ω‖ₑ ∂μ
            = ∫⁻ ω, ‖f t‖ₑ * ‖u t ω‖ₑ ∂μ := by simp_rw [eNorm_smul]
          _ = ‖f t‖ₑ * ∫⁻ ω, ‖u t ω‖ₑ ∂μ := lintegral_const_mul'' _ ((memLp_of_isContLMixing
              hu le_rfl ht.1).aestronglyMeasurable.eNorm)
          _ ≤ ‖f t‖ₑ * contMomentBoundENN μ u 1 := by gcongr
    _ = contMomentBoundENN μ u 1 * ∫⁻ t in Set.Icc 0 T, ‖f t‖ₑ ∂volume := by
        simp_rw [mul_comm ‖f _‖ₑ (contMomentBoundENN μ u 1)]
        exact lintegral_const_mul'' _ hf_meas.eNorm
    _ < ⊤ := ENNReal.mul_lt_top hm1 hf_int.hasFiniteIntegral

/-- Almost every sample path `t ↦ f t • u t ω` is integrable on `[0, T]`. -/
lemma integrableOn_integral_smul_slice {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) {f : ℝ → ℂ} {T : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T)) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun t ↦ f t • u t ω) (Set.Icc 0 T) :=
  (integrable_uncurry_smul hu hf_meas hf_sq).prod_left_ae

/-- Almost every sample path `s ↦ u s ω` is `AEStronglyMeasurable` on `[0, T]`. -/
lemma ae_aestronglyMeasurable_slice {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) {T : ℝ} :
    ∀ᵐ ω ∂μ, AEStronglyMeasurable (fun s ↦ u s ω) (volume.restrict (Set.Icc 0 T)) := by
  have hprod : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Icc 0 T)).prod μ) :=
    hu.jointMeasurable.mono_measure
      (Measure.prod_mono (Measure.restrict_mono Set.Icc_subset_Ici_self le_rfl) le_rfl)
  have hswap : AEStronglyMeasurable (fun p : Ω × ℝ ↦ u p.2 p.1)
      (μ.prod (volume.restrict (Set.Icc 0 T))) := hprod.prod_swap
  filter_upwards [Measure.ae_ae_of_ae_prod hswap.ae_eq_mk.symm] with ω hω
  have hsm : StronglyMeasurable (fun s ↦ hswap.mk _ (ω, s)) :=
    hswap.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left
  exact hsm.aestronglyMeasurable.congr hω

/-- Uniform `eLpNorm` bound for `ω ↦ ∫ s in 0..t, f s • u s ω` on `[0, T]`. -/
lemma eLpNorm_integral_smul_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) {f : ℝ → ℂ} {m T : ℝ}
    (hm : 1 ≤ m)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    eLpNorm (fun ω ↦ ∫ s in (0 : ℝ)..t, f s • u s ω) (ENNReal.ofReal (2 * m)) μ ≤
      eLpNorm f 2 (volume.restrict (Set.Icc 0 T)) *
        (ENNReal.ofReal T) ^ (1 / (2 : ℝ) - 1 / (2 * m)) *
        (ENNReal.ofReal T) ^ (1 / (2 * m)) * contMomentBoundENN μ u (2 * m) := by
  have hint_prod := integrable_uncurry_smul hu hf_meas hf_sq
  have hsub : Set.Ioc 0 t ⊆ Set.Icc 0 T :=
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right htT)
  have hint_ioc : Integrable (fun p : ℝ × Ω ↦ f p.1 • u p.1 p.2)
      ((volume.restrict (Set.Ioc 0 t)).prod μ) :=
    hint_prod.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  have haesm_x : AEStronglyMeasurable (fun ω ↦ ∫ s in (0 : ℝ)..t, f s • u s ω) μ := by
    have heq : (fun ω ↦ ∫ s in (0 : ℝ)..t, f s • u s ω) =
        fun ω ↦ ∫ s in Set.Ioc 0 t, f s • u s ω := by
      ext ω; exact intervalIntegral.integral_of_le ht0
    rw [heq]
    exact hint_ioc.integral_prod_right.aestronglyMeasurable
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * m) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hp0 : (0 : ℝ) < 2 * m := by linarith
  have hp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * m) := ENNReal.ofReal_pos.mpr hp0
  have h2m_ne : ENNReal.ofReal (2 * m) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_eLpNorm' hp_pos.ne' h2m_ne haesm_x, ENNReal.toReal_ofReal hp0.le]
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have hν_fin : ν Set.univ ≤ ENNReal.ofReal T := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_le_ofReal htT
  have h_rpow_pos : 0 ≤ 1 / (2 : ℝ) - 1 / (2 * m) := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le zero_lt_two (by linarith)
  let C_T : ℝ≥0∞ := eLpNorm f 2 (volume.restrict (Set.Icc 0 T)) *
    (ENNReal.ofReal T) ^ (1 / (2 : ℝ) - 1 / (2 * m))
  have hae_u : ∀ᵐ ω ∂μ, AEStronglyMeasurable (fun s ↦ u s ω) ν := by
    filter_upwards [ae_aestronglyMeasurable_slice hu] with ω hω
    exact hω.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hf_meas_ν : AEStronglyMeasurable f ν :=
    hf_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h_ptwise : ∀ᵐ ω ∂μ, ‖∫ s in (0 : ℝ)..t, f s • u s ω‖ₑ ≤
      C_T * eLpNorm (fun s ↦ u s ω) (ENNReal.ofReal (2 * m)) ν := by
    filter_upwards [hae_u] with ω hω
    rw [intervalIntegral.integral_of_le ht0]
    have hsmul_meas : AEStronglyMeasurable (fun s ↦ f s • u s ω) ν := hf_meas_ν.smul hω
    calc ‖∫ s in Set.Ioc 0 t, f s • u s ω‖ₑ
        ≤ ∫⁻ s in Set.Ioc 0 t, ‖f s • u s ω‖ₑ ∂volume :=
          eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm (fun s ↦ f s • u s ω) 1 ν :=
          (eLpNorm_one_eq_lintegral_eNorm hsmul_meas).symm
      _ ≤ eLpNorm f 2 ν * eLpNorm (fun s ↦ u s ω) 2 ν :=
          eLpNorm_smul_le_mul_eLpNorm_of_pos zero_lt_one
      _ ≤ eLpNorm f 2 (volume.restrict (Set.Icc 0 T)) *
            (eLpNorm (fun s ↦ u s ω) (ENNReal.ofReal (2 * m)) ν *
              (ν Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal (2 * m)).toReal)) := by
          refine mul_le_mul' (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)) ?_
          exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp2 two_pos
      _ ≤ eLpNorm f 2 (volume.restrict (Set.Icc 0 T)) *
            (eLpNorm (fun s ↦ u s ω) (ENNReal.ofReal (2 * m)) ν *
              (ENNReal.ofReal T) ^ (1 / (2 : ℝ) - 1 / (2 * m))) := by
          rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hp0.le]
          gcongr
      _ = C_T * eLpNorm (fun s ↦ u s ω) (ENNReal.ofReal (2 * m)) ν := by
          simp only [C_T]; ring
  have h_rpow_ae : ∀ᵐ ω ∂μ, ‖∫ s in (0 : ℝ)..t, f s • u s ω‖ₑ ^ (2 * m) ≤
      C_T ^ (2 * m) * ∫⁻ s in Set.Ioc 0 t, ‖u s ω‖ₑ ^ (2 * m) ∂volume := by
    filter_upwards [h_ptwise, hae_u] with ω hle hω
    calc ‖∫ s in (0 : ℝ)..t, f s • u s ω‖ₑ ^ (2 * m)
        ≤ (C_T * eLpNorm (fun s ↦ u s ω) (ENNReal.ofReal (2 * m)) ν) ^ (2 * m) :=
          ENNReal.rpow_le_rpow hle hp0.le
      _ = C_T ^ (2 * m) * (eLpNorm (fun s ↦ u s ω) (ENNReal.ofReal (2 * m)) ν) ^ (2 * m) :=
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ = C_T ^ (2 * m) * ∫⁻ s in Set.Ioc 0 t, ‖u s ω‖ₑ ^ (2 * m) ∂volume := by
          congr 1
          rw [eLpNorm_eq_eLpNorm' hp_pos.ne' h2m_ne hω, ENNReal.toReal_ofReal hp0.le,
            lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp0]
  have hu_joint_ioc : AEStronglyMeasurable (Function.uncurry u) (ν.prod μ) :=
    hu.jointMeasurable.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (hsub.trans Set.Icc_subset_Ici_self) le_rfl) le_rfl)
  have h_tonelli : ∫⁻ ω, ∫⁻ s, ‖u s ω‖ₑ ^ (2 * m) ∂ν ∂μ ≤
      ENNReal.ofReal T * (contMomentBoundENN μ u (2 * m)) ^ (2 * m) := by
    calc ∫⁻ ω, ∫⁻ s, ‖u s ω‖ₑ ^ (2 * m) ∂ν ∂μ
        = ∫⁻ p : ℝ × Ω, ‖u p.1 p.2‖ₑ ^ (2 * m) ∂(ν.prod μ) :=
          (lintegral_prod_symm (fun p : ℝ × Ω ↦ ‖u p.1 p.2‖ₑ ^ (2 * m))
            (hu_joint_ioc.eNorm.pow_const _)).symm
      _ = ∫⁻ s, ∫⁻ ω, ‖u s ω‖ₑ ^ (2 * m) ∂μ ∂ν :=
          lintegral_prod (fun p : ℝ × Ω ↦ ‖u p.1 p.2‖ₑ ^ (2 * m))
            (hu_joint_ioc.eNorm.pow_const _)
      _ ≤ ∫⁻ _, (contMomentBoundENN μ u (2 * m)) ^ (2 * m) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs_aem : AEStronglyMeasurable (u s) μ :=
            ((hu.adapted s hs.1.le).mono (hu.pastFuture.le_past s hs.1.le)).aestronglyMeasurable
          have h_eq_p : (2 * m) = (ENNReal.ofReal (2 * m)).toReal :=
            (ENNReal.toReal_ofReal hp0.le).symm
          rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp0]
          calc eLpNorm' (u s) (2 * m) μ ^ (2 * m)
              = eLpNorm (u s) (ENNReal.ofReal (2 * m)) μ ^ (2 * m) := by
                rw [eLpNorm_eq_eLpNorm' hp_pos.ne' h2m_ne hs_aem, ENNReal.toReal_ofReal hp0.le]
            _ ≤ contMomentBoundENN μ u (2 * m) ^ (2 * m) := by
                refine ENNReal.rpow_le_rpow ?_ hp0.le
                rw [contMomentBoundENN_def]
                exact le_iSup (fun r : Set.Ici (0 : ℝ) ↦ eLpNorm (u r.1) (ENNReal.ofReal (2 * m)) μ)
                  ⟨s, hs.1.le⟩
      _ = ν Set.univ * (contMomentBoundENN μ u (2 * m)) ^ (2 * m) := by
          rw [lintegral_const, mul_comm]
      _ ≤ ENNReal.ofReal T * (contMomentBoundENN μ u (2 * m)) ^ (2 * m) := by gcongr
  calc eLpNorm' (fun ω ↦ ∫ s in (0 : ℝ)..t, f s • u s ω) (2 * m) μ
      = (∫⁻ ω, ‖∫ s in (0 : ℝ)..t, f s • u s ω‖ₑ ^ (2 * m) ∂μ) ^ (1 / (2 * m)) := by
        rw [eLpNorm', one_div]
    _ ≤ (C_T ^ (2 * m) * ∫⁻ ω, ∫⁻ s, ‖u s ω‖ₑ ^ (2 * m) ∂ν ∂μ) ^ (1 / (2 * m)) := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        calc ∫⁻ ω, ‖∫ s in (0 : ℝ)..t, f s • u s ω‖ₑ ^ (2 * m) ∂μ
            ≤ ∫⁻ ω, C_T ^ (2 * m) * ∫⁻ s, ‖u s ω‖ₑ ^ (2 * m) ∂ν ∂μ :=
              lintegral_mono_ae h_rpow_ae
          _ = C_T ^ (2 * m) * ∫⁻ ω, ∫⁻ s, ‖u s ω‖ₑ ^ (2 * m) ∂ν ∂μ := by
              refine lintegral_const_mul'' _ ?_
              have : AEMeasurable (fun p : Ω × ℝ ↦ ‖u p.2 p.1‖ₑ ^ (2 * m)) (μ.prod ν) :=
                (hu_joint_ioc.eNorm.pow_const _).comp_quasiMeasurePreserving
                  Measure.measurePreserving_swap.quasiMeasurePreserving
              exact this.lintegral_prod_right'
    _ ≤ (C_T ^ (2 * m) * (ENNReal.ofReal T * (contMomentBoundENN μ u (2 * m)) ^ (2 * m))) ^
          (1 / (2 * m)) := by gcongr
    _ = C_T * (ENNReal.ofReal T) ^ (1 / (2 * m)) * contMomentBoundENN μ u (2 * m) := by
        have hC : (C_T ^ (2 * m)) ^ (1 / (2 * m)) = C_T := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
        have hmul1 : (C_T ^ (2 * m) * (ENNReal.ofReal T * contMomentBoundENN μ u (2 * m) ^
            (2 * m))) ^ (1 / (2 * m)) = (C_T ^ (2 * m)) ^ (1 / (2 * m)) *
            (ENNReal.ofReal T * contMomentBoundENN μ u (2 * m) ^ (2 * m)) ^ (1 / (2 * m)) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        rw [hmul1, hC, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
        ring

/-- For `t ∈ [0, T]`, the stochastic integral `ω ↦ ∫ s in 0..t, f s • u s ω` belongs to
`L^{2m}(μ)`. -/
lemma integral_smul_memLp {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) {f : ℝ → ℂ} {m T : ℝ}
    (hm : 1 ≤ m)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    MemLp (fun ω ↦ ∫ s in (0 : ℝ)..t, f s • u s ω) (ENNReal.ofReal (2 * m)) μ := by
  rw [memLp_iff]
  refine (eLpNorm_integral_smul_le hu hm hf_meas hf_sq ht0 htT).trans_lt ?_
  have hf_2 : eLpNorm f 2 (volume.restrict (Set.Icc 0 T)) < ⊤ := by
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf_meas, eLpNorm',
      ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hfin : (∫⁻ s in Set.Icc 0 T, ‖f s‖ₑ ^ (2 : ℝ)) < ⊤ := by
      calc ∫⁻ s in Set.Icc 0 T, ‖f s‖ₑ ^ (2 : ℝ)
          = ∫⁻ s in Set.Icc 0 T, ‖‖f s‖ ^ 2‖ₑ := by
            refine setLIntegral_congr_fun measurableSet_Icc (fun s _ ↦ ?_)
            rw [← eNorm_norm (f s), Real.eNorm_eq_ofReal (norm_nonneg _),
              ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
              ← Real.eNorm_eq_ofReal (sq_nonneg _)]
        _ < ⊤ := hf_sq.hasFiniteIntegral
    exact hfin.ne
  have hm_lt : contMomentBoundENN μ u (2 * m) < ⊤ :=
    isContMBounded_iff.mp hu.mBounded (2 * m) (by linarith)
  have h1 : (ENNReal.ofReal T) ^ (1 / (2 : ℝ) - 1 / (2 * m)) < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg
    · rw [sub_nonneg]; exact one_div_le_one_div_of_le zero_lt_two (by linarith)
    · exact ENNReal.ofReal_ne_top
  have h2 : (ENNReal.ofReal T) ^ (1 / (2 * m)) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hf_2 h1) h2) hm_lt

/-- For `t ∈ [0, T]`, the stochastic integral `ω ↦ ∫ s in 0..t, f s • u s ω` is a.e. equal to
its conditional expectation given `ℱ t`, and is therefore `AEStronglyMeasurable[ℱ t]`. -/
lemma integral_smul_ae_eq_condExp {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {ℱ ℱplus : ℝ → MeasurableSpace Ω} {u : ℝ → Ω → E}
    (hu : IsContLMixing μ ℱ ℱplus u) {f : ℝ → ℂ} {T : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 T)))
    (hf_sq : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc 0 T))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (fun ω ↦ ∫ s in (0 : ℝ)..t, f s • u s ω) =ᵐ[μ]
      μ[fun ω ↦ ∫ s in (0 : ℝ)..t, f s • u s ω | ℱ t] := by
  let x : Ω → E := fun ω ↦ ∫ s in (0 : ℝ)..t, f s • u s ω
  let c : Ω → E := μ[x | ℱ t]
  let φ : Ω → E := fun ω ↦ x ω - c ω
  have hx_mem : MemLp x 2 μ := by
    simpa using integral_smul_memLp hu le_rfl hf_meas hf_sq ht0 htT
  have hx_int : Integrable x μ := memLp_one_iff_integrable.mp (hx_mem.mono_exponent one_le_two)
  have hc_mem : MemLp c 2 μ := MemLp.condExp one_le_two hx_mem
  have hφ_mem : MemLp φ 2 μ := hx_mem.sub hc_mem
  have hφ_int : Integrable φ μ := memLp_one_iff_integrable.mp (hφ_mem.mono_exponent one_le_two)
  have hc_int : Integrable c μ := integrable_condExp (f := x) (m := ℱ t)
  have hφ_condExp : μ[φ | ℱ t] =ᵐ[μ] 0 := by
    refine (condExp_sub hx_int hc_int (ℱ t)).trans ?_
    filter_upwards
      [condExp_condExp_of_le (f := x) (le_rfl : ℱ t ≤ ℱ t) (hu.pastFuture.le_past t ht0)]
      with ω hω
    simp [c, hω]
  let B : E →L[ℝ] E →L[ℝ] ℂ :=
    (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := E)).toContinuousLinearMap
  have h221 : ENNReal.HolderTriple 2 2 1 := by
    simpa using holderTriple_ofReal_one one_le_two one_le_two (by norm_num)
  have h_ortho : ∀ (g : Ω → E), StronglyMeasurable[ℱ t] g → MemLp g 2 μ →
      ∫ ω, ⟪g ω, φ ω⟫_ℂ ∂μ = 0 := by
    intro g hg hg_mem
    have hgφ_int : Integrable (fun ω ↦ ⟪g ω, φ ω⟫_ℂ) μ :=
      memLp_one_iff_integrable.mp <| hg_mem.of_bilin (fun a b ↦ B a b) ‖B‖₊ hφ_mem
        B.continuous₂ (Filter.Eventually.of_forall fun ω ↦ B.le_opNorm₂ (g ω) (φ ω))
    have hpull := condExp_bilin_of_stronglyMeasurable_left B hg hgφ_int hφ_int
    calc ∫ ω, ⟪g ω, φ ω⟫_ℂ ∂μ
        = ∫ ω, (μ[fun ω ↦ ⟪g ω, φ ω⟫_ℂ | ℱ t]) ω ∂μ :=
          (integral_condExp (hu.pastFuture.le_past t ht0)).symm
      _ = ∫ ω, B (g ω) (μ[φ | ℱ t] ω) ∂μ := integral_congr_ae hpull
      _ = ∫ ω, (0 : ℂ) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hφ_condExp] with ω hω
          simp [hω]
      _ = 0 := by simp
  have hc_ortho : ∫ ω, ⟪c ω, φ ω⟫_ℂ ∂μ = 0 := h_ortho c stronglyMeasurable_condExp hc_mem
  have hx_ortho : ∫ ω, ⟪x ω, φ ω⟫_ℂ ∂μ = 0 := by
    have hsub : Set.Ioc 0 t ⊆ Set.Icc 0 T :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right htT)
    have hf_int_ioc : IntegrableOn f (Set.Ioc 0 t) :=
      (integrableOn_of_sq_integrableOn hf_meas hf_sq).mono_set hsub
    have hint_smul : Integrable (fun p : ℝ × Ω ↦ f p.1 • u p.1 p.2)
        ((volume.restrict (Set.Ioc 0 t)).prod μ) :=
      (integrable_uncurry_smul hu hf_meas hf_sq).mono_measure
        (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    have h_inner_int : Integrable (fun p : ℝ × Ω ↦ ⟪f p.1 • u p.1 p.2, φ p.2⟫_ℂ)
        ((volume.restrict (Set.Ioc 0 t)).prod μ) := by
      have haesm : AEStronglyMeasurable (fun p : ℝ × Ω ↦ ⟪f p.1 • u p.1 p.2, φ p.2⟫_ℂ)
          ((volume.restrict (Set.Ioc 0 t)).prod μ) :=
        continuous_inner.comp_aestronglyMeasurable₂ hint_smul.aestronglyMeasurable
          (hφ_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      refine ⟨haesm, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ haesm.eNorm]
      have hm2 : contMomentBoundENN μ u 2 < ⊤ := isContMBounded_iff.mp hu.mBounded 2 one_le_two
      calc ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, ‖⟪f s • u s ω, φ ω⟫_ℂ‖ₑ ∂μ
          ≤ ∫⁻ s in Set.Ioc 0 t, ‖f s‖ₑ * (contMomentBoundENN μ u 2 * eLpNorm φ 2 μ) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hu2 : MemLp (u s) 2 μ := by
              simpa using memLp_of_isContLMixing hu one_le_two hs.1.le
            have haesm_in : AEStronglyMeasurable (fun ω ↦ ⟪f s • u s ω, φ ω⟫_ℂ) μ :=
              continuous_inner.comp_aestronglyMeasurable₂
                (hu2.aestronglyMeasurable.const_smul (f s)) hφ_mem.aestronglyMeasurable
            calc ∫⁻ ω, ‖⟪f s • u s ω, φ ω⟫_ℂ‖ₑ ∂μ
                = eLpNorm (fun ω ↦ ⟪f s • u s ω, φ ω⟫_ℂ) 1 μ :=
                  (eLpNorm_one_eq_lintegral_eNorm haesm_in).symm
              _ ≤ (1 : ℝ≥0) * eLpNorm (fun ω ↦ f s • u s ω) 2 μ * eLpNorm φ 2 μ :=
                  eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
                    (fun a b : E ↦ ⟪a, b⟫_ℂ) 1 continuous_inner
                    (Filter.Eventually.of_forall fun ω ↦ by
                      simpa using norm_inner_le_norm (𝕜 := ℂ) (f s • u s ω) (φ ω))
                    zero_lt_one
              _ = eLpNorm (fun ω ↦ f s • u s ω) 2 μ * eLpNorm φ 2 μ := by simp
              _ ≤ (‖f s‖ₑ * eLpNorm (u s) 2 μ) * eLpNorm φ 2 μ := by
                  gcongr
                  exact eLpNorm_const_smul_le (c := f s) (f := u s)
              _ ≤ ‖f s‖ₑ * (contMomentBoundENN μ u 2 * eLpNorm φ 2 μ) := by
                  rw [mul_assoc]
                  gcongr
                  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, contMomentBoundENN_def]
                  exact le_iSup (fun r : Set.Ici (0 : ℝ) ↦ eLpNorm (u r.1) (ENNReal.ofReal 2) μ)
                    ⟨s, hs.1.le⟩
        _ = (contMomentBoundENN μ u 2 * eLpNorm φ 2 μ) * ∫⁻ s in Set.Ioc 0 t, ‖f s‖ₑ ∂volume := by
            simp_rw [mul_comm ‖f _‖ₑ (contMomentBoundENN μ u 2 * eLpNorm φ 2 μ)]
            exact lintegral_const_mul'' _ hf_int_ioc.aestronglyMeasurable.eNorm
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hm2 hφ_mem.eLpNorm_lt_top)
            hf_int_ioc.hasFiniteIntegral
    have h_fubini : ∫ ω, (∫ s in Set.Ioc 0 t, ⟪f s • u s ω, φ ω⟫_ℂ) ∂μ =
        ∫ s in Set.Ioc 0 t, ∫ ω, ⟪f s • u s ω, φ ω⟫_ℂ ∂μ :=
      (integral_integral_swap h_inner_int).symm
    have h_ae_comm : ∀ᵐ ω ∂μ, ⟪x ω, φ ω⟫_ℂ = ∫ s in Set.Ioc 0 t, ⟪f s • u s ω, φ ω⟫_ℂ := by
      filter_upwards [hint_smul.prod_left_ae] with ω hω
      have h_eq := (B.flip (φ ω)).integral_comp_comm hω
      simpa [x, intervalIntegral.integral_of_le ht0, B] using h_eq.symm
    have h_slice_zero : ∀ s ∈ Set.Ioc 0 t, ∫ ω, ⟪f s • u s ω, φ ω⟫_ℂ ∂μ = 0 := by
      intro s hs
      have h_sm : StronglyMeasurable[ℱ t] (fun ω ↦ f s • u s ω) :=
        ((hu.adapted s hs.1.le).mono (hu.pastFuture.mono_past hs.1.le hs.2)).const_smul (f s)
      have h_m2 : MemLp (fun ω ↦ f s • u s ω) 2 μ := by
        have hu2 : MemLp (u s) 2 μ := by
          simpa using memLp_of_isContLMixing hu one_le_two hs.1.le
        exact hu2.const_smul (f s)
      exact h_ortho _ h_sm h_m2
    calc ∫ ω, ⟪x ω, φ ω⟫_ℂ ∂μ
        = ∫ ω, (∫ s in Set.Ioc 0 t, ⟪f s • u s ω, φ ω⟫_ℂ) ∂μ := integral_congr_ae h_ae_comm
      _ = ∫ s in Set.Ioc 0 t, ∫ ω, ⟪f s • u s ω, φ ω⟫_ℂ ∂μ := h_fubini
      _ = ∫ s in Set.Ioc 0 t, (0 : ℂ) := setIntegral_congr_fun measurableSet_Ioc h_slice_zero
      _ = 0 := by simp
  have hφφ_int : Integrable (fun ω ↦ ⟪φ ω, φ ω⟫_ℂ) μ :=
    memLp_one_iff_integrable.mp <| hφ_mem.of_bilin (fun a b ↦ B a b) ‖B‖₊ hφ_mem
      B.continuous₂ (Filter.Eventually.of_forall fun ω ↦ B.le_opNorm₂ (φ ω) (φ ω))
  have hφ_sq_zero : ∫ ω, ‖φ ω‖ ^ 2 ∂μ = 0 := by
    have h_cx : Integrable (fun ω ↦ ⟪x ω, φ ω⟫_ℂ) μ :=
      memLp_one_iff_integrable.mp <| hx_mem.of_bilin (fun a b ↦ B a b) ‖B‖₊ hφ_mem
        B.continuous₂ (Filter.Eventually.of_forall fun ω ↦ B.le_opNorm₂ (x ω) (φ ω))
    have h_cc : Integrable (fun ω ↦ ⟪c ω, φ ω⟫_ℂ) μ :=
      memLp_one_iff_integrable.mp <| hc_mem.of_bilin (fun a b ↦ B a b) ‖B‖₊ hφ_mem
        B.continuous₂ (Filter.Eventually.of_forall fun ω ↦ B.le_opNorm₂ (c ω) (φ ω))
    have h_inner_zero : ∫ ω, ⟪φ ω, φ ω⟫_ℂ ∂μ = 0 := by
      have hsplit : (fun ω ↦ ⟪φ ω, φ ω⟫_ℂ) = fun ω ↦ ⟪x ω, φ ω⟫_ℂ - ⟪c ω, φ ω⟫_ℂ := by
        ext ω; exact inner_sub_left _ _ _
      rw [hsplit, integral_sub h_cx h_cc, hx_ortho, hc_ortho, sub_zero]
    have hre := congrArg Complex.re h_inner_zero
    have hre_int : (∫ ω, ⟪φ ω, φ ω⟫_ℂ ∂μ).re = ∫ ω, ‖φ ω‖ ^ 2 ∂μ := by
      change Complex.reCLM (∫ ω, ⟪φ ω, φ ω⟫_ℂ ∂μ) = ∫ ω, ‖φ ω‖ ^ 2 ∂μ
      rw [← Complex.reCLM.integral_comp_comm hφφ_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        inner_self_eq_norm_sq (𝕜 := ℂ) (φ ω))
    rw [hre_int] at hre
    simpa using hre
  have hφ_zero : φ =ᵐ[μ] 0 := by
    have hsq_int : Integrable (fun ω ↦ ‖φ ω‖ ^ 2) μ := by
      have heq : (fun ω ↦ ‖φ ω‖ ^ 2) = fun ω ↦ Complex.reCLM ⟪φ ω, φ ω⟫_ℂ := by
        ext ω; exact (inner_self_eq_norm_sq (𝕜 := ℂ) (φ ω)).symm
      exact heq ▸ Complex.reCLM.integrable_comp hφφ_int
    have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int).mp hφ_sq_zero
    filter_upwards [hae_sq] with ω hω
    simpa [sq_eq_zero_iff, norm_eq_zero] using hω
  filter_upwards [hφ_zero] with ω hω
  exact sub_eq_zero.mp hω

end RegularityAndAdaptedness

section DifferentiableCalculus

/-- Chain-rule integrand `t ↦ Φ' (∫ s in 0..t, v s) (v t)` is integrable on `[0, T]` when `v`
is integrable on `[0, T]` and `Φ'` is continuous. -/
lemma integrableOn_comp_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} (hT : 0 ≤ T) {v : ℝ → E} (hv : IntegrableOn v (Set.Icc 0 T))
    {Φ' : E → E →L[ℝ] F} (hΦ' : Continuous Φ') :
    IntegrableOn (fun t ↦ Φ' (∫ s in (0 : ℝ)..t, v s) (v t)) (Set.Icc 0 T) := by
  let x : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, v s
  have hv_ii : IntervalIntegrable v volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (hv.mono_set Set.Ioc_subset_Icc_self)
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hv_ii (Set.left_mem_uIcc)
  have hΦx_aem : AEStronglyMeasurable (fun t ↦ Φ' (x t)) (volume.restrict (Set.Icc 0 T)) :=
    (hΦ'.comp_continuousOn hx_cont).aestronglyMeasurable measurableSet_Icc
  have haesm : AEStronglyMeasurable (fun t ↦ Φ' (x t) (v t))
      (volume.restrict (Set.Icc 0 T)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_aestronglyMeasurable₂
      hΦx_aem hv.aestronglyMeasurable
  let R : ℝ := ∫ s in Set.Icc 0 T, ‖v s‖
  have hK : IsCompact (Metric.closedBall (0 : E) (R + 1)) := isCompact_closedBall 0 (R + 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ'.continuousOn
  have hx_mem : ∀ t ∈ Set.Icc 0 T, x t ∈ Metric.closedBall (0 : E) (R + 1) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖x t‖ ≤ ∫ s in Set.Ioc 0 t, ‖v s‖ := by
      simpa [x, intervalIntegral.integral_of_le ht.1] using
        intervalIntegral.norm_integral_le_integral_norm ht.1 (f := v) (μ := volume)
    have hmono : ∫ s in Set.Ioc 0 t, ‖v s‖ ≤ R :=
      setIntegral_mono_set hv.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun _ h ↦
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)) h)
    linarith
  refine (hv.norm.const_mul (max C 0)).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  calc ‖Φ' (x t) (v t)‖
      ≤ ‖Φ' (x t)‖ * ‖v t‖ := (Φ' (x t)).le_opNorm (v t)
    _ ≤ max C 0 * ‖v t‖ :=
        mul_le_mul_of_nonneg_right ((hC (x t) (hx_mem t ht)).trans (le_max_left _ _))
          (norm_nonneg _)

/-- Fundamental theorem of calculus for `t ↦ Φ (∫ s in 0..t, v s)` when `v` is integrable on
`[0, T]` and `Φ` is `C¹` with continuous Fréchet derivative `Φ'`. -/
lemma integral_comp_sub_eq_of_integrableOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {T : ℝ} (hT : 0 ≤ T) {v : ℝ → E}
    (hv : IntegrableOn v (Set.Icc 0 T)) {Φ : E → F} {Φ' : E → E →L[ℝ] F}
    (hΦ : ∀ z : E, HasFDerivAt Φ (Φ' z) z) (hΦ' : Continuous Φ')
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    Φ (∫ s in (0 : ℝ)..b, v s) - Φ (∫ s in (0 : ℝ)..a, v s) =
      ∫ t in a..b, Φ' (∫ s in (0 : ℝ)..t, v s) (v t) := by
  let x : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, v s
  let R : ℝ := ∫ s in Set.Icc 0 T, ‖v s‖
  have hR_nonneg : 0 ≤ R := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  let K : Set E := Metric.closedBall (0 : E) (R + 1)
  have hK : IsCompact K := isCompact_closedBall 0 (R + 1)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hΦ'.continuousOn
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_bound : ∀ z ∈ K, ‖Φ' z‖ ≤ C := fun z hz ↦ (hC₀ z hz).trans (le_max_left _ _)
  have hx_bound : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ R := fun t ht ↦ by
    have hnorm : ‖x t‖ ≤ ∫ s in Set.Ioc 0 t, ‖v s‖ := by
      simpa [x, intervalIntegral.integral_of_le ht.1] using
        intervalIntegral.norm_integral_le_integral_norm ht.1 (f := v) (μ := volume)
    exact hnorm.trans (setIntegral_mono_set hv.norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun _ h ↦
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)) h))
  have hx_memK : ∀ t ∈ Set.Icc 0 T, x t ∈ K := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hx_bound t ht]
  have hint_lhs : IntegrableOn (fun t ↦ Φ' (x t) (v t)) (Set.Icc 0 T) :=
    integrableOn_comp_fderiv hT hv hΦ'
  have hsub_ab : Set.Ioc a b ⊆ Set.Icc 0 T :=
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)
  have hii_lhs : IntervalIntegrable (fun t ↦ Φ' (x t) (v t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hint_lhs.mono_set hsub_ab)
  suffices hforall : ∀ δ : ℝ, 0 < δ →
      ‖(Φ (x b) - Φ (x a)) - ∫ t in a..b, Φ' (x t) (v t)‖ ≤ δ by
    have h0 : ‖(Φ (x b) - Φ (x a)) - ∫ t in a..b, Φ' (x t) (v t)‖ ≤ 0 :=
      le_of_forall_pos_le_add fun δ hδ ↦ by simpa using hforall δ hδ
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  intro δ hδ
  have hcont_a := Metric.continuousAt_iff.mp (hΦ (x a)).continuousAt (δ / 4) (by positivity)
  have hcont_b := Metric.continuousAt_iff.mp (hΦ (x b)).continuousAt (δ / 4) (by positivity)
  obtain ⟨ε₁, hε₁, hball_a⟩ := hcont_a
  obtain ⟨ε₂, hε₂, hball_b⟩ := hcont_b
  have huc := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hΦ'.continuousOn)
    (δ / (4 * (R + 1))) (by positivity)
  obtain ⟨ε₃, hε₃, hΦ'_uc⟩ := huc
  let ε : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (min (min (ε₃ / 2) (1 / 2)) (δ / (4 * C)))
  have hε_pos : 0 < ε := by positivity
  have hε_lt₁ : ε < ε₁ :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₁))
  have hε_lt₂ : ε < ε₂ :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε₂))
  have hε_lt₃ : ε < ε₃ :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε₃)))
  have hε_le_one : ε ≤ 1 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (by norm_num)))
  have hε_C : C * ε ≤ δ / 4 := by
    have hle : ε ≤ δ / (4 * C) := (min_le_right _ _).trans (min_le_right _ _)
    calc C * ε ≤ C * (δ / (4 * C)) := mul_le_mul_of_nonneg_left hle hC_pos.le
      _ = δ / 4 := by field_simp [hC_pos.ne']
  obtain ⟨g, hg_sub, hg_int⟩ :=
    hv.integrable.exists_boundedContinuous_integral_sub_le (ε := ε) hε_pos
  let xg : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hxg_deriv : ∀ t : ℝ, HasDerivAt xg (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (g.continuous.intervalIntegrable 0 t)
      (g.continuous.stronglyMeasurableAtFilter _ _) g.continuous.continuousAt
  have hcomp_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ Φ (xg s)) (Φ' (xg t) (g t)) t := fun t _ ↦
    (hΦ (xg t)).comp_hasDerivAt t (hxg_deriv t)
  have hcomp_cont : Continuous fun t ↦ Φ' (xg t) (g t) := by
    have hxg_cont : Continuous xg :=
      intervalIntegral.continuous_primitive (fun s r ↦ g.continuous.intervalIntegrable s r) 0
    exact (hΦ'.comp hxg_cont).clm_apply g.continuous
  have hftc : Φ (xg b) - Φ (xg a) = ∫ t in a..b, Φ' (xg t) (g t) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
      (hcomp_cont.intervalIntegrable a b)).symm
  have hxg_diff : ∀ t ∈ Set.Icc 0 T, ‖x t - xg t‖ ≤ ε := fun t ht ↦ by
    have hsub_t : Set.Ioc 0 t ⊆ Set.Icc 0 T :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
    have hv_ii : IntervalIntegrable v volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hv.mono_set hsub_t)
    have hg_ii : IntervalIntegrable g volume 0 t := g.continuous.intervalIntegrable 0 t
    have hsub_eq : x t - xg t = ∫ s in (0 : ℝ)..t, (v s - g s) :=
      (intervalIntegral.integral_sub hv_ii hg_ii).symm
    rw [hsub_eq]
    calc ‖∫ s in (0 : ℝ)..t, (v s - g s)‖
        ≤ ∫ s in Set.Ioc 0 t, ‖v s - g s‖ := by
          simpa [intervalIntegral.integral_of_le ht.1] using
            intervalIntegral.norm_integral_le_integral_norm ht.1
              (f := fun s ↦ v s - g s) (μ := volume)
      _ ≤ ∫ s in Set.Icc 0 T, ‖v s - g s‖ :=
          setIntegral_mono_set (hv.sub hg_int).norm
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall fun _ h ↦ hsub_t h)
      _ ≤ ε := hg_sub
  have hxg_memK : ∀ t ∈ Set.Icc 0 T, xg t ∈ K := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖xg t‖ = ‖x t + (xg t - x t)‖ := by abel_nf
      _ ≤ ‖x t‖ + ‖xg t - x t‖ := norm_add_le _ _
      _ = ‖x t‖ + ‖x t - xg t‖ := by rw [norm_sub_rev]
      _ ≤ R + ε := add_le_add (hx_bound t ht) (hxg_diff t ht)
      _ ≤ R + 1 := add_le_add le_rfl hε_le_one
  have ha_mem : a ∈ Set.Icc 0 T := ⟨ha, hab.trans hb⟩
  have hb_mem : b ∈ Set.Icc 0 T := ⟨ha.trans hab, hb⟩
  have hΦ_close : ‖(Φ (x b) - Φ (x a)) - (Φ (xg b) - Φ (xg a))‖ ≤ δ / 2 := by
    have hda : dist (xg a) (x a) < ε₁ := by
      rw [dist_comm, dist_eq_norm]; exact (hxg_diff a ha_mem).trans_lt hε_lt₁
    have hdb : dist (xg b) (x b) < ε₂ := by
      rw [dist_comm, dist_eq_norm]; exact (hxg_diff b hb_mem).trans_lt hε_lt₂
    have h1 : ‖Φ (x b) - Φ (xg b)‖ < δ / 4 := by
      simpa [dist_comm, dist_eq_norm] using hball_b hdb
    have h2 : ‖Φ (x a) - Φ (xg a)‖ < δ / 4 := by
      simpa [dist_comm, dist_eq_norm] using hball_a hda
    calc ‖(Φ (x b) - Φ (x a)) - (Φ (xg b) - Φ (xg a))‖
        = ‖(Φ (x b) - Φ (xg b)) - (Φ (x a) - Φ (xg a))‖ := by abel_nf
      _ ≤ ‖Φ (x b) - Φ (xg b)‖ + ‖Φ (x a) - Φ (xg a)‖ := norm_sub_le _ _
      _ ≤ δ / 4 + δ / 4 := add_le_add h1.le h2.le
      _ = δ / 2 := by ring
  have hint_g_ab : ∫ t in Set.Ioc a b, ‖g t‖ ≤ R + 1 := by
    have hg_mono : ∀ t, ‖g t‖ ≤ ‖v t‖ + ‖v t - g t‖ := fun t ↦ by
      calc ‖g t‖ = ‖v t - (v t - g t)‖ := by abel_nf
        _ ≤ ‖v t‖ + ‖v t - g t‖ := norm_sub_le _ _
    calc ∫ t in Set.Ioc a b, ‖g t‖
        ≤ ∫ t in Set.Icc 0 T, ‖g t‖ :=
          setIntegral_mono_set hg_int.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall fun _ h ↦ hsub_ab h)
      _ ≤ ∫ t in Set.Icc 0 T, (‖v t‖ + ‖v t - g t‖) :=
          setIntegral_mono_on hg_int.norm (hv.norm.add (hv.sub hg_int).norm) measurableSet_Icc
            fun t _ ↦ hg_mono t
      _ = R + ∫ t in Set.Icc 0 T, ‖v t - g t‖ :=
          integral_add hv.norm (hv.sub hg_int).norm
      _ ≤ R + ε := add_le_add le_rfl hg_sub
      _ ≤ R + 1 := add_le_add le_rfl hε_le_one
  have hii_rhs : IntervalIntegrable (fun t ↦ Φ' (xg t) (g t)) volume a b :=
    hcomp_cont.intervalIntegrable a b
  have hint_close :
      ‖(∫ t in a..b, Φ' (xg t) (g t)) - (∫ t in a..b, Φ' (x t) (v t))‖ ≤ δ / 2 := by
    rw [← intervalIntegral.integral_sub hii_rhs hii_lhs]
    have hpt : ∀ t ∈ Set.Ioc a b,
        ‖Φ' (xg t) (g t) - Φ' (x t) (v t)‖ ≤
          C * ‖v t - g t‖ + (δ / (4 * (R + 1))) * ‖g t‖ := by
      intro t ht
      have ht_icc : t ∈ Set.Icc 0 T := hsub_ab ht
      have hdist : dist (xg t) (x t) < ε₃ := by
        rw [dist_comm, dist_eq_norm]; exact (hxg_diff t ht_icc).trans_lt hε_lt₃
      have hΦ'_close : ‖Φ' (xg t) - Φ' (x t)‖ < δ / (4 * (R + 1)) := by
        simpa [dist_eq_norm] using hΦ'_uc (xg t) (hxg_memK t ht_icc) (x t) (hx_memK t ht_icc) hdist
      calc ‖Φ' (xg t) (g t) - Φ' (x t) (v t)‖
          = ‖(Φ' (xg t) - Φ' (x t)) (g t) - Φ' (x t) (v t - g t)‖ := by
            simp only [sub_apply, map_sub]; abel_nf
        _ ≤ ‖(Φ' (xg t) - Φ' (x t)) (g t)‖ + ‖Φ' (x t) (v t - g t)‖ := norm_sub_le _ _
        _ ≤ ‖Φ' (xg t) - Φ' (x t)‖ * ‖g t‖ + ‖Φ' (x t)‖ * ‖v t - g t‖ :=
            add_le_add ((Φ' (xg t) - Φ' (x t)).le_opNorm _) ((Φ' (x t)).le_opNorm _)
        _ ≤ (δ / (4 * (R + 1))) * ‖g t‖ + C * ‖v t - g t‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hΦ'_close.le (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hC_bound (x t) (hx_memK t ht_icc)) (norm_nonneg _))
        _ = C * ‖v t - g t‖ + (δ / (4 * (R + 1))) * ‖g t‖ := add_comm _ _
    have hsub_int : IntegrableOn (fun t ↦ ‖v t - g t‖) (Set.Ioc a b) :=
      IntegrableOn.mono_set (hv.sub hg_int).norm hsub_ab
    have hg_ioc : IntegrableOn (fun t ↦ ‖g t‖) (Set.Ioc a b) :=
      IntegrableOn.mono_set hg_int.norm hsub_ab
    have hbd_int : IntegrableOn (fun t ↦ C * ‖v t - g t‖ + (δ / (4 * (R + 1))) * ‖g t‖)
        (Set.Ioc a b) :=
      (hsub_int.const_mul C).add (hg_ioc.const_mul _)
    calc ‖∫ t in a..b, (Φ' (xg t) (g t) - Φ' (x t) (v t))‖
        ≤ ∫ t in Set.Ioc a b, ‖Φ' (xg t) (g t) - Φ' (x t) (v t)‖ := by
          simpa [intervalIntegral.integral_of_le hab] using
            intervalIntegral.norm_integral_le_integral_norm hab
              (f := fun t ↦ Φ' (xg t) (g t) - Φ' (x t) (v t)) (μ := volume)
      _ ≤ ∫ t in Set.Ioc a b, (C * ‖v t - g t‖ + (δ / (4 * (R + 1))) * ‖g t‖) :=
          setIntegral_mono_on (hii_rhs.sub hii_lhs).norm.1 hbd_int measurableSet_Ioc hpt
      _ = C * (∫ t in Set.Ioc a b, ‖v t - g t‖) +
            (δ / (4 * (R + 1))) * (∫ t in Set.Ioc a b, ‖g t‖) := by
          rw [integral_add (hsub_int.const_mul C) (hg_ioc.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ C * ε + (δ / (4 * (R + 1))) * (R + 1) := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
            (mul_le_mul_of_nonneg_left hint_g_ab (by positivity))
          exact (setIntegral_mono_set (hv.sub hg_int).norm
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall fun _ h ↦ hsub_ab h)).trans hg_sub
      _ ≤ δ / 4 + δ / 4 := by
          refine add_le_add hε_C ?_
          have hR1 : 0 < R + 1 := by linarith
          have hdiv : δ / (4 * (R + 1)) * (R + 1) = δ / 4 := by
            field_simp [hR1.ne']
          exact hdiv.le
      _ = δ / 2 := by ring
  calc ‖(Φ (x b) - Φ (x a)) - ∫ t in a..b, Φ' (x t) (v t)‖
      = ‖((Φ (x b) - Φ (x a)) - (Φ (xg b) - Φ (xg a))) +
          ((∫ t in a..b, Φ' (xg t) (g t)) - (∫ t in a..b, Φ' (x t) (v t)))‖ := by
        rw [hftc]; abel_nf
    _ ≤ ‖(Φ (x b) - Φ (x a)) - (Φ (xg b) - Φ (xg a))‖ +
          ‖(∫ t in a..b, Φ' (xg t) (g t)) - (∫ t in a..b, Φ' (x t) (v t))‖ := norm_add_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hΦ_close hint_close
    _ = δ := by ring

/-- Continuous `ℝ`-linear functional `w ↦ RCLike.re ⟪v, w⟫_𝕜`. -/
noncomputable def reInnerL {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (v : E) : E →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ RCLike.re ⟪v, w⟫_𝕜
      map_add' := fun x y ↦ by rw [inner_add_right, map_add]
      map_smul' := fun r x ↦ by
        rw [← algebraMap_smul 𝕜 r x, inner_smul_right, RCLike.algebraMap_eq_ofReal,
          RCLike.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
    ‖v‖
    fun w ↦ by
      simpa [Real.norm_eq_abs] using (RCLike.abs_re_le_norm ⟪v, w⟫_𝕜).trans (norm_inner_le_norm v w)

/-- Pointwise evaluation of `reInnerL`. -/
@[simp]
lemma reInnerL_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (v w : E) :
    reInnerL (𝕜 := 𝕜) v w = RCLike.re ⟪v, w⟫_𝕜 := by rfl

private lemma norm_reInnerL_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (v : E) :
    ‖reInnerL (𝕜 := 𝕜) v‖ ≤ ‖v‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _

private lemma continuous_reInnerL {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] :
    Continuous (reInnerL (𝕜 := 𝕜) (E := E)) := by
  refine Metric.continuous_iff.mpr fun v ε hε ↦ ⟨ε, hε, fun w hw ↦ ?_⟩
  have hsub : reInnerL (𝕜 := 𝕜) w - reInnerL (𝕜 := 𝕜) v = reInnerL (𝕜 := 𝕜) (w - v) := by
    ext u; simp [inner_sub_left]
  rw [dist_eq_norm, hsub]
  exact (norm_reInnerL_le (𝕜 := 𝕜) (w - v)).trans_lt (by simpa [dist_eq_norm] using hw)

private lemma hasFDerivAt_norm_sq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (v : E) :
    HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) ((2 : ℝ) • reInnerL (𝕜 := 𝕜) v) v := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c, hc, fun w hw ↦ ?_⟩
  have heq : ‖w‖ ^ 2 - ‖v‖ ^ 2 - ((2 : ℝ) • reInnerL (𝕜 := 𝕜) v) (w - v) = ‖w - v‖ ^ 2 := by
    have hsq := norm_add_sq (𝕜 := 𝕜) v (w - v)
    rw [add_sub_cancel] at hsq
    simp only [smul_apply, smul_eq_mul, reInnerL_apply]
    linarith
  rw [heq, Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using hw.le) (norm_nonneg _)

/-- Scalar power `v ↦ ‖v‖ ^ (2 * m)`. -/
noncomputable def phiNormPow {E : Type*} [NormedAddCommGroup E] (m : ℝ) (v : E) : ℝ :=
  ‖v‖ ^ (2 * m)

/-- Definitional unfolding of `phiNormPow`. -/
lemma phiNormPow_def {E : Type*} [NormedAddCommGroup E] (m : ℝ) :
    phiNormPow (E := E) m = fun v ↦ ‖v‖ ^ (2 * m) := by rfl

/-- Pointwise evaluation of `phiNormPow`. -/
@[simp] lemma phiNormPow_apply {E : Type*} [NormedAddCommGroup E] (m : ℝ) (v : E) :
    phiNormPow m v = ‖v‖ ^ (2 * m) := by rfl

/-- Real Fréchet derivative of `phiNormPow m` at `v`. -/
noncomputable def phiNormPowDeriv {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (m : ℝ) (v : E) :
    E →L[ℝ] ℝ :=
  (2 * m * ‖v‖ ^ (2 * m - 2)) • reInnerL (𝕜 := 𝕜) v

/-- Definitional unfolding of `phiNormPowDeriv`. -/
lemma phiNormPowDeriv_def {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (m : ℝ) (v : E) :
    phiNormPowDeriv (𝕜 := 𝕜) m v = (2 * m * ‖v‖ ^ (2 * m - 2)) • reInnerL (𝕜 := 𝕜) v := by rfl

/-- Pointwise evaluation of `phiNormPowDeriv`. -/
@[simp] lemma phiNormPowDeriv_apply {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (m : ℝ) (v w : E) :
    phiNormPowDeriv (𝕜 := 𝕜) m v w = 2 * m * ‖v‖ ^ (2 * m - 2) * RCLike.re ⟪v, w⟫_𝕜 := by
  simp [phiNormPowDeriv]

/-- `phiNormPow m` has real Fréchet derivative `phiNormPowDeriv m v` at every `v` when `1 ≤ m`. -/
lemma hasFDerivAt_phiNormPow {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {m : ℝ} (hm : 1 ≤ m)
    (v : E) :
    HasFDerivAt (phiNormPow m) (phiNormPowDeriv (𝕜 := 𝕜) m v) v := by
  have heq : phiNormPow (E := E) m = fun w ↦ (‖w‖ ^ 2) ^ m := by
    ext w
    rw [phiNormPow, ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w), Nat.cast_ofNat,
      mul_comm]
  rw [heq]
  have hrpow := (hasFDerivAt_norm_sq (𝕜 := 𝕜) v).rpow_const (Or.inr hm)
  convert hrpow using 1
  ext w
  simp only [phiNormPowDeriv, smul_apply, smul_eq_mul, reInnerL_apply]
  have hr : (‖v‖ ^ 2) ^ (m - 1) = ‖v‖ ^ (2 * m - 2) := by
    rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg v), Nat.cast_ofNat]
    ring_nf
  rw [hr]
  ring

/-- Continuity of the Fréchet derivative map `v ↦ phiNormPowDeriv m v` for `1 ≤ m`. -/
lemma continuous_phiNormPowDeriv {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {m : ℝ} (hm : 1 ≤ m) :
    Continuous (phiNormPowDeriv (𝕜 := 𝕜) (E := E) m) :=
  Continuous.smul
    (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)))
    (continuous_reInnerL (𝕜 := 𝕜) (E := E))

/-- Vector power `v ↦ ‖v‖ ^ (2 * m - 2) • v`. -/
noncomputable def phiVecPow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ) (v : E) : E :=
  ‖v‖ ^ (2 * m - 2) • v

/-- Definitional unfolding of `phiVecPow`. -/
lemma phiVecPow_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℝ) :
    phiVecPow (E := E) m = fun v ↦ ‖v‖ ^ (2 * m - 2) • v := by rfl

/-- Pointwise evaluation of `phiVecPow`. -/
@[simp] lemma phiVecPow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℝ) (v : E) : phiVecPow m v = ‖v‖ ^ (2 * m - 2) • v := by rfl

/-- Real Fréchet derivative of `phiVecPow m` at `v`. -/
noncomputable def phiVecPowDeriv {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (m : ℝ) (v : E) :
    E →L[ℝ] E := by
  classical
  exact if m = 1 then ContinuousLinearMap.id ℝ E
    else if v = 0 then 0
    else (‖v‖ ^ (2 * m - 2)) • ContinuousLinearMap.id ℝ E +
      ((2 * m - 2) * ‖v‖ ^ (2 * m - 4)) • (reInnerL (𝕜 := 𝕜) v).smulRight v

/-- At `m = 1`, `phiVecPowDeriv 1 v` is the identity linear map. -/
lemma phiVecPowDeriv_one {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (v : E) :
    phiVecPowDeriv (𝕜 := 𝕜) 1 v = ContinuousLinearMap.id ℝ E := by
  classical
  simp [phiVecPowDeriv]

private lemma phiVecPowDeriv_zero {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {m : ℝ} (hm : m ≠ 1) :
    phiVecPowDeriv (𝕜 := 𝕜) (E := E) m 0 = 0 := by
  classical
  simp [phiVecPowDeriv, hm]

private lemma phiVecPowDeriv_ne {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {m : ℝ} {v : E}
    (hm : m ≠ 1) (hv : v ≠ 0) :
    phiVecPowDeriv (𝕜 := 𝕜) m v =
      (‖v‖ ^ (2 * m - 2)) • ContinuousLinearMap.id ℝ E +
        ((2 * m - 2) * ‖v‖ ^ (2 * m - 4)) • (reInnerL (𝕜 := 𝕜) v).smulRight v := by
  classical
  simp [phiVecPowDeriv, hm, hv]

/-- `phiVecPow m` has real Fréchet derivative `phiVecPowDeriv m v` at every `v` when `1 ≤ m`. -/
lemma hasFDerivAt_phiVecPow {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {m : ℝ} (hm : 1 ≤ m)
    (v : E) :
    HasFDerivAt (phiVecPow m) (phiVecPowDeriv (𝕜 := 𝕜) m v) v := by
  rcases eq_or_lt_of_le hm with rfl | hm1
  · have heq : phiVecPow (E := E) 1 = id := by
      ext1 w; simp [phiVecPow]
    rw [phiVecPowDeriv_one, heq]
    exact hasFDerivAt_id v
  · have hne_m : m ≠ 1 := hm1.ne'
    by_cases hv : v = 0
    · subst hv
      rw [phiVecPowDeriv_zero hne_m, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      have htend : Filter.Tendsto (fun w : E ↦ ‖w‖ ^ (2 * m - 2)) (nhds (0 : E)) (nhds 0) := by
        have hcont : Continuous (fun w : E ↦ ‖w‖ ^ (2 * m - 2)) :=
          continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
        simpa [norm_zero, Real.zero_rpow (by linarith : 2 * m - 2 ≠ 0)] using hcont.tendsto (0 : E)
      filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 hc)] with w hw
      have hphi0 : phiVecPow (E := E) m 0 = 0 := by simp [phiVecPow]
      rw [hphi0, sub_zero, zero_apply, sub_zero, sub_zero, phiVecPow, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hnn : 0 ≤ ‖w‖ ^ (2 * m - 2) := Real.rpow_nonneg (norm_nonneg _) _
      have hle : ‖w‖ ^ (2 * m - 2) ≤ c := by
        have hbw := hw.le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hbw
        exact hbw
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    · rw [phiVecPowDeriv_ne (𝕜 := 𝕜) hne_m hv]
      have hsq_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
      have hscalar_fn : (fun w : E ↦ ‖w‖ ^ (2 * m - 2)) = fun w ↦ (‖w‖ ^ 2) ^ (m - 1) := by
        ext w
        rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul (norm_nonneg w), Nat.cast_ofNat]
        ring_nf
      have hscalar : HasFDerivAt (fun w : E ↦ ‖w‖ ^ (2 * m - 2))
          (((2 * m - 2) * ‖v‖ ^ (2 * m - 4)) • reInnerL (𝕜 := 𝕜) v) v := by
        rw [hscalar_fn]
        convert (hasFDerivAt_norm_sq (𝕜 := 𝕜) v).rpow_const (Or.inl hsq_ne) using 1
        ext w
        simp only [smul_apply, smul_eq_mul, reInnerL_apply]
        have hr : (‖v‖ ^ 2) ^ (m - 1 - 1) = ‖v‖ ^ (2 * m - 4) := by
          rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg v), Nat.cast_ofNat]
          ring_nf
        rw [hr]
        ring
      have h_fn : phiVecPow (E := E) m = (fun w : E ↦ ‖w‖ ^ (2 * m - 2)) • id := rfl
      have h_d : (‖v‖ ^ (2 * m - 2) • ContinuousLinearMap.id ℝ E +
          ((2 * m - 2) * ‖v‖ ^ (2 * m - 4)) • (reInnerL (𝕜 := 𝕜) v).smulRight v) =
          ‖v‖ ^ (2 * m - 2) • ContinuousLinearMap.id ℝ E +
            (((2 * m - 2) * ‖v‖ ^ (2 * m - 4)) • reInnerL (𝕜 := 𝕜) v).smulRight (id v) := by
        ext w
        simp [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mul_smul]
      rw [h_fn, h_d]
      exact hscalar.smul (hasFDerivAt_id v)

/-- Operator norm bound `‖D(phiVecPow m)(v)‖ ≤ (2 * m - 1) * ‖v‖ ^ (2 * m - 2)` for `1 ≤ m`. -/
lemma norm_phiVecPowDeriv_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {m : ℝ} (hm : 1 ≤ m) (v : E) :
    ‖phiVecPowDeriv (𝕜 := 𝕜) m v‖ ≤ (2 * m - 1) * ‖v‖ ^ (2 * m - 2) := by
  rcases eq_or_lt_of_le hm with rfl | hm1
  · rw [phiVecPowDeriv_one]
    have hnorm : (2 * (1 : ℝ) - 1) * ‖v‖ ^ (2 * (1 : ℝ) - 2) = 1 := by norm_num
    rw [hnorm]
    exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
  · by_cases hv : v = 0
    · subst hv
      rw [phiVecPowDeriv_zero hm1.ne', norm_zero]
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [phiVecPowDeriv_ne (𝕜 := 𝕜) hm1.ne' hv]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 : ‖(‖v‖ ^ (2 * m - 2)) • ContinuousLinearMap.id ℝ E‖ ≤ ‖v‖ ^ (2 * m - 2) := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _)
          (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
      have h2 : ‖((2 * m - 2) * ‖v‖ ^ (2 * m - 4)) • (reInnerL (𝕜 := 𝕜) v).smulRight v‖ ≤
          (2 * m - 2) * ‖v‖ ^ (2 * m - 2) := by
        rw [norm_smul, Real.norm_of_nonneg
            (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)),
          ContinuousLinearMap.norm_smulRight_apply]
        calc (2 * m - 2) * ‖v‖ ^ (2 * m - 4) * (‖reInnerL (𝕜 := 𝕜) v‖ * ‖v‖)
            ≤ (2 * m - 2) * ‖v‖ ^ (2 * m - 4) * (‖v‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (norm_reInnerL_le (𝕜 := 𝕜) v) (norm_nonneg _))
                (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))
          _ = (2 * m - 2) * (‖v‖ ^ (2 * m - 4) * ‖v‖ ^ (2 : ℝ)) := by
              rw [Real.rpow_two]; ring
          _ = (2 * m - 2) * ‖v‖ ^ (2 * m - 2) := by
              rw [← Real.rpow_add hv_pos]; ring_nf
      calc ‖(‖v‖ ^ (2 * m - 2)) • ContinuousLinearMap.id ℝ E +
              ((2 * m - 2) * ‖v‖ ^ (2 * m - 4)) • (reInnerL (𝕜 := 𝕜) v).smulRight v‖
          ≤ ‖(‖v‖ ^ (2 * m - 2)) • ContinuousLinearMap.id ℝ E‖ +
              ‖((2 * m - 2) * ‖v‖ ^ (2 * m - 4)) • (reInnerL (𝕜 := 𝕜) v).smulRight v‖ :=
            norm_add_le _ _
        _ ≤ ‖v‖ ^ (2 * m - 2) + (2 * m - 2) * ‖v‖ ^ (2 * m - 2) := add_le_add h1 h2
        _ = (2 * m - 1) * ‖v‖ ^ (2 * m - 2) := by ring

/-- Continuity of the Fréchet derivative map `v ↦ phiVecPowDeriv m v` for `1 ≤ m`. -/
lemma continuous_phiVecPowDeriv {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {m : ℝ} (hm : 1 ≤ m) :
    Continuous (phiVecPowDeriv (𝕜 := 𝕜) (E := E) m) := by
  rcases eq_or_lt_of_le hm with rfl | hm1
  · have heq : phiVecPowDeriv (𝕜 := 𝕜) (E := E) 1 = fun _ ↦ ContinuousLinearMap.id ℝ E :=
      funext (phiVecPowDeriv_one (𝕜 := 𝕜))
    rw [heq]
    exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro v
    by_cases hv : v = 0
    · subst hv
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hbd_cont : Continuous (fun w : E ↦ (2 * m - 1) * ‖w‖ ^ (2 * m - 2)) :=
        continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith))
      have htend : Filter.Tendsto (fun w : E ↦ (2 * m - 1) * ‖w‖ ^ (2 * m - 2))
          (nhds (0 : E)) (nhds 0) := by
        simpa [norm_zero, Real.zero_rpow (by linarith : 2 * m - 2 ≠ 0)] using
          hbd_cont.tendsto (0 : E)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
        (htend.eventually (Metric.ball_mem_nhds 0 hε))
      refine ⟨δ, hδ, fun {w} hw ↦ ?_⟩
      rw [dist_eq_norm, phiVecPowDeriv_zero hm1.ne', sub_zero]
      have hnn : 0 ≤ (2 * m - 1) * ‖w‖ ^ (2 * m - 2) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
      have hlt : (2 * m - 1) * ‖w‖ ^ (2 * m - 2) < ε := by
        have hbw := hball hw
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hbw
        exact hbw
      exact (norm_phiVecPowDeriv_le (𝕜 := 𝕜) hm w).trans_lt hlt
    · let G : E → E →L[ℝ] E := fun w ↦ (‖w‖ ^ (2 * m - 2)) • ContinuousLinearMap.id ℝ E +
        ((2 * m - 2) * ‖w‖ ^ (2 * m - 4)) • (reInnerL (𝕜 := 𝕜) w).smulRight w
      have hG_cont : ContinuousAt G v := by
        have h1 : ContinuousAt (fun w : E ↦ ‖w‖ ^ (2 * m - 2)) v :=
          (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
        have h2 : ContinuousAt (fun w : E ↦ (2 * m - 2) * ‖w‖ ^ (2 * m - 4)) v :=
          continuousAt_const.mul
            (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hv)))
        have h3 : ContinuousAt (fun w : E ↦ (reInnerL (𝕜 := 𝕜) w).smulRight w) v :=
          ((ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp
            ((continuous_reInnerL (𝕜 := 𝕜) (E := E)).prodMk continuous_id)).continuousAt
        exact (h1.smul continuousAt_const).add (h2.smul h3)
      refine hG_cont.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hv] with w hw
      exact phiVecPowDeriv_ne (𝕜 := 𝕜) hm1.ne' hw

end DifferentiableCalculus

end Papers.arxiv_2410_02951
