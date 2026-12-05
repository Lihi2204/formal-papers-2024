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

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2410_02951.LMixingIntegral

/-!
# $L$-Mixing Properties of Spectral Data Vectors

Proves general discrete-time $L$-mixing monotonicity lemmas and shows that windowed Fourier data
vectors (`spectralVec`) preserve discrete-time $L$-mixing under the shifted past/future filtrations
`i ↦ ℱ (i * K + (M - 1))` and `i ↦ ℱplus (i * K + (M - 1))`, together with moment, Cauchy–Schwarz,
repaired Welch, and Bartlett mixing-sum upper bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_02951.discMomentBound_mono`,
  `Papers.arxiv_2410_02951.discMomentBound_le_discMixingSum`,
  `Papers.arxiv_2410_02951.discMixingCoeff_anti_two_mul`,
  `Papers.arxiv_2410_02951.discMixingCoeff_mono`,
  `Papers.arxiv_2410_02951.discMixingSum_mono`,
  `Papers.arxiv_2410_02951.discMixingCoeff_le_two_mul_momentBound`:
  exponent monotonicity, zero-mean `M_q ≤ Γ_{d,q}`, factor-2 lag monotonicity, and `γ_q ≤ 2 M_q`.
- `Papers.arxiv_2410_02951.isDiscPastFuture_spectral`: shifted past/future filtrations.
- `Papers.arxiv_2410_02951.lem_transformMixing_isDiscLMixing`,
  `Papers.arxiv_2410_02951.lem_transformMixing_isZeroMeanDisc`,
  `Papers.arxiv_2410_02951.lem_transformMixing_momentBound`,
  `Papers.arxiv_2410_02951.lem_transformMixing_momentBound_cs`,
  `Papers.arxiv_2410_02951.lem_transformMixing_momentBound_sharp`,
  `Papers.arxiv_2410_02951.lem_transformMixing_mixingSum_repaired`,
  `Papers.arxiv_2410_02951.lem_transformMixing_mixingSum_expanded`,
  `Papers.arxiv_2410_02951.lem_transformMixing_bartlett`,
  `Papers.arxiv_2410_02951.spectralVec_tail_cs_le`,
  `Papers.arxiv_2410_02951.lem_transformMixing_mixingSum_cs`:
  $L$-mixing, zero-mean, moment, Cauchy–Schwarz, repaired Welch, and Bartlett bounds for
  `spectralVec`.

## Source correspondence

Corresponds to Section 4.3 of
`main.tex` (`arXiv:2410.02951v2`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_02951

/-! ### Section 0: General discrete $L$-mixing monotonicity and moment bounds -/

section GeneralDiscLMixing

/-- Exponent monotonicity of `discMomentBound` on a probability space (`1 ≤ q₁ ≤ q₂`). -/
lemma discMomentBound_mono {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {y : ℕ → Ω → E}
    (hy : IsDiscMBounded μ y) {q₁ q₂ : ℝ} (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂) :
    discMomentBound μ y q₁ ≤ discMomentBound μ y q₂ := by
  have hfin : discMomentBoundENN μ y q₂ ≠ ⊤ := (isDiscMBounded_iff.mp hy q₂ (hq₁.trans hq)).ne
  rw [discMomentBound_def, discMomentBound_def]
  refine ENNReal.toReal_mono hfin ?_
  rw [discMomentBoundENN_def, discMomentBoundENN_def]
  exact iSup_le fun k ↦ (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hq)).trans
    (le_iSup (fun r : ℕ ↦ eLpNorm (y r) (ENNReal.ofReal q₂) μ) k)

private lemma integrable_of_isDiscMBounded {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {y : ℕ → Ω → E} (hy : IsDiscMBounded μ y) (k : ℕ) :
    Integrable (y k) μ := memLp_one_iff_integrable.mp <| by
  rw [memLp_iff, ← ENNReal.ofReal_one]
  exact (le_iSup (fun r : ℕ ↦ eLpNorm (y r) (ENNReal.ofReal 1) μ) k).trans_lt
    (by simpa only [discMomentBoundENN_def] using isDiscMBounded_iff.mp hy 1 le_rfl)

/-- For a zero-mean discrete $L$-mixing process on a probability space,
`discMomentBound μ y q ≤ discMixingSum μ ℱplus y q` (`1 ≤ q`). -/
lemma discMomentBound_le_discMixingSum {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y) {q : ℝ} (hq : 1 ≤ q) :
    discMomentBound μ y q ≤ discMixingSum μ ℱplus y q := by
  have h_enn : discMomentBoundENN μ y q ≤ discMixingCoeffENN μ ℱplus y q 0 := by
    rw [discMomentBoundENN_def]
    refine iSup_le fun k ↦ ?_
    have hy_int := integrable_of_isDiscMBounded hy.mBounded k
    have hce_zero : (fun _ : Ω ↦ (0 : E)) =ᵐ[μ] μ[y k | ℱplus k] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (hy.pastFuture.le_future k) hy_int
        (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
        stronglyMeasurable_const.aestronglyMeasurable
      rw [integral_zero, ← integral_indicator (hy.pastFuture.le_future k s hs)]
      let g : Ω → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
      have heq : s.indicator (y k) = fun ω ↦ g ω • y k ω := by
        ext ω; by_cases hω : ω ∈ s <;> simp [g, hω]
      rw [heq]
      let _mE : MeasurableSpace E := borel E
      have _hbE : BorelSpace E := ⟨rfl⟩
      have h_indep : g ⟂ᵢ[μ] y k :=
        (IndepFun_iff_Indep g (y k) μ).mpr <| indep_of_indep_of_le_right
        (indep_of_indep_of_le_left (hy.pastFuture.indep k).symm
          (measurable_iff_comap_le.mp (measurable_const.indicator hs)))
        (measurable_iff_comap_le.mp (hy.adapted k).measurable)
      have hg_int : Integrable g μ :=
        (integrable_const (1 : ℝ)).indicator (hy.pastFuture.le_future k s hs)
      have hbil := h_indep.integral_bilin hg_int hy_int (ContinuousLinearMap.lsmul ℝ ℝ)
      change 0 = ∫ ω, (ContinuousLinearMap.lsmul ℝ ℝ) (g ω) (y k ω) ∂μ
      rw [hbil, isZeroMeanDisc_iff.mp hzero k]; simp
    have hsub_ae : y k =ᵐ[μ] fun ω ↦ y k ω - (μ[y k | ℱplus (k - 0)]) ω := by
      filter_upwards [hce_zero] with ω hω; simp [← hω]
    rw [eLpNorm_congr_ae hsub_ae, discMixingCoeffENN_def]
    exact le_iSup (fun r : {r : ℕ // 0 ≤ r} ↦
      eLpNorm (fun ω ↦ y r.1 ω - (μ[y r.1 | ℱplus (r.1 - 0)]) ω) (ENNReal.ofReal q) μ)
      ⟨k, Nat.zero_le k⟩
  have hle0 : discMomentBound μ y q ≤ discMixingCoeff μ ℱplus y q 0 := by
    rw [discMomentBound_def, discMixingCoeff_def]
    exact ENNReal.toReal_mono (discMixingCoeffENN_ne_top hy hq 0) h_enn
  exact hle0.trans <| by
    rw [discMixingSum_def]
    exact (hy.gammaSummable q hq).le_tsum 0 fun _ _ ↦ discMixingCoeff_nonneg μ ℱplus y q _

/-- Factor-2 lag monotonicity of `discMixingCoeff`: for `τ₁ ≤ τ₂`,
`γ_q(τ₂, y) ≤ 2 * γ_q(τ₁, y)`. -/
lemma discMixingCoeff_anti_two_mul {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {q : ℝ} (hq : 1 ≤ q) {τ₁ τ₂ : ℕ} (hτ : τ₁ ≤ τ₂) :
    discMixingCoeff μ ℱplus y q τ₂ ≤ 2 * discMixingCoeff μ ℱplus y q τ₁ := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have h_enn : discMixingCoeffENN μ ℱplus y q τ₂ ≤ 2 * discMixingCoeffENN μ ℱplus y q τ₁ := by
    rw [discMixingCoeffENN_def]
    refine iSup_le fun k ↦ ?_
    have hm₁₂ : ℱplus (k.1 - τ₁) ≤ ℱplus (k.1 - τ₂) :=
      hy.pastFuture.anti_future (Nat.sub_le_sub_left hτ k.1)
    have hm₂ : ℱplus (k.1 - τ₂) ≤ mΩ := hy.pastFuture.le_future (k.1 - τ₂)
    have hy_int := integrable_of_isDiscMBounded hy.mBounded k.1
    let C₁ : Ω → E := μ[y k.1 | ℱplus (k.1 - τ₁)]
    have hC₁_ce : μ[C₁ | ℱplus (k.1 - τ₂)] = C₁ :=
      condExp_of_stronglyMeasurable hm₂ (stronglyMeasurable_condExp.mono hm₁₂) integrable_condExp
    have hsub_ae : (fun ω ↦ y k.1 ω - (μ[y k.1 | ℱplus (k.1 - τ₂)]) ω) =ᵐ[μ]
        (fun ω ↦ y k.1 ω - C₁ ω) + -(μ[fun ω ↦ y k.1 ω - C₁ ω | ℱplus (k.1 - τ₂)]) := by
      have hce_sub := condExp_sub hy_int
        (integrable_condExp (m := ℱplus (k.1 - τ₁)) (f := y k.1)) (ℱplus (k.1 - τ₂))
      filter_upwards [hce_sub] with ω hω
      change y k.1 ω - (μ[y k.1 | ℱplus (k.1 - τ₂)]) ω =
        (y k.1 ω - C₁ ω) + -(μ[y k.1 - C₁ | ℱplus (k.1 - τ₂)]) ω
      rw [hω, Pi.sub_apply, hC₁_ce]; abel
    have hle1 : eLpNorm (fun ω ↦ y k.1 ω - C₁ ω) (ENNReal.ofReal q) μ ≤
        discMixingCoeffENN μ ℱplus y q τ₁ := by
      rw [discMixingCoeffENN_def]
      exact le_iSup (fun r : {r : ℕ // τ₁ ≤ r} ↦
        eLpNorm (fun ω ↦ y r.1 ω - (μ[y r.1 | ℱplus (r.1 - τ₁)]) ω) (ENNReal.ofReal q) μ)
        ⟨k.1, hτ.trans k.2⟩
    rw [eLpNorm_congr_ae hsub_ae]
    refine (eLpNorm_add_le hq1).trans ?_
    rw [eLpNorm_neg, two_mul]
    exact add_le_add hle1 ((eLpNorm_condExp_le_eLpNorm _ hq1).trans hle1)
  rw [discMixingCoeff_def, discMixingCoeff_def]
  exact (ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (discMixingCoeffENN_ne_top hy hq τ₁)) h_enn).trans_eq
    (by simp)

/-- Exponent monotonicity of `discMixingCoeff` on a probability space (`1 ≤ q₁ ≤ q₂`). -/
lemma discMixingCoeff_mono {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {q₁ q₂ : ℝ} (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂) (τ : ℕ) :
    discMixingCoeff μ ℱplus y q₁ τ ≤ discMixingCoeff μ ℱplus y q₂ τ := by
  rw [discMixingCoeff_def, discMixingCoeff_def]
  refine ENNReal.toReal_mono (discMixingCoeffENN_ne_top hy (hq₁.trans hq) τ) ?_
  rw [discMixingCoeffENN_def, discMixingCoeffENN_def]
  exact iSup_le fun k ↦ (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hq)).trans
    (le_iSup (fun r : {r : ℕ // τ ≤ r} ↦
      eLpNorm (fun ω ↦ y r.1 ω - (μ[y r.1 | ℱplus (r.1 - τ)]) ω) (ENNReal.ofReal q₂) μ) k)

/-- Exponent monotonicity of `discMixingSum` on a probability space (`1 ≤ q₁ ≤ q₂`). -/
lemma discMixingSum_mono {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → E}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {q₁ q₂ : ℝ} (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂) :
    discMixingSum μ ℱplus y q₁ ≤ discMixingSum μ ℱplus y q₂ := by
  rw [discMixingSum_def, discMixingSum_def]
  exact (hy.gammaSummable q₁ hq₁).tsum_le_tsum (discMixingCoeff_mono hy hq₁ hq)
    (hy.gammaSummable q₂ (hq₁.trans hq))

/-- Each discrete mixing coefficient is bounded by `2 * discMomentBound μ X q`. -/
lemma discMixingCoeff_le_two_mul_momentBound {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ℱplus : ℕ → MeasurableSpace Ω) {X : ℕ → Ω → E}
    (hX : IsDiscMBounded μ X) {q : ℝ} (hq : 1 ≤ q) (ℓ : ℕ) :
    discMixingCoeff μ ℱplus X q ℓ ≤ 2 * discMomentBound μ X q := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hM_fin : discMomentBoundENN μ X q ≠ ⊤ := (isDiscMBounded_iff.mp hX q hq).ne
  have h_enn : discMixingCoeffENN μ ℱplus X q ℓ ≤ 2 * discMomentBoundENN μ X q := by
    rw [discMixingCoeffENN_def]
    refine iSup_le fun i ↦ ?_
    have hsm : eLpNorm (X i.1) (ENNReal.ofReal q) μ ≤ discMomentBoundENN μ X q := by
      rw [discMomentBoundENN_def]
      exact le_iSup (fun r : ℕ ↦ eLpNorm (X r) (ENNReal.ofReal q) μ) i.1
    rw [show (fun ω ↦ X i.1 ω - (μ[X i.1 | ℱplus (i.1 - ℓ)]) ω) =
        X i.1 + -(μ[X i.1 | ℱplus (i.1 - ℓ)]) from funext fun _ ↦ sub_eq_add_neg _ _]
    refine (eLpNorm_add_le hq1).trans ?_
    rw [eLpNorm_neg, two_mul]
    exact add_le_add hsm ((eLpNorm_condExp_le_eLpNorm _ hq1).trans hsm)
  rw [discMixingCoeff_def, discMomentBound_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM_fin) h_enn).trans_eq
    (by simp)

end GeneralDiscLMixing

/-! ### Section 1: Shifted spectral filtration and $L$-mixing of `spectralVec` -/

section SpectralVecMixing

/-- Shifted past/future $\sigma$-algebras
`(i ↦ ℱ (i * K + (M - 1)), i ↦ ℱplus (i * K + (M - 1)))` preserve `IsDiscPastFuture`. -/
lemma isDiscPastFuture_spectral {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ ℱplus : ℕ → MeasurableSpace Ω} (hpf : IsDiscPastFuture mΩ μ ℱ ℱplus) (M K : ℕ) :
    IsDiscPastFuture mΩ μ
      (fun i ↦ ℱ (i * K + (M - 1))) (fun i ↦ ℱplus (i * K + (M - 1))) where
  le_past _ := hpf.le_past _
  le_future _ := hpf.le_future _
  mono_past _ _ hab := hpf.mono_past (Nat.add_le_add_right (Nat.mul_le_mul_right K hab) _)
  anti_future _ _ hab := hpf.anti_future (Nat.add_le_add_right (Nat.mul_le_mul_right K hab) _)
  indep _ := hpf.indep _

private lemma pos_of_sum_norm_sq_eq_one {M : ℕ} {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) : 1 ≤ M := by
  by_contra hM
  have hM0 : M = 0 := by omega
  subst hM0
  simp at hw

private lemma stronglyMeasurable_spectralVec {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    {M K : ℕ} (_hM : 1 ≤ M) (w : Fin M → ℂ) (i : ℕ) :
    StronglyMeasurable[ℱ (i * K + (M - 1))] (spectralVec y M K w i) := by
  have heq : spectralVec y M K w i = fun ω ↦
      ∑ k : Fin M, w k • toComplexVecₗᵢ n (y (i * K + k) ω) := by
    ext ω a
    simp [spectralVec_def]
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
  have hk_le : i * K + k.1 ≤ i * K + (M - 1) := by have := k.isLt; omega
  have hsm := (hy.adapted (i * K + k)).mono (hy.pastFuture.mono_past hk_le)
  exact ((toComplexVecₗᵢ n).continuous.const_smul (w k)).comp_stronglyMeasurable hsm

private lemma shifted_discMixingCoeff_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {p : ℝ} (hp : 1 ≤ p) (i K τ : ℕ) :
    discMixingCoeff μ (fun r ↦ ℱplus (i * K + r)) (fun r ω ↦ y (i * K + r) ω) p τ ≤
      discMixingCoeff μ ℱplus y p τ := by
  have hfin := discMixingCoeffENN_ne_top hy hp τ
  rw [discMixingCoeffENN_def] at hfin
  rw [discMixingCoeff_def, discMixingCoeff_def, discMixingCoeffENN_def, discMixingCoeffENN_def]
  refine ENNReal.toReal_mono hfin (iSup_le fun r ↦ ?_)
  have hsub : i * K + (r.1 - τ) = (i * K + r.1) - τ := by have := r.2; omega
  refine (le_iSup (fun s : {s : ℕ // τ ≤ s} ↦
    eLpNorm (fun ω ↦ y s.1 ω - (μ[y s.1 | ℱplus (s.1 - τ)]) ω)
      (ENNReal.ofReal p) μ) ⟨i * K + r.1, Nat.le_add_left_of_le r.2⟩).trans_eq' ?_
  dsimp only; rw [hsub]

private lemma shifted_isDiscLMixing {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (i K : ℕ) :
    IsDiscLMixing μ (fun r ↦ ℱ (i * K + r)) (fun r ↦ ℱplus (i * K + r))
      (fun r ω ↦ y (i * K + r) ω) where
  pastFuture :=
    { le_past := fun _ ↦ hy.pastFuture.le_past _
      le_future := fun _ ↦ hy.pastFuture.le_future _
      mono_past := fun _ _ hab ↦ hy.pastFuture.mono_past (Nat.add_le_add_left hab _)
      anti_future := fun _ _ hab ↦ hy.pastFuture.anti_future (Nat.add_le_add_left hab _)
      indep := fun _ ↦ hy.pastFuture.indep _ }
  adapted r := hy.adapted (i * K + r)
  mBounded := isDiscMBounded_iff.mpr fun p hp ↦ by
    rw [discMomentBoundENN_def]
    refine (iSup_le fun r ↦ ?_).trans_lt (isDiscMBounded_iff.mp hy.mBounded p hp)
    rw [discMomentBoundENN_def]
    exact le_iSup (fun s : ℕ ↦ eLpNorm (y s) (ENNReal.ofReal p) μ) (i * K + r)
  gammaSummable p hp := Summable.of_nonneg_of_le (discMixingCoeff_nonneg _ _ _ p)
    (shifted_discMixingCoeff_le hy hp i K) (hy.gammaSummable p hp)

private lemma shifted_discMomentBound_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {p : ℝ} (hp : 1 ≤ p) (i K : ℕ) :
    discMomentBound μ (fun r ω ↦ y (i * K + r) ω) p ≤ discMomentBound μ y p := by
  have hfin := (isDiscMBounded_iff.mp hy.mBounded p hp).ne
  rw [discMomentBoundENN_def] at hfin
  rw [discMomentBound_def, discMomentBound_def, discMomentBoundENN_def, discMomentBoundENN_def]
  exact ENNReal.toReal_mono hfin (iSup_le fun r ↦
    le_iSup (fun s : ℕ ↦ eLpNorm (y s) (ENNReal.ofReal p) μ) (i * K + r))

private lemma shifted_discMixingSum_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {p : ℝ} (hp : 1 ≤ p) (i K : ℕ) :
    discMixingSum μ (fun r ↦ ℱplus (i * K + r)) (fun r ω ↦ y (i * K + r) ω) p ≤
      discMixingSum μ ℱplus y p := by
  rw [discMixingSum_def, discMixingSum_def]
  exact ((shifted_isDiscLMixing hy i K).gammaSummable p hp).tsum_le_tsum
    (shifted_discMixingCoeff_le hy hp i K) (hy.gammaSummable p hp)

private lemma memLp_spectralVec {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {M K : ℕ} (w : Fin M → ℂ)
    {q : ℝ} (hq : 1 ≤ q) (i : ℕ) :
    MemLp (spectralVec y M K w i) (ENNReal.ofReal q) μ := by
  have hfn : spectralVec y M K w i = fun ω ↦
      ∑ k : Fin M, w k • toComplexVecₗᵢ n (y (i * K + k) ω) := by
    ext ω a; simp [spectralVec_def]
  rw [hfn]
  refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
  have hy_mem : MemLp (y (i * K + k)) (ENNReal.ofReal q) μ := by
    rw [memLp_iff]
    refine lt_of_le_of_lt ?_ (isDiscMBounded_iff.mp hy.mBounded q hq)
    rw [discMomentBoundENN_def]
    exact le_iSup (fun r : ℕ ↦ eLpNorm (y r) (ENNReal.ofReal q) μ) (i * K + k)
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    w k • (toComplexVecₗᵢ n).toContinuousLinearMap
  have heq : (fun ω ↦ w k • toComplexVecₗᵢ n (y (i * K + k) ω)) = fun ω ↦ T (y (i * K + k) ω) :=
    rfl
  rw [heq]
  exact T.comp_memLp' hy_mem

private lemma eLpNorm_spectralVec_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {M K : ℕ} {w : Fin M → ℂ} (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1)
    {q : ℝ} (_hq : 1 ≤ q) (i : ℕ) :
    eLpNorm (spectralVec y M K w i) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (2 * Real.sqrt (2 * (max q 2 - 1) *
        discMomentBound μ y (max q 2) * discMixingSum μ ℱplus y (max q 2))) := by
  have hy_shift := shifted_isDiscLMixing hy i K
  have hz_shift : IsZeroMeanDisc μ (fun r ω ↦ y (i * K + r) ω) :=
    isZeroMeanDisc_iff.mpr fun r ↦ isZeroMeanDisc_iff.mp hzero (i * K + r)
  have hspec_eq : spectralVec y M K w i =
      fun ω ↦ ∑ k : Fin M, w k • toComplexVec (y (i * K + k) ω) :=
    funext fun ω ↦ spectralVec_def y M K w i ω
  have hcor_bound : ∀ p : ℝ, 2 ≤ p →
      lpNorm μ p (spectralVec y M K w i) ≤
        2 * Real.sqrt (2 * (p - 1) * discMomentBound μ y p * discMixingSum μ ℱplus y p) :=
    fun p hp2 ↦ by
      have hp1 : 1 ≤ p := one_le_two.trans hp2
      have hcor := cor_sum_real_toComplexVec hy_shift hz_shift w (by linarith : 1 ≤ p / 2)
      rw [show 2 * (p / 2) = p by ring, hw, Real.sqrt_one, mul_one] at hcor
      rw [hspec_eq]
      refine hcor.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
      have h2m1 : 0 ≤ 2 * (p - 1) := by linarith
      calc 2 * (p - 1) * discMomentBound μ (fun r ω ↦ y (i * K + r) ω) p *
            discMixingSum μ (fun r ↦ ℱplus (i * K + r)) (fun r ω ↦ y (i * K + r) ω) p
          ≤ 2 * (p - 1) * discMomentBound μ y p *
              discMixingSum μ (fun r ↦ ℱplus (i * K + r)) (fun r ω ↦ y (i * K + r) ω) p :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (shifted_discMomentBound_le hy hp1 i K) h2m1)
              (discMixingSum_nonneg _ _ _ _)
        _ ≤ 2 * (p - 1) * discMomentBound μ y p * discMixingSum μ ℱplus y p :=
            mul_le_mul_of_nonneg_left (shifted_discMixingSum_le hy hp1 i K)
              (mul_nonneg h2m1 (discMomentBound_nonneg _ _ _))
  have hmax : eLpNorm (spectralVec y M K w i) (ENNReal.ofReal (max q 2)) μ ≤
      ENNReal.ofReal (2 * Real.sqrt (2 * (max q 2 - 1) *
        discMomentBound μ y (max q 2) * discMixingSum μ ℱplus y (max q 2))) := by
    have hmem := memLp_spectralVec hy (K := K) w (le_trans one_le_two (le_max_right q 2)) i
    have hlp := hcor_bound (max q 2) (le_max_right q 2)
    rw [lpNorm_def] at hlp
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal hlp
  exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left q 2))).trans
    hmax

/-- `spectralVec` has zero mean whenever `y` is discrete-time $L$-mixing and zero-mean. -/
theorem lem_transformMixing_isZeroMeanDisc {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    (M K : ℕ) (w : Fin M → ℂ) :
    IsZeroMeanDisc μ (spectralVec y M K w) := by
  rw [isZeroMeanDisc_iff]
  intro i
  have hfn : spectralVec y M K w i = fun ω ↦
      ∑ k : Fin M, (w k • (toComplexVecₗᵢ n).toContinuousLinearMap) (y (i * K + k) ω) := by
    ext ω a; simp [spectralVec_def]
  have hy_int : ∀ r : ℕ, Integrable (y r) μ := integrable_of_isDiscMBounded hy.mBounded
  have hterm : ∀ k : Fin M, Integrable
      (fun ω ↦ (w k • (toComplexVecₗᵢ n).toContinuousLinearMap) (y (i * K + k) ω)) μ := fun k ↦
    (w k • (toComplexVecₗᵢ n).toContinuousLinearMap).integrable_comp (hy_int (i * K + k))
  rw [hfn, integral_finsetSum Finset.univ fun k _ ↦ hterm k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [(w k • (toComplexVecₗᵢ n).toContinuousLinearMap).integral_comp_comm (hy_int (i * K + k)),
    isZeroMeanDisc_iff.mp hzero (i * K + k), map_zero]

/-- $M_q(\hat{y})$ bound for `spectralVec`. -/
theorem lem_transformMixing_momentBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) (hzero : IsZeroMeanDisc μ y)
    {M K : ℕ} {w : Fin M → ℂ} (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1)
    {q : ℝ} (hq : 1 ≤ q) :
    discMomentBound μ (spectralVec y M K w) q ≤
      2 * Real.sqrt (2 * (max q 2 - 1) *
        discMomentBound μ y (max q 2) * discMixingSum μ ℱplus y (max q 2)) := by
  rw [discMomentBound_def, discMomentBoundENN_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  exact iSup_le fun i ↦ eLpNorm_spectralVec_le hy hzero hw hq i

private lemma sum_norm_le_sqrt {M : ℕ} {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) : ∑ k : Fin M, ‖w k‖ ≤ Real.sqrt M := by
  have hsq : (∑ k : Fin M, ‖w k‖) ^ 2 ≤ M := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖w k‖)
    simpa [hw] using hcs
  calc ∑ k : Fin M, ‖w k‖ = Real.sqrt ((∑ k : Fin M, ‖w k‖) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm
    _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hsq

/-- Cauchy–Schwarz $M_q(\hat{y})$ bound for `spectralVec`:
`M_q(ŷ) ≤ √M * M_q(y)`. -/
theorem lem_transformMixing_momentBound_cs {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω} {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hy : IsDiscLMixing μ ℱ ℱplus y) {M K : ℕ} {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    discMomentBound μ (spectralVec y M K w) q ≤ Real.sqrt M * discMomentBound μ y q := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hM_fin : discMomentBoundENN μ y q ≠ ⊤ := (isDiscMBounded_iff.mp hy.mBounded q hq).ne
  have h_enn : discMomentBoundENN μ (spectralVec y M K w) q ≤
      ENNReal.ofReal (Real.sqrt M) * discMomentBoundENN μ y q := by
    rw [discMomentBoundENN_def]
    refine iSup_le fun i ↦ ?_
    have hsum_fn : spectralVec y M K w i =
        ∑ k : Fin M, w k • fun ω ↦ toComplexVecₗᵢ n (y (i * K + k) ω) := by
      ext ω a; simp [spectralVec_def]
    rw [hsum_fn]
    calc eLpNorm (∑ k : Fin M, w k • fun ω ↦ toComplexVecₗᵢ n (y (i * K + k) ω))
            (ENNReal.ofReal q) μ
        ≤ ∑ k : Fin M, eLpNorm (w k • fun ω ↦ toComplexVecₗᵢ n (y (i * K + k) ω))
            (ENNReal.ofReal q) μ := eLpNorm_sum_le hq1
      _ ≤ ∑ k : Fin M, ENNReal.ofReal ‖w k‖ * discMomentBoundENN μ y q := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [eLpNorm_const_smul, ← ofReal_norm]
          refine mul_le_mul' le_rfl ?_
          have hsm : AEStronglyMeasurable (fun ω ↦ toComplexVecₗᵢ n (y (i * K + k) ω)) μ :=
            ((toComplexVecₗᵢ n).continuous.comp_stronglyMeasurable
              ((hy.adapted (i * K + k)).mono (hy.pastFuture.le_past _))).aestronglyMeasurable
          refine (eLpNorm_mono_ae (g := y (i * K + k)) hsm
            (Eventually.of_forall fun ω ↦ by rw [toComplexVecₗᵢ_apply, norm_toComplexVec])).trans ?_
          rw [discMomentBoundENN_def]
          exact le_iSup (fun r : ℕ ↦ eLpNorm (y r) (ENNReal.ofReal q) μ) (i * K + k)
      _ = (∑ k : Fin M, ENNReal.ofReal ‖w k‖) * discMomentBoundENN μ y q :=
          (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (∑ k : Fin M, ‖w k‖) * discMomentBoundENN μ y q := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ norm_nonneg (w k)]
      _ ≤ ENNReal.ofReal (Real.sqrt M) * discMomentBoundENN μ y q :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (sum_norm_le_sqrt hw)) le_rfl
  rw [discMomentBound_def, discMomentBound_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_fin) h_enn).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)])

/-- Combined sharp $M_q(\hat{y})$ bound taking the minimum of the Cauchy–Schwarz and
$L$-mixing weighted-sum bounds. -/
theorem lem_transformMixing_momentBound_sharp {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} {w : Fin M → ℂ} (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1)
    {q : ℝ} (hq : 1 ≤ q) :
    discMomentBound μ (spectralVec y M K w) q ≤
      min (Real.sqrt M * discMomentBound μ y q)
        (2 * Real.sqrt (2 * (max q 2 - 1) *
          discMomentBound μ y (max q 2) * discMixingSum μ ℱplus y (max q 2))) :=
  le_min (lem_transformMixing_momentBound_cs hy hw hq)
    (lem_transformMixing_momentBound hy hzero hw hq)

private lemma norm_weight_le_one {M : ℕ} {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) (k : Fin M) : ‖w k‖ ≤ 1 := by
  have hsq : ‖w k‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j : Fin M ↦ ‖w j‖ ^ 2)
      (fun j _ ↦ sq_nonneg ‖w j‖) (Finset.mem_univ k)).trans_eq hw
  nlinarith [norm_nonneg (w k)]

private lemma discMixingCoeff_spectralVec_le_two_mul {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} {w : Fin M → ℂ} (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1)
    {q : ℝ} (hq : 1 ≤ q) (ℓ : ℕ) :
    discMixingCoeff μ (fun i ↦ ℱplus (i * K + (M - 1))) (spectralVec y M K w) q ℓ ≤
      2 * discMomentBound μ (spectralVec y M K w) q :=
  discMixingCoeff_le_two_mul_momentBound (fun i ↦ ℱplus (i * K + (M - 1)))
    (isDiscMBounded_iff.mpr fun p hp ↦ by
      rw [discMomentBoundENN_def]
      exact (iSup_le fun i ↦ eLpNorm_spectralVec_le hy hzero hw hp i).trans_lt
        ENNReal.ofReal_lt_top)
    hq ℓ

private lemma discMixingCoeff_spectralVec_le_weighted_tail_sum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    {M K : ℕ} (w : Fin M → ℂ) {q : ℝ} (hq : 1 ≤ q) {ℓ : ℕ} (hℓ : M - 1 ≤ ℓ * K) :
    discMixingCoeff μ (fun i ↦ ℱplus (i * K + (M - 1))) (spectralVec y M K w) q ℓ ≤
      ∑ k : Fin M, ‖w k‖ * discMixingCoeff μ ℱplus y q (ℓ * K + k.1 - (M - 1)) := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  let T : Fin M → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) := fun k ↦
    w k • (toComplexVecₗᵢ n).toContinuousLinearMap
  have hy_int : ∀ r : ℕ, Integrable (y r) μ := integrable_of_isDiscMBounded hy.mBounded
  have hfin_rhs : (∑ k : Fin M,
      ENNReal.ofReal ‖w k‖ * discMixingCoeffENN μ ℱplus y q (ℓ * K + k.1 - (M - 1))) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun k _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (discMixingCoeffENN_ne_top hy hq _).lt_top).ne
  have h_enn : discMixingCoeffENN μ (fun i ↦ ℱplus (i * K + (M - 1)))
      (spectralVec y M K w) q ℓ ≤
      ∑ k : Fin M, ENNReal.ofReal ‖w k‖ *
        discMixingCoeffENN μ ℱplus y q (ℓ * K + k.1 - (M - 1)) := by
    rw [discMixingCoeffENN_def]
    refine iSup_le fun i ↦ ?_
    have hsum_fn : spectralVec y M K w i.1 = ∑ k : Fin M, fun ω ↦ T k (y (i.1 * K + k) ω) := by
      ext ω a; simp [spectralVec_def, T]
    have hce_sum : μ[spectralVec y M K w i.1 | ℱplus ((i.1 - ℓ) * K + (M - 1))] =ᵐ[μ]
        fun ω ↦ ∑ k : Fin M, T k ((μ[y (i.1 * K + k) | ℱplus ((i.1 - ℓ) * K + (M - 1))]) ω) := by
      have h1 := condExp_finsetSum (μ := μ)
        (m := ℱplus ((i.1 - ℓ) * K + (M - 1))) (s := Finset.univ)
        (f := fun k ω ↦ T k (y (i.1 * K + k) ω))
        fun k _ ↦ (T k).integrable_comp (hy_int _)
      rw [hsum_fn]
      refine h1.trans ?_
      filter_upwards [(ae_ball_iff (Finset.univ : Finset (Fin M)).countable_toSet).mpr
        fun k _ ↦ (T k).comp_condExp_comm (hy_int _) (m := ℱplus ((i.1 - ℓ) * K + (M - 1)))]
        with ω hω
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ (hω k (Finset.mem_univ k)).symm
    have hdiff_ae : (fun ω ↦ spectralVec y M K w i.1 ω -
          (μ[spectralVec y M K w i.1 | ℱplus ((i.1 - ℓ) * K + (M - 1))]) ω) =ᵐ[μ]
        fun ω ↦ ∑ k : Fin M,
          T k (y (i.1 * K + k) ω - (μ[y (i.1 * K + k) | ℱplus ((i.1 - ℓ) * K + (M - 1))]) ω) := by
      filter_upwards [hce_sum] with ω hω
      rw [hω]
      have h0 : spectralVec y M K w i.1 ω = ∑ k : Fin M, T k (y (i.1 * K + k) ω) := by
        ext a; simp [spectralVec_def, T]
      rw [h0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (map_sub (T k) _ _).symm
    rw [eLpNorm_congr_ae hdiff_ae]
    have hfun_sum : (fun ω ↦ ∑ k : Fin M,
          T k (y (i.1 * K + k) ω - (μ[y (i.1 * K + k) | ℱplus ((i.1 - ℓ) * K + (M - 1))]) ω)) =
        ∑ k : Fin M, fun ω ↦
          T k (y (i.1 * K + k) ω - (μ[y (i.1 * K + k) | ℱplus ((i.1 - ℓ) * K + (M - 1))]) ω) :=
      funext fun ω ↦ (Finset.sum_apply ω Finset.univ (fun k ω' ↦
        T k (y (i.1 * K + k) ω' - (μ[y (i.1 * K + k) | ℱplus ((i.1 - ℓ) * K + (M - 1))]) ω'))).symm
    calc eLpNorm (fun ω ↦ ∑ k : Fin M,
            T k (y (i.1 * K + k) ω - (μ[y (i.1 * K + k) | ℱplus ((i.1 - ℓ) * K + (M - 1))]) ω))
            (ENNReal.ofReal q) μ
        ≤ ∑ k : Fin M, eLpNorm
            (fun ω ↦ T k (y (i.1 * K + k) ω -
              (μ[y (i.1 * K + k) | ℱplus ((i.1 - ℓ) * K + (M - 1))]) ω))
            (ENNReal.ofReal q) μ := by
          rw [hfun_sum]
          exact eLpNorm_sum_le hq1
      _ ≤ ∑ k : Fin M, ENNReal.ofReal ‖w k‖ * eLpNorm
            (fun ω ↦ y (i.1 * K + k) ω - (μ[y (i.1 * K + k) | ℱplus ((i.1 - ℓ) * K + (M - 1))]) ω)
            (ENNReal.ofReal q) μ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hTk : (fun ω ↦ T k (y (i.1 * K + k) ω -
              (μ[y (i.1 * K + k) | ℱplus ((i.1 - ℓ) * K + (M - 1))]) ω)) =
              w k • fun ω ↦ toComplexVecₗᵢ n (y (i.1 * K + k) ω -
                (μ[y (i.1 * K + k) | ℱplus ((i.1 - ℓ) * K + (M - 1))]) ω) := rfl
          rw [hTk, eLpNorm_const_smul, ← ofReal_norm]
          refine mul_le_mul' le_rfl ?_
          have hm_le : ℱplus ((i.1 - ℓ) * K + (M - 1)) ≤ mΩ :=
            hy.pastFuture.le_future ((i.1 - ℓ) * K + (M - 1))
          have hsm_y : StronglyMeasurable[mΩ] (y (i.1 * K + k)) :=
            (hy.adapted (i.1 * K + k)).mono (hy.pastFuture.le_past _)
          have hsm_ce : StronglyMeasurable[mΩ]
              (μ[y (i.1 * K + k) | ℱplus ((i.1 - ℓ) * K + (M - 1))]) :=
            (stronglyMeasurable_condExp (m := ℱplus ((i.1 - ℓ) * K + (M - 1)))).mono hm_le
          have hsm1 : AEStronglyMeasurable (fun ω ↦ toComplexVecₗᵢ n (y (i.1 * K + k) ω -
              (μ[y (i.1 * K + k) | ℱplus ((i.1 - ℓ) * K + (M - 1))]) ω)) μ :=
            ((toComplexVecₗᵢ n).continuous.comp_stronglyMeasurable
              (hsm_y.sub hsm_ce)).aestronglyMeasurable
          exact eLpNorm_mono_ae hsm1 (Eventually.of_forall fun ω ↦ by
            rw [toComplexVecₗᵢ_apply, norm_toComplexVec])
      _ ≤ ∑ k : Fin M, ENNReal.ofReal ‖w k‖ *
            discMixingCoeffENN μ ℱplus y q (ℓ * K + k.1 - (M - 1)) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul' le_rfl ?_
          have hiℓ : ℓ ≤ i.1 := i.2
          have hidx_le : ℓ * K + k.1 - (M - 1) ≤ i.1 * K + k.1 := by
            have hmul : ℓ * K ≤ i.1 * K := Nat.mul_le_mul_right K hiℓ
            omega
          have hidx_sub : (i.1 - ℓ) * K + (M - 1) =
              (i.1 * K + k.1) - (ℓ * K + k.1 - (M - 1)) := by
            rw [Nat.mul_sub_right_distrib]
            have hmul : ℓ * K ≤ i.1 * K := Nat.mul_le_mul_right K hiℓ
            omega
          rw [discMixingCoeffENN_def]
          refine (le_iSup (fun s : {s : ℕ // ℓ * K + k.1 - (M - 1) ≤ s} ↦
            eLpNorm (fun ω ↦ y s.1 ω - (μ[y s.1 | ℱplus (s.1 - (ℓ * K + k.1 - (M - 1)))]) ω)
              (ENNReal.ofReal q) μ) ⟨i.1 * K + k.1, hidx_le⟩).trans_eq' ?_
          rw [hidx_sub]
  simp_rw [discMixingCoeff_def]
  refine (ENNReal.toReal_mono hfin_rhs h_enn).trans_eq ?_
  rw [ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (discMixingCoeffENN_ne_top hy hq _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg (w k))]

private lemma discMixingCoeff_spectralVec_le_tail_sum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    {M K : ℕ} {w : Fin M → ℂ} (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1)
    {q : ℝ} (hq : 1 ≤ q) {ℓ : ℕ} (hℓ : M - 1 ≤ ℓ * K) :
    discMixingCoeff μ (fun i ↦ ℱplus (i * K + (M - 1))) (spectralVec y M K w) q ℓ ≤
      ∑ k : Fin M, discMixingCoeff μ ℱplus y q (ℓ * K + k.1 - (M - 1)) := by
  refine (discMixingCoeff_spectralVec_le_weighted_tail_sum hy w hq hℓ).trans ?_
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_of_le_one_left (discMixingCoeff_nonneg _ _ _ _ _) (norm_weight_le_one hw k)

private lemma mul_add_inj {M L₀ q₀ K : ℕ} (_hK : 1 ≤ K) (_hL₀ : M - 1 ≤ L₀ * K) :
    Function.Injective (fun p : ℕ × Fin K ↦ (p.1 + L₀) * K + (q₀ * K + p.2.1) - (M - 1)) := by
  intro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ heq
  dsimp only at heq
  have h1 : M - 1 ≤ (m₁ + L₀) * K + (q₀ * K + r₁.1) := by
    have : L₀ * K ≤ (m₁ + L₀) * K := Nat.mul_le_mul_right K (Nat.le_add_left L₀ m₁)
    omega
  have h2 : M - 1 ≤ (m₂ + L₀) * K + (q₀ * K + r₂.1) := by
    have : L₀ * K ≤ (m₂ + L₀) * K := Nat.mul_le_mul_right K (Nat.le_add_left L₀ m₂)
    omega
  have heq' : (m₁ + L₀ + q₀) * K + r₁.1 = (m₂ + L₀ + q₀) * K + r₂.1 := by
    have hsub := congrArg (· + (M - 1)) heq
    rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at hsub
    linarith
  have hm : m₁ = m₂ := by
    rcases lt_trichotomy (m₁ + L₀ + q₀) (m₂ + L₀ + q₀) with hlt | _ | hgt
    · exfalso
      have hr1 := r₁.isLt
      have : (m₁ + L₀ + q₀ + 1) * K ≤ (m₂ + L₀ + q₀) * K := Nat.mul_le_mul_right K hlt
      nlinarith
    · omega
    · exfalso
      have hr2 := r₂.isLt
      have : (m₂ + L₀ + q₀ + 1) * K ≤ (m₁ + L₀ + q₀) * K := Nat.mul_le_mul_right K hgt
      nlinarith
  subst hm
  have hr : r₁ = r₂ := Fin.ext (by omega)
  exact Prod.ext rfl hr

private noncomputable def fin_eq_prod_div_mod (M K : ℕ) (hK : 1 ≤ K) :
    Fin M ≃ {p : Fin (Nat.ceil ((M : ℝ) / K)) × Fin K // p.1.1 * K + p.2.1 < M} :=
  { toFun := fun k ↦
      ⟨(⟨k.1 / K, by
          have hkK : ((k.1 / K : ℕ) : ℝ) < (M : ℝ) / K := by
            calc ((k.1 / K : ℕ) : ℝ) ≤ (k.1 : ℝ) / K := by
                  rw [le_div_iff₀ (by exact_mod_cast hK : (0 : ℝ) < K)]
                  exact_mod_cast Nat.div_mul_le_self k.1 K
              _ < (M : ℝ) / K := div_lt_div_of_pos_right (by exact_mod_cast k.isLt)
                    (by exact_mod_cast hK)
          exact_mod_cast hkK.trans_le (Nat.le_ceil _)⟩,
        ⟨k.1 % K, Nat.mod_lt k.1 hK⟩),
        by
          dsimp only
          have hdm := Nat.div_add_mod k.1 K
          have hk := k.isLt
          nlinarith⟩
    invFun := fun p ↦ ⟨p.1.1.1 * K + p.1.2.1, p.2⟩
    left_inv := fun k ↦ Fin.ext (by
      have hdm := Nat.div_add_mod k.1 K
      linarith)
    right_inv := fun p ↦ by
      ext
      · dsimp only
        rw [mul_comm p.1.1.1 K, Nat.mul_add_div hK, Nat.div_eq_of_lt p.1.2.isLt, add_zero]
      · dsimp only
        rw [mul_comm p.1.1.1 K, Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.2.isLt] }

private lemma sub_one_le_ceil_mul (M K : ℕ) (hK : 1 ≤ K) :
    M - 1 ≤ Nat.ceil (((M : ℝ) - 1) / K) * K := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hle : ((M - 1 : ℕ) : ℝ) / K ≤ Nat.ceil (((M : ℝ) - 1) / K) := by
      rw [Nat.cast_sub (Nat.pos_of_ne_zero hM), Nat.cast_one]
      exact Nat.le_ceil _
    exact_mod_cast (div_le_iff₀ (by exact_mod_cast hK : (0 : ℝ) < K)).mp hle

private lemma spectralVec_tail_summable_and_le {γ : ℕ → ℝ} (hγ_nn : ∀ τ, 0 ≤ γ τ)
    (hγ_sum : Summable γ) (M K : ℕ) (hK : 1 ≤ K) :
    let L₀ : ℕ := Nat.ceil (((M : ℝ) - 1) / K)
    let tail : ℕ → ℝ := fun ℓ ↦
      if L₀ ≤ ℓ then ∑ k : Fin M, γ (ℓ * K + k.1 - (M - 1)) else 0
    Summable tail ∧ ∑' ℓ : ℕ, tail ℓ ≤ ((Nat.ceil ((M : ℝ) / K) : ℕ) : ℝ) * ∑' τ : ℕ, γ τ := by
  intro L₀ tail
  have hL₀ : M - 1 ≤ L₀ * K := sub_one_le_ceil_mul M K hK
  let N₀ : ℕ := Nat.ceil ((M : ℝ) / K)
  let bucket : Fin N₀ → ℕ → ℝ := fun q₀ m ↦
    ∑ r₀ : Fin K, if q₀.1 * K + r₀.1 < M then
      γ ((m + L₀) * K + (q₀.1 * K + r₀.1) - (M - 1)) else 0
  have hbucket_sum : ∀ q₀ : Fin N₀,
      Summable (bucket q₀) ∧ ∑' m : ℕ, bucket q₀ m ≤ ∑' τ : ℕ, γ τ := fun q₀ ↦ by
    let G : ℕ × Fin K → ℝ := fun p ↦ γ ((p.1 + L₀) * K + (q₀.1 * K + p.2.1) - (M - 1))
    have hG_sum : Summable G :=
      hγ_sum.comp_injective (mul_add_inj (M := M) (q₀ := q₀.1) hK hL₀)
    have hG_le : ∑' p : ℕ × Fin K, G p ≤ ∑' τ : ℕ, γ τ :=
      hG_sum.tsum_le_tsum_of_inj _ (mul_add_inj (M := M) (q₀ := q₀.1) hK hL₀)
        (fun _ _ ↦ hγ_nn _) (fun _ ↦ le_rfl) hγ_sum
    have hG_prod : Summable (fun m : ℕ ↦ ∑ r₀ : Fin K, G (m, r₀)) :=
      summable_sum fun r₀ _ ↦ hG_sum.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hG_eq : ∑' m : ℕ, (∑ r₀ : Fin K, G (m, r₀)) = ∑' p : ℕ × Fin K, G p := by
      rw [hG_sum.tsum_prod' fun _ ↦ (hasSum_fintype _).summable]
      exact tsum_congr fun _ ↦ (tsum_fintype _).symm
    have hle_b : ∀ m : ℕ, 0 ≤ bucket q₀ m ∧ bucket q₀ m ≤ ∑ r₀ : Fin K, G (m, r₀) := fun m ↦ by
      refine ⟨Finset.sum_nonneg fun r₀ _ ↦ ?_, Finset.sum_le_sum fun r₀ _ ↦ ?_⟩
      · split_ifs <;> [exact hγ_nn _; exact le_rfl]
      · split_ifs <;> [exact le_rfl; exact hγ_nn _]
    have hsum_b : Summable (bucket q₀) :=
      Summable.of_nonneg_of_le (fun m ↦ (hle_b m).1) (fun m ↦ (hle_b m).2) hG_prod
    refine ⟨hsum_b, ?_⟩
    calc ∑' m : ℕ, bucket q₀ m
        ≤ ∑' m : ℕ, ∑ r₀ : Fin K, G (m, r₀) :=
          hsum_b.tsum_le_tsum (fun m ↦ (hle_b m).2) hG_prod
      _ = ∑' p : ℕ × Fin K, G p := hG_eq
      _ ≤ ∑' τ : ℕ, γ τ := hG_le
  have hshift_eq : ∀ m : ℕ, tail (m + L₀) = ∑ q₀ : Fin N₀, bucket q₀ m := fun m ↦ by
    dsimp only [tail]
    simp only [Nat.le_add_left, ↓reduceIte]
    have heq1 : (∑ k : Fin M, γ ((m + L₀) * K + k.1 - (M - 1))) =
        ∑ p : {p : Fin N₀ × Fin K // p.1.1 * K + p.2.1 < M},
          γ ((m + L₀) * K + (p.1.1.1 * K + p.1.2.1) - (M - 1)) :=
      (Fintype.sum_equiv (fin_eq_prod_div_mod M K hK).symm
        (fun p ↦ γ ((m + L₀) * K + (p.1.1.1 * K + p.1.2.1) - (M - 1)))
        (fun k ↦ γ ((m + L₀) * K + k.1 - (M - 1))) fun _ ↦ rfl).symm
    rw [heq1, ← Finset.sum_subtype (Finset.univ.filter (fun p : Fin N₀ × Fin K ↦
      p.1.1 * K + p.2.1 < M)) (fun _ ↦ by simp)
      (fun p ↦ γ ((m + L₀) * K + (p.1.1 * K + p.2.1) - (M - 1)))]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hshift_sum : Summable (fun m : ℕ ↦ tail (m + L₀)) :=
    (summable_sum fun q₀ _ ↦ (hbucket_sum q₀).1).congr fun m ↦ (hshift_eq m).symm
  have htail_sum : Summable tail := (summable_nat_add_iff L₀).mp hshift_sum
  have htail_eq : ∑' ℓ : ℕ, tail ℓ = ∑' m : ℕ, tail (m + L₀) := by
    have hinj : Function.Injective (fun m : ℕ ↦ m + L₀) := fun _ _ h ↦ Nat.add_right_cancel h
    refine (hinj.tsum_eq (f := tail) fun ℓ hℓ ↦ ?_).symm
    dsimp only [tail] at hℓ
    by_cases hge : L₀ ≤ ℓ
    · exact ⟨ℓ - L₀, Nat.sub_add_cancel hge⟩
    · simp [hge] at hℓ
  refine ⟨htail_sum, ?_⟩
  rw [htail_eq]
  calc ∑' m : ℕ, tail (m + L₀)
      = ∑' m : ℕ, ∑ q₀ : Fin N₀, bucket q₀ m := tsum_congr hshift_eq
    _ = ∑ q₀ : Fin N₀, ∑' m : ℕ, bucket q₀ m :=
        Summable.tsum_finsetSum (s := Finset.univ) fun q₀ _ ↦ (hbucket_sum q₀).1
    _ ≤ ∑ _q₀ : Fin N₀, ∑' τ : ℕ, γ τ := Finset.sum_le_sum fun q₀ _ ↦ (hbucket_sum q₀).2
    _ = ((N₀ : ℕ) : ℝ) * ∑' τ : ℕ, γ τ := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma spectralVec_gammaSummable_and_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let 𝒢plus : ℕ → MeasurableSpace Ω := fun i ↦ ℱplus (i * K + (M - 1))
    let ŷ := spectralVec y M K w
    Summable (discMixingCoeff μ 𝒢plus ŷ q) ∧
      discMixingSum μ 𝒢plus ŷ q ≤
        2 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) * discMomentBound μ ŷ q +
          ((Nat.ceil ((M : ℝ) / K) : ℕ) : ℝ) * discMixingSum μ ℱplus y q := by
  intro 𝒢plus ŷ
  let L₀ : ℕ := Nat.ceil (((M : ℝ) - 1) / K)
  let head : ℕ → ℝ := fun ℓ ↦ if ℓ < L₀ then 2 * discMomentBound μ ŷ q else 0
  let tail : ℕ → ℝ := fun ℓ ↦
    if L₀ ≤ ℓ then ∑ k : Fin M, discMixingCoeff μ ℱplus y q (ℓ * K + k.1 - (M - 1)) else 0
  obtain ⟨htail_sum, htail_le⟩ := spectralVec_tail_summable_and_le
    (discMixingCoeff_nonneg μ ℱplus y q) (hy.gammaSummable q hq) M K hK
  have hhead_sum : Summable head :=
    summable_of_ne_finset_zero (s := Finset.range L₀) fun ℓ hℓ ↦ by
      dsimp only [head]; simp [Finset.mem_range.not.mp hℓ]
  have hhead_eq : ∑' ℓ : ℕ, head ℓ = ((L₀ : ℕ) : ℝ) * (2 * discMomentBound μ ŷ q) := by
    rw [tsum_eq_sum (s := Finset.range L₀) fun ℓ hℓ ↦ by
      dsimp only [head]; simp [Finset.mem_range.not.mp hℓ]]
    have hcon : ∑ ℓ ∈ Finset.range L₀, head ℓ =
        ∑ _ℓ ∈ Finset.range L₀, (2 * discMomentBound μ ŷ q) :=
      Finset.sum_congr rfl fun ℓ hℓ ↦ by
        dsimp only [head]; simp [Finset.mem_range.mp hℓ]
    rw [hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hL₀ : M - 1 ≤ L₀ * K := sub_one_le_ceil_mul M K hK
  have hdom : ∀ ℓ : ℕ, discMixingCoeff μ 𝒢plus ŷ q ℓ ≤ head ℓ + tail ℓ := fun ℓ ↦ by
    by_cases hlt : ℓ < L₀
    · have hhead : head ℓ = 2 * discMomentBound μ ŷ q := by dsimp only [head]; simp [hlt]
      have htail : tail ℓ = 0 := by dsimp only [tail]; simp [not_le.mpr hlt]
      rw [hhead, htail, add_zero]
      exact discMixingCoeff_spectralVec_le_two_mul hy hzero hw hq ℓ
    · have hge : L₀ ≤ ℓ := not_lt.mp hlt
      have hℓK : M - 1 ≤ ℓ * K := hL₀.trans (Nat.mul_le_mul_right K hge)
      have hhead : head ℓ = 0 := by dsimp only [head]; simp [hlt]
      have htail : tail ℓ = ∑ k : Fin M,
          discMixingCoeff μ ℱplus y q (ℓ * K + k.1 - (M - 1)) := by
        dsimp only [tail]; simp [hge]
      rw [hhead, htail, zero_add]
      exact discMixingCoeff_spectralVec_le_tail_sum hy hw hq hℓK
  have hγ_sum : Summable (discMixingCoeff μ 𝒢plus ŷ q) :=
    Summable.of_nonneg_of_le (discMixingCoeff_nonneg μ 𝒢plus ŷ q) hdom (hhead_sum.add htail_sum)
  refine ⟨hγ_sum, ?_⟩
  rw [discMixingSum_def]
  calc ∑' ℓ : ℕ, discMixingCoeff μ 𝒢plus ŷ q ℓ
      ≤ ∑' ℓ : ℕ, (head ℓ + tail ℓ) := hγ_sum.tsum_le_tsum hdom (hhead_sum.add htail_sum)
    _ = ∑' ℓ : ℕ, head ℓ + ∑' ℓ : ℕ, tail ℓ := hhead_sum.tsum_add htail_sum
    _ ≤ ((L₀ : ℕ) : ℝ) * (2 * discMomentBound μ ŷ q) +
          ((Nat.ceil ((M : ℝ) / K) : ℕ) : ℝ) * discMixingSum μ ℱplus y q :=
        add_le_add hhead_eq.le (by simpa only [discMixingSum_def] using htail_le)
    _ = 2 * ((L₀ : ℕ) : ℝ) * discMomentBound μ ŷ q +
          ((Nat.ceil ((M : ℝ) / K) : ℕ) : ℝ) * discMixingSum μ ℱplus y q := by ring

/-- `spectralVec` is discrete-time $L$-mixing with respect to `(ℱ (i * K + (M - 1)), ℱplus ...)`. -/
theorem lem_transformMixing_isDiscLMixing {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) :
    IsDiscLMixing μ (fun i ↦ ℱ (i * K + (M - 1))) (fun i ↦ ℱplus (i * K + (M - 1)))
      (spectralVec y M K w) where
  pastFuture := isDiscPastFuture_spectral hy.pastFuture M K
  adapted := stronglyMeasurable_spectralVec hy (pos_of_sum_norm_sq_eq_one hw) w
  mBounded := isDiscMBounded_iff.mpr fun q hq ↦ by
    rw [discMomentBoundENN_def]
    exact (iSup_le fun i ↦ eLpNorm_spectralVec_le hy hzero hw hq i).trans_lt ENNReal.ofReal_lt_top
  gammaSummable q hq := (spectralVec_gammaSummable_and_le hy hzero hK hw hq).1

/-- Repaired Welch/general mixing-sum bound for `spectralVec`,
keeping the sharp `⌈(M - 1) / K⌉` and `⌈M / K⌉` overlap factors. -/
theorem lem_transformMixing_mixingSum_repaired {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    discMixingSum μ (fun i ↦ ℱplus (i * K + (M - 1))) (spectralVec y M K w) q ≤
      2 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) *
          discMomentBound μ (spectralVec y M K w) q +
        ((Nat.ceil ((M : ℝ) / K) : ℕ) : ℝ) * discMixingSum μ ℱplus y q :=
  (spectralVec_gammaSummable_and_le hy hzero hK hw hq).2

/-- Expanded repaired mixing-sum bound for `spectralVec` in terms of `M_{q ∨ 2}(y)` and
`Γ_{d, q ∨ 2}(y)`. -/
theorem lem_transformMixing_mixingSum_expanded {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    discMixingSum μ (fun i ↦ ℱplus (i * K + (M - 1))) (spectralVec y M K w) q ≤
      4 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) *
          Real.sqrt (2 * (max q 2 - 1) *
            discMomentBound μ y (max q 2) * discMixingSum μ ℱplus y (max q 2)) +
        ((Nat.ceil ((M : ℝ) / K) : ℕ) : ℝ) * discMixingSum μ ℱplus y q := by
  have h1 := lem_transformMixing_mixingSum_repaired hy hzero hK hw hq
  have hM := lem_transformMixing_momentBound hy hzero (K := K) hw hq
  have hc : 0 ≤ 2 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) := by positivity
  refine h1.trans (add_le_add ?_ le_rfl)
  calc 2 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) *
        discMomentBound μ (spectralVec y M K w) q
      ≤ 2 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) *
          (2 * Real.sqrt (2 * (max q 2 - 1) *
            discMomentBound μ y (max q 2) * discMixingSum μ ℱplus y (max q 2))) :=
        mul_le_mul_of_nonneg_left hM hc
    _ = 4 * ((Nat.ceil (((M : ℝ) - 1) / K) : ℕ) : ℝ) *
          Real.sqrt (2 * (max q 2 - 1) *
            discMomentBound μ y (max q 2) * discMixingSum μ ℱplus y (max q 2)) := by ring

/-- Bartlett specialization (`K = M`) of `\label{lem:transformMixing}`: both the sharp discrete
bound and the literal bound with `Γ_q(floorEmbed y)` hold when `K = M ≥ 1`. -/
theorem lem_transformMixing_bartlett {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M : ℕ} (hM : 1 ≤ M) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    discMixingSum μ (fun i ↦ ℱplus (i * M + (M - 1))) (spectralVec y M M w) q ≤
      2 * ((M : ℝ) / M) * discMomentBound μ (spectralVec y M M w) q +
        contMixingSum μ (floorEmbed ℱplus) (floorEmbed y) q := by
  have hrep := lem_transformMixing_mixingSum_repaired hy hzero hM hw hq
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hceil1_nat : Nat.ceil (((M : ℝ) - 1) / M) ≤ 1 :=
    Nat.ceil_le.mpr (by rw [Nat.cast_one, div_le_one hMpos]; linarith)
  have hceil1 : ((Nat.ceil (((M : ℝ) - 1) / M) : ℕ) : ℝ) ≤ (M : ℝ) / M := by
    rw [div_self hMpos.ne']
    exact_mod_cast hceil1_nat
  have hceil2 : ((Nat.ceil ((M : ℝ) / M) : ℕ) : ℝ) = 1 := by
    rw [div_self hMpos.ne', Nat.ceil_one, Nat.cast_one]
  have hcont := discMixingSum_le_contMixingSum_floorEmbed hy hq
  have h1 : 2 * ((Nat.ceil (((M : ℝ) - 1) / M) : ℕ) : ℝ) *
      discMomentBound μ (spectralVec y M M w) q ≤
      2 * ((M : ℝ) / M) * discMomentBound μ (spectralVec y M M w) q := by
    have hnn := discMomentBound_nonneg μ (spectralVec y M M w) q
    nlinarith
  rw [hceil2, one_mul] at hrep
  exact hrep.trans (add_le_add h1 hcont)

/-- Cauchy–Schwarz tail mixing-sum bound for `spectralVec` on lags `ℓ ≥ ⌈(M - 1) / K⌉ + 1`. -/
lemma spectralVec_tail_cs_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let L₀ : ℕ := Nat.ceil (((M : ℝ) - 1) / K)
    ∑' m : ℕ, discMixingCoeff μ (fun i ↦ ℱplus (i * K + (M - 1)))
        (spectralVec y M K w) q (m + (L₀ + 1)) ≤
      (2 * Real.sqrt M / K) * discMixingSum μ ℱplus y q := by
  intro L₀
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hL₀ : M - 1 ≤ L₀ * K := sub_one_le_ceil_mul M K hK
  let γ := discMixingCoeff μ ℱplus y q
  have hcol : ∀ k : Fin M,
      Summable (fun m : ℕ ↦ ‖w k‖ * γ ((m + (L₀ + 1)) * K + k.1 - (M - 1))) ∧
      ∑' m : ℕ, ‖w k‖ * γ ((m + (L₀ + 1)) * K + k.1 - (M - 1)) ≤
        ‖w k‖ * ((2 / K) * discMixingSum μ ℱplus y q) := fun k ↦ by
    let c : ℕ := L₀ * K + k.1 - (M - 1)
    let b : ℕ × Fin K → ℕ := fun p ↦ c + (p.1 * K + p.2.1)
    have hb_inj : Function.Injective b := by
      intro ⟨m₁, r₁⟩ ⟨m₂, r₂⟩ h
      have h' : m₁ * K + r₁.1 = m₂ * K + r₂.1 := Nat.add_left_cancel h
      have hdiv := congrArg (· / K) h'
      have hmod := congrArg (· % K) h'
      rw [mul_comm m₁ K, mul_comm m₂ K, Nat.mul_add_div hK, Nat.mul_add_div hK,
        Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt, add_zero, add_zero] at hdiv
      rw [mul_comm m₁ K, mul_comm m₂ K, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] at hmod
      exact Prod.ext hdiv (Fin.ext hmod)
    have hG_sum : Summable (fun p : ℕ × Fin K ↦ γ (b p)) :=
      (hy.gammaSummable q hq).comp_injective hb_inj
    have hG_prod : Summable (fun m : ℕ ↦ ∑ r : Fin K, γ (b (m, r))) :=
      summable_sum fun r _ ↦ hG_sum.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hG_le : ∑' m : ℕ, ∑ r : Fin K, γ (b (m, r)) ≤ discMixingSum μ ℱplus y q := by
      have hG_eq : ∑' m : ℕ, (∑ r : Fin K, γ (b (m, r))) = ∑' p : ℕ × Fin K, γ (b p) := by
        rw [hG_sum.tsum_prod' fun _ ↦ (hasSum_fintype _).summable]
        exact tsum_congr fun _ ↦ (tsum_fintype _).symm
      rw [discMixingSum_def, hG_eq]
      exact hG_sum.tsum_le_tsum_of_inj _ hb_inj (fun _ _ ↦ discMixingCoeff_nonneg _ _ _ _ _)
        (fun _ ↦ le_rfl) (hy.gammaSummable q hq)
    have hpt : ∀ m : ℕ, γ ((m + (L₀ + 1)) * K + k.1 - (M - 1)) ≤
        (2 / K) * ∑ r : Fin K, γ (b (m, r)) := fun m ↦ by
      have hsum : (K : ℝ) * γ ((m + (L₀ + 1)) * K + k.1 - (M - 1)) ≤
          2 * ∑ r : Fin K, γ (b (m, r)) := by
        calc (K : ℝ) * γ ((m + (L₀ + 1)) * K + k.1 - (M - 1))
            = ∑ _r : Fin K, γ ((m + (L₀ + 1)) * K + k.1 - (M - 1)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r : Fin K, 2 * γ (b (m, r)) := by
              refine Finset.sum_le_sum fun r _ ↦ discMixingCoeff_anti_two_mul hy hq ?_
              have hmul : (m + (L₀ + 1)) * K = m * K + L₀ * K + K := by ring
              have hr := r.isLt
              dsimp only [b, c]; omega
          _ = 2 * ∑ r : Fin K, γ (b (m, r)) := (Finset.mul_sum _ _ _).symm
      rw [div_mul_eq_mul_div, le_div_iff₀ hKpos, mul_comm _ (K : ℝ)]
      exact hsum
    have hγm_sum : Summable (fun m : ℕ ↦ γ ((m + (L₀ + 1)) * K + k.1 - (M - 1))) :=
      Summable.of_nonneg_of_le (fun _ ↦ discMixingCoeff_nonneg _ _ _ _ _) hpt
        (hG_prod.mul_left _)
    refine ⟨hγm_sum.mul_left _, ?_⟩
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∑' m : ℕ, γ ((m + (L₀ + 1)) * K + k.1 - (M - 1))
        ≤ ∑' m : ℕ, (2 / K) * ∑ r : Fin K, γ (b (m, r)) :=
          hγm_sum.tsum_le_tsum hpt (hG_prod.mul_left _)
      _ = (2 / K) * ∑' m : ℕ, ∑ r : Fin K, γ (b (m, r)) := tsum_mul_left
      _ ≤ (2 / K) * discMixingSum μ ℱplus y q := mul_le_mul_of_nonneg_left hG_le (by positivity)
  have hŷ_mix := lem_transformMixing_isDiscLMixing hy hzero hK hw
  have htail_sum : Summable (fun m : ℕ ↦ discMixingCoeff μ (fun i ↦ ℱplus (i * K + (M - 1)))
      (spectralVec y M K w) q (m + (L₀ + 1))) :=
    (summable_nat_add_iff (L₀ + 1)).mpr (hŷ_mix.gammaSummable q hq)
  have hdom : ∀ m : ℕ, discMixingCoeff μ (fun i ↦ ℱplus (i * K + (M - 1)))
      (spectralVec y M K w) q (m + (L₀ + 1)) ≤
      ∑ k : Fin M, ‖w k‖ * γ ((m + (L₀ + 1)) * K + k.1 - (M - 1)) := fun m ↦
    discMixingCoeff_spectralVec_le_weighted_tail_sum hy w hq <|
      hL₀.trans (Nat.mul_le_mul_right K (by omega))
  calc ∑' m : ℕ, discMixingCoeff μ (fun i ↦ ℱplus (i * K + (M - 1)))
          (spectralVec y M K w) q (m + (L₀ + 1))
      ≤ ∑' m : ℕ, ∑ k : Fin M, ‖w k‖ * γ ((m + (L₀ + 1)) * K + k.1 - (M - 1)) :=
        htail_sum.tsum_le_tsum hdom (summable_sum fun k _ ↦ (hcol k).1)
    _ = ∑ k : Fin M, ∑' m : ℕ, ‖w k‖ * γ ((m + (L₀ + 1)) * K + k.1 - (M - 1)) :=
        Summable.tsum_finsetSum fun k _ ↦ (hcol k).1
    _ ≤ ∑ k : Fin M, ‖w k‖ * ((2 / K) * discMixingSum μ ℱplus y q) :=
        Finset.sum_le_sum fun k _ ↦ (hcol k).2
    _ = (∑ k : Fin M, ‖w k‖) * ((2 / K) * discMixingSum μ ℱplus y q) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ Real.sqrt M * ((2 / K) * discMixingSum μ ℱplus y q) :=
        mul_le_mul_of_nonneg_right (sum_norm_le_sqrt hw)
          (mul_nonneg (by positivity) (discMixingSum_nonneg _ _ _ _))
    _ = (2 * Real.sqrt M / K) * discMixingSum μ ℱplus y q := by ring

/-- Cauchy–Schwarz mixing-sum bound for `spectralVec` using factor-2 lag monotonicity on the
non-overlapping tail `ℓ ≥ ⌈(M - 1) / K⌉ + 1`. -/
theorem lem_transformMixing_mixingSum_cs {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ℱ ℱplus : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hy : IsDiscLMixing μ ℱ ℱplus y)
    (hzero : IsZeroMeanDisc μ y) {M K : ℕ} (hK : 1 ≤ K) {w : Fin M → ℂ}
    (hw : ∑ k : Fin M, ‖w k‖ ^ 2 = 1) {q : ℝ} (hq : 1 ≤ q) :
    let L₀ : ℕ := Nat.ceil (((M : ℝ) - 1) / K)
    discMixingSum μ (fun i ↦ ℱplus (i * K + (M - 1))) (spectralVec y M K w) q ≤
      2 * ((L₀ + 1 : ℕ) : ℝ) * discMomentBound μ (spectralVec y M K w) q +
        (2 * Real.sqrt M / K) * discMixingSum μ ℱplus y q := by
  intro L₀
  have hŷ_mix := lem_transformMixing_isDiscLMixing hy hzero hK hw
  rw [discMixingSum_def, ← (hŷ_mix.gammaSummable q hq).sum_add_tsum_nat_add (L₀ + 1)]
  refine add_le_add ?_ (spectralVec_tail_cs_le hy hzero hK hw hq)
  calc ∑ ℓ ∈ Finset.range (L₀ + 1), discMixingCoeff μ (fun i ↦ ℱplus (i * K + (M - 1)))
          (spectralVec y M K w) q ℓ
      ≤ ∑ _ℓ ∈ Finset.range (L₀ + 1), 2 * discMomentBound μ (spectralVec y M K w) q :=
        Finset.sum_le_sum fun ℓ _ ↦ discMixingCoeff_le_two_mul_momentBound _ hŷ_mix.mBounded hq ℓ
    _ = 2 * ((L₀ + 1 : ℕ) : ℝ) * discMomentBound μ (spectralVec y M K w) q := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

end SpectralVecMixing

end Papers.arxiv_2410_02951
