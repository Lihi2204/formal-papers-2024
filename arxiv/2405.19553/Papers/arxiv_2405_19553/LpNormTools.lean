module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalities
public import Papers.arxiv_2405_19553.SmcSystem
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Real-Valued `L^p(μ)` Norm Interface and SMC Operator Moment Helpers

Provides the real-valued `L^p(μ)` norm wrapper on Mathlib's `MeasureTheory.eLpNorm`,
monotonicity across exponents, Jensen's inequality for Markov kernels, `L^p` contractivity of
invariant transition operators, and expectation conservation for `q_{j,k}`.

## Main declarations

- `Papers.arxiv_2405_19553.lpNorm`: real-valued `L^p(μ)` norm via `MeasureTheory.eLpNorm`.
- `Papers.arxiv_2405_19553.lpNorm_eq_integral_rpow`,
  `Papers.arxiv_2405_19553.lpNorm_mono_exponent`,
  `Papers.arxiv_2405_19553.variance_le_lpNorm_sq`: integral and exponent-monotonicity API.
- `Papers.arxiv_2405_19553.variance_add_le_sqrt`,
  `Papers.arxiv_2405_19553.abs_integral_mul_le_sqrt_mul_sqrt`: Cauchy–Schwarz and variance
  triangle inequalities for bounded measurable functions.
- `Papers.arxiv_2405_19553.lpNorm_markovStepOp_le`,
  `Papers.arxiv_2405_19553.qOp_const_mul`,
  `Papers.arxiv_2405_19553.integral_qOp_eq`: `L^p` contractivity, scaling, and expectation
  transport along `q_{j,k}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_19553

section LpNormHelpers

variable {E : Type*} [MeasurableSpace E]

/-- Real-valued `L^p(μ)` norm built on Mathlib's `MeasureTheory.eLpNorm`. -/
def lpNorm (p : ℝ) (μ : Measure E) (f : E → ℝ) : ℝ :=
  (eLpNorm f (ENNReal.ofReal p) μ).toReal

lemma lpNorm_def (p : ℝ) (μ : Measure E) (f : E → ℝ) :
    lpNorm p μ f = (eLpNorm f (ENNReal.ofReal p) μ).toReal := by rfl

lemma lpNorm_nonneg (p : ℝ) (μ : Measure E) (f : E → ℝ) : 0 ≤ lpNorm p μ f :=
  ENNReal.toReal_nonneg

lemma isBoundedMeasurable_abs {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (fun x ↦ |f x|) := by
  rcases hf.exists_abs_le with ⟨M, hM⟩
  exact ⟨continuous_abs.measurable.comp hf.measurable, M, fun x ↦ by simpa [abs_abs] using hM x⟩

lemma isBoundedMeasurable_rpow_abs {f : E → ℝ} (hf : IsBoundedMeasurable f) {p : ℝ}
    (hp : 0 ≤ p) :
    IsBoundedMeasurable (fun x ↦ |f x| ^ p) := by
  rcases hf.exists_abs_le with ⟨M, hM⟩
  refine ⟨(continuous_abs.measurable.comp hf.measurable).pow measurable_const,
    (max M 0) ^ p, fun x ↦ ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  exact Real.rpow_le_rpow (abs_nonneg _) ((hM x).trans (le_max_left M 0)) hp

lemma memLp_of_isBoundedMeasurable {μ : Measure E} [IsFiniteMeasure μ] (p : ℝ)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) : MemLp f (ENNReal.ofReal p) μ := by
  rcases hf.exists_abs_le with ⟨M, hM⟩
  exact MemLp.of_bound hf.measurable.aestronglyMeasurable M
    (ae_of_all μ fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

lemma lpNorm_eq_integral_rpow {p : ℝ} (hp : 0 < p) (μ : Measure E) [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    lpNorm p μ f = (∫ x, |f x| ^ p ∂μ) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hptr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [lpNorm_def, eLpNorm_eq_eLpNorm' hp0 hptop hf.measurable.aestronglyMeasurable, hptr,
    eLpNorm'_eq_lintegral_eNorm]
  have hpt : (fun x ↦ ‖f x‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (|f x| ^ p) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hint := (isBoundedMeasurable_rpow_abs hf hp.le).integrable_finite (μ := μ)
  have hnn : 0 ≤ᵐ[μ] fun x ↦ |f x| ^ p :=
    ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, |f x| ^ p ∂μ) := by
    simp_rw [hpt]
    exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
  have hint_nn : 0 ≤ ∫ x, |f x| ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg hint_nn (one_div_nonneg.mpr hp.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]

lemma lpNorm_rpow_eq_integral {p : ℝ} (hp : 0 < p) (μ : Measure E) [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    lpNorm p μ f ^ p = ∫ x, |f x| ^ p ∂μ := by
  rw [lpNorm_eq_integral_rpow hp μ hf, ← Real.rpow_mul (integral_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) p), one_div_mul_cancel hp.ne', Real.rpow_one]

lemma lpNorm_two_sq_eq_integral_sq (μ : Measure E) [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    lpNorm 2 μ f ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  have h2 := lpNorm_rpow_eq_integral (p := 2) zero_lt_two μ hf
  norm_cast at h2
  simpa [sq_abs] using h2

lemma variance_le_lpNorm_two_sq (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    variance f μ ≤ lpNorm 2 μ f ^ 2 := by
  rw [variance_eq_sub (memLp_two_of_isBoundedMeasurable hf), lpNorm_two_sq_eq_integral_sq μ hf]
  simp only [Pi.pow_apply]
  linarith [sq_nonneg (∫ x, f x ∂μ)]

lemma lpNorm_mono_exponent {p q : ℝ} (hpq : p ≤ q) (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    lpNorm p μ f ≤ lpNorm q μ f := by
  rw [lpNorm_def, lpNorm_def]
  have hle := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := f) (ENNReal.ofReal_le_ofReal hpq)
  exact ENNReal.toReal_mono (memLp_of_isBoundedMeasurable (μ := μ) q hf).eLpNorm_lt_top.ne hle

lemma variance_le_lpNorm_sq {p : ℝ} (hp : 2 ≤ p) (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    variance f μ ≤ lpNorm p μ f ^ 2 := by
  have hle := lpNorm_mono_exponent hp μ hf
  exact (variance_le_lpNorm_two_sq μ hf).trans
    (pow_le_pow_left₀ (lpNorm_nonneg 2 μ f) hle 2)

lemma lpNorm_sq_eq {p : ℝ} (hp : 0 < p) (μ : Measure E) [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    lpNorm p μ (fun x ↦ f x ^ 2) = lpNorm (2 * p) μ f ^ 2 := by
  have hp2 : 0 < 2 * p := by positivity
  have hfsq : IsBoundedMeasurable (fun x ↦ f x ^ 2) := hf.pow 2
  rw [lpNorm_eq_integral_rpow hp μ hfsq, lpNorm_eq_integral_rpow hp2 μ hf]
  have h1 : (fun x ↦ |f x ^ 2| ^ p) = fun x ↦ |f x| ^ (2 * p) := by
    ext x
    rw [abs_pow, ← Real.rpow_natCast |f x| 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
  rw [h1]
  have hint_nn : 0 ≤ ∫ x, |f x| ^ (2 * p) ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_natCast ((∫ x, |f x| ^ (2 * p) ∂μ) ^ (1 / (2 * p))) 2,
    ← Real.rpow_mul hint_nn, Nat.cast_ofNat]
  congr 1
  field_simp [hp.ne']

lemma lpNorm_abs (p : ℝ) (μ : Measure E) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    lpNorm p μ (fun x ↦ |f x|) = lpNorm p μ f := by
  simp only [lpNorm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (isBoundedMeasurable_abs hf).measurable.aestronglyMeasurable
    hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs])

lemma lpNorm_const_mul (p : ℝ) (μ : Measure E) (c : ℝ) (f : E → ℝ) :
    lpNorm p μ (fun x ↦ c * f x) = |c| * lpNorm p μ f := by
  simp only [lpNorm_def]
  have heq : (fun x ↦ c * f x) = c • f := rfl
  rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c)]

lemma lpNorm_one {p : ℝ} (hp : 0 < p) (μ : Measure E) [IsProbabilityMeasure μ] :
    lpNorm p μ (1 : E → ℝ) = 1 := by
  have h1 : IsBoundedMeasurable (1 : E → ℝ) := isBoundedMeasurable_const 1
  have h := lpNorm_eq_integral_rpow hp μ h1
  simpa [integral_const] using h

lemma lpNorm_le_of_abs_le {p : ℝ} (hp : 0 < p) (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) :
    lpNorm p μ f ≤ M := by
  have hle : eLpNorm f (ENNReal.ofReal p) μ ≤ eLpNorm (fun _ : E ↦ M) (ENNReal.ofReal p) μ :=
    eLpNorm_mono_real hf.measurable.aestronglyMeasurable
      fun x ↦ (Real.norm_eq_abs _).trans_le (hfM x)
  have hc : lpNorm p μ (fun _ : E ↦ M) = M := by
    have heq : (fun _ : E ↦ M) = fun x ↦ M * (1 : E → ℝ) x := by ext; simp
    rw [heq, lpNorm_const_mul, lpNorm_one hp μ, abs_of_nonneg hM, mul_one]
  calc lpNorm p μ f = (eLpNorm f (ENNReal.ofReal p) μ).toReal := rfl
    _ ≤ (eLpNorm (fun _ : E ↦ M) (ENNReal.ofReal p) μ).toReal :=
      ENNReal.toReal_mono
        (memLp_of_isBoundedMeasurable (μ := μ) p
          (isBoundedMeasurable_const M)).eLpNorm_lt_top.ne hle
    _ = M := hc

lemma lpNorm_mono {p : ℝ} (μ : Measure E) [IsFiniteMeasure μ]
    {f g : E → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g)
    (hle : ∀ x, |f x| ≤ |g x|) : lpNorm p μ f ≤ lpNorm p μ g := by
  rw [lpNorm_def, lpNorm_def]
  exact ENNReal.toReal_mono
    (memLp_of_isBoundedMeasurable (μ := μ) p hg).eLpNorm_lt_top.ne
    (eLpNorm_mono hf.measurable.aestronglyMeasurable
      fun x ↦ by simpa [Real.norm_eq_abs] using hle x)

lemma lpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (μ : Measure E) [IsFiniteMeasure μ]
    {f g : E → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    lpNorm p μ (fun x ↦ f x + g x) ≤ lpNorm p μ f + lpNorm p μ g := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hf_m := memLp_of_isBoundedMeasurable (μ := μ) p hf
  have hg_m := memLp_of_isBoundedMeasurable (μ := μ) p hg
  have htri : eLpNorm (f + g) (ENNReal.ofReal p) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ + eLpNorm g (ENNReal.ofReal p) μ :=
    eLpNorm_add_le hp1
  calc lpNorm p μ (fun x ↦ f x + g x)
      = (eLpNorm (f + g) (ENNReal.ofReal p) μ).toReal := rfl
    _ ≤ (eLpNorm f (ENNReal.ofReal p) μ + eLpNorm g (ENNReal.ofReal p) μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨hf_m.eLpNorm_lt_top.ne, hg_m.eLpNorm_lt_top.ne⟩) htri
    _ = lpNorm p μ f + lpNorm p μ g :=
        ENNReal.toReal_add hf_m.eLpNorm_lt_top.ne hg_m.eLpNorm_lt_top.ne

lemma abs_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] (τ : Measure Ω)
    [IsFiniteMeasure τ] {u v : Ω → ℝ} (hu : IsBoundedMeasurable u)
    (hv : IsBoundedMeasurable v) :
    |∫ ω, u ω * v ω ∂τ| ≤ Real.sqrt (∫ ω, u ω ^ 2 ∂τ) * Real.sqrt (∫ ω, v ω ^ 2 ∂τ) := by
  let A : ℝ := ∫ ω, u ω ^ 2 ∂τ
  let B : ℝ := ∫ ω, u ω * v ω ∂τ
  let C : ℝ := ∫ ω, v ω ^ 2 ∂τ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hu2 : IsBoundedMeasurable (fun ω ↦ u ω ^ 2) := hu.pow 2
  have huv : IsBoundedMeasurable (fun ω ↦ u ω * v ω) := hu.mul hv
  have hv2 : IsBoundedMeasurable (fun ω ↦ v ω ^ 2) := hv.pow 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hpt : (fun ω ↦ (t * u ω + v ω) ^ 2) =
        fun ω ↦ (t ^ 2 * u ω ^ 2 + 2 * t * (u ω * v ω)) + v ω ^ 2 := by ext ω; ring
    have h1 : IsBoundedMeasurable (fun ω ↦ t ^ 2 * u ω ^ 2) := hu2.const_mul (t ^ 2)
    have h2 : IsBoundedMeasurable (fun ω ↦ 2 * t * (u ω * v ω)) := huv.const_mul (2 * t)
    have h12 : IsBoundedMeasurable (fun ω ↦ t ^ 2 * u ω ^ 2 + 2 * t * (u ω * v ω)) := h1.add h2
    have hnn : 0 ≤ ∫ ω, (t * u ω + v ω) ^ 2 ∂τ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hpt, integral_add h12.integrable_finite hv2.integrable_finite,
      integral_add h1.integrable_finite h2.integrable_finite,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have hq := hquad (-(C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_add] at hq
        have hcalc : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by field_simp [hBne]; ring
        linarith
      rw [hB0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad (-B / A)
      have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hA0]; ring
      rw [hcalc, div_nonneg_iff] at hq
      rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  calc |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hB2
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

lemma variance_add_le_sqrt {Ω : Type*} [MeasurableSpace Ω] (τ : Measure Ω)
    [IsProbabilityMeasure τ] {u v : Ω → ℝ} (hu : IsBoundedMeasurable u)
    (hv : IsBoundedMeasurable v) :
    Real.sqrt (variance (fun ω ↦ u ω + v ω) τ) ≤
      Real.sqrt (variance u τ) + Real.sqrt (variance v τ) := by
  let mu : ℝ := ∫ ω, u ω ∂τ
  let mv : ℝ := ∫ ω, v ω ∂τ
  let du : Ω → ℝ := fun ω ↦ u ω - mu
  let dv : Ω → ℝ := fun ω ↦ v ω - mv
  have hdu : IsBoundedMeasurable du := hu.sub (isBoundedMeasurable_const mu)
  have hdv : IsBoundedMeasurable dv := hv.sub (isBoundedMeasurable_const mv)
  have hvu : variance u τ = ∫ ω, du ω ^ 2 ∂τ := variance_eq_integral hu.measurable.aemeasurable
  have hvv : variance v τ = ∫ ω, dv ω ^ 2 ∂τ := variance_eq_integral hv.measurable.aemeasurable
  have huv_bm : IsBoundedMeasurable (fun ω ↦ u ω + v ω) := hu.add hv
  have hm : ∫ ω, (u ω + v ω) ∂τ = mu + mv :=
    integral_add hu.integrable_finite hv.integrable_finite
  have hvuv : variance (fun ω ↦ u ω + v ω) τ = ∫ ω, (du ω + dv ω) ^ 2 ∂τ := by
    rw [variance_eq_integral huv_bm.measurable.aemeasurable, hm]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [du, dv]; ring)
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt τ hdu hdv
  have hexp : ∫ ω, (du ω + dv ω) ^ 2 ∂τ =
      ∫ ω, du ω ^ 2 ∂τ + 2 * ∫ ω, du ω * dv ω ∂τ + ∫ ω, dv ω ^ 2 ∂τ := by
    have hdu2 : IsBoundedMeasurable (fun ω ↦ du ω ^ 2) := hdu.pow 2
    have hduv : IsBoundedMeasurable (fun ω ↦ 2 * (du ω * dv ω)) := (hdu.mul hdv).const_mul 2
    have hdv2 : IsBoundedMeasurable (fun ω ↦ dv ω ^ 2) := hdv.pow 2
    have h12 : IsBoundedMeasurable (fun ω ↦ du ω ^ 2 + 2 * (du ω * dv ω)) := hdu2.add hduv
    have hpt : (fun ω ↦ (du ω + dv ω) ^ 2) =
        fun ω ↦ (du ω ^ 2 + 2 * (du ω * dv ω)) + dv ω ^ 2 := by ext ω; ring
    rw [hpt, integral_add h12.integrable_finite hdv2.integrable_finite,
      integral_add hdu2.integrable_finite hduv.integrable_finite, integral_const_mul]
  have hcs' : ∫ ω, du ω * dv ω ∂τ ≤ Real.sqrt (variance u τ) * Real.sqrt (variance v τ) :=
    (le_abs_self _).trans (by simpa [hvu, hvv] using hcs)
  have hsum_sq : variance (fun ω ↦ u ω + v ω) τ ≤
      (Real.sqrt (variance u τ) + Real.sqrt (variance v τ)) ^ 2 := by
    rw [hvuv, hexp, ← hvu, ← hvv]
    have h1 := Real.mul_self_sqrt (variance_nonneg u τ)
    have h2 := Real.mul_self_sqrt (variance_nonneg v τ)
    nlinarith [sq_nonneg (Real.sqrt (variance u τ) + Real.sqrt (variance v τ))]
  exact (Real.sqrt_le_sqrt hsum_sq).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

lemma rpow_integral_le_integral_rpow_kernel (κ : Kernel E E) [IsMarkovKernel κ] {p : ℝ}
    (hp : 1 ≤ p) {u : E → ℝ} (hu : IsBoundedMeasurable u) (hu_nn : ∀ y, 0 ≤ u y) (x : E) :
    (∫ y, u y ∂(κ x)) ^ p ≤ ∫ y, u y ^ p ∂(κ x) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ p) := convexOn_rpow hp
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ p) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (by linarith)).continuousOn
  have hup_bm : IsBoundedMeasurable (fun y ↦ u y ^ p) := by
    have heq : (fun y ↦ u y ^ p) = fun y ↦ |u y| ^ p := by
      ext y; rw [abs_of_nonneg (hu_nn y)]
    rw [heq]
    exact isBoundedMeasurable_rpow_abs hu (by linarith)
  exact hconv.map_integral_le hcont isClosed_Ici (ae_of_all _ hu_nn) hu.integrable_finite
    hup_bm.integrable_finite

lemma lpNorm_markovStepOp_le (κ : Kernel E E) [IsMarkovKernel κ] {μ : Measure E}
    [IsProbabilityMeasure μ]
    (hinv : ∀ h : E → ℝ, IsBoundedMeasurable h → ∫ x, markovStepOp κ h x ∂μ = ∫ x, h x ∂μ)
    {p : ℝ} (hp : 1 ≤ p) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    lpNorm p μ (markovStepOp κ f) ≤ lpNorm p μ f := by
  have hp_pos : 0 < p := by linarith
  have hPf_bm := isBoundedMeasurable_markovStepOp κ hf
  have hf_abs_bm := isBoundedMeasurable_abs hf
  have hfp_bm := isBoundedMeasurable_rpow_abs hf hp_pos.le
  have hpt : ∀ x, |markovStepOp κ f x| ^ p ≤ markovStepOp κ (fun y ↦ |f y| ^ p) x := fun x ↦ by
    have h1 : |markovStepOp κ f x| ≤ ∫ y, |f y| ∂(κ x) := by
      rw [markovStepOp_apply, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm f).trans_eq (by simp [Real.norm_eq_abs])
    have h2 : |markovStepOp κ f x| ^ p ≤ (∫ y, |f y| ∂(κ x)) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) h1 hp_pos.le
    exact h2.trans (rpow_integral_le_integral_rpow_kernel κ hp hf_abs_bm (fun _ ↦ abs_nonneg _) x)
  have hint : ∫ x, |markovStepOp κ f x| ^ p ∂μ ≤ ∫ x, |f x| ^ p ∂μ := by
    calc ∫ x, |markovStepOp κ f x| ^ p ∂μ
        ≤ ∫ x, markovStepOp κ (fun y ↦ |f y| ^ p) x ∂μ :=
          integral_mono (isBoundedMeasurable_rpow_abs hPf_bm hp_pos.le).integrable_finite
            (isBoundedMeasurable_markovStepOp κ hfp_bm).integrable_finite hpt
      _ = ∫ x, |f x| ^ p ∂μ := hinv _ hfp_bm
  rw [lpNorm_eq_integral_rpow hp_pos μ hPf_bm, lpNorm_eq_integral_rpow hp_pos μ hf]
  exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint
    (one_div_nonneg.mpr hp_pos.le)

lemma qOp_const_mul {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (c : ℝ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps) (f : E → ℝ) (x : E) :
    qOp gBar P j k (fun y ↦ c * f y) x = c * qOp gBar P j k f x := by
  induction k, hjk using Nat.le_induction generalizing f with
  | base => simp
  | succ m hm ih =>
    have hm_lt : m < steps := hk
    rw [← qOp_comp gBar P hm (Nat.le_succ m) hk (fun y ↦ c * f y),
      ← qOp_comp gBar P hm (Nat.le_succ m) hk f]
    have hstep : qOp gBar P m (m + 1) (fun y ↦ c * f y) =
        fun z ↦ c * qOp gBar P m (m + 1) f z := by
      ext z
      rw [qOp_succ_left gBar P (Nat.lt_succ_self m) hk, qOp_self,
        qOp_succ_left gBar P (Nat.lt_succ_self m) hk, qOp_self]
      simp only [qStep_apply, integral_const_mul]
      ring
    rw [hstep, ih (le_of_lt hm_lt) (qOp gBar P m (m + 1) f)]

lemma integral_qOp_eq {steps : ℕ} (μ : Fin (steps + 1) → Measure E)
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (hq_step : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, qStep (gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x ∂(μ j.castSucc) =
        ∫ x, h x ∂(μ j.succ))
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps) {h : E → ℝ} (hh : IsBoundedMeasurable h) :
    ∫ x, qOp gBar P j k h x ∂(μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) =
      ∫ x, h x ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩) := by
  induction k, hjk using Nat.le_induction generalizing h with
  | base => simp
  | succ m hm ih =>
    have hm_lt : m < steps := hk
    have hqm : IsBoundedMeasurable
        (qStep (gBar ⟨m, hm_lt⟩) (P ⟨m + 1, Nat.succ_lt_succ hm_lt⟩) h) :=
      isBoundedMeasurable_qStep (hg_bm ⟨m, hm_lt⟩) _ hh
    rw [← qOp_comp gBar P hm (Nat.le_succ m) hk h,
      qOp_succ_left gBar P (Nat.lt_succ_self m) hk h, qOp_self, ih (le_of_lt hm_lt) hqm]
    exact hq_step ⟨m, hm_lt⟩ h hh

end LpNormHelpers

end Papers.arxiv_2405_19553
