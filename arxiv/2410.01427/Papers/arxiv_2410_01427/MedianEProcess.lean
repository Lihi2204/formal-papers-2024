module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Regularized e-processes:
   Anytime valid inference with knowledge-based efficiency gains", arXiv:2410.01427 (v4),
   https://arxiv.org/abs/2410.01427, DOI: https://doi.org/10.3150/25-bej1939. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01427.GaussianSavageDickey

import PaperLib.Statistics.Bayesian.TiltedChannel
import Mathlib.Probability.Independence.InfinitePi

/-!
# Dey–Martin–Williams Predictable Loss-Difference and Median E-Processes

Predictable loss-difference quasi-likelihood e-processes `lossDiffEProcess`, sharp `/ 2`
Hoeffding bounded-difference MGF bound (and Rademacher refutation of `/ 4`), asymmetric median
possibility contour `medianSkewContour`, and continuous uniform `[-1, 1]` sequential median
witnesses (`arXiv:2410.01427v4`).

## Main declarations

- `Papers.arxiv_2410_01427.absLoss`, `Papers.arxiv_2410_01427.abs_absLoss_sub_absLoss_le`,
  `Papers.arxiv_2410_01427.lossDiffEProcess`,
  `Papers.arxiv_2410_01427.integral_exp_neg_mul_le_of_ae_abs_le`,
  `Papers.arxiv_2410_01427.exists_probMeasure_absLoss_gt_quarter_mgf`,
  `Papers.arxiv_2410_01427.isTestSupermartingale_lossDiffEProcess`,
  `Papers.arxiv_2410_01427.isEProcess_lossDiffEProcess`,
  `Papers.arxiv_2410_01427.isTestSupermartingale_lossDiffEProcess_of_quad_excess_risk`,
  `Papers.arxiv_2410_01427.isEProcess_lossDiffEProcess_of_quad_excess_risk`.
- `Papers.arxiv_2410_01427.medianSkewContour`,
  `Papers.arxiv_2410_01427.isNormalPossibilityContour_medianSkewContour`,
  `Papers.arxiv_2410_01427.possUpperProb_medianSkewContour_Iio_zero`,
  `Papers.arxiv_2410_01427.possLowerProb_medianSkewContour_Ici_zero`,
  `Papers.arxiv_2410_01427.possLowerProb_medianSkewContour_Ioi_zero`.
- `Papers.arxiv_2410_01427.unifNegOneOne`,
  `Papers.arxiv_2410_01427.integral_absLoss_sub_unifNegOneOne`,
  `Papers.arxiv_2410_01427.clampedLagEstimator`,
  `Papers.arxiv_2410_01427.isEProcess_lossDiffEProcess_unifNegOneOne`,
  `Papers.arxiv_2410_01427.exists_nontrivial_lossDiffEProcess_unifNegOneOne`,
  `Papers.arxiv_2410_01427.exists_ac_counterexample_median_local_density_eProcess`.

## Source correspondence

Reference: `imeval.tex` (`arXiv:2410.01427v4`):
- `\label{SS:gue}`: `absLoss`, `lossDiffEProcess`, `integral_exp_neg_mul_le_of_ae_abs_le`,
  `exists_probMeasure_absLoss_gt_quarter_mgf`, `isTestSupermartingale_lossDiffEProcess`,
  `isEProcess_lossDiffEProcess`, `isEProcess_lossDiffEProcess_of_quad_excess_risk`,
  `medianSkewContour`, `possLowerProb_medianSkewContour_Ici_zero`,
  `possLowerProb_medianSkewContour_Ioi_zero`, `unifNegOneOne`, `clampedLagEstimator`,
  `exists_nontrivial_lossDiffEProcess_unifNegOneOne`,
  `exists_ac_counterexample_median_local_density_eProcess`.

## Formalization notes

See `Papers/arxiv_2410_01427/README.md` (`## Formalization Notes`): Hoeffding width-$2|t - \theta|$
exponent `/ 2` vs `/ 4` (lines 915–917, refuted in `exists_probMeasure_absLoss_gt_quarter_mgf`),
insufficiency of local median density $p_\omega(\theta) \ge \varepsilon$ with
$\eta \le 2\varepsilon$ on absolutely continuous distributions without global quadratic excess-risk
control (line 920, refuted in `exists_ac_counterexample_median_local_density_eProcess` and repaired
via `isEProcess_lossDiffEProcess_of_quad_excess_risk`), and `[0, ∞)` vs `(0, ∞)` endpoint evaluation
for `medianSkewContour` (lines 923–924).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2410_01427

/-! ### 3. Dey–Martin–Williams predictable loss-difference / median e-process -/

section LossDiffMedian
/-- Scalar absolute-deviation loss $L_t(z) = |z - t|$. -/
def absLoss (t z : ℝ) : ℝ := |z - t|
/-- Unfolded definition of `absLoss t z`. -/
theorem absLoss_def (t z : ℝ) : absLoss t z = |z - t| := rfl
/-- Pointwise evaluation formula `absLoss t z = |z - t|`. -/
@[simp, grind =] theorem absLoss_apply (t z : ℝ) : absLoss t z = |z - t| := rfl
/-- `absLoss` is `1`-Lipschitz in `t` uniformly in `z : ℝ`. -/
theorem abs_absLoss_sub_absLoss_le (t θ z : ℝ) : |absLoss t z - absLoss θ z| ≤ |t - θ| := by
  simpa only [absLoss_apply, sub_sub_sub_cancel_left, abs_sub_comm] using
    abs_abs_sub_abs_le_abs_sub (z - t) (z - θ)
/-- Joint measurability of `Function.uncurry absLoss` on `ℝ × ℝ`. -/
theorem measurable_uncurry_absLoss : Measurable (Function.uncurry absLoss) :=
  (continuous_snd.sub continuous_fst).abs.measurable
/-- Measurability of `absLoss t` for fixed `t : ℝ`. -/
@[fun_prop] theorem measurable_absLoss (t : ℝ) : Measurable (absLoss t) :=
  measurable_uncurry_absLoss.comp (measurable_const.prodMk measurable_id)
/-- Dey–Martin–Williams predictable loss-difference quasi-likelihood process
$\mathfrak{e}_\theta^n(z) = \exp[-\eta \sum_{i=0}^{n-1} \{L_{\hat\theta^i(z)}(z_i) -
L_\theta(z_i)\}]$. -/
noncomputable def lossDiffEProcess {Θ 𝓧 : Type*} (L : Θ → 𝓧 → ℝ) (η : ℝ)
    (θHat : ℕ → (ℕ → 𝓧) → Θ) (θ : Θ) (n : ℕ) (z : ℕ → 𝓧) : ℝ :=
  Real.exp (-η * ∑ i ∈ Finset.range n, (L (θHat i z) (z i) - L θ (z i)))
/-- Unfolded definition of `lossDiffEProcess L η θHat θ n z`. -/
theorem lossDiffEProcess_def {Θ 𝓧 : Type*} (L : Θ → 𝓧 → ℝ) (η : ℝ)
    (θHat : ℕ → (ℕ → 𝓧) → Θ) (θ : Θ) (n : ℕ) (z : ℕ → 𝓧) :
    lossDiffEProcess L η θHat θ n z =
      Real.exp (-η * ∑ i ∈ Finset.range n, (L (θHat i z) (z i) - L θ (z i))) := rfl
/-- At horizon `0`, `lossDiffEProcess L η θHat θ 0 z` equals `1`. -/
@[simp, grind =] theorem lossDiffEProcess_zero {Θ 𝓧 : Type*} (L : Θ → 𝓧 → ℝ) (η : ℝ)
    (θHat : ℕ → (ℕ → 𝓧) → Θ) (θ : Θ) (z : ℕ → 𝓧) :
    lossDiffEProcess L η θHat θ 0 z = 1 := by simp [lossDiffEProcess]
/-- Multiplicative one-step recursion for `lossDiffEProcess` at `n + 1`. -/
theorem lossDiffEProcess_succ {Θ 𝓧 : Type*} (L : Θ → 𝓧 → ℝ) (η : ℝ)
    (θHat : ℕ → (ℕ → 𝓧) → Θ) (θ : Θ) (n : ℕ) (z : ℕ → 𝓧) :
    lossDiffEProcess L η θHat θ (n + 1) z =
      lossDiffEProcess L η θHat θ n z * Real.exp (-η * (L (θHat n z) (z n) - L θ (z n))) := by
  simp only [lossDiffEProcess_def, Finset.sum_range_succ, mul_add, Real.exp_add]
/-- Strict positivity of `lossDiffEProcess`. -/
theorem lossDiffEProcess_pos {Θ 𝓧 : Type*} (L : Θ → 𝓧 → ℝ) (η : ℝ)
    (θHat : ℕ → (ℕ → 𝓧) → Θ) (θ : Θ) (n : ℕ) (z : ℕ → 𝓧) :
    0 < lossDiffEProcess L η θHat θ n z := Real.exp_pos _
/-- Nonnegativity of `lossDiffEProcess`. -/
theorem lossDiffEProcess_nonneg {Θ 𝓧 : Type*} (L : Θ → 𝓧 → ℝ) (η : ℝ)
    (θHat : ℕ → (ℕ → 𝓧) → Θ) (θ : Θ) (n : ℕ) (z : ℕ → 𝓧) :
    0 ≤ lossDiffEProcess L η θHat θ n z := (lossDiffEProcess_pos L η θHat θ n z).le
/-- Strong adaptation of `lossDiffEProcess` to `seqPrefixFiltration 𝓧`. -/
theorem stronglyAdapted_lossDiffEProcess {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    {L : Θ → 𝓧 → ℝ} (hL : Measurable (Function.uncurry L)) (η : ℝ)
    {θHat : ℕ → (ℕ → 𝓧) → Θ}
    (hθHat : ∀ k, Measurable[seqPrefixFiltration 𝓧 k] (θHat k)) (θ : Θ) :
    StronglyAdapted (seqPrefixFiltration 𝓧) (lossDiffEProcess L η θHat θ) := fun n ↦ by
  let ℱ := seqPrefixFiltration 𝓧
  have hmeas : ∀ m, Measurable[ℱ m] (lossDiffEProcess L η θHat θ m) := fun m ↦ by
    induction m with
    | zero =>
      rw [show lossDiffEProcess L η θHat θ 0 = fun _ ↦ 1 from funext fun _ ↦ by simp]
      exact measurable_const
    | succ k ih =>
      rw [funext (lossDiffEProcess_succ L η θHat θ k)]
      have hθ_k : Measurable[ℱ (k + 1)] (θHat k) := (hθHat k).mono (ℱ.mono k.le_succ) le_rfl
      have hz_k : Measurable[ℱ (k + 1)] (fun z : ℕ → 𝓧 ↦ z k) :=
        measurable_coord_seqPrefixFiltration (Nat.lt_succ_self k)
      exact (ih.mono (ℱ.mono k.le_succ) le_rfl).mul
        (Real.measurable_exp.comp (((hL.comp (hθ_k.prodMk hz_k)).sub
          (hL.comp (measurable_const.prodMk hz_k))).const_mul (-η)))
  exact (hmeas n).stronglyMeasurable
private lemma integrable_exp_neg_mul_of_ae_abs_le {𝓧 : Type*} [MeasurableSpace 𝓧] {P : Measure 𝓧}
    [IsProbabilityMeasure P] {Y : 𝓧 → ℝ} (hY : AEMeasurable Y P) {c : ℝ}
    (hbdd : ∀ᵐ z ∂P, |Y z| ≤ c) (η : ℝ) :
    Integrable Y P ∧ Integrable (fun z ↦ Real.exp (-η * Y z)) P := by
  have hIcc : ∀ᵐ z ∂P, Y z ∈ Set.Icc (-c) c := by filter_upwards [hbdd] with z hz using abs_le.mp hz
  exact ⟨Integrable.of_mem_Icc (-c) c hY hIcc, integrable_exp_mul_of_mem_Icc hY hIcc⟩
/-- **Hoeffding Bounded-Difference MGF Inequality (sharp `/ 2` constant)**: if `|Y| ≤ c` `P`-a.e.
(`0 ≤ c`) and `μ ≤ ∫ z, Y z ∂P`, then for all `0 ≤ η`,
`∫ z, Real.exp (-η * Y z) ∂P ≤ Real.exp (-η * μ + η ^ 2 * c ^ 2 / 2)`. -/
theorem integral_exp_neg_mul_le_of_ae_abs_le {𝓧 : Type*} [MeasurableSpace 𝓧] {P : Measure 𝓧}
    [IsProbabilityMeasure P] {Y : 𝓧 → ℝ} (hY : AEMeasurable Y P) {c μ η : ℝ} (hc : 0 ≤ c)
    (hbdd : ∀ᵐ z ∂P, |Y z| ≤ c) (hμ : μ ≤ ∫ z, Y z ∂P) (hη : 0 ≤ η) :
    ∫ z, Real.exp (-η * Y z) ∂P ≤ Real.exp (-η * μ + η ^ 2 * c ^ 2 / 2) := by
  have hIcc : ∀ᵐ z ∂P, Y z ∈ Set.Icc (-c) c := by filter_upwards [hbdd] with z hz using abs_le.mp hz
  have hmgf := (hasSubgaussianMGF_of_mem_Icc hY hIcc).mgf_le (-η)
  have hpar : (((‖c - -c‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = c ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, show c - -c = 2 * c by ring, abs_of_nonneg (by positivity)]; ring
  rw [mgf, hpar] at hmgf; set m : ℝ := ∫ u, Y u ∂P
  rw [show (fun z ↦ Real.exp (-η * Y z)) = fun z ↦ Real.exp (-η * m) * Real.exp (-η * (Y z - m))
    from funext fun z ↦ by rw [← Real.exp_add]; congr 1; ring, integral_const_mul]
  calc Real.exp (-η * m) * ∫ z, Real.exp (-η * (Y z - m)) ∂P
      ≤ Real.exp (-η * m) * Real.exp (c ^ 2 * (-η) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
    _ = Real.exp (-η * m + η ^ 2 * c ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-η * μ + η ^ 2 * c ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith)
/-- **Sharpness Witness Refuting `/ 4` in Bounded Loss-Difference MGF**: exhibits a Borel
probability measure on `ℝ` with median `0` whose unit-step MGF strictly exceeds `exp (1 / 4)`. -/
theorem exists_probMeasure_absLoss_gt_quarter_mgf :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧
      (∀ t : ℝ, ∫ u, absLoss 0 u ∂P ≤ ∫ u, absLoss t u ∂P) ∧
      Real.exp (-(∫ u, (absLoss 1 u - absLoss 0 u) ∂P) + (1 - 0 : ℝ) ^ 2 / 4) <
        ∫ u, Real.exp (-(absLoss 1 u - absLoss 0 u)) ∂P := by
  let P : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-2) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2
  have hprob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  have heval : ∀ f : ℝ → ℝ, Measurable f → ∫ u, f u ∂P = (f (-2) + f 2) / 2 := fun f hf ↦ by
    have hne : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by norm_num
    rw [integral_add_measure ((integrable_dirac (a := -2) (by simp)).smul_measure hne)
        ((integrable_dirac (a := 2) (by simp)).smul_measure hne),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' f (-2) hf.stronglyMeasurable, integral_dirac' f 2 hf.stronglyMeasurable]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring
  refine ⟨P, hprob, fun t ↦ ?_, ?_⟩
  · rw [heval _ (by fun_prop), heval _ (by fun_prop)]; simp only [absLoss_apply, sub_zero]
    have h1 := abs_sub_le (-2 : ℝ) t 2; rw [abs_sub_comm t 2] at h1; norm_num at h1; linarith
  · rw [heval _ (by fun_prop), heval _ (by fun_prop),
      show absLoss 1 (-2) - absLoss 0 (-2) = 1 by norm_num [absLoss],
      show absLoss 1 2 - absLoss 0 2 = -1 by norm_num [absLoss]]; norm_num
    have he4 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact h
    have hq : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have h := mul_le_mul_of_nonneg_right ((Real.exp_neg (1 / 4 : ℝ)).symm ▸
        Real.add_one_le_exp (-(1 / 4 : ℝ))) (Real.exp_pos (1 / 4 : ℝ)).le
      rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h; norm_num at h ⊢; linarith
    linarith [Real.exp_pos (-1 : ℝ)]
/-- **Dey–Martin–Williams Predictable Loss-Difference Test Supermartingale**: under independent
`P_Z`-distributed coordinates and predictable `θHat k z ∈ S`, if `|L t u - L θ u| ≤ d t θ`
`P_Z`-a.e. and `η * (d t θ)^2 / 2 ≤ ∫ u, (L t u - L θ u) ∂P_Z` on `S` (`0 ≤ η`), then
`lossDiffEProcess L η θHat θ` is a test supermartingale on `seqPrefixFiltration 𝓧`. -/
theorem isTestSupermartingale_lossDiffEProcess {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝓧] {L : Θ → 𝓧 → ℝ} (hL : Measurable (Function.uncurry L))
    {P_Z : Measure 𝓧} [IsProbabilityMeasure P_Z] {P : Measure (ℕ → 𝓧)} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun k (z : ℕ → 𝓧) ↦ z k) P)
    (hmap : ∀ k, P.map (fun z : ℕ → 𝓧 ↦ z k) = P_Z)
    {θHat : ℕ → (ℕ → 𝓧) → Θ} (hθHat : ∀ k, Measurable[seqPrefixFiltration 𝓧 k] (θHat k))
    {S : Set Θ} (hθHat_mem : ∀ k z, θHat k z ∈ S) {d : Θ → Θ → ℝ} {θ : Θ} {η : ℝ} (hη : 0 ≤ η)
    (hd : ∀ t ∈ S, 0 ≤ d t θ) (hlip : ∀ t ∈ S, ∀ᵐ u ∂P_Z, |L t u - L θ u| ≤ d t θ)
    (hrisk : ∀ t ∈ S, η * (d t θ) ^ 2 / 2 ≤ ∫ u, (L t u - L θ u) ∂P_Z) :
    IsTestSupermartingale (lossDiffEProcess L η θHat θ) (seqPrefixFiltration 𝓧) P := by
  let ℱ := seqPrefixFiltration 𝓧; let E := lossDiffEProcess L η θHat θ
  have hadp := stronglyAdapted_lossDiffEProcess hL η hθHat θ
  have hinner_le : ∀ t ∈ S,
      (∫⁻ u, ENNReal.ofReal (Real.exp (-η * (L t u - L θ u))) ∂P_Z) ≤ 1 := fun t ht ↦ by
    have hYm : Measurable (fun u ↦ L t u - L θ u) :=
      (hL.comp (measurable_const.prodMk measurable_id)).sub
        (hL.comp (measurable_const.prodMk measurable_id))
    obtain ⟨_, hint_exp⟩ := integrable_exp_neg_mul_of_ae_abs_le hYm.aemeasurable (hlip t ht) η
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have hbd := integral_exp_neg_mul_le_of_ae_abs_le hYm.aemeasurable (hd t ht) (hlip t ht)
      (hrisk t ht) hη
    have hexp_le : Real.exp (-η * (η * (d t θ) ^ 2 / 2) + η ^ 2 * (d t θ) ^ 2 / 2) ≤ 1 := by
      rw [show -η * (η * (d t θ) ^ 2 / 2) + η ^ 2 * (d t θ) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hbd.trans hexp_le)
  have hstep_lint : ∀ (n : ℕ) {s : Set (ℕ → 𝓧)}, MeasurableSet[ℱ n] s →
      ∫⁻ z in s, ENNReal.ofReal (E (n + 1) z) ∂P ≤ ∫⁻ z in s, ENNReal.ofReal (E n z) ∂P :=
    fun n {s} hs ↦ by
      let K : (ℝ × Θ) × 𝓧 → ℝ :=
        fun p ↦ p.1.1 * Real.exp (-η * (L p.1.2 p.2 - L θ p.2))
      have hK_meas : Measurable K :=
        (measurable_fst.comp measurable_fst).mul (Real.measurable_exp.comp
          (((hL.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).sub
            (hL.comp (measurable_const.prodMk measurable_snd))).const_mul (-η)))
      have heq := indep_step_setLIntegral_eq (ℱ.le n) (W := fun z : ℕ → 𝓧 ↦ (E n z, θHat n z))
        ((hadp n).measurable.prodMk (hθHat n)) (measurable_pi_apply n)
        (hindep.indep_prefixFiltration (fun k ↦ measurable_pi_apply k) n) hK_meas hs
      have hdiag : ∀ z : ℕ → 𝓧, K ((E n z, θHat n z), z n) = E (n + 1) z :=
        fun z ↦ (lossDiffEProcess_succ L η θHat θ n z).symm
      simp_rw [hdiag] at heq; rw [heq, hmap n]
      refine setLIntegral_mono' (ℱ.le n s hs) fun z _ ↦ ?_
      have hfac : (fun u : 𝓧 ↦ ENNReal.ofReal (K ((E n z, θHat n z), u))) =
          fun u ↦ ENNReal.ofReal (E n z) *
            ENNReal.ofReal (Real.exp (-η * (L (θHat n z) u - L θ u))) :=
        funext fun u ↦ ENNReal.ofReal_mul (lossDiffEProcess_nonneg L η θHat θ n z)
      have hm_exp : Measurable (fun u : 𝓧 ↦
          ENNReal.ofReal (Real.exp (-η * (L (θHat n z) u - L θ u)))) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (((hL.comp (measurable_const.prodMk measurable_id)).sub
            (hL.comp (measurable_const.prodMk measurable_id))).const_mul (-η)))
      rw [hfac, lintegral_const_mul _ hm_exp]
      exact mul_le_of_le_one_right zero_le (hinner_le (θHat n z) (hθHat_mem n z))
  exact ⟨(integrable_and_setIntegral_of_setLIntegral hadp (lossDiffEProcess_nonneg L η θHat θ)
    (by simp) fun n _ hs ↦ hstep_lint n hs).2,
    fun n ↦ ae_of_all _ (lossDiffEProcess_nonneg L η θHat θ n), by simp⟩
/-- Under the hypotheses of `isTestSupermartingale_lossDiffEProcess`, `lossDiffEProcess L η θHat θ`
is an e-process on `(ℕ → 𝓧, seqPrefixFiltration 𝓧, P)`. -/
theorem isEProcess_lossDiffEProcess {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    {L : Θ → 𝓧 → ℝ} (hL : Measurable (Function.uncurry L)) {P_Z : Measure 𝓧}
    [IsProbabilityMeasure P_Z] {P : Measure (ℕ → 𝓧)} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun k (z : ℕ → 𝓧) ↦ z k) P)
    (hmap : ∀ k, P.map (fun z : ℕ → 𝓧 ↦ z k) = P_Z)
    {θHat : ℕ → (ℕ → 𝓧) → Θ} (hθHat : ∀ k, Measurable[seqPrefixFiltration 𝓧 k] (θHat k))
    {S : Set Θ} (hθHat_mem : ∀ k z, θHat k z ∈ S) {d : Θ → Θ → ℝ} {θ : Θ} {η : ℝ} (hη : 0 ≤ η)
    (hd : ∀ t ∈ S, 0 ≤ d t θ) (hlip : ∀ t ∈ S, ∀ᵐ u ∂P_Z, |L t u - L θ u| ≤ d t θ)
    (hrisk : ∀ t ∈ S, η * (d t θ) ^ 2 / 2 ≤ ∫ u, (L t u - L θ u) ∂P_Z) :
    IsEProcess (lossDiffEProcess L η θHat θ) (seqPrefixFiltration 𝓧) P :=
  (isTestSupermartingale_lossDiffEProcess
    hL hindep hmap hθHat hθHat_mem hη hd hlip hrisk).isEProcess
/-- **Quadratic Excess-Risk Specialization (`0 ≤ η ≤ B`)**: when excess risk satisfies
`B / 2 * (d t θ) ^ 2 ≤ ∫ u, (L t u - L θ u) ∂P_Z` on `S` and `0 ≤ η ≤ B`,
`lossDiffEProcess L η θHat θ` is a test supermartingale. -/
theorem isTestSupermartingale_lossDiffEProcess_of_quad_excess_risk {Θ 𝓧 : Type*}
    [MeasurableSpace Θ] [MeasurableSpace 𝓧] {L : Θ → 𝓧 → ℝ} (hL : Measurable (Function.uncurry L))
    {P_Z : Measure 𝓧} [IsProbabilityMeasure P_Z] {P : Measure (ℕ → 𝓧)} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun k (z : ℕ → 𝓧) ↦ z k) P)
    (hmap : ∀ k, P.map (fun z : ℕ → 𝓧 ↦ z k) = P_Z)
    {θHat : ℕ → (ℕ → 𝓧) → Θ} (hθHat : ∀ k, Measurable[seqPrefixFiltration 𝓧 k] (θHat k))
    {S : Set Θ} (hθHat_mem : ∀ k z, θHat k z ∈ S) {d : Θ → Θ → ℝ} {θ : Θ} {η B : ℝ}
    (hη0 : 0 ≤ η) (hηB : η ≤ B) (hd : ∀ t ∈ S, 0 ≤ d t θ)
    (hlip : ∀ t ∈ S, ∀ᵐ u ∂P_Z, |L t u - L θ u| ≤ d t θ)
    (hrisk : ∀ t ∈ S, B / 2 * (d t θ) ^ 2 ≤ ∫ u, (L t u - L θ u) ∂P_Z) :
    IsTestSupermartingale (lossDiffEProcess L η θHat θ) (seqPrefixFiltration 𝓧) P :=
  isTestSupermartingale_lossDiffEProcess hL hindep hmap hθHat hθHat_mem hη0 hd hlip fun t ht ↦
    (by nlinarith [sq_nonneg (d t θ)] : η * (d t θ) ^ 2 / 2 ≤ B / 2 * (d t θ) ^ 2).trans
      (hrisk t ht)
/-- Under quadratic excess risk `B / 2 * (d t θ) ^ 2 ≤ ∫ u, (L t u - L θ u) ∂P_Z` and `0 ≤ η ≤ B`,
`lossDiffEProcess L η θHat θ` is an e-process. -/
theorem isEProcess_lossDiffEProcess_of_quad_excess_risk {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝓧] {L : Θ → 𝓧 → ℝ} (hL : Measurable (Function.uncurry L))
    {P_Z : Measure 𝓧} [IsProbabilityMeasure P_Z] {P : Measure (ℕ → 𝓧)} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun k (z : ℕ → 𝓧) ↦ z k) P)
    (hmap : ∀ k, P.map (fun z : ℕ → 𝓧 ↦ z k) = P_Z)
    {θHat : ℕ → (ℕ → 𝓧) → Θ} (hθHat : ∀ k, Measurable[seqPrefixFiltration 𝓧 k] (θHat k))
    {S : Set Θ} (hθHat_mem : ∀ k z, θHat k z ∈ S) {d : Θ → Θ → ℝ} {θ : Θ} {η B : ℝ}
    (hη0 : 0 ≤ η) (hηB : η ≤ B) (hd : ∀ t ∈ S, 0 ≤ d t θ)
    (hlip : ∀ t ∈ S, ∀ᵐ u ∂P_Z, |L t u - L θ u| ≤ d t θ)
    (hrisk : ∀ t ∈ S, B / 2 * (d t θ) ^ 2 ≤ ∫ u, (L t u - L θ u) ∂P_Z) :
    IsEProcess (lossDiffEProcess L η θHat θ) (seqPrefixFiltration 𝓧) P :=
  (isTestSupermartingale_lossDiffEProcess_of_quad_excess_risk hL hindep hmap hθHat hθHat_mem hη0
    hηB hd hlip hrisk).isEProcess
/-- Asymmetric median possibility contour
$q(\theta) = (0.05 \cdot \mathbf{1}_{\theta < 0} + \mathbf{1}_{\theta \ge 0})(1 + |\theta|)^{-1}$.
-/
noncomputable def medianSkewContour (θ : ℝ) : ℝ :=
  (if θ < 0 then (0.05 : ℝ) else 1) * (1 + |θ|)⁻¹
/-- Unfolded definition of `medianSkewContour θ`. -/
theorem medianSkewContour_def (θ : ℝ) :
    medianSkewContour θ = (if θ < 0 then (0.05 : ℝ) else 1) * (1 + |θ|)⁻¹ := rfl
/-- At `θ = 0`, `medianSkewContour 0` equals `1`. -/
@[simp, grind =] theorem medianSkewContour_zero : medianSkewContour 0 = 1 := by
  norm_num [medianSkewContour]
/-- `medianSkewContour` takes values in `[0, 1]` on `ℝ`. -/
theorem isSubPossibilityContour_medianSkewContour :
    IsSubPossibilityContour medianSkewContour := fun θ ↦ by
  have hinv1 : (1 + |θ|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg θ])
  rw [medianSkewContour_def]; by_cases hθ : θ < 0 <;> simp only [hθ, ↓reduceIte]
  · exact ⟨by positivity, by nlinarith⟩
  · exact ⟨by positivity, by linarith⟩
/-- `medianSkewContour` is a normalized possibility contour on `ℝ`. -/
theorem isNormalPossibilityContour_medianSkewContour :
    IsNormalPossibilityContour medianSkewContour :=
  isNormalPossibilityContour_of_eq_one isSubPossibilityContour_medianSkewContour
    medianSkewContour_zero
/-- Exact upper possibility `possUpperProb medianSkewContour (Set.Iio 0) = 1 / 20`. -/
theorem possUpperProb_medianSkewContour_Iio_zero :
    possUpperProb medianSkewContour (Set.Iio 0) = 1 / 20 := by
  have hsub := isSubPossibilityContour_medianSkewContour; apply le_antisymm
  · rw [possUpperProb_le_iff hsub (by norm_num)]; intro θ (hθ : θ < 0)
    have hinv : (1 + |θ|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg θ])
    rw [medianSkewContour_def, ite_eq_left hθ]; nlinarith
  · refine le_of_forall_lt fun r hr ↦ ?_; rcases le_or_gt r 0 with hr0 | hr0
    · refine hr0.trans_lt ((lt_possUpperProb_iff hsub le_rfl).mpr ⟨-1, by norm_num, ?_⟩)
      norm_num [medianSkewContour]
    · rw [lt_possUpperProb_iff hsub hr0.le]; let u : ℝ := 1 / (20 * r) - 1
      have hu : 0 < u := by dsimp only [u]; rw [sub_pos, one_lt_div (by positivity)]; linarith
      refine ⟨-(u / 2), show -(u / 2) < 0 by linarith, ?_⟩
      have hneg : -(u / 2) < 0 := by linarith
      rw [medianSkewContour_def, ite_eq_left hneg, abs_of_neg hneg, neg_neg,
        show (0.05 : ℝ) * (1 + u / 2)⁻¹ = (20 * (1 + u / 2))⁻¹ by norm_num; ring,
        lt_inv_comm₀ hr0 (by positivity)]
      have hmul := mul_lt_mul_of_pos_left
        (show 1 + u / 2 < 1 / (20 * r) by dsimp only [u]; linarith) (by norm_num : (0 : ℝ) < 20)
      have hsimp : 20 * (1 / (20 * r)) = r⁻¹ := by field_simp [hr0.ne']
      rwa [hsimp] at hmul
/-- Exact lower possibility `possLowerProb medianSkewContour (Set.Ici 0) = 19 / 20`. -/
theorem possLowerProb_medianSkewContour_Ici_zero :
    possLowerProb medianSkewContour (Set.Ici 0) = 19 / 20 := by
  rw [possLowerProb_apply, compl_Ici, possUpperProb_medianSkewContour_Iio_zero]; norm_num
/-- Because `medianSkewContour 0 = 1`, `possLowerProb medianSkewContour (Set.Ioi 0) = 0`. -/
theorem possLowerProb_medianSkewContour_Ioi_zero :
    possLowerProb medianSkewContour (Set.Ioi 0) = 0 := by
  have hsub := isSubPossibilityContour_medianSkewContour
  have hup : possUpperProb medianSkewContour (Set.Iic 0) = 1 :=
    le_antisymm (possUpperProb_le_one hsub _)
      (medianSkewContour_zero ▸ le_possUpperProb_of_mem hsub (mem_Iic.mpr le_rfl))
  rw [possLowerProb_apply, compl_Ioi, hup, sub_self]
end LossDiffMedian


section Witnesses
/-- Continuous uniform probability distribution on `[-1, 1]`. -/
noncomputable def unifNegOneOne : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)
/-- Unfolded definition of `unifNegOneOne` as normalized Lebesgue measure on `[-1, 1]`. -/
theorem unifNegOneOne_def :
    unifNegOneOne = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1) := rfl
/-- `unifNegOneOne` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnifNegOneOne : IsProbabilityMeasure unifNegOneOne where
  measure_univ := by
    rw [unifNegOneOne_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
/-- **Exact Quadratic Excess Risk on $\mathrm{Unif}[-1, 1]$**: for `t ∈ Set.Icc (-1) 1`,
$\int_{-1}^1 (|u - t| - |u|)\,d\mathrm{Unif}[-1, 1](u) = t^2 / 2$. -/
theorem integral_absLoss_sub_unifNegOneOne {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ u, (absLoss t u - absLoss 0 u) ∂unifNegOneOne = t ^ 2 / 2 := by
  have habs_t : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∫ u in Icc (-1 : ℝ) 1, |u - s| = 1 + s ^ 2 := by
    intro s hs
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ |u - s|) volume (-1) s :=
      ((continuous_id.sub continuous_const).abs).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ |u - s|) volume s 1 :=
      ((continuous_id.sub continuous_const).abs).intervalIntegrable _ _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hl : ∫ u in (-1 : ℝ)..s, |u - s| = (s + 1) ^ 2 / 2 := by
      have heq : EqOn (fun u : ℝ ↦ |u - s|) (fun u : ℝ ↦ s - u) (Set.uIcc (-1) s) := by
        rw [Set.uIcc_of_le hs.1]; intro u hu
        change |u - s| = s - u; rw [abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub]
      rw [intervalIntegral.integral_congr heq,
        intervalIntegral.integral_sub intervalIntegrable_const
          intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
      simp; ring
    have hr : ∫ u in s..(1 : ℝ), |u - s| = (1 - s) ^ 2 / 2 := by
      have heq : EqOn (fun u : ℝ ↦ |u - s|) (fun u : ℝ ↦ u - s) (Set.uIcc s 1) := by
        rw [Set.uIcc_of_le hs.2]; intro u hu
        change |u - s| = u - s; exact abs_of_nonneg (sub_nonneg.mpr hu.1)
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub
        intervalIntegral.intervalIntegrable_id intervalIntegrable_const, integral_id,
        intervalIntegral.integral_const]; simp; ring
    rw [hl, hr]; ring
  rw [unifNegOneOne_def, integral_smul_measure]
  have hint_t : IntegrableOn (fun u : ℝ ↦ |u - t|) (Icc (-1 : ℝ) 1) :=
    ((continuous_id.sub continuous_const).abs).continuousOn.integrableOn_Icc
  have hint_0 : IntegrableOn (fun u : ℝ ↦ |u - 0|) (Icc (-1 : ℝ) 1) :=
    ((continuous_id.sub continuous_const).abs).continuousOn.integrableOn_Icc
  simp only [absLoss_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  rw [integral_sub hint_t hint_0, habs_t t ht, habs_t 0 ⟨by norm_num, by norm_num⟩]; ring
/-- Predictable estimator clamping the previous observation into `[-1, 1]`. -/
def clampedLagEstimator : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, z => max (-1) (min 1 (z k))
/-- Unfolded recursion formula for `clampedLagEstimator k z`. -/
theorem clampedLagEstimator_def (k : ℕ) (z : ℕ → ℝ) :
    clampedLagEstimator k z = match k with
      | 0 => 0
      | j + 1 => max (-1) (min 1 (z j)) := by cases k <;> rfl
/-- `clampedLagEstimator k` is `seqPrefixFiltration ℝ k`-measurable and takes values in `[-1, 1]`.
-/
theorem measurable_and_mem_Icc_clampedLagEstimator (k : ℕ) :
    Measurable[seqPrefixFiltration ℝ k] (clampedLagEstimator k) ∧
      ∀ z, clampedLagEstimator k z ∈ Set.Icc (-1 : ℝ) 1 := by
  cases k with
  | zero => exact ⟨measurable_const, fun _ ↦
      ⟨by norm_num [clampedLagEstimator], by norm_num [clampedLagEstimator]⟩⟩
  | succ j =>
    refine ⟨measurable_const.max (measurable_const.min
      (measurable_coord_seqPrefixFiltration (Nat.lt_succ_self j))), fun z ↦ ?_⟩
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
/-- **Active Predictable Median E-Process Witness on $\mathrm{Unif}[-1, 1]$** for `η ∈ [0, 1]`. -/
theorem isEProcess_lossDiffEProcess_unifNegOneOne {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    IsEProcess (lossDiffEProcess absLoss η clampedLagEstimator 0) (seqPrefixFiltration ℝ)
      (Measure.infinitePi fun _ : ℕ ↦ unifNegOneOne) :=
  isEProcess_lossDiffEProcess_of_quad_excess_risk measurable_uncurry_absLoss
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ unifNegOneOne)
      (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id)
    (fun k ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ unifNegOneOne) k)
    (fun k ↦ (measurable_and_mem_Icc_clampedLagEstimator k).1)
    (fun k z ↦ (measurable_and_mem_Icc_clampedLagEstimator k).2 z)
    (d := fun t θ ↦ |t - θ|) (B := 1) hη.1 hη.2 (fun t _ ↦ abs_nonneg _)
    (fun t _ ↦ ae_of_all _ (abs_absLoss_sub_absLoss_le t 0))
    (fun t ht ↦ by rw [integral_absLoss_sub_unifNegOneOne ht, sub_zero, sq_abs]; linarith)
/-- **Non-Constancy Witness for the Predictable Median E-Process**: at `η = 1 / 2`, the horizon-`2`
e-process on `Measure.infinitePi (fun _ : ℕ ↦ unifNegOneOne)` takes values both `< 1` and `> 1`. -/
theorem exists_nontrivial_lossDiffEProcess_unifNegOneOne :
    IsEProcess (lossDiffEProcess absLoss (1 / 2) clampedLagEstimator 0) (seqPrefixFiltration ℝ)
      (Measure.infinitePi fun _ : ℕ ↦ unifNegOneOne) ∧
      (∃ z₁ z₂ : ℕ → ℝ,
        lossDiffEProcess absLoss (1 / 2) clampedLagEstimator 0 2 z₁ < 1 ∧
        1 < lossDiffEProcess absLoss (1 / 2) clampedLagEstimator 0 2 z₂) := by
  refine ⟨isEProcess_lossDiffEProcess_unifNegOneOne ⟨by norm_num, by norm_num⟩,
    fun k ↦ if k = 0 then 1 else -1, fun _ ↦ 1, ?_, ?_⟩
  · rw [lossDiffEProcess_succ, lossDiffEProcess_succ, lossDiffEProcess_zero]
    simp only [clampedLagEstimator, absLoss_apply, sub_zero]; norm_num [Real.exp_lt_one_iff]
  · rw [lossDiffEProcess_succ, lossDiffEProcess_succ, lossDiffEProcess_zero]
    simp only [clampedLagEstimator, absLoss_apply, sub_zero]; norm_num [Real.one_lt_exp_iff]

private noncomputable def bimodalMedianDensity (x : ℝ) : ℝ :=
  (Ioc (-1 / 10 : ℝ) (1 / 10)).indicator (fun _ ↦ (1 : ℝ)) x +
    (Ioc (-3 : ℝ) (-2)).indicator (fun _ ↦ (2 / 5 : ℝ)) x +
    (Ioc (2 : ℝ) 3).indicator (fun _ ↦ (2 / 5 : ℝ)) x

private lemma bimodalMedianDensity_ofReal (x : ℝ) :
    ENNReal.ofReal (bimodalMedianDensity x) =
      (Ioc (-1 / 10 : ℝ) (1 / 10)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x +
        (Ioc (-3 : ℝ) (-2)).indicator (fun _ ↦ ENNReal.ofReal (2 / 5)) x +
        (Ioc (2 : ℝ) 3).indicator (fun _ ↦ ENNReal.ofReal (2 / 5)) x := by
  by_cases h0 : x ∈ Ioc (-1 / 10 : ℝ) (1 / 10)
  · have h1 : x ∉ Ioc (-3 : ℝ) (-2) := fun h ↦ by linarith [h0.1, h.2]
    have h2 : x ∉ Ioc (2 : ℝ) 3 := fun h ↦ by linarith [h0.2, h.1]
    simp only [bimodalMedianDensity, indicator_of_mem h0, indicator_of_notMem h1,
      indicator_of_notMem h2, add_zero, ENNReal.ofReal_one]
  · by_cases h1 : x ∈ Ioc (-3 : ℝ) (-2)
    · have h2 : x ∉ Ioc (2 : ℝ) 3 := fun h ↦ by linarith [h1.2, h.1]
      simp only [bimodalMedianDensity, indicator_of_notMem h0, indicator_of_mem h1,
        indicator_of_notMem h2, zero_add, add_zero]
    · by_cases h2 : x ∈ Ioc (2 : ℝ) 3
      · simp only [bimodalMedianDensity, indicator_of_notMem h0, indicator_of_notMem h1,
          indicator_of_mem h2, add_zero, zero_add]
      · simp only [bimodalMedianDensity, indicator_of_notMem h0, indicator_of_notMem h1,
          indicator_of_notMem h2, add_zero, ENNReal.ofReal_zero]

private lemma withDensity_bimodalMedianDensity_eq :
    volume.withDensity (fun x ↦ ENNReal.ofReal (bimodalMedianDensity x)) =
      volume.restrict (Ioc (-1 / 10 : ℝ) (1 / 10)) +
        ENNReal.ofReal (2 / 5) • volume.restrict (Ioc (-3 : ℝ) (-2)) +
        ENNReal.ofReal (2 / 5) • volume.restrict (Ioc (2 : ℝ) 3) := by
  ext s hs
  rw [withDensity_apply _ hs]
  simp_rw [bimodalMedianDensity_ofReal]
  let f0 : ℝ → ℝ≥0∞ := (Ioc (-1 / 10 : ℝ) (1 / 10)).indicator fun _ ↦ 1
  let f1 : ℝ → ℝ≥0∞ := (Ioc (-3 : ℝ) (-2)).indicator fun _ ↦ ENNReal.ofReal (2 / 5)
  let f2 : ℝ → ℝ≥0∞ := (Ioc (2 : ℝ) 3).indicator fun _ ↦ ENNReal.ofReal (2 / 5)
  have hm0 : Measurable f0 := measurable_const.indicator measurableSet_Ioc
  have hm1 : Measurable f1 := measurable_const.indicator measurableSet_Ioc
  change ∫⁻ a in s, ((f0 + f1) a + f2 a) = _
  rw [lintegral_add_left (hm0.add hm1),
    show (∫⁻ a in s, (f0 + f1) a) = ∫⁻ a in s, (f0 a + f1 a) from rfl,
    lintegral_add_left hm0]
  dsimp only [f0, f1, f2]
  rw [lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioc,
    lintegral_indicator measurableSet_Ioc]
  simp only [lintegral_const, Measure.restrict_apply_univ,
    Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply hs, one_mul, add_apply,
    smul_apply, smul_eq_mul, inter_comm]

/-- **Absolutely-Continuous Counterexample to Local Median-Density Condition (`imeval.tex` line
920)**: exhibits a Borel probability measure `P_Z = volume.withDensity (ENNReal.ofReal ∘ p) ≪
volume` on `ℝ` with non-negative measurable density `p` continuous at its unique median `0`
(`p = 1 ≥ ε := 1` on `(-1/10, 1/10)`), step size `η = 2 * ε`, and predictable sample-median lag
estimator `θHat` (`θHat 0 = 0`, `θHat (k + 1) z = z 0`) whose horizon-`2` process under
`Measure.infinitePi (fun _ : ℕ ↦ P_Z)` has expectation `> 1` and fails both `IsEVariable` and
`IsEProcess`. -/
theorem exists_ac_counterexample_median_local_density_eProcess :
    ∃ (p : ℝ → ℝ) (P_Z : Measure ℝ) (ε η : ℝ) (θHat : ℕ → (ℕ → ℝ) → ℝ),
      Measurable p ∧ (∀ x, 0 ≤ p x) ∧
      P_Z = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) ∧ P_Z ≪ volume ∧
      IsProbabilityMeasure P_Z ∧ 0 < ε ∧ 0 < η ∧ η ≤ 2 * ε ∧
      ContinuousAt p 0 ∧ (∀ x ∈ Ioo (-1 / 10 : ℝ) (1 / 10), p x = ε) ∧
      (∀ m : ℝ, (1 / 2 ≤ P_Z.real (Iic m) ∧ 1 / 2 ≤ P_Z.real (Ici m)) ↔ m = 0) ∧
      (∀ t : ℝ, Integrable (absLoss t) P_Z ∧ ∫ u, absLoss 0 u ∂P_Z ≤ ∫ u, absLoss t u ∂P_Z) ∧
      (∀ k, Measurable[seqPrefixFiltration ℝ k] (θHat k)) ∧
      θHat 0 = (fun _ ↦ 0) ∧ (∀ z, θHat 1 z = z 0) ∧
      (let P := Measure.infinitePi fun _ : ℕ ↦ P_Z
       Integrable (lossDiffEProcess absLoss η θHat 0 2) P ∧
         1 < ∫ z, lossDiffEProcess absLoss η θHat 0 2 z ∂P ∧
         ¬ IsEVariable (lossDiffEProcess absLoss η θHat 0 2) P ∧
         ¬ IsEProcess (lossDiffEProcess absLoss η θHat 0) (seqPrefixFiltration ℝ) P) := by
  let p := bimodalMedianDensity
  let P_Z : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  let θHat : ℕ → (ℕ → ℝ) → ℝ
    | 0, _ => 0
    | _ + 1, z => z 0
  have hp_meas : Measurable p :=
    ((measurable_const.indicator measurableSet_Ioc).add
      (measurable_const.indicator measurableSet_Ioc)).add
      (measurable_const.indicator measurableSet_Ioc)
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦
    add_nonneg (add_nonneg (indicator_nonneg (fun _ _ ↦ by norm_num) x)
      (indicator_nonneg (fun _ _ ↦ by norm_num) x))
      (indicator_nonneg (fun _ _ ↦ by norm_num) x)
  have hPZ_eq : P_Z =
      volume.restrict (Ioc (-1 / 10 : ℝ) (1 / 10)) +
        ENNReal.ofReal (2 / 5) • volume.restrict (Ioc (-3 : ℝ) (-2)) +
        ENNReal.ofReal (2 / 5) • volume.restrict (Ioc (2 : ℝ) 3) :=
    withDensity_bimodalMedianDensity_eq
  have hprob : IsProbabilityMeasure P_Z := ⟨by
    rw [hPZ_eq]
    simp only [add_apply, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul]
    rw [show (-1 / 10 : ℝ) = -(1 / 10) by ring, show (1 / 10 : ℝ) - -(1 / 10) = 1 / 5 by ring,
      show (-2 : ℝ) - -3 = 1 by ring, show (3 : ℝ) - 2 = 1 by ring, ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hp_nhd : ∀ x ∈ Ioo (-1 / 10 : ℝ) (1 / 10), p x = 1 := fun x hx ↦ by
    have h0 : x ∈ Ioc (-1 / 10 : ℝ) (1 / 10) := ⟨hx.1, hx.2.le⟩
    have h1 : x ∉ Ioc (-3 : ℝ) (-2) := fun h ↦ by linarith [hx.1, h.2]
    have h2 : x ∉ Ioc (2 : ℝ) 3 := fun h ↦ by linarith [hx.2, h.1]
    simp only [p, bimodalMedianDensity, indicator_of_mem h0, indicator_of_notMem h1,
      indicator_of_notMem h2, add_zero]
  have hp_cont : ContinuousAt p 0 := by
    refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) 0).congr ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 10 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 10)]
      with x hx using (hp_nhd x hx).symm
  have hIic0 : P_Z.real (Iic 0) = 1 / 2 := by
    have hi0 : Iic (0 : ℝ) ∩ Ioc (-1 / 10 : ℝ) (1 / 10) = Ioc (-1 / 10) 0 := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
    have hi1 : Iic (0 : ℝ) ∩ Ioc (-3 : ℝ) (-2) = Ioc (-3) (-2) :=
      inter_eq_right.mpr fun _ hx ↦ hx.2.trans (by norm_num)
    have hi2 : Iic (0 : ℝ) ∩ Ioc (2 : ℝ) 3 = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨h1, h2, _⟩ ↦ by linarith [mem_Iic.mp h1]
    rw [Measure.real, hPZ_eq]
    simp only [add_apply, smul_apply, Measure.restrict_apply measurableSet_Iic, hi0, hi1, hi2,
      measure_empty, Real.volume_Ioc, smul_eq_mul, mul_zero, add_zero]
    rw [show (0 : ℝ) - (-1 / 10) = 1 / 10 by ring, show (-2 : ℝ) - -3 = 1 by ring,
      ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hIci0 : P_Z.real (Ici 0) = 1 / 2 := by
    have hi0 : Ici (0 : ℝ) ∩ Ioc (-1 / 10 : ℝ) (1 / 10) = Icc 0 (1 / 10) := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
    have hi1 : Ici (0 : ℝ) ∩ Ioc (-3 : ℝ) (-2) = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨h1, _, h3⟩ ↦ by linarith [mem_Ici.mp h1]
    have hi2 : Ici (0 : ℝ) ∩ Ioc (2 : ℝ) 3 = Ioc 2 3 :=
      inter_eq_right.mpr fun _ hx ↦ (by norm_num : (0 : ℝ) ≤ 2).trans hx.1.le
    rw [Measure.real, hPZ_eq]
    simp only [add_apply, smul_apply, Measure.restrict_apply measurableSet_Ici, hi0, hi1, hi2,
      measure_empty, Real.volume_Icc, Real.volume_Ioc, smul_eq_mul, mul_zero, add_zero]
    rw [show (1 / 10 : ℝ) - 0 = 1 / 10 by ring, show (3 : ℝ) - 2 = 1 by ring,
      ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hmed_uniq : ∀ m : ℝ, (1 / 2 ≤ P_Z.real (Iic m) ∧ 1 / 2 ≤ P_Z.real (Ici m)) ↔ m = 0 := by
    intro m; refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun hm ↦ hm ▸ ⟨hIic0.ge, hIci0.ge⟩⟩
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · exfalso
      let δ : ℝ := min (-m / 2) (1 / 10)
      have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδm : δ ≤ -m / 2 := min_le_left _ _
      have hδ10 : δ ≤ 1 / 10 := min_le_right _ _
      have hsub : Iic m ∪ Ioo (-δ) 0 ⊆ (Ici (0 : ℝ))ᶜ := by
        rintro x (hx | hx) <;> simp only [mem_compl_iff, mem_Ici, not_le]
        · exact hx.trans_lt hm
        · exact hx.2
      have hdisj : Disjoint (Iic m) (Ioo (-δ) 0) :=
        disjoint_left.mpr fun x (hxm : x ≤ m) ⟨hx1, _⟩ ↦ by linarith
      have hpos : 0 < P_Z.real (Ioo (-δ) 0) := by
        have hsub0 : Ioo (-δ) 0 ⊆ Ioc (-1 / 10 : ℝ) (1 / 10) := fun x ⟨hx1, hx2⟩ ↦
          ⟨by linarith, by linarith⟩
        have hfin : P_Z (Ioo (-δ) 0) ≠ ⊤ := measure_ne_top P_Z _
        rw [hPZ_eq] at hfin
        rw [Measure.real, hPZ_eq]
        refine ENNReal.toReal_pos (ne_of_gt ?_) hfin
        simp only [add_apply, Measure.restrict_apply isOpen_Ioo.measurableSet,
          inter_eq_left.mpr hsub0, Real.volume_Ioo, sub_neg_eq_add, zero_add]
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) (le_add_right le_self_add)
      have hsum : P_Z.real (Iic m) + P_Z.real (Ioo (-δ) 0) ≤ 1 - P_Z.real (Ici 0) := by
        rw [← measureReal_union hdisj isOpen_Ioo.measurableSet, ← probReal_compl_eq_one_sub
          measurableSet_Ici]
        exact measureReal_mono hsub
      linarith
    · rfl
    · exfalso
      let δ : ℝ := min (m / 2) (1 / 10)
      have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδm : δ ≤ m / 2 := min_le_left _ _
      have hδ10 : δ ≤ 1 / 10 := min_le_right _ _
      have hsub : Ioc 0 δ ∪ Ici m ⊆ (Iic (0 : ℝ))ᶜ := by
        rintro x (hx | hx) <;> simp only [mem_compl_iff, mem_Iic, not_le]
        · exact hx.1
        · exact hm.trans_le hx
      have hdisj : Disjoint (Ioc 0 δ) (Ici m) :=
        disjoint_left.mpr fun x ⟨_, hx2⟩ (hxm : m ≤ x) ↦ by linarith
      have hpos : 0 < P_Z.real (Ioc 0 δ) := by
        have hsub0 : Ioc 0 δ ⊆ Ioc (-1 / 10 : ℝ) (1 / 10) := fun x ⟨hx1, hx2⟩ ↦
          ⟨by linarith, by linarith⟩
        have hfin : P_Z (Ioc 0 δ) ≠ ⊤ := measure_ne_top P_Z _
        rw [hPZ_eq] at hfin
        rw [Measure.real, hPZ_eq]
        refine ENNReal.toReal_pos (ne_of_gt ?_) hfin
        simp only [add_apply, Measure.restrict_apply measurableSet_Ioc,
          inter_eq_left.mpr hsub0, Real.volume_Ioc, sub_zero]
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) (le_add_right le_self_add)
      have hsum : P_Z.real (Ioc 0 δ) + P_Z.real (Ici m) ≤ 1 - P_Z.real (Iic 0) := by
        rw [← measureReal_union hdisj measurableSet_Ici, ← probReal_compl_eq_one_sub
          measurableSet_Iic]
        exact measureReal_mono hsub
      linarith
  have hsupp_ae : ∀ᵐ u ∂P_Z, |u| ≤ 3 := by
    rw [ae_iff, show {u : ℝ | ¬ |u| ≤ 3} = (Icc (-3 : ℝ) 3)ᶜ by ext u; simp [abs_le],
      hPZ_eq]
    have hc0 : (Icc (-3 : ℝ) 3)ᶜ ∩ Ioc (-1 / 10 : ℝ) (1 / 10) = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hx.1 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hc1 : (Icc (-3 : ℝ) 3)ᶜ ∩ Ioc (-3 : ℝ) (-2) = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hx.1 ⟨hx.2.1.le, by linarith [hx.2.2]⟩
    have hc2 : (Icc (-3 : ℝ) 3)ᶜ ∩ Ioc (2 : ℝ) 3 = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hx.1 ⟨by linarith [hx.2.1], hx.2.2⟩
    simp only [add_apply, smul_apply, Measure.restrict_apply isClosed_Icc.measurableSet.compl,
      hc0, hc1, hc2, measure_empty, smul_eq_mul, mul_zero, add_zero]
  have hint_abs : ∀ t : ℝ, Integrable (absLoss t) P_Z := fun t ↦ by
    refine Integrable.of_mem_Icc 0 (3 + |t|)
      ((continuous_id.sub continuous_const).abs.measurable.aemeasurable) ?_
    filter_upwards [hsupp_ae] with u hu
    exact ⟨abs_nonneg _, (abs_sub u t).trans (add_le_add hu le_rfl)⟩
  have hl1_med : ∀ t : ℝ, ∫ u, absLoss 0 u ∂P_Z ≤ ∫ u, absLoss t u ∂P_Z := fun t ↦ by
    rw [← sub_nonneg, ← integral_sub (hint_abs t) (hint_abs 0)]
    rcases le_or_gt 0 t with ht | ht
    · have hpt : ∀ u : ℝ, (Iic (0 : ℝ)).indicator (fun _ ↦ t) u +
          (Iic (0 : ℝ))ᶜ.indicator (fun _ ↦ -t) u ≤ absLoss t u - absLoss 0 u := fun u ↦ by
        by_cases hu : u ≤ 0
        · have huc : u ∉ (Iic (0 : ℝ))ᶜ := by simp [hu]
          simp only [mem_Iic, hu, indicator_of_mem, huc, not_false_eq_true, indicator_of_notMem,
            add_zero, absLoss_apply, sub_zero, abs_of_nonpos (by linarith : u - t ≤ 0),
            abs_of_nonpos hu]
          linarith
        · push Not at hu
          have hle : ¬ u ≤ 0 := not_le_of_gt hu
          simp only [mem_Iic, hle, not_false_eq_true, indicator_of_notMem, mem_compl_iff,
            indicator_of_mem, zero_add, absLoss_apply, sub_zero]
          have htr := abs_sub_abs_le_abs_sub u (u - t)
          rw [show u - (u - t) = t by ring, abs_of_nonneg ht] at htr; linarith
      have hint_ind : Integrable (fun u : ℝ ↦ (Iic (0 : ℝ)).indicator (fun _ ↦ t) u +
          (Iic (0 : ℝ))ᶜ.indicator (fun _ ↦ -t) u) P_Z :=
        ((integrable_const t).indicator measurableSet_Iic).add
          ((integrable_const (-t)).indicator measurableSet_Iic.compl)
      have h0 : ∫ u, ((Iic (0 : ℝ)).indicator (fun _ ↦ t) u +
          (Iic (0 : ℝ))ᶜ.indicator (fun _ ↦ -t) u) ∂P_Z = 0 := by
        rw [integral_add ((integrable_const t).indicator measurableSet_Iic)
            ((integrable_const (-t)).indicator measurableSet_Iic.compl),
          integral_indicator_const _ measurableSet_Iic,
          integral_indicator_const _ measurableSet_Iic.compl,
          probReal_compl_eq_one_sub measurableSet_Iic, hIic0]
        simp only [smul_eq_mul]; ring
      exact h0.symm.le.trans (integral_mono hint_ind ((hint_abs t).sub (hint_abs 0)) hpt)
    · have hpt : ∀ u : ℝ, (Ici (0 : ℝ)).indicator (fun _ ↦ -t) u +
          (Ici (0 : ℝ))ᶜ.indicator (fun _ ↦ t) u ≤ absLoss t u - absLoss 0 u := fun u ↦ by
        by_cases hu : 0 ≤ u
        · have huc : u ∉ (Ici (0 : ℝ))ᶜ := by simp [hu]
          simp only [mem_Ici, hu, indicator_of_mem, huc, not_false_eq_true, indicator_of_notMem,
            add_zero, absLoss_apply, sub_zero, abs_of_nonneg (by linarith : 0 ≤ u - t),
            abs_of_nonneg hu]
          linarith
        · push Not at hu
          have hge : ¬ 0 ≤ u := not_le_of_gt hu
          simp only [mem_Ici, hge, not_false_eq_true, indicator_of_notMem, mem_compl_iff,
            indicator_of_mem, zero_add, absLoss_apply, sub_zero]
          have htr := abs_sub_abs_le_abs_sub u (u - t)
          rw [show u - (u - t) = t by ring, abs_of_neg ht] at htr; linarith
      have hint_ind : Integrable (fun u : ℝ ↦ (Ici (0 : ℝ)).indicator (fun _ ↦ -t) u +
          (Ici (0 : ℝ))ᶜ.indicator (fun _ ↦ t) u) P_Z :=
        ((integrable_const (-t)).indicator measurableSet_Ici).add
          ((integrable_const t).indicator measurableSet_Ici.compl)
      have h0 : ∫ u, ((Ici (0 : ℝ)).indicator (fun _ ↦ -t) u +
          (Ici (0 : ℝ))ᶜ.indicator (fun _ ↦ t) u) ∂P_Z = 0 := by
        rw [integral_add ((integrable_const (-t)).indicator measurableSet_Ici)
            ((integrable_const t).indicator measurableSet_Ici.compl),
          integral_indicator_const _ measurableSet_Ici,
          integral_indicator_const _ measurableSet_Ici.compl,
          probReal_compl_eq_one_sub measurableSet_Ici, hIci0]
        simp only [smul_eq_mul]; ring
      exact h0.symm.le.trans (integral_mono hint_ind ((hint_abs t).sub (hint_abs 0)) hpt)
  have hθHat_meas : ∀ k, Measurable[seqPrefixFiltration ℝ k] (θHat k) := by
    intro k; cases k with
    | zero => exact measurable_const
    | succ j => exact measurable_coord_seqPrefixFiltration (Nat.zero_lt_succ j)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ P_Z
  have hf_eq : ∀ z : ℕ → ℝ, lossDiffEProcess absLoss 2 θHat 0 2 z =
      Real.exp (-2 * (|z 1 - z 0| - |z 1|)) := fun z ↦ by
    rw [lossDiffEProcess_succ, lossDiffEProcess_succ, lossDiffEProcess_zero]
    simp only [θHat, absLoss_apply, sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero]
  have hf_meas : Measurable (lossDiffEProcess absLoss 2 θHat 0 2) := by
    rw [funext hf_eq]; fun_prop
  have hz0_ae : ∀ᵐ z ∂P, |z 0| ≤ 3 := by
    have hmap0 := Measure.infinitePi_map_eval (fun _ : ℕ ↦ P_Z) 0
    have hmeas_s : MeasurableSet {x : ℝ | |x| ≤ 3} :=
      isClosed_le continuous_abs continuous_const |>.measurableSet
    exact (ae_map_iff (measurable_pi_apply 0).aemeasurable hmeas_s).mp (hmap0.symm ▸ hsupp_ae)
  have hf_int : Integrable (lossDiffEProcess absLoss 2 θHat 0 2) P := by
    refine Integrable.of_mem_Icc 0 (Real.exp 6) hf_meas.aemeasurable ?_
    filter_upwards [hz0_ae] with z hz
    rw [hf_eq z]
    refine ⟨Real.exp_nonneg _, Real.exp_le_exp.mpr ?_⟩
    have htr := abs_sub_abs_le_abs_sub (z 1) (z 1 - z 0)
    rw [show z 1 - (z 1 - z 0) = z 0 by ring] at htr; linarith
  have hf_gt1 : 1 < ∫ z, lossDiffEProcess absLoss 2 θHat 0 2 z ∂P := by
    let S2 : Set (ℕ → ℝ) := Set.pi ({0, 1} : Finset ℕ) fun _ ↦ Ioc (2 : ℝ) 3
    have hS2_meas : MeasurableSet S2 :=
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_Ioc
    have hPZA : P_Z (Ioc (2 : ℝ) 3) = ENNReal.ofReal (2 / 5) := by
      have hc0 : Ioc (2 : ℝ) 3 ∩ Ioc (-1 / 10 : ℝ) (1 / 10) = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ by linarith [hx.1.1, hx.2.2]
      have hc1 : Ioc (2 : ℝ) 3 ∩ Ioc (-3 : ℝ) (-2) = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ by linarith [hx.1.1, hx.2.2]
      rw [hPZ_eq]
      simp only [add_apply, smul_apply, Measure.restrict_apply measurableSet_Ioc, hc0, hc1,
        inter_self, measure_empty, Real.volume_Ioc, smul_eq_mul, mul_zero, zero_add]
      rw [show (3 : ℝ) - 2 = 1 by ring, ENNReal.ofReal_one, mul_one]
    have hPS2 : P.real S2 = 4 / 25 := by
      rw [Measure.real, Measure.infinitePi_pi (fun _ : ℕ ↦ P_Z) (fun _ _ ↦ measurableSet_Ioc),
        Finset.prod_pair zero_ne_one, hPZA, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hpt : ∀ z : ℕ → ℝ, S2.indicator (fun _ ↦ Real.exp 2) z ≤
        lossDiffEProcess absLoss 2 θHat 0 2 z := fun z ↦ by
      by_cases hz : z ∈ S2
      · rw [indicator_of_mem hz, hf_eq z]; refine Real.exp_le_exp.mpr ?_
        have hz0 : z 0 ∈ Ioc (2 : ℝ) 3 := hz 0 (by simp)
        have hz1 : z 1 ∈ Ioc (2 : ℝ) 3 := hz 1 (by simp)
        have habs01 : |z 1 - z 0| ≤ 1 := abs_le.mpr ⟨by linarith [hz0.2, hz1.1],
          by linarith [hz1.2, hz0.1]⟩
        have habs1 : |z 1| = z 1 := abs_of_pos (by linarith [hz1.1])
        linarith [hz1.1]
      · rw [indicator_of_notMem hz, hf_eq z]; exact Real.exp_nonneg _
    have hle := integral_mono ((integrable_const (Real.exp 2)).indicator hS2_meas) hf_int hpt
    rw [integral_indicator_const _ hS2_meas, hPS2, smul_eq_mul] at hle
    have hexp2 : (25 / 4 : ℝ) < Real.exp 2 := by
      have he4 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact h
      have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (25 / 4 : ℝ) = (5 / 2) ^ 2) ▸
        pow_lt_pow_left₀ he1 (by norm_num) two_ne_zero
    linarith
  refine ⟨p, P_Z, 1, 2, θHat, hp_meas, hp_nn, rfl, withDensity_absolutelyContinuous _ _, hprob,
    zero_lt_one, by norm_num, by norm_num, hp_cont, hp_nhd, hmed_uniq,
    fun t ↦ ⟨hint_abs t, hl1_med t⟩, hθHat_meas, rfl, fun _ ↦ rfl, ?_⟩
  exact ⟨hf_int, hf_gt1, fun hev ↦ not_le_of_gt hf_gt1 hev.integral_le_one,
    fun hep ↦ not_le_of_gt hf_gt1 (hep.integral_le_one 2)⟩
end Witnesses

end Papers.arxiv_2410_01427
