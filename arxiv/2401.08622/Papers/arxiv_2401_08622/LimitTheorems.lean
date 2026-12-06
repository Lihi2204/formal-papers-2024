module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v1),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.EventProjection
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.SharpConstant
public import PaperLib.Probability.Concentration.Cantelli
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2401_08622.ConcentrationInequalities
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Stochastic Convergence, Laws of Large Numbers, and Central Limit Theorems

Formalization of `lsample.tex` (lines 349–613, including Figures
`SCI-01.png`, `BLLN-02.png`, and `CLTTB-03.png`) under standard Lean axioms together with the
allowlisted Shevtsova (`0.4748`) Berry--Esseen constant megatheorem:

1. Stochastic convergence notions (in probability, $L^r$ / mean square, in distribution, almost
   surely), MSE bias--variance decomposition, and the implication diagram (`SCI-01.png`).
2. Weak and Strong Laws of Large Numbers (general, Bernoulli, and Gaussian sample means), plus
   counterexamples and repairs for the `X_n = X + Y_n` inequality slips and the omitted `√n`
   normalization in the CLT remark.
3. Classical Central Limit Theorem and quantitative Berry--Esseen bounds (`0.7655` and `0.77`,
   deduced from Shevtsova's `0.4748` constant).
4. Applied CLT and tail bounds: 100-bag `Unif([5, 50])` example (Chebyshev, symmetry, Cantelli,
   Berry--Esseen, and the `275` vs `250` slip), two-sided Gaussian tail / Mills ratio bounds,
   polling sample size `n = 9604` with Hoeffding and Chebyshev bounds, and binary KL divergence.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2401_08622

private lemma sampleMean_fin_eq_sum_range_div {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMean (fun i : Fin n ↦ X i.1 ω) = (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) := by
  rw [sampleMean_apply, Finset.sum_range (fun i ↦ X i ω), Fintype.card_fin]

private lemma measureReal_le_of_memLp_two_sampleMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hL2 : MemLp (X 0) 2 P) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε < |sampleMean (fun i : Fin n ↦ X i.1 ω) - P[X 0]|} ≤
      Var[X 0; P] / ((n : ℝ) * ε ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using (chebyshev_sampleMean ⟨0, hn⟩ (hind.precomp Fin.val_injective)
    (fun i ↦ hident i.1) hL2 hε).2

private lemma cdf_gaussianReal_zero_one_eq_integral (z : ℝ) :
    cdf (gaussianReal 0 1) z = ∫ x in Set.Iic z, gaussianPDFReal 0 1 x := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic z),
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Iic fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)]

/-! ### 1. Stochastic Convergence Notions and Implication Diagram -/

section ConvergenceNotions

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- Equivalences for convergence in probability (`lsample.tex` lines 350–359). -/
theorem tendstoInMeasure_iff_measureReal_gt_and_le [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P) (hZ : AEMeasurable Z P) :
    (TendstoInMeasure P X atTop Z ↔
        ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |X n ω - Z ω|}) atTop (𝓝 0)) ∧
      ((∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |X n ω - Z ω|}) atTop (𝓝 0)) ↔
        ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | |X n ω - Z ω| ≤ ε}) atTop (𝓝 1)) := by
  have hnorm : TendstoInMeasure P X atTop Z ↔
      ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω - Z ω|}) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm (μ := P) (f := X) (l := atTop) (g := Z))
  have h1 : TendstoInMeasure P X atTop Z ↔
      ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |X n ω - Z ω|}) atTop (𝓝 0) := by
    rw [hnorm]
    refine ⟨fun h ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono
        (show {ω | ε < |X n ω - Z ω|} ⊆ {ω | ε ≤ |X n ω - Z ω|} from
          fun _ (hw : ε < _) ↦ hw.le)),
      fun h ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h (ε / 2) (half_pos hε)) (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono
          (show {ω | ε ≤ |X n ω - Z ω|} ⊆ {ω | ε / 2 < |X n ω - Z ω|} from
            fun _ hw ↦ (half_lt_self hε).trans_le hw))⟩
  have hcompl (ε : ℝ) (n : ℕ) :
      P.real {ω | |X n ω - Z ω| ≤ ε} = 1 - P.real {ω | ε < |X n ω - Z ω|} := by
    have hset : {ω | |X n ω - Z ω| ≤ ε} = {ω | ε < |X n ω - Z ω|}ᶜ := by ext ω; simp [not_lt]
    have hnull : NullMeasurableSet {ω | ε < |X n ω - Z ω|} P :=
      (continuous_abs.measurable.comp_aemeasurable
        ((hX n).sub hZ)).nullMeasurable measurableSet_Ioi
    rw [hset, measureReal_compl₀ hnull, probReal_univ]
  refine ⟨h1, ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩⟩
  · simp_rw [hcompl ε]; simpa using tendsto_const_nhds.sub (h ε hε)
  · have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (h ε hε)
    simp_rw [hcompl ε, sub_sub_cancel] at ht; simpa using ht

/-- Moment convergence $\mathbb{E}[|X_n - Z|^r] \to 0$ ($r > 0$) implies convergence in
probability. -/
theorem tendsto_mean_rpow_implies_tendstoInMeasure [IsProbabilityMeasure P]
    {r : ℝ} (hr : 0 < r) {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hint : ∀ n, Integrable (fun ω ↦ |X n ω - Z ω| ^ r) P)
    (ht : Tendsto (fun n ↦ ∫ ω, |X n ω - Z ω| ^ r ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P X atTop Z := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε; simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_div] using ht.div_const (ε ^ r)) (fun _ ↦ measureReal_nonneg) fun n ↦
    (measureReal_mono (show {ω | ε ≤ |X n ω - Z ω|} ⊆ {ω | ε ^ r ≤ |X n ω - Z ω| ^ r} from
      fun _ hw ↦ rpow_le_rpow hε.le hw hr.le)).trans
      (markov_inequality_nonneg (ae_of_all P fun _ ↦ rpow_nonneg (abs_nonneg _) r)
        (hint n) (rpow_pos_of_pos hε r)).1

/-- Mean-square ($L^2$) convergence implies convergence in probability. -/
theorem tendsto_mse_implies_tendstoInMeasure [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hint : ∀ n, Integrable (fun ω ↦ (X n ω - Z ω) ^ 2) P)
    (ht : Tendsto (fun n ↦ ∫ ω, (X n ω - Z ω) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P X atTop Z :=
  tendsto_mean_rpow_implies_tendstoInMeasure two_pos (by simpa [sq_abs] using hint)
    (by simpa [sq_abs] using ht)

/-- Mean-squared error decomposes as $\mathrm{Var}(T) + \mathrm{Bias}(T, \theta)^2$, and MSE
consistency implies convergence in probability (`lsample.tex` lines 402–410). -/
theorem mse_eq_variance_add_bias_sq_and_consistent [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} (hT : ∀ n, MemLp (T n) 2 P) (θ : ℝ) :
    (∀ n, ∫ ω, (T n ω - θ) ^ 2 ∂P = Var[T n; P] + sampleEstimatorBias (T n) P θ ^ 2) ∧
      (Tendsto (fun n ↦ ∫ ω, (T n ω - θ) ^ 2 ∂P) atTop (𝓝 0) ↔
        Tendsto (fun n ↦ Var[T n; P]) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ sampleEstimatorBias (T n) P θ) atTop (𝓝 0)) ∧
      (Tendsto (fun n ↦ ∫ ω, (T n ω - θ) ^ 2 ∂P) atTop (𝓝 0) →
        TendstoInMeasure P T atTop (fun _ ↦ θ)) := by
  have heq (n : ℕ) :
      ∫ ω, (T n ω - θ) ^ 2 ∂P = Var[T n; P] + sampleEstimatorBias (T n) P θ ^ 2 := by
    rw [integral_sub_const_sq (hT n) θ, sampleEstimatorBias_apply]
  refine ⟨heq, ⟨fun hm ↦ ?_, fun ⟨hv, hb⟩ ↦ ?_⟩, fun hm ↦ tendsto_mse_implies_tendstoInMeasure
    (fun n ↦ (hT n |>.sub (memLp_const θ)).integrable_sq) hm⟩
  · refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
      (Eventually.of_forall fun _ ↦ variance_nonneg _ _) (Eventually.of_forall fun n ↦ by
        rw [heq n]; exact le_add_of_nonneg_right (sq_nonneg _)),
      tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    simpa [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun n ↦ by
            rw [heq n, sampleEstimatorBias_apply]
            exact le_add_of_nonneg_left (variance_nonneg _ _)))
  · simp_rw [heq]; simpa using hv.add (hb.pow 2)

/-- Convergence in distribution on `ℝ` equals pointwise CDF convergence everywhere when the limit
law is atomless (`lsample.tex` lines 412–421). -/
theorem tendstoInDistribution_iff_measureReal_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hX : ∀ n, AEMeasurable (X n) P)
    (hZ : AEMeasurable Z P') [NullSingletonClass (P'.map Z)] :
    TendstoInDistribution X atTop Z (fun _ ↦ P) P' ↔
      ∀ x : ℝ, Tendsto (fun n ↦ P.real {ω | X n ω ≤ x}) atTop (𝓝 (P'.real {ω | Z ω ≤ x})) := by
  rw [tendstoInDistribution_iff_tendsto_cdf hX hZ]
  refine forall_congr' fun x ↦ ?_
  have h1 (n : ℕ) : cdf (P.map (X n)) x = P.real {ω | X n ω ≤ x} := by
    rw [Measure.cdf_map P (X n) (hX n)]; rfl
  have h2 : cdf (P'.map Z) x = P'.real {ω | Z ω ≤ x} := by rw [Measure.cdf_map P' Z hZ]; rfl
  simp_rw [h1, h2]

/-- Almost-sure convergence equals probability `1` convergence (`lsample.tex` lines 430–436). -/
theorem ae_tendsto_iff_measureReal_eq_one [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω))) ↔
      P.real {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω))} = 1 := by
  have hm : MeasurableSet {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω))} :=
    measurableSet_tendsto_fun hX hZ
  have h1 : P.real {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω))} =
      1 - P.real {ω | ¬ Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω))} := by
    have hc := measureReal_compl₀ (μ := P) hm.nullMeasurableSet
    rw [probReal_univ] at hc
    change P.real _ = 1 - P.real {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω))}ᶜ
    linarith
  rw [ae_iff, h1, measureReal_def]
  exact ⟨fun h0 ↦ by rw [h0, ENNReal.toReal_zero, sub_zero],
    fun h ↦ (ENNReal.toReal_eq_zero_iff _).mp (by linarith) |>.resolve_right (measure_ne_top _ _)⟩

/-- Stochastic convergence implication diagram (`SCI-01.png`, `lsample.tex` lines 438–448):
$L^p$ ($p \in (0, \infty)$) $\implies$ probability, a.s. $\implies$ probability, and
probability $\implies$ distribution. -/
theorem stochastic_convergence_implication_diagram [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P) :
    (∀ {p : ℝ≥0∞}, p ≠ 0 → p ≠ ∞ →
      Tendsto (fun n ↦ eLpNorm (X n - Z) p P) atTop (𝓝 0) → TendstoInMeasure P X atTop Z) ∧
    ((∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω))) → TendstoInMeasure P X atTop Z) ∧
    (TendstoInMeasure P X atTop Z → TendstoInDistribution X atTop Z (fun _ ↦ P) P) :=
  ⟨fun hp0 hpT ht ↦ tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top hp0 hpT ht,
   fun hae ↦ tendstoInMeasure_of_tendsto_ae (fun n ↦ (hX n).aestronglyMeasurable) hae,
   fun hm ↦ hm.tendstoInDistribution hX⟩

end ConvergenceNotions

/-! ### 2. Stochastic Convergence Examples and Source Discrepancy Repairs -/

section ConvergenceExamples

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Weak Law of Large Numbers for $L^2$ i.i.d. sample means (`lsample.tex` lines 361–371). -/
theorem wlln_sampleMean_of_memLp_two [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hL2 : MemLp (X 0) 2 P) :
    (∀ n, 1 ≤ n → ∀ ε > 0,
      P.real {ω | ε < |sampleMean (fun i : Fin n ↦ X i.1 ω) - P[X 0]|} ≤
        Var[X 0; P] / ((n : ℝ) * ε ^ 2)) ∧
      TendstoInMeasure P (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ))
        atTop (fun _ ↦ P[X 0]) := by
  refine ⟨fun n hn ε hε ↦ measureReal_le_of_memLp_two_sampleMean hind hident hL2 hn hε, ?_⟩
  rw [(tendstoInMeasure_iff_measureReal_gt_and_le
    (fun n ↦ (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst).div_const _)
    (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ P[X 0]) P)).1]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := Var[X 0; P])).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hε)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [sampleMean_fin_eq_sum_range_div] using
    measureReal_le_of_memLp_two_sampleMean hind hident hL2 hn hε

private lemma bernoulli_affine_half_stats (a b : ℝ) :
    let P : Measure ℝ := (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩).map
      fun x ↦ a + b * x
    IsProbabilityMeasure P ∧ MemLp (id : ℝ → ℝ) 2 P ∧ ∫ ω, ω ∂P = a + b / 2 ∧
      Var[id; P] = b ^ 2 / 4 := by
  dsimp only
  let P : Measure ℝ := (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩).map
    fun x ↦ a + b * x
  have hmap : Measurable (fun x : ℝ ↦ a + b * x) := by fun_prop
  have hmean : ∫ ω, ω ∂P = a + b / 2 := by
    change ∫ ω, id ω ∂P = a + b / 2
    rw [integral_map hmap.aemeasurable aestronglyMeasurable_id, integral_bernoulliMeasure]
    simp; ring
  have hL2 : MemLp (id : ℝ → ℝ) 2 P := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id hmap.aemeasurable]
    exact (memLp_two_iff_integrable_sq (by fun_prop)).mpr (integrable_bernoulliMeasure _ _ _ _)
  have hvar : Var[id; P] = b ^ 2 / 4 := by
    rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq, hmean]
    rw [integral_map hmap.aemeasurable (by fun_prop), integral_bernoulliMeasure]; simp; ring
  exact ⟨inferInstance, hL2, hmean, hvar⟩

/-- Erratum (`lsample.tex:386`):
$P(|Y_n| > \varepsilon) \le P(|Y_n - \mathbb{E}[Y_n]| > \varepsilon)$
fails even for bounded RVs with $\mathbb{E}[Y_1] = 1$ and $\mathrm{Var}(Y_1) = s^2 > 0$. -/
theorem erratum_add_perturbation_abs_le_centered_false :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (Y : ℝ → ℝ) (s ε : ℝ),
      0 < s ∧ 0 < ε ∧ MemLp Y 2 P ∧ ∫ ω, Y ω ∂P = 1 ∧ Var[Y; P] = s ^ 2 ∧
        P.real {ω | ε < |Y ω - ∫ ω', Y ω' ∂P|} < P.real {ω | ε < |Y ω|} := by
  obtain ⟨_, hL2, hmean, hvar⟩ := bernoulli_affine_half_stats (3 / 4) (1 / 2)
  have hmap : Measurable (fun x : ℝ ↦ (3 / 4 : ℝ) + (1 / 2) * x) := by fun_prop
  let P := (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩).map
    fun x ↦ (3 / 4 : ℝ) + (1 / 2) * x
  have hmean' : ∫ ω, ω ∂P = 1 := by rw [hmean]; norm_num
  have hP0 : P.real {ω | (1 / 2 : ℝ) < |ω - ∫ ω', ω' ∂P|} = 0 := by
    rw [hmean', map_measureReal_apply hmap (measurableSet_lt measurable_const (by fun_prop))]
    exact bernoulliMeasure_real_apply_of_notMem_of_notMem _ (measurableSet_preimage hmap
      (measurableSet_lt measurable_const (by fun_prop))) (by norm_num) (by norm_num)
  have hP1 : P.real {ω | (1 / 2 : ℝ) < |ω|} = 1 := by
    rw [map_measureReal_apply hmap (measurableSet_lt measurable_const (by fun_prop))]
    exact bernoulliMeasure_real_apply_of_mem_of_mem _ (measurableSet_preimage hmap
      (measurableSet_lt measurable_const (by fun_prop))) (by norm_num) (by norm_num)
  refine ⟨P, inferInstance, id, 1 / 4, 1 / 2, by norm_num, by norm_num, hL2, hmean',
    by rw [hvar]; norm_num, ?_⟩
  simp only [id_eq, hP0, hP1]; norm_num

/-- Erratum (`lsample.tex:386`):
$P(|Y_n - \mathbb{E}[Y_n]| > \varepsilon) \le \mathrm{Var}(Y_n) / \varepsilon$
(missing square on $\varepsilon$) fails for $Y_1 \sim 1 \pm 1/2$ with $\varepsilon = 1/3$. -/
theorem erratum_chebyshev_missing_sq_false :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (Y : ℝ → ℝ) (ε : ℝ),
      0 < ε ∧ MemLp Y 2 P ∧ Var[Y; P] / ε < P.real {ω | ε < |Y ω - ∫ ω', Y ω' ∂P|} := by
  obtain ⟨_, hL2, hmean, hvar⟩ := bernoulli_affine_half_stats (1 / 2) 1
  have hmap : Measurable (fun x : ℝ ↦ (1 / 2 : ℝ) + 1 * x) := by fun_prop
  let P := (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩).map
    fun x ↦ (1 / 2 : ℝ) + 1 * x
  have hmean' : ∫ ω, ω ∂P = 1 := by rw [hmean]; norm_num
  have hP1 : P.real {ω | (1 / 3 : ℝ) < |ω - ∫ ω', ω' ∂P|} = 1 := by
    rw [hmean', map_measureReal_apply hmap (measurableSet_lt measurable_const (by fun_prop))]
    exact bernoulliMeasure_real_apply_of_mem_of_mem _ (measurableSet_preimage hmap
      (measurableSet_lt measurable_const (by fun_prop))) (by norm_num) (by norm_num)
  refine ⟨P, inferInstance, id, 1 / 3, by norm_num, hL2, ?_⟩
  simp only [id_eq, hP1]; rw [hvar]; norm_num

/-- Valid $\varepsilon / 2$ Chebyshev repair for `lsample.tex` lines 373–389:
if $\mathbb{E}[Y_n] = 1/n$ and $\mathrm{Var}(Y_n) = s^2 / n$, then $X + Y_n \to X$ in
probability with rate $4s^2 / (n\varepsilon^2)$ once $2 / \varepsilon \le n$. -/
theorem add_perturbation_tendstoInMeasure [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : ℕ → Ω → ℝ}
    {s : ℝ} (hL2 : ∀ n : ℕ, 1 ≤ n → MemLp (Y n) 2 P)
    (hmean : ∀ n : ℕ, 1 ≤ n → P[Y n] = 1 / (n : ℝ))
    (hvar : ∀ n : ℕ, 1 ≤ n → Var[Y n; P] = s ^ 2 / (n : ℝ)) :
    (∀ ε > 0, ∀ n : ℕ, 1 ≤ n → 2 / ε ≤ (n : ℝ) →
      P.real {ω | ε < |(X ω + Y n ω) - X ω|} ≤ 4 * s ^ 2 / ((n : ℝ) * ε ^ 2)) ∧
      TendstoInMeasure P (fun n ω ↦ X ω + Y n ω) atTop X := by
  have hbound_le (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) (hn2 : 2 / ε ≤ (n : ℝ)) :
      P.real {ω | ε ≤ |(X ω + Y n ω) - X ω|} ≤ 4 * s ^ 2 / ((n : ℝ) * ε ^ 2) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1n : 1 / (n : ℝ) ≤ ε / 2 := by
      rw [div_le_div_iff₀ hn_pos two_pos]
      have hmul := mul_le_mul_of_nonneg_right hn2 hε.le
      rw [div_mul_cancel₀ _ hε.ne'] at hmul; linarith
    have hsub : {ω | ε ≤ |(X ω + Y n ω) - X ω|} ⊆ {ω | ε / 2 ≤ |Y n ω - P[Y n]|} := by
      intro ω (hω : ε ≤ |(X ω + Y n ω) - X ω|)
      have htri : |Y n ω| ≤ |Y n ω - P[Y n]| + |P[Y n]| := by
        simpa [sub_add_cancel] using abs_add_le (Y n ω - P[Y n]) (P[Y n])
      have hy : ε ≤ |Y n ω| := by simpa [add_sub_cancel_left] using hω
      change ε / 2 ≤ |Y n ω - P[Y n]|
      rw [hmean n hn] at htri ⊢
      rw [abs_of_pos (one_div_pos.mpr hn_pos)] at htri; linarith
    have hc := (chebyshev_inequality (hL2 n hn) (half_pos hε)).1
    rw [hvar n hn] at hc
    refine (measureReal_mono hsub).trans (hc.trans_eq ?_)
    field_simp [hn_pos.ne', hε.ne']; ring
  refine ⟨fun ε hε n hn hn2 ↦ (measureReal_mono
    (show {ω | ε < |(X ω + Y n ω) - X ω|} ⊆ {ω | ε ≤ |(X ω + Y n ω) - X ω|} from
      fun _ (hw : ε < _) ↦ hw.le)).trans (hbound_le ε hε n hn hn2), ?_⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε; simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 4 * s ^ 2)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hε)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 / ε) + 1)] with n hn
  exact hbound_le ε hε n (le_trans (Nat.le_add_left 1 _) hn)
    ((Nat.le_ceil (2 / ε)).trans (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hn)))

/-- Erratum (`lsample.tex:426`): omitting $\sqrt{n}$ in $(\bar{X}_n - \mu) / \sigma$ gives
convergence in probability to $0$, not $\mathcal{N}(0, 1)$; at $z = 1$,
$P((\bar{X}_n - \mu)/\sigma \le 1) \to 1 \ne \Phi(1)$. -/
theorem erratum_sampleMean_unscaled_tendsto_zero [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hvar : 0 < Var[X 0; P]) :
    TendstoInMeasure P
        (fun n ω ↦ ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - P[X 0]) / √Var[X 0; P])
        atTop (fun _ ↦ (0 : ℝ)) ∧
      Tendsto (fun n ↦ P.real {ω |
        ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - P[X 0]) / √Var[X 0; P] ≤ 1})
        atTop (𝓝 1) ∧
      cdf (gaussianReal 0 1) 1 < 1 := by
  have hs_pos : 0 < √Var[X 0; P] := Real.sqrt_pos.mpr hvar
  let U : ℕ → Ω → ℝ := fun n ω ↦
    ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - P[X 0]) / √Var[X 0; P]
  have hU_m (n : ℕ) : AEMeasurable (U n) P :=
    ((Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦ (hident i).aemeasurable_fst).div_const
      (n : ℝ) |>.sub_const P[X 0]).div_const √Var[X 0; P]
  have hU_in : TendstoInMeasure P U atTop (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε; simp only [Real.norm_eq_abs, sub_zero]
    have hgt := (tendstoInMeasure_iff_measureReal_norm (μ := P)
      (f := fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) (l := atTop)
      (g := fun _ ↦ P[X 0])).mp (wlln_sampleMean_of_memLp_two hind hident hL2).2
      (ε * √Var[X 0; P]) (mul_pos hε hs_pos)
    refine hgt.congr' (Eventually.of_forall fun n ↦ ?_)
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, U, abs_div, abs_of_pos hs_pos]
    exact (le_div_iff₀ hs_pos).symm
  have ht1 := ((tendstoInMeasure_iff_measureReal_gt_and_le hU_m
    (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ (0 : ℝ)) P) (P := P)).2.mp
      ((tendstoInMeasure_iff_measureReal_gt_and_le hU_m
        (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ (0 : ℝ)) P) (P := P)).1.mp hU_in))
    1 zero_lt_one
  refine ⟨hU_in, tendsto_of_tendsto_of_tendsto_of_le_of_le ht1 tendsto_const_nhds
    (fun n ↦ measureReal_mono (show {ω | |U n ω - 0| ≤ 1} ⊆ {ω | U n ω ≤ 1} from
      fun ω (hw : |U n ω - 0| ≤ 1) ↦ (le_abs_self _).trans (by rwa [sub_zero] at hw)))
    (fun n ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ),
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1⟩

end ConvergenceExamples

/-! ### 3. Laws of Large Numbers -/

section LawsOfLargeNumbers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Strong and Weak Laws of Large Numbers (`lsample.tex` lines 452–467). -/
theorem strong_and_weak_law_sampleMean [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hint : Integrable (X 0) P) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) atTop (𝓝 P[X 0])) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleMean (fun i : Fin (n + 1) ↦ X i.1 ω))
        atTop (𝓝 P[X 0])) ∧
      TendstoInMeasure P (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ))
        atTop (fun _ ↦ P[X 0]) := by
  have hslln := strong_law_ae_real X hint (fun _ _ hij ↦ hind.indepFun hij) hident
  have hslln_shift : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ sampleMean (fun i : Fin (n + 1) ↦ X i.1 ω)) atTop (𝓝 P[X 0]) := by
    filter_upwards [hslln] with ω hω
    exact (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦
      (sampleMean_fin_eq_sum_range_div X (n + 1) ω).symm
  have hwlln : TendstoInMeasure P (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ))
      atTop (fun _ ↦ P[X 0]) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ ((Finset.aemeasurable_fun_sum _
      fun i _ ↦ (hident i).aemeasurable_fst).div_const _).aestronglyMeasurable) hslln
  exact ⟨hslln, hslln_shift, hwlln⟩

/-- Bernoulli Law of Large Numbers (`lsample.tex` lines 469–503, `BLLN-02.png`). -/
theorem bernoulli_lln [IsProbabilityMeasure P] {p : I} {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (h_law : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P) :
    (∀ n, 1 ≤ n →
        P[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω)] = (p : ℝ) ∧
        Var[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω); P] = (p : ℝ) * (1 - p) / (n : ℝ) ∧
        ∫ ω, (sampleMean (fun i : Fin n ↦ X i.1 ω) - (p : ℝ)) ^ 2 ∂P =
          (p : ℝ) * (1 - p) / (n : ℝ)) ∧
      Tendsto (fun n ↦ ∫ ω, (sampleMean (fun i : Fin (n + 1) ↦ X i.1 ω) - (p : ℝ)) ^ 2 ∂P)
        atTop (𝓝 0) ∧
      TendstoInMeasure P (fun n ω ↦ sampleMean (fun i : Fin (n + 1) ↦ X i.1 ω))
        atTop (fun _ ↦ (p : ℝ)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleMean (fun i : Fin (n + 1) ↦ X i.1 ω))
        atTop (𝓝 (p : ℝ))) := by
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(h_law i).aemeasurable, (h_law 0).aemeasurable, (h_law i).map_eq.trans (h_law 0).map_eq.symm⟩
  have hL2 : MemLp (X 0) 2 P := (h_law 0).memLp
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (integrable_bernoulliMeasure _ _ _ _))
  have hmean0 : P[X 0] = (p : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (h_law 0)
  have hvar0 : Var[X 0; P] = (p : ℝ) * (1 - p) :=
    TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (h_law 0)
  have hstats (n : ℕ) (hn : 1 ≤ n) :
      P[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω)] = (p : ℝ) ∧
      Var[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω); P] = (p : ℝ) * (1 - p) / (n : ℝ) ∧
      ∫ ω, (sampleMean (fun i : Fin n ↦ X i.1 ω) - (p : ℝ)) ^ 2 ∂P =
        (p : ℝ) * (1 - p) / (n : ℝ) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hm : P[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω)] = (p : ℝ) := by
      rw [integral_sampleMean_of_identDistrib (⟨0, hn⟩ : Fin n) (fun i : Fin n ↦ hident i.1)
        (hL2.integrable one_le_two), hmean0]
    have hv : Var[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω); P] = (p : ℝ) * (1 - p) / n := by
      rw [variance_sampleMean_eq_div (⟨0, hn⟩ : Fin n) (hind.precomp Fin.val_injective)
        (fun i : Fin n ↦ hident i.1) hL2, hvar0, Fintype.card_fin]
    have hL2n : MemLp (fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω)) 2 P :=
      memLp_sampleMean_two fun i : Fin n ↦ (hident i.1).symm.memLp_snd hL2
    refine ⟨hm, hv, ?_⟩
    rw [integral_sub_const_sq hL2n (p : ℝ), hm, hv, sub_self, zero_pow two_ne_zero, add_zero]
  have hmse_lim :
      Tendsto (fun n ↦ ∫ ω, (sampleMean (fun i : Fin (n + 1) ↦ X i.1 ω) - (p : ℝ)) ^ 2 ∂P)
        atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr
      fun n ↦ (hstats (n + 1) (Nat.succ_pos n)).2.2.symm
  have hslln := (strong_and_weak_law_sampleMean (hL2.integrable one_le_two) hind hident).2.1
  rw [hmean0] at hslln
  exact ⟨hstats, hmse_lim, tendsto_mse_implies_tendstoInMeasure (fun n ↦
    ((memLp_sampleMean_two fun i : Fin (n + 1) ↦ (hident i.1).symm.memLp_snd hL2).sub
      (memLp_const (p : ℝ))).integrable_sq) hmse_lim, hslln⟩

/-- Fair-coin Bernoulli Law of Large Numbers ($p = 1/2$, `lsample.tex` lines 473–497,
`BLLN-02.png`): $\mathrm{Var}(\bar{X}_n) = 1 / (4n) \to 0$. -/
theorem fair_coin_lln [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (h_law : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num, by norm_num⟩) P) :
    (∀ n, 1 ≤ n →
        Var[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω); P] = 1 / (4 * (n : ℝ))) ∧
      TendstoInMeasure P (fun n ω ↦ sampleMean (fun i : Fin (n + 1) ↦ X i.1 ω))
        atTop (fun _ ↦ (1 / 2 : ℝ)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleMean (fun i : Fin (n + 1) ↦ X i.1 ω))
        atTop (𝓝 (1 / 2 : ℝ))) := by
  have hb := bernoulli_lln hind h_law
  refine ⟨fun n hn ↦ ?_, hb.2.2.1, hb.2.2.2⟩
  rw [(hb.1 n hn).2.1]; norm_num [div_eq_mul_inv]; ring

/-- Gaussian i.i.d. sample mean converges in probability and almost surely to $\mu$
(`lsample.tex` lines 505–507). -/
theorem gaussian_sampleMean_lln [IsProbabilityMeasure P] {μ : ℝ} {v : ℝ≥0} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (h_law : ∀ i, HasLaw (X i) (gaussianReal μ v) P) :
    TendstoInMeasure P (fun n ω ↦ sampleMean (fun i : Fin (n + 1) ↦ X i.1 ω))
        atTop (fun _ ↦ μ) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleMean (fun i : Fin (n + 1) ↦ X i.1 ω))
        atTop (𝓝 μ)) := by
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(h_law i).aemeasurable, (h_law 0).aemeasurable, (h_law i).map_eq.trans (h_law 0).map_eq.symm⟩
  have hL2 : MemLp (X 0) 2 P := (h_law 0).memLp (memLp_id_gaussianReal 2)
  have hmean0 : P[X 0] = μ := by rw [(h_law 0).integral_eq, integral_id_gaussianReal]
  have hslln := (strong_and_weak_law_sampleMean (hL2.integrable one_le_two) hind hident).2.1
  rw [hmean0] at hslln
  exact ⟨tendstoInMeasure_of_tendsto_ae (fun n ↦ (memLp_sampleMean_two fun i : Fin (n + 1) ↦
    (hident i.1).symm.memLp_snd hL2).aestronglyMeasurable) hslln, hslln⟩

end LawsOfLargeNumbers

/-! ### 4. Central Limit Theorem and Quantitative Berry--Esseen Bounds -/

section CentralLimitAndBerryEsseen

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- **Central Limit Theorem** (`lsample.tex` lines 511–520). -/
theorem central_limit_theorem [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hL2 : MemLp (X 0) 2 P) (hvar : 0 < Var[X 0; P])
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    let Zbar : ℕ → Ω → ℝ := fun n ω ↦
      (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0])
    (∀ n, 1 ≤ n → ∀ ω,
        Zbar n ω = (√(n : ℝ) * (sampleMean (fun i : Fin n ↦ X i.1 ω) - P[X 0])) / √Var[X 0; P]) ∧
      TendstoInDistribution Zbar atTop Z (fun _ ↦ P) P' ∧
      ∀ z : ℝ, Tendsto (fun n ↦ P.real {ω | Zbar n ω ≤ z}) atTop
        (𝓝 (∫ x in Set.Iic z, gaussianPDFReal 0 1 x)) := by
  dsimp only
  let Zbar : ℕ → Ω → ℝ := fun n ω ↦
    (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0])
  have hs_pos : 0 < √Var[X 0; P] := Real.sqrt_pos.mpr hvar
  have hY : HasLaw (fun ω ↦ √Var[X 0; P] * Z ω) (gaussianReal 0 Var[X 0; P].toNNReal) P' := by
    convert gaussianReal_const_mul hZ (√Var[X 0; P]) using 2
    · rw [mul_zero]
    · ext; simp [Real.sq_sqrt hvar.le, hvar.le]
  have hclt := (tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL2 hind hident).continuous_comp
    (g := fun x ↦ (√Var[X 0; P])⁻¹ * x) (by fun_prop)
  have hZbar_eq : (fun (n : ℕ) ↦ (fun x ↦ (√Var[X 0; P])⁻¹ * x) ∘
      fun ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * P[X 0])) = Zbar := by
    ext n ω; simp only [Function.comp_apply, Zbar, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_inv_rev]; ring
  have hlim_eq : ((fun x ↦ (√Var[X 0; P])⁻¹ * x) ∘ fun ω ↦ √Var[X 0; P] * Z ω) = Z := by
    ext ω; simp only [Function.comp_apply, inv_mul_cancel_left₀ hs_pos.ne']
  rw [hZbar_eq, hlim_eq] at hclt
  have hform (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
      Zbar n ω = (√(n : ℝ) * (sampleMean (fun i : Fin n ↦ X i.1 ω) - P[X 0])) / √Var[X 0; P] := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [Zbar, sampleMean_fin_eq_sum_range_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rw [show √(n : ℝ) * ((∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - P[X 0]) =
        (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * P[X 0]) by
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]]
    ring
  refine ⟨hform, hclt, fun z ↦ ?_⟩
  have : NullSingletonClass (P'.map Z) := hZ.map_eq ▸ nullSingletonClass_gaussianReal one_ne_zero
  have hcdf := hclt.tendsto_cdf z
  have h_eq (n : ℕ) : cdf (P.map (Zbar n)) z = P.real {ω | Zbar n ω ≤ z} := by
    rw [Measure.cdf_map P (Zbar n) (hclt.forall_aemeasurable n)]; rfl
  simpa only [h_eq, hZ.map_eq, cdf_gaussianReal_zero_one_eq_integral] using hcdf

private lemma sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_of_shevtsova
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} {C : ℝ} (hC : (4748 / 10000 : ℝ) ≤ C)
    (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      C * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) := by
  let μ0 : ℝ := P[X 0]
  let Y : Fin n → Ω → ℝ := fun j ω ↦ X j.1 ω - μ0
  let i₀ : Fin n := ⟨0, hn⟩
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hX0_int1 : Integrable (X 0) P := by
    refine ((integrable_const (1 : ℝ)).add hint3).mono' hX0_aem.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_or_gt |X 0 ω| 1 with hle | hgt
    · linarith [pow_nonneg (abs_nonneg (X 0 ω)) 3]
    · linarith [pow_le_pow_right₀ hgt.le (by omega : 1 ≤ 3)]
  have hindY : iIndepFun Y P :=
    (hind.precomp Fin.val_injective).comp (fun _ x ↦ x - μ0) fun _ ↦ measurable_sub_const μ0
  have hidentY : ∀ j : Fin n, IdentDistrib (Y j) (Y i₀) P P := fun j ↦
    (hident j.1).comp (measurable_sub_const μ0)
  have hmeanY : ∫ ω, Y i₀ ω ∂P = 0 := by
    dsimp [Y, i₀, μ0]
    rw [integral_sub hX0_int1 (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have hsqY : ∫ ω', (Y ⟨0, hn⟩ ω') ^ 2 ∂P = Var[X 0; P] :=
    (variance_eq_integral hX0_aem).symm
  have hvarY : 0 < ∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P := hsqY.symm ▸ hvar
  have hint3Y : Integrable (fun ω ↦ |Y i₀ ω| ^ 3) P := by
    dsimp [Y, i₀, μ0]
    refine ((hint3.add (integrable_const (|μ0| ^ 3))).const_mul 4).mono'
      ((continuous_abs.pow 3).measurable.comp_aemeasurable
        (hX0_aem.sub_const μ0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs]
    have htri : |X 0 ω - μ0| ≤ |X 0 ω| + |μ0| := abs_sub (X 0 ω) μ0
    have hpow3 : (|X 0 ω| + |μ0|) ^ 3 ≤ 4 * (|X 0 ω| ^ 3 + |μ0| ^ 3) := by
      have ha : 0 ≤ |X 0 ω| := abs_nonneg _
      have hb : 0 ≤ |μ0| := abs_nonneg _
      nlinarith [sq_nonneg (|X 0 ω| - |μ0|)]
    exact (pow_le_pow_left₀ (abs_nonneg _) htri 3).trans hpow3
  have hshev := sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova
    hn hindY hidentY hmeanY hvarY hint3Y
  have hsum_eq (ω : Ω) : ∑ j : Fin n, Y j ω = ∑ j ∈ Finset.range n, (X j ω - P[X 0]) :=
    Fin.sum_univ_eq_sum_range (fun j ↦ X j ω - μ0) n
  have hset (x : ℝ) :
      {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} =
      {ω | (√(∫ ω', (Y ⟨0, hn⟩ ω') ^ 2 ∂P) * √(n : ℝ))⁻¹ * ∑ j : Fin n, Y j ω ≤ x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hsqY, hsum_eq]
  have hrange : (Set.range fun x : ℝ ↦
      |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) =
      Set.range fun x : ℝ ↦
        |P.real {ω | (√(∫ ω', (Y ⟨0, hn⟩ ω') ^ 2 ∂P) * √(n : ℝ))⁻¹ *
          ∑ j : Fin n, Y j ω ≤ x} - cdf (gaussianReal 0 1) x| := by
    congr 1
    ext x
    rw [hset x]
  rw [hrange]
  refine hshev.trans ?_
  rw [show (∫ ω, |Y ⟨0, hn⟩ ω| ^ 3 ∂P) = ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P from rfl, hsqY]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3))
    (by positivity)

/-- **Quantitative Shiganov--Berry--Esseen bounds** (`lsample.tex` line 522):
both `0.7655` and the paper's `0.77` bound hold for i.i.d. samples with finite third moment,
derived from Shevtsova's `0.4748` Berry--Esseen constant. -/
theorem berry_esseen_shiganov_and_paper [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ}
    (hind : iIndepFun X P) (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) :
    let Zbar : Ω → ℝ := fun ω ↦
      (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0])
    sSup (Set.range fun z : ℝ ↦
        |P.real {ω | Zbar ω ≤ z} - ∫ x in Set.Iic z, gaussianPDFReal 0 1 x|) ≤
      (7655 / 10000 : ℝ) * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) /
        (Var[X 0; P] ^ (3 / 2 : ℝ) * √(n : ℝ)) ∧
    ∀ z : ℝ,
      |P.real {ω | Zbar ω ≤ z} - ∫ x in Set.Iic z, gaussianPDFReal 0 1 x| ≤
        (77 / 100 : ℝ) * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) /
          (Var[X 0; P] ^ (3 / 2 : ℝ) * √(n : ℝ)) := by
  dsimp only
  have hpow : (√Var[X 0; P]) ^ 3 = Var[X 0; P] ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hvar.le]; norm_num
  simp_rw [← cdf_gaussianReal_zero_one_eq_integral]; rw [← hpow]
  have h7655 := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_of_shevtsova
    (C := (7655 / 10000 : ℝ)) (by norm_num) hind hident hint3 hvar hn
  have h77 := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_of_shevtsova
    (C := (77 / 100 : ℝ)) (by norm_num) hind hident hint3 hvar hn
  refine ⟨h7655, fun z ↦ (le_csSup ?_ (Set.mem_range_self z)).trans h77⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  have h1 : P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := P) (s :=
    {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x}), cdf_le_one (gaussianReal 0 1) x],
    by linarith [cdf_nonneg (gaussianReal 0 1) x]⟩

end CentralLimitAndBerryEsseen

/-! ### 5. Applied CLT Examples, Gaussian Tail Bounds, and Binary KL Divergence -/

section AppliedExamples

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma map_reflect_uniformMeasure (a b : ℝ) :
    (TauCeti.Probability.uniformMeasure a b).map (fun x ↦ a + b - x) =
      TauCeti.Probability.uniformMeasure a b := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, TauCeti.Probability.uniformMeasure_apply,
    TauCeti.Probability.uniformMeasure_apply]
  congr 1
  let T : ℝ → ℝ := fun x ↦ a + b - x
  have hT_map : Measure.map T volume = volume :=
    Measure.map_sub_left_eq_self (volume : Measure ℝ) (a + b)
  have hpre : T ⁻¹' Set.Ioc a b = Set.Ico a b := by
    ext x; simp only [T, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hdiff : volume (T ⁻¹' s ∩ Set.Ioc a b) = volume (T ⁻¹' s ∩ Set.Ico a b) :=
    measure_congr (ae_eq_set_inter .rfl Ico_ae_eq_Ioc.symm)
  rw [hdiff, ← hpre, ← Set.preimage_inter,
    ← Measure.map_apply (by fun_prop) (hs.inter measurableSet_Ioc), hT_map]

private lemma sum_centered_uniform_symm_tail [IsProbabilityMeasure P] {n : ℕ}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (h_law : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 5 50) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < ∑ i ∈ Finset.range n, (X i ω - 55 / 2)} =
      (1 / 2 : ℝ) * P.real {ω | t < |∑ i ∈ Finset.range n, (X i ω - 55 / 2)|} := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i.1 ω - 55 / 2
  have hYm : ∀ i : Fin n, AEMeasurable (Y i) P := fun i ↦ (h_law i.1).aemeasurable.sub_const _
  have hY_sym (i : Fin n) : (P.map (Y i)).map Neg.neg = P.map (Y i) := by
    have hcomp : Neg.neg ∘ (fun x : ℝ ↦ x - 55 / 2) =
        (fun x : ℝ ↦ x - 55 / 2) ∘ fun x ↦ 5 + 50 - x := by ext x; simp; ring
    have hmi : P.map (Y i) =
        (TauCeti.Probability.uniformMeasure 5 50).map (fun x ↦ x - 55 / 2) := by
      rw [show Y i = (fun x ↦ x - 55 / 2) ∘ X i.1 from rfl,
        ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (h_law i.1).aemeasurable,
        (h_law i.1).map_eq]
    rw [hmi, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop), hcomp,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop),
      map_reflect_uniformMeasure]
  have hpi : P.map (fun ω (i : Fin n) ↦ Y i ω) = Measure.pi fun i : Fin n ↦ P.map (Y i) :=
    (iIndepFun_iff_map_fun_eq_pi_map hYm).mp
      ((hind.precomp Fin.val_injective).comp (fun _ x ↦ x - 55 / 2) fun _ ↦
        measurable_id.sub_const _)
  have hpi_neg : P.map (fun ω (i : Fin n) ↦ -Y i ω) = P.map (fun ω (i : Fin n) ↦ Y i ω) := by
    have (i : Fin n) : IsProbabilityMeasure (P.map (Y i)) :=
      (Measure.isProbabilityMeasure_map_iff (hYm i)).2 inferInstance
    have hm_neg : Measurable (fun v : Fin n → ℝ ↦ fun i ↦ -v i) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
    calc P.map (fun ω (i : Fin n) ↦ -Y i ω)
        = (P.map (fun ω (i : Fin n) ↦ Y i ω)).map (fun v (i : Fin n) ↦ -v i) :=
            (AEMeasurable.map_map_of_aemeasurable hm_neg.aemeasurable
              (aemeasurable_pi_iff.mpr hYm)).symm
      _ = (Measure.pi fun i : Fin n ↦ P.map (Y i)).map (fun v (i : Fin n) ↦ -v i) := by rw [hpi]
      _ = Measure.pi fun i : Fin n ↦ (P.map (Y i)).map Neg.neg :=
            Measure.pi_map_pi fun _ ↦ measurable_neg.aemeasurable
      _ = P.map (fun ω (i : Fin n) ↦ Y i ω) := by simp_rw [hY_sym, hpi]
  have hmap_neg : P.map (fun ω ↦ -∑ i : Fin n, Y i ω) = P.map (fun ω ↦ ∑ i : Fin n, Y i ω) := by
    have hm_sum : Measurable (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hYm_neg : AEMeasurable (fun ω (i : Fin n) ↦ -Y i ω) P :=
      aemeasurable_pi_iff.mpr fun i ↦ (hYm i).neg
    calc P.map (fun ω ↦ -∑ i : Fin n, Y i ω)
        = (P.map (fun ω (i : Fin n) ↦ -Y i ω)).map (fun v ↦ ∑ i : Fin n, v i) := by
            rw [AEMeasurable.map_map_of_aemeasurable hm_sum.aemeasurable hYm_neg]
            congr 1; ext ω; simp [Finset.sum_neg_distrib]
      _ = (P.map (fun ω (i : Fin n) ↦ Y i ω)).map (fun v ↦ ∑ i : Fin n, v i) := by rw [hpi_neg]
      _ = P.map (fun ω ↦ ∑ i : Fin n, Y i ω) :=
            AEMeasurable.map_map_of_aemeasurable hm_sum.aemeasurable (aemeasurable_pi_iff.mpr hYm)
  have hsum_eq (ω : Ω) : ∑ i ∈ Finset.range n, (X i ω - 55 / 2) = ∑ i : Fin n, Y i ω := by
    simp [Y, Finset.sum_range (fun i ↦ X i ω - 55 / 2)]
  have hmS : AEMeasurable (fun ω ↦ ∑ i : Fin n, Y i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hYm i
  have hmS_neg : AEMeasurable (fun ω ↦ -∑ i : Fin n, Y i ω) P := hmS.neg
  have hpos_neg : P.real {ω | t < ∑ i : Fin n, Y i ω} = P.real {ω | ∑ i : Fin n, Y i ω < -t} := by
    calc P.real {ω | t < ∑ i : Fin n, Y i ω}
        = (P.map (fun ω ↦ ∑ i : Fin n, Y i ω)).real (Set.Ioi t) :=
            (map_measureReal_apply_of_aemeasurable hmS measurableSet_Ioi).symm
      _ = (P.map (fun ω ↦ -∑ i : Fin n, Y i ω)).real (Set.Ioi t) := by rw [hmap_neg]
      _ = P.real {ω | ∑ i : Fin n, Y i ω < -t} := by
            rw [map_measureReal_apply_of_aemeasurable hmS_neg measurableSet_Ioi]
            congr 1; ext ω; simp [lt_neg]
  have hunion : {ω | t < |∑ i : Fin n, Y i ω|} =
      {ω | t < ∑ i : Fin n, Y i ω} ∪ {ω | ∑ i : Fin n, Y i ω < -t} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs, lt_neg]
  have hdisj : Disjoint {ω | t < ∑ i : Fin n, Y i ω} {ω | ∑ i : Fin n, Y i ω < -t} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by change t < _ at h1; change _ < -t at h2; linarith
  have hnull : NullMeasurableSet {ω | ∑ i : Fin n, Y i ω < -t} P :=
    hmS.nullMeasurable measurableSet_Iio
  simp_rw [hsum_eq]
  rw [hunion, measureReal_union₀ hnull hdisj.aedisjoint, ← hpos_neg]; ring

private lemma uniform_five_fifty_third_abs_moment :
    ∫ x, |x - 55 / 2| ^ 3 ∂TauCeti.Probability.uniformMeasure 5 50 = 91125 / 32 := by
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (5 : ℝ) ≤ 50),
    show ((50 : ℝ) - 5)⁻¹ = 1 / 45 by norm_num, smul_eq_mul,
    intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ |y| ^ 3) (55 / 2)]
  norm_num
  have hint : Continuous (fun y : ℝ ↦ |y| ^ 3) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (-(45 / 2)) 0) (hint.intervalIntegrable 0 (45 / 2))]
  have hl : ∫ y in (-(45 / 2) : ℝ)..0, |y| ^ 3 = ∫ y in (-(45 / 2) : ℝ)..0, -y ^ 3 :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hy; rw [abs_of_nonpos hy.2]; ring
  have hr : ∫ y in (0 : ℝ)..(45 / 2), |y| ^ 3 = ∫ y in (0 : ℝ)..(45 / 2), y ^ 3 :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hy; rw [abs_of_nonneg hy.1]
  rw [hl, hr, intervalIntegral.integral_neg, integral_pow, integral_pow]; norm_num

/-- 100-bag `Unif([5, 50])` example (`lsample.tex` lines 542–559):
mean `27.5`, variance `168.75`, Chebyshev `27/100`, symmetric half-Chebyshev `27/200`, Cantelli
`27/127`, Berry--Esseen at `250 / √16875`, and the `275` vs `250` slip. -/
theorem hundred_bags_uniform_bounds [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (h_law : ∀ i, HasLaw (X i) (TauCeti.Probability.uniformMeasure 5 50) P) :
    P[X 0] = 55 / 2 ∧ Var[X 0; P] = 675 / 4 ∧
    P.real {ω | 250 < |∑ i ∈ Finset.range 100, X i ω - 2750|} ≤ 27 / 100 ∧
    P.real {ω | 3000 < ∑ i ∈ Finset.range 100, X i ω} =
      (1 / 2 : ℝ) * P.real {ω | 250 < |∑ i ∈ Finset.range 100, X i ω - 2750|} ∧
    P.real {ω | 3000 < ∑ i ∈ Finset.range 100, X i ω} ≤ 27 / 200 ∧
    P.real {ω | 3000 < ∑ i ∈ Finset.range 100, X i ω} ≤ 27 / 127 ∧
    |P.real {ω | ∑ i ∈ Finset.range 100, X i ω ≤ 3000} -
        cdf (gaussianReal 0 1) (250 / √16875)| ≤
      (77 / 100 : ℝ) * (91125 / 32) / ((√(675 / 4 : ℝ)) ^ 3 * √100) ∧
    ((∀ ω, (∑ i ∈ Finset.range 100, X i ω - 2750) / √16875 ≤ 250 / √16875 ↔
        ∑ i ∈ Finset.range 100, X i ω ≤ 3000) ∧
      (∀ ω, (∑ i ∈ Finset.range 100, X i ω - 3000) / √16875 ≤ 275 / √16875 ↔
        ∑ i ∈ Finset.range 100, X i ω ≤ 3275) ∧
      cdf (gaussianReal 0 1) (250 / √16875) < cdf (gaussianReal 0 1) (275 / √16875)) := by
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(h_law i).aemeasurable, (h_law 0).aemeasurable, (h_law i).map_eq.trans (h_law 0).map_eq.symm⟩
  have hmean0 : P[X 0] = 55 / 2 := by
    rw [(h_law 0).integral_eq, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
    norm_num
  have hvar0 : Var[X 0; P] = 675 / 4 := by
    rw [(h_law 0).variance_eq, TauCeti.Probability.variance_id_uniformMeasure (by norm_num)]
    norm_num
  have hL2 : MemLp (X 0) 2 P := (h_law 0).memLp <| by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    exact TauCeti.Probability.integrable_uniformMeasure
      (continuousOn_pow 2 |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P := (h_law 0).integrable_comp
    (TauCeti.Probability.integrable_uniformMeasure
      ((continuous_abs.pow 3).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
  have hL2_sum : MemLp (fun ω ↦ ∑ i ∈ Finset.range 100, X i ω) 2 P :=
    memLp_finsetSum (Finset.range 100) fun i _ ↦ (hident i).symm.memLp_snd hL2
  have hmean_sum : P[fun ω ↦ ∑ i ∈ Finset.range 100, X i ω] = 2750 := by
    rw [integral_finsetSum _ fun i _ ↦ (hident i).symm.integrable_snd (hL2.integrable one_le_two)]
    simp_rw [fun i ↦ (hident i).integral_eq, hmean0, Finset.sum_const, Finset.card_range]; norm_num
  have hvar_sum : Var[fun ω ↦ ∑ i ∈ Finset.range 100, X i ω; P] = 16875 := by
    rw [show (fun ω ↦ ∑ i ∈ Finset.range 100, X i ω) = fun ω ↦ ∑ i : Fin 100, X i.1 ω by
      ext ω; simp [Finset.sum_range], variance_sum_of_iIndepFun (hind.precomp Fin.val_injective)
      fun i : Fin 100 ↦ (hident i.1).symm.memLp_snd hL2]
    simp_rw [fun i : Fin 100 ↦ (hident i.1).variance_eq, hvar0, Finset.sum_const,
      Finset.card_fin]; norm_num
  have hcheb : P.real {ω | 250 < |∑ i ∈ Finset.range 100, X i ω - 2750|} ≤ 27 / 100 := by
    have hc := (chebyshev_inequality hL2_sum (ε := 250) (by norm_num)).2
    rw [hmean_sum, hvar_sum] at hc; exact hc.trans_eq (by norm_num)
  have hsym : P.real {ω | 3000 < ∑ i ∈ Finset.range 100, X i ω} =
      (1 / 2 : ℝ) * P.real {ω | 250 < |∑ i ∈ Finset.range 100, X i ω - 2750|} := by
    have hs := sum_centered_uniform_symm_tail (n := 100) hind h_law (t := 250) (by norm_num)
    have h1 : {ω | 3000 < ∑ i ∈ Finset.range 100, X i ω} =
        {ω | 250 < ∑ i ∈ Finset.range 100, (X i ω - 55 / 2)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have h2 : {ω | 250 < |∑ i ∈ Finset.range 100, X i ω - 2750|} =
        {ω | 250 < |∑ i ∈ Finset.range 100, (X i ω - 55 / 2)|} := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]; norm_num
    rwa [h1, h2]
  have hcant : P.real {ω | 3000 < ∑ i ∈ Finset.range 100, X i ω} ≤ 27 / 127 := by
    have hc := measureReal_sub_integral_ge_le_variance_div hL2_sum (t := 250) (by norm_num)
    rw [hmean_sum, hvar_sum] at hc
    exact (measureReal_mono (show {ω | 3000 < ∑ i ∈ Finset.range 100, X i ω} ⊆
        {ω | 250 ≤ ∑ i ∈ Finset.range 100, X i ω - 2750} from
        fun _ (hw : 3000 < _) ↦ by change 250 ≤ _; linarith)).trans
      (hc.trans_eq (by norm_num))
  have hbe : |P.real {ω | ∑ i ∈ Finset.range 100, X i ω ≤ 3000} -
        cdf (gaussianReal 0 1) (250 / √16875)| ≤
      (77 / 100 : ℝ) * (91125 / 32) / ((√(675 / 4 : ℝ)) ^ 3 * √100) := by
    have h077 := (berry_esseen_shiganov_and_paper hind hident hint3
      (by rw [hvar0]; norm_num) (n := 100) (by norm_num)).2 (250 / √16875)
    have h3m : ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P = 91125 / 32 := by
      rw [hmean0, ← uniform_five_fifty_third_abs_moment, ← (h_law 0).integral_comp (by fun_prop)]
      rfl
    have hset : {ω | (√Var[X 0; P] * √((100 : ℕ) : ℝ))⁻¹ *
        ∑ j ∈ Finset.range 100, (X j ω - P[X 0]) ≤ 250 / √16875} =
        {ω | ∑ i ∈ Finset.range 100, X i ω ≤ 3000} := by
      ext ω; simp only [Set.mem_ofPred_eq, hvar0, hmean0, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
      have hsq : √(675 / 4 : ℝ) * √(100 : ℝ) = √16875 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      rw [hsq, ← div_eq_inv_mul, div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hpow : (Var[X 0; P]) ^ (3 / 2 : ℝ) = (√(675 / 4 : ℝ)) ^ 3 := by
      rw [hvar0, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hset, hpow, h3m, ← cdf_gaussianReal_zero_one_eq_integral] at h077
    simpa using h077
  have hsqrt_pos : 0 < √16875 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨hmean0, hvar0, hcheb, hsym, by linarith, hcant, hbe, fun ω ↦ ?_, fun ω ↦ ?_,
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
      (div_lt_div_of_pos_right (by norm_num) hsqrt_pos)⟩ <;>
    (rw [div_le_div_iff_of_pos_right hsqrt_pos]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

/-- Two-sided Gaussian tail inequality (`lsample.tex` lines 561–566):
for $z > 0$, $(1 - z^{-2}) \frac{e^{-z^2/2}}{z \sqrt{2\pi}} < Q(z) <
\frac{e^{-z^2/2}}{z \sqrt{2\pi}}$, where
$Q(z) = \int_z^\infty \frac{1}{\sqrt{2\pi}} e^{-x^2/2}\,dx$. -/
theorem gaussianQ_two_sided_bounds {z : ℝ} (hz : 0 < z) :
    gaussianQ z = ∫ x in Set.Ioi z, gaussianPDFReal 0 1 x ∧
    (1 - 1 / z ^ 2) * Real.exp (-z ^ 2 / 2) / (z * √(2 * Real.pi)) < gaussianQ z ∧
      gaussianQ z < Real.exp (-z ^ 2 / 2) / (z * √(2 * Real.pi)) := by
  have hsp : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hub : gaussianQ z < Real.exp (-z ^ 2 / 2) / (z * √(2 * Real.pi)) := by
    have hg := mul_gaussianQ_lt_gaussianPDFReal z
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(z ^ 2 / 2) = -z ^ 2 / 2 by ring] at hg
    rw [lt_div_iff₀ (mul_pos hz hsp)]
    calc gaussianQ z * (z * √(2 * Real.pi))
        = (z * gaussianQ z) * √(2 * Real.pi) := by ring
      _ < ((√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)) * √(2 * Real.pi) :=
          mul_lt_mul_of_pos_right hg hsp
      _ = Real.exp (-z ^ 2 / 2) := by field_simp [hsp.ne']
  let f : ℝ → ℝ := fun x ↦ (x⁻¹ - (x ^ 3)⁻¹) * Real.exp (-x ^ 2 / 2)
  let h : ℝ → ℝ := fun x ↦ √(2 * Real.pi) * gaussianQ x - f x
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt h (-3 * (x ^ 4)⁻¹ * Real.exp (-x ^ 2 / 2)) x := fun x hx ↦ by
    have hx_ne : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    have hq : HasDerivAt (fun t ↦ √(2 * Real.pi) * gaussianQ t) (-Real.exp (-x ^ 2 / 2)) x := by
      refine ((hasDerivAt_gaussianQ x).const_mul √(2 * Real.pi)).congr_deriv ?_
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_neg, ← mul_assoc,
        mul_inv_cancel₀ hsp.ne', one_mul]; ring_nf
    have hpoly : HasDerivAt (fun t : ℝ ↦ t⁻¹ - (t ^ 3)⁻¹) (-x⁻¹ ^ 2 + 3 * (x ^ 4)⁻¹) x := by
      refine ((hasDerivAt_inv hx_ne).sub ((hasDerivAt_pow 3 x).inv
        (pow_ne_zero 3 hx_ne))).congr_deriv ?_
      field_simp [hx_ne]; ring
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
      refine (((hasDerivAt_pow 2 x).neg.div_const 2).exp).congr_deriv ?_
      simp only [Pi.neg_apply, Nat.cast_ofNat]; ring
    refine (hq.sub (hpoly.mul hexp)).congr_deriv ?_
    field_simp [hx_ne]; ring
  have hanti : StrictAntiOn h (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ioi] at hx; rw [(hderiv x hx).deriv]
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
          (inv_pos.mpr (pow_pos hx 4))) (Real.exp_pos _)
  have hlim : Tendsto h atTop (𝓝 0) := by
    have ht1 := (tendsto_const_nhds (x := √(2 * Real.pi))).mul tendsto_gaussianQ_atTop
    have hp1 : Tendsto (fun x : ℝ ↦ x⁻¹ - (x ^ 3)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_zero] using tendsto_inv_atTop_zero.sub
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (by norm_num : 3 ≠ 0)))
    have he : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| tendsto_atBot_mono' atTop
        (eventually_atTop.mpr ⟨2, fun x hx ↦ by nlinarith⟩) tendsto_neg_atTop_atBot
    simpa only [mul_zero, sub_zero] using ht1.sub (hp1.mul he)
  have hpos_z : 0 < h z := by
    by_contra hle
    have h1 : h (z + 1) < h z := hanti hz (Set.mem_Ioi.mpr (by linarith)) (lt_add_one z)
    have hlim_le : 0 ≤ h (z + 1) := le_of_tendsto hlim (eventually_atTop.mpr ⟨z + 1, fun y hy ↦
      hanti.antitoneOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hy⟩)
    linarith
  have hid : (1 - 1 / z ^ 2) * Real.exp (-z ^ 2 / 2) / (z * √(2 * Real.pi)) =
      f z / √(2 * Real.pi) := by
    simp only [f]; field_simp [hz.ne', hsp.ne']
  exact ⟨gaussianQ_eq_integral_gaussianPDFReal z,
    by rw [hid, div_lt_iff₀ hsp]; linarith [sub_pos.mp hpos_z], hub⟩

/-- Polling sample size bounds (`lsample.tex` lines 568–595, `CLTTB-03.png`). -/
theorem polling_sample_size_bounds (p : I) :
    (p : ℝ) * (1 - p) ≤ 1 / 4 ∧
    (∀ n : ℕ, 1 ≤ n → ((196 / 100 : ℝ) ≤ (1 / 100 : ℝ) / √(1 / (4 * (n : ℝ))) ↔ 9604 ≤ n)) ∧
    (1 / 100 : ℝ) / √(1 / (4 * (9604 : ℝ))) = 196 / 100 ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : Fin 9604 → Ω → ℝ} (_ : iIndepFun X P)
      (_ : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P),
      Var[fun ω ↦ sampleMean (fun i ↦ X i ω); P] ≤ 1 / (4 * 9604) ∧
      P.real {ω | 1 / 100 < |sampleMean (fun i ↦ X i ω) - (p : ℝ)|} ≤
        2 * Real.exp (-2 * 9604 * (1 / 100) ^ 2) ∧
      P.real {ω | 1 / 100 < |sampleMean (fun i ↦ X i ω) - (p : ℝ)|} ≤ 2500 / 9604 := by
  have hp_var : (p : ℝ) * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  refine ⟨hp_var, fun n hn ↦ ?_, ?_, fun {Ω} _ P _ X hind h_law ↦ ?_⟩
  · have heq : (1 / 100 : ℝ) / √(1 / (4 * (n : ℝ))) = √(n : ℝ) / 50 := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; ring
    rw [heq, le_div_iff₀ (by norm_num : (0 : ℝ) < 50),
      show (196 / 100 : ℝ) * 50 = 98 by norm_num, Real.le_sqrt' (by norm_num)]
    norm_cast
  · rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one,
      show (4 : ℝ) * 9604 = 196 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · have i₀ : Fin 9604 := ⟨0, by omega⟩
    have hident : ∀ i, IdentDistrib (X i) (X i₀) P P := fun i ↦
      ⟨(h_law i).aemeasurable, (h_law i₀).aemeasurable,
        (h_law i).map_eq.trans (h_law i₀).map_eq.symm⟩
    have hL2 : MemLp (X i₀) 2 P := (h_law i₀).memLp
      ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
        (integrable_bernoulliMeasure _ _ _ _))
    have hmean0 : P[X i₀] = (p : ℝ) :=
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (h_law i₀)
    have hvar0 : Var[X i₀; P] = (p : ℝ) * (1 - p) :=
      TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (h_law i₀)
    have hvar_m : Var[fun ω ↦ sampleMean (fun i ↦ X i ω); P] ≤ 1 / (4 * 9604) := by
      rw [variance_sampleMean_eq_div i₀ hind hident hL2, hvar0, Fintype.card_fin]
      exact (div_le_div_of_nonneg_right hp_var (by norm_num)).trans_eq (by norm_num)
    have hhoef := chernoff_bernoulli_sampleMean_hoeffding hind h_law (ε := 1 / 100) (by norm_num)
    rw [Fintype.card_fin] at hhoef
    have hcheb := (chebyshev_sampleMean i₀ hind hident hL2 (ε := 1 / 100) (by norm_num)).2
    rw [hmean0, hvar0, Fintype.card_fin] at hcheb
    exact ⟨hvar_m, hhoef.trans_eq (by norm_num),
      hcheb.trans ((div_le_div_of_nonneg_right hp_var (by norm_num)).trans_eq (by norm_num))⟩

/-- Binary KL divergence (`lsample.tex` lines 597–610):
equating `InformationTheory.klDiv` on Bernoulli measures with `InformationTheory.binaryKLDiv`,
log-difference identity, Gibbs' nonnegativity, zero characterization, and discrete sum split. -/
theorem binary_kl_divergence_properties (a p : I) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (InformationTheory.klDiv Ber((1 : ℝ), 0, a) Ber((1 : ℝ), 0, p)).toReal =
        binaryKLDiv (a : ℝ) (p : ℝ) ∧
      binaryKLDiv (a : ℝ) (p : ℝ) =
        (a : ℝ) * Real.log ((a : ℝ) / p) + (1 - (a : ℝ)) * Real.log ((1 - (a : ℝ)) / (1 - p)) ∧
      binaryKLDiv (a : ℝ) (p : ℝ) =
        (a : ℝ) * Real.log a + (1 - (a : ℝ)) * Real.log (1 - a) -
          (a : ℝ) * Real.log p - (1 - (a : ℝ)) * Real.log (1 - p) ∧
      0 ≤ binaryKLDiv (a : ℝ) (p : ℝ) ∧
      (binaryKLDiv (a : ℝ) (p : ℝ) = 0 ↔ a = p) ∧
      ∀ {X : Type*} [Fintype X] (a' p' : X → ℝ), (∀ x, p' x ≠ 0) →
        ∑ x : X, a' x * Real.log (a' x / p' x) =
          ∑ x : X, a' x * Real.log (a' x) - ∑ x : X, a' x * Real.log (p' x) := by
  have hkl : (InformationTheory.klDiv Ber((1 : ℝ), 0, a) Ber((1 : ℝ), 0, p)).toReal =
      binaryKLDiv (a : ℝ) (p : ℝ) := by
    rw [klDiv_bernoulliMeasure_scaled one_ne_zero a p, binaryKL_of_pos_of_lt_one a hp0 hp1,
      ← binaryKLDiv_def, ENNReal.toReal_ofReal (binaryKLDiv_nonneg ⟨a.2.1, a.2.2⟩ ⟨hp0, hp1⟩)]
  have hsplit : binaryKLDiv (a : ℝ) (p : ℝ) =
      (a : ℝ) * Real.log a + (1 - (a : ℝ)) * Real.log (1 - a) -
        (a : ℝ) * Real.log p - (1 - (a : ℝ)) * Real.log (1 - p) := by
    rw [binaryKLDiv_def]
    by_cases ha0 : (a : ℝ) = 0
    · simp [ha0]
    · by_cases ha1 : 1 - (a : ℝ) = 0
      · have ha' : (a : ℝ) = 1 := by linarith
        simp [ha']
      · rw [Real.log_div ha0 hp0.ne', Real.log_div ha1 (sub_pos.mpr hp1).ne']; ring
  refine ⟨hkl, binaryKLDiv_def _ _, hsplit, binaryKLDiv_nonneg ⟨a.2.1, a.2.2⟩ ⟨hp0, hp1⟩, ?_, ?_⟩
  · rw [binaryKLDiv_eq_zero_iff ⟨a.2.1, a.2.2⟩ ⟨hp0, hp1⟩, Subtype.ext_iff]
  · intro X _ a' p' hp'
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hax : a' x = 0
    · simp [hax]
    · rw [Real.log_div hax (hp' x)]; ring

end AppliedExamples

end Papers.arxiv_2401_08622
