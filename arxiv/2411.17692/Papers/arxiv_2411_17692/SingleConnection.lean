module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinhao Fan, Shreesh P Mysore, "Quantifying
   information stored in synaptic connections rather than in firing activities of neural
   networks", arXiv:2411.17692 (v2), https://arxiv.org/abs/2411.17692v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2411_17692.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.MultivariateLogNormal.Moments

/-!
# Information Encoded by One Synaptic Connection (Propositions 1.1 and 1.2)

Exact moment derivations, Fenton–Wilkinson log-normal moment-matching characterizations,
leave-one-out conditional-shift mutual-information identities, and closed-form univariate
surrogate evaluations for a single Hebbian connection `w_{ij}` under standard Lean axioms,
following `manuscript.tex:125–186` and `manuscript.tex:605–704` of Xinhao Fan and Shreesh P
Mysore (`arXiv:2411.17692v2`). Also records `errata_prop_1_2_weightM2_display_ne_variance` for
the `M_{2/l}` summation-index discrepancy in `manuscript.tex:699` vs `manuscript.tex:171`.
-/

@[expose] public section
namespace Papers.arxiv_2411_17692
open MeasureTheory ProbabilityTheory Real InformationTheory TauCeti.Probability
  PaperLib PaperLib.ProbabilityTheory PaperLib.InformationTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace
/-! ### 1. Coordinate products of multivariate log-normal patterns -/
/-- For a positive-definite matrix `M`, `pairLogVar M i j` is strictly positive for all `i, j`. -/
theorem pairLogVar_pos_of_posDef {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosDef) (i j : ι) :
    0 < pairLogVar M i j := by
  by_cases hij : i = j
  · subst hij
    have hpos := (hM.submatrix (Function.injective_of_subsingleton (![i] : Fin 1 → ι)))
      |>.dotProduct_mulVec_pos (fun h0 : (![1] : Fin 1 → ℝ) = 0 ↦ one_ne_zero (congrFun h0 0))
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial, Matrix.submatrix_apply,
      Matrix.cons_val_zero, one_mul] at hpos; rw [pairLogVar_def]; linarith
  · have hinj : Function.Injective ![i, j] := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    have hpos := (hM.submatrix hinj).dotProduct_mulVec_pos
      (fun h0 : (![1, 1] : Fin 2 → ℝ) = 0 ↦ one_ne_zero (congrFun h0 0))
    have hsymm : M j i = M i j := by simpa using hM.isHermitian.apply i j
    have heq : star (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (M.submatrix ![i, j] ![i, j] *ᵥ ![1, 1]) =
        pairLogVar M i j := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, pairLogVar_def, hsymm]; ring
    rwa [heq] at hpos
section CoordProducts
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {M : Matrix ι ι ℝ}
private lemma pair_inner_toEuclideanLin (hM : M.PosSemidef) (i j : ι) :
    ⟪(EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ ι),
      M.toEuclideanLin (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)⟫ =
      pairLogVar M i j := by
  have hentry (a b : ι) : (M.toEuclideanLin (EuclideanSpace.single b (1 : ℝ))) a = M a b := by
    simp [Matrix.toLpLin_apply]
  have hsymm : M j i = M i j := by simpa using hM.isHermitian.apply i j
  simp only [inner_add_left, inner_add_right, map_add, EuclideanSpace.inner_single_left,
    one_mul, conj_trivial, hentry, hsymm, pairLogVar_def]; ring
/-- Gaussian law of `log (Y i * Y j)` for a multivariate log-normal vector `Y`. -/
theorem hasLaw_log_mul_coord (hM : M.PosSemidef)
    (hY : HasLaw Y (multivariateLogNormalMeasure m M) P) (i j : ι) :
    HasLaw (fun ω ↦ log (Y ω i * Y ω j))
      (gaussianReal (m i + m j) (pairLogVar M i j).toNNReal) P := by
  let q : EuclideanSpace ℝ ι := EuclideanSpace.single i 1 + EuclideanSpace.single j 1
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪q, WithLp.toLp 2 fun r ↦ log (x r)⟫
  have hg_meas : Measurable g :=
    (continuous_const.inner continuous_id).measurable.comp EuclideanSpace.measurable_coordLog
  have hae : (fun ω ↦ g (Y ω)) =ᵐ[P] fun ω ↦ log (Y ω i * Y ω j) := by
    filter_upwards [(hasLaw_multivariateLogNormalMeasure_iff.mp hY).2.1] with ω hω
    change ⟪q, WithLp.toLp 2 fun r ↦ log (Y ω r)⟫ = _; rw [log_mul (hω i).ne' (hω j).ne']
    simp [q, inner_add_left]
  have hY_c (r : ι) : AEMeasurable (fun ω ↦ Y ω r) P :=
    ((measurable_pi_apply r).comp (WithLp.measurable_ofLp 2 _)).comp_aemeasurable hY.aemeasurable
  refine ⟨measurable_log.comp_aemeasurable ((hY_c i).mul (hY_c j)), ?_⟩
  rw [← Measure.map_congr hae, show (fun ω ↦ g (Y ω)) = g ∘ Y from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hY.aemeasurable, hY.map_eq]
  have hqm : ⟪q, m⟫ = m i + m j := by simp [q, inner_add_left]
  simpa only [g, q, hqm, pair_inner_toEuclideanLin hM i j] using
    map_inner_log_multivariateLogNormalMeasure m q hM
/-- Log-normal law of `Y i * Y j` for a multivariate log-normal vector `Y`. -/
theorem hasLaw_mul_coord (hM : M.PosSemidef)
    (hY : HasLaw Y (multivariateLogNormalMeasure m M) P) (i j : ι) :
    HasLaw (fun ω ↦ Y ω i * Y ω j)
      (logNormalMeasure (m i + m j) (pairLogVar M i j).toNNReal) P := by
  have hlog := hasLaw_log_mul_coord hM hY i j
  have hae : (fun ω ↦ exp (log (Y ω i * Y ω j))) =ᵐ[P] fun ω ↦ Y ω i * Y ω j := by
    filter_upwards [(hasLaw_multivariateLogNormalMeasure_iff.mp hY).2.1] with ω hω
    exact exp_log (mul_pos (hω i) (hω j))
  have hY_c (r : ι) : AEMeasurable (fun ω ↦ Y ω r) P :=
    ((measurable_pi_apply r).comp (WithLp.measurable_ofLp 2 _)).comp_aemeasurable hY.aemeasurable
  refine ⟨(hY_c i).mul (hY_c j), ?_⟩
  rw [← Measure.map_congr hae, logNormalMeasure_map_exp, ← hlog.map_eq,
    AEMeasurable.map_map_of_aemeasurable measurable_exp.aemeasurable hlog.aemeasurable]; rfl
private lemma memLp_two_mul_coord (hM : M.PosSemidef)
    (hY : HasLaw Y (multivariateLogNormalMeasure m M) P) (i j : ι) :
    MemLp (fun ω ↦ Y ω i * Y ω j) 2 P := by
  have hmul := hasLaw_mul_coord hM hY i j
  have hid := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    (integrable_pow_logNormalMeasure (m i + m j) (pairLogVar M i j).toNNReal 2)
  exact (memLp_map_measure_iff aestronglyMeasurable_id hmul.aemeasurable).mp (hmul.map_eq ▸ hid)
/-- Closed-form expectation `exp(m_i + m_j + pairLogVar M i j / 2)` of `Y i * Y j`. -/
theorem integral_mul_coord (hM : M.PosSemidef)
    (hY : HasLaw Y (multivariateLogNormalMeasure m M) P) (i j : ι) :
    ∫ ω, Y ω i * Y ω j ∂P = exp (m i + m j + pairLogVar M i j / 2) := by
  have hmul := hasLaw_mul_coord hM hY i j
  calc ∫ ω, Y ω i * Y ω j ∂P = ∫ x, x ∂(P.map fun ω ↦ Y ω i * Y ω j) :=
        (integral_map hmul.aemeasurable aestronglyMeasurable_id).symm
    _ = exp (m i + m j + pairLogVar M i j / 2) := by
        rw [hmul.map_eq, integral_id_logNormalMeasure, coe_toNNReal _ (pairLogVar_nonneg hM i j)]
/-- Closed-form variance of `Y i * Y j` for a multivariate log-normal vector `Y`. -/
theorem variance_mul_coord (hM : M.PosSemidef)
    (hY : HasLaw Y (multivariateLogNormalMeasure m M) P) (i j : ι) :
    Var[fun ω ↦ Y ω i * Y ω j; P] =
      (exp (pairLogVar M i j) - 1) * exp (2 * (m i + m j) + pairLogVar M i j) := by
  have hmul := hasLaw_mul_coord hM hY i j
  have h := variance_id_logNormalMeasure (m i + m j) (pairLogVar M i j).toNNReal
  rw [← hmul.map_eq, variance_id_map hmul.aemeasurable] at h
  simpa only [coe_toNNReal _ (pairLogVar_nonneg hM i j)] using h
end CoordProducts
/-! ### 2. Exact moments and Fenton–Wilkinson moment matching for `w_{ij}` -/
/-- Every `IsLogNormalPatternEnsemble` lives on a probability space `(Ω, P)`. -/
theorem IsLogNormalPatternEnsemble.isProbabilityMeasure {κ ι Ω : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (hEns : IsLogNormalPatternEnsemble P X μ S) : IsProbabilityMeasure P :=
  hEns.iIndepFun.iIndep.isProbabilityMeasure
private lemma iIndepFun_mul_coord {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι} {μ : κ → EuclideanSpace ℝ ι}
    {S : κ → Matrix ι ι ℝ} (hEns : IsLogNormalPatternEnsemble P X μ S) (i j : ι) :
    ProbabilityTheory.iIndepFun (fun k ω ↦ X k ω i * X k ω j) P :=
  hEns.iIndepFun.comp (fun _ (x : EuclideanSpace ℝ ι) ↦ x i * x j) (fun _ ↦ by fun_prop)
private lemma sum_mul_coord_moments {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (hEns : IsLogNormalPatternEnsemble P X μ S) (s : Finset κ) (i j : ι) :
    MemLp (fun ω ↦ ∑ k ∈ s, X k ω i * X k ω j) 2 P ∧
      (∫ ω, (∑ k ∈ s, X k ω i * X k ω j) ∂P =
        ∑ k ∈ s, exp (μ k i + μ k j + pairLogVar (S k) i j / 2)) ∧
      (Var[fun ω ↦ ∑ k ∈ s, X k ω i * X k ω j; P] = ∑ k ∈ s,
        (exp (pairLogVar (S k) i j) - 1) * exp (2 * (μ k i + μ k j) + pairLogVar (S k) i j)) := by
  let _ := hEns.isProbabilityMeasure
  have hm (k : κ) := memLp_two_mul_coord (hEns.posSemidef k) (hEns.hasLaw k) i j
  refine ⟨memLp_finsetSum s fun k _ ↦ hm k, ?_, ?_⟩
  · rw [integral_finsetSum s fun k _ ↦ (hm k).integrable one_le_two]
    exact Finset.sum_congr rfl fun k _ ↦
      integral_mul_coord (hEns.posSemidef k) (hEns.hasLaw k) i j
  · rw [show (fun ω ↦ ∑ k ∈ s, X k ω i * X k ω j) = ∑ k ∈ s, fun ω ↦ X k ω i * X k ω j from
        funext fun ω ↦ by simp,
      IndepFun.variance_sum (fun k _ ↦ hm k)
        (fun _ _ _ _ hne ↦ (iIndepFun_mul_coord hEns i j).indepFun hne)]
    exact Finset.sum_congr rfl fun k _ ↦
      variance_mul_coord (hEns.posSemidef k) (hEns.hasLaw k) i j
private lemma sum_var_term_pos_iff {κ ι : Type*} (s : Finset κ) (μ : κ → EuclideanSpace ℝ ι)
    {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosSemidef) (i j : ι) :
    (0 < ∑ k ∈ s, (exp (pairLogVar (S k) i j) - 1) *
      exp (2 * (μ k i + μ k j) + pairLogVar (S k) i j)) ↔ ∃ k ∈ s, 0 < pairLogVar (S k) i j := by
  rw [Finset.sum_pos_iff_of_nonneg fun k _ ↦ mul_nonneg
    (sub_nonneg.mpr (one_le_exp (pairLogVar_nonneg (hS k) i j))) (exp_nonneg _)]
  exact ⟨fun ⟨k, hks, hk⟩ ↦ ⟨k, hks, one_lt_exp_iff.mp
      (by linarith [pos_of_mul_pos_left hk (exp_nonneg _)])⟩,
    fun ⟨k, hks, hk⟩ ↦ ⟨k, hks, mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr hk)) (exp_pos _)⟩⟩
private lemma logNormalMeasure_moments_eq_iff {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 ≤ M₂)
    (m : ℝ) (v : ℝ≥0) :
    (∫ w, w ∂logNormalMeasure m v = M₁ ∧ Var[id; logNormalMeasure m v] = M₂) ↔
      m = log M₁ - 2⁻¹ * log (1 + M₂ / M₁ ^ 2) ∧ (v : ℝ) = log (1 + M₂ / M₁ ^ 2) := by
  rw [integral_id_logNormalMeasure, variance_id_logNormalMeasure]
  have h1pos : 0 < 1 + M₂ / M₁ ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hM₂ (sq_nonneg M₁))
  have h2m : 2 * m + (v : ℝ) = (m + (v : ℝ) / 2) + (m + (v : ℝ) / 2) := by ring
  refine ⟨fun ⟨hmean, hvar⟩ ↦ ?_, fun ⟨hm_eq, hv_eq⟩ ↦ ?_⟩
  · have hlog_mean : m + (v : ℝ) / 2 = log M₁ := by simpa using congrArg log hmean
    rw [h2m, exp_add, hmean, ← sq] at hvar
    have hexpv : exp (v : ℝ) = 1 + M₂ / M₁ ^ 2 := by
      linarith [(eq_div_iff (pow_ne_zero 2 hM₁.ne')).mpr hvar]
    exact ⟨by linarith [congrArg log hexpv, log_exp (v : ℝ)], by simpa using congrArg log hexpv⟩
  · have hmean : exp (m + (v : ℝ) / 2) = M₁ := by
      rw [show m + (v : ℝ) / 2 = log M₁ by linarith, exp_log hM₁]
    exact ⟨hmean, by rw [h2m, exp_add, hmean, ← sq, hv_eq, exp_log h1pos, add_sub_cancel_left,
      div_mul_cancel₀ M₂ (pow_ne_zero 2 hM₁.ne')]⟩

section FWParameters
variable {κ ι : Type*} [Fintype κ]
/-- Nonnegativity of `weightM2 μ S i j` when every `S k` is positive semidefinite. -/
theorem weightM2_nonneg (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosSemidef) (i j : ι) : 0 ≤ weightM2 μ S i j :=
  weightM2_def μ S i j ▸ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (sub_nonneg.mpr (one_le_exp (pairLogVar_nonneg (hS k) i j))) (exp_nonneg _)
/-- Nonnegativity of `fwLogVar μ S i j` when every `S k` is positive semidefinite. -/
theorem fwLogVar_nonneg (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosSemidef) (i j : ι) : 0 ≤ fwLogVar μ S i j :=
  fwLogVar_def μ S i j ▸ log_nonneg (le_add_of_nonneg_right
    (div_nonneg (weightM2_nonneg μ hS i j) (sq_nonneg _)))
/-- Strict positivity characterization of `fwLogVar μ S i j` for nonempty `κ`. -/
theorem fwLogVar_pos_iff [Nonempty κ] (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosSemidef) (i j : ι) :
    0 < fwLogVar μ S i j ↔ ∃ k, 0 < pairLogVar (S k) i j := by
  have hm1 := weightM1_pos μ S i j; have hm2_nn := weightM2_nonneg μ hS i j
  rw [fwLogVar_def, log_pos_iff (by positivity), lt_add_iff_pos_right,
    div_pos_iff_of_pos_right (sq_pos_of_pos hm1), weightM2_def,
    sum_var_term_pos_iff Finset.univ μ hS i j]; simp
/-- Positive-half Lebesgue density formula for the Fenton–Wilkinson log-normal distribution. -/
theorem prop_1_1_pdf (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j : ι)
    (hv : 0 < fwLogVar μ S i j) {w : ℝ} (hw : 0 < w) :
    logNormalPDFReal (fwLogMean μ S i j) (fwLogVar μ S i j).toNNReal w =
      1 / (w * fwLogStd μ S i j * √(2 * π)) *
        exp (-(log w - fwLogMean μ S i j) ^ 2 / (2 * fwLogStd μ S i j ^ 2)) := by
  rw [logNormalPDFReal_of_pos hw, coe_toNNReal _ hv.le,
    sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), fwLogStd_def, sq_sqrt hv.le, one_div]
  congr 2; ring
end FWParameters
section FiniteEnsembleMoments
variable {κ ι Ω : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
  {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
/-- Exact first moment `∫ ω, hebbianWeight X i j ω ∂P = weightM1 μ S i j`. -/
theorem integral_hebbianWeight (hEns : IsLogNormalPatternEnsemble P X μ S) (i j : ι) :
    ∫ ω, hebbianWeight X i j ω ∂P = weightM1 μ S i j :=
  (sum_mul_coord_moments hEns Finset.univ i j).2.1
/-- Exact variance `Var[hebbianWeight X i j; P] = weightM2 μ S i j`. -/
theorem variance_hebbianWeight (hEns : IsLogNormalPatternEnsemble P X μ S) (i j : ι) :
    Var[hebbianWeight X i j; P] = weightM2 μ S i j :=
  (sum_mul_coord_moments hEns Finset.univ i j).2.2
/-- Fenton–Wilkinson moment matching for `hebbianWeight X i j` on nonempty `κ`. -/
theorem prop_1_1_moment_matching [Nonempty κ] (hEns : IsLogNormalPatternEnsemble P X μ S)
    (i j : ι) : (∫ w, w ∂logNormalMeasure (fwLogMean μ S i j) (fwLogVar μ S i j).toNNReal =
      ∫ ω, hebbianWeight X i j ω ∂P) ∧
    (Var[id; logNormalMeasure (fwLogMean μ S i j) (fwLogVar μ S i j).toNNReal] =
      Var[hebbianWeight X i j; P]) := by
  rw [integral_hebbianWeight hEns i j, variance_hebbianWeight hEns i j,
    logNormalMeasure_moments_eq_iff (weightM1_pos μ S i j)
      (weightM2_nonneg μ hEns.posSemidef i j)]
  exact ⟨fwLogMean_def μ S i j,
    (coe_toNNReal _ (fwLogVar_nonneg μ hEns.posSemidef i j)).trans (fwLogVar_def μ S i j)⟩
/-- Uniqueness of Fenton–Wilkinson moment matching for `hebbianWeight X i j` on nonempty `κ`. -/
theorem prop_1_1_unique [Nonempty κ] (hEns : IsLogNormalPatternEnsemble P X μ S) (i j : ι)
    (m : ℝ) (v : ℝ≥0) : (∫ w, w ∂logNormalMeasure m v = ∫ ω, hebbianWeight X i j ω ∂P ∧
      Var[id; logNormalMeasure m v] = Var[hebbianWeight X i j; P]) ↔
      m = fwLogMean μ S i j ∧ (v : ℝ) = fwLogVar μ S i j := by
  rw [integral_hebbianWeight hEns i j, variance_hebbianWeight hEns i j,
    logNormalMeasure_moments_eq_iff (weightM1_pos μ S i j)
      (weightM2_nonneg μ hEns.posSemidef i j), ← fwLogMean_def, ← fwLogVar_def]
end FiniteEnsembleMoments
/-! ### 3. Leave-one-out weight `w_{ij/l}` and `manuscript.tex:699` discrepancy witness -/
section LeaveOneOutParameters
variable {κ ι : Type*} [Fintype κ]
/-- Strict positivity of `weightM1Except μ S l i j` when `∃ k, k ≠ l`. -/
theorem weightM1Except_pos (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) {l : κ}
    (hl : ∃ k, k ≠ l) (i j : ι) : 0 < weightM1Except μ S l i j := by
  classical
  obtain ⟨k, hkl⟩ := hl; exact weightM1Except_eq_sum_erase μ S l i j ▸
    Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨k, Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩⟩
/-- Nonnegativity of `weightM2Except μ S l i j` when every `S k` is positive semidefinite. -/
theorem weightM2Except_nonneg (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosSemidef) (l : κ) (i j : ι) : 0 ≤ weightM2Except μ S l i j := by
  classical
  exact weightM2Except_eq_sum_erase μ S l i j ▸ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (sub_nonneg.mpr (one_le_exp (pairLogVar_nonneg (hS k) i j))) (exp_nonneg _)
/-- Nonnegativity of `fwLogVarExcept μ S l i j` when every `S k` is positive semidefinite. -/
theorem fwLogVarExcept_nonneg (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosSemidef) (l : κ) (i j : ι) : 0 ≤ fwLogVarExcept μ S l i j :=
  fwLogVarExcept_def μ S l i j ▸ log_nonneg (le_add_of_nonneg_right
    (div_nonneg (weightM2Except_nonneg μ hS l i j) (sq_nonneg _)))
/-- Strict positivity characterization of `fwLogVarExcept μ S l i j`. -/
theorem fwLogVarExcept_pos_iff (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S k).PosSemidef) (l : κ) (i j : ι) :
    0 < fwLogVarExcept μ S l i j ↔ ∃ k ≠ l, 0 < pairLogVar (S k) i j := by
  classical
  have hm2_nn := weightM2Except_nonneg μ hS l i j
  refine ⟨fun hv ↦ ?_, fun ⟨k, hkl, hk⟩ ↦ ?_⟩
  · have h1 := (log_pos_iff (by positivity)).mp (fwLogVarExcept_def μ S l i j ▸ hv)
    have hm2 : 0 < weightM2Except μ S l i j :=
      hm2_nn.lt_of_ne' fun h0 ↦ by rw [h0, zero_div] at h1; linarith
    obtain ⟨k, hkm, hk⟩ := (sum_var_term_pos_iff _ μ hS i j).mp
      (weightM2Except_eq_sum_erase μ S l i j ▸ hm2)
    exact ⟨k, (Finset.mem_erase.mp hkm).1, hk⟩
  · have hm1 := weightM1Except_pos μ S ⟨k, hkl⟩ i j
    have hm2 : 0 < weightM2Except μ S l i j := weightM2Except_eq_sum_erase μ S l i j ▸
      (sum_var_term_pos_iff _ μ hS i j).mpr ⟨k, Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ k⟩, hk⟩
    exact fwLogVarExcept_def μ S l i j ▸
      log_pos (lt_add_of_pos_right 1 (div_pos hm2 (sq_pos_of_pos hm1)))
end LeaveOneOutParameters
section LeaveOneOutEnsemble
variable {κ ι Ω : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
  {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
/-- Under `IsLogNormalPatternEnsemble`, `hebbianWeightExcept X l i j` is independent of `X l`. -/
theorem indepFun_hebbianWeightExcept_pattern (hEns : IsLogNormalPatternEnsemble P X μ S)
    (l : κ) (i j : ι) : IndepFun (hebbianWeightExcept X l i j) (X l) P := by
  classical
  let s : Finset κ := Finset.univ.erase l
  have hind := hEns.iIndepFun.indepFun_finset₀ s {l}
    (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase l _)) hEns.aemeasurable
  let g₁ : (s → EuclideanSpace ℝ ι) → ℝ := fun f ↦ ∑ k : s, f k i * f k j
  have hg₁ : Measurable g₁ := (by fun_prop : Continuous g₁).measurable
  have hlhs : (g₁ ∘ fun ω (k : s) ↦ X k.1 ω) = hebbianWeightExcept X l i j := funext fun ω ↦ by
    change ∑ k : s, X k.1 ω i * X k.1 ω j = _
    rw [hebbianWeightExcept_apply, ← Finset.sum_coe_sort s]
  exact hlhs ▸
    hind.comp hg₁ (measurable_pi_apply (⟨l, Finset.mem_singleton_self l⟩ : ({l} : Finset κ)))
/-- Exact leave-one-out expectation `∫ ω, hebbianWeightExcept X l i j ω ∂P = weightM1Except`. -/
theorem integral_hebbianWeightExcept (hEns : IsLogNormalPatternEnsemble P X μ S)
    (l : κ) (i j : ι) : ∫ ω, hebbianWeightExcept X l i j ω ∂P = weightM1Except μ S l i j := by
  classical
  rw [hebbianWeightExcept_def, weightM1Except_eq_sum_erase]
  exact (sum_mul_coord_moments hEns (Finset.univ.erase l) i j).2.1
/-- Exact leave-one-out variance `Var[hebbianWeightExcept X l i j; P] = weightM2Except`. -/
theorem variance_hebbianWeightExcept (hEns : IsLogNormalPatternEnsemble P X μ S)
    (l : κ) (i j : ι) : Var[hebbianWeightExcept X l i j; P] = weightM2Except μ S l i j := by
  classical
  rw [hebbianWeightExcept_def, weightM2Except_eq_sum_erase]
  exact (sum_mul_coord_moments hEns (Finset.univ.erase l) i j).2.2
/-- Unique Fenton–Wilkinson moment matching for `hebbianWeightExcept X l i j`. -/
theorem hebbianWeightExcept_moment_matching_unique (hEns : IsLogNormalPatternEnsemble P X μ S)
    {l : κ} (hl : ∃ k, k ≠ l) (i j : ι) (m : ℝ) (v : ℝ≥0) :
    (∫ w, w ∂logNormalMeasure m v = ∫ ω, hebbianWeightExcept X l i j ω ∂P ∧
      Var[id; logNormalMeasure m v] = Var[hebbianWeightExcept X l i j; P]) ↔
      m = fwLogMeanExcept μ S l i j ∧ (v : ℝ) = fwLogVarExcept μ S l i j := by
  rw [integral_hebbianWeightExcept hEns l i j, variance_hebbianWeightExcept hEns l i j,
    logNormalMeasure_moments_eq_iff (weightM1Except_pos μ S hl i j)
      (weightM2Except_nonneg μ hEns.posSemidef l i j),
    ← fwLogMeanExcept_def, ← fwLogVarExcept_def]
/-- Leave-one-out Fenton–Wilkinson moment matching for `hebbianWeightExcept X l i j`. -/
theorem hebbianWeightExcept_moment_matching (hEns : IsLogNormalPatternEnsemble P X μ S) {l : κ}
    (hl : ∃ k, k ≠ l) (i j : ι) :
    (∫ w, w ∂logNormalMeasure (fwLogMeanExcept μ S l i j) (fwLogVarExcept μ S l i j).toNNReal =
      ∫ ω, hebbianWeightExcept X l i j ω ∂P) ∧
    (Var[id; logNormalMeasure (fwLogMeanExcept μ S l i j) (fwLogVarExcept μ S l i j).toNNReal] =
      Var[hebbianWeightExcept X l i j; P]) :=
  (hebbianWeightExcept_moment_matching_unique hEns hl i j _ _).mpr
    ⟨rfl, coe_toNNReal _ (fwLogVarExcept_nonneg μ hEns.posSemidef l i j)⟩
end LeaveOneOutEnsemble
/-- Canonical product-measure realization of `IsLogNormalPatternEnsemble`. -/
theorem isLogNormalPatternEnsemble_pi {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosSemidef) :
    IsLogNormalPatternEnsemble
      (Measure.pi fun k ↦ multivariateLogNormalMeasure (μ k) (S k)) (fun k ω ↦ ω k) μ S :=
  ⟨iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id, hS,
    fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩⟩
/-- Concrete `N = 2, d = 2` positive-definite log-normal ensemble (`μ k = 0`, `S k = 1`) showing
that `Var[hebbianWeightExcept X 0 0 1; P] = weightM2Except μ S 0 0 1` while `weightM2 μ S 0 1`
strictly exceeds `Var[hebbianWeightExcept X 0 0 1; P]`. -/
theorem errata_prop_1_2_weightM2_display_ne_variance :
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi fun k ↦ multivariateLogNormalMeasure (μ k) (S k)
    let X : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω k
    IsLogNormalPatternEnsemble P X μ S ∧ (∀ k, (S k).PosDef) ∧
      Var[hebbianWeightExcept X 0 0 1; P] = weightM2Except μ S 0 0 1 ∧
      Var[hebbianWeightExcept X 0 0 1; P] < weightM2 μ S 0 1 ∧
      Var[hebbianWeightExcept X 0 0 1; P] ≠ weightM2 μ S 0 1 := by
  intro μ S P X; have hpd : ∀ k : Fin 2, (S k).PosDef := fun _ ↦ Matrix.PosDef.one
  have hEns := isLogNormalPatternEnsemble_pi μ fun k ↦ (hpd k).posSemidef
  have hvar := variance_hebbianWeightExcept (X := X) hEns 0 0 1
  have hpair (k : Fin 2) : pairLogVar (S k) 0 1 = 2 := by
    simp only [S, pairLogVar_def, Matrix.one_apply, Fin.isValue, ↓reduceIte, zero_ne_one]
    norm_num
  have hlt : weightM2Except μ S 0 0 1 < weightM2 μ S 0 1 := by
    have hdiff : weightM2 μ S 0 1 - weightM2Except μ S 0 0 1 = (exp 2 - 1) * exp 2 := by
      rw [weightM2_def, weightM2Except_eq_sum_erase, Fin.sum_univ_two,
        show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton]
      simp [μ, hpair]
    linarith [mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr zero_lt_two)) (exp_pos 2)]
  exact ⟨hEns, hpd, hvar, hvar ▸ hlt, (hvar ▸ hlt).ne⟩
/-! ### 4. Conditional-shift mutual information and Proposition 1.2 surrogate evaluation -/
private lemma tilted_shear_gaussian_prod {α : Type*} [MeasurableSpace α] (μZ : Measure α)
    [IsProbabilityMeasure μZ] {φ : α → ℝ} (hφ : Measurable φ) :
    let f : ℝ × α → ℝ := fun p ↦ -(p.1 + φ p.2) ^ 2 / 2
    Integrable (fun p ↦ exp (f p)) ((volume : Measure ℝ).prod μZ) ∧
      (∫ p, exp (f p) ∂((volume : Measure ℝ).prod μZ) = √(2 * π)) ∧
      ((volume : Measure ℝ).prod μZ).tilted f =
        ((gaussianReal 0 1).prod μZ).map fun p ↦ (p.1 - φ p.2, p.2) := by
  classical
  intro f; set S_inv : ℝ × α → ℝ × α := fun p ↦ (p.1 - φ p.2, p.2)
  let g₀ : ℝ → ℝ := fun x ↦ exp (-(1 / 2 : ℝ) * x ^ 2)
  have hg₀_meas : Measurable g₀ := by fun_prop
  have hg₀_int : Integrable g₀ volume := integrable_exp_neg_mul_sq (by positivity)
  have hg₀_val : ∫ x, g₀ x = √(2 * π) := by rw [integral_gaussian (1 / 2 : ℝ)]; congr 1; ring
  have hf_eq (p : ℝ × α) : exp (f p) = g₀ (p.1 + φ p.2) := by change exp _ = exp _; congr 1; ring
  have hshift_int (z : α) : Integrable (fun u : ℝ ↦ exp (f (u, z))) volume := by
    simp_rw [hf_eq]; exact (integrable_map_measure hg₀_meas.aestronglyMeasurable
      (measurable_add_const (φ z)).aemeasurable).mp
      ((map_add_right_eq_self (volume : Measure ℝ) (φ z)).symm ▸ hg₀_int)
  have hshift_val (z : α) : ∫ u : ℝ, exp (f (u, z)) = √(2 * π) := by
    simp_rw [hf_eq]; rw [← integral_map (measurable_add_const (φ z)).aemeasurable
      hg₀_meas.aestronglyMeasurable, map_add_right_eq_self (volume : Measure ℝ) (φ z), hg₀_val]
  have hf_meas : Measurable fun p : ℝ × α ↦ exp (f p) := measurable_exp.comp
    ((((measurable_fst.add (hφ.comp measurable_snd)).pow_const 2).neg).div_const 2)
  have hf_int : Integrable (fun p ↦ exp (f p)) ((volume : Measure ℝ).prod μZ) :=
    (integrable_prod_iff' hf_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ hshift_int, by
      rw [show (fun z : α ↦ ∫ u : ℝ, ‖exp (f (u, z))‖) = fun _ ↦ √(2 * π) from
        funext fun z ↦ by simp_rw [norm_of_nonneg (exp_nonneg _), hshift_val z]]
      exact integrable_const _⟩
  have hZ_val : ∫ p, exp (f p) ∂((volume : Measure ℝ).prod μZ) = √(2 * π) := by
    rw [integral_prod_symm _ hf_int]; simp_rw [hshift_val]
    rw [integral_const, probReal_univ, one_smul]
  refine ⟨hf_int, hZ_val, Measure.ext fun E hE ↦ ?_⟩
  have hS_inv_meas : Measurable S_inv := (measurable_fst.sub (hφ.comp measurable_snd)).prodMk
    measurable_snd
  have hpdf_eq (p : ℝ × α) : ENNReal.ofReal (exp (f p) / √(2 * π)) =
      gaussianPDF 0 1 (p.1 + φ p.2) := by
    rw [gaussianPDF, gaussianPDFReal_def]; dsimp only
    rw [NNReal.coe_one, mul_one, sub_zero, mul_one, div_eq_inv_mul]
  have hind_meas : Measurable (E.indicator fun p : ℝ × α ↦ gaussianPDF 0 1 (p.1 + φ p.2)) :=
    Measurable.indicator
      ((measurable_gaussianPDF 0 1).comp (measurable_fst.add (hφ.comp measurable_snd))) hE
  rw [Measure.tilted, hZ_val, withDensity_apply _ hE, ← lintegral_indicator hE,
    show E.indicator (fun p : ℝ × α ↦ ENNReal.ofReal (exp (f p) / √(2 * π))) =
      E.indicator (fun p ↦ gaussianPDF 0 1 (p.1 + φ p.2)) from funext fun p ↦
      if hp : p ∈ E then by rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, hpdf_eq p]
      else by rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp],
    lintegral_prod_symm _ hind_meas.aemeasurable,
    Measure.map_apply hS_inv_meas hE, Measure.prod_apply_symm (hE.preimage hS_inv_meas)]
  refine lintegral_congr fun z ↦ ?_
  have hslice : MeasurableSet ((fun w : ℝ ↦ (w, z)) ⁻¹' (S_inv ⁻¹' E)) :=
    (hE.preimage hS_inv_meas).preimage (measurable_id.prodMk measurable_const)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hslice,
    ← lintegral_indicator hslice]
  conv_rhs => rw [← map_add_right_eq_self (volume : Measure ℝ) (φ z)]
  rw [lintegral_map (Measurable.indicator (measurable_gaussianPDF 0 1) hslice)
    (measurable_add_const (φ z))]
  exact lintegral_congr fun u ↦ by by_cases hu : (u, z) ∈ E <;> simp [S_inv, hu]
private lemma additive_channel_entropy_aux {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ} {Z : Ω → α} {φ : α → ℝ}
    (hU : AEMeasurable U P) (hZ : AEMeasurable Z P) (hUZ : IndepFun U Z P) (hφ : Measurable φ)
    (hU2 : MemLp U 2 P) (hW2 : MemLp (fun ω ↦ U ω + φ (Z ω)) 2 P)
    (hU_bot : diffEntropy (P.map U) ≠ ⊥) :
    diffEntropy (P.map fun ω ↦ U ω + φ (Z ω)) ≠ ⊥ ∧ (mutualInfoRV (fun ω ↦ U ω + φ (Z ω)) Z P :
      EReal) = diffEntropy (P.map fun ω ↦ U ω + φ (Z ω)) - diffEntropy (P.map U) := by
  set W : Ω → ℝ := fun ω ↦ U ω + φ (Z ω)
  have hW : AEMeasurable W P := hU.add (hφ.comp_aemeasurable hZ)
  set μU : Measure ℝ := P.map U; set μZ : Measure α := P.map Z
  set μW : Measure ℝ := P.map W; set ρ : Measure (ℝ × α) := P.map fun ω ↦ (W ω, Z ω)
  let _ : IsProbabilityMeasure μU := (Measure.isProbabilityMeasure_map_iff hU).mpr ‹_›
  let _ : IsProbabilityMeasure μZ := (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›
  let _ : IsProbabilityMeasure μW := (Measure.isProbabilityMeasure_map_iff hW).mpr ‹_›
  let _ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff (hW.prodMk hZ)).mpr ‹_›
  have hρ_fst : ρ.fst = μW := by
    rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (hW.prodMk hZ)]; rfl
  have hρ_snd : ρ.snd = μZ := by
    rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hW.prodMk hZ)]; rfl
  let S_eq : ℝ × α ≃ᵐ ℝ × α :=
    { toFun := fun p ↦ (p.1 + φ p.2, p.2), invFun := fun p ↦ (p.1 - φ p.2, p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      measurable_toFun := (measurable_fst.add (hφ.comp measurable_snd)).prodMk measurable_snd
      measurable_invFun := (measurable_fst.sub (hφ.comp measurable_snd)).prodMk measurable_snd }
  have hprod_law := (indepFun_iff_map_prod_eq_prod_map_map hU hZ).mp hUZ
  have hρ_eq : ρ = (μU.prod μZ).map S_eq := by
    rw [← hprod_law, AEMeasurable.map_map_of_aemeasurable S_eq.measurable.aemeasurable
      (hU.prodMk hZ)]; rfl
  set νZ : Measure (ℝ × α) := (gaussianReal 0 1).prod μZ
  have hkl_equiv : klDiv ρ νZ = klDiv (μU.prod μZ) (νZ.map S_eq.symm) := by
    have hmap_symm : (νZ.map S_eq.symm).map S_eq = νZ := by
      rw [Measure.map_map S_eq.measurable S_eq.symm.measurable, S_eq.self_comp_symm,
        Measure.map_id]
    rw [hρ_eq]; refine le_antisymm ?_ ?_
    · conv_lhs => rw [← hmap_symm]
      exact klDiv_map_le (μU.prod μZ) (νZ.map S_eq.symm) S_eq.measurable
    · have hle := klDiv_map_le ((μU.prod μZ).map S_eq) νZ S_eq.symm.measurable
      rwa [Measure.map_map S_eq.symm.measurable S_eq.measurable, S_eq.symm_comp_self,
        Measure.map_id] at hle
  set R : Measure (ℝ × α) := (volume : Measure ℝ).prod μZ
  have _ : NeZero R := ⟨fun h0 ↦ by
    have h := congrArg (· (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ)) h0
    simp [R, Measure.prod_prod, volume_Ioo] at h⟩
  set f : ℝ × α → ℝ := fun p ↦ -(p.1 + φ p.2) ^ 2 / 2
  obtain ⟨hf_exp, hZ_val, htilted⟩ := tilted_shear_gaussian_prod μZ hφ
  have hf_meas0 : Measurable f :=
    (((measurable_fst.add (hφ.comp measurable_snd)).pow_const 2).neg).div_const 2
  have hW_id2 : MemLp id 2 μW := (memLp_map_measure_iff aestronglyMeasurable_id hW).mpr hW2
  have hU_id2 : MemLp id 2 μU := (memLp_map_measure_iff aestronglyMeasurable_id hU).mpr hU2
  have hf_μ0 : Integrable f (μU.prod μZ) := hprod_law ▸
    (integrable_map_measure hf_meas0.aestronglyMeasurable (hU.prodMk hZ)).mpr
      ((((memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mp hW2).neg).div_const 2)
  have hf_int_eq : ∫ p, f p ∂(μU.prod μZ) = -(2⁻¹ * ∫ w, w ^ 2 ∂μW) := by
    rw [← hprod_law, integral_map (hU.prodMk hZ) hf_meas0.aestronglyMeasurable]
    change ∫ ω, -(W ω) ^ 2 / 2 ∂P = _
    rw [show (fun ω ↦ -(W ω) ^ 2 / 2) = fun ω ↦ -(2⁻¹ * (W ω) ^ 2) from funext fun _ ↦ by ring,
      integral_neg, integral_const_mul,
      ← integral_map hW (continuous_pow 2).measurable.aestronglyMeasurable]
  have hU_top := diffEntropy_ne_top_of_memLp_two hU_id2
  have hW_top := diffEntropy_ne_top_of_memLp_two hW_id2
  have hU_ac : μU ≪ volume := by
    by_contra hnac
    let _ := Measure.haveLebesgueDecomposition_of_sigmaFinite μU (volume : Measure ℝ)
    exact hU_bot (diffEntropy_def μU ▸ relDiffEntropy_of_not_absolutelyContinuous hnac)
  have hU_log := (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hU_ac).mpr
    ⟨fun htop ↦ hU_bot (by simp [diffEntropy_def, relDiffEntropy_def, htop]),
      fun hbot ↦ hU_top (by simp [diffEntropy_def, relDiffEntropy_def, hbot])⟩
  have hZ_log : Integrable (fun z ↦ (μZ.rnDeriv μZ z).toReal * log (μZ.rnDeriv μZ z).toReal) μZ :=
    (integrable_zero _ _ μZ).congr ((Measure.rnDeriv_self μZ).mono fun _ hz ↦ by simp [hz])
  have hboltz_prod : TauCeti.boltzmannEntropy R (μU.prod μZ) = -diffEntropy μU := by
    have hrel := relDiffEntropy_prod hU_ac Measure.AbsolutelyContinuous.rfl hU_log hZ_log
    rw [relDiffEntropy_self, add_zero, ← diffEntropy_def, relDiffEntropy_def] at hrel
    exact neg_eq_iff_eq_neg.mp hrel
  set C : ℝ := 2⁻¹ * ∫ w, w ^ 2 ∂μW + 2⁻¹ * log (2 * π)
  have hkl_joint_ereal : (klDiv ρ νZ : EReal) = -diffEntropy μU + C := by
    have hbridge :=
      TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := R) (μ := μU.prod μZ) hf_exp hf_μ0
    rw [show R.tilted f = νZ.map S_eq.symm from htilted,
      ← hkl_equiv, hboltz_prod, hf_int_eq, hZ_val, log_sqrt (by positivity),
      div_eq_inv_mul, probReal_univ, one_mul, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
      EReal.add_sub_cancel_right, sub_eq_add_neg, ← EReal.coe_neg, neg_neg,
      add_assoc, ← EReal.coe_add] at hbridge; exact hbridge
  have hkl_W_ereal : (klDiv μW (gaussianReal 0 1) : EReal) = -diffEntropy μW + C := by
    simpa [C] using klDiv_gaussianReal_eq_neg_diffEntropy_add hW_id2 0
      (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hkl_split : klDiv ρ νZ = mutualInfo ρ + klDiv μW (gaussianReal 0 1) := by
    simpa only [νZ, hρ_fst, hρ_snd] using klDiv_prod_snd_eq_mutualInfo_add ρ (gaussianReal 0 1)
  have hU_coe := (EReal.coe_toReal hU_top hU_bot).symm
  have hjoint_ne_top : klDiv ρ νZ ≠ ∞ := fun htop ↦ EReal.coe_ne_top _ (by
    rw [htop, EReal.coe_ennreal_top, hU_coe, ← EReal.coe_neg, ← EReal.coe_add] at hkl_joint_ereal
    exact hkl_joint_ereal.symm)
  have hmi_ne_top : mutualInfo ρ ≠ ∞ := fun htop ↦ hjoint_ne_top (by simp [hkl_split, htop])
  have hklW_ne_top : klDiv μW (gaussianReal 0 1) ≠ ∞ :=
    fun htop ↦ hjoint_ne_top (by simp [hkl_split, htop])
  have hW_bot : diffEntropy μW ≠ ⊥ := fun hbot ↦ hklW_ne_top (EReal.coe_ennreal_eq_top_iff.mp
    (by rwa [hbot, EReal.neg_bot, EReal.top_add_coe] at hkl_W_ereal))
  have hW_coe := (EReal.coe_toReal hW_top hW_bot).symm
  have hjoint_real : (klDiv ρ νZ).toReal = -(diffEntropy μU).toReal + C := by
    rwa [← EReal.coe_ennreal_toReal hjoint_ne_top, hU_coe, ← EReal.coe_neg,
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at hkl_joint_ereal
  have hW_real : (klDiv μW (gaussianReal 0 1)).toReal = -(diffEntropy μW).toReal + C := by
    rwa [← EReal.coe_ennreal_toReal hklW_ne_top, hW_coe, ← EReal.coe_neg,
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at hkl_W_ereal
  have hsplit_real := (congrArg ENNReal.toReal hkl_split).trans
    (ENNReal.toReal_add hmi_ne_top hklW_ne_top)
  refine ⟨hW_bot, ?_⟩
  rw [mutualInfoRV_def, ← EReal.coe_ennreal_toReal hmi_ne_top, hW_coe, hU_coe,
    ← EReal.coe_sub, EReal.coe_eq_coe_iff]; linarith
/-- **Additive-channel mutual information identity**: for independent `U : Ω → ℝ` and
`Z : Ω → α` on a probability space with measurable `φ : α → ℝ`, finite second moments of `U` and
`U + φ ∘ Z`, and `diffEntropy (P.map U) ≠ ⊥`, `mutualInfoRV (U + φ ∘ Z) Z P` equals
`diffEntropy (P.map (U + φ ∘ Z)) - diffEntropy (P.map U)`. -/
theorem mutualInfoRV_add_eq_sub_diffEntropy {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ} {Z : Ω → α} {φ : α → ℝ}
    (hU : AEMeasurable U P) (hZ : AEMeasurable Z P) (hUZ : IndepFun U Z P) (hφ : Measurable φ)
    (hU2 : MemLp U 2 P) (hW2 : MemLp (fun ω ↦ U ω + φ (Z ω)) 2 P)
    (hU_bot : diffEntropy (P.map U) ≠ ⊥) :
    (mutualInfoRV (fun ω ↦ U ω + φ (Z ω)) Z P : EReal) =
      diffEntropy (P.map fun ω ↦ U ω + φ (Z ω)) - diffEntropy (P.map U) :=
  (additive_channel_entropy_aux hU hZ hUZ hφ hU2 hW2 hU_bot).2
section SingleConnectionMI
variable {κ ι Ω : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
  {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
/-- Conditional-shift mutual-information identity for `hebbianWeight X i j` and `X l` when
`diffEntropy (P.map (hebbianWeightExcept X l i j)) ≠ ⊥`. -/
theorem mutualInfoRV_hebbianWeight_eq_sub_diffEntropy_of_ne_bot
    (hEns : IsLogNormalPatternEnsemble P X μ S) (l : κ) (i j : ι)
    (hbot : diffEntropy (P.map (hebbianWeightExcept X l i j)) ≠ ⊥) :
    (mutualInfoRV (hebbianWeight X i j) (X l) P : EReal) =
      diffEntropy (P.map (hebbianWeight X i j)) -
        diffEntropy (P.map (hebbianWeightExcept X l i j)) := by
  classical
  let _ := hEns.isProbabilityMeasure; let φ : EuclideanSpace ℝ ι → ℝ := fun x ↦ x i * x j
  have hdecomp : hebbianWeight X i j = fun ω ↦ hebbianWeightExcept X l i j ω + φ (X l ω) :=
    funext fun ω ↦ hebbianWeight_eq_except_add X l i j ω
  have hmEx : MemLp (hebbianWeightExcept X l i j) 2 P :=
    hebbianWeightExcept_def X l i j ▸ (sum_mul_coord_moments hEns (Finset.univ.erase l) i j).1
  have hmW : MemLp (hebbianWeight X i j) 2 P := (sum_mul_coord_moments hEns Finset.univ i j).1
  rw [hdecomp]; exact mutualInfoRV_add_eq_sub_diffEntropy (φ := φ) hmEx.aemeasurable
    (hEns.aemeasurable l) (indepFun_hebbianWeightExcept_pattern hEns l i j) (by fun_prop)
    hmEx (hdecomp ▸ hmW) hbot
/-- Whenever at least one pattern `k ≠ l` has `0 < pairLogVar (S k) i j`,
`diffEntropy (P.map (hebbianWeightExcept X l i j)) ≠ ⊥`. -/
theorem diffEntropy_hebbianWeightExcept_ne_bot (hEns : IsLogNormalPatternEnsemble P X μ S)
    {l : κ} {i j : ι} (hvar : ∃ k ≠ l, 0 < pairLogVar (S k) i j) :
    diffEntropy (P.map (hebbianWeightExcept X l i j)) ≠ ⊥ := by
  classical
  let _ := hEns.isProbabilityMeasure; obtain ⟨k₀, hk₀_ne, hk₀_pos⟩ := hvar
  let s₀ : Finset κ := (Finset.univ.erase l).erase k₀
  let U₀ : Ω → ℝ := fun ω ↦ X k₀ ω i * X k₀ ω j
  let Z₀ : Ω → ℝ := fun ω ↦ ∑ k ∈ s₀, X k ω i * X k ω j
  have hsplit : hebbianWeightExcept X l i j = fun ω ↦ U₀ ω + Z₀ ω := funext fun ω ↦
    (hebbianWeightExcept_apply X l i j ω).trans ((Finset.add_sum_erase (Finset.univ.erase l)
      (fun k ↦ X k ω i * X k ω j) (Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_univ k₀⟩)).symm)
  have hU₀_law := hasLaw_mul_coord (hEns.posSemidef k₀) (hEns.hasLaw k₀) i j
  have hU₀_bot : diffEntropy (P.map U₀) ≠ ⊥ := by
    rw [hU₀_law.map_eq, diffEntropy_logNormalMeasure _ (toNNReal_pos.mpr hk₀_pos).ne']
    exact EReal.coe_ne_bot _
  have hUZ₀ : IndepFun U₀ Z₀ P := by
    have h := ((iIndepFun_mul_coord hEns i j).indepFun_finsetSum_of_notMem₀
      (fun k ↦ (memLp_two_mul_coord (hEns.posSemidef k) (hEns.hasLaw k) i j).aemeasurable)
      (Finset.notMem_erase k₀ (Finset.univ.erase l))).symm
    rwa [show (∑ k ∈ s₀, fun ω ↦ X k ω i * X k ω j) = Z₀ by funext ω; simp [Z₀]] at h
  have hU₀_2 := memLp_two_mul_coord (hEns.posSemidef k₀) (hEns.hasLaw k₀) i j
  have hZ₀_2 := (sum_mul_coord_moments hEns s₀ i j).1
  rw [hsplit]; exact (additive_channel_entropy_aux hU₀_2.aemeasurable hZ₀_2.aemeasurable hUZ₀
    measurable_id hU₀_2 (hU₀_2.add hZ₀_2) hU₀_bot).1
/-- Conditional-shift mutual-information identity `MI(w_{ij}; x^l) = h(w_{ij}) - h(w_{ij/l})`
under `IsLogNormalPatternEnsemble` when `∃ k ≠ l, 0 < pairLogVar (S k) i j`. -/
theorem mutualInfoRV_hebbianWeight_eq_sub_diffEntropy (hEns : IsLogNormalPatternEnsemble P X μ S)
    {l : κ} {i j : ι} (hvar : ∃ k ≠ l, 0 < pairLogVar (S k) i j) :
    (mutualInfoRV (hebbianWeight X i j) (X l) P : EReal) =
      diffEntropy (P.map (hebbianWeight X i j)) -
        diffEntropy (P.map (hebbianWeightExcept X l i j)) :=
  mutualInfoRV_hebbianWeight_eq_sub_diffEntropy_of_ne_bot hEns l i j
    (diffEntropy_hebbianWeightExcept_ne_bot hEns hvar)
/-- Strict positivity of both `fwLogVar μ S i j` and `fwLogVarExcept μ S l i j` when at least one
pattern `k ≠ l` has positive-definite logarithmic covariance `(S k).PosDef`. -/
theorem IsLogNormalPatternEnsemble.fwLogVar_and_except_pos_of_exists_posDef
    (hEns : IsLogNormalPatternEnsemble P X μ S) {l : κ} (hpd : ∃ k ≠ l, (S k).PosDef) (i j : ι) :
    0 < fwLogVar μ S i j ∧ 0 < fwLogVarExcept μ S l i j := by
  have _ : Nonempty κ := ⟨l⟩; obtain ⟨k, hkl, hk⟩ := hpd
  have hp := pairLogVar_pos_of_posDef hk i j
  exact ⟨(fwLogVar_pos_iff μ hEns.posSemidef i j).mpr ⟨k, hp⟩,
    (fwLogVarExcept_pos_iff μ hEns.posSemidef l i j).mpr ⟨k, hkl, hp⟩⟩
end SingleConnectionMI
/-- Sufficiency of a single non-excluded pattern `k ≠ l` with `0 < pairLogVar (S k) i j` for
strict positivity of both `fwLogVar μ S i j` and `fwLogVarExcept μ S l i j`. -/
theorem fwLogVar_and_except_pos_of_exists_pairLogVar_pos {κ ι : Type*} [Fintype κ]
    (μ : κ → EuclideanSpace ℝ ι) {S : κ → Matrix ι ι ℝ} (hS : ∀ k, (S k).PosSemidef) {l : κ}
    {i j : ι} (hvar : ∃ k ≠ l, 0 < pairLogVar (S k) i j) :
    0 < fwLogVar μ S i j ∧ 0 < fwLogVarExcept μ S l i j := by
  have _ : Nonempty κ := ⟨l⟩; obtain ⟨k, hkl, hk⟩ := hvar
  exact ⟨(fwLogVar_pos_iff μ hS i j).mpr ⟨k, hk⟩,
    (fwLogVarExcept_pos_iff μ hS l i j).mpr ⟨k, hkl, hk⟩⟩
/-- Closed-form evaluation of the Fenton–Wilkinson log-normal differential-entropy difference to
`fwMutualInfoSingle μ S l i j`. -/
theorem prop_1_2_fwMutualInfoSingle {κ ι : Type*} [Fintype κ] (μ : κ → EuclideanSpace ℝ ι)
    (S : κ → Matrix ι ι ℝ) (l : κ) (i j : ι) (hv : 0 < fwLogVar μ S i j)
    (hvEx : 0 < fwLogVarExcept μ S l i j) :
    diffEntropy (logNormalMeasure (fwLogMean μ S i j) (fwLogVar μ S i j).toNNReal) -
      diffEntropy
        (logNormalMeasure (fwLogMeanExcept μ S l i j) (fwLogVarExcept μ S l i j).toNNReal) =
      ((fwMutualInfoSingle μ S l i j : ℝ) : EReal) := by
  rw [diffEntropy_logNormalMeasure _ (toNNReal_pos.mpr hv).ne',
    diffEntropy_logNormalMeasure _ (toNNReal_pos.mpr hvEx).ne', ← EReal.coe_sub]; congr 1
  have hc : 2 * π * exp 1 ≠ 0 := by positivity
  rw [coe_toNNReal _ hv.le, coe_toNNReal _ hvEx.le, log_mul hc hv.ne', log_mul hc hvEx.ne',
    fwMutualInfoSingle_def, fwLogStd_def, fwLogStdExcept_def, log_sqrt hv.le, log_sqrt hvEx.le]
  ring
end Papers.arxiv_2411_17692
