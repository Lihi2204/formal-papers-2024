module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Spodarev, "A Fubini-type limit
   theorem for the integrated hyperuniform infinitely divisible moving averages",
   arXiv:2407.06806, https://arxiv.org/abs/2407.06806. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.CharFunApproximation
public import Papers.arxiv_2407_06806.ExamplesKernels
public import Papers.arxiv_2407_06806.SecondOrder

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# One-Dimensional Fubini-Type Limit Theorem and Applications

Formalization of `\label{thm:LTMA}` (`main.tex` L218–222) and Section 3 Parts (2), (4) for
`arXiv:2407.06806`: arbitrary-process FDD transfer (`identDistrib_samplePathIntegralReal_of_fdd`),
canonical Poisson-integral Fubini (`samplePathIntegralReal_idMovingAverageRealJoint_ae_eq`),
weak convergence (`tendstoInDistribution_samplePathIntegralReal`), and applications to the
Dickman subordinator and reflection symmetry at `l = 0`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open TauCeti.W1p (wholeLineEval continuous_wholeLineEval integrable_wholeLineEval
  tendsto_wholeLineEval_atTop integral_gradient_eq_zero wholeLineEval_sub_eq_integral_gradient
  integrable_gradient_w11)
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2407_06806

/-! ### 1. Limit probability measure and FDD transfer for sample-path integrals -/

/-- `twoEndpointLimitMeasure ν` is a probability measure whenever `ν` is `σ`-finite. -/
instance instIsProbabilityMeasureTwoEndpointLimitMeasure (ν : Measure ℝ) [SigmaFinite ν] :
    IsProbabilityMeasure (twoEndpointLimitMeasure ν) := by
  rw [twoEndpointLimitMeasure_def]; infer_instance

section FddTransfer

private lemma abs_indicator_one_le (s : Set ℝ) (t : ℝ) : |s.indicator (1 : ℝ → ℝ) t| ≤ 1 := by
  by_cases h : t ∈ s <;> simp [h]

private def cexpLin {m : ℕ} (z v : Fin m → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j, (z j : ℂ) * (v j : ℂ))

private lemma measurable_cexpLin {α : Type*} [MeasurableSpace α] {m : ℕ} (z : Fin m → ℝ)
    {v : α → Fin m → ℝ} (hv : ∀ j, Measurable fun a ↦ v a j) :
    Measurable fun a ↦ cexpLin z (v a) :=
  ((Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (hv j).complex_ofReal).const_mul Complex.I).cexp

private lemma norm_cexpLin_eq_one {m : ℕ} (z v : Fin m → ℝ) : ‖cexpLin z v‖ = 1 := by
  rw [cexpLin, show Complex.I * ∑ j, (z j : ℂ) * (v j : ℂ) =
    ((∑ j, z j * v j : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexpLin_sub_le {m : ℕ} (z u v : Fin m → ℝ) :
    ‖cexpLin z u - cexpLin z v‖ ≤ ∑ j, |z j| * |u j - v j| := by
  rw [show cexpLin z u - cexpLin z v = cexpLin z v * (Complex.exp (Complex.I * (1 : ℂ) *
      ((∑ j, z j * (u j - v j) : ℝ) : ℂ)) - 1) by
    simp only [cexpLin, mul_sub, mul_one (Complex.exp _), ← Complex.exp_add]
    congr 2; push_cast; simp only [mul_sub, Finset.sum_sub_distrib]; ring,
    norm_mul, norm_cexpLin_eq_one, one_mul]
  refine (norm_exp_I_mul_sub_one_le_mul 1 _).trans ?_; rw [abs_one, one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ (abs_mul _ _).le)

private lemma charFun_map_equiv_symm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} {X : Ω → Fin m → ℝ} (hX : AEMeasurable X μ) (ξ : EuclideanSpace ℝ (Fin m)) :
    charFun (μ.map fun ω ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (X ω)) ξ =
      ∫ ω, cexpLin (fun j ↦ ξ j) (X ω) ∂μ := by
  rw [charFun_apply, show (fun ω ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (X ω)) =
      (EuclideanSpace.equiv (Fin m) ℝ).symm ∘ X from rfl, integral_map ((EuclideanSpace.equiv
      (Fin m) ℝ).symm.continuous.measurable.comp_aemeasurable hX)
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin m) ↦
      Complex.exp (⟪v, ξ⟫ * Complex.I)).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [Function.comp_apply, cexpLin]; congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show ((EuclideanSpace.equiv (Fin m) ℝ).symm (X ω)).ofLp j = X ω j from rfl]
      push_cast; ring)

private lemma cexpLin_sub {m : ℕ} (z u v : Fin m → ℝ) :
    cexpLin z (fun j ↦ u j - v j) = cexpLin z u * cexpLin (fun j ↦ -z j) v := by
  rw [cexpLin, cexpLin, cexpLin, ← Complex.exp_add]; congr 1
  push_cast; simp only [mul_sub, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring

private lemma measurable_samplePathIntegralReal {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    (hX : Measurable (Function.uncurry X)) (T l : ℝ) :
    Measurable (samplePathIntegralReal X T l) := by
  rcases le_total 0 T with hT | hT
  · rw [show samplePathIntegralReal X T l = fun ω ↦ ∫ t, Function.uncurry X (t, ω)
        ∂(volume.restrict (Set.Ioc l (T + l))) from funext fun ω ↦ by
      rw [samplePathIntegralReal_apply, intervalIntegral.integral_of_le (by linarith)]; rfl]
    exact (StronglyMeasurable.integral_prod_left' hX.stronglyMeasurable).measurable
  · rw [show samplePathIntegralReal X T l = fun ω ↦ -∫ t, Function.uncurry X (t, ω)
        ∂(volume.restrict (Set.Ioc (T + l) l)) from funext fun ω ↦ by
      rw [samplePathIntegralReal_apply, intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le (by linarith)]; rfl]
    exact (StronglyMeasurable.integral_prod_left' hX.stronglyMeasurable).measurable.neg

private def clamp (M x : ℝ) : ℝ := max (-M) (min M x)
private lemma continuous_clamp (M : ℝ) : Continuous (clamp M) :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma abs_clamp_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clamp M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_clamp_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |x - clamp M x| ≤ |x| := by
  rw [clamp]; rcases le_total x (-M) with h1 | h1
  · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1, abs_of_nonpos (by linarith),
      abs_of_nonpos (h1.trans (by linarith))]; linarith
  · rcases le_total x M with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact abs_nonneg x
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (hM.trans h2)]; linarith

private lemma tendsto_sub_clamp_atTop (x : ℝ) :
    Tendsto (fun n : ℕ ↦ |x - clamp n x|) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|; refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hbd := abs_le.mp (hN.trans (Nat.cast_le.mpr hn))
  simp [clamp, min_eq_right hbd.2, max_eq_right hbd.1]

private def Tuple : ℕ → Type | 0 => PUnit | k + 1 => ℝ × Tuple k

@[instance_reducible]
private def measurableSpaceTuple : (k : ℕ) → MeasurableSpace (Tuple k)
  | 0 => PUnit.instMeasurableSpace
  | k + 1 => @Prod.instMeasurableSpace ℝ (Tuple k) inferInstance (measurableSpaceTuple k)
attribute [local instance] measurableSpaceTuple

private def powMeas (μ : Measure ℝ) : (k : ℕ) → Measure (Tuple k)
  | 0 => Measure.dirac PUnit.unit | k + 1 => μ.prod (powMeas μ k)

private lemma isFiniteMeasure_powMeas (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ k : ℕ, IsFiniteMeasure (powMeas μ k)
  | 0 => inferInstanceAs (IsFiniteMeasure (@Measure.dirac PUnit PUnit.instMeasurableSpace _))
  | k + 1 => by have := isFiniteMeasure_powMeas μ k; dsimp only [powMeas, Tuple]; infer_instance

private def evalTuple : (k : ℕ) → Tuple k → Fin k → ℝ
  | 0, _ => Fin.elim0 | _ + 1, q => Fin.cons q.1 (evalTuple _ q.2)

private lemma measurable_evalTuple :
    ∀ (k : ℕ) (i : Fin k), Measurable (fun p : Tuple k ↦ evalTuple k p i)
  | 0, i => Fin.elim0 i
  | k + 1, i => by
    change @Measurable (ℝ × Tuple k) ℝ (@Prod.instMeasurableSpace ℝ (Tuple k) _
      (measurableSpaceTuple k)) _ (fun p : ℝ × Tuple k ↦ evalTuple (k + 1) p i)
    induction i using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_evalTuple k j).comp measurable_snd

private lemma integral_pow_eq_integral_powMeas (μ : Measure ℝ) [IsFiniteMeasure μ] (w F : ℝ → ℝ) :
    ∀ k : ℕ, (∫ t, w t * F t ∂μ) ^ k = ∫ p : Tuple k,
      (∏ i : Fin k, w (evalTuple k p i)) * (∏ i : Fin k, F (evalTuple k p i)) ∂(powMeas μ k)
  | 0 => by simp [powMeas, Tuple]
  | k + 1 => by
    have : SFinite (powMeas μ k) := let _ := isFiniteMeasure_powMeas μ k; inferInstance
    rw [pow_succ', integral_pow_eq_integral_powMeas μ w F k, powMeas]; dsimp only [Tuple]
    exact (integral_prod_mul (μ := μ) (ν := powMeas μ k) (fun t ↦ w t * F t) (fun p ↦
      (∏ i : Fin k, w (evalTuple k p i)) * (∏ i : Fin k, F (evalTuple k p i)))).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun ⟨t, p⟩ ↦ by
        simp only [evalTuple, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ring))

private lemma identDistrib_eval_of_fdd {ν : Measure ℝ} [SigmaFinite ν] {f : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX_fdd : ∀ (k : ℕ) (t : Fin k → ℝ), IdentDistrib (fun ω i ↦ X (t i) ω)
      (fun θ i ↦ idMovingAverageReal ν f (t i) θ) P (levyControlMeasureReal ν).poissonLaw)
    (t : ℝ) : IdentDistrib (X t) (idMovingAverageReal ν f t) P
      (levyControlMeasureReal ν).poissonLaw := by
  simpa only [Function.comp_def] using
    (hX_fdd 1 (fun _ ↦ t)).comp (continuous_apply (0 : Fin 1)).measurable

private lemma identDistrib_shift_of_fdd {ν : Measure ℝ} [SigmaFinite ν] {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf1 : Integrable f volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    (hX_fdd : ∀ (k : ℕ) (t : Fin k → ℝ), IdentDistrib (fun ω i ↦ X (t i) ω)
      (fun θ i ↦ idMovingAverageReal ν f (t i) θ) P (levyControlMeasureReal ν).poissonLaw)
    (t : ℝ) : IdentDistrib (X t) (X 0) P P :=
  (identDistrib_eval_of_fdd hX_fdd t).trans ((by
    simpa only [Function.comp_def, zero_add] using (identDistrib_idMovingAverageReal (ν := ν)
      (f := f) (fun _ : Fin 1 ↦ 0) t fun _ ↦ (integrable_abs_implies_rajputRosinskiReal
        hf_meas hf1 hν1).2.2.2 0).comp (continuous_apply (0 : Fin 1)).measurable : IdentDistrib
      (idMovingAverageReal ν f t) (idMovingAverageReal ν f 0)
      (levyControlMeasureReal ν).poissonLaw _).trans (identDistrib_eval_of_fdd hX_fdd 0).symm)

private lemma isFiniteMeasure_restrict_iUnion_Ioc {m : ℕ} (T : ℝ) (l : Fin m → ℝ) :
    IsFiniteMeasure (volume.restrict (⋃ j : Fin m, Set.Ioc (l j) (T + l j))) := by
  refine isFiniteMeasure_restrict.mpr (ne_of_lt ?_)
  rw [show (⋃ j : Fin m, Set.Ioc (l j) (T + l j)) =
      ⋃ j ∈ (Finset.univ : Finset (Fin m)), Set.Ioc (l j) (T + l j) by simp]
  exact measure_biUnion_lt_top Finset.univ.finite_toSet fun j _ ↦ by simp

private lemma sum_mul_samplePathIntegralReal_eq {Ω : Type*} [MeasurableSpace Ω] {Z : ℝ → Ω → ℝ}
    {m : ℕ} (T : ℝ) (hT : 0 < T) (l z : Fin m → ℝ) {M : ℝ}
    (hZ_meas : Measurable (Function.uncurry Z)) (hZ_bd : ∀ t ω, |Z t ω| ≤ M) (ω : Ω) :
    (∑ j : Fin m, z j * samplePathIntegralReal Z T (l j) ω) =
      ∫ t, (∑ j : Fin m, z j * (Set.Ioc (l j) (T + l j)).indicator 1 t) * Z t ω
        ∂(volume.restrict (⋃ j : Fin m, Set.Ioc (l j) (T + l j))) := by
  let μK := volume.restrict (⋃ j : Fin m, Set.Ioc (l j) (T + l j))
  have : IsFiniteMeasure μK := isFiniteMeasure_restrict_iUnion_Ioc T l
  have hterm (j : Fin m) : Integrable (fun t : ℝ ↦
      z j * (Set.Ioc (l j) (T + l j)).indicator 1 t * Z t ω) μK :=
    Integrable.of_bound ((measurable_const.mul (measurable_const.indicator
      measurableSet_Ioc)).mul (hZ_meas.comp measurable_prodMk_right)).aestronglyMeasurable
      (|z j| * M) (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (abs_indicator_one_le _ _))
          (hZ_bd t ω) (abs_nonneg _) (abs_nonneg _))
  simp_rw [Finset.sum_mul]; rw [integral_finsetSum _ fun j _ ↦ hterm j]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [samplePathIntegralReal_apply, intervalIntegral.integral_of_le (by linarith),
      show (fun t : ℝ ↦ z j * (Set.Ioc (l j) (T + l j)).indicator 1 t * Z t ω) =
        (Set.Ioc (l j) (T + l j)).indicator (fun t ↦ z j * Z t ω) from funext fun t ↦ by
        simp only [Set.indicator_apply, Pi.one_apply]; split_ifs <;> ring,
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.subset_iUnion (fun i : Fin m ↦ Set.Ioc (l i) (T + l i)) j),
      integral_const_mul]

private lemma integral_cexp_eq_tsum_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ} (hZ : Measurable (Function.uncurry Z))
    {m : ℕ} (T : ℝ) (hT : 0 < T) (l z : Fin m → ℝ) {M : ℝ} (hZ_bd : ∀ t ω, |Z t ω| ≤ M) :
    (∫ ω, cexpLin z (fun j ↦ samplePathIntegralReal Z T (l j) ω) ∂P) =
      ∑' k : ℕ, (Complex.I ^ k / (k.factorial : ℂ)) * ((∫ p : Tuple k,
        (∏ i : Fin k, ∑ j : Fin m, z j * (Set.Ioc (l j) (T + l j)).indicator 1 (evalTuple k p i))
        * (∫ ω, ∏ i : Fin k, Z (evalTuple k p i) ω ∂P)
        ∂(powMeas (volume.restrict (⋃ j : Fin m, Set.Ioc (l j) (T + l j))) k) : ℝ) : ℂ) := by
  let μK : Measure ℝ := volume.restrict (⋃ j : Fin m, Set.Ioc (l j) (T + l j))
  have : IsFiniteMeasure μK := isFiniteMeasure_restrict_iUnion_Ioc T l
  let w : ℝ → ℝ := fun t ↦ ∑ j : Fin m, z j * (Set.Ioc (l j) (T + l j)).indicator 1 t
  have hw_meas : Measurable w := Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  have hw_bd (t : ℝ) : |w t| ≤ ∑ j : Fin m, |z j| := (Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_indicator_one_le _ _)
  let B : ℝ := (∑ j : Fin m, |z j|) * (T * M)
  let U : Ω → ℝ := fun ω ↦ ∑ j : Fin m, z j * samplePathIntegralReal Z T (l j) ω
  have hU_meas : Measurable U := Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_samplePathIntegralReal hZ T (l j))
  have hU_bd (ω : Ω) : |U ω| ≤ B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; dsimp only [B]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_
      (abs_nonneg _)
    rw [samplePathIntegralReal_apply, intervalIntegral.integral_of_le (by linarith),
      ← Real.norm_eq_abs]
    exact (norm_setIntegral_le_of_norm_le_const (C := M) (by simp) fun t _ ↦ by
      simpa using hZ_bd t ω).trans_eq (by simp [measureReal_def, hT.le, mul_comm])
  let F : ℕ → Ω → ℂ := fun k ω ↦ (Complex.I * (U ω : ℂ)) ^ k / (k.factorial : ℂ)
  have hF_bd (k : ℕ) (ω : Ω) : ‖F k ω‖ ≤ B ^ k / (k.factorial : ℝ) := by
    dsimp only [F]; rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hU_bd ω) k) (by positivity)
  have hF_int (k : ℕ) : Integrable (F k) P := Integrable.of_bound
    (((measurable_const.mul hU_meas.complex_ofReal).pow_const k).div_const _).aestronglyMeasurable
    _ (Filter.Eventually.of_forall (hF_bd k))
  have h_summ : Summable fun k : ℕ ↦ ∫ ω, ‖F k ω‖ ∂P := .of_nonneg_of_le
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
      (Filter.Eventually.of_forall (hF_bd k))).trans_eq (by simp))
    (Real.summable_pow_div_factorial B)
  rw [show (fun ω ↦ cexpLin z fun j ↦ samplePathIntegralReal Z T (l j) ω) =
      fun ω ↦ ∑' k, F k ω from funext fun ω ↦ by
    rw [cexpLin, show (∑ j : Fin m, (z j : ℂ) * (samplePathIntegralReal Z T (l j) ω : ℂ)) =
        (U ω : ℂ) by dsimp only [U]; push_cast; rfl, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (Complex.I * (U ω : ℂ))).tsum_eq.symm,
    ← integral_tsum_of_summable_integral_norm hF_int h_summ]
  refine tsum_congr fun k ↦ ?_; dsimp only [F]
  simp_rw [mul_pow, div_mul_eq_mul_div, ← Complex.ofReal_pow, integral_div, integral_const_mul,
    integral_complex_ofReal]
  refine congrArg (fun x : ℝ ↦ Complex.I ^ k * (x : ℂ) / (k.factorial : ℂ)) ?_
  have : IsFiniteMeasure (powMeas μK k) := isFiniteMeasure_powMeas μK k
  simp_rw [show ∀ ω, U ω ^ k = ∫ p : Tuple k, (∏ i, w (evalTuple k p i)) *
      (∏ i, Z (evalTuple k p i) ω) ∂(powMeas μK k) from fun ω ↦ by
    dsimp only [U]; rw [sum_mul_samplePathIntegralReal_eq T hT l z hZ hZ_bd ω,
      integral_pow_eq_integral_powMeas μK w (fun t ↦ Z t ω) k]]
  refine (integral_integral_swap (Integrable.of_bound (((Finset.measurable_prod _ fun i _ ↦
    hw_meas.comp ((measurable_evalTuple k i).comp measurable_snd)).mul
      (Finset.measurable_prod _ fun i _ ↦ hZ.comp (((measurable_evalTuple k i).comp
        measurable_snd).prodMk measurable_fst))).aestronglyMeasurable) ((∑ j, |z j|) ^ k * M ^ k)
    (Filter.Eventually.of_forall fun ⟨ω, p⟩ ↦ by
      rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul]; simp_rw [Finset.abs_prod]
      exact mul_le_mul ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        fun _ _ ↦ hw_bd _).trans_eq (by simp)) ((Finset.prod_le_prod₀
        (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ hZ_bd _ _).trans_eq (by simp))
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)))).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ integral_const_mul _ _))

private lemma tendsto_integral_cexp_samplePathIntegral_clamp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ → Ω → ℝ} (hZ_meas : Measurable (Function.uncurry Z))
    (hZ_stat : ∀ t : ℝ, IdentDistrib (Z t) (Z 0) P P) (hZ0_int : Integrable (Z 0) P)
    {m : ℕ} (T : ℝ) (hT : 0 < T) (l z : Fin m → ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, cexpLin z
        (fun j ↦ samplePathIntegralReal (fun t ω' ↦ clamp n (Z t ω')) T (l j) ω) ∂P)
      atTop (𝓝 (∫ ω, cexpLin z (fun j ↦ samplePathIntegralReal Z T (l j) ω) ∂P)) := by
  let err : ℕ → Ω → ℝ := fun n ω ↦ |Z 0 ω - clamp n (Z 0 ω)|
  have herr : Tendsto (fun n : ℕ ↦ ∫ ω, err n ω ∂P) atTop (𝓝 0) := by
    rw [← MeasureTheory.integral_zero (α := Ω) (G := ℝ) (μ := P)]
    exact tendsto_integral_of_dominated_convergence (fun ω ↦ |Z 0 ω|) (fun n ↦
      ((continuous_abs.comp (continuous_id.sub (continuous_clamp n))).measurable.comp
        (hZ_meas.comp measurable_prodMk_left)).aestronglyMeasurable) hZ0_int.norm (fun n ↦
      Filter.Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (abs_nonneg _)).trans_le
        (abs_sub_clamp_le (Nat.cast_nonneg n) _))
      (Filter.Eventually.of_forall fun ω ↦ tendsto_sub_clamp_atTop (Z 0 ω))
  refine tendsto_of_norm_sub_le (b := fun n ↦ (∑ j : Fin m, |z j| * T) * ∫ ω, err n ω ∂P)
    (by simpa only [mul_zero] using herr.const_mul _) fun n ↦ ?_
  have hZ_c : Measurable (Function.uncurry fun t ω ↦ clamp n (Z t ω)) :=
    (continuous_clamp n).measurable.comp hZ_meas
  let diffZ : ℝ → Ω → ℝ := fun t ω ↦ clamp n (Z t ω) - Z t ω
  have hdm : Measurable (Function.uncurry diffZ) := hZ_c.sub hZ_meas
  have hds (t : ℝ) : IdentDistrib (diffZ t) (diffZ 0) P P :=
    (hZ_stat t).comp ((continuous_clamp n).sub continuous_id).measurable
  have hd0 : Integrable (diffZ 0) P := hZ0_int.norm.mono'
    (hdm.comp measurable_prodMk_left).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
      exact abs_sub_clamp_le (Nat.cast_nonneg n) (Z 0 ω))
  have hint_j (j : Fin m) : Integrable (fun ω ↦ |z j| * |samplePathIntegralReal diffZ T (l j) ω|)
      P := (integrable_samplePathIntegralReal hdm hds hd0 hT (l j)).norm.const_mul _
  have hae_sub (j : Fin m) : ∀ᵐ ω ∂P, samplePathIntegralReal (fun t ω' ↦ clamp n (Z t ω')) T
      (l j) ω - samplePathIntegralReal Z T (l j) ω = samplePathIntegralReal diffZ T (l j) ω := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (l j) (T + l j))) := ⟨by simp⟩
    have hprod_Z : Integrable (Function.uncurry Z)
        ((volume.restrict (Set.Ioc (l j) (T + l j))).prod P) :=
      (integrable_prod_iff hZ_meas.aestronglyMeasurable).mpr
        ⟨Filter.Eventually.of_forall fun t ↦ (hZ_stat t).integrable_iff.mpr hZ0_int, by
          simp_rw [Function.uncurry_apply_pair, fun t ↦ (hZ_stat t).norm.integral_eq]
          exact integrable_const _⟩
    filter_upwards [hprod_Z.prod_left_ae] with ω hω
    have hc_int : Integrable (fun t ↦ clamp n (Z t ω))
        (volume.restrict (Set.Ioc (l j) (T + l j))) :=
      Integrable.of_bound (hZ_c.comp measurable_prodMk_right).aestronglyMeasurable n
        (Filter.Eventually.of_forall fun t ↦ (Real.norm_eq_abs _).trans_le
          (abs_clamp_le (Nat.cast_nonneg n) _))
    simp only [samplePathIntegralReal_apply,
      intervalIntegral.integral_of_le (by linarith : l j ≤ T + l j)]
    exact (integral_sub hc_int hω).symm
  have hcint {Z' : ℝ → Ω → ℝ} (hZ' : Measurable (Function.uncurry Z')) :
      Integrable (fun ω ↦ cexpLin z (fun j ↦ samplePathIntegralReal Z' T (l j) ω)) P :=
    Integrable.of_bound (measurable_cexpLin z fun j ↦
      measurable_samplePathIntegralReal hZ' T (l j)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ ↦ (norm_cexpLin_eq_one z _).le)
  rw [← integral_sub (hcint hZ_c) (hcint hZ_meas)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j) ?_).trans ?_)
  · filter_upwards [ae_all_iff.mpr hae_sub] with ω hω
    exact (norm_cexpLin_sub_le z _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by rw [hω j])
  · rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j, Finset.sum_mul]
    simp_rw [integral_const_mul]
    refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (integral_abs_samplePathIntegralReal_le hdm hds hd0 hT (l j)) (abs_nonneg _)).trans_eq ?_
    dsimp only [err, diffZ]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_assoc, integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ abs_sub_comm _ _)]

/-- **Arbitrary-`X` FDD transfer for 1D sample-path integrals**: any jointly measurable process
`X` whose finite-dimensional distributions match `idMovingAverageReal ν f` has the same
finite-dimensional sample-path integral distributions as `idMovingAverageRealJoint ν f`. -/
theorem identDistrib_samplePathIntegralReal_of_fdd
    {ν : Measure ℝ} [SigmaFinite ν] {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf1 : Integrable f volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hX_meas : Measurable (Function.uncurry X))
    (hX_fdd : ∀ (k : ℕ) (t : Fin k → ℝ), IdentDistrib (fun ω i ↦ X (t i) ω)
      (fun θ i ↦ idMovingAverageReal ν f (t i) θ) P (levyControlMeasureReal ν).poissonLaw)
    {m : ℕ} {T : ℝ} (hT : 0 < T) (l : Fin m → ℝ) :
    IdentDistrib (fun ω i ↦ samplePathIntegralReal X T (l i) ω)
      (fun θ i ↦ samplePathIntegralReal (idMovingAverageRealJoint ν f) T (l i) θ)
      P (levyControlMeasureReal ν).poissonLaw := by
  let Pν := (levyControlMeasureReal ν).poissonLaw; let Y := idMovingAverageRealJoint ν f
  have hY_meas : Measurable (Function.uncurry Y) := measurable_idMovingAverageRealJoint hf_meas
  have hX0_int : Integrable (X 0) P := (identDistrib_eval_of_fdd hX_fdd 0).integrable_iff.mpr
    (integrable_idMovingAverageReal hf_meas hf1 hν1 0)
  have hY_fdd (k : ℕ) (t : Fin k → ℝ) : IdentDistrib (fun θ i ↦ Y (t i) θ)
      (fun θ i ↦ idMovingAverageReal ν f (t i) θ) Pν Pν :=
    IdentDistrib.of_ae_eq (measurable_pi_iff.mpr fun _ ↦
      hY_meas.comp measurable_prodMk_left).aemeasurable ((ae_all_iff.mpr fun i ↦
        idMovingAverageRealJoint_ae_eq hf_meas hf1 hν1 (t i)).mono fun _ hθ ↦ funext hθ)
  have hY0_int : Integrable (Y 0) Pν := integrable_idMovingAverageRealJoint hf_meas hf1 hν1 0
  have hSX_meas : Measurable fun ω (i : Fin m) ↦ samplePathIntegralReal X T (l i) ω :=
    measurable_pi_iff.mpr fun i ↦ measurable_samplePathIntegralReal hX_meas T (l i)
  have hSY_meas : Measurable fun θ (i : Fin m) ↦ samplePathIntegralReal Y T (l i) θ :=
    measurable_pi_iff.mpr fun i ↦ measurable_samplePathIntegralReal hY_meas T (l i)
  let e : (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph.toMeasurableEquiv
  refine ⟨hSX_meas.aemeasurable, hSY_meas.aemeasurable,
    e.map_measurableEquiv_injective (Measure.ext_of_charFun ?_)⟩
  ext ξ; let z : Fin m → ℝ := fun j ↦ ξ j
  rw [Measure.map_map e.measurable hSX_meas, Measure.map_map e.measurable hSY_meas]
  change charFun (P.map fun ω ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm
      (fun i ↦ samplePathIntegralReal X T (l i) ω)) ξ =
    charFun (Pν.map fun θ ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm
      (fun i ↦ samplePathIntegralReal Y T (l i) θ)) ξ
  rw [charFun_map_equiv_symm P hSX_meas.aemeasurable ξ,
    charFun_map_equiv_symm Pν hSY_meas.aemeasurable ξ]
  have hXc (n : ℕ) : Measurable (Function.uncurry fun t ω ↦ clamp n (X t ω)) :=
    (continuous_clamp n).measurable.comp hX_meas
  have hYc (n : ℕ) : Measurable (Function.uncurry fun t θ ↦ clamp n (Y t θ)) :=
    (continuous_clamp n).measurable.comp hY_meas
  refine tendsto_nhds_unique ((tendsto_integral_cexp_samplePathIntegral_clamp hX_meas
    (identDistrib_shift_of_fdd hf_meas hf1 hν1 hX_fdd) hX0_int T hT l z).congr fun n ↦ ?_)
    (tendsto_integral_cexp_samplePathIntegral_clamp hY_meas
      (identDistrib_shift_of_fdd hf_meas hf1 hν1 hY_fdd) hY0_int T hT l z)
  exact (integral_cexp_eq_tsum_of_bound (hXc n) T hT l z
    fun _ _ ↦ abs_clamp_le (Nat.cast_nonneg n) _).trans ((tsum_congr fun k ↦ congrArg _
      (congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ congrArg _
        (((hX_fdd k (evalTuple k p)).trans (hY_fdd k (evalTuple k p)).symm).comp
          (Finset.measurable_prod Finset.univ fun i _ ↦ (continuous_clamp n).measurable.comp
            (continuous_apply i).measurable)).integral_eq)))).trans
      (integral_cexp_eq_tsum_of_bound (hYc n) T hT l z
        fun _ _ ↦ abs_clamp_le (Nat.cast_nonneg n) _).symm)

end FddTransfer

/-! ### 2. Canonical Poisson-integral Fubini and characteristic function -/

section CanonicalFubini

private lemma ae_sigmaFinite_and_totalMeasureKernel_poissonLaw
    {L : Type*} [MeasurableSpace L] (ℓ : Measure L) [SigmaFinite ℓ] :
    ∀ᵐ θ ∂ℓ.poissonLaw, totalMeasureKernel ℓ θ = θ ∧ SigmaFinite θ := by
  have hlt (n : ℕ) : ∀ᵐ θ ∂ℓ.poissonLaw, θ (disjointed (spanningSets ℓ) n) < ⊤ := by
    have hD := MeasurableSet.disjointed (measurableSet_spanningSets ℓ) n
    refine ae_lt_top (Measure.measurable_coe hD) ?_
    rw [show ∫⁻ θ, θ (disjointed (spanningSets ℓ) n) ∂ℓ.poissonLaw =
        ℓ (disjointed (spanningSets ℓ) n) by
      simp_rw [← lintegral_indicator_one hD]
      exact lintegral_lintegral_poissonLaw ℓ (measurable_const.indicator hD)]
    exact ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top ℓ n)).ne
  exact (ae_all_iff.mpr hlt).mono fun θ hθ ↦ ⟨totalMeasureKernel_apply_eq_self ℓ hθ,
    sigmaFinite_iff.mpr ⟨⟨disjointed (spanningSets ℓ), fun _ ↦ Set.mem_univ _, hθ,
      iUnion_disjointed.trans (iUnion_spanningSets ℓ)⟩⟩⟩

private lemma integrable_shiftKernel_Ioc_prod_ae {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (T l : ℝ) :
    ∀ᵐ θ ∂(levyControlMeasureReal ν).poissonLaw,
      totalMeasureKernel (levyControlMeasureReal ν) θ = θ ∧ SigmaFinite θ ∧
      Integrable (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2 * f (q.1 - q.2.1))
        ((volume.restrict (Set.Ioc l (T + l))).prod θ) := by
  let ℓ := levyControlMeasureReal ν; let μI := volume.restrict (Set.Ioc l (T + l))
  have : IsFiniteMeasure μI := ⟨by simp⟩
  have hm_lt : Measurable fun q : ℝ × Measure (ℝ × ℝ) ↦
      ∫⁻ p : ℝ × ℝ, ‖p.2 * f (q.1 - p.1)‖ₑ ∂(totalMeasureKernel ℓ q.2) :=
    Measurable.lintegral_kernel_prod_right' (κ := (totalMeasureKernel ℓ).comap Prod.snd
      measurable_snd) (measurable_snd.snd.mul (hf_meas.comp
      (measurable_fst.fst.sub measurable_snd.fst))).eNorm
  have hconst_lt (t : ℝ) : (∫⁻ θ, ∫⁻ p : ℝ × ℝ, ‖p.2 * f (t - p.1)‖ₑ
      ∂(totalMeasureKernel ℓ θ) ∂ℓ.poissonLaw) =
      (∫⁻ s : ℝ, ‖f s‖ₑ ∂volume) * (∫⁻ y : ℝ, ‖y‖ₑ ∂ν) := by
    have hae : (fun θ ↦ ∫⁻ p, ‖p.2 * f (t - p.1)‖ₑ ∂(totalMeasureKernel ℓ θ)) =ᵐ[ℓ.poissonLaw]
        fun θ ↦ ∫⁻ p, ‖p.2 * f (t - p.1)‖ₑ ∂θ :=
      (ae_totalMeasureKernel_eq ℓ).mono fun θ hθ ↦ by dsimp only; rw [hθ]
    rw [lintegral_congr_ae hae, lintegral_lintegral_poissonLaw ℓ (f := fun p : ℝ × ℝ ↦
      ‖p.2 * f (t - p.1)‖ₑ) (measurable_snd.mul (hf_meas.comp
      (measurable_const.sub measurable_fst))).eNorm]
    have hlhs : (∫⁻ x : ℝ × ℝ, ‖x.2 * f (t - x.1)‖ₑ ∂(volume.prod ν)) = ∫⁻ a : ℝ × ℝ,
        (fun p : ℝ × ℝ ↦ ‖p.2 * f p.1‖ₑ) (Prod.map (t - ·) id a) ∂(volume.prod ν) := rfl
    dsimp only [ℓ]; rw [levyControlMeasureReal_def, hlhs,
      ((Measure.measurePreserving_sub_left (volume : Measure ℝ) t).prod
        (MeasurePreserving.id ν)).lintegral_comp (f := fun p : ℝ × ℝ ↦ ‖p.2 * f p.1‖ₑ)
        (measurable_snd.mul (hf_meas.comp measurable_fst)).eNorm,
      show (fun p : ℝ × ℝ ↦ ‖p.2 * f p.1‖ₑ) = fun p ↦ ‖f p.1‖ₑ * ‖p.2‖ₑ from
        funext fun p ↦ by rw [eNorm_mul, mul_comm],
      lintegral_prod_mul (f := fun s : ℝ ↦ ‖f s‖ₑ) (g := fun y : ℝ ↦ ‖y‖ₑ)
        hf_meas.eNorm.aemeasurable measurable_id.eNorm.aemeasurable]
  have hm_swap : Measurable (Function.uncurry fun (θ : Measure (ℝ × ℝ)) (t : ℝ) ↦
      ∫⁻ p : ℝ × ℝ, ‖p.2 * f (t - p.1)‖ₑ ∂(totalMeasureKernel ℓ θ)) :=
    hm_lt.comp measurable_swap
  have htot_lt : (∫⁻ θ, ∫⁻ t : ℝ, ∫⁻ p : ℝ × ℝ, ‖p.2 * f (t - p.1)‖ₑ
      ∂(totalMeasureKernel ℓ θ) ∂μI ∂ℓ.poissonLaw) < ⊤ := by
    rw [lintegral_lintegral_swap hm_swap.aemeasurable]; simp_rw [hconst_lt]; rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hf1.2 (hν1.mono'
      measurable_id.aestronglyMeasurable (Filter.Eventually.of_forall fun _ ↦ by simp)).2)
      (measure_lt_top μI _)
  filter_upwards [ae_sigmaFinite_and_totalMeasureKernel_poissonLaw ℓ,
    ae_lt_top hm_lt.lintegral_prod_left' htot_lt.ne] with θ ⟨htk, hsf⟩ hfin
  have hG : Measurable fun q : ℝ × (ℝ × ℝ) ↦ q.2.2 * f (q.1 - q.2.1) :=
    measurable_snd.snd.mul (hf_meas.comp (measurable_fst.sub measurable_snd.fst))
  exact ⟨htk, hsf, hG.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_prod _ hG.eNorm.aemeasurable]; simpa [htk] using hfin⟩

private lemma wholeLineEval_diff_props (ν : Measure ℝ)
    (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (T : ℝ) :
    let h := fun s ↦ wholeLineEval g (s + T) - wholeLineEval g s
    Measurable h ∧ Integrable h volume ∧ shotNoiseDriftReal ν h = 0 := by
  refine ⟨(((continuous_wholeLineEval g).comp (continuous_id.add continuous_const)).sub
    (continuous_wholeLineEval g)).measurable, ((integrable_wholeLineEval g).comp_add_right T).sub
    (integrable_wholeLineEval g), ?_⟩
  rw [shotNoiseDriftReal_def, integral_sub ((integrable_wholeLineEval g).comp_add_right T)
    (integrable_wholeLineEval g), integral_add_right_eq_self _ T, sub_self, zero_mul]

/-- **Canonical Poisson-integral Fubini identity**: for `g ∈ W^{1,1}(ℝ)`, `f =ᵐ g'`,
`∫ |y| ν(dy) < ∞`, and `T > 0`, `S_{T, l}` of `idMovingAverageRealJoint ν f` agrees a.s.
with `idMovingAverageReal ν (s ↦ wholeLineEval g (s + T) - wholeLineEval g s) l`. -/
theorem samplePathIntegralReal_idMovingAverageRealJoint_ae_eq
    {ν : Measure ℝ} [SigmaFinite ν] (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hfg : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ))
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) {T : ℝ} (hT : 0 < T) (l : ℝ) :
    samplePathIntegralReal (idMovingAverageRealJoint ν f) T l
      =ᵐ[(levyControlMeasureReal ν).poissonLaw] idMovingAverageReal ν
        (fun s ↦ TauCeti.W1p.wholeLineEval g (s + T) - TauCeti.W1p.wholeLineEval g s) l := by
  let ℓ := levyControlMeasureReal ν
  have hf1 : Integrable f volume := (integrable_gradient_w11 g).congr hfg.symm
  have hf_drift : shotNoiseDriftReal ν f = 0 := by
    rw [shotNoiseDriftReal_def,
      (integral_congr_ae hfg).trans (integral_gradient_eq_zero g), zero_mul]
  obtain ⟨hh_meas, hh1, hh_drift⟩ := wholeLineEval_diff_props ν g T
  filter_upwards [integrable_shiftKernel_Ioc_prod_ae hf_meas hf1 hν1 T l,
    idMovingAverageReal_ae_eq_shotNoise hh_meas hh1 hν1 l] with θ ⟨htk, hsf, hprod_int⟩ hshot
  rw [samplePathIntegralReal_apply, intervalIntegral.integral_of_le (by linarith), hshot,
    hh_drift, sub_zero]
  have hae_t : ∀ᵐ t ∂(volume.restrict (Set.Ioc l (T + l))),
      idMovingAverageRealJoint ν f t θ = ∫ p : ℝ × ℝ, p.2 * f (t - p.1) ∂θ := by
    filter_upwards [hprod_int.prod_right_ae] with t ht
    rw [idMovingAverageRealJoint_apply, hf_drift, sub_zero]
    exact giryKernelInt_eq_integral ℓ htk
      (measurable_snd.mul (hf_meas.comp (measurable_const.sub measurable_fst))) ht
  rw [integral_congr_ae hae_t, integral_integral_swap hprod_int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
    dsimp only; rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right f p.1, intervalIntegral.integral_congr_ae
      (hfg.mono fun x hx _ ↦ hx), ← wholeLineEval_sub_eq_integral_gradient g (l - p.1)
      (T + l - p.1), show T + l - p.1 = l - p.1 + T by ring])

/-- **Multivariate characteristic function** of
`samplePathIntegralReal (idMovingAverageRealJoint ν f)` via `charFun_sum_idMovingAverageReal`. -/
theorem charFun_samplePathIntegralReal_idMovingAverageRealJoint
    {ν : Measure ℝ} [SigmaFinite ν] (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hfg : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ))
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) {m : ℕ} {T : ℝ} (hT : 0 < T) (l z : Fin m → ℝ) :
    ∫ θ, Complex.exp (Complex.I * ∑ j, (z j : ℂ) *
        (samplePathIntegralReal (idMovingAverageRealJoint ν f) T (l j) θ : ℂ))
        ∂(levyControlMeasureReal ν).poissonLaw = Complex.exp (∫ p : ℝ × ℝ, (Complex.exp
      (Complex.I * ∑ j, (z j : ℂ) * ((p.2 * (TauCeti.W1p.wholeLineEval g (l j - p.1 + T) -
        TauCeti.W1p.wholeLineEval g (l j - p.1)) : ℝ) : ℂ)) - 1)
      ∂(levyControlMeasureReal ν)) := by
  let h : ℝ → ℝ := fun s ↦ wholeLineEval g (s + T) - wholeLineEval g s
  obtain ⟨hh_meas, hh1, hh_drift⟩ := wholeLineEval_diff_props ν g T
  have hint_eq : (∫ θ, Complex.exp (Complex.I * ∑ j, (z j : ℂ) * (samplePathIntegralReal
      (idMovingAverageRealJoint ν f) T (l j) θ : ℂ)) ∂(levyControlMeasureReal ν).poissonLaw) =
      ∫ θ, Complex.exp (Complex.I * ∑ j, (z j : ℂ) * (idMovingAverageReal ν h (l j) θ : ℂ))
        ∂(levyControlMeasureReal ν).poissonLaw :=
    integral_congr_ae ((ae_all_iff.mpr fun j ↦
      samplePathIntegralReal_idMovingAverageRealJoint_ae_eq g hf_meas hfg hν1 hT (l j)).mono
      fun θ hθ ↦ by dsimp only [h]; simp_rw [hθ])
  rw [hint_eq, charFun_sum_idMovingAverageReal _ (fun _ ↦ hh_meas) (fun _ ↦ hh1) hν1 l z]
  simp only [hh_drift, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, zero_add]

end CanonicalFubini

/-! ### 3. One-dimensional Fubini-type limit theorem (`\label{thm:LTMA}`) -/

section LimitTheorem1D

private lemma integrable_cexpLin_wholeLineEval {ν : Measure ℝ}
    (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    {m : ℕ} (l z : Fin m → ℝ) (c : ℝ) : Integrable (fun p : ℝ × ℝ ↦
      cexpLin z (fun j ↦ p.2 * wholeLineEval g (l j - p.1 + c)) - 1)
    (levyControlMeasureReal ν) := by
  have hint (j : Fin m) : Integrable (fun p : ℝ × ℝ ↦
      |z j| * |p.2 * wholeLineEval g (l j - p.1 + c)|) (levyControlMeasureReal ν) := by
    rw [levyControlMeasureReal_def]
    exact ((shiftKernel_integrable_gen (integrable_wholeLineEval g) hν1
      (l j + c)).norm.const_mul |z j|).congr (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; rw [Real.norm_eq_abs, show l j + c - p.1 = l j - p.1 + c by ring])
  refine (integrable_finsetSum Finset.univ fun j _ ↦ hint j).mono'
    ((measurable_cexpLin z fun j ↦ measurable_snd.mul
      ((continuous_wholeLineEval g).measurable.comp ((measurable_const.sub measurable_fst).add
        measurable_const))).sub measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  simpa [cexpLin] using norm_cexpLin_sub_le z (fun j ↦ p.2 * wholeLineEval g (l j - p.1 + c)) 0

private lemma measurable_cornerLimitFieldReal {ν : Measure ℝ} [SigmaFinite ν]
    (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1) {m : ℕ} (l : Fin m → ℝ) :
    Measurable fun θ (i : Fin m) ↦ cornerLimitFieldReal ν g (l i) θ :=
  measurable_pi_iff.mpr fun i ↦ by
    simp_rw [funext (cornerLimitFieldReal_apply ν g (l i)), idMovingAverageReal_apply]
    exact (((measurable_poissonIntegral _ _).add measurable_const).comp measurable_fst).sub
      (((measurable_poissonIntegral _ _).add measurable_const).comp measurable_snd)

private lemma charFun_cornerLimitFieldReal_eq {ν : Measure ℝ} [SigmaFinite ν]
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    {m : ℕ} (l : Fin m → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    charFun ((twoEndpointLimitMeasure ν).map fun θ ↦
        (EuclideanSpace.equiv (Fin m) ℝ).symm fun i ↦ cornerLimitFieldReal ν g (l i) θ) ξ =
      Complex.exp ((∫ p : ℝ × ℝ, (cexpLin (fun j ↦ ξ j)
          (fun j ↦ p.2 * wholeLineEval g (l j - p.1)) - 1) ∂(levyControlMeasureReal ν)) +
        ∫ p : ℝ × ℝ, (cexpLin (fun j ↦ -ξ j)
          (fun j ↦ p.2 * wholeLineEval g (l j - p.1)) - 1) ∂(levyControlMeasureReal ν)) := by
  let Pν := (levyControlMeasureReal ν).poissonLaw; let z : Fin m → ℝ := fun j ↦ ξ j
  let hg_meas := (continuous_wholeLineEval g).measurable; let hg1 := integrable_wholeLineEval g
  rw [charFun_map_equiv_symm _ (measurable_cornerLimitFieldReal g l).aemeasurable ξ]
  simp_rw [cornerLimitFieldReal_apply, cexpLin_sub, twoEndpointLimitMeasure_def]
  rw [integral_prod_mul (μ := Pν) (ν := Pν)
    (fun θ₁ ↦ cexpLin z (fun j ↦ idMovingAverageReal ν (wholeLineEval g) (l j) θ₁))
    (fun θ₂ ↦ cexpLin (fun j ↦ -z j)
      (fun j ↦ idMovingAverageReal ν (wholeLineEval g) (l j) θ₂))]
  simp only [cexpLin]
  rw [charFun_sum_idMovingAverageReal _ (fun _ ↦ hg_meas) (fun _ ↦ hg1) hν1 l z,
    charFun_sum_idMovingAverageReal _ (fun _ ↦ hg_meas) (fun _ ↦ hg1) hν1 l (fun j ↦ -z j),
    ← Complex.exp_add]
  congr 1; rw [add_add_add_comm]; dsimp only [z]; simp only [Complex.ofReal_neg, neg_mul,
    Finset.sum_neg_distrib, mul_neg, add_neg_cancel, zero_add]

private lemma tendsto_charFun_samplePathIntegralReal {ν : Measure ℝ} [SigmaFinite ν]
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hfg : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hX_meas : Measurable (Function.uncurry X))
    (hX_fdd : ∀ (k : ℕ) (t : Fin k → ℝ), IdentDistrib (fun ω i ↦ X (t i) ω)
      (fun θ i ↦ idMovingAverageReal ν f (t i) θ) P (levyControlMeasureReal ν).poissonLaw)
    {m : ℕ} (l : Fin m → ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun T : ℝ ↦ charFun (P.map fun ω ↦
        (EuclideanSpace.equiv (Fin m) ℝ).symm fun i ↦ samplePathIntegralReal X T (l i) ω) ξ)
      atTop (𝓝 (charFun ((twoEndpointLimitMeasure ν).map fun θ ↦
        (EuclideanSpace.equiv (Fin m) ℝ).symm fun i ↦ cornerLimitFieldReal ν g (l i) θ) ξ)) := by
  let Pν := (levyControlMeasureReal ν).poissonLaw; let Y := idMovingAverageRealJoint ν f
  let z : Fin m → ℝ := fun j ↦ ξ j
  have hf1 : Integrable f volume := (integrable_gradient_w11 g).congr hfg.symm
  let u₁ (T : ℝ) (p : ℝ × ℝ) : ℂ :=
    cexpLin z (fun j ↦ p.2 * wholeLineEval g (l j - p.1 + T)) - 1
  let u₂ (p : ℝ × ℝ) : ℂ :=
    cexpLin (fun j ↦ -z j) (fun j ↦ p.2 * wholeLineEval g (l j - p.1)) - 1
  have hu₁_int (T : ℝ) : Integrable (u₁ T) (levyControlMeasureReal ν) :=
    integrable_cexpLin_wholeLineEval g hν1 l z T
  have hu₂_int : Integrable u₂ (levyControlMeasureReal ν) := by
    simpa only [u₂, add_zero] using integrable_cexpLin_wholeLineEval g hν1 l (fun j ↦ -z j) 0
  have hbd (T : ℝ) (p : ℝ × ℝ) : ‖u₁ T p * u₂ p‖ ≤ 2 * ‖u₂ p‖ := (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans <| by
      rw [norm_cexpLin_eq_one, norm_one]; norm_num) (norm_nonneg _))
  have hcross_int (T : ℝ) : Integrable (fun p ↦ u₁ T p * u₂ p) (levyControlMeasureReal ν) :=
    (hu₂_int.norm.const_mul 2).mono' ((hu₁_int T).aestronglyMeasurable.mul
      hu₂_int.aestronglyMeasurable) (Filter.Eventually.of_forall (hbd T))
  have hshift_eq (T : ℝ) : (∫ p, u₁ T p ∂(levyControlMeasureReal ν)) = ∫ p : ℝ × ℝ, (cexpLin z
      (fun j ↦ p.2 * wholeLineEval g (l j - p.1)) - 1) ∂(levyControlMeasureReal ν) := by
    let eT := (MeasurableEquiv.addLeft T).prodCongr (MeasurableEquiv.refl ℝ)
    rw [← (by rw [levyControlMeasureReal_def]; exact (measurePreserving_add_left volume
        T).prod (MeasurePreserving.id ν) : MeasurePreserving eT (levyControlMeasureReal ν)
        (levyControlMeasureReal ν)).integral_comp eT.measurableEmbedding (u₁ T)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [u₁]; rw [show eT p = (T + p.1, p.2) from rfl]
      simp_rw [show ∀ j, l j - (T + p.1) + T = l j - p.1 from fun j ↦ by ring])
  have hcross_tend : Tendsto (fun T : ℝ ↦ ∫ p, u₁ T p * u₂ p ∂(levyControlMeasureReal ν))
      atTop (𝓝 0) := by
    rw [← MeasureTheory.integral_zero (α := ℝ × ℝ) (G := ℂ) (μ := levyControlMeasureReal ν)]
    refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ 2 * ‖u₂ p‖)
      (Filter.Eventually.of_forall fun T ↦ (hu₁_int T).aestronglyMeasurable.mul
        hu₂_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun T ↦
        Filter.Eventually.of_forall (hbd T)) (hu₂_int.norm.const_mul 2)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    simpa only [u₁, cexpLin, Function.comp_def, Complex.exp_zero, sub_self, zero_mul] using
      (((Complex.continuous_exp.tendsto 0).comp (by
        simpa only [mul_zero, Complex.ofReal_zero, Finset.sum_const_zero, Function.comp_def] using
          tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_const_nhds.mul
            ((Complex.continuous_ofReal.tendsto 0).comp <| by
              simpa only [mul_zero, Function.comp_def, id_eq] using
                ((tendsto_wholeLineEval_atTop g).comp (tendsto_atTop_add_const_left atTop
                  (l j - p.1) tendsto_id)).const_mul p.2)))).sub_const 1).mul_const (u₂ p)
  rw [charFun_cornerLimitFieldReal_eq hν1 g l ξ]
  refine (Complex.continuous_exp.continuousAt.tendsto.comp (by
    simpa only [add_zero] using tendsto_const_nhds.add hcross_tend)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hid_eq := ((identDistrib_samplePathIntegralReal_of_fdd hf_meas hf1 hν1 hX_meas hX_fdd hT
    l).comp (measurable_cexpLin z measurable_pi_apply)).integral_eq
  dsimp only [Function.comp_def] at hid_eq
  rw [charFun_map_equiv_symm P (measurable_pi_iff.mpr fun i ↦
      measurable_samplePathIntegralReal hX_meas T (l i)).aemeasurable ξ, hid_eq]
  change _ = ∫ θ, Complex.exp (Complex.I * ∑ j, (z j : ℂ) *
    (samplePathIntegralReal Y T (l j) θ : ℂ)) ∂Pν
  rw [charFun_samplePathIntegralReal_idMovingAverageRealJoint g hf_meas hfg hν1 hT l z]
  simp only [Function.comp_apply]; congr 1
  have hsplit : (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ∑ j : Fin m, (z j : ℂ) * ((p.2 *
      (wholeLineEval g (l j - p.1 + T) - wholeLineEval g (l j - p.1)) : ℝ) : ℂ)) - 1) =
      fun p ↦ u₁ T p + u₂ p + u₁ T p * u₂ p := funext fun p ↦ by
    have hmul := cexpLin_sub z (fun j ↦ p.2 * wholeLineEval g (l j - p.1 + T))
      (fun j ↦ p.2 * wholeLineEval g (l j - p.1))
    simp only [← mul_sub, cexpLin] at hmul; dsimp only [u₁, u₂, cexpLin]; rw [hmul]; ring
  rw [hsplit, integral_add (f := fun p ↦ u₁ T p + u₂ p) ((hu₁_int T).add hu₂_int)
    (hcross_int T), integral_add (hu₁_int T) hu₂_int, hshift_eq T]

/-- **Repaired Theorem 1 (`\label{thm:LTMA}`, `main.tex` L218–222)**: for `g ∈ W^{1,1}(ℝ)`,
`f =ᵐ g'`, `∫ |y| ν(dy) < ∞`, and `X` matching FDDs of `idMovingAverageReal`, `S_{T, l}`
converges weakly as `T → +∞` to `cornerLimitFieldReal ν g l` on `twoEndpointLimitMeasure ν`. -/
theorem tendstoInDistribution_samplePathIntegralReal {ν : Measure ℝ} [SigmaFinite ν]
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hfg : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hX_meas : Measurable (Function.uncurry X))
    (hX_fdd : ∀ (k : ℕ) (t : Fin k → ℝ), IdentDistrib (fun ω i ↦ X (t i) ω)
      (fun θ i ↦ idMovingAverageReal ν f (t i) θ) P (levyControlMeasureReal ν).poissonLaw)
    {m : ℕ} (l : Fin m → ℝ) :
    TendstoInDistribution (fun (T : ℝ) (ω : Ω) (i : Fin m) ↦ samplePathIntegralReal X T (l i) ω)
      atTop (fun (θ : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) (i : Fin m) ↦
        cornerLimitFieldReal ν g (l i) θ) (fun _ ↦ P) (twoEndpointLimitMeasure ν) := by
  let eqv := (EuclideanSpace.equiv (Fin m) ℝ).symm
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply, eqv] using
    (TendstoInDistribution.of_tendsto_charFun_filter (fun T ↦ (eqv.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_samplePathIntegralReal hX_meas T
        (l i))).aemeasurable)
      (eqv.continuous.measurable.comp (measurable_cornerLimitFieldReal g l)).aemeasurable
      (tendsto_charFun_samplePathIntegralReal hν1 g hf_meas hfg hX_meas hX_fdd
        l)).continuous_comp (EuclideanSpace.equiv (Fin m) ℝ).continuous

end LimitTheorem1D

/-! ### 4. Applications to the Dickman subordinator and reflection symmetry -/

section Applications

/-- **Square integrability for the Dickman subordinator** (`main.tex` L268–270, `L^1 ∩ L^2`). -/
theorem dickman_idMovingAverage_memLp_two {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) (t : ℝ) :
    MemLp (idMovingAverageReal dickmanLevyMeasure f t) 2
      (levyControlMeasureReal dickmanLevyMeasure).poissonLaw :=
  memLp_two_idMovingAverageReal hf_meas hf1 hf2 integrable_abs_dickmanLevyMeasure
    integrable_sq_dickmanLevyMeasure t

/-- **Repaired Theorem 1 for the Dickman subordinator** (`main.tex` L270–271): if `f ∈ L^1(ℝ)`
has left-tail antiderivative `x ↦ ∫ t in Set.Iic x, f t` in `L^1(ℝ)`, then `S_{T, l}` converges
weakly to `cornerLimitFieldReal dickmanLevyMeasure (w11OfLeftTailIntegral hf1 hF1)`. -/
theorem tendstoInDistribution_samplePathIntegralReal_dickman {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hF1 : Integrable (fun x : ℝ ↦ ∫ t in Set.Iic x, f t) volume)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hX_meas : Measurable (Function.uncurry X))
    (hX_fdd : ∀ (k : ℕ) (t : Fin k → ℝ), IdentDistrib (fun ω i ↦ X (t i) ω)
      (fun θ i ↦ idMovingAverageReal dickmanLevyMeasure f (t i) θ)
      P (levyControlMeasureReal dickmanLevyMeasure).poissonLaw)
    {m : ℕ} (l : Fin m → ℝ) :
    TendstoInDistribution (fun (T : ℝ) (ω : Ω) (i : Fin m) ↦ samplePathIntegralReal X T (l i) ω)
      atTop (fun (θ : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) (i : Fin m) ↦
        cornerLimitFieldReal dickmanLevyMeasure (w11OfLeftTailIntegral hf1 hF1) (l i) θ)
      (fun _ ↦ P) (twoEndpointLimitMeasure dickmanLevyMeasure) :=
  tendstoInDistribution_samplePathIntegralReal integrable_abs_dickmanLevyMeasure
    (w11OfLeftTailIntegral hf1 hF1) hf_meas (gradient_w11OfLeftTailIntegral_ae hf1 hF1).symm
    hX_meas hX_fdd l

/-- **Repaired Example (4) at `m = 1, l_1 = 0`** (`main.tex` L279–284): `S_{T, 0}` converges in
distribution to `cornerLimitFieldReal ν g 0` on `twoEndpointLimitMeasure ν`. -/
theorem tendstoInDistribution_samplePathIntegralReal_zero {ν : Measure ℝ} [SigmaFinite ν]
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hfg : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hX_meas : Measurable (Function.uncurry X))
    (hX_fdd : ∀ (k : ℕ) (t : Fin k → ℝ), IdentDistrib (fun ω i ↦ X (t i) ω)
      (fun θ i ↦ idMovingAverageReal ν f (t i) θ) P (levyControlMeasureReal ν).poissonLaw) :
    TendstoInDistribution (fun (T : ℝ) (ω : Ω) ↦ samplePathIntegralReal X T 0 ω) atTop
      (fun (θ : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) ↦ cornerLimitFieldReal ν g 0 θ)
      (fun _ ↦ P) (twoEndpointLimitMeasure ν) := by
  simpa only [Function.comp_def] using
    (tendstoInDistribution_samplePathIntegralReal hν1 g hf_meas hfg hX_meas hX_fdd
      (fun _ : Fin 1 ↦ (0 : ℝ))).continuous_comp (continuous_apply (0 : Fin 1))

/-- **Reflection symmetry corollary for `S_{T, 0}`** (`main.tex` L279–284): `-S_{T, 0}` also
converges in distribution to `cornerLimitFieldReal ν g 0` via `-Y_0 =^d Y_0`. -/
theorem tendstoInDistribution_neg_samplePathIntegralReal_zero {ν : Measure ℝ} [SigmaFinite ν]
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hfg : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hX_meas : Measurable (Function.uncurry X))
    (hX_fdd : ∀ (k : ℕ) (t : Fin k → ℝ), IdentDistrib (fun ω i ↦ X (t i) ω)
      (fun θ i ↦ idMovingAverageReal ν f (t i) θ) P (levyControlMeasureReal ν).poissonLaw) :
    TendstoInDistribution (fun (T : ℝ) (ω : Ω) ↦ -samplePathIntegralReal X T 0 ω) atTop
      (fun (θ : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) ↦ cornerLimitFieldReal ν g 0 θ)
      (fun _ ↦ P) (twoEndpointLimitMeasure ν) := by
  have hneg := (tendstoInDistribution_samplePathIntegralReal_zero hν1 g hf_meas hfg hX_meas
    hX_fdd).continuous_comp continuous_neg
  have hsym := identDistrib_cornerLimitFieldReal_neg ν g 0
  refine ⟨hneg.forall_aemeasurable, hsym.aemeasurable_snd, ?_⟩
  have ht := hneg.tendsto
  have hpm : (⟨Measure.map ((fun a : ℝ ↦ -a) ∘ cornerLimitFieldReal ν g 0)
      (twoEndpointLimitMeasure ν), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨Measure.map (cornerLimitFieldReal ν g 0) (twoEndpointLimitMeasure ν), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hsym.map_eq
  rwa [hpm] at ht

end Applications

end Papers.arxiv_2407_06806

end
