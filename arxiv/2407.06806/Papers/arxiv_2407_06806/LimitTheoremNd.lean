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
public import Papers.arxiv_2407_06806.SecondOrder

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multi-Dimensional Hyperuniform Sample-Box Limit Theorem (`\label{thm:LTMAd}`)

Formalization of the `d ≥ 1` sample-box limit theorem (`\label{thm:LTMAd}`, `main.tex` lines
286–297; see `README.md#formalization-notes`) for infinitely divisible moving averages with
product kernel `f(x) = ∏ j, f_j(x_j)` (`f_j =ᵐ g_j'`, `g_j ∈ W^{1,1}(ℝ)`).

Main declarations: `instIsProbabilityMeasureCornerLimitMeasure`,
`identDistrib_sampleBoxIntegral_of_fdd`, `cornerShiftVec`,
`integral_shiftedBox_prod_eq_sum_cornerProductKernel`, `sum_neg_one_pow_card_sub_eq_zero`,
`sum_shotNoiseDrift_cornerProductKernel_eq_zero`, `sampleBoxIntegral_idMovingAverageJoint_ae_eq`,
`charFun_cornerLimitField`, `tendstoInDistribution_sampleBoxIntegral`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2407_06806

/-! ### Probability-measure instance and arbitrary-field FDD transfer -/

/-- `cornerLimitMeasure d ν` is a probability measure whenever `ν` is `σ`-finite. -/
instance instIsProbabilityMeasureCornerLimitMeasure (d : ℕ) (ν : Measure ℝ) [SigmaFinite ν] :
    IsProbabilityMeasure (cornerLimitMeasure d ν) := by
  rw [cornerLimitMeasure_def]; infer_instance

private lemma cexp_inner_toLp {m : ℕ} (v : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    Complex.exp (⟪WithLp.toLp 2 v, z⟫ * Complex.I) =
      Complex.exp (Complex.I * ∑ r : Fin m, (z r : ℂ) * (v r : ℂ)) := by
  rw [PiLp.inner_apply]; congr 1; simp only [RCLike.inner_apply, conj_trivial,
    Complex.ofReal_sum, Complex.ofReal_mul, mul_comm _ Complex.I, Finset.mul_sum]

private lemma abs_mul_sum_le {m : ℕ} (y : ℝ) (z u : Fin m → ℝ) :
    |y| * |∑ r : Fin m, z r * u r| ≤ ∑ r : Fin m, |z r| * |y * u r| := by
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg y)).trans_eq ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [abs_mul, abs_mul]; ring

private def realClamp (M x : ℝ) : ℝ := max (-M) (min M x)

private lemma abs_realClamp_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |realClamp M x| ≤ M := by
  rw [realClamp, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_realClamp_le_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |realClamp M x| ≤ |x| :=
  abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg x]) (neg_abs_le x)),
    max_le (by linarith [abs_nonneg x]) ((min_le_right _ _).trans (le_abs_self x))⟩

private lemma isFiniteMeasure_shiftedBox {d : ℕ} (T : ℝ) (l : EuclideanSpace ℝ (Fin d)) :
    IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (shiftedBox d T l)) :=
  isFiniteMeasure_restrict.mpr
    (by rw [volume_shiftedBox]; exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne)

private lemma measurable_sampleBoxIntegral {d : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {Z : EuclideanSpace ℝ (Fin d) → Ω₀ → ℝ} (hZ_meas : Measurable (Function.uncurry Z))
    (T : ℝ) (l : EuclideanSpace ℝ (Fin d)) : Measurable (sampleBoxIntegral Z T l) := by
  have := isFiniteMeasure_shiftedBox T l
  simpa only [Function.uncurry_apply_pair, funext fun ω ↦ sampleBoxIntegral_apply Z T l ω] using
    (hZ_meas.stronglyMeasurable.integral_prod_left' (μ := volume.restrict _)).measurable

private lemma sampleBoxIntegral_clamp_norm_le {d : ℕ} {Ω₀ : Type*}
    (Z : EuclideanSpace ℝ (Fin d) → Ω₀ → ℝ) {M : ℝ} (hM : 0 ≤ M) (T : ℝ)
    (l₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω₀) :
    |sampleBoxIntegral (fun t ω' ↦ realClamp M (Z t ω')) T l₀ ω| ≤
      M * volume.real (shiftedBox d T l₀) := by
  have := isFiniteMeasure_shiftedBox T l₀; rw [sampleBoxIntegral_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
    norm_nonneg _) (integrable_const M) (ae_of_all _ fun t ↦ ?_)).trans_eq (by simp [mul_comm]))
  simpa only [Real.norm_eq_abs] using abs_realClamp_le hM (Z t ω)

private lemma integral_cexp_clamp_sampleBoxIntegral {d m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] (Z : EuclideanSpace ℝ (Fin d) → Ω₀ → ℝ)
    (hZm : Measurable (Function.uncurry Z)) {M : ℝ} (hM : 0 ≤ M) (T : ℝ)
    (l : Fin m → EuclideanSpace ℝ (Fin d)) (z : Fin m → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ∑ r : Fin m, (z r : ℂ) *
        (sampleBoxIntegral (fun t ω' ↦ realClamp M (Z t ω')) T (l r) ω : ℂ)) ∂P₀ =
      ∑' k : ℕ, (Complex.I ^ k / (k.factorial : ℂ)) * Complex.ofReal (∑ p : Fin k → Fin m,
        (∏ i : Fin k, z (p i)) * ∫ tvec : Fin k → EuclideanSpace ℝ (Fin d),
          (∫ ω, (∏ i : Fin k, realClamp M (Z (tvec i) ω)) ∂P₀)
          ∂(Measure.pi fun i : Fin k ↦ volume.restrict (shiftedBox d T (l (p i))))) := by
  have hmc : Continuous (realClamp M) := continuous_const.max (continuous_const.min continuous_id)
  let S (r : Fin m) (ω : Ω₀) := sampleBoxIntegral (fun t ω' ↦ realClamp M (Z t ω')) T (l r) ω
  let W (ω : Ω₀) := ∑ r : Fin m, z r * S r ω
  let C := ∑ r : Fin m, |z r| * (M * volume.real (shiftedBox d T (l r)))
  have hSm (r : Fin m) : Measurable (S r) := measurable_sampleBoxIntegral
    (Z := fun t ω' ↦ realClamp M (Z t ω')) (hmc.measurable.comp hZm) T (l r)
  have hW_bdd (ω : Ω₀) : |W ω| ≤ C := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun r _ ↦ (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
      (sampleBoxIntegral_clamp_norm_le Z hM T (l r) ω) (abs_nonneg _)))
  have h_exp (ω : Ω₀) : Complex.exp (Complex.I * ∑ r : Fin m, (z r : ℂ) * (S r ω : ℂ)) =
      ∑' k : ℕ, (Complex.I * (W ω : ℂ)) ^ k / (k.factorial : ℂ) := by
    rw [show Complex.I * ∑ r : Fin m, (z r : ℂ) * (S r ω : ℂ) = Complex.I * (W ω : ℂ) by simp [W],
      Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq.symm
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (mul_nonneg hM ENNReal.toReal_nonneg)
  have h_tsum_ne :
      (∑' k : ℕ, ∫⁻ ω, ‖(Complex.I * (W ω : ℂ)) ^ k / (k.factorial : ℂ)‖ₑ ∂P₀) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg (pow_nonneg hC0 k)
      (Nat.cast_nonneg _)) (NormedSpace.expSeries_div_hasSum_exp C).summable ▸
      ENNReal.ofReal_ne_top) (tsum_le_tsum fun k ↦ (lintegral_mono
        (g := fun _ ↦ ENNReal.ofReal (C ^ k / (k.factorial : ℝ))) fun ω ↦ by
          rw [← ofReal_norm, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (hW_bdd ω) k) (Nat.cast_nonneg _))).trans_eq
        (by simp [C, Measure.real]))
  have h_am (k : ℕ) :
      AEStronglyMeasurable (fun ω ↦ (Complex.I * (W ω : ℂ)) ^ k / (k.factorial : ℂ)) P₀ :=
    (((measurable_const.mul (Finset.measurable_sum _ fun r _ ↦
      measurable_const.mul (hSm r)).complex_ofReal).pow_const k).div_const _).aestronglyMeasurable
  change ∫ ω, Complex.exp (Complex.I * ∑ r : Fin m, (z r : ℂ) * (S r ω : ℂ)) ∂P₀ = _
  simp_rw [h_exp]; rw [integral_tsum h_am h_tsum_ne]; refine tsum_congr fun k ↦ ?_
  rw [show (fun ω ↦ (Complex.I * (W ω : ℂ)) ^ k / (k.factorial : ℂ)) = fun ω ↦ (Complex.I ^ k /
    (k.factorial : ℂ)) * ((W ω ^ k : ℝ) : ℂ) from funext fun ω ↦ by
      rw [mul_pow, Complex.ofReal_pow]; ring, integral_const_mul, integral_complex_ofReal]
  congr 1; apply congrArg Complex.ofReal; dsimp only [W]
  simp_rw [Fintype.sum_pow, Finset.prod_mul_distrib]
  have h_int_p (p : Fin k → Fin m) :
      Integrable (fun ω ↦ (∏ i : Fin k, z (p i)) * ∏ i : Fin k, S (p i) ω) P₀ :=
    Integrable.of_bound (measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
      hSm (p i))).aestronglyMeasurable ((∏ i : Fin k, |z (p i)|) * ∏ i : Fin k,
      (M * volume.real (shiftedBox d T (l (p i))))) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
          fun i _ ↦ sampleBoxIntegral_clamp_norm_le Z hM T (l (p i)) ω)
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
  rw [integral_finsetSum Finset.univ fun p _ ↦ h_int_p p]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [integral_const_mul]; congr 1
  have (i : Fin k) := isFiniteMeasure_shiftedBox T (l (p i))
  simp_rw [show ∀ ω : Ω₀, (∏ i : Fin k, S (p i) ω) = ∫ tvec, (∏ i : Fin k,
      realClamp M (Z (tvec i) ω)) ∂(Measure.pi fun i : Fin k ↦
      volume.restrict (shiftedBox d T (l (p i)))) from fun ω ↦ by
    simp_rw [S, sampleBoxIntegral_apply]
    exact (MeasureTheory.integral_fintype_prod_eq_prod (fun i t ↦ realClamp M (Z t ω))).symm]
  exact integral_integral_swap (Integrable.of_bound (Finset.measurable_prod _ fun i _ ↦
    hmc.measurable.comp (hZm.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      measurable_fst))).aestronglyMeasurable (M ^ k) (ae_of_all _ fun ⟨ω, tvec⟩ ↦ by
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦
      abs_realClamp_le hM (Z (tvec i) ω)).trans_eq (by simp)))

private lemma tendsto_integral_cexp_clamp_sampleBoxIntegral {d m : ℕ} {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (Z : EuclideanSpace ℝ (Fin d) → Ω₀ → ℝ) (hZm : Measurable (Function.uncurry Z))
    (hZst : ∀ t, IdentDistrib (Z t) (Z 0) P₀ P₀) (hZ0 : Integrable (Z 0) P₀)
    (T : ℝ) (l : Fin m → EuclideanSpace ℝ (Fin d)) (z : Fin m → ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, Complex.exp (Complex.I * ∑ r : Fin m, (z r : ℂ) *
        (sampleBoxIntegral (fun t ω' ↦ realClamp (N : ℝ) (Z t ω')) T (l r) ω : ℂ)) ∂P₀)
      atTop (𝓝 (∫ ω, Complex.exp (Complex.I * ∑ r : Fin m, (z r : ℂ) *
        (sampleBoxIntegral Z T (l r) ω : ℂ)) ∂P₀)) := by
  have hmc (N : ℕ) : Continuous (realClamp (N : ℝ)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hae (r : Fin m) : ∀ᵐ ω ∂P₀,
      Tendsto (fun N : ℕ ↦ sampleBoxIntegral (fun t ω' ↦ realClamp (N : ℝ) (Z t ω')) T (l r) ω)
        atTop (𝓝 (sampleBoxIntegral Z T (l r) ω)) := by
    have := isFiniteMeasure_shiftedBox T (l r)
    have hint_prod : Integrable (Function.uncurry Z)
        ((volume.restrict (shiftedBox d T (l r))).prod P₀) :=
      (integrable_prod_iff hZm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t ↦
        (hZst t).integrable_iff.mpr hZ0, by
        simpa only [Function.uncurry_apply_pair, funext fun t ↦ (hZst t).norm.integral_eq] using
          integrable_const (∫ ω, ‖Z 0 ω‖ ∂P₀)⟩
    filter_upwards [hint_prod.prod_left_ae] with ω hω; simp_rw [sampleBoxIntegral_apply]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ |Z t ω|) (fun N ↦
      ((hmc N).measurable.comp (hZm.comp (measurable_id.prodMk
        measurable_const))).aestronglyMeasurable) hω.norm
      (fun N ↦ ae_of_all _ fun t ↦ abs_realClamp_le_abs (Nat.cast_nonneg N) (Z t ω))
      (ae_of_all _ fun t ↦ tendsto_const_nhds.congr' (by
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge |Z t ω|
        filter_upwards [eventually_ge_atTop N₀] with N hN
        have hx := abs_le.mp (hN₀.trans (Nat.cast_le.mpr hN))
        simp [realClamp, min_eq_right hx.2, max_eq_right hx.1]))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun N ↦
      (integrable_cexp_I_sum_mul (fun r ↦ measurable_sampleBoxIntegral
        (Z := fun t ω' ↦ realClamp (N : ℝ) (Z t ω')) ((hmc N).measurable.comp hZm) T (l r)) z).1)
    (integrable_const 1) (fun N ↦ ae_of_all _ fun ω ↦ by
      simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]) ?_
  filter_upwards [ae_all_iff.mpr hae] with ω hω
  exact Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun r _ ↦ tendsto_const_nhds.mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hω r))))

/-- Transfer of finite-dimensional distributions from a jointly measurable field `X` with the
same FDDs as `idMovingAverage d ν F` to the `d`-dimensional sample box integrals. -/
theorem identDistrib_sampleBoxIntegral_of_fdd {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF_meas : Measurable F) (hF1 : Integrable F volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hX_meas : Measurable (Function.uncurry X))
    (hX_fdd : ∀ (k : ℕ) (t : Fin k → EuclideanSpace ℝ (Fin d)),
      IdentDistrib (fun ω i ↦ X (t i) ω) (fun θ i ↦ idMovingAverage d ν F (t i) θ) P
        (levyControlMeasure d ν).poissonLaw)
    {m : ℕ} (T : ℝ) (l : Fin m → EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun ω i ↦ sampleBoxIntegral X T (l i) ω)
      (fun θ i ↦ sampleBoxIntegral (idMovingAverageJoint d ν F) T (l i) θ)
      P (levyControlMeasure d ν).poissonLaw := by
  let Y := idMovingAverageJoint d ν F; let Q := (levyControlMeasure d ν).poissonLaw
  have hYm := measurable_idMovingAverageJoint (ν := ν) hF_meas
  have hY0 : Integrable (Y 0) Q := integrable_idMovingAverageJoint hF_meas hF1 hν1 0
  have hY_stat (t : EuclideanSpace ℝ (Fin d)) : IdentDistrib (Y t) (Y 0) Q Q := by
    simpa only [Function.comp_def, zero_add] using (identDistrib_idMovingAverageJoint hF_meas hF1
      hν1 (fun _ : Fin 1 ↦ (0 : _)) t).comp (measurable_pi_apply (0 : Fin 1))
  have hXY_fdd (k : ℕ) (t : Fin k → EuclideanSpace ℝ (Fin d)) :
      IdentDistrib (fun ω i ↦ X (t i) ω) (fun θ i ↦ Y (t i) θ) P Q :=
    (hX_fdd k t).trans (IdentDistrib.of_ae_eq (measurable_pi_iff.mpr fun i ↦ by
      simp_rw [funext fun θ ↦ idMovingAverage_apply d ν F (t i) θ]
      exact (measurable_poissonIntegral _ _).add_const _).aemeasurable
      ((ae_all_iff.mpr fun i ↦ (idMovingAverageJoint_ae_eq hF_meas hF1 hν1 (t i)).symm).mono
        fun _ hθ ↦ funext hθ))
  have hXY1 (t) := (hXY_fdd 1 (fun _ ↦ t)).comp (measurable_pi_apply (0 : Fin 1))
  let SX (ω : Ω) := WithLp.toLp 2 fun i ↦ sampleBoxIntegral X T (l i) ω
  let SY (θ) := WithLp.toLp 2 fun i ↦ sampleBoxIntegral Y T (l i) θ
  have hSX_m : Measurable SX := (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_sampleBoxIntegral hX_meas T (l i))
  have hSY_m : Measurable SY := (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ measurable_sampleBoxIntegral hYm T (l i))
  have hchar : charFun (P.map SX) = charFun (Q.map SY) := by
    ext z; rw [charFun_apply, integral_map hSX_m.aemeasurable (by fun_prop), charFun_apply,
      integral_map hSY_m.aemeasurable (by fun_prop)]
    dsimp only [SX, SY]; simp_rw [cexp_inner_toLp]
    refine tendsto_nhds_unique (tendsto_integral_cexp_clamp_sampleBoxIntegral X hX_meas (fun t ↦
        (hXY1 t).trans ((hY_stat t).trans (hXY1 0).symm)) ((hXY1 0).integrable_iff.mpr hY0) T l z)
      ((tendsto_integral_cexp_clamp_sampleBoxIntegral Y hYm hY_stat hY0 T l z).congr fun N ↦ ?_)
    rw [integral_cexp_clamp_sampleBoxIntegral Y hYm (Nat.cast_nonneg N) T l z,
      integral_cexp_clamp_sampleBoxIntegral X hX_meas (Nat.cast_nonneg N) T l z]
    refine tsum_congr fun k ↦ congrArg (fun x : ℝ ↦ (Complex.I ^ k / (k.factorial : ℂ)) *
      Complex.ofReal x) (Finset.sum_congr rfl fun p _ ↦ congrArg _ (integral_congr_ae (ae_of_all _
        fun tvec ↦ ((hXY_fdd k tvec).comp (continuous_finsetProd _ fun i _ ↦ (continuous_const.max
          (continuous_const.min continuous_id)).comp (continuous_apply i)).measurable).integral_eq
          |>.symm)))
  exact IdentDistrib.comp ⟨hSX_m.aemeasurable, hSY_m.aemeasurable, Measure.ext_of_charFun hchar⟩
    (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).measurable

/-! ### Box-integral product factorization and `2^d`-corner expansion -/

/-- Corner shift vector in `ℝ^d` equal to `T` on coordinates `j ∈ I` and `0` elsewhere. -/
def cornerShiftVec (d : ℕ) (I : Finset (Fin d)) (T : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ if j ∈ I then T else 0

/-- Definitional expansion of `cornerShiftVec`. -/
theorem cornerShiftVec_def (d : ℕ) (I : Finset (Fin d)) (T : ℝ) : cornerShiftVec d I T =
    (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ if j ∈ I then T else 0 := (rfl)

/-- Coordinate evaluation of `cornerShiftVec`. -/
@[simp, grind =] theorem cornerShiftVec_apply (d : ℕ) (I : Finset (Fin d)) (T : ℝ) (j : Fin d) :
    cornerShiftVec d I T j = if j ∈ I then T else 0 := (rfl)

/-- At `T = 0`, every `cornerShiftVec` vanishes. -/
@[simp] theorem cornerShiftVec_zero (d : ℕ) (I : Finset (Fin d)) :
    cornerShiftVec d I 0 = 0 := by ext j; simp

/-- **Exact `2^d`-corner factorization** for a product of `W^{1,1}` weak derivatives over
`shiftedBox d T l₀`. -/
theorem integral_shiftedBox_prod_eq_sum_cornerProductKernel {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) {f : Fin d → ℝ → ℝ}
    (hfg : ∀ j : Fin d, f j =ᵐ[volume] (TauCeti.W1p.gradient (g j) : ℝ → ℝ))
    (l₀ x : EuclideanSpace ℝ (Fin d)) :
    ∫ t in shiftedBox d T l₀, (∏ j : Fin d, f j (t j - x j)) =
      ∑ I : Finset (Fin d), cornerProductKernel g I (l₀ - x + cornerShiftVec d I T) := by
  have h_prod : ∫ t in shiftedBox d T l₀, (∏ j : Fin d, f j (t j - x j)) =
      ∏ j : Fin d, ∫ t in Set.Icc (l₀ j) (l₀ j + T), f j (t - x j) := by
    let Bpi : Set (Fin d → ℝ) := Set.univ.pi fun j : Fin d ↦ Set.Icc (l₀ j) (l₀ j + T)
    have hpre : shiftedBox d T l₀ = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Bpi := by
      ext t; simp only [Bpi, mem_shiftedBox_iff, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
      rfl
    change (∫ t in shiftedBox d T l₀, (fun u : Fin d → ℝ ↦ ∏ j : Fin d, f j (u j - x j))
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm t)) = _
    rw [hpre, ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
        ).restrict_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).integral_comp'
        (fun u : Fin d → ℝ ↦ ∏ j : Fin d, f j (u j - x j)), volume_pi, Measure.restrict_pi_pi]
    exact MeasureTheory.integral_fintype_prod_eq_prod (f := fun j t ↦ f j (t - x j))
  have h1d (j : Fin d) : (∫ t in Set.Icc (l₀ j) (l₀ j + T), f j (t - x j)) =
      TauCeti.W1p.wholeLineEval (g j) (l₀ j - x j + T) +
        (-TauCeti.W1p.wholeLineEval (g j) (l₀ j - x j)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith :
        l₀ j ≤ l₀ j + T), intervalIntegral.integral_comp_sub_right (f j) (x j),
      intervalIntegral.integral_congr_ae ((hfg j).mono fun u hu _ ↦ hu),
      ← TauCeti.W1p.wholeLineEval_sub_eq_integral_gradient (g j) (l₀ j - x j) (l₀ j + T - x j)]
    ring_nf
  rw [h_prod]; simp_rw [h1d]; rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [show (∏ j ∈ Finset.univ \ I, (-TauCeti.W1p.wholeLineEval (g j) (l₀ j - x j))) =
      (-1 : ℝ) ^ (d - I.card) *
        ∏ j ∈ Finset.univ \ I, TauCeti.W1p.wholeLineEval (g j) (l₀ j - x j)
      by simp_rw [fun j ↦ (neg_one_mul (TauCeti.W1p.wholeLineEval (g j) (l₀ j - x j))).symm,
        Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin],
    Finset.prod_congr rfl (fun j (hj : j ∈ I) ↦ (by simp [hj] : TauCeti.W1p.wholeLineEval (g j)
      (l₀ j - x j + T) = TauCeti.W1p.wholeLineEval (g j) ((l₀ - x + cornerShiftVec d I T) j))),
    Finset.prod_congr rfl (fun j hj ↦ (by simp [(Finset.mem_sdiff.mp hj).2] :
      TauCeti.W1p.wholeLineEval (g j) (l₀ j - x j) =
        TauCeti.W1p.wholeLineEval (g j) ((l₀ - x + cornerShiftVec d I T) j))),
    cornerProductKernel_apply, mul_left_comm, mul_comm (∏ j ∈ I, _),
    Finset.prod_sdiff (Finset.subset_univ I)]

/-- Alternating corner sign sum vanishes for `d ≥ 1`. -/
theorem sum_neg_one_pow_card_sub_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    ∑ I : Finset (Fin d), (-1 : ℝ) ^ (d - I.card) = 0 := by
  have h0 : (∏ _j : Fin d, ((1 : ℝ) + (-1 : ℝ))) = 0 := by simp [Nat.one_le_iff_ne_zero.mp hd]
  rw [Finset.prod_add, Finset.powerset_univ] at h0
  simpa [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin] using h0

private lemma measurable_cornerProductKernel {d : ℕ}
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (I : Finset (Fin d)) :
    Measurable (cornerProductKernel g I) := by
  rw [show cornerProductKernel g I = fun x ↦ (-1 : ℝ) ^ (d - I.card) * ∏ j : Fin d,
      TauCeti.W1p.wholeLineEval (g j) (x j) from funext (cornerProductKernel_apply g I)]
  exact (continuous_const.mul (continuous_finsetProd _ fun j _ ↦
    (TauCeti.W1p.continuous_wholeLineEval (g j)).comp (PiLp.continuous_apply 2 _ j))).measurable

private lemma integrable_piLp_prod {d : ℕ} {h : Fin d → ℝ → ℝ}
    (hh : ∀ j, Integrable (h j) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, h j (x j)) volume :=
  show Integrable ((fun u : Fin d → ℝ ↦ ∏ j : Fin d, h j (u j)) ∘
      ⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) volume from
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr (by
      rw [MeasureTheory.volume_pi]; exact Integrable.fintype_prod hh)

private lemma integrable_cornerProductKernel {d : ℕ}
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (I : Finset (Fin d)) :
    Integrable (cornerProductKernel g I) volume :=
  ((integrable_piLp_prod fun j ↦ TauCeti.W1p.integrable_wholeLineEval (g j)).const_mul
    ((-1 : ℝ) ^ (d - I.card))).congr (ae_of_all _ fun x ↦ (cornerProductKernel_apply g I x).symm)

/-- For `d ≥ 1`, the shot-noise centering constants across all `2^d` corner kernels vanish. -/
theorem sum_shotNoiseDrift_cornerProductKernel_eq_zero {d : ℕ} (hd : 1 ≤ d) (ν : Measure ℝ)
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) :
    ∑ I : Finset (Fin d), shotNoiseDrift d ν (cornerProductKernel g I) = 0 := by
  simp_rw [shotNoiseDrift_def, funext (cornerProductKernel_apply g _), integral_const_mul,
    mul_assoc, ← Finset.sum_mul, sum_neg_one_pow_card_sub_eq_zero hd, zero_mul]

private lemma sum_shotNoiseDrift_cornerShift_eq_zero {d : ℕ} (hd : 1 ≤ d) (ν : Measure ℝ)
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (T : ℝ) :
    shotNoiseDrift d ν (fun u ↦ ∑ I : Finset (Fin d),
      cornerProductKernel g I (u + cornerShiftVec d I T)) = 0 := by
  rw [shotNoiseDrift_def, integral_finsetSum _ fun I _ ↦
    (integrable_cornerProductKernel g I).comp_add_right _]
  simp_rw [integral_add_right_eq_self, funext (cornerProductKernel_apply g _),
    integral_const_mul, ← Finset.sum_mul, sum_neg_one_pow_card_sub_eq_zero hd, zero_mul]

private lemma measurable_cornerShiftSum {d : ℕ}
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (T : ℝ) :
    Measurable fun u ↦ ∑ I : Finset (Fin d), cornerProductKernel g I (u + cornerShiftVec d I T) :=
  Finset.measurable_sum _ fun I _ ↦ (measurable_cornerProductKernel g I).comp
    (measurable_id.add_const _)

private lemma integrable_cornerShiftSum {d : ℕ}
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (T : ℝ) :
    Integrable (fun u ↦ ∑ I : Finset (Fin d),
      cornerProductKernel g I (u + cornerShiftVec d I T)) volume :=
  integrable_finsetSum _ fun I _ ↦ (integrable_cornerProductKernel g I).comp_add_right _

private lemma integrable_prod_kernel {d : ℕ} (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    {f : Fin d → ℝ → ℝ} (hf_meas : ∀ j, Measurable (f j))
    (hfg : ∀ j, f j =ᵐ[volume] (TauCeti.W1p.gradient (g j) : ℝ → ℝ)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, f j (x j)) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, f j (x j)) volume :=
  ⟨Finset.measurable_prod _ fun j _ ↦ (hf_meas j).comp (PiLp.continuous_apply 2 _ j).measurable,
    integrable_piLp_prod fun j ↦ (TauCeti.W1p.integrable_gradient_w11 (g j)).congr (hfg j).symm⟩

/-- Almost-sure identification of `sampleBoxIntegral (idMovingAverageJoint d ν F) T l₀` with a
moving average over the sum of the `2^d` shifted corner kernels. -/
theorem sampleBoxIntegral_idMovingAverageJoint_ae_eq {d : ℕ} (hd : 1 ≤ d) {ν : Measure ℝ}
    [SigmaFinite ν] (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) {f : Fin d → ℝ → ℝ}
    (hf_meas : ∀ j : Fin d, Measurable (f j))
    (hfg : ∀ j : Fin d, f j =ᵐ[volume] (TauCeti.W1p.gradient (g j) : ℝ → ℝ))
    {T : ℝ} (hT : 0 ≤ T) (l₀ : EuclideanSpace ℝ (Fin d)) :
    sampleBoxIntegral (idMovingAverageJoint d ν fun x ↦ ∏ j : Fin d, f j (x j)) T l₀
      =ᵐ[(levyControlMeasure d ν).poissonLaw] idMovingAverage d ν (fun u ↦
        ∑ I : Finset (Fin d), cornerProductKernel g I (u + cornerShiftVec d I T)) l₀ := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∏ j : Fin d, f j (x j)
  let ℓ := levyControlMeasure d ν
  let μB : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (shiftedBox d T l₀)
  obtain ⟨hFm, hFi⟩ := integrable_prod_kernel g hf_meas hfg
  have hF_drift : shotNoiseDrift d ν F = 0 := by
    rw [shotNoiseDrift_def, show ∫ x, F x = 0 by
      change ∫ x, (fun u : Fin d → ℝ ↦ ∏ j, f j (u j))
        ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) = 0
      rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
        (fun u : Fin d → ℝ ↦ ∏ j, f j (u j)), volume_pi, integral_fintype_prod_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (by
        rw [integral_congr_ae (hfg ⟨0, hd⟩)]; exact TauCeti.W1p.integral_gradient_eq_zero _),
      zero_mul]
  have := isFiniteMeasure_shiftedBox T l₀
  let G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ≥0∞ := fun p ↦ ∫⁻ t, ‖p.2 * F (t - p.1)‖ₑ ∂μB
  have hG_meas : Measurable G := (measurable_snd.snd.mul (hFm.comp
    (measurable_fst.sub measurable_snd.fst))).eNorm.lintegral_prod_left'
  have hG_fin : ∫⁻ p, G p ∂ℓ < ⊤ := by
    have h_inner (t : EuclideanSpace ℝ (Fin d)) :
        ∫⁻ p, ‖p.2 * F (t - p.1)‖ₑ ∂ℓ = (∫⁻ u, ‖F u‖ₑ) * ∫⁻ y, ‖y‖ₑ ∂ν := by
      have hmp := (Measure.measurePreserving_sub_left
        (volume : Measure (EuclideanSpace ℝ (Fin d))) t).prod (.id ν)
      have hm_q : Measurable fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖F q.1‖ₑ * ‖q.2‖ₑ :=
        (hFm.comp measurable_fst).eNorm.mul measurable_snd.eNorm
      have h_eq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖p.2 * F (t - p.1)‖ₑ) = fun p ↦
          (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖F q.1‖ₑ * ‖q.2‖ₑ)
            ((Prod.map (fun s ↦ t - s) id) p) := funext fun ⟨s, y⟩ ↦ by simp [eNorm_mul, mul_comm]
      dsimp only [ℓ]; rw [levyControlMeasure_def, h_eq, hmp.lintegral_comp hm_q,
        lintegral_prod_mul hFm.eNorm.aemeasurable measurable_eNorm.aemeasurable]
    rw [lintegral_lintegral_swap (measurable_fst.snd.mul (hFm.comp
      (measurable_snd.sub measurable_fst.fst))).eNorm.aemeasurable]
    simp_rw [h_inner, lintegral_const]; exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hFi.2
      (hν1.mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun _ ↦ by simp)).2)
      (measure_lt_top μB Set.univ)
  filter_upwards [ae_totalMeasureKernel_eq ℓ, ae_lt_top (Measure.measurable_lintegral hG_meas)
      ((lintegral_lintegral_poissonLaw ℓ hG_meas).trans_lt hG_fin).ne,
    idMovingAverage_ae_eq_shotNoise (measurable_cornerShiftSum g T)
      (integrable_cornerShiftSum g T) hν1 l₀] with θ hθ_ker hθ_fin hθ_ima
  rw [hθ_ima, sum_shotNoiseDrift_cornerShift_eq_zero hd ν g T, sub_zero]
  have : SFinite θ := hθ_ker ▸ inferInstance
  let Kq : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun q ↦ q.2.2 * F (q.1 - q.2.1)
  have hm_prod : Measurable Kq :=
    measurable_snd.snd.mul (hFm.comp (measurable_fst.sub measurable_snd.fst))
  have h_prod_int : Integrable Kq (μB.prod θ) := ⟨hm_prod.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_prod_symm _ hm_prod.eNorm.aemeasurable]; exact hθ_fin⟩
  have hae_t : ∀ᵐ t ∂μB, idMovingAverageJoint d ν F t θ = ∫ p, p.2 * F (t - p.1) ∂θ := by
    filter_upwards [h_prod_int.prod_right_ae] with t ht
    rw [idMovingAverageJoint_apply, hF_drift, sub_zero]
    exact giryKernelInt_eq_integral ℓ hθ_ker
      (measurable_snd.mul (hFm.comp (measurable_const.sub measurable_fst))) ht
  rw [sampleBoxIntegral_apply]; change (∫ t, idMovingAverageJoint d ν F t θ ∂μB) = _
  rw [integral_congr_ae hae_t, integral_integral_swap h_prod_int]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [F]; simp_rw [PiLp.sub_apply]
  rw [integral_const_mul, integral_shiftedBox_prod_eq_sum_cornerProductKernel hT g hfg l₀ p.1]

/-! ### Telescoping decoupling and Repaired Theorem 2 (`\label{thm:LTMAd}`) -/

private lemma norm_prod_one_add_sub_one_le {α : Type*} (S : Finset α) {u : α → ℂ}
    (hu : ∀ a ∈ S, ‖1 + u a‖ = 1) : ‖∏ a ∈ S, (1 + u a) - 1‖ ≤ ∑ a ∈ S, ‖u a‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hus : ∀ b ∈ s, ‖1 + u b‖ = 1 := fun b hb ↦ hu b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, show (1 + u a) * (∏ b ∈ s, (1 + u b)) - 1 =
      (1 + u a) * ((∏ b ∈ s, (1 + u b)) - 1) + u a by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hu a (Finset.mem_insert_self a s), one_mul, add_comm ‖u a‖]
    exact add_le_add (ih hus) le_rfl

private lemma norm_prod_one_add_sub_sum_le {α : Type*} [DecidableEq α] (S : Finset α)
    {u : α → ℂ} (hu : ∀ a ∈ S, ‖1 + u a‖ = 1) :
    ‖(∏ a ∈ S, (1 + u a) - 1) - ∑ a ∈ S, u a‖ ≤
      ∑ a ∈ S, ∑ b ∈ S, if a ≠ b then ‖u a‖ * ‖u b‖ else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hus : ∀ b ∈ s, ‖1 + u b‖ = 1 := fun b hb ↦ hu b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, show ((1 + u a) * (∏ b ∈ s, (1 + u b)) - 1) -
      (u a + ∑ b ∈ s, u b) = ((∏ b ∈ s, (1 + u b) - 1) - ∑ b ∈ s, u b) +
        u a * ((∏ b ∈ s, (1 + u b)) - 1) by ring]
    have h_step : ‖(∏ b ∈ s, (1 + u b) - 1) - ∑ b ∈ s, u b‖ +
        ‖u a * ((∏ b ∈ s, (1 + u b)) - 1)‖ ≤
        (∑ b ∈ s, ∑ c ∈ s, if b ≠ c then ‖u b‖ * ‖u c‖ else 0) + ∑ b ∈ s, ‖u a‖ * ‖u b‖ :=
      add_le_add (ih hus) (by rw [norm_mul, ← Finset.mul_sum]; exact
        mul_le_mul_of_nonneg_left (norm_prod_one_add_sub_one_le s hus) (norm_nonneg _))
    have h_rhs : (∑ x ∈ insert a s, ∑ y ∈ insert a s, if x ≠ y then ‖u x‖ * ‖u y‖ else 0) =
        (∑ b ∈ s, ∑ c ∈ s, if b ≠ c then ‖u b‖ * ‖u c‖ else 0) +
          (∑ b ∈ s, ‖u a‖ * ‖u b‖) + ∑ b ∈ s, ‖u b‖ * ‖u a‖ := by
      rw [Finset.sum_insert ha]; simp_rw [Finset.sum_insert ha]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd rfl h, zero_add,
        show (∑ b ∈ s, if a ≠ b then ‖u a‖ * ‖u b‖ else 0) = ∑ b ∈ s, ‖u a‖ * ‖u b‖ from
          Finset.sum_congr rfl fun b hb ↦ by simp [(ne_of_mem_of_not_mem hb ha).symm],
        Finset.sum_add_distrib,
        show (∑ b ∈ s, if b ≠ a then ‖u b‖ * ‖u a‖ else 0) = ∑ b ∈ s, ‖u b‖ * ‖u a‖ from
          Finset.sum_congr rfl fun b hb ↦ by simp [ne_of_mem_of_not_mem hb ha]]
      ring
    linarith [norm_add_le ((∏ b ∈ s, (1 + u b) - 1) - ∑ b ∈ s, u b)
      (u a * ((∏ b ∈ s, (1 + u b)) - 1)), Finset.sum_nonneg fun b (_ : b ∈ s) ↦
        mul_nonneg (norm_nonneg (u b)) (norm_nonneg (u a))]

private lemma measurable_cornerLimitField_vec {d m : ℕ} (ν : Measure ℝ) [SigmaFinite ν]
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (l : Fin m → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun θ : Finset (Fin d) → Measure (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      WithLp.toLp 2 fun r : Fin m ↦ cornerLimitField d ν g (l r) θ) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun r ↦ by
    simp_rw [funext fun θ ↦ cornerLimitField_apply d ν g (l r) θ]
    exact Finset.measurable_sum _ fun I _ ↦ by
      simp_rw [funext fun θI ↦ idMovingAverage_apply d ν (cornerProductKernel g I) (l r) θI]
      exact ((measurable_poissonIntegral _ _).add_const _).comp (measurable_pi_apply I))

/-- **Joint characteristic function of `cornerLimitField`** on `cornerLimitMeasure d ν`. -/
theorem charFun_cornerLimitField {d m : ℕ} (hd : 1 ≤ d) {ν : Measure ℝ} [SigmaFinite ν]
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    (l : Fin m → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m)) :
    charFun ((cornerLimitMeasure d ν).map
        (fun θ ↦ WithLp.toLp 2 fun r : Fin m ↦ cornerLimitField d ν g (l r) θ)) z =
      Complex.exp (∑ I : Finset (Fin d), ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
        (Complex.exp (Complex.I * (p.2 : ℂ) * ((∑ r : Fin m, z r *
          cornerProductKernel g I (l r - p.1)) : ℂ)) - 1) ∂(levyControlMeasure d ν)) := by
  rw [charFun_apply, integral_map (measurable_cornerLimitField_vec ν g l).aemeasurable
    (by fun_prop), cornerLimitMeasure_def]
  simp_rw [fun θ ↦ show Complex.exp (⟪WithLp.toLp 2 fun r : Fin m ↦ cornerLimitField d ν g (l r)
      θ, z⟫ * Complex.I) = ∏ I : Finset (Fin d), Complex.exp (Complex.I * ∑ r : Fin m,
        (z r : ℂ) * (idMovingAverage d ν (cornerProductKernel g I) (l r) (θ I) : ℂ)) by
    rw [cexp_inner_toLp, ← Complex.exp_sum]; congr 1
    simp only [cornerLimitField_apply, Complex.ofReal_sum, Finset.mul_sum]; rw [Finset.sum_comm]]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun I θI ↦ Complex.exp (Complex.I *
    ∑ r : Fin m, (z r : ℂ) * (idMovingAverage d ν (cornerProductKernel g I) (l r) θI : ℂ)))]
  have h_char (I : Finset (Fin d)) : (∫ θI, Complex.exp (Complex.I * ∑ r : Fin m, (z r : ℂ) *
        (idMovingAverage d ν (cornerProductKernel g I) (l r) θI : ℂ))
        ∂(levyControlMeasure d ν).poissonLaw) = Complex.exp (-Complex.I * ∑ r : Fin m,
        (z r : ℂ) * (shotNoiseDrift d ν (cornerProductKernel g I) : ℂ) + ∫ p, (Complex.exp
        (Complex.I * (p.2 : ℂ) * ((∑ r : Fin m, z r * cornerProductKernel g I (l r - p.1)) : ℂ))
        - 1) ∂(levyControlMeasure d ν)) := by
    convert charFun_sum_idMovingAverage (fun _ : Fin m ↦ cornerProductKernel g I)
      (fun _ ↦ measurable_cornerProductKernel g I)
      (fun _ ↦ integrable_cornerProductKernel g I) hν1 l z using 3
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); simp only [Finset.mul_sum]; push_cast
    ring_nf
  simp_rw [h_char, ← Complex.exp_sum, Finset.sum_add_distrib]
  rw [show (∑ I : Finset (Fin d), -Complex.I * ∑ r : Fin m, (z r : ℂ) *
      (shotNoiseDrift d ν (cornerProductKernel g I) : ℂ)) = 0 by
    simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum,
      ← Complex.ofReal_sum, sum_shotNoiseDrift_cornerProductKernel_eq_zero hd ν g]; simp,
    zero_add]

private def cornerLinearForm {d m : ℕ} (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    (I : Finset (Fin d)) (l : Fin m → EuclideanSpace ℝ (Fin d)) (z : Fin m → ℝ)
    (T : ℝ) (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ r : Fin m, z r * cornerProductKernel g I (l r - s + cornerShiftVec d I T)

private def cornerExpPerturb {d m : ℕ} (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    (I : Finset (Fin d)) (l : Fin m → EuclideanSpace ℝ (Fin d)) (z : Fin m → ℝ)
    (T : ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℂ :=
  Complex.exp (Complex.I * (p.2 : ℂ) * (cornerLinearForm g I l z T p.1 : ℂ)) - 1

private lemma measurePreserving_addRight_levy {d : ℕ} (ν : Measure ℝ) [SFinite ν]
    (v : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving ((MeasurableEquiv.addRight v).prodCongr (MeasurableEquiv.refl ℝ))
      (levyControlMeasure d ν) (levyControlMeasure d ν) := by
  rw [levyControlMeasure_def]; exact (measurePreserving_add_right volume _).prod (.id ν)

private lemma integrable_abs_mul_sum_shift {d m : ℕ} {ν : Measure ℝ}
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (K : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (hKm : ∀ r, Measurable (K r)) (hK1 : ∀ r, Integrable (K r) volume)
    (l : Fin m → EuclideanSpace ℝ (Fin d)) (z : Fin m → ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      |p.2| * |∑ r : Fin m, z r * K r (l r - p.1)|) (levyControlMeasure d ν) :=
  (integrable_finsetSum Finset.univ fun r _ ↦ ((shiftKernel_integrable (hK1 r) hν1 (l r)).congr
      (ae_of_all _ fun p ↦ shiftKernel_apply _ _ p)).norm.const_mul |z r|).mono'
    ((continuous_abs.measurable.comp measurable_snd).mul (continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun r _ ↦ measurable_const.mul
        ((hKm r).comp (measurable_const.sub measurable_fst))))).aestronglyMeasurable
    (ae_of_all _ fun ⟨s, y⟩ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact abs_mul_sum_le y z fun r ↦ K r (l r - s))

private lemma measurable_cornerExpPerturb {d m : ℕ}
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (I : Finset (Fin d))
    (l : Fin m → EuclideanSpace ℝ (Fin d)) (z : Fin m → ℝ) (T : ℝ) :
    Measurable (cornerExpPerturb g I l z T) :=
  ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd)).mul
    (Complex.continuous_ofReal.measurable.comp ((Finset.measurable_sum _ fun _r _ ↦
      measurable_const.mul ((measurable_cornerProductKernel g I).comp ((measurable_const.sub
        measurable_id).add_const _))).comp measurable_fst))).cexp.sub measurable_const

private lemma cornerExpPerturb_shift_eq {d m : ℕ}
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) (I : Finset (Fin d))
    (l : Fin m → EuclideanSpace ℝ (Fin d)) (z : Fin m → ℝ) (T : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    cornerExpPerturb g I l z T (p.1 + cornerShiftVec d I T, p.2) =
      cornerExpPerturb g I l z 0 p := by
  simp only [cornerExpPerturb, cornerLinearForm, cornerShiftVec_zero, add_zero,
    sub_add_eq_sub_sub, sub_add_cancel]

private lemma tendsto_corner_cross_integral {d m : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    (l : Fin m → EuclideanSpace ℝ (Fin d)) (z : Fin m → ℝ) {I J : Finset (Fin d)} (hIJ : I ≠ J) :
    Tendsto (fun T : ℝ ↦ ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
        ‖cornerExpPerturb g I l z T p‖ * ‖cornerExpPerturb g J l z T p‖ ∂(levyControlMeasure d ν))
      atTop (𝓝 0) := by
  simp_rw [fun T : ℝ ↦ show (∫ p, ‖cornerExpPerturb g I l z T p‖ *
      ‖cornerExpPerturb g J l z T p‖ ∂(levyControlMeasure d ν)) = ∫ p,
      ‖cornerExpPerturb g I l z 0 p‖ * ‖cornerExpPerturb g J l z T
        (p.1 + cornerShiftVec d I T, p.2)‖ ∂(levyControlMeasure d ν) by
    rw [← (measurePreserving_addRight_levy ν (cornerShiftVec d I T)).integral_comp' (g := fun p ↦
      ‖cornerExpPerturb g I l z T p‖ * ‖cornerExpPerturb g J l z T p‖)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      change ‖cornerExpPerturb g I l z T (p.1 + cornerShiftVec d I T, p.2)‖ * _ = _
      rw [cornerExpPerturb_shift_eq]; rfl)]
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, ¬(j₀ ∈ I ↔ j₀ ∈ J) := by
    by_contra h; push Not at h; exact hIJ (Finset.ext h)
  let Bnd (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ := 2 * (|p.2| * |cornerLinearForm g I l z 0 p.1|)
  have h_pt (p : EuclideanSpace ℝ (Fin d) × ℝ) : Tendsto (fun T : ℝ ↦
      ‖cornerExpPerturb g I l z 0 p‖ * ‖cornerExpPerturb g J l z T
        (p.1 + cornerShiftVec d I T, p.2)‖) atTop (𝓝 0) := by
    have hAJ : Tendsto (fun T : ℝ ↦
        cornerLinearForm g J l z T (p.1 + cornerShiftVec d I T)) atTop (𝓝 0) := by
      simpa only [cornerLinearForm, Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (a := fun _ ↦ (0 : ℝ)) fun r _ ↦ by
          let L (j : Fin d) : ℝ :=
            if (j ∈ I ↔ j ∈ J) then TauCeti.W1p.wholeLineEval (g j) ((l r) j - p.1 j) else 0
          have hj (j : Fin d) : Tendsto (fun T : ℝ ↦ TauCeti.W1p.wholeLineEval (g j)
              ((l r - (p.1 + cornerShiftVec d I T) + cornerShiftVec d J T) j)) atTop
              (𝓝 (L j)) := by
            by_cases hI : j ∈ I <;> by_cases hJ : j ∈ J <;> simp only [L, hI, hJ, iff_true,
              iff_false, not_true_eq_false, ↓reduceIte, PiLp.add_apply, PiLp.sub_apply,
              cornerShiftVec_apply, add_zero]
            · exact tendsto_const_nhds.congr fun _ ↦ congrArg _ (by ring)
            · exact (TauCeti.W1p.tendsto_wholeLineEval_atBot (g j)).comp (tendsto_atBot.mpr
                fun b ↦ eventually_atTop.mpr ⟨(l r) j - p.1 j - b, fun _ _ ↦ by linarith⟩)
            · exact (TauCeti.W1p.tendsto_wholeLineEval_atTop (g j)).comp (tendsto_atTop.mpr
                fun b ↦ eventually_atTop.mpr ⟨b - ((l r) j - p.1 j), fun _ _ ↦ by linarith⟩)
            · exact tendsto_const_nhds
          simpa only [cornerProductKernel_apply, mul_assoc, Finset.prod_eq_zero
            (Finset.mem_univ j₀) (by simp [L, hj₀] : L j₀ = 0), mul_zero] using
            (tendsto_finsetProd Finset.univ fun j _ ↦ hj j).const_mul
              (z r * (-1 : ℝ) ^ (d - J.card))
    simpa only [cornerExpPerturb, Function.comp_def, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := ‖cornerExpPerturb g I l z 0 p‖)).mul
        ((Complex.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds
          (x := Complex.I * (p.2 : ℂ))).mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hAJ))).sub_const 1).norm
  conv_rhs => rw [← MeasureTheory.integral_zero (G := ℝ) (μ := levyControlMeasure d ν)]
  refine tendsto_integral_filter_of_dominated_convergence Bnd
    (Eventually.of_forall fun T ↦ ((measurable_cornerExpPerturb g I l z 0).norm.mul
      (((measurable_cornerExpPerturb g J l z T).comp
        ((measurable_fst.add_const _).prodMk measurable_snd)).norm)).aestronglyMeasurable)
    (Eventually.of_forall fun T ↦ ae_of_all _ fun ⟨s, y⟩ ↦ by
      dsimp only; rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      refine (mul_le_mul (b := |y| * |cornerLinearForm g I l z 0 s|) (d := 2) ?_ ?_
        (norm_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
        (by dsimp only [Bnd]; ring)
      · dsimp only [cornerExpPerturb]; exact norm_exp_I_mul_sub_one_le_mul y _
      · dsimp only [cornerExpPerturb]
        exact (norm_sub_le _ _).trans (by rw [norm_exp_I_mul_real, norm_one]; norm_num))
    (((integrable_abs_mul_sum_shift hν1 (fun _ ↦ cornerProductKernel g I)
      (fun _ ↦ measurable_cornerProductKernel g I) (fun _ ↦ integrable_cornerProductKernel g I)
      l z).const_mul 2).congr (ae_of_all _ fun ⟨s, y⟩ ↦ by simp [Bnd, cornerLinearForm]))
    (ae_of_all _ h_pt)

private lemma tendsto_integral_prod_cornerExpPerturb {d m : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1)
    (l : Fin m → EuclideanSpace ℝ (Fin d)) (z : Fin m → ℝ) :
    Tendsto (fun T : ℝ ↦ ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
        ((∏ I : Finset (Fin d), (1 + cornerExpPerturb g I l z T p)) - 1)
        ∂(levyControlMeasure d ν))
      atTop (𝓝 (∑ I : Finset (Fin d), ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
        cornerExpPerturb g I l z 0 p ∂(levyControlMeasure d ν))) := by
  have h_ep (T : ℝ) (I : Finset (Fin d)) :
      Integrable (cornerExpPerturb g I l z T) (levyControlMeasure d ν) :=
    (integrable_abs_mul_sum_shift hν1 (fun _ s ↦ cornerProductKernel g I
        (s + cornerShiftVec d I T)) (fun _ ↦ (measurable_cornerProductKernel g I).comp
        (measurable_id.add_const _)) (fun _ ↦ (integrable_cornerProductKernel g I).comp_add_right
        _) l z).mono' (measurable_cornerExpPerturb g I l z T).aestronglyMeasurable
      (ae_of_all _ fun ⟨s, y⟩ ↦ by
        dsimp only [cornerExpPerturb, cornerLinearForm]; exact norm_exp_I_mul_sub_one_le_mul y _)
  have h_prod_int (T : ℝ) : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (∏ I : Finset (Fin d), (1 + cornerExpPerturb g I l z T p)) - 1)
      (levyControlMeasure d ν) :=
    (integrable_finsetSum Finset.univ fun I _ ↦ (h_ep T I).norm).mono'
      ((Finset.measurable_prod _ fun I _ ↦ measurable_const.add
        (measurable_cornerExpPerturb g I l z T)).sub measurable_const).aestronglyMeasurable
      (ae_of_all _ fun p ↦ norm_prod_one_add_sub_one_le Finset.univ fun I _ ↦ by
        dsimp only [cornerExpPerturb]; rw [add_sub_cancel, norm_exp_I_mul_real])
  have h_bnd_tend : Tendsto (fun T ↦ ∑ I : Finset (Fin d), ∑ J : Finset (Fin d),
      if I ≠ J then ∫ p, ‖cornerExpPerturb g I l z T p‖ * ‖cornerExpPerturb g J l z T p‖
        ∂(levyControlMeasure d ν) else 0) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (a := fun _ ↦ (0 : ℝ))
      fun I _ ↦ by
        simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
          (a := fun _ ↦ (0 : ℝ)) fun J _ ↦ by
            by_cases hIJ : I = J
            · simp [hIJ]
            · simpa only [hIJ, ne_eq, not_false_eq_true, ↓reduceIte] using
                tendsto_corner_cross_integral hν1 g l z hIJ
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h_bnd_tend (fun _ ↦ norm_nonneg _) fun T ↦ ?_)
  have h_sum_eq : (∑ I : Finset (Fin d), ∫ p, cornerExpPerturb g I l z 0 p
      ∂(levyControlMeasure d ν)) = ∫ p, (∑ I : Finset (Fin d), cornerExpPerturb g I l z T p)
      ∂(levyControlMeasure d ν) := by
    rw [integral_finsetSum _ fun I _ ↦ h_ep T I]; refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← (measurePreserving_addRight_levy ν (cornerShiftVec d I T)).integral_comp'
      (g := cornerExpPerturb g I l z T)]
    exact (integral_congr_ae (ae_of_all _ fun p ↦ cornerExpPerturb_shift_eq g I l z T p)).symm
  rw [h_sum_eq, ← integral_sub (h_prod_int T) (integrable_finsetSum _ fun I _ ↦ h_ep T I)]
  have h_cross_int (I J : Finset (Fin d)) : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      if I ≠ J then ‖cornerExpPerturb g I l z T p‖ * ‖cornerExpPerturb g J l z T p‖ else 0)
      (levyControlMeasure d ν) := by
    by_cases hIJ : I = J
    · simp [hIJ]
    · simp only [hIJ, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ((h_ep T I).norm.const_mul 2).mono' ((h_ep T I).1.norm.mul (h_ep T J).1.norm)
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm 2]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
            rw [norm_exp_I_mul_real, norm_one]; norm_num)) (norm_nonneg _))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono ((h_prod_int T).sub
    (integrable_finsetSum _ fun I _ ↦ h_ep T I)).norm (integrable_finsetSum _ fun I _ ↦
    integrable_finsetSum _ fun J _ ↦ h_cross_int I J) fun p ↦ norm_prod_one_add_sub_sum_le
      Finset.univ fun I _ ↦ by
        dsimp only [cornerExpPerturb]; rw [add_sub_cancel, norm_exp_I_mul_real]).trans_eq ?_)
  rw [integral_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun J _ ↦ h_cross_int I J]
  exact Finset.sum_congr rfl fun I _ ↦ (integral_finsetSum _ fun J _ ↦ h_cross_int I J).trans
    (Finset.sum_congr rfl fun J _ ↦ by by_cases hIJ : I = J <;> simp [hIJ])

/-- **Multi-dimensional hyperuniform sample-box limit theorem** (`\label{thm:LTMAd}`, repaired
multi-corner limit): for any jointly measurable field `X` whose FDDs match the `d`-dimensional
infinitely divisible moving average with product kernel `∏ j, f j (x j)` (`f j =ᵐ g_j'`,
`g_j ∈ W^{1,1}(ℝ)`, `d ≥ 1`, `∫ |y| ν(dy) < ∞`), the FDDs of `{sampleBoxIntegral X T l}`
converge weakly as `T → +∞` to those of `cornerLimitField d ν g l` under `cornerLimitMeasure d ν`.
-/
theorem tendstoInDistribution_sampleBoxIntegral {d : ℕ} (hd : 1 ≤ d) {ν : Measure ℝ}
    [SigmaFinite ν] (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1) {f : Fin d → ℝ → ℝ}
    (hf_meas : ∀ j : Fin d, Measurable (f j))
    (hfg : ∀ j : Fin d, f j =ᵐ[volume] (TauCeti.W1p.gradient (g j) : ℝ → ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hX_meas : Measurable (Function.uncurry X))
    (hX_fdd : ∀ (k : ℕ) (t : Fin k → EuclideanSpace ℝ (Fin d)),
      IdentDistrib (fun ω i ↦ X (t i) ω)
        (fun θ i ↦ idMovingAverage d ν (fun x ↦ ∏ j : Fin d, f j (x j)) (t i) θ)
        P (levyControlMeasure d ν).poissonLaw)
    {m : ℕ} (l : Fin m → EuclideanSpace ℝ (Fin d)) :
    TendstoInDistribution (fun (T : ℝ) (ω : Ω) (i : Fin m) ↦ sampleBoxIntegral X T (l i) ω)
      atTop (fun (θ : Finset (Fin d) → Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (i : Fin m) ↦
        cornerLimitField d ν g (l i) θ) (fun _ : ℝ ↦ P) (cornerLimitMeasure d ν) := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∏ j : Fin d, f j (x j)
  obtain ⟨hF_meas, hF_int⟩ := integrable_prod_kernel g hf_meas hfg
  let SX (T : ℝ) (ω : Ω) := WithLp.toLp 2 fun r : Fin m ↦ sampleBoxIntegral X T (l r) ω
  have hSX_m (T : ℝ) : Measurable (SX T) := (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)
    ).measurable.comp (measurable_pi_iff.mpr fun r ↦ measurable_sampleBoxIntegral hX_meas T (l r))
  refine (TendstoInDistribution.of_tendsto_charFun_filter (fun T ↦ (hSX_m T).aemeasurable)
      (measurable_cornerLimitField_vec ν g l).aemeasurable fun z ↦ ?_).continuous_comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))
  rw [charFun_cornerLimitField hd hν1 g l z]
  have h_ev : ∀ᶠ T : ℝ in atTop,
      charFun (P.map (SX T)) z = Complex.exp (∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
        ((∏ I : Finset (Fin d), (1 + cornerExpPerturb g I l z T p)) - 1)
        ∂(levyControlMeasure d ν)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    let HT : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
      ∑ I : Finset (Fin d), cornerProductKernel g I (u + cornerShiftVec d I T)
    have hid_ima := (identDistrib_sampleBoxIntegral_of_fdd hF_meas hF_int hν1 hX_meas hX_fdd T l
      ).trans (IdentDistrib.of_ae_eq (measurable_pi_iff.mpr fun r ↦ measurable_sampleBoxIntegral
        (measurable_idMovingAverageJoint hF_meas) T (l r)).aemeasurable ((ae_all_iff.mpr fun r ↦
          sampleBoxIntegral_idMovingAverageJoint_ae_eq hd hν1 g hf_meas hfg hT (l r)).mono
        fun _ hθ ↦ funext hθ))
    have h_cf_eq : charFun (P.map (SX T)) z = ∫ θ, Complex.exp (Complex.I * ∑ r : Fin m,
        (z r : ℂ) * (idMovingAverage d ν HT (l r) θ : ℂ))
        ∂(levyControlMeasure d ν).poissonLaw := by
      rw [charFun_apply, integral_map (hSX_m T).aemeasurable (by fun_prop)]; dsimp only [SX]
      simp_rw [cexp_inner_toLp]
      exact (hid_ima.comp (Continuous.measurable (by fun_prop : Continuous fun v : Fin m → ℝ ↦
        Complex.exp (Complex.I * ∑ r : Fin m, (z r : ℂ) * (v r : ℂ))))).integral_eq
    rw [h_cf_eq, charFun_sum_idMovingAverage (fun _ ↦ HT)
        (fun _ ↦ measurable_cornerShiftSum g T) (fun _ ↦ integrable_cornerShiftSum g T) hν1 l z,
      sum_shotNoiseDrift_cornerShift_eq_zero hd ν g T]
    simp only [Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, zero_add]
    congr 1; refine integral_congr_ae (ae_of_all _ fun ⟨s, y⟩ ↦ ?_)
    simp_rw [cornerExpPerturb, add_sub_cancel, ← Complex.exp_sum]; congr 2
    simp only [cornerLinearForm, HT, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring
  refine (Complex.continuous_exp.continuousAt.tendsto.comp ?_).congr'
    (h_ev.mono fun _ h ↦ h.symm)
  simpa [cornerExpPerturb, cornerLinearForm] using
    tendsto_integral_prod_cornerExpPerturb hν1 g l z

end Papers.arxiv_2407_06806
