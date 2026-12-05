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

public import Papers.arxiv_2407_06806.PoissonPrelims

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Shot-Noise Representation, Characteristic Functions, and Stationarity

Formalization of the sufficient $L^1$ conditions (`\eqref{eqf}`, `\eqref{eqNu}`), the simplified
multivariate characteristic function (`\eqref{eqCharfX(t)}`), the shot-noise representation
(`\eqref{eqX(t)SN}`), integrability and almost-sure identification with the jointly measurable
modification `idMovingAverageJoint` / `idMovingAverageRealJoint`, and strict stationarity for
`arXiv:2407.06806`.

## Main declarations

* Sufficient $L^1$ conditions (without compact-support restrictions):
  `integrable_abs_implies_rajputRosinski`, `integrable_abs_implies_rajputRosinskiReal`.
* Characteristic functions (`\eqref{eqCharfX(t)}`) and finite linear combinations:
  `charFun_idMovingAverage`, `charFun_idMovingAverageReal`,
  `charFun_sum_idMovingAverage`, `charFun_sum_idMovingAverageReal`.
* Shot-noise representations (`\eqref{eqX(t)SN}`):
  `idMovingAverage_ae_eq_shotNoise`, `idMovingAverageReal_ae_eq_shotNoise`.
* Joint modification agreement and $L^1$ integrability:
  `idMovingAverageJoint_ae_eq`, `idMovingAverageRealJoint_ae_eq`,
  `integrable_idMovingAverage`, `integrable_idMovingAverageReal`,
  `integrable_idMovingAverageJoint`, `integrable_idMovingAverageRealJoint`.
* Strict stationarity of finite-dimensional distributions:
  `identDistrib_idMovingAverage`, `identDistrib_idMovingAverageReal`,
  `identDistrib_idMovingAverageJoint`, `identDistrib_idMovingAverageRealJoint`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2407_06806

/-! ### Private box-integral helpers -/

section BoxHelpers

private def boxIntegral (ν : Measure ℝ) (a b : ℝ) : ℝ :=
  ∫ x in {x : ℝ | a ≤ |x| ∧ |x| ≤ b}, x ∂ν

private lemma measurable_boxIntegral_of_antitone_monotone {ν : Measure ℝ}
    (hy_int : Integrable (fun y : ℝ ↦ y) ν) {a b : ℝ → ℝ} (ha : Antitone a) (hb : Monotone b) :
    Measurable fun r : ℝ ↦ boxIntegral ν (a r) (b r) := by
  have hsplit : (fun r ↦ boxIntegral ν (a r) (b r)) =
      (fun r ↦ ∫ x in {x : ℝ | a r ≤ |x| ∧ |x| ≤ b r}, max x 0 ∂ν) -
        (fun r ↦ ∫ x in {x : ℝ | a r ≤ |x| ∧ |x| ≤ b r}, max (-x) 0 ∂ν) := funext fun r ↦ by
    dsimp only [boxIntegral, Pi.sub_apply]
    rw [← integral_sub hy_int.pos_part.integrableOn hy_int.neg_part.integrableOn]
    exact setIntegral_congr_fun
      ((measurableSet_le measurable_const continuous_abs.measurable).inter
        (measurableSet_le continuous_abs.measurable measurable_const))
      fun x _ ↦ (max_zero_sub_max_neg_zero_eq_self x).symm
  have hmono {g : ℝ → ℝ} (hg : Integrable g ν) (hnn : ∀ x, 0 ≤ g x) :
      Monotone fun r ↦ ∫ x in {x : ℝ | a r ≤ |x| ∧ |x| ≤ b r}, g x ∂ν := fun _ _ hle ↦
    setIntegral_mono_set hg.integrableOn (ae_of_all _ hnn)
      (Eventually.of_forall fun _ hx ↦ ⟨(ha hle).trans hx.1, hx.2.trans (hb hle)⟩)
  rw [hsplit]; exact (hmono hy_int.pos_part (fun _ ↦ le_max_right _ _)).measurable.sub
    (hmono hy_int.neg_part (fun _ ↦ le_max_right _ _)).measurable

private lemma measurable_boxIntegral_of_monotone_antitone {ν : Measure ℝ}
    (hy_int : Integrable (fun y : ℝ ↦ y) ν) {a b : ℝ → ℝ} (ha : Monotone a) (hb : Antitone b) :
    Measurable fun r : ℝ ↦ boxIntegral ν (a r) (b r) := by
  rw [show (fun r ↦ boxIntegral ν (a r) (b r)) = fun r ↦ boxIntegral ν (a (-(-r))) (b (-(-r)))
    from by simp]
  exact (measurable_boxIntegral_of_antitone_monotone hy_int (fun _ _ h ↦ ha (neg_le_neg h))
    (fun _ _ h ↦ hb (neg_le_neg h))).comp measurable_neg

end BoxHelpers

/-! ### Sufficient $L^1$ conditions (`\eqref{eqf}`, `\eqref{eqNu}`) -/

section SufficientL1

private lemma integrable_abs_implies_rajputRosinski_gen {E : Type*} [AddGroup E]
    [MeasurableSpace E] [MeasurableAdd E] [MeasurableNeg E] {μE : Measure E}
    [μE.IsAddLeftInvariant] [μE.IsNegInvariant] {ν : Measure ℝ} {f : E → ℝ}
    (hf_meas : Measurable f) (hf1 : Integrable f μE) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) :
    Integrable (fun s : E ↦
      if f s = 0 then 0 else
        |f s| * |(∫ x in {x : ℝ | 1 ≤ |x| ∧ |x| ≤ |f s|⁻¹}, x ∂ν) -
          (∫ x in {x : ℝ | |f s|⁻¹ ≤ |x| ∧ |x| ≤ 1}, x ∂ν)|) μE ∧
    ((∫⁻ s : E, ν {x : ℝ | 1 ≤ |f s| * |x|} ∂μE) < ⊤) ∧
    ((∫⁻ s : E,
      if f s = 0 then 0 else
        ENNReal.ofReal (|f s| ^ 2) *
          ∫⁻ x in {x : ℝ | |x| * |f s| < 1}, ENNReal.ofReal (x ^ 2) ∂ν ∂μE) < ⊤) ∧
    ∀ t : E, IsPoissonIntegrable (fun p : E × ℝ ↦ p.2 * f (t - p.1)) (μE.prod ν) := by
  have hy_int : Integrable (fun y : ℝ ↦ y) ν :=
    hν1.mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun _ ↦ by simp)
  have hI : Integrable (fun s : E ↦
      if f s = 0 then 0 else
        |f s| * |(∫ x in {x : ℝ | 1 ≤ |x| ∧ |x| ≤ |f s|⁻¹}, x ∂ν) -
          (∫ x in {x : ℝ | |f s|⁻¹ ≤ |x| ∧ |x| ≤ 1}, x ∂ν)|) μE := by
    change Integrable (fun s : E ↦
      if f s = 0 then 0 else
        |f s| * |boxIntegral ν 1 |f s|⁻¹ - boxIntegral ν |f s|⁻¹ 1|) μE
    have hm_box : Measurable fun s : E ↦
        if f s = 0 then 0 else
          |f s| * |boxIntegral ν 1 |f s|⁻¹ - boxIntegral ν |f s|⁻¹ 1| :=
      Measurable.ite (hf_meas (measurableSet_singleton 0)) measurable_const
        ((continuous_abs.measurable.comp hf_meas).mul
          (((measurable_boxIntegral_of_antitone_monotone hy_int antitone_const monotone_id).comp
            (continuous_abs.measurable.comp hf_meas).inv).sub
            ((measurable_boxIntegral_of_monotone_antitone hy_int monotone_id antitone_const).comp
              (continuous_abs.measurable.comp hf_meas).inv)).norm)
    refine (hf1.norm.const_mul (2 * ∫ y : ℝ, |y| ∂ν)).mono' hm_box.aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    by_cases hfs : f s = 0
    · simp [hfs]
    · have hb (a b : ℝ) : |boxIntegral ν a b| ≤ ∫ y : ℝ, |y| ∂ν := by
        rw [← Real.norm_eq_abs]; exact (norm_integral_le_integral_norm _).trans
          (setIntegral_le_integral hν1 (ae_of_all _ fun _ ↦ abs_nonneg _))
      simp only [hfs, ↓reduceIte]
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)), Real.norm_eq_abs,
        mul_comm |f s|, two_mul]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _)))
        (abs_nonneg _)
  have hf1_fin : ∫⁻ s : E, ‖f s‖ₑ ∂μE < ⊤ := hf1.2
  have hν1_fin : ∫⁻ y : ℝ, ‖y‖ₑ ∂ν < ⊤ := hy_int.2
  have hprod_lt : (∫⁻ s : E, ‖f s‖ₑ ∂μE) * ∫⁻ y : ℝ, ‖y‖ₑ ∂ν < ⊤ :=
    ENNReal.mul_lt_top hf1_fin hν1_fin
  have hII : (∫⁻ s : E, ν {x : ℝ | 1 ≤ |f s| * |x|} ∂μE) < ⊤ := by
    have hpt (s : E) :
        ν {x : ℝ | 1 ≤ |f s| * |x|} ≤ ENNReal.ofReal |f s| * ∫⁻ y : ℝ, ‖y‖ₑ ∂ν := by
      have hm_s : MeasurableSet {x : ℝ | 1 ≤ |f s| * |x|} :=
        measurableSet_le measurable_const (measurable_const.mul continuous_abs.measurable)
      rw [← lintegral_indicator_one hm_s, ← lintegral_const_mul _ measurable_eNorm]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : 1 ≤ |f s| * |x|
      · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | 1 ≤ |f s| * |y|} from hx), Pi.one_apply,
          Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hx
      · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | 1 ≤ |f s| * |y|} from hx)]
        exact bot_le
    refine (lintegral_mono hpt).trans_lt ?_
    simp_rw [← Real.eNorm_eq_ofReal_abs]
    rw [lintegral_mul_const _ hf_meas.eNorm]
    exact hprod_lt
  have hIII : (∫⁻ s : E,
      if f s = 0 then 0 else
        ENNReal.ofReal (|f s| ^ 2) *
          ∫⁻ x in {x : ℝ | |x| * |f s| < 1}, ENNReal.ofReal (x ^ 2) ∂ν ∂μE) < ⊤ := by
    have hpt (s : E) : (if f s = 0 then 0 else ENNReal.ofReal (|f s| ^ 2) *
          ∫⁻ x in {x : ℝ | |x| * |f s| < 1}, ENNReal.ofReal (x ^ 2) ∂ν) ≤
        ENNReal.ofReal |f s| * ∫⁻ y : ℝ, ‖y‖ₑ ∂ν := by
      by_cases hfs : f s = 0
      · simp [hfs]
      · simp only [hfs, ↓reduceIte]
        have hm_s : MeasurableSet {x : ℝ | |x| * |f s| < 1} :=
          measurableSet_lt (continuous_abs.measurable.mul measurable_const) measurable_const
        rw [← lintegral_const_mul _ (continuous_pow 2).measurable.ennreal_ofReal,
          ← lintegral_indicator hm_s, ← lintegral_const_mul _ measurable_eNorm]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : |x| * |f s| < 1
        · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | |y| * |f s| < 1} from hx),
            ← ENNReal.ofReal_mul (sq_nonneg _), Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_mul (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs x, sq, sq]
          calc
            |f s| * |f s| * (|x| * |x|) = (|x| * |f s|) * (|f s| * |x|) := by ring
            _ ≤ 1 * (|f s| * |x|) :=
              mul_le_mul_of_nonneg_right hx.le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = |f s| * |x| := one_mul _
        · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | |y| * |f s| < 1} from hx)]
          exact bot_le
    refine (lintegral_mono hpt).trans_lt ?_
    simp_rw [← Real.eNorm_eq_ofReal_abs]
    rw [lintegral_mul_const _ hf_meas.eNorm]
    exact hprod_lt
  exact ⟨hI, hII, hIII, fun t ↦ isPoissonIntegrable_of_integrable
    (measurable_snd.mul (hf_meas.comp (measurable_fst.const_sub t)))
    (shiftKernel_integrable_gen hf1 hν1 t)⟩

/-- **Sufficient $L^1$ conditions in `ℝ^d`** (`\eqref{eqf}` + `\eqref{eqNu}`), without compact
support assumptions. -/
theorem integrable_abs_implies_rajputRosinski {d : ℕ} {ν : Measure ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) :
    rajputRosinskiCondI d ν f ∧ rajputRosinskiCondII d ν f ∧ rajputRosinskiCondIII d ν f ∧
      ∀ t : EuclideanSpace ℝ (Fin d),
        IsPoissonIntegrable (shiftKernel f t) (levyControlMeasure d ν) := by
  rw [rajputRosinskiCondI_def, rajputRosinskiCondII_def, rajputRosinskiCondIII_def,
    levyControlMeasure_def]
  simp only [show ∀ t, shiftKernel f t = fun p ↦ p.2 * f (t - p.1) from
    fun t ↦ funext (shiftKernel_apply f t)]
  exact integrable_abs_implies_rajputRosinski_gen hf_meas hf1 hν1

/-- **Sufficient $L^1$ conditions in `ℝ`** (`\eqref{eqf}` + `\eqref{eqNu}` for `d = 1`), without
compact support assumptions. -/
theorem integrable_abs_implies_rajputRosinskiReal {ν : Measure ℝ}
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) :
    rajputRosinskiCondIReal ν f ∧ rajputRosinskiCondIIReal ν f ∧ rajputRosinskiCondIIIReal ν f ∧
      ∀ t : ℝ, IsPoissonIntegrable (shiftKernelReal f t) (levyControlMeasureReal ν) := by
  rw [rajputRosinskiCondIReal_def, rajputRosinskiCondIIReal_def, rajputRosinskiCondIIIReal_def,
    levyControlMeasureReal_def]
  simp only [show ∀ t, shiftKernelReal f t = fun p ↦ p.2 * f (t - p.1) from
    fun t ↦ funext (shiftKernelReal_apply f t)]
  exact integrable_abs_implies_rajputRosinski_gen hf_meas hf1 hν1

end SufficientL1

/-! ### Characteristic functions (`\eqref{eqCharfX(t)}`) and shot-noise representation
(`\eqref{eqX(t)SN}`) -/

section CharFunAndShotNoise

private lemma charFun_sum_idMovingAverage_gen {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [MeasurableNeg E] {μE : Measure E} [SigmaFinite μE]
    [μE.IsAddLeftInvariant] [μE.IsNegInvariant] {ν : Measure ℝ} [SigmaFinite ν]
    (μ : Measure (E × ℝ)) [SigmaFinite μ] (hμ : μ = μE.prod ν) {m : ℕ} (f : Fin m → E → ℝ)
    (hf_meas : ∀ r, Measurable (f r)) (hf1 : ∀ r, Integrable (f r) μE)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (l : Fin m → E) (z : Fin m → ℝ) :
    ∫ θ, Complex.exp (Complex.I * ∑ r, (z r : ℂ) *
        ((poissonIntegral μ (fun p : E × ℝ ↦ p.2 * f r (l r - p.1)) θ +
          ∫ p : E × ℝ, p.2 * f r p.1 *
            (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f r p.1)) -
              ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂μ : ℝ) : ℂ)) ∂μ.poissonLaw =
      Complex.exp (-Complex.I * ∑ r, (z r : ℂ) *
          (((∫ s : E, f r s ∂μE) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν : ℝ) : ℂ) +
        ∫ p : E × ℝ,
          (Complex.exp (Complex.I * ∑ r, (z r : ℂ) * ((p.2 * f r (l r - p.1) : ℝ) : ℂ)) - 1)
            ∂μ) := by
  let k (r : Fin m) : E × ℝ → ℝ := fun p ↦ p.2 * f r (l r - p.1)
  have hk_meas (r : Fin m) : Measurable (k r) :=
    measurable_snd.mul ((hf_meas r).comp (measurable_fst.const_sub (l r)))
  have hk_int (r : Fin m) : Integrable (k r) μ :=
    hμ ▸ shiftKernel_integrable_gen (μE := μE) (hf1 r) hν1 (l r)
  have hk_pi (r : Fin m) : IsPoissonIntegrable (k r) μ :=
    isPoissonIntegrable_of_integrable (hk_meas r) (hk_int r)
  let b (r : Fin m) : ℝ := ∫ p : E × ℝ, p.2 * f r p.1 *
    (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f r p.1)) -
      ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂μ
  let a (r : Fin m) : ℝ := (∫ s : E, f r s ∂μE) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν
  have h1 : Integrable (fun p : E × ℝ ↦
      Complex.exp (Complex.I * ∑ r, (z r : ℂ) * (k r p : ℂ)) - 1) μ := by
    have hm_exp : Measurable fun p : E × ℝ ↦
        Complex.exp (Complex.I * ∑ r, (z r : ℂ) * (k r p : ℂ)) - 1 :=
      ((Finset.measurable_sum Finset.univ fun r _ ↦
        measurable_const.mul (hk_meas r).complex_ofReal).const_mul Complex.I).cexp.sub
        measurable_const
    refine (integrable_finsetSum Finset.univ fun r _ ↦
      (hk_int r).norm.const_mul |z r|).mono' hm_exp.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [show Complex.I * ∑ r, (z r : ℂ) * (k r p : ℂ) =
        Complex.I * ((1 : ℝ) : ℂ) * ((∑ r, z r * k r p : ℝ) : ℂ) by push_cast; ring]
    refine (norm_exp_I_mul_sub_one_le_mul 1 (∑ r, z r * k r p)).trans ?_
    rw [abs_one, one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [abs_mul, Real.norm_eq_abs]
  have h2_term (r : Fin m) : Integrable (fun p : E × ℝ ↦
      (z r : ℂ) * (({q | |k r q| ≤ 1}.indicator (k r) p : ℝ) : ℂ)) μ :=
    ((hk_int r).indicator (measurableSet_le (continuous_abs.measurable.comp (hk_meas r))
      measurable_const)).ofReal.const_mul _
  have h2 : Integrable (fun p : E × ℝ ↦
      Complex.I * ∑ r, (z r : ℂ) * (({q | |k r q| ≤ 1}.indicator (k r) p : ℝ) : ℂ)) μ :=
    (integrable_finsetSum Finset.univ fun r _ ↦ h2_term r).const_mul Complex.I
  rw [show (fun θ ↦ Complex.exp (Complex.I * ∑ r, (z r : ℂ) *
        ((poissonIntegral μ (k r) θ + b r : ℝ) : ℂ))) =
      fun θ ↦ Complex.exp (Complex.I * ∑ r, (z r : ℂ) * (b r : ℂ)) *
        Complex.exp (Complex.I * ∑ r, (z r : ℂ) * (poissonIntegral μ (k r) θ : ℂ)) from
      funext fun θ ↦ by
        simp only [Complex.ofReal_add, mul_add, Finset.sum_add_distrib, ← Complex.exp_add]
        congr 1; ring,
    integral_const_mul, integral_exp_I_sum_mul_poissonIntegral μ hk_pi z, ← Complex.exp_add]
  congr 1
  rw [integral_sub h1 h2, integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ h2_term r]
  have hsum_ba : (∑ r, (z r : ℂ) * (b r : ℂ)) -
      (∑ r, ∫ p : E × ℝ, (z r : ℂ) *
        (({q | |k r q| ≤ 1}.indicator (k r) p : ℝ) : ℂ) ∂μ) =
      - ∑ r, (z r : ℂ) * (a r : ℂ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, integral_complex_ofReal]
    have hshift : b r + a r = ∫ p : E × ℝ, {q | |k r q| ≤ 1}.indicator (k r) p ∂μ := by
      dsimp only [b, a, k]; rw [hμ]; exact drift_add_shotNoise_gen (hf_meas r) (hf1 r) hν1 (l r)
    rw [← mul_sub, ← Complex.ofReal_sub,
      show b r - ∫ p : E × ℝ, {q | |k r q| ≤ 1}.indicator (k r) p ∂μ = -a r by linarith]
    push_cast; ring
  calc
    Complex.I * ∑ r, (z r : ℂ) * (b r : ℂ) +
        (∫ p : E × ℝ, (Complex.exp (Complex.I * ∑ r, (z r : ℂ) * (k r p : ℂ)) - 1) ∂μ -
          Complex.I * ∑ r, ∫ p : E × ℝ, (z r : ℂ) *
            (({q | |k r q| ≤ 1}.indicator (k r) p : ℝ) : ℂ) ∂μ)
      = Complex.I * ((∑ r, (z r : ℂ) * (b r : ℂ)) -
          ∑ r, ∫ p : E × ℝ, (z r : ℂ) *
            (({q | |k r q| ≤ 1}.indicator (k r) p : ℝ) : ℂ) ∂μ) +
          ∫ p : E × ℝ, (Complex.exp (Complex.I * ∑ r, (z r : ℂ) * (k r p : ℂ)) - 1) ∂μ := by
        ring
    _ = -Complex.I * ∑ r, (z r : ℂ) * (a r : ℂ) +
          ∫ p : E × ℝ, (Complex.exp (Complex.I * ∑ r, (z r : ℂ) * (k r p : ℂ)) - 1) ∂μ := by
        rw [hsum_ba]; ring

/-- **Joint characteristic function of finite linear combinations** of `idMovingAverage d ν (f r)
(l r)` under $L^1$ conditions. -/
theorem charFun_sum_idMovingAverage {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν] {m : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (hf_meas : ∀ r, Measurable (f r))
    (hf1 : ∀ r, Integrable (f r) volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (l : Fin m → EuclideanSpace ℝ (Fin d)) (z : Fin m → ℝ) :
    ∫ θ, Complex.exp (Complex.I * ∑ r, (z r : ℂ) * (idMovingAverage d ν (f r) (l r) θ : ℂ))
        ∂(levyControlMeasure d ν).poissonLaw =
      Complex.exp (-Complex.I * ∑ r, (z r : ℂ) * (shotNoiseDrift d ν (f r) : ℂ) +
        ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
          (Complex.exp (Complex.I * ∑ r, (z r : ℂ) * ((p.2 * f r (l r - p.1) : ℝ) : ℂ)) - 1)
            ∂(levyControlMeasure d ν)) := by
  simp only [idMovingAverage_apply, rosinskiShiftDrift_def, shotNoiseDrift_def,
    funext (shiftKernel_apply _ _)]
  exact charFun_sum_idMovingAverage_gen (levyControlMeasure d ν) (levyControlMeasure_def d ν)
    f hf_meas hf1 hν1 l z

/-- **Joint characteristic function of finite linear combinations** of
`idMovingAverageReal ν (f r) (l r)` under $L^1$ conditions. -/
theorem charFun_sum_idMovingAverageReal {ν : Measure ℝ} [SigmaFinite ν] {m : ℕ}
    (f : Fin m → ℝ → ℝ) (hf_meas : ∀ r, Measurable (f r))
    (hf1 : ∀ r, Integrable (f r) volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (l : Fin m → ℝ) (z : Fin m → ℝ) :
    ∫ θ, Complex.exp (Complex.I * ∑ r, (z r : ℂ) * (idMovingAverageReal ν (f r) (l r) θ : ℂ))
        ∂(levyControlMeasureReal ν).poissonLaw =
      Complex.exp (-Complex.I * ∑ r, (z r : ℂ) * (shotNoiseDriftReal ν (f r) : ℂ) +
        ∫ p : ℝ × ℝ,
          (Complex.exp (Complex.I * ∑ r, (z r : ℂ) * ((p.2 * f r (l r - p.1) : ℝ) : ℂ)) - 1)
            ∂(levyControlMeasureReal ν)) := by
  simp only [idMovingAverageReal_apply, rosinskiShiftDriftReal_def, shotNoiseDriftReal_def,
    funext (shiftKernelReal_apply _ _)]
  exact charFun_sum_idMovingAverage_gen (levyControlMeasureReal ν) (levyControlMeasureReal_def ν)
    f hf_meas hf1 hν1 l z

/-- **Characteristic function of `X(t)` under $L^1$ conditions** (`\eqref{eqCharfX(t)}`). -/
theorem charFun_idMovingAverage {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    ∫ θ, Complex.exp (Complex.I * (z : ℂ) * (idMovingAverage d ν f t θ : ℂ))
        ∂(levyControlMeasure d ν).poissonLaw =
      Complex.exp (-Complex.I * (z : ℂ) * (shotNoiseDrift d ν f : ℂ) +
        ∫ p : EuclideanSpace ℝ (Fin d) × ℝ,
          (Complex.exp (Complex.I * (z : ℂ) * ((p.2 * f (t - p.1) : ℝ) : ℂ)) - 1)
            ∂(levyControlMeasure d ν)) := by
  simpa [mul_assoc] using charFun_sum_idMovingAverage (fun _ : Fin 1 ↦ f)
    (fun _ ↦ hf_meas) (fun _ ↦ hf1) hν1 (fun _ ↦ t) (fun _ ↦ z)

/-- One-dimensional **characteristic function of `X(t)`** (`\eqref{eqCharfX(t)}` for `d = 1`). -/
theorem charFun_idMovingAverageReal {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t z : ℝ) :
    ∫ θ, Complex.exp (Complex.I * (z : ℂ) * (idMovingAverageReal ν f t θ : ℂ))
        ∂(levyControlMeasureReal ν).poissonLaw =
      Complex.exp (-Complex.I * (z : ℂ) * (shotNoiseDriftReal ν f : ℂ) +
        ∫ p : ℝ × ℝ,
          (Complex.exp (Complex.I * (z : ℂ) * ((p.2 * f (t - p.1) : ℝ) : ℂ)) - 1)
            ∂(levyControlMeasureReal ν)) := by
  simpa [mul_assoc] using charFun_sum_idMovingAverageReal (fun _ : Fin 1 ↦ f)
    (fun _ ↦ hf_meas) (fun _ ↦ hf1) hν1 (fun _ ↦ t) (fun _ ↦ z)

private lemma idMovingAverage_ae_eq_shotNoise_gen {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [MeasurableNeg E] {μE : Measure E} [SigmaFinite μE]
    [μE.IsAddLeftInvariant] [μE.IsNegInvariant] {ν : Measure ℝ} [SigmaFinite ν]
    (μ : Measure (E × ℝ)) [SigmaFinite μ] (hμ : μ = μE.prod ν) {f : E → ℝ}
    (hf_meas : Measurable f) (hf1 : Integrable f μE) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (t : E) :
    (fun θ ↦ poissonIntegral μ (fun p : E × ℝ ↦ p.2 * f (t - p.1)) θ +
      ∫ p : E × ℝ, p.2 * f p.1 * (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f p.1)) -
        ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂μ) =ᵐ[μ.poissonLaw]
      fun θ ↦ (∫ p : E × ℝ, p.2 * f (t - p.1) ∂θ) -
        (∫ s : E, f s ∂μE) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν := by
  let k : E × ℝ → ℝ := fun p ↦ p.2 * f (t - p.1)
  have hk_meas : Measurable k :=
    measurable_snd.mul (hf_meas.comp (measurable_fst.const_sub t))
  have hk_int : Integrable k μ := hμ ▸ shiftKernel_integrable_gen (μE := μE) hf1 hν1 t
  have hshift := drift_add_shotNoise_gen (μE := μE) hf_meas hf1 hν1 t
  filter_upwards [poissonIntegral_ae_eq_of_integrable μ hk_meas hk_int] with θ hθ
  dsimp only [k] at hθ
  have hms : MeasurableSet {q : E × ℝ | |q.2 * f (t - q.1)| ≤ 1} := measurableSet_le
    (continuous_abs.measurable.comp hk_meas) measurable_const
  rw [hθ, hμ, (integral_indicator hms).symm]; linarith

/-- **Stationary shot-noise representation in `ℝ^d`** (`\eqref{eqX(t)SN}`). -/
theorem idMovingAverage_ae_eq_shotNoise {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : EuclideanSpace ℝ (Fin d)) :
    idMovingAverage d ν f t =ᵐ[(levyControlMeasure d ν).poissonLaw]
      fun θ ↦ (∫ p : EuclideanSpace ℝ (Fin d) × ℝ, p.2 * f (t - p.1) ∂θ) -
        shotNoiseDrift d ν f := by
  filter_upwards [idMovingAverage_ae_eq_shotNoise_gen (levyControlMeasure d ν)
    (levyControlMeasure_def d ν) hf_meas hf1 hν1 t] with θ hθ
  simpa only [idMovingAverage_apply, rosinskiShiftDrift_def, shotNoiseDrift_def,
    funext (shiftKernel_apply f t)] using hθ

/-- One-dimensional **stationary shot-noise representation** (`\eqref{eqX(t)SN}` for `d = 1`). -/
theorem idMovingAverageReal_ae_eq_shotNoise {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : ℝ) :
    idMovingAverageReal ν f t =ᵐ[(levyControlMeasureReal ν).poissonLaw]
      fun θ ↦ (∫ p : ℝ × ℝ, p.2 * f (t - p.1) ∂θ) - shotNoiseDriftReal ν f := by
  filter_upwards [idMovingAverage_ae_eq_shotNoise_gen (levyControlMeasureReal ν)
    (levyControlMeasureReal_def ν) hf_meas hf1 hν1 t] with θ hθ
  simpa only [idMovingAverageReal_apply, rosinskiShiftDriftReal_def, shotNoiseDriftReal_def,
    funext (shiftKernelReal_apply f t)] using hθ

end CharFunAndShotNoise

/-! ### Joint modification agreement, integrability, and strict stationarity -/

section JointAndStationarity

/-- For fixed `t`, the jointly measurable modification `idMovingAverageJoint d ν f t` agrees
`poissonLaw`-a.s. with `idMovingAverage d ν f t`. -/
theorem idMovingAverageJoint_ae_eq {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : EuclideanSpace ℝ (Fin d)) :
    idMovingAverageJoint d ν f t =ᵐ[(levyControlMeasure d ν).poissonLaw]
      idMovingAverage d ν f t := by
  have hk_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 * f (t - p.1)) :=
    measurable_snd.mul (hf_meas.comp (measurable_const.sub measurable_fst))
  have hk_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 * f (t - p.1))
      (levyControlMeasure d ν) := by
    rw [levyControlMeasure_def]; exact shiftKernel_integrable_gen hf1 hν1 t
  have hgiry := giryKernelInt_ae_eq_integral (levyControlMeasure d ν)
    (h := fun p : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      p.2.2 * f (p.1 - p.2.1)) (a := t) hk_meas hk_int
  filter_upwards [hgiry, idMovingAverage_ae_eq_shotNoise hf_meas hf1 hν1 t] with θ h1 h2
  rw [idMovingAverageJoint_apply, h1, h2]

/-- For fixed `t`, the jointly measurable 1D modification `idMovingAverageRealJoint ν f t` agrees
`poissonLaw`-a.s. with `idMovingAverageReal ν f t`. -/
theorem idMovingAverageRealJoint_ae_eq {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : ℝ) :
    idMovingAverageRealJoint ν f t =ᵐ[(levyControlMeasureReal ν).poissonLaw]
      idMovingAverageReal ν f t := by
  have hk_meas : Measurable (fun p : ℝ × ℝ ↦ p.2 * f (t - p.1)) :=
    measurable_snd.mul (hf_meas.comp (measurable_const.sub measurable_fst))
  have hk_int : Integrable (fun p : ℝ × ℝ ↦ p.2 * f (t - p.1)) (levyControlMeasureReal ν) := by
    rw [levyControlMeasureReal_def]; exact shiftKernel_integrable_gen hf1 hν1 t
  have hgiry := giryKernelInt_ae_eq_integral (levyControlMeasureReal ν)
    (h := fun p : ℝ × (ℝ × ℝ) ↦ p.2.2 * f (p.1 - p.2.1)) (a := t) hk_meas hk_int
  filter_upwards [hgiry, idMovingAverageReal_ae_eq_shotNoise hf_meas hf1 hν1 t] with θ h1 h2
  rw [idMovingAverageRealJoint_apply, h1, h2]

/-- $L^1$ integrability of `idMovingAverage d ν f t` under `f ∈ L^1(ℝ^d)` and
`∫ |y| ν(dy) < ∞`. -/
theorem integrable_idMovingAverage {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : EuclideanSpace ℝ (Fin d)) :
    Integrable (idMovingAverage d ν f t) (levyControlMeasure d ν).poissonLaw := by
  have hk_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 * f (t - p.1)) :=
    measurable_snd.mul (hf_meas.comp (measurable_const.sub measurable_fst))
  have hk_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 * f (t - p.1))
      (levyControlMeasure d ν) := by
    rw [levyControlMeasure_def]; exact shiftKernel_integrable_gen hf1 hν1 t
  have hcamp := integrable_and_integral_poissonLaw (levyControlMeasure d ν) hk_meas hk_int
  exact (hcamp.1.sub (integrable_const (shotNoiseDrift d ν f))).congr
    (idMovingAverage_ae_eq_shotNoise hf_meas hf1 hν1 t).symm

/-- $L^1$ integrability of `idMovingAverageReal ν f t` under `f ∈ L^1(ℝ)` and
`∫ |y| ν(dy) < ∞`. -/
theorem integrable_idMovingAverageReal {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : ℝ) :
    Integrable (idMovingAverageReal ν f t) (levyControlMeasureReal ν).poissonLaw := by
  have hk_meas : Measurable (fun p : ℝ × ℝ ↦ p.2 * f (t - p.1)) :=
    measurable_snd.mul (hf_meas.comp (measurable_const.sub measurable_fst))
  have hk_int : Integrable (fun p : ℝ × ℝ ↦ p.2 * f (t - p.1)) (levyControlMeasureReal ν) := by
    rw [levyControlMeasureReal_def]; exact shiftKernel_integrable_gen hf1 hν1 t
  have hcamp := integrable_and_integral_poissonLaw (levyControlMeasureReal ν) hk_meas hk_int
  exact (hcamp.1.sub (integrable_const (shotNoiseDriftReal ν f))).congr
    (idMovingAverageReal_ae_eq_shotNoise hf_meas hf1 hν1 t).symm

/-- $L^1$ integrability of the jointly measurable modification `idMovingAverageJoint d ν f t`. -/
theorem integrable_idMovingAverageJoint {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : EuclideanSpace ℝ (Fin d)) :
    Integrable (idMovingAverageJoint d ν f t) (levyControlMeasure d ν).poissonLaw :=
  (integrable_idMovingAverage hf_meas hf1 hν1 t).congr
    (idMovingAverageJoint_ae_eq hf_meas hf1 hν1 t).symm

/-- $L^1$ integrability of the jointly measurable 1D modification
`idMovingAverageRealJoint ν f t`. -/
theorem integrable_idMovingAverageRealJoint {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : ℝ) :
    Integrable (idMovingAverageRealJoint ν f t) (levyControlMeasureReal ν).poissonLaw :=
  (integrable_idMovingAverageReal hf_meas hf1 hν1 t).congr
    (idMovingAverageRealJoint_ae_eq hf_meas hf1 hν1 t).symm

private lemma identDistrib_poissonIntegral_shift_gen {E : Type*} [AddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd₂ E] {μE : Measure E} [SigmaFinite μE]
    [μE.IsAddLeftInvariant] {ν : Measure ℝ} [SigmaFinite ν] {f : E → ℝ} {b : ℝ} {m : ℕ}
    (t : Fin m → E) (h : E)
    (hf : ∀ i : Fin m, IsPoissonIntegrable (fun p : E × ℝ ↦ p.2 * f (t i - p.1)) (μE.prod ν)) :
    IdentDistrib
      (fun θ i ↦ poissonIntegral (μE.prod ν) (fun p : E × ℝ ↦ p.2 * f ((t i + h) - p.1)) θ + b)
      (fun θ i ↦ poissonIntegral (μE.prod ν) (fun p : E × ℝ ↦ p.2 * f (t i - p.1)) θ + b)
      (μE.prod ν).poissonLaw (μE.prod ν).poissonLaw := by
  let ℓ := μE.prod ν
  let T : E × ℝ → E × ℝ := fun p ↦ (p.1 - h, p.2)
  have hT_E : MeasurePreserving (fun s : E ↦ s - h) μE μE := by
    simpa only [sub_eq_add_neg, add_comm] using measurePreserving_add_left μE (-h)
  have hT : MeasurePreserving T ℓ ℓ := hT_E.prod (MeasurePreserving.id ν)
  have hS := hT.poissonSuspension
  have hm_base : Measurable fun (θ : Measure (E × ℝ)) (i : Fin m) ↦
      poissonIntegral ℓ (fun p : E × ℝ ↦ p.2 * f (t i - p.1)) θ + b :=
    measurable_pi_iff.mpr fun i ↦ (measurable_poissonIntegral ℓ _).add_const b
  have hm_shift : Measurable fun (θ : Measure (E × ℝ)) (i : Fin m) ↦
      poissonIntegral ℓ (fun p : E × ℝ ↦ p.2 * f ((t i + h) - p.1)) θ + b :=
    measurable_pi_iff.mpr fun i ↦ (measurable_poissonIntegral ℓ _).add_const b
  have h_id_shift : IdentDistrib
      (fun θ i ↦ poissonIntegral ℓ (fun p : E × ℝ ↦ p.2 * f (t i - p.1))
        (poissonSuspensionShift T θ) + b)
      (fun θ i ↦ poissonIntegral ℓ (fun p : E × ℝ ↦ p.2 * f (t i - p.1)) θ + b)
      ℓ.poissonLaw ℓ.poissonLaw :=
    ⟨(hm_base.comp hS.measurable).aemeasurable, hm_base.aemeasurable, by
      change Measure.map
        ((fun θ i ↦ poissonIntegral ℓ (fun p : E × ℝ ↦ p.2 * f (t i - p.1)) θ + b) ∘
          poissonSuspensionShift T) ℓ.poissonLaw = _
      rw [← Measure.map_map hm_base hS.measurable, hS.map_eq]⟩
  have hae_coord (i : Fin m) :
      (fun θ ↦ poissonIntegral ℓ (fun p : E × ℝ ↦ p.2 * f ((t i + h) - p.1)) θ + b) =ᵐ[
        ℓ.poissonLaw]
      fun θ ↦ poissonIntegral ℓ (fun p : E × ℝ ↦ p.2 * f (t i - p.1))
        (poissonSuspensionShift T θ) + b := by
    have heq_f : (fun p : E × ℝ ↦ p.2 * f ((t i + h) - p.1)) =
        (fun p : E × ℝ ↦ p.2 * f (t i - p.1)) ∘ T := funext fun ⟨s, y⟩ ↦ by
      dsimp only [Function.comp_apply, T]; congr 2; abel
    rw [heq_f]
    filter_upwards [poissonIntegral_comp_measurePreserving ℓ hT (hf i)] with θ hθ
    dsimp only [Function.comp_apply] at hθ ⊢
    rw [hθ]
  have hae_vec :
      (fun θ i ↦ poissonIntegral ℓ (fun p : E × ℝ ↦ p.2 * f ((t i + h) - p.1)) θ + b) =ᵐ[
        ℓ.poissonLaw]
      fun θ i ↦ poissonIntegral ℓ (fun p : E × ℝ ↦ p.2 * f (t i - p.1))
        (poissonSuspensionShift T θ) + b :=
    ae_all_iff.mpr hae_coord |>.mono fun θ hθ ↦ funext fun i ↦ hθ i
  exact (IdentDistrib.of_ae_eq hm_shift.aemeasurable hae_vec).trans h_id_shift

/-- **Strict stationarity** of finite-dimensional distributions of `idMovingAverage d ν f` under
translation by `h : ℝ^d`. -/
theorem identDistrib_idMovingAverage {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℕ}
    (t : Fin m → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    (hf : ∀ i : Fin m, IsPoissonIntegrable (shiftKernel f (t i)) (levyControlMeasure d ν)) :
    IdentDistrib (fun θ i ↦ idMovingAverage d ν f (t i + h) θ)
      (fun θ i ↦ idMovingAverage d ν f (t i) θ)
      (levyControlMeasure d ν).poissonLaw (levyControlMeasure d ν).poissonLaw := by
  simp only [idMovingAverage_apply, levyControlMeasure_def]
  simp only [levyControlMeasure_def, funext (shiftKernel_apply f _)] at hf ⊢
  exact identDistrib_poissonIntegral_shift_gen t h hf

/-- **Strict stationarity** of finite-dimensional distributions of `idMovingAverageReal ν f` under
translation by `h : ℝ`. -/
theorem identDistrib_idMovingAverageReal {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} {m : ℕ} (t : Fin m → ℝ) (h : ℝ)
    (hf : ∀ i : Fin m, IsPoissonIntegrable (shiftKernelReal f (t i)) (levyControlMeasureReal ν)) :
    IdentDistrib (fun θ i ↦ idMovingAverageReal ν f (t i + h) θ)
      (fun θ i ↦ idMovingAverageReal ν f (t i) θ)
      (levyControlMeasureReal ν).poissonLaw (levyControlMeasureReal ν).poissonLaw := by
  simp only [idMovingAverageReal_apply, levyControlMeasureReal_def]
  simp only [levyControlMeasureReal_def, funext (shiftKernelReal_apply f _)] at hf ⊢
  exact identDistrib_poissonIntegral_shift_gen t h hf

/-- **Strict stationarity** of finite-dimensional distributions of the jointly measurable
modification `idMovingAverageJoint d ν f` under $L^1$ conditions. -/
theorem identDistrib_idMovingAverageJoint {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) {m : ℕ}
    (t : Fin m → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d)) :
    IdentDistrib (fun θ i ↦ idMovingAverageJoint d ν f (t i + h) θ)
      (fun θ i ↦ idMovingAverageJoint d ν f (t i) θ)
      (levyControlMeasure d ν).poissonLaw (levyControlMeasure d ν).poissonLaw := by
  have hpi (s : EuclideanSpace ℝ (Fin d)) :
      IsPoissonIntegrable (shiftKernel f s) (levyControlMeasure d ν) :=
    (integrable_abs_implies_rajputRosinski hf_meas hf1 hν1).2.2.2 s
  have hid := identDistrib_idMovingAverage t h fun i ↦ hpi (t i)
  have hm (u : Fin m → EuclideanSpace ℝ (Fin d)) :
      Measurable fun θ i ↦ idMovingAverageJoint d ν f (u i) θ :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_idMovingAverageJoint hf_meas).comp measurable_prodMk_left
  have hae (u : Fin m → EuclideanSpace ℝ (Fin d)) :
      (fun θ i ↦ idMovingAverageJoint d ν f (u i) θ) =ᵐ[(levyControlMeasure d ν).poissonLaw]
        fun θ i ↦ idMovingAverage d ν f (u i) θ :=
    (ae_all_iff.mpr fun i ↦ idMovingAverageJoint_ae_eq hf_meas hf1 hν1 (u i)).mono
      fun θ hθ ↦ funext fun i ↦ hθ i
  exact (IdentDistrib.of_ae_eq (hm (fun i ↦ t i + h)).aemeasurable (hae (fun i ↦ t i + h))).trans
    (hid.trans (IdentDistrib.of_ae_eq (hm t).aemeasurable (hae t)).symm)

/-- **Strict stationarity** of finite-dimensional distributions of the jointly measurable 1D
modification `idMovingAverageRealJoint ν f` under $L^1$ conditions. -/
theorem identDistrib_idMovingAverageRealJoint {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) {m : ℕ} (t : Fin m → ℝ) (h : ℝ) :
    IdentDistrib (fun θ i ↦ idMovingAverageRealJoint ν f (t i + h) θ)
      (fun θ i ↦ idMovingAverageRealJoint ν f (t i) θ)
      (levyControlMeasureReal ν).poissonLaw (levyControlMeasureReal ν).poissonLaw := by
  have hpi (s : ℝ) : IsPoissonIntegrable (shiftKernelReal f s) (levyControlMeasureReal ν) :=
    (integrable_abs_implies_rajputRosinskiReal hf_meas hf1 hν1).2.2.2 s
  have hid := identDistrib_idMovingAverageReal t h fun i ↦ hpi (t i)
  have hm (u : Fin m → ℝ) : Measurable fun θ i ↦ idMovingAverageRealJoint ν f (u i) θ :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_idMovingAverageRealJoint hf_meas).comp measurable_prodMk_left
  have hae (u : Fin m → ℝ) :
      (fun θ i ↦ idMovingAverageRealJoint ν f (u i) θ) =ᵐ[(levyControlMeasureReal ν).poissonLaw]
        fun θ i ↦ idMovingAverageReal ν f (u i) θ :=
    (ae_all_iff.mpr fun i ↦ idMovingAverageRealJoint_ae_eq hf_meas hf1 hν1 (u i)).mono
      fun θ hθ ↦ funext fun i ↦ hθ i
  exact (IdentDistrib.of_ae_eq (hm (fun i ↦ t i + h)).aemeasurable (hae (fun i ↦ t i + h))).trans
    (hid.trans (IdentDistrib.of_ae_eq (hm t).aemeasurable (hae t)).symm)

end JointAndStationarity

end Papers.arxiv_2407_06806
