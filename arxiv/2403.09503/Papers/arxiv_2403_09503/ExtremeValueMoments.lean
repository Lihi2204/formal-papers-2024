module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julyan Arbel, Stéphane Girard, Hadrien
   Lorenzo, "Shrinkage for Extreme Partial Least-Squares", arXiv:2403.09503 (v1),
   https://arxiv.org/abs/2403.09503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.Karamata
public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
public import PaperLib.Statistics.Survival.Defs
public import Papers.arxiv_2403_09503.Defs

/-!
# Extreme-Value Assumptions $(A_1)$–$(A_3)$, Karamata Tail Moments, and Pareto Simulation Design

This module formalizes Subsection 2.2 (Extreme-value framework), the Karamata tail-moment
asymptotics underlying the population EPLS cross-covariance vector $v(y_n)$, and the Section 4.1
Pareto simulation design from `arXiv:2403.09503v1`:

1. **Karamata tail integration for regularly varying functions**:
   `IsRegularlyVarying.eventually_integrableOn_Ioi`,
   `IsRegularlyVarying.isEquivalent_setIntegral_Ioi`, and `IsRegularlyVarying.setIntegral_Ioi`.
2. **Standing extreme-value assumptions $(A_1)$, $(A_2)$, $(A_3)$**:
   `AssumptionA1`, `AssumptionA2`, and `AssumptionA3`.
3. **Survival regular variation, Fréchet maximum domain of attraction, and Karamata tail moments**:
   `AssumptionA1.survivalFun_eq_setIntegral_Ioi`, `AssumptionA1.measureReal_ge_eq_survivalFun`,
   `AssumptionA1.isEquivalent_survivalFun`, `AssumptionA1.isRegularlyVarying_survivalFun`,
   `AssumptionA1.inMaxDomainOfAttraction_frechetMeasure`, `AssumptionA1.isEquivalent_tailMoment_Y`,
   `isEquivalent_tailMoment_gY`, `isEquivalent_tailMoment_mul_gY`, `isEquivalent_tailMoment_sq_Y`,
   `isEquivalent_tailMoment_sq_gY`, and `isEquivalent_tailMoment_sq_mul_gY`.
4. **Population EPLS cross-covariance asymptotics**:
   `eplsAsympConst`, `eplsAsympConst_pos`, `sub_inv_eq_eplsAsympConst`, `popSignalTailCov`,
   `popEplsVec`, `popEplsVec_signal`, and `isEquivalent_popSignalTailCov`.
5. **Section 4.1 experimental design verification**:
   `simParetoDensity`, `integral_simParetoDensity`, `setIntegral_Ioi_simParetoDensity`,
   `isRegularlyVarying_simParetoDensity`, `assumptionA2_rpow_of_lt`, `simTrueBeta`,
   `simMismatchedBeta`, `norm_simTrueBeta`, `norm_simMismatchedBeta`, and
   `inner_simMismatchedBeta_simTrueBeta_sq`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal Topology RealInnerProductSpace Asymptotics

namespace Papers.arxiv_2403_09503

/-! ### 1. Karamata Tail Integration for Regularly Varying Functions -/

/-- If $\varphi : \mathbb{R} \to \mathbb{R}$ is Borel measurable and regularly varying of index
$\alpha < -1$, then $\varphi$ is integrable on $(y, \infty)$ for all sufficiently large $y$. -/
theorem IsRegularlyVarying.eventually_integrableOn_Ioi {φ : ℝ → ℝ} {α : ℝ}
    (hφ : IsRegularlyVarying φ α) (hmeas : Measurable φ) (hα : α < -1) :
    ∀ᶠ y in atTop, IntegrableOn φ (Ioi y) volume := by
  let L : ℝ → ℝ := fun t ↦ t ^ (-α) * φ t
  have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hφ
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hL.eventually_integrableOn_Ioi_rpow_mul ((measurable_id.pow_const (-α)).mul hmeas) hα]
    with y hy hint
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only [L]
  rw [← mul_assoc, ← Real.rpow_add (hy.trans ht), add_neg_cancel, Real.rpow_zero, one_mul]

/-- Karamata's tail integration theorem for regularly varying functions: if $\varphi$ is Borel
measurable and regularly varying of index $\alpha < -1$, then
$\int_y^\infty \varphi(t)\,\mathrm{d}t \sim \frac{y \varphi(y)}{-\alpha - 1}$ as $y \to \infty$. -/
theorem IsRegularlyVarying.isEquivalent_setIntegral_Ioi {φ : ℝ → ℝ} {α : ℝ}
    (hφ : IsRegularlyVarying φ α) (hmeas : Measurable φ) (hα : α < -1) :
    (fun y ↦ ∫ t in Ioi y, φ t) ~[atTop] (fun y ↦ y * φ y / (-α - 1)) := by
  let L : ℝ → ℝ := fun t ↦ t ^ (-α) * φ t
  have hL : IsSlowlyVarying L := isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hφ
  have hK := hL.isEquivalent_setIntegral_Ioi_rpow_mul ((measurable_id.pow_const (-α)).mul hmeas) hα
  have hleft : (fun y ↦ ∫ t in Ioi y, t ^ α * L t) =ᶠ[atTop] (fun y ↦ ∫ t in Ioi y, φ t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    dsimp only [L]
    rw [← mul_assoc, ← Real.rpow_add (hy.trans ht), add_neg_cancel, Real.rpow_zero, one_mul]
  have hright : (fun y ↦ y ^ (α + 1) * L y / (-α - 1)) =ᶠ[atTop]
      (fun y ↦ y * φ y / (-α - 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    dsimp only [L]
    rw [← mul_assoc, ← Real.rpow_add hy, show α + 1 + -α = 1 by ring, Real.rpow_one]
  exact hleft.symm.isEquivalent.trans (hK.trans hright.isEquivalent)

/-- If $\varphi$ is Borel measurable and regularly varying of index $\alpha < -1$, then its tail
integral $y \mapsto \int_y^\infty \varphi(t)\,\mathrm{d}t$ is regularly varying of index
$\alpha + 1$. -/
theorem IsRegularlyVarying.setIntegral_Ioi {φ : ℝ → ℝ} {α : ℝ}
    (hφ : IsRegularlyVarying φ α) (hmeas : Measurable φ) (hα : α < -1) :
    IsRegularlyVarying (fun y ↦ ∫ t in Ioi y, φ t) (α + 1) := by
  have h_id : IsRegularlyVarying (fun y : ℝ ↦ y) 1 :=
    (isRegularlyVarying_rpow 1).congr ((eventually_gt_atTop (0 : ℝ)).mono fun y _ ↦ Real.rpow_one y)
  have h_rhs : IsRegularlyVarying (fun y ↦ y * φ y / (-α - 1)) (α + 1) := by
    simpa only [add_comm (1 : ℝ) α, sub_zero] using
      (h_id.mul hφ).div (isSlowlyVarying_const (by linarith : 0 < -α - 1)).isRegularlyVarying
  exact h_rhs.of_isEquivalent (IsRegularlyVarying.isEquivalent_setIntegral_Ioi hφ hmeas hα)

/-! ### 2. Extreme-Value Assumptions $(A_1)$, $(A_2)$, and $(A_3)$ -/

/-- Assumption $(A_1)$: $0 < \gamma_Y < 1$, $Y$ is measurable with density $f \ge 0$
with respect to Lebesgue measure on $\mathbb{R}$, and $f$ is Borel measurable and regularly varying
at $+\infty$ with index $-1/\gamma_Y - 1$. -/
def AssumptionA1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (f : ℝ → ℝ) (γ_Y : ℝ) : Prop :=
  0 < γ_Y ∧ γ_Y < 1 ∧ Measurable Y ∧ Measurable f ∧ (∀ t, 0 ≤ f t) ∧
    P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) ∧
    IsRegularlyVarying f (-1 / γ_Y - 1)

/-- Definitional expansion of `AssumptionA1`. -/
theorem assumptionA1_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (f : ℝ → ℝ) (γ_Y : ℝ) :
    AssumptionA1 P Y f γ_Y = (0 < γ_Y ∧ γ_Y < 1 ∧ Measurable Y ∧ Measurable f ∧ (∀ t, 0 ≤ f t) ∧
      P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) ∧
      IsRegularlyVarying f (-1 / γ_Y - 1)) := rfl

@[simp, grind =]
theorem assumptionA1_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {f : ℝ → ℝ} {γ_Y : ℝ} :
    AssumptionA1 P Y f γ_Y ↔ 0 < γ_Y ∧ γ_Y < 1 ∧ Measurable Y ∧ Measurable f ∧ (∀ t, 0 ≤ f t) ∧
      P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) ∧
      IsRegularlyVarying f (-1 / γ_Y - 1) := Iff.rfl

/-- Assumption $(A_2)$: the link function $g : \mathbb{R} \to \mathbb{R}$ is Borel
measurable and regularly varying at $+\infty$ of index $c > 0$, with $2 \gamma_Y (c + 1) < 1$. -/
def AssumptionA2 (g : ℝ → ℝ) (γ_Y c : ℝ) : Prop :=
  0 < c ∧ 2 * γ_Y * (c + 1) < 1 ∧ Measurable g ∧ IsRegularlyVarying g c

/-- Definitional expansion of `AssumptionA2`. -/
theorem assumptionA2_def (g : ℝ → ℝ) (γ_Y c : ℝ) :
    AssumptionA2 g γ_Y c =
      (0 < c ∧ 2 * γ_Y * (c + 1) < 1 ∧ Measurable g ∧ IsRegularlyVarying g c) := rfl

@[simp, grind =]
theorem assumptionA2_iff {g : ℝ → ℝ} {γ_Y c : ℝ} :
    AssumptionA2 g γ_Y c ↔
      0 < c ∧ 2 * γ_Y * (c + 1) < 1 ∧ Measurable g ∧ IsRegularlyVarying g c := Iff.rfl

/-- Assumption $(A_3)$: $q > 1 / (c \gamma_Y)$ and
$\mathbb{E}(\|\varepsilon\|^q) < \infty$. -/
def AssumptionA3 {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (ε : Ω → E) (γ_Y c q : ℝ) : Prop :=
  1 / (c * γ_Y) < q ∧ Integrable (fun ω ↦ ‖ε ω‖ ^ q) P

/-- Definitional expansion of `AssumptionA3`. -/
theorem assumptionA3_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (ε : Ω → E) (γ_Y c q : ℝ) :
    AssumptionA3 P ε γ_Y c q = (1 / (c * γ_Y) < q ∧ Integrable (fun ω ↦ ‖ε ω‖ ^ q) P) := rfl

@[simp, grind =]
theorem assumptionA3_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {ε : Ω → E} {γ_Y c q : ℝ} :
    AssumptionA3 P ε γ_Y c q ↔ 1 / (c * γ_Y) < q ∧ Integrable (fun ω ↦ ‖ε ω‖ ^ q) P := Iff.rfl

namespace AssumptionA1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {f : ℝ → ℝ} {γ_Y : ℝ}

theorem γ_pos (h : AssumptionA1 P Y f γ_Y) : 0 < γ_Y := h.1
theorem γ_lt_one (h : AssumptionA1 P Y f γ_Y) : γ_Y < 1 := h.2.1
theorem measurable_Y (h : AssumptionA1 P Y f γ_Y) : Measurable Y := h.2.2.1
theorem measurable_f (h : AssumptionA1 P Y f γ_Y) : Measurable f := h.2.2.2.1
theorem f_nonneg (h : AssumptionA1 P Y f γ_Y) (t : ℝ) : 0 ≤ f t := h.2.2.2.2.1 t
theorem map_eq (h : AssumptionA1 P Y f γ_Y) :
    P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) := h.2.2.2.2.2.1
theorem isRegularlyVarying_f (h : AssumptionA1 P Y f γ_Y) :
    IsRegularlyVarying f (-1 / γ_Y - 1) := h.2.2.2.2.2.2

theorem isProbabilityMeasure_map [IsProbabilityMeasure P] (h : AssumptionA1 P Y f γ_Y) :
    IsProbabilityMeasure (P.map Y) :=
  isProbabilityMeasure_iff.mpr <| by
    rw [Measure.map_apply h.measurable_Y MeasurableSet.univ, preimage_univ, measure_univ]

/-- Under $(A_1)$, the density $f$ is integrable on $\mathbb{R}$. -/
theorem integrable_f [IsProbabilityMeasure P] (h : AssumptionA1 P Y f γ_Y) :
    Integrable f volume := by
  have : IsProbabilityMeasure (P.map Y) := h.isProbabilityMeasure_map
  rw [← lintegral_ofReal_ne_top_iff_integrable h.measurable_f.aestronglyMeasurable
    (ae_of_all _ h.f_nonneg)]
  have huniv : ∫⁻ t, ENNReal.ofReal (f t) ∂volume = (P.map Y) univ := by
    rw [h.map_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact huniv ▸ measure_ne_top (P.map Y) univ

/-- Under $(A_1)$, $\bar F(y) = \mathbb{P}(Y > y)$ for all $y \in \mathbb{R}$. -/
theorem survivalFun_eq_measureReal_gt [IsProbabilityMeasure P] (h : AssumptionA1 P Y f γ_Y)
    (y : ℝ) : survivalFun (P.map Y) y = P.real {ω | y < Y ω} := by
  have : IsProbabilityMeasure (P.map Y) := h.isProbabilityMeasure_map
  rw [survivalFun_eq_measureReal_Ioi, map_measureReal_apply h.measurable_Y measurableSet_Ioi]; rfl

/-- Under $(A_1)$, $\bar F(y) = \int_y^\infty f(t)\,\mathrm{d}t$ for all $y \in \mathbb{R}$. -/
theorem survivalFun_eq_setIntegral_Ioi [IsProbabilityMeasure P] (h : AssumptionA1 P Y f γ_Y)
    (y : ℝ) : survivalFun (P.map Y) y = ∫ t in Ioi y, f t := by
  have : IsProbabilityMeasure (P.map Y) := h.isProbabilityMeasure_map
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, h.map_eq,
    withDensity_apply _ measurableSet_Ioi,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h.f_nonneg) h.measurable_f.aestronglyMeasurable]

/-- Under $(A_1)$, the law of $Y$ is atomless, so $\mathbb{P}(Y \ge y) = \bar F(y)$ for all
$y \in \mathbb{R}$. -/
theorem measureReal_ge_eq_survivalFun [IsProbabilityMeasure P] (h : AssumptionA1 P Y f γ_Y)
    (y : ℝ) : P.real {ω | y ≤ Y ω} = survivalFun (P.map Y) y := by
  have : IsProbabilityMeasure (P.map Y) := h.isProbabilityMeasure_map
  rw [show {ω | y ≤ Y ω} = Y ⁻¹' Ici y from rfl,
    ← map_measureReal_apply h.measurable_Y measurableSet_Ici]
  have hsing : (P.map Y).real {y} = 0 := by
    rw [measureReal_def, h.map_eq, withDensity_apply _ (measurableSet_singleton y),
      Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure,
      ENNReal.toReal_zero]
  linarith [measureReal_singleton_eq_sub_survivalFun (P.map Y) y]

/-- Under $(A_1)$, $\bar F(y) \sim \gamma_Y y f(y)$ as $y \to \infty$. -/
theorem isEquivalent_survivalFun [IsProbabilityMeasure P] (h : AssumptionA1 P Y f γ_Y) :
    (fun y ↦ survivalFun (P.map Y) y) ~[atTop] (fun y ↦ γ_Y * y * f y) := by
  have hα : -1 / γ_Y - 1 < -1 := by linarith [div_neg_of_neg_of_pos neg_one_lt_zero h.γ_pos]
  have hK :=
    IsRegularlyVarying.isEquivalent_setIntegral_Ioi h.isRegularlyVarying_f h.measurable_f hα
  have hleft : (fun y ↦ survivalFun (P.map Y) y) = (fun y ↦ ∫ t in Ioi y, f t) :=
    funext h.survivalFun_eq_setIntegral_Ioi
  have hright : (fun y ↦ y * f y / (-(-1 / γ_Y - 1) - 1)) = (fun y ↦ γ_Y * y * f y) := by
    ext y; field_simp [h.γ_pos.ne']; ring
  rwa [← hleft, hright] at hK

/-- Under $(A_1)$, the survival function $\bar F$ of $Y$ is regularly varying at $+\infty$ with
index $-1/\gamma_Y$. -/
theorem isRegularlyVarying_survivalFun [IsProbabilityMeasure P] (h : AssumptionA1 P Y f γ_Y) :
    IsRegularlyVarying (survivalFun (P.map Y)) (-1 / γ_Y) := by
  have hα : -1 / γ_Y - 1 < -1 := by linarith [div_neg_of_neg_of_pos neg_one_lt_zero h.γ_pos]
  have hrv := IsRegularlyVarying.setIntegral_Ioi h.isRegularlyVarying_f h.measurable_f hα
  rw [sub_add_cancel] at hrv
  exact hrv.congr (Eventually.of_forall fun y ↦ (h.survivalFun_eq_setIntegral_Ioi y).symm)

/-- Under $(A_1)$, the survival function $\bar F(y)$ is strictly positive for all
$y \in \mathbb{R}$, and the right endpoint of $P.\mathrm{map}\ Y$ is $+\infty$. -/
theorem rightEndpoint_map_eq_top [IsProbabilityMeasure P] (h : AssumptionA1 P Y f γ_Y) :
    rightEndpoint (P.map Y) = ⊤ := by
  have : IsProbabilityMeasure (P.map Y) := h.isProbabilityMeasure_map
  refine (rightEndpoint_eq_top_iff (P.map Y)).mpr fun y ↦ ?_
  obtain ⟨z, hyz, hz_pos⟩ :=
    ((eventually_ge_atTop y).and h.isRegularlyVarying_survivalFun.eventually_pos).exists
  exact survivalFun_pos_iff_cdf_lt_one.mp (hz_pos.trans_le (antitone_survivalFun (P.map Y) hyz))

/-- Under $(A_1)$, the distribution of $Y$ belongs to the Fréchet maximum domain of attraction
with positive tail index $\gamma_Y$ (lines 153–155). -/
theorem inMaxDomainOfAttraction_frechetMeasure [IsProbabilityMeasure P]
    (h : AssumptionA1 P Y f γ_Y) :
    InMaxDomainOfAttraction (P.map Y) (frechetMeasure (1 / γ_Y)) := by
  have : IsProbabilityMeasure (P.map Y) := h.isProbabilityMeasure_map
  rw [inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying (P.map Y)
    (one_div_pos.mpr h.γ_pos)]
  exact ⟨h.rightEndpoint_map_eq_top, neg_div γ_Y 1 ▸ h.isRegularlyVarying_survivalFun⟩

/-- Change-of-variables formula for tail expectations under $(A_1)$: for any Borel measurable
function $\varphi : \mathbb{R} \to \mathbb{R}$,
$\mathbb{E}(\varphi(Y)\mathbf{1}\{Y \ge y\}) = \int_y^\infty \varphi(t) f(t)\,\mathrm{d}t$. -/
theorem integral_ite_ge_eq_setIntegral_Ioi (h : AssumptionA1 P Y f γ_Y)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (y : ℝ) :
    (∫ ω, (if y ≤ Y ω then φ (Y ω) else 0) ∂P) = ∫ t in Ioi y, φ t * f t := by
  have hcomp (ω : Ω) : (if y ≤ Y ω then φ (Y ω) else 0) = (Ici y).indicator φ (Y ω) := by
    simp [Set.indicator_apply]
  simp_rw [hcomp]
  rw [← integral_map h.measurable_Y.aemeasurable
    (hφ.indicator measurableSet_Ici).aestronglyMeasurable, h.map_eq,
    integral_withDensity_eq_integral_toReal_smul h.measurable_f.ennreal_ofReal
      (ae_of_all _ fun t ↦ ENNReal.ofReal_lt_top),
    setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (h.f_nonneg t), smul_eq_mul]
  by_cases ht : t ∈ Ici y <;> simp [ht, mul_comm]

/-- Tail integrability characterization under $(A_1)$: for any Borel measurable
$\varphi : \mathbb{R} \to \mathbb{R}$, $\varphi(Y)\mathbf{1}\{Y \ge y\}$ is $P$-integrable if and
only if $t \mapsto \varphi(t) f(t)$ is Lebesgue integrable on $(y, \infty)$. -/
theorem integrable_ite_ge_iff_integrableOn_Ioi (h : AssumptionA1 P Y f γ_Y)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (y : ℝ) :
    Integrable (fun ω ↦ if y ≤ Y ω then φ (Y ω) else 0) P ↔
      IntegrableOn (fun t ↦ φ t * f t) (Ioi y) volume := by
  have hcomp : (fun ω ↦ if y ≤ Y ω then φ (Y ω) else 0) = ((Ici y).indicator φ) ∘ Y := by
    ext ω; simp [Set.indicator_apply]
  rw [hcomp, ← integrable_map_measure (hφ.indicator measurableSet_Ici).aestronglyMeasurable
    h.measurable_Y.aemeasurable, h.map_eq,
    integrable_withDensity_iff_integrable_smul₀' h.measurable_f.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun t ↦ ENNReal.ofReal_lt_top),
    integrableOn_congr_set_ae Ioi_ae_eq_Ici, ← integrable_indicator_iff measurableSet_Ici]
  refine integrable_congr (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (h.f_nonneg t), smul_eq_mul]
  by_cases ht : t ∈ Ici y <;> simp [ht, mul_comm]

/-- General Karamata tail-moment integrability under $(A_1)$: if
$\varphi : \mathbb{R} \to \mathbb{R}$ is Borel measurable and regularly varying of index $r$ with
$r \gamma_Y < 1$, then $\varphi(Y)\mathbf{1}\{Y \ge y\}$ is $P$-integrable for all sufficiently
large $y$. -/
theorem eventually_integrable_tailMoment (h : AssumptionA1 P Y f γ_Y)
    {φ : ℝ → ℝ} {r : ℝ} (hφ : Measurable φ) (hrv : IsRegularlyVarying φ r) (hr : r * γ_Y < 1) :
    ∀ᶠ y in atTop, Integrable (fun ω ↦ if y ≤ Y ω then φ (Y ω) else 0) P := by
  have hα : r + (-1 / γ_Y - 1) < -1 := by rw [neg_div]; linarith [(lt_div_iff₀ h.γ_pos).mpr hr]
  filter_upwards [IsRegularlyVarying.eventually_integrableOn_Ioi
    (hrv.mul h.isRegularlyVarying_f) (hφ.mul h.measurable_f) hα] with y hy
  exact (h.integrable_ite_ge_iff_integrableOn_Ioi hφ y).mpr hy

/-- General Karamata tail-moment asymptotic equivalence under $(A_1)$: if
$\varphi : \mathbb{R} \to \mathbb{R}$ is Borel measurable and regularly varying of index $r$ with
$r \gamma_Y < 1$, then
$\mathbb{E}(\varphi(Y)\mathbf{1}\{Y \ge y\}) \sim \frac{1}{1 - r \gamma_Y} \varphi(y) \bar F(y)$
as $y \to \infty$. -/
theorem isEquivalent_tailMoment [IsProbabilityMeasure P] (h : AssumptionA1 P Y f γ_Y)
    {φ : ℝ → ℝ} {r : ℝ} (hφ : Measurable φ) (hrv : IsRegularlyVarying φ r) (hr : r * γ_Y < 1) :
    (fun y ↦ ∫ ω, (if y ≤ Y ω then φ (Y ω) else 0) ∂P) ~[atTop]
      (fun y ↦ (1 / (1 - r * γ_Y)) * φ y * survivalFun (P.map Y) y) := by
  have hα : r + (-1 / γ_Y - 1) < -1 := by rw [neg_div]; linarith [(lt_div_iff₀ h.γ_pos).mpr hr]
  have h1mr : 1 - r * γ_Y ≠ 0 := by linarith
  have hden : -(r + (-1 / γ_Y - 1)) - 1 = (1 - r * γ_Y) / γ_Y := by
    field_simp [h.γ_pos.ne']; ring
  have hK := IsRegularlyVarying.isEquivalent_setIntegral_Ioi
    (hrv.mul h.isRegularlyVarying_f) (hφ.mul h.measurable_f) hα
  have hleft : (fun y ↦ ∫ ω, (if y ≤ Y ω then φ (Y ω) else 0) ∂P) =
      (fun y ↦ ∫ t in Ioi y, φ t * f t) := funext (h.integral_ite_ge_eq_setIntegral_Ioi hφ)
  have hmid : (fun y ↦ y * (φ y * f y) / (-(r + (-1 / γ_Y - 1)) - 1)) =
      (fun y ↦ ((1 / (1 - r * γ_Y)) * φ y) * (γ_Y * y * f y)) := by
    ext y; rw [hden]; field_simp [h.γ_pos.ne', h1mr]
  rw [← hleft, hmid] at hK
  exact hK.trans ((IsEquivalent.refl (u := fun y ↦ (1 / (1 - r * γ_Y)) * φ y)).mul
    h.isEquivalent_survivalFun.symm)

private lemma isRegularlyVarying_id : IsRegularlyVarying (fun t : ℝ ↦ t) 1 :=
  (isRegularlyVarying_rpow 1).congr ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ Real.rpow_one t)

/-- Under $(A_1)$, the first-order tail moment $Y \mathbf{1}\{Y \ge y\}$ is eventually
$P$-integrable as $y \to \infty$. -/
theorem eventually_integrable_tailMoment_Y (h : AssumptionA1 P Y f γ_Y) :
    ∀ᶠ y in atTop, Integrable (fun ω ↦ if y ≤ Y ω then Y ω else 0) P :=
  h.eventually_integrable_tailMoment measurable_id' isRegularlyVarying_id (by linarith [h.γ_lt_one])

/-- Under $(A_1)$, the first-order tail moment $\mathbb{E}(Y \mathbf{1}\{Y \ge y\})$ exists for
every $y \in \mathbb{R}$ (in particular for all $y \ge 0$, line 156). -/
theorem integrable_tailMoment_Y [IsProbabilityMeasure P] (h : AssumptionA1 P Y f γ_Y) (y : ℝ) :
    Integrable (fun ω ↦ if y ≤ Y ω then Y ω else 0) P := by
  rw [h.integrable_ite_ge_iff_integrableOn_Ioi measurable_id']
  obtain ⟨T, hyT, hT_int⟩ :=
    ((eventually_ge_atTop y).and (h.eventually_integrable_tailMoment_Y)).exists
  rw [h.integrable_ite_ge_iff_integrableOn_Ioi measurable_id'] at hT_int
  have hIoc : IntegrableOn (fun t ↦ t * f t) (Ioc y T) volume := by
    refine (h.integrable_f.restrict.const_mul (max |y| |T|)).mono'
      (measurable_id'.mul h.measurable_f).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.f_nonneg t)]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) (h.f_nonneg t)
    exact ⟨by linarith [neg_abs_le y, le_max_left |y| |T|, ht.1],
      by linarith [le_abs_self T, le_max_right |y| |T|, ht.2]⟩
  rw [(Ioc_union_Ioi_eq_Ioi hyT).symm]
  exact hIoc.union hT_int

/-- Karamata asymptotic equivalence for the first-order tail moment of $Y$ under $(A_1)$:
$\mathbb{E}(Y \mathbf{1}\{Y \ge y\}) \sim \frac{1}{1 - \gamma_Y} y \bar F(y)$ as
$y \to \infty$. -/
theorem isEquivalent_tailMoment_Y [IsProbabilityMeasure P] (h : AssumptionA1 P Y f γ_Y) :
    (fun y ↦ ∫ ω, (if y ≤ Y ω then Y ω else 0) ∂P) ~[atTop]
      (fun y ↦ (1 / (1 - γ_Y)) * y * survivalFun (P.map Y) y) := by
  simpa only [one_mul] using
    h.isEquivalent_tailMoment measurable_id' isRegularlyVarying_id (by linarith [h.γ_lt_one])

end AssumptionA1

/-! ### 3. Composite Tail Moments under $(A_1)$ and $(A_2)$ and Population EPLS Cross-Covariance -/

section CompositeMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {f g : ℝ → ℝ} {γ_Y c : ℝ}

/-- Under $(A_1)$ and $(A_2)$, $\gamma_{g(Y)} = c \gamma_Y < 1/2 < 1$. -/
theorem mul_γ_lt_one_of_assumptionA1_assumptionA2
    (hA1 : AssumptionA1 P Y f γ_Y) (hA2 : AssumptionA2 g γ_Y c) :
    c * γ_Y < 1 := by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1]

/-- Karamata equivalence for $\mathbb{E}(g(Y)\mathbf{1}\{Y \ge y\})$ under $(A_1)$ and $(A_2)$:
$\mathbb{E}(g(Y)\mathbf{1}\{Y \ge y\}) \sim \frac{1}{1 - c\gamma_Y} g(y) \bar F(y)$. -/
theorem isEquivalent_tailMoment_gY [IsProbabilityMeasure P]
    (hA1 : AssumptionA1 P Y f γ_Y) (hA2 : AssumptionA2 g γ_Y c) :
    (fun y ↦ ∫ ω, (if y ≤ Y ω then g (Y ω) else 0) ∂P) ~[atTop]
      (fun y ↦ (1 / (1 - c * γ_Y)) * g y * survivalFun (P.map Y) y) :=
  hA1.isEquivalent_tailMoment hA2.2.2.1 hA2.2.2.2
    (mul_γ_lt_one_of_assumptionA1_assumptionA2 hA1 hA2)

/-- Karamata equivalence for $\mathbb{E}(Y g(Y)\mathbf{1}\{Y \ge y\})$ under $(A_1)$ and $(A_2)$:
$\mathbb{E}(Y g(Y)\mathbf{1}\{Y \ge y\}) \sim \frac{1}{1 - (c + 1)\gamma_Y} y g(y) \bar F(y)$. -/
theorem isEquivalent_tailMoment_mul_gY [IsProbabilityMeasure P]
    (hA1 : AssumptionA1 P Y f γ_Y) (hA2 : AssumptionA2 g γ_Y c) :
    (fun y ↦ ∫ ω, (if y ≤ Y ω then Y ω * g (Y ω) else 0) ∂P) ~[atTop]
      (fun y ↦ (1 / (1 - (c + 1) * γ_Y)) * y * g y * survivalFun (P.map Y) y) := by
  have hrv : IsRegularlyVarying (fun t ↦ t * g t) (c + 1) := by
    simpa only [add_comm (1 : ℝ) c] using AssumptionA1.isRegularlyVarying_id.mul hA2.2.2.2
  refine (hA1.isEquivalent_tailMoment (measurable_id'.mul hA2.2.2.1) hrv
    (by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1])).trans
    (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun y ↦ ?_))
  dsimp only [Pi.mul_apply]; ring

/-- Karamata equivalence for $\mathbb{E}(Y^2 \mathbf{1}\{Y \ge y\})$ under $(A_1)$ and $(A_2)$:
$\mathbb{E}(Y^2 \mathbf{1}\{Y \ge y\}) \sim \frac{1}{1 - 2\gamma_Y} y^2 \bar F(y)$. -/
theorem isEquivalent_tailMoment_sq_Y [IsProbabilityMeasure P]
    (hA1 : AssumptionA1 P Y f γ_Y) (hA2 : AssumptionA2 g γ_Y c) :
    (fun y ↦ ∫ ω, (if y ≤ Y ω then (Y ω) ^ 2 else 0) ∂P) ~[atTop]
      (fun y ↦ (1 / (1 - 2 * γ_Y)) * y ^ 2 * survivalFun (P.map Y) y) := by
  have hrv : IsRegularlyVarying (fun t : ℝ ↦ t ^ 2) 2 := by
    simpa only [sq, show (1 : ℝ) + 1 = 2 by norm_num] using
      AssumptionA1.isRegularlyVarying_id.mul AssumptionA1.isRegularlyVarying_id
  exact hA1.isEquivalent_tailMoment (measurable_id'.pow_const 2) hrv
    (by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1])

/-- Karamata equivalence for $\mathbb{E}(g(Y)^2 \mathbf{1}\{Y \ge y\})$ under $(A_1)$ and $(A_2)$:
$\mathbb{E}(g(Y)^2 \mathbf{1}\{Y \ge y\}) \sim \frac{1}{1 - 2 c \gamma_Y} g(y)^2 \bar F(y)$. -/
theorem isEquivalent_tailMoment_sq_gY [IsProbabilityMeasure P]
    (hA1 : AssumptionA1 P Y f γ_Y) (hA2 : AssumptionA2 g γ_Y c) :
    (fun y ↦ ∫ ω, (if y ≤ Y ω then (g (Y ω)) ^ 2 else 0) ∂P) ~[atTop]
      (fun y ↦ (1 / (1 - 2 * c * γ_Y)) * (g y) ^ 2 * survivalFun (P.map Y) y) := by
  have hrv : IsRegularlyVarying (fun t : ℝ ↦ (g t) ^ 2) (2 * c) := by
    simpa only [sq, two_mul] using hA2.2.2.2.mul hA2.2.2.2
  exact hA1.isEquivalent_tailMoment (hA2.2.2.1.pow_const 2) hrv
    (by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1])

/-- Eventual integrability of $(Y g(Y))^2 \mathbf{1}\{Y \ge y\}$ under $(A_1)$ and $(A_2)$
(line 168: $2\gamma_Y(c + 1) < 1$ ensures finite second moment of $Y g(Y)\mathbf{1}\{Y \ge y\}$). -/
theorem eventually_integrable_tailMoment_sq_mul_gY
    (hA1 : AssumptionA1 P Y f γ_Y) (hA2 : AssumptionA2 g γ_Y c) :
    ∀ᶠ y in atTop, Integrable (fun ω ↦ if y ≤ Y ω then (Y ω * g (Y ω)) ^ 2 else 0) P := by
  have hrv1 : IsRegularlyVarying (fun t ↦ t * g t) (c + 1) := by
    simpa only [add_comm (1 : ℝ) c] using AssumptionA1.isRegularlyVarying_id.mul hA2.2.2.2
  have hrv : IsRegularlyVarying (fun t ↦ (t * g t) ^ 2) (2 * (c + 1)) := by
    simpa only [sq, two_mul] using hrv1.mul hrv1
  exact hA1.eventually_integrable_tailMoment ((measurable_id'.mul hA2.2.2.1).pow_const 2) hrv
    (by linarith [hA2.2.1])

/-- Karamata equivalence for $\mathbb{E}((Y g(Y))^2 \mathbf{1}\{Y \ge y\})$ under $(A_1)$ and
$(A_2)$ (line 168):
$\mathbb{E}((Y g(Y))^2 \mathbf{1}\{Y \ge y\}) \sim
\frac{1}{1 - 2(c + 1)\gamma_Y} y^2 g(y)^2 \bar F(y)$. -/
theorem isEquivalent_tailMoment_sq_mul_gY [IsProbabilityMeasure P]
    (hA1 : AssumptionA1 P Y f γ_Y) (hA2 : AssumptionA2 g γ_Y c) :
    (fun y ↦ ∫ ω, (if y ≤ Y ω then (Y ω * g (Y ω)) ^ 2 else 0) ∂P) ~[atTop]
      (fun y ↦ (1 / (1 - 2 * (c + 1) * γ_Y)) * y ^ 2 * (g y) ^ 2 *
        survivalFun (P.map Y) y) := by
  have hrv1 : IsRegularlyVarying (fun t ↦ t * g t) (c + 1) := by
    simpa only [add_comm (1 : ℝ) c] using AssumptionA1.isRegularlyVarying_id.mul hA2.2.2.2
  have hrv : IsRegularlyVarying (fun t ↦ (t * g t) ^ 2) (2 * (c + 1)) := by
    simpa only [sq, two_mul] using hrv1.mul hrv1
  refine (hA1.isEquivalent_tailMoment ((measurable_id'.mul hA2.2.2.1).pow_const 2) hrv
    (by linarith [hA2.2.1])).trans
    (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun y ↦ ?_))
  dsimp only [Pi.mul_apply]; ring

end CompositeMoments

/-- The positive asymptotic constant
$\lambda_2(\gamma_Y, c) = \frac{c \gamma_Y^2}{(1 - (c + 1)\gamma_Y)(1 - c\gamma_Y)(1 - \gamma_Y)}$
governing the population signal tail covariance (line 825). -/
def eplsAsympConst (γ_Y c : ℝ) : ℝ :=
  c * γ_Y ^ 2 / ((1 - (c + 1) * γ_Y) * (1 - c * γ_Y) * (1 - γ_Y))

/-- Definitional expansion of `eplsAsympConst`. -/
theorem eplsAsympConst_def (γ_Y c : ℝ) :
    eplsAsympConst γ_Y c = c * γ_Y ^ 2 / ((1 - (c + 1) * γ_Y) * (1 - c * γ_Y) * (1 - γ_Y)) := rfl

/-- Under $\gamma_Y > 0$, $c > 0$, and $2\gamma_Y(c + 1) < 1$, the constant
$\lambda_2(\gamma_Y, c)$ is strictly positive. -/
theorem eplsAsympConst_pos {γ_Y c : ℝ} (hγ : 0 < γ_Y) (hc : 0 < c)
    (h2 : 2 * γ_Y * (c + 1) < 1) : 0 < eplsAsympConst γ_Y c := by
  rw [eplsAsympConst_def]
  have h1 : 0 < 1 - (c + 1) * γ_Y := by nlinarith
  have h2' : 0 < 1 - c * γ_Y := by nlinarith
  have h3 : 0 < 1 - γ_Y := by nlinarith
  positivity

/-- Partial-fraction decomposition of the signal tail covariance coefficient:
$\frac{1}{1 - (c + 1)\gamma_Y} - \frac{1}{(1 - c\gamma_Y)(1 - \gamma_Y)} =
\lambda_2(\gamma_Y, c)$. -/
theorem sub_inv_eq_eplsAsympConst {γ_Y c : ℝ}
    (h1 : 1 - (c + 1) * γ_Y ≠ 0) (h2 : 1 - c * γ_Y ≠ 0) (h3 : 1 - γ_Y ≠ 0) :
    1 / (1 - (c + 1) * γ_Y) - 1 / ((1 - c * γ_Y) * (1 - γ_Y)) = eplsAsympConst γ_Y c := by
  rw [eplsAsympConst_def]; field_simp [h1, h2, h3]; ring

/-- The population signal tail covariance
$\bar F(y) \mathbb{E}(Y g(Y)\mathbf{1}\{Y \ge y\}) -
\mathbb{E}(g(Y)\mathbf{1}\{Y \ge y\}) \mathbb{E}(Y \mathbf{1}\{Y \ge y\})$. -/
def popSignalTailCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (g : ℝ → ℝ)
    (y : ℝ) : ℝ :=
  survivalFun (P.map Y) y * (∫ ω, (if y ≤ Y ω then Y ω * g (Y ω) else 0) ∂P) -
    (∫ ω, (if y ≤ Y ω then g (Y ω) else 0) ∂P) * (∫ ω, (if y ≤ Y ω then Y ω else 0) ∂P)

/-- Definitional expansion of `popSignalTailCov`. -/
theorem popSignalTailCov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (g : ℝ → ℝ) (y : ℝ) :
    popSignalTailCov P Y g y =
      survivalFun (P.map Y) y * (∫ ω, (if y ≤ Y ω then Y ω * g (Y ω) else 0) ∂P) -
        (∫ ω, (if y ≤ Y ω then g (Y ω) else 0) ∂P) * (∫ ω, (if y ≤ Y ω then Y ω else 0) ∂P) := rfl

/-- The population EPLS tail cross-covariance vector (line 824)
$v(y_n) := \bar F(y_n) \mathbb{E}(X Y \mathbf{1}\{Y \ge y_n\}) -
\mathbb{E}(Y \mathbf{1}\{Y \ge y_n\}) \mathbb{E}(X \mathbf{1}\{Y \ge y_n\})$. -/
def popEplsVec {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → ℝ) (y : ℝ) : EuclideanSpace ℝ (Fin p) :=
  survivalFun (P.map Y) y • (∫ ω, (if y ≤ Y ω then Y ω • X ω else 0) ∂P) -
    (∫ ω, (if y ≤ Y ω then Y ω else 0) ∂P) • (∫ ω, (if y ≤ Y ω then X ω else 0) ∂P)

/-- Definitional expansion of `popEplsVec`. -/
theorem popEplsVec_def {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → ℝ) (y : ℝ) :
    popEplsVec P X Y y =
      survivalFun (P.map Y) y • (∫ ω, (if y ≤ Y ω then Y ω • X ω else 0) ∂P) -
        (∫ ω, (if y ≤ Y ω then Y ω else 0) ∂P) • (∫ ω, (if y ≤ Y ω then X ω else 0) ∂P) := rfl

/-- On a pure signal $X(\omega) = g(Y(\omega))\beta$, the population EPLS vector equals
$\mathrm{popSignalTailCov}(P, Y, g, y)\,\beta$. -/
theorem popEplsVec_signal {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (P : Measure Ω)
    (Y : Ω → ℝ) (g : ℝ → ℝ) (β : EuclideanSpace ℝ (Fin p)) (y : ℝ) :
    popEplsVec P (fun ω ↦ g (Y ω) • β) Y y = popSignalTailCov P Y g y • β := by
  have h1 : (fun ω ↦ if y ≤ Y ω then Y ω • (g (Y ω) • β) else 0) =
      (fun ω ↦ (if y ≤ Y ω then Y ω * g (Y ω) else 0) • β) := by
    ext ω; split_ifs <;> simp [smul_smul]
  have h2 : (fun ω ↦ if y ≤ Y ω then g (Y ω) • β else 0) =
      (fun ω ↦ (if y ≤ Y ω then g (Y ω) else 0) • β) := by
    ext ω; split_ifs <;> simp
  rw [popEplsVec_def, popSignalTailCov_def, h1, h2, integral_smul_const, integral_smul_const,
    smul_smul, smul_smul, ← sub_smul]
  congr 1; ring

private lemma isEquivalent_sub_of_const_mul {A B Λ : ℝ → ℝ} {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0) (hΛ : ∀ᶠ y in atTop, Λ y ≠ 0)
    (hA : A ~[atTop] (fun y ↦ a * Λ y)) (hB : B ~[atTop] (fun y ↦ b * Λ y)) :
    (fun y ↦ A y - B y) ~[atTop] (fun y ↦ (a - b) * Λ y) := by
  have hlimA : Tendsto (fun y ↦ A y / (a * Λ y)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hΛ.mono fun _ hy ↦ mul_ne_zero ha hy)).mp hA
  have hlimB : Tendsto (fun y ↦ B y / (b * Λ y)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hΛ.mono fun _ hy ↦ mul_ne_zero hb hy)).mp hB
  refine isEquivalent_of_tendsto_one ?_
  have hcomb : Tendsto
      (fun y ↦ (a / (a - b)) * (A y / (a * Λ y)) - (b / (a - b)) * (B y / (b * Λ y)))
      atTop (𝓝 ((a / (a - b)) * 1 - (b / (a - b)) * 1)) :=
    (hlimA.const_mul (a / (a - b))).sub (hlimB.const_mul (b / (a - b)))
  rw [mul_one, mul_one, ← sub_div, div_self hab] at hcomb
  refine hcomb.congr' (hΛ.mono fun y hy ↦ ?_)
  dsimp only [Pi.div_apply]; field_simp [ha, hb, hab, hy]

/-- Asymptotic equivalence of the population signal tail covariance under $(A_1)$ and $(A_2)$
(line 825):
$\mathrm{popSignalTailCov}(P, Y, g, y) \sim \lambda_2(\gamma_Y, c)\, y\, g(y)\, \bar F(y)^2$
as $y \to \infty$. -/
theorem isEquivalent_popSignalTailCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {f g : ℝ → ℝ} {γ_Y c : ℝ}
    (hA1 : AssumptionA1 P Y f γ_Y) (hA2 : AssumptionA2 g γ_Y c) :
    popSignalTailCov P Y g ~[atTop]
      (fun y ↦ eplsAsympConst γ_Y c * y * g y * (survivalFun (P.map Y) y) ^ 2) := by
  let S : ℝ → ℝ := survivalFun (P.map Y)
  let Λ : ℝ → ℝ := fun y ↦ y * g y * (S y) ^ 2
  let a : ℝ := 1 / (1 - (c + 1) * γ_Y)
  let b : ℝ := 1 / ((1 - c * γ_Y) * (1 - γ_Y))
  have h1 : 0 < 1 - (c + 1) * γ_Y := by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1]
  have h2 : 0 < 1 - c * γ_Y := by nlinarith [hA1.γ_pos, hA2.1, hA2.2.1]
  have h3 : 0 < 1 - γ_Y := by linarith [hA1.γ_lt_one]
  have ha : a ≠ 0 := one_div_ne_zero h1.ne'
  have hb : b ≠ 0 := one_div_ne_zero (mul_ne_zero h2.ne' h3.ne')
  have hab_eq : a - b = eplsAsympConst γ_Y c := sub_inv_eq_eplsAsympConst h1.ne' h2.ne' h3.ne'
  have hab : a - b ≠ 0 := hab_eq.symm ▸ (eplsAsympConst_pos hA1.γ_pos hA2.1 hA2.2.1).ne'
  have hΛ : ∀ᶠ y in atTop, Λ y ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hA2.2.2.2.eventually_pos,
      hA1.isRegularlyVarying_survivalFun.eventually_pos] with y hy hgy hSy
    exact mul_ne_zero (mul_ne_zero hy.ne' hgy.ne') (pow_ne_zero 2 hSy.ne')
  have hA : (fun y ↦ S y * ∫ ω, (if y ≤ Y ω then Y ω * g (Y ω) else 0) ∂P) ~[atTop]
      (fun y ↦ a * Λ y) := by
    refine ((IsEquivalent.refl (u := S)).mul (isEquivalent_tailMoment_mul_gY hA1 hA2)).trans
      (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun y ↦ ?_))
    dsimp only [a, Λ, S, Pi.mul_apply]; ring
  have hB : (fun y ↦ (∫ ω, (if y ≤ Y ω then g (Y ω) else 0) ∂P) *
      (∫ ω, (if y ≤ Y ω then Y ω else 0) ∂P)) ~[atTop] (fun y ↦ b * Λ y) := by
    refine ((isEquivalent_tailMoment_gY hA1 hA2).mul hA1.isEquivalent_tailMoment_Y).trans
      (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun y ↦ ?_))
    dsimp only [b, Λ, S, Pi.mul_apply]; field_simp [h2.ne', h3.ne']
  refine (isEquivalent_sub_of_const_mul ha hb hab hΛ hA hB).trans
    (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun y ↦ ?_))
  dsimp only [Λ, S]; rw [hab_eq]; ring

/-! ### 4. Section 4.1 Experimental Design Verification -/

/-- The Section 4.1 Pareto density
$f_{\mathrm{sim}}(y) = \frac{5}{2}(y/2)^{-6}\mathbf{1}\{y \ge 2\}$
corresponding to survival function $\bar F(y) = (y/2)^{-1/\gamma_Y}$ on $[2, \infty)$ with tail
index $\gamma_Y = 1/5$ (line 425). -/
def simParetoDensity (y : ℝ) : ℝ :=
  if 2 ≤ y then (5 / 2 : ℝ) * (y / 2) ^ (-6 : ℝ) else 0

/-- Definitional expansion of `simParetoDensity`. -/
theorem simParetoDensity_def (y : ℝ) :
    simParetoDensity y = if 2 ≤ y then (5 / 2 : ℝ) * (y / 2) ^ (-6 : ℝ) else 0 := rfl

/-- The Section 4.1 Pareto density is everywhere nonnegative. -/
theorem simParetoDensity_nonneg (y : ℝ) : 0 ≤ simParetoDensity y := by
  rw [simParetoDensity_def]
  split_ifs with hy
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  · exact le_rfl

/-- The Section 4.1 Pareto density is Borel measurable. -/
theorem measurable_simParetoDensity : Measurable simParetoDensity :=
  Measurable.ite measurableSet_Ici
    (measurable_const.mul ((measurable_id.div_const 2).pow_const (-6))) measurable_const

private lemma rpow_neg_six_div_two (y : ℝ) :
    (5 / 2 : ℝ) * (y / 2) ^ (-6 : ℝ) = 160 * y ^ (-6 : ℝ) := by
  have h1 : (y / 2) ^ (-6 : ℝ) = ((y / 2) ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]; rfl
  have h2 : y ^ (-6 : ℝ) = (y ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]; rfl
  rw [h1, h2]; ring

private lemma rpow_neg_five_div_two (y : ℝ) :
    (y / 2) ^ (-5 : ℝ) = 32 * y ^ (-5 : ℝ) := by
  have h1 : (y / 2) ^ (-5 : ℝ) = ((y / 2) ^ (5 : ℕ))⁻¹ := by
    rw [show (-5 : ℝ) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]; rfl
  have h2 : y ^ (-5 : ℝ) = (y ^ (5 : ℕ))⁻¹ := by
    rw [show (-5 : ℝ) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg]; rfl
  rw [h1, h2]; ring

/-- For every $y \ge 2$, the tail integral of `simParetoDensity` over $(y, \infty)$ equals the
Pareto survival function $(y / 2)^{-5} = (y / 2)^{-1 / (1 / 5)}$ (line 425). -/
theorem setIntegral_Ioi_simParetoDensity {y : ℝ} (hy : 2 ≤ y) :
    (∫ t in Ioi y, simParetoDensity t) = (y / 2) ^ (-5 : ℝ) := by
  have hcongr : ∫ t in Ioi y, simParetoDensity t = ∫ t in Ioi y, 160 * t ^ (-6 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [simParetoDensity_def, ite_eq_left (hy.trans (mem_Ioi.mp ht).le), rpow_neg_six_div_two]
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-6 : ℝ) < -1) (by linarith : 0 < y),
    show (-6 : ℝ) + 1 = -5 by norm_num, rpow_neg_five_div_two]
  ring

/-- The Section 4.1 Pareto density integrates to $1$ over $\mathbb{R}$. -/
theorem integral_simParetoDensity : (∫ y, simParetoDensity y) = 1 := by
  have hind : simParetoDensity =
      (Ici 2).indicator (fun y ↦ (5 / 2 : ℝ) * (y / 2) ^ (-6 : ℝ)) := by
    ext y; simp [simParetoDensity_def, Set.indicator_apply]
  have hset : (∫ y in Ioi (2 : ℝ), (5 / 2 : ℝ) * (y / 2) ^ (-6 : ℝ)) =
      ∫ y in Ioi (2 : ℝ), simParetoDensity y :=
    setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      rw [simParetoDensity_def, ite_eq_left (mem_Ioi.mp hy).le]
  rw [hind, integral_indicator measurableSet_Ici, ← setIntegral_congr_set Ioi_ae_eq_Ici, hset,
    setIntegral_Ioi_simParetoDensity le_rfl, div_self two_ne_zero, Real.one_rpow]

/-- The Section 4.1 Pareto density is regularly varying at $+\infty$ of index
$-1 / (1 / 5) - 1 = -6$, satisfying the density regular-variation condition of $(A_1)$ with
$\gamma_Y = 1/5$. -/
theorem isRegularlyVarying_simParetoDensity :
    IsRegularlyVarying simParetoDensity (-1 / (1 / 5 : ℝ) - 1) := by
  rw [show -1 / (1 / 5 : ℝ) - 1 = -6 by norm_num]
  have hrv : IsRegularlyVarying (fun y : ℝ ↦ 160 * y ^ (-6 : ℝ)) (-6) := by
    simpa only [zero_add] using
      (isSlowlyVarying_const (by norm_num : (0 : ℝ) < 160)).isRegularlyVarying.mul
        (isRegularlyVarying_rpow (-6))
  refine hrv.congr ((eventually_ge_atTop (2 : ℝ)).mono fun y hy ↦ ?_)
  dsimp only; rw [simParetoDensity_def, ite_eq_left hy, rpow_neg_six_div_two]

/-- For $\gamma_Y = 1/5$, the power link function $g_c(t) = t^c$ satisfies Assumption $(A_2)$ for
every $c \in (0, 3/2)$ (in particular for the three simulation exponents
$c \in \{1, 1/2, 1/4\}$ of line 424). -/
theorem assumptionA2_rpow_of_lt {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < 3 / 2) :
    AssumptionA2 (fun t : ℝ ↦ t ^ c) (1 / 5) c :=
  ⟨hc_pos, by linarith, measurable_id.pow_const c, isRegularlyVarying_rpow c⟩

/-- Verification of Assumption $(A_2)$ for the three simulation link exponents
$c \in \{1, 1/2, 1/4\}$ with $\gamma_Y = 1/5$ (line 424). -/
theorem assumptionA2_sim_exponents :
    AssumptionA2 (fun t : ℝ ↦ t ^ (1 : ℝ)) (1 / 5) 1 ∧
      AssumptionA2 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (1 / 5) (1 / 2) ∧
      AssumptionA2 (fun t : ℝ ↦ t ^ (1 / 4 : ℝ)) (1 / 5) (1 / 4) :=
  ⟨assumptionA2_rpow_of_lt (by norm_num) (by norm_num),
    assumptionA2_rpow_of_lt (by norm_num) (by norm_num),
    assumptionA2_rpow_of_lt (by norm_num) (by norm_num)⟩

private lemma sum_fin_ite_lt {p k : ℕ} (hkp : k ≤ p) (c : ℝ) :
    (∑ j : Fin p, if j.1 < k then c else 0) = (k : ℝ) * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then c else 0) p, ← Finset.sum_filter]
  have hfilt : (Finset.range p).filter (· < k) = Finset.range k := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The Section 4.1 true direction $\beta_{\mathrm{sim}} = (1, 1, 0, \dots, 0)^\top / \sqrt{2}$
in $\mathbb{R}^p$ (line 449). -/
def simTrueBeta (p : ℕ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j : Fin p ↦ if j.1 < 2 then 1 / √2 else 0

/-- Definitional expansion of `simTrueBeta`. -/
theorem simTrueBeta_def (p : ℕ) :
    simTrueBeta p = WithLp.toLp 2 fun j : Fin p ↦ if j.1 < 2 then 1 / √2 else 0 := rfl

@[simp, grind =]
theorem simTrueBeta_apply {p : ℕ} (j : Fin p) :
    simTrueBeta p j = if j.1 < 2 then 1 / √2 else 0 := rfl

/-- For $p \ge 2$, the true simulation direction $\beta_{\mathrm{sim}}$ has unit Euclidean norm. -/
theorem norm_simTrueBeta {p : ℕ} (hp : 2 ≤ p) : ‖simTrueBeta p‖ = 1 := by
  have hsq : ‖simTrueBeta p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : (∑ j : Fin p, ‖simTrueBeta p j‖ ^ 2) =
        ∑ j : Fin p, if j.1 < 2 then (1 / √2) ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [simTrueBeta_apply, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
    rw [hterm, sum_fin_ite_lt hp, one_div, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [norm_nonneg (simTrueBeta p)]

/-- The Section 4.1 mismatched prior direction
$\tilde\beta_{\mathrm{sim}} = (1, \dots, 1, 0, \dots, 0)^\top / \sqrt{p / 2}$ with the first $p/2$
coordinates equal to $1 / \sqrt{p / 2}$ (line 451). -/
def simMismatchedBeta (p : ℕ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j : Fin p ↦ if j.1 < p / 2 then 1 / √((p : ℝ) / 2) else 0

/-- Definitional expansion of `simMismatchedBeta`. -/
theorem simMismatchedBeta_def (p : ℕ) :
    simMismatchedBeta p =
      WithLp.toLp 2 fun j : Fin p ↦ if j.1 < p / 2 then 1 / √((p : ℝ) / 2) else 0 := rfl

@[simp, grind =]
theorem simMismatchedBeta_apply {p : ℕ} (j : Fin p) :
    simMismatchedBeta p j = if j.1 < p / 2 then 1 / √((p : ℝ) / 2) else 0 := rfl

/-- For even $p \ge 2$, the mismatched prior direction $\tilde\beta_{\mathrm{sim}}$ has unit
Euclidean norm. -/
theorem norm_simMismatchedBeta {p : ℕ} (hp : 2 ≤ p) (heven : Even p) :
    ‖simMismatchedBeta p‖ = 1 := by
  obtain ⟨m, rfl⟩ := heven
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hdiv : (m + m) / 2 = m := by omega
  have hcast : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  have hsq : ‖simMismatchedBeta (m + m)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : (∑ j : Fin (m + m), ‖simMismatchedBeta (m + m) j‖ ^ 2) =
        ∑ j : Fin (m + m), if j.1 < m then (1 / √(m : ℝ)) ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [simMismatchedBeta_apply, hdiv, hcast, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
    rw [hterm, sum_fin_ite_lt (by omega : m ≤ m + m), one_div, inv_pow,
      Real.sq_sqrt hm_pos.le, mul_inv_cancel₀ hm_pos.ne']
  nlinarith [norm_nonneg (simMismatchedBeta (m + m))]

/-- For $p \ge 4$, the squared cosine similarity between the mismatched prior direction
$\tilde\beta_{\mathrm{sim}}$ and the true direction $\beta_{\mathrm{sim}}$ equals
$\langle \tilde\beta_{\mathrm{sim}}, \beta_{\mathrm{sim}} \rangle^2 = 4 / p$
(verifying line 506). -/
theorem inner_simMismatchedBeta_simTrueBeta_sq {p : ℕ} (hp : 4 ≤ p) :
    ⟪simMismatchedBeta p, simTrueBeta p⟫ ^ 2 = 4 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hinner : ⟪simMismatchedBeta p, simTrueBeta p⟫ =
      (2 : ℝ) * ((1 / √((p : ℝ) / 2)) * (1 / √2)) := by
    rw [PiLp.inner_apply]
    have hterm : (∑ j : Fin p, ⟪simMismatchedBeta p j, simTrueBeta p j⟫) =
        ∑ j : Fin p, if j.1 < 2 then (1 / √((p : ℝ) / 2)) * (1 / √2) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change simTrueBeta p j * simMismatchedBeta p j = _
      rw [simTrueBeta_apply, simMismatchedBeta_apply]
      by_cases hj : j.1 < 2
      · simp [hj, show j.1 < p / 2 by omega, mul_comm]
      · simp [hj]
    rw [hterm, sum_fin_ite_lt (by omega : 2 ≤ p)]; norm_num
  rw [hinner, mul_pow, mul_pow, one_div, one_div, inv_pow, inv_pow,
    Real.sq_sqrt (div_nonneg hp_pos.le zero_le_two), Real.sq_sqrt zero_le_two]
  field_simp [hp_pos.ne']; ring

end Papers.arxiv_2403_09503

end
