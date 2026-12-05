module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Zhiyanov, A. V. Shklyaev, "On
   Asymptotic Behavior of Extinction Moment of Critical Bisexual Branching Process in Random
   Environment", arXiv:2411.07737, https://arxiv.org/abs/2411.07737. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.Martingale.VonBahrEsseen
public import Mathlib.Basic.Real.Basic
public import TauCeti.Probability.Distributions.Levy.Cdf

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.FunctionalLimit.PathSlutsky
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Auxiliary Inequalities, Tail Asymptotics, and Brownian Infimum Reflection Law

Formalizes the auxiliary results and distributional bridges needed for the extinction-moment
asymptotics of a critical bisexual branching process in a random environment:

1. **Tail asymptotics (`tendsto_rpow_mul_measureReal_gt_zero` and variants)**:
   for any real random variable `ξ` with `E[|ξ|^α] < ∞` (`α > 0`),
   `t^α * P {t < ξ} → 0` and `t^α * P {t ≤ ξ} → 0` as `t → ∞`, together with the `ℕ`-indexed
   and nonnegative specializations.
2. **Convexity power-sum inequality (`sum_rpow_le_card_mul_sum_rpow` and variants)**:
   `(∑ i ∈ s, x i)^α ≤ (#s)^(α - 1) * ∑ i ∈ s, (x i)^α` for `x i ≥ 0` and `1 ≤ α`.
3. **Marcinkiewicz–Zygmund inequality (`integral_abs_sum_rpow_le_of_indep`,
   `exists_marcinkiewicz_zygmund_const`)**: for `1 ≤ α ≤ 2` and mutually independent centered
   random variables with finite `α`-th absolute moments,
   `(E[|∑ X_i|])^α ≤ E[|∑ X_i|^α] ≤ 2^(2 - α) * ∑ E[|X_i|^α]`.
4. **Brownian infimum reflection and Lévy CDF bridge**: negation symmetry of Wiener measure,
   Bachelier reflection formula for `ContinuousMap.infVal` under `stdWienerMeasure` and
   `wienerMeasure v`, continuity and atomlessness of the Wiener infimum and Lévy laws, and
   matching of the normalized hitting-time distribution with `TauCeti.Probability.levyMeasure`.

All declarations depend only on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_07737

/-! ### Tail probability asymptotics from finite moments -/

section TailAsymptotics

/-- Tail-probability asymptotic for a real random variable with finite positive absolute moment:
if `0 < α`, `AEMeasurable ξ P`, and `Integrable (fun ω ↦ |ξ ω| ^ α) P`, then
`t ^ α * P.real {ω | t < ξ ω} → 0` as `t → ∞`. -/
theorem tendsto_rpow_mul_measureReal_gt_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ} {α : ℝ}
    (hα : 0 < α) (h_meas : AEMeasurable ξ P)
    (h_int : Integrable (fun ω ↦ |ξ ω| ^ α) P) :
    Tendsto (fun t : ℝ ↦ t ^ α * P.real {ω | t < ξ ω}) atTop (𝓝 0) := by
  let ξ' : Ω → ℝ := h_meas.mk ξ
  have hξ'_meas : Measurable ξ' := h_meas.measurable_mk
  have hξ'_ae : ξ =ᵐ[P] ξ' := h_meas.ae_eq_mk
  let g : Ω → ℝ := fun ω ↦ |ξ' ω| ^ α
  have hg_meas : Measurable g :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).measurable.comp hξ'_meas
  have hg_int : Integrable g P :=
    h_int.congr (hξ'_ae.mono fun ω hω ↦ by dsimp [g]; rw [hω])
  let F : ℝ → Ω → ℝ := fun t ω ↦ ({ω' | t < ξ' ω'}).indicator g ω
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) P := fun t ↦
    (hg_meas.indicator (measurableSet_lt measurable_const hξ'_meas)).aestronglyMeasurable
  have hF_bound : ∀ t : ℝ, ∀ᵐ ω ∂P, ‖F t ω‖ ≤ g ω := fun t ↦
    Eventually.of_forall fun ω ↦ by
      dsimp [F]
      rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
      rw [Set.indicator_apply]
      split_ifs
      · exact le_rfl
      · positivity
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ F t ω) atTop (𝓝 0) :=
    Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' <|
      eventually_atTop.mpr ⟨ξ' ω + 1, fun t ht ↦ by
        have hnot : ω ∉ {ω' | t < ξ' ω'} := by
          simp only [Set.mem_ofPred_eq, not_lt]
          linarith
        exact (Set.indicator_of_notMem hnot g).symm⟩
  have h_tendsto_int : Tendsto (fun t : ℝ ↦ ∫ ω, F t ω ∂P) atTop (𝓝 0) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence (l := atTop) g
      (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) hg_int hF_lim
    simpa only [integral_zero] using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tendsto_int
    (eventually_atTop.mpr ⟨1, fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) α) measureReal_nonneg⟩)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  let S : Set Ω := {ω | t < ξ' ω}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hξ'_meas
  have hset_ae : ({ω | t < ξ ω} : Set Ω) =ᵐ[P] S :=
    hξ'_ae.mono fun ω (hω : ξ ω = ξ' ω) ↦ by simp only [Set.mem_ofPred_eq, S, hω]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P.restrict S) (f := g)
    (Eventually.of_forall fun _ ↦ by positivity) hg_int.restrict (t ^ α)
  have h_inter : {ω | t ^ α ≤ g ω} ∩ S = S := by
    ext ω
    refine ⟨fun h ↦ h.2, fun hω ↦ ⟨?_, hω⟩⟩
    have hlt : t < ξ' ω := hω
    have hle : t ≤ |ξ' ω| := hlt.le.trans (le_abs_self (ξ' ω))
    exact Real.rpow_le_rpow ht_pos.le hle hα.le
  rw [measureReal_restrict_apply (measurableSet_le measurable_const hg_meas), h_inter] at hmarkov
  calc
    t ^ α * P.real {ω | t < ξ ω} = t ^ α * P.real S := by rw [measureReal_congr hset_ae]
    _ ≤ ∫ ω in S, g ω ∂P := hmarkov
    _ = ∫ ω, F t ω ∂P := (integral_indicator hS).symm

/-- Non-strict tail-probability asymptotic for a real random variable with finite positive
absolute moment: under the hypotheses of `tendsto_rpow_mul_measureReal_gt_zero`,
`t ^ α * P.real {ω | t ≤ ξ ω} → 0` as `t → ∞`. -/
theorem tendsto_rpow_mul_measureReal_ge_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ} {α : ℝ}
    (hα : 0 < α) (h_meas : AEMeasurable ξ P)
    (h_int : Integrable (fun ω ↦ |ξ ω| ^ α) P) :
    Tendsto (fun t : ℝ ↦ t ^ α * P.real {ω | t ≤ ξ ω}) atTop (𝓝 0) := by
  let ξ' : Ω → ℝ := h_meas.mk ξ
  have hξ'_meas : Measurable ξ' := h_meas.measurable_mk
  have hξ'_ae : ξ =ᵐ[P] ξ' := h_meas.ae_eq_mk
  let g : Ω → ℝ := fun ω ↦ |ξ' ω| ^ α
  have hg_meas : Measurable g :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).measurable.comp hξ'_meas
  have hg_int : Integrable g P :=
    h_int.congr (hξ'_ae.mono fun ω hω ↦ by dsimp [g]; rw [hω])
  let F : ℝ → Ω → ℝ := fun t ω ↦ ({ω' | t ≤ ξ' ω'}).indicator g ω
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) P := fun t ↦
    (hg_meas.indicator (measurableSet_le measurable_const hξ'_meas)).aestronglyMeasurable
  have hF_bound : ∀ t : ℝ, ∀ᵐ ω ∂P, ‖F t ω‖ ≤ g ω := fun t ↦
    Eventually.of_forall fun ω ↦ by
      dsimp [F]
      rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
      rw [Set.indicator_apply]
      split_ifs
      · exact le_rfl
      · positivity
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ F t ω) atTop (𝓝 0) :=
    Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' <|
      eventually_atTop.mpr ⟨ξ' ω + 1, fun t ht ↦ by
        have hnot : ω ∉ {ω' | t ≤ ξ' ω'} := by
          simp only [Set.mem_ofPred_eq, not_le]
          linarith
        exact (Set.indicator_of_notMem hnot g).symm⟩
  have h_tendsto_int : Tendsto (fun t : ℝ ↦ ∫ ω, F t ω ∂P) atTop (𝓝 0) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence (l := atTop) g
      (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) hg_int hF_lim
    simpa only [integral_zero] using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tendsto_int
    (eventually_atTop.mpr ⟨1, fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) α) measureReal_nonneg⟩)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  let S : Set Ω := {ω | t ≤ ξ' ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const hξ'_meas
  have hset_ae : ({ω | t ≤ ξ ω} : Set Ω) =ᵐ[P] S :=
    hξ'_ae.mono fun ω (hω : ξ ω = ξ' ω) ↦ by simp only [Set.mem_ofPred_eq, S, hω]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P.restrict S) (f := g)
    (Eventually.of_forall fun _ ↦ by positivity) hg_int.restrict (t ^ α)
  have h_inter : {ω | t ^ α ≤ g ω} ∩ S = S := by
    ext ω
    refine ⟨fun h ↦ h.2, fun hω ↦ ⟨?_, hω⟩⟩
    have hle : t ≤ |ξ' ω| := (hω : t ≤ ξ' ω).trans (le_abs_self (ξ' ω))
    exact Real.rpow_le_rpow ht_pos.le hle hα.le
  rw [measureReal_restrict_apply (measurableSet_le measurable_const hg_meas), h_inter] at hmarkov
  calc
    t ^ α * P.real {ω | t ≤ ξ ω} = t ^ α * P.real S := by rw [measureReal_congr hset_ae]
    _ ≤ ∫ ω in S, g ω ∂P := hmarkov
    _ = ∫ ω, F t ω ∂P := (integral_indicator hS).symm

/-- Natural-number indexed specialization of `tendsto_rpow_mul_measureReal_gt_zero`. -/
theorem tendsto_natCast_rpow_mul_measureReal_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ} {α : ℝ}
    (hα : 0 < α) (h_meas : AEMeasurable ξ P)
    (h_int : Integrable (fun ω ↦ |ξ ω| ^ α) P) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * P.real {ω | (n : ℝ) < ξ ω}) atTop (𝓝 0) :=
  (tendsto_rpow_mul_measureReal_gt_zero hα h_meas h_int).comp tendsto_natCast_atTop_atTop

/-- Almost-everywhere nonnegative specialization of `tendsto_rpow_mul_measureReal_gt_zero`. -/
theorem tendsto_rpow_mul_measureReal_gt_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ} {α : ℝ}
    (hα : 0 < α) (h_nonneg : 0 ≤ᵐ[P] ξ) (h_meas : AEMeasurable ξ P)
    (h_int : Integrable (fun ω ↦ ξ ω ^ α) P) :
    Tendsto (fun t : ℝ ↦ t ^ α * P.real {ω | t < ξ ω}) atTop (𝓝 0) :=
  tendsto_rpow_mul_measureReal_gt_zero hα h_meas
    (h_int.congr (h_nonneg.mono fun ω (hω : 0 ≤ ξ ω) ↦ by dsimp; rw [abs_of_nonneg hω]))

/-- Natural-number indexed specialization of `tendsto_rpow_mul_measureReal_gt_of_nonneg`. -/
theorem tendsto_natCast_rpow_mul_measureReal_gt_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ} {α : ℝ}
    (hα : 0 < α) (h_nonneg : 0 ≤ᵐ[P] ξ) (h_meas : AEMeasurable ξ P)
    (h_int : Integrable (fun ω ↦ ξ ω ^ α) P) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * P.real {ω | (n : ℝ) < ξ ω}) atTop (𝓝 0) :=
  (tendsto_rpow_mul_measureReal_gt_of_nonneg hα h_nonneg h_meas h_int).comp
    tendsto_natCast_atTop_atTop

end TailAsymptotics

/-! ### Convexity inequality for powers of finite nonnegative sums -/

section PowerSumInequality

/-- For nonnegative terms `x i` (`i ∈ s`) and exponent `α ≥ 1`,
`(∑ i ∈ s, x i) ^ α ≤ (s.card : ℝ) ^ (α - 1) * ∑ i ∈ s, x i ^ α`. -/
theorem sum_rpow_le_card_mul_sum_rpow
    {ι : Type*} (s : Finset ι) (x : ι → ℝ) {α : ℝ}
    (hα : 1 ≤ α) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i) ^ α ≤ (s.card : ℝ) ^ (α - 1) * ∑ i ∈ s, x i ^ α :=
  Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := s) (f := x) hα hx

/-- `Finset.range n` specialization of `sum_rpow_le_card_mul_sum_rpow`. -/
theorem sum_range_rpow_le
    (n : ℕ) (x : ℕ → ℝ) {α : ℝ}
    (hα : 1 ≤ α) (hx : ∀ i ∈ Finset.range n, 0 ≤ x i) :
    (∑ i ∈ Finset.range n, x i) ^ α ≤
      (n : ℝ) ^ (α - 1) * ∑ i ∈ Finset.range n, x i ^ α := by
  simpa only [Finset.card_range] using
    sum_rpow_le_card_mul_sum_rpow (Finset.range n) x hα hx

/-- Binary power-sum inequality: for `0 ≤ a`, `0 ≤ b`, and `1 ≤ α`,
`(a + b) ^ α ≤ 2 ^ (α - 1) * (a ^ α + b ^ α)`. -/
theorem sum_two_rpow_le {a b α : ℝ} (hα : 1 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ α ≤ (2 : ℝ) ^ (α - 1) * (a ^ α + b ^ α) := by
  let x : Fin 2 → ℝ := ![a, b]
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ x i := fun i _ ↦ by
    fin_cases i <;> assumption
  have h := sum_rpow_le_card_mul_sum_rpow Finset.univ x hα hx
  simpa [x, Fin.sum_univ_two] using h

end PowerSumInequality

/-! ### Jensen and Marcinkiewicz–Zygmund moment inequalities -/

section MarcinkiewiczZygmund

/-- Integrability of `|∑ i ∈ s, X i| ^ α` (`1 ≤ α`) whenever each `X i` is `AEMeasurable` and
has finite `α`-th absolute moment. -/
theorem integrable_abs_sum_rpow
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}
    {s : Finset ι} {α : ℝ} (hα : 1 ≤ α)
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ |X i ω| ^ α) P) :
    Integrable (fun ω ↦ |∑ i ∈ s, X i ω| ^ α) P := by
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P := by
    convert Finset.aemeasurable_sum s fun i hi ↦ h_meas i hi
    simp only [Finset.sum_apply]
  have haesm : AEStronglyMeasurable (fun ω ↦ |∑ i ∈ s, X i ω| ^ α) P :=
    ((continuous_abs.rpow_const
      fun _ ↦ Or.inr (zero_le_one.trans hα)).aemeasurable.comp_aemeasurable
      hsum_meas).aestronglyMeasurable
  have hbound_int :
      Integrable (fun ω ↦ (s.card : ℝ) ^ (α - 1) * ∑ i ∈ s, |X i ω| ^ α) P :=
    (integrable_finsetSum s fun i hi ↦ h_int i hi).const_mul _
  refine hbound_int.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
  calc
    |∑ i ∈ s, X i ω| ^ α ≤ (∑ i ∈ s, |X i ω|) ^ α :=
      Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ s) (zero_le_one.trans hα)
    _ ≤ (s.card : ℝ) ^ (α - 1) * ∑ i ∈ s, |X i ω| ^ α :=
      sum_rpow_le_card_mul_sum_rpow s (fun i ↦ |X i ω|) hα fun _ _ ↦ abs_nonneg _

/-- Jensen inequality for `x ↦ x ^ α` (`1 ≤ α`) applied to `|f|`:
`(∫ ω, |f ω| ∂P) ^ α ≤ ∫ ω, |f ω| ^ α ∂P`. -/
theorem abs_integral_rpow_le_integral_abs_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {α : ℝ} (hα : 1 ≤ α)
    (h_int : Integrable (fun ω ↦ |f ω| ^ α) P) :
    (∫ ω, |f ω| ∂P) ^ α ≤ ∫ ω, |f ω| ^ α ∂P := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have h_abs_eq : (fun ω ↦ |f ω|) = fun ω ↦ (|f ω| ^ α) ^ α⁻¹ := by
    ext ω
    exact (Real.rpow_rpow_inv (abs_nonneg (f ω)) hα_pos.ne').symm
  have h_abs_aesm : AEStronglyMeasurable (fun ω ↦ |f ω|) P := by
    rw [h_abs_eq]
    exact (h_int.aestronglyMeasurable.aemeasurable.pow_const α⁻¹).aestronglyMeasurable
  have h_abs_int : Integrable (fun ω ↦ |f ω|) P := by
    refine ((integrable_const (1 : ℝ)).add h_int).mono' h_abs_aesm
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg (f ω))]
    simp only [Pi.add_apply]
    rcases le_total |f ω| 1 with hle | hge
    · linarith [Real.rpow_nonneg (abs_nonneg (f ω)) α]
    · have hpow : |f ω| ≤ |f ω| ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge hα
      linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Ici 0) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hα_pos.le).continuousOn
  exact (convexOn_rpow hα).map_integral_le hcont isClosed_Ici
    (Eventually.of_forall fun ω ↦ abs_nonneg (f ω)) h_abs_int h_int

/-- Marcinkiewicz–Zygmund upper `L^α` inequality for `1 ≤ α ≤ 2` and mutually independent
centered real random variables:
`∫ ω, |∑ i ∈ s, X i ω| ^ α ∂P ≤ 2 ^ (2 - α) * ∑ i ∈ s, ∫ ω, |X i ω| ^ α ∂P`. -/
theorem integral_abs_sum_rpow_le_of_indep
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X P) {s : Finset ι} {α : ℝ}
    (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2)
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) P)
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ |X i ω| ^ α) P)
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) :
    ∫ ω, |∑ i ∈ s, X i ω| ^ α ∂P ≤ (2 : ℝ) ^ (2 - α) * ∑ i ∈ s, ∫ ω, |X i ω| ^ α ∂P := by
  rcases eq_or_lt_of_le hα₁ with rfl | hα_gt
  · have h_abs_int : ∀ i ∈ s, Integrable (fun ω ↦ |X i ω|) P := fun i hi ↦ by
      simpa only [Real.rpow_one] using h_int i hi
    have hsum_int : Integrable (fun ω ↦ |∑ i ∈ s, X i ω|) P := by
      simpa only [Real.rpow_one] using integrable_abs_sum_rpow le_rfl h_meas h_int
    have h_tri : ∫ ω, |∑ i ∈ s, X i ω| ∂P ≤ ∑ i ∈ s, ∫ ω, |X i ω| ∂P := by
      calc
        ∫ ω, |∑ i ∈ s, X i ω| ∂P ≤ ∫ ω, ∑ i ∈ s, |X i ω| ∂P :=
          integral_mono hsum_int (integrable_finsetSum s h_abs_int)
            fun ω ↦ Finset.abs_sum_le_sum_abs _ s
        _ = ∑ i ∈ s, ∫ ω, |X i ω| ∂P := integral_finsetSum s h_abs_int
    have h_nonneg : 0 ≤ ∑ i ∈ s, ∫ ω, |X i ω| ∂P :=
      Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ abs_nonneg (X i ω)
    simp only [Real.rpow_one]
    rw [show (2 : ℝ) ^ (2 - (1 : ℝ)) = 2 by norm_num]
    linarith
  · exact h_indep.integral_abs_sum_rpow_le hα_gt hα₂ h_meas h_int h_mean

/-- Existential form of the Marcinkiewicz–Zygmund inequality for `1 ≤ α ≤ 2`. -/
theorem exists_marcinkiewicz_zygmund_const {α : ℝ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ 2) :
    ∃ c > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ}, iIndepFun X P → (∀ i, AEMeasurable (X i) P) →
      (∀ i, Integrable (fun ω ↦ |X i ω| ^ α) P) → (∀ i, ∫ ω, X i ω ∂P = 0) →
      ∀ n : ℕ,
        (∫ ω, |∑ i ∈ Finset.range n, X i ω| ∂P) ^ α ≤
          ∫ ω, |∑ i ∈ Finset.range n, X i ω| ^ α ∂P ∧
        ∫ ω, |∑ i ∈ Finset.range n, X i ω| ^ α ∂P ≤
          c * ∑ i ∈ Finset.range n, ∫ ω, |X i ω| ^ α ∂P := by
  refine ⟨(2 : ℝ) ^ (2 - α), by positivity, fun h_indep h_meas h_int h_mean n ↦ ?_⟩
  have hsum_int := integrable_abs_sum_rpow (s := Finset.range n) hα₁
    (fun i _ ↦ h_meas i) (fun i _ ↦ h_int i)
  refine ⟨abs_integral_rpow_le_integral_abs_rpow hα₁ hsum_int, ?_⟩
  exact integral_abs_sum_rpow_le_of_indep h_indep hα₁ hα₂
    (fun i _ ↦ h_meas i) (fun i _ ↦ h_int i) (fun i _ ↦ h_mean i)

end MarcinkiewiczZygmund

/-! ### Brownian infimum reflection law and Lévy CDF bridge -/

section BrownianInfimumReflection

/-- Negation invariance of the variance-`v` Wiener measure on `C(unitInterval, ℝ)`. -/
theorem map_neg_wienerMeasure (v : ℝ≥0) :
    (ProbabilityTheory.wienerMeasure v : Measure C(unitInterval, ℝ)).map Neg.neg =
      ProbabilityTheory.wienerMeasure v := by
  have hneg : (Neg.neg : C(unitInterval, ℝ) → C(unitInterval, ℝ)) = fun γ ↦ (-1 : ℝ) • γ := by
    ext γ t
    simp
  rw [hneg, ProbabilityTheory.coe_map_smul_wienerMeasure v (-1)]
  simp

/-- Above zero, the cumulative mass `P(inf_{t ∈ [0, 1]} W_t ≤ y)` under `stdWienerMeasure` is
`1`. -/
theorem measureReal_infVal_stdWienerMeasure_Iic_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    ((ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map
      ContinuousMap.infVal).real (Set.Iic y) = 1 := by
  rw [map_measureReal_apply ContinuousMap.measurable_infVal measurableSet_Iic]
  have hsub : {γ : C(unitInterval, ℝ) | γ 0 = 0} ⊆ ContinuousMap.infVal ⁻¹' Set.Iic y := by
    intro γ hγ
    simp only [Set.mem_preimage, Set.mem_Iic]
    exact (γ.infVal_le_apply 0).trans (hγ ▸ hy)
  have hle1 : (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).real
      (ContinuousMap.infVal ⁻¹' Set.Iic y) ≤ 1 := by
    simpa only [probReal_univ] using
      measureReal_mono (μ := (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)))
        (Set.subset_univ _)
  have hge1 : 1 ≤ (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).real
      (ContinuousMap.infVal ⁻¹' Set.Iic y) := by
    have h0 : (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).real
        {γ : C(unitInterval, ℝ) | γ 0 = 0} = 1 := by
      rw [measureReal_def, ProbabilityTheory.wienerMeasure_eval_zero_eq_one 1, ENNReal.toReal_one]
    exact h0 ▸ measureReal_mono hsub
  exact le_antisymm hle1 hge1

/-- Bachelier reflection formula for the path infimum under standard Wiener measure:
for `y ≤ 0`, `P(inf_{t ∈ [0, 1]} W_t ≤ y) = erfc (-y / √2)`. -/
theorem measureReal_infVal_stdWienerMeasure_Iic {y : ℝ} (hy : y ≤ 0) :
    ((ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map
      ContinuousMap.infVal).real (Set.Iic y) = TauCeti.Real.erfc (-y / √2) := by
  have hW_law := ProbabilityTheory.hasLaw_unitIntervalRestrict_stdWienerMeasure
    ProbabilityTheory.isPreBrownianReal_gluedWienerProcess
    ProbabilityTheory.continuous_gluedWienerProcess
  have hsup_eq (ω : ℕ → C(unitInterval, ℝ)) :
      (ProbabilityTheory.unitIntervalRestrict ProbabilityTheory.gluedWienerProcess
        ProbabilityTheory.continuous_gluedWienerProcess ω).supVal =
        ProbabilityTheory.processRunningMax ProbabilityTheory.gluedWienerProcess 1 ω := by
    rw [ContinuousMap.supVal_def, ProbabilityTheory.processRunningMax_def]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_Icc,
      ProbabilityTheory.unitIntervalRestrict_apply]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨⟨t.1, t.2.1⟩, ⟨zero_le, by exact_mod_cast t.2.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t.1, ⟨t.2, by exact_mod_cast ht.2⟩⟩, rfl⟩
  have hfilt :=
    ProbabilityTheory.isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      fun t ↦ (ProbabilityTheory.measurable_gluedWienerProcess t).stronglyMeasurable
  have hrefl := hfilt.measure_le_processRunningMax_eq_two_mul
    ProbabilityTheory.continuous_gluedWienerProcess
    ProbabilityTheory.gluedWienerProcess_zero zero_lt_one (neg_nonneg.mpr hy)
  have hrefl_real :
      ProbabilityTheory.stdWienerInfinitePi.real
        {ω | -y ≤ ProbabilityTheory.processRunningMax ProbabilityTheory.gluedWienerProcess 1 ω} =
        2 * ProbabilityTheory.stdWienerInfinitePi.real
          {ω | -y ≤ ProbabilityTheory.gluedWienerProcess 1 ω} := by
    rw [measureReal_def, hrefl, ENNReal.toReal_mul, ENNReal.toReal_ofNat, measureReal_def]
  have hlaw1 : HasLaw (ProbabilityTheory.gluedWienerProcess 1) (gaussianReal 0 1)
      ProbabilityTheory.stdWienerInfinitePi := by
    have h01 := ProbabilityTheory.hasLaw_sub_gluedWienerProcess zero_le_one
    have h_eq : ProbabilityTheory.gluedWienerProcess 1 - ProbabilityTheory.gluedWienerProcess 0 =
        ProbabilityTheory.gluedWienerProcess 1 := by
      ext ω
      simp [ProbabilityTheory.gluedWienerProcess_zero]
    rw [h_eq, tsub_zero] at h01
    exact h01
  have h_gauss : ProbabilityTheory.stdWienerInfinitePi.real
      {ω | -y ≤ ProbabilityTheory.gluedWienerProcess 1 ω} =
      TauCeti.Real.erfc (-y / √2) / 2 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := (1 : ℝ≥0)) one_ne_zero
    have hev : {ω | -y ≤ ProbabilityTheory.gluedWienerProcess 1 ω} =
        ProbabilityTheory.gluedWienerProcess 1 ⁻¹' Set.Ici (-y) := rfl
    rw [hev, ← map_measureReal_apply (ProbabilityTheory.measurable_gluedWienerProcess 1)
      measurableSet_Ici, hlaw1.map_eq, measureReal_congr Ioi_ae_eq_Ici.symm,
      TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero (-y)]
    simp
  have h_pre_neg : Neg.neg ⁻¹' (ContinuousMap.infVal ⁻¹' Set.Iic y) =
      {γ : C(unitInterval, ℝ) | -y ≤ γ.supVal} := by
    ext γ
    simp only [Set.mem_preimage, Set.mem_Iic, ContinuousMap.infVal_neg, neg_le, Set.mem_ofPred_eq]
  have h_pre_res : ProbabilityTheory.unitIntervalRestrict ProbabilityTheory.gluedWienerProcess
      ProbabilityTheory.continuous_gluedWienerProcess ⁻¹'
        {γ : C(unitInterval, ℝ) | -y ≤ γ.supVal} =
      {ω | -y ≤ ProbabilityTheory.processRunningMax
        ProbabilityTheory.gluedWienerProcess 1 ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hsup_eq ω]
  have hres_meas : Measurable (ProbabilityTheory.unitIntervalRestrict
      ProbabilityTheory.gluedWienerProcess ProbabilityTheory.continuous_gluedWienerProcess) :=
    ProbabilityTheory.measurable_unitIntervalRestrict
      ProbabilityTheory.continuous_gluedWienerProcess
      ProbabilityTheory.measurable_gluedWienerProcess
  calc
    ((ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map
        ContinuousMap.infVal).real (Set.Iic y)
      = (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).real
          (ContinuousMap.infVal ⁻¹' Set.Iic y) :=
          map_measureReal_apply ContinuousMap.measurable_infVal measurableSet_Iic
    _ = ((ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map Neg.neg).real
          (ContinuousMap.infVal ⁻¹' Set.Iic y) := by rw [map_neg_wienerMeasure 1]
    _ = (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).real
          (Neg.neg ⁻¹' (ContinuousMap.infVal ⁻¹' Set.Iic y)) :=
          map_measureReal_apply measurable_neg
            (ContinuousMap.measurable_infVal measurableSet_Iic)
    _ = (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).real
          {γ : C(unitInterval, ℝ) | -y ≤ γ.supVal} := by rw [h_pre_neg]
    _ = (ProbabilityTheory.stdWienerInfinitePi.map
          (ProbabilityTheory.unitIntervalRestrict ProbabilityTheory.gluedWienerProcess
            ProbabilityTheory.continuous_gluedWienerProcess)).real
          {γ : C(unitInterval, ℝ) | -y ≤ γ.supVal} := by rw [hW_law.map_eq]
    _ = ProbabilityTheory.stdWienerInfinitePi.real
          (ProbabilityTheory.unitIntervalRestrict ProbabilityTheory.gluedWienerProcess
            ProbabilityTheory.continuous_gluedWienerProcess ⁻¹'
              {γ : C(unitInterval, ℝ) | -y ≤ γ.supVal}) :=
          map_measureReal_apply hres_meas
            (measurableSet_le measurable_const ContinuousMap.measurable_supVal)
    _ = ProbabilityTheory.stdWienerInfinitePi.real
          {ω | -y ≤ ProbabilityTheory.processRunningMax
            ProbabilityTheory.gluedWienerProcess 1 ω} := by rw [h_pre_res]
    _ = 2 * (TauCeti.Real.erfc (-y / √2) / 2) := by rw [hrefl_real, h_gauss]
    _ = TauCeti.Real.erfc (-y / √2) := by ring

/-- Exact cumulative distribution function of the path infimum `ContinuousMap.infVal` under
`wienerMeasure v` for any positive variance `v > 0`. -/
theorem cdf_map_infVal_wienerMeasure {v : ℝ≥0} (hv : 0 < v) (y : ℝ) :
    ProbabilityTheory.cdf
        ((ProbabilityTheory.wienerMeasure v : Measure C(unitInterval, ℝ)).map
          ContinuousMap.infVal) y =
      if 0 ≤ y then 1 else TauCeti.Real.erfc (-y / √(2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hsqrt_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hv_eq : Real.toNNReal (√(v : ℝ) ^ 2) * 1 = v := by
    rw [Real.sq_sqrt hv_pos.le, Real.toNNReal_coe, mul_one]
  have hmap :
      (ProbabilityTheory.wienerMeasure v : Measure C(unitInterval, ℝ)).map
          ContinuousMap.infVal =
        (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map
          (fun γ : C(unitInterval, ℝ) ↦ √(v : ℝ) * γ.infVal) := by
    have hsmul := ProbabilityTheory.coe_map_smul_wienerMeasure 1 √(v : ℝ)
    rw [hv_eq] at hsmul
    rw [← hsmul, Measure.map_map ContinuousMap.measurable_infVal
      (continuous_const_smul √(v : ℝ)).measurable]
    congr 1
    ext γ
    exact ContinuousMap.infVal_smul_of_nonneg γ hsqrt_pos.le
  rw [ProbabilityTheory.cdf_eq_real, hmap,
    map_measureReal_apply (ContinuousMap.measurable_infVal.const_mul _) measurableSet_Iic]
  have hpre : (fun γ : C(unitInterval, ℝ) ↦ √(v : ℝ) * γ.infVal) ⁻¹' Set.Iic y =
      ContinuousMap.infVal ⁻¹' Set.Iic (y / √(v : ℝ)) := by
    ext γ
    simp only [Set.mem_preimage, Set.mem_Iic, mul_comm √(v : ℝ), le_div_iff₀ hsqrt_pos]
  rw [hpre, ← map_measureReal_apply ContinuousMap.measurable_infVal measurableSet_Iic]
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
    exact measureReal_infVal_stdWienerMeasure_Iic_of_nonneg (div_nonneg hy hsqrt_pos.le)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
    have hy_neg : y / √(v : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_le.mp hy).le hsqrt_pos.le
    rw [measureReal_infVal_stdWienerMeasure_Iic hy_neg]
    congr 1
    rw [neg_div, div_div, ← Real.sqrt_mul v.coe_nonneg, mul_comm (v : ℝ) 2, neg_div]

/-- Cumulative distribution function of `ContinuousMap.infVal` under `stdWienerMeasure`. -/
theorem cdf_map_infVal_stdWienerMeasure (y : ℝ) :
    ProbabilityTheory.cdf
        ((ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map
          ContinuousMap.infVal) y =
      if 0 ≤ y then 1 else TauCeti.Real.erfc (-y / √2) := by
  simpa using cdf_map_infVal_wienerMeasure (v := 1) zero_lt_one y

/-- Continuity of the cumulative distribution function of `ContinuousMap.infVal` under
`wienerMeasure v` (`0 < v`). -/
theorem continuous_cdf_map_infVal_wienerMeasure {v : ℝ≥0} (hv : 0 < v) :
    Continuous (ProbabilityTheory.cdf
      ((ProbabilityTheory.wienerMeasure v : Measure C(unitInterval, ℝ)).map
        ContinuousMap.infVal)) := by
  have heq :
      (ProbabilityTheory.cdf
          ((ProbabilityTheory.wienerMeasure v : Measure C(unitInterval, ℝ)).map
            ContinuousMap.infVal) : ℝ → ℝ) =
        fun y ↦ TauCeti.Real.erfc (-min y 0 / √(2 * (v : ℝ))) := by
    ext y
    rw [cdf_map_infVal_wienerMeasure hv y]
    split_ifs with hy
    · simp [min_eq_right hy]
    · simp [min_eq_left (not_le.mp hy).le]
  rw [heq]
  exact TauCeti.Real.continuous_erfc.comp
    (((continuous_id.min continuous_const).neg).div_const _)

/-- Atomlessness (`NullSingletonClass`) of the law of `ContinuousMap.infVal` under
`wienerMeasure v` (`0 < v`). -/
theorem nullSingletonClass_map_infVal_wienerMeasure {v : ℝ≥0} (hv : 0 < v) :
    NullSingletonClass
      ((ProbabilityTheory.wienerMeasure v : Measure C(unitInterval, ℝ)).map
        ContinuousMap.infVal) := by
  refine ⟨fun x ↦ ?_⟩
  exact (MeasureTheory.Measure.continuousAt_cdf_iff _ x).mp
    (continuous_cdf_map_infVal_wienerMeasure hv).continuousAt

/-- Atomlessness (`NullSingletonClass`) of the centered Lévy distribution
`TauCeti.Probability.levyMeasure 0 c` for `0 < c`. -/
theorem nullSingletonClass_levyMeasure {c : ℝ} (hc : 0 < c) :
    NullSingletonClass (TauCeti.Probability.levyMeasure 0 c) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_levyMeasure hc 0
  refine ⟨fun x ↦ ?_⟩
  have hac : TauCeti.Probability.levyMeasure 0 c ≪ (volume : Measure ℝ) := by
    rw [TauCeti.Probability.levyMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _
  exact hac (measure_singleton x)

/-- Continuity of the cumulative distribution function of `TauCeti.Probability.levyMeasure 0 c`
for `0 < c`. -/
theorem continuous_cdf_levyMeasure {c : ℝ} (hc : 0 < c) :
    Continuous (ProbabilityTheory.cdf (TauCeti.Probability.levyMeasure 0 c)) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_levyMeasure hc 0
  have _ := nullSingletonClass_levyMeasure hc
  exact MeasureTheory.Measure.continuous_cdf_of_noAtoms _

/-- Limit `cdf (levyMeasure 0 c) x → 1` as `x → ∞` for `0 < c`. -/
theorem tendsto_cdf_levyMeasure_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (ProbabilityTheory.cdf (TauCeti.Probability.levyMeasure 0 c)) atTop (𝓝 1) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_levyMeasure hc 0
  exact ProbabilityTheory.tendsto_cdf_atTop _

/-- Identification of the reflected standard Brownian infimum CDF at `-(σ * √x)⁻¹` with the
Lévy distribution CDF `cdf (levyMeasure 0 (σ ^ 2)⁻¹) x` for `σ > 0` and `x > 0`. -/
theorem cdf_map_infVal_stdWienerMeasure_neg_inv_sqrt {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    ProbabilityTheory.cdf
        ((ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map
          ContinuousMap.infVal) (-(σ * √x)⁻¹) =
      ProbabilityTheory.cdf (TauCeti.Probability.levyMeasure 0 (σ ^ 2)⁻¹) x := by
  have h_arg_pos : 0 < (σ * √x)⁻¹ := inv_pos.mpr (mul_pos hσ (Real.sqrt_pos.mpr hx))
  rw [cdf_map_infVal_stdWienerMeasure,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (neg_lt_zero.mpr h_arg_pos))),
    TauCeti.Probability.cdf_levyMeasure_eq (inv_pos.mpr (pow_pos hσ 2)) 0 x,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx))]
  congr 1
  rw [neg_neg, sub_zero, Real.sqrt_div (inv_nonneg.mpr (sq_nonneg σ)), Real.sqrt_inv,
    Real.sqrt_sq hσ.le, Real.sqrt_mul zero_le_two, mul_inv]
  field_simp

end BrownianInfimumReflection

end Papers.arxiv_2411_07737
