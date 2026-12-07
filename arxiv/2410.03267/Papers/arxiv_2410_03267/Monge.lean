module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, "Optimal Transport for
   $ε$-Contaminated Credal Sets: To the Memory of Sayan Mukherjee", arXiv:2410.03267 (v3),
   https://arxiv.org/abs/2410.03267. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03267.ContaminatedCredal
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Basic
public import TauCeti.Probability.Quantile

import PaperLib.MeasureTheory.OptimalTransport.OneDimUniqueness
import Mathlib.Analysis.Convex.Continuous
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# Lower Probability Monge's (LPM) Problem

Formalizes Section 3.1 (`\label{monge-subsec}`, lines 281–378) of Michele Caprio,
*Optimal Transport for $\epsilon$-Contaminated Credal Sets: To the Memory of Sayan Mukherjee*
(`arXiv:2410.03267v3`):

1. **Lower Probability Monge's (LPM) problem** (Definition 8, `\eqref{mon-eq}`):
   `IsLowerProbTransportMap`, real Choquet objective `lpmMapObjective`, extended-nonnegative
   `[0, ∞]` objective `lpmMapECost`, optimal value `lpmECost`, and minimizer predicate
   `IsLPMOptimalMap`, together with compatibility bridges for integrable nonnegative costs.
2. **Lower expectation versus Choquet integral** (Section 3.1 remark, line 306):
   `integral_eq_integral_meas_le_of_nonneg`, `choquetIntegral_le_integral_of_mem_core`,
   `choquetIntegral_le_sInf_integral_core`, and exact evaluation over the $\epsilon$-contaminated
   core `sInf_integral_core_epsContamScaledLowerProb_eq`.
3. **Equivalence of LPM and classical Monge under $\epsilon$-contamination**
   (Theorem 9):
   `isLowerProbTransportMap_epsContam_iff`, `lpmMapECost_epsContam_eq`, `lpmECost_epsContam_eq`,
   and `isLPMOptimalMap_epsContam_iff_isMongeMinimizer`.
4. **Equal contamination levels under transport** (Section 3.1 remark, line 360):
   `eq_eps_of_isLowerProbTransportMap`.
5. **One-dimensional LPM optimality and uniqueness** (Corollary 10):
   `oneDimOTMap`, `hasLaw_oneDimOTMap`, `graphPlan_oneDimOTMap_eq_quantileCoupling`,
   `isLPMOptimalMap_oneDimOTMap_of_strictConvexOn`,
   `ae_eq_oneDimOTMap_of_isLPMOptimalMap_strictConvexOn`, and finite-moment polynomial-growth
   corollaries `isLPMOptimalMap_oneDimOTMap_of_rpow_bound` and
   `ae_eq_oneDimOTMap_of_isLPMOptimalMap_rpow_bound`.

## Main declarations

- `Papers.arxiv_2410_03267.IsLowerProbTransportMap`,
  `Papers.arxiv_2410_03267.lpmMapObjective`, `Papers.arxiv_2410_03267.lpmMapECost`,
  `Papers.arxiv_2410_03267.lpmECost`, `Papers.arxiv_2410_03267.IsLPMOptimalMap`.
- `Papers.arxiv_2410_03267.choquetIntegral_le_sInf_integral_core`,
  `Papers.arxiv_2410_03267.sInf_integral_core_epsContamScaledLowerProb_eq`.
- `Papers.arxiv_2410_03267.isLowerProbTransportMap_epsContam_iff`,
  `Papers.arxiv_2410_03267.lpmMapECost_epsContam_eq`,
  `Papers.arxiv_2410_03267.lpmECost_epsContam_eq`,
  `Papers.arxiv_2410_03267.isLPMOptimalMap_epsContam_iff_isMongeMinimizer`.
- `Papers.arxiv_2410_03267.eq_eps_of_isLowerProbTransportMap`.
- `Papers.arxiv_2410_03267.oneDimOTMap`,
  `Papers.arxiv_2410_03267.isLPMOptimalMap_oneDimOTMap_of_strictConvexOn`,
  `Papers.arxiv_2410_03267.ae_eq_oneDimOTMap_of_isLPMOptimalMap_strictConvexOn`,
  `Papers.arxiv_2410_03267.isLPMOptimalMap_oneDimOTMap_of_rpow_bound`,
  `Papers.arxiv_2410_03267.ae_eq_oneDimOTMap_of_isLPMOptimalMap_rpow_bound`.

## Source correspondence

- `main.tex` (`arXiv:2410.03267v3`, Section 3.1):
  - Definition 8 (`\label{monge}`, `\eqref{mon-eq}`, lines 286–293): `IsLowerProbTransportMap`,
    `lpmMapObjective`, `lpmMapECost`, `lpmECost`, `IsLPMOptimalMap`.
  - Lower expectation vs. Choquet integral remark (line 306):
    `choquetIntegral_le_integral_of_mem_core`, `choquetIntegral_le_sInf_integral_core`,
    `sInf_integral_core_epsContamScaledLowerProb_eq`.
  - Theorem 9 (`\label{thm_equiv_monge}`, lines 312–357):
    `isLowerProbTransportMap_epsContam_iff`, `lpmMapECost_epsContam_eq`, `lpmECost_epsContam_eq`,
    `isLPMOptimalMap_epsContam_iff_forall_measurable`,
    `isLPMOptimalMap_epsContam_iff_isMongeMinimizer`.
  - Heterogeneous-`ε` remark (line 360): `eq_eps_of_isLowerProbTransportMap`.
  - Corollary 10 (`\label{thm1}`, lines 366–377): `oneDimOTMap`,
    `isLPMOptimalMap_oneDimOTMap_of_strictConvexOn`,
    `ae_eq_oneDimOTMap_of_isLPMOptimalMap_strictConvexOn`,
    `isLPMOptimalMap_oneDimOTMap_of_rpow_bound`,
    `ae_eq_oneDimOTMap_of_isLPMOptimalMap_rpow_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03267

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Lower Probability Monge's (LPM) problem (Definition 8) -/

section LPMObjective

variable {X Y : Type*} [MeasurableSpace X]

/-- Real-valued Choquet transport objective
`\int_{\mathcal{X}} c(x, T(x)) \, \mathrm{d}\underline{P}` of a map `T : X → Y`
(Definition 8, `\eqref{mon-eq}`). -/
def lpmMapObjective (c : X × Y → ℝ) (P_low : Set X → ℝ) (T : X → Y) : ℝ :=
  choquetIntegral P_low (fun x ↦ c (x, T x))

/-- Definitional unfolding of `lpmMapObjective`. -/
theorem lpmMapObjective_def (c : X × Y → ℝ) (P_low : Set X → ℝ) (T : X → Y) :
    lpmMapObjective c P_low T = choquetIntegral P_low (fun x ↦ c (x, T x)) := by
  rfl

/-- Extended-nonnegative `[0, ∞]` Choquet transport cost of a map `T : X → Y` with respect to
`P_low`, avoiding `0`-totalization when the level-set integral diverges. -/
def lpmMapECost (c : X × Y → ℝ) (P_low : Set X → ℝ) (T : X → Y) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (innerLowerProb P_low {x | t ≤ c (x, T x)})

/-- Definitional unfolding of `lpmMapECost`. -/
theorem lpmMapECost_def (c : X × Y → ℝ) (P_low : Set X → ℝ) (T : X → Y) :
    lpmMapECost c P_low T =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (innerLowerProb P_low {x | t ≤ c (x, T x)}) := by
  rfl

end LPMObjective

section LPMProblem

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- For an $\epsilon$-contaminated scaled lower probability `\underline{P} = (1 - \epsilon) P`,
the real Choquet objective equals `(1 - \epsilon) \int c(x, T(x)) \, \mathrm{d}P`
(equation `\eqref{trick}`). -/
theorem lpmMapObjective_epsContam_eq (P : Measure X) [IsProbabilityMeasure P]
    {ε : ℝ} (hε₁ : ε ≤ 1) {c : X × Y → ℝ} (hc_meas : Measurable c) (hc_nonneg : ∀ z, 0 ≤ c z)
    {T : X → Y} (hT_meas : Measurable T) :
    lpmMapObjective c (epsContamScaledLowerProb P ε) T = (1 - ε) * ∫ x, c (x, T x) ∂P := by
  rw [lpmMapObjective_def]
  exact choquetIntegral_epsContamScaledLowerProb_eq P hε₁ (fun x ↦ hc_nonneg (x, T x))
    (hc_meas.comp (measurable_id.prodMk hT_meas))

/-- For `\epsilon \le 1`, a nonnegative measurable cost `c`, and a measurable map `T`, the
extended LPM objective equals `ENNReal.ofReal (1 - \epsilon)` times the classical Monge objective
`TauCeti.transportMapCost`. -/
theorem lpmMapECost_epsContam_eq (P : Measure X) [IsFiniteMeasure P]
    {ε : ℝ} (hε₁ : ε ≤ 1) {c : X × Y → ℝ} (hc_meas : Measurable c)
    (hc_nonneg : ∀ z, 0 ≤ c z) {T : X → Y} (hT_meas : Measurable T) :
    lpmMapECost c (epsContamScaledLowerProb P ε) T =
      ENNReal.ofReal (1 - ε) * TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) P T := by
  have hf_meas : Measurable (fun x : X ↦ c (x, T x)) :=
    hc_meas.comp (measurable_id.prodMk hT_meas)
  have hf_nonneg : ∀ x : X, 0 ≤ c (x, T x) := fun x ↦ hc_nonneg (x, T x)
  rw [lpmMapECost_def, TauCeti.transportMapCost_def]
  have hcongr : EqOn
      (fun t : ℝ ↦
        ENNReal.ofReal (innerLowerProb (epsContamScaledLowerProb P ε) {x | t ≤ c (x, T x)}))
      (fun t : ℝ ↦ ENNReal.ofReal (1 - ε) * P {x | t ≤ c (x, T x)}) (Ioi (0 : ℝ)) := by
    intro t _
    dsimp only
    have hset_meas : MeasurableSet {x | t ≤ c (x, T x)} := hf_meas measurableSet_Ici
    rw [innerLowerProb_eq_of_measurable
      (fun _ _ _ _ hAB ↦ epsContamScaledLowerProb_mono P hε₁ hAB) hset_meas,
      epsContamScaledLowerProb_def, ENNReal.ofReal_mul (sub_nonneg.2 hε₁),
      ofReal_measureReal]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_eq_lintegral_meas_le P (Eventually.of_forall hf_nonneg) hf_meas.aemeasurable]

/-- Compatibility bridge between `lpmMapECost` and `lpmMapObjective` when `x ↦ c (x, T x)` is
`P`-integrable and nonnegative. -/
theorem lpmMapECost_epsContam_eq_ofReal_lpmMapObjective (P : Measure X) [IsProbabilityMeasure P]
    {ε : ℝ} (hε₁ : ε ≤ 1) {c : X × Y → ℝ} (hc_meas : Measurable c)
    (hc_nonneg : ∀ z, 0 ≤ c z) {T : X → Y} (hT_meas : Measurable T)
    (hint : Integrable (fun x ↦ c (x, T x)) P) :
    lpmMapECost c (epsContamScaledLowerProb P ε) T =
      ENNReal.ofReal (lpmMapObjective c (epsContamScaledLowerProb P ε) T) := by
  rw [lpmMapECost_epsContam_eq P hε₁ hc_meas hc_nonneg hT_meas,
    lpmMapObjective_epsContam_eq P hε₁ hc_meas hc_nonneg hT_meas,
    TauCeti.transportMapCost_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ hc_nonneg (x, T x)),
    ENNReal.ofReal_mul (sub_nonneg.2 hε₁)]

/-- A map `T : X → Y` is a **lower-probability transport map** from `P_low` to `Q_low`
(`T_# \underline{P} = \underline{Q}` on measurable events, Definition 8) when `T`
is measurable and `pushforwardLowerProb T P_low B = Q_low B` for every measurable set `B`. -/
def IsLowerProbTransportMap (P_low : Set X → ℝ) (Q_low : Set Y → ℝ) (T : X → Y) : Prop :=
  Measurable T ∧ ∀ B, MeasurableSet B → pushforwardLowerProb T P_low B = Q_low B

/-- Definitional unfolding of `IsLowerProbTransportMap`. -/
theorem isLowerProbTransportMap_def (P_low : Set X → ℝ) (Q_low : Set Y → ℝ) (T : X → Y) :
    IsLowerProbTransportMap P_low Q_low T =
      (Measurable T ∧ ∀ B, MeasurableSet B → pushforwardLowerProb T P_low B = Q_low B) := by
  rfl

/-- Characterization of `IsLowerProbTransportMap`. -/
@[simp, grind =]
theorem isLowerProbTransportMap_iff {P_low : Set X → ℝ} {Q_low : Set Y → ℝ} {T : X → Y} :
    IsLowerProbTransportMap P_low Q_low T ↔
      Measurable T ∧ ∀ B, MeasurableSet B → pushforwardLowerProb T P_low B = Q_low B := by
  rfl

/-- Optimal value of the **Lower Probability Monge's (LPM) Problem** in `[0, ∞]`
(Definition 8, `\eqref{mon-eq}`). -/
def lpmECost (c : X × Y → ℝ) (P_low : Set X → ℝ) (Q_low : Set Y → ℝ) : ℝ≥0∞ :=
  ⨅ (T : X → Y) (_ : IsLowerProbTransportMap P_low Q_low T), lpmMapECost c P_low T

/-- Definitional unfolding of `lpmECost`. -/
theorem lpmECost_def (c : X × Y → ℝ) (P_low : Set X → ℝ) (Q_low : Set Y → ℝ) :
    lpmECost c P_low Q_low =
      ⨅ (T : X → Y) (_ : IsLowerProbTransportMap P_low Q_low T), lpmMapECost c P_low T := by
  rfl

/-- Every lower-probability transport map bounds `lpmECost` from above. -/
theorem lpmECost_le_lpmMapECost {c : X × Y → ℝ} {P_low : Set X → ℝ} {Q_low : Set Y → ℝ}
    {T : X → Y} (hT : IsLowerProbTransportMap P_low Q_low T) :
    lpmECost c P_low Q_low ≤ lpmMapECost c P_low T :=
  iInf₂_le T hT

/-- A lower bound valid on every lower-probability transport map bounds `lpmECost` from below. -/
theorem le_lpmECost {c : X × Y → ℝ} {P_low : Set X → ℝ} {Q_low : Set Y → ℝ} {a : ℝ≥0∞}
    (h : ∀ T, IsLowerProbTransportMap P_low Q_low T → a ≤ lpmMapECost c P_low T) :
    a ≤ lpmECost c P_low Q_low :=
  le_iInf₂ h

/-- `IsLPMOptimalMap c P_low Q_low T` states that `T` is a lower-probability transport map from
`P_low` to `Q_low` minimizing the LPM transport cost among all lower-probability transport maps
(Definition 8, `\eqref{mon-eq}`). -/
def IsLPMOptimalMap (c : X × Y → ℝ) (P_low : Set X → ℝ) (Q_low : Set Y → ℝ) (T : X → Y) : Prop :=
  IsLowerProbTransportMap P_low Q_low T ∧
    ∀ S, IsLowerProbTransportMap P_low Q_low S → lpmMapECost c P_low T ≤ lpmMapECost c P_low S

/-- Definitional unfolding of `IsLPMOptimalMap`. -/
theorem isLPMOptimalMap_def (c : X × Y → ℝ) (P_low : Set X → ℝ) (Q_low : Set Y → ℝ) (T : X → Y) :
    IsLPMOptimalMap c P_low Q_low T =
      (IsLowerProbTransportMap P_low Q_low T ∧
        ∀ S, IsLowerProbTransportMap P_low Q_low S →
          lpmMapECost c P_low T ≤ lpmMapECost c P_low S) := by
  rfl

/-- Characterization of `IsLPMOptimalMap`. -/
@[simp, grind =]
theorem isLPMOptimalMap_iff {c : X × Y → ℝ} {P_low : Set X → ℝ} {Q_low : Set Y → ℝ} {T : X → Y} :
    IsLPMOptimalMap c P_low Q_low T ↔
      IsLowerProbTransportMap P_low Q_low T ∧
        ∀ S, IsLowerProbTransportMap P_low Q_low S →
          lpmMapECost c P_low T ≤ lpmMapECost c P_low S := by
  rfl

/-- Attainment characterization of `IsLPMOptimalMap` via `lpmECost`. -/
theorem isLPMOptimalMap_iff_lpmMapECost_eq {c : X × Y → ℝ} {P_low : Set X → ℝ} {Q_low : Set Y → ℝ}
    {T : X → Y} :
    IsLPMOptimalMap c P_low Q_low T ↔
      IsLowerProbTransportMap P_low Q_low T ∧ lpmMapECost c P_low T = lpmECost c P_low Q_low := by
  rw [isLPMOptimalMap_iff]
  refine and_congr_right fun hT ↦ ?_
  exact ⟨fun h ↦ le_antisymm (le_lpmECost h) (lpmECost_le_lpmMapECost hT),
    fun he S hS ↦ he.trans_le (lpmECost_le_lpmMapECost hS)⟩

/-- Equivalence between `IsLPMOptimalMap` and minimization of the real Choquet objective
`lpmMapObjective` when every lower-probability transport map has `P`-integrable cost. -/
theorem isLPMOptimalMap_epsContam_iff_lpmMapObjective_le (P : Measure X) [IsProbabilityMeasure P]
    (Q : Measure Y) {ε : ℝ} (hε₁ : ε ≤ 1)
    {c : X × Y → ℝ} (hc_meas : Measurable c) (hc_nonneg : ∀ z, 0 ≤ c z)
    (hint_all : ∀ S,
      IsLowerProbTransportMap (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) S →
        Integrable (fun x ↦ c (x, S x)) P)
    {T : X → Y} :
    IsLPMOptimalMap c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) T ↔
      IsLowerProbTransportMap (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) T ∧
        ∀ S,
          IsLowerProbTransportMap (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) S →
            lpmMapObjective c (epsContamScaledLowerProb P ε) T ≤
              lpmMapObjective c (epsContamScaledLowerProb P ε) S := by
  rw [isLPMOptimalMap_iff]
  refine and_congr_right fun hT ↦ forall₂_congr fun S hS ↦ ?_
  have hT_eq : lpmMapECost c (epsContamScaledLowerProb P ε) T =
      ENNReal.ofReal (lpmMapObjective c (epsContamScaledLowerProb P ε) T) :=
    lpmMapECost_epsContam_eq_ofReal_lpmMapObjective P hε₁ hc_meas hc_nonneg hT.1
      (hint_all T hT)
  have hS_eq : lpmMapECost c (epsContamScaledLowerProb P ε) S =
      ENNReal.ofReal (lpmMapObjective c (epsContamScaledLowerProb P ε) S) :=
    lpmMapECost_epsContam_eq_ofReal_lpmMapObjective P hε₁ hc_meas hc_nonneg hS.1
      (hint_all S hS)
  have hnonneg_S : 0 ≤ lpmMapObjective c (epsContamScaledLowerProb P ε) S := by
    rw [lpmMapObjective_epsContam_eq P hε₁ hc_meas hc_nonneg hS.1]
    exact mul_nonneg (sub_nonneg.2 hε₁) (integral_nonneg fun x ↦ hc_nonneg (x, S x))
  rw [hT_eq, hS_eq]
  exact ENNReal.ofReal_le_ofReal_iff hnonneg_S

end LPMProblem

/-! ### 2. Lower expectation versus Choquet integral (Section 3.1 remark) -/

section LowerExpectation

variable {X : Type*} [MeasurableSpace X]

theorem integral_eq_integral_meas_le_of_nonneg {μ : BoundedCharge X} (hμ : 0 ≤ μ)
    {f : BoundedBorelMap X ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) :
    μ.integral f = ∫ t in Ioi (0 : ℝ), μ {x | t ≤ f x} := by
  have hanti : Antitone (fun t : ℝ ↦ μ {x | t ≤ f x}) := fun s t hst ↦
    BoundedCharge.mono_of_nonneg hμ (f.measurable measurableSet_Ici)
      (f.measurable measurableSet_Ici) fun _ (hz : t ≤ f _) ↦ hst.trans hz
  have hmeas : Measurable (fun t : ℝ ↦ μ {x | t ≤ f x}) := hanti.measurable
  by_cases hfnorm : ‖f‖ = 0
  · have hf0 : f = 0 := norm_eq_zero.1 hfnorm
    subst hf0
    have hzero : EqOn (fun t : ℝ ↦ (μ {x : X | t ≤ (0 : BoundedBorelMap X ℝ) x}))
        (fun _ ↦ (0 : ℝ)) (Ioi (0 : ℝ)) := by
      intro t (ht : 0 < t)
      have hemp : {x : X | t ≤ (0 : BoundedBorelMap X ℝ) x} = ∅ := by
        ext x; simp [ht.not_ge]
      dsimp only
      rw [hemp, BoundedCharge.apply_empty]
    rw [BoundedCharge.integral_zero, setIntegral_congr_fun measurableSet_Ioi hzero,
      setIntegral_const, smul_eq_mul, mul_zero]
  · have hM_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hfnorm)
    have hf_le_M : ∀ x, f x ≤ ‖f‖ := fun x ↦
      (le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
    have hint_ioi : IntegrableOn (fun t : ℝ ↦ μ {x | t ≤ f x}) (Ioi (0 : ℝ)) volume := by
      refine ⟨hmeas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
      have hdom :
          (∫⁻ t in Ioi (0 : ℝ), ‖μ {x | t ≤ f x}‖ₑ) ≤
            ENNReal.ofReal (μ Set.univ) * volume (Ioc (0 : ℝ) ‖f‖) := by
        calc
          (∫⁻ t in Ioi (0 : ℝ), ‖μ {x | t ≤ f x}‖ₑ)
              ≤ ∫⁻ t in Ioi (0 : ℝ),
                  (Ioc (0 : ℝ) ‖f‖).indicator (fun _ ↦ ENNReal.ofReal (μ Set.univ)) t := by
                refine setLIntegral_mono (measurable_const.indicator measurableSet_Ioc)
                  fun t (ht0 : 0 < t) ↦ ?_
                rw [Real.eNorm_eq_ofReal (BoundedCharge.nonneg_apply hμ _)]
                by_cases htm : t ≤ ‖f‖
                · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) ‖f‖ from ⟨ht0, htm⟩)]
                  exact ENNReal.ofReal_le_ofReal (BoundedCharge.apply_le_univ_of_nonneg hμ _)
                · have hemp : {x | t ≤ f x} = ∅ := by
                    ext x
                    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
                    exact lt_of_le_of_lt (hf_le_M x) (not_le.1 htm)
                  simp [hemp]
          _ = ENNReal.ofReal (μ Set.univ) * volume (Ioc (0 : ℝ) ‖f‖ ∩ Ioi (0 : ℝ)) := by
                rw [setLIntegral_indicator measurableSet_Ioc, lintegral_const,
                  Measure.restrict_apply_univ]
          _ ≤ ENNReal.ofReal (μ Set.univ) * volume (Ioc (0 : ℝ) ‖f‖) :=
                mul_le_mul_right (measure_mono inter_subset_left) _
      exact lt_of_le_of_lt hdom
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top)
    have happrox : ∀ n : ℕ, 0 < n →
        |μ.integral f - ∫ t in Ioi (0 : ℝ), μ {x | t ≤ f x}| ≤ ‖f‖ * μ Set.univ / (n : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
      let h : ℝ := ‖f‖ / (n : ℝ)
      have hh_pos : 0 < h := div_pos hM_pos hn_pos
      let A : ℕ → Set X := fun k ↦ {x | ((k + 1 : ℕ) : ℝ) * h ≤ f x}
      have hA_meas (k : ℕ) : MeasurableSet (A k) := f.measurable measurableSet_Ici
      let sN : BoundedBorelMap X ℝ :=
        ∑ k ∈ Finset.range n, h • BoundedBorelMap.indicator (A k) (hA_meas k)
      let SN : BoundedBorelMap X ℝ :=
        h • BoundedBorelMap.indicator Set.univ MeasurableSet.univ + sN
      have hsum_eval (s : Finset ℕ) (g : ℕ → BoundedBorelMap X ℝ) (x : X) :
          (∑ k ∈ s, g k) x = ∑ k ∈ s, g k x := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [ha, ih]
      have hsN_val (x : X) :
          sN x = h * ((Finset.range n).filter (fun k ↦ x ∈ A k)).card := by
        dsimp only [sN]
        rw [hsum_eval]
        simp only [BoundedBorelMap.smul_apply, smul_eq_mul, BoundedBorelMap.indicator_apply,
          Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsN_le_f : ∀ x, sN x ≤ f x := by
        intro x
        rw [hsN_val]
        set F := (Finset.range n).filter (fun k ↦ x ∈ A k)
        rcases Finset.eq_empty_or_nonempty F with hF | hF
        · simp [hF, hf_nonneg x]
        · have hk : F.max' hF ∈ F := Finset.max'_mem F hF
          set k := F.max' hF
          have hkA : x ∈ A k := (Finset.mem_filter.1 hk).2
          have hk_bound : ∀ j ∈ F, j ≤ k := fun j hj ↦ Finset.le_max' F j hj
          have hcard : F.card ≤ k + 1 := by
            calc F.card ≤ (Finset.range (k + 1)).card :=
                  Finset.card_le_card fun j hj ↦
                    Finset.mem_range.2 (Nat.lt_succ_of_le (hk_bound j hj))
              _ = k + 1 := Finset.card_range (k + 1)
          calc h * (F.card : ℝ) ≤ h * ((k + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hh_pos.le
            _ = ((k + 1 : ℕ) : ℝ) * h := mul_comm _ _
            _ ≤ f x := hkA
      have hf_le_SN : ∀ x, f x ≤ SN x := by
        intro x
        change h * BoundedBorelMap.indicator Set.univ MeasurableSet.univ x + sN x ≥ f x
        rw [BoundedBorelMap.indicator_apply, Set.indicator_of_mem (mem_univ x), Pi.one_apply,
          mul_one, hsN_val]
        set F := (Finset.range n).filter (fun k ↦ x ∈ A k)
        by_cases hcard_lt : F.card < n
        · have hnot : F.card ∉ F := by
            intro hmem
            have hsub : Finset.range (F.card + 1) ⊆ F := by
              intro j hj
              have hj_lt : j < F.card + 1 := Finset.mem_range.1 hj
              have hj_n : j < n := lt_of_le_of_lt (Nat.lt_succ_iff.1 hj_lt) hcard_lt
              refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hj_n, ?_⟩
              have hmemA : x ∈ A F.card := (Finset.mem_filter.1 hmem).2
              have hle_j : ((j + 1 : ℕ) : ℝ) * h ≤ ((F.card + 1 : ℕ) : ℝ) * h :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt) hh_pos.le
              exact hle_j.trans hmemA
            have hcard_ge := Finset.card_le_card hsub
            rw [Finset.card_range] at hcard_ge
            omega
          have hnotA : x ∉ A F.card := fun hxA ↦
            hnot (Finset.mem_filter.2 ⟨Finset.mem_range.2 hcard_lt, hxA⟩)
          have hlt : f x < ((F.card + 1 : ℕ) : ℝ) * h := not_le.1 hnotA
          push_cast at hlt
          linarith
        · have hcard_eq : F.card = n :=
            le_antisymm ((Finset.card_filter_le _ _).trans_eq (Finset.card_range n))
              (not_lt.1 hcard_lt)
          rw [hcard_eq]
          have hnh : (n : ℝ) * h = ‖f‖ := mul_div_cancel₀ ‖f‖ hn_pos.ne'
          linarith [hf_le_M x]
      have hμ_sN : μ.integral sN = ∑ k ∈ Finset.range n, h * μ (A k) := by
        dsimp only [sN]
        rw [BoundedCharge.integral_def, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← BoundedCharge.integral_def, BoundedCharge.integral_smul,
          BoundedCharge.integral_indicator]
      have hμ_SN : μ.integral SN = h * μ Set.univ + μ.integral sN := by
        dsimp only [SN]
        rw [BoundedCharge.integral_add, BoundedCharge.integral_smul,
          BoundedCharge.integral_indicator]
      have hint_bounds :
          μ.integral sN ≤ μ.integral f ∧ μ.integral f ≤ h * μ Set.univ + μ.integral sN :=
        ⟨BoundedCharge.integral_mono hμ hsN_le_f,
          hμ_SN ▸ BoundedCharge.integral_mono hμ hf_le_SN⟩
      have hioi_split :
          (∫ t in Ioi (0 : ℝ), μ {x | t ≤ f x}) =
            ∑ k ∈ Finset.range n,
              ∫ t in Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), μ {x | t ≤ f x} := by
        have hzero_tail : EqOn (fun t : ℝ ↦ μ {x | t ≤ f x}) (fun _ ↦ (0 : ℝ)) (Ioi ‖f‖) := by
          intro t (ht : ‖f‖ < t)
          have hemp : {x | t ≤ f x} = ∅ := by
            ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            exact lt_of_le_of_lt (hf_le_M x) ht
          dsimp only
          rw [hemp, BoundedCharge.apply_empty]
        have hunion_M : Ioi (0 : ℝ) = Ioc 0 ‖f‖ ∪ Ioi ‖f‖ :=
          (Ioc_union_Ioi_eq_Ioi hM_pos.le).symm
        rw [hunion_M, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_ioi.mono_set (hunion_M ▸ subset_union_left))
          (hint_ioi.mono_set (hunion_M ▸ subset_union_right)),
          setIntegral_congr_fun measurableSet_Ioi hzero_tail, setIntegral_const, smul_eq_mul,
          mul_zero, add_zero]
        have hsum_ioc : ∀ m : ℕ, m ≤ n →
            (∫ t in Ioc (0 : ℝ) ((m : ℝ) * h), μ {x | t ≤ f x}) =
              ∑ k ∈ Finset.range m,
                ∫ t in Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), μ {x | t ≤ f x} := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
            have hm0 : (0 : ℝ) ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh_pos.le
            have hmm1 : (m : ℝ) * h ≤ (((m + 1 : ℕ) : ℝ) * h) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hh_pos.le
            have hdisj : Disjoint (Ioc (0 : ℝ) ((m : ℝ) * h))
                (Ioc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)) :=
              disjoint_left.2 fun t ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2.1
            have hsub : Ioc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * h) ⊆ Ioi (0 : ℝ) :=
              Ioc_subset_Ioi_self
            rw [← Ioc_union_Ioc_eq_Ioc hm0 hmm1,
              setIntegral_union hdisj measurableSet_Ioc
                (hint_ioi.mono_set ((Ioc_subset_Ioc_right hmm1).trans hsub))
                (hint_ioi.mono_set ((Ioc_subset_Ioc_left hm0).trans hsub))]
        have hnh : (n : ℝ) * h = ‖f‖ := mul_div_cancel₀ ‖f‖ hn_pos.ne'
        rw [← hnh, hsum_ioc n le_rfl]
      have h_le_ioi : μ.integral sN ≤ ∫ t in Ioi (0 : ℝ), μ {x | t ≤ f x} := by
        rw [hμ_sN, hioi_split]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hle_k : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh_pos.le
        have hsub : Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) ⊆ Ioi (0 : ℝ) :=
          (Ioc_subset_Ioc_left (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)).trans
            Ioc_subset_Ioi_self
        calc h * μ (A k)
            = ∫ _ in Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), μ (A k) := by
                rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle_k]
                push_cast
                ring
          _ ≤ ∫ t in Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), μ {x | t ≤ f x} :=
                setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                  (hint_ioi.mono_set hsub) measurableSet_Ioc
                  fun t ht ↦ hanti ht.2
      have h_ioi_le : (∫ t in Ioi (0 : ℝ), μ {x | t ≤ f x}) ≤ h * μ Set.univ + μ.integral sN := by
        rw [hμ_sN, hioi_split]
        let B : ℕ → Set X := fun k ↦ if k = 0 then Set.univ else {x | (k : ℝ) * h ≤ f x}
        have hstep : ∀ k ∈ Finset.range n,
            (∫ t in Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), μ {x | t ≤ f x}) ≤ h * μ (B k) := by
          intro k _
          have hle_k : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh_pos.le
          have hsub : Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) ⊆ Ioi (0 : ℝ) :=
            (Ioc_subset_Ioc_left (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)).trans
              Ioc_subset_Ioi_self
          calc (∫ t in Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), μ {x | t ≤ f x})
              ≤ ∫ _ in Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), μ (B k) := by
                  refine setIntegral_mono_on (hint_ioi.mono_set hsub)
                    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                    fun t ht ↦ ?_
                  rcases eq_or_ne k 0 with rfl | hk0
                  · simp only [B, ↓reduceIte]
                    exact BoundedCharge.apply_le_univ_of_nonneg hμ _
                  · simp only [B, hk0, ↓reduceIte]
                    exact hanti ht.1.le
            _ = h * μ (B k) := by
                  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle_k]
                  push_cast
                  ring
        calc (∑ k ∈ Finset.range n,
                ∫ t in Ioc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), μ {x | t ≤ f x})
            ≤ ∑ k ∈ Finset.range n, h * μ (B k) := Finset.sum_le_sum hstep
          _ ≤ h * μ Set.univ + ∑ k ∈ Finset.range n, h * μ (A k) := by
                have hsplit : ∀ m : ℕ,
                    (∑ k ∈ Finset.range (m + 1), h * μ (B k)) =
                      h * μ Set.univ + ∑ k ∈ Finset.range m, h * μ (A k) := by
                  intro m
                  induction m with
                  | zero => simp [B]
                  | succ m ih =>
                    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
                    have hm1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
                    simp only [B, hm1, ↓reduceIte, A]
                    ring
                rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
                rw [hsplit m, Finset.sum_range_succ, ← add_assoc]
                have hnonneg_last : 0 ≤ h * μ (A m) :=
                  mul_nonneg hh_pos.le (BoundedCharge.nonneg_apply hμ _)
                exact le_add_of_nonneg_right hnonneg_last
      rw [abs_le]
      have hdiff : h * μ Set.univ = ‖f‖ * μ Set.univ / (n : ℝ) := by
        dsimp [h]; ring
      constructor <;> linarith [hint_bounds.1, hint_bounds.2]
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq]
    have htend : Tendsto (fun n : ℕ ↦ ‖f‖ * μ Set.univ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (‖f‖ * μ Set.univ)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (Metric.ball_mem_nhds 0 hε))
    let n := max N 1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
    have hNn : N ≤ n := le_max_left N 1
    have hball := hN n hNn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (mul_nonneg (norm_nonneg f) (BoundedCharge.nonneg_apply hμ _))
        (Nat.cast_nonneg n))] at hball
    exact (happrox n hn_pos).trans hball.le

/-- **Choquet integral dominates every expectation in the core** (Section 3.1 remark, line 306):
for any set function `P_low` monotone on measurable sets, any finitely additive probability charge
`μ ∈ core P_low`, and any nonnegative `f : BoundedBorelMap X ℝ`,
`\int f \, \mathrm{d}\underline{P} \le \int f \, \mathrm{d}\mu`. -/
theorem choquetIntegral_le_integral_of_mem_core {P_low : Set X → ℝ}
    (hmono : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ B → P_low A ≤ P_low B)
    {μ : BoundedCharge X} (hμ : μ ∈ core P_low)
    {f : BoundedBorelMap X ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) :
    choquetIntegral P_low f ≤ μ.integral f := by
  obtain ⟨hμ_fa, hμ_dom⟩ := mem_core_iff.1 hμ
  obtain ⟨hμ0, _⟩ := isFinitelyAdditiveProbCharge_iff.1 hμ_fa
  rw [choquetIntegral_eq_Ioi_nonneg hmono hf_nonneg f.measurable,
    integral_eq_integral_meas_le_of_nonneg hμ0 hf_nonneg]
  by_cases h0 : P_low ∅ < 0
  · have hnot : ¬ IntegrableOn (fun t : ℝ ↦ P_low {x | t ≤ f x}) (Ioi (0 : ℝ)) volume := by
      intro hint
      have htail : EqOn (fun t : ℝ ↦ P_low {x | t ≤ f x}) (fun _ ↦ P_low ∅) (Ioi ‖f‖) := by
        intro t (ht : ‖f‖ < t)
        have hemp : {x | t ≤ f x} = ∅ := by
          ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          have hle : f x ≤ ‖f‖ :=
            (le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
          exact lt_of_le_of_lt hle ht
        dsimp only
        rw [hemp]
      have hint_tail : IntegrableOn (fun _ : ℝ ↦ P_low ∅) (Ioi ‖f‖) volume :=
        (hint.mono_set (Ioi_subset_Ioi (norm_nonneg f))).congr_fun htail measurableSet_Ioi
      rw [integrableOn_const_iff] at hint_tail
      rcases hint_tail with h | h
      · exact h0.ne (eNorm_eq_zero.1 h)
      · exact Real.volume_Ioi.not_lt h
    rw [integral_undef hnot]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ BoundedCharge.nonneg_apply hμ0 _
  · have hP0 : 0 ≤ P_low ∅ := not_lt.1 h0
    have hanti_P : Antitone (fun t : ℝ ↦ P_low {x | t ≤ f x}) := fun s t hst ↦
      hmono _ _ (f.measurable measurableSet_Ici) (f.measurable measurableSet_Ici)
        fun _ (hz : t ≤ f _) ↦ hst.trans hz
    have hanti_μ : Antitone (fun t : ℝ ↦ μ {x | t ≤ f x}) := fun s t hst ↦
      BoundedCharge.mono_of_nonneg hμ0 (f.measurable measurableSet_Ici)
        (f.measurable measurableSet_Ici) fun _ (hz : t ≤ f _) ↦ hst.trans hz
    have hint_μ : IntegrableOn (fun t : ℝ ↦ μ {x | t ≤ f x}) (Ioi (0 : ℝ)) volume := by
      refine ⟨hanti_μ.measurable.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
      have hdom :
          (∫⁻ t in Ioi (0 : ℝ), ‖μ {x | t ≤ f x}‖ₑ) ≤
            ENNReal.ofReal (μ Set.univ) * volume (Ioc (0 : ℝ) ‖f‖) := by
        calc
          (∫⁻ t in Ioi (0 : ℝ), ‖μ {x | t ≤ f x}‖ₑ)
              ≤ ∫⁻ t in Ioi (0 : ℝ),
                  (Ioc (0 : ℝ) ‖f‖).indicator (fun _ ↦ ENNReal.ofReal (μ Set.univ)) t := by
                refine setLIntegral_mono (measurable_const.indicator measurableSet_Ioc)
                  fun t (ht0 : 0 < t) ↦ ?_
                rw [Real.eNorm_eq_ofReal (BoundedCharge.nonneg_apply hμ0 _)]
                by_cases htm : t ≤ ‖f‖
                · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) ‖f‖ from ⟨ht0, htm⟩)]
                  exact ENNReal.ofReal_le_ofReal (BoundedCharge.apply_le_univ_of_nonneg hμ0 _)
                · have hemp : {x | t ≤ f x} = ∅ := by
                    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
                    have hle : f x ≤ ‖f‖ :=
                      (le_abs_self (f x)).trans
                        (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
                    exact lt_of_le_of_lt hle (not_le.1 htm)
                  simp [hemp]
          _ = ENNReal.ofReal (μ Set.univ) * volume (Ioc (0 : ℝ) ‖f‖ ∩ Ioi (0 : ℝ)) := by
                rw [setLIntegral_indicator measurableSet_Ioc, lintegral_const,
                  Measure.restrict_apply_univ]
          _ ≤ ENNReal.ofReal (μ Set.univ) * volume (Ioc (0 : ℝ) ‖f‖) :=
                mul_le_mul_right (measure_mono inter_subset_left) _
      exact lt_of_le_of_lt hdom
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top)
    have hint_P : IntegrableOn (fun t : ℝ ↦ P_low {x | t ≤ f x}) (Ioi (0 : ℝ)) volume := by
      refine hint_μ.mono' hanti_P.measurable.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hset_meas : MeasurableSet {x | t ≤ f x} := f.measurable measurableSet_Ici
      rw [Real.norm_of_nonneg (hP0.trans (hmono ∅ _ MeasurableSet.empty
        hset_meas (empty_subset _)))]
      exact hμ_dom _ hset_meas
    exact setIntegral_mono_on hint_P hint_μ measurableSet_Ioi
      fun t _ ↦ hμ_dom _ (f.measurable measurableSet_Ici)

/-- **Lower bound property of the Choquet integral over the core** (Section 3.1 remark, line 306):
whenever `P_low` is monotone on measurable sets and has nonempty core, the Choquet integral
`\int f \, \mathrm{d}\underline{P}` bounds the lower expectation
`\inf_{\mu \in \mathcal{M}(\underline{P})} \int f \, \mathrm{d}\mu` from below for every
nonnegative bounded Borel `f`. -/
theorem choquetIntegral_le_sInf_integral_core {P_low : Set X → ℝ}
    (hmono : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ B → P_low A ≤ P_low B)
    (hne : (core P_low).Nonempty)
    {f : BoundedBorelMap X ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) :
    choquetIntegral P_low f ≤ sInf ((fun μ : BoundedCharge X ↦ μ.integral f) '' core P_low) := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact choquetIntegral_le_integral_of_mem_core hmono hμ hf_nonneg

/-- **Exact lower expectation over the $\epsilon$-contaminated core** (Section 3.1 remark,
line 306, and Appendix A): for `0 \le \epsilon \le 1` and nonnegative
`f : BoundedBorelMap X ℝ`,
`\inf_{\Pi \in \mathcal{M}(\underline{P})} \int f \, \mathrm{d}\Pi =
\epsilon \inf_{x} f(x) + (1 - \epsilon) \int f \, \mathrm{d}P`,
which equals the Choquet integral `(1 - \epsilon) \int f \, \mathrm{d}P` with respect to
`\underline{P} = (1 - \epsilon) P` whenever `\epsilon \inf_x f(x) = 0`. -/
theorem sInf_integral_core_epsContamScaledLowerProb_eq (P : Measure X) [IsProbabilityMeasure P]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {f : BoundedBorelMap X ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) :
    sInf ((fun μ : BoundedCharge X ↦ μ.integral f) '' core (epsContamScaledLowerProb P ε)) =
      ε * sInf (range f) + (1 - ε) * ∫ x, f x ∂P := by
  have : Nonempty X := by
    by_contra hemp
    have hempty : IsEmpty X := not_nonempty_iff.1 hemp
    exact IsProbabilityMeasure.ne_zero P (Measure.eq_zero_of_isEmpty P)
  have hb : BddBelow (range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hf_nonneg x⟩
  have hP_int : (BoundedCharge.ofMeasure P).integral f = ∫ x, f x ∂P := by
    rw [BoundedCharge.integral_eq_bochner (BoundedCharge.ofMeasure_nonneg P)
      (BoundedCharge.isCountablyAdditive_ofMeasure P) f, BoundedCharge.toMeasure_ofMeasure]
  have hmem_core : ∀ μ ∈ core (epsContamScaledLowerProb P ε),
      ε * sInf (range f) + (1 - ε) * ∫ x, f x ∂P ≤ μ.integral f := by
    intro μ hμ
    rw [← epsContamSet_eq_core_epsContamScaledLowerProb P hε₀ hε₁, mem_epsContamSet_iff] at hμ
    obtain ⟨_, R, hR, hμ_eq⟩ := hμ
    obtain ⟨hR0, hR1⟩ := isFinitelyAdditiveProbCharge_iff.1 hR
    have hμ_charge : μ = (1 - ε) • BoundedCharge.ofMeasure P + ε • R := by
      refine BoundedCharge.ext fun A hA ↦ ?_
      simp [hμ_eq A hA, BoundedCharge.ofMeasure_apply P hA]
    have hR_ge : sInf (range f) ≤ R.integral f := by
      have hconst : sInf (range f) = R.integral (BoundedBorelMap.const (sInf (range f))) := by
        rw [BoundedCharge.integral_const, hR1, mul_one]
      rw [hconst]
      refine BoundedCharge.integral_mono hR0 fun x ↦ ?_
      simp [csInf_le hb ⟨x, rfl⟩]
    rw [hμ_charge, BoundedCharge.add_integral, BoundedCharge.smul_integral,
      BoundedCharge.smul_integral, hP_int]
    nlinarith
  have hbdd_img : BddBelow
      ((fun μ : BoundedCharge X ↦ μ.integral f) '' core (epsContamScaledLowerProb P ε)) :=
    ⟨0, by
      rintro _ ⟨μ, hμ, rfl⟩
      exact BoundedCharge.integral_nonneg
        (isFinitelyAdditiveProbCharge_iff.1 (mem_core_iff.1 hμ).1).1 hf_nonneg⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rcases eq_or_lt_of_le hε₀ with rfl | hε_pos
    · have hμ₀ : BoundedCharge.ofMeasure P ∈ core (epsContamScaledLowerProb P 0) := by
        rw [← epsContamSet_eq_core_epsContamScaledLowerProb P le_rfl hε₁]
        exact ofMeasure_mem_epsContamSet P 0
      calc sInf ((fun μ : BoundedCharge X ↦ μ.integral f) '' core (epsContamScaledLowerProb P 0))
          ≤ (BoundedCharge.ofMeasure P).integral f := csInf_le hbdd_img ⟨_, hμ₀, rfl⟩
        _ = 0 * sInf (range f) + (1 - 0) * ∫ x, f x ∂P := by rw [hP_int]; ring
        _ ≤ 0 * sInf (range f) + (1 - 0) * ∫ x, f x ∂P + δ := le_add_of_nonneg_right hδ.le
    · obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := exists_lt_of_csInf_lt (range_nonempty f)
        (lt_add_of_pos_right (sInf (range f)) (div_pos hδ hε_pos))
      let μ₀ : BoundedCharge X :=
        (1 - ε) • BoundedCharge.ofMeasure P + ε • BoundedCharge.dirac x₀
      have hμ₀_core : μ₀ ∈ core (epsContamScaledLowerProb P ε) := by
        rw [← epsContamSet_eq_core_epsContamScaledLowerProb P hε₀ hε₁, mem_epsContamSet_iff]
        refine ⟨isFinitelyAdditiveProbCharge_iff.2 ⟨fun A hA ↦ ?_, ?_⟩,
          BoundedCharge.dirac x₀, isFinitelyAdditiveProbCharge_dirac x₀, fun A hA ↦ ?_⟩
        · simp only [μ₀, add_apply, smul_apply, smul_eq_mul,
            BoundedCharge.ofMeasure_apply P hA]
          exact add_nonneg (mul_nonneg (sub_nonneg.2 hε₁) measureReal_nonneg)
            (mul_nonneg hε₀ (BoundedCharge.dirac_nonneg x₀ A hA))
        · simp only [μ₀, add_apply, smul_apply, smul_eq_mul,
            BoundedCharge.ofMeasure_apply P MeasurableSet.univ, probReal_univ,
            BoundedCharge.dirac_apply_of_mem x₀ MeasurableSet.univ (mem_univ x₀)]
          ring
        · simp [μ₀, BoundedCharge.ofMeasure_apply P hA]
      have hμ₀_val : μ₀.integral f = (1 - ε) * ∫ x, f x ∂P + ε * f x₀ := by
        simp [μ₀, BoundedCharge.add_integral, BoundedCharge.smul_integral, hP_int]
      have hε_x₀ : ε * f x₀ < ε * sInf (range f) + δ := by
        have := mul_lt_mul_of_pos_left hx₀ hε_pos
        rw [mul_add, mul_div_cancel₀ _ hε_pos.ne'] at this
        exact this
      calc sInf ((fun μ : BoundedCharge X ↦ μ.integral f) '' core (epsContamScaledLowerProb P ε))
          ≤ μ₀.integral f := csInf_le hbdd_img ⟨μ₀, hμ₀_core, rfl⟩
        _ = (1 - ε) * ∫ x, f x ∂P + ε * f x₀ := hμ₀_val
        _ ≤ ε * sInf (range f) + (1 - ε) * ∫ x, f x ∂P + δ := by linarith
  · have hne_img :
        ((fun μ : BoundedCharge X ↦ μ.integral f) ''
          core (epsContamScaledLowerProb P ε)).Nonempty :=
      ⟨(BoundedCharge.ofMeasure P).integral f,
        ⟨BoundedCharge.ofMeasure P, by
          rw [← epsContamSet_eq_core_epsContamScaledLowerProb P hε₀ hε₁]
          exact ofMeasure_mem_epsContamSet P ε, rfl⟩⟩
    refine le_csInf hne_img ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact hmem_core μ hμ

/-- **Schmeidler identity for the coherent 2-monotone lower envelope `\underline{P}'`**
(Section 3.1 remark, line 306): for `0 ≤ ε ≤ 1` and any nonnegative bounded Borel `f`, the Choquet
integral with respect to `\underline{P}'` coincides unconditionally with the lower expectation
`\inf_{\Pi \in \mathcal{M}(\underline{P}')} \int f \, \mathrm{d}\Pi`. -/
theorem choquetIntegral_epsContamLowerEnvelope_eq_sInf_integral_core
    (P : Measure X) [IsProbabilityMeasure P] {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {f : BoundedBorelMap X ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) :
    choquetIntegral (epsContamLowerEnvelope P ε) f =
      sInf ((fun μ : BoundedCharge X ↦ μ.integral f) '' core (epsContamLowerEnvelope P ε)) := by
  have : Nonempty X := by
    by_contra hemp
    have hempty : IsEmpty X := not_nonempty_iff.1 hemp
    exact IsProbabilityMeasure.ne_zero P (Measure.eq_zero_of_isEmpty P)
  have hb : BddBelow (range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hf_nonneg x⟩
  have hmin_nn : 0 ≤ sInf (range f) :=
    le_csInf (range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact hf_nonneg x)
  have hge_min : ∀ x, sInf (range f) ≤ f x := fun x ↦ csInf_le hb ⟨x, rfl⟩
  have hle_norm : ∀ x, f x ≤ ‖f‖ := fun x ↦
    (le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  rw [choquetIntegral_epsContamLowerEnvelope_bounded P hε₀ hε₁ f.measurable hmin_nn hge_min rfl
      hle_norm,
    core_epsContamLowerEnvelope_eq_core_epsContamScaledLowerProb P hε₀,
    sInf_integral_core_epsContamScaledLowerProb_eq P hε₀ hε₁ hf_nonneg]

end LowerExpectation

/-! ### 3. Equivalence of LPM and classical Monge under $\epsilon$-contamination (Theorem 9) -/

section EquivalenceMonge

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Equivalence of lower-probability and classical pushforwards** (Theorem 9, equations
`\eqref{eq1}`–`\eqref{eq2}`): for finite measures `P`, `Q`,
`\epsilon < 1`, and measurable `T : X → Y`, `T` pushes `(1 - \epsilon) P` forward to
`(1 - \epsilon) Q` if and only if `Measure.map T P = Q`. -/
theorem pushforwardLowerProb_epsContam_eq_iff (P : Measure X) [IsFiniteMeasure P]
    (Q : Measure Y) [IsFiniteMeasure Q] {ε : ℝ} (hε₁ : ε < 1)
    {T : X → Y} (hT : Measurable T) :
    (∀ B, MeasurableSet B →
      pushforwardLowerProb T (epsContamScaledLowerProb P ε) B = epsContamScaledLowerProb Q ε B) ↔
        Measure.map T P = Q := by
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.2 (ne_of_gt hε₁)
  simp only [pushforwardLowerProb_apply, epsContamScaledLowerProb_def,
    mul_right_inj' h1ε]
  constructor
  · intro h
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply hT hB]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top Q _)).1 (h B hB)
  · intro h B hB
    simp [← h, Measure.real, Measure.map_apply hT hB]

/-- Characterization of `IsLowerProbTransportMap` between `\epsilon`-contaminated scaled lower
probabilities (`\epsilon < 1`). -/
theorem isLowerProbTransportMap_epsContam_iff (P : Measure X) [IsFiniteMeasure P]
    (Q : Measure Y) [IsFiniteMeasure Q] {ε : ℝ} (hε₁ : ε < 1) (T : X → Y) :
    IsLowerProbTransportMap (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) T ↔
      Measurable T ∧ Measure.map T P = Q := by
  rw [isLowerProbTransportMap_iff]
  exact and_congr_right fun hT ↦ pushforwardLowerProb_epsContam_eq_iff P Q hε₁ hT

/-- Characterization of `IsLowerProbTransportMap` via `ProbabilityTheory.HasLaw`
(`\epsilon < 1`). -/
theorem isLowerProbTransportMap_epsContam_iff_hasLaw (P : Measure X) [IsFiniteMeasure P]
    (Q : Measure Y) [IsFiniteMeasure Q] {ε : ℝ} (hε₁ : ε < 1) (T : X → Y) :
    IsLowerProbTransportMap (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) T ↔
      Measurable T ∧ ProbabilityTheory.HasLaw T Q P := by
  rw [isLowerProbTransportMap_epsContam_iff P Q hε₁ T]
  exact ⟨fun ⟨hT, hmap⟩ ↦ ⟨hT, ⟨hT.aemeasurable, hmap⟩⟩, fun ⟨hT, hlaw⟩ ↦ ⟨hT, hlaw.map_eq⟩⟩

/-- **Equality of LPM and classical Monge optimal values** (Theorem 9,
equation `\eqref{monge_classical}`): for `\epsilon < 1` and nonnegative measurable cost `c`,
`lpmECost c ((1 - \epsilon) P) ((1 - \epsilon) Q) = ENNReal.ofReal (1 - \epsilon) *
TauCeti.mongeCost (ENNReal.ofReal ∘ c) P Q`. -/
theorem lpmECost_epsContam_eq (P : Measure X) [IsFiniteMeasure P]
    (Q : Measure Y) [IsFiniteMeasure Q] {ε : ℝ} (hε₁ : ε < 1)
    {c : X × Y → ℝ} (hc_meas : Measurable c) (hc_nonneg : ∀ z, 0 ≤ c z) :
    lpmECost c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) =
      ENNReal.ofReal (1 - ε) * TauCeti.mongeCost (fun z ↦ ENNReal.ofReal (c z)) P Q := by
  have ha₀ : ENNReal.ofReal (1 - ε) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (sub_pos.2 hε₁)).ne'
  have ha_top : ENNReal.ofReal (1 - ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [TauCeti.mongeCost_def]
  simp only [ENNReal.mul_iInf_of_ne ha₀ ha_top]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun S hS ↦ ?_
    let S' : X → Y := hS.aemeasurable.mk S
    have hS'_meas : Measurable S' := hS.aemeasurable.measurable_mk
    have hS_ae : S =ᵐ[P] S' := hS.aemeasurable.ae_eq_mk
    have hS'_map : Measure.map S' P = Q := (Measure.map_congr hS_ae.symm).trans hS.map_eq
    have hS'_lpm :
        IsLowerProbTransportMap (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) S' :=
      (isLowerProbTransportMap_epsContam_iff P Q hε₁ S').2 ⟨hS'_meas, hS'_map⟩
    calc lpmECost c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε)
        ≤ lpmMapECost c (epsContamScaledLowerProb P ε) S' := lpmECost_le_lpmMapECost hS'_lpm
      _ = ENNReal.ofReal (1 - ε) *
            TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) P S' :=
          lpmMapECost_epsContam_eq P hε₁.le hc_meas hc_nonneg hS'_meas
      _ = ENNReal.ofReal (1 - ε) *
            TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) P S := by
          rw [TauCeti.transportMapCost_congr hS_ae.symm]
  · refine le_lpmECost fun T hT ↦ ?_
    obtain ⟨hT_meas, hT_law⟩ := (isLowerProbTransportMap_epsContam_iff_hasLaw P Q hε₁ T).1 hT
    rw [lpmMapECost_epsContam_eq P hε₁.le hc_meas hc_nonneg hT_meas]
    exact iInf₂_le T hT_law

/-- **Equivalence of LPM minimizers and measurable Monge minimizers** (Theorem 9, equation
`\eqref{monge_classical}`): for `\epsilon < 1` and
nonnegative measurable cost `c`, a map `T : X → Y` solves the LPM problem if and only if `T` is
measurable, pushes `P` forward to `Q`, and minimizes `TauCeti.transportMapCost` among all
measurable transport maps. -/
theorem isLPMOptimalMap_epsContam_iff_forall_measurable (P : Measure X) [IsFiniteMeasure P]
    (Q : Measure Y) [IsFiniteMeasure Q] {ε : ℝ} (hε₁ : ε < 1)
    {c : X × Y → ℝ} (hc_meas : Measurable c) (hc_nonneg : ∀ z, 0 ≤ c z) (T : X → Y) :
    IsLPMOptimalMap c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) T ↔
      Measurable T ∧ Measure.map T P = Q ∧
        ∀ S, Measurable S → Measure.map S P = Q →
          TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) P T ≤
            TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) P S := by
  have ha₀ : ENNReal.ofReal (1 - ε) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (sub_pos.2 hε₁)).ne'
  have ha_top : ENNReal.ofReal (1 - ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [isLPMOptimalMap_iff, isLowerProbTransportMap_epsContam_iff P Q hε₁ T, and_assoc]
  refine and_congr_right fun hT_meas ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h S hS_meas hS_map
    have hS_lpm :
        IsLowerProbTransportMap (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) S :=
      (isLowerProbTransportMap_epsContam_iff P Q hε₁ S).2 ⟨hS_meas, hS_map⟩
    have hle := h S hS_lpm
    rw [lpmMapECost_epsContam_eq P hε₁.le hc_meas hc_nonneg hT_meas,
      lpmMapECost_epsContam_eq P hε₁.le hc_meas hc_nonneg hS_meas] at hle
    exact (ENNReal.mul_le_mul_iff_right ha₀ ha_top).1 hle
  · intro h S hS_lpm
    obtain ⟨hS_meas, hS_map⟩ := (isLowerProbTransportMap_epsContam_iff P Q hε₁ S).1 hS_lpm
    rw [lpmMapECost_epsContam_eq P hε₁.le hc_meas hc_nonneg hT_meas,
      lpmMapECost_epsContam_eq P hε₁.le hc_meas hc_nonneg hS_meas]
    exact mul_le_mul_right (h S hS_meas hS_map) _

/-- **Equivalence of LPM minimizers and `TauCeti.IsMongeMinimizer`** (Theorem 9): for
`\epsilon < 1`, nonnegative measurable cost `c`, and
measurable `T : X → Y`, `T` is an LPM optimal map for `((1 - \epsilon) P, (1 - \epsilon) Q)` if
and only if `T` is a classical `TauCeti.IsMongeMinimizer` for `(P, Q)` with cost
`z ↦ ENNReal.ofReal (c z)`. -/
theorem isLPMOptimalMap_epsContam_iff_isMongeMinimizer (P : Measure X) [IsFiniteMeasure P]
    (Q : Measure Y) [IsFiniteMeasure Q] {ε : ℝ} (hε₁ : ε < 1)
    {c : X × Y → ℝ} (hc_meas : Measurable c) (hc_nonneg : ∀ z, 0 ≤ c z)
    {T : X → Y} (hT_meas : Measurable T) :
    IsLPMOptimalMap c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) T ↔
      TauCeti.IsMongeMinimizer (fun z ↦ ENNReal.ofReal (c z)) P Q T := by
  rw [isLPMOptimalMap_epsContam_iff_forall_measurable P Q hε₁ hc_meas hc_nonneg T,
    TauCeti.isMongeMinimizer_iff]
  refine ⟨fun ⟨_, hmap, hmin⟩ ↦ ⟨⟨hT_meas.aemeasurable, hmap⟩, fun S hS ↦ ?_⟩,
    fun ⟨hlaw, hmin⟩ ↦ ⟨hT_meas, hlaw.map_eq, fun S hS_meas hS_map ↦
      hmin S ⟨hS_meas.aemeasurable, hS_map⟩⟩⟩
  let S' : X → Y := hS.aemeasurable.mk S
  have hS'_meas : Measurable S' := hS.aemeasurable.measurable_mk
  have hS_ae : S =ᵐ[P] S' := hS.aemeasurable.ae_eq_mk
  have hS'_map : Measure.map S' P = Q := (Measure.map_congr hS_ae.symm).trans hS.map_eq
  calc TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) P T
      ≤ TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) P S' :=
        hmin S' hS'_meas hS'_map
    _ = TauCeti.transportMapCost (fun z ↦ ENNReal.ofReal (c z)) P S :=
        TauCeti.transportMapCost_congr hS_ae.symm _

/-- **Nonexistence of LPM transport maps from a contaminated Dirac measure to a non-Dirac target**
(Section 3.1, Footnote 5, line 310): when `ε < 1` and `Q` assigns mass strictly less than `1` to
every singleton, no measurable map transports `(1 - ε) δ_{x₀}` to `(1 - ε) Q`. -/
theorem not_exists_isLowerProbTransportMap_dirac [MeasurableSingletonClass Y]
    (x₀ : X) (Q : Measure Y) [IsProbabilityMeasure Q] {ε : ℝ} (hε₁ : ε < 1)
    (hQ : ∀ y : Y, Q {y} ≠ 1) :
    ¬ ∃ T : X → Y,
      IsLowerProbTransportMap
        (epsContamScaledLowerProb (Measure.dirac x₀) ε) (epsContamScaledLowerProb Q ε) T := by
  rintro ⟨T, hT⟩
  obtain ⟨hT_meas, hmap⟩ :=
    (isLowerProbTransportMap_epsContam_iff (Measure.dirac x₀) Q hε₁ T).1 hT
  have hy : (Measure.map T (Measure.dirac x₀)) {T x₀} = Q {T x₀} := by rw [hmap]
  rw [Measure.map_apply hT_meas (MeasurableSet.singleton (T x₀)),
    Measure.dirac_apply' x₀ (hT_meas (MeasurableSet.singleton (T x₀))),
    Set.indicator_of_mem (Set.mem_preimage.2 (Set.mem_singleton (T x₀))), Pi.one_apply] at hy
  exact hQ (T x₀) hy.symm

end EquivalenceMonge

/-! ### 4. Equal contamination levels under transport (Section 3.1 remark) -/

section ContaminationLevel

/-- **Equality of contamination levels under lower-probability transport** (Section 3.1 remark,
line 360): if `P` and `Q` are probability measures and `T` pushes `(1 - \epsilon) P` forward to
`(1 - \epsilon') Q`, then `\epsilon = \epsilon'`. -/
theorem eq_eps_of_isLowerProbTransportMap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε ε' : ℝ} {T : X → Y}
    (hT : IsLowerProbTransportMap (epsContamScaledLowerProb P ε)
      (epsContamScaledLowerProb Q ε') T) :
    ε = ε' := by
  have huniv := hT.2 Set.univ MeasurableSet.univ
  rw [pushforwardLowerProb_apply, Set.preimage_univ,
    epsContamScaledLowerProb_univ, epsContamScaledLowerProb_univ] at huniv
  linarith

end ContaminationLevel

/-! ### 5. One-dimensional LPM optimality and uniqueness (Corollary 10) -/

section OneDimLPM

/-- Canonical monotone transport map `T(x) = F_Q^{-1}(F_P(x))` between one-dimensional probability
laws `P` and `Q` on `ℝ` (Corollary 10). -/
def oneDimOTMap (P Q : Measure ℝ) : ℝ → ℝ :=
  fun x ↦ Q.quantile (ProbabilityTheory.cdf P x)

/-- Definitional unfolding of `oneDimOTMap`. -/
theorem oneDimOTMap_def (P Q : Measure ℝ) :
    oneDimOTMap P Q = fun x ↦ Q.quantile (ProbabilityTheory.cdf P x) := by
  rfl

/-- Pointwise evaluation of `oneDimOTMap`. -/
@[simp, grind =]
theorem oneDimOTMap_apply (P Q : Measure ℝ) (x : ℝ) :
    oneDimOTMap P Q x = Q.quantile (ProbabilityTheory.cdf P x) := by
  rfl

/-- `oneDimOTMap P Q` is Borel measurable. -/
@[fun_prop]
theorem measurable_oneDimOTMap (P Q : Measure ℝ) : Measurable (oneDimOTMap P Q) :=
  (Measure.measurable_quantile Q).comp (ProbabilityTheory.cdf P).mono.measurable

/-- When `P` is an atomless probability measure and `Q` is a probability measure on `ℝ`,
`oneDimOTMap P Q` pushes `P` forward to `Q`. -/
theorem hasLaw_oneDimOTMap (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [NullSingletonClass P] :
    ProbabilityTheory.HasLaw (oneDimOTMap P Q) Q P where
  aemeasurable := (measurable_oneDimOTMap P Q).aemeasurable
  map_eq := by
    have hcomp : oneDimOTMap P Q = Q.quantile ∘ ProbabilityTheory.cdf P := rfl
    rw [hcomp, ← Measure.map_map (Measure.measurable_quantile Q)
      (ProbabilityTheory.cdf P).mono.measurable,
      Measure.cdf_map_eq_volume_restrict P,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
      Measure.map_quantile_volume_Ioo Q]

/-- When `P` is an atomless probability measure and `Q` is a probability measure on `ℝ`, the graph
plan of `oneDimOTMap P Q` equals the monotone quantile coupling `P.quantileCoupling Q`. -/
theorem graphPlan_oneDimOTMap_eq_quantileCoupling (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] :
    TauCeti.graphPlan (oneDimOTMap P Q) P = P.quantileCoupling Q := by
  have hq_meas : Measurable (fun t : ℝ ↦ (P.quantile t, Q.quantile t)) :=
    (Measure.measurable_quantile P).prodMk (Measure.measurable_quantile Q)
  have hcdf_meas : Measurable (ProbabilityTheory.cdf P) :=
    (ProbabilityTheory.cdf P).mono.measurable
  rw [Measure.quantileCoupling_def, MeasureTheory.restrict_Ioo_eq_restrict_Icc,
    ← Measure.cdf_map_eq_volume_restrict P, Measure.map_map hq_meas hcdf_meas,
    TauCeti.graphPlan_def]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quantile_cdf_ae P] with x hx
  exact Prod.ext hx.symm rfl

/-- For any nonnegative strictly convex function `h : ℝ → ℝ`, `P.quantileCoupling Q` is an
optimal transport plan for `c(x, y) = ENNReal.ofReal (h (x - y))` whenever the optimal transport
cost is finite. -/
theorem isOptimalCoupling_quantileCoupling_strictConvexOn {h : ℝ → ℝ}
    (hnonneg : ∀ u, 0 ≤ h u) (hstrict : StrictConvexOn ℝ Set.univ h)
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : TauCeti.transportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) P Q ≠ ⊤) :
    TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2)))
      (P.quantileCoupling Q) P Q := by
  have hcont : Continuous h := continuousOn_univ.1
    (by simpa only [interior_univ] using ConvexOn.continuousOn_interior hstrict.convexOn)
  have hc_cont : Continuous (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) :=
    ENNReal.continuous_ofReal.comp (hcont.comp (continuous_fst.sub continuous_snd))
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling P Q hc_cont.lowerSemicontinuous
  rwa [Measure.eq_quantileCoupling_of_isOptimalCoupling_strictConvexOn hcont hnonneg hstrict
    hπ hfin] at hπ

/-- **Optimality of `oneDimOTMap P Q` for the one-dimensional LPM problem** (Corollary 10,
existence part): let `P, Q` be probability measures on `ℝ` with `P` atomless,
`\epsilon < 1`, and `h : ℝ → ℝ` nonnegative and strictly convex with finite optimal transport
cost for `c(x, y) = h(x - y)`. Then `T = F_Q^{-1} \circ F_P` solves the LPM problem between
`(1 - \epsilon) P` and `(1 - \epsilon) Q`. -/
theorem isLPMOptimalMap_oneDimOTMap_of_strictConvexOn {h : ℝ → ℝ}
    (hnonneg : ∀ u, 0 ≤ h u) (hstrict : StrictConvexOn ℝ Set.univ h)
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [NullSingletonClass P]
    {ε : ℝ} (hε₁ : ε < 1)
    (hfin : TauCeti.transportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) P Q ≠ ⊤) :
    IsLPMOptimalMap (fun z : ℝ × ℝ ↦ h (z.1 - z.2))
      (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) (oneDimOTMap P Q) := by
  have hcont : Continuous h := continuousOn_univ.1
    (by simpa only [interior_univ] using ConvexOn.continuousOn_interior hstrict.convexOn)
  have hc_meas : Measurable (fun z : ℝ × ℝ ↦ h (z.1 - z.2)) :=
    (hcont.comp (continuous_fst.sub continuous_snd)).measurable
  have hopt_plan := isOptimalCoupling_quantileCoupling_strictConvexOn hnonneg hstrict P Q hfin
  rw [← graphPlan_oneDimOTMap_eq_quantileCoupling P Q] at hopt_plan
  have hkant :
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) P Q (oneDimOTMap P Q) :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      (hasLaw_oneDimOTMap P Q)
      (ENNReal.continuous_ofReal.measurable.comp hc_meas).aemeasurable).2 hopt_plan
  exact (isLPMOptimalMap_epsContam_iff_isMongeMinimizer P Q hε₁ hc_meas
    (fun z ↦ hnonneg (z.1 - z.2)) (measurable_oneDimOTMap P Q)).2 hkant.isMongeMinimizer

/-- **`P`-almost everywhere uniqueness of the one-dimensional LPM optimal map** (Corollary 10,
uniqueness part): under the hypotheses of `isLPMOptimalMap_oneDimOTMap_of_strictConvexOn`, every
optimal map `S : ℝ → ℝ` for the LPM problem agrees `P`-almost everywhere with
`oneDimOTMap P Q = F_Q^{-1} \circ F_P`. -/
theorem ae_eq_oneDimOTMap_of_isLPMOptimalMap_strictConvexOn {h : ℝ → ℝ}
    (hnonneg : ∀ u, 0 ≤ h u) (hstrict : StrictConvexOn ℝ Set.univ h)
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [NullSingletonClass P]
    {ε : ℝ} (hε₁ : ε < 1)
    (hfin : TauCeti.transportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) P Q ≠ ⊤)
    {S : ℝ → ℝ}
    (hS : IsLPMOptimalMap (fun z : ℝ × ℝ ↦ h (z.1 - z.2))
      (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) S) :
    S =ᵐ[P] oneDimOTMap P Q := by
  have hcont : Continuous h := continuousOn_univ.1
    (by simpa only [interior_univ] using ConvexOn.continuousOn_interior hstrict.convexOn)
  have hc_meas : Measurable (fun z : ℝ × ℝ ↦ h (z.1 - z.2)) :=
    (hcont.comp (continuous_fst.sub continuous_snd)).measurable
  have hc_emeas : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) :=
    ENNReal.continuous_ofReal.measurable.comp hc_meas
  have hopt_q := isOptimalCoupling_quantileCoupling_strictConvexOn hnonneg hstrict P Q hfin
  rw [← graphPlan_oneDimOTMap_eq_quantileCoupling P Q] at hopt_q
  have hkant_q :
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) P Q (oneDimOTMap P Q) :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      (hasLaw_oneDimOTMap P Q) hc_emeas.aemeasurable).2 hopt_q
  have hmonge_S :
      TauCeti.IsMongeMinimizer (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) P Q S :=
    (isLPMOptimalMap_epsContam_iff_isMongeMinimizer P Q hε₁ hc_meas
      (fun z ↦ hnonneg (z.1 - z.2)) hS.1.1).1 hS
  have hkant_S :
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) P Q S :=
    TauCeti.isKantorovichOptimalTransportMap_iff.2
      ⟨hmonge_S, hkant_q.mongeCost_eq_transportCost⟩
  have hopt_S :
      TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2)))
        (TauCeti.graphPlan S P) P Q :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      hkant_S.toHasLaw hc_emeas.aemeasurable).1 hkant_S
  have hgp_eq : TauCeti.graphPlan S P = TauCeti.graphPlan (oneDimOTMap P Q) P :=
    (Measure.eq_quantileCoupling_of_isOptimalCoupling_strictConvexOn hcont hnonneg hstrict
      hopt_S hfin).trans (graphPlan_oneDimOTMap_eq_quantileCoupling P Q).symm
  exact (TauCeti.graphPlan_eq_graphPlan_iff hS.1.1.aemeasurable
    (measurable_oneDimOTMap P Q).aemeasurable).1 hgp_eq

/-- Finiteness of optimal transport cost on `ℝ` under polynomial growth `h(u) ≤ C (1 + |u|^p)`
(`1 ≤ p`) and finite `p`-th moments of `P` and `Q`. -/
theorem transportCost_strictConvexOn_ne_top_of_rpow_bound {h : ℝ → ℝ}
    (hnonneg : ∀ u, 0 ≤ h u) (hstrict : StrictConvexOn ℝ Set.univ h)
    {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (hgrowth : ∀ u, h u ≤ C * (1 + |u| ^ p))
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP_mom : Integrable (fun x : ℝ ↦ |x| ^ p) P) (hQ_mom : Integrable (fun y : ℝ ↦ |y| ^ p) Q) :
    TauCeti.transportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (z.1 - z.2))) P Q ≠ ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcont : Continuous h := continuousOn_univ.1
    (by simpa only [interior_univ] using ConvexOn.continuousOn_interior hstrict.convexOn)
  have hconv_rpow : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := convexOn_rpow hp
  have hrpow_sub : ∀ x y : ℝ, |x - y| ^ p ≤ (2 : ℝ) ^ p * (|x| ^ p + |y| ^ p) := by
    intro x y
    have htri : |x - y| ≤ |x| + |y| := abs_sub x y
    have hhalf : (|x| + |y|) / 2 = (1 / 2 : ℝ) • |x| + (1 / 2 : ℝ) • |y| := by
      simp only [smul_eq_mul]; ring
    have hmid := hconv_rpow.2 (abs_nonneg x) (abs_nonneg y)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hhalf] at hmid
    simp only [smul_eq_mul] at hmid
    have hpow2 : (|x| + |y|) ^ p ≤ (2 : ℝ) ^ (p - 1) * (|x| ^ p + |y| ^ p) := by
      have hdiv : ((|x| + |y|) / 2) ^ p = (|x| + |y|) ^ p / (2 : ℝ) ^ p :=
        Real.div_rpow (add_nonneg (abs_nonneg x) (abs_nonneg y)) (by norm_num) p
      rw [hdiv] at hmid
      have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
      have hmul := (div_le_iff₀ h2p_pos).1 hmid
      calc (|x| + |y|) ^ p ≤ ((1 / 2) * |x| ^ p + (1 / 2) * |y| ^ p) * (2 : ℝ) ^ p := hmul
        _ = ((2 : ℝ) ^ p * (2 : ℝ)⁻¹) * (|x| ^ p + |y| ^ p) := by ring
        _ = (2 : ℝ) ^ (p - 1) * (|x| ^ p + |y| ^ p) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
    have h2le : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc |x - y| ^ p ≤ (|x| + |y|) ^ p := Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
      _ ≤ (2 : ℝ) ^ (p - 1) * (|x| ^ p + |y| ^ p) := hpow2
      _ ≤ (2 : ℝ) ^ p * (|x| ^ p + |y| ^ p) :=
          mul_le_mul_of_nonneg_right h2le
            (add_nonneg (Real.rpow_nonneg (abs_nonneg x) p) (Real.rpow_nonneg (abs_nonneg y) p))
  let g : ℝ × ℝ → ℝ := fun z ↦ C * (1 + (2 : ℝ) ^ p * (|z.1| ^ p + |z.2| ^ p))
  have hg_int : Integrable g (P.prod Q) := by
    have h1 : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (P.prod Q) := integrable_const 1
    have hx : Integrable (fun z : ℝ × ℝ ↦ |z.1| ^ p) (P.prod Q) := hP_mom.comp_fst Q
    have hy : Integrable (fun z : ℝ × ℝ ↦ |z.2| ^ p) (P.prod Q) := hQ_mom.comp_snd P
    exact (h1.add ((hx.add hy).const_mul ((2 : ℝ) ^ p))).const_mul C
  have hf_meas : Measurable (fun z : ℝ × ℝ ↦ h (z.1 - z.2)) :=
    (hcont.comp (continuous_fst.sub continuous_snd)).measurable
  have hf_int : Integrable (fun z : ℝ × ℝ ↦ h (z.1 - z.2)) (P.prod Q) := by
    refine hg_int.mono' hf_meas.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hnonneg (z.1 - z.2))]
    calc h (z.1 - z.2) ≤ C * (1 + |z.1 - z.2| ^ p) := hgrowth (z.1 - z.2)
      _ ≤ C * (1 + (2 : ℝ) ^ p * (|z.1| ^ p + |z.2| ^ p)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (hrpow_sub z.1 z.2) 1) hC
  have hprod_fin :
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (h (z.1 - z.2)) ∂P.prod Q) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int
      (Eventually.of_forall fun z ↦ hnonneg (z.1 - z.2))]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hprod_fin
    (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod P Q) _)

/-- **Corollary 10 (`\label{thm1}`, finite `p`-th moment form, optimality)**: for probability
measures `P, Q` on `ℝ` with `P` atomless and finite `p`-th moments (`1 ≤ p`), `\epsilon < 1`, and a
nonnegative strictly convex cost `h : ℝ → ℝ` with `h(u) ≤ C (1 + |u|^p)`, `oneDimOTMap P Q`
solves the LPM problem between `(1 - \epsilon) P` and `(1 - \epsilon) Q`. -/
theorem isLPMOptimalMap_oneDimOTMap_of_rpow_bound {h : ℝ → ℝ}
    (hnonneg : ∀ u, 0 ≤ h u) (hstrict : StrictConvexOn ℝ Set.univ h)
    {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (hgrowth : ∀ u, h u ≤ C * (1 + |u| ^ p))
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [NullSingletonClass P]
    (hP_mom : Integrable (fun x : ℝ ↦ |x| ^ p) P) (hQ_mom : Integrable (fun y : ℝ ↦ |y| ^ p) Q)
    {ε : ℝ} (hε₁ : ε < 1) :
    IsLPMOptimalMap (fun z : ℝ × ℝ ↦ h (z.1 - z.2))
      (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) (oneDimOTMap P Q) :=
  isLPMOptimalMap_oneDimOTMap_of_strictConvexOn hnonneg hstrict P Q hε₁
    (transportCost_strictConvexOn_ne_top_of_rpow_bound hnonneg hstrict hp hC hgrowth P Q
      hP_mom hQ_mom)

/-- **Corollary 10 (`\label{thm1}`, finite `p`-th moment form, uniqueness)**: under the
hypotheses of `isLPMOptimalMap_oneDimOTMap_of_rpow_bound`, every optimal map `S : ℝ → ℝ` for the
LPM problem agrees `P`-almost everywhere with `oneDimOTMap P Q = F_Q^{-1} \circ F_P`. -/
theorem ae_eq_oneDimOTMap_of_isLPMOptimalMap_rpow_bound {h : ℝ → ℝ}
    (hnonneg : ∀ u, 0 ≤ h u) (hstrict : StrictConvexOn ℝ Set.univ h)
    {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) (hgrowth : ∀ u, h u ≤ C * (1 + |u| ^ p))
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [NullSingletonClass P]
    (hP_mom : Integrable (fun x : ℝ ↦ |x| ^ p) P) (hQ_mom : Integrable (fun y : ℝ ↦ |y| ^ p) Q)
    {ε : ℝ} (hε₁ : ε < 1)
    {S : ℝ → ℝ}
    (hS : IsLPMOptimalMap (fun z : ℝ × ℝ ↦ h (z.1 - z.2))
      (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) S) :
    S =ᵐ[P] oneDimOTMap P Q :=
  ae_eq_oneDimOTMap_of_isLPMOptimalMap_strictConvexOn hnonneg hstrict P Q hε₁
    (transportCost_strictConvexOn_ne_top_of_rpow_bound hnonneg hstrict hp hC hgrowth P Q
      hP_mom hQ_mom) hS

/-- Concrete joint-hypothesis instantiation of Corollary 10 for atomless uniform
distributions on `(0, 1)` and `(1, 2)` with strictly convex quadratic cost `h(u) = u^2`, `p = 2`,
and `ε = 1/2`. -/
theorem isLPMOptimalMap_oneDimOTMap_uniform_sq :
    let P : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let Q : Measure ℝ := volume.restrict (Ioo (1 : ℝ) 2)
    IsLPMOptimalMap (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)
      (epsContamScaledLowerProb P (1 / 2)) (epsContamScaledLowerProb Q (1 / 2))
      (oneDimOTMap P Q) ∧
    ∀ S : ℝ → ℝ,
      IsLPMOptimalMap (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)
        (epsContamScaledLowerProb P (1 / 2)) (epsContamScaledLowerProb Q (1 / 2)) S →
      S =ᵐ[P] oneDimOTMap P Q := by
  intro P Q
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q]; norm_num⟩
  have hP_noAtom : NullSingletonClass P := ⟨fun x ↦ by
    simp only [P, Measure.restrict_apply (MeasurableSet.singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)⟩
  have hstrict : StrictConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    have hpos : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hxy))
    linarith
  have hgrowth : ∀ u : ℝ, u ^ 2 ≤ 1 * (1 + |u| ^ (2 : ℝ)) := by
    intro u
    rw [Real.rpow_two, sq_abs]
    linarith
  have hP_mom : Integrable (fun x : ℝ ↦ |x| ^ (2 : ℝ)) P := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top (by fun_prop) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.rpow_two, sq_abs, Real.norm_of_nonneg (sq_nonneg x)]
    nlinarith [hx.1, hx.2]
  have hQ_mom : Integrable (fun y : ℝ ↦ |y| ^ (2 : ℝ)) Q := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top (by fun_prop) 4 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [Real.rpow_two, sq_abs, Real.norm_of_nonneg (sq_nonneg y)]
    nlinarith [hy.1, hy.2]
  exact ⟨isLPMOptimalMap_oneDimOTMap_of_rpow_bound (fun u ↦ sq_nonneg u) hstrict
      one_le_two zero_le_one hgrowth P Q hP_mom hQ_mom (by norm_num),
    fun S hS ↦ ae_eq_oneDimOTMap_of_isLPMOptimalMap_rpow_bound (fun u ↦ sq_nonneg u) hstrict
      one_le_two zero_le_one hgrowth P Q hP_mom hQ_mom (by norm_num) hS⟩

end OneDimLPM

end Papers.arxiv_2410_03267
