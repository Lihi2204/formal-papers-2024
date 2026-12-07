module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofeng Lin, Yanqi Qiu, Kai Wang, "Number
   rigid determinantal point processes induced by generalized Cantor sets", arXiv:2407.14168v1,
   https://arxiv.org/abs/2407.14168. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.Determinantal.Basic
public import PaperLib.Probability.PointProcess.NumberRigidity
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Papers.arxiv_2407_14168.CantorSet
public import Papers.arxiv_2407_14168.DeterminantalExistence

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2407_14168.FourierDecay
import Papers.arxiv_2407_14168.VarianceCutoff
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Ghosh–Peres Number Rigidity for Determinantal Point Processes Induced by Generalized Cantor Sets

This module formalizes Sections 1.2 and 1.4 of Zhaofeng Lin, Yanqi Qiu, and Kai Wang, *Number rigid
determinantal point processes induced by generalized Cantor sets* (`arXiv:2407.14168v1`), proving:

- **Proposition 1.3 (`main.tex:309–311`)**: Ghosh–Peres
  linear-statistics criterion for number rigidity of point processes, proved both for general
  locally finite measures `LocallyFiniteMeasure E` on Hausdorff Borel spaces (covering all locally
  compact Polish spaces and non-simple configurations in `Conf(E)`) via
  `ghosh_peres_number_rigid_locallyFiniteMeasure` and
  `ghosh_peres_number_rigid_real_locallyFiniteMeasure`,
  and for simple configurations `PointConfig E` on proper metric Borel spaces via
  `ghosh_peres_number_rigid` and `ghosh_peres_number_rigid_real`.
- **Theorem 1.1 (`main.tex:293–299`)**: Construction of the determinantal
  point processes `cantorDPP α` and `cantorComplementDPP α` via Macchi–Soshnikov–Shirai–Takahashi
  (`main.tex:289`) and sufficient condition
  `∑' n, (cantorGapLength α n) ^ (1 / 4 ^ ((n + 1) / δ)) < ∞` (`0 < δ < 1`) for both `cantorDPP α`
  and `cantorComplementDPP α` (as well as every determinantal point process with kernel
  `cantorKernel α = 𝓕 (1_C)(x - y)` or `cantorComplementKernel α = 𝓕 (1_I)(x - y)`) to be
  number rigid (`cantorDPP_isNumberRigid`, `cantorComplementDPP_isNumberRigid`,
  `cantor_dpp_isNumberRigid`, `cantorComplement_dpp_isNumberRigid`,
  `cantor_and_complement_dpp_isNumberRigid`).
- **Theorem 1.2 (`main.tex:303–305`)**: Constructive existence, for every
  prescribed Lebesgue measure `θ ∈ [0, 1)`, of a generalized Cantor set `C` with
  `volume.real C = θ` whose associated determinantal point processes `cantorDPP α` and
  `cantorComplementDPP α` exist and are number rigid
  (`exists_generalizedCantorSet_volume_eq_and_numberRigid`).

## Main declarations

- `Papers.arxiv_2407_14168.locallyFiniteLinearStat`,
  `Papers.arxiv_2407_14168.complexLocallyFiniteLinearStat`,
  `Papers.arxiv_2407_14168.complexLocallyFiniteLinearStatVariance`,
  `Papers.arxiv_2407_14168.complexPointConfigLinearStat`,
  `Papers.arxiv_2407_14168.complexLinearStatVariance`: real- and complex-valued linear statistics
  and their `L²` variance on `LocallyFiniteMeasure E` and `PointConfig E`.
- `Papers.arxiv_2407_14168.ghosh_peres_number_rigid_real_locallyFiniteMeasure`,
  `Papers.arxiv_2407_14168.ghosh_peres_number_rigid_locallyFiniteMeasure`,
  `Papers.arxiv_2407_14168.ghosh_peres_number_rigid_real`,
  `Papers.arxiv_2407_14168.ghosh_peres_number_rigid`:
  **Proposition 1.3** (`main.tex:309–311`).
- `Papers.arxiv_2407_14168.cantorKernel`,
  `Papers.arxiv_2407_14168.cantorComplementKernel`: translation-invariant Fourier projection
  kernels `K_C(x, y) = 𝓕 (1_C)(x - y)` and `K_I(x, y) = 𝓕 (1_I)(x - y)` (Eq. (5), `main.tex:286`).
- `Papers.arxiv_2407_14168.cantorDPP`,
  `Papers.arxiv_2407_14168.cantorComplementDPP`,
  `Papers.arxiv_2407_14168.isProbabilityMeasure_cantorDPP`,
  `Papers.arxiv_2407_14168.isProbabilityMeasure_cantorComplementDPP`,
  `Papers.arxiv_2407_14168.isDeterminantalPointProcess_cantorDPP`,
  `Papers.arxiv_2407_14168.isDeterminantalPointProcess_cantorComplementDPP`:
  Macchi–Soshnikov–Shirai–Takahashi determinantal point processes `P_{K_C}` and `P_{K_I}`
  (`main.tex:289`).
- `Papers.arxiv_2407_14168.cantorDPP_isNumberRigid`,
  `Papers.arxiv_2407_14168.cantorComplementDPP_isNumberRigid`,
  `Papers.arxiv_2407_14168.cantor_dpp_isNumberRigid`,
  `Papers.arxiv_2407_14168.cantorComplement_dpp_isNumberRigid`,
  `Papers.arxiv_2407_14168.cantor_and_complement_dpp_isNumberRigid`: **Theorem 1.1**
  (`main.tex:293–299`).
- `Papers.arxiv_2407_14168.exists_generalizedCantorSet_volume_eq_and_numberRigid`: **Theorem 1.2**
  (`main.tex:303–305`).

## Source correspondence

- `main.tex` (`arXiv:2407.14168v1`), Section 1.2 & Section 1.4:
  - Proposition 1.3 (`main.tex:309–311`): `ghosh_peres_number_rigid_locallyFiniteMeasure`,
    `ghosh_peres_number_rigid_real_locallyFiniteMeasure`, `ghosh_peres_number_rigid`,
    `ghosh_peres_number_rigid_real`.
  - Equation (5) (`main.tex:286–288`): `cantorKernel`, `cantorComplementKernel`.
  - Macchi–Soshnikov–Shirai–Takahashi existence (`main.tex:289`): `cantorDPP`,
    `cantorComplementDPP`, `isDeterminantalPointProcess_cantorDPP`,
    `isDeterminantalPointProcess_cantorComplementDPP`.
  - Theorem 1.1 (`main.tex:293–299` & `337–342`): `cantorDPP_isNumberRigid`,
    `cantorComplementDPP_isNumberRigid`, `cantor_dpp_isNumberRigid`,
    `cantorComplement_dpp_isNumberRigid`, `cantor_and_complement_dpp_isNumberRigid`.
  - Theorem 1.2 (`main.tex:303–305` & `344–361`):
    `exists_generalizedCantorSet_volume_eq_and_numberRigid`.
-/

public section

namespace Papers.arxiv_2407_14168

open Bornology Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal FourierTransform NNReal ProbabilityTheory Topology

/-! ### Proposition 1.3: Ghosh–Peres number rigidity criterion -/

section GhoshPeresCriterion

/-- Complex-valued linear statistic `∑_{x ∈ ω} f(x)` of an observable `f : E → ℂ` on a point
configuration `ω : PointConfig E`. -/
noncomputable def complexPointConfigLinearStat {E : Type*} [Bornology E] [MeasurableSpace E]
    (f : E → ℂ) (ω : PointConfig E) : ℂ :=
  ∫ x, f x ∂ω.toMeasure

/-- Unfolding equation for `complexPointConfigLinearStat`. -/
theorem complexPointConfigLinearStat_def {E : Type*} [Bornology E] [MeasurableSpace E]
    (f : E → ℂ) (ω : PointConfig E) :
    complexPointConfigLinearStat f ω = ∫ x, f x ∂ω.toMeasure := by
  unfold complexPointConfigLinearStat; rfl

/-- Variance `𝔼[‖S_f - 𝔼[S_f]‖²]` of a complex-valued linear statistic `S_f` under a probability
measure `P` on `PointConfig E`. -/
noncomputable def complexLinearStatVariance {E : Type*} [Bornology E] [MeasurableSpace E]
    (f : E → ℂ) (P : Measure (PointConfig E)) : ℝ :=
  ∫ ω : PointConfig E,
    ‖complexPointConfigLinearStat f ω - ∫ ω', complexPointConfigLinearStat f ω' ∂P‖ ^ 2 ∂P

/-- Unfolding equation for `complexLinearStatVariance`. -/
theorem complexLinearStatVariance_def {E : Type*} [Bornology E] [MeasurableSpace E]
    (f : E → ℂ) (P : Measure (PointConfig E)) :
    complexLinearStatVariance f P =
      ∫ ω : PointConfig E,
        ‖complexPointConfigLinearStat f ω - ∫ ω', complexPointConfigLinearStat f ω' ∂P‖ ^ 2 ∂P := by
  unfold complexLinearStatVariance; rfl

/-- Real-valued linear statistic `∫ x, f x ∂η` on a locally finite measure
`η : LocallyFiniteMeasure E`. -/
noncomputable def locallyFiniteLinearStat {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (f : E → ℝ) (η : LocallyFiniteMeasure E) : ℝ :=
  ∫ x, f x ∂(η : Measure E)

/-- Unfolding equation for `locallyFiniteLinearStat`. -/
theorem locallyFiniteLinearStat_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (f : E → ℝ) (η : LocallyFiniteMeasure E) :
    locallyFiniteLinearStat f η = ∫ x, f x ∂(η : Measure E) := by
  unfold locallyFiniteLinearStat; rfl

/-- Complex-valued linear statistic `∫ x, f x ∂η` on a locally finite measure
`η : LocallyFiniteMeasure E`. -/
noncomputable def complexLocallyFiniteLinearStat {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] (f : E → ℂ) (η : LocallyFiniteMeasure E) : ℂ :=
  ∫ x, f x ∂(η : Measure E)

/-- Unfolding equation for `complexLocallyFiniteLinearStat`. -/
theorem complexLocallyFiniteLinearStat_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (f : E → ℂ) (η : LocallyFiniteMeasure E) :
    complexLocallyFiniteLinearStat f η = ∫ x, f x ∂(η : Measure E) := by
  unfold complexLocallyFiniteLinearStat; rfl

/-- Variance `𝔼[‖S_f - 𝔼[S_f]‖²]` of a complex-valued linear statistic `S_f` under a probability
measure `P` on `LocallyFiniteMeasure E`. -/
noncomputable def complexLocallyFiniteLinearStatVariance {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] (f : E → ℂ) (P : Measure (LocallyFiniteMeasure E)) : ℝ :=
  ∫ η : LocallyFiniteMeasure E,
    ‖complexLocallyFiniteLinearStat f η - ∫ η', complexLocallyFiniteLinearStat f η' ∂P‖ ^ 2 ∂P

/-- Unfolding equation for `complexLocallyFiniteLinearStatVariance`. -/
theorem complexLocallyFiniteLinearStatVariance_def {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] (f : E → ℂ) (P : Measure (LocallyFiniteMeasure E)) :
    complexLocallyFiniteLinearStatVariance f P =
      ∫ η : LocallyFiniteMeasure E,
        ‖complexLocallyFiniteLinearStat f η -
          ∫ η', complexLocallyFiniteLinearStat f η' ∂P‖ ^ 2 ∂P := by
  unfold complexLocallyFiniteLinearStatVariance; rfl

private lemma pointConfig_toMeasure_lt_top_of_isBounded {E : Type*} [Bornology E]
    [MeasurableSpace E] (ω : PointConfig E) {B : Set E} (hBm : MeasurableSet B)
    (hBb : IsBounded B) : ω.toMeasure B < ∞ := by
  rw [ω.toMeasure_apply hBm]
  exact ENat.toENNReal_lt_top.mpr (encard_lt_top_iff.mpr (ω.finite_inter hBb))

private lemma integrable_of_hasCompactSupport_pointConfig_real {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_supp : HasCompactSupport f)
    {C : ℝ} (hf_bdd : ∀ x, ‖f x‖ ≤ C) (ω : PointConfig E) :
    Integrable f ω.toMeasure := by
  let S := tsupport f
  have hS_meas : MeasurableSet S := hf_supp.measurableSet
  have hS_fin : ω.toMeasure S < ∞ :=
    pointConfig_toMeasure_lt_top_of_isBounded ω hS_meas hf_supp.isBounded
  refine Integrable.mono' ((integrableOn_const hS_fin.ne).integrable_indicator hS_meas)
    hf_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact hf_bdd x
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, norm_zero]

private lemma integrable_of_hasCompactSupport_pointConfig_complex {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ}
    (hf_meas : Measurable f) (hf_supp : HasCompactSupport f)
    {C : ℝ} (hf_bdd : ∀ x, ‖f x‖ ≤ C) (ω : PointConfig E) :
    Integrable f ω.toMeasure := by
  let S := tsupport f
  have hS_meas : MeasurableSet S := hf_supp.measurableSet
  have hS_fin : ω.toMeasure S < ∞ :=
    pointConfig_toMeasure_lt_top_of_isBounded ω hS_meas hf_supp.isBounded
  refine Integrable.mono' ((integrableOn_const hS_fin.ne).integrable_indicator hS_meas)
    hf_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact hf_bdd x
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, norm_zero]

private lemma integrable_of_hasCompactSupport_locallyFinite_real {E : Type*} [TopologicalSpace E]
    [T2Space E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_supp : HasCompactSupport f)
    {C : ℝ} (hf_bdd : ∀ x, ‖f x‖ ≤ C) (η : LocallyFiniteMeasure E) :
    Integrable f (η : Measure E) := by
  let S := tsupport f
  have hS_meas : MeasurableSet S := hf_supp.isCompact.isClosed.measurableSet
  have hS_fin : (η : Measure E) S < ∞ := hf_supp.isCompact.measure_lt_top
  refine Integrable.mono' ((integrableOn_const hS_fin.ne).integrable_indicator hS_meas)
    hf_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact hf_bdd x
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, norm_zero]

private lemma integrable_of_hasCompactSupport_locallyFinite_complex {E : Type*} [TopologicalSpace E]
    [T2Space E] [MeasurableSpace E] [BorelSpace E] {f : E → ℂ}
    (hf_meas : Measurable f) (hf_supp : HasCompactSupport f)
    {C : ℝ} (hf_bdd : ∀ x, ‖f x‖ ≤ C) (η : LocallyFiniteMeasure E) :
    Integrable f (η : Measure E) := by
  let S := tsupport f
  have hS_meas : MeasurableSet S := hf_supp.isCompact.isClosed.measurableSet
  have hS_fin : (η : Measure E) S < ∞ := hf_supp.isCompact.measure_lt_top
  refine Integrable.mono' ((integrableOn_const hS_fin.ne).integrable_indicator hS_meas)
    hf_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact hf_bdd x
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, norm_zero]

private lemma isNumberRigidAt_of_tendstoUniformlyOn_signed_variance_zero {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : Ω → Measure E) {B : Set E} (hB : MeasurableSet B) (hfin : ∀ ω : Ω, M ω B < ∞)
    {f : ℕ → E → ℝ} (hf_meas : ∀ n, Measurable (f n))
    (hf_int : ∀ (ω : Ω) (n : ℕ), Integrable (f n) (M ω))
    (hf_unif : TendstoUniformlyOn f (fun _ ↦ (1 : ℝ)) atTop B)
    (hZ_L2 : ∀ n, MemLp (fun ω ↦ ∫ x, f n x ∂(M ω)) 2 P)
    (hZ_var : Tendsto (fun n ↦ variance (fun ω ↦ ∫ x, f n x ∂(M ω)) P) atTop (𝓝 0)) :
    IsNumberRigidAt P M B := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ ∫ x, f n x ∂(M ω)
  let m : ℕ → ℝ := fun n ↦ ∫ ω, Z n ω ∂P
  have hsub_meas :
      TendstoInMeasure P (fun n ω ↦ Z n ω - m n) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hlim_enn :
        Tendsto (fun n ↦ ENNReal.ofReal (variance (Z n) P / ε ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hZ_var.div_const (ε ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_enn
      (fun _ ↦ zero_le) fun n ↦ ?_
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
      meas_ge_le_variance_div_sq (hZ_L2 n) hε
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hsub_meas.exists_seq_tendsto_ae
  let posPart : ℕ → E → ℝ := fun n x ↦ max (f n x) 0
  let negPart : ℕ → E → ℝ := fun n x ↦ max (-f n x) 0
  let complEst : ℕ → Measure E → ℝ := fun n ν ↦
    (∫⁻ x in Bᶜ, ENNReal.ofReal (posPart n x) ∂ν).toReal -
      (∫⁻ x in Bᶜ, ENNReal.ofReal (negPart n x) ∂ν).toReal
  let g : ℕ → Measure E → EReal := fun k ν ↦ ((m (φ k) - complEst (φ k) ν : ℝ) : EReal)
  let F : Measure E → ℝ := fun ν ↦ EReal.toReal (Filter.liminf (fun k ↦ g k ν) atTop)
  have hF_meas : Measurable F := by
    refine Measurable.ereal_toReal (Measurable.liminf fun k ↦ ?_)
    have hpos_m := measurable_toReal_setLIntegral_compl hB
      ((hf_meas (φ k)).max (measurable_const : Measurable fun _ : E ↦ (0 : ℝ)))
    have hneg_m := measurable_toReal_setLIntegral_compl hB
      ((hf_meas (φ k)).neg.max (measurable_const : Measurable fun _ : E ↦ (0 : ℝ)))
    exact (measurable_const.sub (hpos_m.sub hneg_m)).coe_real_ereal
  refine ⟨F, hF_meas, ?_⟩
  filter_upwards [hφ_ae] with ω hω_sub
  have hω_fin : M ω B < ∞ := hfin ω
  have hω_lim :
      Tendsto (fun n ↦ ∫ x in B, f n x ∂(M ω)) atTop (𝓝 ((M ω).real B)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_cases hB0 : (M ω).real B = 0
    · refine ⟨0, fun n _ ↦ ?_⟩
      have hμ0 : M ω B = 0 := by
        rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left hω_fin.ne] at hB0
      simp [hB0, Measure.restrict_eq_zero.mpr hμ0, hε]
    · have hBpos : 0 < (M ω).real B := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hB0)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hf_unif (ε / (2 * (M ω).real B)) (by positivity))
      refine ⟨N, fun n hn ↦ ?_⟩
      have : IsFiniteMeasure ((M ω).restrict B) := isFiniteMeasure_restrict.mpr hω_fin.ne
      have hsub : (∫ x in B, f n x ∂(M ω)) - (M ω).real B =
          ∫ x in B, (f n x - 1) ∂(M ω) := by
        rw [show (M ω).real B = ∫ _x in B, (1 : ℝ) ∂(M ω) by simp [Measure.real],
          ← integral_sub (hf_int ω n).integrableOn (integrable_const 1)]
      have hnorm : ‖∫ x in B, (f n x - 1) ∂(M ω)‖ ≤
          (ε / (2 * (M ω).real B)) * ((M ω).restrict B).real univ := by
        refine norm_integral_le_of_norm_le_const ?_
        filter_upwards [ae_restrict_mem hB] with x hx
        rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        exact (hN n hn x hx).le
      rw [measureReal_restrict_apply_univ, Real.norm_eq_abs] at hnorm
      have hcalc : (ε / (2 * (M ω).real B)) * (M ω).real B = ε / 2 := by
        field_simp [hBpos.ne']
      rw [Real.dist_eq, hsub]
      linarith
  have hcompl_eq (n : ℕ) :
      complEst n ((M ω).restrict Bᶜ) = ∫ x in Bᶜ, f n x ∂(M ω) := by
    have hint_n : IntegrableOn (f n) Bᶜ (M ω) := (hf_int ω n).integrableOn
    have hint_pos : IntegrableOn (posPart n) Bᶜ (M ω) := hint_n.pos_part
    have hint_neg : IntegrableOn (negPart n) Bᶜ (M ω) := hint_n.neg_part
    have hsplit_fn : f n = fun x ↦ posPart n x - negPart n x := by
      ext x
      dsimp only [posPart, negPart]
      rcases le_total 0 (f n x) with hx | hx
      · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    have hpos_lint :
        (∫⁻ x in Bᶜ, ENNReal.ofReal (posPart n x) ∂((M ω).restrict Bᶜ)).toReal =
          ∫ x in Bᶜ, posPart n x ∂(M ω) := by
      rw [Measure.restrict_restrict_of_subset Subset.rfl,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun x ↦ le_max_right (f n x) 0)
          hint_pos.aestronglyMeasurable]
    have hneg_lint :
        (∫⁻ x in Bᶜ, ENNReal.ofReal (negPart n x) ∂((M ω).restrict Bᶜ)).toReal =
          ∫ x in Bᶜ, negPart n x ∂(M ω) := by
      rw [Measure.restrict_restrict_of_subset Subset.rfl,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun x ↦ le_max_right (-f n x) 0)
          hint_neg.aestronglyMeasurable]
    dsimp only [complEst]
    rw [hpos_lint, hneg_lint, ← integral_sub hint_pos hint_neg]
    exact (setIntegral_congr_fun hB.compl fun x _ ↦ congrFun hsplit_fn x).symm
  have hsplit (k : ℕ) :
      m (φ k) - complEst (φ k) ((M ω).restrict Bᶜ) =
        (∫ x in B, f (φ k) x ∂(M ω)) - (Z (φ k) ω - m (φ k)) := by
    rw [hcompl_eq (φ k)]
    have hZ_def : Z (φ k) ω = ∫ x, f (φ k) x ∂(M ω) := rfl
    linarith [integral_add_compl hB (hf_int ω (φ k))]
  have hlim_real :
      Tendsto (fun k ↦ m (φ k) - complEst (φ k) ((M ω).restrict Bᶜ))
        atTop (𝓝 ((M ω).real B)) := by
    simp_rw [hsplit]
    have h1 : Tendsto (fun k ↦ ∫ x in B, f (φ k) x ∂(M ω)) atTop (𝓝 ((M ω).real B)) :=
      hω_lim.comp hφ_mono.tendsto_atTop
    have hω0 : Tendsto (fun k ↦ Z (φ k) ω - m (φ k)) atTop (𝓝 0) := hω_sub
    simpa only [sub_zero] using h1.sub hω0
  have hg_lim :
      Tendsto (fun k ↦ g k ((M ω).restrict Bᶜ)) atTop
        (𝓝 (((M ω).real B : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hlim_real
  dsimp only [F]
  rw [hg_lim.liminf_eq, EReal.toReal_coe]

/-- Real-observable version of **Proposition 1.3** (`main.tex:309–311`)
for any probability measure `P` on `LocallyFiniteMeasure E` over a Hausdorff Borel space `E`
(in particular any locally compact Polish space, covering both simple and non-simple locally finite
configurations in `Conf(E)`). -/
theorem ghosh_peres_number_rigid_real_locallyFiniteMeasure {E : Type*} [TopologicalSpace E]
    [T2Space E] [MeasurableSpace E] [BorelSpace E] {P : Measure (LocallyFiniteMeasure E)}
    [IsProbabilityMeasure P]
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ B : Set E, IsCompact B →
      ∃ f : E → ℝ, Measurable f ∧ HasCompactSupport f ∧ (∃ C, ∀ x, ‖f x‖ ≤ C) ∧
        (∀ x ∈ B, f x = 1) ∧ MemLp (locallyFiniteLinearStat f) 2 P ∧
        variance (locallyFiniteLinearStat f) P < ε) :
    ∀ B : Set E, IsCompact B →
      IsNumberRigidAt P (fun η : LocallyFiniteMeasure E ↦ (η : Measure E)) B := by
  intro B hB
  have hBm : MeasurableSet B := hB.isClosed.measurableSet
  have hex : ∀ n : ℕ, ∃ f : E → ℝ, Measurable f ∧ HasCompactSupport f ∧
      (∃ C, ∀ x, ‖f x‖ ≤ C) ∧ (∀ x ∈ B, f x = 1) ∧
      MemLp (locallyFiniteLinearStat f) 2 P ∧
      variance (locallyFiniteLinearStat f) P < 1 / ((n : ℝ) + 1) :=
    fun n ↦ happrox (1 / ((n : ℝ) + 1)) (by positivity) B hB
  choose f hf_meas hf_supp hf_bdd hf_one hf_L2 hf_var using hex
  refine isNumberRigidAt_of_tendstoUniformlyOn_signed_variance_zero
    (fun η : LocallyFiniteMeasure E ↦ (η : Measure E)) hBm
    (fun η ↦ hB.measure_lt_top) hf_meas
    (fun η n ↦ by
      obtain ⟨C, hC⟩ := hf_bdd n
      exact integrable_of_hasCompactSupport_locallyFinite_real (hf_meas n) (hf_supp n) hC η)
    ?_
    (fun n ↦ by
      have hstat : (fun η : LocallyFiniteMeasure E ↦ ∫ x, f n x ∂(η : Measure E)) =
          locallyFiniteLinearStat (f n) :=
        funext fun η ↦ (locallyFiniteLinearStat_def (f n) η).symm
      rw [hstat]
      exact hf_L2 n)
    ?_
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [eventually_atTop]
    refine ⟨0, fun n _ x hx ↦ ?_⟩
    rw [hf_one n x hx, dist_self]
    exact hε
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat) (fun _ ↦ variance_nonneg _ _) ?_
    intro n
    dsimp only
    have hstat : (fun η : LocallyFiniteMeasure E ↦ ∫ x, f n x ∂(η : Measure E)) =
        locallyFiniteLinearStat (f n) :=
      funext fun η ↦ (locallyFiniteLinearStat_def (f n) η).symm
    rw [hstat]
    exact (hf_var n).le

/-- **Proposition 1.3** (`main.tex:309–311`, Ghosh and Peres) for
general locally finite configurations: let `P` be a Borel probability measure on
`LocallyFiniteMeasure E` over a Hausdorff Borel space `E` (in particular any locally compact
Polish space, covering non-simple locally finite configurations in `Conf(E)`). Assume that for any
`ε > 0` and any compact subset `B ⊆ E`, there exists a bounded compactly supported measurable
function `f : E → ℂ` with `f ≡ 1` on `B`, `S_f ∈ L²(P)`, and `Var_P(S_f) < ε`. Then `P` is number
rigid at every compact `B ⊆ E`. -/
theorem ghosh_peres_number_rigid_locallyFiniteMeasure {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure (LocallyFiniteMeasure E)}
    [IsProbabilityMeasure P]
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ B : Set E, IsCompact B →
      ∃ f : E → ℂ, Measurable f ∧ HasCompactSupport f ∧ (∃ C, ∀ x, ‖f x‖ ≤ C) ∧
        (∀ x ∈ B, f x = 1) ∧ MemLp (complexLocallyFiniteLinearStat f) 2 P ∧
        complexLocallyFiniteLinearStatVariance f P < ε) :
    ∀ B : Set E, IsCompact B →
      IsNumberRigidAt P (fun η : LocallyFiniteMeasure E ↦ (η : Measure E)) B := by
  refine ghosh_peres_number_rigid_real_locallyFiniteMeasure fun ε hε B hB ↦ ?_
  obtain ⟨f, hf_meas, hf_supp, ⟨C, hC⟩, hf_one, hf_L2, hf_var⟩ := happrox ε hε B hB
  let g : E → ℝ := fun x ↦ (f x).re
  have hg_meas : Measurable g := Complex.measurable_re.comp hf_meas
  have hg_supp : HasCompactSupport g := by
    refine hf_supp.of_isClosed_subset (isClosed_tsupport g) (closure_mono fun x hx ↦ ?_)
    rw [Function.mem_support] at hx ⊢
    exact fun h0 ↦ hx (by simp [g, h0])
  have hg_bdd : ∀ x, ‖g x‖ ≤ C := fun x ↦
    (Complex.abs_re_le_norm (f x)).trans (hC x)
  have hre_stat :
      locallyFiniteLinearStat g = fun η ↦ (complexLocallyFiniteLinearStat f η).re := by
    ext η
    rw [locallyFiniteLinearStat_def, complexLocallyFiniteLinearStat_def]
    have hint := integrable_of_hasCompactSupport_locallyFinite_complex hf_meas hf_supp hC η
    have hc := Complex.reCLM.integral_comp_comm hint
    dsimp only [Complex.reCLM_apply] at hc
    exact hc
  have hg_L2 : MemLp (locallyFiniteLinearStat g) 2 P := by
    rw [hre_stat]
    exact hf_L2.mono (Complex.continuous_re.aestronglyMeasurable.comp_aemeasurable
      hf_L2.aemeasurable) (Eventually.of_forall fun η ↦
        Complex.abs_re_le_norm (complexLocallyFiniteLinearStat f η))
  have hg_var_le :
      variance (locallyFiniteLinearStat g) P ≤ complexLocallyFiniteLinearStatVariance f P := by
    rw [variance_eq_integral hg_L2.aemeasurable, complexLocallyFiniteLinearStatVariance_def]
    have hmean_re :
        ∫ η, locallyFiniteLinearStat g η ∂P =
          (∫ η, complexLocallyFiniteLinearStat f η ∂P).re := by
      rw [hre_stat]
      have hc := Complex.reCLM.integral_comp_comm (hf_L2.integrable one_le_two)
      dsimp only [Complex.reCLM_apply] at hc
      exact hc
    have hdiff_L2 : MemLp
        (fun η ↦ complexLocallyFiniteLinearStat f η -
          ∫ η', complexLocallyFiniteLinearStat f η' ∂P)
        2 P := hf_L2.sub (memLp_const _)
    have hsq_int :
        Integrable (fun η ↦
          ‖complexLocallyFiniteLinearStat f η -
            ∫ η', complexLocallyFiniteLinearStat f η' ∂P‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hdiff_L2.aestronglyMeasurable).mp hdiff_L2
    have hg_sq_int :
        Integrable (fun η ↦
          (locallyFiniteLinearStat g η - ∫ η', locallyFiniteLinearStat g η' ∂P) ^ 2) P :=
      (memLp_two_iff_integrable_sq (hg_L2.sub (memLp_const _)).aestronglyMeasurable).mp
        (hg_L2.sub (memLp_const _))
    refine integral_mono hg_sq_int hsq_int fun η ↦ ?_
    rw [congrFun hre_stat η, hmean_re, ← Complex.sub_re]
    have hle := Complex.abs_re_le_norm
      (complexLocallyFiniteLinearStat f η - ∫ η', complexLocallyFiniteLinearStat f η' ∂P)
    calc
      ((complexLocallyFiniteLinearStat f η -
          ∫ η', complexLocallyFiniteLinearStat f η' ∂P).re) ^ 2
        = |(complexLocallyFiniteLinearStat f η -
            ∫ η', complexLocallyFiniteLinearStat f η' ∂P).re| ^ 2 :=
          (sq_abs _).symm
      _ ≤ ‖complexLocallyFiniteLinearStat f η -
            ∫ η', complexLocallyFiniteLinearStat f η' ∂P‖ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 2
  refine ⟨g, hg_meas, hg_supp, ⟨C, hg_bdd⟩, fun x hx ↦ by simp [g, hf_one x hx], hg_L2, ?_⟩
  exact hg_var_le.trans_lt hf_var

/-- Real-observable version of **Proposition 1.3** (`main.tex:309–311`)
on simple point configurations `PointConfig E`: if for every `ε > 0` and every compact subset
`B ⊆ E` there exists a bounded compactly supported measurable function `f : E → ℝ` with `f ≡ 1` on
`B`, `S_f ∈ L²(P)`, and `Var_P(S_f) < ε`, then `P` is number rigid. -/
theorem ghosh_peres_number_rigid_real {E : Type*} [MetricSpace E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure (PointConfig E)} [IsProbabilityMeasure P]
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ B : Set E, IsCompact B →
      ∃ f : E → ℝ, Measurable f ∧ HasCompactSupport f ∧ (∃ C, ∀ x, ‖f x‖ ≤ C) ∧
        (∀ x ∈ B, f x = 1) ∧ MemLp (pointConfigLinearStat f) 2 P ∧
        variance (pointConfigLinearStat f) P < ε) :
    IsNumberRigid P (fun ω : PointConfig E ↦ ω.toMeasure) := by
  rw [isNumberRigid_iff]
  intro B hBm hBb
  have hK : IsCompact (closure B) := hBb.isCompact_closure
  have hex : ∀ n : ℕ, ∃ f : E → ℝ, Measurable f ∧ HasCompactSupport f ∧
      (∃ C, ∀ x, ‖f x‖ ≤ C) ∧ (∀ x ∈ closure B, f x = 1) ∧
      MemLp (pointConfigLinearStat f) 2 P ∧
      variance (pointConfigLinearStat f) P < 1 / ((n : ℝ) + 1) :=
    fun n ↦ happrox (1 / ((n : ℝ) + 1)) (by positivity) (closure B) hK
  choose f hf_meas hf_supp hf_bdd hf_one hf_L2 hf_var using hex
  refine isNumberRigidAt_of_tendstoUniformlyOn_signed_variance_zero
    (fun ω : PointConfig E ↦ ω.toMeasure) hBm
    (fun ω ↦ pointConfig_toMeasure_lt_top_of_isBounded ω hBm hBb) hf_meas
    (fun ω n ↦ by
      obtain ⟨C, hC⟩ := hf_bdd n
      exact integrable_of_hasCompactSupport_pointConfig_real (hf_meas n) (hf_supp n) hC ω)
    ?_
    (fun n ↦ by
      have hstat : (fun ω : PointConfig E ↦ ∫ x, f n x ∂ω.toMeasure) =
          pointConfigLinearStat (f n) :=
        funext fun ω ↦ (pointConfigLinearStat_def (f n) ω).symm
      rw [hstat]
      exact hf_L2 n)
    ?_
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [eventually_atTop]
    refine ⟨0, fun n _ x hx ↦ ?_⟩
    rw [hf_one n x (subset_closure hx), dist_self]
    exact hε
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat) (fun _ ↦ variance_nonneg _ _) ?_
    intro n
    dsimp only
    have hstat : (fun ω : PointConfig E ↦ ∫ x, f n x ∂ω.toMeasure) =
        pointConfigLinearStat (f n) :=
      funext fun ω ↦ (pointConfigLinearStat_def (f n) ω).symm
    rw [hstat]
    exact (hf_var n).le

/-- **Proposition 1.3** (`main.tex:309–311`, Ghosh and Peres) on
`PointConfig E`: let `P` be a point process on a proper metric Borel space `E`. Assume that for any
`ε > 0` and any compact subset `B ⊆ E`, there exists a bounded compactly supported measurable
function `f : E → ℂ` such that `f ≡ 1` on `B`, `S_f ∈ L²(P)`, and `Var_P(S_f) < ε`. Then `P` is
number rigid. -/
theorem ghosh_peres_number_rigid {E : Type*} [MetricSpace E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure (PointConfig E)} [IsProbabilityMeasure P]
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ B : Set E, IsCompact B →
      ∃ f : E → ℂ, Measurable f ∧ HasCompactSupport f ∧ (∃ C, ∀ x, ‖f x‖ ≤ C) ∧
        (∀ x ∈ B, f x = 1) ∧ MemLp (complexPointConfigLinearStat f) 2 P ∧
        complexLinearStatVariance f P < ε) :
    IsNumberRigid P (fun ω : PointConfig E ↦ ω.toMeasure) := by
  refine ghosh_peres_number_rigid_real fun ε hε B hB ↦ ?_
  obtain ⟨f, hf_meas, hf_supp, ⟨C, hC⟩, hf_one, hf_L2, hf_var⟩ := happrox ε hε B hB
  let g : E → ℝ := fun x ↦ (f x).re
  have hg_meas : Measurable g := Complex.measurable_re.comp hf_meas
  have hg_supp : HasCompactSupport g := by
    refine hf_supp.of_isClosed_subset (isClosed_tsupport g) (closure_mono fun x hx ↦ ?_)
    rw [Function.mem_support] at hx ⊢
    exact fun h0 ↦ hx (by simp [g, h0])
  have hg_bdd : ∀ x, ‖g x‖ ≤ C := fun x ↦
    (Complex.abs_re_le_norm (f x)).trans (hC x)
  have hre_stat : pointConfigLinearStat g = fun ω ↦ (complexPointConfigLinearStat f ω).re := by
    ext ω
    rw [pointConfigLinearStat_def, complexPointConfigLinearStat_def]
    have hint := integrable_of_hasCompactSupport_pointConfig_complex hf_meas hf_supp hC ω
    have hc := Complex.reCLM.integral_comp_comm hint
    dsimp only [Complex.reCLM_apply] at hc
    exact hc
  have hg_L2 : MemLp (pointConfigLinearStat g) 2 P := by
    rw [hre_stat]
    exact hf_L2.mono (Complex.continuous_re.aestronglyMeasurable.comp_aemeasurable
      hf_L2.aemeasurable) (Eventually.of_forall fun ω ↦
        Complex.abs_re_le_norm (complexPointConfigLinearStat f ω))
  have hg_var_le : variance (pointConfigLinearStat g) P ≤ complexLinearStatVariance f P := by
    rw [variance_eq_integral hg_L2.aemeasurable, complexLinearStatVariance_def]
    have hmean_re :
        ∫ ω, pointConfigLinearStat g ω ∂P = (∫ ω, complexPointConfigLinearStat f ω ∂P).re := by
      rw [hre_stat]
      have hc := Complex.reCLM.integral_comp_comm (hf_L2.integrable one_le_two)
      dsimp only [Complex.reCLM_apply] at hc
      exact hc
    have hdiff_L2 : MemLp
        (fun ω ↦ complexPointConfigLinearStat f ω - ∫ ω', complexPointConfigLinearStat f ω' ∂P)
        2 P := hf_L2.sub (memLp_const _)
    have hsq_int :
        Integrable (fun ω ↦
          ‖complexPointConfigLinearStat f ω - ∫ ω', complexPointConfigLinearStat f ω' ∂P‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hdiff_L2.aestronglyMeasurable).mp hdiff_L2
    have hg_sq_int :
        Integrable (fun ω ↦ (pointConfigLinearStat g ω - ∫ ω', pointConfigLinearStat g ω' ∂P) ^ 2)
          P :=
      (memLp_two_iff_integrable_sq (hg_L2.sub (memLp_const _)).aestronglyMeasurable).mp
        (hg_L2.sub (memLp_const _))
    refine integral_mono hg_sq_int hsq_int fun ω ↦ ?_
    rw [congrFun hre_stat ω, hmean_re, ← Complex.sub_re]
    have hle := Complex.abs_re_le_norm
      (complexPointConfigLinearStat f ω - ∫ ω', complexPointConfigLinearStat f ω' ∂P)
    calc
      ((complexPointConfigLinearStat f ω - ∫ ω', complexPointConfigLinearStat f ω' ∂P).re) ^ 2
        = |(complexPointConfigLinearStat f ω -
            ∫ ω', complexPointConfigLinearStat f ω' ∂P).re| ^ 2 :=
          (sq_abs _).symm
      _ ≤ ‖complexPointConfigLinearStat f ω - ∫ ω', complexPointConfigLinearStat f ω' ∂P‖ ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 2
  refine ⟨g, hg_meas, hg_supp, ⟨C, hg_bdd⟩, fun x hx ↦ by simp [g, hf_one x hx], hg_L2, ?_⟩
  exact hg_var_le.trans_lt hf_var

end GhoshPeresCriterion

/-! ### Theorem 1.1 and Theorem 1.2: Number rigidity for generalized Cantor set DPPs -/

section CantorDPPNumberRigidity

/-- Translation-invariant Fourier projection kernel `K_C(x, y) = 𝓕 (1_C)(x - y)` on `ℝ` induced
by the generalized Cantor set `C = generalizedCantorSet α` (Eq. (5), `main.tex:286`). -/
noncomputable def cantorKernel (α : ℕ → ℝ) (x y : ℝ) : ℂ :=
  fourierIndicatorKernel (generalizedCantorSet α) x y

/-- Unfolding equation for `cantorKernel`. -/
theorem cantorKernel_def (α : ℕ → ℝ) (x y : ℝ) :
    cantorKernel α x y = fourierIndicatorKernel (generalizedCantorSet α) x y := by
  unfold cantorKernel; rfl

/-- Translation-invariant Fourier projection kernel `K_I(x, y) = 𝓕 (1_I)(x - y)` on `ℝ` induced
by the complement `I = [0, 1] \ C = cantorComplement α` (Eq. (5), `main.tex:286`). -/
noncomputable def cantorComplementKernel (α : ℕ → ℝ) (x y : ℝ) : ℂ :=
  fourierIndicatorKernel (cantorComplement α) x y

/-- Unfolding equation for `cantorComplementKernel`. -/
theorem cantorComplementKernel_def (α : ℕ → ℝ) (x y : ℝ) :
    cantorComplementKernel α x y = fourierIndicatorKernel (cantorComplement α) x y := by
  unfold cantorComplementKernel; rfl

/-- Finite Lebesgue measure of the generalized Cantor set `generalizedCantorSet α`. -/
theorem volume_generalizedCantorSet_lt_top (α : ℕ → ℝ) :
    volume (generalizedCantorSet α) < ∞ :=
  lt_of_le_of_lt (measure_mono (generalizedCantorSet_subset_Icc α))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- Finite Lebesgue measure of the complement `cantorComplement α = [0, 1] \ C`. -/
theorem volume_cantorComplement_lt_top (α : ℕ → ℝ) :
    volume (cantorComplement α) < ∞ := by
  have hsub : cantorComplement α ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [cantorComplement_def]; exact Set.sdiff_subset
  exact lt_of_le_of_lt (measure_mono hsub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- Determinantal point process `P_{K_C}` on `PointConfig ℝ` with respect to Lebesgue measure
`volume` and correlation kernel `cantorKernel α`, constructed via the
Macchi–Soshnikov–Shirai–Takahashi theorem (`main.tex:289`). -/
noncomputable def cantorDPP (α : ℕ → ℝ) : Measure (PointConfig ℝ) :=
  fourierIndicatorDPP (measurableSet_generalizedCantorSet α) (volume_generalizedCantorSet_lt_top α)

/-- Unfolding equation for `cantorDPP`. -/
theorem cantorDPP_def (α : ℕ → ℝ) :
    cantorDPP α =
      fourierIndicatorDPP (measurableSet_generalizedCantorSet α)
        (volume_generalizedCantorSet_lt_top α) := by
  unfold cantorDPP; rfl

/-- `cantorDPP α` is a probability measure on `PointConfig ℝ`. -/
theorem isProbabilityMeasure_cantorDPP (α : ℕ → ℝ) : IsProbabilityMeasure (cantorDPP α) := by
  rw [cantorDPP_def]
  exact isProbabilityMeasure_fourierIndicatorDPP _ _

/-- `cantorDPP α` is a determinantal point process on `ℝ` with respect to Lebesgue measure `volume`
and correlation kernel `cantorKernel α`. -/
theorem isDeterminantalPointProcess_cantorDPP (α : ℕ → ℝ) :
    IsDeterminantalPointProcess (cantorDPP α) volume (cantorKernel α) := by
  have hk : cantorKernel α = fourierIndicatorKernel (generalizedCantorSet α) :=
    funext fun x ↦ funext fun y ↦ cantorKernel_def α x y
  rw [cantorDPP_def, hk]
  exact isDeterminantalPointProcess_fourierIndicatorDPP (measurableSet_generalizedCantorSet α)
    (volume_generalizedCantorSet_lt_top α)

/-- Determinantal point process `P_{K_I}` on `PointConfig ℝ` with respect to Lebesgue measure
`volume` and correlation kernel `cantorComplementKernel α`, constructed via the
Macchi–Soshnikov–Shirai–Takahashi theorem (`main.tex:289`). -/
noncomputable def cantorComplementDPP (α : ℕ → ℝ) : Measure (PointConfig ℝ) :=
  fourierIndicatorDPP (measurableSet_cantorComplement α) (volume_cantorComplement_lt_top α)

/-- Unfolding equation for `cantorComplementDPP`. -/
theorem cantorComplementDPP_def (α : ℕ → ℝ) :
    cantorComplementDPP α =
      fourierIndicatorDPP (measurableSet_cantorComplement α)
        (volume_cantorComplement_lt_top α) := by
  unfold cantorComplementDPP; rfl

/-- `cantorComplementDPP α` is a probability measure on `PointConfig ℝ`. -/
theorem isProbabilityMeasure_cantorComplementDPP (α : ℕ → ℝ) :
    IsProbabilityMeasure (cantorComplementDPP α) := by
  rw [cantorComplementDPP_def]
  exact isProbabilityMeasure_fourierIndicatorDPP _ _

/-- `cantorComplementDPP α` is a determinantal point process on `ℝ` with respect to Lebesgue
measure `volume` and correlation kernel `cantorComplementKernel α`. -/
theorem isDeterminantalPointProcess_cantorComplementDPP (α : ℕ → ℝ) :
    IsDeterminantalPointProcess (cantorComplementDPP α) volume (cantorComplementKernel α) := by
  have hk : cantorComplementKernel α = fourierIndicatorKernel (cantorComplement α) :=
    funext fun x ↦ funext fun y ↦ cantorComplementKernel_def α x y
  rw [cantorComplementDPP_def, hk]
  exact isDeterminantalPointProcess_fourierIndicatorDPP (measurableSet_cantorComplement α)
    (volume_cantorComplement_lt_top α)

private lemma integrable_normSq_fourierIndicatorKernel_slice {A : Set ℝ} (hA : MeasurableSet A)
    (hA_fin : volume A < ∞) (x : ℝ) :
    Integrable (fun y : ℝ ↦ ‖fourierIndicatorKernel A x y‖ ^ 2) volume := by
  let g : ℝ → ℂ := fun u ↦ (Real.fourierChar (u * x) : ℂ) * A.indicator (fun _ : ℝ ↦ (1 : ℂ)) u
  have hχ : Integrable (A.indicator (fun _ : ℝ ↦ (1 : ℂ))) volume :=
    (integrableOn_const hA_fin.ne).integrable_indicator hA
  have hc : Continuous fun u : ℝ ↦ (Real.fourierChar (u * x) : ℂ) := by fun_prop
  have hg1 : Integrable g volume := by
    refine Integrable.mono' hχ.norm (hc.aestronglyMeasurable.mul hχ.aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, Circle.norm_coe, one_mul]
  have hg2 : MemLp g 2 volume := by
    have hm : AEStronglyMeasurable g volume :=
      hc.aestronglyMeasurable.mul hχ.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine Integrable.mono' hχ.norm (hm.norm.pow 2) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, sq_abs, norm_mul, Circle.norm_coe, one_mul, sq]
    by_cases hu : u ∈ A <;> simp [hu]
  have hf_lp : MemLp (𝓕 (hg2.toLp g) : Lp ℂ 2 volume) 2 volume := Lp.memLp _
  have h_sq_int : Integrable (fun y : ℝ ↦ ‖(𝓕 (hg2.toLp g) : Lp ℂ 2 volume) y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp hf_lp
  refine h_sq_int.congr ?_
  filter_upwards [hg1.coeFn_fourier_toLp hg2] with y hy
  have hfour : 𝓕 g y = fourierIndicatorKernel A y x := by
    simp only [g, fourierIndicatorKernel_def, Real.fourier_real_eq, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hy, hfour, (isHermitianKernel_fourierIndicatorKernel hA hA_fin).norm_symm x y]

private lemma isNumberRigid_of_fourierIndicatorKernel_decay {A : Set ℝ} (hA : MeasurableSet A)
    (hA_fin : volume A < ∞) {δ lam : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlam : 0 < lam)
    (hdecay : ∀ ξ : ℝ, ξ ≠ 0 →
      ‖𝓕 (A.indicator (fun _ : ℝ ↦ (1 : ℂ))) ξ‖ ^ 2 ≤
        lam * ((1 + (Real.log (1 + |ξ|)) ^ δ) / |ξ| ^ 2))
    {P : Measure (PointConfig ℝ)} [IsProbabilityMeasure P]
    (hDPP : IsDeterminantalPointProcess P volume (fourierIndicatorKernel A)) :
    IsNumberRigid P (fun ω : PointConfig ℝ ↦ ω.toMeasure) := by
  have hHerm := isHermitianKernel_fourierIndicatorKernel hA hA_fin
  have hRepr := isReproducingKernel_fourierIndicatorKernel hA hA_fin
  have hK_cont : Continuous (Function.uncurry (fourierIndicatorKernel A)) :=
    continuous_fourierIndicatorKernel hA hA_fin
  have hK_diag : ∀ B : Set ℝ, IsCompact B →
      IntegrableOn (fun x ↦ fourierIndicatorKernel A x x) B volume := by
    intro B hB
    have hdiag_cont : Continuous fun x : ℝ ↦ fourierIndicatorKernel A x x :=
      hK_cont.comp (continuous_id.prodMk continuous_id)
    exact hdiag_cont.continuousOn.integrableOn_compact hB
  refine ghosh_peres_number_rigid_real fun ε hε B hB ↦ ?_
  obtain ⟨R₀, hR₀⟩ := hB.isBounded.subset_closedBall (0 : ℝ)
  let r : ℝ := max R₀ 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB_sub : B ⊆ Set.Icc (-r) r := by
    intro x hx
    have hx_ball : |x| ≤ R₀ := by simpa [Real.dist_eq] using hR₀ hx
    exact abs_le.mp (hx_ball.trans (le_max_left _ _))
  let ε' : ℝ := min (ε / (lam + 1)) (1 / 2)
  have hε'0 : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨φ, hφ_meas, hφ_supp, ⟨C, hC⟩, hφ_one, hφ_int_w, hφ_energy⟩ :=
    exists_cutoff_weighted_double_integral_lt hε'0 hε'1 hδ0 hδ1 hr
  have hφ_L2 : MemLp (pointConfigLinearStat φ) 2 P := by
    obtain ⟨h1_int, _⟩ :=
      hDPP.integral_pointConfigLinearStat hφ_meas hφ_supp ⟨C, hC⟩ (hK_diag _ hφ_supp)
    have hφ2_meas : Measurable (fun x ↦ φ x ^ 2) := hφ_meas.pow_const 2
    have hφ2_supp : HasCompactSupport (fun x ↦ φ x ^ 2) := by
      refine hφ_supp.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun x hx ↦ ?_)
      rw [Function.mem_support] at hx ⊢
      exact fun h0 ↦ hx (by simp [h0])
    have hφ2_bdd : ∃ C', ∀ x, ‖φ x ^ 2‖ ≤ C' := ⟨C ^ 2, fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2⟩
    obtain ⟨h2_int, _⟩ :=
      hDPP.integral_pointConfigLinearStat hφ2_meas hφ2_supp hφ2_bdd (hK_diag _ hφ2_supp)
    rw [memLp_two_iff_integrable_sq h1_int.aestronglyMeasurable]
    have hsq_dom : Integrable (fun ω : PointConfig ℝ ↦
        pointConfigLinearStat (fun x ↦ φ x ^ 2) ω +
          MeasureTheory.factorialIntegral 2 ω.toMeasure (fun z : Fin 2 → ℝ ↦ φ (z 0) * φ (z 1)))
        P := by
      let ψ₂ : (Fin 2 → ℝ) → ℂ := fun z ↦ ((φ (z 0) * φ (z 1) : ℝ) : ℂ)
      have hψ₂_meas : Measurable ψ₂ := Complex.measurable_ofReal.comp
        ((hφ_meas.comp (measurable_pi_apply 0)).mul (hφ_meas.comp (measurable_pi_apply 1)))
      have hψ₂_supp : HasCompactSupport ψ₂ := by
        let e : ℝ × ℝ → (Fin 2 → ℝ) := fun p ↦ ![p.1, p.2]
        have he_cont : Continuous e :=
          continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
        have hsub : tsupport ψ₂ ⊆ e '' (tsupport φ ×ˢ tsupport φ) := by
          refine closure_minimal ?_ ((hφ_supp.prod hφ_supp).image he_cont).isClosed
          rintro z hz
          rw [Function.mem_support] at hz
          have hz0 : z 0 ∈ Function.support φ := fun h0 ↦ hz (by simp [ψ₂, h0])
          have hz1 : z 1 ∈ Function.support φ := fun h1 ↦ hz (by simp [ψ₂, h1])
          refine ⟨(z 0, z 1), ⟨subset_tsupport φ hz0, subset_tsupport φ hz1⟩, ?_⟩
          ext i; fin_cases i <;> rfl
        exact ((hφ_supp.prod hφ_supp).image he_cont).of_isClosed_subset (isClosed_tsupport _) hsub
      have hC0 : 0 ≤ C := (norm_nonneg (φ 0)).trans (hC 0)
      have hψ₂_bdd : ∃ C', ∀ z, ‖ψ₂ z‖ ≤ C' := ⟨C ^ 2, fun z ↦ by
        simp only [ψ₂, Complex.norm_real, Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (by simpa using hC (z 0)) (by simpa using hC (z 1)) (abs_nonneg _) hC0⟩
      obtain ⟨hF2_c, _⟩ := hDPP 2 (by decide) ψ₂ hψ₂_meas hψ₂_supp hψ₂_bdd
      have hF2_eq (ω : PointConfig ℝ) :
          complexFactorialIntegral 2 ω.toMeasure ψ₂ =
            (MeasureTheory.factorialIntegral 2 ω.toMeasure
              (fun z : Fin 2 → ℝ ↦ φ (z 0) * φ (z 1)) : ℂ) :=
        complexFactorialIntegral_ofReal 2 ω.toMeasure (fun z ↦ φ (z 0) * φ (z 1))
      simp_rw [hF2_eq] at hF2_c
      exact h2_int.add (by simpa using Complex.reCLM.integrable_comp hF2_c)
    refine hsq_dom.congr (Eventually.of_forall fun ω ↦ ?_)
    classical
    let S := tsupport φ
    have hS_fin : (ω.pts ∩ S).Finite := ω.finite_inter hφ_supp.isBounded
    let t : Finset ℝ := hS_fin.toFinset
    have ht_mem (x : ℝ) : x ∈ t ↔ x ∈ ω.pts ∩ S := hS_fin.mem_toFinset
    have hrest : ω.toMeasure.restrict S = ∑ x ∈ t, Measure.dirac x := by
      ext U hU
      have hsum_dirac : (∑ x ∈ t, Measure.dirac x) U = ∑ x ∈ t, Measure.dirac x U := by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [Measure.restrict_apply hU, ω.toMeasure_apply (hU.inter hφ_supp.measurableSet), hsum_dirac]
      simp_rw [Measure.dirac_apply' _ hU]
      have hset : ω.pts ∩ (U ∩ S) = (t.filter (· ∈ U) : Set ℝ) := by
        ext x
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, ht_mem, mem_inter_iff]
        tauto
      rw [hset, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ U <;> simp [hx]
    have h1 : pointConfigLinearStat φ ω = ∑ x ∈ t, φ x := by
      have hind : S.indicator φ = φ := indicator_eq_self.mpr fun x hx ↦ subset_tsupport φ hx
      rw [pointConfigLinearStat_def, ← hind, integral_indicator hφ_supp.measurableSet,
        hrest, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [integral_dirac φ x, indicator_of_mem ((ht_mem x).mp hx).2]
    have h2 : pointConfigLinearStat (fun x ↦ φ x ^ 2) ω = ∑ x ∈ t, φ x ^ 2 := by
      have hind : S.indicator (fun x ↦ φ x ^ 2) = fun x ↦ φ x ^ 2 :=
        indicator_eq_self.mpr fun x hx ↦ by
          have hx0 : φ x ≠ 0 := by simpa [Function.mem_support] using hx
          exact subset_tsupport φ (Function.mem_support.mpr hx0)
      rw [pointConfigLinearStat_def, ← hind, integral_indicator hφ_supp.measurableSet,
        hrest, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [integral_dirac (fun y ↦ φ y ^ 2) x, indicator_of_mem ((ht_mem x).mp hx).2]
    have hfact :
        MeasureTheory.factorialIntegral 2 ω.toMeasure (fun z : Fin 2 → ℝ ↦ φ (z 0) * φ (z 1)) =
          ∑ e : Fin 2 ↪ t, φ (e 0).1 * φ (e 1).1 := by
      have hrest_fact :
          MeasureTheory.factorialIntegral 2 ω.toMeasure (fun z : Fin 2 → ℝ ↦ φ (z 0) * φ (z 1)) =
            MeasureTheory.factorialIntegral 2 (ω.toMeasure.restrict S)
              (fun z : Fin 2 → ℝ ↦ φ (z 0) * φ (z 1)) := by
        simp only [MeasureTheory.factorialIntegral_def, MeasureTheory.factorialLIntegral_two]
        congr 2 <;>
        · rw [← lintegral_indicator hφ_supp.measurableSet]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ S
          · rw [indicator_of_mem hx, Measure.restrict_restrict (measurableSet_singleton x).compl,
              Set.inter_comm {x}ᶜ S,
              ← setLIntegral_indicator hφ_supp.measurableSet]
            refine setLIntegral_congr_fun (measurableSet_singleton x).compl fun y _ ↦ ?_
            by_cases hy : y ∈ S <;> simp [S, hy, image_eq_zero_of_notMem_tsupport]
          · rw [indicator_of_notMem hx]
            exact setLIntegral_eq_zero (measurableSet_singleton x).compl fun y _ ↦ by
              simp [S, hx, image_eq_zero_of_notMem_tsupport]
      rw [hrest_fact, hrest]
      exact MeasureTheory.factorialIntegral_finsetSum_dirac 2 (fun _ _ _ _ h ↦ h)
        (fun z ↦ φ (z 0) * φ (z 1))
    dsimp only
    rw [h1, h2, hfact, sq, Finset.sum_mul_sum]
    have hsplit_sum : (∑ x ∈ t, ∑ y ∈ t, φ x * φ y) =
        (∑ x ∈ t, φ x ^ 2) + ∑ p ∈ t.offDiag, φ p.1 * φ p.2 := by
      rw [← Finset.sum_product']
      have hpart : t ×ˢ t = (t.image fun x ↦ (x, x)) ∪ t.offDiag := by
        ext ⟨x, y⟩
        simp only [Finset.mem_product, Finset.mem_union, Finset.mem_image,
          Finset.mem_offDiag, Prod.mk.injEq]
        grind
      have hdisj : Disjoint (t.image fun x ↦ (x, x)) t.offDiag := by
        rw [Finset.disjoint_left]; simp
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h ↦ (Prod.mk.inj h).1)]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ (sq (φ x)).symm
    rw [hsplit_sum]
    congr 1
    refine Finset.sum_bij
      (fun (e : Fin 2 ↪ t) _ ↦ ((e 0).1, (e 1).1))
      (fun e _ ↦ Finset.mem_offDiag.mpr ⟨(e 0).2, (e 1).2, fun h ↦ by
        have h01 : (0 : Fin 2) = 1 := e.injective (Subtype.ext h)
        exact absurd h01 (by decide)⟩)
      (fun e₁ _ e₂ _ heq ↦ by
        apply Function.Embedding.ext; intro i
        fin_cases i
        · exact Subtype.ext (congrArg Prod.fst heq)
        · exact Subtype.ext (congrArg Prod.snd heq))
      (fun p hp ↦ by
        rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, _⟩
        let e : Fin 2 ↪ t := ⟨![⟨p.1, hp1⟩, ⟨p.2, hp2⟩], fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp_all⟩
        exact ⟨e, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hvar_eq := hDPP.variance_pointConfigLinearStat hHerm hRepr hK_cont.measurable
    hK_diag (integrable_normSq_fourierIndicatorKernel_slice hA hA_fin)
    hφ_meas hφ_supp ⟨C, hC⟩
  have hdiag_null : (volume.prod volume) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [Measure.prod_apply hdiag_meas]
    have hsec (x : ℝ) : volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      have heq : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
        ext y; simp [eq_comm]
      rw [heq, measure_singleton]
    simp_rw [hsec, lintegral_zero]
  have hdom_int :
      Integrable (fun p : ℝ × ℝ ↦ lam * weightedCutoffIntegrand δ φ p) (volume.prod volume) :=
    hφ_int_w.const_mul lam
  have hpw_le :
      (fun p : ℝ × ℝ ↦ (φ p.1 - φ p.2) ^ 2 * ‖fourierIndicatorKernel A p.1 p.2‖ ^ 2)
        ≤ᵐ[volume.prod volume]
      fun p : ℝ × ℝ ↦ lam * weightedCutoffIntegrand δ φ p := by
    filter_upwards [compl_mem_ae_iff.mpr hdiag_null] with p hp
    have hne : p.1 ≠ p.2 := hp
    have hsub_ne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr hne
    have hdec : ‖fourierIndicatorKernel A p.1 p.2‖ ^ 2 ≤
        lam * ((1 + (Real.log (1 + |p.1 - p.2|)) ^ δ) / |p.1 - p.2| ^ 2) := by
      rw [fourierIndicatorKernel_def]
      exact hdecay (p.1 - p.2) hsub_ne
    rw [weightedCutoffIntegrand_def]
    calc
      (φ p.1 - φ p.2) ^ 2 * ‖fourierIndicatorKernel A p.1 p.2‖ ^ 2
        ≤ (φ p.1 - φ p.2) ^ 2 *
            (lam * ((1 + (Real.log (1 + |p.1 - p.2|)) ^ δ) / |p.1 - p.2| ^ 2)) :=
          mul_le_mul_of_nonneg_left hdec (sq_nonneg _)
      _ = lam * (((φ p.1 - φ p.2) / (p.1 - p.2)) ^ 2 *
            (1 + (Real.log (1 + |p.1 - p.2|)) ^ δ)) := by
          rw [sq_abs]
          field_simp [hsub_ne]
  have hint_prod :
      Integrable (fun p : ℝ × ℝ ↦ (φ p.1 - φ p.2) ^ 2 * ‖fourierIndicatorKernel A p.1 p.2‖ ^ 2)
        (volume.prod volume) := by
    refine hdom_int.mono' ?_ ?_
    · exact (((hφ_meas.comp measurable_fst).sub (hφ_meas.comp measurable_snd)).pow_const 2 |>.mul
        (hK_cont.measurable.norm.pow_const 2)).aestronglyMeasurable
    · filter_upwards [hpw_le] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hp
  have hint_le :
      (∫ p : ℝ × ℝ, (φ p.1 - φ p.2) ^ 2 * ‖fourierIndicatorKernel A p.1 p.2‖ ^ 2
          ∂(volume.prod volume)) ≤
        lam * weightedCutoffEnergy δ φ := by
    rw [weightedCutoffEnergy_def, ← integral_const_mul]
    exact integral_mono_ae hint_prod hdom_int hpw_le
  have hvar_lt : variance (pointConfigLinearStat φ) P < ε := by
    calc
      variance (pointConfigLinearStat φ) P
        = (1 / 2 : ℝ) * ∫ p : ℝ × ℝ,
            (φ p.1 - φ p.2) ^ 2 * ‖fourierIndicatorKernel A p.1 p.2‖ ^ 2 ∂(volume.prod volume) :=
          hvar_eq
      _ ≤ (1 / 2 : ℝ) * (lam * weightedCutoffEnergy δ φ) := by gcongr
      _ ≤ lam * weightedCutoffEnergy δ φ := by
          have hw_nn : 0 ≤ weightedCutoffEnergy δ φ := by
            rw [weightedCutoffEnergy_def]
            refine integral_nonneg fun p ↦ ?_
            rw [weightedCutoffIntegrand_def]
            refine mul_nonneg (sq_nonneg _) ?_
            have hlog0 : 0 ≤ Real.log (1 + |p.1 - p.2|) :=
              Real.log_nonneg (by linarith [abs_nonneg (p.1 - p.2)])
            linarith [Real.rpow_nonneg hlog0 δ]
          nlinarith
      _ ≤ lam * ε' := mul_le_mul_of_nonneg_left hφ_energy.le hlam.le
      _ ≤ lam * (ε / (lam + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hlam.le
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  exact ⟨φ, hφ_meas, hφ_supp, ⟨C, hC⟩, fun x hx ↦ hφ_one x (hB_sub hx), hφ_L2, hvar_lt⟩

/-- **Theorem 1.1** (`main.tex:293–299`, Cantor kernel): if
`α : ℕ → ℝ` satisfies `α n ∈ (0, 1)` for all `n` and
`∑' n, (cantorGapLength α n) ^ (1 / 4 ^ ((n + 1) / δ)) < ∞` for some `0 < δ < 1`, then every
determinantal point process `P` on `ℝ` with respect to Lebesgue measure and correlation kernel
`cantorKernel α` is number rigid. -/
theorem cantor_dpp_isNumberRigid {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsum : Summable (fun n : ℕ ↦
      (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ))))
    {P : Measure (PointConfig ℝ)} [IsProbabilityMeasure P]
    (hDPP : IsDeterminantalPointProcess P volume (cantorKernel α)) :
    IsNumberRigid P (fun ω : PointConfig ℝ ↦ ω.toMeasure) := by
  obtain ⟨lam, hlam, hdec⟩ := fourier_decay_generalizedCantorSet hα hδ0 hδ1 hsum
  have hDPP' : IsDeterminantalPointProcess P volume
      (fourierIndicatorKernel (generalizedCantorSet α)) := by
    have hk : cantorKernel α = fourierIndicatorKernel (generalizedCantorSet α) :=
      funext fun x ↦ funext fun y ↦ cantorKernel_def α x y
    rwa [← hk]
  exact isNumberRigid_of_fourierIndicatorKernel_decay (measurableSet_generalizedCantorSet α)
    (volume_generalizedCantorSet_lt_top α) hδ0 hδ1 hlam (fun ξ hξ ↦ (hdec ξ hξ).1) hDPP'

/-- **Theorem 1.1** (`main.tex:293–299`, constructed Cantor DPP): under
the summability condition of `cantor_dpp_isNumberRigid`, the Macchi–Soshnikov–Shirai–Takahashi
determinantal point process `cantorDPP α` with correlation kernel `cantorKernel α` is number
rigid. -/
theorem cantorDPP_isNumberRigid {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsum : Summable (fun n : ℕ ↦
      (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ)))) :
    IsNumberRigid (cantorDPP α) (fun ω : PointConfig ℝ ↦ ω.toMeasure) := by
  have : IsProbabilityMeasure (cantorDPP α) := isProbabilityMeasure_cantorDPP α
  exact cantor_dpp_isNumberRigid hα hδ0 hδ1 hsum (isDeterminantalPointProcess_cantorDPP α)

/-- **Theorem 1.1** (`main.tex:293–299`, complementary kernel): under the
same summability condition as `cantor_dpp_isNumberRigid`, every determinantal point process `P` on
`ℝ` with respect to Lebesgue measure and complementary kernel `cantorComplementKernel α` is number
rigid. -/
theorem cantorComplement_dpp_isNumberRigid {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsum : Summable (fun n : ℕ ↦
      (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ))))
    {P : Measure (PointConfig ℝ)} [IsProbabilityMeasure P]
    (hDPP : IsDeterminantalPointProcess P volume (cantorComplementKernel α)) :
    IsNumberRigid P (fun ω : PointConfig ℝ ↦ ω.toMeasure) := by
  obtain ⟨lam, hlam, hdec⟩ := fourier_decay_generalizedCantorSet hα hδ0 hδ1 hsum
  have hDPP' : IsDeterminantalPointProcess P volume
      (fourierIndicatorKernel (cantorComplement α)) := by
    have hk : cantorComplementKernel α = fourierIndicatorKernel (cantorComplement α) :=
      funext fun x ↦ funext fun y ↦ cantorComplementKernel_def α x y
    rwa [← hk]
  exact isNumberRigid_of_fourierIndicatorKernel_decay (measurableSet_cantorComplement α)
    (volume_cantorComplement_lt_top α) hδ0 hδ1 hlam (fun ξ hξ ↦ (hdec ξ hξ).2) hDPP'

/-- **Theorem 1.1** (`main.tex:293–299`, constructed complementary DPP):
under the summability condition of `cantorComplement_dpp_isNumberRigid`, the
Macchi–Soshnikov–Shirai–Takahashi determinantal point process `cantorComplementDPP α` with
correlation kernel `cantorComplementKernel α` is number rigid. -/
theorem cantorComplementDPP_isNumberRigid {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsum : Summable (fun n : ℕ ↦
      (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ)))) :
    IsNumberRigid (cantorComplementDPP α) (fun ω : PointConfig ℝ ↦ ω.toMeasure) := by
  have : IsProbabilityMeasure (cantorComplementDPP α) := isProbabilityMeasure_cantorComplementDPP α
  exact cantorComplement_dpp_isNumberRigid hα hδ0 hδ1 hsum
    (isDeterminantalPointProcess_cantorComplementDPP α)

/-- Combined statement of **Theorem 1.1** (`main.tex:293–299`): whenever
`∑' n, (cantorGapLength α n) ^ (1 / 4 ^ ((n + 1) / δ)) < ∞` for some `0 < δ < 1`, the
determinantal point processes `cantorDPP α` and `cantorComplementDPP α` (with correlation kernels
`cantorKernel α` and `cantorComplementKernel α` with respect to `volume`) exist and are number
rigid, and more generally any determinantal point process with either correlation kernel is
number rigid. -/
theorem cantor_and_complement_dpp_isNumberRigid {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Ioo 0 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsum : Summable (fun n : ℕ ↦
      (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ)))) :
    IsProbabilityMeasure (cantorDPP α) ∧
    IsProbabilityMeasure (cantorComplementDPP α) ∧
    IsDeterminantalPointProcess (cantorDPP α) volume (cantorKernel α) ∧
    IsDeterminantalPointProcess (cantorComplementDPP α) volume (cantorComplementKernel α) ∧
    IsNumberRigid (cantorDPP α) (fun ω : PointConfig ℝ ↦ ω.toMeasure) ∧
    IsNumberRigid (cantorComplementDPP α) (fun ω : PointConfig ℝ ↦ ω.toMeasure) ∧
    (∀ (P : Measure (PointConfig ℝ)) [IsProbabilityMeasure P],
      IsDeterminantalPointProcess P volume (cantorKernel α) →
        IsNumberRigid P (fun ω : PointConfig ℝ ↦ ω.toMeasure)) ∧
    (∀ (P : Measure (PointConfig ℝ)) [IsProbabilityMeasure P],
      IsDeterminantalPointProcess P volume (cantorComplementKernel α) →
        IsNumberRigid P (fun ω : PointConfig ℝ ↦ ω.toMeasure)) :=
  ⟨isProbabilityMeasure_cantorDPP α,
    isProbabilityMeasure_cantorComplementDPP α,
    isDeterminantalPointProcess_cantorDPP α,
    isDeterminantalPointProcess_cantorComplementDPP α,
    cantorDPP_isNumberRigid hα hδ0 hδ1 hsum,
    cantorComplementDPP_isNumberRigid hα hδ0 hδ1 hsum,
    fun _ _ hDPP ↦ cantor_dpp_isNumberRigid hα hδ0 hδ1 hsum hDPP,
    fun _ _ hDPP ↦ cantorComplement_dpp_isNumberRigid hα hδ0 hδ1 hsum hDPP⟩

/-- **Theorem 1.2** (`main.tex:303–305`): for any prescribed Lebesgue
measure `θ ∈ [0, 1)`, there exists a generalized Cantor set ratio sequence `α : ℕ → ℝ`
(`α n ∈ (0, 1)`) such that `volume.real (generalizedCantorSet α) = θ` and both `cantorDPP α` and
`cantorComplementDPP α` (as well as every determinantal point process with correlation kernel
`cantorKernel α` or `cantorComplementKernel α`) exist and are number rigid. -/
theorem exists_generalizedCantorSet_volume_eq_and_numberRigid {θ : ℝ} (hθ : θ ∈ Set.Ico 0 1) :
    ∃ α : ℕ → ℝ,
      (∀ n, α n ∈ Set.Ioo 0 1) ∧
      volume.real (generalizedCantorSet α) = θ ∧
      IsProbabilityMeasure (cantorDPP α) ∧
      IsProbabilityMeasure (cantorComplementDPP α) ∧
      IsDeterminantalPointProcess (cantorDPP α) volume (cantorKernel α) ∧
      IsDeterminantalPointProcess (cantorComplementDPP α) volume (cantorComplementKernel α) ∧
      IsNumberRigid (cantorDPP α) (fun ω : PointConfig ℝ ↦ ω.toMeasure) ∧
      IsNumberRigid (cantorComplementDPP α) (fun ω : PointConfig ℝ ↦ ω.toMeasure) ∧
      (∀ (P : Measure (PointConfig ℝ)) [IsProbabilityMeasure P],
        IsDeterminantalPointProcess P volume (cantorKernel α) →
          IsNumberRigid P (fun ω : PointConfig ℝ ↦ ω.toMeasure)) ∧
      (∀ (P : Measure (PointConfig ℝ)) [IsProbabilityMeasure P],
        IsDeterminantalPointProcess P volume (cantorComplementKernel α) →
          IsNumberRigid P (fun ω : PointConfig ℝ ↦ ω.toMeasure)) := by
  let δ : ℝ := 1 / 2
  have hδ0 : 0 < δ := by norm_num
  have hδ1 : δ < 1 := by norm_num
  let u : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have hu_pos : ∀ n, 0 < u n := fun n ↦ by positivity
  have hu_sum : Summable u :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  let expn : ℕ → ℝ := fun n ↦ (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ)
  have hexpn_ge : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ expn n := by
    intro n
    have hdiv : ((n + 1 : ℕ) : ℝ) / δ = 2 * ((n + 1 : ℕ) : ℝ) := by
      dsimp only [δ]; field_simp
    have hpow : expn n = (16 : ℝ) ^ (n + 1) := by
      dsimp only [expn]
      rw [hdiv, ← Real.rpow_natCast]
      have h16 : (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h16, ← Real.rpow_mul (by norm_num)]
    rw [hpow]
    have hnat : n + 1 ≤ 16 ^ (n + 1) := by
      calc
        n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ 16 ^ (n + 1) := Nat.pow_le_pow_left (by norm_num) _
    exact_mod_cast hnat
  have hexpn_pos : ∀ n : ℕ, 0 < expn n := fun n ↦ Real.rpow_pos_of_pos (by norm_num) _
  let term : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n * (u n) ^ (expn n)
  have hterm_pos : ∀ n, 0 < term n :=
    fun n ↦ mul_pos (by positivity) (Real.rpow_pos_of_pos (hu_pos n) _)
  have hterm_le_u : ∀ n, term n ≤ u n := by
    intro n
    have hu_le1 : u n ≤ 1 := by
      dsimp only [u]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : (u n) ^ (expn n) ≤ (u n) ^ (n + 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (hu_pos n) hu_le1 (hexpn_ge n)
    have h2u_le1 : (2 : ℝ) * u n ≤ 1 := by
      dsimp only [u]
      rw [pow_succ', ← mul_assoc]
      norm_num
      exact pow_le_one₀ (by norm_num) (by norm_num)
    calc
      term n = (2 : ℝ) ^ n * (u n) ^ (expn n) := rfl
      _ ≤ (2 : ℝ) ^ n * (u n) ^ (n + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 : ℝ) * u n) ^ n * u n := by rw [pow_succ, mul_pow]; ring
      _ ≤ 1 ^ n * u n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2u_le1 n) (hu_pos n).le
      _ = u n := by simp
  have hterm_sum : Summable term :=
    Summable.of_nonneg_of_le (fun n ↦ (hterm_pos n).le) hterm_le_u hu_sum
  let S : ℝ := ∑' n, term n
  have hS_pos : 0 < S := hterm_sum.tsum_pos (fun n ↦ (hterm_pos n).le) 0 (hterm_pos 0)
  let Θ : ℝ := (1 - θ) / S
  have hΘ_pos : 0 < Θ := div_pos (sub_pos.mpr hθ.2) hS_pos
  let l : ℕ → ℝ := fun n ↦ Θ * (u n) ^ (expn n)
  have hl_pos : ∀ n, 0 < l n := fun n ↦ mul_pos hΘ_pos (by positivity)
  have h2l_sum : Summable (fun n ↦ (2 : ℝ) ^ n * l n) := by
    have heq : (fun n ↦ (2 : ℝ) ^ n * l n) = fun n ↦ Θ * term n := by
      ext n; dsimp only [l, term]; ring
    rw [heq]; exact hterm_sum.mul_left Θ
  have h2l_tsum : ∑' n, (2 : ℝ) ^ n * l n = 1 - θ := by
    have heq : (fun n ↦ (2 : ℝ) ^ n * l n) = fun n ↦ Θ * term n := by
      ext n; dsimp only [l, term]; ring
    rw [heq, tsum_mul_left]
    dsimp only [Θ, S]
    exact div_mul_cancel₀ _ hS_pos.ne'
  have hpartial_lt : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * l j < 1 - θ := by
    intro n
    rw [← h2l_tsum]
    have hsub : ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * l j <
        (∑ j ∈ Finset.range n, (2 : ℝ) ^ j * l j) + (2 : ℝ) ^ n * l n := by
      linarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) (hl_pos n)]
    refine hsub.trans_le ?_
    rw [← Finset.sum_range_succ]
    exact h2l_sum.sum_le_tsum (Finset.range (n + 1)) (fun k _ ↦ by positivity)
  let α : ℕ → ℝ := fun n ↦
    ((2 : ℝ) ^ n * l n) / (1 - ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * l j)
  have hα_mem : ∀ n, α n ∈ Set.Ioo 0 1 := by
    intro n
    have hp_lt := hpartial_lt n
    have hp_succ := hpartial_lt (n + 1)
    rw [Finset.sum_range_succ] at hp_succ
    have hden_pos : 0 < 1 - ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * l j := by linarith [hθ.1]
    have hnum_pos : 0 < (2 : ℝ) ^ n * l n := mul_pos (by positivity) (hl_pos n)
    refine ⟨div_pos hnum_pos hden_pos, ?_⟩
    rw [div_lt_one hden_pos]
    linarith [hθ.1]
  have hgap_eq : ∀ n : ℕ, cantorGapLength α n = l n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hrat := ratio_eq_cantorGapLength_div hα_mem n
      have hsum_eq : ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * cantorGapLength α j =
          ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * l j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]
      have hden_pos : 0 < 1 - ∑ j ∈ Finset.range n, (2 : ℝ) ^ j * l j := by
        linarith [hpartial_lt n, hθ.1]
      dsimp only [α] at hrat
      rw [hsum_eq] at hrat
      have hmul_eq : (2 : ℝ) ^ n * cantorGapLength α n = (2 : ℝ) ^ n * l n :=
        (div_left_inj₀ hden_pos.ne').mp hrat.symm
      exact mul_left_cancel₀ (by positivity) hmul_eq
  have hmeas_C : volume.real (generalizedCantorSet α) = θ := by
    rw [volume_real_generalizedCantorSet_eq_one_sub_tsum hα_mem]
    simp_rw [hgap_eq]
    rw [h2l_tsum]
    ring
  have hdecay_sum :
      Summable (fun n : ℕ ↦
        (cantorGapLength α n) ^ ((1 : ℝ) / (4 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / δ))) := by
    have hdom : Summable (fun n : ℕ ↦ (1 + Θ) * u n) := hu_sum.mul_left (1 + Θ)
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hdom
    · rw [hgap_eq]
      exact Real.rpow_nonneg (hl_pos n).le _
    · rw [hgap_eq]
      dsimp only [l, expn]
      rw [Real.mul_rpow hΘ_pos.le (by positivity), ← Real.rpow_mul (hu_pos n).le,
        mul_one_div_cancel (hexpn_pos n).ne', Real.rpow_one]
      have hΘ_pow : Θ ^ (1 / expn n) ≤ 1 + Θ := by
        by_cases hΘ1 : Θ ≤ 1
        · exact (Real.rpow_le_one hΘ_pos.le hΘ1 (by positivity)).trans (by linarith)
        · push Not at hΘ1
          have hexp_le : 1 / expn n ≤ 1 := by
            rw [div_le_one (hexpn_pos n)]
            have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
            exact h1.trans (hexpn_ge n)
          exact (Real.rpow_le_rpow_of_exponent_le hΘ1.le hexp_le).trans (by
            rw [Real.rpow_one]; linarith)
      exact mul_le_mul_of_nonneg_right hΘ_pow (hu_pos n).le
  exact ⟨α, hα_mem, hmeas_C,
    isProbabilityMeasure_cantorDPP α,
    isProbabilityMeasure_cantorComplementDPP α,
    isDeterminantalPointProcess_cantorDPP α,
    isDeterminantalPointProcess_cantorComplementDPP α,
    cantorDPP_isNumberRigid hα_mem hδ0 hδ1 hdecay_sum,
    cantorComplementDPP_isNumberRigid hα_mem hδ0 hδ1 hdecay_sum,
    fun P _ hDPP ↦ cantor_dpp_isNumberRigid hα_mem hδ0 hδ1 hdecay_sum hDPP,
    fun P _ hDPP ↦ cantorComplement_dpp_isNumberRigid hα_mem hδ0 hδ1 hdecay_sum hDPP⟩

end CantorDPPNumberRigidity

end Papers.arxiv_2407_14168
