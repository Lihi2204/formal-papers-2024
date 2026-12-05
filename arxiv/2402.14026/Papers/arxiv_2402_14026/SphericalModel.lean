module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Probability Tools for
   Sequential Random Projection", arXiv:2402.14026, https://arxiv.org/abs/2402.14026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14026.Defs
public import Papers.arxiv_2402_14026.MainTheorem
public import Papers.arxiv_2402_14026.SphereAndMixtures

import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Stylized Spherical Sequential Process & Joint Non-Vacuity

This module formalizes the sequential dependence graph, the stylized spherical sequential
decision process, and a constructive high-dimensional joint non-vacuity witness for
`arXiv:2402.14026` (*Probability Tools for Sequential Random Projection*, Yingru Li).

## Main declarations

- `Papers.arxiv_2402_14026.spherical_sequential_process_satisfies_hypotheses`: verification that
  mutually independent uniform spherical vectors `(z_t)_{t ≥ 0}` interleaved with measurable
  adaptive decision rules `x_{t+1} = f_{t+1}(x_0, z_0, ..., x_t, z_t)` generate a filtration
  `ℱ_t = σ(z_0, x_1, z_1, ..., x_t, z_t, x_{t+1})` satisfying all measurability, unit-norm, and
  conditional `√(1 / M)`-sub-Gaussianity hypotheses of `sequential_random_projection`.
- `Papers.arxiv_2402_14026.spherical_sequential_random_projection`: specialization of
  `sequential_random_projection` to the stylized spherical sequential process.
- `Papers.arxiv_2402_14026.exists_nontrivial_sequential_random_projection_instance`: constructive
  joint non-vacuity witness on `ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 1000)) 1` with
  non-constant adaptive decisions `x_{t+1} = sin ⟪z_0, z_t⟫`.

## Source correspondence

Corresponds to `arXiv:2402.14026`:
- `sections/intro.tex:6-51`:
  `spherical_sequential_process_satisfies_hypotheses`.
- `sections/tools.tex:95-105`:
  `spherical_sequential_process_satisfies_hypotheses`, `spherical_sequential_random_projection`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2402_14026

section SphericalSequentialModel

@[instance_reducible]
private def projHistoryMeasurableSpace {Ω E : Type*} [MeasurableSpace E]
    (z : ℕ → Ω → E) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ s ∈ Finset.range (t + 1), MeasurableSpace.comap (z s) ‹MeasurableSpace E›

private lemma measurable_projHistory_of_le {Ω E : Type*} [MeasurableSpace E]
    (z : ℕ → Ω → E) {s t : ℕ} (hst : s ≤ t) :
    Measurable[projHistoryMeasurableSpace z t] (z s) := by
  refine Measurable.mono (comap_measurable (z s)) ?_ le_rfl
  refine le_iSup₂_of_le s ?_ le_rfl
  simp only [Finset.mem_range]; omega

private lemma projHistory_mono {Ω E : Type*} [MeasurableSpace E]
    (z : ℕ → Ω → E) {s t : ℕ} (hst : s ≤ t) :
    projHistoryMeasurableSpace z s ≤ projHistoryMeasurableSpace z t := by
  refine iSup₂_le fun r hr ↦ ?_
  have hr' : r ∈ Finset.range (t + 1) := by
    simp only [Finset.mem_range] at hr ⊢; omega
  exact le_iSup₂_of_le r hr' le_rfl

private lemma measurable_decision_wrt_projHistory {Ω E : Type*} [MeasurableSpace E]
    {z : ℕ → Ω → E} {x : ℕ → Ω → ℝ} {x₀ : ℝ}
    (hx0 : ∀ ω, x 0 ω = x₀)
    {f : (s : ℕ) → (Fin s → ℝ × E) → ℝ}
    (hf : ∀ s, Measurable (f s))
    (hrec : ∀ k ω, x (k + 1) ω = f (k + 1) (fun i : Fin (k + 1) ↦ (x i.1 ω, z i.1 ω))) :
    ∀ s, Measurable[projHistoryMeasurableSpace z s] (x s) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [show x 0 = fun _ ↦ x₀ from funext hx0]
      exact measurable_const
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
      rw [show x (k + 1) = fun ω ↦ f (k + 1) (fun i : Fin (k + 1) ↦ (x i.1 ω, z i.1 ω)) from
        funext (hrec k)]
      refine (hf (k + 1)).comp
        ((@measurable_pi_iff _ _ _ (projHistoryMeasurableSpace z (k + 1)) _).mpr fun i ↦ ?_)
      have hik : i.1 ≤ k + 1 := Nat.le_of_lt i.2
      exact ((ih i.1 i.2).mono (projHistory_mono z hik) le_rfl).prodMk
        (measurable_projHistory_of_le z hik)

private lemma seqDecisionFiltration_le_projHistory {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    {z : ℕ → Ω → E} {x : ℕ → Ω → ℝ} (hz : ∀ s, Measurable (z s)) (hx : ∀ s, Measurable (x s))
    {x₀ : ℝ} (hx0 : ∀ ω, x 0 ω = x₀)
    {f : (s : ℕ) → (Fin s → ℝ × E) → ℝ}
    (hf : ∀ s, Measurable (f s))
    (hrec : ∀ k ω, x (k + 1) ω = f (k + 1) (fun i : Fin (k + 1) ↦ (x i.1 ω, z i.1 ω)))
    (t : ℕ) :
    seqDecisionFiltration z x hz hx t ≤ projHistoryMeasurableSpace z t := by
  refine sup_le le_rfl (iSup₂_le fun s hs ↦ ?_)
  have hst : s ≤ t + 1 := (Finset.mem_Icc.mp hs).2
  rcases Nat.lt_or_eq_of_le hst with hlt | rfl
  · exact ((measurable_decision_wrt_projHistory hx0 hf hrec s).mono
      (projHistory_mono z (Nat.lt_succ_iff.mp hlt)) le_rfl).comap_le
  · have hxt1 : Measurable[projHistoryMeasurableSpace z t] (x (t + 1)) := by
      rw [show x (t + 1) = fun ω ↦ f (t + 1) (fun i : Fin (t + 1) ↦ (x i.1 ω, z i.1 ω)) from
        funext (hrec t)]
      refine (hf (t + 1)).comp
        ((@measurable_pi_iff _ _ _ (projHistoryMeasurableSpace z t) _).mpr fun i ↦ ?_)
      have hit : i.1 ≤ t := Nat.lt_succ_iff.mp i.2
      exact ((measurable_decision_wrt_projHistory hx0 hf hrec i.1).mono
        (projHistory_mono z hit) le_rfl).prodMk (measurable_projHistory_of_le z hit)
    exact hxt1.comap_le

/-- **Stylized spherical sequential process verification (`\label{asmp:process-1}`,
`sections/tools.tex:95-105`)**:
given mutually independent uniform spherical vectors `(z_t)_{t ≥ 0}` on `𝕊^{M - 1}` (`M ≥ 1`) and
measurable adaptive decision rules `x_{t+1} = f_{t+1}(x_0, z_0, ..., x_t, z_t)`, the generated
filtration `ℱ_t = σ(z_0, x_1, z_1, ..., x_t, z_t, x_{t+1})` makes `(z_t)_{t ≥ 1}` an adapted,
almost-sure unit-norm, conditionally `√(1 / M)`-sub-Gaussian process, `(x_t)_{t ≥ 1}` an
`(ℱ_{t-1})`-adapted process, and `𝔼[‖z_0‖^2] = 1`. -/
theorem spherical_sequential_process_satisfies_hypotheses {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin M)} (hz : ∀ t, Measurable (z t))
    (hz_indep : iIndepFun z P)
    (hz_law : ∀ t, HasLaw (z t)
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin M))).map
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 → EuclideanSpace ℝ (Fin M))) P)
    {x : ℕ → Ω → ℝ} (hx : ∀ t, Measurable (x t)) {x₀ : ℝ}
    (hx0 : ∀ ω, x 0 ω = x₀)
    {f : (s : ℕ) → (Fin s → ℝ × EuclideanSpace ℝ (Fin M)) → ℝ}
    (hf : ∀ s, Measurable (f s))
    (hrec : ∀ k ω, x (k + 1) ω = f (k + 1) (fun i : Fin (k + 1) ↦ (x i.1 ω, z i.1 ω))) :
    let ℱ := seqDecisionFiltration z x hz hx
    StronglyMeasurable[ℱ 0] (z 0) ∧
    (∫ ω, ‖z 0 ω‖ ^ 2 ∂P = 1) ∧
    IsCondSubgaussianVector ℱ z (Real.sqrt (1 / (M : ℝ))) P ∧
    (∀ t ≥ 1, IsAlmostSureUnitNorm (z t) P) ∧
    (∀ t ≥ 1, StronglyMeasurable[ℱ (t - 1)] (x t)) := by
  intro ℱ
  have hunit_all : ∀ t, IsAlmostSureUnitNorm (z t) P := fun t ↦
    (uniform_sphere_unit_norm_and_subgaussian (hz_law t)).1
  have hsubg_all : ∀ t, IsSubgaussianVector (z t) (Real.sqrt (1 / (M : ℝ))) P := fun t ↦
    (uniform_sphere_unit_norm_and_subgaussian (hz_law t)).2
  refine ⟨(measurable_seqDecisionFiltration_proj z x hz hx le_rfl).stronglyMeasurable, ?_, ?_,
    fun t _ ↦ hunit_all t, fun t ht ↦ ?_⟩
  · have hae1 : (fun ω ↦ ‖z 0 ω‖ ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hunit_all 0] with ω hω; rw [hω, one_pow]
    rw [integral_congr_ae hae1, integral_const, probReal_univ, one_smul]
  · refine ⟨Real.sqrt_nonneg _,
      fun t _ ↦ (measurable_seqDecisionFiltration_proj z x hz hx le_rfl).stronglyMeasurable, ?_⟩
    intro v hv
    refine ⟨fun t _ ↦
      ((continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable.comp
        (measurable_seqDecisionFiltration_proj z x hz hx le_rfl)).stronglyMeasurable,
      fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ Real.sqrt_nonneg _,
      fun t _ lam ↦ ((isSubgaussianScalar_iff _ _ _).mp ((hsubg_all t).2 v hv)).2.1 lam,
      fun t ht1 lam ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Nat.succ_sub_one]
    have hindep_hist : Indep (projHistoryMeasurableSpace z k)
        (MeasurableSpace.comap (z (k + 1)) inferInstance) P := by
      have hdisj : Disjoint (Finset.range (k + 1) : Set ℕ) {k + 1} := by
        simp
      have hi := ProbabilityTheory.indep_iSup_of_disjoint
        (fun i ↦ (hz i).comap_le) hz_indep hdisj
      simpa [projHistoryMeasurableSpace, _root_.iSup_singleton] using hi
    have hindep_Fk : Indep (ℱ k) (MeasurableSpace.comap (z (k + 1)) inferInstance) P :=
      indep_of_indep_of_le_left hindep_hist
        (seqDecisionFiltration_le_projHistory hz hx hx0 hf hrec k)
    let g : Ω → ℝ := fun ω ↦ Real.exp (lam * inner ℝ v (z (k + 1) ω))
    have hg_meas : Measurable[MeasurableSpace.comap (z (k + 1)) inferInstance] g :=
      (Real.continuous_exp.measurable.comp
        ((continuous_const.mul
          (continuous_inner.comp (continuous_const.prodMk continuous_id))).measurable)).comp
        (comap_measurable (z (k + 1)))
    have hce : P[g | ℱ k] =ᵐ[P] fun _ ↦ ∫ ω, g ω ∂P := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k)
        (((isSubgaussianScalar_iff _ _ _).mp ((hsubg_all (k + 1)).2 v hv)).2.1 lam)
        (fun s _ _ ↦ integrableOn_const (hs := measure_ne_top P s)) ?_
        stronglyMeasurable_const.aestronglyMeasurable).symm
      intro s hs _
      have hind_fun : IndepFun (s.indicator (fun _ : Ω ↦ (1 : ℝ))) g P := by
        rw [IndepFun_iff_Indep]
        have h1 : MeasurableSpace.comap (s.indicator (fun _ : Ω ↦ (1 : ℝ))) inferInstance ≤ ℱ k :=
          (measurable_const.indicator hs).comap_le
        exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hindep_Fk hg_meas.comap_le) h1
      have hmul := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_fun
        ((measurable_const.indicator (ℱ.le k s hs)).aestronglyMeasurable)
        (((isSubgaussianScalar_iff _ _ _).mp
          ((hsubg_all (k + 1)).2 v hv)).2.1 lam).aestronglyMeasurable
      have hrewrite : (fun ω ↦ s.indicator (fun _ : Ω ↦ (1 : ℝ)) ω * g ω) = s.indicator g := by
        ext ω; by_cases hω : ω ∈ s <;> simp [hω]
      calc ∫ x in s, ∫ ω, g ω ∂P ∂P
          = P.real s * ∫ ω, g ω ∂P := by rw [setIntegral_const, smul_eq_mul]
        _ = (∫ x, s.indicator (fun _ : Ω ↦ (1 : ℝ)) x ∂P) * ∫ x, g x ∂P := by
            rw [integral_indicator (ℱ.le k s hs), setIntegral_const, smul_eq_mul, mul_one]
        _ = ∫ ω, s.indicator (fun _ : Ω ↦ (1 : ℝ)) ω * g ω ∂P := hmul.symm
        _ = ∫ x in s, g x ∂P := by rw [hrewrite, integral_indicator (ℱ.le k s hs)]
    have hmgf := ((isSubgaussianScalar_iff _ _ _).mp ((hsubg_all (k + 1)).2 v hv)).2.2 lam
    filter_upwards [hce] with ω hω
    rw [hω]
    exact hmgf
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Nat.succ_sub_one]
    exact (measurable_seqDecisionFiltration_decision z x hz hx
      (Nat.succ_pos k) le_rfl).stronglyMeasurable

/-- **Sequential random projection for the stylized spherical process**:
combines `spherical_sequential_process_satisfies_hypotheses` with `sequential_random_projection`. -/
theorem spherical_sequential_random_projection {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M T : ℕ} (hM : 1 ≤ M)
    {ε c_x x₀ δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hcx : 0 ≤ c_x) (hx₀ : x₀ ≠ 0) (hδ : 0 < δ)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin M)} (hz : ∀ t, Measurable (z t))
    (hz_indep : iIndepFun z P)
    (hz_law : ∀ t, HasLaw (z t)
      ((uniformSphereMeasure (EuclideanSpace ℝ (Fin M))).map
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 → EuclideanSpace ℝ (Fin M))) P)
    {x : ℕ → Ω → ℝ} (hx : ∀ t, Measurable (x t))
    (hx0 : ∀ ω, x 0 ω = x₀)
    {f : (s : ℕ) → (Fin s → ℝ × EuclideanSpace ℝ (Fin M)) → ℝ}
    (hf : ∀ s, Measurable (f s))
    (hrec : ∀ k ω, x (k + 1) ω = f (k + 1) (fun i : Fin (k + 1) ↦ (x i.1 ω, z i.1 ω)))
    (hx_bdd : IsSquareBoundedFrom 1 x c_x P)
    (hM_cond : (16 * 1 * (1 + ε) / ε ^ 2) *
      (Real.log (1 / δ) + Real.log (1 + c_x * (T : ℝ) / x₀ ^ 2)) ≤ (M : ℝ)) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T,
      (1 - ε) * sqSum x t ω ≤ ‖projSum x z t ω‖ ^ 2 ∧
      ‖projSum x z t ω‖ ^ 2 ≤ (1 + ε) * sqSum x t ω} := by
  obtain ⟨hz0_m, hz0_e, hz_s, hz_u, hx_a⟩ :=
    spherical_sequential_process_satisfies_hypotheses hz hz_indep hz_law hx hx0 hf hrec
  have hz0_init : ∀ᵐ ω ∂P, |‖z 0 ω‖ ^ 2 - 1| ≤ ε / 2 := by
    filter_upwards [(uniform_sphere_unit_norm_and_subgaussian (hz_law 0)).1] with ω hω
    rw [hω]; norm_num; linarith
  exact sequential_random_projection hε0 hε1 zero_lt_one hcx hx₀ hδ hM
    hz0_m hz0_e hz0_init hz_s hz_u hx0 hx_a hx_bdd hM_cond

/-- **Joint non-vacuity witness on a genuine high-dimensional spherical sequential process**:
constructs an i.i.d. uniform sequence on `𝕊^{999}` (`M = 1000`) with non-constant adaptive
decisions `x_{t+1} = sin ⟪z_0, z_t⟫` (`c_x = 1`, `x_0 = 1`, `T = 2`, `ε = 1 / 2`, `δ = 1 / 2`)
satisfying all hypotheses and the high-probability conclusion of `sequential_random_projection`. -/
theorem exists_nontrivial_sequential_random_projection_instance :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
      (z : ℕ → Ω → EuclideanSpace ℝ (Fin 1000)) (x : ℕ → Ω → ℝ),
      (∃ ω₁ ω₂, x 2 ω₁ ≠ x 2 ω₂) ∧
      (1 / 2 : ℝ) ≤ P.real {ω | ∀ t ≤ 2,
        (1 - 1 / 2 : ℝ) * sqSum x t ω ≤ ‖projSum x z t ω‖ ^ 2 ∧
        ‖projSum x z t ω‖ ^ 2 ≤ (1 + 1 / 2 : ℝ) * sqSum x t ω} := by
  let S999 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 1000)) 1
  let μ : Measure S999 := uniformSphereMeasure (EuclideanSpace ℝ (Fin 1000))
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSphereMeasure
  let Ω := ℕ → S999
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ
  let z : ℕ → Ω → EuclideanSpace ℝ (Fin 1000) := fun t ω ↦ (ω t : EuclideanSpace ℝ (Fin 1000))
  let f : (s : ℕ) → (Fin s → ℝ × EuclideanSpace ℝ (Fin 1000)) → ℝ := fun s hist ↦
    if hs : 0 < s then
      Real.sin (inner ℝ (hist ⟨0, hs⟩).2 (hist ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩).2)
    else 1
  let x : ℕ → Ω → ℝ := fun t ω ↦
    Nat.rec 1 (fun k _ ↦ Real.sin (inner ℝ (z 0 ω) (z k ω))) t
  have hz_meas : ∀ t, Measurable (z t) := fun t ↦
    measurable_subtype_coe.comp (measurable_pi_apply t)
  have hx_meas : ∀ t, Measurable (x t) := fun t ↦ by
    cases t with
    | zero => exact measurable_const
    | succ k =>
      exact Real.measurable_sin.comp ((hz_meas 0).inner (hz_meas k))
  have hz_indep : iIndepFun z P :=
    (iIndepFun_infinitePi fun _ ↦ measurable_id).comp
      (fun _ ↦ ((↑) : S999 → EuclideanSpace ℝ (Fin 1000)))
      (fun _ ↦ measurable_subtype_coe)
  have hz_law : ∀ t, HasLaw (z t) (μ.map ((↑) : S999 → EuclideanSpace ℝ (Fin 1000))) P := fun t ↦
    { aemeasurable := (hz_meas t).aemeasurable
      map_eq := by
        have hpi : P.map (fun ω : Ω ↦ ω t) = μ :=
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) t).map_eq
        change (P.map (((↑) : S999 → EuclideanSpace ℝ (Fin 1000)) ∘ fun ω : Ω ↦ ω t)) = _
        rw [← Measure.map_map measurable_subtype_coe (measurable_pi_apply t), hpi] }
  have hf_meas : ∀ s, Measurable (f s) := fun s ↦ by
    dsimp only [f]
    split_ifs with hs
    · exact Real.measurable_sin.comp
        ((measurable_snd.comp (measurable_pi_apply _)).inner
          (measurable_snd.comp (measurable_pi_apply _)))
    · exact measurable_const
  have hrec : ∀ k ω, x (k + 1) ω = f (k + 1) (fun i : Fin (k + 1) ↦ (x i.1 ω, z i.1 ω)) := by
    intro k ω; dsimp only [x, f]; simp
  have hx_bdd : IsSquareBoundedFrom 1 x 1 P := fun t ht ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only [x]
    exact Real.sin_sq_le_one _
  have hM_cond : (16 * 1 * (1 + (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2) *
      (Real.log (1 / (1 / 2 : ℝ)) + Real.log (1 + 1 * ((2 : ℕ) : ℝ) / (1 : ℝ) ^ 2)) ≤
        ((1000 : ℕ) : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have hlog3 : Real.log 3 ≤ 2 :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
    have h1 : (16 * 1 * (1 + (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2) = 96 := by norm_num
    have h2 : 1 + 1 * ((2 : ℕ) : ℝ) / (1 : ℝ) ^ 2 = 3 := by norm_num
    rw [h1, h2]; norm_num; linarith
  have hbound := spherical_sequential_random_projection (M := 1000) (T := 2) (by omega)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    zero_le_one one_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
    hz_meas hz_indep hz_law hx_meas (fun _ ↦ rfl) hf_meas hrec hx_bdd hM_cond
  let e0 : EuclideanSpace ℝ (Fin 1000) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 1000) := EuclideanSpace.single 1 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  let u0 : S999 := ⟨e0, mem_sphere_zero_iff_norm.mpr he0⟩
  let u1 : S999 := ⟨e1, mem_sphere_zero_iff_norm.mpr he1⟩
  refine ⟨Ω, inferInstance, P, inferInstance, seqDecisionFiltration z x hz_meas hx_meas, z, x,
    ⟨fun _ ↦ u0, fun t ↦ if t = 0 then u0 else u1, ?_⟩, ?_⟩
  · intro heq
    have h00 : inner ℝ e0 e0 = 1 := by simp [e0]
    have h01 : inner ℝ e0 e1 = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
    have hsin1 : Real.sin 1 ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'
    change Real.sin (inner ℝ e0 e0) = Real.sin (inner ℝ e0 e1) at heq
    rw [h00, h01, Real.sin_zero] at heq
    exact hsin1 heq
  · convert hbound using 2
    norm_num

end SphericalSequentialModel

end Papers.arxiv_2402_14026
