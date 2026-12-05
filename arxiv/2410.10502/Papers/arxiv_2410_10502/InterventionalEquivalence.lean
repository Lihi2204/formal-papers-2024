module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.Equivalence

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Interventional Commutation (`thm:var_to_scm`, Item 3) and Causal Effect Convergence

Formalizes item 3 of Theorem `\label{thm:var_to_scm}` (`04-interventions.tex`, lines 31–43 and
`B-svar-properties.tex`, lines 116–164), the SCM causal effect identities (`02-preliminaries.tex`,
line 47; `04-interventions.tex`, line 124), and the asymptotic causal effect correspondence
`CE^I_t → CE^I` (`03-model.tex`, lines 40–41, 66) of `arXiv:2410.10502v1`:

1. **Additive intervention commutation and causal effect**:
   - Exact time-indexed causal effect `AdditiveIntervention.timeCausalEffect_eq`
     (`ce_{t_I+k} = ∑_{l=0}^k Φ_l F → A(1)⁻¹ F`),
   - Exact SCM causal effect `AdditiveIntervention.scmCausalEffect_eq` (`= A(1)⁻¹ F`) and
     trajectory-independent difference `AdditiveIntervention.varSCM_sub_ae`,
   - Convergence `AdditiveIntervention.tendsto_timeCausalEffect_eq_scmCausalEffect`
     (`CE^I_t → CE^I`),
   - Distributional commutation `thm_var_to_scm_additive` and `T`-transform expectation causal
     effect convergence `tendsto_integral_tTransform_sub_eq_scmCausalEffect_additive`.
2. **Forcing intervention commutation and causal effect**:
   - Distributional commutation `thm_var_to_scm_forcing`,
   - Exact SCM causal effect `ForcingIntervention.scmCausalEffect_eq`
     (`= (I.toIntervenedVAR V).woldMean - V.woldMean`),
   - `T`-transform expectation causal effect convergence
     `tendsto_integral_tTransform_sub_eq_scmCausalEffect_forcing`.

## Source correspondence

- `Sections/02-preliminaries.tex`: Equation `(eq:causal_effect)`.
- `Sections/03-model.tex`: Sections 3.1–3.2 (lines 40–41, 66).
- `Sections/04-interventions.tex`: Theorem `\label{thm:var_to_scm}`
  item 3 (lines 31–43) and Section 4.2 (lines 112–125).
- `appendices/B-svar-properties.tex`: Section B.1 (lines 116–164).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix NNReal ENNReal

namespace Papers.arxiv_2410_10502

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i; simp

/-! ### 1. Additive and Forcing Interventional Commutation -/

section InterventionalCommutation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact pathwise/conditional causal effect of an additive intervention `I`
(`04-interventions.tex`, line 115): `ce_{t_I + k} = ∑_{l=0}^k Φ_l F` a.s., converging to
`A(1)⁻¹ F` as `k → ∞`. -/
theorem AdditiveIntervention.timeCausalEffect_eq {p : ℕ} {V : VectorAR ι p}
    (I : AdditiveIntervention ι) {Ω : Type*} {mPast : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : mPast ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    {X X_I u : ℤ → Ω → EuclideanSpace ℝ ι}
    (hX : V.IsSolution P X u) (hXI : I.IsIntervenedSolution V P X_I u)
    (hpre : ∀ s < I.startTime, X_I s =ᵐ[P] X s) :
    (∀ t < I.startTime, timeCausalEffect mPast P X_I X t =ᵐ[P] 0) ∧
      (∀ k : ℕ, (fun ω ↦ X_I (I.startTime + k) ω - X (I.startTime + k) ω) =ᵐ[P]
          (fun _ ↦ ∑ l ∈ Finset.range (k + 1), (V.irf l).toEuclideanLin I.force) ∧
        timeCausalEffect mPast P X_I X (I.startTime + k) =ᵐ[P]
          fun _ ↦ ∑ l ∈ Finset.range (k + 1), (V.irf l).toEuclideanLin I.force) := by
  refine ⟨fun t ht ↦ timeCausalEffect_eq_zero_of_lt mPast P ht hpre, fun k ↦ ?_⟩
  have hdiff : ∀ k : ℕ, (fun ω ↦ X_I (I.startTime + k) ω - X (I.startTime + k) ω) =ᵐ[P]
      fun _ ↦ ∑ l ∈ Finset.range (k + 1), (V.irf l).toEuclideanLin I.force := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hlag : ∀ m : Fin p, (fun ω ↦ X_I (I.startTime + k - ((m : ℕ) + 1 : ℤ)) ω -
          X (I.startTime + k - ((m : ℕ) + 1 : ℤ)) ω) =ᵐ[P]
          fun _ ↦ if (m : ℕ) + 1 ≤ k then
            ∑ l ∈ Finset.range (k + 1 - ((m : ℕ) + 1)), (V.irf l).toEuclideanLin I.force
          else 0 := fun m ↦ by
        by_cases hmk : (m : ℕ) + 1 ≤ k
        · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = (k : ℤ) - ((m : ℕ) + 1 : ℤ) :=
            ⟨k - ((m : ℕ) + 1), by omega⟩
          have hj_lt : j < k := by omega
          have heq : I.startTime + k - ((m : ℕ) + 1 : ℤ) = I.startTime + j := by omega
          simpa only [heq, hmk, ↓reduceIte, show j + 1 = k + 1 - ((m : ℕ) + 1) by omega] using
            ih j hj_lt
        · have hlt : I.startTime + k - ((m : ℕ) + 1 : ℤ) < I.startTime := by omega
          filter_upwards [hpre _ hlt] with ω hω
          simp [hmk, hω]
      filter_upwards [hX (I.startTime + k), hXI (I.startTime + k),
        ae_all_iff.2 hlag] with ω hx hxi hlagω
      have hsub_eq : X_I (I.startTime + k) ω - X (I.startTime + k) ω =
          I.force + ∑ m : Fin p, (V.lag m).toEuclideanLin
            (X_I (I.startTime + k - ((m : ℕ) + 1 : ℤ)) ω -
              X (I.startTime + k - ((m : ℕ) + 1 : ℤ)) ω) := by
        rw [hxi, hx]
        have hle : I.startTime ≤ I.startTime + k := by omega
        simp only [hle, ↓reduceIte, map_sub, Finset.sum_sub_distrib]
        abel
      rw [hsub_eq]
      simp_rw [hlagω]
      cases k with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ']
        simp only [VectorAR.irf_zero, toEuclideanLin_one_apply, add_comm]
        congr 1
        have hs (l : ℕ) : (V.irf (l + 1)).toEuclideanLin I.force =
            ∑ m : Fin p, if (m : ℕ) + 1 ≤ l + 1 then
              (V.lag m).toEuclideanLin ((V.irf (l + 1 - ((m : ℕ) + 1))).toEuclideanLin I.force)
            else 0 := by
          rw [V.irf_eq_sum_left (Nat.succ_pos l), map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs with h
          · rw [toEuclideanLin_mul_apply]
          · simp
        simp_rw [hs]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hmn : (m : ℕ) + 1 ≤ n + 1
        · simp only [hmn, ↓reduceIte, map_sum]
          have hf_eq : (∑ l ∈ Finset.range (n + 1), if (m : ℕ) + 1 ≤ l + 1 then
              (V.lag m).toEuclideanLin ((V.irf (l + 1 - ((m : ℕ) + 1))).toEuclideanLin I.force)
              else 0) =
            ∑ l ∈ Finset.Ico (m : ℕ) (n + 1),
              (V.lag m).toEuclideanLin ((V.irf (l - (m : ℕ))).toEuclideanLin I.force) := by
            rw [← Finset.sum_filter]
            have hf : (Finset.range (n + 1)).filter (fun l ↦ (m : ℕ) + 1 ≤ l + 1) =
                Finset.Ico (m : ℕ) (n + 1) := by
              ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
            rw [hf]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            exact congrArg
              (fun idx ↦ (V.lag m).toEuclideanLin ((V.irf idx).toEuclideanLin I.force)) (by omega)
          rw [hf_eq, Finset.sum_Ico_eq_sum_range]
          have hlen : (1 + (n + 1) - ((m : ℕ) + 1)) = n + 1 - (m : ℕ) := by omega
          rw [hlen]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact congrArg
            (fun idx ↦ (V.lag m).toEuclideanLin ((V.irf idx).toEuclideanLin I.force)) (by omega)
        · simp only [hmn, ↓reduceIte, map_zero]
          refine (Finset.sum_eq_zero fun l hl ↦ ?_).symm
          have hlt : ¬ (m : ℕ) + 1 ≤ l + 1 := by have := Finset.mem_range.1 hl; omega
          rw [ite_eq_right hlt]
  have hk := hdiff k
  refine ⟨hk, ?_⟩
  change P[fun ω ↦ X_I (I.startTime + k) ω - X (I.startTime + k) ω | mPast] =ᵐ[P] _
  exact (condExp_congr_ae hk).trans (EventuallyEq.of_eq (condExp_const hm _))

/-- Convergence of the deterministic additive temporal causal effect `∑_{l ≤ k} Φ_l F` to
the SCM causal effect `A(1)⁻¹ F` (`03-model.tex`, line 40; `04-interventions.tex`, line 115). -/
theorem AdditiveIntervention.tendsto_timeCausalEffect_eq_lagOne_inv {p : ℕ} {V : VectorAR ι p}
    (hV : V.IsStable) (F : EuclideanSpace ℝ ι) :
    Tendsto (fun k : ℕ ↦ ∑ l ∈ Finset.range (k + 1), (V.irf l).toEuclideanLin F)
      atTop (𝓝 (V.lagOne⁻¹.toEuclideanLin F)) := by
  rw [← hV.tsum_irf_toEuclideanLin_apply F]
  exact ((hV.summable_irf_toEuclideanLin_apply F).hasSum.tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)

/-- Exact SCM causal effect `CE^I = A(1)⁻¹ F` of an additive intervention on `V.varSCM`
driven by centered integrable exogenous noise (`02-preliminaries.tex`, Eq. `(eq:causal_effect)`;
`04-interventions.tex`, line 124). -/
theorem AdditiveIntervention.scmCausalEffect_eq {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    (I : AdditiveIntervention ι) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Xtilde_I Xtilde utilde_I utilde : Ω' → EuclideanSpace ℝ ι}
    (hu_I_int : Integrable utilde_I P') (hu_I_mean : ∫ ω, utilde_I ω ∂P' = 0)
    (hSCM_I :
      (V.varSCM.additiveIntervention I.force).toCausalEquations.IsSolution P' Xtilde_I utilde_I)
    (hu_int : Integrable utilde P') (hu_mean : ∫ ω, utilde ω ∂P' = 0)
    (hSCM : V.varSCM.toCausalEquations.IsSolution P' Xtilde utilde) :
    scmCausalEffect P' Xtilde_I Xtilde = V.lagOne⁻¹.toEuclideanLin I.force := by
  have hdet_I : IsUnit (1 - (V.varSCM.additiveIntervention I.force).coef).det := by
    rw [LinearSCM.additiveIntervention_coef, VectorAR.one_sub_varSCM_coef]
    exact hV.isUnit_det_lagOne
  have hdet : IsUnit (1 - V.varSCM.coef).det := by
    rw [VectorAR.one_sub_varSCM_coef]; exact hV.isUnit_det_lagOne
  rw [scmCausalEffect_linearSCM hdet_I hdet hu_I_int hu_I_mean hSCM_I hu_int hu_mean hSCM]
  simp only [LinearSCM.additiveIntervention_coef, LinearSCM.additiveIntervention_shift,
    VectorAR.one_sub_varSCM_coef, VectorAR.varSCM_shift, map_add, add_sub_cancel_left]

/-- Trajectory-independent SCM causal effect under shared exogenous realization `utilde`
(`04-interventions.tex`, line 124 Remark): `X̃^I - X̃ = A(1)⁻¹ F` almost surely. -/
theorem AdditiveIntervention.varSCM_sub_ae {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    (I : AdditiveIntervention ι) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Xtilde_I Xtilde utilde : Ω' → EuclideanSpace ℝ ι}
    (hSCM_I :
      (V.varSCM.additiveIntervention I.force).toCausalEquations.IsSolution P' Xtilde_I utilde)
    (hSCM : V.varSCM.toCausalEquations.IsSolution P' Xtilde utilde) :
    (fun ω ↦ Xtilde_I ω - Xtilde ω) =ᵐ[P'] fun _ ↦ V.lagOne⁻¹.toEuclideanLin I.force := by
  have h1 := (V.varSCM.additiveIntervention I.force).eq_of_isSolution
    (by rw [LinearSCM.additiveIntervention_coef, VectorAR.one_sub_varSCM_coef]
        exact hV.isUnit_det_lagOne) hSCM_I
  have h2 := V.varSCM.eq_of_isSolution
    (by rw [VectorAR.one_sub_varSCM_coef]; exact hV.isUnit_det_lagOne) hSCM
  filter_upwards [h1, h2] with ω hω₁ hω₂
  rw [hω₁, hω₂]
  simp only [LinearSCM.additiveIntervention_coef, LinearSCM.additiveIntervention_shift,
    VectorAR.one_sub_varSCM_coef, VectorAR.varSCM_shift, map_add]
  abel

/-- Asymptotic correspondence `CE^I_t → CE^I` for additive VAR interventions
(`03-model.tex`, lines 40–41; `04-interventions.tex`, lines 115–125): for every base time
`t₀ : ℤ`, `timeCausalEffect mPast P X_I X (t₀ + k) ω → scmCausalEffect P' Xtilde_I Xtilde`
almost surely as `k → ∞`. -/
theorem AdditiveIntervention.tendsto_timeCausalEffect_eq_scmCausalEffect {p : ℕ} {V : VectorAR ι p}
    (hV : V.IsStable) (I : AdditiveIntervention ι) {Ω Ω' : Type*} {mPast : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : mPast ≤ mΩ) [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X X_I u : ℤ → Ω → EuclideanSpace ℝ ι}
    (hX : V.IsSolution P X u) (hXI : I.IsIntervenedSolution V P X_I u)
    (hpre : ∀ s < I.startTime, X_I s =ᵐ[P] X s)
    {Xtilde_I Xtilde utilde_I utilde : Ω' → EuclideanSpace ℝ ι}
    (hu_I_int : Integrable utilde_I P') (hu_I_mean : ∫ ω, utilde_I ω ∂P' = 0)
    (hSCM_I :
      (V.varSCM.additiveIntervention I.force).toCausalEquations.IsSolution P' Xtilde_I utilde_I)
    (hu_int : Integrable utilde P') (hu_mean : ∫ ω, utilde ω ∂P' = 0)
    (hSCM : V.varSCM.toCausalEquations.IsSolution P' Xtilde utilde) (t₀ : ℤ) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ timeCausalEffect mPast P X_I X (t₀ + k) ω) atTop
      (𝓝 (scmCausalEffect P' Xtilde_I Xtilde)) := by
  have hscm := I.scmCausalEffect_eq hV hu_I_int hu_I_mean hSCM_I hu_int hu_mean hSCM
  have hce := ae_all_iff.2 fun m : ℕ ↦ (I.timeCausalEffect_eq hm hX hXI hpre).2 m |>.2
  have hlim := AdditiveIntervention.tendsto_timeCausalEffect_eq_lagOne_inv hV I.force
  filter_upwards [hce] with ω hω
  rw [hscm]
  have hev : (fun k : ℕ ↦ timeCausalEffect mPast P X_I X (t₀ + k) ω) =ᶠ[atTop]
      fun k : ℕ ↦ ∑ l ∈ Finset.range ((t₀ + k - I.startTime).toNat + 1),
        (V.irf l).toEuclideanLin I.force := by
    refine (eventually_ge_atTop (I.startTime - t₀).toNat).mono fun k hk ↦ ?_
    have hk_eq : t₀ + (k : ℤ) = I.startTime + ((t₀ + k - I.startTime).toNat : ℤ) := by omega
    have h1 := hω (t₀ + k - I.startTime).toNat
    rwa [← hk_eq] at h1
  have hidx : Tendsto (fun k : ℕ ↦ (t₀ + k - I.startTime).toNat) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + (I.startTime - t₀).toNat, fun n hn ↦ by omega⟩
  exact (hlim.comp hidx).congr' hev.symm

/-- `thm:var_to_scm` item 3 for additive interventions (`04-interventions.tex`, line 31;
`B-svar-properties.tex`, lines 116–141). -/
theorem thm_var_to_scm_additive {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable)
    (I : AdditiveIntervention ι) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X_I u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsIIDWhiteNoise u covU P)
    (hXI : I.IsIntervenedSolution V P X_I u)
    (hX_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X_I t) 2 P ≤ ENNReal.ofReal C)
    (hX_meas : ∀ t : ℤ, AEMeasurable (X_I t) P)
    {Xtilde_I utilde : Ω' → EuclideanSpace ℝ ι}
    (hutilde : HasLaw utilde (multivariateGaussian 0 covU) P')
    (hSCM_I :
      (V.varSCM.additiveIntervention I.force).toCausalEquations.IsSolution P' Xtilde_I utilde) :
    let μ_a := V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force)
    HasLaw Xtilde_I (multivariateGaussian μ_a (V.lagOne⁻¹ * covU * (V.lagOne⁻¹)ᵀ)) P' ∧
      TendstoInDistribution (tTransform μ_a X_I) atTop Xtilde_I (fun _ ↦ P) P' := by
  let V_a : VectorAR ι p := { V with intercept := V.intercept + I.force }
  have hVa : V_a.IsStable := (V.isStable_with_intercept (V.intercept + I.force)).mpr hV
  have hcov : covU.PosSemidef := hu.2.2.2.2 ▸ ProbabilityTheory.posSemidef_covMatrix_map hu.2.2.1
  have hdet : IsUnit (1 - (V.varSCM.additiveIntervention I.force).coef).det := by
    rw [LinearSCM.additiveIntervention_coef, VectorAR.one_sub_varSCM_coef]
    exact hV.isUnit_det_lagOne
  have hlaw : HasLaw Xtilde_I (multivariateGaussian
      (V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force))
      (V.lagOne⁻¹ * covU * (V.lagOne⁻¹)ᵀ)) P' := by
    have h := (V.varSCM.additiveIntervention I.force).hasLaw_gaussian_solution
      hdet hcov hutilde hSCM_I
    rwa [LinearSCM.additiveIntervention_coef, LinearSCM.additiveIntervention_shift,
      VectorAR.one_sub_varSCM_coef, VectorAR.varSCM_shift] at h
  refine ⟨hlaw, ?_⟩
  let Y_I := V_a.woldSeries u
  have hVa_mean : V_a.woldMean = V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force) := by
    simp [VectorAR.woldMean_def, V_a, VectorAR.lagOne_def, VectorAR.lagSum_def]
  have hVa_lagOne : V_a.lagOne = V.lagOne := by
    simp [V_a, VectorAR.lagOne_def, VectorAR.lagSum_def]
  have hY_law : HasLaw Xtilde_I
      (multivariateGaussian V_a.woldMean (V_a.lagOne⁻¹ * covU * (V_a.lagOne⁻¹)ᵀ)) P' := by
    simpa [hVa_mean, hVa_lagOne] using hlaw
  have hu_wn := hu.isVecWhiteNoise
  have hY_sol := hVa.isSolution_woldSeries hu_wn.exists_eLpNorm_le
  have hY_bd := hVa.exists_eLpNorm_woldSeries_le hu_wn.exists_eLpNorm_le
  have hY_meas (t : ℤ) : AEMeasurable (Y_I t) P :=
    (hVa.memLp_woldSeries hu_wn.exists_eLpNorm_le t).aestronglyMeasurable.aemeasurable
  have hY_clt := hVa.tendstoInDistribution_tTransform hu hY_sol hY_bd hY_meas hY_law
  have hY_clt' : TendstoInDistribution
      (tTransform (V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force)) Y_I)
      atTop Xtilde_I (fun _ ↦ P) P' := by
    simpa [hVa_mean] using hY_clt
  have hXI_sol : ∀ t : ℤ, I.startTime ≤ t → ∀ᵐ ω ∂P,
      X_I t ω = V_a.intercept + ∑ k : Fin p, (V_a.lag k).toEuclideanLin
        (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) + u t ω := fun t ht ↦ by
    filter_upwards [hXI t] with ω hω
    simp only [V_a, ht, ↓reduceIte] at hω ⊢
    rw [hω]; abel
  have heLp := tendsto_eLpNorm_tTransform_sub_of_eventually_var hVa
    (V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force)) I.startTime hXI_sol
    (fun t _ ↦ hY_sol t) hX_bound hY_bd
  have hXI_meas (t : ℕ) : AEMeasurable
      (tTransform (V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force)) X_I t) P :=
    (measurable_const_add _).comp_aemeasurable ((measurable_const_smul _).comp_aemeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (hX_meas i).sub_const _ |>.aestronglyMeasurable).aemeasurable)
  have hdist : ∀ ε > 0, Tendsto (fun t : ℕ ↦ P {ω | ε ≤ dist
      (tTransform (V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force)) X_I t ω)
      (tTransform (V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force)) Y_I t ω)}) atTop (𝓝 0) := by
    have hm : TendstoInMeasure P
        (fun (t : ℕ) ω ↦ tTransform (V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force)) X_I t ω -
          tTransform (V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force)) Y_I t ω) atTop 0 :=
      MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
        (by simpa only [Pi.zero_apply, sub_zero] using heLp)
    intro ε hε
    refine (MeasureTheory.tendstoInMeasure_iff_dist.1 hm ε hε).congr fun t ↦ ?_
    congr 1; ext ω; simp [dist_eq_norm]
  exact MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge' hY_clt' hXI_meas hdist

/-- `thm:var_to_scm` item 3 for forcing interventions (`04-interventions.tex`, line 31;
`B-svar-properties.tex`, lines 143–164), assuming stability of the intervened model
`I.toIntervenedVAR V`. -/
theorem thm_var_to_scm_forcing {p : ℕ} (V : VectorAR ι p) (I : ForcingIntervention ι)
    (hVf : (I.toIntervenedVAR V).IsStable) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X_I u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsIIDWhiteNoise u covU P)
    (hXI : I.IsIntervenedSolution V P X_I u)
    (hX_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X_I t) 2 P ≤ ENNReal.ofReal C)
    (hX_meas : ∀ t : ℤ, AEMeasurable (X_I t) P)
    {Xtilde_I utilde : Ω' → EuclideanSpace ℝ ι}
    (hutilde : HasLaw utilde (multivariateGaussian 0 covU) P')
    (hSCM_I : (I.toIntervenedCausalEquations V.varSCM).IsSolution P' Xtilde_I utilde) :
    let K := V.lagOne + Matrix.diagonal I.force.ofLp
    let μ_f := K⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target)
    IsUnit K.det ∧
      HasLaw Xtilde_I (multivariateGaussian μ_f (K⁻¹ * covU * (K⁻¹)ᵀ)) P' ∧
      TendstoInDistribution (tTransform μ_f X_I) atTop Xtilde_I (fun _ ↦ P) P' := by
  let V_f := I.toIntervenedVAR V
  let K := V.lagOne + Matrix.diagonal I.force.ofLp
  have hVf_int : V_f.intercept = I.diagScale⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target) :=
    rfl
  have hVf_lag (k : Fin p) : V_f.lag k = I.diagScale⁻¹ * V.lag k := rfl
  have hVf_lagOne : V_f.lagOne = I.diagScale⁻¹ * K := by
    have hinv : I.diagScale⁻¹ * I.diagScale = 1 :=
      Matrix.nonsing_inv_mul _ I.isUnit_det_diagScale
    calc V_f.lagOne
        = 1 - ∑ k : Fin p, I.diagScale⁻¹ * V.lag k := rfl
      _ = I.diagScale⁻¹ * I.diagScale - I.diagScale⁻¹ * V.lagSum := by
          rw [hinv, VectorAR.lagSum_def, Matrix.mul_sum]
      _ = I.diagScale⁻¹ * (I.diagScale - V.lagSum) := (Matrix.mul_sub _ _ _).symm
      _ = I.diagScale⁻¹ * K := by
          congr 1; simp only [K, I.diagScale_eq_one_add_diagonal, VectorAR.lagOne_def]; abel
  have hK_det : IsUnit K.det := by
    have hVf_det := hVf.isUnit_det_lagOne
    rw [hVf_lagOne, Matrix.det_mul] at hVf_det
    exact (IsUnit.mul_iff.mp hVf_det).2
  have hK_eq : 1 - V.varSCM.coef + Matrix.diagonal I.force.ofLp = K := by
    rw [VectorAR.one_sub_varSCM_coef]
  have hcov : covU.PosSemidef := hu.2.2.2.2 ▸ ProbabilityTheory.posSemidef_covMatrix_map hu.2.2.1
  have hlaw := I.hasLaw_gaussian_toIntervenedCausalEquations V.varSCM (hK_eq.symm ▸ hK_det)
    hcov hutilde hSCM_I
  have hsh : V.varSCM.shift = V.intercept := VectorAR.varSCM_shift V
  rw [hK_eq, hsh] at hlaw
  refine ⟨hK_det, hlaw, ?_⟩
  obtain ⟨_, hinv_cancel⟩ := mul_diagScale_inv_eq_inv_of_det_isUnit I hK_det
  have hVf_mean : V_f.woldMean = K⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target) := by
    rw [VectorAR.woldMean_def, hVf_lagOne, hVf_int, ← toEuclideanLin_mul_apply, hinv_cancel]
  have hVf_cov : V_f.lagOne⁻¹ * (I.diagScale⁻¹ * covU * (I.diagScale⁻¹)ᵀ) * (V_f.lagOne⁻¹)ᵀ =
      K⁻¹ * covU * (K⁻¹)ᵀ := by
    rw [hVf_lagOne]
    calc (I.diagScale⁻¹ * K)⁻¹ * (I.diagScale⁻¹ * covU * (I.diagScale⁻¹)ᵀ) *
          ((I.diagScale⁻¹ * K)⁻¹)ᵀ
        = ((I.diagScale⁻¹ * K)⁻¹ * I.diagScale⁻¹) * covU *
            (((I.diagScale⁻¹ * K)⁻¹ * I.diagScale⁻¹)ᵀ) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = K⁻¹ * covU * (K⁻¹)ᵀ := by rw [hinv_cancel]
  let u_f : ℤ → Ω → EuclideanSpace ℝ ι := fun t ω ↦ I.diagScale⁻¹.toEuclideanLin (u t ω)
  have hu_f := isIIDWhiteNoise_map_toEuclideanLin hu I.diagScale⁻¹
  let Y_f := V_f.woldSeries u_f
  have hY_law : HasLaw Xtilde_I
      (multivariateGaussian V_f.woldMean
        (V_f.lagOne⁻¹ * (I.diagScale⁻¹ * covU * (I.diagScale⁻¹)ᵀ) * (V_f.lagOne⁻¹)ᵀ)) P' := by
    rwa [hVf_mean, hVf_cov]
  have hu_f_wn := hu_f.isVecWhiteNoise
  have hY_sol := hVf.isSolution_woldSeries hu_f_wn.exists_eLpNorm_le
  have hY_bd := hVf.exists_eLpNorm_woldSeries_le hu_f_wn.exists_eLpNorm_le
  have hY_meas (t : ℤ) : AEMeasurable (Y_f t) P :=
    (hVf.memLp_woldSeries hu_f_wn.exists_eLpNorm_le t).aestronglyMeasurable.aemeasurable
  have hY_clt := hVf.tendstoInDistribution_tTransform hu_f hY_sol hY_bd hY_meas hY_law
  have hY_clt' : TendstoInDistribution
      (tTransform (K⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target)) Y_f)
      atTop Xtilde_I (fun _ ↦ P) P' := by
    rwa [hVf_mean] at hY_clt
  have hL : I.diagScale⁻¹ * I.diagScale = 1 := Matrix.nonsing_inv_mul _ I.isUnit_det_diagScale
  have hXI_sol : ∀ t : ℤ, I.startTime ≤ t → ∀ᵐ ω ∂P,
      X_I t ω = V_f.intercept + ∑ k : Fin p, (V_f.lag k).toEuclideanLin
        (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) + u_f t ω := fun t ht ↦ by
    filter_upwards [hXI t] with ω hω
    simp only [ht, ↓reduceIte, hadamard_sub_right] at hω
    have hdiag_x : I.diagScale.toEuclideanLin (X_I t ω) =
        V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) +
          I.force ⊙ I.target + u t ω := by
      rw [I.diagScale_toEuclideanLin]; nth_rw 1 [hω]; abel
    calc X_I t ω = (I.diagScale⁻¹ * I.diagScale).toEuclideanLin (X_I t ω) := by
          rw [hL, toEuclideanLin_one_apply]
      _ = I.diagScale⁻¹.toEuclideanLin (I.diagScale.toEuclideanLin (X_I t ω)) :=
          toEuclideanLin_mul_apply _ _ _
      _ = V_f.intercept + ∑ k : Fin p, (V_f.lag k).toEuclideanLin
            (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) + u_f t ω := by
          rw [hdiag_x, hVf_int]
          simp_rw [hVf_lag, toEuclideanLin_mul_apply]
          simp only [u_f, map_add, map_sum]; abel
  have heLp := tendsto_eLpNorm_tTransform_sub_of_eventually_var hVf
    (K⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target)) I.startTime hXI_sol
    (fun t _ ↦ hY_sol t) hX_bound hY_bd
  have hXI_meas (t : ℕ) : AEMeasurable
      (tTransform (K⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target)) X_I t) P :=
    (measurable_const_add _).comp_aemeasurable ((measurable_const_smul _).comp_aemeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (hX_meas i).sub_const _ |>.aestronglyMeasurable).aemeasurable)
  have hdist : ∀ ε > 0, Tendsto (fun t : ℕ ↦ P {ω | ε ≤ dist
      (tTransform (K⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target)) X_I t ω)
      (tTransform (K⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target)) Y_f t ω)})
      atTop (𝓝 0) := by
    have hm : TendstoInMeasure P
        (fun (t : ℕ) ω ↦
          tTransform (K⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target)) X_I t ω -
          tTransform (K⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target)) Y_f t ω) atTop 0 :=
      MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
        (by simpa only [Pi.zero_apply, sub_zero] using heLp)
    intro ε hε
    refine (MeasureTheory.tendstoInMeasure_iff_dist.1 hm ε hε).congr fun t ↦ ?_
    congr 1; ext ω; simp [dist_eq_norm]
  exact MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge' hY_clt' hXI_meas hdist

/-- Exact SCM causal effect `CE^I = (I.toIntervenedVAR V).woldMean - V.woldMean` of a forcing
intervention (`02-preliminaries.tex`, Eq. `(eq:causal_effect)`). -/
theorem ForcingIntervention.scmCausalEffect_eq {p : ℕ} (V : VectorAR ι p) (hV : V.IsStable)
    (I : ForcingIntervention ι) (hVf : (I.toIntervenedVAR V).IsStable) {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Xtilde_I Xtilde utilde_I utilde : Ω' → EuclideanSpace ℝ ι}
    (hu_I_int : Integrable utilde_I P') (hu_I_mean : ∫ ω, utilde_I ω ∂P' = 0)
    (hSCM_I : (I.toIntervenedCausalEquations V.varSCM).IsSolution P' Xtilde_I utilde_I)
    (hu_int : Integrable utilde P') (hu_mean : ∫ ω, utilde ω ∂P' = 0)
    (hSCM : V.varSCM.toCausalEquations.IsSolution P' Xtilde utilde) :
    scmCausalEffect P' Xtilde_I Xtilde = (I.toIntervenedVAR V).woldMean - V.woldMean := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    I.diagScale⁻¹.toEuclideanLin.toContinuousLinearMap
  have hu_scaled_int : Integrable (fun ω ↦ I.diagScale⁻¹.toEuclideanLin (utilde_I ω)) P' :=
    L.integrable_comp hu_I_int
  have hu_scaled_mean : ∫ ω, I.diagScale⁻¹.toEuclideanLin (utilde_I ω) ∂P' = 0 := by
    change ∫ ω, L (utilde_I ω) ∂P' = 0
    rw [L.integral_comp_comm hu_I_int, hu_I_mean, map_zero]
  have hsol_scm := (I.toIntervenedCausalEquations_isSolution_iff V.varSCM).1 hSCM_I
  have heq : 1 - (I.toIntervenedSCM V.varSCM).coef = (I.toIntervenedVAR V).lagOne := by
    rw [VectorAR.lagOne_def, VectorAR.lagSum_def]
    simp only [ForcingIntervention.toIntervenedSCM_coef, ForcingIntervention.toIntervenedVAR_lag,
      VectorAR.varSCM_coef, VectorAR.lagSum_def, Matrix.mul_sum]
  have hdet_I : IsUnit (1 - (I.toIntervenedSCM V.varSCM).coef).det := by
    rw [heq]; exact hVf.isUnit_det_lagOne
  have hdet : IsUnit (1 - V.varSCM.coef).det := by
    rw [VectorAR.one_sub_varSCM_coef]; exact hV.isUnit_det_lagOne
  rw [scmCausalEffect_linearSCM hdet_I hdet hu_scaled_int hu_scaled_mean hsol_scm hu_int hu_mean
    hSCM]
  have h1 : (1 - (I.toIntervenedSCM V.varSCM).coef)⁻¹.toEuclideanLin
      (I.toIntervenedSCM V.varSCM).shift = (I.toIntervenedVAR V).woldMean := by
    rw [heq]; rfl
  have h2 : (1 - V.varSCM.coef)⁻¹.toEuclideanLin V.varSCM.shift = V.woldMean := by
    rw [VectorAR.one_sub_varSCM_coef, VectorAR.varSCM_shift, VectorAR.woldMean_def]
  rw [h1, h2]

omit [DecidableEq ι] in
private lemma integrable_tTransform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ : EuclideanSpace ℝ ι)
    (X : ℤ → Ω → EuclideanSpace ℝ ι) (t : ℕ) (hX : ∀ s : ℤ, Integrable (X s) P) :
    Integrable (tTransform μ X t) P := by
  have hsub (i : ℤ) (_ : i ∈ Finset.Icc (1 : ℤ) (t : ℤ)) :
      Integrable (fun ω ↦ X i ω - μ) P := (hX i).sub (integrable_const μ)
  have hsum : Integrable (fun ω ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (X i ω - μ)) P :=
    integrable_finsetSum _ hsub
  rw [tTransform_def]
  exact (integrable_const μ).add (hsum.smul (Real.sqrt (t : ℝ))⁻¹)

private lemma tendsto_integral_tTransform_of_eventually_var {p : ℕ} {V : VectorAR ι p}
    (hV : V.IsStable) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsIIDWhiteNoise u covU P)
    (t_I : ℤ)
    (hX_sol : ∀ t : ℤ, t_I ≤ t → ∀ᵐ ω ∂P,
      X t ω = V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X (t - ((k : ℕ) + 1 : ℤ)) ω) +
        u t ω)
    (hX_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X t) 2 P ≤ ENNReal.ofReal C) :
    Tendsto (fun t : ℕ ↦ ∫ ω, tTransform V.woldMean X t ω ∂P) atTop (𝓝 V.woldMean) := by
  obtain ⟨C, hCX⟩ := hX_bound
  let Y := V.woldSeries u
  have hu_wn := hu.isVecWhiteNoise
  have hY_sol := hV.isSolution_woldSeries hu_wn.exists_eLpNorm_le
  have hY_bd := hV.exists_eLpNorm_woldSeries_le hu_wn.exists_eLpNorm_le
  have hY_int (s : ℤ) : Integrable (Y s) P :=
    (hV.memLp_woldSeries hu_wn.exists_eLpNorm_le s).integrable one_le_two
  have hX_int (s : ℤ) : Integrable (X s) P := by
    have hmem : MemLp (X s) 2 P := (hCX s).trans_lt ENNReal.ofReal_lt_top
    exact hmem.integrable one_le_two
  have htY (t : ℕ) : ∫ ω, tTransform V.woldMean Y t ω ∂P = V.woldMean :=
    integral_tTransform_eq V.woldMean Y t (fun i _ ↦ hY_int i)
      (fun i _ ↦ hV.integral_woldSeries_eq_woldMean hu_wn i)
  have htX_int (t : ℕ) : Integrable (tTransform V.woldMean X t) P :=
    integrable_tTransform V.woldMean X t hX_int
  have htY_int (t : ℕ) : Integrable (tTransform V.woldMean Y t) P :=
    integrable_tTransform V.woldMean Y t hY_int
  have heLp2 := tendsto_eLpNorm_tTransform_sub_of_eventually_var hV V.woldMean t_I hX_sol
    (fun s _ ↦ hY_sol s) ⟨C, hCX⟩ hY_bd
  have heLp1 : Tendsto (fun t : ℕ ↦ eLpNorm (fun ω ↦ tTransform V.woldMean X t ω -
      tTransform V.woldMean Y t ω) 1 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds heLp2 (fun _ ↦ bot_le)
      fun t ↦ ?_
    have hm : AEStronglyMeasurable
        (fun ω ↦ tTransform V.woldMean X t ω - tTransform V.woldMean Y t ω) P :=
      (htX_int t).aestronglyMeasurable.sub (htY_int t).aestronglyMeasurable
    simpa only [MeasureTheory.measure_univ, ENNReal.one_rpow, mul_one] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hm
  have heLp1_real : Tendsto (fun t : ℕ ↦ (eLpNorm (fun ω ↦ tTransform V.woldMean X t ω -
      tTransform V.woldMean Y t ω) 1 P).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds heLp1_real
    (fun _ ↦ norm_nonneg _) fun t ↦ ?_
  have hdiff_int : Integrable (fun ω ↦ tTransform V.woldMean X t ω -
      tTransform V.woldMean Y t ω) P := (htX_int t).sub (htY_int t)
  have hsub_eq' : (∫ ω, tTransform V.woldMean X t ω ∂P) - V.woldMean =
      ∫ ω, (tTransform V.woldMean X t ω - tTransform V.woldMean Y t ω) ∂P := by
    rw [integral_sub (htX_int t) (htY_int t), htY t]
  rw [hsub_eq']
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  refine ENNReal.toReal_mono (memLp_one_iff_integrable.mpr hdiff_int).eLpNorm_ne_top ?_
  rw [ofReal_integral_eq_lintegral_ofReal hdiff_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _),
    eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable]
  exact le_of_eq (lintegral_congr fun ω ↦ by simp)

/-- Asymptotic causal-effect equivalence between `Z = T(X)` and the additive SCM causal effect
`CE^I` (`03-model.tex`, line 66). -/
theorem tendsto_integral_tTransform_sub_eq_scmCausalEffect_additive {p : ℕ} {V : VectorAR ι p}
    (hV : V.IsStable) (I : AdditiveIntervention ι) {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X X_I u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ}
    (hu : IsIIDWhiteNoise u covU P) (hX : V.IsSolution P X u)
    (hX_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X t) 2 P ≤ ENNReal.ofReal C)
    (hXI : I.IsIntervenedSolution V P X_I u)
    (hXI_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X_I t) 2 P ≤ ENNReal.ofReal C)
    {Xtilde_I Xtilde utilde_I utilde : Ω' → EuclideanSpace ℝ ι}
    (hu_I_int : Integrable utilde_I P') (hu_I_mean : ∫ ω, utilde_I ω ∂P' = 0)
    (hSCM_I :
      (V.varSCM.additiveIntervention I.force).toCausalEquations.IsSolution P' Xtilde_I utilde_I)
    (hu_int : Integrable utilde P') (hu_mean : ∫ ω, utilde ω ∂P' = 0)
    (hSCM : V.varSCM.toCausalEquations.IsSolution P' Xtilde utilde) :
    let μ_a := V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force)
    Tendsto (fun t : ℕ ↦ ∫ ω, (tTransform μ_a X_I t ω - tTransform V.woldMean X t ω) ∂P) atTop
      (𝓝 (scmCausalEffect P' Xtilde_I Xtilde)) := by
  let V_a : VectorAR ι p := { V with intercept := V.intercept + I.force }
  have hVa : V_a.IsStable := (V.isStable_with_intercept (V.intercept + I.force)).mpr hV
  have hVa_mean : V_a.woldMean = V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force) := by
    simp [VectorAR.woldMean_def, V_a, VectorAR.lagOne_def, VectorAR.lagSum_def]
  have hXI_sol : ∀ t : ℤ, I.startTime ≤ t → ∀ᵐ ω ∂P,
      X_I t ω = V_a.intercept + ∑ k : Fin p, (V_a.lag k).toEuclideanLin
        (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) + u t ω := fun t ht ↦ by
    filter_upwards [hXI t] with ω hω
    simp only [V_a, ht, ↓reduceIte] at hω ⊢; rw [hω]; abel
  have hlim_I := tendsto_integral_tTransform_of_eventually_var hVa hu I.startTime hXI_sol hXI_bound
  rw [hVa_mean] at hlim_I
  have hlim_0 := tendsto_integral_tTransform_of_eventually_var hV hu 0 (fun t _ ↦ hX t) hX_bound
  have hscm := I.scmCausalEffect_eq hV hu_I_int hu_I_mean hSCM_I hu_int hu_mean hSCM
  have hsub_eq : V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force) - V.woldMean =
      scmCausalEffect P' Xtilde_I Xtilde := by
    rw [hscm, VectorAR.woldMean_def, map_add]; abel
  obtain ⟨CX, hCX⟩ := hX_bound
  obtain ⟨CXI, hCXI⟩ := hXI_bound
  have hX_int (s : ℤ) : Integrable (X s) P := by
    have hmem : MemLp (X s) 2 P := (hCX s).trans_lt ENNReal.ofReal_lt_top
    exact hmem.integrable one_le_two
  have hXI_int (s : ℤ) : Integrable (X_I s) P := by
    have hmem : MemLp (X_I s) 2 P := (hCXI s).trans_lt ENNReal.ofReal_lt_top
    exact hmem.integrable one_le_two
  have ht_eq (t : ℕ) :
      ∫ ω, (tTransform (V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force)) X_I t ω -
        tTransform V.woldMean X t ω) ∂P =
      (∫ ω, tTransform (V.lagOne⁻¹.toEuclideanLin (V.intercept + I.force)) X_I t ω ∂P) -
        ∫ ω, tTransform V.woldMean X t ω ∂P :=
    integral_sub (integrable_tTransform _ X_I t hXI_int) (integrable_tTransform _ X t hX_int)
  simpa only [ht_eq, hsub_eq] using hlim_I.sub hlim_0

/-- Asymptotic causal-effect equivalence between `Z = T(X)` and the forcing SCM causal effect
`CE^I` (`03-model.tex`, line 66). -/
theorem tendsto_integral_tTransform_sub_eq_scmCausalEffect_forcing {p : ℕ} (V : VectorAR ι p)
    (hV : V.IsStable) (I : ForcingIntervention ι) (hVf : (I.toIntervenedVAR V).IsStable)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X X_I u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsIIDWhiteNoise u covU P)
    (hX : V.IsSolution P X u)
    (hX_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X t) 2 P ≤ ENNReal.ofReal C)
    (hXI : I.IsIntervenedSolution V P X_I u)
    (hXI_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X_I t) 2 P ≤ ENNReal.ofReal C)
    {Xtilde_I Xtilde utilde_I utilde : Ω' → EuclideanSpace ℝ ι}
    (hu_I_int : Integrable utilde_I P') (hu_I_mean : ∫ ω, utilde_I ω ∂P' = 0)
    (hSCM_I : (I.toIntervenedCausalEquations V.varSCM).IsSolution P' Xtilde_I utilde_I)
    (hu_int : Integrable utilde P') (hu_mean : ∫ ω, utilde ω ∂P' = 0)
    (hSCM : V.varSCM.toCausalEquations.IsSolution P' Xtilde utilde) :
    Tendsto (fun t : ℕ ↦ ∫ ω, (tTransform (I.toIntervenedVAR V).woldMean X_I t ω -
        tTransform V.woldMean X t ω) ∂P) atTop
      (𝓝 (scmCausalEffect P' Xtilde_I Xtilde)) := by
  let V_f := I.toIntervenedVAR V
  let u_f : ℤ → Ω → EuclideanSpace ℝ ι := fun t ω ↦ I.diagScale⁻¹.toEuclideanLin (u t ω)
  have hu_f := isIIDWhiteNoise_map_toEuclideanLin hu I.diagScale⁻¹
  have hL : I.diagScale⁻¹ * I.diagScale = 1 := Matrix.nonsing_inv_mul _ I.isUnit_det_diagScale
  have hXI_sol : ∀ t : ℤ, I.startTime ≤ t → ∀ᵐ ω ∂P,
      X_I t ω = V_f.intercept + ∑ k : Fin p, (V_f.lag k).toEuclideanLin
        (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) + u_f t ω := fun t ht ↦ by
    filter_upwards [hXI t] with ω hω
    simp only [ht, ↓reduceIte, hadamard_sub_right] at hω
    have hdiag_x : I.diagScale.toEuclideanLin (X_I t ω) =
        V.intercept + ∑ k : Fin p, (V.lag k).toEuclideanLin (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) +
          I.force ⊙ I.target + u t ω := by
      rw [I.diagScale_toEuclideanLin]; nth_rw 1 [hω]; abel
    calc X_I t ω = (I.diagScale⁻¹ * I.diagScale).toEuclideanLin (X_I t ω) := by
          rw [hL, toEuclideanLin_one_apply]
      _ = I.diagScale⁻¹.toEuclideanLin (I.diagScale.toEuclideanLin (X_I t ω)) :=
          toEuclideanLin_mul_apply _ _ _
      _ = V_f.intercept + ∑ k : Fin p, (V_f.lag k).toEuclideanLin
            (X_I (t - ((k : ℕ) + 1 : ℤ)) ω) + u_f t ω := by
          rw [hdiag_x]
          change I.diagScale⁻¹.toEuclideanLin _ =
            I.diagScale⁻¹.toEuclideanLin (V.intercept + I.force ⊙ I.target) +
              ∑ k : Fin p, (I.diagScale⁻¹ * V.lag k).toEuclideanLin _ +
              I.diagScale⁻¹.toEuclideanLin (u t ω)
          simp_rw [toEuclideanLin_mul_apply, map_add, map_sum]; abel
  have hlim_I :=
    tendsto_integral_tTransform_of_eventually_var hVf hu_f I.startTime hXI_sol hXI_bound
  have hlim_0 := tendsto_integral_tTransform_of_eventually_var hV hu 0 (fun t _ ↦ hX t) hX_bound
  have hscm := I.scmCausalEffect_eq V hV hVf hu_I_int hu_I_mean hSCM_I hu_int hu_mean hSCM
  obtain ⟨CX, hCX⟩ := hX_bound
  obtain ⟨CXI, hCXI⟩ := hXI_bound
  have hX_int (s : ℤ) : Integrable (X s) P := by
    have hmem : MemLp (X s) 2 P := (hCX s).trans_lt ENNReal.ofReal_lt_top
    exact hmem.integrable one_le_two
  have hXI_int (s : ℤ) : Integrable (X_I s) P := by
    have hmem : MemLp (X_I s) 2 P := (hCXI s).trans_lt ENNReal.ofReal_lt_top
    exact hmem.integrable one_le_two
  have ht_eq (t : ℕ) :
      ∫ ω, (tTransform (I.toIntervenedVAR V).woldMean X_I t ω -
        tTransform V.woldMean X t ω) ∂P =
      (∫ ω, tTransform (I.toIntervenedVAR V).woldMean X_I t ω ∂P) -
        ∫ ω, tTransform V.woldMean X t ω ∂P :=
    integral_sub (integrable_tTransform _ X_I t hXI_int) (integrable_tTransform _ X t hX_int)
  simpa only [ht_eq, hscm] using hlim_I.sub hlim_0

end InterventionalCommutation

end Papers.arxiv_2410_10502
