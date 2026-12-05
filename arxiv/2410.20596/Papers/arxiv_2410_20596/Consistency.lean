module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chu Xin Cheng, Raul Astudillo, Thomas
   Desautels, Yisong Yue, "Practical Bayesian Algorithm Execution via Posterior Sampling",
   arXiv:2410.20596 (v1), https://arxiv.org/abs/2410.20596v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20596.Defs

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.Probability.Moments.ConditionalCovariance
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.Separation.Hausdorff

/-!
# Asymptotic Posterior Concentration and Consistency of PS-BAX

This module formalizes the posterior concentration and MAP consistency theory of PS-BAX from
*Practical Bayesian Algorithm Execution via Posterior Sampling* (`arXiv:2410.20596v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20596.ae_tendsto_condVar_iSup`: almost-sure convergence of conditional
  variances `Var[Z; P | ℱ n]` along any discrete filtration to `Var[Z; P | ⨆ n, ℱ n]` for
  square-integrable random variables.
* `Papers.arxiv_2410_20596.ae_tendsto_condExp_of_condVar_tendsto_zero`: eventwise almost-sure
  convergence `P[Z | ℱ n] ω → Z ω` wherever `Var[Z; P | ℱ n] ω → 0` (Bect et al., 2019,
  Proposition 2.9).
* `Papers.arxiv_2410_20596.ae_tendsto_postVar_postStd_postMean_of_frequently_eq`: almost-sure
  vanishing of posterior variance and standard deviation and consistency of the posterior mean at
  any point selected infinitely often during PS-BAX execution.
* `Papers.arxiv_2410_20596.dataFiltrationInf`, `Papers.arxiv_2410_20596.limitSupportSet`,
  `Papers.arxiv_2410_20596.limitRestrictedFunc`,
  `Papers.arxiv_2410_20596.lemma1_limitSupportSet`: asymptotic support set `S_∞` and complete
  measurability and posterior concentration properties (`Lemma 1`).
* `Papers.arxiv_2410_20596.psBax_posterior_consistent`: Bayesian posterior concentration of
  PS-BAX for complement-independent target sets on finite domains (`Theorem 1`).
* `Papers.arxiv_2410_20596.psBax_map_estimator_consistent`: strong consistency of maximum a
  posteriori target-set estimators under PS-BAX (`Corollary 1`).

## Source correspondence

* `appendix.tex`:
  `dataFiltrationInf`, `limitSupportSet`, `limitRestrictedFunc`,
  `ae_tendsto_condExp_of_condVar_tendsto_zero`,
  `ae_tendsto_postVar_postStd_postMean_of_frequently_eq`, `lemma1_limitSupportSet`.
* `body.tex` and
  `appendix.tex`:
  `condProbInf_subset_limitSupportSet_ae_eq_one`, `psBax_posterior_consistent`.
* `body.tex`:
  `exists_psBax_map_estimator`, `psBax_map_estimator_consistent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_20596

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Conditional variance convergence along filtrations -/

section CondVarConvergence

/-- Along any discrete filtration `ℱ`, the conditional variance `Var[Z; P | ℱ n]` of a
square-integrable random variable `Z` converges almost surely to `Var[Z; P | ⨆ n, ℱ n]`. -/
theorem ae_tendsto_condVar_iSup {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ Var[Z; P | ℱ n] ω) atTop (𝓝 (Var[Z; P | ⨆ n, ℱ n] ω)) := by
  let mInf : { m : MeasurableSpace Ω // m ≤ mΩ } := ⟨⨆ n, ℱ n, iSup_le ℱ.le⟩
  let g : Ω → ℝ := Var[Z; P | mInf.1]
  let U : Ω → ℝ := P[Z | mInf.1]
  have hU_L2 : MemLp U 2 P := MemLp.condExp one_le_two hZ
  have hg_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[g | ℱ n] ω) atTop (𝓝 (g ω)) :=
    (integrable_condVar (m := mInf.1) (X := Z) (μ := P)).tendsto_ae_condExp
      (stronglyMeasurable_condVar (m := mInf.1) (X := Z) (μ := P))
  have hU_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[U | ℱ n] ω) atTop (𝓝 (U ω)) :=
    (integrable_condExp (m := mInf.1) (μ := P) (f := Z)).tendsto_ae_condExp
      stronglyMeasurable_condExp
  have hU2_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[U ^ 2 | ℱ n] ω) atTop (𝓝 ((U ^ 2) ω)) :=
    hU_L2.integrable_sq.tendsto_ae_condExp (stronglyMeasurable_condExp.pow 2)
  have hdecomp : ∀ n, P[g | ℱ n] + Var[U; P | ℱ n] =ᵐ[P] Var[Z; P | ℱ n] := fun n ↦
    condExp_condVar_add_condVar_condExp (le_iSup ℱ n) mInf.2 hZ
  have hU_var : ∀ n, Var[U; P | ℱ n] =ᵐ[P] P[U ^ 2 | ℱ n] - P[U | ℱ n] ^ 2 := fun n ↦
    condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le n) hU_L2
  filter_upwards [hg_tendsto, hU_tendsto, hU2_tendsto,
    ae_all_iff.mpr hdecomp, ae_all_iff.mpr hU_var] with ω hg hU hU2 hd hv
  have hvarU0 : Tendsto (fun n ↦ Var[U; P | ℱ n] ω) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n ↦ P[U ^ 2 | ℱ n] ω - P[U | ℱ n] ω ^ 2) atTop
        (𝓝 ((U ^ 2) ω - U ω ^ 2)) := hU2.sub (hU.pow 2)
    rw [Pi.pow_apply, sub_self] at hdiff
    exact hdiff.congr fun n ↦ by
      have hvn := hv n
      simp only [Pi.sub_apply, Pi.pow_apply] at hvn
      exact hvn.symm
  have hsum : Tendsto (fun n ↦ P[g | ℱ n] ω + Var[U; P | ℱ n] ω) atTop (𝓝 (g ω + 0)) :=
    hg.add hvarU0
  rw [add_zero] at hsum
  exact hsum.congr fun n ↦ by
    have hdn := hd n
    simp only [Pi.add_apply] at hdn
    exact hdn

/-- Eventwise conditional-variance criterion for martingale convergence: for any
square-integrable random variable `Z`, almost surely on the event where
`Var[Z; P | ℱ n] ω → 0`, the conditional expectations `P[Z | ℱ n] ω` converge to `Z ω`. -/
theorem ae_tendsto_condExp_of_condVar_tendsto_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ Var[Z; P | ℱ n] ω) atTop (𝓝 0) →
        Tendsto (fun n ↦ P[Z | ℱ n] ω) atTop (𝓝 (Z ω)) := by
  let mInf : { m : MeasurableSpace Ω // m ≤ mΩ } := ⟨⨆ n, ℱ n, iSup_le ℱ.le⟩
  let E₀ : Set Ω := {ω | Var[Z; P | mInf.1] ω = 0}
  have hE₀_mInf : MeasurableSet[mInf.1] E₀ := by
    let _ : MeasurableSpace Ω := mInf.1
    exact (stronglyMeasurable_condVar (m := mInf.1) (X := Z) (μ := P)).measurableSet_eq_fun
      stronglyMeasurable_zero
  have hdiff_sq_int : Integrable ((Z - P[Z | mInf.1]) ^ 2) P :=
    (hZ.sub (MemLp.condExp one_le_two hZ)).integrable_sq
  have hint_zero : ∫ ω in E₀, ((Z - P[Z | mInf.1]) ^ 2) ω ∂P = 0 := by
    have hset := setIntegral_condVar (hm := mInf.2) (μ := P) hdiff_sq_int hE₀_mInf
    have hlhs : ∫ ω in E₀, Var[Z; P | mInf.1] ω ∂P = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun _ hω ↦ hω
    simpa only [Pi.pow_apply, Pi.sub_apply] using hset.symm.trans hlhs
  have hae_E₀ : ∀ᵐ ω ∂P, ω ∈ E₀ → Z ω = P[Z | mInf.1] ω := by
    have hnn : 0 ≤ᵐ[P.restrict E₀] ((Z - P[Z | mInf.1]) ^ 2) :=
      ae_of_all _ fun _ ↦ sq_nonneg _
    have hae_r :=
      (setIntegral_eq_zero_iff_of_nonneg_ae hnn hdiff_sq_int.integrableOn).mp hint_zero
    filter_upwards [ae_imp_of_ae_restrict hae_r] with ω hω hmem
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hω hmem))
  filter_upwards [ae_tendsto_condVar_iSup ℱ hZ, tendsto_ae_condExp (ℱ := ℱ) Z, hae_E₀]
    with ω hvar_lim hexp_lim h_eq hvar0
  have hmem : ω ∈ E₀ := tendsto_nhds_unique hvar_lim hvar0
  rwa [← h_eq hmem] at hexp_lim

end CondVarConvergence

/-! ### 2. Infinite point selection and empirical noise averaging -/

section InfiniteSelection

private lemma stronglyMeasurable_inv_real {Ω : Type*} {m : MeasurableSpace Ω} {g : Ω → ℝ}
    (hg : StronglyMeasurable[m] g) : StronglyMeasurable[m] g⁻¹ := by
  let _ : MeasurableSpace Ω := m
  exact hg.measurable.inv.stronglyMeasurable

private noncomputable def queryCount {Ω X : Type*} (x : ℕ → Ω → X) (pt : X)
    (n : ℕ) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.range n, {ω' : Ω | x k ω' = pt}.indicator (1 : Ω → ℕ) ω

private lemma queryCount_zero {Ω X : Type*} (x : ℕ → Ω → X) (pt : X) (ω : Ω) :
    queryCount x pt 0 ω = 0 := by
  simp [queryCount]

private lemma queryCount_succ {Ω X : Type*} (x : ℕ → Ω → X) (pt : X) (n : ℕ) (ω : Ω) :
    queryCount x pt (n + 1) ω =
      queryCount x pt n ω + {ω' : Ω | x n ω' = pt}.indicator (1 : Ω → ℕ) ω :=
  Finset.sum_range_succ _ n

private lemma queryCount_mono {Ω X : Type*} (x : ℕ → Ω → X) (pt : X) (ω : Ω) :
    Monotone (fun n ↦ queryCount x pt n ω) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [queryCount_succ]
    exact Nat.le_add_right _ _

private lemma queryCount_cast_real {Ω X : Type*} (x : ℕ → Ω → X) (pt : X) (n : ℕ) (ω : Ω) :
    (queryCount x pt n ω : ℝ) =
      ∑ k ∈ Finset.range n, {ω' : Ω | x k ω' = pt}.indicator (1 : Ω → ℝ) ω := by
  simp only [queryCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : x k ω = pt <;> simp [h]

private lemma tendsto_queryCount_atTop_of_frequently {Ω X : Type*} {x : ℕ → Ω → X}
    {pt : X} {ω : Ω} (hfreq : ∃ᶠ k in atTop, x k ω = pt) :
    Tendsto (fun n ↦ queryCount x pt n ω) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  induction M with
  | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨k, hkN, hk_eq⟩ := hfreq.forall_exists_of_atTop N
    refine ⟨k + 1, fun n hn ↦ ?_⟩
    have hstep : queryCount x pt (k + 1) ω = queryCount x pt k ω + 1 := by
      rw [queryCount_succ, Set.indicator_of_mem hk_eq, Pi.one_apply]
    calc M + 1 ≤ queryCount x pt k ω + 1 := Nat.add_le_add_right (hN k hkN) 1
      _ = queryCount x pt (k + 1) ω := hstep.symm
      _ ≤ queryCount x pt n ω := queryCount_mono x pt ω hn

private noncomputable def queryObsSum {Ω X : Type*} (x : ℕ → Ω → X) (y : ℕ → Ω → ℝ)
    (pt : X) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, {ω' : Ω | x k ω' = pt}.indicator (y k) ω

private noncomputable def queryEmpMean {Ω X : Type*} (x : ℕ → Ω → X) (y : ℕ → Ω → ℝ)
    (pt : X) (n : ℕ) (ω : Ω) : ℝ :=
  (queryCount x pt n ω : ℝ)⁻¹ * queryObsSum x y pt n ω

private noncomputable def queryWeight {Ω X : Type*} (x : ℕ → Ω → X) (pt : X)
    (k : ℕ) (ω : Ω) : ℝ :=
  {ω' : Ω | x k ω' = pt}.indicator (fun ω' ↦ ((queryCount x pt k ω' : ℝ) + 1)⁻¹) ω

private lemma sum_queryWeight_sq_eq {Ω X : Type*} (x : ℕ → Ω → X) (pt : X)
    (N : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range N, queryWeight x pt k ω ^ 2 =
      ∑ m ∈ Finset.range (queryCount x pt N ω), ((m : ℝ) + 1)⁻¹ ^ 2 := by
  induction N with
  | zero => simp [queryCount_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, queryCount_succ]
    by_cases hx : x N ω = pt
    · rw [Set.indicator_of_mem hx, Pi.one_apply, show queryWeight x pt N ω =
        ((queryCount x pt N ω : ℝ) + 1)⁻¹ from Set.indicator_of_mem hx _, Finset.sum_range_succ]
    · rw [Set.indicator_of_notMem hx, add_zero, show queryWeight x pt N ω = 0 from
        Set.indicator_of_notMem hx _, zero_pow two_ne_zero, add_zero]

private lemma summable_queryWeight_sq {Ω X : Type*} (x : ℕ → Ω → X) (pt : X) (ω : Ω) :
    Summable (fun k ↦ queryWeight x pt k ω ^ 2) := by
  have hp : Summable (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ 2) := by
    have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact hs.congr fun m ↦ by
      push_cast
      rw [inv_pow, one_div]
  refine summable_of_sum_range_le (c := ∑' m : ℕ, ((m : ℝ) + 1)⁻¹ ^ 2)
    (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  rw [sum_queryWeight_sq_eq]
  exact hp.sum_le_tsum _ fun _ _ ↦ sq_nonneg _

private lemma measurable_dataFiltration_x {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) (k : ℕ) :
    Measurable[dataFiltration D0 x hx y hy (k + 1)] (x k) := by
  rw [dataFiltration_succ]
  have hcomap : Measurable[MeasurableSpace.comap (fun ω ↦ (x k ω, y k ω)) inferInstance] (x k) :=
    measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl)
  exact hcomap.mono le_sup_right le_rfl

private lemma measurable_dataFiltration_y {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) (k : ℕ) :
    Measurable[dataFiltration D0 x hx y hy (k + 1)] (y k) := by
  rw [dataFiltration_succ]
  have hcomap : Measurable[MeasurableSpace.comap (fun ω ↦ (x k ω, y k ω)) inferInstance] (y k) :=
    measurable_snd.comp (measurable_iff_comap_le.mpr le_rfl)
  exact hcomap.mono le_sup_right le_rfl

private lemma stronglyMeasurable_queryEmpMean {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) (pt : X) (n : ℕ) :
    StronglyMeasurable[dataFiltration D0 x hx y hy n] (queryEmpMean x y pt n) := by
  let ℱ := dataFiltration D0 x hx y hy
  have hset : ∀ k < n, MeasurableSet[ℱ n] {ω' : Ω | x k ω' = pt} := fun k hk ↦
    ((measurable_dataFiltration_x D0 x hx y hy k).mono
      (ℱ.mono (Nat.succ_le_of_lt hk)) le_rfl) (measurableSet_singleton pt)
  have hcnt : StronglyMeasurable[ℱ n] (fun ω ↦ (queryCount x pt n ω : ℝ)) := by
    rw [show (fun ω ↦ (queryCount x pt n ω : ℝ)) =
      ∑ k ∈ Finset.range n, {ω' : Ω | x k ω' = pt}.indicator (1 : Ω → ℝ) by
      ext ω
      rw [queryCount_cast_real, Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      stronglyMeasurable_const.indicator (hset k (Finset.mem_range.mp hk))
  have hsum : StronglyMeasurable[ℱ n] (queryObsSum x y pt n) := by
    rw [show queryObsSum x y pt n =
      ∑ k ∈ Finset.range n, {ω' : Ω | x k ω' = pt}.indicator (y k) by
      ext ω
      simp [queryObsSum, Finset.sum_apply]]
    refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    exact (((measurable_dataFiltration_y D0 x hx y hy k).mono
      (ℱ.mono (Nat.succ_le_of_lt hk_lt)) le_rfl).stronglyMeasurable).indicator (hset k hk_lt)
  exact (stronglyMeasurable_inv_real hcnt).mul hsum

private lemma stronglyAdapted_queryWeight {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    {f : Ω → X → ℝ} (hf : Measurable f)
    {fSample : ℕ → Ω → X → ℝ} (hfS : ∀ k, Measurable (fSample k))
    {x : ℕ → Ω → X} (hx : ∀ k, Measurable (x k))
    {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable (ε k)) (pt : X) :
    StronglyAdapted (oracleFiltration D0 f hf fSample hfS x hx ε hε) (queryWeight x pt) := by
  let 𝔏 := oracleFiltration D0 f hf fSample hfS x hx ε hε
  intro k
  have hset_j : ∀ j ≤ k, MeasurableSet[𝔏 k] {ω' : Ω | x j ω' = pt} := fun j hjk ↦
    ((measurable_oracleFiltration_x hf hfS hx hε j).mono (𝔏.mono hjk) le_rfl)
      (measurableSet_singleton pt)
  have hcnt : StronglyMeasurable[𝔏 k] (fun ω ↦ (queryCount x pt k ω : ℝ)) := by
    rw [show (fun ω ↦ (queryCount x pt k ω : ℝ)) =
      ∑ j ∈ Finset.range k, {ω' : Ω | x j ω' = pt}.indicator (1 : Ω → ℝ) by
      ext ω
      rw [queryCount_cast_real, Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum _ fun j hj ↦
      stronglyMeasurable_const.indicator (hset_j j (Finset.mem_range.mp hj).le)
  exact (stronglyMeasurable_inv_real (hcnt.add stronglyMeasurable_const)).indicator
    (hset_j k le_rfl)

private lemma isMartingaleDifference_psBax_noise {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X → ℝ} {O : (X → ℝ) → Set X} {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {fSample : ℕ → Ω → X → ℝ} {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    {v : ℝ≥0} {y : ℕ → Ω → ℝ}
    (hExec : IsPSBAXExecution P f O D0 fSample x ε v y) :
    IsMartingaleDifference ε
      (oracleFiltration D0 f hExec.f_meas fSample hExec.fSample_meas x hExec.x_meas
        ε hExec.ε_meas) P ∧
      (∀ n, MemLp (ε n) 2 P) ∧
      ∀ n, P[fun ω' ↦ ‖ε n ω'‖ ^ 2 |
        oracleFiltration D0 f hExec.f_meas fSample hExec.fSample_meas x hExec.x_meas
          ε hExec.ε_meas n] =ᵐ[P] fun _ ↦ (v : ℝ) := by
  let 𝔏 := oracleFiltration D0 f hExec.f_meas fSample hExec.fSample_meas x hExec.x_meas
    ε hExec.ε_meas
  have hL2 : ∀ n, MemLp (ε n) 2 P := fun n ↦
    (hExec.noise_law n).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hmean : ∀ n, ∫ ω, ε n ω ∂P = 0 := fun n ↦ by
    simpa only [id_eq, integral_id_gaussianReal] using (hExec.noise_law n).integral_eq
  have hsq : ∀ n, ∫ ω, ‖ε n ω‖ ^ 2 ∂P = (v : ℝ) := fun n ↦ by
    have hvar := (hExec.noise_law n).variance_eq
    rw [variance_id_gaussianReal, variance_eq_sub (hL2 n)] at hvar
    have hm0 : P[ε n] = 0 := hmean n
    rw [hm0, zero_pow two_ne_zero, sub_zero] at hvar
    simpa only [Real.norm_eq_abs, sq_abs, Pi.pow_apply] using hvar
  have hcond_mean : ∀ n, P[ε n | 𝔏 n] =ᵐ[P] 0 := fun n ↦ by
    let mε : { m : MeasurableSpace Ω // m ≤ mΩ } :=
      ⟨MeasurableSpace.comap (ε n) inferInstance, (hExec.ε_meas n).comap_le⟩
    have hsm : StronglyMeasurable[mε.1] (ε n) := by
      let _ : MeasurableSpace Ω := mε.1
      exact (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
    have hind := condExp_indep_eq mε.2 (𝔏.le n) hsm (hExec.noise_indep n)
    exact hind.trans (EventuallyEq.of_eq (funext fun _ ↦ hmean n))
  have hcond_sq : ∀ n, P[fun ω' ↦ ‖ε n ω'‖ ^ 2 | 𝔏 n] =ᵐ[P] fun _ ↦ (v : ℝ) := fun n ↦ by
    let mε : { m : MeasurableSpace Ω // m ≤ mΩ } :=
      ⟨MeasurableSpace.comap (ε n) inferInstance, (hExec.ε_meas n).comap_le⟩
    have hsm : StronglyMeasurable[mε.1] (fun ω' ↦ ‖ε n ω'‖ ^ 2) := by
      let _ : MeasurableSpace Ω := mε.1
      exact ((measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable.norm).pow 2
    have hind := condExp_indep_eq mε.2 (𝔏.le n) hsm (hExec.noise_indep n)
    simpa only [hsq n] using hind
  refine ⟨isMartingaleDifference_iff.mpr ⟨fun n ↦
    (measurable_oracleFiltration_noise hExec.f_meas hExec.fSample_meas
      hExec.x_meas hExec.ε_meas n).stronglyMeasurable,
    fun n ↦ (hL2 n).integrable one_le_two, hcond_mean⟩, hL2, hcond_sq⟩

private lemma ae_tendsto_queryEmpMean_of_frequently_eq {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X → ℝ} {O : (X → ℝ) → Set X} {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {fSample : ℕ → Ω → X → ℝ} {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    {v : ℝ≥0} {y : ℕ → Ω → ℝ}
    (hExec : IsPSBAXExecution P f O D0 fSample x ε v y) (pt : X) :
    ∀ᵐ ω ∂P, (∃ᶠ k in atTop, x k ω = pt) →
      Tendsto (fun n ↦ queryEmpMean x y pt n ω) atTop (𝓝 (f ω pt)) := by
  obtain ⟨hMD, hL2, hcond_sq⟩ := isMartingaleDifference_psBax_noise hExec
  have hw_adp := stronglyAdapted_queryWeight D0 hExec.f_meas hExec.fSample_meas
    hExec.x_meas hExec.ε_meas pt
  filter_upwards [hMD.ae_exists_tendsto_weightedNoiseSum_on_event hL2 hw_adp,
    ae_all_iff.mpr hcond_sq] with ω hconv hsq hfreq
  have hsum_ω : Summable (fun n ↦ queryWeight x pt n ω ^ 2 *
      P[fun ω' ↦ ‖ε n ω'‖ ^ 2 | oracleFiltration D0 f hExec.f_meas fSample hExec.fSample_meas
        x hExec.x_meas ε hExec.ε_meas n] ω) :=
    ((summable_queryWeight_sq x pt ω).mul_right (v : ℝ)).congr fun n ↦ by rw [hsq n]
  obtain ⟨s, hs⟩ := hconv hsum_ω
  have hcnt_top : Tendsto (fun n ↦ queryCount x pt n ω) atTop atTop :=
    tendsto_queryCount_atTop_of_frequently hfreq
  let b : ℕ → ℝ := fun k ↦ max 1 (queryCount x pt (k + 1) ω : ℝ)
  have hb_pos : ∀ k, 0 < b k := fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb_mono : Monotone b := fun _ _ hij ↦
    max_le_max_left 1 (Nat.cast_le.mpr (queryCount_mono x pt ω (Nat.add_le_add_right hij 1)))
  have hb_top : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_max_right 1 _)
      (tendsto_natCast_atTop_atTop.comp (hcnt_top.comp (tendsto_add_atTop_nat 1)))
  have hba_eq : ∀ k, b k • (queryWeight x pt k ω • ε k ω) =
      {ω' : Ω | x k ω' = pt}.indicator (ε k) ω := fun k ↦ by
    by_cases hxk : x k ω = pt
    · have hsucc : queryCount x pt (k + 1) ω = queryCount x pt k ω + 1 := by
        rw [queryCount_succ, Set.indicator_of_mem hxk, Pi.one_apply]
      have hbk : b k = (queryCount x pt k ω : ℝ) + 1 := by
        dsimp only [b]
        rw [hsucc, Nat.cast_add, Nat.cast_one]
        exact max_eq_right (le_add_of_nonneg_left (Nat.cast_nonneg _))
      have hwk : queryWeight x pt k ω = ((queryCount x pt k ω : ℝ) + 1)⁻¹ :=
        Set.indicator_of_mem hxk _
      have hpos : (queryCount x pt k ω : ℝ) + 1 ≠ 0 := by positivity
      rw [hbk, hwk, Set.indicator_of_mem hxk, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hpos, one_mul]
    · have hwk : queryWeight x pt k ω = 0 := Set.indicator_of_notMem hxk _
      rw [hwk, zero_smul, smul_zero, Set.indicator_of_notMem hxk]
  have hkr := Filter.tendsto_inv_smul_sum_kronecker
    (a := fun k ↦ queryWeight x pt k ω • ε k ω) hb_pos hb_mono hb_top
    (by simpa only [weightedNoiseSum_def] using hs)
  have hkr' : Tendsto (fun n ↦ (b n)⁻¹ *
      ∑ k ∈ Finset.range n, {ω' : Ω | x k ω' = pt}.indicator (ε k) ω) atTop (𝓝 0) :=
    hkr.congr fun n ↦ by
      simp only [smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hba_eq k
  have hnoise_avg : Tendsto (fun n ↦ (queryCount x pt n ω : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, {ω' : Ω | x k ω' = pt}.indicator (ε k) ω) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [norm_zero, mul_zero] using hkr'.norm.const_mul 2)
    filter_upwards [hcnt_top.eventually_ge_atTop 1] with n hn1
    let c : ℝ := (queryCount x pt n ω : ℝ)
    have hc1 : 1 ≤ c := Nat.one_le_cast.mpr hn1
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
    have hbn_le : b n ≤ 2 * c := by
      have hstep : queryCount x pt (n + 1) ω ≤ queryCount x pt n ω + 1 := by
        rw [queryCount_succ]
        by_cases h : x n ω = pt <;> simp [h]
      have hcast : (queryCount x pt (n + 1) ω : ℝ) ≤ c + 1 := by
        simpa [c] using (Nat.cast_le (α := ℝ)).mpr hstep
      exact max_le (by linarith) (by linarith)
    have hinv_le : c⁻¹ ≤ 2 * (b n)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hc_pos]
      calc (1 : ℝ) = b n * (b n)⁻¹ := (mul_inv_cancel₀ (hb_pos n).ne').symm
        _ ≤ (2 * c) * (b n)⁻¹ := mul_le_mul_of_nonneg_right hbn_le (inv_nonneg.mpr (hb_pos n).le)
        _ = 2 * (b n)⁻¹ * c := by ring
    rw [norm_mul c⁻¹ _, norm_mul (b n)⁻¹ _, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr (hb_pos n).le), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
  have hsum_decomp : ∀ n, queryObsSum x y pt n ω =
      (queryCount x pt n ω : ℝ) * f ω pt +
        ∑ k ∈ Finset.range n, {ω' : Ω | x k ω' = pt}.indicator (ε k) ω := fun n ↦ by
    rw [queryObsSum, queryCount_cast_real, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hxk : x k ω = pt <;> simp [hxk, hExec.obs_eq k ω]
  have hlim : Tendsto (fun n ↦ f ω pt + (queryCount x pt n ω : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, {ω' : Ω | x k ω' = pt}.indicator (ε k) ω) atTop
      (𝓝 (f ω pt + 0)) := tendsto_const_nhds.add hnoise_avg
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hcnt_top.eventually_ge_atTop 1] with n hn1
  have hc_ne : (queryCount x pt n ω : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (queryCount x pt n ω : ℝ) := by exact_mod_cast hn1
    linarith
  rw [queryEmpMean, hsum_decomp n, mul_add, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]

/-- At any input point `pt : X`, almost surely on the event `{ω | ∃ᶠ k in atTop, x k ω = pt}` that
`pt` is queried infinitely often during PS-BAX execution, the posterior variance `postVar` and
posterior standard deviation `postStd` vanish and the posterior mean `postMean` converges to the
true value `f ω pt`. -/
theorem ae_tendsto_postVar_postStd_postMean_of_frequently_eq {Ω X : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X → ℝ} {O : (X → ℝ) → Set X} {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {fSample : ℕ → Ω → X → ℝ} {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    {v : ℝ≥0} {y : ℕ → Ω → ℝ}
    (hExec : IsPSBAXExecution P f O D0 fSample x ε v y) (pt : X) :
    ∀ᵐ ω ∂P, (∃ᶠ k in atTop, x k ω = pt) →
      Tendsto (fun n ↦ postVar P (dataFiltration D0 x hExec.x_meas y hExec.y_meas n) f pt ω)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ postStd P (dataFiltration D0 x hExec.x_meas y hExec.y_meas n) f pt ω)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ postMean P (dataFiltration D0 x hExec.x_meas y hExec.y_meas n) f pt ω)
        atTop (𝓝 (f ω pt)) := by
  let ℱ := dataFiltration D0 x hExec.x_meas y hExec.y_meas
  let mInf : { m : MeasurableSpace Ω // m ≤ mΩ } := ⟨⨆ n, ℱ n, iSup_le ℱ.le⟩
  let Z : Ω → ℝ := fun ω ↦ f ω pt
  have hZ : MemLp Z 2 P := (hExec.prior_gp.hasGaussianLaw_eval pt).memLp_two
  let E_io : Set Ω := {ω | ∃ᶠ k in atTop, x k ω = pt}
  have hE_io_eq : E_io = ⋂ N : ℕ, ⋃ k : ℕ, {ω | x (N + k) ω = pt} := by
    ext ω
    simp only [E_io, mem_ofPred_eq, frequently_atTop, mem_iInter, mem_iUnion]
    exact ⟨fun h N ↦ by
      obtain ⟨k, hkN, hk⟩ := h N
      exact ⟨k - N, by rwa [Nat.add_sub_of_le hkN]⟩,
      fun h N ↦ by
      obtain ⟨d, hd⟩ := h N
      exact ⟨N + d, Nat.le_add_right N d, hd⟩⟩
  have hxk_mInf : ∀ j : ℕ, Measurable[mInf.1] (x j) := fun j ↦
    (measurable_dataFiltration_x D0 x hExec.x_meas y hExec.y_meas j).mono
      (le_iSup ℱ (j + 1)) le_rfl
  have hemp_mInf : ∀ n : ℕ, StronglyMeasurable[mInf.1] (queryEmpMean x y pt n) := fun n ↦
    (stronglyMeasurable_queryEmpMean D0 x hExec.x_meas y hExec.y_meas pt n).mono (le_iSup ℱ n)
  have hE_io_mInf : MeasurableSet[mInf.1] E_io := by
    let _ : MeasurableSpace Ω := mInf.1
    rw [hE_io_eq]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦
      hxk_mInf (N + k) (measurableSet_singleton pt)
  let gLim : Ω → ℝ := fun ω ↦ limUnder atTop (fun n ↦ queryEmpMean x y pt n ω)
  have hgLim_mInf : StronglyMeasurable[mInf.1] gLim := by
    let _ : MeasurableSpace Ω := mInf.1
    exact StronglyMeasurable.limUnder hemp_mInf
  have hind_eq : E_io.indicator Z =ᵐ[P] E_io.indicator gLim := by
    filter_upwards [ae_tendsto_queryEmpMean_of_frequently_eq hExec pt] with ω hω
    by_cases hmem : ω ∈ E_io
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      exact (hω hmem).limUnder_eq.symm
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hind_aesm : AEStronglyMeasurable[mInf.1] (E_io.indicator Z) P :=
    (hgLim_mInf.indicator hE_io_mInf).aestronglyMeasurable.congr hind_eq.symm
  have hZ_int : Integrable Z P := hZ.integrable one_le_two
  have hind_int : Integrable (E_io.indicator Z) P := hZ_int.indicator (mInf.2 _ hE_io_mInf)
  have hcond_self : P[E_io.indicator Z | mInf.1] =ᵐ[P] E_io.indicator Z :=
    condExp_of_aestronglyMeasurable' mInf.2 hind_aesm hind_int
  have hcond_pull : P[E_io.indicator Z | mInf.1] =ᵐ[P] E_io.indicator P[Z | mInf.1] :=
    condExp_indicator hZ_int hE_io_mInf
  have hZ_eq_on : ∀ᵐ ω ∂P, ω ∈ E_io → Z ω = P[Z | mInf.1] ω := by
    filter_upwards [hcond_self, hcond_pull] with ω h1 h2 hmem
    have heq := h1.symm.trans h2
    rwa [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at heq
  have hvar_zero_on : ∀ᵐ ω ∂P, ω ∈ E_io → Var[Z; P | mInf.1] ω = 0 := by
    have hdiff_sq_int : Integrable ((Z - P[Z | mInf.1]) ^ 2) P :=
      (hZ.sub (MemLp.condExp one_le_two hZ)).integrable_sq
    have hset := setIntegral_condVar (hm := mInf.2) (μ := P) hdiff_sq_int hE_io_mInf
    have hrhs_zero : ∫ ω in E_io, (Z ω - P[Z | mInf.1] ω) ^ 2 ∂P = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hZ_eq_on] with ω hω hmem
      simp [hω hmem]
    have hlhs_zero : ∫ ω in E_io, Var[Z; P | mInf.1] ω ∂P = 0 := hset.trans hrhs_zero
    have hnn : 0 ≤ᵐ[P.restrict E_io] Var[Z; P | mInf.1] :=
      ae_restrict_of_ae (condVar_nonneg mInf.1 Z P)
    have hae_r := (setIntegral_eq_zero_iff_of_nonneg_ae hnn
      (integrable_condVar (m := mInf.1) (X := Z) (μ := P)).integrableOn).mp hlhs_zero
    exact ae_imp_of_ae_restrict hae_r
  filter_upwards [ae_tendsto_condVar_iSup ℱ hZ,
    ae_tendsto_condExp_of_condVar_tendsto_zero ℱ hZ, hvar_zero_on]
    with ω hvar_lim hexp_of_var hvar0 hfreq
  have hv0 : Tendsto (fun n ↦ Var[Z; P | ℱ n] ω) atTop (𝓝 0) := by
    rwa [hvar0 hfreq] at hvar_lim
  have hpv0 : Tendsto (fun n ↦ postVar P (ℱ n) f pt ω) atTop (𝓝 0) :=
    hv0.congr fun n ↦ (congrFun (postVar_def P (ℱ n) f pt) ω).symm
  have hps0 : Tendsto (fun n ↦ postStd P (ℱ n) f pt ω) atTop (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hpv0
    exact hsq.congr fun n ↦ (postStd_def P (ℱ n) f pt ω).symm
  have hpm : Tendsto (fun n ↦ postMean P (ℱ n) f pt ω) atTop (𝓝 (f ω pt)) :=
    (hexp_of_var hv0).congr fun n ↦ (congrFun (postMean_def P (ℱ n) f pt) ω).symm
  exact ⟨hpv0, hps0, hpm⟩

end InfiniteSelection

/-! ### 3. Limit data filtration, asymptotic support set `S_∞`, and Lemma 1 -/

section Lemma1

/-- Minimal sub-σ-algebra `ℱ_∞ = ⨆ n, dataFiltration D0 x hx y hy n` generated by all sequential
PS-BAX observations, bundled as a sub-σ-algebra of `mΩ`. -/
noncomputable def dataFiltrationInf {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) :
    { m : MeasurableSpace Ω // m ≤ mΩ } :=
  ⟨⨆ n, dataFiltration D0 x hx y hy n, iSup_le (dataFiltration D0 x hx y hy).le⟩

/-- Underlying σ-algebra of `dataFiltrationInf`. -/
theorem dataFiltrationInf_val {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) :
    (dataFiltrationInf D0 x hx y hy).1 = ⨆ n, dataFiltration D0 x hx y hy n := by
  rfl

/-- `dataFiltrationInf` is a sub-σ-algebra of the ambient `mΩ`. -/
theorem dataFiltrationInf_le {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) :
    (dataFiltrationInf D0 x hx y hy).1 ≤ mΩ :=
  (dataFiltrationInf D0 x hx y hy).2

/-- Asymptotic support set `S_∞(ω) = {pt ∈ X | ∃ S ⊆ X, pt ∈ S ∧ P_∞(O(f) = S)(ω) > 0}`. -/
noncomputable def limitSupportSet {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (mInf : MeasurableSpace Ω) (f : Ω → X → ℝ)
    (O : (X → ℝ) → Set X) (ω : Ω) : Set X :=
  {pt : X | ∃ S : Set X, pt ∈ S ∧ 0 < condProb P mInf {ω' | O (f ω') = S} ω}

/-- Unfolding identity for `limitSupportSet`. -/
theorem limitSupportSet_def {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (mInf : MeasurableSpace Ω) (f : Ω → X → ℝ)
    (O : (X → ℝ) → Set X) (ω : Ω) :
    limitSupportSet P mInf f O ω =
      {pt : X | ∃ S : Set X, pt ∈ S ∧ 0 < condProb P mInf {ω' | O (f ω') = S} ω} := by
  rfl

/-- Membership characterization for `limitSupportSet`. -/
@[simp, grind =]
theorem mem_limitSupportSet {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {mInf : MeasurableSpace Ω} {f : Ω → X → ℝ}
    {O : (X → ℝ) → Set X} {ω : Ω} {pt : X} :
    pt ∈ limitSupportSet P mInf f O ω ↔
      ∃ S : Set X, pt ∈ S ∧ 0 < condProb P mInf {ω' | O (f ω') = S} ω := by
  rfl

/-- Explicit `ℱ_∞`-measurable version of the zero-extended restriction of `f` to
`limitSupportSet`, constructed pointwise from the limit of posterior means `postMean`. -/
noncomputable def limitRestrictedFunc {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (P : Measure Ω) (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (f : Ω → X → ℝ) (O : (X → ℝ) → Set X)
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) (ω : Ω) (pt : X) : ℝ :=
  {ω' : Ω | pt ∈ limitSupportSet P (dataFiltrationInf D0 x hx y hy).1 f O ω'}.indicator
    (fun ω' ↦ limUnder atTop
      (fun n ↦ postMean P (dataFiltration D0 x hx y hy n) f pt ω')) ω

/-- Unfolding identity for `limitRestrictedFunc`. -/
theorem limitRestrictedFunc_def {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (P : Measure Ω) (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (f : Ω → X → ℝ) (O : (X → ℝ) → Set X)
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) (ω : Ω) (pt : X) :
    limitRestrictedFunc P D0 f O x hx y hy ω pt =
      {ω' : Ω | pt ∈ limitSupportSet P (dataFiltrationInf D0 x hx y hy).1 f O ω'}.indicator
        (fun ω' ↦ limUnder atTop
          (fun n ↦ postMean P (dataFiltration D0 x hx y hy n) f pt ω')) ω := by
  rfl

/-- On a finite domain `X`, every point-membership event `{ω | pt ∈ limitSupportSet P mInf f O ω}`
is `mInf`-measurable. -/
theorem measurableSet_mem_limitSupportSet {Ω X : Type*} {mΩ : MeasurableSpace Ω} [Finite X]
    (P : Measure[mΩ] Ω) (mInf : MeasurableSpace Ω) (f : Ω → X → ℝ)
    (O : (X → ℝ) → Set X) (pt : X) :
    MeasurableSet[mInf] {ω | pt ∈ limitSupportSet P mInf f O ω} := by
  let _ : MeasurableSpace Ω := mInf
  have _ : Countable (Set X) := Finite.to_countable
  have heq : {ω | pt ∈ limitSupportSet P mInf f O ω} =
      ⋃ (S : Set X) (_ : pt ∈ S), {ω | 0 < condProb P mInf {ω' | O (f ω') = S} ω} := by
    ext ω
    simp [mem_limitSupportSet]
  rw [heq]
  refine MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦ ?_
  rw [condProb_def]
  exact stronglyMeasurable_zero.measurableSet_lt
    (@stronglyMeasurable_condExp Ω ℝ mInf mΩ P _ _ _)

/-- On a finite domain `X`, every level event `{ω | limitSupportSet P mInf f O ω = T}` is
`mInf`-measurable. -/
theorem measurableSet_limitSupportSet_eq {Ω X : Type*} {mΩ : MeasurableSpace Ω} [Finite X]
    (P : Measure[mΩ] Ω) (mInf : MeasurableSpace Ω) (f : Ω → X → ℝ)
    (O : (X → ℝ) → Set X) (T : Set X) :
    MeasurableSet[mInf] {ω | limitSupportSet P mInf f O ω = T} := by
  classical
  let _ : MeasurableSpace Ω := mInf
  have _ : Countable X := Finite.to_countable
  have heq : {ω | limitSupportSet P mInf f O ω = T} =
      ⋂ pt : X, if pt ∈ T then {ω | pt ∈ limitSupportSet P mInf f O ω}
        else {ω | pt ∈ limitSupportSet P mInf f O ω}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, Set.ext_iff, mem_iInter]
    refine ⟨fun h pt ↦ ?_, fun h pt ↦ ?_⟩
    · split_ifs with hpt
      · exact (h pt).mpr hpt
      · exact fun hm ↦ hpt ((h pt).mp hm)
    · have hpt := h pt
      by_cases hm : pt ∈ T
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hm hc] at hpt
        exact ⟨fun _ ↦ hm, fun _ ↦ hpt⟩
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hm] at hpt
        exact ⟨fun hc ↦ absurd hc hpt, fun hc ↦ absurd hc hm⟩
  rw [heq]
  refine MeasurableSet.iInter fun pt ↦ ?_
  split_ifs
  · exact measurableSet_mem_limitSupportSet P mInf f O pt
  · exact (measurableSet_mem_limitSupportSet P mInf f O pt).compl

/-- On a finite domain `X`, `limitRestrictedFunc` is `ℱ_∞`-measurable as a random function
`Ω → (X → ℝ)`. -/
theorem measurable_limitRestrictedFunc {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [Finite X] (P : Measure Ω) (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (f : Ω → X → ℝ) (O : (X → ℝ) → Set X)
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) :
    Measurable[(dataFiltrationInf D0 x hx y hy).1]
      (limitRestrictedFunc P D0 f O x hx y hy) := by
  let mInf := dataFiltrationInf D0 x hx y hy
  let ℱ := dataFiltration D0 x hx y hy
  let _ : MeasurableSpace Ω := mInf.1
  rw [measurable_pi_iff]
  intro pt
  have hlim : StronglyMeasurable[mInf.1]
      (fun ω ↦ limUnder atTop (fun n ↦ postMean P (ℱ n) f pt ω)) := by
    refine StronglyMeasurable.limUnder fun n ↦ ?_
    rw [postMean_def]
    exact (stronglyMeasurable_condExp (m := ℱ n) (m₀ := mΩ) (μ := P)).mono
      ((le_iSup ℱ n).trans (le_of_eq (@dataFiltrationInf_val Ω X mΩ _ D0 x hx y hy).symm))
  exact (hlim.indicator (measurableSet_mem_limitSupportSet P mInf.1 f O pt)).measurable

private lemma ae_frequently_sampled_of_pos_limit_condProb {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X → ℝ} {O : (X → ℝ) → Set X} {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {fSample : ℕ → Ω → X → ℝ} {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    {v : ℝ≥0} {y : ℕ → Ω → ℝ}
    (hExec : IsPSBAXExecution P f O D0 fSample x ε v y) (S : Set X) :
    ∀ᵐ ω ∂P,
      0 < condProb P (dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas).1
        {ω' | O (f ω') = S} ω →
      ∃ᶠ k in atTop, O (fSample k ω) = S := by
  let ℱ := dataFiltration D0 x hExec.x_meas y hExec.y_meas
  let 𝒢 := histFiltration D0 fSample hExec.fSample_meas x hExec.x_meas y hExec.y_meas
  let s : ℕ → Set Ω := Nat.rec ∅ fun k _ ↦ {ω | O (fSample k ω) = S}
  have hs_meas : ∀ n, MeasurableSet[𝒢 n] (s n) := by
    intro n
    cases n with
    | zero => exact @MeasurableSet.empty Ω (𝒢 0)
    | succ k =>
      change MeasurableSet[𝒢 (k + 1)] (fSample k ⁻¹' {g : X → ℝ | O g = S})
      rw [histFiltration_succ]
      have hfSk : Measurable[MeasurableSpace.comap
          (fun ω ↦ (fSample k ω, x k ω, y k ω)) inferInstance] (fSample k) :=
        measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl)
      exact (hfSk.mono le_sup_right le_rfl) (hExec.O_meas S)
  have hbc := ae_mem_limsup_atTop_iff (ℱ := 𝒢) P hs_meas
  have hpost : ∀ k, P[(s (k + 1)).indicator (1 : Ω → ℝ) | 𝒢 k] =ᵐ[P]
      condProb P (ℱ k) {ω' | O (f ω') = S} := fun k ↦ by
    simpa only [s, condProb_def] using hExec.posterior_target_eq k S
  have hmart : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ condProb P (ℱ n) {ω' | O (f ω') = S} ω) atTop
        (𝓝 (condProb P (dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas).1
          {ω' | O (f ω') = S} ω)) := by
    simpa only [condProb_def, dataFiltrationInf_val] using
      tendsto_ae_condExp (ℱ := ℱ) ({ω' : Ω | O (f ω') = S}.indicator (1 : Ω → ℝ))
  filter_upwards [hbc, ae_all_iff.mpr hpost, hmart] with ω hbc_ω hpost_ω hmart_ω hpos
  let c : ℝ := condProb P (dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas).1
    {ω' | O (f ω') = S} ω / 2
  have hc_pos : 0 < c := half_pos hpos
  have hev : ∀ᶠ k in atTop, c ≤ P[(s (k + 1)).indicator (1 : Ω → ℝ) | 𝒢 k] ω := by
    have hlt : c < condProb P (dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas).1
        {ω' | O (f ω') = S} ω := half_lt_self hpos
    filter_upwards [hmart_ω.eventually (eventually_gt_nhds hlt)] with k hk
    rw [hpost_ω k]
    exact hk.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hdiv : Tendsto
      (fun n ↦ ∑ k ∈ Finset.range n, P[(s (k + 1)).indicator (1 : Ω → ℝ) | 𝒢 k] ω)
      atTop atTop := by
    let base : ℝ := ∑ k ∈ Finset.range N, P[(s (k + 1)).indicator (1 : Ω → ℝ) | 𝒢 k] ω
    have hlin : Tendsto (fun n : ℕ ↦ base + ((n - N : ℕ) : ℝ) * c) atTop atTop := by
      have hsub : Tendsto (fun n : ℕ ↦ ((n - N : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat N)
      exact tendsto_atTop_add_const_left _ base (hsub.atTop_mul_const hc_pos)
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← Finset.sum_range_add_sum_Ico _ hn]
    have hIco : ((n - N : ℕ) : ℝ) * c ≤
        ∑ k ∈ Finset.Ico N n, P[(s (k + 1)).indicator (1 : Ω → ℝ) | 𝒢 k] ω := by
      rw [← Nat.card_Ico N n, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum (Finset.Ico N n) _ c fun k hk ↦
        hN k (Finset.mem_Ico.mp hk).1
    linarith
  have hfreq_s : ∃ᶠ n in atTop, ω ∈ s n := mem_limsup_iff_frequently_mem.mp (hbc_ω.mpr hdiv)
  rw [frequently_atTop] at hfreq_s ⊢
  intro m
  obtain ⟨n, hnm, hn_mem⟩ := hfreq_s (m + 1)
  rcases n with _ | k
  · omega
  · exact ⟨k, by omega, hn_mem⟩

/-- Almost-sure posterior standard-deviation vanishing and posterior-mean consistency on
`limitSupportSet`. -/
theorem ae_postStd_postMean_tendsto_on_limitSupportSet {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X → ℝ} {O : (X → ℝ) → Set X} {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {fSample : ℕ → Ω → X → ℝ} {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    {v : ℝ≥0} {y : ℕ → Ω → ℝ}
    (hExec : IsPSBAXExecution P f O D0 fSample x ε v y) :
    ∀ᵐ ω ∂P,
      ∀ pt ∈ limitSupportSet P (dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas).1 f O ω,
        Tendsto
          (fun n ↦ postStd P (dataFiltration D0 x hExec.x_meas y hExec.y_meas n) f pt ω)
          atTop (𝓝 0) ∧
        Tendsto
          (fun n ↦ postMean P (dataFiltration D0 x hExec.x_meas y hExec.y_meas n) f pt ω)
          atTop (𝓝 (f ω pt)) ∧
        f ω pt = limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas ω pt := by
  let ℱ := dataFiltration D0 x hExec.x_meas y hExec.y_meas
  let mInf := dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas
  have _ : Countable X := Finite.to_countable
  have _ : Countable (Set X) := Finite.to_countable
  have hZ_L2 : ∀ pt : X, MemLp (fun ω ↦ f ω pt) 2 P := fun pt ↦
    (hExec.prior_gp.hasGaussianLaw_eval pt).memLp_two
  have hstd_lim : ∀ pt : X, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ postStd P (ℱ n) f pt ω) atTop (𝓝 (postStd P mInf.1 f pt ω)) := fun pt ↦ by
    filter_upwards [ae_tendsto_condVar_iSup ℱ (hZ_L2 pt)] with ω hvar
    have hpv : Tendsto (fun n ↦ postVar P (ℱ n) f pt ω) atTop (𝓝 (postVar P mInf.1 f pt ω)) := by
      simp only [postVar_def]
      rwa [dataFiltrationInf_val]
    rw [postStd_def P mInf.1 f pt ω]
    exact ((Real.continuous_sqrt.tendsto _).comp hpv).congr fun n ↦
      (postStd_def P (ℱ n) f pt ω).symm
  have hvar_nn : ∀ pt : X, ∀ n : ℕ, ∀ᵐ ω ∂P, 0 ≤ postVar P (ℱ n) f pt ω := fun pt n ↦ by
    rw [postVar_def]
    exact condVar_nonneg (ℱ n) (fun ω ↦ f ω pt) P
  filter_upwards [ae_all_iff.mpr hstd_lim,
    ae_all_iff.mpr (fun pt ↦ ae_tendsto_postVar_postStd_postMean_of_frequently_eq hExec pt),
    ae_all_iff.mpr (fun pt ↦ ae_tendsto_condExp_of_condVar_tendsto_zero ℱ (hZ_L2 pt)),
    ae_all_iff.mpr (fun pt ↦ ae_all_iff.mpr (hvar_nn pt)),
    ae_all_iff.mpr (fun S ↦ ae_frequently_sampled_of_pos_limit_condProb hExec S)]
    with ω hstd_ω hio_ω hexp_ω hvnn_ω hsamp_ω pt hpt_mem
  obtain ⟨S, hptS, hposS⟩ := mem_limitSupportSet.mp hpt_mem
  have hfreqS : ∃ᶠ k in atTop, O (fSample k ω) = S := hsamp_ω S hposS
  have hex_z : ∃ z ∈ S, ∃ᶠ k in atTop, O (fSample k ω) = S ∧ x k ω = z := by
    by_contra hnone
    have hev_all : ∀ᶠ k in atTop, ∀ z ∈ S, ¬ (O (fSample k ω) = S ∧ x k ω = z) :=
      (Set.toFinite S).eventually_all.mpr fun z hz ↦
        not_frequently.mp fun hfz ↦ hnone ⟨z, hz, hfz⟩
    obtain ⟨k, hkS, hk_no⟩ := (hfreqS.and_eventually hev_all).exists
    have hne : (O (fSample k ω)).Nonempty := ⟨pt, hkS ▸ hptS⟩
    have hxk_mem : x k ω ∈ S := hkS ▸ hExec.x_mem_of_nonempty k ω hne
    exact hk_no (x k ω) hxk_mem ⟨hkS, rfl⟩
  obtain ⟨z, _, hfreq_z⟩ := hex_z
  have hz_std0 : Tendsto (fun n ↦ postStd P (ℱ n) f z ω) atTop (𝓝 0) :=
    (hio_ω z (hfreq_z.mono fun _ h ↦ h.2)).2.1
  have hpt_stdL : Tendsto (fun n ↦ postStd P (ℱ n) f pt ω) atTop (𝓝 (postStd P mInf.1 f pt ω)) :=
    hstd_ω pt
  have hL_le : postStd P mInf.1 f pt ω ≤ 0 := by
    by_contra hgt
    have hposL : 0 < postStd P mInf.1 f pt ω := not_le.mp hgt
    have hev1 : ∀ᶠ k in atTop, postStd P mInf.1 f pt ω / 2 < postStd P (ℱ k) f pt ω :=
      hpt_stdL.eventually (eventually_gt_nhds (half_lt_self hposL))
    have hev2 : ∀ᶠ k in atTop, postStd P (ℱ k) f z ω < postStd P mInf.1 f pt ω / 2 :=
      hz_std0.eventually (eventually_lt_nhds (half_pos hposL))
    obtain ⟨k, ⟨hkS, hkx⟩, hk1, hk2⟩ := (hfreq_z.and_eventually (hev1.and hev2)).exists
    have hmax := hExec.x_max_std k ω pt (hkS ▸ hptS)
    rw [hkx] at hmax
    linarith
  have hL_eq : postStd P mInf.1 f pt ω = 0 := le_antisymm hL_le (postStd_nonneg P mInf.1 f pt ω)
  have hpt_std0 : Tendsto (fun n ↦ postStd P (ℱ n) f pt ω) atTop (𝓝 0) := by
    rwa [hL_eq] at hpt_stdL
  have hpt_var0 : Tendsto (fun n ↦ Var[fun ω' ↦ f ω' pt; P | ℱ n] ω) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun n ↦ postStd P (ℱ n) f pt ω ^ 2) atTop (𝓝 (0 ^ 2)) :=
      hpt_std0.pow 2
    rw [zero_pow two_ne_zero] at hsq0
    refine hsq0.congr fun n ↦ ?_
    rw [postStd_def, Real.sq_sqrt (hvnn_ω pt n), postVar_def]
  have hpt_mean : Tendsto (fun n ↦ postMean P (ℱ n) f pt ω) atTop (𝓝 (f ω pt)) :=
    (hexp_ω pt hpt_var0).congr fun n ↦ (congrFun (postMean_def P (ℱ n) f pt) ω).symm
  have hf_eq : f ω pt = limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas ω pt := by
    have hmem_ω : ω ∈ {ω' : Ω |
        pt ∈ limitSupportSet P (dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas).1 f O ω'} :=
      hpt_mem
    rw [limitRestrictedFunc_def, Set.indicator_of_mem hmem_ω]
    exact hpt_mean.limUnder_eq.symm
  exact ⟨hpt_std0, hpt_mean, hf_eq⟩

/-- On a finite domain `X`, both the asymptotic support set
`S_∞ = limitSupportSet P ℱ_∞ f O` and the values and image of `f` restricted to `S_∞` are
`ℱ_∞`-measurable (realized explicitly up to a `P`-null set by the genuinely `ℱ_∞`-measurable
function `limitRestrictedFunc`), with posterior standard deviations vanishing and posterior means
converging to `f` at every point of `S_∞` almost surely. -/
theorem lemma1_limitSupportSet {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X → ℝ} {O : (X → ℝ) → Set X} {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {fSample : ℕ → Ω → X → ℝ} {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    {v : ℝ≥0} {y : ℕ → Ω → ℝ}
    (hExec : IsPSBAXExecution P f O D0 fSample x ε v y) :
    let mInfSub := dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas
    (∀ T : Set X, MeasurableSet[mInfSub.1] {ω | limitSupportSet P mInfSub.1 f O ω = T}) ∧
    Measurable[mInfSub.1] (limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas) ∧
    AEStronglyMeasurable[mInfSub.1]
      (fun ω pt ↦ {ω' : Ω | pt ∈ limitSupportSet P mInfSub.1 f O ω'}.indicator
        (fun ω' ↦ f ω' pt) ω) P ∧
    (∀ᵐ ω ∂P,
      (∀ pt ∈ limitSupportSet P mInfSub.1 f O ω,
        f ω pt = limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas ω pt) ∧
      (limitSupportSet P mInfSub.1 f O ω).image (f ω) =
        (limitSupportSet P mInfSub.1 f O ω).image
          (limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas ω)) := by
  let mInf := dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas
  change (∀ T : Set X, MeasurableSet[mInf.1] {ω | limitSupportSet P mInf.1 f O ω = T}) ∧
    Measurable[mInf.1] (limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas) ∧
    AEStronglyMeasurable[mInf.1]
      (fun ω pt ↦ {ω' : Ω | pt ∈ limitSupportSet P mInf.1 f O ω'}.indicator
        (fun ω' ↦ f ω' pt) ω) P ∧
    (∀ᵐ ω ∂P,
      (∀ pt ∈ limitSupportSet P mInf.1 f O ω,
        f ω pt = limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas ω pt) ∧
      (limitSupportSet P mInf.1 f O ω).image (f ω) =
        (limitSupportSet P mInf.1 f O ω).image
          (limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas ω))
  have hm_set : ∀ T : Set X, MeasurableSet[mInf.1] {ω | limitSupportSet P mInf.1 f O ω = T} :=
    measurableSet_limitSupportSet_eq P mInf.1 f O
  have hm_func : Measurable[mInf.1]
      (limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas) :=
    measurable_limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas
  have hae_conc := ae_postStd_postMean_tendsto_on_limitSupportSet hExec
  have hae_eq_fn : (fun ω pt ↦ {ω' : Ω | pt ∈ limitSupportSet P mInf.1 f O ω'}.indicator
      (fun ω' ↦ f ω' pt) ω) =ᵐ[P]
      limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas := by
    filter_upwards [hae_conc] with ω hω
    ext pt
    by_cases hpt : pt ∈ limitSupportSet P mInf.1 f O ω
    · have hmem_ω : ω ∈ {ω' : Ω | pt ∈ limitSupportSet P mInf.1 f O ω'} := hpt
      rw [Set.indicator_of_mem hmem_ω]
      exact (hω pt hpt).2.2
    · have hnot_ω : ω ∉ {ω' : Ω | pt ∈ limitSupportSet P mInf.1 f O ω'} := hpt
      have hnot_ω' : ω ∉ {ω' : Ω |
          pt ∈ limitSupportSet P (dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas).1 f O ω'} :=
        hpt
      rw [Set.indicator_of_notMem hnot_ω, limitRestrictedFunc_def, Set.indicator_of_notMem hnot_ω']
  have haesm : AEStronglyMeasurable[mInf.1]
      (fun ω pt ↦ {ω' : Ω | pt ∈ limitSupportSet P mInf.1 f O ω'}.indicator
        (fun ω' ↦ f ω' pt) ω) P := by
    have hsm : StronglyMeasurable[mInf.1]
        (limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas) := by
      let _ : MeasurableSpace Ω := mInf.1
      have _ : Countable X := Finite.to_countable
      exact hm_func.stronglyMeasurable
    exact hsm.aestronglyMeasurable.congr hae_eq_fn.symm
  refine ⟨hm_set, hm_func, haesm, ?_⟩
  filter_upwards [hae_conc] with ω hω
  have hpt_eq : ∀ pt ∈ limitSupportSet P mInf.1 f O ω,
      f ω pt = limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas ω pt :=
    fun pt hpt ↦ (hω pt hpt).2.2
  exact ⟨hpt_eq, Set.image_congr hpt_eq⟩

end Lemma1

/-! ### 4. Bayesian posterior concentration of PS-BAX -/

section Theorem1

private lemma ae_subset_limitSupportSet {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [Finite X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X → ℝ} {O : (X → ℝ) → Set X} {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {fSample : ℕ → Ω → X → ℝ} {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    {v : ℝ≥0} {y : ℕ → Ω → ℝ}
    (hExec : IsPSBAXExecution P f O D0 fSample x ε v y) :
    ∀ᵐ ω ∂P,
      O (f ω) ⊆
        limitSupportSet P (dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas).1 f O ω := by
  let mInf := dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas
  have _ : Countable (Set X) := Finite.to_countable
  have hpos_T : ∀ T : Set X, ∀ᵐ ω ∂P,
      O (f ω) = T → 0 < condProb P mInf.1 {ω' | O (f ω') = T} ω := fun T ↦ by
    let ET : Set Ω := {ω' | O (f ω') = T}
    have hET_meas : MeasurableSet ET := hExec.f_meas (hExec.O_meas T)
    let indET : Ω → ℝ := ET.indicator (fun _ ↦ (1 : ℝ))
    have hind_eq_one : ET.indicator (1 : Ω → ℝ) = indET := rfl
    let AT : Set Ω := {ω | condProb P mInf.1 ET ω ≤ 0}
    have hAT_mInf : MeasurableSet[mInf.1] AT := by
      let _ : MeasurableSpace Ω := mInf.1
      rw [show AT = {ω | P[ET.indicator (1 : Ω → ℝ) | mInf.1] ω ≤ 0} by
        simp only [AT, condProb_def]]
      exact (@stronglyMeasurable_condExp Ω ℝ mInf.1 mΩ P _ _ _).measurableSet_le
        stronglyMeasurable_const
    have hAT_mΩ : MeasurableSet AT := mInf.2 _ hAT_mInf
    have hind_int : Integrable indET P := (integrable_const (1 : ℝ)).indicator hET_meas
    have hset_eq : ∫ ω in AT, P[indET | mInf.1] ω ∂P = ∫ ω in AT, indET ω ∂P :=
      setIntegral_condExp mInf.2 hind_int hAT_mInf
    have hrhs_le : ∫ ω in AT, P[indET | mInf.1] ω ∂P ≤ 0 := by
      refine setIntegral_nonpos hAT_mΩ fun ω hω ↦ ?_
      have hω' : condProb P mInf.1 ET ω ≤ 0 := hω
      rwa [condProb_def, hind_eq_one] at hω'
    have hint_nn : 0 ≤ ∫ ω in AT, indET ω ∂P :=
      setIntegral_nonneg hAT_mΩ fun ω _ ↦
        Set.indicator_apply_nonneg fun _ ↦ zero_le_one
    have hint_zero : ∫ ω in AT, indET ω ∂P = 0 :=
      le_antisymm (hset_eq.symm.trans_le hrhs_le) hint_nn
    have hae_r := (setIntegral_eq_zero_iff_of_nonneg_ae (f := indET)
      (ae_of_all _ fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
      hind_int.integrableOn).mp hint_zero
    filter_upwards [ae_imp_of_ae_restrict hae_r] with ω hω hOT
    by_contra hle
    have h10 : indET ω = 0 := hω (not_lt.mp hle)
    have h1 : indET ω = 1 := Set.indicator_of_mem hOT _
    linarith
  filter_upwards [ae_all_iff.mpr hpos_T] with ω hω pt hpt
  exact mem_limitSupportSet.mpr ⟨O (f ω), hpt, hω (O (f ω)) rfl⟩

/-- Conditionally on `ℱ_∞`, the target set `O (f ω)` is almost surely contained in
`limitSupportSet`. -/
theorem condProbInf_subset_limitSupportSet_ae_eq_one {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [Finite X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X → ℝ} {O : (X → ℝ) → Set X} {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {fSample : ℕ → Ω → X → ℝ} {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    {v : ℝ≥0} {y : ℕ → Ω → ℝ}
    (hExec : IsPSBAXExecution P f O D0 fSample x ε v y) :
    let mInf := (dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas).1
    condProb P mInf {ω | O (f ω) ⊆ limitSupportSet P mInf f O ω} =ᵐ[P] 1 := by
  let mInf := dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas
  change condProb P mInf.1 {ω | O (f ω) ⊆ limitSupportSet P mInf.1 f O ω} =ᵐ[P] 1
  have hind_one : {ω : Ω | O (f ω) ⊆ limitSupportSet P mInf.1 f O ω}.indicator (1 : Ω → ℝ) =ᵐ[P]
      (1 : Ω → ℝ) := by
    filter_upwards [ae_subset_limitSupportSet hExec] with ω hsub
    exact Set.indicator_of_mem hsub _
  rw [condProb_def]
  exact (condExp_congr_ae hind_one).trans
    (by simpa only [Pi.one_def] using (condExp_const mInf.2 (1 : ℝ)).eventuallyEq)

/-- On any finite input space `X`, if the target-set operator `O` is complement-independent and
query points `x` are selected sequentially according to PS-BAX under a well-specified GP prior,
then for every candidate subset `S : Set X`, the posterior probability
`condProb P (ℱ n) {O(f) = S}` converges almost surely to the true indicator `1_{O(f) = S}`. -/
theorem psBax_posterior_consistent {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X → ℝ} {O : (X → ℝ) → Set X} {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {fSample : ℕ → Ω → X → ℝ} {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    {v : ℝ≥0} {y : ℕ → Ω → ℝ}
    (hO : IsComplementIndependent O)
    (hExec : IsPSBAXExecution P f O D0 fSample x ε v y)
    (S : Set X) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n ↦ condProb P
          (dataFiltration D0 x hExec.x_meas y hExec.y_meas n)
          {ω' | O (f ω') = S} ω)
        atTop
        (𝓝 (({ω' : Ω | O (f ω') = S}.indicator (1 : Ω → ℝ)) ω)) := by
  classical
  let ℱ := dataFiltration D0 x hExec.x_meas y hExec.y_meas
  let mInf := dataFiltrationInf D0 x hExec.x_meas y hExec.y_meas
  have _ : Countable X := Finite.to_countable
  have _ : Countable (Set X) := Finite.to_countable
  let fLim := limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas
  let sInd : Ω → X → Bool := fun ω pt ↦ decide (pt ∈ limitSupportSet P mInf.1 f O ω)
  let W : Ω → (X → Bool) × (X → ℝ) := fun ω ↦ (sInd ω, fLim ω)
  have hsInd_mInf : Measurable[mInf.1] sInd := by
    let _ : MeasurableSpace Ω := mInf.1
    rw [measurable_pi_iff]
    intro pt B _
    let Ept : Set Ω := {ω | pt ∈ limitSupportSet P mInf.1 f O ω}
    have hm : MeasurableSet Ept := measurableSet_mem_limitSupportSet P mInf.1 f O pt
    have hpre : (fun ω ↦ decide (ω ∈ Ept)) ⁻¹' B =
        (if true ∈ B then Ept else ∅) ∪ (if false ∈ B then Eptᶜ else ∅) := by
      ext ω
      by_cases hω : ω ∈ Ept
      · by_cases ht : true ∈ B <;> simp [hω, ht]
      · by_cases hf : false ∈ B <;> simp [hω, hf]
    change MeasurableSet ((fun ω ↦ decide (ω ∈ Ept)) ⁻¹' B)
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · split_ifs
      · exact hm
      · exact MeasurableSet.empty
    · split_ifs
      · exact hm.compl
      · exact MeasurableSet.empty
  have hfLim_mInf : Measurable[mInf.1] fLim :=
    measurable_limitRestrictedFunc P D0 f O x hExec.x_meas y hExec.y_meas
  have hW_mInf : Measurable[mInf.1] W := by
    let _ : MeasurableSpace Ω := mInf.1
    exact hsInd_mInf.prodMk hfLim_mInf
  have hW_mΩ : Measurable W := hW_mInf.mono mInf.2 le_rfl
  let mW : { m : MeasurableSpace Ω // m ≤ mΩ } :=
    ⟨MeasurableSpace.comap W inferInstance, hW_mΩ.comap_le⟩
  have hmW_le_mInf : mW.1 ≤ mInf.1 := measurable_iff_comap_le.mp hW_mInf
  let Compat : Set (((X → Bool) × (X → ℝ)) × (X → ℝ)) :=
    {p | (∀ pt ∈ O p.2, p.1.1 pt = true) ∧ (∀ pt : X, p.1.1 pt = true → p.2 pt = p.1.2 pt)}
  have hCompat_meas : MeasurableSet Compat := by
    have hpart1 : MeasurableSet
        {p : ((X → Bool) × (X → ℝ)) × (X → ℝ) | ∀ pt ∈ O p.2, p.1.1 pt = true} := by
      have heq1 : {p : ((X → Bool) × (X → ℝ)) × (X → ℝ) | ∀ pt ∈ O p.2, p.1.1 pt = true} =
          ⋃ T : Set X,
            ({w : (X → Bool) × (X → ℝ) | ∀ pt ∈ T, w.1 pt = true}) ×ˢ
              {g : X → ℝ | O g = T} := by
        ext ⟨w, g⟩
        simp only [mem_ofPred_eq, mem_iUnion, mem_prod]
        exact ⟨fun h ↦ ⟨O g, h, rfl⟩, fun ⟨T, hT, hOg⟩ ↦ hOg ▸ hT⟩
      rw [heq1]
      refine MeasurableSet.iUnion fun T ↦ MeasurableSet.prod ?_ (hExec.O_meas T)
      have heqT : {w : (X → Bool) × (X → ℝ) | ∀ pt ∈ T, w.1 pt = true} =
          ⋂ (pt : X) (_ : pt ∈ T), (fun w : (X → Bool) × (X → ℝ) ↦ w.1 pt) ⁻¹' {true} := by
        ext w
        simp
      rw [heqT]
      exact MeasurableSet.iInter fun pt ↦ MeasurableSet.iInter fun _ ↦
        ((measurable_pi_apply pt).comp measurable_fst) (measurableSet_singleton true)
    have hpart2 : MeasurableSet
        {p : ((X → Bool) × (X → ℝ)) × (X → ℝ) |
          ∀ pt : X, p.1.1 pt = true → p.2 pt = p.1.2 pt} := by
      have heq2 : {p : ((X → Bool) × (X → ℝ)) × (X → ℝ) |
          ∀ pt : X, p.1.1 pt = true → p.2 pt = p.1.2 pt} =
          ⋂ pt : X,
            ((fun p : ((X → Bool) × (X → ℝ)) × (X → ℝ) ↦ p.1.1 pt) ⁻¹' {false}) ∪
              {p : ((X → Bool) × (X → ℝ)) × (X → ℝ) | p.2 pt = p.1.2 pt} := by
        ext p
        simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_preimage, mem_singleton_iff]
        refine forall_congr' fun pt ↦ ?_
        cases hp : p.1.1 pt <;> simp
      rw [heq2]
      refine MeasurableSet.iInter fun pt ↦ MeasurableSet.union ?_ ?_
      · exact ((measurable_pi_apply pt).comp (measurable_fst.comp measurable_fst))
          (measurableSet_singleton false)
      · exact measurableSet_eq_fun ((measurable_pi_apply pt).comp measurable_snd)
          ((measurable_pi_apply pt).comp (measurable_snd.comp measurable_fst))
    exact hpart1.inter hpart2
  have hae_compat : ∀ᵐ ω ∂P, (W ω, f ω) ∈ Compat := by
    filter_upwards [ae_subset_limitSupportSet hExec,
      ae_postStd_postMean_tendsto_on_limitSupportSet hExec] with ω hsub hconc
    refine ⟨fun pt hpt ↦ decide_eq_true (hsub hpt), fun pt hdec ↦ ?_⟩
    exact (hconc pt (of_decide_eq_true hdec)).2.2
  let κ := condDistrib f W P
  have _ : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW_mΩ.aemeasurable).mpr inferInstance
  have hcomp_zero : ((P.map W) ⊗ₘ κ) Compatᶜ = 0 := by
    rw [compProd_map_condDistrib hW_mΩ.aemeasurable hExec.f_meas.aemeasurable,
      Measure.map_apply (hW_mΩ.prodMk hExec.f_meas) hCompat_meas.compl]
    exact ae_iff.mp hae_compat
  have hae_map_zero : ∀ᵐ w ∂(P.map W), κ w (Prod.mk w ⁻¹' Compatᶜ) = 0 := by
    rw [Measure.compProd_apply hCompat_meas.compl,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hCompat_meas.compl)] at hcomp_zero
    exact hcomp_zero
  have hae_W_zero : ∀ᵐ ω ∂P, κ (W ω) (Prod.mk (W ω) ⁻¹' Compatᶜ) = 0 :=
    ae_of_ae_map (p := fun w ↦ κ w (Prod.mk w ⁻¹' Compatᶜ) = 0)
      hW_mΩ.aemeasurable hae_map_zero
  let BS : Set (X → ℝ) := {g | O g = S}
  have hBS_meas : MeasurableSet BS := hExec.O_meas S
  have hae_zero_or_one : ∀ᵐ ω ∂P,
      (κ (W ω)).real BS = 0 ∨ (κ (W ω)).real BS = 1 := by
    filter_upwards [hae_W_zero] with ω hnull
    let μw : Measure (X → ℝ) := κ (W ω)
    have _ : IsProbabilityMeasure μw := IsMarkovKernel.isProbabilityMeasure (W ω)
    let A : Set (X → ℝ) := Prod.mk (W ω) ⁻¹' Compat
    have hA_meas : MeasurableSet A := measurable_prodMk_left hCompat_meas
    have hA_compl_zero : μw Aᶜ = 0 := hnull
    have hA_one : μw A = 1 := (prob_compl_eq_zero_iff hA_meas).mp hA_compl_zero
    obtain ⟨g₀, hg₀⟩ := nonempty_of_measure_ne_zero (hA_one ▸ one_ne_zero)
    have hA_const : ∀ g ∈ A, O g = O g₀ := fun g hg ↦ by
      refine hO.eq_of_eqOn (S := {pt | (W ω).1 pt = true}) ?_ ?_
      · rintro pt (hpt | hpt)
        · exact hg.1 pt hpt
        · exact hg₀.1 pt hpt
      · intro pt hpt
        exact (hg.2 pt hpt).trans (hg₀.2 pt hpt).symm
    by_cases hOg₀ : O g₀ = S
    · right
      have hsub : A ⊆ BS := fun g hg ↦ (hA_const g hg).trans hOg₀
      have hBS_one : κ (W ω) BS = 1 := le_antisymm prob_le_one (hA_one ▸ measure_mono hsub)
      rw [Measure.real, hBS_one, ENNReal.toReal_one]
    · left
      have hsub : BS ⊆ Aᶜ := fun g hg hgA ↦ hOg₀ ((hA_const g hgA).symm.trans hg)
      have hBS_zero : κ (W ω) BS = 0 := le_antisymm (hA_compl_zero ▸ measure_mono hsub) bot_le
      rw [Measure.real, hBS_zero, ENNReal.toReal_zero]
  let ZS : Ω → ℝ := {ω' : Ω | O (f ω') = S}.indicator (1 : Ω → ℝ)
  have hZS_meas : MeasurableSet {ω' : Ω | O (f ω') = S} := hExec.f_meas hBS_meas
  have hZS_L2 : MemLp ZS 2 P := (memLp_const (1 : ℝ)).indicator hZS_meas.nullMeasurableSet
  have hZS_sq : ZS ^ 2 = ZS := by
    ext ω
    by_cases h : O (f ω) = S <;> simp [ZS, h]
  have hcond_W : (fun ω ↦ (κ (W ω)).real BS) =ᵐ[P] P[ZS | mW.1] :=
    condDistrib_ae_eq_condExp hW_mΩ hExec.f_meas hBS_meas
  have hvar_W_zero : Var[ZS; P | mW.1] =ᵐ[P] 0 := by
    filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp mW.2 hZS_L2,
      hcond_W, hae_zero_or_one] with ω hvar hcw h01
    rw [hZS_sq] at hvar
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.zero_apply] at hvar ⊢
    rw [hvar, ← hcw]
    rcases h01 with h0 | h1
    · rw [h0]
      norm_num
    · rw [h1]
      norm_num
  have hint_mInf_le : ∫ ω, Var[ZS; P | mInf.1] ω ∂P ≤ 0 := by
    calc ∫ ω, Var[ZS; P | mInf.1] ω ∂P
        ≤ ∫ ω, Var[ZS; P | mW.1] ω ∂P := integral_condVar_anti hmW_le_mInf mInf.2 hZS_L2
      _ = 0 := by
        rw [integral_congr_ae hvar_W_zero]
        simp
  have hvar_mInf_zero : Var[ZS; P | mInf.1] =ᵐ[P] 0 := by
    have hint_eq0 : ∫ ω, Var[ZS; P | mInf.1] ω ∂P = 0 :=
      le_antisymm hint_mInf_le (integral_nonneg_of_ae (condVar_nonneg mInf.1 ZS P))
    exact (integral_eq_zero_iff_of_nonneg_ae (condVar_nonneg mInf.1 ZS P)
      (integrable_condVar (m := mInf.1) (X := ZS) (μ := P))).mp hint_eq0
  have hZS_eq_cond : ZS =ᵐ[P] P[ZS | mInf.1] :=
    (condVar_ae_eq_zero_iff mInf.2 hZS_L2).mp hvar_mInf_zero
  filter_upwards [tendsto_ae_condExp (ℱ := ℱ) ZS, hZS_eq_cond] with ω hmart h_eq
  have hmart' : Tendsto (fun n ↦ condProb P (ℱ n) {ω' | O (f ω') = S} ω) atTop
      (𝓝 (P[ZS | mInf.1] ω)) := by
    dsimp only [mInf]
    simpa only [condProb_def, dataFiltrationInf_val, ZS] using hmart
  rwa [← h_eq] at hmart'

end Theorem1

/-! ### 5. Strong consistency of MAP target-set estimators -/

section Corollary1

/-- On any finite domain `X`, a maximum a posteriori target-set estimator
`T : ℕ → Ω → Set X` maximizing `condProb P (dataFiltration ... n) {O(f) = S} ω` over all
`S : Set X` exists unconditionally. -/
theorem exists_psBax_map_estimator {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [Finite X]
    (P : Measure Ω) (f : Ω → X → ℝ) (O : (X → ℝ) → Set X)
    (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) :
    ∃ T : ℕ → Ω → Set X, ∀ n ω, ∀ S : Set X,
      condProb P (dataFiltration D0 x hx y hy n) {ω' | O (f ω') = S} ω ≤
        condProb P (dataFiltration D0 x hx y hy n) {ω' | O (f ω') = T n ω} ω := by
  have hmax : ∀ n ω, ∃ S₀ : Set X, ∀ S : Set X,
      condProb P (dataFiltration D0 x hx y hy n) {ω' | O (f ω') = S} ω ≤
        condProb P (dataFiltration D0 x hx y hy n) {ω' | O (f ω') = S₀} ω :=
    fun n ω ↦ Finite.exists_max fun S : Set X ↦
      condProb P (dataFiltration D0 x hx y hy n) {ω' | O (f ω') = S} ω
  exact ⟨fun n ω ↦ Classical.choose (hmax n ω),
    fun n ω ↦ Classical.choose_spec (hmax n ω)⟩

/-- Under the assumptions of `psBax_posterior_consistent`, any maximum a posteriori target-set
estimator sequence `T_n(ω) ∈ argmax_{S ⊆ X} P_n(O(f) = S)(ω)` equals the true target set
`O(f(ω))` for all sufficiently large `n` almost surely. -/
theorem psBax_map_estimator_consistent {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X → ℝ} {O : (X → ℝ) → Set X} {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {fSample : ℕ → Ω → X → ℝ} {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    {v : ℝ≥0} {y : ℕ → Ω → ℝ} {T : ℕ → Ω → Set X}
    (hO : IsComplementIndependent O)
    (hExec : IsPSBAXExecution P f O D0 fSample x ε v y)
    (hT : ∀ n ω, ∀ S : Set X,
      condProb P (dataFiltration D0 x hExec.x_meas y hExec.y_meas n)
        {ω' | O (f ω') = S} ω ≤
      condProb P (dataFiltration D0 x hExec.x_meas y hExec.y_meas n)
        {ω' | O (f ω') = T n ω} ω) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, T n ω = O (f ω) := by
  let ℱ := dataFiltration D0 x hExec.x_meas y hExec.y_meas
  have _ : Countable (Set X) := Finite.to_countable
  filter_upwards [ae_all_iff.mpr fun S : Set X ↦ psBax_posterior_consistent hO hExec S]
    with ω hconv
  have hmem_self : ω ∈ {ω' : Ω | O (f ω') = O (f ω)} := rfl
  have htrue_lim : Tendsto (fun n ↦ condProb P (ℱ n) {ω' | O (f ω') = O (f ω)} ω)
      atTop (𝓝 1) := by
    have hc := hconv (O (f ω))
    rwa [Set.indicator_of_mem hmem_self, Pi.one_apply] at hc
  have hev_true : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) < condProb P (ℱ n) {ω' | O (f ω') = O (f ω)} ω :=
    htrue_lim.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_univ : ∀ᶠ n in atTop, ∀ S ∈ (Set.univ : Set (Set X)), S ≠ O (f ω) →
      condProb P (ℱ n) {ω' | O (f ω') = S} ω < 1 / 2 := by
    refine (Set.toFinite (Set.univ : Set (Set X))).eventually_all.mpr fun S _ ↦ ?_
    by_cases hS : S = O (f ω)
    · exact Eventually.of_forall fun _ hne ↦ absurd hS hne
    · have hnot : ω ∉ {ω' : Ω | O (f ω') = S} := fun hm ↦ hS hm.symm
      have hfalse_lim : Tendsto (fun n ↦ condProb P (ℱ n) {ω' | O (f ω') = S} ω)
          atTop (𝓝 0) := by
        have hc := hconv S
        rwa [Set.indicator_of_notMem hnot] at hc
      filter_upwards [hfalse_lim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with _ hn _
      exact hn
  filter_upwards [hev_true, hev_univ] with n hn_true hn_other
  by_contra hne
  have hlt := hn_other (T n ω) (Set.mem_univ _) hne
  have hle := hT n ω (O (f ω))
  linarith

end Corollary1

end Papers.arxiv_2410_20596
