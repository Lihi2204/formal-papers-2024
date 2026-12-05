module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlong Du, Harsha Honnappa, "Renewal
   Processes Represented as Doubly Stochastic Poisson Processes", arXiv:2409.18362,
   https://arxiv.org/abs/2409.18362v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.ArrivalTimeChange
public import PaperLib.Probability.RandomMeasure.CoxProcess
public import PaperLib.Probability.Renewal.IntegratedTail.Laplace
public import Papers.arxiv_2409_18362.CompetingClocks
public import Papers.arxiv_2409_18362.FailureCycleSum
public import Papers.arxiv_2409_18362.IntensityCharacterization
public import Papers.arxiv_2409_18362.KingmanNecessity
public import Papers.arxiv_2409_18362.KingmanTransform
public import Papers.arxiv_2409_18362.PointProcessEquivalence
public import Papers.arxiv_2409_18362.ProductDensity

import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Main Equivalence Theorem and Stationary Residual-Time Check

This module synthesizes the main results of Xinlong Du and Harsha Honnappa, *Renewal Processes
Represented as Doubly Stochastic Poisson Processes* (`arXiv:2409.18362v1`):

* **Section 3 synthesis** (`characterization_of_stationary_dspp_intensity`,
  `stationary_dspp_binary_and_pos_of_pointProcess_eq`): combines small-interval product-density
  convergence for stationary renewal and Cox point processes (`ProductDensity.lean`) with the
  coinciding-point moment equations, binary support (`Property \ref{binary}`), positivity
  `f(0) > 0`, and memoryless on-sojourn characterization (`Property \ref{exponential}`).
* **Sections 3 & 4.2: Theorem `\ref{mainthm}`** (`sufficiency_of_laplace_eq_kingmanLST`,
  `renewal_dspp_equivalence`, together with `necessity_of_cox_eq_renewal` from
  `KingmanNecessity.lean`): proves both directions of Headline Theorem 3.1
  connecting an arbitrary renewal arrival point process
  `TauCeti.Probability.renewalArrivalMeasure W` (`W_n ~ i.i.d. F`) to a general directed Cox
  process `ProbabilityTheory.IsCoxProcess P N` driven by a nonnegative bounded a.s.
  right-continuous intensity process `Λ` without any a priori alternating or two-state restriction
  on `Λ`.
* **Section 5 remarks** (`renewal_residualTime_lst`, `stationary_dspp_residualTime_lst_deriv`,
  `stationary_dspp_residualTime_lst_split`, `equilibriumExcessLaw_randomFailureSum_lst`,
  `poisson_reduction_of_dirac_zero`): verifies the stationary residual-time Laplace–Stieltjes
  transform identity (`Eq. \ref{transform}`) via conditioning on `Λ(0) ∈ {0, lam}` together with
  the right-hand derivative `φ_F'(0)` at `0`, and confirms reduction to a homogeneous Poisson
  process when `G = Measure.dirac 0`.

## Main declarations

* `Papers.arxiv_2409_18362.characterization_of_stationary_dspp_intensity`
* `Papers.arxiv_2409_18362.stationary_dspp_binary_and_pos_of_pointProcess_eq`
* `Papers.arxiv_2409_18362.sufficiency_of_laplace_eq_kingmanLST`
* `Papers.arxiv_2409_18362.renewal_dspp_equivalence`
* `Papers.arxiv_2409_18362.renewal_residualTime_lst`,
  `stationary_dspp_residualTime_lst_deriv`, `stationary_dspp_residualTime_lst_split`,
  `equilibriumExcessLaw_randomFailureSum_lst`, `poisson_reduction_of_dirac_zero`

## Source correspondence

* Section 3 (`Property \ref{binary}`, `Property \ref{exponential}`, `Theorem \ref{mainthm}`) of
  `main.tex`: `characterization_of_stationary_dspp_intensity`,
  `stationary_dspp_binary_and_pos_of_pointProcess_eq`, `necessity_of_cox_eq_renewal`,
  `renewal_dspp_equivalence`.
* Section 4.2 of `main.tex`:
  `sufficiency_of_laplace_eq_kingmanLST`, `renewal_dspp_equivalence`.
* Section 5 (`\label{transform}`, `G = δ_0` Poisson reduction) of
  `main.tex`: `renewal_residualTime_lst`,
  `stationary_dspp_residualTime_lst_deriv`, `stationary_dspp_residualTime_lst_split`,
  `equilibriumExcessLaw_randomFailureSum_lst`, `poisson_reduction_of_dirac_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

abbrev integratedTailMeasure := PaperLib.MeasureTheory.Measure.integratedTailMeasure

end MeasureTheory.Measure

namespace Papers.arxiv_2409_18362

/-! ### Section 3 synthesis: binary intensity and exponential on-sojourns -/

section Section3Synthesis

/-- Combined Section 3 characterization (`Property \ref{binary}` and `Property \ref{exponential}`):
if a bounded measurable intensity process `Λ` matches the stationary renewal product densities along
`bisectionSeq` (for all `1 ≤ n`) and its on-state sojourn time `U` has a memoryless survival
function, then:
1. `Λ(t) ∈ {0, f(0)}` almost surely with `lam := f(0) > 0`, and
2. `U` is exponentially distributed with a unique rate `k > 0`. -/
theorem characterization_of_stationary_dspp_intensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : ℝ → Ω → ℝ}
    (hΛ_meas : Measurable (Function.uncurry Λ))
    {M : ℝ} (hM : 0 ≤ M) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ M)
    {μ : ℝ} (hμ : 0 < μ) {f : ℝ → ℝ} (hf : ContinuousWithinAt f (Set.Ici 0) 0) {t : ℝ}
    (hΛ_rc : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici t) t)
    (hΛ_int : ∀ {n : ℕ} (ts : Fin n → ℝ) (ω : Ω) (j : ℕ) (i : Fin (n - 1)),
      IntegrableOn (fun s ↦ Λ s ω)
        (Set.Ioc (bisectionSeq t ts j ⟨i.1, by omega⟩) (bisectionSeq t ts j ⟨i.1 + 1, by omega⟩))
        volume)
    (hcoinc : ∀ {n : ℕ}, 1 ≤ n → ∀ (ts : Fin n → ℝ), (∀ i, t < ts i) → StrictMono ts → ∀ j : ℕ,
      renewalProductDensity μ f (bisectionSeq t ts j) =
        dsppProductDensity P Λ (bisectionSeq t ts j))
    {U : Ω → ℝ≥0} (hU : Measurable U)
    (hS : IsMemorylessSurvival (fun s : ℝ ↦ P.real {ω | s < (U ω : ℝ)})) :
    0 < f 0 ∧
      (∀ᵐ ω ∂P, Λ t ω = 0 ∨ Λ t ω = f 0) ∧
      ∃! k : ℝ, 0 < k ∧
        HasLaw (fun ω ↦ (U ω : ℝ)) (expMeasure k) P ∧
        HasLaw U (TauCeti.Probability.nnrealExpMeasure k) P := by
  have hmom := moment_matching_of_coinciding_densities hΛ_meas hM hΛ_nonneg hΛ_le hf hΛ_rc
    hΛ_int hcoinc
  have hΛt_meas : Measurable (Λ t) := hΛ_meas.comp (measurable_const.prodMk measurable_id)
  have hbd : ∀ m : ℕ, Integrable (fun ω ↦ (Λ t ω) ^ m) P := fun m ↦
    Integrable.of_bound (hΛt_meas.pow_const m).aestronglyMeasurable (M ^ m)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (hΛ_nonneg t ω) m)]
        exact pow_le_pow_left₀ (hΛ_nonneg t ω) (hΛ_le t ω) m)
  have h4 := integral_sq_mul_sub_sq_eq_zero (hbd 2) (hbd 3) (hbd 4)
    (by simpa using hmom 2 (by omega))
    (by simpa using hmom 3 (by omega))
    (by simpa using hmom 4 (by omega))
  have hint4 : Integrable (fun ω ↦ (Λ t ω) ^ 2 * (Λ t ω - f 0) ^ 2) P :=
    Integrable.of_bound
      ((hΛt_meas.pow_const 2).mul
        ((hΛt_meas.sub measurable_const).pow_const 2)).aestronglyMeasurable
      (M ^ 2 * (M + |f 0|) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have h1 : (Λ t ω) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hΛ_nonneg t ω) (hΛ_le t ω) 2
        have h2 : |Λ t ω - f 0| ≤ M + |f 0| := by
          calc |Λ t ω - f 0| ≤ |Λ t ω| + |f 0| := abs_sub _ _
            _ = Λ t ω + |f 0| := by rw [abs_of_nonneg (hΛ_nonneg t ω)]
            _ ≤ M + |f 0| := by linarith [hΛ_le t ω]
        have h3 : (Λ t ω - f 0) ^ 2 ≤ (M + |f 0|) ^ 2 := by
          rw [← sq_abs (Λ t ω - f 0)]
          exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        exact mul_le_mul h1 h3 (sq_nonneg _) (sq_nonneg M))
  have hbin := ae_mem_zero_or_density_zero hint4 h4
  have hf0_pos := density_zero_pos_of_moment_matching hμ (ae_of_all _ (hΛ_nonneg t)) hbin
    (by simpa using hmom 1 le_rfl)
  exact ⟨hf0_pos, hbin, hasLaw_of_isMemorylessSurvival hU hS⟩

/-- Point-process-level Section 3 binary intensity theorem (`Property \ref{binary}` directly from
point-process equality without an external `hcoinc` assumption): if a directed Cox process
`IsCoxProcess P N` (with bounded nonnegative a.s. right-continuous intensity `Λ`) has the same
point-process distribution as a stationary renewal process `delayedRenewalMeasure Y₀ W` whose
inter-arrival density `f` is continuous on `[0, ∞)`, then `0 < f 0` and
`Λ (t : ℝ) ω ∈ {0, f 0}` for `P`-almost every `ω` at every time `t : ℝ≥0`. -/
theorem stationary_dspp_binary_and_pos_of_pointProcess_eq
    {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P : Measure Ω} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {N : Ω → Measure ℝ≥0} {Λ : ℝ → Ω → ℝ}
    (hΛ_meas : Measurable (Function.uncurry Λ))
    {M : ℝ} (hM : 0 ≤ M) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ M)
    (hCox : IsCoxProcess P N
      (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_neg : ∀ y < 0, f y = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hF_prob : IsProbabilityMeasure (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
    (hmean_int : Integrable (fun y : ℝ ↦ y)
      (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)))
    {Y₀ : Ω₁ → ℝ≥0} (hY₀_meas : Measurable Y₀)
    (hY₀_law : HasLaw (fun ω ↦ (Y₀ ω : ℝ))
      (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)).integratedTailMeasure P₁)
    {W : ℕ → Ω₁ → ℝ≥0} (hW_meas : ∀ m, Measurable (W m)) (hW_indep : iIndepFun W P₁)
    (hW_law : ∀ m, HasLaw (W m)
      ((volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y)).map Real.toNNReal) P₁)
    (hYW_indep : IndepFun Y₀ (fun ω m ↦ W m ω) P₁)
    (hmap_eq : P.map N = P₁.map (delayedRenewalMeasure Y₀ W))
    (hΛ_rc_all : ∀ u : ℝ≥0, ∀ᵐ ω ∂P,
      ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici (u : ℝ)) (u : ℝ))
    (t : ℝ≥0) :
    0 < f 0 ∧ ∀ᵐ ω ∂P, Λ (t : ℝ) ω = 0 ∨ Λ (t : ℝ) ω = f 0 := by
  let _ := hCox.isProbabilityMeasure
  let μ : ℝ := ∫ y : ℝ, y ∂(volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (f y))
  have hμ_pos : 0 < μ := (pdf_measure_basic hf_meas hf_neg hF_prob hmean_int).2.2.2.2
  have hf0_cont : ContinuousWithinAt f (Set.Ici 0) 0 := hf_cont 0 (Set.mem_Ici.mpr le_rfl)
  have hΛ_int : ∀ {n : ℕ} (ts : Fin n → ℝ) (ω : Ω) (j : ℕ) (i : Fin (n - 1)),
      IntegrableOn (fun s ↦ Λ s ω)
        (Set.Ioc (bisectionSeq (t : ℝ) ts j ⟨i.1, by omega⟩)
          (bisectionSeq (t : ℝ) ts j ⟨i.1 + 1, by omega⟩)) volume := by
    intro n ts ω j i
    let a := bisectionSeq (t : ℝ) ts j ⟨i.1, by omega⟩
    let b := bisectionSeq (t : ℝ) ts j ⟨i.1 + 1, by omega⟩
    let _ : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const M).mono'
      ((hΛ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hΛ_nonneg s ω)]
    exact hΛ_le s ω
  have hcoinc : ∀ {n : ℕ}, 1 ≤ n → ∀ (ts : Fin n → ℝ), (∀ i, (t : ℝ) < ts i) →
      StrictMono ts → ∀ j : ℕ,
      renewalProductDensity μ f (bisectionSeq (t : ℝ) ts j) =
        dsppProductDensity P Λ (bisectionSeq (t : ℝ) ts j) := by
    intro n hn ts ht0 hts j
    let x : Fin n → ℝ≥0 := fun i ↦ Real.toNNReal (bisectionSeq (t : ℝ) ts j i)
    have hx_coe : ∀ i : Fin n, (x i : ℝ) = bisectionSeq (t : ℝ) ts j i := fun i ↦
      Real.coe_toNNReal _ (t.coe_nonneg.trans (bisectionSeq_gt_of_gt (ht0 i) j).le)
    have hx_fun : (fun i : Fin n ↦ (x i : ℝ)) = bisectionSeq (t : ℝ) ts j := funext hx_coe
    have hx_mono : StrictMono x := fun i₁ i₂ hlt ↦ by
      rw [← NNReal.coe_lt_coe, hx_coe i₁, hx_coe i₂]
      exact bisectionSeq_strictMono (t : ℝ) hts j hlt
    rw [← hx_fun]
    exact coinciding_densities_of_cox_eq_stationaryRenewal hΛ_meas hM hΛ_nonneg hΛ_le hCox
      hf_meas hf_nonneg hf_neg hf_cont hF_prob hmean_int hY₀_meas hY₀_law hW_meas hW_indep
      hW_law hYW_indep hmap_eq hn hx_mono (fun i ↦ hΛ_rc_all (x i))
  have hmom := moment_matching_of_coinciding_densities hΛ_meas hM hΛ_nonneg hΛ_le hf0_cont
    (hΛ_rc_all t) hΛ_int hcoinc
  have hΛt_meas : Measurable (Λ (t : ℝ)) :=
    hΛ_meas.comp (measurable_const.prodMk measurable_id)
  have hbd : ∀ m : ℕ, Integrable (fun ω ↦ (Λ (t : ℝ) ω) ^ m) P := fun m ↦
    Integrable.of_bound (hΛt_meas.pow_const m).aestronglyMeasurable (M ^ m)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (hΛ_nonneg (t : ℝ) ω) m)]
        exact pow_le_pow_left₀ (hΛ_nonneg (t : ℝ) ω) (hΛ_le (t : ℝ) ω) m)
  have h4 := integral_sq_mul_sub_sq_eq_zero (hbd 2) (hbd 3) (hbd 4)
    (by simpa using hmom 2 (by omega))
    (by simpa using hmom 3 (by omega))
    (by simpa using hmom 4 (by omega))
  have hint4 : Integrable (fun ω ↦ (Λ (t : ℝ) ω) ^ 2 * (Λ (t : ℝ) ω - f 0) ^ 2) P :=
    Integrable.of_bound
      ((hΛt_meas.pow_const 2).mul
        ((hΛt_meas.sub measurable_const).pow_const 2)).aestronglyMeasurable
      (M ^ 2 * (M + |f 0|) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have h1 : (Λ (t : ℝ) ω) ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (hΛ_nonneg (t : ℝ) ω) (hΛ_le (t : ℝ) ω) 2
        have h2 : |Λ (t : ℝ) ω - f 0| ≤ M + |f 0| := by
          calc |Λ (t : ℝ) ω - f 0| ≤ |Λ (t : ℝ) ω| + |f 0| := abs_sub _ _
            _ = Λ (t : ℝ) ω + |f 0| := by rw [abs_of_nonneg (hΛ_nonneg (t : ℝ) ω)]
            _ ≤ M + |f 0| := by linarith [hΛ_le (t : ℝ) ω]
        have h3 : (Λ (t : ℝ) ω - f 0) ^ 2 ≤ (M + |f 0|) ^ 2 := by
          rw [← sq_abs (Λ (t : ℝ) ω - f 0)]
          exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        exact mul_le_mul h1 h3 (sq_nonneg _) (sq_nonneg M))
  have hbin := ae_mem_zero_or_density_zero hint4 h4
  have hf0_pos := density_zero_pos_of_moment_matching hμ_pos (ae_of_all _ (hΛ_nonneg (t : ℝ)))
    hbin (by simpa using hmom 1 le_rfl)
  exact ⟨hf0_pos, hbin⟩

end Section3Synthesis

/-! ### Section 4.2 & Theorem `\ref{mainthm}`: Main equivalence theorem -/

section MainEquivalenceTheorem

private lemma map_nnrealExpMeasure_coe (r : ℝ) :
    (TauCeti.Probability.nnrealExpMeasure r).map NNReal.toReal = expMeasure r := by
  rw [TauCeti.Probability.nnrealExpMeasure_def, Measure.map_map (by fun_prop)
    measurable_real_toNNReal]
  have hae : (fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) =ᵐ[expMeasure r] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
    exact Real.coe_toNNReal x hx.le
  have hcomp : NNReal.toReal ∘ Real.toNNReal = fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ) := rfl
  rw [hcomp, Measure.map_congr hae, Measure.map_id]

/-- Section 4.2 sufficiency (`Theorem \ref{mainthm}` reverse direction): if a probability
distribution `F` on `ℝ≥0` has Laplace–Stieltjes transform `kingmanLST lam k G θ` for all `θ ≥ 0`
(with `lam > 0`, `k > 0`, and probability measure `G` on `ℝ≥0`), then `F` coincides identically
with `randomFailureLaw lam k G`, so the renewal process with inter-arrival distribution `F` has the
same point-process law as the renewal process generated by the alternating two-state DSPP. -/
theorem sufficiency_of_laplace_eq_kingmanLST {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {F G : Measure ℝ≥0} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hLST : ∀ θ : ℝ, 0 ≤ θ →
      ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂F = kingmanLST lam k G θ) :
    F = randomFailureLaw lam k G := by
  let _ : IsProbabilityMeasure (randomFailureLaw lam k G) :=
    isProbabilityMeasure_randomFailureLaw hlam hk G
  refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun θ hθ ↦ ?_
  rw [hLST θ hθ, integral_exp_randomFailureLaw hlam hk hθ]

/-- Main Equivalence Theorem (`Theorem \ref{mainthm}` of `main.tex`): a probability distribution
`F` on `ℝ≥0` is the inter-arrival time distribution of a renewal point process
`TauCeti.Probability.renewalArrivalMeasure W` equal in point-process distribution to a general
doubly stochastic Poisson process `ProbabilityTheory.IsCoxProcess P N` driven by a nonnegative
bounded almost surely right-continuous intensity process `Λ` if and only if there exist `lam > 0`,
`k > 0`, and a probability measure `G` on `ℝ≥0` such that the Laplace–Stieltjes transform of `F`
equals `kingmanLST lam k G θ` for all `θ ≥ 0`. (That any such DSPP automatically satisfies
`Property \ref{binary}`, `Property \ref{exponential}`, `F = randomFailureLaw lam k G`, and
directing-measure equivalence with `altDirectingMeasure lam U V` is established in
`necessity_of_cox_eq_renewal`.) -/
theorem renewal_dspp_equivalence.{u} (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → Measure ℝ≥0) (Λ : ℝ → Ω → ℝ) (M : ℝ),
      0 < M ∧
      Measurable (Function.uncurry Λ) ∧
      (∀ s ω, 0 ≤ Λ s ω) ∧
      (∀ s ω, Λ s ω ≤ M) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici (t : ℝ)) (t : ℝ)) ∧
      IsCoxProcess P N
        (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)) ∧
      ∀ {Ω₁ : Type u} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
        {W : ℕ → Ω₁ → ℝ≥0},
        (∀ n, Measurable (W n)) → iIndepFun W P₁ → (∀ n, HasLaw (W n) F P₁) →
        P.map N = P₁.map (TauCeti.Probability.renewalArrivalMeasure W)) ↔
    (∃ (lam k : ℝ) (G : Measure ℝ≥0),
      0 < lam ∧ 0 < k ∧ IsProbabilityMeasure G ∧
        ∀ θ : ℝ, 0 ≤ θ →
          ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂F = kingmanLST lam k G θ) := by
  constructor
  · rintro ⟨Ω, mΩ, P, hP, N, Λ, M, hM, hΛ_meas, hΛ_nonneg, hΛ_le, hΛ_rc, hCox, hmap_all⟩
    let P_seq : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ F
    let Ω_u : Type u := ULift.{u} (ℕ → ℝ≥0)
    let _ : MeasurableSpace Ω_u := MeasurableSpace.comap ULift.down inferInstance
    have hm_down : Measurable (ULift.down : Ω_u → (ℕ → ℝ≥0)) :=
      measurable_iff_comap_le.mpr le_rfl
    have hm_up : Measurable (ULift.up : (ℕ → ℝ≥0) → Ω_u) :=
      measurable_iff_comap_le.mpr (by
        change MeasurableSpace.comap ULift.up (MeasurableSpace.comap ULift.down _) ≤ _
        rw [MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_id.le)
    let P_u : Measure Ω_u := P_seq.map ULift.up
    let _ : IsProbabilityMeasure P_u :=
      ⟨by rw [Measure.map_apply hm_up MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hP_down : P_u.map ULift.down = P_seq := by
      dsimp only [P_u]
      rw [Measure.map_map hm_down hm_up]
      exact Measure.map_id
    let W_u : ℕ → Ω_u → ℝ≥0 := fun n ω ↦ ω.down n
    have hWu_meas : ∀ n, Measurable (W_u n) := fun n ↦ (measurable_pi_apply n).comp hm_down
    have hWu_law : ∀ n, HasLaw (W_u n) F P_u := fun n ↦ by
      refine ⟨(hWu_meas n).aemeasurable, ?_⟩
      have hcomp : W_u n = (fun w : ℕ → ℝ≥0 ↦ w n) ∘ ULift.down := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply n) hm_down, hP_down]
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ F) n).map_eq
    have hWu_indep : iIndepFun W_u P_u := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map hWu_meas]
      have hfun : (fun (ω : Ω_u) (n : ℕ) ↦ W_u n ω) = ULift.down := rfl
      rw [hfun, hP_down]
      exact congrArg Measure.infinitePi (funext fun n ↦ (hWu_law n).map_eq.symm)
    obtain ⟨lam, k, G, hlam, hk, hG, _, _, _, _, hLST, _, _⟩ :=
      necessity_of_cox_eq_renewal.{0, u, 0} hΛ_meas hM hΛ_nonneg hΛ_le hΛ_rc hCox
        hWu_meas hWu_indep hWu_law (hmap_all hWu_meas hWu_indep hWu_law)
    exact ⟨lam, k, G, hlam, hk, hG, hLST⟩
  · rintro ⟨lam, k, G, hlam, hk, hG, hLST⟩
    let _ : IsProbabilityMeasure G := hG
    have hF : F = randomFailureLaw lam k G := sufficiency_of_laplace_eq_kingmanLST hlam hk hLST
    obtain ⟨Ω, mΩ, P, hP, N, U, V, hU_meas, hU_indep, hU_law, hV_meas, hV_indep, hV_law,
      hUV, hrc, hCox⟩ := exists_global_alternating_dspp hlam hk G
    let Λ : ℝ → Ω → ℝ := fun s ω ↦
      if s < 0 then 0
      else altIntensityPath lam (fun n ↦ U n ω) (fun n ↦ V n ω) (Real.toNNReal s)
    have hΛ_meas : Measurable (Function.uncurry Λ) := by
      have heq : Function.uncurry Λ = fun p : ℝ × Ω ↦
          if p.1 < 0 then 0
          else altIntensityPath lam (fun n ↦ U n p.2) (fun n ↦ V n p.2) (Real.toNNReal p.1) := rfl
      rw [heq]
      refine Measurable.ite (measurableSet_Iio.preimage measurable_fst) measurable_const ?_
      exact (measurable_altIntensityPath lam hU_meas hV_meas).comp
        ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
    have hΛ_nn : ∀ s ω, 0 ≤ Λ s ω := fun s ω ↦ by
      dsimp only [Λ]
      split_ifs
      · exact le_rfl
      · rcases altIntensityPath_mem_zero_or_lam lam (fun n ↦ U n ω) (fun n ↦ V n ω)
          (Real.toNNReal s) with h0 | h1
        · rw [h0]
        · rw [h1]; exact hlam.le
    have hΛ_le : ∀ s ω, Λ s ω ≤ lam := fun s ω ↦ by
      dsimp only [Λ]
      split_ifs
      · exact hlam.le
      · exact altIntensityPath_le hlam.le _ _ _
    have hΛ_rc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici (t : ℝ)) (t : ℝ) := by
      filter_upwards [hrc] with ω hω t
      have htoNN : ContinuousWithinAt Real.toNNReal (Set.Ici (t : ℝ)) (t : ℝ) := by
        rw [Metric.continuousWithinAt_iff]
        refine fun ε hε ↦ ⟨ε, hε, fun s hs hdist ↦ ?_⟩
        change dist (Real.toNNReal s : ℝ) (Real.toNNReal (t : ℝ) : ℝ) < ε
        rw [Real.coe_toNNReal s (t.coe_nonneg.trans hs), Real.toNNReal_coe]
        exact hdist
      have hmaps : Set.MapsTo Real.toNNReal (Set.Ici (t : ℝ)) (Set.Ici t) := fun s hs ↦ by
        rw [Set.mem_Ici, ← NNReal.coe_le_coe, Real.coe_toNNReal s (t.coe_nonneg.trans hs)]
        exact hs
      have hpt : ContinuousWithinAt (altIntensityPath lam (fun n ↦ U n ω) (fun n ↦ V n ω))
          (Set.Ici t) (Real.toNNReal (t : ℝ)) := by
        simpa [Real.toNNReal_coe] using hω t
      refine (hpt.comp htoNN hmaps).congr (fun s hs ↦ ?_) ?_
      · dsimp only [Λ]; rw [ite_eq_right (not_lt.mpr (t.coe_nonneg.trans hs))]; rfl
      · dsimp only [Λ]; rw [ite_eq_right (not_lt.mpr t.coe_nonneg)]; rfl
    have hdir_eq : (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω))
        = fun ω ↦ altDirectingMeasure lam (fun n ↦ U n ω) (fun n ↦ V n ω) := by
      ext ω : 1
      rw [altDirectingMeasure_def]
      congr 1
      ext t
      dsimp only [Λ]
      rw [ite_eq_right (not_lt.mpr t.coe_nonneg), Real.toNNReal_coe]
    have hCox_Λ : IsCoxProcess P N
        (fun ω ↦ TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (Λ (t : ℝ) ω)) := by
      rwa [hdir_eq]
    refine ⟨Ω, mΩ, P, hP, N, Λ, lam, hlam, hΛ_meas, hΛ_nn, hΛ_le, hΛ_rc, hCox_Λ, ?_⟩
    intro Ω₁ _ P₁ _ W hW_meas hW_indep hW_law
    exact cox_alternating_eq_of_isCoxProcess hlam hk hCox hU_meas hU_indep hU_law
      hV_meas hV_indep hV_law hUV rfl hW_meas hW_indep (fun n ↦ by rw [← hF]; exact hW_law n)

end MainEquivalenceTheorem

/-! ### Section 5: Stationary residual-time LST identity and Poisson reduction -/

section ResidualTimeAndPoissonReduction

/-- Eq. `\ref{transform}` of `main.tex`: for a Borel probability distribution `F_real` on `ℝ`
supported on `[0, ∞)` (`F_real (Set.Iio 0) = 0`) with strictly positive finite mean
`μ_F = ∫ x, x ∂F_real > 0`, the Laplace–Stieltjes transform of the stationary renewal residual
time (`F_real.integratedTailMeasure`) at `θ > 0` is `(1 - φ_F(θ)) / (θ * μ_F)`. -/
theorem renewal_residualTime_lst {F_real : Measure ℝ} [IsProbabilityMeasure F_real]
    (hneg : F_real (Set.Iio 0) = 0) (hmean_pos : 0 < ∫ x : ℝ, x ∂F_real)
    {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, Real.exp (-θ * x) ∂F_real.integratedTailMeasure =
      (1 - ∫ x : ℝ, Real.exp (-θ * x) ∂F_real) / (θ * ∫ x : ℝ, x ∂F_real) :=
  F_real.integral_exp_integratedTailMeasure hneg hmean_pos hθ

/-- Section 5 derivative-form residual-time algebraic identity (lines 157–158 of `main.tex`):
for any probability measure `G` with finite first moment (`Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) G`),
`dphiG0 = -∫ z, z dG` and `dphiF0 = -(1 - k * dphiG0) / lam` is the right-hand derivative
`φ_F'(0)` of `kingmanLST lam k G` at `0`, and the stationary DSPP mixture transform
`(k * (1 - φ_G(θ)) * φ_F(θ) + θ * φ_F(θ)) / (θ * (1 - k * φ_G'(0)))` equals
`(1 - φ_F(θ)) / (-θ * φ_F'(0))` for all `θ > 0` (including when `φ_G'(0) = 0`). -/
theorem stationary_dspp_residualTime_lst_deriv {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] (hG_int : Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) G)
    {θ : ℝ} (hθ : 0 < θ) :
    let phiF : ℝ := kingmanLST lam k G θ
    let phiG : ℝ := ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G
    let dphiG0 : ℝ := -(∫ z : ℝ≥0, (z : ℝ) ∂G)
    let dphiF0 : ℝ := -(1 - k * dphiG0) / lam
    HasDerivWithinAt (kingmanLST lam k G) dphiF0 (Set.Ici 0) 0 ∧
      (k * (1 - phiG) * phiF + θ * phiF) / (θ * (1 - k * dphiG0)) =
        (1 - phiF) / (-θ * dphiF0) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hd := hasDerivWithinAt_kingmanLST_zero hlam.ne' k hG_int
    convert hd using 1
    ring
  · have hμG_nonneg : 0 ≤ ∫ z : ℝ≥0, (z : ℝ) ∂G := integral_nonneg fun z ↦ z.coe_nonneg
    have hG_lst : Integrable (fun z : ℝ≥0 ↦ Real.exp (-θ * (z : ℝ))) G := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) z.coe_nonneg
    have hG_le : ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G ≤ 1 := by
      have h1 : ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G ≤ ∫ _ : ℝ≥0, (1 : ℝ) ∂G :=
        integral_mono hG_lst (integrable_const 1) fun z ↦ by
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) z.coe_nonneg
      simpa [integral_const] using h1
    rw [kingmanLST_eq_div_integral_exp lam k hθ.le]
    set A : ℝ := ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G
    set B : ℝ := ∫ z : ℝ≥0, (z : ℝ) ∂G
    have hden_ne : lam + k + θ - k * A ≠ 0 := by nlinarith
    have hm_eq : 1 - k * -B = 1 + k * B := by ring
    have hm_ne : 1 + k * B ≠ 0 := by nlinarith
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hθ_ne : θ ≠ 0 := hθ.ne'
    rw [hm_eq]
    field_simp
    ring

/-- Section 5 law-of-total-expectations split (lines 155–158 of `main.tex`): when `G` has finite
strictly positive mean `0 < ∫ z, z dG`, conditioning the stationary DSPP residual time `y₀` on
`{Λ(0) = 0}` and `{Λ(0) = lam}` yields
`((1 - φ_G(θ)) φ_F(θ) / (-θ φ_G'(0))) * (-φ_G'(0) / (1/k - φ_G'(0))) +`
`φ_F(θ) * ((1/k) / (1/k - φ_G'(0))) = (1 - φ_F(θ)) / (-θ φ_F'(0))` where
`φ_F'(0) = -(1 - k φ_G'(0)) / lam` is the right-hand derivative of `kingmanLST lam k G` at `0`. -/
theorem stationary_dspp_residualTime_lst_split {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] (hG_int : Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) G)
    (hG_mean_pos : 0 < ∫ z : ℝ≥0, (z : ℝ) ∂G) {θ : ℝ} (hθ : 0 < θ) :
    let phiF : ℝ := kingmanLST lam k G θ
    let phiG : ℝ := ∫ z : ℝ≥0, Real.exp (-θ * (z : ℝ)) ∂G
    let dphiG0 : ℝ := -(∫ z : ℝ≥0, (z : ℝ) ∂G)
    let dphiF0 : ℝ := -(1 - k * dphiG0) / lam
    HasDerivWithinAt (kingmanLST lam k G) dphiF0 (Set.Ici 0) 0 ∧
      (((1 - phiG) * phiF) / (-θ * dphiG0)) * (-dphiG0 / (1 / k - dphiG0)) +
        phiF * ((1 / k) / (1 / k - dphiG0)) =
        (1 - phiF) / (-θ * dphiF0) := by
  rcases stationary_dspp_residualTime_lst_deriv hlam hk hG_int hθ with ⟨hder, hderiv⟩
  dsimp only at hder hderiv ⊢
  refine ⟨hder, ?_⟩
  rw [← hderiv]
  have hk_ne : k ≠ 0 := hk.ne'
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hG_ne : ∫ z : ℝ≥0, (z : ℝ) ∂G ≠ 0 := hG_mean_pos.ne'
  have hm_ne : 1 - k * -(∫ z : ℝ≥0, (z : ℝ) ∂G) ≠ 0 := by nlinarith
  field_simp

/-- Laplace–Stieltjes transform of the stationary residual time (`integratedTailMeasure`) of the
alternating DSPP inter-arrival law `randomFailureLaw lam k G`: for `0 < θ`, it equals
`(1 - kingmanLST lam k G θ) / (θ * ((1 + k * ∫ z, z dG) / lam))`. -/
theorem equilibriumExcessLaw_randomFailureSum_lst {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G] (hG_int : Integrable (fun z : ℝ≥0 ↦ (z : ℝ)) G)
    {θ : ℝ} (hθ : 0 < θ) :
    let F_real : Measure ℝ := (randomFailureLaw lam k G).map NNReal.toReal
    ∫ x : ℝ, Real.exp (-θ * x) ∂F_real.integratedTailMeasure =
      (1 - kingmanLST lam k G θ) / (θ * ((1 + k * ∫ z : ℝ≥0, (z : ℝ) ∂G) / lam)) := by
  dsimp only
  let F := randomFailureLaw lam k G
  let _ : IsProbabilityMeasure F := isProbabilityMeasure_randomFailureLaw hlam hk G
  have hneg : (F.map NNReal.toReal) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Iio]
    have hemp : NNReal.toReal ⁻¹' Set.Iio (0 : ℝ) = ∅ := by
      ext z; simp [not_lt.mpr z.coe_nonneg]
    rw [hemp, measure_empty]
  have hmean : ∫ x : ℝ, x ∂(F.map NNReal.toReal) = (1 + k * ∫ z : ℝ≥0, (z : ℝ) ∂G) / lam := by
    rw [integral_map measurable_coe_nnreal_real.aemeasurable (by fun_prop)]
    exact integral_coe_randomFailureLaw hlam hk hG_int
  have hmean_pos : 0 < ∫ x : ℝ, x ∂(F.map NNReal.toReal) := by
    rw [hmean, ← integral_coe_randomFailureLaw hlam hk hG_int]
    exact integral_coe_randomFailureLaw_pos hlam hk hG_int
  have hlst : ∫ x : ℝ, Real.exp (-θ * x) ∂(F.map NNReal.toReal) = kingmanLST lam k G θ := by
    rw [integral_map measurable_coe_nnreal_real.aemeasurable (by fun_prop)]
    exact integral_exp_randomFailureLaw hlam hk hθ.le
  rw [(F.map NNReal.toReal).integral_exp_integratedTailMeasure hneg hmean_pos hθ, hmean, hlst]

/-- Section 5 Poisson reduction (lines 162–164 of `main.tex`): when `G = Measure.dirac 0`,
`kingmanLST lam k (Measure.dirac 0) θ = lam / (lam + θ)`, the inter-arrival law
`randomFailureLaw lam k (Measure.dirac 0)` equals `TauCeti.Probability.nnrealExpMeasure lam`, and
any renewal process with i.i.d. increments distributed as `randomFailureLaw lam k (Measure.dirac 0)`
is a homogeneous Poisson random measure on `ℝ≥0` with intensity `ENNReal.ofReal lam • nnvolume`. -/
theorem poisson_reduction_of_dirac_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) {W : ℕ → Ω → ℝ≥0}
    (hW : ∀ n, Measurable (W n)) (hindep : iIndepFun W P)
    (hlaw : ∀ n, HasLaw (W n) (randomFailureLaw lam k (Measure.dirac 0)) P) :
    (∀ θ : ℝ, kingmanLST lam k (Measure.dirac 0) θ = lam / (lam + θ)) ∧
      randomFailureLaw lam k (Measure.dirac 0) = TauCeti.Probability.nnrealExpMeasure lam ∧
      TauCeti.Probability.IsPoissonRandomMeasure P (TauCeti.Probability.renewalArrivalMeasure W)
        (ENNReal.ofReal lam • TauCeti.nnvolume) := by
  have heq_law := randomFailureLaw_dirac_zero hlam hk
  refine ⟨fun θ ↦ kingmanLST_dirac_zero lam k θ, heq_law, ?_⟩
  refine TauCeti.Probability.isPoissonRandomMeasure_renewalArrivalMeasure hlam hW hindep fun n ↦ ?_
  have hWn : HasLaw (W n) (TauCeti.Probability.nnrealExpMeasure lam) P := by
    simpa [heq_law] using hlaw n
  have hmap := (hasLaw_map (P := TauCeti.Probability.nnrealExpMeasure lam)
    (X := NNReal.toReal) (by fun_prop)).fun_comp hWn
  rwa [map_nnrealExpMeasure_coe lam] at hmap

end ResidualTimeAndPoissonReduction

end Papers.arxiv_2409_18362

end

end
