module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00587.Defs
public import Papers.arxiv_2412_00587.TotalVariation
public import Papers.arxiv_2412_00587.RiskSensitiveBellman
public import Papers.arxiv_2412_00587.RiskSensitiveSolution
public import Papers.arxiv_2412_00587.RiskSensitiveControl

import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Process.MarkovChain

/-!
# Risk-Sensitive Small-Risk Asymptotics

Formalizes Section 5 of Lukasz Stettner, *Stability of long run functionals with respect to
stationary Markov controls* (`arXiv:2412.00587`), proving two-sided Hoeffding and Jensen bounds
for the cumulant generating function (Lemma 2), uniform-in-control and uniform-in-event small-risk
convergence of the risk-sensitive empirical occupation rate `λ_x^{u, α}(B)` to the invariant
measure `π^u(B)` under `(UE)` and `(ME)` (Theorem 5), convergence of the normalized
risk-sensitive cost rate `(1 / α_n) I_x^{α_n}(u_n)` to the average reward `J_x(u)` as `α_n → 0`
and `u_n → u` under `(UE)`, `(ME)`, and `(m1)` (Theorem 6), and a joint nontrivial non-vacuity
witness on `Bool × [0, 1]`.

## Main declarations

* `Papers.arxiv_2412_00587.log_integral_exp_mul_sub_mul_integral_bounds`: Lemma 2.
* `Papers.arxiv_2412_00587.exists_delta_iSup_riskSensitiveEventRate_sub_invariantMeasureUE_lt`:
  explicit `ε`-`δ` uniform bound for Theorem 5.
* `Papers.arxiv_2412_00587.tendsto_iSup_riskSensitiveEventRate_sub_invariantMeasureUE`: Theorem 5.
* `Papers.arxiv_2412_00587.tendsto_inv_mul_riskSensitiveCostRate_of_tendsto_zero`: Theorem 6.
* `Papers.arxiv_2412_00587.riskSensitiveAsymptotics_nonvacuous_bool`: joint non-vacuity witness
  for Theorems 5–6 on `Bool × [0, 1]`.

## Source correspondence

`main.tex` (`arXiv:2412.00587`), Section 5 (lines 490–556):
* Lemma 2 (lines 495–498): `log_integral_exp_mul_sub_mul_integral_bounds`.
* Theorem 5 (lines 510–527):
  `exists_delta_iSup_riskSensitiveEventRate_sub_invariantMeasureUE_lt`,
  `tendsto_iSup_riskSensitiveEventRate_sub_invariantMeasureUE`.
* Theorem 6 (lines 531–555):
  `tendsto_inv_mul_riskSensitiveCostRate_of_tendsto_zero`,
  `riskSensitiveAsymptotics_nonvacuous_bool`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Bounded-Range Cumulant Generating Function Bounds -/

section HoeffdingCGF

/-- Two-sided cumulant generating function bound for a `[a, b]`-valued random variable `X` on a
probability space `(Ω, P)`: `0 ≤ log E[exp (α X)] - α E[X] ≤ (b - a)^2 / 8 * α^2` for all
`α : ℝ`. -/
theorem log_integral_exp_mul_sub_mul_integral_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} {a b : ℝ} (hX : AEMeasurable X P) (hIcc : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b)
    (α : ℝ) :
    0 ≤ Real.log (∫ ω, Real.exp (α * X ω) ∂P) - α * ∫ ω, X ω ∂P ∧
      Real.log (∫ ω, Real.exp (α * X ω) ∂P) - α * ∫ ω, X ω ∂P ≤ (b - a) ^ 2 / 8 * α ^ 2 := by
  have hup := InformationTheory.log_integral_exp_mul_le_of_mem_Icc hX hIcc α
  have hmul_eq : α ^ 2 * (b - a) ^ 2 / 8 = (b - a) ^ 2 / 8 * α ^ 2 := by ring
  have hX_int : Integrable X P := Integrable.of_mem_Icc a b hX hIcc
  have haX_int : Integrable (fun ω ↦ α * X ω) P := hX_int.const_mul α
  have hexp_meas : AEMeasurable (fun ω ↦ Real.exp (α * X ω)) P :=
    Real.measurable_exp.comp_aemeasurable (hX.const_mul α)
  have hexp_Icc : ∀ᵐ ω ∂P, Real.exp (α * X ω) ∈
      Set.Icc (Real.exp (min (α * a) (α * b))) (Real.exp (max (α * a) (α * b))) := by
    filter_upwards [hIcc] with ω ⟨haω, hωb⟩
    rcases le_total 0 α with hα | hα
    · exact ⟨Real.exp_le_exp.mpr ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left haω hα)),
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hωb hα).trans (le_max_right _ _))⟩
    · exact ⟨Real.exp_le_exp.mpr ((min_le_right _ _).trans (mul_le_mul_of_nonpos_left hωb hα)),
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_left haω hα).trans (le_max_left _ _))⟩
  have hexp_int : Integrable (fun ω ↦ Real.exp (α * X ω)) P :=
    Integrable.of_mem_Icc _ _ hexp_meas hexp_Icc
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) haX_int hexp_int
  change Real.exp (∫ ω, α * X ω ∂P) ≤ ∫ ω, Real.exp (α * X ω) ∂P at hjensen
  rw [integral_const_mul] at hjensen
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp] at hlog
  exact ⟨sub_nonneg.mpr hlog, by linarith⟩

end HoeffdingCGF

/-! ### Shared Geometric-Sum and Finite-Horizon Mixing Helpers -/

section SharedHelpers

private lemma geom_sum_le_inv_one_sub {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, Δ ^ i ≤ 1 / (1 - Δ) := by
  have h1Δ : 0 < 1 - Δ := sub_pos.mpr hΔ1
  have hgeom : (1 - Δ) * ∑ i ∈ Finset.range n, Δ ^ i = 1 - Δ ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hle : (1 - Δ) * ∑ i ∈ Finset.range n, Δ ^ i ≤ 1 := by
    rw [hgeom]
    linarith [pow_nonneg hΔ0 n]
  exact (le_div_iff₀' h1Δ).mpr hle

private lemma integral_finset_sum_eval_eq {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (v : E → U) (hv : Measurable v)
    {g : E → ℝ} (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ y, |g y| ≤ C)
    (k : ℕ) (x : E) :
    ∫ ω, (∑ i ∈ Finset.range k, g (ω i)) ∂(controlledChainLaw P v hv x) =
      ∑ i ∈ Finset.range k, ∫ y, g y ∂((controlledKernel P v hv ^ i : Kernel E E) x) := by
  have hint_i : ∀ i : ℕ,
      Integrable (fun ω : ℕ → E ↦ g (ω i)) (controlledChainLaw P v hv x) := fun i ↦
    Integrable.of_bound (hg_meas.comp (measurable_pi_apply i)).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bdd (ω i))
  have hsum_eq :
      Integrable (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range k, g (ω i))
        (controlledChainLaw P v hv x) ∧
      ∫ ω, (∑ i ∈ Finset.range k, g (ω i)) ∂(controlledChainLaw P v hv x) =
        ∑ i ∈ Finset.range k, ∫ ω, g (ω i) ∂(controlledChainLaw P v hv x) := by
    induction k with
    | zero => simp
    | succ j ih =>
      simp_rw [Finset.sum_range_succ]
      exact ⟨ih.1.add (hint_i j), by rw [integral_add ih.1 (hint_i j), ih.2]⟩
  rw [hsum_eq.2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmap : (controlledChainLaw P v hv x).map (fun ω : ℕ → E ↦ ω i) =
      (controlledKernel P v hv ^ i : Kernel E E) x := by
    rw [controlledChainLaw_def,
      Measure.markovChainLaw_map_eval (ν := Measure.dirac x) (κ := controlledKernel P v hv) i,
      Measure.dirac_bind (controlledKernel P v hv ^ i : Kernel E E).measurable x]
  rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable hg_meas.aestronglyMeasurable]

end SharedHelpers

/-! ### Uniform Small-Risk Convergence of Risk-Sensitive Occupation Rates -/

section TheoremFive

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

private lemma abs_avg_indicator_sub_invariantMeasureUE_le [Nonempty E]
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    (u : E → U) (hu : Measurable u) {B : Set E} (hB : MeasurableSet B)
    {n : ℕ} (hn : 1 ≤ n) (x : E) :
    |(1 / (n : ℝ)) *
          ∫ ω, (∑ i ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (ω i))
            ∂(controlledChainLaw P u hu x) -
        (invariantMeasureUE P u hu hUE).real B| ≤
      1 / ((n : ℝ) * (1 - Δ)) := by
  obtain ⟨hΔ0, hΔ1, _⟩ := uniformErgodicKernel_iff.mp hUE
  have h1Δ : 0 < 1 - Δ := sub_pos.mpr hΔ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let fB : E → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hfB_meas : Measurable fB := measurable_const.indicator hB
  have hfB_bdd : ∀ y, |fB y| ≤ 1 := fun y ↦ by
    dsimp [fB]; by_cases hy : y ∈ B <;> simp [hy]
  rw [integral_finset_sum_eval_eq P u hu hfB_meas hfB_bdd n x]
  have hterm : ∀ i : ℕ,
      ∫ y, fB y ∂((controlledKernel P u hu ^ i : Kernel E E) x) =
        ((controlledKernel P u hu ^ i : Kernel E E) x).real B := fun i ↦ by
    dsimp [fB]
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [hterm]
  have hpi : (invariantMeasureUE P u hu hUE).real B =
      (1 / (n : ℝ)) * ∑ _ ∈ Finset.range n, (invariantMeasureUE P u hu hUE).real B := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  rw [hpi, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (one_div_nonneg.mpr hn_pos.le)]
  calc
    (1 / (n : ℝ)) *
        |∑ i ∈ Finset.range n,
          (((controlledKernel P u hu ^ i : Kernel E E) x).real B -
            (invariantMeasureUE P u hu hUE).real B)|
      ≤ (1 / (n : ℝ)) *
          ∑ i ∈ Finset.range n,
            |((controlledKernel P u hu ^ i : Kernel E E) x).real B -
              (invariantMeasureUE P u hu hUE).real B| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (one_div_nonneg.mpr hn_pos.le)
    _ ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, Δ ^ i :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦
            abs_iter_controlledKernel_sub_invariantMeasureUE_le P u hu hUE x i hB)
          (one_div_nonneg.mpr hn_pos.le)
    _ ≤ (1 / (n : ℝ)) * (1 / (1 - Δ)) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hΔ0 hΔ1 n)
          (one_div_nonneg.mpr hn_pos.le)
    _ = 1 / ((n : ℝ) * (1 - Δ)) := by field_simp [hn_pos.ne', h1Δ.ne']

private lemma abs_riskSensitiveEventRate_sub_invariantMeasureUE_le [Nonempty E]
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {m : ℕ} {K : ℝ} (hME : MinorizationEquivKernel P m K)
    (u : E → U) (hu : Measurable u) {B : Set E} (hB : MeasurableSet B)
    {α : ℝ} (hα : α ≠ 0) (hα_small : |α| ≤ (1 - Δ) * Real.log 2 / 4)
    {n : ℕ} (hn : 1 ≤ n) (x : E) :
    |riskSensitiveEventRate P B α u hu x - (invariantMeasureUE P u hu hUE).real B| ≤
      5 / ((n : ℝ) * (1 - Δ)) + (n : ℝ) * |α| / 8 := by
  obtain ⟨_, hΔ1, _⟩ := uniformErgodicKernel_iff.mp hUE
  have h1Δ : 0 < 1 - Δ := sub_pos.mpr hΔ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let fB : E → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hfB_meas : Measurable fB := measurable_const.indicator hB
  have hfB_Icc : ∀ y, fB y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    dsimp [fB]; by_cases hy : y ∈ B <;> simp [hy]
  have hfB_bdd : ∀ y, |fB y| ≤ 1 := fun y ↦ by
    dsimp [fB]; by_cases hy : y ∈ B <;> simp [hy]
  have hfB_span : spanNorm fB ≤ 1 :=
    spanNorm_le_of_forall_sub_le fun y y' ↦ by
      linarith [(hfB_Icc y).2, (hfB_Icc y').1]
  obtain ⟨lam, w, hw_meas, ⟨Cw, hbw⟩, _, hsp_small, hsol⟩ :=
    exists_riskBellman_solution P hUE hME hfB_meas zero_le_one hfB_bdd hα u hu
  have hsp : spanNorm w ≤ 4 / (1 - Δ) := by
    have h4 : (2 : ℝ) * (1 + 1) = 4 := by norm_num
    simpa [h4] using hsp_small hfB_span (by simpa [h4] using hα_small)
  have hrate : riskSensitiveEventRate P B α u hu x = lam := by
    rw [riskSensitiveEventRate_def]
    exact liminf_scaled_log_integral_exp_eq P hfB_meas hfB_bdd hα u hu hw_meas hbw hsp hsol x
  rw [hrate]
  let S : (ℕ → E) → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, fB (ω i)
  let μ := controlledChainLaw P u hu x
  have hS_meas : Measurable S :=
    Finset.measurable_sum (Finset.range n) fun i _ ↦ hfB_meas.comp (measurable_pi_apply i)
  have hS_Icc : ∀ ω, S ω ∈ Set.Icc (0 : ℝ) (n : ℝ) := fun ω ↦ by
    refine ⟨Finset.sum_nonneg fun i _ ↦ (hfB_Icc (ω i)).1, ?_⟩
    calc ∑ i ∈ Finset.range n, fB (ω i)
        ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hfB_Icc (ω i)).2
      _ = (n : ℝ) := by simp
  set L1 : ℝ := (1 / (α * (n : ℝ))) * Real.log (∫ ω, Real.exp (α * S ω) ∂μ)
  set E1 : ℝ := (1 / (n : ℝ)) * ∫ ω, S ω ∂μ
  have hcor2 := abs_eigenvalue_sub_finite_horizon_le P hfB_meas hfB_bdd hα u hu hw_meas hbw
    hsp hsol n x
  have hterm1 : |lam - L1| ≤ 4 / ((n : ℝ) * (1 - Δ)) := by
    have heq : (n : ℝ) * lam -
        (1 / α) * Real.log (∫ ω, Real.exp (α * ∑ i ∈ Finset.range n, fB (ω i)) ∂μ) =
        (n : ℝ) * (lam - L1) := by
      dsimp [L1, S]
      field_simp [hα, hn_pos.ne']
    rw [heq, abs_mul, abs_of_nonneg hn_pos.le] at hcor2
    have hdiv := div_le_div_of_nonneg_right hcor2 hn_pos.le
    rw [mul_div_cancel_left₀ _ hn_pos.ne', div_div, mul_comm (1 - Δ) (n : ℝ)] at hdiv
    exact hdiv
  have hhoe := log_integral_exp_mul_sub_mul_integral_bounds μ hS_meas.aemeasurable
    (Eventually.of_forall hS_Icc) α
  have hterm2 : |L1 - E1| ≤ (n : ℝ) * |α| / 8 := by
    have heq : L1 - E1 = (1 / (α * (n : ℝ))) *
        (Real.log (∫ ω, Real.exp (α * S ω) ∂μ) - α * ∫ ω, S ω ∂μ) := by
      dsimp [L1, E1]
      field_simp [hα, hn_pos.ne']
    rw [heq, abs_mul, abs_of_nonneg hhoe.1, one_div, abs_inv, abs_mul, abs_of_nonneg hn_pos.le]
    have hsub_sq : ((n : ℝ) - 0) ^ 2 / 8 * α ^ 2 = (n : ℝ) ^ 2 / 8 * |α| ^ 2 := by
      rw [sub_zero, sq_abs]
    rw [hsub_sq] at hhoe
    calc (|α| * (n : ℝ))⁻¹ * (Real.log (∫ ω, Real.exp (α * S ω) ∂μ) - α * ∫ ω, S ω ∂μ)
        ≤ (|α| * (n : ℝ))⁻¹ * ((n : ℝ) ^ 2 / 8 * |α| ^ 2) :=
          mul_le_mul_of_nonneg_left hhoe.2 (inv_nonneg.mpr (mul_nonneg (abs_nonneg α) hn_pos.le))
      _ = (n : ℝ) * |α| / 8 := by
          field_simp [abs_ne_zero.mpr hα, hn_pos.ne']
  have hterm3 : |E1 - (invariantMeasureUE P u hu hUE).real B| ≤ 1 / ((n : ℝ) * (1 - Δ)) :=
    abs_avg_indicator_sub_invariantMeasureUE_le P hUE u hu hB hn x
  have htri : |lam - (invariantMeasureUE P u hu hUE).real B| ≤
      |lam - L1| + |L1 - E1| + |E1 - (invariantMeasureUE P u hu hUE).real B| := by
    have hrew : lam - (invariantMeasureUE P u hu hUE).real B =
        (lam - L1) + (L1 - E1) + (E1 - (invariantMeasureUE P u hu hUE).real B) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h5 : 4 / ((n : ℝ) * (1 - Δ)) + 1 / ((n : ℝ) * (1 - Δ)) = 5 / ((n : ℝ) * (1 - Δ)) := by
    ring
  linarith

/-- Uniform small-risk approximation bound for the risk-sensitive empirical occupation functional:
under `(UE)` and `(ME)`, for every `x : E` and `ε > 0`, there exists `δ > 0` such that whenever
`0 < |α| < δ`, `sup_{u, B} |λ_x^{u, α}(B) - π^u(B)| < ε`. -/
theorem exists_delta_iSup_riskSensitiveEventRate_sub_invariantMeasureUE_lt [Nonempty E]
    [Nonempty U] (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {m : ℕ} {K : ℝ} (hME : MinorizationEquivKernel P m K) (x : E) :
    ∀ ε > 0, ∃ δ > 0, ∀ {α : ℝ}, α ≠ 0 → |α| < δ →
      ⨆ (u : {v : E → U // Measurable v}) (B : {B : Set E // MeasurableSet B}),
        |riskSensitiveEventRate P B.1 α u.1 u.2 x -
          (invariantMeasureUE P u.1 u.2 hUE).real B.1| < ε := by
  obtain ⟨_, hΔ1, _⟩ := uniformErgodicKernel_iff.mp hUE
  have h1Δ : 0 < 1 - Δ := sub_pos.mpr hΔ1
  intro ε hε
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (10 / (ε * (1 - Δ)))
  set n := max k 1
  have hn : 1 ≤ n := le_max_right k 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htail : 5 / ((n : ℝ) * (1 - Δ)) < ε / 2 := by
    have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_left k 1)
    have hmul := mul_lt_mul_of_pos_right hk_gt (mul_pos hε h1Δ)
    rw [div_mul_cancel₀ _ (mul_pos hε h1Δ).ne'] at hmul
    rw [div_lt_div_iff₀ (mul_pos hn_pos h1Δ) two_pos]
    nlinarith
  set δ := min ((1 - Δ) * Real.log 2 / 4) (4 * ε / (n : ℝ))
  have hδ_pos : 0 < δ :=
    lt_min (div_pos (mul_pos h1Δ (Real.log_pos one_lt_two)) (by norm_num))
      (div_pos (mul_pos (by norm_num) hε) hn_pos)
  refine ⟨δ, hδ_pos, fun {α} hα hα_lt ↦ ?_⟩
  have hα_small : |α| ≤ (1 - Δ) * Real.log 2 / 4 := le_trans hα_lt.le (min_le_left _ _)
  have hα_tail : (n : ℝ) * |α| / 8 < ε / 2 := by
    have hlt2 : |α| < 4 * ε / (n : ℝ) := lt_of_lt_of_le hα_lt (min_le_right _ _)
    have hmul := mul_lt_mul_of_pos_left hlt2 hn_pos
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
    linarith
  set C : ℝ := 5 / ((n : ℝ) * (1 - Δ)) + (n : ℝ) * |α| / 8
  have hsup_le :
      ⨆ (u : {v : E → U // Measurable v}) (B : {B : Set E // MeasurableSet B}),
        |riskSensitiveEventRate P B.1 α u.1 u.2 x -
          (invariantMeasureUE P u.1 u.2 hUE).real B.1| ≤ C := by
    have : Nonempty {v : E → U // Measurable v} :=
      ⟨⟨fun _ ↦ Classical.arbitrary U, measurable_const⟩⟩
    refine ciSup_le fun u ↦ ciSup_le fun B ↦ ?_
    exact abs_riskSensitiveEventRate_sub_invariantMeasureUE_le P hUE hME u.1 u.2 B.2
      hα hα_small hn x
  have hC_lt : C < ε := by dsimp [C]; linarith
  exact lt_of_le_of_lt hsup_le hC_lt

/-- Under `(UE)` and `(ME)`, for every `x : E`, the risk-sensitive empirical occupation rate
`λ_x^{u, α}(B)` converges uniformly over all measurable controls `u` and measurable sets `B` to
the stationary probability `π^u(B)` as `α → 0` (`α ≠ 0`). -/
theorem tendsto_iSup_riskSensitiveEventRate_sub_invariantMeasureUE [Nonempty E] [Nonempty U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {m : ℕ} {K : ℝ} (hME : MinorizationEquivKernel P m K) (x : E) :
    Tendsto
      (fun α : ℝ ↦
        ⨆ (u : {v : E → U // Measurable v}) (B : {B : Set E // MeasurableSet B}),
          |riskSensitiveEventRate P B.1 α u.1 u.2 x -
            (invariantMeasureUE P u.1 u.2 hUE).real B.1|)
      (𝓝[≠] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_delta_iSup_riskSensitiveEventRate_sub_invariantMeasureUE_lt P hUE hME x ε hε
  refine ⟨δ, hδ_pos, fun {α} hα_ne hα_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hα_dist ⊢
  rw [abs_of_nonneg (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
  exact hδ hα_ne hα_dist

end TheoremFive

/-! ### Small-Risk Asymptotic Continuity of Risk-Sensitive Cost Rates -/

section TheoremSix

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

private lemma abs_avg_cost_sub_integral_invariantMeasureUE_le [Nonempty E]
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {g : E → ℝ} (hg_meas : Measurable g) {M_c : ℝ} (hg_bdd : ∀ y, |g y| ≤ M_c)
    (v : E → U) (hv : Measurable v) {k : ℕ} (hk : 1 ≤ k) (x : E) :
    |(1 / (k : ℝ)) *
          ∫ ω, (∑ i ∈ Finset.range k, g (ω i)) ∂(controlledChainLaw P v hv x) -
        ∫ y, g y ∂(invariantMeasureUE P v hv hUE)| ≤
      2 * M_c / ((k : ℝ) * (1 - Δ)) := by
  obtain ⟨hΔ0, hΔ1, _⟩ := uniformErgodicKernel_iff.mp hUE
  have h1Δ : 0 < 1 - Δ := sub_pos.mpr hΔ1
  have hMc : 0 ≤ M_c := le_trans (abs_nonneg _) (hg_bdd x)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [integral_finset_sum_eval_eq P v hv hg_meas hg_bdd k x]
  have hpi : ∫ y, g y ∂(invariantMeasureUE P v hv hUE) =
      (1 / (k : ℝ)) * ∑ _ ∈ Finset.range k, ∫ y, g y ∂(invariantMeasureUE P v hv hUE) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hk_pos.ne']
  rw [hpi, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (one_div_nonneg.mpr hk_pos.le)]
  have hstep : ∀ i : ℕ,
      |∫ y, g y ∂((controlledKernel P v hv ^ i : Kernel E E) x) -
          ∫ y, g y ∂(invariantMeasureUE P v hv hUE)| ≤
        2 * M_c * Δ ^ i := fun i ↦ by
    have htv_int := abs_integral_sub_integral_le
      ((controlledKernel P v hv ^ i : Kernel E E) x) (invariantMeasureUE P v hv hUE)
      hg_meas hg_bdd
    have htv_le := tvDist_iter_controlledKernel_invariantMeasureUE_le P v hv hUE x i
    have hdiv : tvDist ((controlledKernel P v hv ^ i : Kernel E E) x)
        (invariantMeasureUE P v hv hUE) / 2 ≤ Δ ^ i := by linarith
    exact le_trans htv_int (mul_le_mul_of_nonneg_left hdiv (by linarith))
  calc
    (1 / (k : ℝ)) *
        |∑ i ∈ Finset.range k,
          (∫ y, g y ∂((controlledKernel P v hv ^ i : Kernel E E) x) -
            ∫ y, g y ∂(invariantMeasureUE P v hv hUE))|
      ≤ (1 / (k : ℝ)) *
          ∑ i ∈ Finset.range k,
            |∫ y, g y ∂((controlledKernel P v hv ^ i : Kernel E E) x) -
              ∫ y, g y ∂(invariantMeasureUE P v hv hUE)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (one_div_nonneg.mpr hk_pos.le)
    _ ≤ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (2 * M_c * Δ ^ i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hstep i)
          (one_div_nonneg.mpr hk_pos.le)
    _ = (1 / (k : ℝ)) * ((2 * M_c) * ∑ i ∈ Finset.range k, Δ ^ i) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / (k : ℝ)) * ((2 * M_c) * (1 / (1 - Δ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hΔ0 hΔ1 k) (by linarith))
          (one_div_nonneg.mpr hk_pos.le)
    _ = 2 * M_c / ((k : ℝ) * (1 - Δ)) := by field_simp [hk_pos.ne', h1Δ.ne']

private lemma averageRewardFunctional_eq_integral_invariantMeasureUE_local [Nonempty E]
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {c : E → U → ℝ} (hc_meas : Measurable (Function.uncurry c))
    {M_c : ℝ} (hc_bdd : ∀ y a, |c y a| ≤ M_c)
    (u : E → U) (hu : Measurable u) (x : E) :
    averageRewardFunctional P c u hu x =
      ∫ y, c y (u y) ∂(invariantMeasureUE P u hu hUE) := by
  obtain ⟨_, hΔ1, _⟩ := uniformErgodicKernel_iff.mp hUE
  have h1Δ : 0 < 1 - Δ := sub_pos.mpr hΔ1
  let g : E → ℝ := fun y ↦ c y (u y)
  have hg_meas : Measurable g := hc_meas.comp (measurable_id.prodMk hu)
  have hg_bdd : ∀ y, |g y| ≤ M_c := fun y ↦ hc_bdd y (u y)
  have hzero : Tendsto (fun k : ℕ ↦ 2 * M_c / ((k : ℝ) * (1 - Δ))) atTop (𝓝 0) := by
    have hdiv : (fun k : ℕ ↦ 2 * M_c / ((k : ℝ) * (1 - Δ))) =
        fun k : ℕ ↦ (2 * M_c / (1 - Δ)) / (k : ℝ) := by
      ext k; rw [mul_comm (k : ℝ) (1 - Δ), ← div_div]
    rw [hdiv]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto
      (fun k : ℕ ↦
        (1 / (k : ℝ)) *
          ∫ ω, ∑ i ∈ Finset.range k, c (ω i) (u (ω i)) ∂(controlledChainLaw P u hu x))
      atTop (𝓝 (∫ y, g y ∂(invariantMeasureUE P u hu hUE))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_eq_abs]
    exact abs_avg_cost_sub_integral_invariantMeasureUE_le P hUE hg_meas hg_bdd u hu hk x
  rw [averageRewardFunctional_def]
  exact hlim.liminf_eq

private lemma tendsto_invariantMeasureUE_tvDist_local
    [MeasurableSpace.CountablyGenerated E] [Nonempty E]
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {u_n : ℕ → E → U} {hu_n : ∀ n, Measurable (u_n n)} {u : E → U} {hu : Measurable u}
    (hConv : ControlKernelConverges P u_n hu_n u hu) :
    Tendsto
      (fun n ↦ tvDist (invariantMeasureUE P (u_n n) (hu_n n) hUE)
        (invariantMeasureUE P u hu hUE) / 2)
      atTop (𝓝 0) := by
  obtain ⟨hΔ0, hΔ1, _⟩ := uniformErgodicKernel_iff.mp hUE
  let x₀ : E := Classical.arbitrary E
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ ↦ 2 * Δ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hΔ0 hΔ1).const_mul 2
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (half_pos hε)
  have hk_lt : 2 * Δ ^ k < ε / 2 := by
    have hk0 := hk k le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk0
  have hgm := tendsto_iter_controlledKernel_tvDist P u_n hu_n u hu hConv k x₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgm (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]
  have hgm_n := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)] at hgm_n
  have htri1 := tvDist_triangle
    (invariantMeasureUE P (u_n n) (hu_n n) hUE)
    ((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) x₀)
    (invariantMeasureUE P u hu hUE)
  have htri2 := tvDist_triangle
    ((controlledKernel P (u_n n) (hu_n n) ^ k : Kernel E E) x₀)
    ((controlledKernel P u hu ^ k : Kernel E E) x₀)
    (invariantMeasureUE P u hu hUE)
  have hb1 := tvDist_iter_controlledKernel_invariantMeasureUE_le P (u_n n) (hu_n n) hUE x₀ k
  rw [tvDist_comm] at hb1
  have hb2 := tvDist_iter_controlledKernel_invariantMeasureUE_le P u hu hUE x₀ k
  linarith

/-- Under `(UE)`, `(ME)`, and `(m1)` with pointwise control convergence `u_n(y) → u(y)`,
bounded measurable cost `c` continuous in its second argument, and `α_n → 0` (`α_n ≠ 0`
eventually), `(1 / α_n) * I_x^{α_n}(u_n) → J_x(u)` as `n → ∞`. -/
theorem tendsto_inv_mul_riskSensitiveCostRate_of_tendsto_zero
    [MeasurableSpace.CountablyGenerated E] [Nonempty E] [TopologicalSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {m : ℕ} {K : ℝ} (hME : MinorizationEquivKernel P m K)
    {u_n : ℕ → E → U} {hu_n : ∀ n, Measurable (u_n n)} {u : E → U} {hu : Measurable u}
    (hConv : ControlKernelConverges P u_n hu_n u hu)
    (hu_lim : ∀ y : E, Tendsto (fun n ↦ u_n n y) atTop (𝓝 (u y)))
    {c : E → U → ℝ} (hc_meas : Measurable (Function.uncurry c))
    {M_c : ℝ} (hc_bdd : ∀ y a, |c y a| ≤ M_c)
    (hc_cont : ∀ y : E, Continuous (fun a ↦ c y a))
    {α_n : ℕ → ℝ} (hα_ne : ∀ᶠ n in atTop, α_n n ≠ 0)
    (hα_lim : Tendsto α_n atTop (𝓝 0)) (x : E) :
    Tendsto (fun n ↦ (1 / α_n n) * riskSensitiveCostRate P c (α_n n) (u_n n) (hu_n n) x)
      atTop (𝓝 (averageRewardFunctional P c u hu x)) := by
  obtain ⟨_, hΔ1, _⟩ := uniformErgodicKernel_iff.mp hUE
  have h1Δ : 0 < 1 - Δ := sub_pos.mpr hΔ1
  have hMc : 0 ≤ M_c := le_trans (abs_nonneg _) (hc_bdd x (u x))
  let fn : ℕ → E → ℝ := fun n y ↦ c y (u_n n y)
  let f : E → ℝ := fun y ↦ c y (u y)
  have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦ hc_meas.comp (measurable_id.prodMk (hu_n n))
  have hfn_bdd : ∀ n y, |fn n y| ≤ M_c := fun n y ↦ hc_bdd y (u_n n y)
  have hfn_lim : ∀ y, Tendsto (fun n ↦ fn n y) atTop (𝓝 (f y)) := fun y ↦
    ((hc_cont y).tendsto (u y)).comp (hu_lim y)
  rw [averageRewardFunctional_eq_integral_invariantMeasureUE_local P hUE hc_meas hc_bdd u hu x]
  have hpi_lim : Tendsto
      (fun n ↦ ∫ y, fn n y ∂(invariantMeasureUE P (u_n n) (hu_n n) hUE))
      atTop (𝓝 (∫ y, f y ∂(invariantMeasureUE P u hu hUE))) :=
    tendsto_integral_of_tendsto_tvDist
      (fun n ↦ invariantMeasureUE P (u_n n) (hu_n n) hUE)
      (invariantMeasureUE P u hu hUE)
      (tendsto_invariantMeasureUE_tvDist_local P hUE hConv)
      fn f M_c hfn_meas hfn_bdd hfn_lim
  set M_f : ℝ := 2 * M_c
  have hMf : 0 ≤ M_f := by positivity
  set D : ℝ := 2 * (M_f + 1) / (1 - Δ)
  set δ₀ : ℝ := (1 - Δ) * Real.log 2 / (2 * (M_f + 1))
  have hδ₀_pos : 0 < δ₀ :=
    div_pos (mul_pos h1Δ (Real.log_pos one_lt_two)) (by linarith)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀_gt⟩ := exists_nat_gt ((4 * (D + 2 * M_c / (1 - Δ))) / ε)
  set k := max k₀ 1
  have hk : 1 ≤ k := le_max_right k₀ 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have htail_k : D / (k : ℝ) + 2 * M_c / ((k : ℝ) * (1 - Δ)) < ε / 2 := by
    have hk_le : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left k₀ 1)
    have hmul := mul_lt_mul_of_pos_right hk₀_gt hε
    rw [div_mul_cancel₀ _ hε.ne'] at hmul
    have hD_nonneg : 0 ≤ D := div_nonneg (by linarith) h1Δ.le
    have hnum : D + 2 * M_c / (1 - Δ) < (k : ℝ) * (ε / 2) := by
      have h2 : (k : ℝ) * (ε / 4) < (k : ℝ) * (ε / 2) := by nlinarith
      nlinarith
    have heq : D / (k : ℝ) + 2 * M_c / ((k : ℝ) * (1 - Δ)) =
        (D + 2 * M_c / (1 - Δ)) / (k : ℝ) := by field_simp [hk_pos.ne', h1Δ.ne']
    rw [heq, div_lt_iff₀ hk_pos]
    nlinarith
  have hev_small : ∀ᶠ n in atTop, |α_n n| ≤ δ₀ :=
    (hα_lim.eventually (Metric.ball_mem_nhds 0 hδ₀_pos)).mono fun n hn ↦ by
      simpa [Real.dist_eq] using hn.le
  have hα_mul_lim : Tendsto (fun n ↦ (k : ℝ) * M_c ^ 2 / 2 * |α_n n|) atTop (𝓝 0) := by
    have h0 : (fun n ↦ (k : ℝ) * M_c ^ 2 / 2 * |α_n n|) =
        fun n ↦ ((k : ℝ) * M_c ^ 2 / 2) * ‖α_n n‖ := by
      ext n; rw [Real.norm_eq_abs]
    rw [h0]
    simpa using (hα_lim.norm).const_mul ((k : ℝ) * M_c ^ 2 / 2)
  have hε4 : 0 < ε / 4 := by linarith
  have hev_hoe : ∀ᶠ n in atTop, (k : ℝ) * M_c ^ 2 / 2 * |α_n n| < ε / 4 :=
    (hα_mul_lim.eventually (Metric.ball_mem_nhds 0 hε4)).mono fun n hn ↦ by
      have hnn : 0 ≤ (k : ℝ) * M_c ^ 2 / 2 * |α_n n| := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
      exact hn
  have hev_pi : ∀ᶠ n in atTop,
      |∫ y, fn n y ∂(invariantMeasureUE P (u_n n) (hu_n n) hUE) -
        ∫ y, f y ∂(invariantMeasureUE P u hu hUE)| < ε / 4 :=
    (hpi_lim.eventually (Metric.ball_mem_nhds _ hε4)).mono fun n hn ↦ by
      simpa [Real.dist_eq] using hn
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hα_ne.and (hev_small.and (hev_hoe.and hev_pi)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hαn, hαn_small, hαn_hoe, hpi_n⟩ := hN n hn
  have hfn_bdd2 : ∀ y, |fn n y| ≤ M_f := fun y ↦ by dsimp [M_f]; linarith [hfn_bdd n y]
  have hfn_span : spanNorm (fn n) ≤ M_f := spanNorm_le_two_mul_bound (hfn_bdd n)
  obtain ⟨lam_n, w_n, hw_n_meas, ⟨Cw_n, hbw_n⟩, _, hsp_small, hsol_n⟩ :=
    exists_riskBellman_solution P hUE hME (hfn_meas n) hMf hfn_bdd2 hαn (u_n n) (hu_n n)
  have hsp_n : spanNorm w_n ≤ D := hsp_small hfn_span hαn_small
  have hrate_n : riskSensitiveCostRate P c (α_n n) (u_n n) (hu_n n) x = α_n n * lam_n := by
    rw [riskSensitiveCostRate_def]
    have heq : (fun j : ℕ ↦
        (1 / (j : ℝ)) * Real.log
          (∫ ω, Real.exp (α_n n * ∑ i ∈ Finset.range j, c (ω i) (u_n n (ω i)))
            ∂(controlledChainLaw P (u_n n) (hu_n n) x))) =
        fun j : ℕ ↦ α_n n * ((1 / (α_n n * (j : ℝ))) *
          Real.log (∫ ω, Real.exp (α_n n * ∑ i ∈ Finset.range j, fn n (ω i))
            ∂(controlledChainLaw P (u_n n) (hu_n n) x))) := by
      ext j; dsimp [fn]; field_simp [hαn]
    rw [heq]
    exact ((tendsto_scaled_log_integral_exp P (hfn_meas n) hfn_bdd2 hαn (u_n n) (hu_n n)
      hw_n_meas hbw_n hsp_n hsol_n x).const_mul (α_n n)).liminf_eq
  have hinv_rate :
      (1 / α_n n) * riskSensitiveCostRate P c (α_n n) (u_n n) (hu_n n) x = lam_n := by
    rw [hrate_n]
    field_simp [hαn]
  rw [Real.dist_eq, hinv_rate]
  let S : (ℕ → E) → ℝ := fun ω ↦ ∑ i ∈ Finset.range k, fn n (ω i)
  let μ := controlledChainLaw P (u_n n) (hu_n n) x
  have hS_meas : Measurable S :=
    Finset.measurable_sum (Finset.range k) fun i _ ↦ (hfn_meas n).comp (measurable_pi_apply i)
  have hS_Icc : ∀ ω, S ω ∈ Set.Icc (-((k : ℝ) * M_c)) ((k : ℝ) * M_c) := fun ω ↦ by
    have hsum_abs : |S ω| ≤ (k : ℝ) * M_c :=
      abs_finset_sum_eval_le k (fun _ _ ↦ hfn_bdd n) ω
    exact abs_le.mp hsum_abs
  set L1 : ℝ := (1 / (α_n n * (k : ℝ))) * Real.log (∫ ω, Real.exp (α_n n * S ω) ∂μ)
  set E1 : ℝ := (1 / (k : ℝ)) * ∫ ω, S ω ∂μ
  set E2 : ℝ := ∫ y, fn n y ∂(invariantMeasureUE P (u_n n) (hu_n n) hUE)
  set E3 : ℝ := ∫ y, f y ∂(invariantMeasureUE P u hu hUE)
  have hcor2 := abs_eigenvalue_sub_finite_horizon_le P (hfn_meas n) hfn_bdd2 hαn
    (u_n n) (hu_n n) hw_n_meas hbw_n hsp_n hsol_n k x
  have hterm1 : |lam_n - L1| ≤ D / (k : ℝ) := by
    have heq : (k : ℝ) * lam_n -
        (1 / α_n n) * Real.log (∫ ω, Real.exp (α_n n * ∑ i ∈ Finset.range k, fn n (ω i)) ∂μ) =
        (k : ℝ) * (lam_n - L1) := by
      dsimp [L1, S]
      field_simp [hαn, hk_pos.ne']
    rw [heq, abs_mul, abs_of_nonneg hk_pos.le] at hcor2
    have hdiv := div_le_div_of_nonneg_right hcor2 hk_pos.le
    rwa [mul_div_cancel_left₀ _ hk_pos.ne'] at hdiv
  have hhoe := log_integral_exp_mul_sub_mul_integral_bounds μ hS_meas.aemeasurable
    (Eventually.of_forall hS_Icc) (α_n n)
  have hterm2 : |L1 - E1| ≤ (k : ℝ) * M_c ^ 2 / 2 * |α_n n| := by
    have heq : L1 - E1 = (1 / (α_n n * (k : ℝ))) *
        (Real.log (∫ ω, Real.exp (α_n n * S ω) ∂μ) - α_n n * ∫ ω, S ω ∂μ) := by
      dsimp [L1, E1]
      field_simp [hαn, hk_pos.ne']
    rw [heq, abs_mul, abs_of_nonneg hhoe.1, one_div, abs_inv, abs_mul, abs_of_nonneg hk_pos.le]
    have hsub_sq : ((k : ℝ) * M_c - -((k : ℝ) * M_c)) ^ 2 / 8 * (α_n n) ^ 2 =
        (k : ℝ) ^ 2 * M_c ^ 2 / 2 * |α_n n| ^ 2 := by
      rw [sq_abs]; ring
    rw [hsub_sq] at hhoe
    calc (|α_n n| * (k : ℝ))⁻¹ *
          (Real.log (∫ ω, Real.exp (α_n n * S ω) ∂μ) - α_n n * ∫ ω, S ω ∂μ)
        ≤ (|α_n n| * (k : ℝ))⁻¹ * ((k : ℝ) ^ 2 * M_c ^ 2 / 2 * |α_n n| ^ 2) :=
          mul_le_mul_of_nonneg_left hhoe.2 (inv_nonneg.mpr (mul_nonneg (abs_nonneg _) hk_pos.le))
      _ = (k : ℝ) * M_c ^ 2 / 2 * |α_n n| := by
          field_simp [abs_ne_zero.mpr hαn, hk_pos.ne']
  have hterm3 : |E1 - E2| ≤ 2 * M_c / ((k : ℝ) * (1 - Δ)) :=
    abs_avg_cost_sub_integral_invariantMeasureUE_le P hUE (hfn_meas n) (hfn_bdd n)
      (u_n n) (hu_n n) hk x
  have htri : |lam_n - E3| ≤ |lam_n - L1| + |L1 - E1| + (|E1 - E2| + |E2 - E3|) := by
    have hrew : lam_n - E3 = (lam_n - L1) + (L1 - E1) + ((E1 - E2) + (E2 - E3)) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  linarith

end TheoremSix

/-! ### Joint Non-Vacuity Witness on `Bool × [0, 1]` -/

section NonVacuity

/-- Joint non-vacuity witness for **Theorems 5 and 6** on `E = Bool`, `U = [0, 1]`, verifying
`(UE)` (`Δ = 1 / 2`), `(ME)` (`m = 1, K = 3`), nontrivial `(m1)` (`u_n ≠ u`), `α_n → 0`,
and both Theorem 5 and Theorem 6 conclusions. -/
theorem riskSensitiveAsymptotics_nonvacuous_bool :
    Nontrivial Bool ∧
    Nontrivial (Set.Icc (0 : ℝ) 1) ∧
    (∀ n x, binaryRiskApproxControl n x ≠ binaryRiskLimitControl x) ∧
    UniformErgodicKernel binaryRiskKernel (1 / 2) ∧
    MinorizationEquivKernel binaryRiskKernel 1 3 ∧
    ControlKernelConverges binaryRiskKernel binaryRiskApproxControl
      measurable_binaryRiskApproxControl binaryRiskLimitControl
      measurable_binaryRiskLimitControl ∧
    Tendsto
      (fun α : ℝ ↦
        ⨆ (u : {v : Bool → Set.Icc (0 : ℝ) 1 // Measurable v})
          (B : {B : Set Bool // MeasurableSet B}),
          |riskSensitiveEventRate binaryRiskKernel B.1 α u.1 u.2 false -
            (invariantMeasureUE binaryRiskKernel u.1 u.2
              uniformErgodic_binaryRiskKernel).real B.1|)
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto
      (fun n : ℕ ↦
        (1 / (1 / ((n : ℝ) + 1))) *
          riskSensitiveCostRate binaryRiskKernel
            (fun y a ↦ (if y then (1 : ℝ) else 0) + a.1) (1 / ((n : ℝ) + 1))
            (binaryRiskApproxControl n) (measurable_binaryRiskApproxControl n) false)
      atTop
      (𝓝 (averageRewardFunctional binaryRiskKernel
        (fun y a ↦ (if y then (1 : ℝ) else 0) + a.1)
        binaryRiskLimitControl measurable_binaryRiskLimitControl false)) := by
  rcases riskSensitiveControl_nonvacuous_bool with
    ⟨hE, hU, hne, hu_lim, hUE, hME, hConv, _, _⟩
  let c : Bool → Set.Icc (0 : ℝ) 1 → ℝ := fun y a ↦ (if y then (1 : ℝ) else 0) + a.1
  have hc_meas : Measurable (Function.uncurry c) := by
    have h1 : Measurable (fun y : Bool ↦ if y then (1 : ℝ) else 0) := measurable_of_countable _
    exact (h1.comp measurable_fst).add (continuous_subtype_val.measurable.comp measurable_snd)
  have hc_bdd : ∀ y a, |c y a| ≤ 2 := fun y a ↦ by
    dsimp [c]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [a.2.1, a.2.2]
  have hc_cont : ∀ y : Bool, Continuous (fun a : Set.Icc (0 : ℝ) 1 ↦ c y a) := fun y ↦ by
    dsimp [c]; fun_prop
  have hα_ne : ∀ᶠ n : ℕ in atTop, (1 / ((n : ℝ) + 1)) ≠ 0 :=
    Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity)
  have hα_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  exact ⟨hE, hU, hne, hUE, hME, hConv,
    tendsto_iSup_riskSensitiveEventRate_sub_invariantMeasureUE binaryRiskKernel
      uniformErgodic_binaryRiskKernel minorizationEquiv_binaryRiskKernel false,
    tendsto_inv_mul_riskSensitiveCostRate_of_tendsto_zero binaryRiskKernel
      uniformErgodic_binaryRiskKernel minorizationEquiv_binaryRiskKernel
      controlKernelConverges_binaryRiskKernel hu_lim hc_meas hc_bdd hc_cont
      hα_ne hα_lim false⟩

end NonVacuity

end Papers.arxiv_2412_00587
