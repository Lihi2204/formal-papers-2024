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
public import Papers.arxiv_2412_00587.RiskSensitiveBellman

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Global Contraction and Risk-Sensitive Bellman Equation Solutions

Formalizes the `(m + 1)`-step global span contraction under `(UE)` and `(ME)` (Theorem 2, second
half), the existence of bounded solutions `(λ^{u, α}(f), w_f^{u, α})` to the risk-sensitive
Bellman equation including the small-`α` `u`-uniform span bound (Corollary 1), and the iterated
finite-horizon eigenvalue comparison (Corollary 2) from Section 3 of Lukasz Stettner,
*Stability of long run functionals with respect to stationary Markov controls* (`arXiv:2412.00587`).

## Main declarations

* `Papers.arxiv_2412_00587.iterate_riskBellmanOp_eq`,
  `Papers.arxiv_2412_00587.spanNorm_iterate_riskBellmanOp_le`,
  `Papers.arxiv_2412_00587.spanNorm_riskBellmanOp_le_of_minorization_one`,
  `Papers.arxiv_2412_00587.spanNorm_iterate_riskBellmanOp_sub_le`: Theorem 2 (`(ME)` global
  contractivity).
* `Papers.arxiv_2412_00587.exists_riskBellman_solution`: Corollary 1.
* `Papers.arxiv_2412_00587.riskBellman_solution_iterate_eq`,
  `Papers.arxiv_2412_00587.abs_eigenvalue_sub_finite_horizon_le`,
  `Papers.arxiv_2412_00587.abs_riskBellman_eigenvalue_sub_le`,
  `Papers.arxiv_2412_00587.tendsto_scaled_log_integral_exp`,
  `Papers.arxiv_2412_00587.liminf_scaled_log_integral_exp_eq`: Corollary 2 and risk-sensitive
  rate identification.

## Source correspondence

`main.tex` (`arXiv:2412.00587`), Section 3:
* Theorem 2 (lines 275–296): `iterate_riskBellmanOp_eq`, `spanNorm_iterate_riskBellmanOp_le`,
  `spanNorm_riskBellmanOp_le_of_minorization_one`, `spanNorm_iterate_riskBellmanOp_sub_le`.
* Corollary 1 (lines 300–307): `exists_riskBellman_solution`.
* Corollary 2 (lines 312–320): `riskBellman_solution_iterate_eq`,
  `abs_riskBellman_eigenvalue_sub_le`.

## Formalization Notes

In `main.tex` line 279, Theorem 2 states that `Ψ^{u, α}` itself maps `B(E)` into a bounded-span
subspace and is a global contraction when `(ME)` holds with integer `m ≥ 1`. This holds for the
`m`-fold iterate `(Ψ^{u, α})^m` (and `(Ψ^{u, α})^{m+1}` for global contraction), reducing to a
single application `Ψ^{u, α}` when `m = 1` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Theorem 2 (Part 2): Iterated Boundedness and Global Contraction under `(ME)` -/

section TheoremTwoGlobal

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

private lemma integrable_of_meas_abs_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

/-- **Finite-Horizon Path-Expectation Formula for `(Ψ^{u, α})^k`:**
For any `k : ℕ`, `α ≠ 0`, and bounded measurable `f, g`,
`((riskBellmanOp P f α u hu)^[k] g) x = (1 / α) * Real.log (∫ ω, ...)` where the integral is
the finite-horizon exponential sum along `controlledChainLaw P u hu x`. -/
theorem iterate_riskBellmanOp_eq
    (P : Kernel (E × U) E) [IsMarkovKernel P] {f : E → ℝ} (hf : Measurable f)
    {α : ℝ} (hα : α ≠ 0) (u : E → U) (hu : Measurable u)
    {g : E → ℝ} (hg : Measurable g) {C : ℝ} (hbf : ∀ x, |f x| ≤ C) (hbg : ∀ x, |g x| ≤ C)
    (k : ℕ) (x : E) :
    (riskBellmanOp P f α u hu)^[k] g x =
      (1 / α) * Real.log
        (∫ ω, Real.exp (α * (∑ i ∈ Finset.range k, f (ω i) + g (ω k)))
          ∂(controlledChainLaw P u hu x)) := by
  induction k generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.range_zero, Finset.sum_empty, zero_add]
    have hmap : (controlledChainLaw P u hu x).map (fun ω : ℕ → E ↦ ω 0) = Measure.dirac x := by
      rw [controlledChainLaw_def]
      exact markovChainLaw_map_eval_zero (Measure.dirac x) (controlledKernel P u hu)
    have hmeas_exp : Measurable (fun y : E ↦ Real.exp (α * g y)) :=
      Real.measurable_exp.comp (measurable_const.mul hg)
    have hint : ∫ ω, Real.exp (α * g (ω 0)) ∂(controlledChainLaw P u hu x) =
        Real.exp (α * g x) := by
      rw [← integral_map (φ := fun ω : ℕ → E ↦ ω 0) (f := fun y ↦ Real.exp (α * g y))
        (measurable_pi_apply 0).aemeasurable hmeas_exp.aestronglyMeasurable, hmap,
        integral_dirac_of_meas x hmeas_exp]
    rw [hint, Real.log_exp]
    field_simp [hα]
  | succ k ih =>
    rw [Function.iterate_succ_apply', riskBellmanOp_def]
    set κ := controlledKernel P u hu
    set hk := (riskBellmanOp P f α u hu)^[k] g
    have hsum_meas : Measurable (fun ω' : ℕ → E ↦ ∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)) :=
      (Finset.measurable_sum (Finset.range k) fun i _ ↦ hf.comp (measurable_pi_apply i)).add
        (hg.comp (measurable_pi_apply k))
    have hsum_bdd : ∀ ω' : ℕ → E,
        |∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)| ≤ (k : ℝ) * C + C := by
      intro ω'
      calc |∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)|
          ≤ ∑ i ∈ Finset.range k, |f (ω' i)| + |g (ω' k)| :=
            le_trans (abs_add_le _ _) (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
        _ ≤ ∑ _ ∈ Finset.range k, C + C :=
            add_le_add (Finset.sum_le_sum fun _ _ ↦ hbf _) (hbg _)
        _ = (k : ℝ) * C + C := by simp
    have hstep_eq : ∀ y, Real.exp (α * hk y) =
        ∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
          ∂(controlledChainLaw P u hu y) := by
      intro y
      rw [ih y]
      have hcancel : α * ((1 / α) * Real.log
          (∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
            ∂(controlledChainLaw P u hu y))) =
          Real.log (∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
            ∂(controlledChainLaw P u hu y)) := by field_simp [hα]
      rw [hcancel]
      exact Real.exp_log (integral_exp_pos
        (integrable_exp_mul (controlledChainLaw P u hu y) α hsum_meas hsum_bdd))
    simp_rw [hstep_eq]
    have hshift_law :=
      Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd (Measure.dirac x) κ 1
    let Φ : (Fin 2 → E) × (ℕ → E) → ℝ := fun p ↦
      Real.exp (α * (f (p.1 0) + (∑ i ∈ Finset.range k, f (p.2 i) + g (p.2 k))))
    have hΦ_meas : Measurable Φ :=
      Real.measurable_exp.comp (measurable_const.mul
        ((hf.comp ((measurable_pi_apply 0).comp measurable_fst)).add
          (((Finset.measurable_sum (Finset.range k) fun i _ ↦
              hf.comp ((measurable_pi_apply i).comp measurable_snd))).add
            (hg.comp ((measurable_pi_apply k).comp measurable_snd)))))
    have hΦ_bdd : ∀ p : (Fin 2 → E) × (ℕ → E),
        |Φ p| ≤ Real.exp (|α| * ((k + 1 : ℝ) * C + C)) := by
      intro p
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr (le_trans (le_abs_self _) ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
      calc |f (p.1 0) + (∑ i ∈ Finset.range k, f (p.2 i) + g (p.2 k))|
          ≤ |f (p.1 0)| + |∑ i ∈ Finset.range k, f (p.2 i) + g (p.2 k)| := abs_add_le _ _
        _ ≤ C + ((k : ℝ) * C + C) := add_le_add (hbf _) (hsum_bdd _)
        _ = (k + 1 : ℝ) * C + C := by ring
    have hpath_eq : (fun ω : ℕ → E ↦
          Real.exp (α * (∑ i ∈ Finset.range (k + 1), f (ω i) + g (ω (k + 1))))) =
        fun ω : ℕ → E ↦ Φ ((fun i : Fin 2 ↦ ω i.1), (shift E)^[1] ω) := by
      ext ω
      dsimp [Φ]
      congr 2
      rw [Finset.sum_range_succ']
      ring
    let Ψ : E × E → ℝ := fun q ↦
      Real.exp (α * f q.1) *
        ∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
          ∂(controlledChainLaw P u hu q.2)
    have hΨ_meas : Measurable Ψ := by
      refine (Real.measurable_exp.comp (measurable_const.mul (hf.comp measurable_fst))).mul ?_
      have hmeas_k : Measurable (fun y : E ↦
          ∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
            ∂(controlledChainLaw P u hu y)) := by
        have heq : (fun y : E ↦
            ∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
              ∂(controlledChainLaw P u hu y)) =
            fun y ↦ ∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
              ∂(κ.markovChainKernel y) := by
          ext y; rw [Kernel.markovChainKernel_apply, controlledChainLaw_def]
        rw [heq]
        exact ((Real.measurable_exp.comp
          (measurable_const.mul hsum_meas)).stronglyMeasurable.comp_snd.integral_kernel_prod_right
            (κ := κ.markovChainKernel)).measurable
      exact hmeas_k.comp measurable_snd
    have hΨ_bdd : ∀ q : E × E,
        |Ψ q| ≤ Real.exp (|α| * C) * Real.exp (|α| * ((k : ℝ) * C + C)) := by
      intro q
      dsimp [Ψ]
      rw [abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (integral_exp_pos (integrable_exp_mul _ α hsum_meas hsum_bdd))]
      refine mul_le_mul (Real.exp_le_exp.mpr (le_trans (le_abs_self _) ?_)) ?_
        (integral_exp_pos (integrable_exp_mul _ α hsum_meas hsum_bdd)).le (Real.exp_pos _).le
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbf q.1) (abs_nonneg α)
      · calc ∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
              ∂(controlledChainLaw P u hu q.2)
            ≤ ∫ _ : ℕ → E, Real.exp (|α| * ((k : ℝ) * C + C))
                ∂(controlledChainLaw P u hu q.2) :=
              integral_mono (integrable_exp_mul _ α hsum_meas hsum_bdd) (integrable_const _)
                fun ω' ↦ Real.exp_le_exp.mpr (le_trans (le_abs_self _)
                  (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsum_bdd ω') (abs_nonneg α)))
          _ = Real.exp (|α| * ((k : ℝ) * C + C)) := by simp
    have hinner_eq : ∀ w : Fin 2 → E,
        ∫ ω', Φ (w, ω') ∂(κ.markovChainKernel (w (Fin.last 1))) = Ψ (w 0, w 1) := by
      intro w
      rw [Kernel.markovChainKernel_apply, ← controlledChainLaw_def]
      dsimp [Ψ]
      rw [← integral_const_mul]
      congr with ω'
      dsimp [Φ]
      rw [mul_add, Real.exp_add]
    have hpair_law :
        ((markovChainLaw (Measure.dirac x) κ).map (fun ω (i : Fin 2) ↦ ω i.1)).map
            (fun w : Fin 2 → E ↦ (w 0, w 1)) =
          (Measure.dirac x) ⊗ₘ κ := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have heq : (fun w : Fin 2 → E ↦ (w 0, w 1)) ∘ (fun ω (i : Fin 2) ↦ ω i.1) =
          fun ω : ℕ → E ↦ (ω 0, ω 1) := rfl
      rw [heq, TauCeti.Probability.markovChainLaw_map_pair_succ (Measure.dirac x) κ 0,
        markovChainLaw_map_eval_zero]
    have hfull_eq : ∫ ω, Real.exp (α * (∑ i ∈ Finset.range (k + 1), f (ω i) + g (ω (k + 1))))
          ∂(controlledChainLaw P u hu x) =
        Real.exp (α * f x) *
          ∫ y, (∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
            ∂(controlledChainLaw P u hu y)) ∂(κ x) := by
      rw [controlledChainLaw_def, hpath_eq,
        ← integral_map (((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
          (measurable_shift_iterate 1)).aemeasurable) hΦ_meas.aestronglyMeasurable,
        hshift_law, Measure.integral_compProd (integrable_of_meas_abs_le _ hΦ_meas hΦ_bdd)]
      simp only [Kernel.comap_apply, hinner_eq]
      rw [← integral_map ((measurable_pi_apply (0 : Fin 2)).prodMk
            (measurable_pi_apply (1 : Fin 2))).aemeasurable hΨ_meas.aestronglyMeasurable,
        hpair_law, Measure.integral_compProd (integrable_of_meas_abs_le _ hΨ_meas hΨ_bdd),
        integral_dirac_of_meas x
          (hΨ_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable]
      dsimp [Ψ]
      rw [integral_const_mul]
    rw [hfull_eq]
    have hinner_int_pos : 0 < ∫ y,
        (∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
          ∂(controlledChainLaw P u hu y)) ∂(κ x) := by
      have hlo_y : ∀ y, Real.exp (-|α| * ((k : ℝ) * C + C)) ≤
          ∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
            ∂(controlledChainLaw P u hu y) := by
        intro y
        have h := (log_integral_exp_bounds (controlledChainLaw P u hu y) α hsum_meas hsum_bdd).1
        have hpos := integral_exp_pos
          (integrable_exp_mul (controlledChainLaw P u hu y) α hsum_meas hsum_bdd)
        simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr h
      have hmeas_y : Measurable (fun y ↦
          ∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
            ∂(controlledChainLaw P u hu y)) := by
        have heq : (fun y ↦ ∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
            ∂(controlledChainLaw P u hu y)) =
            fun y ↦ ∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
              ∂(κ.markovChainKernel y) := by
          ext y; rw [Kernel.markovChainKernel_apply, controlledChainLaw_def]
        rw [heq]
        exact ((Real.measurable_exp.comp
          (measurable_const.mul hsum_meas)).stronglyMeasurable.comp_snd.integral_kernel_prod_right
            (κ := κ.markovChainKernel)).measurable
      have hint_y : Integrable (fun y ↦
          ∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
            ∂(controlledChainLaw P u hu y)) (κ x) := by
        refine integrable_of_meas_abs_le (κ x) hmeas_y
          (C := Real.exp (|α| * ((k : ℝ) * C + C))) fun y ↦ ?_
        rw [abs_of_pos (lt_of_lt_of_le (Real.exp_pos _) (hlo_y y))]
        calc ∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
              ∂(controlledChainLaw P u hu y)
            ≤ ∫ _ : ℕ → E, Real.exp (|α| * ((k : ℝ) * C + C)) ∂(controlledChainLaw P u hu y) :=
              integral_mono (integrable_exp_mul _ α hsum_meas hsum_bdd) (integrable_const _)
                fun ω' ↦ Real.exp_le_exp.mpr (le_trans (le_abs_self _)
                  (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsum_bdd ω') (abs_nonneg α)))
          _ = Real.exp (|α| * ((k : ℝ) * C + C)) := by simp
      calc (0 : ℝ) < Real.exp (-|α| * ((k : ℝ) * C + C)) := Real.exp_pos _
        _ = ∫ _ : E, Real.exp (-|α| * ((k : ℝ) * C + C)) ∂(κ x) := by simp
        _ ≤ ∫ y, (∫ ω', Real.exp (α * (∑ i ∈ Finset.range k, f (ω' i) + g (ω' k)))
              ∂(controlledChainLaw P u hu y)) ∂(κ x) :=
            integral_mono (integrable_const _) hint_y hlo_y
    rw [Real.log_mul (Real.exp_ne_zero _) hinner_int_pos.ne', Real.log_exp]
    field_simp [hα]

/-- **Theorem 2 (Bounded-Span Image of `(Ψ^{u, α})^m` under `(ME)`):**
Under `MinorizationEquivKernel P m K`, for any `α ≠ 0` and bounded measurable `f, g` with
`|f y| ≤ M_f`, `(riskBellmanOp P f α u hu)^[m]` maps `g` into the uniform-in-`u` bounded-span set
`{h | spanNorm h ≤ 2 * (m : ℝ) * M_f + Real.log K / |α|}`. -/
theorem spanNorm_iterate_riskBellmanOp_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] {m : ℕ} {K : ℝ}
    (hME : MinorizationEquivKernel P m K) {f : E → ℝ} (hf : Measurable f)
    {M_f : ℝ} (hMf : 0 ≤ M_f) (hbf : ∀ x, |f x| ≤ M_f) {α : ℝ} (hα : α ≠ 0)
    (u : E → U) (hu : Measurable u) {g : E → ℝ} (hg : Measurable g)
    {C_g : ℝ} (hbg : ∀ x, |g x| ≤ C_g) :
    spanNorm ((riskBellmanOp P f α u hu)^[m] g) ≤ 2 * (m : ℝ) * M_f + Real.log K / |α| := by
  obtain ⟨hm, hK, hME_bound⟩ := minorizationEquivKernel_iff.mp hME
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hbound_nonneg : 0 ≤ 2 * (m : ℝ) * M_f + Real.log K / |α| :=
    add_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg m)) hMf)
      (div_nonneg hlogK (abs_nonneg α))
  by_cases hE : Nonempty E
  · set C := max M_f C_g
    have hbfC : ∀ x, |f x| ≤ C := fun x ↦ le_trans (hbf x) (le_max_left _ _)
    have hbgC : ∀ x, |g x| ≤ C := fun x ↦ le_trans (hbg x) (le_max_right _ _)
    refine spanNorm_le_of_forall_sub_le fun x x' ↦ ?_
    rw [iterate_riskBellmanOp_eq P hf hα u hu hg hbfC hbgC m x,
      iterate_riskBellmanOp_eq P hf hα u hu hg hbfC hbgC m x']
    set κ := controlledKernel P u hu
    have hmeas_le : ∀ z z' : E, (κ ^ m) z ≤ ENNReal.ofReal K • (κ ^ m) z' := by
      intro z z'
      refine Measure.le_iff.mpr fun B hB ↦ ?_
      have h1 := hME_bound u hu z z' hB
      rw [smul_apply, smul_eq_mul,
        ← ENNReal.ofReal_toReal (measure_ne_top ((κ ^ m) z) B),
        ← ENNReal.ofReal_toReal (measure_ne_top ((κ ^ m) z') B),
        ← ENNReal.ofReal_mul hK_pos.le]
      exact ENNReal.ofReal_le_ofReal h1
    have hsum_bdd : ∀ ω : ℕ → E, |∑ i ∈ Finset.range m, f (ω i)| ≤ (m : ℝ) * M_f := fun ω ↦ by
      calc |∑ i ∈ Finset.range m, f (ω i)| ≤ ∑ i ∈ Finset.range m, |f (ω i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range m, M_f := Finset.sum_le_sum fun i _ ↦ hbf _
        _ = (m : ℝ) * M_f := by simp
    have hmap_m : ∀ z : E, (controlledChainLaw P u hu z).map (fun ω : ℕ → E ↦ ω m) = (κ ^ m) z := by
      intro z
      rw [controlledChainLaw_def, Measure.markovChainLaw_map_eval,
        Measure.dirac_bind (Kernel.measurable _)]
    have hφ_meas : Measurable (fun y : E ↦ Real.exp (α * g y)) :=
      Real.measurable_exp.comp (measurable_const.mul hg)
    have hφ_int : ∀ z : E, Integrable (fun y : E ↦ Real.exp (α * g y)) ((κ ^ m) z) := fun z ↦
      integrable_exp_mul _ α hg hbg
    have hmeas_mono : ∀ z z' : E,
        ∫ y, Real.exp (α * g y) ∂((κ ^ m) z) ≤ K * ∫ y, Real.exp (α * g y) ∂((κ ^ m) z') := by
      intro z z'
      have h := integral_mono_measure (hmeas_le z z')
        (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
        ((hφ_int z').smul_measure ENNReal.ofReal_ne_top)
      rwa [integral_smul_measure, ENNReal.toReal_ofReal hK_pos.le, smul_eq_mul] at h
    have hpath_int : ∀ z : E, Integrable (fun ω : ℕ → E ↦
        Real.exp (α * (∑ i ∈ Finset.range m, f (ω i) + g (ω m)))) (controlledChainLaw P u hu z) :=
      fun z ↦ integrable_exp_mul _ α
        ((Finset.measurable_sum (Finset.range m) fun i _ ↦ hf.comp (measurable_pi_apply i)).add
          (hg.comp (measurable_pi_apply m)))
        fun ω ↦ le_trans (abs_add_le _ _) (add_le_add (hsum_bdd ω) (hbg _))
    have hmarg_int : ∀ z : E,
        ∫ ω, Real.exp (α * g (ω m)) ∂(controlledChainLaw P u hu z) =
          ∫ y, Real.exp (α * g y) ∂((κ ^ m) z) := by
      intro z
      rw [← integral_map (φ := fun ω : ℕ → E ↦ ω m) (f := fun y ↦ Real.exp (α * g y))
        (measurable_pi_apply m).aemeasurable hφ_meas.aestronglyMeasurable, hmap_m z]
    have hsandwich : ∀ z z' : E,
        ∫ ω, Real.exp (α * (∑ i ∈ Finset.range m, f (ω i) + g (ω m)))
          ∂(controlledChainLaw P u hu z) ≤
          (K * Real.exp (2 * |α| * ((m : ℝ) * M_f))) *
            ∫ ω, Real.exp (α * (∑ i ∈ Finset.range m, f (ω i) + g (ω m)))
              ∂(controlledChainLaw P u hu z') := by
      intro z z'
      have hup : ∫ ω, Real.exp (α * (∑ i ∈ Finset.range m, f (ω i) + g (ω m)))
          ∂(controlledChainLaw P u hu z) ≤
          Real.exp (|α| * ((m : ℝ) * M_f)) * ∫ y, Real.exp (α * g y) ∂((κ ^ m) z) := by
        rw [← hmarg_int z, ← integral_const_mul]
        refine integral_mono (hpath_int z) ((integrable_exp_mul _ α
          (hg.comp (measurable_pi_apply m)) fun ω ↦ hbg _).const_mul _) fun ω ↦ ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        have h1 : α * ∑ i ∈ Finset.range m, f (ω i) ≤ |α| * ((m : ℝ) * M_f) :=
          le_trans (le_abs_self _)
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsum_bdd ω) (abs_nonneg α))
        linarith
      have hlo : Real.exp (-|α| * ((m : ℝ) * M_f)) * ∫ y, Real.exp (α * g y) ∂((κ ^ m) z') ≤
          ∫ ω, Real.exp (α * (∑ i ∈ Finset.range m, f (ω i) + g (ω m)))
            ∂(controlledChainLaw P u hu z') := by
        rw [← hmarg_int z', ← integral_const_mul]
        refine integral_mono ((integrable_exp_mul _ α
          (hg.comp (measurable_pi_apply m)) fun ω ↦ hbg _).const_mul _) (hpath_int z') fun ω ↦ ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        have h1 : -(|α| * ((m : ℝ) * M_f)) ≤ α * ∑ i ∈ Finset.range m, f (ω i) :=
          neg_le.mp (le_trans (neg_le_abs _)
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsum_bdd ω) (abs_nonneg α)))
        linarith
      calc ∫ ω, Real.exp (α * (∑ i ∈ Finset.range m, f (ω i) + g (ω m)))
            ∂(controlledChainLaw P u hu z)
          ≤ Real.exp (|α| * ((m : ℝ) * M_f)) * (K * ∫ y, Real.exp (α * g y) ∂((κ ^ m) z')) :=
            le_trans hup (mul_le_mul_of_nonneg_left (hmeas_mono z z') (Real.exp_nonneg _))
        _ = (K * Real.exp (2 * |α| * ((m : ℝ) * M_f))) *
              (Real.exp (-|α| * ((m : ℝ) * M_f)) * ∫ y, Real.exp (α * g y) ∂((κ ^ m) z')) := by
            rw [show 2 * |α| * ((m : ℝ) * M_f) =
                  |α| * ((m : ℝ) * M_f) + |α| * ((m : ℝ) * M_f) by ring,
              Real.exp_add, show -|α| * ((m : ℝ) * M_f) = -(|α| * ((m : ℝ) * M_f)) by ring,
              Real.exp_neg]
            field_simp [(Real.exp_pos (|α| * ((m : ℝ) * M_f))).ne']
        _ ≤ (K * Real.exp (2 * |α| * ((m : ℝ) * M_f))) *
              ∫ ω, Real.exp (α * (∑ i ∈ Finset.range m, f (ω i) + g (ω m)))
                ∂(controlledChainLaw P u hu z') :=
            mul_le_mul_of_nonneg_left hlo (mul_nonneg hK_pos.le (Real.exp_nonneg _))
    rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
    · have hlog := Real.log_le_log (integral_exp_pos (hpath_int x')) (hsandwich x' x)
      rw [Real.log_mul (mul_ne_zero hK_pos.ne' (Real.exp_ne_zero _))
        (integral_exp_pos (hpath_int x)).ne',
        Real.log_mul hK_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonpos_left hlog (one_div_neg.mpr hα_neg).le
      have halg : (1 / α) * (Real.log K + 2 * |α| * ((m : ℝ) * M_f)) =
          -(2 * (m : ℝ) * M_f + Real.log K / |α|) := by
        rw [abs_of_neg hα_neg]; field_simp [hα_neg.ne]; ring
      nlinarith
    · exact absurd rfl hα
    · have hlog := Real.log_le_log (integral_exp_pos (hpath_int x)) (hsandwich x x')
      rw [Real.log_mul (mul_ne_zero hK_pos.ne' (Real.exp_ne_zero _))
        (integral_exp_pos (hpath_int x')).ne',
        Real.log_mul hK_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (one_div_pos.mpr hα_pos).le
      have halg : (1 / α) * (Real.log K + 2 * |α| * ((m : ℝ) * M_f)) =
          2 * (m : ℝ) * M_f + Real.log K / |α| := by
        rw [abs_of_pos hα_pos]; field_simp [hα_pos.ne']; ring
      nlinarith
  · have : IsEmpty E := not_nonempty_iff.mp hE
    simp [spanNorm_def, Set.range_eq_empty, hbound_nonneg]

/-- When `(ME)` holds with `m = 1`, a single application of `riskBellmanOp` maps bounded
measurable functions into `{h | spanNorm h ≤ 2 * M_f + Real.log K / |α|}`. -/
theorem spanNorm_riskBellmanOp_le_of_minorization_one
    (P : Kernel (E × U) E) [IsMarkovKernel P] {K : ℝ}
    (hME : MinorizationEquivKernel P 1 K) {f : E → ℝ} (hf : Measurable f)
    {M_f : ℝ} (hMf : 0 ≤ M_f) (hbf : ∀ x, |f x| ≤ M_f) {α : ℝ} (hα : α ≠ 0)
    (u : E → U) (hu : Measurable u) {g : E → ℝ} (hg : Measurable g)
    {C_g : ℝ} (hbg : ∀ x, |g x| ≤ C_g) :
    spanNorm (riskBellmanOp P f α u hu g) ≤ 2 * M_f + Real.log K / |α| := by
  simpa using spanNorm_iterate_riskBellmanOp_le P hME hf hMf hbf hα u hu hg hbg

/-- **Theorem 2 (Global Span Contraction under `(UE)` and `(ME)`):**
Under `UniformErgodicKernel P Δ` and `MinorizationEquivKernel P m K`, the `(m + 1)`-fold iterate
`(riskBellmanOp P f α u hu)^[m + 1]` is a global span contraction on bounded measurable functions
with contraction factor `gammaSpanContract Δ α (2 * (m : ℝ) * M_f + Real.log K / |α|) < 1`. -/
theorem spanNorm_iterate_riskBellmanOp_sub_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {m : ℕ} {K : ℝ} (hME : MinorizationEquivKernel P m K) {f : E → ℝ} (hf : Measurable f)
    {M_f : ℝ} (hMf : 0 ≤ M_f) (hbf : ∀ x, |f x| ≤ M_f) {α : ℝ} (hα : α ≠ 0)
    (u : E → U) (hu : Measurable u) {g₁ g₂ : E → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    {C_g : ℝ} (hb₁ : ∀ x, |g₁ x| ≤ C_g) (hb₂ : ∀ x, |g₂ x| ≤ C_g) :
    spanNorm (fun x ↦
        (riskBellmanOp P f α u hu)^[m + 1] g₁ x - (riskBellmanOp P f α u hu)^[m + 1] g₂ x) ≤
      gammaSpanContract Δ α (2 * (m : ℝ) * M_f + Real.log K / |α|) *
        spanNorm (fun x ↦ g₁ x - g₂ x) := by
  obtain ⟨hΔ₀, hΔ₁, _⟩ := uniformErgodicKernel_iff.mp hUE
  obtain ⟨_, hK, _⟩ := minorizationEquivKernel_iff.mp hME
  have hM₀ : 0 ≤ 2 * (m : ℝ) * M_f + Real.log K / |α| :=
    add_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg m)) hMf)
      (div_nonneg (Real.log_nonneg hK) (abs_nonneg α))
  have hnonexp : ∀ j : ℕ,
      spanNorm (fun x ↦
          (riskBellmanOp P f α u hu)^[j] g₁ x - (riskBellmanOp P f α u hu)^[j] g₂ x) ≤
        spanNorm (fun x ↦ g₁ x - g₂ x) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      exact le_trans
        (spanNorm_riskBellmanOp_sub_le_self P f hα u hu
          (iterate_riskBellmanOp_meas_bdd P hf hα u hu hg₁ hbf hb₁ j).1
          (iterate_riskBellmanOp_meas_bdd P hf hα u hu hg₂ hbf hb₂ j).1
          (iterate_riskBellmanOp_meas_bdd P hf hα u hu hg₁ hbf hb₁ j).2
          (iterate_riskBellmanOp_meas_bdd P hf hα u hu hg₂ hbf hb₂ j).2) ih
  simp only [Function.iterate_succ_apply']
  have hsp1 := spanNorm_iterate_riskBellmanOp_le P hME hf hMf hbf hα u hu hg₁ hb₁
  have hsp2 := spanNorm_iterate_riskBellmanOp_le P hME hf hMf hbf hα u hu hg₂ hb₂
  have hloc := spanNorm_riskBellmanOp_sub_le P hUE f hα u hu
    (iterate_riskBellmanOp_meas_bdd P hf hα u hu hg₁ hbf hb₁ m).1
    (iterate_riskBellmanOp_meas_bdd P hf hα u hu hg₂ hbf hb₂ m).1 hM₀
    (iterate_riskBellmanOp_meas_bdd P hf hα u hu hg₁ hbf hb₁ m).2
    (iterate_riskBellmanOp_meas_bdd P hf hα u hu hg₂ hbf hb₂ m).2 hsp1 hsp2
  exact le_trans hloc (mul_le_mul_of_nonneg_left (hnonexp m)
    (gammaSpanContract_nonneg hΔ₀ hM₀))

end TheoremTwoGlobal

/-! ### Corollaries 1 and 2: Bellman Eigenvalue Equation and Finite-Horizon Bounds -/

section CorollariesOneAndTwo

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

/-- **Corollary 1 (Existence of Bounded Solution to the Risk-Sensitive Bellman Equation):**
Under `UniformErgodicKernel P Δ`, `MinorizationEquivKernel P m K`, and `α ≠ 0`, for any measurable
control `u` and bounded measurable `f` (`|f x| ≤ M_f`), there exist `lam : ℝ` and a bounded
measurable function `w : E → ℝ` with `spanNorm w ≤ 2 * (m : ℝ) * M_f + Real.log K / |α|`
(and `spanNorm w ≤ 2 * (M_f + 1) / (1 - Δ)` whenever `spanNorm f ≤ M_f` and
`|α| ≤ (1 - Δ) * Real.log 2 / (2 * (M_f + 1))`) solving
`α * w x = α * (f x - lam) + Real.log (∫ y, Real.exp (α * w y) ∂(controlledKernel P u hu x))`. -/
theorem exists_riskBellman_solution
    (P : Kernel (E × U) E) [IsMarkovKernel P] {Δ : ℝ} (hUE : UniformErgodicKernel P Δ)
    {m : ℕ} {K : ℝ} (hME : MinorizationEquivKernel P m K) {f : E → ℝ} (hf : Measurable f)
    {M_f : ℝ} (hMf : 0 ≤ M_f) (hbf : ∀ x, |f x| ≤ M_f) {α : ℝ} (hα : α ≠ 0)
    (u : E → U) (hu : Measurable u) :
    ∃ (lam : ℝ) (w : E → ℝ),
      Measurable w ∧ (∃ C_w, ∀ x, |w x| ≤ C_w) ∧
        spanNorm w ≤ 2 * (m : ℝ) * M_f + Real.log K / |α| ∧
        (spanNorm f ≤ M_f → |α| ≤ (1 - Δ) * Real.log 2 / (2 * (M_f + 1)) →
          spanNorm w ≤ 2 * (M_f + 1) / (1 - Δ)) ∧
        ∀ x : E,
          α * w x =
            α * (f x - lam) + Real.log (∫ y, Real.exp (α * w y) ∂(controlledKernel P u hu x)) := by
  obtain ⟨hΔ₀, hΔ₁, _⟩ := uniformErgodicKernel_iff.mp hUE
  obtain ⟨hm, hK, _⟩ := minorizationEquivKernel_iff.mp hME
  set M₀ := 2 * (m : ℝ) * M_f + Real.log K / |α|
  have hM₀ : 0 ≤ M₀ :=
    add_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg m)) hMf)
      (div_nonneg (Real.log_nonneg hK) (abs_nonneg α))
  by_cases hE : Nonempty E
  · have : Nonempty E := hE
    obtain ⟨x₀⟩ := hE
    let S₀ : Set (lp (fun _ : E ↦ ℝ) ∞) :=
      {g | Measurable (g : E → ℝ) ∧ (g : E → ℝ) x₀ = 0}
    have hS₀_closed : IsClosed S₀ := by
      refine isSeqClosed_iff_isClosed.mp fun u_seq l hu_mem hlim ↦ ⟨?_, ?_⟩
      · refine measurable_of_tendsto_metrizable (f := fun n y ↦ (u_seq n : E → ℝ) y)
          (fun n ↦ (hu_mem n).1) (tendsto_pi_nhds.mpr fun y ↦ ?_)
        exact ((lp.evalCLM ℝ (fun _ : E ↦ ℝ) ⊤ y).continuous.tendsto l).comp hlim
      · have h0 : Tendsto (fun n ↦ (u_seq n : E → ℝ) x₀) atTop (𝓝 ((l : E → ℝ) x₀)) :=
          ((lp.evalCLM ℝ (fun _ : E ↦ ℝ) ⊤ x₀).continuous.tendsto l).comp hlim
        have hconst : (fun n ↦ (u_seq n : E → ℝ) x₀) = fun _ ↦ 0 := funext fun n ↦ (hu_mem n).2
        rw [hconst] at h0
        exact tendsto_nhds_unique h0 tendsto_const_nhds
    have : CompleteSpace S₀ := hS₀_closed.completeSpace_coe
    have hmem_bdd : ∀ g : S₀, ∀ x, |(g.1 : E → ℝ) x| ≤ ‖g.1‖ := fun g x ↦ by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) g.1 x
    let Φ_fun : (E → ℝ) → (E → ℝ) := fun g x ↦
      riskBellmanOp P f α u hu g x - riskBellmanOp P f α u hu g x₀
    have hΦ_bdd : ∀ g : S₀, ∀ x, |Φ_fun (g.1 : E → ℝ) x| ≤ 2 * (M_f + ‖g.1‖) := by
      intro g x
      have h1 := abs_riskBellmanOp_le P hα u hu g.2.1 hbf (hmem_bdd g) x
      have h2 := abs_riskBellmanOp_le P hα u hu g.2.1 hbf (hmem_bdd g) x₀
      calc |riskBellmanOp P f α u hu g.1 x - riskBellmanOp P f α u hu g.1 x₀|
          ≤ |riskBellmanOp P f α u hu g.1 x| + |riskBellmanOp P f α u hu g.1 x₀| := abs_sub _ _
        _ ≤ 2 * (M_f + ‖g.1‖) := by linarith
    let Φ : S₀ → S₀ := fun g ↦
      ⟨⟨Φ_fun (g.1 : E → ℝ), memℓp_infty ⟨2 * (M_f + ‖g.1‖), by
          rintro _ ⟨x, rfl⟩
          simpa [Real.norm_eq_abs] using hΦ_bdd g x⟩⟩,
       ⟨(measurable_riskBellmanOp P f hf α u hu g.2.1).sub measurable_const, by simp [Φ_fun]⟩⟩
    have : Nonempty S₀ := ⟨⟨0, ⟨measurable_const, rfl⟩⟩⟩
    have hΦ_iter : ∀ (j : ℕ) (g : S₀) (x : E),
        ((Φ^[j] g).1 : E → ℝ) x =
          (riskBellmanOp P f α u hu)^[j] (g.1 : E → ℝ) x -
            (riskBellmanOp P f α u hu)^[j] (g.1 : E → ℝ) x₀ := by
      intro j
      induction j with
      | zero => intro g x; simp [g.2.2]
      | succ j ih =>
        intro g x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hj := iterate_riskBellmanOp_meas_bdd P hf hα u hu g.2.1 hbf (hmem_bdd g) j
        have hstep : ((Φ^[j] g).1 : E → ℝ) = fun y ↦
            (riskBellmanOp P f α u hu)^[j] (g.1 : E → ℝ) y +
              (-(riskBellmanOp P f α u hu)^[j] (g.1 : E → ℝ) x₀) := by
          ext y; rw [ih g y, sub_eq_add_neg]
        have hint : ∀ z, Integrable
            (fun y ↦ Real.exp (α * ((riskBellmanOp P f α u hu)^[j] (g.1 : E → ℝ) y)))
            (controlledKernel P u hu z) := fun z ↦
          integrable_exp_mul _ α hj.1 hj.2
        dsimp [Φ, Φ_fun]
        rw [hstep, riskBellmanOp_add_const P f hα u hu hint,
          riskBellmanOp_add_const P f hα u hu hint]
        ring
    set γ := gammaSpanContract Δ α M₀
    have hγ₀ : 0 ≤ γ := gammaSpanContract_nonneg hΔ₀ hM₀
    have hγ₁ : γ < 1 := gammaSpanContract_lt_one hΔ₁
    have hΦ_pow_contr : ∀ (r : ℕ) (g₁ g₂ : S₀),
        dist (Φ^[r * (m + 1)] g₁) (Φ^[r * (m + 1)] g₂) ≤ (2 * γ ^ r) * dist g₁ g₂ := by
      intro r
      have hspan_r : ∀ (g₁ g₂ : S₀),
          spanNorm (fun x ↦
              (riskBellmanOp P f α u hu)^[r * (m + 1)] (g₁.1 : E → ℝ) x -
              (riskBellmanOp P f α u hu)^[r * (m + 1)] (g₂.1 : E → ℝ) x) ≤
            γ ^ r * spanNorm (fun x ↦ (g₁.1 : E → ℝ) x - (g₂.1 : E → ℝ) x) := by
        intro g₁ g₂
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Nat.succ_mul, Nat.add_comm (r * (m + 1)) (m + 1),
            Function.iterate_add_apply (riskBellmanOp P f α u hu) (m + 1) (r * (m + 1)),
            Function.iterate_add_apply (riskBellmanOp P f α u hu) (m + 1) (r * (m + 1))]
          have hr1 := iterate_riskBellmanOp_meas_bdd P hf hα u hu g₁.2.1 hbf (hmem_bdd g₁)
            (r * (m + 1))
          have hr2 := iterate_riskBellmanOp_meas_bdd P hf hα u hu g₂.2.1 hbf (hmem_bdd g₂)
            (r * (m + 1))
          have hstep := spanNorm_iterate_riskBellmanOp_sub_le P hUE hME hf hMf hbf hα u hu
            hr1.1 hr2.1
            (C_g := max (((r * (m + 1) : ℕ) : ℝ) * M_f + ‖g₁.1‖)
              (((r * (m + 1) : ℕ) : ℝ) * M_f + ‖g₂.1‖))
            (fun y ↦ le_trans (hr1.2 y) (le_max_left _ _))
            (fun y ↦ le_trans (hr2.2 y) (le_max_right _ _))
          rw [pow_succ']
          calc spanNorm (fun x ↦
                (riskBellmanOp P f α u hu)^[m + 1]
                  ((riskBellmanOp P f α u hu)^[r * (m + 1)] (g₁.1 : E → ℝ)) x -
                (riskBellmanOp P f α u hu)^[m + 1]
                  ((riskBellmanOp P f α u hu)^[r * (m + 1)] (g₂.1 : E → ℝ)) x)
              ≤ γ * spanNorm (fun x ↦
                  (riskBellmanOp P f α u hu)^[r * (m + 1)] (g₁.1 : E → ℝ) x -
                  (riskBellmanOp P f α u hu)^[r * (m + 1)] (g₂.1 : E → ℝ) x) := hstep
            _ ≤ γ * (γ ^ r * spanNorm (fun x ↦ (g₁.1 : E → ℝ) x - (g₂.1 : E → ℝ) x)) :=
                mul_le_mul_of_nonneg_left ihr hγ₀
            _ = γ * γ ^ r * spanNorm (fun x ↦ (g₁.1 : E → ℝ) x - (g₂.1 : E → ℝ) x) := by ring
      intro g₁ g₂
      rw [Subtype.dist_eq, dist_eq_norm]
      refine lp.norm_le_of_forall_le
        (mul_nonneg (mul_nonneg two_pos.le (pow_nonneg hγ₀ r)) dist_nonneg) fun x ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, hΦ_iter, hΦ_iter]
      have hr1 := iterate_riskBellmanOp_meas_bdd P hf hα u hu g₁.2.1 hbf (hmem_bdd g₁)
        (r * (m + 1))
      have hr2 := iterate_riskBellmanOp_meas_bdd P hf hα u hu g₂.2.1 hbf (hmem_bdd g₂)
        (r * (m + 1))
      set H₁ := (riskBellmanOp P f α u hu)^[r * (m + 1)] (g₁.1 : E → ℝ)
      set H₂ := (riskBellmanOp P f α u hu)^[r * (m + 1)] (g₂.1 : E → ℝ)
      have hdiff_bdd : BddBelow (Set.range fun y ↦ H₁ y - H₂ y) ∧
          BddAbove (Set.range fun y ↦ H₁ y - H₂ y) :=
        bdd_of_abs_le fun y ↦ le_trans (abs_sub _ _) (add_le_add (hr1.2 y) (hr2.2 y))
      have h12_bdd : ∀ y, |(g₁.1 : E → ℝ) y - (g₂.1 : E → ℝ) y| ≤ ‖g₁.1 - g₂.1‖ := fun y ↦ by
        simpa [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
          lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (g₁.1 - g₂.1) y
      calc |(H₁ x - H₁ x₀) - (H₂ x - H₂ x₀)|
          = |(H₁ x - H₂ x) - (H₁ x₀ - H₂ x₀)| := by ring_nf
        _ ≤ spanNorm (fun y ↦ H₁ y - H₂ y) := abs_sub_le_spanNorm hdiff_bdd x x₀
        _ ≤ γ ^ r * spanNorm (fun y ↦ (g₁.1 : E → ℝ) y - (g₂.1 : E → ℝ) y) := hspan_r g₁ g₂
        _ ≤ γ ^ r * (2 * ‖g₁.1 - g₂.1‖) :=
            mul_le_mul_of_nonneg_left (spanNorm_le_two_mul_bound h12_bdd) (pow_nonneg hγ₀ r)
        _ = 2 * γ ^ r * dist g₁ g₂ := by rw [Subtype.dist_eq, dist_eq_norm]; ring
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hγ₁
    have hcontr : ContractingWith ⟨2 * γ ^ r, mul_nonneg two_pos.le (pow_nonneg hγ₀ r)⟩
        (Φ^[r * (m + 1)]) := by
      refine ⟨Subtype.mk_lt_mk.mpr (by change 2 * γ ^ r < 1; linarith),
        LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
      exact hΦ_pow_contr r g₁ g₂
    set w₀ : S₀ := hcontr.fixedPoint (Φ^[r * (m + 1)])
    have hfix : Φ w₀ = w₀ := ContractingWith.isFixedPt_fixedPoint_iterate hcontr
    set w : E → ℝ := (w₀.1 : E → ℝ)
    set lam : ℝ := riskBellmanOp P f α u hu w x₀
    have hw_eq : ∀ x : E, riskBellmanOp P f α u hu w x = w x + lam := by
      intro x
      have h1 : ((Φ w₀).1 : E → ℝ) x = (w₀.1 : E → ℝ) x :=
        congr_arg (fun g : S₀ ↦ (g.1 : E → ℝ) x) hfix
      dsimp [Φ, Φ_fun, w, lam] at h1 ⊢
      linarith
    have hw_span : spanNorm w ≤ M₀ := by
      have hm_eq : ((Φ^[m] w₀).1 : E → ℝ) = w :=
        congr_arg (fun g : S₀ ↦ (g.1 : E → ℝ)) (Function.IsFixedPt.iterate hfix m)
      rw [← hm_eq]
      have hfun_eq : ((Φ^[m] w₀).1 : E → ℝ) = fun x ↦
          (riskBellmanOp P f α u hu)^[m] w x + (-(riskBellmanOp P f α u hu)^[m] w x₀) := by
        ext x; rw [hΦ_iter m w₀ x]; ring
      rw [hfun_eq]
      have hm_bdd := (iterate_riskBellmanOp_meas_bdd P hf hα u hu w₀.2.1 hbf (hmem_bdd w₀) m).2
      rw [spanNorm_add_const _ _ (bdd_of_abs_le hm_bdd)]
      exact spanNorm_iterate_riskBellmanOp_le P hME hf hMf hbf hα u hu w₀.2.1 (hmem_bdd w₀)
    refine ⟨lam, w, w₀.2.1, ⟨‖w₀.1‖, hmem_bdd w₀⟩, hw_span, ?_, ?_⟩
    · intro hspf hα_small
      set R := 2 * (M_f + 1) / (1 - Δ)
      have hR_pos : 0 < R := div_pos (by linarith) (sub_pos.mpr hΔ₁)
      let B_R : Set S₀ := {g | spanNorm (g.1 : E → ℝ) ≤ R}
      have hBR_closed : IsClosed B_R := by
        refine isSeqClosed_iff_isClosed.mp fun u_seq l hu_mem hlim ↦
          spanNorm_le_of_forall_sub_le fun x y ↦ ?_
        have hx : Tendsto (fun n ↦ (u_seq n : S₀).1 x) atTop (𝓝 ((l.1 : E → ℝ) x)) :=
          ((lp.evalCLM ℝ (fun _ : E ↦ ℝ) ⊤ x).continuous.tendsto l.1).comp
            (tendsto_subtype_rng.mp hlim)
        have hy : Tendsto (fun n ↦ (u_seq n : S₀).1 y) atTop (𝓝 ((l.1 : E → ℝ) y)) :=
          ((lp.evalCLM ℝ (fun _ : E ↦ ℝ) ⊤ y).continuous.tendsto l.1).comp
            (tendsto_subtype_rng.mp hlim)
        refine le_of_tendsto_of_tendsto (hx.sub hy) tendsto_const_nhds
          (Eventually.of_forall fun n ↦ ?_)
        have hb_n := bdd_of_abs_le (hmem_bdd (u_seq n))
        exact le_trans (le_trans (le_abs_self _) (abs_sub_le_spanNorm hb_n x y)) (hu_mem n)
      have hBR_maps : MapsTo Φ B_R B_R := by
        intro g hg
        have hsmall := (spanNorm_riskBellmanOp_smallAlpha_le P hUE hMf hbf hspf hα hα_small
          u hu g.2.1 (hmem_bdd g) hg).2
        have hψ_bdd : ∀ x, |riskBellmanOp P f α u hu (g.1 : E → ℝ) x| ≤ M_f + ‖g.1‖ :=
          abs_riskBellmanOp_le P hα u hu g.2.1 hbf (hmem_bdd g)
        have hfun_eq : ((Φ g).1 : E → ℝ) = fun x ↦
            riskBellmanOp P f α u hu (g.1 : E → ℝ) x -
              riskBellmanOp P f α u hu (g.1 : E → ℝ) x₀ := by
          ext x; dsimp [Φ, Φ_fun]
        change spanNorm ((Φ g).1 : E → ℝ) ≤ R
        rw [hfun_eq, show (fun x ↦ riskBellmanOp P f α u hu (g.1 : E → ℝ) x -
            riskBellmanOp P f α u hu (g.1 : E → ℝ) x₀) = fun x ↦
            riskBellmanOp P f α u hu (g.1 : E → ℝ) x +
              (-riskBellmanOp P f α u hu (g.1 : E → ℝ) x₀) by ext x; ring,
          spanNorm_add_const _ _ (bdd_of_abs_le hψ_bdd)]
        exact hsmall
      have : CompleteSpace B_R := hBR_closed.completeSpace_coe
      have hBR_maps_iter : MapsTo (Φ^[r * (m + 1)]) B_R B_R := hBR_maps.iterate (r * (m + 1))
      have hcontr_R := hcontr.restrict hBR_maps_iter
      let z₀ : B_R := ⟨⟨0, ⟨measurable_const, rfl⟩⟩, by
        change spanNorm (((0 : lp (fun _ : E ↦ ℝ) ∞) : E → ℝ)) ≤ R
        rw [lp.coeFn_zero]
        change spanNorm (fun _ : E ↦ (0 : ℝ)) ≤ R
        rw [spanNorm_const]
        exact hR_pos.le⟩
      have : Nonempty B_R := ⟨z₀⟩
      set w_R : B_R := hcontr_R.fixedPoint (hBR_maps_iter.restrict (Φ^[r * (m + 1)]) B_R B_R)
      have hfix_R : (Φ^[r * (m + 1)]) w_R.1 = w_R.1 :=
        congr_arg Subtype.val hcontr_R.fixedPoint_isFixedPt
      have heq_w : w_R.1 = w₀ := hcontr.fixedPoint_unique' hfix_R hcontr.fixedPoint_isFixedPt
      change spanNorm (w₀.1 : E → ℝ) ≤ R
      rw [← heq_w]
      exact w_R.2
    · intro x
      have hx := hw_eq x
      rw [riskBellmanOp_def] at hx
      have halg : α * (f x + (1 / α) * Real.log
          (∫ y, Real.exp (α * w y) ∂(controlledKernel P u hu x))) = α * (w x + lam) := by
        rw [hx]
      have hmul : α * (f x + (1 / α) * Real.log
          (∫ y, Real.exp (α * w y) ∂(controlledKernel P u hu x))) =
          α * (f x - lam) + Real.log (∫ y, Real.exp (α * w y) ∂(controlledKernel P u hu x)) +
            α * lam := by
        field_simp [hα]; ring
      linarith
  · have : IsEmpty E := not_nonempty_iff.mp hE
    refine ⟨0, fun _ ↦ 0, measurable_const, ⟨0, fun x ↦ IsEmpty.elim ‹IsEmpty E› x⟩, ?_, ?_, ?_⟩
    · simp [spanNorm_def, Set.range_eq_empty, hM₀]
    · intro _ _; simp [spanNorm_def, Set.range_eq_empty,
        div_nonneg (by linarith : 0 ≤ 2 * (M_f + 1)) (sub_nonneg.mpr hΔ₁.le)]
    · intro x; exact IsEmpty.elim ‹IsEmpty E› x

/-- **Corollary 2 (Part 1, Iterated Bellman Equation):**
For any `k : ℕ`, `x : E`, `u`, `f`, and solution `(lam, w)` of the risk-sensitive Bellman equation,
`α * w x = -(k : ℝ) * α * lam + Real.log E_x^u[exp(α (∑_{i<k} f(X_i) + w(X_k)))]`. -/
theorem riskBellman_solution_iterate_eq
    (P : Kernel (E × U) E) [IsMarkovKernel P] {f : E → ℝ} (hf : Measurable f)
    {C_f : ℝ} (hbf : ∀ x, |f x| ≤ C_f) {α : ℝ} (hα : α ≠ 0)
    (u : E → U) (hu : Measurable u) {lam : ℝ} {w : E → ℝ}
    (hw_meas : Measurable w) {C_w : ℝ} (hbw : ∀ x, |w x| ≤ C_w)
    (hsol : ∀ x : E,
      α * w x = α * (f x - lam) + Real.log (∫ y, Real.exp (α * w y) ∂(controlledKernel P u hu x)))
    (k : ℕ) (x : E) :
    α * w x =
      -(k : ℝ) * α * lam +
        Real.log
          (∫ ω, Real.exp (α * (∑ i ∈ Finset.range k, f (ω i) + w (ω k)))
            ∂(controlledChainLaw P u hu x)) := by
  have hstep : ∀ y, riskBellmanOp P f α u hu w y = w y + lam := by
    intro y
    rw [riskBellmanOp_def]
    have h1 := hsol y
    have h2 : α * (f y + (1 / α) * Real.log
        (∫ z, Real.exp (α * w z) ∂(controlledKernel P u hu y))) =
        α * (f y - lam) + Real.log (∫ z, Real.exp (α * w z) ∂(controlledKernel P u hu y)) +
          α * lam := by
      field_simp [hα]; ring
    exact mul_left_cancel₀ hα (by linarith)
  have hiter_shift : ∀ j y, (riskBellmanOp P f α u hu)^[j] w y = w y + (j : ℝ) * lam := by
    intro j
    induction j with
    | zero => intro y; simp
    | succ j ih =>
      intro y
      rw [Function.iterate_succ_apply']
      have hfun : (riskBellmanOp P f α u hu)^[j] w = fun z ↦ w z + (j : ℝ) * lam := by
        ext z; exact ih z
      rw [hfun, riskBellmanOp_add_const P f hα u hu
        (fun z ↦ integrable_exp_mul _ α hw_meas hbw), hstep y]
      push_cast; ring
  have heq := iterate_riskBellmanOp_eq P hf hα u hu hw_meas
    (fun y ↦ le_trans (hbf y) (le_max_left _ _))
    (fun y ↦ le_trans (hbw y) (le_max_right _ _)) k x
  rw [hiter_shift k x] at heq
  have hmul : α * (w x + (k : ℝ) * lam) =
      α * ((1 / α) * Real.log
        (∫ ω, Real.exp (α * (∑ i ∈ Finset.range k, f (ω i) + w (ω k)))
          ∂(controlledChainLaw P u hu x))) := by rw [heq]
  have hcancel : α * ((1 / α) * Real.log
      (∫ ω, Real.exp (α * (∑ i ∈ Finset.range k, f (ω i) + w (ω k)))
        ∂(controlledChainLaw P u hu x))) =
      Real.log (∫ ω, Real.exp (α * (∑ i ∈ Finset.range k, f (ω i) + w (ω k)))
        ∂(controlledChainLaw P u hu x)) := by field_simp [hα]
  linarith

theorem abs_eigenvalue_sub_finite_horizon_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] {f : E → ℝ} (hf : Measurable f)
    {C_f : ℝ} (hbf : ∀ x, |f x| ≤ C_f) {α : ℝ} (hα : α ≠ 0)
    (u : E → U) (hu : Measurable u) {lam : ℝ} {w : E → ℝ}
    (hw_meas : Measurable w) {C_w B_sp : ℝ} (hbw : ∀ x, |w x| ≤ C_w) (hsp : spanNorm w ≤ B_sp)
    (hsol : ∀ x : E,
      α * w x = α * (f x - lam) + Real.log (∫ y, Real.exp (α * w y) ∂(controlledKernel P u hu x)))
    (k : ℕ) (x : E) :
    |(k : ℝ) * lam -
      (1 / α) * Real.log
        (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i)) ∂(controlledChainLaw P u hu x))| ≤
      B_sp := by
  have hit := riskBellman_solution_iterate_eq P hf hbf hα u hu hw_meas hbw hsol k x
  have hw_diff : ∀ y, |w y - w x| ≤ B_sp := fun y ↦
    le_trans (abs_sub_le_spanNorm (bdd_of_abs_le hbw) y x) hsp
  have hsum_meas : Measurable (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range k, f (ω i)) :=
    Finset.measurable_sum (Finset.range k) fun i _ ↦ hf.comp (measurable_pi_apply i)
  have hsum_bdd : ∀ ω : ℕ → E, |∑ i ∈ Finset.range k, f (ω i)| ≤ (k : ℝ) * C_f := fun ω ↦ by
    calc |∑ i ∈ Finset.range k, f (ω i)| ≤ ∑ i ∈ Finset.range k, |f (ω i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range k, C_f := Finset.sum_le_sum fun i _ ↦ hbf _
      _ = (k : ℝ) * C_f := by simp
  have hint_f := integrable_exp_mul (controlledChainLaw P u hu x) α hsum_meas hsum_bdd
  have hint_fw : Integrable (fun ω : ℕ → E ↦
      Real.exp (α * (∑ i ∈ Finset.range k, f (ω i) + w (ω k))))
      (controlledChainLaw P u hu x) :=
    integrable_exp_mul (controlledChainLaw P u hu x) α
      (hsum_meas.add (hw_meas.comp (measurable_pi_apply k)))
      fun ω ↦ le_trans (abs_add_le _ _) (add_le_add (hsum_bdd ω) (hbw _))
  have hlo : Real.exp (α * w x - |α| * B_sp) *
      ∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i)) ∂(controlledChainLaw P u hu x) ≤
      ∫ ω, Real.exp (α * (∑ i ∈ Finset.range k, f (ω i) + w (ω k)))
        ∂(controlledChainLaw P u hu x) := by
    rw [← integral_const_mul]
    refine integral_mono (hint_f.const_mul _) hint_fw fun ω ↦ ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : -(|α| * B_sp) ≤ α * (w (ω k) - w x) := neg_le.mp (le_trans (neg_le_abs _)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_diff (ω k)) (abs_nonneg α)))
    linarith
  have hhi : ∫ ω, Real.exp (α * (∑ i ∈ Finset.range k, f (ω i) + w (ω k)))
      ∂(controlledChainLaw P u hu x) ≤
      Real.exp (α * w x + |α| * B_sp) *
        ∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i)) ∂(controlledChainLaw P u hu x) := by
    rw [← integral_const_mul]
    refine integral_mono hint_fw (hint_f.const_mul _) fun ω ↦ ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : α * (w (ω k) - w x) ≤ |α| * B_sp := le_trans (le_abs_self _)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_diff (ω k)) (abs_nonneg α))
    linarith
  have hlog_lo := Real.log_le_log (mul_pos (Real.exp_pos _) (integral_exp_pos hint_f)) hlo
  have hlog_hi := Real.log_le_log (integral_exp_pos hint_fw) hhi
  rw [Real.log_mul (Real.exp_ne_zero _) (integral_exp_pos hint_f).ne', Real.log_exp]
    at hlog_lo hlog_hi
  have hlog_diff : |Real.log
      (∫ ω, Real.exp (α * (∑ i ∈ Finset.range k, f (ω i) + w (ω k)))
        ∂(controlledChainLaw P u hu x)) -
      (α * w x + Real.log
        (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i))
          ∂(controlledChainLaw P u hu x)))| ≤ |α| * B_sp :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hrel : (k : ℝ) * lam -
      (1 / α) * Real.log
        (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i)) ∂(controlledChainLaw P u hu x)) =
      (1 / α) * (Real.log
        (∫ ω, Real.exp (α * (∑ i ∈ Finset.range k, f (ω i) + w (ω k)))
          ∂(controlledChainLaw P u hu x)) -
        (α * w x + Real.log
          (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i))
            ∂(controlledChainLaw P u hu x)))) := by
    have h1 : Real.log
        (∫ ω, Real.exp (α * (∑ i ∈ Finset.range k, f (ω i) + w (ω k)))
          ∂(controlledChainLaw P u hu x)) = α * w x + (k : ℝ) * α * lam := by linarith
    rw [h1]; field_simp [hα]; ring
  rw [hrel, abs_mul, one_div, abs_inv]
  calc |α|⁻¹ * |Real.log
        (∫ ω, Real.exp (α * (∑ i ∈ Finset.range k, f (ω i) + w (ω k)))
          ∂(controlledChainLaw P u hu x)) -
        (α * w x + Real.log
          (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i))
            ∂(controlledChainLaw P u hu x)))|
      ≤ |α|⁻¹ * (|α| * B_sp) := mul_le_mul_of_nonneg_left hlog_diff (inv_nonneg.mpr (abs_nonneg α))
    _ = B_sp := inv_mul_cancel_left₀ (abs_ne_zero.mpr hα) B_sp

/-- **Corollary 2 (Part 2, Finite-Horizon Eigenvalue Comparison):**
For two controls `u₁, u₂` with Bellman solutions `(lam₁, w₁)` and `(lam₂, w₂)` whose span seminorms
are bounded by `B_sp`,
`(k : ℝ) * |lam₁ - lam₂| ≤ |(1 / α) * ln E_x^{u₁}[exp(α ∑_{i<k} f(X_i))] -`
`(1 / α) * ln E_x^{u₂}[exp(α ∑_{i<k} f(X_i))]| + 2 * B_sp`. -/
theorem abs_riskBellman_eigenvalue_sub_le
    (P : Kernel (E × U) E) [IsMarkovKernel P] {f : E → ℝ} (hf : Measurable f)
    {C_f : ℝ} (hbf : ∀ x, |f x| ≤ C_f) {α : ℝ} (hα : α ≠ 0)
    (u₁ : E → U) (hu₁ : Measurable u₁) (u₂ : E → U) (hu₂ : Measurable u₂)
    {lam₁ lam₂ : ℝ} {w₁ w₂ : E → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    {C_w B_sp : ℝ} (hbw₁ : ∀ x, |w₁ x| ≤ C_w) (hbw₂ : ∀ x, |w₂ x| ≤ C_w)
    (hsp₁ : spanNorm w₁ ≤ B_sp) (hsp₂ : spanNorm w₂ ≤ B_sp)
    (hsol₁ : ∀ x : E,
      α * w₁ x =
        α * (f x - lam₁) + Real.log (∫ y, Real.exp (α * w₁ y) ∂(controlledKernel P u₁ hu₁ x)))
    (hsol₂ : ∀ x : E,
      α * w₂ x =
        α * (f x - lam₂) + Real.log (∫ y, Real.exp (α * w₂ y) ∂(controlledKernel P u₂ hu₂ x)))
    (k : ℕ) (x : E) :
    (k : ℝ) * |lam₁ - lam₂| ≤
      |(1 / α) * Real.log
          (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i)) ∂(controlledChainLaw P u₁ hu₁ x)) -
        (1 / α) * Real.log
          (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i)) ∂(controlledChainLaw P u₂ hu₂ x))| +
        2 * B_sp := by
  have he₁ := abs_eigenvalue_sub_finite_horizon_le P hf hbf hα u₁ hu₁ hw₁ hbw₁ hsp₁ hsol₁ k x
  have he₂ := abs_eigenvalue_sub_finite_horizon_le P hf hbf hα u₂ hu₂ hw₂ hbw₂ hsp₂ hsol₂ k x
  set L₁ := (1 / α) * Real.log
    (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i)) ∂(controlledChainLaw P u₁ hu₁ x))
  set L₂ := (1 / α) * Real.log
    (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i)) ∂(controlledChainLaw P u₂ hu₂ x))
  have hmul : (k : ℝ) * |lam₁ - lam₂| = |(k : ℝ) * lam₁ - (k : ℝ) * lam₂| := by
    rw [← mul_sub, abs_mul, Nat.abs_cast]
  rw [hmul]
  have htri : |(k : ℝ) * lam₁ - (k : ℝ) * lam₂| ≤
      |(k : ℝ) * lam₁ - L₁| + |L₁ - L₂| + |L₂ - (k : ℝ) * lam₂| := by
    calc |(k : ℝ) * lam₁ - (k : ℝ) * lam₂|
        = |((k : ℝ) * lam₁ - L₁) + (L₁ - L₂) + (L₂ - (k : ℝ) * lam₂)| := by ring_nf
      _ ≤ |((k : ℝ) * lam₁ - L₁) + (L₁ - L₂)| + |L₂ - (k : ℝ) * lam₂| := abs_add_le _ _
      _ ≤ |(k : ℝ) * lam₁ - L₁| + |L₁ - L₂| + |L₂ - (k : ℝ) * lam₂| :=
          add_le_add (abs_add_le _ _) le_rfl
  rw [abs_sub_comm L₂] at htri
  linarith

theorem tendsto_scaled_log_integral_exp
    (P : Kernel (E × U) E) [IsMarkovKernel P] {f : E → ℝ} (hf : Measurable f)
    {C_f : ℝ} (hbf : ∀ x, |f x| ≤ C_f) {α : ℝ} (hα : α ≠ 0)
    (v : E → U) (hv : Measurable v) {lam : ℝ} {w : E → ℝ}
    (hw_meas : Measurable w) {C_w B_sp : ℝ} (hbw : ∀ x, |w x| ≤ C_w) (hsp : spanNorm w ≤ B_sp)
    (hsol : ∀ x : E,
      α * w x = α * (f x - lam) + Real.log (∫ y, Real.exp (α * w y) ∂(controlledKernel P v hv x)))
    (x : E) :
    Tendsto
      (fun k : ℕ ↦
        (1 / (α * (k : ℝ))) *
          Real.log
            (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i))
              ∂(controlledChainLaw P v hv x))) atTop (𝓝 lam) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hzero : Tendsto (fun k : ℕ ↦ B_sp / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have he := abs_eigenvalue_sub_finite_horizon_le P hf hbf hα v hv hw_meas hbw hsp hsol k x
  rw [Real.dist_eq]
  have hrel : (1 / (α * (k : ℝ))) *
      Real.log
        (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i))
          ∂(controlledChainLaw P v hv x)) - lam =
      ((1 / α) * Real.log
        (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i))
          ∂(controlledChainLaw P v hv x)) - (k : ℝ) * lam) / (k : ℝ) := by
    field_simp [hα, hk_pos.ne']
  rw [hrel, abs_div, Nat.abs_cast, abs_sub_comm _ ((k : ℝ) * lam)]
  exact div_le_div_of_nonneg_right he hk_pos.le

theorem liminf_scaled_log_integral_exp_eq
    (P : Kernel (E × U) E) [IsMarkovKernel P] {f : E → ℝ} (hf : Measurable f)
    {C_f : ℝ} (hbf : ∀ x, |f x| ≤ C_f) {α : ℝ} (hα : α ≠ 0)
    (v : E → U) (hv : Measurable v) {lam : ℝ} {w : E → ℝ}
    (hw_meas : Measurable w) {C_w B_sp : ℝ} (hbw : ∀ x, |w x| ≤ C_w) (hsp : spanNorm w ≤ B_sp)
    (hsol : ∀ x : E,
      α * w x = α * (f x - lam) + Real.log (∫ y, Real.exp (α * w y) ∂(controlledKernel P v hv x)))
    (x : E) :
    Filter.liminf
      (fun k : ℕ ↦
        (1 / (α * (k : ℝ))) *
          Real.log
            (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, f (ω i))
              ∂(controlledChainLaw P v hv x))) atTop = lam :=
  (tendsto_scaled_log_integral_exp P hf hbf hα v hv hw_meas hbw hsp hsol x).liminf_eq

end CorollariesOneAndTwo

end Papers.arxiv_2412_00587
