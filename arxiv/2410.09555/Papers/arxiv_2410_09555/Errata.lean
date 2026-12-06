module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdoulaye Ndiaye, "Parallel Execution Fee
   Mechanisms", arXiv:2410.09555 (v1), https://arxiv.org/abs/2410.09555. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.MM1Sojourn
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2410_09555.Model
public import Papers.arxiv_2410_09555.OptimalPricing
public import Papers.arxiv_2410_09555.RevenueMaximization
import Papers.arxiv_2410_09555.WelfareMaximization

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

Compiling genuine-carrier counterexamples for the compiled discrepancies in Abdoulaye Ndiaye,
*Parallel Execution Fee Mechanisms* (`arXiv:2410.09555v1`, `FCW_25.tex`), together with
joint-satisfiability witnesses for the multi-queue market model under Proposition 1,
Proposition 2, and Proposition 3, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_09555

open scoped BigOperators

/-! ### 1. Counterexamples for Compiled Discrepancies (`arXiv:2410.09555v1`) -/

/-- Counterexample for Appendix A (`FCW_25.tex`, Section A.1): writing the stationary sojourn
density of a unit-rate $M/M/1$ queue with arrival rate $\lambda \in (0, 1)$ as
$\lambda e^{-\lambda t}$ instead of $(1 - \lambda) e^{-(1 - \lambda) t}$ yields intermediate
formulas $c / \lambda$ and $\lambda / (d + \lambda)$ that differ from the true $M/M/1$ sojourn
expectations $c / (1 - \lambda)$ and $(1 - \lambda) / (1 + d - \lambda)$ whenever
$\lambda \ne 1 / 2$. -/
theorem appendix_intermediate_rate_counterexample {c d lam : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hne : lam ≠ 1 / 2) :
    (∫ t, c * t ∂ProbabilityTheory.mm1SojournMeasure lam 1) = c / (1 - lam) ∧
    c / lam ≠ (∫ t, c * t ∂ProbabilityTheory.mm1SojournMeasure lam 1) ∧
    (∫ t, Real.exp (-d * t) ∂ProbabilityTheory.mm1SojournMeasure lam 1) =
      (1 - lam) / (1 + d - lam) ∧
    lam / (d + lam) ≠ (∫ t, Real.exp (-d * t) ∂ProbabilityTheory.mm1SojournMeasure lam 1) := by
  have hsub_pos : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hlin : (∫ t, c * t ∂ProbabilityTheory.mm1SojournMeasure lam 1) = c / (1 - lam) :=
    ProbabilityTheory.integral_const_mul_mm1SojournMeasure hlam.1.le hlam.2 c
  have hexp :
      (∫ t, Real.exp (-d * t) ∂ProbabilityTheory.mm1SojournMeasure lam 1) =
        (1 - lam) / (1 + d - lam) := by
    rw [ProbabilityTheory.integral_exp_neg_mul_mm1SojournMeasure hlam.1.le hlam.2 hd.le]
    congr 1; ring
  refine ⟨hlin, ?_, hexp, ?_⟩
  · rw [hlin]; intro heq
    rw [div_eq_div_iff hlam.1.ne' hsub_pos.ne'] at heq
    have h1 : 1 - lam = lam := mul_left_cancel₀ hc.ne' heq
    exact hne (by linarith)
  · rw [hexp]; intro heq
    have hden1 : 0 < d + lam := add_pos hd hlam.1
    have hden2 : 0 < 1 + d - lam := by linarith
    rw [div_eq_div_iff hden1.ne' hden2.ne'] at heq
    have h1 : lam * d = (1 - lam) * d := by linarith
    have h2 : lam = 1 - lam := mul_right_cancel₀ hd.ne' h1
    exact hne (by linarith)

/-- Concrete evaluation witness for `appendix_intermediate_rate_counterexample` at
$(\lambda, c, d) = (1 / 3, 1, 1)$. -/
theorem appendix_intermediate_rate_concrete_witness :
    (∫ t, (1 : ℝ) * t ∂ProbabilityTheory.mm1SojournMeasure (1 / 3) 1) = 3 / 2 ∧
    (1 : ℝ) / (1 / 3) ≠ (∫ t, (1 : ℝ) * t ∂ProbabilityTheory.mm1SojournMeasure (1 / 3) 1) ∧
    (∫ t, Real.exp (-(1 : ℝ) * t) ∂ProbabilityTheory.mm1SojournMeasure (1 / 3) 1) = 2 / 5 ∧
    (1 / 3 : ℝ) / (1 + 1 / 3) ≠
      (∫ t, Real.exp (-(1 : ℝ) * t) ∂ProbabilityTheory.mm1SojournMeasure (1 / 3) 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := appendix_intermediate_rate_counterexample
    (c := 1) (d := 1) (lam := 1 / 3) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact ⟨by rw [h1]; norm_num, h2, by rw [h3]; norm_num, h4⟩

private lemma hasDerivAt_isoelastic_primitive {Λ ε lam : ℝ}
    (hΛ : 0 < Λ) (hε : 1 < ε) (hlam : 0 < lam) :
    HasDerivAt (fun x ↦ (x / Λ) ^ (1 - 1 / ε) / (1 - 1 / ε))
      ((1 / Λ) * (lam / Λ) ^ (-1 / ε)) lam := by
  have hexp_ne : 1 - 1 / ε ≠ 0 := by
    have h1 : 1 / ε < 1 := (div_lt_one (by linarith)).mpr hε
    linarith
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / Λ) (1 / Λ) lam := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id lam).mul_const Λ⁻¹
  have hpow := (Real.hasDerivAt_rpow_const (p := 1 - 1 / ε)
    (Or.inl (div_pos hlam hΛ).ne')).comp lam hdiv
  have hscaled : HasDerivAt (fun x ↦ (x / Λ) ^ (1 - 1 / ε) / (1 - 1 / ε))
      (((1 - 1 / ε) * (lam / Λ) ^ (1 - 1 / ε - 1) * (1 / Λ)) / (1 - 1 / ε)) lam :=
    hpow.div_const (1 - 1 / ε)
  convert hscaled using 1
  have hexp_sub : 1 - 1 / ε - 1 = -1 / ε := by ring
  rw [hexp_sub]
  field_simp [hexp_ne]

/-- Counterexample for Section 4.3 (`FCW_25.tex`, Section 4.3): the isoelastic gross value
primitive $V(\lambda) = (\lambda / \Lambda)^{1 - 1/\varepsilon} / (1 - 1/\varepsilon)$ with
$\Lambda > 0$, $\varepsilon > 1$, and $\lambda > 0$ has derivative
$(1 / \Lambda)(\lambda / \Lambda)^{-1/\varepsilon}$, which differs from both
$(\lambda / \Lambda)^{-1/\varepsilon}$ and $\Lambda \lambda^{-1/\varepsilon}$ whenever
$\Lambda \ne 1$. -/
theorem isoelastic_primitive_derivative_counterexample {Λ ε lam : ℝ}
    (hΛ : 0 < Λ) (hε : 1 < ε) (hlam : 0 < lam) (hΛ_ne : Λ ≠ 1) :
    HasDerivAt (fun x ↦ (x / Λ) ^ (1 - 1 / ε) / (1 - 1 / ε))
      ((1 / Λ) * (lam / Λ) ^ (-1 / ε)) lam ∧
    (1 / Λ) * (lam / Λ) ^ (-1 / ε) ≠ (lam / Λ) ^ (-1 / ε) ∧
    (1 / Λ) * (lam / Λ) ^ (-1 / ε) ≠ Λ * lam ^ (-1 / ε) := by
  refine ⟨hasDerivAt_isoelastic_primitive hΛ hε hlam, ?_, ?_⟩
  · intro heq
    have hpos : 0 < (lam / Λ) ^ (-1 / ε) := Real.rpow_pos_of_pos (div_pos hlam hΛ) _
    have h1 : 1 / Λ = 1 := mul_right_cancel₀ hpos.ne' (by simpa using heq)
    rw [one_div, inv_eq_one] at h1
    exact hΛ_ne h1
  · intro heq
    rw [Real.div_rpow hlam.le hΛ.le, ← mul_div_assoc, mul_comm (1 / Λ), mul_div_assoc,
      mul_comm Λ] at heq
    have hpos : 0 < lam ^ (-1 / ε) := Real.rpow_pos_of_pos hlam _
    have h1 : (1 / Λ) / Λ ^ (-1 / ε) = Λ := mul_left_cancel₀ hpos.ne' heq
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_sub hΛ] at h1
    have h2 : Λ ^ (-1 - -1 / ε - 1) = 1 := by
      rw [Real.rpow_sub hΛ, Real.rpow_one, h1, div_self hΛ.ne']
    have hexp_neg : -1 - -1 / ε - 1 < 0 := by
      rw [neg_div]
      have h3 : 0 < 1 / ε := div_pos zero_lt_one (by linarith)
      have h4 : 1 / ε < 1 := (div_lt_one (by linarith)).mpr hε
      linarith
    rcases lt_trichotomy Λ 1 with hlt | rfl | hgt
    · linarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg hΛ hlt hexp_neg]
    · exact hΛ_ne rfl
    · linarith [Real.rpow_lt_one_of_one_lt_of_neg hgt hexp_neg]

/-- Concrete evaluation witness for `isoelastic_primitive_derivative_counterexample` at
$(\Lambda, \varepsilon, \lambda) = (2, 2, 1)$. -/
theorem isoelastic_primitive_derivative_concrete_witness :
    HasDerivAt (fun x : ℝ ↦ (x / 2) ^ (1 - 1 / (2 : ℝ)) / (1 - 1 / (2 : ℝ)))
      ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-1 / (2 : ℝ))) 1 ∧
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-1 / (2 : ℝ)) ≠ (1 / 2 : ℝ) ^ (-1 / (2 : ℝ)) ∧
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-1 / (2 : ℝ)) ≠ (2 : ℝ) * (1 : ℝ) ^ (-1 / (2 : ℝ)) :=
  isoelastic_primitive_derivative_counterexample
    (Λ := 2) (ε := 2) (lam := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Counterexample for Corollary 2 (`FCW_25.tex`, Section 4.3): in the $\mu \to 0$ and
$\varepsilon_i, \varepsilon_j \to \infty$ limit of Corollary 1, the linear delay cost terms
$c \lambda_i$ and $c \lambda_j$ are independent of market size $\Lambda_i$, so the resulting
price ratio differs from $(\lambda_i / \lambda_j)(\Lambda_j / \Lambda_i)$ whenever
$c > 0$, $d > 0$, and $\Lambda_i \ne \Lambda_j$. -/
theorem corollary_two_positive_linear_delay_counterexample
    {c d lam_i lam_j Λ_i Λ_j : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hlami : 0 < lam_i) (hlamj : 0 < lam_j)
    (hΛi : 0 < Λ_i) (hΛj : 0 < Λ_j) (hΛ_ne : Λ_i ≠ Λ_j) :
    ((lam_i / Λ_i) * (d / (1 + d) ^ 2) + c * lam_i) /
      ((lam_j / Λ_j) * (d / (1 + d) ^ 2) + c * lam_j) ≠
      (lam_i / lam_j) * (Λ_j / Λ_i) := by
  intro heq
  have h1d : 0 < (1 + d) ^ 2 := sq_pos_of_pos (by linarith)
  have hden : 0 < (lam_j / Λ_j) * (d / (1 + d) ^ 2) + c * lam_j := by positivity
  field_simp [hden.ne', hlamj.ne', hΛi.ne', hΛj.ne', h1d.ne'] at heq
  have h1 : (1 + d) ^ 2 * (c * Λ_i) = (1 + d) ^ 2 * (c * Λ_j) := by linarith
  have hceq : c * Λ_i = c * Λ_j := mul_left_cancel₀ h1d.ne' h1
  exact hΛ_ne (mul_left_cancel₀ hc.ne' hceq)

/-- Concrete evaluation witness for `corollary_two_positive_linear_delay_counterexample` at
$(\lambda_i, \lambda_j, \Lambda_i, \Lambda_j, c, d) = (1 / 4, 1 / 2, 2, 1, 1, 1)$. -/
theorem corollary_two_positive_linear_delay_concrete_witness :
    (((1 / 4 : ℝ) / 2) * ((1 : ℝ) / (1 + 1) ^ 2) + 1 * (1 / 4)) /
      (((1 / 2 : ℝ) / 1) * ((1 : ℝ) / (1 + 1) ^ 2) + 1 * (1 / 2)) = 9 / 20 ∧
    ((1 / 4 : ℝ) / (1 / 2)) * (1 / 2) = 1 / 4 ∧
    (((1 / 4 : ℝ) / 2) * ((1 : ℝ) / (1 + 1) ^ 2) + 1 * (1 / 4)) /
      (((1 / 2 : ℝ) / 1) * ((1 : ℝ) / (1 + 1) ^ 2) + 1 * (1 / 2)) ≠
      ((1 / 4 : ℝ) / (1 / 2)) * (1 / 2) :=
  ⟨by norm_num, by norm_num, corollary_two_positive_linear_delay_counterexample
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)⟩

/-- Two-queue market with $p_0(\lambda) = 10 - 8\lambda$ and $p_1(\lambda) = 8 - \lambda$ used to
demonstrate that $p_0(\kappa) > p_1(0) > 0$ and strict monotonicity of $\lambda_0 p_0(\lambda_0)$
on $[0, \kappa]$ do not suffice for relative-price single-queue optimality without marginal-revenue
dominance. -/
@[expose] def propOneCounterexampleMarket : ParallelQueueMarket 2 where
  marketSize := ![1, 1]
  grossValue := fun i lam ↦
    if i = 0 then 10 * lam - 4 * lam ^ 2 else 8 * lam - (1 / 2) * lam ^ 2
  marginalValue := fun i lam ↦ if i = 0 then 10 - 8 * lam else 8 - lam
  delayDiscount := fun _ _ ↦ 1
  delayCost := fun _ _ ↦ 0

theorem propOneCounterexampleMarket_def :
    propOneCounterexampleMarket =
      { marketSize := ![1, 1]
        grossValue := fun i lam ↦
          if i = 0 then 10 * lam - 4 * lam ^ 2 else 8 * lam - (1 / 2) * lam ^ 2
        marginalValue := fun i lam ↦ if i = 0 then 10 - 8 * lam else 8 - lam
        delayDiscount := fun _ _ ↦ 1
        delayCost := fun _ _ ↦ 0 } := rfl

theorem equilibriumPrice_propOneCounterexampleMarket_zero (lam : ℝ) :
    equilibriumPrice propOneCounterexampleMarket 0 lam = 10 - 8 * lam := by
  simp [propOneCounterexampleMarket_def, equilibriumPrice_apply]

theorem equilibriumPrice_propOneCounterexampleMarket_one (lam : ℝ) :
    equilibriumPrice propOneCounterexampleMarket 1 lam = 8 - lam := by
  simp [propOneCounterexampleMarket_def, equilibriumPrice_apply]

/-- Counterexample for the relative-pricing step of Proposition 1 (`FCW_25.tex`, Section 4.1):
at $\kappa = 1 / 5$ in `propOneCounterexampleMarket`, $0 < p_1(0) < p_0(1 / 5)$ and queue $0$'s
revenue is strictly increasing on $[0, 1 / 5]$, yet splitting capacity equally as
$\boldsymbol{\lambda}_{\mathrm{split}} = (1 / 10, 1 / 10)$ is supported as a capacity-feasible
relative-price equilibrium with strictly higher total revenue ($171 / 100 > 168 / 100$) than
allocating all capacity to queue $0$. -/
theorem proposition_one_relative_pricing_marginal_revenue_counterexample :
    let M := propOneCounterexampleMarket
    let lam_split : Fin 2 → ℝ := ![1 / 10, 1 / 10]
    0 < equilibriumPrice M 1 0 ∧
    equilibriumPrice M 1 0 < equilibriumPrice M 0 (1 / 5) ∧
    StrictMonoOn (queueRevenue M 0) (Set.Icc 0 (1 / 5)) ∧
    IsCapacityFeasible (1 / 5) lam_split ∧
    IsRelativePriceEqm M ![46 / 5, 79 / 10] lam_split ∧
    totalRevenue M (singleQueueOneAlloc 2 (1 / 5)) = 168 / 100 ∧
    totalRevenue M lam_split = 171 / 100 ∧
    totalRevenue M (singleQueueOneAlloc 2 (1 / 5)) < totalRevenue M lam_split := by
  dsimp only
  have hrev1 : totalRevenue propOneCounterexampleMarket (singleQueueOneAlloc 2 (1 / 5)) =
      168 / 100 := by
    simp only [totalRevenue_singleQueueOneAlloc, queueRevenue_apply,
      equilibriumPrice_propOneCounterexampleMarket_zero]; norm_num
  have hrev2 : totalRevenue propOneCounterexampleMarket (![1 / 10, 1 / 10] : Fin 2 → ℝ) =
      171 / 100 := by
    simp only [totalRevenue_apply, Fin.sum_univ_two, queueRevenue_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, equilibriumPrice_propOneCounterexampleMarket_zero,
      equilibriumPrice_propOneCounterexampleMarket_one]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, hrev1, hrev2, by linarith⟩
  · simp only [equilibriumPrice_propOneCounterexampleMarket_one]; norm_num
  · simp only [equilibriumPrice_propOneCounterexampleMarket_one,
      equilibriumPrice_propOneCounterexampleMarket_zero]; norm_num
  · intro x hx y hy hxy
    simp only [queueRevenue_apply, equilibriumPrice_propOneCounterexampleMarket_zero]
    have hpos : 0 < (y - x) * (10 - 8 * (x + y)) :=
      mul_pos (sub_pos.mpr hxy) (by linarith [hx.2, hy.2])
    linarith [show y * (10 - 8 * y) - x * (10 - 8 * x) = (y - x) * (10 - 8 * (x + y)) by ring]
  · rw [isCapacityFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp only [totalDemand_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [isRelativePriceEqm_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
    fin_cases i
    · dsimp; exact isLocalEqmDemand_of_pos (by norm_num)
        (by simp only [equilibriumPrice_propOneCounterexampleMarket_zero]; norm_num)
    · dsimp; exact isLocalEqmDemand_of_pos (by norm_num)
        (by simp only [equilibriumPrice_propOneCounterexampleMarket_one]; norm_num)

/-! ### 2. Non-Vacuity / Joint-Satisfiability Witnesses on Multi-Queue Markets -/

/-- Explicit 2-queue market with strictly decreasing quadratic inverse demand curves
$p_0(\lambda) = 5 - 2\lambda - \lambda^2$ and $p_1(\lambda) = 3 - \lambda - \lambda^2$ serving as
a joint-satisfiability witness for Proposition 1. -/
@[expose] def propOneWitnessMarket : ParallelQueueMarket 2 where
  marketSize := ![2, 2]
  grossValue := fun i lam ↦
    if i = 0 then 5 * lam - lam ^ 2 - (1 / 3) * lam ^ 3
    else 3 * lam - (1 / 2) * lam ^ 2 - (1 / 3) * lam ^ 3
  marginalValue := fun i lam ↦
    if i = 0 then 5 - 2 * lam - lam ^ 2 else 3 - lam - lam ^ 2
  delayDiscount := fun _ _ ↦ 1
  delayCost := fun _ _ ↦ 0

theorem propOneWitnessMarket_def :
    propOneWitnessMarket =
      { marketSize := ![2, 2]
        grossValue := fun i lam ↦
          if i = 0 then 5 * lam - lam ^ 2 - (1 / 3) * lam ^ 3
          else 3 * lam - (1 / 2) * lam ^ 2 - (1 / 3) * lam ^ 3
        marginalValue := fun i lam ↦
          if i = 0 then 5 - 2 * lam - lam ^ 2 else 3 - lam - lam ^ 2
        delayDiscount := fun _ _ ↦ 1
        delayCost := fun _ _ ↦ 0 } := rfl

theorem equilibriumPrice_propOneWitnessMarket_zero (lam : ℝ) :
    equilibriumPrice propOneWitnessMarket 0 lam = 5 - 2 * lam - lam ^ 2 := by
  simp [propOneWitnessMarket_def, equilibriumPrice_apply]

theorem equilibriumPrice_propOneWitnessMarket_one (lam : ℝ) :
    equilibriumPrice propOneWitnessMarket 1 lam = 3 - lam - lam ^ 2 := by
  simp [propOneWitnessMarket_def, equilibriumPrice_apply]

private lemma hasDerivAt_propOneWitness_marginalValue_zero (x : ℝ) :
    HasDerivAt (propOneWitnessMarket.marginalValue 0) (-2 - 2 * x) x := by
  have hfn : propOneWitnessMarket.marginalValue 0 = fun y : ℝ ↦ 5 - 2 * y - y ^ 2 := by
    ext y; simp [propOneWitnessMarket_def]
  rw [hfn]
  have h1 : HasDerivAt (fun y : ℝ ↦ (5 : ℝ) - 2 * y) (-2) x := by
    simpa using (hasDerivAt_const x (5 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 2)
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  exact h1.fun_sub h2

/-- Joint-satisfiability / non-vacuity witness for Proposition 1
(`exists_proposition_one_threshold_of_hasDerivAt`): `propOneWitnessMarket` jointly satisfies all
hypotheses of `exists_proposition_one_threshold_of_hasDerivAt`, and at concrete threshold
$\underline{\kappa} = 1 / 4 > 0$, for every $\kappa \in (0, 1 / 4]$ allocating all capacity to
queue $0$ ($\mathcal{S} = \{0\}$) uniquely maximizes both uniform-price and relative-price
equilibrium revenue. -/
theorem proposition_one_nonvacuity_witness :
    let M := propOneWitnessMarket
    (∃ κ_bar > 0, ∀ κ ∈ Set.Ioc 0 κ_bar,
      let lam_star := singleQueueOneAlloc 2 κ
      let p_rel : Fin 2 → ℝ :=
        fun i ↦ if i = 0 then equilibriumPrice M 0 κ else equilibriumPrice M i 0
      IsUniformPriceEqm M (equilibriumPrice M 0 κ) lam_star ∧
      IsRelativePriceEqm M p_rel lam_star ∧
      IsCapacityFeasible κ lam_star ∧
      servedQueues lam_star = {0} ∧
      (∀ (p : ℝ) (lam : Fin 2 → ℝ),
        IsUniformPriceEqm M p lam → IsCapacityFeasible κ lam →
          totalRevenue M lam ≤ totalRevenue M lam_star ∧
          (totalRevenue M lam = totalRevenue M lam_star ↔
            p = equilibriumPrice M 0 κ ∧ lam = lam_star)) ∧
      (∀ (p lam : Fin 2 → ℝ),
        IsRelativePriceEqm M p lam → IsCapacityFeasible κ lam →
          totalRevenue M lam ≤ totalRevenue M lam_star ∧
          (totalRevenue M lam = totalRevenue M lam_star ↔ lam = lam_star))) ∧
    (∀ κ ∈ Set.Ioc (0 : ℝ) (1 / 4),
      let lam_star := singleQueueOneAlloc 2 κ
      let p_rel : Fin 2 → ℝ :=
        fun i ↦ if i = 0 then equilibriumPrice M 0 κ else equilibriumPrice M i 0
      IsUniformPriceEqm M (equilibriumPrice M 0 κ) lam_star ∧
      IsRelativePriceEqm M p_rel lam_star ∧
      IsCapacityFeasible κ lam_star ∧
      servedQueues lam_star = {0} ∧
      (∀ (p : ℝ) (lam : Fin 2 → ℝ),
        IsUniformPriceEqm M p lam → IsCapacityFeasible κ lam →
          totalRevenue M lam ≤ totalRevenue M lam_star ∧
          (totalRevenue M lam = totalRevenue M lam_star ↔
            p = equilibriumPrice M 0 κ ∧ lam = lam_star)) ∧
      (∀ (p lam : Fin 2 → ℝ),
        IsRelativePriceEqm M p lam → IsCapacityFeasible κ lam →
          totalRevenue M lam ≤ totalRevenue M lam_star ∧
          (totalRevenue M lam = totalRevenue M lam_star ↔ lam = lam_star))) := by
  dsimp only
  have hpos : ∀ i : Fin 2, 0 < equilibriumPrice propOneWitnessMarket i 0 := by
    intro i; fin_cases i
    · dsimp; simp only [equilibriumPrice_propOneWitnessMarket_zero]; norm_num
    · dsimp; simp only [equilibriumPrice_propOneWitnessMarket_one]; norm_num
  have hord : ∀ i : Fin 2, i ≠ 0 →
      equilibriumPrice propOneWitnessMarket i 0 < equilibriumPrice propOneWitnessMarket 0 0 := by
    intro i hi; fin_cases i
    · exact absurd rfl hi
    · dsimp; simp only [equilibriumPrice_propOneWitnessMarket_one,
        equilibriumPrice_propOneWitnessMarket_zero]; norm_num
  have hanti : ∀ i : Fin 2, StrictAntiOn (equilibriumPrice propOneWitnessMarket i) (Set.Ici 0) := by
    intro i x hx y hy hxy; fin_cases i
    · dsimp; simp only [equilibriumPrice_propOneWitnessMarket_zero]
      have hpos1 : 0 < (y - x) * (2 + x + y) :=
        mul_pos (sub_pos.mpr hxy) (by linarith [show 0 ≤ x from hx, show 0 ≤ y from hy])
      linarith [show (5 - 2 * x - x ^ 2) - (5 - 2 * y - y ^ 2) = (y - x) * (2 + x + y) by ring]
    · dsimp; simp only [equilibriumPrice_propOneWitnessMarket_one]
      have hpos1 : 0 < (y - x) * (1 + x + y) :=
        mul_pos (sub_pos.mpr hxy) (by linarith [show 0 ≤ x from hx, show 0 ≤ y from hy])
      linarith [show (3 - x - x ^ 2) - (3 - y - y ^ 2) = (y - x) * (1 + x + y) by ring]
  have hD : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (propOneWitnessMarket.delayDiscount 0) 0 (Set.Ico (0 : ℝ) 1) x := by
    intro x _
    have hfn : propOneWitnessMarket.delayDiscount 0 = fun _ : ℝ ↦ (1 : ℝ) := by
      ext y; simp [propOneWitnessMarket_def]
    rw [hfn]; exact (hasDerivAt_const x 1).hasDerivWithinAt
  have hC : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (propOneWitnessMarket.delayCost 0) 0 (Set.Ico (0 : ℝ) 1) x := by
    intro x _
    have hfn : propOneWitnessMarket.delayCost 0 = fun _ : ℝ ↦ (0 : ℝ) := by
      ext y; simp [propOneWitnessMarket_def]
    rw [hfn]; exact (hasDerivAt_const x 0).hasDerivWithinAt
  have hdV' : ContinuousWithinAt (fun x : ℝ ↦ -2 - 2 * x) (Set.Ico (0 : ℝ) 1) 0 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousWithinAt
  refine ⟨exists_proposition_one_threshold_of_hasDerivAt propOneWitnessMarket
    hpos hord (δ₀ := 1) zero_lt_one
    (fun i ↦ (hanti i).mono fun _ hx ↦ hx.1)
    (fun x _ ↦ (hasDerivAt_propOneWitness_marginalValue_zero x).hasDerivWithinAt)
    hD hC hdV' continuousWithinAt_const continuousWithinAt_const, fun κ hκ ↦ ?_⟩
  let dr : ℝ → ℝ := fun x ↦ 5 - 4 * x - 3 * x ^ 2
  have hdr : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivAt (queueRevenue propOneWitnessMarket 0) (dr x) x := by
    intro x hx
    have h0 := hasDerivAt_queueRevenue propOneWitnessMarket 0
      (hasDerivAt_propOneWitness_marginalValue_zero x)
      (by
        have hfn : propOneWitnessMarket.delayDiscount 0 = fun _ : ℝ ↦ (1 : ℝ) := by
          ext y; simp [propOneWitnessMarket_def]
        rw [hfn]; exact hasDerivAt_const x 1)
      (by
        have hfn : propOneWitnessMarket.delayCost 0 = fun _ : ℝ ↦ (0 : ℝ) := by
          ext y; simp [propOneWitnessMarket_def]
        rw [hfn]; exact hasDerivAt_const x 0)
    convert h0 using 1
    simp [dr, propOneWitnessMarket_def, equilibriumPrice_apply]; ring
  have hmono_bar : StrictMonoOn (queueRevenue propOneWitnessMarket 0) (Set.Icc 0 (1 / 4)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := dr) (convex_Icc 0 (1 / 4))
      (fun x hx ↦ (hdr x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hdr x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ by have hmem := interior_subset hx; dsimp [dr]; nlinarith [hmem.1, hmem.2])
  have hmr := marginalRevenueDominance_of_hasDerivAt propOneWitnessMarket
    (fun i ↦ (hanti i).mono fun _ hx ↦ hx.1)
    (fun x hx ↦ (hdr x ⟨hx.1, le_trans hx.2 hκ.2⟩).hasDerivWithinAt)
    (fun i hi x hx ↦ by
      fin_cases i
      · exact absurd rfl hi
      · dsimp; simp only [equilibriumPrice_propOneWitnessMarket_one]
        dsimp [dr]; have hx2 : x ≤ 1 / 4 := le_trans hx.2 hκ.2; nlinarith [hx.1, hx2])
  exact proposition_one_revenue_max_exclusion propOneWitnessMarket hpos
    (fun i ↦ (hanti i).mono fun _ hx ↦ hx.1)
    (κ_bar := 1 / 4) (by simp only [equilibriumPrice_propOneWitnessMarket_zero]; norm_num)
    (fun i hi ↦ by
      fin_cases i
      · exact absurd rfl hi
      · dsimp; simp only [equilibriumPrice_propOneWitnessMarket_one,
          equilibriumPrice_propOneWitnessMarket_zero]; norm_num)
    hmono_bar hκ hmr

/-- Explicit 2-queue market with strictly concave quadratic net welfare functions
$W_0(\lambda) = 4\lambda - \lambda^2$ and $W_1(\lambda) = 3\lambda - \lambda^2$ serving as a
joint-satisfiability witness for Proposition 2. -/
@[expose] def propTwoWitnessMarket : ParallelQueueMarket 2 where
  marketSize := ![3, 3]
  grossValue := fun i lam ↦ if i = 0 then 4 * lam - lam ^ 2 else 3 * lam - lam ^ 2
  marginalValue := fun i lam ↦ if i = 0 then 4 - 2 * lam else 3 - 2 * lam
  delayDiscount := fun _ _ ↦ 1
  delayCost := fun _ _ ↦ 0

theorem propTwoWitnessMarket_def :
    propTwoWitnessMarket =
      { marketSize := ![3, 3]
        grossValue := fun i lam ↦ if i = 0 then 4 * lam - lam ^ 2 else 3 * lam - lam ^ 2
        marginalValue := fun i lam ↦ if i = 0 then 4 - 2 * lam else 3 - 2 * lam
        delayDiscount := fun _ _ ↦ 1
        delayCost := fun _ _ ↦ 0 } := rfl

theorem queueWelfare_propTwoWitnessMarket_zero (lam : ℝ) :
    queueWelfare propTwoWitnessMarket 0 lam = 4 * lam - lam ^ 2 := by
  simp [propTwoWitnessMarket_def, queueWelfare_apply]

theorem queueWelfare_propTwoWitnessMarket_one (lam : ℝ) :
    queueWelfare propTwoWitnessMarket 1 lam = 3 * lam - lam ^ 2 := by
  simp [propTwoWitnessMarket_def, queueWelfare_apply]

private lemma strictConcaveOn_linear_sub_sq (c : ℝ) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ c * x - x ^ 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsq : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  have hb1 : b = 1 - a := by linarith
  subst hb1
  have hid :
      (c * (a * x + (1 - a) * y) - (a * x + (1 - a) * y) ^ 2) -
        (a * (c * x - x ^ 2) + (1 - a) * (c * y - y ^ 2)) =
      a * (1 - a) * (x - y) ^ 2 := by ring
  linarith

private lemma hasDerivAt_linear_sub_sq (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * y - y ^ 2) (c - 2 * x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ c * y) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  exact h1.fun_sub h2

/-- Joint-satisfiability / non-vacuity witness for Proposition 2
(`proposition_two_welfare_max_serves_all_queues`): on `propTwoWitnessMarket` with
$W_0(\lambda) = 4\lambda - \lambda^2$, $W_1(\lambda) = 3\lambda - \lambda^2$, $\nu = 1$, and
$\kappa = 5 / 2$, all hypotheses of `proposition_two_welfare_max_serves_all_queues` hold jointly,
$\hat{\boldsymbol{\lambda}} = (3 / 2, 1)$ globally maximizes social welfare, and every global
social optimum equals $\hat{\boldsymbol{\lambda}}$ and serves all queues
($\mathcal{S} = \{0, 1\}$). -/
theorem proposition_two_nonvacuity_witness :
    let M := propTwoWitnessMarket
    let D : Fin 2 → Set ℝ := fun _ ↦ Set.Ici 0
    let W' : Fin 2 → ℝ → ℝ := ![fun x ↦ 4 - 2 * x, fun x ↦ 3 - 2 * x]
    let lamHat : Fin 2 → ℝ := ![3 / 2, 1]
    (∀ i, StrictConcaveOn ℝ (D i) (queueWelfare M i)) ∧
    (∀ i, ∀ x ∈ D i, HasDerivWithinAt (queueWelfare M i) (W' i x) (D i) x) ∧
    (∀ i, (0 : ℝ) ∈ D i) ∧ (0 : ℝ) < 1 ∧ (∀ i, (1 : ℝ) < W' i 0) ∧
    (∀ i, lamHat i ∈ D i) ∧ (∀ i, W' i (lamHat i) = 1) ∧
    totalDemand lamHat = 5 / 2 ∧ IsCapacityFeasible (5 / 2) lamHat ∧
    (∀ lam, IsCapacityFeasible (5 / 2) lam → (∀ i, lam i ∈ D i) →
      totalWelfare M lam ≤ totalWelfare M lamHat) ∧
    ∀ lamStar, IsCapacityFeasible (5 / 2) lamStar → (∀ i, lamStar i ∈ D i) →
      (∀ lam, IsCapacityFeasible (5 / 2) lam → (∀ i, lam i ∈ D i) →
        totalWelfare M lam ≤ totalWelfare M lamStar) →
      lamStar = lamHat ∧ (∀ i, 0 < lamStar i) ∧ servedQueues lamStar = Finset.univ := by
  dsimp only
  let D : Fin 2 → Set ℝ := fun _ ↦ Set.Ici 0
  let W' : Fin 2 → ℝ → ℝ := ![fun x ↦ 4 - 2 * x, fun x ↦ 3 - 2 * x]
  let lamHat : Fin 2 → ℝ := ![3 / 2, 1]
  have hconc : ∀ i, StrictConcaveOn ℝ (D i) (queueWelfare propTwoWitnessMarket i) := by
    intro i; fin_cases i
    · dsimp [D]; rw [funext queueWelfare_propTwoWitnessMarket_zero]
      exact strictConcaveOn_linear_sub_sq 4
    · dsimp [D]; rw [funext queueWelfare_propTwoWitnessMarket_one]
      exact strictConcaveOn_linear_sub_sq 3
  have hderiv : ∀ i, ∀ x ∈ D i,
      HasDerivWithinAt (queueWelfare propTwoWitnessMarket i) (W' i x) (D i) x := by
    intro i x _; fin_cases i
    · dsimp [D, W']; rw [funext queueWelfare_propTwoWitnessMarket_zero]
      exact (hasDerivAt_linear_sub_sq 4 x).hasDerivWithinAt
    · dsimp [D, W']; rw [funext queueWelfare_propTwoWitnessMarket_one]
      exact (hasDerivAt_linear_sub_sq 3 x).hasDerivWithinAt
  have h0 : ∀ i, (0 : ℝ) ∈ D i := fun _ ↦ le_rfl
  have hW0 : ∀ i, (1 : ℝ) < W' i 0 := by intro i; fin_cases i <;> norm_num [W']
  have hlamHat_mem : ∀ i, lamHat i ∈ D i := by intro i; fin_cases i <;> norm_num [D, lamHat]
  have hlamHat_deriv : ∀ i, W' i (lamHat i) = 1 := by intro i; fin_cases i <;> norm_num [W', lamHat]
  have hlamHat_sum : totalDemand lamHat = 5 / 2 := by
    simp only [totalDemand_apply, Fin.sum_univ_two, lamHat, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  refine ⟨hconc, hderiv, h0, zero_lt_one, hW0, hlamHat_mem, hlamHat_deriv, hlamHat_sum,
    (isCapacityFeasible_iff (5 / 2) lamHat).mpr ⟨hlamHat_mem, le_of_eq hlamHat_sum⟩, ?_,
    fun lamStar hfeasStar hlamStar_mem hmaxStar ↦
      proposition_two_welfare_max_serves_all_queues hconc hderiv h0 zero_lt_one hW0
        hlamHat_mem hlamHat_deriv hlamHat_sum hfeasStar hlamStar_mem hmaxStar⟩
  intro lam hfeas _
  obtain ⟨_, hsum⟩ := (isCapacityFeasible_iff (5 / 2) lam).mp hfeas
  simp only [totalDemand_apply, Fin.sum_univ_two] at hsum
  simp only [totalWelfare_apply, Fin.sum_univ_two, queueWelfare_propTwoWitnessMarket_zero,
    queueWelfare_propTwoWitnessMarket_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (lam 0 - 3 / 2), sq_nonneg (lam 1 - 1)]

/-- Explicit 2-queue $M/M/1$ isoelastic market with $\Lambda = 1$, $\varepsilon = 2$,
$c = 1 / 10$, $d = 1$, and consistent $V_i'(\lambda) = \frac{d}{d\lambda} V_i(\lambda)$
serving as a joint-satisfiability witness for Proposition 3
(`socially_optimal_price_mm1_isoelastic`). -/
@[expose] def propThreeWitnessMarket : ParallelQueueMarket 2 where
  marketSize := ![1, 1]
  grossValue := fun _ lam ↦ isoelasticGrossValue 1 2 lam
  marginalValue := fun _ lam ↦ (1 / 1 : ℝ) * (lam / 1) ^ (-1 / (2 : ℝ))
  delayDiscount := fun _ lam ↦ (1 - lam) / (1 + 1 - lam)
  delayCost := fun _ lam ↦ (1 / 10) / (1 - lam)

theorem propThreeWitnessMarket_def :
    propThreeWitnessMarket =
      { marketSize := ![1, 1]
        grossValue := fun _ lam ↦ isoelasticGrossValue 1 2 lam
        marginalValue := fun _ lam ↦ (1 / 1 : ℝ) * (lam / 1) ^ (-1 / (2 : ℝ))
        delayDiscount := fun _ lam ↦ (1 - lam) / (1 + 1 - lam)
        delayCost := fun _ lam ↦ (1 / 10) / (1 - lam) } := rfl

/-- Joint-satisfiability / non-vacuity witness for Proposition 3 in the $M/M/1$ isoelastic
specialization (`socially_optimal_price_mm1_isoelastic`): on `propThreeWitnessMarket` at
$\lambda = 1 / 4 \in (0, 1)$ and $\mu = 778 / 2205 > 0$, all hypotheses of
`socially_optimal_price_mm1_isoelastic` hold simultaneously and the equilibrium price equals
`mm1IsoelasticOptimalPrice 1 2 (1 / 10) 1 (778 / 2205) (1 / 4) = 76 / 105 > 0`. -/
theorem proposition_three_mm1_isoelastic_nonvacuity_witness :
    let M := propThreeWitnessMarket
    let lam : ℝ := 1 / 4
    let μ : ℝ := 778 / 2205
    let V' : ℝ := (1 / 1 : ℝ) * (lam / 1) ^ (-1 / (2 : ℝ))
    lam < 1 ∧ (0 : ℝ) < 1 ∧
    M.grossValue 0 lam = isoelasticGrossValue 1 2 lam ∧
    HasDerivAt (M.grossValue 0) V' lam ∧
    M.marginalValue 0 lam = V' ∧
    M.delayDiscount 0 = (fun x ↦ (1 - x) / (1 + 1 - x)) ∧
    M.delayCost 0 = (fun x ↦ (1 / 10) / (1 - x)) ∧
    HasDerivAt (queueWelfare M 0) μ lam ∧
    equilibriumPrice M 0 lam = mm1IsoelasticOptimalPrice 1 2 (1 / 10) 1 μ lam ∧
    equilibriumPrice M 0 lam = 76 / 105 := by
  dsimp only
  have hhalf : (1 / 4 : ℝ) ^ (1 - 1 / (2 : ℝ)) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hneg : (1 / 4 : ℝ) ^ (-1 / (2 : ℝ)) = 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hV_deriv :
      HasDerivAt (propThreeWitnessMarket.grossValue 0)
        ((1 / 1 : ℝ) * ((1 / 4 : ℝ) / 1) ^ (-1 / (2 : ℝ))) (1 / 4) := by
    have hfn : propThreeWitnessMarket.grossValue 0 =
        fun x : ℝ ↦ (x / 1) ^ (1 - 1 / (2 : ℝ)) / (1 - 1 / (2 : ℝ)) := by
      ext x; simp [propThreeWitnessMarket_def, isoelasticGrossValue_apply]
    rw [hfn]
    exact hasDerivAt_isoelastic_primitive (Λ := 1) (ε := 2) (lam := 1 / 4)
      one_pos (by norm_num) (by norm_num)
  have hD_deriv :
      HasDerivAt (propThreeWitnessMarket.delayDiscount 0)
        (-(1 : ℝ) / (1 + 1 - 1 / 4) ^ 2) (1 / 4) := by
    have hfn : propThreeWitnessMarket.delayDiscount 0 =
        fun x : ℝ ↦ (1 - x) / (1 + 1 - x) := by
      ext x; simp [propThreeWitnessMarket_def]
    rw [hfn]
    exact hasDerivAt_mm1ExpDelayDiscount (d := 1) (lam := 1 / 4) (by norm_num) one_pos
  have hC_deriv :
      HasDerivAt (propThreeWitnessMarket.delayCost 0)
        ((1 / 10 : ℝ) / (1 - 1 / 4) ^ 2) (1 / 4) := by
    have hfn : propThreeWitnessMarket.delayCost 0 = fun x : ℝ ↦ (1 / 10 : ℝ) / (1 - x) := by
      ext x; simp [propThreeWitnessMarket_def]
    rw [hfn]
    exact hasDerivAt_mm1LinearDelayCost (c := 1 / 10) (lam := 1 / 4) (by norm_num)
  have hW : HasDerivAt (queueWelfare propThreeWitnessMarket 0) (778 / 2205) (1 / 4) := by
    have h1 := hV_deriv.mul hD_deriv
    have h2 := (hasDerivAt_id (1 / 4 : ℝ)).mul hC_deriv
    rw [one_mul] at h2
    convert h1.sub h2 using 1
    · ext x; exact queueWelfare_apply propThreeWitnessMarket 0 x
    · simp only [propThreeWitnessMarket_def, isoelasticGrossValue_apply, div_one, id_eq]
      rw [hhalf, hneg]
      norm_num
  have hp_eq := socially_optimal_price_mm1_isoelastic (M := propThreeWitnessMarket) (i := 0)
    (Λ := 1) (ε := 2) (c := 1 / 10) (d := 1) (μ := 778 / 2205) (lam := 1 / 4)
    (by norm_num) one_pos rfl hV_deriv rfl rfl rfl hW
  refine ⟨by norm_num, one_pos, rfl, hV_deriv, rfl, rfl, rfl, hW, hp_eq, ?_⟩
  simp only [propThreeWitnessMarket_def, equilibriumPrice_apply, div_one]
  rw [hneg]
  norm_num

end Papers.arxiv_2410_09555
