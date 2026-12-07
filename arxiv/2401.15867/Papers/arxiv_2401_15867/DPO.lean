module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heyang Gong, "An Information Aggregation Operator", arXiv:2401.15867 (v2),
https://arxiv.org/abs/2401.15867. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_15867.Extensions
public import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Derivations in Direct Preference Optimization (DPO) via InfoAgg

This module formalizes Appendix B of `arXiv:2401.15867v2`:
1. **Variational Optimality on General Measurable Spaces**:
   For any measurable action space `Y`, reference probability measure `P_ref : Measure Y`,
   `P_ref`-a.e. bounded measurable reward `r : Y → ℝ`, and regularization temperature `β > 0`,
   maximizing the KL-regularized expected reward objective
   `∫ y, r y ∂P - β * (klDiv P P_ref).toReal`
   over all probability measures `P` with finite relative entropy `klDiv P P_ref ≠ ∞` has the
   unique closed-form solution
   `dpoOptimalMeasure P_ref r β = P_ref.tilted (fun y ↦ (1 / β) * r y)`
   (`dpoOptimalMeasure_variational_eq`, `dpo_kl_objective_le`, `existsUnique_dpoOptimalMeasure`,
   `dpoOptimalMeasure_const`), and likewise for prompt-averaged policies on general measurable
   prompt spaces (`promptAveragedDPOObjective_measure_le`) and finite prompt spaces
   (`promptAveragedDPOObjective_le`).
2. **InfoAgg Factorization of the DPO Policy**:
   For a finite nonempty action space `Y`, reference policy `polRef : ProbDist Y`, reward
   `r : Y → ℝ`, and inverse-temperature parameter `β ≠ 0`, defining the softmax reward distribution
   `rewardSoftmaxDist r β` ($p_r(\cdot \mid x; \beta) \propto \exp(\frac{1}{\beta} r(x, \cdot))$)
   and closed-form DPO policy `dpoPolicy polRef r β`, we prove the exact InfoAgg identity
   $$\pi(\cdot \mid x) = \pi_{\mathrm{ref}}(\cdot \mid x) \cupplus p_r(\cdot \mid x; \beta)$$
   (`dpoPolicy_eq_infoAgg`), together with the measure-theoretic equivalence between
   `dpoOptimalMeasure` and `dpoPolicy` (`dpoOptimalMeasure_eq_dpoPolicy`).
3. **Absence of Preference Information and Exploitation–Exploration Asymptotics**:
   - Constant reward reduction: if `r y = c` for all `y`, then `dpoOptimalMeasure` equals `P_ref`
     on general measurable `Y` (`dpoOptimalMeasure_const`), and on finite nonempty `Y`,
     `rewardSoftmaxDist r β` is uniform and `dpoPolicy polRef r β = polRef`
     (`rewardSoftmaxDist_const`, `dpoPolicy_const`).
   - Exploration limit ($\beta \to +\infty$): `rewardSoftmaxDist r β` converges pointwise to
     `uniformProbDist Y` and `dpoPolicy polRef r β` converges pointwise to `polRef`
     (`tendsto_rewardSoftmaxDist_atTop`, `tendsto_dpoPolicy_atTop`).
   - Exploitation limit ($\beta \to 0^+$): `rewardSoftmaxDist r β` converges pointwise to
     `setUniformProbDist argmaxSet` and `dpoPolicy polRef r β` converges pointwise to
     `setAgg polRef argmaxSet`, specializing to the Dirac point mass at `yStar` when `yStar` is the
     unique reward maximizer (`tendsto_rewardSoftmaxDist_nhdsGT_zero`,
     `tendsto_dpoPolicy_nhdsGT_zero`, `tendsto_dpoPolicy_nhdsGT_zero_unique`).

## Main declarations

* `Papers.arxiv_2401_15867.dpoOptimalMeasure`,
  `Papers.arxiv_2401_15867.dpoOptimalMeasure_isProbabilityMeasure`,
  `Papers.arxiv_2401_15867.dpoOptimalMeasure_const`,
  `Papers.arxiv_2401_15867.dpoOptimalMeasure_variational_eq`,
  `Papers.arxiv_2401_15867.dpo_kl_objective_le`,
  `Papers.arxiv_2401_15867.existsUnique_dpoOptimalMeasure`,
  `Papers.arxiv_2401_15867.promptAveragedDPOObjective_measure_le`,
  `Papers.arxiv_2401_15867.promptAveragedDPOObjective_le`: general measurable-space KL-regularized
  reward maximization, constant-reward reversion, and uniqueness (with finite-prompt sum form).
* `Papers.arxiv_2401_15867.rewardSoftmaxDist`, `Papers.arxiv_2401_15867.dpoPolicy`,
  `Papers.arxiv_2401_15867.dpoPolicy_eq_infoAgg`,
  `Papers.arxiv_2401_15867.dpoOptimalMeasure_eq_dpoPolicy`:
  softmax reward distribution, DPO policy, and InfoAgg identity
  $\pi(\cdot \mid x) = \pi_{\mathrm{ref}}(\cdot \mid x) \cupplus p_r(\cdot \mid x; \beta)$.
* `Papers.arxiv_2401_15867.rewardSoftmaxDist_const`, `Papers.arxiv_2401_15867.dpoPolicy_const`,
  `Papers.arxiv_2401_15867.tendsto_rewardSoftmaxDist_atTop`,
  `Papers.arxiv_2401_15867.tendsto_dpoPolicy_atTop`,
  `Papers.arxiv_2401_15867.tendsto_rewardSoftmaxDist_nhdsGT_zero`,
  `Papers.arxiv_2401_15867.tendsto_dpoPolicy_nhdsGT_zero`,
  `Papers.arxiv_2401_15867.tendsto_dpoPolicy_nhdsGT_zero_unique`: constant-reward identity and
  $\beta \to +\infty$ / $\beta \to 0^+$ asymptotic regimes.

## Source correspondence

* Appendix B (`arXiv:2401.15867v2`, `main.tex`, lines 581–618):
  - KL-regularized reward objective and closed-form solution (Eqs. `(27)`–`(28)`):
    `Papers.arxiv_2401_15867.dpoOptimalMeasure`,
    `Papers.arxiv_2401_15867.dpo_kl_objective_le`,
    `Papers.arxiv_2401_15867.existsUnique_dpoOptimalMeasure`,
    `Papers.arxiv_2401_15867.promptAveragedDPOObjective_measure_le`,
    `Papers.arxiv_2401_15867.promptAveragedDPOObjective_le`.
  - InfoAgg reinterpretation $\pi(\cdot \mid x) = \pi_{\mathrm{ref}}(\cdot \mid x) \cupplus
    p_r(\cdot \mid x; \beta)$ (Eq. `(29)`):
    `Papers.arxiv_2401_15867.rewardSoftmaxDist`, `Papers.arxiv_2401_15867.dpoPolicy`,
    `Papers.arxiv_2401_15867.dpoPolicy_eq_infoAgg`.
  - Insights and limiting behavior ($\beta \to 0^+$, $\beta \to +\infty$, constant reward):
    `Papers.arxiv_2401_15867.dpoOptimalMeasure_const`,
    `Papers.arxiv_2401_15867.dpoPolicy_const`,
    `Papers.arxiv_2401_15867.tendsto_dpoPolicy_atTop`,
    `Papers.arxiv_2401_15867.tendsto_dpoPolicy_nhdsGT_zero`,
    `Papers.arxiv_2401_15867.tendsto_dpoPolicy_nhdsGT_zero_unique`.

## Formalization Notes

* General variational optimality (`dpo_kl_objective_le`, `existsUnique_dpoOptimalMeasure`,
  `promptAveragedDPOObjective_measure_le`) assumes `P_ref`-a.e. bounded measurable rewards,
  finite KL divergence `klDiv P P_ref ≠ ∞`, and `0 < β` (or `β ≠ 0` in
  `dpoOptimalMeasure_variational_eq`), with `promptAveragedDPOObjective_measure_le` additionally
  assuming integrability of the per-prompt objective over `promptDist : Measure X`;
  `promptAveragedDPOObjective_le` specializes the prompt space `X` to `[Fintype X]`.
* Finite-action identities (`dpoPolicy_eq_infoAgg`, `dpoOptimalMeasure_eq_dpoPolicy`,
  `dpoPolicy_const`, `dpoPolicy_ratio_eq`) and discrete DPO asymptotics specialize `Y` to
  `[Fintype Y] [Nonempty Y]`, guard `β ≠ 0` (and `0 < polRef.1 y₂`), and the $\beta \to 0^+$
  limits assume positive reference mass on the reward-maximizing action set.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2401_15867

/-! ### 1. General KL-Regularized Reward Maximization & Variational Uniqueness -/

section VariationalDPO

variable {Y : Type*} [MeasurableSpace Y]

/-- Closed-form KL-regularized reward maximizer on a general measurable action space `Y`:
$$\pi'(dy) = \frac{\pi_{\mathrm{ref}}(dy) \exp\bigl(\frac{1}{\beta} r(y)\bigr)}{Z},$$
realized as `InformationTheory.expWeightsUpdate P_ref (1 / β) (fun y ↦ -r y)`. -/
noncomputable def dpoOptimalMeasure (P_ref : Measure Y) (r : Y → ℝ) (β : ℝ) : Measure Y :=
  expWeightsUpdate P_ref (1 / β) (fun y ↦ -r y)

/-- Definitional unfolding of `dpoOptimalMeasure` in terms of `Measure.tilted`. -/
theorem dpoOptimalMeasure_def (P_ref : Measure Y) (r : Y → ℝ) (β : ℝ) :
    dpoOptimalMeasure P_ref r β = P_ref.tilted (fun y ↦ (1 / β) * r y) := by
  rw [dpoOptimalMeasure, expWeightsUpdate_def]
  congr 1 with y
  ring

/-- `dpoOptimalMeasure P_ref r β` is a probability measure whenever `P_ref` is a probability
measure and `r` is `P_ref`-a.e. bounded and measurable. -/
theorem dpoOptimalMeasure_isProbabilityMeasure {P_ref : Measure Y} [IsProbabilityMeasure P_ref]
    {r : Y → ℝ} (hr : AEMeasurable r P_ref) {M : ℝ} (hM : ∀ᵐ y ∂P_ref, |r y| ≤ M) (β : ℝ) :
    IsProbabilityMeasure (dpoOptimalMeasure P_ref r β) := by
  have hM' : ∀ᵐ y ∂P_ref, |(-r) y| ≤ M := hM.mono fun y hy ↦ by simpa using hy
  exact isProbabilityMeasure_expWeightsUpdate_of_ae_abs_le hr.neg hM' (1 / β)

/-- `klDiv (dpoOptimalMeasure P_ref r β) P_ref ≠ ∞` for any `P_ref`-a.e. bounded measurable reward
`r`. -/
theorem klDiv_dpoOptimalMeasure_ne_top {P_ref : Measure Y} [IsProbabilityMeasure P_ref]
    {r : Y → ℝ} (hr : AEMeasurable r P_ref) {M : ℝ} (hM : ∀ᵐ y ∂P_ref, |r y| ≤ M) (β : ℝ) :
    klDiv (dpoOptimalMeasure P_ref r β) P_ref ≠ ∞ := by
  have hM' : ∀ᵐ y ∂P_ref, |(-r) y| ≤ M := hM.mono fun y hy ↦ by simpa using hy
  exact klDiv_expWeightsUpdate_self_ne_top hr.neg hM' (1 / β)

/-- **Exact variational identity for the KL-regularized reward objective**:
for any probability measures `P_ref` and `P` with `klDiv P P_ref ≠ ∞`, `P_ref`-a.e. bounded
measurable reward `r`, and nonzero temperature `β ≠ 0`:
$$\int r \, dP - \beta \, D_{\mathrm{KL}}(P \,\|\, P_{\mathrm{ref}}) =
  \beta \log \int \exp\bigl(\tfrac{1}{\beta} r\bigr) \, dP_{\mathrm{ref}} -
  \beta \, D_{\mathrm{KL}}\bigl(P \,\|\, \pi'_{\beta}\bigr).$$ -/
theorem dpoOptimalMeasure_variational_eq {P_ref P : Measure Y} [IsProbabilityMeasure P_ref]
    [IsProbabilityMeasure P] {r : Y → ℝ} (hr : AEMeasurable r P_ref) {M : ℝ}
    (hM : ∀ᵐ y ∂P_ref, |r y| ≤ M) (hkl : klDiv P P_ref ≠ ∞) {β : ℝ} (hβ : β ≠ 0) :
    ∫ y, r y ∂P - β * (klDiv P P_ref).toReal =
      β * log (∫ y, exp ((1 / β) * r y) ∂P_ref) -
        β * (klDiv P (dpoOptimalMeasure P_ref r β)).toReal := by
  have hM' : ∀ᵐ y ∂P_ref, |(-r) y| ≤ M := hM.mono fun y hy ↦ by simpa using hy
  have hid := mirror_descent_variational_eq hr.neg hM' hkl (1 / β)
  have hneg_int : ∫ y, (-r) y ∂P = -∫ y, r y ∂P := integral_neg r
  have hexp_eq : (∫ y, exp (-(1 / β) * (-r) y) ∂P_ref) =
      ∫ y, exp ((1 / β) * r y) ∂P_ref := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp
  rw [hneg_int, hexp_eq] at hid
  rw [dpoOptimalMeasure]
  have hid_mul := congrArg (fun t : ℝ ↦ -β * t) hid
  have h1 : -β * ((1 / β) * -∫ y, r y ∂P + (klDiv P P_ref).toReal) =
      ∫ y, r y ∂P - β * (klDiv P P_ref).toReal := by
    field_simp
    ring
  have h2 : -β * ((klDiv P (expWeightsUpdate P_ref (1 / β) fun y ↦ -r y)).toReal -
      log (∫ y, exp ((1 / β) * r y) ∂P_ref)) =
      β * log (∫ y, exp ((1 / β) * r y) ∂P_ref) -
        β * (klDiv P (expWeightsUpdate P_ref (1 / β) fun y ↦ -r y)).toReal := by
    ring
  exact h1.symm.trans (hid_mul.trans h2)

/-- Value of the KL-regularized reward objective at `dpoOptimalMeasure P_ref r β`:
$$\int r \, d\pi'_{\beta} - \beta \, D_{\mathrm{KL}}(\pi'_{\beta} \,\|\, P_{\mathrm{ref}}) =
  \beta \log \int \exp\bigl(\tfrac{1}{\beta} r\bigr) \, dP_{\mathrm{ref}}.$$ -/
theorem dpo_kl_objective_at_optimal {P_ref : Measure Y} [IsProbabilityMeasure P_ref]
    {r : Y → ℝ} (hr : AEMeasurable r P_ref) {M : ℝ} (hM : ∀ᵐ y ∂P_ref, |r y| ≤ M)
    {β : ℝ} (hβ : β ≠ 0) :
    ∫ y, r y ∂(dpoOptimalMeasure P_ref r β) -
        β * (klDiv (dpoOptimalMeasure P_ref r β) P_ref).toReal =
      β * log (∫ y, exp ((1 / β) * r y) ∂P_ref) := by
  have : IsProbabilityMeasure (dpoOptimalMeasure P_ref r β) :=
    dpoOptimalMeasure_isProbabilityMeasure hr hM β
  have hkl : klDiv (dpoOptimalMeasure P_ref r β) P_ref ≠ ∞ :=
    klDiv_dpoOptimalMeasure_ne_top hr hM β
  rw [dpoOptimalMeasure_variational_eq hr hM hkl hβ, klDiv_self, ENNReal.toReal_zero, mul_zero,
    sub_zero]

/-- **Variational optimality of `dpoOptimalMeasure`**: for `0 < β` and any probability measure `P`
with `klDiv P P_ref ≠ ∞`,
$$\int r \, dP - \beta \, D_{\mathrm{KL}}(P \,\|\, P_{\mathrm{ref}}) \le
  \int r \, d\pi'_{\beta} - \beta \, D_{\mathrm{KL}}(\pi'_{\beta} \,\|\, P_{\mathrm{ref}}).$$ -/
theorem dpo_kl_objective_le {P_ref P : Measure Y} [IsProbabilityMeasure P_ref]
    [IsProbabilityMeasure P] {r : Y → ℝ} (hr : AEMeasurable r P_ref) {M : ℝ}
    (hM : ∀ᵐ y ∂P_ref, |r y| ≤ M) (hkl : klDiv P P_ref ≠ ∞) {β : ℝ} (hβ : 0 < β) :
    ∫ y, r y ∂P - β * (klDiv P P_ref).toReal ≤
      ∫ y, r y ∂(dpoOptimalMeasure P_ref r β) -
        β * (klDiv (dpoOptimalMeasure P_ref r β) P_ref).toReal := by
  rw [dpoOptimalMeasure_variational_eq hr hM hkl hβ.ne',
    dpo_kl_objective_at_optimal hr hM hβ.ne']
  have hnonneg : 0 ≤ β * (klDiv P (dpoOptimalMeasure P_ref r β)).toReal :=
    mul_nonneg hβ.le ENNReal.toReal_nonneg
  linarith

/-- **Existence and uniqueness of the KL-regularized reward maximizer**:
for `0 < β`, `dpoOptimalMeasure P_ref r β` is the unique probability measure `P` with
`klDiv P P_ref ≠ ∞` attaining the maximum objective
`β * log (∫ y, exp ((1 / β) * r y) ∂P_ref)`. -/
theorem existsUnique_dpoOptimalMeasure {P_ref : Measure Y} [IsProbabilityMeasure P_ref]
    {r : Y → ℝ} (hr : AEMeasurable r P_ref) {M : ℝ} (hM : ∀ᵐ y ∂P_ref, |r y| ≤ M)
    {β : ℝ} (hβ : 0 < β) :
    ∃! P : Measure Y, IsProbabilityMeasure P ∧ klDiv P P_ref ≠ ∞ ∧
      ∫ y, r y ∂P - β * (klDiv P P_ref).toReal =
        β * log (∫ y, exp ((1 / β) * r y) ∂P_ref) := by
  refine ⟨dpoOptimalMeasure P_ref r β,
    ⟨dpoOptimalMeasure_isProbabilityMeasure hr hM β, klDiv_dpoOptimalMeasure_ne_top hr hM β,
      dpo_kl_objective_at_optimal hr hM hβ.ne'⟩, ?_⟩
  rintro P ⟨hPprob, hkl, heq⟩
  have hM' : ∀ᵐ y ∂P_ref, |(-r) y| ≤ M := hM.mono fun y hy ↦ by simpa using hy
  have h_md : (1 / β) * ∫ y, (-r) y ∂P + (klDiv P P_ref).toReal =
      -log (∫ y, exp (-(1 / β) * (-r) y) ∂P_ref) := by
    have hneg_int : ∫ y, (-r) y ∂P = -∫ y, r y ∂P := integral_neg r
    have hexp_eq : (∫ y, exp (-(1 / β) * (-r) y) ∂P_ref) =
        ∫ y, exp ((1 / β) * r y) ∂P_ref := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp
    rw [hneg_int, hexp_eq]
    have hβ_ne : β ≠ 0 := hβ.ne'
    have hid := congrArg (fun t : ℝ ↦ -(t / β)) heq
    have hL : -((∫ y, r y ∂P - β * (klDiv P P_ref).toReal) / β) =
        (1 / β) * -∫ y, r y ∂P + (klDiv P P_ref).toReal := by
      field_simp
      ring
    have hR : -(β * log (∫ y, exp ((1 / β) * r y) ∂P_ref) / β) =
        -log (∫ y, exp ((1 / β) * r y) ∂P_ref) := by
      field_simp
    exact hL.symm.trans (hid.trans hR)
  exact (mirror_descent_obj_eq_iff hr.neg hM' hkl (1 / β)).mp h_md

/-- **Prompt-averaged KL-regularized DPO objective**: given a finite prompt
distribution `promptDist : ProbDist X`, reference conditional policies `polRef : X → Measure Y`,
and bounded measurable rewards `r : X → Y → ℝ`, the prompt-averaged objective
$$\sum_{x} d(x) \Bigl(\mathbb{E}_{y \sim \pi(\cdot \mid x)}[r(x, y)] -
  \beta D_{\mathrm{KL}}(\pi(\cdot \mid x) \,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))\Bigr)$$
is maximized by `pol x = dpoOptimalMeasure (polRef x) (r x) β`. -/
theorem promptAveragedDPOObjective_le {X : Type*} [Fintype X] (promptDist : ProbDist X)
    (polRef pol : X → Measure Y) [∀ x, IsProbabilityMeasure (polRef x)]
    [∀ x, IsProbabilityMeasure (pol x)] (r : X → Y → ℝ)
    (hr : ∀ x, AEMeasurable (r x) (polRef x)) (M : ℝ)
    (hM : ∀ x, ∀ᵐ y ∂(polRef x), |r x y| ≤ M) (hkl : ∀ x, klDiv (pol x) (polRef x) ≠ ∞)
    {β : ℝ} (hβ : 0 < β) :
    (∑ x : X, promptDist.1 x *
        (∫ y, r x y ∂(pol x) - β * (klDiv (pol x) (polRef x)).toReal)) ≤
      ∑ x : X, promptDist.1 x *
        (∫ y, r x y ∂(dpoOptimalMeasure (polRef x) (r x) β) -
          β * (klDiv (dpoOptimalMeasure (polRef x) (r x) β) (polRef x)).toReal) := by
  refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
    (dpo_kl_objective_le (hr x) (hM x) (hkl x) hβ) (promptDist.nonneg x)

/-- **Prompt-averaged KL-regularized DPO objective on a general measurable prompt space**:
given any measurable prompt space `X` with prompt measure `promptDist : Measure X`, reference
conditional policies `polRef : X → Measure Y`, and bounded measurable rewards `r : X → Y → ℝ`,
the prompt-averaged objective
$$\int_X \Bigl(\mathbb{E}_{y \sim \pi(\cdot \mid x)}[r(x, y)] -
  \beta D_{\mathrm{KL}}(\pi(\cdot \mid x) \,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))\Bigr) \,
  d(\mathrm{promptDist})$$
is maximized by `pol x = dpoOptimalMeasure (polRef x) (r x) β`. -/
theorem promptAveragedDPOObjective_measure_le {X : Type*} [MeasurableSpace X]
    (promptDist : Measure X)
    (polRef pol : X → Measure Y) [∀ x, IsProbabilityMeasure (polRef x)]
    [∀ x, IsProbabilityMeasure (pol x)] (r : X → Y → ℝ)
    (hr : ∀ x, AEMeasurable (r x) (polRef x)) (M : ℝ)
    (hM : ∀ x, ∀ᵐ y ∂(polRef x), |r x y| ≤ M) (hkl : ∀ x, klDiv (pol x) (polRef x) ≠ ∞)
    {β : ℝ} (hβ : 0 < β)
    (hint₁ : Integrable
      (fun x ↦ ∫ y, r x y ∂(pol x) - β * (klDiv (pol x) (polRef x)).toReal) promptDist)
    (hint₂ : Integrable
      (fun x ↦ ∫ y, r x y ∂(dpoOptimalMeasure (polRef x) (r x) β) -
        β * (klDiv (dpoOptimalMeasure (polRef x) (r x) β) (polRef x)).toReal) promptDist) :
    ∫ x, (∫ y, r x y ∂(pol x) - β * (klDiv (pol x) (polRef x)).toReal) ∂promptDist ≤
      ∫ x, (∫ y, r x y ∂(dpoOptimalMeasure (polRef x) (r x) β) -
        β * (klDiv (dpoOptimalMeasure (polRef x) (r x) β) (polRef x)).toReal) ∂promptDist :=
  integral_mono hint₁ hint₂ fun x ↦ dpo_kl_objective_le (hr x) (hM x) (hkl x) hβ

/-- **Constant-reward reduction on general measurable action spaces**: when `r y = c` is
constant, `dpoOptimalMeasure P_ref (fun _ ↦ c) β = P_ref`. -/
theorem dpoOptimalMeasure_const {P_ref : Measure Y} [IsProbabilityMeasure P_ref] (c β : ℝ) :
    dpoOptimalMeasure P_ref (fun _ ↦ c) β = P_ref :=
  expWeightsUpdate_const P_ref (1 / β) (-c)

end VariationalDPO

/-! ### 2. InfoAgg Factorization `π(· | x) = π_ref(· | x) ∪plus p_r(· | x; β)` -/

section InfoAggFactorization

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- Softmax reward distribution $p_r(\cdot \mid x; \beta) \propto \exp\bigl(\frac{1}{\beta}
r(x, \cdot)\bigr)$ on a finite nonempty action space `Y`. -/
@[expose]
noncomputable def rewardSoftmaxDist (r : Y → ℝ) (β : ℝ) : ProbDist Y :=
  ⟨fun y ↦ exp ((1 / β) * r y) / ∑ z : Y, exp ((1 / β) * r z), by
    have hsum_pos : 0 < ∑ z : Y, exp ((1 / β) * r z) :=
      Finset.sum_pos (fun z _ ↦ exp_pos _) Finset.univ_nonempty
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩
    · exact div_nonneg (exp_pos _).le hsum_pos.le
    · rw [← Finset.sum_div, div_self hsum_pos.ne']⟩

/-- Pointwise evaluation of `rewardSoftmaxDist`. -/
@[simp]
theorem rewardSoftmaxDist_apply (r : Y → ℝ) (β : ℝ) (y : Y) :
    (rewardSoftmaxDist r β).1 y = exp ((1 / β) * r y) / ∑ z : Y, exp ((1 / β) * r z) :=
  rfl

/-- Every action receives strictly positive probability under `rewardSoftmaxDist r β`. -/
theorem rewardSoftmaxDist_pos (r : Y → ℝ) (β : ℝ) (y : Y) :
    0 < (rewardSoftmaxDist r β).1 y := by
  have hsum_pos : 0 < ∑ z : Y, exp ((1 / β) * r z) :=
    Finset.sum_pos (fun z _ ↦ exp_pos _) Finset.univ_nonempty
  exact div_pos (exp_pos _) hsum_pos

omit [Nonempty Y] in
private lemma dpo_partition_pos (polRef : ProbDist Y) (r : Y → ℝ) (β : ℝ) :
    0 < ∑ z : Y, polRef.1 z * exp ((1 / β) * r z) := by
  obtain ⟨y₀, hy₀⟩ := polRef.exists_pos
  exact Finset.sum_pos_iff_of_nonneg (fun z _ ↦ mul_nonneg (polRef.nonneg z) (exp_pos _).le) |>.mpr
    ⟨y₀, Finset.mem_univ y₀, mul_pos hy₀ (exp_pos _)⟩

/-- Closed-form finite-action DPO policy:
$$\pi'(y) = \frac{\pi_{\mathrm{ref}}(y) \exp\bigl(\frac{1}{\beta} r(y)\bigr)}{Z}.$$ -/
@[expose]
noncomputable def dpoPolicy (polRef : ProbDist Y) (r : Y → ℝ) (β : ℝ) : ProbDist Y :=
  ⟨fun y ↦ (polRef.1 y * exp ((1 / β) * r y)) / ∑ z : Y, polRef.1 z * exp ((1 / β) * r z), by
    have hZ : 0 < ∑ z : Y, polRef.1 z * exp ((1 / β) * r z) := dpo_partition_pos polRef r β
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩
    · exact div_nonneg (mul_nonneg (polRef.nonneg y) (exp_pos _).le) hZ.le
    · rw [← Finset.sum_div, div_self hZ.ne']⟩

omit [Nonempty Y] in
/-- Pointwise evaluation of `dpoPolicy`. -/
@[simp]
theorem dpoPolicy_apply (polRef : ProbDist Y) (r : Y → ℝ) (β : ℝ) (y : Y) :
    (dpoPolicy polRef r β).1 y =
      (polRef.1 y * exp ((1 / β) * r y)) / ∑ z : Y, polRef.1 z * exp ((1 / β) * r z) :=
  rfl

/-- **InfoAgg reinterpretation of DPO**: for any reference policy
`polRef : ProbDist Y`, reward function `r : Y → ℝ`, and parameter `β : ℝ`, the optimal DPO policy
equals the InfoAgg combination of the reference policy and the softmax reward distribution:
$$\pi(\cdot \mid x) = \pi_{\mathrm{ref}}(\cdot \mid x) \cupplus p_r(\cdot \mid x; \beta).$$ -/
theorem dpoPolicy_eq_infoAgg (polRef : ProbDist Y) (r : Y → ℝ) (β : ℝ) (_hβ : β ≠ 0) :
    dpoPolicy polRef r β = infoAgg polRef (rewardSoftmaxDist r β) := by
  have hS : 0 < ∑ z : Y, exp ((1 / β) * r z) :=
    Finset.sum_pos (fun z _ ↦ exp_pos _) Finset.univ_nonempty
  have hZ : 0 < ∑ z : Y, polRef.1 z * exp ((1 / β) * r z) := dpo_partition_pos polRef r β
  let c : ℝ := (∑ z : Y, exp ((1 / β) * r z)) / (∑ z : Y, polRef.1 z * exp ((1 / β) * r z))
  have hc : 0 < c := div_pos hS hZ
  refine infoAgg_proportional hc fun y ↦ ?_
  rw [dpoPolicy_apply, rewardSoftmaxDist_apply]
  have hSne : (∑ z : Y, exp ((1 / β) * r z)) ≠ 0 := hS.ne'
  have hZne : (∑ z : Y, polRef.1 z * exp ((1 / β) * r z)) ≠ 0 := hZ.ne'
  dsimp [c]
  field_simp

omit [Nonempty Y] in
/-- Measure-theoretic bridge between `dpoOptimalMeasure` and `dpoPolicy`: when the reference
measure `P_ref` on a finite measurable singleton space `Y` is `(probDistEquivPMF polRef).toMeasure`,
the singleton measure `(dpoOptimalMeasure P_ref r β) {y}` equals
`ENNReal.ofReal ((dpoPolicy polRef r β).1 y)`. -/
theorem dpoOptimalMeasure_eq_dpoPolicy [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (polRef : ProbDist Y) (r : Y → ℝ) (β : ℝ) (_hβ : β ≠ 0) (y : Y) :
    (dpoOptimalMeasure (probDistEquivPMF polRef).toMeasure r β) {y} =
      ENNReal.ofReal ((dpoPolicy polRef r β).1 y) := by
  let P_ref : Measure Y := (probDistEquivPMF polRef).toMeasure
  have hP_ref_apply : ∀ z : Y, P_ref {z} = ENNReal.ofReal (polRef.1 z) := fun z ↦ by
    rw [PMF.toMeasure_apply_singleton _ z (MeasurableSet.singleton z)]
    rfl
  have hP_ref_real : ∀ z : Y, P_ref.real {z} = polRef.1 z := fun z ↦ by
    rw [measureReal_def, hP_ref_apply z, ENNReal.toReal_ofReal (polRef.nonneg z)]
  have hint_exp : ∫ z, exp ((1 / β) * r z) ∂P_ref =
      ∑ z : Y, polRef.1 z * exp ((1 / β) * r z) := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hP_ref_real z, smul_eq_mul]
  rw [dpoOptimalMeasure_def]
  have htilted := tilted_apply' P_ref (fun z ↦ (1 / β) * r z) (MeasurableSet.singleton y)
  rw [htilted, Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, hint_exp, hP_ref_apply y, mul_comm (ENNReal.ofReal (polRef.1 y)),
    ← ENNReal.ofReal_mul (div_nonneg (exp_pos _).le (dpo_partition_pos polRef r β).le),
    dpoPolicy_apply, div_mul_eq_mul_div, mul_comm (exp ((1 / β) * r y))]

end InfoAggFactorization

/-! ### 3. Constant-Reward Reduction & Exploration / Exploitation Asymptotics -/

section AsymptoticsAndInsights

private lemma tendsto_finset_sum {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- **Constant-reward reduction (softmax distribution)**: when `r y = c` is constant across all
actions `y`, `rewardSoftmaxDist (fun _ ↦ c) β` equals `uniformProbDist Y`. -/
theorem rewardSoftmaxDist_const (c β : ℝ) (_hβ : β ≠ 0) :
    rewardSoftmaxDist (fun _ : Y ↦ c) β = uniformProbDist Y := by
  have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  ext y
  rw [rewardSoftmaxDist_apply, uniformProbDist_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hexp_ne : exp ((1 / β) * c) ≠ 0 := (exp_pos _).ne'
  rw [mul_comm (Fintype.card Y : ℝ), div_mul_eq_div_div, div_self hexp_ne]

/-- **Constant-reward reduction for DPO policy**: when `r y = c` is constant for all `y`, the
optimal DPO policy reverts identically to the reference policy:
`dpoPolicy polRef (fun _ ↦ c) β = polRef`. -/
theorem dpoPolicy_const (polRef : ProbDist Y) (c β : ℝ) (hβ : β ≠ 0) :
    dpoPolicy polRef (fun _ ↦ c) β = polRef := by
  rw [dpoPolicy_eq_infoAgg _ _ _ hβ, rewardSoftmaxDist_const _ _ hβ, infoAgg_uniform]

/-- **Exploration limit ($\beta \to +\infty$, softmax distribution)**: as `β → atTop`,
`rewardSoftmaxDist r β` converges pointwise to the uniform distribution `uniformProbDist Y`. -/
theorem tendsto_rewardSoftmaxDist_atTop (r : Y → ℝ) (y : Y) :
    Tendsto (fun β : ℝ ↦ (rewardSoftmaxDist r β).1 y) atTop
      (𝓝 ((uniformProbDist Y).1 y)) := by
  have hterm : ∀ z : Y, Tendsto (fun β : ℝ ↦ exp ((1 / β) * r z)) atTop (𝓝 1) := fun z ↦ by
    have hmul : Tendsto (fun β : ℝ ↦ β⁻¹ * r z) atTop (𝓝 (0 * r z)) :=
      tendsto_inv_atTop_zero.mul_const (r z)
    have hexp : Tendsto (fun β : ℝ ↦ exp (β⁻¹ * r z)) atTop (𝓝 (exp (0 * r z))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hmul
    simpa [one_div] using hexp
  have hsum : Tendsto (fun β : ℝ ↦ ∑ z : Y, exp ((1 / β) * r z)) atTop
      (𝓝 (∑ _z : Y, (1 : ℝ))) :=
    tendsto_finset_sum Finset.univ _ _ fun z _ ↦ hterm z
  have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hsum' : Tendsto (fun β : ℝ ↦ ∑ z : Y, exp ((1 / β) * r z)) atTop
      (𝓝 (Fintype.card Y : ℝ)) := by
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  simp_rw [rewardSoftmaxDist_apply, uniformProbDist_apply]
  exact (hterm y).div hsum' hcard_pos.ne'

omit [Nonempty Y] in
/-- **Exploration limit ($\beta \to +\infty$) for DPO policy**: as `β → atTop`, the optimal DPO
policy `dpoPolicy polRef r β` converges pointwise to the reference policy `polRef`. -/
theorem tendsto_dpoPolicy_atTop (polRef : ProbDist Y) (r : Y → ℝ) (y : Y) :
    Tendsto (fun β : ℝ ↦ (dpoPolicy polRef r β).1 y) atTop (𝓝 (polRef.1 y)) := by
  have hterm : ∀ z : Y,
      Tendsto (fun β : ℝ ↦ polRef.1 z * exp ((1 / β) * r z)) atTop (𝓝 (polRef.1 z)) := fun z ↦ by
    have hmul : Tendsto (fun β : ℝ ↦ β⁻¹ * r z) atTop (𝓝 (0 * r z)) :=
      tendsto_inv_atTop_zero.mul_const (r z)
    have hexp : Tendsto (fun β : ℝ ↦ exp (β⁻¹ * r z)) atTop (𝓝 (exp (0 * r z))) :=
      Real.continuous_exp.continuousAt.tendsto.comp hmul
    have hexp' : Tendsto (fun β : ℝ ↦ exp ((1 / β) * r z)) atTop (𝓝 1) := by
      simpa [one_div] using hexp
    simpa using (tendsto_const_nhds (x := polRef.1 z)).mul hexp'
  have hsum : Tendsto (fun β : ℝ ↦ ∑ z : Y, polRef.1 z * exp ((1 / β) * r z)) atTop
      (𝓝 (∑ z : Y, polRef.1 z)) :=
    tendsto_finset_sum Finset.univ _ _ fun z _ ↦ hterm z
  have hsum' : Tendsto (fun β : ℝ ↦ ∑ z : Y, polRef.1 z * exp ((1 / β) * r z)) atTop (𝓝 1) := by
    simpa [polRef.sum_eq_one] using hsum
  have hdiv : Tendsto (fun β : ℝ ↦ (polRef.1 y * exp ((1 / β) * r y)) /
      ∑ z : Y, polRef.1 z * exp ((1 / β) * r z)) atTop (𝓝 (polRef.1 y / 1)) :=
    (hterm y).div hsum' one_ne_zero
  simpa [dpoPolicy_apply] using hdiv

private lemma tendsto_exp_sub_div_nhdsGT_zero {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun β : ℝ ↦ exp ((a - b) / β)) (𝓝[>] 0)
      (𝓝 (if a = b then 1 else 0)) := by
  by_cases h : a = b
  · subst h
    simp only [sub_self, zero_div, exp_zero, ↓reduceIte]
    exact tendsto_const_nhds
  · have hlt : a - b < 0 := sub_neg.mpr (lt_of_le_of_ne hab h)
    simp only [h, ↓reduceIte]
    have hdiv : Tendsto (fun β : ℝ ↦ (a - b) * β⁻¹) (𝓝[>] 0) atBot :=
      Tendsto.const_mul_atTop_of_neg hlt tendsto_inv_nhdsGT_zero
    have hexp : Tendsto (fun β : ℝ ↦ exp ((a - b) * β⁻¹)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hdiv
    simpa [div_eq_mul_inv] using hexp

omit [Nonempty Y] in
private lemma dpoPolicy_eq_shifted (polRef : ProbDist Y) (r : Y → ℝ) (c β : ℝ) (y : Y) :
    (dpoPolicy polRef r β).1 y =
      (polRef.1 y * exp ((r y - c) / β)) / ∑ z : Y, polRef.1 z * exp ((r z - c) / β) := by
  rw [dpoPolicy_apply]
  have hexp_ne : exp (c / β) ≠ 0 := (exp_pos _).ne'
  have hnum : polRef.1 y * exp ((1 / β) * r y) =
      exp (c / β) * (polRef.1 y * exp ((r y - c) / β)) := by
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  have hden : (∑ z : Y, polRef.1 z * exp ((1 / β) * r z)) =
      exp (c / β) * ∑ z : Y, polRef.1 z * exp ((r z - c) / β) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hexp_ne]

/-- **Exploitation limit ($\beta \to 0^+$, softmax distribution)**: as `β → 𝓝[>] 0`,
`rewardSoftmaxDist r β` converges pointwise to `setUniformProbDist argmaxSet hArgmax`, the
uniform distribution over reward-maximizing actions `argmaxSet = {y | r y = max_z r z}`. -/
theorem tendsto_rewardSoftmaxDist_nhdsGT_zero [DecidableEq Y] (r : Y → ℝ) (y : Y) :
    let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty r
    let argmaxSet : Finset Y := Finset.univ.filter (fun z ↦ r z = rMax)
    have hArgmax : argmaxSet.Nonempty := by
      obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
      exact ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, hmax.symm⟩⟩
    Tendsto (fun β : ℝ ↦ (rewardSoftmaxDist r β).1 y) (𝓝[>] 0)
      (𝓝 ((setUniformProbDist argmaxSet hArgmax).1 y)) := by
  intro rMax argmaxSet hArgmax
  have hle : ∀ z : Y, r z ≤ rMax := fun z ↦ Finset.le_sup' r (Finset.mem_univ z)
  have hterm : ∀ z : Y, Tendsto (fun β : ℝ ↦ exp ((r z - rMax) / β)) (𝓝[>] 0)
      (𝓝 (if z ∈ argmaxSet then (1 : ℝ) else 0)) := fun z ↦ by
    have hz_iff : z ∈ argmaxSet ↔ r z = rMax := by simp [argmaxSet]
    simp_rw [hz_iff]
    exact tendsto_exp_sub_div_nhdsGT_zero (hle z)
  have hsum : Tendsto (fun β : ℝ ↦ ∑ z : Y, exp ((r z - rMax) / β)) (𝓝[>] 0)
      (𝓝 (∑ z : Y, if z ∈ argmaxSet then (1 : ℝ) else 0)) :=
    tendsto_finset_sum Finset.univ _ _ fun z _ ↦ hterm z
  have hsum_eq : (∑ z : Y, if z ∈ argmaxSet then (1 : ℝ) else 0) = (argmaxSet.card : ℝ) := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∈ argmaxSet) = argmaxSet := by
      ext z
      simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_pos : (0 : ℝ) < argmaxSet.card := Nat.cast_pos.mpr hArgmax.card_pos
  have hsum' : Tendsto (fun β : ℝ ↦ ∑ z : Y, exp ((r z - rMax) / β)) (𝓝[>] 0)
      (𝓝 (argmaxSet.card : ℝ)) :=
    hsum_eq ▸ hsum
  have hrew : (fun β : ℝ ↦ (rewardSoftmaxDist r β).1 y) =
      fun β : ℝ ↦ exp ((r y - rMax) / β) / ∑ z : Y, exp ((r z - rMax) / β) := by
    ext β
    rw [rewardSoftmaxDist_apply]
    have hexp_ne : exp (rMax / β) ≠ 0 := (exp_pos _).ne'
    have hnum : exp ((1 / β) * r y) = exp (rMax / β) * exp ((r y - rMax) / β) := by
      rw [← exp_add]
      congr 1
      ring
    have hden : (∑ z : Y, exp ((1 / β) * r z)) =
        exp (rMax / β) * ∑ z : Y, exp ((r z - rMax) / β) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← exp_add]
      congr 1
      ring
    rw [hnum, hden, mul_div_mul_left _ _ hexp_ne]
  rw [hrew, setUniformProbDist_apply]
  have hlim : (if y ∈ argmaxSet then (1 : ℝ) else 0) / (argmaxSet.card : ℝ) =
      if y ∈ argmaxSet then 1 / (argmaxSet.card : ℝ) else 0 := by
    split_ifs <;> simp
  rw [← hlim]
  exact (hterm y).div hsum' hcard_pos.ne'

/-- **Exploitation limit ($\beta \to 0^+$) for DPO policy**: whenever the reference policy
assigns positive probability to at least one reward-maximizing action in
`argmaxSet = {y | r y = max_z r z}`, as `β → 𝓝[>] 0` the optimal DPO policy `dpoPolicy polRef r β`
converges pointwise to `setAgg polRef argmaxSet hArgmax` (the conditional restriction of `polRef`
to reward maximizers). -/
theorem tendsto_dpoPolicy_nhdsGT_zero [DecidableEq Y] (polRef : ProbDist Y) (r : Y → ℝ)
    (hpos_max : 0 < ∑ z ∈ Finset.univ.filter
      (fun z ↦ r z = Finset.univ.sup' Finset.univ_nonempty r), polRef.1 z) (y : Y) :
    let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty r
    let argmaxSet : Finset Y := Finset.univ.filter (fun z ↦ r z = rMax)
    have hArgmax : argmaxSet.Nonempty := by
      obtain ⟨z₀, hz₀, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
      exact ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, hmax.symm⟩⟩
    Tendsto (fun β : ℝ ↦ (dpoPolicy polRef r β).1 y) (𝓝[>] 0)
      (𝓝 ((setAgg polRef argmaxSet hArgmax).1 y)) := by
  intro rMax argmaxSet hArgmax
  have hle : ∀ z : Y, r z ≤ rMax := fun z ↦ Finset.le_sup' r (Finset.mem_univ z)
  have hterm : ∀ z : Y, Tendsto (fun β : ℝ ↦ polRef.1 z * exp ((r z - rMax) / β)) (𝓝[>] 0)
      (𝓝 (if z ∈ argmaxSet then polRef.1 z else 0)) := fun z ↦ by
    have hexp := tendsto_exp_sub_div_nhdsGT_zero (hle z)
    have hmul := (tendsto_const_nhds (x := polRef.1 z)).mul hexp
    have hlim : polRef.1 z * (if r z = rMax then (1 : ℝ) else 0) =
        if z ∈ argmaxSet then polRef.1 z else 0 := by
      simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp
    exact hlim ▸ hmul
  have hsum : Tendsto (fun β : ℝ ↦ ∑ z : Y, polRef.1 z * exp ((r z - rMax) / β)) (𝓝[>] 0)
      (𝓝 (∑ z : Y, if z ∈ argmaxSet then polRef.1 z else 0)) :=
    tendsto_finset_sum Finset.univ _ _ fun z _ ↦ hterm z
  have hsum_eq : (∑ z : Y, if z ∈ argmaxSet then polRef.1 z else 0) =
      ∑ z ∈ argmaxSet, polRef.1 z := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∈ argmaxSet) = argmaxSet := by
      ext z
      simp
    rw [hfilt]
  have hsum_pos : 0 < ∑ z ∈ argmaxSet, polRef.1 z := hpos_max
  have hsum' : Tendsto (fun β : ℝ ↦ ∑ z : Y, polRef.1 z * exp ((r z - rMax) / β)) (𝓝[>] 0)
      (𝓝 (∑ z ∈ argmaxSet, polRef.1 z)) :=
    hsum_eq ▸ hsum
  have hrew : (fun β : ℝ ↦ (dpoPolicy polRef r β).1 y) =
      fun β : ℝ ↦ (polRef.1 y * exp ((r y - rMax) / β)) /
        ∑ z : Y, polRef.1 z * exp ((r z - rMax) / β) := by
    ext β
    exact dpoPolicy_eq_shifted polRef r rMax β y
  rw [hrew, setAgg_apply_of_sum_pos polRef argmaxSet hArgmax hsum_pos y]
  have hlim : (if y ∈ argmaxSet then polRef.1 y else 0) / (∑ z ∈ argmaxSet, polRef.1 z) =
      if y ∈ argmaxSet then polRef.1 y / ∑ z ∈ argmaxSet, polRef.1 z else 0 := by
    split_ifs <;> simp
  rw [← hlim]
  exact (hterm y).div hsum' hsum_pos.ne'

/-- **Pure-exploitation limit for a unique reward maximizer**: if `yStar : Y` strictly maximizes `r`
(`∀ z ≠ yStar, r z < r yStar`) and `0 < polRef yStar`, then as `β → 𝓝[>] 0` the optimal DPO
policy `dpoPolicy polRef r β` converges pointwise to the Dirac point mass at `yStar`. -/
theorem tendsto_dpoPolicy_nhdsGT_zero_unique [DecidableEq Y] (polRef : ProbDist Y) (r : Y → ℝ)
    (yStar : Y) (hmax : ∀ z : Y, z ≠ yStar → r z < r yStar)
    (hpos : 0 < polRef.1 yStar) (y : Y) :
    Tendsto (fun β : ℝ ↦ (dpoPolicy polRef r β).1 y) (𝓝[>] 0)
      (𝓝 (if y = yStar then 1 else 0)) := by
  have hrMax : Finset.univ.sup' Finset.univ_nonempty r = r yStar := by
    refine le_antisymm ?_ (Finset.le_sup' r (Finset.mem_univ yStar))
    refine Finset.sup'_le Finset.univ_nonempty r fun z _ ↦ ?_
    by_cases hz : z = yStar
    · subst hz
      exact le_rfl
    · exact (hmax z hz).le
  have hfilt : Finset.univ.filter (fun z ↦ r z = Finset.univ.sup' Finset.univ_nonempty r) =
      {yStar} := by
    ext z
    rw [hrMax, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hz⟩ ↦ ?_, fun hz ↦ ⟨Finset.mem_univ z, hz ▸ rfl⟩⟩
    by_contra hne
    exact (hmax z hne).ne hz
  have hpos_max :
      0 < ∑ z ∈ Finset.univ.filter (fun z ↦ r z = Finset.univ.sup' Finset.univ_nonempty r),
        polRef.1 z := by
    rw [hfilt, Finset.sum_singleton]
    exact hpos
  have ht := tendsto_dpoPolicy_nhdsGT_zero polRef r hpos_max y
  have hsing : (setAgg polRef
      (Finset.univ.filter (fun z ↦ r z = Finset.univ.sup' Finset.univ_nonempty r))
      ⟨yStar, Finset.mem_filter.mpr ⟨Finset.mem_univ yStar, hrMax.symm⟩⟩).1 y =
      if y = yStar then 1 else 0 := by
    have hset : ∀ (A : Finset Y) (hA : A.Nonempty), A = {yStar} →
        (setAgg polRef A hA).1 y = if y = yStar then 1 else 0 := by
      rintro A hA rfl
      exact setAgg_singleton polRef yStar hpos y
    exact hset _ _ hfilt
  exact hsing ▸ ht

omit [Nonempty Y] in
/-- **Log-odds probability ratio identity for `dpoPolicy`**: for any reference policy
`polRef : ProbDist Y`, reward `r : Y → ℝ`, nonzero parameter `β ≠ 0`, and actions `y₁, y₂ : Y`
with `0 < polRef y₂`,
`(dpoPolicy polRef r β).1 y₁ / (dpoPolicy polRef r β).1 y₂ =
  (polRef.1 y₁ / polRef.1 y₂) * exp ((r y₁ - r y₂) / β)`. -/
theorem dpoPolicy_ratio_eq (polRef : ProbDist Y) (r : Y → ℝ) (β : ℝ) (_hβ : β ≠ 0)
    (y₁ y₂ : Y) (_h₂ : 0 < polRef.1 y₂) :
    (dpoPolicy polRef r β).1 y₁ / (dpoPolicy polRef r β).1 y₂ =
      (polRef.1 y₁ / polRef.1 y₂) * exp ((r y₁ - r y₂) / β) := by
  rw [dpoPolicy_apply, dpoPolicy_apply]
  have hZ_ne : (∑ z : Y, polRef.1 z * exp ((1 / β) * r z)) ≠ 0 :=
    (dpo_partition_pos polRef r β).ne'
  rw [div_div_div_cancel_right₀ hZ_ne, mul_div_mul_comm, ← exp_sub]
  congr 2
  ring

omit [Nonempty Y] in
/-- **Reward sensitivity (log-odds monotonicity)**: for any `0 < β` and actions `y₁, y₂` with
positive reference probabilities `0 < polRef y₁` and `0 < polRef y₂`, increasing the reward gap
`r₁ y₁ - r₁ y₂ < r₂ y₁ - r₂ y₂` strictly increases the DPO policy probability ratio:
`(dpoPolicy polRef r₁ β).1 y₁ / (dpoPolicy polRef r₁ β).1 y₂ <
  (dpoPolicy polRef r₂ β).1 y₁ / (dpoPolicy polRef r₂ β).1 y₂`. -/
theorem dpoPolicy_ratio_lt_of_lt (polRef : ProbDist Y) (r₁ r₂ : Y → ℝ) {β : ℝ} (hβ : 0 < β)
    {y₁ y₂ : Y} (h₁ : 0 < polRef.1 y₁) (h₂ : 0 < polRef.1 y₂)
    (hgap : r₁ y₁ - r₁ y₂ < r₂ y₁ - r₂ y₂) :
    (dpoPolicy polRef r₁ β).1 y₁ / (dpoPolicy polRef r₁ β).1 y₂ <
      (dpoPolicy polRef r₂ β).1 y₁ / (dpoPolicy polRef r₂ β).1 y₂ := by
  rw [dpoPolicy_ratio_eq polRef r₁ β hβ.ne' y₁ y₂ h₂,
    dpoPolicy_ratio_eq polRef r₂ β hβ.ne' y₁ y₂ h₂]
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hgap hβ)) (div_pos h₁ h₂)

/-- Concrete non-degenerate binary-action DPO witness verifying variational optimality
(`dpo_kl_objective_le`), the InfoAgg representation
`dpoPolicy polRef r β = infoAgg polRef (rewardSoftmaxDist r β)`, constant-reward reversion, and
exact coordinate values on `polRef = (1/3, 2/3)`, `r = ![0, log 2]`, `β = 1`. -/
theorem dpo_concrete_witness :
    let polRef : ProbDist (Fin 2) := ⟨![1 / 3, 2 / 3], ProbabilityTheory.isProbDist_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩⟩
    let r : Fin 2 → ℝ := ![0, log 2]
    let P_ref : Measure (Fin 2) := (probDistEquivPMF polRef).toMeasure
    dpoPolicy polRef r 1 = infoAgg polRef (rewardSoftmaxDist r 1) ∧
    (dpoPolicy polRef r 1).1 0 = 1 / 5 ∧
    (dpoPolicy polRef r 1).1 1 = 4 / 5 ∧
    dpoPolicy polRef (fun _ ↦ (5 : ℝ)) 1 = polRef ∧
    (∫ y, r y ∂P_ref - 1 * (klDiv P_ref P_ref).toReal ≤
      ∫ y, r y ∂(dpoOptimalMeasure P_ref r 1) -
        1 * (klDiv (dpoOptimalMeasure P_ref r 1) P_ref).toReal) := by
  intro polRef r P_ref
  have hr : AEMeasurable r P_ref := Measurable.of_discrete.aemeasurable
  have hM : ∀ᵐ y ∂P_ref, |r y| ≤ log 2 := ae_of_all _ fun i ↦ by
    fin_cases i
    · change |r 0| ≤ log 2
      rw [show r 0 = 0 from rfl, abs_zero]
      exact Real.log_nonneg one_le_two
    · change |r 1| ≤ log 2
      rw [show r 1 = log 2 from rfl, abs_of_nonneg (Real.log_nonneg one_le_two)]
  have hkl : klDiv P_ref P_ref ≠ ∞ := by simp [klDiv_self]
  refine ⟨dpoPolicy_eq_infoAgg polRef r 1 one_ne_zero, ?_, ?_,
    dpoPolicy_const polRef 5 1 one_ne_zero,
    dpo_kl_objective_le hr hM hkl zero_lt_one⟩
  · rw [dpoPolicy_apply, Fin.sum_univ_two]
    rw [show polRef.1 0 = 1 / 3 from rfl, show polRef.1 1 = 2 / 3 from rfl,
      show r 0 = 0 from rfl, show r 1 = log 2 from rfl]
    rw [mul_zero, exp_zero, one_div_one, one_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · rw [dpoPolicy_apply, Fin.sum_univ_two]
    rw [show polRef.1 0 = 1 / 3 from rfl, show polRef.1 1 = 2 / 3 from rfl,
      show r 0 = 0 from rfl, show r 1 = log 2 from rfl]
    rw [mul_zero, exp_zero, one_div_one, one_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num

end AsymptoticsAndInsights

end Papers.arxiv_2401_15867
