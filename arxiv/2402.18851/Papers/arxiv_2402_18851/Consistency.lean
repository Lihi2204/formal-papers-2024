module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrishabh Patil, Kara Hoppe, Yonatan Mintz,
   "Applications of 0-1 Neural Networks in Prescription and Prediction", arXiv:2402.18851 (v1),
   https://arxiv.org/abs/2402.18851, DOI: https://doi.org/10.1007/s10729-025-09751-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.ParametricStability.Basic
public import PaperLib.Optimization.VariationalAnalysis.StochasticEpiLower
public import Papers.arxiv_2402_18851.CausalPrescription
public import Papers.arxiv_2402_18851.ConsistencyLSC
public import Papers.arxiv_2402_18851.EmpiricalLLN
public import Papers.arxiv_2402_18851.NetworkMIP
public import Papers.arxiv_2402_18851.UnitFeasibility
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Optimization.VariationalStability.StochasticEpiConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic Epi-Convergence (Proposition 6) and Main Consistency Theorem (Theorem 3)

This module completes the statistical consistency theory for mixed-integer prescriptive neural
networks from Section 3.3 and Appendices B.5–B.7 (`lines 404–440`, `821–847`) of Vrishabh Patil,
Kara Hoppe, and Yonatan Mintz, *"Applications of 0-1 Neural Networks in Prescription and
Prediction"* (`arXiv:2402.18851v1`), under standard Lean axioms:

1. **Empirical and population MIP objectives (`empObj`, `popObj`)**: defines $\Phi_n(\theta)$ and
   $\Phi(\theta)$, establishes sample lower semicontinuity (`lowerSemicontinuousOn_empObj`),
   population integrability and uniform boundedness (`integrable_mipUnitLoss`, `abs_popObj_le`),
   and population lower semicontinuity (`lowerSemicontinuousOn_popObj`) via `ENNReal` Fatou's lemma
   (`MeasureTheory.lintegral_liminf_le`) on compact feasible parameter sets.
2. **Proposition 6**: proves Dominated Convergence along shrinking
   open-ball radii `r_k = 1 / (k + 1)` (`tendsto_localPopInf`) and combines Proposition 5 with
   `VariationalAnalysis.tendstoLowerInProbAt_of_localInf` and
   `PaperLib.EpiConvergence.tendstoLowerInProbOn_of_forall_at` to deduce global guarded setwise
   lower approximation in probability `prop_val_func_lsc`.
3. **Theorem 3**: proves pointwise convergence in probability at
   population minimizers (`tendstoInMeasure_empObj_fixed`), derives approximate and exact argmin
   consistency (`thm_main_consistent_approx`, `thm_main_consistent`) and optimal-value consistency
   (`tendstoInMeasure_sInf_empObj`) via Vogel–Lachout Theorem 4.3, specializes directly to the
   doubly robust score under Assumptions 1–4 (`thm_main_consistent_dr`), records the sign
   counterexample (`exists_pos_sign_minimizes_worse_outcome`), and verifies joint non-vacuity on a
   continuous-covariate Design 1 i.i.d. product space (`consistency_nonvacuous_witness`).

## Main declarations

- `Papers.arxiv_2402_18851.empObj`, `Papers.arxiv_2402_18851.popObj`,
  `Papers.arxiv_2402_18851.lowerSemicontinuousOn_empObj`,
  `Papers.arxiv_2402_18851.integrable_mipUnitLoss`,
  `Papers.arxiv_2402_18851.abs_popObj_le`,
  `Papers.arxiv_2402_18851.lowerSemicontinuousOn_popObj`
- `Papers.arxiv_2402_18851.tendsto_localPopInf`, `Papers.arxiv_2402_18851.prop_val_func_lsc`,
  `Papers.arxiv_2402_18851.tendstoInMeasure_empObj_fixed`
- `Papers.arxiv_2402_18851.thm_main_consistent_approx`,
  `Papers.arxiv_2402_18851.thm_main_consistent`,
  `Papers.arxiv_2402_18851.tendstoInMeasure_sInf_empObj`,
  `Papers.arxiv_2402_18851.thm_main_consistent_dr`
- `Papers.arxiv_2402_18851.exists_pos_sign_minimizes_worse_outcome`,
  `Papers.arxiv_2402_18851.consistency_nonvacuous_witness`

## Source correspondence

- Section 3.3 (`lines 435–439`) and Appendix B.6 (`lines 839–842`):
  `empObj`, `popObj`, `lowerSemicontinuousOn_popObj`, `tendsto_localPopInf`, `prop_val_func_lsc`.
- Section 3.3 (`lines 405–412`) and Appendix B.7 (`lines 843–846`):
  `thm_main_consistent_approx`, `thm_main_consistent`, `tendstoInMeasure_sInf_empObj`,
  `thm_main_consistent_dr`.

## Formalization notes

- Section 3.3 (`lines 404, 414`) in `arXiv:2402.18851v1`: prose omits the minus sign from the
  prescription minimization loss $\mathcal{L}_n = -\sum_{t \in \mathcal{T}} h_{i,t,L} \hat{\psi}$
  (`line 380`) and Appendix B.4 `line 798` ($\varphi = \min -\sum_{t} h_{t,L} \psi_t$). Minimizing
  $+\sum_t h_{t,L} \psi_t$ selects the minimum-reward policy instead of maximizing expected outcome
  (`exists_pos_sign_minimizes_worse_outcome`), so `popObj` and `empObj` retain the negated loss
  from `line 380` and `line 798`.
-/

public section

namespace Papers.arxiv_2402_18851

open Filter MeasureTheory PaperLib ProbabilityTheory Topology
open scoped ENNReal

/-! ### 1. Empirical and Population MIP Objectives and Lower Semicontinuity -/

section ObjectivesAndFatou

variable {F T Ω : Type*} {K m : ℕ}

/-- Empirical MIP prescription objective
$\Phi_n(\theta, \omega) =
\frac{1}{n} \sum_{i=0}^{n-1} \varphi(\theta, Z_i(\omega); \hat{\psi}_n(\omega))$. -/
noncomputable def empObj [Fintype F] [Fintype T] (A : Finset ℝ) (M ε_mip : ℝ)
    (Z : ℕ → Ω → (F → ℝ) × T × ℝ) (ψHat : ℕ → Ω → (F → ℝ) × T × ℝ → T → ℝ)
    (n : ℕ) (ω : Ω) (θ : NetworkParams F T K m) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, mipUnitLoss A M ε_mip (ψHat n ω) θ (Z i ω)

theorem empObj_def [Fintype F] [Fintype T] (A : Finset ℝ) (M ε_mip : ℝ)
    (Z : ℕ → Ω → (F → ℝ) × T × ℝ) (ψHat : ℕ → Ω → (F → ℝ) × T × ℝ → T → ℝ) :
    empObj (K := K) (m := m) A M ε_mip Z ψHat = fun (n : ℕ) ω θ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, mipUnitLoss A M ε_mip (ψHat n ω) θ (Z i ω) := by rfl

@[simp, grind =]
theorem empObj_apply [Fintype F] [Fintype T] (A : Finset ℝ) (M ε_mip : ℝ)
    (Z : ℕ → Ω → (F → ℝ) × T × ℝ) (ψHat : ℕ → Ω → (F → ℝ) × T × ℝ → T → ℝ)
    (n : ℕ) (ω : Ω) (θ : NetworkParams F T K m) :
    empObj A M ε_mip Z ψHat n ω θ =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, mipUnitLoss A M ε_mip (ψHat n ω) θ (Z i ω) := by rfl

/-- Population MIP prescription objective
$\Phi(\theta) = \mathbb{E}_P[\varphi(\theta, Z_0; \psi)]$. -/
noncomputable def popObj [Fintype F] [Fintype T] [MeasurableSpace Ω] (P : Measure Ω)
    (A : Finset ℝ) (M ε_mip : ℝ) (ψ : (F → ℝ) × T × ℝ → T → ℝ)
    (Z₀_rv : Ω → (F → ℝ) × T × ℝ) (θ : NetworkParams F T K m) : ℝ :=
  ∫ ω, mipUnitLoss A M ε_mip ψ θ (Z₀_rv ω) ∂P

theorem popObj_def [Fintype F] [Fintype T] [MeasurableSpace Ω] (P : Measure Ω)
    (A : Finset ℝ) (M ε_mip : ℝ) (ψ : (F → ℝ) × T × ℝ → T → ℝ)
    (Z₀_rv : Ω → (F → ℝ) × T × ℝ) (θ : NetworkParams F T K m) :
    popObj P A M ε_mip ψ Z₀_rv θ =
      ∫ ω, mipUnitLoss A M ε_mip ψ θ (Z₀_rv ω) ∂P := by rfl

private lemma lowerSemicontinuousOn_finsetSum_local {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) (S : Set X) (hf : ∀ a ∈ s, LowerSemicontinuousOn (f a) S) :
    LowerSemicontinuousOn (fun x ↦ ∑ a ∈ s, f a x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowerSemicontinuous_const.lowerSemicontinuousOn S
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma lowerSemicontinuousOn_const_mul_local {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {S : Set X} {c : ℝ} (hc : 0 ≤ c) (hf : LowerSemicontinuousOn f S) :
    LowerSemicontinuousOn (fun x ↦ c * f x) S := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using lowerSemicontinuous_const.lowerSemicontinuousOn S
  · intro x hx y hy
    exact (hf x hx (y / c) ((div_lt_iff₀' hc_pos).mpr hy)).mono fun x' hx' ↦
      (div_lt_iff₀' hc_pos).mp hx'

/-- Sample-wise lower semicontinuity of `θ ↦ empObj A M ε_mip Z ψHat n ω θ` on `Θ₀` whenever
each observation `Z i ω` (`i < n`) belongs to `Z₀`. -/
theorem lowerSemicontinuousOn_empObj [Fintype F] [Fintype T]
    {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} {Z₀ : Set ((F → ℝ) × T × ℝ)}
    {Z : ℕ → Ω → (F → ℝ) × T × ℝ} {ψHat : ℕ → Ω → (F → ℝ) × T × ℝ → T → ℝ}
    {n : ℕ} {ω : Ω}
    (hne : ∀ θ ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ z.1).Nonempty)
    (hZ_mem : ∀ i ∈ Finset.range n, Z i ω ∈ Z₀) :
    LowerSemicontinuousOn (empObj A M ε_mip Z ψHat n ω) Θ₀ := by
  let : TopologicalSpace T := ⊥
  have hterm : ∀ i ∈ Finset.range n,
      LowerSemicontinuousOn (fun θ ↦ mipUnitLoss A M ε_mip (ψHat n ω) θ (Z i ω)) Θ₀ := by
    intro i hi
    let ψi : (F → ℝ) × T × ℝ → T → ℝ := fun _ t ↦ ψHat n ω (Z i ω) t
    have heq : (fun θ : NetworkParams F T K m ↦ mipUnitLoss A M ε_mip (ψHat n ω) θ (Z i ω)) =
        fun θ : NetworkParams F T K m ↦ mipUnitLoss A M ε_mip ψi θ (Z i ω) := by
      funext θ
      simp only [mipUnitLoss_def, correspondenceInf_def, ψi]
    rw [heq]
    exact (prop_lsc_mipUnitLoss (ψ := ψi) hM (fun _ ↦ continuousOn_const) hne).comp
      (Continuous.prodMk_left (Z i ω)).continuousOn fun θ hθ ↦ ⟨hθ, hZ_mem i hi⟩
  have hsum := lowerSemicontinuousOn_finsetSum_local (Finset.range n) _ Θ₀ hterm
  have heq : empObj (K := K) (m := m) A M ε_mip Z ψHat n ω =
      fun θ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, mipUnitLoss A M ε_mip (ψHat n ω) θ (Z i ω) := rfl
  rw [heq]
  exact lowerSemicontinuousOn_const_mul_local (inv_nonneg.mpr (Nat.cast_nonneg n)) hsum

/-- `P`-integrability of `ω ↦ mipUnitLoss A M ε_mip ψ θ (Z₀_rv ω)` for any `θ ∈ Θ₀` under
uniform score boundedness and feasibility on `Θ₀ ×ˢ Z₀`. -/
theorem integrable_mipUnitLoss [Fintype F] [Fintype T] [TopologicalSpace T] [DiscreteTopology T]
    [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} {Z₀ : Set ((F → ℝ) × T × ℝ)} (hZ₀ : MeasurableSet Z₀)
    {ψ : (F → ℝ) × T × ℝ → T → ℝ} (hψ_cont : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    {B_ψ : ℝ} (hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    {Z₀_rv : Ω → (F → ℝ) × T × ℝ} (hZ_meas : Measurable Z₀_rv)
    (hZ_mem : ∀ᵐ ω ∂P, Z₀_rv ω ∈ Z₀) {θ : NetworkParams F T K m} (hθ : θ ∈ Θ₀) :
    Integrable (fun ω ↦ mipUnitLoss A M ε_mip ψ θ (Z₀_rv ω)) P := by
  let fCut : (F → ℝ) × T × ℝ → ℝ :=
    Z₀.indicator fun z ↦ mipUnitLoss A M ε_mip ψ θ z
  have hf_meas : Measurable (fun ω ↦ fCut (Z₀_rv ω)) :=
    (measurableOn_mipUnitLoss hM hZ₀ hψ_cont hne hθ).comp hZ_meas
  have hf_bd : ∀ᵐ ω ∂P, ‖fCut (Z₀_rv ω)‖ ≤ B_ψ := by
    filter_upwards [hZ_mem] with ω hω
    simp only [fCut, Set.indicator_of_mem hω, Real.norm_eq_abs]
    exact abs_mipUnitLoss_le (hne θ hθ _ hω) (hψ_bd _ hω)
  have hf_int : Integrable (fun ω ↦ fCut (Z₀_rv ω)) P :=
    Integrable.mono' (integrable_const B_ψ) hf_meas.aestronglyMeasurable hf_bd
  exact hf_int.congr (hZ_mem.mono fun ω hω ↦ Set.indicator_of_mem hω _)

/-- Uniform magnitude bound `|popObj P A M ε_mip ψ Z₀_rv θ| ≤ B_ψ` for any `θ ∈ Θ₀`. -/
theorem abs_popObj_le [Fintype F] [Fintype T] [TopologicalSpace T] [DiscreteTopology T]
    [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} {Z₀ : Set ((F → ℝ) × T × ℝ)} (hZ₀ : MeasurableSet Z₀)
    {ψ : (F → ℝ) × T × ℝ → T → ℝ} (hψ_cont : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    {B_ψ : ℝ} (hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    {Z₀_rv : Ω → (F → ℝ) × T × ℝ} (hZ_meas : Measurable Z₀_rv)
    (hZ_mem : ∀ᵐ ω ∂P, Z₀_rv ω ∈ Z₀) {θ : NetworkParams F T K m} (hθ : θ ∈ Θ₀) :
    |popObj P A M ε_mip ψ Z₀_rv θ| ≤ B_ψ := by
  have hint := integrable_mipUnitLoss hM hZ₀ hψ_cont hψ_bd hne hZ_meas hZ_mem hθ
  have hae : ∀ᵐ ω ∂P, ‖mipUnitLoss A M ε_mip ψ θ (Z₀_rv ω)‖ ≤ B_ψ := by
    filter_upwards [hZ_mem] with ω hω
    rw [Real.norm_eq_abs]
    exact abs_mipUnitLoss_le (hne θ hθ _ hω) (hψ_bd _ hω)
  calc |popObj P A M ε_mip ψ Z₀_rv θ|
      = ‖∫ ω, mipUnitLoss A M ε_mip ψ θ (Z₀_rv ω) ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖mipUnitLoss A M ε_mip ψ θ (Z₀_rv ω)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ _ω : Ω, B_ψ ∂P := integral_mono_ae hint.norm (integrable_const B_ψ) hae
    _ = B_ψ := by simp

/-- Lower semicontinuity of the population objective `θ ↦ popObj P A M ε_mip ψ Z₀_rv θ` on
`Θ₀`, derived by applying `ENNReal` Fatou's lemma (`MeasureTheory.lintegral_liminf_le`) to the
nonnegative shift `B_ψ + Z₀.indicator (mipUnitLoss ...)`. -/
theorem lowerSemicontinuousOn_popObj [Fintype F] [Fintype T] [TopologicalSpace T]
    [DiscreteTopology T] [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} {Z₀ : Set ((F → ℝ) × T × ℝ)} (hZ₀ : MeasurableSet Z₀)
    {ψ : (F → ℝ) × T × ℝ → T → ℝ} (hψ_cont : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    {B_ψ : ℝ} (hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    {Z₀_rv : Ω → (F → ℝ) × T × ℝ} (hZ_meas : Measurable Z₀_rv)
    (hZ_mem : ∀ᵐ ω ∂P, Z₀_rv ω ∈ Z₀) :
    LowerSemicontinuousOn (popObj P A M ε_mip ψ Z₀_rv) Θ₀ := by
  intro θ₀ hθ₀ c hc
  by_cases hc_neg : c < -B_ψ
  · refine eventually_nhdsWithin_of_forall fun θ hθ ↦ ?_
    have hbd := abs_le.mp (abs_popObj_le hM hZ₀ hψ_cont hψ_bd hne hZ_meas hZ_mem hθ)
    linarith [hbd.1]
  · have hc_ge : -B_ψ ≤ c := not_lt.mp hc_neg
    have hB0 : 0 ≤ B_ψ := by
      obtain ⟨ω₀, hω₀⟩ := hZ_mem.exists
      exact (abs_nonneg _).trans (abs_mipUnitLoss_le (hne θ₀ hθ₀ _ hω₀) (hψ_bd _ hω₀))
    let fCut : Θ₀ → (F → ℝ) × T × ℝ → ℝ := fun θ ↦
      Z₀.indicator fun z ↦ mipUnitLoss A M ε_mip ψ θ.1 z
    let g : Θ₀ → Ω → ℝ≥0∞ := fun θ ω ↦ ENNReal.ofReal (B_ψ + fCut θ (Z₀_rv ω))
    have hg_meas : ∀ θ : Θ₀, Measurable (g θ) := fun θ ↦
      (measurable_const.add
        ((measurableOn_mipUnitLoss hM hZ₀ hψ_cont hne θ.2).comp hZ_meas)).ennreal_ofReal
    have hf_nonneg : ∀ θ : Θ₀, 0 ≤ᵐ[P] fun ω ↦ B_ψ + fCut θ (Z₀_rv ω) := fun θ ↦ by
      filter_upwards [hZ_mem] with ω hω
      simp only [Pi.zero_apply, fCut, Set.indicator_of_mem hω]
      linarith [(abs_le.mp (abs_mipUnitLoss_le (hne θ.1 θ.2 _ hω) (hψ_bd _ hω))).1]
    have hg_lintegral : ∀ θ : Θ₀,
        ∫⁻ ω, g θ ω ∂P = ENNReal.ofReal (B_ψ + popObj P A M ε_mip ψ Z₀_rv θ.1) := by
      intro θ
      have hf_int_raw := integrable_mipUnitLoss hM hZ₀ hψ_cont hψ_bd hne hZ_meas hZ_mem θ.2
      have hf_int_cut : Integrable (fun ω ↦ fCut θ (Z₀_rv ω)) P :=
        hf_int_raw.congr (hZ_mem.mono fun ω hω ↦ (Set.indicator_of_mem hω _).symm)
      have hshift_int : Integrable (fun ω ↦ B_ψ + fCut θ (Z₀_rv ω)) P :=
        (integrable_const B_ψ).add hf_int_cut
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hshift_int (hf_nonneg θ)]
      congr 1
      rw [integral_add (integrable_const B_ψ) hf_int_cut, integral_const, measureReal_def,
        measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, popObj_def]
      congr 1
      exact integral_congr_ae (hZ_mem.mono fun ω hω ↦ Set.indicator_of_mem hω _)
    have hae_liminf : ∀ᵐ ω ∂P,
        g ⟨θ₀, hθ₀⟩ ω ≤ Filter.liminf (fun θ : Θ₀ ↦ g θ ω) (𝓝 ⟨θ₀, hθ₀⟩) := by
      filter_upwards [hZ_mem] with ω hω
      refine le_of_forall_lt fun r hr ↦ ?_
      have hlsc_z : LowerSemicontinuousOn
          (fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) Θ₀ :=
        (prop_lsc_mipUnitLoss hM hψ_cont hne).comp
          (Continuous.prodMk_left (Z₀_rv ω)).continuousOn fun θ' hθ' ↦ ⟨hθ', hω⟩
      set a : ℝ := B_ψ + mipUnitLoss A M ε_mip ψ θ₀ (Z₀_rv ω)
      have h0a : 0 < a := by
        simpa [g, fCut, Set.indicator_of_mem hω, ENNReal.ofReal_pos, a] using bot_le.trans_lt hr
      have hr_lt_top : r < ⊤ := hr.trans_le le_top
      have hr_lt_a : r.toReal < a := by
        have hlt_real : ENNReal.ofReal r.toReal < ENNReal.ofReal a := by
          simpa [ENNReal.ofReal_toReal hr_lt_top.ne, g, fCut, Set.indicator_of_mem hω, a] using hr
        exact (ENNReal.ofReal_lt_ofReal_iff h0a).mp hlt_real
      let m_mid : ℝ := (r.toReal + a) / 2
      have hrm : r.toReal < m_mid := by dsimp only [m_mid]; linarith
      have hma : m_mid < a := by dsimp only [m_mid]; linarith
      have hr_lt_m : r < ENNReal.ofReal m_mid := by
        rw [← ENNReal.ofReal_toReal hr_lt_top.ne]
        exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hrm) |>.mpr hrm
      have hev_within : ∀ᶠ θ' in 𝓝[Θ₀] θ₀,
          m_mid - B_ψ < mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω) :=
        hlsc_z θ₀ hθ₀ (m_mid - B_ψ) (by linarith)
      have hev_sub : ∀ᶠ θ : Θ₀ in 𝓝 ⟨θ₀, hθ₀⟩,
          ENNReal.ofReal m_mid ≤ g θ ω := by
        refine (eventually_nhds_subtype_iff Θ₀ ⟨θ₀, hθ₀⟩ _ |>.mpr hev_within).mono fun θ hθ ↦ ?_
        simp only [g, fCut, Set.indicator_of_mem hω]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact hr_lt_m.trans_le (Filter.le_liminf_of_le
        ((Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩).isCoboundedUnder_ge) hev_sub)
    have h_fatou : ENNReal.ofReal (B_ψ + popObj P A M ε_mip ψ Z₀_rv θ₀) ≤
        Filter.liminf (fun θ : Θ₀ ↦ ENNReal.ofReal (B_ψ + popObj P A M ε_mip ψ Z₀_rv θ.1))
          (𝓝 ⟨θ₀, hθ₀⟩) := by
      calc ENNReal.ofReal (B_ψ + popObj P A M ε_mip ψ Z₀_rv θ₀)
          = ∫⁻ ω, g ⟨θ₀, hθ₀⟩ ω ∂P := (hg_lintegral ⟨θ₀, hθ₀⟩).symm
        _ ≤ ∫⁻ ω, Filter.liminf (fun θ : Θ₀ ↦ g θ ω) (𝓝 ⟨θ₀, hθ₀⟩) ∂P :=
            lintegral_mono_ae hae_liminf
        _ ≤ Filter.liminf (fun θ : Θ₀ ↦ ∫⁻ ω, g θ ω ∂P) (𝓝 ⟨θ₀, hθ₀⟩) :=
            MeasureTheory.lintegral_liminf_le hg_meas
        _ = Filter.liminf (fun θ : Θ₀ ↦ ENNReal.ofReal (B_ψ + popObj P A M ε_mip ψ Z₀_rv θ.1))
              (𝓝 ⟨θ₀, hθ₀⟩) := by simp_rw [hg_lintegral]
    have h0_pop : 0 < B_ψ + popObj P A M ε_mip ψ Z₀_rv θ₀ := by linarith
    have h_strict : ENNReal.ofReal (B_ψ + c) <
        Filter.liminf (fun θ : Θ₀ ↦ ENNReal.ofReal (B_ψ + popObj P A M ε_mip ψ Z₀_rv θ.1))
          (𝓝 ⟨θ₀, hθ₀⟩) :=
      ((ENNReal.ofReal_lt_ofReal_iff h0_pop).mpr (by linarith)).trans_le h_fatou
    have hev_sub := Filter.eventually_lt_of_lt_liminf h_strict
    refine (eventually_nhds_subtype_iff Θ₀ ⟨θ₀, hθ₀⟩ (fun θ ↦ c < popObj P A M ε_mip ψ Z₀_rv θ)).mp
      (hev_sub.mono fun θ hθ ↦ ?_)
    have hpos_val : 0 < B_ψ + popObj P A M ε_mip ψ Z₀_rv θ.1 :=
      ENNReal.ofReal_pos.mp ((bot_le).trans_lt hθ)
    linarith [(ENNReal.ofReal_lt_ofReal_iff hpos_val).mp hθ]

end ObjectivesAndFatou

/-! ### 2. Proposition 6 (Setwise Lower Approximation in Probability) -/

section Prop6ValFuncLSC

variable {F T Ω : Type*} {K m : ℕ}

/-- Dominated Convergence limit for local open-ball population infima: for any `θ ∈ Θ₀`,
$\lim_{k \to \infty} H^{1/(k+1)}(\theta) = \Phi(\theta)$, so for every `δ > 0` there exists
`r > 0` with `popObj ... θ - δ < localPopInf ... θ r`. -/
theorem tendsto_localPopInf [Fintype F] [Fintype T] [TopologicalSpace T] [DiscreteTopology T]
    [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} (hΘ₀ : IsCompact Θ₀)
    {Z₀ : Set ((F → ℝ) × T × ℝ)} (hZ₀ : MeasurableSet Z₀)
    {ψ : (F → ℝ) × T × ℝ → T → ℝ} (hψ_cont : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    {B_ψ : ℝ} (hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    {Z₀_rv : Ω → (F → ℝ) × T × ℝ} (hZ_meas : Measurable Z₀_rv)
    (hZ_mem : ∀ᵐ ω ∂P, Z₀_rv ω ∈ Z₀) {θ : NetworkParams F T K m} (hθ : θ ∈ Θ₀) :
    Tendsto (fun k : ℕ ↦ localPopInf P A M ε_mip Θ₀ ψ Z₀_rv θ (1 / ((k : ℝ) + 1))) atTop
      (𝓝 (popObj P A M ε_mip ψ Z₀_rv θ)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧
      popObj P A M ε_mip ψ Z₀_rv θ - δ < localPopInf P A M ε_mip Θ₀ ψ Z₀_rv θ r) := by
  let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by dsimp [r]; positivity
  let Fseq : ℕ → Ω → ℝ := fun k ω ↦
    Z₀.indicator (fun z ↦
      sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' z) '' (Θ₀ ∩ Metric.ball θ (r k)))) (Z₀_rv ω)
  let Flim : Ω → ℝ := fun ω ↦
    Z₀.indicator (fun z ↦ mipUnitLoss A M ε_mip ψ θ z) (Z₀_rv ω)
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (Fseq k) P := fun k ↦
    ((measurableOn_localInf_mipUnitLoss hM hΘ₀ hZ₀ hψ_cont hne hθ (hr_pos k)).comp
      hZ_meas).aestronglyMeasurable
  have hF_bd : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖Fseq k ω‖ ≤ B_ψ := fun k ↦ by
    filter_upwards [hZ_mem] with ω hω
    simp only [Fseq, Set.indicator_of_mem hω, Real.norm_eq_abs]
    have hS_ne : (Θ₀ ∩ Metric.ball θ (r k)).Nonempty :=
      ⟨θ, hθ, Metric.mem_ball_self (hr_pos k)⟩
    have hbdd : BddBelow ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) ''
        (Θ₀ ∩ Metric.ball θ (r k))) := by
      refine ⟨-B_ψ, ?_⟩
      rintro _ ⟨θ', hθ', rfl⟩
      exact (abs_le.mp (abs_mipUnitLoss_le (hne θ' hθ'.1 _ hω) (hψ_bd _ hω))).1
    have hmem : mipUnitLoss A M ε_mip ψ θ (Z₀_rv ω) ∈
        (fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) '' (Θ₀ ∩ Metric.ball θ (r k)) :=
      ⟨θ, ⟨hθ, Metric.mem_ball_self (hr_pos k)⟩, rfl⟩
    refine abs_le.mpr ⟨le_csInf (hS_ne.image _) ?_, (csInf_le hbdd hmem).trans ?_⟩
    · rintro _ ⟨θ', hθ', rfl⟩
      exact (abs_le.mp (abs_mipUnitLoss_le (hne θ' hθ'.1 _ hω) (hψ_bd _ hω))).1
    · exact (abs_le.mp (abs_mipUnitLoss_le (hne θ hθ _ hω) (hψ_bd _ hω))).2
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Fseq k ω) atTop (𝓝 (Flim ω)) := by
    filter_upwards [hZ_mem] with ω hω
    rw [Metric.tendsto_atTop]
    intro η hη
    have hlsc_z : LowerSemicontinuousOn
        (fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) Θ₀ :=
      (prop_lsc_mipUnitLoss hM hψ_cont hne).comp
        (Continuous.prodMk_left (Z₀_rv ω)).continuousOn fun θ' hθ' ↦ ⟨hθ', hω⟩
    have hev_nhds := hlsc_z θ hθ (mipUnitLoss A M ε_mip ψ θ (Z₀_rv ω) - η / 2) (by linarith)
    rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev_nhds
    obtain ⟨ρ, hρ, hsub⟩ := hev_nhds
    obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt hρ
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hrk_lt : r k < ρ := by
      have hle_k : 1 / ((k : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      exact hle_k.trans_lt hK₀
    simp only [Fseq, Flim, Set.indicator_of_mem hω, Real.dist_eq]
    have hS_ne : (Θ₀ ∩ Metric.ball θ (r k)).Nonempty :=
      ⟨θ, hθ, Metric.mem_ball_self (hr_pos k)⟩
    have hbdd_k : BddBelow ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) ''
        (Θ₀ ∩ Metric.ball θ (r k))) := by
      refine ⟨-B_ψ, ?_⟩
      rintro _ ⟨θ', hθ', rfl⟩
      exact (abs_le.mp (abs_mipUnitLoss_le (hne θ' hθ'.1 _ hω) (hψ_bd _ hω))).1
    have hupper : sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) ''
        (Θ₀ ∩ Metric.ball θ (r k))) ≤ mipUnitLoss A M ε_mip ψ θ (Z₀_rv ω) :=
      csInf_le hbdd_k (Set.mem_image_of_mem _ ⟨hθ, Metric.mem_ball_self (hr_pos k)⟩)
    have hlower : mipUnitLoss A M ε_mip ψ θ (Z₀_rv ω) - η / 2 ≤
        sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' (Z₀_rv ω)) ''
          (Θ₀ ∩ Metric.ball θ (r k))) := by
      refine le_csInf (hS_ne.image _) ?_
      rintro _ ⟨θ', ⟨hθ'Θ, hθ'ball⟩, rfl⟩
      exact (hsub ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hθ'ball).trans hrk_lt), hθ'Θ⟩).le
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ B_ψ)
    hF_meas (integrable_const B_ψ) hF_bd hF_lim
  have hlim : Tendsto (fun k : ℕ ↦ localPopInf P A M ε_mip Θ₀ ψ Z₀_rv θ (r k)) atTop
      (𝓝 (popObj P A M ε_mip ψ Z₀_rv θ)) := by
    have h_eq_seq : ∀ k : ℕ, localPopInf P A M ε_mip Θ₀ ψ Z₀_rv θ (r k) = ∫ ω, Fseq k ω ∂P :=
      fun k ↦ by
        rw [localPopInf_def]
        exact integral_congr_ae (hZ_mem.mono fun ω hω ↦ by
          dsimp only [Fseq]
          exact (Set.indicator_of_mem hω fun z ↦
            sInf ((fun θ' ↦ mipUnitLoss A M ε_mip ψ θ' z) '' (Θ₀ ∩ Metric.ball θ (r k)))).symm)
    have h_eq_lim : popObj P A M ε_mip ψ Z₀_rv θ = ∫ ω, Flim ω ∂P := by
      rw [popObj_def]
      exact integral_congr_ae (hZ_mem.mono fun ω hω ↦ by
        dsimp only [Flim]
        exact (Set.indicator_of_mem hω fun z ↦ mipUnitLoss A M ε_mip ψ θ z).symm)
    simp_rw [h_eq_seq, h_eq_lim]
    exact hdct
  refine ⟨hlim, fun δ hδ ↦ ?_⟩
  have hev := (tendsto_order.mp hlim).1 (popObj P A M ε_mip ψ Z₀_rv θ - δ) (by linarith)
  obtain ⟨k, hk⟩ := eventually_atTop.mp hev
  exact ⟨r k, hr_pos k, hk k le_rfl⟩

/-- **Proposition 6**: under Assumptions 3–4, i.i.d. observations
taking values a.s. in `Z₀`, compact feasible parameters `Θ₀`, and bounded continuous population
scores `ψ` on `Z₀`, the empirical MIP objective `empObj A M ε_mip Z ψHat` is a guarded setwise
lower semicontinuous approximation in probability (`PaperLib.EpiConvergence.TendstoLowerInProbOn`)
to `popObj P A M ε_mip ψ (Z 0)` across the entire parameter set `Θ₀`. -/
theorem prop_val_func_lsc [Fintype F] [Fintype T] [TopologicalSpace T] [DiscreteTopology T]
    [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} (hΘ₀ : IsCompact Θ₀)
    {Z₀ : Set ((F → ℝ) × T × ℝ)} (hZ₀ : MeasurableSet Z₀)
    {Z : ℕ → Ω → (F → ℝ) × T × ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Z₀)
    (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_ident : ∀ i, ProbabilityTheory.IdentDistrib (Z i) (Z 0) P P)
    {ψHat : ℕ → Ω → (F → ℝ) × T × ℝ → T → ℝ} {ψ : (F → ℝ) × T × ℝ → T → ℝ}
    (hψ_cont : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    {B_ψ : ℝ} (hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    (hCons : IsConsistentScoreSeq P Z ψHat ψ) :
    PaperLib.EpiConvergence.TendstoLowerInProbOn P (empObj A M ε_mip Z ψHat) atTop
      (popObj P A M ε_mip ψ (Z 0)) Θ₀ := by
  have hpop_lsc : LowerSemicontinuousOn (popObj P A M ε_mip ψ (Z 0)) Θ₀ :=
    lowerSemicontinuousOn_popObj hM hZ₀ hψ_cont hψ_bd hne (hZ_meas 0) (hZ_mem 0)
  have hZ_all : ∀ᵐ ω ∂P, ∀ i, Z i ω ∈ Z₀ := ae_all_iff.mpr hZ_mem
  refine PaperLib.EpiConvergence.tendstoLowerInProbOn_of_forall_at hpop_lsc fun θ hθ ↦ ?_
  refine VariationalAnalysis.tendstoLowerInProbAt_of_localInf
    (fun r n ω ↦ localEmpInf A M ε_mip Θ₀ Z ψHat θ r n ω)
    (fun r ↦ localPopInf P A M ε_mip Θ₀ ψ (Z 0) θ r) ?_ ?_ ?_
  · intro r hr
    refine Eventually.of_forall fun n ↦ ?_
    filter_upwards [hZ_all] with ω hωZ θ' hθ'
    rw [localEmpInf_def, empObj_apply]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hB : ∀ t : T, |ψHat n ω (Z i ω) t| ≤ ∑ t' : T, |ψHat n ω (Z i ω) t'| := fun t ↦
      Finset.single_le_sum (f := fun t' ↦ |ψHat n ω (Z i ω) t'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
    have hbdd : BddBelow ((fun θ'' ↦ mipUnitLoss A M ε_mip (ψHat n ω) θ'' (Z i ω)) ''
        (Θ₀ ∩ Metric.ball θ r)) := by
      refine ⟨-(∑ t' : T, |ψHat n ω (Z i ω) t'|), ?_⟩
      rintro _ ⟨θ'', hθ'', rfl⟩
      exact (abs_le.mp (abs_mipUnitLoss_le (hne θ'' hθ''.1 (Z i ω) (hωZ i)) hB)).1
    exact csInf_le hbdd (Set.mem_image_of_mem _ hθ')
  · intro r hr
    exact (prop_pointwise_lln hM hΘ₀ hθ hZ₀ hZ_meas hZ_mem hZ_indep hZ_ident hψ_cont hψ_bd
      hne hCons hr).2.2.2
  · exact (tendsto_localPopInf hM hΘ₀ hZ₀ hψ_cont hψ_bd hne (hZ_meas 0) (hZ_mem 0) hθ).2

end Prop6ValFuncLSC

/-! ### 3. Theorem 3 (Main Consistency) and Doubly Robust Specialization -/

section MainConsistency

variable {F T Ω : Type*} {K m : ℕ}

private lemma tendsto_measure_zero_of_ae_subset_c {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {A B : ι → Set Ω}
    (hsub : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ω ∈ A i → ω ∈ B i)
    (hB : Tendsto (fun i ↦ μ (B i)) l (𝓝 0)) :
    Tendsto (fun i ↦ μ (A i)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ ↦ bot_le) (hsub.mono fun _ h ↦ measure_mono_ae h)

/-- Pointwise convergence in probability (`TendstoInMeasure`) of `empObj A M ε_mip Z ψHat` at
any fixed parameter `θStar ∈ Θ₀` toward `popObj P A M ε_mip ψ (Z 0) θStar`. -/
theorem tendstoInMeasure_empObj_fixed [Fintype F] [Fintype T] [TopologicalSpace T]
    [DiscreteTopology T] [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} {Z₀ : Set ((F → ℝ) × T × ℝ)} (hZ₀ : MeasurableSet Z₀)
    {Z : ℕ → Ω → (F → ℝ) × T × ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Z₀)
    (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_ident : ∀ i, ProbabilityTheory.IdentDistrib (Z i) (Z 0) P P)
    {ψHat : ℕ → Ω → (F → ℝ) × T × ℝ → T → ℝ} {ψ : (F → ℝ) × T × ℝ → T → ℝ}
    (hψ_cont : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    {B_ψ : ℝ} (hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    (hCons : IsConsistentScoreSeq P Z ψHat ψ) {θStar : NetworkParams F T K m}
    (hθStar : θStar ∈ Θ₀) :
    TendstoInMeasure P (fun n ω ↦ empObj A M ε_mip Z ψHat n ω θStar) atTop
      (fun _ ↦ popObj P A M ε_mip ψ (Z 0) θStar) := by
  let hCut : (F → ℝ) × T × ℝ → ℝ :=
    Z₀.indicator fun z ↦ mipUnitLoss A M ε_mip ψ θStar z
  have hh_meas : Measurable hCut := measurableOn_mipUnitLoss hM hZ₀ hψ_cont hne hθStar
  let X : ℕ → Ω → ℝ := fun i ω ↦ hCut (Z i ω)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ hh_meas.comp (hZ_meas i)
  have hX_ae : ∀ i, ∀ᵐ ω ∂P, X i ω = mipUnitLoss A M ε_mip ψ θStar (Z i ω) := fun i ↦
    (hZ_mem i).mono fun ω hω ↦ Set.indicator_of_mem hω _
  have hX0_bd : ∀ᵐ ω ∂P, ‖X 0 ω‖ ≤ B_ψ := by
    filter_upwards [hZ_mem 0] with ω hω
    simp only [X, hCut, Set.indicator_of_mem hω, Real.norm_eq_abs]
    exact abs_mipUnitLoss_le (hne θStar hθStar _ hω) (hψ_bd _ hω)
  have hX0_int : Integrable (X 0) P :=
    Integrable.mono' (integrable_const B_ψ) (hX_meas 0).aestronglyMeasurable hX0_bd
  have hpop_eq : P[X 0] = popObj P A M ε_mip ψ (Z 0) θStar := integral_congr_ae (hX_ae 0)
  have hslln := ProbabilityTheory.strong_law_ae_real X hX0_int
    (fun i j hij ↦ (hZ_indep.indepFun hij).comp hh_meas hh_meas)
    fun i ↦ (hZ_ident i).comp hh_meas
  have h_tilde_meas : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) atTop
      (fun _ ↦ popObj P A M ε_mip ψ (Z 0) θStar) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) ?_
    · exact (Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ hX_meas i)
        _).aestronglyMeasurable
    · filter_upwards [hslln] with ω hω
      simpa [hpop_eq, div_eq_inv_mul, mul_comm] using hω
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  have h1 := (isConsistentScoreSeq_iff.mp hCons) (δ / 2) (half_pos hδ)
  have h2 := tendstoInMeasure_iff_dist.mp h_tilde_meas (δ / 2) (half_pos hδ)
  have hZ_all : ∀ᵐ ω ∂P, ∀ i, Z i ω ∈ Z₀ := ae_all_iff.mpr hZ_mem
  refine tendsto_measure_zero_of_ae_subset_c
    (B := fun n : ℕ ↦
      {ω | δ / 2 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ t : T,
        |ψHat n ω (Z i ω) t - ψ (Z i ω) t|} ∪
      {ω | δ / 2 ≤ dist ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
        (popObj P A M ε_mip ψ (Z 0) θStar)}) ?_ ?_
  · refine Eventually.of_forall fun n : ℕ ↦ ?_
    filter_upwards [hZ_all] with ω hωZ hdist
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hterm_diff : ∀ i ∈ Finset.range n,
        |mipUnitLoss A M ε_mip (ψHat n ω) θStar (Z i ω) - X i ω| ≤
          ∑ t : T, |ψHat n ω (Z i ω) t - ψ (Z i ω) t| := by
      intro i _
      have hXi : X i ω = mipUnitLoss A M ε_mip ψ θStar (Z i ω) :=
        Set.indicator_of_mem (hωZ i) _
      rw [hXi]
      refine abs_mipUnitLoss_sub_le (hne θStar hθStar (Z i ω) (hωZ i)) fun t ↦
        Finset.single_le_sum (f := fun t' ↦ |ψHat n ω (Z i ω) t' - ψ (Z i ω) t'|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
    have hdiff_emp : dist (empObj A M ε_mip Z ψHat n ω θStar)
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) < δ / 2 := by
      rw [Real.dist_eq, empObj_apply]
      have heq : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            mipUnitLoss A M ε_mip (ψHat n ω) θStar (Z i ω) -
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω =
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (mipUnitLoss A M ε_mip (ψHat n ω) θStar (Z i ω) - X i ω) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
            (mipUnitLoss A M ε_mip (ψHat n ω) θStar (Z i ω) - X i ω)|
          ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            |mipUnitLoss A M ε_mip (ψHat n ω) θStar (Z i ω) - X i ω| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            ∑ t : T, |ψHat n ω (Z i ω) t - ψ (Z i ω) t| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_diff)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ < δ / 2 := hnot.1
    have htri := dist_triangle (empObj A M ε_mip Z ψHat n ω θStar)
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
      (popObj P A M ε_mip ψ (Z 0) θStar)
    linarith [hnot.2]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using h1.add h2) (fun _ ↦ bot_le) fun n ↦
      measure_union_le _ _

/-- Generalization of **Theorem 3** to $\gamma_n$-approximate
empirical minimizers with optimality gap $\gamma_n \to 0$ in probability. -/
theorem thm_main_consistent_approx [Fintype F] [Fintype T] [TopologicalSpace T]
    [DiscreteTopology T] [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} (hΘ₀ : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    {Z₀ : Set ((F → ℝ) × T × ℝ)} (hZ₀ : MeasurableSet Z₀)
    {Z : ℕ → Ω → (F → ℝ) × T × ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Z₀)
    (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_ident : ∀ i, ProbabilityTheory.IdentDistrib (Z i) (Z 0) P P)
    {ψHat : ℕ → Ω → (F → ℝ) × T × ℝ → T → ℝ} {ψ : (F → ℝ) × T × ℝ → T → ℝ}
    (hψ_cont : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    {B_ψ : ℝ} (hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    (hCons : IsConsistentScoreSeq P Z ψHat ψ)
    {θHat : ℕ → Ω → NetworkParams F T K m} {γ : ℕ → Ω → ℝ}
    (hγ : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P {ω | δ ≤ γ n ω}) atTop (𝓝 0))
    (hθHat : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      θHat n ω ∈ Θ₀ ∧ ∀ θ ∈ Θ₀, empObj A M ε_mip Z ψHat n ω (θHat n ω) ≤
        empObj A M ε_mip Z ψHat n ω θ + γ n ω)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ε < Metric.infDist (θHat n ω)
      (Optimization.argminOn Θ₀ (popObj P A M ε_mip ψ (Z 0)))}) atTop (𝓝 0) := by
  have hpop_lsc := lowerSemicontinuousOn_popObj hM hZ₀ hψ_cont hψ_bd hne (hZ_meas 0) (hZ_mem 0)
  have hlprob := prop_val_func_lsc hM hΘ₀ hZ₀ hZ_meas hZ_mem hZ_indep hZ_ident hψ_cont hψ_bd hne
    hCons
  obtain ⟨θStar, hθStar⟩ := VariationalAnalysis.nonempty_argminOn hΘ₀ hΘ₀_ne hpop_lsc
  have hfixed := tendstoInMeasure_empObj_fixed hM hZ₀ hZ_meas hZ_mem hZ_indep hZ_ident hψ_cont
    hψ_bd hne hCons (Optimization.mem_argminOn_iff.mp hθStar).1
  have hup : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦
        P {ω | popObj P A M ε_mip ψ (Z 0) θStar + δ ≤ empObj A M ε_mip Z ψHat n ω θStar})
        atTop (𝓝 0) := by
    intro δ hδ
    refine tendsto_measure_zero_of_ae_subset_c ?_ (tendstoInMeasure_iff_dist.mp hfixed δ hδ)
    refine Eventually.of_forall fun n ↦ ae_of_all P fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω
    change δ ≤ dist (empObj A M ε_mip Z ψHat n ω θStar) (popObj P A M ε_mip ψ (Z 0) θStar)
    rw [Real.dist_eq]
    exact (le_abs_self _).trans' (by linarith)
  exact PaperLib.EpiConvergence.tendsto_measure_infDist_argminOn_gt_zero_of_approx hΘ₀ hpop_lsc
    hlprob hθStar hup hγ hθHat hε

/-- **Theorem 3**: for compact nonempty feasible parameters `Θ₀`,
Assumptions 3–4, i.i.d. observations in `Z₀`, continuous bounded scores `ψ`, and exact empirical
minimizers `θHat n ω ∈ Θ₀` of `empObj`, the distance from `θHat n` to the population optimal set
`Θ* = Optimization.argminOn Θ₀ (popObj P A M ε_mip ψ (Z 0))` converges to `0` in
`P`-probability. -/
theorem thm_main_consistent [Fintype F] [Fintype T] [TopologicalSpace T] [DiscreteTopology T]
    [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} (hΘ₀ : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    {Z₀ : Set ((F → ℝ) × T × ℝ)} (hZ₀ : MeasurableSet Z₀)
    {Z : ℕ → Ω → (F → ℝ) × T × ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Z₀)
    (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_ident : ∀ i, ProbabilityTheory.IdentDistrib (Z i) (Z 0) P P)
    {ψHat : ℕ → Ω → (F → ℝ) × T × ℝ → T → ℝ} {ψ : (F → ℝ) × T × ℝ → T → ℝ}
    (hψ_cont : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    {B_ψ : ℝ} (hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    (hCons : IsConsistentScoreSeq P Z ψHat ψ) {θHat : ℕ → Ω → NetworkParams F T K m}
    (hθHat : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      θHat n ω ∈ Θ₀ ∧ IsMinOn (empObj A M ε_mip Z ψHat n ω) Θ₀ (θHat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ε < Metric.infDist (θHat n ω)
      (Optimization.argminOn Θ₀ (popObj P A M ε_mip ψ (Z 0)))}) atTop (𝓝 0) :=
  thm_main_consistent_approx (γ := fun _ _ ↦ (0 : ℝ)) hM hΘ₀ hΘ₀_ne hZ₀ hZ_meas hZ_mem
    hZ_indep hZ_ident hψ_cont hψ_bd hne hCons
    (fun δ hδ ↦ by
      have heq : (fun _ : ℕ ↦ P {ω : Ω | δ ≤ (0 : ℝ)}) = fun _ ↦ 0 := funext fun _ ↦ by
        rw [(Set.eq_empty_of_forall_notMem fun _ h ↦ not_le.mpr hδ h :
          {ω : Ω | δ ≤ (0 : ℝ)} = ∅), measure_empty]
      change Tendsto (fun _ : ℕ ↦ P {ω : Ω | δ ≤ (0 : ℝ)}) atTop (𝓝 0)
      rw [heq]
      exact tendsto_const_nhds)
    (hθHat.mono fun _ hi ↦ hi.mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, fun θ hθ ↦ by simpa using h2 hθ⟩)
    hε

/-- Convergence in probability (`TendstoInMeasure`) of optimal empirical MIP values
`sInf (empObj A M ε_mip Z ψHat n ω '' Θ₀)` toward the population optimal value
`sInf (popObj P A M ε_mip ψ (Z 0) '' Θ₀)`. -/
theorem tendstoInMeasure_sInf_empObj [Fintype F] [Fintype T] [TopologicalSpace T]
    [DiscreteTopology T] [MeasurableSpace T] [BorelSpace T] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Finset ℝ} {M ε_mip : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} (hΘ₀ : IsCompact Θ₀) (hΘ₀_ne : Θ₀.Nonempty)
    {Z₀ : Set ((F → ℝ) × T × ℝ)} (hZ₀ : MeasurableSet Z₀)
    {Z : ℕ → Ω → (F → ℝ) × T × ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Z₀)
    (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_ident : ∀ i, ProbabilityTheory.IdentDistrib (Z i) (Z 0) P P)
    {ψHat : ℕ → Ω → (F → ℝ) × T × ℝ → T → ℝ} {ψ : (F → ℝ) × T × ℝ → T → ℝ}
    (hψ_cont : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    {B_ψ : ℝ} (hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ B_ψ)
    (hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty)
    (hCons : IsConsistentScoreSeq P Z ψHat ψ) :
    TendstoInMeasure P (fun n ω ↦ sInf (empObj A M ε_mip Z ψHat n ω '' Θ₀)) atTop
      (fun _ ↦ sInf (popObj P A M ε_mip ψ (Z 0) '' Θ₀)) := by
  have hpop_lsc := lowerSemicontinuousOn_popObj hM hZ₀ hψ_cont hψ_bd hne (hZ_meas 0) (hZ_mem 0)
  have hlprob := prop_val_func_lsc hM hΘ₀ hZ₀ hZ_meas hZ_mem hZ_indep hZ_ident hψ_cont hψ_bd hne
    hCons
  obtain ⟨θStar, hθStar⟩ := VariationalAnalysis.nonempty_argminOn hΘ₀ hΘ₀_ne hpop_lsc
  have hfixed := tendstoInMeasure_empObj_fixed hM hZ₀ hZ_meas hZ_mem hZ_indep hZ_ident hψ_cont
    hψ_bd hne hCons (Optimization.mem_argminOn_iff.mp hθStar).1
  have hZ_all : ∀ᵐ ω ∂P, ∀ i, Z i ω ∈ Z₀ := ae_all_iff.mpr hZ_mem
  have hbdd : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, BddBelow (empObj A M ε_mip Z ψHat n ω '' Θ₀) := by
    refine Eventually.of_forall fun n ↦ ?_
    filter_upwards [hZ_all] with ω hωZ
    refine ⟨(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (-∑ t : T, |ψHat n ω (Z i ω) t|), ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    rw [empObj_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hB : ∀ t : T, |ψHat n ω (Z i ω) t| ≤ ∑ t' : T, |ψHat n ω (Z i ω) t'| := fun t ↦
      Finset.single_le_sum (f := fun t' ↦ |ψHat n ω (Z i ω) t'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
    exact (abs_le.mp (abs_mipUnitLoss_le (hne θ hθ (Z i ω) (hωZ i)) hB)).1
  exact PaperLib.EpiConvergence.tendstoInMeasure_sInf_of_tendstoInMeasure hΘ₀ hlprob hθStar hfixed
    hbdd

/-- End-to-end specialization of **Theorem 3** to the doubly robust estimator (`drScore`) under
Assumptions 1–4 (`IsCondExchangeable`, `HasPositivity` with uniform bound `δe ≤ |e t x|`,
`feasibleParamBox`, `IsConsistentNuisanceSeq`) on compact feasible parameter box
`Θ₀ = feasibleParamBox A αL αU βL βU M ε_mip 𝒳₀`. -/
theorem thm_main_consistent_dr {F T Ω : Type*} {K m : ℕ}
    [Fintype F] [Fintype T] [TopologicalSpace T] [DiscreteTopology T]
    [MeasurableSpace T] [BorelSpace T] [DecidableEq T] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Finset ℝ} {αL αU βL βU M ε_mip : ℝ}
    (hM : 0 ≤ M) {𝒳₀ : Set (F → ℝ)} {Z₀ : Set ((F → ℝ) × T × ℝ)} (hZ₀ : MeasurableSet Z₀)
    (hZ₀_map : Set.MapsTo Prod.fst Z₀ 𝒳₀)
    {Z : ℕ → Ω → (F → ℝ) × T × ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Z₀)
    (hZ_indep : ProbabilityTheory.iIndepFun Z P)
    (hZ_ident : ∀ i, ProbabilityTheory.IdentDistrib (Z i) (Z 0) P P)
    {μHat : ℕ → Ω → T → (F → ℝ) → ℝ} {μ : T → (F → ℝ) → ℝ}
    {eHat : ℕ → Ω → T → (F → ℝ) → ℝ} {e : T → (F → ℝ) → ℝ}
    (hμ_cont : ∀ t : T, ContinuousOn (μ t) 𝒳₀) (he_cont : ∀ t : T, ContinuousOn (e t) 𝒳₀)
    {δe BY Bμ : ℝ} (hδe : 0 < δe) (he_bd : ∀ t, ∀ x ∈ 𝒳₀, δe ≤ |e t x|)
    (hY_bd : ∀ z ∈ Z₀, |z.2.2| ≤ BY) (hμ_bd : ∀ t, ∀ x ∈ 𝒳₀, |μ t x| ≤ Bμ)
    (hNuis : IsConsistentNuisanceSeq P 𝒳₀ μHat μ eHat e)
    (hΘ₀_ne : (feasibleParamBox (F := F) (T := T) (K := K) (m := m) A αL αU βL βU M ε_mip
      𝒳₀).Nonempty)
    {θHat : ℕ → Ω → NetworkParams F T K m}
    (hθHat : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      θHat n ω ∈ feasibleParamBox A αL αU βL βU M ε_mip 𝒳₀ ∧
      IsMinOn (empObj A M ε_mip Z (fun n ω ↦ drScore (μHat n ω) (eHat n ω)) n ω)
        (feasibleParamBox A αL αU βL βU M ε_mip 𝒳₀) (θHat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ε < Metric.infDist (θHat n ω)
      (Optimization.argminOn (feasibleParamBox A αL αU βL βU M ε_mip 𝒳₀)
        (popObj P A M ε_mip (drScore μ e) (Z 0)))}) atTop (𝓝 0) := by
  let Θ₀ := feasibleParamBox (F := F) (T := T) (K := K) (m := m) A αL αU βL βU M ε_mip 𝒳₀
  have hΘ₀ : IsCompact Θ₀ := isCompact_feasibleParamBox A αL αU βL βU hM 𝒳₀
  have hBY0 : 0 ≤ max BY 0 := le_max_right _ _
  have hBμ0 : 0 ≤ max Bμ 0 := le_max_right _ _
  let B_ψ : ℝ := max Bμ 0 + (max BY 0 + max Bμ 0) / δe
  have hψ_bd : ∀ z ∈ Z₀, ∀ t, |drScore μ e z t| ≤ B_ψ := by
    intro z hz t
    rw [drScore_apply]
    have hμz : |μ t z.1| ≤ max Bμ 0 := (hμ_bd t z.1 (hZ₀_map hz)).trans (le_max_left _ _)
    have hYz : |z.2.2| ≤ max BY 0 := (hY_bd z hz).trans (le_max_left _ _)
    have hez : δe ≤ |e t z.1| := he_bd t z.1 (hZ₀_map hz)
    have hind : |(if z.2.1 = t then (1 : ℝ) else 0)| ≤ 1 := by
      by_cases h : z.2.1 = t <;> simp [h]
    calc |μ t z.1 + (if z.2.1 = t then (1 : ℝ) else 0) / e t z.1 * (z.2.2 - μ t z.1)|
        ≤ |μ t z.1| + |(if z.2.1 = t then (1 : ℝ) else 0) / e t z.1 * (z.2.2 - μ t z.1)| :=
          abs_add_le _ _
      _ ≤ max Bμ 0 + (1 / δe) * (max BY 0 + max Bμ 0) := by
          gcongr
          rw [abs_mul, abs_div]
          refine mul_le_mul (div_le_div₀ zero_le_one hind hδe hez) ?_ (abs_nonneg _)
            (by positivity)
          exact (abs_sub _ _).trans (add_le_add hYz hμz)
      _ = B_ψ := by simp only [B_ψ]; ring
  have hψ_cont : ∀ t : T, ContinuousOn (fun z ↦ drScore μ e z t) Z₀ := fun t ↦
    continuousOn_drScore t hZ₀_map (hμ_cont t) (he_cont t)
      fun x hx ↦ abs_pos.mp (hδe.trans_le (he_bd t x hx))
  have hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε_mip θ' z.1).Nonempty :=
    fun _ hθ' z hz ↦ (mem_feasibleParamBox_iff.mp hθ').2 z.1 (hZ₀_map hz)
  have hCons : IsConsistentScoreSeq P Z
      (fun n ω ↦ drScore (μHat n ω) (eHat n ω)) (drScore μ e) :=
    (isConsistentScoreSeq_drScore hNuis hZ₀_map hZ_mem hδe he_bd hY_bd hμ_bd).2
  exact thm_main_consistent hM hΘ₀ hΘ₀_ne hZ₀ hZ_meas hZ_mem hZ_indep hZ_ident
    hψ_cont hψ_bd hne hCons hθHat hε

/-- Sign-convention counterexample (`lines 404, 414` vs `lines 380, 798`): minimizing positive
counterfactual scores `+∑ h_{t,L} ψ_t` selects the minimum-reward arm (`false`, value `0`), whereas
minimizing the negated loss `popObj` (`-∑ h_{t,L} ψ_t`) selects the maximum-reward arm
(`true`, value `2`). -/
theorem exists_pos_sign_minimizes_worse_outcome :
    let A : Finset ℝ := {0}
    let M : ℝ := 2
    let x : Fin 1 → ℝ := fun _ ↦ 0
    let z : (Fin 1 → ℝ) × Bool × ℝ := (x, true, 2)
    let ψ : (Fin 1 → ℝ) × Bool × ℝ → Bool → ℝ := fun _ t ↦ if t then 2 else 0
    let θGood : NetworkParams (Fin 1) Bool 1 0 :=
      mkNetworkParams (fun _ _ ↦ 0) (fun _ ↦ 1) Fin.elim0 Fin.elim0
        (fun _ _ ↦ 0) (fun t ↦ if t then 1 else -1)
    let θBad : NetworkParams (Fin 1) Bool 1 0 :=
      mkNetworkParams (fun _ _ ↦ 0) (fun _ ↦ 1) Fin.elim0 Fin.elim0
        (fun _ _ ↦ 0) (fun t ↦ if t then -1 else 1)
    let Θ₀ : Set (NetworkParams (Fin 1) Bool 1 0) := {θGood, θBad}
    popObj (Measure.dirac z) A M 0 ψ id θGood = -2 ∧
    popObj (Measure.dirac z) A M 0 ψ id θBad = 0 ∧
    (IsMinOn (popObj (Measure.dirac z) A M 0 ψ id) Θ₀ θGood) ∧
    (IsMinOn (fun θ ↦ -popObj (Measure.dirac z) A M 0 ψ id θ) Θ₀ θBad) ∧
    0 < 2 := by
  intro A M x z ψ θGood θBad Θ₀
  have hEval : ∀ (θ : NetworkParams (Fin 1) Bool 1 0)
      (hw0 : ∀ k d, inputWeights θ k d = 0) (hb0 : ∀ k, inputBias θ k = 1)
      (hwOut : ∀ t k', outputWeights θ t k' = 0)
      (hbOutT : outputBias θ true = 1 ∨ outputBias θ true = -1)
      (hbOutF : outputBias θ false = -outputBias θ true),
      mipUnitLoss A M 0 ψ θ z = forwardUnitLoss θ ψ z := by
    intro θ hw0 hb0 hwOut hbOutT hbOutF
    refine mipUnitLoss_eq_forwardUnitLoss_of_ne_zero le_rfl
      (hwA := (hasFiniteInputAlphabet_iff A θ).mpr fun k d ↦ by simp [A, hw0 k d])
      (hBound := fun _ a ha ↦ by simp only [A, Finset.mem_singleton] at ha; subst ha; norm_num [M])
      (hwH := fun ℓ ↦ ℓ.elim0) (hwOut := fun t k' ↦ by simp [hwOut t k', M])
      (hb0 := fun k ↦ by simp [inputPreactivation_def, hw0 k 0, hb0 k, M])
      (hbH := fun ℓ ↦ ℓ.elim0)
      (hbOut := fun t ↦ by
        cases t <;> rcases hbOutT with h1 | h1 <;>
          simp [outputPreactivation_def, hwOut, hbOutF, h1, M])
      (hz0 := fun k ↦ by simp [inputPreactivation_def, hw0 k 0, hb0 k])
      (hzH := fun ℓ ↦ ℓ.elim0)
      (hzOut := fun t ↦ by
        cases t <;> rcases hbOutT with h1 | h1 <;>
          simp [outputPreactivation_def, hwOut, hbOutF, h1])
      (hsosOut := by
        rw [Optimization.isSos1_iff]
        refine ⟨fun _ ↦ isBinary_outputStepEval _ _ _, ?_⟩
        rw [Fintype.sum_bool]
        rcases hbOutT with h1 | h1 <;>
          simp [outputStepEval_apply, outputPreactivation_def, hwOut, hbOutF, h1])
      (hSep := Or.inl rfl)
  have hGood : mipUnitLoss A M 0 ψ θGood z = -2 := by
    refine (hEval θGood (fun _ _ ↦ by simp [θGood]) (fun _ ↦ by simp [θGood])
      (fun _ _ ↦ by simp [θGood]) (Or.inl (by simp [θGood])) (by norm_num [θGood])).trans ?_
    simp [forwardUnitLoss_def, θGood, outputPreactivation_def, ψ]
  have hBad : mipUnitLoss A M 0 ψ θBad z = 0 := by
    refine (hEval θBad (fun _ _ ↦ by simp [θBad]) (fun _ ↦ by simp [θBad])
      (fun _ _ ↦ by simp [θBad]) (Or.inr (by simp [θBad])) (by norm_num [θBad])).trans ?_
    simp [forwardUnitLoss_def, θBad, outputPreactivation_def, ψ]
  have hpopGood : popObj (Measure.dirac z) A M 0 ψ id θGood = -2 := by
    rw [popObj_def, integral_dirac]; dsimp only [id]; exact hGood
  have hpopBad : popObj (Measure.dirac z) A M 0 ψ id θBad = 0 := by
    rw [popObj_def, integral_dirac]; dsimp only [id]; exact hBad
  refine ⟨hpopGood, hpopBad, ?_, ?_, by norm_num⟩
  · intro θ hθ
    rcases hθ with rfl | rfl
    · exact le_rfl
    · change popObj (Measure.dirac z) A M 0 ψ id θGood ≤ popObj (Measure.dirac z) A M 0 ψ id θBad
      rw [hpopGood, hpopBad]; norm_num
  · intro θ hθ
    rcases hθ with rfl | rfl
    · change -popObj (Measure.dirac z) A M 0 ψ id θBad ≤ -popObj (Measure.dirac z) A M 0 ψ id θGood
      rw [hpopGood, hpopBad]; norm_num
    · exact le_rfl

/-- Concrete intended-domain non-vacuity instantiation of **Theorem 3 (`thm_main_consistent_dr`)**:
on continuous covariates $X \sim \mathrm{Unif}([0, 1])$, randomized binary treatments
$T \sim \mathrm{Bern}(1/2)$, continuous outcomes $Y_i(t) = (2t - 1) X_i$, an infinite i.i.d. product
probability space `Measure.infinitePi`, non-exact consistent nuisance estimators
$\hat{\mu}_n = \mu + 1/(n+1)$ and $\hat{e}_n = e$, compact nonempty feasible parameter box
`Θ₀ = feasibleParamBox A (-1) 1 (-1) 1 M 0 𝒳₀`, and empirical minimizers `θHat`, all hypotheses of
`thm_main_consistent_dr` hold simultaneously and `P {ω | ε < infDist (θHat n ω) Θ*} → 0`. -/
theorem consistency_nonvacuous_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A : Finset ℝ) (M : ℝ) (𝒳₀ : Set (Fin 1 → ℝ)) (Z₀ : Set ((Fin 1 → ℝ) × Bool × ℝ))
      (Z : ℕ → Ω → (Fin 1 → ℝ) × Bool × ℝ)
      (μHat : ℕ → Ω → Bool → (Fin 1 → ℝ) → ℝ) (μ : Bool → (Fin 1 → ℝ) → ℝ)
      (eHat : ℕ → Ω → Bool → (Fin 1 → ℝ) → ℝ) (e : Bool → (Fin 1 → ℝ) → ℝ)
      (θHat : ℕ → Ω → NetworkParams (Fin 1) Bool 1 0),
      let Θ₀ := feasibleParamBox (F := Fin 1) (T := Bool) (K := 1) (m := 0) A (-1) 1 (-1) 1 M 0 𝒳₀
      0 ≤ M ∧ MeasurableSet Z₀ ∧ Set.MapsTo Prod.fst Z₀ 𝒳₀ ∧
      (∀ i, Measurable (Z i)) ∧ (∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Z₀) ∧
      ProbabilityTheory.iIndepFun Z P ∧
      (∀ i, ProbabilityTheory.IdentDistrib (Z i) (Z 0) P P) ∧
      (∀ t, ContinuousOn (μ t) 𝒳₀) ∧ (∀ t, ContinuousOn (e t) 𝒳₀) ∧
      (∀ t, ∀ x ∈ 𝒳₀, (1 / 2 : ℝ) ≤ |e t x|) ∧
      (∀ z ∈ Z₀, |z.2.2| ≤ 1) ∧ (∀ t, ∀ x ∈ 𝒳₀, |μ t x| ≤ 1) ∧
      IsConsistentNuisanceSeq P 𝒳₀ μHat μ eHat e ∧
      Θ₀.Nonempty ∧
      (∀ n ω, θHat n ω ∈ Θ₀) ∧
      (∀ n, ∀ᵐ ω ∂P,
        IsMinOn (empObj A M 0 Z (fun n ω ↦ drScore (μHat n ω) (eHat n ω)) n ω) Θ₀ (θHat n ω)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦ P {ω | ε < Metric.infDist (θHat n ω)
          (Optimization.argminOn Θ₀ (popObj P A M 0 (drScore μ e) (Z 0)))}) atTop (𝓝 0)) := by
  classical
  let μX : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμX : IsProbabilityMeasure μX := ⟨by simp [μX]⟩
  let μT : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hμT : IsProbabilityMeasure μT := ⟨by simp [μT, ENNReal.inv_two_add_inv_two]⟩
  let ν₀ : Measure (ℝ × Bool) := μX.prod μT
  let Ω := ℕ → ℝ × Bool
  let P : Measure Ω := Measure.infinitePi fun _ ↦ ν₀
  have hP : IsProbabilityMeasure P := inferInstance
  let A : Finset ℝ := {-1, 0, 1}
  let M : ℝ := 10
  let 𝒳₀ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc 0 1}
  let Z₀ : Set ((Fin 1 → ℝ) × Bool × ℝ) := 𝒳₀ ×ˢ (Set.univ : Set Bool) ×ˢ Set.Icc (-1 : ℝ) 1
  let mapZ : ℝ × Bool → (Fin 1 → ℝ) × Bool × ℝ := fun p ↦
    (fun _ ↦ p.1, p.2, if p.2 then p.1 else -p.1)
  let Z : ℕ → Ω → (Fin 1 → ℝ) × Bool × ℝ := fun i ω ↦ mapZ (ω i)
  let μ : Bool → (Fin 1 → ℝ) → ℝ := fun t x ↦ if t then x 0 else -x 0
  let e : Bool → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1 / 2
  let μHat : ℕ → Ω → Bool → (Fin 1 → ℝ) → ℝ := fun n _ t x ↦ μ t x + 1 / ((n : ℝ) + 1)
  let eHat : ℕ → Ω → Bool → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ e
  let Θ₀ := feasibleParamBox (F := Fin 1) (T := Bool) (K := 1) (m := 0) A (-1) 1 (-1) 1 M 0 𝒳₀
  have hmapZ_meas : Measurable mapZ := by
    refine (Measurable.of_eval fun _ ↦ measurable_fst).prodMk (measurable_snd.prodMk ?_)
    exact Measurable.ite ((measurableSet_singleton true).preimage measurable_snd) measurable_fst
      measurable_fst.neg
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ hmapZ_meas.comp (measurable_pi_apply i)
  have h𝒳₀_meas : MeasurableSet 𝒳₀ := measurableSet_Icc.preimage (measurable_pi_apply 0)
  have hZ₀_meas : MeasurableSet Z₀ := h𝒳₀_meas.prod (MeasurableSet.univ.prod measurableSet_Icc)
  have hZ₀_map : Set.MapsTo Prod.fst Z₀ 𝒳₀ := fun _ hz ↦ hz.1
  have hZ_mem : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Z₀ := by
    intro i
    have hν₀_ae : ∀ᵐ p : ℝ × Bool ∂ν₀, p.1 ∈ Set.Icc (0 : ℝ) 1 := by
      have hpre : {p : ℝ × Bool | p.1 ∉ Set.Icc (0 : ℝ) 1} =
          (Set.Icc (0 : ℝ) 1)ᶜ ×ˢ (Set.univ : Set Bool) := by ext p; simp
      rw [ae_iff, hpre]
      dsimp only [ν₀]
      rw [Measure.prod_prod, show μX (Set.Icc (0 : ℝ) 1)ᶜ = 0 by
        simp [μX, measure_compl measurableSet_Icc], zero_mul]
    have hP_eval : Measure.map (fun ω : Ω ↦ ω i) P = ν₀ :=
      Measure.infinitePi_map_eval (fun _ ↦ ν₀) i
    have hi_ae : ∀ᵐ ω ∂P, (ω i).1 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      have hmeas_set : MeasurableSet {p : ℝ × Bool | p.1 ∉ Set.Icc (0 : ℝ) 1} :=
        (measurableSet_Icc.preimage measurable_fst).compl
      have hpre_eq : {ω : Ω | (ω i).1 ∉ Set.Icc (0 : ℝ) 1} =
          (fun ω : Ω ↦ ω i) ⁻¹' {p : ℝ × Bool | p.1 ∉ Set.Icc (0 : ℝ) 1} := rfl
      rw [hpre_eq, ← Measure.map_apply (measurable_pi_apply i) hmeas_set, hP_eval]
      exact ae_iff.mp hν₀_ae
    filter_upwards [hi_ae] with ω hω
    refine ⟨hω, Set.mem_univ _, ?_⟩
    dsimp only [Z, mapZ]
    cases (ω i).2
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
      exact ⟨by linarith [hω.1, hω.2], by linarith [hω.1, hω.2]⟩
    · simp only [↓reduceIte, Set.mem_Icc]
      exact ⟨by linarith [hω.1, hω.2], by linarith [hω.1, hω.2]⟩
  have hZ_indep : ProbabilityTheory.iIndepFun Z P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ ν₀)).comp (fun _ ↦ mapZ)
      fun _ ↦ hmapZ_meas
  have hZ_ident : ∀ i, ProbabilityTheory.IdentDistrib (Z i) (Z 0) P P := fun i ↦
    (Measure.identDistrib_eval_infinitePi ν₀ i 0).comp hmapZ_meas
  have hμ_cont : ∀ t, ContinuousOn (μ t) 𝒳₀ := fun t ↦ by
    cases t
    · exact ((continuous_apply 0).neg).continuousOn
    · exact (continuous_apply 0).continuousOn
  have he_cont : ∀ t, ContinuousOn (e t) 𝒳₀ := fun _ ↦ continuousOn_const
  have he_bd : ∀ t, ∀ x ∈ 𝒳₀, (1 / 2 : ℝ) ≤ |e t x| := fun _ _ _ ↦ by norm_num [e]
  have hY_bd : ∀ z ∈ Z₀, |z.2.2| ≤ 1 := fun z hz ↦ abs_le.mpr hz.2.2
  have hμ_bd : ∀ t, ∀ x ∈ 𝒳₀, |μ t x| ≤ 1 := fun t x hx ↦ by
    cases t
    · simp only [μ, Bool.false_eq_true, ↓reduceIte, abs_neg]
      exact abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    · simp only [μ, ↓reduceIte]
      exact abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  have hNuis : IsConsistentNuisanceSeq P 𝒳₀ μHat μ eHat e := by
    rw [isConsistentNuisanceSeq_iff]
    refine ⟨fun t δ hδ ↦ ?_, fun t δ hδ ↦ ?_⟩
    · have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hlt : 1 / ((n : ℝ) + 1) < δ := by
        have h := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
        exact h
      have hempty : {ω : Ω | ∃ x ∈ 𝒳₀, δ ≤ |μHat n ω t x - μ t x|} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω ⟨x, _, hx⟩ ↦ ?_
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simp only [μHat, add_sub_cancel_left, abs_of_pos hpos] at hx
        linarith
      rw [hempty, measure_empty]
    · have hempty : ∀ n, {ω : Ω | ∃ x ∈ 𝒳₀, δ ≤ |eHat n ω t x - e t x|} = ∅ := fun n ↦
        Set.eq_empty_of_forall_notMem fun ω ⟨x, _, hx⟩ ↦ by simp [eHat] at hx; linarith
      simp [hempty]
  let θWit : NetworkParams (Fin 1) Bool 1 0 :=
    mkNetworkParams (fun _ _ ↦ 1) (fun _ ↦ -(1 / 2)) Fin.elim0 Fin.elim0
      (fun t _ ↦ if t then 1 else -1) (fun t ↦ if t then -(1 / 2) else 1 / 2)
  have hθWit : θWit ∈ Θ₀ := by
    refine mem_feasibleParamBox_iff.mpr ⟨?_, fun x hx ↦ ?_⟩
    · rw [mem_paramBox_iff]
      refine ⟨fun _ _ ↦ by simp [A, θWit], fun _ ↦ by norm_num [θWit], fun ℓ ↦ ℓ.elim0,
        fun ℓ ↦ ℓ.elim0, fun t _ ↦ by cases t <;> norm_num [θWit],
        fun t ↦ by cases t <;> norm_num [θWit]⟩
    · have hBound : ∀ d : Fin 1, ∀ a ∈ A, |a * x d| ≤ M := by
        intro d a ha
        have hd := Fin.eq_zero d; subst hd
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · rw [neg_one_mul, abs_neg]; dsimp only [M]
          exact abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
        · rcases Finset.mem_insert.mp ha1 with rfl | ha2
          · norm_num [M]
          · simp only [Finset.mem_singleton] at ha2; subst ha2
            rw [one_mul]; dsimp only [M]
            exact abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      have hb0 : ∀ k, |inputPreactivation θWit x k| ≤ M := fun k ↦ by
        rw [inputPreactivation_def, Fin.sum_univ_one]
        simp only [θWit, inputWeights_mkNetworkParams, inputBias_mkNetworkParams, one_mul]
        exact abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      have hbOut : ∀ t, |outputPreactivation θWit x t| ≤ M := fun t ↦ by
        have hbin := isBinary_hiddenEval θWit x ⟨0, Nat.lt_succ_self 0⟩ 0
        rw [outputPreactivation_def, Fin.sum_univ_one]
        cases t <;> rcases hbin with hbin | hbin <;>
          simp only [θWit, outputWeights_mkNetworkParams, outputBias_mkNetworkParams, hbin] <;>
          norm_num [M]
      have hbin := isBinary_hiddenEval θWit x ⟨0, Nat.lt_succ_self 0⟩ 0
      rcases hbin with h0 | h1
      · refine exists_isUnitFeasible_zero_eps
          ((hasFiniteInputAlphabet_iff A θWit).mpr fun _ _ ↦ by simp [A, θWit])
          hBound (fun ℓ ↦ ℓ.elim0) (fun t _ ↦ by cases t <;> norm_num [θWit, M])
          hb0 (fun ℓ ↦ ℓ.elim0) hbOut false ?_ ?_
        · rw [outputPreactivation_def, Fin.sum_univ_one, h0]; norm_num [θWit]
        · intro t ht; cases t; · exact (ht rfl).elim
          rw [outputPreactivation_def, Fin.sum_univ_one, h0]; norm_num [θWit]
      · refine exists_isUnitFeasible_zero_eps
          ((hasFiniteInputAlphabet_iff A θWit).mpr fun _ _ ↦ by simp [A, θWit])
          hBound (fun ℓ ↦ ℓ.elim0) (fun t _ ↦ by cases t <;> norm_num [θWit, M])
          hb0 (fun ℓ ↦ ℓ.elim0) hbOut true ?_ ?_
        · rw [outputPreactivation_def, Fin.sum_univ_one, h1]; norm_num [θWit]
        · intro t ht; cases t; swap; · exact (ht rfl).elim
          rw [outputPreactivation_def, Fin.sum_univ_one, h1]; norm_num [θWit]
  have hΘ₀_comp : IsCompact Θ₀ := isCompact_feasibleParamBox A (-1) 1 (-1) 1 (by norm_num [M]) 𝒳₀
  have hΘ₀_ne : Θ₀.Nonempty := ⟨θWit, hθWit⟩
  have hne : ∀ θ' ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M 0 θ' z.1).Nonempty :=
    fun _ hθ' z hz ↦ (mem_feasibleParamBox_iff.mp hθ').2 z.1 (hZ₀_map hz)
  have hex_min_good : ∀ (n : ℕ) (ω : Ω), (∀ i ∈ Finset.range n, Z i ω ∈ Z₀) →
      ∃ θ' ∈ Θ₀,
        IsMinOn (empObj A M 0 Z (fun n ω ↦ drScore (μHat n ω) (eHat n ω)) n ω) Θ₀ θ' := by
    intro n ω hAll
    exact (lowerSemicontinuousOn_empObj (by norm_num [M]) hne hAll).exists_isMinOn
      hΘ₀_ne hΘ₀_comp
  let θHat : ℕ → Ω → NetworkParams (Fin 1) Bool 1 0 := fun n ω ↦
    if hAll : ∀ i ∈ Finset.range n, Z i ω ∈ Z₀ then
      (hex_min_good n ω hAll).choose
    else θWit
  have hθHat_mem : ∀ n ω, θHat n ω ∈ Θ₀ := fun n ω ↦ by
    by_cases hAll : ∀ i ∈ Finset.range n, Z i ω ∈ Z₀
    · simp only [θHat, dite_eq_left hAll]; exact (hex_min_good n ω hAll).choose_spec.1
    · simp only [θHat, dite_eq_right hAll]; exact hθWit
  have hZ_all : ∀ᵐ ω ∂P, ∀ i, Z i ω ∈ Z₀ := ae_all_iff.mpr hZ_mem
  have hθHat_min : ∀ n, ∀ᵐ ω ∂P,
      IsMinOn (empObj A M 0 Z (fun n ω ↦ drScore (μHat n ω) (eHat n ω)) n ω) Θ₀ (θHat n ω) := by
    intro n
    filter_upwards [hZ_all] with ω hω
    have hAll : ∀ i ∈ Finset.range n, Z i ω ∈ Z₀ := fun i _ ↦ hω i
    simp only [θHat, dite_eq_left hAll]
    exact (hex_min_good n ω hAll).choose_spec.2
  have hθHat_ev : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, θHat n ω ∈ Θ₀ ∧
      IsMinOn (empObj A M 0 Z (fun n ω ↦ drScore (μHat n ω) (eHat n ω)) n ω) Θ₀ (θHat n ω) :=
    Eventually.of_forall fun n ↦ (hθHat_min n).mono fun ω hmin ↦ ⟨hθHat_mem n ω, hmin⟩
  refine ⟨Ω, inferInstance, P, hP, A, M, 𝒳₀, Z₀, Z, μHat, μ, eHat, e, θHat,
    by norm_num [M], hZ₀_meas, hZ₀_map, hZ_meas, hZ_mem, hZ_indep, hZ_ident,
    hμ_cont, he_cont, he_bd, hY_bd, hμ_bd, hNuis, hΘ₀_ne, hθHat_mem, hθHat_min,
    fun ε hε ↦ thm_main_consistent_dr (by norm_num [M]) hZ₀_meas hZ₀_map hZ_meas hZ_mem
      hZ_indep hZ_ident hμ_cont he_cont (by norm_num) he_bd hY_bd hμ_bd hNuis hΘ₀_ne
      hθHat_ev hε⟩

end MainConsistency

end Papers.arxiv_2402_18851

end
