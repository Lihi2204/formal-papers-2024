module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxiao Wang, Chao Zhou, "Dynamic Coalition
   Portfolio Selection with Recursive Utility", arXiv:2402.04895 (v1),
   https://arxiv.org/abs/2402.04895. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2402_04895.EquilibriumODE

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Equilibrium Pareto Strategy and Spike Sensitivity (`Section 4`)

This module formalizes Section 4.1–4.2 (`Definition 4.1`, eq. (4.9),
eq. (4.10)) and Appendix B of Hanxiao Wang and Chao Zhou, *Dynamic Coalition Portfolio Selection
with Recursive Utility* (`arXiv:2402.04895v1`):

1. **Spike perturbations and coalition value functional (eq. (4.2),
   eq. (4.3))**:
   `spikeControl`, `spikeStrategy`, admissibility preservation `IsAdmissibleStrategy.spike`, and
   the Markovian coalition value functional `coalitionUtilityAt` (eq. (2.9)).
2. **Equilibrium strategies (eq. (4.9), eq. (4.10)) and value-ODE bridge**:
   `equilibriumPi`, `equilibriumC`, `IsEquilibriumStrategy`, admissibility
   `equilibriumStrategy_isAdmissible`, and `IsEquilibriumOdeSol.isValueOdeSol` showing that any
   positive solution $\theta$ of the equilibrium ODE eq. (4.11) solves the single-strategy
   backward value ODE eq. (2.6) under $(\bar\pi, \bar c)$.
3. **Spike-perturbation ODE sensitivity (`Appendix B`, eqs. `(B.4)`–`(B.6)`)**:
   uniqueness on $[t+\varepsilon, T]$ (`spike_valueOde_eq_on_right`), uniform positive barriers on
   $[t, t+\varepsilon]$ (`spike_valueOde_apriori_bounds`), linear difference quotient bound
   (`spike_valueOde_linear_bound`), and quadratic integral expansion
   (`spike_valueOde_quadratic_expansion`).
4. **Equilibrium Pareto Investment-Consumption Strategy (EPICS, `Definition 4.1`,
   Definition 4.1)**:
   `IsEPICSAt`, `IsEPICS`, and the wealth-invariance equivalence `isEPICS_iff_forall_pos`.

## Main declarations

* `Papers.«arxiv-2402.04895».spikeControl`, `Papers.«arxiv-2402.04895».spikeStrategy`,
  `Papers.«arxiv-2402.04895».coalitionUtilityAt`.
* `Papers.«arxiv-2402.04895».equilibriumPi`, `Papers.«arxiv-2402.04895».equilibriumC`,
  `Papers.«arxiv-2402.04895».IsEquilibriumStrategy`,
  `Papers.«arxiv-2402.04895».equilibriumStrategy_isAdmissible`,
  `Papers.«arxiv-2402.04895».valueOdeRhs_eq_equilibriumOdeRhs_at`,
  `Papers.«arxiv-2402.04895».IsEquilibriumOdeSol.isValueOdeSol`.
* `Papers.«arxiv-2402.04895».IsEPICSAt`, `Papers.«arxiv-2402.04895».IsEPICS`,
  `Papers.«arxiv-2402.04895».isEPICS_iff_forall_pos`.

## Source correspondence

* `ES-SP-arxiv.tex` (`arXiv:2402.04895v1`, Section 4.1–4.2 and
  Appendix B):
  * `Definition 4.1` (Definition 4.1), eq. (4.1)–eq. (4.3):
    `spikeStrategy`, `IsEPICSAt`, `IsEPICS`.
  * eq. (4.9), eq. (4.10): `equilibriumPi`, `equilibriumC`, `IsEquilibriumStrategy`.
  * Appendix B (`(B.4)`–`(B.6)`): `IsEquilibriumOdeSol.isValueOdeSol`,
    `spike_valueOde_quadratic_expansion`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_04895

/-! ### 1. Spike Perturbations and Coalition Value Functional -/

/-- Spike perturbation of a single control path `φBar` by `φ` on `[t, t + ε)`
(eq. (4.2), eq. (4.3)): takes value `φ(s)` on `[t, t + ε)`
and `φBar(s)` otherwise. -/
@[expose, nolint defsWithUnderscore] def spikeControl (φBar φ : ℝ≥0 → ℝ) (t ε : ℝ) (s : ℝ≥0) : ℝ :=
  if t ≤ (s : ℝ) ∧ (s : ℝ) < t + ε then φ s else φBar s

/-- Componentwise spike perturbation `(π̄^ε, c̄^ε)` of `(π̄, c̄)` by `(π, c)` on `[t, t + ε)`. -/
@[expose, nolint defsWithUnderscore] def spikeStrategy {N : ℕ} (uBar u : Fin N → ℝ≥0 → ℝ)
    (t ε : ℝ) (i : Fin N) (s : ℝ≥0) : ℝ :=
  spikeControl (uBar i) (u i) t ε s

/-- Spike perturbation preserves single-control admissibility in `L₊^∞(0, T)`. -/
theorem IsAdmissibleControl.spike {T : ℝ≥0} {φBar φ : ℝ≥0 → ℝ}
    (hBar : IsAdmissibleControl T φBar) (hφ : IsAdmissibleControl T φ) (t ε : ℝ) :
    IsAdmissibleControl T (spikeControl φBar φ t ε) := by
  have hmeas_set : MeasurableSet {s : ℝ≥0 | t ≤ (s : ℝ) ∧ (s : ℝ) < t + ε} :=
    ((measurableSet_Ici (a := t) : MeasurableSet (Set.Ici t)).preimage
      continuous_subtype_val.measurable).inter
      ((measurableSet_Iio (a := t + ε) : MeasurableSet (Set.Iio (t + ε))).preimage
        continuous_subtype_val.measurable)
  refine ⟨Measurable.ite hmeas_set hφ.1 hBar.1, fun s hs ↦ ?_, ?_⟩
  · dsimp only [spikeControl]
    split_ifs
    · exact hφ.2.1 s hs
    · exact hBar.2.1 s hs
  · obtain ⟨B₁, hB₁0, hB₁⟩ := hBar.2.2
    obtain ⟨B₂, hB₂0, hB₂⟩ := hφ.2.2
    refine ⟨max B₁ B₂, le_max_of_le_left hB₁0, ?_⟩
    filter_upwards [hB₁, hB₂] with s hs₁ hs₂
    dsimp only [spikeControl]
    split_ifs
    · exact hs₂.trans (le_max_right B₁ B₂)
    · exact hs₁.trans (le_max_left B₁ B₂)

/-- Spike perturbation preserves `N`-agent strategy admissibility `(L₊^∞(0, T))^{2N}`. -/
theorem IsAdmissibleStrategy.spike {N : ℕ} {T : ℝ≥0} {πBar cBar π c : Fin N → ℝ≥0 → ℝ}
    (hBar : IsAdmissibleStrategy N T πBar cBar) (h : IsAdmissibleStrategy N T π c) (t ε : ℝ) :
    IsAdmissibleStrategy N T (spikeStrategy πBar π t ε) (spikeStrategy cBar c t ε) :=
  ⟨fun i ↦ (hBar.1 i).spike (h.1 i) t ε, fun i ↦ (hBar.2 i).spike (h.2 i) t ε⟩

/-- Equal-weight Markovian coalition utility functional `J^λ(t, x; π, c)` at time `t ≤ T` and
positive wealth `x` (eq. (2.9), eq. (2.2)), evaluated via the unique positive
solutions `θ_i` of the backward value ODE eq. (2.6) (`Proposition 2.1`). -/
@[expose, nolint defsWithUnderscore] def coalitionUtilityAt {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) (t : ℝ≥0) (x : ℝ) (π c : Fin N → ℝ≥0 → ℝ) : ℝ :=
  equalWeightObj N
    (fun (π', c') i ↦
      recursiveUtilityObj pref t x
        (Classical.epsilon fun θ : ℝ → ℝ ↦ IsValueOdeSol mkt pref π' c' i 0 θ))
    (π, c)

/-- Characterization of `coalitionUtilityAt` in terms of any family of positive value-ODE
solutions `θ_i` on `[0, T]`. -/
theorem coalitionUtilityAt_eq_of_isValueOdeSol {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) {θ : Fin N → ℝ → ℝ}
    (hθ : ∀ i : Fin N, IsValueOdeSol mkt pref π c i 0 (θ i))
    {t : ℝ≥0} (ht : t ≤ mkt.T) (x : ℝ) :
    coalitionUtilityAt mkt pref t x π c =
      (1 / (N : ℝ)) * ∑ i : Fin N, recursiveUtilityObj pref t x (θ i) := by
  unfold coalitionUtilityAt
  rw [equalWeightObj_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨_, _, _, _, hex⟩ := exists_unique_isValueOdeSol mkt pref hadm i
  obtain ⟨θ₀, hθ₀, _, huniq⟩ := hex bot_le
  have heps : IsValueOdeSol mkt pref π c i 0
      (Classical.epsilon fun θ' : ℝ → ℝ ↦ IsValueOdeSol mkt pref π c i 0 θ') :=
    Classical.epsilon_spec ⟨θ₀, hθ₀⟩
  have h1 := huniq _ heps ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
  have h2 := huniq (θ i) (hθ i) ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
  dsimp only
  rw [recursiveUtilityObj_def, recursiveUtilityObj_def, h1, h2]

/-! ### 2. Equilibrium Strategies (eq. (4.9), eq. (4.10)) and Value-ODE Bridge -/

/-- Canonical equal-split equilibrium investment strategy (eq. (4.9)):
`π̄_i(s) = (μ - ν) / (N γ σ^2)`, summing to `(μ - ν) / (γ σ^2)`. -/
@[expose, nolint defsWithUnderscore] def equilibriumPi (N : ℕ) (mkt : MarketParams)
    (pref : CoalitionParams N) (_ : Fin N) (_ : ℝ≥0) : ℝ :=
  (mkt.mu - mkt.nu) / ((N : ℝ) * pref.gamma * mkt.sigma ^ 2)

/-- Equilibrium consumption strategy (eq. (4.10)) generated by a trajectory `θ : ℝ → Fin N → ℝ`:
`c̄_i(s) = (∑_j θ_j(s))^{1 / (α - 1)} * θ_i(s)^{(1 - γ - α) / ((1 - α)(1 - γ))}` for `s ≤ T`,
masked to `0` for `s > T`. -/
@[expose, nolint defsWithUnderscore] def equilibriumC {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) (θ : ℝ → Fin N → ℝ) (i : Fin N) (s : ℝ≥0) : ℝ :=
  if s ≤ mkt.T then equilibriumConsPolicy pref (θ (s : ℝ)) i else 0

/-- Function-level unfolding of `equilibriumC`. -/
theorem equilibriumC_def {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (θ : ℝ → Fin N → ℝ) (i : Fin N) (s : ℝ≥0) :
    equilibriumC mkt pref θ i s =
      if s ≤ mkt.T then equilibriumConsPolicy pref (θ (s : ℝ)) i else 0 := rfl

/-- Predicate characterizing any equilibrium strategy `(π̄, c̄)` associated with `θ` via
eq. (4.9) and eq. (4.10): `π̄` is admissible with `∑_i π̄_i(s) = (μ - ν) / (γ σ^2)` on `[0, T]`,
and `c̄_i(s) = equilibriumConsPolicy pref (θ s) i` on `[0, T]`. -/
@[expose, nolint defsWithUnderscore] def IsEquilibriumStrategy {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) (θ : ℝ → Fin N → ℝ) (πBar cBar : Fin N → ℝ≥0 → ℝ) : Prop :=
  IsAdmissibleStrategy N mkt.T πBar cBar ∧
    (∀ s ≤ mkt.T, ∑ i : Fin N, πBar i s = (mkt.mu - mkt.nu) / (pref.gamma * mkt.sigma ^ 2)) ∧
    (∀ i : Fin N, ∀ s ≤ mkt.T, cBar i s = equilibriumConsPolicy pref (θ s) i)

/-- Sum of `equilibriumPi` across `N > 0` agents equals `(μ - ν) / (γ σ^2)` (eq. (4.9)). -/
theorem sum_equilibriumPi {N : ℕ} (hN : 0 < N) (mkt : MarketParams) (pref : CoalitionParams N)
    (s : ℝ≥0) :
    ∑ i : Fin N, equilibriumPi N mkt pref i s =
      (mkt.mu - mkt.nu) / (pref.gamma * mkt.sigma ^ 2) := by
  have hpi : ∀ i : Fin N,
      equilibriumPi N mkt pref i s =
        (mkt.mu - mkt.nu) / ((N : ℝ) * pref.gamma * mkt.sigma ^ 2) :=
    fun _ ↦ rfl
  simp only [hpi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

/-- Continuity of finite sums over `Fin N` on a set `S`. -/
private lemma continuousOn_sum_fin {α : Type*} [TopologicalSpace α] {N : ℕ}
    {f : Fin N → α → ℝ} {S : Set α} (hf : ∀ j : Fin N, ContinuousOn (f j) S) :
    ContinuousOn (fun x ↦ ∑ j : Fin N, f j x) S := by
  induction N with
  | zero => simpa using continuousOn_const
  | succ n ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih fun j ↦ hf j.succ)

/-- Continuity of `equilibriumOdeRhs mkt pref` on the positive orthant `{y | ∀ j, 0 < y j}`. -/
private lemma continuousOn_equilibriumOdeRhs {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) :
    ContinuousOn (equilibriumOdeRhs mkt pref) {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} := by
  rw [continuousOn_pi]
  intro i
  have heq : (fun y : Fin N → ℝ ↦ equilibriumOdeRhs mkt pref y i) =
      fun y : Fin N → ℝ ↦
        -((1 - pref.gamma) * y i *
            (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * pref.gamma * mkt.sigma ^ 2) -
              (∑ j : Fin N, y j) ^ (1 / (pref.alpha - 1)) *
                ∑ k : Fin N, (y k) ^ pref.consumptionExp) -
          (1 - pref.gamma) * pref.rho i * pref.alpha⁻¹ * y i +
          pref.alpha⁻¹ * (1 - pref.gamma) * (y i) ^ pref.consumptionExp *
            (∑ j : Fin N, y j) ^ (pref.alpha / (pref.alpha - 1))) :=
    funext fun y ↦ equilibriumOdeRhs_def mkt pref y i
  rw [heq]
  have hsum_cont : ContinuousOn (fun y : Fin N → ℝ ↦ ∑ j : Fin N, y j)
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    continuousOn_sum_fin fun j ↦ (continuous_apply j).continuousOn
  have hyi_cont : ContinuousOn (fun y : Fin N → ℝ ↦ y i)
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    (continuous_apply i).continuousOn
  have hpow_sum1 : ContinuousOn (fun y : Fin N → ℝ ↦ (∑ j : Fin N, y j) ^ (1 / (pref.alpha - 1)))
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    hsum_cont.rpow_const fun y hy ↦ Or.inl
      (Finset.sum_pos (fun j _ ↦ hy j) ⟨i, Finset.mem_univ i⟩).ne'
  have hpow_sum2 : ContinuousOn
      (fun y : Fin N → ℝ ↦ (∑ j : Fin N, y j) ^ (pref.alpha / (pref.alpha - 1)))
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    hsum_cont.rpow_const fun y hy ↦ Or.inl
      (Finset.sum_pos (fun j _ ↦ hy j) ⟨i, Finset.mem_univ i⟩).ne'
  have hpow_i : ContinuousOn (fun y : Fin N → ℝ ↦ (y i) ^ pref.consumptionExp)
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    hyi_cont.rpow_const fun _ hy ↦ Or.inl (hy i).ne'
  have hsum_pow_k : ContinuousOn (fun y : Fin N → ℝ ↦ ∑ k : Fin N, (y k) ^ pref.consumptionExp)
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    continuousOn_sum_fin fun k ↦
      (continuous_apply k).continuousOn.rpow_const fun _ hy ↦ Or.inl (hy k).ne'
  exact (((continuousOn_const.mul hyi_cont).mul
    (continuousOn_const.sub (hpow_sum1.mul hsum_pow_k))).sub
    (continuousOn_const.mul hyi_cont) |>.add
    ((continuousOn_const.mul hpow_i).mul hpow_sum2)).neg

/-- Continuity of `equilibriumConsPolicy pref · i` on the positive orthant `{y | ∀ j, 0 < y j}`. -/
private lemma continuousOn_equilibriumConsPolicy {N : ℕ} (hN : 0 < N) (pref : CoalitionParams N)
    (i : Fin N) :
    ContinuousOn (fun y : Fin N → ℝ ↦ equilibriumConsPolicy pref y i)
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} := by
  have heq : (fun y : Fin N → ℝ ↦ equilibriumConsPolicy pref y i) =
      fun y : Fin N → ℝ ↦
        (∑ j : Fin N, y j) ^ (1 / (pref.alpha - 1)) * (y i) ^ pref.consumptionExp :=
    funext fun y ↦ equilibriumConsPolicy_def pref y i
  rw [heq]
  refine ContinuousOn.mul ?_ ?_
  · refine (continuousOn_sum_fin fun j ↦
        (continuous_apply j).continuousOn).rpow_const fun y hy ↦ Or.inl ?_
    exact (Finset.sum_pos (fun j _ ↦ hy j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩).ne'
  · exact ((continuous_apply i).continuousOn).rpow_const fun y hy ↦ Or.inl (hy i).ne'

/-- The canonical pair `(equilibriumPi, equilibriumC mkt pref θ)` is admissible in
`(L₊^∞(0, T))^{2N}` and satisfies `IsEquilibriumStrategy` whenever `θ` solves eq. (4.11). -/
theorem equilibriumStrategy_isAdmissible {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) {θ : ℝ → Fin N → ℝ} (hθ : IsEquilibriumOdeSol mkt pref 0 θ) :
    IsEquilibriumStrategy mkt pref θ (equilibriumPi N mkt pref) (equilibriumC mkt pref θ) := by
  have hpi_nonneg : 0 ≤ (mkt.mu - mkt.nu) / ((N : ℝ) * pref.gamma * mkt.sigma ^ 2) :=
    div_nonneg mkt.excessReturn_pos.le
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) pref.gamma_pos.le) (sq_nonneg mkt.sigma))
  have hpi_adm : ∀ i : Fin N, IsAdmissibleControl mkt.T (equilibriumPi N mkt pref i) :=
    fun _ ↦ isAdmissibleControl_const mkt.T hpi_nonneg
  have hmap : MapsTo θ (Icc (0 : ℝ) (mkt.T : ℝ)) {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    fun r hr j ↦ hθ.2.2.1 r hr j
  have hc_adm : ∀ i : Fin N, IsAdmissibleControl mkt.T (equilibriumC mkt pref θ i) := by
    intro i
    have hcont_Icc : ContinuousOn (fun r : ℝ ↦ equilibriumConsPolicy pref (θ r) i)
        (Icc (0 : ℝ) (mkt.T : ℝ)) :=
      (continuousOn_equilibriumConsPolicy hN pref i).comp hθ.1 hmap
    have hcont_Iic : ContinuousOn (fun s : ℝ≥0 ↦ equilibriumConsPolicy pref (θ (s : ℝ)) i)
        (Iic mkt.T) :=
      hcont_Icc.comp continuous_subtype_val.continuousOn
        fun s hs ↦ ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
    have hmeas : Measurable (equilibriumC mkt pref θ i) := by
      have h_eq : equilibriumC mkt pref θ i = fun s : ℝ≥0 ↦
          if hs : s ∈ Iic mkt.T then
            (Iic mkt.T).domRestrict
              (fun s' : ℝ≥0 ↦ equilibriumConsPolicy pref (θ (s' : ℝ)) i) ⟨s, hs⟩
          else 0 := by
        ext s
        by_cases hs : s ≤ mkt.T <;> simp [equilibriumC, Set.domRestrict, hs]
      rw [h_eq]
      exact Measurable.dite hcont_Iic.domRestrict.measurable measurable_const measurableSet_Iic
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Icc
    refine ⟨hmeas, fun s hs ↦ ?_, max M 0, le_max_right M 0,
      (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_⟩
    · simp only [equilibriumC, hs, ↓reduceIte]
      rw [equilibriumConsPolicy_def]
      have hsI : (s : ℝ) ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
      exact mul_nonneg
        (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ (hθ.2.2.1 _ hsI j).le) _)
        (Real.rpow_nonneg (hθ.2.2.1 _ hsI i).le _)
    · have hsT : s.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      simp only [equilibriumC, hsT, ↓reduceIte, Real.coe_toNNReal s hs.1]
      exact (le_abs_self _).trans ((hM s hs).trans (le_max_left M 0))
  refine ⟨⟨hpi_adm, hc_adm⟩, fun s _ ↦ sum_equilibriumPi hN mkt pref s, fun i s hs ↦ ?_⟩
  simp [equilibriumC, hs]

/-- Pointwise algebraic identification
`valueOdeRhs mkt pref πBar cBar i r (y i) = equilibriumOdeRhs mkt pref y i` for any positive
vector `y` and strategy `(πBar, cBar)` satisfying the equilibrium optimality conditions at `r`. -/
theorem valueOdeRhs_eq_equilibriumOdeRhs_at {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) {πBar cBar : Fin N → ℝ≥0 → ℝ} {y : Fin N → ℝ}
    (hy : ∀ j : Fin N, 0 < y j) {r : ℝ}
    (hpi : ∑ j : Fin N, πBar j r.toNNReal = (mkt.mu - mkt.nu) / (pref.gamma * mkt.sigma ^ 2))
    (hc : ∀ j : Fin N, cBar j r.toNNReal = equilibriumConsPolicy pref y j)
    (i : Fin N) :
    valueOdeRhs mkt pref πBar cBar i r (y i) = equilibriumOdeRhs mkt pref y i := by
  have hyi_pos : 0 < y i := hy i
  have hsum_pos : 0 < ∑ j : Fin N, y j :=
    Finset.sum_pos (fun j _ ↦ hy j) ⟨i, Finset.mem_univ i⟩
  have hdrift : portfolioDrift mkt πBar cBar r.toNNReal -
      (pref.gamma / 2) * (portfolioVolatility mkt πBar r.toNNReal) ^ 2 =
      mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * pref.gamma * mkt.sigma ^ 2) -
        (∑ j : Fin N, y j) ^ (1 / (pref.alpha - 1)) *
          ∑ k : Fin N, (y k) ^ pref.consumptionExp := by
    rw [portfolioDrift_def, portfolioVolatility_def]
    simp_rw [hpi, hc, equilibriumConsPolicy_def, ← Finset.mul_sum]
    have hγne : pref.gamma ≠ 0 := pref.gamma_pos.ne'
    have hσne : mkt.sigma ≠ 0 := mkt.sigma_pos.ne'
    field_simp
    ring
  have hcons : valueOdeConsCoeff pref cBar i r.toNNReal * (y i) ^ valueOdeExponent pref =
      pref.alpha⁻¹ * (1 - pref.gamma) * (y i) ^ pref.consumptionExp *
        (∑ j : Fin N, y j) ^ (pref.alpha / (pref.alpha - 1)) := by
    rw [valueOdeConsCoeff_def, hc i, equilibriumConsPolicy_def,
      Real.mul_rpow (Real.rpow_nonneg hsum_pos.le _) (Real.rpow_nonneg hyi_pos.le _),
      ← Real.rpow_mul hsum_pos.le, ← Real.rpow_mul hyi_pos.le]
    have hexp1 : 1 / (pref.alpha - 1) * pref.alpha = pref.alpha / (pref.alpha - 1) :=
      one_div_mul_eq_div _ _
    have hexp2 : pref.consumptionExp * pref.alpha + valueOdeExponent pref =
        pref.consumptionExp := by
      have h1 : 1 - pref.alpha ≠ 0 := pref.one_sub_alpha_pos.ne'
      have h2 : 1 - pref.gamma ≠ 0 := pref.one_sub_gamma_pos.ne'
      rw [CoalitionParams.consumptionExp_def, valueOdeExponent_def]
      field_simp
      ring
    rw [hexp1]
    calc pref.alpha⁻¹ * (1 - pref.gamma) *
            ((∑ j : Fin N, y j) ^ (pref.alpha / (pref.alpha - 1)) *
              (y i) ^ (pref.consumptionExp * pref.alpha)) *
          (y i) ^ valueOdeExponent pref
        = pref.alpha⁻¹ * (1 - pref.gamma) *
            ((y i) ^ (pref.consumptionExp * pref.alpha) * (y i) ^ valueOdeExponent pref) *
            (∑ j : Fin N, y j) ^ (pref.alpha / (pref.alpha - 1)) := by ring
      _ = pref.alpha⁻¹ * (1 - pref.gamma) * (y i) ^ pref.consumptionExp *
            (∑ j : Fin N, y j) ^ (pref.alpha / (pref.alpha - 1)) := by
          rw [← Real.rpow_add hyi_pos, hexp2]
  rw [valueOdeRhs_def, valueOdeDrift_def, equilibriumOdeRhs_def, hdrift, hcons]
  ring

/-- **Value-ODE bridge**: every positive solution `θ` of the equilibrium ODE eq. (4.11)
solves the single-strategy backward value ODE eq. (2.6) under any associated
equilibrium strategy `(π̄, c̄)`. -/
theorem IsEquilibriumOdeSol.isValueOdeSol {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) {θ : ℝ → Fin N → ℝ} (hθ : IsEquilibriumOdeSol mkt pref 0 θ)
    {πBar cBar : Fin N → ℝ≥0 → ℝ} (heq : IsEquilibriumStrategy mkt pref θ πBar cBar)
    (i : Fin N) :
    IsValueOdeSol mkt pref πBar cBar i 0 (fun r ↦ θ r i) := by
  refine ⟨(continuous_apply i).comp_continuousOn hθ.1, congr_fun hθ.2.1 i,
    fun s hs ↦ hθ.2.2.1 s hs i, fun s hs ↦ ?_⟩
  have h_int := congr_fun (hθ.eq_sub_intervalIntegral hs) i
  simp only [Pi.sub_apply] at h_int
  have hint_fn : IntervalIntegrable (fun r ↦ equilibriumOdeRhs mkt pref (θ r))
      volume s (mkt.T : ℝ) :=
    (((continuousOn_equilibriumOdeRhs mkt pref).comp hθ.1
      fun r hr j ↦ hθ.2.2.1 r hr j).mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2
  have h_ivl : (∫ r in s..(mkt.T : ℝ), equilibriumOdeRhs mkt pref (θ r)) i =
      ∫ r in s..(mkt.T : ℝ), equilibriumOdeRhs mkt pref (θ r) i := by
    rw [intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_of_le hs.2]
    exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) i).integral_comp_comm
      hint_fn.1).symm
  rw [h_ivl] at h_int
  dsimp only
  rw [h_int]
  congr 1
  refine intervalIntegral.integral_congr_ae (.of_forall fun r hr ↦ ?_)
  rw [uIoc_of_le hs.2] at hr
  have hrI : r ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨hs.1.trans hr.1.le, hr.2⟩
  have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hrI.2
  exact (valueOdeRhs_eq_equilibriumOdeRhs_at mkt pref (hθ.2.2.1 r hrI)
    (heq.2.1 r.toNNReal hrT)
    (fun j ↦ by rw [heq.2.2 j r.toNNReal hrT, Real.coe_toNNReal r hrI.1]) i).symm

/-! ### 3. Spike-Perturbation Value-ODE Sensitivity (`Appendix B`, eqs. `(B.4)`–`(B.6)`) -/

/-- On `[t + ε, T]`, the perturbed value-ODE solution `θ_i^ε` coincides identically with the
unperturbed value-ODE solution `θBar_i` (`Appendix B`, line 1319). -/
private lemma spike_valueOde_eq_on_right {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    {πBar cBar π c : Fin N → ℝ≥0 → ℝ} (hBar : IsAdmissibleStrategy N mkt.T πBar cBar)
    {t : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (htεT : (t : ℝ) + ε ≤ (mkt.T : ℝ)) (i : Fin N)
    {θBar θEps : ℝ → ℝ} (hθBar : IsValueOdeSol mkt pref πBar cBar i 0 θBar)
    (hθEps :
      IsValueOdeSol mkt pref (spikeStrategy πBar π t ε) (spikeStrategy cBar c t ε) i 0 θEps) :
    EqOn θEps θBar (Icc ((t : ℝ) + ε) (mkt.T : ℝ)) := by
  let t₁ : ℝ≥0 := ⟨(t : ℝ) + ε, add_nonneg t.coe_nonneg hε.le⟩
  have ht₁T : t₁ ≤ mkt.T := Subtype.coe_le_coe.mp htεT
  have hsub : Icc (t₁ : ℝ) (mkt.T : ℝ) ⊆ Icc (0 : ℝ) (mkt.T : ℝ) :=
    Icc_subset_Icc t₁.coe_nonneg le_rfl
  have hsol_Bar : IsValueOdeSol mkt pref πBar cBar i t₁ θBar :=
    ⟨hθBar.1.mono hsub, hθBar.2.1, fun s hs ↦ hθBar.2.2.1 s (hsub hs),
      fun s hs ↦ hθBar.2.2.2 s (hsub hs)⟩
  have hsol_Eps : IsValueOdeSol mkt pref πBar cBar i t₁ θEps := by
    refine ⟨hθEps.1.mono hsub, hθEps.2.1, fun s hs ↦ hθEps.2.2.1 s (hsub hs),
      fun s hs ↦ ?_⟩
    rw [hθEps.2.2.2 s (hsub hs)]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le hs.2] at hr
    have hr_ge : (t : ℝ) + ε ≤ r := hs.1.trans hr.1.le
    have hr_nn : (t : ℝ) + ε ≤ (r.toNNReal : ℝ) := hr_ge.trans (Real.le_coe_toNNReal r)
    have hsp_pi : ∀ j : Fin N, spikeStrategy πBar π t ε j r.toNNReal = πBar j r.toNNReal :=
      fun j ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr hr_nn)
    have hsp_c : ∀ j : Fin N, spikeStrategy cBar c t ε j r.toNNReal = cBar j r.toNNReal :=
      fun j ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr hr_nn)
    rw [valueOdeRhs_def, valueOdeRhs_def, valueOdeDrift_def, valueOdeDrift_def,
      valueOdeConsCoeff_def, valueOdeConsCoeff_def, portfolioDrift_def, portfolioDrift_def,
      portfolioVolatility_def, portfolioVolatility_def]
    simp_rw [hsp_pi, hsp_c]
  obtain ⟨_, _, _, _, hex⟩ := exists_unique_isValueOdeSol mkt pref hBar i
  obtain ⟨θ₀, _, _, huniq⟩ := hex ht₁T
  intro s hs
  exact (huniq θEps hsol_Eps hs).trans (huniq θBar hsol_Bar hs).symm

/-- Integral equation on `[t, t + ε]` satisfied by the perturbed solution `θ_i^ε`. -/
private lemma spike_valueOde_integral_on_spike {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) {πBar cBar π c : Fin N → ℝ≥0 → ℝ}
    (hBar : IsAdmissibleStrategy N mkt.T πBar cBar) (hπc : IsAdmissibleStrategy N mkt.T π c)
    {t : ℝ≥0} {ε : ℝ} (hε : 0 < ε) (htεT : (t : ℝ) + ε ≤ (mkt.T : ℝ)) (i : Fin N)
    {θBar θEps : ℝ → ℝ} (hθBar : IsValueOdeSol mkt pref πBar cBar i 0 θBar)
    (hθEps :
      IsValueOdeSol mkt pref (spikeStrategy πBar π t ε) (spikeStrategy cBar c t ε) i 0 θEps) :
    ∀ s ∈ Icc (t : ℝ) ((t : ℝ) + ε),
      θEps s = θBar ((t : ℝ) + ε) -
        ∫ r in s..((t : ℝ) + ε), valueOdeRhs mkt pref π c i r (θEps r) := by
  have hadm_sp := hBar.spike hπc t ε
  obtain ⟨Kd_sp, Kc_sp, _, _, hcoeff_sp⟩ := exists_bound_valueOdeCoeffs mkt pref hadm_sp i
  let q : ℝ := valueOdeExponent pref
  have h_ivl_all : IntervalIntegrable
      (fun r ↦ valueOdeRhs mkt pref (spikeStrategy πBar π t ε) (spikeStrategy cBar c t ε) i r
        (θEps r))
      volume (t : ℝ) (mkt.T : ℝ) := by
    have ha_meas :=
      (measurable_valueOdeDrift mkt pref hadm_sp i).comp continuous_real_toNNReal.measurable
    have hb_meas :=
      (measurable_valueOdeConsCoeff mkt pref hadm_sp i).comp continuous_real_toNNReal.measurable
    have hθ_cont_sub : ContinuousOn θEps (Icc (t : ℝ) (mkt.T : ℝ)) :=
      hθEps.1.mono (Icc_subset_Icc_left t.coe_nonneg)
    have hθ_pow_cont : ContinuousOn (fun r ↦ (θEps r) ^ q) (Icc (t : ℝ) (mkt.T : ℝ)) :=
      hθ_cont_sub.rpow_const fun r hr ↦
        Or.inl (hθEps.2.2.1 r ⟨t.coe_nonneg.trans hr.1, hr.2⟩).ne'
    have hsub_uIoc : uIoc (t : ℝ) (mkt.T : ℝ) ⊆ Icc (t : ℝ) (mkt.T : ℝ) :=
      uIoc_subset_uIcc.trans (Set.uIcc_of_le (by linarith)).subset
    obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ_cont_sub
    obtain ⟨y_min, hy_mem, hy_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨(t : ℝ), ⟨le_rfl, by linarith⟩⟩ hθ_cont_sub
    have hδm0 : 0 < θEps y_min := hθEps.2.2.1 y_min ⟨t.coe_nonneg.trans hy_mem.1, hy_mem.2⟩
    let B_rhs : ℝ := Kd_sp * max Mθ 0 + Kc_sp * max ((max Mθ 0) ^ q) ((θEps y_min) ^ q)
    have hcoeff_sp_all : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) (mkt.T : ℝ) →
        |valueOdeDrift mkt pref (spikeStrategy πBar π t ε) (spikeStrategy cBar c t ε) i
            r.toNNReal| ≤ Kd_sp ∧
          0 ≤ valueOdeConsCoeff pref (spikeStrategy cBar c t ε) i r.toNNReal ∧
          valueOdeConsCoeff pref (spikeStrategy cBar c t ε) i r.toNNReal ≤ Kc_sp :=
      (ae_restrict_iff' measurableSet_Icc).mp hcoeff_sp
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := B_rhs))
      (((ha_meas.aestronglyMeasurable.mul
        ((hθ_cont_sub.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)).add
        (hb_meas.aestronglyMeasurable.mul
          ((hθ_pow_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc))).neg)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hcoeff_sp_all] with
      r hr hcr
    rw [uIoc_of_le (by linarith)] at hr
    have hrI : r ∈ Icc (t : ℝ) (mkt.T : ℝ) := ⟨hr.1.le, hr.2⟩
    have hcr' := hcr ⟨t.coe_nonneg.trans hrI.1, hrI.2⟩
    have hθpos : 0 < θEps r := hδm0.trans_le (hy_min hrI)
    have hpow_le : (θEps r) ^ q ≤ max ((max Mθ 0) ^ q) ((θEps y_min) ^ q) := by
      by_cases hq0 : 0 ≤ q
      · have hleM : θEps r ≤ max Mθ 0 :=
          (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ (hMθ r hrI).trans (le_max_left Mθ 0))
        exact (Real.rpow_le_rpow hθpos.le hleM hq0).trans (le_max_left _ _)
      · push Not at hq0
        exact (Real.rpow_le_rpow_of_nonpos hδm0 (hy_min hrI) hq0.le).trans (le_max_right _ _)
    rw [valueOdeRhs_def, Real.norm_eq_abs, abs_neg]
    calc |valueOdeDrift mkt pref (spikeStrategy πBar π t ε)
            (spikeStrategy cBar c t ε) i r.toNNReal * θEps r +
          valueOdeConsCoeff pref (spikeStrategy cBar c t ε) i r.toNNReal * (θEps r) ^ q|
        ≤ |valueOdeDrift mkt pref (spikeStrategy πBar π t ε)
              (spikeStrategy cBar c t ε) i r.toNNReal * θEps r| +
          |valueOdeConsCoeff pref (spikeStrategy cBar c t ε) i r.toNNReal * (θEps r) ^ q| :=
          abs_add_le _ _
      _ = |valueOdeDrift mkt pref (spikeStrategy πBar π t ε)
              (spikeStrategy cBar c t ε) i r.toNNReal| * |θEps r| +
          valueOdeConsCoeff pref (spikeStrategy cBar c t ε) i r.toNNReal * (θEps r) ^ q := by
          rw [abs_mul, abs_mul, abs_of_nonneg hcr'.2.1,
            abs_of_nonneg (Real.rpow_nonneg hθpos.le _)]
      _ ≤ B_rhs := by
          dsimp only [B_rhs]
          gcongr
          · exact hcr'.1
          · exact (hMθ r hrI).trans (le_max_left Mθ 0)
          · exact hcr'.2.2
  have heq_tε : θEps ((t : ℝ) + ε) = θBar ((t : ℝ) + ε) :=
    spike_valueOde_eq_on_right mkt pref hBar hε htεT i hθBar hθEps ⟨le_rfl, htεT⟩
  intro s hs
  have htb : (t : ℝ) ≤ (t : ℝ) + ε := by linarith
  have hsI : s ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨t.coe_nonneg.trans hs.1, hs.2.trans htεT⟩
  have htεI : (t : ℝ) + ε ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨add_nonneg t.coe_nonneg hε.le, htεT⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (h_ivl_all.mono_set (by
      rw [Set.uIcc_of_le hs.2, Set.uIcc_of_le (by linarith)]
      exact Icc_subset_Icc hs.1 htεT))
    (h_ivl_all.mono_set (by
      rw [Set.uIcc_of_le htεT, Set.uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left htb))
  have h1 := hθEps.2.2.2 s hsI
  have h2 := hθEps.2.2.2 ((t : ℝ) + ε) htεI
  have hcongr : (∫ r in s..((t : ℝ) + ε),
      valueOdeRhs mkt pref (spikeStrategy πBar π t ε) (spikeStrategy cBar c t ε) i r (θEps r)) =
      ∫ r in s..((t : ℝ) + ε), valueOdeRhs mkt pref π c i r (θEps r) := by
    have hne_end : ∀ᵐ r ∂volume, r ≠ (t : ℝ) + ε := ae_iff.mpr (by simp)
    refine intervalIntegral.integral_congr_ae (hne_end.mono fun r hr_ne hr ↦ ?_)
    rw [uIoc_of_le hs.2] at hr
    have hr_ge : (t : ℝ) ≤ (r.toNNReal : ℝ) :=
      (hs.1.trans hr.1.le).trans (Real.le_coe_toNNReal r)
    have hr_lt : (r.toNNReal : ℝ) < (t : ℝ) + ε := by
      have hr0 : 0 ≤ r := t.coe_nonneg.trans (hs.1.trans hr.1.le)
      rw [Real.coe_toNNReal r hr0]
      exact lt_of_le_of_ne hr.2 hr_ne
    have hsp_pi : ∀ j : Fin N, spikeStrategy πBar π t ε j r.toNNReal = π j r.toNNReal :=
      fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr_ge, hr_lt⟩ h
    have hsp_c : ∀ j : Fin N, spikeStrategy cBar c t ε j r.toNNReal = c j r.toNNReal :=
      fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr_ge, hr_lt⟩ h
    rw [valueOdeRhs_def, valueOdeRhs_def, valueOdeDrift_def, valueOdeDrift_def,
      valueOdeConsCoeff_def, valueOdeConsCoeff_def, portfolioDrift_def, portfolioDrift_def,
      portfolioVolatility_def, portfolioVolatility_def]
    simp_rw [hsp_pi, hsp_c]
  linarith

/-- Uniform positive lower and upper barriers `0 < δ₁ ≤ θ_i^ε(r) ≤ κ₁` on `[t, t + ε]` independent
of `t` and `ε` (`Appendix B`, line 1387). -/
private lemma spike_valueOde_apriori_bounds {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    {πBar cBar π c : Fin N → ℝ≥0 → ℝ} (hBar : IsAdmissibleStrategy N mkt.T πBar cBar)
    (hπc : IsAdmissibleStrategy N mkt.T π c) (i : Fin N) :
    ∃ δ₁ κ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ κ₁ ∧ ∀ (t : ℝ≥0), t < mkt.T →
      ∀ {ε : ℝ}, 0 < ε → (t : ℝ) + ε ≤ (mkt.T : ℝ) →
        ∀ {θBar θEps : ℝ → ℝ}, IsValueOdeSol mkt pref πBar cBar i 0 θBar →
          IsValueOdeSol mkt pref (spikeStrategy πBar π t ε) (spikeStrategy cBar c t ε) i 0 θEps →
          ∀ r ∈ Icc (t : ℝ) ((t : ℝ) + ε), δ₁ ≤ θEps r ∧ θEps r ≤ κ₁ := by
  obtain ⟨δ₀, κ₀, hδ₀_pos, hδ₀κ₀, hexBar⟩ := exists_unique_isValueOdeSol mkt pref hBar i
  obtain ⟨_, _, hbnd_ref, huniq_ref⟩ := hexBar bot_le
  obtain ⟨Kd, Kc, hKd0, hKc0, hcoeff⟩ := exists_bound_valueOdeCoeffs mkt pref hπc i
  let q : ℝ := valueOdeExponent pref
  have hq_lt : q < 1 := valueOdeExponent_lt_one pref
  let δ₁ : ℝ := δ₀ * Real.exp (-Kd * (mkt.T : ℝ))
  have hδ₁_pos : 0 < δ₁ := mul_pos hδ₀_pos (Real.exp_pos _)
  let M_q : ℝ := max (δ₁ ^ q) 1
  have hMq_pos : 0 < M_q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let κ₁ : ℝ := max δ₁ ((κ₀ + Kc * M_q * (mkt.T : ℝ)) * Real.exp ((Kd + Kc) * (mkt.T : ℝ)))
  refine ⟨δ₁, κ₁, hδ₁_pos, le_max_left _ _, fun t ht {ε} hε htεT {θBar θEps} hθBar hθEps ↦ ?_⟩
  let b_end : ℝ := (t : ℝ) + ε
  have htT : (t : ℝ) ≤ (mkt.T : ℝ) := NNReal.coe_le_coe.mpr ht.le
  have htb : (t : ℝ) ≤ b_end := by dsimp [b_end]; linarith
  have hbT : b_end ≤ (mkt.T : ℝ) := htεT
  have hbI : b_end ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨t.coe_nonneg.trans htb, hbT⟩
  have hy₀_bnd : δ₀ ≤ θBar b_end ∧ θBar b_end ≤ κ₀ := by
    rw [huniq_ref θBar hθBar hbI]
    exact hbnd_ref b_end hbI
  have hint_eq := spike_valueOde_integral_on_spike mkt pref hBar hπc hε htεT i hθBar hθEps
  let a : ℝ → ℝ := fun r ↦ valueOdeDrift mkt pref π c i r.toNNReal
  let b : ℝ → ℝ := fun r ↦ valueOdeConsCoeff pref c i r.toNNReal
  have hcoeff_all : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) (mkt.T : ℝ) →
      |a r| ≤ Kd ∧ 0 ≤ b r ∧ b r ≤ Kc :=
    (ae_restrict_iff' measurableSet_Icc).mp hcoeff
  have ha_meas : Measurable a :=
    (measurable_valueOdeDrift mkt pref hπc i).comp continuous_real_toNNReal.measurable
  have hb_meas : Measurable b :=
    (measurable_valueOdeConsCoeff mkt pref hπc i).comp continuous_real_toNNReal.measurable
  have ha_int : IntervalIntegrable a volume (t : ℝ) b_end := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := Kd))
      ha_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hcoeff_all] with r hr hcr
    rw [uIoc_of_le htb] at hr
    exact (hcr ⟨t.coe_nonneg.trans hr.1.le, hr.2.trans hbT⟩).1
  have hsub_tT : Icc (t : ℝ) b_end ⊆ Icc (0 : ℝ) (mkt.T : ℝ) :=
    Icc_subset_Icc t.coe_nonneg hbT
  have hθEps_cont : ContinuousOn θEps (Icc (t : ℝ) b_end) := hθEps.1.mono hsub_tT
  have hlower : ∀ r ∈ Icc (t : ℝ) b_end, δ₁ ≤ θEps r := by
    let F : ℝ → ℝ := fun r ↦ ∫ u in (t : ℝ)..r, a u
    let E : ℝ → ℝ := fun r ↦ Real.exp (F r)
    have hF_ac : AbsolutelyContinuousOnInterval F (t : ℝ) b_end :=
      IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral ha_int left_mem_uIcc
    have hE_ac : AbsolutelyContinuousOnInterval E (t : ℝ) b_end :=
      hF_ac.comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
    have hE_deriv : ∀ᵐ r ∂volume.restrict (Icc (t : ℝ) b_end), HasDerivAt E (a r * E r) r := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral ha_int] with r hdr hr
      have hd1 := hdr (Set.uIcc_of_le htb ▸ hr) (t : ℝ) left_mem_uIcc
      exact (hd1.exp).congr_deriv (by dsimp [E]; ring)
    let θ_low : ℝ → ℝ := fun r ↦ θBar b_end * Real.exp (∫ u in r..b_end, a u)
    have hθ_low_eq : ∀ r ∈ Icc (t : ℝ) b_end,
        θ_low r = θBar b_end * Real.exp (F b_end) * Real.exp (-F r) := by
      intro r hr
      dsimp only [θ_low, F]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (ha_int.mono_set
          (by rw [Set.uIcc_of_le hr.1, Set.uIcc_of_le htb]; exact Icc_subset_Icc_right hr.2))
        (ha_int.mono_set
          (by rw [Set.uIcc_of_le hr.2, Set.uIcc_of_le htb]; exact Icc_subset_Icc_left hr.1))
      have hsub_int : (∫ u in r..b_end, a u) =
          (∫ u in (t : ℝ)..b_end, a u) - ∫ u in (t : ℝ)..r, a u := by linarith
      rw [hsub_int, sub_eq_add_neg, Real.exp_add, mul_assoc]
    have hθ_low_ac : AbsolutelyContinuousOnInterval θ_low (t : ℝ) b_end := by
      have h_alt_ac : AbsolutelyContinuousOnInterval
          (fun r ↦ θBar b_end * Real.exp (F b_end) * Real.exp (-F r)) (t : ℝ) b_end :=
        (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.mul
          ((hF_ac.neg).comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt)
      exact h_alt_ac.congr (by rw [Set.uIcc_of_le htb]; intro r hr; exact (hθ_low_eq r hr).symm)
    have hθ_low_deriv : ∀ᵐ r ∂volume.restrict (Icc (t : ℝ) b_end),
        HasDerivAt θ_low (-a r * θ_low r) r := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne_l : ∀ᵐ r ∂volume, r ≠ (t : ℝ) := ae_iff.mpr (by simp)
      have hne_r : ∀ᵐ r ∂volume, r ≠ b_end := ae_iff.mpr (by simp)
      filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral ha_int, hne_l, hne_r] with
        r hdr hrl hrr hr
      have hd1 := hdr (Set.uIcc_of_le htb ▸ hr) (t : ℝ) left_mem_uIcc
      have hd2 : HasDerivAt (fun x ↦ θBar b_end * Real.exp (F b_end) * Real.exp (-F x))
          (-a r * (θBar b_end * Real.exp (F b_end) * Real.exp (-F r))) r :=
        ((hd1.neg.exp).const_mul (θBar b_end * Real.exp (F b_end))).congr_deriv
          (by dsimp [F]; ring)
      have hr_open : r ∈ Ioo (t : ℝ) b_end :=
        ⟨lt_of_le_of_ne hr.1 hrl.symm, lt_of_le_of_ne hr.2 hrr⟩
      have hd3 : HasDerivAt θ_low
          (-a r * (θBar b_end * Real.exp (F b_end) * Real.exp (-F r))) r :=
        hd2.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hr_open.1 hr_open.2) fun x hx ↦
            hθ_low_eq x (Ioo_subset_Icc_self hx))
      exact hd3.congr_deriv (by rw [← hθ_low_eq r hr])
    have hθEps_pow_cont : ContinuousOn (fun r ↦ (θEps r) ^ q) (Icc (t : ℝ) b_end) :=
      hθEps_cont.rpow_const fun r hr ↦ Or.inl (hθEps.2.2.1 r (hsub_tT hr)).ne'
    have hsub_uIoc : uIoc (t : ℝ) b_end ⊆ Icc (t : ℝ) b_end :=
      uIoc_subset_uIcc.trans (Set.uIcc_of_le htb).subset
    obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθEps_cont
    obtain ⟨y_m, hy_m, hy_min⟩ := isCompact_Icc.exists_isMinOn ⟨(t : ℝ), ⟨le_rfl, htb⟩⟩ hθEps_cont
    have hδm_pos : 0 < θEps y_m := hθEps.2.2.1 y_m (hsub_tT hy_m)
    let g_int : ℝ → ℝ := fun r ↦ a r * θEps r + b r * (θEps r) ^ q
    have hg_ivl : IntervalIntegrable g_int volume (t : ℝ) b_end := by
      refine IntervalIntegrable.mono_fun'
        (intervalIntegrable_const (c := Kd * max Mθ 0 + Kc * max ((max Mθ 0) ^ q) ((θEps y_m) ^ q)))
        ((ha_meas.aestronglyMeasurable.mul
          ((hθEps_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)).add
          (hb_meas.aestronglyMeasurable.mul
            ((hθEps_pow_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)))
        ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hcoeff_all]
        with r hr hcr
      rw [uIoc_of_le htb] at hr
      have hrI : r ∈ Icc (t : ℝ) b_end := ⟨hr.1.le, hr.2⟩
      have hcr' := hcr (hsub_tT hrI)
      have hθpos : 0 < θEps r := hδm_pos.trans_le (hy_min hrI)
      have hpow_le : (θEps r) ^ q ≤ max ((max Mθ 0) ^ q) ((θEps y_m) ^ q) := by
        by_cases hq0 : 0 ≤ q
        · have hleM : θEps r ≤ max Mθ 0 :=
            (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ (hMθ r hrI).trans (le_max_left Mθ 0))
          exact (Real.rpow_le_rpow hθpos.le hleM hq0).trans (le_max_left _ _)
        · push Not at hq0
          exact (Real.rpow_le_rpow_of_nonpos hδm_pos (hy_min hrI) hq0.le).trans (le_max_right _ _)
      dsimp only [g_int]
      rw [Real.norm_eq_abs]
      calc |a r * θEps r + b r * (θEps r) ^ q|
          ≤ |a r * θEps r| + |b r * (θEps r) ^ q| := abs_add_le _ _
        _ = |a r| * |θEps r| + b r * (θEps r) ^ q := by
            rw [abs_mul, abs_mul, abs_of_nonneg hcr'.2.1,
              abs_of_nonneg (Real.rpow_nonneg hθpos.le _)]
        _ ≤ _ := by
            gcongr
            · exact hcr'.1
            · exact (hMθ r hrI).trans (le_max_left Mθ 0)
            · exact hcr'.2.2
    let φ_w : ℝ → ℝ :=
      fun r ↦ (θBar b_end + ∫ u in (t : ℝ)..b_end, g_int u) - ∫ u in (t : ℝ)..r, g_int u
    have hφ_w_eq : ∀ r ∈ Icc (t : ℝ) b_end, φ_w r = θEps r := by
      intro r hr
      dsimp only [φ_w]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg_ivl.mono_set
          (by rw [Set.uIcc_of_le hr.1, Set.uIcc_of_le htb]; exact Icc_subset_Icc_right hr.2))
        (hg_ivl.mono_set
          (by rw [Set.uIcc_of_le hr.2, Set.uIcc_of_le htb]; exact Icc_subset_Icc_left hr.1))
      have h1 := hint_eq r hr
      have hneg : (∫ u in r..b_end, valueOdeRhs mkt pref π c i u (θEps u)) =
          -∫ u in r..b_end, g_int u := by
        rw [← intervalIntegral.integral_neg]; rfl
      linarith
    have hφ_ac : AbsolutelyContinuousOnInterval φ_w (t : ℝ) b_end :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.sub
        (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hg_ivl left_mem_uIcc)
    have hφ_deriv : ∀ᵐ r ∂volume.restrict (Icc (t : ℝ) b_end),
        HasDerivAt φ_w (-g_int r) r := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hg_ivl] with r hdr hr
      have hd1 := hdr (Set.uIcc_of_le htb ▸ hr) (t : ℝ) left_mem_uIcc
      exact ((hasDerivAt_const r (θBar b_end + ∫ u in (t : ℝ)..b_end, g_int u)).sub hd1).congr_deriv
        (by ring)
    let U : ℝ → ℝ := fun r ↦ E r * (θ_low r - φ_w r)
    have hU_ac : AbsolutelyContinuousOnInterval U (t : ℝ) b_end :=
      hE_ac.mul (hθ_low_ac.sub hφ_ac)
    have hU_deriv : ∀ᵐ r ∂volume.restrict (Icc (t : ℝ) b_end),
        HasDerivAt U (E r * (b r * (θEps r) ^ q)) r := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hE_deriv,
        (ae_restrict_iff' measurableSet_Icc).mp hθ_low_deriv,
        (ae_restrict_iff' measurableSet_Icc).mp hφ_deriv] with r hdE hdθ hdφ hr
      refine ((hdE hr).mul ((hdθ hr).sub (hdφ hr))).congr_deriv ?_
      simp only [Pi.sub_apply]
      dsimp only [g_int]
      rw [hφ_w_eq r hr]
      ring
    intro r hr
    have hU_sub := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub
      (hU_ac.mono (by rw [Set.uIcc_of_le hr.2, Set.uIcc_of_le htb]; exact Icc_subset_Icc_left hr.1))
    have hU_int_nonneg : 0 ≤ ∫ u in r..b_end, deriv U u := by
      have hcongr : (∫ u in r..b_end, deriv U u) = ∫ u in r..b_end, E u * (b u * (θEps u) ^ q) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hU_ae : ∀ᵐ u, u ∈ Icc (t : ℝ) b_end → HasDerivAt U (E u * (b u * (θEps u) ^ q)) u :=
          (ae_restrict_iff' measurableSet_Icc).mp hU_deriv
        refine hU_ae.mono fun u hd hu ↦ ?_
        rw [uIoc_of_le hr.2] at hu
        exact (hd ⟨hr.1.trans hu.1.le, hu.2⟩).deriv
      rw [hcongr]
      refine intervalIntegral.integral_nonneg hr.2 fun u hu ↦ ?_
      have huI : u ∈ Icc (t : ℝ) b_end := ⟨hr.1.trans hu.1, hu.2⟩
      have huT : u.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans hbT)
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (valueOdeConsCoeff_nonneg mkt pref hπc i huT)
          (Real.rpow_nonneg (hθEps.2.2.1 u (hsub_tT huI)).le _))
    have hUb : U b_end = 0 := by
      dsimp only [U, θ_low, b_end]
      rw [hφ_w_eq ((t : ℝ) + ε) ⟨htb, le_rfl⟩, hint_eq ((t : ℝ) + ε) ⟨htb, le_rfl⟩]
      simp
    have hdiff_le : θ_low r - φ_w r ≤ 0 := by
      dsimp only [U, E] at hU_sub hU_int_nonneg hUb
      have hE_pos : 0 < Real.exp (F r) := Real.exp_pos (F r)
      exact nonpos_of_mul_nonpos_right (by linarith) hE_pos
    have hθ_low_le : θ_low r ≤ θEps r := by
      rw [← hφ_w_eq r hr]
      linarith
    have hint_ge : -Kd * (mkt.T : ℝ) ≤ ∫ u in r..b_end, a u := by
      have h1 : (∫ _ in r..b_end, -Kd) ≤ ∫ u in r..b_end, a u := by
        refine intervalIntegral.integral_mono_ae_restrict hr.2 intervalIntegrable_const
          (ha_int.mono_set
            (by rw [Set.uIcc_of_le hr.2, Set.uIcc_of_le htb]; exact Icc_subset_Icc_left hr.1))
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hcoeff_all] with
          u hu hcu
        exact neg_le_of_abs_le (hcu ⟨t.coe_nonneg.trans (hr.1.trans hu.1), hu.2.trans hbT⟩).1
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hlen : b_end - r ≤ (mkt.T : ℝ) := by linarith [t.coe_nonneg.trans hr.1]
      nlinarith
    calc δ₁ = δ₀ * Real.exp (-Kd * (mkt.T : ℝ)) := rfl
      _ ≤ θBar b_end * Real.exp (∫ u in r..b_end, a u) :=
          mul_le_mul hy₀_bnd.1 (Real.exp_le_exp.mpr hint_ge) (Real.exp_pos _).le
            (hδ₀_pos.le.trans hy₀_bnd.1)
      _ = θ_low r := rfl
      _ ≤ θEps r := hθ_low_le
  have hupper : ∀ r ∈ Icc (t : ℝ) b_end, θEps r ≤ κ₁ := by
    have hgr : ∀ s ∈ Icc (t : ℝ) b_end,
        θEps s ≤ (κ₀ + Kc * M_q * (mkt.T : ℝ)) + ∫ u in s..b_end, (Kd + Kc) * θEps u := by
      intro s hs
      have hsub_sb : Icc s b_end ⊆ Icc (t : ℝ) b_end := Icc_subset_Icc_left hs.1
      have hsub_uIoc : uIoc s b_end ⊆ Icc s b_end :=
        uIoc_subset_uIcc.trans (Set.uIcc_of_le hs.2).subset
      have hθEps_pow_cont : ContinuousOn (fun u ↦ (θEps u) ^ q) (Icc (t : ℝ) b_end) :=
        hθEps_cont.rpow_const fun u hu ↦ Or.inl (hδ₁_pos.trans_le (hlower u hu)).ne'
      have h_ivl : IntervalIntegrable (fun u ↦ a u * θEps u + b u * (θEps u) ^ q)
          volume s b_end := by
        obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθEps_cont
        refine IntervalIntegrable.mono_fun'
          (intervalIntegrable_const (c := Kd * max Mθ 0 + Kc * max ((max Mθ 0) ^ q) (δ₁ ^ q)))
          ((ha_meas.aestronglyMeasurable.mul
            (((hθEps_cont.mono hsub_sb).mono hsub_uIoc).aestronglyMeasurable
              measurableSet_uIoc)).add
            (hb_meas.aestronglyMeasurable.mul
              (((hθEps_pow_cont.mono hsub_sb).mono hsub_uIoc).aestronglyMeasurable
                measurableSet_uIoc)))
          ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hcoeff_all] with
          u hu hcu
        rw [uIoc_of_le hs.2] at hu
        have huI : u ∈ Icc (t : ℝ) b_end := hsub_sb ⟨hu.1.le, hu.2⟩
        have hcu' := hcu (hsub_tT huI)
        have hθpos : 0 < θEps u := hδ₁_pos.trans_le (hlower u huI)
        have hpow_le : (θEps u) ^ q ≤ max ((max Mθ 0) ^ q) (δ₁ ^ q) := by
          by_cases hq0 : 0 ≤ q
          · have hleM : θEps u ≤ max Mθ 0 :=
              (le_abs_self _).trans
                ((Real.norm_eq_abs _).symm ▸ (hMθ u huI).trans (le_max_left Mθ 0))
            exact (Real.rpow_le_rpow hθpos.le hleM hq0).trans (le_max_left _ _)
          · push Not at hq0
            exact
              (Real.rpow_le_rpow_of_nonpos hδ₁_pos (hlower u huI) hq0.le).trans (le_max_right _ _)
        rw [Real.norm_eq_abs]
        calc |a u * θEps u + b u * (θEps u) ^ q|
            ≤ |a u * θEps u| + |b u * (θEps u) ^ q| := abs_add_le _ _
          _ = |a u| * |θEps u| + b u * (θEps u) ^ q := by
              rw [abs_mul, abs_mul, abs_of_nonneg hcu'.2.1,
                abs_of_nonneg (Real.rpow_nonneg hθpos.le _)]
          _ ≤ _ := by
              gcongr
              · exact hcu'.1
              · exact (hMθ u huI).trans (le_max_left Mθ 0)
              · exact hcu'.2.2
      have hrhs_int : IntervalIntegrable (fun u ↦ (Kd + Kc) * θEps u) volume s b_end :=
        (continuousOn_const.mul (hθEps_cont.mono hsub_sb)).intervalIntegrable_of_Icc hs.2
      have hθs : θEps s = θBar b_end + ∫ u in s..b_end, (a u * θEps u + b u * (θEps u) ^ q) := by
        have h1 := hint_eq s hs
        have hneg : (∫ u in s..b_end, valueOdeRhs mkt pref π c i u (θEps u)) =
            -∫ u in s..b_end, (a u * θEps u + b u * (θEps u) ^ q) := by
          rw [← intervalIntegral.integral_neg]; rfl
        linarith
      have hmono : (∫ u in s..b_end, (a u * θEps u + b u * (θEps u) ^ q)) ≤
          ∫ u in s..b_end, (Kc * M_q + (Kd + Kc) * θEps u) := by
        refine intervalIntegral.integral_mono_ae_restrict hs.2 h_ivl
          (intervalIntegrable_const.add hrhs_int)
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hcoeff_all] with
          u hu hcu
        have huI : u ∈ Icc (t : ℝ) b_end := hsub_sb hu
        have hcu' := hcu (hsub_tT huI)
        have hθpos : 0 < θEps u := hδ₁_pos.trans_le (hlower u huI)
        have hpow : (θEps u) ^ q ≤ M_q + θEps u := by
          rcases le_total (θEps u) 1 with hle1 | hge1
          · by_cases hq0 : 0 ≤ q
            · have h1 : (θEps u) ^ q ≤ (1 : ℝ) ^ q := Real.rpow_le_rpow hθpos.le hle1 hq0
              rw [Real.one_rpow] at h1
              linarith [le_max_right (δ₁ ^ q) 1]
            · push Not at hq0
              have h1 : (θEps u) ^ q ≤ δ₁ ^ q :=
                Real.rpow_le_rpow_of_nonpos hδ₁_pos (hlower u huI) hq0.le
              linarith [le_max_left (δ₁ ^ q) 1]
          · have h1 : (θEps u) ^ q ≤ (θEps u) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hge1 hq_lt.le
            rw [Real.rpow_one] at h1
            linarith
        have ha_le : a u * θEps u ≤ Kd * θEps u := by
          calc a u * θEps u ≤ |a u * θEps u| := le_abs_self _
            _ = |a u| * θEps u := by rw [abs_mul, abs_of_pos hθpos]
            _ ≤ Kd * θEps u := mul_le_mul_of_nonneg_right hcu'.1 hθpos.le
        have hb_le : b u * (θEps u) ^ q ≤ Kc * (M_q + θEps u) :=
          mul_le_mul hcu'.2.2 hpow (Real.rpow_nonneg hθpos.le _) hKc0
        nlinarith
      have hconst_le : (∫ _ in s..b_end, Kc * M_q) ≤ Kc * M_q * (mkt.T : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hlen : b_end - s ≤ (mkt.T : ℝ) := by linarith [t.coe_nonneg.trans hs.1]
        calc (b_end - s) * (Kc * M_q) = (Kc * M_q) * (b_end - s) := mul_comm _ _
          _ ≤ (Kc * M_q) * (mkt.T : ℝ) :=
              mul_le_mul_of_nonneg_left hlen (mul_nonneg hKc0 hMq_pos.le)
      rw [intervalIntegral.integral_add intervalIntegrable_const hrhs_int] at hmono
      linarith [hy₀_bnd.2]
    have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hθEps_cont
      (integrableOn_const (by simp)) (.of_forall fun _ ↦ by positivity) hgr
    intro r hr
    refine (hres r hr).trans (le_max_of_le_right ?_)
    have hint_le : (∫ _ in r..b_end, (Kd + Kc)) ≤ (Kd + Kc) * (mkt.T : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : b_end - r ≤ (mkt.T : ℝ) := by linarith [t.coe_nonneg.trans hr.1]
      nlinarith
    have hpref_nn : 0 ≤ κ₀ + Kc * M_q * (mkt.T : ℝ) :=
      add_nonneg (hδ₀_pos.le.trans hδ₀κ₀) (mul_nonneg (mul_nonneg hKc0 hMq_pos.le) mkt.T.coe_nonneg)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) hpref_nn
  exact fun r hr ↦ ⟨hlower r hr, hupper r hr⟩

/-- Increment bound `|θEps(r) - θBar(t + ε)| ≤ M_eps * (t + ε - r)` for `r ∈ [t, t + ε]`. -/
private lemma spike_valueOde_increment_bound {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    {πBar cBar π c : Fin N → ℝ≥0 → ℝ} (hBar : IsAdmissibleStrategy N mkt.T πBar cBar)
    (hπc : IsAdmissibleStrategy N mkt.T π c) (i : Fin N) :
    ∃ M_eps : ℝ, 0 ≤ M_eps ∧ ∀ (t : ℝ≥0), t < mkt.T →
      ∀ {ε : ℝ}, 0 < ε → (t : ℝ) + ε ≤ (mkt.T : ℝ) →
        ∀ {θBar θEps : ℝ → ℝ}, IsValueOdeSol mkt pref πBar cBar i 0 θBar →
          IsValueOdeSol mkt pref (spikeStrategy πBar π t ε) (spikeStrategy cBar c t ε) i 0 θEps →
          ∀ r ∈ Icc (t : ℝ) ((t : ℝ) + ε),
            |θEps r - θBar ((t : ℝ) + ε)| ≤ M_eps * (((t : ℝ) + ε) - r) := by
  obtain ⟨δ₁, κ₁, hδ₁_pos, hδ₁κ₁, hbnd_eps⟩ :=
    spike_valueOde_apriori_bounds mkt pref hBar hπc i
  obtain ⟨Kd, Kc, hKd0, hKc0, hbnd_coeff⟩ := exists_bound_valueOdeCoeffs mkt pref hπc i
  have hcoeff_all : ∀ᵐ u : ℝ, u ∈ Icc (0 : ℝ) (mkt.T : ℝ) →
      |valueOdeDrift mkt pref π c i u.toNNReal| ≤ Kd ∧
      0 ≤ valueOdeConsCoeff pref c i u.toNNReal ∧
      valueOdeConsCoeff pref c i u.toNNReal ≤ Kc :=
    (ae_restrict_iff' measurableSet_Icc).mp hbnd_coeff
  let q : ℝ := valueOdeExponent pref
  let M_eps : ℝ := Kd * κ₁ + Kc * max (δ₁ ^ q) (κ₁ ^ q)
  have hMeps0 : 0 ≤ M_eps :=
    add_nonneg (mul_nonneg hKd0 (hδ₁_pos.le.trans hδ₁κ₁))
      (mul_nonneg hKc0 (le_max_of_le_left (Real.rpow_nonneg hδ₁_pos.le _)))
  refine ⟨M_eps, hMeps0, fun t ht {ε} hε htεT {θBar θEps} hθBar hθEps r hr ↦ ?_⟩
  let b_end : ℝ := (t : ℝ) + ε
  have htb : (t : ℝ) ≤ b_end := by dsimp [b_end]; linarith
  have hbT : b_end ≤ (mkt.T : ℝ) := htεT
  have hbnd_e := hbnd_eps t ht hε htεT hθBar hθEps
  have hint_eps := spike_valueOde_integral_on_spike mkt pref hBar hπc hε htεT i hθBar hθEps
  rw [hint_eps r hr, sub_sub_cancel_left, abs_neg]
  refine (intervalIntegral.abs_integral_le_integral_abs hr.2).trans ?_
  have ha_meas :=
    (measurable_valueOdeDrift mkt pref hπc i).comp continuous_real_toNNReal.measurable
  have hb_meas :=
    (measurable_valueOdeConsCoeff mkt pref hπc i).comp continuous_real_toNNReal.measurable
  have hsub_rT : Icc r b_end ⊆ Icc (0 : ℝ) (mkt.T : ℝ) :=
    Icc_subset_Icc (t.coe_nonneg.trans hr.1) hbT
  have hθ_cont_sub : ContinuousOn θEps (Icc r b_end) := hθEps.1.mono hsub_rT
  have hθ_pow_cont : ContinuousOn (fun u ↦ (θEps u) ^ q) (Icc r b_end) :=
    hθ_cont_sub.rpow_const fun u hu ↦
      Or.inl (hδ₁_pos.trans_le (hbnd_e u ⟨hr.1.trans hu.1, hu.2⟩).1).ne'
  have hsub_uIoc : uIoc r b_end ⊆ Icc r b_end := uIoc_subset_uIcc.trans (Set.uIcc_of_le hr.2).subset
  have hint_abs : IntervalIntegrable (fun u ↦ |valueOdeRhs mkt pref π c i u (θEps u)|)
      volume r b_end := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M_eps))
      (((ha_meas.aestronglyMeasurable.mul
        ((hθ_cont_sub.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)).add
        (hb_meas.aestronglyMeasurable.mul
          ((hθ_pow_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc))).neg.norm)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hcoeff_all] with u hu hcu
    rw [uIoc_of_le hr.2] at hu
    have huI : u ∈ Icc (t : ℝ) b_end := ⟨hr.1.trans hu.1.le, hu.2⟩
    have hcu' := hcu (hsub_rT ⟨hu.1.le, hu.2⟩)
    have hθbnd := hbnd_e u huI
    have hθpos : 0 < θEps u := hδ₁_pos.trans_le hθbnd.1
    have hpow_le : (θEps u) ^ q ≤ max (δ₁ ^ q) (κ₁ ^ q) := by
      by_cases hq0 : 0 ≤ q
      · exact (Real.rpow_le_rpow hθpos.le hθbnd.2 hq0).trans (le_max_right _ _)
      · push Not at hq0
        exact (Real.rpow_le_rpow_of_nonpos hδ₁_pos hθbnd.1 hq0.le).trans (le_max_left _ _)
    rw [valueOdeRhs_def, Real.norm_eq_abs, abs_abs, abs_neg]
    calc |valueOdeDrift mkt pref π c i u.toNNReal * θEps u +
          valueOdeConsCoeff pref c i u.toNNReal * (θEps u) ^ q|
        ≤ |valueOdeDrift mkt pref π c i u.toNNReal| * |θEps u| +
          valueOdeConsCoeff pref c i u.toNNReal * (θEps u) ^ q := by
          calc _ ≤ |valueOdeDrift mkt pref π c i u.toNNReal * θEps u| +
                |valueOdeConsCoeff pref c i u.toNNReal * (θEps u) ^ q| := abs_add_le _ _
            _ = _ := by
                rw [abs_mul, abs_mul, abs_of_nonneg hcu'.2.1,
                  abs_of_nonneg (Real.rpow_nonneg hθpos.le _)]
      _ ≤ M_eps := by
          dsimp only [M_eps]
          rw [abs_of_pos hθpos]
          exact add_le_add
            (mul_le_mul hcu'.1 hθbnd.2 hθpos.le hKd0)
            (mul_le_mul hcu'.2.2 hpow_le
              (Real.rpow_nonneg hθpos.le _) hKc0)
  have hmono : (∫ u in r..b_end, |valueOdeRhs mkt pref π c i u (θEps u)|) ≤
      ∫ _ in r..b_end, M_eps := by
    refine intervalIntegral.integral_mono_ae_restrict hr.2 hint_abs intervalIntegrable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hcoeff_all] with u hu hcu
    have huI : u ∈ Icc (t : ℝ) b_end := ⟨hr.1.trans hu.1, hu.2⟩
    have hcu' := hcu (hsub_rT hu)
    have hθbnd := hbnd_e u huI
    have hθpos : 0 < θEps u := hδ₁_pos.trans_le hθbnd.1
    have hpow_le : (θEps u) ^ q ≤ max (δ₁ ^ q) (κ₁ ^ q) := by
      by_cases hq0 : 0 ≤ q
      · exact (Real.rpow_le_rpow hθpos.le hθbnd.2 hq0).trans (le_max_right _ _)
      · push Not at hq0
        exact (Real.rpow_le_rpow_of_nonpos hδ₁_pos hθbnd.1 hq0.le).trans (le_max_left _ _)
    rw [valueOdeRhs_def, abs_neg]
    calc |valueOdeDrift mkt pref π c i u.toNNReal * θEps u +
          valueOdeConsCoeff pref c i u.toNNReal * (θEps u) ^ q|
        ≤ |valueOdeDrift mkt pref π c i u.toNNReal| * θEps u +
          valueOdeConsCoeff pref c i u.toNNReal * (θEps u) ^ q := by
          calc _ ≤ |valueOdeDrift mkt pref π c i u.toNNReal * θEps u| +
                |valueOdeConsCoeff pref c i u.toNNReal * (θEps u) ^ q| := abs_add_le _ _
            _ = _ := by
                rw [abs_mul, abs_mul, abs_of_pos hθpos,
                  abs_of_nonneg hcu'.2.1,
                  abs_of_nonneg (Real.rpow_nonneg hθpos.le _)]
      _ ≤ M_eps := by
          dsimp only [M_eps]
          exact add_le_add
            (mul_le_mul hcu'.1 hθbnd.2 hθpos.le hKd0)
            (mul_le_mul hcu'.2.2 hpow_le
              (Real.rpow_nonneg hθpos.le _) hKc0)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-- Linear $O(\varepsilon)$ difference quotient bound `|θ_i^ε(t) - θBar_i(t)| ≤ C * ε` for arbitrary
admissible strategies `(πBar, cBar)` and `(π, c)` (`Appendix B`, line 1390). -/
private lemma spike_valueOde_linear_bound {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    {πBar cBar π c : Fin N → ℝ≥0 → ℝ} (hBar : IsAdmissibleStrategy N mkt.T πBar cBar)
    (hπc : IsAdmissibleStrategy N mkt.T π c) (i : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), t < mkt.T → ∀ {ε : ℝ}, 0 < ε → (t : ℝ) + ε ≤ (mkt.T : ℝ) →
      ∀ {θBar θEps : ℝ → ℝ}, IsValueOdeSol mkt pref πBar cBar i 0 θBar →
        IsValueOdeSol mkt pref (spikeStrategy πBar π t ε) (spikeStrategy cBar c t ε) i 0 θEps →
        |θEps (t : ℝ) - θBar (t : ℝ)| ≤ C * ε := by
  obtain ⟨M_eps, hMeps0, hinc_eps⟩ := spike_valueOde_increment_bound mkt pref hBar hπc i
  obtain ⟨M_bar, hMbar0, hinc_bar⟩ := spike_valueOde_increment_bound mkt pref hBar hBar i
  refine ⟨M_eps + M_bar, add_nonneg hMeps0 hMbar0,
    fun t ht {ε} hε htεT {θBar θEps} hθBar hθEps ↦ ?_⟩
  have htb : (t : ℝ) ≤ (t : ℝ) + ε := by linarith
  have hsp_self_pi : spikeStrategy πBar πBar t ε = πBar := by
    ext j s; simp [spikeStrategy, spikeControl]
  have hsp_self_c : spikeStrategy cBar cBar t ε = cBar := by
    ext j s; simp [spikeStrategy, spikeControl]
  have hθBar_sp : IsValueOdeSol mkt pref (spikeStrategy πBar πBar t ε)
      (spikeStrategy cBar cBar t ε) i 0 θBar := by
    rwa [hsp_self_pi, hsp_self_c]
  have h1 := hinc_eps t ht hε htεT hθBar hθEps (t : ℝ) ⟨le_rfl, htb⟩
  have h2 := hinc_bar t ht hε htεT hθBar hθBar_sp (t : ℝ) ⟨le_rfl, htb⟩
  have hlen : ((t : ℝ) + ε) - (t : ℝ) = ε := by ring
  rw [hlen] at h1 h2
  calc |θEps (t : ℝ) - θBar (t : ℝ)|
      ≤ |θEps (t : ℝ) - θBar ((t : ℝ) + ε)| + |θBar (t : ℝ) - θBar ((t : ℝ) + ε)| := by
        simpa [abs_sub_comm] using abs_sub_le (θEps (t : ℝ)) (θBar ((t : ℝ) + ε)) (θBar (t : ℝ))
    _ ≤ M_eps * ε + M_bar * ε := add_le_add h1 h2
    _ = (M_eps + M_bar) * ε := by ring

/-- Lipschitz bound on `y ↦ y ^ q` on `[δ, ∞)` for `δ > 0` and `q < 1`. -/
private lemma rpow_lipschitzOnWith_Ici {δ q : ℝ} (hδ : 0 < δ) (hq : q < 1)
    {x y : ℝ} (hx : δ ≤ x) (hy : δ ≤ y) :
    |x ^ q - y ^ q| ≤ |q| * δ ^ (q - 1) * |x - y| := by
  have hderiv : ∀ z ∈ Ici δ, HasDerivWithinAt (fun u : ℝ ↦ u ^ q) (q * z ^ (q - 1)) (Ici δ) z :=
    fun z hz ↦ (Real.hasDerivAt_rpow_const (Or.inl (hδ.trans_le hz).ne')).hasDerivWithinAt
  have hbound : ∀ z ∈ Ici δ, ‖q * z ^ (q - 1)‖ ≤ |q| * δ ^ (q - 1) := by
    intro z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hδ.trans_le hz).le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hδ hz (sub_nonpos.mpr hq.le)) (abs_nonneg q)
  have hlip := (convex_Ici δ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hy hx
  simpa only [Real.norm_eq_abs] using hlip

/-- Quadratic $O(\varepsilon^2)$ integral expansion of `θ_i^ε(t) - θ_i(t)` on `[t, t + ε]`
(`Appendix B`, eqs. `(B.4)`–`(B.6)`). -/
theorem spike_valueOde_quadratic_expansion {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) {θ : ℝ → Fin N → ℝ} (hθ : IsEquilibriumOdeSol mkt pref 0 θ)
    {πBar cBar π c : Fin N → ℝ≥0 → ℝ} (heq : IsEquilibriumStrategy mkt pref θ πBar cBar)
    (hπc : IsAdmissibleStrategy N mkt.T π c) (i : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ≥0), t < mkt.T → ∀ {ε : ℝ}, 0 < ε → (t : ℝ) + ε ≤ (mkt.T : ℝ) →
      ∀ {θEps : ℝ → ℝ},
        IsValueOdeSol mkt pref (spikeStrategy πBar π t ε) (spikeStrategy cBar c t ε) i 0 θEps →
        |(θEps (t : ℝ) - θ (t : ℝ) i) -
          ∫ r in (t : ℝ)..((t : ℝ) + ε),
            (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i))| ≤
          C * ε ^ 2 := by
  have hBar := heq.1
  let θBar : ℝ → ℝ := fun r ↦ θ r i
  have hθBar : IsValueOdeSol mkt pref πBar cBar i 0 θBar := hθ.isValueOdeSol mkt pref heq i
  obtain ⟨δ₀, κ₀, hδ₀_pos, _, hexBar⟩ := exists_unique_isValueOdeSol mkt pref hBar i
  obtain ⟨_, _, hbnd_ref, huniq_ref⟩ := hexBar bot_le
  obtain ⟨δ₁, κ₁, hδ₁_pos, _, hbnd_eps⟩ := spike_valueOde_apriori_bounds mkt pref hBar hπc i
  obtain ⟨M_eps, hMeps0, hinc_eps⟩ := spike_valueOde_increment_bound mkt pref hBar hπc i
  obtain ⟨M_bar, hMbar0, hinc_bar⟩ := spike_valueOde_increment_bound mkt pref hBar hBar i
  obtain ⟨Kd, Kc, hKd0, hKc0, hbnd_coeff⟩ := exists_bound_valueOdeCoeffs mkt pref hπc i
  have hcoeff_all : ∀ᵐ u : ℝ, u ∈ Icc (0 : ℝ) (mkt.T : ℝ) →
      |valueOdeDrift mkt pref π c i u.toNNReal| ≤ Kd ∧
      0 ≤ valueOdeConsCoeff pref c i u.toNNReal ∧
      valueOdeConsCoeff pref c i u.toNNReal ≤ Kc :=
    (ae_restrict_iff' measurableSet_Icc).mp hbnd_coeff
  let q : ℝ := valueOdeExponent pref
  have hq_lt : q < 1 := valueOdeExponent_lt_one pref
  let δ_min : ℝ := min δ₀ δ₁
  have hδmin_pos : 0 < δ_min := lt_min hδ₀_pos hδ₁_pos
  let L_rhs : ℝ := Kd + Kc * (|q| * δ_min ^ (q - 1))
  have hLrhs0 : 0 ≤ L_rhs :=
    add_nonneg hKd0 (mul_nonneg hKc0 (mul_nonneg (abs_nonneg q) (Real.rpow_nonneg hδmin_pos.le _)))
  let C : ℝ := L_rhs * (M_eps + M_bar)
  have hC0 : 0 ≤ C := mul_nonneg hLrhs0 (add_nonneg hMeps0 hMbar0)
  refine ⟨C, hC0, fun t ht {ε} hε htεT {θEps} hθEps ↦ ?_⟩
  let b_end : ℝ := (t : ℝ) + ε
  have htb : (t : ℝ) ≤ b_end := by dsimp [b_end]; linarith
  have hbT : b_end ≤ (mkt.T : ℝ) := htεT
  have hsp_self_pi : spikeStrategy πBar πBar t ε = πBar := by
    ext j s; simp [spikeStrategy, spikeControl]
  have hsp_self_c : spikeStrategy cBar cBar t ε = cBar := by
    ext j s; simp [spikeStrategy, spikeControl]
  have hθBar_sp : IsValueOdeSol mkt pref (spikeStrategy πBar πBar t ε)
      (spikeStrategy cBar cBar t ε) i 0 θBar := by
    rwa [hsp_self_pi, hsp_self_c]
  have h1 :=
    spike_valueOde_integral_on_spike mkt pref hBar hπc hε htεT i hθBar hθEps (t : ℝ) ⟨le_rfl, htb⟩
  have h2 := spike_valueOde_integral_on_spike mkt pref hBar hBar hε htεT i hθBar hθBar_sp
    (t : ℝ) ⟨le_rfl, htb⟩
  have hcongr_bar : (∫ r in (t : ℝ)..b_end, valueOdeRhs mkt pref πBar cBar i r (θBar r)) =
      ∫ r in (t : ℝ)..b_end, equilibriumOdeRhs mkt pref (θ r) i := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le htb] at hr
    have hrI : r ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨t.coe_nonneg.trans hr.1.le, hr.2.trans hbT⟩
    have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hrI.2
    exact valueOdeRhs_eq_equilibriumOdeRhs_at mkt pref (hθ.2.2.1 r hrI)
      (heq.2.1 r.toNNReal hrT)
      (fun j ↦ by rw [heq.2.2 j r.toNNReal hrT, Real.coe_toNNReal r hrI.1]) i
  rw [hcongr_bar] at h2
  have ha_meas :=
    (measurable_valueOdeDrift mkt pref hπc i).comp continuous_real_toNNReal.measurable
  have hb_meas :=
    (measurable_valueOdeConsCoeff mkt pref hπc i).comp continuous_real_toNNReal.measurable
  have hsub_tT : Icc (t : ℝ) b_end ⊆ Icc (0 : ℝ) (mkt.T : ℝ) := Icc_subset_Icc t.coe_nonneg hbT
  have hsub_uIoc : uIoc (t : ℝ) b_end ⊆ Icc (t : ℝ) b_end :=
    uIoc_subset_uIcc.trans (Set.uIcc_of_le htb).subset
  have hθ_cont_sub : ContinuousOn θBar (Icc (t : ℝ) b_end) := hθBar.1.mono hsub_tT
  have hθEps_cont_sub : ContinuousOn θEps (Icc (t : ℝ) b_end) := hθEps.1.mono hsub_tT
  have hbnd_e := hbnd_eps t ht hε htεT hθBar hθEps
  have hbnd_b (r : ℝ) (hr : r ∈ Icc (t : ℝ) b_end) : δ₀ ≤ θBar r ∧ θBar r ≤ κ₀ := by
    rw [huniq_ref θBar hθBar (hsub_tT hr)]
    exact hbnd_ref r (hsub_tT hr)
  have hint_eps_ivl : IntervalIntegrable (fun r ↦ valueOdeRhs mkt pref π c i r (θEps r))
      volume (t : ℝ) b_end := by
    obtain ⟨δ₁', κ₁', hδ₁'0, _, _⟩ := spike_valueOde_apriori_bounds mkt pref hBar hπc i
    have hθ_pow_cont : ContinuousOn (fun r ↦ (θEps r) ^ q) (Icc (t : ℝ) b_end) :=
      hθEps_cont_sub.rpow_const fun r hr ↦ Or.inl (hδ₁_pos.trans_le (hbnd_e r hr).1).ne'
    refine IntervalIntegrable.mono_fun'
      (intervalIntegrable_const (c := Kd * κ₁ + Kc * max (δ₁ ^ q) (κ₁ ^ q)))
      (((ha_meas.aestronglyMeasurable.mul
        ((hθEps_cont_sub.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)).add
        (hb_meas.aestronglyMeasurable.mul
          ((hθ_pow_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc))).neg)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hcoeff_all] with r hr hcr
    rw [uIoc_of_le htb] at hr
    have hrI : r ∈ Icc (t : ℝ) b_end := ⟨hr.1.le, hr.2⟩
    have hcr' := hcr (hsub_tT hrI)
    have hθpos : 0 < θEps r := hδ₁_pos.trans_le (hbnd_e r hrI).1
    have hpow_le : (θEps r) ^ q ≤ max (δ₁ ^ q) (κ₁ ^ q) := by
      by_cases hq0 : 0 ≤ q
      · exact (Real.rpow_le_rpow hθpos.le (hbnd_e r hrI).2 hq0).trans (le_max_right _ _)
      · push Not at hq0
        exact (Real.rpow_le_rpow_of_nonpos hδ₁_pos (hbnd_e r hrI).1 hq0.le).trans (le_max_left _ _)
    rw [valueOdeRhs_def, Real.norm_eq_abs, abs_neg]
    calc |valueOdeDrift mkt pref π c i r.toNNReal * θEps r +
          valueOdeConsCoeff pref c i r.toNNReal * (θEps r) ^ q|
        ≤ |valueOdeDrift mkt pref π c i r.toNNReal| * θEps r +
          valueOdeConsCoeff pref c i r.toNNReal * (θEps r) ^ q := by
          calc _ ≤ |valueOdeDrift mkt pref π c i r.toNNReal * θEps r| +
                |valueOdeConsCoeff pref c i r.toNNReal * (θEps r) ^ q| := abs_add_le _ _
            _ = _ := by
                rw [abs_mul, abs_mul, abs_of_pos hθpos,
                  abs_of_nonneg hcr'.2.1,
                  abs_of_nonneg (Real.rpow_nonneg hθpos.le _)]
      _ ≤ _ := by
          gcongr
          · exact hcr'.1
          · exact (hbnd_e r hrI).2
          · exact hcr'.2.2
  have hint_bar_ivl : IntervalIntegrable (fun r ↦ valueOdeRhs mkt pref π c i r (θBar r))
      volume (t : ℝ) b_end := by
    have hθ_pow_cont : ContinuousOn (fun r ↦ (θBar r) ^ q) (Icc (t : ℝ) b_end) :=
      hθ_cont_sub.rpow_const fun r hr ↦ Or.inl (hδ₀_pos.trans_le (hbnd_b r hr).1).ne'
    refine IntervalIntegrable.mono_fun'
      (intervalIntegrable_const (c := Kd * κ₀ + Kc * max (δ₀ ^ q) (κ₀ ^ q)))
      (((ha_meas.aestronglyMeasurable.mul
        ((hθ_cont_sub.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)).add
        (hb_meas.aestronglyMeasurable.mul
          ((hθ_pow_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc))).neg)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hcoeff_all] with r hr hcr
    rw [uIoc_of_le htb] at hr
    have hrI : r ∈ Icc (t : ℝ) b_end := ⟨hr.1.le, hr.2⟩
    have hcr' := hcr (hsub_tT hrI)
    have hθpos : 0 < θBar r := hδ₀_pos.trans_le (hbnd_b r hrI).1
    have hpow_le : (θBar r) ^ q ≤ max (δ₀ ^ q) (κ₀ ^ q) := by
      by_cases hq0 : 0 ≤ q
      · exact (Real.rpow_le_rpow hθpos.le (hbnd_b r hrI).2 hq0).trans (le_max_right _ _)
      · push Not at hq0
        exact (Real.rpow_le_rpow_of_nonpos hδ₀_pos (hbnd_b r hrI).1 hq0.le).trans (le_max_left _ _)
    rw [valueOdeRhs_def, Real.norm_eq_abs, abs_neg]
    calc |valueOdeDrift mkt pref π c i r.toNNReal * θBar r +
          valueOdeConsCoeff pref c i r.toNNReal * (θBar r) ^ q|
        ≤ |valueOdeDrift mkt pref π c i r.toNNReal| * θBar r +
          valueOdeConsCoeff pref c i r.toNNReal * (θBar r) ^ q := by
          calc _ ≤ |valueOdeDrift mkt pref π c i r.toNNReal * θBar r| +
                |valueOdeConsCoeff pref c i r.toNNReal * (θBar r) ^ q| := abs_add_le _ _
            _ = _ := by
                rw [abs_mul, abs_mul, abs_of_pos hθpos,
                  abs_of_nonneg hcr'.2.1,
                  abs_of_nonneg (Real.rpow_nonneg hθpos.le _)]
      _ ≤ _ := by
          gcongr
          · exact hcr'.1
          · exact (hbnd_b r hrI).2
          · exact hcr'.2.2
  have hint_eq_ode : IntervalIntegrable (fun r ↦ equilibriumOdeRhs mkt pref (θ r) i)
      volume (t : ℝ) b_end :=
    (((continuous_apply i).comp_continuousOn
      ((continuousOn_equilibriumOdeRhs mkt pref).comp hθ.1
        fun r hr j ↦ hθ.2.2.1 r hr j)).mono hsub_tT).intervalIntegrable_of_Icc htb
  have hsub_eq : (θEps (t : ℝ) - θ (t : ℝ) i) -
      ∫ r in (t : ℝ)..b_end,
        (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i)) =
      ∫ r in (t : ℝ)..b_end,
        (valueOdeRhs mkt pref π c i r (θBar r) - valueOdeRhs mkt pref π c i r (θEps r)) := by
    have hdiff_int1 := intervalIntegral.integral_sub hint_eq_ode hint_eps_ivl
    have hdiff_int2 := intervalIntegral.integral_sub hint_eq_ode hint_bar_ivl
    have hdiff_int3 := intervalIntegral.integral_sub hint_bar_ivl hint_eps_ivl
    dsimp only [θBar] at h1 h2 hdiff_int2 hdiff_int3
    linarith
  rw [hsub_eq]
  refine (intervalIntegral.abs_integral_le_integral_abs htb).trans ?_
  have hmono : (∫ r in (t : ℝ)..b_end,
      |valueOdeRhs mkt pref π c i r (θBar r) - valueOdeRhs mkt pref π c i r (θEps r)|) ≤
      ∫ _ in (t : ℝ)..b_end, (C * ε) := by
    refine intervalIntegral.integral_mono_ae_restrict htb
      (hint_bar_ivl.sub hint_eps_ivl).abs intervalIntegrable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hcoeff_all] with r hr hcr
    have hcr' := hcr (hsub_tT hr)
    have hdiff_r : |θEps r - θBar r| ≤ (M_eps + M_bar) * ε := by
      have ha := hinc_eps t ht hε htεT hθBar hθEps r hr
      have hb := hinc_bar t ht hε htεT hθBar hθBar_sp r hr
      have hlen_r : b_end - r ≤ ε := by dsimp [b_end]; linarith [hr.1]
      calc |θEps r - θBar r|
          ≤ |θEps r - θBar b_end| + |θBar r - θBar b_end| := by
            simpa [abs_sub_comm] using abs_sub_le (θEps r) (θBar b_end) (θBar r)
        _ ≤ M_eps * (b_end - r) + M_bar * (b_end - r) := add_le_add ha hb
        _ ≤ (M_eps + M_bar) * ε := by nlinarith [add_nonneg hMeps0 hMbar0]
    have hpow_lip : |(θEps r) ^ q - (θBar r) ^ q| ≤
        |q| * δ_min ^ (q - 1) * |θEps r - θBar r| :=
      rpow_lipschitzOnWith_Ici hδmin_pos hq_lt
        ((min_le_right _ _).trans (hbnd_e r hr).1)
        ((min_le_left _ _).trans (hbnd_b r hr).1)
    rw [valueOdeRhs_def, valueOdeRhs_def, neg_sub_neg]
    have hsplit : (valueOdeDrift mkt pref π c i r.toNNReal * θEps r +
          valueOdeConsCoeff pref c i r.toNNReal * (θEps r) ^ valueOdeExponent pref) -
        (valueOdeDrift mkt pref π c i r.toNNReal * θBar r +
          valueOdeConsCoeff pref c i r.toNNReal * (θBar r) ^ valueOdeExponent pref) =
        valueOdeDrift mkt pref π c i r.toNNReal * (θEps r - θBar r) +
          valueOdeConsCoeff pref c i r.toNNReal * ((θEps r) ^ q - (θBar r) ^ q) := by
      dsimp only [q]; ring
    rw [hsplit]
    calc |valueOdeDrift mkt pref π c i r.toNNReal * (θEps r - θBar r) +
          valueOdeConsCoeff pref c i r.toNNReal * ((θEps r) ^ q - (θBar r) ^ q)|
        ≤ |valueOdeDrift mkt pref π c i r.toNNReal| * |θEps r - θBar r| +
          valueOdeConsCoeff pref c i r.toNNReal * |(θEps r) ^ q - (θBar r) ^ q| := by
          calc _ ≤ |valueOdeDrift mkt pref π c i r.toNNReal * (θEps r - θBar r)| +
                |valueOdeConsCoeff pref c i r.toNNReal * ((θEps r) ^ q - (θBar r) ^ q)| :=
                abs_add_le _ _
            _ = _ := by
                rw [abs_mul, abs_mul, abs_of_nonneg hcr'.2.1]
      _ ≤ Kd * |θEps r - θBar r| + Kc * (|q| * δ_min ^ (q - 1) * |θEps r - θBar r|) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_right hcr'.1 (abs_nonneg _))
            (mul_le_mul hcr'.2.2 hpow_lip (abs_nonneg _) hKc0)
      _ = L_rhs * |θEps r - θBar r| := by dsimp [L_rhs]; ring
      _ ≤ L_rhs * ((M_eps + M_bar) * ε) := mul_le_mul_of_nonneg_left hdiff_r hLrhs0
      _ = C * ε := by dsimp [C]; ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : b_end - (t : ℝ) = ε := by dsimp [b_end]; ring
  rw [hlen] at hmono
  nlinarith

/-! ### 4. Equilibrium Pareto Investment-Consumption Strategy
(`Definition 4.1`) -/

/-- State-wise EPICS inequality (eq. (4.1)) at `(t, x)` with `t < T` and `x > 0`:
for every admissible deviation `(π, c)`,
`limsup_{ε → 0⁺} (J^λ(t, x; π̄^ε, c̄^ε) - J^λ(t, x; π̄, c̄)) / ε ≤ 0`. -/
@[expose, nolint defsWithUnderscore] def IsEPICSAt {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) (πBar cBar : Fin N → ℝ≥0 → ℝ) (t : ℝ≥0) (x : ℝ) : Prop :=
  ∀ π c : Fin N → ℝ≥0 → ℝ, IsAdmissibleStrategy N mkt.T π c →
    Filter.limsup
      (fun ε : ℝ ↦
        (coalitionUtilityAt mkt pref t x (spikeStrategy πBar π (t : ℝ) ε)
            (spikeStrategy cBar c (t : ℝ) ε) -
          coalitionUtilityAt mkt pref t x πBar cBar) / ε)
      (𝓝[>] 0) ≤ 0

/-- **Equilibrium Pareto Investment-Consumption Strategy (EPICS)** (`Definition 4.1`): `(π̄, c̄)` is
admissible in `(L₊^∞(0, T))^{2N}` and satisfies the local incentive-compatibility condition
eq. (4.1) along the equilibrium wealth trajectory
`X̄(t, ω) = wealthProcess hW mkt πBar cBar 0 x₀ t ω` for all `t ∈ [0, T)` and `ω`. -/
@[expose, nolint defsWithUnderscore] def IsEPICS {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (mkt : MarketParams) (pref : CoalitionParams N)
    (x₀ : ℝ) (πBar cBar : Fin N → ℝ≥0 → ℝ) : Prop :=
  IsAdmissibleStrategy N mkt.T πBar cBar ∧
    ∀ (t : ℝ≥0), t < mkt.T → ∀ ω : Ω,
      IsEPICSAt mkt pref πBar cBar t (wealthProcess hW mkt πBar cBar 0 x₀ t ω)

/-- Auxiliary boundedness of the spike difference quotient for any two admissible strategies. -/
theorem spike_coalitionUtilityAt_quot_bdd {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) {πBar cBar π c : Fin N → ℝ≥0 → ℝ}
    (hBar : IsAdmissibleStrategy N mkt.T πBar cBar) (hπc : IsAdmissibleStrategy N mkt.T π c)
    {t : ℝ≥0} (ht : t < mkt.T) (x : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |(coalitionUtilityAt mkt pref t x (spikeStrategy πBar π (t : ℝ) ε)
          (spikeStrategy cBar c (t : ℝ) ε) -
        coalitionUtilityAt mkt pref t x πBar cBar) / ε| ≤ B := by
  classical
  choose Ci hCi0 hCi using fun i : Fin N ↦ spike_valueOde_linear_bound mkt pref hBar hπc i
  let C_sum : ℝ := ∑ i : Fin N, Ci i
  let scale : ℝ := (1 / (N : ℝ)) * (|x ^ (1 - pref.gamma)| / (1 - pref.gamma))
  have hscale0 : 0 ≤ scale := by
    have := pref.one_sub_gamma_pos.le
    dsimp only [scale]; positivity
  refine ⟨scale * C_sum, mul_nonneg hscale0 (Finset.sum_nonneg fun i _ ↦ hCi0 i), ?_⟩
  have hT_sub : (0 : ℝ) < (mkt.T : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  filter_upwards [Ioo_mem_nhdsGT hT_sub] with ε hε
  obtain ⟨hε0, hε_lt⟩ := hε
  have htεT : (t : ℝ) + ε ≤ (mkt.T : ℝ) := by linarith
  have hadm_sp := hBar.spike hπc (t : ℝ) ε
  let θBar : Fin N → ℝ → ℝ := fun i ↦
    Classical.epsilon fun θ : ℝ → ℝ ↦ IsValueOdeSol mkt pref πBar cBar i 0 θ
  let θEps : Fin N → ℝ → ℝ := fun i ↦
    Classical.epsilon fun θ : ℝ → ℝ ↦
      IsValueOdeSol mkt pref (spikeStrategy πBar π (t : ℝ) ε)
        (spikeStrategy cBar c (t : ℝ) ε) i 0 θ
  have hθBar_sol : ∀ i : Fin N, IsValueOdeSol mkt pref πBar cBar i 0 (θBar i) := by
    intro i
    obtain ⟨_, _, _, _, hex⟩ := exists_unique_isValueOdeSol mkt pref hBar i
    obtain ⟨θ₀, hθ₀, _, _⟩ := hex bot_le
    exact Classical.epsilon_spec ⟨θ₀, hθ₀⟩
  have hθEps_sol : ∀ i : Fin N,
      IsValueOdeSol mkt pref (spikeStrategy πBar π (t : ℝ) ε)
        (spikeStrategy cBar c (t : ℝ) ε) i 0 (θEps i) := by
    intro i
    obtain ⟨_, _, _, _, hex⟩ := exists_unique_isValueOdeSol mkt pref hadm_sp i
    obtain ⟨θ₀, hθ₀, _, _⟩ := hex bot_le
    exact Classical.epsilon_spec ⟨θ₀, hθ₀⟩
  rw [coalitionUtilityAt_eq_of_isValueOdeSol mkt pref hadm_sp hθEps_sol ht.le x,
    coalitionUtilityAt_eq_of_isValueOdeSol mkt pref hBar hθBar_sol ht.le x]
  have hdiff : ((1 / (N : ℝ)) * ∑ i : Fin N, recursiveUtilityObj pref t x (θEps i) -
      (1 / (N : ℝ)) * ∑ i : Fin N, recursiveUtilityObj pref t x (θBar i)) / ε =
      (1 / (N : ℝ)) * (x ^ (1 - pref.gamma) / (1 - pref.gamma)) *
        ((∑ i : Fin N, (θEps i (t : ℝ) - θBar i (t : ℝ))) / ε) := by
    simp only [recursiveUtilityObj_def, ← mul_sub, ← Finset.sum_sub_distrib]
    have hsum : (∑ i : Fin N,
          (θEps i (t : ℝ) / (1 - pref.gamma) * x ^ (1 - pref.gamma) -
            θBar i (t : ℝ) / (1 - pref.gamma) * x ^ (1 - pref.gamma))) =
        (x ^ (1 - pref.gamma) / (1 - pref.gamma)) *
          ∑ i : Fin N, (θEps i (t : ℝ) - θBar i (t : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring
  rw [hdiff, abs_mul, abs_mul, abs_div, abs_div, abs_div,
    abs_one, Nat.abs_cast, abs_of_pos pref.one_sub_gamma_pos, abs_of_pos hε0]
  have hsum_le : |∑ i : Fin N, (θEps i (t : ℝ) - θBar i (t : ℝ))| ≤ C_sum * ε := by
    calc |∑ i : Fin N, (θEps i (t : ℝ) - θBar i (t : ℝ))|
        ≤ ∑ i : Fin N, |θEps i (t : ℝ) - θBar i (t : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, Ci i * ε :=
          Finset.sum_le_sum fun i _ ↦ hCi i t ht hε0 htεT (hθBar_sol i) (hθEps_sol i)
      _ = C_sum * ε := by dsimp [C_sum]; rw [Finset.sum_mul]
  have hquot_le : |∑ i : Fin N, (θEps i (t : ℝ) - θBar i (t : ℝ))| / ε ≤ C_sum :=
    (div_le_iff₀ hε0).mpr hsum_le
  dsimp only [scale]
  gcongr

/-- Because `X̄(t, ω) > 0` for all `ω` (`wealthProcess_pos`) and `x^{1 - γ} / (1 - γ) > 0` factors
out of `J^λ(t, x; ·, ·)`, `IsEPICS` holds along `X̄(t, ω)` for any `x₀ > 0` iff `IsEPICSAt` holds at
every `x > 0`. -/
theorem isEPICS_iff_forall_pos {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (mkt : MarketParams) (pref : CoalitionParams N)
    {x₀ : ℝ} (hx₀ : 0 < x₀) (πBar cBar : Fin N → ℝ≥0 → ℝ) :
    IsEPICS hW mkt pref x₀ πBar cBar ↔
      IsAdmissibleStrategy N mkt.T πBar cBar ∧
        ∀ (t : ℝ≥0), t < mkt.T → ∀ x : ℝ, 0 < x → IsEPICSAt mkt pref πBar cBar t x := by
  refine ⟨fun ⟨hadm, h⟩ ↦ ⟨hadm, fun t ht x hx π c hπc ↦ ?_⟩,
    fun ⟨hadm, h⟩ ↦ ⟨hadm, fun t ht ω ↦ h t ht _ (wealthProcess_pos hW mkt πBar cBar 0 hx₀ t ω)⟩⟩
  have hne : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hP := (hW.hasLaw_eval 0).isProbabilityMeasure.measure_univ
    rw [eq_empty_of_isEmpty (univ : Set Ω), measure_empty] at hP
    exact zero_ne_one hP
  obtain ⟨ω₀⟩ := hne
  let x₁ : ℝ := wealthProcess hW mkt πBar cBar 0 x₀ t ω₀
  have hXpos : 0 < x₁ := wealthProcess_pos hW mkt πBar cBar 0 hx₀ t ω₀
  let r_scale : ℝ := (x / x₁) ^ (1 - pref.gamma)
  have hr_pos : 0 < r_scale := Real.rpow_pos_of_pos (div_pos hx hXpos) _
  have hscale : ∀ ε : ℝ,
      (coalitionUtilityAt mkt pref t x (spikeStrategy πBar π (t : ℝ) ε)
          (spikeStrategy cBar c (t : ℝ) ε) -
        coalitionUtilityAt mkt pref t x πBar cBar) / ε =
      r_scale *
        ((coalitionUtilityAt mkt pref t x₁
            (spikeStrategy πBar π (t : ℝ) ε) (spikeStrategy cBar c (t : ℝ) ε) -
          coalitionUtilityAt mkt pref t x₁ πBar cBar) / ε) := by
    intro ε
    have hpow : x ^ (1 - pref.gamma) = r_scale * x₁ ^ (1 - pref.gamma) := by
      dsimp only [r_scale]
      rw [← Real.mul_rpow (div_nonneg hx.le hXpos.le) hXpos.le, div_mul_cancel₀ _ hXpos.ne']
    have heq_i : ∀ i : Fin N,
        recursiveUtilityObj pref t x
            (Classical.epsilon fun θ : ℝ → ℝ ↦
              IsValueOdeSol mkt pref (spikeStrategy πBar π (t : ℝ) ε)
                (spikeStrategy cBar c (t : ℝ) ε) i 0 θ) -
          recursiveUtilityObj pref t x
            (Classical.epsilon fun θ : ℝ → ℝ ↦ IsValueOdeSol mkt pref πBar cBar i 0 θ) =
        r_scale *
          (recursiveUtilityObj pref t x₁
              (Classical.epsilon fun θ : ℝ → ℝ ↦
                IsValueOdeSol mkt pref (spikeStrategy πBar π (t : ℝ) ε)
                  (spikeStrategy cBar c (t : ℝ) ε) i 0 θ) -
            recursiveUtilityObj pref t x₁
              (Classical.epsilon fun θ : ℝ → ℝ ↦ IsValueOdeSol mkt pref πBar cBar i 0 θ)) := by
      intro i
      simp only [recursiveUtilityObj_def, hpow]
      ring
    dsimp only [coalitionUtilityAt, equalWeightObj_def]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [heq_i, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  simp_rw [hscale]
  obtain ⟨B, _, hB_ev⟩ := spike_coalitionUtilityAt_quot_bdd mkt pref hadm hπc ht x₁
  have hbdd_above : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun ε : ℝ ↦
        (coalitionUtilityAt mkt pref t x₁
            (spikeStrategy πBar π (t : ℝ) ε) (spikeStrategy cBar c (t : ℝ) ε) -
          coalitionUtilityAt mkt pref t x₁ πBar cBar) / ε) :=
    ⟨B, hB_ev.mono fun _ h ↦ (le_abs_self _).trans h⟩
  have hbdd_scaled : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun ε : ℝ ↦
        r_scale *
          ((coalitionUtilityAt mkt pref t x₁
              (spikeStrategy πBar π (t : ℝ) ε) (spikeStrategy cBar c (t : ℝ) ε) -
            coalitionUtilityAt mkt pref t x₁ πBar cBar) / ε)) :=
    ⟨r_scale * B, hB_ev.mono fun _ h ↦
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hr_pos.le⟩
  have hbdd_scaled_below : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
      (fun ε : ℝ ↦
        r_scale *
          ((coalitionUtilityAt mkt pref t x₁
              (spikeStrategy πBar π (t : ℝ) ε) (spikeStrategy cBar c (t : ℝ) ε) -
            coalitionUtilityAt mkt pref t x₁ πBar cBar) / ε)) :=
    ⟨-(r_scale * B), hB_ev.mono fun _ h ↦ by
      simpa [mul_neg] using mul_le_mul_of_nonneg_left (neg_le_of_abs_le h) hr_pos.le⟩
  rw [Filter.limsup_le_iff hbdd_scaled_below.isCoboundedUnder_le hbdd_scaled]
  intro y hy
  have hy' : Filter.limsup
      (fun ε : ℝ ↦
        (coalitionUtilityAt mkt pref t x₁
            (spikeStrategy πBar π (t : ℝ) ε) (spikeStrategy cBar c (t : ℝ) ε) -
          coalitionUtilityAt mkt pref t x₁ πBar cBar) / ε)
      (𝓝[>] 0) < y / r_scale :=
    (h t ht ω₀ π c hπc).trans_lt (div_pos hy hr_pos)
  filter_upwards [Filter.eventually_lt_of_limsup_lt hy' hbdd_above] with ε hε
  exact (mul_lt_mul_of_pos_left hε hr_pos).trans_eq (mul_div_cancel₀ y hr_pos.ne')

end Papers.arxiv_2402_04895
