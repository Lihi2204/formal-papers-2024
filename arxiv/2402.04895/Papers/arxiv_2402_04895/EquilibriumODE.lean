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

public import Papers.arxiv_2402_04895.RecursiveUtility

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Equilibrium HJB Ordinary Differential Equation Well-Posedness (`Theorem 4.5`, eq. (4.11))

This module formalizes the coupled nonlinear backward ordinary differential equation
eq. (4.11) and Appendix C of Hanxiao Wang and Chao Zhou, *Dynamic Coalition Portfolio
Selection with Recursive Utility* (`arXiv:2402.04895v1`):

1. **Equilibrium ODE and assumption `(A1)` (eq. (4.11), eq. (4.10), eq. (4.12),
   eq. (4.13))**:
   definitions of `equilibriumBaseRate`, `equilibriumConsPolicy`, `equilibriumOdeRhs`,
   `IsEquilibriumOdeSol`, `SatisfiesAssumptionA1`, and the sharp lower-bound threshold
   `SatisfiesSharpA1`.
2. **Monotonicity in subjective discount rates (Appendix C, Step 1, eq. (6.12))**:
   `equilibriumOde_antitone_rho` proves $\rho_i \le \rho_j \implies \theta_j(t) \le \theta_i(t)$
   on $[t_0, T]$, and `equilibriumOde_strict_antitone_rho` proves strict inequality
   $\theta_j(t) < \theta_i(t)$ for $t < T$ when $\rho_i < \rho_j$.
3. **Uniform positive a priori bounds (`Appendix C, Step 2`)**:
   `equilibriumOde_apriori_bounds` establishes uniform constants $0 < \delta_0 \le \theta_i(t)
   \le \kappa_0$ independent of the initial time $t_0 \in [0, T]$ for all parameter regimes
   (`0 < N`), together with the sharp bound $\theta_i(t) \ge 1$ under `SatisfiesSharpA1`.
4. **Global existence and uniqueness (`Theorem 4.5`)**:
   via Lipschitz box truncation (`clampBox`), `ODE.IsCaratheodoryLipschitzOn.backwardSol`, and an
   exit-time barrier argument, `equilibrium_ode_well_posedness_general` and
   `equilibrium_ode_well_posedness` prove that eq. (4.11) admits a unique positive solution
   on $[0, T]$.

## Main declarations

* `Papers.«arxiv-2402.04895».equilibriumBaseRate`,
  `Papers.«arxiv-2402.04895».equilibriumConsPolicy`,
  `Papers.«arxiv-2402.04895».equilibriumOdeRhs`,
  `Papers.«arxiv-2402.04895».IsEquilibriumOdeSol`,
  `Papers.«arxiv-2402.04895».SatisfiesAssumptionA1`,
  `Papers.«arxiv-2402.04895».SatisfiesSharpA1`.
* `Papers.«arxiv-2402.04895».equilibriumOde_antitone_rho`,
  `Papers.«arxiv-2402.04895».equilibriumOde_strict_antitone_rho`,
  `Papers.«arxiv-2402.04895».equilibriumOde_apriori_bounds`,
  `Papers.«arxiv-2402.04895».equilibriumOde_ge_one_of_sharp_bound`.
* `Papers.«arxiv-2402.04895».equilibrium_ode_well_posedness_general`,
  `Papers.«arxiv-2402.04895».equilibrium_ode_well_posedness`.

## Source correspondence

* `ES-SP-arxiv.tex` (`arXiv:2402.04895v1`, Section 4.2 and
  Appendix C):
  * eq. (4.10), eq. (4.11): `equilibriumConsPolicy`, `equilibriumOdeRhs`,
    `IsEquilibriumOdeSol`.
  * `(A1)`, eq. (4.12), eq. (4.13): `SatisfiesAssumptionA1`,
    `SatisfiesSharpA1`.
  * `Theorem 4.5`, Appendix C:
    `equilibriumOde_antitone_rho`, `equilibriumOde_apriori_bounds`,
    `equilibrium_ode_well_posedness_general`, `equilibrium_ode_well_posedness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_04895

/-! ### 1. Equilibrium ODE (eq. (4.11)) and Assumption `(A1)` -/

/-- Agent `i`'s effective linear return rate
`r_i = ν + (μ - ν)^2 / (2 γ σ^2) - ρ_i / α` appearing in the equilibrium ODE eq. (4.11). -/
@[expose, nolint defsWithUnderscore] def equilibriumBaseRate {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) (i : Fin N) : ℝ :=
  mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * pref.gamma * mkt.sigma ^ 2) - pref.rho i / pref.alpha

/-- Equilibrium consumption rate feedback eq. (4.10) evaluated at value vector `y : Fin N → ℝ`:
`c̄_i(y) = (∑_j y_j)^{1 / (α - 1)} * y_i^{(1 - γ - α) / ((1 - α)(1 - γ))}`. -/
@[expose, nolint defsWithUnderscore] def equilibriumConsPolicy {N : ℕ} (pref : CoalitionParams N)
    (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  (∑ j : Fin N, y j) ^ (1 / (pref.alpha - 1)) * (y i) ^ pref.consumptionExp

/-- Function-level unfolding of `equilibriumConsPolicy`. -/
theorem equilibriumConsPolicy_def {N : ℕ} (pref : CoalitionParams N) (y : Fin N → ℝ) (i : Fin N) :
    equilibriumConsPolicy pref y i =
      (∑ j : Fin N, y j) ^ (1 / (pref.alpha - 1)) * (y i) ^ pref.consumptionExp := rfl

/-- Right-hand side `F_i(y)` of `θ'_i(t) = F_i(θ(t))` in the equilibrium ODE eq. (4.11)
(lines 803–807). -/
@[expose, nolint defsWithUnderscore] def equilibriumOdeRhs {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  -((1 - pref.gamma) * y i *
      (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * pref.gamma * mkt.sigma ^ 2) -
        (∑ j : Fin N, y j) ^ (1 / (pref.alpha - 1)) *
          ∑ k : Fin N, (y k) ^ pref.consumptionExp) -
    (1 - pref.gamma) * pref.rho i * pref.alpha⁻¹ * y i +
    pref.alpha⁻¹ * (1 - pref.gamma) * (y i) ^ pref.consumptionExp *
      (∑ j : Fin N, y j) ^ (pref.alpha / (pref.alpha - 1)))

/-- Function-level unfolding of `equilibriumOdeRhs`. -/
theorem equilibriumOdeRhs_def {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (y : Fin N → ℝ) (i : Fin N) :
    equilibriumOdeRhs mkt pref y i =
      -((1 - pref.gamma) * y i *
          (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * pref.gamma * mkt.sigma ^ 2) -
            (∑ j : Fin N, y j) ^ (1 / (pref.alpha - 1)) *
              ∑ k : Fin N, (y k) ^ pref.consumptionExp) -
        (1 - pref.gamma) * pref.rho i * pref.alpha⁻¹ * y i +
        pref.alpha⁻¹ * (1 - pref.gamma) * (y i) ^ pref.consumptionExp *
          (∑ j : Fin N, y j) ^ (pref.alpha / (pref.alpha - 1))) := rfl

/-- Predicate characterizing a positive differentiable solution `θ : ℝ → Fin N → ℝ` on `[t₀, T]`
of the equilibrium ODE eq. (4.11) with terminal condition `θ_i(T) = 1`. -/
@[expose, nolint defsWithUnderscore] def IsEquilibriumOdeSol {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) (t₀ : ℝ≥0) (θ : ℝ → Fin N → ℝ) : Prop :=
  ContinuousOn θ (Icc (t₀ : ℝ) (mkt.T : ℝ)) ∧
    θ (mkt.T : ℝ) = (fun _ ↦ 1) ∧
    (∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), ∀ i : Fin N, 0 < θ s i) ∧
    ∀ s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), HasDerivAt θ (equilibriumOdeRhs mkt pref (θ s)) s

/-- Assumption `(A1)` (eq. (4.12) or eq. (4.13), lines 832–838). -/
@[expose, nolint defsWithUnderscore] def SatisfiesAssumptionA1 {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) : Prop :=
  (∀ i : Fin N, pref.rho i ≤ pref.alpha * mkt.nu +
    (mkt.mu - mkt.nu) ^ 2 / (2 * pref.gamma * mkt.sigma)) ∨
  1 - pref.alpha ≤ pref.gamma

/-- Sharp threshold condition ensuring `θ_i(t) ≥ 1` on `[0, T]` when `γ < 1 - α`:
`max_i ρ_i ≤ α ν + α (μ - ν)^2 / (2 γ σ^2)` or `γ ∈ [1 - α, 1)`. -/
@[expose, nolint defsWithUnderscore] def SatisfiesSharpA1 {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) : Prop :=
  (∀ i : Fin N, pref.rho i ≤ pref.alpha * mkt.nu +
    pref.alpha * (mkt.mu - mkt.nu) ^ 2 / (2 * pref.gamma * mkt.sigma ^ 2)) ∨
  1 - pref.alpha ≤ pref.gamma

private lemma continuousOn_sum_fin {α : Type*} [TopologicalSpace α] {N : ℕ}
    {s : Set α} {f : Fin N → α → ℝ} (hf : ∀ i : Fin N, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin N, f i x) s := by
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a S ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a S, f i x) = fun x ↦ f a x + ∑ i ∈ S, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih

private lemma hasDerivAt_coord {N : ℕ} {f : ℝ → Fin N → ℝ} {f' : Fin N → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (i : Fin N) :
    HasDerivAt (fun r ↦ f r i) (f' i) s := by
  simpa using (HasDerivAt.clm_apply
    (hasDerivAt_const s (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i)) hf)

/-- Continuity of `equilibriumOdeRhs mkt pref` on the positive orthant `{y | ∀ i, 0 < y i}`. -/
private lemma continuousOn_equilibriumOdeRhs {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) :
    ContinuousOn (equilibriumOdeRhs mkt pref) {y : Fin N → ℝ | ∀ i : Fin N, 0 < y i} := by
  rw [continuousOn_pi]
  intro i
  unfold equilibriumOdeRhs
  have hsum_pos : ∀ y ∈ {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j}, 0 < ∑ j : Fin N, y j := by
    intro y hy
    by_cases hN : 0 < N
    · exact Finset.sum_pos (fun j _ ↦ hy j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    · push Not at hN
      have hN0 : N = 0 := Nat.eq_zero_of_le_zero hN
      subst hN0
      exact Fin.elim0 i
  have hsum_cont : ContinuousOn (fun y : Fin N → ℝ ↦ ∑ j : Fin N, y j)
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    continuousOn_sum_fin fun j ↦ (continuous_apply j).continuousOn
  have hyi_cont : ContinuousOn (fun y : Fin N → ℝ ↦ y i)
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    (continuous_apply i).continuousOn
  have hpow_i : ContinuousOn (fun y : Fin N → ℝ ↦ (y i) ^ pref.consumptionExp)
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    hyi_cont.rpow_const fun _ hy ↦ Or.inl (hy i).ne'
  have hpow_sum1 : ContinuousOn (fun y : Fin N → ℝ ↦ (∑ j : Fin N, y j) ^ (1 / (pref.alpha - 1)))
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    hsum_cont.rpow_const fun y hy ↦ Or.inl (hsum_pos y hy).ne'
  have hpow_sum2 : ContinuousOn
      (fun y : Fin N → ℝ ↦ (∑ j : Fin N, y j) ^ (pref.alpha / (pref.alpha - 1)))
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    hsum_cont.rpow_const fun y hy ↦ Or.inl (hsum_pos y hy).ne'
  have hsum_pow_k : ContinuousOn (fun y : Fin N → ℝ ↦ ∑ k : Fin N, (y k) ^ pref.consumptionExp)
      {y : Fin N → ℝ | ∀ j : Fin N, 0 < y j} :=
    continuousOn_sum_fin fun k ↦
      (continuous_apply k).continuousOn.rpow_const fun _ hy ↦ Or.inl (hy k).ne'
  exact (((continuousOn_const.mul hyi_cont).mul
    (continuousOn_const.sub (hpow_sum1.mul hsum_pow_k))).sub
    (continuousOn_const.mul hyi_cont) |>.add
    ((continuousOn_const.mul hpow_i).mul hpow_sum2)).neg

/-- Any solution `θ` of `IsEquilibriumOdeSol` satisfies the backward integral equation
`θ s = (fun _ ↦ 1) - ∫ r in s..T, equilibriumOdeRhs mkt pref (θ r)` on `[t₀, T]`. -/
theorem IsEquilibriumOdeSol.eq_sub_intervalIntegral {N : ℕ} {mkt : MarketParams}
    {pref : CoalitionParams N} {t₀ : ℝ≥0} {θ : ℝ → Fin N → ℝ}
    (hθ : IsEquilibriumOdeSol mkt pref t₀ θ) {s : ℝ} (hs : s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ)) :
    θ s = (fun _ : Fin N ↦ (1 : ℝ)) -
      ∫ r in s..(mkt.T : ℝ), equilibriumOdeRhs mkt pref (θ r) := by
  have hrhs_cont : ContinuousOn (fun r ↦ equilibriumOdeRhs mkt pref (θ r))
      (Icc (t₀ : ℝ) (mkt.T : ℝ)) :=
    (continuousOn_equilibriumOdeRhs mkt pref).comp hθ.1 fun r hr ↦ hθ.2.2.1 r hr
  have hrhs_int : IntervalIntegrable (fun r ↦ equilibriumOdeRhs mkt pref (θ r))
      volume s (mkt.T : ℝ) :=
    (hrhs_cont.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ by
      rw [Set.uIcc_of_le hs.2] at hr
      exact hθ.2.2.2 r ⟨hs.1.trans hr.1, hr.2⟩) hrhs_int
  rw [hftc, hθ.2.1]
  abel

/-! ### 2. Backward 1D Differential Comparison & Monotonicity in `ρ_i` (`Appendix C, Step 1`) -/

/-- Backward differential inequality with constant linear growth bound: if `u` is continuous on
`[a, b]` (`a ≤ b`), differentiable on `(a, b)` with `u'(s) ≥ -C u(s)` whenever `u(s) ≥ 0`, and
`u(b) ≤ 0`, then `u(s) ≤ 0` on `[a, b]`. -/
private lemma nonpos_of_deriv_ge_neg_mul_backward {a b C : ℝ} (_hab : a ≤ b) (_hC : 0 ≤ C)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc a b))
    (hu_diff : DifferentiableOn ℝ u (Ioo a b))
    (hu_deriv : ∀ s ∈ Ioo a b, 0 ≤ u s → -(C * u s) ≤ deriv u s)
    (hu_b : u b ≤ 0) :
    ∀ s ∈ Icc a b, u s ≤ 0 := by
  intro s₀ hs₀
  by_contra hpos
  push Not at hpos
  have hs₀_lt_b : s₀ < b := lt_of_le_of_ne hs₀.2 fun heq ↦ by linarith [heq ▸ hpos]
  let Z : Set ℝ := {r ∈ Icc s₀ b | u r ≤ 0}
  have hZ_comp : IsCompact Z := by
    have hsub_eq : Z = Subtype.val '' {r : Icc s₀ b | u r.1 ≤ 0} := by
      ext r; simp [Z, and_comm]
    rw [hsub_eq]
    have : CompactSpace (Icc s₀ b) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact (isClosed_le (hu_cont.mono (Icc_subset_Icc_left hs₀.1)).domRestrict
      continuous_const).isCompact.image continuous_subtype_val
  have hZ_ne : Z.Nonempty := ⟨b, right_mem_Icc.mpr hs₀.2, hu_b⟩
  obtain ⟨τ, hτZ, hτ_min⟩ := hZ_comp.exists_isMinOn hZ_ne continuousOn_id
  have hτ_gt_s₀ : s₀ < τ := lt_of_le_of_ne hτZ.1.1 fun heq ↦ by linarith [heq ▸ hτZ.2]
  have hu_pos_on : ∀ r ∈ Ico s₀ τ, 0 < u r := by
    intro r hr
    by_contra hle
    push Not at hle
    have hrZ : r ∈ Z := ⟨⟨hr.1, hr.2.le.trans hτZ.1.2⟩, hle⟩
    exact not_lt.mpr (hτ_min hrZ) hr.2
  have hu_τ_zero : u τ = 0 := by
    refine le_antisymm hτZ.2 ?_
    have hlim : Tendsto u (nhdsWithin τ (Ico s₀ τ)) (nhds (u τ)) :=
      (hu_cont τ ⟨hs₀.1.trans hτZ.1.1, hτZ.1.2⟩).mono_left
        (nhdsWithin_mono τ fun r hr ↦ ⟨hs₀.1.trans hr.1, hr.2.le.trans hτZ.1.2⟩)
    have : (nhdsWithin τ (Ico s₀ τ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ico hτ_gt_s₀.ne]; exact right_mem_Icc.mpr hτ_gt_s₀.le)
    exact ge_of_tendsto hlim
      (eventually_mem_nhdsWithin.mono fun r hr ↦ (hu_pos_on r hr).le)
  let Φ : ℝ → ℝ := fun r ↦ Real.exp (C * r) * u r
  have hΦ_cont : ContinuousOn Φ (Icc s₀ τ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hu_cont.mono (Icc_subset_Icc hs₀.1 hτZ.1.2))
  have hΦ_diff : DifferentiableOn ℝ Φ (Ioo s₀ τ) :=
    DifferentiableOn.mul
      (fun r _ ↦ (((hasDerivAt_id r).const_mul C).exp).differentiableAt.differentiableWithinAt)
      (hu_diff.mono (Ioo_subset_Ioo hs₀.1 hτZ.1.2))
  have hΦ_deriv_nonneg : ∀ r ∈ Ioo s₀ τ, 0 ≤ deriv Φ r := by
    intro r hr
    have hr_ioo : r ∈ Ioo a b := ⟨hs₀.1.trans_lt hr.1, hr.2.trans_le hτZ.1.2⟩
    have hd_exp : HasDerivAt (fun x ↦ Real.exp (C * x)) (C * Real.exp (C * r)) r := by
      simpa [mul_comm] using (((hasDerivAt_id r).const_mul C).exp)
    have hd_u : HasDerivAt u (deriv u r) r :=
      (hu_diff.differentiableAt (Ioo_mem_nhds hr_ioo.1 hr_ioo.2)).hasDerivAt
    have hd_Φ : HasDerivAt Φ (C * Real.exp (C * r) * u r + Real.exp (C * r) * deriv u r) r :=
      hd_exp.mul hd_u
    rw [hd_Φ.deriv]
    have h1 : 0 ≤ C * u r + deriv u r :=
      by linarith [hu_deriv r hr_ioo (hu_pos_on r ⟨hr.1.le, hr.2⟩).le]
    calc 0 ≤ Real.exp (C * r) * (C * u r + deriv u r) :=
          mul_nonneg (Real.exp_pos _).le h1
      _ = C * Real.exp (C * r) * u r + Real.exp (C * r) * deriv u r := by ring
  have hΦ_mono : MonotoneOn Φ (Icc s₀ τ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc s₀ τ) hΦ_cont
      (by rwa [interior_Icc]) (by rwa [interior_Icc])
  have hΦ_le := hΦ_mono (left_mem_Icc.mpr hτ_gt_s₀.le) (right_mem_Icc.mpr hτ_gt_s₀.le) hτ_gt_s₀.le
  dsimp only [Φ] at hΦ_le
  rw [hu_τ_zero, mul_zero] at hΦ_le
  exact not_lt.mpr hΦ_le (mul_pos (Real.exp_pos _) hpos)

/-- Helper Lipschitz bound for `y ↦ y ^ p` on `Ici δ` (`δ > 0`, `p ≤ 1`). -/
private lemma rpow_lipschitz_on_Ici {δ p : ℝ} (hδ : 0 < δ) (hp : p ≤ 1)
    {x y : ℝ} (hx : δ ≤ x) (hy : δ ≤ y) :
    |x ^ p - y ^ p| ≤ (|p| * δ ^ (p - 1)) * |x - y| := by
  have hconv : Convex ℝ (Ici δ) := convex_Ici δ
  have hderiv : ∀ z ∈ Ici δ, HasDerivWithinAt (fun u : ℝ ↦ u ^ p) (p * z ^ (p - 1)) (Ici δ) z :=
    fun z hz ↦ (Real.hasDerivAt_rpow_const (Or.inl (hδ.trans_le hz).ne')).hasDerivWithinAt
  have hbound : ∀ z ∈ Ici δ, ‖p * z ^ (p - 1)‖ ≤ |p| * δ ^ (p - 1) := by
    intro z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hδ.trans_le hz).le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hδ hz (sub_nonpos.mpr hp)) (abs_nonneg p)
  simpa only [Real.norm_eq_abs] using
    hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hy hx

/-- **Monotonicity of equilibrium value functions in discount rates (`Appendix C, Step 1`,
eq. (6.12))**: if `θ` solves the equilibrium ODE eq. (4.11) on `[t₀, T]` and
`ρ_i ≤ ρ_j`, then `θ_j(s) ≤ θ_i(s)` for all `s ∈ [t₀, T]`. -/
theorem equilibriumOde_antitone_rho {N : ℕ} {mkt : MarketParams} {pref : CoalitionParams N}
    {t₀ : ℝ≥0} {θ : ℝ → Fin N → ℝ} (hθ : IsEquilibriumOdeSol mkt pref t₀ θ)
    {i j : Fin N} (hρ : pref.rho i ≤ pref.rho j) {s : ℝ}
    (hs : s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ)) :
    θ s j ≤ θ s i := by
  have ht₀T : (t₀ : ℝ) ≤ (mkt.T : ℝ) := hs.1.trans hs.2
  have hN : 0 < N := Fin.pos i
  obtain ⟨δ_i, hδi_pos, hδi_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(t₀ : ℝ), left_mem_Icc.mpr ht₀T⟩
      ((continuous_apply i).comp_continuousOn hθ.1)
  obtain ⟨δ_j, hδj_pos, hδj_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(t₀ : ℝ), left_mem_Icc.mpr ht₀T⟩
      ((continuous_apply j).comp_continuousOn hθ.1)
  let δ : ℝ := min (θ δ_i i) (θ δ_j j)
  have hδ_pos : 0 < δ := lt_min (hθ.2.2.1 δ_i hδi_pos i) (hθ.2.2.1 δ_j hδj_pos j)
  have hδ_all (k : Fin N) (hk : k = i ∨ k = j) {r : ℝ} (hr : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ)) :
      δ ≤ θ r k := by
    rcases hk with rfl | rfl
    · exact (min_le_left _ _).trans (hδi_le hr)
    · exact (min_le_right _ _).trans (hδj_le hr)
  let S : ℝ → ℝ := fun r ↦ ∑ k : Fin N, θ r k
  let K_cons : ℝ → ℝ := fun r ↦ ∑ k : Fin N, (θ r k) ^ pref.consumptionExp
  have hS_cont : ContinuousOn S (Icc (t₀ : ℝ) (mkt.T : ℝ)) :=
    continuousOn_sum_fin fun k ↦ (continuous_apply k).comp_continuousOn hθ.1
  have hK_cont : ContinuousOn K_cons (Icc (t₀ : ℝ) (mkt.T : ℝ)) :=
    continuousOn_sum_fin fun k ↦
      ((continuous_apply k).comp_continuousOn hθ.1).rpow_const fun r hr ↦
        Or.inl (hθ.2.2.1 r hr k).ne'
  have hS_pos : ∀ r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), 0 < S r := fun r hr ↦
    Finset.sum_pos (fun k _ ↦ hθ.2.2.1 r hr k) ⟨i, Finset.mem_univ i⟩
  let A₀ : ℝ → ℝ := fun r ↦ (1 - pref.gamma) *
    (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * pref.gamma * mkt.sigma ^ 2) -
      (S r) ^ (1 / (pref.alpha - 1)) * K_cons r - pref.rho j * pref.alpha⁻¹)
  let M_nl : ℝ → ℝ := fun r ↦ pref.alpha⁻¹ * (1 - pref.gamma) *
    (S r) ^ (pref.alpha / (pref.alpha - 1))
  have hA₀_cont : ContinuousOn A₀ (Icc (t₀ : ℝ) (mkt.T : ℝ)) :=
    continuousOn_const.mul ((continuousOn_const.sub
      ((hS_cont.rpow_const fun r hr ↦ Or.inl (hS_pos r hr).ne').mul hK_cont)).sub
        continuousOn_const)
  have hM_cont : ContinuousOn M_nl (Icc (t₀ : ℝ) (mkt.T : ℝ)) :=
    continuousOn_const.mul (hS_cont.rpow_const fun r hr ↦ Or.inl (hS_pos r hr).ne')
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA₀_cont
  obtain ⟨CM, hCM⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont
  let L_p : ℝ := |pref.consumptionExp| * δ ^ (pref.consumptionExp - 1)
  let C : ℝ := max CA 0 + max CM 0 * L_p
  have hLp0 : 0 ≤ L_p := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hδ_pos.le _)
  have hC0 : 0 ≤ C := add_nonneg (le_max_right CA 0) (mul_nonneg (le_max_right CM 0) hLp0)
  let u : ℝ → ℝ := fun r ↦ θ r j - θ r i
  have hu_cont : ContinuousOn u (Icc (t₀ : ℝ) (mkt.T : ℝ)) :=
    ((continuous_apply j).comp_continuousOn hθ.1).sub ((continuous_apply i).comp_continuousOn hθ.1)
  have hu_deriv_at : ∀ r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ),
      HasDerivAt u
        (-(A₀ r * u r + (1 - pref.gamma) * (pref.rho i - pref.rho j) * pref.alpha⁻¹ * θ r i +
          M_nl r * ((θ r j) ^ pref.consumptionExp - (θ r i) ^ pref.consumptionExp))) r := by
    intro r hr
    have hdj := hasDerivAt_coord (hθ.2.2.2 r hr) j
    have hdi := hasDerivAt_coord (hθ.2.2.2 r hr) i
    refine (hdj.sub hdi).congr_deriv ?_
    dsimp only [equilibriumOdeRhs, A₀, M_nl, u, S, K_cons]
    ring
  have hle0 := nonpos_of_deriv_ge_neg_mul_backward ht₀T hC0 hu_cont
    (fun r hr ↦ (hu_deriv_at r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt)
    (fun r hr hu_nonneg ↦ ?_)
    (by simp [u, hθ.2.1])
    s hs
  · linarith
  · have hrI : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := Ioo_subset_Icc_self hr
    rw [(hu_deriv_at r hrI).deriv]
    have hB_nonpos : (1 - pref.gamma) * (pref.rho i - pref.rho j) * pref.alpha⁻¹ * θ r i ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos pref.one_sub_gamma_pos.le (sub_nonpos.mpr hρ))
          (inv_nonneg.mpr pref.alpha_pos.le))
        (hθ.2.2.1 r hrI i).le
    have hA_le : A₀ r * u r ≤ max CA 0 * u r :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hCA r hrI).trans (le_max_left CA 0)))
        hu_nonneg
    have hM_le : M_nl r * ((θ r j) ^ pref.consumptionExp - (θ r i) ^ pref.consumptionExp) ≤
        max CM 0 * L_p * u r := by
      have habs_diff : |(θ r j) ^ pref.consumptionExp - (θ r i) ^ pref.consumptionExp| ≤
          L_p * u r := by
        have hlip := rpow_lipschitz_on_Ici hδ_pos pref.consumptionExp_lt_one.le
          (hδ_all j (Or.inr rfl) hrI) (hδ_all i (Or.inl rfl) hrI)
        rwa [abs_of_nonneg hu_nonneg] at hlip
      calc M_nl r * ((θ r j) ^ pref.consumptionExp - (θ r i) ^ pref.consumptionExp)
          ≤ |M_nl r * ((θ r j) ^ pref.consumptionExp - (θ r i) ^ pref.consumptionExp)| :=
            le_abs_self _
        _ = |M_nl r| * |(θ r j) ^ pref.consumptionExp - (θ r i) ^ pref.consumptionExp| :=
            abs_mul _ _
        _ ≤ max CM 0 * (L_p * u r) :=
            mul_le_mul ((hCM r hrI).trans (le_max_left CM 0)) habs_diff (abs_nonneg _)
              (le_max_right CM 0)
        _ = max CM 0 * L_p * u r := by ring
    dsimp only [C]
    nlinarith

/-- Strict monotonicity in discount rates (`Section 5.3`): if `ρ_i < ρ_j` and `s ∈ [t₀, T)`,
then strictly `θ_j(s) < θ_i(s)`. -/
theorem equilibriumOde_strict_antitone_rho {N : ℕ} {mkt : MarketParams} {pref : CoalitionParams N}
    {t₀ : ℝ≥0} {θ : ℝ → Fin N → ℝ} (hθ : IsEquilibriumOdeSol mkt pref t₀ θ)
    {i j : Fin N} (hρ : pref.rho i < pref.rho j) {s : ℝ}
    (hs0 : (t₀ : ℝ) ≤ s) (hsT : s < (mkt.T : ℝ)) :
    θ s j < θ s i := by
  have hle : θ s j ≤ θ s i := equilibriumOde_antitone_rho hθ hρ.le ⟨hs0, hsT.le⟩
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hu_le : ∀ r ∈ Icc s (mkt.T : ℝ), θ r j - θ r i ≤ 0 := fun r hr ↦
    sub_nonpos.mpr (equilibriumOde_antitone_rho hθ hρ.le ⟨hs0.trans hr.1, hr.2⟩)
  have hu_deriv_at : HasDerivAt (fun r ↦ θ r j - θ r i)
      (equilibriumOdeRhs mkt pref (θ s) j - equilibriumOdeRhs mkt pref (θ s) i) s :=
    (hasDerivAt_coord (hθ.2.2.2 s ⟨hs0, hsT.le⟩) j).sub
      (hasDerivAt_coord (hθ.2.2.2 s ⟨hs0, hsT.le⟩) i)
  have hdiff_pos : 0 < equilibriumOdeRhs mkt pref (θ s) j - equilibriumOdeRhs mkt pref (θ s) i := by
    have hcalc : equilibriumOdeRhs mkt pref (θ s) j - equilibriumOdeRhs mkt pref (θ s) i =
        (1 - pref.gamma) * (pref.rho j - pref.rho i) * pref.alpha⁻¹ * θ s i := by
      dsimp only [equilibriumOdeRhs]
      rw [heq]
      ring
    rw [hcalc]
    exact mul_pos (mul_pos (mul_pos pref.one_sub_gamma_pos (sub_pos.mpr hρ))
      (inv_pos.mpr pref.alpha_pos)) (hθ.2.2.1 s ⟨hs0, hsT.le⟩ i)
  have hlim : Tendsto (fun r ↦ ((θ r j - θ r i) - (θ s j - θ s i)) / (r - s))
      (nhdsWithin s (Ioo s (mkt.T : ℝ)))
      (nhds (equilibriumOdeRhs mkt pref (θ s) j - equilibriumOdeRhs mkt pref (θ s) i)) := by
    rw [hasDerivAt_iff_tendsto_slope] at hu_deriv_at
    refine (hu_deriv_at.mono_left
      (nhdsWithin_mono s (s := Ioo s (mkt.T : ℝ)) (t := {x | x ≠ s})
        fun _ hx ↦ hx.1.ne')).congr fun r ↦ ?_
    simp [slope_def_field]
  have : (nhdsWithin s (Ioo s (mkt.T : ℝ))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hsT.ne]; exact left_mem_Icc.mpr hsT.le)
  obtain ⟨r, hrI, hr_pos⟩ :=
    (eventually_mem_nhdsWithin.and ((tendsto_order.mp hlim).1 0 hdiff_pos)).exists
  have hur : 0 < θ r j - θ r i := by
    have hdiv := mul_pos hr_pos (sub_pos.mpr hrI.1)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hrI.1.ne'), sub_eq_zero.mpr heq, sub_zero] at hdiv
    exact hdiv
  have hle_r := equilibriumOde_antitone_rho hθ hρ.le ⟨hs0.trans hrI.1.le, hrI.2.le⟩
  linarith

/-! ### 3. Uniform Positive A Priori Bounds (`Appendix C, Step 2`) -/

/-- Uniform positive lower and upper constants `0 < δ₀ ≤ 1 ≤ κ₀` (independent of `t₀ ∈ [0, T]`)
bounding every positive solution of the equilibrium ODE eq. (4.11) on `[t₀, T]`. -/
@[expose, nolint defsWithUnderscore] def equilibriumOdeLowerBound {N : ℕ} (hN : 0 < N)
    (mkt : MarketParams) (pref : CoalitionParams N) : ℝ :=
  let r_max : ℝ := Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    fun i ↦ |equilibriumBaseRate mkt pref i|
  Real.exp (-((1 - pref.gamma) * r_max * (mkt.T : ℝ)))

/-- Uniform positive upper constant `κ₀ ≥ 1` (independent of `t₀ ∈ [0, T]`) bounding every
positive solution of eq. (4.11) on `[t₀, T]`. -/
@[expose, nolint defsWithUnderscore] def equilibriumOdeUpperBound {N : ℕ} (hN : 0 < N)
    (mkt : MarketParams) (pref : CoalitionParams N) : ℝ :=
  let δ₀ : ℝ := equilibriumOdeLowerBound hN mkt pref
  let p : ℝ := pref.consumptionExp
  let q_sum : ℝ := pref.alpha / (pref.alpha - 1)
  let r_max : ℝ := Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    fun i ↦ |equilibriumBaseRate mkt pref i|
  let C_nl : ℝ := pref.alpha⁻¹ * (1 - pref.gamma) * δ₀ ^ q_sum * (max (δ₀ ^ p) 1 + 1)
  (1 + C_nl * (mkt.T : ℝ)) * Real.exp (((1 - pref.gamma) * r_max + C_nl) * (mkt.T : ℝ))

/-- Positivity and `δ₀ ≤ 1` for `equilibriumOdeLowerBound`. -/
theorem equilibriumOdeLowerBound_pos_and_le_one {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) :
    0 < equilibriumOdeLowerBound hN mkt pref ∧ equilibriumOdeLowerBound hN mkt pref ≤ 1 := by
  unfold equilibriumOdeLowerBound
  dsimp only
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  have h1γ : 0 ≤ 1 - pref.gamma := pref.one_sub_gamma_pos.le
  have hr : 0 ≤ Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      fun i ↦ |equilibriumBaseRate mkt pref i| :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |equilibriumBaseRate mkt pref i|)
      (Finset.mem_univ ⟨0, hN⟩))
  have := mul_nonneg (mul_nonneg h1γ hr) mkt.T.coe_nonneg
  linarith

/-- `1 ≤ equilibriumOdeUpperBound`. -/
theorem one_le_equilibriumOdeUpperBound {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) :
    1 ≤ equilibriumOdeUpperBound hN mkt pref := by
  unfold equilibriumOdeUpperBound
  dsimp only
  obtain ⟨hδ0, _⟩ := equilibriumOdeLowerBound_pos_and_le_one hN mkt pref
  have h1γ : 0 ≤ 1 - pref.gamma := pref.one_sub_gamma_pos.le
  have hαinv : 0 ≤ pref.alpha⁻¹ := inv_nonneg.mpr pref.alpha_pos.le
  have hδq : 0 ≤ (equilibriumOdeLowerBound hN mkt pref) ^ (pref.alpha / (pref.alpha - 1)) :=
    Real.rpow_nonneg hδ0.le _
  have hCnl : 0 ≤ pref.alpha⁻¹ * (1 - pref.gamma) *
      (equilibriumOdeLowerBound hN mkt pref) ^ (pref.alpha / (pref.alpha - 1)) *
      (max ((equilibriumOdeLowerBound hN mkt pref) ^ pref.consumptionExp) 1 + 1) := by
    positivity
  have hr : 0 ≤ Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      fun i ↦ |equilibriumBaseRate mkt pref i| :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |equilibriumBaseRate mkt pref i|)
      (Finset.mem_univ ⟨0, hN⟩))
  have h1 : 1 ≤ 1 + (pref.alpha⁻¹ * (1 - pref.gamma) *
      (equilibriumOdeLowerBound hN mkt pref) ^ (pref.alpha / (pref.alpha - 1)) *
      (max ((equilibriumOdeLowerBound hN mkt pref) ^ pref.consumptionExp) 1 + 1)) *
        (mkt.T : ℝ) := by
    nlinarith [mkt.T.coe_nonneg]
  have hrate : 0 ≤ (1 - pref.gamma) *
      (Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        fun i ↦ |equilibriumBaseRate mkt pref i|) +
      pref.alpha⁻¹ * (1 - pref.gamma) *
        (equilibriumOdeLowerBound hN mkt pref) ^ (pref.alpha / (pref.alpha - 1)) *
        (max ((equilibriumOdeLowerBound hN mkt pref) ^ pref.consumptionExp) 1 + 1) :=
    add_nonneg (mul_nonneg h1γ hr) hCnl
  have h2 : 1 ≤ Real.exp (((1 - pref.gamma) *
      (Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        fun i ↦ |equilibriumBaseRate mkt pref i|) +
      pref.alpha⁻¹ * (1 - pref.gamma) *
        (equilibriumOdeLowerBound hN mkt pref) ^ (pref.alpha / (pref.alpha - 1)) *
        (max ((equilibriumOdeLowerBound hN mkt pref) ^ pref.consumptionExp) 1 + 1)) *
      (mkt.T : ℝ)) :=
    Real.one_le_exp (mul_nonneg hrate mkt.T.coe_nonneg)
  nlinarith

/-- Core nonnegativity inequality for the nonlinear residual `F(s)` at the agent `i₀` with
maximal discount rate `ρ_{i₀} = max_i ρ_i`: for all `γ, α ∈ (0, 1)` and `0 < y_{i₀} ≤ y_k`,
`y_{i₀} ∑_k y_k^p ≤ α⁻¹ y_{i₀}^p ∑_k y_k`. -/
private lemma nonlinear_residual_nonneg_of_min {N : ℕ} (pref : CoalitionParams N)
    {y : Fin N → ℝ} (hy_pos : ∀ k, 0 < y k) {i₀ : Fin N} (hmin : ∀ k, y i₀ ≤ y k) :
    0 ≤ (1 - pref.gamma) * (∑ j : Fin N, y j) ^ (1 / (pref.alpha - 1)) *
      (pref.alpha⁻¹ * (y i₀) ^ pref.consumptionExp * (∑ j : Fin N, y j) -
        y i₀ * ∑ k : Fin N, (y k) ^ pref.consumptionExp) := by
  have hN : 0 < N := Fin.pos i₀
  have hS_pos : 0 < ∑ j : Fin N, y j :=
    Finset.sum_pos (fun j _ ↦ hy_pos j) ⟨i₀, Finset.mem_univ i₀⟩
  let p : ℝ := pref.consumptionExp
  have hterm_le : ∀ k : Fin N, y i₀ * (y k) ^ p ≤ (y i₀) ^ p * y k := by
    intro k
    by_cases hp0 : p ≤ 0
    · have hpow : (y k) ^ p ≤ (y i₀) ^ p :=
        Real.rpow_le_rpow_of_nonpos (hy_pos i₀) (hmin k) hp0
      calc y i₀ * (y k) ^ p ≤ y i₀ * (y i₀) ^ p :=
            mul_le_mul_of_nonneg_left hpow (hy_pos i₀).le
        _ = (y i₀) ^ p * y i₀ := mul_comm _ _
        _ ≤ (y i₀) ^ p * y k :=
            mul_le_mul_of_nonneg_left (hmin k) (Real.rpow_nonneg (hy_pos i₀).le _)
    · push Not at hp0
      have hpm1 : p - 1 ≤ 0 := sub_nonpos.mpr pref.consumptionExp_lt_one.le
      have hpow1 : (y k) ^ (p - 1) ≤ (y i₀) ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos (hy_pos i₀) (hmin k) hpm1
      have hsplit_k : (y k) ^ p = (y k) ^ (p - 1) * y k := by
        rw [← Real.rpow_add_one (hy_pos k).ne', sub_add_cancel]
      have hsplit_i : (y i₀) ^ p = (y i₀) ^ (p - 1) * y i₀ := by
        rw [← Real.rpow_add_one (hy_pos i₀).ne', sub_add_cancel]
      calc y i₀ * (y k) ^ p = y i₀ * ((y k) ^ (p - 1) * y k) := by rw [hsplit_k]
        _ = (y k) ^ (p - 1) * (y i₀ * y k) := by ring
        _ ≤ (y i₀) ^ (p - 1) * (y i₀ * y k) :=
            mul_le_mul_of_nonneg_right hpow1 (mul_nonneg (hy_pos i₀).le (hy_pos k).le)
        _ = ((y i₀) ^ (p - 1) * y i₀) * y k := by ring
        _ = (y i₀) ^ p * y k := by rw [hsplit_i]
  have hsum_le : y i₀ * ∑ k : Fin N, (y k) ^ p ≤ (y i₀) ^ p * ∑ k : Fin N, y k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hterm_le k
  have hα_ge_one : 1 ≤ pref.alpha⁻¹ := (one_le_inv₀ pref.alpha_pos).mpr pref.alpha_lt_one.le
  have hinner : 0 ≤ pref.alpha⁻¹ * (y i₀) ^ p * (∑ j : Fin N, y j) -
      y i₀ * ∑ k : Fin N, (y k) ^ p := by
    have h1 : (y i₀) ^ p * (∑ j : Fin N, y j) ≤ pref.alpha⁻¹ * (y i₀) ^ p * (∑ j : Fin N, y j) := by
      have hnonneg : 0 ≤ (y i₀) ^ p * (∑ j : Fin N, y j) :=
        mul_nonneg (Real.rpow_nonneg (hy_pos i₀).le _) hS_pos.le
      nlinarith
    linarith
  exact mul_nonneg (mul_nonneg pref.one_sub_gamma_pos.le (Real.rpow_nonneg hS_pos.le _)) hinner

/-- **Uniform positive a priori bounds (`Appendix C, Step 2`)**: for every `t₀ ≤ T` and every
positive solution `θ` of the equilibrium ODE eq. (4.11) on `[t₀, T]`,
`equilibriumOdeLowerBound hN mkt pref ≤ θ s i ≤ equilibriumOdeUpperBound hN mkt pref`
for all `s ∈ [t₀, T]` and `i : Fin N`. -/
theorem equilibriumOde_apriori_bounds {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) {t₀ : ℝ≥0} (ht₀ : t₀ ≤ mkt.T) {θ : ℝ → Fin N → ℝ}
    (hθ : IsEquilibriumOdeSol mkt pref t₀ θ) {s : ℝ}
    (hs : s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ)) (i : Fin N) :
    equilibriumOdeLowerBound hN mkt pref ≤ θ s i ∧
      θ s i ≤ equilibriumOdeUpperBound hN mkt pref := by
  have ht₀T : (t₀ : ℝ) ≤ (mkt.T : ℝ) := NNReal.coe_le_coe.mpr ht₀
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ pref.rho ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let r₀ : ℝ := equilibriumBaseRate mkt pref i₀
  let a₀ : ℝ := (1 - pref.gamma) * r₀
  let y_low : ℝ → ℝ := fun r ↦ Real.exp (a₀ * ((mkt.T : ℝ) - r))
  have hlower_i₀ : ∀ r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), y_low r ≤ θ r i₀ := by
    intro r hr
    let u : ℝ → ℝ := fun x ↦ y_low x - θ x i₀
    have hu_cont : ContinuousOn u (Icc (t₀ : ℝ) (mkt.T : ℝ)) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.sub
        ((continuous_apply i₀).comp_continuousOn hθ.1)
    have hu_deriv : ∀ x ∈ Icc (t₀ : ℝ) (mkt.T : ℝ),
        HasDerivAt u
          (-a₀ * u x +
            (1 - pref.gamma) * (∑ j : Fin N, θ x j) ^ (1 / (pref.alpha - 1)) *
              (pref.alpha⁻¹ * (θ x i₀) ^ pref.consumptionExp * (∑ j : Fin N, θ x j) -
                θ x i₀ * ∑ k : Fin N, (θ x k) ^ pref.consumptionExp)) x := by
      intro x hx
      have hdy : HasDerivAt y_low (-a₀ * y_low x) x := by
        have h1 : HasDerivAt (fun z ↦ a₀ * ((mkt.T : ℝ) - z)) (-a₀) x := by
          simpa using ((hasDerivAt_const x (mkt.T : ℝ)).sub (hasDerivAt_id x)).const_mul a₀
        simpa [y_low, mul_comm] using h1.exp
      have hdθ := hasDerivAt_coord (hθ.2.2.2 x hx) i₀
      refine (hdy.sub hdθ).congr_deriv ?_
      have hS_pos : 0 < ∑ j : Fin N, θ x j :=
        Finset.sum_pos (fun j _ ↦ hθ.2.2.1 x hx j) ⟨i₀, Finset.mem_univ i₀⟩
      have hpow_rel : (∑ j : Fin N, θ x j) ^ (pref.alpha / (pref.alpha - 1)) =
          (∑ j : Fin N, θ x j) ^ (1 / (pref.alpha - 1)) * (∑ j : Fin N, θ x j) := by
        conv_lhs => rw [show pref.alpha / (pref.alpha - 1) = 1 / (pref.alpha - 1) + 1 by
          have hα1 : pref.alpha - 1 ≠ 0 := sub_ne_zero.mpr pref.alpha_lt_one.ne
          field_simp; ring]
        rw [Real.rpow_add hS_pos, Real.rpow_one]
      dsimp only [equilibriumOdeRhs, u, a₀, r₀, equilibriumBaseRate]
      rw [hpow_rel]
      have hα_ne : pref.alpha ≠ 0 := pref.alpha_pos.ne'
      field_simp
      ring
    have hle0 := nonpos_of_deriv_ge_neg_mul_backward ht₀T (abs_nonneg a₀) hu_cont
      (fun x hx ↦ (hu_deriv x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      (fun x hx hu_nonneg ↦ ?_)
      (by simp [u, y_low, hθ.2.1])
      r hr
    · linarith
    · have hxI : x ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := Ioo_subset_Icc_self hx
      rw [(hu_deriv x hxI).deriv]
      have hF_nonneg := nonlinear_residual_nonneg_of_min pref (hθ.2.2.1 x hxI) fun k ↦
        equilibriumOde_antitone_rho hθ (hi₀_max k (Finset.mem_univ k)) hxI
      have h1 : -(|a₀| * u x) ≤ -a₀ * u x := by
        have hle_a : a₀ ≤ |a₀| := le_abs_self a₀
        nlinarith
      calc -(|a₀| * u x) ≤ -a₀ * u x := h1
        _ = -a₀ * u x + 0 := by ring
        _ ≤ -a₀ * u x +
            (1 - pref.gamma) * (∑ j : Fin N, θ x j) ^ (1 / (pref.alpha - 1)) *
              (pref.alpha⁻¹ * (θ x i₀) ^ pref.consumptionExp * (∑ j : Fin N, θ x j) -
                θ x i₀ * ∑ k : Fin N, (θ x k) ^ pref.consumptionExp) :=
            add_le_add_right hF_nonneg (-a₀ * u x)
  have hlower_all : ∀ r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ), ∀ j : Fin N,
      equilibriumOdeLowerBound hN mkt pref ≤ θ r j := by
    intro r hr j
    have hj_ge_i₀ := equilibriumOde_antitone_rho hθ (hi₀_max j (Finset.mem_univ j)) hr
    have hlow_le : equilibriumOdeLowerBound hN mkt pref ≤ y_low r := by
      unfold equilibriumOdeLowerBound
      dsimp only [y_low, a₀, r₀]
      refine Real.exp_le_exp.mpr ?_
      have hrmax : |equilibriumBaseRate mkt pref i₀| ≤
          Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
            fun k ↦ |equilibriumBaseRate mkt pref k| :=
        Finset.le_sup' (fun k ↦ |equilibriumBaseRate mkt pref k|) (Finset.mem_univ i₀)
      have h1γ : 0 ≤ 1 - pref.gamma := pref.one_sub_gamma_pos.le
      have hTr : 0 ≤ (mkt.T : ℝ) - r := sub_nonneg.mpr hr.2
      have hTr_le : (mkt.T : ℝ) - r ≤ (mkt.T : ℝ) := by linarith [t₀.coe_nonneg.trans hr.1]
      have hrmax_nonneg : 0 ≤ Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          fun k ↦ |equilibriumBaseRate mkt pref k| :=
        le_trans (abs_nonneg _) hrmax
      calc -((1 - pref.gamma) *
              (Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
                fun k ↦ |equilibriumBaseRate mkt pref k|) * (mkt.T : ℝ))
          ≤ -((1 - pref.gamma) *
              (Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
                fun k ↦ |equilibriumBaseRate mkt pref k|) * ((mkt.T : ℝ) - r)) :=
            neg_le_neg (mul_le_mul_of_nonneg_left hTr_le (mul_nonneg h1γ hrmax_nonneg))
        _ ≤ -((1 - pref.gamma) * |equilibriumBaseRate mkt pref i₀| * ((mkt.T : ℝ) - r)) :=
            neg_le_neg (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrmax h1γ) hTr)
        _ ≤ (1 - pref.gamma) * equilibriumBaseRate mkt pref i₀ * ((mkt.T : ℝ) - r) := by
            have habs : -|equilibriumBaseRate mkt pref i₀| ≤ equilibriumBaseRate mkt pref i₀ :=
              neg_abs_le _
            calc -((1 - pref.gamma) * |equilibriumBaseRate mkt pref i₀| * ((mkt.T : ℝ) - r))
                = (1 - pref.gamma) * (-|equilibriumBaseRate mkt pref i₀|) * ((mkt.T : ℝ) - r) := by
                  ring
              _ ≤ (1 - pref.gamma) * equilibriumBaseRate mkt pref i₀ * ((mkt.T : ℝ) - r) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs h1γ) hTr
    exact hlow_le.trans ((hlower_i₀ r hr).trans hj_ge_i₀)
  refine ⟨hlower_all s hs i, ?_⟩
  -- Upper bound via linear upper barrier `y_upper` and `nonpos_of_deriv_ge_neg_mul_backward`.
  let δ₀ : ℝ := equilibriumOdeLowerBound hN mkt pref
  obtain ⟨hδ₀_pos, hδ₀_le_one⟩ := equilibriumOdeLowerBound_pos_and_le_one hN mkt pref
  let p : ℝ := pref.consumptionExp
  let q_sum : ℝ := pref.alpha / (pref.alpha - 1)
  let r_max : ℝ := Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    fun k ↦ |equilibriumBaseRate mkt pref k|
  let C_nl : ℝ := pref.alpha⁻¹ * (1 - pref.gamma) * δ₀ ^ q_sum * (max (δ₀ ^ p) 1 + 1)
  let K_rate : ℝ := (1 - pref.gamma) * r_max + C_nl
  let y_up : ℝ → ℝ :=
    fun r ↦ (1 + C_nl * ((mkt.T : ℝ) - r)) * Real.exp (K_rate * ((mkt.T : ℝ) - r))
  have hCnl0 : 0 ≤ C_nl := by
    have h1 : 0 ≤ pref.alpha⁻¹ := inv_nonneg.mpr pref.alpha_pos.le
    have h2 : 0 ≤ 1 - pref.gamma := pref.one_sub_gamma_pos.le
    have h3 : 0 ≤ δ₀ ^ q_sum := Real.rpow_nonneg hδ₀_pos.le _
    positivity
  have hK0 : 0 ≤ K_rate := by
    have h1 : 0 ≤ 1 - pref.gamma := pref.one_sub_gamma_pos.le
    have hr : 0 ≤ r_max := le_trans (abs_nonneg _)
      (Finset.le_sup' (fun k ↦ |equilibriumBaseRate mkt pref k|) (Finset.mem_univ ⟨0, hN⟩))
    positivity
  let u : ℝ → ℝ := fun r ↦ θ r i - y_up r
  have hu_cont : ContinuousOn u (Icc (t₀ : ℝ) (mkt.T : ℝ)) :=
    ((continuous_apply i).comp_continuousOn hθ.1).sub
      ((continuousOn_const.add
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn)
  have hu_deriv : ∀ r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ),
      HasDerivAt u
        (equilibriumOdeRhs mkt pref (θ r) i + K_rate * y_up r +
          C_nl * Real.exp (K_rate * ((mkt.T : ℝ) - r))) r := by
    intro r hr
    have hdθ := hasDerivAt_coord (hθ.2.2.2 r hr) i
    have hdy : HasDerivAt y_up
        (-C_nl * Real.exp (K_rate * ((mkt.T : ℝ) - r)) - K_rate * y_up r) r := by
      have hf₁ : HasDerivAt (fun z ↦ 1 + C_nl * ((mkt.T : ℝ) - z)) (-C_nl) r := by
        simpa using
          (((hasDerivAt_const r (mkt.T : ℝ)).sub (hasDerivAt_id r)).const_mul C_nl).const_add 1
      have hf₂ : HasDerivAt (fun z ↦ Real.exp (K_rate * ((mkt.T : ℝ) - z)))
          (-K_rate * Real.exp (K_rate * ((mkt.T : ℝ) - r))) r := by
        have h1 : HasDerivAt (fun z ↦ K_rate * ((mkt.T : ℝ) - z)) (-K_rate) r := by
          simpa using ((hasDerivAt_const r (mkt.T : ℝ)).sub (hasDerivAt_id r)).const_mul K_rate
        simpa [mul_comm] using h1.exp
      refine (hf₁.mul hf₂).congr_deriv ?_
      dsimp only [y_up]
      ring
    refine (hdθ.sub hdy).congr_deriv ?_
    ring
  have hle_up := nonpos_of_deriv_ge_neg_mul_backward ht₀T hK0 hu_cont
    (fun r hr ↦ (hu_deriv r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt)
    (fun r hr hu_nonneg ↦ ?_)
    (by
      dsimp only [u, y_up]
      rw [hθ.2.1, sub_self, mul_zero, add_zero, mul_zero, Real.exp_zero, mul_one, sub_self])
    s hs
  · have hTr : (mkt.T : ℝ) - s ≤ (mkt.T : ℝ) := by linarith [t₀.coe_nonneg.trans hs.1]
    have hyup_le : y_up s ≤ equilibriumOdeUpperBound hN mkt pref := by
      dsimp only [y_up, equilibriumOdeUpperBound, K_rate, C_nl, r_max, δ₀, p, q_sum]
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le ?_
      · nlinarith
      · nlinarith [mkt.T.coe_nonneg]
    linarith
  · have hrI : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := Ioo_subset_Icc_self hr
    rw [(hu_deriv r hrI).deriv]
    have hθi_ge : δ₀ ≤ θ r i := hlower_all r hrI i
    have hS_ge : δ₀ ≤ ∑ j : Fin N, θ r j := by
      calc δ₀ ≤ θ r i := hθi_ge
        _ ≤ ∑ j : Fin N, θ r j := Finset.single_le_sum (fun j _ ↦ (hθ.2.2.1 r hrI j).le)
            (Finset.mem_univ i)
    have hq_nonpos : q_sum ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos pref.alpha_pos.le (sub_nonpos.mpr pref.alpha_lt_one.le)
    have hSq_le : (∑ j : Fin N, θ r j) ^ q_sum ≤ δ₀ ^ q_sum :=
      Real.rpow_le_rpow_of_nonpos hδ₀_pos hS_ge hq_nonpos
    have hθp_le : (θ r i) ^ p ≤ (max (δ₀ ^ p) 1 + 1) * θ r i + (max (δ₀ ^ p) 1 + 1) := by
      have hcoeff_nonneg : 0 ≤ max (δ₀ ^ p) 1 + 1 :=
        add_nonneg (le_trans zero_le_one (le_max_right _ _)) zero_le_one
      by_cases hp0 : p ≤ 0
      · have h1 : (θ r i) ^ p ≤ δ₀ ^ p := Real.rpow_le_rpow_of_nonpos hδ₀_pos hθi_ge hp0
        have h2 : δ₀ ^ p ≤ max (δ₀ ^ p) 1 := le_max_left _ _
        have h3 : 0 ≤ (max (δ₀ ^ p) 1 + 1) * θ r i :=
          mul_nonneg hcoeff_nonneg (hθ.2.2.1 r hrI i).le
        linarith
      · push Not at hp0
        by_cases hθ1 : θ r i ≤ 1
        · have h1 : (θ r i) ^ p ≤ 1 := Real.rpow_le_one (hθ.2.2.1 r hrI i).le hθ1 hp0.le
          have h2 : (1 : ℝ) ≤ max (δ₀ ^ p) 1 := le_max_right _ _
          have h3 : 0 ≤ (max (δ₀ ^ p) 1 + 1) * θ r i :=
            mul_nonneg hcoeff_nonneg (hθ.2.2.1 r hrI i).le
          linarith
        · push Not at hθ1
          have h1 : (θ r i) ^ p ≤ θ r i :=
            Real.rpow_le_self_of_one_le hθ1.le pref.consumptionExp_lt_one.le
          have h2 : (1 : ℝ) ≤ max (δ₀ ^ p) 1 + 1 := by linarith [le_max_right (δ₀ ^ p) 1]
          nlinarith
    have hnl_le : pref.alpha⁻¹ * (1 - pref.gamma) * (θ r i) ^ p *
        (∑ j : Fin N, θ r j) ^ q_sum ≤ C_nl * θ r i + C_nl := by
      have hcoeff : 0 ≤ pref.alpha⁻¹ * (1 - pref.gamma) * δ₀ ^ q_sum :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr pref.alpha_pos.le) pref.one_sub_gamma_pos.le)
          (Real.rpow_nonneg hδ₀_pos.le _)
      calc pref.alpha⁻¹ * (1 - pref.gamma) * (θ r i) ^ p * (∑ j : Fin N, θ r j) ^ q_sum
          ≤ pref.alpha⁻¹ * (1 - pref.gamma) * (θ r i) ^ p * δ₀ ^ q_sum :=
            mul_le_mul_of_nonneg_left hSq_le
              (mul_nonneg (mul_nonneg (inv_nonneg.mpr pref.alpha_pos.le) pref.one_sub_gamma_pos.le)
                (Real.rpow_nonneg (hθ.2.2.1 r hrI i).le _))
        _ = (pref.alpha⁻¹ * (1 - pref.gamma) * δ₀ ^ q_sum) * (θ r i) ^ p := by ring
        _ ≤ (pref.alpha⁻¹ * (1 - pref.gamma) * δ₀ ^ q_sum) *
              ((max (δ₀ ^ p) 1 + 1) * θ r i + (max (δ₀ ^ p) 1 + 1)) :=
            mul_le_mul_of_nonneg_left hθp_le hcoeff
        _ = C_nl * θ r i + C_nl := by dsimp only [C_nl]; ring
    have hcons_nonneg : 0 ≤ (1 - pref.gamma) * θ r i *
        ((∑ j : Fin N, θ r j) ^ (1 / (pref.alpha - 1)) *
          ∑ k : Fin N, (θ r k) ^ pref.consumptionExp) := by
      have hS_pos : 0 < ∑ j : Fin N, θ r j :=
        Finset.sum_pos (fun j _ ↦ hθ.2.2.1 r hrI j) ⟨i, Finset.mem_univ i⟩
      have h1 : 0 ≤ 1 - pref.gamma := pref.one_sub_gamma_pos.le
      have h2 : 0 ≤ θ r i := (hθ.2.2.1 r hrI i).le
      have h3 : 0 ≤ (∑ j : Fin N, θ r j) ^ (1 / (pref.alpha - 1)) := Real.rpow_nonneg hS_pos.le _
      have h4 : 0 ≤ ∑ k : Fin N, (θ r k) ^ pref.consumptionExp :=
        Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hθ.2.2.1 r hrI k).le _
      positivity
    have hlin_bound : -(((1 - pref.gamma) * r_max) * θ r i) ≤
        -((1 - pref.gamma) * equilibriumBaseRate mkt pref i * θ r i) := by
      have hri : equilibriumBaseRate mkt pref i ≤ r_max :=
        (le_abs_self _).trans (Finset.le_sup' (fun k ↦ |equilibriumBaseRate mkt pref k|)
          (Finset.mem_univ i))
      have hmul : (1 - pref.gamma) * equilibriumBaseRate mkt pref i * θ r i ≤
          ((1 - pref.gamma) * r_max) * θ r i :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hri pref.one_sub_gamma_pos.le)
          (hθ.2.2.1 r hrI i).le
      linarith
    have hrhs_ge : -(K_rate * θ r i + C_nl) ≤ equilibriumOdeRhs mkt pref (θ r) i := by
      have heq_rhs : equilibriumOdeRhs mkt pref (θ r) i =
          -((1 - pref.gamma) * equilibriumBaseRate mkt pref i * θ r i) +
            (1 - pref.gamma) * θ r i *
              ((∑ j : Fin N, θ r j) ^ (1 / (pref.alpha - 1)) *
                ∑ k : Fin N, (θ r k) ^ pref.consumptionExp) -
            pref.alpha⁻¹ * (1 - pref.gamma) * (θ r i) ^ p *
              (∑ j : Fin N, θ r j) ^ q_sum := by
        dsimp only [equilibriumOdeRhs, equilibriumBaseRate, p, q_sum]
        have hα_ne : pref.alpha ≠ 0 := pref.alpha_pos.ne'
        field_simp
        ring
      have hdist : K_rate * θ r i + C_nl =
          ((1 - pref.gamma) * r_max) * θ r i + (C_nl * θ r i + C_nl) := by
        dsimp only [K_rate]
        ring
      rw [heq_rhs, hdist]
      set T1 := -((1 - pref.gamma) * equilibriumBaseRate mkt pref i * θ r i)
      set T2 := (1 - pref.gamma) * θ r i *
        ((∑ j : Fin N, θ r j) ^ (1 / (pref.alpha - 1)) *
          ∑ k : Fin N, (θ r k) ^ pref.consumptionExp)
      set T3 := pref.alpha⁻¹ * (1 - pref.gamma) * (θ r i) ^ p * (∑ j : Fin N, θ r j) ^ q_sum
      set B1 := ((1 - pref.gamma) * r_max) * θ r i
      set B3 := C_nl * θ r i + C_nl
      have h1' : -B1 ≤ T1 := hlin_bound
      have h2' : 0 ≤ T2 := hcons_nonneg
      have h3' : T3 ≤ B3 := hnl_le
      linarith
    have hθ_eq : θ r i = u r + y_up r := by dsimp only [u]; ring
    have hdist2 : -(K_rate * (u r + y_up r) + C_nl) =
        -(K_rate * u r) - K_rate * y_up r - C_nl := by ring
    rw [hθ_eq, hdist2] at hrhs_ge
    have hexp_ge : C_nl ≤ C_nl * Real.exp (K_rate * ((mkt.T : ℝ) - r)) :=
      le_mul_of_one_le_right hCnl0 (Real.one_le_exp (mul_nonneg hK0 (sub_nonneg.mpr hrI.2)))
    calc -(K_rate * u r) ≤
          -(K_rate * u r) - C_nl + C_nl * Real.exp (K_rate * ((mkt.T : ℝ) - r)) := by linarith
      _ = -(K_rate * u r) - K_rate * y_up r - C_nl + K_rate * y_up r +
            C_nl * Real.exp (K_rate * ((mkt.T : ℝ) - r)) := by ring
      _ ≤ equilibriumOdeRhs mkt pref (θ r) i + K_rate * y_up r +
            C_nl * Real.exp (K_rate * ((mkt.T : ℝ) - r)) := by gcongr

/-- **Sharp lower bound `θ_i(s) ≥ 1` (`Appendix C, Step 2`)**: when
`max_i ρ_i ≤ α ν + α (μ - ν)^2 / (2 γ σ^2)`, every positive solution of eq. (4.11) on
`[t₀, T]` satisfies `1 ≤ θ_i(s)` for all `s ∈ [t₀, T]` and `i : Fin N`. -/
theorem equilibriumOde_ge_one_of_sharp_bound {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N)
    (hsharp : ∀ i : Fin N, pref.rho i ≤ pref.alpha * mkt.nu +
      pref.alpha * (mkt.mu - mkt.nu) ^ 2 / (2 * pref.gamma * mkt.sigma ^ 2))
    {t₀ : ℝ≥0} (ht₀ : t₀ ≤ mkt.T) {θ : ℝ → Fin N → ℝ}
    (hθ : IsEquilibriumOdeSol mkt pref t₀ θ) {s : ℝ}
    (hs : s ∈ Icc (t₀ : ℝ) (mkt.T : ℝ)) (i : Fin N) :
    1 ≤ θ s i := by
  have ht₀T : (t₀ : ℝ) ≤ (mkt.T : ℝ) := NNReal.coe_le_coe.mpr ht₀
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ pref.rho ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hr₀_nonneg : 0 ≤ equilibriumBaseRate mkt pref i₀ := by
    unfold equilibriumBaseRate
    have h1 := hsharp i₀
    have hα_ne : pref.alpha ≠ 0 := pref.alpha_pos.ne'
    have hdiv : pref.rho i₀ / pref.alpha ≤
        mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * pref.gamma * mkt.sigma ^ 2) := by
      rw [div_le_iff₀ pref.alpha_pos]
      have heq : (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * pref.gamma * mkt.sigma ^ 2)) *
          pref.alpha =
          pref.alpha * mkt.nu +
            pref.alpha * (mkt.mu - mkt.nu) ^ 2 / (2 * pref.gamma * mkt.sigma ^ 2) := by ring
      linarith
    linarith
  let a₀ : ℝ := (1 - pref.gamma) * equilibriumBaseRate mkt pref i₀
  have ha₀_nonneg : 0 ≤ a₀ := mul_nonneg pref.one_sub_gamma_pos.le hr₀_nonneg
  let u : ℝ → ℝ := fun r ↦ 1 - θ r i₀
  have hu_cont : ContinuousOn u (Icc (t₀ : ℝ) (mkt.T : ℝ)) :=
    continuousOn_const.sub ((continuous_apply i₀).comp_continuousOn hθ.1)
  have hu_deriv : ∀ r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ),
      HasDerivAt u
        (a₀ * (1 - u r) +
          (1 - pref.gamma) * (∑ j : Fin N, θ r j) ^ (1 / (pref.alpha - 1)) *
            (pref.alpha⁻¹ * (θ r i₀) ^ pref.consumptionExp * (∑ j : Fin N, θ r j) -
              θ r i₀ * ∑ k : Fin N, (θ r k) ^ pref.consumptionExp)) r := by
    intro r hr
    have hdθ := hasDerivAt_coord (hθ.2.2.2 r hr) i₀
    refine ((hasDerivAt_const r (1 : ℝ)).sub hdθ).congr_deriv ?_
    have hS_pos : 0 < ∑ j : Fin N, θ r j :=
      Finset.sum_pos (fun j _ ↦ hθ.2.2.1 r hr j) ⟨i₀, Finset.mem_univ i₀⟩
    have hpow_rel : (∑ j : Fin N, θ r j) ^ (pref.alpha / (pref.alpha - 1)) =
        (∑ j : Fin N, θ r j) ^ (1 / (pref.alpha - 1)) * (∑ j : Fin N, θ r j) := by
      have h1 : (∑ j : Fin N, θ r j) = (∑ j : Fin N, θ r j) ^ (1 : ℝ) := (Real.rpow_one _).symm
      conv_lhs => rw [show pref.alpha / (pref.alpha - 1) = 1 / (pref.alpha - 1) + 1 by
        have hα1 : pref.alpha - 1 ≠ 0 := sub_ne_zero.mpr pref.alpha_lt_one.ne
        field_simp; ring]
      rw [Real.rpow_add hS_pos, ← h1]
    dsimp only [equilibriumOdeRhs, u, a₀, equilibriumBaseRate]
    rw [hpow_rel]
    have hα_ne : pref.alpha ≠ 0 := pref.alpha_pos.ne'
    field_simp
    ring_nf
  have hle0 := nonpos_of_deriv_ge_neg_mul_backward ht₀T (le_refl (0 : ℝ)) hu_cont
    (fun r hr ↦ (hu_deriv r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt)
    (fun r hr hu_nonneg ↦ ?_)
    (by simp [u, hθ.2.1])
    s hs
  · have hi₀_le_i := equilibriumOde_antitone_rho hθ (hi₀_max i (Finset.mem_univ i)) hs
    linarith
  · have hrI : r ∈ Icc (t₀ : ℝ) (mkt.T : ℝ) := Ioo_subset_Icc_self hr
    rw [(hu_deriv r hrI).deriv]
    have hF_nonneg := nonlinear_residual_nonneg_of_min pref (hθ.2.2.1 r hrI) fun k ↦
      equilibriumOde_antitone_rho hθ (hi₀_max k (Finset.mem_univ k)) hrI
    have hθ_nonneg : 0 ≤ 1 - u r := by dsimp only [u]; linarith [(hθ.2.2.1 r hrI i₀).le]
    nlinarith

/-! ### 4. Global Existence and Uniqueness (`Theorem 4.5`) -/

/-- Componentwise box clamp `y ↦ (min (max (y i) δ) κ)_i` onto `[δ, κ]^N`. -/
private def clampBox {N : ℕ} (δ κ : ℝ) (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  min (max (y i) δ) κ

/-- Non-expansiveness of `clampBox δ κ` in the sup-norm on `Fin N → ℝ` when `δ ≤ κ`. -/
private lemma norm_clampBox_sub_le {N : ℕ} {δ κ : ℝ} (_hδκ : δ ≤ κ) (y₁ y₂ : Fin N → ℝ) :
    ‖clampBox δ κ y₁ - clampBox δ κ y₂‖ ≤ ‖y₁ - y₂‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have h1 : |max (y₁ i) δ - max (y₂ i) δ| ≤ |y₁ i - y₂ i| := by
    rcases le_total (y₁ i) δ with h1 | h1 <;> rcases le_total (y₂ i) δ with h2 | h2
    · simp [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2, abs_of_nonpos (sub_nonpos.mpr h2), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr (h1.trans h2)), neg_sub]; linarith
    · rw [max_eq_left h1, max_eq_right h2, abs_of_nonneg (sub_nonneg.mpr h1),
        abs_of_nonneg (sub_nonneg.mpr (h2.trans h1))]; linarith
    · simp [max_eq_left h1, max_eq_left h2]
  have h2 : |min (max (y₁ i) δ) κ - min (max (y₂ i) δ) κ| ≤ |max (y₁ i) δ - max (y₂ i) δ| := by
    set a := max (y₁ i) δ
    set b := max (y₂ i) δ
    rcases le_total a κ with ha | ha <;> rcases le_total b κ with hb | hb
    · simp [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (sub_nonpos.mpr ha), neg_sub,
        abs_of_nonpos (sub_nonpos.mpr (ha.trans hb)), neg_sub]; linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (sub_nonneg.mpr hb),
        abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
    · simp [min_eq_right ha, min_eq_right hb]
  exact h2.trans (h1.trans ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (y₁ - y₂) i)))

/-- Global Lipschitz bound for `y ↦ equilibriumOdeRhs mkt pref (clampBox δ κ y)` on `Fin N → ℝ`
when `0 < δ ≤ κ` and `0 < N`. -/
private lemma exists_lipschitz_trunc_equilibriumOdeRhs {N : ℕ} (hN : 0 < N)
    (mkt : MarketParams) (pref : CoalitionParams N) {δ κ : ℝ} (hδ : 0 < δ) (hδκ : δ ≤ κ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y₁ y₂ : Fin N → ℝ,
      ‖equilibriumOdeRhs mkt pref (clampBox δ κ y₁) -
        equilibriumOdeRhs mkt pref (clampBox δ κ y₂)‖ ≤ L * ‖y₁ - y₂‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let p : ℝ := pref.consumptionExp
  let q₁ : ℝ := 1 / (pref.alpha - 1)
  let q₂ : ℝ := pref.alpha / (pref.alpha - 1)
  have hp_le : p ≤ 1 := pref.consumptionExp_lt_one.le
  have hq₁_le : q₁ ≤ 1 :=
    (div_nonpos_of_nonneg_of_nonpos zero_le_one (sub_nonpos.mpr pref.alpha_lt_one.le)).trans
      zero_le_one
  have hq₂_le : q₂ ≤ 1 :=
    (div_nonpos_of_nonneg_of_nonpos pref.alpha_pos.le (sub_nonpos.mpr pref.alpha_lt_one.le)).trans
      zero_le_one
  let Lp : ℝ := |p| * δ ^ (p - 1)
  let Lq₁ : ℝ := |q₁| * (N : ℝ) * ((N : ℝ) * δ) ^ (q₁ - 1)
  let Lq₂ : ℝ := |q₂| * (N : ℝ) * ((N : ℝ) * δ) ^ (q₂ - 1)
  let Mp : ℝ := max (δ ^ p) (κ ^ p)
  let Mq₁ : ℝ := ((N : ℝ) * δ) ^ q₁
  let Mq₂ : ℝ := ((N : ℝ) * δ) ^ q₂
  let r_max : ℝ := Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    fun i ↦ |equilibriumBaseRate mkt pref i|
  let L : ℝ := (1 - pref.gamma) * r_max +
    (1 - pref.gamma) * (Mq₁ * ((N : ℝ) * Mp) + κ * (Lq₁ * ((N : ℝ) * Mp) + Mq₁ * ((N : ℝ) * Lp))) +
    pref.alpha⁻¹ * (1 - pref.gamma) * (Lp * Mq₂ + Mp * Lq₂)
  have hLp0 : 0 ≤ Lp := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hδ.le _)
  have hLq₁0 : 0 ≤ Lq₁ := mul_nonneg (mul_nonneg (abs_nonneg _) hNpos.le)
    (Real.rpow_nonneg (mul_nonneg hNpos.le hδ.le) _)
  have hLq₂0 : 0 ≤ Lq₂ := mul_nonneg (mul_nonneg (abs_nonneg _) hNpos.le)
    (Real.rpow_nonneg (mul_nonneg hNpos.le hδ.le) _)
  have hMp0 : 0 ≤ Mp := le_trans (Real.rpow_nonneg hδ.le _) (le_max_left _ _)
  have hMq₁0 : 0 ≤ Mq₁ := Real.rpow_nonneg (mul_nonneg hNpos.le hδ.le) _
  have hMq₂0 : 0 ≤ Mq₂ := Real.rpow_nonneg (mul_nonneg hNpos.le hδ.le) _
  have hr0 : 0 ≤ r_max := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i ↦ |equilibriumBaseRate mkt pref i|) (Finset.mem_univ ⟨0, hN⟩))
  have hL0 : 0 ≤ L := by
    have := pref.one_sub_gamma_pos.le
    have := inv_nonneg.mpr pref.alpha_pos.le
    have hκ0 : 0 ≤ κ := (hδ.trans_le hδκ).le
    dsimp only [L]
    positivity
  refine ⟨L, hL0, fun y₁ y₂ ↦ ?_⟩
  let z₁ : Fin N → ℝ := clampBox δ κ y₁
  let z₂ : Fin N → ℝ := clampBox δ κ y₂
  have hz_mem (z : Fin N → ℝ) (hz : z = z₁ ∨ z = z₂) (k : Fin N) : δ ≤ z k ∧ z k ≤ κ := by
    rcases hz with rfl | rfl
    · exact ⟨le_min (le_max_right _ _) hδκ, min_le_right _ _⟩
    · exact ⟨le_min (le_max_right _ _) hδκ, min_le_right _ _⟩
  have hS_mem (z : Fin N → ℝ) (hz : z = z₁ ∨ z = z₂) : (N : ℝ) * δ ≤ ∑ j : Fin N, z j := by
    calc (N : ℝ) * δ = ∑ _ : Fin N, δ := by simp
      _ ≤ ∑ j : Fin N, z j := Finset.sum_le_sum fun j _ ↦ (hz_mem z hz j).1
  have hz_norm : ‖z₁ - z₂‖ ≤ ‖y₁ - y₂‖ := norm_clampBox_sub_le hδκ y₁ y₂
  have hdiff_i (k : Fin N) : |z₁ k - z₂ k| ≤ ‖y₁ - y₂‖ :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (z₁ - z₂) k)).trans hz_norm
  have hS_diff : |(∑ j : Fin N, z₁ j) - (∑ j : Fin N, z₂ j)| ≤ (N : ℝ) * ‖y₁ - y₂‖ := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : Fin N, (z₁ j - z₂ j)|
        ≤ ∑ j : Fin N, |z₁ j - z₂ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, ‖y₁ - y₂‖ := Finset.sum_le_sum fun j _ ↦ hdiff_i j
      _ = (N : ℝ) * ‖y₁ - y₂‖ := by simp
  have hpow_p_bdd (z : Fin N → ℝ) (hz : z = z₁ ∨ z = z₂) (k : Fin N) : (z k) ^ p ≤ Mp := by
    by_cases hp0 : p ≤ 0
    · exact (Real.rpow_le_rpow_of_nonpos hδ (hz_mem z hz k).1 hp0).trans (le_max_left _ _)
    · push Not at hp0
      exact (Real.rpow_le_rpow (hδ.trans_le (hz_mem z hz k).1).le (hz_mem z hz k).2 hp0.le).trans
        (le_max_right _ _)
  have hpow_p_diff (k : Fin N) : |(z₁ k) ^ p - (z₂ k) ^ p| ≤ Lp * ‖y₁ - y₂‖ :=
    (rpow_lipschitz_on_Ici hδ hp_le (hz_mem z₁ (Or.inl rfl) k).1 (hz_mem z₂ (Or.inr rfl) k).1).trans
      (mul_le_mul_of_nonneg_left (hdiff_i k) hLp0)
  have hK_bdd (z : Fin N → ℝ) (hz : z = z₁ ∨ z = z₂) :
      ∑ k : Fin N, (z k) ^ p ≤ (N : ℝ) * Mp := by
    calc ∑ k : Fin N, (z k) ^ p ≤ ∑ _ : Fin N, Mp := Finset.sum_le_sum fun k _ ↦ hpow_p_bdd z hz k
      _ = (N : ℝ) * Mp := by simp
  have hK_diff :
      |(∑ k : Fin N, (z₁ k) ^ p) - (∑ k : Fin N, (z₂ k) ^ p)| ≤ (N : ℝ) * Lp * ‖y₁ - y₂‖ := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k : Fin N, ((z₁ k) ^ p - (z₂ k) ^ p)|
        ≤ ∑ k : Fin N, |(z₁ k) ^ p - (z₂ k) ^ p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, Lp * ‖y₁ - y₂‖ := Finset.sum_le_sum fun k _ ↦ hpow_p_diff k
      _ = (N : ℝ) * Lp * ‖y₁ - y₂‖ := by simp [mul_assoc]
  have hSq₁_bdd (z : Fin N → ℝ) (hz : z = z₁ ∨ z = z₂) : (∑ j : Fin N, z j) ^ q₁ ≤ Mq₁ :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hNpos hδ) (hS_mem z hz)
      (div_nonpos_of_nonneg_of_nonpos zero_le_one (sub_nonpos.mpr pref.alpha_lt_one.le))
  have hSq₂_bdd (z : Fin N → ℝ) (hz : z = z₁ ∨ z = z₂) : (∑ j : Fin N, z j) ^ q₂ ≤ Mq₂ :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hNpos hδ) (hS_mem z hz)
      (div_nonpos_of_nonneg_of_nonpos pref.alpha_pos.le (sub_nonpos.mpr pref.alpha_lt_one.le))
  have hSq₁_diff :
      |(∑ j : Fin N, z₁ j) ^ q₁ - (∑ j : Fin N, z₂ j) ^ q₁| ≤ Lq₁ * ‖y₁ - y₂‖ := by
    have h1 := rpow_lipschitz_on_Ici (mul_pos hNpos hδ) hq₁_le
      (hS_mem z₁ (Or.inl rfl)) (hS_mem z₂ (Or.inr rfl))
    calc |(∑ j : Fin N, z₁ j) ^ q₁ - (∑ j : Fin N, z₂ j) ^ q₁|
        ≤ (|q₁| * ((N : ℝ) * δ) ^ (q₁ - 1)) * |(∑ j : Fin N, z₁ j) - (∑ j : Fin N, z₂ j)| := h1
      _ ≤ (|q₁| * ((N : ℝ) * δ) ^ (q₁ - 1)) * ((N : ℝ) * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left hS_diff
            (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (mul_nonneg hNpos.le hδ.le) _))
      _ = Lq₁ * ‖y₁ - y₂‖ := by dsimp only [Lq₁]; ring
  have hSq₂_diff :
      |(∑ j : Fin N, z₁ j) ^ q₂ - (∑ j : Fin N, z₂ j) ^ q₂| ≤ Lq₂ * ‖y₁ - y₂‖ := by
    have h1 := rpow_lipschitz_on_Ici (mul_pos hNpos hδ) hq₂_le
      (hS_mem z₁ (Or.inl rfl)) (hS_mem z₂ (Or.inr rfl))
    calc |(∑ j : Fin N, z₁ j) ^ q₂ - (∑ j : Fin N, z₂ j) ^ q₂|
        ≤ (|q₂| * ((N : ℝ) * δ) ^ (q₂ - 1)) * |(∑ j : Fin N, z₁ j) - (∑ j : Fin N, z₂ j)| := h1
      _ ≤ (|q₂| * ((N : ℝ) * δ) ^ (q₂ - 1)) * ((N : ℝ) * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left hS_diff
            (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (mul_nonneg hNpos.le hδ.le) _))
      _ = Lq₂ * ‖y₁ - y₂‖ := by dsimp only [Lq₂]; ring
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL0 (norm_nonneg _))]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have h_decomp (z : Fin N → ℝ) : equilibriumOdeRhs mkt pref z i =
      -((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z i) +
        (1 - pref.gamma) * (z i * ((∑ j : Fin N, z j) ^ q₁ * ∑ k : Fin N, (z k) ^ p)) -
        pref.alpha⁻¹ * (1 - pref.gamma) * ((z i) ^ p * (∑ j : Fin N, z j) ^ q₂) := by
    dsimp only [equilibriumOdeRhs, equilibriumBaseRate, p, q₁, q₂]
    have hα_ne : pref.alpha ≠ 0 := pref.alpha_pos.ne'
    field_simp
    ring
  rw [h_decomp z₁, h_decomp z₂]
  set A₁ := (∑ j : Fin N, z₁ j) ^ q₁ * ∑ k : Fin N, (z₁ k) ^ p
  set A₂ := (∑ j : Fin N, z₂ j) ^ q₁ * ∑ k : Fin N, (z₂ k) ^ p
  have hA_diff : |A₁ - A₂| ≤ (Lq₁ * ((N : ℝ) * Mp) + Mq₁ * ((N : ℝ) * Lp)) * ‖y₁ - y₂‖ := by
    have hsplit : A₁ - A₂ =
        ((∑ j : Fin N, z₁ j) ^ q₁ - (∑ j : Fin N, z₂ j) ^ q₁) * (∑ k : Fin N, (z₁ k) ^ p) +
        (∑ j : Fin N, z₂ j) ^ q₁ * ((∑ k : Fin N, (z₁ k) ^ p) - (∑ k : Fin N, (z₂ k) ^ p)) := by
      dsimp only [A₁, A₂]; ring
    rw [hsplit]
    have hK₁_nonneg : 0 ≤ ∑ k : Fin N, (z₁ k) ^ p :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hδ.trans_le (hz_mem z₁ (Or.inl rfl) k).1).le _
    have hSq₂_nonneg : 0 ≤ (∑ j : Fin N, z₂ j) ^ q₁ :=
      Real.rpow_nonneg ((mul_pos hNpos hδ).trans_le (hS_mem z₂ (Or.inr rfl))).le _
    calc |((∑ j : Fin N, z₁ j) ^ q₁ - (∑ j : Fin N, z₂ j) ^ q₁) * (∑ k : Fin N, (z₁ k) ^ p) +
            (∑ j : Fin N, z₂ j) ^ q₁ * ((∑ k : Fin N, (z₁ k) ^ p) - (∑ k : Fin N, (z₂ k) ^ p))|
        ≤ |(∑ j : Fin N, z₁ j) ^ q₁ - (∑ j : Fin N, z₂ j) ^ q₁| * |∑ k : Fin N, (z₁ k) ^ p| +
            |(∑ j : Fin N, z₂ j) ^ q₁| * |(∑ k : Fin N, (z₁ k) ^ p) - (∑ k : Fin N, (z₂ k) ^ p)| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ (Lq₁ * ‖y₁ - y₂‖) * ((N : ℝ) * Mp) + Mq₁ * ((N : ℝ) * Lp * ‖y₁ - y₂‖) := by
          rw [abs_of_nonneg hK₁_nonneg, abs_of_nonneg hSq₂_nonneg]
          gcongr
          · exact hK_bdd z₁ (Or.inl rfl)
          · exact hSq₁_bdd z₂ (Or.inr rfl)
      _ = (Lq₁ * ((N : ℝ) * Mp) + Mq₁ * ((N : ℝ) * Lp)) * ‖y₁ - y₂‖ := by ring
  have hA₂_bdd : |A₂| ≤ Mq₁ * ((N : ℝ) * Mp) := by
    have hSq₂_nonneg : 0 ≤ (∑ j : Fin N, z₂ j) ^ q₁ :=
      Real.rpow_nonneg ((mul_pos hNpos hδ).trans_le (hS_mem z₂ (Or.inr rfl))).le _
    have hK₂_nonneg : 0 ≤ ∑ k : Fin N, (z₂ k) ^ p :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hδ.trans_le (hz_mem z₂ (Or.inr rfl) k).1).le _
    dsimp only [A₂]
    rw [abs_mul, abs_of_nonneg hSq₂_nonneg, abs_of_nonneg hK₂_nonneg]
    exact mul_le_mul (hSq₁_bdd z₂ (Or.inr rfl)) (hK_bdd z₂ (Or.inr rfl)) hK₂_nonneg hMq₁0
  have hT1 : |(-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₁ i)) -
      (-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₂ i))| ≤
      (1 - pref.gamma) * r_max * ‖y₁ - y₂‖ := by
    have heq : (-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₁ i)) -
        (-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₂ i)) =
        -((1 - pref.gamma) * equilibriumBaseRate mkt pref i * (z₁ i - z₂ i)) := by ring
    rw [heq, abs_neg, abs_mul, abs_mul, abs_of_nonneg pref.one_sub_gamma_pos.le]
    have hri : |equilibriumBaseRate mkt pref i| ≤ r_max :=
      Finset.le_sup' (fun k ↦ |equilibriumBaseRate mkt pref k|) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hri pref.one_sub_gamma_pos.le) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hdiff_i i) (mul_nonneg pref.one_sub_gamma_pos.le hr0))
  have hT2 : |(1 - pref.gamma) * (z₁ i * A₁) - (1 - pref.gamma) * (z₂ i * A₂)| ≤
      (1 - pref.gamma) *
        (Mq₁ * ((N : ℝ) * Mp) + κ * (Lq₁ * ((N : ℝ) * Mp) + Mq₁ * ((N : ℝ) * Lp))) *
        ‖y₁ - y₂‖ := by
    have heq : (1 - pref.gamma) * (z₁ i * A₁) - (1 - pref.gamma) * (z₂ i * A₂) =
        (1 - pref.gamma) * ((z₁ i - z₂ i) * A₂ + z₁ i * (A₁ - A₂)) := by ring
    rw [heq, abs_mul, abs_of_nonneg pref.one_sub_gamma_pos.le]
    have hinner : |(z₁ i - z₂ i) * A₂ + z₁ i * (A₁ - A₂)| ≤
        (Mq₁ * ((N : ℝ) * Mp) + κ * (Lq₁ * ((N : ℝ) * Mp) + Mq₁ * ((N : ℝ) * Lp))) *
          ‖y₁ - y₂‖ := by
      calc |(z₁ i - z₂ i) * A₂ + z₁ i * (A₁ - A₂)|
          ≤ |z₁ i - z₂ i| * |A₂| + |z₁ i| * |A₁ - A₂| :=
            (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le (abs_mul _ _).le)
        _ ≤ ‖y₁ - y₂‖ * (Mq₁ * ((N : ℝ) * Mp)) +
              κ * ((Lq₁ * ((N : ℝ) * Mp) + Mq₁ * ((N : ℝ) * Lp)) * ‖y₁ - y₂‖) := by
            rw [abs_of_nonneg (hδ.trans_le (hz_mem z₁ (Or.inl rfl) i).1).le]
            exact add_le_add
              (mul_le_mul (hdiff_i i) hA₂_bdd (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul (hz_mem z₁ (Or.inl rfl) i).2 hA_diff (abs_nonneg _) (hδ.trans_le hδκ).le)
        _ = (Mq₁ * ((N : ℝ) * Mp) + κ * (Lq₁ * ((N : ℝ) * Mp) + Mq₁ * ((N : ℝ) * Lp))) *
              ‖y₁ - y₂‖ := by ring
    exact (mul_le_mul_of_nonneg_left hinner pref.one_sub_gamma_pos.le).trans_eq (by ring)
  have hT3 : |pref.alpha⁻¹ * (1 - pref.gamma) * ((z₁ i) ^ p * (∑ j : Fin N, z₁ j) ^ q₂) -
      pref.alpha⁻¹ * (1 - pref.gamma) * ((z₂ i) ^ p * (∑ j : Fin N, z₂ j) ^ q₂)| ≤
      pref.alpha⁻¹ * (1 - pref.gamma) * (Lp * Mq₂ + Mp * Lq₂) * ‖y₁ - y₂‖ := by
    have heq : pref.alpha⁻¹ * (1 - pref.gamma) * ((z₁ i) ^ p * (∑ j : Fin N, z₁ j) ^ q₂) -
        pref.alpha⁻¹ * (1 - pref.gamma) * ((z₂ i) ^ p * (∑ j : Fin N, z₂ j) ^ q₂) =
        pref.alpha⁻¹ * (1 - pref.gamma) *
          (((z₁ i) ^ p - (z₂ i) ^ p) * (∑ j : Fin N, z₂ j) ^ q₂ +
            (z₁ i) ^ p * ((∑ j : Fin N, z₁ j) ^ q₂ - (∑ j : Fin N, z₂ j) ^ q₂)) := by ring
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr pref.alpha_pos.le)
      pref.one_sub_gamma_pos.le)]
    have hSq₂_nonneg : 0 ≤ (∑ j : Fin N, z₂ j) ^ q₂ :=
      Real.rpow_nonneg ((mul_pos hNpos hδ).trans_le (hS_mem z₂ (Or.inr rfl))).le _
    have hzp₁_nonneg : 0 ≤ (z₁ i) ^ p :=
      Real.rpow_nonneg (hδ.trans_le (hz_mem z₁ (Or.inl rfl) i).1).le _
    have hinner : |((z₁ i) ^ p - (z₂ i) ^ p) * (∑ j : Fin N, z₂ j) ^ q₂ +
        (z₁ i) ^ p * ((∑ j : Fin N, z₁ j) ^ q₂ - (∑ j : Fin N, z₂ j) ^ q₂)| ≤
        (Lp * Mq₂ + Mp * Lq₂) * ‖y₁ - y₂‖ := by
      calc |((z₁ i) ^ p - (z₂ i) ^ p) * (∑ j : Fin N, z₂ j) ^ q₂ +
              (z₁ i) ^ p * ((∑ j : Fin N, z₁ j) ^ q₂ - (∑ j : Fin N, z₂ j) ^ q₂)|
          ≤ |(z₁ i) ^ p - (z₂ i) ^ p| * |(∑ j : Fin N, z₂ j) ^ q₂| +
              |(z₁ i) ^ p| * |(∑ j : Fin N, z₁ j) ^ q₂ - (∑ j : Fin N, z₂ j) ^ q₂| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (Lp * ‖y₁ - y₂‖) * Mq₂ + Mp * (Lq₂ * ‖y₁ - y₂‖) := by
            rw [abs_of_nonneg hSq₂_nonneg, abs_of_nonneg hzp₁_nonneg]
            exact add_le_add
              (mul_le_mul (hpow_p_diff i) (hSq₂_bdd z₂ (Or.inr rfl)) hSq₂_nonneg
                (mul_nonneg hLp0 (norm_nonneg _)))
              (mul_le_mul (hpow_p_bdd z₁ (Or.inl rfl) i) hSq₂_diff (abs_nonneg _) hMp0)
        _ = (Lp * Mq₂ + Mp * Lq₂) * ‖y₁ - y₂‖ := by ring
    exact (mul_le_mul_of_nonneg_left hinner
      (mul_nonneg (inv_nonneg.mpr pref.alpha_pos.le) pref.one_sub_gamma_pos.le)).trans_eq (by ring)
  have htri : |(-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₁ i) +
          (1 - pref.gamma) * (z₁ i * A₁) -
          pref.alpha⁻¹ * (1 - pref.gamma) * ((z₁ i) ^ p * (∑ j : Fin N, z₁ j) ^ q₂)) -
        (-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₂ i) +
          (1 - pref.gamma) * (z₂ i * A₂) -
          pref.alpha⁻¹ * (1 - pref.gamma) * ((z₂ i) ^ p * (∑ j : Fin N, z₂ j) ^ q₂))| ≤
      |(-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₁ i)) -
        (-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₂ i))| +
      |(1 - pref.gamma) * (z₁ i * A₁) - (1 - pref.gamma) * (z₂ i * A₂)| +
      |pref.alpha⁻¹ * (1 - pref.gamma) * ((z₁ i) ^ p * (∑ j : Fin N, z₁ j) ^ q₂) -
        pref.alpha⁻¹ * (1 - pref.gamma) * ((z₂ i) ^ p * (∑ j : Fin N, z₂ j) ^ q₂)| := by
    have heq : (-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₁ i) +
        (1 - pref.gamma) * (z₁ i * A₁) -
        pref.alpha⁻¹ * (1 - pref.gamma) * ((z₁ i) ^ p * (∑ j : Fin N, z₁ j) ^ q₂)) -
      (-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₂ i) +
        (1 - pref.gamma) * (z₂ i * A₂) -
        pref.alpha⁻¹ * (1 - pref.gamma) * ((z₂ i) ^ p * (∑ j : Fin N, z₂ j) ^ q₂)) =
      ((-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₁ i)) -
        (-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₂ i))) +
      ((1 - pref.gamma) * (z₁ i * A₁) - (1 - pref.gamma) * (z₂ i * A₂)) -
      (pref.alpha⁻¹ * (1 - pref.gamma) * ((z₁ i) ^ p * (∑ j : Fin N, z₁ j) ^ q₂) -
        pref.alpha⁻¹ * (1 - pref.gamma) * ((z₂ i) ^ p * (∑ j : Fin N, z₂ j) ^ q₂)) := by
      ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have hsum_terms :
      |(-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₁ i)) -
        (-((1 - pref.gamma) * equilibriumBaseRate mkt pref i * z₂ i))| +
      |(1 - pref.gamma) * (z₁ i * A₁) - (1 - pref.gamma) * (z₂ i * A₂)| +
      |pref.alpha⁻¹ * (1 - pref.gamma) * ((z₁ i) ^ p * (∑ j : Fin N, z₁ j) ^ q₂) -
        pref.alpha⁻¹ * (1 - pref.gamma) * ((z₂ i) ^ p * (∑ j : Fin N, z₂ j) ^ q₂)| ≤
      L * ‖y₁ - y₂‖ := by
    exact (add_le_add (add_le_add hT1 hT2) hT3).trans_eq (by dsimp only [L]; ring)
  exact htri.trans hsum_terms

/-- **Global well-posedness of the equilibrium ODE eq. (4.11) (`Theorem 4.5`, general form)**:
for any `0 < N`, any `MarketParams`, and any `CoalitionParams N` (for arbitrary discount rates
`ρ : Fin N → ℝ`), the equilibrium ODE eq. (4.11) admits a unique positive solution `θ` on
`[0, T]`. -/
theorem equilibrium_ode_well_posedness_general {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) :
    ∃ θ : ℝ → Fin N → ℝ,
      IsEquilibriumOdeSol mkt pref 0 θ ∧
      ∀ θ' : ℝ → Fin N → ℝ, IsEquilibriumOdeSol mkt pref 0 θ' →
        EqOn θ' θ (Icc (0 : ℝ) (mkt.T : ℝ)) := by
  let δ₀ : ℝ := equilibriumOdeLowerBound hN mkt pref
  let κ₀ : ℝ := equilibriumOdeUpperBound hN mkt pref
  obtain ⟨hδ₀_pos, hδ₀_le_one⟩ := equilibriumOdeLowerBound_pos_and_le_one hN mkt pref
  have hκ₀_ge_one : 1 ≤ κ₀ := one_le_equilibriumOdeUpperBound hN mkt pref
  let δ : ℝ := δ₀ / 2
  let κ : ℝ := 2 * κ₀
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_lt_δ₀ : δ < δ₀ := half_lt_self hδ₀_pos
  have hκ₀_lt_κ : κ₀ < κ := by dsimp only [κ]; linarith
  have hδ_lt_one : δ < 1 := hδ_lt_δ₀.trans_le hδ₀_le_one
  have hone_lt_κ : 1 < κ := hκ₀_ge_one.trans_lt hκ₀_lt_κ
  have hδκ : δ ≤ κ := (hδ_lt_one.trans hone_lt_κ).le
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_trunc_equilibriumOdeRhs hN mkt pref hδ_pos hδκ
  let g : ℝ → (Fin N → ℝ) → (Fin N → ℝ) := fun _ y ↦ equilibriumOdeRhs mkt pref (clampBox δ κ y)
  have hT0 : (0 : ℝ) ≤ (mkt.T : ℝ) := mkt.T.coe_nonneg
  have hg_lip : ODE.IsCaratheodoryLipschitzOn g 0 (mkt.T : ℝ) (fun _ ↦ L) :=
    ⟨hT0, integrableOn_const (by simp), .of_forall fun _ ↦ hL0,
      fun _ ↦ aestronglyMeasurable_const, integrableOn_const (by simp),
      .of_forall fun _ y₁ y₂ ↦ hLip y₁ y₂⟩
  let θ : ℝ → Fin N → ℝ := hg_lip.backwardSol (fun _ ↦ 1)
  have hθ_cont : ContinuousOn θ (Icc (0 : ℝ) (mkt.T : ℝ)) := hg_lip.continuousOn_backwardSol _
  have hθ_T : θ (mkt.T : ℝ) = (fun _ ↦ 1) := hg_lip.backwardSol_terminal _
  have hθ_int : ∀ s ∈ Icc (0 : ℝ) (mkt.T : ℝ),
      θ s = (fun _ ↦ 1) - ∫ r in s..(mkt.T : ℝ), g r (θ r) :=
    hg_lip.backwardSol_eq_sub_intervalIntegral _
  have hg_cont : ContinuousOn (fun r ↦ g r (θ r)) (Icc (0 : ℝ) (mkt.T : ℝ)) := by
    have hclamp_cont : Continuous (clampBox δ κ : (Fin N → ℝ) → (Fin N → ℝ)) :=
      (LipschitzWith.of_dist_le_mul (K := 1) (fun y₁ y₂ ↦ by
        simpa [dist_eq_norm] using norm_clampBox_sub_le hδκ y₁ y₂)).continuous
    have hclamp_mem : ∀ r ∈ Icc (0 : ℝ) (mkt.T : ℝ),
        ∀ i : Fin N, 0 < clampBox δ κ (θ r) i := fun r _ i ↦
      hδ_pos.trans_le (le_min (le_max_right _ _) hδκ)
    exact (continuousOn_equilibriumOdeRhs mkt pref).comp
      (hclamp_cont.comp_continuousOn hθ_cont) hclamp_mem
  let g_ext : ℝ → Fin N → ℝ :=
    IccExtend hT0 (fun r : Icc (0 : ℝ) (mkt.T : ℝ) ↦ g r.1 (θ r.1))
  have hg_ext_cont : Continuous g_ext := Continuous.Icc_extend' hg_cont.domRestrict
  have hg_ext_eq : ∀ r ∈ Icc (0 : ℝ) (mkt.T : ℝ), g_ext r = g r (θ r) := fun r hr ↦
    IccExtend_of_mem hT0 _ hr
  let θ_ext : ℝ → Fin N → ℝ := fun u ↦ (fun _ ↦ 1) - ∫ r in u..(mkt.T : ℝ), g_ext r
  have hθ_ext_eq : EqOn θ_ext θ (Icc (0 : ℝ) (mkt.T : ℝ)) := by
    intro u hu
    dsimp only [θ_ext]
    rw [hθ_int u hu]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le hu.2] at hr
    exact hg_ext_eq r ⟨hu.1.trans hr.1.le, hr.2⟩
  have hd_left (u : ℝ) : HasDerivAt (fun x ↦ ∫ r in x..(mkt.T : ℝ), g_ext r) (-g_ext u) u := by
    have heq : (fun x ↦ ∫ r in x..(mkt.T : ℝ), g_ext r) =
        fun x ↦ -∫ r in (mkt.T : ℝ)..x, g_ext r :=
      funext fun x ↦ intervalIntegral.integral_symm (f := g_ext) (mkt.T : ℝ) x
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right
      (hg_ext_cont.intervalIntegrable (mkt.T : ℝ) u)
      (hg_ext_cont.stronglyMeasurableAtFilter volume (nhds u))
      hg_ext_cont.continuousAt).neg
  have hθ_ext_diff : Differentiable ℝ θ_ext := fun u ↦
    ((hasDerivAt_const u (fun _ : Fin N ↦ (1 : ℝ))).sub (hd_left u)).differentiableAt
  have hθ_ext_cont : Continuous θ_ext := hθ_ext_diff.continuous
  have hθ_ext_deriv : ∀ s ∈ Icc (0 : ℝ) (mkt.T : ℝ), HasDerivAt θ_ext (g s (θ_ext s)) s := by
    intro s hs
    have hd : HasDerivAt θ_ext (g_ext s) s := by
      have hd0 :
          HasDerivAt
            (fun u ↦ (fun _ : Fin N ↦ (1 : ℝ)) - ∫ r in u..(mkt.T : ℝ), g_ext r)
            (0 - -g_ext s) s :=
        (hasDerivAt_const s (fun _ : Fin N ↦ (1 : ℝ))).sub (hd_left s)
      exact hd0.congr_deriv (by simp)
    rwa [hg_ext_eq s hs, ← hθ_ext_eq hs] at hd
  -- Exit-time argument showing `δ < θ_ext s i ∧ θ_ext s i < κ` for all `s ∈ [0, T]` and `i`.
  have hbox_strict : ∀ s ∈ Icc (0 : ℝ) (mkt.T : ℝ), ∀ i : Fin N,
      δ < θ_ext s i ∧ θ_ext s i < κ := by
    by_contra hnot
    push Not at hnot
    let K_bad : Set ℝ :=
      {r ∈ Icc (0 : ℝ) (mkt.T : ℝ) | ∃ i : Fin N, θ_ext r i ≤ δ ∨ κ ≤ θ_ext r i}
    have hK_closed : IsClosed K_bad := by
      have h_eq : K_bad = Icc (0 : ℝ) (mkt.T : ℝ) ∩
          ⋃ i : Fin N, ({r : ℝ | θ_ext r i ≤ δ} ∪ {r : ℝ | κ ≤ θ_ext r i}) := by
        ext r; simp [K_bad, mem_iUnion]
      rw [h_eq]
      refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun i ↦ ?_)
      have hcont_i : Continuous (fun r ↦ θ_ext r i) := (continuous_apply i).comp hθ_ext_cont
      exact (isClosed_le hcont_i continuous_const).union (isClosed_le continuous_const hcont_i)
    have hK_comp : IsCompact K_bad :=
      isCompact_Icc.of_isClosed_subset hK_closed fun _ hr ↦ hr.1
    have hK_ne : K_bad.Nonempty := by
      obtain ⟨s, hs, i, hi⟩ := hnot
      refine ⟨s, hs, i, ?_⟩
      by_cases hle : θ_ext s i ≤ δ
      · exact Or.inl hle
      · push Not at hle; exact Or.inr (hi hle)
    obtain ⟨τ, hτK, hτ_max⟩ := hK_comp.exists_isMaxOn hK_ne continuousOn_id
    have hτ_lt_T : τ < (mkt.T : ℝ) := by
      refine lt_of_le_of_ne hτK.1.2 fun heq ↦ ?_
      obtain ⟨i, hi | hi⟩ := hτK.2
      · rw [heq, hθ_ext_eq (right_mem_Icc.mpr hT0), hθ_T] at hi
        linarith
      · rw [heq, hθ_ext_eq (right_mem_Icc.mpr hT0), hθ_T] at hi
        linarith
    have h_open_good : ∀ r ∈ Ioc τ (mkt.T : ℝ), ∀ i : Fin N, δ ≤ θ_ext r i ∧ θ_ext r i ≤ κ := by
      intro r hr i
      by_contra hbad
      push Not at hbad
      have hrK : r ∈ K_bad := by
        refine ⟨⟨hτK.1.1.trans hr.1.le, hr.2⟩, i, ?_⟩
        by_cases h1 : θ_ext r i ≤ δ
        · exact Or.inl h1
        · exact Or.inr (hbad (not_le.mp h1).le).le
      exact not_lt.mpr (hτ_max hrK) hr.1
    have h_closed_good : ∀ r ∈ Icc τ (mkt.T : ℝ), ∀ i : Fin N, δ ≤ θ_ext r i ∧ θ_ext r i ≤ κ := by
      intro r hr i
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · have hcont_i : Continuous (fun x ↦ θ_ext x i) := (continuous_apply i).comp hθ_ext_cont
        have : (nhdsWithin τ (Ioc τ (mkt.T : ℝ))).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ioc hτ_lt_T.ne]; exact left_mem_Icc.mpr hτ_lt_T.le)
        have hlim : Tendsto (fun x ↦ θ_ext x i) (nhdsWithin τ (Ioc τ (mkt.T : ℝ)))
            (nhds (θ_ext τ i)) :=
          hcont_i.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact ⟨ge_of_tendsto hlim
            (eventually_mem_nhdsWithin.mono fun x hx ↦ (h_open_good x hx i).1),
          le_of_tendsto hlim
            (eventually_mem_nhdsWithin.mono fun x hx ↦ (h_open_good x hx i).2)⟩
      · exact h_open_good r ⟨hgt, hr.2⟩ i
    let τ_nn : ℝ≥0 := ⟨τ, hτK.1.1⟩
    have hτ_nn_le : τ_nn ≤ mkt.T := NNReal.coe_le_coe.mp hτK.1.2
    have hsol_tau : IsEquilibriumOdeSol mkt pref τ_nn θ_ext := by
      refine ⟨hθ_ext_cont.continuousOn, (hθ_ext_eq (right_mem_Icc.mpr hT0)).trans hθ_T, ?_, ?_⟩
      · intro r hr i
        exact hδ_pos.trans_le (h_closed_good r hr i).1
      · intro r hr
        have hclamp_eq : clampBox δ κ (θ_ext r) = θ_ext r := by
          ext i
          dsimp only [clampBox]
          rw [max_eq_left (h_closed_good r hr i).1, min_eq_left (h_closed_good r hr i).2]
        have hd := hθ_ext_deriv r ⟨hτK.1.1.trans hr.1, hr.2⟩
        dsimp only [g] at hd
        rwa [hclamp_eq] at hd
    obtain ⟨i, hi | hi⟩ := hτK.2
    · have hbnd : equilibriumOdeLowerBound hN mkt pref ≤ θ_ext τ i :=
        (equilibriumOde_apriori_bounds hN mkt pref hτ_nn_le hsol_tau
          (left_mem_Icc.mpr hτK.1.2) i).1
      linarith
    · have hbnd : θ_ext τ i ≤ equilibriumOdeUpperBound hN mkt pref :=
        (equilibriumOde_apriori_bounds hN mkt pref hτ_nn_le hsol_tau
          (left_mem_Icc.mpr hτK.1.2) i).2
      linarith
  have hsol_0 : IsEquilibriumOdeSol mkt pref 0 θ_ext := by
    refine ⟨hθ_ext_cont.continuousOn, (hθ_ext_eq (right_mem_Icc.mpr hT0)).trans hθ_T, ?_, ?_⟩
    · intro s hs i
      exact hδ_pos.trans (hbox_strict s hs i).1
    · intro s hs
      have hclamp_eq : clampBox δ κ (θ_ext s) = θ_ext s := by
        ext i
        dsimp only [clampBox]
        rw [max_eq_left (hbox_strict s hs i).1.le, min_eq_left (hbox_strict s hs i).2.le]
      have hd := hθ_ext_deriv s hs
      dsimp only [g] at hd
      rwa [hclamp_eq] at hd
  refine ⟨θ_ext, hsol_0, fun θ' hθ' ↦ ?_⟩
  have hθ'_int : ∀ s ∈ Icc (0 : ℝ) (mkt.T : ℝ),
      θ' s = (fun _ ↦ 1) - ∫ r in s..(mkt.T : ℝ), g r (θ' r) := by
    intro s hs
    rw [hθ'.eq_sub_intervalIntegral hs]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le hs.2] at hr
    have hrI : r ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨hs.1.trans hr.1.le, hr.2⟩
    have hclamp_eq : clampBox δ κ (θ' r) = θ' r := by
      ext i
      obtain ⟨hlow, hup⟩ :=
        equilibriumOde_apriori_bounds hN mkt pref (bot_le : (0 : ℝ≥0) ≤ mkt.T) hθ' hrI i
      dsimp only [clampBox]
      rw [max_eq_left (hδ_lt_δ₀.le.trans hlow), min_eq_left (hup.trans hκ₀_lt_κ.le)]
    dsimp only [g]
    rw [hclamp_eq]
  have heq_θ : EqOn θ' θ (Icc (0 : ℝ) (mkt.T : ℝ)) :=
    hg_lip.eqOn_backwardSol_of_eq_sub_intervalIntegral hθ'.1 hθ'_int
  intro s hs
  exact (heq_θ hs).trans (hθ_ext_eq hs).symm

/-- **Theorem 4.5 (Theorem 4.5)**: under assumption `(A1)`
(`SatisfiesAssumptionA1`), the equilibrium ODE eq. (4.11) admits a unique positive solution on
`[0, T]`. -/
theorem equilibrium_ode_well_posedness {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) (_ : SatisfiesAssumptionA1 mkt pref) :
    ∃ θ : ℝ → Fin N → ℝ,
      IsEquilibriumOdeSol mkt pref 0 θ ∧
      ∀ θ' : ℝ → Fin N → ℝ, IsEquilibriumOdeSol mkt pref 0 θ' →
        EqOn θ' θ (Icc (0 : ℝ) (mkt.T : ℝ)) :=
  equilibrium_ode_well_posedness_general hN mkt pref

end Papers.arxiv_2402_04895

