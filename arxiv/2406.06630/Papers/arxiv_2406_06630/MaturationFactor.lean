module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Aigner, Marcus Waurick, "A simple
   way to well-posedness in H1 of a delay differential equation from cell biology",
   arXiv:2406.06630, https://arxiv.org/abs/2406.06630, DOI:
   https://doi.org/10.1016/j.jde.2025.113241. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SobolevDelay.Basic
public import PaperLib.Analysis.ODE.SobolevDelay.Extension
public import Papers.arxiv_2406_06630.Assumptions
public import Papers.arxiv_2406_06630.Characteristics
public import Papers.arxiv_2406_06630.CharacteristicTime
public import Papers.arxiv_2406_06630.MaturationDelay

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Maturation Factor $\mathcal{G}$ and Repaired Slicewise Lipschitz Regularity

Given `IsBasicAssumptions I J x₁ x₂ b ε K q β d g` with backward time horizon $h = b / K$, this
module defines the maturation exponent
$$
  G(\varphi) = \int_0^{\tau(\varphi)} (d - D_1 g)(y_\varphi(s), \varphi(-s))\,\mathrm{d}s
$$
and maturation factor
$$
  \mathcal{G}(\varphi) = g(x_2, \varphi(0)) \exp(G(\varphi))
$$
on $C([-h, 0], I)$ (`maturationFactorC0`) and $H^1(-h, 0; \mathbb{R})$ (`maturationFactor`),
proves interval-integrability and change-of-variables formulas into $[x_1, x_2]$,
and establishes:
1. Continuity of `maturationFactor` on `{u | Set.range (rep u) ⊆ I}` (without bounded-derivative
   restriction $V_\alpha$), via change of variables along `charTime` and dominated convergence;
2. Slicewise Lipschitz continuity of `maturationFactor` on $V_\alpha \cap B_{C^0}(\phi, \delta)$
   for all $\alpha \ge 0$ (`\label{GLip}` repaired under `IsBasicAssumptions`);
3. Direct $H^1$ Lipschitz continuity without $V_\alpha$ when $d - D_1 g$ is additionally jointly
   `LocallyLipschitzOn` on `J ×ˢ I`;
4. Global uniform bounds under `IsFurtherAssumptions` and concrete bounds on
   `bioMaturationSpeed` / `bioProgenitorNetRate`.

## Main declarations

* `Papers.arxiv_2406_06630.maturationExponentC0`,
  `Papers.arxiv_2406_06630.maturationFactorC0`,
  `Papers.arxiv_2406_06630.maturationExponent`,
  `Papers.arxiv_2406_06630.maturationFactor`: definitions of `\label{DefG}` and their
  `_def`/`_eq`/positivity/bound API.
* `Papers.arxiv_2406_06630.intervalIntegrable_maturationIntegrand`,
  `Papers.arxiv_2406_06630.maturationExponentC0_eq_integral_charTime`: integrability and
  change-of-variables characterization along `charTime`.
* `Papers.arxiv_2406_06630.exists_delta_Icc_subset_of_range_subset`,
  `Papers.arxiv_2406_06630.continuousAt_maturationFactor_of_range_subset`,
  `Papers.arxiv_2406_06630.continuousOn_maturationFactor`,
  `Papers.arxiv_2406_06630.lipschitzOnWith_maturationFactor_on_Icc`,
  `Papers.arxiv_2406_06630.lipschitzOnWith_maturationFactor_c0Ball`,
  `Papers.arxiv_2406_06630.lipschitzOnWith_maturationFactor_c0Ball_univ`,
  `Papers.arxiv_2406_06630.lipschitzOnWith_maturationFactor_of_locallyLipschitzOn`: repaired
  continuity, slicewise Lipschitz, and jointly-locally-Lipschitz theorems.
* `Papers.arxiv_2406_06630.maturationFactor_bio_zero_bounds`: concrete Hill-rate witness.

## Source correspondence

* Source: Bernhard Aigner and Marcus Waurick, *A simple way to well-posedness in $H^1$ of a delay
  differential equation from cell biology*, `arXiv:2406.06630`.
* `\label{DefG}` (line 188), `\label{GLip}` (Lemma 3.10, lines 458–521).

## Formalization Notes

* Under `\label{Assumptions}`, `d` and `D₁ g` are only locally Lipschitz in the second component,
  so lines 481–485's proof claim that `d - D₁ g` is jointly Lipschitz on compact rectangles fails
  in general (disproved by `erratum_glip_diff_not_joint_lipschitz` in `Errata`), and even the
  statement of Lemma 3.10 on full open $C^0$-balls without `V_α` fails under
  `IsGlobalBasicAssumptions` (disproved by `erratum_glip_not_lipschitz` in `GLipErrata`). Here
  `lipschitzOnWith_maturationFactor_c0Ball` proves Lipschitz continuity on
  `V_α ∩ B_{C⁰}(ϕ, δ)` directly from `IsBasicAssumptions`, while
  `lipschitzOnWith_maturationFactor_of_locallyLipschitzOn` recovers the un-sliced statement when
  `d - D₁ g` is jointly `LocallyLipschitzOn`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_06630

/-! ### 1. Definitions `\label{DefG}`, Bounds, and Compact Range Enclosures -/

section MaturationFactorDefs

variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}

/-- Exponent integral
$G(\varphi) = \int_0^{\tau(\varphi)} (d - D_1 g)(y_\varphi(s), \varphi(-s))\,ds$
on `C([-h, 0], I)`. -/
def maturationExponentC0 (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) : ℝ :=
  ∫ s in (0 : ℝ)..maturationDelay h_basic φ hφI,
    (d (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)) -
      partialDerivFst g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)))

theorem maturationExponentC0_def (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) :
    maturationExponentC0 h_basic φ hφI =
      ∫ s in (0 : ℝ)..maturationDelay h_basic φ hφI,
        (d (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)) -
          partialDerivFst g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s))) :=
  by rfl

/-- Maturation factor $\mathcal{G}(\varphi) = g(x_2, \varphi(0)) \exp(G(\varphi))$ on
`C([-h, 0], I)`. -/
def maturationFactorC0 (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) : ℝ :=
  g (x₂, φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩) *
    Real.exp (maturationExponentC0 h_basic φ hφI)

theorem maturationFactorC0_def (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) :
    maturationFactorC0 h_basic φ hφI =
      g (x₂, φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩) *
        Real.exp (maturationExponentC0 h_basic φ hφI) := by rfl

/-- Strict positivity of `maturationFactorC0`. -/
theorem maturationFactorC0_pos (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) :
    0 < maturationFactorC0 h_basic φ hφI := by
  have hg_pos : 0 < g (x₂, φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩) :=
    h_basic.pos_eps.trans_le
      (h_basic.eps_le_g (Metric.mem_closedBall_self h_basic.pos_b.le) (hφI _))
  exact mul_pos hg_pos (Real.exp_pos _)

/-- Maturation exponent $G(u)$ on `ODE.IntervalH1 (-h) 0` (totalized by `0` outside
`{u | range (rep u) ⊆ I}`). -/
def maturationExponent (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (u : ODE.IntervalH1 (-maturationHorizon b K) 0) : ℝ := by
  classical
  exact if hu : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I
    then maturationExponentC0 h_basic
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u)
      (Set.range_subset_iff.mp hu)
    else 0

theorem maturationExponent_def (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (u : ODE.IntervalH1 (-maturationHorizon b K) 0) :
    maturationExponent h_basic u = by
      classical
      exact if hu : Set.range
          (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I
        then maturationExponentC0 h_basic
          (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u)
          (Set.range_subset_iff.mp hu)
        else 0 := by rfl

@[simp, grind =]
theorem maturationExponent_eq (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    {u : ODE.IntervalH1 (-maturationHorizon b K) 0}
    (hu : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I) :
    maturationExponent h_basic u = maturationExponentC0 h_basic
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u)
      (Set.range_subset_iff.mp hu) := by
  classical
  rw [maturationExponent_def]; split_ifs; rfl

/-- Maturation factor $\mathcal{G}(u)$ on `ODE.IntervalH1 (-h) 0` (`\label{DefG}`, totalized by
`0` outside `{u | range (rep u) ⊆ I}`). -/
def maturationFactor (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (u : ODE.IntervalH1 (-maturationHorizon b K) 0) : ℝ := by
  classical
  exact if hu : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I
    then maturationFactorC0 h_basic
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u)
      (Set.range_subset_iff.mp hu)
    else 0

theorem maturationFactor_def (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (u : ODE.IntervalH1 (-maturationHorizon b K) 0) :
    maturationFactor h_basic u = by
      classical
      exact if hu : Set.range
          (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I
        then maturationFactorC0 h_basic
          (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u)
          (Set.range_subset_iff.mp hu)
        else 0 := by rfl

@[simp, grind =]
theorem maturationFactor_eq (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    {u : ODE.IntervalH1 (-maturationHorizon b K) 0}
    (hu : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I) :
    maturationFactor h_basic u = maturationFactorC0 h_basic
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u)
      (Set.range_subset_iff.mp hu) := by
  classical
  rw [maturationFactor_def]; split_ifs; rfl

/-- On `{u | range (rep u) ⊆ I}`, `maturationFactor` is strictly positive. -/
theorem maturationFactor_pos (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    {u : ODE.IntervalH1 (-maturationHorizon b K) 0}
    (hu : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I) :
    0 < maturationFactor h_basic u := by
  rw [maturationFactor_eq h_basic hu]
  exact maturationFactorC0_pos h_basic _ _

/-- Change-of-variables formula expressing `maturationExponentC0` as a Lebesgue integral over
`x₁..x₂`. -/
theorem maturationExponentC0_eq_integral_charTime
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) :
    maturationExponentC0 h_basic φ hφI =
      ∫ u in x₁..x₂,
        (d (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))) -
          partialDerivFst g
            (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u)))) /
          g (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))) := by
  rw [maturationExponentC0_def]
  exact integral_comp_charFlow_eq_integral_charTime h_basic φ hφI
    (fun p ↦ d p - partialDerivFst g p)

/-- Compact subinterval enclosure for any continuous history `φ : C([-h, 0], I)`. -/
theorem exists_Icc_subset_of_continuousMap
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) :
    ∃ c₁ c₂ : ℝ, c₁ ≤ c₂ ∧ Icc c₁ c₂ ⊆ I ∧ ∀ s, φ s ∈ Icc c₁ c₂ := by
  have hne : (Set.range φ).Nonempty :=
    ⟨φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩, mem_range_self _⟩
  have hcomp : IsCompact (Set.range φ) := isCompact_range φ.continuous
  have hc₁_mem : sInf (Set.range φ) ∈ Set.range φ := hcomp.sInf_mem hne
  have hc₂_mem : sSup (Set.range φ) ∈ Set.range φ := hcomp.sSup_mem hne
  have hc₁I : sInf (Set.range φ) ∈ I := by
    obtain ⟨s, hs⟩ := hc₁_mem; exact hs ▸ hφI s
  have hc₂I : sSup (Set.range φ) ∈ I := by
    obtain ⟨s, hs⟩ := hc₂_mem; exact hs ▸ hφI s
  refine ⟨sInf (Set.range φ), sSup (Set.range φ), ?_,
    h_basic.ordConnected_I.out' hc₁I hc₂I, fun s ↦ ⟨?_, ?_⟩⟩
  · exact csInf_le hcomp.bddBelow hc₂_mem
  · exact csInf_le hcomp.bddBelow (mem_range_self s)
  · exact le_csSup hcomp.bddAbove (mem_range_self s)

/-- Given `ϕ : IntervalH1 (-h) 0` with continuous representative mapping into `I`, there exists
`δ > 0` and a compact subinterval `[c₁, c₂] ⊆ I` containing the values of every `ψ` in the closed
$C^0$-ball of radius `δ` around `ϕ`. -/
theorem exists_delta_Icc_subset_of_range_subset
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    {ϕ : ODE.IntervalH1 (-maturationHorizon b K) 0}
    (hϕ : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ϕ) ⊆ I) :
    ∃ δ c₁ c₂ : ℝ, 0 < δ ∧ c₁ ≤ c₂ ∧ Icc c₁ c₂ ⊆ I ∧
      ∀ ψ : ODE.IntervalH1 (-maturationHorizon b K) 0,
        dist (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ψ)
          (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ϕ) ≤ δ →
        ∀ s : Icc (-maturationHorizon b K) 0,
          TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ψ s ∈
            Icc c₁ c₂ := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  let φ₀ := TauCeti.W1p.intervalRepresentativeL hneg ϕ
  obtain ⟨m₁, m₂, hm₁₂, hm_sub, hφ₀_mem⟩ :=
    exists_Icc_subset_of_continuousMap h_basic φ₀ (Set.range_subset_iff.mp hϕ)
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.isOpen_iff.mp h_basic.isOpen_I m₁ (hm_sub (left_mem_Icc.mpr hm₁₂))
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.isOpen_iff.mp h_basic.isOpen_I m₂ (hm_sub (right_mem_Icc.mpr hm₁₂))
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  have hc₁_mem : m₁ - δ ∈ I := hball₁ <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
  have hc₂_mem : m₂ + δ ∈ I := hball₂ <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
  refine ⟨δ, m₁ - δ, m₂ + δ, hδ_pos, by linarith, h_basic.ordConnected_I.out' hc₁_mem hc₂_mem,
    fun ψ hψ s ↦ ?_⟩
  have hpt : |TauCeti.W1p.intervalRepresentativeL hneg ψ s - φ₀ s| ≤ δ :=
    (ContinuousMap.norm_coe_le_norm (TauCeti.W1p.intervalRepresentativeL hneg ψ - φ₀) s).trans
      (by simpa only [dist_eq_norm] using hψ)
  have hsub := abs_le.mp hpt
  exact ⟨by linarith [(hφ₀_mem s).1, hsub.1], by linarith [(hφ₀_mem s).2, hsub.2]⟩

/-- When `I = univ`, any `δ ≥ 0` admits a compact interval `[c₁, c₂] ⊆ univ` enclosing all values
of every `ψ` within closed $C^0$-distance `δ` of `ϕ`. -/
theorem exists_Icc_subset_of_c0ClosedBall_univ
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (hI : I = univ)
    (ϕ : ODE.IntervalH1 (-maturationHorizon b K) 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ c₁ c₂ : ℝ, c₁ ≤ c₂ ∧ Icc c₁ c₂ ⊆ I ∧
      ∀ ψ : ODE.IntervalH1 (-maturationHorizon b K) 0,
        dist (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ψ)
          (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ϕ) ≤ δ →
        ∀ s : Icc (-maturationHorizon b K) 0,
          TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ψ s ∈
            Icc c₁ c₂ := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  let M : ℝ := ‖TauCeti.W1p.intervalRepresentativeL hneg ϕ‖ + δ
  have hM_nn : 0 ≤ M := add_nonneg (norm_nonneg _) hδ
  refine ⟨-M, M, by linarith, (subset_univ _).trans_eq hI.symm, fun ψ hψ s ↦ ?_⟩
  have hpt : |TauCeti.W1p.intervalRepresentativeL hneg ψ s -
      TauCeti.W1p.intervalRepresentativeL hneg ϕ s| ≤ δ :=
    (ContinuousMap.norm_coe_le_norm _ s).trans (by simpa only [dist_eq_norm] using hψ)
  have hϕ_pt : |TauCeti.W1p.intervalRepresentativeL hneg ϕ s| ≤
      ‖TauCeti.W1p.intervalRepresentativeL hneg ϕ‖ := by
    simpa only [Real.norm_eq_abs] using
      (TauCeti.W1p.intervalRepresentativeL hneg ϕ).norm_coe_le_norm s
  have h1 := abs_le.mp hpt
  have h2 := abs_le.mp hϕ_pt
  exact ⟨by linarith, by linarith⟩

end MaturationFactorDefs

/-! ### 2. Integrability, Quotients, and Change-of-Variables Bounds -/

section IntegrabilityAndBounds

private lemma measurable_indicator_of_continuousOn {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  classical
  have hf_meas : Measurable (s.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  refine measurable_of_isOpen fun U hU ↦ ?_
  have heq : s.indicator f ⁻¹' U =
      (Subtype.val '' (s.domRestrict f ⁻¹' U)) ∪ (if (0 : ℝ) ∈ U then sᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [heq]
  refine MeasurableSet.union
    ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr (hf_meas hU.measurableSet)) ?_
  split_ifs
  · exact hs.compl
  · exact MeasurableSet.empty

private lemma exists_quot_bounds_on_Icc {I J : Set ℝ} {x₁ x₂ b ε K c₁ c₂ : ℝ}
    {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (hc : c₁ ≤ c₂) (hIcc : Icc c₁ c₂ ⊆ I) :
    ∃ (M_k : ℝ) (L_kg : ℝ≥0), 0 ≤ M_k ∧
      (∀ x ∈ Icc x₁ x₂, ∀ z ∈ Icc c₁ c₂, |d (x, z) - partialDerivFst g (x, z)| ≤ M_k) ∧
      (∀ x ∈ Icc x₁ x₂, ∀ z ∈ Icc c₁ c₂,
        |(d (x, z) - partialDerivFst g (x, z)) / g (x, z)| ≤ M_k / ε) ∧
      (∀ x ∈ Icc x₁ x₂, ∀ z₁ ∈ Icc c₁ c₂, ∀ z₂ ∈ Icc c₁ c₂,
        |(d (x, z₁) - partialDerivFst g (x, z₁)) / g (x, z₁) -
          (d (x, z₂) - partialDerivFst g (x, z₂)) / g (x, z₂)| ≤ L_kg * |z₁ - z₂|) := by
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  obtain ⟨M_k, hMk_nn, hMk⟩ := exists_nonneg_abs_sub_partialDerivFst_le_of_isCompact
    h_basic.continuousOn_d h_basic.isOpen_J hg_lip isCompact_Icc h_basic.Icc_subset_J
    isCompact_Icc hIcc
  obtain ⟨L_k, hLk⟩ := h_basic.isLocallySecondLipschitzOn_diff.exists_lipschitz_in_snd_on_Icc
    isCompact_Icc h_basic.Icc_subset_J hc hIcc
  let Lval : ℝ := ((L_k : ℝ) * K + M_k * (L_g : ℝ)) / ε ^ 2
  have hL_nn : 0 ≤ Lval :=
    div_nonneg (add_nonneg (mul_nonneg L_k.coe_nonneg h_basic.pos_K.le)
      (mul_nonneg hMk_nn L_g.coe_nonneg)) (sq_nonneg ε)
  refine ⟨M_k, ⟨Lval, hL_nn⟩, hMk_nn, hMk, fun x hx z hz ↦ ?_, fun x hx z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · have hg_pos : ε ≤ g (x, z) := h_basic.eps_le_g (h_basic.Icc_subset_closedBall hx) (hIcc hz)
    have hg_abs : |g (x, z)| = g (x, z) := abs_of_pos (h_basic.pos_eps.trans_le hg_pos)
    rw [abs_div, hg_abs]
    exact div_le_div₀ hMk_nn (hMk x hx z hz) h_basic.pos_eps hg_pos
  · have hg1 := h_basic.g_bounds x (h_basic.Icc_subset_closedBall hx) z₁ (hIcc hz₁)
    have hg2 := h_basic.g_bounds x (h_basic.Icc_subset_closedBall hx) z₂ (hIcc hz₂)
    have hg1_pos : 0 < g (x, z₁) := h_basic.pos_eps.trans_le hg1.1
    have hg2_pos : 0 < g (x, z₂) := h_basic.pos_eps.trans_le hg2.1
    have hk_sub : |(d (x, z₁) - partialDerivFst g (x, z₁)) -
        (d (x, z₂) - partialDerivFst g (x, z₂))| ≤ (L_k : ℝ) * |z₁ - z₂| :=
      hLk x hx z₁ hz₁ z₂ hz₂
    have hg_sub : |g (x, z₁) - g (x, z₂)| ≤ (L_g : ℝ) * |z₁ - z₂| := by
      simpa only [Real.dist_eq, dist_prod_same_left] using
        hg_lip.dist_le_mul (x, z₁) ⟨h_basic.Icc_subset_J hx, hIcc hz₁⟩
          (x, z₂) ⟨h_basic.Icc_subset_J hx, hIcc hz₂⟩
    have hnum_eq :
        (d (x, z₁) - partialDerivFst g (x, z₁)) / g (x, z₁) -
          (d (x, z₂) - partialDerivFst g (x, z₂)) / g (x, z₂) =
        (((d (x, z₁) - partialDerivFst g (x, z₁)) -
            (d (x, z₂) - partialDerivFst g (x, z₂))) * g (x, z₂) +
          (d (x, z₂) - partialDerivFst g (x, z₂)) * (g (x, z₂) - g (x, z₁))) /
          (g (x, z₁) * g (x, z₂)) := by
      field_simp [hg1_pos.ne', hg2_pos.ne']
      ring
    rw [hnum_eq, abs_div, abs_of_pos (mul_pos hg1_pos hg2_pos)]
    have hnum_le :
        |((d (x, z₁) - partialDerivFst g (x, z₁)) -
            (d (x, z₂) - partialDerivFst g (x, z₂))) * g (x, z₂) +
          (d (x, z₂) - partialDerivFst g (x, z₂)) * (g (x, z₂) - g (x, z₁))| ≤
        ((L_k : ℝ) * K + M_k * (L_g : ℝ)) * |z₁ - z₂| := by
      calc
        |((d (x, z₁) - partialDerivFst g (x, z₁)) -
            (d (x, z₂) - partialDerivFst g (x, z₂))) * g (x, z₂) +
          (d (x, z₂) - partialDerivFst g (x, z₂)) * (g (x, z₂) - g (x, z₁))|
            ≤ |((d (x, z₁) - partialDerivFst g (x, z₁)) -
                  (d (x, z₂) - partialDerivFst g (x, z₂))) * g (x, z₂)| +
                |(d (x, z₂) - partialDerivFst g (x, z₂)) * (g (x, z₂) - g (x, z₁))| :=
              abs_add_le _ _
        _ = |(d (x, z₁) - partialDerivFst g (x, z₁)) -
              (d (x, z₂) - partialDerivFst g (x, z₂))| * |g (x, z₂)| +
            |d (x, z₂) - partialDerivFst g (x, z₂)| * |g (x, z₂) - g (x, z₁)| := by
              rw [abs_mul, abs_mul]
        _ ≤ ((L_k : ℝ) * |z₁ - z₂|) * K + M_k * ((L_g : ℝ) * |z₁ - z₂|) := by
              refine add_le_add ?_ ?_
              · rw [abs_of_pos hg2_pos]
                exact mul_le_mul hk_sub hg2.2 hg2_pos.le (by positivity)
              · rw [abs_sub_comm (g (x, z₂))]
                exact mul_le_mul (hMk x hx z₂ hz₂) hg_sub (abs_nonneg _) hMk_nn
        _ = ((L_k : ℝ) * K + M_k * (L_g : ℝ)) * |z₁ - z₂| := by ring
    have hden_ge : ε ^ 2 ≤ g (x, z₁) * g (x, z₂) := by
      have : ε * ε ≤ g (x, z₁) * g (x, z₂) :=
        mul_le_mul hg1.1 hg2.1 h_basic.pos_eps.le hg1_pos.le
      linarith [sq ε]
    have hnum_nn : 0 ≤ ((L_k : ℝ) * K + M_k * (L_g : ℝ)) * |z₁ - z₂| :=
      mul_nonneg (add_nonneg (mul_nonneg L_k.coe_nonneg h_basic.pos_K.le)
        (mul_nonneg hMk_nn L_g.coe_nonneg)) (abs_nonneg _)
    have hdiv := div_le_div₀ hnum_nn hnum_le (sq_pos_of_pos h_basic.pos_eps) hden_ge
    change _ ≤ Lval * |z₁ - z₂|
    exact hdiv.trans_eq (by dsimp only [Lval]; ring)

private lemma intervalIntegrable_quot_on_Icc {I J : Set ℝ} {x₁ x₂ b ε K c₁ c₂ : ℝ}
    {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I)
    (hc : c₁ ≤ c₂) (hIcc : Icc c₁ c₂ ⊆ I)
    (hφ_Icc : ∀ s, φ s ∈ Icc c₁ c₂) :
    IntervalIntegrable (fun u ↦
        (d (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))) -
          partialDerivFst g
            (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u)))) /
          g (u, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u)))) volume x₁ x₂ := by
  obtain ⟨M_k, L_kg, -, -, hquot_bd, hquot_lip⟩ := exists_quot_bounds_on_Icc h_basic hc hIcc
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  let fInd : ℝ × ℝ → ℝ := fun p ↦
    if p.1 ∈ Icc x₁ x₂ then (d p - partialDerivFst g p) / g p else 0
  have hf_meas : ∀ z ∈ Icc c₁ c₂, Measurable fun x ↦ fInd (x, z) := fun z hz ↦ by
    have hd_cont : ContinuousOn (fun x ↦ d (x, z)) (Icc x₁ x₂) :=
      h_basic.continuousOn_d.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨h_basic.Icc_subset_J hx, hIcc hz⟩
    have hg_cont : ContinuousOn (fun x ↦ g (x, z)) (Icc x₁ x₂) :=
      hg_lip.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨h_basic.Icc_subset_J hx, hIcc hz⟩
    have hd_meas : Measurable ((Icc x₁ x₂).indicator fun x ↦ d (x, z)) :=
      measurable_indicator_of_continuousOn measurableSet_Icc hd_cont
    have hg_meas : Measurable ((Icc x₁ x₂).indicator fun x ↦ g (x, z)) :=
      measurable_indicator_of_continuousOn measurableSet_Icc hg_cont
    have heq : (fun x ↦ fInd (x, z)) = fun x ↦
        ((Icc x₁ x₂).indicator (fun u ↦ d (u, z)) x -
          (Icc x₁ x₂).indicator (fun u ↦ partialDerivFst g (u, z)) x) /
          (Icc x₁ x₂).indicator (fun u ↦ g (u, z)) x := by
      ext x
      dsimp only [fInd]
      split_ifs with hx
      · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx,
          sub_self, zero_div]
    rw [heq]
    exact (hd_meas.sub ((measurable_partialDerivFst_fst g z).indicator measurableSet_Icc)).div
      hg_meas
  have hf_lip : ∃ L : ℝ≥0, ∀ x ∈ Icc x₁ x₂, ∀ z₁ ∈ Icc c₁ c₂, ∀ z₂ ∈ Icc c₁ c₂,
      |fInd (x, z₁) - fInd (x, z₂)| ≤ L * |z₁ - z₂| :=
    ⟨L_kg, fun x hx z₁ hz₁ z₂ hz₂ ↦ by
      simpa only [fInd, hx, ↓reduceIte] using hquot_lip x hx z₁ hz₁ z₂ hz₂⟩
  have hf_bdd : ∃ M : ℝ, ∀ x ∈ Icc x₁ x₂, ∀ z ∈ Icc c₁ c₂, |fInd (x, z)| ≤ M :=
    ⟨M_k / ε, fun x hx z hz ↦ by
      simpa only [fInd, hx, ↓reduceIte] using hquot_bd x hx z hz⟩
  have hγ_cont : ContinuousOn
      (fun u ↦ φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI u))) (Icc x₁ x₂) :=
    (φ.continuous.comp (continuous_backTime h_basic.pos_horizon.le)).comp_continuousOn
      (continuousOn_charTime h_basic φ hφI)
  have hint := intervalIntegrable_comp_of_lipschitz_snd h_basic.lt_x.le hc hf_meas hf_lip hγ_cont
    (fun u _ ↦ hφ_Icc _) hf_bdd
  refine hint.congr (fun u hu ↦ ?_)
  rw [uIoc_of_le h_basic.lt_x.le] at hu
  simp only [fInd, Ioc_subset_Icc_self hu, ↓reduceIte]

/-- Interval-integrability of `s ↦ (d - D₁ g)(y_φ(s), φ(-s))` on `[0, τ(φ)]` for every
`φ : C([-h, 0], I)`. -/
theorem intervalIntegrable_maturationIntegrand {I J : Set ℝ} {x₁ x₂ b ε K : ℝ}
    {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) :
    IntervalIntegrable (fun s ↦
      d (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)) -
        partialDerivFst g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)))
      volume 0 (maturationDelay h_basic φ hφI) := by
  obtain ⟨c₁, c₂, hc, hIcc, hφ_Icc⟩ := exists_Icc_subset_of_continuousMap h_basic φ hφI
  exact (intervalIntegrable_comp_charFlow_iff_charTime h_basic φ hφI
    (fun p ↦ d p - partialDerivFst g p)).mp
    (intervalIntegrable_quot_on_Icc h_basic φ hφI hc hIcc hφ_Icc)

/-- Uniform global upper bound `|maturationFactorC0 h_basic φ hφI| ≤ K * exp(h * M_k)` when
`d - D₁ g` is uniformly bounded by `M_k` on `J ×ˢ I`. -/
theorem maturationFactorC0_le_of_bound {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ}
    {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    {M_k : ℝ} (hMk_nn : 0 ≤ M_k)
    (hMk : ∀ x ∈ J, ∀ z ∈ I, |d (x, z) - partialDerivFst g (x, z)| ≤ M_k)
    (φ : C(Icc (-maturationHorizon b K) 0, ℝ))
    (hφI : ∀ s : Icc (-maturationHorizon b K) 0, φ s ∈ I) :
    |maturationFactorC0 h_basic φ hφI| ≤ K * Real.exp (maturationHorizon b K * M_k) := by
  have hpos := maturationFactorC0_pos h_basic φ hφI
  rw [abs_of_pos hpos, maturationFactorC0_def]
  have hg_le : g (x₂, φ ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩) ≤ K :=
    h_basic.g_le_K (Metric.mem_closedBall_self h_basic.pos_b.le) (hφI _)
  have hint_bd : maturationExponentC0 h_basic φ hφI ≤ maturationHorizon b K * M_k := by
    rw [maturationExponentC0_def]
    have hτ := maturationDelay_mem_Icc h_basic φ hφI
    have hsub : Icc 0 (maturationDelay h_basic φ hφI) ⊆ Icc 0 (maturationHorizon b K) :=
      Icc_subset_Icc_right hτ.2
    have hle_τ : ∫ s in (0 : ℝ)..maturationDelay h_basic φ hφI,
        (d (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)) -
          partialDerivFst g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s))) ≤
        maturationDelay h_basic φ hφI * M_k := by
      have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦ M_k)
        (maturationDelay_pos h_basic φ hφI).le
        (intervalIntegrable_maturationIntegrand h_basic φ hφI)
        intervalIntegrable_const fun s hs ↦
          (le_abs_self _).trans (hMk _ (charFlow_mem_J h_basic φ hφI (hsub hs)) _ (hφI _))
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono
    exact hle_τ.trans (mul_le_mul_of_nonneg_right hτ.2 hMk_nn)
  exact mul_le_mul hg_le (Real.exp_le_exp.mpr hint_bd) (Real.exp_pos _).le h_basic.pos_K.le

/-- Uniform global upper bound `|maturationFactor h_basic u| ≤ K * exp(h * M_k)` when
`d - D₁ g` is uniformly bounded by `M_k` on `J ×ˢ I`. -/
theorem maturationFactor_le_of_bound {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ}
    {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    {M_k : ℝ} (hMk_nn : 0 ≤ M_k)
    (hMk : ∀ x ∈ J, ∀ z ∈ I, |d (x, z) - partialDerivFst g (x, z)| ≤ M_k)
    (u : ODE.IntervalH1 (-maturationHorizon b K) 0) :
    |maturationFactor h_basic u| ≤ K * Real.exp (maturationHorizon b K * M_k) := by
  classical
  rw [maturationFactor_def]
  split_ifs with hu
  · exact maturationFactorC0_le_of_bound h_basic hMk_nn hMk _ (Set.range_subset_iff.mp hu)
  · rw [abs_zero]
    exact mul_nonneg h_basic.pos_K.le (Real.exp_pos _).le

end IntegrabilityAndBounds

/-! ### 3. Continuity Without $V_\alpha$ and Repaired Slicewise Lipschitz `\label{GLip}` -/

section ContinuityAndLipschitz

private lemma abs_exp_sub_exp_le_of_le {a b B : ℝ} (ha : a ≤ B) (hb : b ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.exp) (C := Real.exp B)
    (fun _ _ ↦ Real.differentiableAt_exp)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, Real.deriv_exp, abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr ht)
    (convex_Iic B) hb ha
  simpa only [Real.norm_eq_abs] using hm

private lemma norm_rep_sub_le_sobolev {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ}
    {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (u v : ODE.IntervalH1 (-maturationHorizon b K) 0) :
    ‖TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u -
        TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) v‖ ≤
      TauCeti.sobolevIntervalConst (maturationHorizon b K) * ‖u - v‖ := by
  have hneg := neg_lt_zero.mpr h_basic.pos_horizon
  rw [← map_sub]
  have h := TauCeti.W1p.norm_intervalRepresentativeL_le_sobolevIntervalConst hneg (u - v)
  rwa [show (0 : ℝ) - (-maturationHorizon b K) = maturationHorizon b K by ring] at h

/-- Continuity of `maturationExponent` at every `u` with continuous representative mapping into
`I`, proved without $V_\alpha$ via change of variables along `charTime` and dominated convergence.
-/
theorem continuousAt_maturationExponent_of_range_subset {I J : Set ℝ} {x₁ x₂ b ε K : ℝ}
    {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    {u : ODE.IntervalH1 (-maturationHorizon b K) 0}
    (hu : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I) :
    ContinuousAt (maturationExponent h_basic) u := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  obtain ⟨δ, c₁, c₂, hδ_pos, hc, hIcc, hball_Icc⟩ :=
    exists_delta_Icc_subset_of_range_subset h_basic hu
  obtain ⟨M_k, L_kg, -, -, hquot_bd, hquot_lip⟩ := exists_quot_bounds_on_Icc h_basic hc hIcc
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  rw [ContinuousAt, Filter.tendsto_iff_seq_tendsto]
  intro v hv
  classical
  let w : ℕ → ODE.IntervalH1 (-maturationHorizon b K) 0 := fun n ↦
    if dist (TauCeti.W1p.intervalRepresentativeL hneg (v n))
        (TauCeti.W1p.intervalRepresentativeL hneg u) ≤ δ then v n else u
  have hw_ev : ∀ᶠ n in atTop, w n = v n := by
    let C_sob := TauCeti.sobolevIntervalConst (maturationHorizon b K)
    have hCsob_pos : 0 < max C_sob 1 := by positivity
    have hball_mem : Metric.ball u (δ / max C_sob 1) ∈ 𝓝 u :=
      Metric.ball_mem_nhds u (div_pos hδ_pos hCsob_pos)
    refine (hv.eventually hball_mem).mono fun n hn ↦ ?_
    have hle : dist (TauCeti.W1p.intervalRepresentativeL hneg (v n))
        (TauCeti.W1p.intervalRepresentativeL hneg u) ≤ C_sob * ‖v n - u‖ := by
      rw [dist_eq_norm]; exact norm_rep_sub_le_sobolev h_basic (v n) u
    have hdist : dist (v n) u < δ / max C_sob 1 := Metric.mem_ball.mp hn
    rw [dist_eq_norm] at hdist
    have hle_δ : dist (TauCeti.W1p.intervalRepresentativeL hneg (v n))
        (TauCeti.W1p.intervalRepresentativeL hneg u) ≤ δ :=
      calc dist (TauCeti.W1p.intervalRepresentativeL hneg (v n))
            (TauCeti.W1p.intervalRepresentativeL hneg u)
          ≤ C_sob * ‖v n - u‖ := hle
        _ ≤ max C_sob 1 * ‖v n - u‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg _)
        _ ≤ max C_sob 1 * (δ / max C_sob 1) := mul_le_mul_of_nonneg_left hdist.le hCsob_pos.le
        _ = δ := mul_div_cancel₀ δ hCsob_pos.ne'
    simp only [w, hle_δ, ↓reduceIte]
  have hw_mem : ∀ n,
      dist (TauCeti.W1p.intervalRepresentativeL hneg (w n))
        (TauCeti.W1p.intervalRepresentativeL hneg u) ≤ δ := fun n ↦ by
    dsimp only [w]; split_ifs with h
    · exact h
    · rw [dist_self]; exact hδ_pos.le
  have hw_range : ∀ n, Set.range (TauCeti.W1p.intervalRepresentativeL hneg (w n)) ⊆ I :=
    fun n ↦ Set.range_subset_iff.mpr fun s ↦ hIcc (hball_Icc (w n) (hw_mem n) s)
  have hw_tendsto : Tendsto w atTop (𝓝 u) :=
    hv.congr' (hw_ev.mono fun _ h ↦ h.symm)
  have hw_norm_tendsto : Tendsto
      (fun n ↦ ‖TauCeti.W1p.intervalRepresentativeL hneg (w n) -
        TauCeti.W1p.intervalRepresentativeL hneg u‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ TauCeti.sobolevIntervalConst (maturationHorizon b K) * ‖w n - u‖)
        atTop (𝓝 (TauCeti.sobolevIntervalConst (maturationHorizon b K) * 0)) := by
      refine tendsto_const_nhds.mul ?_
      simpa only [← dist_eq_norm, dist_self] using (tendsto_iff_dist_tendsto_zero.mp hw_tendsto)
    rw [mul_zero] at h0
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_rep_sub_le_sobolev h_basic (w n) u) h0
  let φ := TauCeti.W1p.intervalRepresentativeL hneg u
  let hφI := Set.range_subset_iff.mp hu
  let F : ℕ → ℝ → ℝ := fun n x ↦
    let ψ := TauCeti.W1p.intervalRepresentativeL hneg (w n)
    let hψI := Set.range_subset_iff.mp (hw_range n)
    let z := ψ (backTime h_basic.pos_horizon.le (charTime h_basic ψ hψI x))
    (d (x, z) - partialDerivFst g (x, z)) / g (x, z)
  let Flim : ℝ → ℝ := fun x ↦
    let z := φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x))
    (d (x, z) - partialDerivFst g (x, z)) / g (x, z)
  have hF_int : ∀ n, IntervalIntegrable (F n) volume x₁ x₂ := fun n ↦
    intervalIntegrable_quot_on_Icc h_basic _ (Set.range_subset_iff.mp (hw_range n)) hc hIcc
      (hball_Icc (w n) (hw_mem n))
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioc x₁ x₂)) := fun n ↦
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h_basic.lt_x.le).mp (hF_int n)).1
  have hbound_int : Integrable (fun _ : ℝ ↦ M_k / ε) (volume.restrict (Ioc x₁ x₂)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hF_bd : ∀ n, ∀ᵐ x ∂(volume.restrict (Ioc x₁ x₂)), ‖F n x‖ ≤ M_k / ε := fun n ↦
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact hquot_bd x (Ioc_subset_Icc_self hx) _ (hball_Icc (w n) (hw_mem n) _)
  have hF_lim : ∀ᵐ x ∂(volume.restrict (Ioc x₁ x₂)), Tendsto (fun n ↦ F n x) atTop (𝓝 (Flim x)) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
      have hxIcc : x ∈ Icc x₁ x₂ := Ioc_subset_Icc_self hx
      let C_s : ℝ :=
        (L_g : ℝ) * maturationHorizon b K * Real.exp ((L_g : ℝ) * maturationHorizon b K) / ε
      have hs_tendsto : Tendsto (fun n ↦
          backTime h_basic.pos_horizon.le
            (charTime h_basic (TauCeti.W1p.intervalRepresentativeL hneg (w n))
              (Set.range_subset_iff.mp (hw_range n)) x))
          atTop (𝓝 (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x))) := by
        refine (continuous_backTime h_basic.pos_horizon.le).continuousAt.tendsto.comp ?_
        rw [tendsto_iff_dist_tendsto_zero]
        have h0 : Tendsto (fun n ↦
            C_s * ‖TauCeti.W1p.intervalRepresentativeL hneg (w n) - φ‖) atTop (𝓝 (C_s * 0)) :=
          tendsto_const_nhds.mul hw_norm_tendsto
        rw [mul_zero] at h0
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) h0
        rw [Real.dist_eq]
        exact abs_charTime_sub_le h_basic _ φ (Set.range_subset_iff.mp (hw_range n)) hφI hg_lip
          hxIcc
      have hz_tendsto : Tendsto (fun n ↦
          TauCeti.W1p.intervalRepresentativeL hneg (w n)
            (backTime h_basic.pos_horizon.le
              (charTime h_basic (TauCeti.W1p.intervalRepresentativeL hneg (w n))
                (Set.range_subset_iff.mp (hw_range n)) x)))
          atTop (𝓝 (φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x)))) := by
        have h1 : Tendsto (fun n ↦
            ‖TauCeti.W1p.intervalRepresentativeL hneg (w n)
                (backTime h_basic.pos_horizon.le
                  (charTime h_basic (TauCeti.W1p.intervalRepresentativeL hneg (w n))
                    (Set.range_subset_iff.mp (hw_range n)) x)) -
              φ (backTime h_basic.pos_horizon.le
                (charTime h_basic (TauCeti.W1p.intervalRepresentativeL hneg (w n))
                  (Set.range_subset_iff.mp (hw_range n)) x))‖) atTop (𝓝 0) :=
          squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun n ↦ (TauCeti.W1p.intervalRepresentativeL hneg (w n) - φ).norm_coe_le_norm _)
            hw_norm_tendsto
        have h2 : Tendsto (fun n ↦
            φ (backTime h_basic.pos_horizon.le
              (charTime h_basic (TauCeti.W1p.intervalRepresentativeL hneg (w n))
                (Set.range_subset_iff.mp (hw_range n)) x)))
            atTop (𝓝 (φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x)))) :=
          φ.continuous.continuousAt.tendsto.comp hs_tendsto
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have h2' : Tendsto (fun n ↦
            ‖φ (backTime h_basic.pos_horizon.le
                (charTime h_basic (TauCeti.W1p.intervalRepresentativeL hneg (w n))
                  (Set.range_subset_iff.mp (hw_range n)) x)) -
              φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x))‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp h2
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using h1.add h2')
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [tendsto_iff_dist_tendsto_zero]
      have hL_tend : Tendsto (fun n ↦ (L_kg : ℝ) *
          dist (TauCeti.W1p.intervalRepresentativeL hneg (w n)
              (backTime h_basic.pos_horizon.le
                (charTime h_basic (TauCeti.W1p.intervalRepresentativeL hneg (w n))
                  (Set.range_subset_iff.mp (hw_range n)) x)))
            (φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x)))) atTop
          (𝓝 ((L_kg : ℝ) * 0)) :=
        tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hz_tendsto)
      rw [mul_zero] at hL_tend
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hL_tend
      rw [Real.dist_eq]
      exact hquot_lip x hxIcc _ (hball_Icc (w n) (hw_mem n) _) _
        (hball_Icc u (by rw [dist_self]; exact hδ_pos.le) _)
  have hint_tend := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ ↦ M_k / ε) hF_meas hbound_int hF_bd hF_lim
  have heq_w : (fun n ↦ maturationExponent h_basic (w n)) =
      fun n ↦ ∫ x in Ioc x₁ x₂, F n x := by
    ext n
    rw [maturationExponent_eq h_basic (hw_range n), maturationExponentC0_eq_integral_charTime,
      intervalIntegral.integral_of_le h_basic.lt_x.le]
  have heq_u : maturationExponent h_basic u = ∫ x in Ioc x₁ x₂, Flim x := by
    rw [maturationExponent_eq h_basic hu, maturationExponentC0_eq_integral_charTime,
      intervalIntegral.integral_of_le h_basic.lt_x.le]
  have hw_exp_tend : Tendsto (fun n ↦ maturationExponent h_basic (w n)) atTop
      (𝓝 (maturationExponent h_basic u)) := by
    rw [heq_w, heq_u]; exact hint_tend
  exact hw_exp_tend.congr' (hw_ev.mono fun n hn ↦ by simp only [comp_apply, hn])

/-- Continuity of `maturationFactor` at every `u` with continuous representative mapping into `I`
(without bounded weak-derivative restriction $V_\alpha$). -/
theorem continuousAt_maturationFactor_of_range_subset {I J : Set ℝ} {x₁ x₂ b ε K : ℝ}
    {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    {u : ODE.IntervalH1 (-maturationHorizon b K) 0}
    (hu : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆ I) :
    ContinuousAt (maturationFactor h_basic) u := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  obtain ⟨δ, c₁, c₂, hδ_pos, -, hIcc, hball_Icc⟩ :=
    exists_delta_Icc_subset_of_range_subset h_basic hu
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  let s₀ : Icc (-maturationHorizon b K) 0 :=
    ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩
  have hpt_cont : ContinuousAt
      (fun v : ODE.IntervalH1 (-maturationHorizon b K) 0 ↦
        TauCeti.W1p.intervalRepresentativeL hneg v s₀) u := by
    refine Metric.continuousAt_iff.mpr fun η hη ↦ ?_
    let C_sob := TauCeti.sobolevIntervalConst (maturationHorizon b K)
    refine ⟨η / max C_sob 1, div_pos hη (by positivity), fun {v} hv ↦ ?_⟩
    have hpt : |TauCeti.W1p.intervalRepresentativeL hneg v s₀ -
        TauCeti.W1p.intervalRepresentativeL hneg u s₀| ≤ C_sob * ‖v - u‖ :=
      (ContinuousMap.norm_coe_le_norm (TauCeti.W1p.intervalRepresentativeL hneg v -
        TauCeti.W1p.intervalRepresentativeL hneg u) s₀).trans (norm_rep_sub_le_sobolev h_basic v u)
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hv
    have hmax : 0 < max C_sob 1 := by positivity
    calc |TauCeti.W1p.intervalRepresentativeL hneg v s₀ -
          TauCeti.W1p.intervalRepresentativeL hneg u s₀|
        ≤ max C_sob 1 * ‖v - u‖ := hpt.trans (mul_le_mul_of_nonneg_right (le_max_left _ 1)
            (norm_nonneg _))
      _ < max C_sob 1 * (η / max C_sob 1) := mul_lt_mul_of_pos_left hv hmax
      _ = η := mul_div_cancel₀ η hmax.ne'
  have hg_cont : ContinuousAt
      (fun v : ODE.IntervalH1 (-maturationHorizon b K) 0 ↦
        g (x₂, TauCeti.W1p.intervalRepresentativeL hneg v s₀)) u := by
    have hpair : ContinuousAt
        (fun v : ODE.IntervalH1 (-maturationHorizon b K) 0 ↦
          (x₂, TauCeti.W1p.intervalRepresentativeL hneg v s₀)) u :=
      continuousAt_const.prodMk hpt_cont
    have hx₂I : (x₂, TauCeti.W1p.intervalRepresentativeL hneg u s₀) ∈ J ×ˢ I :=
      ⟨h_basic.closedBall_subset_J (Metric.mem_closedBall_self h_basic.pos_b.le),
        hu (mem_range_self _)⟩
    have hJ_nhds : J ×ˢ I ∈ 𝓝 (x₂, TauCeti.W1p.intervalRepresentativeL hneg u s₀) :=
      (h_basic.isOpen_J.prod h_basic.isOpen_I).mem_nhds hx₂I
    have hg_at : ContinuousAt g (x₂, TauCeti.W1p.intervalRepresentativeL hneg u s₀) :=
      (hg_lip.continuousOn _ hx₂I).continuousAt hJ_nhds
    exact ContinuousAt.comp (g := g)
      (f := fun v ↦ (x₂, TauCeti.W1p.intervalRepresentativeL hneg v s₀)) hg_at hpair
  have hprod_cont : ContinuousAt
      (fun v : ODE.IntervalH1 (-maturationHorizon b K) 0 ↦
        g (x₂, TauCeti.W1p.intervalRepresentativeL hneg v s₀) *
          Real.exp (maturationExponent h_basic v)) u :=
    hg_cont.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_maturationExponent_of_range_subset h_basic hu))
  refine hprod_cont.congr ?_
  let C_sob := TauCeti.sobolevIntervalConst (maturationHorizon b K)
  have hCsob_pos : 0 < max C_sob 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds u (div_pos hδ_pos hCsob_pos)] with v hv
  have hv_ball : dist (TauCeti.W1p.intervalRepresentativeL hneg v)
      (TauCeti.W1p.intervalRepresentativeL hneg u) ≤ δ := by
    rw [dist_eq_norm]
    have hdist : dist v u < δ / max C_sob 1 := Metric.mem_ball.mp hv
    rw [dist_eq_norm] at hdist
    calc ‖TauCeti.W1p.intervalRepresentativeL hneg v -
          TauCeti.W1p.intervalRepresentativeL hneg u‖
        ≤ C_sob * ‖v - u‖ := norm_rep_sub_le_sobolev h_basic v u
      _ ≤ max C_sob 1 * ‖v - u‖ := mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg _)
      _ ≤ max C_sob 1 * (δ / max C_sob 1) := mul_le_mul_of_nonneg_left hdist.le hCsob_pos.le
      _ = δ := mul_div_cancel₀ δ hCsob_pos.ne'
  have hv_range : Set.range (TauCeti.W1p.intervalRepresentativeL hneg v) ⊆ I :=
    Set.range_subset_iff.mpr fun s ↦ hIcc (hball_Icc v hv_ball s)
  rw [maturationFactor_eq h_basic hv_range, maturationFactorC0_def,
    maturationExponent_eq h_basic hv_range]

/-- Continuity of `maturationFactor` on `{u | Set.range (rep u) ⊆ I}` (without $V_\alpha$). -/
theorem continuousOn_maturationFactor {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ}
    {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    ContinuousOn (maturationFactor h_basic)
      {u : ODE.IntervalH1 (-maturationHorizon b K) 0 |
        Set.range (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u) ⊆
          I} :=
  fun _ hu ↦ (continuousAt_maturationFactor_of_range_subset h_basic hu).continuousWithinAt

/-- Slicewise Lipschitz continuity of `maturationFactor` on
`HasBoundedWeakDeriv α ∩ {u | ∀ s, rep u s ∈ Icc c₁ c₂}` (`\label{GLip}` repaired under
`IsBasicAssumptions`). -/
theorem lipschitzOnWith_maturationFactor_on_Icc {I J : Set ℝ} {x₁ x₂ b ε K c₁ c₂ α : ℝ}
    {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (hc : c₁ ≤ c₂) (hIcc : Icc c₁ c₂ ⊆ I) (hα : 0 ≤ α) :
    ∃ C : ℝ≥0, LipschitzOnWith C (maturationFactor h_basic)
      ({u : ODE.IntervalH1 (-maturationHorizon b K) 0 | ODE.HasBoundedWeakDeriv α u} ∩
        {u : ODE.IntervalH1 (-maturationHorizon b K) 0 |
          ∀ s : Icc (-maturationHorizon b K) 0,
            TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u s ∈
              Icc c₁ c₂}) := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  obtain ⟨M_k, L_kg, -, -, hquot_bd, hquot_lip⟩ := exists_quot_bounds_on_Icc h_basic hc hIcc
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  let C_sob := TauCeti.sobolevIntervalConst (maturationHorizon b K)
  have hCsob_nn : 0 ≤ C_sob := by
    have : 1 < C_sob := TauCeti.one_lt_sobolevIntervalConst h_basic.pos_horizon
    linarith
  let C_s : ℝ :=
    (L_g : ℝ) * maturationHorizon b K * Real.exp ((L_g : ℝ) * maturationHorizon b K) / ε
  let L_exp : ℝ := (x₂ - x₁) * (L_kg : ℝ) * (α * C_s + 1) * C_sob
  let B : ℝ := (x₂ - x₁) * (M_k / ε)
  let Cval : ℝ := K * Real.exp B * L_exp + (L_g : ℝ) * C_sob * Real.exp B
  have hL_exp_nn : 0 ≤ L_exp := by
    have hx : 0 ≤ x₂ - x₁ := sub_nonneg.mpr h_basic.lt_x.le
    have hCs : 0 ≤ C_s :=
      div_nonneg (mul_nonneg (mul_nonneg L_g.coe_nonneg h_basic.pos_horizon.le)
        (Real.exp_pos _).le) h_basic.pos_eps.le
    positivity
  have hCval_nn : 0 ≤ Cval := by
    have hK := h_basic.pos_K.le
    positivity
  refine ⟨⟨Cval, hCval_nn⟩, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  have huI : Set.range (TauCeti.W1p.intervalRepresentativeL hneg u) ⊆ I :=
    Set.range_subset_iff.mpr fun s ↦ hIcc (hu.2 s)
  have hvI : Set.range (TauCeti.W1p.intervalRepresentativeL hneg v) ⊆ I :=
    Set.range_subset_iff.mpr fun s ↦ hIcc (hv.2 s)
  let φ := TauCeti.W1p.intervalRepresentativeL hneg u
  let ψ := TauCeti.W1p.intervalRepresentativeL hneg v
  let hφI := Set.range_subset_iff.mp huI
  let hψI := Set.range_subset_iff.mp hvI
  have hrep_lip : LipschitzWith ⟨α, hα⟩ φ :=
    (ODE.hasBoundedWeakDeriv_iff_lipschitzWith hneg hα u).mp hu.1
  have h_int_u := intervalIntegrable_quot_on_Icc h_basic φ hφI hc hIcc hu.2
  have h_int_v := intervalIntegrable_quot_on_Icc h_basic ψ hψI hc hIcc hv.2
  have hGu_bd : maturationExponentC0 h_basic φ hφI ≤ B := by
    rw [maturationExponentC0_eq_integral_charTime]
    have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦ M_k / ε) h_basic.lt_x.le
      h_int_u intervalIntegrable_const fun x hx ↦
        (le_abs_self _).trans (hquot_bd x hx _ (hu.2 _))
    simpa only [B, intervalIntegral.integral_const, smul_eq_mul, mul_comm (x₂ - x₁)] using hmono
  have hGv_bd : maturationExponentC0 h_basic ψ hψI ≤ B := by
    rw [maturationExponentC0_eq_integral_charTime]
    have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦ M_k / ε) h_basic.lt_x.le
      h_int_v intervalIntegrable_const fun x hx ↦
        (le_abs_self _).trans (hquot_bd x hx _ (hv.2 _))
    simpa only [B, intervalIntegral.integral_const, smul_eq_mul, mul_comm (x₂ - x₁)] using hmono
  have hG_sub : |maturationExponentC0 h_basic φ hφI - maturationExponentC0 h_basic ψ hψI| ≤
      L_exp * ‖u - v‖ := by
    rw [maturationExponentC0_eq_integral_charTime, maturationExponentC0_eq_integral_charTime,
      ← intervalIntegral.integral_sub h_int_u h_int_v]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (a := x₁) (b := x₂) (μ := volume) (f := fun x ↦
        (d (x, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x))) -
          partialDerivFst g
            (x, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x)))) /
          g (x, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x))) -
        (d (x, ψ (backTime h_basic.pos_horizon.le (charTime h_basic ψ hψI x))) -
          partialDerivFst g
            (x, ψ (backTime h_basic.pos_horizon.le (charTime h_basic ψ hψI x)))) /
          g (x, ψ (backTime h_basic.pos_horizon.le (charTime h_basic ψ hψI x))))
      h_basic.lt_x.le
    simp only [Real.norm_eq_abs] at hnorm
    have hpt_bd : ∀ x ∈ Icc x₁ x₂,
        |(d (x, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x))) -
            partialDerivFst g
              (x, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x)))) /
            g (x, φ (backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x))) -
          (d (x, ψ (backTime h_basic.pos_horizon.le (charTime h_basic ψ hψI x))) -
            partialDerivFst g
              (x, ψ (backTime h_basic.pos_horizon.le (charTime h_basic ψ hψI x)))) /
            g (x, ψ (backTime h_basic.pos_horizon.le (charTime h_basic ψ hψI x)))| ≤
          (L_kg : ℝ) * (α * C_s + 1) * C_sob * ‖u - v‖ := fun x hx ↦ by
      let s₁ := backTime h_basic.pos_horizon.le (charTime h_basic φ hφI x)
      let s₂ := backTime h_basic.pos_horizon.le (charTime h_basic ψ hψI x)
      have hq := hquot_lip x hx (φ s₁) (hu.2 s₁) (ψ s₂) (hv.2 s₂)
      have hz₁ : |φ s₁ - φ s₂| ≤ α * (C_s * ‖φ - ψ‖) := by
        have h1 : |φ s₁ - φ s₂| ≤ α * dist s₁ s₂ := by
          rw [← Real.dist_eq]
          exact hrep_lip.dist_le_mul s₁ s₂
        have h2 : dist s₁ s₂ ≤ |charTime h_basic φ hφI x - charTime h_basic ψ hψI x| := by
          dsimp only [s₁, s₂]
          rw [Subtype.dist_eq, Real.dist_eq, backTime_def, backTime_def]
          have hp := (LipschitzWith.projIcc (neg_nonpos.mpr h_basic.pos_horizon.le)).dist_le_mul
            (-charTime h_basic φ hφI x) (-charTime h_basic ψ hψI x)
          rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_neg_neg, Real.dist_eq] at hp
          exact hp
        have h3 := abs_charTime_sub_le h_basic φ ψ hφI hψI hg_lip hx
        exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hα)
      have hz₂ : |φ s₂ - ψ s₂| ≤ ‖φ - ψ‖ := by
        simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using (φ - ψ).norm_coe_le_norm s₂
      have hz_tri : |φ s₁ - ψ s₂| ≤ (α * C_s + 1) * (C_sob * ‖u - v‖) := by
        have hsub := (abs_sub_le (φ s₁) (φ s₂) (ψ s₂)).trans (add_le_add hz₁ hz₂)
        have hsob := norm_rep_sub_le_sobolev h_basic u v
        have hnn : 0 ≤ α * C_s + 1 := by
          have hCs : 0 ≤ C_s :=
            div_nonneg (mul_nonneg (mul_nonneg L_g.coe_nonneg h_basic.pos_horizon.le)
              (Real.exp_pos _).le) h_basic.pos_eps.le
          positivity
        calc |φ s₁ - ψ s₂| ≤ (α * C_s + 1) * ‖φ - ψ‖ := by linarith
          _ ≤ (α * C_s + 1) * (C_sob * ‖u - v‖) := mul_le_mul_of_nonneg_left hsob hnn
      calc _ ≤ (L_kg : ℝ) * |φ s₁ - ψ s₂| := hq
        _ ≤ (L_kg : ℝ) * ((α * C_s + 1) * (C_sob * ‖u - v‖)) :=
            mul_le_mul_of_nonneg_left hz_tri L_kg.coe_nonneg
        _ = (L_kg : ℝ) * (α * C_s + 1) * C_sob * ‖u - v‖ := by ring
    have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦
        (L_kg : ℝ) * (α * C_s + 1) * C_sob * ‖u - v‖) h_basic.lt_x.le (h_int_u.sub h_int_v).abs
      intervalIntegrable_const hpt_bd
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hnorm.trans (hmono.trans_eq (by simp only [L_exp]; ring))
  let s₀ : Icc (-maturationHorizon b K) 0 :=
    ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩
  rw [Real.dist_eq, dist_eq_norm, maturationFactor_eq h_basic huI, maturationFactor_eq h_basic hvI,
    maturationFactorC0_def, maturationFactorC0_def]
  have hg_sub : |g (x₂, φ s₀) - g (x₂, ψ s₀)| ≤ (L_g : ℝ) * C_sob * ‖u - v‖ := by
    have hd := hg_lip.dist_le_mul (x₂, φ s₀)
      ⟨h_basic.closedBall_subset_J (Metric.mem_closedBall_self h_basic.pos_b.le), hφI _⟩
      (x₂, ψ s₀)
      ⟨h_basic.closedBall_subset_J (Metric.mem_closedBall_self h_basic.pos_b.le), hψI _⟩
    rw [Real.dist_eq, dist_prod_same_left, Real.dist_eq] at hd
    have hpt : |φ s₀ - ψ s₀| ≤ C_sob * ‖u - v‖ :=
      (ContinuousMap.norm_coe_le_norm (φ - ψ) s₀).trans (norm_rep_sub_le_sobolev h_basic u v)
    calc |g (x₂, φ s₀) - g (x₂, ψ s₀)| ≤ (L_g : ℝ) * |φ s₀ - ψ s₀| := hd
      _ ≤ (L_g : ℝ) * (C_sob * ‖u - v‖) := mul_le_mul_of_nonneg_left hpt L_g.coe_nonneg
      _ = (L_g : ℝ) * C_sob * ‖u - v‖ := by ring
  have hg_bd : |g (x₂, φ s₀)| ≤ K := by
    have hgb := h_basic.g_bounds x₂ (Metric.mem_closedBall_self h_basic.pos_b.le) (φ s₀) (hφI _)
    rw [abs_of_pos (h_basic.pos_eps.trans_le hgb.1)]
    exact hgb.2
  have hexp_sub := (abs_exp_sub_exp_le_of_le hGu_bd hGv_bd).trans
    (mul_le_mul_of_nonneg_left hG_sub (Real.exp_pos B).le)
  have hexp_bd : |Real.exp (maturationExponentC0 h_basic ψ hψI)| ≤ Real.exp B := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hGv_bd
  have hprod_eq : g (x₂, φ s₀) * Real.exp (maturationExponentC0 h_basic φ hφI) -
      g (x₂, ψ s₀) * Real.exp (maturationExponentC0 h_basic ψ hψI) =
      g (x₂, φ s₀) * (Real.exp (maturationExponentC0 h_basic φ hφI) -
        Real.exp (maturationExponentC0 h_basic ψ hψI)) +
      (g (x₂, φ s₀) - g (x₂, ψ s₀)) * Real.exp (maturationExponentC0 h_basic ψ hψI) := by ring
  rw [hprod_eq]
  have htri : |g (x₂, φ s₀) * (Real.exp (maturationExponentC0 h_basic φ hφI) -
        Real.exp (maturationExponentC0 h_basic ψ hψI)) +
      (g (x₂, φ s₀) - g (x₂, ψ s₀)) * Real.exp (maturationExponentC0 h_basic ψ hψI)| ≤
      |g (x₂, φ s₀)| * |Real.exp (maturationExponentC0 h_basic φ hφI) -
        Real.exp (maturationExponentC0 h_basic ψ hψI)| +
      |g (x₂, φ s₀) - g (x₂, ψ s₀)| * |Real.exp (maturationExponentC0 h_basic ψ hψI)| := by
    rw [← abs_mul, ← abs_mul]
    exact abs_add_le _ _
  have h1 := mul_le_mul hg_bd hexp_sub (abs_nonneg _) h_basic.pos_K.le
  have h2 := mul_le_mul hg_sub hexp_bd (abs_nonneg _) (by positivity)
  have hcomb := htri.trans (add_le_add h1 h2)
  change _ ≤ Cval * ‖u - v‖
  exact hcomb.trans_eq (by dsimp only [Cval]; ring)

/-- Slicewise Lipschitz continuity of `maturationFactor` on any open $C^0$-ball around `ϕ`
enclosed inside `[c₁, c₂] ⊆ I`. -/
theorem lipschitzOnWith_maturationFactor_c0Ball_of_Icc {I J : Set ℝ} {x₁ x₂ b ε K : ℝ}
    {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (ϕ : ODE.IntervalH1 (-maturationHorizon b K) 0) {δ c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (hIcc : Icc c₁ c₂ ⊆ I)
    (hball : ∀ ψ : ODE.IntervalH1 (-maturationHorizon b K) 0,
      dist (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ψ)
        (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ϕ) ≤ δ →
      ∀ s : Icc (-maturationHorizon b K) 0,
        TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ψ s ∈
          Icc c₁ c₂)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ C : ℝ≥0, LipschitzOnWith C (maturationFactor h_basic)
      ({u : ODE.IntervalH1 (-maturationHorizon b K) 0 |
          dist (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u)
            (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ϕ) < δ} ∩
        {u : ODE.IntervalH1 (-maturationHorizon b K) 0 | ODE.HasBoundedWeakDeriv α u}) := by
  obtain ⟨C, hC⟩ := lipschitzOnWith_maturationFactor_on_Icc h_basic hc hIcc hα
  refine ⟨C, hC.mono fun u hu ↦ ⟨hu.2, hball u hu.1.le⟩⟩

/-- Repaired local slicewise Lipschitz continuity `\label{GLip}` around any `ϕ` with range inside
`I`: there exists `δ > 0` such that `maturationFactor` is Lipschitz on the $C^0$-ball of radius
`δ` intersected with `V_α` for all `α ≥ 0`. -/
theorem lipschitzOnWith_maturationFactor_c0Ball {I J : Set ℝ} {x₁ x₂ b ε K : ℝ}
    {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    {ϕ : ODE.IntervalH1 (-maturationHorizon b K) 0}
    (hϕ : Set.range
      (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ϕ) ⊆ I) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 ≤ α →
      ∃ C : ℝ≥0, LipschitzOnWith C (maturationFactor h_basic)
        ({u : ODE.IntervalH1 (-maturationHorizon b K) 0 |
            dist (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u)
              (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ϕ) < δ} ∩
          {u : ODE.IntervalH1 (-maturationHorizon b K) 0 | ODE.HasBoundedWeakDeriv α u}) := by
  obtain ⟨δ, c₁, c₂, hδ_pos, hc, hIcc, hball⟩ :=
    exists_delta_Icc_subset_of_range_subset h_basic hϕ
  exact ⟨δ, hδ_pos, fun α hα ↦
    lipschitzOnWith_maturationFactor_c0Ball_of_Icc h_basic ϕ hc hIcc hball hα⟩

/-- When `I = univ`, for EVERY `ϕ`, `δ ≥ 0`, and `α ≥ 0`, `maturationFactor` is Lipschitz on the
$C^0$-ball of radius `δ` intersected with `V_α`. -/
theorem lipschitzOnWith_maturationFactor_c0Ball_univ {I J : Set ℝ} {x₁ x₂ b ε K : ℝ}
    {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (hI : I = univ) (ϕ : ODE.IntervalH1 (-maturationHorizon b K) 0) {δ α : ℝ} (hδ : 0 ≤ δ)
    (hα : 0 ≤ α) :
    ∃ C : ℝ≥0, LipschitzOnWith C (maturationFactor h_basic)
      ({u : ODE.IntervalH1 (-maturationHorizon b K) 0 |
          dist (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u)
            (TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) ϕ) < δ} ∩
        {u : ODE.IntervalH1 (-maturationHorizon b K) 0 | ODE.HasBoundedWeakDeriv α u}) := by
  obtain ⟨c₁, c₂, hc, hIcc, hball⟩ := exists_Icc_subset_of_c0ClosedBall_univ h_basic hI ϕ hδ
  exact lipschitzOnWith_maturationFactor_c0Ball_of_Icc h_basic ϕ hc hIcc hball hα

/-- Conditional recovery of the un-sliced `\label{GLip}` statement without `V_α` when
`d - partialDerivFst g` is additionally jointly `LocallyLipschitzOn` on `J ×ˢ I`. -/
theorem lipschitzOnWith_maturationFactor_of_locallyLipschitzOn {I J : Set ℝ}
    {x₁ x₂ b ε K c₁ c₂ : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g)
    (hdiff_lip : LocallyLipschitzOn (J ×ˢ I) (fun p ↦ d p - partialDerivFst g p))
    (hIcc : Icc c₁ c₂ ⊆ I) :
    ∃ C : ℝ≥0, LipschitzOnWith C (maturationFactor h_basic)
      {u : ODE.IntervalH1 (-maturationHorizon b K) 0 |
        ∀ s : Icc (-maturationHorizon b K) 0,
          TauCeti.W1p.intervalRepresentativeL (neg_lt_zero.mpr h_basic.pos_horizon) u s ∈
            Icc c₁ c₂} := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  obtain ⟨L_g, hg_lip⟩ := h_basic.exists_lipschitzOnWith_g
  obtain ⟨L_k, hLk⟩ :=
    (hdiff_lip.mono (prod_mono h_basic.closedBall_subset_J hIcc)).exists_lipschitzOnWith_of_compact
      ((isCompact_closedBall x₂ b).prod isCompact_Icc)
  obtain ⟨M_k, hMk_nn, hMk⟩ := exists_nonneg_abs_sub_partialDerivFst_le_of_isCompact
    h_basic.continuousOn_d h_basic.isOpen_J hg_lip (isCompact_closedBall x₂ b)
    h_basic.closedBall_subset_J isCompact_Icc hIcc
  let C_sob := TauCeti.sobolevIntervalConst (maturationHorizon b K)
  have hCsob_nn : 0 ≤ C_sob := by
    have : 1 < C_sob := TauCeti.one_lt_sobolevIntervalConst h_basic.pos_horizon
    linarith
  let h := maturationHorizon b K
  have hh_nn : 0 ≤ h := h_basic.pos_horizon.le
  let C_tau : ℝ :=
    ((L_g : ℝ) ^ 2 * (Real.sqrt h + (Real.sqrt h)⁻¹) *
        (∫ t in (0 : ℝ)..h, t * Real.exp ((L_g : ℝ) * t)) +
      (L_g : ℝ) * Real.sqrt h) / ε
  let L_y : ℝ := (L_g : ℝ) * h * Real.exp ((L_g : ℝ) * h)
  let L_exp : ℝ := h * (L_k : ℝ) * (L_y + 1) * C_sob + M_k * C_tau
  let B : ℝ := h * M_k
  let Cval : ℝ := K * Real.exp B * L_exp + (L_g : ℝ) * C_sob * Real.exp B
  have hLexp_nn : 0 ≤ L_exp := by
    have hLy : 0 ≤ L_y := mul_nonneg (mul_nonneg L_g.coe_nonneg hh_nn) (Real.exp_pos _).le
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..h, t * Real.exp ((L_g : ℝ) * t) :=
      intervalIntegral.integral_nonneg hh_nn fun t ht ↦ mul_nonneg ht.1 (Real.exp_pos _).le
    have hCtau : 0 ≤ C_tau := div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))) hint_nn)
      (mul_nonneg L_g.coe_nonneg (Real.sqrt_nonneg _))) h_basic.pos_eps.le
    positivity
  have hCval_nn : 0 ≤ Cval := by
    have hK := h_basic.pos_K.le
    positivity
  have hG_ordered : ∀ u v : ODE.IntervalH1 (-h) 0,
      ∀ (hu_mem : ∀ s, TauCeti.W1p.intervalRepresentativeL hneg u s ∈ Icc c₁ c₂)
        (hv_mem : ∀ s, TauCeti.W1p.intervalRepresentativeL hneg v s ∈ Icc c₁ c₂),
      maturationDelay h_basic (TauCeti.W1p.intervalRepresentativeL hneg u)
          (fun s ↦ hIcc (hu_mem s)) ≤
        maturationDelay h_basic (TauCeti.W1p.intervalRepresentativeL hneg v)
          (fun s ↦ hIcc (hv_mem s)) →
      |maturationExponentC0 h_basic (TauCeti.W1p.intervalRepresentativeL hneg u)
            (fun s ↦ hIcc (hu_mem s)) -
          maturationExponentC0 h_basic (TauCeti.W1p.intervalRepresentativeL hneg v)
            (fun s ↦ hIcc (hv_mem s))| ≤
        L_exp * ‖u - v‖ := fun u v hu_mem hv_mem hτ_le ↦ by
    let φ := TauCeti.W1p.intervalRepresentativeL hneg u
    let ψ := TauCeti.W1p.intervalRepresentativeL hneg v
    let hφI : ∀ s, φ s ∈ I := fun s ↦ hIcc (hu_mem s)
    let hψI : ∀ s, ψ s ∈ I := fun s ↦ hIcc (hv_mem s)
    let kφ : ℝ → ℝ := fun s ↦
      d (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s)) -
        partialDerivFst g (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s))
    let kψ : ℝ → ℝ := fun s ↦
      d (charFlow h_basic ψ hψI s, ψ (backTime h_basic.pos_horizon.le s)) -
        partialDerivFst g (charFlow h_basic ψ hψI s, ψ (backTime h_basic.pos_horizon.le s))
    let τu := maturationDelay h_basic φ hφI
    let τv := maturationDelay h_basic ψ hψI
    have hint_φ : IntervalIntegrable kφ volume 0 τu :=
      intervalIntegrable_maturationIntegrand h_basic φ hφI
    have hint_ψ_v : IntervalIntegrable kψ volume 0 τv :=
      intervalIntegrable_maturationIntegrand h_basic ψ hψI
    have hτv_Icc := maturationDelay_mem_Icc h_basic ψ hψI
    have hτu_Icc := maturationDelay_mem_Icc h_basic φ hφI
    have hint_ψ_u : IntervalIntegrable kψ volume 0 τu :=
      hint_ψ_v.mono_set (uIcc_subset_uIcc_left ((uIcc_of_le hτv_Icc.1).symm ▸ ⟨hτu_Icc.1, hτ_le⟩))
    have hint_ψ_uv : IntervalIntegrable kψ volume τu τv :=
      hint_ψ_v.mono_set (fun s hs ↦ by
        rw [uIcc_of_le hτ_le] at hs
        rw [uIcc_of_le hτv_Icc.1]
        exact ⟨hτu_Icc.1.trans hs.1, hs.2⟩)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_ψ_u hint_ψ_uv
    rw [maturationExponentC0_def, maturationExponentC0_def]
    have heq_sub : (∫ s in (0 : ℝ)..τu, kφ s) - (∫ s in (0 : ℝ)..τv, kψ s) =
        (∫ s in (0 : ℝ)..τu, (kφ s - kψ s)) - (∫ s in τu..τv, kψ s) := by
      rw [intervalIntegral.integral_sub hint_φ hint_ψ_u]
      linarith [hsplit]
    have hsub_eq :
        |(∫ s in (0 : ℝ)..τu, kφ s) - (∫ s in (0 : ℝ)..τv, kψ s)| =
          |(∫ s in (0 : ℝ)..τu, (kφ s - kψ s)) - (∫ s in τu..τv, kψ s)| :=
      congrArg abs heq_sub
    have htri := (hsub_eq ▸ abs_sub (∫ s in (0 : ℝ)..τu, (kφ s - kψ s)) (∫ s in τu..τv, kψ s))
    have hn1 := intervalIntegral.norm_integral_le_integral_norm
      (a := (0 : ℝ)) (b := τu) (μ := volume) (f := fun s ↦ kφ s - kψ s) hτu_Icc.1
    have hn2 := intervalIntegral.norm_integral_le_integral_norm
      (a := τu) (b := τv) (μ := volume) (f := kψ) hτ_le
    simp only [Real.norm_eq_abs] at hn1 hn2
    have hbd1 : ∫ s in (0 : ℝ)..τu, |kφ s - kψ s| ≤ h * (L_k : ℝ) * (L_y + 1) * ‖φ - ψ‖ := by
      have hsub : Icc 0 τu ⊆ Icc 0 h := Icc_subset_Icc_right hτu_Icc.2
      have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦
          (L_k : ℝ) * (L_y + 1) * ‖φ - ψ‖) hτu_Icc.1 (hint_φ.sub hint_ψ_u).abs
        intervalIntegrable_const fun s hs ↦ by
          have hs_h := hsub hs
          have hd := hLk.dist_le_mul
            (charFlow h_basic φ hφI s, φ (backTime h_basic.pos_horizon.le s))
            ⟨charFlow_mem_closedBall h_basic φ hφI hs_h, hu_mem _⟩
            (charFlow h_basic ψ hψI s, ψ (backTime h_basic.pos_horizon.le s))
            ⟨charFlow_mem_closedBall h_basic ψ hψI hs_h, hv_mem _⟩
          rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
          have hmax : max |charFlow h_basic φ hφI s - charFlow h_basic ψ hψI s|
              |φ (backTime h_basic.pos_horizon.le s) - ψ (backTime h_basic.pos_horizon.le s)| ≤
              (L_y + 1) * ‖φ - ψ‖ := by
            refine max_le ?_ ?_
            · have hy := abs_charFlow_sub_le h_basic φ ψ hφI hψI hg_lip hs_h
              have hs_exp : (L_g : ℝ) * ‖φ - ψ‖ * s * Real.exp ((L_g : ℝ) * s) ≤
                  L_y * ‖φ - ψ‖ := by
                have hnn : 0 ≤ (L_g : ℝ) * ‖φ - ψ‖ := by positivity
                calc (L_g : ℝ) * ‖φ - ψ‖ * s * Real.exp ((L_g : ℝ) * s)
                    ≤ (L_g : ℝ) * ‖φ - ψ‖ * h * Real.exp ((L_g : ℝ) * h) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hs_h.2 hnn)
                        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_h.2 L_g.coe_nonneg))
                        (Real.exp_pos _).le (mul_nonneg hnn h_basic.pos_horizon.le)
                  _ = L_y * ‖φ - ψ‖ := by ring
              linarith [norm_nonneg (φ - ψ)]
            · have hp : |φ (backTime h_basic.pos_horizon.le s) -
                  ψ (backTime h_basic.pos_horizon.le s)| ≤ ‖φ - ψ‖ := by
                simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
                  (φ - ψ).norm_coe_le_norm _
              have hLy : 0 ≤ L_y := mul_nonneg (mul_nonneg L_g.coe_nonneg h_basic.pos_horizon.le)
                (Real.exp_pos _).le
              linarith [mul_nonneg hLy (norm_nonneg (φ - ψ))]
          exact hd.trans (mul_le_mul_of_nonneg_left hmax L_k.coe_nonneg |>.trans_eq (by ring))
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hLy : 0 ≤ L_y := mul_nonneg (mul_nonneg L_g.coe_nonneg hh_nn) (Real.exp_pos _).le
      calc ∫ s in (0 : ℝ)..τu, |kφ s - kψ s|
          ≤ τu * ((L_k : ℝ) * (L_y + 1) * ‖φ - ψ‖) := hmono
        _ ≤ h * ((L_k : ℝ) * (L_y + 1) * ‖φ - ψ‖) :=
            mul_le_mul_of_nonneg_right hτu_Icc.2 (by positivity)
        _ = h * (L_k : ℝ) * (L_y + 1) * ‖φ - ψ‖ := by ring
    have hbd2 : ∫ s in τu..τv, |kψ s| ≤ M_k * C_tau * ‖u - v‖ := by
      have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦ M_k) hτ_le hint_ψ_uv.abs
        intervalIntegrable_const fun s hs ↦
          hMk _ (charFlow_mem_closedBall h_basic ψ hψI ⟨hτu_Icc.1.trans hs.1,
            hs.2.trans hτv_Icc.2⟩) _ (hv_mem _)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hτ_diff : τv - τu ≤ C_tau * ‖u - v‖ := by
        have hbase := abs_maturationDelayH1_sub_le h_basic hg_lip
          (Set.range_subset_iff.mpr fun s ↦ hIcc (hv_mem s))
          (Set.range_subset_iff.mpr fun s ↦ hIcc (hu_mem s))
        rw [maturationDelayH1_eq h_basic (Set.range_subset_iff.mpr fun s ↦ hIcc (hv_mem s)),
          maturationDelayH1_eq h_basic (Set.range_subset_iff.mpr fun s ↦ hIcc (hu_mem s)),
          abs_of_nonneg (sub_nonneg.mpr hτ_le), norm_sub_rev] at hbase
        exact hbase
      calc ∫ s in τu..τv, |kψ s| ≤ (τv - τu) * M_k := hmono
        _ ≤ (C_tau * ‖u - v‖) * M_k := mul_le_mul_of_nonneg_right hτ_diff hMk_nn
        _ = M_k * C_tau * ‖u - v‖ := by ring
    have hsob : ‖φ - ψ‖ ≤ C_sob * ‖u - v‖ := norm_rep_sub_le_sobolev h_basic u v
    have hLy : 0 ≤ L_y := mul_nonneg (mul_nonneg L_g.coe_nonneg h_basic.pos_horizon.le)
      (Real.exp_pos _).le
    have hbd1' : h * (L_k : ℝ) * (L_y + 1) * ‖φ - ψ‖ ≤
        h * (L_k : ℝ) * (L_y + 1) * (C_sob * ‖u - v‖) :=
      mul_le_mul_of_nonneg_left hsob (by positivity)
    exact (htri.trans (add_le_add (hn1.trans (hbd1.trans hbd1')) (hn2.trans hbd2))).trans_eq
      (by dsimp only [L_exp]; ring)
  refine ⟨⟨Cval, hCval_nn⟩, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  have huI : Set.range (TauCeti.W1p.intervalRepresentativeL hneg u) ⊆ I :=
    Set.range_subset_iff.mpr fun s ↦ hIcc (hu s)
  have hvI : Set.range (TauCeti.W1p.intervalRepresentativeL hneg v) ⊆ I :=
    Set.range_subset_iff.mpr fun s ↦ hIcc (hv s)
  let φ := TauCeti.W1p.intervalRepresentativeL hneg u
  let ψ := TauCeti.W1p.intervalRepresentativeL hneg v
  let hφI := Set.range_subset_iff.mp huI
  let hψI := Set.range_subset_iff.mp hvI
  have hG_sub : |maturationExponentC0 h_basic φ hφI - maturationExponentC0 h_basic ψ hψI| ≤
      L_exp * ‖u - v‖ := by
    rcases le_total (maturationDelay h_basic φ hφI) (maturationDelay h_basic ψ hψI) with hle | hle
    · exact hG_ordered u v hu hv hle
    · rw [abs_sub_comm, norm_sub_rev]
      exact hG_ordered v u hv hu hle
  have hGu_bd : maturationExponentC0 h_basic φ hφI ≤ B := by
    rw [maturationExponentC0_def]
    have hτ := maturationDelay_mem_Icc h_basic φ hφI
    have hsub : Icc 0 (maturationDelay h_basic φ hφI) ⊆ Icc 0 h := Icc_subset_Icc_right hτ.2
    have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦ M_k)
      (maturationDelay_pos h_basic φ hφI).le (intervalIntegrable_maturationIntegrand h_basic φ hφI)
      intervalIntegrable_const fun s hs ↦
        (le_abs_self _).trans (hMk _ (charFlow_mem_closedBall h_basic φ hφI (hsub hs)) _ (hu _))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right hτ.2 hMk_nn)
  have hGv_bd : maturationExponentC0 h_basic ψ hψI ≤ B := by
    rw [maturationExponentC0_def]
    have hτ := maturationDelay_mem_Icc h_basic ψ hψI
    have hsub : Icc 0 (maturationDelay h_basic ψ hψI) ⊆ Icc 0 h := Icc_subset_Icc_right hτ.2
    have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦ M_k)
      (maturationDelay_pos h_basic ψ hψI).le (intervalIntegrable_maturationIntegrand h_basic ψ hψI)
      intervalIntegrable_const fun s hs ↦
        (le_abs_self _).trans (hMk _ (charFlow_mem_closedBall h_basic ψ hψI (hsub hs)) _ (hv _))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right hτ.2 hMk_nn)
  let s₀ : Icc (-h) 0 := ⟨0, right_mem_Icc.mpr (neg_nonpos.mpr h_basic.pos_horizon.le)⟩
  rw [Real.dist_eq, dist_eq_norm, maturationFactor_eq h_basic huI, maturationFactor_eq h_basic hvI,
    maturationFactorC0_def, maturationFactorC0_def]
  have hg_sub : |g (x₂, φ s₀) - g (x₂, ψ s₀)| ≤ (L_g : ℝ) * C_sob * ‖u - v‖ := by
    have hd := hg_lip.dist_le_mul (x₂, φ s₀)
      ⟨h_basic.closedBall_subset_J (Metric.mem_closedBall_self h_basic.pos_b.le), hφI _⟩
      (x₂, ψ s₀)
      ⟨h_basic.closedBall_subset_J (Metric.mem_closedBall_self h_basic.pos_b.le), hψI _⟩
    rw [Real.dist_eq, dist_prod_same_left, Real.dist_eq] at hd
    have hpt : |φ s₀ - ψ s₀| ≤ C_sob * ‖u - v‖ :=
      (ContinuousMap.norm_coe_le_norm (φ - ψ) s₀).trans (norm_rep_sub_le_sobolev h_basic u v)
    calc |g (x₂, φ s₀) - g (x₂, ψ s₀)| ≤ (L_g : ℝ) * |φ s₀ - ψ s₀| := hd
      _ ≤ (L_g : ℝ) * (C_sob * ‖u - v‖) := mul_le_mul_of_nonneg_left hpt L_g.coe_nonneg
      _ = (L_g : ℝ) * C_sob * ‖u - v‖ := by ring
  have hg_bd : |g (x₂, φ s₀)| ≤ K := by
    have hgb := h_basic.g_bounds x₂ (Metric.mem_closedBall_self h_basic.pos_b.le) (φ s₀) (hφI _)
    rw [abs_of_pos (h_basic.pos_eps.trans_le hgb.1)]
    exact hgb.2
  have hexp_sub := (abs_exp_sub_exp_le_of_le hGu_bd hGv_bd).trans
    (mul_le_mul_of_nonneg_left hG_sub (Real.exp_pos B).le)
  have hexp_bd : |Real.exp (maturationExponentC0 h_basic ψ hψI)| ≤ Real.exp B := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hGv_bd
  have hprod_eq : g (x₂, φ s₀) * Real.exp (maturationExponentC0 h_basic φ hφI) -
      g (x₂, ψ s₀) * Real.exp (maturationExponentC0 h_basic ψ hψI) =
      g (x₂, φ s₀) * (Real.exp (maturationExponentC0 h_basic φ hφI) -
        Real.exp (maturationExponentC0 h_basic ψ hψI)) +
      (g (x₂, φ s₀) - g (x₂, ψ s₀)) * Real.exp (maturationExponentC0 h_basic ψ hψI) := by ring
  rw [hprod_eq]
  have htri : |g (x₂, φ s₀) * (Real.exp (maturationExponentC0 h_basic φ hφI) -
        Real.exp (maturationExponentC0 h_basic ψ hψI)) +
      (g (x₂, φ s₀) - g (x₂, ψ s₀)) * Real.exp (maturationExponentC0 h_basic ψ hψI)| ≤
      |g (x₂, φ s₀)| * |Real.exp (maturationExponentC0 h_basic φ hφI) -
        Real.exp (maturationExponentC0 h_basic ψ hψI)| +
      |g (x₂, φ s₀) - g (x₂, ψ s₀)| * |Real.exp (maturationExponentC0 h_basic ψ hψI)| := by
    rw [← abs_mul, ← abs_mul]
    exact abs_add_le _ _
  have h1 := mul_le_mul hg_bd hexp_sub (abs_nonneg _) h_basic.pos_K.le
  have h2 := mul_le_mul hg_sub hexp_bd (abs_nonneg _) (by positivity)
  have hcomb := htri.trans (add_le_add h1 h2)
  change _ ≤ Cval * ‖u - v‖
  exact hcomb.trans_eq (by dsimp only [Cval]; ring)

end ContinuityAndLipschitz

/-! ### 4. Concrete Hill-Type Biological Maturation Factor Bounds -/

section BiologicalWitness

/-- Explicit upper and lower bounds `2 ≤ maturationFactor 0 ≤ 2 * exp (1 / 2)` for the
Hill-type biological model (`bioMaturationSpeed` / `bioProgenitorNetRate`) at `u = 0`. -/
theorem maturationFactor_bio_zero_bounds :
    2 ≤ maturationFactor isGlobalBasicAssumptions_bio.isBasicAssumptions 0 ∧
      maturationFactor isGlobalBasicAssumptions_bio.isBasicAssumptions 0 ≤
        2 * Real.exp (1 / 2) := by
  let hb0 := isGlobalBasicAssumptions_bio.isBasicAssumptions
  have hneg : -maturationHorizon 4 2 < 0 := by rw [maturationHorizon_bio]; norm_num
  have h0_rep : TauCeti.W1p.intervalRepresentativeL hneg
      (0 : ODE.IntervalH1 (-maturationHorizon 4 2) 0) = 0 := map_zero _
  rw [maturationFactor_eq hb0 (subset_univ _), maturationFactorC0_def, h0_rep,
    ContinuousMap.zero_apply, bioMaturationSpeed_apply]
  have hg2 : (1 + 1 / (1 + (0 : ℝ) ^ 2) : ℝ) = 2 := by norm_num
  rw [hg2, maturationExponentC0_def]
  have hcongr : ∫ s in (0 : ℝ)..maturationDelay hb0 (0 : C(Icc (-maturationHorizon 4 2) 0, ℝ))
        (fun _ ↦ mem_univ _),
      (bioProgenitorNetRate
          (charFlow hb0 0 (fun _ ↦ mem_univ _) s,
            (0 : C(Icc (-maturationHorizon 4 2) 0, ℝ)) (backTime hb0.pos_horizon.le s)) -
        partialDerivFst bioMaturationSpeed
          (charFlow hb0 0 (fun _ ↦ mem_univ _) s,
            (0 : C(Icc (-maturationHorizon 4 2) 0, ℝ)) (backTime hb0.pos_horizon.le s))) =
      ∫ s in (0 : ℝ)..(1 / 2 : ℝ), 1 / (1 + (1 - 2 * s) ^ 2) := by
    rw [maturationDelay_bio_zero]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
    have hs2 : s ∈ Icc (0 : ℝ) 2 := ⟨hs.1, hs.2.trans (by norm_num)⟩
    simp only [ContinuousMap.zero_apply, partialDerivFst_bioMaturationSpeed, sub_zero,
      bioProgenitorNetRate_apply, charFlow_bio_zero hs2, zero_pow two_ne_zero, add_zero]
  rw [hcongr]
  have hint : IntervalIntegrable (fun s : ℝ ↦ 1 / (1 + (1 - 2 * s) ^ 2)) volume 0 (1 / 2) :=
    (continuous_const.div (continuous_const.add ((continuous_const.sub
      (continuous_const.mul continuous_id)).pow 2))
      fun s ↦ (by positivity : (0 : ℝ) < 1 + (1 - 2 * s) ^ 2).ne').intervalIntegrable _ _
  have hlow : 0 ≤ ∫ s in (0 : ℝ)..(1 / 2 : ℝ), 1 / (1 + (1 - 2 * s) ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ by positivity
  have hhigh : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), 1 / (1 + (1 - 2 * s) ^ 2) ≤ 1 / 2 := by
    have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) hint intervalIntegrable_const fun s _ ↦
      div_le_one_of_le₀ (by nlinarith [sq_nonneg (1 - 2 * s)]) (by positivity)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hmono
  refine ⟨?_, ?_⟩
  · have hexp : 1 ≤ Real.exp (∫ s in (0 : ℝ)..(1 / 2 : ℝ), 1 / (1 + (1 - 2 * s) ^ 2)) :=
      Real.one_le_exp hlow
    linarith
  · have hexp : Real.exp (∫ s in (0 : ℝ)..(1 / 2 : ℝ), 1 / (1 + (1 - 2 * s) ^ 2)) ≤
        Real.exp (1 / 2) :=
      Real.exp_le_exp.mpr hhigh
    linarith

end BiologicalWitness

end Papers.arxiv_2406_06630
