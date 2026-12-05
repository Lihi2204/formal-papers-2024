module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Brodskyi, Vitaliy Gyrya, Anatoly
   Zlotnik, "Simulation of Gas Mixture Dynamics in a Pipeline Network using Explicit
   Staggered-Grid Discretization", arXiv:2404.04451 (v1), https://arxiv.org/abs/2404.04451v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04451.NodalBoundary
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Real-Time Nodal Flow Monitoring and Corrective Control Policies

This module formalizes the local real-time nodal flow monitoring and corrective control policies for
maintaining upper safety bounds on constituent gas mass fractions under heterogeneous supply
injections and lower pressure bounds under consumer withdrawals in a staggered-grid pipeline network
discretization, together with concrete demonstrations on the five-node diamond-plus-tail benchmark
network, under standard Lean axioms.

## Main declarations

* `monitoringTheta`, `monitoringUpsilon`, `monitoringBaselineFlux`, `monitoringFluxOfInjection`,
  `boundaryFlux_of_injection_eq`, `sum_incidentEdges_baselineOutwardFlux_eq_zero`,
  `sum_incidentEdges_monitoringFluxOfInjection_eq`: explicit boundary flux affine decomposition in
  terms of total nodal supply injection, baseline zero-sum conservation, and exact Kirchhoff total
  mass balance.
* `injectionPostMixConc`, `injectionPostMixConc_eq_nodalPostMixMassFraction`,
  `maxInjectionAtMassFractionLimit`, `injectionPostMixConc_at_maxInjection_eq`,
  `maxInjection_denominator_neg`, `maxInjectionAtMassFractionLimit_nonneg`,
  `maxInjectionAtMassFractionLimit_eq_zero_of_incoming_eq_cMax`, `monitoredInjection`,
  `injectionPostMixConc_monitoredInjection_le`: post-mixing nodal mass fraction as a rational
  function of supply injection, maximum allowable injection rate, threshold attainment, physical
  nonnegativity and zero-bound characterization, and real-time clipped injection control safety.
* `printedMonitoringUpsilon`, `printedMonitoringFluxOfInjection`,
  `printedMaxInjectionUniformC`, `erratum2a_printedUpsilon_mass_imbalance`,
  `erratum2b_printedMaxInjection_exceeds_cmax`: source-displayed formulas and standing-assumption
  counterexamples on `benchmarkDigraph`.
* `nodalPressure_withdrawal_eq`, `strictAnti_nodalPressure_withdrawal`,
  `maxWithdrawalAtMinPressure`, `nodalPressure_at_maxWithdrawal_eq_pmin`,
  `pMin_le_nodalPressure_iff_le_maxWithdrawal`, `curtailedWithdrawal`,
  `pMin_le_nodalPressure_curtailedWithdrawal`, `nodalPressure_strictAnti_compressorRatio`: minimum
  pressure monitoring at withdrawal nodes, strict antitonicity in withdrawal and compressor ratio,
  repaired maximum allowable withdrawal, and curtailed withdrawal safety.
* `printedMaxWithdrawalAtMinPressure`, `nodalPressure_at_printedMaxWithdrawal_sub_pMin`,
  `erratum3_printedMaxWithdrawal_pressure_mismatch`: source-displayed maximum withdrawal formula,
  exact step-ratio scaling discrepancy, and benchmark counterexample.
* `node4PlannedH2Injection`, `node4MaxH2MassFraction`,
  `node4Monitoring_curtails_and_enforces_bound`: demonstration of real-time hydrogen injection
  curtailment at junction `N4` (`3 : Fin 5` of `benchmarkDigraph`).

## Source correspondence

* `\label{sec:monitoring}` (Section 4, Nodal Monitoring Policies):
  - `\label{sec:input_flow_monitoring_concentration}` (Section 4.1, Input Flow Monitoring for
    Maximum Concentration Limit) and `\label{sec:append_monitoring}` (Appendix 7.2, Input Flow
    Monitoring):
    - `\label{eq:flow_input_flow_dependence_2}`,
      `\label{eq:boundary_flow_depending_on_injection_shorthand_appendix}`:
      `monitoringTheta`, `monitoringUpsilon`, `monitoringBaselineFlux`,
      `monitoringFluxOfInjection`, `boundaryFlux_of_injection_eq`,
      `sum_incidentEdges_baselineOutwardFlux_eq_zero`,
      `sum_incidentEdges_monitoringFluxOfInjection_eq`.
    - `\label{eq:concentration_as_density_fraction}`,
      `\label{eq:max_injection_at_mass_fraction_limit_appendix}`:
      `injectionPostMixConc`, `injectionPostMixConc_eq_nodalPostMixMassFraction`,
      `maxInjectionAtMassFractionLimit`, `injectionPostMixConc_at_maxInjection_eq`,
      `maxInjection_denominator_neg`, `maxInjectionAtMassFractionLimit_nonneg`,
      `maxInjectionAtMassFractionLimit_eq_zero_of_incoming_eq_cMax`,
      `monitoredInjection`, `injectionPostMixConc_monitoredInjection_le`.
  - `\label{sec:input_flow_monitoring_pressure}` (Section 4.2, Output Flow Monitoring for Minimum
    Pressure Requirement):
    - `\label{eq:flow_balance_scalar_coef1_withdrawal}`: `nodalPressure_withdrawal_eq`,
      `strictAnti_nodalPressure_withdrawal`, `nodalPressure_strictAnti_compressorRatio`.
    - `\label{eq:max_withdrawal_to_maintain_pmin}`: `maxWithdrawalAtMinPressure`,
      `nodalPressure_at_maxWithdrawal_eq_pmin`, `pMin_le_nodalPressure_iff_le_maxWithdrawal`,
      `curtailedWithdrawal`, `pMin_le_nodalPressure_curtailedWithdrawal`,
      `nodalPressure_curtailedWithdrawal_eq_pMin_of_lt`.
* `\label{sec:testnetwork_monitoring}` (Section 5.2.5, Demonstration of the Nodal Monitoring Policy,
  Figure `\label{fig:monitoring}`): `node4PlannedH2Injection`, `node4MaxH2MassFraction`,
  `node4Monitoring_curtails_and_enforces_bound`.

## Formalization Notes

* **Section 4.1 (`\label{eq:outgoing_flow_term_upsilonmq}`, line 575) and Appendix 7.2 (unnumbered
  display on line 1102 of `arXiv:2404.04451v1`)**: When rewriting the injection-dependent boundary
  flow `\label{eq:boundary_flow_depending_on_injection_appendix}` (line 1090) in shorthand form
  `\label{eq:boundary_flow_depending_on_injection_shorthand_appendix}`, distributing the outer minus
  sign across `\Theta_m^{q,k}` changes `-(dt / dx) * p_{n, i = 1/2}^k` to
  `+(dt / dx) * p_{n, i = 1/2}^k`, whereas lines 575 and 1102 retain `-(dt / dx) * p_{n, i = 1/2}^k`
  inside `\Upsilon_m^q`. We formalize the repaired term `monitoringUpsilon` (matching line 1090) and
  the printed term `printedMonitoringUpsilon`, and prove on `benchmarkDigraph` with positive
  pressures, densities, and diameters that `printedMonitoringUpsilon` violates nodal mass
  conservation (`erratum2a_printedUpsilon_mass_imbalance`).
* **Section 4.1 (`\label{eq:max_injection_at_mass_fraction_limit}`, line 583) and Appendix 7.2
  (`\label{eq:max_injection_at_mass_fraction_limit_appendix}`, line 1115 of `arXiv:2404.04451v1`)**:
  Because `\Theta_m^{q,k}` and `\Upsilon_m^q` are formulated in the local outward orientation of
  `\label{eq:disc_flow_balance_at_node_simple_appendix}` (where positive global inflow into `q` on
  an incoming pipe `k \in \partial^+ q` equals `-\phi_{m, j = 0}^k`), substituting
  `\label{eq:boundary_flow_depending_on_injection_shorthand_appendix}` into the global incoming
  sum over `k \in \partial^+ q` in `\label{eq:monitoring_mass_fraction_setting_appendix}` negates
  both `\partial^+ q` sums (and keeps `c_{m - 1/2, i = N_k - 1/2}^{\alpha, k}` inside the sum for
  pipe-dependent incoming concentrations). Under the printed signs in
  `printedMaxInjectionUniformC`, when incoming gas is already at `c_{\max}^{\alpha, q}` with
  positive through-flow, the printed maximum injection is strictly positive rather than `0` (as
  noted in prose on line 585) and drives the post-mixing nodal mass fraction strictly above
  `c_{\max}^{\alpha, q}` (`erratum2b_printedMaxInjection_exceeds_cmax`).
* **Section 4.2 (`\label{eq:max_withdrawal_to_maintain_pmin}`, line 600 of `arXiv:2404.04451v1`)**:
  Solving `\label{eq:flow_balance_scalar_coef1_withdrawal}` (line 596) for `F_{\max}^{q,d}` at
  `p_n^q = p_{\min}^q` multiplies `\sum_{k \in \partial q} S_k \mu_n^k p_{\min}^q` by `-(dt / dx)`,
  whereas line 600 writes the inverted factor `-(dx / dt)`. We formalize both
  `maxWithdrawalAtMinPressure` and `printedMaxWithdrawalAtMinPressure`, prove the exact identity
  `nodalPressure_at_printedMaxWithdrawal_sub_pMin` showing a discrepancy of
  `((dx / dt)^2 - 1) * pMin`, and instantiate a concrete counterexample on `benchmarkDigraph` with
  `dx = 100`, `dt = 0.1`, and `pMin = 3.0e6` (`erratum3_printedMaxWithdrawal_pressure_mismatch`).
-/

public section

namespace Papers.arxiv_2404_04451

/-! ### Input Flow Monitoring for Maximum Concentration Limit -/

section ConcentrationMonitoring

/-- Explicit previous-step boundary momentum offset `Θ_m^{q,k}` for an incident pipe `k` in local
outward orientation at junction `q`. -/
noncomputable def monitoringTheta (dt dx lam D phiPrev pHalf dHalfTot : ℝ) : ℝ :=
  phiPrev - (dt * lam / (2 * D)) * (phiPrev * |phiPrev| / dHalfTot) - (dt / dx) * pHalf

lemma monitoringTheta_def (dt dx lam D phiPrev pHalf dHalfTot : ℝ) :
    monitoringTheta dt dx lam D phiPrev pHalf dHalfTot =
      phiPrev - (dt * lam / (2 * D)) * (phiPrev * |phiPrev| / dHalfTot) -
        (dt / dx) * pHalf := by rfl

/-- Decomposition of `boundaryFluxOfPressure` into `monitoringTheta` plus the pressure-driven term
`(dt / dx) * mu * pNode`. -/
lemma boundaryFluxOfPressure_eq_monitoringTheta_add
    (dt dx lam D mu phiPrev pHalf dHalfTot pNode : ℝ) :
    boundaryFluxOfPressure dt dx lam D mu phiPrev pHalf dHalfTot pNode =
      monitoringTheta dt dx lam D phiPrev pHalf dHalfTot + (dt / dx) * mu * pNode := by
  rw [boundaryFluxOfPressure_def, monitoringTheta_def]

/-- Nodal baseline pressure-balance term `Υ_m^q` distributing the negated incident-pipe momentum
offsets across the compressor-weighted area sum at junction `q`. -/
noncomputable def monitoringUpsilon {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) : ℝ :=
  (∑ k ∈ incidentEdges G q, S k *
    ((dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) +
      (dt / dx) * pHalf k - phiPrev k)) /
    (∑ k ∈ incidentEdges G q, S k * mu k)

lemma monitoringUpsilon_def {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) :
    monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot =
      (∑ k ∈ incidentEdges G q, S k *
        ((dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) +
          (dt / dx) * pHalf k - phiPrev k)) /
        (∑ k ∈ incidentEdges G q, S k * mu k) := by rfl

/-- Exact algebraic equivalence expressing `monitoringUpsilon` as minus the area-weighted incident
sum of `monitoringTheta` divided by `∑ k ∈ incidentEdges G q, S k * mu k`. -/
theorem monitoringUpsilon_eq_neg_sum_monitoringTheta_div {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ) (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) :
    monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot =
      -(∑ k ∈ incidentEdges G q, S k *
          monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k)) /
        (∑ k ∈ incidentEdges G q, S k * mu k) := by
  rw [monitoringUpsilon_def, neg_div]
  have hnum : (∑ k ∈ incidentEdges G q, S k *
      ((dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) +
        (dt / dx) * pHalf k - phiPrev k)) =
      -∑ k ∈ incidentEdges G q, S k *
        monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [monitoringTheta_def]; ring
  rw [hnum, neg_div]

/-- Baseline local outward boundary mass flux `Θ_m^{q,k} + μ_n^k * Υ_m^q` on pipe `k` at zero
external supply injection and zero withdrawal. -/
noncomputable def monitoringBaselineFlux {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (k : V × V) : ℝ :=
  monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
    mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot

lemma monitoringBaselineFlux_def {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (k : V × V) :
    monitoringBaselineFlux G q dt dx S lam D mu phiPrev pHalf dHalfTot k =
      monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot := by rfl

/-- Shorthand affine formula `(μ_n^k * Fs) / (∑ r, μ_n^r * S_r) + Θ_m^{q,k} + μ_n^k * Υ_m^q` for
the local outward boundary mass flux on pipe `k` as a function of nodal supply injection `Fs`. -/
noncomputable def monitoringFluxOfInjection {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (Fs : ℝ) (k : V × V) : ℝ :=
  (mu k * Fs) / (∑ r ∈ incidentEdges G q, mu r * S r) +
    monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
    mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot

lemma monitoringFluxOfInjection_def {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (Fs : ℝ) (k : V × V) :
    monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k =
      (mu k * Fs) / (∑ r ∈ incidentEdges G q, mu r * S r) +
        monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot := by rfl

@[simp, grind =]
lemma monitoringFluxOfInjection_zero {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (k : V × V) :
    monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot 0 k =
      monitoringBaselineFlux G q dt dx S lam D mu phiPrev pHalf dHalfTot k := by
  rw [monitoringFluxOfInjection_def, monitoringBaselineFlux_def, mul_zero, zero_div, zero_add]

/-- **Exact Affine Dependence of Boundary Flux on Nodal Injection**: at zero withdrawal (`Fd = 0`),
for `dt ≠ 0` and `dx ≠ 0`, substituting `nodalPressureExplicit ... Fs 0` into
`boundaryFluxOfPressure` yields the shorthand affine injection formula identically. -/
theorem boundaryFlux_of_injection_eq {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (Fs : ℝ) (k : V × V) :
    boundaryFluxOfPressure dt dx (lam k) (D k) (mu k) (phiPrev k) (pHalf k) (dHalfTot k)
        (nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs 0) =
      (mu k * Fs) / (∑ r ∈ incidentEdges G q, mu r * S r) +
        monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot := by
  rw [boundaryFluxOfPressure_eq_monitoringTheta_add, nodalPressureExplicit_def,
    monitoringUpsilon_eq_neg_sum_monitoringTheta_div]
  have hden_comm : (∑ r ∈ incidentEdges G q, mu r * S r) =
      ∑ r ∈ incidentEdges G q, S r * mu r :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm (mu r) (S r)
  have hsum_theta : (∑ r ∈ incidentEdges G q, S r *
      (phiPrev r - (dt * lam r / (2 * D r)) * (phiPrev r * |phiPrev r| / dHalfTot r) -
        (dt / dx) * pHalf r)) =
      ∑ r ∈ incidentEdges G q, S r *
        monitoringTheta dt dx (lam r) (D r) (phiPrev r) (pHalf r) (dHalfTot r) := rfl
  rw [hden_comm, hsum_theta]
  set Den : ℝ := ∑ r ∈ incidentEdges G q, S r * mu r
  set SumT : ℝ := ∑ r ∈ incidentEdges G q, S r *
    monitoringTheta dt dx (lam r) (D r) (phiPrev r) (pHalf r) (dHalfTot r)
  have hcancel : (dt / dx) * mu k * ((dx / dt) * ((Fs - 0 - SumT) / Den)) =
      mu k * ((Fs - SumT) / Den) := by
    calc (dt / dx) * mu k * ((dx / dt) * ((Fs - 0 - SumT) / Den))
        = ((dt / dx) * (dx / dt)) * (mu k * ((Fs - SumT) / Den)) := by ring
      _ = 1 * (mu k * ((Fs - SumT) / Den)) := by rw [div_mul_div_cancel₀ hdx, div_self hdt]
      _ = mu k * ((Fs - SumT) / Den) := one_mul _
  rw [hcancel]; ring

/-- Rewriting `boundaryFluxOfPressure` at `nodalPressureExplicit ... Fs 0` directly as
`monitoringFluxOfInjection`. -/
lemma boundaryFlux_of_injection_eq_monitoringFluxOfInjection {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (Fs : ℝ) (k : V × V) :
    boundaryFluxOfPressure dt dx (lam k) (D k) (mu k) (phiPrev k) (pHalf k) (dHalfTot k)
        (nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs 0) =
      monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k := by
  rw [monitoringFluxOfInjection_def]
  exact boundaryFlux_of_injection_eq G q hdt hdx S lam D mu phiPrev pHalf dHalfTot Fs k

/-- **Baseline Zero-Sum Conservation Identity**: when `∑ k ∈ incidentEdges G q, S k * mu k ≠ 0`,
the area-weighted sum over all incident pipes of the baseline outward flux
`Θ_m^{q,k} + μ_n^k * Υ_m^q` vanishes identically. -/
theorem sum_incidentEdges_baselineOutwardFlux_eq_zero {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ) (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ)
    (hden : ∑ k ∈ incidentEdges G q, S k * mu k ≠ 0) :
    ∑ k ∈ incidentEdges G q, S k *
      (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot) = 0 := by
  have hdist : (∑ k ∈ incidentEdges G q, S k *
      (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot)) =
      (∑ k ∈ incidentEdges G q, S k *
        monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k)) +
      (∑ k ∈ incidentEdges G q, S k * mu k) *
        monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdist, monitoringUpsilon_eq_neg_sum_monitoringTheta_div, mul_div_cancel₀ _ hden,
    add_neg_cancel]

/-- **Total Nodal Mass Conservation for Injection-Parameterized Boundary Flux**: whenever
`∑ k ∈ incidentEdges G q, S k * mu k ≠ 0`, summing `S k * monitoringFluxOfInjection ... Fs k` over
all incident pipes `k ∈ incidentEdges G q` recovers `Fs` identically. -/
theorem sum_incidentEdges_monitoringFluxOfInjection_eq {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ) (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ)
    (hden : ∑ k ∈ incidentEdges G q, S k * mu k ≠ 0) (Fs : ℝ) :
    ∑ k ∈ incidentEdges G q, S k *
      monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k = Fs := by
  have hden_comm : (∑ r ∈ incidentEdges G q, mu r * S r) =
      ∑ r ∈ incidentEdges G q, S r * mu r :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm (mu r) (S r)
  have hsplit : (∑ k ∈ incidentEdges G q, S k *
      monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k) =
      ((∑ k ∈ incidentEdges G q, S k * mu k) / (∑ r ∈ incidentEdges G q, mu r * S r)) * Fs +
      ∑ k ∈ incidentEdges G q, S k *
        (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
          mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot) := by
    rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [monitoringFluxOfInjection_def]; ring
  rw [hsplit, sum_incidentEdges_baselineOutwardFlux_eq_zero G q dt dx S lam D mu
    phiPrev pHalf dHalfTot hden, add_zero, hden_comm, div_self hden, one_mul]

/-- Post-mixing nodal mass fraction of a monitored constituent at junction `q` as a function of
total external supply injection `Fs` (with zero withdrawal `Fd = 0`, incoming pipe concentrations
`cIn`, and supply concentration `cs`), converting local outward boundary fluxes to global incoming
(`-phiLoc`) and outgoing (`+phiLoc`) orientations. -/
noncomputable def injectionPostMixConc {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot cIn : V × V → ℝ) (cs Fs : ℝ) : ℝ :=
  ((∑ k ∈ incomingEdges G q,
      S k * (-monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k) *
        cIn k) + Fs * cs) /
    (∑ k ∈ outgoingEdges G q,
      S k * monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k)

lemma injectionPostMixConc_def {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot cIn : V × V → ℝ) (cs Fs : ℝ) :
    injectionPostMixConc G q dt dx S lam D mu phiPrev pHalf dHalfTot cIn cs Fs =
      ((∑ k ∈ incomingEdges G q,
          S k * (-monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k) *
            cIn k) + Fs * cs) /
        (∑ k ∈ outgoingEdges G q,
          S k * monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k) := by
  rfl

/-- Exact bridge equating the scalar monitoring concentration `injectionPostMixConc` for constituent
`α : Fin n` to `nodalPostMixMassFraction` evaluated at zero withdrawal `Fd = 0`, global outgoing
start fluxes `phiLoc`, global incoming end fluxes `-phiLoc`, and component supply `Fs * cqs α`. -/
theorem injectionPostMixConc_eq_nodalPostMixMassFraction {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) (dt dx : ℝ) (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ)
    (cEnd : V × V → Fin n → ℝ) (cqs : Fin n → ℝ) (Fs : ℝ) (α : Fin n) :
    injectionPostMixConc G q dt dx S lam D mu phiPrev pHalf dHalfTot
        (fun k ↦ cEnd k α) (cqs α) Fs =
      nodalPostMixMassFraction G q S
        (fun k ↦ monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k)
        (fun k ↦ -monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k)
        cEnd 0 (fun β ↦ Fs * cqs β) α := by
  rw [injectionPostMixConc_def, nodalPostMixMassFraction_def, nodalIncomingComponentMassRate_def,
    zero_add]

/-- Repaired maximum allowable supply injection rate `F_{\max}^{q,s}(c_{\max}^{\alpha,q})` at
junction `q` that maintains the post-mixing nodal mass fraction at the upper safety threshold
`cMax`. -/
noncomputable def maxInjectionAtMassFractionLimit {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot cIn : V × V → ℝ) (cs cMax : ℝ) : ℝ :=
  (-(∑ k ∈ incomingEdges G q, cIn k * S k *
      (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot)) -
    cMax * (∑ k ∈ outgoingEdges G q, S k *
      (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot))) /
  (cMax * (∑ k ∈ outgoingEdges G q, S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) +
    (∑ k ∈ incomingEdges G q, cIn k * S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) - cs)

lemma maxInjectionAtMassFractionLimit_def {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot cIn : V × V → ℝ) (cs cMax : ℝ) :
    maxInjectionAtMassFractionLimit G q dt dx S lam D mu phiPrev pHalf dHalfTot cIn cs cMax =
      (-(∑ k ∈ incomingEdges G q, cIn k * S k *
          (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
            mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot)) -
        cMax * (∑ k ∈ outgoingEdges G q, S k *
          (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
            mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot))) /
      (cMax * (∑ k ∈ outgoingEdges G q, S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) +
        (∑ k ∈ incomingEdges G q, cIn k * S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) -
          cs) := by rfl

private lemma injectionPostMixConc_balance_diff_eq {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot cIn : V × V → ℝ) (cs cMax Fs : ℝ) :
    ((∑ k ∈ incomingEdges G q,
        S k * (-monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k) *
          cIn k) + Fs * cs) -
      cMax * (∑ k ∈ outgoingEdges G q,
        S k * monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k) =
    (-(∑ k ∈ incomingEdges G q, cIn k * S k *
        (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
          mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot)) -
      cMax * (∑ k ∈ outgoingEdges G q, S k *
        (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
          mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot))) -
    Fs * (cMax * (∑ k ∈ outgoingEdges G q, S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) +
      (∑ k ∈ incomingEdges G q, cIn k * S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) -
        cs) := by
  set Den : ℝ := ∑ r ∈ incidentEdges G q, mu r * S r
  set B : V × V → ℝ := fun k ↦
    monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
      mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot
  have hin : (∑ k ∈ incomingEdges G q,
      S k * (-monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k) *
        cIn k) = -(∑ k ∈ incomingEdges G q, cIn k * S k * B k) -
          Fs * ∑ k ∈ incomingEdges G q, cIn k * S k * (mu k / Den) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [monitoringFluxOfInjection_def]; dsimp [Den, B]; ring
  have hout : (∑ k ∈ outgoingEdges G q,
      S k * monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k) =
      (∑ k ∈ outgoingEdges G q, S k * B k) +
        Fs * ∑ k ∈ outgoingEdges G q, S k * (mu k / Den) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [monitoringFluxOfInjection_def]; dsimp [Den, B]; ring
  rw [hin, hout]; ring

/-- **Exact Threshold Attainment Theorem**: whenever the injection denominator and total outgoing
pipe flow at `Fmax = maxInjectionAtMassFractionLimit ... cMax` are nonzero, evaluating
`injectionPostMixConc` at `Fs = Fmax` attains `cMax` identically. -/
theorem injectionPostMixConc_at_maxInjection_eq {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot cIn : V × V → ℝ) (cs cMax : ℝ)
    (hden_max : cMax * (∑ k ∈ outgoingEdges G q,
        S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) +
      (∑ k ∈ incomingEdges G q,
        cIn k * S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) - cs ≠ 0)
    (hout_ne : ∑ k ∈ outgoingEdges G q, S k *
      monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot
        (maxInjectionAtMassFractionLimit G q dt dx S lam D mu phiPrev pHalf dHalfTot cIn cs cMax)
        k ≠ 0) :
    injectionPostMixConc G q dt dx S lam D mu phiPrev pHalf dHalfTot cIn cs
        (maxInjectionAtMassFractionLimit G q dt dx S lam D mu phiPrev pHalf dHalfTot cIn cs cMax) =
      cMax := by
  set Fmax :=
    maxInjectionAtMassFractionLimit G q dt dx S lam D mu phiPrev pHalf dHalfTot cIn cs cMax
  rw [injectionPostMixConc_def, div_eq_iff hout_ne]
  have hdiff := injectionPostMixConc_balance_diff_eq G q dt dx S lam D mu
    phiPrev pHalf dHalfTot cIn cs cMax Fmax
  have hcancel : Fmax * (cMax * (∑ k ∈ outgoingEdges G q,
      S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) +
    (∑ k ∈ incomingEdges G q,
      cIn k * S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) - cs) =
    -(∑ k ∈ incomingEdges G q, cIn k * S k *
        (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
          mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot)) -
      cMax * (∑ k ∈ outgoingEdges G q, S k *
        (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
          mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot)) := by
    dsimp [Fmax]; rw [maxInjectionAtMassFractionLimit_def, div_mul_cancel₀ _ hden_max]
  linarith

/-- On a loopless pipeline digraph (`Std.Irrefl G.Adj`), under nonnegative compressor-weighted areas
with strictly positive sum, nonnegative safety limit `0 ≤ cMax`, incoming concentrations bounded
above by `cMax`, and supply concentration `cMax < cs`, the denominator of
`maxInjectionAtMassFractionLimit` is strictly negative. -/
theorem maxInjection_denominator_neg {V : Type*} [Fintype V]
    (G : Digraph V) [Std.Irrefl G.Adj] (q : V) {S mu cIn : V × V → ℝ} {cs cMax : ℝ}
    (hSmu_nn : ∀ r ∈ incidentEdges G q, 0 ≤ S r * mu r)
    (hSmu_pos : 0 < ∑ r ∈ incidentEdges G q, S r * mu r)
    (hcMax_nn : 0 ≤ cMax) (hcIn_le : ∀ k ∈ incomingEdges G q, cIn k ≤ cMax) (hcs : cMax < cs) :
    cMax * (∑ k ∈ outgoingEdges G q, S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) +
      (∑ k ∈ incomingEdges G q, cIn k * S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) -
        cs < 0 := by
  have hden_comm : (∑ r ∈ incidentEdges G q, mu r * S r) = ∑ r ∈ incidentEdges G q, S r * mu r :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm (mu r) (S r)
  set Den : ℝ := ∑ r ∈ incidentEdges G q, S r * mu r
  rw [hden_comm]
  have hw_nn : ∀ k ∈ incidentEdges G q, 0 ≤ S k * (mu k / Den) := fun k hk ↦ by
    rw [← mul_div_assoc]; exact div_nonneg (hSmu_nn k hk) hSmu_pos.le
  have hin_le : (∑ k ∈ incomingEdges G q, cIn k * S k * (mu k / Den)) ≤
      cMax * ∑ k ∈ incomingEdges G q, S k * (mu k / Den) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hw := hw_nn k (mem_incidentEdges_iff.mpr (Or.inr hk))
    nlinarith [hcIn_le k hk]
  have hw_sum : (∑ k ∈ outgoingEdges G q, S k * (mu k / Den)) +
      (∑ k ∈ incomingEdges G q, S k * (mu k / Den)) = 1 := by
    rw [← sum_incidentEdges_eq_add G q]
    have hdiv : (∑ k ∈ incidentEdges G q, S k * (mu k / Den)) = Den / Den := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiv, div_self hSmu_pos.ne']
  nlinarith [hcMax_nn]

/-- **Physical Nonnegativity of Maximum Allowable Injection**: on a loopless digraph, when
compressor-weighted areas are nonnegative with positive sum, incoming pipe baseline local outward
flows are nonpositive (i.e., baseline flow enters node `q`), incoming concentrations satisfy
`cIn k ≤ cMax`, `0 ≤ cMax`, and `cMax < cs`, the maximum allowable injection rate is nonnegative. -/
theorem maxInjectionAtMassFractionLimit_nonneg {V : Type*} [Fintype V]
    (G : Digraph V) [Std.Irrefl G.Adj] (q : V) (dt dx : ℝ)
    {S lam D mu phiPrev pHalf dHalfTot cIn : V × V → ℝ} {cs cMax : ℝ}
    (hSmu_nn : ∀ r ∈ incidentEdges G q, 0 ≤ S r * mu r)
    (hSmu_pos : 0 < ∑ r ∈ incidentEdges G q, S r * mu r)
    (hcMax_nn : 0 ≤ cMax) (hcIn_le : ∀ k ∈ incomingEdges G q, cIn k ≤ cMax)
    (hin_flow : ∀ k ∈ incomingEdges G q,
      S k * (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot) ≤ 0)
    (hcs : cMax < cs) :
    0 ≤ maxInjectionAtMassFractionLimit G q dt dx S lam D mu
      phiPrev pHalf dHalfTot cIn cs cMax := by
  rw [maxInjectionAtMassFractionLimit_def]
  have hden_neg := maxInjection_denominator_neg G q hSmu_nn hSmu_pos hcMax_nn hcIn_le hcs
  set B : V × V → ℝ := fun k ↦
    monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
      mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot
  have hzero := sum_incidentEdges_baselineOutwardFlux_eq_zero G q dt dx S lam D mu
    phiPrev pHalf dHalfTot hSmu_pos.ne'
  rw [sum_incidentEdges_eq_add G q] at hzero
  have hout_eq : (∑ k ∈ outgoingEdges G q, S k * B k) = -∑ k ∈ incomingEdges G q, S k * B k := by
    linarith
  have hnum_eq : -(∑ k ∈ incomingEdges G q, cIn k * S k * B k) -
      cMax * (∑ k ∈ outgoingEdges G q, S k * B k) =
      ∑ k ∈ incomingEdges G q, (cMax - cIn k) * (S k * B k) := by
    rw [hout_eq, mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hnum_nonpos : -(∑ k ∈ incomingEdges G q, cIn k * S k * B k) -
      cMax * (∑ k ∈ outgoingEdges G q, S k * B k) ≤ 0 := by
    rw [hnum_eq]
    exact Finset.sum_nonpos fun k hk ↦
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hcIn_le k hk)) (hin_flow k hk)
  exact div_nonneg_of_nonpos hnum_nonpos hden_neg.le

/-- **Zero-Bound Characterization at Threshold Saturation**: on a loopless digraph with nonzero
compressor-weighted area sum, if every incoming pipe is already carrying the constituent at the
maximum allowable mass fraction `cIn k = cMax`, then `maxInjectionAtMassFractionLimit` equals `0`
identically. -/
theorem maxInjectionAtMassFractionLimit_eq_zero_of_incoming_eq_cMax {V : Type*} [Fintype V]
    (G : Digraph V) [Std.Irrefl G.Adj] (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot cIn : V × V → ℝ) (cs cMax : ℝ)
    (hden : ∑ r ∈ incidentEdges G q, S r * mu r ≠ 0)
    (hcIn : ∀ k ∈ incomingEdges G q, cIn k = cMax) :
    maxInjectionAtMassFractionLimit G q dt dx S lam D mu
      phiPrev pHalf dHalfTot cIn cs cMax = 0 := by
  rw [maxInjectionAtMassFractionLimit_def]
  set B : V × V → ℝ := fun k ↦
    monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
      mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot
  have hzero : (∑ k ∈ outgoingEdges G q, S k * B k) + (∑ k ∈ incomingEdges G q, S k * B k) = 0 := by
    rw [← sum_incidentEdges_eq_add G q]
    exact sum_incidentEdges_baselineOutwardFlux_eq_zero G q dt dx S lam D mu phiPrev pHalf
      dHalfTot hden
  have hin_eq : (∑ k ∈ incomingEdges G q, cIn k * S k * B k) =
      cMax * ∑ k ∈ incomingEdges G q, S k * B k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by rw [hcIn k hk]; ring
  have hnum_zero : -(∑ k ∈ incomingEdges G q, cIn k * S k * B k) -
      cMax * (∑ k ∈ outgoingEdges G q, S k * B k) = 0 := by
    calc -(∑ k ∈ incomingEdges G q, cIn k * S k * B k) - cMax * (∑ k ∈ outgoingEdges G q, S k * B k)
        = -cMax * ((∑ k ∈ outgoingEdges G q, S k * B k) +
            (∑ k ∈ incomingEdges G q, S k * B k)) := by rw [hin_eq]; ring
      _ = 0 := by rw [hzero, mul_zero]
  rw [hnum_zero, zero_div]

/-- Real-time corrective supply injection control policy `max 0 (min Fplan Fmax)` clipping a
planned injection rate `Fplan` to the interval `[0, Fmax]`. -/
def monitoredInjection (Fplan Fmax : ℝ) : ℝ := max 0 (min Fplan Fmax)

lemma monitoredInjection_def (Fplan Fmax : ℝ) :
    monitoredInjection Fplan Fmax = max 0 (min Fplan Fmax) := by rfl

/-- Nonnegativity of the clipped injection control policy `monitoredInjection`. -/
@[simp]
lemma monitoredInjection_nonneg (Fplan Fmax : ℝ) :
    0 ≤ monitoredInjection Fplan Fmax :=
  le_max_left 0 (min Fplan Fmax)

/-- When `0 ≤ Fmax`, the clipped injection rate never exceeds `Fmax`. -/
lemma monitoredInjection_le_of_nonneg (Fplan : ℝ) {Fmax : ℝ} (hFmax : 0 ≤ Fmax) :
    monitoredInjection Fplan Fmax ≤ Fmax :=
  max_le hFmax (min_le_right Fplan Fmax)

/-- When the planned injection `Fplan` already lies in `[0, Fmax]`, `monitoredInjection` leaves the
pre-planned rate unchanged (`monitoredInjection Fplan Fmax = Fplan`). -/
theorem monitoredInjection_eq_self {Fplan Fmax : ℝ}
    (h0 : 0 ≤ Fplan) (hle : Fplan ≤ Fmax) :
    monitoredInjection Fplan Fmax = Fplan := by
  rw [monitoredInjection_def, min_eq_left hle, max_eq_right h0]

/-- When `0 ≤ Fmax` and `Fmax ≤ Fplan`, `monitoredInjection` clips the planned rate to `Fmax`. -/
theorem monitoredInjection_eq_max_of_le {Fplan Fmax : ℝ}
    (hFmax : 0 ≤ Fmax) (hle : Fmax ≤ Fplan) :
    monitoredInjection Fplan Fmax = Fmax := by
  rw [monitoredInjection_def, min_eq_right hle, max_eq_right hFmax]

/-- Strict positivity of total outgoing pipe mass flow at junction `q` for any nonnegative supply
injection `0 ≤ Fs` whenever baseline outgoing through-flow is strictly positive and compressor
weights are nonnegative with positive sum. -/
lemma sum_outgoingEdges_monitoringFluxOfInjection_pos {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ) {S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ} {Fs : ℝ}
    (hSmu_nn : ∀ r ∈ incidentEdges G q, 0 ≤ S r * mu r)
    (hSmu_pos : 0 < ∑ r ∈ incidentEdges G q, S r * mu r)
    (hout_pos : 0 < ∑ k ∈ outgoingEdges G q, S k *
      (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot))
    (hFs : 0 ≤ Fs) :
    0 < ∑ k ∈ outgoingEdges G q, S k *
      monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k := by
  have hden_comm : (∑ r ∈ incidentEdges G q, mu r * S r) = ∑ r ∈ incidentEdges G q, S r * mu r :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm (mu r) (S r)
  have hsplit : (∑ k ∈ outgoingEdges G q, S k *
      monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k) =
      (∑ k ∈ outgoingEdges G q, S k *
        (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
          mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot)) +
      Fs * ((∑ k ∈ outgoingEdges G q, S k * mu k) / (∑ r ∈ incidentEdges G q, S r * mu r)) := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [monitoringFluxOfInjection_def, hden_comm]; ring
  have hw_nn : 0 ≤ (∑ k ∈ outgoingEdges G q, S k * mu k) /
      (∑ r ∈ incidentEdges G q, S r * mu r) :=
    div_nonneg (Finset.sum_nonneg fun k hk ↦
      hSmu_nn k (mem_incidentEdges_iff.mpr (Or.inl hk))) hSmu_pos.le
  rw [hsplit]; exact add_pos_of_pos_of_nonneg hout_pos (mul_nonneg hFs hw_nn)

/-- **Real-Time Concentration Safety Guarantee**: on a loopless digraph in the physical forward
through-flow regime (`0 < Q₀`, incoming baseline outward flows `≤ 0`, `cIn k ≤ cMax`, `0 ≤ cMax`,
`cMax < cs`), applying `Fs = monitoredInjection Fplan (maxInjectionAtMassFractionLimit ... cMax)`
guarantees `injectionPostMixConc ... Fs ≤ cMax` for every planned injection `Fplan : ℝ`. -/
theorem injectionPostMixConc_monitoredInjection_le {V : Type*} [Fintype V]
    (G : Digraph V) [Std.Irrefl G.Adj] (q : V) (dt dx : ℝ)
    {S lam D mu phiPrev pHalf dHalfTot cIn : V × V → ℝ} {cs cMax : ℝ}
    (hSmu_nn : ∀ r ∈ incidentEdges G q, 0 ≤ S r * mu r)
    (hSmu_pos : 0 < ∑ r ∈ incidentEdges G q, S r * mu r)
    (hcMax_nn : 0 ≤ cMax) (hcIn_le : ∀ k ∈ incomingEdges G q, cIn k ≤ cMax)
    (hout_pos : 0 < ∑ k ∈ outgoingEdges G q, S k *
      (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot))
    (hin_flow : ∀ k ∈ incomingEdges G q,
      S k * (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot) ≤ 0)
    (hcs : cMax < cs) (Fplan : ℝ) :
    injectionPostMixConc G q dt dx S lam D mu phiPrev pHalf dHalfTot cIn cs
      (monitoredInjection Fplan (maxInjectionAtMassFractionLimit G q dt dx S lam D mu
        phiPrev pHalf dHalfTot cIn cs cMax)) ≤ cMax := by
  set Fmax :=
    maxInjectionAtMassFractionLimit G q dt dx S lam D mu phiPrev pHalf dHalfTot cIn cs cMax
  set Fs := monitoredInjection Fplan Fmax
  have hFmax_nn : 0 ≤ Fmax := maxInjectionAtMassFractionLimit_nonneg G q dt dx
    hSmu_nn hSmu_pos hcMax_nn hcIn_le hin_flow hcs
  have hFs_le : Fs ≤ Fmax := monitoredInjection_le_of_nonneg Fplan hFmax_nn
  have hQ_pos := sum_outgoingEdges_monitoringFluxOfInjection_pos G q dt dx hSmu_nn hSmu_pos
    hout_pos (monitoredInjection_nonneg Fplan Fmax)
  have hden_neg := maxInjection_denominator_neg G q hSmu_nn hSmu_pos hcMax_nn hcIn_le hcs
  rw [injectionPostMixConc_def, div_le_iff₀ hQ_pos]
  have hdiff := injectionPostMixConc_balance_diff_eq G q dt dx S lam D mu
    phiPrev pHalf dHalfTot cIn cs cMax Fs
  set DenM := cMax * (∑ k ∈ outgoingEdges G q, S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r)))
    + (∑ k ∈ incomingEdges G q, cIn k * S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) - cs
  have hNum_eq : -(∑ k ∈ incomingEdges G q, cIn k * S k *
      (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot)) -
      cMax * (∑ k ∈ outgoingEdges G q, S k *
        (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
          mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot)) =
      Fmax * DenM := by
    dsimp [Fmax, DenM]; rw [maxInjectionAtMassFractionLimit_def, div_mul_cancel₀ _ hden_neg.ne]
  have hle_zero : (Fmax - Fs) * DenM ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hFs_le) hden_neg.le
  linarith

end ConcentrationMonitoring

/-! ### Concentration Monitoring Source-Display Discrepancies and Counterexamples -/

section ConcentrationMonitoringErrata

/-- Source-displayed nodal baseline pressure-balance term retaining `-(dt / dx) * pHalf k` rather
than `+(dt / dx) * pHalf k` inside the incident-pipe numerator sum. -/
noncomputable def printedMonitoringUpsilon {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ) (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) : ℝ :=
  (∑ k ∈ incidentEdges G q, S k *
    ((dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) -
      (dt / dx) * pHalf k - phiPrev k)) / (∑ k ∈ incidentEdges G q, S k * mu k)

lemma printedMonitoringUpsilon_def {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ) (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) :
    printedMonitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot =
      (∑ k ∈ incidentEdges G q, S k *
        ((dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) -
          (dt / dx) * pHalf k - phiPrev k)) / (∑ k ∈ incidentEdges G q, S k * mu k) := by rfl

/-- Boundary mass flux evaluated using `printedMonitoringUpsilon` in place of `monitoringUpsilon`.
-/
noncomputable def printedMonitoringFluxOfInjection {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (Fs : ℝ) (k : V × V) : ℝ :=
  (mu k * Fs) / (∑ r ∈ incidentEdges G q, mu r * S r) +
    monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
    mu k * printedMonitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot

lemma printedMonitoringFluxOfInjection_def {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (Fs : ℝ) (k : V × V) :
    printedMonitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k =
      (mu k * Fs) / (∑ r ∈ incidentEdges G q, mu r * S r) +
        monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * printedMonitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot := by rfl

/-- Exact discrepancy identity for `printedMonitoringUpsilon`: summing the printed boundary fluxes
across `incidentEdges G q` leaves a pressure-driven mass residual
`-2 * (dt / dx) * ∑ k ∈ incidentEdges G q, S k * pHalf k`. -/
theorem sum_incidentEdges_printedMonitoringFluxOfInjection_eq {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ) (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ)
    (hden : ∑ k ∈ incidentEdges G q, S k * mu k ≠ 0) (Fs : ℝ) :
    ∑ k ∈ incidentEdges G q, S k *
      printedMonitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k =
      Fs - 2 * (dt / dx) * ∑ k ∈ incidentEdges G q, S k * pHalf k := by
  have hdiff_ups : printedMonitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot -
      monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot =
      -(2 * (dt / dx) * ∑ k ∈ incidentEdges G q, S k * pHalf k) /
        (∑ k ∈ incidentEdges G q, S k * mu k) := by
    rw [printedMonitoringUpsilon_def, monitoringUpsilon_def, ← sub_div]; congr 1
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_diff : (∑ k ∈ incidentEdges G q, S k *
      printedMonitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k) -
      (∑ k ∈ incidentEdges G q, S k *
        monitoringFluxOfInjection G q dt dx S lam D mu phiPrev pHalf dHalfTot Fs k) =
      (∑ k ∈ incidentEdges G q, S k * mu k) *
        (printedMonitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot -
          monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [printedMonitoringFluxOfInjection_def, monitoringFluxOfInjection_def]; ring
  rw [sum_incidentEdges_monitoringFluxOfInjection_eq G q dt dx S lam D mu
    phiPrev pHalf dHalfTot hden Fs, hdiff_ups, mul_div_cancel₀ _ hden] at hsum_diff
  linarith

/-- Source-displayed maximum injection formula with un-negated `incomingEdges` terms and uniform
incoming constituent concentration `cIn`. -/
noncomputable def printedMaxInjectionUniformC {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (cIn cs cMax : ℝ) : ℝ :=
  (cIn * (∑ k ∈ incomingEdges G q, S k *
      (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot)) -
    cMax * (∑ k ∈ outgoingEdges G q, S k *
      (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
        mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot))) /
  (cMax * (∑ k ∈ outgoingEdges G q, S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) -
    cIn * (∑ k ∈ incomingEdges G q, S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) - cs)

lemma printedMaxInjectionUniformC_def {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (cIn cs cMax : ℝ) :
    printedMaxInjectionUniformC G q dt dx S lam D mu phiPrev pHalf dHalfTot cIn cs cMax =
      (cIn * (∑ k ∈ incomingEdges G q, S k *
          (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
            mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot)) -
        cMax * (∑ k ∈ outgoingEdges G q, S k *
          (monitoringTheta dt dx (lam k) (D k) (phiPrev k) (pHalf k) (dHalfTot k) +
            mu k * monitoringUpsilon G q dt dx S lam D mu phiPrev pHalf dHalfTot))) /
      (cMax * (∑ k ∈ outgoingEdges G q, S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) -
        cIn * (∑ k ∈ incomingEdges G q, S k * (mu k / (∑ r ∈ incidentEdges G q, mu r * S r))) -
          cs) := by rfl

/-- **Counterexample for Printed `Υ_m^q` Pressure Sign**: at series junction `q = 2` (`N3`) of
`benchmarkDigraph` under positive pipe diameters (`0.9144` m), positive pressures (`3.5` MPa),
positive total density (`45` kg/m³), unit compression (`mu = 1`), and forward flow (`100`
kg/(m²·s)), `printedMonitoringFluxOfInjection` violates total nodal mass conservation whereas
`monitoringFluxOfInjection` conserves nodal mass identically. -/
theorem erratum2a_printedUpsilon_mass_imbalance :
    let dt : ℝ := 0.1; let dx : ℝ := 500
    let D : Fin 5 × Fin 5 → ℝ := fun _ ↦ 0.9144; let lam : Fin 5 × Fin 5 → ℝ := fun _ ↦ 0.01
    let S : Fin 5 × Fin 5 → ℝ := fun k ↦ crossSectionArea (D k)
    let mu : Fin 5 × Fin 5 → ℝ := fun _ ↦ 1
    let phiPrev : Fin 5 × Fin 5 → ℝ := fun k ↦ if k = (2, 3) then 100 else -100
    let pHalf : Fin 5 × Fin 5 → ℝ := fun _ ↦ 3500000; let dHalfTot : Fin 5 × Fin 5 → ℝ := fun _ ↦ 45
    let Fs : ℝ := 2
    (∑ k ∈ incidentEdges benchmarkDigraph 2, S k *
        monitoringFluxOfInjection benchmarkDigraph 2 dt dx S lam D mu
          phiPrev pHalf dHalfTot Fs k = Fs) ∧
      (∑ k ∈ incidentEdges benchmarkDigraph 2, S k *
        printedMonitoringFluxOfInjection benchmarkDigraph 2 dt dx S lam D mu
          phiPrev pHalf dHalfTot Fs k ≠ Fs) := by
  intro dt dx D lam S mu phiPrev pHalf dHalfTot Fs
  have hinc : incidentEdges benchmarkDigraph 2 = {(2, 3), (1, 2)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  have hS0 : 0 < crossSectionArea 0.9144 := crossSectionArea_pos (by norm_num)
  have hden_pos : 0 < ∑ k ∈ incidentEdges benchmarkDigraph 2, S k * mu k := by
    rw [hinc, Finset.sum_pair (by decide)]; dsimp [S, D, mu]; linarith
  have hrep := sum_incidentEdges_monitoringFluxOfInjection_eq benchmarkDigraph 2 dt dx
    S lam D mu phiPrev pHalf dHalfTot hden_pos.ne' Fs
  have hprt := sum_incidentEdges_printedMonitoringFluxOfInjection_eq benchmarkDigraph 2 dt dx
    S lam D mu phiPrev pHalf dHalfTot hden_pos.ne' Fs
  have hp_pos : 0 < 2 * (dt / dx) * ∑ k ∈ incidentEdges benchmarkDigraph 2, S k * pHalf k := by
    refine mul_pos (by norm_num [dt, dx]) ?_
    rw [hinc, Finset.sum_pair (by decide)]; dsimp [S, D, pHalf]; nlinarith [hS0]
  exact ⟨hrep, fun heq ↦ hp_pos.ne' (sub_eq_self.mp (hprt.symm.trans heq))⟩

/-- **Counterexample for Printed `F_{\max}^{q,s}` Incoming-Sign Formula**: at series junction
`q = 2` (`N3`) of `benchmarkDigraph` when incoming gas is already at the upper limit
`cIn = cMax = 0.033` with positive forward through-flow and pure hydrogen supply `cs = 1`, the
repaired `maxInjectionAtMassFractionLimit` is `0`, whereas `printedMaxInjectionUniformC` is strictly
positive and pushes the true post-mixing nodal mass fraction strictly above `cMax = 0.033`. -/
theorem erratum2b_printedMaxInjection_exceeds_cmax :
    let dt : ℝ := 0.1
    let dx : ℝ := 500
    let D : Fin 5 × Fin 5 → ℝ := fun _ ↦ 0.9144
    let lam : Fin 5 × Fin 5 → ℝ := fun _ ↦ 0.01
    let S : Fin 5 × Fin 5 → ℝ := fun k ↦ crossSectionArea (D k)
    let mu : Fin 5 × Fin 5 → ℝ := fun _ ↦ 1
    let phiPrev : Fin 5 × Fin 5 → ℝ := fun k ↦ if k = (2, 3) then 100 else -100
    let pHalf : Fin 5 × Fin 5 → ℝ := fun _ ↦ 3500000
    let dHalfTot : Fin 5 × Fin 5 → ℝ := fun _ ↦ 45
    let cMax : ℝ := 0.033
    let cIn : Fin 5 × Fin 5 → ℝ := fun _ ↦ cMax
    let cs : ℝ := 1
    let Fprt := printedMaxInjectionUniformC benchmarkDigraph 2 dt dx S lam D mu
      phiPrev pHalf dHalfTot cMax cs cMax
    maxInjectionAtMassFractionLimit benchmarkDigraph 2 dt dx S lam D mu
        phiPrev pHalf dHalfTot cIn cs cMax = 0 ∧
      0 < Fprt ∧
      0 < (∑ k ∈ incomingEdges benchmarkDigraph 2, S k *
        (-monitoringFluxOfInjection benchmarkDigraph 2 dt dx S lam D mu
          phiPrev pHalf dHalfTot Fprt k)) ∧
      cMax < injectionPostMixConc benchmarkDigraph 2 dt dx S lam D mu
        phiPrev pHalf dHalfTot cIn cs Fprt := by
  intro dt dx D lam S mu phiPrev pHalf dHalfTot cMax cIn cs Fprt
  have hin_set : incomingEdges benchmarkDigraph 2 = {(1, 2)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  have hout_set : outgoingEdges benchmarkDigraph 2 = {(2, 3)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  have hinc_set : incidentEdges benchmarkDigraph 2 = {(2, 3), (1, 2)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  set S0 : ℝ := crossSectionArea 0.9144
  have hS0_pos : 0 < S0 := crossSectionArea_pos (by norm_num)
  have hS0_ne : S0 ≠ 0 := hS0_pos.ne'
  have hS_eq : ∀ k, S k = S0 := fun _ ↦ rfl
  have hmu_eq : ∀ k, mu k = 1 := fun _ ↦ rfl
  have hden_eq : (∑ r ∈ incidentEdges benchmarkDigraph 2, S r * mu r) = 2 * S0 := by
    rw [hinc_set, Finset.sum_pair (by decide)]; simp only [hS_eq, hmu_eq]; ring
  have hden_comm : (∑ r ∈ incidentEdges benchmarkDigraph 2, mu r * S r) = 2 * S0 := by
    rw [hinc_set, Finset.sum_pair (by decide)]; simp only [hS_eq, hmu_eq]; ring
  have hden_pos : 0 < ∑ r ∈ incidentEdges benchmarkDigraph 2, S r * mu r := by linarith
  have hrep_zero := maxInjectionAtMassFractionLimit_eq_zero_of_incoming_eq_cMax
    benchmarkDigraph 2 dt dx S lam D mu phiPrev pHalf dHalfTot cIn cs cMax
    hden_pos.ne' (fun _ _ ↦ rfl)
  set f0 : ℝ := (0.1 * 0.01 / (2 * 0.9144)) * (10000 / 45)
  have hf0_bounds : 0 < f0 ∧ f0 < 1 := by dsimp [f0]; constructor <;> norm_num
  have hTheta23 : monitoringTheta dt dx (lam (2, 3)) (D (2, 3))
      (phiPrev (2, 3)) (pHalf (2, 3)) (dHalfTot (2, 3)) = 100 - f0 - 700 := by
    rw [monitoringTheta_def]; dsimp [dt, dx, lam, D, phiPrev, pHalf, dHalfTot, f0]; norm_num
  have hTheta12 : monitoringTheta dt dx (lam (1, 2)) (D (1, 2))
      (phiPrev (1, 2)) (pHalf (1, 2)) (dHalfTot (1, 2)) = -100 + f0 - 700 := by
    rw [monitoringTheta_def]; dsimp [dt, dx, lam, D, phiPrev, pHalf, dHalfTot, f0]; norm_num
  have hUps : monitoringUpsilon benchmarkDigraph 2 dt dx S lam D mu phiPrev pHalf dHalfTot =
      700 := by
    rw [monitoringUpsilon_eq_neg_sum_monitoringTheta_div, hden_eq, hinc_set,
      Finset.sum_pair (by decide), hTheta23, hTheta12]
    simp only [hS_eq]; field_simp [hS0_ne]; ring
  set Q0 : ℝ := S0 * (100 - f0)
  have hQ0_pos : 0 < Q0 := mul_pos hS0_pos (by linarith [hf0_bounds.2])
  have hFprt_eq : Fprt = 2 * 0.033 * Q0 := by
    dsimp [Fprt]
    rw [printedMaxInjectionUniformC_def, hin_set, hout_set, hden_comm]
    simp only [Finset.sum_singleton, hTheta23, hTheta12, hUps, hS_eq, hmu_eq]
    dsimp [cMax, cs, Q0]; field_simp [hS0_ne]; ring
  have hFprt_pos : 0 < Fprt := by rw [hFprt_eq]; positivity
  have hFlux12 : S (1, 2) * (-monitoringFluxOfInjection benchmarkDigraph 2 dt dx S lam D mu
      phiPrev pHalf dHalfTot Fprt (1, 2)) = Q0 - (1 / 2) * Fprt := by
    rw [monitoringFluxOfInjection_def, hden_comm, hTheta12, hUps, hS_eq (1, 2), hmu_eq (1, 2)]
    dsimp [Q0]; field_simp [hS0_ne]; ring
  have hFlux23 : S (2, 3) * monitoringFluxOfInjection benchmarkDigraph 2 dt dx S lam D mu
      phiPrev pHalf dHalfTot Fprt (2, 3) = Q0 + (1 / 2) * Fprt := by
    rw [monitoringFluxOfInjection_def, hden_comm, hTheta23, hUps, hS_eq (2, 3), hmu_eq (2, 3)]
    dsimp [Q0]; field_simp [hS0_ne]; ring
  have hin_pos : 0 < ∑ k ∈ incomingEdges benchmarkDigraph 2, S k *
      (-monitoringFluxOfInjection benchmarkDigraph 2 dt dx S lam D mu
        phiPrev pHalf dHalfTot Fprt k) := by
    rw [hin_set, Finset.sum_singleton, hFlux12, hFprt_eq]; linarith [hQ0_pos]
  have hout_pos : 0 < ∑ k ∈ outgoingEdges benchmarkDigraph 2, S k *
      monitoringFluxOfInjection benchmarkDigraph 2 dt dx S lam D mu
        phiPrev pHalf dHalfTot Fprt k := by
    rw [hout_set, Finset.sum_singleton, hFlux23]; linarith [hQ0_pos, hFprt_pos]
  have hconc_gt : cMax < injectionPostMixConc benchmarkDigraph 2 dt dx S lam D mu
      phiPrev pHalf dHalfTot cIn cs Fprt := by
    rw [injectionPostMixConc_def, lt_div_iff₀ hout_pos, hin_set, hout_set,
      Finset.sum_singleton, Finset.sum_singleton, hFlux12, hFlux23]
    dsimp [cIn, cMax, cs]; linarith [hFprt_pos]
  exact ⟨hrep_zero, hFprt_pos, hin_pos, hconc_gt⟩

end ConcentrationMonitoringErrata

/-! ### Output Flow Monitoring for Minimum Pressure Requirement and Erratum Counterexample -/

section PressureMonitoring

/-- Explicit nodal pressure formula at a pure withdrawal node (`Fs = 0`) as an affine function of
total withdrawal `Fd`. -/
theorem nodalPressure_withdrawal_eq {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ) (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (Fd : ℝ) :
    nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot 0 Fd =
      (dx / dt) * ((-Fd - ∑ k ∈ incidentEdges G q, S k *
        (phiPrev k - (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) -
          (dt / dx) * pHalf k)) / (∑ k ∈ incidentEdges G q, S k * mu k)) := by
  rw [nodalPressureExplicit_def, zero_sub]

/-- **Strict Antitonicity of Nodal Pressure with Respect to Withdrawal**: for `0 < dt`, `0 < dx`,
and positive compressor-weighted area sum `0 < ∑ k ∈ incidentEdges G q, S k * mu k`, increasing
consumer withdrawal `Fd` strictly decreases the explicit nodal pressure `nodalPressureExplicit`. -/
theorem strictAnti_nodalPressure_withdrawal {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ)
    (hden : 0 < ∑ k ∈ incidentEdges G q, S k * mu k) :
    StrictAnti (fun Fd ↦
      nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot 0 Fd) := by
  intro Fd₁ Fd₂ hlt
  have hdiff : nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot 0 Fd₁ -
      nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot 0 Fd₂ =
      (dx / dt) * ((Fd₂ - Fd₁) / (∑ k ∈ incidentEdges G q, S k * mu k)) := by
    rw [nodalPressureExplicit_def, nodalPressureExplicit_def]; ring
  have hpos : 0 < (dx / dt) * ((Fd₂ - Fd₁) / (∑ k ∈ incidentEdges G q, S k * mu k)) :=
    mul_pos (div_pos hdx hdt) (div_pos (sub_pos.mpr hlt) hden)
  linarith

/-- Repaired maximum allowable consumer withdrawal `F_{\max}^{q,d}` at node `q` that maintains the
explicit nodal pressure at the required minimum pressure level `pMin` (with `Fs = 0`). -/
noncomputable def maxWithdrawalAtMinPressure {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (pMin : ℝ) : ℝ :=
  (∑ k ∈ incidentEdges G q, S k * ((dt / dx) * pHalf k +
      (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) - phiPrev k)) -
    (dt / dx) * (∑ k ∈ incidentEdges G q, S k * mu k * pMin)

lemma maxWithdrawalAtMinPressure_def {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (pMin : ℝ) :
    maxWithdrawalAtMinPressure G q dt dx S lam D mu phiPrev pHalf dHalfTot pMin =
      (∑ k ∈ incidentEdges G q, S k * ((dt / dx) * pHalf k +
          (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) - phiPrev k)) -
        (dt / dx) * (∑ k ∈ incidentEdges G q, S k * mu k * pMin) := by rfl

/-- **Exact Minimum-Pressure Attainment Theorem**: for `0 < dt`, `0 < dx`, and
`0 < ∑ k ∈ incidentEdges G q, S k * mu k`, evaluating `nodalPressureExplicit` at `Fs = 0` and
`Fd = maxWithdrawalAtMinPressure ... pMin` yields `pMin` identically. -/
theorem nodalPressure_at_maxWithdrawal_eq_pmin {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ)
    (hden : 0 < ∑ k ∈ incidentEdges G q, S k * mu k) (pMin : ℝ) :
    nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot 0
        (maxWithdrawalAtMinPressure G q dt dx S lam D mu phiPrev pHalf dHalfTot pMin) =
      pMin := by
  rw [nodalPressureExplicit_def, maxWithdrawalAtMinPressure_def]
  have hsum_neg : (∑ k ∈ incidentEdges G q, S k *
      ((dt / dx) * pHalf k +
        (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) - phiPrev k)) =
      -∑ k ∈ incidentEdges G q, S k *
        (phiPrev k - (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) -
          (dt / dx) * pHalf k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_pMin : (∑ k ∈ incidentEdges G q, S k * mu k * pMin) =
      (∑ k ∈ incidentEdges G q, S k * mu k) * pMin := by rw [← Finset.sum_mul]
  rw [hsum_neg, hsum_pMin]
  set SumT : ℝ := ∑ k ∈ incidentEdges G q, S k *
    (phiPrev k - (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) -
      (dt / dx) * pHalf k)
  set Den : ℝ := ∑ k ∈ incidentEdges G q, S k * mu k
  have hnum : 0 - (-SumT - (dt / dx) * (Den * pMin)) - SumT = (dt / dx) * Den * pMin := by ring
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hden_ne : Den ≠ 0 := hden.ne'
  rw [hnum]; field_simp

/-- **Minimum-Pressure Safety Equivalence**: for `0 < dt`, `0 < dx`, and
`0 < ∑ k ∈ incidentEdges G q, S k * mu k`, the nodal pressure at withdrawal `Fd` satisfies
`pMin ≤ nodalPressureExplicit ... 0 Fd` if and only if `Fd ≤ maxWithdrawalAtMinPressure ... pMin`.
-/
theorem pMin_le_nodalPressure_iff_le_maxWithdrawal {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ)
    (hden : 0 < ∑ k ∈ incidentEdges G q, S k * mu k) (pMin Fd : ℝ) :
    pMin ≤ nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot 0 Fd ↔
      Fd ≤ maxWithdrawalAtMinPressure G q dt dx S lam D mu phiPrev pHalf dHalfTot pMin := by
  have hanti := strictAnti_nodalPressure_withdrawal G q hdt hdx S lam D mu
    phiPrev pHalf dHalfTot hden
  have hatt := nodalPressure_at_maxWithdrawal_eq_pmin G q hdt hdx S lam D mu phiPrev pHalf dHalfTot
    hden pMin
  conv_lhs => rw [← hatt]
  exact hanti.le_iff_ge

/-- Real-time consumer withdrawal curtailment policy `min FdPlan Fmax` capping planned withdrawal
at the pressure-safe upper bound `Fmax`. -/
def curtailedWithdrawal (FdPlan Fmax : ℝ) : ℝ := min FdPlan Fmax

lemma curtailedWithdrawal_def (FdPlan Fmax : ℝ) :
    curtailedWithdrawal FdPlan Fmax = min FdPlan Fmax := by rfl

@[simp]
lemma curtailedWithdrawal_le_max (FdPlan Fmax : ℝ) : curtailedWithdrawal FdPlan Fmax ≤ Fmax :=
  min_le_right FdPlan Fmax

@[simp]
lemma curtailedWithdrawal_le_plan (FdPlan Fmax : ℝ) : curtailedWithdrawal FdPlan Fmax ≤ FdPlan :=
  min_le_left FdPlan Fmax

/-- **Curtailed Withdrawal Minimum-Pressure Guarantee**: applying `curtailedWithdrawal` with
`maxWithdrawalAtMinPressure ... pMin` maintains `pMin ≤ nodalPressureExplicit` for every planned
withdrawal `FdPlan : ℝ`. -/
theorem pMin_le_nodalPressure_curtailedWithdrawal {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ)
    (hden : 0 < ∑ k ∈ incidentEdges G q, S k * mu k) (pMin FdPlan : ℝ) :
    pMin ≤ nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot 0
      (curtailedWithdrawal FdPlan
        (maxWithdrawalAtMinPressure G q dt dx S lam D mu phiPrev pHalf dHalfTot pMin)) :=
  (pMin_le_nodalPressure_iff_le_maxWithdrawal G q hdt hdx S lam D mu phiPrev pHalf dHalfTot hden
    pMin _).mpr (curtailedWithdrawal_le_max FdPlan _)

/-- Whenever the planned withdrawal exceeds `maxWithdrawalAtMinPressure ... pMin`, the curtailed
withdrawal policy maintains the nodal pressure at `pMin` identically. -/
theorem nodalPressure_curtailedWithdrawal_eq_pMin_of_lt {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) {dt dx : ℝ} (hdt : 0 < dt) (hdx : 0 < dx)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ)
    (hden : 0 < ∑ k ∈ incidentEdges G q, S k * mu k) {pMin FdPlan : ℝ}
    (hlt : maxWithdrawalAtMinPressure G q dt dx S lam D mu phiPrev pHalf dHalfTot pMin < FdPlan) :
    nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot 0
      (curtailedWithdrawal FdPlan
        (maxWithdrawalAtMinPressure G q dt dx S lam D mu phiPrev pHalf dHalfTot pMin)) = pMin := by
  rw [curtailedWithdrawal_def, min_eq_right hlt.le]
  exact nodalPressure_at_maxWithdrawal_eq_pmin G q hdt hdx S lam D mu phiPrev pHalf dHalfTot
    hden pMin

/-- **Compressor-Ratio Monotonicity of Nodal Pressure**: when nodal pressure is strictly positive
under compressor ratios `mu₂` and an incident pipe `k₀ ∈ incidentEdges G q` (such as an outgoing
compressed pipe) has positive area `0 < S k₀`, decreasing `mu k₀` from `mu₂ k₀` to `mu₁ k₀` while
not increasing `S r * mu r` on other incident pipes and keeping the weighted area sum positive
strictly increases `nodalPressureExplicit`. -/
theorem nodalPressure_strictAnti_compressorRatio {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu₁ mu₂ phiPrev pHalf dHalfTot : V × V → ℝ) (Fs Fd : ℝ)
    {k₀ : V × V} (hk₀ : k₀ ∈ incidentEdges G q) (hSk₀ : 0 < S k₀) (hmu_lt : mu₁ k₀ < mu₂ k₀)
    (hmu_le : ∀ r ∈ incidentEdges G q, r ≠ k₀ → S r * mu₁ r ≤ S r * mu₂ r)
    (hden₁ : 0 < ∑ r ∈ incidentEdges G q, S r * mu₁ r)
    (hp₂ : 0 < nodalPressureExplicit G q dt dx S lam D mu₂ phiPrev pHalf dHalfTot Fs Fd) :
    nodalPressureExplicit G q dt dx S lam D mu₂ phiPrev pHalf dHalfTot Fs Fd <
      nodalPressureExplicit G q dt dx S lam D mu₁ phiPrev pHalf dHalfTot Fs Fd := by
  set Num : ℝ := (dx / dt) * (Fs - Fd - ∑ k ∈ incidentEdges G q, S k *
    (phiPrev k - (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) -
      (dt / dx) * pHalf k))
  set Den₁ : ℝ := ∑ r ∈ incidentEdges G q, S r * mu₁ r
  set Den₂ : ℝ := ∑ r ∈ incidentEdges G q, S r * mu₂ r
  have hDen_lt : Den₁ < Den₂ := by
    refine Finset.sum_lt_sum (fun r hr ↦ ?_) ⟨k₀, hk₀, mul_lt_mul_of_pos_left hmu_lt hSk₀⟩
    by_cases heq : r = k₀
    · subst heq; exact (mul_lt_mul_of_pos_left hmu_lt hSk₀).le
    · exact hmu_le r hr heq
  have hp₁_eq : nodalPressureExplicit G q dt dx S lam D mu₁ phiPrev pHalf dHalfTot Fs Fd =
      Num / Den₁ := by rw [nodalPressureExplicit_def]; dsimp [Num, Den₁]; ring
  have hp₂_eq : nodalPressureExplicit G q dt dx S lam D mu₂ phiPrev pHalf dHalfTot Fs Fd =
      Num / Den₂ := by rw [nodalPressureExplicit_def]; dsimp [Num, Den₂]; ring
  have hNum_pos : 0 < Num := (div_pos_iff_of_pos_right (lt_trans hden₁ hDen_lt)).mp (hp₂_eq ▸ hp₂)
  rw [hp₁_eq, hp₂_eq]; exact div_lt_div_of_pos_left hNum_pos hden₁ hDen_lt

/-- Source-displayed maximum withdrawal formula writing the inverted step-ratio factor `-(dx / dt)`
in place of `-(dt / dx)` before `∑ k ∈ incidentEdges G q, S k * mu k * pMin`. -/
noncomputable def printedMaxWithdrawalAtMinPressure {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (pMin : ℝ) : ℝ :=
  (∑ k ∈ incidentEdges G q, S k * ((dt / dx) * pHalf k +
      (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) - phiPrev k)) -
    (dx / dt) * (∑ k ∈ incidentEdges G q, S k * mu k * pMin)

lemma printedMaxWithdrawalAtMinPressure_def {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ)
    (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ) (pMin : ℝ) :
    printedMaxWithdrawalAtMinPressure G q dt dx S lam D mu phiPrev pHalf dHalfTot pMin =
      (∑ k ∈ incidentEdges G q, S k * ((dt / dx) * pHalf k +
          (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) - phiPrev k)) -
        (dx / dt) * (∑ k ∈ incidentEdges G q, S k * mu k * pMin) := by rfl

/-- **Exact Step-Ratio Discrepancy Identity for `printedMaxWithdrawalAtMinPressure`**: whenever
`∑ k ∈ incidentEdges G q, S k * mu k ≠ 0`, evaluating `nodalPressureExplicit` at
`printedMaxWithdrawalAtMinPressure` overshoots `pMin` by `((dx / dt) ^ 2 - 1) * pMin`. -/
theorem nodalPressure_at_printedMaxWithdrawal_sub_pMin {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx : ℝ) (S lam D mu phiPrev pHalf dHalfTot : V × V → ℝ)
    (hden : ∑ k ∈ incidentEdges G q, S k * mu k ≠ 0) (pMin : ℝ) :
    nodalPressureExplicit G q dt dx S lam D mu phiPrev pHalf dHalfTot 0
        (printedMaxWithdrawalAtMinPressure G q dt dx S lam D mu phiPrev pHalf dHalfTot pMin) -
      pMin = ((dx / dt) ^ 2 - 1) * pMin := by
  rw [nodalPressureExplicit_def, printedMaxWithdrawalAtMinPressure_def]
  have hsum_neg : (∑ k ∈ incidentEdges G q, S k * ((dt / dx) * pHalf k +
        (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) - phiPrev k)) =
      -∑ k ∈ incidentEdges G q, S k *
        (phiPrev k - (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) -
          (dt / dx) * pHalf k) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_pMin : (∑ k ∈ incidentEdges G q, S k * mu k * pMin) =
      (∑ k ∈ incidentEdges G q, S k * mu k) * pMin := by rw [← Finset.sum_mul]
  rw [hsum_neg, hsum_pMin]
  set SumT : ℝ := ∑ k ∈ incidentEdges G q, S k *
    (phiPrev k - (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / dHalfTot k) -
      (dt / dx) * pHalf k)
  set Den : ℝ := ∑ k ∈ incidentEdges G q, S k * mu k
  have hnum : 0 - (-SumT - (dx / dt) * (Den * pMin)) - SumT = ((dx / dt) * pMin) * Den := by ring
  rw [hnum, mul_div_cancel_right₀ _ hden]; ring

/-- **Counterexample for Printed Maximum Withdrawal Formula**: at consumer withdrawal junction
`q = 2` (`N3`) of `benchmarkDigraph` with spatial step `dx = 100` m, time step `dt = 0.1` s, and
minimum required pressure `pMin = 3.0e6` Pa (`3` MPa), `maxWithdrawalAtMinPressure` achieves `pMin`
identically whereas `printedMaxWithdrawalAtMinPressure` produces a nodal pressure exceeding `pMin`
by `(10^6 - 1) * 3.0e6` Pa (`≠ pMin`). -/
theorem erratum3_printedMaxWithdrawal_pressure_mismatch :
    let dt : ℝ := 0.1
    let dx : ℝ := 100
    let D : Fin 5 × Fin 5 → ℝ := fun _ ↦ 0.9144
    let lam : Fin 5 × Fin 5 → ℝ := fun _ ↦ 0.01
    let S : Fin 5 × Fin 5 → ℝ := fun k ↦ crossSectionArea (D k)
    let mu : Fin 5 × Fin 5 → ℝ := fun _ ↦ 1
    let phiPrev : Fin 5 × Fin 5 → ℝ := fun k ↦ if k = (2, 3) then 83.33 else -233.3
    let pHalf : Fin 5 × Fin 5 → ℝ := fun _ ↦ 3540078.3
    let dHalfTot : Fin 5 × Fin 5 → ℝ := fun _ ↦ 45
    let pMin : ℝ := 3.0e6
    nodalPressureExplicit benchmarkDigraph 2 dt dx S lam D mu phiPrev pHalf dHalfTot 0
        (maxWithdrawalAtMinPressure benchmarkDigraph 2 dt dx S lam D mu
          phiPrev pHalf dHalfTot pMin) = pMin ∧
      nodalPressureExplicit benchmarkDigraph 2 dt dx S lam D mu phiPrev pHalf dHalfTot 0
        (printedMaxWithdrawalAtMinPressure benchmarkDigraph 2 dt dx S lam D mu
          phiPrev pHalf dHalfTot pMin) - pMin = 2999997000000 ∧
      nodalPressureExplicit benchmarkDigraph 2 dt dx S lam D mu phiPrev pHalf dHalfTot 0
        (printedMaxWithdrawalAtMinPressure benchmarkDigraph 2 dt dx S lam D mu
          phiPrev pHalf dHalfTot pMin) ≠ pMin := by
  intro dt dx D lam S mu phiPrev pHalf dHalfTot pMin
  have hinc : incidentEdges benchmarkDigraph 2 = {(2, 3), (1, 2)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  have hS0 : 0 < crossSectionArea 0.9144 := crossSectionArea_pos (by norm_num)
  have hden_pos : 0 < ∑ k ∈ incidentEdges benchmarkDigraph 2, S k * mu k := by
    rw [hinc, Finset.sum_pair (by decide)]; dsimp [S, D, mu]; linarith
  have hdt_pos : 0 < dt := by norm_num [dt]
  have hdx_pos : 0 < dx := by norm_num [dx]
  have hatt := nodalPressure_at_maxWithdrawal_eq_pmin benchmarkDigraph 2
    hdt_pos hdx_pos S lam D mu phiPrev pHalf dHalfTot hden_pos pMin
  have hprt := nodalPressure_at_printedMaxWithdrawal_sub_pMin benchmarkDigraph 2
    dt dx S lam D mu phiPrev pHalf dHalfTot hden_pos.ne' pMin
  have hval : ((dx / dt) ^ 2 - 1) * pMin = 2999997000000 := by dsimp [dx, dt, pMin]; norm_num
  rw [hval] at hprt
  exact ⟨hatt, hprt, by linarith⟩

end PressureMonitoring

/-! ### Demonstration of Hydrogen Monitoring Policy at Node N4 of the Benchmark Network -/

section Node4MonitoringDemonstration

/-- Pre-planned constant pure-hydrogen injection rate (`2` kg/s) at diamond-merge junction `N4`
(`3 : Fin 5` of `benchmarkDigraph`). -/
def node4PlannedH2Injection : ℝ := 2

lemma node4PlannedH2Injection_def : node4PlannedH2Injection = 2 := by rfl

/-- Prescribed maximum allowable post-mixing hydrogen mass fraction (`0.033`, i.e., `3.3%`) at
junction `N4`. -/
def node4MaxH2MassFraction : ℝ := 0.033

lemma node4MaxH2MassFraction_def : node4MaxH2MassFraction = 0.033 := by rfl

/-- Baseline compressor boost ratio (`1.2242249`) on outgoing pipe `(3, 4)` leaving junction `N4`.
-/
def node4MonitoringBoost : ℝ := 1.2242249

/-- Compressor boost assignment at junction `N4`: `node4MonitoringBoost` on outgoing pipe `(3, 4)`
and `1` on uncompressed incoming pipes `(2, 3)` and `(1, 3)`. -/
def node4MonitoringMu (k : Fin 5 × Fin 5) : ℝ := if k = (3, 4) then node4MonitoringBoost else 1

/-- Ideal-gas two-component adjacent cell partial densities (`Fin 2 → ℝ`, with constituent `0`
denoting hydrogen and constituent `1` denoting natural gas) carrying `2%` hydrogen by mass into
junction `N4` and boosted by `node4MonitoringBoost` on compressed outgoing pipe `(3, 4)`. -/
def node4MonitoringCellDensity (k : Fin 5 × Fin 5) : Fin 2 → ℝ :=
  fun α ↦ node4MonitoringMu k * (![0.5, 24.5] : Fin 2 → ℝ) α

/-- Local outward previous-step boundary fluxes at junction `N4` corresponding to `70` kg/s
entering from pipe `(2, 3)`, `50` kg/s entering from pipe `(1, 3)`, and `120` kg/s exiting into
pipe `(3, 4)` using the canonical `benchmarkPipeGeometry` areas. -/
noncomputable def node4MonitoringPrevFlux (k : Fin 5 × Fin 5) : ℝ :=
  if k = (3, 4) then 120 / (benchmarkPipeGeometry (3, 4)).area
  else if k = (2, 3) then -70 / (benchmarkPipeGeometry (2, 3)).area
  else if k = (1, 3) then -50 / (benchmarkPipeGeometry (1, 3)).area
  else 0

/-- Adjacent cell ideal-gas mixture pressure at junction `N4` (`R = ![5808, 476.2]`, `T = 300`). -/
def node4MonitoringPressure (k : Fin 5 × Fin 5) : ℝ :=
  idealMixturePressure (![5808, 476.2] : Fin 2 → ℝ) 300 (node4MonitoringCellDensity k)

/-- Adjacent cell total density at junction `N4`. -/
def node4MonitoringTotDensity (k : Fin 5 × Fin 5) : ℝ :=
  totalDensity (node4MonitoringCellDensity k)

/-- Incoming hydrogen mass fraction at junction `N4`. -/
noncomputable def node4MonitoringH2Frac (k : Fin 5 × Fin 5) : ℝ :=
  massFraction (node4MonitoringCellDensity k) 0

/-- Maximum allowable pure-hydrogen injection rate at junction `N4` (`dt = 0.1`, `dx = 500`) on
`benchmarkPipeGeometry`. -/
noncomputable def node4MonitoringMaxInjection : ℝ :=
  maxInjectionAtMassFractionLimit benchmarkDigraph 3 0.1 500
    (fun k ↦ (benchmarkPipeGeometry k).area) (fun k ↦ (benchmarkPipeGeometry k).friction)
    (fun k ↦ (benchmarkPipeGeometry k).diameter) node4MonitoringMu
    node4MonitoringPrevFlux node4MonitoringPressure node4MonitoringTotDensity
    node4MonitoringH2Frac 1 node4MaxH2MassFraction

/-- Post-mixing hydrogen mass fraction at junction `N4` as a function of pure-hydrogen injection
rate `Fs` (`dt = 0.1`, `dx = 500`) on `benchmarkPipeGeometry`. -/
noncomputable def node4MonitoringPostMixConc (Fs : ℝ) : ℝ :=
  injectionPostMixConc benchmarkDigraph 3 0.1 500
    (fun k ↦ (benchmarkPipeGeometry k).area) (fun k ↦ (benchmarkPipeGeometry k).friction)
    (fun k ↦ (benchmarkPipeGeometry k).diameter) node4MonitoringMu
    node4MonitoringPrevFlux node4MonitoringPressure node4MonitoringTotDensity
    node4MonitoringH2Frac 1 Fs

private lemma node4Monitoring_edge_sets :
    incomingEdges benchmarkDigraph 3 = {(2, 3), (1, 3)} ∧
      outgoingEdges benchmarkDigraph 3 = {(3, 4)} ∧
      incidentEdges benchmarkDigraph 3 = {(3, 4), (2, 3), (1, 3)} :=
  ⟨by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp,
   by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp,
   by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp⟩

private lemma node4Monitoring_eos_and_area (k : Fin 5 × Fin 5) :
    1 ≤ node4MonitoringMu k ∧ node4MonitoringH2Frac k = 0.02 ∧
      node4MonitoringPressure k = node4MonitoringMu k * 4371270 ∧
      node4MonitoringTotDensity k = node4MonitoringMu k * 25 := by
  have hmu : 1 ≤ node4MonitoringMu k := by
    dsimp [node4MonitoringMu, node4MonitoringBoost]; split_ifs <;> norm_num
  have hc : node4MonitoringH2Frac k = 0.02 := by
    rw [node4MonitoringH2Frac]
    change massFraction (fun α ↦ node4MonitoringMu k * (![0.5, 24.5] : Fin 2 → ℝ) α) 0 = 0.02
    rw [massFraction_fun_mul_left (by linarith), massFraction_def, totalDensity_def,
      Fin.sum_univ_two]; norm_num
  have hp : node4MonitoringPressure k = node4MonitoringMu k * 4371270 := by
    rw [node4MonitoringPressure, idealMixturePressure_def, Fin.sum_univ_two]
    dsimp [node4MonitoringCellDensity]; ring
  have hd : node4MonitoringTotDensity k = node4MonitoringMu k * 25 := by
    rw [node4MonitoringTotDensity, totalDensity_def, Fin.sum_univ_two]
    dsimp [node4MonitoringCellDensity]; ring
  exact ⟨hmu, hc, hp, hd⟩

private lemma node4Monitoring_area_bounds :
    0.4 < (benchmarkPipeGeometry (3, 4)).area ∧ 0.4 < (benchmarkPipeGeometry (2, 3)).area ∧
      0.2 < (benchmarkPipeGeometry (1, 3)).area ∧
      1 < ∑ r ∈ incidentEdges benchmarkDigraph 3,
        (benchmarkPipeGeometry r).area * node4MonitoringMu r := by
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have h34 : 0.4 < (benchmarkPipeGeometry (3, 4)).area := by
    rw [PipeGeometry.area_def, benchmarkPipeGeometry_34, crossSectionArea_def]; nlinarith
  have h23 : 0.4 < (benchmarkPipeGeometry (2, 3)).area := by
    rw [PipeGeometry.area_def, benchmarkPipeGeometry_23, crossSectionArea_def]; nlinarith
  have h13 : 0.2 < (benchmarkPipeGeometry (1, 3)).area := by
    rw [PipeGeometry.area_def, benchmarkPipeGeometry_13, crossSectionArea_def]; nlinarith
  refine ⟨h34, h23, h13, ?_⟩
  rw [node4Monitoring_edge_sets.2.2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  change 1 < (benchmarkPipeGeometry (3, 4)).area * 1.2242249 +
    ((benchmarkPipeGeometry (2, 3)).area * 1 + (benchmarkPipeGeometry (1, 3)).area * 1)
  nlinarith

private lemma node4Monitoring_baseline_bounds :
    let B : Fin 5 × Fin 5 → ℝ := fun k ↦
      monitoringTheta 0.1 500 (benchmarkPipeGeometry k).friction
        (benchmarkPipeGeometry k).diameter (node4MonitoringPrevFlux k)
        (node4MonitoringPressure k) (node4MonitoringTotDensity k) +
      node4MonitoringMu k * monitoringUpsilon benchmarkDigraph 3 0.1 500
        (fun r ↦ (benchmarkPipeGeometry r).area) (fun r ↦ (benchmarkPipeGeometry r).friction)
        (fun r ↦ (benchmarkPipeGeometry r).diameter) node4MonitoringMu
        node4MonitoringPrevFlux node4MonitoringPressure node4MonitoringTotDensity
    118 < (benchmarkPipeGeometry (3, 4)).area * B (3, 4) ∧
      (benchmarkPipeGeometry (3, 4)).area * B (3, 4) < 121 := by
  intro B
  obtain ⟨hS34, hS23, hS13, hDen_gt⟩ := node4Monitoring_area_bounds
  have hinc := node4Monitoring_edge_sets.2.2
  set S : Fin 5 × Fin 5 → ℝ := fun k ↦ (benchmarkPipeGeometry k).area
  set lam : Fin 5 × Fin 5 → ℝ := fun k ↦ (benchmarkPipeGeometry k).friction
  set D : Fin 5 × Fin 5 → ℝ := fun k ↦ (benchmarkPipeGeometry k).diameter
  set mu := node4MonitoringMu
  set Den : ℝ := ∑ r ∈ incidentEdges benchmarkDigraph 3, S r * mu r
  set fric : Fin 5 × Fin 5 → ℝ := fun k ↦
    (0.1 * lam k / (2 * D k)) *
      (node4MonitoringPrevFlux k * |node4MonitoringPrevFlux k| / node4MonitoringTotDensity k)
  have hf34 : 0 < S (3, 4) * fric (3, 4) ∧ S (3, 4) * fric (3, 4) < 0.7 := by
    have hSpos : 0 < S (3, 4) := by linarith
    have heq : S (3, 4) * fric (3, 4) = (14.4 / (1.8288 * 30.6056225)) / S (3, 4) := by
      have hphi : node4MonitoringPrevFlux (3, 4) = 120 / S (3, 4) := rfl
      have hlam : lam (3, 4) = 0.01 := by dsimp [lam]; rw [benchmarkPipeGeometry_34]
      have hD : D (3, 4) = 0.9144 := by dsimp [D]; rw [benchmarkPipeGeometry_34]
      dsimp [fric]
      rw [hlam, hD, hphi, abs_of_pos (div_pos (by norm_num) hSpos),
        (node4Monitoring_eos_and_area (3, 4)).2.2.2]
      change S (3, 4) * (0.1 * 0.01 / (2 * 0.9144) *
          (120 / S (3, 4) * (120 / S (3, 4)) / (1.2242249 * 25))) = _
      field_simp [hSpos.ne']; ring
    rw [heq]; exact ⟨div_pos (by norm_num) hSpos, (div_lt_iff₀ hSpos).mpr (by linarith [hS34])⟩
  have hf23 : -0.3 < S (2, 3) * fric (2, 3) ∧ S (2, 3) * fric (2, 3) < 0 := by
    have hSpos : 0 < S (2, 3) := by linarith
    have heq : S (2, 3) * fric (2, 3) = -((4.9 / (1.8288 * 25)) / S (2, 3)) := by
      have hphi : node4MonitoringPrevFlux (2, 3) = -70 / S (2, 3) := rfl
      have hlam : lam (2, 3) = 0.01 := by dsimp [lam]; rw [benchmarkPipeGeometry_23]
      have hD : D (2, 3) = 0.9144 := by dsimp [D]; rw [benchmarkPipeGeometry_23]
      dsimp [fric]
      rw [hlam, hD, hphi, abs_of_neg (div_neg_of_neg_of_pos (by norm_num) hSpos),
        (node4Monitoring_eos_and_area (2, 3)).2.2.2]
      change S (2, 3) * (0.1 * 0.01 / (2 * 0.9144) *
          (-70 / S (2, 3) * -(-70 / S (2, 3)) / (1 * 25))) = _
      field_simp [hSpos.ne']; ring
    rw [heq]; exact ⟨neg_lt_neg_iff.mpr ((div_lt_iff₀ hSpos).mpr (by linarith [hS23])),
      neg_neg_of_pos (div_pos (by norm_num) hSpos)⟩
  have hf13 : -0.6 < S (1, 3) * fric (1, 3) ∧ S (1, 3) * fric (1, 3) < 0 := by
    have hSpos : 0 < S (1, 3) := by linarith
    have heq : S (1, 3) * fric (1, 3) = -((3.75 / (1.27 * 25)) / S (1, 3)) := by
      have hphi : node4MonitoringPrevFlux (1, 3) = -50 / S (1, 3) := rfl
      have hlam : lam (1, 3) = 0.015 := by dsimp [lam]; rw [benchmarkPipeGeometry_13]
      have hD : D (1, 3) = 0.6350 := by dsimp [D]; rw [benchmarkPipeGeometry_13]
      dsimp [fric]
      rw [hlam, hD, hphi, abs_of_neg (div_neg_of_neg_of_pos (by norm_num) hSpos),
        (node4Monitoring_eos_and_area (1, 3)).2.2.2]
      change S (1, 3) * (0.1 * 0.015 / (2 * 0.6350) *
          (-50 / S (1, 3) * -(-50 / S (1, 3)) / (1 * 25))) = _
      field_simp [hSpos.ne']; ring
    rw [heq]; exact ⟨neg_lt_neg_iff.mpr ((div_lt_iff₀ hSpos).mpr (by linarith [hS13])),
      neg_neg_of_pos (div_pos (by norm_num) hSpos)⟩
  set Fsum : ℝ := ∑ k ∈ incidentEdges benchmarkDigraph 3, S k * fric k
  have hFsum : -0.9 < Fsum ∧ Fsum < 0.7 := by
    dsimp [Fsum]; rw [hinc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    exact ⟨by linarith, by linarith⟩
  have hphi_sum :
      (∑ k ∈ incidentEdges benchmarkDigraph 3, S k * node4MonitoringPrevFlux k) = 0 := by
    rw [hinc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h1 : S (3, 4) * node4MonitoringPrevFlux (3, 4) = 120 := mul_div_cancel₀ 120 (by linarith)
    have h2 : S (2, 3) * node4MonitoringPrevFlux (2, 3) = -70 := mul_div_cancel₀ (-70) (by linarith)
    have h3 : S (1, 3) * node4MonitoringPrevFlux (1, 3) = -50 := mul_div_cancel₀ (-50) (by linarith)
    linarith
  have hUps : monitoringUpsilon benchmarkDigraph 3 0.1 500 S lam D mu node4MonitoringPrevFlux
      node4MonitoringPressure node4MonitoringTotDensity = (0.1 / 500) * 4371270 + Fsum / Den := by
    rw [monitoringUpsilon_eq_neg_sum_monitoringTheta_div]
    change _ / Den = _
    have hp_sum : (∑ k ∈ incidentEdges benchmarkDigraph 3,
        S k * ((0.1 / 500) * node4MonitoringPressure k)) = (0.1 / 500) * 4371270 * Den := by
      dsimp [Den]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [(node4Monitoring_eos_and_area k).2.2.1]; ring
    have hexp : (∑ k ∈ incidentEdges benchmarkDigraph 3, S k *
        monitoringTheta 0.1 500 (lam k) (D k) (node4MonitoringPrevFlux k)
          (node4MonitoringPressure k) (node4MonitoringTotDensity k)) =
        -Fsum - (0.1 / 500) * 4371270 * Den := by
      calc _ = (∑ k ∈ incidentEdges benchmarkDigraph 3, S k * node4MonitoringPrevFlux k) - Fsum -
            ∑ k ∈ incidentEdges benchmarkDigraph 3,
              S k * ((0.1 / 500) * node4MonitoringPressure k) := by
              dsimp [Fsum, fric]; simp only [monitoringTheta_def, mul_sub, Finset.sum_sub_distrib]
        _ = -Fsum - (0.1 / 500) * 4371270 * Den := by rw [hphi_sum, hp_sum]; ring
    rw [hexp]; have hDen_ne : Den ≠ 0 := by linarith
    field_simp [hDen_ne]; ring
  have hSB34 : S (3, 4) * B (3, 4) =
      120 - S (3, 4) * fric (3, 4) + ((S (3, 4) * mu (3, 4)) / Den) * Fsum := by
    have h1 : S (3, 4) * node4MonitoringPrevFlux (3, 4) = 120 := mul_div_cancel₀ 120 (by linarith)
    dsimp [B, fric]; rw [monitoringTheta_def, hUps, (node4Monitoring_eos_and_area (3, 4)).2.2.1]
    linear_combination h1
  have hw_nn : 0 ≤ (S (3, 4) * mu (3, 4)) / Den :=
    div_nonneg (mul_nonneg (by linarith) (by linarith [(node4Monitoring_eos_and_area (3, 4)).1]))
      (by linarith)
  have hw_le : (S (3, 4) * mu (3, 4)) / Den ≤ 1 := by
    refine (div_le_one (by linarith)).mpr ?_
    exact Finset.single_le_sum (f := fun r ↦ S r * mu r)
      (fun r _ ↦ mul_nonneg (PipeGeometry.area_nonneg (benchmarkPipeGeometry r))
        (by linarith [(node4Monitoring_eos_and_area r).1])) (by rw [hinc]; simp)
  rw [hSB34]; exact ⟨by nlinarith [hf34.2, hFsum.1], by nlinarith [hf34.1, hFsum.2]⟩

/-- **Node-N4 Hydrogen Monitoring Demonstration**: on `benchmarkDigraph` with
`benchmarkPipeGeometry` at junction `q = 3` (`N4`), ideal-gas EOS (`R = ![5808, 476.2]`, `T = 300`,
`dt = 0.1`), incoming `2%` blended hydrogen from upstream node `N1`, and compressor boost
`1.2242249` on outgoing pipe `(3, 4)`:
- the uncurtailed `2` kg/s pure-hydrogen injection strictly violates the `0.033` (`3.3%`) limit;
- `monitoredInjection` curtails the `2` kg/s planned injection to a strictly positive rate in
  `Set.Ioo 0 2`; and
- the curtailed injection maintains the post-mixing hydrogen mass fraction at `0.033` identically.
-/
theorem node4Monitoring_curtails_and_enforces_bound :
    let Fmon := monitoredInjection node4PlannedH2Injection node4MonitoringMaxInjection
    (∀ k ∈ incomingEdges benchmarkDigraph 3, node4MonitoringH2Frac k = 0.02) ∧
      node4MaxH2MassFraction < node4MonitoringPostMixConc node4PlannedH2Injection ∧
      0 < Fmon ∧ Fmon < node4PlannedH2Injection ∧
      node4MonitoringPostMixConc Fmon = node4MaxH2MassFraction := by
  intro Fmon
  obtain ⟨hin_set, hout_set, hinc_set⟩ := node4Monitoring_edge_sets
  obtain ⟨hS34, hS23, hS13, hDen_gt⟩ := node4Monitoring_area_bounds
  have hB34 := node4Monitoring_baseline_bounds
  set S : Fin 5 × Fin 5 → ℝ := fun k ↦ (benchmarkPipeGeometry k).area
  set lam : Fin 5 × Fin 5 → ℝ := fun k ↦ (benchmarkPipeGeometry k).friction
  set D : Fin 5 × Fin 5 → ℝ := fun k ↦ (benchmarkPipeGeometry k).diameter
  set mu := node4MonitoringMu
  set Den : ℝ := ∑ r ∈ incidentEdges benchmarkDigraph 3, S r * mu r
  have hDen_comm : (∑ r ∈ incidentEdges benchmarkDigraph 3, mu r * S r) = Den :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm (mu r) (S r)
  set B : Fin 5 × Fin 5 → ℝ := fun k ↦
    monitoringTheta 0.1 500 (lam k) (D k) (node4MonitoringPrevFlux k) (node4MonitoringPressure k)
      (node4MonitoringTotDensity k) +
    mu k * monitoringUpsilon benchmarkDigraph 3 0.1 500 S lam D mu node4MonitoringPrevFlux
      node4MonitoringPressure node4MonitoringTotDensity
  have hSmu_nn : ∀ r ∈ incidentEdges benchmarkDigraph 3, 0 ≤ S r * mu r := fun r _ ↦
    mul_nonneg (PipeGeometry.area_nonneg (benchmarkPipeGeometry r))
      (by linarith [(node4Monitoring_eos_and_area r).1])
  have hout_pos : 0 < ∑ k ∈ outgoingEdges benchmarkDigraph 3, S k * B k := by
    rw [hout_set, Finset.sum_singleton]; exact lt_trans (by norm_num) hB34.1
  have hzero : (∑ k ∈ outgoingEdges benchmarkDigraph 3, S k * B k) +
      (∑ k ∈ incomingEdges benchmarkDigraph 3, S k * B k) = 0 := by
    rw [← sum_incidentEdges_eq_add benchmarkDigraph 3]
    exact sum_incidentEdges_baselineOutwardFlux_eq_zero benchmarkDigraph 3 0.1 500
      S lam D mu node4MonitoringPrevFlux node4MonitoringPressure node4MonitoringTotDensity
      (by linarith)
  set NumM : ℝ := -(∑ k ∈ incomingEdges benchmarkDigraph 3, node4MonitoringH2Frac k * S k * B k) -
    node4MaxH2MassFraction * (∑ k ∈ outgoingEdges benchmarkDigraph 3, S k * B k)
  set DenM : ℝ := node4MaxH2MassFraction * (∑ k ∈ outgoingEdges benchmarkDigraph 3,
      S k * (mu k / (∑ r ∈ incidentEdges benchmarkDigraph 3, mu r * S r))) +
    (∑ k ∈ incomingEdges benchmarkDigraph 3,
      node4MonitoringH2Frac k * S k *
        (mu k / (∑ r ∈ incidentEdges benchmarkDigraph 3, mu r * S r))) - 1
  have hNumM_eq : NumM = -0.013 * (S (3, 4) * B (3, 4)) := by
    dsimp [NumM]
    rw [hin_set, hout_set, Finset.sum_pair (by decide), Finset.sum_singleton,
      (node4Monitoring_eos_and_area (2, 3)).2.1, (node4Monitoring_eos_and_area (1, 3)).2.1,
      node4MaxH2MassFraction_def]
    rw [hin_set, hout_set, Finset.sum_pair (by decide), Finset.sum_singleton] at hzero; linarith
  have hNumM_bounds : -1.573 < NumM ∧ NumM < -1.534 := by
    rw [hNumM_eq]; exact ⟨by linarith [hB34.2], by linarith [hB34.1]⟩
  have hw_sum : S (3, 4) * (mu (3, 4) / Den) +
      (S (2, 3) * (mu (2, 3) / Den) + S (1, 3) * (mu (1, 3) / Den)) = 1 := by
    have h1 : Den = S (3, 4) * mu (3, 4) + S (2, 3) * mu (2, 3) + S (1, 3) * mu (1, 3) := by
      dsimp [Den]; rw [hinc_set, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
    have hDen_ne : Den ≠ 0 := by linarith
    field_simp [hDen_ne]; linarith
  have hDenM_bounds : -0.98 < DenM ∧ DenM < -0.967 := by
    dsimp [DenM]
    rw [hout_set, hin_set, Finset.sum_singleton, Finset.sum_pair (by decide), hDen_comm,
      (node4Monitoring_eos_and_area (2, 3)).2.1, (node4Monitoring_eos_and_area (1, 3)).2.1,
      node4MaxH2MassFraction_def]
    have hw34 : 0 < S (3, 4) * (mu (3, 4) / Den) :=
      mul_pos (by linarith)
        (div_pos (by linarith [(node4Monitoring_eos_and_area (3, 4)).1]) (by linarith))
    have hwin : 0 < S (2, 3) * (mu (2, 3) / Den) + S (1, 3) * (mu (1, 3) / Den) :=
      add_pos (mul_pos (by linarith)
          (div_pos (by linarith [(node4Monitoring_eos_and_area (2, 3)).1]) (by linarith)))
        (mul_pos (by linarith)
          (div_pos (by linarith [(node4Monitoring_eos_and_area (1, 3)).1]) (by linarith)))
    exact ⟨by nlinarith, by nlinarith⟩
  have hFmax : 0 < node4MonitoringMaxInjection ∧
      node4MonitoringMaxInjection < node4PlannedH2Injection := by
    have heq : node4MonitoringMaxInjection = (-NumM) / (-DenM) := (neg_div_neg_eq NumM DenM).symm
    have hpos_den : 0 < -DenM := by linarith [hDenM_bounds.2]
    rw [heq, node4PlannedH2Injection_def]
    exact ⟨div_pos (by linarith [hNumM_bounds.2]) hpos_den,
      (div_lt_iff₀ hpos_den).mpr (by linarith [hNumM_bounds.1, hDenM_bounds.2])⟩
  have hFmon_eq : Fmon = node4MonitoringMaxInjection :=
    monitoredInjection_eq_max_of_le hFmax.1.le hFmax.2.le
  have hQ2_pos := sum_outgoingEdges_monitoringFluxOfInjection_pos benchmarkDigraph 3 0.1 500
    hSmu_nn (by linarith) hout_pos (by norm_num : (0 : ℝ) ≤ 2)
  have hexceeds : node4MaxH2MassFraction <
      node4MonitoringPostMixConc node4PlannedH2Injection := by
    rw [node4PlannedH2Injection_def, node4MonitoringPostMixConc, injectionPostMixConc_def,
      lt_div_iff₀ hQ2_pos]
    have hdiff : ((∑ k ∈ incomingEdges benchmarkDigraph 3, S k *
        (-monitoringFluxOfInjection benchmarkDigraph 3 0.1 500 S lam D mu node4MonitoringPrevFlux
          node4MonitoringPressure node4MonitoringTotDensity 2 k) * node4MonitoringH2Frac k) +
        2 * 1) -
        node4MaxH2MassFraction * (∑ k ∈ outgoingEdges benchmarkDigraph 3, S k *
          monitoringFluxOfInjection benchmarkDigraph 3 0.1 500 S lam D mu node4MonitoringPrevFlux
            node4MonitoringPressure node4MonitoringTotDensity 2 k) = NumM - 2 * DenM :=
      injectionPostMixConc_balance_diff_eq benchmarkDigraph 3 0.1 500
        S lam D mu node4MonitoringPrevFlux node4MonitoringPressure node4MonitoringTotDensity
        node4MonitoringH2Frac 1 node4MaxH2MassFraction 2
    exact sub_pos.mp (hdiff.symm ▸ (by linarith [hNumM_bounds.1, hDenM_bounds.2]))
  have hQFmax_pos := sum_outgoingEdges_monitoringFluxOfInjection_pos benchmarkDigraph 3 0.1 500
    hSmu_nn (by linarith) hout_pos hFmax.1.le
  have henforce : node4MonitoringPostMixConc Fmon = node4MaxH2MassFraction := by
    rw [hFmon_eq, node4MonitoringPostMixConc]
    exact injectionPostMixConc_at_maxInjection_eq benchmarkDigraph 3 0.1 500
      S lam D mu node4MonitoringPrevFlux node4MonitoringPressure node4MonitoringTotDensity
      node4MonitoringH2Frac 1 node4MaxH2MassFraction (by linarith [hDenM_bounds.2]) hQFmax_pos.ne'
  exact ⟨fun k _ ↦ (node4Monitoring_eos_and_area k).2.1, hexceeds,
    hFmon_eq ▸ hFmax.1, hFmon_eq ▸ hFmax.2, henforce⟩

end Node4MonitoringDemonstration

end Papers.arxiv_2404_04451
