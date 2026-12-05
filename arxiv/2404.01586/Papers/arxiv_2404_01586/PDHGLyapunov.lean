module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_01586.PDHGSaddlePoint

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PDHG Chambolle-Pock Lyapunov Energy, Fejér Descent, and 3D Stationary Witness

Formalizes the G-prox primal-dual weighted metric distance, the primal-dual coupling cross term,
the Chambolle-Pock Lyapunov energy functional, its nonnegativity and one-step Fejér descent under
`σ_u * σ_φ ≤ 1`, its Section 4 Onsager-Boltzmann unit-step specialization, and an explicit
jointly verified stationary witness on `unitCube3D` (`meshGrid16Cube3D`, `N_T = 8`, `T = 1`,
`deg = 3`, `N = 3`, `α = 1`, `β ≡ 1`, `σ_u = σ_φ = 1`) (`arXiv:2404.01586v1`, Sections 3.3 and
4.1). All declarations depend only on standard Lean axioms.

## Main declarations

* `pdhgMetricDistSq`, `pdhgMetricDistSq_self`, `pdhgCrossTerm`, `pdhgLyapunovEnergy`:
  G-prox primal-dual metric distance, cross term, and Chambolle-Pock Lyapunov energy.
* `pdhgLyapunovEnergy_nonneg`, `pdhgLyapunovEnergy_step_le`, `pdhgLyapunovEnergy_step_monotone`,
  `pdhgLyapunovEnergy_step_le_onsagerBoltzmann`: Lyapunov energy nonnegativity, one-step Fejér
  descent, monotonicity, and Onsager-Boltzmann specialization at `σ_u = σ_φ = 1`.
* `unitCube3D_pdhg_stationary_witness`: explicit stationary triple `(u*, ϱ*, φ*)` on
  `unitCube3D` (`meshGrid16Cube3D`, `N_T = 8`, `deg = 3`, `N = 3`) jointly witnessing admissibility,
  `IsPDHGStep`, `IsSaddlePointOn`, and `pdhgLyapunovEnergy_step_le_onsagerBoltzmann`.

## Source correspondence

* `arXiv:2404.01586v1`, Sections 3.3 and 4.1 (`σ_u = σ_φ = 1`, `16 × 16 × 16` mesh on `[0, 1]^3`):
  `pdhgMetricDistSq`, `pdhgCrossTerm`, `pdhgLyapunovEnergy`, `pdhgLyapunovEnergy_nonneg`,
  `pdhgLyapunovEnergy_step_le`, `pdhgLyapunovEnergy_step_monotone`,
  `pdhgLyapunovEnergy_step_le_onsagerBoltzmann`, `unitCube3D_pdhg_stationary_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Polynomial Topology

/-! ### 1. Chambolle-Pock Lyapunov Energy, Fejér Descent, and Stationary Witness -/

section LyapunovDescent

variable {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ} {deg : ℕ}

/-- G-prox primal-dual weighted squared metric distance between `(u, ϱ, φ)` and `(u', ϱ', φ')`. -/
def pdhgMetricDistSq (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (σ_u σ_φ : ℝ) (u : PrimalTuple d N) (ϱ : SpaceField d) (φ : DualTuple d N)
    (u' : PrimalTuple d N) (ϱ' : SpaceField d) (φ' : DualTuple d N) : ℝ :=
  (1 / (2 * σ_u)) * (discretePrimalSqDist T a b N_T M deg u u' +
      discreteSpatialIntegral a b M deg (fun x ↦ (ϱ x - ϱ' x) ^ 2)) +
    (1 / (2 * σ_φ)) * discreteDualBilinearForm T a b N_T M deg (φ - φ') (φ - φ')

theorem pdhgMetricDistSq_def (σ_u σ_φ : ℝ) (u : PrimalTuple d N) (ϱ : SpaceField d)
    (φ : DualTuple d N) (u' : PrimalTuple d N) (ϱ' : SpaceField d) (φ' : DualTuple d N) :
    pdhgMetricDistSq T a b N_T M deg σ_u σ_φ u ϱ φ u' ϱ' φ' =
      (1 / (2 * σ_u)) * (discretePrimalSqDist T a b N_T M deg u u' +
          discreteSpatialIntegral a b M deg (fun x ↦ (ϱ x - ϱ' x) ^ 2)) +
        (1 / (2 * σ_φ)) * discreteDualBilinearForm T a b N_T M deg (φ - φ') (φ - φ') := by rfl

@[simp] theorem pdhgMetricDistSq_self (σ_u σ_φ : ℝ) (u : PrimalTuple d N) (ϱ : SpaceField d)
    (φ : DualTuple d N) : pdhgMetricDistSq T a b N_T M deg σ_u σ_φ u ϱ φ u ϱ φ = 0 := by
  rw [pdhgMetricDistSq_def, discretePrimalSqDist_self]
  have h1 : discreteSpatialIntegral a b M deg (fun x ↦ (ϱ x - ϱ x) ^ 2) = 0 := by
    rw [discreteSpatialIntegral_def]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
  have h2 : discreteDualBilinearForm T a b N_T M deg (φ - φ) (φ - φ) = 0 := by
    simp only [discreteDualBilinearForm_def, discreteSpacetimeScalarPairing_def,
      discreteSpacetimeVecPairing_def, discreteTerminalPairing_def]
    have hd : (∑ i : Fin N, (discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
          deriv (fun τ ↦ (φ - φ) i τ x) t * deriv (fun τ ↦ (φ - φ) i τ x) t) +
        discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
          ⟪euclidGrad ((φ - φ) i t) x, euclidGrad ((φ - φ) i t) x⟫_ℝ) +
        discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
          cycDiff ((φ - φ) · t x) i * cycDiff ((φ - φ) · t x) i))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hz1 : discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
          deriv (fun τ ↦ (φ - φ) i τ x) t * deriv (fun τ ↦ (φ - φ) i τ x) t) = 0 := by
        rw [discreteSpacetimeIntegral_def]
        exact Finset.sum_eq_zero fun ti _ ↦ Finset.sum_eq_zero fun xj _ ↦ by
          have : deriv (fun τ ↦ (φ - φ) i τ (spaceQuadNode a b M deg xj))
              (timeQuadNode T N_T deg ti) = 0 := by
            have heq : (fun τ ↦ (φ - φ) i τ (spaceQuadNode a b M deg xj)) = fun _ ↦ 0 := by
              ext; simp
            rw [heq]; simp
          rw [this]; ring
      have hz2 : discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
          ⟪euclidGrad ((φ - φ) i t) x, euclidGrad ((φ - φ) i t) x⟫_ℝ) = 0 := by
        rw [discreteSpacetimeIntegral_def]
        exact Finset.sum_eq_zero fun ti _ ↦ Finset.sum_eq_zero fun xj _ ↦ by
          have heq : (φ - φ) i (timeQuadNode T N_T deg ti) = 0 := by ext; simp
          have hg : euclidGrad ((φ - φ) i (timeQuadNode T N_T deg ti))
              (spaceQuadNode a b M deg xj) = 0 := by
            rw [heq]; ext r; rw [euclidGrad_apply]
            have hf : fderiv ℝ (0 : SpaceField d) (spaceQuadNode a b M deg xj) = 0 :=
              (hasFDerivAt_const (0 : ℝ) (spaceQuadNode a b M deg xj)).fderiv
            rw [hf]; simp
          rw [hg]; simp
      have hz3 : discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦
          cycDiff ((φ - φ) · t x) i * cycDiff ((φ - φ) · t x) i) = 0 := by
        rw [discreteSpacetimeIntegral_def]
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [cycDiff_apply]
      rw [hz1, hz2, hz3]; ring
    have ht : discreteSpatialIntegral a b M deg
        (fun x ↦ (∑ i : Fin N, (φ - φ) i T x) * ∑ i : Fin N, (φ - φ) i T x) = 0 := by
      rw [discreteSpatialIntegral_def]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [hd, ht, add_zero]
  rw [h1, h2]; ring

/-- Primal-dual coupling cross term in the Chambolle-Pock Lyapunov functional. -/
def pdhgCrossTerm (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (u : PrimalTuple d N) (ϱ : SpaceField d) (φ : DualTuple d N)
    (u' : PrimalTuple d N) (ϱ' : SpaceField d) (φ' : DualTuple d N) : ℝ :=
  -discretePDEPairing T a b N_T M deg (u.1 - u'.1) (u.2.1 - u'.2.1) (u.2.2 - u'.2.2) (φ - φ') +
    discreteTerminalPairing T a b M deg (ϱ - ϱ') (φ - φ')

theorem pdhgCrossTerm_def (u : PrimalTuple d N) (ϱ : SpaceField d) (φ : DualTuple d N)
    (u' : PrimalTuple d N) (ϱ' : SpaceField d) (φ' : DualTuple d N) :
    pdhgCrossTerm T a b N_T M deg u ϱ φ u' ϱ' φ' =
      -discretePDEPairing T a b N_T M deg (u.1 - u'.1) (u.2.1 - u'.2.1) (u.2.2 - u'.2.2) (φ - φ') +
        discreteTerminalPairing T a b M deg (ϱ - ϱ') (φ - φ') := by rfl

/-- Chambolle-Pock Lyapunov energy `pdhgMetricDistSq + pdhgCrossTerm` for G-prox PDHG. -/
def pdhgLyapunovEnergy (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (σ_u σ_φ : ℝ) (u : PrimalTuple d N) (ϱ : SpaceField d) (φ : DualTuple d N)
    (u' : PrimalTuple d N) (ϱ' : SpaceField d) (φ' : DualTuple d N) : ℝ :=
  pdhgMetricDistSq T a b N_T M deg σ_u σ_φ u ϱ φ u' ϱ' φ' +
    pdhgCrossTerm T a b N_T M deg u ϱ φ u' ϱ' φ'

theorem pdhgLyapunovEnergy_def (σ_u σ_φ : ℝ) (u : PrimalTuple d N) (ϱ : SpaceField d)
    (φ : DualTuple d N) (u' : PrimalTuple d N) (ϱ' : SpaceField d) (φ' : DualTuple d N) :
    pdhgLyapunovEnergy T a b N_T M deg σ_u σ_φ u ϱ φ u' ϱ' φ' =
      pdhgMetricDistSq T a b N_T M deg σ_u σ_φ u ϱ φ u' ϱ' φ' +
        pdhgCrossTerm T a b N_T M deg u ϱ φ u' ϱ' φ' := by rfl

private lemma abs_mul_le_div_add_div {σ_u σ_φ : ℝ} (hσ_u : 0 < σ_u) (hσ_φ : 0 < σ_φ)
    (hprod : σ_u * σ_φ ≤ 1) (a b : ℝ) :
    |a * b| ≤ (1 / (2 * σ_u)) * a ^ 2 + (1 / (2 * σ_φ)) * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt σ_φ * |a| - Real.sqrt σ_u * |b|) ^ 2 := sq_nonneg _
  have hrt : Real.sqrt σ_φ * Real.sqrt σ_u = Real.sqrt (σ_u * σ_φ) := by
    rw [mul_comm, ← Real.sqrt_mul hσ_u.le]
  have hle1 : σ_u * σ_φ ≤ Real.sqrt (σ_u * σ_φ) := by
    have h1 := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_one] at h1
    calc σ_u * σ_φ = Real.sqrt (σ_u * σ_φ) * Real.sqrt (σ_u * σ_φ) :=
          (Real.mul_self_sqrt (mul_pos hσ_u hσ_φ).le).symm
      _ ≤ 1 * Real.sqrt (σ_u * σ_φ) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (σ_u * σ_φ) := one_mul _
  have hmid : 2 * (σ_u * σ_φ) * |a * b| ≤ σ_φ * a ^ 2 + σ_u * b ^ 2 := by
    have hexp : 0 ≤ σ_φ * a ^ 2 + σ_u * b ^ 2 - 2 * Real.sqrt (σ_u * σ_φ) * |a * b| := by
      have hsq_a : Real.sqrt σ_φ ^ 2 = σ_φ := Real.sq_sqrt hσ_φ.le
      have hsq_b : Real.sqrt σ_u ^ 2 = σ_u := Real.sq_sqrt hσ_u.le
      have habs : |a * b| = |a| * |b| := abs_mul a b
      calc 0 ≤ (Real.sqrt σ_φ * |a| - Real.sqrt σ_u * |b|) ^ 2 := hsq
        _ = Real.sqrt σ_φ ^ 2 * |a| ^ 2 + Real.sqrt σ_u ^ 2 * |b| ^ 2 -
              2 * (Real.sqrt σ_φ * Real.sqrt σ_u) * (|a| * |b|) := by ring
        _ = σ_φ * a ^ 2 + σ_u * b ^ 2 - 2 * Real.sqrt (σ_u * σ_φ) * |a * b| := by
              rw [hsq_a, hsq_b, sq_abs, sq_abs, hrt, habs]
    have hmul : 2 * (σ_u * σ_φ) * |a * b| ≤ 2 * Real.sqrt (σ_u * σ_φ) * |a * b| := by gcongr
    linarith
  rw [one_div_mul_eq_div, one_div_mul_eq_div,
    div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  calc |a * b| * (2 * σ_u * (2 * σ_φ)) = 2 * (2 * (σ_u * σ_φ) * |a * b|) := by ring
    _ ≤ 2 * (σ_φ * a ^ 2 + σ_u * b ^ 2) := by linarith
    _ = a ^ 2 * (2 * σ_φ) + 2 * σ_u * b ^ 2 := by ring

/-- Nonnegativity of `pdhgLyapunovEnergy` under the G-prox step-size condition `σ_u * σ_φ ≤ 1`
(which holds with equality for the Section 4 choice `σ_u = σ_φ = 1`). -/
theorem pdhgLyapunovEnergy_nonneg (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) {σ_u σ_φ : ℝ} (hσ_u : 0 < σ_u) (hσ_φ : 0 < σ_φ)
    (hprod : σ_u * σ_φ ≤ 1) (u : PrimalTuple d N) (ϱ : SpaceField d) (φ : DualTuple d N)
    (u' : PrimalTuple d N) (ϱ' : SpaceField d) (φ' : DualTuple d N) :
    0 ≤ pdhgLyapunovEnergy T a b N_T M deg σ_u σ_φ u ϱ φ u' ϱ' φ' := by
  have hy := abs_mul_le_div_add_div hσ_u hσ_φ hprod
  have h1 : |discretePDEPairing T a b N_T M deg
        (u.1 - u'.1) (u.2.1 - u'.2.1) (u.2.2 - u'.2.2) (φ - φ')| ≤
      (1 / (2 * σ_u)) * discretePrimalSqDist T a b N_T M deg u u' +
        (1 / (2 * σ_φ)) * ∑ i : Fin N,
          (discreteSpacetimeScalarPairing T a b N_T M deg
              (fun t x ↦ deriv (fun τ ↦ (φ - φ') i τ x) t)
              (fun t x ↦ deriv (fun τ ↦ (φ - φ') i τ x) t) +
            discreteSpacetimeVecPairing T a b N_T M deg
              (fun t x ↦ euclidGrad ((φ - φ') i t) x)
              (fun t x ↦ euclidGrad ((φ - φ') i t) x) +
            discreteSpacetimeScalarPairing T a b N_T M deg
              (fun t x ↦ cycDiff ((φ - φ') · t x) i)
              (fun t x ↦ cycDiff ((φ - φ') · t x) i)) := by
    have hrhs_swap :
        (∑ i : Fin N,
          (discreteSpacetimeScalarPairing T a b N_T M deg
              (fun t x ↦ deriv (fun τ ↦ (φ - φ') i τ x) t)
              (fun t x ↦ deriv (fun τ ↦ (φ - φ') i τ x) t) +
            discreteSpacetimeVecPairing T a b N_T M deg
              (fun t x ↦ euclidGrad ((φ - φ') i t) x)
              (fun t x ↦ euclidGrad ((φ - φ') i t) x) +
            discreteSpacetimeScalarPairing T a b N_T M deg
              (fun t x ↦ cycDiff ((φ - φ') · t x) i)
              (fun t x ↦ cycDiff ((φ - φ') · t x) i))) =
        ∑ ti : TimeQuadIdx N_T deg, ∑ xj : SpaceQuadIdx M deg, ∑ i : Fin N,
          (timeQuadWeight T N_T deg ti * spaceQuadWeight a b M deg xj) *
            (deriv (fun τ ↦ (φ - φ') i τ (spaceQuadNode a b M deg xj))
                (timeQuadNode T N_T deg ti) *
              deriv (fun τ ↦ (φ - φ') i τ (spaceQuadNode a b M deg xj))
                (timeQuadNode T N_T deg ti) +
            ⟪euclidGrad ((φ - φ') i (timeQuadNode T N_T deg ti))
                (spaceQuadNode a b M deg xj),
              euclidGrad ((φ - φ') i (timeQuadNode T N_T deg ti))
                (spaceQuadNode a b M deg xj)⟫_ℝ +
            cycDiff ((φ - φ') · (timeQuadNode T N_T deg ti)
                (spaceQuadNode a b M deg xj)) i *
              cycDiff ((φ - φ') · (timeQuadNode T N_T deg ti)
                (spaceQuadNode a b M deg xj)) i) := by
      simp only [discreteSpacetimeScalarPairing_def, discreteSpacetimeVecPairing_def,
        discreteSpacetimeIntegral_def, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ti _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xj _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [discretePDEPairing_eq_discreteSpacetimeIntegral, discretePrimalSqDist_def,
      discreteSpacetimeIntegral_def, discreteSpacetimeIntegral_def, hrhs_swap]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ti _ ↦ ?_)
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun xj _ ↦ ?_)
    set w := timeQuadWeight T N_T deg ti * spaceQuadWeight a b M deg xj
    have hw : 0 < w := mul_pos (timeQuadWeight_pos hT hNT ti) (spaceQuadWeight_pos hab hM xj)
    rw [← Finset.mul_sum, abs_mul, abs_of_pos hw]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw.le).trans ?_
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [← mul_assoc]; simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set t := timeQuadNode T N_T deg ti; set x := spaceQuadNode a b M deg xj
    have ha1 := hy ((u.1 - u'.1) i t x) (deriv (fun τ ↦ (φ - φ') i τ x) t)
    have ha2 : |⟪(u.2.1 - u'.2.1) i t x, euclidGrad ((φ - φ') i t) x⟫_ℝ| ≤
        (1 / (2 * σ_u)) * ‖(u.2.1 - u'.2.1) i t x‖ ^ 2 +
          (1 / (2 * σ_φ)) * ‖euclidGrad ((φ - φ') i t) x‖ ^ 2 := by
      have hcs := abs_real_inner_le_norm ((u.2.1 - u'.2.1) i t x) (euclidGrad ((φ - φ') i t) x)
      have hy2 := hy ‖(u.2.1 - u'.2.1) i t x‖ ‖euclidGrad ((φ - φ') i t) x‖
      rw [abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hy2
      exact hcs.trans hy2
    have ha3 := hy ((u.2.2 - u'.2.2) i t x) (cycDiff ((φ - φ') · t x) i)
    have htri : |(u.1 - u'.1) i t x * deriv (fun τ ↦ (φ - φ') i τ x) t +
          ⟪(u.2.1 - u'.2.1) i t x, euclidGrad ((φ - φ') i t) x⟫_ℝ +
          (u.2.2 - u'.2.2) i t x * cycDiff ((φ - φ') · t x) i| ≤
        |(u.1 - u'.1) i t x * deriv (fun τ ↦ (φ - φ') i τ x) t| +
          |⟪(u.2.1 - u'.2.1) i t x, euclidGrad ((φ - φ') i t) x⟫_ℝ| +
          |(u.2.2 - u'.2.2) i t x * cycDiff ((φ - φ') · t x) i| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hsum_pt : |(u.1 - u'.1) i t x * deriv (fun τ ↦ (φ - φ') i τ x) t +
          ⟪(u.2.1 - u'.2.1) i t x, euclidGrad ((φ - φ') i t) x⟫_ℝ +
          (u.2.2 - u'.2.2) i t x * cycDiff ((φ - φ') · t x) i| ≤
        (1 / (2 * σ_u)) * ((u.1 i t x - u'.1 i t x) ^ 2 +
            ‖u.2.1 i t x - u'.2.1 i t x‖ ^ 2 + (u.2.2 i t x - u'.2.2 i t x) ^ 2) +
          (1 / (2 * σ_φ)) * (deriv (fun τ ↦ (φ - φ') i τ x) t *
              deriv (fun τ ↦ (φ - φ') i τ x) t +
            ⟪euclidGrad ((φ - φ') i t) x, euclidGrad ((φ - φ') i t) x⟫_ℝ +
            cycDiff ((φ - φ') · t x) i * cycDiff ((φ - φ') · t x) i) := by
      simp only [Pi.sub_apply] at ha1 ha2 ha3 htri ⊢
      rw [real_inner_self_eq_norm_sq, ← sq, ← sq]
      simp only [mul_add]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_pt hw.le
    calc w * _ ≤ _ := hmul
      _ = _ := by ring
  have h2 : |discreteTerminalPairing T a b M deg (ϱ - ϱ') (φ - φ')| ≤
      (1 / (2 * σ_u)) * discreteSpatialIntegral a b M deg (fun x ↦ (ϱ x - ϱ' x) ^ 2) +
        (1 / (2 * σ_φ)) *
          discreteTerminalPairing T a b M deg (fun x ↦ ∑ i : Fin N, (φ - φ') i T x) (φ - φ') := by
    rw [discreteTerminalPairing_def, discreteTerminalPairing_def, discreteSpatialIntegral_def,
      discreteSpatialIntegral_def, discreteSpatialIntegral_def]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hw := spaceQuadWeight_pos hab hM j
    rw [abs_mul, abs_of_pos hw]
    have hpt := hy (ϱ (spaceQuadNode a b M deg j) - ϱ' (spaceQuadNode a b M deg j))
      (∑ i : Fin N, (φ - φ') i T (spaceQuadNode a b M deg j))
    have hmul := mul_le_mul_of_nonneg_left hpt hw.le
    calc spaceQuadWeight a b M deg j * _ ≤ _ := hmul
      _ = _ := by rw [sq (∑ i, _)]; ring
  have h1' := le_of_abs_le h1
  have h2' := neg_le_of_abs_le h2
  rw [pdhgLyapunovEnergy_def, pdhgMetricDistSq_def, pdhgCrossTerm_def,
    discreteDualBilinearForm_def, mul_add, mul_add]
  linarith

/-- **One-step Fejér descent of `pdhgLyapunovEnergy`**: along any G-prox PDHG step
`(u_curr, ϱ_curr, φ_curr) ↦ (u_next, ϱ_next, φ_next)` relative to an admissible saddle point
`((u*, ϱ*), φ*)`, the Lyapunov energy satisfies
`E(z_{k+1}, z*) + E(z_{k+1}, z_k) ≤ E(z_k, z*)`. -/
theorem pdhgLyapunovEnergy_step_le (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ0_h : Fin N → SpaceField d) {σ_u σ_φ : ℝ} (hσ_u : 0 < σ_u) (hσ_φ : 0 < σ_φ)
    (hH_conv : ConvexOn ℝ (posDensitySpaceW T a b N_T M deg)
      (fun u ↦ discreteMFCAction T a b N_T M deg V₁ V₂ F u.1 u.2.1 u.2.2))
    {u_curr u_next u_star : PrimalTuple d N} {ϱ_curr ϱ_next ϱ_star : SpaceField d}
    {φ_curr φ_next φ_star : DualTuple d N}
    (hu_curr : (u_curr, ϱ_curr) ∈ admissibleDiscretePrimalSet T a b N_T M deg)
    (hφ_curr : φ_curr ∈ discreteDualFESpace T a b N_T M deg)
    (hu_star : (u_star, ϱ_star) ∈ admissibleDiscretePrimalSet T a b N_T M deg)
    (hφ_star : φ_star ∈ discreteDualFESpace T a b N_T M deg)
    (hsad : IsSaddlePointOn (admissibleDiscretePrimalSet T a b N_T M deg)
      (discreteDualFESpace T a b N_T M deg)
      (fun p φ ↦ discreteMFCLagrangian T a b N_T M deg V₁ V₂ F ρ0_h
        p.1.1 p.1.2.1 p.1.2.2 p.2 φ)
      (u_star, ϱ_star) φ_star)
    (hstep : IsPDHGStep T a b N_T M deg V₁ V₂ F ρ0_h σ_u σ_φ
      u_curr ϱ_curr φ_curr u_next ϱ_next φ_next) :
    pdhgLyapunovEnergy T a b N_T M deg σ_u σ_φ
        u_next ϱ_next φ_next u_star ϱ_star φ_star +
      pdhgLyapunovEnergy T a b N_T M deg σ_u σ_φ
        u_next ϱ_next φ_next u_curr ϱ_curr φ_curr ≤
      pdhgLyapunovEnergy T a b N_T M deg σ_u σ_φ
        u_curr ϱ_curr φ_curr u_star ϱ_star φ_star := by
  have hu_curr' := mem_admissibleDiscretePrimalSet_iff.mp hu_curr
  have hu_star' := mem_admissibleDiscretePrimalSet_iff.mp hu_star
  have hφ_curr' := mem_discreteDualFESpace_iff.mp hφ_curr
  have hφ_star' := mem_discreteDualFESpace_iff.mp hφ_star
  rw [isPDHGStep_def] at hstep
  obtain ⟨hu_next, hφ_next, hdual_max, hterm_min, hphys_min⟩ := hstep
  have hu_next' := mem_admissibleDiscretePrimalSet_iff.mp hu_next
  have hφ_next' := mem_discreteDualFESpace_iff.mp hφ_next
  dsimp only at hu_curr' hu_star' hu_next'
  have hfix := (isPDHGStep_fixed_iff_isSaddlePointOn hT hNT hab hM V₁ V₂ F ρ0_h hσ_u hσ_φ
    hH_conv hu_star hφ_star).mpr hsad
  rw [isPDHGStep_def] at hfix
  obtain ⟨_, _, hstar_dual, _, _⟩ := hfix
  rw [discreteDualFESpace_def] at hdual_max hstar_dual
  have hvar_curr := (isMaxOn_pdhgDualObjective_iff_variational hT hNT hab hM hσ_φ ρ0_h
    u_curr.1 u_curr.2.1 u_curr.2.2 ϱ_curr hφ_curr' hφ_next').mp hdual_max
  have hvar_star := (isMaxOn_pdhgDualObjective_iff_variational hT hNT hab hM hσ_φ ρ0_h
    u_star.1 u_star.2.1 u_star.2.2 ϱ_star hφ_star' hφ_star').mp hstar_dual
  have hψ_mem : ∀ i, (φ_next - φ_star) i ∈ spacetimeFESpaceV T a b N_T M (deg + 1) :=
    fun i ↦ Submodule.sub_mem _ (hφ_next' i) (hφ_star' i)
  have hbil_zero : discreteDualBilinearForm T a b N_T M deg (φ_star - φ_star)
      (φ_next - φ_star) = 0 := by
    have h0 : φ_star - φ_star = (0 : ℝ) • φ_star + (0 : ℝ) • φ_star := by ext; simp
    rw [h0, discreteDualBilinearForm_comm,
      discreteDualBilinearForm_combo_right hT hNT hab hM 0 0 _ hφ_star' hφ_star']
    simp
  have hdual_rel : pdhgCoupling T a b N_T M deg
        (u_curr - u_star) (ϱ_curr - ϱ_star) (φ_next - φ_star) =
      (1 / σ_φ) * discreteDualBilinearForm T a b N_T M deg
        (φ_next - φ_curr) (φ_next - φ_star) := by
    have hc1 := hvar_curr (φ_next - φ_star) hψ_mem
    have hc2 := hvar_star (φ_next - φ_star) hψ_mem
    rw [hbil_zero] at hc2
    rw [pdhgCoupling_sub_left, pdhgCoupling_def, pdhgCoupling_def]
    have hsub : discreteDualBilinearForm T a b N_T M deg (φ_next - φ_curr) (φ_next - φ_star) =
        σ_φ * ((-discretePDEPairing T a b N_T M deg u_curr.1 u_curr.2.1 u_curr.2.2
            (φ_next - φ_star) +
          discreteTerminalPairing T a b M deg ϱ_curr (φ_next - φ_star)) -
        (-discretePDEPairing T a b N_T M deg u_star.1 u_star.2.1 u_star.2.2
            (φ_next - φ_star) +
          discreteTerminalPairing T a b M deg ϱ_star (φ_next - φ_star))) := by linarith
    rw [hsub, ← mul_assoc, one_div_mul_cancel hσ_φ.ne', one_mul]
  let φ_tilde := pdhgExtrapolate φ_curr φ_next
  have hvi_term := (isMinOn_pdhgTerminalObjective_nonneg_iff_vi hab hM hσ_u ϱ_curr φ_tilde
    hu_next'.2).mp hterm_min ϱ_star hu_star'.2
  have hterm_rel : discreteTerminalPairing T a b M deg (ϱ_next - ϱ_star) φ_tilde ≤
      (1 / σ_u) * discreteSpatialIntegral a b M deg
        (fun x ↦ (ϱ_curr x - ϱ_next x) * (ϱ_next x - ϱ_star x)) := by
    have heq : discreteSpatialIntegral a b M deg (fun x ↦
          (ϱ_next x - ϱ_curr x + σ_u * ∑ i : Fin N, φ_tilde i T x) * (ϱ_star x - ϱ_next x)) =
        discreteSpatialIntegral a b M deg
          (fun x ↦ (ϱ_curr x - ϱ_next x) * (ϱ_next x - ϱ_star x)) -
        σ_u * discreteTerminalPairing T a b M deg (ϱ_next - ϱ_star) φ_tilde := by
      rw [discreteTerminalPairing_def, discreteSpatialIntegral_def, discreteSpatialIntegral_def,
        discreteSpatialIntegral_def]
      conv_rhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [Pi.sub_apply]; ring
    rw [heq] at hvi_term
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hvi_term)
      (by positivity : 0 ≤ 1 / σ_u)
    rwa [← mul_assoc, one_div_mul_cancel hσ_u.ne', one_mul] at hmul
  have hphys_rel := primal_prox_step_vi hT hNT hab hM V₁ V₂ F hσ_u hH_conv u_curr φ_tilde
    hu_next'.1 hu_star'.1 hphys_min
  have hsad_prim := hsad (u_next, ϱ_next) hu_next φ_star hφ_star
  dsimp only at hsad_prim
  rw [discreteMFCLagrangian_eq_action_sub_pairing,
    discreteMFCLagrangian_eq_action_sub_pairing] at hsad_prim
  have hprim_comb : pdhgCoupling T a b N_T M deg
        (u_next - u_star) (ϱ_next - ϱ_star) (φ_tilde - φ_star) ≤
      (1 / σ_u) * (discretePrimalInner T a b N_T M deg (u_curr - u_next) (u_next - u_star) +
        discreteSpatialIntegral a b M deg
          (fun x ↦ (ϱ_curr x - ϱ_next x) * (ϱ_next x - ϱ_star x))) := by
    have hφ_tilde_mem : ∀ i, φ_tilde i ∈ spacetimeFESpaceV T a b N_T M (deg + 1) := fun i ↦ by
      have heq : φ_tilde i = (2 : ℝ) • φ_next i - φ_curr i := by
        ext t x; simp [φ_tilde, pdhgExtrapolate_apply, sub_eq_add_neg]
      rw [heq]; exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hφ_next' i)) (hφ_curr' i)
    have hpd_sub : discretePDEPairing T a b N_T M deg
        (u_next.1 - u_star.1) (u_next.2.1 - u_star.2.1) (u_next.2.2 - u_star.2.2) φ_tilde =
        discretePDEPairing T a b N_T M deg u_next.1 u_next.2.1 u_next.2.2 φ_tilde -
          discretePDEPairing T a b N_T M deg u_star.1 u_star.2.1 u_star.2.2 φ_tilde := by
      have h1 : u_next.1 - u_star.1 = (1 : ℝ) • u_next.1 + (-1 : ℝ) • u_star.1 := by
        ext; simp [sub_eq_add_neg]
      have h2 : u_next.2.1 - u_star.2.1 = (1 : ℝ) • u_next.2.1 + (-1 : ℝ) • u_star.2.1 := by
        ext i s y r; simp [sub_eq_add_neg]
      have h3 : u_next.2.2 - u_star.2.2 = (1 : ℝ) • u_next.2.2 + (-1 : ℝ) • u_star.2.2 := by
        ext; simp [sub_eq_add_neg]
      rw [h1, h2, h3, discretePDEPairing_combo_left]; ring
    have hterm_sub : discreteTerminalPairing T a b M deg (ϱ_next - ϱ_star) φ_tilde =
        discreteTerminalPairing T a b M deg ϱ_next φ_tilde -
          discreteTerminalPairing T a b M deg ϱ_star φ_tilde := by
      simp only [discreteTerminalPairing_def, discreteSpatialIntegral_def,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [Pi.sub_apply]; ring
    rw [hpd_sub] at hphys_rel
    rw [hterm_sub] at hterm_rel
    rw [pdhgCoupling_sub_right hT hNT hab hM _ _ hφ_tilde_mem hφ_star',
      pdhgCoupling_sub_left, pdhgCoupling_sub_left,
      pdhgCoupling_def, pdhgCoupling_def, pdhgCoupling_def, pdhgCoupling_def]
    linarith [hterm_rel, hphys_rel, hsad_prim]
  have hcross_id : pdhgCoupling T a b N_T M deg
        (u_next - u_star) (ϱ_next - ϱ_star) (φ_tilde - φ_star) -
      pdhgCoupling T a b N_T M deg
        (u_curr - u_star) (ϱ_curr - ϱ_star) (φ_next - φ_star) =
      pdhgCrossTerm T a b N_T M deg u_next ϱ_next φ_next u_star ϱ_star φ_star +
        pdhgCrossTerm T a b N_T M deg u_next ϱ_next φ_next u_curr ϱ_curr φ_curr -
        pdhgCrossTerm T a b N_T M deg u_curr ϱ_curr φ_curr u_star ϱ_star φ_star := by
    have hφ_ext : φ_tilde - φ_star = (2 : ℝ) • (φ_next - φ_star) - (φ_curr - φ_star) := by
      ext i t x; simp only [φ_tilde, pdhgExtrapolate_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    have hφ_cur_mem : ∀ i, (φ_curr - φ_star) i ∈ spacetimeFESpaceV T a b N_T M (deg + 1) :=
      fun i ↦ Submodule.sub_mem _ (hφ_curr' i) (hφ_star' i)
    have hφ_ext2 : (2 : ℝ) • (φ_next - φ_star) - (φ_curr - φ_star) =
        (2 : ℝ) • (φ_next - φ_star) + (-1 : ℝ) • (φ_curr - φ_star) := by
      ext; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hφ_ext, hφ_ext2, pdhgCoupling_combo_right hT hNT hab hM 2 (-1) _ _ hψ_mem hφ_cur_mem]
    have hu_nc : u_next - u_curr = (u_next - u_star) - (u_curr - u_star) := by
      refine Prod.ext (funext fun i ↦ funext fun s ↦ funext fun y ↦ ?_)
        (Prod.ext (funext fun i ↦ funext fun s ↦ funext fun y ↦ ?_)
          (funext fun i ↦ funext fun s ↦ funext fun y ↦ ?_))
      · simp
      · simp only [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply]; abel
      · simp
    have hϱ_nc : ϱ_next - ϱ_curr = (ϱ_next - ϱ_star) - (ϱ_curr - ϱ_star) := by
      ext x; simp only [Pi.sub_apply]; ring
    have hφ_nc : φ_next - φ_curr = (φ_next - φ_star) - (φ_curr - φ_star) := by
      ext; simp
    have hct (u₁ u₂ : PrimalTuple d N) (ϱ₁ ϱ₂ : SpaceField d) (φ₁ φ₂ : DualTuple d N) :
        pdhgCrossTerm T a b N_T M deg u₁ ϱ₁ φ₁ u₂ ϱ₂ φ₂ =
          pdhgCoupling T a b N_T M deg (u₁ - u₂) (ϱ₁ - ϱ₂) (φ₁ - φ₂) := by
      rw [pdhgCrossTerm_def, pdhgCoupling_def]; rfl
    rw [hct, hct, hct, hu_nc, hϱ_nc, hφ_nc,
      pdhgCoupling_sub_right hT hNT hab hM _ _ hψ_mem hφ_cur_mem]
    simp only [pdhgCoupling_sub_left]
    ring
  have hpol_u := discretePrimalSqDist_polar (T := T) (a := a) (b := b) (N_T := N_T)
    (M := M) (deg := deg) u_next u_curr u_star
  have hpol_ϱ : 2 * discreteSpatialIntegral a b M deg
        (fun x ↦ (ϱ_curr x - ϱ_next x) * (ϱ_next x - ϱ_star x)) =
      discreteSpatialIntegral a b M deg (fun x ↦ (ϱ_curr x - ϱ_star x) ^ 2) -
        discreteSpatialIntegral a b M deg (fun x ↦ (ϱ_next x - ϱ_star x) ^ 2) -
        discreteSpatialIntegral a b M deg (fun x ↦ (ϱ_next x - ϱ_curr x) ^ 2) := by
    simp only [discreteSpatialIntegral_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpol_φ : 2 * discreteDualBilinearForm T a b N_T M deg
        (φ_next - φ_curr) (φ_next - φ_star) =
      discreteDualBilinearForm T a b N_T M deg (φ_next - φ_star) (φ_next - φ_star) +
        discreteDualBilinearForm T a b N_T M deg (φ_next - φ_curr) (φ_next - φ_curr) -
        discreteDualBilinearForm T a b N_T M deg (φ_curr - φ_star) (φ_curr - φ_star) := by
    have hφ_nc_mem : ∀ i, (φ_next - φ_curr) i ∈ spacetimeFESpaceV T a b N_T M (deg + 1) :=
      fun i ↦ Submodule.sub_mem _ (hφ_next' i) (hφ_curr' i)
    have hq_eq : φ_curr - φ_star = (1 : ℝ) • (φ_next - φ_star) + (-1 : ℝ) • (φ_next - φ_curr) := by
      ext; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hcs := discreteDualBilinearForm_combo_self hT hNT hab hM 1 (-1) hψ_mem hφ_nc_mem
    rw [← hq_eq, discreteDualBilinearForm_comm (φ_next - φ_star) (φ_next - φ_curr)] at hcs
    linarith
  have hdiv_u : (1 / σ_u) *
        (discretePrimalInner T a b N_T M deg (u_curr - u_next) (u_next - u_star) +
        discreteSpatialIntegral a b M deg
          (fun x ↦ (ϱ_curr x - ϱ_next x) * (ϱ_next x - ϱ_star x))) =
      (1 / (2 * σ_u)) * ((discretePrimalSqDist T a b N_T M deg u_curr u_star +
          discreteSpatialIntegral a b M deg (fun x ↦ (ϱ_curr x - ϱ_star x) ^ 2)) -
        (discretePrimalSqDist T a b N_T M deg u_next u_star +
          discreteSpatialIntegral a b M deg (fun x ↦ (ϱ_next x - ϱ_star x) ^ 2)) -
        (discretePrimalSqDist T a b N_T M deg u_next u_curr +
          discreteSpatialIntegral a b M deg (fun x ↦ (ϱ_next x - ϱ_curr x) ^ 2))) := by
    have : σ_u ≠ 0 := hσ_u.ne'; field_simp; linarith [hpol_u, hpol_ϱ]
  have hdiv_φ : -(1 / σ_φ) * discreteDualBilinearForm T a b N_T M deg
        (φ_next - φ_curr) (φ_next - φ_star) =
      (1 / (2 * σ_φ)) * (discreteDualBilinearForm T a b N_T M deg
          (φ_curr - φ_star) (φ_curr - φ_star) -
        discreteDualBilinearForm T a b N_T M deg (φ_next - φ_star) (φ_next - φ_star) -
        discreteDualBilinearForm T a b N_T M deg (φ_next - φ_curr) (φ_next - φ_curr)) := by
    have : σ_φ ≠ 0 := hσ_φ.ne'; field_simp; linarith [hpol_φ]
  simp only [pdhgLyapunovEnergy_def, pdhgMetricDistSq_def]
  linarith [hprim_comb, hdual_rel, hcross_id, hdiv_u, hdiv_φ]

/-- Monotonicity of `pdhgLyapunovEnergy` along a G-prox PDHG step under `σ_u * σ_φ ≤ 1`
(covering the Section 3.3 / Section 4 choice `σ_u = σ_φ = 1` for Onsager-Boltzmann systems). -/
theorem pdhgLyapunovEnergy_step_monotone (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ0_h : Fin N → SpaceField d) {σ_u σ_φ : ℝ} (hσ_u : 0 < σ_u) (hσ_φ : 0 < σ_φ)
    (hprod : σ_u * σ_φ ≤ 1)
    (hH_conv : ConvexOn ℝ (posDensitySpaceW T a b N_T M deg)
      (fun u ↦ discreteMFCAction T a b N_T M deg V₁ V₂ F u.1 u.2.1 u.2.2))
    {u_curr u_next u_star : PrimalTuple d N} {ϱ_curr ϱ_next ϱ_star : SpaceField d}
    {φ_curr φ_next φ_star : DualTuple d N}
    (hu_curr : (u_curr, ϱ_curr) ∈ admissibleDiscretePrimalSet T a b N_T M deg)
    (hφ_curr : φ_curr ∈ discreteDualFESpace T a b N_T M deg)
    (hu_star : (u_star, ϱ_star) ∈ admissibleDiscretePrimalSet T a b N_T M deg)
    (hφ_star : φ_star ∈ discreteDualFESpace T a b N_T M deg)
    (hsad : IsSaddlePointOn (admissibleDiscretePrimalSet T a b N_T M deg)
      (discreteDualFESpace T a b N_T M deg)
      (fun p φ ↦ discreteMFCLagrangian T a b N_T M deg V₁ V₂ F ρ0_h
        p.1.1 p.1.2.1 p.1.2.2 p.2 φ)
      (u_star, ϱ_star) φ_star)
    (hstep : IsPDHGStep T a b N_T M deg V₁ V₂ F ρ0_h σ_u σ_φ
      u_curr ϱ_curr φ_curr u_next ϱ_next φ_next) :
    pdhgLyapunovEnergy T a b N_T M deg σ_u σ_φ
        u_next ϱ_next φ_next u_star ϱ_star φ_star ≤
      pdhgLyapunovEnergy T a b N_T M deg σ_u σ_φ
        u_curr ϱ_curr φ_curr u_star ϱ_star φ_star := by
  have h1 := pdhgLyapunovEnergy_step_le hT hNT hab hM V₁ V₂ F ρ0_h hσ_u hσ_φ hH_conv
    hu_curr hφ_curr hu_star hφ_star hsad hstep
  have h2 := pdhgLyapunovEnergy_nonneg (T := T) (a := a) (b := b) (N_T := N_T) (M := M)
    (deg := deg) hT hNT hab hM hσ_u hσ_φ hprod u_next ϱ_next φ_next u_curr ϱ_curr φ_curr
  linarith

/-- Section 4 Onsager-Boltzmann G-prox PDHG Lyapunov descent at unit step sizes
`σ_u = σ_φ = 1` (`0 < α`, `∀ i, 0 ≤ β i`). -/
theorem pdhgLyapunovEnergy_step_le_onsagerBoltzmann (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) {α : ℝ} (hα : 0 < α) {β : Fin N → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (ρ0_h : Fin N → SpaceField d)
    {u_curr u_next u_star : PrimalTuple d N} {ϱ_curr ϱ_next ϱ_star : SpaceField d}
    {φ_curr φ_next φ_star : DualTuple d N}
    (hu_curr : (u_curr, ϱ_curr) ∈ admissibleDiscretePrimalSet T a b N_T M deg)
    (hφ_curr : φ_curr ∈ discreteDualFESpace T a b N_T M deg)
    (hu_star : (u_star, ϱ_star) ∈ admissibleDiscretePrimalSet T a b N_T M deg)
    (hφ_star : φ_star ∈ discreteDualFESpace T a b N_T M deg)
    (hsad : IsSaddlePointOn (admissibleDiscretePrimalSet T a b N_T M deg)
      (discreteDualFESpace T a b N_T M deg)
      (fun p φ ↦ discreteMFCLagrangian T a b N_T M deg (fun _ ↦ onsagerDriftMobility)
        (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
        ρ0_h p.1.1 p.1.2.1 p.1.2.2 p.2 φ)
      (u_star, ϱ_star) φ_star)
    (hstep : IsPDHGStep T a b N_T M deg (fun _ ↦ onsagerDriftMobility)
      (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
      ρ0_h 1 1 u_curr ϱ_curr φ_curr u_next ϱ_next φ_next) :
    pdhgLyapunovEnergy T a b N_T M deg 1 1
        u_next ϱ_next φ_next u_star ϱ_star φ_star ≤
      pdhgLyapunovEnergy T a b N_T M deg 1 1
        u_curr ϱ_curr φ_curr u_star ϱ_star φ_star :=
  pdhgLyapunovEnergy_step_monotone hT hNT hab hM _ _ _ ρ0_h zero_lt_one zero_lt_one (by norm_num)
    ((convexOn_discreteMFCAction_onsagerBoltzmann hT hNT hab hM hα hβ).subset
      (fun _ hu ↦ (mem_posDensitySpaceW_iff.mp hu).2.2.2) convex_posDensitySpaceW)
    hu_curr hφ_curr hu_star hφ_star hsad hstep

/-- **Joint stationary witness on `unitCube3D` (`meshGrid16Cube3D`, `N_T = 8`, `T = 1`, `deg = 3`,
`N = 3`, `α = 1`, `β ≡ 1`, `σ_u = σ_φ = 1`)**: exhibits an explicit admissible equilibrium
`((u*, ϱ*), φ*)` with uniform unit density `ρ* = 1`, zero flux and source `m* = 0, s* = 0`,
terminal density `ϱ* = 1`, and affine dual potential `φ*_i(t, x) = t - 1`, jointly satisfying
`IsPDHGStep`, `IsSaddlePointOn`, and `pdhgLyapunovEnergy_step_le_onsagerBoltzmann`. -/
theorem unitCube3D_pdhg_stationary_witness :
    let χ_box : SpaceField 3 := Set.indicator (boxDomain 0 1) fun _ ↦ 1
    let χ_st : SpacetimeScalar 3 := fun t x ↦
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ χ_box x) t
    let ρ0_h : Fin 3 → SpaceField 3 := fun _ ↦ χ_box
    let u_star : PrimalTuple 3 3 := (fun _ ↦ χ_st, 0, 0)
    let ϱ_star : SpaceField 3 := χ_box
    let φ_star : DualTuple 3 3 := fun _ t _ ↦ t - 1
    (u_star, ϱ_star) ∈ admissibleDiscretePrimalSet 1 0 1 8 meshGrid16Cube3D 3 ∧
    φ_star ∈ discreteDualFESpace 1 0 1 8 meshGrid16Cube3D 3 ∧
    IsPDHGStep 1 0 1 8 meshGrid16Cube3D 3 (fun _ ↦ onsagerDriftMobility)
        (fun _ ↦ onsagerReactionMobility 1) (fun _ ↦ boltzmannPotentialDensity 1)
        ρ0_h 1 1 u_star ϱ_star φ_star u_star ϱ_star φ_star ∧
    IsSaddlePointOn (admissibleDiscretePrimalSet 1 0 1 8 meshGrid16Cube3D 3)
        (discreteDualFESpace 1 0 1 8 meshGrid16Cube3D 3)
        (fun p φ ↦ discreteMFCLagrangian 1 0 1 8 meshGrid16Cube3D 3
          (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility 1)
          (fun _ ↦ boltzmannPotentialDensity 1) ρ0_h p.1.1 p.1.2.1 p.1.2.2 p.2 φ)
        (u_star, ϱ_star) φ_star ∧
    ∀ {u_curr u_next : PrimalTuple 3 3} {ϱ_curr ϱ_next : SpaceField 3}
        {φ_curr φ_next : DualTuple 3 3},
      (u_curr, ϱ_curr) ∈ admissibleDiscretePrimalSet 1 0 1 8 meshGrid16Cube3D 3 →
      φ_curr ∈ discreteDualFESpace 1 0 1 8 meshGrid16Cube3D 3 →
      IsPDHGStep 1 0 1 8 meshGrid16Cube3D 3 (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility 1) (fun _ ↦ boltzmannPotentialDensity 1)
          ρ0_h 1 1 u_curr ϱ_curr φ_curr u_next ϱ_next φ_next →
      pdhgLyapunovEnergy 1 0 1 8 meshGrid16Cube3D 3 1 1
          u_next ϱ_next φ_next u_star ϱ_star φ_star ≤
        pdhgLyapunovEnergy 1 0 1 8 meshGrid16Cube3D 3 1 1
          u_curr ϱ_curr φ_curr u_star ϱ_star φ_star := by
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hNT : 1 ≤ 8 := by decide
  have hab : ∀ r : Fin 3, (0 : Fin 3 → ℝ) r < (1 : Fin 3 → ℝ) r := fun _ ↦ zero_lt_one
  have hM : ∀ r : Fin 3, 1 ≤ meshGrid16Cube3D r := fun r ↦ by simp [meshGrid16Cube3D_apply]
  let χ_box : SpaceField 3 := Set.indicator (boxDomain 0 1) fun _ ↦ 1
  let χ_st : SpacetimeScalar 3 := fun t x ↦
    Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ χ_box x) t
  let ρ0_h : Fin 3 → SpaceField 3 := fun _ ↦ χ_box
  let u_star : PrimalTuple 3 3 := (fun _ ↦ χ_st, 0, 0)
  let ϱ_star : SpaceField 3 := χ_box
  let φ_star : DualTuple 3 3 := fun _ t _ ↦ t - 1
  have hχ_box_memM : χ_box ∈ spatialFESpaceM 0 1 meshGrid16Cube3D 3 := mem_spatialFESpaceM_iff.mpr
    ⟨fun _ hx ↦ Set.indicator_of_notMem hx _, fun n ↦ ⟨FiniteElement.monomialFun 0,
      FiniteElement.monomialFun_mem_coordPolySubmodule fun _ ↦ Nat.zero_le 3, fun x hx ↦ by
        have hxb : x ∈ boxDomain 0 1 := iUnion_partSpaceCell_eq_boxDomain (fun _ ↦ zero_le_one) hM ▸
          Set.mem_iUnion.mpr ⟨n, hx⟩
        dsimp only [χ_box]; rw [Set.indicator_of_mem hxb, FiniteElement.monomialFun_def]; simp⟩⟩
  have hχ_box_nonneg : χ_box ∈ nonnegSpatialFESpaceM 0 1 meshGrid16Cube3D 3 :=
    mem_nonnegSpatialFESpaceM_iff.mpr ⟨hχ_box_memM, fun j ↦ by
      dsimp only [χ_box]; rw [Set.indicator_of_mem (spaceQuadNode_mem_boxDomain hab hM j)]
      exact zero_le_one⟩
  have hχ_st_memW : χ_st ∈ spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3 :=
    mem_spacetimeFESpaceW_iff.mpr ⟨fun t x hnot ↦ by
      dsimp only [χ_st]
      rcases hnot with ht | hx
      · exact Set.indicator_of_notMem ht _
      · have h0 : χ_box x = 0 := Set.indicator_of_notMem hx _
        rw [h0]; simp,
      fun m n ↦ ⟨fun t x ↦ t ^ 0 * FiniteElement.monomialFun 0 x,
        monomial_mem_spacetimeCoordPolySubmodule (Nat.zero_le 3) fun _ ↦ Nat.zero_le 3,
        fun t ht x hx ↦ by
          have ht_in : t ∈ Set.Icc (0 : ℝ) 1 :=
            iUnion_partCoordCell_eq_Icc zero_le_one hNT ▸ Set.mem_iUnion.mpr ⟨m, ht⟩
          have hx_in : x ∈ boxDomain 0 1 :=
            iUnion_partSpaceCell_eq_boxDomain (fun _ ↦ zero_le_one) hM ▸ Set.mem_iUnion.mpr ⟨n, hx⟩
          dsimp only [χ_st, χ_box]
          rw [Set.indicator_of_mem ht_in, Set.indicator_of_mem hx_in,
            FiniteElement.monomialFun_def]; simp⟩⟩
  have hχ_st_node (ti : TimeQuadIdx 8 3) (xj : SpaceQuadIdx meshGrid16Cube3D 3) :
      χ_st (timeQuadNode 1 8 3 ti) (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj) = 1 := by
    dsimp only [χ_st, χ_box]
    rw [Set.indicator_of_mem (timeQuadNode_mem_Icc hT hNT ti),
      Set.indicator_of_mem (spaceQuadNode_mem_boxDomain hab hM xj)]
  have hu_star_W : u_star ∈ posDensitySpaceW 1 0 1 8 meshGrid16Cube3D 3 :=
    mem_posDensitySpaceW_iff.mpr ⟨fun _ ↦ hχ_st_memW, fun _ _ ↦ Submodule.zero_mem _,
      fun _ ↦ Submodule.zero_mem _, fun _ ti xj ↦ by
        dsimp only [u_star]; rw [hχ_st_node ti xj]; exact zero_lt_one⟩
  have hu_adm : (u_star, ϱ_star) ∈ admissibleDiscretePrimalSet 1 0 1 8 meshGrid16Cube3D 3 :=
    mem_admissibleDiscretePrimalSet_iff.mpr ⟨hu_star_W, hχ_box_nonneg⟩
  have hφ_mem : φ_star ∈ discreteDualFESpace 1 0 1 8 meshGrid16Cube3D 3 :=
    mem_discreteDualFESpace_iff.mpr fun i ↦ by
      refine mem_spacetimeFESpaceV_of_mem_spacetimeCoordPolySubmodule 1 0 1 8 meshGrid16Cube3D ?_
      have heq : φ_star i = (fun t x ↦ t ^ 1 * FiniteElement.monomialFun 0 x) -
          (fun t x ↦ t ^ 0 * FiniteElement.monomialFun 0 x) := by
        ext t x; simp [φ_star, FiniteElement.monomialFun_def]
      rw [heq]
      exact Submodule.sub_mem _
        (monomial_mem_spacetimeCoordPolySubmodule (by decide) fun _ ↦ Nat.zero_le 4)
        (monomial_mem_spacetimeCoordPolySubmodule (Nat.zero_le 4) fun _ ↦ Nat.zero_le 4)
  have hφ_mem' := mem_discreteDualFESpace_iff.mp hφ_mem
  have hftc_v {v : SpacetimeScalar 3} (hv : v ∈ spacetimeFESpaceV 1 0 1 8 meshGrid16Cube3D 4) :
      spacetimeBoxIntegral 1 0 1 (fun t x ↦ χ_st t x * deriv (fun τ ↦ v τ x) t) =
        sliceBoxPairing 0 1 χ_box (v 1) - sliceBoxPairing 0 1 χ_box (v 0) := by
    choose p hp heq using fun idx : Fin 8 × ((r : Fin 3) → Fin (meshGrid16Cube3D r)) ↦
      (mem_spacetimeFESpaceV_iff.mp hv).2 idx.1 idx.2
    let q : Fin 8 × ((r : Fin 3) → Fin (meshGrid16Cube3D r)) → SpacetimeScalar 3 :=
      fun idx t x ↦ deriv (fun τ ↦ p idx τ x) t
    have hq4 (idx : Fin 8 × ((r : Fin 3) → Fin (meshGrid16Cube3D r))) :
        q idx ∈ spacetimeCoordPolySubmodule 4 (fun _ ↦ 4) :=
      spacetimeCoordPolySubmodule_mono (by decide) (fun _ ↦ le_rfl)
        (deriv_time_mem_spacetimeCoordPolySubmodule (hp idx))
    let G : SpacetimeScalar 3 := fun t x ↦ ∑ m : Fin 8, (partCoordCell 0 1 8 m).indicator
      (fun s ↦ ∑ n : (r : Fin 3) → Fin (meshGrid16Cube3D r),
        (partSpaceCell 0 1 meshGrid16Cube3D n).indicator (q (m, n) s) x) t
    have hG_cell (idx : Fin 8 × ((r : Fin 3) → Fin (meshGrid16Cube3D r))) {t : ℝ}
        (ht : t ∈ partCoordCell 0 1 8 idx.1) {x : EuclideanSpace ℝ (Fin 3)}
        (hx : x ∈ partSpaceCell 0 1 meshGrid16Cube3D idx.2) : G t x = q idx t x := by
      dsimp only [G]
      rw [Finset.sum_eq_single idx.1 (fun m' _ hne ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (pairwise_disjoint_partCoordCell zero_le_one hne.symm) ht) _)
          (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem ht,
        Finset.sum_eq_single idx.2 (fun n' _ hne ↦ Set.indicator_of_notMem (Set.disjoint_left.mp
          (pairwise_disjoint_partSpaceCell (a := (0 : Fin 3 → ℝ)) (b := (1 : Fin 3 → ℝ))
            (fun r ↦ (hab r).le) hne.symm) hx) _)
          (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem hx]
    have hG_int_box : IntegrableOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ boxDomain 0 1) :=
      integrableOn_spacetimeBox_of_cellwise_poly zero_le_one hNT (fun _ ↦ zero_le_one) hM hq4
        fun idx _ ht _ hx ↦ hG_cell idx ht hx
    have hG_int_prod : Integrable (Function.uncurry G)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (boxDomain 0 1))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hderiv_eq (m : Fin 8) (n : (r : Fin 3) → Fin (meshGrid16Cube3D r)) {t : ℝ}
        (ht : t ∈ openTimeCell 1 8 m) {x : EuclideanSpace ℝ (Fin 3)}
        (hx : x ∈ openSpaceCell 0 1 meshGrid16Cube3D n) :
        deriv (fun τ ↦ v τ x) t = G t x := by
      have hopen : IsOpen (openTimeCell 1 8 m) := openTimeCell_def 1 8 m ▸ isOpen_Ioo
      have hxp := openSpaceCell_subset_partSpaceCell 0 1 meshGrid16Cube3D n hx
      have htp : t ∈ partCoordCell 0 1 8 m := by
        rw [openTimeCell_def, timeGridPoint_def, timeGridPoint_def, timeStep_def] at ht
        exact open_subset_partCoordCell 0 1 8 m (by simpa using ht)
      have hder : deriv (fun τ ↦ v τ x) t = q (m, n) t x :=
        Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨openTimeCell 1 8 m,
          hopen.mem_nhds ht, fun s hs ↦ by
            rw [openTimeCell_def, timeGridPoint_def, timeGridPoint_def, timeStep_def] at hs
            have hsp : s ∈ partCoordCell 0 1 8 m :=
              open_subset_partCoordCell 0 1 8 m (by simpa using hs)
            have hsc : s ∈ timeCell 1 8 m := by
              have hcl := partCoordCell_subset_closed 0 1 8 m hsp
              rw [timeCell_def, timeGridPoint_def, timeGridPoint_def, timeStep_def]; simpa using hcl
            exact heq (m, n) s hsc x (partSpaceCell_subset_spaceCell 0 1 meshGrid16Cube3D n hxp)⟩)
      exact hder.trans (hG_cell (m, n) htp hxp).symm
    have hst_lhs : spacetimeBoxIntegral 1 0 1 (fun t x ↦ χ_st t x * deriv (fun τ ↦ v τ x) t) =
        ∫ t in Set.Icc (0 : ℝ) 1, ∫ x in boxDomain 0 1, G t x := by
      rw [spacetimeBoxIntegral_def]
      have hdrop : (∫ t in Set.Icc (0 : ℝ) 1,
            ∫ x in boxDomain 0 1, χ_st t x * deriv (fun τ ↦ v τ x) t) =
          ∫ t in Set.Icc (0 : ℝ) 1, ∫ x in boxDomain 0 1, deriv (fun τ ↦ v τ x) t := by
        refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦
          setIntegral_congr_fun (measurableSet_boxDomain 0 1) fun x hx ↦ ?_
        dsimp only [χ_st, χ_box]; rw [Set.indicator_of_mem ht, Set.indicator_of_mem hx, one_mul]
      rw [hdrop]
      refine integral_congr_ae ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
      filter_upwards [ae_mem_openTimeCell zero_le_one hNT] with t ht ht_Icc
      obtain ⟨m, hm⟩ := ht ht_Icc
      refine integral_congr_ae ((ae_restrict_iff' (measurableSet_boxDomain 0 1)).mpr ?_)
      filter_upwards [ae_mem_openSpaceCell (fun _ ↦ zero_le_one) hM] with x hx hx_box
      obtain ⟨n, hn⟩ := hx hx_box
      exact hderiv_eq m n hm hn
    have hswap : (∫ t in Set.Icc (0 : ℝ) 1, ∫ x in boxDomain 0 1, G t x) =
        ∫ x in boxDomain 0 1, ∫ t in Set.Icc (0 : ℝ) 1, G t x :=
      integral_integral_swap hG_int_prod
    have htime_ftc (n : (r : Fin 3) → Fin (meshGrid16Cube3D r)) {x : EuclideanSpace ℝ (Fin 3)}
        (hx : x ∈ openSpaceCell 0 1 meshGrid16Cube3D n) :
        (∫ t in Set.Icc (0 : ℝ) 1, G t x) = v 1 x - v 0 x := by
      have hxp := openSpaceCell_subset_partSpaceCell 0 1 meshGrid16Cube3D n hx
      have hG_x_eq : (fun t ↦ G t x) =
          fun t ↦ ∑ m : Fin 8, (partCoordCell 0 1 8 m).indicator (fun s ↦ q (m, n) s x) t := by
        ext t; dsimp only [G]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases htm : t ∈ partCoordCell 0 1 8 m
        · rw [Set.indicator_of_mem htm, Set.indicator_of_mem htm, Finset.sum_eq_single n
            (fun n' _ hne ↦ Set.indicator_of_notMem
              (Set.disjoint_left.mp (pairwise_disjoint_partSpaceCell (a := (0 : Fin 3 → ℝ))
                (b := (1 : Fin 3 → ℝ)) (fun r ↦ (hab r).le) hne.symm) hxp) (q (m, n') t))
            (fun h ↦ absurd (Finset.mem_univ _) h), Set.indicator_of_mem hxp]
        · rw [Set.indicator_of_notMem htm, Set.indicator_of_notMem htm]
      have hcont_q (m : Fin 8) : Continuous (fun s ↦ q (m, n) s x) := by
        have hcd := contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule (hq4 (m, n))
        exact (hcd.continuous).comp (continuous_id.prodMk continuous_const)
      have hG_int_t : IntegrableOn (fun t ↦ G t x) (Set.Icc (0 : ℝ) 1) := by
        rw [hG_x_eq]
        have hsum_int : ∀ s : Finset (Fin 8), IntegrableOn
            (fun t ↦ ∑ m ∈ s, (partCoordCell 0 1 8 m).indicator (fun τ ↦ q (m, n) τ x) t)
            (Set.Icc (0 : ℝ) 1) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert m s hm ih =>
            have h1 : IntegrableOn
                ((partCoordCell 0 1 8 m).indicator (fun τ ↦ q (m, n) τ x))
                (Set.Icc (0 : ℝ) 1) :=
              ((hcont_q m).continuousOn.integrableOn_compact isCompact_Icc).indicator
                (measurableSet_partCoordCell 0 1 8 m)
            have heq_ins : (fun t ↦ ∑ m' ∈ insert m s,
                  (partCoordCell 0 1 8 m').indicator (fun τ ↦ q (m', n) τ x) t) =
                (partCoordCell 0 1 8 m).indicator (fun τ ↦ q (m, n) τ x) +
                  fun t ↦ ∑ m' ∈ s,
                    (partCoordCell 0 1 8 m').indicator (fun τ ↦ q (m', n) τ x) t :=
              funext fun t ↦ Finset.sum_insert hm
            rw [heq_ins]
            exact h1.add ih
        exact hsum_int Finset.univ
      rw [setIntegral_Icc_eq_sum_timeCell zero_le_one hNT hG_int_t]
      have hcell_int (m : Fin 8) :
          (∫ t in timeCell 1 8 m, G t x) =
            v (timeGridPoint 1 8 (m.val + 1)) x - v (timeGridPoint 1 8 m.val) x := by
        have hr_eq : volume.restrict (partCoordCell 0 1 8 m) =
            volume.restrict (timeCell 1 8 m) := by
          have heq_cell : timeCell 1 8 m =
              Set.Icc ((0 : ℝ) + (m.val : ℝ) * (((1 : ℝ) - 0) / ((8 : ℕ) : ℝ)))
                ((0 : ℝ) + ((m.val + 1 : ℕ) : ℝ) * (((1 : ℝ) - 0) / ((8 : ℕ) : ℝ))) := by
            rw [timeCell_def, timeGridPoint_def, timeGridPoint_def, timeStep_apply]
            congr 1 <;> push_cast <;> ring
          rw [heq_cell, restrict_partCoordCell_eq_Icc]
        have hcongr : (∫ t in timeCell 1 8 m, G t x) = ∫ t in timeCell 1 8 m, q (m, n) t x := by
          rw [← hr_eq]
          exact setIntegral_congr_fun (measurableSet_partCoordCell 0 1 8 m) fun t ht ↦
            hG_cell (m, n) ht hxp
        rw [hcongr, timeCell_def]
        have hle_t : timeGridPoint 1 8 m.val ≤ timeGridPoint 1 8 (m.val + 1) := by
          simp only [timeGridPoint_def, timeStep_apply, Nat.cast_add, Nat.cast_one]
          nlinarith
        rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hle_t]
        have hder : ∀ t ∈ Set.uIcc (timeGridPoint 1 8 m.val) (timeGridPoint 1 8 (m.val + 1)),
            HasDerivAt (fun τ ↦ p (m, n) τ x) (q (m, n) t x) t := fun t _ ↦ by
          have hcd := contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule (hp (m, n))
          have hdiff : DifferentiableAt ℝ (fun τ ↦ p (m, n) τ x) t :=
            ((hcd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) t
          exact hdiff.hasDerivAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          ((hcont_q m).intervalIntegrable _ _)]
        have hx_c : x ∈ spaceCell 0 1 meshGrid16Cube3D n :=
          partSpaceCell_subset_spaceCell 0 1 meshGrid16Cube3D n hxp
        rw [← heq (m, n) _ (mem_timeCell_iff.mpr ⟨hle_t, le_rfl⟩) x hx_c,
          ← heq (m, n) _ (mem_timeCell_iff.mpr ⟨le_rfl, hle_t⟩) x hx_c]
      simp_rw [hcell_int]
      have htel : (∑ m : Fin 8,
            (v (timeGridPoint 1 8 (m.val + 1)) x - v (timeGridPoint 1 8 m.val) x)) =
          ∑ m ∈ Finset.range 8, (v (timeGridPoint 1 8 (m + 1)) x - v (timeGridPoint 1 8 m) x) :=
        Fin.sum_univ_eq_sum_range
          (fun m ↦ v (timeGridPoint 1 8 (m + 1)) x - v (timeGridPoint 1 8 m) x) 8
      rw [htel, Finset.sum_range_sub (fun k ↦ v (timeGridPoint 1 8 k) x) 8,
        timeGridPoint_last hNT, timeGridPoint_zero]
    have hx_sub : (∫ x in boxDomain 0 1, ∫ t in Set.Icc (0 : ℝ) 1, G t x) =
        ∫ x in boxDomain 0 1, (v 1 x - v 0 x) := by
      refine integral_congr_ae ((ae_restrict_iff' (measurableSet_boxDomain 0 1)).mpr ?_)
      filter_upwards [ae_mem_openSpaceCell (fun _ ↦ zero_le_one) hM] with x hx hx_box
      obtain ⟨n, hn⟩ := hx hx_box
      exact htime_ftc n hn
    have hv_slice (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
        IntegrableOn (v t₀) (boxDomain 0 1) :=
      ((mem_spacetimeFESpaceV_iff.mp hv).1.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx ↦ ⟨ht₀, hx⟩)).integrableOn_compact (isCompact_boxDomain 0 1)
    have hrhs1 : sliceBoxPairing 0 1 χ_box (v 1) = ∫ x in boxDomain 0 1, v 1 x := by
      rw [sliceBoxPairing_def]
      refine setIntegral_congr_fun (measurableSet_boxDomain 0 1) fun x hx ↦ ?_
      dsimp only [χ_box]; rw [Set.indicator_of_mem hx, one_mul]
    have hrhs0 : sliceBoxPairing 0 1 χ_box (v 0) = ∫ x in boxDomain 0 1, v 0 x := by
      rw [sliceBoxPairing_def]
      refine setIntegral_congr_fun (measurableSet_boxDomain 0 1) fun x hx ↦ ?_
      dsimp only [χ_box]; rw [Set.indicator_of_mem hx, one_mul]
    rw [hst_lhs, hswap, hx_sub, hrhs1, hrhs0]
    exact integral_sub (hv_slice 1 (right_mem_Icc.mpr zero_le_one))
      (hv_slice 0 (left_mem_Icc.mpr zero_le_one))
  have hstep : IsPDHGStep 1 0 1 8 meshGrid16Cube3D 3 (fun _ ↦ onsagerDriftMobility)
      (fun _ ↦ onsagerReactionMobility 1) (fun _ ↦ boltzmannPotentialDensity 1)
      ρ0_h 1 1 u_star ϱ_star φ_star u_star ϱ_star φ_star := by
    have hext_fix : pdhgExtrapolate φ_star φ_star = φ_star := by
      ext i t x; simp only [pdhgExtrapolate_apply]; ring
    have hdual_max : IsMaxOn (pdhgDualObjective 1 0 1 8 meshGrid16Cube3D 3 1 ρ0_h
          u_star.1 u_star.2.1 u_star.2.2 ϱ_star φ_star)
        (discreteDualFESpace 1 0 1 8 meshGrid16Cube3D 3) φ_star := by
      rw [discreteDualFESpace_def, isMaxOn_pdhgDualObjective_iff_variational hT hNT hab hM
        zero_lt_one ρ0_h u_star.1 u_star.2.1 u_star.2.2 ϱ_star hφ_mem' hφ_mem']
      intro ψ hψ
      have hbil0 : discreteDualBilinearForm 1 0 1 8 meshGrid16Cube3D 3 (φ_star - φ_star) ψ = 0 := by
        have h0 : φ_star - φ_star = (0 : ℝ) • φ_star + (0 : ℝ) • φ_star := by ext; simp
        rw [h0, discreteDualBilinearForm_comm,
          discreteDualBilinearForm_combo_right hT hNT hab hM 0 0 ψ hφ_mem' hφ_mem']
        simp
      have hpd : discretePDEPairing 1 0 1 8 meshGrid16Cube3D 3
            u_star.1 u_star.2.1 u_star.2.2 ψ =
          ∑ i : Fin 3, spacetimeBoxIntegral 1 0 1
            (fun t x ↦ χ_st t x * deriv (fun τ ↦ ψ i τ x) t) := by
        rw [discretePDEPairing_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hm0 : discreteSpacetimeVecPairing 1 0 1 8 meshGrid16Cube3D 3 (u_star.2.1 i)
            (fun t x ↦ euclidGrad (ψ i t) x) = 0 := by
          rw [discreteSpacetimeVecPairing_def, discreteSpacetimeIntegral_def]
          exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [u_star]
        have hs0 : discreteSpacetimeScalarPairing 1 0 1 8 meshGrid16Cube3D 3 (u_star.2.2 i)
            (fun t x ↦ cycDiff (ψ · t x) i) = 0 := by
          rw [discreteSpacetimeScalarPairing_def, discreteSpacetimeIntegral_def]
          exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [u_star]
        rw [hm0, hs0, add_zero, add_zero]
        exact discreteSpacetimeScalarPairing_deriv_time_eq_spacetimeBoxIntegral hT hNT hab hM
          hχ_st_memW (hψ i)
      have hterm : discreteTerminalPairing 1 0 1 meshGrid16Cube3D 3 ϱ_star ψ =
          ∑ i : Fin 3, sliceBoxPairing 0 1 χ_box (ψ i 1) :=
        discreteTerminalPairing_eq_sum_sliceBoxPairing zero_le_one hNT (fun _ ↦ zero_le_one) hM
          hχ_box_memM hψ
      have hinit : discreteInitialPairing 0 1 meshGrid16Cube3D 3 ρ0_h ψ =
          ∑ i : Fin 3, sliceBoxPairing 0 1 χ_box (ψ i 0) :=
        discreteInitialPairing_eq_sum_sliceBoxPairing zero_le_one hNT (fun _ ↦ zero_le_one) hM
          (fun _ ↦ hχ_box_memM) hψ
      rw [hbil0, hpd, hterm, hinit]
      simp_rw [hftc_v (hψ _)]
      simp [Finset.sum_sub_distrib]
    have hterm_min : IsMinOn (pdhgTerminalObjective 1 0 1 meshGrid16Cube3D 3 1 ϱ_star
          (pdhgExtrapolate φ_star φ_star)) (nonnegSpatialFESpaceM 0 1 meshGrid16Cube3D 3)
        ϱ_star := by
      rw [hext_fix, isMinOn_pdhgTerminalObjective_nonneg_iff hab hM zero_lt_one ϱ_star φ_star
        hχ_box_nonneg]
      intro j
      have hχ1 : χ_box (spaceQuadNode 0 1 meshGrid16Cube3D 3 j) = 1 := by
        dsimp only [χ_box]
        exact Set.indicator_of_mem (spaceQuadNode_mem_boxDomain hab hM j) _
      have hφT : ∀ i : Fin 3, φ_star i 1 (spaceQuadNode 0 1 meshGrid16Cube3D 3 j) = 0 := fun i ↦ by
        simp [φ_star]
      dsimp only [ϱ_star]; simp [hχ1, hφT]
    have hphys_min : IsMinOn (pdhgPrimalObjective 1 0 1 8 meshGrid16Cube3D 3
          (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility 1)
          (fun _ ↦ boltzmannPotentialDensity 1) 1 u_star (pdhgExtrapolate φ_star φ_star))
        (posDensitySpaceW 1 0 1 8 meshGrid16Cube3D 3) u_star := by
      have hset : posDensitySpaceW 1 0 1 8 meshGrid16Cube3D 3 =
          {u : PrimalTuple 3 3 |
            (∀ i, u.1 i ∈ spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3) ∧
            (∀ i r,
              (fun t x ↦ u.2.1 i t x r) ∈ spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3) ∧
            (∀ i, u.2.2 i ∈ spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3) ∧
            ∀ ti xj i,
              0 < u.1 i (timeQuadNode 1 8 3 ti) (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj)} := by
        ext u; simp only [mem_posDensitySpaceW_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, fun ti xj i ↦ d i ti xj⟩,
          fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, fun i ti xj ↦ d ti xj i⟩⟩
      rw [hext_fix, hset]
      rw [isMinOn_pdhgPrimalObjective_iff_pointwise hT hNT hab hM _ _ _ zero_lt_one u_star u_star
        φ_star (fun ρ ↦ ∀ i, 0 < ρ i)
        ⟨(mem_posDensitySpaceW_iff.mp hu_star_W).1,
          (mem_posDensitySpaceW_iff.mp hu_star_W).2.1,
          (mem_posDensitySpaceW_iff.mp hu_star_W).2.2.1,
          fun ti xj i ↦ (mem_posDensitySpaceW_iff.mp hu_star_W).2.2.2 i ti xj⟩]
      intro ti xj
      have hρ_node : (fun i : Fin 3 ↦ u_star.1 i (timeQuadNode 1 8 3 ti)
          (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj)) = fun _ ↦ (1 : ℝ) := by
        ext i; exact hχ_st_node ti xj
      have hm_node : (fun i : Fin 3 ↦ u_star.2.1 i (timeQuadNode 1 8 3 ti)
          (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj)) = 0 := by ext i r; simp [u_star]
      have hs_node : (fun i : Fin 3 ↦ u_star.2.2 i (timeQuadNode 1 8 3 ti)
          (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj)) = 0 := by ext i; simp [u_star]
      have hρBar : (fun i : Fin 3 ↦ pdhgProxCenterRho 1 u_star.1 φ_star i
          (timeQuadNode 1 8 3 ti) (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj)) = fun _ ↦ 2 := by
        ext i; rw [pdhgProxCenterRho_apply]
        have hdt : deriv (fun τ ↦ φ_star i τ (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj))
            (timeQuadNode 1 8 3 ti) = 1 := by
          have heq : (fun τ ↦ φ_star i τ (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj)) =
              fun τ ↦ τ - 1 := rfl
          rw [heq]; simp
        dsimp only [u_star]; rw [hχ_st_node ti xj, hdt]; norm_num
      have hmBar : (fun i : Fin 3 ↦ pdhgProxCenterFlux 1 u_star.2.1 φ_star i
          (timeQuadNode 1 8 3 ti) (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj)) = 0 := by
        ext i r; rw [pdhgProxCenterFlux_apply]
        have hg : euclidGrad (φ_star i (timeQuadNode 1 8 3 ti))
            (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj) = 0 := by
          dsimp only [φ_star]; exact euclidGrad_const _ _
        simp [u_star, hg]
      have hsBar : (fun i : Fin 3 ↦ pdhgProxCenterSource 1 u_star.2.2 φ_star i
          (timeQuadNode 1 8 3 ti) (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj)) = 0 := by
        ext i; rw [pdhgProxCenterSource_apply]
        have hc : cycDiff (φ_star · (timeQuadNode 1 8 3 ti)
            (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj)) i = 0 := by
          dsimp only [φ_star]; rw [cycDiff_apply, sub_self]
        rw [hc]; simp [u_star]
      rw [hρ_node, hm_node, hs_node, hρBar, hmBar, hsBar]
      rw [isMinOn_pointwise_iff_reduced _ _ _ zero_lt_one (fun _ ↦ 2) 0 0 (fun ρ ↦ ∀ i, 0 < ρ i)
        (fun ρ hρ i ↦ by simpa using hρ i)
        (fun ρ hρ i ↦ onsagerReactionMobility_pos zero_lt_one (hρ i) (hρ _))
        (fun _ ↦ zero_lt_one) 0 0]
      refine ⟨by ext i r; simp [pdhgOptimalFlux_apply], by ext i; simp [pdhgOptimalSource_apply],
        ?_⟩
      rw [isMinOn_iff]
      intro r hr
      simp only [pdhgReducedDensityObj_def, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
        zero_div, zero_add, boltzmannPotentialDensity_apply, mul_one, Real.log_one,
        mul_zero, sub_zero, add_zero]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hri : 0 < r i := hr i
      have hlog : 0 ≤ r i * Real.log (r i) - r i + 1 := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hri)
        rw [Real.log_inv] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hri.le
        rw [mul_sub, mul_inv_cancel₀ hri.ne', mul_one, mul_neg] at h2
        linarith
      have hdiff : (1 / (2 : ℝ)) * (1 - 2) ^ 2 ≤
          (1 / (2 : ℝ)) * (r i - 2) ^ 2 - -(1 * (r i * Real.log (r i))) := by
        have hsq : (0 : ℝ) ≤ (1 / 2 : ℝ) * (r i - 1) ^ 2 := by positivity
        linarith
      linarith
    rw [isPDHGStep_def]
    exact ⟨hu_adm, hφ_mem, hdual_max, hterm_min, hphys_min⟩
  have hsad : IsSaddlePointOn (admissibleDiscretePrimalSet 1 0 1 8 meshGrid16Cube3D 3)
      (discreteDualFESpace 1 0 1 8 meshGrid16Cube3D 3)
      (fun p φ ↦ discreteMFCLagrangian 1 0 1 8 meshGrid16Cube3D 3
        (fun _ ↦ onsagerDriftMobility) (fun _ ↦ onsagerReactionMobility 1)
        (fun _ ↦ boltzmannPotentialDensity 1) ρ0_h p.1.1 p.1.2.1 p.1.2.2 p.2 φ)
      (u_star, ϱ_star) φ_star :=
    (isPDHGStep_fixed_iff_isSaddlePointOn_onsagerBoltzmann hT hNT hab hM zero_lt_one
      (fun _ ↦ zero_le_one) ρ0_h zero_lt_one zero_lt_one hu_adm hφ_mem).mp hstep
  refine ⟨hu_adm, hφ_mem, hstep, hsad, fun hu_curr hφ_curr hstep_curr ↦ ?_⟩
  exact pdhgLyapunovEnergy_step_le_onsagerBoltzmann hT hNT hab hM zero_lt_one
    (fun _ ↦ zero_le_one) ρ0_h hu_curr hφ_curr hu_adm hφ_mem hsad hstep_curr

end LyapunovDescent

end Papers.arxiv_2404_01586
end
end
