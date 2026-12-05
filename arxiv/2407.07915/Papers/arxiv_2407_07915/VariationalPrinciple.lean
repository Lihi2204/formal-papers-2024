module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth M. Stokes, Tim Rogers, Richard James,
   "Speed and shape of population fronts with density-dependent diffusion", arXiv:2407.07915
   (v1), https://arxiv.org/abs/2407.07915v1, DOI: https://doi.org/10.1007/s11538-024-01381-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_07915.TravellingWave

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Speed Principle and Inverse Euler–Lagrange Equation

Formalizes the Benguria–Depassier variational principle for travelling waves of the
density-dependent Fisher–KPP equation:
- Integration-by-parts identity for the reduced phase-plane ODE on `(0, 1)`.
- Pointwise quadratic maximization `φ(v) ≤ c^2 / (2 s')` with maximizer `v_max = c s / (s' D)`.
- Variational lower bound `c^2 ≥ 2 * (∫₀¹ (f D / s)) / (∫₀¹ (1 / s'))`.
- Optimality ODE `ŝ' = c ŝ / (D v)` and explicit exponential integral representation.
- Equivalence with the Euler–Lagrange equation `c^2 u''(s) + f(u(s)) D(u(s)) / s^2 = 0` in
  inverse coordinates `u(s)`.

## Main declarations

* `variationalIntegrandPhi`, `variationalMaximizerV`, `variationalQuotient`: integrand `φ`,
  pointwise maximizer `v_max`, and Rayleigh-type variational quotient.
* `variational_integral_identity`: integration-by-parts identity along a solution of the reduced
  phase-plane ODE.
* `variationalIntegrandPhi_le`, `variationalIntegrandPhi_eq_iff`: pointwise quadratic upper bound
  and exact equality characterization.
* `variational_speed_lower_bound`: lower bound `2 * variationalQuotient D f s ≤ c ^ 2`.
* `optimal_trial_ode_achieves_bound`, `expIntegralTrial_hasDerivAt`: optimality ODE and
  exponential integral construction achieving equality.
* `IsEulerLagrangeInverse`, `eulerLagrangeInverse_of_reducedPhaseODE`,
  `reducedPhaseODE_of_eulerLagrangeInverse`, `eulerLagrange_variational_stationarity`:
  Euler–Lagrange equation in inverse coordinates `u(s)`.

## Source correspondence

From `main.tex` (`arXiv:2407.07915v1`, Section ):
*  (line 148): `variational_integral_identity`.
*  (line 153): `variationalIntegrandPhi`.
*  (line 158): `variationalMaximizerV`.
*  (line 163): `variationalIntegrandPhi_le`,
  `variationalIntegrandPhi_eq_iff`.
*  (line 168): `variational_speed_lower_bound`.
*  (line 173),  (line 178),  (line 183):
  `optimal_trial_ode_achieves_bound`, `expIntegralTrial_hasDerivAt`.
*  (line 190): `IsEulerLagrangeInverse`,
  `eulerLagrangeInverse_of_reducedPhaseODE`, `reducedPhaseODE_of_eulerLagrangeInverse`,
  `eulerLagrange_variational_stationarity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2407_07915

/-! ### Variational Integrand, Maximizer, and Quotient -/

/-- The quadratic integrand `φ(v) = c * (D(u) * v / s(u)) - (1/2) * (s'(u) / s(u)^2) * (D(u) * v)^2`
appearing in the Benguria–Depassier variational identity. -/
def variationalIntegrandPhi (D s : ℝ → ℝ) (c u v : ℝ) : ℝ :=
  c * (D u * v / s u) - (1 / 2) * (deriv s u / s u ^ 2) * (D u * v) ^ 2

/-- Definitional expansion of `variationalIntegrandPhi`. -/
theorem variationalIntegrandPhi_def (D s : ℝ → ℝ) (c u v : ℝ) :
    variationalIntegrandPhi D s c u v =
      c * (D u * v / s u) - (1 / 2) * (deriv s u / s u ^ 2) * (D u * v) ^ 2 := by
  unfold variationalIntegrandPhi; rfl

/-- The pointwise maximizer `v_max(u) = c * s(u) / (s'(u) * D(u))` of `φ(v)` at density `u`. -/
def variationalMaximizerV (D s : ℝ → ℝ) (c u : ℝ) : ℝ :=
  c * s u / (deriv s u * D u)

/-- Definitional expansion of `variationalMaximizerV`. -/
theorem variationalMaximizerV_def (D s : ℝ → ℝ) (c u : ℝ) :
    variationalMaximizerV D s c u = c * s u / (deriv s u * D u) := by
  unfold variationalMaximizerV; rfl

/-- The variational speed quotient `(∫₀¹ (f(u) * D(u) / s(u)) du) / (∫₀¹ (1 / s'(u)) du)`. -/
def variationalQuotient (D f s : ℝ → ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..1, f u * D u / s u) / (∫ u in (0 : ℝ)..1, 1 / deriv s u)

/-- Definitional expansion of `variationalQuotient`. -/
theorem variationalQuotient_def (D f s : ℝ → ℝ) :
    variationalQuotient D f s =
      (∫ u in (0 : ℝ)..1, f u * D u / s u) / (∫ u in (0 : ℝ)..1, 1 / deriv s u) := by
  unfold variationalQuotient; rfl

/-- **Pointwise quadratic bound**: for `s(u) ≠ 0` and `s'(u) > 0`,
`φ(v) ≤ c^2 / (2 * s'(u))`. -/
theorem variationalIntegrandPhi_le {D s : ℝ → ℝ} {c u : ℝ} (v : ℝ)
    (hs : s u ≠ 0) (hs' : 0 < deriv s u) :
    variationalIntegrandPhi D s c u v ≤ c ^ 2 / (2 * deriv s u) := by
  unfold variationalIntegrandPhi
  have hs'_ne : deriv s u ≠ 0 := hs'.ne'
  have hdiff : c ^ 2 / (2 * deriv s u) -
      (c * (D u * v / s u) - (1 / 2) * (deriv s u / s u ^ 2) * (D u * v) ^ 2) =
      (deriv s u / (2 * s u ^ 2)) * (D u * v - c * s u / deriv s u) ^ 2 := by
    field_simp [hs, hs'_ne]
    ring
  have hnonneg : 0 ≤ (deriv s u / (2 * s u ^ 2)) * (D u * v - c * s u / deriv s u) ^ 2 := by
    positivity
  linarith

/-- **Pointwise equality characterization**: for `s(u) ≠ 0`, `s'(u) > 0`, and `D(u) ≠ 0`,
`φ(v) = c^2 / (2 * s'(u))` if and only if `v = variationalMaximizerV D s c u`. -/
theorem variationalIntegrandPhi_eq_iff {D s : ℝ → ℝ} {c u : ℝ} (v : ℝ)
    (hs : s u ≠ 0) (hs' : 0 < deriv s u) (hD : D u ≠ 0) :
    variationalIntegrandPhi D s c u v = c ^ 2 / (2 * deriv s u) ↔
      v = variationalMaximizerV D s c u := by
  unfold variationalIntegrandPhi variationalMaximizerV
  have hs'_ne : deriv s u ≠ 0 := hs'.ne'
  have hdiff : c ^ 2 / (2 * deriv s u) -
      (c * (D u * v / s u) - (1 / 2) * (deriv s u / s u ^ 2) * (D u * v) ^ 2) =
      (deriv s u / (2 * s u ^ 2)) * (D u * v - c * s u / deriv s u) ^ 2 := by
    field_simp [hs, hs'_ne]
    ring
  constructor
  · intro heq
    have hprod : (deriv s u / (2 * s u ^ 2)) * (D u * v - c * s u / deriv s u) ^ 2 = 0 := by
      linarith
    have hpos : 0 < deriv s u / (2 * s u ^ 2) := by positivity
    have hsq : (D u * v - c * s u / deriv s u) ^ 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hpos.ne'
    have hlin : D u * v - c * s u / deriv s u = 0 := sq_eq_zero_iff.mp hsq
    have hdv : D u * v = c * s u / deriv s u := sub_eq_zero.mp hlin
    rw [eq_div_iff (mul_ne_zero hs'_ne hD)]
    have hdv2 := (eq_div_iff hs'_ne).mp hdv
    linarith
  · intro hv
    have hdv : D u * v = c * s u / deriv s u := by
      rw [hv]
      field_simp [hs'_ne, hD]
    have hprod : (deriv s u / (2 * s u ^ 2)) * (D u * v - c * s u / deriv s u) ^ 2 = 0 := by
      rw [hdv, sub_self]
      ring
    linarith

/-! ### Integration-by-Parts Identity and Variational Lower Bound -/

/-- Pointwise differential identity on `(0, 1)` relating `f D / s` to `φ(u, V(u))` and the
derivative of `(D(u) V(u))^2 / s(u)` along a solution of the reduced phase-plane ODE. -/
private lemma pointwise_variational_identity {D f V s : ℝ → ℝ} {c u : ℝ}
    (hODE : V u * deriv (fun w ↦ D w * V w) u - c * V u + f u = 0)
    (hDV : HasDerivAt (fun w ↦ D w * V w) (deriv (fun w ↦ D w * V w) u) u)
    (hs_diff : HasDerivAt s (deriv s u) u) (hs_ne : s u ≠ 0) :
    HasDerivAt (fun w ↦ (1 / 2) * ((D w * V w) ^ 2 / s w))
      (variationalIntegrandPhi D s c u (V u) - f u * D u / s u) u := by
  have hsq : HasDerivAt (fun w ↦ (D w * V w) ^ 2)
      (2 * (D u * V u) ^ (2 - 1) * deriv (fun w ↦ D w * V w) u) u :=
    hDV.pow 2
  have hdiv : HasDerivAt (fun w ↦ (D w * V w) ^ 2 / s w)
      (((2 * (D u * V u) ^ (2 - 1) * deriv (fun w ↦ D w * V w) u) * s u -
        (D u * V u) ^ 2 * deriv s u) / s u ^ 2) u :=
    hsq.fun_div hs_diff hs_ne
  have hscale := hdiv.const_mul (1 / 2 : ℝ)
  convert hscale using 1
  unfold variationalIntegrandPhi
  have hV_term : D u * (V u * deriv (fun w ↦ D w * V w) u) = D u * (c * V u - f u) := by
    congr 1
    linarith
  calc
    c * (D u * V u / s u) - (1 / 2) * (deriv s u / s u ^ 2) * (D u * V u) ^ 2 -
        f u * D u / s u
      = (D u * (c * V u - f u)) / s u - (1 / 2) * (deriv s u / s u ^ 2) * (D u * V u) ^ 2 := by
        field_simp [hs_ne]; ring
    _ = (D u * (V u * deriv (fun w ↦ D w * V w) u)) / s u -
          (1 / 2) * (deriv s u / s u ^ 2) * (D u * V u) ^ 2 := by rw [hV_term]
    _ = (1 / 2) * (((2 * (D u * V u) ^ (2 - 1) * deriv (fun w ↦ D w * V w) u) * s u -
          (D u * V u) ^ 2 * deriv s u) / s u ^ 2) := by
        field_simp [hs_ne]; ring

/-- **Variational integral identity**: if `V` solves the reduced phase-plane ODE on `(0, 1)`
and the boundary flux term `(D(u) * V(u))^2 / s(u)` vanishes as `u → 0⁺` and `u → 1⁻`, then
`∫₀¹ (f(u) * D(u) / s(u)) du = ∫₀¹ φ(u, V(u)) du`. -/
theorem variational_integral_identity {D f V s : ℝ → ℝ} {c : ℝ}
    (hODE : IsReducedPhaseODE D f c V (Set.Ioo 0 1))
    (hDV : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun w ↦ D w * V w) (deriv (fun w ↦ D w * V w) u) u)
    (hs_diff : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s (deriv s u) u)
    (hs_ne : ∀ u ∈ Set.Ioo (0 : ℝ) 1, s u ≠ 0)
    (hint₁ : IntervalIntegrable (fun u ↦ f u * D u / s u) volume 0 1)
    (hint₂ : IntervalIntegrable (fun u ↦ variationalIntegrandPhi D s c u (V u)) volume 0 1)
    (hbdy₀ : Tendsto (fun u ↦ (D u * V u) ^ 2 / s u) (𝓝[>] 0) (𝓝 0))
    (hbdy₁ : Tendsto (fun u ↦ (D u * V u) ^ 2 / s u) (𝓝[<] 1) (𝓝 0)) :
    (∫ u in (0 : ℝ)..1, f u * D u / s u) =
      ∫ u in (0 : ℝ)..1, variationalIntegrandPhi D s c u (V u) := by
  rw [isReducedPhaseODE_def] at hODE
  let g : ℝ → ℝ := fun u ↦ (1 / 2) * ((D u * V u) ^ 2 / s u)
  let h : ℝ → ℝ := fun u ↦ variationalIntegrandPhi D s c u (V u) - f u * D u / s u
  have hint_h : IntervalIntegrable h volume 0 1 := hint₂.sub hint₁
  have hsub_ab : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
      (∫ u in a..b, h u) = g b - g a := by
    intro a b ha hab hb
    have hsub_set : Set.uIcc a b ⊆ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc (by linarith) (by linarith)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_)
      (hint_h.mono_set hsub_set)
    rw [Set.uIcc_of_le hab] at hu
    have hu_ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hu.1, lt_of_le_of_lt hu.2 hb⟩
    exact pointwise_variational_identity (hODE u hu_ioo) (hDV u hu_ioo)
      (hs_diff u hu_ioo) (hs_ne u hu_ioo)
  have hg₀ : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa [g] using hbdy₀.const_mul (1 / 2 : ℝ)
  have hg₁ : Tendsto g (𝓝[<] 1) (𝓝 0) := by
    simpa [g] using hbdy₁.const_mul (1 / 2 : ℝ)
  have hprim : ContinuousOn (fun b ↦ ∫ u in (0 : ℝ)..b, h u) (Set.Icc 0 1) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one, ← Set.uIcc_of_le zero_le_one]
      at hint_h
    simpa [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval hint_h
  have hlim_b : ∀ a : ℝ, 0 < a → a < 1 →
      Tendsto (fun b ↦ ∫ u in a..b, h u) (𝓝[<] 1) (𝓝 (∫ u in a..1, h u)) := by
    intro a ha ha1
    have hc1 : ContinuousWithinAt (fun b ↦ ∫ u in (0 : ℝ)..b, h u) (Set.Iio 1) 1 :=
      (hprim 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
    have hsplit : ∀ b ∈ Set.Ioo a 1,
        (∫ u in a..b, h u) = (∫ u in (0 : ℝ)..b, h u) - (∫ u in (0 : ℝ)..a, h u) := by
      intro b hb
      have hi1 : IntervalIntegrable h volume 0 a := hint_h.mono_set <| by
        rw [Set.uIcc_of_le ha.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl (by linarith [hb.2])
      have hi2 : IntervalIntegrable h volume a b := hint_h.mono_set <| by
        rw [Set.uIcc_of_le hb.1.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc ha.le hb.2.le
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hi1 : IntervalIntegrable h volume 0 a := hint_h.mono_set <| by
      rw [Set.uIcc_of_le ha.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc le_rfl ha1.le
    have hi2 : IntervalIntegrable h volume a 1 := hint_h.mono_set <| by
      rw [Set.uIcc_of_le ha1.le, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc ha.le le_rfl
    have h1_eq : (∫ u in a..1, h u) = (∫ u in (0 : ℝ)..1, h u) - (∫ u in (0 : ℝ)..a, h u) := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    rw [h1_eq]
    refine (hc1.tendsto.sub tendsto_const_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ha1] with b hb
    exact (hsplit b hb).symm
  have hint_a1 : ∀ a : ℝ, 0 < a → a < 1 → (∫ u in a..1, h u) = -g a := by
    intro a ha ha1
    have ht1 : Tendsto (fun b ↦ g b - g a) (𝓝[<] 1) (𝓝 (0 - g a)) :=
      hg₁.sub tendsto_const_nhds
    have ht2 : Tendsto (fun b ↦ ∫ u in a..b, h u) (𝓝[<] 1) (𝓝 (0 - g a)) := by
      refine ht1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ha1] with b hb
      exact (hsub_ab a b ha hb.1.le hb.2).symm
    have heq := tendsto_nhds_unique (hlim_b a ha ha1) ht2
    linarith
  have hlim_a : Tendsto (fun a ↦ ∫ u in a..1, h u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, h u)) := by
    have hc0 : ContinuousWithinAt (fun a ↦ ∫ u in (0 : ℝ)..a, h u) (Set.Ioi 0) 0 :=
      (hprim 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
    have hsplit : ∀ a ∈ Set.Ioo (0 : ℝ) 1,
        (∫ u in a..1, h u) = (∫ u in (0 : ℝ)..1, h u) - (∫ u in (0 : ℝ)..a, h u) := by
      intro a ha
      have hi1 : IntervalIntegrable h volume 0 a := hint_h.mono_set <| by
        rw [Set.uIcc_of_le ha.1.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl ha.2.le
      have hi2 : IntervalIntegrable h volume a 1 := hint_h.mono_set <| by
        rw [Set.uIcc_of_le ha.2.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc ha.1.le le_rfl
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h0_eq : (∫ u in (0 : ℝ)..1, h u) =
        (∫ u in (0 : ℝ)..1, h u) - (∫ u in (0 : ℝ)..0, h u) := by
      simp
    rw [h0_eq]
    refine (tendsto_const_nhds.sub hc0.tendsto).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    exact (hsplit a ha).symm
  have ht0 : Tendsto (fun a ↦ ∫ u in a..1, h u) (𝓝[>] 0) (𝓝 0) := by
    have ht_neg : Tendsto (fun a ↦ -g a) (𝓝[>] 0) (𝓝 0) := by
      simpa using hg₀.neg
    refine ht_neg.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    exact (hint_a1 a ha.1 ha.2).symm
  have h_zero : (∫ u in (0 : ℝ)..1, h u) = 0 := tendsto_nhds_unique hlim_a ht0
  have hsub_int : (∫ u in (0 : ℝ)..1, h u) =
      (∫ u in (0 : ℝ)..1, variationalIntegrandPhi D s c u (V u)) -
        (∫ u in (0 : ℝ)..1, f u * D u / s u) :=
    intervalIntegral.integral_sub hint₂ hint₁
  linarith

/-- **Variational speed lower bound**: under the hypotheses of `variational_integral_identity`,
if `s(u) ≠ 0` and `s'(u) > 0` on `(0, 1)` and `0 < ∫₀¹ (1 / s'(u)) du`, then
`2 * variationalQuotient D f s ≤ c ^ 2`. -/
theorem variational_speed_lower_bound {D f V s : ℝ → ℝ} {c : ℝ}
    (hODE : IsReducedPhaseODE D f c V (Set.Ioo 0 1))
    (hDV : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun w ↦ D w * V w) (deriv (fun w ↦ D w * V w) u) u)
    (hs_diff : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s (deriv s u) u)
    (hs_ne : ∀ u ∈ Set.Ioo (0 : ℝ) 1, s u ≠ 0)
    (hs_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv s u)
    (hint₁ : IntervalIntegrable (fun u ↦ f u * D u / s u) volume 0 1)
    (hint₂ : IntervalIntegrable (fun u ↦ variationalIntegrandPhi D s c u (V u)) volume 0 1)
    (hint₃ : IntervalIntegrable (fun u ↦ 1 / deriv s u) volume 0 1)
    (hden_pos : 0 < ∫ u in (0 : ℝ)..1, 1 / deriv s u)
    (hbdy₀ : Tendsto (fun u ↦ (D u * V u) ^ 2 / s u) (𝓝[>] 0) (𝓝 0))
    (hbdy₁ : Tendsto (fun u ↦ (D u * V u) ^ 2 / s u) (𝓝[<] 1) (𝓝 0)) :
    2 * variationalQuotient D f s ≤ c ^ 2 := by
  have hid := variational_integral_identity hODE hDV hs_diff hs_ne hint₁ hint₂ hbdy₀ hbdy₁
  have hmono : (∫ u in (0 : ℝ)..1, variationalIntegrandPhi D s c u (V u)) ≤
      ∫ u in (0 : ℝ)..1, (c ^ 2 / 2) * (1 / deriv s u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on (hint₂.1.mono_set Ioo_subset_Ioc_self)
      ((hint₃.const_mul (c ^ 2 / 2)).1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo
      fun u hu ↦ ?_
    have hle := variationalIntegrandPhi_le (D := D) (c := c) (V u) (hs_ne u hu) (hs_pos u hu)
    have heq : (c ^ 2 / 2) * (1 / deriv s u) = c ^ 2 / (2 * deriv s u) := by ring
    exact heq ▸ hle
  rw [intervalIntegral.integral_const_mul] at hmono
  unfold variationalQuotient
  rw [hid, mul_div_assoc', div_le_iff₀ hden_pos]
  linarith

/-! ### Optimality ODE and Exponential Integral Trial Function -/

/-- **Optimality condition achieving equality**: if `s` satisfies `s'(u) = c * s(u) / (D(u) * V(u))`
(so `D(u) * V(u) = c * s(u) / s'(u)`) on `(0, 1)`, then `2 * variationalQuotient D f s = c ^ 2`. -/
theorem optimal_trial_ode_achieves_bound {D f V s : ℝ → ℝ} {c : ℝ}
    (hODE : IsReducedPhaseODE D f c V (Set.Ioo 0 1))
    (hDV : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun w ↦ D w * V w) (deriv (fun w ↦ D w * V w) u) u)
    (hs_diff : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt s (deriv s u) u)
    (hs_ne : ∀ u ∈ Set.Ioo (0 : ℝ) 1, s u ≠ 0)
    (hs_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv s u)
    (hD_ne : ∀ u ∈ Set.Ioo (0 : ℝ) 1, D u ≠ 0)
    (hOpt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, deriv s u = c * s u / (D u * V u))
    (hint₁ : IntervalIntegrable (fun u ↦ f u * D u / s u) volume 0 1)
    (hint₂ : IntervalIntegrable (fun u ↦ variationalIntegrandPhi D s c u (V u)) volume 0 1)
    (hden_ne : (∫ u in (0 : ℝ)..1, 1 / deriv s u) ≠ 0)
    (hbdy₀ : Tendsto (fun u ↦ (D u * V u) ^ 2 / s u) (𝓝[>] 0) (𝓝 0))
    (hbdy₁ : Tendsto (fun u ↦ (D u * V u) ^ 2 / s u) (𝓝[<] 1) (𝓝 0)) :
    2 * variationalQuotient D f s = c ^ 2 := by
  have hid := variational_integral_identity hODE hDV hs_diff hs_ne hint₁ hint₂ hbdy₀ hbdy₁
  have hcongr : (∫ u in (0 : ℝ)..1, variationalIntegrandPhi D s c u (V u)) =
      ∫ u in (0 : ℝ)..1, (c ^ 2 / 2) * (1 / deriv s u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hs' := hs_pos u hu
    have hD := hD_ne u hu
    have hopt_u := hOpt u hu
    have hV_ne : V u ≠ 0 := by
      intro hV0
      rw [hV0, mul_zero, div_zero] at hopt_u
      linarith
    have hv_eq : V u = variationalMaximizerV D s c u := by
      unfold variationalMaximizerV
      have hmul := (eq_div_iff (mul_ne_zero hD hV_ne)).mp hopt_u
      rw [eq_div_iff (mul_ne_zero hs'.ne' hD)]
      linarith
    have hphi := (variationalIntegrandPhi_eq_iff (V u) (hs_ne u hu) hs' hD).mpr hv_eq
    have heq : (c ^ 2 / 2) * (1 / deriv s u) = c ^ 2 / (2 * deriv s u) := by ring
    exact hphi.trans heq.symm
  rw [intervalIntegral.integral_const_mul] at hcongr
  unfold variationalQuotient
  rw [hid, hcongr]
  field_simp [hden_ne]

/-- **Exponential integral construction of `ŝ(u)`**: if `t ↦ 1 / (D(t) * V(t))` is continuous
on `(0, 1)` and `u₀ ∈ (0, 1)`, then `ŝ(u) = C * exp(c * ∫_{u₀}^u dt / (D(t) * V(t)))`
satisfies `ŝ'(u) = c * ŝ(u) / (D(u) * V(u))` on `(0, 1)`. -/
theorem expIntegralTrial_hasDerivAt {D V : ℝ → ℝ} (C c u₀ : ℝ)
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn (fun t ↦ 1 / (D t * V t)) (Set.Ioo 0 1))
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun w ↦ C * Real.exp (c * ∫ t in u₀..w, 1 / (D t * V t)))
      (c * (C * Real.exp (c * ∫ t in u₀..u, 1 / (D t * V t))) / (D u * V u)) u := by
  have hint : IntervalIntegrable (fun t ↦ 1 / (D t * V t)) volume u₀ u := by
    refine (hcont.mono ?_).intervalIntegrable
    rcases le_total u₀ u with h | h
    · rw [Set.uIcc_of_le h]
      exact Set.Icc_subset_Ioo hu₀.1 hu.2
    · rw [Set.uIcc_of_ge h]
      exact Set.Icc_subset_Ioo hu.1 hu₀.2
  have hftc : HasDerivAt (fun w ↦ ∫ t in u₀..w, 1 / (D t * V t)) (1 / (D u * V u)) u :=
    intervalIntegral.integral_hasDerivAt_right hint
      ((hcont.stronglyMeasurableAtFilter isOpen_Ioo) u hu)
      (hcont.continuousAt (isOpen_Ioo.mem_nhds hu))
  have hexp := ((hftc.const_mul c).exp).const_mul C
  convert hexp using 1
  ring

/-! ### Euler–Lagrange Equation in Inverse Coordinates `u(s)` -/

/-- The Euler–Lagrange ODE `c^2 * U''(s) + f(U(s)) * D(U(s)) / s^2 = 0` in inverse
coordinates `u = U(s)` on a domain `I ⊆ ℝ`. -/
def IsEulerLagrangeInverse (D f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, c ^ 2 * deriv (deriv U) s + f (U s) * D (U s) / s ^ 2 = 0

/-- **Forward Euler–Lagrange derivation**: if `U` maps `I` into `S`, `s ≠ 0` on `I`, `c ≠ 0`,
`V` solves `IsReducedPhaseODE D f c V S`, and `U'(s) = D(U(s)) * V(U(s)) / (c * s)` on `I`,
then `U` solves `IsEulerLagrangeInverse D f c U I`. -/
theorem eulerLagrangeInverse_of_reducedPhaseODE {D f V U : ℝ → ℝ} {c : ℝ} {S I : Set ℝ}
    (hc : c ≠ 0) (hI_open : IsOpen I) (hI_ne : ∀ s ∈ I, s ≠ 0) (hU_maps : Set.MapsTo U I S)
    (hODE : IsReducedPhaseODE D f c V S)
    (hU : ∀ s ∈ I, HasDerivAt U (deriv U s) s)
    (hDV : ∀ u ∈ S, HasDerivAt (fun w ↦ D w * V w) (deriv (fun w ↦ D w * V w) u) u)
    (hU_inv : ∀ s ∈ I, deriv U s = D (U s) * V (U s) / (c * s)) :
    IsEulerLagrangeInverse D f c U I := by
  rw [isReducedPhaseODE_def D f c V S] at hODE
  intro s hs
  have hs0 := hI_ne s hs
  have hcs : c * s ≠ 0 := mul_ne_zero hc hs0
  have hDV_comp : HasDerivAt (fun σ ↦ D (U σ) * V (U σ))
      (deriv (fun w ↦ D w * V w) (U s) * deriv U s) s :=
    (hDV (U s) (hU_maps hs)).comp s (hU s hs)
  have hcs_deriv : HasDerivAt (fun σ : ℝ ↦ c * σ) (c * 1) s :=
    (hasDerivAt_id s).const_mul c
  have hquot : HasDerivAt (fun σ ↦ D (U σ) * V (U σ) / (c * σ))
      ((deriv (fun w ↦ D w * V w) (U s) * deriv U s * (c * s) -
        (D (U s) * V (U s)) * (c * 1)) / (c * s) ^ 2) s :=
    hDV_comp.fun_div hcs_deriv hcs
  have hcongr : deriv U =ᶠ[𝓝 s] fun σ ↦ D (U σ) * V (U σ) / (c * σ) := by
    filter_upwards [hI_open.mem_nhds hs] with σ hσ
    exact hU_inv σ hσ
  have hd2 : deriv (deriv U) s =
      (deriv (fun w ↦ D w * V w) (U s) * deriv U s * (c * s) -
        (D (U s) * V (U s)) * (c * 1)) / (c * s) ^ 2 :=
    (hquot.congr_of_eventuallyEq hcongr).deriv
  rw [hd2, hU_inv s hs]
  have h_ode_s := hODE (U s) (hU_maps hs)
  have h_elim : D (U s) * (V (U s) * deriv (fun w ↦ D w * V w) (U s)) =
      D (U s) * (c * V (U s) - f (U s)) := by
    congr 1
    linarith
  have h_num : deriv (fun w ↦ D w * V w) (U s) * (D (U s) * V (U s) / (c * s)) * (c * s) -
      D (U s) * V (U s) * (c * 1) = -f (U s) * D (U s) := by
    have h1 : deriv (fun w ↦ D w * V w) (U s) * (D (U s) * V (U s) / (c * s)) * (c * s) =
        D (U s) * (V (U s) * deriv (fun w ↦ D w * V w) (U s)) := by
      field_simp [hcs]
    rw [h1, h_elim]
    ring
  rw [h_num]
  field_simp [hc, hs0]
  ring

/-- **Inverse Euler–Lagrange to phase-plane ODE**: if `U` solves `IsEulerLagrangeInverse D f c U I`
and `V(U(s)) = c * s * U'(s) / D(U(s))` with `D(U(s)) ≠ 0`, `U'(s) ≠ 0`, `s ≠ 0`, then `V`
solves `IsReducedPhaseODE D f c V` at `u = U(s)`. -/
theorem reducedPhaseODE_of_eulerLagrangeInverse {D f V U : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_ne : ∀ s ∈ I, s ≠ 0)
    (hEL : IsEulerLagrangeInverse D f c U I)
    (hU₁ : ∀ s ∈ I, HasDerivAt U (deriv U s) s)
    (hU₂ : ∀ s ∈ I, HasDerivAt (deriv U) (deriv (deriv U) s) s)
    (hDV : ∀ s ∈ I, HasDerivAt (fun w ↦ D w * V w) (deriv (fun w ↦ D w * V w) (U s)) (U s))
    (hD_ne : ∀ s ∈ I, D (U s) ≠ 0)
    (hU'_ne : ∀ s ∈ I, deriv U s ≠ 0)
    (hV_rel : ∀ s ∈ I, V (U s) = c * s * deriv U s / D (U s)) :
    ∀ s ∈ I, V (U s) * deriv (fun w ↦ D w * V w) (U s) - c * V (U s) + f (U s) = 0 := by
  intro s hs
  have hs0 := hI_ne s hs
  have hD := hD_ne s hs
  have hU' := hU'_ne s hs
  have hDV_eq : ∀ σ ∈ I, D (U σ) * V (U σ) = c * σ * deriv U σ := by
    intro σ hσ
    rw [hV_rel σ hσ, mul_div_cancel₀ _ (hD_ne σ hσ)]
  have h_lhs : HasDerivAt (fun σ ↦ D (U σ) * V (U σ))
      (deriv (fun w ↦ D w * V w) (U s) * deriv U s) s :=
    (hDV s hs).comp s (hU₁ s hs)
  have h_rhs : HasDerivAt (fun σ ↦ c * σ * deriv U σ)
      (c * deriv U s + c * s * deriv (deriv U) s) s := by
    have hcs : HasDerivAt (fun σ : ℝ ↦ c * σ) (c * 1) s :=
      (hasDerivAt_id s).const_mul c
    convert hcs.fun_mul (hU₂ s hs) using 1
    ring
  have hcongr : (fun σ ↦ D (U σ) * V (U σ)) =ᶠ[𝓝 s] (fun σ ↦ c * σ * deriv U σ) := by
    filter_upwards [hI_open.mem_nhds hs] with σ hσ
    exact hDV_eq σ hσ
  have hderiv_eq : deriv (fun w ↦ D w * V w) (U s) * deriv U s =
      c * deriv U s + c * s * deriv (deriv U) s :=
    (h_lhs.congr_of_eventuallyEq hcongr.symm).unique h_rhs
  have hEL_s := hEL s hs
  have h_u'' : c ^ 2 * deriv (deriv U) s = -(f (U s) * D (U s) / s ^ 2) := by
    linarith
  have hVs := hV_rel s hs
  rw [hVs]
  have hprod : (c * s * deriv U s / D (U s)) * deriv (fun w ↦ D w * V w) (U s) =
      (c * s / D (U s)) * (deriv (fun w ↦ D w * V w) (U s) * deriv U s) := by ring
  rw [hprod, hderiv_eq]
  have h_expand : (c * s / D (U s)) * (c * deriv U s + c * s * deriv (deriv U) s) -
      c * (c * s * deriv U s / D (U s)) =
      (s ^ 2 / D (U s)) * (c ^ 2 * deriv (deriv U) s) := by
    field_simp [hD]
    ring
  rw [h_expand, h_u'']
  field_simp [hD, hs0]
  ring

/-- **Euler–Lagrange variational derivative identity**: for the action integrand
`L(s, u, p) = (f(u) * D(u) / s) * p - (c^2 / 2) * p^2`, the Euler–Lagrange operator
`∂_u L(s, U(s), U'(s)) - d/ds [∂_p L(s, U(s), U'(s))]` equals
`c^2 * U''(s) + f(U(s)) * D(U(s)) / s^2`. -/
theorem eulerLagrange_variational_stationarity {D f U : ℝ → ℝ} {c s : ℝ} (hs : s ≠ 0)
    (hfD : HasDerivAt (fun u ↦ f u * D u) (deriv (fun u ↦ f u * D u) (U s)) (U s))
    (hU₁ : HasDerivAt U (deriv U s) s)
    (hU₂ : HasDerivAt (deriv U) (deriv (deriv U) s) s) :
    (deriv (fun u ↦ f u * D u) (U s) / s) * deriv U s -
        deriv (fun σ ↦ f (U σ) * D (U σ) / σ - c ^ 2 * deriv U σ) s =
      c ^ 2 * deriv (deriv U) s + f (U s) * D (U s) / s ^ 2 := by
  have hcomp : HasDerivAt (fun σ ↦ f (U σ) * D (U σ))
      (deriv (fun u ↦ f u * D u) (U s) * deriv U s) s :=
    hfD.comp s hU₁
  have hquot : HasDerivAt (fun σ ↦ f (U σ) * D (U σ) / σ)
      ((deriv (fun u ↦ f u * D u) (U s) * deriv U s * s - f (U s) * D (U s) * 1) / s ^ 2) s :=
    hcomp.fun_div (hasDerivAt_id s) hs
  have hsub : HasDerivAt (fun σ ↦ f (U σ) * D (U σ) / σ - c ^ 2 * deriv U σ)
      ((deriv (fun u ↦ f u * D u) (U s) * deriv U s * s - f (U s) * D (U s) * 1) / s ^ 2 -
        c ^ 2 * deriv (deriv U) s) s :=
    hquot.sub (hU₂.const_mul (c ^ 2))
  rw [hsub.deriv]
  field_simp [hs]
  ring

end Papers.arxiv_2407_07915
