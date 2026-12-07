module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugene Kogan, "The exact travelling wave
   solutions of a KPP equation", arXiv:2410.12873 (v8), https://arxiv.org/abs/2410.12873, DOI:
   https://doi.org/10.3390/sym1010000. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Large-Speed Perturbation Expansion for the KPP Abel Equation

Formalizes Appendix C (Eqs. (61)–(70)) of Eugene Kogan, "The exact
travelling wave solutions of a KPP equation" (`arXiv:2410.12873v8`):

* The recursive coefficient hierarchy `p^{(1)}(u) = -F(u)` and
  `p^{(k)}(u) = -∑_{m=1}^{k-1} p^{(m)}(u) (p^{(k-m)})'(u)` (`Eq. (62)`), its explicit second
  term `p^{(2)}(u) = -F(u) F'(u)`, and the exact formal-series residual identity showing that the
  `N`-term odd-power truncation `p_N(u) = ∑_{k=1}^N c^{-(2k-1)} p^{(k)}(u)` cancels all powers
  `c^0, c^{-2}, …, c^{-(2N-2)}` in `p_N(u) p_N'(u) + c p_N(u) + F(u)`.
* Differentiation of the second-order implicit quadrature relation
  `ξ / c = -∫_{u₀}^u ds / F(s) + (1 / c) log |F(u)|` (`Eq. (65)`) yielding `Eq. (64)`.
* Specialization to the Fisher nonlinearity `F(u) = u (1 - u)` (`Eqs. (67), (69), (70)`; note
  `Eq. (66)` prints a sign typo `u (u - 1)` before `Eq. (67)` integrates `u (1 - u)`),
  including both the paper's literal `c⁻¹` formulas (`largeSpeedQuadrature`,
  `fisherImplicitLHS`, `fisherPerturbSol`, inherited from the unamended `c^{-k}` series in
  `Eq. (61)`) and the repaired `O(1 / c^2)` counterparts consistent with `largeSpeedTrunc F 2`
  (`largeSpeedQuadratureCorr`, `fisherImplicitLHSCorr`, `fisherPerturbSolCorr`), together with
  their Fisher traveling-wave ODE residuals (`fisherPerturbSolCorr_ode_asymptotic`,
  `fisherPerturbSol_ode_order_one_counterexample`).

## Main declarations

* `Papers.arxiv_2410_12873.largeSpeedCoeff`: recursive coefficients `p^{(k)}` in the large-speed
  expansion.
* `Papers.arxiv_2410_12873.largeSpeedTrunc_abel_residual`: exact formal-series cancellation of all
  terms up to `O(c^{-2N})` in `p_N p_N' + c p_N + F`.
* `Papers.arxiv_2410_12873.largeSpeedTrunc_two`: explicit factored two-term odd-power truncation
  `-(1 / c) F(u) (1 + c⁻² F'(u))`.
* `Papers.arxiv_2410_12873.hasDerivAt_largeSpeedQuadrature`,
  `Papers.arxiv_2410_12873.hasDerivAt_largeSpeedQuadratureCorr`,
  `Papers.arxiv_2410_12873.largeSpeedQuadratureCorr_deriv_mul_trunc`: derivative of the paper's
  literal `c⁻¹` quadrature `Eq. (65)` and the repaired `c⁻²` quadrature paired with
  `largeSpeedTrunc F 2`.
* `Papers.arxiv_2410_12873.fisherPerturbSol_implicit_asymptotic`,
  `Papers.arxiv_2410_12873.fisherPerturbSolCorr_implicit_asymptotic`,
  `Papers.arxiv_2410_12873.fisherPerturbSolCorr_ode_asymptotic`,
  `Papers.arxiv_2410_12873.fisherPerturbSol_ode_order_one_counterexample`: asymptotic implicit and
  Fisher ODE residuals for the unamended `c⁻¹` and repaired `c⁻²` Fisher wave profiles.

## Source correspondence

* Appendix C (Eqs. (61)–(70), lines 525–589): `largeSpeedCoeff`,
  `largeSpeedTrunc`, `largeSpeedTrunc_two`, `largeSpeedTrunc_abel_residual`,
  `largeSpeedQuadrature`, `hasDerivAt_largeSpeedQuadrature`, `largeSpeedQuadratureCorr`,
  `hasDerivAt_largeSpeedQuadratureCorr`, `largeSpeedQuadratureCorr_deriv_mul_trunc`,
  `fisherImplicitLHS`, `fisherImplicitLHSCorr`, `fisherPerturbSol`, `fisherPerturbSolCorr`,
  `fisherPerturbSol_implicit_asymptotic`, `fisherPerturbSolCorr_implicit_asymptotic`,
  `fisherPerturbSolCorr_ode_asymptotic`, `fisherPerturbSol_ode_order_one_counterexample`.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2410_12873

public section

/-! ### Appendix C: Large-speed perturbation hierarchy -/

/-- Recursive coefficient functions `p^{(k)}(u)` in the large-speed expansion (`Eq. (62)`).
Note: `Eq. (61)` writes `p(u) = ∑_{k ≥ 1} c^{-k} p^{(k)}(u)`, whereas balancing `c p` against
`p p_u` yields the odd-power series `p(u) = ∑_{k ≥ 1} c^{-(2k-1)} p^{(k)}(u)`
(`largeSpeedTrunc`). For `k = 0`, returns `0`. -/
noncomputable def largeSpeedCoeff (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun u ↦ -F u
  | k + 2 => fun u ↦
      -∑ m ∈ (Finset.Icc 1 (k + 1)).attach,
        largeSpeedCoeff F m.1 u * deriv (largeSpeedCoeff F (k + 2 - m.1)) u
termination_by k => k
decreasing_by
  · have hm := Finset.mem_Icc.mp m.2
    omega
  · have hm := Finset.mem_Icc.mp m.2
    omega

@[simp]
theorem largeSpeedCoeff_zero (F : ℝ → ℝ) (u : ℝ) : largeSpeedCoeff F 0 u = 0 := by
  simp [largeSpeedCoeff]

@[simp]
theorem largeSpeedCoeff_one (F : ℝ → ℝ) (u : ℝ) : largeSpeedCoeff F 1 u = -F u := by
  simp [largeSpeedCoeff]

theorem largeSpeedCoeff_succ_succ (F : ℝ → ℝ) (k : ℕ) (u : ℝ) :
    largeSpeedCoeff F (k + 2) u =
      -∑ m ∈ Finset.Icc 1 (k + 1),
        largeSpeedCoeff F m u * deriv (largeSpeedCoeff F (k + 2 - m)) u := by
  rw [largeSpeedCoeff]
  dsimp only
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (k + 1))
    (fun m ↦ largeSpeedCoeff F m u * deriv (largeSpeedCoeff F (k + 2 - m)) u)

/-- Explicit second-order coefficient `p^{(2)}(u) = -F(u) F'(u)`. -/
theorem largeSpeedCoeff_two {F : ℝ → ℝ} (u : ℝ) :
    largeSpeedCoeff F 2 u = -F u * deriv F u := by
  rw [largeSpeedCoeff_succ_succ]
  simp only [Finset.Icc_self, Finset.sum_singleton, largeSpeedCoeff_one]
  have h1 : largeSpeedCoeff F 1 = fun x ↦ -F x := by
    ext x
    exact largeSpeedCoeff_one F x
  rw [h1]
  have hneg : deriv (fun x ↦ -F x) u = -deriv F u := deriv.fun_neg
  rw [hneg]
  ring

/-- `N`-term truncation `p_N(u) = ∑_{k=1}^N c^{-(2k-1)} p^{(k)}(u)` of the large-speed series
(`Eq. (61)`). Note: in `p p_u + c p = -F(u)`, balancing `c p` against `p p_u` advances the exponent
of `1 / c` by `2` at each step (`c^{-1}, c^{-3}, c^{-5}, …`), whereas `Eq. (61)` writes `c^{-k}`. -/
noncomputable def largeSpeedTrunc (F : ℝ → ℝ) (N : ℕ) (c u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, c⁻¹ ^ (2 * k - 1) * largeSpeedCoeff F k u

@[simp]
theorem largeSpeedTrunc_apply (F : ℝ → ℝ) (N : ℕ) (c u : ℝ) :
    largeSpeedTrunc F N c u = ∑ k ∈ Finset.Icc 1 N, c⁻¹ ^ (2 * k - 1) * largeSpeedCoeff F k u := by
  unfold largeSpeedTrunc
  rfl

theorem largeSpeedTrunc_def (F : ℝ → ℝ) (N : ℕ) (c : ℝ) :
    largeSpeedTrunc F N c =
      fun u ↦ ∑ k ∈ Finset.Icc 1 N, c⁻¹ ^ (2 * k - 1) * largeSpeedCoeff F k u := by
  ext u
  exact largeSpeedTrunc_apply F N c u

/-- Counterexample showing that the paper's `c^{-k}` series `Eq. (61)`
(`p(u) = ∑_{k=1}^N c^{-k} p^{(k)}(u)`) fails to cancel the `O(1 / c)` term in `p p_u + c p + F(u)`
for `N = 2` on the Fisher reaction `F(u) = u (1 - u)` at `u = 1 / 4` and `c = 10` (exact residual
`-21543 / 2560000 ≠ 0`, dominated by the uncanceled `-F(u) F'(u) / c = -3 / 320` term). -/
theorem largeSpeed_paper_exponent_counterexample :
    let F : ℝ → ℝ := fun u ↦ u * (1 - u)
    let p_paper : ℝ → ℝ := fun u ↦ (10 : ℝ)⁻¹ * (-F u) + (10 : ℝ)⁻¹ ^ 2 * (-F u * (1 - 2 * u))
    p_paper (1 / 4) * deriv p_paper (1 / 4) + 10 * p_paper (1 / 4) + F (1 / 4) ≠ 0 := by
  dsimp only
  have hderiv : HasDerivAt
      (fun u : ℝ ↦ (10 : ℝ)⁻¹ * -(u * (1 - u)) + (10 : ℝ)⁻¹ ^ 2 * (-(u * (1 - u)) * (1 - 2 * u)))
      ((10 : ℝ)⁻¹ * -(1 * (1 - (1 / 4 : ℝ)) + (1 / 4 : ℝ) * (-1)) +
        (10 : ℝ)⁻¹ ^ 2 * (-(1 * (1 - (1 / 4 : ℝ)) + (1 / 4 : ℝ) * (-1)) * (1 - 2 * (1 / 4 : ℝ)) +
          -((1 / 4 : ℝ) * (1 - (1 / 4 : ℝ))) * (-2))) (1 / 4 : ℝ) := by
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 (1 / 4 : ℝ) := hasDerivAt_id (1 / 4 : ℝ)
    have hsub1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (1 / 4 : ℝ) := by
      simpa using hid.const_sub (1 : ℝ)
    have hF : HasDerivAt (fun x : ℝ ↦ x * (1 - x))
        (1 * (1 - (1 / 4 : ℝ)) + (1 / 4 : ℝ) * (-1)) (1 / 4 : ℝ) := hid.mul hsub1
    have hsub2 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) (1 / 4 : ℝ) := by
      simpa using (hid.const_mul (2 : ℝ)).const_sub (1 : ℝ)
    exact (hF.neg.const_mul (10 : ℝ)⁻¹).add ((hF.neg.mul hsub2).const_mul ((10 : ℝ)⁻¹ ^ 2))
  rw [hderiv.deriv]
  norm_num

/-- Exact value `-21543 / 2560000` of the residual in
`largeSpeed_paper_exponent_counterexample`. -/
theorem largeSpeed_paper_exponent_counterexample_eq :
    let F : ℝ → ℝ := fun u ↦ u * (1 - u)
    let p_paper : ℝ → ℝ := fun u ↦ (10 : ℝ)⁻¹ * (-F u) + (10 : ℝ)⁻¹ ^ 2 * (-F u * (1 - 2 * u))
    p_paper (1 / 4) * deriv p_paper (1 / 4) + 10 * p_paper (1 / 4) + F (1 / 4) =
      -(21543 / 2560000 : ℝ) := by
  dsimp only
  have hderiv : HasDerivAt
      (fun u : ℝ ↦ (10 : ℝ)⁻¹ * -(u * (1 - u)) + (10 : ℝ)⁻¹ ^ 2 * (-(u * (1 - u)) * (1 - 2 * u)))
      ((10 : ℝ)⁻¹ * -(1 * (1 - (1 / 4 : ℝ)) + (1 / 4 : ℝ) * (-1)) +
        (10 : ℝ)⁻¹ ^ 2 * (-(1 * (1 - (1 / 4 : ℝ)) + (1 / 4 : ℝ) * (-1)) * (1 - 2 * (1 / 4 : ℝ)) +
          -((1 / 4 : ℝ) * (1 - (1 / 4 : ℝ))) * (-2))) (1 / 4 : ℝ) := by
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 (1 / 4 : ℝ) := hasDerivAt_id (1 / 4 : ℝ)
    have hsub1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (1 / 4 : ℝ) := by
      simpa using hid.const_sub (1 : ℝ)
    have hF : HasDerivAt (fun x : ℝ ↦ x * (1 - x))
        (1 * (1 - (1 / 4 : ℝ)) + (1 / 4 : ℝ) * (-1)) (1 / 4 : ℝ) := hid.mul hsub1
    have hsub2 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) (1 / 4 : ℝ) := by
      simpa using (hid.const_mul (2 : ℝ)).const_sub (1 : ℝ)
    exact (hF.neg.const_mul (10 : ℝ)⁻¹).add ((hF.neg.mul hsub2).const_mul ((10 : ℝ)⁻¹ ^ 2))
  rw [hderiv.deriv]
  norm_num

/-- Exact formal-series cancellation for the `N`-term truncation `p_N(u)` (`Eq. (61)`, `Eq. (62)`):
in `p_N(u) p_N'(u) + c p_N(u) + F(u)`, every term of order `c^0, c^{-2}, …, c^{-(2N-2)}` vanishes
identically, leaving only pairs `(m, j)` with `m + j ≥ N + 1`
(each carrying `c^{-(2(m + j) - 2)}`). -/
theorem largeSpeedTrunc_abel_residual {F : ℝ → ℝ}
    (hdiff : ∀ k : ℕ, Differentiable ℝ (largeSpeedCoeff F k))
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    largeSpeedTrunc F N c u * deriv (largeSpeedTrunc F N c) u +
        c * largeSpeedTrunc F N c u + F u =
      ∑ m ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        if N + 1 ≤ m + j then
          c⁻¹ ^ ((2 * m - 1) + (2 * j - 1)) *
            (largeSpeedCoeff F m u * deriv (largeSpeedCoeff F j) u)
        else 0 := by
  have hderiv : deriv (largeSpeedTrunc F N c) u =
      ∑ j ∈ Finset.Icc 1 N, c⁻¹ ^ (2 * j - 1) * deriv (largeSpeedCoeff F j) u := by
    have hsum : HasDerivAt
        (fun x ↦ ∑ j ∈ Finset.Icc 1 N, c⁻¹ ^ (2 * j - 1) * largeSpeedCoeff F j x)
        (∑ j ∈ Finset.Icc 1 N, c⁻¹ ^ (2 * j - 1) * deriv (largeSpeedCoeff F j) u) u :=
      HasDerivAt.fun_sum fun j _ ↦ ((hdiff j u).hasDerivAt).const_mul (c⁻¹ ^ (2 * j - 1))
    rw [largeSpeedTrunc_def]
    exact hsum.deriv
  rw [largeSpeedTrunc_apply, hderiv, Finset.sum_mul]
  have hprod :
      (∑ m ∈ Finset.Icc 1 N,
        (c⁻¹ ^ (2 * m - 1) * largeSpeedCoeff F m u) *
          ∑ j ∈ Finset.Icc 1 N, c⁻¹ ^ (2 * j - 1) * deriv (largeSpeedCoeff F j) u) =
      ∑ m ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        c⁻¹ ^ ((2 * m - 1) + (2 * j - 1)) *
          (largeSpeedCoeff F m u * deriv (largeSpeedCoeff F j) u) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
    ring
  rw [hprod]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hlin : c * (∑ k ∈ Finset.Icc 1 (M + 1), c⁻¹ ^ (2 * k - 1) * largeSpeedCoeff F k u) + F u =
      ∑ r ∈ Finset.Icc 2 (M + 1), c⁻¹ ^ (2 * r - 2) * largeSpeedCoeff F r u := by
    have hsplit : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [largeSpeedCoeff_one]
    rw [show 2 * 1 - 1 = 1 by norm_num, pow_one]
    have hcancel : c * (c⁻¹ * -F u) + F u = 0 := by
      calc c * (c⁻¹ * -F u) + F u = -(c * c⁻¹) * F u + F u := by ring
        _ = -1 * F u + F u := by rw [mul_inv_cancel₀ hc]
        _ = 0 := by ring
    rw [mul_add]
    have hreassoc : c * (c⁻¹ * -F u) +
        c * ∑ x ∈ Finset.Icc 2 (M + 1), c⁻¹ ^ (2 * x - 1) * largeSpeedCoeff F x u + F u =
        (c * (c⁻¹ * -F u) + F u) +
        c * ∑ x ∈ Finset.Icc 2 (M + 1), c⁻¹ ^ (2 * x - 1) * largeSpeedCoeff F x u := by ring
    rw [hreassoc, hcancel, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hexp : 2 * r - 1 = (2 * r - 2) + 1 := by omega
    rw [hexp, pow_succ']
    calc c * (c⁻¹ * c⁻¹ ^ (2 * r - 2) * largeSpeedCoeff F r u)
        = (c * c⁻¹) * c⁻¹ ^ (2 * r - 2) * largeSpeedCoeff F r u := by ring
      _ = c⁻¹ ^ (2 * r - 2) * largeSpeedCoeff F r u := by rw [mul_inv_cancel₀ hc, one_mul]
  rw [add_assoc, hlin]
  have hsplit_pairs :
      (∑ m ∈ Finset.Icc 1 (M + 1), ∑ j ∈ Finset.Icc 1 (M + 1),
        c⁻¹ ^ ((2 * m - 1) + (2 * j - 1)) *
          (largeSpeedCoeff F m u * deriv (largeSpeedCoeff F j) u)) =
      (∑ m ∈ Finset.Icc 1 (M + 1), ∑ j ∈ Finset.Icc 1 (M + 1),
        if m + j ≤ M + 1 then
          c⁻¹ ^ ((2 * m - 1) + (2 * j - 1)) *
            (largeSpeedCoeff F m u * deriv (largeSpeedCoeff F j) u)
        else 0) +
      (∑ m ∈ Finset.Icc 1 (M + 1), ∑ j ∈ Finset.Icc 1 (M + 1),
        if M + 1 + 1 ≤ m + j then
          c⁻¹ ^ ((2 * m - 1) + (2 * j - 1)) *
            (largeSpeedCoeff F m u * deriv (largeSpeedCoeff F j) u)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : m + j ≤ M + 1
    · have h' : ¬ M + 1 + 1 ≤ m + j := by omega
      simp [h, h']
    · have h' : M + 1 + 1 ≤ m + j := by omega
      simp [h, h']
  rw [hsplit_pairs]
  suffices hcancel_low :
      (∑ m ∈ Finset.Icc 1 (M + 1), ∑ j ∈ Finset.Icc 1 (M + 1),
        if m + j ≤ M + 1 then
          c⁻¹ ^ ((2 * m - 1) + (2 * j - 1)) *
            (largeSpeedCoeff F m u * deriv (largeSpeedCoeff F j) u)
        else 0) +
      (∑ r ∈ Finset.Icc 2 (M + 1), c⁻¹ ^ (2 * r - 2) * largeSpeedCoeff F r u) = 0 by
    linear_combination hcancel_low
  have hfiber :
      (∑ m ∈ Finset.Icc 1 (M + 1), ∑ j ∈ Finset.Icc 1 (M + 1),
        if m + j ≤ M + 1 then
          c⁻¹ ^ ((2 * m - 1) + (2 * j - 1)) *
            (largeSpeedCoeff F m u * deriv (largeSpeedCoeff F j) u)
        else 0) =
      ∑ r ∈ Finset.Icc 2 (M + 1), c⁻¹ ^ (2 * r - 2) *
        ∑ m ∈ Finset.Icc 1 (r - 1),
          largeSpeedCoeff F m u * deriv (largeSpeedCoeff F (r - m)) u := by
    rw [← Finset.sum_product']
    let fkey : ℕ × ℕ → ℕ := fun p ↦ if p.1 + p.2 ≤ M + 1 then p.1 + p.2 else 0
    have hmaps : ∀ p ∈ Finset.Icc 1 (M + 1) ×ˢ Finset.Icc 1 (M + 1),
        fkey p ∈ insert 0 (Finset.Icc 2 (M + 1)) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_insert, Finset.mem_Icc, fkey]
      split_ifs with hle
      · right; omega
      · left; rfl
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.Icc 1 (M + 1) ×ˢ Finset.Icc 1 (M + 1))
      (t := insert 0 (Finset.Icc 2 (M + 1))) (g := fkey)
      (f := fun p : ℕ × ℕ ↦
        if p.1 + p.2 ≤ M + 1 then
          c⁻¹ ^ ((2 * p.1 - 1) + (2 * p.2 - 1)) *
            (largeSpeedCoeff F p.1 u * deriv (largeSpeedCoeff F p.2) u)
        else 0)
      hmaps
    rw [← hfib, Finset.sum_insert (by simp)]
    have hzero_fiber :
        (∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ fkey p = 0)
            (Finset.Icc 1 (M + 1) ×ˢ Finset.Icc 1 (M + 1)),
          if p.1 + p.2 ≤ M + 1 then
            c⁻¹ ^ ((2 * p.1 - 1) + (2 * p.2 - 1)) *
              (largeSpeedCoeff F p.1 u * deriv (largeSpeedCoeff F p.2) u)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, fkey] at hp
      split_ifs at hp ⊢ with hle
      · omega
      · rfl
    rw [hzero_fiber, zero_add]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, fkey] at hp ⊢
      split_ifs at hp with hle
      · omega
      · omega
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, fkey]
        at hp₁ hp₂
      split_ifs at hp₁ hp₂ with h₁ h₂
      · ext <;> omega
      · omega
      · omega
      · omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨(m, r - m), ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, fkey]
      have hsum : m + (r - m) = r := by omega
      rw [hsum]
      simp only [hr.2, ↓reduceIte, and_true]
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, fkey] at hp
      split_ifs at hp ⊢ with hle
      · have hexp_eq : (2 * p.1 - 1) + (2 * p.2 - 1) = 2 * r - 2 := by omega
        rw [hexp_eq, ← hp.2, Nat.add_sub_cancel_left]
      · omega
  rw [hfiber, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr.1
  have hk_eq : 2 + k = k + 2 := by omega
  rw [hk_eq]
  rw [show k + 2 - 1 = k + 1 by omega]
  rw [largeSpeedCoeff_succ_succ]
  ring

/-- Explicit factored form of the repaired two-term odd-power truncation (`Eq. (61)`, `Eq. (62)`):
`p_2(u) = c⁻¹ (-F(u)) + c⁻³ (-F(u) F'(u)) = -(c⁻¹ * F(u)) * (1 + c⁻² F'(u))`, correcting the
unamended `1 + c⁻¹ F'(u)` factor in line 545. -/
theorem largeSpeedTrunc_two (F : ℝ → ℝ) (c u : ℝ) :
    largeSpeedTrunc F 2 c u = -(c⁻¹ * F u) * (1 + c⁻¹ ^ 2 * deriv F u) := by
  have h12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [largeSpeedTrunc_apply, h12, Finset.sum_pair (by decide),
    largeSpeedCoeff_one, largeSpeedCoeff_two]
  norm_num
  ring

/-- Paper's literal second-order implicit quadrature expression `Eq. (65)`:
`-(∫_{u₀}^u ds / F(s)) + c⁻¹ * log |F(u)|`.
Note: retains the paper's `c⁻¹` factor inherited from the unamended `c^{-k}` series in
`Eq. (61)` (decoupled from `largeSpeedTrunc F 2`); see `largeSpeedQuadratureCorr` for the
consistent `O(1 / c^2)` quadrature. -/
noncomputable def largeSpeedQuadrature (F : ℝ → ℝ) (u₀ c u : ℝ) : ℝ :=
  -(∫ s in u₀..u, (F s)⁻¹) + c⁻¹ * Real.log |F u|

@[simp]
theorem largeSpeedQuadrature_apply (F : ℝ → ℝ) (u₀ c u : ℝ) :
    largeSpeedQuadrature F u₀ c u = -(∫ s in u₀..u, (F s)⁻¹) + c⁻¹ * Real.log |F u| := by
  unfold largeSpeedQuadrature
  rfl

/-- Differentiating the paper's literal `Eq. (65)` on `(a, b)` yields
`-(F u)⁻¹ + c⁻¹ * (deriv F u / F u)`, matching `Eq. (64)` (`dξ / c = (-1 / F + F' / (c F)) du`).
See `hasDerivAt_largeSpeedQuadratureCorr` for the `c⁻²` counterpart consistent with
`largeSpeedTrunc F 2`. -/
theorem hasDerivAt_largeSpeedQuadrature {F : ℝ → ℝ} {a b u₀ u c : ℝ}
    (hcont : ContinuousOn F (Set.Icc a b))
    (hne_int : ∀ s ∈ Set.Icc a b, F s ≠ 0)
    (hu₀ : u₀ ∈ Set.Icc a b)
    (hu : u ∈ Set.Ioo a b)
    (hdiff : DifferentiableAt ℝ F u) :
    HasDerivAt (largeSpeedQuadrature F u₀ c) (-(F u)⁻¹ + c⁻¹ * (deriv F u / F u)) u := by
  unfold largeSpeedQuadrature
  have hinv_cont : ContinuousOn (fun s ↦ (F s)⁻¹) (Set.Icc a b) :=
    ContinuousOn.inv₀ hcont hne_int
  have hab : a ≤ b := le_of_lt (lt_trans hu.1 hu.2)
  have hsub : Set.uIcc u₀ u ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans hu₀.1 h1, le_trans h2 (le_of_lt hu.2)⟩
    · exact ⟨le_trans (le_of_lt hu.1) h1, le_trans h2 hu₀.2⟩
  have hcont_at : ContinuousAt (fun s ↦ (F s)⁻¹) u :=
    hinv_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hsm : StronglyMeasurableAtFilter (fun s ↦ (F s)⁻¹) (𝓝 u) volume :=
    (hinv_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
  have h1 : HasDerivAt (fun x ↦ ∫ s in u₀..x, (F s)⁻¹) (F u)⁻¹ u :=
    intervalIntegral.integral_hasDerivAt_right
      ((hinv_cont.intervalIntegrable_of_Icc hab).mono_set hsub) hsm hcont_at
  have hFu_ne : F u ≠ 0 := hne_int u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hlog : HasDerivAt (fun x ↦ Real.log |F x|) (deriv F u / F u) u := by
    have hraw := (hdiff.hasDerivAt).log hFu_ne
    refine hraw.congr_of_eventuallyEq ?_
    filter_upwards with x
    exact Real.log_abs (F x)
  exact (h1.neg).add (hlog.const_mul c⁻¹)

/-- Paper's literal left-hand side `log ((1 - u) / u) + c⁻¹ * log (u * (1 - u))` of the implicit
relation `Eq. (67)` for the Fisher equation (inheriting `c⁻¹` from unamended `Eq. (61)`; see
`fisherImplicitLHSCorr` for the consistent `c⁻²` counterpart). -/
noncomputable def fisherImplicitLHS (c u : ℝ) : ℝ :=
  Real.log ((1 - u) / u) + c⁻¹ * Real.log (u * (1 - u))

@[simp]
theorem fisherImplicitLHS_apply (c u : ℝ) :
    fisherImplicitLHS c u = Real.log ((1 - u) / u) + c⁻¹ * Real.log (u * (1 - u)) := by
  unfold fisherImplicitLHS
  rfl

/-- Derivative of the paper's literal `fisherImplicitLHS c` on `(0, 1)` (`Eq. (67)`). -/
theorem hasDerivAt_fisherImplicitLHS {c u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fisherImplicitLHS c) (-(u * (1 - u))⁻¹ * (1 - c⁻¹ * (1 - 2 * u))) u := by
  unfold fisherImplicitLHS
  have h1u : 0 < 1 - u := by linarith
  have hsub1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have hq : HasDerivAt (fun x : ℝ ↦ (1 - x) / x) (-(u ^ 2)⁻¹) u := by
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
    have hraw := hsub1.fun_div hid (ne_of_gt hu0)
    have hval : ((-1 * u - (1 - u) * 1) / u ^ 2) = -(u ^ 2)⁻¹ := by
      field_simp
      ring
    rwa [hval] at hraw
  have hlog1 : HasDerivAt (fun x : ℝ ↦ Real.log ((1 - x) / x)) (-(u ^ 2)⁻¹ / ((1 - u) / u)) u :=
    hq.log (ne_of_gt (div_pos h1u hu0))
  have hp : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 * (1 - u) + u * (-1)) u :=
    (hasDerivAt_id u).mul hsub1
  have hlog2 : HasDerivAt (fun x : ℝ ↦ Real.log (x * (1 - x))) ((1 - 2 * u) / (u * (1 - u))) u := by
    have hraw := hp.log (ne_of_gt (mul_pos hu0 h1u))
    have hval : (1 * (1 - u) + u * (-1)) / (u * (1 - u)) = (1 - 2 * u) / (u * (1 - u)) := by ring
    rwa [hval] at hraw
  have hsum := hlog1.fun_add (hlog2.const_mul c⁻¹)
  have hfinal : -(u ^ 2)⁻¹ / ((1 - u) / u) + c⁻¹ * ((1 - 2 * u) / (u * (1 - u))) =
      -(u * (1 - u))⁻¹ * (1 - c⁻¹ * (1 - 2 * u)) := by
    field_simp
    ring
  rwa [hfinal] at hsum

/-- Paper's literal explicit two-term large-speed Fisher wave profile (Eq. (70), line 583):
`u(ξ) = (exp(ξ/c) + 1)⁻¹ + c⁻¹ * (exp(ξ/c) / (exp(ξ/c) + 1)^2) * log (...)`.
Note: retains the `c⁻¹` correction term inherited from unamended `Eq. (61)`; see
`fisherPerturbSolCorr` for the true `O(1 / c^2)` Fisher ODE expansion. -/
noncomputable def fisherPerturbSol (c ξ : ℝ) : ℝ :=
  let z := Real.exp (ξ / c)
  1 / (z + 1) + c⁻¹ * (z / (z + 1) ^ 2) * Real.log (z / (z + 1) ^ 2)

@[simp]
theorem fisherPerturbSol_apply (c ξ : ℝ) :
    fisherPerturbSol c ξ =
      1 / (Real.exp (ξ / c) + 1) +
        c⁻¹ * (Real.exp (ξ / c) / (Real.exp (ξ / c) + 1) ^ 2) *
          Real.log (Real.exp (ξ / c) / (Real.exp (ξ / c) + 1) ^ 2) := by
  unfold fisherPerturbSol
  rfl

/-- For fixed similarity coordinate `y = ξ / c` and `|c|` larger than
`|log (exp y / (exp y + 1)^2)|`, `fisherPerturbSol c (c * y)` lies strictly inside `(0, 1)`. -/
theorem fisherPerturbSol_mem_Ioo {c y : ℝ} (hc0 : c ≠ 0)
    (hc : |Real.log (Real.exp y / (Real.exp y + 1) ^ 2)| < |c|) :
    fisherPerturbSol c (c * y) ∈ Set.Ioo 0 1 := by
  rw [fisherPerturbSol_apply, mul_div_cancel_left₀ _ hc0]
  set z := Real.exp y
  have hz : 0 < z := Real.exp_pos y
  have hz1 : 0 < z + 1 := by linarith
  set w := z / (z + 1) ^ 2
  have hw_pos : 0 < w := div_pos hz (sq_pos_of_pos hz1)
  have hcorr : |c⁻¹ * w * Real.log w| < w := by
    rw [abs_mul, abs_mul, abs_of_pos hw_pos, abs_inv]
    calc |c|⁻¹ * w * |Real.log w|
        = w * (|Real.log w| / |c|) := by ring
      _ < w * 1 := by
        gcongr
        rw [div_lt_one (lt_of_le_of_lt (abs_nonneg _) hc)]
        exact hc
      _ = w := mul_one w
  have hw_eq1 : w = (1 / (z + 1)) * (z / (z + 1)) := by
    dsimp [w]
    field_simp
  have hw_lt1 : w < 1 / (z + 1) := by
    rw [hw_eq1]
    exact mul_lt_of_lt_one_right (one_div_pos.mpr hz1) ((div_lt_one hz1).mpr (by linarith))
  have hw_eq2 : w = (z / (z + 1)) * (1 / (z + 1)) := by
    dsimp [w]
    field_simp
  have hw_lt2 : w < z / (z + 1) := by
    rw [hw_eq2]
    exact mul_lt_of_lt_one_right (div_pos hz hz1) ((div_lt_one hz1).mpr (by linarith))
  have habs := abs_lt.mp hcorr
  constructor
  · linarith
  · have hsum : 1 / (z + 1) + z / (z + 1) = 1 := by field_simp; ring
    linarith

/-- Asymptotic residual of the paper's literal two-term Fisher wave profile (`Eq. (67)`,
`Eq. (70)`): along a fixed similarity coordinate `y = ξ / c`, the implicit residual
`fisherImplicitLHS c (fisherPerturbSol c (c * y)) - y` is `O(1 / c^2)` as `c → +∞`.
Note: both `fisherImplicitLHS` and `fisherPerturbSol` carry the paper's `c⁻¹` factor inherited
from unamended `Eq. (61)`, so `fisherPerturbSol` itself fails the true Fisher traveling-wave ODE
at order `O(1 / c)` (see `fisherPerturbSol_ode_order_one_counterexample` and
`fisherPerturbSolCorr_implicit_asymptotic`). -/
theorem fisherPerturbSol_implicit_asymptotic (y : ℝ) :
    ∃ L : ℝ, Tendsto (fun c : ℝ ↦ c ^ 2 * (fisherImplicitLHS c (fisherPerturbSol c (c * y)) - y))
      atTop (𝓝 L) := by
  set z := Real.exp y
  have hz : 0 < z := Real.exp_pos y
  have hz1 : 0 < z + 1 := by linarith
  set u₀ : ℝ := 1 / (z + 1)
  have hu₀0 : 0 < u₀ := one_div_pos.mpr hz1
  have hu₀1 : u₀ < 1 := (div_lt_one hz1).mpr (by linarith)
  have h1u₀ : 1 - u₀ = z / (z + 1) := by dsimp [u₀]; field_simp; ring
  set w : ℝ := z / (z + 1) ^ 2
  have hprod : u₀ * (1 - u₀) = w := by rw [h1u₀]; dsimp [u₀, w]; field_simp
  set u₁ : ℝ := w * Real.log w
  let g : ℝ → ℝ := fun ε ↦
    Real.log ((1 - (u₀ + ε * u₁)) / (u₀ + ε * u₁)) +
      ε * Real.log ((u₀ + ε * u₁) * (1 - (u₀ + ε * u₁))) - y
  have hg0 : g 0 = 0 := by
    simp only [g, zero_mul, add_zero, h1u₀]
    have hdiv : (z / (z + 1)) / u₀ = z := by dsimp [u₀]; field_simp
    rw [hdiv, Real.log_exp]
    ring
  have hlin_pt : HasDerivAt (fun ε ↦ u₀ + ε * u₁) u₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u₁).const_add u₀
  have hlog_pt : HasDerivAt (fun x ↦ Real.log ((1 - x) / x)) (-(u₀ * (1 - u₀))⁻¹) u₀ := by
    have hsub1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u₀ := by
      simpa using (hasDerivAt_id u₀).const_sub (1 : ℝ)
    have hq : HasDerivAt (fun x : ℝ ↦ (1 - x) / x) (-(u₀ ^ 2)⁻¹) u₀ := by
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u₀ := hasDerivAt_id u₀
      have hraw := hsub1.fun_div hid (ne_of_gt hu₀0)
      have hval : (-1 * u₀ - (1 - u₀) * 1) / u₀ ^ 2 = -(u₀ ^ 2)⁻¹ := by field_simp; ring
      rwa [hval] at hraw
    have hraw2 := hq.log (ne_of_gt (div_pos (by linarith) hu₀0))
    have hval2 : -(u₀ ^ 2)⁻¹ / ((1 - u₀) / u₀) = -(u₀ * (1 - u₀))⁻¹ := by field_simp
    rwa [hval2] at hraw2
  have hterm1 : HasDerivAt (fun ε ↦ Real.log ((1 - (u₀ + ε * u₁)) / (u₀ + ε * u₁)))
      (-(u₀ * (1 - u₀))⁻¹ * u₁) 0 := by
    have hpt : u₀ + 0 * u₁ = u₀ := by ring
    have hlog_pt' : HasDerivAt (fun x ↦ Real.log ((1 - x) / x))
        (-(u₀ * (1 - u₀))⁻¹) (u₀ + 0 * u₁) := by
      rwa [hpt]
    exact hlog_pt'.comp 0 hlin_pt
  have hlog2_diff : DifferentiableAt ℝ
      (fun ε ↦ Real.log ((u₀ + ε * u₁) * (1 - (u₀ + ε * u₁)))) 0 := by
    refine DifferentiableAt.log ?_ ?_
    · fun_prop
    · simp only [zero_mul, add_zero, hprod]
      exact ne_of_gt (div_pos hz (sq_pos_of_pos hz1))
  have hterm2 : HasDerivAt (fun ε ↦ ε * Real.log ((u₀ + ε * u₁) * (1 - (u₀ + ε * u₁))))
      (Real.log (u₀ * (1 - u₀))) 0 := by
    have hraw := (hasDerivAt_id (0 : ℝ)).fun_mul hlog2_diff.hasDerivAt
    simpa using hraw
  have hg_deriv : HasDerivAt g 0 0 := by
    have hsum := (hterm1.fun_add hterm2).sub_const y
    have hval : -(u₀ * (1 - u₀))⁻¹ * u₁ + Real.log (u₀ * (1 - u₀)) = 0 := by
      rw [hprod]
      have hw_ne : w ≠ 0 := ne_of_gt (div_pos hz (sq_pos_of_pos hz1))
      dsimp [u₁]
      field_simp [hw_ne]
      ring
    change HasDerivAt (fun x ↦ Real.log ((1 - (u₀ + x * u₁)) / (u₀ + x * u₁)) +
        x * Real.log ((u₀ + x * u₁) * (1 - (u₀ + x * u₁))) - y)
      (-(u₀ * (1 - u₀))⁻¹ * u₁ + Real.log (u₀ * (1 - u₀))) 0 at hsum
    rwa [hval] at hsum
  have hg_c2 : ContDiffAt ℝ 2 g 0 := by
    have hpos1 : (1 - (u₀ + 0 * u₁)) / (u₀ + 0 * u₁) ≠ 0 := by
      simp only [zero_mul, add_zero]
      exact ne_of_gt (div_pos (by linarith) hu₀0)
    have hpos2 : (u₀ + 0 * u₁) * (1 - (u₀ + 0 * u₁)) ≠ 0 := by
      simp only [zero_mul, add_zero, hprod]
      exact ne_of_gt (div_pos hz (sq_pos_of_pos hz1))
    have h1 : ContDiffAt ℝ 2 (fun ε ↦ Real.log ((1 - (u₀ + ε * u₁)) / (u₀ + ε * u₁))) 0 := by
      refine ContDiffAt.log ?_ hpos1
      refine ContDiffAt.div ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · simp only [zero_mul, add_zero]; exact ne_of_gt hu₀0
    have h2 : ContDiffAt ℝ 2 (fun ε ↦ ε * Real.log ((u₀ + ε * u₁) * (1 - (u₀ + ε * u₁)))) 0 := by
      refine contDiffAt_id.mul (ContDiffAt.log ?_ hpos2)
      fun_prop
    exact (h1.add h2).sub contDiffAt_const
  obtain ⟨U, hU_mem, _, hU_c2⟩ := hg_c2.contDiffWithinAt.contDiffOn (m := 2) le_rfl (by decide)
  rw [insert_eq_of_mem (mem_univ (0 : ℝ))] at hU_mem
  have hU_nhds : U ∈ 𝓝 (0 : ℝ) := by simpa using hU_mem
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hg_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 g ε := by
    filter_upwards [Metric.ball_mem_nhds 0 hr_pos] with ε hε
    exact hU_c2.contDiffAt (mem_of_superset (Metric.isOpen_ball.mem_nhds hε) hr_sub)
  have hdiff_g : ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasDerivAt g (deriv g ε) ε := by
    filter_upwards [nhdsWithin_le_nhds hg_ev] with ε hε
    exact (hε.differentiableAt (by decide)).hasDerivAt
  have hdiff_dg : DifferentiableAt ℝ (deriv g) 0 := by
    have h1 : ContDiffAt ℝ 1 (deriv g) 0 := by
      have hU_on : ContDiffOn ℝ 2 g (Metric.ball 0 r) := hU_c2.mono hr_sub
      have hderiv_on : ContDiffOn ℝ 1 (deriv g) (Metric.ball 0 r) :=
        hU_on.deriv_of_isOpen Metric.isOpen_ball (by decide)
      exact hderiv_on.contDiffAt (Metric.ball_mem_nhds 0 hr_pos)
    exact h1.differentiableAt (by decide)
  have hlhop2 : Tendsto (fun ε : ℝ ↦ deriv g ε / (2 * ε)) (𝓝[>] 0)
      (𝓝 (deriv (deriv g) 0 / 2)) := by
    have hslope := hdiff_dg.hasDerivAt.tendsto_slope_zero_right
    have hgd0 : deriv g 0 = 0 := hg_deriv.deriv
    have hdiv2 := hslope.div_const (2 : ℝ)
    refine hdiv2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_Ioi] at hε
    simp only [smul_eq_mul, hgd0, sub_zero, zero_add]
    field_simp [ne_of_gt hε]
  have hlhop1 : Tendsto (fun ε : ℝ ↦ g ε / ε ^ 2) (𝓝[>] 0) (𝓝 (deriv (deriv g) 0 / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT hdiff_g ?_ ?_ ?_ ?_ hlhop2
    · filter_upwards [self_mem_nhdsWithin] with ε _
      simpa using hasDerivAt_pow 2 ε
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_Ioi] at hε
      linarith
    · have hcont : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
        hg_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hg0] at hcont
    · have hcont : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
        (continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hcont
  refine ⟨deriv (deriv g) 0 / 2, ?_⟩
  have hcomp := hlhop1.comp tendsto_inv_atTop_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have hc0 : c ≠ 0 := ne_of_gt hc
  simp only [Function.comp_apply, inv_pow, div_inv_eq_mul]
  have hmatch : g c⁻¹ = fisherImplicitLHS c (fisherPerturbSol c (c * y)) - y := by
    simp only [g, fisherImplicitLHS_apply, fisherPerturbSol_apply,
      mul_div_cancel_left₀ _ hc0, u₀, u₁, w, z]
    ring_nf
  rw [hmatch]
  exact mul_comm _ _

/-! ### Repaired `O(1 / c^2)` quadrature, Fisher profile, and ODE residual -/

/-- Repaired second-order implicit quadrature expression consistent with the odd-power two-term
truncation `largeSpeedTrunc F 2`: `-(∫_{u₀}^u ds / F(s)) + c⁻² * log |F(u)|`. -/
noncomputable def largeSpeedQuadratureCorr (F : ℝ → ℝ) (u₀ c u : ℝ) : ℝ :=
  -(∫ s in u₀..u, (F s)⁻¹) + c⁻¹ ^ 2 * Real.log |F u|

@[simp]
theorem largeSpeedQuadratureCorr_apply (F : ℝ → ℝ) (u₀ c u : ℝ) :
    largeSpeedQuadratureCorr F u₀ c u = -(∫ s in u₀..u, (F s)⁻¹) + c⁻¹ ^ 2 * Real.log |F u| := by
  unfold largeSpeedQuadratureCorr
  rfl

theorem largeSpeedQuadratureCorr_eq (F : ℝ → ℝ) (u₀ c u : ℝ) :
    largeSpeedQuadratureCorr F u₀ c u = largeSpeedQuadrature F u₀ (c ^ 2) u := by
  simp only [largeSpeedQuadratureCorr_apply, largeSpeedQuadrature_apply, inv_pow]

/-- Differentiating `largeSpeedQuadratureCorr` on `(a, b)` yields
`-(F u)⁻¹ + c⁻² * (deriv F u / F u)`, consistent with inverting `largeSpeedTrunc F 2`. -/
theorem hasDerivAt_largeSpeedQuadratureCorr {F : ℝ → ℝ} {a b u₀ u c : ℝ}
    (hcont : ContinuousOn F (Set.Icc a b))
    (hne_int : ∀ s ∈ Set.Icc a b, F s ≠ 0)
    (hu₀ : u₀ ∈ Set.Icc a b)
    (hu : u ∈ Set.Ioo a b)
    (hdiff : DifferentiableAt ℝ F u) :
    HasDerivAt (largeSpeedQuadratureCorr F u₀ c)
      (-(F u)⁻¹ + c⁻¹ ^ 2 * (deriv F u / F u)) u := by
  have hfun : largeSpeedQuadratureCorr F u₀ c = largeSpeedQuadrature F u₀ (c ^ 2) := by
    ext x
    exact largeSpeedQuadratureCorr_eq F u₀ c x
  rw [hfun]
  simpa only [inv_pow] using hasDerivAt_largeSpeedQuadrature hcont hne_int hu₀ hu hdiff

/-- Pairing `c * deriv (largeSpeedQuadratureCorr F u₀ c) u` (`dξ / du`) with the repaired
two-term odd-power phase `largeSpeedTrunc F 2 c u` (`du / dξ`) cancels all terms through
`O(c⁻²)`, leaving only `1 - c⁻⁴ F'(u)^2` (whereas the paper's `c⁻¹` quadrature leaves an
uncanceled `O(c⁻¹)` mismatch). -/
theorem largeSpeedQuadratureCorr_deriv_mul_trunc {F : ℝ → ℝ} {a b u₀ u c : ℝ}
    (hcont : ContinuousOn F (Set.Icc a b))
    (hne_int : ∀ s ∈ Set.Icc a b, F s ≠ 0)
    (hu₀ : u₀ ∈ Set.Icc a b)
    (hu : u ∈ Set.Ioo a b)
    (hdiff : DifferentiableAt ℝ F u) (hc : c ≠ 0) :
    c * deriv (largeSpeedQuadratureCorr F u₀ c) u * largeSpeedTrunc F 2 c u =
      1 - c⁻¹ ^ 4 * deriv F u ^ 2 := by
  rw [(hasDerivAt_largeSpeedQuadratureCorr hcont hne_int hu₀ hu hdiff).deriv,
    largeSpeedTrunc_two]
  have hFu_ne : F u ≠ 0 := hne_int u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  field_simp [hc, hFu_ne]
  ring

/-- Repaired Fisher second-order implicit left-hand side consistent with `largeSpeedTrunc F 2`:
`log ((1 - u) / u) + c⁻² * log (u * (1 - u))`. -/
noncomputable def fisherImplicitLHSCorr (c u : ℝ) : ℝ :=
  Real.log ((1 - u) / u) + c⁻¹ ^ 2 * Real.log (u * (1 - u))

@[simp]
theorem fisherImplicitLHSCorr_apply (c u : ℝ) :
    fisherImplicitLHSCorr c u = Real.log ((1 - u) / u) + c⁻¹ ^ 2 * Real.log (u * (1 - u)) := by
  unfold fisherImplicitLHSCorr
  rfl

theorem fisherImplicitLHSCorr_eq (c u : ℝ) :
    fisherImplicitLHSCorr c u = fisherImplicitLHS (c ^ 2) u := by
  simp only [fisherImplicitLHSCorr_apply, fisherImplicitLHS_apply, inv_pow]

/-- Derivative of `fisherImplicitLHSCorr c` on `(0, 1)`. -/
theorem hasDerivAt_fisherImplicitLHSCorr {c u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fisherImplicitLHSCorr c)
      (-(u * (1 - u))⁻¹ * (1 - c⁻¹ ^ 2 * (1 - 2 * u))) u := by
  have hfun : fisherImplicitLHSCorr c = fisherImplicitLHS (c ^ 2) := by
    ext x
    exact fisherImplicitLHSCorr_eq c x
  rw [hfun]
  simpa only [inv_pow] using hasDerivAt_fisherImplicitLHS hu0 hu1

/-- Repaired explicit two-term large-speed Fisher wave profile at the true `O(1 / c^2)` order:
`u(ξ) = (exp(ξ/c) + 1)⁻¹ + c⁻² * (exp(ξ/c) / (exp(ξ/c) + 1)^2) * log (...)`. -/
noncomputable def fisherPerturbSolCorr (c ξ : ℝ) : ℝ :=
  let z := Real.exp (ξ / c)
  1 / (z + 1) + c⁻¹ ^ 2 * (z / (z + 1) ^ 2) * Real.log (z / (z + 1) ^ 2)

@[simp]
theorem fisherPerturbSolCorr_apply (c ξ : ℝ) :
    fisherPerturbSolCorr c ξ =
      1 / (Real.exp (ξ / c) + 1) +
        c⁻¹ ^ 2 * (Real.exp (ξ / c) / (Real.exp (ξ / c) + 1) ^ 2) *
          Real.log (Real.exp (ξ / c) / (Real.exp (ξ / c) + 1) ^ 2) := by
  unfold fisherPerturbSolCorr
  rfl

/-- Along a fixed similarity coordinate `ξ = c * y`, `fisherPerturbSolCorr c (c * y)` agrees
with `fisherPerturbSol (c ^ 2) (c ^ 2 * y)`. -/
theorem fisherPerturbSolCorr_eq_sq (c y : ℝ) (hc0 : c ≠ 0) :
    fisherPerturbSolCorr c (c * y) = fisherPerturbSol (c ^ 2) (c ^ 2 * y) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  simp only [fisherPerturbSolCorr_apply, fisherPerturbSol_apply,
    mul_div_cancel_left₀ _ hc0, mul_div_cancel_left₀ _ hc2, inv_pow]

/-- For fixed similarity coordinate `y = ξ / c` and `c ^ 2` larger than
`|log (exp y / (exp y + 1)^2)|`, `fisherPerturbSolCorr c (c * y)` lies strictly inside `(0, 1)`. -/
theorem fisherPerturbSolCorr_mem_Ioo {c y : ℝ} (hc0 : c ≠ 0)
    (hc : |Real.log (Real.exp y / (Real.exp y + 1) ^ 2)| < c ^ 2) :
    fisherPerturbSolCorr c (c * y) ∈ Set.Ioo 0 1 := by
  rw [fisherPerturbSolCorr_eq_sq c y hc0]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hsq : |Real.log (Real.exp y / (Real.exp y + 1) ^ 2)| < |c ^ 2| := by
    rwa [abs_of_nonneg (sq_nonneg c)]
  exact fisherPerturbSol_mem_Ioo hc2 hsq

/-- Implicit asymptotic residual of the repaired `O(1 / c^2)` Fisher wave profile:
along a fixed similarity coordinate `y = ξ / c`, the implicit residual
`fisherImplicitLHSCorr c (fisherPerturbSolCorr c (c * y)) - y` is `O(1 / c^4)` as `c → +∞`. -/
theorem fisherPerturbSolCorr_implicit_asymptotic (y : ℝ) :
    ∃ L : ℝ, Tendsto
      (fun c : ℝ ↦ c ^ 4 * (fisherImplicitLHSCorr c (fisherPerturbSolCorr c (c * y)) - y))
      atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := fisherPerturbSol_implicit_asymptotic y
  refine ⟨L, ?_⟩
  have hsq : Tendsto (fun c : ℝ ↦ c ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  refine (hL.comp hsq).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have hc0 : c ≠ 0 := ne_of_gt hc
  simp only [Function.comp_apply, fisherImplicitLHSCorr_eq, fisherPerturbSolCorr_eq_sq c y hc0]
  ring_nf

private noncomputable def fisherLeading (y : ℝ) : ℝ :=
  1 / (Real.exp y + 1)

private noncomputable def fisherWeight (y : ℝ) : ℝ :=
  Real.exp y / (Real.exp y + 1) ^ 2

private noncomputable def fisherCorrProfile (y : ℝ) : ℝ :=
  fisherWeight y * Real.log (fisherWeight y)

private noncomputable def fisherAnsatz (ε y : ℝ) : ℝ :=
  fisherLeading y + ε * fisherCorrProfile y

private lemma fisherWeight_pos (y : ℝ) : 0 < fisherWeight y := by
  unfold fisherWeight
  positivity

private lemma fisherLeading_mul_one_sub (y : ℝ) :
    fisherLeading y * (1 - fisherLeading y) = fisherWeight y := by
  unfold fisherLeading fisherWeight
  have hpos : Real.exp y + 1 ≠ 0 := ne_of_gt (by positivity)
  field_simp [hpos]
  ring

private lemma hasDerivAt_fisherLeading (y : ℝ) :
    HasDerivAt fisherLeading (-fisherWeight y) y := by
  have hfn : fisherLeading = fun x ↦ (Real.exp x + 1)⁻¹ := by
    ext x
    simp [fisherLeading]
  rw [hfn]
  have hpos : Real.exp y + 1 ≠ 0 := ne_of_gt (by positivity)
  have h := ((Real.hasDerivAt_exp y).add_const 1).inv hpos
  convert h using 1
  unfold fisherWeight
  ring

private lemma hasDerivAt_fisherWeight (y : ℝ) :
    HasDerivAt fisherWeight (-fisherWeight y * (1 - 2 * fisherLeading y)) y := by
  have hpos : (Real.exp y + 1) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hden : HasDerivAt (fun x ↦ (Real.exp x + 1) ^ 2)
      (2 * (Real.exp y + 1) ^ 1 * Real.exp y) y :=
    ((Real.hasDerivAt_exp y).add_const 1).pow 2
  have h := (Real.hasDerivAt_exp y).div hden hpos
  have hval :
      (Real.exp y * (Real.exp y + 1) ^ 2 - Real.exp y * (2 * (Real.exp y + 1) ^ 1 * Real.exp y)) /
          ((Real.exp y + 1) ^ 2) ^ 2 =
        -fisherWeight y * (1 - 2 * fisherLeading y) := by
    unfold fisherWeight fisherLeading
    have h1 : Real.exp y + 1 ≠ 0 := ne_of_gt (by positivity)
    field_simp [h1]
    ring
  rwa [hval] at h

private lemma hasDerivAt_fisherLeading_deriv (y : ℝ) :
    HasDerivAt (deriv fisherLeading) (fisherWeight y * (1 - 2 * fisherLeading y)) y := by
  have hfun : deriv fisherLeading = fun x ↦ -fisherWeight x := by
    ext x
    exact (hasDerivAt_fisherLeading x).deriv
  rw [hfun]
  have h := (hasDerivAt_fisherWeight y).neg
  convert h using 1
  ring

private lemma hasDerivAt_fisherCorrProfile (y : ℝ) :
    HasDerivAt fisherCorrProfile
      (-fisherWeight y * (1 - 2 * fisherLeading y) * (Real.log (fisherWeight y) + 1)) y := by
  have hw_ne : fisherWeight y ≠ 0 := ne_of_gt (fisherWeight_pos y)
  have h := (hasDerivAt_fisherWeight y).mul ((hasDerivAt_fisherWeight y).log hw_ne)
  have hval :
      (-fisherWeight y * (1 - 2 * fisherLeading y)) * Real.log (fisherWeight y) +
          fisherWeight y * ((-fisherWeight y * (1 - 2 * fisherLeading y)) / fisherWeight y) =
        -fisherWeight y * (1 - 2 * fisherLeading y) * (Real.log (fisherWeight y) + 1) := by
    field_simp [hw_ne]
    ring
  rwa [hval] at h

private lemma contDiff_fisherLeading : ContDiff ℝ 2 fisherLeading := by
  have hfn : fisherLeading = fun x ↦ 1 / (Real.exp x + 1) := rfl
  rw [hfn]
  exact contDiff_const.div (Real.contDiff_exp.add contDiff_const)
    (fun x ↦ ne_of_gt (by positivity))

private lemma contDiff_fisherWeight : ContDiff ℝ 2 fisherWeight := by
  have hfn : fisherWeight = fun x ↦ Real.exp x / (Real.exp x + 1) ^ 2 := rfl
  rw [hfn]
  exact Real.contDiff_exp.div ((Real.contDiff_exp.add contDiff_const).pow 2)
    (fun x ↦ ne_of_gt (by positivity))

private lemma contDiff_fisherCorrProfile : ContDiff ℝ 2 fisherCorrProfile := by
  have hfn : fisherCorrProfile = fun x ↦ fisherWeight x * Real.log (fisherWeight x) := rfl
  rw [hfn]
  exact contDiff_fisherWeight.mul
    (contDiff_fisherWeight.log (fun x ↦ ne_of_gt (fisherWeight_pos x)))

private lemma contDiff_fisherAnsatz (ε : ℝ) : ContDiff ℝ 2 (fisherAnsatz ε) :=
  contDiff_fisherLeading.add (contDiff_const.mul contDiff_fisherCorrProfile)

private lemma fisherAnsatz_scaled_derivs (ε c y : ℝ) (hc : c ≠ 0) :
    deriv (fun ξ ↦ fisherAnsatz ε (ξ / c)) (c * y) = c⁻¹ * deriv (fisherAnsatz ε) y ∧
      deriv (deriv (fun ξ ↦ fisherAnsatz ε (ξ / c))) (c * y) =
        c⁻¹ ^ 2 * deriv (deriv (fisherAnsatz ε)) y := by
  have hc2 : ContDiff ℝ 2 (fisherAnsatz ε) := contDiff_fisherAnsatz ε
  have hdiff1 : Differentiable ℝ (fisherAnsatz ε) := hc2.differentiable (by decide)
  have hc1 : ContDiff ℝ 1 (deriv (fisherAnsatz ε)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hc2).2.2
  have hdiff2 : Differentiable ℝ (deriv (fisherAnsatz ε)) := hc1.differentiable (by decide)
  have hfun1 : deriv (fun ξ ↦ fisherAnsatz ε (ξ / c)) =
      fun ξ ↦ c⁻¹ * deriv (fisherAnsatz ε) (ξ / c) := by
    ext ξ
    have hlin : HasDerivAt (fun x : ℝ ↦ x / c) c⁻¹ ξ := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id ξ).div_const c
    have hcomp : HasDerivAt (fun x : ℝ ↦ fisherAnsatz ε (x / c))
        (deriv (fisherAnsatz ε) (ξ / c) * c⁻¹) ξ := by
      simpa [Function.comp_def] using (hdiff1 (ξ / c)).hasDerivAt.comp ξ hlin
    rw [hcomp.deriv, mul_comm]
  have h1 : deriv (fun ξ ↦ fisherAnsatz ε (ξ / c)) (c * y) = c⁻¹ * deriv (fisherAnsatz ε) y := by
    rw [hfun1]
    dsimp only
    rw [mul_div_cancel_left₀ _ hc]
  have h2 : deriv (deriv (fun ξ ↦ fisherAnsatz ε (ξ / c))) (c * y) =
      c⁻¹ ^ 2 * deriv (deriv (fisherAnsatz ε)) y := by
    rw [hfun1]
    have hlin : HasDerivAt (fun x : ℝ ↦ x / c) c⁻¹ (c * y) := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id (c * y)).div_const c
    have hcomp : HasDerivAt (fun x : ℝ ↦ c⁻¹ * deriv (fisherAnsatz ε) (x / c))
        (c⁻¹ * (deriv (deriv (fisherAnsatz ε)) ((c * y) / c) * c⁻¹)) (c * y) := by
      simpa [Function.comp_def] using
        ((hdiff2 ((c * y) / c)).hasDerivAt.comp (c * y) hlin).const_mul c⁻¹
    rw [hcomp.deriv, mul_div_cancel_left₀ _ hc]
    ring
  exact ⟨h1, h2⟩

private lemma fisherAnsatz_deriv_eq (ε y : ℝ) :
    deriv (fisherAnsatz ε) y =
      -fisherWeight y +
        ε * (-fisherWeight y * (1 - 2 * fisherLeading y) * (Real.log (fisherWeight y) + 1)) := by
  have h := (hasDerivAt_fisherLeading y).add ((hasDerivAt_fisherCorrProfile y).const_mul ε)
  exact h.deriv

private lemma fisherAnsatz_deriv2_eq (ε y : ℝ) :
    deriv (deriv (fisherAnsatz ε)) y =
      fisherWeight y * (1 - 2 * fisherLeading y) + ε * deriv (deriv fisherCorrProfile) y := by
  have hd_lead : Differentiable ℝ fisherLeading :=
    contDiff_fisherLeading.differentiable (by decide)
  have hd_corr : Differentiable ℝ fisherCorrProfile :=
    contDiff_fisherCorrProfile.differentiable (by decide)
  have hfun : deriv (fisherAnsatz ε) =
      fun x ↦ deriv fisherLeading x + ε * deriv fisherCorrProfile x := by
    ext x
    have h := (hd_lead x).hasDerivAt.add ((hd_corr x).hasDerivAt.const_mul ε)
    exact h.deriv
  have hd2_corr : Differentiable ℝ (deriv fisherCorrProfile) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp contDiff_fisherCorrProfile).2.2.differentiable
      (by decide)
  rw [hfun]
  have h := (hasDerivAt_fisherLeading_deriv y).add ((hd2_corr y).hasDerivAt.const_mul ε)
  exact h.deriv

/-- True `O(1 / c^2)` Fisher traveling-wave ODE residual for the repaired profile
`fisherPerturbSolCorr`: along a fixed similarity coordinate `y = ξ / c`, the Fisher ODE residual
`u''(c y) + c u'(c y) + u(c y) (1 - u(c y))` is `O(1 / c^4)` (in fact equal to
`c⁻⁴ (U₂''(y) - U₂(y)^2)` for every `c ≠ 0`), so `c^4` times the residual converges to a finite
limit as `c → +∞`. -/
theorem fisherPerturbSolCorr_ode_asymptotic (y : ℝ) :
    ∃ L : ℝ, Tendsto
      (fun c : ℝ ↦ c ^ 4 *
        (deriv (deriv (fisherPerturbSolCorr c)) (c * y) +
          c * deriv (fisherPerturbSolCorr c) (c * y) +
          fisherPerturbSolCorr c (c * y) * (1 - fisherPerturbSolCorr c (c * y))))
      atTop (𝓝 L) := by
  refine ⟨deriv (deriv fisherCorrProfile) y - fisherCorrProfile y ^ 2, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hfun : fisherPerturbSolCorr c = fun ξ ↦ fisherAnsatz (c⁻¹ ^ 2) (ξ / c) := by
    ext ξ
    simp [fisherPerturbSolCorr_apply, fisherAnsatz, fisherLeading, fisherCorrProfile, fisherWeight]
    ring
  rw [hfun]
  obtain ⟨hd1, hd2⟩ := fisherAnsatz_scaled_derivs (c⁻¹ ^ 2) c y hc0
  dsimp only
  rw [hd1, hd2, mul_div_cancel_left₀ _ hc0, fisherAnsatz,
    fisherAnsatz_deriv_eq, fisherAnsatz_deriv2_eq]
  have hprod : fisherLeading y * (1 - fisherLeading y) = fisherWeight y :=
    fisherLeading_mul_one_sub y
  calc deriv (deriv fisherCorrProfile) y - fisherCorrProfile y ^ 2
      = c ^ 4 * (c⁻¹ ^ 2 * (fisherWeight y * (1 - 2 * fisherLeading y) +
            c⁻¹ ^ 2 * deriv (deriv fisherCorrProfile) y) +
          c * (c⁻¹ * (-fisherWeight y +
            c⁻¹ ^ 2 * (-fisherWeight y * (1 - 2 * fisherLeading y) *
              (Real.log (fisherWeight y) + 1)))) +
          ((fisherLeading y * (1 - fisherLeading y) -
            c⁻¹ ^ 2 * (fisherCorrProfile y * (2 * fisherLeading y - 1)) -
            c⁻¹ ^ 4 * fisherCorrProfile y ^ 2))) := by
        rw [hprod]
        dsimp only [fisherCorrProfile]
        field_simp [hc0]
        ring
    _ = c ^ 4 * (c⁻¹ ^ 2 * (fisherWeight y * (1 - 2 * fisherLeading y) +
            c⁻¹ ^ 2 * deriv (deriv fisherCorrProfile) y) +
          c * (c⁻¹ * (-fisherWeight y +
            c⁻¹ ^ 2 * (-fisherWeight y * (1 - 2 * fisherLeading y) *
              (Real.log (fisherWeight y) + 1)))) +
          (fisherLeading y + c⁻¹ ^ 2 * fisherCorrProfile y) *
            (1 - (fisherLeading y + c⁻¹ ^ 2 * fisherCorrProfile y))) := by
        ring

/-- Failure of the paper's unamended `c⁻¹` profile `fisherPerturbSol` (`Eq. (70)`) in the
Fisher traveling-wave ODE: at similarity coordinate `y = 1`, `c` times the Fisher ODE residual
`u''(c) + c u'(c) + u(c) (1 - u(c))` converges to a strictly nonzero limit `-U₀''(1) ≠ 0`,
demonstrating an uncanceled `O(1 / c)` error. -/
theorem fisherPerturbSol_ode_order_one_counterexample :
    ∃ L : ℝ, L ≠ 0 ∧ Tendsto
      (fun c : ℝ ↦ c *
        (deriv (deriv (fisherPerturbSol c)) (c * 1) +
          c * deriv (fisherPerturbSol c) (c * 1) +
          fisherPerturbSol c (c * 1) * (1 - fisherPerturbSol c (c * 1))))
      atTop (𝓝 L) := by
  let L : ℝ := -fisherWeight 1 * (1 - 2 * fisherLeading 1)
  have hL_ne : L ≠ 0 := by
    have hw : 0 < fisherWeight 1 := fisherWeight_pos 1
    have hexp : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hlead : 0 < 1 - 2 * fisherLeading 1 := by
      unfold fisherLeading
      have hpos : 0 < Real.exp 1 + 1 := by positivity
      rw [show 1 - 2 * (1 / (Real.exp 1 + 1)) = (Real.exp 1 - 1) / (Real.exp 1 + 1) by
        field_simp [ne_of_gt hpos]; ring]
      exact div_pos (by linarith) hpos
    dsimp [L]
    nlinarith
  refine ⟨L, hL_ne, ?_⟩
  have hinv1 : Tendsto (fun c : ℝ ↦ c⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun c : ℝ ↦ c⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using hinv1.pow 2
  have hlim : Tendsto
      (fun c : ℝ ↦ L +
        c⁻¹ * (fisherWeight 1 * (1 - 2 * fisherLeading 1) - fisherCorrProfile 1 ^ 2) +
        c⁻¹ ^ 2 * deriv (deriv fisherCorrProfile) 1)
      atTop (𝓝 (L + 0 * (fisherWeight 1 * (1 - 2 * fisherLeading 1) -
        fisherCorrProfile 1 ^ 2) + 0 * deriv (deriv fisherCorrProfile) 1)) :=
    (tendsto_const_nhds.add (hinv1.mul_const _)).add (hinv2.mul_const _)
  simp only [zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hfun : fisherPerturbSol c = fun ξ ↦ fisherAnsatz c⁻¹ (ξ / c) := by
    ext ξ
    simp [fisherPerturbSol_apply, fisherAnsatz, fisherLeading, fisherCorrProfile, fisherWeight]
    ring
  rw [hfun]
  obtain ⟨hd1, hd2⟩ := fisherAnsatz_scaled_derivs c⁻¹ c 1 hc0
  dsimp only
  rw [hd1, hd2, mul_div_cancel_left₀ _ hc0, fisherAnsatz,
    fisherAnsatz_deriv_eq, fisherAnsatz_deriv2_eq]
  have hprod : fisherLeading 1 * (1 - fisherLeading 1) = fisherWeight 1 :=
    fisherLeading_mul_one_sub 1
  dsimp [L]
  calc -fisherWeight 1 * (1 - 2 * fisherLeading 1) +
        c⁻¹ * (fisherWeight 1 * (1 - 2 * fisherLeading 1) - fisherCorrProfile 1 ^ 2) +
        c⁻¹ ^ 2 * deriv (deriv fisherCorrProfile) 1
      = c * (c⁻¹ ^ 2 * (fisherWeight 1 * (1 - 2 * fisherLeading 1) +
            c⁻¹ * deriv (deriv fisherCorrProfile) 1) +
          c * (c⁻¹ * (-fisherWeight 1 +
            c⁻¹ * (-fisherWeight 1 * (1 - 2 * fisherLeading 1) *
              (Real.log (fisherWeight 1) + 1)))) +
          (fisherLeading 1 * (1 - fisherLeading 1) +
            c⁻¹ * (fisherCorrProfile 1 * (1 - 2 * fisherLeading 1)) -
            c⁻¹ ^ 2 * fisherCorrProfile 1 ^ 2)) := by
        rw [hprod]
        dsimp only [fisherCorrProfile]
        field_simp [hc0]
        ring
    _ = c * (c⁻¹ ^ 2 * (fisherWeight 1 * (1 - 2 * fisherLeading 1) +
            c⁻¹ * deriv (deriv fisherCorrProfile) 1) +
          c * (c⁻¹ * (-fisherWeight 1 +
            c⁻¹ * (-fisherWeight 1 * (1 - 2 * fisherLeading 1) *
              (Real.log (fisherWeight 1) + 1)))) +
          (fisherLeading 1 + c⁻¹ * fisherCorrProfile 1) *
            (1 - (fisherLeading 1 + c⁻¹ * fisherCorrProfile 1))) := by
        ring

end

end Papers.arxiv_2410_12873
