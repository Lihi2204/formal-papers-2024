module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v2),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2403_02785.ModelAssumptions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Solutions and Benchmark Properties for Price-Formation Mean-Field Games

This module formalizes the exact analytical benchmark solutions, Legendre-Fenchel transforms,
Riccati ODE reductions, closed-form equilibrium prices, and semi-Lagrangian discrete price-update
specializations for the two numerical test cases in `arXiv:2403.02785v2`, proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2403_02785.ouSupply`, `Papers.arxiv_2403_02785.seasonalAvgSupply`:
  variation-of-constants solution $Q(t) = e^{-\xi t} q_0 + \int_0^t e^{-\xi(t-s)} \overline{Q}(s)
  \,ds$ to the linear mean-reverting supply ODE $\dot{Q}(t) = \overline{Q}(t) - \xi Q(t)$,
  $C^1$ regularity (`contDiff_one_ouSupply`), and `IsC1SupplyOn` verification for the seasonal
  forcing $\overline{Q}(t) = 5 \sin(3 \pi t)$ with $\xi = 4$, $q_0 = -1/2$
  (`isC1SupplyOn_seasonalOUSupply`).
* `Papers.arxiv_2403_02785.quadTradingCost`, `Papers.arxiv_2403_02785.quadPotential`,
  `Papers.arxiv_2403_02785.quadBenchmarkHamiltonian`,
  `Papers.arxiv_2403_02785.quadValueAnsatz`, `Papers.arxiv_2403_02785.quadBenchmarkDrift`,
  `Papers.arxiv_2403_02785.IsQuadRiccatiSolution`,
  `Papers.arxiv_2403_02785.quadBenchmarkPrice`: quadratic benchmark data, Legendre duality
  (`legendreHamiltonian_quadTradingCost`, `isLegendreMFGHamiltonian_quadBenchmark`), $1/c$
  scaling characterization (`deriv_quadBenchmarkHamiltonian_eq_self_iff`), equivalence between
  the Hamilton-Jacobi PDE for the quadratic ansatz and the Riccati ODE system
  (`quadValueAnsatz_hj_iff`), exact closed-form equilibrium price theorem
  (`quadBenchmarkPrice_eq_of_riccati_balance`), global non-degenerate Riccati-balance existence
  (`exists_quadRiccati_and_balance`), classical MFG solution verification for $\eta = 0$
  (`isClassicalMFGSolution_quadBenchmark_zero_eta`), and the explicit discrete price-update rule
  (`quad_discrete_price_update_iff`).
* `Papers.arxiv_2403_02785.realCbrt`, `Papers.arxiv_2403_02785.powerFourThirdsCost`,
  `Papers.arxiv_2403_02785.linearPotential`, `Papers.arxiv_2403_02785.affineTerminal`,
  `Papers.arxiv_2403_02785.quarticBenchmarkHamiltonian`,
  `Papers.arxiv_2403_02785.quarticBenchmarkPrice`,
  `Papers.arxiv_2403_02785.quarticBenchmarkValue`,
  `Papers.arxiv_2403_02785.quarticBenchmarkDensity`: real odd cube root, $4/3$-power trading
  cost ($C^1$ everywhere with singular second derivative at $0$), Young's inequality and Legendre
  duality (`legendreHamiltonian_powerFourThirdsCost`), full `IsClassicalMFGSolution` proof for the
  analytical solution triple (`isClassicalMFGSolution_quarticBenchmark`), and unique solvability of
  the implicit cubic discrete price-update equation (`existsUnique_quartic_discrete_price_update`).

## Source correspondence

* Section `\label{sec:numerical_results}`, `\eqref{eq:supply}`:
  `ouSupply`, `seasonalAvgSupply`, `ouSupply_zero`, `hasDerivAt_ouSupply`, `contDiff_one_ouSupply`,
  `isC1SupplyOn_seasonalOUSupply`.
* Section `\label{sec:numerical_results}`, Numerical Test 1, `\eqref{eq:MFG_quadratic}`,
  `\eqref{eq:balance_discretization}`:
  `quadTradingCost`, `quadPotential`, `quadBenchmarkHamiltonian`,
  `legendreHamiltonian_quadTradingCost`, `isLegendreMFGHamiltonian_quadBenchmark`,
  `deriv_quadBenchmarkHamiltonian_eq_self_iff`, `quadValueAnsatz`, `quadBenchmarkDrift`,
  `feedbackControl_quadValueAnsatz`, `IsQuadRiccatiSolution`, `quadValueAnsatz_hj_iff`,
  `quadBenchmarkPrice`, `quad_balance_iff_moment`, `quadBenchmarkPrice_eq_of_riccati_balance`,
  `exists_quadRiccati_and_balance`, `isClassicalMFGSolution_quadBenchmark_zero_eta`,
  `deriv_quadBenchmarkHamiltonian_one_update`, `quad_discrete_price_update_iff`.
* Section `\label{sec:numerical_results}`, Numerical Test 2:
  `realCbrt`, `powerFourThirdsCost`, `linearPotential`, `affineTerminal`,
  `quarticBenchmarkHamiltonian`, `hasDerivAt_powerFourThirdsCost`,
  `contDiff_one_powerFourThirdsCost`, `not_contDiff_two_powerFourThirdsCost`,
  `legendreHamiltonian_powerFourThirdsCost`, `quarticBenchmarkPrice`, `quarticBenchmarkValue`,
  `quarticBenchmarkDensity`, `isClassicalMFGSolution_quarticBenchmark`,
  `isClassicalMFGSolution_quarticBenchmark_seasonal`, `deriv_quarticBenchmarkHamiltonian_update`,
  `existsUnique_quartic_discrete_price_update`.

## Formalization Notes

* In `arXiv:2403.02785v2`, `\eqref{eq:MFG_quadratic}` (lines 1719 and 1721) writes the continuity
  equation and market-clearing balance without the factor $1/c$ induced by
  $D_p H(x, p) = p / c$ for $H(x, p) = |p|^2 / (2 c) - V(x)$ ($c > 0$), whereas the explicit
  price formula (line 1736) and transport drift $b(t, x) = -(1/c)(\varpi(t) + a_1(t) + 2 a_2(t) x)$
  (line 1740) retain the exact $1/c$ scaling. The displayed lines 1719 and 1721 agree with
  $D_p H(x, p)$ if and only if $c = 1$, which is the parameter value fixed in the numerical test on
  line 1746 (`deriv_quadBenchmarkHamiltonian_eq_self_iff`,
  `deriv_quadBenchmarkHamiltonian_one_ne_one`).
-/

@[expose] public section

namespace Papers.arxiv_2403_02785

private lemma hasDerivAt_of_eq {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (heq : a = b) :
    HasDerivAt f b x :=
  heq ▸ h

private lemma hasDerivAt_integral_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun u ↦ ∫ s in a..u, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-! ### Section 1: Seasonal Mean-Reverting Supply ODE -/

/-- Exact variation-of-constants solution
$Q(t) = e^{-\xi t} q_0 + \int_0^t e^{-\xi(t - s)} \overline{Q}(s)\,ds$ to the linear
mean-reverting supply differential equation $\dot{Q}(t) = \overline{Q}(t) - \xi Q(t)$ with initial
value $Q(0) = q_0$. -/
noncomputable def ouSupply (QBar : ℝ → ℝ) (ξ q₀ t : ℝ) : ℝ :=
  Real.exp (-ξ * t) * q₀ + ∫ s in (0 : ℝ)..t, Real.exp (-ξ * (t - s)) * QBar s
theorem ouSupply_def (QBar : ℝ → ℝ) (ξ q₀ : ℝ) :
    ouSupply QBar ξ q₀ =
      fun t ↦ Real.exp (-ξ * t) * q₀ + ∫ s in (0 : ℝ)..t, Real.exp (-ξ * (t - s)) * QBar s := rfl
theorem ouSupply_apply (QBar : ℝ → ℝ) (ξ q₀ t : ℝ) :
    ouSupply QBar ξ q₀ t =
      Real.exp (-ξ * t) * q₀ + ∫ s in (0 : ℝ)..t, Real.exp (-ξ * (t - s)) * QBar s := rfl

/-- Seasonal average supply forcing $\overline{Q}(t) = 5 \sin(3 \pi t)$. -/
noncomputable def seasonalAvgSupply (t : ℝ) : ℝ := 5 * Real.sin (3 * Real.pi * t)
theorem seasonalAvgSupply_def :
    seasonalAvgSupply = fun t : ℝ ↦ 5 * Real.sin (3 * Real.pi * t) := rfl
@[simp, grind =] theorem seasonalAvgSupply_apply (t : ℝ) :
    seasonalAvgSupply t = 5 * Real.sin (3 * Real.pi * t) := rfl

/-- Initial condition $Q(0) = q_0$ for `ouSupply`. -/
@[simp, grind =] theorem ouSupply_zero (QBar : ℝ → ℝ) (ξ q₀ : ℝ) :
    ouSupply QBar ξ q₀ 0 = q₀ := by
  simp [ouSupply_apply]

/-- Factored representation
$Q(t) = e^{-\xi t} \left(q_0 + \int_0^t e^{\xi s} \overline{Q}(s)\,ds\right)$ separating the
$t$-dependent exponential factor from the integral. -/
theorem ouSupply_eq_exp_mul (QBar : ℝ → ℝ) (ξ q₀ t : ℝ) :
    ouSupply QBar ξ q₀ t =
      Real.exp (-ξ * t) * (q₀ + ∫ s in (0 : ℝ)..t, Real.exp (ξ * s) * QBar s) := by
  rw [ouSupply_apply]
  have hcongr :
      (∫ s in (0 : ℝ)..t, Real.exp (-ξ * (t - s)) * QBar s) =
        ∫ s in (0 : ℝ)..t, Real.exp (-ξ * t) * (Real.exp (ξ * s) * QBar s) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show -ξ * (t - s) = -ξ * t + ξ * s by ring, Real.exp_add, mul_assoc]
  rw [hcongr, intervalIntegral.integral_const_mul, mul_add]

/-- Every `ouSupply` trajectory with continuous forcing `QBar` solves the linear mean-reverting ODE
$\dot{Q}(t) = \overline{Q}(t) - \xi Q(t)$ pointwise on $\mathbb{R}$. -/
theorem hasDerivAt_ouSupply {QBar : ℝ → ℝ} (hQ : Continuous QBar) (ξ q₀ t : ℝ) :
    HasDerivAt (ouSupply QBar ξ q₀) (QBar t - ξ * ouSupply QBar ξ q₀ t) t := by
  have hg_cont : Continuous (fun s : ℝ ↦ Real.exp (ξ * s) * QBar s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hQ
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-ξ * u)) (Real.exp (-ξ * t) * (-ξ)) t :=
    hasDerivAt_of_eq (((hasDerivAt_id t).const_mul (-ξ)).exp) (by simp only [id_eq]; ring)
  have hint :
      HasDerivAt (fun u : ℝ ↦ q₀ + ∫ s in (0 : ℝ)..u, Real.exp (ξ * s) * QBar s)
        (Real.exp (ξ * t) * QBar t) t :=
    hasDerivAt_of_eq ((hasDerivAt_integral_of_continuous hg_cont 0 t).const_add q₀) (by ring)
  have hprod : HasDerivAt
      (fun u ↦ Real.exp (-ξ * u) * (q₀ + ∫ s in (0 : ℝ)..u, Real.exp (ξ * s) * QBar s))
      (QBar t - ξ * ouSupply QBar ξ q₀ t) t := by
    refine hasDerivAt_of_eq (hexp.mul hint) ?_
    have hexp_cancel : Real.exp (-ξ * t) * Real.exp (ξ * t) = 1 := by
      rw [← Real.exp_add, show -ξ * t + ξ * t = 0 by ring, Real.exp_zero]
    rw [ouSupply_eq_exp_mul, ← mul_assoc (Real.exp (-ξ * t)) (Real.exp (ξ * t)), hexp_cancel,
      one_mul]
    ring
  exact hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall (ouSupply_eq_exp_mul QBar ξ q₀))

/-- Pointwise derivative identity `deriv (ouSupply QBar ξ q₀) t = QBar t - ξ * ouSupply QBar ξ q₀ t`
for continuous `QBar`. -/
theorem deriv_ouSupply {QBar : ℝ → ℝ} (hQ : Continuous QBar) (ξ q₀ t : ℝ) :
    deriv (ouSupply QBar ξ q₀) t = QBar t - ξ * ouSupply QBar ξ q₀ t :=
  (hasDerivAt_ouSupply hQ ξ q₀ t).deriv

/-- Global $C^1(\mathbb{R})$ smoothness of `ouSupply QBar ξ q₀` for continuous `QBar`. -/
theorem contDiff_one_ouSupply {QBar : ℝ → ℝ} (hQ : Continuous QBar) (ξ q₀ : ℝ) :
    ContDiff ℝ 1 (ouSupply QBar ξ q₀) := by
  have hdiff : Differentiable ℝ (ouSupply QBar ξ q₀) :=
    fun t ↦ (hasDerivAt_ouSupply hQ ξ q₀ t).differentiableAt
  rw [contDiff_one_iff_deriv]
  refine ⟨hdiff, ?_⟩
  rw [show deriv (ouSupply QBar ξ q₀) = fun t ↦ QBar t - ξ * ouSupply QBar ξ q₀ t from
    funext (deriv_ouSupply hQ ξ q₀)]
  exact hQ.sub (continuous_const.mul hdiff.continuous)

/-- For any continuous `QBar` and positive horizon `0 < T`, `ouSupply QBar ξ q₀` satisfies
`IsC1SupplyOn`. -/
theorem isC1SupplyOn_ouSupply {QBar : ℝ → ℝ} (hQ : Continuous QBar) (ξ q₀ : ℝ) {T : ℝ}
    (hT : 0 < T) : IsC1SupplyOn (ouSupply QBar ξ q₀) T :=
  isC1SupplyOn_iff.mpr ⟨hT, (contDiff_one_ouSupply hQ ξ q₀).contDiffOn⟩

/-- Continuity of the seasonal forcing `seasonalAvgSupply`. -/
theorem continuous_seasonalAvgSupply : Continuous seasonalAvgSupply := by
  rw [seasonalAvgSupply_def]; fun_prop

/-- Smoothness (`ContDiff ℝ ⊤`) of `seasonalAvgSupply`. -/
theorem contDiff_seasonalAvgSupply : ContDiff ℝ ⊤ seasonalAvgSupply := by
  rw [seasonalAvgSupply_def]; fun_prop

/-- The benchmark supply schedule `ouSupply seasonalAvgSupply 4 (-1 / 2)` with $\xi = 4$ and
$q_0 = -1/2$ satisfies `IsC1SupplyOn` on `[0, T]` for every `0 < T`. -/
theorem isC1SupplyOn_seasonalOUSupply {T : ℝ} (hT : 0 < T) :
    IsC1SupplyOn (ouSupply seasonalAvgSupply 4 (-1 / 2)) T :=
  isC1SupplyOn_ouSupply continuous_seasonalAvgSupply 4 (-1 / 2) hT

/-- The benchmark supply schedule `ouSupply seasonalAvgSupply 4 (-1 / 2)` has initial slope $2$ at
$t = 0$ and is therefore strictly non-constant on `[0, T]` for every `0 < T`. -/
theorem exists_ne_seasonalOUSupply_on_Icc {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Set.Icc 0 T,
      ouSupply seasonalAvgSupply 4 (-1 / 2) t ≠ ouSupply seasonalAvgSupply 4 (-1 / 2) 0 := by
  let Q := ouSupply seasonalAvgSupply 4 (-1 / 2)
  have hd : HasDerivAt Q 2 0 := by
    refine hasDerivAt_of_eq (hasDerivAt_ouSupply continuous_seasonalAvgSupply 4 (-1 / 2) 0) ?_
    rw [seasonalAvgSupply_apply, ouSupply_zero]; simp [Real.sin_zero]; norm_num
  have hlo := (hasDerivAt_iff_isLittleO.mp hd).def one_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hlo
  let t₀ : ℝ := min (T / 2) (δ / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hT) (half_pos hδ_pos)
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀_pos.le, (min_le_left _ _).trans (by linarith)⟩
  refine ⟨t₀, ht₀_Icc, fun heq ↦ ?_⟩
  have hdist : dist t₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hineq := hδ hdist
  change ‖ouSupply seasonalAvgSupply 4 (-1 / 2) t₀ - ouSupply seasonalAvgSupply 4 (-1 / 2) 0 -
    (t₀ - 0) • (2 : ℝ)‖ ≤ 1 * ‖t₀ - 0‖ at hineq
  rw [heq, sub_self, sub_zero, smul_eq_mul, zero_sub, norm_neg, Real.norm_eq_abs, one_mul,
    abs_mul, abs_of_pos ht₀_pos, abs_of_pos (zero_lt_two' ℝ), Real.norm_eq_abs,
    abs_of_pos ht₀_pos] at hineq
  linarith

/-! ### Section 2: Quadratic Benchmark, Riccati System, and Closed-Form Equilibrium Price -/

/-- Quadratic market-impact trading cost $l_0(\alpha) = \frac{c \alpha^2}{2}$. -/
noncomputable def quadTradingCost (c α : ℝ) : ℝ := c * α ^ 2 / 2
theorem quadTradingCost_def (c : ℝ) : quadTradingCost c = fun α : ℝ ↦ c * α ^ 2 / 2 := rfl
@[simp, grind =] theorem quadTradingCost_apply (c α : ℝ) :
    quadTradingCost c α = c * α ^ 2 / 2 := rfl

/-- Quadratic inventory-target potential $V(x) = \frac{\eta (x - \tau)^2}{2}$. -/
noncomputable def quadPotential (η τ x : ℝ) : ℝ := η * (x - τ) ^ 2 / 2
theorem quadPotential_def (η τ : ℝ) : quadPotential η τ = fun x : ℝ ↦ η * (x - τ) ^ 2 / 2 := rfl
@[simp, grind =] theorem quadPotential_apply (η τ x : ℝ) :
    quadPotential η τ x = η * (x - τ) ^ 2 / 2 := rfl

/-- Separable quadratic benchmark Hamiltonian
$H(x, p) = \frac{p^2}{2 c} - \frac{\eta (x - \tau)^2}{2}$. -/
noncomputable def quadBenchmarkHamiltonian (c η τ x p : ℝ) : ℝ :=
  p ^ 2 / (2 * c) - quadPotential η τ x
theorem quadBenchmarkHamiltonian_def (c η τ : ℝ) :
    quadBenchmarkHamiltonian c η τ = fun x p : ℝ ↦ p ^ 2 / (2 * c) - quadPotential η τ x := rfl
@[simp, grind =] theorem quadBenchmarkHamiltonian_apply (c η τ x p : ℝ) :
    quadBenchmarkHamiltonian c η τ x p = p ^ 2 / (2 * c) - quadPotential η τ x := rfl

/-- Pointwise derivative $\frac{d}{d\alpha}\left(\frac{c \alpha^2}{2}\right) = c \alpha$. -/
theorem hasDerivAt_quadTradingCost (c α : ℝ) :
    HasDerivAt (quadTradingCost c) (c * α) α :=
  hasDerivAt_of_eq (((hasDerivAt_pow 2 α).const_mul c).div_const 2) (by ring)

/-- Marginal quadratic trading cost `deriv (quadTradingCost c) α = c * α`. -/
theorem deriv_quadTradingCost (c α : ℝ) : deriv (quadTradingCost c) α = c * α :=
  (hasDerivAt_quadTradingCost c α).deriv

/-- Constant second derivative `iteratedDeriv 2 (quadTradingCost c) α = c`. -/
theorem iteratedDeriv_two_quadTradingCost (c α : ℝ) :
    iteratedDeriv 2 (quadTradingCost c) α = c := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (quadTradingCost c) = fun β ↦ c * β from funext (deriv_quadTradingCost c)]
  exact ((hasDerivAt_id α).const_mul c).deriv.trans (mul_one c)

/-- For `0 < c`, `quadTradingCost c` is $c$-uniformly convex of class $C^2(\mathbb{R})$. -/
theorem isUniformlyConvexCost_quadTradingCost {c : ℝ} (hc : 0 < c) :
    IsUniformlyConvexCost (quadTradingCost c) c := by
  rw [isUniformlyConvexCost_iff]
  refine ⟨by rw [quadTradingCost_def]; fun_prop, hc, fun α ↦ ?_⟩
  rw [iteratedDeriv_two_quadTradingCost]

/-- Inverse marginal cost $(l_0')^{-1}(q) = q / c$ for `quadTradingCost c` when `0 < c`. -/
theorem marginalCostInv_quadTradingCost {c : ℝ} (hc : 0 < c) (q : ℝ) :
    marginalCostInv (quadTradingCost c) q = q / c := by
  have hd : deriv (quadTradingCost c) (q / c) = q := by
    rw [deriv_quadTradingCost, mul_div_cancel₀ q hc.ne']
  simpa [hd] using (isUniformlyConvexCost_quadTradingCost hc).marginalCostInv_deriv (q / c)

/-- Exact Legendre-Fenchel transform identity for `quadTradingCost c` and `quadPotential η τ` when
`0 < c`. -/
theorem legendreHamiltonian_quadTradingCost {c : ℝ} (hc : 0 < c) (η τ x p : ℝ) :
    legendreHamiltonian (quadTradingCost c) (quadPotential η τ) x p =
      quadBenchmarkHamiltonian c η τ x p := by
  rw [(isUniformlyConvexCost_quadTradingCost hc).legendreHamiltonian_eq,
    marginalCostInv_quadTradingCost hc (-p), quadTradingCost_apply, quadBenchmarkHamiltonian_apply]
  field_simp [hc.ne']
  ring

/-- Pointwise $p$-derivative `HasDerivAt (quadBenchmarkHamiltonian c η τ x) (p / c) p`. -/
theorem hasDerivAt_quadBenchmarkHamiltonian_p (c η τ x p : ℝ) :
    HasDerivAt (quadBenchmarkHamiltonian c η τ x) (p / c) p := by
  refine hasDerivAt_of_eq (((hasDerivAt_pow 2 p).div_const (2 * c)).sub_const
    (quadPotential η τ x)) ?_
  rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_div_mul_left p c two_ne_zero]

/-- Momentum derivative $D_p H(x, p) = p / c$ for `quadBenchmarkHamiltonian`. -/
theorem deriv_quadBenchmarkHamiltonian_p (c η τ x p : ℝ) :
    deriv (quadBenchmarkHamiltonian c η τ x) p = p / c :=
  (hasDerivAt_quadBenchmarkHamiltonian_p c η τ x p).deriv

/-- For `0 < c` and `0 ≤ η`, `(quadTradingCost c, quadPotential η τ)` and
`quadBenchmarkHamiltonian c η τ` satisfy `IsLegendreMFGHamiltonian` with convexity modulus `c`. -/
theorem isLegendreMFGHamiltonian_quadBenchmark {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (τ : ℝ) :
    IsLegendreMFGHamiltonian (quadTradingCost c) (quadPotential η τ)
      (quadBenchmarkHamiltonian c η τ) c := by
  rw [isLegendreMFGHamiltonian_iff]
  refine ⟨isUniformlyConvexCost_quadTradingCost hc, ⟨0, ?_⟩,
    fun x p ↦ (legendreHamiltonian_quadTradingCost hc η τ x p).symm⟩
  rintro _ ⟨x, rfl⟩
  rw [quadPotential_apply]
  exact div_nonneg (mul_nonneg hη (sq_nonneg (x - τ))) zero_le_two

/-- For `0 < c`, `quadBenchmarkHamiltonian c η τ` satisfies `HasHamiltonianDerivBounds` with
strict-convexity lower bound `1 / (2 * c)` and third-derivative bound `1`. -/
theorem hasHamiltonianDerivBounds_quadBenchmark {c : ℝ} (hc : 0 < c) (η τ : ℝ) :
    HasHamiltonianDerivBounds (quadBenchmarkHamiltonian c η τ) (1 / (2 * c)) 1 := by
  rw [hasHamiltonianDerivBounds_iff]
  refine ⟨by positivity, zero_lt_one, fun x ↦ by rw [quadBenchmarkHamiltonian_def]; fun_prop,
    fun x p ↦ ?_⟩
  have hd2 : iteratedDeriv 2 (quadBenchmarkHamiltonian c η τ x) = fun _ : ℝ ↦ c⁻¹ := by
    ext q
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (quadBenchmarkHamiltonian c η τ x) = fun r ↦ r / c from
        funext (deriv_quadBenchmarkHamiltonian_p c η τ x)]
    exact ((hasDerivAt_id q).div_const c).deriv.trans (one_div c)
  have hd3 : iteratedDeriv 3 (quadBenchmarkHamiltonian c η τ x) p = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2, deriv_const]
  rw [hd2, hd3, abs_zero]
  refine ⟨?_, zero_lt_one⟩
  have hpos : 0 < c⁻¹ := inv_pos.mpr hc
  rw [show 1 / (2 * c) = c⁻¹ / 2 by ring]
  linarith

/-- For `0 < c`, the momentum derivative `deriv (quadBenchmarkHamiltonian c η τ x) p = p / c`
coincides with `p` for all `p : ℝ` if and only if `c = 1`. -/
theorem deriv_quadBenchmarkHamiltonian_eq_self_iff {c : ℝ} (hc : 0 < c) (η τ x : ℝ) :
    (∀ p : ℝ, deriv (quadBenchmarkHamiltonian c η τ x) p = p) ↔ c = 1 := by
  refine ⟨fun hall ↦ ?_, fun hc1 p ↦ by rw [deriv_quadBenchmarkHamiltonian_p, hc1, div_one]⟩
  have h1 := hall 1
  rw [deriv_quadBenchmarkHamiltonian_p, div_eq_iff hc.ne', one_mul] at h1
  exact h1.symm

/-- Whenever `0 < c` and `c ≠ 1`, `deriv (quadBenchmarkHamiltonian c η τ x) 1 ≠ 1`, witnessing that
omitting the `1 / c` factor alters the transport and balance flux away from `c = 1`. -/
theorem deriv_quadBenchmarkHamiltonian_one_ne_one {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1)
    (η τ x : ℝ) : deriv (quadBenchmarkHamiltonian c η τ x) 1 ≠ 1 := by
  rw [deriv_quadBenchmarkHamiltonian_p]
  intro heq
  apply hc1
  linarith [(div_eq_iff hc.ne').mp heq]

/-- Quadratic spatial ansatz $u(x, t) = a_0(t) + a_1(t) x + a_2(t) x^2$ on `ℝ × ℝ`. -/
def quadValueAnsatz (a₀ a₁ a₂ : ℝ → ℝ) (xt : ℝ × ℝ) : ℝ :=
  a₀ xt.2 + a₁ xt.2 * xt.1 + a₂ xt.2 * xt.1 ^ 2
theorem quadValueAnsatz_def (a₀ a₁ a₂ : ℝ → ℝ) :
    quadValueAnsatz a₀ a₁ a₂ = fun xt : ℝ × ℝ ↦ a₀ xt.2 + a₁ xt.2 * xt.1 + a₂ xt.2 * xt.1 ^ 2 :=
  rfl
@[simp, grind =] theorem quadValueAnsatz_apply (a₀ a₁ a₂ : ℝ → ℝ) (xt : ℝ × ℝ) :
    quadValueAnsatz a₀ a₁ a₂ xt = a₀ xt.2 + a₁ xt.2 * xt.1 + a₂ xt.2 * xt.1 ^ 2 := rfl

/-- Transport drift vector field $b(t, x) = -\frac{1}{c}(\varpi(t) + a_1(t) + 2 a_2(t) x)$
associated with `quadValueAnsatz`. -/
noncomputable def quadBenchmarkDrift (c : ℝ) (ϖ a₁ a₂ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  -(ϖ t + a₁ t + 2 * a₂ t * x) / c
theorem quadBenchmarkDrift_def (c : ℝ) (ϖ a₁ a₂ : ℝ → ℝ) :
    quadBenchmarkDrift c ϖ a₁ a₂ = fun t x : ℝ ↦ -(ϖ t + a₁ t + 2 * a₂ t * x) / c := rfl
@[simp, grind =] theorem quadBenchmarkDrift_apply (c : ℝ) (ϖ a₁ a₂ : ℝ → ℝ) (t x : ℝ) :
    quadBenchmarkDrift c ϖ a₁ a₂ t x = -(ϖ t + a₁ t + 2 * a₂ t * x) / c := rfl

/-- Spatial derivative $u_x(x, t) = a_1(t) + 2 a_2(t) x$ of `quadValueAnsatz`. -/
theorem hasDerivAt_quadValueAnsatz_x (a₀ a₁ a₂ : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ quadValueAnsatz a₀ a₁ a₂ (y, t)) (a₁ t + 2 * a₂ t * x) x :=
  hasDerivAt_of_eq
    (((hasDerivAt_const x (a₀ t)).add ((hasDerivAt_id x).const_mul (a₁ t))).add
      ((hasDerivAt_pow 2 x).const_mul (a₂ t)))
    (by simp; ring)

/-- Pointwise spatial derivative formula for `quadValueAnsatz`. -/
theorem deriv_quadValueAnsatz_x (a₀ a₁ a₂ : ℝ → ℝ) (x t : ℝ) :
    deriv (fun y ↦ quadValueAnsatz a₀ a₁ a₂ (y, t)) x = a₁ t + 2 * a₂ t * x :=
  (hasDerivAt_quadValueAnsatz_x a₀ a₁ a₂ x t).deriv

/-- Optimal feedback control `feedbackControl` for `quadBenchmarkHamiltonian` and `quadValueAnsatz`
coincides identically with `quadBenchmarkDrift`. -/
theorem feedbackControl_quadValueAnsatz (c η τ : ℝ) (ϖ a₀ a₁ a₂ : ℝ → ℝ) (x t : ℝ) :
    feedbackControl (quadBenchmarkHamiltonian c η τ) ϖ (quadValueAnsatz a₀ a₁ a₂) x t =
      quadBenchmarkDrift c ϖ a₁ a₂ t x := by
  rw [feedbackControl_apply, deriv_quadValueAnsatz_x, deriv_quadBenchmarkHamiltonian_p,
    quadBenchmarkDrift_apply, neg_div]
  ring_nf

/-- Time derivative $u_t(x, t) = a_0'(t) + a_1'(t) x + a_2'(t) x^2$ of `quadValueAnsatz` when
`a₀`, `a₁`, `a₂` are differentiable at `t`. -/
theorem deriv_quadValueAnsatz_t {a₀ a₁ a₂ : ℝ → ℝ} {t : ℝ}
    (ha₀ : DifferentiableAt ℝ a₀ t) (ha₁ : DifferentiableAt ℝ a₁ t)
    (ha₂ : DifferentiableAt ℝ a₂ t) (x : ℝ) :
    deriv (fun s ↦ quadValueAnsatz a₀ a₁ a₂ (x, s)) t =
      deriv a₀ t + deriv a₁ t * x + deriv a₂ t * x ^ 2 :=
  (((ha₀.hasDerivAt.add (ha₁.hasDerivAt.mul_const x)).add
    (ha₂.hasDerivAt.mul_const (x ^ 2)))).deriv

/-- Solution predicate on `[0, T]` for the quadratic Riccati ODE system governing the coefficients
$(a_0, a_1, a_2)$ of `quadValueAnsatz`: `a₀`, `a₁`, `a₂` are differentiable at every point of
`[0, T]` with continuous derivatives on `[0, T]` (hence $C^1$ on `[0, T]`) and solve
$-a_2'(t) + \frac{2 a_2(t)^2}{c} - \frac{\eta}{2} = 0$,
$-a_1'(t) + \frac{2 a_2(t)(\varpi(t) + a_1(t))}{c} + \eta \tau = 0$, and
$-a_0'(t) + \frac{(\varpi(t) + a_1(t))^2}{2 c} - \frac{\eta \tau^2}{2} = 0$ on `[0, T]`. -/
def IsQuadRiccatiSolution (c η τ : ℝ) (ϖ a₀ a₁ a₂ : ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T,
    DifferentiableAt ℝ a₀ t ∧ DifferentiableAt ℝ a₁ t ∧ DifferentiableAt ℝ a₂ t) ∧
  ContinuousOn (deriv a₀) (Set.Icc 0 T) ∧
  ContinuousOn (deriv a₁) (Set.Icc 0 T) ∧
  ContinuousOn (deriv a₂) (Set.Icc 0 T) ∧
  ∀ t ∈ Set.Icc 0 T,
    -deriv a₂ t + 2 * (a₂ t) ^ 2 / c - η / 2 = 0 ∧
    -deriv a₁ t + 2 * a₂ t * (ϖ t + a₁ t) / c + η * τ = 0 ∧
    -deriv a₀ t + (ϖ t + a₁ t) ^ 2 / (2 * c) - η * τ ^ 2 / 2 = 0
theorem isQuadRiccatiSolution_def (c η τ : ℝ) (ϖ a₀ a₁ a₂ : ℝ → ℝ) (T : ℝ) :
    IsQuadRiccatiSolution c η τ ϖ a₀ a₁ a₂ T =
      ((∀ t ∈ Set.Icc 0 T,
        DifferentiableAt ℝ a₀ t ∧ DifferentiableAt ℝ a₁ t ∧ DifferentiableAt ℝ a₂ t) ∧
      ContinuousOn (deriv a₀) (Set.Icc 0 T) ∧
      ContinuousOn (deriv a₁) (Set.Icc 0 T) ∧
      ContinuousOn (deriv a₂) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        -deriv a₂ t + 2 * (a₂ t) ^ 2 / c - η / 2 = 0 ∧
        -deriv a₁ t + 2 * a₂ t * (ϖ t + a₁ t) / c + η * τ = 0 ∧
        -deriv a₀ t + (ϖ t + a₁ t) ^ 2 / (2 * c) - η * τ ^ 2 / 2 = 0) := rfl
@[simp, grind =] theorem isQuadRiccatiSolution_iff {c η τ : ℝ} {ϖ a₀ a₁ a₂ : ℝ → ℝ} {T : ℝ} :
    IsQuadRiccatiSolution c η τ ϖ a₀ a₁ a₂ T ↔
      (∀ t ∈ Set.Icc 0 T,
        DifferentiableAt ℝ a₀ t ∧ DifferentiableAt ℝ a₁ t ∧ DifferentiableAt ℝ a₂ t) ∧
      ContinuousOn (deriv a₀) (Set.Icc 0 T) ∧
      ContinuousOn (deriv a₁) (Set.Icc 0 T) ∧
      ContinuousOn (deriv a₂) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        -deriv a₂ t + 2 * (a₂ t) ^ 2 / c - η / 2 = 0 ∧
        -deriv a₁ t + 2 * a₂ t * (ϖ t + a₁ t) / c + η * τ = 0 ∧
        -deriv a₀ t + (ϖ t + a₁ t) ^ 2 / (2 * c) - η * τ ^ 2 / 2 = 0 := Iff.rfl

private lemma quad_hj_residual_poly {a₀ a₁ a₂ ϖ : ℝ → ℝ} {c η τ t : ℝ}
    (ha₀ : DifferentiableAt ℝ a₀ t) (ha₁ : DifferentiableAt ℝ a₁ t)
    (ha₂ : DifferentiableAt ℝ a₂ t) (x : ℝ) :
    -deriv (fun s ↦ quadValueAnsatz a₀ a₁ a₂ (x, s)) t +
        quadBenchmarkHamiltonian c η τ x
          (ϖ t + deriv (fun y ↦ quadValueAnsatz a₀ a₁ a₂ (y, t)) x) =
      (-deriv a₀ t + (ϖ t + a₁ t) ^ 2 / (2 * c) - η * τ ^ 2 / 2) +
        (-deriv a₁ t + 2 * a₂ t * (ϖ t + a₁ t) / c + η * τ) * x +
        (-deriv a₂ t + 2 * (a₂ t) ^ 2 / c - η / 2) * x ^ 2 := by
  rw [deriv_quadValueAnsatz_t ha₀ ha₁ ha₂ x, deriv_quadValueAnsatz_x,
    quadBenchmarkHamiltonian_apply, quadPotential_apply]
  have hsq :
      (ϖ t + (a₁ t + 2 * a₂ t * x)) ^ 2 / (2 * c) =
        (ϖ t + a₁ t) ^ 2 / (2 * c) + (2 * a₂ t * (ϖ t + a₁ t) / c) * x +
          (2 * (a₂ t) ^ 2 / c) * x ^ 2 := by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · field_simp [hc0]; ring
  rw [hsq]
  ring

/-- Every Riccati ODE solution yields an exact classical solution `quadValueAnsatz a₀ a₁ a₂` to the
quadratic Hamilton-Jacobi equation on `ℝ × [0, T]`. -/
theorem IsQuadRiccatiSolution.hj_eq {c η τ : ℝ} {ϖ a₀ a₁ a₂ : ℝ → ℝ} {T : ℝ}
    (h : IsQuadRiccatiSolution c η τ ϖ a₀ a₁ a₂ T) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    -deriv (fun s ↦ quadValueAnsatz a₀ a₁ a₂ (x, s)) t +
      quadBenchmarkHamiltonian c η τ x
        (ϖ t + deriv (fun y ↦ quadValueAnsatz a₀ a₁ a₂ (y, t)) x) = 0 := by
  rcases h.1 t ht with ⟨ha₀, ha₁, ha₂⟩
  rcases h.2.2.2.2 t ht with ⟨heq₂, heq₁, heq₀⟩
  rw [quad_hj_residual_poly ha₀ ha₁ ha₂ x, heq₀, heq₁, heq₂]
  ring

/-- Equivalence by matching powers `1`, `x`, `x^2`: for functions `a₀`, `a₁`, `a₂` differentiable on
`[0, T]` and continuous `ϖ` on `[0, T]`, `quadValueAnsatz a₀ a₁ a₂` solves the Hamilton-Jacobi PDE
on `ℝ × [0, T]` if and only if `IsQuadRiccatiSolution c η τ ϖ a₀ a₁ a₂ T` holds. -/
theorem quadValueAnsatz_hj_iff {c η τ : ℝ} {ϖ a₀ a₁ a₂ : ℝ → ℝ} {T : ℝ}
    (hdiff : ∀ t ∈ Set.Icc 0 T,
      DifferentiableAt ℝ a₀ t ∧ DifferentiableAt ℝ a₁ t ∧ DifferentiableAt ℝ a₂ t)
    (hϖ : ContinuousOn ϖ (Set.Icc 0 T)) :
    (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      -deriv (fun s ↦ quadValueAnsatz a₀ a₁ a₂ (x, s)) t +
        quadBenchmarkHamiltonian c η τ x
          (ϖ t + deriv (fun y ↦ quadValueAnsatz a₀ a₁ a₂ (y, t)) x) = 0) ↔
      IsQuadRiccatiSolution c η τ ϖ a₀ a₁ a₂ T := by
  refine ⟨fun hhj ↦ ?_, fun hric x t ht ↦ hric.hj_eq x ht⟩
  have heqs : ∀ t ∈ Set.Icc 0 T,
      -deriv a₂ t + 2 * (a₂ t) ^ 2 / c - η / 2 = 0 ∧
      -deriv a₁ t + 2 * a₂ t * (ϖ t + a₁ t) / c + η * τ = 0 ∧
      -deriv a₀ t + (ϖ t + a₁ t) ^ 2 / (2 * c) - η * τ ^ 2 / 2 = 0 := by
    intro t ht
    rcases hdiff t ht with ⟨ha₀, ha₁, ha₂⟩
    have h0 := hhj 0 t ht; have h1 := hhj 1 t ht; have hm1 := hhj (-1) t ht
    rw [quad_hj_residual_poly ha₀ ha₁ ha₂ 0] at h0
    rw [quad_hj_residual_poly ha₀ ha₁ ha₂ 1] at h1
    rw [quad_hj_residual_poly ha₀ ha₁ ha₂ (-1)] at hm1
    exact ⟨by linarith, by linarith, by linarith⟩
  have ha₁_cont : ContinuousOn a₁ (Set.Icc 0 T) :=
    fun t ht ↦ (hdiff t ht).2.1.continuousAt.continuousWithinAt
  have ha₂_cont : ContinuousOn a₂ (Set.Icc 0 T) :=
    fun t ht ↦ (hdiff t ht).2.2.continuousAt.continuousWithinAt
  have hd₂_cont : ContinuousOn (deriv a₂) (Set.Icc 0 T) :=
    ContinuousOn.congr (f := fun t ↦ 2 * (a₂ t) ^ 2 / c - η / 2)
      (((continuousOn_const.mul (ha₂_cont.pow 2)).div_const c).sub continuousOn_const)
      fun t ht ↦ by linarith [(heqs t ht).1]
  have hd₁_cont : ContinuousOn (deriv a₁) (Set.Icc 0 T) :=
    ContinuousOn.congr (f := fun t ↦ 2 * a₂ t * (ϖ t + a₁ t) / c + η * τ)
      ((((continuousOn_const.mul ha₂_cont).mul (hϖ.add ha₁_cont)).div_const c).add
        continuousOn_const)
      fun t ht ↦ by linarith [(heqs t ht).2.1]
  have hd₀_cont : ContinuousOn (deriv a₀) (Set.Icc 0 T) :=
    ContinuousOn.congr (f := fun t ↦ (ϖ t + a₁ t) ^ 2 / (2 * c) - η * τ ^ 2 / 2)
      ((((hϖ.add ha₁_cont).pow 2).div_const (2 * c)).sub continuousOn_const)
      fun t ht ↦ by linarith [(heqs t ht).2.2]
  exact ⟨hdiff, hd₀_cont, hd₁_cont, hd₂_cont, heqs⟩

/-- Closed-form equilibrium price formula for the quadratic MFG benchmark:
$\varpi(t) = \eta \left(\tau - \int_{\mathbb{R}} x \bar{m}(x)\,dx\right)(T - t)
- \eta \int_t^T \int_0^s Q(r)\,dr\,ds - c Q(t)$. -/
noncomputable def quadBenchmarkPrice (c η τ : ℝ) (mBar Q : ℝ → ℝ) (T t : ℝ) : ℝ :=
  η * (τ - ∫ x, x * mBar x) * (T - t) -
    η * (∫ s in t..T, ∫ r in (0 : ℝ)..s, Q r) - c * Q t
theorem quadBenchmarkPrice_def (c η τ : ℝ) (mBar Q : ℝ → ℝ) (T : ℝ) :
    quadBenchmarkPrice c η τ mBar Q T = fun t : ℝ ↦
      η * (τ - ∫ x, x * mBar x) * (T - t) -
        η * (∫ s in t..T, ∫ r in (0 : ℝ)..s, Q r) - c * Q t := rfl
@[simp, grind =] theorem quadBenchmarkPrice_apply (c η τ : ℝ) (mBar Q : ℝ → ℝ) (T t : ℝ) :
    quadBenchmarkPrice c η τ mBar Q T t =
      η * (τ - ∫ x, x * mBar x) * (T - t) -
        η * (∫ s in t..T, ∫ r in (0 : ℝ)..s, Q r) - c * Q t := rfl

/-- For any integrable probability density `m` on `ℝ` with unit mass `∫ x, m x = 1` and integrable
first moment `M₁ = ∫ x, x * m x`, the MFG balance equation under `quadBenchmarkHamiltonian` and
`quadValueAnsatz` reduces to the first-moment relation
$-(\varpi(t) + a_1(t) + 2 a_2(t) M_1) / c = Q(t)$. -/
theorem quad_balance_iff_moment {c η τ M₁ : ℝ} {ϖ a₀ a₁ a₂ Q m : ℝ → ℝ} {t : ℝ}
    (hm_int : MeasureTheory.Integrable m) (hxm_int : MeasureTheory.Integrable (fun x ↦ x * m x))
    (hm_mass : ∫ x, m x = 1) (hm_mom : ∫ x, x * m x = M₁) :
    (-∫ x, deriv (quadBenchmarkHamiltonian c η τ x)
        (ϖ t + deriv (fun y ↦ quadValueAnsatz a₀ a₁ a₂ (y, t)) x) * m x = Q t) ↔
      -(ϖ t + a₁ t + 2 * a₂ t * M₁) / c = Q t := by
  have hfun :
      (fun x ↦ deriv (quadBenchmarkHamiltonian c η τ x)
        (ϖ t + deriv (fun y ↦ quadValueAnsatz a₀ a₁ a₂ (y, t)) x) * m x) =
      fun x ↦ ((ϖ t + a₁ t) / c) * m x + (2 * a₂ t / c) * (x * m x) := by
    ext x; rw [deriv_quadValueAnsatz_x, deriv_quadBenchmarkHamiltonian_p]; ring
  rw [hfun, MeasureTheory.integral_add (hm_int.const_mul _) (hxm_int.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hm_mass, hm_mom]
  have halg : -(((ϖ t + a₁ t) / c) * 1 + (2 * a₂ t / c) * M₁) =
      -(ϖ t + a₁ t + 2 * a₂ t * M₁) / c := by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · field_simp [hc0]
  rw [halg]

/-- Exact closed-form equilibrium price theorem: if $(a_0, a_1, a_2)$ solves
`IsQuadRiccatiSolution c η τ ϖ a₀ a₁ a₂ T` with zero terminal linear-quadratic coefficients
`a₁ T = 0`, `a₂ T = 0` (`0 < c`, continuous `Q`), and the first-moment trajectory `M₁` satisfies
`M₁ 0 = ∫ x, x * mBar x`, `HasDerivAt M₁ (Q t) t` on `[0, T]`, and the integrated balance identity
`-(ϖ t + a₁ t + 2 * a₂ t * M₁ t) / c = Q t` on `[0, T]`, then `ϖ t` equals
`quadBenchmarkPrice c η τ mBar Q T t` for all `t ∈ [0, T]`. -/
theorem quadBenchmarkPrice_eq_of_riccati_balance {c η τ T : ℝ} {ϖ a₀ a₁ a₂ mBar Q M₁ : ℝ → ℝ}
    (hc : 0 < c) (hQ : Continuous Q) (hric : IsQuadRiccatiSolution c η τ ϖ a₀ a₁ a₂ T)
    (ha₁T : a₁ T = 0) (ha₂T : a₂ T = 0) (hM₁₀ : M₁ 0 = ∫ x, x * mBar x)
    (hM₁_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt M₁ (Q s) s)
    (hbal : ∀ s ∈ Set.Icc 0 T, -(ϖ s + a₁ s + 2 * a₂ s * M₁ s) / c = Q s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ϖ t = quadBenchmarkPrice c η τ mBar Q T t := by
  have hM₁_eq : ∀ s ∈ Set.Icc 0 T, M₁ s = (∫ x, x * mBar x) + ∫ r in (0 : ℝ)..s, Q r := by
    intro s hs
    have huIcc : Set.uIcc 0 s = Set.Icc 0 s := Set.uIcc_of_le hs.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := M₁) (f' := Q)
      (fun r hr ↦ hM₁_deriv r ⟨(huIcc ▸ hr).1, (huIcc ▸ hr).2.trans hs.2⟩)
      (hQ.intervalIntegrable 0 s)
    linarith [hM₁₀]
  let F : ℝ → ℝ := fun s ↦ -a₁ s - 2 * a₂ s * M₁ s
  have hF_bal : ∀ s ∈ Set.Icc 0 T, ϖ s + c * Q s = F s := fun s hs ↦ by
    dsimp only [F]; linarith [(div_eq_iff hc.ne').mp (hbal s hs)]
  have hF_T : F T = 0 := by simp [F, ha₁T, ha₂T]
  have hF_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt F (-η * (τ - M₁ s)) s := by
    intro s hs
    rcases hric.1 s hs with ⟨_, ha₁s, ha₂s⟩
    rcases hric.2.2.2.2 s hs with ⟨heq₂, heq₁, _⟩
    have hdF : HasDerivAt F (-deriv a₁ s - (2 * deriv a₂ s * M₁ s + 2 * a₂ s * Q s)) s :=
      ha₁s.hasDerivAt.neg.sub ((ha₂s.hasDerivAt.const_mul 2).mul (hM₁_deriv s hs))
    have hcancel : -deriv a₁ s - (2 * deriv a₂ s * M₁ s + 2 * a₂ s * Q s) =
        -η * (τ - M₁ s) := by
      have hQs : c * Q s = -(ϖ s + a₁ s + 2 * a₂ s * M₁ s) := by
        linarith [(div_eq_iff hc.ne').mp (hbal s hs)]
      have hc_eq₁ : c * deriv a₁ s = 2 * a₂ s * (ϖ s + a₁ s) + c * η * τ := by
        have h1 : deriv a₁ s = 2 * a₂ s * (ϖ s + a₁ s) / c + η * τ := by linarith
        calc c * deriv a₁ s = c * (2 * a₂ s * (ϖ s + a₁ s) / c) + c * (η * τ) := by rw [h1]; ring
          _ = 2 * a₂ s * (ϖ s + a₁ s) + c * η * τ := by rw [mul_div_cancel₀ _ hc.ne']; ring
      have hc_eq₂ : c * deriv a₂ s = 2 * (a₂ s) ^ 2 - c * η / 2 := by
        have h2 : deriv a₂ s = 2 * (a₂ s) ^ 2 / c - η / 2 := by linarith
        calc c * deriv a₂ s = c * (2 * (a₂ s) ^ 2 / c) - c * (η / 2) := by rw [h2]; ring
          _ = 2 * (a₂ s) ^ 2 - c * η / 2 := by rw [mul_div_cancel₀ _ hc.ne']; ring
      apply mul_left_cancel₀ hc.ne'
      calc c * (-deriv a₁ s - (2 * deriv a₂ s * M₁ s + 2 * a₂ s * Q s))
          = -(c * deriv a₁ s) - 2 * (c * deriv a₂ s) * M₁ s - 2 * a₂ s * (c * Q s) := by ring
        _ = c * (-η * (τ - M₁ s)) := by rw [hc_eq₁, hc_eq₂, hQs]; ring
    exact hasDerivAt_of_eq hdF hcancel
  have hQ_int_cont : Continuous (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, Q r) :=
    (intervalIntegral.differentiable_integral_of_continuous hQ).continuous
  let g : ℝ → ℝ := fun s ↦ -η * (τ - ((∫ x, x * mBar x) + ∫ r in (0 : ℝ)..s, Q r))
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have huIcc_tT : Set.uIcc t T = Set.Icc t T := Set.uIcc_of_le ht.2
  have hF_ftc : ∫ s in t..T, g s = F T - F t := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_)
      (hg_cont.intervalIntegrable t T)
    have hs_Icc : s ∈ Set.Icc 0 T := ⟨ht.1.trans (huIcc_tT ▸ hs).1, (huIcc_tT ▸ hs).2⟩
    dsimp only [g]; rw [← hM₁_eq s hs_Icc]; exact hF_deriv s hs_Icc
  have hg_split :
      ∫ s in t..T, g s =
        -η * (τ - ∫ x, x * mBar x) * (T - t) + η * ∫ s in t..T, ∫ r in (0 : ℝ)..s, Q r := by
    have hrewrite : g = fun s ↦ (-η * (τ - ∫ x, x * mBar x)) + η * ∫ r in (0 : ℝ)..s, Q r := by
      ext s; dsimp only [g]; ring
    rw [hrewrite, intervalIntegral.integral_add intervalIntegrable_const
      ((hQ_int_cont.const_mul η).intervalIntegrable t T),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    ring
  rw [quadBenchmarkPrice_apply]
  linarith [hF_bal t ht, hF_T, hF_ftc, hg_split]

/-- Global non-degenerate existence for the quadratic Riccati-balance system: for every `0 < c`,
`0 ≤ η`, `τ : ℝ`, `0 < T`, continuous `Q`, and `mBar : ℝ → ℝ`, setting `ϖ` to
`quadBenchmarkPrice c η τ mBar Q T` and `M₁(t) = ∫ x, x * mBar x + ∫ r in 0..t, Q r` admits
globally $C^1(\mathbb{R})$ coefficients `a₀, a₁, a₂` with `a₀ T = a₁ T = a₂ T = 0` solving both
`IsQuadRiccatiSolution c η τ ϖ a₀ a₁ a₂ T` and the balance identity
`-(ϖ t + a₁ t + 2 * a₂ t * M₁ t) / c = Q t` on `[0, T]` (with `0 < a₂ 0` whenever `0 < η`). -/
theorem exists_quadRiccati_and_balance {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (τ : ℝ)
    {T : ℝ} (hT : 0 < T) {Q : ℝ → ℝ} (hQ : Continuous Q) (mBar : ℝ → ℝ) :
    let ϖ := quadBenchmarkPrice c η τ mBar Q T
    let M₁ := fun t : ℝ ↦ (∫ x, x * mBar x) + ∫ r in (0 : ℝ)..t, Q r
    ∃ a₀ a₁ a₂ : ℝ → ℝ,
      ContDiff ℝ 1 a₀ ∧ ContDiff ℝ 1 a₁ ∧ ContDiff ℝ 1 a₂ ∧
      a₀ T = 0 ∧ a₁ T = 0 ∧ a₂ T = 0 ∧ (0 < η → 0 < a₂ 0) ∧
      IsQuadRiccatiSolution c η τ ϖ a₀ a₁ a₂ T ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivAt M₁ (Q t) t) ∧
      (∀ t ∈ Set.Icc 0 T, -(ϖ t + a₁ t + 2 * a₂ t * M₁ t) / c = Q t) := by
  intro ϖ M₁
  let ω : ℝ := Real.sqrt (η / c)
  let β : ℝ := Real.sqrt (c * η) / 2
  let φ : ℝ → ℝ := fun t ↦ Real.cosh (ω * (T - t))
  let a₂ : ℝ → ℝ := fun t ↦ β * Real.sinh (ω * (T - t)) / φ t
  have hφ_pos : ∀ t : ℝ, 0 < φ t := fun t ↦ Real.cosh_pos _
  have hQ_int_cont : Continuous (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, Q r) :=
    (intervalIntegral.differentiable_integral_of_continuous hQ).continuous
  have hϖ_cont : Continuous ϖ := by
    have h2 : Continuous (fun t : ℝ ↦ ∫ s in T..t, ∫ r in (0 : ℝ)..s, Q r) :=
      (intervalIntegral.differentiable_integral_of_continuous hQ_int_cont).continuous
    have heq : ϖ = fun t ↦ η * (τ - ∫ x, x * mBar x) * (T - t) +
        η * (∫ s in T..t, ∫ r in (0 : ℝ)..s, Q r) - c * Q t := by
      ext t; dsimp only [ϖ]; rw [quadBenchmarkPrice_apply, intervalIntegral.integral_symm T t]; ring
    rw [heq]; fun_prop
  have hu_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ω * (T - s)) (-ω) t := fun t ↦
    hasDerivAt_of_eq (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul ω) (by ring)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-ω * Real.sinh (ω * (T - t))) t := fun t ↦
    hasDerivAt_of_eq (hu_deriv t).cosh (by ring)
  have hsinh_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sinh (ω * (T - s)))
      (-ω * Real.cosh (ω * (T - t))) t := fun t ↦
    hasDerivAt_of_eq (hu_deriv t).sinh (by ring)
  have hβω : β * ω = η / 2 := by
    dsimp only [β, ω]
    rw [div_mul_eq_mul_div, ← Real.sqrt_mul (mul_nonneg hc.le hη),
      show c * η * (η / c) = η ^ 2 by field_simp [hc.ne'], Real.sqrt_sq hη]
  have hβ_sq : 2 * β ^ 2 / c = η / 2 := by
    dsimp only [β]
    have hsq : Real.sqrt (c * η) ^ 2 = c * η := Real.sq_sqrt (mul_nonneg hc.le hη)
    field_simp [hc.ne']; nlinarith [hsq]
  have h2β_c : 2 * β / c = ω := by
    dsimp only [β, ω]
    have hc_sq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hc_sqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    rw [Real.sqrt_mul hc.le, Real.sqrt_div hη]
    field_simp [hc.ne', hc_sqrt_pos.ne']
    rw [hc_sq]; ring
  have ha₂_deriv : ∀ t : ℝ, HasDerivAt a₂ (2 * (a₂ t) ^ 2 / c - η / 2) t := fun t ↦ by
    refine hasDerivAt_of_eq (((hsinh_deriv t).const_mul β).div (hφ_deriv t) (hφ_pos t).ne') ?_
    dsimp only [a₂, φ]
    have hne : Real.cosh (ω * (T - t)) ≠ 0 := (hφ_pos t).ne'
    calc (β * (-ω * Real.cosh (ω * (T - t))) * Real.cosh (ω * (T - t)) -
            β * Real.sinh (ω * (T - t)) * (-ω * Real.sinh (ω * (T - t)))) /
            Real.cosh (ω * (T - t)) ^ 2
        = (β * ω) * ((Real.sinh (ω * (T - t)) ^ 2 - Real.cosh (ω * (T - t)) ^ 2) /
            Real.cosh (ω * (T - t)) ^ 2) := by field_simp [hne]; ring
      _ = (2 * β ^ 2 / c) * (Real.sinh (ω * (T - t)) ^ 2 / Real.cosh (ω * (T - t)) ^ 2) -
            β * ω := by rw [hβ_sq, hβω]; field_simp [hne]
      _ = 2 * (β * Real.sinh (ω * (T - t)) / Real.cosh (ω * (T - t))) ^ 2 / c - η / 2 := by
          rw [hβω]; ring
  have ha₂_c1 : ContDiff ℝ 1 a₂ := by
    have hd : Differentiable ℝ a₂ := fun t ↦ (ha₂_deriv t).differentiableAt
    rw [contDiff_one_iff_deriv]
    refine ⟨hd, ?_⟩
    rw [show deriv a₂ = fun t ↦ 2 * (a₂ t) ^ 2 / c - η / 2 from
      funext fun t ↦ (ha₂_deriv t).deriv]
    exact ((continuous_const.mul (hd.continuous.pow 2)).div_const c).sub continuous_const
  let rhs₁ : ℝ → ℝ := fun s ↦ φ s * (2 * a₂ s * ϖ s / c + η * τ)
  have hrhs₁_cont : Continuous rhs₁ := by
    dsimp only [rhs₁, φ]; have hc_a₂ := ha₂_c1.continuous; fun_prop
  let a₁ : ℝ → ℝ := fun t ↦ (∫ s in T..t, rhs₁ s) / φ t
  have hφ_rel : ∀ t : ℝ, -ω * Real.sinh (ω * (T - t)) = -(2 * a₂ t / c) * φ t := fun t ↦ by
    dsimp only [a₂]
    have hne : φ t ≠ 0 := (hφ_pos t).ne'
    calc -ω * Real.sinh (ω * (T - t))
        = -(2 * β / c) * Real.sinh (ω * (T - t)) := by rw [h2β_c]
      _ = -(2 * (β * Real.sinh (ω * (T - t)) / φ t) / c) * φ t := by field_simp [hne, hc.ne']
  have ha₁_deriv : ∀ t : ℝ, HasDerivAt a₁ (2 * a₂ t * (ϖ t + a₁ t) / c + η * τ) t := fun t ↦ by
    refine hasDerivAt_of_eq
      ((hasDerivAt_integral_of_continuous hrhs₁_cont T t).div (hφ_deriv t) (hφ_pos t).ne') ?_
    have hne : φ t ≠ 0 := (hφ_pos t).ne'
    rw [hφ_rel t]; dsimp only [a₁, rhs₁]; field_simp [hne, hc.ne']; ring
  have ha₁_c1 : ContDiff ℝ 1 a₁ := by
    have hd : Differentiable ℝ a₁ := fun t ↦ (ha₁_deriv t).differentiableAt
    rw [contDiff_one_iff_deriv]
    refine ⟨hd, ?_⟩
    rw [show deriv a₁ = fun t ↦ 2 * a₂ t * (ϖ t + a₁ t) / c + η * τ from
      funext fun t ↦ (ha₁_deriv t).deriv]
    have hc_a₂ := ha₂_c1.continuous; have hc_a₁ := hd.continuous; fun_prop
  let rhs₀ : ℝ → ℝ := fun s ↦ (ϖ s + a₁ s) ^ 2 / (2 * c) - η * τ ^ 2 / 2
  have hrhs₀_cont : Continuous rhs₀ := by
    dsimp only [rhs₀]; have hc_a₁ := ha₁_c1.continuous; fun_prop
  let a₀ : ℝ → ℝ := fun t ↦ ∫ s in T..t, rhs₀ s
  have ha₀_deriv : ∀ t : ℝ, HasDerivAt a₀ (rhs₀ t) t :=
    hasDerivAt_integral_of_continuous hrhs₀_cont T
  have ha₀_c1 : ContDiff ℝ 1 a₀ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (ha₀_deriv t).differentiableAt, ?_⟩
    rwa [show deriv a₀ = rhs₀ from funext fun t ↦ (ha₀_deriv t).deriv]
  have ha₀T : a₀ T = 0 := by simp [a₀]
  have ha₁T : a₁ T = 0 := by simp [a₁]
  have ha₂T : a₂ T = 0 := by simp [a₂]
  have ha₂_pos : 0 < η → 0 < a₂ 0 := fun hη_pos ↦ by
    dsimp only [a₂, β, ω]
    have hω_pos : 0 < Real.sqrt (η / c) := Real.sqrt_pos.mpr (div_pos hη_pos hc)
    have hβ_pos : 0 < Real.sqrt (c * η) / 2 :=
      div_pos (Real.sqrt_pos.mpr (mul_pos hc hη_pos)) zero_lt_two
    have hsinh_pos : 0 < Real.sinh (Real.sqrt (η / c) * (T - 0)) :=
      Real.sinh_pos_iff.mpr (by linarith [mul_pos hω_pos hT])
    exact div_pos (mul_pos hβ_pos hsinh_pos) (hφ_pos 0)
  have hM₁_deriv_all : ∀ t : ℝ, HasDerivAt M₁ (Q t) t := fun t ↦
    hasDerivAt_of_eq ((hasDerivAt_integral_of_continuous hQ 0 t).const_add (∫ x, x * mBar x))
      (by ring)
  have hric : IsQuadRiccatiSolution c η τ ϖ a₀ a₁ a₂ T := by
    refine ⟨fun t _ ↦ ⟨(ha₀_deriv t).differentiableAt, (ha₁_deriv t).differentiableAt,
      (ha₂_deriv t).differentiableAt⟩,
      (ha₀_c1.continuous_deriv le_rfl).continuousOn,
      (ha₁_c1.continuous_deriv le_rfl).continuousOn,
      (ha₂_c1.continuous_deriv le_rfl).continuousOn, fun t _ ↦ ?_⟩
    rw [(ha₂_deriv t).deriv, (ha₁_deriv t).deriv, (ha₀_deriv t).deriv]
    dsimp only [rhs₀]; exact ⟨by ring, by ring, by ring⟩
  have hbal : ∀ t ∈ Set.Icc 0 T, -(ϖ t + a₁ t + 2 * a₂ t * M₁ t) / c = Q t := by
    let H : ℝ → ℝ := fun t ↦ φ t * ((ϖ t + c * Q t) + a₁ t + 2 * a₂ t * M₁ t)
    have hH_deriv : ∀ t : ℝ, HasDerivAt H 0 t := fun t ↦ by
      have hwQ : HasDerivAt (fun s ↦ ϖ s + c * Q s) (-η * (τ - M₁ t)) t := by
        have heq_wQ : (fun s ↦ ϖ s + c * Q s) = fun s ↦
            η * (τ - ∫ x, x * mBar x) * (T - s) +
              η * (∫ u in T..s, ∫ r in (0 : ℝ)..u, Q r) := by
          ext s; dsimp only [ϖ]
          rw [quadBenchmarkPrice_apply, intervalIntegral.integral_symm T s]; ring
        rw [heq_wQ]
        have hd1 : HasDerivAt (fun s ↦ η * (τ - ∫ x, x * mBar x) * (T - s))
            (-η * (τ - ∫ x, x * mBar x)) t :=
          hasDerivAt_of_eq (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul
            (η * (τ - ∫ x, x * mBar x))) (by ring)
        have hd2 := (hasDerivAt_integral_of_continuous hQ_int_cont T t).const_mul η
        exact hasDerivAt_of_eq (hd1.add hd2) (by dsimp only [M₁]; ring)
      have hG_deriv : HasDerivAt (fun s ↦ (ϖ s + c * Q s) + a₁ s + 2 * a₂ s * M₁ s)
          ((2 * a₂ t / c) * ((ϖ t + c * Q t) + a₁ t + 2 * a₂ t * M₁ t)) t :=
        hasDerivAt_of_eq ((hwQ.add (ha₁_deriv t)).add
          (((ha₂_deriv t).const_mul 2).mul (hM₁_deriv_all t))) (by field_simp [hc.ne']; ring)
      refine hasDerivAt_of_eq ((hφ_deriv t).mul hG_deriv) ?_
      rw [hφ_rel t]; ring
    have hH_T : H T = 0 := by
      dsimp only [H, ϖ]; rw [quadBenchmarkPrice_apply, ha₁T, ha₂T]; simp
    intro t _
    have hHt : H t = H T := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := H) (f' := fun _ ↦ (0 : ℝ)) (a := t) (b := T) (fun s _ ↦ hH_deriv s)
        intervalIntegrable_const
      rw [intervalIntegral.integral_const, smul_zero] at hftc
      linarith
    rw [hH_T] at hHt
    have hzero : (ϖ t + c * Q t) + a₁ t + 2 * a₂ t * M₁ t = 0 :=
      (mul_eq_zero.mp hHt).resolve_left (hφ_pos t).ne'
    rw [div_eq_iff hc.ne']; linarith
  exact ⟨a₀, a₁, a₂, ha₀_c1, ha₁_c1, ha₂_c1, ha₀T, ha₁T, ha₂T, ha₂_pos, hric,
    fun t _ ↦ hM₁_deriv_all t, hbal⟩

/-! ### Section 3: Real Cube Root, $4/3$-Power Cost, and Quartic Analytical Solution -/

/-- Real odd cube root $\mathrm{sgn}(q)\,|q|^{1/3}$, defined as $q^{1/3}$ for $0 \le q$ and
$-(-q)^{1/3}$ for $q < 0$. -/
noncomputable def realCbrt (q : ℝ) : ℝ :=
  if 0 ≤ q then q ^ ((1 : ℝ) / 3) else -((-q) ^ ((1 : ℝ) / 3))
theorem realCbrt_def :
    realCbrt = fun q : ℝ ↦ if 0 ≤ q then q ^ ((1 : ℝ) / 3) else -((-q) ^ ((1 : ℝ) / 3)) := rfl
theorem realCbrt_apply (q : ℝ) :
    realCbrt q = if 0 ≤ q then q ^ ((1 : ℝ) / 3) else -((-q) ^ ((1 : ℝ) / 3)) := rfl

/-- On `[0, ∞)`, `realCbrt q` agrees with `q ^ (1 / 3 : ℝ)`. -/
theorem realCbrt_of_nonneg {q : ℝ} (hq : 0 ≤ q) : realCbrt q = q ^ ((1 : ℝ) / 3) := by
  rw [realCbrt_apply]; split_ifs; rfl

/-- On `(-∞, 0]`, `realCbrt q` agrees with `-((-q) ^ (1 / 3 : ℝ))`. -/
theorem realCbrt_of_nonpos {q : ℝ} (hq : q ≤ 0) : realCbrt q = -((-q) ^ ((1 : ℝ) / 3)) := by
  rw [realCbrt_apply]; split_ifs with h
  · obtain rfl : q = 0 := le_antisymm hq h
    simp
  · rfl

@[simp, grind =] theorem realCbrt_zero : realCbrt 0 = 0 := by
  rw [realCbrt_of_nonneg le_rfl, Real.zero_rpow (by norm_num)]

/-- Odd symmetry `realCbrt (-q) = -realCbrt q`. -/
@[simp, grind =] theorem realCbrt_neg (q : ℝ) : realCbrt (-q) = -realCbrt q := by
  rcases le_total 0 q with hq | hq
  · rw [realCbrt_of_nonpos (neg_nonpos.mpr hq), neg_neg, realCbrt_of_nonneg hq]
  · rw [realCbrt_of_nonneg (neg_nonneg.mpr hq), realCbrt_of_nonpos hq, neg_neg]

/-- Absolute value identity `|realCbrt q| = |q| ^ (1 / 3 : ℝ)`. -/
theorem abs_realCbrt (q : ℝ) : |realCbrt q| = |q| ^ ((1 : ℝ) / 3) := by
  rcases le_total 0 q with hq | hq
  · rw [realCbrt_of_nonneg hq, abs_of_nonneg (Real.rpow_nonneg hq _), abs_of_nonneg hq]
  · have hnq : 0 ≤ -q := neg_nonneg.mpr hq
    rw [← abs_neg, ← realCbrt_neg, realCbrt_of_nonneg hnq,
      abs_of_nonneg (Real.rpow_nonneg hnq _), abs_of_nonpos hq]

/-- Right-inverse identity `(realCbrt q) ^ 3 = q`. -/
@[simp, grind =] theorem pow_three_realCbrt (q : ℝ) : realCbrt q ^ 3 = q := by
  have hnonneg : ∀ r : ℝ, 0 ≤ r → realCbrt r ^ 3 = r := fun r hr ↦ by
    rw [realCbrt_of_nonneg hr, ← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num
  rcases le_total 0 q with hq | hq
  · exact hnonneg q hq
  · have hn := hnonneg (-q) (neg_nonneg.mpr hq)
    rw [realCbrt_neg] at hn
    linarith [show (-realCbrt q) ^ 3 = -(realCbrt q ^ 3) by ring]

/-- Left-inverse identity `realCbrt (p ^ 3) = p`. -/
@[simp, grind =] theorem realCbrt_pow_three (p : ℝ) : realCbrt (p ^ 3) = p := by
  have hnonneg : ∀ r : ℝ, 0 ≤ r → realCbrt (r ^ 3) = r := fun r hr ↦ by
    rw [realCbrt_of_nonneg (pow_nonneg hr 3), ← Real.rpow_natCast r 3, ← Real.rpow_mul hr]; norm_num
  rcases le_total 0 p with hp | hp
  · exact hnonneg p hp
  · rw [show p ^ 3 = -((-p) ^ 3) by ring, realCbrt_neg, hnonneg (-p) (neg_nonneg.mpr hp), neg_neg]

/-- Fourth-power identity `(realCbrt q) ^ 4 = |q| ^ (4 / 3 : ℝ)`. -/
theorem pow_four_realCbrt (q : ℝ) : realCbrt q ^ 4 = |q| ^ ((4 : ℝ) / 3) := by
  have habs4 : realCbrt q ^ 4 = |realCbrt q| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [habs4, abs_realCbrt, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg q)]; norm_num

/-- Strict monotonicity of `realCbrt` on `ℝ`. -/
theorem strictMono_realCbrt : StrictMono realCbrt := by
  intro a b hab
  by_contra hnot; push Not at hnot
  set u := realCbrt b; set v := realCbrt a
  have hcubes : u ^ 3 ≤ v ^ 3 := by
    have hdiff : 0 ≤ (v - u) * ((v + u / 2) ^ 2 + 3 * u ^ 2 / 4) :=
      mul_nonneg (sub_nonneg.mpr hnot) (by positivity)
    linarith [show v ^ 3 - u ^ 3 = (v - u) * ((v + u / 2) ^ 2 + 3 * u ^ 2 / 4) by ring]
  have hba : b ≤ a := by simpa [u, v] using hcubes
  linarith

/-- Continuity of `realCbrt` on `ℝ`. -/
theorem continuous_realCbrt : Continuous realCbrt := by
  rw [realCbrt_def]
  refine Continuous.if_le
    (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by norm_num))
    ((Continuous.rpow_const continuous_neg fun _ ↦ Or.inr (by norm_num)).neg)
    continuous_const continuous_id fun q hq ↦ ?_
  subst hq; simp

/-- Convex $4/3$-power trading cost $l_0(\alpha) = \frac{3}{4}|\alpha|^{4/3}$. -/
noncomputable def powerFourThirdsCost (α : ℝ) : ℝ := (3 / 4 : ℝ) * |α| ^ ((4 : ℝ) / 3)
theorem powerFourThirdsCost_def :
    powerFourThirdsCost = fun α : ℝ ↦ (3 / 4 : ℝ) * |α| ^ ((4 : ℝ) / 3) := rfl
theorem powerFourThirdsCost_apply (α : ℝ) :
    powerFourThirdsCost α = (3 / 4 : ℝ) * |α| ^ ((4 : ℝ) / 3) := rfl

@[simp, grind =] theorem powerFourThirdsCost_zero : powerFourThirdsCost 0 = 0 := by
  rw [powerFourThirdsCost_apply, abs_zero, Real.zero_rpow (by norm_num), mul_zero]

@[simp, grind =] theorem powerFourThirdsCost_neg (α : ℝ) :
    powerFourThirdsCost (-α) = powerFourThirdsCost α := by
  simp [powerFourThirdsCost_apply]

/-- Linear inventory potential $V(x) = \tau + \eta x$. -/
def linearPotential (τ η x : ℝ) : ℝ := τ + η * x
theorem linearPotential_def (τ η : ℝ) : linearPotential τ η = fun x : ℝ ↦ τ + η * x := rfl
@[simp, grind =] theorem linearPotential_apply (τ η x : ℝ) :
    linearPotential τ η x = τ + η * x := rfl

/-- Affine terminal value function $\bar{u}(x) = \bar{a}_0 + \bar{a}_1 x$. -/
def affineTerminal (aBar₀ aBar₁ x : ℝ) : ℝ := aBar₀ + aBar₁ * x
theorem affineTerminal_def (aBar₀ aBar₁ : ℝ) :
    affineTerminal aBar₀ aBar₁ = fun x : ℝ ↦ aBar₀ + aBar₁ * x := rfl
@[simp, grind =] theorem affineTerminal_apply (aBar₀ aBar₁ x : ℝ) :
    affineTerminal aBar₀ aBar₁ x = aBar₀ + aBar₁ * x := rfl

/-- Quartic benchmark Hamiltonian $H(x, p) = \frac{p^4}{4} - (\tau + \eta x)$. -/
noncomputable def quarticBenchmarkHamiltonian (τ η x p : ℝ) : ℝ :=
  p ^ 4 / 4 - linearPotential τ η x
theorem quarticBenchmarkHamiltonian_def (τ η : ℝ) :
    quarticBenchmarkHamiltonian τ η = fun x p : ℝ ↦ p ^ 4 / 4 - linearPotential τ η x := rfl
@[simp, grind =] theorem quarticBenchmarkHamiltonian_apply (τ η x p : ℝ) :
    quarticBenchmarkHamiltonian τ η x p = p ^ 4 / 4 - linearPotential τ η x := rfl

/-- Pointwise derivative $\frac{d}{d\alpha}\left(\frac{3}{4}|\alpha|^{4/3}\right) =
\mathrm{sgn}(\alpha)|\alpha|^{1/3}$ on all of $\mathbb{R}$, including $\alpha = 0$. -/
theorem hasDerivAt_powerFourThirdsCost (α : ℝ) :
    HasDerivAt powerFourThirdsCost (realCbrt α) α := by
  have hpos : ∀ β : ℝ, 0 < β → HasDerivAt powerFourThirdsCost (realCbrt β) β := fun β hβ ↦ by
    have hrpow :=
      (Real.hasDerivAt_rpow_const (x := β) (p := (4 : ℝ) / 3) (Or.inl hβ.ne')).const_mul (3 / 4 : ℝ)
    have hval : (3 / 4 : ℝ) * ((4 : ℝ) / 3 * β ^ ((4 : ℝ) / 3 - 1)) = realCbrt β := by
      rw [realCbrt_of_nonneg hβ.le, show (4 : ℝ) / 3 - 1 = (1 : ℝ) / 3 by ring]; ring
    rw [hval] at hrpow
    refine hrpow.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hβ] with γ hγ
    rw [powerFourThirdsCost_apply, abs_of_pos hγ]
  rcases lt_trichotomy 0 α with hα | rfl | hα
  · exact hpos α hα
  · rw [realCbrt_zero, hasDerivAt_iff_isLittleO]
    simp only [powerFourThirdsCost_zero, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let c : ℝ → ℝ := fun β ↦ (3 / 4 : ℝ) * |β| ^ ((1 : ℝ) / 3)
    have hc_cont : Continuous c :=
      continuous_const.mul (Continuous.rpow_const continuous_abs fun _ ↦ Or.inr (by norm_num))
    have hc0 : c 0 < ε := by simpa [c] using hε
    filter_upwards [(isOpen_lt hc_cont continuous_const).mem_nhds hc0] with β hβ
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases eq_or_ne β 0 with rfl | hne
    · simp
    · have habs_pos : 0 < |β| := abs_pos.mpr hne
      have hp43 : |β| ^ ((4 : ℝ) / 3) = |β| ^ ((1 : ℝ) / 3) * |β| := by
        rw [show (4 : ℝ) / 3 = (1 : ℝ) / 3 + 1 by ring, Real.rpow_add habs_pos, Real.rpow_one]
      have hcost_nn : 0 ≤ powerFourThirdsCost β :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg β) _)
      rw [abs_of_nonneg hcost_nn, powerFourThirdsCost_apply, hp43]
      calc (3 / 4 : ℝ) * (|β| ^ ((1 : ℝ) / 3) * |β|)
          = c β * |β| := by dsimp only [c]; ring
        _ ≤ ε * |β| := mul_le_mul_of_nonneg_right (le_of_lt hβ) habs_pos.le
  · have hneg := (hpos (-α) (neg_pos.mpr hα)).comp α (hasDerivAt_id α).neg
    have hval : realCbrt (-α) * (-1) = realCbrt α := by rw [realCbrt_neg]; ring
    rw [hval] at hneg
    exact hneg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun β ↦ (powerFourThirdsCost_neg β).symm)

/-- Pointwise derivative formula `deriv powerFourThirdsCost α = realCbrt α`. -/
theorem deriv_powerFourThirdsCost (α : ℝ) : deriv powerFourThirdsCost α = realCbrt α :=
  (hasDerivAt_powerFourThirdsCost α).deriv

/-- Global $C^1(\mathbb{R})$ regularity of `powerFourThirdsCost`. -/
theorem contDiff_one_powerFourThirdsCost : ContDiff ℝ 1 powerFourThirdsCost := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun α ↦ (hasDerivAt_powerFourThirdsCost α).differentiableAt, ?_⟩
  rw [show deriv powerFourThirdsCost = realCbrt from funext deriv_powerFourThirdsCost]
  exact continuous_realCbrt

/-- `realCbrt` is not differentiable at `0` (its slope blows up as $|q|^{-2/3}$). -/
theorem not_differentiableAt_realCbrt_zero : ¬ DifferentiableAt ℝ realCbrt 0 := by
  intro hd
  have hcube : HasDerivAt (fun p : ℝ ↦ p ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
  have hd3 : HasDerivAt realCbrt (deriv realCbrt 0) ((0 : ℝ) ^ 3) := by simpa using hd.hasDerivAt
  have hcomp := HasDerivAt.comp (h := fun p : ℝ ↦ p ^ 3) 0 hd3 hcube
  have hid : HasDerivAt (fun p : ℝ ↦ p) 0 0 :=
    (hasDerivAt_of_eq hcomp (mul_zero _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ (realCbrt_pow_three p).symm)
  linarith [hid.unique (hasDerivAt_id (0 : ℝ))]

/-- `powerFourThirdsCost` does not belong to $C^2(\mathbb{R})$, confirming that Numerical Test 2
probes the scheme beyond the $C^2$ trading-cost hypothesis. -/
theorem not_contDiff_two_powerFourThirdsCost : ¬ ContDiff ℝ 2 powerFourThirdsCost := by
  intro hc2
  have hd : Differentiable ℝ (deriv powerFourThirdsCost) := by
    simpa [iteratedDeriv_one] using hc2.differentiable_iteratedDeriv 1 (by decide)
  rw [show deriv powerFourThirdsCost = realCbrt from funext deriv_powerFourThirdsCost] at hd
  exact not_differentiableAt_realCbrt_zero (hd 0)

/-- `powerFourThirdsCost` fails `IsUniformlyConvexCost` for every modulus `κ : ℝ`. -/
theorem not_isUniformlyConvexCost_powerFourThirdsCost (κ : ℝ) :
    ¬ IsUniformlyConvexCost powerFourThirdsCost κ := fun h ↦
  not_contDiff_two_powerFourThirdsCost (isUniformlyConvexCost_iff.mp h).1

/-- Young's inequality for the conjugate exponents $(4/3, 4)$:
$-p \alpha \le \frac{3}{4}|\alpha|^{4/3} + \frac{p^4}{4}$ for all $p, \alpha \in \mathbb{R}$, with
explicit nonnegative gap $\frac{1}{4}(\mathrm{realCbrt}(\alpha) + p)^2
(2\,\mathrm{realCbrt}(\alpha)^2 + (\mathrm{realCbrt}(\alpha) - p)^2)$. -/
theorem neg_mul_le_powerFourThirdsCost_add_quartic (p α : ℝ) :
    -p * α ≤ powerFourThirdsCost α + p ^ 4 / 4 := by
  set u := realCbrt α
  have hα : α = u ^ 3 := (pow_three_realCbrt α).symm
  have h4 : |α| ^ ((4 : ℝ) / 3) = u ^ 4 := (pow_four_realCbrt α).symm
  rw [powerFourThirdsCost_apply, h4, hα]
  have hgap :
      (3 / 4 : ℝ) * u ^ 4 + p ^ 4 / 4 - (-p * u ^ 3) =
        (1 / 4 : ℝ) * (u + p) ^ 2 * (2 * u ^ 2 + (u - p) ^ 2) := by ring
  have hnn : 0 ≤ (1 / 4 : ℝ) * (u + p) ^ 2 * (2 * u ^ 2 + (u - p) ^ 2) := by positivity
  linarith

/-- Equality holds in Young's inequality $-p \alpha = \frac{3}{4}|\alpha|^{4/3} + \frac{p^4}{4}$ if
and only if $\alpha = -p^3$. -/
theorem neg_mul_eq_powerFourThirdsCost_add_quartic_iff (p α : ℝ) :
    -p * α = powerFourThirdsCost α + p ^ 4 / 4 ↔ α = -p ^ 3 := by
  refine ⟨fun heq ↦ ?_, fun hα ↦ ?_⟩
  · set u := realCbrt α
    have hα : α = u ^ 3 := (pow_three_realCbrt α).symm
    have h4 : |α| ^ ((4 : ℝ) / 3) = u ^ 4 := (pow_four_realCbrt α).symm
    rw [powerFourThirdsCost_apply, h4, hα] at heq
    have hprod : (u + p) ^ 2 * (2 * u ^ 2 + (u - p) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hup | hquad
    · have hu : u = -p := by linarith [sq_eq_zero_iff.mp hup]
      rw [hα, hu]; ring
    · have hu0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg (u - p)]
      have hp0 : p = 0 := by nlinarith [sq_nonneg u, sq_nonneg (u - p)]
      rw [hα, hu0, hp0]; ring
  · rw [hα, powerFourThirdsCost_apply, ← pow_four_realCbrt (-p ^ 3),
      show -p ^ 3 = (-p) ^ 3 by ring, realCbrt_pow_three]
    ring

/-- Exact Legendre-Fenchel transform identity for `powerFourThirdsCost` and `linearPotential`:
`legendreHamiltonian powerFourThirdsCost (linearPotential τ η) x p` equals
`quarticBenchmarkHamiltonian τ η x p`. -/
theorem legendreHamiltonian_powerFourThirdsCost (τ η x p : ℝ) :
    legendreHamiltonian powerFourThirdsCost (linearPotential τ η) x p =
      quarticBenchmarkHamiltonian τ η x p := by
  rw [legendreHamiltonian_apply, quarticBenchmarkHamiltonian_apply]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.range_nonempty _) ?_ fun w hw ↦ ?_
  · rintro _ ⟨α, rfl⟩
    linarith [neg_mul_le_powerFourThirdsCost_add_quartic p α]
  · refine ⟨_, ⟨-p ^ 3, rfl⟩, ?_⟩
    have hatt := (neg_mul_eq_powerFourThirdsCost_add_quartic_iff p (-p ^ 3)).mpr rfl
    linarith

/-- Pointwise $p$-derivative `HasDerivAt (quarticBenchmarkHamiltonian τ η x) (p ^ 3) p`. -/
theorem hasDerivAt_quarticBenchmarkHamiltonian_p (τ η x p : ℝ) :
    HasDerivAt (quarticBenchmarkHamiltonian τ η x) (p ^ 3) p :=
  hasDerivAt_of_eq (((hasDerivAt_pow 4 p).div_const 4).sub_const (linearPotential τ η x))
    (by simp)

/-- Momentum derivative $D_p H(x, p) = p^3$ for `quarticBenchmarkHamiltonian`. -/
theorem deriv_quarticBenchmarkHamiltonian_p (τ η x p : ℝ) :
    deriv (quarticBenchmarkHamiltonian τ η x) p = p ^ 3 :=
  (hasDerivAt_quarticBenchmarkHamiltonian_p τ η x p).deriv

/-- Degeneracy at $p = 0$: `iteratedDeriv 2 (quarticBenchmarkHamiltonian τ η x) 0 = 0`, so
`quarticBenchmarkHamiltonian` fails uniform strict convexity (`HasHamiltonianDerivBounds`) for all
`θ, C : ℝ`. -/
theorem iteratedDeriv_two_quarticBenchmarkHamiltonian_zero (τ η x : ℝ) :
    iteratedDeriv 2 (quarticBenchmarkHamiltonian τ η x) 0 = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (quarticBenchmarkHamiltonian τ η x) = fun p ↦ p ^ 3 from
      funext (deriv_quarticBenchmarkHamiltonian_p τ η x)]
  simp

/-- `quarticBenchmarkHamiltonian τ η` fails `HasHamiltonianDerivBounds` for every `θ, C : ℝ`. -/
theorem not_hasHamiltonianDerivBounds_quarticBenchmarkHamiltonian (τ η θ C : ℝ) :
    ¬ HasHamiltonianDerivBounds (quarticBenchmarkHamiltonian τ η) θ C := by
  intro h
  rcases hasHamiltonianDerivBounds_iff.mp h with ⟨hθ, _, _, hall⟩
  have h0 := (hall 0 0).1
  rw [iteratedDeriv_two_quarticBenchmarkHamiltonian_zero] at h0
  linarith

/-- Exact analytical equilibrium price
$\varpi(t) = -\mathrm{realCbrt}(Q(t)) - (T - t)\eta - \bar{a}_1$ for Numerical Test 2. -/
noncomputable def quarticBenchmarkPrice (Q : ℝ → ℝ) (η aBar₁ T t : ℝ) : ℝ :=
  -realCbrt (Q t) - (T - t) * η - aBar₁
theorem quarticBenchmarkPrice_def (Q : ℝ → ℝ) (η aBar₁ T : ℝ) :
    quarticBenchmarkPrice Q η aBar₁ T =
      fun t : ℝ ↦ -realCbrt (Q t) - (T - t) * η - aBar₁ := rfl
@[simp, grind =] theorem quarticBenchmarkPrice_apply (Q : ℝ → ℝ) (η aBar₁ T t : ℝ) :
    quarticBenchmarkPrice Q η aBar₁ T t = -realCbrt (Q t) - (T - t) * η - aBar₁ := rfl

/-- Exact analytical value function
$u(x, t) = -\int_t^T \frac{|Q(s)|^{4/3}}{4}\,ds + (T - t) V(x) + \bar{u}(x)$ for Numerical Test 2.
-/
noncomputable def quarticBenchmarkValue (Q : ℝ → ℝ) (τ η aBar₀ aBar₁ T : ℝ) (xt : ℝ × ℝ) : ℝ :=
  -(∫ s in xt.2..T, |Q s| ^ ((4 : ℝ) / 3) / 4) + (T - xt.2) * linearPotential τ η xt.1 +
    affineTerminal aBar₀ aBar₁ xt.1
theorem quarticBenchmarkValue_def (Q : ℝ → ℝ) (τ η aBar₀ aBar₁ T : ℝ) :
    quarticBenchmarkValue Q τ η aBar₀ aBar₁ T = fun xt : ℝ × ℝ ↦
      -(∫ s in xt.2..T, |Q s| ^ ((4 : ℝ) / 3) / 4) + (T - xt.2) * linearPotential τ η xt.1 +
        affineTerminal aBar₀ aBar₁ xt.1 := rfl
theorem quarticBenchmarkValue_apply (Q : ℝ → ℝ) (τ η aBar₀ aBar₁ T : ℝ) (xt : ℝ × ℝ) :
    quarticBenchmarkValue Q τ η aBar₀ aBar₁ T xt =
      -(∫ s in xt.2..T, |Q s| ^ ((4 : ℝ) / 3) / 4) + (T - xt.2) * linearPotential τ η xt.1 +
        affineTerminal aBar₀ aBar₁ xt.1 := rfl

@[simp, grind =] theorem quarticBenchmarkValue_terminal (Q : ℝ → ℝ) (τ η aBar₀ aBar₁ T x : ℝ) :
    quarticBenchmarkValue Q τ η aBar₀ aBar₁ T (x, T) = affineTerminal aBar₀ aBar₁ x := by
  simp [quarticBenchmarkValue_apply]

/-- Exact analytical density $m(x, t) = \bar{m}\left(x - \int_0^t Q(s)\,ds\right)$ transported
along the spatially homogeneous drift $Q(t)$. -/
noncomputable def quarticBenchmarkDensity (Q mBar : ℝ → ℝ) (xt : ℝ × ℝ) : ℝ :=
  mBar (xt.1 - ∫ s in (0 : ℝ)..xt.2, Q s)
theorem quarticBenchmarkDensity_def (Q mBar : ℝ → ℝ) :
    quarticBenchmarkDensity Q mBar = fun xt : ℝ × ℝ ↦ mBar (xt.1 - ∫ s in (0 : ℝ)..xt.2, Q s) :=
  rfl
theorem quarticBenchmarkDensity_apply (Q mBar : ℝ → ℝ) (xt : ℝ × ℝ) :
    quarticBenchmarkDensity Q mBar xt = mBar (xt.1 - ∫ s in (0 : ℝ)..xt.2, Q s) := rfl

@[simp, grind =] theorem quarticBenchmarkDensity_initial (Q mBar : ℝ → ℝ) (x : ℝ) :
    quarticBenchmarkDensity Q mBar (x, 0) = mBar x := by
  simp [quarticBenchmarkDensity_apply]

private lemma transport_and_balance_of_const_flux {H : ℝ → ℝ → ℝ} {Q mBar ϖ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hQ : Continuous Q) (hmBar_c1 : ContDiff ℝ 1 mBar)
    (hmBar_int : MeasureTheory.Integrable mBar) (hmBar_mass : ∫ x, mBar x = 1)
    (hflux : ∀ y t : ℝ, deriv (H y) (ϖ t + deriv (fun z ↦ u (z, t)) y) = -Q t) :
    (∀ x t : ℝ,
      (deriv (fun s ↦ quarticBenchmarkDensity Q mBar (x, s)) t -
        deriv (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u (z, t)) y) *
          quarticBenchmarkDensity Q mBar (y, t)) x = 0) ∧
      DifferentiableAt ℝ (fun s ↦ quarticBenchmarkDensity Q mBar (x, s)) t ∧
      DifferentiableAt ℝ (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u (z, t)) y) *
        quarticBenchmarkDensity Q mBar (y, t)) x) ∧
    (∀ t : ℝ,
      MeasureTheory.Integrable
        (fun x ↦ deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) *
          quarticBenchmarkDensity Q mBar (x, t)) ∧
      -∫ x, deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) *
        quarticBenchmarkDensity Q mBar (x, t) = Q t) ∧
    (∀ t : ℝ,
      MeasureTheory.Integrable (fun x ↦ quarticBenchmarkDensity Q mBar (x, t)) ∧
      ∫ x, quarticBenchmarkDensity Q mBar (x, t) = 1) := by
  have hmBar_diff : Differentiable ℝ mBar := hmBar_c1.differentiable one_ne_zero
  refine ⟨fun x t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · let shift : ℝ := ∫ s in (0 : ℝ)..t, Q s
    have hdt : HasDerivAt (fun s ↦ quarticBenchmarkDensity Q mBar (x, s))
        (deriv mBar (x - shift) * (-Q t)) t := by
      have hinner : HasDerivAt (fun s ↦ x - ∫ r in (0 : ℝ)..s, Q r) (-Q t) t :=
        hasDerivAt_of_eq ((hasDerivAt_const t x).sub (hasDerivAt_integral_of_continuous hQ 0 t))
          (by ring)
      exact (hmBar_diff (x - shift)).hasDerivAt.comp t hinner
    have heq_flux :
        (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u (z, t)) y) *
          quarticBenchmarkDensity Q mBar (y, t)) =
        fun y ↦ (-Q t) * mBar (y - shift) := by
      ext y; rw [hflux y t, quarticBenchmarkDensity_apply]
    have hdx : HasDerivAt
        (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u (z, t)) y) *
          quarticBenchmarkDensity Q mBar (y, t))
        ((-Q t) * deriv mBar (x - shift)) x := by
      rw [heq_flux]
      have hinner : HasDerivAt (fun y : ℝ ↦ y - shift) 1 x :=
        hasDerivAt_of_eq ((hasDerivAt_id x).sub_const shift) (by ring)
      exact hasDerivAt_of_eq
        (((hmBar_diff (x - shift)).hasDerivAt.comp x hinner).const_mul (-Q t)) (by ring)
    exact ⟨by rw [hdt.deriv, hdx.deriv]; ring, hdt.differentiableAt, hdx.differentiableAt⟩
  · let shift : ℝ := ∫ s in (0 : ℝ)..t, Q s
    have heq :
        (fun x ↦ deriv (H x) (ϖ t + deriv (fun y ↦ u (y, t)) x) *
          quarticBenchmarkDensity Q mBar (x, t)) =
        fun x ↦ (-Q t) * mBar (x - shift) := by
      ext x; rw [hflux x t, quarticBenchmarkDensity_apply]
    rw [heq]
    have hshift_int : MeasureTheory.Integrable (fun x ↦ mBar (x - shift)) :=
      hmBar_int.comp_sub_right shift
    refine ⟨hshift_int.const_mul (-Q t), ?_⟩
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_right_eq_self mBar, hmBar_mass]
    ring
  · let shift : ℝ := ∫ s in (0 : ℝ)..t, Q s
    have hm_eq : (fun x ↦ quarticBenchmarkDensity Q mBar (x, t)) = fun x ↦ mBar (x - shift) := by
      ext x; rfl
    rw [hm_eq]
    exact ⟨hmBar_int.comp_sub_right shift,
      (MeasureTheory.integral_sub_right_eq_self mBar shift).trans hmBar_mass⟩

/-- Zero-potential ($\eta = 0$) quadratic classical MFG solution: for any `0 < c`, `0 < T`,
continuous `Q`, affine terminal cost `affineTerminal aBar₀ aBar₁`, and $C^1$ probability density
`mBar`, the explicit triple `m(x, t) = mBar (x - ∫ s in 0..t, Q s)`,
`u(x, t) = -(∫ s in t..T, c * (Q s) ^ 2 / 2) + aBar₀ + aBar₁ * x`, and
`ϖ(t) = -c * Q t - aBar₁` forms a genuine `IsClassicalMFGSolution`. -/
theorem isClassicalMFGSolution_quadBenchmark_zero_eta {Q mBar : ℝ → ℝ} {c τ aBar₀ aBar₁ T : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hQ : Continuous Q) (hmBar_c1 : ContDiff ℝ 1 mBar)
    (hmBar_nonneg : ∀ x : ℝ, 0 ≤ mBar x) (hmBar_int : MeasureTheory.Integrable mBar)
    (hmBar_mass : ∫ x, mBar x = 1) :
    IsClassicalMFGSolution (quadBenchmarkHamiltonian c 0 τ) (affineTerminal aBar₀ aBar₁) mBar Q T
      (quarticBenchmarkDensity Q mBar)
      (fun xt ↦ -(∫ s in xt.2..T, c * (Q s) ^ 2 / 2) + affineTerminal aBar₀ aBar₁ xt.1)
      (fun t ↦ -c * Q t - aBar₁) := by
  let u : ℝ × ℝ → ℝ :=
    fun xt ↦ -(∫ s in xt.2..T, c * (Q s) ^ 2 / 2) + affineTerminal aBar₀ aBar₁ xt.1
  let ϖ : ℝ → ℝ := fun t ↦ -c * Q t - aBar₁
  have hux_hd : ∀ y t : ℝ, HasDerivAt (fun z ↦ u (z, t)) aBar₁ y := fun y t ↦
    hasDerivAt_of_eq
      ((hasDerivAt_const y (-(∫ s in t..T, c * (Q s) ^ 2 / 2))).add
        ((hasDerivAt_const y aBar₀).add ((hasDerivAt_id y).const_mul aBar₁)))
      (by ring)
  have hux : ∀ y t : ℝ, deriv (fun z ↦ u (z, t)) y = aBar₁ := fun y t ↦ (hux_hd y t).deriv
  have hflux : ∀ y t : ℝ,
      deriv (quadBenchmarkHamiltonian c 0 τ y) (ϖ t + deriv (fun z ↦ u (z, t)) y) = -Q t := by
    intro y t
    rw [hux y t, deriv_quadBenchmarkHamiltonian_p]
    dsimp only [ϖ]; field_simp [hc.ne']; ring
  obtain ⟨htrans, hbal, hmass⟩ :=
    transport_and_balance_of_const_flux hQ hmBar_c1 hmBar_int hmBar_mass hflux
  have hut_hd : ∀ x t : ℝ, HasDerivAt (fun s ↦ u (x, s)) (c * (Q t) ^ 2 / 2) t := fun x t ↦ by
    have heq : (fun s ↦ u (x, s)) =
        fun s ↦ (∫ r in T..s, c * (Q r) ^ 2 / 2) + affineTerminal aBar₀ aBar₁ x := by
      ext s; dsimp only [u]; rw [intervalIntegral.integral_symm T s, neg_neg]
    rw [heq]
    have hg_cont : Continuous (fun r : ℝ ↦ c * (Q r) ^ 2 / 2) := by fun_prop
    exact (hasDerivAt_integral_of_continuous hg_cont T t).add_const _
  rw [isClassicalMFGSolution_iff]
  refine ⟨hT, fun x t _ ↦ hmBar_nonneg _, fun x t _ ↦ ?_, fun x t _ ↦ (htrans x t).1,
    fun t _ ↦ hbal t, fun x ↦ by simp, quarticBenchmarkDensity_initial Q mBar,
    fun t _ ↦ hmass t, fun x t _ ↦ ?_⟩
  · rw [(hut_hd x t).deriv, hux x t, quadBenchmarkHamiltonian_apply, quadPotential_apply]
    field_simp [hc.ne']; ring
  · exact ⟨(hut_hd x t).differentiableAt, (hux_hd x t).differentiableAt,
      (hasDerivAt_quadBenchmarkHamiltonian_p c 0 τ x _).differentiableAt,
      (htrans x t).2.1, (htrans x t).2.2⟩

/-- Full classical MFG verification for Numerical Test 2: for any `0 < T`, continuous supply `Q`,
and $C^1$ probability density `mBar` (`0 ≤ mBar`, `Integrable mBar`, `∫ x, mBar x = 1`), the
analytical triple `(quarticBenchmarkDensity Q mBar, quarticBenchmarkValue Q τ η aBar₀ aBar₁ T,
quarticBenchmarkPrice Q η aBar₁ T)` solves `IsClassicalMFGSolution` for
`quarticBenchmarkHamiltonian τ η` and `affineTerminal aBar₀ aBar₁`. -/
theorem isClassicalMFGSolution_quarticBenchmark {Q mBar : ℝ → ℝ} {τ η aBar₀ aBar₁ T : ℝ}
    (hT : 0 < T) (hQ : Continuous Q) (hmBar_c1 : ContDiff ℝ 1 mBar)
    (hmBar_nonneg : ∀ x : ℝ, 0 ≤ mBar x) (hmBar_int : MeasureTheory.Integrable mBar)
    (hmBar_mass : ∫ x, mBar x = 1) :
    IsClassicalMFGSolution (quarticBenchmarkHamiltonian τ η) (affineTerminal aBar₀ aBar₁) mBar Q T
      (quarticBenchmarkDensity Q mBar) (quarticBenchmarkValue Q τ η aBar₀ aBar₁ T)
      (quarticBenchmarkPrice Q η aBar₁ T) := by
  let u := quarticBenchmarkValue Q τ η aBar₀ aBar₁ T
  let ϖ := quarticBenchmarkPrice Q η aBar₁ T
  have hux_hd : ∀ y t : ℝ, HasDerivAt (fun z ↦ u (z, t)) ((T - t) * η + aBar₁) y := fun y t ↦ by
    have h1 := hasDerivAt_const y (-(∫ s in t..T, |Q s| ^ ((4 : ℝ) / 3) / 4))
    have h2 := ((hasDerivAt_const y τ).add ((hasDerivAt_id y).const_mul η)).const_mul (T - t)
    have h3 := (hasDerivAt_const y aBar₀).add ((hasDerivAt_id y).const_mul aBar₁)
    exact hasDerivAt_of_eq ((h1.add h2).add h3) (by ring)
  have hux : ∀ y t : ℝ, deriv (fun z ↦ u (z, t)) y = (T - t) * η + aBar₁ :=
    fun y t ↦ (hux_hd y t).deriv
  have hw_plus_ux : ∀ y t : ℝ, ϖ t + deriv (fun z ↦ u (z, t)) y = -realCbrt (Q t) := fun y t ↦ by
    dsimp only [ϖ]; rw [quarticBenchmarkPrice_apply, hux y t]; ring
  have hflux : ∀ y t : ℝ,
      deriv (quarticBenchmarkHamiltonian τ η y) (ϖ t + deriv (fun z ↦ u (z, t)) y) = -Q t := by
    intro y t
    rw [hw_plus_ux y t, deriv_quarticBenchmarkHamiltonian_p,
      show (-realCbrt (Q t)) ^ 3 = -(realCbrt (Q t) ^ 3) by ring, pow_three_realCbrt]
  obtain ⟨htrans, hbal, hmass⟩ :=
    transport_and_balance_of_const_flux hQ hmBar_c1 hmBar_int hmBar_mass hflux
  have hq43_cont : Continuous (fun s : ℝ ↦ |Q s| ^ ((4 : ℝ) / 3) / 4) :=
    (Continuous.rpow_const hQ.abs fun _ ↦ Or.inr (by norm_num)).div_const 4
  have hut_hd : ∀ x t : ℝ,
      HasDerivAt (fun s ↦ u (x, s)) (|Q t| ^ ((4 : ℝ) / 3) / 4 - linearPotential τ η x) t :=
    fun x t ↦ by
      have heq : (fun s ↦ u (x, s)) = fun s ↦
          (∫ r in T..s, |Q r| ^ ((4 : ℝ) / 3) / 4) + (T - s) * linearPotential τ η x +
            affineTerminal aBar₀ aBar₁ x := by
        ext s; dsimp only [u]
        rw [quarticBenchmarkValue_apply, intervalIntegral.integral_symm T s, neg_neg]
      rw [heq]
      have hd1 := hasDerivAt_integral_of_continuous hq43_cont T t
      have hd2 : HasDerivAt (fun s ↦ (T - s) * linearPotential τ η x) (-linearPotential τ η x) t :=
        hasDerivAt_of_eq (((hasDerivAt_const t T).sub (hasDerivAt_id t)).mul_const
          (linearPotential τ η x)) (by ring)
      exact (hd1.add hd2).add_const (affineTerminal aBar₀ aBar₁ x)
  rw [isClassicalMFGSolution_iff]
  refine ⟨hT, fun x t _ ↦ hmBar_nonneg _, fun x t _ ↦ ?_, fun x t _ ↦ (htrans x t).1,
    fun t _ ↦ hbal t, quarticBenchmarkValue_terminal Q τ η aBar₀ aBar₁ T,
    quarticBenchmarkDensity_initial Q mBar, fun t _ ↦ hmass t, fun x t _ ↦ ?_⟩
  · rw [(hut_hd x t).deriv, hw_plus_ux x t, quarticBenchmarkHamiltonian_apply,
      show (-realCbrt (Q t)) ^ 4 = realCbrt (Q t) ^ 4 by ring, pow_four_realCbrt]
    ring
  · exact ⟨(hut_hd x t).differentiableAt, (hux_hd x t).differentiableAt,
      (hasDerivAt_quarticBenchmarkHamiltonian_p τ η x _).differentiableAt,
      (htrans x t).2.1, (htrans x t).2.2⟩

/-- Concrete unconditional instantiation of `isClassicalMFGSolution_quarticBenchmark` on the
compactly supported $C^2$ density `bumpDensity` and seasonal supply schedule
`ouSupply seasonalAvgSupply 4 (-1 / 2)` for every `0 < T`. -/
theorem isClassicalMFGSolution_quarticBenchmark_seasonal (τ η aBar₀ aBar₁ : ℝ) {T : ℝ}
    (hT : 0 < T) :
    IsClassicalMFGSolution (quarticBenchmarkHamiltonian τ η) (affineTerminal aBar₀ aBar₁)
      bumpDensity (ouSupply seasonalAvgSupply 4 (-1 / 2)) T
      (quarticBenchmarkDensity (ouSupply seasonalAvgSupply 4 (-1 / 2)) bumpDensity)
      (quarticBenchmarkValue (ouSupply seasonalAvgSupply 4 (-1 / 2)) τ η aBar₀ aBar₁ T)
      (quarticBenchmarkPrice (ouSupply seasonalAvgSupply 4 (-1 / 2)) η aBar₁ T) := by
  rcases isCompactlySupportedProbDensity_iff.mp isCompactlySupportedProbDensity_bumpDensity with
    ⟨_, hnn, _, hint, hmass⟩
  exact isClassicalMFGSolution_quarticBenchmark hT
    (contDiff_one_ouSupply continuous_seasonalAvgSupply 4 (-1 / 2)).continuous
    (contDiff_two_bumpDensity.of_le one_le_two) hnn hint hmass

/-! ### Section 4: Semi-Lagrangian Discrete Price-Update Specializations -/

/-- Pointwise quadratic discrete price-update evaluation ($c = 1$):
`deriv (quadBenchmarkHamiltonian 1 η τ x) (ϖNext - ϖPrev - (-α)) = ϖNext - ϖPrev + α`. -/
theorem deriv_quadBenchmarkHamiltonian_one_update (η τ x ϖNext ϖPrev α : ℝ) :
    deriv (quadBenchmarkHamiltonian 1 η τ x) (ϖNext - ϖPrev - (-α)) = ϖNext - ϖPrev + α := by
  rw [deriv_quadBenchmarkHamiltonian_p]; ring

/-- Feedback inversion for `quadBenchmarkHamiltonian c η τ` (`0 < c`):
$D_p H(x, p) = -\alpha \iff p = -c \alpha$. -/
theorem quadBenchmarkHamiltonian_inv_neg {c : ℝ} (hc : 0 < c) (η τ x p α : ℝ) :
    deriv (quadBenchmarkHamiltonian c η τ x) p = -α ↔ p = -c * α := by
  rw [deriv_quadBenchmarkHamiltonian_p, div_eq_iff hc.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Explicit discrete price-update reduction for the quadratic Hamiltonian ($c = 1$): for any
finite grid `ι` with unit discrete mass `∑ i, m i * Δx = 1`, the implicit balance update
$\sum_i D_p H(x_i, \varpi^{q+1}_k - \varpi^q_k + (-\alpha^{*q}_{i,k})) m^q_{i,k} \Delta x = -Q_k$
is equivalent to the explicit update
$\varpi^{q+1}_k = \varpi^q_k + \sum_i \alpha^{*q}_{i,k} m^q_{i,k} \Delta x - Q_k$. -/
theorem quad_discrete_price_update_iff {ι : Type*} [Fintype ι] (xGrid m α : ι → ℝ)
    {Δx : ℝ} (hmass : ∑ i, m i * Δx = 1) (η τ ϖPrev ϖNext Qk : ℝ) :
    (∑ i, deriv (quadBenchmarkHamiltonian 1 η τ (xGrid i)) (ϖNext - ϖPrev + (-α i)) * m i * Δx =
        -Qk) ↔
      ϖNext = ϖPrev + (∑ i, α i * m i * Δx) - Qk := by
  have hsum :
      ∑ i, deriv (quadBenchmarkHamiltonian 1 η τ (xGrid i)) (ϖNext - ϖPrev + (-α i)) * m i * Δx =
        (ϖNext - ϖPrev) * (∑ i, m i * Δx) - ∑ i, α i * m i * Δx := by
    simp only [deriv_quadBenchmarkHamiltonian_p, div_one]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, hmass, mul_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Feedback inversion for `quarticBenchmarkHamiltonian τ η`:
$D_p H(x, p) = -\alpha \iff p = \mathrm{realCbrt}(-\alpha)$. -/
theorem quarticBenchmarkHamiltonian_inv_neg (τ η x p α : ℝ) :
    deriv (quarticBenchmarkHamiltonian τ η x) p = -α ↔ p = realCbrt (-α) := by
  rw [deriv_quarticBenchmarkHamiltonian_p]
  exact ⟨fun h ↦ by rw [← h, realCbrt_pow_three], fun h ↦ by rw [h, pow_three_realCbrt]⟩

/-- Pointwise cubic evaluation for the Numerical Test 2 implicit discrete price-update rule:
`deriv (quarticBenchmarkHamiltonian τ η x) (ϖNext - ϖPrev + realCbrt (-α))` equals
`(ϖNext - ϖPrev + realCbrt (-α)) ^ 3`. -/
theorem deriv_quarticBenchmarkHamiltonian_update (τ η x ϖNext ϖPrev α : ℝ) :
    deriv (quarticBenchmarkHamiltonian τ η x) (ϖNext - ϖPrev + realCbrt (-α)) =
      (ϖNext - ϖPrev + realCbrt (-α)) ^ 3 :=
  deriv_quarticBenchmarkHamiltonian_p τ η x (ϖNext - ϖPrev + realCbrt (-α))

/-- Unique solvability of the implicit cubic discrete price-update equation in Numerical Test 2:
for any finite grid `ι`, nonnegative discrete density weights `m i ≥ 0` with `0 < Δx` and positive
total mass `0 < ∑ i, m i * Δx`, there exists a unique updated price `ϖNext : ℝ` solving
$\sum_i (\varpi^{q+1}_k - \varpi^q_k + \mathrm{realCbrt}(-\alpha_i))^3 m_i \Delta x = -Q_k$. -/
theorem existsUnique_quartic_discrete_price_update {ι : Type*} [Fintype ι] (m α : ι → ℝ)
    {Δx : ℝ} (hm_nn : ∀ i, 0 ≤ m i) (hΔx : 0 < Δx) (hmass_pos : 0 < ∑ i, m i * Δx)
    (ϖPrev Qk : ℝ) :
    ∃! ϖNext : ℝ,
      ∑ i, (ϖNext - ϖPrev + realCbrt (-α i)) ^ 3 * m i * Δx = -Qk := by
  have hne : Nonempty ι := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; simp at hmass_pos
  have hcube_mono : StrictMono (fun r : ℝ ↦ r ^ 3) := fun a b hab ↦ by
    have hpos : 0 < (b - a) * ((b + a / 2) ^ 2 + 3 * a ^ 2 / 4) := by
      refine mul_pos (sub_pos.mpr hab) ?_
      by_contra hle; push Not at hle
      have ha0 : a = 0 := by nlinarith [sq_nonneg (b + a / 2), sq_nonneg a]
      have hb0 : b = 0 := by nlinarith [sq_nonneg (b + a / 2), sq_nonneg a]
      linarith
    linarith [show b ^ 3 - a ^ 3 = (b - a) * ((b + a / 2) ^ 2 + 3 * a ^ 2 / 4) by ring]
  let Φ : ℝ → ℝ := fun w ↦ ∑ i, (w - ϖPrev + realCbrt (-α i)) ^ 3 * m i * Δx
  have hΦ_strict : StrictMono Φ := fun w₁ w₂ hw ↦ by
    obtain ⟨i₀, _, hi₀_pos⟩ : ∃ i ∈ Finset.univ, 0 < m i * Δx :=
      Finset.exists_lt_of_sum_lt (by simpa using hmass_pos)
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hle := (hcube_mono (by linarith : w₁ - ϖPrev + realCbrt (-α i) <
        w₂ - ϖPrev + realCbrt (-α i))).le
      nlinarith [mul_nonneg (hm_nn i) hΔx.le]
    · have hlt := hcube_mono (by linarith : w₁ - ϖPrev + realCbrt (-α i₀) <
        w₂ - ϖPrev + realCbrt (-α i₀))
      nlinarith
  have hΦ_cont : Continuous Φ := by dsimp only [Φ]; fun_prop
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |-ϖPrev + realCbrt (-α i)|
  have hC_bound : ∀ i, |-ϖPrev + realCbrt (-α i)| ≤ C :=
    fun i ↦ Finset.le_sup' (fun j ↦ |-ϖPrev + realCbrt (-α j)|) (Finset.mem_univ i)
  let M := ∑ i, m i * Δx
  let R : ℝ := |realCbrt (-Qk / M)| + C + 1
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC_bound hne.some)
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hbot : Φ (-R) ≤ -Qk := by
    have hterm : ∀ i ∈ Finset.univ,
        (-R - ϖPrev + realCbrt (-α i)) ^ 3 * m i * Δx ≤
          (realCbrt (-Qk / M)) ^ 3 * (m i * Δx) := fun i _ ↦ by
      have hi := (abs_le.mp (hC_bound i)).2
      have harg : -R - ϖPrev + realCbrt (-α i) ≤ realCbrt (-Qk / M) := by
        dsimp only [R]; linarith [neg_abs_le (realCbrt (-Qk / M))]
      have hc_le := hcube_mono.monotone harg
      nlinarith [mul_nonneg (hm_nn i) hΔx.le]
    calc Φ (-R) ≤ ∑ i, (realCbrt (-Qk / M)) ^ 3 * (m i * Δx) := Finset.sum_le_sum hterm
      _ = (realCbrt (-Qk / M)) ^ 3 * M := by rw [← Finset.mul_sum]
      _ = -Qk := by rw [pow_three_realCbrt, div_mul_cancel₀ _ hmass_pos.ne']
  have htop : -Qk ≤ Φ R := by
    have hterm : ∀ i ∈ Finset.univ,
        (realCbrt (-Qk / M)) ^ 3 * (m i * Δx) ≤
          (R - ϖPrev + realCbrt (-α i)) ^ 3 * m i * Δx := fun i _ ↦ by
      have hi := (abs_le.mp (hC_bound i)).1
      have harg : realCbrt (-Qk / M) ≤ R - ϖPrev + realCbrt (-α i) := by
        dsimp only [R]; linarith [le_abs_self (realCbrt (-Qk / M))]
      have hc_le := hcube_mono.monotone harg
      nlinarith [mul_nonneg (hm_nn i) hΔx.le]
    calc -Qk = (realCbrt (-Qk / M)) ^ 3 * M := by
          rw [pow_three_realCbrt, div_mul_cancel₀ _ hmass_pos.ne']
      _ = ∑ i, (realCbrt (-Qk / M)) ^ 3 * (m i * Δx) := by rw [← Finset.mul_sum]
      _ ≤ Φ R := Finset.sum_le_sum hterm
  obtain ⟨w, _, hw⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hΦ_cont.continuousOn
    ⟨hbot, htop⟩
  exact ⟨w, hw, fun w' hw' ↦ hΦ_strict.injective (hw'.trans hw.symm)⟩

end Papers.arxiv_2403_02785
