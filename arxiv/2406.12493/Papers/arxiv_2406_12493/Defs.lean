module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.Cylindrical
public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Definitions, State Space, and Rate Functionals for Coupled PDMPs

Core mathematical definitions and foundational analytical properties for piecewise-deterministic
Markov processes (PDMPs) formed by a chemical reaction network coupled to an ordinary differential
equation:

1. **Poisson Cramér entropy and reaction cost**: `poissonEntropy` ($\ell(a) = a \log a - a + 1$),
   its nonnegativity, unique root at $1$, derivatives, strict convexity, and perspective reaction
   cost `reactionCost` / `reactionCostENN`.
2. **Coupled PDMP model (`PdmpSystem`)**: finite species and reaction dimensions, stoichiometric
   vectors, uniformly bounded and uniformly Lipschitz reaction intensities, and linearly bounded,
   uniformly Lipschitz continuous ODE drift.
3. **Skorohod trajectory space (`MonotoneCadlagHalfLine`, `PdmpTrajectory`)**: the state space
   $\Upsilon$ built over `ProbabilityTheory.SkorokhodSpace` and `ContinuousMap` with the product
   subspace topology and Borel structure, together with Billingsley's cutoff and time-change
   modulus.
4. **Large-deviation rate functionals (`poissonRate`, `singularRateSet`, `pdmpRate`)**: the
   path-space Poisson rate $\mathcal{I}$, the zero-intensity singular locus $\mathfrak{V}(z, x, u)$,
   and the coupled PDMP rate functional $\mathcal{J}$.

## Main declarations

- `poissonEntropy`, `poissonEntropy_zero`, `poissonEntropy_one`, `poissonEntropy_of_pos`,
  `poissonEntropy_nonneg`, `poissonEntropy_eq_zero_iff`, `hasDerivAt_poissonEntropy`,
  `strictConvexOn_poissonEntropy`, `convexOn_poissonEntropy`
- `reactionCost`, `reactionCost_of_pos`, `reactionCost_nonneg`, `hasDerivAt_reactionCost_vel`,
  `hasDerivAt_reactionCost_rate`, `convexOn_reactionCost_vel`, `reactionCostENN`,
  `reactionCostENN_of_pos_of_nonneg`
- `PdmpSystem`, `MonotoneCadlagHalfLine`, `PdmpTrajectory`, `PdmpTrajectory.embed`,
  `billingsleyCutoff`, `billingsleyModulus`
- `HasLocallyIntegrableDeriv`, `AbsolutelyContinuousHalfLine`, `poissonRate`, `singularRateSet`,
  `pdmpRate`, `pdmpRate_eq_top_of_singular_measure_pos`, `pdmpRate_eq_lintegral_diff_singular`

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`):
  - Notation:
    `billingsleyModulus`, `billingsleyCutoff`.
  - Section 1 (Eqs. (9)–(15)): `PdmpSystem`.
  - Section 1.1: `MonotoneCadlagHalfLine`,
    `PdmpTrajectory`, `poissonEntropy`, `reactionCost`, `reactionCostENN`, `singularRateSet`,
    `pdmpRate`.
  - Section 4 (rate functional $\mathcal{I}$ for scaled Poisson processes): `poissonRate`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2406_12493

/-! ### 1. Poisson Cramér Entropy $\ell(a) = a \log a - a + 1$ and Reaction Cost -/

/-- The Poisson Cramér rate function $\ell(a) = a \log a - a + 1$ for $a > 0$, extended by
$\ell(0) = 1$ and $0$ on $(-\infty, 0)$. -/
@[expose]
def poissonEntropy (a : ℝ) : ℝ :=
  if a ≤ 0 then (if a = 0 then 1 else 0) else a * Real.log a - a + 1

/-- Definitional expansion of `poissonEntropy`. -/
theorem poissonEntropy_def (a : ℝ) :
    poissonEntropy a = if a ≤ 0 then (if a = 0 then 1 else 0) else a * Real.log a - a + 1 :=
  rfl

/-- Evaluation at $a = 0$: $\ell(0) = 1$. -/
@[simp, grind =]
theorem poissonEntropy_zero : poissonEntropy 0 = 1 := by
  simp [poissonEntropy]

/-- Evaluation at $a = 1$: $\ell(1) = 0$. -/
@[simp, grind =]
theorem poissonEntropy_one : poissonEntropy 1 = 0 := by
  simp [poissonEntropy]

/-- Evaluation for $a > 0$: $\ell(a) = a \log a - a + 1$. -/
theorem poissonEntropy_of_pos {a : ℝ} (ha : 0 < a) :
    poissonEntropy a = a * Real.log a - a + 1 := by
  simp [poissonEntropy, not_le.mpr ha]

/-- Nonnegativity $\ell(a) \ge 0$ for all $a \ge 0$. -/
theorem poissonEntropy_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ poissonEntropy a := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · rw [poissonEntropy_of_pos hpos]
    have hinv : Real.log a⁻¹ ≤ a⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left (show 1 - a⁻¹ ≤ Real.log a by linarith) hpos.le
    have hcancel : a * (1 - a⁻¹) = a - 1 := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne']
    linarith

/-- Unique zero characterization on $[0, \infty)$: $\ell(a) = 0 \iff a = 1$. -/
theorem poissonEntropy_eq_zero_iff {a : ℝ} (ha : 0 ≤ a) : poissonEntropy a = 0 ↔ a = 1 := by
  constructor
  · intro h0
    rcases eq_or_lt_of_le ha with rfl | hpos
    · norm_num at h0
    · rw [poissonEntropy_of_pos hpos] at h0
      have hinv : Real.log a⁻¹ ≤ a⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at hinv
      by_contra hne
      have hlt : -Real.log a < a⁻¹ - 1 := by
        refine lt_of_le_of_ne hinv fun heq ↦ hne ?_
        have h1 : a⁻¹ = 1 := by
          have hge : a⁻¹ ≤ Real.exp (a⁻¹ - 1) := by
            have := Real.add_one_le_exp (a⁻¹ - 1)
            linarith
          by_contra hne'
          have hne0 : a⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hne'
          have hstrict : (a⁻¹ - 1) + 1 < Real.exp (a⁻¹ - 1) := Real.add_one_lt_exp hne0
          have hexp : Real.exp (-Real.log a) = a⁻¹ := by
            rw [Real.exp_neg, Real.exp_log hpos]
          rw [heq] at hexp
          linarith
        exact inv_eq_one.mp h1
      have hmul := mul_lt_mul_of_pos_left (show 1 - a⁻¹ < Real.log a by linarith) hpos
      have hcancel : a * (1 - a⁻¹) = a - 1 := by
        rw [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne']
      linarith
  · rintro rfl
    exact poissonEntropy_one

/-- First derivative $\dot{\ell}(a) = \log a$ for $a > 0$. -/
theorem hasDerivAt_poissonEntropy {a : ℝ} (ha : 0 < a) :
    HasDerivAt poissonEntropy (Real.log a) a := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x - x + 1)
      (1 * Real.log a + a * a⁻¹ - 1) a :=
    (((hasDerivAt_id a).mul (Real.hasDerivAt_log ha.ne')).sub (hasDerivAt_id a)).add_const 1
  have hval : 1 * Real.log a + a * a⁻¹ - 1 = Real.log a := by
    rw [one_mul, mul_inv_cancel₀ ha.ne', add_sub_cancel_right]
  rw [hval] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ha] with x hx
  exact poissonEntropy_of_pos hx

/-- Continuity of `poissonEntropy` on $[0, \infty)$. -/
theorem continuousOn_poissonEntropy : ContinuousOn poissonEntropy (Set.Ici (0 : ℝ)) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hpos
  · refine (continuousWithinAt_iff_continuousAt_domRestrict poissonEntropy hx).mpr ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    have ht : Tendsto (fun y : ℝ ↦ y * Real.log y - y + 1) (𝓝 0) (𝓝 1) := by
      have h0 : Tendsto (fun y : ℝ ↦ y * Real.log y) (𝓝 0) (𝓝 0) := by
        simpa using Real.continuous_mul_log.tendsto (0 : ℝ)
      simpa using (h0.sub continuous_id.continuousAt.tendsto).add tendsto_const_nhds
    rw [Metric.tendsto_nhds_nhds] at ht
    obtain ⟨δ, hδ, hball⟩ := ht ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ y.1 from y.2) with hy0 | hypos
    · have : y = ⟨0, le_rfl⟩ := Subtype.ext hy0.symm
      subst this
      simpa using hε
    · have hdist : dist y.1 0 < δ := by simpa [Subtype.dist_eq] using hy
      simpa [poissonEntropy_of_pos hypos] using hball hdist
  · exact (hasDerivAt_poissonEntropy hpos).continuousAt.continuousWithinAt

/-- Strict convexity of `poissonEntropy` on $[0, \infty)$. -/
theorem strictConvexOn_poissonEntropy : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) poissonEntropy := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) continuousOn_poissonEntropy fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have h1 : ∀ᶠ y in 𝓝 x, deriv poissonEntropy y = Real.log y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact (hasDerivAt_poissonEntropy hy).deriv
  have h2 : HasDerivAt (deriv poissonEntropy) x⁻¹ x :=
    (Real.hasDerivAt_log hx.ne').congr_of_eventuallyEq h1
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, h2.deriv]
  exact inv_pos.mpr hx

/-- Convexity of `poissonEntropy` on $[0, \infty)$. -/
theorem convexOn_poissonEntropy : ConvexOn ℝ (Set.Ici (0 : ℝ)) poissonEntropy :=
  strictConvexOn_poissonEntropy.convexOn

/-- The single-reaction rate integrand $L_\lambda(q) = \lambda \cdot \ell(q / \lambda)$ for
$\lambda > 0$, extended by $0$ for $\lambda \le 0$. -/
@[expose]
def reactionCost (lam q : ℝ) : ℝ :=
  if lam ≤ 0 then 0 else lam * poissonEntropy (q / lam)

/-- Evaluation of `reactionCost` when $\lambda > 0$. -/
theorem reactionCost_of_pos {lam : ℝ} (hlam : 0 < lam) (q : ℝ) :
    reactionCost lam q = lam * poissonEntropy (q / lam) := by
  simp [reactionCost, not_le.mpr hlam]

/-- Evaluation of `reactionCost` when $\lambda = 0$. -/
@[simp]
theorem reactionCost_zero (q : ℝ) : reactionCost 0 q = 0 := by
  simp [reactionCost]

/-- Nonnegativity of `reactionCost` for $\lambda \ge 0$ and $q \ge 0$. -/
theorem reactionCost_nonneg {lam q : ℝ} (hlam : 0 ≤ lam) (hq : 0 ≤ q) :
    0 ≤ reactionCost lam q := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp [reactionCost]
  · rw [reactionCost_of_pos hpos]
    exact mul_nonneg hpos.le (poissonEntropy_nonneg (div_nonneg hq hpos.le))

/-- Derivative of $q \mapsto \lambda \ell(q / \lambda)$ is $\log(q / \lambda)$ for
$\lambda, q > 0$. -/
theorem hasDerivAt_reactionCost_vel {lam q : ℝ} (hlam : 0 < lam) (hq : 0 < q) :
    HasDerivAt (fun v ↦ reactionCost lam v) (Real.log (q / lam)) q := by
  have hdiv : HasDerivAt (fun v : ℝ ↦ v / lam) (1 / lam) q := (hasDerivAt_id q).div_const lam
  have hcomp : HasDerivAt (fun v : ℝ ↦ lam * poissonEntropy (v / lam))
      (lam * (Real.log (q / lam) * (1 / lam))) q :=
    HasDerivAt.const_mul lam
      (HasDerivAt.comp (h₂ := poissonEntropy) (h := fun v : ℝ ↦ v / lam) q
        (hasDerivAt_poissonEntropy (div_pos hq hlam)) hdiv)
  have hval : lam * (Real.log (q / lam) * (1 / lam)) = Real.log (q / lam) := by
    field_simp [hlam.ne']
  rw [hval] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  exact reactionCost_of_pos hlam v

/-- Derivative of $\lambda \mapsto \lambda \ell(q / \lambda)$ is $1 - q / \lambda$ for
$\lambda, q > 0$. -/
theorem hasDerivAt_reactionCost_rate {lam q : ℝ} (hlam : 0 < lam) (hq : 0 < q) :
    HasDerivAt (fun r ↦ reactionCost r q) (1 - q / lam) lam := by
  have hquot : HasDerivAt (fun r : ℝ ↦ q / r) (-q / lam ^ 2) lam := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hlam.ne').const_mul q
  have hcomp : HasDerivAt (fun r : ℝ ↦ r * poissonEntropy (q / r))
      (1 * poissonEntropy (q / lam) + lam * (Real.log (q / lam) * (-q / lam ^ 2))) lam :=
    (hasDerivAt_id lam).mul ((hasDerivAt_poissonEntropy (div_pos hq hlam)).comp lam hquot)
  rw [poissonEntropy_of_pos (div_pos hq hlam)] at hcomp
  have hval : 1 * ((q / lam) * Real.log (q / lam) - q / lam + 1) +
      lam * (Real.log (q / lam) * (-q / lam ^ 2)) = 1 - q / lam := by
    field_simp [hlam.ne']
    ring
  rw [hval] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hlam] with r hr
  exact reactionCost_of_pos hr q

/-- Convexity of $q \mapsto \lambda \ell(q / \lambda)$ on $[0, \infty)$ for $\lambda > 0$. -/
theorem convexOn_reactionCost_vel {lam : ℝ} (hlam : 0 < lam) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun q ↦ reactionCost lam q) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun q ↦ lam * poissonEntropy (q / lam)) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : x / lam ∈ Set.Ici (0 : ℝ) := div_nonneg hx hlam.le
    have hy' : y / lam ∈ Set.Ici (0 : ℝ) := div_nonneg hy hlam.le
    have hlin : (a * x + b * y) / lam = a * (x / lam) + b * (y / lam) := by ring
    simp only [smul_eq_mul, hlin]
    have hstep := convexOn_poissonEntropy.2 hx' hy' ha hb hab
    simp only [smul_eq_mul] at hstep
    calc lam * poissonEntropy (a * (x / lam) + b * (y / lam))
        ≤ lam * (a * poissonEntropy (x / lam) + b * poissonEntropy (y / lam)) :=
          mul_le_mul_of_nonneg_left hstep hlam.le
      _ = a * (lam * poissonEntropy (x / lam)) + b * (lam * poissonEntropy (y / lam)) := by ring
  refine hconv.congr fun q _ ↦ ?_
  exact (reactionCost_of_pos hlam q).symm

/-- Extended-real single-reaction rate integrand taking value `⊤` on the singular locus
$\lambda \le 0, q \ne 0$ or $q < 0$, `0` when $\lambda \le 0, q = 0$, and
`ENNReal.ofReal (reactionCost lam q)` when $0 < \lambda, 0 \le q$. -/
@[expose]
def reactionCostENN (lam q : ℝ) : ℝ≥0∞ :=
  if q < 0 then ⊤
  else if lam ≤ 0 then (if q = 0 then 0 else ⊤)
  else ENNReal.ofReal (reactionCost lam q)

/-- Evaluation of `reactionCostENN` when $0 < \lambda$ and $0 \le q$. -/
theorem reactionCostENN_of_pos_of_nonneg {lam q : ℝ} (hlam : 0 < lam) (hq : 0 ≤ q) :
    reactionCostENN lam q = ENNReal.ofReal (reactionCost lam q) := by
  simp [reactionCostENN, not_lt.mpr hq, not_le.mpr hlam]

/-- Singular evaluation: when $\lambda = 0$ and $q \ne 0$, `reactionCostENN 0 q = ⊤`. -/
theorem reactionCostENN_zero_of_ne_zero {q : ℝ} (hq : q ≠ 0) :
    reactionCostENN 0 q = ⊤ := by
  by_cases hneg : q < 0
  · simp [reactionCostENN, hneg]
  · simp [reactionCostENN, hneg, hq]

/-! ### 2. Coupled PDMP / Chemical Reaction Network System -/

/-- Specification of a coupled piecewise-deterministic Markov process (PDMP) with `M` reaction
channels, `d` chemical species, and `m` continuous ODE state variables, satisfying the uniform
boundedness, linear growth, and uniform Lipschitz conditions of Section 1. -/
structure PdmpSystem (M d m : ℕ) where
  /-- Stoichiometric change vector $\xi_\alpha \in \mathbb{R}^d$ for reaction $\alpha$. -/
  stoich : Fin M → Fin d → ℝ
  /-- Reaction intensity $\lambda_\alpha(x, u) \ge 0$. -/
  rate : Fin M → (Fin d → ℝ) → (Fin m → ℝ) → ℝ
  /-- Continuous-state ODE drift $A(u, x) \in \mathbb{R}^m$. -/
  drift : (Fin m → ℝ) → (Fin d → ℝ) → (Fin m → ℝ)
  /-- Limiting initial concentration $\hat{x}_0 \in \mathbb{R}_{\ge 0}^d$. -/
  initConc : Fin d → ℝ
  /-- Limiting initial continuous state $\hat{u}_0 \in \mathbb{R}^m$. -/
  initSlow : Fin m → ℝ
  /-- Uniform upper bound $K > 0$ on the reaction intensities $\lambda_\alpha$. -/
  rateBound : ℝ
  /-- Uniform linear-growth constant $K > 0$ for the drift $A$. -/
  growthBound : ℝ
  /-- Uniform Lipschitz constant $C \ge 0$ for $A$ and $\lambda_\alpha$. -/
  lipschitzConst : ℝ
  /-- Positivity of the reaction-intensity bound. -/
  rateBound_pos : 0 < rateBound
  /-- Positivity of the drift linear-growth bound. -/
  growthBound_pos : 0 < growthBound
  /-- Nonnegativity of the uniform Lipschitz constant. -/
  lipschitzConst_nonneg : 0 ≤ lipschitzConst
  /-- Nonnegativity of reaction intensities. -/
  rate_nonneg : ∀ α x u, 0 ≤ rate α x u
  /-- Uniform upper bound $\lambda_\alpha(x, u) \le K$. -/
  rate_le : ∀ α x u, rate α x u ≤ rateBound
  /-- Uniform linear growth $\|A(u, x)\| \le K (1 + \|u\| + \|x\|)$. -/
  drift_growth : ∀ u x, ‖drift u x‖ ≤ growthBound * (1 + ‖u‖ + ‖x‖)
  /-- Uniform Lipschitz continuity of the drift $A$. -/
  drift_lipschitz : ∀ u₁ x₁ u₂ x₂,
    ‖drift u₁ x₁ - drift u₂ x₂‖ ≤ lipschitzConst * (‖u₁ - u₂‖ + ‖x₁ - x₂‖)
  /-- Uniform Lipschitz continuity of every reaction intensity $\lambda_\alpha$. -/
  rate_lipschitz : ∀ α x₁ u₁ x₂ u₂,
    |rate α x₁ u₁ - rate α x₂ u₂| ≤ lipschitzConst * (‖u₁ - u₂‖ + ‖x₁ - x₂‖)
  /-- Nonnegativity of initial species concentrations. -/
  initConc_nonneg : ∀ i, 0 ≤ initConc i

/-- Replace the initial concentration and continuous state of a `PdmpSystem` while preserving its
stoichiometry, reaction rates, drift, and uniform regularity bounds. -/
@[expose]
def PdmpSystem.withInit {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConc' : Fin d → ℝ) (hconc : ∀ i, 0 ≤ initConc' i)
    (initSlow' : Fin m → ℝ) : PdmpSystem M d m :=
  { sys with
    initConc := initConc'
    initSlow := initSlow'
    initConc_nonneg := hconc }

@[simp]
theorem PdmpSystem.withInit_stoich {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConc' : Fin d → ℝ) (hconc : ∀ i, 0 ≤ initConc' i) (initSlow' : Fin m → ℝ) :
    (sys.withInit initConc' hconc initSlow').stoich = sys.stoich := rfl

@[simp]
theorem PdmpSystem.withInit_rate {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConc' : Fin d → ℝ) (hconc : ∀ i, 0 ≤ initConc' i) (initSlow' : Fin m → ℝ) :
    (sys.withInit initConc' hconc initSlow').rate = sys.rate := rfl

@[simp]
theorem PdmpSystem.withInit_drift {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConc' : Fin d → ℝ) (hconc : ∀ i, 0 ≤ initConc' i) (initSlow' : Fin m → ℝ) :
    (sys.withInit initConc' hconc initSlow').drift = sys.drift := rfl

@[simp]
theorem PdmpSystem.withInit_initConc {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConc' : Fin d → ℝ) (hconc : ∀ i, 0 ≤ initConc' i) (initSlow' : Fin m → ℝ) :
    (sys.withInit initConc' hconc initSlow').initConc = initConc' := rfl

@[simp]
theorem PdmpSystem.withInit_initSlow {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConc' : Fin d → ℝ) (hconc : ∀ i, 0 ≤ initConc' i) (initSlow' : Fin m → ℝ) :
    (sys.withInit initConc' hconc initSlow').initSlow = initSlow' := rfl

@[simp]
theorem PdmpSystem.withInit_rateBound {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConc' : Fin d → ℝ) (hconc : ∀ i, 0 ≤ initConc' i) (initSlow' : Fin m → ℝ) :
    (sys.withInit initConc' hconc initSlow').rateBound = sys.rateBound := rfl

@[simp]
theorem PdmpSystem.withInit_growthBound {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConc' : Fin d → ℝ) (hconc : ∀ i, 0 ≤ initConc' i) (initSlow' : Fin m → ℝ) :
    (sys.withInit initConc' hconc initSlow').growthBound = sys.growthBound := rfl

@[simp]
theorem PdmpSystem.withInit_lipschitzConst {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConc' : Fin d → ℝ) (hconc : ∀ i, 0 ≤ initConc' i) (initSlow' : Fin m → ℝ) :
    (sys.withInit initConc' hconc initSlow').lipschitzConst = sys.lipschitzConst := rfl

/-! ### 3. Skorohod Trajectory Space $\Upsilon$ and Billingsley Metric Components -/

/-- Non-decreasing càdlàg paths on $[0, \infty)$ starting at $0$, corresponding to
$\tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)$ in Section 1.1. -/
structure MonotoneCadlagHalfLine where
  /-- Underlying càdlàg path in `ProbabilityTheory.SkorokhodSpace ℝ`. -/
  toSkorokhod : ProbabilityTheory.SkorokhodSpace ℝ
  /-- Initial value $z(0) = 0$. -/
  map_zero' : toSkorokhod 0 = 0
  /-- Monotonicity $s \le t \implies z(s) \le z(t)$. -/
  monotone' : Monotone toSkorokhod

private theorem skorokhodSpace_t2 {E : Type*} [MetricSpace E] :
    T2Space (ProbabilityTheory.SkorokhodSpace E) := by
  rw [t2_iff_nhds]
  intro x y hne
  by_contra hxy
  have hpt : ∃ t : ℝ≥0, x t ≠ y t := by
    by_contra! hall
    exact hxy (DFunLike.ext x y hall)
  obtain ⟨t, ht_ne⟩ := hpt
  let d₀ : ℝ := dist (x t) (y t)
  have hd₀ : 0 < d₀ := dist_pos.mpr ht_ne
  have hx_rc : ContinuousWithinAt x (Set.Ici t) t :=
    continuousWithinAt_Ioi_iff_Ici.mp (x.isRightContinuous t)
  have hy_rc : ContinuousWithinAt y (Set.Ici t) t :=
    continuousWithinAt_Ioi_iff_Ici.mp (y.isRightContinuous t)
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hx_rc (d₀ / 4) (by linarith)
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hy_rc (d₀ / 4) (by linarith)
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let ε : ℝ := min (d₀ / 4) (δ / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  let t' : ℝ≥0 := t + Real.toNNReal (δ / 2)
  let T : ℝ≥0 := t' + 1
  have ht'T : t' ≤ T := le_add_right le_rfl
  have ht'_coe : (t' : ℝ) = (t : ℝ) + δ / 2 := by
    dsimp only [t']
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
  have hdisj : Disjoint (𝓝 x) (𝓝 y) := by
    rw [Filter.disjoint_iff]
    refine ⟨{z | ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
        ProbabilityTheory.SkorokhodSpace.skorokhodCostAt x z T γ < ε},
      (ProbabilityTheory.SkorokhodSpace.mem_nhds_iff).mpr ⟨T, ε, hε, Subset.rfl⟩,
      {z | ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
        ProbabilityTheory.SkorokhodSpace.skorokhodCostAt y z T γ < ε},
      (ProbabilityTheory.SkorokhodSpace.mem_nhds_iff).mpr ⟨T, ε, hε, Subset.rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩
    let s : ℝ≥0 := max t (max (γ₁.symm t) (γ₂.symm t))
    have hts : t ≤ s := le_max_left _ _
    have hs_le_half : (s : ℝ) < (t : ℝ) + δ / 2 := by
      have h1 : (γ₁.symm t : ℝ) < (t : ℝ) + δ / 2 := by
        have hdist :=
          (ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ₁ ht'T).trans_lt
            ((ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt x z T γ₁).trans_lt
              hγ₁)
        have habs : |(γ₁ t' : ℝ) - (t' : ℝ)| < δ / 2 := hdist.trans_le (min_le_right _ _)
        have hlt_symm : γ₁.symm t < t' := by
          rw [← γ₁.lt_iff_lt, γ₁.apply_symm_apply, ← NNReal.coe_lt_coe]
          linarith [(abs_lt.mp habs).1]
        exact (NNReal.coe_lt_coe.mpr hlt_symm).trans_eq ht'_coe
      have h2 : (γ₂.symm t : ℝ) < (t : ℝ) + δ / 2 := by
        have hdist :=
          (ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ₂ ht'T).trans_lt
            ((ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt y z T γ₂).trans_lt
              hγ₂)
        have habs : |(γ₂ t' : ℝ) - (t' : ℝ)| < δ / 2 := hdist.trans_le (min_le_right _ _)
        have hlt_symm : γ₂.symm t < t' := by
          rw [← γ₂.lt_iff_lt, γ₂.apply_symm_apply, ← NNReal.coe_lt_coe]
          linarith [(abs_lt.mp habs).1]
        exact (NNReal.coe_lt_coe.mpr hlt_symm).trans_eq ht'_coe
      have hmax1 : max (γ₁.symm t : ℝ) (γ₂.symm t : ℝ) < (t : ℝ) + δ / 2 := max_lt h1 h2
      have hmax2 : max (t : ℝ) (max (γ₁.symm t : ℝ) (γ₂.symm t : ℝ)) < (t : ℝ) + δ / 2 :=
        max_lt (by linarith) hmax1
      simpa [s, NNReal.coe_max] using hmax2
    have hsT : s ≤ T := by
      rw [← NNReal.coe_le_coe]
      have hTcoe : (T : ℝ) = (t : ℝ) + δ / 2 + 1 := by
        dsimp only [T]; rw [NNReal.coe_add, ht'_coe]; push_cast; rfl
      linarith
    have hγ₁s_ge : t ≤ γ₁ s := by
      rw [← γ₁.apply_symm_apply t]
      exact γ₁.monotone ((le_max_left _ _).trans (le_max_right _ _))
    have hγ₂s_ge : t ≤ γ₂ s := by
      rw [← γ₂.apply_symm_apply t]
      exact γ₂.monotone ((le_max_right _ _).trans (le_max_right _ _))
    have hγ₁s_lt : (γ₁ s : ℝ) < (t : ℝ) + δ := by
      have hdist :=
        (ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ₁ hsT).trans_lt
          ((ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt x z T γ₁).trans_lt
            hγ₁)
      have habs : |(γ₁ s : ℝ) - (s : ℝ)| < δ / 2 := hdist.trans_le (min_le_right _ _)
      linarith [(abs_lt.mp habs).2, hs_le_half]
    have hγ₂s_lt : (γ₂ s : ℝ) < (t : ℝ) + δ := by
      have hdist :=
        (ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ₂ hsT).trans_lt
          ((ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt y z T γ₂).trans_lt
            hγ₂)
      have habs : |(γ₂ s : ℝ) - (s : ℝ)| < δ / 2 := hdist.trans_le (min_le_right _ _)
      linarith [(abs_lt.mp habs).2, hs_le_half]
    have hx_close : dist (x (γ₁ s)) (x t) < d₀ / 4 := by
      refine hball₁ hγ₁s_ge ?_
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hγ₁s_ge))]
      linarith [min_le_left δ₁ δ₂]
    have hy_close : dist (y (γ₂ s)) (y t) < d₀ / 4 := by
      refine hball₂ hγ₂s_ge ?_
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hγ₂s_ge))]
      linarith [min_le_right δ₁ δ₂]
    have hzx : dist (z s) (x (γ₁ s)) < d₀ / 4 := by
      rw [dist_comm]
      exact ((ProbabilityTheory.SkorokhodSpace.dist_le_distSupAt x z γ₁ hsT).trans_lt
        ((ProbabilityTheory.SkorokhodSpace.distSupAt_le_skorokhodCostAt x z T γ₁).trans_lt
          hγ₁)).trans_le (min_le_left _ _)
    have hzy : dist (z s) (y (γ₂ s)) < d₀ / 4 := by
      rw [dist_comm]
      exact ((ProbabilityTheory.SkorokhodSpace.dist_le_distSupAt y z γ₂ hsT).trans_lt
        ((ProbabilityTheory.SkorokhodSpace.distSupAt_le_skorokhodCostAt y z T γ₂).trans_lt
          hγ₂)).trans_le (min_le_left _ _)
    have htri : d₀ ≤ dist (z s) (x (γ₁ s)) + dist (x (γ₁ s)) (x t) +
        (dist (z s) (y (γ₂ s)) + dist (y (γ₂ s)) (y t)) := by
      calc d₀ = dist (x t) (y t) := rfl
        _ ≤ dist (x t) (z s) + dist (z s) (y t) := dist_triangle _ _ _
        _ ≤ (dist (x t) (x (γ₁ s)) + dist (x (γ₁ s)) (z s)) +
              (dist (z s) (y (γ₂ s)) + dist (y (γ₂ s)) (y t)) :=
            add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)
        _ = dist (z s) (x (γ₁ s)) + dist (x (γ₁ s)) (x t) +
              (dist (z s) (y (γ₂ s)) + dist (y (γ₂ s)) (y t)) := by
          rw [dist_comm (x t) (x (γ₁ s)), dist_comm (x (γ₁ s)) (z s)]
          ring
    linarith
  exact Filter.not_neBot.mpr hdisj.eq_bot hne

private theorem t2Space_of_isInducing_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    (hf : Topology.IsInducing f) (hinj : Function.Injective f) : T2Space X := by
  rw [t2_iff_nhds]
  intro x y hne
  exact hinj (eq_of_nhds_neBot ((hne.map f).mono
    (Filter.map_inf_le.trans (inf_le_inf hf.continuous.continuousAt hf.continuous.continuousAt))))

namespace MonotoneCadlagHalfLine

theorem toSkorokhod_injective : Function.Injective toSkorokhod := by
  intro z₁ z₂ h
  cases z₁; cases z₂; simp_all

instance instFunLike : FunLike MonotoneCadlagHalfLine ℝ≥0 ℝ where
  coe z := z.toSkorokhod
  coe_injective _ _ h := toSkorokhod_injective (DFunLike.coe_injective h)

@[ext]
theorem ext {z₁ z₂ : MonotoneCadlagHalfLine} (h : ∀ t : ℝ≥0, z₁ t = z₂ t) : z₁ = z₂ :=
  DFunLike.ext z₁ z₂ h

@[simp]
theorem map_zero (z : MonotoneCadlagHalfLine) : z 0 = 0 := z.map_zero'

theorem monotone (z : MonotoneCadlagHalfLine) : Monotone z := z.monotone'

theorem nonneg (z : MonotoneCadlagHalfLine) (t : ℝ≥0) : 0 ≤ z t := by
  simpa using z.monotone (OrderBot.bot_le t)

/-- The constant zero monotone càdlàg path. -/
instance instZero : Zero MonotoneCadlagHalfLine where
  zero := ⟨0, rfl, fun _ _ _ ↦ le_rfl⟩

@[simp]
theorem zero_apply (t : ℝ≥0) : (0 : MonotoneCadlagHalfLine) t = 0 := rfl

instance instInhabited : Inhabited MonotoneCadlagHalfLine := ⟨0⟩

instance instTopologicalSpace : TopologicalSpace MonotoneCadlagHalfLine :=
  TopologicalSpace.induced toSkorokhod inferInstance

theorem isInducing_toSkorokhod : Topology.IsInducing toSkorokhod := ⟨rfl⟩

instance instT2Space : T2Space MonotoneCadlagHalfLine := by
  have : T2Space (ProbabilityTheory.SkorokhodSpace ℝ) := skorokhodSpace_t2
  exact t2Space_of_isInducing_injective isInducing_toSkorokhod toSkorokhod_injective

instance instSecondCountableTopology : SecondCountableTopology MonotoneCadlagHalfLine :=
  isInducing_toSkorokhod.secondCountableTopology

instance instMeasurableSpace : MeasurableSpace MonotoneCadlagHalfLine :=
  borel MonotoneCadlagHalfLine

instance instBorelSpace : BorelSpace MonotoneCadlagHalfLine := ⟨rfl⟩

end MonotoneCadlagHalfLine

/-- Trajectory space $\Upsilon$ of coupled PDMP paths $(z, x, u)$ satisfying the stoichiometric
balance $x(t) = \hat{x}_0 + \sum_\alpha z_\alpha(t) \xi_\alpha$ and the integral ODE
$u(t) = \hat{u}_0 + \int_0^t A(u(s), x(s))\,ds$. -/
structure PdmpTrajectory {M d m : ℕ} (sys : PdmpSystem M d m) where
  /-- Integrated reaction fluxes $z = (z_\alpha)_{\alpha \in \mathscr{R}}$. -/
  flux : Fin M → MonotoneCadlagHalfLine
  /-- Species concentration path $x \in \mathcal{D}([0, \infty), \mathbb{R}^d)$. -/
  conc : ProbabilityTheory.SkorokhodSpace (Fin d → ℝ)
  /-- Continuous slow variable path $u \in C([0, \infty), \mathbb{R}^m)$. -/
  slow : C(ℝ≥0, Fin m → ℝ)
  /-- Stoichiometric balance $x_i(t) = \hat{x}_{0,i} + \sum_\alpha z_\alpha(t) \xi_\alpha^i$. -/
  conc_eq : ∀ (t : ℝ≥0) (i : Fin d),
    conc t i = sys.initConc i + ∑ α : Fin M, flux α t * sys.stoich α i
  /-- Integral form of the slow ODE $u_j(t) = \hat{u}_{0,j} + \int_0^t A_j(u(s), x(s))\,ds$. -/
  slow_eq : ∀ (t : ℝ≥0) (j : Fin m),
    slow t j = sys.initSlow j +
      ∫ s in (0 : ℝ)..(t : ℝ), sys.drift (slow (Real.toNNReal s)) (conc (Real.toNNReal s)) j

namespace PdmpTrajectory

variable {M d m : ℕ} {sys : PdmpSystem M d m}

/-- Canonical embedding of `PdmpTrajectory sys` into
$\tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)^M \times \mathcal{D}([0, \infty), \mathbb{R}^d)
\times C(\mathbb{R}_{\ge 0}, \mathbb{R}^m)$. -/
@[expose]
def embed (ω : PdmpTrajectory sys) :
    (Fin M → MonotoneCadlagHalfLine) ×
      ProbabilityTheory.SkorokhodSpace (Fin d → ℝ) × C(ℝ≥0, Fin m → ℝ) :=
  (ω.flux, ω.conc, ω.slow)

/-- Definitional expansion of `PdmpTrajectory.embed`. -/
theorem embed_def (ω : PdmpTrajectory sys) : ω.embed = (ω.flux, ω.conc, ω.slow) := rfl

/-- Injectivity of `PdmpTrajectory.embed`. -/
theorem embed_injective : Function.Injective (embed (sys := sys)) := by
  intro ω₁ ω₂ h
  cases ω₁; cases ω₂
  simp only [embed, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

@[ext]
theorem ext {ω₁ ω₂ : PdmpTrajectory sys} (hz : ω₁.flux = ω₂.flux)
    (hx : ω₁.conc = ω₂.conc) (hu : ω₁.slow = ω₂.slow) : ω₁ = ω₂ :=
  embed_injective (by simp [embed, hz, hx, hu])

instance instTopologicalSpace : TopologicalSpace (PdmpTrajectory sys) :=
  TopologicalSpace.induced embed inferInstance

theorem isInducing_embed : Topology.IsInducing (embed (sys := sys)) := ⟨rfl⟩

instance instT2Space : T2Space (PdmpTrajectory sys) := by
  have : T2Space (ProbabilityTheory.SkorokhodSpace (Fin d → ℝ)) := skorokhodSpace_t2
  exact t2Space_of_isInducing_injective isInducing_embed embed_injective

instance instMeasurableSpace : MeasurableSpace (PdmpTrajectory sys) :=
  borel (PdmpTrajectory sys)

instance instBorelSpace : BorelSpace (PdmpTrajectory sys) := ⟨rfl⟩

end PdmpTrajectory

/-- Billingsley's cutoff function $g_a(t)$ from the Notation section: equal to $1$ on
$(-\infty, a - 1]$, $0$ on $[a, \infty)$, and $a - t$ on $[a - 1, a]$. -/
def billingsleyCutoff (a : ℕ) (t : ℝ) : ℝ :=
  if t ≤ (a : ℝ) - 1 then 1
  else if (a : ℝ) ≤ t then 0
  else (a : ℝ) - t

/-- Agreement of `billingsleyCutoff (a + 2)` on $[0, \infty)$ with
`ProbabilityTheory.SkorokhodSpace.cutoffFn a`. -/
theorem billingsleyCutoff_eq_cutoffFn (a : ℕ) (t : ℝ≥0) :
    billingsleyCutoff (a + 2) (t : ℝ) = ProbabilityTheory.SkorokhodSpace.cutoffFn a t := by
  rw [billingsleyCutoff, ProbabilityTheory.SkorokhodSpace.cutoffFn_def]
  push_cast
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · push Not at h1 h2
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Billingsley's Lipschitz time-rescaling modulus on $[0, t]$:
$\sup_{0 \le s < u \le t} \left|\log \frac{\lambda(u) - \lambda(s)}{u - s}\right|$. -/
@[expose]
def billingsleyModulus (t : ℝ) (lam : ℝ → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ s u : ℝ, 0 ≤ s ∧ s < u ∧ u ≤ t ∧
    r = |Real.log ((lam u - lam s) / (u - s))| }

/-! ### 4. Rate Functionals $\mathcal{I}$ and $\mathcal{J}$ -/

/-- A path $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$ has locally integrable derivative $f'$ on
$[0, \infty)$ if $f'$ is measurable and locally integrable and
$f(t) = f(0) + \int_0^t f'(s)\,ds$ for all $t \ge 0$. -/
@[expose]
def HasLocallyIntegrableDeriv (f : ℝ≥0 → ℝ) (f' : ℝ → ℝ) : Prop :=
  Measurable f' ∧ LocallyIntegrable f' volume ∧
    ∀ t : ℝ≥0, f t = f 0 + ∫ s in (0 : ℝ)..(t : ℝ), f' s

/-- A path $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$ is absolutely continuous on $[0, \infty)$ if it
admits a locally integrable derivative on $[0, \infty)$. -/
@[expose]
def AbsolutelyContinuousHalfLine (f : ℝ≥0 → ℝ) : Prop :=
  ∃ f' : ℝ → ℝ, HasLocallyIntegrableDeriv f f'

/-- Rate functional $\mathcal{I}(y)$ for $M$ independent unit-intensity Poisson processes on
$[0, \infty)$, equal to $\sum_{\alpha} \int_0^\infty \ell(\dot{y}_\alpha(r))\,dr$ when each
$y_\alpha$ is absolutely continuous with derivative $\dot{y}_\alpha$, and $\infty$ otherwise. -/
@[expose]
def poissonRate {M : ℕ} (y : Fin M → MonotoneCadlagHalfLine) : ℝ≥0∞ :=
  ⨅ (ydot : Fin M → ℝ → ℝ) (_ : ∀ α, HasLocallyIntegrableDeriv (y α) (ydot α)),
    ∑ α : Fin M, ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot α r))

/-- Definitional expansion of `poissonRate`. -/
theorem poissonRate_def {M : ℕ} (y : Fin M → MonotoneCadlagHalfLine) :
    poissonRate y =
      ⨅ (ydot : Fin M → ℝ → ℝ) (_ : ∀ α, HasLocallyIntegrableDeriv (y α) (ydot α)),
        ∑ α : Fin M, ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot α r)) :=
  rfl

/-- Singular zero-intensity set $\mathfrak{V}(z, x, u)$ of times $t \ge 0$ where some channel
has nonzero flux derivative $\dot{z}_\alpha(t) \ne 0$ while $\lambda_\alpha(x(t), u(t)) = 0$. -/
@[expose]
def singularRateSet {M d m : ℕ} (sys : PdmpSystem M d m) (ω : PdmpTrajectory sys)
    (zdot : Fin M → ℝ → ℝ) : Set ℝ :=
  { t : ℝ | 0 ≤ t ∧ ∃ α : Fin M,
    zdot α t ≠ 0 ∧ sys.rate α (ω.conc (Real.toNNReal t)) (ω.slow (Real.toNNReal t)) = 0 }

/-- Rate functional $\mathcal{J}(z, x, u)$ on $\Upsilon$, equal to
$\sum_\alpha \int_0^\infty \ell(\dot{z}_\alpha(r) / \lambda_\alpha(x(r), u(r)))
\lambda_\alpha(x(r), u(r))\,dr$ when each $z_\alpha$ is absolutely continuous and the singular
set $\mathfrak{V}$ has Lebesgue measure zero, and $\infty$ otherwise. -/
@[expose]
def pdmpRate {M d m : ℕ} (sys : PdmpSystem M d m) (ω : PdmpTrajectory sys) : ℝ≥0∞ :=
  ⨅ (zdot : Fin M → ℝ → ℝ) (_ : ∀ α, HasLocallyIntegrableDeriv (ω.flux α) (zdot α)),
    ∑ α : Fin M, ∫⁻ r in Set.Ioi (0 : ℝ),
      reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
        (zdot α r)

/-- Definitional expansion of `pdmpRate`. -/
theorem pdmpRate_def {M d m : ℕ} (sys : PdmpSystem M d m) (ω : PdmpTrajectory sys) :
    pdmpRate sys ω =
      ⨅ (zdot : Fin M → ℝ → ℝ) (_ : ∀ α, HasLocallyIntegrableDeriv (ω.flux α) (zdot α)),
        ∑ α : Fin M, ∫⁻ r in Set.Ioi (0 : ℝ),
          reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
            (zdot α r) :=
  rfl

/-- If every density `zdot` for `ω` has a positive-measure singular locus $\mathfrak{V}$, then
`pdmpRate sys ω = ⊤`. -/
theorem pdmpRate_eq_top_of_singular_measure_pos {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω : PdmpTrajectory sys)
    (hsing : ∀ zdot : Fin M → ℝ → ℝ, (∀ α, HasLocallyIntegrableDeriv (ω.flux α) (zdot α)) →
      0 < volume (singularRateSet sys ω zdot ∩ Set.Ioi 0)) :
    pdmpRate sys ω = ⊤ := by
  rw [pdmpRate, iInf_eq_top]
  intro zdot
  rw [iInf_eq_top]
  intro hzdot
  have hpos := hsing zdot hzdot
  have hunion : singularRateSet sys ω zdot ∩ Set.Ioi 0 ⊆
      ⋃ α : Fin M, { r ∈ Set.Ioi (0 : ℝ) |
        reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
          (zdot α r) = ⊤ } := by
    intro r ⟨⟨_, α, hne, hrate⟩, hrpos⟩
    refine Set.mem_iUnion.mpr ⟨α, hrpos, ?_⟩
    rw [hrate, reactionCostENN_zero_of_ne_zero hne]
  have hex : ∃ α : Fin M, 0 < volume { r ∈ Set.Ioi (0 : ℝ) |
      reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
        (zdot α r) = ⊤ } := by
    by_contra! hall
    have hzero : volume (⋃ α : Fin M, { r ∈ Set.Ioi (0 : ℝ) |
        reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
          (zdot α r) = ⊤ }) = 0 :=
      measure_iUnion_null fun α ↦ nonpos_iff_eq_zero.mp (hall α)
    exact (lt_of_lt_of_le hpos ((measure_mono hunion).trans_eq hzero)).false
  obtain ⟨α₀, hα₀⟩ := hex
  set f : ℝ → ℝ≥0∞ := fun r ↦
    reactionCostENN (sys.rate α₀ (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
      (zdot α₀ r)
  set S : Set ℝ := { r ∈ Set.Ioi (0 : ℝ) | f r = ⊤ }
  have hconc_meas : Measurable ω.conc :=
    (ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
      ω.conc.isRightContinuous).measurable
  have hrate_cont : Continuous fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ sys.rate α₀ p.1 p.2 := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hden : (0 : ℝ) < 2 * (sys.lipschitzConst + 1) := by linarith [sys.lipschitzConst_nonneg]
    refine ⟨ε / (2 * (sys.lipschitzConst + 1)), div_pos hε hden, fun q hq ↦ ?_⟩
    rw [Real.dist_eq]
    have hlip := sys.rate_lipschitz α₀ q.1 q.2 p.1 p.2
    have h1 : ‖q.1 - p.1‖ < ε / (2 * (sys.lipschitzConst + 1)) :=
      (le_max_left _ _).trans_lt hq
    have h2 : ‖q.2 - p.2‖ < ε / (2 * (sys.lipschitzConst + 1)) :=
      (le_max_right _ _).trans_lt hq
    have hsum : ‖q.2 - p.2‖ + ‖q.1 - p.1‖ < ε / (sys.lipschitzConst + 1) := by
      have heq : ε / (2 * (sys.lipschitzConst + 1)) + ε / (2 * (sys.lipschitzConst + 1)) =
          ε / (sys.lipschitzConst + 1) := by
        have hC1 : sys.lipschitzConst + 1 ≠ 0 := by linarith [sys.lipschitzConst_nonneg]
        field_simp [hden.ne', hC1]
        ring
      linarith
    have hbound : sys.lipschitzConst * (‖q.2 - p.2‖ + ‖q.1 - p.1‖) < ε := by
      have hC : sys.lipschitzConst < sys.lipschitzConst + 1 := by linarith
      have hnn : 0 ≤ ‖q.2 - p.2‖ + ‖q.1 - p.1‖ := by positivity
      calc sys.lipschitzConst * (‖q.2 - p.2‖ + ‖q.1 - p.1‖)
          ≤ (sys.lipschitzConst + 1) * (‖q.2 - p.2‖ + ‖q.1 - p.1‖) :=
            mul_le_mul_of_nonneg_right hC.le hnn
        _ < (sys.lipschitzConst + 1) * (ε / (sys.lipschitzConst + 1)) :=
            mul_lt_mul_of_pos_left hsum (by linarith [sys.lipschitzConst_nonneg])
        _ = ε := mul_div_cancel₀ _ (by linarith [sys.lipschitzConst_nonneg])
    exact lt_of_le_of_lt hlip hbound
  have hf_meas : Measurable f := by
    have hlam_meas : Measurable fun r : ℝ ↦
        sys.rate α₀ (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)) :=
      hrate_cont.measurable.comp
        ((hconc_meas.comp continuous_real_toNNReal.measurable).prodMk
          (ω.slow.continuous.measurable.comp continuous_real_toNNReal.measurable))
    have hq_meas : Measurable (zdot α₀) := (hzdot α₀).1
    dsimp only [f, reactionCostENN]
    refine Measurable.ite (measurableSet_lt hq_meas measurable_const) measurable_const ?_
    refine Measurable.ite (measurableSet_le hlam_meas measurable_const) ?_ ?_
    · exact Measurable.ite (measurableSet_eq_fun hq_meas measurable_const)
        measurable_const measurable_const
    · refine ENNReal.measurable_ofReal.comp ?_
      dsimp only [reactionCost]
      refine Measurable.ite (measurableSet_le hlam_meas measurable_const) measurable_const ?_
      refine hlam_meas.mul ?_
      have hdiv : Measurable fun r : ℝ ↦ zdot α₀ r /
          sys.rate α₀ (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)) :=
        hq_meas.div hlam_meas
      dsimp only [poissonEntropy]
      exact Measurable.ite (measurableSet_le hdiv measurable_const)
        (Measurable.ite (measurableSet_eq_fun hdiv measurable_const)
          measurable_const measurable_const)
        (((hdiv.mul (Real.measurable_log.comp hdiv)).sub hdiv).add measurable_const)
  have hS_meas : MeasurableSet S := measurableSet_Ioi.inter (hf_meas (measurableSet_singleton ⊤))
  have hS_sub : S ⊆ Set.Ioi (0 : ℝ) := fun _ hr ↦ hr.1
  have htop : ∫⁻ r in Set.Ioi (0 : ℝ), f r = ⊤ := by
    rw [eq_top_iff]
    calc (⊤ : ℝ≥0∞)
        = ⊤ * volume S := (ENNReal.top_mul hα₀.ne').symm
      _ = ∫⁻ _ in S, (⊤ : ℝ≥0∞) := (setLIntegral_const S ⊤).symm
      _ = ∫⁻ r in S, f r := setLIntegral_congr_fun hS_meas fun r hr ↦ hr.2.symm
      _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ), f r := lintegral_mono_set hS_sub
  rw [eq_top_iff]
  exact htop.ge.trans (Finset.single_le_sum
    (f := fun α : Fin M ↦ ∫⁻ r in Set.Ioi (0 : ℝ),
      reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
        (zdot α r))
    (fun _ _ ↦ OrderBot.bot_le _) (Finset.mem_univ α₀))

/-- On the complement of a null singular set $\mathfrak{V}(z, x, u)$ for non-negative densities
$\dot{z}_\alpha \ge 0$, the integral over $\mathbb{R}_+$ agrees with the integral over
$\mathbb{R}_+ \setminus \mathfrak{V}$. -/
theorem pdmpRate_eq_lintegral_diff_singular {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω : PdmpTrajectory sys) (zdot : Fin M → ℝ → ℝ)
    (hnull : volume (singularRateSet sys ω zdot) = 0) :
    (∑ α : Fin M, ∫⁻ r in Set.Ioi (0 : ℝ),
        reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
          (zdot α r)) =
      ∑ α : Fin M, ∫⁻ r in (Set.Ioi (0 : ℝ) \ singularRateSet sys ω zdot),
        reactionCostENN (sys.rate α (ω.conc (Real.toNNReal r)) (ω.slow (Real.toNNReal r)))
          (zdot α r) := by
  have hae : (Set.Ioi (0 : ℝ) \ singularRateSet sys ω zdot : Set ℝ) =ᵐ[volume] Set.Ioi (0 : ℝ) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · simp
    · exact measure_mono_null (fun r hr ↦ by
        simp only [Set.mem_sdiff, not_and, Classical.not_not] at hr
        exact hr.2 hr.1) hnull
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Measure.restrict_congr_set hae]

end Papers.arxiv_2406_12493

