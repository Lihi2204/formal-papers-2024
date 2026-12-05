module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Umar B. Niazi, Jung-Hoon Cho, Munther A.
   Dahleh, Roy Dong, Cathy Wu, "Eco-driving Incentive Mechanisms for Mitigating Emissions in
   Urban Transportation", arXiv:2410.07952 (v1), https://arxiv.org/abs/2410.07952. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07952.FirstBest
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import PaperLib.Optimization.GameTheory.NashEquilibrium
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Second-Best Eco-Driving Incentive Mechanism

This module formalizes Section 5 ("Second-best Eco-driving Incentive Mechanism") and Appendix A.1
of Niazi, Cho, Dahleh, Dong, and Wu (2025), *Eco-driving Incentive Mechanisms for Mitigating
Emissions in Urban Transportation* (`arXiv:2410.07952v1`).

## Main declarations

- `Papers.arxiv_2410_07952.IsTruthful`,
  `Papers.arxiv_2410_07952.IsIncentiveCompatible`: strategic truthfulness (`def:IC`, `eq:IC-def`)
  and ex-post incentive compatibility (truthfulness and obedience).
- `Papers.arxiv_2410_07952.reportingCost`,
  `Papers.arxiv_2410_07952.reportingMargin`: driver `i`'s realized incentivized cost under
  report `t` when true type is `t` (`\ell_i(f(t, \theta_{-i}), t, u_i(t, \theta_{-i}))`), and
  its emission-minus-travel-time margin $x_i(f(t, \theta_{-i})) - y_i(f(t, \theta_{-i}))$.
- `Papers.arxiv_2410_07952.isTruthful_iff_concaveOn_and_supergradient`,
  `Papers.arxiv_2410_07952.isTruthful_of_concaveOn_of_hasDerivWithinAt`,
  `Papers.arxiv_2410_07952.reportingCost_derivWithin_eq_of_isTruthful_interior`,
  `Papers.arxiv_2410_07952.reportingCost_derivWithin_eq_of_isTruthful`: exact Myerson-type
  supergradient equivalence for truthfulness, sufficiency under differentiability and concavity,
  repaired interior necessity, and repaired boundary necessity under endpoint continuity of the
  emission-minus-travel-time margin, together with the differential identity (`main.tex:608`).
- `Papers.arxiv_2410_07952.secondBestRate`,
  `Papers.arxiv_2410_07952.secondBestFeasibleSet`,
  `Papers.arxiv_2410_07952.IsSecondBestOptimal`: second-best incentive rate
  $|\D_{a_i} y_i(a)|_+$, second-best feasible set, and optimal second-best EDIM.
- `Papers.arxiv_2410_07952.isObedient_of_secondBestRate`,
  `Papers.arxiv_2410_07952.isTruthful_of_const_mechanism`,
  `Papers.arxiv_2410_07952.isIncentiveCompatible_of_secondBestOptimal`,
  `Papers.arxiv_2410_07952.exists_isSecondBestOptimal`: Theorem 2 (`main.tex:639-660`) proving
  obedience, truthfulness, incentive compatibility, and existence of optimal second-best EDIMs.
- `Papers.arxiv_2410_07952.firstBestEquivRate_le_secondBestRate`,
  `Papers.arxiv_2410_07952.secondBestMinEmissions_ge_firstBest`,
  `Papers.arxiv_2410_07952.exists_edgNashEquilibrium_of_secondBest`: Section 5.2 budget
  comparison (`|\D_{a_i} y_i|_+ \ge |\D_{a_i} c_i|_+$`), emission gap between first-best and
  second-best formulations, and Nash equilibrium existence under the second-best mechanism.

## Source correspondence

- `main.tex` (`arXiv:2410.07952v1`):
  - Section 5.1 (`\label{def:IC}`, differential equation L608, Appendix A.1 `\label{eq:IC-def2}`):
    `IsTruthful`, `reportingCost`, `reportingMargin`,
    `isTruthful_iff_concaveOn_and_supergradient`, `isTruthful_of_concaveOn_of_hasDerivWithinAt`,
    `reportingCost_derivWithin_eq_of_isTruthful_interior`,
    `reportingCost_derivWithin_eq_of_isTruthful`, `incentiveBenefit_derivWithin_eq_of_isTruthful`.
  - Section 5.2 (`\label{eq:mech-implementable}`, Theorem 2 L639–660,
    budget comparison L666–671, Nash equilibrium compliance L679–683): `IsIncentiveCompatible`,
    `secondBestRate`, `secondBestFeasibleSet`, `IsSecondBestOptimal`,
    `isObedient_of_secondBestRate`, `isTruthful_of_const_mechanism`,
    `isIncentiveCompatible_of_secondBestOptimal`, `exists_isSecondBestOptimal`,
    `firstBestEquivRate_le_secondBestRate`, `secondBestMinEmissions_ge_firstBest`,
    `exists_bestResponse_ge_of_secondBest`, `exists_edgNashEquilibrium_of_secondBest`.

## Formalization Notes

- Proposition 2 (`\label{prop:IC-char}`, `main.tex:596-603`, Appendix A.1 `main.tex:837-869`)
  claims that truthfulness is equivalent to concavity of `reportingCost` plus the everywhere
  derivative identity $\D_{\theta_i} \ell_i = x_i(f) - y_i(f)$ on `[0, 1]`. Two failure modes
  prevent literal necessity: (i) a truthful piecewise-constant mechanism can have a concave,
  non-differentiable `reportingCost`; (ii) even when `reportingCost` is smooth (`C^\infty`) and
  concave on `[0, 1]`, a boundary jump of `f` at `0` or `1` can leave `reportingCost` truthful
  with $\D_{\theta_i} \ell_i \ne x_i(f) - y_i(f)$ at the endpoint. Both failure modes are
  witnessed in `Papers/arxiv_2410_07952/SimulationModel.lean`, while this module provides the
  exact supergradient equivalence, interior necessity, endpoint-continuous necessity, and
  differentiable sufficiency.
- Theorem 2 (`main.tex:648`) uses the intermediate inequality $\tau_i \ge (1 - \theta_i)\tau_i$,
  which reverses when $\tau_i < 0$; the theorem statement remains true via a sign case split on
  $\tau_i$.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2410_07952

/-! ### Truthfulness and Incentive Compatibility Definitions -/

section TruthfulnessDefs

/-- Given driver types and actions, a mechanism `(f, u)` is *truthful* if no driver can strictly
reduce her incentivized cost by misreporting her type `θhat` when all other drivers report
`θ_{-i}`. -/
@[expose] def IsTruthful {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (f u : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ i, ∀ θ ∈ typeSpace ι, ∀ θhati ∈ Set.Icc (0 : ℝ) 1,
    incentivizedCost x y i (f θ) (θ i) (u θ i) ≤
      incentivizedCost x y i (f (Function.update θ i θhati)) (θ i) (u (Function.update θ i θhati) i)

/-- Definitional equality for `IsTruthful`. -/
theorem isTruthful_def {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (f u : (ι → ℝ) → (ι → ℝ)) :
    IsTruthful x y f u =
      (∀ i, ∀ θ ∈ typeSpace ι, ∀ θhati ∈ Set.Icc (0 : ℝ) 1,
        incentivizedCost x y i (f θ) (θ i) (u θ i) ≤
          incentivizedCost x y i (f (Function.update θ i θhati)) (θ i)
            (u (Function.update θ i θhati) i)) :=
  rfl

/-- Logical characterization of `IsTruthful` directly in terms of `nominalCost` and incentive
payments `u · f`. -/
@[simp, grind =]
theorem isTruthful_iff {ι : Type*} [DecidableEq ι] {x y : ι → (ι → ℝ) → ℝ}
    {f u : (ι → ℝ) → (ι → ℝ)} :
    IsTruthful x y f u ↔
      ∀ i, ∀ θ ∈ typeSpace ι, ∀ θhati ∈ Set.Icc (0 : ℝ) 1,
        nominalCost x y i (f θ) (θ i) - u θ i * f θ i ≤
          nominalCost x y i (f (Function.update θ i θhati)) (θ i) -
            u (Function.update θ i θhati) i * f (Function.update θ i θhati) i :=
  Iff.rfl

/-- Driver `i`'s realized incentivized cost $\ell_i(f(t, \theta_{-i}), t, u_i(t, \theta_{-i}))$ as
a univariate function of reported/true type `t ∈ [0, 1]`. -/
@[expose] noncomputable def reportingCost {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (f u : (ι → ℝ) → (ι → ℝ)) (i : ι) (θ : ι → ℝ) (t : ℝ) : ℝ :=
  incentivizedCost x y i (f (Function.update θ i t)) t (u (Function.update θ i t) i)

/-- Definitional equality for `reportingCost`. -/
theorem reportingCost_def {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (f u : (ι → ℝ) → (ι → ℝ)) (i : ι) (θ : ι → ℝ) (t : ℝ) :
    reportingCost x y f u i θ t =
      incentivizedCost x y i (f (Function.update θ i t)) t (u (Function.update θ i t) i) :=
  rfl

/-- Pointwise evaluation formula for `reportingCost`. -/
@[simp, grind =]
theorem reportingCost_apply {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (f u : (ι → ℝ) → (ι → ℝ)) (i : ι) (θ : ι → ℝ) (t : ℝ) :
    reportingCost x y f u i θ t =
      t * x i (f (Function.update θ i t)) + (1 - t) * y i (f (Function.update θ i t)) -
        u (Function.update θ i t) i * f (Function.update θ i t) i :=
  rfl

/-- Difference `x_i(f(t, θ_{-i})) - y_i(f(t, θ_{-i}))` appearing in the Myerson supergradient
identity for truthfulness. -/
@[expose] noncomputable def reportingMargin {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (f : (ι → ℝ) → (ι → ℝ)) (i : ι) (θ : ι → ℝ) (t : ℝ) : ℝ :=
  x i (f (Function.update θ i t)) - y i (f (Function.update θ i t))

/-- Definitional equality for `reportingMargin`. -/
theorem reportingMargin_def {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (f : (ι → ℝ) → (ι → ℝ)) (i : ι) (θ : ι → ℝ) (t : ℝ) :
    reportingMargin x y f i θ t =
      x i (f (Function.update θ i t)) - y i (f (Function.update θ i t)) :=
  rfl

/-- Pointwise evaluation formula for `reportingMargin`. -/
@[simp, grind =]
theorem reportingMargin_apply {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (f : (ι → ℝ) → (ι → ℝ)) (i : ι) (θ : ι → ℝ) (t : ℝ) :
    reportingMargin x y f i θ t =
      x i (f (Function.update θ i t)) - y i (f (Function.update θ i t)) :=
  rfl

/-- Ex-post incentive compatibility: `(f, u)` is truthful everywhere on `typeSpace ι` and obedient
for every type profile `θ ∈ typeSpace ι`. -/
@[expose] def IsIncentiveCompatible {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (f u : (ι → ℝ) → (ι → ℝ)) : Prop :=
  IsTruthful x y f u ∧ ∀ θ ∈ typeSpace ι, IsObedient x y f u θ

/-- Definitional equality for `IsIncentiveCompatible`. -/
theorem isIncentiveCompatible_def {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (f u : (ι → ℝ) → (ι → ℝ)) :
    IsIncentiveCompatible x y f u =
      (IsTruthful x y f u ∧ ∀ θ ∈ typeSpace ι, IsObedient x y f u θ) :=
  rfl

/-- Logical characterization of `IsIncentiveCompatible`. -/
@[simp, grind =]
theorem isIncentiveCompatible_iff {ι : Type*} [DecidableEq ι] {x y : ι → (ι → ℝ) → ℝ}
    {f u : (ι → ℝ) → (ι → ℝ)} :
    IsIncentiveCompatible x y f u ↔ IsTruthful x y f u ∧ ∀ θ ∈ typeSpace ι, IsObedient x y f u θ :=
  Iff.rfl

end TruthfulnessDefs

/-! ### Proposition 2 (`prop:IC-char`): Truthfulness via Concavity and Supergradients -/

section TruthfulnessChar

variable {ι : Type*} [DecidableEq ι]

/-- Envelope decomposition: truthfulness along the `i`-th coordinate profile `(θ_{-i})` holds if and
only if `reportingMargin x y f i θ tHat` is a supergradient of `reportingCost x y f u i θ` at
every `tHat ∈ [0, 1]`. -/
theorem isTruthful_iff_supergradient {x y : ι → (ι → ℝ) → ℝ} {f u : (ι → ℝ) → (ι → ℝ)} :
    IsTruthful x y f u ↔
      ∀ i, ∀ θ ∈ typeSpace ι, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ tHat ∈ Set.Icc (0 : ℝ) 1,
        reportingCost x y f u i θ t ≤
          reportingCost x y f u i θ tHat + (t - tHat) * reportingMargin x y f i θ tHat := by
  constructor
  · intro htr i θ hθ t ht tHat htHat
    have hθ' : Function.update θ i t ∈ typeSpace ι := update_mem_typeSpace hθ ht
    have hspec := htr i (Function.update θ i t) hθ' tHat htHat
    simp only [Function.update_idem, Function.update_self] at hspec
    simp only [reportingCost_apply, reportingMargin_apply]
    simp only [incentivizedCost_apply, nominalCost_apply] at hspec
    linarith
  · intro hsg i θ hθ θhati hhati
    have hti : θ i ∈ Set.Icc (0 : ℝ) 1 := (mem_typeSpace_iff.mp hθ) i
    have hspec := hsg i θ hθ (θ i) hti θhati hhati
    simp only [reportingCost_apply, reportingMargin_apply, Function.update_eq_self] at hspec
    simp only [incentivizedCost_apply, nominalCost_apply]
    linarith

/-- Exact supergradient truthfulness characterization: `(f, u)` is truthful if and only if for
every driver `i` and type profile `θ ∈ typeSpace ι`, the indirect cost
`t ↦ reportingCost x y f u i θ t` is concave on `[0, 1]` and `reportingMargin x y f i θ tHat`
satisfies the supergradient inequality at every `tHat ∈ [0, 1]`. -/
theorem isTruthful_iff_concaveOn_and_supergradient {x y : ι → (ι → ℝ) → ℝ}
    {f u : (ι → ℝ) → (ι → ℝ)} :
    IsTruthful x y f u ↔
      ∀ i, ∀ θ ∈ typeSpace ι,
        ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (reportingCost x y f u i θ) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ tHat ∈ Set.Icc (0 : ℝ) 1,
            reportingCost x y f u i θ t ≤
              reportingCost x y f u i θ tHat + (t - tHat) * reportingMargin x y f i θ tHat := by
  rw [isTruthful_iff_supergradient]
  constructor
  · intro hsg i θ hθ
    refine ⟨⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ ?_⟩, hsg i θ hθ⟩
    let z : ℝ := a * s + b * t
    have hz : z ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hs ht ha hb hab
    have hsz := hsg i θ hθ s hs z hz
    have htz := hsg i θ hθ t ht z hz
    simp only [smul_eq_mul]
    have hm : a * (s - z) + b * (t - z) = 0 := by
      have : z = a * s + b * t := rfl
      calc
        a * (s - z) + b * (t - z)
            = (a * s + b * t) - (a + b) * z := by ring
        _ = z - 1 * z := by rw [hab, this]
        _ = 0 := by ring
    have ha_mul := mul_le_mul_of_nonneg_left hsz ha
    have hb_mul := mul_le_mul_of_nonneg_left htz hb
    have hadd := add_le_add ha_mul hb_mul
    have hrhs :
        a * (reportingCost x y f u i θ z + (s - z) * reportingMargin x y f i θ z) +
          b * (reportingCost x y f u i θ z + (t - z) * reportingMargin x y f i θ z) =
        reportingCost x y f u i θ z := by
      calc
        a * (reportingCost x y f u i θ z + (s - z) * reportingMargin x y f i θ z) +
            b * (reportingCost x y f u i θ z + (t - z) * reportingMargin x y f i θ z)
            = (a + b) * reportingCost x y f u i θ z +
              (a * (s - z) + b * (t - z)) * reportingMargin x y f i θ z := by ring
        _ = 1 * reportingCost x y f u i θ z + 0 * reportingMargin x y f i θ z := by
            rw [hab, hm]
        _ = reportingCost x y f u i θ z := by ring
    exact hadd.trans_eq hrhs
  · intro h i θ hθ
    exact (h i θ hθ).2

/-- Sufficiency half of truthfulness characterization: if for every `i` and `θ ∈ Θ`,
`reportingCost` is concave on `[0, 1]` and has derivative within `[0, 1]` equal to
`reportingMargin`, then `(f, u)` is truthful. -/
theorem isTruthful_of_concaveOn_of_hasDerivWithinAt {x y : ι → (ι → ℝ) → ℝ}
    {f u : (ι → ℝ) → (ι → ℝ)}
    (hconc : ∀ i, ∀ θ ∈ typeSpace ι, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (reportingCost x y f u i θ))
    (hderiv : ∀ i, ∀ θ ∈ typeSpace ι, ∀ tHat ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (reportingCost x y f u i θ) (reportingMargin x y f i θ tHat)
        (Set.Icc (0 : ℝ) 1) tHat) :
    IsTruthful x y f u := by
  rw [isTruthful_iff_supergradient]
  intro i θ hθ t ht tHat htHat
  rcases lt_trichotomy t tHat with hlt | rfl | hgt
  · have hle : reportingMargin x y f i θ tHat ≤
        slope (reportingCost x y f u i θ) t tHat :=
      (hconc i θ hθ).le_slope_of_hasDerivWithinAt ht htHat hlt (hderiv i θ hθ tHat htHat)
    rw [slope_def_field] at hle
    have hpos : 0 < tHat - t := sub_pos.mpr hlt
    have hmul : reportingMargin x y f i θ tHat * (tHat - t) ≤
        reportingCost x y f u i θ tHat - reportingCost x y f u i θ t :=
      (le_div_iff₀ hpos).mp hle
    linarith
  · linarith
  · have hle : slope (reportingCost x y f u i θ) tHat t ≤
        reportingMargin x y f i θ tHat :=
      (hconc i θ hθ).slope_le_of_hasDerivWithinAt htHat ht hgt (hderiv i θ hθ tHat htHat)
    rw [slope_def_field] at hle
    have hpos : 0 < t - tHat := sub_pos.mpr hgt
    have hmul : reportingCost x y f u i θ t - reportingCost x y f u i θ tHat ≤
        reportingMargin x y f i θ tHat * (t - tHat) :=
      (div_le_iff₀ hpos).mp hle
    linarith

/-- Convenient corollary of `isTruthful_of_concaveOn_of_hasDerivWithinAt` stated with
`DifferentiableOn` and `derivWithin`. -/
theorem isTruthful_of_concaveOn_of_derivWithin_eq {x y : ι → (ι → ℝ) → ℝ}
    {f u : (ι → ℝ) → (ι → ℝ)}
    (hconc : ∀ i, ∀ θ ∈ typeSpace ι, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (reportingCost x y f u i θ))
    (hdiff : ∀ i, ∀ θ ∈ typeSpace ι,
      DifferentiableOn ℝ (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ i, ∀ θ ∈ typeSpace ι, ∀ tHat ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) tHat =
        reportingMargin x y f i θ tHat) :
    IsTruthful x y f u := by
  refine isTruthful_of_concaveOn_of_hasDerivWithinAt hconc fun i θ hθ tHat htHat ↦ ?_
  have hd := ((hdiff i θ hθ) tHat htHat).hasDerivWithinAt
  rwa [hderiv i θ hθ tHat htHat] at hd

/-- Repaired interior necessity for truthfulness: if `(f, u)` is truthful and `reportingCost`
is differentiable at an interior point `t₀ ∈ (0, 1)`, then its derivative equals
`reportingMargin x y f i θ t₀`. This holds without continuity of `f` at interior points because
`reportingMargin` is squeezed between left and right secant bounds. -/
theorem reportingCost_derivWithin_eq_of_isTruthful_interior {x y : ι → (ι → ℝ) → ℝ}
    {f u : (ι → ℝ) → (ι → ℝ)} (htr : IsTruthful x y f u) {i : ι} {θ : ι → ℝ}
    (hθ : θ ∈ typeSpace ι) {t₀ : ℝ} (hlt0 : 0 < t₀) (hlt1 : t₀ < 1)
    (hd : DifferentiableWithinAt ℝ (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) t₀) :
    derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) t₀ =
      reportingMargin x y f i θ t₀ := by
  have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hlt0.le, hlt1.le⟩
  have hsg := isTruthful_iff_supergradient.mp htr i θ hθ
  have hdv := hd.hasDerivWithinAt
  have htend : Tendsto (slope (reportingCost x y f u i θ) t₀) (𝓝[Set.Icc (0 : ℝ) 1 \ {t₀}] t₀)
      (𝓝 (derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) t₀)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hdv
  have hle : derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) t₀ ≤
      reportingMargin x y f i θ t₀ := by
    have htend_r : Tendsto (slope (reportingCost x y f u i θ) t₀) (𝓝[Set.Ioo t₀ 1] t₀)
        (𝓝 (derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) t₀)) := by
      refine htend.mono_left (nhdsWithin_mono t₀ fun t ht ↦ ?_)
      exact ⟨⟨hlt0.le.trans ht.1.le, ht.2.le⟩, ht.1.ne'⟩
    have hbound : ∀ t ∈ Set.Ioo t₀ 1,
        slope (reportingCost x y f u i θ) t₀ t ≤ reportingMargin x y f i θ t₀ := by
      intro t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hlt0.le.trans ht.1.le, ht.2.le⟩
      have hspec := hsg t ht_mem t₀ ht₀
      rw [slope_def_field]
      exact (div_le_iff₀ (sub_pos.mpr ht.1)).mpr (by linarith)
    have hnebot : (𝓝[Set.Ioo t₀ 1] t₀).NeBot := left_nhdsWithin_Ioo_neBot hlt1
    exact le_of_tendsto htend_r (eventually_nhdsWithin_of_forall hbound)
  have hge : reportingMargin x y f i θ t₀ ≤
      derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) t₀ := by
    have htend_l : Tendsto (slope (reportingCost x y f u i θ) t₀) (𝓝[Set.Ioo 0 t₀] t₀)
        (𝓝 (derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) t₀)) := by
      refine htend.mono_left (nhdsWithin_mono t₀ fun t ht ↦ ?_)
      exact ⟨⟨ht.1.le, ht.2.le.trans hlt1.le⟩, ht.2.ne⟩
    have hbound : ∀ t ∈ Set.Ioo 0 t₀,
        reportingMargin x y f i θ t₀ ≤ slope (reportingCost x y f u i θ) t₀ t := by
      intro t ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hlt1.le⟩
      have hspec := hsg t ht_mem t₀ ht₀
      rw [slope_def_field]
      have hneg : t - t₀ < 0 := sub_neg.mpr ht.2
      exact (le_div_iff_of_neg hneg).mpr (by linarith)
    have hnebot : (𝓝[Set.Ioo 0 t₀] t₀).NeBot := right_nhdsWithin_Ioo_neBot hlt0
    exact ge_of_tendsto htend_l (eventually_nhdsWithin_of_forall hbound)
  exact le_antisymm hle hge

/-- Repaired boundary and full-interval necessity for truthfulness: if `(f, u)` is truthful,
`reportingCost` is differentiable at `t₀ ∈ [0, 1]`, and `reportingMargin` is continuous within
`[0, 1]` at `t₀` whenever `t₀ ∈ {0, 1}`, then
`derivWithin (reportingCost x y f u i θ) (Icc 0 1) t₀ = reportingMargin x y f i θ t₀`.
(See `Counterexamples.lean` for counterexamples when differentiability or endpoint continuity
fails.) -/
theorem reportingCost_derivWithin_eq_of_isTruthful {x y : ι → (ι → ℝ) → ℝ}
    {f u : (ι → ℝ) → (ι → ℝ)} (htr : IsTruthful x y f u) {i : ι} {θ : ι → ℝ}
    (hθ : θ ∈ typeSpace ι) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hd : DifferentiableWithinAt ℝ (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) t₀)
    (hcont_bd : (t₀ = 0 ∨ t₀ = 1) →
      ContinuousWithinAt (reportingMargin x y f i θ) (Set.Icc (0 : ℝ) 1) t₀) :
    derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) t₀ =
      reportingMargin x y f i θ t₀ := by
  rcases eq_or_lt_of_le ht₀.1 with rfl | hlt0
  · have hcont := hcont_bd (Or.inl rfl)
    have hsg := isTruthful_iff_supergradient.mp htr i θ hθ
    have htend_d : Tendsto (slope (reportingCost x y f u i θ) 0) (𝓝[Set.Ioo 0 1] 0)
        (𝓝 (derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) 0)) := by
      refine (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).mono_left ?_
      refine nhdsWithin_mono 0 fun t ht ↦ ?_
      exact ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩
    have htend_m : Tendsto (reportingMargin x y f i θ) (𝓝[Set.Ioo 0 1] 0)
        (𝓝 (reportingMargin x y f i θ 0)) :=
      hcont.tendsto.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩)
    have hnebot : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
    have hle : derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) 0 ≤
        reportingMargin x y f i θ 0 := by
      refine le_of_tendsto htend_d (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      have hspec := hsg t ht_mem 0 ht₀
      rw [slope_def_field]
      exact (div_le_iff₀ (sub_pos.mpr ht.1)).mpr (by linarith)
    have hge : reportingMargin x y f i θ 0 ≤
        derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) 0 := by
      refine le_of_tendsto_of_tendsto htend_m htend_d
        (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      have hspec := hsg 0 ht₀ t ht_mem
      rw [slope_def_field]
      exact (le_div_iff₀ (sub_pos.mpr ht.1)).mpr (by linarith)
    exact le_antisymm hle hge
  · rcases eq_or_lt_of_le ht₀.2 with rfl | hlt1
    · have hcont := hcont_bd (Or.inr rfl)
      have hsg := isTruthful_iff_supergradient.mp htr i θ hθ
      have htend_d : Tendsto (slope (reportingCost x y f u i θ) 1) (𝓝[Set.Ioo 0 1] 1)
          (𝓝 (derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) 1)) := by
        refine (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).mono_left ?_
        refine nhdsWithin_mono 1 fun t ht ↦ ?_
        exact ⟨⟨ht.1.le, ht.2.le⟩, ht.2.ne⟩
      have htend_m : Tendsto (reportingMargin x y f i θ) (𝓝[Set.Ioo 0 1] 1)
          (𝓝 (reportingMargin x y f i θ 1)) :=
        hcont.tendsto.mono_left (nhdsWithin_mono 1 fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩)
      have hnebot : (𝓝[Set.Ioo (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ioo_neBot zero_lt_one
      have hge : reportingMargin x y f i θ 1 ≤
          derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) 1 := by
        refine ge_of_tendsto htend_d (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
        have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
        have hspec := hsg t ht_mem 1 ht₀
        rw [slope_def_field]
        exact (le_div_iff_of_neg (sub_neg.mpr ht.2)).mpr (by linarith)
      have hle : derivWithin (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) 1 ≤
          reportingMargin x y f i θ 1 := by
        refine le_of_tendsto_of_tendsto htend_d htend_m
          (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
        have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
        have hspec := hsg 1 ht₀ t ht_mem
        rw [slope_def_field]
        exact (div_le_iff_of_neg (sub_neg.mpr ht.2)).mpr (by linarith)
      exact le_antisymm hle hge
    · exact reportingCost_derivWithin_eq_of_isTruthful_interior htr hθ hlt0 hlt1 hd

/-- Differential identity relating the derivative of the total incentive payment
$t \mapsto u_i(t, \theta_{-i}) f_i(t, \theta_{-i})$ to the directional derivatives of $x_i$ and
$y_i$ along $t \mapsto f(t, \theta_{-i})$ whenever $f$, $u_i$, and `reportingCost` are
differentiable within `[0, 1]` at $t_0$ and $x_i, y_i$ are Fréchet differentiable at
$f(t_0, \theta_{-i})$. -/
theorem incentiveBenefit_derivWithin_eq_of_isTruthful [Finite ι] {x y : ι → (ι → ℝ) → ℝ}
    {f u : (ι → ℝ) → (ι → ℝ)} (htr : IsTruthful x y f u) {i : ι} {θ : ι → ℝ}
    (hθ : θ ∈ typeSpace ι) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hf_diff : DifferentiableWithinAt ℝ (fun t ↦ f (Function.update θ i t)) (Set.Icc (0 : ℝ) 1) t₀)
    (hu_diff : DifferentiableWithinAt ℝ (fun t ↦ u (Function.update θ i t) i)
      (Set.Icc (0 : ℝ) 1) t₀)
    (hx_fdiff : DifferentiableAt ℝ (x i) (f (Function.update θ i t₀)))
    (hy_fdiff : DifferentiableAt ℝ (y i) (f (Function.update θ i t₀))) :
    derivWithin (fun t ↦ u (Function.update θ i t) i * f (Function.update θ i t) i)
        (Set.Icc (0 : ℝ) 1) t₀ =
      t₀ * fderiv ℝ (x i) (f (Function.update θ i t₀))
        (derivWithin (fun t ↦ f (Function.update θ i t)) (Set.Icc (0 : ℝ) 1) t₀) +
      (1 - t₀) * fderiv ℝ (y i) (f (Function.update θ i t₀))
        (derivWithin (fun t ↦ f (Function.update θ i t)) (Set.Icc (0 : ℝ) 1) t₀) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let ft : ℝ → (ι → ℝ) := fun t ↦ f (Function.update θ i t)
  let df : ι → ℝ := derivWithin ft (Set.Icc (0 : ℝ) 1) t₀
  have hdf : HasDerivWithinAt ft df (Set.Icc (0 : ℝ) 1) t₀ := hf_diff.hasDerivWithinAt
  have hx_comp : HasDerivWithinAt (fun t ↦ x i (ft t))
      (fderiv ℝ (x i) (ft t₀) df) (Set.Icc (0 : ℝ) 1) t₀ :=
    hx_fdiff.hasFDerivAt.comp_hasDerivWithinAt t₀ hdf
  have hy_comp : HasDerivWithinAt (fun t ↦ y i (ft t))
      (fderiv ℝ (y i) (ft t₀) df) (Set.Icc (0 : ℝ) 1) t₀ :=
    hy_fdiff.hasFDerivAt.comp_hasDerivWithinAt t₀ hdf
  have hid : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Set.Icc (0 : ℝ) 1) t₀ :=
    hasDerivWithinAt_id t₀ (Set.Icc (0 : ℝ) 1)
  have h1mx : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (-1) (Set.Icc (0 : ℝ) 1) t₀ :=
    hid.const_sub 1
  have hnom : HasDerivWithinAt
      (fun t ↦ t * x i (ft t) + (1 - t) * y i (ft t))
      ((1 * x i (ft t₀) + t₀ * fderiv ℝ (x i) (ft t₀) df) +
        ((-1) * y i (ft t₀) + (1 - t₀) * fderiv ℝ (y i) (ft t₀) df))
      (Set.Icc (0 : ℝ) 1) t₀ :=
    (hid.fun_mul hx_comp).fun_add (h1mx.fun_mul hy_comp)
  have hfi_diff : DifferentiableWithinAt ℝ (fun t ↦ ft t i) (Set.Icc (0 : ℝ) 1) t₀ :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t₀ hdf
      |>.differentiableWithinAt
  have hben_diff : DifferentiableWithinAt ℝ
      (fun t ↦ u (Function.update θ i t) i * ft t i) (Set.Icc (0 : ℝ) 1) t₀ :=
    hu_diff.fun_mul hfi_diff
  have hrc_diff : DifferentiableWithinAt ℝ (reportingCost x y f u i θ) (Set.Icc (0 : ℝ) 1) t₀ := by
    refine (hnom.differentiableWithinAt.fun_sub hben_diff).congr (fun t _ ↦ ?_) ?_
    · simp [reportingCost_apply, ft]
    · simp [reportingCost_apply, ft]
  have hcont_margin : ContinuousWithinAt (reportingMargin x y f i θ) (Set.Icc (0 : ℝ) 1) t₀ :=
    hx_comp.continuousWithinAt.sub hy_comp.continuousWithinAt
  have hrc_eq := reportingCost_derivWithin_eq_of_isTruthful htr hθ ht₀ hrc_diff fun _ ↦ hcont_margin
  have hrc_deriv : HasDerivWithinAt (reportingCost x y f u i θ)
      (((1 * x i (ft t₀) + t₀ * fderiv ℝ (x i) (ft t₀) df) +
        ((-1) * y i (ft t₀) + (1 - t₀) * fderiv ℝ (y i) (ft t₀) df)) -
        derivWithin (fun t ↦ u (Function.update θ i t) i * ft t i) (Set.Icc (0 : ℝ) 1) t₀)
      (Set.Icc (0 : ℝ) 1) t₀ := by
    refine (hnom.fun_sub hben_diff.hasDerivWithinAt).congr (fun t _ ↦ ?_) ?_
    · simp [reportingCost_apply, ft]
    · simp [reportingCost_apply, ft]
  have hud := hrc_deriv.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t₀ ht₀)
  rw [hrc_eq, reportingMargin_apply] at hud
  linarith

end TruthfulnessChar

/-! ### Second-Best Eco-Driving Incentive Mechanism -/

section SecondBestMechanism

/-- Second-best incentive rate formula $u_i(f) = \lvert \mathrm{D}_{a_i} y_i(a)\rvert_+$. -/
@[expose] noncomputable def secondBestRate {ι : Type*} [DecidableEq ι]
    (y : ι → (ι → ℝ) → ℝ) (a : ι → ℝ) (i : ι) : ℝ :=
  max 0 (partialActionDeriv (y i) i a)

/-- Definitional equality for `secondBestRate`. -/
theorem secondBestRate_def {ι : Type*} [DecidableEq ι] (y : ι → (ι → ℝ) → ℝ)
    (a : ι → ℝ) (i : ι) :
    secondBestRate y a i = max 0 (partialActionDeriv (y i) i a) :=
  rfl

/-- `secondBestRate` is always nonnegative. -/
theorem secondBestRate_nonneg {ι : Type*} [DecidableEq ι] (y : ι → (ι → ℝ) → ℝ)
    (a : ι → ℝ) (i : ι) :
    0 ≤ secondBestRate y a i :=
  le_max_left 0 _

/-- Second-best feasible set of action profiles `a ∈ A` satisfying the budget constraint
$\sum_{i=1}^n \lvert \mathrm{D}_{a_i} y_i(a)\rvert_+ \le b$. -/
@[expose] def secondBestFeasibleSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → (ι → ℝ) → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  {a ∈ actionSpace ι | ∑ i, secondBestRate y a i ≤ b}

/-- Definitional equality for `secondBestFeasibleSet`. -/
theorem secondBestFeasibleSet_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → (ι → ℝ) → ℝ) (b : ℝ) :
    secondBestFeasibleSet y b =
      {a ∈ actionSpace ι | ∑ i, secondBestRate y a i ≤ b} :=
  rfl

/-- Membership characterization for `secondBestFeasibleSet`. -/
@[simp, grind =]
theorem mem_secondBestFeasibleSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : ι → (ι → ℝ) → ℝ} {b : ℝ} {a : ι → ℝ} :
    a ∈ secondBestFeasibleSet y b ↔ a ∈ actionSpace ι ∧ ∑ i, secondBestRate y a i ≤ b :=
  Iff.rfl

/-- Optimality predicate for the second-best program: `aStar` is feasible and minimizes
`totalEmissions x` over `secondBestFeasibleSet y b`. -/
@[expose] def IsSecondBestOptimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → (ι → ℝ) → ℝ) (b : ℝ) (aStar : ι → ℝ) : Prop :=
  aStar ∈ secondBestFeasibleSet y b ∧ IsMinOn (totalEmissions x) (secondBestFeasibleSet y b) aStar

/-- Definitional equality for `IsSecondBestOptimal`. -/
theorem isSecondBestOptimal_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → (ι → ℝ) → ℝ) (b : ℝ) (aStar : ι → ℝ) :
    IsSecondBestOptimal x y b aStar =
      (aStar ∈ secondBestFeasibleSet y b ∧
        IsMinOn (totalEmissions x) (secondBestFeasibleSet y b) aStar) :=
  rfl

/-- Logical characterization of `IsSecondBestOptimal`. -/
@[simp, grind =]
theorem isSecondBestOptimal_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → (ι → ℝ) → ℝ} {b : ℝ} {aStar : ι → ℝ} :
    IsSecondBestOptimal x y b aStar ↔
      aStar ∈ secondBestFeasibleSet y b ∧
        IsMinOn (totalEmissions x) (secondBestFeasibleSet y b) aStar :=
  Iff.rfl

section Theorem2

variable {ι : Type*} [DecidableEq ι]

/-- Setting $u_i(\theta) = \lvert \mathrm{D}_{a_i} y_i(f(\theta))\rvert_+$ ensures obedience at
every type profile $\theta \in \Theta$ whenever $f(\theta) \in A$, under coordinatewise
convexity/differentiability and non-increasing emissions. The proof handles both signs of the
travel-time secant rate $\tau_i$ explicitly. -/
theorem isObedient_of_secondBestRate {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (hdec : IsEmissionNonincreasing x)
    {f u : (ι → ℝ) → (ι → ℝ)} {θ : ι → ℝ} (hf : f θ ∈ actionSpace ι) (hθ : θ ∈ typeSpace ι)
    (hu : ∀ i, u θ i = secondBestRate y (f θ) i) :
    IsObedient x y f u θ := by
  rw [isObedient_iff_rate_bound]
  intro i ai hai hlt
  have hfi : f θ i ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp hf) i
  have hθi : θ i ∈ Set.Icc (0 : ℝ) 1 := (mem_typeSpace_iff.mp hθ) i
  have hθ0 : 0 ≤ θ i := hθi.1
  have h1θ : 0 ≤ 1 - θ i := sub_nonneg.mpr hθi.2
  obtain ⟨-, -, hyconv, hydiff⟩ := hcd i (f θ) hf
  have hxi_nonpos : emissionRate x i ai (f θ) ≤ 0 := emissionRate_nonpos hdec hf hai hlt
  have hsl : travelTimeRate y i ai (f θ) ≤ partialActionDeriv (y i) i (f θ) := by
    have hs : slope (fun z ↦ y i (Function.update (f θ) i z)) ai (f θ i) ≤
        derivWithin (fun z ↦ y i (Function.update (f θ) i z)) (Set.Icc (0 : ℝ) 1) (f θ i) :=
      hyconv.slope_le_derivWithin hai hfi hlt (hydiff (f θ i) hfi)
    simpa only [travelTimeRate_apply, partialActionDeriv_def, slope_def_field,
      Function.update_eq_self] using hs
  have h_tau : (1 - θ i) * travelTimeRate y i ai (f θ) ≤
      max 0 (travelTimeRate y i ai (f θ)) := by
    by_cases hnonneg : 0 ≤ travelTimeRate y i ai (f θ)
    · calc
        (1 - θ i) * travelTimeRate y i ai (f θ)
            ≤ 1 * travelTimeRate y i ai (f θ) :=
              mul_le_mul_of_nonneg_right (sub_le_self 1 hθ0) hnonneg
        _ = travelTimeRate y i ai (f θ) := one_mul _
        _ ≤ max 0 (travelTimeRate y i ai (f θ)) := le_max_right 0 _
    · have hneg : travelTimeRate y i ai (f θ) ≤ 0 := le_of_not_ge hnonneg
      calc
        (1 - θ i) * travelTimeRate y i ai (f θ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos h1θ hneg
        _ ≤ max 0 (travelTimeRate y i ai (f θ)) := le_max_left 0 _
  have h_rate :
      θ i * emissionRate x i ai (f θ) + (1 - θ i) * travelTimeRate y i ai (f θ) ≤
        max 0 (partialActionDeriv (y i) i (f θ)) := by
    have hx_term : θ i * emissionRate x i ai (f θ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθ0 hxi_nonpos
    calc
      θ i * emissionRate x i ai (f θ) + (1 - θ i) * travelTimeRate y i ai (f θ)
          ≤ 0 + (1 - θ i) * travelTimeRate y i ai (f θ) := add_le_add_left hx_term _
      _ = (1 - θ i) * travelTimeRate y i ai (f θ) := zero_add _
      _ ≤ max 0 (travelTimeRate y i ai (f θ)) := h_tau
      _ ≤ max 0 (partialActionDeriv (y i) i (f θ)) := max_le_max_left 0 hsl
  simpa only [hu i, secondBestRate_def] using h_rate

/-- Any type-independent mechanism `(fun _ ↦ aStar, fun _ ↦ uStar)` is truthful everywhere on
`typeSpace ι`. -/
theorem isTruthful_of_const_mechanism (x y : ι → (ι → ℝ) → ℝ) (aStar uStar : ι → ℝ) :
    IsTruthful x y (fun _ ↦ aStar) (fun _ ↦ uStar) := by
  intro i θ _ θhati _
  exact le_rfl

/-- Given any feasible profile `aStar` of the second-best program, the constant mechanism
`(fun _ ↦ aStar, fun _ ↦ secondBestRate y aStar)` is both truthful and obedient (hence incentive
compatible) everywhere on `typeSpace ι`. -/
theorem isIncentiveCompatible_of_secondBestRate {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (hdec : IsEmissionNonincreasing x)
    {aStar : ι → ℝ} (ha : aStar ∈ actionSpace ι) :
    IsIncentiveCompatible x y (fun _ ↦ aStar) (fun _ ↦ secondBestRate y aStar) := by
  refine ⟨isTruthful_of_const_mechanism x y aStar (secondBestRate y aStar), fun θ hθ ↦ ?_⟩
  exact isObedient_of_secondBestRate hcd hdec ha hθ fun _ ↦ rfl

/-- Specialization of incentive compatibility to any optimal solution `aStar` of
`IsSecondBestOptimal`. -/
theorem isIncentiveCompatible_of_secondBestOptimal [Fintype ι] {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (hdec : IsEmissionNonincreasing x)
    {b : ℝ} {aStar : ι → ℝ} (hopt : IsSecondBestOptimal x y b aStar) :
    IsIncentiveCompatible x y (fun _ ↦ aStar) (fun _ ↦ secondBestRate y aStar) :=
  isIncentiveCompatible_of_secondBestRate hcd hdec hopt.1.1

/-- Existence of an optimal second-best EDIM solution when the second-best feasible set is nonempty,
`x i` are jointly continuous on `actionSpace ι`, and the coordinate derivatives
$\mathrm{D}_{a_i} y_i$ are continuous on `actionSpace ι`. -/
theorem exists_isSecondBestOptimal [Fintype ι] {x y : ι → (ι → ℝ) → ℝ}
    (hx_cont : ∀ i, ContinuousOn (x i) (actionSpace ι))
    (hyd_cont : ∀ i, ContinuousOn (fun a ↦ partialActionDeriv (y i) i a) (actionSpace ι))
    {b : ℝ} (hne : (secondBestFeasibleSet y b).Nonempty) :
    ∃ aStar, IsSecondBestOptimal x y b aStar := by
  have hA_comp : IsCompact (actionSpace ι) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hA_closed : IsClosed (actionSpace ι) := hA_comp.isClosed
  have hsum_cont : ContinuousOn (fun a ↦ ∑ i, secondBestRate y a i) (actionSpace ι) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.sup (hyd_cont i)
  have hS_closed : IsClosed (secondBestFeasibleSet y b) := by
    have hpre : secondBestFeasibleSet y b =
        actionSpace ι ∩ (fun a ↦ ∑ i, secondBestRate y a i) ⁻¹' Set.Iic b := rfl
    rw [hpre]
    exact hsum_cont.preimage_isClosed_of_isClosed hA_closed isClosed_Iic
  have hS_comp : IsCompact (secondBestFeasibleSet y b) :=
    hA_comp.of_isClosed_subset hS_closed fun _ ha ↦ ha.1
  have htot_cont : ContinuousOn (totalEmissions x) (secondBestFeasibleSet y b) :=
    (continuousOn_finsetSum _ fun i _ ↦ hx_cont i).mono fun _ ha ↦ ha.1
  obtain ⟨aStar, haStar, hmin⟩ := hS_comp.exists_isMinOn hne htot_cont
  exact ⟨aStar, haStar, hmin⟩

/-- Under coordinatewise convexity/differentiability and non-increasing emissions, the second-best
rate $\lvert \mathrm{D}_{a_i} y_i(a)\rvert_+$ dominates the first-best rate
$\lvert \mathrm{D}_{a_i} c_i(a, \theta_i)\rvert_+$. -/
theorem firstBestEquivRate_le_secondBestRate {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (hdec : IsEmissionNonincreasing x)
    {θ a : ι → ℝ} (hθ : θ ∈ typeSpace ι) (ha : a ∈ actionSpace ι) (i : ι) :
    firstBestEquivRate x y θ a i ≤ secondBestRate y a i := by
  have hθi : θ i ∈ Set.Icc (0 : ℝ) 1 := (mem_typeSpace_iff.mp hθ) i
  have hθ0 : 0 ≤ θ i := hθi.1
  have h1θ : 0 ≤ 1 - θ i := sub_nonneg.mpr hθi.2
  have hx_nonpos : partialActionDeriv (x i) i a ≤ 0 :=
    partialActionDeriv_emission_nonpos hcd hdec ha
  have hc_eq := partialActionDeriv_nominalCost hcd (i := i) ha (θ i)
  rw [firstBestEquivRate_def, secondBestRate_def, hc_eq]
  refine max_le (le_max_left 0 _) ?_
  calc
    θ i * partialActionDeriv (x i) i a + (1 - θ i) * partialActionDeriv (y i) i a
        ≤ 0 + (1 - θ i) * partialActionDeriv (y i) i a :=
          add_le_add_left (mul_nonpos_of_nonneg_of_nonpos hθ0 hx_nonpos) _
    _ = (1 - θ i) * partialActionDeriv (y i) i a := zero_add _
    _ ≤ (1 - θ i) * max 0 (partialActionDeriv (y i) i a) :=
        mul_le_mul_of_nonneg_left (le_max_right 0 _) h1θ
    _ ≤ 1 * max 0 (partialActionDeriv (y i) i a) :=
        mul_le_mul_of_nonneg_right (sub_le_self 1 hθ0) (le_max_left 0 _)
    _ = max 0 (partialActionDeriv (y i) i a) := one_mul _

/-- Every profile feasible in the second-best problem is also feasible in
`firstBestEquivFeasibleSet`. -/
theorem secondBestFeasibleSet_subset_firstBestEquivFeasibleSet [Fintype ι] {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (hdec : IsEmissionNonincreasing x)
    {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) (b : ℝ) :
    secondBestFeasibleSet y b ⊆ firstBestEquivFeasibleSet x y θ b := by
  intro a ha
  refine ⟨ha.1, le_trans ?_ ha.2⟩
  exact Finset.sum_le_sum fun i _ ↦ firstBestEquivRate_le_secondBestRate hcd hdec hθ ha.1 i

/-- When the first-best problem can implement every second-best feasible profile, the second-best
optimal emissions are at least the first-best optimal emissions. -/
theorem secondBestMinEmissions_ge_firstBest [Fintype ι] {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (hdec : IsEmissionNonincreasing x)
    {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) {b : ℝ} {aFB uFB aSB : ι → ℝ}
    (hfb : IsFirstBestOptimal x y θ b aFB uFB)
    (haSB : aSB ∈ secondBestFeasibleSet y b)
    (hnonneg : ∀ i, aSB i < 1 →
      0 ≤ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i aSB) :
    totalEmissions x aFB ≤ totalEmissions x aSB := by
  have hsub := secondBestFeasibleSet_subset_firstBestEquivFeasibleSet hcd hdec hθ b haSB
  have hpSB := mem_firstBestFeasibleSet_firstBestEquivRate hcd hθ hsub hnonneg
  exact hfb.2 hpSB

/-- Under the second-best mechanism, every driver's unilateral best-response optimization given
that other drivers play `aRec_{-i}` admits a minimizer `aiStar ≥ aRec i`. -/
theorem exists_bestResponse_ge_of_secondBest {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (hdec : IsEmissionNonincreasing x)
    (hx_cont : ∀ i, ContinuousOn (x i) (actionSpace ι))
    (hy_cont : ∀ i, ContinuousOn (y i) (actionSpace ι))
    {aRec : ι → ℝ} (haRec : aRec ∈ actionSpace ι) {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) (i : ι) :
    ∃ aiStar ∈ Set.Icc (0 : ℝ) 1, aRec i ≤ aiStar ∧
      IsMinOn
        (fun ai ↦ incentivizedCost x y i (Function.update aRec i ai) (θ i)
          (secondBestRate y aRec i))
        (Set.Icc (0 : ℝ) 1) aiStar := by
  have hob := isObedient_of_secondBestRate hcd hdec (f := fun _ ↦ aRec)
    (u := fun _ ↦ secondBestRate y aRec) haRec hθ fun _ ↦ rfl
  refine exists_bestResponse_ge_of_isObedient haRec hob (fun j ↦ ?_) i
  have hupd : ContinuousOn (fun z : ℝ ↦ Function.update aRec j z) (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_pi.mpr fun k ↦ ?_
    by_cases hkj : k = j
    · subst hkj
      exact continuousOn_id.congr fun z _ ↦ Function.update_self k z aRec
    · simpa only [Function.update_of_ne hkj] using continuousOn_const
  have hmap : MapsTo (fun z : ℝ ↦ Function.update aRec j z) (Set.Icc (0 : ℝ) 1) (actionSpace ι) :=
    fun z hz ↦ update_mem_actionSpace haRec hz
  have hx_slice := (hx_cont j).comp hupd hmap
  have hy_slice := (hy_cont j).comp hupd hmap
  have hself : ContinuousOn (fun ai : ℝ ↦ Function.update aRec j ai j) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_id.congr fun z _ ↦ Function.update_self j z aRec
  exact (((continuousOn_const.mul hx_slice).add (continuousOn_const.mul hy_slice)).sub
    (continuousOn_const.mul hself))

/-- Under joint continuity, coordinatewise convexity/differentiability, non-increasing emissions,
and strategic complementarity of travel-time marginal costs above `aRec` (increasing opponents'
eco-driving levels above `aRec_{-i}` does not increase driver `i`'s marginal travel time at
`aRec i`), the eco-driving game induced by `secondBestRate y aRec` admits a compliant Nash
equilibrium `aStar` satisfying `aRec i ≤ aStar i` for every `i`. -/
theorem exists_compliant_edgNashEquilibrium_of_secondBest [Finite ι] {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (hdec : IsEmissionNonincreasing x)
    (hx_cont : ∀ i, ContinuousOn (x i) (actionSpace ι))
    (hy_cont : ∀ i, ContinuousOn (y i) (actionSpace ι))
    {aRec : ι → ℝ} (haRec : aRec ∈ actionSpace ι) {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι)
    (hcomp : ∀ i, ∀ a ∈ actionSpace ι, (∀ j, aRec j ≤ a j) → a i = aRec i →
      partialActionDeriv (y i) i a ≤ partialActionDeriv (y i) i aRec) :
    ∃ aStar, IsEDGNashEquilibrium x y θ (secondBestRate y aRec) aStar ∧
      ∀ i, aRec i ≤ aStar i := by
  let S : ι → Set ℝ := fun i ↦ Set.Icc (aRec i) 1
  have hS_sub : ∀ i, S i ⊆ Set.Icc (0 : ℝ) 1 := fun i ↦
    Set.Icc_subset_Icc_left ((mem_actionSpace_iff.mp haRec) i).1
  have hpi_sub : Set.pi Set.univ S ⊆ actionSpace ι := fun a ha i _ ↦ hS_sub i (ha i trivial)
  have hne : ∀ i, (S i).Nonempty := fun i ↦
    ⟨aRec i, left_mem_Icc.mpr ((mem_actionSpace_iff.mp haRec) i).2⟩
  have hcomp_S : ∀ i, IsCompact (S i) := fun _ ↦ isCompact_Icc
  have hcont_S : ∀ i, ContinuousOn (edgPayoff x y θ (secondBestRate y aRec) i)
      (Set.pi Set.univ S) := by
    intro i
    have hcontA : ContinuousOn (edgPayoff x y θ (secondBestRate y aRec) i) (actionSpace ι) := by
      change ContinuousOn
        (fun a ↦ -(θ i * x i a + (1 - θ i) * y i a - secondBestRate y aRec i * a i))
        (actionSpace ι)
      exact (((continuousOn_const.mul (hx_cont i)).add
        (continuousOn_const.mul (hy_cont i))).sub
        (continuousOn_const.mul (continuous_apply i).continuousOn)).neg
    exact hcontA.mono hpi_sub
  have hqc_S : ∀ i, ∀ a ∈ Set.pi Set.univ S,
      QuasiconcaveOn ℝ (S i)
        (fun z ↦ edgPayoff x y θ (secondBestRate y aRec) i (Function.update a i z)) := by
    intro i a ha
    have haA : a ∈ actionSpace ι := hpi_sub ha
    have hθi : θ i ∈ Set.Icc (0 : ℝ) 1 := (mem_typeSpace_iff.mp hθ) i
    have hconv := convexOn_incentivizedCost_slice hcd i haA hθi (secondBestRate y aRec i)
    have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun z ↦ edgPayoff x y θ (secondBestRate y aRec) i (Function.update a i z)) :=
      hconv.neg.congr fun z _ ↦ by simp [edgPayoff_apply]
    exact (hconc.subset (hS_sub i) (convex_Icc (aRec i) 1)).quasiconcaveOn
  obtain ⟨aStar, haStarS, hneS⟩ :=
    GameTheory.exists_isNashEquilibriumOn_of_quasiconcaveOn hne hcomp_S hcont_S hqc_S
  have haStarA : aStar ∈ actionSpace ι := mem_actionSpace_iff.mpr fun i ↦ hS_sub i (haStarS i)
  have hge : ∀ i, aRec i ≤ aStar i := fun i ↦ (haStarS i).1
  refine ⟨aStar, isEDGNashEquilibrium_iff.mpr ⟨haStarA, fun i ai hai ↦ ?_⟩, hge⟩
  rcases le_or_gt (aRec i) ai with hge_rec | hlt_rec
  · have haiS : ai ∈ S i := ⟨hge_rec, hai.2⟩
    have hpay := hneS i ai haiS
    simp only [edgPayoff_apply, neg_le_neg_iff] at hpay
    exact hpay
  · let aMid : ι → ℝ := Function.update aStar i (aRec i)
    have haRecS : aRec i ∈ S i := left_mem_Icc.mpr ((mem_actionSpace_iff.mp haRec) i).2
    have hstep1 : incentivizedCost x y i aStar (θ i) (secondBestRate y aRec i) ≤
        incentivizedCost x y i aMid (θ i) (secondBestRate y aRec i) := by
      have hpay := hneS i (aRec i) haRecS
      simp only [edgPayoff_apply, neg_le_neg_iff] at hpay
      exact hpay
    have haMidA : aMid ∈ actionSpace ι := update_mem_actionSpace haStarA (hS_sub i haRecS)
    have haMid_ge : ∀ j, aRec j ≤ aMid j := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [aMid]
      · simp [aMid, hji, hge j]
    have haMid_eq : aMid i = aRec i := Function.update_self i (aRec i) aStar
    have hθi : θ i ∈ Set.Icc (0 : ℝ) 1 := (mem_typeSpace_iff.mp hθ) i
    have hx_nonpos : partialActionDeriv (x i) i aMid ≤ 0 :=
      partialActionDeriv_emission_nonpos hcd hdec haMidA
    have hy_le : partialActionDeriv (y i) i aMid ≤ partialActionDeriv (y i) i aRec :=
      hcomp i aMid haMidA haMid_ge haMid_eq
    have hc_le : partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i aMid ≤
        secondBestRate y aRec i := by
      rw [partialActionDeriv_nominalCost hcd haMidA (θ i), secondBestRate_def]
      have hx_term : θ i * partialActionDeriv (x i) i aMid ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hθi.1 hx_nonpos
      have hy_term : (1 - θ i) * partialActionDeriv (y i) i aMid ≤
          max 0 (partialActionDeriv (y i) i aRec) := by
        calc
          (1 - θ i) * partialActionDeriv (y i) i aMid
              ≤ (1 - θ i) * max 0 (partialActionDeriv (y i) i aRec) :=
                mul_le_mul_of_nonneg_left (hy_le.trans (le_max_right 0 _))
                  (sub_nonneg.mpr hθi.2)
          _ ≤ 1 * max 0 (partialActionDeriv (y i) i aRec) :=
                mul_le_mul_of_nonneg_right (sub_le_self 1 hθi.1) (le_max_left 0 _)
          _ = max 0 (partialActionDeriv (y i) i aRec) := one_mul _
      linarith
    let φ : ℝ → ℝ := fun z ↦
      incentivizedCost x y i (Function.update aStar i z) (θ i) (secondBestRate y aRec i)
    have hφ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ :=
      convexOn_incentivizedCost_slice hcd i haStarA hθi (secondBestRate y aRec i)
    have hφ_diff : DifferentiableOn ℝ φ (Set.Icc (0 : ℝ) 1) :=
      differentiableOn_incentivizedCost_slice hcd i haStarA (θ i) (secondBestRate y aRec i)
    have hφ_deriv : derivWithin φ (Set.Icc (0 : ℝ) 1) (aRec i) ≤ 0 := by
      have hd : derivWithin φ (Set.Icc (0 : ℝ) 1) (aRec i) =
          partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i aMid -
            secondBestRate y aRec i := by
        have h1 := partialActionDeriv_incentivizedCost (i := i) hcd haMidA (θ i)
          (secondBestRate y aRec i)
        have hupd_eq : (fun z ↦ incentivizedCost x y i (Function.update aStar i z) (θ i)
            (secondBestRate y aRec i)) =
          fun z ↦ incentivizedCost x y i (Function.update aMid i z) (θ i)
            (secondBestRate y aRec i) := by
          ext z; simp [aMid]
        simpa only [φ, partialActionDeriv_def, hupd_eq, haMid_eq] using h1
      linarith
    have hsl : slope φ ai (aRec i) ≤ derivWithin φ (Set.Icc (0 : ℝ) 1) (aRec i) :=
      hφ_conv.slope_le_derivWithin hai (hS_sub i haRecS) hlt_rec
        (hφ_diff (aRec i) (hS_sub i haRecS))
    have hpos_sub : 0 < aRec i - ai := sub_pos.mpr hlt_rec
    have hstep2 : φ (aRec i) ≤ φ ai := by
      have hnonpos : slope φ ai (aRec i) ≤ 0 := hsl.trans hφ_deriv
      rw [slope_def_field] at hnonpos
      have hnum : φ (aRec i) - φ ai ≤ 0 :=
        ((div_le_iff₀ hpos_sub).mp hnonpos).trans_eq (zero_mul _)
      linarith
    exact hstep1.trans hstep2

/-- Under joint continuity and coordinatewise convexity/differentiability, the eco-driving game
induced by the second-best incentive vector `secondBestRate y aRec` admits a Nash equilibrium at
every type profile `θ`. -/
theorem exists_edgNashEquilibrium_of_secondBest [Finite ι] {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y)
    (hx_cont : ∀ i, ContinuousOn (x i) (actionSpace ι))
    (hy_cont : ∀ i, ContinuousOn (y i) (actionSpace ι))
    {aRec θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) :
    ∃ aStar, IsEDGNashEquilibrium x y θ (secondBestRate y aRec) aStar :=
  exists_isEDGNashEquilibrium hcd hx_cont hy_cont hθ (secondBestRate y aRec)

end Theorem2

end SecondBestMechanism

end Papers.arxiv_2410_07952
