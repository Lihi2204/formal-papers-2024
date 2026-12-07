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

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import PaperLib.Optimization.GameTheory.NashEquilibrium
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Eco-Driving Incentive Mechanism Model, Nash Equilibria, and Obedience

This module formalizes Section 3 ("Model of Eco-Driving Incentive Mechanism") and Section 4.1
("Obedience under Nash Equilibrium") of Niazi, Cho, Dahleh, Dong, and Wu (2025),
*Eco-driving Incentive Mechanisms for Mitigating Emissions in Urban Transportation*
(`arXiv:2410.07952v2`).

## Main declarations

- `Papers.arxiv_2410_07952.actionSpace`, `Papers.arxiv_2410_07952.typeSpace`,
  `Papers.arxiv_2410_07952.incentiveSpace`: feasible action profiles $[0, 1]^n$, driver type
  profiles $[0, 1]^n$, and nonnegative incentive rates $\mathbb{R}_+^n$.
- `Papers.arxiv_2410_07952.HasPositiveProfiles`,
  `Papers.arxiv_2410_07952.HasConvexDiffMarginals`,
  `Papers.arxiv_2410_07952.IsEmissionNonincreasing`: positivity, Assumption 1 (coordinatewise
  convexity and differentiability in $a_i$), and Assumption 2 (non-increasing emissions in $a_i$).
- `Papers.arxiv_2410_07952.nominalCost`, `Papers.arxiv_2410_07952.incentivizedCost`,
  `Papers.arxiv_2410_07952.totalEmissions`: driver nominal cost, incentivized cost, and total
  network emissions.
- `Papers.arxiv_2410_07952.IsEDGNashEquilibrium`,
  `Papers.arxiv_2410_07952.exists_isEDGNashEquilibrium`: induced eco-driving game Nash
  equilibrium via `GameTheory.IsNashEquilibriumOn` and its repaired existence theorem (requiring
  joint continuity on `actionSpace ι` in addition to coordinatewise convexity/differentiability).
- `Papers.arxiv_2410_07952.IsObedient`, `Papers.arxiv_2410_07952.emissionRate`,
  `Papers.arxiv_2410_07952.travelTimeRate`,
  `Papers.arxiv_2410_07952.isObedient_iff_rate_bound`,
  `Papers.arxiv_2410_07952.isObedient_of_implementsInNash`: obedience definition, rate
  characterization, and obedience under Nash implementation.

## Source correspondence

- `main.tex` (`arXiv:2410.07952v2`):
  - Section 3.2:
    `HasConvexDiffMarginals`, `IsEmissionNonincreasing`, `HasPositiveProfiles`.
  - Section 3.3: `nominalCost`,
    `incentivizedCost`.
  - Section 3.4: `IsEDGNashEquilibrium`,
    `exists_isEDGNashEquilibrium`.
  - Section 3.5: `IsObedient`, `emissionRate`,
    `travelTimeRate`, `isObedient_iff_rate_bound`.
  - Section 4.1: `ImplementsInNash`,
    `isObedient_of_implementsInNash`.

## Formalization Notes

- Lemma 1 (`\label{lem:NE-exists}`, `main.tex:370-373`) invokes Debreu's equilibrium theorem under
  Assumption 1 alone, which omits joint continuity of $x_i, y_i$ on
  the product action cube $A = [0, 1]^n$. `exists_isEDGNashEquilibrium` explicitly adds joint
  continuity on `actionSpace ι` (see `Papers/arxiv_2410_07952/Counterexamples.lean` for a
  two-driver discontinuous counterexample without joint continuity).
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2410_07952

/-! ### Strategy, type, and incentive spaces -/

section Spaces

/-- Feasible eco-driving profile space $A = \prod_{i \in \iota} [0, 1]$. -/
@[expose] def actionSpace (ι : Type*) : Set (ι → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional equality for `actionSpace`. -/
theorem actionSpace_def (ι : Type*) :
    actionSpace ι = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 :=
  rfl

/-- Membership characterization for `actionSpace`. -/
@[simp, grind =]
theorem mem_actionSpace_iff {ι : Type*} {a : ι → ℝ} :
    a ∈ actionSpace ι ↔ ∀ i, a i ∈ Set.Icc (0 : ℝ) 1 :=
  Set.mem_univ_pi

/-- Driver type profile space $\Theta = \prod_{i \in \iota} [0, 1]$. -/
@[expose] def typeSpace (ι : Type*) : Set (ι → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional equality for `typeSpace`. -/
theorem typeSpace_def (ι : Type*) :
    typeSpace ι = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 :=
  rfl

/-- Membership characterization for `typeSpace`. -/
@[simp, grind =]
theorem mem_typeSpace_iff {ι : Type*} {θ : ι → ℝ} :
    θ ∈ typeSpace ι ↔ ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1 :=
  Set.mem_univ_pi

/-- Incentive rate profile space $U = \prod_{i \in \iota} \mathbb{R}_+$. -/
@[expose] def incentiveSpace (ι : Type*) : Set (ι → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ici (0 : ℝ)

/-- Definitional equality for `incentiveSpace`. -/
theorem incentiveSpace_def (ι : Type*) :
    incentiveSpace ι = Set.pi Set.univ fun _ ↦ Set.Ici (0 : ℝ) :=
  rfl

/-- Membership characterization for `incentiveSpace`. -/
@[simp, grind =]
theorem mem_incentiveSpace_iff {ι : Type*} {u : ι → ℝ} :
    u ∈ incentiveSpace ι ↔ ∀ i, 0 ≤ u i :=
  Set.mem_univ_pi

end Spaces

/-! ### Coordinate derivatives on `[0, 1]` and structural model assumptions -/

section ModelAssumptions

variable {ι : Type*}

/-- Partial derivative with respect to coordinate `i` within `[0, 1]` at profile `a`. -/
@[expose] noncomputable def partialActionDeriv [DecidableEq ι] (g : (ι → ℝ) → ℝ) (i : ι)
    (a : ι → ℝ) : ℝ :=
  derivWithin (fun z ↦ g (Function.update a i z)) (Set.Icc (0 : ℝ) 1) (a i)

/-- Definitional equality for `partialActionDeriv`. -/
theorem partialActionDeriv_def [DecidableEq ι] (g : (ι → ℝ) → ℝ) (i : ι) (a : ι → ℝ) :
    partialActionDeriv g i a =
      derivWithin (fun z ↦ g (Function.update a i z)) (Set.Icc (0 : ℝ) 1) (a i) :=
  rfl

/-- `partialActionDeriv` depends only on `a i` and `Function.update a i`. -/
@[simp]
theorem partialActionDeriv_update [DecidableEq ι] (g : (ι → ℝ) → ℝ) (i : ι) (a : ι → ℝ)
    (z : ℝ) :
    partialActionDeriv g i (Function.update a i z) =
      derivWithin (fun t ↦ g (Function.update a i t)) (Set.Icc (0 : ℝ) 1) z := by
  simp [partialActionDeriv_def]

/-- Strict positivity of emission and travel-time functions on `actionSpace`. -/
@[expose] def HasPositiveProfiles (x y : ι → (ι → ℝ) → ℝ) : Prop :=
  ∀ i, ∀ a ∈ actionSpace ι, 0 < x i a ∧ 0 < y i a

/-- Definitional equality for `HasPositiveProfiles`. -/
theorem hasPositiveProfiles_def (x y : ι → (ι → ℝ) → ℝ) :
    HasPositiveProfiles x y =
      (∀ i, ∀ a ∈ actionSpace ι, 0 < x i a ∧ 0 < y i a) :=
  rfl

/-- Characterization of `HasPositiveProfiles`. -/
@[simp, grind =]
theorem hasPositiveProfiles_iff {x y : ι → (ι → ℝ) → ℝ} :
    HasPositiveProfiles x y ↔ ∀ i, ∀ a ∈ actionSpace ι, 0 < x i a ∧ 0 < y i a :=
  Iff.rfl

/-- Coordinatewise convexity and differentiability of emissions `x i` and travel times `y i` on
`[0, 1]` in each driver's own action coordinate. -/
@[expose] def HasConvexDiffMarginals [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ) : Prop :=
  ∀ i, ∀ a ∈ actionSpace ι,
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ x i (Function.update a i z)) ∧
      DifferentiableOn ℝ (fun z ↦ x i (Function.update a i z)) (Set.Icc (0 : ℝ) 1) ∧
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ y i (Function.update a i z)) ∧
      DifferentiableOn ℝ (fun z ↦ y i (Function.update a i z)) (Set.Icc (0 : ℝ) 1)

/-- Definitional equality for `HasConvexDiffMarginals`. -/
theorem hasConvexDiffMarginals_def [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ) :
    HasConvexDiffMarginals x y =
      (∀ i, ∀ a ∈ actionSpace ι,
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ x i (Function.update a i z)) ∧
          DifferentiableOn ℝ (fun z ↦ x i (Function.update a i z)) (Set.Icc (0 : ℝ) 1) ∧
          ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ y i (Function.update a i z)) ∧
          DifferentiableOn ℝ (fun z ↦ y i (Function.update a i z)) (Set.Icc (0 : ℝ) 1)) :=
  rfl

/-- Logical characterization of `HasConvexDiffMarginals`. -/
@[simp, grind =]
theorem hasConvexDiffMarginals_iff [DecidableEq ι] {x y : ι → (ι → ℝ) → ℝ} :
    HasConvexDiffMarginals x y ↔
      ∀ i, ∀ a ∈ actionSpace ι,
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ x i (Function.update a i z)) ∧
          DifferentiableOn ℝ (fun z ↦ x i (Function.update a i z)) (Set.Icc (0 : ℝ) 1) ∧
          ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ y i (Function.update a i z)) ∧
          DifferentiableOn ℝ (fun z ↦ y i (Function.update a i z)) (Set.Icc (0 : ℝ) 1) :=
  Iff.rfl

/-- Non-increasing property of each driver's emission function `x i` with respect to her own
eco-driving level on `[0, 1]`. -/
@[expose] def IsEmissionNonincreasing [DecidableEq ι] (x : ι → (ι → ℝ) → ℝ) : Prop :=
  ∀ i, ∀ a ∈ actionSpace ι,
    AntitoneOn (fun z ↦ x i (Function.update a i z)) (Set.Icc (0 : ℝ) 1)

/-- Definitional equality for `IsEmissionNonincreasing`. -/
theorem isEmissionNonincreasing_def [DecidableEq ι] (x : ι → (ι → ℝ) → ℝ) :
    IsEmissionNonincreasing x =
      (∀ i, ∀ a ∈ actionSpace ι,
        AntitoneOn (fun z ↦ x i (Function.update a i z)) (Set.Icc (0 : ℝ) 1)) :=
  rfl

/-- Logical characterization of `IsEmissionNonincreasing`. -/
@[simp, grind =]
theorem isEmissionNonincreasing_iff [DecidableEq ι] {x : ι → (ι → ℝ) → ℝ} :
    IsEmissionNonincreasing x ↔
      ∀ i, ∀ a ∈ actionSpace ι,
        AntitoneOn (fun z ↦ x i (Function.update a i z)) (Set.Icc (0 : ℝ) 1) :=
  Iff.rfl

end ModelAssumptions

/-! ### Driver cost models and induced eco-driving game -/

section CostsAndGame

variable {ι : Type*}

/-- Driver `i`'s nominal cost
$c_i(a_i, a_{-i}, \theta_i) = \theta_i x_i(a) + (1 - \theta_i) y_i(a)$. -/
@[expose] def nominalCost (x y : ι → (ι → ℝ) → ℝ) (i : ι) (a : ι → ℝ) (θi : ℝ) : ℝ :=
  θi * x i a + (1 - θi) * y i a

/-- Definitional equality for `nominalCost`. -/
theorem nominalCost_def (x y : ι → (ι → ℝ) → ℝ) (i : ι) (a : ι → ℝ) (θi : ℝ) :
    nominalCost x y i a θi = θi * x i a + (1 - θi) * y i a :=
  rfl

/-- Pointwise evaluation formula for `nominalCost`. -/
@[simp, grind =]
theorem nominalCost_apply (x y : ι → (ι → ℝ) → ℝ) (i : ι) (a : ι → ℝ) (θi : ℝ) :
    nominalCost x y i a θi = θi * x i a + (1 - θi) * y i a :=
  rfl

/-- Driver `i`'s incentivized cost
$\ell_i(a, \theta_i, u_i) = c_i(a, \theta_i) - u_i a_i$. -/
@[expose] def incentivizedCost (x y : ι → (ι → ℝ) → ℝ) (i : ι) (a : ι → ℝ) (θi ui : ℝ) : ℝ :=
  nominalCost x y i a θi - ui * a i

/-- Definitional equality for `incentivizedCost`. -/
theorem incentivizedCost_def (x y : ι → (ι → ℝ) → ℝ) (i : ι) (a : ι → ℝ) (θi ui : ℝ) :
    incentivizedCost x y i a θi ui = nominalCost x y i a θi - ui * a i :=
  rfl

/-- Pointwise evaluation formula for `incentivizedCost`. -/
@[simp, grind =]
theorem incentivizedCost_apply (x y : ι → (ι → ℝ) → ℝ) (i : ι) (a : ι → ℝ) (θi ui : ℝ) :
    incentivizedCost x y i a θi ui = nominalCost x y i a θi - ui * a i :=
  rfl

/-- Total network emissions $\sum_{i \in \iota} x_i(a)$. -/
@[expose] def totalEmissions [Fintype ι] (x : ι → (ι → ℝ) → ℝ) (a : ι → ℝ) : ℝ :=
  ∑ i, x i a

/-- Definitional equality for `totalEmissions`. -/
theorem totalEmissions_def [Fintype ι] (x : ι → (ι → ℝ) → ℝ) (a : ι → ℝ) :
    totalEmissions x a = ∑ i, x i a :=
  rfl

/-- Pointwise evaluation formula for `totalEmissions`. -/
@[simp, grind =]
theorem totalEmissions_apply [Fintype ι] (x : ι → (ι → ℝ) → ℝ) (a : ι → ℝ) :
    totalEmissions x a = ∑ i, x i a :=
  rfl

/-- Utility payoff $-\ell_i(a, \theta_i, u_i)$ embedding the eco-driving game into
`GameTheory.IsNashEquilibriumOn`. -/
@[expose] def edgPayoff (x y : ι → (ι → ℝ) → ℝ) (θ u : ι → ℝ) : ι → (ι → ℝ) → ℝ :=
  fun i a ↦ -incentivizedCost x y i a (θ i) (u i)

/-- Definitional equality for `edgPayoff`. -/
theorem edgPayoff_def (x y : ι → (ι → ℝ) → ℝ) (θ u : ι → ℝ) :
    edgPayoff x y θ u = fun i a ↦ -incentivizedCost x y i a (θ i) (u i) :=
  rfl

/-- Pointwise evaluation formula for `edgPayoff`. -/
@[simp, grind =]
theorem edgPayoff_apply (x y : ι → (ι → ℝ) → ℝ) (θ u : ι → ℝ) (i : ι) (a : ι → ℝ) :
    edgPayoff x y θ u i a = -incentivizedCost x y i a (θ i) (u i) :=
  rfl

/-- Nash equilibrium of the induced eco-driving game $(\ell_1, \dots, \ell_n)$ at type profile
`θ` and incentive vector `u`, defined via `GameTheory.IsNashEquilibriumOn` with action sets
`[0, 1]` and negated incentivized costs. -/
@[expose] def IsEDGNashEquilibrium [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ) (θ u aStar : ι → ℝ) :
    Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ ↦ Set.Icc (0 : ℝ) 1) (edgPayoff x y θ u) aStar

/-- Definitional equality for `IsEDGNashEquilibrium`. -/
theorem isEDGNashEquilibrium_def [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (θ u aStar : ι → ℝ) :
    IsEDGNashEquilibrium x y θ u aStar =
      GameTheory.IsNashEquilibriumOn (fun _ ↦ Set.Icc (0 : ℝ) 1) (edgPayoff x y θ u) aStar :=
  rfl

/-- Unilateral minimization characterization of `IsEDGNashEquilibrium`. -/
@[simp, grind =]
theorem isEDGNashEquilibrium_iff [DecidableEq ι] {x y : ι → (ι → ℝ) → ℝ} {θ u aStar : ι → ℝ} :
    IsEDGNashEquilibrium x y θ u aStar ↔
      aStar ∈ actionSpace ι ∧
        ∀ i, ∀ ai ∈ Set.Icc (0 : ℝ) 1,
          incentivizedCost x y i aStar (θ i) (u i) ≤
            incentivizedCost x y i (Function.update aStar i ai) (θ i) (u i) := by
  rw [isEDGNashEquilibrium_def, GameTheory.isNashEquilibriumOn_iff, mem_actionSpace_iff]
  simp only [edgPayoff_apply, neg_le_neg_iff]

/-- Every Nash equilibrium of the induced eco-driving game belongs to `actionSpace ι`. -/
theorem IsEDGNashEquilibrium.mem_actionSpace [DecidableEq ι] {x y : ι → (ι → ℝ) → ℝ}
    {θ u aStar : ι → ℝ} (h : IsEDGNashEquilibrium x y θ u aStar) : aStar ∈ actionSpace ι :=
  (isEDGNashEquilibrium_iff.mp h).1

/-- Unilateral cost inequality at a Nash equilibrium of the induced eco-driving game. -/
theorem IsEDGNashEquilibrium.le [DecidableEq ι] {x y : ι → (ι → ℝ) → ℝ}
    {θ u aStar : ι → ℝ} (h : IsEDGNashEquilibrium x y θ u aStar) {i : ι} {ai : ℝ}
    (hai : ai ∈ Set.Icc (0 : ℝ) 1) :
    incentivizedCost x y i aStar (θ i) (u i) ≤
      incentivizedCost x y i (Function.update aStar i ai) (θ i) (u i) :=
  (isEDGNashEquilibrium_iff.mp h).2 i ai hai

end CostsAndGame

/-! ### Coordinatewise calculus helpers on `[0, 1]` -/

section CalculusHelpers

variable {ι : Type*} [DecidableEq ι]

/-- Updating an `actionSpace` profile `a` in coordinate `i` with `z ∈ [0, 1]` stays in
`actionSpace`. -/
theorem update_mem_actionSpace {a : ι → ℝ} (ha : a ∈ actionSpace ι) {i : ι} {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Function.update a i z ∈ actionSpace ι := by
  rw [mem_actionSpace_iff] at ha ⊢
  intro j
  by_cases hj : j = i
  · subst hj; simpa using hz
  · simpa [hj] using ha j

/-- Updating a `typeSpace` profile `θ` in coordinate `i` with `t ∈ [0, 1]` stays in
`typeSpace`. -/
theorem update_mem_typeSpace {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) {i : ι} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Function.update θ i t ∈ typeSpace ι :=
  update_mem_actionSpace hθ ht

/-- Convexity of the `i`-th coordinate slice of `nominalCost` on `[0, 1]` under coordinatewise
convexity and differentiability with `θi ∈ [0, 1]`. -/
theorem convexOn_nominalCost_slice {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (i : ι) {a : ι → ℝ} (ha : a ∈ actionSpace ι)
    {θi : ℝ} (hθi : θi ∈ Set.Icc (0 : ℝ) 1) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun z ↦ nominalCost x y i (Function.update a i z) θi) := by
  obtain ⟨hxconv, -, hyconv, -⟩ := hcd i a ha
  refine ⟨convex_Icc 0 1, fun s hs t ht c d hc hd hcd1 ↦ ?_⟩
  have h1 := hxconv.2 hs ht hc hd hcd1
  have h2 := hyconv.2 hs ht hc hd hcd1
  simp only [nominalCost_apply, smul_eq_mul] at h1 h2 ⊢
  have hθ0 : 0 ≤ θi := hθi.1
  have hθ1 : 0 ≤ 1 - θi := sub_nonneg.mpr hθi.2
  have hcomb :
      θi * x i (Function.update a i (c * s + d * t)) +
        (1 - θi) * y i (Function.update a i (c * s + d * t)) ≤
      θi * (c * x i (Function.update a i s) + d * x i (Function.update a i t)) +
        (1 - θi) * (c * y i (Function.update a i s) + d * y i (Function.update a i t)) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 hθ0) (mul_le_mul_of_nonneg_left h2 hθ1)
  linarith

/-- Differentiability of the `i`-th coordinate slice of `nominalCost` on `[0, 1]`. -/
theorem differentiableOn_nominalCost_slice {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (i : ι) {a : ι → ℝ} (ha : a ∈ actionSpace ι) (θi : ℝ) :
    DifferentiableOn ℝ (fun z ↦ nominalCost x y i (Function.update a i z) θi)
      (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨-, hxdiff, -, hydiff⟩ := hcd i a ha
  intro z hz
  have hx := (hxdiff z hz).const_mul θi
  have hy := (hydiff z hz).const_mul (1 - θi)
  have hsum : DifferentiableWithinAt ℝ
      (fun w ↦ θi * x i (Function.update a i w) + (1 - θi) * y i (Function.update a i w))
      (Set.Icc (0 : ℝ) 1) z :=
    hx.fun_add hy
  simpa only [nominalCost_apply] using hsum

/-- Convexity of the `i`-th coordinate slice of `incentivizedCost` on `[0, 1]`. -/
theorem convexOn_incentivizedCost_slice {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (i : ι) {a : ι → ℝ} (ha : a ∈ actionSpace ι)
    {θi : ℝ} (hθi : θi ∈ Set.Icc (0 : ℝ) 1) (ui : ℝ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun z ↦ incentivizedCost x y i (Function.update a i z) θi ui) := by
  have hc := convexOn_nominalCost_slice hcd i ha hθi
  refine ⟨convex_Icc 0 1, fun s hs t ht c d hcn hdn hcd1 ↦ ?_⟩
  have h1 := hc.2 hs ht hcn hdn hcd1
  simp only [incentivizedCost_apply, Function.update_self, smul_eq_mul] at h1 ⊢
  linarith

/-- Differentiability of the `i`-th coordinate slice of `incentivizedCost` on `[0, 1]`. -/
theorem differentiableOn_incentivizedCost_slice {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (i : ι) {a : ι → ℝ} (ha : a ∈ actionSpace ι)
    (θi ui : ℝ) :
    DifferentiableOn ℝ (fun z ↦ incentivizedCost x y i (Function.update a i z) θi ui)
      (Set.Icc (0 : ℝ) 1) := by
  have hdiff := differentiableOn_nominalCost_slice hcd i ha θi
  intro z hz
  have hlin : DifferentiableWithinAt ℝ (fun w : ℝ ↦ ui * w) (Set.Icc (0 : ℝ) 1) z :=
    (differentiable_id.const_mul ui).differentiableAt.differentiableWithinAt
  have hsub := (hdiff z hz).fun_sub hlin
  refine hsub.congr (fun w _ ↦ ?_) ?_
  · simp [incentivizedCost_apply]
  · simp [incentivizedCost_apply]

/-- Linearity of `partialActionDeriv` for `nominalCost`:
$\mathrm{D}_{a_i} c_i(a, \theta_i) =
  \theta_i \mathrm{D}_{a_i} x_i(a) + (1 - \theta_i) \mathrm{D}_{a_i} y_i(a)$. -/
theorem partialActionDeriv_nominalCost {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {i : ι} {a : ι → ℝ} (ha : a ∈ actionSpace ι) (θi : ℝ) :
    partialActionDeriv (fun a' ↦ nominalCost x y i a' θi) i a =
      θi * partialActionDeriv (x i) i a + (1 - θi) * partialActionDeriv (y i) i a := by
  obtain ⟨-, hxdiff, -, hydiff⟩ := hcd i a ha
  have hai : a i ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp ha) i
  have hux := (hxdiff (a i) hai).hasDerivWithinAt.const_mul θi
  have huy := (hydiff (a i) hai).hasDerivWithinAt.const_mul (1 - θi)
  have hud : HasDerivWithinAt (fun z ↦ nominalCost x y i (Function.update a i z) θi)
      (θi * derivWithin (fun z ↦ x i (Function.update a i z)) (Set.Icc (0 : ℝ) 1) (a i) +
        (1 - θi) * derivWithin (fun z ↦ y i (Function.update a i z)) (Set.Icc (0 : ℝ) 1) (a i))
      (Set.Icc (0 : ℝ) 1) (a i) :=
    (hux.fun_add huy).congr (fun _ _ ↦ rfl) rfl
  exact hud.derivWithin ((uniqueDiffOn_Icc zero_lt_one) (a i) hai)

/-- Shift rule for `partialActionDeriv` of `incentivizedCost`:
$\mathrm{D}_{a_i} \ell_i(a, \theta_i, u_i) = \mathrm{D}_{a_i} c_i(a, \theta_i) - u_i$. -/
theorem partialActionDeriv_incentivizedCost {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {i : ι} {a : ι → ℝ} (ha : a ∈ actionSpace ι)
    (θi ui : ℝ) :
    partialActionDeriv (fun a' ↦ incentivizedCost x y i a' θi ui) i a =
      partialActionDeriv (fun a' ↦ nominalCost x y i a' θi) i a - ui := by
  have hai : a i ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp ha) i
  have hcdiff := differentiableOn_nominalCost_slice hcd i ha θi (a i) hai
  have hud : HasDerivWithinAt (fun z ↦ incentivizedCost x y i (Function.update a i z) θi ui)
      (partialActionDeriv (fun a' ↦ nominalCost x y i a' θi) i a - ui)
      (Set.Icc (0 : ℝ) 1) (a i) := by
    have hlin : HasDerivWithinAt (fun z : ℝ ↦ ui * z) ui (Set.Icc (0 : ℝ) 1) (a i) := by
      simpa using ((hasDerivAt_id (a i)).const_mul ui).hasDerivWithinAt
    have hsub := hcdiff.hasDerivWithinAt.fun_sub hlin
    refine hsub.congr (fun z _ ↦ ?_) ?_
    · simp [incentivizedCost_apply]
    · simp [incentivizedCost_apply]
  exact hud.derivWithin ((uniqueDiffOn_Icc zero_lt_one) (a i) hai)

/-- When `x i` is non-increasing in coordinate `i`, its coordinate derivative
$\mathrm{D}_{a_i} x_i(a)$ is non-positive at every $a \in A$. -/
theorem partialActionDeriv_emission_nonpos {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) (hdec : IsEmissionNonincreasing x) {i : ι}
    {a : ι → ℝ} (ha : a ∈ actionSpace ι) :
    partialActionDeriv (x i) i a ≤ 0 := by
  obtain ⟨-, hxdiff, -, -⟩ := hcd i a ha
  have hai : a i ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp ha) i
  have hant := hdec i a ha
  have hd := (hxdiff (a i) hai).hasDerivWithinAt
  have hslope : ∀ z ∈ Set.Icc (0 : ℝ) 1 \ {a i},
      slope (fun t ↦ x i (Function.update a i t)) (a i) z ≤ 0 := by
    intro z ⟨hz, hne⟩
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfx : x i (Function.update a i (a i)) ≤ x i (Function.update a i z) :=
        hant hz hai hlt.le
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hfx) (sub_nonpos.mpr hlt.le)
    · have hfx : x i (Function.update a i z) ≤ x i (Function.update a i (a i)) :=
        hant hai hz hgt.le
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfx) (sub_nonneg.mpr hgt.le)
  have htend := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hnebot : (𝓝[Set.Icc (0 : ℝ) 1 \ {a i}] (a i)).NeBot := by
    rcases eq_or_lt_of_le hai.1 with h0 | h0
    · rw [← h0]
      refine (left_nhdsWithin_Ioc_neBot (zero_lt_one : (0 : ℝ) < 1)).mono ?_
      refine nhdsWithin_mono (0 : ℝ) fun z ⟨h0z, hz1⟩ ↦ ?_
      exact ⟨⟨le_of_lt h0z, hz1⟩, ne_of_gt h0z⟩
    · refine (right_nhdsWithin_Ico_neBot h0).mono ?_
      refine nhdsWithin_mono (a i) fun z ⟨h0z, hza⟩ ↦ ?_
      exact ⟨⟨h0z, (le_of_lt hza).trans hai.2⟩, ne_of_lt hza⟩
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hslope)

/-- Monotonicity of the coordinate derivative `partialActionDeriv` for convex `x i` on `[0, 1]`
($\mathrm{D}_{a_i} x_i(\hat a_i, a_{-i}) \ge \mathrm{D}_{a_i} x_i(a_i, a_{-i})$ for
$\hat a_i \ge a_i$). -/
theorem partialActionDeriv_emission_mono {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {i : ι} {a : ι → ℝ} (ha : a ∈ actionSpace ι)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (0 : ℝ) 1)
    (hle : z₁ ≤ z₂) :
    partialActionDeriv (x i) i (Function.update a i z₁) ≤
      partialActionDeriv (x i) i (Function.update a i z₂) := by
  obtain ⟨hxconv, hxdiff, -, -⟩ := hcd i a ha
  simpa only [partialActionDeriv_update] using
    hxconv.monotoneOn_derivWithin hxdiff hz₁ hz₂ hle

end CalculusHelpers

/-! ### Existence of Nash equilibrium in the induced eco-driving game -/

section NashExistence

variable {ι : Type*} [DecidableEq ι]

/-- Under coordinatewise convexity and differentiability together with joint continuity of
`x i` and `y i` on `actionSpace ι`, the induced eco-driving game admits at least one Nash
equilibrium for any `θ ∈ typeSpace ι` and `u : ι → ℝ`. -/
theorem exists_isEDGNashEquilibrium [Finite ι] {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y)
    (hx_cont : ∀ i, ContinuousOn (x i) (actionSpace ι))
    (hy_cont : ∀ i, ContinuousOn (y i) (actionSpace ι))
    {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) (u : ι → ℝ) :
    ∃ aStar, IsEDGNashEquilibrium x y θ u aStar := by
  have hne : ∀ _ : ι, (Set.Icc (0 : ℝ) 1).Nonempty := fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hcomp : ∀ _ : ι, IsCompact (Set.Icc (0 : ℝ) 1) := fun _ ↦ isCompact_Icc
  have hcont : ∀ i, ContinuousOn (edgPayoff x y θ u i)
      (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1) := by
    intro i
    change ContinuousOn (fun a ↦ -(θ i * x i a + (1 - θ i) * y i a - u i * a i)) (actionSpace ι)
    refine (((continuousOn_const.mul (hx_cont i)).add
      (continuousOn_const.mul (hy_cont i))).sub
      (continuousOn_const.mul (continuous_apply i).continuousOn)).neg
  have hqc : ∀ i, ∀ a ∈ Set.pi Set.univ (fun _ : ι ↦ Set.Icc (0 : ℝ) 1),
      QuasiconcaveOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun z ↦ edgPayoff x y θ u i (Function.update a i z)) := by
    intro i a ha
    have haA : a ∈ actionSpace ι := ha
    have hθi : θ i ∈ Set.Icc (0 : ℝ) 1 := (mem_typeSpace_iff.mp hθ) i
    have hconv := convexOn_incentivizedCost_slice hcd i haA hθi (u i)
    have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun z ↦ edgPayoff x y θ u i (Function.update a i z)) :=
      hconv.neg.congr fun z _ ↦ by simp [edgPayoff_apply]
    exact hconc.quasiconcaveOn
  exact GameTheory.exists_isNashEquilibriumOn_of_quasiconcaveOn hne hcomp hcont hqc

end NashExistence

/-! ### Obedience and its characterizations -/

section Obedience

variable {ι : Type*} [DecidableEq ι]

/-- Given type profile `θ`, an incentive mechanism `(f, u)` is *obedient* if for every driver `i`
and every lower eco-driving level `ai ∈ [0, 1]` with `ai < f θ i`, complying at `f θ i` does not
increase driver `i`'s incentivized cost. -/
@[expose] def IsObedient (x y : ι → (ι → ℝ) → ℝ) (f u : (ι → ℝ) → (ι → ℝ)) (θ : ι → ℝ) : Prop :=
  ∀ i, ∀ ai ∈ Set.Icc (0 : ℝ) 1, ai < f θ i →
    incentivizedCost x y i (f θ) (θ i) (u θ i) ≤
      incentivizedCost x y i (Function.update (f θ) i ai) (θ i) (u θ i)

/-- Definitional equality for `IsObedient`. -/
theorem isObedient_def (x y : ι → (ι → ℝ) → ℝ) (f u : (ι → ℝ) → (ι → ℝ)) (θ : ι → ℝ) :
    IsObedient x y f u θ =
      (∀ i, ∀ ai ∈ Set.Icc (0 : ℝ) 1, ai < f θ i →
        incentivizedCost x y i (f θ) (θ i) (u θ i) ≤
          incentivizedCost x y i (Function.update (f θ) i ai) (θ i) (u θ i)) :=
  rfl

/-- Logical characterization of `IsObedient` written directly in terms of `nominalCost`. -/
@[simp, grind =]
theorem isObedient_iff {x y : ι → (ι → ℝ) → ℝ} {f u : (ι → ℝ) → (ι → ℝ)} {θ : ι → ℝ} :
    IsObedient x y f u θ ↔
      ∀ i, ∀ ai ∈ Set.Icc (0 : ℝ) 1, ai < f θ i →
        nominalCost x y i (f θ) (θ i) - u θ i * f θ i ≤
          nominalCost x y i (Function.update (f θ) i ai) (θ i) - u θ i * ai := by
  simp [isObedient_def, incentivizedCost_apply, Function.update_self]

/-- Secant emission rate $\xi_i(a_i, a) = \frac{x_i(a) - x_i(a_i, a_{-i})}{a_i' - a_i}$ comparing
the recommendation at `a` to a deviation `ai`. -/
@[expose] noncomputable def emissionRate (x : ι → (ι → ℝ) → ℝ) (i : ι) (ai : ℝ) (a : ι → ℝ) :
    ℝ :=
  (x i a - x i (Function.update a i ai)) / (a i - ai)

/-- Definitional equality for `emissionRate`. -/
theorem emissionRate_def (x : ι → (ι → ℝ) → ℝ) (i : ι) (ai : ℝ) (a : ι → ℝ) :
    emissionRate x i ai a = (x i a - x i (Function.update a i ai)) / (a i - ai) :=
  rfl

/-- Pointwise evaluation formula for `emissionRate`. -/
@[simp, grind =]
theorem emissionRate_apply (x : ι → (ι → ℝ) → ℝ) (i : ι) (ai : ℝ) (a : ι → ℝ) :
    emissionRate x i ai a = (x i a - x i (Function.update a i ai)) / (a i - ai) :=
  rfl

/-- Secant travel-time rate $\tau_i(a_i, a) = \frac{y_i(a) - y_i(a_i, a_{-i})}{a_i' - a_i}$
comparing the recommendation at `a` to a deviation `ai`. -/
@[expose] noncomputable def travelTimeRate (y : ι → (ι → ℝ) → ℝ) (i : ι) (ai : ℝ) (a : ι → ℝ) :
    ℝ :=
  (y i a - y i (Function.update a i ai)) / (a i - ai)

/-- Definitional equality for `travelTimeRate`. -/
theorem travelTimeRate_def (y : ι → (ι → ℝ) → ℝ) (i : ι) (ai : ℝ) (a : ι → ℝ) :
    travelTimeRate y i ai a = (y i a - y i (Function.update a i ai)) / (a i - ai) :=
  rfl

/-- Pointwise evaluation formula for `travelTimeRate`. -/
@[simp, grind =]
theorem travelTimeRate_apply (y : ι → (ι → ℝ) → ℝ) (i : ι) (ai : ℝ) (a : ι → ℝ) :
    travelTimeRate y i ai a = (y i a - y i (Function.update a i ai)) / (a i - ai) :=
  rfl

/-- Under `IsEmissionNonincreasing`, `emissionRate x i ai a ≤ 0` for `ai ∈ [0, 1]` with
`ai < a i`. -/
theorem emissionRate_nonpos {x : ι → (ι → ℝ) → ℝ} (hdec : IsEmissionNonincreasing x)
    {i : ι} {a : ι → ℝ} (ha : a ∈ actionSpace ι) {ai : ℝ} (hai : ai ∈ Set.Icc (0 : ℝ) 1)
    (hlt : ai < a i) :
    emissionRate x i ai a ≤ 0 := by
  rw [emissionRate_apply]
  have ha_i : a i ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp ha) i
  have hle : x i a ≤ x i (Function.update a i ai) := by
    simpa only [Function.update_eq_self] using hdec i a ha hai ha_i hlt.le
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr hlt).le

/-- At any `θ`, a mechanism `(f, u)` is obedient if and only if for every driver `i` and every
`ai ∈ [0, 1]` with `ai < f θ i`,
`θ i * emissionRate x i ai (f θ) + (1 - θ i) * travelTimeRate y i ai (f θ) ≤ u θ i`. -/
theorem isObedient_iff_rate_bound (x y : ι → (ι → ℝ) → ℝ)
    (f u : (ι → ℝ) → (ι → ℝ)) (θ : ι → ℝ) :
    IsObedient x y f u θ ↔
      ∀ i, ∀ ai ∈ Set.Icc (0 : ℝ) 1, ai < f θ i →
        θ i * emissionRate x i ai (f θ) + (1 - θ i) * travelTimeRate y i ai (f θ) ≤ u θ i := by
  rw [isObedient_iff]
  refine forall_congr' fun i ↦ forall_congr' fun ai ↦ imp_congr_right fun _ ↦
    imp_congr_right fun hlt ↦ ?_
  have hpos : 0 < f θ i - ai := sub_pos.mpr hlt
  rw [emissionRate_apply, travelTimeRate_apply, nominalCost_apply, nominalCost_apply]
  have hcomb :
      θ i * ((x i (f θ) - x i (Function.update (f θ) i ai)) / (f θ i - ai)) +
        (1 - θ i) * ((y i (f θ) - y i (Function.update (f θ) i ai)) / (f θ i - ai)) =
      ((θ i * x i (f θ) + (1 - θ i) * y i (f θ)) -
        (θ i * x i (Function.update (f θ) i ai) +
          (1 - θ i) * y i (Function.update (f θ) i ai))) / (f θ i - ai) := by
    field_simp [hpos.ne']
    ring
  rw [hcomb, div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Mechanism `(f, u)` implements `f` in Nash equilibrium at type profile `θ`. -/
@[expose] def ImplementsInNash (x y : ι → (ι → ℝ) → ℝ) (f u : (ι → ℝ) → (ι → ℝ)) (θ : ι → ℝ) :
    Prop :=
  IsEDGNashEquilibrium x y θ (u θ) (f θ)

/-- Definitional equality for `ImplementsInNash`. -/
theorem implementsInNash_def (x y : ι → (ι → ℝ) → ℝ) (f u : (ι → ℝ) → (ι → ℝ)) (θ : ι → ℝ) :
    ImplementsInNash x y f u θ = IsEDGNashEquilibrium x y θ (u θ) (f θ) :=
  rfl

/-- Logical characterization of `ImplementsInNash`. -/
@[simp, grind =]
theorem implementsInNash_iff {x y : ι → (ι → ℝ) → ℝ} {f u : (ι → ℝ) → (ι → ℝ)} {θ : ι → ℝ} :
    ImplementsInNash x y f u θ ↔ IsEDGNashEquilibrium x y θ (u θ) (f θ) :=
  Iff.rfl

/-- If mechanism `(f, u)` implements `f` in Nash equilibrium at `θ`, then `(f, u)` is obedient
at `θ`. -/
theorem isObedient_of_implementsInNash {x y : ι → (ι → ℝ) → ℝ}
    {f u : (ι → ℝ) → (ι → ℝ)} {θ : ι → ℝ}
    (himpl : ImplementsInNash x y f u θ) :
    IsObedient x y f u θ := by
  intro i ai hai _
  exact (implementsInNash_iff.mp himpl).le hai

/-- Obedience guarantees that at `f_{-i}(θ)`, `f_i(θ)` outperforms all `ai < f_i(θ)`; hence when
each driver's incentivized cost is continuous on `[0, 1]`, there exists an optimal unilateral
response `aiStar ≥ f θ i`. -/
theorem exists_bestResponse_ge_of_isObedient {x y : ι → (ι → ℝ) → ℝ}
    {f u : (ι → ℝ) → (ι → ℝ)} {θ : ι → ℝ} (hf : f θ ∈ actionSpace ι)
    (hob : IsObedient x y f u θ)
    (hcont : ∀ i, ContinuousOn
      (fun ai ↦ incentivizedCost x y i (Function.update (f θ) i ai) (θ i) (u θ i))
      (Set.Icc (0 : ℝ) 1)) (i : ι) :
    ∃ aiStar ∈ Set.Icc (0 : ℝ) 1, f θ i ≤ aiStar ∧
      IsMinOn (fun ai ↦ incentivizedCost x y i (Function.update (f θ) i ai) (θ i) (u θ i))
        (Set.Icc (0 : ℝ) 1) aiStar := by
  have hfi : f θ i ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp hf) i
  have hne : (Set.Icc (f θ i) 1).Nonempty := ⟨f θ i, left_mem_Icc.mpr hfi.2⟩
  have hsub : Set.Icc (f θ i) 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_left hfi.1
  obtain ⟨aiStar, haiStar_mem, haiStar_min⟩ :=
    isCompact_Icc.exists_isMinOn hne ((hcont i).mono hsub)
  refine ⟨aiStar, hsub haiStar_mem, haiStar_mem.1, fun ai hai ↦ ?_⟩
  rcases lt_or_ge ai (f θ i) with hlt | hge
  · have h1 : incentivizedCost x y i (Function.update (f θ) i aiStar) (θ i) (u θ i) ≤
        incentivizedCost x y i (Function.update (f θ) i (f θ i)) (θ i) (u θ i) :=
      haiStar_min (left_mem_Icc.mpr hfi.2)
    have h2 : incentivizedCost x y i (f θ) (θ i) (u θ i) ≤
        incentivizedCost x y i (Function.update (f θ) i ai) (θ i) (u θ i) :=
      hob i ai hai hlt
    rw [Function.update_eq_self] at h1
    exact h1.trans h2
  · exact haiStar_min ⟨hge, hai.2⟩

end Obedience

end Papers.arxiv_2410_07952
