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

public import Papers.arxiv_2410_07952.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.DenselyOrdered

/-!
# First-Best Eco-Driving Incentive Mechanism

This module formalizes Section 4 ("First-best Eco-driving Incentive Mechanism") of Niazi, Cho,
Dahleh, Dong, and Wu (2025), *Eco-driving Incentive Mechanisms for Mitigating Emissions in Urban
Transportation* (`arXiv:2410.07952v1`).

## Main declarations

- `Papers.arxiv_2410_07952.edgEquilibriumSet`,
  `Papers.arxiv_2410_07952.firstBestFeasibleSet`,
  `Papers.arxiv_2410_07952.IsFirstBestOptimal`: Nash equilibrium correspondence $A^*$
  (`eq:A-star`), bilevel feasible set (`eq:mech-ne`–`eq:mech-bc`), and optimal first-best EDIM
  solutions (`eq:mech`).
- `Papers.arxiv_2410_07952.isMinOn_sub_mul_Icc_iff`: exact KKT optimality characterization for
  a convex differentiable univariate cost $g(z) - u z$ on $[0, 1]$.
- `Papers.arxiv_2410_07952.isEDGNashEquilibrium_iff_kkt`: exact KKT characterization of
  induced eco-driving game Nash equilibria on $[0, 1]^n$.
- `Papers.arxiv_2410_07952.firstBestMinRate`,
  `Papers.arxiv_2410_07952.firstBestExactEquivSet`,
  `Papers.arxiv_2410_07952.isFirstBestOptimal_iff_exactEquiv`: exact single-level reformulation
  of the bilevel first-best EDIM across all boundary and interior regimes.
- `Papers.arxiv_2410_07952.firstBestEquivRate`,
  `Papers.arxiv_2410_07952.firstBestEquivFeasibleSet`,
  `Papers.arxiv_2410_07952.isFirstBestOptimal_iff_equiv_of_regular`: repaired Theorem 1
  (`thm:mech-equiv`) under positivity on $a_i$ and nonnegative marginal nominal costs on
  $a_i < 1$, together with Section 4.3 obedience verification
  (`Papers.arxiv_2410_07952.isObedient_of_firstBestEquivRate`), the degenerate
  non-positive derivative regime (`Papers.arxiv_2410_07952.isMinOn_one_of_deriv_nonpos`), and
  existence of optimal first-best profiles (`Papers.arxiv_2410_07952.exists_isFirstBestOptimal`).

## Source correspondence

- `main.tex` (`arXiv:2410.07952v1`):
  - Section 4.2: `edgEquilibriumSet`, `firstBestFeasibleSet`,
    `IsFirstBestOptimal`, `exists_isFirstBestOptimal`.
  - Section 4.3 (`\label{thm:mech-equiv}`,
    proof L520–537, and obedience verification L542–549): `isMinOn_sub_mul_Icc_iff`,
    `isEDGNashEquilibrium_iff_kkt`, `firstBestMinRate`, `firstBestExactEquivSet`,
    `isFirstBestOptimal_iff_exactEquiv`, `firstBestEquivRate`, `firstBestEquivFeasibleSet`,
    `isFirstBestOptimal_iff_equiv_of_regular`, `isMinOn_one_of_deriv_nonpos`,
    `isObedient_of_firstBestEquivRate`.

## Formalization Notes

- Theorem 1 (`\label{thm:mech-equiv}`, `main.tex:502-519`) asserts unconditional equivalence
  between `(6)` (`firstBestFeasibleSet`) and `(8)-(9)` (`firstBestEquivFeasibleSet`,
  `firstBestEquivRate`). Two boundary/interior regimes break literal equivalence: (i) when $a_i = 0$
  and $\D_{a_i} c_i(a, \theta_i) > 0$, `(6)` admits $u_i = 0$ whereas `(8)-(9)` charges
  $|\D_{a_i} c_i(a, \theta_i)|_+ > 0$ against the budget; (ii) when $0 < a_i < 1$ and
  $\D_{a_i} c_i(a, \theta_i) < 0$, `(8)` charges $0$ and can admit feasible or optimal profiles
  that cannot be Nash equilibria for any $u_i \ge 0$. `isFirstBestOptimal_iff_exactEquiv` gives
  the exact unguarded reformulation, `isFirstBestOptimal_iff_equiv_of_regular` states the repaired
  equivalence under interior/nonnegative-marginal regularity, and `Counterexamples.lean` provides
  explicit counterexamples to both unguarded directions.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2410_07952

/-! ### First-best bilevel formulation and Nash equilibrium set -/

section FirstBestFormulation

/-- Set $A^*$ of all Nash equilibria of the induced eco-driving game at $(\theta, u)$ (`eq:A-star`).
-/
@[expose] def edgEquilibriumSet {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (θ u : ι → ℝ) : Set (ι → ℝ) :=
  {aStar | IsEDGNashEquilibrium x y θ u aStar}

/-- Definitional equality for `edgEquilibriumSet`. -/
theorem edgEquilibriumSet_def {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (θ u : ι → ℝ) :
    edgEquilibriumSet x y θ u = {aStar | IsEDGNashEquilibrium x y θ u aStar} :=
  rfl

/-- Membership characterization for `edgEquilibriumSet`. -/
@[simp, grind =]
theorem mem_edgEquilibriumSet_iff {ι : Type*} [DecidableEq ι] {x y : ι → (ι → ℝ) → ℝ}
    {θ u aStar : ι → ℝ} :
    aStar ∈ edgEquilibriumSet x y θ u ↔ IsEDGNashEquilibrium x y θ u aStar :=
  Iff.rfl

/-- Bilevel feasible set of pairs `(a, u)` satisfying Nash equilibrium implementation and the
nonnegative budget constraint $\sum_i u_i \le b$. -/
@[expose] def firstBestFeasibleSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → (ι → ℝ) → ℝ) (θ : ι → ℝ) (b : ℝ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | IsEDGNashEquilibrium x y θ p.2 p.1 ∧ p.2 ∈ incentiveSpace ι ∧ ∑ i, p.2 i ≤ b}

/-- Definitional equality for `firstBestFeasibleSet`. -/
theorem firstBestFeasibleSet_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → (ι → ℝ) → ℝ) (θ : ι → ℝ) (b : ℝ) :
    firstBestFeasibleSet x y θ b =
      {p | IsEDGNashEquilibrium x y θ p.2 p.1 ∧ p.2 ∈ incentiveSpace ι ∧ ∑ i, p.2 i ≤ b} :=
  rfl

/-- Membership characterization for `firstBestFeasibleSet`. -/
@[simp, grind =]
theorem mem_firstBestFeasibleSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → (ι → ℝ) → ℝ} {θ : ι → ℝ} {b : ℝ} {a u : ι → ℝ} :
    (a, u) ∈ firstBestFeasibleSet x y θ b ↔
      IsEDGNashEquilibrium x y θ u a ∧ u ∈ incentiveSpace ι ∧ ∑ i, u i ≤ b :=
  Iff.rfl

/-- Optimality predicate for the first-best bilevel program: `(aStar, uStar)` is feasible and
minimizes total emissions among all feasible pairs `(a, u)`. -/
@[expose] def IsFirstBestOptimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → (ι → ℝ) → ℝ) (θ : ι → ℝ) (b : ℝ) (aStar uStar : ι → ℝ) : Prop :=
  (aStar, uStar) ∈ firstBestFeasibleSet x y θ b ∧
    IsMinOn (fun p ↦ totalEmissions x p.1) (firstBestFeasibleSet x y θ b) (aStar, uStar)

/-- Definitional equality for `IsFirstBestOptimal`. -/
theorem isFirstBestOptimal_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → (ι → ℝ) → ℝ) (θ : ι → ℝ) (b : ℝ) (aStar uStar : ι → ℝ) :
    IsFirstBestOptimal x y θ b aStar uStar =
      ((aStar, uStar) ∈ firstBestFeasibleSet x y θ b ∧
        IsMinOn (fun p ↦ totalEmissions x p.1) (firstBestFeasibleSet x y θ b) (aStar, uStar)) :=
  rfl

/-- Logical characterization of `IsFirstBestOptimal`. -/
@[simp, grind =]
theorem isFirstBestOptimal_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → (ι → ℝ) → ℝ} {θ : ι → ℝ} {b : ℝ} {aStar uStar : ι → ℝ} :
    IsFirstBestOptimal x y θ b aStar uStar ↔
      (aStar, uStar) ∈ firstBestFeasibleSet x y θ b ∧
        IsMinOn (fun p ↦ totalEmissions x p.1) (firstBestFeasibleSet x y θ b) (aStar, uStar) :=
  Iff.rfl

end FirstBestFormulation

/-! ### Exact univariate KKT optimality on `[0, 1]` -/

section UnivariateKKT

private lemma derivWithin_sub_mul_Icc {g : ℝ → ℝ} {u z : ℝ}
    (hg : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) 1)) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (fun t ↦ g t - u * t) (Set.Icc (0 : ℝ) 1) z =
      derivWithin g (Set.Icc (0 : ℝ) 1) z - u := by
  have h1 := (hg z hz).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ u * t) u (Set.Icc (0 : ℝ) 1) z := by
    simpa using ((hasDerivAt_id z).const_mul u).hasDerivWithinAt
  exact (h1.fun_sub h2).derivWithin ((uniqueDiffOn_Icc zero_lt_one) z hz)

private lemma convexOn_sub_mul_Icc {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g)
    (u : ℝ) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ g t - u * t) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht c d hc hd hcd1 ↦ ?_⟩
  have h1 := hg.2 hs ht hc hd hcd1
  simp only [smul_eq_mul] at h1 ⊢
  nlinarith

private lemma differentiableOn_sub_mul_Icc {g : ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) 1)) (u : ℝ) :
    DifferentiableOn ℝ (fun t ↦ g t - u * t) (Set.Icc (0 : ℝ) 1) :=
  fun z hz ↦ (hg z hz).fun_sub
    (differentiable_id.const_mul u).differentiableAt.differentiableWithinAt

/-- Exact KKT optimality characterization for minimizing `z ↦ g z - u * z` over `[0, 1]` when
`g` is convex and differentiable on `[0, 1]`. -/
theorem isMinOn_sub_mul_Icc_iff {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) (hdiff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) 1))
    {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    IsMinOn (fun z ↦ g z - u * z) (Set.Icc (0 : ℝ) 1) z₀ ↔
      (z₀ = 0 → u ≤ derivWithin g (Set.Icc (0 : ℝ) 1) 0) ∧
      (0 < z₀ → z₀ < 1 → u = derivWithin g (Set.Icc (0 : ℝ) 1) z₀) ∧
      (z₀ = 1 → derivWithin g (Set.Icc (0 : ℝ) 1) 1 ≤ u) := by
  let φ : ℝ → ℝ := fun z ↦ g z - u * z
  have hφ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := convexOn_sub_mul_Icc hconv u
  have hφ_diff : DifferentiableOn ℝ φ (Set.Icc (0 : ℝ) 1) := differentiableOn_sub_mul_Icc hdiff u
  have hφ_deriv : derivWithin φ (Set.Icc (0 : ℝ) 1) z₀ =
      derivWithin g (Set.Icc (0 : ℝ) 1) z₀ - u := derivWithin_sub_mul_Icc hdiff hz₀
  constructor
  · intro hmin
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have hd : HasDerivWithinAt φ (derivWithin φ (Set.Icc (0 : ℝ) 1) 0) (Set.Icc (0 : ℝ) 1) 0 :=
        (hφ_diff 0 hz₀).hasDerivWithinAt
      have htend : Tendsto (slope φ 0) (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0)
          (𝓝 (derivWithin φ (Set.Icc (0 : ℝ) 1) 0)) :=
        hasDerivWithinAt_iff_tendsto_slope.mp hd
      have hnonneg : ∀ z ∈ Set.Icc (0 : ℝ) 1 \ {0}, 0 ≤ slope φ 0 z := by
        intro z ⟨hz, hne⟩
        rw [slope_def_field]
        have hpos : 0 < z - 0 := sub_pos.mpr (lt_of_le_of_ne hz.1 (Ne.symm hne))
        exact div_nonneg (sub_nonneg.mpr (hmin hz)) hpos.le
      have hnebot : (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0).NeBot := by
        refine (left_nhdsWithin_Ioc_neBot (zero_lt_one : (0 : ℝ) < 1)).mono ?_
        refine nhdsWithin_mono (0 : ℝ) fun z ⟨h0z, hz1⟩ ↦ ?_
        exact ⟨⟨le_of_lt h0z, hz1⟩, ne_of_gt h0z⟩
      have h0 : 0 ≤ derivWithin φ (Set.Icc (0 : ℝ) 1) 0 :=
        ge_of_tendsto htend (eventually_nhdsWithin_of_forall hnonneg)
      linarith
    · intro hlt0 hlt1
      have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 z₀ := Icc_mem_nhds hlt0 hlt1
      have hloc : IsLocalMin φ z₀ := hmin.isLocalMin hnhds
      have hd0 : deriv φ z₀ = 0 := hloc.deriv_eq_zero
      have hdeq : derivWithin φ (Set.Icc (0 : ℝ) 1) z₀ = deriv φ z₀ :=
        ((hφ_diff z₀ hz₀).differentiableAt hnhds).hasDerivAt.hasDerivWithinAt.derivWithin
          ((uniqueDiffOn_Icc zero_lt_one) z₀ hz₀)
      linarith
    · rintro rfl
      have hd : HasDerivWithinAt φ (derivWithin φ (Set.Icc (0 : ℝ) 1) 1) (Set.Icc (0 : ℝ) 1) 1 :=
        (hφ_diff 1 hz₀).hasDerivWithinAt
      have htend : Tendsto (slope φ 1) (𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1)
          (𝓝 (derivWithin φ (Set.Icc (0 : ℝ) 1) 1)) :=
        hasDerivWithinAt_iff_tendsto_slope.mp hd
      have hnonpos : ∀ z ∈ Set.Icc (0 : ℝ) 1 \ {1}, slope φ 1 z ≤ 0 := by
        intro z ⟨hz, hne⟩
        rw [slope_def_field]
        have hneg : z - 1 < 0 := sub_neg.mpr (lt_of_le_of_ne hz.2 hne)
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin hz)) hneg.le
      have hnebot : (𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1).NeBot := by
        refine (right_nhdsWithin_Ico_neBot (zero_lt_one : (0 : ℝ) < 1)).mono ?_
        refine nhdsWithin_mono (1 : ℝ) fun z ⟨h0z, hz1⟩ ↦ ?_
        exact ⟨⟨h0z, le_of_lt hz1⟩, ne_of_lt hz1⟩
      have h1 : derivWithin φ (Set.Icc (0 : ℝ) 1) 1 ≤ 0 :=
        le_of_tendsto htend (eventually_nhdsWithin_of_forall hnonpos)
      linarith
  · rintro ⟨hk0, hki, hk1⟩ z hz
    change φ z₀ ≤ φ z
    rcases eq_or_lt_of_le hz₀.1 with rfl | hlt0
    · rcases eq_or_lt_of_le hz.1 with rfl | h0z
      · exact le_rfl
      · have hle : 0 ≤ derivWithin φ (Set.Icc (0 : ℝ) 1) 0 := by
          have := hk0 rfl; linarith
        have hsl : derivWithin φ (Set.Icc (0 : ℝ) 1) 0 ≤ slope φ 0 z :=
          hφ_conv.derivWithin_le_slope hz₀ hz h0z (hφ_diff 0 hz₀)
        have hpos : 0 ≤ slope φ 0 z := hle.trans hsl
        rw [slope_def_field] at hpos
        exact sub_nonneg.mp ((div_nonneg_iff.mp hpos).elim (fun h ↦ h.1) (fun h ↦ by linarith))
    · rcases eq_or_lt_of_le hz₀.2 with rfl | hlt1
      · rcases eq_or_lt_of_le hz.2 with rfl | hz1
        · exact le_rfl
        · have hle : derivWithin φ (Set.Icc (0 : ℝ) 1) 1 ≤ 0 := by
            have := hk1 rfl; linarith
          have hsl : slope φ z 1 ≤ derivWithin φ (Set.Icc (0 : ℝ) 1) 1 :=
            hφ_conv.slope_le_derivWithin hz hz₀ hz1 (hφ_diff 1 hz₀)
          have hnonpos : slope φ z 1 ≤ 0 := hsl.trans hle
          rw [slope_def_field] at hnonpos
          have hden : 0 < 1 - z := sub_pos.mpr hz1
          have hnum : (φ 1 - φ z) ≤ 0 * (1 - z) := (div_le_iff₀ hden).mp hnonpos
          linarith
      · have heq : derivWithin φ (Set.Icc (0 : ℝ) 1) z₀ = 0 := by
          have := hki hlt0 hlt1; linarith
        rcases lt_trichotomy z₀ z with hlt | rfl | hgt
        · have hsl : derivWithin φ (Set.Icc (0 : ℝ) 1) z₀ ≤ slope φ z₀ z :=
            hφ_conv.derivWithin_le_slope hz₀ hz hlt (hφ_diff z₀ hz₀)
          have hpos : 0 ≤ slope φ z₀ z := by linarith
          rw [slope_def_field] at hpos
          have hden : 0 < z - z₀ := sub_pos.mpr hlt
          rcases div_nonneg_iff.mp hpos with ⟨hnum, _⟩ | ⟨_, hbad⟩
          · exact sub_nonneg.mp hnum
          · linarith
        · exact le_rfl
        · have hsl : slope φ z z₀ ≤ derivWithin φ (Set.Icc (0 : ℝ) 1) z₀ :=
            hφ_conv.slope_le_derivWithin hz hz₀ hgt (hφ_diff z₀ hz₀)
          have hnonpos : slope φ z z₀ ≤ 0 := by linarith
          rw [slope_def_field] at hnonpos
          have hden : 0 < z₀ - z := sub_pos.mpr hgt
          rcases div_nonpos_iff.mp hnonpos with ⟨hnum, _⟩ | ⟨_, hbad⟩
          · linarith
          · linarith

/-- When the derivative of `g` on `[0, 1]` is non-positive everywhere on `[0, 1]`, `z = 1`
minimizes `g z - u * z` over `[0, 1]` for every `u ≥ 0`. -/
theorem isMinOn_one_of_deriv_nonpos {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g) (hdiff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) 1))
    (hnonpos : ∀ z ∈ Set.Icc (0 : ℝ) 1, derivWithin g (Set.Icc (0 : ℝ) 1) z ≤ 0)
    {u : ℝ} (hu : 0 ≤ u) :
    IsMinOn (fun z ↦ g z - u * z) (Set.Icc (0 : ℝ) 1) 1 := by
  rw [isMinOn_sub_mul_Icc_iff hconv hdiff (right_mem_Icc.mpr zero_le_one)]
  refine ⟨fun h ↦ absurd h one_ne_zero, fun _ hlt ↦ absurd hlt (lt_irrefl 1), fun _ ↦ ?_⟩
  exact (hnonpos 1 (right_mem_Icc.mpr zero_le_one)).trans hu

end UnivariateKKT

/-! ### Exact KKT reformulation and Theorem 1 (`thm:mech-equiv`) -/

section FirstBestEquivalence

/-- Exact KKT characterization of Nash equilibria of the induced eco-driving game under
coordinatewise convexity and differentiability. -/
theorem isEDGNashEquilibrium_iff_kkt {ι : Type*} [DecidableEq ι] {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι)
    {u aStar : ι → ℝ} :
    IsEDGNashEquilibrium x y θ u aStar ↔
      aStar ∈ actionSpace ι ∧
        ∀ i,
          (aStar i = 0 →
            u i ≤ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i aStar) ∧
          (0 < aStar i → aStar i < 1 →
            u i = partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i aStar) ∧
          (aStar i = 1 →
            partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i aStar ≤ u i) := by
  rw [isEDGNashEquilibrium_iff]
  refine and_congr_right fun ha ↦ forall_congr' fun i ↦ ?_
  have hai : aStar i ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp ha) i
  have hθi : θ i ∈ Set.Icc (0 : ℝ) 1 := (mem_typeSpace_iff.mp hθ) i
  have hconv := convexOn_nominalCost_slice hcd i ha hθi
  have hdiff := differentiableOn_nominalCost_slice hcd i ha (θ i)
  have hkkt := isMinOn_sub_mul_Icc_iff hconv hdiff hai (u i)
  have heq :
      (∀ ai ∈ Set.Icc (0 : ℝ) 1,
        incentivizedCost x y i aStar (θ i) (u i) ≤
          incentivizedCost x y i (Function.update aStar i ai) (θ i) (u i)) ↔
      IsMinOn (fun z ↦ nominalCost x y i (Function.update aStar i z) (θ i) - u i * z)
        (Set.Icc (0 : ℝ) 1) (aStar i) := by
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_Icc,
      incentivizedCost_apply, Function.update_self, Function.update_eq_self]
  rw [heq, hkkt]
  simp only [partialActionDeriv_def]
  constructor
  · rintro ⟨hk0, hki, hk1⟩
    refine ⟨fun h0 ↦ ?_, fun h0 h1 ↦ ?_, fun h1 ↦ ?_⟩
    · simpa [h0] using hk0 h0
    · exact hki h0 h1
    · simpa [h1] using hk1 h1
  · rintro ⟨hk0, hki, hk1⟩
    refine ⟨fun h0 ↦ ?_, fun h0 h1 ↦ ?_, fun h1 ↦ ?_⟩
    · simpa [h0] using hk0 h0
    · exact hki h0 h1
    · simpa [h1] using hk1 h1

/-- Exact minimal nonnegative incentive rate needed to implement profile `a` as a Nash equilibrium
for driver `i` at type `θ`: `0` when `a i = 0`, and
$\lvert \mathrm{D}_{a_i} c_i(a, \theta_i)\rvert_+$ when `a i ≠ 0`. -/
@[expose] noncomputable def firstBestMinRate {ι : Type*} [DecidableEq ι]
    (x y : ι → (ι → ℝ) → ℝ) (θ a : ι → ℝ) (i : ι) : ℝ :=
  if a i = 0 then 0
  else max 0 (partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a)

/-- Definitional equality for `firstBestMinRate`. -/
theorem firstBestMinRate_def {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (θ a : ι → ℝ) (i : ι) :
    firstBestMinRate x y θ a i =
      if a i = 0 then 0
      else max 0 (partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a) :=
  rfl

/-- `firstBestMinRate` is always nonnegative. -/
theorem firstBestMinRate_nonneg {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (θ a : ι → ℝ) (i : ι) :
    0 ≤ firstBestMinRate x y θ a i := by
  by_cases h0 : a i = 0 <;> simp [firstBestMinRate_def, h0]

/-- Exact single-level feasible set for the first-best problem: action profiles `a ∈ A` where
every coordinate with `a i < 1` satisfies $\mathrm{D}_{a_i} c_i(a, \theta_i) \ge 0$ and the minimal
budget `∑ i, firstBestMinRate x y θ a i ≤ b` holds. -/
@[expose] def firstBestExactEquivSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → (ι → ℝ) → ℝ) (θ : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  {a ∈ actionSpace ι |
    (∀ i, a i < 1 → 0 ≤ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a) ∧
      ∑ i, firstBestMinRate x y θ a i ≤ b}

/-- Definitional equality for `firstBestExactEquivSet`. -/
theorem firstBestExactEquivSet_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → (ι → ℝ) → ℝ) (θ : ι → ℝ) (b : ℝ) :
    firstBestExactEquivSet x y θ b =
      {a ∈ actionSpace ι |
        (∀ i, a i < 1 → 0 ≤ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a) ∧
          ∑ i, firstBestMinRate x y θ a i ≤ b} :=
  rfl

/-- Membership characterization for `firstBestExactEquivSet`. -/
@[simp, grind =]
theorem mem_firstBestExactEquivSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → (ι → ℝ) → ℝ} {θ : ι → ℝ} {b : ℝ} {a : ι → ℝ} :
    a ∈ firstBestExactEquivSet x y θ b ↔
      a ∈ actionSpace ι ∧
        (∀ i, a i < 1 → 0 ≤ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a) ∧
        ∑ i, firstBestMinRate x y θ a i ≤ b :=
  Iff.rfl

section SummedFirstBest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every feasible pair `(a, u)` in `firstBestFeasibleSet` has `firstBestMinRate ≤ u` pointwise. -/
theorem firstBestMinRate_le_of_mem_firstBestFeasibleSet {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) {b : ℝ}
    {a u : ι → ℝ} (hp : (a, u) ∈ firstBestFeasibleSet x y θ b) :
    ∀ i, firstBestMinRate x y θ a i ≤ u i := by
  rcases mem_firstBestFeasibleSet_iff.mp hp with ⟨hne, hu, _⟩
  rw [isEDGNashEquilibrium_iff_kkt hcd hθ] at hne
  intro i
  have hui : 0 ≤ u i := (mem_incentiveSpace_iff.mp hu) i
  have hai : a i ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp hne.1) i
  rcases hne.2 i with ⟨hk0, hki, hk1⟩
  by_cases h0 : a i = 0
  · simp [firstBestMinRate_def, h0, hui]
  · simp only [firstBestMinRate_def, h0, ↓reduceIte, max_le_iff, hui, true_and]
    have hgt0 : 0 < a i := lt_of_le_of_ne hai.1 (Ne.symm h0)
    rcases eq_or_lt_of_le hai.2 with h1 | hlt1
    · exact hk1 h1
    · exact (hki hgt0 hlt1).ge

/-- Projection equivalence between the bilevel feasible set and the exact single-level feasible
set `firstBestExactEquivSet`. -/
theorem exists_mem_firstBestFeasibleSet_iff {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) {b : ℝ}
    {a : ι → ℝ} :
    (∃ u, (a, u) ∈ firstBestFeasibleSet x y θ b) ↔ a ∈ firstBestExactEquivSet x y θ b := by
  constructor
  · rintro ⟨u, hp⟩
    have hle := firstBestMinRate_le_of_mem_firstBestFeasibleSet hcd hθ hp
    rcases mem_firstBestFeasibleSet_iff.mp hp with ⟨hne, hu, hbud⟩
    rw [isEDGNashEquilibrium_iff_kkt hcd hθ] at hne
    refine mem_firstBestExactEquivSet_iff.mpr ⟨hne.1, fun i hlt1 ↦ ?_, ?_⟩
    · have hui : 0 ≤ u i := (mem_incentiveSpace_iff.mp hu) i
      rcases eq_or_lt_of_le ((mem_actionSpace_iff.mp hne.1) i).1 with h0 | hgt0
      · exact hui.trans ((hne.2 i).1 h0.symm)
      · exact (hne.2 i).2.1 hgt0 hlt1 ▸ hui
    · exact (Finset.sum_le_sum fun i _ ↦ hle i).trans hbud
  · intro ha
    rcases mem_firstBestExactEquivSet_iff.mp ha with ⟨haA, hderiv, hbud⟩
    refine ⟨firstBestMinRate x y θ a, mem_firstBestFeasibleSet_iff.mpr ⟨?_, ?_, hbud⟩⟩
    · rw [isEDGNashEquilibrium_iff_kkt hcd hθ]
      refine ⟨haA, fun i ↦ ⟨?_, ?_, ?_⟩⟩
      · intro h0
        simp only [firstBestMinRate_def, h0, ↓reduceIte]
        exact hderiv i (h0 ▸ zero_lt_one)
      · intro h0 h1
        simp only [firstBestMinRate_def, h0.ne', ↓reduceIte]
        exact max_eq_right (hderiv i h1)
      · intro h1
        simp only [firstBestMinRate_def, h1, one_ne_zero, ↓reduceIte]
        exact le_max_right 0 _
    · intro i _
      exact firstBestMinRate_nonneg x y θ a i

/-- Exact single-level reformulation of the first-best bilevel program across all boundary and
interior regimes: `(aStar, uStar)` is optimal for some `uStar` if and only if `aStar` minimizes
`totalEmissions x` on `firstBestExactEquivSet x y θ b`. -/
theorem isFirstBestOptimal_iff_exactEquiv {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) {b : ℝ}
    {aStar : ι → ℝ} :
    (∃ uStar, IsFirstBestOptimal x y θ b aStar uStar) ↔
      aStar ∈ firstBestExactEquivSet x y θ b ∧
        IsMinOn (totalEmissions x) (firstBestExactEquivSet x y θ b) aStar := by
  constructor
  · rintro ⟨uStar, hp, hmin⟩
    have ha : aStar ∈ firstBestExactEquivSet x y θ b :=
      (exists_mem_firstBestFeasibleSet_iff hcd hθ).mp ⟨uStar, hp⟩
    refine ⟨ha, fun a ha' ↦ ?_⟩
    obtain ⟨u, hpu⟩ := (exists_mem_firstBestFeasibleSet_iff hcd hθ).mpr ha'
    exact hmin hpu
  · rintro ⟨ha, hmin⟩
    obtain ⟨uStar, hpu⟩ := (exists_mem_firstBestFeasibleSet_iff hcd hθ).mpr ha
    refine ⟨uStar, hpu, fun p hp ↦ ?_⟩
    have hp1 : p.1 ∈ firstBestExactEquivSet x y θ b :=
      (exists_mem_firstBestFeasibleSet_iff hcd hθ).mp ⟨p.2, hp⟩
    exact hmin hp1

/-- When `aStar` minimizes `totalEmissions x` on `firstBestExactEquivSet`, the pair
`(aStar, firstBestMinRate x y θ aStar)` is optimal for the first-best bilevel program. -/
theorem isFirstBestOptimal_firstBestMinRate {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) {b : ℝ}
    {aStar : ι → ℝ} (ha : aStar ∈ firstBestExactEquivSet x y θ b)
    (hmin : IsMinOn (totalEmissions x) (firstBestExactEquivSet x y θ b) aStar) :
    IsFirstBestOptimal x y θ b aStar (firstBestMinRate x y θ aStar) := by
  rcases mem_firstBestExactEquivSet_iff.mp ha with ⟨haA, hderiv, hbud⟩
  have hfeas : (aStar, firstBestMinRate x y θ aStar) ∈ firstBestFeasibleSet x y θ b := by
    refine mem_firstBestFeasibleSet_iff.mpr ⟨?_, fun i _ ↦ firstBestMinRate_nonneg _ _ _ _ _, hbud⟩
    rw [isEDGNashEquilibrium_iff_kkt hcd hθ]
    refine ⟨haA, fun i ↦ ⟨?_, ?_, ?_⟩⟩
    · intro h0
      simp only [firstBestMinRate_def, h0, ↓reduceIte]
      exact hderiv i (h0 ▸ zero_lt_one)
    · intro h0 h1
      simp only [firstBestMinRate_def, h0.ne', ↓reduceIte]
      exact max_eq_right (hderiv i h1)
    · intro h1
      simp only [firstBestMinRate_def, h1, one_ne_zero, ↓reduceIte]
      exact le_max_right 0 _
  refine ⟨hfeas, fun p hp ↦ ?_⟩
  exact hmin ((exists_mem_firstBestFeasibleSet_iff hcd hθ).mp ⟨p.2, hp⟩)

end SummedFirstBest

/-- Incentive rate formula $u_i(\theta) = \lvert \mathrm{D}_{a_i} c_i(a, \theta_i)\rvert_+$. -/
@[expose] noncomputable def firstBestEquivRate {ι : Type*} [DecidableEq ι]
    (x y : ι → (ι → ℝ) → ℝ) (θ a : ι → ℝ) (i : ι) : ℝ :=
  max 0 (partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a)

/-- Definitional equality for `firstBestEquivRate`. -/
theorem firstBestEquivRate_def {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (θ a : ι → ℝ) (i : ι) :
    firstBestEquivRate x y θ a i =
      max 0 (partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a) :=
  rfl

/-- `firstBestEquivRate` is always nonnegative. -/
theorem firstBestEquivRate_nonneg {ι : Type*} [DecidableEq ι] (x y : ι → (ι → ℝ) → ℝ)
    (θ a : ι → ℝ) (i : ι) :
    0 ≤ firstBestEquivRate x y θ a i :=
  le_max_left 0 _

/-- Constrained optimization feasible set of profiles `a ∈ A` satisfying
$\sum_{i=1}^n \lvert \mathrm{D}_{a_i} c_i(a, \theta_i)\rvert_+ \le b$. -/
@[expose] def firstBestEquivFeasibleSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → (ι → ℝ) → ℝ) (θ : ι → ℝ) (b : ℝ) : Set (ι → ℝ) :=
  {a ∈ actionSpace ι | ∑ i, firstBestEquivRate x y θ a i ≤ b}

/-- Definitional equality for `firstBestEquivFeasibleSet`. -/
theorem firstBestEquivFeasibleSet_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → (ι → ℝ) → ℝ) (θ : ι → ℝ) (b : ℝ) :
    firstBestEquivFeasibleSet x y θ b =
      {a ∈ actionSpace ι | ∑ i, firstBestEquivRate x y θ a i ≤ b} :=
  rfl

/-- Membership characterization for `firstBestEquivFeasibleSet`. -/
@[simp, grind =]
theorem mem_firstBestEquivFeasibleSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → (ι → ℝ) → ℝ} {θ : ι → ℝ} {b : ℝ} {a : ι → ℝ} :
    a ∈ firstBestEquivFeasibleSet x y θ b ↔
      a ∈ actionSpace ι ∧ ∑ i, firstBestEquivRate x y θ a i ≤ b :=
  Iff.rfl

/-- When `a i ≠ 0` for all `i`, `firstBestMinRate` and `firstBestEquivRate` agree. -/
theorem firstBestMinRate_eq_firstBestEquivRate_of_ne_zero {ι : Type*} [DecidableEq ι]
    {x y : ι → (ι → ℝ) → ℝ} {θ a : ι → ℝ} (hpos : ∀ i, a i ≠ 0) (i : ι) :
    firstBestMinRate x y θ a i = firstBestEquivRate x y θ a i := by
  simp [firstBestMinRate_def, firstBestEquivRate_def, hpos i]

/-- Direct obedience verification: setting `u θ i = firstBestEquivRate x y θ (f θ) i`
ensures obedience at `θ` whenever `f θ ∈ actionSpace ι` and `θ ∈ typeSpace ι`. -/
theorem isObedient_of_firstBestEquivRate {ι : Type*} [DecidableEq ι] {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {f u : (ι → ℝ) → (ι → ℝ)} {θ : ι → ℝ}
    (hf : f θ ∈ actionSpace ι) (hθ : θ ∈ typeSpace ι)
    (hu : ∀ i, u θ i = firstBestEquivRate x y θ (f θ) i) :
    IsObedient x y f u θ := by
  rw [isObedient_iff_rate_bound]
  intro i ai hai hlt
  have hfi : f θ i ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp hf) i
  have hθi : θ i ∈ Set.Icc (0 : ℝ) 1 := (mem_typeSpace_iff.mp hθ) i
  have hconv := convexOn_nominalCost_slice hcd i hf hθi
  have hdiff := differentiableOn_nominalCost_slice hcd i hf (θ i)
  have hsl : slope (fun z ↦ nominalCost x y i (Function.update (f θ) i z) (θ i)) ai (f θ i) ≤
      partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i (f θ) := by
    simpa only [partialActionDeriv_def] using
      hconv.slope_le_derivWithin hai hfi hlt (hdiff (f θ i) hfi)
  have hpos : 0 < f θ i - ai := sub_pos.mpr hlt
  have hrate :
      θ i * emissionRate x i ai (f θ) + (1 - θ i) * travelTimeRate y i ai (f θ) =
        slope (fun z ↦ nominalCost x y i (Function.update (f θ) i z) (θ i)) ai (f θ i) := by
    rw [slope_def_field, emissionRate_apply, travelTimeRate_apply, Function.update_eq_self,
      nominalCost_apply, nominalCost_apply]
    field_simp [hpos.ne']
    ring
  rw [hrate, hu i, firstBestEquivRate_def]
  exact hsl.trans (le_max_right 0 _)

section RegularTheorem1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forward inclusion for the first-best single-level equivalence when every coordinate of `a` is
strictly positive (`0 < a i`): every bilevel-feasible `(a, u)` satisfies the budget constraint
$\sum_i \lvert \mathrm{D}_{a_i} c_i(a, \theta_i)\rvert_+ \le b$. -/
theorem mem_firstBestEquivFeasibleSet_of_mem_firstBestFeasibleSet {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) {b : ℝ}
    {a u : ι → ℝ} (hp : (a, u) ∈ firstBestFeasibleSet x y θ b) (hpos : ∀ i, 0 < a i) :
    a ∈ firstBestEquivFeasibleSet x y θ b := by
  have hle := firstBestMinRate_le_of_mem_firstBestFeasibleSet hcd hθ hp
  have ha := ((exists_mem_firstBestFeasibleSet_iff hcd hθ).mp ⟨u, hp⟩)
  refine mem_firstBestEquivFeasibleSet_iff.mpr ⟨ha.1, ?_⟩
  have hbud := (mem_firstBestFeasibleSet_iff.mp hp).2.2
  calc
    ∑ i, firstBestEquivRate x y θ a i
        = ∑ i, firstBestMinRate x y θ a i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (firstBestMinRate_eq_firstBestEquivRate_of_ne_zero (fun j ↦ (hpos j).ne') i).symm
    _ ≤ ∑ i, u i := Finset.sum_le_sum fun i _ ↦ hle i
    _ ≤ b := hbud

/-- Backward inclusion for the first-best single-level equivalence when `a i < 1` implies
$\mathrm{D}_{a_i} c_i(a, \theta_i) \ge 0$: `u = firstBestEquivRate x y θ a` implements `a` as a
Nash equilibrium within budget `b`. -/
theorem mem_firstBestFeasibleSet_firstBestEquivRate {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) {b : ℝ}
    {a : ι → ℝ} (ha : a ∈ firstBestEquivFeasibleSet x y θ b)
    (hnonneg : ∀ i, a i < 1 →
      0 ≤ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a) :
    (a, firstBestEquivRate x y θ a) ∈ firstBestFeasibleSet x y θ b := by
  refine mem_firstBestFeasibleSet_iff.mpr ⟨?_, fun i _ ↦ firstBestEquivRate_nonneg _ _ _ _ _, ha.2⟩
  rw [isEDGNashEquilibrium_iff_kkt hcd hθ]
  refine ⟨ha.1, fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · intro h0
    simp only [firstBestEquivRate_def]
    exact le_of_eq (max_eq_right (hnonneg i (h0 ▸ zero_lt_one)))
  · intro _ hlt1
    simp only [firstBestEquivRate_def]
    exact max_eq_right (hnonneg i hlt1)
  · intro _
    simp only [firstBestEquivRate_def]
    exact le_max_right 0 _

/-- Regular single-level equivalence for the first-best mechanism: when optimal bilevel solutions
exist and have strictly positive coordinates (`0 < a i`), and optimal single-level solutions exist
and satisfy nonnegative marginal nominal cost on `a i < 1`, the bilevel problem and the
constrained reformulation with incentive rates
$u_i = \lvert \mathrm{D}_{a_i} c_i(a, \theta_i)\rvert_+$ share the exact same optimal action
profiles. -/
theorem isFirstBestOptimal_iff_equiv_of_regular {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) {b : ℝ}
    (hex_opt : ∃ aOpt uOpt, IsFirstBestOptimal x y θ b aOpt uOpt)
    (hpos_opt : ∀ a u, IsFirstBestOptimal x y θ b a u → ∀ i, 0 < a i)
    (hex_min : ∃ aMin ∈ firstBestEquivFeasibleSet x y θ b,
      IsMinOn (totalEmissions x) (firstBestEquivFeasibleSet x y θ b) aMin)
    (hnonneg_min : ∀ a ∈ firstBestEquivFeasibleSet x y θ b,
      IsMinOn (totalEmissions x) (firstBestEquivFeasibleSet x y θ b) a →
      ∀ i, a i < 1 → 0 ≤ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a)
    {aStar : ι → ℝ} :
    (∃ uStar, IsFirstBestOptimal x y θ b aStar uStar) ↔
      aStar ∈ firstBestEquivFeasibleSet x y θ b ∧
        IsMinOn (totalEmissions x) (firstBestEquivFeasibleSet x y θ b) aStar := by
  rcases hex_min with ⟨aMin, haMin, hmin_aMin⟩
  have hpMin : (aMin, firstBestEquivRate x y θ aMin) ∈ firstBestFeasibleSet x y θ b :=
    mem_firstBestFeasibleSet_firstBestEquivRate hcd hθ haMin (hnonneg_min aMin haMin hmin_aMin)
  rcases hex_opt with ⟨aOpt, uOpt, hopt_Opt⟩
  have haOpt_equiv : aOpt ∈ firstBestEquivFeasibleSet x y θ b :=
    mem_firstBestEquivFeasibleSet_of_mem_firstBestFeasibleSet hcd hθ hopt_Opt.1
      (hpos_opt aOpt uOpt hopt_Opt)
  constructor
  · rintro ⟨uStar, hopt⟩
    have haStar : aStar ∈ firstBestEquivFeasibleSet x y θ b :=
      mem_firstBestEquivFeasibleSet_of_mem_firstBestFeasibleSet hcd hθ hopt.1
        (hpos_opt aStar uStar hopt)
    refine ⟨haStar, fun a ha ↦ ?_⟩
    exact (hopt.2 hpMin).trans (hmin_aMin ha)
  · rintro ⟨haStar, hminStar⟩
    have hpStar : (aStar, firstBestEquivRate x y θ aStar) ∈ firstBestFeasibleSet x y θ b :=
      mem_firstBestFeasibleSet_firstBestEquivRate hcd hθ haStar
        (hnonneg_min aStar haStar hminStar)
    refine ⟨firstBestEquivRate x y θ aStar, hpStar, fun p hp ↦ ?_⟩
    exact (hminStar haOpt_equiv).trans (hopt_Opt.2 hp)

/-- When `aStar` minimizes `totalEmissions x` on `firstBestEquivFeasibleSet` and satisfies
nonnegative marginal nominal cost on `aStar i < 1` alongside positive optimal bilevel solutions,
setting `uStar = firstBestEquivRate x y θ aStar` yields an optimal first-best EDIM solution. -/
theorem isFirstBestOptimal_firstBestEquivRate_of_regular {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y) {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι) {b : ℝ}
    (hex_opt : ∃ aOpt uOpt, IsFirstBestOptimal x y θ b aOpt uOpt)
    (hpos_opt : ∀ a u, IsFirstBestOptimal x y θ b a u → ∀ i, 0 < a i)
    {aStar : ι → ℝ} (ha : aStar ∈ firstBestEquivFeasibleSet x y θ b)
    (hnonneg_a : ∀ i, aStar i < 1 →
      0 ≤ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i aStar)
    (hmin : IsMinOn (totalEmissions x) (firstBestEquivFeasibleSet x y θ b) aStar) :
    IsFirstBestOptimal x y θ b aStar (firstBestEquivRate x y θ aStar) := by
  rcases hex_opt with ⟨aOpt, uOpt, hopt_Opt⟩
  have haOpt_equiv : aOpt ∈ firstBestEquivFeasibleSet x y θ b :=
    mem_firstBestEquivFeasibleSet_of_mem_firstBestFeasibleSet hcd hθ hopt_Opt.1
      (hpos_opt aOpt uOpt hopt_Opt)
  refine ⟨mem_firstBestFeasibleSet_firstBestEquivRate hcd hθ ha hnonneg_a, fun p hp ↦ ?_⟩
  exact (hmin haOpt_equiv).trans (hopt_Opt.2 hp)

/-- Existence of an optimal first-best EDIM solution when the budget `b` is nonnegative, `x i`
and `y i` are jointly continuous on `actionSpace ι`, and the coordinate derivatives of `nominalCost`
are continuous on `actionSpace ι` (in particular, `firstBestFeasibleSet` is nonempty by Nash
equilibrium existence at `u = 0`). -/
theorem exists_isFirstBestOptimal {x y : ι → (ι → ℝ) → ℝ}
    (hcd : HasConvexDiffMarginals x y)
    (hx_cont : ∀ i, ContinuousOn (x i) (actionSpace ι))
    (hy_cont : ∀ i, ContinuousOn (y i) (actionSpace ι))
    {θ : ι → ℝ} (hθ : θ ∈ typeSpace ι)
    (hderiv_cont : ∀ i, ContinuousOn
      (fun a ↦ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a) (actionSpace ι))
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ aStar uStar, IsFirstBestOptimal x y θ b aStar uStar := by
  obtain ⟨a0, ha0⟩ := exists_isEDGNashEquilibrium hcd hx_cont hy_cont hθ 0
  have hp0 : (a0, (0 : ι → ℝ)) ∈ firstBestFeasibleSet x y θ b :=
    mem_firstBestFeasibleSet_iff.mpr ⟨ha0, fun _ _ ↦ le_rfl, by simpa using hb⟩
  have hS_ne : (firstBestExactEquivSet x y θ b).Nonempty :=
    ⟨a0, (exists_mem_firstBestFeasibleSet_iff hcd hθ).mp ⟨0, hp0⟩⟩
  have hA_comp : IsCompact (actionSpace ι) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hA_closed : IsClosed (actionSpace ι) := hA_comp.isClosed
  have hS_eq : firstBestExactEquivSet x y θ b =
      (actionSpace ι ∩ ⋂ i : ι, ({a ∈ actionSpace ι | 1 ≤ a i} ∪
        {a ∈ actionSpace ι |
          0 ≤ partialActionDeriv (fun a' ↦ nominalCost x y i a' (θ i)) i a})) ∩
      (actionSpace ι ∩ ⋂ s : Finset ι,
        ((⋃ i ∈ s, {a ∈ actionSpace ι | a i = 0}) ∪
          {a ∈ actionSpace ι | ∑ i ∈ s, firstBestEquivRate x y θ a i ≤ b})) := by
    ext a
    simp only [mem_firstBestExactEquivSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨haA, hderiv, hbud⟩
      refine ⟨⟨haA, fun i ↦ ?_⟩, haA, fun s ↦ ?_⟩
      · rcases le_or_gt 1 (a i) with h1 | hlt1
        · exact Or.inl ⟨haA, h1⟩
        · exact Or.inr ⟨haA, hderiv i hlt1⟩
      · by_cases hs : ∀ i ∈ s, a i ≠ 0
        · refine Or.inr ⟨haA, le_trans ?_ hbud⟩
          calc
            ∑ i ∈ s, firstBestEquivRate x y θ a i
                = ∑ i ∈ s, firstBestMinRate x y θ a i := by
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  simp [firstBestMinRate_def, firstBestEquivRate_def, hs i hi]
            _ ≤ ∑ i : ι, firstBestMinRate x y θ a i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
                  fun i _ _ ↦ firstBestMinRate_nonneg x y θ a i
        · push Not at hs
          rcases hs with ⟨i, his, hi0⟩
          exact Or.inl ⟨i, his, haA, hi0⟩
    · rintro ⟨⟨haA, hderiv⟩, _, hbud⟩
      refine ⟨haA, fun i hlt1 ↦ ?_, ?_⟩
      · rcases hderiv i with ⟨_, h1⟩ | ⟨_, h0⟩
        · exact absurd h1 (not_le_of_gt hlt1)
        · exact h0
      · let s0 : Finset ι := Finset.univ.filter fun i ↦ a i ≠ 0
        have hsum_eq : ∑ i : ι, firstBestMinRate x y θ a i =
            ∑ i ∈ s0, firstBestEquivRate x y θ a i := by
          calc
            ∑ i : ι, firstBestMinRate x y θ a i
                = ∑ i ∈ s0, firstBestMinRate x y θ a i := by
                  symm
                  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
                  simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
                  simp [firstBestMinRate_def, hi]
            _ = ∑ i ∈ s0, firstBestEquivRate x y θ a i := by
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  simp [firstBestMinRate_def, firstBestEquivRate_def, hi]
        rw [hsum_eq]
        rcases hbud s0 with ⟨i, his0, _, hi0⟩ | ⟨_, hle⟩
        · simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and] at his0
          exact absurd hi0 his0
        · exact hle
  have hS_closed : IsClosed (firstBestExactEquivSet x y θ b) := by
    rw [hS_eq]
    refine IsClosed.inter ?_ ?_
    · refine hA_closed.inter (isClosed_iInter fun i ↦ IsClosed.union ?_ ?_)
      · exact ((continuous_apply i).continuousOn.preimage_isClosed_of_isClosed hA_closed
          isClosed_Ici)
      · exact ((hderiv_cont i).preimage_isClosed_of_isClosed hA_closed isClosed_Ici)
    · refine hA_closed.inter (isClosed_iInter fun s ↦ IsClosed.union ?_ ?_)
      · refine isClosed_biUnion_finset fun i _ ↦ ?_
        exact ((continuous_apply i).continuousOn.preimage_isClosed_of_isClosed hA_closed
          isClosed_singleton)
      · have hsum_cont : ContinuousOn (fun a ↦ ∑ i ∈ s, firstBestEquivRate x y θ a i)
            (actionSpace ι) :=
          continuousOn_finsetSum _ fun i _ ↦
            continuousOn_const.sup (hderiv_cont i)
        exact hsum_cont.preimage_isClosed_of_isClosed hA_closed isClosed_Iic
  have hS_comp : IsCompact (firstBestExactEquivSet x y θ b) :=
    hA_comp.of_isClosed_subset hS_closed fun _ ha ↦ ha.1
  have htot_cont : ContinuousOn (totalEmissions x) (firstBestExactEquivSet x y θ b) := by
    refine (continuousOn_finsetSum _ fun i _ ↦ hx_cont i).mono fun _ ha ↦ ha.1
  obtain ⟨aStar, haStar, hmin⟩ := hS_comp.exists_isMinOn hS_ne htot_cont
  exact ⟨aStar, firstBestMinRate x y θ aStar,
    isFirstBestOptimal_firstBestMinRate hcd hθ haStar hmin⟩

end RegularTheorem1

end FirstBestEquivalence

end Papers.arxiv_2410_07952
