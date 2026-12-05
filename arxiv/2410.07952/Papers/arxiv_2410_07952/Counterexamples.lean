module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Umar B. Niazi, Jung-Hoon Cho, Munther A.
   Dahleh, Roy Dong, Cathy Wu, "Eco-driving Incentive Mechanisms for Mitigating Emissions in
   Urban Transportation", arXiv:2410.07952 (v2), https://arxiv.org/abs/2410.07952. Original
   paper copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07952.SecondBest
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Source Statement Discrepancy Counterexamples (`arXiv:2410.07952v2`)

This module constructs compiling Lean 4 counterexamples on genuine eco-driving game instances
satisfying every standing model assumption of Niazi, Cho, Dahleh, Dong, and Wu (2024, revised
2025), *Eco-driving Incentive Mechanisms for Mitigating Emissions in Urban Transportation*
(`arXiv:2410.07952v2`), documenting each source statement discrepancy recorded in
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2410_07952.erratum_lemma1_no_nashEquilibrium`: 2-driver game with positivity,
  coordinatewise convexity/differentiability, and non-increasing emissions without joint continuity
  that admits zero Nash equilibria.
- `Papers.arxiv_2410_07952.erratum_thm1_boundary_zero_mismatch`: 2-driver first-best optimum at
  `a = (0, 0)` where `firstBestEquivFeasibleSet` is empty.
- `Papers.arxiv_2410_07952.erratum_thm1_interior_neg_deriv_not_ne`: 2-driver global minimizer of
  `firstBestEquivFeasibleSet` at `aStar = (1/2, 1)` with `D_{a_0} c_0 < 0` that cannot be
  implemented as a Nash equilibrium by any `u ∈ incentiveSpace`.
- `Papers.arxiv_2410_07952.erratum_prop2_nondiff_truthful`: truthful step mechanism whose
  `reportingCost` fails to be differentiable at `θ_0 = 1/4`.
- `Papers.arxiv_2410_07952.erratum_prop2_smooth_boundary_jump`: truthful mechanism with smooth
  (`C^\infty`) constant `reportingCost = 1` whose boundary derivative `0` disagrees with
  `reportingMargin = 1` at `θ_0 = 0`.
- `Papers.arxiv_2410_07952.erratum_thm2_step_b_neg_tau`: instance with negative travel-time secant
  rate `τ_0 = -1 < -1/2 = (1 - θ_0) τ_0` where obedience under `secondBestRate` holds.
- `Papers.arxiv_2410_07952.erratum_sec5_nash_compliance_fails`: 2-driver game without strategic
  complementarity where unilateral obedience holds yet a joint Nash equilibrium `aStar = (0, 1)`
  under `secondBestRate y aRec` violates `aRec 0 ≤ aStar 0`.
-/

namespace Papers.arxiv_2410_07952

public section

open scoped Topology
open Filter

section ErrataCounterexamples

/-- Two-driver constant emissions for the Nash-existence counterexample. -/
@[expose] def err1X (_ : Fin 2) (_ : Fin 2 → ℝ) : ℝ := 1

/-- Two-driver discontinuous travel times for the Nash-existence counterexample. -/
@[expose] noncomputable def err1Y (i : Fin 2) (a : Fin 2 → ℝ) : ℝ :=
  if i = 0 then (if a 1 ≤ 1 / 2 then 3 - a 0 else 1 + a 0)
  else (if a 0 ≤ 1 / 2 then 1 + a 1 else 3 - a 1)

private lemma err1Y_apply_0 (a : Fin 2 → ℝ) :
    err1Y 0 a = if a 1 ≤ 1 / 2 then 3 - a 0 else 1 + a 0 := by
  simp [err1Y]

private lemma err1Y_apply_1 (a : Fin 2 → ℝ) :
    err1Y 1 a = if a 0 ≤ 1 / 2 then 1 + a 1 else 3 - a 1 := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [err1Y, h]

/-- Counterexample without joint continuity: a 2-driver game satisfying positivity,
coordinatewise convexity/differentiability in each driver's own action, and non-increasing
emissions, yet discontinuous in travel time at the other driver's threshold `1/2`, admits zero Nash
equilibria at `θ = (1/2, 1/2)` and `u = 0`. -/
theorem erratum_lemma1_no_nashEquilibrium :
    let θ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let u : Fin 2 → ℝ := 0
    HasPositiveProfiles err1X err1Y ∧
      HasConvexDiffMarginals err1X err1Y ∧
      IsEmissionNonincreasing err1X ∧
      θ ∈ typeSpace (Fin 2) ∧
      ¬∃ aStar, IsEDGNashEquilibrium err1X err1Y θ u aStar := by
  intro θ u
  have hconvSub : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z : ℝ ↦ 3 - z) :=
    (convexOn_const 3 (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1))
  have hdiffSub : DifferentiableOn ℝ (fun z : ℝ ↦ 3 - z) (Set.Icc (0 : ℝ) 1) :=
    ((differentiable_const 3).sub differentiable_id).differentiableOn
  have hconvAdd : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z : ℝ ↦ 1 + z) :=
    (convexOn_const 1 (convex_Icc 0 1)).add (convexOn_id (convex_Icc 0 1))
  have hdiffAdd : DifferentiableOn ℝ (fun z : ℝ ↦ 1 + z) (Set.Icc (0 : ℝ) 1) :=
    ((differentiable_const 1).add differentiable_id).differentiableOn
  have hpos : HasPositiveProfiles err1X err1Y := by
    intro i a ha
    have hmem := mem_actionSpace_iff.mp ha
    fin_cases i
    · dsimp [err1X, err1Y]
      split_ifs with h1 <;> constructor <;> linarith [(hmem 0).1, (hmem 0).2]
    · dsimp [err1X, err1Y]
      split_ifs with h0 <;> constructor <;> linarith [(hmem 1).1, (hmem 1).2]
  have hne01 : (1 : Fin 2) ≠ 0 := by decide
  have hne10 : (0 : Fin 2) ≠ 1 := by decide
  have hcd : HasConvexDiffMarginals err1X err1Y := by
    intro i a _
    fin_cases i
    · change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err1X 0 (Function.update a 0 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err1X 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1) ∧
          ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err1Y 0 (Function.update a 0 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err1Y 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1)
      have hupd : ∀ z, Function.update a 0 z 1 = a 1 := fun z ↦ Function.update_of_ne hne01 z a
      by_cases h1 : a 1 ≤ 1 / 2
      · have hfn : (fun z ↦ err1Y 0 (Function.update a 0 z)) = fun z ↦ 3 - z := by
          ext z
          simp only [err1Y_apply_0, hupd z, Function.update_self, h1, ↓reduceIte]
        rw [hfn]
        exact ⟨(convexOn_const 1 (convex_Icc 0 1)).congr (fun _ _ ↦ rfl),
          (differentiable_const 1).differentiableOn, hconvSub, hdiffSub⟩
      · have hfn : (fun z ↦ err1Y 0 (Function.update a 0 z)) = fun z ↦ 1 + z := by
          ext z
          simp only [err1Y_apply_0, hupd z, Function.update_self, h1, ↓reduceIte]
        rw [hfn]
        exact ⟨(convexOn_const 1 (convex_Icc 0 1)).congr (fun _ _ ↦ rfl),
          (differentiable_const 1).differentiableOn, hconvAdd, hdiffAdd⟩
    · change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err1X 1 (Function.update a 1 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err1X 1 (Function.update a 1 z)) (Set.Icc (0 : ℝ) 1) ∧
          ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err1Y 1 (Function.update a 1 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err1Y 1 (Function.update a 1 z)) (Set.Icc (0 : ℝ) 1)
      have hupd : ∀ z, Function.update a 1 z 0 = a 0 := fun z ↦ Function.update_of_ne hne10 z a
      by_cases h0 : a 0 ≤ 1 / 2
      · have hfn : (fun z ↦ err1Y 1 (Function.update a 1 z)) = fun z ↦ 1 + z := by
          ext z
          simp only [err1Y_apply_1, hupd z, Function.update_self, h0, ↓reduceIte]
        rw [hfn]
        exact ⟨(convexOn_const 1 (convex_Icc 0 1)).congr (fun _ _ ↦ rfl),
          (differentiable_const 1).differentiableOn, hconvAdd, hdiffAdd⟩
      · have hfn : (fun z ↦ err1Y 1 (Function.update a 1 z)) = fun z ↦ 3 - z := by
          ext z
          simp only [err1Y_apply_1, hupd z, Function.update_self, h0, ↓reduceIte]
        rw [hfn]
        exact ⟨(convexOn_const 1 (convex_Icc 0 1)).congr (fun _ _ ↦ rfl),
          (differentiable_const 1).differentiableOn, hconvSub, hdiffSub⟩
  have hdec : IsEmissionNonincreasing err1X := fun _ _ _ _ _ _ _ _ ↦ le_rfl
  have hθ : θ ∈ typeSpace (Fin 2) := mem_typeSpace_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨hpos, hcd, hdec, hθ, ?_⟩
  rintro ⟨aStar, haStar⟩
  have hle0_0 := haStar.le (i := 0) (ai := 0) ⟨le_rfl, zero_le_one⟩
  have hle0_1 := haStar.le (i := 0) (ai := 1) ⟨zero_le_one, le_rfl⟩
  have hle1_0 := haStar.le (i := 1) (ai := 0) ⟨le_rfl, zero_le_one⟩
  have hle1_1 := haStar.le (i := 1) (ai := 1) ⟨zero_le_one, le_rfl⟩
  simp only [incentivizedCost_apply, nominalCost_apply, Pi.zero_apply, zero_mul, sub_zero,
    err1X, θ, u] at hle0_0 hle0_1 hle1_0 hle1_1
  by_cases ha1_half : aStar 1 ≤ 1 / 2
  · have h0ge1 : 1 ≤ aStar 0 := by
      simp only [err1Y_apply_0, Function.update_of_ne hne01, Function.update_self] at hle0_1
      split_ifs at hle0_1
      linarith
    have hgt : ¬aStar 0 ≤ 1 / 2 := by linarith
    have h1ge1 : 1 ≤ aStar 1 := by
      simp only [err1Y_apply_1, Function.update_of_ne hne10, Function.update_self] at hle1_1
      split_ifs at hle1_1
      linarith
    linarith
  · have h0le0 : aStar 0 ≤ 0 := by
      simp only [err1Y_apply_0, Function.update_of_ne hne01, Function.update_self] at hle0_0
      split_ifs at hle0_0
      linarith
    have hle_half : aStar 0 ≤ 1 / 2 := by linarith
    have h1le0 : aStar 1 ≤ 0 := by
      simp only [err1Y_apply_1, Function.update_of_ne hne10, Function.update_self] at hle1_0
      split_ifs at hle1_0
      linarith
    exact ha1_half (by linarith)

/-- Boundary-zero counterexample emissions `x_i(a) = 2 - a_0 - a_1 / 2`. -/
@[expose] noncomputable def err2AX (_ : Fin 2) (a : Fin 2 → ℝ) : ℝ :=
  2 - a 0 - a 1 / 2

/-- Boundary-zero counterexample travel times `y_i(a) = 1 + 3 a_0 + 3 a_1`. -/
@[expose] def err2AY (_ : Fin 2) (a : Fin 2 → ℝ) : ℝ :=
  1 + 3 * a 0 + 3 * a 1

/-- Counterexample showing the bilevel first-best feasible set does not embed into the naive
rate-formula feasible set without `0 < a_i`: with `x_i(a) = 2 - a_0 - a_1/2`,
`y_i(a) = 1 + 3 a_0 + 3 a_1`, `θ = (0, 0)`, and `b = 0`, all standing model assumptions hold and
`a = (0, 0)` with `u = (0, 0)` is optimal for the bilevel program, yet
`firstBestEquivFeasibleSet x y θ 0` is empty. -/
theorem erratum_thm1_boundary_zero_mismatch :
    let θ : Fin 2 → ℝ := 0
    let b : ℝ := 0
    HasPositiveProfiles err2AX err2AY ∧
      HasConvexDiffMarginals err2AX err2AY ∧
      IsEmissionNonincreasing err2AX ∧
      θ ∈ typeSpace (Fin 2) ∧
      IsFirstBestOptimal err2AX err2AY θ b 0 0 ∧
      firstBestEquivFeasibleSet err2AX err2AY θ b = ∅ := by
  intro θ b
  have hpos : HasPositiveProfiles err2AX err2AY := by
    intro _ a ha
    have hmem := mem_actionSpace_iff.mp ha
    constructor
    · dsimp [err2AX]; linarith [(hmem 0).2, (hmem 1).2]
    · dsimp [err2AY]; linarith [(hmem 0).1, (hmem 1).1]
  have hne01 : (1 : Fin 2) ≠ 0 := by decide
  have hne10 : (0 : Fin 2) ≠ 1 := by decide
  have hcd : HasConvexDiffMarginals err2AX err2AY := by
    intro i a _
    fin_cases i
    · have hx : (fun z ↦ err2AX 0 (Function.update a 0 z)) = fun z ↦ (2 - a 1 / 2) - z := by
        ext z; simp [err2AX]; ring
      have hy : (fun z ↦ err2AY 0 (Function.update a 0 z)) = fun z ↦ (1 + 3 * a 1) + 3 * z := by
        ext z; simp [err2AY]; ring
      change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err2AX 0 (Function.update a 0 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err2AX 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1) ∧
          ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err2AY 0 (Function.update a 0 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err2AY 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1)
      rw [hx, hy]
      refine ⟨(convexOn_const _ (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1)),
        ((differentiable_const _).sub differentiable_id).differentiableOn,
        (convexOn_const _ (convex_Icc 0 1)).add ((convexOn_id (convex_Icc 0 1)).smul
          (by norm_num : (0 : ℝ) ≤ 3)),
        ((differentiable_const _).add (differentiable_id.const_mul 3)).differentiableOn⟩
    · have hx : (fun z ↦ err2AX 1 (Function.update a 1 z)) =
          fun z ↦ (2 - a 0) - (1 / 2) * z := by
        ext z; simp [err2AX]; ring
      have hy : (fun z ↦ err2AY 1 (Function.update a 1 z)) = fun z ↦ (1 + 3 * a 0) + 3 * z := by
        ext z; simp [err2AY]
      change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err2AX 1 (Function.update a 1 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err2AX 1 (Function.update a 1 z)) (Set.Icc (0 : ℝ) 1) ∧
          ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err2AY 1 (Function.update a 1 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err2AY 1 (Function.update a 1 z)) (Set.Icc (0 : ℝ) 1)
      rw [hx, hy]
      refine ⟨(convexOn_const _ (convex_Icc 0 1)).sub
          ((concaveOn_id (convex_Icc 0 1)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)),
        ((differentiable_const _).sub (differentiable_id.const_mul (1 / 2))).differentiableOn,
        (convexOn_const _ (convex_Icc 0 1)).add ((convexOn_id (convex_Icc 0 1)).smul
          (by norm_num : (0 : ℝ) ≤ 3)),
        ((differentiable_const _).add (differentiable_id.const_mul 3)).differentiableOn⟩
  have hdec : IsEmissionNonincreasing err2AX := by
    intro i a _ z₁ _ z₂ _ hle
    fin_cases i
    · change err2AX 0 (Function.update a 0 z₂) ≤ err2AX 0 (Function.update a 0 z₁)
      simp only [err2AX, Function.update_self, Function.update_of_ne hne01]
      linarith
    · change err2AX 1 (Function.update a 1 z₂) ≤ err2AX 1 (Function.update a 1 z₁)
      simp only [err2AX, Function.update_self, Function.update_of_ne hne10]
      linarith
  have hθ : θ ∈ typeSpace (Fin 2) := mem_typeSpace_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hderiv : ∀ a ∈ actionSpace (Fin 2), ∀ i : Fin 2,
      partialActionDeriv (fun a' ↦ nominalCost err2AX err2AY i a' (θ i)) i a = 3 := by
    intro a ha i
    have hai : a i ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp ha) i
    fin_cases i
    · have hs : (fun z ↦ nominalCost err2AX err2AY 0 (Function.update a 0 z) (θ 0)) =
          fun z ↦ 3 * z + (1 + 3 * a 1) := by
        ext z; simp [θ, nominalCost_apply, err2AY]; ring
      have hd : HasDerivWithinAt
          (fun z ↦ nominalCost err2AX err2AY 0 (Function.update a 0 z) (θ 0)) 3
          (Set.Icc (0 : ℝ) 1) (a 0) := by
        rw [hs]
        exact ((((hasDerivAt_id (a 0)).const_mul 3).add_const (1 + 3 * a 1)).hasDerivWithinAt
          (s := Set.Icc (0 : ℝ) 1)).congr_deriv (by ring)
      exact hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) (a 0) hai)
    · have hs : (fun z ↦ nominalCost err2AX err2AY 1 (Function.update a 1 z) (θ 1)) =
          fun z ↦ 3 * z + (1 + 3 * a 0) := by
        ext z; simp [θ, nominalCost_apply, err2AY]; ring
      have hd : HasDerivWithinAt
          (fun z ↦ nominalCost err2AX err2AY 1 (Function.update a 1 z) (θ 1)) 3
          (Set.Icc (0 : ℝ) 1) (a 1) := by
        rw [hs]
        exact ((((hasDerivAt_id (a 1)).const_mul 3).add_const (1 + 3 * a 0)).hasDerivWithinAt
          (s := Set.Icc (0 : ℝ) 1)).congr_deriv (by ring)
      exact hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) (a 1) hai)
  have h00_feas : ((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)) ∈ firstBestFeasibleSet err2AX err2AY θ b := by
    refine mem_firstBestFeasibleSet_iff.mpr ⟨?_, fun _ _ ↦ le_rfl, by simp [b]⟩
    refine isEDGNashEquilibrium_iff.mpr ⟨mem_actionSpace_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      fun i ai hai ↦ ?_⟩
    fin_cases i
    · change incentivizedCost err2AX err2AY 0 0 (θ 0) 0 ≤
          incentivizedCost err2AX err2AY 0 (Function.update 0 0 ai) (θ 0) 0
      simp only [θ, incentivizedCost_apply, nominalCost_apply, Pi.zero_apply, zero_mul,
        sub_zero, one_mul, err2AY, Function.update_self, Function.update_of_ne hne01]
      linarith [hai.1]
    · change incentivizedCost err2AX err2AY 1 0 (θ 1) 0 ≤
          incentivizedCost err2AX err2AY 1 (Function.update 0 1 ai) (θ 1) 0
      simp only [θ, incentivizedCost_apply, nominalCost_apply, Pi.zero_apply, zero_mul,
        sub_zero, one_mul, err2AY, Function.update_self, Function.update_of_ne hne10]
      linarith [hai.1]
  have h00_opt : IsFirstBestOptimal err2AX err2AY θ b 0 0 := by
    refine ⟨h00_feas, fun p hp ↦ ?_⟩
    rcases mem_firstBestFeasibleSet_iff.mp hp with ⟨hne, hu, hbud⟩
    have hp1A : p.1 ∈ actionSpace (Fin 2) := hne.mem_actionSpace
    rw [isEDGNashEquilibrium_iff_kkt hcd hθ] at hne
    have hsum : ∑ i : Fin 2, p.2 i ≤ 0 := hbud
    have h0_eq : p.1 0 = 0 := by
      have ha0 : p.1 0 ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp hp1A) 0
      by_contra hne0
      have hpos0 : 0 < p.1 0 := lt_of_le_of_ne ha0.1 (Ne.symm hne0)
      have hu0 : 3 ≤ p.2 0 := by
        rcases eq_or_lt_of_le ha0.2 with h1 | hlt1
        · exact (hderiv p.1 hp1A 0 ▸ (hne.2 0).2.2 h1)
        · exact (hderiv p.1 hp1A 0 ▸ (hne.2 0).2.1 hpos0 hlt1).ge
      have hu1 : 0 ≤ p.2 1 := (mem_incentiveSpace_iff.mp hu) 1
      have hsum2 : p.2 0 + p.2 1 ≤ 0 := by simpa [Fin.sum_univ_two] using hsum
      linarith
    have h1_eq : p.1 1 = 0 := by
      have ha1 : p.1 1 ∈ Set.Icc (0 : ℝ) 1 := (mem_actionSpace_iff.mp hp1A) 1
      by_contra hne1
      have hpos1 : 0 < p.1 1 := lt_of_le_of_ne ha1.1 (Ne.symm hne1)
      have hu1 : 3 ≤ p.2 1 := by
        rcases eq_or_lt_of_le ha1.2 with h1 | hlt1
        · exact (hderiv p.1 hp1A 1 ▸ (hne.2 1).2.2 h1)
        · exact (hderiv p.1 hp1A 1 ▸ (hne.2 1).2.1 hpos1 hlt1).ge
      have hu0 : 0 ≤ p.2 0 := (mem_incentiveSpace_iff.mp hu) 0
      have hsum2 : p.2 0 + p.2 1 ≤ 0 := by simpa [Fin.sum_univ_two] using hsum
      linarith
    have hp_zero : p.1 = 0 := by ext i; fin_cases i <;> assumption
    simp [hp_zero]
  have hempty : firstBestEquivFeasibleSet err2AX err2AY θ b = ∅ := by
    ext a
    simp only [mem_firstBestEquivFeasibleSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha hle
    have hrate : ∀ i : Fin 2, firstBestEquivRate err2AX err2AY θ a i = 3 := by
      intro i
      rw [firstBestEquivRate_def, hderiv a ha i]
      norm_num
    have hsum : ∑ i : Fin 2, firstBestEquivRate err2AX err2AY θ a i = 6 := by
      rw [Fin.sum_univ_two, hrate 0, hrate 1]
      norm_num
    linarith
  exact ⟨hpos, hcd, hdec, hθ, h00_opt, hempty⟩

/-- Two-driver interior negative-derivative counterexample emissions. -/
@[expose] def err2BX (i : Fin 2) (a : Fin 2 → ℝ) : ℝ :=
  if i = 0 then 4 - 2 * a 0 - a 1 else 4 - a 0 - a 1

/-- Two-driver interior negative-derivative counterexample travel times. -/
@[expose] def err2BY (i : Fin 2) (a : Fin 2 → ℝ) : ℝ :=
  if i = 0 then 2 - a 0 else 1 + 4 * a 0 * a 1

/-- Counterexample showing that an actual global minimizer of `firstBestEquivFeasibleSet` can
lie at `0 < a_0 < 1` with `D_{a_0} c_0(a, θ_0) < 0` and fail to be a Nash equilibrium for any
`u ∈ incentiveSpace`: with `θ = (1/2, 0)` and `b = 2`, `aStar = (1/2, 1)` minimizes
`totalEmissions err2BX` on `firstBestEquivFeasibleSet err2BX err2BY θ 2`, yet no
`u ∈ incentiveSpace (Fin 2)` makes `aStar` a Nash equilibrium. -/
theorem erratum_thm1_interior_neg_deriv_not_ne :
    let θ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    let aStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1
    let b : ℝ := 2
    HasPositiveProfiles err2BX err2BY ∧
      HasConvexDiffMarginals err2BX err2BY ∧
      IsEmissionNonincreasing err2BX ∧
      θ ∈ typeSpace (Fin 2) ∧
      IsMinOn (totalEmissions err2BX) (firstBestEquivFeasibleSet err2BX err2BY θ b) aStar ∧
      ¬∃ u ∈ incentiveSpace (Fin 2), IsEDGNashEquilibrium err2BX err2BY θ u aStar := by
  intro θ aStar b
  have hne01 : (1 : Fin 2) ≠ 0 := by decide
  have hne10 : (0 : Fin 2) ≠ 1 := by decide
  have hpos : HasPositiveProfiles err2BX err2BY := by
    intro i a ha
    have hmem := mem_actionSpace_iff.mp ha
    fin_cases i
    · dsimp [err2BX, err2BY]
      constructor <;> linarith [(hmem 0).1, (hmem 0).2, (hmem 1).2]
    · dsimp [err2BX, err2BY]
      constructor
      · linarith [(hmem 0).2, (hmem 1).2]
      · nlinarith [(hmem 0).1, (hmem 1).1]
  have hcd : HasConvexDiffMarginals err2BX err2BY := by
    intro i a ha
    fin_cases i
    · change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err2BX 0 (Function.update a 0 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err2BX 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1) ∧
          ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err2BY 0 (Function.update a 0 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err2BY 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1)
      have hx : (fun z ↦ err2BX 0 (Function.update a 0 z)) =
          fun z ↦ (4 - a 1) - 2 * z := by
        ext z; simp [err2BX]; ring
      have hy : (fun z ↦ err2BY 0 (Function.update a 0 z)) = fun z ↦ 2 - z := by
        ext z; simp [err2BY]
      rw [hx, hy]
      refine ⟨(convexOn_const _ (convex_Icc 0 1)).sub
          ((concaveOn_id (convex_Icc 0 1)).smul (by norm_num : (0 : ℝ) ≤ 2)),
        ((differentiable_const _).sub (differentiable_id.const_mul 2)).differentiableOn,
        (convexOn_const 2 (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1)),
        ((differentiable_const 2).sub differentiable_id).differentiableOn⟩
    · change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err2BX 1 (Function.update a 1 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err2BX 1 (Function.update a 1 z)) (Set.Icc (0 : ℝ) 1) ∧
          ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err2BY 1 (Function.update a 1 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err2BY 1 (Function.update a 1 z)) (Set.Icc (0 : ℝ) 1)
      have hx : (fun z ↦ err2BX 1 (Function.update a 1 z)) =
          fun z ↦ (4 - a 0) - z := by
        ext z; simp [err2BX, hne01]
      have hy : (fun z ↦ err2BY 1 (Function.update a 1 z)) =
          fun z ↦ 1 + (4 * a 0) * z := by
        ext z; simp [err2BY, hne01]
      have ha0_nn : 0 ≤ 4 * a 0 := by nlinarith [((mem_actionSpace_iff.mp ha) 0).1]
      rw [hx, hy]
      refine ⟨(convexOn_const _ (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1)),
        ((differentiable_const _).sub differentiable_id).differentiableOn,
        (convexOn_const 1 (convex_Icc 0 1)).add ((convexOn_id (convex_Icc 0 1)).smul ha0_nn),
        ((differentiable_const 1).add (differentiable_id.const_mul (4 * a 0))).differentiableOn⟩
  have hdec : IsEmissionNonincreasing err2BX := by
    intro i a _ z₁ _ z₂ _ hle
    fin_cases i
    · change err2BX 0 (Function.update a 0 z₂) ≤ err2BX 0 (Function.update a 0 z₁)
      simp only [err2BX, ↓reduceIte, Function.update_self, Function.update_of_ne hne01]
      linarith
    · change err2BX 1 (Function.update a 1 z₂) ≤ err2BX 1 (Function.update a 1 z₁)
      simp only [err2BX, hne01, ↓reduceIte, Function.update_self, Function.update_of_ne hne10]
      linarith
  have hθ : θ ∈ typeSpace (Fin 2) := mem_typeSpace_iff.mpr fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [θ]
  have hd0 : ∀ a ∈ actionSpace (Fin 2),
      partialActionDeriv (fun a' ↦ nominalCost err2BX err2BY 0 a' (θ 0)) 0 a = -3 / 2 := by
    intro a ha
    have hs : (fun z ↦ nominalCost err2BX err2BY 0 (Function.update a 0 z) (θ 0)) =
        fun z ↦ (3 - a 1 / 2) - (3 / 2) * z := by
      ext z
      simp [θ, nominalCost_apply, err2BX, err2BY]
      ring
    have hd : HasDerivWithinAt
        (fun z ↦ nominalCost err2BX err2BY 0 (Function.update a 0 z) (θ 0)) (-3 / 2)
        (Set.Icc (0 : ℝ) 1) (a 0) := by
      rw [hs]
      exact ((hasDerivAt_const (a 0) (3 - a 1 / 2)).sub ((hasDerivAt_id (a 0)).const_mul (3 / 2)))
        |>.hasDerivWithinAt.congr_deriv (by ring)
    exact hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) (a 0) ((mem_actionSpace_iff.mp ha) 0))
  have hd1 : ∀ a ∈ actionSpace (Fin 2),
      partialActionDeriv (fun a' ↦ nominalCost err2BX err2BY 1 a' (θ 1)) 1 a = 4 * a 0 := by
    intro a ha
    have hs : (fun z ↦ nominalCost err2BX err2BY 1 (Function.update a 1 z) (θ 1)) =
        fun z ↦ 1 + (4 * a 0) * z := by
      ext z
      simp [θ, nominalCost_apply, err2BX, err2BY, hne01]
    have hd : HasDerivWithinAt
        (fun z ↦ nominalCost err2BX err2BY 1 (Function.update a 1 z) (θ 1)) (4 * a 0)
        (Set.Icc (0 : ℝ) 1) (a 1) := by
      rw [hs]
      exact ((hasDerivAt_const (a 1) (1 : ℝ)).add ((hasDerivAt_id (a 1)).const_mul (4 * a 0)))
        |>.hasDerivWithinAt.congr_deriv (by ring)
    exact hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) (a 1) ((mem_actionSpace_iff.mp ha) 1))
  have hmin : IsMinOn (totalEmissions err2BX)
      (firstBestEquivFeasibleSet err2BX err2BY θ b) aStar := by
    intro a ha
    obtain ⟨haA, hbud⟩ := mem_firstBestEquivFeasibleSet_iff.mp ha
    have ha0_nn : 0 ≤ a 0 := ((mem_actionSpace_iff.mp haA) 0).1
    have ha1_le1 : a 1 ≤ 1 := ((mem_actionSpace_iff.mp haA) 1).2
    rw [Fin.sum_univ_two, firstBestEquivRate_def, firstBestEquivRate_def, hd0 a haA, hd1 a haA,
      max_eq_left (by norm_num), max_eq_right (by linarith)] at hbud
    have ha0_le : a 0 ≤ 1 / 2 := by linarith [show b = 2 from rfl]
    change totalEmissions err2BX aStar ≤ totalEmissions err2BX a
    rw [totalEmissions_apply, totalEmissions_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [err2BX, ↓reduceIte, hne01, aStar]
    linarith
  refine ⟨hpos, hcd, hdec, hθ, hmin, ?_⟩
  rintro ⟨u, hu, hne⟩
  have hle1 := hne.le (i := 0) (ai := 1) ⟨zero_le_one, le_rfl⟩
  have hu0 : 0 ≤ u 0 := (mem_incentiveSpace_iff.mp hu) 0
  simp only [θ, incentivizedCost_apply, nominalCost_apply, err2BX, err2BY, aStar, ↓reduceIte,
    hne01, Function.update_self, Function.update_of_ne hne01] at hle1
  linarith

/-- Step recommendation for the non-differentiable truthful counterexample. -/
@[expose] noncomputable def err3F (θ : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ if θ 0 ≤ 1 / 4 then 0 else 1

/-- Step incentive rate for the non-differentiable truthful counterexample
(`u = 3/4` on `(1/4, 1]`). -/
@[expose] noncomputable def err3U (θ : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ if θ 0 ≤ 1 / 4 then 0 else 3 / 4

/-- Constant emission profile for the non-differentiable truthful counterexample. -/
@[expose] def err3X (_ : Fin 1) (_ : Fin 1 → ℝ) : ℝ := 1

/-- Linear travel-time profile `1 + a_0` for the non-differentiable truthful counterexample. -/
@[expose] def err3Y (_ : Fin 1) (a : Fin 1 → ℝ) : ℝ := 1 + a 0

/-- Counterexample showing truthfulness does not imply differentiability of `reportingCost` in
`θ_i`: the step mechanism `f(θ) = 0, u(θ) = 0` for `θ ≤ 1/4` and `f(θ) = 1, u(θ) = 3/4` for
`θ > 1/4` is truthful, positive, and satisfies `HasConvexDiffMarginals` and
`IsEmissionNonincreasing`, yet `reportingCost` has a concave corner at `θ = 1/4` and is not
differentiable there. -/
theorem erratum_prop2_nondiff_truthful :
    let θ₀ : Fin 1 → ℝ := fun _ ↦ 1 / 4
    HasPositiveProfiles err3X err3Y ∧
      HasConvexDiffMarginals err3X err3Y ∧
      IsEmissionNonincreasing err3X ∧
      IsTruthful err3X err3Y err3F err3U ∧
      θ₀ ∈ typeSpace (Fin 1) ∧
      ¬DifferentiableWithinAt ℝ (reportingCost err3X err3Y err3F err3U 0 θ₀)
        (Set.Icc (0 : ℝ) 1) (1 / 4) := by
  intro θ₀
  have hpos : HasPositiveProfiles err3X err3Y := by
    intro _ a ha
    have hmem := (mem_actionSpace_iff.mp ha) 0
    exact ⟨by simp [err3X], by simp [err3Y]; linarith [hmem.1]⟩
  have hcd : HasConvexDiffMarginals err3X err3Y := by
    intro i a _
    fin_cases i
    change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err3X 0 (Function.update a 0 z)) ∧
        DifferentiableOn ℝ (fun z ↦ err3X 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1) ∧
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err3Y 0 (Function.update a 0 z)) ∧
        DifferentiableOn ℝ (fun z ↦ err3Y 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1)
    have hy : (fun z ↦ err3Y 0 (Function.update a 0 z)) = fun z ↦ 1 + z := by
      ext z; simp [err3Y]
    rw [hy]
    exact ⟨(convexOn_const 1 (convex_Icc 0 1)).congr (fun _ _ ↦ rfl),
      (differentiable_const 1).differentiableOn,
      (convexOn_const 1 (convex_Icc 0 1)).add (convexOn_id (convex_Icc 0 1)),
      ((differentiable_const 1).add differentiable_id).differentiableOn⟩
  have hdec : IsEmissionNonincreasing err3X := fun _ _ _ _ _ _ _ _ ↦ le_rfl
  have htr : IsTruthful err3X err3Y err3F err3U := by
    intro i θ hθ θhati _
    fin_cases i
    have hti : θ 0 ∈ Set.Icc (0 : ℝ) 1 := (mem_typeSpace_iff.mp hθ) 0
    change incentivizedCost err3X err3Y 0 (err3F θ) (θ 0) (err3U θ 0) ≤
      incentivizedCost err3X err3Y 0 (err3F (Function.update θ 0 θhati)) (θ 0)
        (err3U (Function.update θ 0 θhati) 0)
    simp only [incentivizedCost_apply, nominalCost_apply, err3X, err3Y, err3F, err3U,
      Function.update_self]
    split_ifs <;> linarith [hti.1, hti.2]
  have hθ₀ : θ₀ ∈ typeSpace (Fin 1) := mem_typeSpace_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨hpos, hcd, hdec, htr, hθ₀, ?_⟩
  intro hdiff
  have hformula : ∀ t : ℝ, reportingCost err3X err3Y err3F err3U 0 θ₀ t =
      if t ≤ 1 / 4 then 1 else 5 / 4 - t := by
    intro t
    simp only [reportingCost_apply, err3X, err3Y, err3F, err3U, Function.update_self]
    split_ifs <;> ring
  have htend : Tendsto (slope (reportingCost err3X err3Y err3F err3U 0 θ₀) (1 / 4))
      (𝓝[Set.Icc (0 : ℝ) 1 \ {1 / 4}] (1 / 4))
      (𝓝 (derivWithin (reportingCost err3X err3Y err3F err3U 0 θ₀)
        (Set.Icc (0 : ℝ) 1) (1 / 4))) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt
  have hleft : derivWithin (reportingCost err3X err3Y err3F err3U 0 θ₀)
      (Set.Icc (0 : ℝ) 1) (1 / 4) = 0 := by
    have htend_l : Tendsto (slope (reportingCost err3X err3Y err3F err3U 0 θ₀) (1 / 4))
        (𝓝[Set.Ioo 0 (1 / 4)] (1 / 4))
        (𝓝 (derivWithin (reportingCost err3X err3Y err3F err3U 0 θ₀)
          (Set.Icc (0 : ℝ) 1) (1 / 4))) := by
      refine htend.mono_left (nhdsWithin_mono (1 / 4) fun t ht ↦ ?_)
      exact ⟨⟨ht.1.le, ht.2.le.trans (by norm_num)⟩, ht.2.ne⟩
    have hconst : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[Set.Ioo 0 (1 / 4)] (1 / 4)) (𝓝 0) :=
      tendsto_const_nhds
    have hev : slope (reportingCost err3X err3Y err3F err3U 0 θ₀) (1 / 4)
        =ᶠ[𝓝[Set.Ioo 0 (1 / 4)] (1 / 4)] fun _ ↦ (0 : ℝ) := by
      refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      have ht_le : t ≤ 1 / 4 := ht.2.le
      rw [slope_def_field, hformula t, hformula (1 / 4)]
      simp only [ht_le, le_rfl, ↓reduceIte, sub_self, zero_div]
    have : (𝓝[Set.Ioo (0 : ℝ) (1 / 4)] (1 / 4)).NeBot :=
      right_nhdsWithin_Ioo_neBot (by norm_num)
    exact tendsto_nhds_unique (htend_l.congr' hev) hconst
  have hright : derivWithin (reportingCost err3X err3Y err3F err3U 0 θ₀)
      (Set.Icc (0 : ℝ) 1) (1 / 4) = -1 := by
    have htend_r : Tendsto (slope (reportingCost err3X err3Y err3F err3U 0 θ₀) (1 / 4))
        (𝓝[Set.Ioo (1 / 4) 1] (1 / 4))
        (𝓝 (derivWithin (reportingCost err3X err3Y err3F err3U 0 θ₀)
          (Set.Icc (0 : ℝ) 1) (1 / 4))) := by
      refine htend.mono_left (nhdsWithin_mono (1 / 4) fun t ht ↦ ?_)
      exact ⟨⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans ht.1.le, ht.2.le⟩, ht.1.ne'⟩
    have hconst : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) (𝓝[Set.Ioo (1 / 4) 1] (1 / 4)) (𝓝 (-1)) :=
      tendsto_const_nhds
    have hev : slope (reportingCost err3X err3Y err3F err3U 0 θ₀) (1 / 4)
        =ᶠ[𝓝[Set.Ioo (1 / 4) 1] (1 / 4)] fun _ ↦ (-1 : ℝ) := by
      refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      have ht_nle : ¬t ≤ 1 / 4 := not_le_of_gt ht.1
      rw [slope_def_field, hformula t, hformula (1 / 4)]
      simp only [ht_nle, le_rfl, ↓reduceIte]
      have hne : t - 1 / 4 ≠ 0 := sub_ne_zero.mpr ht.1.ne'
      exact (div_eq_iff hne).mpr (by ring)
    have : (𝓝[Set.Ioo (1 / 4 : ℝ) 1] (1 / 4)).NeBot :=
      left_nhdsWithin_Ioo_neBot (by norm_num)
    exact tendsto_nhds_unique (htend_r.congr' hev) hconst
  linarith

/-- Boundary-jump recommendation for the smooth-indirect-cost counterexample. -/
@[expose] noncomputable def err3SmoothF (θ : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ if θ 0 = 0 then 0 else 1

/-- Linear emission profile `2 - a_0` for the smooth-indirect-cost counterexample. -/
@[expose] def err3SmoothX (_ : Fin 1) (a : Fin 1 → ℝ) : ℝ := 2 - a 0

/-- Constant travel-time profile `1` for the smooth-indirect-cost counterexample. -/
@[expose] def err3SmoothY (_ : Fin 1) (_ : Fin 1 → ℝ) : ℝ := 1

/-- Counterexample showing that even when `reportingCost` is smooth (`C^\infty`) and concave on
`[0, 1]`, boundary necessity of the derivative identity fails without continuity of `f` at `0`:
with `f(θ) = 0` at `θ = 0` and `1` otherwise, `u = 0`, `x(a) = 2 - a`, `y(a) = 1`, we get
`reportingCost(t) = 1` everywhere on `[0, 1]`, so `(f, u)` is truthful with derivative `0` at
`0` whereas `x(f(0)) - y(f(0)) = 1`. -/
theorem erratum_prop2_smooth_boundary_jump :
    let θ₀ : Fin 1 → ℝ := 0
    HasPositiveProfiles err3SmoothX err3SmoothY ∧
      HasConvexDiffMarginals err3SmoothX err3SmoothY ∧
      IsEmissionNonincreasing err3SmoothX ∧
      IsTruthful err3SmoothX err3SmoothY err3SmoothF (fun _ ↦ 0) ∧
      θ₀ ∈ typeSpace (Fin 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, reportingCost err3SmoothX err3SmoothY err3SmoothF (fun _ ↦ 0)
        0 θ₀ t = 1) ∧
      derivWithin (reportingCost err3SmoothX err3SmoothY err3SmoothF (fun _ ↦ 0) 0 θ₀)
        (Set.Icc (0 : ℝ) 1) 0 ≠
        reportingMargin err3SmoothX err3SmoothY err3SmoothF 0 θ₀ 0 := by
  intro θ₀
  have hpos : HasPositiveProfiles err3SmoothX err3SmoothY := by
    intro _ a ha
    have hmem := (mem_actionSpace_iff.mp ha) 0
    exact ⟨by simp [err3SmoothX]; linarith [hmem.2], by simp [err3SmoothY]⟩
  have hcd : HasConvexDiffMarginals err3SmoothX err3SmoothY := by
    intro i a _
    fin_cases i
    change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err3SmoothX 0 (Function.update a 0 z)) ∧
        DifferentiableOn ℝ (fun z ↦ err3SmoothX 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1) ∧
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err3SmoothY 0 (Function.update a 0 z)) ∧
        DifferentiableOn ℝ (fun z ↦ err3SmoothY 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1)
    have hx : (fun z ↦ err3SmoothX 0 (Function.update a 0 z)) = fun z ↦ 2 - z := by
      ext z; simp [err3SmoothX]
    rw [hx]
    exact ⟨(convexOn_const 2 (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1)),
      ((differentiable_const 2).sub differentiable_id).differentiableOn,
      (convexOn_const 1 (convex_Icc 0 1)).congr (fun _ _ ↦ rfl),
      (differentiable_const 1).differentiableOn⟩
  have hdec : IsEmissionNonincreasing err3SmoothX := by
    intro i a _ z₁ _ z₂ _ hle
    fin_cases i
    change err3SmoothX 0 (Function.update a 0 z₂) ≤ err3SmoothX 0 (Function.update a 0 z₁)
    simp only [err3SmoothX, Function.update_self]
    linarith
  have htr : IsTruthful err3SmoothX err3SmoothY err3SmoothF (fun _ ↦ 0) := by
    intro i θ hθ θhati _
    fin_cases i
    have hti : θ 0 ∈ Set.Icc (0 : ℝ) 1 := (mem_typeSpace_iff.mp hθ) 0
    change incentivizedCost err3SmoothX err3SmoothY 0 (err3SmoothF θ) (θ 0) 0 ≤
      incentivizedCost err3SmoothX err3SmoothY 0 (err3SmoothF (Function.update θ 0 θhati)) (θ 0) 0
    simp only [incentivizedCost_apply, nominalCost_apply, err3SmoothX, err3SmoothY, err3SmoothF,
      Function.update_self, zero_mul, sub_zero]
    split_ifs <;> linarith [hti.1, hti.2]
  have hθ₀ : θ₀ ∈ typeSpace (Fin 1) := mem_typeSpace_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hform : ∀ t : ℝ, reportingCost err3SmoothX err3SmoothY err3SmoothF (fun _ ↦ 0) 0 θ₀ t =
      1 := by
    intro t
    simp only [reportingCost_apply, err3SmoothX, err3SmoothY, err3SmoothF, Function.update_self,
      θ₀, Pi.zero_apply]
    split_ifs with ht
    · subst ht; ring
    · ring
  have hderiv : derivWithin (reportingCost err3SmoothX err3SmoothY err3SmoothF (fun _ ↦ 0) 0 θ₀)
      (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    have hd : HasDerivWithinAt
        (reportingCost err3SmoothX err3SmoothY err3SmoothF (fun _ ↦ 0) 0 θ₀) 0
        (Set.Icc (0 : ℝ) 1) 0 := by
      have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Set.Icc (0 : ℝ) 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt
      exact hconst.congr (fun t _ ↦ hform t) (hform 0)
    exact hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 0 (Set.left_mem_Icc.mpr zero_le_one))
  have hmarg : reportingMargin err3SmoothX err3SmoothY err3SmoothF 0 θ₀ 0 = 1 := by
    simp only [reportingMargin_apply, err3SmoothX, err3SmoothY, err3SmoothF, Function.update_self,
      ↓reduceIte]
    norm_num
  refine ⟨hpos, hcd, hdec, htr, hθ₀, fun t _ ↦ hform t, ?_⟩
  rw [hderiv, hmarg]
  norm_num

/-- Constant emission profile for the negative travel-time secant rate example. -/
@[expose] def err4X (_ : Fin 1) (_ : Fin 1 → ℝ) : ℝ := 1

/-- Decreasing travel-time profile `2 - a_0` for the negative travel-time secant rate example. -/
@[expose] def err4Y (_ : Fin 1) (a : Fin 1 → ℝ) : ℝ := 2 - a 0

/-- Counterexample witnessing the reversal of the inequality `τ_i ≥ (1 - θ_i) τ_i` when
`τ_i < 0`: with `y(a) = 2 - a`, `a = 0`, `f = 1/2`, and `θ = 1/2`, we have
`τ_0 = -1 < -1/2 = (1 - θ_0) τ_0`, even though obedience under `secondBestRate = 0` holds. -/
theorem erratum_thm2_step_b_neg_tau :
    let θ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 1 / 2
    HasPositiveProfiles err4X err4Y ∧
      HasConvexDiffMarginals err4X err4Y ∧
      IsEmissionNonincreasing err4X ∧
      travelTimeRate err4Y 0 0 (f θ) < (1 - θ 0) * travelTimeRate err4Y 0 0 (f θ) ∧
      IsObedient err4X err4Y f (fun a ↦ secondBestRate err4Y (f a)) θ := by
  intro θ f
  have hpos : HasPositiveProfiles err4X err4Y := by
    intro _ a ha
    have hmem := (mem_actionSpace_iff.mp ha) 0
    exact ⟨by simp [err4X], by simp [err4Y]; linarith [hmem.2]⟩
  have hcd : HasConvexDiffMarginals err4X err4Y := by
    intro i a _
    fin_cases i
    change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err4X 0 (Function.update a 0 z)) ∧
        DifferentiableOn ℝ (fun z ↦ err4X 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1) ∧
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err4Y 0 (Function.update a 0 z)) ∧
        DifferentiableOn ℝ (fun z ↦ err4Y 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1)
    have hy : (fun z ↦ err4Y 0 (Function.update a 0 z)) = fun z ↦ 2 - z := by
      ext z; simp [err4Y]
    rw [hy]
    exact ⟨(convexOn_const 1 (convex_Icc 0 1)).congr (fun _ _ ↦ rfl),
      (differentiable_const 1).differentiableOn,
      (convexOn_const 2 (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1)),
      ((differentiable_const 2).sub differentiable_id).differentiableOn⟩
  have hdec : IsEmissionNonincreasing err4X := fun _ _ _ _ _ _ _ _ ↦ le_rfl
  have htau : travelTimeRate err4Y 0 0 (f θ) = -1 := by
    simp [travelTimeRate_apply, err4Y, f]
  have hlt : travelTimeRate err4Y 0 0 (f θ) < (1 - θ 0) * travelTimeRate err4Y 0 0 (f θ) := by
    rw [htau]
    norm_num [θ]
  have hfA : f θ ∈ actionSpace (Fin 1) :=
    mem_actionSpace_iff.mpr fun _ ↦ ⟨by norm_num [f], by norm_num [f]⟩
  have hθ : θ ∈ typeSpace (Fin 1) := mem_typeSpace_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hob := isObedient_of_secondBestRate hcd hdec hfA hθ (u := fun a ↦ secondBestRate err4Y (f a))
    fun _ ↦ rfl
  exact ⟨hpos, hcd, hdec, hlt, hob⟩

/-- Two-driver emissions `x_i(a) = 2 - a_i` for the Section 5.2 Nash compliance counterexample. -/
@[expose] def err5X (i : Fin 2) (a : Fin 2 → ℝ) : ℝ :=
  2 - a i

/-- Two-driver travel times `y_0(a) = 1 + 4 a_0 a_1`, `y_1(a) = 1` for the Section 5.2 Nash
compliance counterexample. -/
@[expose] def err5Y (i : Fin 2) (a : Fin 2 → ℝ) : ℝ :=
  if i = 0 then 1 + 4 * a 0 * a 1 else 1

/-- Counterexample showing that without strategic complementarity (`D_{a_i} y_i` nonincreasing in
`a_{-i}`), unilateral obedience (`IsObedient`) does not prevent a joint Nash equilibrium `aStar`
under `secondBestRate y aRec` from having `aStar i < aRec i`: with `θ = (1/4, 1/2)` and `b = 2`,
`aRec = (1, 1/2)` solves the second-best program, while `aStar = (0, 1)` is a Nash equilibrium
under `secondBestRate y aRec = (2, 0)` with `aStar 0 = 0 < 1 = aRec 0`. -/
theorem erratum_sec5_nash_compliance_fails :
    let θ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 1 / 2
    let aRec : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 1 / 2
    let aStar : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let b : ℝ := 2
    HasPositiveProfiles err5X err5Y ∧
      HasConvexDiffMarginals err5X err5Y ∧
      IsEmissionNonincreasing err5X ∧
      θ ∈ typeSpace (Fin 2) ∧
      IsSecondBestOptimal err5X err5Y b aRec ∧
      IsEDGNashEquilibrium err5X err5Y θ (secondBestRate err5Y aRec) aStar ∧
      aStar 0 < aRec 0 := by
  intro θ aRec aStar b
  have hne01 : (1 : Fin 2) ≠ 0 := by decide
  have hpos : HasPositiveProfiles err5X err5Y := by
    intro i a ha
    have hmem := mem_actionSpace_iff.mp ha
    fin_cases i
    · dsimp [err5X, err5Y]
      constructor
      · linarith [(hmem 0).2]
      · nlinarith [(hmem 0).1, (hmem 1).1]
    · dsimp [err5X, err5Y]
      exact ⟨by linarith [(hmem 1).2], by norm_num⟩
  have hcd : HasConvexDiffMarginals err5X err5Y := by
    intro i a ha
    fin_cases i
    · change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err5X 0 (Function.update a 0 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err5X 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1) ∧
          ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err5Y 0 (Function.update a 0 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err5Y 0 (Function.update a 0 z)) (Set.Icc (0 : ℝ) 1)
      have hx : (fun z ↦ err5X 0 (Function.update a 0 z)) = fun z ↦ 2 - z := by
        ext z; simp [err5X]
      have hy : (fun z ↦ err5Y 0 (Function.update a 0 z)) =
          fun z ↦ 1 + (4 * a 1) * z := by
        ext z; simp [err5Y]; ring
      have ha1_nn : 0 ≤ 4 * a 1 := by nlinarith [((mem_actionSpace_iff.mp ha) 1).1]
      rw [hx, hy]
      refine ⟨(convexOn_const 2 (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1)),
        ((differentiable_const 2).sub differentiable_id).differentiableOn,
        (convexOn_const 1 (convex_Icc 0 1)).add ((convexOn_id (convex_Icc 0 1)).smul ha1_nn),
        ((differentiable_const 1).add (differentiable_id.const_mul (4 * a 1))).differentiableOn⟩
    · change ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err5X 1 (Function.update a 1 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err5X 1 (Function.update a 1 z)) (Set.Icc (0 : ℝ) 1) ∧
          ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun z ↦ err5Y 1 (Function.update a 1 z)) ∧
          DifferentiableOn ℝ (fun z ↦ err5Y 1 (Function.update a 1 z)) (Set.Icc (0 : ℝ) 1)
      have hx : (fun z ↦ err5X 1 (Function.update a 1 z)) = fun z ↦ 2 - z := by
        ext z; simp [err5X]
      have hy : (fun z ↦ err5Y 1 (Function.update a 1 z)) = fun _ ↦ 1 := by
        ext z; simp [err5Y, hne01]
      rw [hx, hy]
      refine ⟨(convexOn_const 2 (convex_Icc 0 1)).sub (concaveOn_id (convex_Icc 0 1)),
        ((differentiable_const 2).sub differentiable_id).differentiableOn,
        (convexOn_const 1 (convex_Icc 0 1)).congr (fun _ _ ↦ rfl),
        (differentiable_const 1).differentiableOn⟩
  have hdec : IsEmissionNonincreasing err5X := by
    intro i a _ z₁ _ z₂ _ hle
    fin_cases i
    · change err5X 0 (Function.update a 0 z₂) ≤ err5X 0 (Function.update a 0 z₁)
      simp only [err5X, Function.update_self]; linarith
    · change err5X 1 (Function.update a 1 z₂) ≤ err5X 1 (Function.update a 1 z₁)
      simp only [err5X, Function.update_self]; linarith
  have hθ : θ ∈ typeSpace (Fin 2) := mem_typeSpace_iff.mpr fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [θ]
  have hdy0 : ∀ a ∈ actionSpace (Fin 2), partialActionDeriv (err5Y 0) 0 a = 4 * a 1 := by
    intro a ha
    have hs : (fun z ↦ err5Y 0 (Function.update a 0 z)) = fun z ↦ 1 + (4 * a 1) * z := by
      ext z; simp [err5Y]; ring
    have hd : HasDerivWithinAt (fun z ↦ err5Y 0 (Function.update a 0 z)) (4 * a 1)
        (Set.Icc (0 : ℝ) 1) (a 0) := by
      rw [hs]
      exact ((hasDerivAt_const (a 0) (1 : ℝ)).add ((hasDerivAt_id (a 0)).const_mul (4 * a 1)))
        |>.hasDerivWithinAt.congr_deriv (by ring)
    exact hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) (a 0) ((mem_actionSpace_iff.mp ha) 0))
  have hdy1 : ∀ a ∈ actionSpace (Fin 2), partialActionDeriv (err5Y 1) 1 a = 0 := by
    intro a ha
    have hs : (fun z ↦ err5Y 1 (Function.update a 1 z)) = fun _ ↦ 1 := by
      ext z; simp [err5Y, hne01]
    have hd : HasDerivWithinAt (fun z ↦ err5Y 1 (Function.update a 1 z)) 0
        (Set.Icc (0 : ℝ) 1) (a 1) := by
      rw [hs]
      exact (hasDerivAt_const (a 1) (1 : ℝ)).hasDerivWithinAt
    exact hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) (a 1) ((mem_actionSpace_iff.mp ha) 1))
  have haRecA : aRec ∈ actionSpace (Fin 2) := mem_actionSpace_iff.mpr fun i ↦ by
    fin_cases i <;> constructor <;> norm_num [aRec]
  have hsb_opt : IsSecondBestOptimal err5X err5Y b aRec := by
    refine ⟨mem_secondBestFeasibleSet_iff.mpr ⟨haRecA, ?_⟩, fun a ha ↦ ?_⟩
    · rw [Fin.sum_univ_two, secondBestRate_def, secondBestRate_def, hdy0 aRec haRecA,
        hdy1 aRec haRecA]
      norm_num [aRec, b]
    · obtain ⟨haA, hbud⟩ := mem_secondBestFeasibleSet_iff.mp ha
      have ha0_le1 : a 0 ≤ 1 := ((mem_actionSpace_iff.mp haA) 0).2
      have ha1_nn : 0 ≤ a 1 := ((mem_actionSpace_iff.mp haA) 1).1
      rw [Fin.sum_univ_two, secondBestRate_def, secondBestRate_def, hdy0 a haA, hdy1 a haA,
        max_eq_right (by linarith), max_eq_left le_rfl] at hbud
      have ha1_le : a 1 ≤ 1 / 2 := by linarith [show b = 2 from rfl]
      change totalEmissions err5X aRec ≤ totalEmissions err5X a
      rw [totalEmissions_apply, totalEmissions_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [err5X, aRec, ↓reduceIte, hne01]
      linarith
  have hne_star : IsEDGNashEquilibrium err5X err5Y θ (secondBestRate err5Y aRec) aStar := by
    refine isEDGNashEquilibrium_iff.mpr ⟨mem_actionSpace_iff.mpr fun i ↦ by
      fin_cases i <;> constructor <;> norm_num [aStar], fun i ai hai ↦ ?_⟩
    fin_cases i
    · change incentivizedCost err5X err5Y 0 aStar (θ 0)
          (max 0 (partialActionDeriv (err5Y 0) 0 aRec)) ≤
          incentivizedCost err5X err5Y 0 (Function.update aStar 0 ai) (θ 0)
            (max 0 (partialActionDeriv (err5Y 0) 0 aRec))
      rw [hdy0 aRec haRecA]
      simp only [θ, incentivizedCost_apply, nominalCost_apply, err5X, err5Y, aStar, aRec,
        ↓reduceIte, hne01, Function.update_self, Function.update_of_ne hne01]
      norm_num
      linarith [hai.1]
    · change incentivizedCost err5X err5Y 1 aStar (θ 1)
          (max 0 (partialActionDeriv (err5Y 1) 1 aRec)) ≤
          incentivizedCost err5X err5Y 1 (Function.update aStar 1 ai) (θ 1)
            (max 0 (partialActionDeriv (err5Y 1) 1 aRec))
      rw [hdy1 aRec haRecA]
      simp only [θ, incentivizedCost_apply, nominalCost_apply, err5X, err5Y, aStar,
        hne01, ↓reduceIte, Function.update_self]
      norm_num
      linarith [hai.2]
  exact ⟨hpos, hcd, hdec, hθ, hsb_opt, hne_star, by simp [aStar, aRec]⟩

end ErrataCounterexamples

end

end Papers.arxiv_2410_07952
