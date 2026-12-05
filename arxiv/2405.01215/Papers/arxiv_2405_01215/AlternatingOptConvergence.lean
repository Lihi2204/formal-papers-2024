module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyan Ma, Lipeng Zhu, Rui Zhang, "Movable
   Antenna Enhanced Wireless Sensing Via Antenna Position Optimization", arXiv:2405.01215 (v1),
   https://arxiv.org/abs/2405.01215. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01215.AlternatingOpt
public import Papers.arxiv_2405_01215.Optimal2D

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Algorithm 1 Alternating SCA Convergence, Termination, and Section IV-C Analysis

Alternating optimization solver `runAlg1` for problem (P2), monotone objective improvement of
`minMaxGObj`, finite termination under positive thresholds `(ε, ε_x, ε_y)`, infinite-horizon
objective convergence via monotone convergence, and verified counterexamples + repairs for the
Section IV-C monotonicity claims `\eqref{convergence}` and `\eqref{convergence2}`, proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.01215».minMaxGObj`, `p3Step`, `p4Step`,
  `isP3Maximizer_improvement`, `isP4Maximizer_improvement`: min-max conditional sample variance
  objective, canonical subproblem steps, and exact monotone step improvements.
* `Papers.«arxiv-2405.01215».Alg1InnerState`, `Alg1State`, `runInnerP3`, `runInnerP4`, `runAlg1`,
  `runAlg1_terminates`, `floor_fuel_suffices`, `exists_runAlg1_terminates_witness`: Algorithm 1
  bounded while-loops, feasibility invariant, finite termination, `(Ix + Iy) * I` subproblem
  solve bound, and non-degenerate joint non-vacuity witness.
* `Papers.«arxiv-2405.01215».p3IterSeq`, `p4IterSeq`, `alg1OuterSeq`,
  `tendsto_minMaxGObj_p3IterSeq`, `tendsto_minMaxGObj_p4IterSeq`,
  `tendsto_minMaxGObj_alg1OuterSeq`: infinite-horizon objective convergence to `L ≤ ACir ^ 2 / 2`.
* `Papers.«arxiv-2405.01215».erratumConvergence2_counterexample`,
  `erratumConvergence_counterexample`, `erratumConvergence_strict_denom_counterexample`: verified
  `N = 3, D = 1` counterexamples on `squareRegion 20` falsifying `\eqref{convergence2}` and
  `\eqref{convergence}` (including on the strict-denominator domain `δ' < G₁(y)`).

## Source correspondence & formalization notes

* Wenyan Ma, Lipeng Zhu, and Rui Zhang, `arXiv:2405.01215v1` (`manuscript.tex`): Section IV-C
  (`386–430`, Algorithm 1, `\eqref{convergence}`, `\eqref{convergence2}`).
* Section IV-C claims that maximizing `\delta` in (P3) implies both `\eqref{convergence}` (with
  `{G(x^p, y)}` nondecreasing) and `\eqref{convergence2}` (with `{G(y, x^p)}` nondecreasing). Both
  componentwise claims are false (`erratumConvergence_counterexample`,
  `erratumConvergence_strict_denom_counterexample`, `erratumConvergence2_counterexample`); the true
  invariant is monotonicity and convergence of `min (G(x, y)) (G(y, x))`
  (`isP3Maximizer_improvement`, `tendsto_minMaxGObj_alg1OuterSeq`).
-/

public section

namespace Papers.arxiv_2405_01215

open ProbabilityTheory Matrix Filter
open scoped Topology

/-! ### Min-Max Conditional Variance Objective and Monotone SCA Steps -/

/-- Min-max conditional variance objective `min(G(x, y), G(y, x))` updated in line 14 of
Algorithm 1. -/
noncomputable def minMaxGObj {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  min (gObj x y) (gObj y x)

theorem minMaxGObj_def {N : ℕ} (x y : Fin N → ℝ) :
    minMaxGObj x y = min (gObj x y) (gObj y x) := by rfl

@[simp]
theorem minMaxGObj_eq_condSampleVar {N : ℕ} (x y : Fin N → ℝ) :
    minMaxGObj x y = min (condSampleVar x y) (condSampleVar y x) := by
  rw [minMaxGObj_def, gObj_eq_condSampleVar, gObj_eq_condSampleVar]

theorem minMaxGObj_comm {N : ℕ} (x y : Fin N → ℝ) :
    minMaxGObj x y = minMaxGObj y x := min_comm _ _

theorem minMaxGObj_nonneg {N : ℕ} (x y : Fin N → ℝ) : 0 ≤ minMaxGObj x y :=
  le_min (gObj_nonneg x y) (gObj_nonneg y x)

theorem isFeasibleP2_combineCoords_minMaxGObj {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))}
    {D δ₀ : ℝ} {x y : Fin N → ℝ} (hfeas : IsFeasibleP2 C D (combineCoords x y) δ₀) :
    IsFeasibleP2 C D (combineCoords x y) (minMaxGObj x y) ∧ δ₀ ≤ minMaxGObj x y := by
  rw [isFeasibleP2_iff, xCoord_combineCoords, yCoord_combineCoords] at hfeas ⊢
  rw [minMaxGObj_eq_condSampleVar]
  exact ⟨⟨hfeas.1, hfeas.2.1, min_le_left _ _, min_le_right _ _, hfeas.2.2.2.2.1,
    hfeas.2.2.2.2.2⟩, le_min hfeas.2.2.1 hfeas.2.2.2.1⟩

/-- Monotonicity and feasibility preservation for any global maximizer `(x', δ')` of (P3):
`minMaxGObj xp y ≤ δ' ≤ minMaxGObj x' y` whenever `0 < D` and `(combineCoords xp y, δ₀)` is
feasible for problem (P2). -/
theorem isP3Maximizer_improvement {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} {D δ₀ : ℝ}
    {xp y x' : Fin N → ℝ} {δ' : ℝ} (hD : 0 < D)
    (hfeas : IsFeasibleP2 C D (combineCoords xp y) δ₀)
    (hmax : IsP3Maximizer C D xp y x' δ') :
    minMaxGObj xp y ≤ δ' ∧ δ' ≤ minMaxGObj x' y ∧ minMaxGObj xp y ≤ minMaxGObj x' y ∧
      IsFeasibleP2 C D (combineCoords x' y) (minMaxGObj x' y) := by
  have hmax' := (isP3Maximizer_iff C D xp y x' δ').mp hmax
  have hself := isFeasibleP3_self_min_gObj hfeas
  have h1 : minMaxGObj xp y ≤ δ' := by
    simpa only [minMaxGObj_def] using hmax'.2 xp (minMaxGObj xp y) hself
  rw [isFeasibleP2_iff, xCoord_combineCoords, yCoord_combineCoords] at hfeas
  have hhy : 0 < g1Quad y := by rw [g1Quad_eq_sampleVariance]; exact hfeas.2.1
  have hne : ∀ k l : Fin N, k ≠ l → combineCoords xp y k ≠ combineCoords xp y l :=
    fun k l hkl hEq ↦ by
      have hd := hfeas.2.2.2.2.2 k l hkl
      rw [hEq, sub_self, norm_zero] at hd
      linarith
  have hp2 := hmax'.1.to_isFeasibleP2 hhy hne
  have hmin := isFeasibleP2_combineCoords_minMaxGObj hp2
  exact ⟨h1, hmin.2, h1.trans hmin.2, hmin.1⟩

/-- Monotonicity and feasibility preservation for any global maximizer `(y', δ')` of (P4):
`minMaxGObj x yq ≤ δ' ≤ minMaxGObj x y'` whenever `0 < D` and `(combineCoords x yq, δ₀)` is
feasible for problem (P2). -/
theorem isP4Maximizer_improvement {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} {D δ₀ : ℝ}
    {yq x y' : Fin N → ℝ} {δ' : ℝ} (hD : 0 < D)
    (hfeas : IsFeasibleP2 C D (combineCoords x yq) δ₀)
    (hmax : IsP4Maximizer C D yq x y' δ') :
    minMaxGObj x yq ≤ δ' ∧ δ' ≤ minMaxGObj x y' ∧ minMaxGObj x yq ≤ minMaxGObj x y' ∧
      IsFeasibleP2 C D (combineCoords x y') (minMaxGObj x y') := by
  have hmax' := (isP4Maximizer_iff C D yq x y' δ').mp hmax
  have hself := isFeasibleP4_self_min_gObj hfeas
  have h1 : minMaxGObj x yq ≤ δ' := by
    simpa only [minMaxGObj_def] using hmax'.2 yq (minMaxGObj x yq) hself
  rw [isFeasibleP2_iff, xCoord_combineCoords, yCoord_combineCoords] at hfeas
  have hhx : 0 < g1Quad x := by rw [g1Quad_eq_sampleVariance]; exact hfeas.1
  have hne : ∀ k l : Fin N, k ≠ l → combineCoords x yq k ≠ combineCoords x yq l :=
    fun k l hkl hEq ↦ by
      have hd := hfeas.2.2.2.2.2 k l hkl
      rw [hEq, sub_self, norm_zero] at hd
      linarith
  have hp2 := hmax'.1.to_isFeasibleP2 hhx hne
  have hmin := isFeasibleP2_combineCoords_minMaxGObj hp2
  exact ⟨h1, hmin.2, h1.trans hmin.2, hmin.1⟩

/-- Canonical choice of a global maximizer `(xStar, δStar)` of subproblem (P3). -/
noncomputable def p3Step {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (xp y : Fin N → ℝ) : (Fin N → ℝ) × ℝ := by
  classical
  exact if h : ∃ xStar δStar, IsP3Maximizer C D xp y xStar δStar then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (xp, minMaxGObj xp y)

/-- Canonical choice of a global maximizer `(yStar, δStar)` of subproblem (P4). -/
noncomputable def p4Step {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (yq x : Fin N → ℝ) : (Fin N → ℝ) × ℝ := by
  classical
  exact if h : ∃ yStar δStar, IsP4Maximizer C D yq x yStar δStar then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (yq, minMaxGObj x yq)

theorem p3Step_spec {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    {D δ₀ : ℝ} {xp y : Fin N → ℝ} (hfeas : IsFeasibleP2 C D (combineCoords xp y) δ₀) :
    IsP3Maximizer C D xp y (p3Step C D xp y).1 (p3Step C D xp y).2 := by
  classical
  obtain ⟨xStar, δStar, hmax, _⟩ := exists_isP3Maximizer_of_isFeasibleP2 hC hfeas
  have hex : ∃ x δ, IsP3Maximizer C D xp y x δ := ⟨xStar, δStar, hmax⟩
  simp only [p3Step, hex, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec hex)

theorem p4Step_spec {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    {D δ₀ : ℝ} {yq x : Fin N → ℝ} (hfeas : IsFeasibleP2 C D (combineCoords x yq) δ₀) :
    IsP4Maximizer C D yq x (p4Step C D yq x).1 (p4Step C D yq x).2 := by
  classical
  obtain ⟨yStar, δStar, hmax, _⟩ := exists_isP4Maximizer_of_isFeasibleP2 hC hfeas
  have hex : ∃ y δ, IsP4Maximizer C D yq x y δ := ⟨yStar, δStar, hmax⟩
  simp only [p4Step, hex, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec hex)

theorem p3Step_improvement {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    {D δ₀ : ℝ} (hD : 0 < D) {xp y : Fin N → ℝ}
    (hfeas : IsFeasibleP2 C D (combineCoords xp y) δ₀) :
    minMaxGObj xp y ≤ (p3Step C D xp y).2 ∧
      (p3Step C D xp y).2 ≤ minMaxGObj (p3Step C D xp y).1 y ∧
      minMaxGObj xp y ≤ minMaxGObj (p3Step C D xp y).1 y ∧
      IsFeasibleP2 C D (combineCoords (p3Step C D xp y).1 y)
        (minMaxGObj (p3Step C D xp y).1 y) :=
  isP3Maximizer_improvement hD hfeas (p3Step_spec hC hfeas)

theorem p4Step_improvement {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    {D δ₀ : ℝ} (hD : 0 < D) {yq x : Fin N → ℝ}
    (hfeas : IsFeasibleP2 C D (combineCoords x yq) δ₀) :
    minMaxGObj x yq ≤ (p4Step C D yq x).2 ∧
      (p4Step C D yq x).2 ≤ minMaxGObj x (p4Step C D yq x).1 ∧
      minMaxGObj x yq ≤ minMaxGObj x (p4Step C D yq x).1 ∧
      IsFeasibleP2 C D (combineCoords x (p4Step C D yq x).1)
        (minMaxGObj x (p4Step C D yq x).1) :=
  isP4Maximizer_improvement hD hfeas (p4Step_spec hC hfeas)

/-! ### Algorithm 1 Bounded Loops, Invariants, and Finite Termination -/

/-- State carried by the inner SCA while-loops (lines 4–7 and 9–12 of Algorithm 1). -/
@[ext]
structure Alg1InnerState (N : ℕ) where
  /-- Current 1D antenna positioning vector iterate. -/
  vec : Fin N → ℝ
  /-- Current epigraph lower bound `δ`. -/
  delta : ℝ
  /-- Number of inner SCA steps executed. -/
  iters : ℕ
  /-- Whether the inner threshold stopping criterion has been met. -/
  converged : Bool

/-- State carried by the outer alternating loop of Algorithm 1 (lines 3–15). -/
@[ext]
structure Alg1State (N : ℕ) where
  /-- Current horizontal antenna positioning vector `x`. -/
  x : Fin N → ℝ
  /-- Current vertical antenna positioning vector `y`. -/
  y : Fin N → ℝ
  /-- Current min-max conditional variance objective `δ`. -/
  delta : ℝ
  /-- Number of outer alternating cycles executed. -/
  outerIters : ℕ
  /-- Cumulative number of inner SCA subproblem solves. -/
  subproblems : ℕ
  /-- Whether all inner and outer stopping criteria have been met. -/
  converged : Bool

/-- Inner while-loop optimizing `x` via (P3) until the objective increment is `≤ εx` or `fuel`
steps elapse (lines 4–7 of Algorithm 1). -/
noncomputable def runInnerP3 {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D εx : ℝ)
    (y : Fin N → ℝ) : ℕ → Alg1InnerState N → Alg1InnerState N
  | 0, s => { s with converged := false }
  | fuel + 1, s =>
      let next := p3Step C D s.vec y
      if next.2 - s.delta ≤ εx then
        { vec := next.1, delta := next.2, iters := s.iters + 1, converged := true }
      else
        runInnerP3 C D εx y fuel
          { vec := next.1, delta := next.2, iters := s.iters + 1, converged := false }

/-- Inner while-loop optimizing `y` via (P4) until the objective increment is `≤ εy` or `fuel`
steps elapse (lines 9–12 of Algorithm 1). -/
noncomputable def runInnerP4 {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D εy : ℝ)
    (x : Fin N → ℝ) : ℕ → Alg1InnerState N → Alg1InnerState N
  | 0, s => { s with converged := false }
  | fuel + 1, s =>
      let next := p4Step C D s.vec x
      if next.2 - s.delta ≤ εy then
        { vec := next.1, delta := next.2, iters := s.iters + 1, converged := true }
      else
        runInnerP4 C D εy x fuel
          { vec := next.1, delta := next.2, iters := s.iters + 1, converged := false }

/-- Full alternating optimization procedure (Algorithm 1, `manuscript.tex:389-414`). -/
noncomputable def runAlg1 {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2)))
    (D ε εx εy : ℝ) (fx fy : ℕ) : ℕ → Alg1State N → Alg1State N
  | 0, s => { s with converged := false }
  | fuel + 1, s =>
      let rx := runInnerP3 C D εx s.y fx
        { vec := s.x, delta := s.delta, iters := 0, converged := false }
      let ry := runInnerP4 C D εy rx.vec fy
        { vec := s.y, delta := rx.delta, iters := 0, converged := false }
      let δNew := minMaxGObj rx.vec ry.vec
      let sub := s.subproblems + rx.iters + ry.iters
      if δNew - s.delta ≤ ε then
        { x := rx.vec, y := ry.vec, delta := δNew, outerIters := s.outerIters + 1,
          subproblems := sub, converged := rx.converged && ry.converged }
      else
        runAlg1 C D ε εx εy fx fy fuel
          { x := rx.vec, y := ry.vec, delta := δNew, outerIters := s.outerIters + 1,
            subproblems := sub, converged := false }

theorem runInnerP3_invariant {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    {D εx : ℝ} (hD : 0 < D) (y : Fin N → ℝ) :
    ∀ (fuel : ℕ) (s : Alg1InnerState N),
      IsFeasibleP2 C D (combineCoords s.vec y) (minMaxGObj s.vec y) →
      s.delta ≤ minMaxGObj s.vec y →
      let res := runInnerP3 C D εx y fuel s
      IsFeasibleP2 C D (combineCoords res.vec y) (minMaxGObj res.vec y) ∧
        minMaxGObj s.vec y ≤ minMaxGObj res.vec y ∧
        s.delta ≤ res.delta ∧ res.delta ≤ minMaxGObj res.vec y ∧
        res.iters ≤ s.iters + fuel ∧
        (res.converged = false → s.delta + (fuel : ℝ) * εx ≤ res.delta) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s hfeas hsδ
      refine ⟨hfeas, le_rfl, le_rfl, hsδ, by simp [runInnerP3], fun _ ↦ ?_⟩
      simp only [runInnerP3, Nat.cast_zero, zero_mul, add_zero, le_rfl]
  | succ k ih =>
      intro s hfeas hsδ
      dsimp only [runInnerP3]
      have himp := p3Step_improvement hC hD hfeas
      by_cases hstop : (p3Step C D s.vec y).2 - s.delta ≤ εx
      · simp only [hstop, ↓reduceIte]
        refine ⟨himp.2.2.2, himp.2.2.1, hsδ.trans himp.1, himp.2.1, by omega, fun hf ↦ ?_⟩
        exact absurd hf (by decide)
      · simp only [hstop, ↓reduceIte]
        have hgap : εx < (p3Step C D s.vec y).2 - s.delta := not_le.mp hstop
        let s' : Alg1InnerState N :=
          { vec := (p3Step C D s.vec y).1, delta := (p3Step C D s.vec y).2,
            iters := s.iters + 1, converged := false }
        obtain ⟨hf', hmon', hδ1, hδ2, hit, hconv⟩ := ih s' himp.2.2.2 himp.2.1
        dsimp only [s'] at hit
        refine ⟨hf', himp.2.2.1.trans hmon', (hsδ.trans himp.1).trans hδ1, hδ2, by omega,
          fun hf ↦ ?_⟩
        have hstep := hconv hf
        push_cast
        linarith [show (k : ℝ) * εx + εx = ((k : ℝ) + 1) * εx by ring]

theorem runInnerP4_invariant {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    {D εy : ℝ} (hD : 0 < D) (x : Fin N → ℝ) :
    ∀ (fuel : ℕ) (s : Alg1InnerState N),
      IsFeasibleP2 C D (combineCoords x s.vec) (minMaxGObj x s.vec) →
      s.delta ≤ minMaxGObj x s.vec →
      let res := runInnerP4 C D εy x fuel s
      IsFeasibleP2 C D (combineCoords x res.vec) (minMaxGObj x res.vec) ∧
        minMaxGObj x s.vec ≤ minMaxGObj x res.vec ∧
        s.delta ≤ res.delta ∧ res.delta ≤ minMaxGObj x res.vec ∧
        res.iters ≤ s.iters + fuel ∧
        (res.converged = false → s.delta + (fuel : ℝ) * εy ≤ res.delta) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s hfeas hsδ
      refine ⟨hfeas, le_rfl, le_rfl, hsδ, by simp [runInnerP4], fun _ ↦ ?_⟩
      simp only [runInnerP4, Nat.cast_zero, zero_mul, add_zero, le_rfl]
  | succ k ih =>
      intro s hfeas hsδ
      dsimp only [runInnerP4]
      have himp := p4Step_improvement hC hD hfeas
      by_cases hstop : (p4Step C D s.vec x).2 - s.delta ≤ εy
      · simp only [hstop, ↓reduceIte]
        refine ⟨himp.2.2.2, himp.2.2.1, hsδ.trans himp.1, himp.2.1, by omega, fun hf ↦ ?_⟩
        exact absurd hf (by decide)
      · simp only [hstop, ↓reduceIte]
        have hgap : εy < (p4Step C D s.vec x).2 - s.delta := not_le.mp hstop
        let s' : Alg1InnerState N :=
          { vec := (p4Step C D s.vec x).1, delta := (p4Step C D s.vec x).2,
            iters := s.iters + 1, converged := false }
        obtain ⟨hf', hmon', hδ1, hδ2, hit, hconv⟩ := ih s' himp.2.2.2 himp.2.1
        dsimp only [s'] at hit
        refine ⟨hf', himp.2.2.1.trans hmon', (hsδ.trans himp.1).trans hδ1, hδ2, by omega,
          fun hf ↦ ?_⟩
        have hstep := hconv hf
        push_cast
        linarith [show (k : ℝ) * εy + εy = ((k : ℝ) + 1) * εy by ring]

theorem runInnerP3_terminates {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    {cCir : EuclideanSpace ℝ (Fin 2)} {ACir D εx : ℝ} (hACir : 0 ≤ ACir)
    (hCir : C ⊆ Metric.closedBall cCir ACir) (hD : 0 < D)
    {y : Fin N → ℝ} {fuel : ℕ} {s : Alg1InnerState N} (hs0 : 0 ≤ s.delta)
    (hfuel : ACir ^ 2 / 2 < (fuel : ℝ) * εx)
    (hfeas : IsFeasibleP2 C D (combineCoords s.vec y) (minMaxGObj s.vec y))
    (hsδ : s.delta ≤ minMaxGObj s.vec y) :
    (runInnerP3 C D εx y fuel s).converged = true ∧
      (runInnerP3 C D εx y fuel s).iters ≤ s.iters + fuel := by
  obtain ⟨hf, _, _, hδ2, hit, hconv⟩ := runInnerP3_invariant hC hD y fuel s hfeas hsδ
  refine ⟨?_, hit⟩
  by_contra hfalse
  have hf' : (runInnerP3 C D εx y fuel s).converged = false := Bool.eq_false_iff.mpr hfalse
  have hup := delta_le_of_isFeasibleP2_subset_closedBall hACir hCir hf
  linarith [hconv hf']

theorem runInnerP4_terminates {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    {cCir : EuclideanSpace ℝ (Fin 2)} {ACir D εy : ℝ} (hACir : 0 ≤ ACir)
    (hCir : C ⊆ Metric.closedBall cCir ACir) (hD : 0 < D)
    {x : Fin N → ℝ} {fuel : ℕ} {s : Alg1InnerState N} (hs0 : 0 ≤ s.delta)
    (hfuel : ACir ^ 2 / 2 < (fuel : ℝ) * εy)
    (hfeas : IsFeasibleP2 C D (combineCoords x s.vec) (minMaxGObj x s.vec))
    (hsδ : s.delta ≤ minMaxGObj x s.vec) :
    (runInnerP4 C D εy x fuel s).converged = true ∧
      (runInnerP4 C D εy x fuel s).iters ≤ s.iters + fuel := by
  obtain ⟨hf, _, _, hδ2, hit, hconv⟩ := runInnerP4_invariant hC hD x fuel s hfeas hsδ
  refine ⟨?_, hit⟩
  by_contra hfalse
  have hf' : (runInnerP4 C D εy x fuel s).converged = false := Bool.eq_false_iff.mpr hfalse
  have hup := delta_le_of_isFeasibleP2_subset_closedBall hACir hCir hf
  linarith [hconv hf']

theorem runAlg1_invariant {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    {cCir : EuclideanSpace ℝ (Fin 2)} {ACir D ε εx εy : ℝ} (hACir : 0 ≤ ACir)
    (hCir : C ⊆ Metric.closedBall cCir ACir) (hD : 0 < D) {fx fy : ℕ}
    (hfx : ACir ^ 2 / 2 < (fx : ℝ) * εx) (hfy : ACir ^ 2 / 2 < (fy : ℝ) * εy) :
    ∀ (fuel : ℕ) (s : Alg1State N),
      0 ≤ s.delta →
      IsFeasibleP2 C D (combineCoords s.x s.y) (minMaxGObj s.x s.y) →
      s.delta ≤ minMaxGObj s.x s.y →
      let res := runAlg1 C D ε εx εy fx fy fuel s
      IsFeasibleP2 C D (combineCoords res.x res.y) (minMaxGObj res.x res.y) ∧
        minMaxGObj s.x s.y ≤ minMaxGObj res.x res.y ∧
        s.delta ≤ res.delta ∧ res.delta ≤ minMaxGObj res.x res.y ∧
        res.outerIters ≤ s.outerIters + fuel ∧
        res.subproblems ≤ s.subproblems + (fx + fy) * fuel ∧
        (res.converged = false → s.delta + (fuel : ℝ) * ε ≤ res.delta) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s _ hfeas hsδ
      refine ⟨hfeas, le_rfl, le_rfl, hsδ, by simp [runAlg1], by simp [runAlg1], fun _ ↦ ?_⟩
      simp only [runAlg1, Nat.cast_zero, zero_mul, add_zero, le_rfl]
  | succ k ih =>
      intro s hs0 hfeas hsδ
      dsimp only [runAlg1]
      set rx := runInnerP3 C D εx s.y fx
        { vec := s.x, delta := s.delta, iters := 0, converged := false }
      set ry := runInnerP4 C D εy rx.vec fy
        { vec := s.y, delta := rx.delta, iters := 0, converged := false }
      obtain ⟨hfx_p2, hrx_mon, hrx_d1, hrx_d2, hrx_it, _⟩ :=
        runInnerP3_invariant hC hD s.y fx
          { vec := s.x, delta := s.delta, iters := 0, converged := false } hfeas hsδ
      obtain ⟨hrx_conv, _⟩ :=
        runInnerP3_terminates hC hACir hCir hD
          (s := { vec := s.x, delta := s.delta, iters := 0, converged := false }) hs0 hfx
          hfeas hsδ
      obtain ⟨hfy_p2, hry_mon, hry_d1, hry_d2, hry_it, _⟩ :=
        runInnerP4_invariant hC hD rx.vec fy
          { vec := s.y, delta := rx.delta, iters := 0, converged := false } hfx_p2 hrx_d2
      obtain ⟨hry_conv, _⟩ :=
        runInnerP4_terminates hC hACir hCir hD
          (s := { vec := s.y, delta := rx.delta, iters := 0, converged := false })
          (hs0.trans hrx_d1) hfy hfx_p2 hrx_d2
      have hsub_le : s.subproblems + rx.iters + ry.iters ≤ s.subproblems + (fx + fy) := by
        have hrx' : rx.iters ≤ 0 + fx := hrx_it
        have hry' : ry.iters ≤ 0 + fy := hry_it
        omega
      by_cases hstop : minMaxGObj rx.vec ry.vec - s.delta ≤ ε
      · simp only [hstop, ↓reduceIte]
        have hδ_le : s.delta ≤ minMaxGObj rx.vec ry.vec :=
          (hrx_d1.trans hry_d1).trans hry_d2
        refine ⟨hfy_p2, hrx_mon.trans hry_mon, hδ_le, le_rfl, by omega, ?_, fun hf ↦ ?_⟩
        · exact hsub_le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _)
        · have hrx_c : rx.converged = true := hrx_conv
          have hry_c : ry.converged = true := hry_conv
          rw [hrx_c, hry_c] at hf
          exact absurd hf (by decide)
      · simp only [hstop, ↓reduceIte]
        have hgap : ε < minMaxGObj rx.vec ry.vec - s.delta := not_le.mp hstop
        let s' : Alg1State N :=
          { x := rx.vec, y := ry.vec, delta := minMaxGObj rx.vec ry.vec,
            outerIters := s.outerIters + 1, subproblems := s.subproblems + rx.iters + ry.iters,
            converged := false }
        obtain ⟨hf', hmon', hδ1, hδ2, hout, hsub', hconv⟩ :=
          ih s' (minMaxGObj_nonneg _ _) hfy_p2 le_rfl
        dsimp only [s'] at hout hsub'
        refine ⟨hf', (hrx_mon.trans hry_mon).trans hmon',
          ((hrx_d1.trans hry_d1).trans hry_d2).trans hδ1, hδ2, by omega, ?_, fun hf ↦ ?_⟩
        · exact hsub'.trans (by
            have hmul : (fx + fy) + (fx + fy) * k = (fx + fy) * (k + 1) := by ring
            omega)
        · have hstep := hconv hf
          push_cast
          linarith [show (k : ℝ) * ε + ε = ((k : ℝ) + 1) * ε by ring]

/-- Finite termination and exact subproblem solve bound `(Ix + Iy) * I` for Algorithm 1 on any
compact 2D region `C ⊆ Metric.closedBall cCir ACir` whenever `fx, fy, fo` exceed the floor bounds
of `(ACir ^ 2 / 2) / ε_x`, `(ACir ^ 2 / 2) / ε_y`, `(ACir ^ 2 / 2) / ε`. -/
theorem runAlg1_terminates {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    {cCir : EuclideanSpace ℝ (Fin 2)} {ACir D ε εx εy δ₀ : ℝ} (hACir : 0 ≤ ACir)
    (hCir : C ⊆ Metric.closedBall cCir ACir) (hD : 0 < D) {fx fy fo : ℕ}
    (hfx : ACir ^ 2 / 2 < (fx : ℝ) * εx) (hfy : ACir ^ 2 / 2 < (fy : ℝ) * εy)
    (hfo : ACir ^ 2 / 2 < (fo : ℝ) * ε)
    {x0 y0 : Fin N → ℝ} (hfeas0 : IsFeasibleP2 C D (combineCoords x0 y0) δ₀) :
    let init : Alg1State N :=
      { x := x0, y := y0, delta := 0, outerIters := 0, subproblems := 0, converged := false }
    let res := runAlg1 C D ε εx εy fx fy fo init
    res.converged = true ∧
      IsFeasibleP2 C D (combineCoords res.x res.y) (minMaxGObj res.x res.y) ∧
      minMaxGObj x0 y0 ≤ minMaxGObj res.x res.y ∧
      res.outerIters ≤ fo ∧
      res.subproblems ≤ (fx + fy) * fo := by
  have hm0 := isFeasibleP2_combineCoords_minMaxGObj hfeas0
  let init : Alg1State N :=
    { x := x0, y := y0, delta := 0, outerIters := 0, subproblems := 0, converged := false }
  obtain ⟨hf, hmon, _, hδ_ub, hout, hsub, hconv⟩ :=
    runAlg1_invariant hC hACir hCir hD hfx hfy fo init le_rfl hm0.1
      (minMaxGObj_nonneg x0 y0)
  have hconv_true : (runAlg1 C D ε εx εy fx fy fo init).converged = true := by
    by_contra hfalse
    have hf' : (runAlg1 C D ε εx εy fx fy fo init).converged = false :=
      Bool.eq_false_iff.mpr hfalse
    have hup := delta_le_of_isFeasibleP2_subset_closedBall hACir hCir hf
    linarith [hconv hf']
  exact ⟨hconv_true, hf, hmon, by simpa [init] using hout, by simpa [init] using hsub⟩

/-- Sufficient floor-plus-one fuel bound guaranteeing `ACir ^ 2 / 2 < (fuel : ℝ) * eps`. -/
theorem floor_fuel_suffices (ACir : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ACir ^ 2 / 2 < ((Nat.floor ((ACir ^ 2 / 2) / eps) + 1 : ℕ) : ℝ) * eps := by
  have h1 : (ACir ^ 2 / 2) / eps < ((Nat.floor ((ACir ^ 2 / 2) / eps) + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  exact (div_lt_iff₀ heps).mp h1

/-! ### Infinite-Horizon Monotone Convergence -/

/-- Infinite-horizon (P3) iterate sequence with fixed `y`. -/
noncomputable def p3IterSeq {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (y x0 : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => x0
  | p + 1 => (p3Step C D (p3IterSeq C D y x0 p) y).1

/-- Infinite-horizon (P4) iterate sequence with fixed `x`. -/
noncomputable def p4IterSeq {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
    (x y0 : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => y0
  | q + 1 => (p4Step C D (p4IterSeq C D x y0 q) x).1

/-- One outer cycle of Algorithm 1 (inner (P3) loop followed by inner (P4) loop). -/
noncomputable def alg1OuterStep {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2)))
    (D εx εy : ℝ) (fx fy : ℕ) (p : (Fin N → ℝ) × (Fin N → ℝ)) :
    (Fin N → ℝ) × (Fin N → ℝ) :=
  let rx := runInnerP3 C D εx p.2 fx
    { vec := p.1, delta := minMaxGObj p.1 p.2, iters := 0, converged := false }
  let ry := runInnerP4 C D εy rx.vec fy
    { vec := p.2, delta := rx.delta, iters := 0, converged := false }
  (rx.vec, ry.vec)

/-- Infinite-horizon sequence of outer Algorithm 1 iterates `(x^{(k)}, y^{(k)})`. -/
noncomputable def alg1OuterSeq {N : ℕ} (C : Set (EuclideanSpace ℝ (Fin 2)))
    (D εx εy : ℝ) (fx fy : ℕ) (x0 y0 : Fin N → ℝ) : ℕ → (Fin N → ℝ) × (Fin N → ℝ)
  | 0 => (x0, y0)
  | k + 1 => alg1OuterStep C D εx εy fx fy (alg1OuterSeq C D εx εy fx fy x0 y0 k)

theorem tendsto_minMaxGObj_p3IterSeq {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    {cCir : EuclideanSpace ℝ (Fin 2)} {ACir D δ₀ : ℝ} (hACir : 0 ≤ ACir)
    (hCir : C ⊆ Metric.closedBall cCir ACir) (hD : 0 < D)
    {x0 y : Fin N → ℝ} (hfeas0 : IsFeasibleP2 C D (combineCoords x0 y) δ₀) :
    let val : ℕ → ℝ := fun p ↦ minMaxGObj (p3IterSeq C D y x0 p) y
    Monotone val ∧
      (∀ p, IsFeasibleP2 C D (combineCoords (p3IterSeq C D y x0 p) y) (val p)) ∧
      (∀ p, val p ≤ ACir ^ 2 / 2) ∧
      ∃ L : ℝ, L ≤ ACir ^ 2 / 2 ∧ Tendsto val atTop (𝓝 L) := by
  have hm0 := (isFeasibleP2_combineCoords_minMaxGObj hfeas0).1
  have hstep : ∀ p, IsFeasibleP2 C D (combineCoords (p3IterSeq C D y x0 p) y)
      (minMaxGObj (p3IterSeq C D y x0 p) y) ∧
      minMaxGObj (p3IterSeq C D y x0 p) y ≤ minMaxGObj (p3IterSeq C D y x0 (p + 1)) y := by
    intro p
    induction p with
    | zero => exact ⟨hm0, (p3Step_improvement hC hD hm0).2.2.1⟩
    | succ k ih =>
        have hf' := (p3Step_improvement hC hD ih.1).2.2.2
        exact ⟨hf', (p3Step_improvement hC hD hf').2.2.1⟩
  have hmono : Monotone (fun p ↦ minMaxGObj (p3IterSeq C D y x0 p) y) :=
    monotone_nat_of_le_succ fun p ↦ (hstep p).2
  have hup : ∀ p, minMaxGObj (p3IterSeq C D y x0 p) y ≤ ACir ^ 2 / 2 := fun p ↦
    delta_le_of_isFeasibleP2_subset_closedBall hACir hCir (hstep p).1
  have hbdd : BddAbove (Set.range fun p ↦ minMaxGObj (p3IterSeq C D y x0 p) y) :=
    ⟨ACir ^ 2 / 2, by rintro _ ⟨p, rfl⟩; exact hup p⟩
  exact ⟨hmono, fun p ↦ (hstep p).1, hup, ⨆ p, minMaxGObj (p3IterSeq C D y x0 p) y,
    ciSup_le hup, tendsto_atTop_ciSup hmono hbdd⟩

theorem tendsto_minMaxGObj_p4IterSeq {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    {cCir : EuclideanSpace ℝ (Fin 2)} {ACir D δ₀ : ℝ} (hACir : 0 ≤ ACir)
    (hCir : C ⊆ Metric.closedBall cCir ACir) (hD : 0 < D)
    {x y0 : Fin N → ℝ} (hfeas0 : IsFeasibleP2 C D (combineCoords x y0) δ₀) :
    let val : ℕ → ℝ := fun q ↦ minMaxGObj x (p4IterSeq C D x y0 q)
    Monotone val ∧
      (∀ q, IsFeasibleP2 C D (combineCoords x (p4IterSeq C D x y0 q)) (val q)) ∧
      (∀ q, val q ≤ ACir ^ 2 / 2) ∧
      ∃ L : ℝ, L ≤ ACir ^ 2 / 2 ∧ Tendsto val atTop (𝓝 L) := by
  have hm0 := (isFeasibleP2_combineCoords_minMaxGObj hfeas0).1
  have hstep : ∀ q, IsFeasibleP2 C D (combineCoords x (p4IterSeq C D x y0 q))
      (minMaxGObj x (p4IterSeq C D x y0 q)) ∧
      minMaxGObj x (p4IterSeq C D x y0 q) ≤ minMaxGObj x (p4IterSeq C D x y0 (q + 1)) := by
    intro q
    induction q with
    | zero => exact ⟨hm0, (p4Step_improvement hC hD hm0).2.2.1⟩
    | succ k ih =>
        have hf' := (p4Step_improvement hC hD ih.1).2.2.2
        exact ⟨hf', (p4Step_improvement hC hD hf').2.2.1⟩
  have hmono : Monotone (fun q ↦ minMaxGObj x (p4IterSeq C D x y0 q)) :=
    monotone_nat_of_le_succ fun q ↦ (hstep q).2
  have hup : ∀ q, minMaxGObj x (p4IterSeq C D x y0 q) ≤ ACir ^ 2 / 2 := fun q ↦
    delta_le_of_isFeasibleP2_subset_closedBall hACir hCir (hstep q).1
  have hbdd : BddAbove (Set.range fun q ↦ minMaxGObj x (p4IterSeq C D x y0 q)) :=
    ⟨ACir ^ 2 / 2, by rintro _ ⟨q, rfl⟩; exact hup q⟩
  exact ⟨hmono, fun q ↦ (hstep q).1, hup, ⨆ q, minMaxGObj x (p4IterSeq C D x y0 q),
    ciSup_le hup, tendsto_atTop_ciSup hmono hbdd⟩

/-- Infinite-horizon convergence of Algorithm 1's outer objective sequence `{min(G(x,y), G(y,x))}`
to a limit `L ≤ ACir ^ 2 / 2` on any compact 2D region `C ⊆ Metric.closedBall cCir ACir`. -/
theorem tendsto_minMaxGObj_alg1OuterSeq {N : ℕ} {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsCompact C) {cCir : EuclideanSpace ℝ (Fin 2)} {ACir D εx εy δ₀ : ℝ}
    (hACir : 0 ≤ ACir) (hCir : C ⊆ Metric.closedBall cCir ACir) (hD : 0 < D)
    (fx fy : ℕ) {x0 y0 : Fin N → ℝ} (hfeas0 : IsFeasibleP2 C D (combineCoords x0 y0) δ₀) :
    let val : ℕ → ℝ := fun k ↦
      minMaxGObj (alg1OuterSeq C D εx εy fx fy x0 y0 k).1
        (alg1OuterSeq C D εx εy fx fy x0 y0 k).2
    Monotone val ∧
      (∀ k, IsFeasibleP2 C D (combineCoords (alg1OuterSeq C D εx εy fx fy x0 y0 k).1
        (alg1OuterSeq C D εx εy fx fy x0 y0 k).2) (val k)) ∧
      (∀ k, val k ≤ ACir ^ 2 / 2) ∧
      ∃ L : ℝ, L ≤ ACir ^ 2 / 2 ∧ Tendsto val atTop (𝓝 L) := by
  have hm0 := (isFeasibleP2_combineCoords_minMaxGObj hfeas0).1
  have hstep_pair : ∀ x y : Fin N → ℝ, IsFeasibleP2 C D (combineCoords x y) (minMaxGObj x y) →
      let q := alg1OuterStep C D εx εy fx fy (x, y)
      IsFeasibleP2 C D (combineCoords q.1 q.2) (minMaxGObj q.1 q.2) ∧
        minMaxGObj x y ≤ minMaxGObj q.1 q.2 := by
    intro x y hxy
    dsimp only [alg1OuterStep]
    obtain ⟨hfx_p2, hrx_mon, _, hrx_d2, _, _⟩ := runInnerP3_invariant hC hD y fx
      { vec := x, delta := minMaxGObj x y, iters := 0, converged := false } hxy le_rfl
    obtain ⟨hfy_p2, hry_mon, _, _, _, _⟩ := runInnerP4_invariant hC hD _ fy
      { vec := y, delta := _, iters := 0, converged := false } hfx_p2 hrx_d2
    exact ⟨hfy_p2, hrx_mon.trans hry_mon⟩
  have hseq : ∀ k, IsFeasibleP2 C D (combineCoords (alg1OuterSeq C D εx εy fx fy x0 y0 k).1
      (alg1OuterSeq C D εx εy fx fy x0 y0 k).2)
      (minMaxGObj (alg1OuterSeq C D εx εy fx fy x0 y0 k).1
        (alg1OuterSeq C D εx εy fx fy x0 y0 k).2) ∧
      minMaxGObj (alg1OuterSeq C D εx εy fx fy x0 y0 k).1
        (alg1OuterSeq C D εx εy fx fy x0 y0 k).2 ≤
      minMaxGObj (alg1OuterSeq C D εx εy fx fy x0 y0 (k + 1)).1
        (alg1OuterSeq C D εx εy fx fy x0 y0 (k + 1)).2 := by
    intro k
    induction k with
    | zero => exact ⟨hm0, (hstep_pair x0 y0 hm0).2⟩
    | succ m ih =>
        have hf' := (hstep_pair _ _ ih.1).1
        exact ⟨hf', (hstep_pair _ _ hf').2⟩
  have hmono : Monotone (fun k ↦
      minMaxGObj (alg1OuterSeq C D εx εy fx fy x0 y0 k).1
        (alg1OuterSeq C D εx εy fx fy x0 y0 k).2) :=
    monotone_nat_of_le_succ fun k ↦ (hseq k).2
  have hup : ∀ k,
      minMaxGObj (alg1OuterSeq C D εx εy fx fy x0 y0 k).1
        (alg1OuterSeq C D εx εy fx fy x0 y0 k).2 ≤ ACir ^ 2 / 2 := fun k ↦
    delta_le_of_isFeasibleP2_subset_closedBall hACir hCir (hseq k).1
  have hbdd : BddAbove (Set.range fun k ↦
      minMaxGObj (alg1OuterSeq C D εx εy fx fy x0 y0 k).1
        (alg1OuterSeq C D εx εy fx fy x0 y0 k).2) :=
    ⟨ACir ^ 2 / 2, by rintro _ ⟨k, rfl⟩; exact hup k⟩
  exact ⟨hmono, fun k ↦ (hseq k).1, hup, ⨆ k, _, ciSup_le hup, tendsto_atTop_ciSup hmono hbdd⟩

private lemma norm_ge_of_sq_fin2 {D : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hsq : D ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2) : D ≤ ‖u‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u) ?_
  rwa [norm_sq_euclideanSpace_fin2]

private lemma sampleCovariance_fin3 (x y : Fin 3 → ℝ) :
    sampleCovariance x y =
      ((x 0 - x 1) * (y 0 - y 1) + (x 1 - x 2) * (y 1 - y 2) +
        (x 2 - x 0) * (y 2 - y 0)) / 9 := by
  rw [sampleCovariance_eq_mean_mul_sub_mul, sampleMean_apply, sampleMean_apply, Fintype.card_fin,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num; ring

private lemma sampleVariance_fin3 (x : Fin 3 → ℝ) :
    sampleVariance x = ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) / 9 := by
  rw [← sampleCovariance_self, sampleCovariance_fin3]; ring

/-- Joint non-vacuity witness for `runAlg1_terminates` on `circularRegion 1` with `N = 3`,
`D = 1 / 2`, and nontrivial tolerances `ε = εx = εy = 1 / 10 < ACir ^ 2 / 2` requiring
`Ix = Iy = I = 6 ≥ 3`. -/
theorem exists_runAlg1_terminates_witness :
    ∃ (N : ℕ) (C : Set (EuclideanSpace ℝ (Fin 2))) (cCir : EuclideanSpace ℝ (Fin 2))
      (ACir D ε εx εy δ₀ : ℝ) (Ix Iy I : ℕ) (x0 y0 : Fin N → ℝ),
      3 ≤ N ∧ 3 ≤ Ix ∧ 3 ≤ Iy ∧ 3 ≤ I ∧
      0 < ε ∧ 0 < εx ∧ 0 < εy ∧
      ε < ACir ^ 2 / 2 ∧ εx < ACir ^ 2 / 2 ∧ εy < ACir ^ 2 / 2 ∧
      IsCompact C ∧ 0 ≤ ACir ∧ C ⊆ Metric.closedBall cCir ACir ∧ 0 < D ∧
      ACir ^ 2 / 2 < (Ix : ℝ) * εx ∧ ACir ^ 2 / 2 < (Iy : ℝ) * εy ∧
      ACir ^ 2 / 2 < (I : ℝ) * ε ∧
      IsFeasibleP2 C D (combineCoords x0 y0) δ₀ ∧
      let init : Alg1State N :=
        { x := x0, y := y0, delta := 0, outerIters := 0, subproblems := 0, converged := false }
      let res := runAlg1 C D ε εx εy Ix Iy I init
      res.converged = true ∧
        IsFeasibleP2 C D (combineCoords res.x res.y) (minMaxGObj res.x res.y) ∧
        res.outerIters ≤ I ∧
        res.subproblems ≤ (Ix + Iy) * I ∧
        0 < minMaxGObj res.x res.y := by
  let x0 : Fin 3 → ℝ := ![-1 / 2, 1 / 2, 0]
  let y0 : Fin 3 → ℝ := ![0, 0, 1 / 2]
  have hC : IsCompact (circularRegion 1) := by
    rw [circularRegion_def]
    exact isCompact_closedBall 0 1
  have hCir : circularRegion 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [circularRegion_def]
  have hvx : sampleVariance x0 = 1 / 6 := by
    rw [sampleVariance_fin3]; norm_num [x0]
  have hvy : sampleVariance y0 = 1 / 18 := by
    rw [sampleVariance_fin3]; norm_num [y0]
  have hcov : sampleCovariance x0 y0 = 0 := by
    rw [sampleCovariance_fin3]; norm_num [x0, y0]
  have hcov' : sampleCovariance y0 x0 = 0 := by
    rw [sampleCovariance_comm, hcov]
  have hmin0 : minMaxGObj x0 y0 = 1 / 18 := by
    rw [minMaxGObj_eq_condSampleVar, condSampleVar_def, condSampleVar_def, hvx, hvy, hcov, hcov']
    norm_num
  have hfeas0 : IsFeasibleP2 (circularRegion 1) (1 / 2) (combineCoords x0 y0) (1 / 18) := by
    rw [isFeasibleP2_iff, xCoord_combineCoords, yCoord_combineCoords, condSampleVar_def,
      condSampleVar_def, hvx, hvy, hcov, hcov']
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun n ↦ ?_, fun k l hkl ↦ ?_⟩
    · rw [mem_circularRegion_iff zero_le_one, combineCoords_apply_zero, combineCoords_apply_one]
      fin_cases n <;> norm_num [x0, y0]
    · refine norm_ge_of_sq_fin2 ?_
      change (1 / 2 : ℝ) ^ 2 ≤
        (combineCoords x0 y0 k 0 - combineCoords x0 y0 l 0) ^ 2 +
        (combineCoords x0 y0 k 1 - combineCoords x0 y0 l 1) ^ 2
      simp only [combineCoords_apply_zero, combineCoords_apply_one]
      fin_cases k <;> fin_cases l <;> simp_all [x0, y0] <;> norm_num
  have hD : (0 : ℝ) < 1 / 2 := by norm_num
  have hfuel : (1 : ℝ) ^ 2 / 2 < ((6 : ℕ) : ℝ) * (1 / 10 : ℝ) := by norm_num
  obtain ⟨hconv, hfeas, hmon, hout, hsub⟩ :=
    runAlg1_terminates hC zero_le_one hCir hD hfuel hfuel hfuel hfeas0
  exact ⟨3, circularRegion 1, 0, 1, 1 / 2, 1 / 10, 1 / 10, 1 / 10, 1 / 18, 6, 6, 6, x0, y0,
    by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hC, zero_le_one, hCir, hD,
    hfuel, hfuel, hfuel, hfeas0, hconv, hfeas, hout, hsub, by linarith⟩

/-! ### Verified Section IV-C Monotonicity Counterexamples -/

private lemma euclideanSpace_fin2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma linearSep_fin2_of_sq {D : ℝ} {u v : EuclideanSpace ℝ (Fin 2)}
    (hip : 0 ≤ u 0 * v 0 + u 1 * v 1)
    (hsq : D ^ 2 * (u 0 ^ 2 + u 1 ^ 2) ≤ (u 0 * v 0 + u 1 * v 1) ^ 2) :
    D * ‖u‖ ≤ inner ℝ u v := by
  rw [euclideanSpace_fin2_inner]
  refine le_of_pow_le_pow_left₀ two_ne_zero hip ?_
  rw [mul_pow, norm_sq_euclideanSpace_fin2]
  exact hsq

/-- Initial vertical APV `y = [-10, -5, 10]^T` for the `\eqref{convergence2}` counterexample. -/
def erratumConvergence2_y : Fin 3 → ℝ := ![-10, -5, 10]

/-- Reference horizontal APV `xp = [6, -8, 2]^T` for the `\eqref{convergence2}` counterexample. -/
def erratumConvergence2_xp : Fin 3 → ℝ := ![6, -8, 2]

/-- Unique global maximizer `x* = [10, -10, 366/49]^T` of (P3) in the `\eqref{convergence2}`
counterexample. -/
noncomputable def erratumConvergence2_xStar : Fin 3 → ℝ := ![10, -10, 366 / 49]

theorem erratumConvergence2_feasible_P2 :
    IsFeasibleP2 (squareRegion 20) 1
      (combineCoords erratumConvergence2_xp erratumConvergence2_y)
      (minMaxGObj erratumConvergence2_xp erratumConvergence2_y) := by
  have hvx : sampleVariance erratumConvergence2_xp = 104 / 3 := by
    rw [sampleVariance_fin3]; norm_num [erratumConvergence2_xp]
  have hvy : sampleVariance erratumConvergence2_y = 650 / 9 := by
    rw [sampleVariance_fin3]; norm_num [erratumConvergence2_y]
  have hcov : sampleCovariance erratumConvergence2_xp erratumConvergence2_y = 0 := by
    rw [sampleCovariance_fin3]; norm_num [erratumConvergence2_xp, erratumConvergence2_y]
  have hcov' : sampleCovariance erratumConvergence2_y erratumConvergence2_xp = 0 := by
    rw [sampleCovariance_comm, hcov]
  rw [isFeasibleP2_iff, xCoord_combineCoords, yCoord_combineCoords, minMaxGObj_eq_condSampleVar,
    condSampleVar_def, condSampleVar_def, hvx, hvy, hcov, hcov']
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun n ↦ ?_, fun k l hkl ↦ ?_⟩
  · rw [mem_squareRegion_iff]
    fin_cases n <;>
      [norm_num [erratumConvergence2_xp, erratumConvergence2_y];
       norm_num [erratumConvergence2_xp, erratumConvergence2_y];
       norm_num [erratumConvergence2_xp, erratumConvergence2_y]]
  · refine norm_ge_of_sq_fin2 ?_
    change (1 : ℝ) ^ 2 ≤
      (combineCoords erratumConvergence2_xp erratumConvergence2_y k 0 -
        combineCoords erratumConvergence2_xp erratumConvergence2_y l 0) ^ 2 +
      (combineCoords erratumConvergence2_xp erratumConvergence2_y k 1 -
        combineCoords erratumConvergence2_xp erratumConvergence2_y l 1) ^ 2
    simp only [combineCoords_apply_zero, combineCoords_apply_one]
    fin_cases k <;> fin_cases l <;>
      simp_all [erratumConvergence2_xp, erratumConvergence2_y] <;> norm_num

private lemma erratumConvergence2_grad_identity (x : Fin 3 → ℝ) :
    g1Taylor x erratumConvergence2_xp - g2Ratio x erratumConvergence2_y - 9776 / 147 =
      (104 / 21) * (x 0 - 10) - (104 / 21) * (x 1 + 10) -
        (1 / 234) * ((-5) * x 0 - 2 * x 1 + 7 * x 2 - 156 / 7) ^ 2 := by
  rw [g1Taylor_def, g2Ratio_def, dotProduct_centeringBMatrix_mulVec,
    dotProduct_centeringBMatrix_mulVec, g1Quad_eq_sampleVariance, g1Quad_eq_sampleVariance,
    sampleCovariance_fin3, sampleCovariance_fin3, sampleVariance_fin3, sampleVariance_fin3]
  norm_num [erratumConvergence2_xp, erratumConvergence2_y]; ring

theorem erratumConvergence2_isP3Maximizer :
    IsP3Maximizer (squareRegion 20) 1 erratumConvergence2_xp erratumConvergence2_y
      erratumConvergence2_xStar (9776 / 147) := by
  have hfeas : IsFeasibleP3 (squareRegion 20) 1 erratumConvergence2_xp erratumConvergence2_y
      erratumConvergence2_xStar (9776 / 147) := by
    have ht : g1Taylor erratumConvergence2_xStar erratumConvergence2_xp = 10088 / 147 := by
      rw [g1Taylor_def, dotProduct_centeringBMatrix_mulVec, g1Quad_eq_sampleVariance,
        sampleCovariance_fin3, sampleVariance_fin3]
      norm_num [erratumConvergence2_xp, erratumConvergence2_xStar]
    have hgy : g1Quad erratumConvergence2_y = 650 / 9 := by
      rw [g1Quad_eq_sampleVariance, sampleVariance_fin3]
      norm_num [erratumConvergence2_y]
    have hcov : erratumConvergence2_y ⬝ᵥ
        (centeringBMatrix 3 *ᵥ erratumConvergence2_xStar) = 260 / 21 := by
      rw [dotProduct_centeringBMatrix_mulVec, sampleCovariance_fin3]
      norm_num [erratumConvergence2_y, erratumConvergence2_xStar]
    have hsur : g1Taylor erratumConvergence2_xStar erratumConvergence2_xp -
        g2Ratio erratumConvergence2_xStar erratumConvergence2_y = 9776 / 147 := by
      have hid := erratumConvergence2_grad_identity erratumConvergence2_xStar
      have h0 : erratumConvergence2_xStar 0 = 10 := by simp [erratumConvergence2_xStar]
      have h1 : erratumConvergence2_xStar 1 = -10 := by simp [erratumConvergence2_xStar]
      have h2 : erratumConvergence2_xStar 2 = 366 / 49 := by simp [erratumConvergence2_xStar]
      rw [h0, h1, h2] at hid
      linarith
    rw [isFeasibleP3_iff]
    refine ⟨by linarith, by linarith, by linarith, ?_, fun n ↦ ?_, fun k l hkl ↦ ?_⟩
    · rw [ht, hgy, hcov]; norm_num
    · rw [mem_squareRegion_iff]
      fin_cases n <;>
        [norm_num [erratumConvergence2_xStar, erratumConvergence2_y];
         norm_num [erratumConvergence2_xStar, erratumConvergence2_y];
         norm_num [erratumConvergence2_xStar, erratumConvergence2_y]]
    · refine linearSep_fin2_of_sq ?_ ?_ <;>
        (fin_cases k <;> fin_cases l <;>
          simp_all [erratumConvergence2_xp, erratumConvergence2_xStar,
            erratumConvergence2_y] <;> norm_num)
  rw [isP3Maximizer_iff]
  refine ⟨hfeas, fun x δ hx ↦ ?_⟩
  rcases (isFeasibleP3_iff _ _ _ _ _ _).mp hx with ⟨_, h30, _, _, hxC, _⟩
  have hid := erratumConvergence2_grad_identity x
  have h0 : x 0 ≤ 10 := by
    have h := ((mem_squareRegion_iff 20 _).mp (hxC 0)).1
    simp only [combineCoords_apply_zero] at h
    linarith [(abs_le.mp h).2]
  have h1 : -10 ≤ x 1 := by
    have h := ((mem_squareRegion_iff 20 _).mp (hxC 1)).1
    simp only [combineCoords_apply_zero] at h
    linarith [(abs_le.mp h).1]
  have hsq : 0 ≤ ((-5) * x 0 - 2 * x 1 + 7 * x 2 - 156 / 7) ^ 2 := sq_nonneg _
  linarith

/-- Falsification of Section IV-C equation `\eqref{convergence2}` (`manuscript.tex:422-425`) and
monotonicity of `{G(y, x^p)}`: at `y = [-10, -5, 10]^T`, `xp = [6, -8, 2]^T`, ANY global
maximizer `(x', δ')` of (P3) on `squareRegion 20` with `D = 1` satisfies `x' = [10, -10, 366/49]^T`
and strictly decreases both `G_1(y) - (y^T B x)^2 / \bar{G}_1(x | x^p)` (`61100/873 < 650/9`) and
`G(y, x)` (`1731925/24642 < 650/9`). -/
theorem erratumConvergence2_counterexample :
    IsFeasibleP2 (squareRegion 20) 1
        (combineCoords erratumConvergence2_xp erratumConvergence2_y)
        (minMaxGObj erratumConvergence2_xp erratumConvergence2_y) ∧
      ∀ x' δ', IsP3Maximizer (squareRegion 20) 1 erratumConvergence2_xp erratumConvergence2_y
        x' δ' →
        x' = erratumConvergence2_xStar ∧ δ' = 9776 / 147 ∧
          g1Quad erratumConvergence2_y -
            (erratumConvergence2_y ⬝ᵥ (centeringBMatrix 3 *ᵥ x')) ^ 2 /
              g1Taylor x' erratumConvergence2_xp = 61100 / 873 ∧
          g1Quad erratumConvergence2_y -
            (erratumConvergence2_y ⬝ᵥ (centeringBMatrix 3 *ᵥ erratumConvergence2_xp)) ^ 2 /
              g1Taylor erratumConvergence2_xp erratumConvergence2_xp = 650 / 9 ∧
          g1Quad erratumConvergence2_y -
            (erratumConvergence2_y ⬝ᵥ (centeringBMatrix 3 *ᵥ x')) ^ 2 /
              g1Taylor x' erratumConvergence2_xp <
            g1Quad erratumConvergence2_y -
              (erratumConvergence2_y ⬝ᵥ (centeringBMatrix 3 *ᵥ erratumConvergence2_xp)) ^ 2 /
                g1Taylor erratumConvergence2_xp erratumConvergence2_xp ∧
          gObj erratumConvergence2_y x' = 1731925 / 24642 ∧
          gObj erratumConvergence2_y erratumConvergence2_xp = 650 / 9 ∧
          gObj erratumConvergence2_y x' < gObj erratumConvergence2_y erratumConvergence2_xp := by
  refine ⟨erratumConvergence2_feasible_P2, fun x' δ' hmax ↦ ?_⟩
  have hmax' := (isP3Maximizer_iff _ _ _ _ _ _).mp hmax
  have hex := (isP3Maximizer_iff _ _ _ _ _ _).mp erratumConvergence2_isP3Maximizer
  have hge : 9776 / 147 ≤ δ' := hmax'.2 erratumConvergence2_xStar (9776 / 147) hex.1
  have hle : δ' ≤ 9776 / 147 := hex.2 x' δ' hmax'.1
  have hδ : δ' = 9776 / 147 := le_antisymm hle hge
  rcases (isFeasibleP3_iff _ _ _ _ _ _).mp hmax'.1 with ⟨_, h30, _, _, hxC, _⟩
  have hid := erratumConvergence2_grad_identity x'
  have hx0 : x' 0 ≤ 10 := by
    have h := ((mem_squareRegion_iff 20 _).mp (hxC 0)).1
    simp only [combineCoords_apply_zero] at h
    linarith [(abs_le.mp h).2]
  have hx1 : -10 ≤ x' 1 := by
    have h := ((mem_squareRegion_iff 20 _).mp (hxC 1)).1
    simp only [combineCoords_apply_zero] at h
    linarith [(abs_le.mp h).1]
  have h0eq : x' 0 = 10 := by linarith [sq_nonneg ((-5) * x' 0 - 2 * x' 1 + 7 * x' 2 - 156 / 7)]
  have h1eq : x' 1 = -10 := by linarith [sq_nonneg ((-5) * x' 0 - 2 * x' 1 + 7 * x' 2 - 156 / 7)]
  have hsq0 : ((-5) * x' 0 - 2 * x' 1 + 7 * x' 2 - 156 / 7) ^ 2 = 0 := by
    have hle0 : ((-5) * x' 0 - 2 * x' 1 + 7 * x' 2 - 156 / 7) ^ 2 ≤ 0 := by linarith
    exact le_antisymm hle0 (sq_nonneg _)
  have h2eq : x' 2 = 366 / 49 := by
    have hlin := sq_eq_zero_iff.mp hsq0
    rw [h0eq, h1eq] at hlin
    linarith
  have hxEq : x' = erratumConvergence2_xStar := by
    ext i; fin_cases i <;> simp [erratumConvergence2_xStar, h0eq, h1eq, h2eq]
  subst hxEq
  have hLHS1 : g1Quad erratumConvergence2_y -
      (erratumConvergence2_y ⬝ᵥ (centeringBMatrix 3 *ᵥ erratumConvergence2_xStar)) ^ 2 /
        g1Taylor erratumConvergence2_xStar erratumConvergence2_xp = 61100 / 873 := by
    rw [g1Quad_eq_sampleVariance, g1Taylor_def, dotProduct_centeringBMatrix_mulVec,
      dotProduct_centeringBMatrix_mulVec, g1Quad_eq_sampleVariance, sampleCovariance_fin3,
      sampleCovariance_fin3, sampleVariance_fin3, sampleVariance_fin3]
    norm_num [erratumConvergence2_xp, erratumConvergence2_xStar, erratumConvergence2_y]
  have hRHS1 : g1Quad erratumConvergence2_y -
      (erratumConvergence2_y ⬝ᵥ (centeringBMatrix 3 *ᵥ erratumConvergence2_xp)) ^ 2 /
        g1Taylor erratumConvergence2_xp erratumConvergence2_xp = 650 / 9 := by
    rw [g1Quad_eq_sampleVariance, g1Taylor_self, dotProduct_centeringBMatrix_mulVec,
      g1Quad_eq_sampleVariance, sampleCovariance_fin3, sampleVariance_fin3]
    norm_num [erratumConvergence2_xp, erratumConvergence2_y]
  have hG1 : gObj erratumConvergence2_y erratumConvergence2_xStar = 1731925 / 24642 := by
    rw [gObj_def, g2Ratio_def, g1Quad_eq_sampleVariance, g1Quad_eq_sampleVariance,
      dotProduct_centeringBMatrix_mulVec, sampleCovariance_fin3, sampleVariance_fin3,
      sampleVariance_fin3]
    norm_num [erratumConvergence2_xStar, erratumConvergence2_y]
  have hG0 : gObj erratumConvergence2_y erratumConvergence2_xp = 650 / 9 := by
    rw [gObj_def, g2Ratio_def, g1Quad_eq_sampleVariance, g1Quad_eq_sampleVariance,
      dotProduct_centeringBMatrix_mulVec, sampleCovariance_fin3, sampleVariance_fin3,
      sampleVariance_fin3]
    norm_num [erratumConvergence2_xp, erratumConvergence2_y]
  exact ⟨rfl, hδ, hLHS1, hRHS1, by linarith, hG1, hG0, by linarith⟩

/-- Vertical APV `y = [-1, -9, 10]^T` for the `\eqref{convergence}` counterexample. -/
def erratumConvergence_y : Fin 3 → ℝ := ![-1, -9, 10]

/-- Reference horizontal APV `xp = [-10, 10, 10]^T` for the `\eqref{convergence}`
counterexample. -/
def erratumConvergence_xp : Fin 3 → ℝ := ![-10, 10, 10]

/-- Witness horizontal APV `xc = [-10, 10, 8]^T` achieving `δ = G₁(y) = 182/3` in (P3). -/
def erratumConvergence_xc : Fin 3 → ℝ := ![-10, 10, 8]

theorem erratumConvergence_feasible_P2_and_P3 :
    IsFeasibleP2 (squareRegion 20) 1
        (combineCoords erratumConvergence_xp erratumConvergence_y)
        (minMaxGObj erratumConvergence_xp erratumConvergence_y) ∧
      IsFeasibleP3 (squareRegion 20) 1 erratumConvergence_xp erratumConvergence_y
        erratumConvergence_xc (182 / 3) := by
  have hvx : sampleVariance erratumConvergence_xp = 800 / 9 := by
    rw [sampleVariance_fin3]; norm_num [erratumConvergence_xp]
  have hvy : sampleVariance erratumConvergence_y = 182 / 3 := by
    rw [sampleVariance_fin3]; norm_num [erratumConvergence_y]
  have hcov : sampleCovariance erratumConvergence_xp erratumConvergence_y = 20 / 3 := by
    rw [sampleCovariance_fin3]; norm_num [erratumConvergence_xp, erratumConvergence_y]
  have hcov' : sampleCovariance erratumConvergence_y erratumConvergence_xp = 20 / 3 := by
    rw [sampleCovariance_comm, hcov]
  have hp2 : IsFeasibleP2 (squareRegion 20) 1
      (combineCoords erratumConvergence_xp erratumConvergence_y)
      (minMaxGObj erratumConvergence_xp erratumConvergence_y) := by
    rw [isFeasibleP2_iff, xCoord_combineCoords, yCoord_combineCoords, minMaxGObj_eq_condSampleVar,
      condSampleVar_def, condSampleVar_def, hvx, hvy, hcov, hcov']
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun n ↦ ?_, fun k l hkl ↦ ?_⟩
    · rw [mem_squareRegion_iff]
      fin_cases n <;>
        [norm_num [erratumConvergence_xp, erratumConvergence_y];
         norm_num [erratumConvergence_xp, erratumConvergence_y];
         norm_num [erratumConvergence_xp, erratumConvergence_y]]
    · refine norm_ge_of_sq_fin2 ?_
      change (1 : ℝ) ^ 2 ≤
        (combineCoords erratumConvergence_xp erratumConvergence_y k 0 -
          combineCoords erratumConvergence_xp erratumConvergence_y l 0) ^ 2 +
        (combineCoords erratumConvergence_xp erratumConvergence_y k 1 -
          combineCoords erratumConvergence_xp erratumConvergence_y l 1) ^ 2
      simp only [combineCoords_apply_zero, combineCoords_apply_one]
      fin_cases k <;> fin_cases l <;>
        simp_all [erratumConvergence_xp, erratumConvergence_y] <;> norm_num
  have hp3 : IsFeasibleP3 (squareRegion 20) 1 erratumConvergence_xp erratumConvergence_y
      erratumConvergence_xc (182 / 3) := by
    have ht : g1Taylor erratumConvergence_xc erratumConvergence_xp = 80 := by
      rw [g1Taylor_def, dotProduct_centeringBMatrix_mulVec, g1Quad_eq_sampleVariance,
        sampleCovariance_fin3, sampleVariance_fin3]
      norm_num [erratumConvergence_xp, erratumConvergence_xc]
    have hgy : g1Quad erratumConvergence_y = 182 / 3 := by
      rw [g1Quad_eq_sampleVariance]; exact hvy
    have hcov_c : erratumConvergence_y ⬝ᵥ
        (centeringBMatrix 3 *ᵥ erratumConvergence_xc) = 0 := by
      rw [dotProduct_centeringBMatrix_mulVec, sampleCovariance_fin3]
      norm_num [erratumConvergence_y, erratumConvergence_xc]
    have hg2 : g2Ratio erratumConvergence_xc erratumConvergence_y = 0 := by
      rw [g2Ratio_def, dotProduct_centeringBMatrix_mulVec_comm, hcov_c]; norm_num
    rw [isFeasibleP3_iff]
    refine ⟨by linarith, by linarith, by linarith, ?_, fun n ↦ ?_, fun k l hkl ↦ ?_⟩
    · rw [hgy, hcov_c, ht]; norm_num
    · rw [mem_squareRegion_iff]
      fin_cases n <;>
        [norm_num [erratumConvergence_xc, erratumConvergence_y];
         norm_num [erratumConvergence_xc, erratumConvergence_y];
         norm_num [erratumConvergence_xc, erratumConvergence_y]]
    · refine linearSep_fin2_of_sq ?_ ?_ <;>
        (fin_cases k <;> fin_cases l <;>
          simp_all [erratumConvergence_xp, erratumConvergence_xc,
            erratumConvergence_y] <;> norm_num)
  exact ⟨hp2, hp3⟩

/-- Falsification of Section IV-C equation `\eqref{convergence}` (`manuscript.tex:417-420`), step
`(a_2)`, and monotonicity of `{G(x^p, y)}`: at `y = [-1, -9, 10]^T`, `xp = [-10, 10, 10]^T`, EVERY
global maximizer `(x', δ')` of (P3) on `squareRegion 20` with `D = 1` satisfies `δ' = 182/3`,
`y^T B x' = 0`, and strictly decreases both `\bar{G}_1(x | x^p) - G_2(x, y)` (violating `(a_2)`)
and `G(x, y)` (`≤ 728/9 < 72200/819`). -/
theorem erratumConvergence_counterexample :
    IsFeasibleP2 (squareRegion 20) 1
        (combineCoords erratumConvergence_xp erratumConvergence_y)
        (minMaxGObj erratumConvergence_xp erratumConvergence_y) ∧
      ∀ x' δ', IsP3Maximizer (squareRegion 20) 1 erratumConvergence_xp erratumConvergence_y
        x' δ' →
        δ' = 182 / 3 ∧
          erratumConvergence_y ⬝ᵥ (centeringBMatrix 3 *ᵥ x') = 0 ∧
          g1Taylor x' erratumConvergence_xp - g2Ratio x' erratumConvergence_y ≤ 728 / 9 ∧
          gObj x' erratumConvergence_y ≤ 728 / 9 ∧
          gObj erratumConvergence_xp erratumConvergence_y = 72200 / 819 ∧
          g1Taylor x' erratumConvergence_xp - g2Ratio x' erratumConvergence_y <
            g1Taylor erratumConvergence_xp erratumConvergence_xp -
              g2Ratio erratumConvergence_xp erratumConvergence_y ∧
          gObj x' erratumConvergence_y < gObj erratumConvergence_xp erratumConvergence_y := by
  refine ⟨erratumConvergence_feasible_P2_and_P3.1, fun x' δ' hmax ↦ ?_⟩
  have hmax' := (isP3Maximizer_iff _ _ _ _ _ _).mp hmax
  have hge : 182 / 3 ≤ δ' :=
    hmax'.2 erratumConvergence_xc (182 / 3) erratumConvergence_feasible_P2_and_P3.2
  rcases (isFeasibleP3_iff _ _ _ _ _ _).mp hmax'.1 with ⟨ht', _, hδg, h36', hxC, _⟩
  have hgy : g1Quad erratumConvergence_y = 182 / 3 := by
    rw [g1Quad_eq_sampleVariance, sampleVariance_fin3]; norm_num [erratumConvergence_y]
  have hδ : δ' = 182 / 3 := le_antisymm (hδg.trans hgy.le) hge
  rw [hδ, hgy, sub_self, zero_mul] at h36'
  have hcov0 : erratumConvergence_y ⬝ᵥ (centeringBMatrix 3 *ᵥ x') = 0 :=
    sq_eq_zero_iff.mp (le_antisymm h36' (sq_nonneg _))
  have hx2 : x' 2 = (x' 0 + 9 * x' 1) / 10 := by
    have hc : erratumConvergence_y ⬝ᵥ (centeringBMatrix 3 *ᵥ x') =
        (-x' 0 - 9 * x' 1 + 10 * x' 2) / 3 := by
      rw [dotProduct_centeringBMatrix_mulVec, sampleCovariance_fin3]
      norm_num [erratumConvergence_y]; ring
    linarith
  have hx0_bd : |x' 0| ≤ 10 := by
    have h := ((mem_squareRegion_iff 20 _).mp (hxC 0)).1
    simp only [combineCoords_apply_zero] at h; linarith
  have hx1_bd : |x' 1| ≤ 10 := by
    have h := ((mem_squareRegion_iff 20 _).mp (hxC 1)).1
    simp only [combineCoords_apply_zero] at h; linarith
  have hdiff_sq : (x' 0 - x' 1) ^ 2 ≤ 400 := by
    have h0 := abs_le.mp hx0_bd
    have h1 := abs_le.mp hx1_bd
    nlinarith [show -20 ≤ x' 0 - x' 1 by linarith, show x' 0 - x' 1 ≤ 20 by linarith]
  have hg1_le : g1Quad x' ≤ 728 / 9 := by
    rw [g1Quad_eq_sampleVariance, sampleVariance_fin3, hx2]
    have hid : ((x' 0 - x' 1) ^ 2 + (x' 1 - (x' 0 + 9 * x' 1) / 10) ^ 2 +
        ((x' 0 + 9 * x' 1) / 10 - x' 0) ^ 2) / 9 = (182 / 900) * (x' 0 - x' 1) ^ 2 := by ring
    rw [hid]
    nlinarith
  have hg2_0 : g2Ratio x' erratumConvergence_y = 0 := by
    rw [g2Ratio_def, dotProduct_centeringBMatrix_mulVec_comm, hcov0]; norm_num
  have hobj_le : gObj x' erratumConvergence_y ≤ 728 / 9 := by
    rw [gObj_def, hg2_0, sub_zero]; exact hg1_le
  have hsur_le : g1Taylor x' erratumConvergence_xp - g2Ratio x' erratumConvergence_y ≤ 728 / 9 :=
    (g1Taylor_sub_g2Ratio_le_gObj x' erratumConvergence_xp erratumConvergence_y).trans hobj_le
  have hG0 : gObj erratumConvergence_xp erratumConvergence_y = 72200 / 819 := by
    rw [gObj_def, g2Ratio_def, g1Quad_eq_sampleVariance, g1Quad_eq_sampleVariance,
      dotProduct_centeringBMatrix_mulVec, sampleCovariance_fin3, sampleVariance_fin3,
      sampleVariance_fin3]
    norm_num [erratumConvergence_xp, erratumConvergence_y]
  refine ⟨hδ, hcov0, hsur_le, hobj_le, hG0, ?_, by linarith⟩
  rw [g1Taylor_sub_g2Ratio_self, hG0]; linarith

/-- Strict-denominator companion to `erratumConvergence_counterexample` avoiding the `0 / 0`
boundary `δ' = G₁(y)` of the literal fraction `\eqref{36}` (`manuscript.tex:352`): at
`δs = 182 / 3 - 1 / 100 < G₁(y)`, the iterate `(erratumConvergence_xc, δs)` is feasible for (P3)
with `minMaxGObj xp y < δs`, and every (P3)-feasible pair `(x', δ')` with `δs ≤ δ' < G₁(y)`
satisfies the literal fraction `\eqref{36}` while strictly decreasing both the surrogate
`\bar{G}_1(x' | x^p) - G_2(x', y)` and `G(x', y)`. -/
theorem erratumConvergence_strict_denom_counterexample :
    let δs : ℝ := 182 / 3 - 1 / 100
    δs < g1Quad erratumConvergence_y ∧
      minMaxGObj erratumConvergence_xp erratumConvergence_y < δs ∧
      IsFeasibleP3 (squareRegion 20) 1 erratumConvergence_xp erratumConvergence_y
        erratumConvergence_xc δs ∧
      ∀ x' δ',
        IsFeasibleP3 (squareRegion 20) 1 erratumConvergence_xp erratumConvergence_y x' δ' →
        δs ≤ δ' → δ' < g1Quad erratumConvergence_y →
        (erratumConvergence_y ⬝ᵥ (centeringBMatrix 3 *ᵥ x')) ^ 2 /
            (g1Quad erratumConvergence_y - δ') ≤ g1Taylor x' erratumConvergence_xp ∧
          g1Taylor x' erratumConvergence_xp - g2Ratio x' erratumConvergence_y <
            g1Taylor erratumConvergence_xp erratumConvergence_xp -
              g2Ratio erratumConvergence_xp erratumConvergence_y ∧
          gObj x' erratumConvergence_y < gObj erratumConvergence_xp erratumConvergence_y := by
  have hgy : g1Quad erratumConvergence_y = 182 / 3 := by
    rw [g1Quad_eq_sampleVariance, sampleVariance_fin3]; norm_num [erratumConvergence_y]
  have hGyx : gObj erratumConvergence_y erratumConvergence_xp = 361 / 6 := by
    rw [gObj_def, g2Ratio_def, g1Quad_eq_sampleVariance, g1Quad_eq_sampleVariance,
      dotProduct_centeringBMatrix_mulVec, sampleCovariance_fin3, sampleVariance_fin3,
      sampleVariance_fin3]
    norm_num [erratumConvergence_xp, erratumConvergence_y]
  have hmin_lt : minMaxGObj erratumConvergence_xp erratumConvergence_y < 182 / 3 - 1 / 100 := by
    rw [minMaxGObj_def]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hp3s : IsFeasibleP3 (squareRegion 20) 1 erratumConvergence_xp erratumConvergence_y
      erratumConvergence_xc (182 / 3 - 1 / 100) := by
    rcases (isFeasibleP3_iff _ _ _ _ _ _).mp erratumConvergence_feasible_P2_and_P3.2 with
      ⟨ht, h30, hδg, h36, hxC, hsep⟩
    rw [isFeasibleP3_iff]
    exact ⟨ht, by linarith, by linarith, by nlinarith, hxC, hsep⟩
  refine ⟨by linarith, hmin_lt, hp3s, fun x' δ' hfeas hδ_ge hδ_lt ↦ ?_⟩
  rcases (isFeasibleP3_iff _ _ _ _ _ _).mp hfeas with ⟨ht', _, _, h36', hxC, _⟩
  have hdiv : (erratumConvergence_y ⬝ᵥ (centeringBMatrix 3 *ᵥ x')) ^ 2 /
      (g1Quad erratumConvergence_y - δ') ≤ g1Taylor x' erratumConvergence_xp :=
    (div_le_iff₀ (sub_pos.mpr hδ_lt)).mpr (by simpa only [mul_comm] using h36')
  have hcoord : ∀ i : Fin 3, -10 ≤ x' i ∧ x' i ≤ 10 := fun i ↦ by
    have h := ((mem_squareRegion_iff 20 _).mp (hxC i)).1
    simp only [combineCoords_apply_zero] at h
    exact abs_le.mp (by linarith)
  have hx0 := hcoord 0
  have hx1 := hcoord 1
  have hx2_bd := hcoord 2
  have hg1_100 : g1Quad x' ≤ 100 := by
    rw [g1Quad_eq_sampleVariance, sampleVariance_fin3]
    have hid : ((x' 0 - x' 1) ^ 2 + (x' 1 - x' 2) ^ 2 + (x' 2 - x' 0) ^ 2) / 9 +
        ((x' 0 + x' 1 + x' 2) / 3) ^ 2 = (x' 0 ^ 2 + x' 1 ^ 2 + x' 2 ^ 2) / 3 := by ring
    have h0sq : x' 0 ^ 2 ≤ 100 := by nlinarith
    have h1sq : x' 1 ^ 2 ≤ 100 := by nlinarith
    have h2sq : x' 2 ^ 2 ≤ 100 := by nlinarith
    nlinarith [sq_nonneg ((x' 0 + x' 1 + x' 2) / 3)]
  set c : ℝ := erratumConvergence_y ⬝ᵥ (centeringBMatrix 3 *ᵥ x')
  have hc_sq : c ^ 2 ≤ 1 := by
    have hty : g1Taylor x' erratumConvergence_xp ≤ 100 :=
      (g1Taylor_le_g1Quad x' erratumConvergence_xp).trans hg1_100
    nlinarith
  have hc_lo : -1 ≤ c := by nlinarith
  have hc_hi : c ≤ 1 := by nlinarith
  have hx2_eq : x' 2 = (x' 0 + 9 * x' 1 + 3 * c) / 10 := by
    have hc_eq : c = (-x' 0 - 9 * x' 1 + 10 * x' 2) / 3 := by
      change erratumConvergence_y ⬝ᵥ (centeringBMatrix 3 *ᵥ x') = _
      rw [dotProduct_centeringBMatrix_mulVec, sampleCovariance_fin3]
      norm_num [erratumConvergence_y]; ring
    linarith
  have hg1_le : g1Quad x' ≤ 36889 / 450 := by
    rw [g1Quad_eq_sampleVariance, sampleVariance_fin3, hx2_eq]
    set d : ℝ := x' 0 - x' 1
    have hd_lo : -20 ≤ d := by linarith
    have hd_hi : d ≤ 20 := by linarith
    have hd_sq : d ^ 2 ≤ 400 := by nlinarith
    have hdc : -20 ≤ d * c := by
      nlinarith [mul_nonneg (show 0 ≤ 20 + d by linarith) (show 0 ≤ 1 + c by linarith),
        mul_nonneg (show 0 ≤ 20 - d by linarith) (show 0 ≤ 1 - c by linarith)]
    have hid : ((x' 0 - x' 1) ^ 2 + (x' 1 - (x' 0 + 9 * x' 1 + 3 * c) / 10) ^ 2 +
        ((x' 0 + 9 * x' 1 + 3 * c) / 10 - x' 0) ^ 2) / 9 =
        (91 / 450) * d ^ 2 - (4 / 75) * (d * c) + (1 / 50) * c ^ 2 := by
      dsimp only [d]; ring
    rw [hid]
    nlinarith
  have hobj_le : gObj x' erratumConvergence_y ≤ 36889 / 450 := by
    rw [gObj_def]
    linarith [g2Ratio_nonneg x' erratumConvergence_y]
  have hsur_le : g1Taylor x' erratumConvergence_xp - g2Ratio x' erratumConvergence_y ≤
      36889 / 450 :=
    (g1Taylor_sub_g2Ratio_le_gObj x' erratumConvergence_xp erratumConvergence_y).trans hobj_le
  have hG0 : gObj erratumConvergence_xp erratumConvergence_y = 72200 / 819 := by
    rw [gObj_def, g2Ratio_def, g1Quad_eq_sampleVariance, g1Quad_eq_sampleVariance,
      dotProduct_centeringBMatrix_mulVec, sampleCovariance_fin3, sampleVariance_fin3,
      sampleVariance_fin3]
    norm_num [erratumConvergence_xp, erratumConvergence_y]
  refine ⟨hdiv, ?_, by linarith⟩
  rw [g1Taylor_sub_g2Ratio_self, hG0]
  linarith

end Papers.arxiv_2405_01215
