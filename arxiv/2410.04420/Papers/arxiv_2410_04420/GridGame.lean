module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Adsul, Nehul Jain,
   "Non-deterministic asynchronous automata games and their undecidability", arXiv:2410.04420,
   https://arxiv.org/abs/2410.04420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04420.GridTrace

/-!
# Equivalence of the Six-Process Grid Game and Seeded Quadrant Wang Tiling

This module proves that the 6-process deadlock-free global safety asynchronous game
`gridAsynGame I` admits a winning asynchronous strategy if and only if the seeded Wang-tiling
instance `I` tiles the first quadrant (`Cslib.WangTile.TilesQuadrant I`), unconditionally under
standard Lean axioms.

## Main results

* `runTrace_gridCanonTrace`, `exists_canon_of_runTrace`: exact characterization of reachable runs
  of `gridDAA m`.
* `gridAsynGame_hasWinningStrategy_iff`:
  `(gridAsynGame I).HasWinningStrategy ↔ Cslib.WangTile.TilesQuadrant I`.
* `gridAsynGame_nonvacuous`: unconditional non-degenerate witness of a winning 6-process
  asynchronous game and its pure global safety ATS translation.

## References

* Bharat Adsul, Nehul Jain, *Non-deterministic asynchronous automata games and their
  undecidability*, `arXiv:2410.04420` (2024), Section 2.
-/

namespace Papers.arxiv_2410_04420

public section

/-! ### Step Lemmas and Reachability Classification for `gridDAA` -/

section GridSteps

variable {m : ℕ}

private theorem gridProc_cases (p : GridProc) :
    p = pX1 ∨ p = pY1 ∨ p = pX2 ∨ p = pY2 ∨ p = pRx ∨ p = pRy := by
  rcases p with ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem view_pX1_gridView1 (x y : ℕ) :
    (gridView1 (m := m) x y).view {pX1} = gridView1 x y := by
  rw [← view_pX1_canonTrace_ready (m := m) x false y false .counting, FinTrace.view_view]

private theorem view_pX2_gridView2 (x y : ℕ) :
    (gridView2 (m := m) x y).view {pX2} = gridView2 x y := by
  have h : (gridCanonTrace (m := m) x false y false .counting .ready).view {pX2} =
      gridView2 x y := by
    simpa only [Bool.toNat_false, Nat.add_zero] using
      view_pX2_canonTrace_ready (m := m) x false y false .counting
  rw [← h, FinTrace.view_view]

theorem gridDAA_step_actC (x : ℕ) (y : ℕ) (by_ : Bool) (p1 : GridPhase1 m) :
    (gridDAA m).globalStep .actC (gridCanonState x false y by_ p1 .counting) =
      some (gridCanonState x true y by_ p1 .counting) := by
  refine (gridDAA_globalStep_iff .actC _ _).2 ⟨fun p hnot => ?_, gridCanonState_pX2 ..,
    gridCanonState_pRx .., gridCanonState_pX2 .., gridCanonState_pRx ..⟩
  rcases gridProc_cases p with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [gridCanonState_pX1, gridCanonState_pX1]
  · rw [gridCanonState_pY1, gridCanonState_pY1]
  · exact absurd (by simp : pX2 ∈ (gridAlpha m).loc .actC) hnot
  · rw [gridCanonState_pY2, gridCanonState_pY2]
  · exact absurd (by simp : pRx ∈ (gridAlpha m).loc .actC) hnot
  · rw [gridCanonState_pRy, gridCanonState_pRy]

theorem gridDAA_step_actA (x : ℕ) (y : ℕ) (by_ : Bool) (p2 : GridPhase2 m) :
    (gridDAA m).globalStep .actA (gridCanonState x true y by_ .counting p2) =
      some (gridCanonState (x + 1) false y by_ .counting p2) := by
  refine (gridDAA_globalStep_iff .actA _ _).2 ⟨fun p hnot => ?_,
    ⟨x != 0, gridCanonState_pX1 ..⟩, gridCanonState_pRx .., ?_, gridCanonState_pRx ..⟩
  · rcases gridProc_cases p with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp : pX1 ∈ (gridAlpha m).loc .actA) hnot
    · rw [gridCanonState_pY1, gridCanonState_pY1]
    · rw [gridCanonState_pX2, gridCanonState_pX2]
    · rw [gridCanonState_pY2, gridCanonState_pY2]
    · exact absurd (by simp : pRx ∈ (gridAlpha m).loc .actA) hnot
    · rw [gridCanonState_pRy, gridCanonState_pRy]
  · rw [gridCanonState_pX1]; rfl

theorem gridDAA_step_actD (x : ℕ) (bx : Bool) (y : ℕ) (p1 : GridPhase1 m) :
    (gridDAA m).globalStep .actD (gridCanonState x bx y false p1 .counting) =
      some (gridCanonState x bx y true p1 .counting) := by
  refine (gridDAA_globalStep_iff .actD _ _).2 ⟨fun p hnot => ?_, gridCanonState_pY2 ..,
    gridCanonState_pRy .., gridCanonState_pY2 .., gridCanonState_pRy ..⟩
  rcases gridProc_cases p with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [gridCanonState_pX1, gridCanonState_pX1]
  · rw [gridCanonState_pY1, gridCanonState_pY1]
  · rw [gridCanonState_pX2, gridCanonState_pX2]
  · exact absurd (by simp : pY2 ∈ (gridAlpha m).loc .actD) hnot
  · rw [gridCanonState_pRx, gridCanonState_pRx]
  · exact absurd (by simp : pRy ∈ (gridAlpha m).loc .actD) hnot

theorem gridDAA_step_actB (x : ℕ) (bx : Bool) (y : ℕ) (p2 : GridPhase2 m) :
    (gridDAA m).globalStep .actB (gridCanonState x bx y true .counting p2) =
      some (gridCanonState x bx (y + 1) false .counting p2) := by
  refine (gridDAA_globalStep_iff .actB _ _).2 ⟨fun p hnot => ?_,
    ⟨y != 0, gridCanonState_pY1 ..⟩, gridCanonState_pRy .., ?_, gridCanonState_pRy ..⟩
  · rcases gridProc_cases p with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [gridCanonState_pX1, gridCanonState_pX1]
    · exact absurd (by simp : pY1 ∈ (gridAlpha m).loc .actB) hnot
    · rw [gridCanonState_pX2, gridCanonState_pX2]
    · rw [gridCanonState_pY2, gridCanonState_pY2]
    · rw [gridCanonState_pRx, gridCanonState_pRx]
    · exact absurd (by simp : pRy ∈ (gridAlpha m).loc .actB) hnot
  · rw [gridCanonState_pY1]; rfl

theorem gridDAA_step_sync1 (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool) (p2 : GridPhase2 m) :
    (gridDAA m).globalStep .sync1 (gridCanonState x bx y by_ .counting p2) =
      some (gridCanonState x bx y by_ .ready p2) := by
  refine (gridDAA_globalStep_iff .sync1 _ _).2 ⟨fun p hnot => ?_, x != 0, y != 0,
    gridCanonState_pX1 .., gridCanonState_pY1 .., ?_, gridCanonState_pY1 ..⟩
  · rcases gridProc_cases p with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp : pX1 ∈ (gridAlpha m).loc .sync1) hnot
    · exact absurd (by simp : pY1 ∈ (gridAlpha m).loc .sync1) hnot
    · rw [gridCanonState_pX2, gridCanonState_pX2]
    · rw [gridCanonState_pY2, gridCanonState_pY2]
    · rw [gridCanonState_pRx, gridCanonState_pRx]
    · rw [gridCanonState_pRy, gridCanonState_pRy]
  · rw [gridCanonState_pX1]
    have hx : (!(x != 0)) = (x == 0) := by cases x <;> rfl
    have hy : (!(y != 0)) = (y == 0) := by cases y <;> rfl
    rw [hx, hy]

theorem gridDAA_step_sync2 (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool) (p1 : GridPhase1 m) :
    (gridDAA m).globalStep .sync2 (gridCanonState x bx y by_ p1 .counting) =
      some (gridCanonState x bx y by_ p1 .ready) := by
  refine (gridDAA_globalStep_iff .sync2 _ _).2 ⟨fun p hnot => ?_, gridCanonState_pX2 ..,
    gridCanonState_pY2 .., gridCanonState_pX2 .., gridCanonState_pY2 ..⟩
  rcases gridProc_cases p with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [gridCanonState_pX1, gridCanonState_pX1]
  · rw [gridCanonState_pY1, gridCanonState_pY1]
  · exact absurd (by simp : pX2 ∈ (gridAlpha m).loc .sync2) hnot
  · exact absurd (by simp : pY2 ∈ (gridAlpha m).loc .sync2) hnot
  · rw [gridCanonState_pRx, gridCanonState_pRx]
  · rw [gridCanonState_pRy, gridCanonState_pRy]

theorem gridDAA_step_pick1 (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p2 : GridPhase2 m) (k : Fin m) :
    (gridDAA m).globalStep (.pick1 k) (gridCanonState x bx y by_ .ready p2) =
      some (gridCanonState x bx y by_ (.picked k) p2) := by
  refine (gridDAA_globalStep_iff (.pick1 k) _ _).2 ⟨fun p hnot => ?_,
    x == 0 && y == 0, gridCanonState_pX1 .., gridCanonState_pX1 ..⟩
  rcases gridProc_cases p with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by simp : pX1 ∈ (gridAlpha m).loc (.pick1 k)) hnot
  · rw [gridCanonState_pY1, gridCanonState_pY1]
  · rw [gridCanonState_pX2, gridCanonState_pX2]
  · rw [gridCanonState_pY2, gridCanonState_pY2]
  · rw [gridCanonState_pRx, gridCanonState_pRx]
  · rw [gridCanonState_pRy, gridCanonState_pRy]

theorem gridDAA_step_pick2 (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p1 : GridPhase1 m) (k : Fin m) :
    (gridDAA m).globalStep (.pick2 k) (gridCanonState x bx y by_ p1 .ready) =
      some (gridCanonState x bx y by_ p1 (.picked k)) := by
  refine (gridDAA_globalStep_iff (.pick2 k) _ _).2
    ⟨fun p hnot => ?_, gridCanonState_pX2 .., gridCanonState_pX2 ..⟩
  rcases gridProc_cases p with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [gridCanonState_pX1, gridCanonState_pX1]
  · rw [gridCanonState_pY1, gridCanonState_pY1]
  · exact absurd (by simp : pX2 ∈ (gridAlpha m).loc (.pick2 k)) hnot
  · rw [gridCanonState_pY2, gridCanonState_pY2]
  · rw [gridCanonState_pRx, gridCanonState_pRx]
  · rw [gridCanonState_pRy, gridCanonState_pRy]

private theorem gridDAA_step_actC_eq_some_iff {x y : ℕ} {bx by_ : Bool}
    {p1 : GridPhase1 m} {p2 : GridPhase2 m} {s : (gridDAA m).GlobalState} :
    (gridDAA m).globalStep .actC (gridCanonState x bx y by_ p1 p2) = some s ↔
      bx = false ∧ p2 = .counting ∧ s = gridCanonState x true y by_ p1 .counting := by
  constructor
  · intro h
    obtain ⟨_, h2, h4, _, _⟩ := (gridDAA_globalStep_iff .actC _ _).1 h
    rw [gridCanonState_pX2] at h2; rw [gridCanonState_pRx] at h4
    cases bx <;> cases p2 <;> cases h2 <;> cases h4
    rw [gridDAA_step_actC] at h
    exact ⟨rfl, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact gridDAA_step_actC x y by_ p1

private theorem gridDAA_step_actA_eq_some_iff {x y : ℕ} {bx by_ : Bool}
    {p1 : GridPhase1 m} {p2 : GridPhase2 m} {s : (gridDAA m).GlobalState} :
    (gridDAA m).globalStep .actA (gridCanonState x bx y by_ p1 p2) = some s ↔
      bx = true ∧ p1 = .counting ∧ s = gridCanonState (x + 1) false y by_ .counting p2 := by
  constructor
  · intro h
    obtain ⟨_, ⟨_, h0⟩, h4, _, _⟩ := (gridDAA_globalStep_iff .actA _ _).1 h
    rw [gridCanonState_pX1] at h0; rw [gridCanonState_pRx] at h4
    cases bx <;> cases p1 <;> cases h0 <;> cases h4
    rw [gridDAA_step_actA] at h
    exact ⟨rfl, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact gridDAA_step_actA x y by_ p2

private theorem gridDAA_step_actD_eq_some_iff {x y : ℕ} {bx by_ : Bool}
    {p1 : GridPhase1 m} {p2 : GridPhase2 m} {s : (gridDAA m).GlobalState} :
    (gridDAA m).globalStep .actD (gridCanonState x bx y by_ p1 p2) = some s ↔
      by_ = false ∧ p2 = .counting ∧ s = gridCanonState x bx y true p1 .counting := by
  constructor
  · intro h
    obtain ⟨_, h3, h5, _, _⟩ := (gridDAA_globalStep_iff .actD _ _).1 h
    rw [gridCanonState_pY2] at h3; rw [gridCanonState_pRy] at h5
    cases by_ <;> cases p2 <;> cases h3 <;> cases h5
    rw [gridDAA_step_actD] at h
    exact ⟨rfl, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact gridDAA_step_actD x bx y p1

private theorem gridDAA_step_actB_eq_some_iff {x y : ℕ} {bx by_ : Bool}
    {p1 : GridPhase1 m} {p2 : GridPhase2 m} {s : (gridDAA m).GlobalState} :
    (gridDAA m).globalStep .actB (gridCanonState x bx y by_ p1 p2) = some s ↔
      by_ = true ∧ p1 = .counting ∧ s = gridCanonState x bx (y + 1) false .counting p2 := by
  constructor
  · intro h
    obtain ⟨_, ⟨_, h1⟩, h5, _, _⟩ := (gridDAA_globalStep_iff .actB _ _).1 h
    rw [gridCanonState_pY1] at h1; rw [gridCanonState_pRy] at h5
    cases by_ <;> cases p1 <;> cases h1 <;> cases h5
    rw [gridDAA_step_actB] at h
    exact ⟨rfl, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact gridDAA_step_actB x bx y p2

private theorem gridDAA_step_sync1_eq_some_iff {x y : ℕ} {bx by_ : Bool}
    {p1 : GridPhase1 m} {p2 : GridPhase2 m} {s : (gridDAA m).GlobalState} :
    (gridDAA m).globalStep .sync1 (gridCanonState x bx y by_ p1 p2) = some s ↔
      p1 = .counting ∧ s = gridCanonState x bx y by_ .ready p2 := by
  constructor
  · intro h
    obtain ⟨_, _, _, h0, _, _, _⟩ := (gridDAA_globalStep_iff .sync1 _ _).1 h
    rw [gridCanonState_pX1] at h0
    cases p1 <;> cases h0
    rw [gridDAA_step_sync1] at h
    exact ⟨rfl, (Option.some.inj h).symm⟩
  · rintro ⟨rfl, rfl⟩; exact gridDAA_step_sync1 x bx y by_ p2

private theorem gridDAA_step_sync2_eq_some_iff {x y : ℕ} {bx by_ : Bool}
    {p1 : GridPhase1 m} {p2 : GridPhase2 m} {s : (gridDAA m).GlobalState} :
    (gridDAA m).globalStep .sync2 (gridCanonState x bx y by_ p1 p2) = some s ↔
      p2 = .counting ∧ s = gridCanonState x bx y by_ p1 .ready := by
  constructor
  · intro h
    obtain ⟨_, h2, _, _, _⟩ := (gridDAA_globalStep_iff .sync2 _ _).1 h
    rw [gridCanonState_pX2] at h2
    cases p2 <;> cases h2
    rw [gridDAA_step_sync2] at h
    exact ⟨rfl, (Option.some.inj h).symm⟩
  · rintro ⟨rfl, rfl⟩; exact gridDAA_step_sync2 x bx y by_ p1

private theorem gridDAA_step_pick1_eq_some_iff {x y : ℕ} {bx by_ : Bool}
    {p1 : GridPhase1 m} {p2 : GridPhase2 m} {k : Fin m} {s : (gridDAA m).GlobalState} :
    (gridDAA m).globalStep (.pick1 k) (gridCanonState x bx y by_ p1 p2) = some s ↔
      p1 = .ready ∧ s = gridCanonState x bx y by_ (.picked k) p2 := by
  constructor
  · intro h
    obtain ⟨_, _, h0, _⟩ := (gridDAA_globalStep_iff (.pick1 k) _ _).1 h
    rw [gridCanonState_pX1] at h0
    cases p1 <;> cases h0
    rw [gridDAA_step_pick1] at h
    exact ⟨rfl, (Option.some.inj h).symm⟩
  · rintro ⟨rfl, rfl⟩; exact gridDAA_step_pick1 x bx y by_ p2 k

private theorem gridDAA_step_pick2_eq_some_iff {x y : ℕ} {bx by_ : Bool}
    {p1 : GridPhase1 m} {p2 : GridPhase2 m} {k : Fin m} {s : (gridDAA m).GlobalState} :
    (gridDAA m).globalStep (.pick2 k) (gridCanonState x bx y by_ p1 p2) = some s ↔
      p2 = .ready ∧ s = gridCanonState x bx y by_ p1 (.picked k) := by
  constructor
  · intro h
    obtain ⟨_, h2, _⟩ := (gridDAA_globalStep_iff (.pick2 k) _ _).1 h
    rw [gridCanonState_pX2] at h2
    cases p2 <;> cases h2
    rw [gridDAA_step_pick2] at h
    exact ⟨rfl, (Option.some.inj h).symm⟩
  · rintro ⟨rfl, rfl⟩; exact gridDAA_step_pick2 x bx y by_ p1 k

/-- Every canonical trace is executable from `gridInit m` and ends in `gridCanonState`. -/
theorem runTrace_gridCanonTrace (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
    (p1 : GridPhase1 m) (p2 : GridPhase2 m) :
    (gridDAA m).runTrace (gridInit m) (gridCanonTrace x bx y by_ p1 p2) =
      some (gridCanonState x bx y by_ p1 p2) := by
  have hx : ∀ n : ℕ, (gridDAA m).runTrace (gridInit m)
      (gridCanonTrace n false 0 false .counting .counting) =
      some (gridCanonState n false 0 false .counting .counting) := by
    intro n
    induction n with
    | zero =>
      rw [gridCanonTrace_zero, (gridDAA m).runTrace_one, gridInit_eq_canonState]
    | succ n ih =>
      rw [← canonTrace_mul_actA, (gridDAA m).runTrace_mul_of, ← canonTrace_mul_actC,
        (gridDAA m).runTrace_mul_of, ih]
      change ((gridDAA m).globalStep .actC _).bind ((gridDAA m).globalStep .actA) = _
      rw [gridDAA_step_actC]
      exact gridDAA_step_actA n 0 false .counting
  have hxb : (gridDAA m).runTrace (gridInit m)
      (gridCanonTrace x bx 0 false .counting .counting) =
      some (gridCanonState x bx 0 false .counting .counting) := by
    cases bx with
    | false => exact hx x
    | true =>
      rw [← canonTrace_mul_actC, (gridDAA m).runTrace_mul_of, hx x]
      exact gridDAA_step_actC x 0 false .counting
  have hxy : ∀ n : ℕ, (gridDAA m).runTrace (gridInit m)
      (gridCanonTrace x bx n false .counting .counting) =
      some (gridCanonState x bx n false .counting .counting) := by
    intro n
    induction n with
    | zero => exact hxb
    | succ n ih =>
      rw [← canonTrace_mul_actB, (gridDAA m).runTrace_mul_of, ← canonTrace_mul_actD,
        (gridDAA m).runTrace_mul_of, ih]
      change ((gridDAA m).globalStep .actD _).bind ((gridDAA m).globalStep .actB) = _
      rw [gridDAA_step_actD]
      exact gridDAA_step_actB x bx n .counting
  have hxyb : (gridDAA m).runTrace (gridInit m)
      (gridCanonTrace x bx y by_ .counting .counting) =
      some (gridCanonState x bx y by_ .counting .counting) := by
    cases by_ with
    | false => exact hxy y
    | true =>
      rw [← canonTrace_mul_actD, (gridDAA m).runTrace_mul_of, hxy y]
      exact gridDAA_step_actD x bx y .counting
  have hp1 : (gridDAA m).runTrace (gridInit m)
      (gridCanonTrace x bx y by_ p1 .counting) =
      some (gridCanonState x bx y by_ p1 .counting) := by
    cases p1 with
    | counting => exact hxyb
    | ready =>
      rw [← canonTrace_mul_sync1, (gridDAA m).runTrace_mul_of, hxyb]
      exact gridDAA_step_sync1 x bx y by_ .counting
    | picked k =>
      rw [← canonTrace_mul_pick1, (gridDAA m).runTrace_mul_of, ← canonTrace_mul_sync1,
        (gridDAA m).runTrace_mul_of, hxyb]
      change ((gridDAA m).globalStep .sync1 _).bind ((gridDAA m).globalStep (.pick1 k)) = _
      rw [gridDAA_step_sync1]
      exact gridDAA_step_pick1 x bx y by_ .counting k
  cases p2 with
  | counting => exact hp1
  | ready =>
    rw [← canonTrace_mul_sync2, (gridDAA m).runTrace_mul_of, hp1]
    exact gridDAA_step_sync2 x bx y by_ p1
  | picked k =>
    rw [← canonTrace_mul_pick2, (gridDAA m).runTrace_mul_of, ← canonTrace_mul_sync2,
      (gridDAA m).runTrace_mul_of, hp1]
    change ((gridDAA m).globalStep .sync2 _).bind ((gridDAA m).globalStep (.pick2 k)) = _
    rw [gridDAA_step_sync2]
    exact gridDAA_step_pick2 x bx y by_ p1 k

/-- Every reachable trace `t` of `gridDAA m` is in canonical form `gridCanonTrace`. -/
theorem exists_canon_of_runTrace {t : FinTrace (gridAlpha m)} {s : (gridDAA m).GlobalState}
    (hrun : (gridDAA m).runTrace (gridInit m) t = some s) :
    ∃ (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool) (p1 : GridPhase1 m) (p2 : GridPhase2 m),
      t = gridCanonTrace x bx y by_ p1 p2 ∧ s = gridCanonState x bx y by_ p1 p2 := by
  obtain ⟨w, rfl⟩ := FinTrace.exists_ofList t
  induction w using List.reverseRecOn generalizing s with
  | nil =>
    rw [FinTrace.ofList_nil, (gridDAA m).runTrace_one] at hrun
    exact ⟨0, false, 0, false, .counting, .counting,
      by rw [FinTrace.ofList_nil, gridCanonTrace_zero],
      (Option.some.inj hrun).symm.trans gridInit_eq_canonState⟩
  | append_singleton w a ih =>
    rw [FinTrace.ofList_append_singleton, (gridDAA m).runTrace_mul_of] at hrun
    cases hprev : (gridDAA m).runTrace (gridInit m) (FinTrace.ofList w) with
    | none => rw [hprev] at hrun; cases hrun
    | some s₀ =>
      rw [hprev] at hrun
      obtain ⟨x, bx, y, by_, p1, p2, ht0, hs0⟩ := ih hprev
      subst hs0
      change (gridDAA m).globalStep a (gridCanonState x bx y by_ p1 p2) = some s at hrun
      cases a with
      | actC =>
        obtain ⟨rfl, rfl, rfl⟩ := gridDAA_step_actC_eq_some_iff.1 hrun
        exact ⟨x, true, y, by_, p1, .counting,
          by rw [FinTrace.ofList_append_singleton, ht0, canonTrace_mul_actC], rfl⟩
      | actA =>
        obtain ⟨rfl, rfl, rfl⟩ := gridDAA_step_actA_eq_some_iff.1 hrun
        exact ⟨x + 1, false, y, by_, .counting, p2,
          by rw [FinTrace.ofList_append_singleton, ht0, canonTrace_mul_actA], rfl⟩
      | actD =>
        obtain ⟨rfl, rfl, rfl⟩ := gridDAA_step_actD_eq_some_iff.1 hrun
        exact ⟨x, bx, y, true, p1, .counting,
          by rw [FinTrace.ofList_append_singleton, ht0, canonTrace_mul_actD], rfl⟩
      | actB =>
        obtain ⟨rfl, rfl, rfl⟩ := gridDAA_step_actB_eq_some_iff.1 hrun
        exact ⟨x, bx, y + 1, false, .counting, p2,
          by rw [FinTrace.ofList_append_singleton, ht0, canonTrace_mul_actB], rfl⟩
      | sync1 =>
        obtain ⟨rfl, rfl⟩ := gridDAA_step_sync1_eq_some_iff.1 hrun
        exact ⟨x, bx, y, by_, .ready, p2,
          by rw [FinTrace.ofList_append_singleton, ht0, canonTrace_mul_sync1], rfl⟩
      | sync2 =>
        obtain ⟨rfl, rfl⟩ := gridDAA_step_sync2_eq_some_iff.1 hrun
        exact ⟨x, bx, y, by_, p1, .ready,
          by rw [FinTrace.ofList_append_singleton, ht0, canonTrace_mul_sync2], rfl⟩
      | pick1 k =>
        obtain ⟨rfl, rfl⟩ := gridDAA_step_pick1_eq_some_iff.1 hrun
        exact ⟨x, bx, y, by_, .picked k, p2,
          by rw [FinTrace.ofList_append_singleton, ht0, canonTrace_mul_pick1], rfl⟩
      | pick2 k =>
        obtain ⟨rfl, rfl⟩ := gridDAA_step_pick2_eq_some_iff.1 hrun
        exact ⟨x, bx, y, by_, p1, .picked k,
          by rw [FinTrace.ofList_append_singleton, ht0, canonTrace_mul_pick2], rfl⟩

end GridSteps

/-! ### Exact Equivalence `(gridAsynGame I).HasWinningStrategy ↔ TilesQuadrant I` -/

private theorem gridAsynGame_env_consistent {I : Cslib.WangTile.SeededInstance}
    (σ : AsynStrategy (gridAsynGame I)) (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool) :
    σ.IsConsistent (gridCanonTrace x bx y by_ .counting .counting) := by
  have hx : ∀ n : ℕ, σ.IsConsistent (gridCanonTrace n false 0 false .counting .counting) := by
    intro n
    induction n with
    | zero =>
      rw [gridCanonTrace_zero]
      exact AsynStrategy.IsConsistent.one
    | succ n ih =>
      have hc : σ.IsConsistent (gridCanonTrace n true 0 false .counting .counting) := by
        rw [← canonTrace_mul_actC]
        exact AsynStrategy.IsConsistent.step ih (runTrace_gridCanonTrace n false 0 false _ _)
          (gridDAA_step_actC n 0 false .counting)
          (Or.inl ((gridIsEnv_iff _).2 ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩))
      rw [← canonTrace_mul_actA]
      exact AsynStrategy.IsConsistent.step hc (runTrace_gridCanonTrace n true 0 false _ _)
        (gridDAA_step_actA n 0 false .counting)
        (Or.inl ((gridIsEnv_iff _).2 ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩))
  have hxb : σ.IsConsistent (gridCanonTrace x bx 0 false .counting .counting) := by
    cases bx with
    | false => exact hx x
    | true =>
      rw [← canonTrace_mul_actC]
      exact AsynStrategy.IsConsistent.step (hx x) (runTrace_gridCanonTrace x false 0 false _ _)
        (gridDAA_step_actC x 0 false .counting)
        (Or.inl ((gridIsEnv_iff _).2 ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩))
  have hxy : ∀ n : ℕ, σ.IsConsistent (gridCanonTrace x bx n false .counting .counting) := by
    intro n
    induction n with
    | zero => exact hxb
    | succ n ih =>
      have hd : σ.IsConsistent (gridCanonTrace x bx n true .counting .counting) := by
        rw [← canonTrace_mul_actD]
        exact AsynStrategy.IsConsistent.step ih (runTrace_gridCanonTrace x bx n false _ _)
          (gridDAA_step_actD x bx n .counting)
          (Or.inl ((gridIsEnv_iff _).2 ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩))
      rw [← canonTrace_mul_actB]
      exact AsynStrategy.IsConsistent.step hd (runTrace_gridCanonTrace x bx n true _ _)
        (gridDAA_step_actB x bx n .counting)
        (Or.inl ((gridIsEnv_iff _).2 ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩))
  cases by_ with
  | false => exact hxy y
  | true =>
    rw [← canonTrace_mul_actD]
    exact AsynStrategy.IsConsistent.step (hxy y) (runTrace_gridCanonTrace x bx y false _ _)
      (gridDAA_step_actD x bx y .counting)
      (Or.inl ((gridIsEnv_iff _).2 ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩))

private theorem gridAsynGame_ready_consistent {I : Cslib.WangTile.SeededInstance}
    (σ : AsynStrategy (gridAsynGame I)) (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool) :
    σ.IsConsistent (gridCanonTrace x bx y by_ .ready .ready) := by
  have h1 : σ.IsConsistent (gridCanonTrace x bx y by_ .ready .counting) := by
    rw [← canonTrace_mul_sync1]
    exact AsynStrategy.IsConsistent.step (gridAsynGame_env_consistent σ x bx y by_)
      (runTrace_gridCanonTrace x bx y by_ .counting .counting)
      (gridDAA_step_sync1 x bx y by_ .counting)
      (Or.inl ((gridIsEnv_iff _).2 ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩))
  rw [← canonTrace_mul_sync2]
  exact AsynStrategy.IsConsistent.step h1 (runTrace_gridCanonTrace x bx y by_ .ready .counting)
    (gridDAA_step_sync2 x bx y by_ .ready)
    (Or.inl ((gridIsEnv_iff _).2 ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩))

private theorem gridAsynGame_safe_of_consistent {I : Cslib.WangTile.SeededInstance}
    {σ : AsynStrategy (gridAsynGame I)} (hwin : (gridAsynGame I).IsWinningStrategy σ)
    {t : FinTrace (gridAlpha I.tiles.length)} (ht : σ.IsConsistent t)
    {s : (gridDAA I.tiles.length).GlobalState}
    (hrun : (gridDAA I.tiles.length).runTrace (gridInit I.tiles.length) t = some s) :
    s ∈ gridSafe I := by
  obtain ⟨T, hmax, htT⟩ := σ.exists_maximal_conforming_of_consistent ht
  exact ((AsynGame.isWinningStrategy_iff (gridAsynGame I) σ).1 hwin T hmax).1 t htT s hrun

private theorem gridAsynGame_pick1_step {I : Cslib.WangTile.SeededInstance}
    {σ : AsynStrategy (gridAsynGame I)} {x : ℕ} {bx : Bool} {y : ℕ} {by_ : Bool}
    {p2 : GridPhase2 I.tiles.length} {k : Fin I.tiles.length}
    (hc : σ.IsConsistent (gridCanonTrace x bx y by_ .ready p2))
    (hpick : GridAct.pick1 k ∈ σ.choose pX1 (gridView1 x y)) :
    σ.IsConsistent (gridCanonTrace x bx y by_ (.picked k) p2) := by
  rw [← canonTrace_mul_pick1]
  refine AsynStrategy.IsConsistent.step hc (runTrace_gridCanonTrace x bx y by_ .ready p2)
    (gridDAA_step_pick1 x bx y by_ p2 k) (Or.inr fun i hi => ?_)
  have hi0 : i = pX1 := by simpa using hi
  subst hi0
  rw [view_pX1_canonTrace_ready]
  exact hpick

private theorem gridAsynGame_pick2_step {I : Cslib.WangTile.SeededInstance}
    {σ : AsynStrategy (gridAsynGame I)} {x : ℕ} {bx : Bool} {y : ℕ} {by_ : Bool}
    {p1 : GridPhase1 I.tiles.length} {k : Fin I.tiles.length}
    (hc : σ.IsConsistent (gridCanonTrace x bx y by_ p1 .ready))
    (hpick : GridAct.pick2 k ∈ σ.choose pX2 (gridView2 (x + bx.toNat) (y + by_.toNat))) :
    σ.IsConsistent (gridCanonTrace x bx y by_ p1 (.picked k)) := by
  rw [← canonTrace_mul_pick2]
  refine AsynStrategy.IsConsistent.step hc (runTrace_gridCanonTrace x bx y by_ p1 .ready)
    (gridDAA_step_pick2 x bx y by_ p1 k) (Or.inr fun i hi => ?_)
  have hi2 : i = pX2 := by simpa using hi
  subst hi2
  rw [view_pX2_canonTrace_ready]
  exact hpick

private theorem gridCanonTrace_inj {m : ℕ} {x' x y' y : ℕ} {bx' bx by' by_ : Bool}
    {p1' p1 : GridPhase1 m} {p2' p2 : GridPhase2 m}
    (he : gridCanonTrace x' bx' y' by' p1' p2' = gridCanonTrace x bx y by_ p1 p2) :
    x' = x ∧ bx' = bx ∧ y' = y ∧ by' = by_ ∧ p1' = p1 ∧ p2' = p2 := by
  have hst : gridCanonState x' bx' y' by' p1' p2' = gridCanonState x bx y by_ p1 p2 := by
    have h1 := runTrace_gridCanonTrace x' bx' y' by' p1' p2'
    rw [he, runTrace_gridCanonTrace] at h1
    exact (Option.some.inj h1).symm
  have hbx : bx' = bx := by
    have h4 := congrFun hst pRx
    rw [gridCanonState_pRx, gridCanonState_pRx] at h4
    cases bx' <;> cases bx <;> simp at h4 ⊢
  have hby : by' = by_ := by
    have h5 := congrFun hst pRy
    rw [gridCanonState_pRy, gridCanonState_pRy] at h5
    cases by' <;> cases by_ <;> simp at h5 ⊢
  have hp1_eq : p1' = p1 := by
    have h0 := congrFun hst pX1
    rw [gridCanonState_pX1, gridCanonState_pX1] at h0
    cases p1' <;> cases p1 <;> dsimp only at h0
    · rfl
    · cases h0
    · cases h0
    · cases h0
    · rfl
    · cases h0
    · cases h0
    · cases h0
    · exact congrArg GridPhase1.picked (X1State.picked.inj h0).2
  have hp2_eq : p2' = p2 := by
    have h2 := congrFun hst pX2
    rw [gridCanonState_pX2, gridCanonState_pX2] at h2
    cases p2' <;> cases p2 <;> dsimp only at h2
    · rfl
    · cases h2
    · cases h2
    · cases h2
    · rfl
    · cases h2
    · cases h2
    · cases h2
    · exact congrArg GridPhase2.picked (X2State.picked.inj h2)
  have hca : ∀ (n : ℕ) (b : Bool) (ny : ℕ) (byy : Bool) (q1 : GridPhase1 m) (q2 : GridPhase2 m),
      (gridCanonTrace n b ny byy q1 q2).count .actA = n := by
    intro n b ny byy q1 q2
    rw [← count_proj_eq_count (p := pX1) (by simp), gridCanonTrace_eq,
      FinTrace.proj_mul, FinTrace.proj_mul, FinTrace.proj_mul, (proj_p2Part_other q2).1,
      List.append_nil, (proj_yPart_other ny byy).1, List.append_nil]
    have hx_p : FinTrace.proj pX1 (xPart (m := m) n b) = List.replicate n .actA := by
      cases b with
      | false => exact (proj_xPart_false n).1
      | true =>
        rw [xPart_true_eq, FinTrace.proj_mul, (proj_xPart_false n).1,
          FinTrace.proj_of_not_mem (by simp [pX1_eq, pX2_eq, pRx_eq]), List.append_nil]
    rw [hx_p, List.count_append, List.count_replicate_self]
    cases q1 with
    | counting => rw [p1Part_counting, FinTrace.proj_one]; simp
    | ready =>
      rw [p1Part_ready, FinTrace.proj_of_mem (by simp)]
      simp
    | picked k =>
      rw [p1Part_picked, FinTrace.proj_mul, FinTrace.proj_of_mem (by simp),
        FinTrace.proj_of_mem (by simp)]
      simp
  have hcb : ∀ (n : ℕ) (b : Bool) (ny : ℕ) (byy : Bool) (q1 : GridPhase1 m) (q2 : GridPhase2 m),
      (gridCanonTrace n b ny byy q1 q2).count .actB = ny := by
    intro n b ny byy q1 q2
    rw [← count_proj_eq_count (p := pY1) (by simp), gridCanonTrace_eq,
      FinTrace.proj_mul, FinTrace.proj_mul, FinTrace.proj_mul, (proj_p2Part_other q2).2.1,
      List.append_nil, (proj_xPart_other n b).1, List.nil_append]
    have hy_p : FinTrace.proj pY1 (yPart (m := m) ny byy) = List.replicate ny .actB := by
      cases byy with
      | false => exact (proj_yPart_false ny).2.1
      | true =>
        rw [yPart_true_eq, FinTrace.proj_mul, (proj_yPart_false ny).2.1,
          FinTrace.proj_of_not_mem (by simp [pY1_eq, pY2_eq, pRy_eq]), List.append_nil]
    rw [hy_p, List.count_append, List.count_replicate_self]
    cases q1 with
    | counting => rw [p1Part_counting, FinTrace.proj_one]; simp
    | ready =>
      rw [p1Part_ready, FinTrace.proj_of_mem (by simp)]
      simp
    | picked k =>
      rw [p1Part_picked, FinTrace.proj_mul, FinTrace.proj_of_mem (by simp),
        FinTrace.proj_of_not_mem (by simp [pX1_eq, pY1_eq])]
      simp
  have hx_eq : x' = x := by
    have h := congrArg (fun t => t.count .actA) he
    rw [hca, hca] at h; exact h
  have hy_eq : y' = y := by
    have h := congrArg (fun t => t.count .actB) he
    rw [hcb, hcb] at h; exact h
  exact ⟨hx_eq, hbx, hy_eq, hby, hp1_eq, hp2_eq⟩

/-- **Main Grid-Game Equivalence**: the 6-process deadlock-free safety asynchronous game
`gridAsynGame I` admits a winning strategy if and only if `I` tiles the first quadrant. -/
theorem gridAsynGame_hasWinningStrategy_iff (I : Cslib.WangTile.SeededInstance) :
    (gridAsynGame I).HasWinningStrategy ↔ Cslib.WangTile.TilesQuadrant I := by
  rw [AsynGame.hasWinningStrategy_iff]
  constructor
  · rintro ⟨σ, hwin⟩
    have hinit_safe : gridInit I.tiles.length ∈ gridSafe I :=
      gridAsynGame_safe_of_consistent hwin AsynStrategy.IsConsistent.one
        ((gridDAA _).runTrace_one _)
    have hseed_mem : I.seed ∈ I.tiles := (gridSafe_iff I _).1 hinit_safe |>.1
    obtain ⟨k₀, hk₀_lt, _⟩ := List.mem_iff_getElem.1 hseed_mem
    let k0 : Fin I.tiles.length := ⟨k₀, hk₀_lt⟩
    have hex1 : ∀ x y : ℕ, ∃ k₁ : Fin I.tiles.length,
        GridAct.pick1 k₁ ∈ σ.choose pX1 (gridView1 x y) := by
      intro x y
      by_contra hnone
      push Not at hnone
      have ht_cons := gridAsynGame_ready_consistent σ x false y false
      by_cases hex2 : ∃ k₂ : Fin I.tiles.length,
          GridAct.pick2 k₂ ∈ σ.choose pX2 (gridView2 x y)
      · obtain ⟨k₂, hk₂⟩ := hex2
        have ht'_cons : σ.IsConsistent (gridCanonTrace x false y false .ready (.picked k₂)) :=
          gridAsynGame_pick2_step ht_cons (by simpa using hk₂)
        have hterm : ∀ a : GridAct I.tiles.length,
            ¬ σ.IsConsistent
                (gridCanonTrace x false y false .ready (.picked k₂) * FinTrace.of a) := by
          intro a ha
          obtain ⟨⟨s₁, s₂, hrun1, hstep1⟩, hallow⟩ := (σ.isConsistent_mul_of_iff ht'_cons a).1 ha
          change (gridDAA I.tiles.length).runTrace (gridInit I.tiles.length) _ = some s₁ at hrun1
          rw [runTrace_gridCanonTrace] at hrun1
          have hs1 := Option.some.inj hrun1
          subst hs1
          change (gridDAA I.tiles.length).globalStep a _ = some s₂ at hstep1
          cases a with
          | actC => exact absurd (gridDAA_step_actC_eq_some_iff.1 hstep1).2.1 (by simp)
          | actA => exact absurd (gridDAA_step_actA_eq_some_iff.1 hstep1).1 (by simp)
          | actD => exact absurd (gridDAA_step_actD_eq_some_iff.1 hstep1).2.1 (by simp)
          | actB => exact absurd (gridDAA_step_actB_eq_some_iff.1 hstep1).1 (by simp)
          | sync1 => exact absurd (gridDAA_step_sync1_eq_some_iff.1 hstep1).1 (by simp)
          | sync2 => exact absurd (gridDAA_step_sync2_eq_some_iff.1 hstep1).1 (by simp)
          | pick2 _ => exact absurd (gridDAA_step_pick2_eq_some_iff.1 hstep1).1 (by simp)
          | pick1 k =>
            rcases hallow with henv | hsys
            · exact ((gridIsEnv_iff _).1 henv).1 k rfl
            · have hmem := hsys pX1 (by simp)
              rw [view_pX1_canonTrace_ready] at hmem
              exact hnone k hmem
        have hmax := σ.isMaximalConforming_principal_of_terminal ht'_cons hterm
        have hdead := ((AsynGame.isWinningStrategy_iff (gridAsynGame I) σ).1 hwin _ hmax).2
        have hen : (gridDAA I.tiles.length).enabled
            (gridCanonState x false y false .ready (.picked k₂)) (.pick1 k0) :=
          ((gridDAA _).enabled_iff_exists_globalStep _ _).2 ⟨_, gridDAA_step_pick1 _ _ _ _ _ k0⟩
        exact hdead _ rfl _ (runTrace_gridCanonTrace x false y false .ready (.picked k₂))
          (.pick1 k0) hen
      · push Not at hex2
        have hterm : ∀ a : GridAct I.tiles.length,
            ¬ σ.IsConsistent (gridCanonTrace x false y false .ready .ready * FinTrace.of a) := by
          intro a ha
          obtain ⟨⟨s₁, s₂, hrun1, hstep1⟩, hallow⟩ := (σ.isConsistent_mul_of_iff ht_cons a).1 ha
          change (gridDAA I.tiles.length).runTrace (gridInit I.tiles.length) _ = some s₁ at hrun1
          rw [runTrace_gridCanonTrace] at hrun1
          have hs1 := Option.some.inj hrun1
          subst hs1
          change (gridDAA I.tiles.length).globalStep a _ = some s₂ at hstep1
          cases a with
          | actC => exact absurd (gridDAA_step_actC_eq_some_iff.1 hstep1).2.1 (by simp)
          | actA => exact absurd (gridDAA_step_actA_eq_some_iff.1 hstep1).1 (by simp)
          | actD => exact absurd (gridDAA_step_actD_eq_some_iff.1 hstep1).2.1 (by simp)
          | actB => exact absurd (gridDAA_step_actB_eq_some_iff.1 hstep1).1 (by simp)
          | sync1 => exact absurd (gridDAA_step_sync1_eq_some_iff.1 hstep1).1 (by simp)
          | sync2 => exact absurd (gridDAA_step_sync2_eq_some_iff.1 hstep1).1 (by simp)
          | pick1 k =>
            rcases hallow with henv | hsys
            · exact ((gridIsEnv_iff _).1 henv).1 k rfl
            · have hmem := hsys pX1 (by simp)
              rw [view_pX1_canonTrace_ready] at hmem
              exact hnone k hmem
          | pick2 k =>
            rcases hallow with henv | hsys
            · exact ((gridIsEnv_iff _).1 henv).2 k rfl
            · have hmem := hsys pX2 (by simp)
              rw [view_pX2_canonTrace_ready] at hmem
              exact hex2 k (by simpa using hmem)
        have hmax := σ.isMaximalConforming_principal_of_terminal ht_cons hterm
        have hdead := ((AsynGame.isWinningStrategy_iff (gridAsynGame I) σ).1 hwin _ hmax).2
        have hen : (gridDAA I.tiles.length).enabled
            (gridCanonState x false y false .ready .ready) (.pick1 k0) :=
          ((gridDAA _).enabled_iff_exists_globalStep _ _).2 ⟨_, gridDAA_step_pick1 _ _ _ _ _ k0⟩
        exact hdead _ rfl _ (runTrace_gridCanonTrace x false y false .ready .ready) (.pick1 k0) hen
    choose k1 hk1 using hex1
    have hex2 : ∀ x y : ℕ, ∃ k₂ : Fin I.tiles.length,
        GridAct.pick2 k₂ ∈ σ.choose pX2 (gridView2 x y) := by
      intro x y
      by_contra hnone
      push Not at hnone
      have ht_cons := gridAsynGame_ready_consistent σ x false y false
      have ht'_cons : σ.IsConsistent (gridCanonTrace x false y false (.picked (k1 x y)) .ready) :=
        gridAsynGame_pick1_step ht_cons (hk1 x y)
      have hterm : ∀ a : GridAct I.tiles.length,
          ¬ σ.IsConsistent
              (gridCanonTrace x false y false (.picked (k1 x y)) .ready * FinTrace.of a) := by
        intro a ha
        obtain ⟨⟨s₁, s₂, hrun1, hstep1⟩, hallow⟩ := (σ.isConsistent_mul_of_iff ht'_cons a).1 ha
        change (gridDAA I.tiles.length).runTrace (gridInit I.tiles.length) _ = some s₁ at hrun1
        rw [runTrace_gridCanonTrace] at hrun1
        have hs1 := Option.some.inj hrun1
        subst hs1
        change (gridDAA I.tiles.length).globalStep a _ = some s₂ at hstep1
        cases a with
        | actC => exact absurd (gridDAA_step_actC_eq_some_iff.1 hstep1).2.1 (by simp)
        | actA => exact absurd (gridDAA_step_actA_eq_some_iff.1 hstep1).1 (by simp)
        | actD => exact absurd (gridDAA_step_actD_eq_some_iff.1 hstep1).2.1 (by simp)
        | actB => exact absurd (gridDAA_step_actB_eq_some_iff.1 hstep1).1 (by simp)
        | sync1 => exact absurd (gridDAA_step_sync1_eq_some_iff.1 hstep1).1 (by simp)
        | sync2 => exact absurd (gridDAA_step_sync2_eq_some_iff.1 hstep1).1 (by simp)
        | pick1 _ => exact absurd (gridDAA_step_pick1_eq_some_iff.1 hstep1).1 (by simp)
        | pick2 k =>
          rcases hallow with henv | hsys
          · exact ((gridIsEnv_iff _).1 henv).2 k rfl
          · have hmem := hsys pX2 (by simp)
            rw [view_pX2_canonTrace_ready] at hmem
            exact hnone k (by simpa using hmem)
      have hmax := σ.isMaximalConforming_principal_of_terminal ht'_cons hterm
      have hdead := ((AsynGame.isWinningStrategy_iff (gridAsynGame I) σ).1 hwin _ hmax).2
      have hen : (gridDAA I.tiles.length).enabled
          (gridCanonState x false y false (.picked (k1 x y)) .ready) (.pick2 k0) :=
        ((gridDAA _).enabled_iff_exists_globalStep _ _).2 ⟨_, gridDAA_step_pick2 _ _ _ _ _ k0⟩
      exact hdead _ rfl _ (runTrace_gridCanonTrace x false y false (.picked (k1 x y)) .ready)
        (.pick2 k0) hen
    choose k2 hk2 using hex2
    have heq12 : ∀ x y : ℕ, I.tiles[k1 x y] = I.tiles[k2 x y] := by
      intro x y
      have h1 := gridAsynGame_pick1_step (gridAsynGame_ready_consistent σ x false y false) (hk1 x y)
      have h2 := gridAsynGame_pick2_step h1 (by simpa using hk2 x y)
      have hsafe := (gridSafe_iff I _).1
        (gridAsynGame_safe_of_consistent hwin h2 (runTrace_gridCanonTrace _ _ _ _ _ _))
      have hmatch := hsafe.2.2 (x == 0 && y == 0) (k1 x y) (k2 x y)
        (gridCanonState_pX1 _ _ _ _ _ _) (gridCanonState_pX2 _ _ _ _ _ _)
      simpa [gridCanonState_pRx, gridCanonState_pRy] using hmatch
    refine ⟨fun x y => I.tiles[k1 x y], ?_, fun x y => ⟨List.getElem_mem _, ?_, ?_⟩⟩
    · have h1 := gridAsynGame_pick1_step (gridAsynGame_ready_consistent σ 0 false 0 false) (hk1 0 0)
      have hsafe := (gridSafe_iff I _).1
        (gridAsynGame_safe_of_consistent hwin h1 (runTrace_gridCanonTrace _ _ _ _ _ _))
      exact hsafe.2.1 (k1 0 0) (gridCanonState_pX1 _ _ _ _ _ _)
    · have h1 := gridAsynGame_pick1_step (gridAsynGame_ready_consistent σ x true y false) (hk1 x y)
      have h2 := gridAsynGame_pick2_step h1 (by simpa using hk2 (x + 1) y)
      have hsafe := (gridSafe_iff I _).1
        (gridAsynGame_safe_of_consistent hwin h2 (runTrace_gridCanonTrace _ _ _ _ _ _))
      have hmatch := hsafe.2.2 (x == 0 && y == 0) (k1 x y) (k2 (x + 1) y)
        (gridCanonState_pX1 _ _ _ _ _ _) (gridCanonState_pX2 _ _ _ _ _ _)
      simpa [gridCanonState_pRx, gridCanonState_pRy, heq12 (x + 1) y] using hmatch
    · have h1 := gridAsynGame_pick1_step (gridAsynGame_ready_consistent σ x false y true) (hk1 x y)
      have h2 := gridAsynGame_pick2_step h1 (by simpa using hk2 x (y + 1))
      have hsafe := (gridSafe_iff I _).1
        (gridAsynGame_safe_of_consistent hwin h2 (runTrace_gridCanonTrace _ _ _ _ _ _))
      have hmatch := hsafe.2.2 (x == 0 && y == 0) (k1 x y) (k2 x (y + 1))
        (gridCanonState_pX1 _ _ _ _ _ _) (gridCanonState_pX2 _ _ _ _ _ _)
      simpa [gridCanonState_pRx, gridCanonState_pRy, heq12 x (y + 1)] using hmatch
  · rintro ⟨f, h00, htile⟩
    have hex_idx : ∀ x y : ℕ, ∃ k : Fin I.tiles.length, I.tiles[k] = f x y := by
      intro x y
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.1 (htile x y).1
      exact ⟨⟨k, hk⟩, heq⟩
    choose idx hidx using hex_idx
    have hseed_mem : I.seed ∈ I.tiles := h00 ▸ (htile 0 0).1
    let σ : AsynStrategy (gridAsynGame I) :=
      { choose := fun p t =>
          match p with
          | ⟨0, _⟩ =>
            {GridAct.pick1 (idx ((t.view {pX1}).count .actA) ((t.view {pX1}).count .actB))}
          | ⟨2, _⟩ =>
            {GridAct.pick2 (idx ((t.view {pX2}).count .actC) ((t.view {pX2}).count .actD))}
          | _ => ∅
        choose_subset := by
          intro ⟨p, hp⟩ t a ha
          match p, hp with
          | 0, _ =>
            have ha' : a = GridAct.pick1 _ := Set.mem_singleton_iff.1 ha
            rw [ha']; simp [pX1_eq]
          | 2, _ =>
            have ha' : a = GridAct.pick2 _ := Set.mem_singleton_iff.1 ha
            rw [ha']; simp [pX2_eq]
          | 1, _ | 3, _ | 4, _ | 5, _ => cases ha
        choose_view := by
          intro p t
          rcases gridProc_cases p with rfl | rfl | rfl | rfl | rfl | rfl
          · change ({GridAct.pick1 _} : Set _) = ({GridAct.pick1 _} : Set _)
            rw [FinTrace.view_view]
          · rfl
          · change ({GridAct.pick2 _} : Set _) = ({GridAct.pick2 _} : Set _)
            rw [FinTrace.view_view]
          · rfl
          · rfl
          · rfl }
    have hcons_inv : ∀ t : FinTrace (gridAlpha I.tiles.length), σ.IsConsistent t →
        ∀ (x : ℕ) (bx : Bool) (y : ℕ) (by_ : Bool)
          (p1 : GridPhase1 I.tiles.length) (p2 : GridPhase2 I.tiles.length),
          t = gridCanonTrace x bx y by_ p1 p2 →
          (∀ k₁, p1 = .picked k₁ → k₁ = idx x y) ∧
          (∀ k₂, p2 = .picked k₂ → k₂ = idx (x + bx.toNat) (y + by_.toNat)) := by
      intro t ht
      induction ht with
      | one =>
        intro x bx y by_ p1 p2 heq
        have hpX1 := congrArg (FinTrace.proj pX1) heq
        have hpX2 := congrArg (FinTrace.proj pX2) heq
        constructor
        · intro k₁ hk₁
          subst hk₁
          rw [FinTrace.proj_one, gridCanonTrace_eq, p1Part_picked, FinTrace.proj_mul,
            FinTrace.proj_mul, FinTrace.proj_mul, FinTrace.proj_mul, (proj_p2Part_other p2).1,
            List.append_nil, FinTrace.proj_of_mem (by simp),
            FinTrace.proj_of_mem (by simp)] at hpX1
          have hlen := congrArg List.length hpX1
          simp at hlen
        · intro k₂ hk₂
          subst hk₂
          rw [FinTrace.proj_one, gridCanonTrace_eq, p2Part_picked, FinTrace.proj_mul,
            FinTrace.proj_mul, FinTrace.proj_mul, FinTrace.proj_mul,
            FinTrace.proj_of_mem (by simp),
            FinTrace.proj_of_mem (by simp)] at hpX2
          have hlen := congrArg List.length hpX2
          simp at hlen
      | @step u a s₁ s₂ hu hrun hstep hallow ih =>
        intro x bx y by_ p1 p2 heq
        change (gridDAA I.tiles.length).runTrace (gridInit I.tiles.length) u = some s₁ at hrun
        obtain ⟨x0, bx0, y0, by0, p10, p20, hu_eq, hs1_eq⟩ := exists_canon_of_runTrace hrun
        obtain ⟨ih1, ih2⟩ := ih x0 bx0 y0 by0 p10 p20 hu_eq
        subst hs1_eq
        change (gridDAA I.tiles.length).globalStep a _ = some s₂ at hstep
        cases a with
        | actC =>
          obtain ⟨rfl, rfl, _⟩ := gridDAA_step_actC_eq_some_iff.1 hstep
          rw [hu_eq, canonTrace_mul_actC] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := gridCanonTrace_inj heq
          exact ⟨ih1, (fun _ h => by cases h)⟩
        | actA =>
          obtain ⟨rfl, rfl, _⟩ := gridDAA_step_actA_eq_some_iff.1 hstep
          rw [hu_eq, canonTrace_mul_actA] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := gridCanonTrace_inj heq
          exact ⟨(fun _ h => by cases h), fun k₂ hk₂ => by simpa using ih2 k₂ hk₂⟩
        | actD =>
          obtain ⟨rfl, rfl, _⟩ := gridDAA_step_actD_eq_some_iff.1 hstep
          rw [hu_eq, canonTrace_mul_actD] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := gridCanonTrace_inj heq
          exact ⟨ih1, (fun _ h => by cases h)⟩
        | actB =>
          obtain ⟨rfl, rfl, _⟩ := gridDAA_step_actB_eq_some_iff.1 hstep
          rw [hu_eq, canonTrace_mul_actB] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := gridCanonTrace_inj heq
          exact ⟨(fun _ h => by cases h), fun k₂ hk₂ => by simpa using ih2 k₂ hk₂⟩
        | sync1 =>
          obtain ⟨rfl, _⟩ := gridDAA_step_sync1_eq_some_iff.1 hstep
          rw [hu_eq, canonTrace_mul_sync1] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := gridCanonTrace_inj heq
          exact ⟨(fun _ h => by cases h), ih2⟩
        | sync2 =>
          obtain ⟨rfl, _⟩ := gridDAA_step_sync2_eq_some_iff.1 hstep
          rw [hu_eq, canonTrace_mul_sync2] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := gridCanonTrace_inj heq
          exact ⟨ih1, (fun _ h => by cases h)⟩
        | pick1 k =>
          obtain ⟨rfl, _⟩ := gridDAA_step_pick1_eq_some_iff.1 hstep
          rw [hu_eq, canonTrace_mul_pick1] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := gridCanonTrace_inj heq
          rcases hallow with henv | hsys
          · exact False.elim (((gridIsEnv_iff _).1 henv).1 k rfl)
          · have hmem := hsys pX1 (by simp)
            rw [hu_eq, view_pX1_canonTrace_ready] at hmem
            change GridAct.pick1 k ∈ ({GridAct.pick1 (idx _ _)} : Set _) at hmem
            have hk_eq := GridAct.pick1.inj (Set.mem_singleton_iff.1 hmem)
            rw [view_pX1_gridView1, count_actA_gridView1, count_actB_gridView1] at hk_eq
            exact ⟨fun k₁ hk₁ => (GridPhase1.picked.inj hk₁) ▸ hk_eq, ih2⟩
        | pick2 k =>
          obtain ⟨rfl, _⟩ := gridDAA_step_pick2_eq_some_iff.1 hstep
          rw [hu_eq, canonTrace_mul_pick2] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := gridCanonTrace_inj heq
          rcases hallow with henv | hsys
          · exact False.elim (((gridIsEnv_iff _).1 henv).2 k rfl)
          · have hmem := hsys pX2 (by simp)
            rw [hu_eq, view_pX2_canonTrace_ready] at hmem
            change GridAct.pick2 k ∈ ({GridAct.pick2 (idx _ _)} : Set _) at hmem
            have hk_eq := GridAct.pick2.inj (Set.mem_singleton_iff.1 hmem)
            rw [view_pX2_gridView2, count_actC_gridView2, count_actD_gridView2] at hk_eq
            exact ⟨ih1, fun k₂ hk₂ => (GridPhase2.picked.inj hk₂) ▸ hk_eq⟩
    refine ⟨σ, (AsynGame.isWinningStrategy_iff (gridAsynGame I) σ).2 fun T hmax => ?_⟩
    obtain ⟨hconf, hmax_sub⟩ := (AsynStrategy.isMaximalConforming_iff σ T).1 hmax
    constructor
    · intro t htT s hrun
      have ht_cons := (AsynStrategy.conforms_iff σ T).1 hconf t htT
      obtain ⟨x, bx, y, by_, p1, p2, ht_eq, hs_eq⟩ := exists_canon_of_runTrace hrun
      obtain ⟨hk1, hk2⟩ := hcons_inv t ht_cons x bx y by_ p1 p2 ht_eq
      subst hs_eq
      refine (gridSafe_iff I _).2 ⟨hseed_mem, ?_, ?_⟩
      · intro k₁ hpick
        rw [gridCanonState_pX1] at hpick
        cases p1 with
        | counting | ready => cases hpick
        | picked k =>
          dsimp only at hpick
          obtain ⟨hxy, hkeq⟩ := X1State.picked.inj hpick
          subst hkeq
          obtain ⟨hx0, hy0⟩ := Bool.and_eq_true_iff.1 hxy
          rw [beq_iff_eq.1 hx0, beq_iff_eq.1 hy0] at hk1
          rw [hk1 k rfl, hidx, h00]
      · intro o k₁ k₂ hp1 hp2
        rw [gridCanonState_pX1] at hp1
        rw [gridCanonState_pX2] at hp2
        cases p1 with
        | counting | ready => cases hp1
        | picked k₁' =>
          cases p2 with
          | counting | ready => cases hp2
          | picked k₂' =>
            dsimp only at hp1 hp2
            obtain ⟨_, hk1eq⟩ := X1State.picked.inj hp1
            have hk2eq := X2State.picked.inj hp2
            rw [← hk1eq, ← hk2eq]
            rw [hk1 k₁' rfl, hk2 k₂' rfl, gridCanonState_pRx, gridCanonState_pRy]
            cases bx <;> cases by_ <;>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
                Nat.add_zero, hidx]
            · exact (htile x y).2.2
            · exact (htile x y).2.1
    · intro t hT_eq s hrun a hen
      have ht_cons : σ.IsConsistent t :=
        (AsynStrategy.conforms_iff σ T).1 hconf t (hT_eq ▸ TraceIdeal.self_mem_principal t)
      have hcontra : ∀ b : GridAct I.tiles.length, σ.IsConsistent (t * FinTrace.of b) → False := by
        intro b hb
        have hconf_ext : σ.Conforms (TraceIdeal.principal (t * FinTrace.of b)) :=
          (AsynStrategy.conforms_iff σ _).2 fun u hu =>
            AsynStrategy.isConsistent_down_closed hb (TraceIdeal.mem_principal_iff.1 hu)
        have hsub : T.mem ⊆ (TraceIdeal.principal (t * FinTrace.of b)).mem := by
          rw [hT_eq]
          intro u hu
          exact TraceIdeal.mem_principal_iff.2
            (le_trans (TraceIdeal.mem_principal_iff.1 hu) (FinTrace.le_mul_right t _))
        have hback := hmax_sub _ hconf_ext hsub (TraceIdeal.self_mem_principal _)
        rw [hT_eq, TraceIdeal.mem_principal_iff] at hback
        have hlen := FinTrace.length_le_of_le hback
        rw [FinTrace.length_mul, FinTrace.length_of] at hlen
        omega
      by_cases henv : gridIsEnv a
      · obtain ⟨s', hs'⟩ := ((gridDAA _).enabled_iff_exists_globalStep s a).1 hen
        exact hcontra a (AsynStrategy.IsConsistent.step ht_cons hrun hs' (Or.inl henv))
      · obtain ⟨x, bx, y, by_, p1, p2, ht_eq, hs_eq⟩ := exists_canon_of_runTrace hrun
        subst hs_eq
        cases a with
        | actC | actA | actD | actB | sync1 | sync2 =>
          exact henv ((gridIsEnv_iff _).2 ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
        | pick1 _ =>
          obtain ⟨s', hs'⟩ := ((gridDAA _).enabled_iff_exists_globalStep _ _).1 hen
          obtain ⟨rfl, _⟩ := gridDAA_step_pick1_eq_some_iff.1 hs'
          let k := idx x y
          have hstep := gridDAA_step_pick1 x bx y by_ p2 k
          refine hcontra (.pick1 k) (AsynStrategy.IsConsistent.step ht_cons hrun hstep
            (Or.inr fun i hi => ?_))
          have hi0 : i = pX1 := by simpa using hi
          subst hi0
          rw [ht_eq, view_pX1_canonTrace_ready]
          change GridAct.pick1 k ∈ ({GridAct.pick1 (idx _ _)} : Set _)
          rw [view_pX1_gridView1, count_actA_gridView1, count_actB_gridView1]
          exact Set.mem_singleton _
        | pick2 _ =>
          obtain ⟨s', hs'⟩ := ((gridDAA _).enabled_iff_exists_globalStep _ _).1 hen
          obtain ⟨rfl, _⟩ := gridDAA_step_pick2_eq_some_iff.1 hs'
          let k := idx (x + bx.toNat) (y + by_.toNat)
          have hstep := gridDAA_step_pick2 x bx y by_ p1 k
          refine hcontra (.pick2 k) (AsynStrategy.IsConsistent.step ht_cons hrun hstep
            (Or.inr fun i hi => ?_))
          have hi2 : i = pX2 := by simpa using hi
          subst hi2
          rw [ht_eq, view_pX2_canonTrace_ready]
          change GridAct.pick2 k ∈ ({GridAct.pick2 (idx _ _)} : Set _)
          rw [view_pX2_gridView2, count_actC_gridView2, count_actD_gridView2]
          exact Set.mem_singleton _

/-! ### Unconditional Non-Degenerate Witness for Grid and Translated ATS Games -/

/-- A concrete monochromatic seeded Wang-tiling instance witnessing non-vacuity of the 6-process
asynchronous game and its translated ATS safety game. -/
def unitSeededInstance : Cslib.WangTile.SeededInstance :=
  ⟨[⟨0, 0, 0, 0⟩], ⟨0, 0, 0, 0⟩⟩

theorem tilesQuadrant_unitSeededInstance :
    Cslib.WangTile.TilesQuadrant unitSeededInstance :=
  ⟨fun _ _ => ⟨0, 0, 0, 0⟩, rfl, fun _ _ => ⟨List.mem_singleton_self _, rfl, rfl⟩⟩

/-- Non-vacuity witness: both `gridAsynGame unitSeededInstance` and its pure global safety ATS
translation admit winning strategies on a genuine 6-process distributed architecture. -/
theorem gridAsynGame_nonvacuous :
    (gridAsynGame unitSeededInstance).HasWinningStrategy ∧
    (asynToATS_safety (gridDAA unitSeededInstance.tiles.length)
      (gridInit unitSeededInstance.tiles.length) gridIsEnv
      (gridSafe unitSeededInstance)).HasWinningStrategy := by
  have h1 : (gridAsynGame unitSeededInstance).HasWinningStrategy :=
    (gridAsynGame_hasWinningStrategy_iff unitSeededInstance).2 tilesQuadrant_unitSeededInstance
  exact ⟨h1, (asyn_lt_ats_deadlockFree_safety (gridDAA unitSeededInstance.tiles.length)
    (gridInit unitSeededInstance.tiles.length) gridIsEnv (gridSafe unitSeededInstance)).1 h1⟩

end

end Papers.arxiv_2410_04420
