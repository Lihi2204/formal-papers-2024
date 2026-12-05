module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MIT Hardness Group, Erik D. Demaine, Lilly
   Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat, "You Can't Solve These Super Mario Bros.
   Levels: Undecidable Mario Games", arXiv:2405.10546, https://arxiv.org/abs/2405.10546, DOI:
   https://doi.org/10.1016/j.tcs.2025.115549. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10546.NSMBSoundnessEnemy
public import Papers.arxiv_2405_10546.NSMBSoundnessPlayerRow0End
public import Papers.arxiv_2405_10546.NSMBSoundnessPlayerGrid

/-!
# NSMB Compilation Soundness (Section 3, Theorem 3.1)

Combines the initial, spawn, enemy, row-0 player, and grid player invariant preservation lemmas to
prove trace preservation (`nsmbSoundInv_trace`) and soundness of `compileToNsmb`
(`compileToNsmb_sound`).
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbSoundness

/-- Any valid single transition in `compileToNsmb game prob` preserves `NsmbSoundInv`. -/
theorem nsmbSoundInv_step (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (s s' : NsmbState) (hinv : NsmbSoundInv prob s)
    (hst : nsmbStepBool (compileToNsmb game prob) s s' = true) :
    NsmbSoundInv prob s' := by
  simp only [nsmbStepBool_eq] at hst
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at hst
  rcases hst with (⟨p, hadj, ⟨hopen, _⟩, hpx, hpy, hgs, hevs⟩ |
      ⟨⟨hpx, hpy⟩, p, hsp, ⟨⟨hfreeG, hfreeP⟩, hopen⟩, hgs, hevs⟩) |
      ⟨⟨hpx, hpy⟩, i, hi, d, hadj, hcond⟩
  · cases s'
    dsimp only at hpx hpy hgs hevs
    subst hpx hpy hgs hevs
    by_cases hlt16 : s.py < 16
    · exact nsmbSoundInv_player_row0 game prob s hlt16 p.1 p.2 hadj hopen hinv
    · exact nsmbSoundInv_player_grid game prob s hlt16 p.1 p.2 hadj hopen hinv
  · cases s'
    dsimp only at hpx hpy hgs hevs
    subst hpx hpy hgs hevs
    exact nsmbSoundInv_spawn game prob s p hinv hsp hfreeG hfreeP hopen
  · simp only [List.mem_range] at hi
    rcases d with ⟨nx, ny, isVert⟩
    have hgi : s.goombas[i]?.getD (0, 0) = s.goombas[i] := by
      rw [List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hgi] at hadj
    rcases hcond with ⟨⟨⟨⟨hopen, hfreeP⟩, hnosp⟩, hocc⟩, hgs, hevs⟩
    cases s'
    dsimp only at hpx hpy hgs hevs
    subst hpx hpy hgs hevs
    exact nsmbSoundInv_enemy game prob s i nx ny isVert hinv hi hadj hopen hfreeP hnosp hocc

/-- Multi-step valid execution traces from a sound state preserve `NsmbSoundInv`. -/
theorem nsmbSoundInv_trace (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (tr : List NsmbState) (s : NsmbState) (hinv : NsmbSoundInv prob s)
    (hv : validNsmbTrace (compileToNsmb game prob) s tr = true) :
    NsmbSoundInv prob (tr.getLastD s) := by
  induction tr generalizing s with
  | nil => exact hinv
  | cons a rest ih =>
    simp only [validNsmbTrace_cons, Bool.and_eq_true] at hv
    have hinv_a := nsmbSoundInv_step game prob s a hinv hv.1
    have hlast : (a :: rest).getLastD s = rest.getLastD a := by
      cases rest <;> rfl
    rw [hlast]
    exact ih a hinv_a hv.2

/-- Soundness of `compileToNsmb`: if the compiled NSMB level is goal-reachable, then the input
`Inc[1,2]-DecNZ[1,2]-PZ` problem is reachable. -/
theorem compileToNsmb_sound (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc) :
    NsmbReachable game (compileToNsmb game prob) →
    GadgetReach (incDecNZPZInterval 1 2 1 2) prob := by
  rintro ⟨_, tr, hval, hpx, hpy⟩
  have hinv := nsmbSoundInv_trace game prob tr (nsmbInitState (compileToNsmb game prob))
    (nsmbSoundInv_init game prob) hval
  simp only [compileToNsmb_eq] at hpx hpy
  exact nsmbSoundInv_goal game prob _ hinv hpx hpy

end NsmbSoundness

end Papers.arxiv_2405_10546
