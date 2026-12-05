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

public import Papers.arxiv_2405_10546.NSMBCompleteness

/-!
# New Super Mario Bros. Wire, Crossover, and Port Traversals

Proves completeness of horizontal rail walks, vertical crossover corridor traversals, undirected
edge corridor traversals, and gadget port entry/exit traversals for `compileToNsmb`.
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbHorizontalWalks

private lemma goodEvs_core (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (evs : List ℕ)
    (h : GoodEvs prob qs evs) (k : ℕ) (hk : k < prob.system.gadgets.length) :
    evGad k 0 ∉ evs ∧ evGad k 1 ∉ evs ∧ evGad k 3 ∉ evs ∧ evGad k 4 ∉ evs :=
  ⟨(h k hk).1, (h k hk).2.1, (h k hk).2.2.1, (h k hk).2.2.2.1⟩

private lemma not_isXoverCell_bounds (prob : ReachProblem ℕ IncDecNZPZLoc) (c v : ℕ)
    (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob) (hnotX : ¬ IsXoverCell prob c v) :
    (c ≤ 6 * prob.system.gadgets.length →
      v ≥ (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
        (nsmbPortOfIdx ((c - 1) % 6))) ∧
    (6 * prob.system.gadgets.length + 1 ≤ c →
      let m := c - (1 + 6 * prob.system.gadgets.length)
      let e := prob.system.edges[m]?.getD (0, 0)
      ¬(min e.1 e.2 < v ∧ v < max e.1 e.2)) := by
  simp only [IsXoverCell_eq, nsmbColsMax_eq] at hnotX hcC
  constructor
  · intro h1; by_contra hlt; apply hnotX; left; exact ⟨hc1, h1, by omega⟩
  · intro h2; dsimp only; intro hlo; exact hnotX (Or.inr ⟨h2, by omega, hlo⟩)

theorem nsmb_crossCell_right (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (c v : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob)
    (hv : v < maxVertexBound prob) (hpx : s.px = 16 * c - 1) (hpy : s.py = 16 * (v + 1) + 8)
    (hg : GoodGoombas prob qs s) (hev : GoodEvs prob qs s.activeEvents) :
    ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = 16 * c + 15 ∧ s'.py = 16 * (v + 1) + 8 ∧
      GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  by_cases hxov : IsXoverCell prob c v
  · obtain ⟨s0, hr0, hx0, hy0, hg0, hev0⟩ := nsmb_walkRowRange_right game prob qs v
      (16 * c - 1) 1 hv (by omega)
      (fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; rw [show 16 * c - 1 + 0 + 1 = 16 * c + 0 by omega]
        exact nsmbTileAt_xover_horiz prob c v 0 hc1 hcC (by omega) (by omega) (by omega))
      s hpx hpy hg hev
    have hopen1 : nsmbTileBlocking (compileToNsmb game prob) s0.activeEvents
        (s0.px + 1, s0.py) = false := by
      rw [show s0.px + 1 = 16 * c + 1 by omega, hy0]
      exact nsmbTileBlocking_compile_air game prob s0.activeEvents (by omega) (by omega)
        (nsmbTileAt_xover_horiz prob c v 1 hc1 hcC (by omega) (by omega) (by omega))
    have hst1 := nsmb_step_x_right game prob qs s0 v hg0 (goodEvs_core prob qs _ hev0) hy0 hopen1
    rcases hst1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
    let s1 := stepPlayerState (compileToNsmb game prob) s0 (s0.px + 1, s0.py)
    have hx1' : s1.px = s0.px + 1 := hx1
    have hy1' : s1.py = s0.py := hy1
    have hctrl1 : (⟨16 * c + 1, 16 * (v + 1) + 8, evXover prob c (v + 1),
        false, true, false⟩ : NsmbLocCtrl) ∈ (compileToNsmb game prob).locCtrls :=
      xoverCtrl_mem_of_isXoverCell game prob hxov _ (by simp [nsmbXoverCtrls_eq])
    have hclr1 : evXover prob c (v + 1) ∉ s1.activeEvents := by
      have hm := mem_stepPlayer_y_ge_16_match game prob s0
        ⟨16 * c + 1, 16 * (v + 1) + 8, evXover prob c (v + 1), false, true, false⟩
        hctrl1 rfl (by dsimp only; omega) (evXover_not_zone game prob c (v + 1))
      have heqp : (s0.px + 1, s0.py) = (16 * c + 1, 16 * (v + 1) + 8) := by
        rw [hx0, hy0]; exact Prod.ext (by omega) rfl
      intro hmem
      have hmem' : evXover prob c (v + 1) ∈ (stepPlayerState (compileToNsmb game prob) s0
          (16 * c + 1, 16 * (v + 1) + 8)).activeEvents := by
        dsimp only [s1] at hmem; rwa [← heqp]
      exact Bool.noConfusion (hm.1 hmem')
    have hopen2 : nsmbTileBlocking (compileToNsmb game prob) s1.activeEvents
        (s1.px + 1, s1.py) = false := by
      rw [show s1.px + 1 = 16 * c + 2 by omega, show s1.py = 16 * (v + 1) + 8 by omega]
      exact nsmbTileBlocking_compile_ev game prob s1.activeEvents (by omega) (by omega)
        (nsmbTileAt_xover_door_horiz prob c v 2 hc1 hcC hxov (Or.inl rfl))
        (by simp [hclr1])
    have hst2 := nsmb_step_x_right game prob qs s1 v hg1 (goodEvs_core prob qs _ hev1)
      (by omega) hopen2
    rcases hst2 with ⟨hr2, hx2, hy2, hg2, hev2⟩
    let s2 := stepPlayerState (compileToNsmb game prob) s1 (s1.px + 1, s1.py)
    have hx2' : s2.px = s1.px + 1 := hx2
    have hy2' : s2.py = s1.py := hy2
    have hclr2 : evXover prob c (v + 1) ∉ s2.activeEvents := by
      rw [mem_stepPlayer_y_ge_16_nonEvGad game prob s1 (s1.px + 1) s1.py
        (evXover prob c (v + 1)) (by omega) (evXover_not_zone game prob c (v + 1))
        (evXover_not_locCtrl_of game prob c (v + 1) (by omega) (s1.px + 1) s1.py
          (by omega) (by omega) (Or.inl (by omega)))]
      exact hclr1
    obtain ⟨s3, hr3, hx3, hy3, hg3, hev3, hclr3⟩ :=
      nsmb_walkRowRange_right_preserves_ev game prob qs v (16 * c + 2) 10
        (evXover prob c (v + 1)) hv (by omega)
        (fun j hj => by
          rw [show 16 * c + 2 + j + 1 = 16 * c + (j + 3) by omega]
          exact nsmbTileAt_xover_horiz prob c v (j + 3) hc1 hcC (by omega) (by omega) (by omega))
        (evXover_not_zone game prob c (v + 1))
        (fun j hj => evXover_not_locCtrl_of game prob c (v + 1) (by omega)
          (16 * c + 2 + j + 1) (16 * (v + 1) + 8) (by omega) (by omega)
          (Or.inr ⟨by omega, by omega⟩))
        s2 (by omega) (by omega) hg2 hev2 hclr2
    have hopen4 : nsmbTileBlocking (compileToNsmb game prob) s3.activeEvents
        (s3.px + 1, s3.py) = false := by
      rw [show s3.px + 1 = 16 * c + 13 by omega, hy3]
      exact nsmbTileBlocking_compile_ev game prob s3.activeEvents (by omega) (by omega)
        (nsmbTileAt_xover_door_horiz prob c v 13 hc1 hcC hxov (Or.inr rfl))
        (by simp [hclr3])
    have hst4 := nsmb_step_x_right game prob qs s3 v hg3 (goodEvs_core prob qs _ hev3) hy3 hopen4
    rcases hst4 with ⟨hr4, hx4, hy4, hg4, hev4⟩
    let s4 := stepPlayerState (compileToNsmb game prob) s3 (s3.px + 1, s3.py)
    have hx4' : s4.px = s3.px + 1 := hx4
    have hy4' : s4.py = s3.py := hy4
    obtain ⟨s5, hr5, hx5, hy5, hg5, hev5⟩ := nsmb_walkRowRange_right game prob qs v
      (16 * c + 13) 2 hv (by omega)
      (fun j hj => by
        rw [show 16 * c + 13 + j + 1 = 16 * c + (j + 14) by omega]
        exact nsmbTileAt_xover_horiz prob c v (j + 14) hc1 hcC (by omega) (by omega) (by omega))
      s4 (by omega) (by omega) hg4 hev4
    refine ⟨s5, nsmbReaches_trans hr0 (nsmbReaches_trans hr1 (nsmbReaches_trans hr2
      (nsmbReaches_trans hr3 (nsmbReaches_trans hr4 hr5)))), by omega, hy5, hg5, hev5⟩
  · have hnot := not_isXoverCell_bounds prob c v hc1 hcC hxov
    obtain ⟨s', hr, hx', hy', hg', hev'⟩ := nsmb_walkRowRange_right game prob qs v
      (16 * c - 1) 16 hv (by omega)
      (fun j hj => by
        rw [show 16 * c - 1 + j + 1 = 16 * c + j by omega]
        exact nsmbTileAt_nonXover_horiz prob c v j hc1 hcC hj hnot)
      s hpx hpy hg hev
    exact ⟨s', hr, by omega, hy', hg', hev'⟩

theorem nsmb_crossCell_left (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (c v : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob)
    (hv : v < maxVertexBound prob) (hpx : s.px = 16 * c + 15) (hpy : s.py = 16 * (v + 1) + 8)
    (hg : GoodGoombas prob qs s) (hev : GoodEvs prob qs s.activeEvents) :
    ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = 16 * c - 1 ∧ s'.py = 16 * (v + 1) + 8 ∧
      GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  by_cases hxov : IsXoverCell prob c v
  · have hopen1 : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
        (s.px - 1, s.py) = false := by
      rw [show s.px - 1 = 16 * c + 14 by omega, hpy]
      exact nsmbTileBlocking_compile_air game prob s.activeEvents (by omega) (by omega)
        (nsmbTileAt_xover_horiz prob c v 14 hc1 hcC (by omega) (by omega) (by omega))
    have hst1 := nsmb_step_x_left game prob qs s v hg (goodEvs_core prob qs _ hev) (by omega) hpy
      hopen1
    rcases hst1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
    let s1 := stepPlayerState (compileToNsmb game prob) s (s.px - 1, s.py)
    have hx1' : s1.px = s.px - 1 := hx1
    have hy1' : s1.py = s.py := hy1
    have hctrl1 : (⟨16 * c + 14, 16 * (v + 1) + 8, evXover prob c (v + 1),
        false, true, false⟩ : NsmbLocCtrl) ∈ (compileToNsmb game prob).locCtrls :=
      xoverCtrl_mem_of_isXoverCell game prob hxov _ (by simp [nsmbXoverCtrls_eq])
    have hclr1 : evXover prob c (v + 1) ∉ s1.activeEvents := by
      have hm := mem_stepPlayer_y_ge_16_match game prob s
        ⟨16 * c + 14, 16 * (v + 1) + 8, evXover prob c (v + 1), false, true, false⟩
        hctrl1 rfl (by dsimp only; omega) (evXover_not_zone game prob c (v + 1))
      have heqp : (s.px - 1, s.py) = (16 * c + 14, 16 * (v + 1) + 8) := by
        rw [hpx, hpy]; exact Prod.ext (by omega) rfl
      intro hmem
      have hmem' : evXover prob c (v + 1) ∈ (stepPlayerState (compileToNsmb game prob) s
          (16 * c + 14, 16 * (v + 1) + 8)).activeEvents := by
        dsimp only [s1] at hmem; rwa [← heqp]
      exact Bool.noConfusion (hm.1 hmem')
    have hopen2 : nsmbTileBlocking (compileToNsmb game prob) s1.activeEvents
        (s1.px - 1, s1.py) = false := by
      rw [show s1.px - 1 = 16 * c + 13 by omega, show s1.py = 16 * (v + 1) + 8 by omega]
      exact nsmbTileBlocking_compile_ev game prob s1.activeEvents (by omega) (by omega)
        (nsmbTileAt_xover_door_horiz prob c v 13 hc1 hcC hxov (Or.inr rfl))
        (by simp [hclr1])
    have hst2 := nsmb_step_x_left game prob qs s1 v hg1 (goodEvs_core prob qs _ hev1)
      (by omega) (by omega) hopen2
    rcases hst2 with ⟨hr2, hx2, hy2, hg2, hev2⟩
    let s2 := stepPlayerState (compileToNsmb game prob) s1 (s1.px - 1, s1.py)
    have hx2' : s2.px = s1.px - 1 := hx2
    have hy2' : s2.py = s1.py := hy2
    have hclr2 : evXover prob c (v + 1) ∉ s2.activeEvents := by
      rw [mem_stepPlayer_y_ge_16_nonEvGad game prob s1 (s1.px - 1) s1.py
        (evXover prob c (v + 1)) (by omega) (evXover_not_zone game prob c (v + 1))
        (evXover_not_locCtrl_of game prob c (v + 1) (by omega) (s1.px - 1) s1.py
          (by omega) (by omega) (Or.inl (by omega)))]
      exact hclr1
    obtain ⟨s3, hr3, hx3, hy3, hg3, hev3, hclr3⟩ :=
      nsmb_walkRowRange_left_preserves_ev game prob qs v (16 * c + 13) 10
        (evXover prob c (v + 1)) hv (by omega) (by omega)
        (fun j hj => by
          rw [show 16 * c + 13 - (j + 1) = 16 * c + (12 - j) by omega]
          exact nsmbTileAt_xover_horiz prob c v (12 - j) hc1 hcC (by omega) (by omega) (by omega))
        (evXover_not_zone game prob c (v + 1))
        (fun j hj => evXover_not_locCtrl_of game prob c (v + 1) (by omega)
          (16 * c + 13 - (j + 1)) (16 * (v + 1) + 8) (by omega) (by omega)
          (Or.inr ⟨by omega, by omega⟩))
        s2 (by omega) (by omega) hg2 hev2 hclr2
    have hopen4 : nsmbTileBlocking (compileToNsmb game prob) s3.activeEvents
        (s3.px - 1, s3.py) = false := by
      rw [show s3.px - 1 = 16 * c + 2 by omega, hy3]
      exact nsmbTileBlocking_compile_ev game prob s3.activeEvents (by omega) (by omega)
        (nsmbTileAt_xover_door_horiz prob c v 2 hc1 hcC hxov (Or.inl rfl))
        (by simp [hclr3])
    have hst4 := nsmb_step_x_left game prob qs s3 v hg3 (goodEvs_core prob qs _ hev3)
      (by omega) hy3 hopen4
    rcases hst4 with ⟨hr4, hx4, hy4, hg4, hev4⟩
    let s4 := stepPlayerState (compileToNsmb game prob) s3 (s3.px - 1, s3.py)
    have hx4' : s4.px = s3.px - 1 := hx4
    have hy4' : s4.py = s3.py := hy4
    obtain ⟨s5, hr5, hx5, hy5, hg5, hev5⟩ := nsmb_walkRowRange_left game prob qs v
      (16 * c + 2) 3 hv (by omega) (by omega)
      (fun j hj => by
        by_cases hj2 : j = 2
        · subst hj2; rw [show 16 * c + 2 - (2 + 1) = 16 * c - 1 by omega]
          exact nsmbTileAt_cell_pred_r15 prob c v hc1 (by omega)
        · rw [show 16 * c + 2 - (j + 1) = 16 * c + (1 - j) by omega]
          exact nsmbTileAt_xover_horiz prob c v (1 - j) hc1 hcC (by omega) (by omega) (by omega))
      s4 (by omega) (by omega) hg4 hev4
    refine ⟨s5, nsmbReaches_trans hr1 (nsmbReaches_trans hr2 (nsmbReaches_trans hr3
      (nsmbReaches_trans hr4 hr5))), by omega, hy5, hg5, hev5⟩
  · have hnot := not_isXoverCell_bounds prob c v hc1 hcC hxov
    obtain ⟨s', hr, hx', hy', hg', hev'⟩ := nsmb_walkRowRange_left game prob qs v
      (16 * c + 15) 16 hv (by omega) (by omega)
      (fun j hj => by
        by_cases hj15 : j = 15
        · subst hj15; rw [show 16 * c + 15 - (15 + 1) = 16 * c - 1 by omega]
          exact nsmbTileAt_cell_pred_r15 prob c v hc1 (by omega)
        · rw [show 16 * c + 15 - (j + 1) = 16 * c + (14 - j) by omega]
          exact nsmbTileAt_nonXover_horiz prob c v (14 - j) hc1 hcC (by omega) hnot)
      s hpx hpy hg hev
    exact ⟨s', hr, by omega, hy', hg', hev'⟩

theorem nsmb_crossCells_right (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (m v : ℕ) (hm : m < nsmbColsMax prob) (hv : v < maxVertexBound prob) :
    ∀ s : NsmbState, s.px = 15 → s.py = 16 * (v + 1) + 8 →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = 16 * m + 15 ∧ s'.py = 16 * (v + 1) + 8 ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  induction m with
  | zero =>
    intro s hx hy hg hev
    exact ⟨s, nsmbReaches_refl _ s, by simpa using hx, hy, hg, hev⟩
  | succ m ih =>
    intro s hx hy hg hev
    obtain ⟨s1, hr1, hx1, hy1, hg1, hev1⟩ := ih (by omega) s hx hy hg hev
    obtain ⟨s2, hr2, hx2, hy2, hg2, hev2⟩ := nsmb_crossCell_right game prob qs s1 (m + 1) v
      (by omega) hm hv (by omega) hy1 hg1 hev1
    exact ⟨s2, nsmbReaches_trans hr1 hr2, hx2, hy2, hg2, hev2⟩

theorem nsmb_crossCells_left (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (m v : ℕ) (hm : m < nsmbColsMax prob) (hv : v < maxVertexBound prob) :
    ∀ s : NsmbState, s.px = 16 * m + 15 → s.py = 16 * (v + 1) + 8 →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = 15 ∧ s'.py = 16 * (v + 1) + 8 ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  induction m with
  | zero =>
    intro s hx hy hg hev
    exact ⟨s, nsmbReaches_refl _ s, by simpa using hx, hy, hg, hev⟩
  | succ m ih =>
    intro s hx hy hg hev
    obtain ⟨s1, hr1, hx1, hy1, hg1, hev1⟩ := nsmb_crossCell_left game prob qs s (m + 1) v
      (by omega) hm hv (by omega) hy hg hev
    obtain ⟨s2, hr2, hx2, hy2, hg2, hev2⟩ := ih (by omega) s1 (by omega) hy1 hg1 hev1
    exact ⟨s2, nsmbReaches_trans hr1 hr2, hx2, hy2, hg2, hev2⟩

theorem nsmb_walkHoriz_toCol (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (c v : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob)
    (hv : v < maxVertexBound prob) (hnotX : ¬ IsXoverCell prob c v)
    (hpx : s.px = 8) (hpy : s.py = 16 * (v + 1) + 8)
    (hg : GoodGoombas prob qs s) (hev : GoodEvs prob qs s.activeEvents) :
    ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = 16 * c + 8 ∧ s'.py = 16 * (v + 1) + 8 ∧
      GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  have hnot := not_isXoverCell_bounds prob c v hc1 hcC hnotX
  obtain ⟨s0, hr0, hx0, hy0, hg0, hev0⟩ := nsmb_walkRowRange_right game prob qs v 8 7 hv
    (by simp only [nsmbColsMax_eq] at hcC ⊢; omega)
    (fun j hj => by
      rw [show 8 + j + 1 = j + 9 by omega]
      exact nsmbTileAt_row_c0 prob v (j + 9) (by omega) (by omega))
    s hpx hpy hg hev
  obtain ⟨s1, hr1, hx1, hy1, hg1, hev1⟩ := nsmb_crossCells_right game prob qs (c - 1) v
    (by omega) hv s0 (by omega) hy0 hg0 hev0
  obtain ⟨s2, hr2, hx2, hy2, hg2, hev2⟩ := nsmb_walkRowRange_right game prob qs v
    (16 * c - 1) 9 hv (by omega)
    (fun j hj => by
      rw [show 16 * c - 1 + j + 1 = 16 * c + j by omega]
      exact nsmbTileAt_nonXover_horiz prob c v j hc1 hcC (by omega) hnot)
    s1 (by omega) hy1 hg1 hev1
  refine ⟨s2, nsmbReaches_trans hr0 (nsmbReaches_trans hr1 hr2), by omega, hy2, hg2, hev2⟩

theorem nsmb_walkHoriz_fromCol (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (c v : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob)
    (hv : v < maxVertexBound prob) (hnotX : ¬ IsXoverCell prob c v)
    (hpx : s.px = 16 * c + 8) (hpy : s.py = 16 * (v + 1) + 8)
    (hg : GoodGoombas prob qs s) (hev : GoodEvs prob qs s.activeEvents) :
    ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = 8 ∧ s'.py = 16 * (v + 1) + 8 ∧
      GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  have hnot := not_isXoverCell_bounds prob c v hc1 hcC hnotX
  obtain ⟨s0, hr0, hx0, hy0, hg0, hev0⟩ := nsmb_walkRowRange_left game prob qs v
    (16 * c + 8) 9 hv (by omega) (by omega)
    (fun j hj => by
      by_cases hj8 : j = 8
      · subst hj8; rw [show 16 * c + 8 - (8 + 1) = 16 * c - 1 by omega]
        exact nsmbTileAt_cell_pred_r15 prob c v hc1 (by omega)
      · rw [show 16 * c + 8 - (j + 1) = 16 * c + (7 - j) by omega]
        exact nsmbTileAt_nonXover_horiz prob c v (7 - j) hc1 hcC (by omega) hnot)
    s hpx hpy hg hev
  obtain ⟨s1, hr1, hx1, hy1, hg1, hev1⟩ := nsmb_crossCells_left game prob qs (c - 1) v
    (by omega) hv s0 (by omega) hy0 hg0 hev0
  obtain ⟨s2, hr2, hx2, hy2, hg2, hev2⟩ := nsmb_walkRowRange_left game prob qs v 15 7 hv
    (by omega) (by simp only [nsmbColsMax_eq] at hcC ⊢; omega)
    (fun j hj => by
      rw [show 15 - (j + 1) = 14 - j by omega]
      exact nsmbTileAt_row_c0 prob v (14 - j) (by omega) (by omega))
    s1 hx1 hy1 hg1 hev1
  refine ⟨s2, nsmbReaches_trans hr0 (nsmbReaches_trans hr1 hr2), by omega, hy2, hg2, hev2⟩

end NsmbHorizontalWalks

section NsmbVerticalAndEdges

theorem nsmb_step_y_up (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState)
    (hg : GoodGoombas prob qs s)
    (hev : ∀ k < prob.system.gadgets.length,
      evGad k 0 ∉ s.activeEvents ∧ evGad k 1 ∉ s.activeEvents ∧
        evGad k 3 ∉ s.activeEvents ∧ evGad k 4 ∉ s.activeEvents)
    (hpy : 15 ≤ s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (s.px, s.py + 1) = false) :
    let s' := stepPlayerState (compileToNsmb game prob) s (s.px, s.py + 1)
    NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = s.px ∧ s'.py = s.py + 1 ∧ GoodGoombas prob qs s' ∧
        GoodEvs prob qs s'.activeEvents := by
  refine ⟨nsmbReaches_player _ s (s.px, s.py + 1) (mem_playerAdj_up s.px s.py) hopen
    (not_mem_goombas_of_y_pos hg (by omega)), rfl, rfl, ?_⟩
  exact stepPlayerState_preserves_y_ge_16 game prob qs s s.px (s.py + 1) (by omega) hg hev

theorem nsmb_step_y_down (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState)
    (hg : GoodGoombas prob qs s)
    (hev : ∀ k < prob.system.gadgets.length,
      evGad k 0 ∉ s.activeEvents ∧ evGad k 1 ∉ s.activeEvents ∧
        evGad k 3 ∉ s.activeEvents ∧ evGad k 4 ∉ s.activeEvents)
    (hpy : 17 ≤ s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (s.px, s.py - 1) = false) :
    let s' := stepPlayerState (compileToNsmb game prob) s (s.px, s.py - 1)
    NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = s.px ∧ s'.py = s.py - 1 ∧ GoodGoombas prob qs s' ∧
        GoodEvs prob qs s'.activeEvents := by
  refine ⟨nsmbReaches_player _ s (s.px, s.py - 1) (mem_playerAdj_down (by omega)) hopen
    (not_mem_goombas_of_y_pos hg (by omega)), rfl, rfl, ?_⟩
  exact stepPlayerState_preserves_y_ge_16 game prob qs s s.px (s.py - 1) (by omega) hg hev

theorem nsmb_walkColRange_up (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (c xbd y₀ d : ℕ) (hc : xbd = 16 * c + 8)
    (hxbd : 16 * c + 8 < 16 * (nsmbColsMax prob + 1))
    (hy0 : 15 ≤ y₀) (hybd : y₀ + d < 16 * (maxVertexBound prob + 1))
    (hair : ∀ j, j < d → nsmbTileAt prob (16 * c + 8) (y₀ + j + 1) = .air) :
    ∀ s : NsmbState, s.px = xbd → s.py = y₀ →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = xbd ∧ s'.py = y₀ + d ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  subst hc
  induction d generalizing y₀ with
  | zero =>
    intro s hx hy hg hev
    exact ⟨s, nsmbReaches_refl _ s, hx, hy, hg, hev⟩
  | succ d ih =>
    intro s hx hy hg hev
    have hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
        (s.px, s.py + 1) = false := by
      rw [hx, hy]
      exact nsmbTileBlocking_compile_air game prob s.activeEvents hxbd (by omega)
        (hair 0 (Nat.zero_lt_succ _))
    have h1 := nsmb_step_y_up game prob qs s hg
      (fun k hk => ⟨(hev k hk).1, (hev k hk).2.1, (hev k hk).2.2.1, (hev k hk).2.2.2.1⟩)
      (by omega) hopen
    rcases h1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
    have hr' := ih (y₀ + 1) (by omega) (by omega)
      (fun j hj => by
        rw [show y₀ + 1 + j + 1 = y₀ + (j + 1) + 1 by omega]
        exact hair (j + 1) (by omega))
      (stepPlayerState (compileToNsmb game prob) s (s.px, s.py + 1)) (by omega) (by omega)
      hg1 hev1
    rcases hr' with ⟨s', hr2, hx2, hy2, hg2, hev2⟩
    exact ⟨s', nsmbReaches_trans hr1 hr2, hx2, by omega, hg2, hev2⟩

theorem nsmb_walkColRange_down (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (c y₀ d : ℕ)
    (hxbd : 16 * c + 8 < 16 * (nsmbColsMax prob + 1))
    (hy0 : 16 + d ≤ y₀) (hybd : y₀ < 16 * (maxVertexBound prob + 1))
    (hair : ∀ j, j < d → nsmbTileAt prob (16 * c + 8) (y₀ - (j + 1)) = .air) :
    ∀ s : NsmbState, s.px = 16 * c + 8 → s.py = y₀ →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = 16 * c + 8 ∧ s'.py = y₀ - d ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  induction d generalizing y₀ with
  | zero =>
    intro s hx hy hg hev
    exact ⟨s, nsmbReaches_refl _ s, hx, hy, hg, hev⟩
  | succ d ih =>
    intro s hx hy hg hev
    have hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
        (s.px, s.py - 1) = false := by
      rw [hx, hy]
      exact nsmbTileBlocking_compile_air game prob s.activeEvents hxbd (by omega)
        (hair 0 (Nat.zero_lt_succ _))
    have h1 := nsmb_step_y_down game prob qs s hg
      (fun k hk => ⟨(hev k hk).1, (hev k hk).2.1, (hev k hk).2.2.1, (hev k hk).2.2.2.1⟩)
      (by omega) hopen
    rcases h1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
    have hr' := ih (y₀ - 1) (by omega) (by omega)
      (fun j hj => by
        rw [show y₀ - 1 - (j + 1) = y₀ - (j + 1 + 1) by omega]
        exact hair (j + 1) (by omega))
      (stepPlayerState (compileToNsmb game prob) s (s.px, s.py - 1)) (by omega) (by omega)
      hg1 hev1
    rcases hr' with ⟨s', hr2, hx2, hy2, hg2, hev2⟩
    exact ⟨s', nsmbReaches_trans hr1 hr2, hx2, by omega, hg2, hev2⟩

theorem nsmb_walkColRange_up_preserves_ev (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (c y₀ d ev : ℕ)
    (hxbd : 16 * c + 8 < 16 * (nsmbColsMax prob + 1))
    (hy0 : 15 ≤ y₀) (hybd : y₀ + d < 16 * (maxVertexBound prob + 1))
    (hair : ∀ j, j < d → nsmbTileAt prob (16 * c + 8) (y₀ + j + 1) = .air)
    (hnonZ : ∀ z ∈ (compileToNsmb game prob).zones, z.ev ≠ ev)
    (hnonL : ∀ j, j < d → ∀ ctrl ∈ (compileToNsmb game prob).locCtrls,
      ctrl.onPlayer = true → ctrl.x = 16 * c + 8 → ctrl.y = y₀ + j + 1 → ctrl.targetEv ≠ ev) :
    ∀ s : NsmbState, s.px = 16 * c + 8 → s.py = y₀ →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents → ev ∈ s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = 16 * c + 8 ∧ s'.py = y₀ + d ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents ∧ ev ∈ s'.activeEvents := by
  induction d generalizing y₀ with
  | zero =>
    intro s hx hy hg hev hmem
    exact ⟨s, nsmbReaches_refl _ s, hx, hy, hg, hev, hmem⟩
  | succ d ih =>
    intro s hx hy hg hev hmem
    have hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
        (s.px, s.py + 1) = false := by
      rw [hx, hy]
      exact nsmbTileBlocking_compile_air game prob s.activeEvents hxbd (by omega)
        (hair 0 (Nat.zero_lt_succ _))
    have h1 := nsmb_step_y_up game prob qs s hg
      (fun k hk => ⟨(hev k hk).1, (hev k hk).2.1, (hev k hk).2.2.1, (hev k hk).2.2.2.1⟩)
      (by omega) hopen
    rcases h1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
    have hmem1 :
        ev ∈ (stepPlayerState (compileToNsmb game prob) s (s.px, s.py + 1)).activeEvents := by
      rw [mem_stepPlayer_y_ge_16_nonEvGad game prob s s.px (s.py + 1) ev (by omega) hnonZ
        (by rw [hx, hy]; exact hnonL 0 (Nat.zero_lt_succ _))]
      exact hmem
    have hr' := ih (y₀ + 1) (by omega) (by omega)
      (fun j hj => by
        rw [show y₀ + 1 + j + 1 = y₀ + (j + 1) + 1 by omega]
        exact hair (j + 1) (by omega))
      (fun j hj => by
        rw [show y₀ + 1 + j + 1 = y₀ + (j + 1) + 1 by omega]
        exact hnonL (j + 1) (by omega))
      (stepPlayerState (compileToNsmb game prob) s (s.px, s.py + 1)) (by omega) (by omega)
      hg1 hev1 hmem1
    rcases hr' with ⟨s', hr2, hx2, hy2, hg2, hev2, hmem2⟩
    exact ⟨s', nsmbReaches_trans hr1 hr2, hx2, by omega, hg2, hev2, hmem2⟩

theorem nsmb_walkColRange_down_preserves_ev (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (c y₀ d ev : ℕ)
    (hxbd : 16 * c + 8 < 16 * (nsmbColsMax prob + 1))
    (hy0 : 16 + d ≤ y₀) (hybd : y₀ < 16 * (maxVertexBound prob + 1))
    (hair : ∀ j, j < d → nsmbTileAt prob (16 * c + 8) (y₀ - (j + 1)) = .air)
    (hnonZ : ∀ z ∈ (compileToNsmb game prob).zones, z.ev ≠ ev)
    (hnonL : ∀ j, j < d → ∀ ctrl ∈ (compileToNsmb game prob).locCtrls,
      ctrl.onPlayer = true → ctrl.x = 16 * c + 8 → ctrl.y = y₀ - (j + 1) → ctrl.targetEv ≠ ev) :
    ∀ s : NsmbState, s.px = 16 * c + 8 → s.py = y₀ →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents → ev ∈ s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = 16 * c + 8 ∧ s'.py = y₀ - d ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents ∧ ev ∈ s'.activeEvents := by
  induction d generalizing y₀ with
  | zero =>
    intro s hx hy hg hev hmem
    exact ⟨s, nsmbReaches_refl _ s, hx, hy, hg, hev, hmem⟩
  | succ d ih =>
    intro s hx hy hg hev hmem
    have hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
        (s.px, s.py - 1) = false := by
      rw [hx, hy]
      exact nsmbTileBlocking_compile_air game prob s.activeEvents hxbd (by omega)
        (hair 0 (Nat.zero_lt_succ _))
    have h1 := nsmb_step_y_down game prob qs s hg
      (fun k hk => ⟨(hev k hk).1, (hev k hk).2.1, (hev k hk).2.2.1, (hev k hk).2.2.2.1⟩)
      (by omega) hopen
    rcases h1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
    have hmem1 :
        ev ∈ (stepPlayerState (compileToNsmb game prob) s (s.px, s.py - 1)).activeEvents := by
      rw [mem_stepPlayer_y_ge_16_nonEvGad game prob s s.px (s.py - 1) ev (by omega) hnonZ
        (by rw [hx, hy]; exact hnonL 0 (Nat.zero_lt_succ _))]
      exact hmem
    have hr' := ih (y₀ - 1) (by omega) (by omega)
      (fun j hj => by
        rw [show y₀ - 1 - (j + 1) = y₀ - (j + 1 + 1) by omega]
        exact hair (j + 1) (by omega))
      (fun j hj => by
        rw [show y₀ - 1 - (j + 1) = y₀ - (j + 1 + 1) by omega]
        exact hnonL (j + 1) (by omega))
      (stepPlayerState (compileToNsmb game prob) s (s.px, s.py - 1)) (by omega) (by omega)
      hg1 hev1 hmem1
    rcases hr' with ⟨s', hr2, hx2, hy2, hg2, hev2, hmem2⟩
    exact ⟨s', nsmbReaches_trans hr1 hr2, hx2, by omega, hg2, hev2, hmem2⟩

private lemma nsmbTileAt_xover_eq (prob : ReachProblem ℕ IncDecNZPZLoc) (c v ly : ℕ)
    (hcC : c < nsmbColsMax prob) (hxov : IsXoverCell prob c v) (hly : ly < 16) :
    nsmbTileAt prob (16 * c + 8) (16 * (v + 1) + ly) =
      nsmbXoverTile (evXover prob c (v + 1)) 8 ly := by
  simp only [nsmbTileAt_eq]
  have hcdiv : (16 * c + 8) / 16 = c := by omega
  have hrdiv : (16 * (v + 1) + ly) / 16 = v + 1 := by omega
  have hlxmod : (16 * c + 8) % 16 = 8 := by omega
  have hlymod : (16 * (v + 1) + ly) % 16 = ly := by omega
  rw [hcdiv, hrdiv, hlxmod, hlymod]
  have hcm := hcC
  simp only [nsmbColsMax_eq] at hcm
  rcases hxov with ⟨hc1', hc2', hlt⟩ | ⟨hc1', hc2', hlo, hhi⟩
  · simp only [show v + 1 ≠ 0 by omega, show c ≠ 0 by omega, show c ≠ nsmbColsMax prob by omega,
      ite_false, hc1', hc2', and_self, ite_true,
      show v + 1 - 1 < (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
        (nsmbPortOfIdx ((c - 1) % 6)) by omega]
  · have h1 :
        min (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
            (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 <
          max (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
            (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 := by
      omega
    have h2 :
        v ≠ min (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
          (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 := by
      omega
    simp only [show v + 1 ≠ 0 by omega, show c ≠ 0 by omega, show c ≠ nsmbColsMax prob by omega,
      show ¬(1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length) by omega, hc1',
      show c ≤ 6 * prob.system.gadgets.length + prob.system.edges.length by omega, and_self,
      ite_false, ite_true, h1, show v + 1 - 1 = v by omega, h2, hlo, hhi]

theorem nsmbTileAt_xover_vert (prob : ReachProblem ℕ IncDecNZPZLoc)
    (c v ly : ℕ) (_hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob)
    (hxov : IsXoverCell prob c v) (hly : ly < 16) (hly2 : ly ≠ 2) (hly13 : ly ≠ 13) :
    nsmbTileAt prob (16 * c + 8) (16 * (v + 1) + ly) = .air := by
  rw [nsmbTileAt_xover_eq prob c v ly hcC hxov hly]
  simp only [nsmbXoverTile_eq]; split_ifs <;> simp_all

theorem nsmbTileAt_xover_door_vert (prob : ReachProblem ℕ IncDecNZPZLoc)
    (c v ly : ℕ) (_hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob)
    (hxov : IsXoverCell prob c v) (hly : ly = 2 ∨ ly = 13) :
    nsmbTileAt prob (16 * c + 8) (16 * (v + 1) + ly) =
      openWhenTrue (evXover prob c (v + 1)) := by
  rw [nsmbTileAt_xover_eq prob c v ly hcC hxov (by rcases hly with rfl | rfl <;> omega)]
  simp only [nsmbXoverTile_eq]; rcases hly with rfl | rfl <;> simp

theorem nsmbTileAt_xover_top_entry (prob : ReachProblem ℕ IncDecNZPZLoc)
    (c v : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob) (hxov : IsXoverCell prob c v) :
    nsmbTileAt prob (16 * c + 8) (16 * (v + 2)) = .air := by
  simp only [nsmbTileAt_eq]
  have hcdiv : (16 * c + 8) / 16 = c := by omega
  have hrdiv : (16 * (v + 2)) / 16 = v + 2 := by omega
  have hlxmod : (16 * c + 8) % 16 = 8 := by omega
  have hlymod : (16 * (v + 2)) % 16 = 0 := by omega
  rw [hcdiv, hrdiv, hlxmod, hlymod]
  simp only [show v + 2 ≠ 0 by omega, show c ≠ 0 by omega,
    show c ≠ nsmbColsMax prob by omega, ite_false]
  simp only [nsmbColsMax_eq] at hcC
  rcases hxov with ⟨hc1', hc2', hlt⟩ | ⟨hc1', hc2', hlo, hhi⟩
  · simp only [hc1', hc2', and_self, ite_true]
    simp only [show v + 2 - 1 = v + 1 by omega]
    by_cases hlt2 : v + 1 <
        (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
          (nsmbPortOfIdx ((c - 1) % 6))
    · simp [hlt2, nsmbXoverTile_eq]
    · have heq : v + 1 =
          (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
            (nsmbPortOfIdx ((c - 1) % 6)) := by omega
      simp [heq]
  · simp only [show ¬(1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length) by omega, ite_false,
      hc1', hc2', and_self, ite_true,
      show min (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
        (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 <
        max (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
        (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 by omega,
      show v + 2 - 1 = v + 1 by omega,
      show v + 1 ≠ min
        (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
        (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 by omega,
      ite_true, ite_false]
    by_cases hlt2 : v + 1 < max
        (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
        (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2
    · have hbtw : min
          (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
          (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 <
          v + 1 ∧ v + 1 < max
          (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
          (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 :=
        ⟨by omega, hlt2⟩
      simp [hbtw, nsmbXoverTile_eq]
    · have heq : v + 1 = max
          (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
          (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 := by
        omega
      simp [heq]

theorem nsmb_crossCell_up (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (c v : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob)
    (hv : v + 1 < maxVertexBound prob) (hxov : IsXoverCell prob c v)
    (hpx : s.px = 16 * c + 8) (hpy : s.py = 16 * (v + 1))
    (hg : GoodGoombas prob qs s) (hev : GoodEvs prob qs s.activeEvents) :
    ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = 16 * c + 8 ∧ s'.py = 16 * (v + 2) ∧
      GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  have hopen1 : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
      (s.px, s.py + 1) = false := by
    rw [hpx, show s.py + 1 = 16 * (v + 1) + 1 by omega]
    exact nsmbTileBlocking_compile_air game prob s.activeEvents (by omega) (by omega)
      (nsmbTileAt_xover_vert prob c v 1 hc1 hcC hxov (by omega) (by omega) (by omega))
  have hst1 := nsmb_step_y_up game prob qs s hg (goodEvs_core prob qs _ hev) (by omega) hopen1
  rcases hst1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
  let s1 := stepPlayerState (compileToNsmb game prob) s (s.px, s.py + 1)
  have hx1' : s1.px = s.px := hx1
  have hy1' : s1.py = s.py + 1 := hy1
  have hctrl1 : (⟨16 * c + 8, 16 * (v + 1) + 1, evXover prob c (v + 1),
      true, true, false⟩ : NsmbLocCtrl) ∈ (compileToNsmb game prob).locCtrls :=
    xoverCtrl_mem_of_isXoverCell game prob hxov _ (by simp [nsmbXoverCtrls_eq])
  have hset1 : evXover prob c (v + 1) ∈ s1.activeEvents := by
    have hm := mem_stepPlayer_y_ge_16_match game prob s
      ⟨16 * c + 8, 16 * (v + 1) + 1, evXover prob c (v + 1), true, true, false⟩
      hctrl1 rfl (by dsimp only; omega) (evXover_not_zone game prob c (v + 1))
    have heqp : (s.px, s.py + 1) = (16 * c + 8, 16 * (v + 1) + 1) := by
      rw [hpx, hpy]
    dsimp only [s1]; rw [heqp]; exact hm.2 rfl
  have hopen2 : nsmbTileBlocking (compileToNsmb game prob) s1.activeEvents
      (s1.px, s1.py + 1) = false := by
    rw [show s1.px = 16 * c + 8 by omega, show s1.py + 1 = 16 * (v + 1) + 2 by omega]
    exact nsmbTileBlocking_compile_ev game prob s1.activeEvents (by omega) (by omega)
      (nsmbTileAt_xover_door_vert prob c v 2 hc1 hcC hxov (Or.inl rfl))
      (by simp [hset1])
  have hst2 := nsmb_step_y_up game prob qs s1 hg1 (goodEvs_core prob qs _ hev1) (by omega) hopen2
  rcases hst2 with ⟨hr2, hx2, hy2, hg2, hev2⟩
  let s2 := stepPlayerState (compileToNsmb game prob) s1 (s1.px, s1.py + 1)
  have hx2' : s2.px = s1.px := hx2
  have hy2' : s2.py = s1.py + 1 := hy2
  have hset2 : evXover prob c (v + 1) ∈ s2.activeEvents := by
    rw [mem_stepPlayer_y_ge_16_nonEvGad game prob s1 s1.px (s1.py + 1)
      (evXover prob c (v + 1)) (by omega) (evXover_not_zone game prob c (v + 1))
      (evXover_not_locCtrl_of game prob c (v + 1) (by omega) s1.px (s1.py + 1)
        (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩))]
    exact hset1
  obtain ⟨s3, hr3, hx3, hy3, hg3, hev3, hset3⟩ :=
    nsmb_walkColRange_up_preserves_ev game prob qs c (16 * (v + 1) + 2) 10
      (evXover prob c (v + 1)) (by omega) (by omega) (by omega)
      (fun j hj => by
        rw [show 16 * (v + 1) + 2 + j + 1 = 16 * (v + 1) + (j + 3) by omega]
        exact nsmbTileAt_xover_vert prob c v (j + 3) hc1 hcC hxov (by omega) (by omega) (by omega))
      (evXover_not_zone game prob c (v + 1))
      (fun j hj => evXover_not_locCtrl_of game prob c (v + 1) (by omega)
        (16 * c + 8) (16 * (v + 1) + 2 + j + 1) (by omega) (by omega)
        (Or.inr ⟨by omega, by omega⟩))
      s2 (by omega) (by omega) hg2 hev2 hset2
  have hopen4 : nsmbTileBlocking (compileToNsmb game prob) s3.activeEvents
      (s3.px, s3.py + 1) = false := by
    rw [hx3, show s3.py + 1 = 16 * (v + 1) + 13 by omega]
    exact nsmbTileBlocking_compile_ev game prob s3.activeEvents (by omega) (by omega)
      (nsmbTileAt_xover_door_vert prob c v 13 hc1 hcC hxov (Or.inr rfl))
      (by simp [hset3])
  have hst4 := nsmb_step_y_up game prob qs s3 hg3 (goodEvs_core prob qs _ hev3) (by omega) hopen4
  rcases hst4 with ⟨hr4, hx4, hy4, hg4, hev4⟩
  let s4 := stepPlayerState (compileToNsmb game prob) s3 (s3.px, s3.py + 1)
  have hx4' : s4.px = s3.px := hx4
  have hy4' : s4.py = s3.py + 1 := hy4
  obtain ⟨s5, hr5, hx5, hy5, hg5, hev5⟩ := nsmb_walkColRange_up game prob qs c (16 * c + 8)
    (16 * (v + 1) + 13) 3 rfl (by omega) (by omega) (by omega)
    (fun j hj => by
      by_cases hj2 : j = 2
      · subst hj2
        rw [show 16 * (v + 1) + 13 + 2 + 1 = 16 * (v + 2) by omega]
        exact nsmbTileAt_xover_top_entry prob c v hc1 hcC hxov
      · rw [show 16 * (v + 1) + 13 + j + 1 = 16 * (v + 1) + (j + 14) by omega]
        exact nsmbTileAt_xover_vert prob c v (j + 14) hc1 hcC hxov
          (by omega) (by omega) (by omega))
    s4 (by omega) (by omega) hg4 hev4
  refine ⟨s5, nsmbReaches_trans hr1 (nsmbReaches_trans hr2 (nsmbReaches_trans hr3
    (nsmbReaches_trans hr4 hr5))), hx5, by omega, hg5, hev5⟩

theorem nsmb_crossCell_down (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (c v : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob)
    (hv : v + 1 < maxVertexBound prob) (hxov : IsXoverCell prob c v)
    (hpx : s.px = 16 * c + 8) (hpy : s.py = 16 * (v + 2))
    (hg : GoodGoombas prob qs s) (hev : GoodEvs prob qs s.activeEvents) :
    ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = 16 * c + 8 ∧ s'.py = 16 * (v + 1) ∧
      GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  obtain ⟨s0, hr0, hx0, hy0, hg0, hev0⟩ := nsmb_walkColRange_down game prob qs c
    (16 * (v + 2)) 1 (by omega) (by omega) (by omega)
    (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; rw [show 16 * (v + 2) - (0 + 1) = 16 * (v + 1) + 15 by omega]
      exact nsmbTileAt_xover_vert prob c v 15 hc1 hcC hxov (by omega) (by omega) (by omega))
    s hpx hpy hg hev
  have hopen1 : nsmbTileBlocking (compileToNsmb game prob) s0.activeEvents
      (s0.px, s0.py - 1) = false := by
    rw [hx0, show s0.py - 1 = 16 * (v + 1) + 14 by omega]
    exact nsmbTileBlocking_compile_air game prob s0.activeEvents (by omega) (by omega)
      (nsmbTileAt_xover_vert prob c v 14 hc1 hcC hxov (by omega) (by omega) (by omega))
  have hst1 := nsmb_step_y_down game prob qs s0 hg0 (goodEvs_core prob qs _ hev0) (by omega) hopen1
  rcases hst1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
  let s1 := stepPlayerState (compileToNsmb game prob) s0 (s0.px, s0.py - 1)
  have hx1' : s1.px = s0.px := hx1
  have hy1' : s1.py = s0.py - 1 := hy1
  have hctrl1 : (⟨16 * c + 8, 16 * (v + 1) + 14, evXover prob c (v + 1),
      true, true, false⟩ : NsmbLocCtrl) ∈ (compileToNsmb game prob).locCtrls :=
    xoverCtrl_mem_of_isXoverCell game prob hxov _ (by simp [nsmbXoverCtrls_eq])
  have hset1 : evXover prob c (v + 1) ∈ s1.activeEvents := by
    have hm := mem_stepPlayer_y_ge_16_match game prob s0
      ⟨16 * c + 8, 16 * (v + 1) + 14, evXover prob c (v + 1), true, true, false⟩
      hctrl1 rfl (by dsimp only; omega) (evXover_not_zone game prob c (v + 1))
    have heqp : (s0.px, s0.py - 1) = (16 * c + 8, 16 * (v + 1) + 14) := by
      rw [hx0, hy0]; exact Prod.ext rfl (by omega)
    dsimp only [s1]; rw [heqp]; exact hm.2 rfl
  have hopen2 : nsmbTileBlocking (compileToNsmb game prob) s1.activeEvents
      (s1.px, s1.py - 1) = false := by
    rw [show s1.px = 16 * c + 8 by omega, show s1.py - 1 = 16 * (v + 1) + 13 by omega]
    exact nsmbTileBlocking_compile_ev game prob s1.activeEvents (by omega) (by omega)
      (nsmbTileAt_xover_door_vert prob c v 13 hc1 hcC hxov (Or.inr rfl))
      (by simp [hset1])
  have hst2 := nsmb_step_y_down game prob qs s1 hg1 (goodEvs_core prob qs _ hev1) (by omega) hopen2
  rcases hst2 with ⟨hr2, hx2, hy2, hg2, hev2⟩
  let s2 := stepPlayerState (compileToNsmb game prob) s1 (s1.px, s1.py - 1)
  have hx2' : s2.px = s1.px := hx2
  have hy2' : s2.py = s1.py - 1 := hy2
  have hset2 : evXover prob c (v + 1) ∈ s2.activeEvents := by
    rw [mem_stepPlayer_y_ge_16_nonEvGad game prob s1 s1.px (s1.py - 1)
      (evXover prob c (v + 1)) (by omega) (evXover_not_zone game prob c (v + 1))
      (evXover_not_locCtrl_of game prob c (v + 1) (by omega) s1.px (s1.py - 1)
        (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩))]
    exact hset1
  obtain ⟨s3, hr3, hx3, hy3, hg3, hev3, hset3⟩ :=
    nsmb_walkColRange_down_preserves_ev game prob qs c (16 * (v + 1) + 13) 10
      (evXover prob c (v + 1)) (by omega) (by omega) (by omega)
      (fun j hj => by
        rw [show 16 * (v + 1) + 13 - (j + 1) = 16 * (v + 1) + (12 - j) by omega]
        exact nsmbTileAt_xover_vert prob c v (12 - j) hc1 hcC hxov (by omega) (by omega) (by omega))
      (evXover_not_zone game prob c (v + 1))
      (fun j hj => evXover_not_locCtrl_of game prob c (v + 1) (by omega)
        (16 * c + 8) (16 * (v + 1) + 13 - (j + 1)) (by omega) (by omega)
        (Or.inr ⟨by omega, by omega⟩))
      s2 (by omega) (by omega) hg2 hev2 hset2
  have hopen4 : nsmbTileBlocking (compileToNsmb game prob) s3.activeEvents
      (s3.px, s3.py - 1) = false := by
    rw [hx3, show s3.py - 1 = 16 * (v + 1) + 2 by omega]
    exact nsmbTileBlocking_compile_ev game prob s3.activeEvents (by omega) (by omega)
      (nsmbTileAt_xover_door_vert prob c v 2 hc1 hcC hxov (Or.inl rfl))
      (by simp [hset3])
  have hst4 := nsmb_step_y_down game prob qs s3 hg3 (goodEvs_core prob qs _ hev3)
    (by omega) hopen4
  rcases hst4 with ⟨hr4, hx4, hy4, hg4, hev4⟩
  let s4 := stepPlayerState (compileToNsmb game prob) s3 (s3.px, s3.py - 1)
  have hx4' : s4.px = s3.px := hx4
  have hy4' : s4.py = s3.py - 1 := hy4
  obtain ⟨s5, hr5, hx5, hy5, hg5, hev5⟩ := nsmb_walkColRange_down game prob qs c
    (16 * (v + 1) + 2) 2 (by omega) (by omega) (by omega)
    (fun j hj => by
      rw [show 16 * (v + 1) + 2 - (j + 1) = 16 * (v + 1) + (1 - j) by omega]
      exact nsmbTileAt_xover_vert prob c v (1 - j) hc1 hcC hxov (by omega) (by omega) (by omega))
    s4 (by omega) (by omega) hg4 hev4
  refine ⟨s5, nsmbReaches_trans hr0 (nsmbReaches_trans hr1 (nsmbReaches_trans hr2
    (nsmbReaches_trans hr3 (nsmbReaches_trans hr4 hr5)))), hx5, by omega, hg5, hev5⟩

theorem nsmb_crossCells_up (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (c v₀ n : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob)
    (hv : v₀ + n < maxVertexBound prob)
    (hxov : ∀ j < n, IsXoverCell prob c (v₀ + j)) :
    ∀ s : NsmbState, s.px = 16 * c + 8 → s.py = 16 * (v₀ + 1) →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = 16 * c + 8 ∧ s'.py = 16 * (v₀ + n + 1) ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  induction n with
  | zero =>
    intro s hx hy hg hev
    exact ⟨s, nsmbReaches_refl _ s, hx, by simpa using hy, hg, hev⟩
  | succ n ih =>
    intro s hx hy hg hev
    obtain ⟨s1, hr1, hx1, hy1, hg1, hev1⟩ := ih (by omega) (fun j hj => hxov j (by omega))
      s hx hy hg hev
    obtain ⟨s2, hr2, hx2, hy2, hg2, hev2⟩ := nsmb_crossCell_up game prob qs s1 c (v₀ + n)
      hc1 hcC (by omega) (hxov n (Nat.lt_succ_self _)) hx1 (by omega) hg1 hev1
    exact ⟨s2, nsmbReaches_trans hr1 hr2, hx2, by omega, hg2, hev2⟩

theorem nsmb_crossCells_down (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (c v₀ n : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob)
    (hv : v₀ + n < maxVertexBound prob)
    (hxov : ∀ j < n, IsXoverCell prob c (v₀ + j)) :
    ∀ s : NsmbState, s.px = 16 * c + 8 → s.py = 16 * (v₀ + n + 1) →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = 16 * c + 8 ∧ s'.py = 16 * (v₀ + 1) ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  induction n with
  | zero =>
    intro s hx hy hg hev
    exact ⟨s, nsmbReaches_refl _ s, hx, by simpa using hy, hg, hev⟩
  | succ n ih =>
    intro s hx hy hg hev
    obtain ⟨s1, hr1, hx1, hy1, hg1, hev1⟩ := nsmb_crossCell_down game prob qs s c (v₀ + n)
      hc1 hcC (by omega) (hxov n (Nat.lt_succ_self _)) hx (by omega) hg hev
    obtain ⟨s2, hr2, hx2, hy2, hg2, hev2⟩ := ih (by omega) (fun j hj => hxov j (by omega))
      s1 hx1 hy1 hg1 hev1
    exact ⟨s2, nsmbReaches_trans hr1 hr2, hx2, hy2, hg2, hev2⟩

theorem nsmbTileAt_edgeCol_lo (prob : ReachProblem ℕ IncDecNZPZLoc) (m lo ly : ℕ)
    (hm : m < prob.system.edges.length)
    (hlo : lo = min (prob.system.edges[m]).1 (prob.system.edges[m]).2)
    (hlt : lo < max (prob.system.edges[m]).1 (prob.system.edges[m]).2)
    (hly8 : 8 ≤ ly) (hly16 : ly < 16) :
    let c := 1 + 6 * prob.system.gadgets.length + m
    nsmbTileAt prob (16 * c + 8) (16 * (lo + 1) + ly) = .air := by
  intro c
  simp only [nsmbTileAt_eq]
  have hcdiv : (16 * c + 8) / 16 = c := by omega
  have hrdiv : (16 * (lo + 1) + ly) / 16 = lo + 1 := by omega
  have hlxmod : (16 * c + 8) % 16 = 8 := by omega
  have hlymod : (16 * (lo + 1) + ly) % 16 = ly := by omega
  rw [hcdiv, hrdiv, hlxmod, hlymod]
  simp only [show lo + 1 ≠ 0 by omega, show c ≠ 0 by omega,
    show c ≠ nsmbColsMax prob by simp only [nsmbColsMax_eq, c]; omega,
    show ¬(1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length) by dsimp [c]; omega, ite_false,
    show 6 * prob.system.gadgets.length + 1 ≤ c by dsimp [c]; omega,
    show c ≤ 6 * prob.system.gadgets.length + prob.system.edges.length by dsimp [c]; omega,
    and_self, ite_true, show c - (1 + 6 * prob.system.gadgets.length) = m by dsimp [c]; omega,
    List.getElem?_eq_getElem hm, Option.getD_some, ← hlo, hlt, Nat.add_sub_cancel]
  by_cases hly : ly = 8
  · simp [hly]
  · simp [hly, show 9 ≤ ly by omega]

theorem nsmbTileAt_edgeCol_hi (prob : ReachProblem ℕ IncDecNZPZLoc) (m hi ly : ℕ)
    (hm : m < prob.system.edges.length)
    (hhi : hi = max (prob.system.edges[m]).1 (prob.system.edges[m]).2)
    (hlt : min (prob.system.edges[m]).1 (prob.system.edges[m]).2 < hi)
    (hly8 : ly ≤ 8) :
    let c := 1 + 6 * prob.system.gadgets.length + m
    nsmbTileAt prob (16 * c + 8) (16 * (hi + 1) + ly) = .air := by
  intro c
  simp only [nsmbTileAt_eq]
  have hcdiv : (16 * c + 8) / 16 = c := by omega
  have hrdiv : (16 * (hi + 1) + ly) / 16 = hi + 1 := by omega
  have hlxmod : (16 * c + 8) % 16 = 8 := by omega
  have hlymod : (16 * (hi + 1) + ly) % 16 = ly := by omega
  rw [hcdiv, hrdiv, hlxmod, hlymod]
  simp only [show hi + 1 ≠ 0 by omega, show c ≠ 0 by omega,
    show c ≠ nsmbColsMax prob by simp only [nsmbColsMax_eq, c]; omega,
    show ¬(1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length) by dsimp [c]; omega, ite_false,
    show 6 * prob.system.gadgets.length + 1 ≤ c by dsimp [c]; omega,
    show c ≤ 6 * prob.system.gadgets.length + prob.system.edges.length by dsimp [c]; omega,
    and_self, ite_true, show c - (1 + 6 * prob.system.gadgets.length) = m by dsimp [c]; omega,
    List.getElem?_eq_getElem hm, Option.getD_some, ← hhi, hlt, Nat.add_sub_cancel,
    show hi ≠ min (prob.system.edges[m]).1 (prob.system.edges[m]).2 by omega]
  by_cases hly : ly = 8
  · simp [hly]
  · simp [hly, show ly ≤ 7 by omega]

theorem nsmbTileAt_edge_mid (prob : ReachProblem ℕ IncDecNZPZLoc) (m lo hi : ℕ)
    (hm : m < prob.system.edges.length)
    (hlo : lo = min (prob.system.edges[m]).1 (prob.system.edges[m]).2)
    (hhi : hi = max (prob.system.edges[m]).1 (prob.system.edges[m]).2)
    (hlt : lo < hi) :
    let c := 1 + 6 * prob.system.gadgets.length + m
    nsmbTileAt prob (16 * c + 8) (16 * (lo + 2)) = .air := by
  intro c
  by_cases heq : lo + 1 = hi
  · rw [show 16 * (lo + 2) = 16 * (hi + 1) + 0 by omega]
    exact nsmbTileAt_edgeCol_hi prob m hi 0 hm hhi (by omega) (by omega)
  · have hxov : IsXoverCell prob c (lo + 1) := by
      right
      refine ⟨by omega, by omega, ?_⟩
      dsimp only
      rw [show c - (1 + 6 * prob.system.gadgets.length) = m by dsimp [c]; omega,
        List.getElem?_eq_getElem hm, Option.getD_some, ← hlo, ← hhi]
      omega
    exact nsmbTileAt_xover_vert prob c (lo + 1) 0 (by omega)
      (by simp only [nsmbColsMax_eq]; omega) hxov (by omega) (by omega) (by omega)

theorem nsmb_traverseEdge (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (m v v' : ℕ)
    (hm : m < prob.system.edges.length)
    (hvw : (v = (prob.system.edges[m]).1 ∧ v' = (prob.system.edges[m]).2) ∨
      (v = (prob.system.edges[m]).2 ∧ v' = (prob.system.edges[m]).1))
    (hr : GoodRest prob qs v s) :
    ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧ GoodRest prob qs v' s' := by
  obtain ⟨hv, hpx, hpy, hg, hev⟩ := (goodRest_iff_parts prob qs v s).1 hr
  have hem : prob.system.edges[m] ∈ prob.system.edges := List.getElem_mem hm
  have hbd := lt_maxVertexBound_edge prob hem
  simp only [List.get_eq_getElem] at hbd
  have hv' : v' < maxVertexBound prob := by rcases hvw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  by_cases heqv : v = v'
  · subst heqv; exact ⟨s, nsmbReaches_refl _ s, hr⟩
  · let c := 1 + 6 * prob.system.gadgets.length + m
    have hc1 : 1 ≤ c := by dsimp [c]; omega
    have hcC : c < nsmbColsMax prob := by simp only [c, nsmbColsMax_eq]; omega
    have hcm : c - (1 + 6 * prob.system.gadgets.length) = m := by dsimp [c]; omega
    rcases Nat.lt_or_gt_of_ne heqv with hlt | hgt
    · have hlo : v = min (prob.system.edges[m]).1 (prob.system.edges[m]).2 := by
        rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hhi : v' = max (prob.system.edges[m]).1 (prob.system.edges[m]).2 := by
        rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hnot_lo : ¬ IsXoverCell prob c v := by
        rintro (⟨_, hle, _⟩ | ⟨_, _, hl, _⟩)
        · dsimp [c] at hle; omega
        · rw [hcm, List.getElem?_eq_getElem hm, Option.getD_some] at hl; omega
      have hnot_hi : ¬ IsXoverCell prob c v' := by
        rintro (⟨_, hle, _⟩ | ⟨_, _, _, hh⟩)
        · dsimp [c] at hle; omega
        · rw [hcm, List.getElem?_eq_getElem hm, Option.getD_some] at hh; omega
      have hxov_mid : ∀ j < v' - v - 1, IsXoverCell prob c (v + 1 + j) := by
        intro j hj; right; refine ⟨by dsimp [c]; omega, by dsimp [c]; omega, ?_⟩
        dsimp only; rw [hcm, List.getElem?_eq_getElem hm, Option.getD_some]; omega
      obtain ⟨s1, hr1, hx1, hy1, hg1, hev1⟩ := nsmb_walkHoriz_toCol game prob qs s c v
        hc1 hcC hv hnot_lo hpx hpy hg hev
      obtain ⟨s2, hr2, hx2, hy2, hg2, hev2⟩ := nsmb_walkColRange_up game prob qs c (16 * c + 8)
        (16 * (v + 1) + 8) 8 rfl (by omega) (by omega) (by omega)
        (fun j hj => by
          by_cases hj7 : j = 7
          · subst hj7; rw [show 16 * (v + 1) + 8 + 7 + 1 = 16 * (v + 2) by omega]
            exact nsmbTileAt_edge_mid prob m v v' hm hlo hhi hlt
          · rw [show 16 * (v + 1) + 8 + j + 1 = 16 * (v + 1) + (j + 9) by omega]
            exact nsmbTileAt_edgeCol_lo prob m v (j + 9) hm hlo (by omega) (by omega) (by omega))
        s1 hx1 hy1 hg1 hev1
      obtain ⟨s3, hr3, hx3, hy3, hg3, hev3⟩ := nsmb_crossCells_up game prob qs c (v + 1)
        (v' - v - 1) hc1 hcC (by omega) hxov_mid s2 hx2 (by omega) hg2 hev2
      obtain ⟨s4, hr4, hx4, hy4, hg4, hev4⟩ := nsmb_walkColRange_up game prob qs c (16 * c + 8)
        (16 * (v' + 1)) 8 rfl (by omega) (by omega) (by omega)
        (fun j hj => by
          rw [show 16 * (v' + 1) + j + 1 = 16 * (v' + 1) + (j + 1) by omega]
          exact nsmbTileAt_edgeCol_hi prob m v' (j + 1) hm hhi (by omega) (by omega))
        s3 hx3 (by rw [hy3]; congr 2; omega) hg3 hev3
      obtain ⟨s5, hr5, hx5, hy5, hg5, hev5⟩ := nsmb_walkHoriz_fromCol game prob qs s4 c v'
        hc1 hcC hv' hnot_hi hx4 (by omega) hg4 hev4
      refine ⟨s5, nsmbReaches_trans hr1 (nsmbReaches_trans hr2 (nsmbReaches_trans hr3
        (nsmbReaches_trans hr4 hr5))), ?_⟩
      exact (goodRest_iff_parts prob qs v' s5).2 ⟨hv', hx5, hy5, hg5, hev5⟩
    · have hlo : v' = min (prob.system.edges[m]).1 (prob.system.edges[m]).2 := by
        rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hhi : v = max (prob.system.edges[m]).1 (prob.system.edges[m]).2 := by
        rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hnot_hi : ¬ IsXoverCell prob c v := by
        rintro (⟨_, hle, _⟩ | ⟨_, _, _, hh⟩)
        · dsimp [c] at hle; omega
        · rw [hcm, List.getElem?_eq_getElem hm, Option.getD_some] at hh; omega
      have hnot_lo : ¬ IsXoverCell prob c v' := by
        rintro (⟨_, hle, _⟩ | ⟨_, _, hl, _⟩)
        · dsimp [c] at hle; omega
        · rw [hcm, List.getElem?_eq_getElem hm, Option.getD_some] at hl; omega
      have hxov_mid : ∀ j < v - v' - 1, IsXoverCell prob c (v' + 1 + j) := by
        intro j hj; right; refine ⟨by dsimp [c]; omega, by dsimp [c]; omega, ?_⟩
        dsimp only; rw [hcm, List.getElem?_eq_getElem hm, Option.getD_some]; omega
      obtain ⟨s1, hr1, hx1, hy1, hg1, hev1⟩ := nsmb_walkHoriz_toCol game prob qs s c v
        hc1 hcC hv hnot_hi hpx hpy hg hev
      obtain ⟨s2, hr2, hx2, hy2, hg2, hev2⟩ := nsmb_walkColRange_down game prob qs c
        (16 * (v + 1) + 8) 8 (by omega) (by omega) (by omega)
        (fun j hj => by
          rw [show 16 * (v + 1) + 8 - (j + 1) = 16 * (v + 1) + (7 - j) by omega]
          exact nsmbTileAt_edgeCol_hi prob m v (7 - j) hm hhi (by omega) (by omega))
        s1 hx1 hy1 hg1 hev1
      obtain ⟨s3, hr3, hx3, hy3, hg3, hev3⟩ := nsmb_crossCells_down game prob qs c (v' + 1)
        (v - v' - 1) hc1 hcC (by omega) hxov_mid s2 hx2 (by omega) hg2 hev2
      obtain ⟨s4, hr4, hx4, hy4, hg4, hev4⟩ := nsmb_walkColRange_down game prob qs c
        (16 * (v' + 2)) 8 (by omega) (by omega) (by omega)
        (fun j hj => by
          rw [show 16 * (v' + 2) - (j + 1) = 16 * (v' + 1) + (15 - j) by omega]
          exact nsmbTileAt_edgeCol_lo prob m v' (15 - j) hm hlo (by omega) (by omega) (by omega))
        s3 hx3 (by omega) hg3 hev3
      obtain ⟨s5, hr5, hx5, hy5, hg5, hev5⟩ := nsmb_walkHoriz_fromCol game prob qs s4 c v'
        hc1 hcC hv' hnot_lo hx4 (by omega) hg4 hev4
      refine ⟨s5, nsmbReaches_trans hr1 (nsmbReaches_trans hr2 (nsmbReaches_trans hr3
        (nsmbReaches_trans hr4 hr5))), ?_⟩
      exact (goodRest_iff_parts prob qs v' s5).2 ⟨hv', hx5, hy5, hg5, hev5⟩

end NsmbVerticalAndEdges

end Papers.arxiv_2405_10546
