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

public import Papers.arxiv_2405_10546.NSMBSoundnessPlayerGridBase

/-!
# NSMB Soundness Player Grid Step Preservation (Section 3, Theorem 3.1)

This module proves `nsmbSoundInv_player_grid`: any valid player step from `16 ≤ s.py` preserves
`NsmbSoundInv`, covering crossover cells, port columns, edge columns (`wireFwd`/`wireBwd`),
and boundary columns (`c = 0`, `c = nsmbColsMax prob`).
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbSoundnessPlayerGrid

private theorem grid_xover_blk (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (s : NsmbState) (nx ny lx' ly' : ℕ)
    (hpy16 : 16 ≤ s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hxov : IsXoverCell prob (s.px / 16) (s.py / 16 - 1))
    (hlx' : lx' < 16) (hly' : ly' < 16)
    (hx : nx = 16 * (s.px / 16) + lx') (hy : ny = 16 * (s.py / 16) + ly') :
    nsmbIsSolidTile (nsmbXoverTile (evXover prob (s.px / 16) (s.py / 16)) lx' ly')
      s.activeEvents = false := by
  have hxov_tile : nsmbTileAt prob (16 * (s.px / 16) + lx') (16 * (s.py / 16) + ly') =
      nsmbXoverTile (evXover prob (s.px / 16) (s.py / 16)) lx' ly' := by
    simp only [nsmbTileAt_eq]
    have hd1 : (16 * (s.px / 16) + lx') / 16 = s.px / 16 := by omega
    have hm1 : (16 * (s.px / 16) + lx') % 16 = lx' := by omega
    have hd2 : (16 * (s.py / 16) + ly') / 16 = s.py / 16 := by omega
    have hm2 : (16 * (s.py / 16) + ly') % 16 = ly' := by omega
    rw [hd1, hm1, hd2, hm2]
    simp only [show s.py / 16 ≠ 0 by omega, ↓reduceIte]
    rcases hxov with ⟨hc1, hc2, hlt⟩ | ⟨hc1, hc2, hlo, hhi⟩
    · have hc0 : s.px / 16 ≠ 0 := by omega
      have hcC : s.px / 16 ≠ nsmbColsMax prob := by simp only [nsmbColsMax_eq]; omega
      simp only [hc0, hcC, hc1, hc2, and_self, hlt, ↓reduceIte]
    · have hc0 : s.px / 16 ≠ 0 := by omega
      have hcC : s.px / 16 ≠ nsmbColsMax prob := by simp only [nsmbColsMax_eq]; omega
      have hn1 : ¬(1 ≤ s.px / 16 ∧ s.px / 16 ≤ 6 * prob.system.gadgets.length) := by omega
      simp only [hc0, hcC, hn1, hc1, hc2, and_self, ↓reduceIte]
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; omega)
  have hb := (grid_blocking_bounds game prob s.activeEvents hopen).2.2
  rw [hx, hy, hxov_tile] at hb
  exact hb

private theorem grid_xover_solid_false (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (s : NsmbState) (nx ny lx' ly' : ℕ)
    (hpy16 : 16 ≤ s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hxov : IsXoverCell prob (s.px / 16) (s.py / 16 - 1))
    (hlx' : lx' < 16) (hly' : ly' < 16) (hne1 : lx' ≠ 8) (hne2 : ly' ≠ 8)
    (hx : nx = 16 * (s.px / 16) + lx') (hy : ny = 16 * (s.py / 16) + ly') : False := by
  have hb := grid_xover_blk game prob s nx ny lx' ly' hpy16 hopen hxov hlx' hly' hx hy
  simp only [nsmbXoverTile_eq, hne2, hne1, ↓reduceIte, nsmbIsSolidTile_eq, Bool.true_eq_false] at hb

private theorem grid_xover_openTrue_false (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (s : NsmbState) (nx ny lx' ly' : ℕ)
    (hpy16 : 16 ≤ s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hxov : IsXoverCell prob (s.px / 16) (s.py / 16 - 1))
    (hlx' : lx' = 8) (hly' : ly' = 2 ∨ ly' = 13)
    (hx : nx = 16 * (s.px / 16) + lx') (hy : ny = 16 * (s.py / 16) + ly')
    (hno : evXover prob (s.px / 16) (s.py / 16) ∉ s.activeEvents) : False := by
  have hly8 : ly' ≠ 8 := by rcases hly' with rfl | rfl <;> omega
  have hb := grid_xover_blk game prob s nx ny lx' ly' hpy16 hopen hxov
    (by omega) (by rcases hly' with rfl | rfl <;> omega) hx hy
  simp only [nsmbXoverTile_eq, hly8, hlx', hly', ↓reduceIte, openWhenTrue_eq, nsmbIsSolidTile_eq,
    decide_eq_false_iff_not.mpr hno, beq_self_eq_true, Bool.true_eq_false] at hb

private theorem grid_xover_openFalse_false (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (s : NsmbState) (nx ny lx' ly' : ℕ)
    (hpy16 : 16 ≤ s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hxov : IsXoverCell prob (s.px / 16) (s.py / 16 - 1))
    (hlx' : lx' = 2 ∨ lx' = 13) (hly' : ly' = 8)
    (hx : nx = 16 * (s.px / 16) + lx') (hy : ny = 16 * (s.py / 16) + ly')
    (hin : evXover prob (s.px / 16) (s.py / 16) ∈ s.activeEvents) : False := by
  have hb := grid_xover_blk game prob s nx ny lx' ly' hpy16 hopen hxov
    (by rcases hlx' with rfl | rfl <;> omega) (by omega) hx hy
  simp only [nsmbXoverTile_eq, hly', hlx', ↓reduceIte, openWhenFalse_eq, nsmbIsSolidTile_eq,
    hin] at hb
  exact Bool.noConfusion (by simpa only [decide_true] using hb)

private theorem grid_step_xover_horiz (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (v : ℕ) (s : NsmbState) (nx ny x_tgt : ℕ)
    (hpy16 : 16 ≤ s.py) (hny16 : 16 ≤ ny)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hxov : IsXoverCell prob (s.px / 16) (s.py / 16 - 1))
    (hrb : s.py / 16 ≤ maxVertexBound prob)
    (hcell_old :
      let c := s.px / 16
      let r := s.py / 16
      let lx := s.px % 16
      let ly := s.py % 16
      let v_row := r - 1
      ((ly = 8 ∧ (lx = 0 ∨ lx = 15)) ∧ v = v_row) ∨
      (((ly = 8 ∧ 1 ≤ lx ∧ lx ≤ 14) ∨ (lx = 8 ∧ 3 ≤ ly ∧ ly ≤ 12)) ∧
        evXover prob c r ∉ s.activeEvents ∧ v = v_row))
    (hhoriz_exit : nx / 16 ≠ s.px / 16 → ny = s.py → v = s.py / 16 - 1 →
      NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
        (syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))))
    (hstay : nx / 16 = s.px / 16 → ny / 16 = s.py / 16 →
      let evs' := syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents)
      let lx' := nx % 16
      let ly' := ny % 16
      (((ly' = 8 ∧ (lx' = 0 ∨ lx' = 15)) ∧ v = s.py / 16 - 1) ∨
       (((ly' = 8 ∧ 1 ≤ lx' ∧ lx' ≤ 14) ∨ (lx' = 8 ∧ 3 ≤ ly' ∧ ly' ≤ 12)) ∧
         evXover prob (s.px / 16) (s.py / 16) ∉ evs' ∧ v = s.py / 16 - 1) ∨
       ((lx' = 8 ∧ (ly' = 0 ∨ ly' = 15)) ∧ v = x_tgt) ∨
       (((lx' = 8 ∧ 1 ≤ ly' ∧ ly' ≤ 14) ∨ (ly' = 8 ∧ 3 ≤ lx' ∧ lx' ≤ 12)) ∧
         evXover prob (s.px / 16) (s.py / 16) ∈ evs' ∧ v = x_tgt)) →
      NsmbSoundInv prob (NsmbState.mk nx ny s.goombas evs')) :
    NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
      (syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))) := by
  have hadj' := hadj
  have hspx_pos : s.px > 0 := by rcases hxov with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  simp only [playerAdj_eq, hspx_pos, show s.py > 0 by omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  rcases hcell_old with ⟨⟨hly8, hlx015⟩, hvr⟩ | ⟨⟨hxy, hno, hvr⟩⟩
  · have hxev := grid_evs_evXover_iff game prob s.goombas nx ny hny16 s.activeEvents (by omega)
      hrb hxov
    rcases hlx015 with hlx0 | hlx15
    · have hpx_eq : s.px = 16 * (s.px / 16) := by omega
      have hpy_eq : s.py = 16 * (s.py / 16) + 8 := by omega
      rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      · apply hstay (by omega) rfl
        right; left
        refine ⟨Or.inl ⟨by omega, by omega, by omega⟩, ?_, hvr⟩
        rw [hxev]; split_ifs with h1
        · exact not_false
        · exfalso; apply h1; left; exact ⟨by omega, by omega⟩
        · exfalso; apply h1; left; exact ⟨by omega, by omega⟩
      · clear hstay hhoriz_exit hxev
        exact False.elim (grid_xover_solid_false game prob s s.px (s.py + 1) 0 9 hpy16 hopen hxov
          (by decide) (by decide) (by decide) (by decide) hpx_eq (by omega))
      · exact hhoriz_exit (by omega) rfl hvr
      · clear hstay hhoriz_exit hxev
        exact False.elim (grid_xover_solid_false game prob s s.px (s.py - 1) 0 7 hpy16 hopen hxov
          (by decide) (by decide) (by decide) (by decide) hpx_eq (by omega))
    · have hpx_eq : s.px = 16 * (s.px / 16) + 15 := by omega
      have hpy_eq : s.py = 16 * (s.py / 16) + 8 := by omega
      rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      · exact hhoriz_exit (by omega) rfl hvr
      · clear hstay hhoriz_exit hxev
        exact False.elim (grid_xover_solid_false game prob s s.px (s.py + 1) 15 9 hpy16 hopen hxov
          (by decide) (by decide) (by decide) (by decide) hpx_eq (by omega))
      · apply hstay (by omega) rfl
        right; left
        refine ⟨Or.inl ⟨by omega, by omega, by omega⟩, ?_, hvr⟩
        rw [hxev]; split_ifs with h1
        · exact not_false
        · exfalso; apply h1; right; exact ⟨by omega, by omega⟩
        · exfalso; apply h1; right; exact ⟨by omega, by omega⟩
      · clear hstay hhoriz_exit hxev
        exact False.elim (grid_xover_solid_false game prob s s.px (s.py - 1) 15 7 hpy16 hopen hxov
          (by decide) (by decide) (by decide) (by decide) hpx_eq (by omega))
  · clear hhoriz_exit
    have hlx_bd : 1 ≤ s.px % 16 ∧ s.px % 16 ≤ 14 := by
      rcases hxy with ⟨_, h1, h14⟩ | ⟨h8, _⟩ <;> omega
    have hly_bd : 3 ≤ s.py % 16 ∧ s.py % 16 ≤ 12 := by
      rcases hxy with ⟨h8, _⟩ | ⟨_, h3, h12⟩ <;> omega
    have hno_step : ∀ (x' y' : ℕ), x' / 16 = s.px / 16 → y' / 16 = s.py / 16 →
        1 ≤ x' % 16 → x' % 16 ≤ 14 → 3 ≤ y' % 16 → y' % 16 ≤ 12 →
        evXover prob (s.px / 16) (s.py / 16) ∉ syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true x' y' s.activeEvents) := by
      intro x' y' hxc hyr hx1 hx14 hy3 hy12
      rw [grid_evs_evXover_iff game prob s.goombas x' y' (by omega) s.activeEvents (by omega)
        hrb hxov]
      split_ifs with h1 h2
      · simp
      · exfalso; rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · exact hno
    rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · by_cases hly8 : s.py % 16 = 8
      · apply hstay (by clear hstay hno_step; omega) rfl
        by_cases h14 : s.px % 16 = 14
        · left; exact ⟨⟨hly8, Or.inr (by omega)⟩, hvr⟩
        · right; left
          exact ⟨Or.inl ⟨hly8, by omega, by omega⟩,
            hno_step (s.px + 1) s.py (by omega) rfl (by omega) (by omega) (by omega) (by omega),
            hvr⟩
      · have hlx8 : s.px % 16 = 8 := by rcases hxy with ⟨_, _⟩ | ⟨h8, _⟩ <;> omega
        clear hstay hno_step
        exact False.elim (grid_xover_solid_false game prob s (s.px + 1) s.py 9 (s.py % 16) hpy16
          hopen hxov (by decide) (by omega) (by decide) hly8 (by omega) (by omega))
    · by_cases hlx8 : s.px % 16 = 8
      · by_cases h12 : s.py % 16 = 12
        · clear hstay hno_step
          exact False.elim (grid_xover_openTrue_false game prob s s.px (s.py + 1) 8 13 hpy16
            hopen hxov rfl (Or.inr rfl) (by omega) (by omega) hno)
        · apply hstay rfl (by clear hstay hno_step; omega)
          right; left
          exact ⟨Or.inr ⟨by omega, by omega, by omega⟩,
            hno_step s.px (s.py + 1) rfl (by omega) (by omega) (by omega) (by omega) (by omega),
            hvr⟩
      · have hly8 : s.py % 16 = 8 := by rcases hxy with ⟨h8, _⟩ | ⟨h8, _⟩ <;> omega
        clear hstay hno_step
        exact False.elim (grid_xover_solid_false game prob s s.px (s.py + 1) (s.px % 16) 9 hpy16
          hopen hxov (by omega) (by decide) hlx8 (by decide) (by omega) (by omega))
    · by_cases hly8 : s.py % 16 = 8
      · apply hstay (by clear hstay hno_step; omega) rfl
        by_cases h1 : s.px % 16 = 1
        · left; exact ⟨⟨hly8, Or.inl (by omega)⟩, hvr⟩
        · right; left
          exact ⟨Or.inl ⟨hly8, by omega, by omega⟩,
            hno_step (s.px - 1) s.py (by omega) rfl (by omega) (by omega) (by omega) (by omega),
            hvr⟩
      · have hlx8 : s.px % 16 = 8 := by rcases hxy with ⟨_, _⟩ | ⟨h8, _⟩ <;> omega
        clear hstay hno_step
        exact False.elim (grid_xover_solid_false game prob s (s.px - 1) s.py 7 (s.py % 16) hpy16
          hopen hxov (by decide) (by omega) (by decide) hly8 (by omega) (by omega))
    · by_cases hlx8 : s.px % 16 = 8
      · by_cases h3 : s.py % 16 = 3
        · clear hstay hno_step
          exact False.elim (grid_xover_openTrue_false game prob s s.px (s.py - 1) 8 2 hpy16
            hopen hxov rfl (Or.inl rfl) (by omega) (by omega) hno)
        · apply hstay rfl (by clear hstay hno_step; omega)
          right; left
          exact ⟨Or.inr ⟨by omega, by omega, by omega⟩,
            hno_step s.px (s.py - 1) rfl (by omega) (by omega) (by omega) (by omega) (by omega),
            hvr⟩
      · have hly8 : s.py % 16 = 8 := by rcases hxy with ⟨h8, _⟩ | ⟨h8, _⟩ <;> omega
        clear hstay hno_step
        exact False.elim (grid_xover_solid_false game prob s s.px (s.py - 1) (s.px % 16) 7 hpy16
          hopen hxov (by omega) (by decide) hlx8 (by decide) (by omega) (by omega))

private theorem grid_step_xover_vert (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (v : ℕ) (s : NsmbState) (nx ny x_tgt : ℕ)
    (hpy16 : 16 ≤ s.py) (hny16 : 16 ≤ ny)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hxov : IsXoverCell prob (s.px / 16) (s.py / 16 - 1))
    (hrb : s.py / 16 ≤ maxVertexBound prob)
    (hcell_old :
      let c := s.px / 16
      let r := s.py / 16
      let lx := s.px % 16
      let ly := s.py % 16
      ((lx = 8 ∧ (ly = 0 ∨ ly = 15)) ∧ v = x_tgt) ∨
      (((lx = 8 ∧ 1 ≤ ly ∧ ly ≤ 14) ∨ (ly = 8 ∧ 3 ≤ lx ∧ lx ≤ 12)) ∧
        evXover prob c r ∈ s.activeEvents ∧ v = x_tgt))
    (hvert_exit_up : ny / 16 < s.py / 16 → nx = s.px → s.px % 16 = 8 → s.py % 16 = 0 →
      v = x_tgt → NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
        (syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))))
    (hvert_exit_down : s.py / 16 < ny / 16 → nx = s.px → s.px % 16 = 8 → s.py % 16 = 15 →
      v = x_tgt → NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
        (syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))))
    (hstay : nx / 16 = s.px / 16 → ny / 16 = s.py / 16 →
      let evs' := syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents)
      let lx' := nx % 16
      let ly' := ny % 16
      (((ly' = 8 ∧ (lx' = 0 ∨ lx' = 15)) ∧ v = s.py / 16 - 1) ∨
       (((ly' = 8 ∧ 1 ≤ lx' ∧ lx' ≤ 14) ∨ (lx' = 8 ∧ 3 ≤ ly' ∧ ly' ≤ 12)) ∧
         evXover prob (s.px / 16) (s.py / 16) ∉ evs' ∧ v = s.py / 16 - 1) ∨
       ((lx' = 8 ∧ (ly' = 0 ∨ ly' = 15)) ∧ v = x_tgt) ∨
       (((lx' = 8 ∧ 1 ≤ ly' ∧ ly' ≤ 14) ∨ (ly' = 8 ∧ 3 ≤ lx' ∧ lx' ≤ 12)) ∧
         evXover prob (s.px / 16) (s.py / 16) ∈ evs' ∧ v = x_tgt)) →
      NsmbSoundInv prob (NsmbState.mk nx ny s.goombas evs')) :
    NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
      (syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))) := by
  have hadj' := hadj
  have hspx_pos : s.px > 0 := by rcases hxov with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  simp only [playerAdj_eq, hspx_pos, show s.py > 0 by omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  rcases hcell_old with ⟨⟨hlx8, hly015⟩, hvt⟩ | ⟨⟨hxy, hin, hvt⟩⟩
  · have hxev := grid_evs_evXover_iff game prob s.goombas nx ny hny16 s.activeEvents (by omega)
      hrb hxov
    rcases hly015 with hly0 | hly15
    · have hpx_eq : s.px = 16 * (s.px / 16) + 8 := by omega
      have hpy_eq : s.py = 16 * (s.py / 16) := by omega
      rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      · clear hstay hvert_exit_up hvert_exit_down hxev
        exact False.elim (grid_xover_solid_false game prob s (s.px + 1) s.py 9 0 hpy16 hopen hxov
          (by decide) (by decide) (by decide) (by decide) (by omega) hpy_eq)
      · apply hstay rfl (by omega)
        right; right; right
        refine ⟨Or.inl ⟨by omega, by omega, by omega⟩, ?_, hvt⟩
        rw [hxev]; split_ifs with h1 h2
        · exfalso; rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · exfalso; apply h2; left; exact ⟨by omega, by omega⟩
      · clear hstay hvert_exit_up hvert_exit_down hxev
        exact False.elim (grid_xover_solid_false game prob s (s.px - 1) s.py 7 0 hpy16 hopen hxov
          (by decide) (by decide) (by decide) (by decide) (by omega) hpy_eq)
      · exact hvert_exit_up (by omega) rfl (by omega) hly0 hvt
    · have hpx_eq : s.px = 16 * (s.px / 16) + 8 := by omega
      have hpy_eq : s.py = 16 * (s.py / 16) + 15 := by omega
      rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      · clear hstay hvert_exit_up hvert_exit_down hxev
        exact False.elim (grid_xover_solid_false game prob s (s.px + 1) s.py 9 15 hpy16 hopen hxov
          (by decide) (by decide) (by decide) (by decide) (by omega) hpy_eq)
      · exact hvert_exit_down (by omega) rfl (by omega) hly15 hvt
      · clear hstay hvert_exit_up hvert_exit_down hxev
        exact False.elim (grid_xover_solid_false game prob s (s.px - 1) s.py 7 15 hpy16 hopen hxov
          (by decide) (by decide) (by decide) (by decide) (by omega) hpy_eq)
      · apply hstay rfl (by clear hxev hstay hvert_exit_up hvert_exit_down; omega)
        right; right; right
        refine ⟨Or.inl ⟨by omega, by omega, by omega⟩, ?_, hvt⟩
        rw [hxev]; split_ifs with h1 h2
        · exfalso; rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        · exfalso; apply h2; right; exact ⟨by omega, by omega⟩
  · clear hvert_exit_up hvert_exit_down
    have hlx_bd : 3 ≤ s.px % 16 ∧ s.px % 16 ≤ 12 := by
      rcases hxy with ⟨h8, _⟩ | ⟨_, h3, h12⟩ <;> omega
    have hly_bd : 1 ≤ s.py % 16 ∧ s.py % 16 ≤ 14 := by
      rcases hxy with ⟨_, h1, h14⟩ | ⟨h8, _⟩ <;> omega
    have hin_step : ∀ (x' y' : ℕ), x' / 16 = s.px / 16 → y' / 16 = s.py / 16 →
        3 ≤ x' % 16 → x' % 16 ≤ 12 → 1 ≤ y' % 16 → y' % 16 ≤ 14 →
        evXover prob (s.px / 16) (s.py / 16) ∈ syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true x' y' s.activeEvents) := by
      intro x' y' hxc hyr hx3 hx12 hy1 hy14
      rw [grid_evs_evXover_iff game prob s.goombas x' y' (by omega) s.activeEvents (by omega)
        hrb hxov]
      split_ifs with h1 h2
      · exfalso; rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · exact hin
    rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · by_cases hly8 : s.py % 16 = 8
      · by_cases h12 : s.px % 16 = 12
        · clear hstay hin_step
          exact False.elim (grid_xover_openFalse_false game prob s (s.px + 1) s.py 13 8 hpy16
            hopen hxov (Or.inr rfl) rfl (by omega) (by omega) hin)
        · apply hstay (by clear hstay hin_step; omega) rfl
          right; right; right
          exact ⟨Or.inr ⟨hly8, by omega, by omega⟩,
            hin_step (s.px + 1) s.py (by omega) rfl (by omega) (by omega) (by omega) (by omega),
            hvt⟩
      · have hlx8 : s.px % 16 = 8 := by rcases hxy with ⟨h8, _⟩ | ⟨h8, _⟩ <;> omega
        clear hstay hin_step
        exact False.elim (grid_xover_solid_false game prob s (s.px + 1) s.py 9 (s.py % 16) hpy16
          hopen hxov (by decide) (by omega) (by decide) hly8 (by omega) (by omega))
    · by_cases hlx8 : s.px % 16 = 8
      · apply hstay rfl (by clear hstay hin_step; omega)
        by_cases h14 : s.py % 16 = 14
        · right; right; left; exact ⟨⟨hlx8, Or.inr (by omega)⟩, hvt⟩
        · right; right; right
          exact ⟨Or.inl ⟨hlx8, by omega, by omega⟩,
            hin_step s.px (s.py + 1) rfl (by omega) (by omega) (by omega) (by omega) (by omega),
            hvt⟩
      · have hly8 : s.py % 16 = 8 := by rcases hxy with ⟨h8, _⟩ | ⟨h8, _⟩ <;> omega
        clear hstay hin_step
        exact False.elim (grid_xover_solid_false game prob s s.px (s.py + 1) (s.px % 16) 9 hpy16
          hopen hxov (by omega) (by decide) hlx8 (by decide) (by omega) (by omega))
    · by_cases hly8 : s.py % 16 = 8
      · by_cases h3 : s.px % 16 = 3
        · clear hstay hin_step
          exact False.elim (grid_xover_openFalse_false game prob s (s.px - 1) s.py 2 8 hpy16
            hopen hxov (Or.inl rfl) rfl (by omega) (by omega) hin)
        · apply hstay (by clear hstay hin_step; omega) rfl
          right; right; right
          exact ⟨Or.inr ⟨hly8, by omega, by omega⟩,
            hin_step (s.px - 1) s.py (by omega) rfl (by omega) (by omega) (by omega) (by omega),
            hvt⟩
      · have hlx8 : s.px % 16 = 8 := by rcases hxy with ⟨h8, _⟩ | ⟨h8, _⟩ <;> omega
        clear hstay hin_step
        exact False.elim (grid_xover_solid_false game prob s (s.px - 1) s.py 7 (s.py % 16) hpy16
          hopen hxov (by decide) (by omega) (by decide) hly8 (by omega) (by omega))
    · by_cases hlx8 : s.px % 16 = 8
      · apply hstay rfl (by clear hstay hin_step; omega)
        by_cases h1 : s.py % 16 = 1
        · right; right; left; exact ⟨⟨hlx8, Or.inl (by omega)⟩, hvt⟩
        · right; right; right
          exact ⟨Or.inl ⟨hlx8, by omega, by omega⟩,
            hin_step s.px (s.py - 1) rfl (by omega) (by omega) (by omega) (by omega) (by omega),
            hvt⟩
      · have hly8 : s.py % 16 = 8 := by rcases hxy with ⟨h8, _⟩ | ⟨h8, _⟩ <;> omega
        clear hstay hin_step
        exact False.elim (grid_xover_solid_false game prob s s.px (s.py - 1) (s.px % 16) 7 hpy16
          hopen hxov (by omega) (by decide) hlx8 (by decide) (by omega) (by omega))


private theorem grid_step_xover_cell (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (_qs : List ℕ) (v : ℕ) (s : NsmbState) (nx ny x_tgt : ℕ)
    (hpy16 : 16 ≤ s.py) (hny16 : 16 ≤ ny)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (_hgad : NsmbGadSound prob _qs s) (_hloc : NsmbLocSound prob _qs v s)
    (_hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨_qs, v⟩)
    (hxov : IsXoverCell prob (s.px / 16) (s.py / 16 - 1))
    (hrb : s.py / 16 ≤ maxVertexBound prob)
    (hcell_old :
      let c := s.px / 16
      let r := s.py / 16
      let lx := s.px % 16
      let ly := s.py % 16
      let v_row := r - 1
      ((ly = 8 ∧ (lx = 0 ∨ lx = 15)) ∧ v = v_row) ∨
      (((ly = 8 ∧ 1 ≤ lx ∧ lx ≤ 14) ∨ (lx = 8 ∧ 3 ≤ ly ∧ ly ≤ 12)) ∧
        evXover prob c r ∉ s.activeEvents ∧ v = v_row) ∨
      ((lx = 8 ∧ (ly = 0 ∨ ly = 15)) ∧ v = x_tgt) ∨
      (((lx = 8 ∧ 1 ≤ ly ∧ ly ≤ 14) ∨ (ly = 8 ∧ 3 ≤ lx ∧ lx ≤ 12)) ∧
        evXover prob c r ∈ s.activeEvents ∧ v = x_tgt))
    (hhoriz_exit : nx / 16 ≠ s.px / 16 → ny = s.py → v = s.py / 16 - 1 →
      NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
        (syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))))
    (hvert_exit_up : ny / 16 < s.py / 16 → nx = s.px → s.px % 16 = 8 → s.py % 16 = 0 →
      v = x_tgt → NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
        (syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))))
    (hvert_exit_down : s.py / 16 < ny / 16 → nx = s.px → s.px % 16 = 8 → s.py % 16 = 15 →
      v = x_tgt → NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
        (syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))))
    (hstay : nx / 16 = s.px / 16 → ny / 16 = s.py / 16 →
      let evs' := syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents)
      let lx' := nx % 16
      let ly' := ny % 16
      (((ly' = 8 ∧ (lx' = 0 ∨ lx' = 15)) ∧ v = s.py / 16 - 1) ∨
       (((ly' = 8 ∧ 1 ≤ lx' ∧ lx' ≤ 14) ∨ (lx' = 8 ∧ 3 ≤ ly' ∧ ly' ≤ 12)) ∧
         evXover prob (s.px / 16) (s.py / 16) ∉ evs' ∧ v = s.py / 16 - 1) ∨
       ((lx' = 8 ∧ (ly' = 0 ∨ ly' = 15)) ∧ v = x_tgt) ∨
       (((lx' = 8 ∧ 1 ≤ ly' ∧ ly' ≤ 14) ∨ (ly' = 8 ∧ 3 ≤ lx' ∧ lx' ≤ 12)) ∧
         evXover prob (s.px / 16) (s.py / 16) ∈ evs' ∧ v = x_tgt)) →
      NsmbSoundInv prob (NsmbState.mk nx ny s.goombas evs')) :
    NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
      (syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))) := by
  rcases hcell_old with h | h | h | h
  · exact grid_step_xover_horiz game prob v s nx ny x_tgt hpy16 hny16 hadj hopen hxov hrb
      (Or.inl h) hhoriz_exit hstay
  · exact grid_step_xover_horiz game prob v s nx ny x_tgt hpy16 hny16 hadj hopen hxov hrb
      (Or.inr h) hhoriz_exit hstay
  · exact grid_step_xover_vert game prob v s nx ny x_tgt hpy16 hny16 hadj hopen hxov hrb
      (Or.inl h) hvert_exit_up hvert_exit_down hstay
  · exact grid_step_xover_vert game prob v s nx ny x_tgt hpy16 hny16 hadj hopen hxov hrb
      (Or.inr h) hvert_exit_up hvert_exit_down hstay

private theorem grid_step_ly8_only (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (nx ny : ℕ)
    (hpy16 : 16 ≤ s.py) (hny16 : 16 ≤ ny)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
    (hly8 : s.py % 16 = 8) (hv_eq : v = s.py / 16 - 1)
    (hsolid_vert : ∀ y' : ℕ, y' / 16 = s.py / 16 → y' % 16 = 7 ∨ y' % 16 = 9 →
      nsmbTileAt prob s.px y' = .solid)
    (hstay_cell : nx / 16 = s.px / 16 → ny = s.py →
      NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
        (syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents)))) :
    NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
      (syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))) := by
  have hadj' := hadj
  by_cases hpx0 : s.px > 0
  · simp only [playerAdj_eq, hpx0, show s.py > 0 by omega, ↓reduceIte,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hadj'
    rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · by_cases hdiv : (s.px + 1) / 16 = s.px / 16
      · exact hstay_cell hdiv rfl
      · exact grid_horiz_exit_step game prob qs v s (s.px + 1) hpy16 hadj hopen hgad hloc hr hdiv
          hv_eq
    · exfalso
      exact grid_tile_solid_absurd game prob s.activeEvents
        (hsolid_vert (s.py + 1) (by omega) (Or.inr (by omega))) hopen
    · by_cases hdiv : (s.px - 1) / 16 = s.px / 16
      · exact hstay_cell hdiv rfl
      · exact grid_horiz_exit_step game prob qs v s (s.px - 1) hpy16 hadj hopen hgad hloc hr hdiv
          hv_eq
    · exfalso
      exact grid_tile_solid_absurd game prob s.activeEvents
        (hsolid_vert (s.py - 1) (by omega) (Or.inl (by omega))) hopen
  · simp only [playerAdj_eq, hpx0, show s.py > 0 by omega, ↓reduceIte, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hadj'
    rcases hadj' with heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    · exact hstay_cell (by omega) rfl
    · exfalso
      exact grid_tile_solid_absurd game prob s.activeEvents
        (hsolid_vert (s.py + 1) (by omega) (Or.inr (by omega))) hopen
    · exfalso
      exact grid_tile_solid_absurd game prob s.activeEvents
        (hsolid_vert (s.py - 1) (by omega) (Or.inl (by omega))) hopen

private theorem grid_step_port_col (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (nx ny : ℕ)
    (hpy16 : 16 ≤ s.py) (hny16 : 16 ≤ ny)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
    (hc1 : 1 ≤ s.px / 16) (hc2 : s.px / 16 ≤ 6 * prob.system.gadgets.length) :
    NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
      (syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))) := by
  let c := s.px / 16
  let r := s.py / 16
  let k := (c - 1) / 6
  let idx := (c - 1) % 6
  let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
  have hk : k < prob.system.gadgets.length := by dsimp [k, c]; omega
  have hi : idx < 6 := Nat.mod_lt _ (by omega)
  have hc0 : s.px / 16 ≠ 0 := by omega
  have hcC : s.px / 16 ≠ nsmbColsMax prob := by simp only [nsmbColsMax_eq]; omega
  have htgt_bd : tgt < maxVertexBound prob := by
    have hgm := List.getElem_mem hk
    have hbd := lt_maxVertexBound_port prob hgm (nsmbPortOfIdx idx)
    dsimp [tgt]
    rw [List.getElem?_eq_getElem hk, Option.getD_some]
    exact hbd
  have hloc' := hloc.2.2.2.2.2
  simp only [show ¬(s.py < 16) by omega, ↓reduceIte] at hloc'
  simp only [hc0, hcC, hc1, hc2, and_self, ↓reduceIte] at hloc'
  by_cases hgt : tgt < r - 1
  · have hgt' := hgt; dsimp only [tgt, r, k, idx, c] at hgt'
    simp only [hgt', ↓reduceIte] at hloc'
    apply grid_step_ly8_only game prob qs v s nx ny hpy16 hny16 hadj hopen hgad hloc hr hloc'.1
      hloc'.2
    · intro y' hy' h79
      have hnlt : ¬(s.py / 16 - 1 < tgt) := by dsimp [tgt, k, idx, c] at *; omega
      have hne : s.py / 16 - 1 ≠ tgt := by dsimp [tgt, k, idx, c] at *; omega
      dsimp only [tgt, k, idx, c] at hnlt hne
      simp only [nsmbTileAt_eq]
      simp only [hy', show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1, hc2, and_self, hnlt, hne,
        ↓reduceIte]
      simp [show y' % 16 ≠ 8 by omega]
    · intro hdiv hy_eq
      subst hy_eq
      refine grid_step_common game prob qs v v s nx s.py hpy16 hpy16 hloc.1 hadj hopen hgad
        hloc hr ?_
      dsimp only
      simp only [hdiv, hc0, hcC, hc1, hc2, and_self, ↓reduceIte, hgt']
      exact ⟨hloc'.1, hloc'.2⟩
  · have hgt' := hgt; dsimp only [tgt, r, k, idx, c] at hgt'
    by_cases heq : r - 1 = tgt
    · have heq' := heq; dsimp only [tgt, r, k, idx, c] at heq'
      simp only [hgt', ↓reduceIte] at hloc'
      simp only [heq', ↓reduceIte] at hloc'
      rcases hloc' with ⟨hvt, hbr⟩
      rcases hbr with hly8 | ⟨hlx8, hly7, hly6⟩
      · have hadj' := hadj
        simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hadj'
        rcases hadj' with hmov | hmov | hmov | hmov <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmov
        · by_cases hdiv : (s.px + 1) / 16 = s.px / 16
          · refine grid_step_common game prob qs v v s (s.px + 1) s.py hpy16 hpy16 hloc.1 hadj
              hopen hgad hloc hr ?_
            dsimp only
            simp only [hdiv, hc0, hcC, hc1, hc2, and_self, hgt', ↓reduceIte]
            simp only [heq', ↓reduceIte]
            exact ⟨hvt, Or.inl hly8⟩
          · exact grid_horiz_exit_step game prob qs v s (s.px + 1) hpy16 hadj hopen hgad hloc hr
              hdiv (by omega)
        · exfalso
          refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px) (y := s.py + 1) ?_
            hopen
          simp only [nsmbTileAt_eq]
          have hd2 : (s.py + 1) / 16 = s.py / 16 := by omega
          have hm2 : (s.py + 1) % 16 = 9 := by omega
          rw [hd2, hm2]
          simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1, hc2, and_self, ↓reduceIte]
          simp only [heq', ↓reduceIte]
          simp
        · by_cases hdiv : (s.px - 1) / 16 = s.px / 16
          · refine grid_step_common game prob qs v v s (s.px - 1) s.py hpy16 hpy16 hloc.1 hadj
              hopen hgad hloc hr ?_
            dsimp only
            simp only [hdiv, hc0, hcC, hc1, hc2, and_self, hgt', ↓reduceIte]
            simp only [heq', ↓reduceIte]
            exact ⟨hvt, Or.inl hly8⟩
          · exact grid_horiz_exit_step game prob qs v s (s.px - 1) hpy16 hadj hopen hgad hloc hr
              hdiv (by omega)
        · by_cases hlx8 : s.px % 16 = 8
          · refine grid_step_common game prob qs v v s s.px (s.py - 1) hpy16 hny16 hloc.1 hadj
              hopen hgad hloc hr ?_
            have hd2 : (s.py - 1) / 16 = s.py / 16 := by omega
            have hm2 : (s.py - 1) % 16 = 7 := by omega
            dsimp only
            simp only [hd2, hm2, hc0, hcC, hc1, hc2, and_self, hgt', ↓reduceIte]
            simp only [heq', ↓reduceIte]
            exact ⟨hvt, Or.inr ⟨hlx8, by omega, fun h => by omega⟩⟩
          · exfalso
            refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px) (y := s.py - 1) ?_
              hopen
            simp only [nsmbTileAt_eq]
            have hd2 : (s.py - 1) / 16 = s.py / 16 := by omega
            have hm2 : (s.py - 1) % 16 = 7 := by omega
            rw [hd2, hm2]
            simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1, hc2, and_self, ↓reduceIte]
            simp only [heq', ↓reduceIte]
            simp [hlx8]
      · have hpx_eq : s.px = 16 * c + 8 := by dsimp [c]; omega
        have hadj' := hadj
        simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hadj'
        rcases hadj' with hmov | hmov | hmov | hmov <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmov
        · exfalso
          refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px + 1) (y := s.py) ?_
            hopen
          simp only [nsmbTileAt_eq]
          have hd1 : (s.px + 1) / 16 = s.px / 16 := by omega
          have hm1 : (s.px + 1) % 16 = 9 := by omega
          rw [hd1, hm1]
          simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1, hc2, and_self, ↓reduceIte]
          simp only [heq', ↓reduceIte]
          simp [show s.py % 16 ≠ 8 by omega]
        · refine grid_step_common game prob qs v v s s.px (s.py + 1) hpy16 hny16 hloc.1 hadj
            hopen hgad hloc hr ?_
          have hd2 : (s.py + 1) / 16 = s.py / 16 := by omega
          dsimp only
          simp only [hd2, hc0, hcC, hc1, hc2, and_self, hgt', ↓reduceIte]
          simp only [heq', ↓reduceIte]
          by_cases hly7' : s.py % 16 = 7
          · exact ⟨hvt, Or.inl (by omega)⟩
          · refine ⟨hvt, Or.inr ⟨hlx8, by omega, fun hm6 => ?_⟩⟩
            have hly5' : s.py % 16 = 5 := by omega
            have hblk : nsmbTileAt prob s.px (s.py + 1) = openWhenTrue (evPortOW prob k idx) := by
              simp only [nsmbTileAt_eq]
              rw [hd2, show (s.py + 1) % 16 = 6 by omega]
              simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1, hc2, and_self, ↓reduceIte]
              simp only [heq', hlx8, ↓reduceIte]
              simp [k, idx, c]
            have hb := (grid_blocking_bounds game prob s.activeEvents hopen).2.2
            rw [hblk] at hb
            have hold_in : evPortOW prob k idx ∈ s.activeEvents := by
              by_contra hnot; simp [nsmbIsSolidTile_eq, hnot] at hb
            rw [grid_evs_evPortOW_iff game prob s.goombas s.px (s.py + 1) hny16 s.activeEvents
              hk hi]
            have hnt5 : ¬(s.px = 16 * (1 + 6 * k + idx) + 8 ∧ s.py + 1 = 16 * (tgt + 1) + 5) := by
              omega
            have hnt7 : ¬(s.px = 16 * (1 + 6 * k + idx) + 8 ∧ s.py + 1 = 16 * (tgt + 1) + 7) := by
              omega
            dsimp only [tgt] at hnt5 hnt7
            simp only [hnt5, hnt7, ↓reduceIte]
            exact hold_in
        · exfalso
          refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px - 1) (y := s.py) ?_
            hopen
          simp only [nsmbTileAt_eq]
          have hd1 : (s.px - 1) / 16 = s.px / 16 := by omega
          have hm1 : (s.px - 1) % 16 = 7 := by omega
          rw [hd1, hm1]
          simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1, hc2, and_self, ↓reduceIte]
          simp only [heq', ↓reduceIte]
          simp [show s.py % 16 ≠ 8 by omega]
        · by_cases h0 : s.py % 16 = 0
          · refine grid_step_common game prob qs v v s s.px (s.py - 1) hpy16 hny16 hloc.1 hadj
              hopen hgad hloc hr ?_
            have hd2 : (s.py - 1) / 16 = s.py / 16 - 1 := by omega
            have hm2 : (s.py - 1) % 16 = 15 := by omega
            have hlt' : s.py / 16 - 1 - 1 < tgt := by dsimp [tgt, k, idx, c]; omega
            have hn1 : ¬(tgt < s.py / 16 - 1 - 1) := by omega
            have hn2 : s.py / 16 - 1 - 1 ≠ tgt := by omega
            dsimp only [tgt, k, idx, c] at hn1 hn2
            dsimp only
            simp only [hd2, hm2, hc0, hcC, hc1, hc2, and_self, ↓reduceIte, hn1, hn2]
            exact ⟨⟨fun _ _ => hvt, fun _ _ => hvt, fun _ _ => hvt, fun _ _ => hvt⟩,
              Or.inr (Or.inr (Or.inl ⟨⟨hlx8, Or.inr trivial⟩, hvt⟩))⟩
          · refine grid_step_common game prob qs v v s s.px (s.py - 1) hpy16 hny16 hloc.1 hadj
              hopen hgad hloc hr ?_
            have hd2 : (s.py - 1) / 16 = s.py / 16 := by omega
            dsimp only
            simp only [hd2, hc0, hcC, hc1, hc2, and_self, hgt', ↓reduceIte]
            simp only [heq', ↓reduceIte]
            refine ⟨hvt, Or.inr ⟨hlx8, by omega, fun hm6 => ?_⟩⟩
            have hly7' : s.py % 16 = 7 := by omega
            have hblk : nsmbTileAt prob s.px (s.py - 1) = openWhenTrue (evPortOW prob k idx) := by
              simp only [nsmbTileAt_eq]
              rw [hd2, show (s.py - 1) % 16 = 6 by omega]
              simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1, hc2, and_self, ↓reduceIte]
              simp only [heq', hlx8, ↓reduceIte]
              simp [k, idx, c]
            have hb := (grid_blocking_bounds game prob s.activeEvents hopen).2.2
            rw [hblk] at hb
            have hold_in : evPortOW prob k idx ∈ s.activeEvents := by
              by_contra hnot; simp [nsmbIsSolidTile_eq, hnot] at hb
            rw [grid_evs_evPortOW_iff game prob s.goombas s.px (s.py - 1) hny16 s.activeEvents
              hk hi]
            have hnt5 : ¬(s.px = 16 * (1 + 6 * k + idx) + 8 ∧ s.py - 1 = 16 * (tgt + 1) + 5) := by
              omega
            have hnt7 : ¬(s.px = 16 * (1 + 6 * k + idx) + 8 ∧ s.py - 1 = 16 * (tgt + 1) + 7) := by
              omega
            dsimp only [tgt] at hnt5 hnt7
            simp only [hnt5, hnt7, ↓reduceIte]
            exact hold_in
    · have heq' := heq; dsimp only [tgt, r, k, idx, c] at heq'
      have hlt_tgt : r - 1 < tgt := by omega
      simp only [hgt', heq', ↓reduceIte] at hloc'
      have hxov_bd := isXoverCell_of_port prob hc1 hc2 (by omega) hlt_tgt
      refine grid_step_xover_cell game prob qs v s nx ny tgt hpy16 hny16 hadj hopen hgad hloc hr
        hxov_bd.1 hxov_bd.2 hloc'.2 ?_ ?_ ?_ ?_
      · intro hdiff hy_eq hv_row
        subst hy_eq
        exact grid_horiz_exit_step game prob qs v s nx hpy16 hadj hopen hgad hloc hr hdiff hv_row
      · intro hlt_r hx_eq hlx8 hly0 hvt
        subst hx_eq
        refine grid_step_common game prob qs v v s s.px ny hpy16 hny16 hloc.1 hadj hopen hgad hloc
          hr ?_
        have hd2 : ny / 16 = s.py / 16 - 1 := by
          have hadj' := hadj
          simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hadj'
          rcases hadj' with h | h | h | h <;> obtain ⟨_, hy'⟩ := Prod.mk.inj h <;> omega
        have hm2 : ny % 16 = 15 := by
          have hadj' := hadj
          simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hadj'
          rcases hadj' with h | h | h | h <;> obtain ⟨_, hy'⟩ := Prod.mk.inj h <;> omega
        have hn1 : ¬(tgt < ny / 16 - 1) := by dsimp [tgt, k, idx, c]; omega
        have hn2 : ny / 16 - 1 ≠ tgt := by dsimp [tgt, k, idx, c]; omega
        dsimp only [tgt, k, idx, c] at hn1 hn2
        dsimp only
        simp only [hm2, hc0, hcC, hc1, hc2, and_self, ↓reduceIte, hn1, hn2]
        exact ⟨⟨fun _ _ => hvt, fun _ _ => hvt, fun _ _ => hvt, fun _ _ => hvt⟩,
          Or.inr (Or.inr (Or.inl ⟨⟨hlx8, Or.inr trivial⟩, hvt⟩))⟩
      · intro hgt_r hx_eq hlx8 hly15 hvt
        subst hx_eq
        refine grid_step_common game prob qs v v s s.px ny hpy16 hny16 hloc.1 hadj hopen hgad hloc
          hr ?_
        have hd2 : ny / 16 = s.py / 16 + 1 := by
          have hadj' := hadj
          simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hadj'
          rcases hadj' with h | h | h | h <;> obtain ⟨_, hy'⟩ := Prod.mk.inj h <;> omega
        have hm2 : ny % 16 = 0 := by
          have hadj' := hadj
          simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hadj'
          rcases hadj' with h | h | h | h <;> obtain ⟨_, hy'⟩ := Prod.mk.inj h <;> omega
        dsimp only
        simp only [hd2, hm2, hc0, hcC, hc1, hc2, and_self, ↓reduceIte]
        by_cases htop : r = tgt
        · have hn1 : ¬(tgt < s.py / 16 + 1 - 1) := by dsimp [tgt, r, k, idx, c] at *; omega
          have heq1 : s.py / 16 + 1 - 1 = tgt := by dsimp [tgt, r, k, idx, c] at *; omega
          dsimp only [tgt, k, idx, c] at hn1 heq1
          simp only [hn1, ↓reduceIte]
          simp only [heq1, ↓reduceIte]
          exact ⟨hvt, Or.inr ⟨hlx8, by omega, fun h => by omega⟩⟩
        · have hn1 : ¬(tgt < s.py / 16 + 1 - 1) := by dsimp [tgt, r, k, idx, c] at *; omega
          have hn2 : s.py / 16 + 1 - 1 ≠ tgt := by dsimp [tgt, r, k, idx, c] at *; omega
          dsimp only [tgt, k, idx, c] at hn1 hn2
          simp only [hn1, hn2, ↓reduceIte]
          exact ⟨⟨fun _ _ => hvt, fun _ _ => hvt, fun _ _ => hvt, fun _ _ => hvt⟩,
            Or.inr (Or.inr (Or.inl ⟨⟨hlx8, Or.inl trivial⟩, hvt⟩))⟩
      · intro hx_div hy_div _evs' _lx' _ly' hcell_new
        refine grid_step_common game prob qs v v s nx ny hpy16 hny16 hloc.1 hadj hopen hgad hloc
          hr ?_
        dsimp only
        simp only [hx_div, hy_div, hc0, hcC, hc1, hc2, and_self, ↓reduceIte, hgt', heq']
        refine ⟨⟨?_, ?_, ?_, ?_⟩, hcell_new⟩
        · intro hi0 hm
          have h9 := (grid_evs_nonGad_iff game prob s.goombas nx ny hny16 s.activeEvents hk
            (by omega) (by omega) (by omega) (by omega)).1 hm
          exact hloc'.1.1 hi0 h9
        · intro hi2 hm
          have h10 := (grid_evs_nonGad_iff game prob s.goombas nx ny hny16 s.activeEvents hk
            (by omega) (by omega) (by omega) (by omega)).1 hm
          exact hloc'.1.2.1 hi2 h10
        · intro hi4 hm
          have h11 := (grid_evs_nonGad_iff game prob s.goombas nx ny hny16 s.activeEvents hk
            (by omega) (by omega) (by omega) (by omega)).1 hm
          exact hloc'.1.2.2.1 hi4 h11
        · intro hf hm
          rw [grid_evs_evPortOW_iff game prob s.goombas nx ny hny16 s.activeEvents hk hi] at hm
          have hny_le : ny / 16 ≤ tgt := by
            dsimp [r] at hlt_tgt
            clear hloc hgad hr hloc' hm hopen hadj hxov_bd hgt heq
            omega
          have hnt5 : ¬(nx = 16 * (1 + 6 * k + idx) + 8 ∧ ny = 16 * (tgt + 1) + 5) := fun h => by
            clear hloc hgad hr hloc' hm hopen hadj hxov_bd hgt heq
            omega
          have hnt7 : ¬(nx = 16 * (1 + 6 * k + idx) + 8 ∧ ny = 16 * (tgt + 1) + 7) := fun h => by
            clear hloc hgad hr hloc' hm hopen hadj hxov_bd hgt heq
            omega
          dsimp only [tgt] at hnt5 hnt7
          simp only [hnt5, hnt7, ↓reduceIte] at hm
          exact hloc'.1.2.2.2 hf hm

private theorem grid_step_edge_col (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (nx ny : ℕ)
    (hpy16 : 16 ≤ s.py) (hny16 : 16 ≤ ny)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
    (hc1 : 6 * prob.system.gadgets.length + 1 ≤ s.px / 16)
    (hc2 : s.px / 16 ≤ 6 * prob.system.gadgets.length + prob.system.edges.length) :
    NsmbSoundInv prob (NsmbState.mk nx ny s.goombas
      (syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))) := by
  let c := s.px / 16
  let r := s.py / 16
  let K := prob.system.gadgets.length
  let m := c - (1 + 6 * K)
  let e := prob.system.edges[m]?.getD (0, 0)
  let lo := min e.1 e.2
  let hi := max e.1 e.2
  have hm : m < prob.system.edges.length := by dsimp [m, c, K]; omega
  have he_get : prob.system.edges[m]? = some prob.system.edges[m] := List.getElem?_eq_getElem hm
  have he_eq : e = prob.system.edges[m] := by dsimp [e]; rw [he_get]; rfl
  have hc0 : s.px / 16 ≠ 0 := by omega
  have hcC : s.px / 16 ≠ nsmbColsMax prob := by simp only [nsmbColsMax_eq]; omega
  have hnc1 : ¬(1 ≤ s.px / 16 ∧ s.px / 16 ≤ 6 * prob.system.gadgets.length) := by omega
  have hloc' := hloc.2.2.2.2.2
  simp only [show ¬(s.py < 16) by omega, ↓reduceIte] at hloc'
  simp only [hc0, hcC, hnc1, ↓reduceIte] at hloc'
  by_cases hlohi : lo < hi
  · have hlohi' := hlohi; dsimp only [lo, hi, e, m, K, c] at hlohi'
    have hbd_e := lt_maxVertexBound_edge prob (List.getElem_mem hm)
    simp only [List.get_eq_getElem] at hbd_e
    have hlo_bd : lo < maxVertexBound prob := by dsimp [lo]; rw [he_eq]; omega
    have hhi_bd : hi < maxVertexBound prob := by dsimp [hi]; rw [he_eq]; omega
    have he_mem : ((prob.system.edges[m]).1, (prob.system.edges[m]).2) ∈ prob.system.edges := by
      rw [Prod.mk.eta]; exact List.getElem_mem hm
    have hwire_hi_lo : SystemStep (incDecNZPZInterval 1 2 1 2) prob.system ⟨qs, hi⟩ ⟨qs, lo⟩ := by
      rcases lt_trichotomy (prob.system.edges[m]).1 (prob.system.edges[m]).2 with hlt | heq | hgt
      · have h1 : lo = (prob.system.edges[m]).1 := by dsimp [lo]; rw [he_eq]; omega
        have h2 : hi = (prob.system.edges[m]).2 := by dsimp [hi]; rw [he_eq]; omega
        rw [h1, h2]; exact SystemStep.wireBwd he_mem
      · exfalso; dsimp [lo, hi] at hlohi; rw [he_eq] at hlohi; omega
      · have h1 : hi = (prob.system.edges[m]).1 := by dsimp [hi]; rw [he_eq]; omega
        have h2 : lo = (prob.system.edges[m]).2 := by dsimp [lo]; rw [he_eq]; omega
        rw [h1, h2]; exact SystemStep.wireFwd he_mem
    have hwire_lo_hi : SystemStep (incDecNZPZInterval 1 2 1 2) prob.system ⟨qs, lo⟩ ⟨qs, hi⟩ := by
      rcases lt_trichotomy (prob.system.edges[m]).1 (prob.system.edges[m]).2 with hlt | heq | hgt
      · have h1 : lo = (prob.system.edges[m]).1 := by dsimp [lo]; rw [he_eq]; omega
        have h2 : hi = (prob.system.edges[m]).2 := by dsimp [hi]; rw [he_eq]; omega
        rw [h1, h2]; exact SystemStep.wireFwd he_mem
      · exfalso; dsimp [lo, hi] at hlohi; rw [he_eq] at hlohi; omega
      · have h1 : hi = (prob.system.edges[m]).1 := by dsimp [hi]; rw [he_eq]; omega
        have h2 : lo = (prob.system.edges[m]).2 := by dsimp [lo]; rw [he_eq]; omega
        rw [h1, h2]; exact SystemStep.wireBwd he_mem
    simp only [hlohi', ↓reduceIte] at hloc'
    by_cases hlo_eq : r - 1 = lo
    · have hlo_eq' := hlo_eq; dsimp only [lo, e, m, K, c, r] at hlo_eq'
      simp only [hlo_eq', ↓reduceIte] at hloc'
      rcases hloc' with ⟨hbr, hvlo⟩
      rcases hbr with hly8 | ⟨hlx8, hly9⟩
      · have hadj' := hadj
        simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hadj'
        rcases hadj' with hmov | hmov | hmov | hmov <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmov
        · by_cases hdiv : (s.px + 1) / 16 = s.px / 16
          · refine grid_step_common game prob qs v v s (s.px + 1) s.py hpy16 hpy16 hloc.1 hadj
              hopen hgad hloc hr ?_
            dsimp only
            simp only [hdiv, hc0, hcC, hnc1, ↓reduceIte, hlohi', hlo_eq']
            exact ⟨Or.inl hly8, hvlo⟩
          · exact grid_horiz_exit_step game prob qs v s (s.px + 1) hpy16 hadj hopen hgad hloc hr
              hdiv (by omega)
        · by_cases hlx8 : s.px % 16 = 8
          · refine grid_step_common game prob qs v v s s.px (s.py + 1) hpy16 hny16 hloc.1 hadj
              hopen hgad hloc hr ?_
            dsimp only
            simp only [show (s.py + 1) / 16 = s.py / 16 by omega,
              show (s.py + 1) % 16 = 9 by omega, hc0, hcC, hnc1, ↓reduceIte, hlohi', hlo_eq']
            exact ⟨Or.inr ⟨hlx8, by omega⟩, hvlo⟩
          · exfalso
            refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px) (y := s.py + 1) ?_
              hopen
            simp only [nsmbTileAt_eq]
            rw [show (s.py + 1) / 16 = s.py / 16 by omega, show (s.py + 1) % 16 = 9 by omega]
            simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hnc1, ↓reduceIte, hc1, hc2, and_self,
              hlohi', hlo_eq', hlx8]
            simp
        · by_cases hdiv : (s.px - 1) / 16 = s.px / 16
          · refine grid_step_common game prob qs v v s (s.px - 1) s.py hpy16 hpy16 hloc.1 hadj
              hopen hgad hloc hr ?_
            dsimp only
            simp only [hdiv, hc0, hcC, hnc1, ↓reduceIte, hlohi', hlo_eq']
            exact ⟨Or.inl hly8, hvlo⟩
          · exact grid_horiz_exit_step game prob qs v s (s.px - 1) hpy16 hadj hopen hgad hloc hr
              hdiv (by omega)
        · exfalso
          refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px) (y := s.py - 1) ?_
            hopen
          simp only [nsmbTileAt_eq]
          rw [show (s.py - 1) / 16 = s.py / 16 by omega, show (s.py - 1) % 16 = 7 by omega]
          simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hnc1, ↓reduceIte, hc1, hc2, and_self,
            hlohi', hlo_eq']
          simp
      · have hpx_eq : s.px = 16 * c + 8 := by dsimp [c]; omega
        have hadj' := hadj
        simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hadj'
        rcases hadj' with hmov | hmov | hmov | hmov <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmov
        · exfalso
          refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px + 1) (y := s.py) ?_
            hopen
          simp only [nsmbTileAt_eq]
          rw [show (s.px + 1) / 16 = s.px / 16 by omega, show (s.px + 1) % 16 = 9 by omega]
          simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hnc1, ↓reduceIte, hc1, hc2, and_self,
            hlohi', hlo_eq']
          simp [show s.py % 16 ≠ 8 by omega]
        · refine grid_step_common game prob qs v v s s.px (s.py + 1) hpy16 hny16 hloc.1 hadj
            hopen hgad hloc hr ?_
          dsimp only
          by_cases h15 : s.py % 16 = 15
          · have hne_lo : s.py / 16 + 1 - 1 ≠ lo := by dsimp [lo, e, m, K, c, r] at *; omega
            dsimp only [lo, e, m, K, c] at hne_lo
            simp only [show (s.py + 1) / 16 = s.py / 16 + 1 by omega,
              show (s.py + 1) % 16 = 0 by omega, hc0, hcC, hnc1, ↓reduceIte, hlohi', hne_lo]
            by_cases hhi1 : lo + 1 < hi
            · have hmid1 : lo < s.py / 16 + 1 - 1 ∧ s.py / 16 + 1 - 1 < hi := by
                dsimp [lo, hi, e, m, K, c, r] at *; omega
              dsimp only [lo, hi, e, m, K, c] at hmid1
              simp only [hmid1]
              exact Or.inr (Or.inr (Or.inl ⟨⟨hlx8, Or.inl trivial⟩, hvlo⟩))
            · have hnm1 : ¬(lo < s.py / 16 + 1 - 1 ∧ s.py / 16 + 1 - 1 < hi) := by
                dsimp [lo, hi, e, m, K, c, r] at *; omega
              have hreq : s.py / 16 + 1 - 1 = hi := by dsimp [lo, hi, e, m, K, c, r] at *; omega
              dsimp only [lo, hi, e, m, K, c] at hnm1 hreq
              simp only [hnm1, ↓reduceIte]
              simp only [hreq, ↓reduceIte]
              exact Or.inr ⟨hlx8, by omega, hvlo⟩
          · simp only [show (s.py + 1) / 16 = s.py / 16 by omega,
              hc0, hcC, hnc1, ↓reduceIte, hlohi', hlo_eq']
            exact ⟨Or.inr ⟨hlx8, by omega⟩, hvlo⟩
        · exfalso
          refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px - 1) (y := s.py) ?_
            hopen
          simp only [nsmbTileAt_eq]
          rw [show (s.px - 1) / 16 = s.px / 16 by omega, show (s.px - 1) % 16 = 7 by omega]
          simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hnc1, ↓reduceIte, hc1, hc2, and_self,
            hlohi', hlo_eq']
          simp [show s.py % 16 ≠ 8 by omega]
        · refine grid_step_common game prob qs v v s s.px (s.py - 1) hpy16 hny16 hloc.1 hadj
            hopen hgad hloc hr ?_
          dsimp only
          simp only [show (s.py - 1) / 16 = s.py / 16 by omega,
            hc0, hcC, hnc1, ↓reduceIte, hlohi', hlo_eq']
          by_cases h9 : s.py % 16 = 9
          · exact ⟨Or.inl (by omega), hvlo⟩
          · exact ⟨Or.inr ⟨hlx8, by omega⟩, hvlo⟩
    · have hlo_eq' := hlo_eq; dsimp only [lo, e, m, K, c, r] at hlo_eq'
      by_cases hmid : lo < r - 1 ∧ r - 1 < hi
      · have hmid' := hmid; dsimp only [lo, hi, e, m, K, c, r] at hmid'
        simp only [hlo_eq', hmid', ↓reduceIte] at hloc'
        have hxov_bd := isXoverCell_of_edge prob hc1 hc2 (by omega) hmid.1 hmid.2
        refine grid_step_xover_cell game prob qs v s nx ny lo hpy16 hny16 hadj hopen hgad hloc hr
          hxov_bd.1 hxov_bd.2 hloc' ?_ ?_ ?_ ?_
        · intro hdiff hy_eq hv_row
          subst hy_eq
          exact grid_horiz_exit_step game prob qs v s nx hpy16 hadj hopen hgad hloc hr hdiff hv_row
        · intro hlt_r hx_eq hlx8 hly0 hvt
          subst hx_eq
          refine grid_step_common game prob qs v v s s.px ny hpy16 hny16 hloc.1 hadj hopen hgad
            hloc hr ?_
          have hadj' := hadj
          simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hadj'
          have hny_eq : ny = s.py - 1 := by
            rcases hadj' with h | h | h | h <;> obtain ⟨_, hy'⟩ := Prod.mk.inj h <;> omega
          have hd2 : ny / 16 = s.py / 16 - 1 := by omega
          have hm2 : ny % 16 = 15 := by omega
          dsimp only
          simp only [hd2, hm2, hc0, hcC, hnc1, ↓reduceIte, hlohi']
          by_cases hbot : r - 1 - 1 = lo
          · have hbot' := hbot; dsimp only [lo, e, m, K, c, r] at hbot'
            simp only [hbot', ↓reduceIte]
            exact ⟨Or.inr ⟨hlx8, by omega⟩, hvt⟩
          · have hbot' := hbot; dsimp only [lo, e, m, K, c, r] at hbot'
            have hmid1 : lo < s.py / 16 - 1 - 1 ∧ s.py / 16 - 1 - 1 < hi := by
              dsimp [lo, hi, e, m, K, c, r] at *; omega
            dsimp only [lo, hi, e, m, K, c] at hmid1
            simp only [hbot', hmid1, ↓reduceIte]
            exact Or.inr (Or.inr (Or.inl ⟨⟨hlx8, Or.inr trivial⟩, hvt⟩))
        · intro hgt_r hx_eq hlx8 hly15 hvt
          subst hx_eq
          refine grid_step_common game prob qs v v s s.px ny hpy16 hny16 hloc.1 hadj hopen hgad
            hloc hr ?_
          have hadj' := hadj
          simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hadj'
          have hny_eq : ny = s.py + 1 := by
            rcases hadj' with h | h | h | h <;> obtain ⟨_, hy'⟩ := Prod.mk.inj h <;> omega
          have hd2 : ny / 16 = s.py / 16 + 1 := by omega
          have hm2 : ny % 16 = 0 := by omega
          dsimp only
          simp only [hd2, hm2, hc0, hcC, hnc1, ↓reduceIte, hlohi']
          by_cases htop : r + 1 - 1 = hi
          · have hnlo : s.py / 16 + 1 - 1 ≠ lo := by dsimp [lo, e, m, K, c, r] at *; omega
            have hnm : ¬(lo < s.py / 16 + 1 - 1 ∧ s.py / 16 + 1 - 1 < hi) := by
              dsimp [lo, hi, e, m, K, c, r] at *; omega
            have htop' := htop; dsimp only [hi, e, m, K, c, r] at htop'
            dsimp only [lo, hi, e, m, K, c] at hnlo hnm
            simp only [hnlo, hnm, ↓reduceIte]
            simp only [htop', ↓reduceIte]
            exact Or.inr ⟨hlx8, by omega, hvt⟩
          · have hnlo : s.py / 16 + 1 - 1 ≠ lo := by dsimp [lo, e, m, K, c, r] at *; omega
            have hmid1 : lo < s.py / 16 + 1 - 1 ∧ s.py / 16 + 1 - 1 < hi := by
              dsimp [lo, hi, e, m, K, c, r] at *; omega
            dsimp only [lo, hi, e, m, K, c] at hnlo hmid1
            simp only [hnlo, hmid1, ↓reduceIte]
            exact Or.inr (Or.inr (Or.inl ⟨⟨hlx8, Or.inl trivial⟩, hvt⟩))
        · intro hx_div hy_div _evs' _lx' _ly' hcell_new
          refine grid_step_common game prob qs v v s nx ny hpy16 hny16 hloc.1 hadj hopen hgad hloc
            hr ?_
          dsimp only
          simp only [hx_div, hy_div, hc0, hcC, hnc1, ↓reduceIte, hlohi', hlo_eq', hmid']
          exact hcell_new
      · have hmid' := hmid; dsimp only [lo, hi, e, m, K, c, r] at hmid'
        by_cases hhi_eq : r - 1 = hi
        · have hhi_eq' := hhi_eq; dsimp only [hi, e, m, K, c, r] at hhi_eq'
          simp only [hlo_eq', hmid', ↓reduceIte] at hloc'
          simp only [hhi_eq', ↓reduceIte] at hloc'
          rcases hloc' with ⟨hly8, hvhi⟩ | ⟨hlx8, hly7, hvlo⟩
          · have hadj' := hadj
            simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
              List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
              or_false] at hadj'
            rcases hadj' with hmov | hmov | hmov | hmov <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmov
            · by_cases hdiv : (s.px + 1) / 16 = s.px / 16
              · refine grid_step_common game prob qs v v s (s.px + 1) s.py hpy16 hpy16 hloc.1
                  hadj hopen hgad hloc hr ?_
                dsimp only
                simp only [hdiv, hc0, hcC, hnc1, hlohi', hlo_eq', hmid', ↓reduceIte]
                simp only [hhi_eq', ↓reduceIte]
                exact Or.inl ⟨hly8, hvhi⟩
              · exact grid_horiz_exit_step game prob qs v s (s.px + 1) hpy16 hadj hopen hgad hloc
                  hr hdiv (by omega)
            · exfalso
              refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px) (y := s.py + 1)
                ?_ hopen
              simp only [nsmbTileAt_eq]
              rw [show (s.py + 1) / 16 = s.py / 16 by omega, show (s.py + 1) % 16 = 9 by omega]
              simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hnc1, hc1, hc2, and_self, hlohi',
                hlo_eq', hmid', ↓reduceIte]
              simp only [hhi_eq', ↓reduceIte]
              simp
            · by_cases hdiv : (s.px - 1) / 16 = s.px / 16
              · refine grid_step_common game prob qs v v s (s.px - 1) s.py hpy16 hpy16 hloc.1
                  hadj hopen hgad hloc hr ?_
                dsimp only
                simp only [hdiv, hc0, hcC, hnc1, hlohi', hlo_eq', hmid', ↓reduceIte]
                simp only [hhi_eq', ↓reduceIte]
                exact Or.inl ⟨hly8, hvhi⟩
              · exact grid_horiz_exit_step game prob qs v s (s.px - 1) hpy16 hadj hopen hgad hloc
                  hr hdiv (by omega)
            · by_cases hlx8 : s.px % 16 = 8
              · rw [hvhi] at hr
                refine grid_step_common game prob qs v lo s s.px (s.py - 1) hpy16 hny16 hlo_bd
                  hadj hopen hgad hloc (hr.tail hwire_hi_lo) ?_
                dsimp only
                simp only [show (s.py - 1) / 16 = s.py / 16 by omega,
                  show (s.py - 1) % 16 = 7 by omega, hc0, hcC, hnc1, hlohi', hlo_eq', hmid',
                  ↓reduceIte]
                simp only [hhi_eq', ↓reduceIte]
                exact Or.inr ⟨hlx8, by omega, rfl⟩
              · exfalso
                refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px) (y := s.py - 1)
                  ?_ hopen
                simp only [nsmbTileAt_eq]
                rw [show (s.py - 1) / 16 = s.py / 16 by omega, show (s.py - 1) % 16 = 7 by omega]
                simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hnc1, hc1, hc2, and_self, hlohi',
                  hlo_eq', hmid', ↓reduceIte]
                simp only [hhi_eq', ↓reduceIte]
                simp [hlx8]
          · have hpx_eq : s.px = 16 * c + 8 := by dsimp [c]; omega
            have hadj' := hadj
            simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
              List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
              or_false] at hadj'
            rcases hadj' with hmov | hmov | hmov | hmov <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmov
            · exfalso
              refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px + 1) (y := s.py)
                ?_ hopen
              simp only [nsmbTileAt_eq]
              rw [show (s.px + 1) / 16 = s.px / 16 by omega, show (s.px + 1) % 16 = 9 by omega]
              simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hnc1, hc1, hc2, and_self, hlohi',
                hlo_eq', hmid', ↓reduceIte]
              simp only [hhi_eq', ↓reduceIte]
              simp [show s.py % 16 ≠ 8 by omega]
            · by_cases hly7' : s.py % 16 = 7
              · rw [hvlo] at hr
                refine grid_step_common game prob qs v hi s s.px (s.py + 1) hpy16 hny16 hhi_bd
                  hadj hopen hgad hloc (hr.tail hwire_lo_hi) ?_
                dsimp only
                simp only [show (s.py + 1) / 16 = s.py / 16 by omega,
                  show (s.py + 1) % 16 = 8 by omega, hc0, hcC, hnc1, hlohi', hlo_eq', hmid',
                  ↓reduceIte]
                simp only [hhi_eq', ↓reduceIte]
                exact Or.inl ⟨trivial, rfl⟩
              · refine grid_step_common game prob qs v v s s.px (s.py + 1) hpy16 hny16 hloc.1
                  hadj hopen hgad hloc hr ?_
                dsimp only
                simp only [show (s.py + 1) / 16 = s.py / 16 by omega,
                  hc0, hcC, hnc1, hlohi', hlo_eq', hmid', ↓reduceIte]
                simp only [hhi_eq', ↓reduceIte]
                exact Or.inr ⟨hlx8, by omega, hvlo⟩
            · exfalso
              refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px - 1) (y := s.py)
                ?_ hopen
              simp only [nsmbTileAt_eq]
              rw [show (s.px - 1) / 16 = s.px / 16 by omega, show (s.px - 1) % 16 = 7 by omega]
              simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hnc1, hc1, hc2, and_self, hlohi',
                hlo_eq', hmid', ↓reduceIte]
              simp only [hhi_eq', ↓reduceIte]
              simp [show s.py % 16 ≠ 8 by omega]
            · refine grid_step_common game prob qs v v s s.px (s.py - 1) hpy16 hny16 hloc.1
                hadj hopen hgad hloc hr ?_
              dsimp only
              by_cases h0 : s.py % 16 = 0
              · simp only [show (s.py - 1) / 16 = s.py / 16 - 1 by omega,
                  show (s.py - 1) % 16 = 15 by omega, hc0, hcC, hnc1, ↓reduceIte, hlohi']
                by_cases hbot : r - 1 - 1 = lo
                · have hbot' := hbot; dsimp only [lo, e, m, K, c, r] at hbot'
                  simp only [hbot', ↓reduceIte]
                  exact ⟨Or.inr ⟨hlx8, by omega⟩, hvlo⟩
                · have hbot' := hbot; dsimp only [lo, e, m, K, c, r] at hbot'
                  have hmid1 : lo < s.py / 16 - 1 - 1 ∧ s.py / 16 - 1 - 1 < hi := by
                    dsimp [lo, hi, e, m, K, c, r] at *; omega
                  dsimp only [lo, hi, e, m, K, c] at hmid1
                  simp only [hbot', hmid1, ↓reduceIte]
                  exact Or.inr (Or.inr (Or.inl ⟨⟨hlx8, Or.inr trivial⟩, hvlo⟩))
              · simp only [show (s.py - 1) / 16 = s.py / 16 by omega,
                  hc0, hcC, hnc1, hlohi', hlo_eq', hmid', ↓reduceIte]
                simp only [hhi_eq', ↓reduceIte]
                exact Or.inr ⟨hlx8, by omega, hvlo⟩
        · have hhi_eq' := hhi_eq; dsimp only [hi, e, m, K, c, r] at hhi_eq'
          simp only [hlo_eq', hmid', hhi_eq', ↓reduceIte] at hloc'
          apply grid_step_ly8_only game prob qs v s nx ny hpy16 hny16 hadj hopen hgad hloc hr
            hloc'.1 hloc'.2
          · intro y' hy' h79
            simp only [nsmbTileAt_eq]
            simp only [hy', show s.py / 16 ≠ 0 by omega, hc0, hcC, hnc1, ↓reduceIte, hc1, hc2,
              and_self, hlohi', hlo_eq', hmid', hhi_eq']
            simp [show y' % 16 ≠ 8 by omega]
          · intro hdiv hy_eq
            subst hy_eq
            refine grid_step_common game prob qs v v s nx s.py hpy16 hpy16 hloc.1 hadj hopen hgad
              hloc hr ?_
            dsimp only
            simp only [hdiv, hc0, hcC, hnc1, ↓reduceIte, hlohi', hlo_eq', hmid', hhi_eq']
            exact ⟨hloc'.1, hloc'.2⟩
  · have hlohi' := hlohi; dsimp only [lo, hi, e, m, K, c] at hlohi'
    simp only [hlohi', ↓reduceIte] at hloc'
    apply grid_step_ly8_only game prob qs v s nx ny hpy16 hny16 hadj hopen hgad hloc hr hloc'.1
      hloc'.2
    · intro y' hy' h79
      simp only [nsmbTileAt_eq]
      simp only [hy', show s.py / 16 ≠ 0 by omega, hc0, hcC, hnc1, ↓reduceIte, hc1, hc2, and_self,
        hlohi']
      simp [show y' % 16 ≠ 8 by omega]
    · intro hdiv hy_eq
      subst hy_eq
      refine grid_step_common game prob qs v v s nx s.py hpy16 hpy16 hloc.1 hadj hopen hgad hloc hr
        ?_
      dsimp only
      simp only [hdiv, hc0, hcC, hnc1, ↓reduceIte, hlohi']
      exact ⟨hloc'.1, hloc'.2⟩

/-- Every valid player step from `16 ≤ s.py` preserves `NsmbSoundInv`. -/
theorem nsmbSoundInv_player_grid (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (s : NsmbState) (hpy : ¬(s.py < 16)) (nx ny : ℕ)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hinv : NsmbSoundInv prob s) :
    let evs' := syncZones (compileToNsmb game prob).zones s.goombas
      (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk nx ny s.goombas evs') := by
  rcases hinv with ⟨qs, v, hr, hgad, hloc⟩
  have hpy16 : 16 ≤ s.py := by omega
  by_cases hny16 : ny < 16
  · exact nsmbSoundInv_player_grid_to_row0 game prob qs v s nx ny hpy16 hny16 hadj hopen hgad hloc
      hr
  · have hny_ge16 : 16 ≤ ny := by omega
    have hpx_bd := hloc.2.2.1
    have hloc' := hloc.2.2.2.2.2
    simp only [show ¬(s.py < 16) by omega, ↓reduceIte] at hloc'
    by_cases hc0 : s.px / 16 = 0
    · simp only [hc0, ↓reduceIte] at hloc'
      rcases hloc' with ⟨hlx8, hly8, hvr⟩
      apply grid_step_ly8_only game prob qs v s nx ny hpy16 hny_ge16 hadj hopen hgad hloc hr hly8
        hvr
      · intro y' hy' h79
        simp only [nsmbTileAt_eq]
        simp only [hc0, hy', show s.py / 16 ≠ 0 by omega, ↓reduceIte]
        simp [show y' % 16 ≠ 8 by omega]
      · intro hdiv hy_eq
        subst hy_eq
        have hadj' := hadj
        simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hadj'
        have hbd_nx : 8 ≤ nx % 16 := by
          rcases hadj' with h | h | h | h <;> obtain ⟨hx, hy⟩ := Prod.mk.inj h
          · subst hx; omega
          · exfalso; omega
          · subst hx
            by_cases hlx8' : s.px % 16 = 8
            · exfalso
              refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px - 1) (y := s.py)
                ?_ hopen
              simp only [nsmbTileAt_eq]
              rw [hdiv, hc0, show (s.px - 1) % 16 = 7 by omega, hly8]
              simp [show s.py / 16 ≠ 0 by omega]
            · omega
          · exfalso; omega
        refine grid_step_common game prob qs v v s nx s.py hpy16 hpy16 hloc.1 hadj hopen hgad hloc
          hr ?_
        dsimp only
        simp only [hdiv, hc0, ↓reduceIte]
        exact ⟨hbd_nx, hly8, hvr⟩
    · by_cases hcC : s.px / 16 = nsmbColsMax prob
      · have hcC0 : nsmbColsMax prob ≠ 0 := by simp only [nsmbColsMax_eq]; omega
        simp only [hcC, hcC0, ↓reduceIte] at hloc'
        rcases hloc' with ⟨hlx8, hly8, hvr⟩
        apply grid_step_ly8_only game prob qs v s nx ny hpy16 hny_ge16 hadj hopen hgad hloc hr
          hly8 hvr
        · intro y' hy' h79
          simp only [nsmbTileAt_eq]
          simp only [hcC, hcC0, hy', show s.py / 16 ≠ 0 by omega, ↓reduceIte]
          simp [show y' % 16 ≠ 8 by omega]
        · intro hdiv hy_eq
          subst hy_eq
          have hadj' := hadj
          simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at hadj'
          have hbd_nx : nx % 16 ≤ 8 := by
            rcases hadj' with h | h | h | h <;> obtain ⟨hx, hy⟩ := Prod.mk.inj h
            · subst hx
              by_cases hlx8' : s.px % 16 = 8
              · exfalso
                refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px + 1) (y := s.py)
                  ?_ hopen
                simp only [nsmbTileAt_eq]
                rw [hdiv, hcC, show (s.px + 1) % 16 = 9 by omega, hly8]
                simp [show s.py / 16 ≠ 0 by omega, hcC0]
              · omega
            · exfalso; omega
            · subst hx; omega
            · exfalso; omega
          refine grid_step_common game prob qs v v s nx s.py hpy16 hpy16 hloc.1 hadj hopen hgad
            hloc hr ?_
          dsimp only
          simp only [hdiv, hcC, hcC0, ↓reduceIte]
          exact ⟨hbd_nx, hly8, hvr⟩
      · have hge1 : 1 ≤ s.px / 16 := by omega
        have hltC : s.px / 16 ≤ 6 * prob.system.gadgets.length + prob.system.edges.length := by
          simp only [nsmbColsMax_eq] at hcC hpx_bd; omega
        by_cases hport : s.px / 16 ≤ 6 * prob.system.gadgets.length
        · exact grid_step_port_col game prob qs v s nx ny hpy16 hny_ge16 hadj hopen hgad hloc hr
            hge1 hport
        · exact grid_step_edge_col game prob qs v s nx ny hpy16 hny_ge16 hadj hopen hgad hloc hr
            (by omega) hltC

end NsmbSoundnessPlayerGrid

end Papers.arxiv_2405_10546
