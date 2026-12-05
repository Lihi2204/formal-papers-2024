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

public import Papers.arxiv_2405_10546.NSMBSoundnessHelpers

/-!
# NSMB Soundness Player Grid Step Preservation (Section 3, Theorem 3.1)

This module proves `nsmbSoundInv_player_grid`: any valid player step from `16 ≤ s.py` preserves
`NsmbSoundInv`, covering downward transitions into row 0 (`16 → 15`), one-way port doors,
crossover cells, and undirected edge columns (`wireFwd` / `wireBwd`).
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbSoundnessPlayerGridBase

/-! ### Tile & Controller Helpers on the Grid (`16 ≤ y`) -/

theorem grid_blocking_bounds (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (evs : List ℕ) {x y : ℕ}
    (hopen : nsmbTileBlocking (compileToNsmb game prob) evs (x, y) = false) :
    x < 16 * (nsmbColsMax prob + 1) ∧ y < 16 * (maxVertexBound prob + 1) ∧
      nsmbIsSolidTile (nsmbTileAt prob x y) evs = false := by
  rw [nsmbTileBlocking_compile, Bool.or_eq_false_iff, Bool.not_eq_false',
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hopen
  exact ⟨hopen.1.1, hopen.1.2, hopen.2⟩

theorem grid_tile_solid_absurd (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (evs : List ℕ) {x y : ℕ} (hsol : nsmbTileAt prob x y = .solid)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) evs (x, y) = false) : False := by
  have h := (grid_blocking_bounds game prob evs hopen).2.2
  rw [hsol] at h
  exact Bool.noConfusion h

theorem grid_evs_nonGad_iff (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (gs : List (ℕ × ℕ)) (x y : ℕ) (hy : 16 ≤ y) (evs : List ℕ)
    {k slot : ℕ} (hk : k < prob.system.gadgets.length) (hs : slot < 12)
    (h6 : slot ≠ 6) (h7 : slot ≠ 7) (h8 : slot ≠ 8) :
    evGad k slot ∈ syncZones (compileToNsmb game prob).zones gs
        (applyCtrls (compileToNsmb game prob) true x y evs) ↔ evGad k slot ∈ evs := by
  rw [mem_syncZones_nonGadZone game prob gs _ (evGad k slot)
    (fun k' _ => ⟨fun h => h6 (evGad_inj hs (by omega) h).2,
      fun h => h7 (evGad_inj hs (by omega) h).2,
      fun h => h8 (evGad_inj hs (by omega) h).2⟩)]
  exact mem_applyCtrls_y_ge_16_evGad game prob true x y hy evs hk hs

theorem grid_evs_evPortOW_iff (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (gs : List (ℕ × ℕ)) (x y : ℕ) (_hy : 16 ≤ y) (evs : List ℕ)
    {k idx : ℕ} (hk : k < prob.system.gadgets.length) (hi : idx < 6) :
    evPortOW prob k idx ∈ syncZones (compileToNsmb game prob).zones gs
        (applyCtrls (compileToNsmb game prob) true x y evs) ↔
      if x = 16 * (1 + 6 * k + idx) + 8 ∧
          y = 16 * ((prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port
            (nsmbPortOfIdx idx) + 1) + 5 then
        nsmbIdxIsDown idx = false
      else if x = 16 * (1 + 6 * k + idx) + 8 ∧
          y = 16 * ((prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port
            (nsmbPortOfIdx idx) + 1) + 7 then
        nsmbIdxIsDown idx = true
      else evPortOW prob k idx ∈ evs := by
  rw [mem_syncZones_of_ne _ _ _ _ (evPortOW_not_zone game prob k idx)]
  have hnoEv : evPortOW prob k idx ∈ applyCtrls (compileToNsmb game prob) true x y evs ↔
      evPortOW prob k idx ∈ applyLocCtrls (compileToNsmb game prob).locCtrls true x y evs := by
    simp only [applyCtrls_eq]
    apply mem_applyEvCtrls_of_ne
    intro c hc
    obtain ⟨k', hk', ht⟩ := evCtrls_target_in_slots game prob hc
    rcases ht with ht | ht | ht | ht <;> rw [ht] <;>
      exact evGad_ne_evPortOW prob hk' (by omega) k idx
  rw [hnoEv]
  let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
  let x0 := 16 * (1 + 6 * k + idx) + 8
  have hmem_ow : ∀ c ∈ nsmbOneWayCtrls x0 (16 * (tgt + 1) + 5) (16 * (tgt + 1) + 7)
      (evPortOW prob k idx) (nsmbIdxIsDown idx),
      c ∈ (compileToNsmb game prob).locCtrls := by
    intro c hc
    simp only [compileToNsmb_eq]
    rw [List.mem_append]; left; rw [List.mem_append]; right
    simp only [List.mem_flatMap, List.mem_range]
    exact ⟨k, hk, idx, hi, hc⟩
  split_ifs with h5 h7
  · rcases h5 with ⟨rfl, rfl⟩
    let c : NsmbLocCtrl := ⟨x0, 16 * (tgt + 1) + 5, evPortOW prob k idx,
      !nsmbIdxIsDown idx, true, false⟩
    have hc : c ∈ (compileToNsmb game prob).locCtrls := by
      apply hmem_ow; simp only [nsmbOneWayCtrls_eq, c]; cases nsmbIdxIsDown idx <;> simp
    have hres := locCtrls_player_match_target game prob c hc rfl evs
    dsimp [c, x0, tgt] at hres
    rw [hres]
    cases nsmbIdxIsDown idx <;> simp
  · rcases h7 with ⟨rfl, rfl⟩
    let c : NsmbLocCtrl := ⟨x0, 16 * (tgt + 1) + 7, evPortOW prob k idx,
      nsmbIdxIsDown idx, true, false⟩
    have hc : c ∈ (compileToNsmb game prob).locCtrls := by
      apply hmem_ow; simp only [nsmbOneWayCtrls_eq, c]; cases nsmbIdxIsDown idx <;> simp
    have hres := locCtrls_player_match_target game prob c hc rfl evs
    dsimp [c, x0, tgt] at hres
    exact hres
  · apply mem_applyLocCtrls_of_ne
    intro c hc hp hx hy' heq
    simp only [compileToNsmb_eq] at hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
    rcases hc with (⟨k', hk', hc'⟩ | ⟨k', _, idx', hi', hc'⟩) | ⟨c', _, r', _, hc'⟩
    · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hy' <;> omega
    · simp only [nsmbOneWayCtrls_eq] at hc'
      split_ifs at hc' <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
        rcases hc' with rfl | rfl <;> dsimp only at hx hy' heq <;>
        obtain ⟨rfl, rfl⟩ := evPortOW_inj prob hi' hi heq
      · exact h7 ⟨hx.symm, hy'.symm⟩
      · exact h5 ⟨hx.symm, hy'.symm⟩
      · exact h5 ⟨hx.symm, hy'.symm⟩
      · exact h7 ⟨hx.symm, hy'.symm⟩
    · simp only [nsmbCellXoverCtrls_eq] at hc'
      split_ifs at hc' <;> try simp at hc'
      all_goals
        simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl <;> dsimp only at heq <;>
          exact (evPortOW_ne_evXover prob hk hi c' r') heq.symm

theorem grid_evs_evXover_iff (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (gs : List (ℕ × ℕ)) (x y : ℕ) (_hy : 16 ≤ y) (evs : List ℕ)
    {c r : ℕ} (hr1 : 1 ≤ r) (hrb : r ≤ maxVertexBound prob)
    (hxov : IsXoverCell prob c (r - 1)) :
    evXover prob c r ∈ syncZones (compileToNsmb game prob).zones gs
        (applyCtrls (compileToNsmb game prob) true x y evs) ↔
      if (x = 16 * c + 1 ∧ y = 16 * r + 8) ∨ (x = 16 * c + 14 ∧ y = 16 * r + 8) then False
      else if (x = 16 * c + 8 ∧ y = 16 * r + 1) ∨ (x = 16 * c + 8 ∧ y = 16 * r + 14) then True
      else evXover prob c r ∈ evs := by
  rw [mem_syncZones_of_ne _ _ _ _ (evXover_not_zone game prob c r)]
  have hnoEv : evXover prob c r ∈ applyCtrls (compileToNsmb game prob) true x y evs ↔
      evXover prob c r ∈ applyLocCtrls (compileToNsmb game prob).locCtrls true x y evs := by
    simp only [applyCtrls_eq]
    apply mem_applyEvCtrls_of_ne
    intro ctrl hc
    obtain ⟨k', hk', ht⟩ := evCtrls_target_in_slots game prob hc
    rcases ht with ht | ht | ht | ht <;> rw [ht] <;>
      exact evGad_ne_evXover prob hk' (by omega) c r
  rw [hnoEv]
  have hr_eq : r - 1 + 1 = r := by omega
  have hmem : ∀ ctrl ∈ nsmbXoverCtrls c r (evXover prob c r),
      ctrl ∈ (compileToNsmb game prob).locCtrls := by
    intro ctrl hctrl
    rw [← hr_eq] at hctrl
    exact xoverCtrl_mem_of_isXoverCell game prob hxov ctrl hctrl
  by_cases h1 : (x = 16 * c + 1 ∧ y = 16 * r + 8) ∨ (x = 16 * c + 14 ∧ y = 16 * r + 8)
  · simp only [h1, ↓reduceIte]
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let ctrl : NsmbLocCtrl := ⟨16 * c + 1, 16 * r + 8, evXover prob c r, false, true, false⟩
      have hres := locCtrls_player_match_target game prob ctrl
        (hmem ctrl (by simp [ctrl, nsmbXoverCtrls_eq])) rfl evs
      simpa [ctrl] using hres
    · let ctrl : NsmbLocCtrl := ⟨16 * c + 14, 16 * r + 8, evXover prob c r, false, true, false⟩
      have hres := locCtrls_player_match_target game prob ctrl
        (hmem ctrl (by simp [ctrl, nsmbXoverCtrls_eq])) rfl evs
      simpa [ctrl] using hres
  · by_cases h2 : (x = 16 * c + 8 ∧ y = 16 * r + 1) ∨ (x = 16 * c + 8 ∧ y = 16 * r + 14)
    · simp only [h1, h2, ↓reduceIte]
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · let ctrl : NsmbLocCtrl := ⟨16 * c + 8, 16 * r + 1, evXover prob c r, true, true, false⟩
        have hres := locCtrls_player_match_target game prob ctrl
          (hmem ctrl (by simp [ctrl, nsmbXoverCtrls_eq])) rfl evs
        simpa [ctrl] using hres
      · let ctrl : NsmbLocCtrl := ⟨16 * c + 8, 16 * r + 14, evXover prob c r, true, true, false⟩
        have hres := locCtrls_player_match_target game prob ctrl
          (hmem ctrl (by simp [ctrl, nsmbXoverCtrls_eq])) rfl evs
        simpa [ctrl] using hres
    · simp only [h1, h2, ↓reduceIte]
      apply mem_applyLocCtrls_of_ne
      intro ctrl hc hp hx hy' heq
      simp only [compileToNsmb_eq] at hc
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
      rcases hc with (⟨k', hk', hc'⟩ | ⟨k', hk', idx', hi', hc'⟩) | ⟨c', _, r', hr', hc'⟩
      · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only at hy' <;> omega
      · simp only [nsmbOneWayCtrls_eq] at hc'
        split_ifs at hc' <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
          rcases hc' with rfl | rfl <;> dsimp only at heq <;>
          exact evPortOW_ne_evXover prob hk' hi' c r heq
      · have hxov' : ctrl ∈ nsmbXoverCtrls c' r' (evXover prob c' r') := by
          simp only [nsmbCellXoverCtrls_eq] at hc'
          split_ifs at hc' <;> first | exact absurd hc' (by simp) | exact hc'
        simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hxov'
        rcases hxov' with rfl | rfl | rfl | rfl <;> dsimp only at hx hy' heq <;>
          obtain ⟨rfl, rfl⟩ := evXover_inj prob (by omega) hrb heq
        · exact h1 (Or.inl ⟨hx.symm, hy'.symm⟩)
        · exact h1 (Or.inr ⟨hx.symm, hy'.symm⟩)
        · exact h2 (Or.inl ⟨hx.symm, hy'.symm⟩)
        · exact h2 (Or.inr ⟨hx.symm, hy'.symm⟩)

theorem isXoverCell_of_port (prob : ReachProblem ℕ IncDecNZPZLoc) {c r : ℕ}
    (hc1 : 1 ≤ c) (hc2 : c ≤ 6 * prob.system.gadgets.length) (hr1 : 1 ≤ r)
    (hlt : r - 1 < (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
      (nsmbPortOfIdx ((c - 1) % 6))) :
    IsXoverCell prob c (r - 1) ∧ r ≤ maxVertexBound prob := by
  have hklt : (c - 1) / 6 < prob.system.gadgets.length := by omega
  have hbd := lt_maxVertexBound_port prob (List.getElem_mem hklt) (nsmbPortOfIdx ((c - 1) % 6))
  rw [List.getElem?_eq_getElem hklt, Option.getD_some] at hlt
  exact ⟨Or.inl ⟨hc1, hc2, by rw [List.getElem?_eq_getElem hklt]; exact hlt⟩, by omega⟩

theorem isXoverCell_of_edge (prob : ReachProblem ℕ IncDecNZPZLoc) {c r : ℕ}
    (hc1 : 6 * prob.system.gadgets.length + 1 ≤ c)
    (hc2 : c ≤ 6 * prob.system.gadgets.length + prob.system.edges.length) (hr1 : 1 ≤ r)
    (hlo : min (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
      (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 < r - 1)
    (hhi : r - 1 < max (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
      (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2) :
    IsXoverCell prob c (r - 1) ∧ r ≤ maxVertexBound prob := by
  have hmlt : c - (1 + 6 * prob.system.gadgets.length) < prob.system.edges.length := by omega
  have hbd := lt_maxVertexBound_edge prob (List.getElem_mem hmlt)
  simp only [List.get_eq_getElem] at hbd
  rw [List.getElem?_eq_getElem hmlt, Option.getD_some] at hlo hhi
  have hxov : IsXoverCell prob c (r - 1) := by
    refine Or.inr ⟨hc1, hc2, ?_⟩
    dsimp only
    rw [List.getElem?_eq_getElem hmlt, Option.getD_some]
    exact ⟨hlo, hhi⟩
  exact ⟨hxov, by omega⟩

/-! ### Trap Event (`evGad k 9/10/11`) and Port One-Way (`evPortOW`) Preservation (`16 ≤ ny`) -/

private lemma grid_col_facts (prob : ReachProblem ℕ IncDecNZPZLoc) {k idx : ℕ}
    (hk : k < prob.system.gadgets.length) (hi : idx < 6) :
    1 + 6 * k + idx ≠ 0 ∧ 1 + 6 * k + idx ≠ nsmbColsMax prob ∧
      (1 ≤ 1 + 6 * k + idx ∧ 1 + 6 * k + idx ≤ 6 * prob.system.gadgets.length) ∧
      (1 + 6 * k + idx - 1) / 6 = k ∧ (1 + 6 * k + idx - 1) % 6 = idx := by
  simp only [nsmbColsMax_eq]; omega

theorem grid_evGad_trap_step (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (nx ny k idx : ℕ)
    (hk : k < prob.system.gadgets.length) (hidx : idx = 0 ∨ idx = 2 ∨ idx = 4)
    (hpy16 : 16 ≤ s.py) (hny16 : 16 ≤ ny)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hloc : NsmbLocSound prob qs v s)
    (hpx_div : s.px / 16 = 1 + 6 * k + idx)
    (hy_bd : s.py / 16 < (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port
        (nsmbPortOfIdx idx) + 1 ∨
      (s.py / 16 = (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) + 1 ∧
        s.py % 16 ≤ 5))
    (hv_imp : s.py / 16 < (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port
        (nsmbPortOfIdx idx) + 1 →
      v = (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)) :
    nx / 16 = 1 + 6 * k + idx ∧
      (ny / 16 < (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) + 1 ∨
        (ny / 16 = (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) + 1 ∧
          ny % 16 ≤ 5)) := by
  let c := 1 + 6 * k + idx
  let r := s.py / 16
  let lx := s.px % 16
  let ly := s.py % 16
  let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
  obtain ⟨hc0, hcC, hc1, hk', hi'⟩ :=
    grid_col_facts prob (idx := idx) hk (by rcases hidx with rfl | rfl | rfl <;> omega)
  have hd : nsmbIdxIsDown idx = true := by rcases hidx with rfl | rfl | rfl <;> rfl
  have hloc' := hloc.2.2.2.2.2
  simp only [show ¬(s.py < 16) by omega, ↓reduceIte] at hloc'
  rw [hpx_div] at hloc'
  simp only [hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte, hk', hi'] at hloc'
  have hadj' := hadj
  simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hadj'
  rcases hy_bd with hlt | ⟨hr_eq, hly5⟩
  · have hvt : v = tgt := hv_imp hlt
    have hv_lt : s.py / 16 - 1 < tgt := by omega
    have hnot_lt : ¬(tgt < s.py / 16 - 1) := by omega
    have hnot_eq : s.py / 16 - 1 ≠ tgt := by omega
    dsimp only [tgt] at hv_lt hnot_lt hnot_eq
    simp only [hnot_lt, hnot_eq, ↓reduceIte] at hloc'
    rcases hloc'.2 with ⟨⟨_, _⟩, hbad⟩ | ⟨_, _, hbad⟩ | ⟨⟨hlx8, hly⟩, _⟩ | ⟨hxy, _⟩
    · exfalso; omega
    · exfalso; omega
    · have hpx_eq : s.px = 16 * c + 8 := by dsimp [c]; omega
      rcases hadj' with heq | heq | heq | heq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exfalso
        refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px + 1) (y := s.py) ?_ hopen
        simp only [nsmbTileAt_eq]
        have hd1 : (s.px + 1) / 16 = 1 + 6 * k + idx := by omega
        have hm1 : (s.px + 1) % 16 = 9 := by omega
        rw [hd1, hm1]
        simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte,
          hk', hi', hv_lt]
        simp only [nsmbXoverTile_eq]
        rcases hly with h0 | h15
        · simp [h0]
        · simp [h15]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨by omega, ?_⟩
        rcases hly with h0 | h15
        · left; omega
        · by_cases hs1 : s.py + 1 = 16 * (tgt + 1)
          · right; exact ⟨by omega, by omega⟩
          · left; omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exfalso
        refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px - 1) (y := s.py) ?_ hopen
        simp only [nsmbTileAt_eq]
        have hd1 : (s.px - 1) / 16 = 1 + 6 * k + idx := by omega
        have hm1 : (s.px - 1) % 16 = 7 := by omega
        rw [hd1, hm1]
        simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte,
          hk', hi', hv_lt]
        simp only [nsmbXoverTile_eq]
        rcases hly with h0 | h15
        · simp [h0]
        · simp [h15]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨by omega, Or.inl (by omega)⟩
    · have hlx_bd : 3 ≤ s.px % 16 ∧ s.px % 16 ≤ 12 := by
        rcases hxy with ⟨h8, _⟩ | ⟨_, h3, h12⟩ <;> omega
      have hly_bd : 1 ≤ s.py % 16 ∧ s.py % 16 ≤ 14 := by
        rcases hxy with ⟨_, h1, h14⟩ | ⟨h8, _⟩ <;> omega
      rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
        exact ⟨by omega, Or.inl (by omega)⟩
  · have hnot_lt : ¬(tgt < s.py / 16 - 1) := by omega
    have hr_eq' : s.py / 16 - 1 = tgt := by omega
    dsimp only [tgt] at hnot_lt hr_eq'
    simp only [hnot_lt, ↓reduceIte] at hloc'
    simp only [hr_eq', ↓reduceIte] at hloc'
    have hlx8 : s.px % 16 = 8 := by
      rcases hloc'.2 with h8 | h8
      · omega
      · exact h8.1
    have hpx_eq : s.px = 16 * c + 8 := by dsimp [c]; omega
    have hgd : GridDownCond prob k idx s.px s.py s.activeEvents := by
      refine ⟨hpy16, hpx_div, Or.inl ⟨hr_eq, hly5⟩⟩
    have hpow : evPortOW prob k idx ∉ s.activeEvents :=
      (hloc.2.2.2.2.1 k hk idx (by omega)).1 hd (Or.inr hgd)
    rcases hadj' with heq | heq | heq | heq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exfalso
      refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px + 1) (y := s.py) ?_ hopen
      simp only [nsmbTileAt_eq]
      have hd1 : (s.px + 1) / 16 = 1 + 6 * k + idx := by omega
      have hm1 : (s.px + 1) % 16 = 9 := by omega
      rw [hd1, hm1]
      simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte,
        hk', hi']
      simp only [hr_eq', lt_irrefl, ↓reduceIte]
      simp [show s.py % 16 ≠ 8 by omega]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      by_cases hly5' : s.py % 16 = 5
      · exfalso
        have hblk : nsmbTileAt prob s.px (s.py + 1) = openWhenTrue (evPortOW prob k idx) := by
          simp only [nsmbTileAt_eq]
          have hd1 : (s.py + 1) / 16 = tgt + 1 := by omega
          have hm1 : (s.py + 1) % 16 = 6 := by omega
          have hrnz : tgt + 1 ≠ 0 := by omega
          have hn2 : tgt + 1 - 1 = tgt := by omega
          dsimp only [tgt] at hd1 hrnz hn2
          rw [hpx_div, hd1, hm1]
          simp only [hrnz, hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte, hk', hi']
          simp only [hn2, lt_irrefl, ↓reduceIte]
          have hmx : s.px % 16 = 8 := hlx8
          simp [hmx]
        have hb := (grid_blocking_bounds game prob s.activeEvents hopen).2.2
        rw [hblk] at hb
        simp [nsmbIsSolidTile_eq, hpow] at hb
      · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exfalso
      refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px - 1) (y := s.py) ?_ hopen
      simp only [nsmbTileAt_eq]
      have hd1 : (s.px - 1) / 16 = 1 + 6 * k + idx := by omega
      have hm1 : (s.px - 1) % 16 = 7 := by omega
      rw [hd1, hm1]
      simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte,
        hk', hi']
      simp only [hr_eq', lt_irrefl, ↓reduceIte]
      simp [show s.py % 16 ≠ 8 by omega]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨by omega, ?_⟩
      by_cases h0 : s.py % 16 = 0
      · left; omega
      · right; exact ⟨by omega, by omega⟩

theorem grid_port_down_preserve (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (nx ny k idx : ℕ)
    (hk : k < prob.system.gadgets.length) (hi : idx < 6) (hd : nsmbIdxIsDown idx = true)
    (hpy16 : 16 ≤ s.py) (hny16 : 16 ≤ ny) (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hloc : NsmbLocSound prob qs v s)
    (hcond : GridDownCond prob k idx nx ny
      (syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents))) :
    evPortOW prob k idx ∉ syncZones (compileToNsmb game prob).zones s.goombas
      (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents) := by
  let c := 1 + 6 * k + idx
  let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
  rw [grid_evs_evPortOW_iff game prob s.goombas nx ny hny16 s.activeEvents hk hi]
  split_ifs with h5 h7
  · simp [hd]
  · rcases hcond with ⟨_, _, ⟨hreq, hly5⟩ | ⟨hrlt, _⟩⟩ <;> omega
  · have hpow_of_old : GridDownCond prob k idx s.px s.py s.activeEvents →
        evPortOW prob k idx ∉ s.activeEvents :=
      fun hg => (hloc.2.2.2.2.1 k hk idx hi).1 hd (Or.inr hg)
    apply hpow_of_old
    obtain ⟨hc0, hcC, hc1, hk', hi'⟩ := grid_col_facts prob hk hi
    have hloc' := hloc.2.2.2.2.2
    simp only [show ¬(s.py < 16) by omega, ↓reduceIte] at hloc'
    rcases hcond with ⟨_, hnx_div, ⟨hry, hly5⟩ | ⟨hry, hxy⟩⟩
    all_goals
      have hpx_pos : s.px > 0 := by
        by_contra h0
        have hadj0 := hadj
        simp only [playerAdj_eq, h0, show s.py > 0 by omega, ↓reduceIte,
          List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hadj0
        rcases hadj0 with heq | heq | heq <;> obtain ⟨rfl, _⟩ := Prod.mk.inj heq <;> omega
      have hadj' := hadj
      simp only [playerAdj_eq, hpx_pos, show s.py > 0 by omega, ↓reduceIte,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hadj'
    · have hs_col : s.px / 16 = c := by
        rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        · by_contra hne
          have hm0 : (s.px + 1) % 16 = 0 := by omega
          refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px + 1) (y := s.py)
            ?_ hopen
          simp only [nsmbTileAt_eq]
          have hrnz : tgt + 1 ≠ 0 := by omega
          have hn2 : tgt + 1 - 1 = tgt := by omega
          dsimp only [tgt] at hrnz hn2
          rw [hnx_div, hm0, hry]
          simp only [hrnz, hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte, hk', hi']
          simp only [hn2, lt_irrefl, ↓reduceIte]
          simp [show s.py % 16 ≠ 8 by omega]
        · exact hnx_div
        · by_contra hne
          have hm15 : (s.px - 1) % 16 = 15 := by omega
          refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px - 1) (y := s.py)
            ?_ hopen
          simp only [nsmbTileAt_eq]
          have hrnz : tgt + 1 ≠ 0 := by omega
          have hn2 : tgt + 1 - 1 = tgt := by omega
          dsimp only [tgt] at hrnz hn2
          rw [hnx_div, hm15, hry]
          simp only [hrnz, hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte, hk', hi']
          simp only [hn2, lt_irrefl, ↓reduceIte]
          simp [show s.py % 16 ≠ 8 by omega]
        · exact hnx_div
      refine ⟨hpy16, hs_col, ?_⟩
      by_cases hsy_eq : s.py / 16 = tgt + 1
      · by_cases hly6 : s.py % 16 = 6
        · exfalso
          have hly5' : ny % 16 = 5 := by
            rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
              omega
          have hs_lx8 : s.px % 16 = 8 := by
            have hn1 : ¬(tgt < s.py / 16 - 1) := by omega
            have hn2 : s.py / 16 - 1 = tgt := by omega
            dsimp only [tgt] at hn1 hn2
            have hs_col' : s.px / 16 = 1 + 6 * k + idx := hs_col
            rw [hs_col'] at hloc'
            simp only [hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte, hk', hi', hn1] at hloc'
            simp only [hn2, ↓reduceIte] at hloc'
            rcases hloc'.2 with h8 | h8 <;> omega
          apply h5
          refine ⟨?_, ?_⟩ <;> rcases hadj' with heq | heq | heq | heq <;>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;> dsimp [c] at hs_col hs_lx8 ⊢ <;> omega
        · left; refine ⟨hsy_eq, ?_⟩
          rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
            omega
      · have hsy_tgt : s.py / 16 = tgt ∧ s.py % 16 = 15 ∧ s.px = nx := by
          rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
            try (exfalso; omega)
          exact ⟨by omega, by omega, rfl⟩
        right
        refine ⟨by omega, ?_⟩
        have hs_col' : s.px / 16 = 1 + 6 * k + idx := hs_col
        have hsy_r := hsy_tgt.1
        dsimp only [tgt] at hsy_r
        rw [hs_col', hsy_r] at hloc'
        have hn1 : ¬(tgt < tgt - 1) := by omega
        have hn2 : tgt - 1 ≠ tgt := by omega
        dsimp only [tgt] at hn1 hn2
        simp only [hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte, hk', hi', hn1, hn2] at hloc'
        rcases hloc'.2 with h | h | h | h
        · exfalso; omega
        · exfalso; rcases h.1 with ⟨h8, _⟩ | ⟨_, _⟩ <;> omega
        · left; exact ⟨h.1.1, Or.inr hsy_tgt.2.1⟩
        · exfalso; rcases h.1 with ⟨_, _, h14⟩ | ⟨h8, _⟩ <;> omega
    · rcases hxy with ⟨hlx8, hly⟩ | ⟨hxy, hxov_new⟩
      · have hs_col : s.px / 16 = c := by
          rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
            omega
        have hs_col' : s.px / 16 = 1 + 6 * k + idx := hs_col
        rw [hs_col'] at hloc'
        simp only [hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte, hk', hi'] at hloc'
        by_cases hsy_eq : s.py / 16 = tgt + 1
        · have hly0 : s.py % 16 = 0 := by
            rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
              omega
          exact ⟨hpy16, hs_col, Or.inl ⟨hsy_eq, by omega⟩⟩
        · have hs_rlt : s.py / 16 < tgt + 1 := by
            dsimp only [tgt] at hsy_eq ⊢
            rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
              omega
          have hn1 : ¬(tgt < s.py / 16 - 1) := by omega
          have hn2 : s.py / 16 - 1 ≠ tgt := by omega
          dsimp only [tgt] at hn1 hn2
          simp only [hn1, hn2, ↓reduceIte] at hloc'
          refine ⟨hpy16, hs_col, Or.inr ⟨hs_rlt, ?_⟩⟩
          rcases hloc'.2 with ⟨⟨h8, _⟩, _⟩ | ⟨⟨h8, _⟩ | ⟨h8, _⟩, _⟩ | h3 | h4
          · exfalso
            rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
              omega
          · exfalso
            rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
              omega
          · exfalso
            rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
              omega
          · left; exact h3.1
          · right; exact ⟨h4.1, h4.2.1⟩
      · have hlx_bd : 3 ≤ nx % 16 ∧ nx % 16 ≤ 12 := by
          rcases hxy with ⟨h8, _⟩ | ⟨_, h3, h12⟩ <;> omega
        have hly_bd : 1 ≤ ny % 16 ∧ ny % 16 ≤ 14 := by
          rcases hxy with ⟨_, h1, h14⟩ | ⟨h8, _⟩ <;> omega
        have hs_col : s.px / 16 = c := by
          rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
            omega
        have hs_row : s.py / 16 = ny / 16 := by
          rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
            omega
        have hny_lt_tgt : ny / 16 - 1 < tgt := by omega
        dsimp only [tgt] at hny_lt_tgt
        have hxov_bd := isXoverCell_of_port prob (r := ny / 16) hc1.1 hc1.2 (by omega)
          (by rw [hk', hi']; exact hny_lt_tgt)
        rw [grid_evs_evXover_iff game prob s.goombas nx ny hny16 s.activeEvents
          (by omega) hxov_bd.2 hxov_bd.1] at hxov_new
        have hnot_horiz : ¬((nx = 16 * c + 1 ∧ ny = 16 * (ny / 16) + 8) ∨
            (nx = 16 * c + 14 ∧ ny = 16 * (ny / 16) + 8)) := by omega
        dsimp only [c] at hnot_horiz
        simp only [hnot_horiz, ↓reduceIte] at hxov_new
        have hs_col' : s.px / 16 = 1 + 6 * k + idx := hs_col
        rw [hs_col'] at hloc'
        have hn1 : ¬(tgt < s.py / 16 - 1) := by omega
        have hn2 : s.py / 16 - 1 ≠ tgt := by omega
        dsimp only [tgt] at hn1 hn2
        simp only [hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte, hk', hi', hn1, hn2] at hloc'
        refine ⟨hpy16, hs_col, Or.inr ⟨by omega, ?_⟩⟩
        split_ifs at hxov_new with h14
        · rcases h14 with ⟨hx_eq, h1⟩ | ⟨hx_eq, h14⟩
          · rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            · rcases hloc'.2 with h | h | h | h <;> exfalso <;> omega
            · rcases hloc'.2 with h | h | h | h
              · exfalso; omega
              · exfalso; rcases h.1 with ⟨h8, _⟩ | ⟨_, _⟩ <;> omega
              · left; exact h.1
              · exfalso; rcases h.1 with ⟨_, hlo, _⟩ | ⟨h8, _⟩ <;> omega
            · rcases hloc'.2 with h | h | h | h <;> exfalso <;> omega
            · rcases hloc'.2 with h | h | h | h
              · exfalso; omega
              · exfalso; rcases h.1 with ⟨h8, _⟩ | ⟨_, _⟩ <;> omega
              · exfalso; omega
              · right; exact ⟨h.1, h.2.1⟩
          · rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            · rcases hloc'.2 with h | h | h | h <;> exfalso <;> omega
            · rcases hloc'.2 with h | h | h | h
              · exfalso; omega
              · exfalso; rcases h.1 with ⟨h8, _⟩ | ⟨_, _⟩ <;> omega
              · exfalso; omega
              · right; exact ⟨h.1, h.2.1⟩
            · rcases hloc'.2 with h | h | h | h <;> exfalso <;> omega
            · rcases hloc'.2 with h | h | h | h
              · exfalso; omega
              · exfalso; rcases h.1 with ⟨h8, _⟩ | ⟨_, _⟩ <;> omega
              · left; exact h.1
              · exfalso; rcases h.1 with ⟨_, _, hhi⟩ | ⟨h8, _⟩ <;> omega
        · rw [hs_row] at hloc' ⊢
          rcases hloc'.2 with h | h | h | h
          · exfalso
            have h015 : s.px % 16 = 0 ∨ s.px % 16 = 15 := h.1.2
            rcases hadj' with heq | heq | heq | heq <;>
              have hxe := (Prod.mk.inj heq).1 <;> omega
          · exfalso; exact h.2.1 hxov_new
          · left; exact h.1
          · right; exact ⟨h.1, h.2.1⟩

theorem grid_port_up_preserve (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (nx ny k idx : ℕ)
    (hk : k < prob.system.gadgets.length) (hi : idx < 6) (hf : nsmbIdxIsDown idx = false)
    (hpy16 : 16 ≤ s.py) (hny16 : 16 ≤ ny) (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hloc : NsmbLocSound prob qs v s)
    (hm : evPortOW prob k idx ∈ syncZones (compileToNsmb game prob).zones s.goombas
      (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents)) :
    16 ≤ ny ∧ nx / 16 = 1 + 6 * k + idx ∧
      (ny / 16 ≤ (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) ∨
        (ny / 16 = (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) + 1 ∧
          ny % 16 ≤ 6)) := by
  let c := 1 + 6 * k + idx
  let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
  rw [grid_evs_evPortOW_iff game prob s.goombas nx ny hny16 s.activeEvents hk hi] at hm
  split_ifs at hm with h5 h7
  · exact ⟨hny16, by rw [h5.1]; omega, Or.inr ⟨by rw [h5.2]; omega, by rw [h5.2]; omega⟩⟩
  · rw [hf] at hm; exact Bool.noConfusion hm
  · rcases (hloc.2.2.2.2.1 k hk idx hi).2 hf hm with ⟨hlt, _⟩ | ⟨_, hpx_div, hy_bd⟩
    · exfalso; omega
    · obtain ⟨hc0, hcC, hc1, hk', hi'⟩ := grid_col_facts prob hk hi
      have hloc' := hloc.2.2.2.2.2
      simp only [show ¬(s.py < 16) by omega, ↓reduceIte] at hloc'
      rw [hpx_div] at hloc'
      simp only [hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte, hk', hi'] at hloc'
      have hadj' := hadj
      simp only [playerAdj_eq, show s.px > 0 by omega, show s.py > 0 by omega, ↓reduceIte,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hadj'
      rcases hy_bd with hle | ⟨hr_eq, hly6⟩
      · have hlt_tgt : s.py / 16 - 1 < tgt := by omega
        have hn1 : ¬(tgt < s.py / 16 - 1) := by omega
        have hn2 : s.py / 16 - 1 ≠ tgt := by omega
        dsimp only [tgt] at hlt_tgt hn1 hn2
        simp only [hn1, hn2, ↓reduceIte] at hloc'
        have hvt : v = tgt := hloc'.1.2.2.2 hf hm
        rcases hloc'.2 with h | h | ⟨⟨hlx8, hly⟩, _⟩ | ⟨hxy, _⟩
        · exfalso; omega
        · exfalso; omega
        · have hpx_eq : s.px = 16 * c + 8 := by dsimp [c]; omega
          rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          · exfalso
            refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px + 1) (y := s.py)
              ?_ hopen
            simp only [nsmbTileAt_eq]
            have hd1 : (s.px + 1) / 16 = 1 + 6 * k + idx := by omega
            have hm1 : (s.px + 1) % 16 = 9 := by omega
            rw [hd1, hm1]
            simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte,
              hk', hi', hlt_tgt]
            simp only [nsmbXoverTile_eq]
            rcases hly with h0 | h15
            · simp [h0]
            · simp [h15]
          · refine ⟨hny16, by omega, ?_⟩
            rcases hly with h0 | h15
            · left; omega
            · by_cases hs1 : s.py + 1 = 16 * (tgt + 1)
              · right; exact ⟨by omega, by omega⟩
              · left; omega
          · exfalso
            refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px - 1) (y := s.py)
              ?_ hopen
            simp only [nsmbTileAt_eq]
            have hd1 : (s.px - 1) / 16 = 1 + 6 * k + idx := by omega
            have hm1 : (s.px - 1) % 16 = 7 := by omega
            rw [hd1, hm1]
            simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte,
              hk', hi', hlt_tgt]
            simp only [nsmbXoverTile_eq]
            rcases hly with h0 | h15
            · simp [h0]
            · simp [h15]
          · exact ⟨hny16, by omega, Or.inl (by omega)⟩
        · have hlx_bd : 3 ≤ s.px % 16 ∧ s.px % 16 ≤ 12 := by
            rcases hxy with ⟨h8, _⟩ | ⟨_, h3, h12⟩ <;> omega
          have hly_bd : 1 ≤ s.py % 16 ∧ s.py % 16 ≤ 14 := by
            rcases hxy with ⟨_, h1, h14⟩ | ⟨h8, _⟩ <;> omega
          rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
            exact ⟨hny16, by omega, Or.inl (by omega)⟩
      · have hn1 : ¬(tgt < s.py / 16 - 1) := by omega
        have hr_eq' : s.py / 16 - 1 = tgt := by omega
        dsimp only [tgt] at hn1 hr_eq'
        simp only [hn1, ↓reduceIte] at hloc'
        simp only [hr_eq', ↓reduceIte] at hloc'
        have hlx8 : s.px % 16 = 8 := by
          rcases hloc'.2 with h8 | h8
          · omega
          · exact h8.1
        have hpx_eq : s.px = 16 * c + 8 := by dsimp [c]; omega
        rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        · exfalso
          refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px + 1) (y := s.py)
            ?_ hopen
          simp only [nsmbTileAt_eq]
          have hd1 : (s.px + 1) / 16 = 1 + 6 * k + idx := by omega
          have hm1 : (s.px + 1) % 16 = 9 := by omega
          rw [hd1, hm1]
          simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte,
            hk', hi']
          simp only [hr_eq', lt_irrefl, ↓reduceIte]
          simp [show s.py % 16 ≠ 8 by omega]
        · by_cases hly6' : s.py % 16 = 6
          · exfalso; apply h7; exact ⟨by dsimp [c] at hpx_eq ⊢; omega, by omega⟩
          · exact ⟨hny16, by omega, Or.inr ⟨by omega, by omega⟩⟩
        · exfalso
          refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px - 1) (y := s.py)
            ?_ hopen
          simp only [nsmbTileAt_eq]
          have hd1 : (s.px - 1) / 16 = 1 + 6 * k + idx := by omega
          have hm1 : (s.px - 1) % 16 = 7 := by omega
          rw [hd1, hm1]
          simp only [show s.py / 16 ≠ 0 by omega, hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte,
            hk', hi']
          simp only [hr_eq', lt_irrefl, ↓reduceIte]
          simp [show s.py % 16 ≠ 8 by omega]
        · refine ⟨hny16, by omega, ?_⟩
          by_cases h0 : s.py % 16 = 0
          · left; omega
          · right; exact ⟨by omega, by omega⟩

/-! ### Common Grid Step Builder and `16 → 15` Boundary Transition -/

theorem grid_step_common (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v v' : ℕ) (s : NsmbState) (nx ny : ℕ)
    (hpy16 : 16 ≤ s.py) (hny16 : 16 ≤ ny) (hv' : v' < maxVertexBound prob)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr' : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v'⟩)
    (hrow' :
      let evs' := syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents)
      let c := nx / 16
      let r := ny / 16
      let lx := nx % 16
      let ly := ny % 16
      let v_row := r - 1
      let K := prob.system.gadgets.length
      if c = 0 then (8 ≤ lx ∧ ly = 8 ∧ v' = v_row)
      else if c = nsmbColsMax prob then (lx ≤ 8 ∧ ly = 8 ∧ v' = v_row)
      else if 1 ≤ c ∧ c ≤ 6 * K then
        let k := (c - 1) / 6
        let idx := (c - 1) % 6
        let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
        if tgt < v_row then (ly = 8 ∧ v' = v_row)
        else if v_row = tgt then
          v' = tgt ∧
          (ly = 8 ∨ (lx = 8 ∧ ly ≤ 7 ∧ (ly = 6 → evPortOW prob k idx ∈ evs')))
        else
          ((idx = 0 → evGad k 9 ∈ evs' → v' = tgt) ∧
            (idx = 2 → evGad k 10 ∈ evs' → v' = tgt) ∧
            (idx = 4 → evGad k 11 ∈ evs' → v' = tgt) ∧
            (nsmbIdxIsDown idx = false → evPortOW prob k idx ∈ evs' → v' = tgt)) ∧
          (((ly = 8 ∧ (lx = 0 ∨ lx = 15)) ∧ v' = v_row) ∨
          (((ly = 8 ∧ 1 ≤ lx ∧ lx ≤ 14) ∨ (lx = 8 ∧ 3 ≤ ly ∧ ly ≤ 12)) ∧
            evXover prob c r ∉ evs' ∧ v' = v_row) ∨
          ((lx = 8 ∧ (ly = 0 ∨ ly = 15)) ∧ v' = tgt) ∨
          (((lx = 8 ∧ 1 ≤ ly ∧ ly ≤ 14) ∨ (ly = 8 ∧ 3 ≤ lx ∧ lx ≤ 12)) ∧
            evXover prob c r ∈ evs' ∧ v' = tgt))
      else
        let m := c - (1 + 6 * K)
        let e := prob.system.edges[m]?.getD (0, 0)
        let lo := min e.1 e.2
        let hi := max e.1 e.2
        if lo < hi then
          if v_row = lo then (ly = 8 ∨ (lx = 8 ∧ 9 ≤ ly)) ∧ v' = lo
          else if lo < v_row ∧ v_row < hi then
            ((ly = 8 ∧ (lx = 0 ∨ lx = 15)) ∧ v' = v_row) ∨
            (((ly = 8 ∧ 1 ≤ lx ∧ lx ≤ 14) ∨ (lx = 8 ∧ 3 ≤ ly ∧ ly ≤ 12)) ∧
              evXover prob c r ∉ evs' ∧ v' = v_row) ∨
            ((lx = 8 ∧ (ly = 0 ∨ ly = 15)) ∧ v' = lo) ∨
            (((lx = 8 ∧ 1 ≤ ly ∧ ly ≤ 14) ∨ (ly = 8 ∧ 3 ≤ lx ∧ lx ≤ 12)) ∧
              evXover prob c r ∈ evs' ∧ v' = lo)
          else if v_row = hi then (ly = 8 ∧ v' = hi) ∨ (lx = 8 ∧ ly ≤ 7 ∧ v' = lo)
          else (ly = 8 ∧ v' = v_row)
        else (ly = 8 ∧ v' = v_row)) :
    let evs' := syncZones (compileToNsmb game prob).zones s.goombas
      (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk nx ny s.goombas evs') := by
  let evs' := syncZones (compileToNsmb game prob).zones s.goombas
    (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents)
  have hbd := grid_blocking_bounds game prob s.activeEvents hopen
  have htrap_ev : ∀ (k idx slot : ℕ), k < prob.system.gadgets.length →
      (idx = 0 ∧ slot = 9) ∨ (idx = 2 ∧ slot = 10) ∨ (idx = 4 ∧ slot = 11) →
      evGad k slot ∈ evs' →
      16 ≤ ny ∧ nx / 16 = 1 + 6 * k + idx ∧
        let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
        ny / 16 < tgt + 1 ∨ (ny / 16 = tgt + 1 ∧ ny % 16 ≤ 5) := by
    intro k idx slot hk hpair hm
    have hslot : slot < 12 ∧ slot ≠ 6 ∧ slot ≠ 7 ∧ slot ≠ 8 := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hm_old : evGad k slot ∈ s.activeEvents :=
      (grid_evs_nonGad_iff game prob s.goombas nx ny hny16 s.activeEvents hk hslot.1
        hslot.2.1 hslot.2.2.1 hslot.2.2.2).1 hm
    have hkold := hgad.2.2 k hk
    have hprev : s.px / 16 = 1 + 6 * k + idx ∧
        (s.py / 16 < (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) + 1 ∨
          (s.py / 16 = (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) + 1 ∧
            s.py % 16 ≤ 5)) := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hkold.2.2.2.2.2.2.2.2.2.1 hm_old with h | h | ⟨_, h1, h2⟩
        · exfalso; omega
        · exfalso; omega
        · exact ⟨h1, h2⟩
      · rcases hkold.2.2.2.2.2.2.2.2.2.2.1 hm_old with h | h | ⟨_, h1, h2⟩
        · exfalso; omega
        · exfalso; omega
        · exact ⟨h1, h2⟩
      · rcases hkold.2.2.2.2.2.2.2.2.2.2.2.1 hm_old with h | h | ⟨_, h1, h2⟩
        · exfalso; omega
        · exfalso; omega
        · exact ⟨h1, h2⟩
    have hv_imp :
        s.py / 16 < (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) + 1 →
        v = (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) := by
      intro hlt
      obtain ⟨hc0, hcC, hc1, hk', hi'⟩ := grid_col_facts prob (idx := idx) hk
        (by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
      have hloc' := hloc.2.2.2.2.2
      simp only [show ¬(s.py < 16) by omega, ↓reduceIte] at hloc'
      rw [hprev.1] at hloc'
      simp only [hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte, hk', hi',
        show ¬((prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) <
          s.py / 16 - 1) by omega,
        show s.py / 16 - 1 ≠
          (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) by omega,
        ↓reduceIte] at hloc'
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hloc'.1.1 rfl hm_old
      · exact hloc'.1.2.1 rfl hm_old
      · exact hloc'.1.2.2.1 rfl hm_old
    have hstep := grid_evGad_trap_step game prob qs v s nx ny k idx hk
      (by rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
      hpy16 hny16 hadj hopen hloc hprev.1 hprev.2 hv_imp
    exact ⟨hny16, hstep.1, hstep.2⟩
  refine ⟨qs, v', hr', ⟨hgad.1, hgad.2.1, fun k hk => ?_⟩, ?_⟩
  · have hkold := hgad.2.2 k hk
    have hze := mem_syncZones_gad_zone_eval game prob s.goombas
      (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents) hk
    have hev_eq : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
        (evGad k slot ∈ evs' ↔ evGad k slot ∈ s.activeEvents) :=
      fun slot hs h6 h7 h8 =>
        grid_evs_nonGad_iff game prob s.goombas nx ny hny16 s.activeEvents hk hs h6 h7 h8
    refine ⟨hkold.1, hkold.2.1, hkold.2.2.1, hkold.2.2.2.1, hkold.2.2.2.2.1, hkold.2.2.2.2.2.1,
      hze.1, hze.2.1, hze.2.2,
      fun hm => Or.inr (Or.inr (htrap_ev k 0 9 hk (Or.inl ⟨rfl, rfl⟩) hm)),
      fun hm => Or.inr (Or.inr (htrap_ev k 2 10 hk (Or.inr (Or.inl ⟨rfl, rfl⟩)) hm)),
      fun hm => Or.inr (Or.inr (htrap_ev k 4 11 hk (Or.inr (Or.inr ⟨rfl, rfl⟩)) hm)), ?_⟩
    have hkrest := hkold.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [show ¬(s.py = 4 ∧ 16 + 96 * k + 11 ≤ s.px ∧ s.px ≤ 16 + 96 * k + 16) by omega,
      show ¬(s.py = 12 ∧ 16 + 96 * k + 76 ≤ s.px ∧ s.px ≤ 16 + 96 * k + 81) by omega,
      show ¬(ny = 4 ∧ 16 + 96 * k + 11 ≤ nx ∧ nx ≤ 16 + 96 * k + 16) by omega,
      show ¬(ny = 12 ∧ 16 + 96 * k + 76 ≤ nx ∧ nx ≤ 16 + 96 * k + 81) by omega,
      ↓reduceIte] at hkrest ⊢
    simp only [GadIdleState_eq] at hkrest ⊢
    rw [hev_eq 0 (by omega) (by omega) (by omega) (by omega),
      hev_eq 1 (by omega) (by omega) (by omega) (by omega),
      hev_eq 3 (by omega) (by omega) (by omega) (by omega),
      hev_eq 4 (by omega) (by omega) (by omega) (by omega)]
    exact hkrest
  · refine ⟨hv', by dsimp only; omega, hbd.1, hbd.2.1, ?_, ?_⟩
    · intro k hk idx hi
      refine ⟨fun hd hcond => ?_, fun hf hm => ?_⟩
      · rcases hcond with ⟨hlt, _⟩ | hg
        · exfalso; dsimp only at hlt; omega
        · exact grid_port_down_preserve game prob qs v s nx ny k idx hk hi hd hpy16 hny16
            hadj hopen hloc hg
      · right
        exact grid_port_up_preserve game prob qs v s nx ny k idx hk hi hf hpy16 hny16
          hadj hopen hloc hm
    · simp only [show ¬(ny < 16) by omega, ↓reduceIte]
      exact hrow'

theorem nsmbSoundInv_player_grid_to_row0 (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (v : ℕ) (s : NsmbState) (nx ny : ℕ)
    (hpy16 : 16 ≤ s.py) (hny16 : ny < 16) (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩) :
    let evs' := syncZones (compileToNsmb game prob).zones s.goombas
      (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk nx ny s.goombas evs') := by
  have hstep_eq : nx = s.px ∧ s.py = 16 ∧ ny = 15 := by
    have hadj' := hadj
    by_cases hpx0 : s.px > 0
    · simp only [playerAdj_eq, hpx0, show s.py > 0 by omega, ↓reduceIte,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hadj'
      rcases hadj' with heq | heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
        first | (exfalso; omega) | exact ⟨rfl, by omega, by omega⟩
    · simp only [playerAdj_eq, hpx0, show s.py > 0 by omega, ↓reduceIte,
        List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hadj'
      rcases hadj' with heq | heq | heq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;>
        first | (exfalso; omega) | exact ⟨rfl, by omega, by omega⟩
  rcases hstep_eq with ⟨rfl, hs16, rfl⟩
  have hcol : 1 ≤ s.px / 16 ∧ s.px / 16 ≤ 6 * prob.system.gadgets.length := by
    by_contra hnot
    refine grid_tile_solid_absurd game prob s.activeEvents (x := s.px) (y := 15) ?_ hopen
    simp only [nsmbTileAt_eq]
    simp [hnot]
  let c := s.px / 16
  let k₀ := (c - 1) / 6
  let idx₀ := (c - 1) % 6
  let g₀ := prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩
  let tgt₀ := g₀.port (nsmbPortOfIdx idx₀)
  have hk₀ : k₀ < prob.system.gadgets.length := by dsimp [k₀, c]; omega
  have hi₀ : idx₀ < 6 := Nat.mod_lt _ (by omega)
  have hc0 : c ≠ 0 := by dsimp [c]; omega
  have hcC : c ≠ nsmbColsMax prob := by simp only [c, nsmbColsMax_eq]; omega
  have hc1 : 1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length := hcol
  have hloc' := hloc.2.2.2.2.2
  simp only [show ¬(s.py < 16) by omega, ↓reduceIte] at hloc'
  dsimp only [c] at hc0 hcC hc1
  simp only [hs16, show (16 : ℕ) / 16 = 1 by omega, show (16 : ℕ) % 16 = 0 by omega,
    show (1 : ℕ) - 1 = 0 by omega, hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte] at hloc'
  have hinfo : s.px % 16 = 8 ∧ v = tgt₀ := by
    dsimp only [tgt₀, g₀, k₀, idx₀, c]
    split_ifs at hloc' with hlt hz
    · omega
    · refine ⟨?_, hloc'.1⟩
      rcases hloc'.2 with h8 | ⟨h8, _⟩
      · exact absurd h8 (by decide)
      · exact h8
    · rcases hloc'.2 with ⟨⟨h8, _⟩, _⟩ | ⟨⟨h8, _⟩ | ⟨h8, hbad⟩, _⟩ | ⟨⟨h8, _⟩, hvt⟩ |
          ⟨⟨h8, hbad⟩ | ⟨h8, _⟩, _⟩
      · exact absurd h8 (by decide)
      · exact absurd h8 (by decide)
      · exact absurd hbad.1 (by decide)
      · exact ⟨h8, hvt⟩
      · exact absurd hbad.1 (by decide)
      · exact absurd h8 (by decide)
  have hlx8 : s.px % 16 = 8 := hinfo.1
  have hv_eq : v = tgt₀ := hinfo.2
  have hgx_eq : s.px - (16 + 96 * k₀) = 8 + 16 * idx₀ := by dsimp [k₀, idx₀, c]; omega
  have hpx_eq : s.px = 16 + 96 * k₀ + (8 + 16 * idx₀) := by omega
  have happ :
      applyCtrls (compileToNsmb game prob) true s.px 15 s.activeEvents = s.activeEvents := by
    apply applyCtrls_eq_self_of_none
    intro ctrl hc hp hcx hcy
    simp only [compileToNsmb_eq] at hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
    rcases hc with (⟨k', _, hc'⟩ | ⟨_, _, _, _, hc'⟩) | ⟨c', _, r', _, hc'⟩
    · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hp hcx hcy <;> first | exact Bool.noConfusion hp | omega
    · simp only [nsmbOneWayCtrls_eq] at hc'
      split_ifs at hc' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
        rcases hc' with rfl | rfl <;> dsimp only at hcy <;> omega
    · simp only [nsmbCellXoverCtrls_eq] at hc'
      split_ifs at hc' <;> try simp at hc'
      all_goals
        simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl <;> dsimp only at hcy <;> omega
  let evs' := syncZones (compileToNsmb game prob).zones s.goombas
    (applyCtrls (compileToNsmb game prob) true s.px 15 s.activeEvents)
  change NsmbSoundInv prob (NsmbState.mk s.px 15 s.goombas evs')
  have hevs_non : ∀ ev : ℕ, (∀ k < prob.system.gadgets.length,
      ev ≠ evGad k 6 ∧ ev ≠ evGad k 7 ∧ ev ≠ evGad k 8) → (ev ∈ evs' ↔ ev ∈ s.activeEvents) := by
    intro ev hne; dsimp [evs']; rw [happ]
    exact mem_syncZones_nonGadZone game prob s.goombas s.activeEvents ev hne
  have hevs_gad : ∀ k < prob.system.gadgets.length, ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k slot ∈ evs' ↔ evGad k slot ∈ s.activeEvents) :=
    fun k _ slot hs h6 h7 h8 => hevs_non _ fun k' _ =>
      ⟨fun h => h6 (evGad_inj hs (by omega) h).2,
       fun h => h7 (evGad_inj hs (by omega) h).2,
       fun h => h8 (evGad_inj hs (by omega) h).2⟩
  have hdown_s : nsmbIdxIsDown idx₀ = true → evPortOW prob k₀ idx₀ ∉ s.activeEvents := by
    intro hd
    apply (hloc.2.2.2.2.1 k₀ hk₀ idx₀ hi₀).1 hd
    right
    refine ⟨by omega, by dsimp [c, k₀, idx₀]; omega, ?_⟩
    by_cases hz : tgt₀ = 0
    · left; refine ⟨by dsimp [tgt₀, g₀] at hz ⊢; omega, by omega⟩
    · right; refine ⟨by dsimp [tgt₀, g₀] at hz ⊢; omega, Or.inl ⟨hlx8, Or.inl (by omega)⟩⟩
  refine ⟨qs, v, hr, ⟨hgad.1, hgad.2.1, fun k hk => ?_⟩, ?_⟩
  · have hkold := hgad.2.2 k hk
    have hze := mem_syncZones_gad_zone_eval game prob s.goombas
      (applyCtrls (compileToNsmb game prob) true s.px 15 s.activeEvents) hk
    have ho0 := hevs_gad k hk 0 (by omega) (by omega) (by omega) (by omega)
    have ho1 := hevs_gad k hk 1 (by omega) (by omega) (by omega) (by omega)
    have ho3 := hevs_gad k hk 3 (by omega) (by omega) (by omega) (by omega)
    have ho4 := hevs_gad k hk 4 (by omega) (by omega) (by omega) (by omega)
    have ho9 := hevs_gad k hk 9 (by omega) (by omega) (by omega) (by omega)
    have ho10 := hevs_gad k hk 10 (by omega) (by omega) (by omega) (by omega)
    have ho11 := hevs_gad k hk 11 (by omega) (by omega) (by omega) (by omega)
    refine ⟨hkold.1, hkold.2.1, hkold.2.2.1, hkold.2.2.2.1, hkold.2.2.2.2.1, hkold.2.2.2.2.2.1,
      hze.1, hze.2.1, hze.2.2, ?_, ?_, ?_, ?_⟩
    · intro hm
      rcases hkold.2.2.2.2.2.2.2.2.2.1 (ho9.1 hm) with h | h | ⟨_, hdiv, _⟩
      · rw [hs16] at h; omega
      · rw [hs16] at h; omega
      · right; left
        have hkk : k = k₀ := by dsimp [k₀, c] at hdiv ⊢; omega
        subst hkk
        have hi_eq : idx₀ = 0 := by dsimp [idx₀, c] at hdiv ⊢; omega
        rw [hi_eq] at hpx_eq
        dsimp only
        exact ⟨by omega, by omega, by omega⟩
    · intro hm
      rcases hkold.2.2.2.2.2.2.2.2.2.2.1 (ho10.1 hm) with h | h | ⟨_, hdiv, _⟩
      · rw [hs16] at h; omega
      · rw [hs16] at h; omega
      · right; left
        have hkk : k = k₀ := by dsimp [k₀, c] at hdiv ⊢; omega
        subst hkk
        have hi_eq : idx₀ = 2 := by dsimp [idx₀, c] at hdiv ⊢; omega
        rw [hi_eq] at hpx_eq
        dsimp only
        exact ⟨by omega, by omega, by omega⟩
    · intro hm
      rcases hkold.2.2.2.2.2.2.2.2.2.2.2.1 (ho11.1 hm) with h | h | ⟨_, hdiv, _⟩
      · rw [hs16] at h; omega
      · rw [hs16] at h; omega
      · right; left
        have hkk : k = k₀ := by dsimp [k₀, c] at hdiv ⊢; omega
        subst hkk
        have hi_eq : idx₀ = 4 := by dsimp [idx₀, c] at hdiv ⊢; omega
        rw [hi_eq] at hpx_eq
        dsimp only
        exact ⟨by omega, by omega, by omega⟩
    · have hkrest := hkold.2.2.2.2.2.2.2.2.2.2.2.2
      simp only [show ¬((15 : ℕ) = 4 ∧ 16 + 96 * k + 11 ≤ s.px ∧ s.px ≤ 16 + 96 * k + 16) by omega,
        show ¬((15 : ℕ) = 12 ∧ 16 + 96 * k + 76 ≤ s.px ∧ s.px ≤ 16 + 96 * k + 81) by omega,
        show ¬(s.py = 4 ∧ 16 + 96 * k + 11 ≤ s.px ∧ s.px ≤ 16 + 96 * k + 16) by omega,
        show ¬(s.py = 12 ∧ 16 + 96 * k + 76 ≤ s.px ∧ s.px ≤ 16 + 96 * k + 81) by omega,
        ↓reduceIte] at hkrest ⊢
      simp only [GadIdleState_eq] at hkrest ⊢
      rw [ho0, ho1, ho3, ho4]
      exact hkrest
  · have hportOW : ∀ k < prob.system.gadgets.length, ∀ idx < 6,
        (evPortOW prob k idx ∈ evs' ↔ evPortOW prob k idx ∈ s.activeEvents) :=
      fun k _ idx _ => hevs_non _ fun k' hk' =>
        ⟨(evGad_ne_evPortOW prob hk' (by omega) k idx).symm,
         (evGad_ne_evPortOW prob hk' (by omega) k idx).symm,
         (evGad_ne_evPortOW prob hk' (by omega) k idx).symm⟩
    have hxlt := (grid_blocking_bounds game prob s.activeEvents hopen).1
    have h15lt : 15 < 16 * (maxVertexBound prob + 1) := by
      have := lt_maxVertexBound_start prob; omega
    refine ⟨hloc.1, by dsimp only; omega, hxlt, h15lt, ?_, ?_⟩
    · intro k hk idx hi
      have hpow := hloc.2.2.2.2.1 k hk idx hi
      rw [hportOW k hk idx hi]
      refine ⟨fun hd hcond => ?_, fun hf hm => ?_⟩
      · rcases hcond with ⟨_, hr0⟩ | hg
        · have hkk : k = k₀ := by
            dsimp only at hr0
            rcases hr0 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h with h | ⟨h1, _⟩ <;> omega
          subst hkk
          have hii : idx = idx₀ := by
            dsimp only at hr0
            rcases hr0 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h with h | ⟨h1, _⟩ <;> omega
          subst hii
          exact hdown_s hd
        · exfalso; have := hg.1; dsimp only at this; omega
      · rcases hpow.2 hf hm with ⟨hlt, _⟩ | ⟨_, hdiv, _⟩
        · exfalso; omega
        · left
          refine ⟨by dsimp only; omega, ?_⟩
          have hkk : k = k₀ := by dsimp only [k₀, c]; omega
          subst hkk
          have hii : idx = idx₀ := by dsimp only [idx₀, c]; omega
          subst hii
          right; right; right
          dsimp only [k₀, idx₀, c] at hpx_eq ⊢
          omega
    · simp only [show (15 : ℕ) < 16 by omega, ↓reduceIte]
      refine ⟨hcol.1, hcol.2, ?_⟩
      rw [hgx_eq]
      dsimp only [tgt₀, g₀, k₀, c] at hv_eq
      rcases (by omega : idx₀ = 0 ∨ idx₀ = 1 ∨ idx₀ = 2 ∨ idx₀ = 3 ∨ idx₀ = 4 ∨ idx₀ = 5) with
        hi0 | hi0 | hi0 | hi0 | hi0 | hi0 <;> rw [hi0] at hv_eq ⊢
      · left; exact ⟨⟨rfl, by omega⟩, hv_eq⟩
      · right; right; right; left; exact ⟨Or.inr ⟨by omega, rfl⟩, hv_eq⟩
      · right; right; right; right; left; exact ⟨by omega, rfl, hv_eq⟩
      · right; right; right; right; right; right; left; exact ⟨Or.inr ⟨by omega, rfl⟩, hv_eq⟩
      · right; right; right; right; right; right; right; left
        exact ⟨Or.inl ⟨by omega, rfl⟩, hv_eq, fun h => by omega⟩
      · right; right; right; right; right; right; right; right; right
        exact ⟨Or.inr ⟨by omega, rfl⟩, hv_eq⟩

/-! ### Grid Cell Transition Helpers (`16 ≤ ny`) -/

theorem grid_enter_cell_horiz (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (nx : ℕ)
    (hpy16 : 16 ≤ s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, s.py) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hdiff : nx / 16 ≠ s.px / 16) (hrow_eq : v = s.py / 16 - 1)
    (hbd_x : (nx / 16 = 0 → 8 ≤ nx % 16) ∧
      (nx / 16 = nsmbColsMax prob → nx % 16 ≤ 8) ∧
      (1 ≤ nx / 16 ∧ nx / 16 ≤ 6 * prob.system.gadgets.length + prob.system.edges.length →
        nx % 16 = 0 ∨ nx % 16 = 15)) :
    let evs' := syncZones (compileToNsmb game prob).zones s.goombas
      (applyCtrls (compileToNsmb game prob) true nx s.py s.activeEvents)
    let c := nx / 16
    let r := s.py / 16
    let lx := nx % 16
    let ly := s.py % 16
    let v_row := r - 1
    let K := prob.system.gadgets.length
    if c = 0 then (8 ≤ lx ∧ ly = 8 ∧ v = v_row)
    else if c = nsmbColsMax prob then (lx ≤ 8 ∧ ly = 8 ∧ v = v_row)
    else if 1 ≤ c ∧ c ≤ 6 * K then
      let k := (c - 1) / 6
      let idx := (c - 1) % 6
      let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
      if tgt < v_row then (ly = 8 ∧ v = v_row)
      else if v_row = tgt then
        v = tgt ∧
        (ly = 8 ∨ (lx = 8 ∧ ly ≤ 7 ∧ (ly = 6 → evPortOW prob k idx ∈ evs')))
      else
        ((idx = 0 → evGad k 9 ∈ evs' → v = tgt) ∧
          (idx = 2 → evGad k 10 ∈ evs' → v = tgt) ∧
          (idx = 4 → evGad k 11 ∈ evs' → v = tgt) ∧
          (nsmbIdxIsDown idx = false → evPortOW prob k idx ∈ evs' → v = tgt)) ∧
        (((ly = 8 ∧ (lx = 0 ∨ lx = 15)) ∧ v = v_row) ∨
        (((ly = 8 ∧ 1 ≤ lx ∧ lx ≤ 14) ∨ (lx = 8 ∧ 3 ≤ ly ∧ ly ≤ 12)) ∧
          evXover prob c r ∉ evs' ∧ v = v_row) ∨
        ((lx = 8 ∧ (ly = 0 ∨ ly = 15)) ∧ v = tgt) ∨
        (((lx = 8 ∧ 1 ≤ ly ∧ ly ≤ 14) ∨ (ly = 8 ∧ 3 ≤ lx ∧ lx ≤ 12)) ∧
          evXover prob c r ∈ evs' ∧ v = tgt))
    else
      let m := c - (1 + 6 * K)
      let e := prob.system.edges[m]?.getD (0, 0)
      let lo := min e.1 e.2
      let hi := max e.1 e.2
      if lo < hi then
        if v_row = lo then (ly = 8 ∨ (lx = 8 ∧ 9 ≤ ly)) ∧ v = lo
        else if lo < v_row ∧ v_row < hi then
          ((ly = 8 ∧ (lx = 0 ∨ lx = 15)) ∧ v = v_row) ∨
          (((ly = 8 ∧ 1 ≤ lx ∧ lx ≤ 14) ∨ (lx = 8 ∧ 3 ≤ ly ∧ ly ≤ 12)) ∧
            evXover prob c r ∉ evs' ∧ v = v_row) ∨
          ((lx = 8 ∧ (ly = 0 ∨ ly = 15)) ∧ v = lo) ∨
          (((lx = 8 ∧ 1 ≤ ly ∧ ly ≤ 14) ∨ (ly = 8 ∧ 3 ≤ lx ∧ lx ≤ 12)) ∧
            evXover prob c r ∈ evs' ∧ v = lo)
        else if v_row = hi then (ly = 8 ∧ v = hi) ∨ (lx = 8 ∧ ly ≤ 7 ∧ v = lo)
        else (ly = 8 ∧ v = v_row)
      else (ly = 8 ∧ v = v_row) := by
  have hxbd := (grid_blocking_bounds game prob s.activeEvents hopen).1
  have hc_le : nx / 16 ≤ nsmbColsMax prob := by
    have : nx < 16 * (nsmbColsMax prob + 1) := hxbd; omega
  have hly8 : s.py % 16 = 8 := by
    by_contra hne
    refine grid_tile_solid_absurd game prob s.activeEvents (x := nx) (y := s.py) ?_ hopen
    simp only [nsmbTileAt_eq]
    have hr0 : s.py / 16 ≠ 0 := by omega
    simp only [hr0, ↓reduceIte]
    by_cases hc0 : nx / 16 = 0
    · simp only [hc0, ↓reduceIte]
      split_ifs with h <;> first | exact absurd h.2 hne | rfl
    · simp only [hc0, ↓reduceIte]
      by_cases hcC : nx / 16 = nsmbColsMax prob
      · simp only [hcC, ↓reduceIte]
        split_ifs with h <;> first | exact absurd h.2 hne | rfl
      · simp only [hcC, ↓reduceIte]
        by_cases hc1 : 1 ≤ nx / 16 ∧ nx / 16 ≤ 6 * prob.system.gadgets.length
        · simp only [hc1.1, hc1.2, and_self, ↓reduceIte]
          have hlx' := hbd_x.2.2 (by simp only [nsmbColsMax_eq] at *; omega)
          by_cases hlt : s.py / 16 - 1 <
              (prob.system.gadgets[(nx / 16 - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
                (nsmbPortOfIdx ((nx / 16 - 1) % 6))
          · simp only [hlt, ↓reduceIte]
            simp only [nsmbXoverTile_eq]
            rcases hlx' with hl | hl <;> simp [hl, hne]
          · simp only [hlt, ↓reduceIte]
            by_cases heq : s.py / 16 - 1 =
                (prob.system.gadgets[(nx / 16 - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
                  (nsmbPortOfIdx ((nx / 16 - 1) % 6))
            · simp only [heq, hne, ↓reduceIte]
              by_cases h87 : nx % 16 = 8 ∧ s.py % 16 ≤ 7
              · exfalso; rcases hlx' with hl | hl <;> omega
              · simp only [h87, ↓reduceIte]
            · simp only [heq, hne, ↓reduceIte]
        · simp only [hc1, ↓reduceIte]
          by_cases hc2 : 6 * prob.system.gadgets.length + 1 ≤ nx / 16 ∧
              nx / 16 ≤ 6 * prob.system.gadgets.length + prob.system.edges.length
          · simp only [hc2.1, hc2.2, and_self, ↓reduceIte]
            have hlx' := hbd_x.2.2 ⟨by omega, hc2.2⟩
            by_cases hloh :
                min (prob.system.edges[nx / 16 - (1 + 6 * prob.system.gadgets.length)]?.getD
                    (0, 0)).1
                  (prob.system.edges[nx / 16 - (1 + 6 * prob.system.gadgets.length)]?.getD
                    (0, 0)).2 <
                max (prob.system.edges[nx / 16 - (1 + 6 * prob.system.gadgets.length)]?.getD
                    (0, 0)).1
                  (prob.system.edges[nx / 16 - (1 + 6 * prob.system.gadgets.length)]?.getD
                    (0, 0)).2
            · simp only [hloh, ↓reduceIte]
              by_cases hal : s.py / 16 - 1 =
                  min (prob.system.edges[nx / 16 - (1 + 6 * prob.system.gadgets.length)]?.getD
                      (0, 0)).1
                    (prob.system.edges[nx / 16 - (1 + 6 * prob.system.gadgets.length)]?.getD
                      (0, 0)).2
              · simp only [hal, hne, ↓reduceIte]
                split_ifs with h89 <;> [exact absurd h89.1 (by omega); rfl]
              · simp only [hal, ↓reduceIte]
                by_cases hamid :
                    min (prob.system.edges[nx / 16 - (1 + 6 * prob.system.gadgets.length)]?.getD
                        (0, 0)).1
                      (prob.system.edges[nx / 16 - (1 + 6 * prob.system.gadgets.length)]?.getD
                        (0, 0)).2 < s.py / 16 - 1 ∧
                    s.py / 16 - 1 <
                    max (prob.system.edges[nx / 16 - (1 + 6 * prob.system.gadgets.length)]?.getD
                        (0, 0)).1
                      (prob.system.edges[nx / 16 - (1 + 6 * prob.system.gadgets.length)]?.getD
                        (0, 0)).2
                · simp only [hamid]
                  simp only [nsmbXoverTile_eq]
                  rcases hlx' with hl | hl <;> simp [hl, hne]
                · simp only [hamid, ↓reduceIte]
                  by_cases hahi : s.py / 16 - 1 =
                      max (prob.system.edges[nx / 16 - (1 + 6 * prob.system.gadgets.length)]?.getD
                          (0, 0)).1
                        (prob.system.edges[nx / 16 - (1 + 6 * prob.system.gadgets.length)]?.getD
                          (0, 0)).2
                  · simp only [hahi, hne, ↓reduceIte]
                    split_ifs with h87 <;> [exact absurd h87.1 (by omega); rfl]
                  · simp only [hahi, hne, ↓reduceIte]
            · simp only [hloh, hne, ↓reduceIte]
          · simp only [hc2, ↓reduceIte]
  dsimp only
  by_cases hc0 : nx / 16 = 0
  · simp only [hc0, ↓reduceIte]; exact ⟨hbd_x.1 hc0, hly8, hrow_eq⟩
  · simp only [hc0, ↓reduceIte]
    by_cases hcC : nx / 16 = nsmbColsMax prob
    · simp only [hcC, ↓reduceIte]; exact ⟨hbd_x.2.1 hcC, hly8, hrow_eq⟩
    · simp only [hcC, ↓reduceIte]
      by_cases hc1 : 1 ≤ nx / 16 ∧ nx / 16 ≤ 6 * prob.system.gadgets.length
      · simp only [hc1.1, hc1.2, and_self, ↓reduceIte]
        split_ifs with hlt heq
        · exact ⟨hly8, hrow_eq⟩
        · exact ⟨hrow_eq.trans heq, Or.inl hly8⟩
        · refine ⟨⟨?_, ?_, ?_, ?_⟩, Or.inl ⟨⟨hly8, hbd_x.2.2 (by omega)⟩, hrow_eq⟩⟩
          · intro hi0 hm
            exfalso
            have hk := (by omega : (nx / 16 - 1) / 6 < prob.system.gadgets.length)
            have hm0 := (grid_evs_nonGad_iff game prob s.goombas nx s.py hpy16 s.activeEvents hk
              (by omega) (by omega) (by omega) (by omega)).1 hm
            rcases (hgad.2.2 _ hk).2.2.2.2.2.2.2.2.2.1 hm0 with h | h | ⟨_, hdiv, _⟩
            · omega
            · omega
            · apply hdiff; rw [hdiv]; omega
          · intro hi2 hm
            exfalso
            have hk := (by omega : (nx / 16 - 1) / 6 < prob.system.gadgets.length)
            have hm0 := (grid_evs_nonGad_iff game prob s.goombas nx s.py hpy16 s.activeEvents hk
              (by omega) (by omega) (by omega) (by omega)).1 hm
            rcases (hgad.2.2 _ hk).2.2.2.2.2.2.2.2.2.2.1 hm0 with h | h | ⟨_, hdiv, _⟩
            · omega
            · omega
            · apply hdiff; rw [hdiv]; omega
          · intro hi4 hm
            exfalso
            have hk := (by omega : (nx / 16 - 1) / 6 < prob.system.gadgets.length)
            have hm0 := (grid_evs_nonGad_iff game prob s.goombas nx s.py hpy16 s.activeEvents hk
              (by omega) (by omega) (by omega) (by omega)).1 hm
            rcases (hgad.2.2 _ hk).2.2.2.2.2.2.2.2.2.2.2.1 hm0 with h | h | ⟨_, hdiv, _⟩
            · omega
            · omega
            · apply hdiff; rw [hdiv]; omega
          · intro hf hm
            exfalso
            have hk : (nx / 16 - 1) / 6 < prob.system.gadgets.length := by omega
            have hi : (nx / 16 - 1) % 6 < 6 := Nat.mod_lt _ (by omega)
            rw [grid_evs_evPortOW_iff game prob s.goombas nx s.py hpy16 s.activeEvents hk hi] at hm
            have hnt : ¬(nx = 16 * (1 + 6 * ((nx / 16 - 1) / 6) + (nx / 16 - 1) % 6) + 8 ∧
                s.py = 16 * ((prob.system.gadgets[(nx / 16 - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
                  (nsmbPortOfIdx ((nx / 16 - 1) % 6)) + 1) + 5) := by
              intro ⟨hx, _⟩; rcases hbd_x.2.2 (by omega) with h | h <;> omega
            have hnt7 : ¬(nx = 16 * (1 + 6 * ((nx / 16 - 1) / 6) + (nx / 16 - 1) % 6) + 8 ∧
                s.py = 16 * ((prob.system.gadgets[(nx / 16 - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
                  (nsmbPortOfIdx ((nx / 16 - 1) % 6)) + 1) + 7) := by
              intro ⟨hx, _⟩; rcases hbd_x.2.2 (by omega) with h | h <;> omega
            simp only [hnt, hnt7, ↓reduceIte] at hm
            rcases (hloc.2.2.2.2.1 _ hk _ hi).2 hf hm with ⟨hlt, _⟩ | ⟨_, hdiv, _⟩
            · omega
            · apply hdiff; rw [hdiv]; omega
      · simp only [hc1, ↓reduceIte]
        have hc2 : 6 * prob.system.gadgets.length + 1 ≤ nx / 16 ∧
            nx / 16 ≤ 6 * prob.system.gadgets.length + prob.system.edges.length := by
          simp only [nsmbColsMax_eq] at *; omega
        split_ifs with hloh hal hamid hahi
        · exact ⟨Or.inl hly8, hrow_eq.trans hal⟩
        · exact Or.inl ⟨⟨hly8, hbd_x.2.2 ⟨by omega, hc2.2⟩⟩, hrow_eq⟩
        · exact Or.inl ⟨hly8, hrow_eq.trans hahi⟩
        · exact ⟨hly8, hrow_eq⟩
        · exact ⟨hly8, hrow_eq⟩

theorem grid_horiz_exit_step (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (nx : ℕ)
    (hpy16 : 16 ≤ s.py) (hadj : (nx, s.py) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, s.py) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
    (hdiff : nx / 16 ≠ s.px / 16) (hrow_eq : v = s.py / 16 - 1) :
    let evs' := syncZones (compileToNsmb game prob).zones s.goombas
      (applyCtrls (compileToNsmb game prob) true nx s.py s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk nx s.py s.goombas evs') := by
  have hpx0 : s.px > 0 := by
    by_contra h0
    have hadj0 := hadj
    simp only [playerAdj_eq, h0, show s.py > 0 by omega, ↓reduceIte,
      List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hadj0
    rcases hadj0 with heq | heq | heq <;> obtain ⟨hx, _⟩ := Prod.mk.inj heq <;> omega
  have hadj' := hadj
  simp only [playerAdj_eq, hpx0, show s.py > 0 by omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  have hbd_x : (nx / 16 = 0 → 8 ≤ nx % 16) ∧
      (nx / 16 = nsmbColsMax prob → nx % 16 ≤ 8) ∧
      (1 ≤ nx / 16 ∧ nx / 16 ≤ 6 * prob.system.gadgets.length + prob.system.edges.length →
        nx % 16 = 0 ∨ nx % 16 = 15) := by
    have hpx_bd := hloc.2.2.1
    rcases hadj' with heq | heq | heq | heq <;> obtain ⟨hx, _⟩ := Prod.mk.inj heq
    · subst hx
      have hm : (s.px + 1) % 16 = 0 := by omega
      exact ⟨fun h0 => by exfalso; omega, fun _ => by omega, fun _ => Or.inl hm⟩
    · exact absurd hx.symm (by omega)
    · subst hx
      have hm : (s.px - 1) % 16 = 15 := by omega
      have hlt : (s.px - 1) / 16 < s.px / 16 := by omega
      have hle : s.px / 16 ≤ nsmbColsMax prob := by omega
      refine ⟨fun _ => by omega, fun hC => by exfalso; omega, fun _ => Or.inr hm⟩
    · exact absurd hx.symm (by omega)
  refine grid_step_common game prob qs v v s nx s.py hpy16 hpy16 hloc.1 hadj hopen hgad hloc hr ?_
  exact grid_enter_cell_horiz game prob qs v s nx hpy16 hopen hgad hloc hdiff hrow_eq hbd_x

end NsmbSoundnessPlayerGridBase

end Papers.arxiv_2405_10546
