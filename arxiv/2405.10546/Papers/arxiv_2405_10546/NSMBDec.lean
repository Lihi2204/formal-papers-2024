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

public import Papers.arxiv_2405_10546.NSMBInc

/-!
# New Super Mario Bros. Series `DecNZ` Chamber Traversal (Section 3)

This module proves completeness of the decrement sub-chamber (`nsmb_traverseDecNZ`, `delta = 1` or
`2`) in the NSMB construction.
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbDec

theorem nsmb_traverseDecNZ (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (k delta : ℕ) (hk : k < prob.system.gadgets.length)
    (hdelta : delta = 1 ∨ delta = 2) (hle : delta ≤ qs[k]?.getD 0)
    (hpx : s.px = 16 + 96 * k + 72) (hpy : s.py = 12)
    (hg : GoodGoombas prob qs s) (hev : GoodEvs prob qs s.activeEvents) :
    ∃ s' : NsmbState,
      NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = 16 + 96 * k + 88 ∧ s'.py = 12 ∧
      GoodGoombas prob (qs.set k (qs[k]?.getD 0 - delta)) s' ∧
      GoodEvs prob (qs.set k (qs[k]?.getD 0 - delta)) s'.activeEvents := by
  have hoG : OtherGoodGoombas prob qs k s.goombas := goodGoombas_to_other k hg
  have hoE : OtherGoodEvs prob qs k s.activeEvents := goodEvs_to_other k hev
  have hfreeP12 : ∀ gx : ℕ, (16 + 96 * k + gx, 12) ∉ s.goombas := fun gx =>
    not_mem_goombas_of_y_pos hg (by omega)
  have hqpos : 0 < qs[k]?.getD 0 := by rcases hdelta with rfl | rfl <;> omega
  have hk6_0 : evGad k 6 ∈ s.activeEvents := (hev k hk).2.2.2.2.2.2.2 hqpos
  -- Step 1: 72 -> 73 (openWhenTrue 6, no ctrl)
  have ho1 : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
      (16 + 96 * k + 73, 12) = false :=
    nsmbTileBlocking_gad_ev game prob s.activeEvents k 73 12 (evGad k 6) false hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [hk6_0])
  obtain ⟨hr1, hx1, hy1, hg1, hk1⟩ := gad_stepPlayer_noCtrl game prob k hk s 73 12 (by omega)
    (by omega) (by rw [hpx, hpy]; exact mem_playerAdj_right _ _) ho1 (hfreeP12 73)
    (fun c hc _ hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hcx <;> omega)
  let s1 := stepPlayerState (compileToNsmb game prob) s (16 + 96 * k + 73, 12)
  have hoE1 : OtherGoodEvs prob qs k s1.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 73 12 (by omega)
      (by omega) s.goombas hoG s.activeEvents hoE
  -- Step 2: 73 -> 74 (sets 11 := true)
  have ho2 : nsmbTileBlocking (compileToNsmb game prob) s1.activeEvents
      (16 + 96 * k + 74, 12) = false :=
    nsmbTileBlocking_gad_air game prob _ k 74 12 hk (by omega) (by omega)
      (nsmbGadTile_dec_y12_air k 74 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))
  have hr2 := nsmbReaches_player (compileToNsmb game prob) s1 (16 + 96 * k + 74, 12)
    (by rw [hx1, hy1]; exact mem_playerAdj_right _ _) ho2 (by rw [hg1]; exact hfreeP12 74)
  let s2 := stepPlayerState (compileToNsmb game prob) s1 (16 + 96 * k + 74, 12)
  have hg2 : s2.goombas = s.goombas := hg1
  have h2_ctrl : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k slot ∈ s2.activeEvents ↔
        if slot = 11 then True else evGad k slot ∈ s1.activeEvents) := by
    intro slot hslot h6 h7 h8
    simp only [s2, stepPlayerState_eq]
    rw [(syncZones_gad_self game prob k hk s1.goombas _).1 slot hslot h6 h7 h8]
    simpa using applyCtrls_gad_match_simple game prob k hk
      ⟨16 + 96 * k + 74, 12, evGad k 11, true, true, false⟩ (by simp [nsmbGadLocCtrls_eq])
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) 11 (by omega) rfl
      (Or.inl ⟨by omega, by omega, by omega, by omega⟩) s1.activeEvents slot hslot
  have hoE2 : OtherGoodEvs prob qs k s2.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 74 12 (by omega)
      (by omega) s1.goombas (by rw [hg1]; exact hoG) s1.activeEvents hoE1
  have hk11_2 : evGad k 11 ∈ s2.activeEvents := by
    rw [h2_ctrl 11 (by omega) (by omega) (by omega) (by omega)]; simp
  -- Step 3: 74 -> 75 (openWhenTrue 11, no ctrl)
  have ho3 : nsmbTileBlocking (compileToNsmb game prob) s2.activeEvents
      (16 + 96 * k + 75, 12) = false :=
    nsmbTileBlocking_gad_ev game prob s2.activeEvents k 75 12 (evGad k 11) false hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [hk11_2])
  obtain ⟨hr3, hx3, hy3, hg3, hk3⟩ := gad_stepPlayer_noCtrl game prob k hk s2 75 12 (by omega)
    (by omega) (by simp only [s2, stepPlayerState_eq]; exact mem_playerAdj_right _ _) ho3
    (by rw [hg2]; exact hfreeP12 75) (fun c hc _ hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hcx <;> omega)
  let s3 := stepPlayerState (compileToNsmb game prob) s2 (16 + 96 * k + 75, 12)
  have hg3' : s3.goombas = s.goombas := hg3.trans hg2
  have hoE3 : OtherGoodEvs prob qs k s3.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 75 12 (by omega)
      (by omega) s2.goombas (by rw [hg2]; exact hoG) s2.activeEvents hoE2
  -- Step 4: 75 -> 76 (sets 11 := false)
  have ho4 : nsmbTileBlocking (compileToNsmb game prob) s3.activeEvents
      (16 + 96 * k + 76, 12) = false :=
    nsmbTileBlocking_gad_air game prob _ k 76 12 hk (by omega) (by omega)
      (nsmbGadTile_dec_y12_air k 76 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))
  have hr4 := nsmbReaches_player (compileToNsmb game prob) s3 (16 + 96 * k + 76, 12)
    (by rw [hx3, hy3]; exact mem_playerAdj_right _ _) ho4 (by rw [hg3']; exact hfreeP12 76)
  let s4 := stepPlayerState (compileToNsmb game prob) s3 (16 + 96 * k + 76, 12)
  have hg4 : s4.goombas = s.goombas := hg3'
  have h4_ctrl : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k slot ∈ s4.activeEvents ↔
        if slot = 11 then False else evGad k slot ∈ s3.activeEvents) := by
    intro slot hslot h6 h7 h8
    simp only [s4, stepPlayerState_eq]
    rw [(syncZones_gad_self game prob k hk s3.goombas _).1 slot hslot h6 h7 h8]
    simpa using applyCtrls_gad_match_simple game prob k hk
      ⟨16 + 96 * k + 76, 12, evGad k 11, false, true, false⟩ (by simp [nsmbGadLocCtrls_eq])
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) 11 (by omega) rfl
      (Or.inr rfl) s3.activeEvents slot hslot
  have hoE4 : OtherGoodEvs prob qs k s4.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 76 12 (by omega)
      (by omega) s3.goombas (by rw [hg3']; exact hoG) s3.activeEvents hoE3
  have hk3_4 : evGad k 3 ∉ s4.activeEvents := by
    rw [h4_ctrl 3 (by omega) (by omega) (by omega) (by omega),
      hk3 3 (by omega) (by omega) (by omega) (by omega),
      h2_ctrl 3 (by omega) (by omega) (by omega) (by omega),
      hk1 3 (by omega) (by omega) (by omega) (by omega)]
    exact (hev k hk).2.2.1
  -- Step 5: 76 -> 77 (sets 3 := true, 4 := true, 5 := false)
  have ho5 : nsmbTileBlocking (compileToNsmb game prob) s4.activeEvents
      (16 + 96 * k + 77, 12) = false :=
    nsmbTileBlocking_gad_air game prob _ k 77 12 hk (by omega) (by omega)
      (nsmbGadTile_dec_y12_air k 77 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))
  have hr5 := nsmbReaches_player (compileToNsmb game prob) s4 (16 + 96 * k + 77, 12)
    (by simp only [s4, stepPlayerState_eq]; exact mem_playerAdj_right _ _) ho5
    (by rw [hg4]; exact hfreeP12 77)
  let s5 := stepPlayerState (compileToNsmb game prob) s4 (16 + 96 * k + 77, 12)
  have hg5 : s5.goombas = s.goombas := hg4
  have h5_ctrl : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k slot ∈ s5.activeEvents ↔
        if slot = 3 then True else if slot = 4 then True else if slot = 5 then False
        else evGad k slot ∈ s4.activeEvents) := by
    intro slot hslot h6 h7 h8
    simp only [s5, stepPlayerState_eq]
    rw [(syncZones_gad_self game prob k hk s4.goombas _).1 slot hslot h6 h7 h8]
    exact applyCtrls_gad_match_3_true game prob k hk s4.activeEvents hk3_4 slot hslot
  have hoE5 : OtherGoodEvs prob qs k s5.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 77 12 (by omega)
      (by omega) s4.goombas (by rw [hg4]; exact hoG) s4.activeEvents hoE4
  have hk3_5 : evGad k 3 ∈ s5.activeEvents := by
    rw [h5_ctrl 3 (by omega) (by omega) (by omega) (by omega)]; simp
  have hk4_5 : evGad k 4 ∈ s5.activeEvents := by
    rw [h5_ctrl 4 (by omega) (by omega) (by omega) (by omega)]; simp
  -- Step 6: 77 -> 78 (openWhenTrue 3)
  have ho6 : nsmbTileBlocking (compileToNsmb game prob) s5.activeEvents
      (16 + 96 * k + 78, 12) = false :=
    nsmbTileBlocking_gad_ev game prob s5.activeEvents k 78 12 (evGad k 3) false hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [hk3_5])
  obtain ⟨hr6, hx6, hy6, hg6, hk6⟩ := gad_stepPlayer_noCtrl game prob k hk s5 78 12 (by omega)
    (by omega) (by simp only [s5, stepPlayerState_eq]; exact mem_playerAdj_right _ _) ho6
    (by rw [hg5]; exact hfreeP12 78) (fun c hc _ hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hcx <;> omega)
  let s6 := stepPlayerState (compileToNsmb game prob) s5 (16 + 96 * k + 78, 12)
  have hoE6 : OtherGoodEvs prob qs k s6.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 78 12 (by omega)
      (by omega) s5.goombas (by rw [hg5]; exact hoG) s5.activeEvents hoE5
  have hk4_6 : evGad k 4 ∈ s6.activeEvents := by
    rw [hk6 4 (by omega) (by omega) (by omega) (by omega)]; exact hk4_5
  -- Step 7: 78 -> 79 (sets 3 := false)
  have ho7 : nsmbTileBlocking (compileToNsmb game prob) s6.activeEvents
      (16 + 96 * k + 79, 12) = false :=
    nsmbTileBlocking_gad_air game prob _ k 79 12 hk (by omega) (by omega)
      (nsmbGadTile_dec_y12_air k 79 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))
  have hr7 := nsmbReaches_player (compileToNsmb game prob) s6 (16 + 96 * k + 79, 12)
    (by rw [hx6, hy6]; exact mem_playerAdj_right _ _) ho7 (by rw [hg6, hg5]; exact hfreeP12 79)
  let s7 := stepPlayerState (compileToNsmb game prob) s6 (16 + 96 * k + 79, 12)
  have hg7 : s7.goombas = s.goombas := hg6.trans hg5
  have h7_ctrl : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k slot ∈ s7.activeEvents ↔
        if slot = 3 then False else evGad k slot ∈ s6.activeEvents) := by
    intro slot hslot h6 h7 h8
    simp only [s7, stepPlayerState_eq]
    rw [(syncZones_gad_self game prob k hk s6.goombas _).1 slot hslot h6 h7 h8]
    simpa using applyCtrls_gad_match_simple game prob k hk
      ⟨16 + 96 * k + 79, 12, evGad k 3, false, true, false⟩ (by simp [nsmbGadLocCtrls_eq])
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) 3 (by omega) rfl
      (Or.inr rfl) s6.activeEvents slot hslot
  have hoE7 : OtherGoodEvs prob qs k s7.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 79 12 (by omega)
      (by omega) s6.goombas (by rw [hg6, hg5]; exact hoG) s6.activeEvents hoE6
  have hk3_7 : evGad k 3 ∉ s7.activeEvents := by
    rw [h7_ctrl 3 (by omega) (by omega) (by omega) (by omega)]; simp
  have hk4_7 : evGad k 4 ∈ s7.activeEvents := by
    rw [h7_ctrl 4 (by omega) (by omega) (by omega) (by omega)]; exact hk4_6
  -- Step 8: 79 -> 80 (openWhenFalse 3)
  have ho8 : nsmbTileBlocking (compileToNsmb game prob) s7.activeEvents
      (16 + 96 * k + 80, 12) = false :=
    nsmbTileBlocking_gad_ev game prob s7.activeEvents k 80 12 (evGad k 3) true hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [hk3_7])
  obtain ⟨hr8, hx8, hy8, hg8, hk8⟩ := gad_stepPlayer_noCtrl game prob k hk s7 80 12 (by omega)
    (by omega) (by simp only [s7, stepPlayerState_eq]; exact mem_playerAdj_right _ _) ho8
    (by rw [hg7]; exact hfreeP12 80) (fun c hc _ hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hcx <;> omega)
  let s8 := stepPlayerState (compileToNsmb game prob) s7 (16 + 96 * k + 80, 12)
  have hg8' : s8.goombas = s.goombas := hg8.trans hg7
  have hoE8 : OtherGoodEvs prob qs k s8.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 80 12 (by omega)
      (by omega) s7.goombas (by rw [hg7]; exact hoG) s7.activeEvents hoE7
  have hk3_8 : evGad k 3 ∉ s8.activeEvents := by
    rw [hk8 3 (by omega) (by omega) (by omega) (by omega)]; exact hk3_7
  have hk4_8 : evGad k 4 ∈ s8.activeEvents := by
    rw [hk8 4 (by omega) (by omega) (by omega) (by omega)]; exact hk4_7
  have hk0_8 : evGad k 0 ∉ s8.activeEvents := by
    rw [hk8 0 (by omega) (by omega) (by omega) (by omega),
      h7_ctrl 0 (by omega) (by omega) (by omega) (by omega),
      hk6 0 (by omega) (by omega) (by omega) (by omega),
      h5_ctrl 0 (by omega) (by omega) (by omega) (by omega),
      h4_ctrl 0 (by omega) (by omega) (by omega) (by omega),
      hk3 0 (by omega) (by omega) (by omega) (by omega),
      h2_ctrl 0 (by omega) (by omega) (by omega) (by omega),
      hk1 0 (by omega) (by omega) (by omega) (by omega)]
    exact (hev k hk).1
  have hk1_8 : evGad k 1 ∉ s8.activeEvents := by
    rw [hk8 1 (by omega) (by omega) (by omega) (by omega),
      h7_ctrl 1 (by omega) (by omega) (by omega) (by omega),
      hk6 1 (by omega) (by omega) (by omega) (by omega),
      h5_ctrl 1 (by omega) (by omega) (by omega) (by omega),
      h4_ctrl 1 (by omega) (by omega) (by omega) (by omega),
      hk3 1 (by omega) (by omega) (by omega) (by omega),
      h2_ctrl 1 (by omega) (by omega) (by omega) (by omega),
      hk1 1 (by omega) (by omega) (by omega) (by omega)]
    exact (hev k hk).2.1
  have hk5_8 : evGad k 5 ∉ s8.activeEvents := by
    rw [hk8 5 (by omega) (by omega) (by omega) (by omega),
      h7_ctrl 5 (by omega) (by omega) (by omega) (by omega),
      hk6 5 (by omega) (by omega) (by omega) (by omega),
      h5_ctrl 5 (by omega) (by omega) (by omega) (by omega)]
    simp
  have hr_to_8 : NsmbReaches (compileToNsmb game prob) s s8 :=
    nsmbReaches_trans hr1 (nsmbReaches_trans hr2 (nsmbReaches_trans hr3 (nsmbReaches_trans hr4
      (nsmbReaches_trans hr5 (nsmbReaches_trans hr6 (nsmbReaches_trans hr7 hr8))))))
  -- Enemy sequence removes delta Goombas from (x0 + 4, 0) via (5, 0) -> (6, 0) -> (7, 0)
  have hen : ∃ s9 : NsmbState,
      NsmbReaches (compileToNsmb game prob) s8 s9 ∧
      s9.px = 16 + 96 * k + 80 ∧ s9.py = 12 ∧
      GoodGoombas prob (qs.set k (qs[k]?.getD 0 - delta)) s9 ∧
      GoodEvs prob (qs.set k (qs[k]?.getD 0 - delta)) s9.activeEvents := by
    have h40_pos : 0 < s8.goombas.count (16 + 96 * k + 4, 0) := by
      rw [hg8', hg.2.1 k hk]; exact hqpos
    obtain ⟨i1, hi1, hgi1⟩ := List.mem_iff_getElem.1 (List.count_pos_iff.1 h40_pos)
    have h50_not_s : (16 + 96 * k + 5, 0) ∉ s8.goombas := by
      intro hm; rw [hg8'] at hm
      rcases hg.2.2 _ hm with ⟨k', _, heq⟩
      have h1 := (Prod.mk.inj heq).1; omega
    have h60_not_s : (16 + 96 * k + 6, 0) ∉ s8.goombas := by
      intro hm; rw [hg8'] at hm
      rcases hg.2.2 _ hm with ⟨k', _, heq⟩
      have h1 := (Prod.mk.inj heq).1; omega
    have h70_not_s : (16 + 96 * k + 7, 0) ∉ s8.goombas := by
      intro hm; rw [hg8'] at hm
      rcases hg.2.2 _ hm with ⟨k', _, heq⟩
      have h1 := (Prod.mk.inj heq).1; omega
    have hoG8 : OtherGoodGoombas prob qs k s8.goombas := by rw [hg8']; exact hoG
    -- Step E1: Move G1 (idx i1) from (4,0) -> (5,0) (openWhenTrue 4, no ctrl)
    have hrE1 := nsmbReaches_enemy (compileToNsmb game prob) s8 i1
      (16 + 96 * k + 5) 0 false hi1
      (by rw [hgi1]; simp [enemyAdj_eq])
      (nsmbTileBlocking_gad_ev game prob s8.activeEvents k 5 0 (evGad k 4) false hk
        (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [hk4_8]))
      (by simp only [s8, s7, stepPlayerState_eq]; intro h; have := (Prod.mk.inj h).2; omega)
      (gad_spawner_false game prob k 5 0 hk (by omega) (Or.inl (by omega)))
      (Or.inr h50_not_s)
    have hd1 : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 5) 0 = false :=
      not_enemyDespawnsAt_gad_ne game prob k 5 0 hk (by omega) (by omega) (Or.inl (by omega))
    let gs1 := s8.goombas.set i1 (16 + 96 * k + 5, 0)
    let sE1 : NsmbState := {
      px := s8.px, py := s8.py, goombas := gs1,
      activeEvents := syncZones (compileToNsmb game prob).zones gs1
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 5) 0 s8.activeEvents) }
    have hrE1' : NsmbReaches (compileToNsmb game prob) s8 sE1 := by
      simpa [sE1, gs1, hd1] using hrE1
    have hoG_E1 : OtherGoodGoombas prob qs k gs1 := by
      refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
      · dsimp [gs1]
        rw [count_set_eq_of_ne _ i1 _ _ hi1
          (by rw [hgi1]; intro h; have := (Prod.mk.inj h).1; omega)
          (by intro h; have := (Prod.mk.inj h).1; omega), hg8']
        exact hoG.2.1 k' hk' hne
      · rcases List.mem_or_eq_of_mem_set hp with h | rfl
        · rw [hg8'] at h; exact hoG.2.2 p h
        · exact Or.inr ⟨by omega, by omega, by omega⟩
    have hoE_E1 : OtherGoodEvs prob qs k sE1.activeEvents :=
      gad_enemy_step_otherEv game prob qs k 5 0 hk (by omega) (by omega) gs1 hoG_E1
        s8.activeEvents hoE8
    have hev_E1 : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
        (evGad k slot ∈ sE1.activeEvents ↔ evGad k slot ∈ s8.activeEvents) := by
      intro slot hslot h6 h7 h8
      dsimp [sE1]
      rw [(syncZones_gad_self game prob k hk gs1 _).1 slot hslot h6 h7 h8]
      exact applyCtrls_gad_none_on_k game prob false (16 + 96 * k + 5) 0 k hk
        (by omega) (by omega) (by omega) (fun c hc _ hcx _ => by
          simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp only at hcx <;> omega) s8.activeEvents slot hslot
    have hi1_1 : i1 < gs1.length := by simp [gs1, hi1]
    have hgi1_1 : gs1[i1] = (16 + 96 * k + 5, 0) := by simp [gs1]
    -- Step E2: Move G1 (idx i1) from (5,0) -> (6,0) (.air, no ctrl)
    have hrE2 := nsmbReaches_enemy (compileToNsmb game prob) sE1 i1
      (16 + 96 * k + 6) 0 false hi1_1
      (by rw [hgi1_1]; simp [enemyAdj_eq])
      (nsmbTileBlocking_gad_air game prob sE1.activeEvents k 6 0 hk (by omega) (by omega)
        (by simp [nsmbGadTile_eq]))
      (by change _ ≠ (s8.px, s8.py); rw [hx8, hy8]; intro h; have := (Prod.mk.inj h).2; omega)
      (gad_spawner_false game prob k 6 0 hk (by omega) (Or.inl (by omega)))
      (Or.inr (fun hm => by
        rcases List.mem_or_eq_of_mem_set hm with h | h
        · exact h60_not_s h
        · have := (Prod.mk.inj h).1; omega))
    have hd2 : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 6) 0 = false :=
      not_enemyDespawnsAt_gad_ne game prob k 6 0 hk (by omega) (by omega) (Or.inl (by omega))
    let gs2 := gs1.set i1 (16 + 96 * k + 6, 0)
    have hgs2_eq : gs2 = s8.goombas.set i1 (16 + 96 * k + 6, 0) := by
      dsimp [gs2, gs1]; exact List.set_set _
    let sE2 : NsmbState := {
      px := sE1.px, py := sE1.py, goombas := gs2,
      activeEvents := syncZones (compileToNsmb game prob).zones gs2
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 6) 0 sE1.activeEvents) }
    have hrE2' : NsmbReaches (compileToNsmb game prob) sE1 sE2 := by
      simpa [sE2, sE1, gs2, hd2] using hrE2
    have hoG_E2 : OtherGoodGoombas prob qs k gs2 := by
      rw [hgs2_eq]
      refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
      · rw [count_set_eq_of_ne _ i1 _ _ hi1
          (by rw [hgi1]; intro h; have := (Prod.mk.inj h).1; omega)
          (by intro h; have := (Prod.mk.inj h).1; omega), hg8']
        exact hoG.2.1 k' hk' hne
      · rcases List.mem_or_eq_of_mem_set hp with h | rfl
        · rw [hg8'] at h; exact hoG.2.2 p h
        · exact Or.inr ⟨by omega, by omega, by omega⟩
    have hoE_E2 : OtherGoodEvs prob qs k sE2.activeEvents :=
      gad_enemy_step_otherEv game prob qs k 6 0 hk (by omega) (by omega) gs2 hoG_E2
        sE1.activeEvents hoE_E1
    have hev_E2 : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
        (evGad k slot ∈ sE2.activeEvents ↔ evGad k slot ∈ sE1.activeEvents) := by
      intro slot hslot h6 h7 h8
      dsimp [sE2]
      rw [(syncZones_gad_self game prob k hk gs2 _).1 slot hslot h6 h7 h8]
      exact applyCtrls_gad_none_on_k game prob false (16 + 96 * k + 6) 0 k hk
        (by omega) (by omega) (by omega) (fun c hc _ hcx _ => by
          simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp only at hcx <;> omega) sE1.activeEvents slot hslot
    have hi1_2 : i1 < gs2.length := by rw [hgs2_eq, List.length_set]; exact hi1
    have hgi1_2 : gs2[i1] = (16 + 96 * k + 6, 0) := by simp [hgs2_eq]
    rcases hdelta with rfl | rfl
    · -- delta = 1: move G1 (6,0) -> (7,0) (despawns, 5 := true, 4 := false)
      have hrE3 := nsmbReaches_enemy (compileToNsmb game prob) sE2 i1
        (16 + 96 * k + 7) 0 false hi1_2
        (by rw [hgi1_2]; simp [enemyAdj_eq])
        (nsmbTileBlocking_gad_air game prob sE2.activeEvents k 7 0 hk (by omega) (by omega)
          (by simp [nsmbGadTile_eq]))
        (by change _ ≠ (s8.px, s8.py); rw [hx8, hy8]; intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 7 0 hk (by omega) (Or.inl (by omega)))
        (Or.inr (fun hm => by
          dsimp [sE2] at hm; rw [hgs2_eq] at hm
          rcases List.mem_or_eq_of_mem_set hm with h | h
          · exact h70_not_s h
          · have := (Prod.mk.inj h).1; omega))
      have hd3 := enemyDespawnsAt_gad_70 game prob k hk
      let gs3 := removeAt gs2 i1
      have hgs3_eq : gs3 = removeAt s8.goombas i1 := by
        dsimp [gs3]; rw [hgs2_eq, removeAt_set_self s8.goombas i1 _ hi1]
      let sE3 : NsmbState := {
        px := sE2.px, py := sE2.py, goombas := gs3,
        activeEvents := syncZones (compileToNsmb game prob).zones gs3
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 7) 0 sE2.activeEvents) }
      have hrE3' : NsmbReaches (compileToNsmb game prob) sE2 sE3 := by
        simpa [sE3, sE2, gs3, hd3] using hrE3
      have hgE3 : GoodGoombas prob (qs.set k (qs[k]?.getD 0 - 1)) sE3 := by
        refine ⟨by simp [hg.1], fun k' hk' => ?_, fun p hp => ?_⟩
        · dsimp [sE3]; rw [hgs3_eq]
          by_cases hkk' : k' = k
          · subst hkk'
            have hkl : k' < qs.length := by rw [hg.1]; exact hk'
            have hkl' : k' < (qs.set k' (qs[k']?.getD 0 - 1)).length := by
              rw [List.length_set]; exact hkl
            rw [count_removeAt_eq _ i1 _ hi1 hgi1, hg8', hg.2.1 k' hk',
              List.getElem?_eq_getElem hkl', List.getElem_set_self, Option.getD_some]
          · have hk'l : k' < qs.length := by rw [hg.1]; exact hk'
            have hk'l' : k' < (qs.set k (qs[k]?.getD 0 - 1)).length := by
              rw [List.length_set]; exact hk'l
            rw [count_removeAt_ne _ i1 _ hi1
              (by rw [hgi1]; intro h; have := (Prod.mk.inj h).1; omega),
              hg8', hg.2.1 k' hk', List.getElem?_eq_getElem hk'l',
              List.getElem_set_ne (fun h => hkk' h.symm), ← List.getElem?_eq_getElem hk'l]
        · dsimp [sE3] at hp; rw [hgs3_eq] at hp
          have hm := mem_of_mem_removeAt hp
          rw [hg8'] at hm; exact hg.2.2 p hm
      have hoG_E3 : OtherGoodGoombas prob qs k gs3 := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · have hk'l : k' < qs.length := by rw [hg.1]; exact hk'
          have hk'l' : k' < (qs.set k (qs[k]?.getD 0 - 1)).length := by
            rw [List.length_set]; exact hk'l
          have h := hgE3.2.1 k' hk'
          rw [List.getElem?_eq_getElem hk'l', List.getElem_set_ne (fun h => hne h.symm),
            ← List.getElem?_eq_getElem hk'l] at h
          exact h
        · rcases hgE3.2.2 p hp with ⟨k', hk', rfl⟩
          by_cases hkk' : k' = k
          · subst hkk'; exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact Or.inl ⟨k', hk', hkk', rfl⟩
      have hoE_E3 : OtherGoodEvs prob qs k sE3.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 7 0 hk (by omega) (by omega) gs3 hoG_E3
          sE2.activeEvents hoE_E2
      have h3_match : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE3.activeEvents ↔
            if slot = 5 then True
            else if slot = 4 then (evGad k 5 ∈ sE2.activeEvents ∧ evGad k 4 ∈ sE2.activeEvents)
            else evGad k slot ∈ sE2.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE3]
        rw [(syncZones_gad_self game prob k hk gs3 _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_match_5_true game prob k hk sE2.activeEvents slot hslot
      have hk5_E2 : evGad k 5 ∉ sE2.activeEvents := by
        rw [hev_E2 5 (by omega) (by omega) (by omega) (by omega),
          hev_E1 5 (by omega) (by omega) (by omega) (by omega)]
        exact hk5_8
      have hGoodEv3 : GoodEvs prob (qs.set k (qs[k]?.getD 0 - 1)) sE3.activeEvents := by
        apply otherGoodEvs_to_good k (qs[k]?.getD 0 - 1) hk hg.1 _ hoE_E3
        · rw [h3_match 0 (by omega) (by omega) (by omega) (by omega),
            hev_E2 0 (by omega) (by omega) (by omega) (by omega),
            hev_E1 0 (by omega) (by omega) (by omega) (by omega)]
          exact hk0_8
        · rw [h3_match 1 (by omega) (by omega) (by omega) (by omega),
            hev_E2 1 (by omega) (by omega) (by omega) (by omega),
            hev_E1 1 (by omega) (by omega) (by omega) (by omega)]
          exact hk1_8
        · rw [h3_match 3 (by omega) (by omega) (by omega) (by omega),
            hev_E2 3 (by omega) (by omega) (by omega) (by omega),
            hev_E1 3 (by omega) (by omega) (by omega) (by omega)]
          exact hk3_8
        · rw [h3_match 4 (by omega) (by omega) (by omega) (by omega)]; simp [hk5_E2]
        · dsimp [sE3]; rw [(syncZones_gad_self game prob k hk _ _).2.2.1]
          rintro (h | h | h) <;> rcases hgE3.2.2 _ h with ⟨k', _, heq⟩ <;>
            have h2 := (Prod.mk.inj heq).2 <;> omega
        · dsimp [sE3]; rw [(syncZones_gad_self game prob k hk _ _).2.2.2]
          rintro (h | h) <;> rcases hgE3.2.2 _ h with ⟨k', _, heq⟩ <;>
            have h1 := (Prod.mk.inj heq).1 <;> omega
        · dsimp [sE3]; rw [(syncZones_gad_self game prob k hk _ _).2.1]
          have hkl : k < qs.length := by rw [hg.1]; exact hk
          have hkl' : k < (qs.set k (qs[k]?.getD 0 - 1)).length := by
            rw [List.length_set]; exact hkl
          rw [List.count_pos_iff.symm, hgE3.2.1 k hk, List.getElem?_eq_getElem hkl',
            List.getElem_set_self]; simp
      exact ⟨sE3, nsmbReaches_trans hrE1' (nsmbReaches_trans hrE2' hrE3'),
        by dsimp [sE3, sE2, sE1]; exact hx8, by dsimp [sE3, sE2, sE1]; exact hy8, hgE3, hGoodEv3⟩
    · -- delta = 2: move G2 (4,0)->(5,0), G1 (6,0)->(7,0), G2 (5,0)->(6,0)->(7,0)
      have h40_pos2 : 0 < gs2.count (16 + 96 * k + 4, 0) := by
        rw [hgs2_eq, count_set_sub_one _ i1 _ _ hi1 hgi1
          (by intro h; have := (Prod.mk.inj h).1; omega), hg8', hg.2.1 k hk]
        omega
      obtain ⟨i2, hi2, hgi2⟩ := List.mem_iff_getElem.1 (List.count_pos_iff.1 h40_pos2)
      have hi2_ne_i1 : i2 ≠ i1 := by
        intro heq; subst heq; rw [hgi1_2] at hgi2
        have := (Prod.mk.inj hgi2).1; omega
      have hk4_E2 : evGad k 4 ∈ sE2.activeEvents := by
        rw [hev_E2 4 (by omega) (by omega) (by omega) (by omega),
          hev_E1 4 (by omega) (by omega) (by omega) (by omega)]
        exact hk4_8
      have h50_not_gs2 : (16 + 96 * k + 5, 0) ∉ gs2 := by
        rw [hgs2_eq]
        intro hm
        rcases List.mem_or_eq_of_mem_set hm with h | h
        · exact h50_not_s h
        · have := (Prod.mk.inj h).1; omega
      -- Step E3a: Move G2 (idx i2) from (4,0) -> (5,0)
      have hrE3a := nsmbReaches_enemy (compileToNsmb game prob) sE2 i2
        (16 + 96 * k + 5) 0 false hi2
        (by rw [hgi2]; simp [enemyAdj_eq])
        (nsmbTileBlocking_gad_ev game prob sE2.activeEvents k 5 0 (evGad k 4) false hk
          (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [hk4_E2]))
        (by change _ ≠ (s8.px, s8.py); rw [hx8, hy8]; intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 5 0 hk (by omega) (Or.inl (by omega)))
        (Or.inr h50_not_gs2)
      have hd3a : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 5) 0 = false :=
        not_enemyDespawnsAt_gad_ne game prob k 5 0 hk (by omega) (by omega) (Or.inl (by omega))
      let gs3a := gs2.set i2 (16 + 96 * k + 5, 0)
      let sE3a : NsmbState := {
        px := sE2.px, py := sE2.py, goombas := gs3a,
        activeEvents := syncZones (compileToNsmb game prob).zones gs3a
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 5) 0 sE2.activeEvents) }
      have hrE3a' : NsmbReaches (compileToNsmb game prob) sE2 sE3a := by
        simpa [sE3a, sE2, gs3a, hd3a] using hrE3a
      have hoG_E3a : OtherGoodGoombas prob qs k gs3a := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · dsimp [gs3a]
          rw [count_set_eq_of_ne _ i2 _ _ hi2
            (by rw [hgi2]; intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)]
          exact hoG_E2.2.1 k' hk' hne
        · rcases List.mem_or_eq_of_mem_set hp with h | rfl
          · exact hoG_E2.2.2 p h
          · exact Or.inr ⟨by omega, by omega, by omega⟩
      have hoE_E3a : OtherGoodEvs prob qs k sE3a.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 5 0 hk (by omega) (by omega) gs3a hoG_E3a
          sE2.activeEvents hoE_E2
      have hev_E3a : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE3a.activeEvents ↔ evGad k slot ∈ sE2.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE3a]
        rw [(syncZones_gad_self game prob k hk gs3a _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_none_on_k game prob false (16 + 96 * k + 5) 0 k hk
          (by omega) (by omega) (by omega) (fun c hc _ hcx _ => by
            simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcx <;> omega) sE2.activeEvents slot hslot
      have hi1_3a : i1 < gs3a.length := by simp [gs3a, hi1_2]
      have hgi1_3a : gs3a[i1] = (16 + 96 * k + 6, 0) := by
        dsimp [gs3a]; rw [List.getElem_set_ne hi2_ne_i1]; exact hgi1_2
      -- Step E3b: Move G1 (idx i1) from (6,0) -> (7,0) (despawns, 5 := true, 4 := false)
      have hrE3b := nsmbReaches_enemy (compileToNsmb game prob) sE3a i1
        (16 + 96 * k + 7) 0 false hi1_3a
        (by rw [hgi1_3a]; simp [enemyAdj_eq])
        (nsmbTileBlocking_gad_air game prob sE3a.activeEvents k 7 0 hk (by omega) (by omega)
          (by simp [nsmbGadTile_eq]))
        (by change _ ≠ (s8.px, s8.py); rw [hx8, hy8]; intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 7 0 hk (by omega) (Or.inl (by omega)))
        (Or.inr (fun hm => by
          dsimp [sE3a, gs3a] at hm
          rcases List.mem_or_eq_of_mem_set hm with h | h
          · rw [hgs2_eq] at h
            rcases List.mem_or_eq_of_mem_set h with h' | h'
            · exact h70_not_s h'
            · have := (Prod.mk.inj h').1; omega
          · have := (Prod.mk.inj h).1; omega))
      have hd3b := enemyDespawnsAt_gad_70 game prob k hk
      let gs3b := removeAt gs3a i1
      let sE3b : NsmbState := {
        px := sE3a.px, py := sE3a.py, goombas := gs3b,
        activeEvents := syncZones (compileToNsmb game prob).zones gs3b
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 7) 0 sE3a.activeEvents) }
      have hrE3b' : NsmbReaches (compileToNsmb game prob) sE3a sE3b := by
        simpa [sE3b, sE3a, gs3b, hd3b] using hrE3b
      have hoG_E3b : OtherGoodGoombas prob qs k gs3b := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · dsimp [gs3b]
          rw [count_removeAt_ne _ i1 _ hi1_3a
            (by rw [hgi1_3a]; intro h; have := (Prod.mk.inj h).1; omega)]
          exact hoG_E3a.2.1 k' hk' hne
        · exact hoG_E3a.2.2 p (mem_of_mem_removeAt hp)
      have hoE_E3b : OtherGoodEvs prob qs k sE3b.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 7 0 hk (by omega) (by omega) gs3b hoG_E3b
          sE3a.activeEvents hoE_E3a
      have h3b_match : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE3b.activeEvents ↔
            if slot = 5 then True
            else if slot = 4 then (evGad k 5 ∈ sE3a.activeEvents ∧ evGad k 4 ∈ sE3a.activeEvents)
            else evGad k slot ∈ sE3a.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE3b]
        rw [(syncZones_gad_self game prob k hk gs3b _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_match_5_true game prob k hk sE3a.activeEvents slot hslot
      have hk4_E3b : evGad k 4 ∉ sE3b.activeEvents := by
        have hk5_E3a : evGad k 5 ∉ sE3a.activeEvents := by
          rw [hev_E3a 5 (by omega) (by omega) (by omega) (by omega),
            hev_E2 5 (by omega) (by omega) (by omega) (by omega),
            hev_E1 5 (by omega) (by omega) (by omega) (by omega)]
          exact hk5_8
        rw [h3b_match 4 (by omega) (by omega) (by omega) (by omega)]; simp [hk5_E3a]
      -- Find G2 at (5,0) inside gs3b
      have hi2_3a : i2 < gs3a.length := by rw [List.length_set]; exact hi2
      have h50_gs3b : (16 + 96 * k + 5, 0) ∈ gs3b := by
        dsimp [gs3b]
        have hm3a : gs3a[i2] = (16 + 96 * k + 5, 0) := List.getElem_set_self hi2_3a
        rw [← hm3a]
        exact mem_removeAt_of_ne gs3a i1 i2 hi2_3a hi2_ne_i1
      obtain ⟨j2, hj2, hgj2⟩ := List.mem_iff_getElem.1 h50_gs3b
      have hcnt50_gs3a : gs3a.count (16 + 96 * k + 5, 0) = 1 := by
        dsimp [gs3a]
        rw [count_set_add_one gs2 i2 (16 + 96 * k + 5, 0) hi2
          (by rw [hgi2]; intro h; have := (Prod.mk.inj h).1; omega),
          List.count_eq_zero.2 h50_not_gs2]
      have hcnt60_gs3b : gs3b.count (16 + 96 * k + 6, 0) = 0 := by
        dsimp [gs3b]
        rw [count_removeAt_eq gs3a i1 _ hi1_3a hgi1_3a]
        dsimp [gs3a]
        rw [count_set_eq_of_ne gs2 i2 _ _ hi2
          (by rw [hgi2]; intro h; have := (Prod.mk.inj h).1; omega)
          (by intro h; have := (Prod.mk.inj h).1; omega), hgs2_eq,
          count_set_add_one s8.goombas i1 _ hi1
            (by rw [hgi1]; intro h; have := (Prod.mk.inj h).1; omega),
          List.count_eq_zero.2 h60_not_s]
      have h60_not_gs3b : (16 + 96 * k + 6, 0) ∉ gs3b :=
        mt List.count_pos_iff.2 (by omega)
      have h70_not_gs3b : (16 + 96 * k + 7, 0) ∉ gs3b := by
        intro hm
        have hm1 := mem_of_mem_removeAt hm
        rcases List.mem_or_eq_of_mem_set hm1 with hm2 | hm2
        · rw [hgs2_eq] at hm2
          rcases List.mem_or_eq_of_mem_set hm2 with hm3 | hm3
          · exact h70_not_s hm3
          · have := (Prod.mk.inj hm3).1; omega
        · have := (Prod.mk.inj hm2).1; omega
      -- Step E3c: Move G2 (idx j2) from (5,0) -> (6,0)
      have hrE3c := nsmbReaches_enemy (compileToNsmb game prob) sE3b j2
        (16 + 96 * k + 6) 0 false hj2
        (by rw [hgj2]; simp [enemyAdj_eq])
        (nsmbTileBlocking_gad_air game prob sE3b.activeEvents k 6 0 hk (by omega) (by omega)
          (by simp [nsmbGadTile_eq]))
        (by change _ ≠ (s8.px, s8.py); rw [hx8, hy8]; intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 6 0 hk (by omega) (Or.inl (by omega)))
        (Or.inr h60_not_gs3b)
      have hd3c : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 6) 0 = false :=
        not_enemyDespawnsAt_gad_ne game prob k 6 0 hk (by omega) (by omega) (Or.inl (by omega))
      let gs3c := gs3b.set j2 (16 + 96 * k + 6, 0)
      let sE3c : NsmbState := {
        px := sE3b.px, py := sE3b.py, goombas := gs3c,
        activeEvents := syncZones (compileToNsmb game prob).zones gs3c
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 6) 0 sE3b.activeEvents) }
      have hrE3c' : NsmbReaches (compileToNsmb game prob) sE3b sE3c := by
        simpa [sE3c, sE3b, gs3c, hd3c] using hrE3c
      have hoG_E3c : OtherGoodGoombas prob qs k gs3c := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · dsimp [gs3c]
          rw [count_set_eq_of_ne _ j2 _ _ hj2
            (by rw [hgj2]; intro h; have := (Prod.mk.inj h).1; omega)
            (by intro h; have := (Prod.mk.inj h).1; omega)]
          exact hoG_E3b.2.1 k' hk' hne
        · rcases List.mem_or_eq_of_mem_set hp with h | rfl
          · exact hoG_E3b.2.2 p h
          · exact Or.inr ⟨by omega, by omega, by omega⟩
      have hoE_E3c : OtherGoodEvs prob qs k sE3c.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 6 0 hk (by omega) (by omega) gs3c hoG_E3c
          sE3b.activeEvents hoE_E3b
      have hev_E3c : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE3c.activeEvents ↔ evGad k slot ∈ sE3b.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE3c]
        rw [(syncZones_gad_self game prob k hk gs3c _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_none_on_k game prob false (16 + 96 * k + 6) 0 k hk
          (by omega) (by omega) (by omega) (fun c hc _ hcx _ => by
            simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcx <;> omega) sE3b.activeEvents slot hslot
      have hj2_3c : j2 < gs3c.length := by simp [gs3c, hj2]
      have hgj2_3c : gs3c[j2] = (16 + 96 * k + 6, 0) := by simp [gs3c]
      -- Step E3d: Move G2 (idx j2) from (6,0) -> (7,0) (despawns, 5 := true, 4 := false)
      have hrE3d := nsmbReaches_enemy (compileToNsmb game prob) sE3c j2
        (16 + 96 * k + 7) 0 false hj2_3c
        (by rw [hgj2_3c]; simp [enemyAdj_eq])
        (nsmbTileBlocking_gad_air game prob sE3c.activeEvents k 7 0 hk (by omega) (by omega)
          (by simp [nsmbGadTile_eq]))
        (by change _ ≠ (s8.px, s8.py); rw [hx8, hy8]; intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 7 0 hk (by omega) (Or.inl (by omega)))
        (Or.inr (fun hm => by
          dsimp [sE3c, gs3c] at hm
          rcases List.mem_or_eq_of_mem_set hm with h | h
          · exact h70_not_gs3b h
          · have := (Prod.mk.inj h).1; omega))
      have hd3d := enemyDespawnsAt_gad_70 game prob k hk
      let gs3d := removeAt gs3c j2
      have hgs3d_eq : gs3d = removeAt gs3b j2 := by
        dsimp [gs3d, gs3c]; exact removeAt_set_self gs3b j2 _ hj2
      let sE3d : NsmbState := {
        px := sE3c.px, py := sE3c.py, goombas := gs3d,
        activeEvents := syncZones (compileToNsmb game prob).zones gs3d
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 7) 0 sE3c.activeEvents) }
      have hrE3d' : NsmbReaches (compileToNsmb game prob) sE3c sE3d := by
        simpa [sE3d, sE3c, gs3d, hd3d] using hrE3d
      have hcnt50_gs3d : gs3d.count (16 + 96 * k + 5, 0) = 0 := by
        rw [hgs3d_eq, count_removeAt_eq gs3b j2 _ hj2 hgj2]
        dsimp [gs3b]
        rw [count_removeAt_ne gs3a i1 _ hi1_3a
          (by rw [hgi1_3a]; intro h; have := (Prod.mk.inj h).1; omega), hcnt50_gs3a]
      have h50_not_gs3d : (16 + 96 * k + 5, 0) ∉ gs3d :=
        mt List.count_pos_iff.2 (by omega)
      have h60_not_gs3d : (16 + 96 * k + 6, 0) ∉ gs3d := fun hm => by
        rw [hgs3d_eq] at hm; exact h60_not_gs3b (mem_of_mem_removeAt hm)
      have hgE3d : GoodGoombas prob (qs.set k (qs[k]?.getD 0 - 2)) sE3d := by
        refine ⟨by simp [hg.1], fun k' hk' => ?_, fun p hp => ?_⟩
        · dsimp [sE3d]; rw [hgs3d_eq]
          by_cases hkk' : k' = k
          · subst hkk'
            have hkl : k' < qs.length := by rw [hg.1]; exact hk'
            have hkl' : k' < (qs.set k' (qs[k']?.getD 0 - 2)).length := by
              rw [List.length_set]; exact hkl
            rw [count_removeAt_ne gs3b j2 _ hj2
              (by rw [hgj2]; intro h; have := (Prod.mk.inj h).1; omega)]
            dsimp [gs3b]
            rw [count_removeAt_ne gs3a i1 _ hi1_3a
              (by rw [hgi1_3a]; intro h; have := (Prod.mk.inj h).1; omega)]
            dsimp [gs3a]
            rw [count_set_sub_one gs2 i2 _ _ hi2 hgi2
              (by intro h; have := (Prod.mk.inj h).1; omega),
              hgs2_eq, count_set_sub_one s8.goombas i1 _ _ hi1 hgi1
                (by intro h; have := (Prod.mk.inj h).1; omega),
              hg8', hg.2.1 k' hk', List.getElem?_eq_getElem hkl', List.getElem_set_self,
              Option.getD_some]
            omega
          · have hk'l : k' < qs.length := by rw [hg.1]; exact hk'
            have hk'l' : k' < (qs.set k (qs[k]?.getD 0 - 2)).length := by
              rw [List.length_set]; exact hk'l
            rw [count_removeAt_ne gs3b j2 _ hj2
              (by rw [hgj2]; intro h; have := (Prod.mk.inj h).1; omega),
              hoG_E3b.2.1 k' hk' hkk', List.getElem?_eq_getElem hk'l',
              List.getElem_set_ne (fun h => hkk' h.symm), ← List.getElem?_eq_getElem hk'l]
        · dsimp [sE3d] at hp
          have hp1 : p ∈ gs3b := by rw [hgs3d_eq] at hp; exact mem_of_mem_removeAt hp
          have hp2 : p ∈ gs3a := mem_of_mem_removeAt hp1
          rcases List.mem_or_eq_of_mem_set hp2 with hp3 | rfl
          · rw [hgs2_eq] at hp3
            rcases List.mem_or_eq_of_mem_set hp3 with hp4 | rfl
            · rw [hg8'] at hp4; exact hg.2.2 p hp4
            · exact absurd hp h60_not_gs3d
          · exact absurd hp h50_not_gs3d
      have hoG_E3d : OtherGoodGoombas prob qs k gs3d := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · have hk'l : k' < qs.length := by rw [hg.1]; exact hk'
          have hk'l' : k' < (qs.set k (qs[k]?.getD 0 - 2)).length := by
            rw [List.length_set]; exact hk'l
          have h := hgE3d.2.1 k' hk'
          rw [List.getElem?_eq_getElem hk'l', List.getElem_set_ne (fun h => hne h.symm),
            ← List.getElem?_eq_getElem hk'l] at h
          exact h
        · rcases hgE3d.2.2 p hp with ⟨k', hk', rfl⟩
          by_cases hkk' : k' = k
          · subst hkk'; exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact Or.inl ⟨k', hk', hkk', rfl⟩
      have hoE_E3d : OtherGoodEvs prob qs k sE3d.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 7 0 hk (by omega) (by omega) gs3d hoG_E3d
          sE3c.activeEvents hoE_E3c
      have h3d_match : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE3d.activeEvents ↔
            if slot = 5 then True
            else if slot = 4 then (evGad k 5 ∈ sE3c.activeEvents ∧ evGad k 4 ∈ sE3c.activeEvents)
            else evGad k slot ∈ sE3c.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE3d]
        rw [(syncZones_gad_self game prob k hk gs3d _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_match_5_true game prob k hk sE3c.activeEvents slot hslot
      have hk4_E3c : evGad k 4 ∉ sE3c.activeEvents := by
        rw [hev_E3c 4 (by omega) (by omega) (by omega) (by omega)]
        exact hk4_E3b
      have hGoodEv3d : GoodEvs prob (qs.set k (qs[k]?.getD 0 - 2)) sE3d.activeEvents := by
        apply otherGoodEvs_to_good k (qs[k]?.getD 0 - 2) hk hg.1 _ hoE_E3d
        · rw [h3d_match 0 (by omega) (by omega) (by omega) (by omega),
            hev_E3c 0 (by omega) (by omega) (by omega) (by omega),
            h3b_match 0 (by omega) (by omega) (by omega) (by omega),
            hev_E3a 0 (by omega) (by omega) (by omega) (by omega),
            hev_E2 0 (by omega) (by omega) (by omega) (by omega),
            hev_E1 0 (by omega) (by omega) (by omega) (by omega)]
          exact hk0_8
        · rw [h3d_match 1 (by omega) (by omega) (by omega) (by omega),
            hev_E3c 1 (by omega) (by omega) (by omega) (by omega),
            h3b_match 1 (by omega) (by omega) (by omega) (by omega),
            hev_E3a 1 (by omega) (by omega) (by omega) (by omega),
            hev_E2 1 (by omega) (by omega) (by omega) (by omega),
            hev_E1 1 (by omega) (by omega) (by omega) (by omega)]
          exact hk1_8
        · rw [h3d_match 3 (by omega) (by omega) (by omega) (by omega),
            hev_E3c 3 (by omega) (by omega) (by omega) (by omega),
            h3b_match 3 (by omega) (by omega) (by omega) (by omega),
            hev_E3a 3 (by omega) (by omega) (by omega) (by omega),
            hev_E2 3 (by omega) (by omega) (by omega) (by omega),
            hev_E1 3 (by omega) (by omega) (by omega) (by omega)]
          exact hk3_8
        · rw [h3d_match 4 (by omega) (by omega) (by omega) (by omega)]; simp [hk4_E3c]
        · dsimp [sE3d]; rw [(syncZones_gad_self game prob k hk _ _).2.2.1]
          rintro (h | h | h) <;> rcases hgE3d.2.2 _ h with ⟨k', _, heq⟩ <;>
            have h2 := (Prod.mk.inj heq).2 <;> omega
        · dsimp [sE3d]; rw [(syncZones_gad_self game prob k hk _ _).2.2.2]
          rintro (h | h) <;> rcases hgE3d.2.2 _ h with ⟨k', _, heq⟩ <;>
            have h1 := (Prod.mk.inj heq).1 <;> omega
        · dsimp [sE3d]; rw [(syncZones_gad_self game prob k hk _ _).2.1]
          have hkl : k < qs.length := by rw [hg.1]; exact hk
          have hkl' : k < (qs.set k (qs[k]?.getD 0 - 2)).length := by
            rw [List.length_set]; exact hkl
          rw [List.count_pos_iff.symm, hgE3d.2.1 k hk, List.getElem?_eq_getElem hkl',
            List.getElem_set_self]; simp
      exact ⟨sE3d, nsmbReaches_trans hrE1' (nsmbReaches_trans hrE2' (nsmbReaches_trans hrE3a'
        (nsmbReaches_trans hrE3b' (nsmbReaches_trans hrE3c' hrE3d')))),
        by dsimp [sE3d, sE3c, sE3b, sE3a, sE2, sE1]; exact hx8,
        by dsimp [sE3d, sE3c, sE3b, sE3a, sE2, sE1]; exact hy8, hgE3d, hGoodEv3d⟩
  -- Player continues from (80, 12) -> 81 -> 82 -> 88
  obtain ⟨s9, hr9, hx9, hy9, hg9, hev9⟩ := hen
  let qs' := qs.set k (qs[k]?.getD 0 - delta)
  have hfreeP9 : ∀ gx : ℕ, (16 + 96 * k + gx, 12) ∉ s9.goombas := fun gx =>
    not_mem_goombas_of_y_pos hg9 (by omega)
  have hoG9 : OtherGoodGoombas prob qs' k s9.goombas := goodGoombas_to_other k hg9
  have hoE9 : OtherGoodEvs prob qs' k s9.activeEvents := goodEvs_to_other k hev9
  -- Step 9: 80 -> 81 (openWhenFalse 4)
  have ho10 : nsmbTileBlocking (compileToNsmb game prob) s9.activeEvents
      (16 + 96 * k + 81, 12) = false :=
    nsmbTileBlocking_gad_ev game prob s9.activeEvents k 81 12 (evGad k 4) true hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [(hev9 k hk).2.2.2.1])
  obtain ⟨hr10, hx10, hy10, hg10, hk10⟩ := gad_stepPlayer_noCtrl game prob k hk s9 81 12
    (by omega) (by omega) (by rw [hx9, hy9]; exact mem_playerAdj_right _ _) ho10 (hfreeP9 81)
    (fun c hc _ hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hcx <;> omega)
  let s10 := stepPlayerState (compileToNsmb game prob) s9 (16 + 96 * k + 81, 12)
  have hg10' : GoodGoombas prob qs' s10 := by
    refine ⟨hg9.1, fun k' hk' => ?_, fun p hp => ?_⟩
    · simp only [s10, stepPlayerState_eq]; exact hg9.2.1 k' hk'
    · simp only [s10, stepPlayerState_eq] at hp; exact hg9.2.2 p hp
  have hev10 : GoodEvs prob qs' s10.activeEvents := by
    have hsy := syncZones_gad_self game prob k hk s9.goombas
      (applyCtrls (compileToNsmb game prob) true (16 + 96 * k + 81) 12 s9.activeEvents)
    have hoE10 := otherGoodGoombas_preserves_otherEvs_after_step game prob qs' k hk true 81 12
      (by omega) (by omega) s9.goombas hoG9 s9.activeEvents hoE9
    intro k' hk'
    by_cases hkk' : k' = k
    · subst hkk'
      refine ⟨by rw [hk10 0 (by omega) (by omega) (by omega) (by omega)]; exact (hev9 k' hk').1,
        by rw [hk10 1 (by omega) (by omega) (by omega) (by omega)]; exact (hev9 k' hk').2.1,
        by rw [hk10 3 (by omega) (by omega) (by omega) (by omega)]; exact (hev9 k' hk').2.2.1,
        by rw [hk10 4 (by omega) (by omega) (by omega) (by omega)]; exact (hev9 k' hk').2.2.2.1,
        ?_, ?_, ?_⟩
      · simp only [s10, stepPlayerState_eq]; rw [hsy.2.2.1]
        rintro (h | h | h) <;> rcases hg9.2.2 _ h with ⟨m, _, heq⟩ <;>
          have h2 := (Prod.mk.inj heq).2 <;> omega
      · simp only [s10, stepPlayerState_eq]; rw [hsy.2.2.2]
        rintro (h | h) <;> rcases hg9.2.2 _ h with ⟨m, _, heq⟩ <;>
          have h1 := (Prod.mk.inj heq).1 <;> omega
      · simp only [s10, stepPlayerState_eq]; rw [hsy.2.1]
        rw [List.count_pos_iff.symm, hg9.2.1 k' hk']
    · simp only [s10, stepPlayerState_eq]; exact hoE10 k' hk' hkk'
  -- Step 10: 81 -> 82 (openWhenFalse 8)
  have ho11 : nsmbTileBlocking (compileToNsmb game prob) s10.activeEvents
      (16 + 96 * k + 82, 12) = false :=
    nsmbTileBlocking_gad_ev game prob s10.activeEvents k 82 12 (evGad k 8) true hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [(hev10 k hk).2.2.2.2.2.1])
  obtain ⟨hr11, hx11, hy11, hg11, hk11⟩ := gad_stepPlayer_noCtrl game prob k hk s10 82 12
    (by omega) (by omega) (by rw [hx10, hy10]; exact mem_playerAdj_right _ _) ho11
    (by simp only [s10, stepPlayerState_eq]; exact hfreeP9 82)
    (fun c hc _ hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hcx <;> omega)
  let s11 := stepPlayerState (compileToNsmb game prob) s10 (16 + 96 * k + 82, 12)
  have hg11' : GoodGoombas prob qs' s11 := by
    refine ⟨hg10'.1, fun k' hk' => ?_, fun p hp => ?_⟩
    · simp only [s11, stepPlayerState_eq]; exact hg10'.2.1 k' hk'
    · simp only [s11, stepPlayerState_eq] at hp; exact hg10'.2.2 p hp
  have hev11 : GoodEvs prob qs' s11.activeEvents := by
    have hsy := syncZones_gad_self game prob k hk s10.goombas
      (applyCtrls (compileToNsmb game prob) true (16 + 96 * k + 82) 12 s10.activeEvents)
    have hoE11 := otherGoodGoombas_preserves_otherEvs_after_step game prob qs' k hk true 82 12
      (by omega) (by omega) s10.goombas (goodGoombas_to_other k hg10') s10.activeEvents
      (goodEvs_to_other k hev10)
    intro k' hk'
    by_cases hkk' : k' = k
    · subst hkk'
      refine ⟨by rw [hk11 0 (by omega) (by omega) (by omega) (by omega)]; exact (hev10 k' hk').1,
        by rw [hk11 1 (by omega) (by omega) (by omega) (by omega)]; exact (hev10 k' hk').2.1,
        by rw [hk11 3 (by omega) (by omega) (by omega) (by omega)]; exact (hev10 k' hk').2.2.1,
        by rw [hk11 4 (by omega) (by omega) (by omega) (by omega)]; exact (hev10 k' hk').2.2.2.1,
        ?_, ?_, ?_⟩
      · simp only [s11, stepPlayerState_eq]; rw [hsy.2.2.1]
        rintro (h | h | h) <;> rcases hg10'.2.2 _ h with ⟨m, _, heq⟩ <;>
          have h2 := (Prod.mk.inj heq).2 <;> omega
      · simp only [s11, stepPlayerState_eq]; rw [hsy.2.2.2]
        rintro (h | h) <;> rcases hg10'.2.2 _ h with ⟨m, _, heq⟩ <;>
          have h1 := (Prod.mk.inj heq).1 <;> omega
      · simp only [s11, stepPlayerState_eq]; rw [hsy.2.1]
        rw [List.count_pos_iff.symm, hg10'.2.1 k' hk']
    · simp only [s11, stepPlayerState_eq]; exact hoE11 k' hk' hkk'
  -- Steps 11..16: 82 -> 88
  obtain ⟨s12, hr12, hx12, hy12, hg12, hev12⟩ := nsmb_gad_player_walk_noCtrl game prob qs' k 82 12 6
    hk (by omega) (by omega) (by omega)
    (fun j hj => by
      rw [show 16 + 96 * k + 82 + j + 1 = 16 + 96 * k + (83 + j) by omega,
        nsmbTileAt_gad prob k (83 + j) 12 hk (by omega) (by omega)]
      exact nsmbGadTile_dec_y12_air k (83 + j) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    (fun j hj c hc hp hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hp hcx <;> first | exact Bool.noConfusion hp | omega)
    s11 hx11 hy11 hg11' hev11
  exact ⟨s12, nsmbReaches_trans hr_to_8 (nsmbReaches_trans hr9 (nsmbReaches_trans hr10
    (nsmbReaches_trans hr11 hr12))), by omega, hy12, hg12, hev12⟩

end NsmbDec

end Papers.arxiv_2405_10546
