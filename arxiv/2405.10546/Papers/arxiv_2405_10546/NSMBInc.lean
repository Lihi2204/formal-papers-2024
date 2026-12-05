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

public import Papers.arxiv_2405_10546.NSMBChambers

/-!
# New Super Mario Bros. Series `Inc` Chamber Traversal (Section 3)

This module proves completeness of the increment sub-chamber (`nsmb_traverseInc`, `delta = 1` or
`2`) and provides shared list/gadget helper lemmas for `NSMBDec`.
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbListHelpers

theorem removeAt_cons_zero {α : Type*} (a : α) (t : List α) : removeAt (a :: t) 0 = t := by
  simp [removeAt_eq]

theorem removeAt_cons_succ {α : Type*} (a : α) (t : List α) (j : ℕ) :
    removeAt (a :: t) (j + 1) = a :: removeAt t j := by
  simp [removeAt_eq]

theorem removeAt_set_self {α : Type*} (l : List α) (i : ℕ) (v : α) (hi : i < l.length) :
    removeAt (l.set i v) i = removeAt l i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp [removeAt_eq]
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp [List.set_cons_succ, removeAt_cons_succ, ih j hi]

theorem mem_of_mem_removeAt {α : Type*} {l : List α} {i : ℕ} {x : α}
    (h : x ∈ removeAt l i) : x ∈ l := by
  induction l generalizing i with
  | nil => simp [removeAt_eq] at h
  | cons a t ih =>
    cases i with
    | zero => rw [removeAt_cons_zero] at h; exact List.mem_cons_of_mem a h
    | succ j =>
      rw [removeAt_cons_succ, List.mem_cons] at h
      rcases h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih h')

theorem count_removeAt_eq {α : Type*} [DecidableEq α] (l : List α) (i : ℕ) (x : α)
    (hi : i < l.length) (hget : l[i] = x) :
    (removeAt l i).count x = l.count x - 1 := by
  simp [count_removeAt l i hi x, hget]

theorem count_removeAt_ne {α : Type*} [DecidableEq α] (l : List α) (i : ℕ) (x : α)
    (hi : i < l.length) (hget : l[i] ≠ x) :
    (removeAt l i).count x = l.count x := by
  simp [count_removeAt l i hi x, hget]

theorem count_set_eq_of_ne {α : Type*} [DecidableEq α] (l : List α) (i : ℕ) (v x : α)
    (hi : i < l.length) (hget : l[i] ≠ x) (hv : v ≠ x) :
    (l.set i v).count x = l.count x := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hget
      simp [List.count_cons, beq_false_of_ne hget, beq_false_of_ne hv]
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.getElem_cons_succ] at hget
      simp only [List.set_cons_succ, List.count_cons, ih j hi hget]

theorem count_set_sub_one {α : Type*} [DecidableEq α] (l : List α) (i : ℕ) (v x : α)
    (hi : i < l.length) (hget : l[i] = x) (hv : v ≠ x) :
    (l.set i v).count x = l.count x - 1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hget
      subst hget
      simp [List.count_cons, beq_false_of_ne hv]
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.getElem_cons_succ] at hget
      have hpos : 0 < t.count x := List.count_pos_iff.2 (hget ▸ List.getElem_mem hi)
      simp only [List.set_cons_succ, List.count_cons, ih j hi hget]
      by_cases ha : a = x
      · simp [ha]; omega
      · simp [ha]

theorem mem_set_of_ne {α : Type*} (l : List α) (i j : ℕ) (v : α)
    (hj : j < l.length) (hne : j ≠ i) : l[j] ∈ l.set i v := by
  rw [← List.getElem_set_ne (a := v) hne.symm]
  exact List.getElem_mem (by rw [List.length_set]; exact hj)

theorem mem_removeAt_of_ne {α : Type*} (l : List α) (i j : ℕ)
    (hj : j < l.length) (hne : j ≠ i) : l[j] ∈ removeAt l i := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a t ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        rw [removeAt_cons_zero, List.getElem_cons_succ]
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        exact List.getElem_mem hj
    | succ i' =>
      cases j with
      | zero => rw [removeAt_cons_succ]; exact List.mem_cons_self
      | succ j' =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        rw [removeAt_cons_succ, List.getElem_cons_succ, List.mem_cons]
        exact Or.inr (ih i' j' hj (fun h => hne (congrArg Nat.succ h)))

theorem count_set_add_one {α : Type*} [DecidableEq α] (l : List α) (i : ℕ) (v : α)
    (hi : i < l.length) (hget : l[i] ≠ v) :
    (l.set i v).count v = l.count v + 1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hget
      simp [List.count_cons, beq_false_of_ne hget]
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.getElem_cons_succ] at hget
      simp only [List.set_cons_succ, List.count_cons, ih j hi hget]
      by_cases ha : a = v <;> simp [ha]

end NsmbListHelpers

section NsmbIncDecHelpers

theorem gad_spawner_false (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k nx ny : ℕ) (_hk : k < prob.system.gadgets.length) (hnx : nx < 96) (hne : nx ≠ 1 ∨ ny ≠ 1) :
    (16 + 96 * k + nx, ny) ∉ (compileToNsmb game prob).spawners := by
  simp only [compileToNsmb_eq]
  simp only [List.mem_map, List.mem_range]
  rintro ⟨k', _, heq⟩
  have h1 := (Prod.mk.inj heq).1
  have h2 := (Prod.mk.inj heq).2
  rcases hne with hne | hne
  · omega
  · exact hne (by omega)

theorem gad_spawner_mem (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k : ℕ) (hk : k < prob.system.gadgets.length) :
    (16 + 96 * k + 1, 1) ∈ (compileToNsmb game prob).spawners := by
  simp only [compileToNsmb_eq]
  simp only [List.mem_map, List.mem_range]
  exact ⟨k, hk, rfl⟩

theorem not_enemyDespawnsAt_gad_ne (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (k nx ny : ℕ) (hk : k < prob.system.gadgets.length)
    (hnx : nx < 96) (_hny : ny < 16) (hne : nx ≠ 7 ∨ ny ≠ 0) :
    enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + nx) ny = false := by
  rw [Bool.eq_false_iff, ne_eq, enemyDespawnsAt_gad_iff game prob k (16 + 96 * k + nx) ny hk
    (by omega) (by omega)]
  omega

theorem enemyDespawnsAt_gad_70 (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (k : ℕ) (hk : k < prob.system.gadgets.length) :
    enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 7) 0 = true := by
  rw [enemyDespawnsAt_gad_iff game prob k (16 + 96 * k + 7) 0 hk (by omega) (by omega)]
  exact ⟨rfl, rfl⟩

theorem nsmbGadTile_inc_y4_air (k gx : ℕ) (h1 : 8 ≤ gx) (h2 : gx ≤ 24)
    (h10 : gx ≠ 10) (h13 : gx ≠ 13) (h15 : gx ≠ 15) (h16 : gx ≠ 16) (h17 : gx ≠ 17) :
    nsmbGadTile k gx 4 = .air := by
  simp [nsmbGadTile_eq, h1, h2, h10, h13, h15, h16, h17]

theorem nsmbGadTile_dec_y12_air (k gx : ℕ) (h1 : 72 ≤ gx) (h2 : gx ≤ 88)
    (h73 : gx ≠ 73) (h75 : gx ≠ 75) (h78 : gx ≠ 78)
    (h80 : gx ≠ 80) (h81 : gx ≠ 81) (h82 : gx ≠ 82) :
    nsmbGadTile k gx 12 = .air := by
  simp [nsmbGadTile_eq, h1, h2, h73, h75, h78, h80, h81, h82]

theorem gad_stepPlayer_noCtrl (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k : ℕ) (hk : k < prob.system.gadgets.length) (s : NsmbState) (nx ny : ℕ)
    (hnx : nx < 96) (hny : ny < 16)
    (hadj : (16 + 96 * k + nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
      (16 + 96 * k + nx, ny) = false)
    (hfree : (16 + 96 * k + nx, ny) ∉ s.goombas)
    (hnone : ∀ c ∈ nsmbGadLocCtrls k,
      c.onPlayer = true → c.x = 16 + 96 * k + nx → c.y = ny → False) :
    let s' := stepPlayerState (compileToNsmb game prob) s (16 + 96 * k + nx, ny)
    NsmbReaches (compileToNsmb game prob) s s' ∧
    s'.px = 16 + 96 * k + nx ∧ s'.py = ny ∧ s'.goombas = s.goombas ∧
    (∀ t < 12, t ≠ 6 → t ≠ 7 → t ≠ 8 →
      (evGad k t ∈ s'.activeEvents ↔ evGad k t ∈ s.activeEvents)) := by
  refine ⟨nsmbReaches_player _ s _ hadj hopen hfree, rfl, rfl, rfl, ?_⟩
  intro t ht hn6 hn7 hn8
  simp only [stepPlayerState_eq]
  have hsy := syncZones_gad_self game prob k hk s.goombas
    (applyCtrls (compileToNsmb game prob) true (16 + 96 * k + nx) ny s.activeEvents)
  rw [hsy.1 t ht hn6 hn7 hn8]
  exact applyCtrls_gad_none_on_k game prob true (16 + 96 * k + nx) ny k hk
    (by omega) (by omega) hny hnone s.activeEvents t ht

theorem gad_spawn_11 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (k : ℕ) (hk : k < prob.system.gadgets.length) (s : NsmbState)
    (hfreeG : (16 + 96 * k + 1, 1) ∉ s.goombas)
    (hfreeP : (16 + 96 * k + 1, 1) ≠ (s.px, s.py))
    (hoG : OtherGoodGoombas prob qs k s.goombas) (hoE : OtherGoodEvs prob qs k s.activeEvents) :
    let s' : NsmbState := {
      px := s.px, py := s.py,
      goombas := (16 + 96 * k + 1, 1) :: s.goombas,
      activeEvents := syncZones (compileToNsmb game prob).zones
        ((16 + 96 * k + 1, 1) :: s.goombas) s.activeEvents }
    NsmbReaches (compileToNsmb game prob) s s' ∧
    OtherGoodGoombas prob qs k s'.goombas ∧ OtherGoodEvs prob qs k s'.activeEvents ∧
    ∀ t < 12, t ≠ 6 → t ≠ 7 → t ≠ 8 →
      (evGad k t ∈ s'.activeEvents ↔ evGad k t ∈ s.activeEvents) := by
  have hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
      (16 + 96 * k + 1, 1) = false :=
    nsmbTileBlocking_gad_air game prob s.activeEvents k 1 1 hk (by omega) (by omega)
      (by simp [nsmbGadTile_eq])
  have hr := nsmbReaches_spawn (compileToNsmb game prob) s (16 + 96 * k + 1, 1)
    (gad_spawner_mem game prob k hk) hfreeG hfreeP hopen
  have hoG' : OtherGoodGoombas prob qs k ((16 + 96 * k + 1, 1) :: s.goombas) := by
    refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
    · rw [List.count_cons, beq_false_of_ne (by intro h; have h1 := (Prod.mk.inj h).1; omega),
        Nat.add_zero]
      exact hoG.2.1 k' hk' hne
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Or.inr ⟨by omega, by omega, by omega⟩
      · exact hoG.2.2 p hp
  refine ⟨hr, hoG', ?_, ?_⟩
  · apply syncZones_gad_other game prob qs k ((16 + 96 * k + 1, 1) :: s.goombas) s.activeEvents
      hoG'.2.1
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨k, hk, Or.inr ⟨rfl, by omega, by omega⟩⟩
      · rcases hoG.2.2 p hp with ⟨k', hk', hne, rfl⟩ | ⟨h0, h1, _⟩
        · exact ⟨k', hk', Or.inl ⟨hne, rfl⟩⟩
        · exact ⟨k, hk, Or.inr ⟨rfl, h0, h1⟩⟩
    · exact fun k' hk' hne => ⟨(hoE k' hk' hne).1, (hoE k' hk' hne).2.1,
        (hoE k' hk' hne).2.2.1, (hoE k' hk' hne).2.2.2.1⟩
  · intro t ht hn6 hn7 hn8
    exact (syncZones_gad_self game prob k hk _ _).1 t ht hn6 hn7 hn8

theorem gad_enemy_step_otherEv (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (k gx gy : ℕ) (hk : k < prob.system.gadgets.length)
    (hgx : gx < 96) (hgy : gy < 16)
    (gs' : List (ℕ × ℕ)) (hoG' : OtherGoodGoombas prob qs k gs')
    (evs : List ℕ) (hoE : OtherGoodEvs prob qs k evs) :
    OtherGoodEvs prob qs k (syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + gx) gy evs)) :=
  otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk false gx gy hgx hgy gs' hoG' evs
    hoE

end NsmbIncDecHelpers

section NsmbIncDec

theorem nsmb_traverseInc (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (k delta : ℕ) (hk : k < prob.system.gadgets.length)
    (hdelta : delta = 1 ∨ delta = 2)
    (hpx : s.px = 16 + 96 * k + 8) (hpy : s.py = 4)
    (hg : GoodGoombas prob qs s) (hev : GoodEvs prob qs s.activeEvents) :
    ∃ s' : NsmbState,
      NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = 16 + 96 * k + 24 ∧ s'.py = 4 ∧
      GoodGoombas prob (qs.set k (qs[k]?.getD 0 + delta)) s' ∧
      GoodEvs prob (qs.set k (qs[k]?.getD 0 + delta)) s'.activeEvents := by
  have hoG : OtherGoodGoombas prob qs k s.goombas := goodGoombas_to_other k hg
  have hoE : OtherGoodEvs prob qs k s.activeEvents := goodEvs_to_other k hev
  have hfreeP4 : ∀ gx : ℕ, (16 + 96 * k + gx, 4) ∉ s.goombas := fun gx =>
    not_mem_goombas_of_y_pos hg (by omega)
  -- Step 1: 8 -> 9 (sets evGad k 9 := true)
  have ho1 : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
      (16 + 96 * k + 9, 4) = false :=
    nsmbTileBlocking_gad_air game prob _ k 9 4 hk (by omega) (by omega)
      (nsmbGadTile_inc_y4_air k 9 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
  have hr1 := nsmbReaches_player (compileToNsmb game prob) s (16 + 96 * k + 9, 4)
    (by rw [hpx, hpy]; exact mem_playerAdj_right _ _) ho1 (hfreeP4 9)
  let s1 := stepPlayerState (compileToNsmb game prob) s (16 + 96 * k + 9, 4)
  have h1_ctrl : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k slot ∈ s1.activeEvents ↔
        if slot = 9 then True else evGad k slot ∈ s.activeEvents) := by
    intro slot hslot h6 h7 h8
    simp only [s1, stepPlayerState_eq]
    rw [(syncZones_gad_self game prob k hk s.goombas _).1 slot hslot h6 h7 h8]
    simpa using applyCtrls_gad_match_simple game prob k hk
      ⟨16 + 96 * k + 9, 4, evGad k 9, true, true, false⟩ (by simp [nsmbGadLocCtrls_eq])
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) 9 (by omega) rfl
      (Or.inl ⟨by omega, by omega, by omega, by omega⟩) s.activeEvents slot hslot
  have hoE1 : OtherGoodEvs prob qs k s1.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 9 4 (by omega)
      (by omega) s.goombas hoG s.activeEvents hoE
  have hk9_1 : evGad k 9 ∈ s1.activeEvents := by
    rw [h1_ctrl 9 (by omega) (by omega) (by omega) (by omega)]; simp
  have hk0_1 : evGad k 0 ∉ s1.activeEvents := by
    rw [h1_ctrl 0 (by omega) (by omega) (by omega) (by omega)]; simp [(hev k hk).1]
  have hk7_1 : evGad k 7 ∉ s1.activeEvents := by
    simp only [s1, stepPlayerState_eq]
    rw [(syncZones_gad_self game prob k hk s.goombas _).2.2.1]
    rintro (h | h | h) <;> rcases hg.2.2 _ h with ⟨k', _, heq⟩ <;>
      have h2 := (Prod.mk.inj heq).2 <;> omega
  have hk8_1 : evGad k 8 ∉ s1.activeEvents := by
    simp only [s1, stepPlayerState_eq]
    rw [(syncZones_gad_self game prob k hk s.goombas _).2.2.2]
    rintro (h | h) <;> rcases hg.2.2 _ h with ⟨k', _, heq⟩ <;>
      have h1 := (Prod.mk.inj heq).1 <;> omega
  -- Step 2: 9 -> 10 (openWhenTrue 9, no ctrl)
  have ho2 : nsmbTileBlocking (compileToNsmb game prob) s1.activeEvents
      (16 + 96 * k + 10, 4) = false :=
    nsmbTileBlocking_gad_ev game prob s1.activeEvents k 10 4 (evGad k 9) false hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [hk9_1])
  obtain ⟨hr2, hx2, hy2, hg2, hk2⟩ := gad_stepPlayer_noCtrl game prob k hk s1 10 4 (by omega)
    (by omega) (by simp only [s1, stepPlayerState_eq]; exact mem_playerAdj_right _ _) ho2
    (hfreeP4 10) (fun c hc _ hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hcx <;> omega)
  let s2 := stepPlayerState (compileToNsmb game prob) s1 (16 + 96 * k + 10, 4)
  have hoE2 : OtherGoodEvs prob qs k s2.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 10 4 (by omega)
      (by omega) s1.goombas hoG s1.activeEvents hoE1
  have hk0_2 : evGad k 0 ∉ s2.activeEvents := by
    rw [hk2 0 (by omega) (by omega) (by omega) (by omega)]; exact hk0_1
  -- Step 3: 10 -> 11 (sets evGad k 9 := false)
  have ho3 : nsmbTileBlocking (compileToNsmb game prob) s2.activeEvents
      (16 + 96 * k + 11, 4) = false :=
    nsmbTileBlocking_gad_air game prob _ k 11 4 hk (by omega) (by omega)
      (nsmbGadTile_inc_y4_air k 11 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
  have hr3 := nsmbReaches_player (compileToNsmb game prob) s2 (16 + 96 * k + 11, 4)
    (by rw [hx2, hy2]; exact mem_playerAdj_right _ _) ho3 (by rw [hg2]; exact hfreeP4 11)
  let s3 := stepPlayerState (compileToNsmb game prob) s2 (16 + 96 * k + 11, 4)
  have hg3 : s3.goombas = s.goombas := hg2
  have h3_ctrl : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k slot ∈ s3.activeEvents ↔
        if slot = 9 then False else evGad k slot ∈ s2.activeEvents) := by
    intro slot hslot h6 h7 h8
    simp only [s3, stepPlayerState_eq]
    rw [(syncZones_gad_self game prob k hk s2.goombas _).1 slot hslot h6 h7 h8]
    simpa using applyCtrls_gad_match_simple game prob k hk
      ⟨16 + 96 * k + 11, 4, evGad k 9, false, true, false⟩ (by simp [nsmbGadLocCtrls_eq])
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) 9 (by omega) rfl
      (Or.inr rfl) s2.activeEvents slot hslot
  have hoE3 : OtherGoodEvs prob qs k s3.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 11 4 (by omega)
      (by omega) s2.goombas (by rw [hg2]; exact hoG) s2.activeEvents hoE2
  have hk0_3 : evGad k 0 ∉ s3.activeEvents := by
    rw [h3_ctrl 0 (by omega) (by omega) (by omega) (by omega)]; exact hk0_2
  -- Step 4: 11 -> 12 (sets 0 := true, 1 := true, 2 := false)
  have ho4 : nsmbTileBlocking (compileToNsmb game prob) s3.activeEvents
      (16 + 96 * k + 12, 4) = false :=
    nsmbTileBlocking_gad_air game prob _ k 12 4 hk (by omega) (by omega)
      (nsmbGadTile_inc_y4_air k 12 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
  have hr4 := nsmbReaches_player (compileToNsmb game prob) s3 (16 + 96 * k + 12, 4)
    (by simp only [s3, stepPlayerState_eq]; exact mem_playerAdj_right _ _) ho4
    (by rw [hg3]; exact hfreeP4 12)
  let s4 := stepPlayerState (compileToNsmb game prob) s3 (16 + 96 * k + 12, 4)
  have hg4 : s4.goombas = s.goombas := hg3
  have h4_ctrl : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k slot ∈ s4.activeEvents ↔
        if slot = 0 then True else if slot = 1 then True else if slot = 2 then False
        else evGad k slot ∈ s3.activeEvents) := by
    intro slot hslot h6 h7 h8
    simp only [s4, stepPlayerState_eq]
    rw [(syncZones_gad_self game prob k hk s3.goombas _).1 slot hslot h6 h7 h8]
    exact applyCtrls_gad_match_0_true game prob k hk s3.activeEvents hk0_3 slot hslot
  have hoE4 : OtherGoodEvs prob qs k s4.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 12 4 (by omega)
      (by omega) s3.goombas (by rw [hg3]; exact hoG) s3.activeEvents hoE3
  have hk0_4 : evGad k 0 ∈ s4.activeEvents := by
    rw [h4_ctrl 0 (by omega) (by omega) (by omega) (by omega)]; simp
  have hk1_4 : evGad k 1 ∈ s4.activeEvents := by
    rw [h4_ctrl 1 (by omega) (by omega) (by omega) (by omega)]; simp
  -- Step 5: 12 -> 13 (openWhenTrue 0)
  have ho5 : nsmbTileBlocking (compileToNsmb game prob) s4.activeEvents
      (16 + 96 * k + 13, 4) = false :=
    nsmbTileBlocking_gad_ev game prob s4.activeEvents k 13 4 (evGad k 0) false hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [hk0_4])
  obtain ⟨hr5, hx5, hy5, hg5, hk5⟩ := gad_stepPlayer_noCtrl game prob k hk s4 13 4 (by omega)
    (by omega) (by simp only [s4, stepPlayerState_eq]; exact mem_playerAdj_right _ _) ho5
    (by rw [hg4]; exact hfreeP4 13) (fun c hc _ hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hcx <;> omega)
  let s5 := stepPlayerState (compileToNsmb game prob) s4 (16 + 96 * k + 13, 4)
  have hoE5 : OtherGoodEvs prob qs k s5.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 13 4 (by omega)
      (by omega) s4.goombas (by rw [hg4]; exact hoG) s4.activeEvents hoE4
  have hk1_5 : evGad k 1 ∈ s5.activeEvents := by
    rw [hk5 1 (by omega) (by omega) (by omega) (by omega)]; exact hk1_4
  -- Step 6: 13 -> 14 (sets evGad k 0 := false)
  have ho6 : nsmbTileBlocking (compileToNsmb game prob) s5.activeEvents
      (16 + 96 * k + 14, 4) = false :=
    nsmbTileBlocking_gad_air game prob _ k 14 4 hk (by omega) (by omega)
      (nsmbGadTile_inc_y4_air k 14 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega))
  have hr6 := nsmbReaches_player (compileToNsmb game prob) s5 (16 + 96 * k + 14, 4)
    (by rw [hx5, hy5]; exact mem_playerAdj_right _ _) ho6
    (by rw [hg5, hg4]; exact hfreeP4 14)
  let s6 := stepPlayerState (compileToNsmb game prob) s5 (16 + 96 * k + 14, 4)
  have hg6 : s6.goombas = s.goombas := hg5.trans hg4
  have h6_ctrl : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k slot ∈ s6.activeEvents ↔
        if slot = 0 then False else evGad k slot ∈ s5.activeEvents) := by
    intro slot hslot h6 h7 h8
    simp only [s6, stepPlayerState_eq]
    rw [(syncZones_gad_self game prob k hk s5.goombas _).1 slot hslot h6 h7 h8]
    simpa using applyCtrls_gad_match_simple game prob k hk
      ⟨16 + 96 * k + 14, 4, evGad k 0, false, true, false⟩ (by simp [nsmbGadLocCtrls_eq])
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) 0 (by omega) rfl
      (Or.inr rfl) s5.activeEvents slot hslot
  have hoE6 : OtherGoodEvs prob qs k s6.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 14 4 (by omega)
      (by omega) s5.goombas (by rw [hg5, hg4]; exact hoG) s5.activeEvents hoE5
  have hk0_6 : evGad k 0 ∉ s6.activeEvents := by
    rw [h6_ctrl 0 (by omega) (by omega) (by omega) (by omega)]; simp
  have hk1_6 : evGad k 1 ∈ s6.activeEvents := by
    rw [h6_ctrl 1 (by omega) (by omega) (by omega) (by omega)]; exact hk1_5
  -- Step 7: 14 -> 15 (openWhenFalse 0)
  have ho7 : nsmbTileBlocking (compileToNsmb game prob) s6.activeEvents
      (16 + 96 * k + 15, 4) = false :=
    nsmbTileBlocking_gad_ev game prob s6.activeEvents k 15 4 (evGad k 0) true hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [hk0_6])
  obtain ⟨hr7, hx7, hy7, hg7, hk7⟩ := gad_stepPlayer_noCtrl game prob k hk s6 15 4 (by omega)
    (by omega) (by simp only [s6, stepPlayerState_eq]; exact mem_playerAdj_right _ _) ho7
    (by rw [hg6]; exact hfreeP4 15) (fun c hc _ hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hcx <;> omega)
  let s7 := stepPlayerState (compileToNsmb game prob) s6 (16 + 96 * k + 15, 4)
  have hg7' : s7.goombas = s.goombas := hg7.trans hg6
  have hoE7 : OtherGoodEvs prob qs k s7.activeEvents :=
    otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 15 4 (by omega)
      (by omega) s6.goombas (by rw [hg6]; exact hoG) s6.activeEvents hoE6
  have hk0_7 : evGad k 0 ∉ s7.activeEvents := by
    rw [hk7 0 (by omega) (by omega) (by omega) (by omega)]; exact hk0_6
  have hk1_7 : evGad k 1 ∈ s7.activeEvents := by
    rw [hk7 1 (by omega) (by omega) (by omega) (by omega)]; exact hk1_6
  have hk3_7 : evGad k 3 ∉ s7.activeEvents := by
    rw [hk7 3 (by omega) (by omega) (by omega) (by omega),
      h6_ctrl 3 (by omega) (by omega) (by omega) (by omega),
      hk5 3 (by omega) (by omega) (by omega) (by omega),
      h4_ctrl 3 (by omega) (by omega) (by omega) (by omega),
      h3_ctrl 3 (by omega) (by omega) (by omega) (by omega),
      hk2 3 (by omega) (by omega) (by omega) (by omega),
      h1_ctrl 3 (by omega) (by omega) (by omega) (by omega)]
    exact (hev k hk).2.2.1
  have hk4_7 : evGad k 4 ∉ s7.activeEvents := by
    rw [hk7 4 (by omega) (by omega) (by omega) (by omega),
      h6_ctrl 4 (by omega) (by omega) (by omega) (by omega),
      hk5 4 (by omega) (by omega) (by omega) (by omega),
      h4_ctrl 4 (by omega) (by omega) (by omega) (by omega),
      h3_ctrl 4 (by omega) (by omega) (by omega) (by omega),
      hk2 4 (by omega) (by omega) (by omega) (by omega),
      h1_ctrl 4 (by omega) (by omega) (by omega) (by omega)]
    exact (hev k hk).2.2.2.1
  have hr_to_7 : NsmbReaches (compileToNsmb game prob) s s7 :=
    nsmbReaches_trans hr1 (nsmbReaches_trans hr2 (nsmbReaches_trans hr3
      (nsmbReaches_trans hr4 (nsmbReaches_trans hr5 (nsmbReaches_trans hr6 hr7)))))
  -- Enemy sequence produces state s8 with player still at (x0+15, 4), goombas matching qs + delta
  have hen : ∃ s8 : NsmbState,
      NsmbReaches (compileToNsmb game prob) s7 s8 ∧
      s8.px = 16 + 96 * k + 15 ∧ s8.py = 4 ∧
      GoodGoombas prob (qs.set k (qs[k]?.getD 0 + delta)) s8 ∧
      GoodEvs prob (qs.set k (qs[k]?.getD 0 + delta)) s8.activeEvents := by
    have h11_not_s : (16 + 96 * k + 1, 1) ∉ s7.goombas := by
      rw [hg7']; exact not_mem_goombas_of_y_pos hg (by omega)
    have h21_not_s : (16 + 96 * k + 2, 1) ∉ s7.goombas := by
      rw [hg7']; exact not_mem_goombas_of_y_pos hg (by omega)
    have h31_not_s : (16 + 96 * k + 3, 1) ∉ s7.goombas := by
      rw [hg7']; exact not_mem_goombas_of_y_pos hg (by omega)
    have h41_not_s : (16 + 96 * k + 4, 1) ∉ s7.goombas := by
      rw [hg7']; exact not_mem_goombas_of_y_pos hg (by omega)
    have hoG7 : OtherGoodGoombas prob qs k s7.goombas := by rw [hg7']; exact hoG
    -- Step E1: Spawn G1 at (1, 1)
    obtain ⟨hrE1, hoG_E1, hoE_E1, hev_E1⟩ := gad_spawn_11 game prob qs k hk s7 h11_not_s
      (by simp only [s7, stepPlayerState_eq]; intro h; have := (Prod.mk.inj h).2; omega) hoG7 hoE7
    let sE1 : NsmbState := {
      px := s7.px, py := s7.py,
      goombas := (16 + 96 * k + 1, 1) :: s7.goombas,
      activeEvents := syncZones (compileToNsmb game prob).zones
        ((16 + 96 * k + 1, 1) :: s7.goombas) s7.activeEvents }
    -- Step E2: Move G1 (idx 0) from (1, 1) -> (2, 1) (openWhenTrue 1, no ctrl)
    have hrE2 := nsmbReaches_enemy (compileToNsmb game prob) sE1 0
      (16 + 96 * k + 2) 1 false (by simp [sE1])
      (by simp [sE1, enemyAdj_eq])
      (nsmbTileBlocking_gad_ev game prob sE1.activeEvents k 2 1 (evGad k 1) false hk
        (by omega) (by omega) (by simp [nsmbGadTile_eq])
        (by
          have h1 : evGad k 1 ∈ sE1.activeEvents := by
            rw [hev_E1 1 (by omega) (by omega) (by omega) (by omega)]; exact hk1_7
          simp [h1]))
      (by simp only [sE1, s7, stepPlayerState_eq]; intro h; have := (Prod.mk.inj h).2; omega)
      (gad_spawner_false game prob k 2 1 hk (by omega) (Or.inl (by omega)))
      (Or.inr (by simp [sE1, h21_not_s, show (16 + 96 * k + 2, 1) ≠ (16 + 96 * k + 1, 1) by
        intro h; have := (Prod.mk.inj h).1; omega]))
    have hd2 : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 2) 1 = false :=
      not_enemyDespawnsAt_gad_ne game prob k 2 1 hk (by omega) (by omega) (Or.inl (by omega))
    let sE2 : NsmbState := {
      px := sE1.px, py := sE1.py,
      goombas := (16 + 96 * k + 2, 1) :: s7.goombas,
      activeEvents := syncZones (compileToNsmb game prob).zones
        ((16 + 96 * k + 2, 1) :: s7.goombas)
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 2) 1 sE1.activeEvents) }
    have hrE2' : NsmbReaches (compileToNsmb game prob) sE1 sE2 := by
      simpa [sE2, sE1, hd2] using hrE2
    have hoG_E2 : OtherGoodGoombas prob qs k sE2.goombas := by
      refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
      · dsimp [sE2]
        rw [List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
          Nat.add_zero, hg7']
        exact hoG.2.1 k' hk' hne
      · simp only [sE2, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Or.inr ⟨by omega, by omega, by omega⟩
        · exact hoG7.2.2 p hp
    have hoE_E2 : OtherGoodEvs prob qs k sE2.activeEvents :=
      gad_enemy_step_otherEv game prob qs k 2 1 hk (by omega) (by omega) sE2.goombas hoG_E2
        sE1.activeEvents hoE_E1
    have hev_E2 : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
        (evGad k slot ∈ sE2.activeEvents ↔ evGad k slot ∈ sE1.activeEvents) := by
      intro slot hslot h6 h7 h8
      dsimp [sE2]
      rw [(syncZones_gad_self game prob k hk sE2.goombas _).1 slot hslot h6 h7 h8]
      exact applyCtrls_gad_none_on_k game prob false (16 + 96 * k + 2) 1 k hk
        (by omega) (by omega) (by omega) (fun c hc _ hcx _ => by
          simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp only at hcx <;> omega) sE1.activeEvents slot hslot
    -- Step E3: Move G1 (idx 0) from (2, 1) -> (3, 1) (.air, no ctrl)
    have hrE3 := nsmbReaches_enemy (compileToNsmb game prob) sE2 0
      (16 + 96 * k + 3) 1 false (by simp [sE2])
      (by simp [sE2, enemyAdj_eq])
      (nsmbTileBlocking_gad_air game prob sE2.activeEvents k 3 1 hk (by omega) (by omega)
        (by simp [nsmbGadTile_eq]))
      (by simp only [sE2, sE1, s7, stepPlayerState_eq]; intro h; have := (Prod.mk.inj h).2; omega)
      (gad_spawner_false game prob k 3 1 hk (by omega) (Or.inl (by omega)))
      (Or.inr (by simp [sE2, h31_not_s, show (16 + 96 * k + 3, 1) ≠ (16 + 96 * k + 2, 1) by
        intro h; have := (Prod.mk.inj h).1; omega]))
    have hd3 : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 3) 1 = false :=
      not_enemyDespawnsAt_gad_ne game prob k 3 1 hk (by omega) (by omega) (Or.inl (by omega))
    let sE3 : NsmbState := {
      px := sE2.px, py := sE2.py,
      goombas := (16 + 96 * k + 3, 1) :: s7.goombas,
      activeEvents := syncZones (compileToNsmb game prob).zones
        ((16 + 96 * k + 3, 1) :: s7.goombas)
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 3) 1 sE2.activeEvents) }
    have hrE3' : NsmbReaches (compileToNsmb game prob) sE2 sE3 := by
      simpa [sE3, sE2, hd3] using hrE3
    have hoG_E3 : OtherGoodGoombas prob qs k sE3.goombas := by
      refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
      · dsimp [sE3]
        rw [List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
          Nat.add_zero, hg7']
        exact hoG.2.1 k' hk' hne
      · simp only [sE3, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Or.inr ⟨by omega, by omega, by omega⟩
        · exact hoG7.2.2 p hp
    have hoE_E3 : OtherGoodEvs prob qs k sE3.activeEvents :=
      gad_enemy_step_otherEv game prob qs k 3 1 hk (by omega) (by omega) sE3.goombas hoG_E3
        sE2.activeEvents hoE_E2
    have hev_E3 : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
        (evGad k slot ∈ sE3.activeEvents ↔ evGad k slot ∈ sE2.activeEvents) := by
      intro slot hslot h6 h7 h8
      dsimp [sE3]
      rw [(syncZones_gad_self game prob k hk sE3.goombas _).1 slot hslot h6 h7 h8]
      exact applyCtrls_gad_none_on_k game prob false (16 + 96 * k + 3) 1 k hk
        (by omega) (by omega) (by omega) (fun c hc _ hcx _ => by
          simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp only at hcx <;> omega) sE2.activeEvents slot hslot
    have hk1_E3 : evGad k 1 ∈ sE3.activeEvents := by
      rw [hev_E3 1 (by omega) (by omega) (by omega) (by omega),
        hev_E2 1 (by omega) (by omega) (by omega) (by omega),
        hev_E1 1 (by omega) (by omega) (by omega) (by omega)]
      exact hk1_7
    have hk0_E3 : evGad k 0 ∉ sE3.activeEvents := by
      rw [hev_E3 0 (by omega) (by omega) (by omega) (by omega),
        hev_E2 0 (by omega) (by omega) (by omega) (by omega),
        hev_E1 0 (by omega) (by omega) (by omega) (by omega)]
      exact hk0_7
    have hk3_E3 : evGad k 3 ∉ sE3.activeEvents := by
      rw [hev_E3 3 (by omega) (by omega) (by omega) (by omega),
        hev_E2 3 (by omega) (by omega) (by omega) (by omega),
        hev_E1 3 (by omega) (by omega) (by omega) (by omega)]
      exact hk3_7
    have hk4_E3 : evGad k 4 ∉ sE3.activeEvents := by
      rw [hev_E3 4 (by omega) (by omega) (by omega) (by omega),
        hev_E2 4 (by omega) (by omega) (by omega) (by omega),
        hev_E1 4 (by omega) (by omega) (by omega) (by omega)]
      exact hk4_7
    rcases hdelta with rfl | rfl
    · -- delta = 1: move G1 (3,1) -> (4,1) -> (4,0)
      have hrE4 := nsmbReaches_enemy (compileToNsmb game prob) sE3 0
        (16 + 96 * k + 4) 1 false (by simp [sE3])
        (by simp [sE3, enemyAdj_eq])
        (nsmbTileBlocking_gad_air game prob sE3.activeEvents k 4 1 hk (by omega) (by omega)
          (by simp [nsmbGadTile_eq]))
        (by simp only [sE3, sE2, sE1, s7, stepPlayerState_eq]
            intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 4 1 hk (by omega) (Or.inl (by omega)))
        (Or.inr (by simp [sE3, h41_not_s, show (16 + 96 * k + 4, 1) ≠ (16 + 96 * k + 3, 1) by
          intro h; have := (Prod.mk.inj h).1; omega]))
      have hd4 : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 4) 1 = false :=
        not_enemyDespawnsAt_gad_ne game prob k 4 1 hk (by omega) (by omega) (Or.inl (by omega))
      let sE4 : NsmbState := {
        px := sE3.px, py := sE3.py,
        goombas := (16 + 96 * k + 4, 1) :: s7.goombas,
        activeEvents := syncZones (compileToNsmb game prob).zones
          ((16 + 96 * k + 4, 1) :: s7.goombas)
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 4) 1 sE3.activeEvents) }
      have hrE4' : NsmbReaches (compileToNsmb game prob) sE3 sE4 := by
        simpa [sE4, sE3, hd4] using hrE4
      have hoG_E4 : OtherGoodGoombas prob qs k sE4.goombas := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · dsimp [sE4]
          rw [List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
            Nat.add_zero, hg7']
          exact hoG.2.1 k' hk' hne
        · simp only [sE4, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact hoG7.2.2 p hp
      have hoE_E4 : OtherGoodEvs prob qs k sE4.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 4 1 hk (by omega) (by omega) sE4.goombas hoG_E4
          sE3.activeEvents hoE_E3
      have h4_match : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE4.activeEvents ↔
            if slot = 2 then True
            else if slot = 1 then (evGad k 2 ∈ sE3.activeEvents ∧ evGad k 1 ∈ sE3.activeEvents)
            else evGad k slot ∈ sE3.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE4]
        rw [(syncZones_gad_self game prob k hk sE4.goombas _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_match_2_true game prob k hk sE3.activeEvents slot hslot
      have hk2_E3 : evGad k 2 ∉ sE3.activeEvents := by
        rw [hev_E3 2 (by omega) (by omega) (by omega) (by omega),
          hev_E2 2 (by omega) (by omega) (by omega) (by omega),
          hev_E1 2 (by omega) (by omega) (by omega) (by omega),
          hk7 2 (by omega) (by omega) (by omega) (by omega),
          h6_ctrl 2 (by omega) (by omega) (by omega) (by omega),
          hk5 2 (by omega) (by omega) (by omega) (by omega),
          h4_ctrl 2 (by omega) (by omega) (by omega) (by omega)]
        simp
      have hk1_E4 : evGad k 1 ∉ sE4.activeEvents := by
        rw [h4_match 1 (by omega) (by omega) (by omega) (by omega)]; simp [hk2_E3]
      -- Step E5: Move G1 (4,1) -> (4,0) (isVert = true!)
      have hrE5 := nsmbReaches_enemy (compileToNsmb game prob) sE4 0
        (16 + 96 * k + 4) 0 true (by simp [sE4])
        (by simp [sE4, enemyAdj_eq])
        (nsmbTileBlocking_gad_air game prob sE4.activeEvents k 4 0 hk (by omega) (by omega)
          (by simp [nsmbGadTile_eq]))
        (by simp only [sE4, sE3, sE2, sE1, s7, stepPlayerState_eq]
            intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 4 0 hk (by omega) (Or.inl (by omega)))
        (Or.inl rfl)
      have hd5 : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 4) 0 = false :=
        not_enemyDespawnsAt_gad_ne game prob k 4 0 hk (by omega) (by omega) (Or.inl (by omega))
      let sE5 : NsmbState := {
        px := sE4.px, py := sE4.py,
        goombas := (16 + 96 * k + 4, 0) :: s7.goombas,
        activeEvents := syncZones (compileToNsmb game prob).zones
          ((16 + 96 * k + 4, 0) :: s7.goombas)
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 4) 0 sE4.activeEvents) }
      have hrE5' : NsmbReaches (compileToNsmb game prob) sE4 sE5 := by
        simpa [sE5, sE4, hd5] using hrE5
      have hgE5 : GoodGoombas prob (qs.set k (qs[k]?.getD 0 + 1)) sE5 := by
        refine ⟨by simp [hg.1], fun k' hk' => ?_, fun p hp => ?_⟩
        · by_cases hkk' : k' = k
          · subst hkk'
            have hkl : k' < qs.length := by rw [hg.1]; exact hk'
            have hkl' : k' < (qs.set k' (qs[k']?.getD 0 + 1)).length := by
              rw [List.length_set]; exact hkl
            dsimp [sE5]
            rw [List.count_cons_self, hg7', hg.2.1 k' hk', List.getElem?_eq_getElem hkl',
              List.getElem_set_self, Option.getD_some]
          · dsimp [sE5]
            have hk'l : k' < qs.length := by rw [hg.1]; exact hk'
            have hk'l' : k' < (qs.set k (qs[k]?.getD 0 + 1)).length := by
              rw [List.length_set]; exact hk'l
            have hne : (16 + 96 * k + 4, 0) ≠ (16 + 96 * k' + 4, 0) := by
              intro h; have := (Prod.mk.inj h).1; omega
            rw [List.count_cons, beq_false_of_ne hne, Nat.add_zero, hg7', hg.2.1 k' hk',
              List.getElem?_eq_getElem hk'l', List.getElem_set_ne (fun h => hkk' h.symm),
              ← List.getElem?_eq_getElem hk'l]; simp
        · simp only [sE5, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨k, hk, rfl⟩
          · rw [hg7'] at hp; exact hg.2.2 p hp
      have hoG_E5 : OtherGoodGoombas prob qs k sE5.goombas := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · have hk'l : k' < qs.length := by rw [hg.1]; exact hk'
          have hk'l' : k' < (qs.set k (qs[k]?.getD 0 + 1)).length := by
            rw [List.length_set]; exact hk'l
          have h := hgE5.2.1 k' hk'
          rw [List.getElem?_eq_getElem hk'l', List.getElem_set_ne (fun h => hne h.symm),
            ← List.getElem?_eq_getElem hk'l] at h
          exact h
        · rcases hgE5.2.2 p hp with ⟨k', hk', rfl⟩
          by_cases hkk' : k' = k
          · subst hkk'; exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact Or.inl ⟨k', hk', hkk', rfl⟩
      have hoE_E5 : OtherGoodEvs prob qs k sE5.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 4 0 hk (by omega) (by omega) sE5.goombas hoG_E5
          sE4.activeEvents hoE_E4
      have hev_E5 : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE5.activeEvents ↔ evGad k slot ∈ sE4.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE5]
        rw [(syncZones_gad_self game prob k hk sE5.goombas _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_none_on_k game prob false (16 + 96 * k + 4) 0 k hk
          (by omega) (by omega) (by omega) (fun c hc _ hcx hcy => by
            simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcx hcy <;> omega) sE4.activeEvents slot hslot
      have hGoodEv5 : GoodEvs prob (qs.set k (qs[k]?.getD 0 + 1)) sE5.activeEvents := by
        apply otherGoodEvs_to_good k (qs[k]?.getD 0 + 1) hk hg.1 _ hoE_E5
        · rw [hev_E5 0 (by omega) (by omega) (by omega) (by omega),
            h4_match 0 (by omega) (by omega) (by omega) (by omega)]; exact hk0_E3
        · rw [hev_E5 1 (by omega) (by omega) (by omega) (by omega)]; exact hk1_E4
        · rw [hev_E5 3 (by omega) (by omega) (by omega) (by omega),
            h4_match 3 (by omega) (by omega) (by omega) (by omega)]; exact hk3_E3
        · rw [hev_E5 4 (by omega) (by omega) (by omega) (by omega),
            h4_match 4 (by omega) (by omega) (by omega) (by omega)]; exact hk4_E3
        · dsimp [sE5]; rw [(syncZones_gad_self game prob k hk _ _).2.2.1]
          rintro (h | h | h) <;> rcases hgE5.2.2 _ h with ⟨k', _, heq⟩ <;>
            have h2 := (Prod.mk.inj heq).2 <;> omega
        · dsimp [sE5]; rw [(syncZones_gad_self game prob k hk _ _).2.2.2]
          rintro (h | h) <;> rcases hgE5.2.2 _ h with ⟨k', _, heq⟩ <;>
            have h1 := (Prod.mk.inj heq).1 <;> omega
        · dsimp [sE5]; rw [(syncZones_gad_self game prob k hk _ _).2.1]
          have hkl : k < qs.length := by rw [hg.1]; exact hk
          have hkl' : k < (qs.set k (qs[k]?.getD 0 + 1)).length := by
            rw [List.length_set]; exact hkl
          rw [List.count_pos_iff.symm, hgE5.2.1 k hk, List.getElem?_eq_getElem hkl',
            List.getElem_set_self]; simp
      exact ⟨sE5, nsmbReaches_trans hrE1 (nsmbReaches_trans hrE2' (nsmbReaches_trans hrE3'
        (nsmbReaches_trans hrE4' hrE5'))), by dsimp [sE5, sE4, sE3, sE2, sE1]; exact hx7,
        by dsimp [sE5, sE4, sE3, sE2, sE1]; exact hy7, hgE5, hGoodEv5⟩
    · -- delta = 2: spawn G2, move (1,1)->(2,1), drop G1, drop G2
      -- Step E4a: Spawn G2 at (1, 1)
      have h11_not_E3 : (16 + 96 * k + 1, 1) ∉ sE3.goombas := by
        simp [sE3, h11_not_s, show (16 + 96 * k + 1, 1) ≠ (16 + 96 * k + 3, 1) by
          intro h; have := (Prod.mk.inj h).1; omega]
      obtain ⟨hrE4a, hoG_E4a, hoE_E4a, hev_E4a⟩ := gad_spawn_11 game prob qs k hk sE3 h11_not_E3
        (by simp only [sE3, sE2, sE1, s7, stepPlayerState_eq]
            intro h; have := (Prod.mk.inj h).2; omega)
        hoG_E3 hoE_E3
      let sE4a : NsmbState := {
        px := sE3.px, py := sE3.py,
        goombas := (16 + 96 * k + 1, 1) :: sE3.goombas,
        activeEvents := syncZones (compileToNsmb game prob).zones
          ((16 + 96 * k + 1, 1) :: sE3.goombas) sE3.activeEvents }
      -- Step E4b: Move G2 (idx 0) from (1,1) -> (2,1)
      have hrE4b := nsmbReaches_enemy (compileToNsmb game prob) sE4a 0
        (16 + 96 * k + 2) 1 false (by simp [sE4a])
        (by simp [sE4a, enemyAdj_eq])
        (nsmbTileBlocking_gad_ev game prob sE4a.activeEvents k 2 1 (evGad k 1) false hk
          (by omega) (by omega) (by simp [nsmbGadTile_eq])
          (by
            have h1 : evGad k 1 ∈ sE4a.activeEvents := by
              rw [hev_E4a 1 (by omega) (by omega) (by omega) (by omega)]; exact hk1_E3
            simp [h1]))
        (by simp only [sE4a, sE3, sE2, sE1, s7, stepPlayerState_eq]
            intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 2 1 hk (by omega) (Or.inl (by omega)))
        (Or.inr (by
          simp [sE4a, sE3, h21_not_s,
            show (16 + 96 * k + 2, 1) ≠ (16 + 96 * k + 1, 1) by
              intro h; have := (Prod.mk.inj h).1; omega,
            show (16 + 96 * k + 2, 1) ≠ (16 + 96 * k + 3, 1) by
              intro h; have := (Prod.mk.inj h).1; omega]))
      have hd4b : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 2) 1 = false :=
        not_enemyDespawnsAt_gad_ne game prob k 2 1 hk (by omega) (by omega) (Or.inl (by omega))
      let sE4b : NsmbState := {
        px := sE4a.px, py := sE4a.py,
        goombas := (16 + 96 * k + 2, 1) :: (16 + 96 * k + 3, 1) :: s7.goombas,
        activeEvents := syncZones (compileToNsmb game prob).zones
          ((16 + 96 * k + 2, 1) :: (16 + 96 * k + 3, 1) :: s7.goombas)
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 2) 1 sE4a.activeEvents) }
      have hrE4b' : NsmbReaches (compileToNsmb game prob) sE4a sE4b := by
        simpa [sE4b, sE4a, sE3, hd4b] using hrE4b
      have hoG_E4b : OtherGoodGoombas prob qs k sE4b.goombas := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · dsimp [sE4b]
          rw [List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
            List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
            Nat.add_zero, Nat.add_zero, hg7']
          exact hoG.2.1 k' hk' hne
        · simp only [sE4b, List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact hoG7.2.2 p hp
      have hoE_E4b : OtherGoodEvs prob qs k sE4b.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 2 1 hk (by omega) (by omega) sE4b.goombas hoG_E4b
          sE4a.activeEvents hoE_E4a
      have hev_E4b : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE4b.activeEvents ↔ evGad k slot ∈ sE4a.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE4b]
        rw [(syncZones_gad_self game prob k hk sE4b.goombas _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_none_on_k game prob false (16 + 96 * k + 2) 1 k hk
          (by omega) (by omega) (by omega) (fun c hc _ hcx hcy => by
            simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcx hcy <;> omega) sE4a.activeEvents slot hslot
      -- Step E5a: Move G1 (idx 1) from (3,1) -> (4,1)
      have hrE5a := nsmbReaches_enemy (compileToNsmb game prob) sE4b 1
        (16 + 96 * k + 4) 1 false (by simp [sE4b])
        (by simp [sE4b, enemyAdj_eq])
        (nsmbTileBlocking_gad_air game prob sE4b.activeEvents k 4 1 hk (by omega) (by omega)
          (by simp [nsmbGadTile_eq]))
        (by simp only [sE4b, sE4a, sE3, sE2, sE1, s7, stepPlayerState_eq]
            intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 4 1 hk (by omega) (Or.inl (by omega)))
        (Or.inr (by
          simp [sE4b, h41_not_s,
            show (16 + 96 * k + 4, 1) ≠ (16 + 96 * k + 2, 1) by
              intro h; have := (Prod.mk.inj h).1; omega,
            show (16 + 96 * k + 4, 1) ≠ (16 + 96 * k + 3, 1) by
              intro h; have := (Prod.mk.inj h).1; omega]))
      have hd5a : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 4) 1 = false :=
        not_enemyDespawnsAt_gad_ne game prob k 4 1 hk (by omega) (by omega) (Or.inl (by omega))
      let sE5a : NsmbState := {
        px := sE4b.px, py := sE4b.py,
        goombas := (16 + 96 * k + 2, 1) :: (16 + 96 * k + 4, 1) :: s7.goombas,
        activeEvents := syncZones (compileToNsmb game prob).zones
          ((16 + 96 * k + 2, 1) :: (16 + 96 * k + 4, 1) :: s7.goombas)
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 4) 1 sE4b.activeEvents) }
      have hrE5a' : NsmbReaches (compileToNsmb game prob) sE4b sE5a := by
        simpa [sE5a, sE4b, hd5a] using hrE5a
      have hoG_E5a : OtherGoodGoombas prob qs k sE5a.goombas := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · dsimp [sE5a]
          rw [List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
            List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
            Nat.add_zero, Nat.add_zero, hg7']
          exact hoG.2.1 k' hk' hne
        · simp only [sE5a, List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact hoG7.2.2 p hp
      have hoE_E5a : OtherGoodEvs prob qs k sE5a.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 4 1 hk (by omega) (by omega) sE5a.goombas hoG_E5a
          sE4b.activeEvents hoE_E4b
      have h5a_match : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE5a.activeEvents ↔
            if slot = 2 then True
            else if slot = 1 then (evGad k 2 ∈ sE4b.activeEvents ∧ evGad k 1 ∈ sE4b.activeEvents)
            else evGad k slot ∈ sE4b.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE5a]
        rw [(syncZones_gad_self game prob k hk sE5a.goombas _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_match_2_true game prob k hk sE4b.activeEvents slot hslot
      have hk2_E4b : evGad k 2 ∉ sE4b.activeEvents := by
        rw [hev_E4b 2 (by omega) (by omega) (by omega) (by omega),
          hev_E4a 2 (by omega) (by omega) (by omega) (by omega),
          hev_E3 2 (by omega) (by omega) (by omega) (by omega),
          hev_E2 2 (by omega) (by omega) (by omega) (by omega),
          hev_E1 2 (by omega) (by omega) (by omega) (by omega),
          hk7 2 (by omega) (by omega) (by omega) (by omega),
          h6_ctrl 2 (by omega) (by omega) (by omega) (by omega),
          hk5 2 (by omega) (by omega) (by omega) (by omega),
          h4_ctrl 2 (by omega) (by omega) (by omega) (by omega)]
        simp
      have hk1_E5a : evGad k 1 ∉ sE5a.activeEvents := by
        rw [h5a_match 1 (by omega) (by omega) (by omega) (by omega)]; simp [hk2_E4b]
      -- Step E5b: Move G1 (idx 1) from (4,1) -> (4,0) (isVert = true)
      have hrE5b := nsmbReaches_enemy (compileToNsmb game prob) sE5a 1
        (16 + 96 * k + 4) 0 true (by simp [sE5a])
        (by simp [sE5a, enemyAdj_eq])
        (nsmbTileBlocking_gad_air game prob sE5a.activeEvents k 4 0 hk (by omega) (by omega)
          (by simp [nsmbGadTile_eq]))
        (by simp only [sE5a, sE4b, sE4a, sE3, sE2, sE1, s7, stepPlayerState_eq]
            intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 4 0 hk (by omega) (Or.inl (by omega)))
        (Or.inl rfl)
      have hd5b : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 4) 0 = false :=
        not_enemyDespawnsAt_gad_ne game prob k 4 0 hk (by omega) (by omega) (Or.inl (by omega))
      let sE5b : NsmbState := {
        px := sE5a.px, py := sE5a.py,
        goombas := (16 + 96 * k + 2, 1) :: (16 + 96 * k + 4, 0) :: s7.goombas,
        activeEvents := syncZones (compileToNsmb game prob).zones
          ((16 + 96 * k + 2, 1) :: (16 + 96 * k + 4, 0) :: s7.goombas)
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 4) 0 sE5a.activeEvents) }
      have hrE5b' : NsmbReaches (compileToNsmb game prob) sE5a sE5b := by
        simpa [sE5b, sE5a, hd5b] using hrE5b
      have hoG_E5b : OtherGoodGoombas prob qs k sE5b.goombas := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · dsimp [sE5b]
          rw [List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
            List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
            Nat.add_zero, Nat.add_zero, hg7']
          exact hoG.2.1 k' hk' hne
        · simp only [sE5b, List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact hoG7.2.2 p hp
      have hoE_E5b : OtherGoodEvs prob qs k sE5b.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 4 0 hk (by omega) (by omega) sE5b.goombas hoG_E5b
          sE5a.activeEvents hoE_E5a
      have hev_E5b : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE5b.activeEvents ↔ evGad k slot ∈ sE5a.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE5b]
        rw [(syncZones_gad_self game prob k hk sE5b.goombas _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_none_on_k game prob false (16 + 96 * k + 4) 0 k hk
          (by omega) (by omega) (by omega) (fun c hc _ hcx hcy => by
            simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcx hcy <;> omega) sE5a.activeEvents slot hslot
      -- Step E6a: Move G2 (idx 0) from (2,1) -> (3,1)
      have hrE6a := nsmbReaches_enemy (compileToNsmb game prob) sE5b 0
        (16 + 96 * k + 3) 1 false (by simp [sE5b])
        (by simp [sE5b, enemyAdj_eq])
        (nsmbTileBlocking_gad_air game prob sE5b.activeEvents k 3 1 hk (by omega) (by omega)
          (by simp [nsmbGadTile_eq]))
        (by simp only [sE5b, sE5a, sE4b, sE4a, sE3, sE2, sE1, s7, stepPlayerState_eq]
            intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 3 1 hk (by omega) (Or.inl (by omega)))
        (Or.inr (by
          simp [sE5b, h31_not_s,
            show (16 + 96 * k + 3, 1) ≠ (16 + 96 * k + 2, 1) by
              intro h; have := (Prod.mk.inj h).1; omega,
            show (16 + 96 * k + 3, 1) ≠ (16 + 96 * k + 4, 0) by
              intro h; have := (Prod.mk.inj h).1; omega]))
      have hd6a : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 3) 1 = false :=
        not_enemyDespawnsAt_gad_ne game prob k 3 1 hk (by omega) (by omega) (Or.inl (by omega))
      let sE6a : NsmbState := {
        px := sE5b.px, py := sE5b.py,
        goombas := (16 + 96 * k + 3, 1) :: (16 + 96 * k + 4, 0) :: s7.goombas,
        activeEvents := syncZones (compileToNsmb game prob).zones
          ((16 + 96 * k + 3, 1) :: (16 + 96 * k + 4, 0) :: s7.goombas)
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 3) 1 sE5b.activeEvents) }
      have hrE6a' : NsmbReaches (compileToNsmb game prob) sE5b sE6a := by
        simpa [sE6a, sE5b, hd6a] using hrE6a
      have hoG_E6a : OtherGoodGoombas prob qs k sE6a.goombas := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · dsimp [sE6a]
          rw [List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
            List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
            Nat.add_zero, Nat.add_zero, hg7']
          exact hoG.2.1 k' hk' hne
        · simp only [sE6a, List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact hoG7.2.2 p hp
      have hoE_E6a : OtherGoodEvs prob qs k sE6a.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 3 1 hk (by omega) (by omega) sE6a.goombas hoG_E6a
          sE5b.activeEvents hoE_E5b
      have hev_E6a : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE6a.activeEvents ↔ evGad k slot ∈ sE5b.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE6a]
        rw [(syncZones_gad_self game prob k hk sE6a.goombas _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_none_on_k game prob false (16 + 96 * k + 3) 1 k hk
          (by omega) (by omega) (by omega) (fun c hc _ hcx hcy => by
            simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcx hcy <;> omega) sE5b.activeEvents slot hslot
      -- Step E6b: Move G2 (idx 0) from (3,1) -> (4,1)
      have hrE6b := nsmbReaches_enemy (compileToNsmb game prob) sE6a 0
        (16 + 96 * k + 4) 1 false (by simp [sE6a])
        (by simp [sE6a, enemyAdj_eq])
        (nsmbTileBlocking_gad_air game prob sE6a.activeEvents k 4 1 hk (by omega) (by omega)
          (by simp [nsmbGadTile_eq]))
        (by simp only [sE6a, sE5b, sE5a, sE4b, sE4a, sE3, sE2, sE1, s7, stepPlayerState_eq]
            intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 4 1 hk (by omega) (Or.inl (by omega)))
        (Or.inr (by
          simp [sE6a, h41_not_s,
            show (16 + 96 * k + 4, 1) ≠ (16 + 96 * k + 3, 1) by
              intro h; have := (Prod.mk.inj h).1; omega,
            show (16 + 96 * k + 4, 1) ≠ (16 + 96 * k + 4, 0) by
              intro h; have := (Prod.mk.inj h).2; omega]))
      have hd6b : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 4) 1 = false :=
        not_enemyDespawnsAt_gad_ne game prob k 4 1 hk (by omega) (by omega) (Or.inl (by omega))
      let sE6b : NsmbState := {
        px := sE6a.px, py := sE6a.py,
        goombas := (16 + 96 * k + 4, 1) :: (16 + 96 * k + 4, 0) :: s7.goombas,
        activeEvents := syncZones (compileToNsmb game prob).zones
          ((16 + 96 * k + 4, 1) :: (16 + 96 * k + 4, 0) :: s7.goombas)
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 4) 1 sE6a.activeEvents) }
      have hrE6b' : NsmbReaches (compileToNsmb game prob) sE6a sE6b := by
        simpa [sE6b, sE6a, hd6b] using hrE6b
      have hoG_E6b : OtherGoodGoombas prob qs k sE6b.goombas := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · dsimp [sE6b]
          rw [List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
            List.count_cons, beq_false_of_ne (by intro h; have := (Prod.mk.inj h).1; omega),
            Nat.add_zero, Nat.add_zero, hg7']
          exact hoG.2.1 k' hk' hne
        · simp only [sE6b, List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact hoG7.2.2 p hp
      have hoE_E6b : OtherGoodEvs prob qs k sE6b.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 4 1 hk (by omega) (by omega) sE6b.goombas hoG_E6b
          sE6a.activeEvents hoE_E6a
      have h6b_match : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE6b.activeEvents ↔
            if slot = 2 then True
            else if slot = 1 then (evGad k 2 ∈ sE6a.activeEvents ∧ evGad k 1 ∈ sE6a.activeEvents)
            else evGad k slot ∈ sE6a.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE6b]
        rw [(syncZones_gad_self game prob k hk sE6b.goombas _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_match_2_true game prob k hk sE6a.activeEvents slot hslot
      -- Step E6c: Move G2 (idx 0) from (4,1) -> (4,0)
      have hrE6c := nsmbReaches_enemy (compileToNsmb game prob) sE6b 0
        (16 + 96 * k + 4) 0 true (by simp [sE6b])
        (by simp [sE6b, enemyAdj_eq])
        (nsmbTileBlocking_gad_air game prob sE6b.activeEvents k 4 0 hk (by omega) (by omega)
          (by simp [nsmbGadTile_eq]))
        (by simp only [sE6b, sE6a, sE5b, sE5a, sE4b, sE4a, sE3, sE2, sE1, s7, stepPlayerState_eq]
            intro h; have := (Prod.mk.inj h).2; omega)
        (gad_spawner_false game prob k 4 0 hk (by omega) (Or.inl (by omega)))
        (Or.inl rfl)
      have hd6c : enemyDespawnsAt (compileToNsmb game prob).locCtrls (16 + 96 * k + 4) 0 = false :=
        not_enemyDespawnsAt_gad_ne game prob k 4 0 hk (by omega) (by omega) (Or.inl (by omega))
      let sE6c : NsmbState := {
        px := sE6b.px, py := sE6b.py,
        goombas := (16 + 96 * k + 4, 0) :: (16 + 96 * k + 4, 0) :: s7.goombas,
        activeEvents := syncZones (compileToNsmb game prob).zones
          ((16 + 96 * k + 4, 0) :: (16 + 96 * k + 4, 0) :: s7.goombas)
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 4) 0 sE6b.activeEvents) }
      have hrE6c' : NsmbReaches (compileToNsmb game prob) sE6b sE6c := by
        simpa [sE6c, sE6b, hd6c] using hrE6c
      have hgE6c : GoodGoombas prob (qs.set k (qs[k]?.getD 0 + 2)) sE6c := by
        refine ⟨by simp [hg.1], fun k' hk' => ?_, fun p hp => ?_⟩
        · by_cases hkk' : k' = k
          · subst hkk'
            have hkl : k' < qs.length := by rw [hg.1]; exact hk'
            have hkl' : k' < (qs.set k' (qs[k']?.getD 0 + 2)).length := by
              rw [List.length_set]; exact hkl
            dsimp [sE6c]
            rw [List.count_cons_self, List.count_cons_self, hg7', hg.2.1 k' hk',
              List.getElem?_eq_getElem hkl', List.getElem_set_self, Option.getD_some]
          · dsimp [sE6c]
            have hk'l : k' < qs.length := by rw [hg.1]; exact hk'
            have hk'l' : k' < (qs.set k (qs[k]?.getD 0 + 2)).length := by
              rw [List.length_set]; exact hk'l
            have hne : (16 + 96 * k + 4, 0) ≠ (16 + 96 * k' + 4, 0) := by
              intro h; have := (Prod.mk.inj h).1; omega
            rw [List.count_cons, beq_false_of_ne hne, List.count_cons, beq_false_of_ne hne,
              Nat.add_zero, Nat.add_zero, hg7', hg.2.1 k' hk',
              List.getElem?_eq_getElem hk'l', List.getElem_set_ne (fun h => hkk' h.symm),
              ← List.getElem?_eq_getElem hk'l]; simp
        · simp only [sE6c, List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · exact ⟨k, hk, rfl⟩
          · exact ⟨k, hk, rfl⟩
          · rw [hg7'] at hp; exact hg.2.2 p hp
      have hoG_E6c : OtherGoodGoombas prob qs k sE6c.goombas := by
        refine ⟨hoG.1, fun k' hk' hne => ?_, fun p hp => ?_⟩
        · have hk'l : k' < qs.length := by rw [hg.1]; exact hk'
          have hk'l' : k' < (qs.set k (qs[k]?.getD 0 + 2)).length := by
            rw [List.length_set]; exact hk'l
          have h := hgE6c.2.1 k' hk'
          rw [List.getElem?_eq_getElem hk'l', List.getElem_set_ne (fun h => hne h.symm),
            ← List.getElem?_eq_getElem hk'l] at h
          exact h
        · rcases hgE6c.2.2 p hp with ⟨k', hk', rfl⟩
          by_cases hkk' : k' = k
          · subst hkk'; exact Or.inr ⟨by omega, by omega, by omega⟩
          · exact Or.inl ⟨k', hk', hkk', rfl⟩
      have hoE_E6c : OtherGoodEvs prob qs k sE6c.activeEvents :=
        gad_enemy_step_otherEv game prob qs k 4 0 hk (by omega) (by omega) sE6c.goombas hoG_E6c
          sE6b.activeEvents hoE_E6b
      have hev_E6c : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ sE6c.activeEvents ↔ evGad k slot ∈ sE6b.activeEvents) := by
        intro slot hslot h6 h7 h8
        dsimp [sE6c]
        rw [(syncZones_gad_self game prob k hk sE6c.goombas _).1 slot hslot h6 h7 h8]
        exact applyCtrls_gad_none_on_k game prob false (16 + 96 * k + 4) 0 k hk
          (by omega) (by omega) (by omega) (fun c hc _ hcx hcy => by
            simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              dsimp only at hcx hcy <;> omega) sE6b.activeEvents slot hslot
      have hGoodEv6c : GoodEvs prob (qs.set k (qs[k]?.getD 0 + 2)) sE6c.activeEvents := by
        apply otherGoodEvs_to_good k (qs[k]?.getD 0 + 2) hk hg.1 _ hoE_E6c
        · rw [hev_E6c 0 (by omega) (by omega) (by omega) (by omega),
            h6b_match 0 (by omega) (by omega) (by omega) (by omega),
            hev_E6a 0 (by omega) (by omega) (by omega) (by omega),
            hev_E5b 0 (by omega) (by omega) (by omega) (by omega),
            h5a_match 0 (by omega) (by omega) (by omega) (by omega),
            hev_E4b 0 (by omega) (by omega) (by omega) (by omega),
            hev_E4a 0 (by omega) (by omega) (by omega) (by omega)]
          exact hk0_E3
        · rw [hev_E6c 1 (by omega) (by omega) (by omega) (by omega),
            h6b_match 1 (by omega) (by omega) (by omega) (by omega)]
          intro h
          have h1' := h.2
          rw [hev_E6a 1 (by omega) (by omega) (by omega) (by omega),
            hev_E5b 1 (by omega) (by omega) (by omega) (by omega)] at h1'
          exact hk1_E5a h1'
        · rw [hev_E6c 3 (by omega) (by omega) (by omega) (by omega),
            h6b_match 3 (by omega) (by omega) (by omega) (by omega),
            hev_E6a 3 (by omega) (by omega) (by omega) (by omega),
            hev_E5b 3 (by omega) (by omega) (by omega) (by omega),
            h5a_match 3 (by omega) (by omega) (by omega) (by omega),
            hev_E4b 3 (by omega) (by omega) (by omega) (by omega),
            hev_E4a 3 (by omega) (by omega) (by omega) (by omega)]
          exact hk3_E3
        · rw [hev_E6c 4 (by omega) (by omega) (by omega) (by omega),
            h6b_match 4 (by omega) (by omega) (by omega) (by omega),
            hev_E6a 4 (by omega) (by omega) (by omega) (by omega),
            hev_E5b 4 (by omega) (by omega) (by omega) (by omega),
            h5a_match 4 (by omega) (by omega) (by omega) (by omega),
            hev_E4b 4 (by omega) (by omega) (by omega) (by omega),
            hev_E4a 4 (by omega) (by omega) (by omega) (by omega)]
          exact hk4_E3
        · dsimp [sE6c]; rw [(syncZones_gad_self game prob k hk _ _).2.2.1]
          rintro (h | h | h) <;> rcases hgE6c.2.2 _ h with ⟨k', _, heq⟩ <;>
            have h2 := (Prod.mk.inj heq).2 <;> omega
        · dsimp [sE6c]; rw [(syncZones_gad_self game prob k hk _ _).2.2.2]
          rintro (h | h) <;> rcases hgE6c.2.2 _ h with ⟨k', _, heq⟩ <;>
            have h1 := (Prod.mk.inj heq).1 <;> omega
        · dsimp [sE6c]; rw [(syncZones_gad_self game prob k hk _ _).2.1]
          have hkl : k < qs.length := by rw [hg.1]; exact hk
          have hkl' : k < (qs.set k (qs[k]?.getD 0 + 2)).length := by
            rw [List.length_set]; exact hkl
          rw [List.count_pos_iff.symm, hgE6c.2.1 k hk, List.getElem?_eq_getElem hkl',
            List.getElem_set_self]; simp
      exact ⟨sE6c, nsmbReaches_trans hrE1 (nsmbReaches_trans hrE2' (nsmbReaches_trans hrE3'
        (nsmbReaches_trans hrE4a (nsmbReaches_trans hrE4b' (nsmbReaches_trans hrE5a'
        (nsmbReaches_trans hrE5b'
          (nsmbReaches_trans hrE6a' (nsmbReaches_trans hrE6b' hrE6c')))))))),
        by dsimp [sE6c, sE6b, sE6a, sE5b, sE5a, sE4b, sE4a]; exact hx7,
        by dsimp [sE6c, sE6b, sE6a, sE5b, sE5a, sE4b, sE4a]; exact hy7, hgE6c, hGoodEv6c⟩
  -- Player continues from (15, 4) -> 16 -> 17 -> 24
  obtain ⟨s8, hr8, hx8, hy8, hg8, hev8⟩ := hen
  let qs' := qs.set k (qs[k]?.getD 0 + delta)
  have hfreeP8 : ∀ gx : ℕ, (16 + 96 * k + gx, 4) ∉ s8.goombas := fun gx =>
    not_mem_goombas_of_y_pos hg8 (by omega)
  have hoG8 : OtherGoodGoombas prob qs' k s8.goombas := goodGoombas_to_other k hg8
  have hoE8 : OtherGoodEvs prob qs' k s8.activeEvents := goodEvs_to_other k hev8
  -- Step 8: 15 -> 16 (openWhenFalse 1)
  have ho9 : nsmbTileBlocking (compileToNsmb game prob) s8.activeEvents
      (16 + 96 * k + 16, 4) = false :=
    nsmbTileBlocking_gad_ev game prob s8.activeEvents k 16 4 (evGad k 1) true hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [(hev8 k hk).2.1])
  obtain ⟨hr9, hx9, hy9, hg9, hk9⟩ := gad_stepPlayer_noCtrl game prob k hk s8 16 4 (by omega)
    (by omega) (by rw [hx8, hy8]; exact mem_playerAdj_right _ _) ho9 (hfreeP8 16)
    (fun c hc _ hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hcx <;> omega)
  let s9 := stepPlayerState (compileToNsmb game prob) s8 (16 + 96 * k + 16, 4)
  have hg9' : GoodGoombas prob qs' s9 := by
    refine ⟨hg8.1, fun k' hk' => ?_, fun p hp => ?_⟩
    · simp only [s9, stepPlayerState_eq]; exact hg8.2.1 k' hk'
    · simp only [s9, stepPlayerState_eq] at hp; exact hg8.2.2 p hp
  have hev9 : GoodEvs prob qs' s9.activeEvents := by
    have hsy := syncZones_gad_self game prob k hk s8.goombas
      (applyCtrls (compileToNsmb game prob) true (16 + 96 * k + 16) 4 s8.activeEvents)
    have hoE9 := otherGoodGoombas_preserves_otherEvs_after_step game prob qs' k hk true 16 4
      (by omega) (by omega) s8.goombas hoG8 s8.activeEvents hoE8
    intro k' hk'
    by_cases hkk' : k' = k
    · subst hkk'
      refine ⟨by rw [hk9 0 (by omega) (by omega) (by omega) (by omega)]; exact (hev8 k' hk').1,
        by rw [hk9 1 (by omega) (by omega) (by omega) (by omega)]; exact (hev8 k' hk').2.1,
        by rw [hk9 3 (by omega) (by omega) (by omega) (by omega)]; exact (hev8 k' hk').2.2.1,
        by rw [hk9 4 (by omega) (by omega) (by omega) (by omega)]; exact (hev8 k' hk').2.2.2.1,
        ?_, ?_, ?_⟩
      · simp only [s9, stepPlayerState_eq]; rw [hsy.2.2.1]
        rintro (h | h | h) <;> rcases hg8.2.2 _ h with ⟨m, _, heq⟩ <;>
          have h2 := (Prod.mk.inj heq).2 <;> omega
      · simp only [s9, stepPlayerState_eq]; rw [hsy.2.2.2]
        rintro (h | h) <;> rcases hg8.2.2 _ h with ⟨m, _, heq⟩ <;>
          have h1 := (Prod.mk.inj heq).1 <;> omega
      · simp only [s9, stepPlayerState_eq]; rw [hsy.2.1]
        rw [List.count_pos_iff.symm, hg8.2.1 k' hk']
    · simp only [s9, stepPlayerState_eq]; exact hoE9 k' hk' hkk'
  -- Step 9: 16 -> 17 (openWhenFalse 7)
  have ho10 : nsmbTileBlocking (compileToNsmb game prob) s9.activeEvents
      (16 + 96 * k + 17, 4) = false :=
    nsmbTileBlocking_gad_ev game prob s9.activeEvents k 17 4 (evGad k 7) true hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [(hev9 k hk).2.2.2.2.1])
  obtain ⟨hr10, hx10, hy10, hg10, hk10⟩ := gad_stepPlayer_noCtrl game prob k hk s9 17 4
    (by omega) (by omega) (by rw [hx9, hy9]; exact mem_playerAdj_right _ _) ho10
    (by simp only [s9, stepPlayerState_eq]; exact hfreeP8 17)
    (fun c hc _ hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hcx <;> omega)
  let s10 := stepPlayerState (compileToNsmb game prob) s9 (16 + 96 * k + 17, 4)
  have hg10' : GoodGoombas prob qs' s10 := by
    refine ⟨hg9'.1, fun k' hk' => ?_, fun p hp => ?_⟩
    · simp only [s10, stepPlayerState_eq]; exact hg9'.2.1 k' hk'
    · simp only [s10, stepPlayerState_eq] at hp; exact hg9'.2.2 p hp
  have hev10 : GoodEvs prob qs' s10.activeEvents := by
    have hsy := syncZones_gad_self game prob k hk s9.goombas
      (applyCtrls (compileToNsmb game prob) true (16 + 96 * k + 17) 4 s9.activeEvents)
    have hoE10 := otherGoodGoombas_preserves_otherEvs_after_step game prob qs' k hk true 17 4
      (by omega) (by omega) s9.goombas (goodGoombas_to_other k hg9') s9.activeEvents
      (goodEvs_to_other k hev9)
    intro k' hk'
    by_cases hkk' : k' = k
    · subst hkk'
      refine ⟨by rw [hk10 0 (by omega) (by omega) (by omega) (by omega)]; exact (hev9 k' hk').1,
        by rw [hk10 1 (by omega) (by omega) (by omega) (by omega)]; exact (hev9 k' hk').2.1,
        by rw [hk10 3 (by omega) (by omega) (by omega) (by omega)]; exact (hev9 k' hk').2.2.1,
        by rw [hk10 4 (by omega) (by omega) (by omega) (by omega)]; exact (hev9 k' hk').2.2.2.1,
        ?_, ?_, ?_⟩
      · simp only [s10, stepPlayerState_eq]; rw [hsy.2.2.1]
        rintro (h | h | h) <;> rcases hg9'.2.2 _ h with ⟨m, _, heq⟩ <;>
          have h2 := (Prod.mk.inj heq).2 <;> omega
      · simp only [s10, stepPlayerState_eq]; rw [hsy.2.2.2]
        rintro (h | h) <;> rcases hg9'.2.2 _ h with ⟨m, _, heq⟩ <;>
          have h1 := (Prod.mk.inj heq).1 <;> omega
      · simp only [s10, stepPlayerState_eq]; rw [hsy.2.1]
        rw [List.count_pos_iff.symm, hg9'.2.1 k' hk']
    · simp only [s10, stepPlayerState_eq]; exact hoE10 k' hk' hkk'
  -- Steps 10..16: 17 -> 24
  obtain ⟨s11, hr11, hx11, hy11, hg11, hev11⟩ := nsmb_gad_player_walk_noCtrl game prob qs' k 17 4 7
    hk (by omega) (by omega) (by omega)
    (fun j hj => by
      rw [show 16 + 96 * k + 17 + j + 1 = 16 + 96 * k + (18 + j) by omega,
        nsmbTileAt_gad prob k (18 + j) 4 hk (by omega) (by omega)]
      exact nsmbGadTile_inc_y4_air k (18 + j) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega))
    (fun j hj c hc hp hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hp hcx <;> first | exact Bool.noConfusion hp | omega)
    s10 hx10 hy10 hg10' hev10
  exact ⟨s11, nsmbReaches_trans hr_to_7 (nsmbReaches_trans hr8 (nsmbReaches_trans hr9
    (nsmbReaches_trans hr10 hr11))), by omega, hy11, hg11, hev11⟩


end NsmbIncDec

end Papers.arxiv_2405_10546
