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
# NSMB Soundness Enemy Step Helpers and First Moves (Section 3, Theorem 3.1)

This module provides shared controller, blocking, location, and gadget-preservation lemmas for
Goomba moves in `compileToNsmb`, and proves preservation for moves `(1,1)->(2,1)`, `(2,1)<->(3,1)`,
and `(3,1)->(4,1)`.
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbSoundnessEnemyBase

theorem enemy_applyCtrls_eq_self (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k₀ gx gy : ℕ) (_hgx : gx ≤ 6) (_hgy : gy ≤ 1) (hne41 : gx ≠ 4 ∨ gy ≠ 1) (evs : List ℕ) :
    applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + gx) gy evs = evs := by
  apply applyCtrls_eq_self_of_none
  intro c hc hp hcx hcy
  simp only [compileToNsmb_eq] at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (⟨k', _, hc'⟩ | ⟨_, _, _, _, hc'⟩) | ⟨c', _, r', _, hc'⟩
  · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hp hcx hcy
    all_goals first | exact Bool.noConfusion hp | (rcases hne41 with h | h <;> omega)
  · simp only [nsmbOneWayCtrls_eq] at hc'
    split_ifs at hc' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
      rcases hc' with rfl | rfl <;> dsimp only at hcy <;> omega
  · simp only [nsmbCellXoverCtrls_eq] at hc'
    split_ifs at hc'
    · simp at hc'
    · simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl <;> dsimp only at hcy <;> omega
    · simp at hc'
    · simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl <;> dsimp only at hcy <;> omega
    · simp at hc'
    · simp at hc'

theorem gad_tile_blocking_solid_absurd (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (evs : List ℕ) (k₀ gx y : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hgx : gx < 16) (hy : y < 16)
    (hsol : nsmbGadTile k₀ gx y = .solid)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) evs (16 + 96 * k₀ + gx, y) = false) :
    False := by
  rw [nsmbTileBlocking_compile, Bool.or_eq_false_iff, Bool.not_eq_false',
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hopen
  rw [nsmbTileAt_gad prob k₀ gx y hk₀ (by omega) hy, hsol] at hopen
  exact Bool.noConfusion hopen.2

theorem gad_tile_blocking_21 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (evs : List ℕ) (k₀ : ℕ) (hk₀ : k₀ < prob.system.gadgets.length)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) evs (16 + 96 * k₀ + 2, 1) = false) :
    evGad k₀ 1 ∈ evs := by
  rw [nsmbTileBlocking_compile, Bool.or_eq_false_iff, Bool.not_eq_false',
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hopen
  rw [nsmbTileAt_gad prob k₀ 2 1 hk₀ (by omega) (by omega)] at hopen
  have ht : nsmbGadTile k₀ 2 1 = openWhenTrue (evGad k₀ 1) := by simp [nsmbGadTile_eq]
  rw [ht, openWhenTrue_eq, nsmbIsSolidTile_eq] at hopen
  by_contra hn
  simp [hn] at hopen

theorem gad_tile_blocking_50 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (evs : List ℕ) (k₀ : ℕ) (hk₀ : k₀ < prob.system.gadgets.length)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) evs (16 + 96 * k₀ + 5, 0) = false) :
    evGad k₀ 4 ∈ evs := by
  rw [nsmbTileBlocking_compile, Bool.or_eq_false_iff, Bool.not_eq_false',
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hopen
  rw [nsmbTileAt_gad prob k₀ 5 0 hk₀ (by omega) (by omega)] at hopen
  have ht : nsmbGadTile k₀ 5 0 = openWhenTrue (evGad k₀ 4) := by simp [nsmbGadTile_eq]
  rw [ht, openWhenTrue_eq, nsmbIsSolidTile_eq] at hopen
  by_contra hn
  simp [hn] at hopen

theorem enemy_evs_nonGad_preserves (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (gs' : List (ℕ × ℕ)) (nx ny : ℕ)
    (hy : ny < 16) (evs : List ℕ) (ev : ℕ)
    (hne : ∀ k < prob.system.gadgets.length, ∀ s < 12, ev ≠ evGad k s) :
    ev ∈ syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false nx ny evs) ↔ ev ∈ evs := by
  rw [mem_syncZones_nonGadZone game prob gs' _ ev
    (fun k hk => ⟨hne k hk 6 (by omega), hne k hk 7 (by omega), hne k hk 8 (by omega)⟩)]
  exact mem_applyCtrls_nonEvGad_of_y_lt_16 game prob false nx ny hy evs ev hne

theorem enemy_evs_other_k_preserves (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (gs' : List (ℕ × ℕ)) (k₀ nx₀ ny : ℕ)
    (hnx₀ : nx₀ < 96) (hy : ny < 16) (evs : List ℕ)
    (k : ℕ) (hk : k < prob.system.gadgets.length) (hkne : k ≠ k₀) (slot : ℕ)
    (hs : slot < 12) (h6 : slot ≠ 6) (h7 : slot ≠ 7) (h8 : slot ≠ 8) :
    evGad k slot ∈ syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny evs) ↔
      evGad k slot ∈ evs := by
  rw [mem_syncZones_nonGadZone game prob gs' _ _ (fun k' _ =>
    ⟨fun h => h6 (evGad_inj hs (by omega) h).2,
     fun h => h7 (evGad_inj hs (by omega) h).2,
     fun h => h8 (evGad_inj hs (by omega) h).2⟩)]
  exact mem_applyCtrls_enemy_other_k game prob (16 + 96 * k₀ + nx₀) ny k hy evs hk
    (fun gx _ heq => by omega) slot hs

theorem enemy_loc_preserves (_game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ : ℕ) (_hk₀ : k₀ < prob.system.gadgets.length)
    (gs' : List (ℕ × ℕ)) (evs' : List ℕ)
    (hloc : NsmbLocSound prob qs v s)
    (hevs_other : ∀ k' < prob.system.gadgets.length, k' ≠ k₀ → ∀ slot < 12,
      slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k' slot ∈ evs' ↔ evGad k' slot ∈ s.activeEvents))
    (hevs_keep : ∀ slot ∈ [9, 10, 11], evGad k₀ slot ∈ evs' ↔ evGad k₀ slot ∈ s.activeEvents)
    (hevs_non : ∀ ev : ℕ, (∀ k < prob.system.gadgets.length, ∀ slot < 12, ev ≠ evGad k slot) →
      (ev ∈ evs' ↔ ev ∈ s.activeEvents))
    (hgs_other : ∀ k' < prob.system.gadgets.length, k' ≠ k₀ → ∀ gx gy : ℕ, gx ≤ 6 →
      gs'.count (16 + 96 * k' + gx, gy) = s.goombas.count (16 + 96 * k' + gx, gy))
    (hinc_keep : s.py = 4 → 16 + 96 * k₀ + 14 ≤ s.px → s.px ≤ 16 + 96 * k₀ + 16 →
      (IncPreState qs k₀ s → IncPreState qs k₀ (NsmbState.mk s.px s.py gs' evs')) ∧
      (IncPostState qs k₀ s → IncPostState qs k₀ (NsmbState.mk s.px s.py gs' evs')))
    (hdec_keep : s.py = 12 → 16 + 96 * k₀ + 79 ≤ s.px → s.px ≤ 16 + 96 * k₀ + 81 →
      (DecPreState qs k₀ s → DecPreState qs k₀ (NsmbState.mk s.px s.py gs' evs')) ∧
      (DecPostState qs k₀ s → DecPostState qs k₀ (NsmbState.mk s.px s.py gs' evs'))) :
    NsmbLocSound prob qs v (NsmbState.mk s.px s.py gs' evs') := by
  have hevPort : ∀ k < prob.system.gadgets.length, ∀ idx < 6,
      (evPortOW prob k idx ∈ evs' ↔ evPortOW prob k idx ∈ s.activeEvents) :=
    fun k _ idx _ => hevs_non _ fun k' hk' slot hslot =>
      (evGad_ne_evPortOW prob hk' hslot k idx).symm
  have hevXov : ∀ c r : ℕ, (evXover prob c r ∈ evs' ↔ evXover prob c r ∈ s.activeEvents) :=
    fun c r => hevs_non _ fun k' hk' slot hslot => (evGad_ne_evXover prob hk' hslot c r).symm
  have hevKeep' : ∀ k < prob.system.gadgets.length, ∀ slot ∈ [9, 10, 11],
      (evGad k slot ∈ evs' ↔ evGad k slot ∈ s.activeEvents) := by
    intro k hk slot hsl
    by_cases heq : k = k₀
    · subst heq; exact hevs_keep slot hsl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
      rcases hsl with rfl | rfl | rfl
      · exact hevs_other k hk heq 9 (by omega) (by omega) (by omega) (by omega)
      · exact hevs_other k hk heq 10 (by omega) (by omega) (by omega) (by omega)
      · exact hevs_other k hk heq 11 (by omega) (by omega) (by omega) (by omega)
  refine ⟨hloc.1, hloc.2.1, hloc.2.2.1, hloc.2.2.2.1, ?_, ?_⟩
  · intro k hk idx hi
    rw [hevPort k hk idx hi]
    simpa only [GridDownCond_eq, hevXov] using hloc.2.2.2.2.1 k hk idx hi
  · have hloc' := hloc.2.2.2.2.2
    dsimp only at hloc' ⊢
    by_cases hpy16 : s.py < 16
    · simp only [hpy16, ↓reduceIte] at hloc' ⊢
      rcases hloc' with ⟨hpx1, hpx2, hloc'⟩
      refine ⟨hpx1, hpx2, ?_⟩
      rcases hloc' with h | h | h | h | h | h | h | h | h | h
      · left; exact h
      · right; left
        refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hgx => ?_⟩
        rw [hevKeep' _ (by omega) 9 (by simp)]; exact h.2.2.2.2 hgx
      · right; right; left
        refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
        let k := (s.px / 16 - 1) / 6
        have hk : k < prob.system.gadgets.length := by omega
        by_cases hkeq : k = k₀
        · have hkinc := hinc_keep h.1 (by dsimp [k] at hkeq; rw [← hkeq]; omega)
            (by dsimp [k] at hkeq; rw [← hkeq]; omega)
          rcases h.2.2.2 with ⟨hv, hpre⟩ | ⟨hv, hpost⟩
          · left; refine ⟨hv, ?_⟩; dsimp [k] at hkeq; rw [hkeq] at hpre ⊢; exact hkinc.1 hpre
          · right; refine ⟨hv, ?_⟩; dsimp [k] at hkeq; rw [hkeq] at hpost ⊢; exact hkinc.2 hpost
        · have ho0 := hevs_other k hk hkeq 0 (by omega) (by omega) (by omega) (by omega)
          have ho1 := hevs_other k hk hkeq 1 (by omega) (by omega) (by omega) (by omega)
          have ho2 := hevs_other k hk hkeq 2 (by omega) (by omega) (by omega) (by omega)
          have ho3 := hevs_other k hk hkeq 3 (by omega) (by omega) (by omega) (by omega)
          have ho4 := hevs_other k hk hkeq 4 (by omega) (by omega) (by omega) (by omega)
          have ho9 := hevs_other k hk hkeq 9 (by omega) (by omega) (by omega) (by omega)
          have hcInc : cIncGoombas k gs' = cIncGoombas k s.goombas := by
            simp only [cIncGoombas_eq]
            rw [hgs_other k hk hkeq 2 1 (by omega), hgs_other k hk hkeq 3 1 (by omega),
              hgs_other k hk hkeq 4 1 (by omega)]
          have hcDec : cDecGoombas k gs' = cDecGoombas k s.goombas := by
            simp only [cDecGoombas_eq]
            rw [hgs_other k hk hkeq 5 0 (by omega), hgs_other k hk hkeq 6 0 (by omega)]
          have hc40 : gs'.count (16 + 96 * k + 4, 0) = s.goombas.count (16 + 96 * k + 4, 0) :=
            hgs_other k hk hkeq 4 0 (by omega)
          have hc41 : gs'.count (16 + 96 * k + 4, 1) = s.goombas.count (16 + 96 * k + 4, 1) :=
            hgs_other k hk hkeq 4 1 (by omega)
          rcases h.2.2.2 with ⟨hv, hpre⟩ | ⟨hv, hpost⟩
          · left; refine ⟨hv, ?_⟩
            simp only [IncPreState_eq] at hpre ⊢
            rw [hcDec, hcInc, hc40, hc41, ho0, ho1, ho2, ho3, ho4, ho9]
            exact hpre
          · right; refine ⟨hv, ?_⟩
            simp only [IncPostState_eq] at hpost ⊢
            rw [hcInc, hcDec, hc40, ho0, ho1, ho3, ho4, ho9]
            exact hpost
      · right; right; right; left; exact h
      · right; right; right; right; left; exact h
      · right; right; right; right; right; left
        refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hgx => ?_⟩
        rw [hevKeep' _ (by omega) 10 (by simp)]; exact h.2.2.2.2.2 hgx
      · right; right; right; right; right; right; left; exact h
      · right; right; right; right; right; right; right; left
        refine ⟨h.1, h.2.1, fun hgx => ?_⟩
        rw [hevKeep' _ (by omega) 11 (by simp)]; exact h.2.2 hgx
      · right; right; right; right; right; right; right; right; left
        refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
        let k := (s.px / 16 - 1) / 6
        have hk : k < prob.system.gadgets.length := by omega
        by_cases hkeq : k = k₀
        · have hkdec := hdec_keep h.1 (by dsimp [k] at hkeq; rw [← hkeq]; omega)
            (by dsimp [k] at hkeq; rw [← hkeq]; omega)
          rcases h.2.2.2 with ⟨hv, hpre⟩ | ⟨hv, hpost⟩
          · left; refine ⟨hv, ?_⟩; dsimp [k] at hkeq; rw [hkeq] at hpre ⊢; exact hkdec.1 hpre
          · right; refine ⟨hv, ?_⟩; dsimp [k] at hkeq; rw [hkeq] at hpost ⊢; exact hkdec.2 hpost
        · have ho0 := hevs_other k hk hkeq 0 (by omega) (by omega) (by omega) (by omega)
          have ho1 := hevs_other k hk hkeq 1 (by omega) (by omega) (by omega) (by omega)
          have ho3 := hevs_other k hk hkeq 3 (by omega) (by omega) (by omega) (by omega)
          have ho4 := hevs_other k hk hkeq 4 (by omega) (by omega) (by omega) (by omega)
          have ho5 := hevs_other k hk hkeq 5 (by omega) (by omega) (by omega) (by omega)
          have ho11 := hevs_other k hk hkeq 11 (by omega) (by omega) (by omega) (by omega)
          have hcInc : cIncGoombas k gs' = cIncGoombas k s.goombas := by
            simp only [cIncGoombas_eq]
            rw [hgs_other k hk hkeq 2 1 (by omega), hgs_other k hk hkeq 3 1 (by omega),
              hgs_other k hk hkeq 4 1 (by omega)]
          have hcDec : cDecGoombas k gs' = cDecGoombas k s.goombas := by
            simp only [cDecGoombas_eq]
            rw [hgs_other k hk hkeq 5 0 (by omega), hgs_other k hk hkeq 6 0 (by omega)]
          have hc40 : gs'.count (16 + 96 * k + 4, 0) = s.goombas.count (16 + 96 * k + 4, 0) :=
            hgs_other k hk hkeq 4 0 (by omega)
          rcases h.2.2.2 with ⟨hv, hpre⟩ | ⟨hv, hpost⟩
          · left; refine ⟨hv, ?_⟩
            simp only [DecPreState_eq] at hpre ⊢
            rw [hcInc, hcDec, hc40, ho0, ho1, ho3, ho4, ho5, ho11]
            exact hpre
          · right; refine ⟨hv, ?_⟩
            simp only [DecPostState_eq] at hpost ⊢
            rw [hcInc, hcDec, hc40, ho0, ho1, ho3, ho4, ho11]
            exact hpost
      · right; right; right; right; right; right; right; right; right; exact h
    · simp only [hpy16, ↓reduceIte] at hloc' ⊢
      split_ifs at hloc' ⊢
      · exact hloc'
      · exact hloc'
      · exact hloc'
      · rw [hevPort ((s.px / 16 - 1) / 6) (by omega) ((s.px / 16 - 1) % 6)
          (Nat.mod_lt _ (by omega))]
        exact hloc'
      · rw [hevXov (s.px / 16) (s.py / 16),
          hevKeep' ((s.px / 16 - 1) / 6) (by omega) 9 (by simp),
          hevKeep' ((s.px / 16 - 1) / 6) (by omega) 10 (by simp),
          hevKeep' ((s.px / 16 - 1) / 6) (by omega) 11 (by simp),
          hevPort ((s.px / 16 - 1) / 6) (by omega) ((s.px / 16 - 1) % 6)
            (Nat.mod_lt _ (by omega))]
        exact hloc'
      · exact hloc'
      · rw [hevXov (s.px / 16) (s.py / 16)]
        exact hloc'
      · exact hloc'
      · exact hloc'
      · exact hloc'

theorem enemy_other_gad_preserves (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (k₀ : ℕ) (gs' : List (ℕ × ℕ)) (evs₁ : List ℕ)
    (hgad : NsmbGadSound prob qs s)
    (hevs_other : ∀ k' < prob.system.gadgets.length, k' ≠ k₀ → ∀ slot < 12,
      slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k' slot ∈ syncZones (compileToNsmb game prob).zones gs' evs₁ ↔
        evGad k' slot ∈ s.activeEvents))
    (hgs_other : ∀ k' < prob.system.gadgets.length, k' ≠ k₀ → ∀ gx gy : ℕ, gx ≤ 6 →
      gs'.count (16 + 96 * k' + gx, gy) = s.goombas.count (16 + 96 * k' + gx, gy)) :
    ∀ k < prob.system.gadgets.length, k ≠ k₀ →
      let evs' := syncZones (compileToNsmb game prob).zones gs' evs₁
      let x0 := 16 + 96 * k
      gs'.count (x0 + 1, 1) ≤ 1 ∧ gs'.count (x0 + 2, 1) ≤ 1 ∧
      gs'.count (x0 + 3, 1) ≤ 1 ∧ gs'.count (x0 + 4, 1) ≤ 1 ∧
      gs'.count (x0 + 5, 0) ≤ 1 ∧ gs'.count (x0 + 6, 0) ≤ 1 ∧
      (evGad k 6 ∈ evs' ↔ (x0 + 4, 0) ∈ gs') ∧
      (evGad k 7 ∈ evs' ↔ (x0 + 2, 1) ∈ gs' ∨ (x0 + 3, 1) ∈ gs' ∨ (x0 + 4, 1) ∈ gs') ∧
      (evGad k 8 ∈ evs' ↔ (x0 + 5, 0) ∈ gs' ∨ (x0 + 6, 0) ∈ gs') ∧
      (evGad k 9 ∈ evs' →
        (s.py = 4 ∧ (s.px = x0 + 8 ∨ s.px = x0 + 9 ∨ s.px = x0 + 10)) ∨
        (s.py < 16 ∧ s.px = x0 + 8 ∧ 4 ≤ s.py) ∨
        (16 ≤ s.py ∧ s.px / 16 = 1 + 6 * k ∧
          let tgt0 := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port .incIn
          s.py / 16 < tgt0 + 1 ∨ (s.py / 16 = tgt0 + 1 ∧ s.py % 16 ≤ 5))) ∧
      (evGad k 10 ∈ evs' →
        (s.py = 8 ∧ (s.px = x0 + 40 ∨ s.px = x0 + 41 ∨ s.px = x0 + 42 ∨ s.px = x0 + 43)) ∨
        (s.py < 16 ∧ s.px = x0 + 40 ∧ 8 ≤ s.py) ∨
        (16 ≤ s.py ∧ s.px / 16 = 1 + 6 * k + 2 ∧
          let tgt2 := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port .pzIn
          s.py / 16 < tgt2 + 1 ∨ (s.py / 16 = tgt2 + 1 ∧ s.py % 16 ≤ 5))) ∧
      (evGad k 11 ∈ evs' →
        (s.py = 12 ∧ (s.px = x0 + 72 ∨ s.px = x0 + 73 ∨ s.px = x0 + 74 ∨ s.px = x0 + 75)) ∨
        (s.py < 16 ∧ s.px = x0 + 72 ∧ 12 ≤ s.py) ∨
        (16 ≤ s.py ∧ s.px / 16 = 1 + 6 * k + 4 ∧
          let tgt4 := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port .decNZIn
          s.py / 16 < tgt4 + 1 ∨ (s.py / 16 = tgt4 + 1 ∧ s.py % 16 ≤ 5))) ∧
      (if s.py = 4 ∧ x0 + 11 ≤ s.px ∧ s.px ≤ x0 + 16 then
        IncPreState qs k (NsmbState.mk s.px s.py gs' evs') ∨
          IncPostState qs k (NsmbState.mk s.px s.py gs' evs')
       else if s.py = 12 ∧ x0 + 76 ≤ s.px ∧ s.px ≤ x0 + 81 then
        DecPreState qs k (NsmbState.mk s.px s.py gs' evs') ∨
          DecPostState qs k (NsmbState.mk s.px s.py gs' evs')
       else GadIdleState qs k (NsmbState.mk s.px s.py gs' evs')) := by
  intro k hk hne
  have hkold := hgad.2.2 k hk
  have hze := mem_syncZones_gad_zone_eval game prob gs' evs₁ hk
  have ho0 := hevs_other k hk hne 0 (by omega) (by omega) (by omega) (by omega)
  have ho1 := hevs_other k hk hne 1 (by omega) (by omega) (by omega) (by omega)
  have ho2 := hevs_other k hk hne 2 (by omega) (by omega) (by omega) (by omega)
  have ho3 := hevs_other k hk hne 3 (by omega) (by omega) (by omega) (by omega)
  have ho4 := hevs_other k hk hne 4 (by omega) (by omega) (by omega) (by omega)
  have ho5 := hevs_other k hk hne 5 (by omega) (by omega) (by omega) (by omega)
  have ho9 := hevs_other k hk hne 9 (by omega) (by omega) (by omega) (by omega)
  have ho10 := hevs_other k hk hne 10 (by omega) (by omega) (by omega) (by omega)
  have ho11 := hevs_other k hk hne 11 (by omega) (by omega) (by omega) (by omega)
  have hcInc : cIncGoombas k gs' = cIncGoombas k s.goombas := by
    simp only [cIncGoombas_eq]
    rw [hgs_other k hk hne 2 1 (by omega), hgs_other k hk hne 3 1 (by omega),
      hgs_other k hk hne 4 1 (by omega)]
  have hcDec : cDecGoombas k gs' = cDecGoombas k s.goombas := by
    simp only [cDecGoombas_eq]
    rw [hgs_other k hk hne 5 0 (by omega), hgs_other k hk hne 6 0 (by omega)]
  have hc40 : gs'.count (16 + 96 * k + 4, 0) = s.goombas.count (16 + 96 * k + 4, 0) :=
    hgs_other k hk hne 4 0 (by omega)
  have hc41 : gs'.count (16 + 96 * k + 4, 1) = s.goombas.count (16 + 96 * k + 4, 1) :=
    hgs_other k hk hne 4 1 (by omega)
  refine ⟨by rw [hgs_other k hk hne 1 1 (by omega)]; exact hkold.1,
    by rw [hgs_other k hk hne 2 1 (by omega)]; exact hkold.2.1,
    by rw [hgs_other k hk hne 3 1 (by omega)]; exact hkold.2.2.1,
    by rw [hc41]; exact hkold.2.2.2.1,
    by rw [hgs_other k hk hne 5 0 (by omega)]; exact hkold.2.2.2.2.1,
    by rw [hgs_other k hk hne 6 0 (by omega)]; exact hkold.2.2.2.2.2.1,
    hze.1, hze.2.1, hze.2.2,
    fun hm => hkold.2.2.2.2.2.2.2.2.2.1 (ho9.1 hm),
    fun hm => hkold.2.2.2.2.2.2.2.2.2.2.1 (ho10.1 hm),
    fun hm => hkold.2.2.2.2.2.2.2.2.2.2.2.1 (ho11.1 hm), ?_⟩
  have hkrest := hkold.2.2.2.2.2.2.2.2.2.2.2.2
  split_ifs at hkrest ⊢
  · rcases hkrest with hpre | hpost
    · left; simp only [IncPreState_eq] at hpre ⊢
      rw [hcDec, hcInc, hc40, hc41, ho0, ho1, ho2, ho3, ho4, ho9]
      exact hpre
    · right; simp only [IncPostState_eq] at hpost ⊢
      rw [hcInc, hcDec, hc40, ho0, ho1, ho3, ho4, ho9]
      exact hpost
  · rcases hkrest with hpre | hpost
    · left; simp only [DecPreState_eq] at hpre ⊢
      rw [hcInc, hcDec, hc40, ho0, ho1, ho3, ho4, ho5, ho11]
      exact hpre
    · right; simp only [DecPostState_eq] at hpost ⊢
      rw [hcInc, hcDec, hc40, ho0, ho1, ho3, ho4, ho11]
      exact hpost
  · simp only [GadIdleState_eq] at hkrest ⊢
    rw [hcInc, hcDec, hc40, ho0, ho1, ho3, ho4]
    exact hkrest

theorem enemy_set_step_common (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (i k₀ gx₀ nx₀ ny₀ : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hi : i < s.goombas.length)
    (hget : ∃ gy₀, s.goombas[i] = (16 + 96 * k₀ + gx₀, gy₀))
    (_hgx₀ : gx₀ ≤ 6) (hnx₀ : nx₀ ≤ 6) (hny₀ : ny₀ ≤ 1)
    (hgt : GadGoTile k₀ (16 + 96 * k₀ + nx₀, ny₀))
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
    (hk0_cnt :
      let gs' := s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)
      let evs' := syncZones (compileToNsmb game prob).zones gs'
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents)
      let x0 := 16 + 96 * k₀
      gs'.count (x0 + 1, 1) ≤ 1 ∧ gs'.count (x0 + 2, 1) ≤ 1 ∧
      gs'.count (x0 + 3, 1) ≤ 1 ∧ gs'.count (x0 + 4, 1) ≤ 1 ∧
      gs'.count (x0 + 5, 0) ≤ 1 ∧ gs'.count (x0 + 6, 0) ≤ 1 ∧
      (evGad k₀ 9 ∈ evs' →
        (s.py = 4 ∧ (s.px = x0 + 8 ∨ s.px = x0 + 9 ∨ s.px = x0 + 10)) ∨
        (s.py < 16 ∧ s.px = x0 + 8 ∧ 4 ≤ s.py) ∨
        (16 ≤ s.py ∧ s.px / 16 = 1 + 6 * k₀ ∧
          let tgt0 := (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .incIn
          s.py / 16 < tgt0 + 1 ∨ (s.py / 16 = tgt0 + 1 ∧ s.py % 16 ≤ 5))) ∧
      (evGad k₀ 10 ∈ evs' →
        (s.py = 8 ∧ (s.px = x0 + 40 ∨ s.px = x0 + 41 ∨ s.px = x0 + 42 ∨ s.px = x0 + 43)) ∨
        (s.py < 16 ∧ s.px = x0 + 40 ∧ 8 ≤ s.py) ∨
        (16 ≤ s.py ∧ s.px / 16 = 1 + 6 * k₀ + 2 ∧
          let tgt2 := (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .pzIn
          s.py / 16 < tgt2 + 1 ∨ (s.py / 16 = tgt2 + 1 ∧ s.py % 16 ≤ 5))) ∧
      (evGad k₀ 11 ∈ evs' →
        (s.py = 12 ∧ (s.px = x0 + 72 ∨ s.px = x0 + 73 ∨ s.px = x0 + 74 ∨ s.px = x0 + 75)) ∨
        (s.py < 16 ∧ s.px = x0 + 72 ∧ 12 ≤ s.py) ∨
        (16 ≤ s.py ∧ s.px / 16 = 1 + 6 * k₀ + 4 ∧
          let tgt4 := (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .decNZIn
          s.py / 16 < tgt4 + 1 ∨ (s.py / 16 = tgt4 + 1 ∧ s.py % 16 ≤ 5))) ∧
      (if s.py = 4 ∧ x0 + 11 ≤ s.px ∧ s.px ≤ x0 + 16 then
        IncPreState qs k₀ (NsmbState.mk s.px s.py gs' evs') ∨
          IncPostState qs k₀ (NsmbState.mk s.px s.py gs' evs')
       else if s.py = 12 ∧ x0 + 76 ≤ s.px ∧ s.px ≤ x0 + 81 then
        DecPreState qs k₀ (NsmbState.mk s.px s.py gs' evs') ∨
          DecPostState qs k₀ (NsmbState.mk s.px s.py gs' evs')
       else GadIdleState qs k₀ (NsmbState.mk s.px s.py gs' evs')))
    (hevs_keep : ∀ slot ∈ [9, 10, 11],
      evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones
        (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀))
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents) ↔
        evGad k₀ slot ∈ s.activeEvents)
    (hinc_keep : s.py = 4 → 16 + 96 * k₀ + 14 ≤ s.px → s.px ≤ 16 + 96 * k₀ + 16 →
      let gs' := s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)
      let evs' := syncZones (compileToNsmb game prob).zones gs'
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents)
      (IncPreState qs k₀ s → IncPreState qs k₀ (NsmbState.mk s.px s.py gs' evs')) ∧
      (IncPostState qs k₀ s → IncPostState qs k₀ (NsmbState.mk s.px s.py gs' evs')))
    (hdec_keep : s.py = 12 → 16 + 96 * k₀ + 79 ≤ s.px → s.px ≤ 16 + 96 * k₀ + 81 →
      let gs' := s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)
      let evs' := syncZones (compileToNsmb game prob).zones gs'
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents)
      (DecPreState qs k₀ s → DecPreState qs k₀ (NsmbState.mk s.px s.py gs' evs')) ∧
      (DecPostState qs k₀ s → DecPostState qs k₀ (NsmbState.mk s.px s.py gs' evs'))) :
    let gs' := s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)
    let evs' := syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs') := by
  let gs' := s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)
  let evs₁ := applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents
  let evs' := syncZones (compileToNsmb game prob).zones gs' evs₁
  rcases hget with ⟨gy₀, hget⟩
  have hgs_mem : ∀ p ∈ gs', ∃ k < prob.system.gadgets.length, GadGoTile k p := by
    intro p hp
    rcases List.mem_or_eq_of_mem_set hp with h | rfl
    · exact hgad.2.1 p h
    · exact ⟨k₀, hk₀, hgt⟩
  have hgs_other : ∀ k' < prob.system.gadgets.length, k' ≠ k₀ → ∀ gx gy : ℕ, gx ≤ 6 →
      gs'.count (16 + 96 * k' + gx, gy) = s.goombas.count (16 + 96 * k' + gx, gy) := by
    intro k' _ hne gx gy hgx
    apply count_set_eq_of_ne s.goombas i _ _ hi
    · intro h; rw [hget] at h; have h1 := (Prod.mk.inj h).1; omega
    · intro h; have h1 := (Prod.mk.inj h).1; omega
  have hevs_other : ∀ k' < prob.system.gadgets.length, k' ≠ k₀ → ∀ slot < 12,
      slot ≠ 6 → slot ≠ 7 → slot ≠ 8 → (evGad k' slot ∈ evs' ↔ evGad k' slot ∈ s.activeEvents) :=
    fun k' hk' hne slot hslot h6 h7 h8 =>
      enemy_evs_other_k_preserves game prob gs' k₀ nx₀ ny₀ (by omega) (by omega)
        s.activeEvents k' hk' hne slot hslot h6 h7 h8
  have hevs_non : ∀ ev : ℕ, (∀ k < prob.system.gadgets.length, ∀ slot < 12, ev ≠ evGad k slot) →
      (ev ∈ evs' ↔ ev ∈ s.activeEvents) :=
    fun ev hne => enemy_evs_nonGad_preserves game prob gs' (16 + 96 * k₀ + nx₀) ny₀
      (by omega) s.activeEvents ev hne
  refine ⟨qs, v, hr, ⟨hgad.1, hgs_mem, fun k hk => ?_⟩, ?_⟩
  · by_cases heq : k = k₀
    · subst heq
      have hze := mem_syncZones_gad_zone_eval game prob gs' evs₁ hk₀
      exact ⟨hk0_cnt.1, hk0_cnt.2.1, hk0_cnt.2.2.1, hk0_cnt.2.2.2.1, hk0_cnt.2.2.2.2.1,
        hk0_cnt.2.2.2.2.2.1, hze.1, hze.2.1, hze.2.2,
        hk0_cnt.2.2.2.2.2.2.1, hk0_cnt.2.2.2.2.2.2.2.1, hk0_cnt.2.2.2.2.2.2.2.2.1,
        hk0_cnt.2.2.2.2.2.2.2.2.2⟩
    · exact enemy_other_gad_preserves game prob qs s k₀ gs' evs₁ hgad hevs_other
        hgs_other k hk heq
  · exact enemy_loc_preserves game prob qs v s k₀ hk₀ gs' evs' hloc hevs_other hevs_keep
      hevs_non hgs_other hinc_keep hdec_keep

/-- Specialization of `enemy_set_step_common` for Goomba moves in increment-chamber mode. -/
theorem enemy_set_step_inc_mode (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (i k₀ gx₀ nx₀ ny₀ : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hi : i < s.goombas.length)
    (hget : ∃ gy₀, s.goombas[i] = (16 + 96 * k₀ + gx₀, gy₀))
    (hgx₀ : gx₀ ≤ 6) (hnx₀ : nx₀ ≤ 6) (hny₀ : ny₀ ≤ 1)
    (hgt : GadGoTile k₀ (16 + 96 * k₀ + nx₀, ny₀))
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
    (hc1 : (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)).count (16 + 96 * k₀ + 1, 1) ≤ 1)
    (hc2 : (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)).count (16 + 96 * k₀ + 2, 1) ≤ 1)
    (hc3 : (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)).count (16 + 96 * k₀ + 3, 1) ≤ 1)
    (hc4 : (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)).count (16 + 96 * k₀ + 4, 1) ≤ 1)
    (hc5 : (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)).count (16 + 96 * k₀ + 5, 0) ≤ 1)
    (hc6 : (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)).count (16 + 96 * k₀ + 6, 0) ≤ 1)
    (hkeep9 : evGad k₀ 9 ∈ syncZones (compileToNsmb game prob).zones
        (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀))
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents) ↔
      evGad k₀ 9 ∈ s.activeEvents)
    (hkeep10 : evGad k₀ 10 ∈ syncZones (compileToNsmb game prob).zones
        (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀))
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents) ↔
      evGad k₀ 10 ∈ s.activeEvents)
    (hkeep11 : evGad k₀ 11 ∈ syncZones (compileToNsmb game prob).zones
        (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀))
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents) ↔
      evGad k₀ 11 ∈ s.activeEvents)
    (hcham : (IncPreState qs k₀ s → IncPreState qs k₀ (NsmbState.mk s.px s.py
        (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀))
        (syncZones (compileToNsmb game prob).zones
          (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀))
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀
            s.activeEvents)))) ∧
      ¬IncPostState qs k₀ s)
    (hnd1 : ¬DecPreState qs k₀ s) (hnd2 : ¬DecPostState qs k₀ s)
    (hni : ¬GadIdleState qs k₀ s) :
    let gs' := s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)
    let evs' := syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs') := by
  have hkold := hgad.2.2 k₀ hk₀
  apply enemy_set_step_common game prob qs v s i k₀ gx₀ nx₀ ny₀ hk₀ hi hget hgx₀ hnx₀ hny₀ hgt
    hgad hloc hr
  · refine ⟨hc1, hc2, hc3, hc4, hc5, hc6,
      fun hm => hkold.2.2.2.2.2.2.2.2.2.1 (hkeep9.1 hm),
      fun hm => hkold.2.2.2.2.2.2.2.2.2.2.1 (hkeep10.1 hm),
      fun hm => hkold.2.2.2.2.2.2.2.2.2.2.2.1 (hkeep11.1 hm), ?_⟩
    have hkrest := hkold.2.2.2.2.2.2.2.2.2.2.2.2
    split_ifs at hkrest ⊢ with hca hcb
    · rcases hkrest with hpre | hpost
      · left; exact hcham.1 hpre
      · exact absurd hpost hcham.2
    · rcases hkrest with hpre | hpost
      · exact absurd hpre hnd1
      · exact absurd hpost hnd2
    · exact absurd hkrest hni
  · intro slot hsl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
    rcases hsl with rfl | rfl | rfl
    · exact hkeep9
    · exact hkeep10
    · exact hkeep11
  · intro _ _ _; exact ⟨hcham.1, fun hp => absurd hp hcham.2⟩
  · intro hy hx1 hx2
    have hkrest := hkold.2.2.2.2.2.2.2.2.2.2.2.2
    split_ifs at hkrest with hna' hc2'
    · rw [hy] at hna'; omega
    · rcases hkrest with hpre | hpost
      · exact absurd hpre hnd1
      · exact absurd hpost hnd2
    · exfalso; apply hc2'; exact ⟨hy, by omega, hx2⟩

/-- Specialization of `enemy_set_step_common` for Goomba moves in decrement-chamber mode. -/
theorem enemy_set_step_dec_mode (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (i k₀ gx₀ nx₀ ny₀ : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hi : i < s.goombas.length)
    (hget : ∃ gy₀, s.goombas[i] = (16 + 96 * k₀ + gx₀, gy₀))
    (hgx₀ : gx₀ ≤ 6) (hnx₀ : nx₀ ≤ 6) (hny₀ : ny₀ ≤ 1)
    (hgt : GadGoTile k₀ (16 + 96 * k₀ + nx₀, ny₀))
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
    (hc1 : (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)).count (16 + 96 * k₀ + 1, 1) ≤ 1)
    (hc2 : (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)).count (16 + 96 * k₀ + 2, 1) ≤ 1)
    (hc3 : (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)).count (16 + 96 * k₀ + 3, 1) ≤ 1)
    (hc4 : (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)).count (16 + 96 * k₀ + 4, 1) ≤ 1)
    (hc5 : (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)).count (16 + 96 * k₀ + 5, 0) ≤ 1)
    (hc6 : (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)).count (16 + 96 * k₀ + 6, 0) ≤ 1)
    (hkeep9 : evGad k₀ 9 ∈ syncZones (compileToNsmb game prob).zones
        (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀))
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents) ↔
      evGad k₀ 9 ∈ s.activeEvents)
    (hkeep10 : evGad k₀ 10 ∈ syncZones (compileToNsmb game prob).zones
        (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀))
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents) ↔
      evGad k₀ 10 ∈ s.activeEvents)
    (hkeep11 : evGad k₀ 11 ∈ syncZones (compileToNsmb game prob).zones
        (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀))
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents) ↔
      evGad k₀ 11 ∈ s.activeEvents)
    (hcham : (DecPreState qs k₀ s → DecPreState qs k₀ (NsmbState.mk s.px s.py
        (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀))
        (syncZones (compileToNsmb game prob).zones
          (s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀))
          (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀
            s.activeEvents)))) ∧
      ¬DecPostState qs k₀ s)
    (hni1 : ¬IncPreState qs k₀ s) (hni2 : ¬IncPostState qs k₀ s)
    (hni : ¬GadIdleState qs k₀ s) :
    let gs' := s.goombas.set i (16 + 96 * k₀ + nx₀, ny₀)
    let evs' := syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) ny₀ s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs') := by
  have hkold := hgad.2.2 k₀ hk₀
  apply enemy_set_step_common game prob qs v s i k₀ gx₀ nx₀ ny₀ hk₀ hi hget hgx₀ hnx₀ hny₀ hgt
    hgad hloc hr
  · refine ⟨hc1, hc2, hc3, hc4, hc5, hc6,
      fun hm => hkold.2.2.2.2.2.2.2.2.2.1 (hkeep9.1 hm),
      fun hm => hkold.2.2.2.2.2.2.2.2.2.2.1 (hkeep10.1 hm),
      fun hm => hkold.2.2.2.2.2.2.2.2.2.2.2.1 (hkeep11.1 hm), ?_⟩
    have hkrest := hkold.2.2.2.2.2.2.2.2.2.2.2.2
    split_ifs at hkrest ⊢ with hca hcb
    · rcases hkrest with hpre | hpost
      · exact absurd hpre hni1
      · exact absurd hpost hni2
    · rcases hkrest with hpre | hpost
      · left; exact hcham.1 hpre
      · exact absurd hpost hcham.2
    · exact absurd hkrest hni
  · intro slot hsl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
    rcases hsl with rfl | rfl | rfl
    · exact hkeep9
    · exact hkeep10
    · exact hkeep11
  · intro hy hx1 hx2
    have hkrest := hkold.2.2.2.2.2.2.2.2.2.2.2.2
    split_ifs at hkrest with hc1'
    · rcases hkrest with hpre | hpost
      · exact absurd hpre hni1
      · exact absurd hpost hni2
    all_goals (exfalso; apply hc1'; exact ⟨hy, by omega, hx2⟩)
  · intro _ _ _; exact ⟨hcham.1, fun hp => absurd hp hcham.2⟩

theorem nsmbSoundInv_enemy_11_21 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (i k₀ : ℕ) (hk₀ : k₀ < prob.system.gadgets.length)
    (hi : i < s.goombas.length) (hget : s.goombas[i] = (16 + 96 * k₀ + 1, 1))
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
      (16 + 96 * k₀ + 2, 1) = false)
    (hocc : (16 + 96 * k₀ + 2, 1) ∉ s.goombas)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩) :
    let gs' := s.goombas.set i (16 + 96 * k₀ + 2, 1)
    let evs' := syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 2) 1 s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs') := by
  have hev1 : evGad k₀ 1 ∈ s.activeEvents :=
    gad_tile_blocking_21 game prob s.activeEvents k₀ hk₀ hopen
  have hkold := hgad.2.2 k₀ hk₀
  have happ : applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 2) 1 s.activeEvents =
      s.activeEvents :=
    enemy_applyCtrls_eq_self game prob k₀ 2 1 (by omega) (by omega) (Or.inl (by omega)) _
  let gs' := s.goombas.set i (16 + 96 * k₀ + 2, 1)
  have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones gs'
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 2) 1 s.activeEvents) ↔
        evGad k₀ slot ∈ s.activeEvents) := by
    intro slot hs h6 h7 h8; rw [happ]
    exact (syncZones_gad_self game prob k₀ hk₀ gs' s.activeEvents).1 slot hs h6 h7 h8
  have h21_0 : s.goombas.count (16 + 96 * k₀ + 2, 1) = 0 := List.count_eq_zero.2 hocc
  have hne_y : ∀ x', gs'.count (16 + 96 * k₀ + x', 0) = s.goombas.count (16 + 96 * k₀ + x', 0) :=
    fun x' => count_set_eq_of_ne s.goombas i _ _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).2; omega)
      (by intro h; have := (Prod.mk.inj h).2; omega)
  have hne_x1 : ∀ x', x' ≠ 1 → x' ≠ 2 →
      gs'.count (16 + 96 * k₀ + x', 1) = s.goombas.count (16 + 96 * k₀ + x', 1) :=
    fun x' h1 h2 => count_set_eq_of_ne s.goombas i _ _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)
      (by intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt11 : gs'.count (16 + 96 * k₀ + 1, 1) ≤ 1 := by
    rw [count_set_sub_one s.goombas i _ _ hi hget (by intro h; have := (Prod.mk.inj h).1; omega)]
    have := hkold.1; omega
  have hcnt21 : gs'.count (16 + 96 * k₀ + 2, 1) ≤ 1 := by
    rw [count_set_add_one s.goombas i _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)]
    omega
  have hdec0 : cDecGoombas k₀ gs' = cDecGoombas k₀ s.goombas := by
    simp only [cDecGoombas_eq]; rw [hne_y 5, hne_y 6]
  have hkeep9 := hev_slot 9 (by omega) (by omega) (by omega) (by omega)
  refine enemy_set_step_inc_mode game prob qs v s i k₀ 1 2 1 hk₀ hi ⟨1, hget⟩ (by omega) (by omega)
    (by omega) (Or.inr (Or.inl rfl)) hgad hloc hr hcnt11 hcnt21
    (by rw [hne_x1 3 (by omega) (by omega)]; exact hkold.2.2.1)
    (by rw [hne_x1 4 (by omega) (by omega)]; exact hkold.2.2.2.1)
    (by rw [hne_y 5]; exact hkold.2.2.2.2.1) (by rw [hne_y 6]; exact hkold.2.2.2.2.2.1)
    hkeep9 (hev_slot 10 (by omega) (by omega) (by omega) (by omega))
    (hev_slot 11 (by omega) (by omega) (by omega) (by omega)) ⟨fun hpre => ?_, fun hpost =>
      hpost.2.2.2.2.2.2.2.1 hev1⟩ (fun h => h.2.2.2.2.2.1 hev1)
    (fun h => h.2.2.2.2.2.2.2.1 hev1) (fun h => h.2.2.2.2.1 hev1)
  simp only [IncPreState_eq] at hpre ⊢
  have hs5 := fun s (hs : s ≤ 4) => hev_slot s (by omega) (by omega) (by omega) (by omega)
  rw [hdec0, hne_y 4, hne_x1 4 (by omega) (by omega),
    hs5 0 (by omega), hs5 1 (by omega), hs5 2 (by omega), hs5 3 (by omega), hs5 4 (by omega),
    hkeep9]
  rcases hpre with ⟨hy, hx1, hx2, hd, h3, h4, h9, hbr⟩
  refine ⟨hy, hx1, hx2, hd, h3, h4, h9, ?_⟩
  rcases hbr with ⟨_, _, hno1, _⟩ | hmid | ⟨hno1, _⟩
  · exact absurd hev1 hno1
  · right; left; exact hmid
  · exact absurd hev1 hno1

theorem nsmbSoundInv_enemy_21_31_swap (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (v : ℕ) (s : NsmbState)
    (i k₀ gx₀ nx₀ : ℕ) (hk₀ : k₀ < prob.system.gadgets.length) (hi : i < s.goombas.length)
    (hgx : gx₀ = 2 ∨ gx₀ = 3) (hnx : nx₀ = 2 ∨ nx₀ = 3) (hne : gx₀ ≠ nx₀)
    (hget : s.goombas[i] = (16 + 96 * k₀ + gx₀, 1))
    (hocc : (16 + 96 * k₀ + nx₀, 1) ∉ s.goombas)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩) :
    let gs' := s.goombas.set i (16 + 96 * k₀ + nx₀, 1)
    let evs' := syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) 1 s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs') := by
  have hkold := hgad.2.2 k₀ hk₀
  have happ : applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) 1 s.activeEvents =
      s.activeEvents :=
    enemy_applyCtrls_eq_self game prob k₀ nx₀ 1 (by omega) (by omega) (Or.inl (by omega)) _
  let gs' := s.goombas.set i (16 + 96 * k₀ + nx₀, 1)
  have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones gs'
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) 1 s.activeEvents) ↔
        evGad k₀ slot ∈ s.activeEvents) := by
    intro slot hs h6 h7 h8; rw [happ]
    exact (syncZones_gad_self game prob k₀ hk₀ gs' s.activeEvents).1 slot hs h6 h7 h8
  have hpos_src : 0 < s.goombas.count (16 + 96 * k₀ + gx₀, 1) :=
    List.count_pos_iff.2 (hget ▸ List.getElem_mem hi)
  have hcInc_pos : 0 < cIncGoombas k₀ s.goombas := by
    simp only [cIncGoombas_eq]; rcases hgx with rfl | rfl <;> omega
  have hnx_0 : s.goombas.count (16 + 96 * k₀ + nx₀, 1) = 0 := List.count_eq_zero.2 hocc
  have hne_y : ∀ x', gs'.count (16 + 96 * k₀ + x', 0) = s.goombas.count (16 + 96 * k₀ + x', 0) :=
    fun x' => count_set_eq_of_ne s.goombas i _ _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).2; omega)
      (by intro h; have := (Prod.mk.inj h).2; omega)
  have hne_x1 : ∀ x', x' ≠ gx₀ → x' ≠ nx₀ →
      gs'.count (16 + 96 * k₀ + x', 1) = s.goombas.count (16 + 96 * k₀ + x', 1) :=
    fun x' h1 h2 => count_set_eq_of_ne s.goombas i _ _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)
      (by intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt_src : gs'.count (16 + 96 * k₀ + gx₀, 1) =
      s.goombas.count (16 + 96 * k₀ + gx₀, 1) - 1 :=
    count_set_sub_one s.goombas i _ _ hi hget (by intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt_dst : gs'.count (16 + 96 * k₀ + nx₀, 1) =
      s.goombas.count (16 + 96 * k₀ + nx₀, 1) + 1 :=
    count_set_add_one s.goombas i _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt21 : gs'.count (16 + 96 * k₀ + 2, 1) ≤ 1 := by
    rcases hgx with rfl | rfl <;> rcases hnx with rfl | rfl <;>
      first | exact absurd rfl hne | (have := hkold.2.1; omega)
  have hcnt31 : gs'.count (16 + 96 * k₀ + 3, 1) ≤ 1 := by
    rcases hgx with rfl | rfl <;> rcases hnx with rfl | rfl <;>
      first | exact absurd rfl hne | (have := hkold.2.2.1; omega)
  have hcInc_eq : cIncGoombas k₀ gs' = cIncGoombas k₀ s.goombas := by
    simp only [cIncGoombas_eq]
    rcases hgx with rfl | rfl <;> rcases hnx with rfl | rfl
    · exact absurd rfl hne
    · rw [hcnt_src, hcnt_dst, hne_x1 4 (by omega) (by omega)]; omega
    · rw [hcnt_src, hcnt_dst, hne_x1 4 (by omega) (by omega)]; omega
    · exact absurd rfl hne
  have hcDec_eq : cDecGoombas k₀ gs' = cDecGoombas k₀ s.goombas := by
    simp only [cDecGoombas_eq]; rw [hne_y 5, hne_y 6]
  have hkeep9 := hev_slot 9 (by omega) (by omega) (by omega) (by omega)
  have hgt' : GadGoTile k₀ (16 + 96 * k₀ + nx₀, 1) := by
    rcases hnx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  refine enemy_set_step_inc_mode game prob qs v s i k₀ gx₀ nx₀ 1 hk₀ hi ⟨1, hget⟩ (by omega)
    (by omega) (by omega) hgt' hgad hloc hr
    (by rw [hne_x1 1 (by omega) (by omega)]; exact hkold.1) hcnt21 hcnt31
    (by rw [hne_x1 4 (by omega) (by omega)]; exact hkold.2.2.2.1)
    (by rw [hne_y 5]; exact hkold.2.2.2.2.1) (by rw [hne_y 6]; exact hkold.2.2.2.2.2.1)
    hkeep9 (hev_slot 10 (by omega) (by omega) (by omega) (by omega))
    (hev_slot 11 (by omega) (by omega) (by omega) (by omega)) ⟨fun hpre => ?_, fun hpost => by
      have := hpost.2.2.2.1; omega⟩ (fun h => absurd h.2.2.2.1 (by omega))
    (fun h => absurd h.2.2.2.1 (by omega)) (fun h => absurd h.1 (by omega))
  simp only [IncPreState_eq] at hpre ⊢
  have hs5 := fun s (hs : s ≤ 4) => hev_slot s (by omega) (by omega) (by omega) (by omega)
  rw [hcDec_eq, hcInc_eq, hne_y 4, hne_x1 4 (by omega) (by omega),
    hs5 0 (by omega), hs5 1 (by omega), hs5 2 (by omega), hs5 3 (by omega), hs5 4 (by omega),
    hkeep9]
  rcases hpre with ⟨hy, hx1, hx2, hd, h3, h4, h9, hbr⟩
  refine ⟨hy, hx1, hx2, hd, h3, h4, h9, ?_⟩
  rcases hbr with ⟨_, _, _, hc0, _⟩ | hmid | hhi
  · omega
  · right; left; exact hmid
  · right; right; exact hhi

theorem nsmbSoundInv_enemy_31_41 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (i k₀ : ℕ) (hk₀ : k₀ < prob.system.gadgets.length)
    (hi : i < s.goombas.length) (hget : s.goombas[i] = (16 + 96 * k₀ + 3, 1))
    (hocc : (16 + 96 * k₀ + 4, 1) ∉ s.goombas)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩) :
    let gs' := s.goombas.set i (16 + 96 * k₀ + 4, 1)
    let evs' := syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 4) 1 s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs') := by
  have hkold := hgad.2.2 k₀ hk₀
  let gs' := s.goombas.set i (16 + 96 * k₀ + 4, 1)
  have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones gs'
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 4) 1 s.activeEvents) ↔
        if slot = 2 then True
        else if slot = 1 then (evGad k₀ 2 ∈ s.activeEvents ∧ evGad k₀ 1 ∈ s.activeEvents)
        else evGad k₀ slot ∈ s.activeEvents) := by
    intro slot hs h6 h7 h8
    rw [(syncZones_gad_self game prob k₀ hk₀ gs' _).1 slot hs h6 h7 h8]
    exact applyCtrls_gad_match_2_true game prob k₀ hk₀ s.activeEvents slot hs
  have h31_pos : 0 < s.goombas.count (16 + 96 * k₀ + 3, 1) :=
    List.count_pos_iff.2 (hget ▸ List.getElem_mem hi)
  have h41_0 : s.goombas.count (16 + 96 * k₀ + 4, 1) = 0 := List.count_eq_zero.2 hocc
  have hne_y : ∀ x', gs'.count (16 + 96 * k₀ + x', 0) = s.goombas.count (16 + 96 * k₀ + x', 0) :=
    fun x' => count_set_eq_of_ne s.goombas i _ _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).2; omega)
      (by intro h; have := (Prod.mk.inj h).2; omega)
  have hne_x1 : ∀ x', x' ≠ 3 → x' ≠ 4 →
      gs'.count (16 + 96 * k₀ + x', 1) = s.goombas.count (16 + 96 * k₀ + x', 1) :=
    fun x' h1 h2 => count_set_eq_of_ne s.goombas i _ _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)
      (by intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt31 : gs'.count (16 + 96 * k₀ + 3, 1) ≤ 1 := by
    rw [count_set_sub_one s.goombas i _ _ hi hget (by intro h; have := (Prod.mk.inj h).1; omega)]
    have := hkold.2.2.1; omega
  have hcnt41 : gs'.count (16 + 96 * k₀ + 4, 1) ≤ 1 := by
    rw [count_set_add_one s.goombas i _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)]
    omega
  have hcInc_eq : cIncGoombas k₀ gs' = cIncGoombas k₀ s.goombas := by
    simp only [cIncGoombas_eq]
    rw [hne_x1 2 (by omega) (by omega),
      count_set_sub_one s.goombas i _ _ hi hget (by intro h; have := (Prod.mk.inj h).1; omega),
      count_set_add_one s.goombas i _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)]
    omega
  have hcDec_eq : cDecGoombas k₀ gs' = cDecGoombas k₀ s.goombas := by
    simp only [cDecGoombas_eq]; rw [hne_y 5, hne_y 6]
  have hkeep9 : evGad k₀ 9 ∈ syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 4) 1 s.activeEvents) ↔
      evGad k₀ 9 ∈ s.activeEvents := by
    simpa using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
  have hkeep10 : evGad k₀ 10 ∈ syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 4) 1 s.activeEvents) ↔
      evGad k₀ 10 ∈ s.activeEvents := by
    simpa using hev_slot 10 (by omega) (by omega) (by omega) (by omega)
  have hkeep11 : evGad k₀ 11 ∈ syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 4) 1 s.activeEvents) ↔
      evGad k₀ 11 ∈ s.activeEvents := by
    simpa using hev_slot 11 (by omega) (by omega) (by omega) (by omega)
  have hcInc_pos : 0 < cIncGoombas k₀ s.goombas := by simp only [cIncGoombas_eq]; omega
  refine enemy_set_step_inc_mode game prob qs v s i k₀ 3 4 1 hk₀ hi ⟨1, hget⟩ (by omega) (by omega)
    (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hgad hloc hr
    (by rw [hne_x1 1 (by omega) (by omega)]; exact hkold.1)
    (by rw [hne_x1 2 (by omega) (by omega)]; exact hkold.2.1) hcnt31 hcnt41
    (by rw [hne_y 5]; exact hkold.2.2.2.2.1) (by rw [hne_y 6]; exact hkold.2.2.2.2.2.1)
    hkeep9 hkeep10 hkeep11 ⟨fun hpre => ?_, fun hpost => by have := hpost.2.2.2.1; omega⟩
    (fun h => absurd h.2.2.2.1 (by omega)) (fun h => absurd h.2.2.2.1 (by omega))
    (fun h => absurd h.1 (by omega))
  simp only [IncPreState_eq] at hpre ⊢
  have hs5 := fun s (hs : s ≤ 4) => hev_slot s (by omega) (by omega) (by omega) (by omega)
  rw [hcDec_eq, hcInc_eq, hne_y 4,
    hs5 0 (by omega), hs5 1 (by omega), hs5 2 (by omega), hs5 3 (by omega), hs5 4 (by omega),
    hkeep9]
  simp only [show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega,
    show (1 : ℕ) ≠ 2 by omega, show (3 : ℕ) ≠ 2 by omega, show (3 : ℕ) ≠ 1 by omega,
    show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 1 by omega, ↓reduceIte]
  rcases hpre with ⟨hy, hx1, hx2, hd, h3, h4, h9, hbr⟩
  refine ⟨hy, hx1, hx2, hd, h3, h4, h9, ?_⟩
  right; right
  rcases hbr with ⟨_, _, _, hc0, _⟩ | ⟨_, _, hno2, h0iff, _, hc40⟩ |
      ⟨hno1, _, h0iff, hqle, hc1, hc2⟩
  · omega
  · refine ⟨fun h => hno2 h.1, trivial, h0iff, Nat.le_of_eq hc40.symm, ?_, ?_⟩
    · omega
    · simp only [cIncGoombas_eq]; have := hkold.2.1; have := hkold.2.2.1; omega
  · refine ⟨fun h => hno1 h.2, trivial, h0iff, hqle, hc1, hc2⟩

end NsmbSoundnessEnemyBase

end Papers.arxiv_2405_10546
