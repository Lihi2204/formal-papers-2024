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
# NSMB Soundness Player Row-0 Step Preservation (Section 3, Theorem 3.1)

This module proves `nsmbSoundInv_player_row0`: any valid player step from `s.py < 16` preserves
`NsmbSoundInv`, covering all gadget chamber traversals (including `inc`, `pz`, `decNZ` abstract
steps) and the upward `y = 15 -> 16` boundary transitions into gadget ports.
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbSoundnessPlayerRow0

theorem row0_tileAt_gad (prob : ReachProblem ℕ IncDecNZPZLoc) {k₀ gx y : ℕ}
    (_hk₀ : k₀ < prob.system.gadgets.length) (hgx : gx < 96) (hy : y < 16) :
    nsmbTileAt prob (16 + 96 * k₀ + gx) y = nsmbGadTile k₀ gx y := by
  simp only [nsmbTileAt_eq]
  have hr : y / 16 = 0 := Nat.div_eq_of_lt hy
  have hc1 : 1 ≤ (16 + 96 * k₀ + gx) / 16 := by omega
  have hc2 : (16 + 96 * k₀ + gx) / 16 ≤ 6 * prob.system.gadgets.length := by omega
  have hk : ((16 + 96 * k₀ + gx) / 16 - 1) / 6 = k₀ := by omega
  simp only [hr, hc1, hc2, and_self, ↓reduceIte, hk]
  congr 1; omega

theorem row0_blocking_gad (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (evs : List ℕ) {k₀ gx y : ℕ} (hk₀ : k₀ < prob.system.gadgets.length)
    (hgx : gx < 96) (hy : y < 16) :
    nsmbTileBlocking (compileToNsmb game prob) evs (16 + 96 * k₀ + gx, y) =
      nsmbIsSolidTile (nsmbGadTile k₀ gx y) evs := by
  rw [nsmbTileBlocking_compile, row0_tileAt_gad prob hk₀ hgx hy]
  have hxlt : 16 + 96 * k₀ + gx < 16 * (nsmbColsMax prob + 1) := by
    simp only [nsmbColsMax_eq]; omega
  have hylt : y < 16 * (maxVertexBound prob + 1) := by
    have := lt_maxVertexBound_start prob; omega
  simp [hxlt, hylt]

theorem row0_blocking_solid_absurd (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (evs : List ℕ) {k₀ gx y : ℕ}
    (hk₀ : k₀ < prob.system.gadgets.length) (hgx : gx < 96) (hy : y < 16)
    (hsol : nsmbGadTile k₀ gx y = .solid)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) evs (16 + 96 * k₀ + gx, y) = false) :
    False := by
  rw [row0_blocking_gad game prob evs hk₀ hgx hy, hsol] at hopen
  exact Bool.noConfusion hopen

theorem row0_applyCtrls_eq_self (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k₀ gx y : ℕ) (_hgx : gx < 96) (_hy : y < 16)
    (hnone : ¬((y = 4 ∧ (gx = 9 ∨ gx = 11 ∨ gx = 12 ∨ gx = 14)) ∨
      (y = 8 ∧ (gx = 42 ∨ gx = 44)) ∨
      (y = 12 ∧ (gx = 74 ∨ gx = 76 ∨ gx = 77 ∨ gx = 79)))) (evs : List ℕ) :
    applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + gx) y evs = evs := by
  apply applyCtrls_eq_self_of_none
  intro c hc hp hcx hcy
  simp only [compileToNsmb_eq] at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (⟨k', _, hc'⟩ | ⟨_, _, _, _, hc'⟩) | ⟨c', _, r', _, hc'⟩
  · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hp hcx hcy
    all_goals first | exact Bool.noConfusion hp |
      (have hkeq : k' = k₀ := by omega
       subst hkeq; apply hnone; omega)
  · simp only [nsmbOneWayCtrls_eq] at hc'
    split_ifs at hc' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
      rcases hc' with rfl | rfl <;> dsimp only at hcy <;> omega
  · simp only [nsmbCellXoverCtrls_eq] at hc'
    split_ifs at hc' <;> try simp at hc'
    all_goals
      simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl <;> dsimp only at hcy <;> omega

theorem row0_evs_nonGad_preserves (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (gs : List (ℕ × ℕ)) (nx ny : ℕ) (hy : ny < 16) (evs : List ℕ)
    (ev : ℕ) (hne : ∀ k < prob.system.gadgets.length, ∀ s < 12, ev ≠ evGad k s) :
    ev ∈ syncZones (compileToNsmb game prob).zones gs
        (applyCtrls (compileToNsmb game prob) true nx ny evs) ↔ ev ∈ evs := by
  rw [mem_syncZones_nonGadZone game prob gs _ ev
    (fun k hk => ⟨hne k hk 6 (by omega), hne k hk 7 (by omega), hne k hk 8 (by omega)⟩)]
  exact mem_applyCtrls_nonEvGad_of_y_lt_16 game prob true nx ny hy evs ev hne

theorem row0_evs_other_k_preserves (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (gs : List (ℕ × ℕ)) (k₀ nx ny : ℕ) (hx0 : 16 + 96 * k₀ ≤ nx)
    (hx1 : nx < 16 + 96 * (k₀ + 1)) (hy : ny < 16) (hk₀ : k₀ < prob.system.gadgets.length)
    (evs : List ℕ) (k : ℕ) (hk : k < prob.system.gadgets.length) (hne : k ≠ k₀)
    (slot : ℕ) (hs : slot < 12) (h6 : slot ≠ 6) (h7 : slot ≠ 7) (h8 : slot ≠ 8) :
    evGad k slot ∈ syncZones (compileToNsmb game prob).zones gs
        (applyCtrls (compileToNsmb game prob) true nx ny evs) ↔ evGad k slot ∈ evs := by
  rw [mem_syncZones_nonGadZone game prob gs _ (evGad k slot)
    (fun k' _ => ⟨fun h => h6 (evGad_inj hs (by omega) h).2,
      fun h => h7 (evGad_inj hs (by omega) h).2,
      fun h => h8 (evGad_inj hs (by omega) h).2⟩)]
  exact applyCtrls_gad_preserves_other game prob true nx ny k₀ hk₀ hx0 hx1 hy evs k slot hk
    hne hs

theorem gad_range_absurd_of_ne {k k₀ px : ℕ} (hne : k ≠ k₀)
    (h1 : 16 + 96 * k ≤ px) (h2 : px < 16 + 96 * (k + 1))
    (h3 : 16 + 96 * k₀ ≤ px) (h4 : px < 16 + 96 * (k₀ + 1)) : False := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : 96 * (k + 1) ≤ 96 * k₀ := Nat.mul_le_mul_left 96 hlt
    omega
  · have : 96 * (k₀ + 1) ≤ 96 * k := Nat.mul_le_mul_left 96 hlt
    omega

theorem row0_down_of_s (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (v : ℕ)
    (s : NsmbState) (k₀ idx : ℕ) (hk₀ : k₀ < prob.system.gadgets.length) (hi : idx < 6)
    (hpy16 : s.py < 16) (hd : nsmbIdxIsDown idx = true) (hloc : NsmbLocSound prob qs v s)
    (hcond : Row0DownCond k₀ s.px s.py idx) :
    evPortOW prob k₀ idx ∉ s.activeEvents :=
  (hloc.2.2.2.2.1 k₀ hk₀ idx hi).1 hd (Or.inl ⟨hpy16, hcond⟩)

theorem row0_gad_step_common (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs qs' : List ℕ) (v v' : ℕ) (s : NsmbState) (k₀ gx' ny : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hgx' : gx' < 96) (hny4 : 4 ≤ ny) (hny16 : ny < 16)
    (hs_py16 : s.py < 16) (hv' : v' < maxVertexBound prob)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr' : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs', v'⟩)
    (hpx_old : 16 + 96 * k₀ ≤ s.px ∧ s.px < 16 + 96 * (k₀ + 1))
    (hq_len : qs'.length = qs.length)
    (hq_other : ∀ k' < prob.system.gadgets.length, k' ≠ k₀ → qs'[k']?.getD 0 = qs[k']?.getD 0)
    (hk0_inv :
      let x0 := 16 + 96 * k₀
      let s' := NsmbState.mk (x0 + gx') ny s.goombas
        (syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true (x0 + gx') ny s.activeEvents))
      (evGad k₀ 9 ∈ s'.activeEvents →
        (s'.py = 4 ∧ (s'.px = x0 + 8 ∨ s'.px = x0 + 9 ∨ s'.px = x0 + 10)) ∨
        (s'.py < 16 ∧ s'.px = x0 + 8 ∧ 4 ≤ s'.py) ∨
        (16 ≤ s'.py ∧ s'.px / 16 = 1 + 6 * k₀ ∧
          let tgt0 := (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .incIn
          s'.py / 16 < tgt0 + 1 ∨ (s'.py / 16 = tgt0 + 1 ∧ s'.py % 16 ≤ 5))) ∧
      (evGad k₀ 10 ∈ s'.activeEvents →
        (s'.py = 8 ∧ (s'.px = x0 + 40 ∨ s'.px = x0 + 41 ∨ s'.px = x0 + 42 ∨ s'.px = x0 + 43)) ∨
        (s'.py < 16 ∧ s'.px = x0 + 40 ∧ 8 ≤ s'.py) ∨
        (16 ≤ s'.py ∧ s'.px / 16 = 1 + 6 * k₀ + 2 ∧
          let tgt2 := (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .pzIn
          s'.py / 16 < tgt2 + 1 ∨ (s'.py / 16 = tgt2 + 1 ∧ s'.py % 16 ≤ 5))) ∧
      (evGad k₀ 11 ∈ s'.activeEvents →
        (s'.py = 12 ∧ (s'.px = x0 + 72 ∨ s'.px = x0 + 73 ∨ s'.px = x0 + 74 ∨ s'.px = x0 + 75)) ∨
        (s'.py < 16 ∧ s'.px = x0 + 72 ∧ 12 ≤ s'.py) ∨
        (16 ≤ s'.py ∧ s'.px / 16 = 1 + 6 * k₀ + 4 ∧
          let tgt4 := (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .decNZIn
          s'.py / 16 < tgt4 + 1 ∨ (s'.py / 16 = tgt4 + 1 ∧ s'.py % 16 ≤ 5))) ∧
      (if s'.py = 4 ∧ x0 + 11 ≤ s'.px ∧ s'.px ≤ x0 + 16 then
        IncPreState qs' k₀ s' ∨ IncPostState qs' k₀ s'
       else if s'.py = 12 ∧ x0 + 76 ≤ s'.px ∧ s'.px ≤ x0 + 81 then
        DecPreState qs' k₀ s' ∨ DecPostState qs' k₀ s'
       else GadIdleState qs' k₀ s'))
    (hloc_r0 :
      let x0 := 16 + 96 * k₀
      let evs' := syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true (x0 + gx') ny s.activeEvents)
      let g := prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩
      let s' := NsmbState.mk (x0 + gx') ny s.goombas evs'
      ((gx' = 8 ∧ 4 ≤ ny) ∧ v' = g.port .incIn) ∨
      (ny = 4 ∧ 9 ≤ gx' ∧ gx' ≤ 13 ∧ v' = g.port .incIn ∧ (gx' = 10 → evGad k₀ 9 ∈ evs')) ∨
      (ny = 4 ∧ 14 ≤ gx' ∧ gx' ≤ 16 ∧
        ((v' = g.port .incIn ∧ IncPreState qs' k₀ s') ∨
         (v' = g.port .incOut ∧ IncPostState qs' k₀ s'))) ∨
      (((ny = 4 ∧ 17 ≤ gx' ∧ gx' ≤ 24) ∨ (4 < ny ∧ gx' = 24)) ∧ v' = g.port .incOut) ∨
      (8 ≤ ny ∧ gx' = 40 ∧ v' = g.port .pzIn) ∨
      (ny = 8 ∧ 41 ≤ gx' ∧ gx' ≤ 43 ∧ v' = g.port .pzIn ∧ qs'[k₀]?.getD 0 = 0 ∧
        (gx' = 43 → evGad k₀ 10 ∈ evs')) ∨
      (((ny = 8 ∧ 44 ≤ gx' ∧ gx' ≤ 56) ∨ (8 < ny ∧ gx' = 56)) ∧ v' = g.port .pzOut) ∨
      (((12 ≤ ny ∧ gx' = 72) ∨ (ny = 12 ∧ 72 ≤ gx' ∧ gx' ≤ 78)) ∧ v' = g.port .decNZIn ∧
        (gx' = 75 → evGad k₀ 11 ∈ evs')) ∨
      (ny = 12 ∧ 79 ≤ gx' ∧ gx' ≤ 81 ∧
        ((v' = g.port .decNZIn ∧ DecPreState qs' k₀ s') ∨
         (v' = g.port .decNZOut ∧ DecPostState qs' k₀ s'))) ∨
      (((ny = 12 ∧ 82 ≤ gx' ∧ gx' ≤ 88) ∨ (12 < ny ∧ gx' = 88)) ∧ v' = g.port .decNZOut))
    (hport_keep : ∀ idx < 6, nsmbIdxIsDown idx = false →
      evPortOW prob k₀ idx ∈ s.activeEvents →
      (idx = 1 ∧ ny = 4 ∧ 14 ≤ gx' ∧ gx' ≤ 24) ∨
      (idx = 3 ∧ ny = 8 ∧ 44 ≤ gx' ∧ gx' ≤ 56) ∨
      (idx = 5 ∧ ny = 12 ∧ 79 ≤ gx' ∧ gx' ≤ 88) ∨
      16 + 96 * k₀ + gx' = 16 * (1 + 6 * k₀ + idx) + 8)
    (hdown_keep : ∀ idx < 6, nsmbIdxIsDown idx = true →
      Row0DownCond k₀ (16 + 96 * k₀ + gx') ny idx → evPortOW prob k₀ idx ∉ s.activeEvents) :
    let x0 := 16 + 96 * k₀
    let evs' := syncZones (compileToNsmb game prob).zones s.goombas
      (applyCtrls (compileToNsmb game prob) true (x0 + gx') ny s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk (x0 + gx') ny s.goombas evs') := by
  let x0 := 16 + 96 * k₀
  let evs' := syncZones (compileToNsmb game prob).zones s.goombas
    (applyCtrls (compileToNsmb game prob) true (x0 + gx') ny s.activeEvents)
  change NsmbSoundInv prob (NsmbState.mk (x0 + gx') ny s.goombas evs')
  have hevs_other : ∀ k' < prob.system.gadgets.length, k' ≠ k₀ → ∀ slot < 12,
      slot ≠ 6 → slot ≠ 7 → slot ≠ 8 → (evGad k' slot ∈ evs' ↔ evGad k' slot ∈ s.activeEvents) :=
    fun k' hk' hne slot hs h6 h7 h8 =>
      row0_evs_other_k_preserves game prob s.goombas k₀ (x0 + gx') ny (by omega) (by omega)
        hny16 hk₀ s.activeEvents k' hk' hne slot hs h6 h7 h8
  have hevs_non : ∀ ev : ℕ, (∀ k < prob.system.gadgets.length, ∀ slot < 12, ev ≠ evGad k slot) →
      (ev ∈ evs' ↔ ev ∈ s.activeEvents) :=
    fun ev hne => row0_evs_nonGad_preserves game prob s.goombas (x0 + gx') ny hny16
      s.activeEvents ev hne
  have hze0 := mem_syncZones_gad_zone_eval game prob s.goombas
    (applyCtrls (compileToNsmb game prob) true (x0 + gx') ny s.activeEvents) hk₀
  refine ⟨qs', v', hr', ⟨hq_len.trans hgad.1, hgad.2.1, fun k hk => ?_⟩, ?_⟩
  · by_cases heq : k = k₀
    · subst heq
      have hkold := hgad.2.2 k hk
      exact ⟨hkold.1, hkold.2.1, hkold.2.2.1, hkold.2.2.2.1, hkold.2.2.2.2.1, hkold.2.2.2.2.2.1,
        hze0.1, hze0.2.1, hze0.2.2, hk0_inv.1, hk0_inv.2.1, hk0_inv.2.2.1, hk0_inv.2.2.2⟩
    · have hkold := hgad.2.2 k hk
      have hze := mem_syncZones_gad_zone_eval game prob s.goombas
        (applyCtrls (compileToNsmb game prob) true (x0 + gx') ny s.activeEvents) hk
      have ho0 := hevs_other k hk heq 0 (by omega) (by omega) (by omega) (by omega)
      have ho1 := hevs_other k hk heq 1 (by omega) (by omega) (by omega) (by omega)
      have ho3 := hevs_other k hk heq 3 (by omega) (by omega) (by omega) (by omega)
      have ho4 := hevs_other k hk heq 4 (by omega) (by omega) (by omega) (by omega)
      have ho9 := hevs_other k hk heq 9 (by omega) (by omega) (by omega) (by omega)
      have ho10 := hevs_other k hk heq 10 (by omega) (by omega) (by omega) (by omega)
      have ho11 := hevs_other k hk heq 11 (by omega) (by omega) (by omega) (by omega)
      have hqo := hq_other k hk heq
      refine ⟨hkold.1, hkold.2.1, hkold.2.2.1, hkold.2.2.2.1, hkold.2.2.2.2.1, hkold.2.2.2.2.2.1,
        hze.1, hze.2.1, hze.2.2,
        fun hm => by
          rcases hkold.2.2.2.2.2.2.2.2.2.1 (ho9.1 hm) with
            ⟨_, hpx | hpx | hpx⟩ | ⟨_, hpx, _⟩ | ⟨h16, _⟩
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exfalso; omega,
        fun hm => by
          rcases hkold.2.2.2.2.2.2.2.2.2.2.1 (ho10.1 hm) with
            ⟨_, hpx | hpx | hpx | hpx⟩ | ⟨_, hpx, _⟩ | ⟨h16, _⟩
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exfalso; omega,
        fun hm => by
          rcases hkold.2.2.2.2.2.2.2.2.2.2.2.1 (ho11.1 hm) with
            ⟨_, hpx | hpx | hpx | hpx⟩ | ⟨_, hpx, _⟩ | ⟨h16, _⟩
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exact False.elim (gad_range_absurd_of_ne heq (by omega) (by omega)
              hpx_old.1 hpx_old.2)
          · exfalso; omega, ?_⟩
      have hkrest := hkold.2.2.2.2.2.2.2.2.2.2.2.2
      have hkrest_not1 : ¬(s.py = 4 ∧ 16 + 96 * k + 11 ≤ s.px ∧ s.px ≤ 16 + 96 * k + 16) :=
        fun h => gad_range_absurd_of_ne (px := s.px) heq (by omega) (by omega) hpx_old.1 hpx_old.2
      have hkrest_not2 : ¬(s.py = 12 ∧ 16 + 96 * k + 76 ≤ s.px ∧ s.px ≤ 16 + 96 * k + 81) :=
        fun h => gad_range_absurd_of_ne (px := s.px) heq (by omega) (by omega) hpx_old.1 hpx_old.2
      have hknew_not1 :
          ¬(ny = 4 ∧ 16 + 96 * k + 11 ≤ x0 + gx' ∧ x0 + gx' ≤ 16 + 96 * k + 16) :=
        fun h => gad_range_absurd_of_ne (px := x0 + gx') heq (by omega) (by omega)
          (by omega) (by omega)
      have hknew_not2 :
          ¬(ny = 12 ∧ 16 + 96 * k + 76 ≤ x0 + gx' ∧ x0 + gx' ≤ 16 + 96 * k + 81) :=
        fun h => gad_range_absurd_of_ne (px := x0 + gx') heq (by omega) (by omega)
          (by omega) (by omega)
      simp only [hkrest_not1, hkrest_not2, ↓reduceIte] at hkrest
      dsimp only
      rw [ite_eq_right_iff.2 (fun h => False.elim (hknew_not1 h)),
        ite_eq_right_iff.2 (fun h => False.elim (hknew_not2 h))]
      simp only [GadIdleState_eq] at hkrest ⊢
      rw [hqo, ho0, ho1, ho3, ho4]
      exact hkrest
  · have hportOW : ∀ k < prob.system.gadgets.length, ∀ idx < 6,
        (evPortOW prob k idx ∈ evs' ↔ evPortOW prob k idx ∈ s.activeEvents) := by
      intro k _ idx _
      exact hevs_non _ fun k' hk' slot hs => (evGad_ne_evPortOW prob hk' hs k idx).symm
    have hxlt : x0 + gx' < 16 * (nsmbColsMax prob + 1) := by simp only [nsmbColsMax_eq]; omega
    have hylt : ny < 16 * (maxVertexBound prob + 1) := by
      have := lt_maxVertexBound_start prob; omega
    refine ⟨hv', hny4, hxlt, hylt, ?_, ?_⟩
    · intro k hk idx hi
      have hpow := hloc.2.2.2.2.1 k hk idx hi
      dsimp only at hpow ⊢
      rw [hportOW k hk idx hi]
      by_cases heq : k = k₀
      · subst heq
        refine ⟨fun hd hcond => ?_, fun hf hm => ?_⟩
        · rcases hcond with ⟨_, hr0⟩ | ⟨hge, _⟩
          · exact hdown_keep idx hi hd hr0
          · omega
        · refine Or.inl ⟨hny16, ?_⟩
          rcases hport_keep idx hi hf hm with h | h | h | h
          · exact Or.inl ⟨h.1, h.2.1, by omega, by omega⟩
          · exact Or.inr (Or.inl ⟨h.1, h.2.1, by omega, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, by omega, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr h))
      · refine ⟨fun hd hcond => ?_, fun hf hm => ?_⟩
        · rcases hcond with ⟨_, hr0⟩ | ⟨hge, _⟩
          · rcases hr0 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
              exact False.elim (gad_range_absurd_of_ne (px := x0 + gx') heq
                (by rcases h with h | ⟨_, h, _⟩ <;> omega)
                (by rcases h with h | ⟨_, _, h⟩ <;> omega) (by omega) (by omega))
          · exfalso; omega
        · rcases hpow.2 hf hm with ⟨_, h2⟩ | ⟨hge, _⟩
          · rcases h2 with ⟨_, _, hxa, hxb⟩ | ⟨_, _, hxa, hxb⟩ | ⟨_, _, hxa, hxb⟩ | hcol
            · exact False.elim (gad_range_absurd_of_ne (px := x0 + gx') heq (by omega) (by omega)
                (by omega) (by omega))
            · exact False.elim (gad_range_absurd_of_ne (px := x0 + gx') heq (by omega) (by omega)
                (by omega) (by omega))
            · exact False.elim (gad_range_absurd_of_ne (px := x0 + gx') heq (by omega) (by omega)
                (by omega) (by omega))
            · exact False.elim (gad_range_absurd_of_ne (px := x0 + gx') heq (by omega) (by omega)
                (by omega) (by omega))
          · exfalso; omega
    · simp only [hny16, ↓reduceIte]
      refine ⟨by omega, by omega, ?_⟩
      have hkdiv : ((x0 + gx') / 16 - 1) / 6 = k₀ := by omega
      have hgx_eq : x0 + gx' - (16 + 96 * k₀) = gx' := by omega
      simp only [hkdiv]
      rw [hgx_eq]
      exact hloc_r0

theorem row0_simple_ctrl_mem (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k₀ : ℕ) (hk₀ : k₀ < prob.system.gadgets.length) (x y tgtSlot : ℕ) (setTo : Bool)
    (hc : (⟨x, y, evGad k₀ tgtSlot, setTo, true, false⟩ : NsmbLocCtrl) ∈ nsmbGadLocCtrls k₀)
    (hx0 : 16 + 96 * k₀ ≤ x) (hx1 : x < 16 + 96 * (k₀ + 1)) (hy : y < 16)
    (htgt : tgtSlot < 12) (hnt : (tgtSlot ≠ 0 ∧ tgtSlot ≠ 2 ∧ tgtSlot ≠ 3 ∧ tgtSlot ≠ 5) ∨
      setTo = false)
    (gs : List (ℕ × ℕ)) (evs : List ℕ) (slot : ℕ) (hslot : slot < 12)
    (h6 : slot ≠ 6) (h7 : slot ≠ 7) (h8 : slot ≠ 8) :
    evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones gs
        (applyCtrls (compileToNsmb game prob) true x y evs) ↔
      if slot = tgtSlot then setTo = true else evGad k₀ slot ∈ evs := by
  rw [(syncZones_gad_self game prob k₀ hk₀ gs _).1 slot hslot h6 h7 h8]
  exact applyCtrls_gad_match_simple game prob k₀ hk₀
    ⟨x, y, evGad k₀ tgtSlot, setTo, true, false⟩ hc hx0 hx1 hy tgtSlot htgt rfl hnt
    evs slot hslot

theorem row0_move_8_up16 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ idx gx₀ : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hidx : idx < 6)
    (hgx_eq : gx₀ = 8 + 16 * idx) (hpx : s.px = 16 + 96 * k₀ + gx₀) (hpy : s.py = 15)
    (hv_eq : v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx))
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩) :
    let evs' := syncZones (compileToNsmb game prob).zones s.goombas
      (applyCtrls (compileToNsmb game prob) true s.px 16 s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px 16 s.goombas evs') := by
  have happ :
      applyCtrls (compileToNsmb game prob) true s.px 16 s.activeEvents = s.activeEvents := by
    apply applyCtrls_eq_self_of_none
    intro c hc hp _ hcy
    rcases locCtrls_player_y_gt_15_or game prob hc hp with hle | ⟨_, hm⟩ <;> omega
  let evs' := syncZones (compileToNsmb game prob).zones s.goombas
    (applyCtrls (compileToNsmb game prob) true s.px 16 s.activeEvents)
  change NsmbSoundInv prob (NsmbState.mk s.px 16 s.goombas evs')
  have hevs_non : ∀ ev : ℕ, (∀ k < prob.system.gadgets.length,
      ev ≠ evGad k 6 ∧ ev ≠ evGad k 7 ∧ ev ≠ evGad k 8) → (ev ∈ evs' ↔ ev ∈ s.activeEvents) := by
    intro ev hne
    dsimp [evs']; rw [happ]
    exact mem_syncZones_nonGadZone game prob s.goombas s.activeEvents ev hne
  have hevs_gad : ∀ k < prob.system.gadgets.length, ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k slot ∈ evs' ↔ evGad k slot ∈ s.activeEvents) := by
    intro k _ slot hs h6 h7 h8
    exact hevs_non _ fun k' _ =>
      ⟨fun h => h6 (evGad_inj hs (by omega) h).2,
       fun h => h7 (evGad_inj hs (by omega) h).2,
       fun h => h8 (evGad_inj hs (by omega) h).2⟩
  refine ⟨qs, v, hr, ⟨hgad.1, hgad.2.1, fun k hk => ?_⟩, ?_⟩
  · have hkold := hgad.2.2 k hk
    have hze := mem_syncZones_gad_zone_eval game prob s.goombas
      (applyCtrls (compileToNsmb game prob) true s.px 16 s.activeEvents) hk
    have ho0 := hevs_gad k hk 0 (by omega) (by omega) (by omega) (by omega)
    have ho1 := hevs_gad k hk 1 (by omega) (by omega) (by omega) (by omega)
    have ho3 := hevs_gad k hk 3 (by omega) (by omega) (by omega) (by omega)
    have ho4 := hevs_gad k hk 4 (by omega) (by omega) (by omega) (by omega)
    have ho9 := hevs_gad k hk 9 (by omega) (by omega) (by omega) (by omega)
    have ho10 := hevs_gad k hk 10 (by omega) (by omega) (by omega) (by omega)
    have ho11 := hevs_gad k hk 11 (by omega) (by omega) (by omega) (by omega)
    have hcdiv : s.px / 16 = 1 + 6 * k₀ + idx := by rw [hpx, hgx_eq]; omega
    refine ⟨hkold.1, hkold.2.1, hkold.2.2.1, hkold.2.2.2.1, hkold.2.2.2.2.1, hkold.2.2.2.2.2.1,
      hze.1, hze.2.1, hze.2.2, ?_, ?_, ?_, ?_⟩
    · intro hm
      dsimp only
      rcases hkold.2.2.2.2.2.2.2.2.2.1 (ho9.1 hm) with h | ⟨_, hpxk, _⟩ | h
      · rw [hpy] at h; omega
      · right; right
        have hkk : k = k₀ := by rw [hpx, hgx_eq] at hpxk; omega
        subst hkk
        have hi0 : idx = 0 := by rw [hpx, hgx_eq] at hpxk; omega
        subst hi0
        refine ⟨by omega, hcdiv, ?_⟩
        by_cases hz : (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port .incIn = 0
        · right; exact ⟨by rw [hz], by omega⟩
        · left; omega
      · rw [hpy] at h; omega
    · intro hm
      dsimp only
      rcases hkold.2.2.2.2.2.2.2.2.2.2.1 (ho10.1 hm) with h | ⟨_, hpxk, _⟩ | h
      · rw [hpy] at h; omega
      · right; right
        have hkk : k = k₀ := by rw [hpx, hgx_eq] at hpxk; omega
        subst hkk
        have hi2 : idx = 2 := by rw [hpx, hgx_eq] at hpxk; omega
        subst hi2
        refine ⟨by omega, hcdiv, ?_⟩
        by_cases hz : (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port .pzIn = 0
        · right; exact ⟨by rw [hz], by omega⟩
        · left; omega
      · rw [hpy] at h; omega
    · intro hm
      dsimp only
      rcases hkold.2.2.2.2.2.2.2.2.2.2.2.1 (ho11.1 hm) with h | ⟨_, hpxk, _⟩ | h
      · rw [hpy] at h; omega
      · right; right
        have hkk : k = k₀ := by rw [hpx, hgx_eq] at hpxk; omega
        subst hkk
        have hi4 : idx = 4 := by rw [hpx, hgx_eq] at hpxk; omega
        subst hi4
        refine ⟨by omega, hcdiv, ?_⟩
        by_cases hz : (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port .decNZIn = 0
        · right; exact ⟨by rw [hz], by omega⟩
        · left; omega
      · rw [hpy] at h; omega
    · have hkrest := hkold.2.2.2.2.2.2.2.2.2.2.2.2
      simp only [show ¬((16 : ℕ) = 4 ∧ 16 + 96 * k + 11 ≤ s.px ∧ s.px ≤ 16 + 96 * k + 16) by omega,
        show ¬((16 : ℕ) = 12 ∧ 16 + 96 * k + 76 ≤ s.px ∧ s.px ≤ 16 + 96 * k + 81) by omega,
        show ¬(s.py = 4 ∧ 16 + 96 * k + 11 ≤ s.px ∧ s.px ≤ 16 + 96 * k + 16) by rw [hpy]; omega,
        show ¬(s.py = 12 ∧ 16 + 96 * k + 76 ≤ s.px ∧ s.px ≤ 16 + 96 * k + 81) by rw [hpy]; omega,
        ↓reduceIte] at hkrest ⊢
      simp only [GadIdleState_eq] at hkrest ⊢
      rw [ho0, ho1, ho3, ho4]
      exact hkrest
  · have hportOW : ∀ k < prob.system.gadgets.length, ∀ i < 6,
        (evPortOW prob k i ∈ evs' ↔ evPortOW prob k i ∈ s.activeEvents) := by
      intro k _ i _
      exact hevs_non _ fun k' hk' =>
        ⟨(evGad_ne_evPortOW prob hk' (by omega) k i).symm,
         (evGad_ne_evPortOW prob hk' (by omega) k i).symm,
         (evGad_ne_evPortOW prob hk' (by omega) k i).symm⟩
    have hxlt : s.px < 16 * (nsmbColsMax prob + 1) := hloc.2.2.1
    have h16lt : 16 < 16 * (maxVertexBound prob + 1) := by
      have := lt_maxVertexBound_start prob; omega
    refine ⟨hloc.1, by dsimp only; omega, hxlt, h16lt, ?_, ?_⟩
    · intro k hk i hi
      have hpow := hloc.2.2.2.2.1 k hk i hi
      dsimp only
      rw [hportOW k hk i hi]
      refine ⟨fun hd hcond => ?_, fun hf hm => ?_⟩
      · apply hpow.1 hd
        left
        rcases hcond with ⟨hlt, _⟩ | ⟨_, hdiv, _⟩
        · exfalso; omega
        · have hk' : k = k₀ := by rw [hpx, hgx_eq] at hdiv; omega
          subst hk'
          have hi' : i = idx := by rw [hpx, hgx_eq] at hdiv; omega
          subst hi'
          refine ⟨by omega, ?_⟩
          rcases (by
              rcases i with _ | _ | _ | _ | _ | _ <;> simp [nsmbIdxIsDown_eq] at hd <;> omega :
              i = 0 ∨ i = 2 ∨ i = 4) with rfl | rfl | rfl
          · left; exact ⟨rfl, Or.inl (by rw [hpx, hgx_eq])⟩
          · right; left; exact ⟨rfl, Or.inl (by rw [hpx, hgx_eq])⟩
          · right; right; exact ⟨rfl, Or.inl (by rw [hpx, hgx_eq])⟩
      · rcases hpow.2 hf hm with ⟨_, hbr⟩ | ⟨hge, _⟩
        · right
          rcases hbr with ⟨_, hpy4, _⟩ | ⟨_, hpy8, _⟩ | ⟨_, hpy12, _⟩ | hcol
          · exfalso; omega
          · exfalso; omega
          · exfalso; omega
          · have hk' : k = k₀ := by rw [hpx, hgx_eq] at hcol; omega
            subst hk'
            have hi' : i = idx := by rw [hpx, hgx_eq] at hcol; omega
            subst hi'
            refine ⟨by omega, by rw [hpx, hgx_eq]; omega, ?_⟩
            let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx i)
            by_cases hz : tgt = 0
            · dsimp only [tgt] at hz; right; exact ⟨by rw [hz], by omega⟩
            · left; omega
        · exfalso; omega
    · simp only [show ¬((16 : ℕ) < 16) by omega, ↓reduceIte]
      have hc0 : s.px / 16 ≠ 0 := by rw [hpx, hgx_eq]; omega
      have hcC : s.px / 16 ≠ nsmbColsMax prob := by
        simp only [nsmbColsMax_eq]; rw [hpx, hgx_eq]; omega
      have hc1 : 1 ≤ s.px / 16 ∧ s.px / 16 ≤ 6 * prob.system.gadgets.length := by
        rw [hpx, hgx_eq]; omega
      have hk' : (s.px / 16 - 1) / 6 = k₀ := by rw [hpx, hgx_eq]; omega
      have hidx' : (s.px / 16 - 1) % 6 = idx := by rw [hpx, hgx_eq]; omega
      have hlx : s.px % 16 = 8 := by rw [hpx, hgx_eq]; omega
      have hvr : (16 : ℕ) / 16 - 1 = 0 := by omega
      simp only [hc0, hcC, hc1.1, hc1.2, and_self, ↓reduceIte, hk', hidx', hvr]
      let tgt := (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
      change (if tgt < 0 then _ else if 0 = tgt then _ else _)
      split_ifs with hlt hz
      · omega
      · refine ⟨hv_eq, Or.inr ⟨hlx, by omega, fun h => by simp at h⟩⟩
      · exact ⟨⟨fun _ _ => hv_eq, fun _ _ => hv_eq, fun _ _ => hv_eq, fun _ _ => hv_eq⟩,
          Or.inr (Or.inr (Or.inl ⟨⟨hlx, Or.inl (by simp)⟩, hv_eq⟩))⟩

theorem row0_move_inc_branch3 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ gx nx ny : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hgx1 : 14 ≤ gx) (hgx2 : gx ≤ 16)
    (hpx : s.px = 16 + 96 * k₀ + gx) (hpy : s.py = 4)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
    (hpre_or_post : (v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .incIn ∧
        IncPreState qs k₀ s) ∨
      (v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .incOut ∧ IncPostState qs k₀ s))
    (hport_old : ∀ idx < 6, nsmbIdxIsDown idx = false →
      evPortOW prob k₀ idx ∈ s.activeEvents →
      (idx = 1 ∧ s.py = 4 ∧ 16 + 96 * k₀ + 14 ≤ s.px ∧ s.px ≤ 16 + 96 * k₀ + 24) ∨
      (idx = 3 ∧ s.py = 8 ∧ 16 + 96 * k₀ + 44 ≤ s.px ∧ s.px ≤ 16 + 96 * k₀ + 56) ∨
      (idx = 5 ∧ s.py = 12 ∧ 16 + 96 * k₀ + 79 ≤ s.px ∧ s.px ≤ 16 + 96 * k₀ + 88) ∨
      s.px = 16 * (1 + 6 * k₀ + idx) + 8) :
    let evs' := syncZones (compileToNsmb game prob).zones s.goombas
      (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk nx ny s.goombas evs') := by
  have hkold := hgad.2.2 k₀ hk₀
  have hgad9_0 : evGad k₀ 9 ∉ s.activeEvents ∧ evGad k₀ 0 ∉ s.activeEvents := by
    rcases hpre_or_post with ⟨_, hpre⟩ | ⟨_, hpost⟩
    · refine ⟨hpre.2.2.2.2.2.2.1, ?_⟩
      rcases hpre.2.2.2.2.2.2.2 with h1 | h2 | hb3
      · rw [hpx] at h1; omega
      · intro hm; have := h2.2.2.2.1.1 hm; omega
      · intro hm; have := hb3.2.2.1.1 hm; omega
    · exact ⟨hpost.2.2.2.2.2.2.2.2.2.2, hpost.2.2.2.2.2.2.1⟩
  have hadj' := hadj; rw [hpx, hpy] at hadj'
  simp only [playerAdj_eq, show 16 + 96 * k₀ + gx > 0 by omega, show (4 : ℕ) > 0 by omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  have hze0 := mem_syncZones_gad_zone_eval game prob s.goombas
    (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents) hk₀
  rcases hadj' with heq | heq | heq | heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    by_cases h16 : gx = 16
    · subst h16
      rw [show 16 + 96 * k₀ + 16 + 1 = 16 + 96 * k₀ + 17 by omega] at hopen ⊢
      have hopen' := hopen
      rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen'
      have hev7 : evGad k₀ 7 ∉ s.activeEvents := by
        simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen'
      have hcInc0 : cIncGoombas k₀ s.goombas = 0 := by
        have h7n := mt hkold.2.2.2.2.2.2.2.1.2 hev7
        push Not at h7n
        simp only [cIncGoombas_eq]
        rw [List.count_eq_zero.2 h7n.1, List.count_eq_zero.2 h7n.2.1,
          List.count_eq_zero.2 h7n.2.2]
      have happ : applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 17) 4 s.activeEvents =
          s.activeEvents :=
        row0_applyCtrls_eq_self game prob k₀ 17 4 (by omega) (by omega) (by omega) _
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 17) 4 s.activeEvents) ↔
            evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8; rw [happ]
        exact (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 slot hs h6 h7 h8
      have hev9_out := hev_slot 9 (by omega) (by omega) (by omega) (by omega)
      rcases hpre_or_post with ⟨hv, hpre⟩ | ⟨hv, hpost⟩
      · have hbr3 : evGad k₀ 1 ∉ s.activeEvents ∧ evGad k₀ 2 ∈ s.activeEvents ∧
            (evGad k₀ 0 ∈ s.activeEvents ↔ s.px ≤ 16 + 96 * k₀ + 13) ∧
            qs[k₀]?.getD 0 ≤ s.goombas.count (16 + 96 * k₀ + 4, 0) ∧
            1 ≤ cIncGoombas k₀ s.goombas +
              (s.goombas.count (16 + 96 * k₀ + 4, 0) - qs[k₀]?.getD 0) ∧
            cIncGoombas k₀ s.goombas +
              (s.goombas.count (16 + 96 * k₀ + 4, 0) - qs[k₀]?.getD 0) ≤ 2 := by
          rcases hpre.2.2.2.2.2.2.2 with h1 | h2 | hb3
          · rw [hpx] at h1; omega
          · rw [hpx] at h2; omega
          · exact hb3
        have hkl : k₀ < qs.length := by rw [hgad.1]; exact hk₀
        let q := qs[k₀]
        let c40 := s.goombas.count (16 + 96 * k₀ + 4, 0)
        let g := prob.system.gadgets[k₀]
        have hqget : qs[k₀]? = some q := List.getElem?_eq_getElem hkl
        have hgget : prob.system.gadgets[k₀]? = some g := List.getElem?_eq_getElem hk₀
        have hqg : qs[k₀]?.getD 0 = q := by rw [hqget]; rfl
        have hgg : (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩) = g := by rw [hgget]; rfl
        let delta := c40 - q
        have hle_q : q ≤ c40 := by rw [← hqg]; exact hbr3.2.2.2.1
        have hdelta1 : 1 ≤ delta := by
          have := hbr3.2.2.2.2.1
          rw [hcInc0, hqg] at this; dsimp [c40, delta] at this ⊢; omega
        have hdelta2 : delta ≤ 2 := by
          have := hbr3.2.2.2.2.2
          rw [hcInc0, hqg] at this; dsimp [c40, delta] at this ⊢; omega
        have hc40_eq : q + delta = c40 := by dsimp [delta]; omega
        have hstep_sys : SystemStep (incDecNZPZInterval 1 2 1 2) prob.system
            ⟨qs, v⟩ ⟨qs.set k₀ c40, g.port .incOut⟩ := by
          rw [hv, hgg, ← hc40_eq]
          exact SystemStep.gadget hgget hqget
            (incDecNZPZInterval.inc q delta hdelta1 hdelta2)
        apply row0_gad_step_common game prob qs (qs.set k₀ c40) v (g.port .incOut) s k₀ 17 4
          hk₀ (by omega) (by omega) (by omega) (by omega)
          (lt_maxVertexBound_port prob (List.mem_of_getElem? hgget) .incOut)
          hgad hloc (hr.tail hstep_sys) (by omega) (by simp)
          (fun k' _ hne => by rw [List.getElem?_set_ne (by omega)])
        · dsimp only
          refine ⟨fun hm => absurd (hev9_out.1 hm) hgad9_0.1,
            fun hm => by
              rcases hkold.2.2.2.2.2.2.2.2.2.2.1 ((hev_slot 10 (by omega) (by omega)
                (by omega) (by omega)).1 hm) with h | h | h <;> rw [hpy] at h <;> omega,
            fun hm => by
              rcases hkold.2.2.2.2.2.2.2.2.2.2.2.1 ((hev_slot 11 (by omega) (by omega)
                (by omega) (by omega)).1 hm) with h | h | h <;> rw [hpy] at h <;> omega, ?_⟩
          split_ifs <;> try (exfalso; omega)
          simp only [GadIdleState_eq]
          rw [(hev_slot 0 (by omega) (by omega) (by omega) (by omega)),
            (hev_slot 1 (by omega) (by omega) (by omega) (by omega)),
            (hev_slot 3 (by omega) (by omega) (by omega) (by omega)),
            (hev_slot 4 (by omega) (by omega) (by omega) (by omega))]
          exact ⟨hcInc0, hpre.2.2.2.1, by simp [hkl, c40], hgad9_0.2, hbr3.1,
            hpre.2.2.2.2.1, hpre.2.2.2.2.2.1⟩
        · dsimp only; right; right; right; left
          exact ⟨Or.inl ⟨rfl, by omega, by omega⟩, hgg ▸ rfl⟩
        · intro idx hi hf hm
          rcases hport_old idx hi hf hm with h | h | h | h
          · left; exact ⟨h.1, rfl, by omega, by omega⟩
          · rw [hpy] at h; omega
          · rw [hpy] at h; omega
          · rw [hpx] at h; omega
        · intro _ _ _ h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · apply row0_gad_step_common game prob qs qs v v s k₀ 17 4 hk₀ (by omega) (by omega)
          (by omega) (by omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
        · dsimp only
          refine ⟨fun hm => absurd (hev9_out.1 hm) hgad9_0.1,
            fun hm => by
              rcases hkold.2.2.2.2.2.2.2.2.2.2.1 ((hev_slot 10 (by omega) (by omega)
                (by omega) (by omega)).1 hm) with h | h | h <;> rw [hpy] at h <;> omega,
            fun hm => by
              rcases hkold.2.2.2.2.2.2.2.2.2.2.2.1 ((hev_slot 11 (by omega) (by omega)
                (by omega) (by omega)).1 hm) with h | h | h <;> rw [hpy] at h <;> omega, ?_⟩
          split_ifs <;> try (exfalso; omega)
          simp only [GadIdleState_eq]
          rw [(hev_slot 0 (by omega) (by omega) (by omega) (by omega)),
            (hev_slot 1 (by omega) (by omega) (by omega) (by omega)),
            (hev_slot 3 (by omega) (by omega) (by omega) (by omega)),
            (hev_slot 4 (by omega) (by omega) (by omega) (by omega))]
          exact ⟨hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.1⟩
        · dsimp only; right; right; right; left; exact ⟨Or.inl ⟨rfl, by omega, by omega⟩, hv⟩
        · intro idx hi hf hm
          rcases hport_old idx hi hf hm with h | h | h | h
          · left; exact ⟨h.1, rfl, by omega, by omega⟩
          · rw [hpy] at h; omega
          · rw [hpy] at h; omega
          · rw [hpx] at h; omega
        · intro _ _ _ h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rw [show 16 + 96 * k₀ + gx + 1 = 16 + 96 * k₀ + (gx + 1) by omega] at hopen ⊢
      have h15 : gx = 14 ∨ gx = 15 := by omega
      have hopen1 : gx = 15 → evGad k₀ 1 ∉ s.activeEvents := by
        intro hg15; subst hg15
        have hopen' := hopen
        rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen'
        simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen'
      have happ : applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + (gx + 1)) 4
          s.activeEvents = s.activeEvents :=
        row0_applyCtrls_eq_self game prob k₀ (gx + 1) 4 (by omega) (by omega) (by omega) _
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + (gx + 1)) 4
              s.activeEvents) ↔ evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8; rw [happ]
        exact (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 slot hs h6 h7 h8
      have hev9_out := hev_slot 9 (by omega) (by omega) (by omega) (by omega)
      apply row0_gad_step_common game prob qs qs v v s k₀ (gx + 1) 4 hk₀ (by omega) (by omega)
        (by omega) (by omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        refine ⟨fun hm => absurd (hev9_out.1 hm) hgad9_0.1,
          fun hm => by
            rcases hkold.2.2.2.2.2.2.2.2.2.2.1 ((hev_slot 10 (by omega) (by omega)
              (by omega) (by omega)).1 hm) with h | h | h <;> rw [hpy] at h <;> omega,
          fun hm => by
            rcases hkold.2.2.2.2.2.2.2.2.2.2.2.1 ((hev_slot 11 (by omega) (by omega)
              (by omega) (by omega)).1 hm) with h | h | h <;> rw [hpy] at h <;> omega, ?_⟩
        split_ifs <;> try (exfalso; omega)
        rcases hpre_or_post with ⟨_, hpre⟩ | ⟨_, hpost⟩
        · left; simp only [IncPreState_eq] at hpre ⊢
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 2 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega), hev9_out]
          rcases hpre with ⟨_, _, _, hd, h3, h4, h9, h1 | h2 | hb3⟩
          · rw [hpx] at h1; omega
          · rcases h15 with rfl | rfl
            · refine ⟨trivial, by omega, by omega, hd, h3, h4, h9, Or.inr (Or.inl ?_)⟩
              exact ⟨by omega, h2.2.1, h2.2.2.1, ⟨fun hm => absurd hm hgad9_0.2, fun h => by omega⟩,
                h2.2.2.2.2.1, h2.2.2.2.2.2⟩
            · exact absurd h2.2.1 (hopen1 rfl)
          · refine ⟨trivial, by omega, by omega, hd, h3, h4, h9, Or.inr (Or.inr ?_)⟩
            exact ⟨hb3.1, hb3.2.1, ⟨fun hm => absurd hm hgad9_0.2, fun h => by omega⟩,
              hb3.2.2.2⟩
        · right; simp only [IncPostState_eq] at hpost ⊢
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega), hev9_out]
          exact ⟨trivial, by omega, by omega, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2⟩
      · dsimp only; right; right; left
        refine ⟨rfl, by omega, by omega, ?_⟩
        rcases hpre_or_post with ⟨hv, hpre⟩ | ⟨hv, hpost⟩
        · left; refine ⟨hv, ?_⟩
          simp only [IncPreState_eq] at hpre ⊢
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 2 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega), hev9_out]
          rcases hpre with ⟨_, _, _, hd, h3, h4, h9, h1 | h2 | hb3⟩
          · rw [hpx] at h1; omega
          · rcases h15 with rfl | rfl
            · refine ⟨trivial, by omega, by omega, hd, h3, h4, h9, Or.inr (Or.inl ?_)⟩
              exact ⟨by omega, h2.2.1, h2.2.2.1, ⟨fun hm => absurd hm hgad9_0.2, fun h => by omega⟩,
                h2.2.2.2.2.1, h2.2.2.2.2.2⟩
            · exact absurd h2.2.1 (hopen1 rfl)
          · refine ⟨trivial, by omega, by omega, hd, h3, h4, h9, Or.inr (Or.inr ?_)⟩
            exact ⟨hb3.1, hb3.2.1, ⟨fun hm => absurd hm hgad9_0.2, fun h => by omega⟩,
              hb3.2.2.2⟩
        · right; refine ⟨hv, ?_⟩
          simp only [IncPostState_eq] at hpost ⊢
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega), hev9_out]
          exact ⟨trivial, by omega, by omega, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2⟩
      · intro idx hi hf hm
        rcases hport_old idx hi hf hm with h | h | h | h
        · left; exact ⟨h.1, rfl, by omega, by omega⟩
        · rw [hpy] at h; omega
        · rw [hpy] at h; omega
        · rw [hpx] at h; omega
      · intro _ _ _ h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exfalso
    rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen
    simp [nsmbGadTile_eq, nsmbIsSolidTile_eq, show ¬(gx = 8 ∨ gx = 24) by omega] at hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    by_cases h14 : gx = 14
    · subst h14
      rw [show 16 + 96 * k₀ + 14 - 1 = 16 + 96 * k₀ + 13 by omega] at hopen
      rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen
      simp [nsmbGadTile_eq, nsmbIsSolidTile_eq, hgad9_0.2] at hopen
    · rw [show 16 + 96 * k₀ + gx - 1 = 16 + 96 * k₀ + (gx - 1) by omega] at hopen ⊢
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + (gx - 1)) 4
              s.activeEvents) ↔
            if gx - 1 = 14 ∧ slot = 0 then False else evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8
        by_cases hg15 : gx = 15
        · subst hg15
          have hc : (⟨16 + 96 * k₀ + 14, 4, evGad k₀ 0, false, true, false⟩ : NsmbLocCtrl) ∈
              nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
          rw [row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 14) 4 0 false hc (by omega)
            (by omega) (by omega) (by omega) (Or.inr rfl) s.goombas s.activeEvents slot hs h6 h7 h8]
          by_cases hs0 : slot = 0 <;> simp [hs0]
        · have happ : applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + (gx - 1)) 4
              s.activeEvents = s.activeEvents :=
            row0_applyCtrls_eq_self game prob k₀ (gx - 1) 4 (by omega) (by omega) (by omega) _
          rw [happ,
            (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 slot hs h6 h7 h8]
          simp [show gx - 1 ≠ 14 by omega]
      have hev9_out : evGad k₀ 9 ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + (gx - 1)) 4
              s.activeEvents) ↔ evGad k₀ 9 ∈ s.activeEvents := by
        simpa using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
      have hev0_out : evGad k₀ 0 ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + (gx - 1)) 4
              s.activeEvents) ↔ False := by
        have := hev_slot 0 (by omega) (by omega) (by omega) (by omega)
        by_cases hg15 : gx = 15 <;> simp_all [hgad9_0.2]
      have hkeep_eq : ∀ slot ∈ [1, 2, 3, 4],
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + (gx - 1)) 4
              s.activeEvents) ↔ evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hsl
        have hs12 : slot < 12 ∧ slot ≠ 6 ∧ slot ≠ 7 ∧ slot ≠ 8 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
          rcases hsl with rfl | rfl | rfl | rfl <;> omega
        have hne0 : slot ≠ 0 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
          rcases hsl with rfl | rfl | rfl | rfl <;> omega
        have h := hev_slot slot hs12.1 hs12.2.1 hs12.2.2.1 hs12.2.2.2
        simpa [hne0] using h
      apply row0_gad_step_common game prob qs qs v v s k₀ (gx - 1) 4 hk₀ (by omega) (by omega)
        (by omega) (by omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        refine ⟨fun hm => absurd (hev9_out.1 hm) hgad9_0.1,
          fun hm => by
            have h10 := hev_slot 10 (by omega) (by omega) (by omega) (by omega)
            simp only [show ¬(gx - 1 = 14 ∧ (10 : ℕ) = 0) by omega, ↓reduceIte] at h10
            rcases hkold.2.2.2.2.2.2.2.2.2.2.1 (h10.1 hm) with h | h | h <;>
              rw [hpy] at h <;> omega,
          fun hm => by
            have h11 := hev_slot 11 (by omega) (by omega) (by omega) (by omega)
            simp only [show ¬(gx - 1 = 14 ∧ (11 : ℕ) = 0) by omega, ↓reduceIte] at h11
            rcases hkold.2.2.2.2.2.2.2.2.2.2.2.1 (h11.1 hm) with h | h | h <;>
              rw [hpy] at h <;> omega, ?_⟩
        split_ifs <;> try (exfalso; omega)
        rcases hpre_or_post with ⟨_, hpre⟩ | ⟨_, hpost⟩
        · left; simp only [IncPreState_eq] at hpre ⊢
          rw [hev0_out, hkeep_eq 1 (by simp), hkeep_eq 2 (by simp), hkeep_eq 3 (by simp),
            hkeep_eq 4 (by simp), hev9_out]
          rcases hpre with ⟨_, _, _, hd, h3, h4, h9, h1 | h2 | hb3⟩
          · rw [hpx] at h1; omega
          · refine ⟨trivial, by omega, by omega, hd, h3, h4, h9, Or.inr (Or.inl ?_)⟩
            exact ⟨by omega, h2.2.1, h2.2.2.1, by simp [show ¬(16 + 96 * k₀ + (gx - 1) ≤
              16 + 96 * k₀ + 13) by omega], h2.2.2.2.2.1, h2.2.2.2.2.2⟩
          · refine ⟨trivial, by omega, by omega, hd, h3, h4, h9, Or.inr (Or.inr ?_)⟩
            exact ⟨hb3.1, hb3.2.1, by simp [show ¬(16 + 96 * k₀ + (gx - 1) ≤
              16 + 96 * k₀ + 13) by omega], hb3.2.2.2⟩
        · right; simp only [IncPostState_eq] at hpost ⊢
          rw [hev0_out, hkeep_eq 1 (by simp), hkeep_eq 3 (by simp), hkeep_eq 4 (by simp), hev9_out]
          exact ⟨trivial, by omega, by omega, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
            id, hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2⟩
      · dsimp only; right; right; left
        refine ⟨rfl, by omega, by omega, ?_⟩
        rcases hpre_or_post with ⟨hv, hpre⟩ | ⟨hv, hpost⟩
        · left; refine ⟨hv, ?_⟩
          simp only [IncPreState_eq] at hpre ⊢
          rw [hev0_out, hkeep_eq 1 (by simp), hkeep_eq 2 (by simp), hkeep_eq 3 (by simp),
            hkeep_eq 4 (by simp), hev9_out]
          rcases hpre with ⟨_, _, _, hd, h3, h4, h9, h1 | h2 | hb3⟩
          · rw [hpx] at h1; omega
          · refine ⟨trivial, by omega, by omega, hd, h3, h4, h9, Or.inr (Or.inl ?_)⟩
            exact ⟨by omega, h2.2.1, h2.2.2.1, by simp [show ¬(16 + 96 * k₀ + (gx - 1) ≤
              16 + 96 * k₀ + 13) by omega], h2.2.2.2.2.1, h2.2.2.2.2.2⟩
          · refine ⟨trivial, by omega, by omega, hd, h3, h4, h9, Or.inr (Or.inr ?_)⟩
            exact ⟨hb3.1, hb3.2.1, by simp [show ¬(16 + 96 * k₀ + (gx - 1) ≤
              16 + 96 * k₀ + 13) by omega], hb3.2.2.2⟩
        · right; refine ⟨hv, ?_⟩
          simp only [IncPostState_eq] at hpost ⊢
          rw [hev0_out, hkeep_eq 1 (by simp), hkeep_eq 3 (by simp), hkeep_eq 4 (by simp), hev9_out]
          exact ⟨trivial, by omega, by omega, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
            id, hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2⟩
      · intro idx hi hf hm
        rcases hport_old idx hi hf hm with h | h | h | h
        · left; exact ⟨h.1, rfl, by omega, by omega⟩
        · rw [hpy] at h; omega
        · rw [hpy] at h; omega
        · rw [hpx] at h; omega
      · intro _ _ _ h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exfalso
    rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen
    simp [nsmbGadTile_eq, nsmbIsSolidTile_eq] at hopen

end NsmbSoundnessPlayerRow0

end Papers.arxiv_2405_10546
