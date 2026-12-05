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

public import Papers.arxiv_2405_10546.NSMBSoundnessPlayerRow0

/-!
# NSMB Soundness Player Row-0 Step Preservation (Branches 1-7, Section 3)

This module proves step preservation for gadget-chamber branches `1, 2, 4, 5, 6, 7` in
`s.py < 16`, including abstract `pz` transitions.
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbSoundnessPlayerRow0Mid

theorem row0_idle_noctrl_step (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ gx' ny : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hgx' : gx' < 96) (hny4 : 4 ≤ ny) (hny16 : ny < 16)
    (hs_py16 : s.py < 16)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
    (hpx_old : 16 + 96 * k₀ ≤ s.px ∧ s.px < 16 + 96 * (k₀ + 1))
    (hidle : GadIdleState qs k₀ s)
    (hnot_pre1 : ¬(ny = 4 ∧ 11 ≤ gx' ∧ gx' ≤ 16))
    (hnot_pre2 : ¬(ny = 12 ∧ 76 ≤ gx' ∧ gx' ≤ 81))
    (hnone : ¬((ny = 4 ∧ (gx' = 9 ∨ gx' = 11 ∨ gx' = 12 ∨ gx' = 14)) ∨
      (ny = 8 ∧ (gx' = 42 ∨ gx' = 44)) ∨
      (ny = 12 ∧ (gx' = 74 ∨ gx' = 76 ∨ gx' = 77 ∨ gx' = 79))))
    (h9 : evGad k₀ 9 ∈ s.activeEvents →
      (ny = 4 ∧ (gx' = 8 ∨ gx' = 9 ∨ gx' = 10)) ∨ (gx' = 8 ∧ 4 ≤ ny))
    (h10 : evGad k₀ 10 ∈ s.activeEvents →
      (ny = 8 ∧ (gx' = 40 ∨ gx' = 41 ∨ gx' = 42 ∨ gx' = 43)) ∨ (gx' = 40 ∧ 8 ≤ ny))
    (h11 : evGad k₀ 11 ∈ s.activeEvents →
      (ny = 12 ∧ (gx' = 72 ∨ gx' = 73 ∨ gx' = 74 ∨ gx' = 75)) ∨ (gx' = 72 ∧ 12 ≤ ny))
    (hloc_r0 :
      let x0 := 16 + 96 * k₀
      let evs' := syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true (x0 + gx') ny s.activeEvents)
      let g := prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩
      let s' := NsmbState.mk (x0 + gx') ny s.goombas evs'
      ((gx' = 8 ∧ 4 ≤ ny) ∧ v = g.port .incIn) ∨
      (ny = 4 ∧ 9 ≤ gx' ∧ gx' ≤ 13 ∧ v = g.port .incIn ∧ (gx' = 10 → evGad k₀ 9 ∈ evs')) ∨
      (ny = 4 ∧ 14 ≤ gx' ∧ gx' ≤ 16 ∧
        ((v = g.port .incIn ∧ IncPreState qs k₀ s') ∨
         (v = g.port .incOut ∧ IncPostState qs k₀ s'))) ∨
      (((ny = 4 ∧ 17 ≤ gx' ∧ gx' ≤ 24) ∨ (4 < ny ∧ gx' = 24)) ∧ v = g.port .incOut) ∨
      (8 ≤ ny ∧ gx' = 40 ∧ v = g.port .pzIn) ∨
      (ny = 8 ∧ 41 ≤ gx' ∧ gx' ≤ 43 ∧ v = g.port .pzIn ∧ qs[k₀]?.getD 0 = 0 ∧
        (gx' = 43 → evGad k₀ 10 ∈ evs')) ∨
      (((ny = 8 ∧ 44 ≤ gx' ∧ gx' ≤ 56) ∨ (8 < ny ∧ gx' = 56)) ∧ v = g.port .pzOut) ∨
      (((12 ≤ ny ∧ gx' = 72) ∨ (ny = 12 ∧ 72 ≤ gx' ∧ gx' ≤ 78)) ∧ v = g.port .decNZIn ∧
        (gx' = 75 → evGad k₀ 11 ∈ evs')) ∨
      (ny = 12 ∧ 79 ≤ gx' ∧ gx' ≤ 81 ∧
        ((v = g.port .decNZIn ∧ DecPreState qs k₀ s') ∨
         (v = g.port .decNZOut ∧ DecPostState qs k₀ s'))) ∨
      (((ny = 12 ∧ 82 ≤ gx' ∧ gx' ≤ 88) ∨ (12 < ny ∧ gx' = 88)) ∧ v = g.port .decNZOut))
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
  have happ : applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + gx') ny s.activeEvents =
      s.activeEvents :=
    row0_applyCtrls_eq_self game prob k₀ gx' ny hgx' hny16 hnone _
  have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + gx') ny s.activeEvents) ↔
        evGad k₀ slot ∈ s.activeEvents) := by
    intro slot hs h6 h7 h8; rw [happ]
    exact (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 slot hs h6 h7 h8
  apply row0_gad_step_common game prob qs qs v v s k₀ gx' ny hk₀ hgx' hny4 hny16 hs_py16
    hloc.1 hgad hloc hr hpx_old rfl (fun _ _ _ => rfl)
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hm
      rcases h9 ((hev_slot 9 (by omega) (by omega) (by omega) (by omega)).1 hm) with
        ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, h⟩
      · left; exact ⟨rfl, Or.inl rfl⟩
      · left; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
      · left; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
      · right; left; exact ⟨hny16, rfl, h⟩
    · intro hm
      rcases h10 ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm) with
        ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, h⟩
      · left; exact ⟨rfl, Or.inl rfl⟩
      · left; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
      · left; exact ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
      · left; exact ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩
      · right; left; exact ⟨hny16, rfl, h⟩
    · intro hm
      rcases h11 ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm) with
        ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, h⟩
      · left; exact ⟨rfl, Or.inl rfl⟩
      · left; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
      · left; exact ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
      · left; exact ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩
      · right; left; exact ⟨hny16, rfl, h⟩
    · split_ifs <;> try (exfalso; omega)
      simp only [GadIdleState_eq] at hidle ⊢
      rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
        hev_slot 1 (by omega) (by omega) (by omega) (by omega),
        hev_slot 3 (by omega) (by omega) (by omega) (by omega),
        hev_slot 4 (by omega) (by omega) (by omega) (by omega)]
      exact hidle
  · exact hloc_r0
  · exact hport_keep
  · exact hdown_keep

private lemma row0_gadIdle {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {k₀ : ℕ}
    {s : NsmbState} (hkold : NsmbGadSoundK prob qs k₀ s)
    (h1 : ¬(s.py = 4 ∧ 16 + 96 * k₀ + 11 ≤ s.px ∧ s.px ≤ 16 + 96 * k₀ + 16))
    (h2 : ¬(s.py = 12 ∧ 16 + 96 * k₀ + 76 ≤ s.px ∧ s.px ≤ 16 + 96 * k₀ + 81)) :
    GadIdleState qs k₀ s := by
  have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [h1, h2, ↓reduceIte] at hr
  exact hr

private lemma row0_not_ev9 {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {k₀ : ℕ}
    {s : NsmbState} (hkold : NsmbGadSoundK prob qs k₀ s) (hpy16 : s.py < 16)
    (hx1 : s.py = 4 → ¬(s.px = 16 + 96 * k₀ + 8 ∨ s.px = 16 + 96 * k₀ + 9 ∨
      s.px = 16 + 96 * k₀ + 10))
    (hx2 : s.px = 16 + 96 * k₀ + 8 → ¬(4 ≤ s.py)) :
    evGad k₀ 9 ∉ s.activeEvents := by
  intro hm
  rcases hkold.2.2.2.2.2.2.2.2.2.1 hm with ⟨hy, hx⟩ | ⟨_, h, h4⟩ | ⟨h, _⟩
  · exact hx1 hy hx
  · exact hx2 h h4
  · omega

private lemma row0_not_ev10 {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {k₀ : ℕ}
    {s : NsmbState} (hkold : NsmbGadSoundK prob qs k₀ s) (hpy16 : s.py < 16)
    (hx1 : s.py = 8 → ¬(s.px = 16 + 96 * k₀ + 40 ∨ s.px = 16 + 96 * k₀ + 41 ∨
      s.px = 16 + 96 * k₀ + 42 ∨ s.px = 16 + 96 * k₀ + 43))
    (hx2 : s.px = 16 + 96 * k₀ + 40 → ¬(8 ≤ s.py)) :
    evGad k₀ 10 ∉ s.activeEvents := by
  intro hm
  rcases hkold.2.2.2.2.2.2.2.2.2.2.1 hm with ⟨hy, hx⟩ | ⟨_, h, h8⟩ | ⟨h, _⟩
  · exact hx1 hy hx
  · exact hx2 h h8
  · omega

private lemma row0_not_ev11 {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {k₀ : ℕ}
    {s : NsmbState} (hkold : NsmbGadSoundK prob qs k₀ s) (hpy16 : s.py < 16)
    (hx1 : s.py = 12 → ¬(s.px = 16 + 96 * k₀ + 72 ∨ s.px = 16 + 96 * k₀ + 73 ∨
      s.px = 16 + 96 * k₀ + 74 ∨ s.px = 16 + 96 * k₀ + 75))
    (hx2 : s.px = 16 + 96 * k₀ + 72 → ¬(12 ≤ s.py)) :
    evGad k₀ 11 ∉ s.activeEvents := by
  intro hm
  rcases hkold.2.2.2.2.2.2.2.2.2.2.2.1 hm with ⟨hy, hx⟩ | ⟨_, h, h12⟩ | ⟨h, _⟩
  · exact hx1 hy hx
  · exact hx2 h h12
  · omega

theorem row0_move_branch1 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ nx ny : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hpy4 : 4 ≤ s.py) (hpy16 : s.py < 16)
    (hpx : s.px = 16 + 96 * k₀ + 8)
    (hv : v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .incIn)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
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
  have hidle := row0_gadIdle hkold (by rw [hpx]; omega) (by rw [hpx]; omega)
  have hev10n := row0_not_ev10 (prob := prob) hkold hpy16
    (fun _ h => by rw [hpx] at h; omega) (fun h => by rw [hpx] at h; omega)
  have hev11n := row0_not_ev11 (prob := prob) hkold hpy16
    (fun _ h => by rw [hpx] at h; omega) (fun h => by rw [hpx] at h; omega)
  have hpkeep : ∀ g', g' = 8 ∨ g' = 9 → ∀ y' : ℕ, ∀ idx < 6, nsmbIdxIsDown idx = false →
      evPortOW prob k₀ idx ∈ s.activeEvents →
      (idx = 1 ∧ y' = 4 ∧ 14 ≤ g' ∧ g' ≤ 24) ∨
      (idx = 3 ∧ y' = 8 ∧ 44 ≤ g' ∧ g' ≤ 56) ∨
      (idx = 5 ∧ y' = 12 ∧ 79 ≤ g' ∧ g' ≤ 88) ∨
      16 + 96 * k₀ + g' = 16 * (1 + 6 * k₀ + idx) + 8 := by
    intro g' _ y' idx hi hf hm
    rcases hport_old idx hi hf hm with h | h | h | h
    · rw [hpx] at h; omega
    · rw [hpx] at h; omega
    · rw [hpx] at h; omega
    · rw [hpx] at h
      have hi0 : idx = 0 := by omega
      subst hi0
      exact absurd hm ((hloc.2.2.2.2.1 k₀ hk₀ 0 (by omega)).1 rfl
        (Or.inl ⟨hpy16, Or.inl ⟨rfl, Or.inl hpx⟩⟩))
  have hdown0 : evPortOW prob k₀ 0 ∉ s.activeEvents :=
    row0_down_of_s prob qs v s k₀ 0 hk₀ (by omega) hpy16 rfl hloc (Or.inl ⟨rfl, Or.inl hpx⟩)
  have hadj' := hadj; rw [hpx] at hadj'
  simp only [playerAdj_eq, show 16 + 96 * k₀ + 8 > 0 by omega, show s.py > 0 by omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  rcases hadj' with heq | heq | heq | heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    by_cases h4 : s.py = 4
    · rw [show 16 + 96 * k₀ + 8 + 1 = 16 + 96 * k₀ + 9 by omega, h4] at hopen ⊢
      have hc : (⟨16 + 96 * k₀ + 9, 4, evGad k₀ 9, true, true, false⟩ : NsmbLocCtrl) ∈
          nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 9) 4 s.activeEvents) ↔
            if slot = 9 then True else evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8
        simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 9) 4 9 true
          hc (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
          s.goombas s.activeEvents slot hs h6 h7 h8
      apply row0_gad_step_common game prob qs qs v v s k₀ 9 4 hk₀ (by omega) (by omega)
        (by omega) hpy16 hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        refine ⟨fun _ => Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩,
          fun hm => absurd ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm)
            (by simp [hev10n]),
          fun hm => absurd ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm)
            (by simp [hev11n]), ?_⟩
        split_ifs <;> try (exfalso; omega)
        exact ⟨hidle.1, hidle.2.1, hidle.2.2.1,
          mt (hev_slot 0 (by omega) (by omega) (by omega) (by omega)).1 (by simp [hidle.2.2.2.1]),
          mt (hev_slot 1 (by omega) (by omega) (by omega) (by omega)).1
            (by simp [hidle.2.2.2.2.1]),
          mt (hev_slot 3 (by omega) (by omega) (by omega) (by omega)).1
            (by simp [hidle.2.2.2.2.2.1]),
          mt (hev_slot 4 (by omega) (by omega) (by omega) (by omega)).1
            (by simp [hidle.2.2.2.2.2.2])⟩
      · dsimp only; right; left; exact ⟨rfl, by omega, by omega, hv, fun h => by omega⟩
      · exact hpkeep 9 (Or.inr rfl) 4
      · intro _ _ _ h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hdown0
        · omega
        · omega
    · exfalso
      rw [show 16 + 96 * k₀ + 8 + 1 = 16 + 96 * k₀ + 9 by omega] at hopen
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
        (by simp [nsmbGadTile_eq, h4]) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    by_cases h15 : s.py = 15
    · rw [h15, show (15 : ℕ) + 1 = 16 by omega]
      simpa [← hpx] using
        row0_move_8_up16 game prob qs v s k₀ 0 8 hk₀ (by omega) rfl hpx h15 hv hgad hloc hr
    · exact row0_idle_noctrl_step game prob qs v s k₀ 8 (s.py + 1) hk₀ (by omega) (by omega)
        (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
        (fun _ => Or.inr ⟨rfl, by omega⟩) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
        (Or.inl ⟨⟨rfl, by omega⟩, hv⟩) (hpkeep 8 (Or.inl rfl) (s.py + 1))
        (fun _ _ _ h => by
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown0 | omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exfalso
    rw [show 16 + 96 * k₀ + 8 - 1 = 16 + 96 * k₀ + 7 by omega] at hopen
    exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
      (by simp [nsmbGadTile_eq]; omega) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    by_cases h4 : s.py = 4
    · exfalso
      rw [h4, show (4 : ℕ) - 1 = 3 by omega] at hopen
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
        (by simp [nsmbGadTile_eq]) hopen
    · exact row0_idle_noctrl_step game prob qs v s k₀ 8 (s.py - 1) hk₀ (by omega) (by omega)
        (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
        (fun _ => Or.inr ⟨rfl, by omega⟩) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
        (Or.inl ⟨⟨rfl, by omega⟩, hv⟩) (hpkeep 8 (Or.inl rfl) (s.py - 1))
        (fun _ _ _ h => by
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown0 | omega)

theorem row0_move_branch2 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ gx nx ny : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hgx1 : 9 ≤ gx) (hgx2 : gx ≤ 13)
    (hpx : s.px = 16 + 96 * k₀ + gx) (hpy : s.py = 4)
    (hv : v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .incIn)
    (hgx10 : gx = 10 → evGad k₀ 9 ∈ s.activeEvents)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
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
  have hpnone : ∀ idx < 6, nsmbIdxIsDown idx = false → evPortOW prob k₀ idx ∈ s.activeEvents →
      False := by
    intro idx hi hf hm
    rcases hport_old idx hi hf hm with h | h | h | h
    · rw [hpx] at h; omega
    · rw [hpy] at h; omega
    · rw [hpy] at h; omega
    · rw [hpx] at h; omega
  have hev10n : evGad k₀ 10 ∉ s.activeEvents := by
    intro hm
    rcases hkold.2.2.2.2.2.2.2.2.2.2.1 hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · rw [hpx] at h; omega
    · rw [hpx] at h; omega
    · rw [hpy] at h; omega
  have hev11n : evGad k₀ 11 ∉ s.activeEvents := by
    intro hm
    rcases hkold.2.2.2.2.2.2.2.2.2.2.2.1 hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · rw [hpx] at h; omega
    · rw [hpx] at h; omega
    · rw [hpy] at h; omega
  have hdown0 : evPortOW prob k₀ 0 ∉ s.activeEvents :=
    row0_down_of_s prob qs v s k₀ 0 hk₀ (by omega) (by rw [hpy]; omega) rfl hloc
      (Or.inl ⟨rfl, Or.inr ⟨hpy, by rw [hpx]; omega, by rw [hpx]; omega⟩⟩)
  have hdown0_fn : ∀ {gx' ny : ℕ}, gx' ≤ 16 → ∀ idx < 6, nsmbIdxIsDown idx = true →
      Row0DownCond k₀ (16 + 96 * k₀ + gx') ny idx → evPortOW prob k₀ idx ∉ s.activeEvents :=
    fun _ idx _ _ h => by
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown0 | omega
  have hadj' := hadj; rw [hpx, hpy] at hadj'
  simp only [playerAdj_eq, show 16 + 96 * k₀ + gx > 0 by omega, show (4 : ℕ) > 0 by omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  rcases hadj' with heq | heq | heq | heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + gx + 1 = 16 + 96 * k₀ + (gx + 1) by omega] at hopen ⊢
    rcases (by omega : gx = 9 ∨ gx = 10 ∨ gx = 11 ∨ gx = 12 ∨ gx = 13) with
      rfl | rfl | rfl | rfl | rfl
    · have hopen' := hopen
      rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen'
      have hev9 : evGad k₀ 9 ∈ s.activeEvents := by
        simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen'
      have hkidle : GadIdleState qs k₀ s := by
        have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpx, hpy, ite_eq_right (by omega), ite_eq_right (by omega)] at hr; exact hr
      exact row0_idle_noctrl_step game prob qs v s k₀ 10 4 hk₀ (by omega) (by omega) (by omega)
        (by rw [hpy]; omega) hgad hloc hr (by omega) hkidle (by omega) (by omega) (by omega)
        (fun _ => Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩) (fun hm => absurd hm hev10n)
        (fun hm => absurd hm hev11n)
        (Or.inr (Or.inl ⟨rfl, by omega, by omega, hv, fun _ => by
          rw [row0_applyCtrls_eq_self game prob k₀ 10 4 (by omega) (by omega) (by omega)
              s.activeEvents,
            (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 9 (by omega)
              (by omega) (by omega) (by omega)]
          exact hev9⟩)) (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
        (hdown0_fn (by omega))
    · have hkidle : GadIdleState qs k₀ s := by
        have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpx, hpy, ite_eq_right (by omega), ite_eq_right (by omega)] at hr; exact hr
      have hc : (⟨16 + 96 * k₀ + 11, 4, evGad k₀ 9, false, true, false⟩ : NsmbLocCtrl) ∈
          nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 11) 4 s.activeEvents) ↔
            if slot = 9 then False else evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8
        simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 11) 4 9 false
          hc (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
          s.goombas s.activeEvents slot hs h6 h7 h8
      apply row0_gad_step_common game prob qs qs v v s k₀ 11 4 hk₀ (by omega) (by omega)
        (by omega) (by rw [hpy]; omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        refine ⟨fun hm => by
            have h := (hev_slot 9 (by omega) (by omega) (by omega) (by omega)).1 hm
            simp at h,
          fun hm => absurd ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm)
            (by simp [hev10n]),
          fun hm => absurd ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm)
            (by simp [hev11n]), ?_⟩
        split_ifs <;> try (exfalso; omega)
        left; simp only [IncPreState_eq]
        let evs' := syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 11) 4 s.activeEvents)
        have ho0 : evGad k₀ 0 ∈ evs' ↔ evGad k₀ 0 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 0 (by omega) (by omega) (by omega) (by omega)
        have ho1 : evGad k₀ 1 ∈ evs' ↔ evGad k₀ 1 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 1 (by omega) (by omega) (by omega) (by omega)
        have ho3 : evGad k₀ 3 ∈ evs' ↔ evGad k₀ 3 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 3 (by omega) (by omega) (by omega) (by omega)
        have ho4 : evGad k₀ 4 ∈ evs' ↔ evGad k₀ 4 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 4 (by omega) (by omega) (by omega) (by omega)
        have ho9 : evGad k₀ 9 ∈ evs' ↔ False := by
          simpa [evs'] using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
        rw [ho0, ho1, ho3, ho4, ho9]
        exact ⟨trivial, by omega, by omega, hkidle.2.1, hkidle.2.2.2.2.2.1, hkidle.2.2.2.2.2.2,
          fun h => h, Or.inl ⟨trivial, hkidle.2.2.2.1, hkidle.2.2.2.2.1, hkidle.1, hkidle.2.2.1⟩⟩
      · dsimp only; right; left; exact ⟨rfl, by omega, by omega, hv, fun h => by omega⟩
      · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
      · exact hdown0_fn (by omega)
    · have hkpre : IncPreState qs k₀ s := by
        have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpx, hpy] at hr; split_ifs at hr <;> try omega
        rcases hr with hpre | hpost
        · exact hpre
        · simp only [IncPostState_eq] at hpost; rw [hpx] at hpost; omega
      have h9n : evGad k₀ 9 ∉ s.activeEvents := hkpre.2.2.2.2.2.2.1
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 12) 4 s.activeEvents) ↔
            if evGad k₀ 0 ∈ s.activeEvents then evGad k₀ slot ∈ s.activeEvents
            else if slot = 0 then True else if slot = 1 then True
            else if slot = 2 then False else evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8
        rw [(syncZones_gad_self game prob k₀ hk₀ s.goombas _).1 slot hs h6 h7 h8]
        by_cases h0 : evGad k₀ 0 ∈ s.activeEvents
        · simp only [h0, ↓reduceIte]
          exact applyCtrls_gad_match_0_already game prob k₀ hk₀ s.activeEvents h0 slot hs
        · simp only [h0, ↓reduceIte]
          exact applyCtrls_gad_match_0_true game prob k₀ hk₀ s.activeEvents h0 slot hs
      apply row0_gad_step_common game prob qs qs v v s k₀ 12 4 hk₀ (by omega) (by omega)
        (by omega) (by rw [hpy]; omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        let evs' := syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 12) 4 s.activeEvents)
        have ho9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
          have this := hev_slot 9 (by omega) (by omega) (by omega) (by omega)
          by_cases h0 : evGad k₀ 0 ∈ s.activeEvents
          · simp only [h0, ↓reduceIte] at this; exact this
          · simp only [h0, ↓reduceIte, show (9 : ℕ) ≠ 0 by omega, show (9 : ℕ) ≠ 1 by omega,
              show (9 : ℕ) ≠ 2 by omega] at this; exact this
        have ho10 : evGad k₀ 10 ∈ evs' ↔ evGad k₀ 10 ∈ s.activeEvents := by
          have this := hev_slot 10 (by omega) (by omega) (by omega) (by omega)
          by_cases h0 : evGad k₀ 0 ∈ s.activeEvents
          · simp only [h0, ↓reduceIte] at this; exact this
          · simp only [h0, ↓reduceIte, show (10 : ℕ) ≠ 0 by omega, show (10 : ℕ) ≠ 1 by omega,
              show (10 : ℕ) ≠ 2 by omega] at this; exact this
        have ho11 : evGad k₀ 11 ∈ evs' ↔ evGad k₀ 11 ∈ s.activeEvents := by
          have this := hev_slot 11 (by omega) (by omega) (by omega) (by omega)
          by_cases h0 : evGad k₀ 0 ∈ s.activeEvents
          · simp only [h0, ↓reduceIte] at this; exact this
          · simp only [h0, ↓reduceIte, show (11 : ℕ) ≠ 0 by omega, show (11 : ℕ) ≠ 1 by omega,
              show (11 : ℕ) ≠ 2 by omega] at this; exact this
        refine ⟨fun hm => absurd (ho9.1 hm) h9n, fun hm => absurd (ho10.1 hm) hev10n,
          fun hm => absurd (ho11.1 hm) hev11n, ?_⟩
        split_ifs <;> try (exfalso; omega)
        left; simp only [IncPreState_eq] at hkpre ⊢
        rcases hkpre with ⟨_, _, _, hd, h3, h4, _, h1 | h2 | hb3⟩
        · have h0n := h1.2.1
          have ha : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
              (evGad k₀ slot ∈ evs' ↔ if slot = 0 then True else if slot = 1 then True
                else if slot = 2 then False else evGad k₀ slot ∈ s.activeEvents) := by
            intro sl hs h6 h7 h8; have := hev_slot sl hs h6 h7 h8
            simp only [h0n, ↓reduceIte] at this; exact this
          have hc41 : s.goombas.count (16 + 96 * k₀ + 4, 1) = 0 := by
            have := h1.2.2.2.1; simp only [cIncGoombas_eq] at this; omega
          rw [ho9, ha 3 (by omega) (by omega) (by omega) (by omega),
            ha 4 (by omega) (by omega) (by omega) (by omega),
            ha 0 (by omega) (by omega) (by omega) (by omega),
            ha 1 (by omega) (by omega) (by omega) (by omega),
            ha 2 (by omega) (by omega) (by omega) (by omega)]
          simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
            show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega,
            show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 0 by omega,
            show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega]
          exact ⟨trivial, by omega, by omega, hd, h3, h4, h9n, Or.inr (Or.inl
            ⟨by omega, trivial, fun f => f, ⟨fun _ => by omega, fun _ => trivial⟩, hc41,
              h1.2.2.2.2⟩)⟩
        · have h0y : evGad k₀ 0 ∈ s.activeEvents := h2.2.2.2.1.2 (by rw [hpx]; omega)
          have ha : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
              (evGad k₀ slot ∈ evs' ↔ evGad k₀ slot ∈ s.activeEvents) := by
            intro sl hs h6 h7 h8; have := hev_slot sl hs h6 h7 h8
            simp only [h0y, ↓reduceIte] at this; exact this
          rw [ho9, ha 3 (by omega) (by omega) (by omega) (by omega),
            ha 4 (by omega) (by omega) (by omega) (by omega),
            ha 0 (by omega) (by omega) (by omega) (by omega),
            ha 1 (by omega) (by omega) (by omega) (by omega),
            ha 2 (by omega) (by omega) (by omega) (by omega)]
          exact ⟨trivial, by omega, by omega, hd, h3, h4, h9n, Or.inr (Or.inl
            ⟨by omega, h2.2.1, h2.2.2.1, ⟨fun _ => by omega, fun _ => h0y⟩, h2.2.2.2.2.1,
              h2.2.2.2.2.2⟩)⟩
        · have h0y : evGad k₀ 0 ∈ s.activeEvents := hb3.2.2.1.2 (by rw [hpx]; omega)
          have ha : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
              (evGad k₀ slot ∈ evs' ↔ evGad k₀ slot ∈ s.activeEvents) := by
            intro sl hs h6 h7 h8; have := hev_slot sl hs h6 h7 h8
            simp only [h0y, ↓reduceIte] at this; exact this
          rw [ho9, ha 3 (by omega) (by omega) (by omega) (by omega),
            ha 4 (by omega) (by omega) (by omega) (by omega),
            ha 0 (by omega) (by omega) (by omega) (by omega),
            ha 1 (by omega) (by omega) (by omega) (by omega),
            ha 2 (by omega) (by omega) (by omega) (by omega)]
          exact ⟨trivial, by omega, by omega, hd, h3, h4, h9n, Or.inr (Or.inr
            ⟨hb3.1, hb3.2.1, ⟨fun _ => by omega, fun _ => h0y⟩, hb3.2.2.2⟩)⟩
      · dsimp only; right; left; exact ⟨rfl, by omega, by omega, hv, fun h => by omega⟩
      · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
      · exact hdown0_fn (by omega)
    · have hkpre : IncPreState qs k₀ s := by
        have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpx, hpy] at hr; split_ifs at hr <;> try omega
        rcases hr with hpre | hpost
        · exact hpre
        · simp only [IncPostState_eq] at hpost; rw [hpx] at hpost; omega
      have hopen' := hopen
      rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen'
      have hev0 : evGad k₀ 0 ∈ s.activeEvents := by
        simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen'
      have h9n : evGad k₀ 9 ∉ s.activeEvents := hkpre.2.2.2.2.2.2.1
      have happ := row0_applyCtrls_eq_self game prob k₀ 13 4 (by omega) (by omega) (by omega)
        s.activeEvents
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 13) 4 s.activeEvents) ↔
            evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8; rw [happ]
        exact (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 slot hs h6 h7 h8
      apply row0_gad_step_common game prob qs qs v v s k₀ 13 4 hk₀ (by omega) (by omega)
        (by omega) (by rw [hpy]; omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        refine ⟨fun hm => absurd ((hev_slot 9 (by omega) (by omega) (by omega) (by omega)).1 hm)
            h9n,
          fun hm => absurd ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm) hev10n,
          fun hm => absurd ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm) hev11n,
          ?_⟩
        split_ifs <;> try (exfalso; omega)
        left; simp only [IncPreState_eq] at hkpre ⊢
        rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
          hev_slot 1 (by omega) (by omega) (by omega) (by omega),
          hev_slot 2 (by omega) (by omega) (by omega) (by omega),
          hev_slot 3 (by omega) (by omega) (by omega) (by omega),
          hev_slot 4 (by omega) (by omega) (by omega) (by omega),
          hev_slot 9 (by omega) (by omega) (by omega) (by omega)]
        rcases hkpre with ⟨_, _, _, hd, h3, h4, _, h1 | h2 | hb3⟩
        · rw [hpx] at h1; omega
        · exact ⟨trivial, by omega, by omega, hd, h3, h4, h9n, Or.inr (Or.inl
            ⟨by omega, h2.2.1, h2.2.2.1, ⟨fun _ => by omega, fun _ => hev0⟩, h2.2.2.2.2.1,
              h2.2.2.2.2.2⟩)⟩
        · exact ⟨trivial, by omega, by omega, hd, h3, h4, h9n, Or.inr (Or.inr
            ⟨hb3.1, hb3.2.1, ⟨fun _ => by omega, fun _ => hev0⟩, hb3.2.2.2⟩)⟩
      · dsimp only; right; left; exact ⟨rfl, by omega, by omega, hv, fun h => by omega⟩
      · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
      · exact hdown0_fn (by omega)
    · have hkpre : IncPreState qs k₀ s := by
        have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpx, hpy] at hr; split_ifs at hr <;> try omega
        rcases hr with hpre | hpost
        · exact hpre
        · simp only [IncPostState_eq] at hpost; rw [hpx] at hpost; omega
      have h9n : evGad k₀ 9 ∉ s.activeEvents := hkpre.2.2.2.2.2.2.1
      have hc : (⟨16 + 96 * k₀ + 14, 4, evGad k₀ 0, false, true, false⟩ : NsmbLocCtrl) ∈
          nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 14) 4 s.activeEvents) ↔
            if slot = 0 then False else evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8
        simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 14) 4 0 false
          hc (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
          s.goombas s.activeEvents slot hs h6 h7 h8
      let evs' := syncZones (compileToNsmb game prob).zones s.goombas
        (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 14) 4 s.activeEvents)
      have hpre' : IncPreState qs k₀ (NsmbState.mk (16 + 96 * k₀ + 14) 4 s.goombas evs') := by
        simp only [IncPreState_eq] at hkpre ⊢
        have ho0 : evGad k₀ 0 ∈ evs' ↔ False := by
          simpa [evs'] using hev_slot 0 (by omega) (by omega) (by omega) (by omega)
        have ho1 : evGad k₀ 1 ∈ evs' ↔ evGad k₀ 1 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 1 (by omega) (by omega) (by omega) (by omega)
        have ho2 : evGad k₀ 2 ∈ evs' ↔ evGad k₀ 2 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 2 (by omega) (by omega) (by omega) (by omega)
        have ho3 : evGad k₀ 3 ∈ evs' ↔ evGad k₀ 3 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 3 (by omega) (by omega) (by omega) (by omega)
        have ho4 : evGad k₀ 4 ∈ evs' ↔ evGad k₀ 4 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 4 (by omega) (by omega) (by omega) (by omega)
        have ho9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
        rw [ho0, ho1, ho2, ho3, ho4, ho9]
        rcases hkpre with ⟨_, _, _, hd, h3, h4, _, h1 | h2 | hb3⟩
        · rw [hpx] at h1; omega
        · exact ⟨trivial, by omega, by omega, hd, h3, h4, h9n, Or.inr (Or.inl
            ⟨by omega, h2.2.1, h2.2.2.1, by simp [show ¬(16 + 96 * k₀ + 14 ≤ 16 + 96 * k₀ + 13)
              by omega], h2.2.2.2.2.1, h2.2.2.2.2.2⟩)⟩
        · exact ⟨trivial, by omega, by omega, hd, h3, h4, h9n, Or.inr (Or.inr
            ⟨hb3.1, hb3.2.1, by simp [show ¬(16 + 96 * k₀ + 14 ≤ 16 + 96 * k₀ + 13) by omega],
              hb3.2.2.2⟩)⟩
      apply row0_gad_step_common game prob qs qs v v s k₀ 14 4 hk₀ (by omega) (by omega)
        (by omega) (by rw [hpy]; omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        have ho9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
        have ho10 : evGad k₀ 10 ∈ evs' ↔ evGad k₀ 10 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 10 (by omega) (by omega) (by omega) (by omega)
        have ho11 : evGad k₀ 11 ∈ evs' ↔ evGad k₀ 11 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 11 (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun hm => absurd (ho9.1 hm) h9n, fun hm => absurd (ho10.1 hm) hev10n,
          fun hm => absurd (ho11.1 hm) hev11n, ?_⟩
        split_ifs <;> try (exfalso; omega)
        exact Or.inl hpre'
      · dsimp only; right; right; left; exact ⟨rfl, by omega, by omega, Or.inl ⟨hv, hpre'⟩⟩
      · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
      · exact hdown0_fn (by omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exfalso
    exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
      (by simp [nsmbGadTile_eq]; omega) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + gx - 1 = 16 + 96 * k₀ + (gx - 1) by omega] at hopen ⊢
    rcases (by omega : gx = 9 ∨ gx = 10 ∨ gx = 11 ∨ gx = 12 ∨ gx = 13) with
      rfl | rfl | rfl | rfl | rfl
    · have hkidle : GadIdleState qs k₀ s := by
        have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpx, hpy, ite_eq_right (by omega), ite_eq_right (by omega)] at hr; exact hr
      exact row0_idle_noctrl_step game prob qs v s k₀ 8 4 hk₀ (by omega) (by omega) (by omega)
        (by rw [hpy]; omega) hgad hloc hr (by omega) hkidle (by omega) (by omega) (by omega)
        (fun _ => Or.inl ⟨rfl, Or.inl rfl⟩) (fun hm => absurd hm hev10n)
        (fun hm => absurd hm hev11n) (Or.inl ⟨⟨rfl, by omega⟩, hv⟩)
        (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
        (hdown0_fn (by omega))
    · have hkidle : GadIdleState qs k₀ s := by
        have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpx, hpy, ite_eq_right (by omega), ite_eq_right (by omega)] at hr; exact hr
      have hc : (⟨16 + 96 * k₀ + 9, 4, evGad k₀ 9, true, true, false⟩ : NsmbLocCtrl) ∈
          nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 9) 4 s.activeEvents) ↔
            if slot = 9 then True else evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8
        simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 9) 4 9 true
          hc (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
          s.goombas s.activeEvents slot hs h6 h7 h8
      apply row0_gad_step_common game prob qs qs v v s k₀ 9 4 hk₀ (by omega) (by omega)
        (by omega) (by rw [hpy]; omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        refine ⟨fun _ => Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩,
          fun hm => absurd ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm)
            (by simp [hev10n]),
          fun hm => absurd ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm)
            (by simp [hev11n]), ?_⟩
        split_ifs <;> try (exfalso; omega)
        simp only [GadIdleState_eq] at hkidle ⊢
        let evs' := syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 9) 4 s.activeEvents)
        have ho0 : evGad k₀ 0 ∈ evs' ↔ evGad k₀ 0 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 0 (by omega) (by omega) (by omega) (by omega)
        have ho1 : evGad k₀ 1 ∈ evs' ↔ evGad k₀ 1 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 1 (by omega) (by omega) (by omega) (by omega)
        have ho3 : evGad k₀ 3 ∈ evs' ↔ evGad k₀ 3 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 3 (by omega) (by omega) (by omega) (by omega)
        have ho4 : evGad k₀ 4 ∈ evs' ↔ evGad k₀ 4 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 4 (by omega) (by omega) (by omega) (by omega)
        rw [ho0, ho1, ho3, ho4]; exact hkidle
      · dsimp only; right; left; exact ⟨rfl, by omega, by omega, hv, fun h => by omega⟩
      · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
      · exact hdown0_fn (by omega)
    · exfalso
      have hopen' := hopen
      rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen'
      have hev9 : evGad k₀ 9 ∈ s.activeEvents := by
        simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen'
      rcases hkold.2.2.2.2.2.2.2.2.2.1 hev9 with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
      · rw [hpx] at h; omega
      · rw [hpx] at h; omega
      · rw [hpy] at h; omega
    · have hkpre : IncPreState qs k₀ s := by
        have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpx, hpy] at hr; split_ifs at hr <;> try omega
        rcases hr with hpre | hpost
        · exact hpre
        · simp only [IncPostState_eq] at hpost; rw [hpx] at hpost; omega
      have h9n : evGad k₀ 9 ∉ s.activeEvents := hkpre.2.2.2.2.2.2.1
      have hc : (⟨16 + 96 * k₀ + 11, 4, evGad k₀ 9, false, true, false⟩ : NsmbLocCtrl) ∈
          nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 11) 4 s.activeEvents) ↔
            if slot = 9 then False else evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8
        simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 11) 4 9 false
          hc (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
          s.goombas s.activeEvents slot hs h6 h7 h8
      have h9out : evGad k₀ 9 ∈ syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 11) 4 s.activeEvents) ↔
          False := by simpa using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
      have hkeep : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 → slot ≠ 9 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 11) 4 s.activeEvents) ↔
            evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8 h9
        simpa [h9] using hev_slot slot hs h6 h7 h8
      apply row0_gad_step_common game prob qs qs v v s k₀ 11 4 hk₀ (by omega) (by omega)
        (by omega) (by rw [hpy]; omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        refine ⟨fun hm => absurd (h9out.1 hm) (by simp),
          fun hm => absurd ((hkeep 10 (by omega) (by omega) (by omega) (by omega) (by omega)).1 hm)
            hev10n,
          fun hm => absurd ((hkeep 11 (by omega) (by omega) (by omega) (by omega) (by omega)).1 hm)
            hev11n, ?_⟩
        split_ifs <;> try (exfalso; omega)
        left; simp only [IncPreState_eq] at hkpre ⊢
        rw [hkeep 0 (by omega) (by omega) (by omega) (by omega) (by omega),
          hkeep 1 (by omega) (by omega) (by omega) (by omega) (by omega),
          hkeep 2 (by omega) (by omega) (by omega) (by omega) (by omega),
          hkeep 3 (by omega) (by omega) (by omega) (by omega) (by omega),
          hkeep 4 (by omega) (by omega) (by omega) (by omega) (by omega), h9out]
        rcases hkpre with ⟨_, _, _, hd, h3, h4, _, h1 | h2 | hb3⟩
        · rw [hpx] at h1; omega
        · exact ⟨trivial, by omega, by omega, hd, h3, h4, id, Or.inr (Or.inl
            ⟨by omega, h2.2.1, h2.2.2.1, ⟨fun _ => by omega, fun _ =>
              h2.2.2.2.1.2 (by rw [hpx]; omega)⟩, h2.2.2.2.2.1, h2.2.2.2.2.2⟩)⟩
        · exact ⟨trivial, by omega, by omega, hd, h3, h4, id, Or.inr (Or.inr
            ⟨hb3.1, hb3.2.1, ⟨fun _ => by omega, fun _ =>
              hb3.2.2.1.2 (by rw [hpx]; omega)⟩, hb3.2.2.2⟩)⟩
      · dsimp only; right; left; exact ⟨rfl, by omega, by omega, hv, fun h => by omega⟩
      · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
      · exact hdown0_fn (by omega)
    · have hkpre : IncPreState qs k₀ s := by
        have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hpx, hpy] at hr; split_ifs at hr <;> try omega
        rcases hr with hpre | hpost
        · exact hpre
        · simp only [IncPostState_eq] at hpost; rw [hpx] at hpost; omega
      have h9n : evGad k₀ 9 ∉ s.activeEvents := hkpre.2.2.2.2.2.2.1
      have h0y : evGad k₀ 0 ∈ s.activeEvents := by
        rcases hkpre.2.2.2.2.2.2.2 with h1 | h2 | hb3
        · rw [hpx] at h1; omega
        · exact h2.2.2.2.1.2 (by rw [hpx])
        · exact hb3.2.2.1.2 (by rw [hpx])
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 12) 4 s.activeEvents) ↔
            evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8
        rw [(syncZones_gad_self game prob k₀ hk₀ s.goombas _).1 slot hs h6 h7 h8]
        exact applyCtrls_gad_match_0_already game prob k₀ hk₀ s.activeEvents h0y slot hs
      apply row0_gad_step_common game prob qs qs v v s k₀ 12 4 hk₀ (by omega) (by omega)
        (by omega) (by rw [hpy]; omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        refine ⟨fun hm => absurd ((hev_slot 9 (by omega) (by omega) (by omega) (by omega)).1 hm)
            h9n,
          fun hm => absurd ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm) hev10n,
          fun hm => absurd ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm) hev11n,
          ?_⟩
        split_ifs <;> try (exfalso; omega)
        left; simp only [IncPreState_eq] at hkpre ⊢
        rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
          hev_slot 1 (by omega) (by omega) (by omega) (by omega),
          hev_slot 2 (by omega) (by omega) (by omega) (by omega),
          hev_slot 3 (by omega) (by omega) (by omega) (by omega),
          hev_slot 4 (by omega) (by omega) (by omega) (by omega),
          hev_slot 9 (by omega) (by omega) (by omega) (by omega)]
        rcases hkpre with ⟨_, _, _, hd, h3, h4, _, h1 | h2 | hb3⟩
        · rw [hpx] at h1; omega
        · exact ⟨trivial, by omega, by omega, hd, h3, h4, h9n, Or.inr (Or.inl
            ⟨by omega, h2.2.1, h2.2.2.1, ⟨fun _ => by omega, fun _ => h0y⟩, h2.2.2.2.2.1,
              h2.2.2.2.2.2⟩)⟩
        · exact ⟨trivial, by omega, by omega, hd, h3, h4, h9n, Or.inr (Or.inr
            ⟨hb3.1, hb3.2.1, ⟨fun _ => by omega, fun _ => h0y⟩, hb3.2.2.2⟩)⟩
      · dsimp only; right; left; exact ⟨rfl, by omega, by omega, hv, fun h => by omega⟩
      · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
      · exact hdown0_fn (by omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exfalso
    exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
      (by simp [nsmbGadTile_eq]) hopen

theorem row0_move_branch4 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ gx nx ny : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hpx : s.px = 16 + 96 * k₀ + gx)
    (hpy16 : s.py < 16) (hbr : (s.py = 4 ∧ 17 ≤ gx ∧ gx ≤ 24) ∨ (4 < s.py ∧ gx = 24))
    (hv : v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .incOut)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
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
  have hidle := row0_gadIdle hkold
    (by rw [hpx]; rcases hbr with ⟨h4, h17, h24⟩ | ⟨h4, h24⟩ <;> omega)
    (by rw [hpx]; rcases hbr with ⟨h4, h17, h24⟩ | ⟨h4, h24⟩ <;> omega)
  have hev9n := row0_not_ev9 (prob := prob) hkold hpy16
    (fun _ h => by rw [hpx] at h; rcases hbr with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega)
    (fun h => by rw [hpx] at h; rcases hbr with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega)
  have hev10n := row0_not_ev10 (prob := prob) hkold hpy16
    (fun _ h => by rw [hpx] at h; rcases hbr with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega)
    (fun h => by rw [hpx] at h; rcases hbr with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega)
  have hev11n := row0_not_ev11 (prob := prob) hkold hpy16
    (fun _ h => by rw [hpx] at h; rcases hbr with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega)
    (fun h => by rw [hpx] at h; rcases hbr with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega)
  have hpkeep : ∀ g' y', ((y' = 4 ∧ 16 ≤ g' ∧ g' ≤ 24) ∨ (4 < y' ∧ g' = 24)) →
      ∀ idx < 6, nsmbIdxIsDown idx = false → evPortOW prob k₀ idx ∈ s.activeEvents →
      (idx = 1 ∧ y' = 4 ∧ 14 ≤ g' ∧ g' ≤ 24) ∨
      (idx = 3 ∧ y' = 8 ∧ 44 ≤ g' ∧ g' ≤ 56) ∨
      (idx = 5 ∧ y' = 12 ∧ 79 ≤ g' ∧ g' ≤ 88) ∨
      16 + 96 * k₀ + g' = 16 * (1 + 6 * k₀ + idx) + 8 := by
    intro g' y' hgy idx hi hf hm
    rcases hport_old idx hi hf hm with h | h | h | h <;> rw [hpx] at h
    · rcases hgy with ⟨rfl, _, _⟩ | ⟨_, rfl⟩
      · left; exact ⟨h.1, rfl, by omega, by omega⟩
      · right; right; right; rw [h.1]; omega
    · rcases hbr with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    · rcases hbr with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    · have hi1 : idx = 1 := by rcases hbr with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
      subst hi1
      rcases hgy with ⟨rfl, _, _⟩ | ⟨_, rfl⟩
      · left; exact ⟨rfl, rfl, by omega, by omega⟩
      · right; right; right; omega
  have hadj' := hadj; rw [hpx] at hadj'
  simp only [playerAdj_eq, show 16 + 96 * k₀ + gx > 0 by omega,
    show s.py > 0 by rcases hbr with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  rcases hadj' with heq | heq | heq | heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + gx + 1 = 16 + 96 * k₀ + (gx + 1) by omega] at hopen ⊢
    rcases hbr with ⟨h4, h17, h24⟩ | ⟨h4, rfl⟩
    · by_cases hg24 : gx = 24
      · exfalso; subst hg24
        exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
          (by simp [nsmbGadTile_eq, h4]) hopen
      · rw [h4] at hopen ⊢
        exact row0_idle_noctrl_step game prob qs v s k₀ (gx + 1) 4 hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, by omega, by omega⟩, hv⟩))))
          (hpkeep (gx + 1) 4 (Or.inl ⟨rfl, by omega, by omega⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    · exfalso
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
        (by simp [nsmbGadTile_eq]) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rcases hbr with ⟨h4, h17, h24⟩ | ⟨h4, rfl⟩
    · by_cases hg24 : gx = 24
      · subst hg24
        rw [h4] at hopen ⊢
        exact row0_idle_noctrl_step game prob qs v s k₀ 24 5 hk₀ (by omega) (by omega) (by omega)
          hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨by omega, rfl⟩, hv⟩))))
          (hpkeep 24 5 (Or.inr ⟨by omega, rfl⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
      · exfalso
        exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
          (by simp [nsmbGadTile_eq, h4]; omega) hopen
    · by_cases h15 : s.py = 15
      · rw [h15, show (15 : ℕ) + 1 = 16 by omega]
        simpa [← hpx] using
          row0_move_8_up16 game prob qs v s k₀ 1 24 hk₀ (by omega) rfl hpx h15 hv hgad hloc hr
      · exact row0_idle_noctrl_step game prob qs v s k₀ 24 (s.py + 1) hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨by omega, rfl⟩, hv⟩))))
          (hpkeep 24 (s.py + 1) (Or.inr ⟨by omega, rfl⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + gx - 1 = 16 + 96 * k₀ + (gx - 1) by omega] at hopen ⊢
    rcases hbr with ⟨h4, h17, h24⟩ | ⟨h4, rfl⟩
    · by_cases hg17 : gx = 17
      · subst hg17
        rw [h4] at hopen ⊢
        have happ := row0_applyCtrls_eq_self game prob k₀ 16 4 (by omega) (by omega) (by omega)
          s.activeEvents
        have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
            (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 16) 4 s.activeEvents) ↔
              evGad k₀ slot ∈ s.activeEvents) := by
          intro slot hs h6 h7 h8; rw [happ]
          exact (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 slot hs h6 h7 h8
        have hpost' : IncPostState qs k₀ (NsmbState.mk (16 + 96 * k₀ + 16) 4 s.goombas
            (syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 16) 4
                s.activeEvents))) := by
          simp only [IncPostState_eq]
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega),
            hev_slot 9 (by omega) (by omega) (by omega) (by omega)]
          exact ⟨trivial, by omega, by omega, hidle.1, hidle.2.1, hidle.2.2.1, hidle.2.2.2.1,
            hidle.2.2.2.2.1, hidle.2.2.2.2.2.1, hidle.2.2.2.2.2.2, hev9n⟩
        apply row0_gad_step_common game prob qs qs v v s k₀ 16 4 hk₀ (by omega) (by omega)
          (by omega) hpy16 hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
        · dsimp only
          refine ⟨fun hm => absurd ((hev_slot 9 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev9n,
            fun hm => absurd ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev10n,
            fun hm => absurd ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev11n, ?_⟩
          split_ifs <;> try (exfalso; omega)
          exact Or.inr hpost'
        · dsimp only; right; right; left; exact ⟨rfl, by omega, by omega, Or.inr ⟨hv, hpost'⟩⟩
        · exact hpkeep 16 4 (Or.inl ⟨rfl, by omega, by omega⟩)
        · intro _ _ _ h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · rw [h4] at hopen ⊢
        exact row0_idle_noctrl_step game prob qs v s k₀ (gx - 1) 4 hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, by omega, by omega⟩, hv⟩))))
          (hpkeep (gx - 1) 4 (Or.inl ⟨rfl, by omega, by omega⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    · exfalso
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
        (by simp [nsmbGadTile_eq]; omega) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rcases hbr with ⟨h4, h17, h24⟩ | ⟨h4, rfl⟩
    · exfalso
      rw [h4, show (4 : ℕ) - 1 = 3 by omega] at hopen
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
        (by simp [nsmbGadTile_eq]) hopen
    · by_cases h5 : s.py = 5
      · rw [h5, show (5 : ℕ) - 1 = 4 by omega]
        exact row0_idle_noctrl_step game prob qs v s k₀ 24 4 hk₀ (by omega) (by omega) (by omega)
          hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨rfl, by omega, by omega⟩, hv⟩))))
          (hpkeep 24 4 (Or.inl ⟨rfl, by omega, by omega⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
      · exact row0_idle_noctrl_step game prob qs v s k₀ 24 (s.py - 1) hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨by omega, rfl⟩, hv⟩))))
          (hpkeep 24 (s.py - 1) (Or.inr ⟨by omega, rfl⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)

theorem row0_move_branch5 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ nx ny : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hpy8 : 8 ≤ s.py) (hpy16 : s.py < 16)
    (hpx : s.px = 16 + 96 * k₀ + 40)
    (hv : v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .pzIn)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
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
  have hidle := row0_gadIdle hkold (by rw [hpx]; omega) (by rw [hpx]; omega)
  have hev9n := row0_not_ev9 (prob := prob) hkold hpy16
    (fun _ h => by rw [hpx] at h; omega) (fun h => by rw [hpx] at h; omega)
  have hev11n := row0_not_ev11 (prob := prob) hkold hpy16
    (fun _ h => by rw [hpx] at h; omega) (fun h => by rw [hpx] at h; omega)
  have hpnone : ∀ idx < 6, nsmbIdxIsDown idx = false → evPortOW prob k₀ idx ∈ s.activeEvents →
      False := by
    intro idx hi hf hm
    rcases hport_old idx hi hf hm with h | h | h | h
    · rw [hpx] at h; omega
    · rw [hpx] at h; omega
    · rw [hpx] at h; omega
    · rw [hpx] at h
      have hi2 : idx = 2 := by omega
      subst hi2; simp [nsmbIdxIsDown_eq] at hf
  have hdown2 : evPortOW prob k₀ 2 ∉ s.activeEvents :=
    row0_down_of_s prob qs v s k₀ 2 hk₀ (by omega) hpy16 rfl hloc
      (Or.inr (Or.inl ⟨rfl, Or.inl hpx⟩))
  have hadj' := hadj; rw [hpx] at hadj'
  simp only [playerAdj_eq, show 16 + 96 * k₀ + 40 > 0 by omega, show s.py > 0 by omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  rcases hadj' with heq | heq | heq | heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + 40 + 1 = 16 + 96 * k₀ + 41 by omega] at hopen ⊢
    by_cases h8 : s.py = 8
    · rw [h8] at hopen ⊢
      have hopen' := hopen
      rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen'
      have hev6 : evGad k₀ 6 ∉ s.activeEvents := by
        simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen'
      have hc40 : s.goombas.count (16 + 96 * k₀ + 4, 0) = 0 := by
        have hm := mt hkold.2.2.2.2.2.2.1.2 hev6
        exact List.count_eq_zero.2 hm
      have hq0 : qs[k₀]?.getD 0 = 0 := by rw [← hidle.2.2.1, hc40]
      exact row0_idle_noctrl_step game prob qs v s k₀ 41 8 hk₀ (by omega) (by omega) (by omega)
        hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
        (fun hm => absurd hm hev9n) (fun _ => Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
        (fun hm => absurd hm hev11n)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, by omega, by omega, hv, hq0, fun h => by omega⟩))))))
        (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
        (fun _ _ _ h => by
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown2 | omega)
    · exfalso
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
        (by simp [nsmbGadTile_eq, h8]) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    by_cases h15 : s.py = 15
    · rw [h15, show (15 : ℕ) + 1 = 16 by omega]
      simpa [← hpx] using
        row0_move_8_up16 game prob qs v s k₀ 2 40 hk₀ (by omega) rfl hpx h15 hv hgad hloc hr
    · exact row0_idle_noctrl_step game prob qs v s k₀ 40 (s.py + 1) hk₀ (by omega) (by omega)
        (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
        (fun hm => absurd hm hev9n) (fun _ => Or.inr ⟨rfl, by omega⟩)
        (fun hm => absurd hm hev11n)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, hv⟩)))))
        (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
        (fun _ _ _ h => by
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown2 | omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exfalso
    rw [show 16 + 96 * k₀ + 40 - 1 = 16 + 96 * k₀ + 39 by omega] at hopen
    exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
      (by simp [nsmbGadTile_eq]) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    by_cases h8 : s.py = 8
    · exfalso
      rw [h8, show (8 : ℕ) - 1 = 7 by omega] at hopen
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
        (by simp [nsmbGadTile_eq]) hopen
    · exact row0_idle_noctrl_step game prob qs v s k₀ 40 (s.py - 1) hk₀ (by omega) (by omega)
        (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
        (fun hm => absurd hm hev9n) (fun _ => Or.inr ⟨rfl, by omega⟩)
        (fun hm => absurd hm hev11n)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, hv⟩)))))
        (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
        (fun _ _ _ h => by
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown2 | omega)

theorem row0_move_branch6 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ gx nx ny : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hgx1 : 41 ≤ gx) (hgx2 : gx ≤ 43)
    (hpx : s.px = 16 + 96 * k₀ + gx) (hpy : s.py = 8)
    (hv : v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .pzIn)
    (hq0 : qs[k₀]?.getD 0 = 0) (_hgx43 : gx = 43 → evGad k₀ 10 ∈ s.activeEvents)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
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
  have hidle := row0_gadIdle hkold (by rw [hpx, hpy]; omega) (by rw [hpx, hpy]; omega)
  have hpnone : ∀ idx < 6, nsmbIdxIsDown idx = false → evPortOW prob k₀ idx ∈ s.activeEvents →
      False := by
    intro idx hi hf hm
    rcases hport_old idx hi hf hm with h | h | h | h
    · rw [hpy] at h; omega
    · rw [hpx] at h; omega
    · rw [hpy] at h; omega
    · rw [hpx] at h; omega
  have hev9n := row0_not_ev9 (prob := prob) hkold (by omega)
    (fun _ h => by rw [hpx] at h; omega) (fun h => by rw [hpx] at h; omega)
  have hev11n := row0_not_ev11 (prob := prob) hkold (by omega)
    (fun _ h => by rw [hpx] at h; omega) (fun h => by rw [hpx] at h; omega)
  have hdown2 : evPortOW prob k₀ 2 ∉ s.activeEvents :=
    row0_down_of_s prob qs v s k₀ 2 hk₀ (by omega) (by rw [hpy]; omega) rfl hloc
      (Or.inr (Or.inl ⟨rfl, Or.inr ⟨hpy, by rw [hpx]; omega, by rw [hpx]; omega⟩⟩))
  have hadj' := hadj; rw [hpx, hpy] at hadj'
  simp only [playerAdj_eq, show 16 + 96 * k₀ + gx > 0 by omega, show (8 : ℕ) > 0 by omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  rcases hadj' with heq | heq | heq | heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + gx + 1 = 16 + 96 * k₀ + (gx + 1) by omega] at hopen ⊢
    rcases (by omega : gx = 41 ∨ gx = 42 ∨ gx = 43) with rfl | rfl | rfl
    · have hc : (⟨16 + 96 * k₀ + 42, 8, evGad k₀ 10, true, true, false⟩ : NsmbLocCtrl) ∈
          nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 42) 8 s.activeEvents) ↔
            if slot = 10 then True else evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8
        simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 42) 8 10 true
          hc (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
          s.goombas s.activeEvents slot hs h6 h7 h8
      apply row0_gad_step_common game prob qs qs v v s k₀ 42 8 hk₀ (by omega) (by omega)
        (by omega) (by rw [hpy]; omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        let evs' := syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 42) 8 s.activeEvents)
        have ho9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
        have ho11 : evGad k₀ 11 ∈ evs' ↔ evGad k₀ 11 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 11 (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun hm => absurd (ho9.1 hm) hev9n,
          fun _ => Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩,
          fun hm => absurd (ho11.1 hm) hev11n, ?_⟩
        split_ifs <;> try (exfalso; omega)
        exact ⟨hidle.1, hidle.2.1, hidle.2.2.1,
          mt (hev_slot 0 (by omega) (by omega) (by omega) (by omega)).1 (by simp [hidle.2.2.2.1]),
          mt (hev_slot 1 (by omega) (by omega) (by omega) (by omega)).1
            (by simp [hidle.2.2.2.2.1]),
          mt (hev_slot 3 (by omega) (by omega) (by omega) (by omega)).1
            (by simp [hidle.2.2.2.2.2.1]),
          mt (hev_slot 4 (by omega) (by omega) (by omega) (by omega)).1
            (by simp [hidle.2.2.2.2.2.2])⟩
      · dsimp only; right; right; right; right; right; left
        exact ⟨rfl, by omega, by omega, hv, hq0, fun h => by omega⟩
      · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
      · intro _ _ _ h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown2 | omega
    · have hopen' := hopen
      rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen'
      have hev10 : evGad k₀ 10 ∈ s.activeEvents := by
        simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen'
      exact row0_idle_noctrl_step game prob qs v s k₀ 43 8 hk₀ (by omega) (by omega) (by omega)
        (by rw [hpy]; omega) hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
        (fun hm => absurd hm hev9n) (fun _ => Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)
        (fun hm => absurd hm hev11n)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, hv, hq0, fun _ =>
          by
            rw [row0_applyCtrls_eq_self game prob k₀ 43 8 (by omega) (by omega) (by omega)
                s.activeEvents,
              (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 10 (by omega)
                (by omega) (by omega) (by omega)]
            exact hev10⟩))))))
        (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
        (fun _ _ _ h => by
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown2 | omega)
    · have hc : (⟨16 + 96 * k₀ + 44, 8, evGad k₀ 10, false, true, false⟩ : NsmbLocCtrl) ∈
          nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 44) 8 s.activeEvents) ↔
            if slot = 10 then False else evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8
        simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 44) 8 10 false
          hc (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
          s.goombas s.activeEvents slot hs h6 h7 h8
      have hkl : k₀ < qs.length := by rw [hgad.1]; exact hk₀
      have hqget : qs[k₀]? = some 0 := by
        rw [List.getElem?_eq_getElem hkl] at hq0 ⊢; simpa using hq0
      have hgget : prob.system.gadgets[k₀]? = some prob.system.gadgets[k₀] :=
        List.getElem?_eq_getElem hk₀
      have hgg : (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩) = prob.system.gadgets[k₀] := by
        rw [hgget]; rfl
      have hqset : qs.set k₀ 0 = qs := List.ext_getElem (by simp) fun i h1 h2 => by
        by_cases hik : i = k₀
        · subst hik; have : qs[i]? = some 0 := hqget
          rw [List.getElem?_eq_getElem h2] at this
          rw [List.getElem_set_self (by simpa using h1)]; exact (Option.some.inj this).symm
        · rw [List.getElem_set_ne (Ne.symm hik)]
      have hstep_raw : SystemStep (incDecNZPZInterval 1 2 1 2) prob.system
          ⟨qs, v⟩ ⟨qs.set k₀ 0, prob.system.gadgets[k₀].port .pzOut⟩ := by
        rw [hv, hgg]
        exact SystemStep.gadget hgget hqget (incDecNZPZInterval.pz (a := 1) (b := 2) (c := 1) (d :=
          2))
      have hstep_sys : SystemStep (incDecNZPZInterval 1 2 1 2) prob.system
          ⟨qs, v⟩ ⟨qs, prob.system.gadgets[k₀].port .pzOut⟩ := by
        rwa [hqset] at hstep_raw
      apply row0_gad_step_common game prob qs qs v (prob.system.gadgets[k₀].port .pzOut)
        s k₀ 44 8 hk₀ (by omega) (by omega) (by omega) (by rw [hpy]; omega)
        (lt_maxVertexBound_port prob (List.mem_of_getElem? hgget) .pzOut)
        hgad hloc (hr.tail hstep_sys) (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        let evs' := syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 44) 8 s.activeEvents)
        have ho9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
        have ho10 : evGad k₀ 10 ∈ evs' ↔ False := by
          simpa [evs'] using hev_slot 10 (by omega) (by omega) (by omega) (by omega)
        have ho11 : evGad k₀ 11 ∈ evs' ↔ evGad k₀ 11 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 11 (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun hm => absurd (ho9.1 hm) hev9n, fun hm => False.elim (ho10.1 hm),
          fun hm => absurd (ho11.1 hm) hev11n, ?_⟩
        split_ifs <;> try (exfalso; omega)
        exact ⟨hidle.1, hidle.2.1, hidle.2.2.1,
          mt (hev_slot 0 (by omega) (by omega) (by omega) (by omega)).1 (by simp [hidle.2.2.2.1]),
          mt (hev_slot 1 (by omega) (by omega) (by omega) (by omega)).1
            (by simp [hidle.2.2.2.2.1]),
          mt (hev_slot 3 (by omega) (by omega) (by omega) (by omega)).1
            (by simp [hidle.2.2.2.2.2.1]),
          mt (hev_slot 4 (by omega) (by omega) (by omega) (by omega)).1
            (by simp [hidle.2.2.2.2.2.2])⟩
      · dsimp only; right; right; right; right; right; right; left
        exact ⟨Or.inl ⟨rfl, by omega, by omega⟩, hgg ▸ rfl⟩
      · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
      · intro _ _ _ h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown2 | omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exfalso
    exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
      (by simp [nsmbGadTile_eq, show ¬(gx = 8 ∨ gx = 24) by omega,
        show ¬(gx = 40 ∨ gx = 56) by omega]) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + gx - 1 = 16 + 96 * k₀ + (gx - 1) by omega] at hopen ⊢
    rcases (by omega : gx = 41 ∨ gx = 42 ∨ gx = 43) with rfl | rfl | rfl
    · exact row0_idle_noctrl_step game prob qs v s k₀ 40 8 hk₀ (by omega) (by omega) (by omega)
        (by rw [hpy]; omega) hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
        (fun hm => absurd hm hev9n) (fun _ => Or.inl ⟨rfl, Or.inl rfl⟩)
        (fun hm => absurd hm hev11n)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl, hv⟩)))))
        (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
        (fun _ _ _ h => by
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown2 | omega)
    · exact row0_idle_noctrl_step game prob qs v s k₀ 41 8 hk₀ (by omega) (by omega) (by omega)
        (by rw [hpy]; omega) hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
        (fun hm => absurd hm hev9n) (fun _ => Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
        (fun hm => absurd hm hev11n)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, hv, hq0,
          fun h => by omega⟩))))))
        (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
        (fun _ _ _ h => by
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown2 | omega)
    · have hc : (⟨16 + 96 * k₀ + 42, 8, evGad k₀ 10, true, true, false⟩ : NsmbLocCtrl) ∈
          nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 42) 8 s.activeEvents) ↔
            if slot = 10 then True else evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8
        simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 42) 8 10 true
          hc (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
          s.goombas s.activeEvents slot hs h6 h7 h8
      apply row0_gad_step_common game prob qs qs v v s k₀ 42 8 hk₀ (by omega) (by omega)
        (by omega) (by rw [hpy]; omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        let evs' := syncZones (compileToNsmb game prob).zones s.goombas
          (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 42) 8 s.activeEvents)
        have ho9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
        have ho11 : evGad k₀ 11 ∈ evs' ↔ evGad k₀ 11 ∈ s.activeEvents := by
          simpa [evs'] using hev_slot 11 (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun hm => absurd (ho9.1 hm) hev9n,
          fun _ => Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩,
          fun hm => absurd (ho11.1 hm) hev11n, ?_⟩
        split_ifs <;> try (exfalso; omega)
        exact ⟨hidle.1, hidle.2.1, hidle.2.2.1,
          mt (hev_slot 0 (by omega) (by omega) (by omega) (by omega)).1 (by simp [hidle.2.2.2.1]),
          mt (hev_slot 1 (by omega) (by omega) (by omega) (by omega)).1
            (by simp [hidle.2.2.2.2.1]),
          mt (hev_slot 3 (by omega) (by omega) (by omega) (by omega)).1
            (by simp [hidle.2.2.2.2.2.1]),
          mt (hev_slot 4 (by omega) (by omega) (by omega) (by omega)).1
            (by simp [hidle.2.2.2.2.2.2])⟩
      · dsimp only; right; right; right; right; right; left
        exact ⟨rfl, by omega, by omega, hv, hq0, fun h => by omega⟩
      · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
      · intro _ _ _ h
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown2 | omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exfalso
    exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
      (by simp [nsmbGadTile_eq]; omega) hopen

theorem row0_move_branch7 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ gx nx ny : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hpx : s.px = 16 + 96 * k₀ + gx)
    (hpy16 : s.py < 16) (hbr : (s.py = 8 ∧ 44 ≤ gx ∧ gx ≤ 56) ∨ (8 < s.py ∧ gx = 56))
    (hv : v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .pzOut)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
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
  have hidle : GadIdleState qs k₀ s := by
    have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hpx] at hr
    rcases hbr with ⟨_, _⟩ | ⟨_, _⟩
    · simp only [show ¬(s.py = 4 ∧ 16 + 96 * k₀ + 11 ≤ 16 + 96 * k₀ + gx ∧
          16 + 96 * k₀ + gx ≤ 16 + 96 * k₀ + 16) by omega,
        show ¬(s.py = 12 ∧ 16 + 96 * k₀ + 76 ≤ 16 + 96 * k₀ + gx ∧
          16 + 96 * k₀ + gx ≤ 16 + 96 * k₀ + 81) by omega, ↓reduceIte] at hr
      exact hr
    · simp only [show ¬(s.py = 4 ∧ 16 + 96 * k₀ + 11 ≤ 16 + 96 * k₀ + gx ∧
          16 + 96 * k₀ + gx ≤ 16 + 96 * k₀ + 16) by omega,
        show ¬(s.py = 12 ∧ 16 + 96 * k₀ + 76 ≤ 16 + 96 * k₀ + gx ∧
          16 + 96 * k₀ + gx ≤ 16 + 96 * k₀ + 81) by omega, ↓reduceIte] at hr
      exact hr
  have hev9n : evGad k₀ 9 ∉ s.activeEvents := by
    intro hm
    rcases hkold.2.2.2.2.2.2.2.2.2.1 hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _⟩
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · omega
  have hev10n : evGad k₀ 10 ∉ s.activeEvents := by
    intro hm
    rcases hkold.2.2.2.2.2.2.2.2.2.2.1 hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _⟩
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · omega
  have hev11n : evGad k₀ 11 ∉ s.activeEvents := by
    intro hm
    rcases hkold.2.2.2.2.2.2.2.2.2.2.2.1 hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _⟩
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · omega
  have hpkeep : ∀ g' y', ((y' = 8 ∧ 44 ≤ g' ∧ g' ≤ 56) ∨ (8 < y' ∧ g' = 56)) →
      ∀ idx < 6, nsmbIdxIsDown idx = false → evPortOW prob k₀ idx ∈ s.activeEvents →
      (idx = 1 ∧ y' = 4 ∧ 14 ≤ g' ∧ g' ≤ 24) ∨
      (idx = 3 ∧ y' = 8 ∧ 44 ≤ g' ∧ g' ≤ 56) ∨
      (idx = 5 ∧ y' = 12 ∧ 79 ≤ g' ∧ g' ≤ 88) ∨
      16 + 96 * k₀ + g' = 16 * (1 + 6 * k₀ + idx) + 8 := by
    intro g' y' hgy idx hi hf hm
    rcases hport_old idx hi hf hm with h | h | h | h <;> rw [hpx] at h
    · rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases hgy with ⟨rfl, _, _⟩ | ⟨_, rfl⟩
      · right; left; exact ⟨h.1, rfl, by omega, by omega⟩
      · right; right; right; rw [h.1]; omega
    · rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hi3 : idx = 3 := by rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      subst hi3
      rcases hgy with ⟨rfl, _, _⟩ | ⟨_, rfl⟩
      · right; left; exact ⟨rfl, rfl, by omega, by omega⟩
      · right; right; right; omega
  have hadj' := hadj; rw [hpx] at hadj'
  simp only [playerAdj_eq, show 16 + 96 * k₀ + gx > 0 by omega,
    show s.py > 0 by rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  rcases hadj' with heq | heq | heq | heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + gx + 1 = 16 + 96 * k₀ + (gx + 1) by omega] at hopen ⊢
    rcases hbr with ⟨h8, h44, h56⟩ | ⟨h8, rfl⟩
    · by_cases hg56 : gx = 56
      · exfalso; subst hg56
        exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
          (by simp [nsmbGadTile_eq, h8]) hopen
      · rw [h8] at hopen ⊢
        exact row0_idle_noctrl_step game prob qs v s k₀ (gx + 1) 8 hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inl ⟨rfl, by omega, by omega⟩, hv⟩)))))))
          (hpkeep (gx + 1) 8 (Or.inl ⟨rfl, by omega, by omega⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    · exfalso
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
        (by simp [nsmbGadTile_eq]) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rcases hbr with ⟨h8, h44, h56⟩ | ⟨h8, rfl⟩
    · by_cases hg56 : gx = 56
      · subst hg56
        rw [h8] at hopen ⊢
        exact row0_idle_noctrl_step game prob qs v s k₀ 56 9 hk₀ (by omega) (by omega) (by omega)
          hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inr ⟨by omega, rfl⟩, hv⟩)))))))
          (hpkeep 56 9 (Or.inr ⟨by omega, rfl⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
      · exfalso; rw [h8] at hopen
        exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
          (by simp [nsmbGadTile_eq, show ¬(gx = 8 ∨ gx = 24) by omega,
            show ¬(gx = 40 ∨ gx = 56) by omega]) hopen
    · by_cases h15 : s.py = 15
      · rw [h15, show (15 : ℕ) + 1 = 16 by omega]
        simpa [← hpx] using
          row0_move_8_up16 game prob qs v s k₀ 3 56 hk₀ (by omega) rfl hpx h15 hv hgad hloc hr
      · exact row0_idle_noctrl_step game prob qs v s k₀ 56 (s.py + 1) hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inr ⟨by omega, rfl⟩, hv⟩)))))))
          (hpkeep 56 (s.py + 1) (Or.inr ⟨by omega, rfl⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + gx - 1 = 16 + 96 * k₀ + (gx - 1) by omega] at hopen ⊢
    rcases hbr with ⟨h8, h44, h56⟩ | ⟨h8, rfl⟩
    · by_cases hg44 : gx = 44
      · exfalso; subst hg44; rw [h8] at hopen
        rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen
        have : evGad k₀ 10 ∈ s.activeEvents := by
          simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen
        exact hev10n this
      · rw [h8] at hopen ⊢
        by_cases hg45 : gx = 45
        · subst hg45
          have hc : (⟨16 + 96 * k₀ + 44, 8, evGad k₀ 10, false, true, false⟩ : NsmbLocCtrl) ∈
              nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
          have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
              (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
                (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 44) 8 s.activeEvents) ↔
                if slot = 10 then False else evGad k₀ slot ∈ s.activeEvents) := by
            intro slot hs h6 h7 h8'
            simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 44) 8 10 false
              hc (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
              s.goombas s.activeEvents slot hs h6 h7 h8'
          apply row0_gad_step_common game prob qs qs v v s k₀ 44 8 hk₀ (by omega) (by omega)
            (by omega) hpy16 hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
          · dsimp only
            let evs' := syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 44) 8 s.activeEvents)
            have ho9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
              simpa [evs'] using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
            have ho10 : evGad k₀ 10 ∈ evs' ↔ False := by
              simpa [evs'] using hev_slot 10 (by omega) (by omega) (by omega) (by omega)
            have ho11 : evGad k₀ 11 ∈ evs' ↔ evGad k₀ 11 ∈ s.activeEvents := by
              simpa [evs'] using hev_slot 11 (by omega) (by omega) (by omega) (by omega)
            refine ⟨fun hm => absurd (ho9.1 hm) hev9n, fun hm => False.elim (ho10.1 hm),
              fun hm => absurd (ho11.1 hm) hev11n, ?_⟩
            split_ifs <;> try (exfalso; omega)
            simp only [GadIdleState_eq] at hidle ⊢
            have ho0 : evGad k₀ 0 ∈ evs' ↔ evGad k₀ 0 ∈ s.activeEvents := by
              simpa [evs'] using hev_slot 0 (by omega) (by omega) (by omega) (by omega)
            have ho1 : evGad k₀ 1 ∈ evs' ↔ evGad k₀ 1 ∈ s.activeEvents := by
              simpa [evs'] using hev_slot 1 (by omega) (by omega) (by omega) (by omega)
            have ho3 : evGad k₀ 3 ∈ evs' ↔ evGad k₀ 3 ∈ s.activeEvents := by
              simpa [evs'] using hev_slot 3 (by omega) (by omega) (by omega) (by omega)
            have ho4 : evGad k₀ 4 ∈ evs' ↔ evGad k₀ 4 ∈ s.activeEvents := by
              simpa [evs'] using hev_slot 4 (by omega) (by omega) (by omega) (by omega)
            rw [ho0, ho1, ho3, ho4]; exact hidle
          · dsimp only; right; right; right; right; right; right; left
            exact ⟨Or.inl ⟨rfl, by omega, by omega⟩, hv⟩
          · exact hpkeep 44 8 (Or.inl ⟨rfl, by omega, by omega⟩)
          · intro _ _ _ h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        · exact row0_idle_noctrl_step game prob qs v s k₀ (gx - 1) 8 hk₀ (by omega) (by omega)
            (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
            (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨Or.inl ⟨rfl, by omega, by omega⟩, hv⟩)))))))
            (hpkeep (gx - 1) 8 (Or.inl ⟨rfl, by omega, by omega⟩))
            (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    · exfalso
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
        (by simp [nsmbGadTile_eq]; omega) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rcases hbr with ⟨h8, h44, h56⟩ | ⟨h8, rfl⟩
    · exfalso
      rw [h8, show (8 : ℕ) - 1 = 7 by omega] at hopen
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
        (by simp [nsmbGadTile_eq, show ¬(gx = 8 ∨ gx = 24) by omega]) hopen
    · by_cases h9 : s.py = 9
      · rw [h9, show (9 : ℕ) - 1 = 8 by omega]
        exact row0_idle_noctrl_step game prob qs v s k₀ 56 8 hk₀ (by omega) (by omega) (by omega)
          hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inl ⟨rfl, by omega, by omega⟩, hv⟩)))))))
          (hpkeep 56 8 (Or.inl ⟨rfl, by omega, by omega⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
      · exact row0_idle_noctrl_step game prob qs v s k₀ 56 (s.py - 1) hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inr ⟨by omega, rfl⟩, hv⟩)))))))
          (hpkeep 56 (s.py - 1) (Or.inr ⟨by omega, rfl⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)

end NsmbSoundnessPlayerRow0Mid

end Papers.arxiv_2405_10546
