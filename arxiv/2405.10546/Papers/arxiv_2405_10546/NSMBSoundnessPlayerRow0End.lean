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

public import Papers.arxiv_2405_10546.NSMBSoundnessPlayerRow0Mid

/-!
# NSMB Soundness Player Row-0 Step Preservation Completion (Section 3, Theorem 3.1)

This module proves step preservation for gadget-chamber branches `8, 9, 10` (including abstract
`decNZ` transitions) and combines all 10 branches into `nsmbSoundInv_player_row0`.
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbSoundnessPlayerRow0End

private theorem row0_move_branch8 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ gx nx ny : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hpx : s.px = 16 + 96 * k₀ + gx)
    (hpy16 : s.py < 16) (hbr : (12 ≤ s.py ∧ gx = 72) ∨ (s.py = 12 ∧ 72 ≤ gx ∧ gx ≤ 78))
    (hv : v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .decNZIn)
    (_hgx75 : gx = 75 → evGad k₀ 11 ∈ s.activeEvents)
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
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · rw [hpx] at h
      have hi4 : idx = 4 := by rcases hbr with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
      subst hi4; simp [nsmbIdxIsDown_eq] at hf
  have hev9n : evGad k₀ 9 ∉ s.activeEvents := by
    intro hm
    rcases hkold.2.2.2.2.2.2.2.2.2.1 hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · omega
  have hev10n : evGad k₀ 10 ∉ s.activeEvents := by
    intro hm
    rcases hkold.2.2.2.2.2.2.2.2.2.2.1 hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
    · omega
  have hdown4 : evPortOW prob k₀ 4 ∉ s.activeEvents := by
    apply row0_down_of_s prob qs v s k₀ 4 hk₀ (by omega) hpy16 rfl hloc
    rcases hbr with ⟨_, rfl⟩ | ⟨h12, h72, h78⟩
    · exact Or.inr (Or.inr ⟨rfl, Or.inl hpx⟩)
    · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨h12, by rw [hpx]; omega, by rw [hpx]; omega⟩⟩)
  have hadj' := hadj; rw [hpx] at hadj'
  simp only [playerAdj_eq, show 16 + 96 * k₀ + gx > 0 by omega,
    show s.py > 0 by rcases hbr with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  have hget_idle : gx ≤ 75 → GadIdleState qs k₀ s := by
    intro hle
    have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hpx] at hr
    simp only [show ¬(s.py = 4 ∧ 16 + 96 * k₀ + 11 ≤ 16 + 96 * k₀ + gx ∧
          16 + 96 * k₀ + gx ≤ 16 + 96 * k₀ + 16) by omega,
      show ¬(s.py = 12 ∧ 16 + 96 * k₀ + 76 ≤ 16 + 96 * k₀ + gx ∧
          16 + 96 * k₀ + gx ≤ 16 + 96 * k₀ + 81) by omega, ↓reduceIte] at hr
    exact hr
  have hget_pre : 76 ≤ gx → s.py = 12 → DecPreState qs k₀ s := by
    intro hge h12
    have hr := hkold.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hpx, h12] at hr
    rcases hbr with ⟨_, rfl⟩ | ⟨_, _, h78⟩
    · omega
    · simp only [show 12 = 12 ∧ 16 + 96 * k₀ + 76 ≤ 16 + 96 * k₀ + gx ∧
          16 + 96 * k₀ + gx ≤ 16 + 96 * k₀ + 81 by omega,
        show ¬((12 : ℕ) = 4 ∧ 16 + 96 * k₀ + 11 ≤ 16 + 96 * k₀ + gx ∧
          16 + 96 * k₀ + gx ≤ 16 + 96 * k₀ + 16) by omega, ↓reduceIte] at hr
      rcases hr with hpre | hpost
      · exact hpre
      · simp only [DecPostState_eq] at hpost; rw [hpx] at hpost; omega
  rcases hadj' with heq | heq | heq | heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + gx + 1 = 16 + 96 * k₀ + (gx + 1) by omega] at hopen ⊢
    rcases hbr with ⟨h12, rfl⟩ | ⟨h12, h72, h78⟩
    · by_cases hpy12 : s.py = 12
      · rw [hpy12] at hopen ⊢
        exact row0_idle_noctrl_step game prob qs v s k₀ 73 12 hk₀ (by omega) (by omega) (by omega)
          hpy16 hgad hloc hr (by omega) (hget_idle (by omega)) (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n)
          (fun _ => Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inr ⟨rfl, by omega, by omega⟩, hv, fun h => by omega⟩))))))))
          (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
          (fun _ _ _ h => by
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega)
      · exfalso
        exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
          (by simp [nsmbGadTile_eq, hpy12]) hopen
    · rw [h12] at hopen ⊢
      rcases (by omega : gx = 72 ∨ gx = 73 ∨ gx = 74 ∨ gx = 75 ∨ gx = 76 ∨ gx = 77 ∨ gx = 78) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact row0_idle_noctrl_step game prob qs v s k₀ 73 12 hk₀ (by omega) (by omega) (by omega)
          hpy16 hgad hloc hr (by omega) (hget_idle (by omega)) (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n)
          (fun _ => Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inr ⟨rfl, by omega, by omega⟩, hv, fun h => by omega⟩))))))))
          (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
          (fun _ _ _ h => by
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega)
      · have hidle := hget_idle (by omega)
        have hc : (⟨16 + 96 * k₀ + 74, 12, evGad k₀ 11, true, true, false⟩ : NsmbLocCtrl) ∈
            nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
        have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
            (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 74) 12 s.activeEvents) ↔
              if slot = 11 then True else evGad k₀ slot ∈ s.activeEvents) := by
          intro slot hs h6 h7 h8
          simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 74) 12 11
            true hc (by omega) (by omega) (by omega) (by omega)
            (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
            s.goombas s.activeEvents slot hs h6 h7 h8
        apply row0_gad_step_common game prob qs qs v v s k₀ 74 12 hk₀ (by omega) (by omega)
          (by omega) hpy16 hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
        · dsimp only
          let evs' := syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 74) 12 s.activeEvents)
          have ho9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
          have ho10 : evGad k₀ 10 ∈ evs' ↔ evGad k₀ 10 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 10 (by omega) (by omega) (by omega) (by omega)
          refine ⟨fun hm => absurd (ho9.1 hm) hev9n, fun hm => absurd (ho10.1 hm) hev10n,
            fun _ => Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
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
        · dsimp only; right; right; right; right; right; right; right; left
          exact ⟨Or.inr ⟨rfl, by omega, by omega⟩, hv, fun h => by omega⟩
        · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
        · intro _ _ _ h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega
      · have hopen' := hopen
        rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen'
        have hev11 : evGad k₀ 11 ∈ s.activeEvents := by
          simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen'
        exact row0_idle_noctrl_step game prob qs v s k₀ 75 12 hk₀ (by omega) (by omega) (by omega)
          hpy16 hgad hloc hr (by omega) (hget_idle (by omega)) (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n)
          (fun _ => Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inr ⟨rfl, by omega, by omega⟩, hv, fun _ => by
              rw [row0_applyCtrls_eq_self game prob k₀ 75 12 (by omega) (by omega) (by omega)
                  s.activeEvents,
                (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 11 (by omega)
                  (by omega) (by omega) (by omega)]
              exact hev11⟩))))))))
          (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
          (fun _ _ _ h => by
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega)
      · have hidle := hget_idle (by omega)
        have hc : (⟨16 + 96 * k₀ + 76, 12, evGad k₀ 11, false, true, false⟩ : NsmbLocCtrl) ∈
            nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
        have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
            (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 76) 12 s.activeEvents) ↔
              if slot = 11 then False else evGad k₀ slot ∈ s.activeEvents) := by
          intro slot hs h6 h7 h8
          simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 76) 12 11
            false hc (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
            s.goombas s.activeEvents slot hs h6 h7 h8
        apply row0_gad_step_common game prob qs qs v v s k₀ 76 12 hk₀ (by omega) (by omega)
          (by omega) hpy16 hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
        · dsimp only
          let evs' := syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 76) 12 s.activeEvents)
          have ho9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
          have ho10 : evGad k₀ 10 ∈ evs' ↔ evGad k₀ 10 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 10 (by omega) (by omega) (by omega) (by omega)
          have ho11 : evGad k₀ 11 ∈ evs' ↔ False := by
            simpa [evs'] using hev_slot 11 (by omega) (by omega) (by omega) (by omega)
          refine ⟨fun hm => absurd (ho9.1 hm) hev9n, fun hm => absurd (ho10.1 hm) hev10n,
            fun hm => False.elim (ho11.1 hm), ?_⟩
          split_ifs <;> try (exfalso; omega)
          left; simp only [DecPreState_eq]
          have ho0 : evGad k₀ 0 ∈ evs' ↔ evGad k₀ 0 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 0 (by omega) (by omega) (by omega) (by omega)
          have ho1 : evGad k₀ 1 ∈ evs' ↔ evGad k₀ 1 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 1 (by omega) (by omega) (by omega) (by omega)
          have ho3 : evGad k₀ 3 ∈ evs' ↔ evGad k₀ 3 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 3 (by omega) (by omega) (by omega) (by omega)
          have ho4 : evGad k₀ 4 ∈ evs' ↔ evGad k₀ 4 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 4 (by omega) (by omega) (by omega) (by omega)
          rw [ho0, ho1, ho3, ho4, ho11]
          exact ⟨trivial, by omega, by omega, hidle.1, hidle.2.2.2.1, hidle.2.2.2.2.1, fun f => f,
            Or.inl ⟨trivial, hidle.2.2.2.2.2.1, hidle.2.2.2.2.2.2, hidle.2.1, hidle.2.2.1⟩⟩
        · dsimp only; right; right; right; right; right; right; right; left
          exact ⟨Or.inr ⟨rfl, by omega, by omega⟩, hv, fun h => by omega⟩
        · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
        · intro _ _ _ h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega
      · have hkpre := hget_pre (by omega) h12
        have h11n : evGad k₀ 11 ∉ s.activeEvents := hkpre.2.2.2.2.2.2.1
        have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
            (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 77) 12 s.activeEvents) ↔
              if evGad k₀ 3 ∈ s.activeEvents then evGad k₀ slot ∈ s.activeEvents
              else if slot = 3 then True else if slot = 4 then True
              else if slot = 5 then False else evGad k₀ slot ∈ s.activeEvents) := by
          intro slot hs h6 h7 h8
          rw [(syncZones_gad_self game prob k₀ hk₀ s.goombas _).1 slot hs h6 h7 h8]
          by_cases h3 : evGad k₀ 3 ∈ s.activeEvents
          · simp only [h3, ↓reduceIte]
            exact applyCtrls_gad_match_3_already game prob k₀ hk₀ s.activeEvents h3 slot hs
          · simp only [h3, ↓reduceIte]
            exact applyCtrls_gad_match_3_true game prob k₀ hk₀ s.activeEvents h3 slot hs
        apply row0_gad_step_common game prob qs qs v v s k₀ 77 12 hk₀ (by omega) (by omega)
          (by omega) hpy16 hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
        · dsimp only
          let evs' := syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 77) 12 s.activeEvents)
          have ho9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
            have this := hev_slot 9 (by omega) (by omega) (by omega) (by omega)
            by_cases h3 : evGad k₀ 3 ∈ s.activeEvents
            · simp only [h3, ↓reduceIte] at this; exact this
            · simp only [h3, ↓reduceIte, show (9 : ℕ) ≠ 3 by omega, show (9 : ℕ) ≠ 4 by omega,
                show (9 : ℕ) ≠ 5 by omega] at this; exact this
          have ho10 : evGad k₀ 10 ∈ evs' ↔ evGad k₀ 10 ∈ s.activeEvents := by
            have this := hev_slot 10 (by omega) (by omega) (by omega) (by omega)
            by_cases h3 : evGad k₀ 3 ∈ s.activeEvents
            · simp only [h3, ↓reduceIte] at this; exact this
            · simp only [h3, ↓reduceIte, show (10 : ℕ) ≠ 3 by omega, show (10 : ℕ) ≠ 4 by omega,
                show (10 : ℕ) ≠ 5 by omega] at this; exact this
          have ho11 : evGad k₀ 11 ∈ evs' ↔ evGad k₀ 11 ∈ s.activeEvents := by
            have this := hev_slot 11 (by omega) (by omega) (by omega) (by omega)
            by_cases h3 : evGad k₀ 3 ∈ s.activeEvents
            · simp only [h3, ↓reduceIte] at this; exact this
            · simp only [h3, ↓reduceIte, show (11 : ℕ) ≠ 3 by omega, show (11 : ℕ) ≠ 4 by omega,
                show (11 : ℕ) ≠ 5 by omega] at this; exact this
          refine ⟨fun hm => absurd (ho9.1 hm) hev9n, fun hm => absurd (ho10.1 hm) hev10n,
            fun hm => absurd (ho11.1 hm) h11n, ?_⟩
          split_ifs <;> try (exfalso; omega)
          left; simp only [DecPreState_eq] at hkpre ⊢
          rcases hkpre with ⟨_, _, _, hi, h0, h1, _, h1b | h2b | h3b⟩
          · have h3n := h1b.2.1
            have ha : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
                (evGad k₀ slot ∈ evs' ↔ if slot = 3 then True else if slot = 4 then True
                  else if slot = 5 then False else evGad k₀ slot ∈ s.activeEvents) := by
              intro sl hs h6 h7 h8; have := hev_slot sl hs h6 h7 h8
              simp only [h3n, ↓reduceIte] at this; exact this
            rw [ho11, ha 0 (by omega) (by omega) (by omega) (by omega),
              ha 1 (by omega) (by omega) (by omega) (by omega),
              ha 3 (by omega) (by omega) (by omega) (by omega),
              ha 4 (by omega) (by omega) (by omega) (by omega),
              ha 5 (by omega) (by omega) (by omega) (by omega)]
            simp only [↓reduceIte, show (0 : ℕ) ≠ 3 by omega,
              show (0 : ℕ) ≠ 4 by omega, show (0 : ℕ) ≠ 5 by omega, show (1 : ℕ) ≠ 3 by omega,
              show (1 : ℕ) ≠ 4 by omega, show (1 : ℕ) ≠ 5 by omega, show (4 : ℕ) ≠ 3 by omega,
              show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega]
            exact ⟨trivial, by omega, by omega, hi, h0, h1, h11n, Or.inr (Or.inl
              ⟨by omega, trivial, fun f => f, ⟨fun _ => by omega, fun _ => trivial⟩,
                by rw [h1b.2.2.2.1, h1b.2.2.2.2]; omega⟩)⟩
          · have h3y : evGad k₀ 3 ∈ s.activeEvents := h2b.2.2.2.1.2 (by rw [hpx]; omega)
            have ha : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
                (evGad k₀ slot ∈ evs' ↔ evGad k₀ slot ∈ s.activeEvents) := by
              intro sl hs h6 h7 h8; have := hev_slot sl hs h6 h7 h8
              simp only [h3y, ↓reduceIte] at this; exact this
            rw [ho11, ha 0 (by omega) (by omega) (by omega) (by omega),
              ha 1 (by omega) (by omega) (by omega) (by omega),
              ha 3 (by omega) (by omega) (by omega) (by omega),
              ha 4 (by omega) (by omega) (by omega) (by omega),
              ha 5 (by omega) (by omega) (by omega) (by omega)]
            exact ⟨trivial, by omega, by omega, hi, h0, h1, h11n, Or.inr (Or.inl
              ⟨by omega, h2b.2.1, h2b.2.2.1, ⟨fun _ => by omega, fun _ => h3y⟩, h2b.2.2.2.2⟩)⟩
          · have h3y : evGad k₀ 3 ∈ s.activeEvents := h3b.2.2.1.2 (by rw [hpx]; omega)
            have ha : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
                (evGad k₀ slot ∈ evs' ↔ evGad k₀ slot ∈ s.activeEvents) := by
              intro sl hs h6 h7 h8; have := hev_slot sl hs h6 h7 h8
              simp only [h3y, ↓reduceIte] at this; exact this
            rw [ho11, ha 0 (by omega) (by omega) (by omega) (by omega),
              ha 1 (by omega) (by omega) (by omega) (by omega),
              ha 3 (by omega) (by omega) (by omega) (by omega),
              ha 4 (by omega) (by omega) (by omega) (by omega),
              ha 5 (by omega) (by omega) (by omega) (by omega)]
            exact ⟨trivial, by omega, by omega, hi, h0, h1, h11n, Or.inr (Or.inr
              ⟨h3b.1, h3b.2.1, ⟨fun _ => by omega, fun _ => h3y⟩, h3b.2.2.2⟩)⟩
        · dsimp only; right; right; right; right; right; right; right; left
          exact ⟨Or.inr ⟨rfl, by omega, by omega⟩, hv, fun h => by omega⟩
        · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
        · intro _ _ _ h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega
      · have hkpre := hget_pre (by omega) h12
        have hopen' := hopen
        rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen'
        have hev3 : evGad k₀ 3 ∈ s.activeEvents := by
          simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen'
        have h11n : evGad k₀ 11 ∉ s.activeEvents := hkpre.2.2.2.2.2.2.1
        have happ := row0_applyCtrls_eq_self game prob k₀ 78 12 (by omega) (by omega) (by omega)
          s.activeEvents
        have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
            (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 78) 12 s.activeEvents) ↔
              evGad k₀ slot ∈ s.activeEvents) := by
          intro slot hs h6 h7 h8; rw [happ]
          exact (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 slot hs h6 h7 h8
        apply row0_gad_step_common game prob qs qs v v s k₀ 78 12 hk₀ (by omega) (by omega)
          (by omega) hpy16 hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
        · dsimp only
          refine ⟨fun hm => absurd ((hev_slot 9 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev9n,
            fun hm => absurd ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev10n,
            fun hm => absurd ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm) h11n,
            ?_⟩
          split_ifs <;> try (exfalso; omega)
          left; simp only [DecPreState_eq] at hkpre ⊢
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega),
            hev_slot 5 (by omega) (by omega) (by omega) (by omega),
            hev_slot 11 (by omega) (by omega) (by omega) (by omega)]
          rcases hkpre with ⟨_, _, _, hi, h0, h1, _, h1b | h2b | h3b⟩
          · rw [hpx] at h1b; omega
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11n, Or.inr (Or.inl
              ⟨by omega, h2b.2.1, h2b.2.2.1, ⟨fun _ => by omega, fun _ => hev3⟩, h2b.2.2.2.2⟩)⟩
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11n, Or.inr (Or.inr
              ⟨h3b.1, h3b.2.1, ⟨fun _ => by omega, fun _ => hev3⟩, h3b.2.2.2⟩)⟩
        · dsimp only; right; right; right; right; right; right; right; left
          exact ⟨Or.inr ⟨rfl, by omega, by omega⟩, hv, fun h => by omega⟩
        · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
        · intro _ _ _ h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega
      · have hkpre := hget_pre (by omega) h12
        have h11n : evGad k₀ 11 ∉ s.activeEvents := hkpre.2.2.2.2.2.2.1
        have hc : (⟨16 + 96 * k₀ + 79, 12, evGad k₀ 3, false, true, false⟩ : NsmbLocCtrl) ∈
            nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
        have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
            (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 79) 12 s.activeEvents) ↔
              if slot = 3 then False else evGad k₀ slot ∈ s.activeEvents) := by
          intro slot hs h6 h7 h8
          simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 79) 12 3
            false hc (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
            s.goombas s.activeEvents slot hs h6 h7 h8
        have hpre' : DecPreState qs k₀ (NsmbState.mk (16 + 96 * k₀ + 79) 12 s.goombas
            (syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 79) 12
                s.activeEvents))) := by
          simp only [DecPreState_eq] at hkpre ⊢
          let evs' := syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 79) 12 s.activeEvents)
          have ho0 : evGad k₀ 0 ∈ evs' ↔ evGad k₀ 0 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 0 (by omega) (by omega) (by omega) (by omega)
          have ho1 : evGad k₀ 1 ∈ evs' ↔ evGad k₀ 1 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 1 (by omega) (by omega) (by omega) (by omega)
          have ho3 : evGad k₀ 3 ∈ evs' ↔ False := by
            simpa [evs'] using hev_slot 3 (by omega) (by omega) (by omega) (by omega)
          have ho4 : evGad k₀ 4 ∈ evs' ↔ evGad k₀ 4 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 4 (by omega) (by omega) (by omega) (by omega)
          have ho5 : evGad k₀ 5 ∈ evs' ↔ evGad k₀ 5 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 5 (by omega) (by omega) (by omega) (by omega)
          have ho11 : evGad k₀ 11 ∈ evs' ↔ evGad k₀ 11 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 11 (by omega) (by omega) (by omega) (by omega)
          rw [ho0, ho1, ho3, ho4, ho5, ho11]
          rcases hkpre with ⟨_, _, _, hi, h0, h1, _, h1b | h2b | h3b⟩
          · rw [hpx] at h1b; omega
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11n, Or.inr (Or.inl
              ⟨by omega, h2b.2.1, h2b.2.2.1, by simp [show ¬(16 + 96 * k₀ + 79 ≤ 16 + 96 * k₀ + 78)
                by omega], h2b.2.2.2.2⟩)⟩
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11n, Or.inr (Or.inr
              ⟨h3b.1, h3b.2.1, by simp [show ¬(16 + 96 * k₀ + 79 ≤ 16 + 96 * k₀ + 78) by omega],
                h3b.2.2.2⟩)⟩
        apply row0_gad_step_common game prob qs qs v v s k₀ 79 12 hk₀ (by omega) (by omega)
          (by omega) hpy16 hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
        · dsimp only
          let evs' := syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 79) 12 s.activeEvents)
          have ho9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
          have ho10 : evGad k₀ 10 ∈ evs' ↔ evGad k₀ 10 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 10 (by omega) (by omega) (by omega) (by omega)
          have ho11 : evGad k₀ 11 ∈ evs' ↔ evGad k₀ 11 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 11 (by omega) (by omega) (by omega) (by omega)
          refine ⟨fun hm => absurd (ho9.1 hm) hev9n, fun hm => absurd (ho10.1 hm) hev10n,
            fun hm => absurd (ho11.1 hm) h11n, ?_⟩
          split_ifs <;> try (exfalso; omega)
          exact Or.inl hpre'
        · dsimp only; right; right; right; right; right; right; right; right; left
          exact ⟨rfl, by omega, by omega, Or.inl ⟨hv, hpre'⟩⟩
        · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
        · intro _ _ _ h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rcases hbr with ⟨h12, rfl⟩ | ⟨h12, h72, h78⟩
    · by_cases h15 : s.py = 15
      · rw [h15, show (15 : ℕ) + 1 = 16 by omega]
        simpa [← hpx] using
          row0_move_8_up16 game prob qs v s k₀ 4 72 hk₀ (by omega) rfl hpx h15 hv hgad hloc hr
      · exact row0_idle_noctrl_step game prob qs v s k₀ 72 (s.py + 1) hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) (hget_idle (by omega)) (by omega) (by omega)
          (by omega) (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n)
          (fun _ => Or.inr ⟨rfl, by omega⟩)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inl ⟨by omega, rfl⟩, hv, fun h => by omega⟩))))))))
          (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
          (fun _ _ _ h => by
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega)
    · by_cases hg72 : gx = 72
      · subst hg72; rw [h12] at hopen ⊢
        exact row0_idle_noctrl_step game prob qs v s k₀ 72 13 hk₀ (by omega) (by omega) (by omega)
          hpy16 hgad hloc hr (by omega) (hget_idle (by omega)) (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n)
          (fun _ => Or.inr ⟨rfl, by omega⟩)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inl ⟨by omega, rfl⟩, hv, fun h => by omega⟩))))))))
          (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
          (fun _ _ _ h => by
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega)
      · exfalso; rw [h12] at hopen
        exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
          (by simp [nsmbGadTile_eq, show ¬(gx = 8 ∨ gx = 24) by omega,
            show ¬(gx = 40 ∨ gx = 56) by omega, show ¬(gx = 72 ∨ gx = 88) by omega]) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + gx - 1 = 16 + 96 * k₀ + (gx - 1) by omega] at hopen ⊢
    rcases hbr with ⟨h12, rfl⟩ | ⟨h12, h72, h78⟩
    · exfalso
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
        (by simp [nsmbGadTile_eq]) hopen
    · rw [h12] at hopen ⊢
      rcases (by omega : gx = 72 ∨ gx = 73 ∨ gx = 74 ∨ gx = 75 ∨ gx = 76 ∨ gx = 77 ∨ gx = 78) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso
        exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
          (by simp [nsmbGadTile_eq]) hopen
      · exact row0_idle_noctrl_step game prob qs v s k₀ 72 12 hk₀ (by omega) (by omega) (by omega)
          hpy16 hgad hloc hr (by omega) (hget_idle (by omega)) (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n)
          (fun _ => Or.inl ⟨rfl, Or.inl rfl⟩)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inl ⟨by omega, rfl⟩, hv, fun h => by omega⟩))))))))
          (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
          (fun _ _ _ h => by
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega)
      · exact row0_idle_noctrl_step game prob qs v s k₀ 73 12 hk₀ (by omega) (by omega) (by omega)
          hpy16 hgad hloc hr (by omega) (hget_idle (by omega)) (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n)
          (fun _ => Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inr ⟨rfl, by omega, by omega⟩, hv, fun h => by omega⟩))))))))
          (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
          (fun _ _ _ h => by
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega)
      · have hidle := hget_idle (by omega)
        have hc : (⟨16 + 96 * k₀ + 74, 12, evGad k₀ 11, true, true, false⟩ : NsmbLocCtrl) ∈
            nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
        have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
            (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 74) 12 s.activeEvents) ↔
              if slot = 11 then True else evGad k₀ slot ∈ s.activeEvents) := by
          intro slot hs h6 h7 h8
          simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 74) 12 11
            true hc (by omega) (by omega) (by omega) (by omega)
            (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
            s.goombas s.activeEvents slot hs h6 h7 h8
        apply row0_gad_step_common game prob qs qs v v s k₀ 74 12 hk₀ (by omega) (by omega)
          (by omega) hpy16 hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
        · dsimp only
          let evs' := syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 74) 12 s.activeEvents)
          have ho9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
          have ho10 : evGad k₀ 10 ∈ evs' ↔ evGad k₀ 10 ∈ s.activeEvents := by
            simpa [evs'] using hev_slot 10 (by omega) (by omega) (by omega) (by omega)
          refine ⟨fun hm => absurd (ho9.1 hm) hev9n, fun hm => absurd (ho10.1 hm) hev10n,
            fun _ => Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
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
        · dsimp only; right; right; right; right; right; right; right; left
          exact ⟨Or.inr ⟨rfl, by omega, by omega⟩, hv, fun h => by omega⟩
        · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
        · intro _ _ _ h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega
      · exfalso
        have hopen' := hopen
        rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen'
        have hev11 : evGad k₀ 11 ∈ s.activeEvents := by
          simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen'
        exact (hget_pre (by omega) h12).2.2.2.2.2.2.1 hev11
      · have hkpre := hget_pre (by omega) h12
        have h11n : evGad k₀ 11 ∉ s.activeEvents := hkpre.2.2.2.2.2.2.1
        have hc : (⟨16 + 96 * k₀ + 76, 12, evGad k₀ 11, false, true, false⟩ : NsmbLocCtrl) ∈
            nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
        have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
            (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 76) 12 s.activeEvents) ↔
              if slot = 11 then False else evGad k₀ slot ∈ s.activeEvents) := by
          intro slot hs h6 h7 h8
          simpa using row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 76) 12 11
            false hc (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)
            s.goombas s.activeEvents slot hs h6 h7 h8
        have h11out : evGad k₀ 11 ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 76) 12 s.activeEvents) ↔
            False := by simpa using hev_slot 11 (by omega) (by omega) (by omega) (by omega)
        have hkeep : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 → slot ≠ 11 →
            (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 76) 12 s.activeEvents) ↔
              evGad k₀ slot ∈ s.activeEvents) := by
          intro slot hs h6 h7 h8 h11
          simpa [h11] using hev_slot slot hs h6 h7 h8
        apply row0_gad_step_common game prob qs qs v v s k₀ 76 12 hk₀ (by omega) (by omega)
          (by omega) hpy16 hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
        · dsimp only
          refine ⟨fun hm => absurd ((hkeep 9 (by omega) (by omega) (by omega) (by omega)
              (by omega)).1 hm) hev9n,
            fun hm => absurd ((hkeep 10 (by omega) (by omega) (by omega) (by omega)
              (by omega)).1 hm) hev10n,
            fun hm => False.elim (h11out.1 hm),
            ?_⟩
          split_ifs <;> try (exfalso; omega)
          left; simp only [DecPreState_eq] at hkpre ⊢
          rw [hkeep 0 (by omega) (by omega) (by omega) (by omega) (by omega),
            hkeep 1 (by omega) (by omega) (by omega) (by omega) (by omega),
            hkeep 3 (by omega) (by omega) (by omega) (by omega) (by omega),
            hkeep 4 (by omega) (by omega) (by omega) (by omega) (by omega),
            hkeep 5 (by omega) (by omega) (by omega) (by omega) (by omega), h11out]
          rcases hkpre with ⟨_, _, _, hi, h0, h1, _, h1b | h2b | h3b⟩
          · rw [hpx] at h1b; omega
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, id, Or.inr (Or.inl
              ⟨by omega, h2b.2.1, h2b.2.2.1, ⟨fun _ => by omega, fun _ =>
                h2b.2.2.2.1.2 (by rw [hpx]; omega)⟩, h2b.2.2.2.2⟩)⟩
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, id, Or.inr (Or.inr
              ⟨h3b.1, h3b.2.1, ⟨fun _ => by omega, fun _ =>
                h3b.2.2.1.2 (by rw [hpx]; omega)⟩, h3b.2.2.2⟩)⟩
        · dsimp only; right; right; right; right; right; right; right; left
          exact ⟨Or.inr ⟨rfl, by omega, by omega⟩, hv, fun h => by omega⟩
        · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
        · intro _ _ _ h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega
      · have hkpre := hget_pre (by omega) h12
        have h11n : evGad k₀ 11 ∉ s.activeEvents := hkpre.2.2.2.2.2.2.1
        have h3y : evGad k₀ 3 ∈ s.activeEvents := by
          rcases hkpre.2.2.2.2.2.2.2 with h1b | h2b | h3b
          · rw [hpx] at h1b; omega
          · exact h2b.2.2.2.1.2 (by rw [hpx])
          · exact h3b.2.2.1.2 (by rw [hpx])
        have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
            (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 77) 12 s.activeEvents) ↔
              evGad k₀ slot ∈ s.activeEvents) := by
          intro slot hs h6 h7 h8
          rw [(syncZones_gad_self game prob k₀ hk₀ s.goombas _).1 slot hs h6 h7 h8]
          exact applyCtrls_gad_match_3_already game prob k₀ hk₀ s.activeEvents h3y slot hs
        apply row0_gad_step_common game prob qs qs v v s k₀ 77 12 hk₀ (by omega) (by omega)
          (by omega) hpy16 hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
        · dsimp only
          refine ⟨fun hm => absurd ((hev_slot 9 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev9n,
            fun hm => absurd ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev10n,
            fun hm => absurd ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm) h11n,
            ?_⟩
          split_ifs <;> try (exfalso; omega)
          left; simp only [DecPreState_eq] at hkpre ⊢
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega),
            hev_slot 5 (by omega) (by omega) (by omega) (by omega),
            hev_slot 11 (by omega) (by omega) (by omega) (by omega)]
          rcases hkpre with ⟨_, _, _, hi, h0, h1, _, h1b | h2b | h3b⟩
          · rw [hpx] at h1b; omega
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11n, Or.inr (Or.inl
              ⟨by omega, h2b.2.1, h2b.2.2.1, ⟨fun _ => by omega, fun _ => h3y⟩, h2b.2.2.2.2⟩)⟩
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11n, Or.inr (Or.inr
              ⟨h3b.1, h3b.2.1, ⟨fun _ => by omega, fun _ => h3y⟩, h3b.2.2.2⟩)⟩
        · dsimp only; right; right; right; right; right; right; right; left
          exact ⟨Or.inr ⟨rfl, by omega, by omega⟩, hv, fun h => by omega⟩
        · intro idx hi hf hm; exact absurd hm (hpnone idx hi hf)
        · intro _ _ _ h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rcases hbr with ⟨h12, rfl⟩ | ⟨h12, h72, h78⟩
    · by_cases h12' : s.py = 12
      · exfalso
        rw [h12', show (12 : ℕ) - 1 = 11 by omega] at hopen
        exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
          (by simp [nsmbGadTile_eq]) hopen
      · exact row0_idle_noctrl_step game prob qs v s k₀ 72 (s.py - 1) hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) (hget_idle (by omega)) (by omega) (by omega)
          (by omega) (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n)
          (fun _ => Or.inr ⟨rfl, by omega⟩)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨Or.inl ⟨by omega, rfl⟩, hv, fun h => by omega⟩))))))))
          (fun idx hi hf hm => absurd hm (hpnone idx hi hf))
          (fun _ _ _ h => by
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hdown4 | omega)
    · exfalso; rw [h12] at hopen
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
        (by simp [nsmbGadTile_eq, show ¬(gx = 8 ∨ gx = 24) by omega,
          show ¬(gx = 40 ∨ gx = 56) by omega]) hopen

private theorem row0_move_branch9 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ gx nx ny : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hgx1 : 79 ≤ gx) (hgx2 : gx ≤ 81)
    (hpx : s.px = 16 + 96 * k₀ + gx) (hpy : s.py = 12)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩)
    (hpre_or_post : (v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .decNZIn ∧
        DecPreState qs k₀ s) ∨
      (v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .decNZOut ∧ DecPostState qs k₀ s))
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
  have hgad11_3 : evGad k₀ 11 ∉ s.activeEvents ∧ evGad k₀ 3 ∉ s.activeEvents := by
    rcases hpre_or_post with ⟨_, hpre⟩ | ⟨_, hpost⟩
    · refine ⟨hpre.2.2.2.2.2.2.1, ?_⟩
      rcases hpre.2.2.2.2.2.2.2 with h1 | h2 | hb3
      · rw [hpx] at h1; omega
      · intro hm; have := h2.2.2.2.1.1 hm; omega
      · intro hm; have := hb3.2.2.1.1 hm; omega
    · exact ⟨hpost.2.2.2.2.2.2.2.2.2.2, hpost.2.2.2.2.2.2.2.2.1⟩
  have hev9n : evGad k₀ 9 ∉ s.activeEvents := by
    intro hm
    rcases hkold.2.2.2.2.2.2.2.2.2.1 hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · rw [hpx] at h; omega
    · rw [hpx] at h; omega
    · rw [hpy] at h; omega
  have hev10n : evGad k₀ 10 ∉ s.activeEvents := by
    intro hm
    rcases hkold.2.2.2.2.2.2.2.2.2.2.1 hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · rw [hpx] at h; omega
    · rw [hpx] at h; omega
    · rw [hpy] at h; omega
  have hadj' := hadj; rw [hpx, hpy] at hadj'
  simp only [playerAdj_eq, show 16 + 96 * k₀ + gx > 0 by omega, show (12 : ℕ) > 0 by omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  rcases hadj' with heq | heq | heq | heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    by_cases h81 : gx = 81
    · subst h81
      rw [show 16 + 96 * k₀ + 81 + 1 = 16 + 96 * k₀ + 82 by omega] at hopen ⊢
      have hopen' := hopen
      rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen'
      have hev8 : evGad k₀ 8 ∉ s.activeEvents := by
        simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen'
      have hcDec0 : cDecGoombas k₀ s.goombas = 0 := by
        have h8n := mt hkold.2.2.2.2.2.2.2.2.1.2 hev8
        push Not at h8n
        simp only [cDecGoombas_eq]
        rw [List.count_eq_zero.2 h8n.1, List.count_eq_zero.2 h8n.2]
      have happ := row0_applyCtrls_eq_self game prob k₀ 82 12 (by omega) (by omega) (by omega)
        s.activeEvents
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 82) 12 s.activeEvents) ↔
            evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8; rw [happ]
        exact (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 slot hs h6 h7 h8
      rcases hpre_or_post with ⟨hv, hpre⟩ | ⟨hv, hpost⟩
      · have hbr3 : evGad k₀ 4 ∉ s.activeEvents ∧ evGad k₀ 5 ∈ s.activeEvents ∧
            (evGad k₀ 3 ∈ s.activeEvents ↔ s.px ≤ 16 + 96 * k₀ + 78) ∧
            s.goombas.count (16 + 96 * k₀ + 4, 0) + cDecGoombas k₀ s.goombas <
              qs[k₀]?.getD 0 ∧
            qs[k₀]?.getD 0 ≤ s.goombas.count (16 + 96 * k₀ + 4, 0) + 2 := by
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
        let delta := q - c40
        have hc_lt : c40 < q := by
          have := hbr3.2.2.2.1; rw [hcDec0, hqg] at this; dsimp [c40] at this ⊢; omega
        have hq_le : q ≤ c40 + 2 := by
          have := hbr3.2.2.2.2; rw [hqg] at this; exact this
        have hsub : q - delta = c40 := by dsimp [delta]; omega
        have hstep_sys : SystemStep (incDecNZPZInterval 1 2 1 2) prob.system
            ⟨qs, v⟩ ⟨qs.set k₀ c40, g.port .decNZOut⟩ := by
          rw [hv, hgg, ← hsub]
          exact SystemStep.gadget hgget hqget
            (incDecNZPZInterval.decNZ (a := 1) (b := 2) q delta (by dsimp [delta]; omega)
              (by dsimp [delta]; omega) (by dsimp [delta]; omega))
        apply row0_gad_step_common game prob qs (qs.set k₀ c40) v (g.port .decNZOut) s k₀ 82 12
          hk₀ (by omega) (by omega) (by omega) (by omega)
          (lt_maxVertexBound_port prob (List.mem_of_getElem? hgget) .decNZOut)
          hgad hloc (hr.tail hstep_sys) (by omega) (by simp)
          (fun k' _ hne => by rw [List.getElem?_set_ne (by omega)])
        · dsimp only
          refine ⟨fun hm => absurd ((hev_slot 9 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev9n,
            fun hm => absurd ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev10n,
            fun hm => absurd ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hgad11_3.1, ?_⟩
          split_ifs <;> try (exfalso; omega)
          simp only [GadIdleState_eq]
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega)]
          exact ⟨hpre.2.2.2.1, hcDec0, by simp [hkl, c40], hpre.2.2.2.2.1, hpre.2.2.2.2.2.1,
            hgad11_3.2, hbr3.1⟩
        · dsimp only; right; right; right; right; right; right; right; right; right
          exact ⟨Or.inl ⟨rfl, by omega, by omega⟩, hgg ▸ rfl⟩
        · intro idx hi hf hm
          rcases hport_old idx hi hf hm with h | h | h | h
          · rw [hpy] at h; omega
          · rw [hpy] at h; omega
          · right; right; left; exact ⟨h.1, rfl, by omega, by omega⟩
          · rw [hpx] at h; omega
        · intro _ _ _ h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · apply row0_gad_step_common game prob qs qs v v s k₀ 82 12 hk₀ (by omega) (by omega)
          (by omega) (by omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
        · dsimp only
          refine ⟨fun hm => absurd ((hev_slot 9 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev9n,
            fun hm => absurd ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev10n,
            fun hm => absurd ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hgad11_3.1, ?_⟩
          split_ifs <;> try (exfalso; omega)
          simp only [GadIdleState_eq]
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega)]
          exact ⟨hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.1⟩
        · dsimp only; right; right; right; right; right; right; right; right; right
          exact ⟨Or.inl ⟨rfl, by omega, by omega⟩, hv⟩
        · intro idx hi hf hm
          rcases hport_old idx hi hf hm with h | h | h | h
          · rw [hpy] at h; omega
          · rw [hpy] at h; omega
          · right; right; left; exact ⟨h.1, rfl, by omega, by omega⟩
          · rw [hpx] at h; omega
        · intro _ _ _ h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    · rw [show 16 + 96 * k₀ + gx + 1 = 16 + 96 * k₀ + (gx + 1) by omega] at hopen ⊢
      have h80 : gx = 79 ∨ gx = 80 := by omega
      have hopen4 : gx = 80 → evGad k₀ 4 ∉ s.activeEvents := by
        intro hg80; subst hg80
        have hopen' := hopen
        rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen'
        simpa [nsmbGadTile_eq, nsmbIsSolidTile_eq] using hopen'
      have happ := row0_applyCtrls_eq_self game prob k₀ (gx + 1) 12 (by omega) (by omega) (by omega)
        s.activeEvents
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + (gx + 1)) 12
              s.activeEvents) ↔ evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8; rw [happ]
        exact (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 slot hs h6 h7 h8
      apply row0_gad_step_common game prob qs qs v v s k₀ (gx + 1) 12 hk₀ (by omega) (by omega)
        (by omega) (by omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        refine ⟨fun hm => absurd ((hev_slot 9 (by omega) (by omega) (by omega) (by omega)).1 hm)
            hev9n,
          fun hm => absurd ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm) hev10n,
          fun hm => absurd ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm)
            hgad11_3.1, ?_⟩
        split_ifs <;> try (exfalso; omega)
        rcases hpre_or_post with ⟨_, hpre⟩ | ⟨_, hpost⟩
        · left; simp only [DecPreState_eq] at hpre ⊢
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega),
            hev_slot 5 (by omega) (by omega) (by omega) (by omega),
            hev_slot 11 (by omega) (by omega) (by omega) (by omega)]
          rcases hpre with ⟨_, _, _, hi, h0, h1, h11, h1b | h2b | h3b⟩
          · rw [hpx] at h1b; omega
          · rcases h80 with rfl | rfl
            · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11, Or.inr (Or.inl
                ⟨by omega, h2b.2.1, h2b.2.2.1, ⟨fun hm => absurd hm hgad11_3.2, fun h => by omega⟩,
                  h2b.2.2.2.2⟩)⟩
            · exact absurd h2b.2.1 (hopen4 rfl)
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11, Or.inr (Or.inr
              ⟨h3b.1, h3b.2.1, ⟨fun hm => absurd hm hgad11_3.2, fun h => by omega⟩, h3b.2.2.2⟩)⟩
        · right; simp only [DecPostState_eq] at hpost ⊢
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega),
            hev_slot 11 (by omega) (by omega) (by omega) (by omega)]
          exact ⟨trivial, by omega, by omega, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2⟩
      · dsimp only; right; right; right; right; right; right; right; right; left
        refine ⟨rfl, by omega, by omega, ?_⟩
        rcases hpre_or_post with ⟨hv, hpre⟩ | ⟨hv, hpost⟩
        · left; refine ⟨hv, ?_⟩
          simp only [DecPreState_eq] at hpre ⊢
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega),
            hev_slot 5 (by omega) (by omega) (by omega) (by omega),
            hev_slot 11 (by omega) (by omega) (by omega) (by omega)]
          rcases hpre with ⟨_, _, _, hi, h0, h1, h11, h1b | h2b | h3b⟩
          · rw [hpx] at h1b; omega
          · rcases h80 with rfl | rfl
            · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11, Or.inr (Or.inl
                ⟨by omega, h2b.2.1, h2b.2.2.1, ⟨fun hm => absurd hm hgad11_3.2, fun h => by omega⟩,
                  h2b.2.2.2.2⟩)⟩
            · exact absurd h2b.2.1 (hopen4 rfl)
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11, Or.inr (Or.inr
              ⟨h3b.1, h3b.2.1, ⟨fun hm => absurd hm hgad11_3.2, fun h => by omega⟩, h3b.2.2.2⟩)⟩
        · right; refine ⟨hv, ?_⟩
          simp only [DecPostState_eq] at hpost ⊢
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega),
            hev_slot 11 (by omega) (by omega) (by omega) (by omega)]
          exact ⟨trivial, by omega, by omega, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2⟩
      · intro idx hi hf hm
        rcases hport_old idx hi hf hm with h | h | h | h
        · rw [hpy] at h; omega
        · rw [hpy] at h; omega
        · right; right; left; exact ⟨h.1, rfl, by omega, by omega⟩
        · rw [hpx] at h; omega
      · intro _ _ _ h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exfalso
    exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
      (by simp [nsmbGadTile_eq, show ¬(gx = 8 ∨ gx = 24) by omega,
        show ¬(gx = 40 ∨ gx = 56) by omega, show ¬(gx = 72 ∨ gx = 88) by omega]) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    by_cases h79 : gx = 79
    · subst h79
      exfalso
      rw [show 16 + 96 * k₀ + 79 - 1 = 16 + 96 * k₀ + 78 by omega] at hopen
      rw [row0_blocking_gad game prob s.activeEvents hk₀ (by omega) (by omega)] at hopen
      simp [nsmbGadTile_eq, nsmbIsSolidTile_eq, hgad11_3.2] at hopen
    · rw [show 16 + 96 * k₀ + gx - 1 = 16 + 96 * k₀ + (gx - 1) by omega] at hopen ⊢
      have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + (gx - 1)) 12
              s.activeEvents) ↔
            if gx - 1 = 79 ∧ slot = 3 then False else evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hs h6 h7 h8
        by_cases hg80 : gx = 80
        · subst hg80
          have hc : (⟨16 + 96 * k₀ + 79, 12, evGad k₀ 3, false, true, false⟩ : NsmbLocCtrl) ∈
              nsmbGadLocCtrls k₀ := by simp [nsmbGadLocCtrls_eq]
          rw [row0_simple_ctrl_mem game prob k₀ hk₀ (16 + 96 * k₀ + 79) 12 3 false hc (by omega)
            (by omega) (by omega) (by omega) (Or.inr rfl) s.goombas s.activeEvents slot hs h6 h7 h8]
          by_cases hs3 : slot = 3 <;> simp [hs3]
        · have happ := row0_applyCtrls_eq_self game prob k₀ (gx - 1) 12 (by omega) (by omega)
            (by omega) s.activeEvents
          rw [happ,
            (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 slot hs h6 h7 h8]
          simp [show gx - 1 ≠ 79 by omega]
      have hev3_out : evGad k₀ 3 ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + (gx - 1)) 12
              s.activeEvents) ↔ False := by
        have := hev_slot 3 (by omega) (by omega) (by omega) (by omega)
        by_cases hg80 : gx = 80 <;> simp_all [hgad11_3.2]
      have hkeep_eq : ∀ slot ∈ [0, 1, 4, 5, 9, 10, 11],
          (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
            (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + (gx - 1)) 12
              s.activeEvents) ↔ evGad k₀ slot ∈ s.activeEvents) := by
        intro slot hsl
        have hs12 : slot < 12 ∧ slot ≠ 6 ∧ slot ≠ 7 ∧ slot ≠ 8 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
          rcases hsl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hne3 : slot ≠ 3 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
          rcases hsl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        simpa [hne3] using hev_slot slot hs12.1 hs12.2.1 hs12.2.2.1 hs12.2.2.2
      apply row0_gad_step_common game prob qs qs v v s k₀ (gx - 1) 12 hk₀ (by omega) (by omega)
        (by omega) (by omega) hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
      · dsimp only
        refine ⟨fun hm => absurd ((hkeep_eq 9 (by simp)).1 hm) hev9n,
          fun hm => absurd ((hkeep_eq 10 (by simp)).1 hm) hev10n,
          fun hm => absurd ((hkeep_eq 11 (by simp)).1 hm) hgad11_3.1, ?_⟩
        split_ifs <;> try (exfalso; omega)
        rcases hpre_or_post with ⟨_, hpre⟩ | ⟨_, hpost⟩
        · left; simp only [DecPreState_eq] at hpre ⊢
          rw [hev3_out, hkeep_eq 0 (by simp), hkeep_eq 1 (by simp), hkeep_eq 4 (by simp),
            hkeep_eq 5 (by simp), hkeep_eq 11 (by simp)]
          rcases hpre with ⟨_, _, _, hi, h0, h1, h11, h1b | h2b | h3b⟩
          · rw [hpx] at h1b; omega
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11, Or.inr (Or.inl
              ⟨by omega, h2b.2.1, h2b.2.2.1, by simp [show ¬(16 + 96 * k₀ + (gx - 1) ≤
                16 + 96 * k₀ + 78) by omega], h2b.2.2.2.2⟩)⟩
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11, Or.inr (Or.inr
              ⟨h3b.1, h3b.2.1, by simp [show ¬(16 + 96 * k₀ + (gx - 1) ≤
                16 + 96 * k₀ + 78) by omega], h3b.2.2.2⟩)⟩
        · right; simp only [DecPostState_eq] at hpost ⊢
          rw [hev3_out, hkeep_eq 0 (by simp), hkeep_eq 1 (by simp), hkeep_eq 4 (by simp),
            hkeep_eq 11 (by simp)]
          exact ⟨trivial, by omega, by omega, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1, id, hpost.2.2.2.2.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.2.2.2.2⟩
      · dsimp only; right; right; right; right; right; right; right; right; left
        refine ⟨rfl, by omega, by omega, ?_⟩
        rcases hpre_or_post with ⟨hv, hpre⟩ | ⟨hv, hpost⟩
        · left; refine ⟨hv, ?_⟩
          simp only [DecPreState_eq] at hpre ⊢
          rw [hev3_out, hkeep_eq 0 (by simp), hkeep_eq 1 (by simp), hkeep_eq 4 (by simp),
            hkeep_eq 5 (by simp), hkeep_eq 11 (by simp)]
          rcases hpre with ⟨_, _, _, hi, h0, h1, h11, h1b | h2b | h3b⟩
          · rw [hpx] at h1b; omega
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11, Or.inr (Or.inl
              ⟨by omega, h2b.2.1, h2b.2.2.1, by simp [show ¬(16 + 96 * k₀ + (gx - 1) ≤
                16 + 96 * k₀ + 78) by omega], h2b.2.2.2.2⟩)⟩
          · exact ⟨trivial, by omega, by omega, hi, h0, h1, h11, Or.inr (Or.inr
              ⟨h3b.1, h3b.2.1, by simp [show ¬(16 + 96 * k₀ + (gx - 1) ≤
                16 + 96 * k₀ + 78) by omega], h3b.2.2.2⟩)⟩
        · right; refine ⟨hv, ?_⟩
          simp only [DecPostState_eq] at hpost ⊢
          rw [hev3_out, hkeep_eq 0 (by simp), hkeep_eq 1 (by simp), hkeep_eq 4 (by simp),
            hkeep_eq 11 (by simp)]
          exact ⟨trivial, by omega, by omega, hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.1, id, hpost.2.2.2.2.2.2.2.2.2.1,
            hpost.2.2.2.2.2.2.2.2.2.2⟩
      · intro idx hi hf hm
        rcases hport_old idx hi hf hm with h | h | h | h
        · rw [hpy] at h; omega
        · rw [hpy] at h; omega
        · right; right; left; exact ⟨h.1, rfl, by omega, by omega⟩
        · rw [hpx] at h; omega
      · intro _ _ _ h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exfalso
    exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
      (by simp [nsmbGadTile_eq, show ¬(gx = 8 ∨ gx = 24) by omega,
        show ¬(gx = 40 ∨ gx = 56) by omega]) hopen

private theorem row0_move_branch10 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (k₀ gx nx ny : ℕ)
    (hk₀ : k₀ < prob.system.gadgets.length) (hpx : s.px = 16 + 96 * k₀ + gx)
    (hpy16 : s.py < 16) (hbr : (s.py = 12 ∧ 82 ≤ gx ∧ gx ≤ 88) ∨ (12 < s.py ∧ gx = 88))
    (hv : v = (prob.system.gadgets[k₀]?.getD ⟨0, fun _ => 0⟩).port .decNZOut)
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
    rcases hkold.2.2.2.2.2.2.2.2.2.1 hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · omega
  have hev10n : evGad k₀ 10 ∉ s.activeEvents := by
    intro hm
    rcases hkold.2.2.2.2.2.2.2.2.2.2.1 hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · omega
  have hev11n : evGad k₀ 11 ∉ s.activeEvents := by
    intro hm
    rcases hkold.2.2.2.2.2.2.2.2.2.2.2.1 hm with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [hpx] at h; rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · omega
  have hpkeep : ∀ g' y', ((y' = 12 ∧ 81 ≤ g' ∧ g' ≤ 88) ∨ (12 < y' ∧ g' = 88)) →
      ∀ idx < 6, nsmbIdxIsDown idx = false → evPortOW prob k₀ idx ∈ s.activeEvents →
      (idx = 1 ∧ y' = 4 ∧ 14 ≤ g' ∧ g' ≤ 24) ∨
      (idx = 3 ∧ y' = 8 ∧ 44 ≤ g' ∧ g' ≤ 56) ∨
      (idx = 5 ∧ y' = 12 ∧ 79 ≤ g' ∧ g' ≤ 88) ∨
      16 + 96 * k₀ + g' = 16 * (1 + 6 * k₀ + idx) + 8 := by
    intro g' y' hgy idx hi hf hm
    rcases hport_old idx hi hf hm with h | h | h | h <;> rw [hpx] at h
    · rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases hgy with ⟨rfl, _, _⟩ | ⟨_, rfl⟩
      · right; right; left; exact ⟨h.1, rfl, by omega, by omega⟩
      · right; right; right; rw [h.1]; omega
    · have hi5 : idx = 5 := by rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      subst hi5
      rcases hgy with ⟨rfl, _, _⟩ | ⟨_, rfl⟩
      · right; right; left; exact ⟨rfl, rfl, by omega, by omega⟩
      · right; right; right; omega
  have hadj' := hadj; rw [hpx] at hadj'
  simp only [playerAdj_eq, show 16 + 96 * k₀ + gx > 0 by omega,
    show s.py > 0 by rcases hbr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega,
    ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hadj'
  rcases hadj' with heq | heq | heq | heq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + gx + 1 = 16 + 96 * k₀ + (gx + 1) by omega] at hopen ⊢
    rcases hbr with ⟨h12, h82, h88⟩ | ⟨h12, rfl⟩
    · by_cases hg88 : gx = 88
      · exfalso; subst hg88
        exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
          (by simp [nsmbGadTile_eq, h12]) hopen
      · rw [h12] at hopen ⊢
        exact row0_idle_noctrl_step game prob qs v s k₀ (gx + 1) 12 hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Or.inl ⟨rfl, by omega, by omega⟩, hv⟩)))))))))
          (hpkeep (gx + 1) 12 (Or.inl ⟨rfl, by omega, by omega⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    · exfalso
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
        (by simp [nsmbGadTile_eq]) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rcases hbr with ⟨h12, h82, h88⟩ | ⟨h12, rfl⟩
    · by_cases hg88 : gx = 88
      · subst hg88; rw [h12] at hopen ⊢
        exact row0_idle_noctrl_step game prob qs v s k₀ 88 13 hk₀ (by omega) (by omega) (by omega)
          hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Or.inr ⟨by omega, rfl⟩, hv⟩)))))))))
          (hpkeep 88 13 (Or.inr ⟨by omega, rfl⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
      · exfalso; rw [h12] at hopen
        exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
          (by simp [nsmbGadTile_eq, show ¬(gx = 8 ∨ gx = 24) by omega,
            show ¬(gx = 40 ∨ gx = 56) by omega, show ¬(gx = 72 ∨ gx = 88) by omega]) hopen
    · by_cases h15 : s.py = 15
      · rw [h15, show (15 : ℕ) + 1 = 16 by omega]
        simpa [← hpx] using
          row0_move_8_up16 game prob qs v s k₀ 5 88 hk₀ (by omega) rfl hpx h15 hv hgad hloc hr
      · exact row0_idle_noctrl_step game prob qs v s k₀ 88 (s.py + 1) hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Or.inr ⟨by omega, rfl⟩, hv⟩)))))))))
          (hpkeep 88 (s.py + 1) (Or.inr ⟨by omega, rfl⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [show 16 + 96 * k₀ + gx - 1 = 16 + 96 * k₀ + (gx - 1) by omega] at hopen ⊢
    rcases hbr with ⟨h12, h82, h88⟩ | ⟨h12, rfl⟩
    · by_cases hg82 : gx = 82
      · subst hg82; rw [h12] at hopen ⊢
        have happ := row0_applyCtrls_eq_self game prob k₀ 81 12 (by omega) (by omega) (by omega)
          s.activeEvents
        have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
            (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 81) 12 s.activeEvents) ↔
              evGad k₀ slot ∈ s.activeEvents) := by
          intro slot hs h6 h7 h8; rw [happ]
          exact (syncZones_gad_self game prob k₀ hk₀ s.goombas s.activeEvents).1 slot hs h6 h7 h8
        have hpost' : DecPostState qs k₀ (NsmbState.mk (16 + 96 * k₀ + 81) 12 s.goombas
            (syncZones (compileToNsmb game prob).zones s.goombas
              (applyCtrls (compileToNsmb game prob) true (16 + 96 * k₀ + 81) 12
                s.activeEvents))) := by
          simp only [DecPostState_eq]
          rw [hev_slot 0 (by omega) (by omega) (by omega) (by omega),
            hev_slot 1 (by omega) (by omega) (by omega) (by omega),
            hev_slot 3 (by omega) (by omega) (by omega) (by omega),
            hev_slot 4 (by omega) (by omega) (by omega) (by omega),
            hev_slot 11 (by omega) (by omega) (by omega) (by omega)]
          exact ⟨trivial, by omega, by omega, hidle.1, hidle.2.1, hidle.2.2.1, hidle.2.2.2.1,
            hidle.2.2.2.2.1, hidle.2.2.2.2.2.1, hidle.2.2.2.2.2.2, hev11n⟩
        apply row0_gad_step_common game prob qs qs v v s k₀ 81 12 hk₀ (by omega) (by omega)
          (by omega) hpy16 hloc.1 hgad hloc hr (by omega) rfl (fun _ _ _ => rfl)
        · dsimp only
          refine ⟨fun hm => absurd ((hev_slot 9 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev9n,
            fun hm => absurd ((hev_slot 10 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev10n,
            fun hm => absurd ((hev_slot 11 (by omega) (by omega) (by omega) (by omega)).1 hm)
              hev11n,
            ?_⟩
          split_ifs <;> try (exfalso; omega)
          exact Or.inr hpost'
        · dsimp only; right; right; right; right; right; right; right; right; left
          exact ⟨rfl, by omega, by omega, Or.inr ⟨hv, hpost'⟩⟩
        · exact hpkeep 81 12 (Or.inl ⟨rfl, by omega, by omega⟩)
        · intro _ _ _ h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · rw [h12] at hopen ⊢
        exact row0_idle_noctrl_step game prob qs v s k₀ (gx - 1) 12 hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Or.inl ⟨rfl, by omega, by omega⟩, hv⟩)))))))))
          (hpkeep (gx - 1) 12 (Or.inl ⟨rfl, by omega, by omega⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
    · exfalso
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) hpy16
        (by simp [nsmbGadTile_eq, show s.py ≠ 0 by omega, show s.py ≠ 1 by omega,
          show s.py ≠ 12 by omega]) hopen
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rcases hbr with ⟨h12, h82, h88⟩ | ⟨h12, rfl⟩
    · exfalso
      rw [h12, show (12 : ℕ) - 1 = 11 by omega] at hopen
      exact row0_blocking_solid_absurd game prob s.activeEvents hk₀ (by omega) (by omega)
        (by simp [nsmbGadTile_eq, show ¬(gx = 8 ∨ gx = 24) by omega,
          show ¬(gx = 40 ∨ gx = 56) by omega]) hopen
    · by_cases h13 : s.py = 13
      · rw [h13, show (13 : ℕ) - 1 = 12 by omega]
        exact row0_idle_noctrl_step game prob qs v s k₀ 88 12 hk₀ (by omega) (by omega) (by omega)
          hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Or.inl ⟨rfl, by omega, by omega⟩, hv⟩)))))))))
          (hpkeep 88 12 (Or.inl ⟨rfl, by omega, by omega⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
      · exact row0_idle_noctrl_step game prob qs v s k₀ 88 (s.py - 1) hk₀ (by omega) (by omega)
          (by omega) hpy16 hgad hloc hr (by omega) hidle (by omega) (by omega) (by omega)
          (fun hm => absurd hm hev9n) (fun hm => absurd hm hev10n) (fun hm => absurd hm hev11n)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨Or.inr ⟨by omega, rfl⟩, hv⟩)))))))))
          (hpkeep 88 (s.py - 1) (Or.inr ⟨by omega, rfl⟩))
          (fun _ _ _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)

theorem nsmbSoundInv_player_row0 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (s : NsmbState) (hpy : s.py < 16) (nx ny : ℕ)
    (hadj : (nx, ny) ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (hinv : NsmbSoundInv prob s) :
    let evs' := syncZones (compileToNsmb game prob).zones s.goombas
      (applyCtrls (compileToNsmb game prob) true nx ny s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk nx ny s.goombas evs') := by
  rcases hinv with ⟨qs, v, hr, hgad, hloc⟩
  have hloc' := hloc.2.2.2.2.2
  simp only [hpy, ↓reduceIte] at hloc'
  rcases hloc' with ⟨hc1, hc2, hbrs⟩
  let k₀ := (s.px / 16 - 1) / 6
  let gx := s.px - (16 + 96 * k₀)
  have hk₀ : k₀ < prob.system.gadgets.length := by dsimp [k₀]; omega
  have hpx : s.px = 16 + 96 * k₀ + gx := by dsimp [k₀, gx]; omega
  have hport_old : ∀ idx < 6, nsmbIdxIsDown idx = false →
      evPortOW prob k₀ idx ∈ s.activeEvents →
      (idx = 1 ∧ s.py = 4 ∧ 16 + 96 * k₀ + 14 ≤ s.px ∧ s.px ≤ 16 + 96 * k₀ + 24) ∨
      (idx = 3 ∧ s.py = 8 ∧ 16 + 96 * k₀ + 44 ≤ s.px ∧ s.px ≤ 16 + 96 * k₀ + 56) ∨
      (idx = 5 ∧ s.py = 12 ∧ 16 + 96 * k₀ + 79 ≤ s.px ∧ s.px ≤ 16 + 96 * k₀ + 88) ∨
      s.px = 16 * (1 + 6 * k₀ + idx) + 8 := by
    intro idx hi hf hm
    rcases (hloc.2.2.2.2.1 k₀ hk₀ idx hi).2 hf hm with ⟨_, h⟩ | ⟨hge, _⟩
    · exact h
    · omega
  rcases hbrs with ⟨⟨rgx, h4⟩, hv⟩ | ⟨h4, h9, h13, hv, h10⟩ | ⟨h4, h14, h16, h3⟩ |
      ⟨hbr, hv⟩ | ⟨h8, rgx, hv⟩ | ⟨h8, h41, h43, hv, hq0, h43e⟩ | ⟨hbr, hv⟩ |
      ⟨hbr, hv, h75⟩ | ⟨h12, h79, h81, h9⟩ | ⟨hbr, hv⟩
  · have hpx8 : s.px = 16 + 96 * k₀ + 8 := by rw [hpx]; exact congrArg (16 + 96 * k₀ + ·) rgx
    exact row0_move_branch1 game prob qs v s k₀ nx ny hk₀ h4 hpy hpx8 hv hadj hopen hgad hloc hr
      hport_old
  · exact row0_move_branch2 game prob qs v s k₀ gx nx ny hk₀ h9 h13 hpx h4 hv h10 hadj hopen hgad
      hloc hr hport_old
  · exact row0_move_inc_branch3 game prob qs v s k₀ gx nx ny hk₀ h14 h16 hpx h4 hadj hopen hgad
      hloc hr h3 hport_old
  · exact row0_move_branch4 game prob qs v s k₀ gx nx ny hk₀ hpx hpy hbr hv hadj hopen hgad hloc
      hr hport_old
  · have hpx40 : s.px = 16 + 96 * k₀ + 40 := by rw [hpx]; exact congrArg (16 + 96 * k₀ + ·) rgx
    exact row0_move_branch5 game prob qs v s k₀ nx ny hk₀ h8 hpy hpx40 hv hadj hopen hgad hloc hr
      hport_old
  · exact row0_move_branch6 game prob qs v s k₀ gx nx ny hk₀ h41 h43 hpx h8 hv hq0 h43e hadj hopen
      hgad hloc hr hport_old
  · exact row0_move_branch7 game prob qs v s k₀ gx nx ny hk₀ hpx hpy hbr hv hadj hopen hgad hloc
      hr hport_old
  · exact row0_move_branch8 game prob qs v s k₀ gx nx ny hk₀ hpx hpy hbr hv h75 hadj hopen hgad
      hloc hr hport_old
  · exact row0_move_branch9 game prob qs v s k₀ gx nx ny hk₀ h79 h81 hpx h12 hadj hopen hgad hloc
      hr h9 hport_old
  · exact row0_move_branch10 game prob qs v s k₀ gx nx ny hk₀ hpx hpy hbr hv hadj hopen hgad hloc
      hr hport_old

end NsmbSoundnessPlayerRow0End

end Papers.arxiv_2405_10546
