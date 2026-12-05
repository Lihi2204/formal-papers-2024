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

public import Papers.arxiv_2405_10546.NSMBSoundnessEnemyBase

/-!
# NSMB Soundness Enemy Step Preservation (Section 3, Theorem 3.1)

This module proves Goomba step preservation for the remaining moves `(4,1)->(3,1)`,
`(4,1)->(4,0)`, `(4,0)->(5,0)`, `(5,0)<->(6,0)`, `(5,0)->(4,0)`, `(6,0)->(7,0)` and
combines them into `nsmbSoundInv_enemy`.
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbSoundnessEnemy

private theorem nsmbSoundInv_enemy_41_31 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (i k₀ : ℕ) (hk₀ : k₀ < prob.system.gadgets.length)
    (hi : i < s.goombas.length) (hget : s.goombas[i] = (16 + 96 * k₀ + 4, 1))
    (hocc : (16 + 96 * k₀ + 3, 1) ∉ s.goombas)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩) :
    let gs' := s.goombas.set i (16 + 96 * k₀ + 3, 1)
    let evs' := syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 3) 1 s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs') := by
  have hkold := hgad.2.2 k₀ hk₀
  have happ : applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 3) 1 s.activeEvents =
      s.activeEvents :=
    enemy_applyCtrls_eq_self game prob k₀ 3 1 (by omega) (by omega) (Or.inl (by omega)) _
  let gs' := s.goombas.set i (16 + 96 * k₀ + 3, 1)
  have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones gs'
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 3) 1 s.activeEvents) ↔
        evGad k₀ slot ∈ s.activeEvents) := by
    intro slot hs h6 h7 h8; rw [happ]
    exact (syncZones_gad_self game prob k₀ hk₀ gs' s.activeEvents).1 slot hs h6 h7 h8
  have h41_pos : 0 < s.goombas.count (16 + 96 * k₀ + 4, 1) :=
    List.count_pos_iff.2 (hget ▸ List.getElem_mem hi)
  have h31_0 : s.goombas.count (16 + 96 * k₀ + 3, 1) = 0 := List.count_eq_zero.2 hocc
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
    rw [count_set_add_one s.goombas i _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)]
    omega
  have hcnt41 : gs'.count (16 + 96 * k₀ + 4, 1) ≤ 1 := by
    rw [count_set_sub_one s.goombas i _ _ hi hget (by intro h; have := (Prod.mk.inj h).1; omega)]
    have := hkold.2.2.2.1; omega
  have hcInc_eq : cIncGoombas k₀ gs' = cIncGoombas k₀ s.goombas := by
    simp only [cIncGoombas_eq]
    rw [hne_x1 2 (by omega) (by omega),
      count_set_add_one s.goombas i _ hi
        (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega),
      count_set_sub_one s.goombas i _ _ hi hget (by intro h; have := (Prod.mk.inj h).1; omega)]
    omega
  have hcDec_eq : cDecGoombas k₀ gs' = cDecGoombas k₀ s.goombas := by
    simp only [cDecGoombas_eq]; rw [hne_y 5, hne_y 6]
  have hcInc_pos : 0 < cIncGoombas k₀ s.goombas := by simp only [cIncGoombas_eq]; omega
  have hkeep9 := hev_slot 9 (by omega) (by omega) (by omega) (by omega)
  refine enemy_set_step_inc_mode game prob qs v s i k₀ 4 3 1 hk₀ hi ⟨1, hget⟩ (by omega) (by omega)
    (by omega) (Or.inr (Or.inr (Or.inl rfl))) hgad hloc hr
    (by rw [hne_x1 1 (by omega) (by omega)]; exact hkold.1)
    (by rw [hne_x1 2 (by omega) (by omega)]; exact hkold.2.1) hcnt31 hcnt41
    (by rw [hne_y 5]; exact hkold.2.2.2.2.1) (by rw [hne_y 6]; exact hkold.2.2.2.2.2.1)
    hkeep9 (hev_slot 10 (by omega) (by omega) (by omega) (by omega))
    (hev_slot 11 (by omega) (by omega) (by omega) (by omega))
    ⟨fun hpre => ?_, fun hpost => absurd hpost.2.2.2.1 (by omega)⟩
    (fun h => absurd h.2.2.2.1 (by omega)) (fun h => absurd h.2.2.2.1 (by omega))
    (fun h => absurd h.1 (by omega))
  simp only [IncPreState_eq] at hpre ⊢
  rw [hcDec_eq, hcInc_eq, hne_y 4,
    hev_slot 0 (by omega) (by omega) (by omega) (by omega),
    hev_slot 1 (by omega) (by omega) (by omega) (by omega),
    hev_slot 2 (by omega) (by omega) (by omega) (by omega),
    hev_slot 3 (by omega) (by omega) (by omega) (by omega),
    hev_slot 4 (by omega) (by omega) (by omega) (by omega), hkeep9]
  rcases hpre with ⟨hy, hx1, hx2, hd, h3, h4, h9, hbr⟩
  refine ⟨hy, hx1, hx2, hd, h3, h4, h9, ?_⟩
  rcases hbr with ⟨_, _, _, hc0, _⟩ | ⟨_, _, _, _, h41_0', _⟩ | hhi
  · omega
  · omega
  · right; right; exact hhi

private theorem nsmbSoundInv_enemy_41_40 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (i k₀ : ℕ) (hk₀ : k₀ < prob.system.gadgets.length)
    (hi : i < s.goombas.length) (hget : s.goombas[i] = (16 + 96 * k₀ + 4, 1))
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩) :
    let gs' := s.goombas.set i (16 + 96 * k₀ + 4, 0)
    let evs' := syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 4) 0 s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs') := by
  have hkold := hgad.2.2 k₀ hk₀
  have happ : applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 4) 0 s.activeEvents =
      s.activeEvents :=
    enemy_applyCtrls_eq_self game prob k₀ 4 0 (by omega) (by omega) (Or.inr (by omega)) _
  let gs' := s.goombas.set i (16 + 96 * k₀ + 4, 0)
  have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones gs'
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 4) 0 s.activeEvents) ↔
        evGad k₀ slot ∈ s.activeEvents) := by
    intro slot hs h6 h7 h8; rw [happ]
    exact (syncZones_gad_self game prob k₀ hk₀ gs' s.activeEvents).1 slot hs h6 h7 h8
  have h41_pos : 0 < s.goombas.count (16 + 96 * k₀ + 4, 1) :=
    List.count_pos_iff.2 (hget ▸ List.getElem_mem hi)
  have hne_x : ∀ x' y', x' ≠ 4 →
      gs'.count (16 + 96 * k₀ + x', y') = s.goombas.count (16 + 96 * k₀ + x', y') :=
    fun x' y' hne => count_set_eq_of_ne s.goombas i _ _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)
      (by intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt41 : gs'.count (16 + 96 * k₀ + 4, 1) = s.goombas.count (16 + 96 * k₀ + 4, 1) - 1 :=
    count_set_sub_one s.goombas i _ _ hi hget (by intro h; have := (Prod.mk.inj h).2; omega)
  have hcnt40 : gs'.count (16 + 96 * k₀ + 4, 0) = s.goombas.count (16 + 96 * k₀ + 4, 0) + 1 := by
    rw [count_set s.goombas i hi, hget]
    simp only [show (16 + 96 * k₀ + 4, 1) ≠ (16 + 96 * k₀ + 4, 0) by
      intro h; have := (Prod.mk.inj h).2; omega, ↓reduceIte, Nat.sub_zero]
  have hcInc_eq : cIncGoombas k₀ gs' + 1 = cIncGoombas k₀ s.goombas := by
    simp only [cIncGoombas_eq]
    rw [hne_x 2 1 (by omega), hne_x 3 1 (by omega), hcnt41]; omega
  have hcDec_eq : cDecGoombas k₀ gs' = cDecGoombas k₀ s.goombas := by
    simp only [cDecGoombas_eq]; rw [hne_x 5 0 (by omega), hne_x 6 0 (by omega)]
  have hcInc_pos : 0 < cIncGoombas k₀ s.goombas := by simp only [cIncGoombas_eq]; omega
  have hkeep9 := hev_slot 9 (by omega) (by omega) (by omega) (by omega)
  refine enemy_set_step_inc_mode game prob qs v s i k₀ 4 4 0 hk₀ hi ⟨1, hget⟩ (by omega) (by omega)
    (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hgad hloc hr
    (by rw [hne_x 1 1 (by omega)]; exact hkold.1)
    (by rw [hne_x 2 1 (by omega)]; exact hkold.2.1)
    (by rw [hne_x 3 1 (by omega)]; exact hkold.2.2.1)
    (by change gs'.count _ ≤ 1; rw [hcnt41]; have := hkold.2.2.2.1; omega)
    (by rw [hne_x 5 0 (by omega)]; exact hkold.2.2.2.2.1)
    (by rw [hne_x 6 0 (by omega)]; exact hkold.2.2.2.2.2.1)
    hkeep9 (hev_slot 10 (by omega) (by omega) (by omega) (by omega))
    (hev_slot 11 (by omega) (by omega) (by omega) (by omega))
    ⟨fun hpre => ?_, fun hpost => absurd hpost.2.2.2.1 (by omega)⟩
    (fun h => absurd h.2.2.2.1 (by omega)) (fun h => absurd h.2.2.2.1 (by omega))
    (fun h => absurd h.1 (by omega))
  simp only [IncPreState_eq] at hpre ⊢
  rw [hcDec_eq, hcnt40,
    hev_slot 0 (by omega) (by omega) (by omega) (by omega),
    hev_slot 1 (by omega) (by omega) (by omega) (by omega),
    hev_slot 2 (by omega) (by omega) (by omega) (by omega),
    hev_slot 3 (by omega) (by omega) (by omega) (by omega),
    hev_slot 4 (by omega) (by omega) (by omega) (by omega), hkeep9]
  rcases hpre with ⟨hy, hx1, hx2, hd, h3, h4, h9, hbr⟩
  refine ⟨hy, hx1, hx2, hd, h3, h4, h9, ?_⟩
  rcases hbr with ⟨_, _, _, hc0, _⟩ | ⟨_, _, _, _, h41_0', _⟩ |
      ⟨hno1, h2in, h0iff, hqle, hc1, hc2⟩
  · omega
  · omega
  · right; right; dsimp only [gs'] at hcInc_eq
    refine ⟨hno1, h2in, h0iff, by omega, by omega, by omega⟩

private theorem nsmbSoundInv_enemy_40_50 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (i k₀ : ℕ) (hk₀ : k₀ < prob.system.gadgets.length)
    (hi : i < s.goombas.length) (hget : s.goombas[i] = (16 + 96 * k₀ + 4, 0))
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
      (16 + 96 * k₀ + 5, 0) = false)
    (hocc : (16 + 96 * k₀ + 5, 0) ∉ s.goombas)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩) :
    let gs' := s.goombas.set i (16 + 96 * k₀ + 5, 0)
    let evs' := syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 5) 0 s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs') := by
  have hev4 : evGad k₀ 4 ∈ s.activeEvents :=
    gad_tile_blocking_50 game prob s.activeEvents k₀ hk₀ hopen
  have hkold := hgad.2.2 k₀ hk₀
  have happ : applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 5) 0 s.activeEvents =
      s.activeEvents :=
    enemy_applyCtrls_eq_self game prob k₀ 5 0 (by omega) (by omega) (Or.inl (by omega)) _
  let gs' := s.goombas.set i (16 + 96 * k₀ + 5, 0)
  have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones gs'
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 5) 0 s.activeEvents) ↔
        evGad k₀ slot ∈ s.activeEvents) := by
    intro slot hs h6 h7 h8; rw [happ]
    exact (syncZones_gad_self game prob k₀ hk₀ gs' s.activeEvents).1 slot hs h6 h7 h8
  have h40_pos : 0 < s.goombas.count (16 + 96 * k₀ + 4, 0) :=
    List.count_pos_iff.2 (hget ▸ List.getElem_mem hi)
  have h50_0 : s.goombas.count (16 + 96 * k₀ + 5, 0) = 0 := List.count_eq_zero.2 hocc
  have hne_y1 : ∀ x', gs'.count (16 + 96 * k₀ + x', 1) = s.goombas.count (16 + 96 * k₀ + x', 1) :=
    fun x' => count_set_eq_of_ne s.goombas i _ _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).2; omega)
      (by intro h; have := (Prod.mk.inj h).2; omega)
  have hcnt40 : gs'.count (16 + 96 * k₀ + 4, 0) = s.goombas.count (16 + 96 * k₀ + 4, 0) - 1 :=
    count_set_sub_one s.goombas i _ _ hi hget (by intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt50 : gs'.count (16 + 96 * k₀ + 5, 0) ≤ 1 := by
    rw [count_set_add_one s.goombas i _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)]
    omega
  have hcnt60 : gs'.count (16 + 96 * k₀ + 6, 0) = s.goombas.count (16 + 96 * k₀ + 6, 0) :=
    count_set_eq_of_ne s.goombas i _ _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)
      (by intro h; have := (Prod.mk.inj h).1; omega)
  have hcInc_eq : cIncGoombas k₀ gs' = cIncGoombas k₀ s.goombas := by
    simp only [cIncGoombas_eq]; rw [hne_y1 2, hne_y1 3, hne_y1 4]
  have hcDec_eq : cDecGoombas k₀ gs' = cDecGoombas k₀ s.goombas + 1 := by
    simp only [cDecGoombas_eq]
    rw [count_set_add_one s.goombas i _ hi
        (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega), hcnt60]
    omega
  have hkeep11 := hev_slot 11 (by omega) (by omega) (by omega) (by omega)
  refine enemy_set_step_dec_mode game prob qs v s i k₀ 4 5 0 hk₀ hi ⟨0, hget⟩ (by omega) (by omega)
    (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hgad hloc hr
    (by rw [hne_y1 1]; exact hkold.1) (by rw [hne_y1 2]; exact hkold.2.1)
    (by rw [hne_y1 3]; exact hkold.2.2.1) (by rw [hne_y1 4]; exact hkold.2.2.2.1)
    hcnt50 (by rw [hcnt60]; exact hkold.2.2.2.2.2.1)
    (hev_slot 9 (by omega) (by omega) (by omega) (by omega))
    (hev_slot 10 (by omega) (by omega) (by omega) (by omega)) hkeep11
    ⟨fun hpre => ?_, fun hpost => absurd hev4 hpost.2.2.2.2.2.2.2.2.2.1⟩
    (fun h => absurd hev4 h.2.2.2.2.2.1) (fun h => absurd hev4 h.2.2.2.2.2.2.2.2.2.1)
    (fun h => absurd hev4 h.2.2.2.2.2.2)
  simp only [DecPreState_eq] at hpre ⊢
  have hs5 := fun s (hs : s ≤ 5) => hev_slot s (by omega) (by omega) (by omega) (by omega)
  rw [hcInc_eq, hcDec_eq, hcnt40,
    hs5 0 (by omega), hs5 1 (by omega), hs5 3 (by omega), hs5 4 (by omega), hs5 5 (by omega),
    hkeep11]
  rcases hpre with ⟨hy, hx1, hx2, hi0, h0, h1, h11, hbr⟩
  refine ⟨hy, hx1, hx2, hi0, h0, h1, h11, ?_⟩
  rcases hbr with ⟨_, _, hno4, _⟩ | ⟨hxle, h4in, hno5, h3iff, hsum⟩ | ⟨hno4, _⟩
  · exact absurd hev4 hno4
  · right; left; exact ⟨hxle, h4in, hno5, h3iff, by omega⟩
  · exact absurd hev4 hno4

private theorem nsmbSoundInv_enemy_50_60_swap (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (v : ℕ) (s : NsmbState)
    (i k₀ gx₀ nx₀ : ℕ) (hk₀ : k₀ < prob.system.gadgets.length) (hi : i < s.goombas.length)
    (hgx : gx₀ = 5 ∨ gx₀ = 6) (hnx : nx₀ = 5 ∨ nx₀ = 6) (hne : gx₀ ≠ nx₀)
    (hget : s.goombas[i] = (16 + 96 * k₀ + gx₀, 0))
    (hocc : (16 + 96 * k₀ + nx₀, 0) ∉ s.goombas)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩) :
    let gs' := s.goombas.set i (16 + 96 * k₀ + nx₀, 0)
    let evs' := syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) 0 s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs') := by
  have hkold := hgad.2.2 k₀ hk₀
  have happ : applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) 0 s.activeEvents =
      s.activeEvents :=
    enemy_applyCtrls_eq_self game prob k₀ nx₀ 0 (by omega) (by omega) (Or.inl (by omega)) _
  let gs' := s.goombas.set i (16 + 96 * k₀ + nx₀, 0)
  have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones gs'
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + nx₀) 0 s.activeEvents) ↔
        evGad k₀ slot ∈ s.activeEvents) := by
    intro slot hs h6 h7 h8; rw [happ]
    exact (syncZones_gad_self game prob k₀ hk₀ gs' s.activeEvents).1 slot hs h6 h7 h8
  have hpos_src : 0 < s.goombas.count (16 + 96 * k₀ + gx₀, 0) :=
    List.count_pos_iff.2 (hget ▸ List.getElem_mem hi)
  have hcDec_pos : 0 < cDecGoombas k₀ s.goombas := by
    simp only [cDecGoombas_eq]; rcases hgx with rfl | rfl <;> omega
  have hnx_0 : s.goombas.count (16 + 96 * k₀ + nx₀, 0) = 0 := List.count_eq_zero.2 hocc
  have hne_y1 : ∀ x', gs'.count (16 + 96 * k₀ + x', 1) = s.goombas.count (16 + 96 * k₀ + x', 1) :=
    fun x' => count_set_eq_of_ne s.goombas i _ _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).2; omega)
      (by intro h; have := (Prod.mk.inj h).2; omega)
  have hcnt40 : gs'.count (16 + 96 * k₀ + 4, 0) = s.goombas.count (16 + 96 * k₀ + 4, 0) :=
    count_set_eq_of_ne s.goombas i _ _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)
      (by intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt_src : gs'.count (16 + 96 * k₀ + gx₀, 0) =
      s.goombas.count (16 + 96 * k₀ + gx₀, 0) - 1 :=
    count_set_sub_one s.goombas i _ _ hi hget (by intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt_dst : gs'.count (16 + 96 * k₀ + nx₀, 0) =
      s.goombas.count (16 + 96 * k₀ + nx₀, 0) + 1 :=
    count_set_add_one s.goombas i _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt50 : gs'.count (16 + 96 * k₀ + 5, 0) ≤ 1 := by
    rcases hgx with rfl | rfl <;> rcases hnx with rfl | rfl <;>
      first | exact absurd rfl hne | (have := hkold.2.2.2.2.1; omega)
  have hcnt60 : gs'.count (16 + 96 * k₀ + 6, 0) ≤ 1 := by
    rcases hgx with rfl | rfl <;> rcases hnx with rfl | rfl <;>
      first | exact absurd rfl hne | (have := hkold.2.2.2.2.2.1; omega)
  have hcInc_eq : cIncGoombas k₀ gs' = cIncGoombas k₀ s.goombas := by
    simp only [cIncGoombas_eq]; rw [hne_y1 2, hne_y1 3, hne_y1 4]
  have hcDec_eq : cDecGoombas k₀ gs' = cDecGoombas k₀ s.goombas := by
    simp only [cDecGoombas_eq]
    rcases hgx with rfl | rfl <;> rcases hnx with rfl | rfl
    · exact absurd rfl hne
    · rw [hcnt_src, hcnt_dst]; omega
    · rw [hcnt_src, hcnt_dst]; omega
    · exact absurd rfl hne
  have hkeep11 := hev_slot 11 (by omega) (by omega) (by omega) (by omega)
  have hgt' : GadGoTile k₀ (16 + 96 * k₀ + nx₀, 0) := by
    rcases hnx with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine enemy_set_step_dec_mode game prob qs v s i k₀ gx₀ nx₀ 0 hk₀ hi ⟨0, hget⟩ (by omega)
    (by omega) (by omega) hgt' hgad hloc hr
    (by rw [hne_y1 1]; exact hkold.1) (by rw [hne_y1 2]; exact hkold.2.1)
    (by rw [hne_y1 3]; exact hkold.2.2.1) (by rw [hne_y1 4]; exact hkold.2.2.2.1)
    hcnt50 hcnt60 (hev_slot 9 (by omega) (by omega) (by omega) (by omega))
    (hev_slot 10 (by omega) (by omega) (by omega) (by omega)) hkeep11
    ⟨fun hpre => ?_, fun hpost => absurd hpost.2.2.2.2.1 (by omega)⟩
    (fun h => absurd h.2.2.2.1 (by omega)) (fun h => absurd h.2.2.2.2.1 (by omega))
    (fun h => absurd h.2.1 (by omega))
  simp only [DecPreState_eq] at hpre ⊢
  have hs5 := fun s (hs : s ≤ 5) => hev_slot s (by omega) (by omega) (by omega) (by omega)
  rw [hcInc_eq, hcDec_eq, hcnt40,
    hs5 0 (by omega), hs5 1 (by omega), hs5 3 (by omega), hs5 4 (by omega), hs5 5 (by omega),
    hkeep11]
  rcases hpre with ⟨hy, hx1, hx2, hi0, h0, h1, h11, hbr⟩
  refine ⟨hy, hx1, hx2, hi0, h0, h1, h11, ?_⟩
  rcases hbr with ⟨_, _, _, hc0, _⟩ | hmid | hhi
  · omega
  · right; left; exact hmid
  · right; right; exact hhi

private theorem nsmbSoundInv_enemy_50_40 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (i k₀ : ℕ) (hk₀ : k₀ < prob.system.gadgets.length)
    (hi : i < s.goombas.length) (hget : s.goombas[i] = (16 + 96 * k₀ + 5, 0))
    (hocc : (16 + 96 * k₀ + 4, 0) ∉ s.goombas)
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩) :
    let gs' := s.goombas.set i (16 + 96 * k₀ + 4, 0)
    let evs' := syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 4) 0 s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs') := by
  have hkold := hgad.2.2 k₀ hk₀
  have happ : applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 4) 0 s.activeEvents =
      s.activeEvents :=
    enemy_applyCtrls_eq_self game prob k₀ 4 0 (by omega) (by omega) (Or.inr (by omega)) _
  let gs' := s.goombas.set i (16 + 96 * k₀ + 4, 0)
  have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k₀ slot ∈ syncZones (compileToNsmb game prob).zones gs'
        (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 4) 0 s.activeEvents) ↔
        evGad k₀ slot ∈ s.activeEvents) := by
    intro slot hs h6 h7 h8; rw [happ]
    exact (syncZones_gad_self game prob k₀ hk₀ gs' s.activeEvents).1 slot hs h6 h7 h8
  have h50_pos : 0 < s.goombas.count (16 + 96 * k₀ + 5, 0) :=
    List.count_pos_iff.2 (hget ▸ List.getElem_mem hi)
  have hcDec_pos : 0 < cDecGoombas k₀ s.goombas := by simp only [cDecGoombas_eq]; omega
  have h40_0 : s.goombas.count (16 + 96 * k₀ + 4, 0) = 0 := List.count_eq_zero.2 hocc
  have hne_y1 : ∀ x', gs'.count (16 + 96 * k₀ + x', 1) = s.goombas.count (16 + 96 * k₀ + x', 1) :=
    fun x' => count_set_eq_of_ne s.goombas i _ _ hi
      (by rw [hget]; intro h; have := (Prod.mk.inj h).2; omega)
      (by intro h; have := (Prod.mk.inj h).2; omega)
  have hcnt40 : gs'.count (16 + 96 * k₀ + 4, 0) = s.goombas.count (16 + 96 * k₀ + 4, 0) + 1 :=
    count_set_add_one s.goombas i _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt50 : gs'.count (16 + 96 * k₀ + 5, 0) = s.goombas.count (16 + 96 * k₀ + 5, 0) - 1 :=
    count_set_sub_one s.goombas i _ _ hi hget (by intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt60 : gs'.count (16 + 96 * k₀ + 6, 0) = s.goombas.count (16 + 96 * k₀ + 6, 0) :=
    count_set_eq_of_ne s.goombas i _ _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)
      (by intro h; have := (Prod.mk.inj h).1; omega)
  have hcInc_eq : cIncGoombas k₀ gs' = cIncGoombas k₀ s.goombas := by
    simp only [cIncGoombas_eq]; rw [hne_y1 2, hne_y1 3, hne_y1 4]
  have hcDec_eq : cDecGoombas k₀ gs' + 1 = cDecGoombas k₀ s.goombas := by
    simp only [cDecGoombas_eq]; rw [hcnt50, hcnt60]; omega
  have hkeep11 := hev_slot 11 (by omega) (by omega) (by omega) (by omega)
  refine enemy_set_step_dec_mode game prob qs v s i k₀ 5 4 0 hk₀ hi ⟨0, hget⟩ (by omega) (by omega)
    (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hgad hloc hr
    (by rw [hne_y1 1]; exact hkold.1) (by rw [hne_y1 2]; exact hkold.2.1)
    (by rw [hne_y1 3]; exact hkold.2.2.1) (by rw [hne_y1 4]; exact hkold.2.2.2.1)
    (by change gs'.count _ ≤ 1; rw [hcnt50]; have := hkold.2.2.2.2.1; omega)
    (by rw [hcnt60]; exact hkold.2.2.2.2.2.1)
    (hev_slot 9 (by omega) (by omega) (by omega) (by omega))
    (hev_slot 10 (by omega) (by omega) (by omega) (by omega)) hkeep11
    ⟨fun hpre => ?_, fun hpost => absurd hpost.2.2.2.2.1 (by omega)⟩
    (fun h => absurd h.2.2.2.1 (by omega)) (fun h => absurd h.2.2.2.2.1 (by omega))
    (fun h => absurd h.2.1 (by omega))
  simp only [DecPreState_eq] at hpre ⊢
  have hs5 := fun s (hs : s ≤ 5) => hev_slot s (by omega) (by omega) (by omega) (by omega)
  rw [hcInc_eq, hcnt40,
    hs5 0 (by omega), hs5 1 (by omega), hs5 3 (by omega), hs5 4 (by omega), hs5 5 (by omega),
    hkeep11]
  rcases hpre with ⟨hy, hx1, hx2, hi0, h0, h1, h11, hbr⟩
  refine ⟨hy, hx1, hx2, hi0, h0, h1, h11, ?_⟩
  rcases hbr with ⟨_, _, _, hc0, _⟩ | ⟨hxle, h4in, hno5, h3iff, hsum⟩ |
      ⟨hno4, h5in, h3iff, hlt, hle⟩
  · omega
  · right; left; dsimp only [gs'] at hcDec_eq
    exact ⟨hxle, h4in, hno5, h3iff, by omega⟩
  · right; right; dsimp only [gs'] at hcDec_eq
    exact ⟨hno4, h5in, h3iff, by omega, by omega⟩

private theorem nsmbSoundInv_enemy_60_70 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v : ℕ) (s : NsmbState) (i k₀ : ℕ) (hk₀ : k₀ < prob.system.gadgets.length)
    (hi : i < s.goombas.length) (hget : s.goombas[i] = (16 + 96 * k₀ + 6, 0))
    (hgad : NsmbGadSound prob qs s) (hloc : NsmbLocSound prob qs v s)
    (hr : SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩) :
    let gs' := removeAt s.goombas i
    let evs' := syncZones (compileToNsmb game prob).zones gs'
      (applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 7) 0 s.activeEvents)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs') := by
  have hkold := hgad.2.2 k₀ hk₀
  let gs' := removeAt s.goombas i
  let evs₁ := applyCtrls (compileToNsmb game prob) false (16 + 96 * k₀ + 7) 0 s.activeEvents
  let evs' := syncZones (compileToNsmb game prob).zones gs' evs₁
  have hgs_mem : ∀ p ∈ gs', ∃ k < prob.system.gadgets.length, GadGoTile k p :=
    fun p hp => hgad.2.1 p (mem_of_mem_removeAt hp)
  have hgs_other : ∀ k' < prob.system.gadgets.length, k' ≠ k₀ → ∀ gx gy : ℕ, gx ≤ 6 →
      gs'.count (16 + 96 * k' + gx, gy) = s.goombas.count (16 + 96 * k' + gx, gy) := by
    intro k' _ hne gx gy hgx
    apply count_removeAt_ne s.goombas i _ hi
    rw [hget]; intro h; have := (Prod.mk.inj h).1; omega
  have hevs_other : ∀ k' < prob.system.gadgets.length, k' ≠ k₀ → ∀ slot < 12,
      slot ≠ 6 → slot ≠ 7 → slot ≠ 8 → (evGad k' slot ∈ evs' ↔ evGad k' slot ∈ s.activeEvents) :=
    fun k' hk' hne slot hslot h6 h7 h8 =>
      enemy_evs_other_k_preserves game prob gs' k₀ 7 0 (by omega) (by omega)
        s.activeEvents k' hk' hne slot hslot h6 h7 h8
  have hevs_non : ∀ ev : ℕ, (∀ k < prob.system.gadgets.length, ∀ slot < 12, ev ≠ evGad k slot) →
      (ev ∈ evs' ↔ ev ∈ s.activeEvents) :=
    fun ev hne => enemy_evs_nonGad_preserves game prob gs' (16 + 96 * k₀ + 7) 0
      (by omega) s.activeEvents ev hne
  have hev_slot : ∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k₀ slot ∈ evs' ↔
        if slot = 5 then True
        else if slot = 4 then (evGad k₀ 5 ∈ s.activeEvents ∧ evGad k₀ 4 ∈ s.activeEvents)
        else evGad k₀ slot ∈ s.activeEvents) := by
    intro slot hs h6 h7 h8
    rw [(syncZones_gad_self game prob k₀ hk₀ gs' evs₁).1 slot hs h6 h7 h8]
    exact applyCtrls_gad_match_5_true game prob k₀ hk₀ s.activeEvents slot hs
  have h60_pos : 0 < s.goombas.count (16 + 96 * k₀ + 6, 0) :=
    List.count_pos_iff.2 (hget ▸ List.getElem_mem hi)
  have hcDec_pos : 0 < cDecGoombas k₀ s.goombas := by simp only [cDecGoombas_eq]; omega
  have hcnt11 : gs'.count (16 + 96 * k₀ + 1, 1) = s.goombas.count (16 + 96 * k₀ + 1, 1) :=
    count_removeAt_ne s.goombas i _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).2; omega)
  have hcnt21 : gs'.count (16 + 96 * k₀ + 2, 1) = s.goombas.count (16 + 96 * k₀ + 2, 1) :=
    count_removeAt_ne s.goombas i _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).2; omega)
  have hcnt31 : gs'.count (16 + 96 * k₀ + 3, 1) = s.goombas.count (16 + 96 * k₀ + 3, 1) :=
    count_removeAt_ne s.goombas i _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).2; omega)
  have hcnt41 : gs'.count (16 + 96 * k₀ + 4, 1) = s.goombas.count (16 + 96 * k₀ + 4, 1) :=
    count_removeAt_ne s.goombas i _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).2; omega)
  have hcnt40 : gs'.count (16 + 96 * k₀ + 4, 0) = s.goombas.count (16 + 96 * k₀ + 4, 0) :=
    count_removeAt_ne s.goombas i _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt50 : gs'.count (16 + 96 * k₀ + 5, 0) = s.goombas.count (16 + 96 * k₀ + 5, 0) :=
    count_removeAt_ne s.goombas i _ hi (by rw [hget]; intro h; have := (Prod.mk.inj h).1; omega)
  have hcnt60 : gs'.count (16 + 96 * k₀ + 6, 0) = s.goombas.count (16 + 96 * k₀ + 6, 0) - 1 :=
    count_removeAt_eq s.goombas i _ hi hget
  have hcInc_eq : cIncGoombas k₀ gs' = cIncGoombas k₀ s.goombas := by
    simp only [cIncGoombas_eq]; rw [hcnt21, hcnt31, hcnt41]
  have hcDec_eq : cDecGoombas k₀ gs' + 1 = cDecGoombas k₀ s.goombas := by
    simp only [cDecGoombas_eq]; rw [hcnt50, hcnt60]; omega
  have hkeep9 : evGad k₀ 9 ∈ evs' ↔ evGad k₀ 9 ∈ s.activeEvents := by
    simpa using hev_slot 9 (by omega) (by omega) (by omega) (by omega)
  have hkeep10 : evGad k₀ 10 ∈ evs' ↔ evGad k₀ 10 ∈ s.activeEvents := by
    simpa using hev_slot 10 (by omega) (by omega) (by omega) (by omega)
  have hkeep11 : evGad k₀ 11 ∈ evs' ↔ evGad k₀ 11 ∈ s.activeEvents := by
    simpa using hev_slot 11 (by omega) (by omega) (by omega) (by omega)
  have hcham_dec : (DecPreState qs k₀ s →
      DecPreState qs k₀ (NsmbState.mk s.px s.py gs' evs')) ∧ ¬DecPostState qs k₀ s := by
    refine ⟨fun hpre => ?_, fun hpost => absurd hpost.2.2.2.2.1 (by omega)⟩
    simp only [DecPreState_eq] at hpre ⊢
    have hs5 := fun s (hs : s ≤ 5) => hev_slot s (by omega) (by omega) (by omega) (by omega)
    rw [hcInc_eq, hcnt40,
      hs5 0 (by omega), hs5 1 (by omega), hs5 3 (by omega), hs5 4 (by omega), hs5 5 (by omega),
      hkeep11]
    simp only [show (0 : ℕ) ≠ 5 by omega, show (0 : ℕ) ≠ 4 by omega,
      show (1 : ℕ) ≠ 5 by omega, show (1 : ℕ) ≠ 4 by omega,
      show (3 : ℕ) ≠ 5 by omega, show (3 : ℕ) ≠ 4 by omega,
      show (4 : ℕ) ≠ 5 by omega, ↓reduceIte]
    rcases hpre with ⟨hy, hx1, hx2, hi0, h0, h1, h11, hbr⟩
    refine ⟨hy, hx1, hx2, hi0, h0, h1, h11, ?_⟩
    right; right
    rcases hbr with ⟨_, _, _, hc0, _⟩ | ⟨_, _, hno5, h3iff, hsum⟩ | ⟨hno4, _, h3iff, hlt, hle⟩
    · omega
    · refine ⟨fun h => hno5 h.1, trivial, h3iff, by omega, ?_⟩
      simp only [cDecGoombas_eq] at hsum; have := hkold.2.2.2.2.1; have := hkold.2.2.2.2.2.1; omega
    · refine ⟨fun h => hno4 h.2, trivial, h3iff, by omega, hle⟩
  refine ⟨qs, v, hr, ⟨hgad.1, hgs_mem, fun k hk => ?_⟩, ?_⟩
  · by_cases heq : k = k₀
    · subst heq
      have hze := mem_syncZones_gad_zone_eval game prob gs' evs₁ hk₀
      refine ⟨by rw [hcnt11]; exact hkold.1, by rw [hcnt21]; exact hkold.2.1,
        by rw [hcnt31]; exact hkold.2.2.1, by rw [hcnt41]; exact hkold.2.2.2.1,
        by rw [hcnt50]; exact hkold.2.2.2.2.1,
        by change gs'.count _ ≤ 1; rw [hcnt60]; have := hkold.2.2.2.2.2.1; omega,
        hze.1, hze.2.1, hze.2.2,
        fun hm => hkold.2.2.2.2.2.2.2.2.2.1 (hkeep9.1 hm),
        fun hm => hkold.2.2.2.2.2.2.2.2.2.2.1 (hkeep10.1 hm),
        fun hm => hkold.2.2.2.2.2.2.2.2.2.2.2.1 (hkeep11.1 hm), ?_⟩
      have hkrest := hkold.2.2.2.2.2.2.2.2.2.2.2.2
      split_ifs at hkrest ⊢ with hc1 hc2
      · rcases hkrest with hpre | hpost
        · exact absurd hpre.2.2.2.1 (by omega)
        · exact absurd hpost.2.2.2.2.1 (by omega)
      · rcases hkrest with hpre | hpost
        · left; exact hcham_dec.1 hpre
        · exact absurd hpost hcham_dec.2
      · exact absurd hkrest.2.1 (by omega)
    · exact enemy_other_gad_preserves game prob qs s k₀ gs' evs₁ hgad hevs_other
        hgs_other k hk heq
  · refine enemy_loc_preserves game prob qs v s k₀ hk₀ gs' evs' hloc hevs_other ?_ hevs_non
        hgs_other ?_ (fun _ _ _ => ⟨hcham_dec.1, fun hp => absurd hp hcham_dec.2⟩)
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
        · exact absurd hpre.2.2.2.1 (by omega)
        · exact absurd hpost.2.2.2.2.1 (by omega)
      all_goals (exfalso; apply hc1'; exact ⟨hy, by omega, hx2⟩)

/-- Every valid Goomba step in `compileToNsmb` preserves `NsmbSoundInv`. -/
theorem nsmbSoundInv_enemy (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (s : NsmbState) (i nx ny : ℕ) (isVert : Bool) (hinv : NsmbSoundInv prob s)
    (hi : i < s.goombas.length)
    (hadj : (nx, ny, isVert) ∈ enemyAdj s.goombas[i].1 s.goombas[i].2)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (nx, ny) = false)
    (_hfreeP : (nx, ny) ≠ (s.px, s.py))
    (hnosp : (nx, ny) ∉ (compileToNsmb game prob).spawners)
    (hocc : isVert = true ∨ (nx, ny) ∉ s.goombas) :
    let lvl := compileToNsmb game prob
    let gs' := if enemyDespawnsAt lvl.locCtrls nx ny
      then removeAt s.goombas i else s.goombas.set i (nx, ny)
    NsmbSoundInv prob (NsmbState.mk s.px s.py gs'
      (syncZones lvl.zones gs' (applyCtrls lvl false nx ny s.activeEvents))) := by
  rcases hinv with ⟨qs, v, hr, hgad, hloc⟩
  obtain ⟨k₀, hk₀, hgt⟩ := hgad.2.1 s.goombas[i] (List.getElem_mem hi)
  dsimp only
  rcases hgt with hg | hg | hg | hg | hg | hg | hg
  · have hadj' := hadj; rw [hg] at hadj'
    simp only [enemyAdj_eq, show 16 + 96 * k₀ + 1 > 0 by omega, show (1 : ℕ) > 0 by omega,
      ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hadj'
    rcases hadj' with heq | heq | heq
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      rw [show 16 + 96 * k₀ + 1 + 1 = 16 + 96 * k₀ + 2 by omega] at hopen hocc ⊢
      have hnd := not_enemyDespawnsAt_gad_ne game prob k₀ 2 1 hk₀ (by omega) (by omega)
        (Or.inl (by omega))
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      rcases hocc with hc | hc
      · exact Bool.noConfusion hc
      · exact nsmbSoundInv_enemy_11_21 game prob qs v s i k₀ hk₀ hi hg hopen hc hgad hloc hr
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      exfalso
      exact gad_tile_blocking_solid_absurd game prob s.activeEvents k₀ 0 1 hk₀ (by omega)
        (by omega) (by simp [nsmbGadTile_eq]) (by simpa using hopen)
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      exfalso
      exact gad_tile_blocking_solid_absurd game prob s.activeEvents k₀ 1 0 hk₀ (by omega)
        (by omega) (by simp [nsmbGadTile_eq]) (by simpa using hopen)
  · have hadj' := hadj; rw [hg] at hadj'
    simp only [enemyAdj_eq, show 16 + 96 * k₀ + 2 > 0 by omega, show (1 : ℕ) > 0 by omega,
      ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hadj'
    rcases hadj' with heq | heq | heq
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      rw [show 16 + 96 * k₀ + 2 + 1 = 16 + 96 * k₀ + 3 by omega] at hocc ⊢
      have hnd := not_enemyDespawnsAt_gad_ne game prob k₀ 3 1 hk₀ (by omega) (by omega)
        (Or.inl (by omega))
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      rcases hocc with hc | hc
      · exact Bool.noConfusion hc
      · exact nsmbSoundInv_enemy_21_31_swap game prob qs v s i k₀ 2 3 hk₀ hi (Or.inl rfl)
          (Or.inr rfl) (by omega) hg hc hgad hloc hr
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      exfalso; exact hnosp (gad_spawner_mem game prob k₀ hk₀)
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      exfalso
      exact gad_tile_blocking_solid_absurd game prob s.activeEvents k₀ 2 0 hk₀ (by omega)
        (by omega) (by simp [nsmbGadTile_eq]) (by simpa using hopen)
  · have hadj' := hadj; rw [hg] at hadj'
    simp only [enemyAdj_eq, show 16 + 96 * k₀ + 3 > 0 by omega, show (1 : ℕ) > 0 by omega,
      ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hadj'
    rcases hadj' with heq | heq | heq
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      rw [show 16 + 96 * k₀ + 3 + 1 = 16 + 96 * k₀ + 4 by omega] at hocc ⊢
      have hnd := not_enemyDespawnsAt_gad_ne game prob k₀ 4 1 hk₀ (by omega) (by omega)
        (Or.inl (by omega))
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      rcases hocc with hc | hc
      · exact Bool.noConfusion hc
      · exact nsmbSoundInv_enemy_31_41 game prob qs v s i k₀ hk₀ hi hg hc hgad hloc hr
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      rw [show 16 + 96 * k₀ + 3 - 1 = 16 + 96 * k₀ + 2 by omega] at hocc ⊢
      have hnd := not_enemyDespawnsAt_gad_ne game prob k₀ 2 1 hk₀ (by omega) (by omega)
        (Or.inl (by omega))
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      rcases hocc with hc | hc
      · exact Bool.noConfusion hc
      · exact nsmbSoundInv_enemy_21_31_swap game prob qs v s i k₀ 3 2 hk₀ hi (Or.inr rfl)
          (Or.inl rfl) (by omega) hg hc hgad hloc hr
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      exfalso
      exact gad_tile_blocking_solid_absurd game prob s.activeEvents k₀ 3 0 hk₀ (by omega)
        (by omega) (by simp [nsmbGadTile_eq]) (by simpa using hopen)
  · have hadj' := hadj; rw [hg] at hadj'
    simp only [enemyAdj_eq, show 16 + 96 * k₀ + 4 > 0 by omega, show (1 : ℕ) > 0 by omega,
      ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hadj'
    rcases hadj' with heq | heq | heq
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      exfalso
      exact gad_tile_blocking_solid_absurd game prob s.activeEvents k₀ 5 1 hk₀ (by omega)
        (by omega) (by simp [nsmbGadTile_eq]) (by simpa using hopen)
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      rw [show 16 + 96 * k₀ + 4 - 1 = 16 + 96 * k₀ + 3 by omega] at hocc ⊢
      have hnd := not_enemyDespawnsAt_gad_ne game prob k₀ 3 1 hk₀ (by omega) (by omega)
        (Or.inl (by omega))
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      rcases hocc with hc | hc
      · exact Bool.noConfusion hc
      · exact nsmbSoundInv_enemy_41_31 game prob qs v s i k₀ hk₀ hi hg hc hgad hloc hr
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      have hnd := not_enemyDespawnsAt_gad_ne game prob k₀ 4 0 hk₀ (by omega) (by omega)
        (Or.inl (by omega))
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      exact nsmbSoundInv_enemy_41_40 game prob qs v s i k₀ hk₀ hi hg hgad hloc hr
  · have hadj' := hadj; rw [hg] at hadj'
    simp only [enemyAdj_eq, show 16 + 96 * k₀ + 4 > 0 by omega,
      show ¬((0 : ℕ) > 0) by omega, ↓reduceIte, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hadj'
    rcases hadj' with heq | heq
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      rw [show 16 + 96 * k₀ + 4 + 1 = 16 + 96 * k₀ + 5 by omega] at hopen hocc ⊢
      have hnd := not_enemyDespawnsAt_gad_ne game prob k₀ 5 0 hk₀ (by omega) (by omega)
        (Or.inl (by omega))
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      rcases hocc with hc | hc
      · exact Bool.noConfusion hc
      · exact nsmbSoundInv_enemy_40_50 game prob qs v s i k₀ hk₀ hi hg hopen hc hgad hloc hr
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      exfalso
      exact gad_tile_blocking_solid_absurd game prob s.activeEvents k₀ 3 0 hk₀ (by omega)
        (by omega) (by simp [nsmbGadTile_eq]) (by simpa using hopen)
  · have hadj' := hadj; rw [hg] at hadj'
    simp only [enemyAdj_eq, show 16 + 96 * k₀ + 5 > 0 by omega,
      show ¬((0 : ℕ) > 0) by omega, ↓reduceIte, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hadj'
    rcases hadj' with heq | heq
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      rw [show 16 + 96 * k₀ + 5 + 1 = 16 + 96 * k₀ + 6 by omega] at hocc ⊢
      have hnd := not_enemyDespawnsAt_gad_ne game prob k₀ 6 0 hk₀ (by omega) (by omega)
        (Or.inl (by omega))
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      rcases hocc with hc | hc
      · exact Bool.noConfusion hc
      · exact nsmbSoundInv_enemy_50_60_swap game prob qs v s i k₀ 5 6 hk₀ hi (Or.inl rfl)
          (Or.inr rfl) (by omega) hg hc hgad hloc hr
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      rw [show 16 + 96 * k₀ + 5 - 1 = 16 + 96 * k₀ + 4 by omega] at hocc ⊢
      have hnd := not_enemyDespawnsAt_gad_ne game prob k₀ 4 0 hk₀ (by omega) (by omega)
        (Or.inl (by omega))
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      rcases hocc with hc | hc
      · exact Bool.noConfusion hc
      · exact nsmbSoundInv_enemy_50_40 game prob qs v s i k₀ hk₀ hi hg hc hgad hloc hr
  · have hadj' := hadj; rw [hg] at hadj'
    simp only [enemyAdj_eq, show 16 + 96 * k₀ + 6 > 0 by omega,
      show ¬((0 : ℕ) > 0) by omega, ↓reduceIte, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hadj'
    rcases hadj' with heq | heq
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      rw [show 16 + 96 * k₀ + 6 + 1 = 16 + 96 * k₀ + 7 by omega]
      have hd70 := enemyDespawnsAt_gad_70 game prob k₀ hk₀
      simp only [hd70, ↓reduceIte]
      exact nsmbSoundInv_enemy_60_70 game prob qs v s i k₀ hk₀ hi hg hgad hloc hr
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
      rw [show 16 + 96 * k₀ + 6 - 1 = 16 + 96 * k₀ + 5 by omega] at hocc ⊢
      have hnd := not_enemyDespawnsAt_gad_ne game prob k₀ 5 0 hk₀ (by omega) (by omega)
        (Or.inl (by omega))
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      rcases hocc with hc | hc
      · exact Bool.noConfusion hc
      · exact nsmbSoundInv_enemy_50_60_swap game prob qs v s i k₀ 6 5 hk₀ hi (Or.inr rfl)
          (Or.inl rfl) (by omega) hg hc hgad hloc hr

end NsmbSoundnessEnemy

end Papers.arxiv_2405_10546
