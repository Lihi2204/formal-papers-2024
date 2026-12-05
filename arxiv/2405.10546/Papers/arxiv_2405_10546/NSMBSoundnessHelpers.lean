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

public import Papers.arxiv_2405_10546.NSMBDec

/-!
# NSMB Soundness Invariant and Enemy/Spawn Helpers (Section 3, Theorem 3.1)

This module defines `NsmbSoundInv`, helper lemmas for controller/zone updates on `evGad`,
`evPortOW`, and `evXover`, and proves invariant initialization (`nsmbSoundInv_init`), goal
extraction (`nsmbSoundInv_goal`), and preservation under Goomba spawn/movement steps.
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbSoundnessHelpers

theorem list_set_eq_self {α : Type*} (l : List α) (k : ℕ) (a : α)
    (hk : l[k]? = some a) : l.set k a = l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at hk
      simp [List.set_cons_succ, ih j hk]

theorem applyCtrls_eq_self_of_none (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (isPlayer : Bool) (x y : ℕ) (evs : List ℕ)
    (hnone : ∀ c ∈ (compileToNsmb game prob).locCtrls,
      c.onPlayer = isPlayer → c.x = x → c.y = y → False) :
    applyCtrls (compileToNsmb game prob) isPlayer x y evs = evs := by
  simp only [applyCtrls_eq]
  have hfold : ∀ (cs : List NsmbLocCtrl) (acc : List ℕ),
      (∀ c ∈ cs, c.onPlayer = isPlayer → c.x = x → c.y = y → False) →
      applyLocCtrls cs isPlayer x y acc = acc := by
    intro cs
    induction cs with
    | nil => intro acc _; rfl
    | cons c rest ih =>
      intro acc hcs
      simp only [applyLocCtrls_eq, List.foldl_cons]
      have hcb : (c.onPlayer == isPlayer && c.x == x && c.y == y) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact hcs c List.mem_cons_self h.1.1 h.1.2 h.2
      rw [hcb]
      exact ih acc (fun d hd => hcs d (List.mem_cons_of_mem c hd))
  rw [hfold _ evs hnone]
  exact applyEvCtrls_eq_of_no_trigger game prob evs evs (fun _ _ _ _ => Iff.rfl)

theorem mem_syncZones_nonGadZone (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (gs : List (ℕ × ℕ)) (evs : List ℕ) (ev : ℕ)
    (hne : ∀ k < prob.system.gadgets.length, ev ≠ evGad k 6 ∧ ev ≠ evGad k 7 ∧ ev ≠ evGad k 8) :
    ev ∈ syncZones (compileToNsmb game prob).zones gs evs ↔ ev ∈ evs := by
  apply mem_syncZones_of_ne
  intro z hz heq
  obtain ⟨k, hk, hz'⟩ := zones_ev_in_slots game prob hz
  have hn := hne k hk
  rcases hz' with h | h | h <;> rw [h] at heq
  · exact hn.1 heq.symm
  · exact hn.2.1 heq.symm
  · exact hn.2.2 heq.symm

theorem mem_syncZones_gad_zone_eval (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (gs : List (ℕ × ℕ)) (evs : List ℕ) {k : ℕ} (hk : k < prob.system.gadgets.length) :
    let x0 := 16 + 96 * k
    (evGad k 6 ∈ syncZones (compileToNsmb game prob).zones gs evs ↔ (x0 + 4, 0) ∈ gs) ∧
    (evGad k 7 ∈ syncZones (compileToNsmb game prob).zones gs evs ↔
      (x0 + 2, 1) ∈ gs ∨ (x0 + 3, 1) ∈ gs ∨ (x0 + 4, 1) ∈ gs) ∧
    (evGad k 8 ∈ syncZones (compileToNsmb game prob).zones gs evs ↔
      (x0 + 5, 0) ∈ gs ∨ (x0 + 6, 0) ∈ gs) := by
  have hsy := syncZones_gad_self game prob k hk gs evs
  exact ⟨hsy.2.1, hsy.2.2.1, hsy.2.2.2⟩

private theorem gadLocMem_sound (k : ℕ) (c : NsmbLocCtrl) (hc : c ∈ nsmbGadLocCtrls k)
    (evs : List ℕ) (tgtSlot : ℕ) (htgt : tgtSlot < 12) (hct : c.targetEv = evGad k tgtSlot) :
    ∀ t < 12,
      evGad k t ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs ↔
        if t = tgtSlot then c.setTo = true else evGad k t ∈ evs := by
  intro t ht
  by_cases hte : t = tgtSlot
  · subst hte
    rw [← hct, mem_applyLocCtrls_gad_match k c hc evs]
    simp
  · rw [mem_applyLocCtrls_gad_ne_target k c hc (evGad k t)
      (fun h => hte (evGad_inj ht htgt (h.trans hct)).2) evs]
    simp [hte]

theorem applyCtrls_gad_match_0_already (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k : ℕ) (hk : k < prob.system.gadgets.length) (evs : List ℕ) (h0 : evGad k 0 ∈ evs)
    (slot : ℕ) (hslot : slot < 12) :
    evGad k slot ∈ applyCtrls (compileToNsmb game prob) true (16 + 96 * k + 12) 4 evs ↔
      evGad k slot ∈ evs := by
  let c : NsmbLocCtrl := ⟨16 + 96 * k + 12, 4, evGad k 0, true, true, false⟩
  have hc : c ∈ nsmbGadLocCtrls k := by simp [c, nsmbGadLocCtrls_eq]
  change evGad k slot ∈ applyCtrls (compileToNsmb game prob) c.onPlayer c.x c.y evs ↔ _
  rw [applyCtrls_gad_match_eval game prob k hk c hc (by dsimp [c]; omega) (by dsimp [c]; omega)
    (by dsimp [c]; omega) evs slot hslot]
  have hloc := gadLocMem_sound k c hc evs 0 (by omega) rfl
  have h0e : (decide (evGad k 0 ∉ evs) &&
      decide (evGad k 0 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
    simp [h0]
  have h2e : (decide (evGad k 2 ∉ evs) &&
      decide (evGad k 2 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
    by_cases hm : evGad k 2 ∈ evs
    · simp [hm]
    · have h1 : evGad k 2 ∉ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
        rw [hloc 2 (by omega)]; simp [hm]
      simp [hm, h1]
  have h3e : (decide (evGad k 3 ∉ evs) &&
      decide (evGad k 3 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
    by_cases hm : evGad k 3 ∈ evs
    · simp [hm]
    · have h1 : evGad k 3 ∉ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
        rw [hloc 3 (by omega)]; simp [hm]
      simp [hm, h1]
  have h5e : (decide (evGad k 5 ∉ evs) &&
      decide (evGad k 5 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
    by_cases hm : evGad k 5 ∈ evs
    · simp [hm]
    · have h1 : evGad k 5 ∉ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
        rw [hloc 5 (by omega)]; simp [hm]
      simp [hm, h1]
  dsimp only; rw [h0e, h2e, h3e, h5e]
  simp only [Bool.false_eq_true]
  by_cases hs0 : slot = 0
  · subst hs0; simp [c, hloc 0 (by omega), h0]
  · by_cases hs1 : slot = 1
    · subst hs1; simp [hloc 1 (by omega)]
    · by_cases hs2 : slot = 2
      · subst hs2; simp [hloc 2 (by omega)]
      · by_cases hs4 : slot = 4
        · subst hs4; simp [hloc 4 (by omega)]
        · by_cases hs5 : slot = 5
          · subst hs5; simp [hloc 5 (by omega)]
          · simp [hs1, hs2, hs4, hs5]; simpa [hs0] using hloc slot hslot

theorem applyCtrls_gad_match_3_already (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k : ℕ) (hk : k < prob.system.gadgets.length) (evs : List ℕ) (h3 : evGad k 3 ∈ evs)
    (slot : ℕ) (hslot : slot < 12) :
    evGad k slot ∈ applyCtrls (compileToNsmb game prob) true (16 + 96 * k + 77) 12 evs ↔
      evGad k slot ∈ evs := by
  let c : NsmbLocCtrl := ⟨16 + 96 * k + 77, 12, evGad k 3, true, true, false⟩
  have hc : c ∈ nsmbGadLocCtrls k := by simp [c, nsmbGadLocCtrls_eq]
  change evGad k slot ∈ applyCtrls (compileToNsmb game prob) c.onPlayer c.x c.y evs ↔ _
  rw [applyCtrls_gad_match_eval game prob k hk c hc (by dsimp [c]; omega) (by dsimp [c]; omega)
    (by dsimp [c]; omega) evs slot hslot]
  have hloc := gadLocMem_sound k c hc evs 3 (by omega) rfl
  have h0e : (decide (evGad k 0 ∉ evs) &&
      decide (evGad k 0 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
    by_cases hm : evGad k 0 ∈ evs
    · simp [hm]
    · have h1 : evGad k 0 ∉ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
        rw [hloc 0 (by omega)]; simp [hm]
      simp [hm, h1]
  have h2e : (decide (evGad k 2 ∉ evs) &&
      decide (evGad k 2 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
    by_cases hm : evGad k 2 ∈ evs
    · simp [hm]
    · have h1 : evGad k 2 ∉ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
        rw [hloc 2 (by omega)]; simp [hm]
      simp [hm, h1]
  have h3e : (decide (evGad k 3 ∉ evs) &&
      decide (evGad k 3 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
    simp [h3]
  have h5e : (decide (evGad k 5 ∉ evs) &&
      decide (evGad k 5 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
    by_cases hm : evGad k 5 ∈ evs
    · simp [hm]
    · have h1 : evGad k 5 ∉ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
        rw [hloc 5 (by omega)]; simp [hm]
      simp [hm, h1]
  dsimp only; rw [h0e, h2e, h3e, h5e]
  simp only [Bool.false_eq_true]
  by_cases hs3 : slot = 3
  · subst hs3; simp [c, hloc 3 (by omega), h3]
  · by_cases hs1 : slot = 1
    · subst hs1; simp [hloc 1 (by omega)]
    · by_cases hs2 : slot = 2
      · subst hs2; simp [hloc 2 (by omega)]
      · by_cases hs4 : slot = 4
        · subst hs4; simp [hloc 4 (by omega)]
        · by_cases hs5 : slot = 5
          · subst hs5; simp [hloc 5 (by omega)]
          · simp [hs1, hs2, hs4, hs5]; simpa [hs3] using hloc slot hslot

theorem mem_applyCtrls_nonEvGad_of_y_lt_16 (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (isPlayer : Bool) (x y : ℕ) (hy : y < 16)
    (evs : List ℕ) (ev : ℕ) (hnot : ∀ k < prob.system.gadgets.length, ∀ s < 12, ev ≠ evGad k s) :
    ev ∈ applyCtrls (compileToNsmb game prob) isPlayer x y evs ↔ ev ∈ evs := by
  simp only [applyCtrls_eq]
  rw [mem_applyEvCtrls_of_ne _ _ _ _ (fun c hc => by
    obtain ⟨k, hk, ht⟩ := evCtrls_target_in_slots game prob hc
    rcases ht with ht | ht | ht | ht <;> rw [ht]
    · exact (hnot k hk 1 (by omega)).symm
    · exact (hnot k hk 2 (by omega)).symm
    · exact (hnot k hk 4 (by omega)).symm
    · exact (hnot k hk 5 (by omega)).symm)]
  apply mem_applyLocCtrls_of_ne
  intro c hc _ _ hyc
  simp only [compileToNsmb_eq] at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (⟨k, hk, hc'⟩ | ⟨k, _, idx, _, hc'⟩) | ⟨c', _, r', _, hc'⟩
  · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> exact (hnot k hk _ (by omega)).symm
  · simp only [nsmbOneWayCtrls_eq] at hc'
    split_ifs at hc' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
      rcases hc' with rfl | rfl <;> dsimp only at hyc <;> omega
  · simp only [nsmbCellXoverCtrls_eq] at hc'
    split_ifs at hc' with hr0
    · simp at hc'
    · simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl <;> dsimp only at hyc <;> omega
    · simp at hc'
    · simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl <;> dsimp only at hyc <;> omega
    · simp at hc'
    · simp at hc'

theorem mem_applyCtrls_y_ge_16_evGad (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (isPlayer : Bool) (x y : ℕ) (hy : 16 ≤ y) (evs : List ℕ)
    {k slot : ℕ} (hk : k < prob.system.gadgets.length) (hslot : slot < 12) :
    evGad k slot ∈ applyCtrls (compileToNsmb game prob) isPlayer x y evs ↔ evGad k slot ∈ evs := by
  simp only [applyCtrls_eq]
  have hnoEv : applyEvCtrls (compileToNsmb game prob).evCtrls evs
      (applyLocCtrls (compileToNsmb game prob).locCtrls isPlayer x y evs) =
      applyLocCtrls (compileToNsmb game prob).locCtrls isPlayer x y evs := by
    apply applyEvCtrls_eq_of_no_trigger
    intro k' hk' s' hs'
    apply mem_applyLocCtrls_of_y_ge_16_evGad game prob isPlayer x y hy evs hk'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl <;> omega
  rw [hnoEv]
  exact mem_applyLocCtrls_of_y_ge_16_evGad game prob isPlayer x y hy evs hk hslot

theorem mem_applyCtrls_enemy_other_k (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (x y k : ℕ) (hy : y < 16) (evs : List ℕ) (hk : k < prob.system.gadgets.length)
    (hother : ∀ gx : ℕ, gx < 96 → x = 16 + 96 * k + gx → False) :
    ∀ s < 12, evGad k s ∈ applyCtrls (compileToNsmb game prob) false x y evs ↔ evGad k s ∈ evs := by
  intro s hs
  by_cases hx : 16 ≤ x ∧ x < 16 + 96 * prob.system.gadgets.length
  · let k' := (x - 16) / 96
    have hk' : k' < prob.system.gadgets.length := by omega
    have hkx0 : 16 + 96 * k' ≤ x := by omega
    have hkx1 : x < 16 + 96 * (k' + 1) := by omega
    have hne : k ≠ k' := fun h => by
      rcases h with rfl
      exact hother (x - (16 + 96 * k')) (by omega) (by omega)
    exact applyCtrls_gad_preserves_other game prob false x y k' hk' hkx0 hkx1 hy evs k s hk hne hs
  · rw [applyCtrls_eq_self_of_none]
    intro c hc hp hcx hcy
    simp only [compileToNsmb_eq] at hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
    rcases hc with (⟨k', hk', hc'⟩ | ⟨_, _, _, _, hc'⟩) | ⟨c', _, r', _, hc'⟩
    · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hp hcx <;> first | exact Bool.noConfusion hp | omega
    · simp only [nsmbOneWayCtrls_eq] at hc'
      split_ifs at hc' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
        rcases hc' with rfl | rfl <;> dsimp only at hcy <;> omega
    · simp only [nsmbCellXoverCtrls_eq] at hc'
      split_ifs at hc' with hr0
      · simp at hc'
      · simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl <;> dsimp only at hcy <;> omega
      · simp at hc'
      · simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl <;> dsimp only at hcy <;> omega
      · simp at hc'
      · simp at hc'

/-! ### Soundness Invariant Definition -/

/-- The Goomba positions allowed inside gadget `k` (`(1,1)..(4,1)` and `(4,0)..(6,0)`). -/
@[expose] def GadGoTile (k : ℕ) (p : ℕ × ℕ) : Prop :=
  let x0 := 16 + 96 * k
  p = (x0 + 1, 1) ∨ p = (x0 + 2, 1) ∨ p = (x0 + 3, 1) ∨ p = (x0 + 4, 1) ∨
  p = (x0 + 4, 0) ∨ p = (x0 + 5, 0) ∨ p = (x0 + 6, 0)

/-- Number of Goombas in the `Inc` corridor (`(x0+2..4, 1)`) of gadget `k`. -/
@[expose] def cIncGoombas (k : ℕ) (gs : List (ℕ × ℕ)) : ℕ :=
  let x0 := 16 + 96 * k
  gs.count (x0 + 2, 1) + gs.count (x0 + 3, 1) + gs.count (x0 + 4, 1)

/-- Number of Goombas in the `DecNZ` drain (`(x0+5..6, 0)`) of gadget `k`. -/
@[expose] def cDecGoombas (k : ℕ) (gs : List (ℕ × ℕ)) : ℕ :=
  let x0 := 16 + 96 * k
  gs.count (x0 + 5, 0) + gs.count (x0 + 6, 0)

/-- Invariant for gadget `k` while Mario traverses the `Inc` tunnel before committing `Inc[1,2]`. -/
@[expose] def IncPreState (qs : List ℕ) (k : ℕ) (s : NsmbState) : Prop :=
  let x0 := 16 + 96 * k
  let q := qs[k]?.getD 0
  let c40 := s.goombas.count (x0 + 4, 0)
  let cInc := cIncGoombas k s.goombas
  let evs := s.activeEvents
  s.py = 4 ∧ x0 + 11 ≤ s.px ∧ s.px ≤ x0 + 16 ∧
  cDecGoombas k s.goombas = 0 ∧ evGad k 3 ∉ evs ∧ evGad k 4 ∉ evs ∧ evGad k 9 ∉ evs ∧
  ((s.px = x0 + 11 ∧ evGad k 0 ∉ evs ∧ evGad k 1 ∉ evs ∧ cInc = 0 ∧ c40 = q) ∨
   (s.px ≤ x0 + 15 ∧ evGad k 1 ∈ evs ∧ evGad k 2 ∉ evs ∧
     (evGad k 0 ∈ evs ↔ s.px ≤ x0 + 13) ∧ s.goombas.count (x0 + 4, 1) = 0 ∧ c40 = q) ∨
   (evGad k 1 ∉ evs ∧ evGad k 2 ∈ evs ∧ (evGad k 0 ∈ evs ↔ s.px ≤ x0 + 13) ∧
     q ≤ c40 ∧ 1 ≤ cInc + (c40 - q) ∧ cInc + (c40 - q) ≤ 2))

/-- Invariant for gadget `k` after committing `Inc[1,2]` and exiting past `x0 + 14`. -/
@[expose] def IncPostState (qs : List ℕ) (k : ℕ) (s : NsmbState) : Prop :=
  let x0 := 16 + 96 * k
  let q := qs[k]?.getD 0
  s.py = 4 ∧ x0 + 14 ≤ s.px ∧ s.px ≤ x0 + 16 ∧
  cIncGoombas k s.goombas = 0 ∧ cDecGoombas k s.goombas = 0 ∧
  s.goombas.count (x0 + 4, 0) = q ∧
  evGad k 0 ∉ s.activeEvents ∧ evGad k 1 ∉ s.activeEvents ∧
  evGad k 3 ∉ s.activeEvents ∧ evGad k 4 ∉ s.activeEvents ∧
  evGad k 9 ∉ s.activeEvents

/-- Invariant for gadget `k` while Mario traverses the `DecNZ` tunnel before committing
`DecNZ[1,2]`. -/
@[expose] def DecPreState (qs : List ℕ) (k : ℕ) (s : NsmbState) : Prop :=
  let x0 := 16 + 96 * k
  let q := qs[k]?.getD 0
  let c40 := s.goombas.count (x0 + 4, 0)
  let cDec := cDecGoombas k s.goombas
  let evs := s.activeEvents
  s.py = 12 ∧ x0 + 76 ≤ s.px ∧ s.px ≤ x0 + 81 ∧
  cIncGoombas k s.goombas = 0 ∧ evGad k 0 ∉ evs ∧ evGad k 1 ∉ evs ∧ evGad k 11 ∉ evs ∧
  ((s.px = x0 + 76 ∧ evGad k 3 ∉ evs ∧ evGad k 4 ∉ evs ∧ cDec = 0 ∧ c40 = q) ∨
   (s.px ≤ x0 + 80 ∧ evGad k 4 ∈ evs ∧ evGad k 5 ∉ evs ∧
     (evGad k 3 ∈ evs ↔ s.px ≤ x0 + 78) ∧ c40 + cDec = q) ∨
   (evGad k 4 ∉ evs ∧ evGad k 5 ∈ evs ∧ (evGad k 3 ∈ evs ↔ s.px ≤ x0 + 78) ∧
     c40 + cDec < q ∧ q ≤ c40 + 2))

/-- Invariant for gadget `k` after committing `DecNZ[1,2]` and exiting past `x0 + 79`. -/
@[expose] def DecPostState (qs : List ℕ) (k : ℕ) (s : NsmbState) : Prop :=
  let x0 := 16 + 96 * k
  let q := qs[k]?.getD 0
  s.py = 12 ∧ x0 + 79 ≤ s.px ∧ s.px ≤ x0 + 81 ∧
  cIncGoombas k s.goombas = 0 ∧ cDecGoombas k s.goombas = 0 ∧
  s.goombas.count (x0 + 4, 0) = q ∧
  evGad k 0 ∉ s.activeEvents ∧ evGad k 1 ∉ s.activeEvents ∧
  evGad k 3 ∉ s.activeEvents ∧ evGad k 4 ∉ s.activeEvents ∧
  evGad k 11 ∉ s.activeEvents

/-- Idle invariant for gadget `k` matching counter `qs[k]` when Mario is outside `k`'s tunnels. -/
@[expose] def GadIdleState (qs : List ℕ) (k : ℕ) (s : NsmbState) : Prop :=
  let x0 := 16 + 96 * k
  cIncGoombas k s.goombas = 0 ∧ cDecGoombas k s.goombas = 0 ∧
  s.goombas.count (x0 + 4, 0) = qs[k]?.getD 0 ∧
  evGad k 0 ∉ s.activeEvents ∧ evGad k 1 ∉ s.activeEvents ∧
  evGad k 3 ∉ s.activeEvents ∧ evGad k 4 ∉ s.activeEvents

/-- Per-gadget Goomba, zone, and chamber invariant for `NsmbSoundInv`. -/
abbrev NsmbGadSoundK (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ)
    (k : ℕ) (s : NsmbState) : Prop :=
  let x0 := 16 + 96 * k
  s.goombas.count (x0 + 1, 1) ≤ 1 ∧ s.goombas.count (x0 + 2, 1) ≤ 1 ∧
  s.goombas.count (x0 + 3, 1) ≤ 1 ∧ s.goombas.count (x0 + 4, 1) ≤ 1 ∧
  s.goombas.count (x0 + 5, 0) ≤ 1 ∧ s.goombas.count (x0 + 6, 0) ≤ 1 ∧
  (evGad k 6 ∈ s.activeEvents ↔ (x0 + 4, 0) ∈ s.goombas) ∧
  (evGad k 7 ∈ s.activeEvents ↔
    (x0 + 2, 1) ∈ s.goombas ∨ (x0 + 3, 1) ∈ s.goombas ∨ (x0 + 4, 1) ∈ s.goombas) ∧
  (evGad k 8 ∈ s.activeEvents ↔
    (x0 + 5, 0) ∈ s.goombas ∨ (x0 + 6, 0) ∈ s.goombas) ∧
  (evGad k 9 ∈ s.activeEvents →
    (s.py = 4 ∧ (s.px = x0 + 8 ∨ s.px = x0 + 9 ∨ s.px = x0 + 10)) ∨
    (s.py < 16 ∧ s.px = x0 + 8 ∧ 4 ≤ s.py) ∨
    (16 ≤ s.py ∧ s.px / 16 = 1 + 6 * k ∧
      let tgt0 := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port .incIn
      s.py / 16 < tgt0 + 1 ∨ (s.py / 16 = tgt0 + 1 ∧ s.py % 16 ≤ 5))) ∧
  (evGad k 10 ∈ s.activeEvents →
    (s.py = 8 ∧ (s.px = x0 + 40 ∨ s.px = x0 + 41 ∨ s.px = x0 + 42 ∨ s.px = x0 + 43)) ∨
    (s.py < 16 ∧ s.px = x0 + 40 ∧ 8 ≤ s.py) ∨
    (16 ≤ s.py ∧ s.px / 16 = 1 + 6 * k + 2 ∧
      let tgt2 := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port .pzIn
      s.py / 16 < tgt2 + 1 ∨ (s.py / 16 = tgt2 + 1 ∧ s.py % 16 ≤ 5))) ∧
  (evGad k 11 ∈ s.activeEvents →
    (s.py = 12 ∧ (s.px = x0 + 72 ∨ s.px = x0 + 73 ∨ s.px = x0 + 74 ∨ s.px = x0 + 75)) ∨
    (s.py < 16 ∧ s.px = x0 + 72 ∧ 12 ≤ s.py) ∨
    (16 ≤ s.py ∧ s.px / 16 = 1 + 6 * k + 4 ∧
      let tgt4 := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port .decNZIn
      s.py / 16 < tgt4 + 1 ∨ (s.py / 16 = tgt4 + 1 ∧ s.py % 16 ≤ 5))) ∧
  (if s.py = 4 ∧ x0 + 11 ≤ s.px ∧ s.px ≤ x0 + 16 then IncPreState qs k s ∨ IncPostState qs k s
   else if s.py = 12 ∧ x0 + 76 ≤ s.px ∧ s.px ≤ x0 + 81 then
     DecPreState qs k s ∨ DecPostState qs k s
   else GadIdleState qs k s)

/-- Global Goomba, zone, and gadget-chamber invariants for `NsmbSoundInv`. -/
@[expose] def NsmbGadSound (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ)
    (s : NsmbState) : Prop :=
  qs.length = prob.system.gadgets.length ∧
  (∀ p ∈ s.goombas, ∃ k < prob.system.gadgets.length, GadGoTile k p) ∧
  (∀ k < prob.system.gadgets.length, NsmbGadSoundK prob qs k s)

/-- Row-0 regions reachable only through downward-oriented port `idx` (`0`, `2`, `4`) of gadget
`k`, ensuring `evPortOW prob k idx` remains cleared prior to re-ascending that port. -/
@[expose] def Row0DownCond (k x y idx : ℕ) : Prop :=
  let x0 := 16 + 96 * k
  (idx = 0 ∧ (x = x0 + 8 ∨ (y = 4 ∧ x0 + 8 ≤ x ∧ x ≤ x0 + 13))) ∨
  (idx = 2 ∧ (x = x0 + 40 ∨ (y = 8 ∧ x0 + 40 ≤ x ∧ x ≤ x0 + 43))) ∨
  (idx = 4 ∧ (x = x0 + 72 ∨ (y = 12 ∧ x0 + 72 ≤ x ∧ x ≤ x0 + 78)))

/-- Grid regions reachable only through downward-oriented port `idx` (`0`, `2`, `4`) of gadget
`k`, restricted to the port top below `ly = 6` and the vertical channel of crossover cells. -/
@[expose] def GridDownCond (prob : ReachProblem ℕ IncDecNZPZLoc) (k idx x y : ℕ)
    (evs : List ℕ) : Prop :=
  let c := 1 + 6 * k + idx
  let r := y / 16
  let lx := x % 16
  let ly := y % 16
  let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
  16 ≤ y ∧ x / 16 = c ∧
    ((r = tgt + 1 ∧ ly ≤ 5) ∨
      (r < tgt + 1 ∧
        ((lx = 8 ∧ (ly = 0 ∨ ly = 15)) ∨
          (((lx = 8 ∧ 1 ≤ ly ∧ ly ≤ 14) ∨ (ly = 8 ∧ 3 ≤ lx ∧ lx ≤ 12)) ∧
            evXover prob c r ∈ evs))))

/-- Unfolding equation for `cIncGoombas`. -/
theorem cIncGoombas_eq (k : ℕ) (gs : List (ℕ × ℕ)) :
    cIncGoombas k gs =
      let x0 := 16 + 96 * k
      gs.count (x0 + 2, 1) + gs.count (x0 + 3, 1) + gs.count (x0 + 4, 1) := rfl

/-- Unfolding equation for `cDecGoombas`. -/
theorem cDecGoombas_eq (k : ℕ) (gs : List (ℕ × ℕ)) :
    cDecGoombas k gs =
      let x0 := 16 + 96 * k
      gs.count (x0 + 5, 0) + gs.count (x0 + 6, 0) := rfl

/-- Unfolding equation for `IncPreState`. -/
theorem IncPreState_eq (qs : List ℕ) (k : ℕ) (s : NsmbState) :
    IncPreState qs k s =
      (let x0 := 16 + 96 * k
       let q := qs[k]?.getD 0
       let c40 := s.goombas.count (x0 + 4, 0)
       let cInc := cIncGoombas k s.goombas
       let evs := s.activeEvents
       s.py = 4 ∧ x0 + 11 ≤ s.px ∧ s.px ≤ x0 + 16 ∧
       cDecGoombas k s.goombas = 0 ∧ evGad k 3 ∉ evs ∧ evGad k 4 ∉ evs ∧ evGad k 9 ∉ evs ∧
       ((s.px = x0 + 11 ∧ evGad k 0 ∉ evs ∧ evGad k 1 ∉ evs ∧ cInc = 0 ∧ c40 = q) ∨
        (s.px ≤ x0 + 15 ∧ evGad k 1 ∈ evs ∧ evGad k 2 ∉ evs ∧
          (evGad k 0 ∈ evs ↔ s.px ≤ x0 + 13) ∧ s.goombas.count (x0 + 4, 1) = 0 ∧ c40 = q) ∨
        (evGad k 1 ∉ evs ∧ evGad k 2 ∈ evs ∧ (evGad k 0 ∈ evs ↔ s.px ≤ x0 + 13) ∧
          q ≤ c40 ∧ 1 ≤ cInc + (c40 - q) ∧ cInc + (c40 - q) ≤ 2))) := rfl

/-- Unfolding equation for `IncPostState`. -/
theorem IncPostState_eq (qs : List ℕ) (k : ℕ) (s : NsmbState) :
    IncPostState qs k s =
      (let x0 := 16 + 96 * k
       let q := qs[k]?.getD 0
       s.py = 4 ∧ x0 + 14 ≤ s.px ∧ s.px ≤ x0 + 16 ∧
       cIncGoombas k s.goombas = 0 ∧ cDecGoombas k s.goombas = 0 ∧
       s.goombas.count (x0 + 4, 0) = q ∧
       evGad k 0 ∉ s.activeEvents ∧ evGad k 1 ∉ s.activeEvents ∧
       evGad k 3 ∉ s.activeEvents ∧ evGad k 4 ∉ s.activeEvents ∧
       evGad k 9 ∉ s.activeEvents) := rfl

/-- Unfolding equation for `DecPreState`. -/
theorem DecPreState_eq (qs : List ℕ) (k : ℕ) (s : NsmbState) :
    DecPreState qs k s =
      (let x0 := 16 + 96 * k
       let q := qs[k]?.getD 0
       let c40 := s.goombas.count (x0 + 4, 0)
       let cDec := cDecGoombas k s.goombas
       let evs := s.activeEvents
       s.py = 12 ∧ x0 + 76 ≤ s.px ∧ s.px ≤ x0 + 81 ∧
       cIncGoombas k s.goombas = 0 ∧ evGad k 0 ∉ evs ∧ evGad k 1 ∉ evs ∧ evGad k 11 ∉ evs ∧
       ((s.px = x0 + 76 ∧ evGad k 3 ∉ evs ∧ evGad k 4 ∉ evs ∧ cDec = 0 ∧ c40 = q) ∨
        (s.px ≤ x0 + 80 ∧ evGad k 4 ∈ evs ∧ evGad k 5 ∉ evs ∧
          (evGad k 3 ∈ evs ↔ s.px ≤ x0 + 78) ∧ c40 + cDec = q) ∨
        (evGad k 4 ∉ evs ∧ evGad k 5 ∈ evs ∧ (evGad k 3 ∈ evs ↔ s.px ≤ x0 + 78) ∧
          c40 + cDec < q ∧ q ≤ c40 + 2))) := rfl

/-- Unfolding equation for `DecPostState`. -/
theorem DecPostState_eq (qs : List ℕ) (k : ℕ) (s : NsmbState) :
    DecPostState qs k s =
      (let x0 := 16 + 96 * k
       let q := qs[k]?.getD 0
       s.py = 12 ∧ x0 + 79 ≤ s.px ∧ s.px ≤ x0 + 81 ∧
       cIncGoombas k s.goombas = 0 ∧ cDecGoombas k s.goombas = 0 ∧
       s.goombas.count (x0 + 4, 0) = q ∧
       evGad k 0 ∉ s.activeEvents ∧ evGad k 1 ∉ s.activeEvents ∧
       evGad k 3 ∉ s.activeEvents ∧ evGad k 4 ∉ s.activeEvents ∧
       evGad k 11 ∉ s.activeEvents) := rfl

/-- Unfolding equation for `GadIdleState`. -/
theorem GadIdleState_eq (qs : List ℕ) (k : ℕ) (s : NsmbState) :
    GadIdleState qs k s =
      (let x0 := 16 + 96 * k
       cIncGoombas k s.goombas = 0 ∧ cDecGoombas k s.goombas = 0 ∧
       s.goombas.count (x0 + 4, 0) = qs[k]?.getD 0 ∧
       evGad k 0 ∉ s.activeEvents ∧ evGad k 1 ∉ s.activeEvents ∧
       evGad k 3 ∉ s.activeEvents ∧ evGad k 4 ∉ s.activeEvents) := rfl

/-- Unfolding equation for `GridDownCond`. -/
theorem GridDownCond_eq (prob : ReachProblem ℕ IncDecNZPZLoc) (k idx x y : ℕ)
    (evs : List ℕ) :
    GridDownCond prob k idx x y evs =
      (let c := 1 + 6 * k + idx
       let r := y / 16
       let lx := x % 16
       let ly := y % 16
       let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
       16 ≤ y ∧ x / 16 = c ∧
         ((r = tgt + 1 ∧ ly ≤ 5) ∨
           (r < tgt + 1 ∧
             ((lx = 8 ∧ (ly = 0 ∨ ly = 15)) ∨
               (((lx = 8 ∧ 1 ≤ ly ∧ ly ≤ 14) ∨ (ly = 8 ∧ 3 ≤ lx ∧ lx ≤ 12)) ∧
                 evXover prob c r ∈ evs))))) := rfl

/-- Abstract-vertex and one-way/crossover invariant for Mario's position in `compileToNsmb`. -/
@[expose] def NsmbLocSound (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (v : ℕ)
    (s : NsmbState) : Prop :=
  v < maxVertexBound prob ∧
  4 ≤ s.py ∧ s.px < 16 * (nsmbColsMax prob + 1) ∧ s.py < 16 * (maxVertexBound prob + 1) ∧
  (∀ k < prob.system.gadgets.length, ∀ idx < 6,
    let x0 := 16 + 96 * k
    let c := 1 + 6 * k + idx
    let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
    (nsmbIdxIsDown idx = true →
      ((s.py < 16 ∧ Row0DownCond k s.px s.py idx) ∨
        GridDownCond prob k idx s.px s.py s.activeEvents) →
      evPortOW prob k idx ∉ s.activeEvents) ∧
    (nsmbIdxIsDown idx = false →
      evPortOW prob k idx ∈ s.activeEvents →
      (s.py < 16 ∧
        ((idx = 1 ∧ s.py = 4 ∧ x0 + 14 ≤ s.px ∧ s.px ≤ x0 + 24) ∨
         (idx = 3 ∧ s.py = 8 ∧ x0 + 44 ≤ s.px ∧ s.px ≤ x0 + 56) ∨
         (idx = 5 ∧ s.py = 12 ∧ x0 + 79 ≤ s.px ∧ s.px ≤ x0 + 88) ∨
         s.px = 16 * c + 8)) ∨
        (16 ≤ s.py ∧ s.px / 16 = c ∧ (s.py / 16 ≤ tgt ∨
          (s.py / 16 = tgt + 1 ∧ s.py % 16 ≤ 6))))) ∧
  if s.py < 16 then
    1 ≤ s.px / 16 ∧ s.px / 16 ≤ 6 * prob.system.gadgets.length ∧
    let k := (s.px / 16 - 1) / 6
    let gx := s.px - (16 + 96 * k)
    let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
    ((gx = 8 ∧ 4 ≤ s.py) ∧ v = g.port .incIn) ∨
    (s.py = 4 ∧ 9 ≤ gx ∧ gx ≤ 13 ∧ v = g.port .incIn ∧
      (gx = 10 → evGad k 9 ∈ s.activeEvents)) ∨
    (s.py = 4 ∧ 14 ≤ gx ∧ gx ≤ 16 ∧
      ((v = g.port .incIn ∧ IncPreState qs k s) ∨
       (v = g.port .incOut ∧ IncPostState qs k s))) ∨
    (((s.py = 4 ∧ 17 ≤ gx ∧ gx ≤ 24) ∨ (4 < s.py ∧ gx = 24)) ∧ v = g.port .incOut) ∨
    (8 ≤ s.py ∧ gx = 40 ∧ v = g.port .pzIn) ∨
    (s.py = 8 ∧ 41 ≤ gx ∧ gx ≤ 43 ∧ v = g.port .pzIn ∧ qs[k]?.getD 0 = 0 ∧
      (gx = 43 → evGad k 10 ∈ s.activeEvents)) ∨
    (((s.py = 8 ∧ 44 ≤ gx ∧ gx ≤ 56) ∨ (8 < s.py ∧ gx = 56)) ∧ v = g.port .pzOut) ∨
    (((12 ≤ s.py ∧ gx = 72) ∨ (s.py = 12 ∧ 72 ≤ gx ∧ gx ≤ 78)) ∧ v = g.port .decNZIn ∧
      (gx = 75 → evGad k 11 ∈ s.activeEvents)) ∨
    (s.py = 12 ∧ 79 ≤ gx ∧ gx ≤ 81 ∧
      ((v = g.port .decNZIn ∧ DecPreState qs k s) ∨
       (v = g.port .decNZOut ∧ DecPostState qs k s))) ∨
    (((s.py = 12 ∧ 82 ≤ gx ∧ gx ≤ 88) ∨ (12 < s.py ∧ gx = 88)) ∧ v = g.port .decNZOut)
  else
    let c := s.px / 16
    let r := s.py / 16
    let lx := s.px % 16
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
        (ly = 8 ∨ (lx = 8 ∧ ly ≤ 7 ∧ (ly = 6 → evPortOW prob k idx ∈ s.activeEvents)))
      else
        ((idx = 0 → evGad k 9 ∈ s.activeEvents → v = tgt) ∧
          (idx = 2 → evGad k 10 ∈ s.activeEvents → v = tgt) ∧
          (idx = 4 → evGad k 11 ∈ s.activeEvents → v = tgt) ∧
          (nsmbIdxIsDown idx = false → evPortOW prob k idx ∈ s.activeEvents → v = tgt)) ∧
        (((ly = 8 ∧ (lx = 0 ∨ lx = 15)) ∧ v = v_row) ∨
        (((ly = 8 ∧ 1 ≤ lx ∧ lx ≤ 14) ∨ (lx = 8 ∧ 3 ≤ ly ∧ ly ≤ 12)) ∧
          evXover prob c r ∉ s.activeEvents ∧ v = v_row) ∨
        ((lx = 8 ∧ (ly = 0 ∨ ly = 15)) ∧ v = tgt) ∨
        (((lx = 8 ∧ 1 ≤ ly ∧ ly ≤ 14) ∨ (ly = 8 ∧ 3 ≤ lx ∧ lx ≤ 12)) ∧
          evXover prob c r ∈ s.activeEvents ∧ v = tgt))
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
            evXover prob c r ∉ s.activeEvents ∧ v = v_row) ∨
          ((lx = 8 ∧ (ly = 0 ∨ ly = 15)) ∧ v = lo) ∨
          (((lx = 8 ∧ 1 ≤ ly ∧ ly ≤ 14) ∨ (ly = 8 ∧ 3 ≤ lx ∧ lx ≤ 12)) ∧
            evXover prob c r ∈ s.activeEvents ∧ v = lo)
        else if v_row = hi then (ly = 8 ∧ v = hi) ∨ (lx = 8 ∧ ly ≤ 7 ∧ v = lo)
        else (ly = 8 ∧ v = v_row)
      else (ly = 8 ∧ v = v_row)

/-- Full soundness simulation invariant for `compileToNsmb`. -/
@[expose] def NsmbSoundInv (prob : ReachProblem ℕ IncDecNZPZLoc) (s : NsmbState) : Prop :=
  ∃ qs : List ℕ, ∃ v : ℕ,
    SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
      (prob.system.initConfig prob.start) ⟨qs, v⟩ ∧
    NsmbGadSound prob qs s ∧ NsmbLocSound prob qs v s

theorem nsmbSoundInv_init (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc) :
    NsmbSoundInv prob (nsmbInitState (compileToNsmb game prob)) := by
  let qs0 := prob.system.gadgets.map GadgetInst.init
  refine ⟨qs0, prob.start, Relation.ReflTransGen.refl, ?_, ?_⟩
  · have hrest := goodRest_init game prob
    rcases hrest with ⟨_, hlen, hpx, hpy, hcnt, hmem, hev⟩
    refine ⟨hlen, fun p hp => ?_, fun k hk => ?_⟩
    · rcases hmem p hp with ⟨k, hk, rfl⟩
      exact ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · have hnot40 : ∀ {x y : ℕ}, (∀ k' : ℕ, x ≠ 16 + 96 * k' + 4) ∨ y ≠ 0 →
          (nsmbInitState (compileToNsmb game prob)).goombas.count (x, y) = 0 := by
        intro x y hne
        rw [List.count_eq_zero]
        intro hm
        rcases hmem (x, y) hm with ⟨k', _, heq⟩
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        rcases hne with hne | hne
        · exact hne k' h1
        · exact hne h2
      have hnon : ∀ slot ∈ [9, 10, 11],
          evGad k slot ∉ (nsmbInitState (compileToNsmb game prob)).activeEvents := by
        intro slot hsl
        simp only [nsmbInitState_eq, compileToNsmb_eq]
        rw [mem_syncZones_of_ne]
        · simp
        · intro z hz heq
          obtain ⟨k', _, hz'⟩ := zones_ev_in_slots game prob hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
          have hs9 : slot < 12 := by rcases hsl with rfl | rfl | rfl <;> omega
          rcases hz' with h | h | h <;> rw [h] at heq
          · have hij := evGad_inj hs9 (by omega) heq.symm
            rcases hsl with rfl | rfl | rfl <;> omega
          · have hij := evGad_inj hs9 (by omega) heq.symm
            rcases hsl with rfl | rfl | rfl <;> omega
          · have hij := evGad_inj hs9 (by omega) heq.symm
            rcases hsl with rfl | rfl | rfl <;> omega
      have hif1 : ¬((nsmbInitState (compileToNsmb game prob)).py = 4 ∧
            16 + 96 * k + 11 ≤ (nsmbInitState (compileToNsmb game prob)).px ∧
            (nsmbInitState (compileToNsmb game prob)).px ≤ 16 + 96 * k + 16) := by
        rw [hpy]; omega
      have hif2 : ¬((nsmbInitState (compileToNsmb game prob)).py = 12 ∧
            16 + 96 * k + 76 ≤ (nsmbInitState (compileToNsmb game prob)).px ∧
            (nsmbInitState (compileToNsmb game prob)).px ≤ 16 + 96 * k + 81) := by
        rw [hpy]; omega
      have hevk := hev k hk
      refine ⟨by rw [hnot40 (Or.inr (by omega))]; omega,
        by rw [hnot40 (Or.inr (by omega))]; omega,
        by rw [hnot40 (Or.inr (by omega))]; omega,
        by rw [hnot40 (Or.inr (by omega))]; omega,
        by rw [hnot40 (Or.inl (fun _ => by omega))]; omega,
        by rw [hnot40 (Or.inl (fun _ => by omega))]; omega,
        ?_, ?_, ?_,
        fun hm => False.elim (hnon 9 (by simp) hm),
        fun hm => False.elim (hnon 10 (by simp) hm),
        fun hm => False.elim (hnon 11 (by simp) hm), ?_⟩
      · rw [hevk.2.2.2.2.2.2, ← hcnt k hk, List.count_pos_iff]
      · constructor
        · intro hm; exact absurd hm hevk.2.2.2.2.1
        · rintro (hm | hm | hm) <;> rcases hmem _ hm with ⟨_, _, heq⟩ <;>
            have h2 := (Prod.mk.inj heq).2 <;> omega
      · constructor
        · intro hm; exact absurd hm hevk.2.2.2.2.2.1
        · rintro (hm | hm) <;> rcases hmem _ hm with ⟨_, _, heq⟩ <;>
            have h1 := (Prod.mk.inj heq).1 <;> omega
      · split_ifs
        refine ⟨by dsimp [cIncGoombas]
                   rw [hnot40 (Or.inr (by omega)), hnot40 (Or.inr (by omega)),
                     hnot40 (Or.inr (by omega))],
          by dsimp [cDecGoombas]
             rw [hnot40 (Or.inl (fun _ => by omega)), hnot40 (Or.inl (fun _ => by omega))],
          hcnt k hk, hevk.1, hevk.2.1, hevk.2.2.1, hevk.2.2.2.1⟩
  · have hs0 : (nsmbInitState (compileToNsmb game prob)).px = 8 ∧
        (nsmbInitState (compileToNsmb game prob)).py = 16 * (prob.start + 1) + 8 := ⟨rfl, rfl⟩
    refine ⟨lt_maxVertexBound_start prob, by omega, by simp only [nsmbColsMax_eq]; omega,
      by have := lt_maxVertexBound_start prob; omega, ?_, ?_⟩
    · intro k hk idx hi
      have hpow : evPortOW prob k idx ∉ (nsmbInitState (compileToNsmb game prob)).activeEvents := by
        simp only [nsmbInitState_eq, compileToNsmb_eq]
        rw [mem_syncZones_of_ne]
        · simp
        · intro z hz heq
          obtain ⟨k', _, hz'⟩ := zones_ev_in_slots game prob hz
          rcases hz' with h | h | h <;> rw [h] at heq
          · exact evGad_ne_evPortOW prob (by omega) (by omega) k idx heq
          · exact evGad_ne_evPortOW prob (by omega) (by omega) k idx heq
          · exact evGad_ne_evPortOW prob (by omega) (by omega) k idx heq
      exact ⟨fun _ _ => hpow, fun _ hm => False.elim (hpow hm)⟩
    · split_ifs with hlt
      · exfalso; rw [hs0.2] at hlt; omega
      · simp only [hs0.1, hs0.2, show 8 / 16 = 0 by omega, ↓reduceIte]
        refine ⟨by omega, by omega, by omega⟩

theorem nsmbSoundInv_goal (_game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc) (s : NsmbState)
    (hinv : NsmbSoundInv prob s) (hx : s.px = 8)
    (hy : s.py = 16 * (prob.goal + 1) + 8) :
    GadgetReach (incDecNZPZInterval 1 2 1 2) prob := by
  rcases hinv with ⟨qs, v, hr, _, hloc⟩
  have hge16 : ¬(s.py < 16) := by omega
  have hloc' := hloc.2.2.2.2.2
  simp only [hge16, ↓reduceIte] at hloc'
  simp only [hx, hy, show 8 / 16 = 0 by omega, ↓reduceIte] at hloc'
  have hv : v = prob.goal := by rw [hloc'.2.2]; omega
  subst hv
  exact ⟨qs, hr⟩

/-! ### Preservation under Spawn and Enemy Steps -/

private theorem gadGoTile_bounds {k : ℕ} {p : ℕ × ℕ} (h : GadGoTile k p) :
    16 + 96 * k + 1 ≤ p.1 ∧ p.1 ≤ 16 + 96 * k + 6 ∧ p.2 ≤ 1 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩

theorem nsmbSoundInv_spawn (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (s : NsmbState) (p : ℕ × ℕ) (hinv : NsmbSoundInv prob s)
    (hsp : p ∈ (compileToNsmb game prob).spawners) (hfreeG : p ∉ s.goombas)
    (_hfreeP : p ≠ (s.px, s.py)) (_hopen : nsmbTileBlocking (compileToNsmb game prob)
      s.activeEvents p = false) :
    NsmbSoundInv prob (NsmbState.mk s.px s.py (p :: s.goombas)
      (syncZones (compileToNsmb game prob).zones (p :: s.goombas) s.activeEvents)) := by
  rcases hinv with ⟨qs, v, hr, hgad, hloc⟩
  simp only [compileToNsmb_eq] at hsp
  simp only [List.mem_map, List.mem_range] at hsp
  rcases hsp with ⟨k₀, hk₀, rfl⟩
  let gs' := (16 + 96 * k₀ + 1, 1) :: s.goombas
  let evs' := syncZones (compileToNsmb game prob).zones gs' s.activeEvents
  change NsmbSoundInv prob (NsmbState.mk s.px s.py gs' evs')
  have hnonZ : ∀ ev : ℕ, (∀ k < prob.system.gadgets.length,
      ev ≠ evGad k 6 ∧ ev ≠ evGad k 7 ∧ ev ≠ evGad k 8) →
      (ev ∈ evs' ↔ ev ∈ s.activeEvents) :=
    fun ev hne => mem_syncZones_nonGadZone game prob gs' s.activeEvents ev hne
  have hevNe : ∀ (k s' : ℕ), s' < 12 → s' ≠ 6 → s' ≠ 7 → s' ≠ 8 →
      ∀ k' < prob.system.gadgets.length,
        evGad k s' ≠ evGad k' 6 ∧ evGad k s' ≠ evGad k' 7 ∧ evGad k s' ≠ evGad k' 8 := by
    intro k s' hs h6 h7 h8 k' _
    refine ⟨fun h => h6 (evGad_inj hs (by omega) h).2,
      fun h => h7 (evGad_inj hs (by omega) h).2,
      fun h => h8 (evGad_inj hs (by omega) h).2⟩
  refine ⟨qs, v, hr, ?_, ?_⟩
  · refine ⟨hgad.1, fun q hq => ?_, fun k hk => ?_⟩
    · dsimp only [gs'] at hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨k₀, hk₀, Or.inl rfl⟩
      · exact hgad.2.1 q hq
    · have hkold := hgad.2.2 k hk
      have hze := mem_syncZones_gad_zone_eval game prob gs' s.activeEvents hk
      have hev0 : evGad k 0 ∈ evs' ↔ evGad k 0 ∈ s.activeEvents :=
        hnonZ _ (hevNe k 0 (by omega) (by omega) (by omega) (by omega))
      have hev1 : evGad k 1 ∈ evs' ↔ evGad k 1 ∈ s.activeEvents :=
        hnonZ _ (hevNe k 1 (by omega) (by omega) (by omega) (by omega))
      have hev2 : evGad k 2 ∈ evs' ↔ evGad k 2 ∈ s.activeEvents :=
        hnonZ _ (hevNe k 2 (by omega) (by omega) (by omega) (by omega))
      have hev3 : evGad k 3 ∈ evs' ↔ evGad k 3 ∈ s.activeEvents :=
        hnonZ _ (hevNe k 3 (by omega) (by omega) (by omega) (by omega))
      have hev4 : evGad k 4 ∈ evs' ↔ evGad k 4 ∈ s.activeEvents :=
        hnonZ _ (hevNe k 4 (by omega) (by omega) (by omega) (by omega))
      have hev5 : evGad k 5 ∈ evs' ↔ evGad k 5 ∈ s.activeEvents :=
        hnonZ _ (hevNe k 5 (by omega) (by omega) (by omega) (by omega))
      have hev9 : evGad k 9 ∈ evs' ↔ evGad k 9 ∈ s.activeEvents :=
        hnonZ _ (hevNe k 9 (by omega) (by omega) (by omega) (by omega))
      have hev10 : evGad k 10 ∈ evs' ↔ evGad k 10 ∈ s.activeEvents :=
        hnonZ _ (hevNe k 10 (by omega) (by omega) (by omega) (by omega))
      have hev11 : evGad k 11 ∈ evs' ↔ evGad k 11 ∈ s.activeEvents :=
        hnonZ _ (hevNe k 11 (by omega) (by omega) (by omega) (by omega))
      have hcntNe : ∀ gx gy : ℕ, gx ≤ 6 → (gx ≠ 1 ∨ gy ≠ 1 ∨ k ≠ k₀) →
          gs'.count (16 + 96 * k + gx, gy) = s.goombas.count (16 + 96 * k + gx, gy) := by
        intro gx gy hgx hne
        have hneq : (16 + 96 * k₀ + 1, 1) ≠ (16 + 96 * k + gx, gy) := by
          intro h; have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
          rcases hne with hne | hne | hne <;> omega
        simp [gs', List.count_cons, beq_false_of_ne hneq]
      have hcnt11 : gs'.count (16 + 96 * k + 1, 1) ≤ 1 := by
        by_cases he : k = k₀
        · subst he; have hc0 : s.goombas.count (16 + 96 * k + 1, 1) = 0 :=
            List.count_eq_zero.2 hfreeG
          simp [gs', hc0]
        · rw [hcntNe 1 1 (by omega) (Or.inr (Or.inr he))]; exact hkold.1
      have hcInc : cIncGoombas k gs' = cIncGoombas k s.goombas := by
        dsimp [cIncGoombas]
        rw [hcntNe 2 1 (by omega) (Or.inl (by omega)), hcntNe 3 1 (by omega) (Or.inl (by omega)),
          hcntNe 4 1 (by omega) (Or.inl (by omega))]
      have hcDec : cDecGoombas k gs' = cDecGoombas k s.goombas := by
        dsimp [cDecGoombas]
        rw [hcntNe 5 0 (by omega) (Or.inl (by omega)), hcntNe 6 0 (by omega) (Or.inl (by omega))]
      have hc40 : gs'.count (16 + 96 * k + 4, 0) = s.goombas.count (16 + 96 * k + 4, 0) :=
        hcntNe 4 0 (by omega) (Or.inl (by omega))
      have hc41 : gs'.count (16 + 96 * k + 4, 1) = s.goombas.count (16 + 96 * k + 4, 1) :=
        hcntNe 4 1 (by omega) (Or.inl (by omega))
      refine ⟨hcnt11,
        by rw [hcntNe 2 1 (by omega) (Or.inl (by omega))]; exact hkold.2.1,
        by rw [hcntNe 3 1 (by omega) (Or.inl (by omega))]; exact hkold.2.2.1,
        by rw [hc41]; exact hkold.2.2.2.1,
        by rw [hcntNe 5 0 (by omega) (Or.inl (by omega))]; exact hkold.2.2.2.2.1,
        by rw [hcntNe 6 0 (by omega) (Or.inl (by omega))]; exact hkold.2.2.2.2.2.1,
        hze.1, hze.2.1, hze.2.2,
        fun hm => hkold.2.2.2.2.2.2.2.2.2.1 (hev9.1 hm),
        fun hm => hkold.2.2.2.2.2.2.2.2.2.2.1 (hev10.1 hm),
        fun hm => hkold.2.2.2.2.2.2.2.2.2.2.2.1 (hev11.1 hm), ?_⟩
      have hkrest := hkold.2.2.2.2.2.2.2.2.2.2.2.2
      dsimp only at hkrest ⊢
      split_ifs at hkrest ⊢
      · rcases hkrest with hpre | hpost
        · left; dsimp [IncPreState] at hpre ⊢
          rw [hcDec, hcInc, hc40, hc41, hev0, hev1, hev2, hev3, hev4, hev9]
          exact hpre
        · right; dsimp [IncPostState] at hpost ⊢
          rw [hcInc, hcDec, hc40, hev0, hev1, hev3, hev4, hev9]
          exact hpost
      · rcases hkrest with hpre | hpost
        · left; dsimp [DecPreState] at hpre ⊢
          rw [hcInc, hcDec, hc40, hev0, hev1, hev3, hev4, hev5, hev11]
          exact hpre
        · right; dsimp [DecPostState] at hpost ⊢
          rw [hcInc, hcDec, hc40, hev0, hev1, hev3, hev4, hev11]
          exact hpost
      · dsimp [GadIdleState] at hkrest ⊢
        rw [hcInc, hcDec, hc40, hev0, hev1, hev3, hev4]
        exact hkrest
  · have hportOW : ∀ k < prob.system.gadgets.length, ∀ idx < 6,
        (evPortOW prob k idx ∈ evs' ↔ evPortOW prob k idx ∈ s.activeEvents) := by
      intro k hk idx hi
      exact hnonZ _ fun k' hk' => ⟨(evGad_ne_evPortOW prob hk' (by omega) k idx).symm,
        (evGad_ne_evPortOW prob hk' (by omega) k idx).symm,
        (evGad_ne_evPortOW prob hk' (by omega) k idx).symm⟩
    have hxov : ∀ c r : ℕ, (evXover prob c r ∈ evs' ↔ evXover prob c r ∈ s.activeEvents) := by
      intro c r
      exact hnonZ _ fun k' hk' => ⟨(evGad_ne_evXover prob hk' (by omega) c r).symm,
        (evGad_ne_evXover prob hk' (by omega) c r).symm,
        (evGad_ne_evXover prob hk' (by omega) c r).symm⟩
    have hev9 : ∀ k < prob.system.gadgets.length,
        (evGad k 9 ∈ evs' ↔ evGad k 9 ∈ s.activeEvents) :=
      fun k _ => hnonZ _ (hevNe k 9 (by omega) (by omega) (by omega) (by omega))
    have hev10 : ∀ k < prob.system.gadgets.length,
        (evGad k 10 ∈ evs' ↔ evGad k 10 ∈ s.activeEvents) :=
      fun k _ => hnonZ _ (hevNe k 10 (by omega) (by omega) (by omega) (by omega))
    have hev11 : ∀ k < prob.system.gadgets.length,
        (evGad k 11 ∈ evs' ↔ evGad k 11 ∈ s.activeEvents) :=
      fun k _ => hnonZ _ (hevNe k 11 (by omega) (by omega) (by omega) (by omega))
    refine ⟨hloc.1, hloc.2.1, hloc.2.2.1, hloc.2.2.2.1, ?_, ?_⟩
    · intro k hk idx hi
      rw [hportOW k hk idx hi]
      simpa only [GridDownCond, hxov] using hloc.2.2.2.2.1 k hk idx hi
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
          rw [hev9 _ (by omega)]; exact h.2.2.2.2 hgx
        · right; right; left
          have hcInc' : cIncGoombas ((s.px / 16 - 1) / 6) gs' =
              cIncGoombas ((s.px / 16 - 1) / 6) s.goombas := by
            dsimp [cIncGoombas]
            have hne1 : (16 + 96 * k₀ + 1, 1) ≠ (16 + 96 * ((s.px / 16 - 1) / 6) + 2, 1) := by
              intro eq; have := (Prod.mk.inj eq).1; omega
            have hne2 : (16 + 96 * k₀ + 1, 1) ≠ (16 + 96 * ((s.px / 16 - 1) / 6) + 3, 1) := by
              intro eq; have := (Prod.mk.inj eq).1; omega
            have hne3 : (16 + 96 * k₀ + 1, 1) ≠ (16 + 96 * ((s.px / 16 - 1) / 6) + 4, 1) := by
              intro eq; have := (Prod.mk.inj eq).1; omega
            simp [gs', List.count_cons, beq_false_of_ne hne1, beq_false_of_ne hne2,
              beq_false_of_ne hne3]
          have hcDec' : cDecGoombas ((s.px / 16 - 1) / 6) gs' =
              cDecGoombas ((s.px / 16 - 1) / 6) s.goombas := by
            dsimp [cDecGoombas]
            simp [gs']
          have hc40' : gs'.count (16 + 96 * ((s.px / 16 - 1) / 6) + 4, 0) =
              s.goombas.count (16 + 96 * ((s.px / 16 - 1) / 6) + 4, 0) := by
            simp [gs']
          have hc41' : gs'.count (16 + 96 * ((s.px / 16 - 1) / 6) + 4, 1) =
              s.goombas.count (16 + 96 * ((s.px / 16 - 1) / 6) + 4, 1) := by
            have hne : (16 + 96 * k₀ + 1, 1) ≠ (16 + 96 * ((s.px / 16 - 1) / 6) + 4, 1) := by
              intro eq; have := (Prod.mk.inj eq).1; omega
            simp [gs', List.count_cons, beq_false_of_ne hne]
          refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
          rcases h.2.2.2 with ⟨hv, hpre⟩ | ⟨hv, hpost⟩
          · left; refine ⟨hv, ?_⟩
            dsimp [IncPreState] at hpre ⊢
            rw [hcDec', hcInc', hc40', hc41',
              hnonZ _ (hevNe _ 0 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 1 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 2 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 3 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 4 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 9 (by omega) (by omega) (by omega) (by omega))]
            exact hpre
          · right; refine ⟨hv, ?_⟩
            dsimp [IncPostState] at hpost ⊢
            rw [hcInc', hcDec', hc40',
              hnonZ _ (hevNe _ 0 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 1 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 3 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 4 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 9 (by omega) (by omega) (by omega) (by omega))]
            exact hpost
        · right; right; right; left; exact h
        · right; right; right; right; left; exact h
        · right; right; right; right; right; left
          refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hgx => ?_⟩
          rw [hev10 _ (by omega)]; exact h.2.2.2.2.2 hgx
        · right; right; right; right; right; right; left; exact h
        · right; right; right; right; right; right; right; left
          refine ⟨h.1, h.2.1, fun hgx => ?_⟩
          rw [hev11 _ (by omega)]; exact h.2.2 hgx
        · right; right; right; right; right; right; right; right; left
          have hcInc' : cIncGoombas ((s.px / 16 - 1) / 6) gs' =
              cIncGoombas ((s.px / 16 - 1) / 6) s.goombas := by
            dsimp [cIncGoombas]
            have hne1 : (16 + 96 * k₀ + 1, 1) ≠ (16 + 96 * ((s.px / 16 - 1) / 6) + 2, 1) := by
              intro eq; have := (Prod.mk.inj eq).1; omega
            have hne2 : (16 + 96 * k₀ + 1, 1) ≠ (16 + 96 * ((s.px / 16 - 1) / 6) + 3, 1) := by
              intro eq; have := (Prod.mk.inj eq).1; omega
            have hne3 : (16 + 96 * k₀ + 1, 1) ≠ (16 + 96 * ((s.px / 16 - 1) / 6) + 4, 1) := by
              intro eq; have := (Prod.mk.inj eq).1; omega
            simp [gs', List.count_cons, beq_false_of_ne hne1, beq_false_of_ne hne2,
              beq_false_of_ne hne3]
          have hcDec' : cDecGoombas ((s.px / 16 - 1) / 6) gs' =
              cDecGoombas ((s.px / 16 - 1) / 6) s.goombas := by
            dsimp [cDecGoombas]
            simp [gs']
          have hc40' : gs'.count (16 + 96 * ((s.px / 16 - 1) / 6) + 4, 0) =
              s.goombas.count (16 + 96 * ((s.px / 16 - 1) / 6) + 4, 0) := by
            simp [gs']
          refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
          rcases h.2.2.2 with ⟨hv, hpre⟩ | ⟨hv, hpost⟩
          · left; refine ⟨hv, ?_⟩
            dsimp [DecPreState] at hpre ⊢
            rw [hcInc', hcDec', hc40',
              hnonZ _ (hevNe _ 0 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 1 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 3 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 4 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 5 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 11 (by omega) (by omega) (by omega) (by omega))]
            exact hpre
          · right; refine ⟨hv, ?_⟩
            dsimp [DecPostState] at hpost ⊢
            rw [hcInc', hcDec', hc40',
              hnonZ _ (hevNe _ 0 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 1 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 3 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 4 (by omega) (by omega) (by omega) (by omega)),
              hnonZ _ (hevNe _ 11 (by omega) (by omega) (by omega) (by omega))]
            exact hpost
        · right; right; right; right; right; right; right; right; right; exact h
      · simp only [hpy16, ↓reduceIte] at hloc' ⊢
        split_ifs at hloc' ⊢
        · exact hloc'
        · exact hloc'
        · exact hloc'
        · rw [hportOW ((s.px / 16 - 1) / 6) (by omega) ((s.px / 16 - 1) % 6)
            (Nat.mod_lt _ (by omega))]
          exact hloc'
        · rw [hev9 _ (by omega), hev10 _ (by omega), hev11 _ (by omega),
            hportOW _ (by omega) _ (Nat.mod_lt _ (by omega)), hxov (s.px / 16) (s.py / 16)]
          exact hloc'
        · exact hloc'
        · rw [hxov (s.px / 16) (s.py / 16)]
          exact hloc'
        · exact hloc'
        · exact hloc'
        · exact hloc'

end NsmbSoundnessHelpers

end Papers.arxiv_2405_10546
