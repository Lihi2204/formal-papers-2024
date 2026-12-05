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

public import Papers.arxiv_2405_10546.NSMBGadgets

/-!
# New Super Mario Bros. Series Gadget Chamber Traversals (Section 3)

This module proves completeness of the three gadget sub-chambers inside row 0 of `compileToNsmb`:
`nsmb_traversePZ`, `nsmb_traverseInc` (`delta = 1` or `2`), and `nsmb_traverseDecNZ`
(`delta = 1` or `2`).
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbChamberEval

/-- Goomba-pit invariant for all gadgets `k' ≠ k` while gadget `k` is in mid-operation. -/
@[expose] def OtherGoodGoombas (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ)
    (k : ℕ) (gs : List (ℕ × ℕ)) : Prop :=
  qs.length = prob.system.gadgets.length ∧
  (∀ k' < prob.system.gadgets.length, k' ≠ k →
    gs.count (16 + 96 * k' + 4, 0) = qs[k']?.getD 0) ∧
  ∀ p ∈ gs,
    (∃ k' < prob.system.gadgets.length, k' ≠ k ∧ p = (16 + 96 * k' + 4, 0)) ∨
    (16 + 96 * k ≤ p.1 ∧ p.1 < 16 + 96 * (k + 1) ∧ p.2 ≤ 1)

/-- Event-state invariant for all gadgets `k' ≠ k` while gadget `k` is in mid-operation. -/
@[expose] def OtherGoodEvs (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ)
    (k : ℕ) (evs : List ℕ) : Prop :=
  ∀ k' < prob.system.gadgets.length, k' ≠ k →
    evGad k' 0 ∉ evs ∧ evGad k' 1 ∉ evs ∧ evGad k' 3 ∉ evs ∧ evGad k' 4 ∉ evs ∧
    evGad k' 7 ∉ evs ∧ evGad k' 8 ∉ evs ∧ (evGad k' 6 ∈ evs ↔ 0 < qs[k']?.getD 0)

theorem goodGoombas_to_other {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ}
    {s : NsmbState} (k : ℕ) (hg : GoodGoombas prob qs s) :
    OtherGoodGoombas prob qs k s.goombas := by
  refine ⟨hg.1, fun k' hk' _ => hg.2.1 k' hk', fun p hp => ?_⟩
  rcases hg.2.2 p hp with ⟨k', hk', rfl⟩
  by_cases hkk' : k' = k
  · right; exact ⟨by omega, by omega, by omega⟩
  · left; exact ⟨k', hk', hkk', rfl⟩

theorem goodEvs_to_other {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ}
    {evs : List ℕ} (k : ℕ) (hev : GoodEvs prob qs evs) :
    OtherGoodEvs prob qs k evs :=
  fun k' hk' _ => hev k' hk'

theorem otherGoodGoombas_to_good {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ}
    (k q' : ℕ) (hk : k < prob.system.gadgets.length) (s : NsmbState)
    (ho : OtherGoodGoombas prob qs k s.goombas)
    (hcnt : s.goombas.count (16 + 96 * k + 4, 0) = q')
    (hpit : ∀ p ∈ s.goombas, 16 + 96 * k ≤ p.1 → p.1 < 16 + 96 * (k + 1) →
      p = (16 + 96 * k + 4, 0)) :
    GoodGoombas prob (qs.set k q') s := by
  refine ⟨by rw [List.length_set]; exact ho.1, ?_, ?_⟩
  · intro k' hk'
    have hkl : k < qs.length := by rw [ho.1]; exact hk
    by_cases hkk' : k' = k
    · subst hkk'; simp [hkl, hcnt]
    · have hk'l : k' < qs.length := by rw [ho.1]; exact hk'
      rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hk'l),
        List.getElem_set_ne (fun h => hkk' h.symm)]
      have horig := ho.2.1 k' hk' hkk'
      rwa [List.getElem?_eq_getElem hk'l] at horig
  · intro p hp
    rcases ho.2.2 p hp with ⟨k', hk', _, rfl⟩ | ⟨h0, h1, _⟩
    · exact ⟨k', hk', rfl⟩
    · exact ⟨k, hk, hpit p hp h0 h1⟩

theorem otherGoodEvs_to_good {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ}
    (k q' : ℕ) (hk : k < prob.system.gadgets.length)
    (hqlen : qs.length = prob.system.gadgets.length)
    (evs : List ℕ) (ho : OtherGoodEvs prob qs k evs)
    (hk0 : evGad k 0 ∉ evs) (hk1 : evGad k 1 ∉ evs) (hk3 : evGad k 3 ∉ evs)
    (hk4 : evGad k 4 ∉ evs) (hk7 : evGad k 7 ∉ evs) (hk8 : evGad k 8 ∉ evs)
    (hk6 : evGad k 6 ∈ evs ↔ 0 < q') :
    GoodEvs prob (qs.set k q') evs := by
  intro k' hk'
  by_cases hkk' : k' = k
  · subst hkk'
    have hkl : k' < qs.length := by rw [hqlen]; exact hk
    simp [hkl, hk0, hk1, hk3, hk4, hk7, hk8, hk6]
  · have hk'l : k' < qs.length := by rw [hqlen]; exact hk'
    have ho' := ho k' hk' hkk'
    refine ⟨ho'.1, ho'.2.1, ho'.2.2.1, ho'.2.2.2.1, ho'.2.2.2.2.1, ho'.2.2.2.2.2.1, ?_⟩
    rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hk'l),
      List.getElem_set_ne (fun h => hkk' h.symm)]
    have h6 := ho'.2.2.2.2.2.2
    rwa [List.getElem?_eq_getElem hk'l] at h6

private theorem mem_setEv_if (cond : Bool) (ev' ev : ℕ) (b : Bool) (acc : List ℕ) :
    ev' ∈ (if cond = true then setEv ev b acc else acc) ↔
      if cond = true ∧ ev' = ev then b = true else ev' ∈ acc := by
  cases cond
  · simp
  · simp only [↓reduceIte, true_and]
    by_cases he : ev' = ev <;> simp [he]

theorem mem_applyEvCtrls_gad_self (k : ℕ) (evs evs₁ : List ℕ) (slot : ℕ) (hslot : slot < 12) :
    evGad k slot ∈ applyEvCtrls (nsmbGadEvCtrls k) evs evs₁ ↔
      let t0 := decide (evGad k 0 ∉ evs) && decide (evGad k 0 ∈ evs₁)
      let t2 := decide (evGad k 2 ∉ evs) && decide (evGad k 2 ∈ evs₁)
      let t3 := decide (evGad k 3 ∉ evs) && decide (evGad k 3 ∈ evs₁)
      let t5 := decide (evGad k 5 ∉ evs) && decide (evGad k 5 ∈ evs₁)
      if slot = 1 then
        (if t2 then false else if t0 then true else decide (evGad k 1 ∈ evs₁)) = true
      else if slot = 2 then (if t0 then false else decide (evGad k 2 ∈ evs₁)) = true
      else if slot = 4 then
        (if t5 then false else if t3 then true else decide (evGad k 4 ∈ evs₁)) = true
      else if slot = 5 then (if t3 then false else decide (evGad k 5 ∈ evs₁)) = true
      else evGad k slot ∈ evs₁ := by
  simp only [applyEvCtrls_eq, nsmbGadEvCtrls_eq, List.foldl]
  have htrig : ∀ s' ∈ [0, 2, 3, 5],
      (decide (evGad k s' ∈ evs) != true && decide (evGad k s' ∈ evs₁) == true) =
        (decide (evGad k s' ∉ evs) && decide (evGad k s' ∈ evs₁)) := by
    intro s' _
    by_cases h1 : evGad k s' ∈ evs <;> by_cases h2 : evGad k s' ∈ evs₁ <;> simp [h1, h2]
  rw [htrig 0 (by simp), htrig 2 (by simp), htrig 3 (by simp), htrig 5 (by simp)]
  simp only [mem_setEv_if]
  have heq : ∀ t < 12, (evGad k slot = evGad k t ↔ slot = t) := fun t ht =>
    ⟨fun h => (evGad_inj hslot ht h).2, fun h => by rw [h]⟩
  simp only [heq 4 (by omega), heq 5 (by omega), heq 1 (by omega), heq 2 (by omega)]
  by_cases h1 : slot = 1
  · subst h1
    cases (decide (evGad k 0 ∉ evs) && decide (evGad k 0 ∈ evs₁)) <;>
      cases (decide (evGad k 2 ∉ evs) && decide (evGad k 2 ∈ evs₁)) <;> simp
  · by_cases h2 : slot = 2
    · subst h2
      cases (decide (evGad k 0 ∉ evs) && decide (evGad k 0 ∈ evs₁)) <;> simp
    · by_cases h4 : slot = 4
      · subst h4
        cases (decide (evGad k 3 ∉ evs) && decide (evGad k 3 ∈ evs₁)) <;>
          cases (decide (evGad k 5 ∉ evs) && decide (evGad k 5 ∈ evs₁)) <;> simp
      · by_cases h5 : slot = 5
        · subst h5
          cases (decide (evGad k 3 ∉ evs) && decide (evGad k 3 ∈ evs₁)) <;> simp
        · simp [h1, h2, h4, h5]

theorem syncZones_gad_self (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k : ℕ) (hk : k < prob.system.gadgets.length) (gs : List (ℕ × ℕ)) (evs : List ℕ) :
    (∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
      (evGad k slot ∈ syncZones (compileToNsmb game prob).zones gs evs ↔ evGad k slot ∈ evs)) ∧
    (evGad k 6 ∈ syncZones (compileToNsmb game prob).zones gs evs ↔
      (16 + 96 * k + 4, 0) ∈ gs) ∧
    (evGad k 7 ∈ syncZones (compileToNsmb game prob).zones gs evs ↔
      (16 + 96 * k + 2, 1) ∈ gs ∨ (16 + 96 * k + 3, 1) ∈ gs ∨ (16 + 96 * k + 4, 1) ∈ gs) ∧
    (evGad k 8 ∈ syncZones (compileToNsmb game prob).zones gs evs ↔
      (16 + 96 * k + 5, 0) ∈ gs ∨ (16 + 96 * k + 6, 0) ∈ gs) := by
  have hzmem : ∀ z ∈ (compileToNsmb game prob).zones,
      (z.ev ∈ syncZones (compileToNsmb game prob).zones gs evs ↔ ∃ p ∈ z.tiles, p ∈ gs) :=
    fun z hz => mem_syncZones_of_mem _ _ _ z hz fun z' hz' heq => zones_unique game prob hz' hz heq
  refine ⟨fun slot hs hs6 hs7 hs8 => ?_, ?_, ?_, ?_⟩
  · exact mem_syncZones_of_ne _ _ _ _
      (evGad_not_in_zones_of_lt6 game prob k slot ⟨hs6, hs7, hs8, hs⟩)
  · have hm : (⟨evGad k 6, [(16 + 96 * k + 4, 0)]⟩ : NsmbZone) ∈
        (compileToNsmb game prob).zones := by
      simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
      exact ⟨k, hk, by simp [nsmbGadZones_eq]⟩
    rw [hzmem _ hm]; simp
  · have hm : (⟨evGad k 7, [(16 + 96 * k + 2, 1), (16 + 96 * k + 3, 1),
        (16 + 96 * k + 4, 1)]⟩ : NsmbZone) ∈ (compileToNsmb game prob).zones := by
      simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
      exact ⟨k, hk, by simp [nsmbGadZones_eq]⟩
    rw [hzmem _ hm]; simp
  · have hm : (⟨evGad k 8, [(16 + 96 * k + 5, 0), (16 + 96 * k + 6, 0)]⟩ : NsmbZone) ∈
        (compileToNsmb game prob).zones := by
      simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
      exact ⟨k, hk, by simp [nsmbGadZones_eq]⟩
    rw [hzmem _ hm]; simp

private theorem spawner_gad_iff (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k nx ny : ℕ) (_hk : k < prob.system.gadgets.length) (hnx : nx < 96) :
    (16 + 96 * k + nx, ny) ∈ (compileToNsmb game prob).spawners ↔ nx = 1 ∧ ny = 1 := by
  simp only [compileToNsmb_eq]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k', _, heq⟩
    have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨k, _hk, rfl⟩

theorem otherGoodGoombas_preserves_otherEvs_after_step (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (k : ℕ)
    (hk : k < prob.system.gadgets.length)
    (isPlayer : Bool) (gx gy : ℕ) (hgx : gx < 96) (hgy : gy < 16)
    (gs : List (ℕ × ℕ)) (hoG : OtherGoodGoombas prob qs k gs)
    (evs : List ℕ) (hoE : OtherGoodEvs prob qs k evs) :
    OtherGoodEvs prob qs k (syncZones (compileToNsmb game prob).zones gs
      (applyCtrls (compileToNsmb game prob) isPlayer (16 + 96 * k + gx) gy evs)) := by
  apply syncZones_gad_other game prob qs k gs _ hoG.2.1
  · intro p hp
    rcases hoG.2.2 p hp with ⟨k', hk', hne, rfl⟩ | ⟨h0, h1, _⟩
    · exact ⟨k', hk', Or.inl ⟨hne, rfl⟩⟩
    · exact ⟨k, hk, Or.inr ⟨rfl, h0, h1⟩⟩
  · intro k' hk' hkne
    have ha : ∀ slot < 12,
        evGad k' slot ∈ applyCtrls (compileToNsmb game prob) isPlayer (16 + 96 * k + gx) gy evs →
        evGad k' slot ∈ evs := fun slot hs =>
      (applyCtrls_gad_preserves_other game prob isPlayer (16 + 96 * k + gx) gy k hk
        (by omega) (by omega) hgy evs k' slot hk' hkne hs).1
    exact ⟨fun h => (hoE k' hk' hkne).1 (ha 0 (by omega) h),
      fun h => (hoE k' hk' hkne).2.1 (ha 1 (by omega) h),
      fun h => (hoE k' hk' hkne).2.2.1 (ha 3 (by omega) h),
      fun h => (hoE k' hk' hkne).2.2.2.1 (ha 4 (by omega) h)⟩

theorem applyCtrls_gad_match_eval (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k : ℕ) (hk : k < prob.system.gadgets.length)
    (c : NsmbLocCtrl) (_hc : c ∈ nsmbGadLocCtrls k)
    (hc0 : 16 + 96 * k ≤ c.x) (hc1 : c.x < 16 + 96 * (k + 1)) (hcy : c.y < 16)
    (evs : List ℕ) (slot : ℕ) (hslot : slot < 12) :
    evGad k slot ∈ applyCtrls (compileToNsmb game prob) c.onPlayer c.x c.y evs ↔
      let evs₁ := applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs
      let t0 := decide (evGad k 0 ∉ evs) && decide (evGad k 0 ∈ evs₁)
      let t2 := decide (evGad k 2 ∉ evs) && decide (evGad k 2 ∈ evs₁)
      let t3 := decide (evGad k 3 ∉ evs) && decide (evGad k 3 ∈ evs₁)
      let t5 := decide (evGad k 5 ∉ evs) && decide (evGad k 5 ∈ evs₁)
      if slot = 1 then
        (if t2 then false else if t0 then true else decide (evGad k 1 ∈ evs₁)) = true
      else if slot = 2 then (if t0 then false else decide (evGad k 2 ∈ evs₁)) = true
      else if slot = 4 then
        (if t5 then false else if t3 then true else decide (evGad k 4 ∈ evs₁)) = true
      else if slot = 5 then (if t3 then false else decide (evGad k 5 ∈ evs₁)) = true
      else evGad k slot ∈ evs₁ := by
  simp only [applyCtrls_eq]
  rw [applyLocCtrls_gad_eq game prob c.onPlayer c.x c.y hcy k hk hc0 hc1 evs]
  have hother : ∀ k' < prob.system.gadgets.length, k' ≠ k → ∀ s' ∈ [0, 2, 3, 5],
      evGad k' s' ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs ↔
        evGad k' s' ∈ evs := by
    intro k' _ hkne s' hs'
    apply mem_applyLocCtrls_of_ne
    intro d hd _ _ _
    simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    have hs'lt : s' < 12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl <;> omega
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> intro heq <;>
      (have hij := evGad_inj (by omega) hs'lt heq; exact hkne hij.1.symm)
  rw [applyEvCtrls_gad_eq game prob evs _ k hk hother]
  exact mem_applyEvCtrls_gad_self k evs _ slot hslot

private theorem gadLocMem (k : ℕ) (c : NsmbLocCtrl) (hc : c ∈ nsmbGadLocCtrls k)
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

theorem applyCtrls_gad_match_simple (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k : ℕ) (hk : k < prob.system.gadgets.length) (c : NsmbLocCtrl) (hc : c ∈ nsmbGadLocCtrls k)
    (hc0 : 16 + 96 * k ≤ c.x) (hc1 : c.x < 16 + 96 * (k + 1)) (hcy : c.y < 16)
    (tgtSlot : ℕ) (htgt : tgtSlot < 12) (hct : c.targetEv = evGad k tgtSlot)
    (hnontrig : (tgtSlot ≠ 0 ∧ tgtSlot ≠ 2 ∧ tgtSlot ≠ 3 ∧ tgtSlot ≠ 5) ∨ c.setTo = false)
    (evs : List ℕ) (slot : ℕ) (hslot : slot < 12) :
    evGad k slot ∈ applyCtrls (compileToNsmb game prob) c.onPlayer c.x c.y evs ↔
      if slot = tgtSlot then c.setTo = true else evGad k slot ∈ evs := by
  rw [applyCtrls_gad_match_eval game prob k hk c hc hc0 hc1 hcy evs slot hslot]
  have hloc := gadLocMem k c hc evs tgtSlot htgt hct
  have ht0 : (decide (evGad k 0 ∉ evs) &&
      decide (evGad k 0 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
    by_cases hm : evGad k 0 ∈ evs
    · simp [hm]
    · have h1 : evGad k 0 ∉ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
        rw [hloc 0 (by omega)]
        by_cases h0 : (0 : ℕ) = tgtSlot
        · rcases hnontrig with ⟨hn, _⟩ | hf
          · exact absurd h0.symm hn
          · simp [← h0, hf]
        · simp [h0, hm]
      simp [hm, h1]
  have ht2 : (decide (evGad k 2 ∉ evs) &&
      decide (evGad k 2 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
    by_cases hm : evGad k 2 ∈ evs
    · simp [hm]
    · have h1 : evGad k 2 ∉ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
        rw [hloc 2 (by omega)]
        by_cases h2 : (2 : ℕ) = tgtSlot
        · rcases hnontrig with ⟨_, hn, _⟩ | hf
          · exact absurd h2.symm hn
          · simp [← h2, hf]
        · simp [h2, hm]
      simp [hm, h1]
  have ht3 : (decide (evGad k 3 ∉ evs) &&
      decide (evGad k 3 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
    by_cases hm : evGad k 3 ∈ evs
    · simp [hm]
    · have h1 : evGad k 3 ∉ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
        rw [hloc 3 (by omega)]
        by_cases h3 : (3 : ℕ) = tgtSlot
        · rcases hnontrig with ⟨_, _, hn, _⟩ | hf
          · exact absurd h3.symm hn
          · simp [← h3, hf]
        · simp [h3, hm]
      simp [hm, h1]
  have ht5 : (decide (evGad k 5 ∉ evs) &&
      decide (evGad k 5 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
    by_cases hm : evGad k 5 ∈ evs
    · simp [hm]
    · have h1 : evGad k 5 ∉ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
        rw [hloc 5 (by omega)]
        by_cases h5 : (5 : ℕ) = tgtSlot
        · rcases hnontrig with ⟨_, _, _, hn⟩ | hf
          · exact absurd h5.symm hn
          · simp [← h5, hf]
        · simp [h5, hm]
      simp [hm, h1]
  dsimp only
  rw [ht0, ht2, ht3, ht5]
  have hs : evGad k slot ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs ↔
      if slot = tgtSlot then c.setTo = true else evGad k slot ∈ evs := hloc slot hslot
  by_cases h1 : slot = 1
  · subst h1; simp [hs]
  · by_cases h2 : slot = 2
    · subst h2; simp [hs]
    · by_cases h4 : slot = 4
      · subst h4; simp [hs]
      · by_cases h5 : slot = 5
        · subst h5; simp [hs]
        · simp [hs, h1, h2, h4, h5]

private lemma gadLoc_decide_false (k tgt : ℕ) (c : NsmbLocCtrl) (evs : List ℕ)
    (hloc : ∀ s < 12,
      evGad k s ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs ↔
        if s = tgt then c.setTo = true else evGad k s ∈ evs)
    (s : ℕ) (hs : s < 12) (hne : s ≠ tgt) :
    (decide (evGad k s ∉ evs) &&
      decide (evGad k s ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = false := by
  by_cases hm : evGad k s ∈ evs
  · simp [hm]
  · have h1 : evGad k s ∉ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
      rw [hloc s hs]; simp [hne, hm]
    simp [hm, h1]

theorem applyCtrls_gad_match_0_true (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k : ℕ) (hk : k < prob.system.gadgets.length) (evs : List ℕ) (h0 : evGad k 0 ∉ evs)
    (slot : ℕ) (hslot : slot < 12) :
    evGad k slot ∈ applyCtrls (compileToNsmb game prob) true (16 + 96 * k + 12) 4 evs ↔
      if slot = 0 then True
      else if slot = 1 then True
      else if slot = 2 then False
      else evGad k slot ∈ evs := by
  let c : NsmbLocCtrl := ⟨16 + 96 * k + 12, 4, evGad k 0, true, true, false⟩
  have hc : c ∈ nsmbGadLocCtrls k := by simp [c, nsmbGadLocCtrls_eq]
  change evGad k slot ∈ applyCtrls (compileToNsmb game prob) c.onPlayer c.x c.y evs ↔ _
  rw [applyCtrls_gad_match_eval game prob k hk c hc (by dsimp [c]; omega) (by dsimp [c]; omega)
    (by dsimp [c]; omega) evs slot hslot]
  have hloc := gadLocMem k c hc evs 0 (by omega) rfl
  have h0e : (decide (evGad k 0 ∉ evs) &&
      decide (evGad k 0 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = true := by
    have h1 : evGad k 0 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
      rw [hloc 0 (by omega)]; simp [c]
    simp [h0, h1]
  have h2e := gadLoc_decide_false k 0 c evs hloc 2 (by omega) (by omega)
  have h3e := gadLoc_decide_false k 0 c evs hloc 3 (by omega) (by omega)
  have h5e := gadLoc_decide_false k 0 c evs hloc 5 (by omega) (by omega)
  dsimp only; rw [h0e, h2e, h3e, h5e]
  simp only [↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
  have hs : evGad k slot ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs ↔
      if slot = 0 then True else evGad k slot ∈ evs := by
    simpa [c] using hloc slot hslot
  by_cases hs1 : slot = 1
  · subst hs1; simp
  · by_cases hs2 : slot = 2
    · subst hs2; simp
    · by_cases hs4 : slot = 4
      · subst hs4; simp [hs]
      · by_cases hs5 : slot = 5
        · subst hs5; simp [hs]
        · simp [hs, hs1, hs2, hs4, hs5]

theorem applyCtrls_gad_match_3_true (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k : ℕ) (hk : k < prob.system.gadgets.length) (evs : List ℕ) (h3 : evGad k 3 ∉ evs)
    (slot : ℕ) (hslot : slot < 12) :
    evGad k slot ∈ applyCtrls (compileToNsmb game prob) true (16 + 96 * k + 77) 12 evs ↔
      if slot = 3 then True
      else if slot = 4 then True
      else if slot = 5 then False
      else evGad k slot ∈ evs := by
  let c : NsmbLocCtrl := ⟨16 + 96 * k + 77, 12, evGad k 3, true, true, false⟩
  have hc : c ∈ nsmbGadLocCtrls k := by simp [c, nsmbGadLocCtrls_eq]
  change evGad k slot ∈ applyCtrls (compileToNsmb game prob) c.onPlayer c.x c.y evs ↔ _
  rw [applyCtrls_gad_match_eval game prob k hk c hc (by dsimp [c]; omega) (by dsimp [c]; omega)
    (by dsimp [c]; omega) evs slot hslot]
  have hloc := gadLocMem k c hc evs 3 (by omega) rfl
  have h0e := gadLoc_decide_false k 3 c evs hloc 0 (by omega) (by omega)
  have h2e := gadLoc_decide_false k 3 c evs hloc 2 (by omega) (by omega)
  have h3e : (decide (evGad k 3 ∉ evs) &&
      decide (evGad k 3 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) = true := by
    have h1 : evGad k 3 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
      rw [hloc 3 (by omega)]; simp [c]
    simp [h3, h1]
  have h5e := gadLoc_decide_false k 3 c evs hloc 5 (by omega) (by omega)
  dsimp only; rw [h0e, h2e, h3e, h5e]
  simp only [↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]
  have hs : evGad k slot ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs ↔
      if slot = 3 then True else evGad k slot ∈ evs := by
    simpa [c] using hloc slot hslot
  by_cases hs1 : slot = 1
  · subst hs1; simp [hs]
  · by_cases hs2 : slot = 2
    · subst hs2; simp [hs]
    · by_cases hs4 : slot = 4
      · subst hs4; simp
      · by_cases hs5 : slot = 5
        · subst hs5; simp
        · simp [hs, hs1, hs2, hs4, hs5]

theorem applyCtrls_gad_match_2_true (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k : ℕ) (hk : k < prob.system.gadgets.length) (evs : List ℕ)
    (slot : ℕ) (hslot : slot < 12) :
    evGad k slot ∈ applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 4) 1 evs ↔
      if slot = 2 then True
      else if slot = 1 then (evGad k 2 ∈ evs ∧ evGad k 1 ∈ evs)
      else evGad k slot ∈ evs := by
  let c : NsmbLocCtrl := ⟨16 + 96 * k + 4, 1, evGad k 2, true, false, false⟩
  have hc : c ∈ nsmbGadLocCtrls k := by simp [c, nsmbGadLocCtrls_eq]
  change evGad k slot ∈ applyCtrls (compileToNsmb game prob) c.onPlayer c.x c.y evs ↔ _
  rw [applyCtrls_gad_match_eval game prob k hk c hc (by dsimp [c]; omega) (by dsimp [c]; omega)
    (by dsimp [c]; omega) evs slot hslot]
  have hloc := gadLocMem k c hc evs 2 (by omega) rfl
  have h0e := gadLoc_decide_false k 2 c evs hloc 0 (by omega) (by omega)
  have h2e : (decide (evGad k 2 ∉ evs) &&
      decide (evGad k 2 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) =
        decide (evGad k 2 ∉ evs) := by
    have h1 : evGad k 2 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
      rw [hloc 2 (by omega)]; simp [c]
    simp [h1]
  have h3e := gadLoc_decide_false k 2 c evs hloc 3 (by omega) (by omega)
  have h5e := gadLoc_decide_false k 2 c evs hloc 5 (by omega) (by omega)
  dsimp only; rw [h0e, h2e, h3e, h5e]
  have hs : evGad k slot ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs ↔
      if slot = 2 then True else evGad k slot ∈ evs := by
    simpa [c] using hloc slot hslot
  by_cases hs1 : slot = 1
  · subst hs1
    have hs1' : evGad k 1 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs ↔
        evGad k 1 ∈ evs := by simpa using hs
    simp only [↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, show (1 : ℕ) ≠ 2 by omega]
    by_cases h2m : evGad k 2 ∈ evs <;> simp [h2m, hs1']
  · by_cases hs2 : slot = 2
    · subst hs2; simp [hs]
    · by_cases hs4 : slot = 4
      · subst hs4; simp [hs]
      · by_cases hs5 : slot = 5
        · subst hs5; simp [hs]
        · simp [hs, hs1, hs2, hs4, hs5]

theorem applyCtrls_gad_match_5_true (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k : ℕ) (hk : k < prob.system.gadgets.length) (evs : List ℕ)
    (slot : ℕ) (hslot : slot < 12) :
    evGad k slot ∈ applyCtrls (compileToNsmb game prob) false (16 + 96 * k + 7) 0 evs ↔
      if slot = 5 then True
      else if slot = 4 then (evGad k 5 ∈ evs ∧ evGad k 4 ∈ evs)
      else evGad k slot ∈ evs := by
  let c : NsmbLocCtrl := ⟨16 + 96 * k + 7, 0, evGad k 5, true, false, true⟩
  have hc : c ∈ nsmbGadLocCtrls k := by simp [c, nsmbGadLocCtrls_eq]
  change evGad k slot ∈ applyCtrls (compileToNsmb game prob) c.onPlayer c.x c.y evs ↔ _
  rw [applyCtrls_gad_match_eval game prob k hk c hc (by dsimp [c]; omega) (by dsimp [c]; omega)
    (by dsimp [c]; omega) evs slot hslot]
  have hloc := gadLocMem k c hc evs 5 (by omega) rfl
  have h0e := gadLoc_decide_false k 5 c evs hloc 0 (by omega) (by omega)
  have h2e := gadLoc_decide_false k 5 c evs hloc 2 (by omega) (by omega)
  have h3e := gadLoc_decide_false k 5 c evs hloc 3 (by omega) (by omega)
  have h5e : (decide (evGad k 5 ∉ evs) &&
      decide (evGad k 5 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs)) =
        decide (evGad k 5 ∉ evs) := by
    have h1 : evGad k 5 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs := by
      rw [hloc 5 (by omega)]; simp [c]
    simp [h1]
  dsimp only; rw [h0e, h2e, h3e, h5e]
  have hs : evGad k slot ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs ↔
      if slot = 5 then True else evGad k slot ∈ evs := by
    simpa [c] using hloc slot hslot
  by_cases hs1 : slot = 1
  · subst hs1; simp [hs]
  · by_cases hs2 : slot = 2
    · subst hs2; simp [hs]
    · by_cases hs4 : slot = 4
      · subst hs4
        have hs4' : evGad k 4 ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs ↔
            evGad k 4 ∈ evs := by simpa using hs
        simp only [↓reduceIte, Bool.false_eq_true, decide_eq_true_eq,
          show (4 : ℕ) ≠ 5 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega]
        by_cases h5m : evGad k 5 ∈ evs <;> simp [h5m, hs4']
      · by_cases hs5 : slot = 5
        · subst hs5; simp [hs]
        · simp [hs, hs1, hs2, hs4, hs5]

theorem nsmbTileBlocking_gad_air (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (evs : List ℕ) (k gx y : ℕ) (hk : k < prob.system.gadgets.length) (hgx : gx < 96)
    (hy : y < 16) (hair : nsmbGadTile k gx y = .air) :
    nsmbTileBlocking (compileToNsmb game prob) evs (16 + 96 * k + gx, y) = false :=
  nsmbTileBlocking_compile_air game prob evs (by simp only [nsmbColsMax_eq]; omega)
    (by have := lt_maxVertexBound_start prob; omega)
    (by rw [nsmbTileAt_gad prob k gx y hk hgx hy]; exact hair)

theorem nsmbTileBlocking_gad_ev (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (evs : List ℕ) (k gx y ev : ℕ) (b : Bool) (hk : k < prob.system.gadgets.length)
    (hgx : gx < 96) (hy : y < 16) (htk : nsmbGadTile k gx y = .eventBlock ev b)
    (hopen : decide (ev ∈ evs) ≠ b) :
    nsmbTileBlocking (compileToNsmb game prob) evs (16 + 96 * k + gx, y) = false :=
  nsmbTileBlocking_compile_ev game prob evs (by simp only [nsmbColsMax_eq]; omega)
    (by have := lt_maxVertexBound_start prob; omega)
    (by rw [nsmbTileAt_gad prob k gx y hk hgx hy]; exact htk) hopen

end NsmbChamberEval

section NsmbPZ

private theorem nsmbTileAt_pz_tail_air (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k gx : ℕ) (hk : k < prob.system.gadgets.length) (hlo : 44 ≤ gx) (hhi : gx ≤ 56) :
    nsmbTileAt prob (16 + 96 * k + gx) 8 = .air := by
  rw [nsmbTileAt_gad prob k gx 8 hk (by omega) (by omega)]
  simp [nsmbGadTile_eq, show 40 ≤ gx by omega, hhi, show gx ≠ 41 by omega, show gx ≠ 43 by omega]

theorem nsmb_traversePZ (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (k : ℕ) (hk : k < prob.system.gadgets.length)
    (hz : qs[k]?.getD 0 = 0)
    (hpx : s.px = 16 + 96 * k + 40) (hpy : s.py = 8)
    (hg : GoodGoombas prob qs s) (hev : GoodEvs prob qs s.activeEvents) :
    ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = 16 + 96 * k + 56 ∧ s'.py = 8 ∧
      GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  have hk6 : evGad k 6 ∉ s.activeEvents := by
    intro hm; have hp := (hev k hk).2.2.2.2.2.2.1 hm; omega
  have hoG : OtherGoodGoombas prob qs k s.goombas := goodGoombas_to_other k hg
  have hoE : OtherGoodEvs prob qs k s.activeEvents := goodEvs_to_other k hev
  have hfree : ∀ x : ℕ, (x, 8) ∉ s.goombas := fun x => not_mem_goombas_of_y_pos hg (by omega)
  have hsync_inv : ∀ s0 : NsmbState, s0.goombas = s.goombas →
      ∀ evs0 : List ℕ,
        let s1_evs := syncZones (compileToNsmb game prob).zones s0.goombas evs0
        (∀ slot < 12, slot ≠ 6 → slot ≠ 7 → slot ≠ 8 →
          (evGad k slot ∈ s1_evs ↔ evGad k slot ∈ evs0)) ∧
        (evGad k 6 ∈ s1_evs ↔ 0 < qs[k]?.getD 0) ∧
        evGad k 7 ∉ s1_evs ∧ evGad k 8 ∉ s1_evs := by
    intro s0 hgs0 evs0
    have hsy := syncZones_gad_self game prob k hk s0.goombas evs0
    refine ⟨hsy.1, ?_, ?_, ?_⟩
    · rw [hsy.2.1, hgs0, ← hg.2.1 k hk, List.count_pos_iff]
    · rw [hsy.2.2.1, hgs0]; rintro (hm | hm | hm) <;> rcases hg.2.2 _ hm with ⟨_, _, heq⟩ <;>
        exact absurd (Prod.mk.inj heq).2 (by omega)
    · rw [hsy.2.2.2, hgs0]; rintro (hm | hm) <;> rcases hg.2.2 _ hm with ⟨_, _, heq⟩ <;>
        exact absurd (Prod.mk.inj heq).1 (by omega)
  have hstepNo : ∀ s0 : NsmbState, ∀ gx : ℕ, 41 ≤ gx → gx ≤ 44 →
      gx ≠ 42 → gx ≠ 44 → s0.px + 1 = 16 + 96 * k + gx → s0.py = 8 →
      s0.goombas = s.goombas → GoodEvs prob qs s0.activeEvents →
      nsmbTileBlocking (compileToNsmb game prob) s0.activeEvents (s0.px + 1, s0.py) = false →
      let s1 := stepPlayerState (compileToNsmb game prob) s0 (s0.px + 1, s0.py)
      NsmbReaches (compileToNsmb game prob) s0 s1 ∧
        s1.px = 16 + 96 * k + gx ∧ s1.py = 8 ∧ s1.goombas = s.goombas ∧
        GoodEvs prob qs s1.activeEvents ∧
        (∀ t < 12, t ≠ 6 → t ≠ 7 → t ≠ 8 →
          (evGad k t ∈ s1.activeEvents ↔ evGad k t ∈ s0.activeEvents)) := by
    intro s0 gx hlo hhi hn42 hn44 hx0 hy0 hgs0 hev0 hopen
    refine ⟨nsmbReaches_player _ s0 (s0.px + 1, s0.py) (mem_playerAdj_right s0.px s0.py) hopen
      (by rw [hy0, hgs0]; exact hfree _), by simp only [stepPlayerState_eq]; omega,
      by simp only [stepPlayerState_eq]; exact hy0, hgs0, ?_, ?_⟩
    · have hoG0 : OtherGoodGoombas prob qs k s0.goombas := by rw [hgs0]; exact hoG
      have hoE1 := otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true gx 8
        (by omega) (by omega) s0.goombas hoG0 s0.activeEvents (goodEvs_to_other k hev0)
      have hsy := hsync_inv s0 hgs0 (applyCtrls (compileToNsmb game prob) true (16 + 96 * k + gx) 8
        s0.activeEvents)
      have hnone : ∀ c ∈ nsmbGadLocCtrls k,
          c.onPlayer = true → c.x = 16 + 96 * k + gx → c.y = 8 → False := by
        intro c hc _ hcx _
        simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only at hcx <;> omega
      have ha : ∀ slot < 12,
          evGad k slot ∈ applyCtrls (compileToNsmb game prob) true (16 + 96 * k + gx) 8
            s0.activeEvents ↔ evGad k slot ∈ s0.activeEvents :=
        applyCtrls_gad_none_on_k game prob true (16 + 96 * k + gx) 8 k hk
          (by omega) (by omega) (by omega) hnone s0.activeEvents
      intro k' hk'
      by_cases hkk' : k' = k
      · subst hkk'
        simp only [stepPlayerState_eq]; rw [hx0, hy0]
        refine ⟨by rw [hsy.1 0 (by omega) (by omega) (by omega) (by omega), ha 0 (by omega)]
                   exact (hev0 k' hk').1,
          by rw [hsy.1 1 (by omega) (by omega) (by omega) (by omega), ha 1 (by omega)]
             exact (hev0 k' hk').2.1,
          by rw [hsy.1 3 (by omega) (by omega) (by omega) (by omega), ha 3 (by omega)]
             exact (hev0 k' hk').2.2.1,
          by rw [hsy.1 4 (by omega) (by omega) (by omega) (by omega), ha 4 (by omega)]
             exact (hev0 k' hk').2.2.2.1,
          hsy.2.2.1, hsy.2.2.2, hsy.2.1⟩
      · simp only [stepPlayerState_eq]; rw [hx0, hy0]
        exact hoE1 k' hk' hkk'
    · intro t ht hn6 hn7 hn8
      simp only [stepPlayerState_eq]; rw [hx0, hy0]
      have hsy := hsync_inv s0 hgs0
        (applyCtrls (compileToNsmb game prob) true (16 + 96 * k + gx) 8 s0.activeEvents)
      rw [hsy.1 t ht hn6 hn7 hn8]
      have hnone : ∀ c ∈ nsmbGadLocCtrls k,
          c.onPlayer = true → c.x = 16 + 96 * k + gx → c.y = 8 → False := by
        intro c hc _ hcx _
        simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only at hcx <;> omega
      exact applyCtrls_gad_none_on_k game prob true (16 + 96 * k + gx) 8 k hk
        (by omega) (by omega) (by omega) hnone s0.activeEvents t ht
  -- Step 1: 40 -> 41
  have hopen1 :
      nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (s.px + 1, s.py) = false := by
    rw [hpx, hpy, show 16 + 96 * k + 40 + 1 = 16 + 96 * k + 41 by omega]
    exact nsmbTileBlocking_gad_ev game prob s.activeEvents k 41 8 (evGad k 6) true hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [hk6])
  obtain ⟨hr1, hx1, hy1, hg1, hev1, _⟩ := hstepNo s 41 (by omega) (by omega) (by omega)
    (by omega) (by omega) hpy rfl hev hopen1
  let s1 := stepPlayerState (compileToNsmb game prob) s (s.px + 1, s.py)
  have hx1' : s1.px = 16 + 96 * k + 41 := hx1
  have hy1' : s1.py = 8 := hy1
  -- Step 2: 41 -> 42 (sets evGad k 10 := true)
  have hopen2 :
      nsmbTileBlocking (compileToNsmb game prob) s1.activeEvents (s1.px + 1, s1.py) = false := by
    rw [hx1', hy1', show 16 + 96 * k + 41 + 1 = 16 + 96 * k + 42 by omega]
    exact nsmbTileBlocking_gad_air game prob s1.activeEvents k 42 8 hk (by omega) (by omega)
      (by simp [nsmbGadTile_eq])
  have hr2 := nsmbReaches_player _ s1 (s1.px + 1, s1.py) (mem_playerAdj_right s1.px s1.py) hopen2
    (by rw [hy1']; exact hfree _)
  let s2 := stepPlayerState (compileToNsmb game prob) s1 (s1.px + 1, s1.py)
  have hx2 : s2.px = 16 + 96 * k + 42 := by simp only [s2, stepPlayerState_eq]; omega
  have hy2 : s2.py = 8 := by simp only [s2, stepPlayerState_eq]; exact hy1'
  have hg2 : s2.goombas = s.goombas := hg1
  have h2_ctrl : ∀ slot < 12, evGad k slot ∈ s2.activeEvents ↔
      if slot = 6 then 0 < qs[k]?.getD 0
      else if slot = 7 then False
      else if slot = 8 then False
      else if slot = 10 then True
      else evGad k slot ∈ s1.activeEvents := by
    intro slot hslot
    simp only [s2, stepPlayerState_eq]
    rw [hx1', hy1', show 16 + 96 * k + 41 + 1 = 16 + 96 * k + 42 by omega]
    have hsy := hsync_inv s1 hg1
      (applyCtrls (compileToNsmb game prob) true (16 + 96 * k + 42) 8 s1.activeEvents)
    by_cases h6 : slot = 6
    · subst h6; simp [hsy.2.1]
    · by_cases h7 : slot = 7
      · subst h7; simp [hsy.2.2.1]
      · by_cases h8 : slot = 8
        · subst h8; simp [hsy.2.2.2]
        · simp only [h6, h7, h8, ite_false]
          rw [hsy.1 slot hslot h6 h7 h8]
          simpa using applyCtrls_gad_match_simple game prob k hk
            ⟨16 + 96 * k + 42, 8, evGad k 10, true, true, false⟩ (by simp [nsmbGadLocCtrls_eq])
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) 10 (by omega) rfl
            (Or.inl ⟨by omega, by omega, by omega, by omega⟩) s1.activeEvents slot hslot
  have hev2 : GoodEvs prob qs s2.activeEvents := by
    have hoG1 : OtherGoodGoombas prob qs k s1.goombas := by rw [hg1]; exact hoG
    have hoE2 := otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 42 8
      (by omega) (by omega) s1.goombas hoG1 s1.activeEvents (goodEvs_to_other k hev1)
    intro k' hk'
    by_cases hkk' : k' = k
    · subst hkk'
      refine ⟨by rw [h2_ctrl 0 (by omega)]; exact (hev1 k' hk').1,
        by rw [h2_ctrl 1 (by omega)]; exact (hev1 k' hk').2.1,
        by rw [h2_ctrl 3 (by omega)]; exact (hev1 k' hk').2.2.1,
        by rw [h2_ctrl 4 (by omega)]; exact (hev1 k' hk').2.2.2.1,
        by rw [h2_ctrl 7 (by omega)]; exact id,
        by rw [h2_ctrl 8 (by omega)]; exact id,
        by rw [h2_ctrl 6 (by omega)]; simp⟩
    · simp only [s2, stepPlayerState_eq]
      rw [show s1.px + 1 = 16 + 96 * k + 42 by omega, hy1']
      exact hoE2 k' hk' hkk'
  have hk10 : evGad k 10 ∈ s2.activeEvents := by rw [h2_ctrl 10 (by omega)]; simp
  -- Step 3: 42 -> 43
  have hopen3 : nsmbTileBlocking (compileToNsmb game prob) s2.activeEvents
      (s2.px + 1, s2.py) = false := by
    rw [hx2, hy2, show 16 + 96 * k + 42 + 1 = 16 + 96 * k + 43 by omega]
    exact nsmbTileBlocking_gad_ev game prob s2.activeEvents k 43 8 (evGad k 10) false hk
      (by omega) (by omega) (by simp [nsmbGadTile_eq]) (by simp [hk10])
  obtain ⟨hr3, hx3, hy3, hg3, hev3, _⟩ := hstepNo s2 43 (by omega) (by omega) (by omega)
    (by omega) (by omega) hy2 hg2 hev2 hopen3
  let s3 := stepPlayerState (compileToNsmb game prob) s2 (s2.px + 1, s2.py)
  have hx3' : s3.px = 16 + 96 * k + 43 := hx3
  have hy3' : s3.py = 8 := hy3
  -- Step 4: 43 -> 44 (clears evGad k 10 := false)
  have hopen4 : nsmbTileBlocking (compileToNsmb game prob) s3.activeEvents
      (s3.px + 1, s3.py) = false := by
    rw [hx3', hy3', show 16 + 96 * k + 43 + 1 = 16 + 96 * k + 44 by omega]
    exact nsmbTileBlocking_gad_air game prob s3.activeEvents k 44 8 hk (by omega) (by omega)
      (by simp [nsmbGadTile_eq])
  have hr4 := nsmbReaches_player _ s3 (s3.px + 1, s3.py) (mem_playerAdj_right s3.px s3.py) hopen4
    (by rw [hy3']; exact hfree _)
  let s4 := stepPlayerState (compileToNsmb game prob) s3 (s3.px + 1, s3.py)
  have hx4 : s4.px = 16 + 96 * k + 44 := by simp only [s4, stepPlayerState_eq]; omega
  have hy4 : s4.py = 8 := by simp only [s4, stepPlayerState_eq]; exact hy3'
  have hev4 : GoodEvs prob qs s4.activeEvents := by
    have hoG3 : OtherGoodGoombas prob qs k s3.goombas := by rw [hg3]; exact hoG
    have hoE4 := otherGoodGoombas_preserves_otherEvs_after_step game prob qs k hk true 44 8
      (by omega) (by omega) s3.goombas hoG3 s3.activeEvents (goodEvs_to_other k hev3)
    have hsy := hsync_inv s3 hg3
      (applyCtrls (compileToNsmb game prob) true (16 + 96 * k + 44) 8 s3.activeEvents)
    have ha := fun slot hslot => applyCtrls_gad_match_simple game prob k hk
      ⟨16 + 96 * k + 44, 8, evGad k 10, false, true, false⟩ (by simp [nsmbGadLocCtrls_eq])
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) 10 (by omega) rfl
      (Or.inr rfl) s3.activeEvents slot hslot
    intro k' hk'
    by_cases hkk' : k' = k
    · subst hkk'
      simp only [s4, stepPlayerState_eq]
      rw [show s3.px + 1 = 16 + 96 * k' + 44 by omega, hy3']
      refine ⟨by rw [hsy.1 0 (by omega) (by omega) (by omega) (by omega), ha 0 (by omega)]
                 exact (hev3 k' hk').1,
        by rw [hsy.1 1 (by omega) (by omega) (by omega) (by omega), ha 1 (by omega)]
           exact (hev3 k' hk').2.1,
        by rw [hsy.1 3 (by omega) (by omega) (by omega) (by omega), ha 3 (by omega)]
           exact (hev3 k' hk').2.2.1,
        by rw [hsy.1 4 (by omega) (by omega) (by omega) (by omega), ha 4 (by omega)]
           exact (hev3 k' hk').2.2.2.1,
        hsy.2.2.1, hsy.2.2.2, hsy.2.1⟩
    · simp only [s4, stepPlayerState_eq]
      rw [show s3.px + 1 = 16 + 96 * k + 44 by omega, hy3']
      exact hoE4 k' hk' hkk'
  have hg4 : GoodGoombas prob qs s4 := by
    refine ⟨hg.1, fun k' hk' => ?_, fun p hp => ?_⟩
    · simp only [s4, stepPlayerState_eq]; rw [hg3]; exact hg.2.1 k' hk'
    · simp only [s4, stepPlayerState_eq] at hp; rw [hg3] at hp; exact hg.2.2 p hp
  -- Steps 5..16: 44 -> 56
  obtain ⟨s5, hr5, hx5, hy5, hg5, hev5⟩ := nsmb_gad_player_walk_noCtrl game prob qs k 44 8 12 hk
    (by omega) (by omega) (by omega)
    (fun j hj => by
      rw [show 16 + 96 * k + 44 + j + 1 = 16 + 96 * k + (45 + j) by omega]
      exact nsmbTileAt_pz_tail_air prob k (45 + j) hk (by omega) (by omega))
    (fun j hj c hc hp hcx _ => by
      simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hp hcx <;> first | exact Bool.noConfusion hp | omega)
    s4 hx4 hy4 hg4 hev4
  exact ⟨s5, nsmbReaches_trans hr1 (nsmbReaches_trans hr2 (nsmbReaches_trans hr3
    (nsmbReaches_trans hr4 hr5))), by omega, hy5, hg5, hev5⟩

end NsmbPZ

end Papers.arxiv_2405_10546
