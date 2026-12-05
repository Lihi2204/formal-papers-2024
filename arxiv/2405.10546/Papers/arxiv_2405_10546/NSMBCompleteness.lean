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

public import Papers.arxiv_2405_10546.NSMBCompiler

/-!
# New Super Mario Bros. Series Completeness (Section 3, Theorem 3.1)

This module proves completeness of `compileToNsmb`: every valid `Inc[1,2]-DecNZ[1,2]-PZ` trace
from `prob.start` to `prob.goal` lifts to a valid `NsmbReachable` execution trace in
`compileToNsmb game prob`, along with controller/zone evaluation lemmas shared with soundness.
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbEvalHelpers

theorem validNsmbTrace_append (lvl : NsmbLevel) (s₀ : NsmbState)
    (tr₁ tr₂ : List NsmbState)
    (h₁ : validNsmbTrace lvl s₀ tr₁ = true)
    (h₂ : validNsmbTrace lvl (tr₁.getLastD s₀) tr₂ = true) :
    validNsmbTrace lvl s₀ (tr₁ ++ tr₂) = true ∧
      (tr₁ ++ tr₂).getLastD s₀ = tr₂.getLastD (tr₁.getLastD s₀) := by
  induction tr₁ generalizing s₀ with
  | nil =>
    simp only [List.getLastD_nil] at h₂
    simpa [List.getLastD] using h₂
  | cons x xs ih =>
    simp only [validNsmbTrace_cons, Bool.and_eq_true, List.getLastD_cons,
      List.cons_append] at h₁ h₂ ⊢
    obtain ⟨hstep, hrest⟩ := h₁
    obtain ⟨htr, hlast⟩ := ih x hrest h₂
    refine ⟨⟨hstep, htr⟩, ?_⟩
    cases xs <;> simp only [List.getLastD_nil, List.getLastD_cons, List.nil_append,
      List.cons_append] at hlast ⊢; exact hlast

theorem nsmbStep_player (lvl : NsmbLevel) (s : NsmbState) (p : ℕ × ℕ)
    (hadj : p ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking lvl s.activeEvents p = false)
    (hfree : p ∉ s.goombas) :
    nsmbStepBool lvl s
      { px := p.1
        py := p.2
        goombas := s.goombas
        activeEvents := syncZones lvl.zones s.goombas
          (applyCtrls lvl true p.1 p.2 s.activeEvents) } = true := by
  simp only [nsmbStepBool_eq]
  rw [Bool.or_eq_true, Bool.or_eq_true]
  left; left
  rw [List.any_eq_true]
  refine ⟨p, hadj, ?_⟩
  simp [hopen, hfree]

theorem nsmbStep_spawn (lvl : NsmbLevel) (s : NsmbState) (p : ℕ × ℕ)
    (hsp : p ∈ lvl.spawners)
    (hfreeG : p ∉ s.goombas)
    (hfreeP : p ≠ (s.px, s.py))
    (hopen : nsmbTileBlocking lvl s.activeEvents p = false) :
    nsmbStepBool lvl s
      { px := s.px
        py := s.py
        goombas := p :: s.goombas
        activeEvents := syncZones lvl.zones (p :: s.goombas) s.activeEvents } = true := by
  simp only [nsmbStepBool_eq]
  rw [Bool.or_eq_true, Bool.or_eq_true]
  left; right
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true', true_and]
  refine ⟨p, hsp, ?_⟩
  simp [hfreeG, hfreeP, hopen]

theorem nsmbStep_enemy (lvl : NsmbLevel) (s : NsmbState) (i nx ny : ℕ) (isVert : Bool)
    (hi : i < s.goombas.length)
    (hadj : (nx, ny, isVert) ∈ enemyAdj (s.goombas[i]).1 (s.goombas[i]).2)
    (hopen : nsmbTileBlocking lvl s.activeEvents (nx, ny) = false)
    (hfreeP : (nx, ny) ≠ (s.px, s.py))
    (hnsp : (nx, ny) ∉ lvl.spawners)
    (hvert : isVert = true ∨ (nx, ny) ∉ s.goombas) :
    let gs' := if enemyDespawnsAt lvl.locCtrls nx ny
      then removeAt s.goombas i else s.goombas.set i (nx, ny)
    nsmbStepBool lvl s
      { px := s.px
        py := s.py
        goombas := gs'
        activeEvents := syncZones lvl.zones gs'
          (applyCtrls lvl false nx ny s.activeEvents) } = true := by
  simp only [nsmbStepBool_eq]
  rw [Bool.or_eq_true, Bool.or_eq_true]
  right
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, true_and]
  refine ⟨i, hi, ?_⟩
  rw [List.getElem?_eq_getElem hi]
  dsimp only [Option.getD_some]
  refine ⟨(nx, ny, isVert), hadj, ?_⟩
  have hv : (isVert || !decide ((nx, ny) ∈ s.goombas)) = true := by
    rcases hvert with rfl | hmem
    · rfl
    · simp [hmem]
  simp [hopen, hfreeP, hnsp, hv]

theorem mem_applyLocCtrls_of_ne (cs : List NsmbLocCtrl) (isPlayer : Bool) (x y : ℕ)
    (evs : List ℕ) (ev : ℕ)
    (hne : ∀ c ∈ cs, c.onPlayer = isPlayer → c.x = x → c.y = y → c.targetEv ≠ ev) :
    ev ∈ applyLocCtrls cs isPlayer x y evs ↔ ev ∈ evs := by
  induction cs generalizing evs with
  | nil => rfl
  | cons c rest ih =>
    simp only [applyLocCtrls_eq, List.foldl_cons] at ih ⊢
    have hrest : ∀ c' ∈ rest, c'.onPlayer = isPlayer → c'.x = x → c'.y = y → c'.targetEv ≠ ev :=
      fun c' hc' => hne c' (List.mem_cons_of_mem c hc')
    rw [ih _ hrest]
    by_cases hm : c.onPlayer = isPlayer ∧ c.x = x ∧ c.y = y
    · have hcb : (c.onPlayer == isPlayer && c.x == x && c.y == y) = true := by
        simp [hm.1, hm.2.1, hm.2.2]
      rw [hcb]
      change ev ∈ setEv c.targetEv c.setTo evs ↔ ev ∈ evs
      have hne' := hne c List.mem_cons_self hm.1 hm.2.1 hm.2.2
      rw [mem_setEv]; simp [hne'.symm]
    · have hcb : (c.onPlayer == isPlayer && c.x == x && c.y == y) = false := by
        rw [Bool.eq_false_iff]; intro h
        simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h
        exact hm h
      rw [hcb]
      rfl

theorem mem_applyLocCtrls_of_unique (cs : List NsmbLocCtrl) (isPlayer : Bool) (x y : ℕ)
    (evs : List ℕ) (c : NsmbLocCtrl)
    (hc : c ∈ cs) (hmatch : c.onPlayer = isPlayer ∧ c.x = x ∧ c.y = y)
    (huniq : ∀ c' ∈ cs, c'.onPlayer = isPlayer → c'.x = x → c'.y = y →
      c'.targetEv = c.targetEv → c'.setTo = c.setTo) :
    c.targetEv ∈ applyLocCtrls cs isPlayer x y evs ↔ c.setTo = true := by
  induction cs generalizing evs c with
  | nil => simp at hc
  | cons a rest ih =>
    simp only [applyLocCtrls_eq, List.foldl_cons]
    rcases List.mem_cons.1 hc with hca | hrest
    · subst hca
      have ha : (c.onPlayer == isPlayer && c.x == x && c.y == y) = true := by
        simp [hmatch.1, hmatch.2.1, hmatch.2.2]
      rw [ha]; simp only [ite_true]
      by_cases hother : ∀ c' ∈ rest, c'.onPlayer = isPlayer → c'.x = x → c'.y = y →
          c'.targetEv ≠ c.targetEv
      · change c.targetEv ∈ applyLocCtrls rest isPlayer x y (setEv c.targetEv c.setTo evs) ↔
          c.setTo = true
        rw [mem_applyLocCtrls_of_ne _ _ _ _ _ _ hother, mem_setEv]; simp
      · push Not at hother
        rcases hother with ⟨c', hc', hp, hx, hy, hte⟩
        have huniq' : ∀ d ∈ rest, d.onPlayer = isPlayer → d.x = x → d.y = y →
            d.targetEv = c'.targetEv → d.setTo = c'.setTo := by
          intro d hd hp' hx' hy' htd
          have h1 := huniq d (List.mem_cons_of_mem c hd) hp' hx' hy' (htd.trans hte)
          have h2 := huniq c' (List.mem_cons_of_mem c hc') hp hx hy hte
          exact h1.trans h2.symm
        have hseteq : c'.setTo = c.setTo :=
          huniq c' (List.mem_cons_of_mem c hc') hp hx hy hte
        rw [← hte, ← hseteq]
        exact ih _ c' hc' ⟨hp, hx, hy⟩ huniq'
    · exact ih _ c hrest hmatch fun d hd => huniq d (List.mem_cons_of_mem a hd)

private theorem mem_foldl_applyEvCtrls_of_ne (cs : List NsmbEvCtrl) (evs evs₁ acc : List ℕ) (ev : ℕ)
    (hne : ∀ c ∈ cs, c.targetEv ≠ ev) :
    ev ∈ cs.foldl (fun acc c =>
      let wasOn := decide (c.triggerEv ∈ evs)
      let nowOn := decide (c.triggerEv ∈ evs₁)
      if wasOn != c.onState && nowOn == c.onState then setEv c.targetEv c.setTo acc else acc)
      acc ↔ ev ∈ acc := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ fun c' hc' => hne c' (List.mem_cons_of_mem c hc')]
    split_ifs
    · rw [mem_setEv]; simp [(hne c List.mem_cons_self).symm]
    · rfl

theorem mem_applyEvCtrls_of_ne (cs : List NsmbEvCtrl) (evs evs₁ : List ℕ) (ev : ℕ)
    (hne : ∀ c ∈ cs, c.targetEv ≠ ev) :
    ev ∈ applyEvCtrls cs evs evs₁ ↔ ev ∈ evs₁ :=
  mem_foldl_applyEvCtrls_of_ne cs evs evs₁ evs₁ ev hne

theorem mem_syncZones_of_ne (zones : List NsmbZone) (gs : List (ℕ × ℕ)) (evs : List ℕ) (ev : ℕ)
    (hne : ∀ z ∈ zones, z.ev ≠ ev) :
    ev ∈ syncZones zones gs evs ↔ ev ∈ evs := by
  induction zones generalizing evs with
  | nil => rfl
  | cons z rest ih =>
    simp only [syncZones_eq, List.foldl_cons] at ih ⊢
    rw [ih _ fun z' hz' => hne z' (List.mem_cons_of_mem z hz'), mem_setEv]
    simp [(hne z List.mem_cons_self).symm]

theorem mem_syncZones_of_mem (zones : List NsmbZone) (gs : List (ℕ × ℕ)) (evs : List ℕ)
    (z : NsmbZone) (hz : z ∈ zones) (huniq : ∀ z' ∈ zones, z'.ev = z.ev → z' = z) :
    z.ev ∈ syncZones zones gs evs ↔ ∃ p ∈ z.tiles, p ∈ gs := by
  induction zones generalizing evs with
  | nil => simp at hz
  | cons a rest ih =>
    simp only [syncZones_eq, List.foldl_cons]
    rcases List.mem_cons.1 hz with hza | hrest
    · subst hza
      by_cases hnot : ∀ z' ∈ rest, z'.ev ≠ z.ev
      · change z.ev ∈ syncZones rest gs _ ↔ _
        rw [mem_syncZones_of_ne _ _ _ _ hnot, mem_setEv]
        simp
      · push Not at hnot
        rcases hnot with ⟨z', hz', heq⟩
        have hzz' : z' = z := huniq z' (List.mem_cons_of_mem z hz') heq
        subst hzz'
        exact ih _ hz' fun z'' hz'' h => huniq z'' (List.mem_cons_of_mem z' hz'') h
    · exact ih _ hrest fun z' hz' => huniq z' (List.mem_cons_of_mem a hz')

end NsmbEvalHelpers

section NsmbCompilerProps

theorem evGad_inj {k₁ s₁ k₂ s₂ : ℕ} (hs₁ : s₁ < 12) (hs₂ : s₂ < 12)
    (h : evGad k₁ s₁ = evGad k₂ s₂) : k₁ = k₂ ∧ s₁ = s₂ := by
  simp only [evGad_eq] at h
  have hk : k₁ = k₂ := by omega
  subst hk; exact ⟨rfl, by omega⟩

theorem evGad_ne_evPortOW (prob : ReachProblem ℕ IncDecNZPZLoc)
    {k s : ℕ} (hk : k < prob.system.gadgets.length) (hs : s < 12) (k' idx : ℕ) :
    evGad k s ≠ evPortOW prob k' idx := by
  simp only [evGad_eq, evPortOW_eq]; omega

theorem evGad_ne_evXover (prob : ReachProblem ℕ IncDecNZPZLoc)
    {k s : ℕ} (hk : k < prob.system.gadgets.length) (hs : s < 12) (c r : ℕ) :
    evGad k s ≠ evXover prob c r := by
  simp only [evGad_eq, evXover_eq]; omega

theorem evPortOW_ne_evXover (prob : ReachProblem ℕ IncDecNZPZLoc)
    {k idx : ℕ} (hk : k < prob.system.gadgets.length) (hi : idx < 6) (c r : ℕ) :
    evPortOW prob k idx ≠ evXover prob c r := by
  simp only [evPortOW_eq, evXover_eq]; omega

theorem evPortOW_inj (prob : ReachProblem ℕ IncDecNZPZLoc)
    {k₁ idx₁ k₂ idx₂ : ℕ} (h₁ : idx₁ < 6) (h₂ : idx₂ < 6)
    (h : evPortOW prob k₁ idx₁ = evPortOW prob k₂ idx₂) : k₁ = k₂ ∧ idx₁ = idx₂ := by
  simp only [evPortOW_eq] at h
  have hk : k₁ = k₂ := by omega
  subst hk; exact ⟨rfl, by omega⟩

theorem evXover_inj (prob : ReachProblem ℕ IncDecNZPZLoc)
    {c₁ r₁ c₂ r₂ : ℕ} (hr₁ : r₁ ≤ maxVertexBound prob) (hr₂ : r₂ ≤ maxVertexBound prob)
    (h : evXover prob c₁ r₁ = evXover prob c₂ r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  simp only [evXover_eq] at h
  have hlin : c₁ * (maxVertexBound prob + 1) + r₁ = c₂ * (maxVertexBound prob + 1) + r₂ := by
    omega
  have hc : c₁ = c₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hle : (c₁ + 1) * (maxVertexBound prob + 1) ≤ c₂ * (maxVertexBound prob + 1) :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
    · have hle : (c₂ + 1) * (maxVertexBound prob + 1) ≤ c₁ * (maxVertexBound prob + 1) :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
  subst hc; exact ⟨rfl, by omega⟩

theorem spawners_y_eq_one (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    {p : ℕ × ℕ} (hp : p ∈ (compileToNsmb game prob).spawners) : p.2 = 1 := by
  simp only [compileToNsmb_eq] at hp
  simp only [List.mem_map, List.mem_range] at hp
  rcases hp with ⟨k, _, rfl⟩
  rfl

theorem evCtrls_target_in_slots (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    {c : NsmbEvCtrl} (hc : c ∈ (compileToNsmb game prob).evCtrls) :
    ∃ k < prob.system.gadgets.length,
      c.targetEv = evGad k 1 ∨ c.targetEv = evGad k 2 ∨
        c.targetEv = evGad k 4 ∨ c.targetEv = evGad k 5 := by
  simp only [compileToNsmb_eq] at hc
  simp only [List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨k, hk, hc'⟩
  simp only [nsmbGadEvCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨k, hk, by simp⟩

theorem zones_ev_in_slots (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    {z : NsmbZone} (hz : z ∈ (compileToNsmb game prob).zones) :
    ∃ k < prob.system.gadgets.length,
      z.ev = evGad k 6 ∨ z.ev = evGad k 7 ∨ z.ev = evGad k 8 := by
  simp only [compileToNsmb_eq] at hz
  simp only [List.mem_flatMap, List.mem_range] at hz
  rcases hz with ⟨k, hk, hz'⟩
  simp only [nsmbGadZones_eq, List.mem_cons, List.not_mem_nil, or_false] at hz'
  rcases hz' with rfl | rfl | rfl <;> exact ⟨k, hk, by simp⟩

theorem zones_unique (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    {z₁ z₂ : NsmbZone} (hz₁ : z₁ ∈ (compileToNsmb game prob).zones)
    (hz₂ : z₂ ∈ (compileToNsmb game prob).zones) (hev : z₁.ev = z₂.ev) : z₁ = z₂ := by
  simp only [compileToNsmb_eq] at hz₁ hz₂
  simp only [List.mem_flatMap, List.mem_range] at hz₁ hz₂
  rcases hz₁ with ⟨k₁, _, hz₁'⟩
  rcases hz₂ with ⟨k₂, _, hz₂'⟩
  simp only [nsmbGadZones_eq, List.mem_cons, List.not_mem_nil, or_false] at hz₁' hz₂'
  rcases hz₁' with rfl | rfl | rfl <;> rcases hz₂' with rfl | rfl | rfl <;>
    dsimp only at hev <;>
    (have hij := evGad_inj (by omega) (by omega) hev; obtain ⟨rfl, h2⟩ := hij
     first | rfl | omega)

private theorem mem_nsmbCellXoverCtrls (prob : ReachProblem ℕ IncDecNZPZLoc) (c' r : ℕ)
    {c : NsmbLocCtrl} (hc : c ∈ nsmbCellXoverCtrls prob c' r) :
    r ≠ 0 ∧ c ∈ nsmbXoverCtrls c' r (evXover prob c' r) := by
  simp only [nsmbCellXoverCtrls_eq] at hc
  split_ifs at hc with hr0
  · simp at hc
  · exact ⟨hr0, hc⟩
  · simp at hc
  · exact ⟨hr0, hc⟩
  · simp at hc
  · simp at hc

theorem locCtrls_player_y_gt_15_or (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    {c : NsmbLocCtrl} (hc : c ∈ (compileToNsmb game prob).locCtrls) (hp : c.onPlayer = true) :
    c.y ≤ 12 ∨ (16 ≤ c.y ∧ (c.y % 16 = 5 ∨ c.y % 16 = 7 ∨ c.y % 16 = 1 ∨
      c.y % 16 = 8 ∨ c.y % 16 = 14)) := by
  simp only [compileToNsmb_eq] at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (⟨k, _, hc'⟩ | ⟨k, _, idx, _, hc'⟩) | ⟨c', _, r, _, hc'⟩
  · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · simp only [nsmbOneWayCtrls_eq] at hc'
    split_ifs at hc' <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
      rcases hc' with rfl | rfl <;> dsimp only <;> right <;> refine ⟨by omega, ?_⟩ <;> omega
  · obtain ⟨hr0, hxov⟩ := mem_nsmbCellXoverCtrls prob c' r hc'
    simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hxov
    rcases hxov with rfl | rfl | rfl | rfl <;> dsimp only <;> right <;>
      refine ⟨by omega, ?_⟩ <;> omega

theorem locCtrls_player_unique (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    {c₁ c₂ : NsmbLocCtrl} (hc₁ : c₁ ∈ (compileToNsmb game prob).locCtrls)
    (hc₂ : c₂ ∈ (compileToNsmb game prob).locCtrls)
    (hp₁ : c₁.onPlayer = true) (hp₂ : c₂.onPlayer = true)
    (hx : c₁.x = c₂.x) (hy : c₁.y = c₂.y) : c₁ = c₂ := by
  simp only [compileToNsmb_eq] at hc₁ hc₂
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc₁ hc₂
  have gadBounds : ∀ {k c}, c ∈ nsmbGadLocCtrls k → c.onPlayer = true →
      c.y ≤ 12 ∧ 16 + 96 * k ≤ c.x ∧ c.x < 16 + 96 * (k + 1) := by
    intro k c hc hp
    simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hp ⊢ <;> first | exact False.elim (Bool.noConfusion hp) | omega
  have portBounds : ∀ {k idx c}, idx < 6 →
      c ∈ nsmbOneWayCtrls (16 * (1 + 6 * k + idx) + 8)
        (16 * ((prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) + 1) + 5)
        (16 * ((prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) + 1) + 7)
        (evPortOW prob k idx) (nsmbIdxIsDown idx) →
      16 ≤ c.y ∧ c.x / 16 = 1 + 6 * k + idx ∧ (c.y % 16 = 5 ∨ c.y % 16 = 7) := by
    intro k idx c _ hc
    simp only [nsmbOneWayCtrls_eq] at hc
    split_ifs at hc <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;>
      rcases hc with rfl | rfl <;> dsimp only <;> refine ⟨by omega, by omega, by omega⟩
  have xoverBounds : ∀ {c' r c}, c ∈ nsmbCellXoverCtrls prob c' r →
      16 ≤ c.y ∧ c.x / 16 = c' ∧ c.y / 16 = r ∧
        (c.y % 16 = 1 ∨ c.y % 16 = 8 ∨ c.y % 16 = 14) := by
    intro c' r c hc
    obtain ⟨hr0, hxov⟩ := mem_nsmbCellXoverCtrls prob c' r hc
    simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hxov
    rcases hxov with rfl | rfl | rfl | rfl <;> dsimp only <;>
      refine ⟨by omega, by omega, by omega, by omega⟩
  rcases hc₁ with (⟨k₁, _, hc₁'⟩ | ⟨k₁, _, idx₁, hidx₁, hc₁'⟩) | ⟨c₁', _, r₁, _, hc₁'⟩ <;>
    rcases hc₂ with (⟨k₂, _, hc₂'⟩ | ⟨k₂, _, idx₂, hidx₂, hc₂'⟩) | ⟨c₂', _, r₂, _, hc₂'⟩
  · have hb₁ := gadBounds hc₁' hp₁
    have hb₂ := gadBounds hc₂' hp₂
    have hk : k₁ = k₂ := by omega
    subst hk
    simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc₁' hc₂'
    rcases hc₁' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc₂' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hx hy <;> first | rfl | omega
  · have hb₁ := gadBounds hc₁' hp₁
    have hb₂ := portBounds hidx₂ hc₂'
    omega
  · have hb₁ := gadBounds hc₁' hp₁
    have hb₂ := xoverBounds hc₂'
    omega
  · have hb₁ := portBounds hidx₁ hc₁'
    have hb₂ := gadBounds hc₂' hp₂
    omega
  · have hb₁ := portBounds hidx₁ hc₁'
    have hb₂ := portBounds hidx₂ hc₂'
    have hk : k₁ = k₂ := by omega
    have hi : idx₁ = idx₂ := by omega
    subst hk; subst hi
    simp only [nsmbOneWayCtrls_eq] at hc₁' hc₂'
    split_ifs at hc₁' hc₂' <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₁' hc₂' <;>
      rcases hc₁' with rfl | rfl <;> rcases hc₂' with rfl | rfl <;>
      dsimp only at hy <;> first | rfl | omega
  · have hb₁ := portBounds hidx₁ hc₁'
    have hb₂ := xoverBounds hc₂'
    omega
  · have hb₁ := xoverBounds hc₁'
    have hb₂ := gadBounds hc₂' hp₂
    omega
  · have hb₁ := xoverBounds hc₁'
    have hb₂ := portBounds hidx₂ hc₂'
    omega
  · have hb₁ := xoverBounds hc₁'
    have hb₂ := xoverBounds hc₂'
    have hce : c₁' = c₂' := by omega
    have hre : r₁ = r₂ := by omega
    subst hce; subst hre
    obtain ⟨_, hxov₁⟩ := mem_nsmbCellXoverCtrls prob c₁' r₁ hc₁'
    obtain ⟨_, hxov₂⟩ := mem_nsmbCellXoverCtrls prob c₁' r₁ hc₂'
    simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hxov₁ hxov₂
    rcases hxov₁ with rfl | rfl | rfl | rfl <;> rcases hxov₂ with rfl | rfl | rfl | rfl <;>
      dsimp only at hx hy <;> first | rfl | omega

theorem locCtrls_player_match_target (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (c : NsmbLocCtrl) (hc : c ∈ (compileToNsmb game prob).locCtrls) (hp : c.onPlayer = true)
    (evs : List ℕ) :
    c.targetEv ∈ applyLocCtrls (compileToNsmb game prob).locCtrls true c.x c.y evs ↔
      c.setTo = true := by
  refine mem_applyLocCtrls_of_unique _ true c.x c.y evs c hc ⟨hp, rfl, rfl⟩ ?_
  intro c' hc' hp' hx' hy' _
  have heq := locCtrls_player_unique game prob hc' hc hp' hp hx' hy'
  subst heq; rfl

end NsmbCompilerProps

section NsmbCompleteness

/-- At rest between macro-steps in completeness, Mario is at `(8, 16*(v+1)+8)` and all Goombas sit
purely in the gadget pits `(16 + 96*k + 4, 0)` with multiplicities matching counter list `qs`. -/
@[expose] def GoodRest (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (v : ℕ)
    (s : NsmbState) : Prop :=
  v < maxVertexBound prob ∧
  qs.length = prob.system.gadgets.length ∧
  s.px = 8 ∧
  s.py = 16 * (v + 1) + 8 ∧
  (∀ k < prob.system.gadgets.length,
    s.goombas.count (16 + 96 * k + 4, 0) = qs[k]?.getD 0) ∧
  (∀ p ∈ s.goombas, ∃ k < prob.system.gadgets.length, p = (16 + 96 * k + 4, 0)) ∧
  ∀ k < prob.system.gadgets.length,
    evGad k 0 ∉ s.activeEvents ∧
    evGad k 1 ∉ s.activeEvents ∧
    evGad k 3 ∉ s.activeEvents ∧
    evGad k 4 ∉ s.activeEvents ∧
    evGad k 7 ∉ s.activeEvents ∧
    evGad k 8 ∉ s.activeEvents ∧
    (evGad k 6 ∈ s.activeEvents ↔ 0 < qs[k]?.getD 0)

theorem goodRest_init (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc) :
    GoodRest prob (prob.system.gadgets.map GadgetInst.init) prob.start
      (nsmbInitState (compileToNsmb game prob)) := by
  refine ⟨lt_maxVertexBound_start prob, by simp, rfl, rfl, ?_, ?_, ?_⟩
  · intro k hk
    simp only [nsmbInitState_eq, compileToNsmb_eq]
    have hcount : ∀ {n : ℕ}, n ≤ prob.system.gadgets.length →
        ((List.range n).flatMap fun i =>
          List.replicate (prob.system.gadgets[i]?.getD ⟨0, fun _ => 0⟩).init
            (16 + 96 * i + 4, 0)).count (16 + 96 * k + 4, 0) =
          if k < n then (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).init else 0 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.flatMap_append, List.count_append, ih (by omega)]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_replicate]
        by_cases hklt : k < m
        · have hklt' : k < m + 1 := by omega
          have hneq : (16 + 96 * m + 4, 0) ≠ (16 + 96 * k + 4, 0) := by
            intro heq; have h1 := (Prod.mk.inj heq).1; omega
          simp [hklt, hklt', hneq]
        · by_cases hkeq : k = m
          · subst hkeq
            simp
          · have hklt' : ¬(k < m + 1) := by omega
            have hneq : (16 + 96 * m + 4, 0) ≠ (16 + 96 * k + 4, 0) := by
              intro heq; have h1 := (Prod.mk.inj heq).1; omega
            simp [hklt, hklt', hneq]
    rw [hcount (le_refl _)]
    simp only [hk, ite_true, List.getElem?_map, List.getElem?_eq_getElem hk]
    rfl
  · intro p hp
    simp only [nsmbInitState_eq, compileToNsmb_eq] at hp
    simp only [List.mem_flatMap, List.mem_range, List.mem_replicate] at hp
    rcases hp with ⟨k, hk, _, rfl⟩
    exact ⟨k, hk, rfl⟩
  · intro k hk
    simp only [nsmbInitState_eq, compileToNsmb_eq]
    have hno : ∀ s' ∈ [0, 1, 3, 4], evGad k s' ∉
        syncZones ((List.range prob.system.gadgets.length).flatMap nsmbGadZones)
          ((List.range prob.system.gadgets.length).flatMap fun k' =>
            List.replicate (prob.system.gadgets[k']?.getD ⟨0, fun _ => 0⟩).init
              (16 + 96 * k' + 4, 0)) [] := by
      intro s' hs'
      rw [mem_syncZones_of_ne]
      · simp
      · intro z hz heq
        simp only [List.mem_flatMap, List.mem_range] at hz
        rcases hz with ⟨k', _, hz'⟩
        simp only [nsmbGadZones_eq, List.mem_cons, List.not_mem_nil, or_false] at hz'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        have hs'lt : s' < 12 := by rcases hs' with rfl | rfl | rfl | rfl <;> omega
        rcases hz' with rfl | rfl | rfl <;> dsimp only at heq
        · have hij := evGad_inj hs'lt (by omega) heq.symm
          rcases hs' with rfl | rfl | rfl | rfl <;> omega
        · have hij := evGad_inj hs'lt (by omega) heq.symm
          rcases hs' with rfl | rfl | rfl | rfl <;> omega
        · have hij := evGad_inj hs'lt (by omega) heq.symm
          rcases hs' with rfl | rfl | rfl | rfl <;> omega
    have hzmem : ∀ z, z ∈ (List.range prob.system.gadgets.length).flatMap nsmbGadZones →
        (z.ev ∈ syncZones ((List.range prob.system.gadgets.length).flatMap nsmbGadZones)
          ((List.range prob.system.gadgets.length).flatMap fun k' =>
            List.replicate (prob.system.gadgets[k']?.getD ⟨0, fun _ => 0⟩).init
              (16 + 96 * k' + 4, 0)) [] ↔
          ∃ p ∈ z.tiles, p ∈ (List.range prob.system.gadgets.length).flatMap fun k' =>
            List.replicate (prob.system.gadgets[k']?.getD ⟨0, fun _ => 0⟩).init
              (16 + 96 * k' + 4, 0)) := by
      intro z hz
      apply mem_syncZones_of_mem _ _ _ z hz
      intro z' hz' heq
      exact zones_unique game prob (by simpa [compileToNsmb_eq] using hz')
        (by simpa [compileToNsmb_eq] using hz) heq
    have hz7 : evGad k 7 ∉ syncZones ((List.range prob.system.gadgets.length).flatMap nsmbGadZones)
        ((List.range prob.system.gadgets.length).flatMap fun k' =>
          List.replicate (prob.system.gadgets[k']?.getD ⟨0, fun _ => 0⟩).init
            (16 + 96 * k' + 4, 0)) [] := by
      have hmem : (⟨evGad k 7, [(16 + 96 * k + 2, 1), (16 + 96 * k + 3, 1),
          (16 + 96 * k + 4, 1)]⟩ : NsmbZone) ∈
          (List.range prob.system.gadgets.length).flatMap nsmbGadZones := by
        simp only [List.mem_flatMap, List.mem_range]; refine ⟨k, hk, ?_⟩; simp [nsmbGadZones_eq]
      rw [hzmem _ hmem]
      rintro ⟨p, hpz, hpg⟩
      simp only [List.mem_flatMap, List.mem_range, List.mem_replicate] at hpg
      rcases hpg with ⟨k', _, _, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
      rcases hpz with h | h | h <;> have h2 := (Prod.mk.inj h).2 <;> omega
    have hz8 : evGad k 8 ∉ syncZones ((List.range prob.system.gadgets.length).flatMap nsmbGadZones)
        ((List.range prob.system.gadgets.length).flatMap fun k' =>
          List.replicate (prob.system.gadgets[k']?.getD ⟨0, fun _ => 0⟩).init
            (16 + 96 * k' + 4, 0)) [] := by
      have hmem : (⟨evGad k 8, [(16 + 96 * k + 5, 0), (16 + 96 * k + 6, 0)]⟩ : NsmbZone) ∈
          (List.range prob.system.gadgets.length).flatMap nsmbGadZones := by
        simp only [List.mem_flatMap, List.mem_range]; refine ⟨k, hk, ?_⟩; simp [nsmbGadZones_eq]
      rw [hzmem _ hmem]
      rintro ⟨p, hpz, hpg⟩
      simp only [List.mem_flatMap, List.mem_range, List.mem_replicate] at hpg
      rcases hpg with ⟨k', _, _, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
      rcases hpz with h | h <;> have h1 := (Prod.mk.inj h).1 <;> omega
    have hz6 : evGad k 6 ∈ syncZones ((List.range prob.system.gadgets.length).flatMap nsmbGadZones)
        ((List.range prob.system.gadgets.length).flatMap fun k' =>
          List.replicate (prob.system.gadgets[k']?.getD ⟨0, fun _ => 0⟩).init
            (16 + 96 * k' + 4, 0)) [] ↔
        0 < (List.map GadgetInst.init prob.system.gadgets)[k]?.getD 0 := by
      have hmem : (⟨evGad k 6, [(16 + 96 * k + 4, 0)]⟩ : NsmbZone) ∈
          (List.range prob.system.gadgets.length).flatMap nsmbGadZones := by
        simp only [List.mem_flatMap, List.mem_range]; refine ⟨k, hk, ?_⟩; simp [nsmbGadZones_eq]
      rw [hzmem _ hmem]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left,
        List.mem_flatMap, List.mem_range, List.mem_replicate, List.getElem?_map,
        List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
      constructor
      · rintro ⟨k', hk', hpos, heq⟩
        have hk'eq : k' = k := by have h1 := (Prod.mk.inj heq).1; omega
        subst hk'eq
        rw [List.getElem?_eq_getElem hk', Option.getD_some] at hpos
        exact Nat.pos_of_ne_zero hpos
      · intro hpos
        refine ⟨k, hk, ?_, rfl⟩
        rw [List.getElem?_eq_getElem hk, Option.getD_some]
        exact Nat.ne_of_gt hpos
    refine ⟨hno 0 (by simp), hno 1 (by simp), hno 3 (by simp), hno 4 (by simp), hz7, hz8, hz6⟩

/-- Existence of a valid `NsmbLevel` execution trace from `s` ending at `s'`. -/
@[expose] def NsmbReaches (lvl : NsmbLevel) (s s' : NsmbState) : Prop :=
  ∃ tr : List NsmbState, validNsmbTrace lvl s tr = true ∧ tr.getLastD s = s'

theorem nsmbReaches_refl (lvl : NsmbLevel) (s : NsmbState) : NsmbReaches lvl s s :=
  ⟨[], rfl, rfl⟩

theorem nsmbReaches_trans {lvl : NsmbLevel} {s₁ s₂ s₃ : NsmbState}
    (h₁ : NsmbReaches lvl s₁ s₂) (h₂ : NsmbReaches lvl s₂ s₃) : NsmbReaches lvl s₁ s₃ := by
  rcases h₁ with ⟨tr₁, hv₁, hl₁⟩
  rcases h₂ with ⟨tr₂, hv₂, hl₂⟩
  subst hl₁
  obtain ⟨hv, hl⟩ := validNsmbTrace_append lvl s₁ tr₁ tr₂ hv₁ hv₂
  exact ⟨tr₁ ++ tr₂, hv, by rw [hl, hl₂]⟩

/-- Result of a single player movement step to `(x, y)` in `lvl`. -/
@[expose] def stepPlayerState (lvl : NsmbLevel) (s : NsmbState) (p : ℕ × ℕ) : NsmbState :=
  { px := p.1
    py := p.2
    goombas := s.goombas
    activeEvents := syncZones lvl.zones s.goombas (applyCtrls lvl true p.1 p.2 s.activeEvents) }

/-- Unfolding equation for `stepPlayerState`. -/
theorem stepPlayerState_eq (lvl : NsmbLevel) (s : NsmbState) (p : ℕ × ℕ) :
    stepPlayerState lvl s p =
      { px := p.1
        py := p.2
        goombas := s.goombas
        activeEvents :=
          syncZones lvl.zones s.goombas (applyCtrls lvl true p.1 p.2 s.activeEvents) } := rfl

theorem nsmbReaches_player (lvl : NsmbLevel) (s : NsmbState) (p : ℕ × ℕ)
    (hadj : p ∈ playerAdj s.px s.py)
    (hopen : nsmbTileBlocking lvl s.activeEvents p = false)
    (hfree : p ∉ s.goombas) :
    NsmbReaches lvl s (stepPlayerState lvl s p) :=
  ⟨[stepPlayerState lvl s p],
    by simp [validNsmbTrace_cons, validNsmbTrace_nil, stepPlayerState,
      nsmbStep_player lvl s p hadj hopen hfree], rfl⟩

theorem nsmbReaches_spawn (lvl : NsmbLevel) (s : NsmbState) (p : ℕ × ℕ)
    (hsp : p ∈ lvl.spawners) (hfreeG : p ∉ s.goombas) (hfreeP : p ≠ (s.px, s.py))
    (hopen : nsmbTileBlocking lvl s.activeEvents p = false) :
    NsmbReaches lvl s
      { px := s.px
        py := s.py
        goombas := p :: s.goombas
        activeEvents := syncZones lvl.zones (p :: s.goombas) s.activeEvents } :=
  ⟨[_], by simp [validNsmbTrace_cons, validNsmbTrace_nil,
    nsmbStep_spawn lvl s p hsp hfreeG hfreeP hopen], rfl⟩

theorem nsmbReaches_enemy (lvl : NsmbLevel) (s : NsmbState) (i nx ny : ℕ) (isVert : Bool)
    (hi : i < s.goombas.length)
    (hadj : (nx, ny, isVert) ∈ enemyAdj (s.goombas[i]).1 (s.goombas[i]).2)
    (hopen : nsmbTileBlocking lvl s.activeEvents (nx, ny) = false)
    (hfreeP : (nx, ny) ≠ (s.px, s.py)) (hnsp : (nx, ny) ∉ lvl.spawners)
    (hvert : isVert = true ∨ (nx, ny) ∉ s.goombas) :
    let gs' := if enemyDespawnsAt lvl.locCtrls nx ny
      then removeAt s.goombas i else s.goombas.set i (nx, ny)
    NsmbReaches lvl s
      { px := s.px
        py := s.py
        goombas := gs'
        activeEvents := syncZones lvl.zones gs' (applyCtrls lvl false nx ny s.activeEvents) } :=
  ⟨[_], by simp [validNsmbTrace_cons, validNsmbTrace_nil,
    nsmbStep_enemy lvl s i nx ny isVert hi hadj hopen hfreeP hnsp
    hvert], rfl⟩

/-- Counter pit counts and `evGad` rest invariants for completeness traces. -/
@[expose] def GoodGoombas (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (s : NsmbState) :
    Prop :=
  qs.length = prob.system.gadgets.length ∧
  (∀ k < prob.system.gadgets.length, s.goombas.count (16 + 96 * k + 4, 0) = qs[k]?.getD 0) ∧
  ∀ p ∈ s.goombas, ∃ k < prob.system.gadgets.length, p = (16 + 96 * k + 4, 0)

/-- Rest-state event invariant requiring all transient gadget events to be cleared and zero-test
event `evGad k 6` to match `0 < qs[k]?.getD 0`. -/
@[expose] def GoodEvs (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (evs : List ℕ) :
    Prop :=
  ∀ k < prob.system.gadgets.length,
    evGad k 0 ∉ evs ∧ evGad k 1 ∉ evs ∧ evGad k 3 ∉ evs ∧ evGad k 4 ∉ evs ∧
    evGad k 7 ∉ evs ∧ evGad k 8 ∉ evs ∧ (evGad k 6 ∈ evs ↔ 0 < qs[k]?.getD 0)

theorem goodRest_iff_parts (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (v : ℕ)
    (s : NsmbState) :
    GoodRest prob qs v s ↔
      v < maxVertexBound prob ∧ s.px = 8 ∧ s.py = 16 * (v + 1) + 8 ∧
        GoodGoombas prob qs s ∧ GoodEvs prob qs s.activeEvents := by
  dsimp [GoodRest, GoodGoombas, GoodEvs]; tauto

theorem not_mem_goombas_of_y_pos {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ}
    {s : NsmbState} (hg : GoodGoombas prob qs s) {x y : ℕ} (hy : 0 < y) :
    (x, y) ∉ s.goombas := by
  intro hm
  rcases hg.2.2 (x, y) hm with ⟨k, _, heq⟩
  have h2 := (Prod.mk.inj heq).2; omega

theorem mem_playerAdj_right (x y : ℕ) : (x + 1, y) ∈ playerAdj x y := by
  simp [playerAdj_eq]

theorem mem_playerAdj_left {x y : ℕ} (hx : 0 < x) : (x - 1, y) ∈ playerAdj x y := by
  simp [playerAdj_eq, hx]

theorem mem_playerAdj_up (x y : ℕ) : (x, y + 1) ∈ playerAdj x y := by
  simp [playerAdj_eq]

theorem mem_playerAdj_down {x y : ℕ} (hy : 0 < y) : (x, y - 1) ∈ playerAdj x y := by
  simp [playerAdj_eq, hy]

theorem nsmbTileBlocking_compile_air (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (evs : List ℕ) {x y : ℕ}
    (hx : x < 16 * (nsmbColsMax prob + 1)) (hy : y < 16 * (maxVertexBound prob + 1))
    (hair : nsmbTileAt prob x y = .air) :
    nsmbTileBlocking (compileToNsmb game prob) evs (x, y) = false := by
  rw [nsmbTileBlocking_compile]
  simp [hx, hy, hair, nsmbIsSolidTile_eq]

theorem nsmbTileBlocking_compile_ev (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (evs : List ℕ) {x y ev : ℕ} {b : Bool}
    (hx : x < 16 * (nsmbColsMax prob + 1)) (hy : y < 16 * (maxVertexBound prob + 1))
    (htk : nsmbTileAt prob x y = .eventBlock ev b)
    (hopen : decide (ev ∈ evs) ≠ b) :
    nsmbTileBlocking (compileToNsmb game prob) evs (x, y) = false := by
  rw [nsmbTileBlocking_compile]
  simp only [hx, hy, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, htk,
    nsmbIsSolidTile_eq]
  cases hc : decide (ev ∈ evs) <;> cases b <;> simp_all

theorem applyEvCtrls_eq_of_no_trigger (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (evs evs₁ : List ℕ)
    (hno : ∀ k < prob.system.gadgets.length, ∀ s' ∈ [0, 2, 3, 5],
      evGad k s' ∈ evs₁ ↔ evGad k s' ∈ evs) :
    applyEvCtrls (compileToNsmb game prob).evCtrls evs evs₁ = evs₁ := by
  simp only [applyEvCtrls_eq, compileToNsmb_eq]
  have hfold : ∀ (cs : List NsmbEvCtrl) (acc : List ℕ),
      (∀ c ∈ cs, ∃ k < prob.system.gadgets.length,
        c.triggerEv = evGad k 0 ∨ c.triggerEv = evGad k 2 ∨
          c.triggerEv = evGad k 3 ∨ c.triggerEv = evGad k 5) →
      cs.foldl (fun acc c =>
        let wasOn := decide (c.triggerEv ∈ evs)
        let nowOn := decide (c.triggerEv ∈ evs₁)
        if wasOn != c.onState && nowOn == c.onState then setEv c.targetEv c.setTo acc else acc)
        acc = acc := by
    intro cs acc hcs
    induction cs generalizing acc with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.foldl_cons]
      obtain ⟨k, hk, ht⟩ := hcs c List.mem_cons_self
      have heq : decide (c.triggerEv ∈ evs₁) = decide (c.triggerEv ∈ evs) := by
        apply decide_eq_decide.2
        rcases ht with ht | ht | ht | ht <;> rw [ht] <;> exact hno k hk _ (by simp)
      rw [heq]
      have hfalse : (decide (c.triggerEv ∈ evs) != c.onState &&
          decide (c.triggerEv ∈ evs) == c.onState) = false := by
        cases decide (c.triggerEv ∈ evs) <;> cases c.onState <;> rfl
      rw [hfalse]
      exact ih acc fun d hd => hcs d (List.mem_cons_of_mem c hd)
  apply hfold
  intro c hc
  simp only [List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨k, hk, hc'⟩
  simp only [nsmbGadEvCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨k, hk, by simp⟩

theorem mem_applyLocCtrls_of_y_ge_16_evGad (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (isPlayer : Bool) (x y : ℕ) (hy : 16 ≤ y)
    (evs : List ℕ) {k slot : ℕ} (hk : k < prob.system.gadgets.length) (hslot : slot < 12) :
    evGad k slot ∈ applyLocCtrls (compileToNsmb game prob).locCtrls isPlayer x y evs ↔
      evGad k slot ∈ evs := by
  apply mem_applyLocCtrls_of_ne
  intro c hc hp hx hy'
  simp only [compileToNsmb_eq] at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (⟨k', _, hc'⟩ | ⟨k', _, idx', _, hc'⟩) | ⟨c', _, r', _, hc'⟩
  · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hy' <;> omega
  · simp only [nsmbOneWayCtrls_eq] at hc'
    split_ifs at hc' <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
      rcases hc' with rfl | rfl <;> dsimp only <;>
      exact (evGad_ne_evPortOW prob hk hslot k' idx').symm
  · obtain ⟨_, hxov⟩ := mem_nsmbCellXoverCtrls prob c' r' hc'
    simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hxov
    rcases hxov with rfl | rfl | rfl | rfl <;> dsimp only <;>
      exact (evGad_ne_evXover prob hk hslot c' r').symm

theorem stepPlayerState_preserves_y_ge_16 (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (s : NsmbState) (x y : ℕ) (hy : 16 ≤ y)
    (hg : GoodGoombas prob qs s)
    (hev : ∀ k < prob.system.gadgets.length,
      evGad k 0 ∉ s.activeEvents ∧ evGad k 1 ∉ s.activeEvents ∧
        evGad k 3 ∉ s.activeEvents ∧ evGad k 4 ∉ s.activeEvents) :
    let s' := stepPlayerState (compileToNsmb game prob) s (x, y)
    GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  dsimp only
  refine ⟨hg, ?_⟩
  have hev0 : ∀ ev ∈ [0, 1, 3, 4], ∀ k < prob.system.gadgets.length,
      evGad k ev ∉ (stepPlayerState (compileToNsmb game prob) s (x, y)).activeEvents := by
    intro slot hs k hk
    simp only [stepPlayerState, applyCtrls_eq]
    have hnoEv : applyEvCtrls (compileToNsmb game prob).evCtrls s.activeEvents
        (applyLocCtrls (compileToNsmb game prob).locCtrls true x y s.activeEvents) =
        applyLocCtrls (compileToNsmb game prob).locCtrls true x y s.activeEvents := by
      apply applyEvCtrls_eq_of_no_trigger
      intro k' hk' s' hs'
      apply mem_applyLocCtrls_of_y_ge_16_evGad game prob true x y hy s.activeEvents hk'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl <;> omega
    rw [hnoEv]
    have hslot : slot < 12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> omega
    rw [mem_syncZones_of_ne]
    · rw [mem_applyLocCtrls_of_y_ge_16_evGad game prob true x y hy s.activeEvents hk hslot]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact (hev k hk).1
      · exact (hev k hk).2.1
      · exact (hev k hk).2.2.1
      · exact (hev k hk).2.2.2
    · intro z hz heq
      obtain ⟨_, _, hzs⟩ := zones_ev_in_slots game prob hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hzs with h | h | h <;> rw [h] at heq <;>
        (have hij := evGad_inj (by omega) hslot heq;
         rcases hs with rfl | rfl | rfl | rfl <;> omega)
  have hzoneMem : ∀ z : NsmbZone, z ∈ (compileToNsmb game prob).zones →
      (z.ev ∈ (stepPlayerState (compileToNsmb game prob) s (x, y)).activeEvents ↔
        ∃ p ∈ z.tiles, p ∈ s.goombas) := by
    intro z hz
    dsimp [stepPlayerState]
    exact mem_syncZones_of_mem _ _ _ z hz fun z' hz' heq => zones_unique game prob hz' hz heq
  intro k hk
  have hz7m : (⟨evGad k 7, [(16 + 96 * k + 2, 1), (16 + 96 * k + 3, 1),
      (16 + 96 * k + 4, 1)]⟩ : NsmbZone) ∈ (compileToNsmb game prob).zones := by
    simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
    exact ⟨k, hk, by simp [nsmbGadZones_eq]⟩
  have hz8m : (⟨evGad k 8, [(16 + 96 * k + 5, 0), (16 + 96 * k + 6, 0)]⟩ : NsmbZone) ∈
      (compileToNsmb game prob).zones := by
    simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
    exact ⟨k, hk, by simp [nsmbGadZones_eq]⟩
  have hz6m : (⟨evGad k 6, [(16 + 96 * k + 4, 0)]⟩ : NsmbZone) ∈
      (compileToNsmb game prob).zones := by
    simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
    exact ⟨k, hk, by simp [nsmbGadZones_eq]⟩
  have hz7 : evGad k 7 ∉ (stepPlayerState (compileToNsmb game prob) s (x, y)).activeEvents := by
    rw [hzoneMem _ hz7m]
    rintro ⟨p, hpz, hpg⟩
    rcases hg.2.2 p hpg with ⟨k', _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
    rcases hpz with h | h | h <;> have h2 := (Prod.mk.inj h).2 <;> omega
  have hz8 : evGad k 8 ∉ (stepPlayerState (compileToNsmb game prob) s (x, y)).activeEvents := by
    rw [hzoneMem _ hz8m]
    rintro ⟨p, hpz, hpg⟩
    rcases hg.2.2 p hpg with ⟨k', _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
    rcases hpz with h | h <;> have h1 := (Prod.mk.inj h).1 <;> omega
  have hz6 : evGad k 6 ∈ (stepPlayerState (compileToNsmb game prob) s (x, y)).activeEvents ↔
      0 < qs[k]?.getD 0 := by
    rw [hzoneMem _ hz6m]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
    rw [← hg.2.1 k hk, List.count_pos_iff]
  refine ⟨hev0 0 (by simp) k hk, hev0 1 (by simp) k hk, hev0 3 (by simp) k hk,
    hev0 4 (by simp) k hk, hz7, hz8, hz6⟩

theorem mem_stepPlayer_y_ge_16_nonEvGad (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (s : NsmbState) (x y ev : ℕ) (hy : 16 ≤ y)
    (hnonZ : ∀ z ∈ (compileToNsmb game prob).zones, z.ev ≠ ev)
    (hnonLoc : ∀ c ∈ (compileToNsmb game prob).locCtrls,
      c.onPlayer = true → c.x = x → c.y = y → c.targetEv ≠ ev) :
    ev ∈ (stepPlayerState (compileToNsmb game prob) s (x, y)).activeEvents ↔
      ev ∈ s.activeEvents := by
  simp only [stepPlayerState, applyCtrls_eq]
  have hnoEv : applyEvCtrls (compileToNsmb game prob).evCtrls s.activeEvents
      (applyLocCtrls (compileToNsmb game prob).locCtrls true x y s.activeEvents) =
      applyLocCtrls (compileToNsmb game prob).locCtrls true x y s.activeEvents := by
    apply applyEvCtrls_eq_of_no_trigger
    intro k hk s' hs'
    apply mem_applyLocCtrls_of_y_ge_16_evGad game prob true x y hy s.activeEvents hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl <;> omega
  rw [hnoEv, mem_syncZones_of_ne _ _ _ _ hnonZ, mem_applyLocCtrls_of_ne _ _ _ _ _ _ hnonLoc]

theorem mem_stepPlayer_y_ge_16_match (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (s : NsmbState) (c : NsmbLocCtrl)
    (hc : c ∈ (compileToNsmb game prob).locCtrls) (hp : c.onPlayer = true) (hy : 16 ≤ c.y)
    (hnonZ : ∀ z ∈ (compileToNsmb game prob).zones, z.ev ≠ c.targetEv) :
    c.targetEv ∈ (stepPlayerState (compileToNsmb game prob) s (c.x, c.y)).activeEvents ↔
      c.setTo = true := by
  simp only [stepPlayerState, applyCtrls_eq]
  have hnoEv : applyEvCtrls (compileToNsmb game prob).evCtrls s.activeEvents
      (applyLocCtrls (compileToNsmb game prob).locCtrls true c.x c.y s.activeEvents) =
      applyLocCtrls (compileToNsmb game prob).locCtrls true c.x c.y s.activeEvents := by
    apply applyEvCtrls_eq_of_no_trigger
    intro k hk s' hs'
    apply mem_applyLocCtrls_of_y_ge_16_evGad game prob true c.x c.y hy s.activeEvents hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl <;> omega
  rw [hnoEv, mem_syncZones_of_ne _ _ _ _ hnonZ]
  exact locCtrls_player_match_target game prob c hc hp s.activeEvents

theorem nsmb_step_x_right (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (v : ℕ)
    (hg : GoodGoombas prob qs s)
    (hev : ∀ k < prob.system.gadgets.length,
      evGad k 0 ∉ s.activeEvents ∧ evGad k 1 ∉ s.activeEvents ∧
        evGad k 3 ∉ s.activeEvents ∧ evGad k 4 ∉ s.activeEvents)
    (hpy : s.py = 16 * (v + 1) + 8)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (s.px + 1, s.py) = false) :
    let s' := stepPlayerState (compileToNsmb game prob) s (s.px + 1, s.py)
    NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = s.px + 1 ∧ s'.py = s.py ∧ GoodGoombas prob qs s' ∧
        GoodEvs prob qs s'.activeEvents := by
  refine ⟨nsmbReaches_player _ s (s.px + 1, s.py) (mem_playerAdj_right s.px s.py) hopen
    (not_mem_goombas_of_y_pos hg (by omega)), rfl, rfl, ?_⟩
  exact stepPlayerState_preserves_y_ge_16 game prob qs s (s.px + 1) s.py (by omega) hg hev

theorem nsmb_step_x_left (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (v : ℕ)
    (hg : GoodGoombas prob qs s)
    (hev : ∀ k < prob.system.gadgets.length,
      evGad k 0 ∉ s.activeEvents ∧ evGad k 1 ∉ s.activeEvents ∧
        evGad k 3 ∉ s.activeEvents ∧ evGad k 4 ∉ s.activeEvents)
    (hpx : 0 < s.px) (hpy : s.py = 16 * (v + 1) + 8)
    (hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents (s.px - 1, s.py) = false) :
    let s' := stepPlayerState (compileToNsmb game prob) s (s.px - 1, s.py)
    NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = s.px - 1 ∧ s'.py = s.py ∧ GoodGoombas prob qs s' ∧
        GoodEvs prob qs s'.activeEvents := by
  refine ⟨nsmbReaches_player _ s (s.px - 1, s.py) (mem_playerAdj_left hpx) hopen
    (not_mem_goombas_of_y_pos hg (by omega)), rfl, rfl, ?_⟩
  exact stepPlayerState_preserves_y_ge_16 game prob qs s (s.px - 1) s.py (by omega) hg hev

theorem nsmb_walkRowRange_right (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v x₀ d : ℕ) (hv : v < maxVertexBound prob)
    (hxbd : x₀ + d < 16 * (nsmbColsMax prob + 1))
    (hair : ∀ j, j < d → nsmbTileAt prob (x₀ + j + 1) (16 * (v + 1) + 8) = .air) :
    ∀ s : NsmbState, s.px = x₀ → s.py = 16 * (v + 1) + 8 →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = x₀ + d ∧ s'.py = 16 * (v + 1) + 8 ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  induction d generalizing x₀ with
  | zero =>
    intro s hx hy hg hev
    exact ⟨s, nsmbReaches_refl _ s, hx, hy, hg, hev⟩
  | succ d ih =>
    intro s hx hy hg hev
    have hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
        (s.px + 1, s.py) = false := by
      rw [hx, hy]
      exact nsmbTileBlocking_compile_air game prob s.activeEvents (by omega) (by omega)
        (hair 0 (Nat.zero_lt_succ _))
    have h1 := nsmb_step_x_right game prob qs s v hg
      (fun k hk => ⟨(hev k hk).1, (hev k hk).2.1, (hev k hk).2.2.1, (hev k hk).2.2.2.1⟩)
      hy hopen
    rcases h1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
    have hr' := ih (x₀ + 1) (by omega)
      (fun j hj => by
        rw [show x₀ + 1 + j + 1 = x₀ + (j + 1) + 1 by omega]
        exact hair (j + 1) (by omega))
      (stepPlayerState (compileToNsmb game prob) s (s.px + 1, s.py)) (by omega) (by rw [hy1, hy])
      hg1 hev1
    rcases hr' with ⟨s', hr2, hx2, hy2, hg2, hev2⟩
    exact ⟨s', nsmbReaches_trans hr1 hr2, by omega, hy2, hg2, hev2⟩

theorem nsmb_walkRowRange_left (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (v x₀ d : ℕ) (hv : v < maxVertexBound prob) (hxge : d ≤ x₀)
    (hxbd : x₀ < 16 * (nsmbColsMax prob + 1))
    (hair : ∀ j, j < d → nsmbTileAt prob (x₀ - (j + 1)) (16 * (v + 1) + 8) = .air) :
    ∀ s : NsmbState, s.px = x₀ → s.py = 16 * (v + 1) + 8 →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = x₀ - d ∧ s'.py = 16 * (v + 1) + 8 ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  induction d generalizing x₀ with
  | zero =>
    intro s hx hy hg hev
    exact ⟨s, nsmbReaches_refl _ s, hx, hy, hg, hev⟩
  | succ d ih =>
    intro s hx hy hg hev
    have hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
        (s.px - 1, s.py) = false := by
      rw [hx, hy]
      exact nsmbTileBlocking_compile_air game prob s.activeEvents (by omega) (by omega)
        (hair 0 (Nat.zero_lt_succ _))
    have h1 := nsmb_step_x_left game prob qs s v hg
      (fun k hk => ⟨(hev k hk).1, (hev k hk).2.1, (hev k hk).2.2.1, (hev k hk).2.2.2.1⟩)
      (by omega) hy hopen
    rcases h1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
    have hr' := ih (x₀ - 1) (by omega) (by omega)
      (fun j hj => by
        rw [show x₀ - 1 - (j + 1) = x₀ - (j + 1 + 1) by omega]
        exact hair (j + 1) (by omega))
      (stepPlayerState (compileToNsmb game prob) s (s.px - 1, s.py)) (by omega) (by rw [hy1, hy])
      hg1 hev1
    rcases hr' with ⟨s', hr2, hx2, hy2, hg2, hev2⟩
    exact ⟨s', nsmbReaches_trans hr1 hr2, by omega, hy2, hg2, hev2⟩

theorem nsmbTileAt_row_c0 (prob : ReachProblem ℕ IncDecNZPZLoc) (v lx : ℕ)
    (hlx8 : 8 ≤ lx) (hlx16 : lx < 16) :
    nsmbTileAt prob lx (16 * (v + 1) + 8) = .air := by
  simp only [nsmbTileAt_eq]
  have hr : (16 * (v + 1) + 8) / 16 = v + 1 := by omega
  have hly : (16 * (v + 1) + 8) % 16 = 8 := by omega
  have hc : lx / 16 = 0 := Nat.div_eq_of_lt hlx16
  have hlx' : lx % 16 = lx := Nat.mod_eq_of_lt hlx16
  rw [hr, hly, hc, hlx']
  simp [hlx8]

private lemma nsmbTileAt_horiz_base (prob : ReachProblem ℕ IncDecNZPZLoc)
    (c v lx : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob) (hx : lx < 16) :
    nsmbTileAt prob (16 * c + lx) (16 * (v + 1) + 8) =
      if 1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length then
        if v < (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
            (nsmbPortOfIdx ((c - 1) % 6)) then
          nsmbXoverTile (evXover prob c (v + 1)) lx 8
        else .air
      else if 6 * prob.system.gadgets.length + 1 ≤ c ∧
          c ≤ 6 * prob.system.gadgets.length + prob.system.edges.length then
        let m := c - (1 + 6 * prob.system.gadgets.length)
        let e := prob.system.edges[m]?.getD (0, 0)
        if min e.1 e.2 < max e.1 e.2 then
          if v = min e.1 e.2 then .air
          else if min e.1 e.2 < v ∧ v < max e.1 e.2 then
            nsmbXoverTile (evXover prob c (v + 1)) lx 8
          else .air
        else .air
      else .solid := by
  simp only [nsmbTileAt_eq]
  have hcdiv : (16 * c + lx) / 16 = c := by omega
  have hrdiv : (16 * (v + 1) + 8) / 16 = v + 1 := by omega
  have hlxmod : (16 * c + lx) % 16 = lx := by omega
  have hlymod : (16 * (v + 1) + 8) % 16 = 8 := by omega
  rw [hcdiv, hrdiv, hlxmod, hlymod]
  simp only [show v + 1 ≠ 0 by omega, show c ≠ 0 by omega,
    show c ≠ nsmbColsMax prob by omega, ite_false, ite_true, ite_self, Nat.add_sub_cancel]

theorem nsmbTileAt_xover_horiz (prob : ReachProblem ℕ IncDecNZPZLoc)
    (c v lx : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob)
    (hx : lx < 16) (hlx2 : lx ≠ 2) (hlx13 : lx ≠ 13) :
    nsmbTileAt prob (16 * c + lx) (16 * (v + 1) + 8) = .air := by
  rw [nsmbTileAt_horiz_base prob c v lx hc1 hcC hx]
  simp only [nsmbColsMax_eq] at hcC
  by_cases h1 : c ≤ 6 * prob.system.gadgets.length
  · simp only [hc1, h1, and_self, ite_true]
    split_ifs <;> first | rfl | (simp only [nsmbXoverTile_eq]; simp [hlx2, hlx13])
  · simp only [show ¬(1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length) by omega, ite_false,
      show 6 * prob.system.gadgets.length + 1 ≤ c by omega,
      show c ≤ 6 * prob.system.gadgets.length + prob.system.edges.length by omega,
      and_self, ite_true]
    split_ifs <;> first | rfl | (simp only [nsmbXoverTile_eq]; simp [hlx2, hlx13])

theorem nsmbTileAt_cell_pred_r15 (prob : ReachProblem ℕ IncDecNZPZLoc)
    (c v : ℕ) (hc1 : 1 ≤ c) (hcC : c ≤ nsmbColsMax prob) :
    nsmbTileAt prob (16 * c - 1) (16 * (v + 1) + 8) = .air := by
  by_cases hc : c = 1
  · subst hc
    exact nsmbTileAt_row_c0 prob v 15 (by omega) (by omega)
  · have : 16 * c - 1 = 16 * (c - 1) + 15 := by omega
    rw [this]
    exact nsmbTileAt_xover_horiz prob (c - 1) v 15 (by omega) (by omega) (by omega)
      (by omega) (by omega)

theorem nsmbTileAt_nonXover_horiz (prob : ReachProblem ℕ IncDecNZPZLoc)
    (c v lx : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob) (hx : lx < 16)
    (hnot : (c ≤ 6 * prob.system.gadgets.length →
      v ≥ (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
        (nsmbPortOfIdx ((c - 1) % 6))) ∧
      (6 * prob.system.gadgets.length + 1 ≤ c →
      let m := c - (1 + 6 * prob.system.gadgets.length)
      let e := prob.system.edges[m]?.getD (0, 0)
      ¬(min e.1 e.2 < v ∧ v < max e.1 e.2))) :
    nsmbTileAt prob (16 * c + lx) (16 * (v + 1) + 8) = .air := by
  rw [nsmbTileAt_horiz_base prob c v lx hc1 hcC hx]
  simp only [nsmbColsMax_eq] at hcC
  by_cases h1 : c ≤ 6 * prob.system.gadgets.length
  · simp only [hc1, h1, and_self, ite_true]
    have hvge := hnot.1 h1
    simp only [show ¬(v < (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
      (nsmbPortOfIdx ((c - 1) % 6))) by omega, ite_false]
  · simp only [show ¬(1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length) by omega, ite_false,
      show 6 * prob.system.gadgets.length + 1 ≤ c by omega,
      show c ≤ 6 * prob.system.gadgets.length + prob.system.edges.length by omega,
      and_self, ite_true]
    have hn := hnot.2 (by omega)
    dsimp only at hn
    simp only [hn, ite_false]
    split_ifs <;> rfl

/-- Whether cell `(c, v + 1)` contains a crossover gadget in `compileToNsmb`. -/
@[expose] def IsXoverCell (prob : ReachProblem ℕ IncDecNZPZLoc) (c v : ℕ) : Prop :=
  (1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length ∧
    v < (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
      (nsmbPortOfIdx ((c - 1) % 6))) ∨
  (6 * prob.system.gadgets.length + 1 ≤ c ∧
    c ≤ 6 * prob.system.gadgets.length + prob.system.edges.length ∧
    let m := c - (1 + 6 * prob.system.gadgets.length)
    let e := prob.system.edges[m]?.getD (0, 0)
    min e.1 e.2 < v ∧ v < max e.1 e.2)

/-- Unfolding equation for `IsXoverCell`. -/
theorem IsXoverCell_eq (prob : ReachProblem ℕ IncDecNZPZLoc) (c v : ℕ) :
    IsXoverCell prob c v =
      ((1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length ∧
          v < (prob.system.gadgets[(c - 1) / 6]?.getD ⟨0, fun _ => 0⟩).port
            (nsmbPortOfIdx ((c - 1) % 6))) ∨
       (6 * prob.system.gadgets.length + 1 ≤ c ∧
          c ≤ 6 * prob.system.gadgets.length + prob.system.edges.length ∧
          let m := c - (1 + 6 * prob.system.gadgets.length)
          let e := prob.system.edges[m]?.getD (0, 0)
          min e.1 e.2 < v ∧ v < max e.1 e.2)) := rfl

theorem xoverCtrl_mem_of_isXoverCell (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) {c v : ℕ} (hxov : IsXoverCell prob c v) :
    ∀ ctrl ∈ nsmbXoverCtrls c (v + 1) (evXover prob c (v + 1)),
      ctrl ∈ (compileToNsmb game prob).locCtrls := by
  intro ctrl hctrl
  have hcb : c < nsmbColsMax prob + 1 := by
    rcases hxov with ⟨_, hc2, _⟩ | ⟨_, hc2, _⟩ <;> simp only [nsmbColsMax_eq] <;> omega
  have hvb : v + 1 < maxVertexBound prob + 1 := by
    rcases hxov with ⟨_, _, hlt⟩ | ⟨hc1, hc2, hlo, hhi⟩
    · have hklt : (c - 1) / 6 < prob.system.gadgets.length := by omega
      have hgm : prob.system.gadgets[(c - 1) / 6] ∈ prob.system.gadgets := List.getElem_mem hklt
      have hbd := lt_maxVertexBound_port prob hgm (nsmbPortOfIdx ((c - 1) % 6))
      rw [List.getElem?_eq_getElem hklt, Option.getD_some] at hlt
      omega
    · have hmlt : c - (1 + 6 * prob.system.gadgets.length) < prob.system.edges.length := by omega
      have hem : prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)] ∈ prob.system.edges :=
        List.getElem_mem hmlt
      have hbd := lt_maxVertexBound_edge prob hem
      rw [List.getElem?_eq_getElem hmlt, Option.getD_some] at hhi
      have : max (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]).1
          (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]).2 < maxVertexBound prob :=
        max_lt hbd.1 hbd.2
      omega
  simp only [compileToNsmb_eq]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  right
  refine ⟨c, hcb, v + 1, hvb, ?_⟩
  simp only [nsmbCellXoverCtrls_eq]
  rcases hxov with ⟨hc1, hc2, hlt⟩ | ⟨hc1, hc2, hlo, hhi⟩
  · simp [hc1, hc2, hlt, hctrl]
  · have hnot : ¬(1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length) := by omega
    simp [hnot, hc1, hc2, hlo, hhi, hctrl]

theorem evXover_not_zone (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (c r : ℕ) : ∀ z ∈ (compileToNsmb game prob).zones, z.ev ≠ evXover prob c r := by
  intro z hz heq
  obtain ⟨k, hk, hzs⟩ := zones_ev_in_slots game prob hz
  rcases hzs with h | h | h <;> rw [h] at heq
  · exact evGad_ne_evXover prob hk (by omega) c r heq
  · exact evGad_ne_evXover prob hk (by omega) c r heq
  · exact evGad_ne_evXover prob hk (by omega) c r heq

theorem evXover_not_locCtrl_of (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (c r : ℕ) (hr : r ≤ maxVertexBound prob) (x y : ℕ)
    (hx1 : x ≠ 16 * c + 1) (hx14 : x ≠ 16 * c + 14)
    (hnot8 : x ≠ 16 * c + 8 ∨ (y ≠ 16 * r + 1 ∧ y ≠ 16 * r + 14)) :
    ∀ ctrl ∈ (compileToNsmb game prob).locCtrls,
      ctrl.onPlayer = true → ctrl.x = x → ctrl.y = y →
      ctrl.targetEv ≠ evXover prob c r := by
  intro ctrl hc hp hx hy heq
  simp only [compileToNsmb_eq] at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (⟨k, hk, hc'⟩ | ⟨k, hk, idx, hidx, hc'⟩) | ⟨c', _, r', hr', hc'⟩
  · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hp heq
    all_goals first | exact Bool.noConfusion hp | exact evGad_ne_evXover prob hk (by omega) c r heq
  · simp only [nsmbOneWayCtrls_eq] at hc'
    split_ifs at hc' <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
      rcases hc' with rfl | rfl <;> dsimp only at heq <;>
      exact evPortOW_ne_evXover prob hk hidx c r heq
  · obtain ⟨hr0, hxov⟩ := mem_nsmbCellXoverCtrls prob c' r' hc'
    simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hxov
    rcases hxov with rfl | rfl | rfl | rfl <;> dsimp only at hx hy heq <;>
      obtain ⟨rfl, rfl⟩ := evXover_inj prob (by omega) hr heq
    · exact hx1 hx.symm
    · exact hx14 hx.symm
    · rcases hnot8 with h8 | ⟨h1, _⟩ <;> [exact h8 hx.symm; exact h1 hy.symm]
    · rcases hnot8 with h8 | ⟨_, h14⟩ <;> [exact h8 hx.symm; exact h14 hy.symm]

theorem evPortOW_not_zone (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k idx : ℕ) : ∀ z ∈ (compileToNsmb game prob).zones, z.ev ≠ evPortOW prob k idx := by
  intro z hz heq
  obtain ⟨k', hk', hzs⟩ := zones_ev_in_slots game prob hz
  rcases hzs with h | h | h <;> rw [h] at heq <;>
    exact evGad_ne_evPortOW prob hk' (by omega) k idx heq

theorem evPortOW_not_locCtrl_of (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k idx : ℕ) (hk : k < prob.system.gadgets.length) (hidx : idx < 6) (x y : ℕ)
    (hxy : y % 16 ≠ 5 ∧ y % 16 ≠ 7) :
    ∀ ctrl ∈ (compileToNsmb game prob).locCtrls,
      ctrl.onPlayer = true → ctrl.x = x → ctrl.y = y →
      ctrl.targetEv ≠ evPortOW prob k idx := by
  intro ctrl hc hp _ hy heq
  rcases locCtrls_player_y_gt_15_or game prob hc hp with h12 | ⟨h16, _⟩
  · simp only [compileToNsmb_eq] at hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
    rcases hc with (⟨k', hk', hc'⟩ | ⟨k', _, idx', _, hc'⟩) | ⟨c', _, r', _, hc'⟩
    · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at heq <;> exact evGad_ne_evPortOW prob hk' (by omega) k idx heq
    · simp only [nsmbOneWayCtrls_eq] at hc'
      split_ifs at hc' <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
        rcases hc' with rfl | rfl <;> dsimp only at h12 <;> omega
    · obtain ⟨hr0, hxov⟩ := mem_nsmbCellXoverCtrls prob c' r' hc'
      simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hxov
      rcases hxov with rfl | rfl | rfl | rfl <;> dsimp only at h12 <;> omega
  · simp only [compileToNsmb_eq] at hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
    rcases hc with (⟨k', hk', hc'⟩ | ⟨k', hk', idx', hidx', hc'⟩) | ⟨c', _, r', _, hc'⟩
    · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at h16 <;> omega
    · simp only [nsmbOneWayCtrls_eq] at hc'
      split_ifs at hc' <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
        rcases hc' with rfl | rfl <;> dsimp only at hy <;> omega
    · obtain ⟨_, hxov⟩ := mem_nsmbCellXoverCtrls prob c' r' hc'
      simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hxov
      rcases hxov with rfl | rfl | rfl | rfl <;> dsimp only at heq <;>
        exact (evPortOW_ne_evXover prob hk hidx c' r').symm heq

theorem nsmb_walkRowRange_right_preserves_ev (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (v x₀ d ev : ℕ)
    (hv : v < maxVertexBound prob) (hxbd : x₀ + d < 16 * (nsmbColsMax prob + 1))
    (hair : ∀ j, j < d → nsmbTileAt prob (x₀ + j + 1) (16 * (v + 1) + 8) = .air)
    (hnonZ : ∀ z ∈ (compileToNsmb game prob).zones, z.ev ≠ ev)
    (hnonL : ∀ j, j < d → ∀ c ∈ (compileToNsmb game prob).locCtrls,
      c.onPlayer = true → c.x = x₀ + j + 1 → c.y = 16 * (v + 1) + 8 → c.targetEv ≠ ev) :
    ∀ s : NsmbState, s.px = x₀ → s.py = 16 * (v + 1) + 8 →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents → ev ∉ s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = x₀ + d ∧ s'.py = 16 * (v + 1) + 8 ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents ∧ ev ∉ s'.activeEvents := by
  induction d generalizing x₀ with
  | zero =>
    intro s hx hy hg hev hne
    exact ⟨s, nsmbReaches_refl _ s, hx, hy, hg, hev, hne⟩
  | succ d ih =>
    intro s hx hy hg hev hne
    have hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
        (s.px + 1, s.py) = false := by
      rw [hx, hy]
      exact nsmbTileBlocking_compile_air game prob s.activeEvents (by omega) (by omega)
        (hair 0 (Nat.zero_lt_succ _))
    have h1 := nsmb_step_x_right game prob qs s v hg
      (fun k hk => ⟨(hev k hk).1, (hev k hk).2.1, (hev k hk).2.2.1, (hev k hk).2.2.2.1⟩)
      hy hopen
    rcases h1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
    have hne1 :
        ev ∉ (stepPlayerState (compileToNsmb game prob) s (s.px + 1, s.py)).activeEvents := by
      rw [mem_stepPlayer_y_ge_16_nonEvGad game prob s (s.px + 1) s.py ev (by omega) hnonZ
        (by rw [hx, hy]; exact hnonL 0 (Nat.zero_lt_succ _))]
      exact hne
    have hr' := ih (x₀ + 1) (by omega)
      (fun j hj => by
        rw [show x₀ + 1 + j + 1 = x₀ + (j + 1) + 1 by omega]
        exact hair (j + 1) (by omega))
      (fun j hj => by
        rw [show x₀ + 1 + j + 1 = x₀ + (j + 1) + 1 by omega]
        exact hnonL (j + 1) (by omega))
      (stepPlayerState (compileToNsmb game prob) s (s.px + 1, s.py)) (by omega) (by rw [hy1, hy])
      hg1 hev1 hne1
    rcases hr' with ⟨s', hr2, hx2, hy2, hg2, hev2, hne2⟩
    exact ⟨s', nsmbReaches_trans hr1 hr2, by omega, hy2, hg2, hev2, hne2⟩

theorem nsmb_walkRowRange_left_preserves_ev (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (v x₀ d ev : ℕ)
    (hv : v < maxVertexBound prob) (hxge : d ≤ x₀) (hxbd : x₀ < 16 * (nsmbColsMax prob + 1))
    (hair : ∀ j, j < d → nsmbTileAt prob (x₀ - (j + 1)) (16 * (v + 1) + 8) = .air)
    (hnonZ : ∀ z ∈ (compileToNsmb game prob).zones, z.ev ≠ ev)
    (hnonL : ∀ j, j < d → ∀ c ∈ (compileToNsmb game prob).locCtrls,
      c.onPlayer = true → c.x = x₀ - (j + 1) → c.y = 16 * (v + 1) + 8 → c.targetEv ≠ ev) :
    ∀ s : NsmbState, s.px = x₀ → s.py = 16 * (v + 1) + 8 →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents → ev ∉ s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = x₀ - d ∧ s'.py = 16 * (v + 1) + 8 ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents ∧ ev ∉ s'.activeEvents := by
  induction d generalizing x₀ with
  | zero =>
    intro s hx hy hg hev hne
    exact ⟨s, nsmbReaches_refl _ s, hx, hy, hg, hev, hne⟩
  | succ d ih =>
    intro s hx hy hg hev hne
    have hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
        (s.px - 1, s.py) = false := by
      rw [hx, hy]
      exact nsmbTileBlocking_compile_air game prob s.activeEvents (by omega) (by omega)
        (hair 0 (Nat.zero_lt_succ _))
    have h1 := nsmb_step_x_left game prob qs s v hg
      (fun k hk => ⟨(hev k hk).1, (hev k hk).2.1, (hev k hk).2.2.1, (hev k hk).2.2.2.1⟩)
      (by omega) hy hopen
    rcases h1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
    have hne1 :
        ev ∉ (stepPlayerState (compileToNsmb game prob) s (s.px - 1, s.py)).activeEvents := by
      rw [mem_stepPlayer_y_ge_16_nonEvGad game prob s (s.px - 1) s.py ev (by omega) hnonZ
        (by rw [hx, hy]; exact hnonL 0 (Nat.zero_lt_succ _))]
      exact hne
    have hr' := ih (x₀ - 1) (by omega) (by omega)
      (fun j hj => by
        rw [show x₀ - 1 - (j + 1) = x₀ - (j + 1 + 1) by omega]
        exact hair (j + 1) (by omega))
      (fun j hj => by
        rw [show x₀ - 1 - (j + 1) = x₀ - (j + 1 + 1) by omega]
        exact hnonL (j + 1) (by omega))
      (stepPlayerState (compileToNsmb game prob) s (s.px - 1, s.py)) (by omega) (by rw [hy1, hy])
      hg1 hev1 hne1
    rcases hr' with ⟨s', hr2, hx2, hy2, hg2, hev2, hne2⟩
    exact ⟨s', nsmbReaches_trans hr1 hr2, by omega, hy2, hg2, hev2, hne2⟩

theorem nsmbTileAt_xover_door_horiz (prob : ReachProblem ℕ IncDecNZPZLoc)
    (c v lx : ℕ) (hc1 : 1 ≤ c) (hcC : c < nsmbColsMax prob)
    (hxov : IsXoverCell prob c v) (hlx : lx = 2 ∨ lx = 13) :
    nsmbTileAt prob (16 * c + lx) (16 * (v + 1) + 8) =
      openWhenFalse (evXover prob c (v + 1)) := by
  have hx : lx < 16 := by rcases hlx with rfl | rfl <;> omega
  rw [nsmbTileAt_horiz_base prob c v lx hc1 hcC hx]
  rcases hxov with ⟨hc1', hc2', hlt⟩ | ⟨hc1', hc2', hlo, hhi⟩
  · simp only [hc1', hc2', and_self, ite_true, hlt]
    simp only [nsmbXoverTile_eq]; simp [hlx]
  · simp only [show ¬(1 ≤ c ∧ c ≤ 6 * prob.system.gadgets.length) by omega, ite_false,
      hc1', hc2', and_self, ite_true, show min (prob.system.edges[c - (1 + 6 *
        prob.system.gadgets.length)]?.getD (0, 0)).1
        (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 <
        max (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
        (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 by omega,
      show v ≠ min (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).1
        (prob.system.edges[c - (1 + 6 * prob.system.gadgets.length)]?.getD (0, 0)).2 by omega,
      hlo, hhi]
    simp only [nsmbXoverTile_eq]; simp [hlx]

end NsmbCompleteness

end Papers.arxiv_2405_10546
