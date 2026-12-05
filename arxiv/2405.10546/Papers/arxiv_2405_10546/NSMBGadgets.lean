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

public import Papers.arxiv_2405_10546.NSMBEdges

/-!
# New Super Mario Bros. Series Port Routing and Gadget Completeness (Section 3)

This module proves completeness of port routing (`nsmb_traversePortDown`, `nsmb_traversePortUp`)
and gadget chambers (`nsmb_traverseInc`, `nsmb_traversePZ`, `nsmb_traverseDecNZ`) for
`compileToNsmb`.
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbGadgetHelpers

theorem nsmbTileAt_gad (prob : ReachProblem ℕ IncDecNZPZLoc) (k gx y : ℕ)
    (hk : k < prob.system.gadgets.length) (hgx : gx < 96) (hy : y < 16) :
    nsmbTileAt prob (16 + 96 * k + gx) y = nsmbGadTile k gx y := by
  simp only [nsmbTileAt_eq]
  have hr : y / 16 = 0 := Nat.div_eq_of_lt hy
  have hc : (16 + 96 * k + gx) / 16 = 1 + 6 * k + gx / 16 := by omega
  have hkdiv : (1 + 6 * k + gx / 16 - 1) / 6 = k := by omega
  have hgxsub : 16 + 96 * k + gx - (16 + 96 * k) = gx := by omega
  rw [hr, hc]
  simp only [ite_true, show 1 ≤ 1 + 6 * k + gx / 16 by omega,
    show 1 + 6 * k + gx / 16 ≤ 6 * prob.system.gadgets.length by omega, and_self, hkdiv, hgxsub]

theorem nsmbTileAt_portCol_at_tgt (prob : ReachProblem ℕ IncDecNZPZLoc) (k idx ly : ℕ)
    (hk : k < prob.system.gadgets.length) (hidx : idx < 6) (hly : ly < 16) :
    let c := 1 + 6 * k + idx
    let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
    nsmbTileAt prob (16 * c + 8) (16 * (tgt + 1) + ly) =
      if ly = 8 then .air
      else if ly ≤ 7 then
        if ly = 6 then openWhenTrue (evPortOW prob k idx) else .air
      else .solid := by
  intro c tgt
  simp only [nsmbTileAt_eq]
  have hcdiv : (16 * c + 8) / 16 = c := by omega
  have hrdiv : (16 * (tgt + 1) + ly) / 16 = tgt + 1 := by omega
  have hlxmod : (16 * c + 8) % 16 = 8 := by omega
  have hlymod : (16 * (tgt + 1) + ly) % 16 = ly := by omega
  have hkd : (c - 1) / 6 = k := by dsimp [c]; omega
  have hid : (c - 1) % 6 = idx := by dsimp [c]; omega
  rw [hcdiv, hrdiv, hlxmod, hlymod]
  simp only [show c ≠ 0 by dsimp [c]; omega,
    show c ≠ nsmbColsMax prob by simp only [nsmbColsMax_eq, c]; omega, ite_false,
    show 1 ≤ c by dsimp [c]; omega, show c ≤ 6 * prob.system.gadgets.length by dsimp [c]; omega,
    and_self, ite_true, hkd, hid, Nat.add_sub_cancel,
    show tgt = (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) from rfl]
  split_ifs with h8 h7 h6 <;> simp_all

theorem portCtrl_mem (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc) (k idx : ℕ)
    (hk : k < prob.system.gadgets.length) (hidx : idx < 6) :
    ∀ ctrl ∈ nsmbOneWayCtrls (16 * (1 + 6 * k + idx) + 8)
        (16 * ((prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) + 1) + 5)
        (16 * ((prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx) + 1) + 7)
        (evPortOW prob k idx) (nsmbIdxIsDown idx),
      ctrl ∈ (compileToNsmb game prob).locCtrls := by
  intro ctrl hctrl
  simp only [compileToNsmb_eq]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  left; right
  exact ⟨k, hk, idx, hidx, hctrl⟩

theorem portCtrl_y_ge_16 (prob : ReachProblem ℕ IncDecNZPZLoc) :
    ∀ ctrl ∈ (List.range prob.system.gadgets.length).flatMap (fun k =>
      (List.range 6).flatMap fun idx =>
        let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
        let tgt := g.port (nsmbPortOfIdx idx)
        let c := 1 + 6 * k + idx
        nsmbOneWayCtrls (16 * c + 8) (16 * (tgt + 1) + 5) (16 * (tgt + 1) + 7)
          (evPortOW prob k idx) (nsmbIdxIsDown idx)),
      16 ≤ ctrl.y := by
  intro ctrl hc
  simp only [List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨k, _, idx, _, hc'⟩
  simp only [nsmbOneWayCtrls_eq] at hc'
  split_ifs at hc' <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
    rcases hc' with rfl | rfl <;> dsimp only <;> omega

theorem xoverCtrl_y_ge_16 (prob : ReachProblem ℕ IncDecNZPZLoc) :
    ∀ ctrl ∈ (List.range (nsmbColsMax prob + 1)).flatMap (fun c =>
      (List.range (maxVertexBound prob + 1)).flatMap fun r => nsmbCellXoverCtrls prob c r),
      16 ≤ ctrl.y := by
  intro ctrl hc
  simp only [List.mem_flatMap, List.mem_range] at hc
  rcases hc with ⟨c, _, r, _, hc'⟩
  simp only [nsmbCellXoverCtrls_eq] at hc'
  split_ifs at hc' with hr0
  · simp at hc'
  · simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · simp at hc'
  · simp only [nsmbXoverCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · simp at hc'
  · simp at hc'

theorem applyLocCtrls_append (cs₁ cs₂ : List NsmbLocCtrl) (isPlayer : Bool) (x y : ℕ)
    (evs : List ℕ) :
    applyLocCtrls (cs₁ ++ cs₂) isPlayer x y evs =
      applyLocCtrls cs₂ isPlayer x y (applyLocCtrls cs₁ isPlayer x y evs) := by
  simp only [applyLocCtrls_eq]; exact List.foldl_append

theorem applyLocCtrls_eq_of_none (cs : List NsmbLocCtrl) (isPlayer : Bool) (x y : ℕ)
    (evs : List ℕ)
    (hnone : ∀ c ∈ cs, c.onPlayer = isPlayer → c.x = x → c.y = y → False) :
    applyLocCtrls cs isPlayer x y evs = evs := by
  induction cs generalizing evs with
  | nil => rfl
  | cons c rest ih =>
    simp only [applyLocCtrls_eq, List.foldl_cons]
    have hc : (c.onPlayer == isPlayer && c.x == x && c.y == y) = false := by
      rw [Bool.eq_false_iff]; intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hnone c List.mem_cons_self h.1.1 h.1.2 h.2
    rw [hc]
    exact ih evs fun c' hc' => hnone c' (List.mem_cons_of_mem c hc')

theorem applyLocCtrls_gad_eq (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (isPlayer : Bool) (x y : ℕ) (hy : y < 16) (k : ℕ) (hk : k < prob.system.gadgets.length)
    (hx0 : 16 + 96 * k ≤ x) (hx1 : x < 16 + 96 * (k + 1)) (evs : List ℕ) :
    applyLocCtrls (compileToNsmb game prob).locCtrls isPlayer x y evs =
      applyLocCtrls (nsmbGadLocCtrls k) isPlayer x y evs := by
  simp only [compileToNsmb_eq]
  rw [applyLocCtrls_append, applyLocCtrls_append]
  have hport : ∀ ctrl ∈ (List.range prob.system.gadgets.length).flatMap (fun k =>
      (List.range 6).flatMap fun idx =>
        let g := prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩
        let tgt := g.port (nsmbPortOfIdx idx)
        let c := 1 + 6 * k + idx
        nsmbOneWayCtrls (16 * c + 8) (16 * (tgt + 1) + 5) (16 * (tgt + 1) + 7)
          (evPortOW prob k idx) (nsmbIdxIsDown idx)),
      ctrl.onPlayer = isPlayer → ctrl.x = x → ctrl.y = y → False := by
    intro ctrl hc _ _ hcy
    have h16 := portCtrl_y_ge_16 prob ctrl hc
    omega
  have hxov : ∀ ctrl ∈ (List.range (nsmbColsMax prob + 1)).flatMap (fun c =>
      (List.range (maxVertexBound prob + 1)).flatMap fun r => nsmbCellXoverCtrls prob c r),
      ctrl.onPlayer = isPlayer → ctrl.x = x → ctrl.y = y → False := by
    intro ctrl hc _ _ hcy
    have h16 := xoverCtrl_y_ge_16 prob ctrl hc
    omega
  rw [applyLocCtrls_eq_of_none _ _ _ _ _ hxov, applyLocCtrls_eq_of_none _ _ _ _ _ hport]
  have hflat : ∀ (n : ℕ) (evs₀ : List ℕ),
      applyLocCtrls ((List.range n).flatMap nsmbGadLocCtrls) isPlayer x y evs₀ =
        if k < n then applyLocCtrls (nsmbGadLocCtrls k) isPlayer x y evs₀ else evs₀ := by
    intro n
    induction n with
    | zero => intro evs₀; simp [applyLocCtrls_eq]
    | succ m ih =>
      intro evs₀
      rw [List.range_succ, List.flatMap_append, applyLocCtrls_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hne_m : m ≠ k →
          ∀ c ∈ nsmbGadLocCtrls m, c.onPlayer = isPlayer → c.x = x → c.y = y → False := by
        intro hne c hc _ hcx _
        simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only at hcx <;> omega
      by_cases hkm : k < m
      · simp only [hkm, show k < m + 1 by omega, ite_true]
        exact applyLocCtrls_eq_of_none _ _ _ _ _ (hne_m (by omega))
      · by_cases hkeq : k = m
        · subst hkeq; simp
        · simp only [hkm, show ¬(k < m + 1) by omega, ite_false]
          exact applyLocCtrls_eq_of_none _ _ _ _ _ (hne_m (fun h => hkeq h.symm))
  rw [hflat]; simp only [hk, ite_true]

private theorem applyEvCtrls_foldl_eq_of_no_trigger (cs : List NsmbEvCtrl) (evs evs₁ acc : List ℕ)
    (hno : ∀ c ∈ cs,
      ((decide (c.triggerEv ∈ evs) != c.onState && decide (c.triggerEv ∈ evs₁) == c.onState) =
        false)) :
    cs.foldl (fun acc c =>
      let wasOn := decide (c.triggerEv ∈ evs)
      let nowOn := decide (c.triggerEv ∈ evs₁)
      if wasOn != c.onState && nowOn == c.onState then setEv c.targetEv c.setTo acc else acc)
      acc = acc := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rw [hno c List.mem_cons_self]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih acc fun d hd => hno d (List.mem_cons_of_mem c hd)

theorem applyEvCtrls_gad_eq (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (evs evs₁ : List ℕ) (k : ℕ) (hk : k < prob.system.gadgets.length)
    (hother : ∀ k' < prob.system.gadgets.length, k' ≠ k → ∀ s' ∈ [0, 2, 3, 5],
      evGad k' s' ∈ evs₁ ↔ evGad k' s' ∈ evs) :
    applyEvCtrls (compileToNsmb game prob).evCtrls evs evs₁ =
      applyEvCtrls (nsmbGadEvCtrls k) evs evs₁ := by
  simp only [applyEvCtrls_eq, compileToNsmb_eq]
  have hflat : ∀ n ≤ prob.system.gadgets.length, ∀ acc : List ℕ,
      ((List.range n).flatMap nsmbGadEvCtrls).foldl (fun acc c =>
        let wasOn := decide (c.triggerEv ∈ evs)
        let nowOn := decide (c.triggerEv ∈ evs₁)
        if wasOn != c.onState && nowOn == c.onState then setEv c.targetEv c.setTo acc else acc)
        acc =
        if k < n then
          (nsmbGadEvCtrls k).foldl (fun acc c =>
            let wasOn := decide (c.triggerEv ∈ evs)
            let nowOn := decide (c.triggerEv ∈ evs₁)
            if wasOn != c.onState && nowOn == c.onState then setEv c.targetEv c.setTo acc else acc)
            acc
        else acc := by
    intro n
    induction n with
    | zero => intro _ acc; simp
    | succ m ih =>
      intro hm acc
      rw [List.range_succ, List.flatMap_append, List.foldl_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hno_m : m ≠ k → ∀ c ∈ nsmbGadEvCtrls m,
          ((decide (c.triggerEv ∈ evs) != c.onState && decide (c.triggerEv ∈ evs₁) == c.onState) =
            false) := by
        intro hne c hc
        have heq : evGad m 0 ∈ evs₁ ↔ evGad m 0 ∈ evs := hother m (by omega) hne 0 (by simp)
        have heq2 : evGad m 2 ∈ evs₁ ↔ evGad m 2 ∈ evs := hother m (by omega) hne 2 (by simp)
        have heq3 : evGad m 3 ∈ evs₁ ↔ evGad m 3 ∈ evs := hother m (by omega) hne 3 (by simp)
        have heq5 : evGad m 5 ∈ evs₁ ↔ evGad m 5 ∈ evs := hother m (by omega) hne 5 (by simp)
        simp only [nsmbGadEvCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
        · rw [decide_eq_decide.2 heq]; cases decide (evGad m 0 ∈ evs) <;> rfl
        · rw [decide_eq_decide.2 heq]; cases decide (evGad m 0 ∈ evs) <;> rfl
        · rw [decide_eq_decide.2 heq2]; cases decide (evGad m 2 ∈ evs) <;> rfl
        · rw [decide_eq_decide.2 heq3]; cases decide (evGad m 3 ∈ evs) <;> rfl
        · rw [decide_eq_decide.2 heq3]; cases decide (evGad m 3 ∈ evs) <;> rfl
        · rw [decide_eq_decide.2 heq5]; cases decide (evGad m 5 ∈ evs) <;> rfl
      by_cases hkm : k < m
      · simp only [hkm, show k < m + 1 by omega, ite_true]
        exact applyEvCtrls_foldl_eq_of_no_trigger _ _ _ _ (hno_m (by omega))
      · by_cases hkeq : k = m
        · subst hkeq; simp
        · simp only [hkm, show ¬(k < m + 1) by omega, ite_false]
          exact applyEvCtrls_foldl_eq_of_no_trigger _ _ _ _ (hno_m (fun h => hkeq h.symm))
  rw [hflat _ (le_refl _)]; simp only [hk, ite_true]

theorem enemyDespawnsAt_gad_iff (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k x y : ℕ) (hk : k < prob.system.gadgets.length)
    (hx0 : 16 + 96 * k ≤ x) (hx1 : x < 16 + 96 * (k + 1)) :
    enemyDespawnsAt (compileToNsmb game prob).locCtrls x y = true ↔
      x = 16 + 96 * k + 7 ∧ y = 0 := by
  simp only [enemyDespawnsAt_eq, compileToNsmb_eq]
  simp only [List.any_eq_true, List.mem_append, List.mem_flatMap, List.mem_range,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨c, (⟨k', _, hc'⟩ | ⟨k', _, idx', _, hc'⟩) | ⟨c', _, r', _, hc'⟩,
        ⟨⟨⟨hnp, hcx⟩, hcy⟩, hdesp⟩⟩
    · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only at hdesp hcx hcy
      all_goals first | exact Bool.noConfusion hdesp | exact ⟨by omega, by omega⟩
    · simp only [nsmbOneWayCtrls_eq] at hc'
      split_ifs at hc' <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' <;>
        rcases hc' with rfl | rfl <;> exact Bool.noConfusion hdesp
    · simp only [nsmbCellXoverCtrls_eq] at hc'
      split_ifs at hc' <;> simp only [List.not_mem_nil, nsmbXoverCtrls_eq, List.mem_cons,
        or_false] at hc' <;>
        rcases hc' with rfl | rfl | rfl | rfl <;> exact Bool.noConfusion hdesp
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨16 + 96 * k + 7, 0, evGad k 5, true, false, true⟩, ?_, ?_⟩
    · left; left; exact ⟨k, hk, by simp [nsmbGadLocCtrls_eq]⟩
    · simp

theorem stepPlayer_row0_mod8 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (x y : ℕ) (hx : x % 16 = 8) (hy : y < 16)
    (hg : GoodGoombas prob qs s) (hev : GoodEvs prob qs s.activeEvents) :
    let s' := stepPlayerState (compileToNsmb game prob) s (x, y)
    GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  dsimp only
  have hnone : ∀ c ∈ (compileToNsmb game prob).locCtrls,
      c.onPlayer = true → c.x = x → c.y = y → False := by
    intro c hc hp hcx hcy
    rcases locCtrls_player_y_gt_15_or game prob hc hp with _ | ⟨h16, _⟩
    · simp only [compileToNsmb_eq] at hc
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
      rcases hc with (⟨k, _, hc'⟩ | ⟨k, _, idx, _, hc'⟩) | ⟨c', _, r', _, hc'⟩
      · simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc'
        rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only at hcx hp <;> first | exact Bool.noConfusion hp | omega
      · have h16 := portCtrl_y_ge_16 prob _ (by
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨k, by omega, idx, by omega, hc'⟩)
        omega
      · have h16 := xoverCtrl_y_ge_16 prob _ (by
          simp only [List.mem_flatMap, List.mem_range]; exact ⟨c', by omega, r', by omega, hc'⟩)
        omega
    · omega
  have hloc : applyLocCtrls (compileToNsmb game prob).locCtrls true x y s.activeEvents =
      s.activeEvents := applyLocCtrls_eq_of_none _ _ _ _ _ hnone
  have hevc : applyCtrls (compileToNsmb game prob) true x y s.activeEvents = s.activeEvents := by
    simp only [applyCtrls_eq]
    rw [hloc, applyEvCtrls_eq_of_no_trigger game prob _ _ (fun _ _ _ _ => Iff.rfl)]
  refine ⟨hg, ?_⟩
  intro k hk
  have hzmem : ∀ z : NsmbZone, z ∈ (compileToNsmb game prob).zones →
      (z.ev ∈ (stepPlayerState (compileToNsmb game prob) s (x, y)).activeEvents ↔
        ∃ p ∈ z.tiles, p ∈ s.goombas) := fun z hz =>
    mem_syncZones_of_mem _ _ _ z hz fun z' hz' heq => zones_unique game prob hz' hz heq
  have hnonZ : ∀ s' ∈ [0, 1, 3, 4], evGad k s' ∈
      (stepPlayerState (compileToNsmb game prob) s (x, y)).activeEvents ↔
      evGad k s' ∈ s.activeEvents := by
    intro s' hs'
    simp only [stepPlayerState_eq]; rw [hevc]
    have hlt12 : s' < 12 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl <;> omega
    apply mem_syncZones_of_ne
    intro z hz heq
    obtain ⟨_, _, hzs⟩ := zones_ev_in_slots game prob hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hzs with h | h | h <;> rw [h] at heq <;>
      (have hij := evGad_inj (by omega) hlt12 heq;
       rcases hs' with rfl | rfl | rfl | rfl <;> omega)
  have hz7 : evGad k 7 ∉ (stepPlayerState (compileToNsmb game prob) s (x, y)).activeEvents := by
    have hm : (⟨evGad k 7, [(16 + 96 * k + 2, 1), (16 + 96 * k + 3, 1),
        (16 + 96 * k + 4, 1)]⟩ : NsmbZone) ∈ (compileToNsmb game prob).zones := by
      simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
      exact ⟨k, hk, by simp [nsmbGadZones_eq]⟩
    rw [hzmem _ hm]
    rintro ⟨p, hpz, hpg⟩
    rcases hg.2.2 p hpg with ⟨k', _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
    rcases hpz with h | h | h <;> have h2 := (Prod.mk.inj h).2 <;> omega
  have hz8 : evGad k 8 ∉ (stepPlayerState (compileToNsmb game prob) s (x, y)).activeEvents := by
    have hm : (⟨evGad k 8, [(16 + 96 * k + 5, 0), (16 + 96 * k + 6, 0)]⟩ : NsmbZone) ∈
        (compileToNsmb game prob).zones := by
      simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
      exact ⟨k, hk, by simp [nsmbGadZones_eq]⟩
    rw [hzmem _ hm]
    rintro ⟨p, hpz, hpg⟩
    rcases hg.2.2 p hpg with ⟨k', _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
    rcases hpz with h | h <;> have h1 := (Prod.mk.inj h).1 <;> omega
  have hz6 : evGad k 6 ∈ (stepPlayerState (compileToNsmb game prob) s (x, y)).activeEvents ↔
      0 < qs[k]?.getD 0 := by
    have hm : (⟨evGad k 6, [(16 + 96 * k + 4, 0)]⟩ : NsmbZone) ∈
        (compileToNsmb game prob).zones := by
      simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
      exact ⟨k, hk, by simp [nsmbGadZones_eq]⟩
    rw [hzmem _ hm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
    rw [← hg.2.1 k hk, List.count_pos_iff]
  refine ⟨by rw [hnonZ 0 (by simp)]; exact (hev k hk).1,
    by rw [hnonZ 1 (by simp)]; exact (hev k hk).2.1,
    by rw [hnonZ 3 (by simp)]; exact (hev k hk).2.2.1,
    by rw [hnonZ 4 (by simp)]; exact (hev k hk).2.2.2.1,
    hz7, hz8, hz6⟩

end NsmbGadgetHelpers

section NsmbPortRouting

/-- Local x-offset inside gadget `k` for port index `idx` (`0..5`). -/
@[expose] def nsmbGadPortGx : ℕ → ℕ
  | 0 => 8
  | 1 => 24
  | 2 => 40
  | 3 => 56
  | 4 => 72
  | _ => 88

/-- Row-0 y-coordinate inside gadget `k` for port index `idx` (`0..5`). -/
@[expose] def nsmbGadPortY : ℕ → ℕ
  | 0 => 4
  | 1 => 4
  | 2 => 8
  | 3 => 8
  | 4 => 12
  | _ => 12

/-- Unfolding equation for `nsmbGadPortGx`. -/
theorem nsmbGadPortGx_eq (idx : ℕ) :
    nsmbGadPortGx idx =
      match idx with
      | 0 => 8
      | 1 => 24
      | 2 => 40
      | 3 => 56
      | 4 => 72
      | _ => 88 := by
  cases idx with
  | zero => rfl
  | succ n => rcases n with _ | _ | _ | _ | _ <;> rfl

/-- Unfolding equation for `nsmbGadPortY`. -/
theorem nsmbGadPortY_eq (idx : ℕ) :
    nsmbGadPortY idx =
      match idx with
      | 0 => 4
      | 1 => 4
      | 2 => 8
      | 3 => 8
      | 4 => 12
      | _ => 12 := by
  cases idx with
  | zero => rfl
  | succ n => rcases n with _ | _ | _ | _ | _ <;> rfl

private theorem nsmbTileAt_gad_portCol_air (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k idx y : ℕ) (hk : k < prob.system.gadgets.length) (hidx : idx < 6)
    (hy0 : nsmbGadPortY idx ≤ y) (hy16 : y < 16) :
    nsmbTileAt prob (16 * (1 + 6 * k + idx) + 8) y = .air := by
  have hxeq : 16 * (1 + 6 * k + idx) + 8 = 16 + 96 * k + nsmbGadPortGx idx := by
    rcases idx with _ | _ | _ | _ | _ | _ <;> simp [nsmbGadPortGx] <;> omega
  rw [hxeq, nsmbTileAt_gad prob k (nsmbGadPortGx idx) y hk
    (by rcases idx with _ | _ | _ | _ | _ | _ <;> simp [nsmbGadPortGx]) hy16]
  simp only [nsmbGadTile_eq]
  rcases idx with _ | _ | _ | _ | _ | idx
  · simp only [nsmbGadPortGx, nsmbGadPortY] at hy0 ⊢
    simp only [show y ≠ 0 by omega, show y ≠ 1 by omega, show ¬(y = 8 ∧ 40 ≤ 8 ∧ 8 ≤ 56) by omega,
      show ¬(y = 12 ∧ 72 ≤ 8 ∧ 8 ≤ 88) by omega, true_or, and_true, ite_false]
    by_cases hy4 : y = 4
    · simp [hy4]
    · simp [hy4, show 4 ≤ y by omega]
  · simp only [nsmbGadPortGx, nsmbGadPortY] at hy0 ⊢
    simp only [show y ≠ 0 by omega, show y ≠ 1 by omega, show ¬(y = 8 ∧ 40 ≤ 24 ∧ 24 ≤ 56) by omega,
      show ¬(y = 12 ∧ 72 ≤ 24 ∧ 24 ≤ 88) by omega, or_true, and_true, ite_false]
    by_cases hy4 : y = 4
    · simp [hy4]
    · simp [hy4, show 4 ≤ y by omega]
  · simp only [nsmbGadPortGx, nsmbGadPortY] at hy0 ⊢
    simp only [show y ≠ 0 by omega, show y ≠ 1 by omega, show ¬(y = 4 ∧ 8 ≤ 40 ∧ 40 ≤ 24) by omega,
      show ¬(y = 12 ∧ 72 ≤ 40 ∧ 40 ≤ 88) by omega, true_or, and_true, ite_false]
    by_cases hy8 : y = 8
    · simp [hy8]
    · simp [hy8, show 8 ≤ y by omega]
  · simp only [nsmbGadPortGx, nsmbGadPortY] at hy0 ⊢
    simp only [show y ≠ 0 by omega, show y ≠ 1 by omega, show ¬(y = 4 ∧ 8 ≤ 56 ∧ 56 ≤ 24) by omega,
      show ¬(y = 12 ∧ 72 ≤ 56 ∧ 56 ≤ 88) by omega, or_true, and_true, ite_false]
    by_cases hy8 : y = 8
    · simp [hy8]
    · simp [hy8, show 8 ≤ y by omega]
  · simp only [nsmbGadPortGx, nsmbGadPortY] at hy0 ⊢
    simp only [show y ≠ 0 by omega, show y ≠ 1 by omega, show ¬(y = 4 ∧ 8 ≤ 72 ∧ 72 ≤ 24) by omega,
      show ¬(y = 8 ∧ 40 ≤ 72 ∧ 72 ≤ 56) by omega, true_or, and_true, ite_false]
    by_cases hy12 : y = 12
    · simp [hy12]
    · simp [hy12, show 12 ≤ y by omega]
  · have hidx5 : idx = 0 := by omega
    subst hidx5
    simp only [nsmbGadPortGx, nsmbGadPortY] at hy0 ⊢
    simp only [show y ≠ 0 by omega, show y ≠ 1 by omega, show ¬(y = 4 ∧ 8 ≤ 88 ∧ 88 ≤ 24) by omega,
      show ¬(y = 8 ∧ 40 ≤ 88 ∧ 88 ≤ 56) by omega, or_true, and_true, ite_false]
    by_cases hy12 : y = 12
    · simp [hy12]
    · simp [hy12, show 12 ≤ y by omega]

private theorem nsmb_walkRow0_down (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (k idx y₀ d : ℕ) (hk : k < prob.system.gadgets.length) (hidx : idx < 6)
    (hyge : nsmbGadPortY idx + d ≤ y₀) (hy16 : y₀ ≤ 16) :
    ∀ s : NsmbState, s.px = 16 * (1 + 6 * k + idx) + 8 → s.py = y₀ →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = 16 * (1 + 6 * k + idx) + 8 ∧ s'.py = y₀ - d ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  induction d generalizing y₀ with
  | zero =>
    intro s hx hy hg hev
    exact ⟨s, nsmbReaches_refl _ s, hx, hy, hg, hev⟩
  | succ d ih =>
    intro s hx hy hg hev
    have hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
        (s.px, s.py - 1) = false := by
      rw [hx, hy]
      exact nsmbTileBlocking_compile_air game prob s.activeEvents
        (by simp only [nsmbColsMax_eq]; omega) (by have := lt_maxVertexBound_start prob; omega)
        (nsmbTileAt_gad_portCol_air prob k idx (y₀ - 1) hk hidx (by omega) (by omega))
    have hr1 : NsmbReaches (compileToNsmb game prob) s
        (stepPlayerState (compileToNsmb game prob) s (s.px, s.py - 1)) :=
      nsmbReaches_player _ s (s.px, s.py - 1) (mem_playerAdj_down (by omega)) hopen
        (by rw [hx, hy]; intro hm; rcases hg.2.2 _ hm with ⟨k', _, heq⟩
            have h1 := (Prod.mk.inj heq).1; omega)
    have hp1 := stepPlayer_row0_mod8 game prob qs s s.px (s.py - 1) (by omega) (by omega) hg hev
    obtain ⟨s', hr2, hx2, hy2, hg2, hev2⟩ := ih (y₀ - 1) (by omega) (by omega)
      (stepPlayerState (compileToNsmb game prob) s (s.px, s.py - 1)) hx
      (by simp only [stepPlayerState_eq]; omega) hp1.1 hp1.2
    exact ⟨s', nsmbReaches_trans hr1 hr2, hx2, by omega, hg2, hev2⟩

private theorem nsmb_walkRow0_up (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (k idx y₀ d : ℕ) (hk : k < prob.system.gadgets.length) (hidx : idx < 6)
    (hyge : nsmbGadPortY idx ≤ y₀) (hy15 : y₀ + d ≤ 15) :
    ∀ s : NsmbState, s.px = 16 * (1 + 6 * k + idx) + 8 → s.py = y₀ →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = 16 * (1 + 6 * k + idx) + 8 ∧ s'.py = y₀ + d ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  induction d generalizing y₀ with
  | zero =>
    intro s hx hy hg hev
    exact ⟨s, nsmbReaches_refl _ s, hx, hy, hg, hev⟩
  | succ d ih =>
    intro s hx hy hg hev
    have hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
        (s.px, s.py + 1) = false := by
      rw [hx, hy]
      exact nsmbTileBlocking_compile_air game prob s.activeEvents
        (by simp only [nsmbColsMax_eq]; omega) (by have := lt_maxVertexBound_start prob; omega)
        (nsmbTileAt_gad_portCol_air prob k idx (y₀ + 1) hk hidx (by omega) (by omega))
    have hr1 : NsmbReaches (compileToNsmb game prob) s
        (stepPlayerState (compileToNsmb game prob) s (s.px, s.py + 1)) :=
      nsmbReaches_player _ s (s.px, s.py + 1) (mem_playerAdj_up s.px s.py) hopen
        (not_mem_goombas_of_y_pos hg (by omega))
    have hp1 := stepPlayer_row0_mod8 game prob qs s s.px (s.py + 1) (by omega) (by omega) hg hev
    obtain ⟨s', hr2, hx2, hy2, hg2, hev2⟩ := ih (y₀ + 1) (by omega) (by omega)
      (stepPlayerState (compileToNsmb game prob) s (s.px, s.py + 1)) hx
      (by simp only [stepPlayerState_eq]; omega) hp1.1 hp1.2
    exact ⟨s', nsmbReaches_trans hr1 hr2, hx2, by omega, hg2, hev2⟩

theorem nsmb_traversePortDown (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (k idx : ℕ)
    (hk : k < prob.system.gadgets.length) (hidx : idx = 0 ∨ idx = 2 ∨ idx = 4)
    (hr : GoodRest prob qs
      ((prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)) s) :
    ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
      s'.px = 16 + 96 * k + nsmbGadPortGx idx ∧ s'.py = nsmbGadPortY idx ∧
      GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  have hidx6 : idx < 6 := by rcases hidx with rfl | rfl | rfl <;> omega
  have hdown : nsmbIdxIsDown idx = true := by rcases hidx with rfl | rfl | rfl <;> rfl
  let c := 1 + 6 * k + idx
  let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
  obtain ⟨htgt, hpx, hpy, hg, hev⟩ := (goodRest_iff_parts prob qs tgt s).1 hr
  have hc1 : 1 ≤ c := by dsimp [c]; omega
  have hcC : c < nsmbColsMax prob := by simp only [c, nsmbColsMax_eq]; omega
  have hnotX : ¬ IsXoverCell prob c tgt := by
    rintro (⟨_, _, hlt⟩ | ⟨hge, _, _⟩)
    · dsimp [c] at hlt
      have hkd : (c - 1) / 6 = k := by dsimp [c]; omega
      have hid : (c - 1) % 6 = idx := by dsimp [c]; omega
      rw [hkd, hid] at hlt; omega
    · dsimp [c] at hge; omega
  obtain ⟨s1, hr1, hx1, hy1, hg1, hev1⟩ := nsmb_walkHoriz_toCol game prob qs s c tgt
    hc1 hcC htgt hnotX hpx hpy hg hev
  have hevCore : ∀ s0 : NsmbState, GoodEvs prob qs s0.activeEvents →
      ∀ k' < prob.system.gadgets.length,
        evGad k' 0 ∉ s0.activeEvents ∧ evGad k' 1 ∉ s0.activeEvents ∧
          evGad k' 3 ∉ s0.activeEvents ∧ evGad k' 4 ∉ s0.activeEvents :=
    fun _ h k' hk' => ⟨(h k' hk').1, (h k' hk').2.1, (h k' hk').2.2.1, (h k' hk').2.2.2.1⟩
  have hopen2 : nsmbTileBlocking (compileToNsmb game prob) s1.activeEvents
      (s1.px, s1.py - 1) = false := by
    rw [hx1, hy1, show 16 * (tgt + 1) + 8 - 1 = 16 * (tgt + 1) + 7 by omega]
    exact nsmbTileBlocking_compile_air game prob s1.activeEvents
      (by simp only [nsmbColsMax_eq, c] at hcC ⊢; omega) (by omega)
      (by simpa using nsmbTileAt_portCol_at_tgt prob k idx 7 hk hidx6 (by omega))
  have hst2 := nsmb_step_y_down game prob qs s1 hg1 (hevCore s1 hev1) (by omega) hopen2
  rcases hst2 with ⟨hr2, hx2, hy2, hg2, hev2⟩
  let s2 := stepPlayerState (compileToNsmb game prob) s1 (s1.px, s1.py - 1)
  have hx2' : s2.px = 16 * c + 8 := by rw [hx2, hx1]
  have hy2' : s2.py = 16 * (tgt + 1) + 7 := by rw [hy2, hy1]; omega
  have hctrl2 : (⟨16 * c + 8, 16 * (tgt + 1) + 7, evPortOW prob k idx, true, true, false⟩ :
      NsmbLocCtrl) ∈ (compileToNsmb game prob).locCtrls := by
    dsimp [c, tgt]
    exact portCtrl_mem game prob k idx hk hidx6 _ (by simp [nsmbOneWayCtrls_eq, hdown])
  have hset2 : evPortOW prob k idx ∈ s2.activeEvents := by
    have hm := mem_stepPlayer_y_ge_16_match game prob s1
      ⟨16 * c + 8, 16 * (tgt + 1) + 7, evPortOW prob k idx, true, true, false⟩
      hctrl2 rfl (by dsimp only; omega) (evPortOW_not_zone game prob k idx)
    have heqp : (s1.px, s1.py - 1) = (16 * c + 8, 16 * (tgt + 1) + 7) := by
      rw [hx1, hy1]; exact Prod.ext rfl (by omega)
    dsimp only [s2]; rw [heqp]; exact hm.2 rfl
  have hopen3 : nsmbTileBlocking (compileToNsmb game prob) s2.activeEvents
      (s2.px, s2.py - 1) = false := by
    rw [hx2', hy2', show 16 * (tgt + 1) + 7 - 1 = 16 * (tgt + 1) + 6 by omega]
    exact nsmbTileBlocking_compile_ev game prob s2.activeEvents
      (by simp only [nsmbColsMax_eq, c] at hcC ⊢; omega) (by omega)
      (by simpa using nsmbTileAt_portCol_at_tgt prob k idx 6 hk hidx6 (by omega))
      (by simp [hset2])
  have hst3 := nsmb_step_y_down game prob qs s2 hg2 (hevCore s2 hev2) (by omega) hopen3
  rcases hst3 with ⟨hr3, hx3, hy3, hg3, hev3⟩
  let s3 := stepPlayerState (compileToNsmb game prob) s2 (s2.px, s2.py - 1)
  have hx3' : s3.px = 16 * c + 8 := by rw [hx3, hx2']
  have hy3' : s3.py = 16 * (tgt + 1) + 6 := by rw [hy3, hy2']; omega
  have hopen4 : nsmbTileBlocking (compileToNsmb game prob) s3.activeEvents
      (s3.px, s3.py - 1) = false := by
    rw [hx3', hy3', show 16 * (tgt + 1) + 6 - 1 = 16 * (tgt + 1) + 5 by omega]
    exact nsmbTileBlocking_compile_air game prob s3.activeEvents
      (by simp only [nsmbColsMax_eq, c] at hcC ⊢; omega) (by omega)
      (by simpa using nsmbTileAt_portCol_at_tgt prob k idx 5 hk hidx6 (by omega))
  have hst4 := nsmb_step_y_down game prob qs s3 hg3 (hevCore s3 hev3) (by omega) hopen4
  rcases hst4 with ⟨hr4, hx4, hy4, hg4, hev4⟩
  let s4 := stepPlayerState (compileToNsmb game prob) s3 (s3.px, s3.py - 1)
  have hx4' : s4.px = 16 * c + 8 := by rw [hx4, hx3']
  have hy4' : s4.py = 16 * (tgt + 1) + 5 := by rw [hy4, hy3']; omega
  obtain ⟨s5, hr5, hx5, hy5, hg5, hev5⟩ := nsmb_walkColRange_down game prob qs c
    (16 * (tgt + 1) + 5) 5 (by simp only [nsmbColsMax_eq, c] at hcC ⊢; omega) (by omega) (by omega)
    (fun j hj => by
      rw [show 16 * (tgt + 1) + 5 - (j + 1) = 16 * (tgt + 1) + (4 - j) by omega]
      simpa [show 4 - j ≠ 8 by omega, show 4 - j ≤ 7 by omega, show 4 - j ≠ 6 by omega] using
        nsmbTileAt_portCol_at_tgt prob k idx (4 - j) hk hidx6 (by omega))
    s4 hx4' hy4' hg4 hev4
  have hxov : ∀ j < tgt, IsXoverCell prob c (0 + j) := by
    intro j hj; left; refine ⟨hc1, by dsimp [c]; omega, ?_⟩
    have hkd : (c - 1) / 6 = k := by dsimp [c]; omega
    have hid : (c - 1) % 6 = idx := by dsimp [c]; omega
    rw [hkd, hid]; omega
  obtain ⟨s6, hr6, hx6, hy6, hg6, hev6⟩ := nsmb_crossCells_down game prob qs c 0 tgt
    hc1 hcC (by omega) hxov s5 hx5 (by rw [hy5]; omega) hg5 hev5
  have hyle : nsmbGadPortY idx ≤ 16 := by rcases hidx with rfl | rfl | rfl <;> simp [nsmbGadPortY]
  obtain ⟨s7, hr7, hx7, hy7, hg7, hev7⟩ := nsmb_walkRow0_down game prob qs k idx 16
    (16 - nsmbGadPortY idx) hk hidx6 (by omega) (by omega) s6 hx6 hy6 hg6 hev6
  have hxeq : 16 * c + 8 = 16 + 96 * k + nsmbGadPortGx idx := by
    dsimp [c]; rcases hidx with rfl | rfl | rfl <;> simp [nsmbGadPortGx] <;> omega
  refine ⟨s7, nsmbReaches_trans hr1 (nsmbReaches_trans hr2 (nsmbReaches_trans hr3
    (nsmbReaches_trans hr4 (nsmbReaches_trans hr5 (nsmbReaches_trans hr6 hr7))))),
    by rw [hx7, hxeq], by rw [hy7]; omega, hg7, hev7⟩

theorem nsmb_traversePortUp (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (s : NsmbState) (k idx : ℕ)
    (hk : k < prob.system.gadgets.length) (hidx : idx = 1 ∨ idx = 3 ∨ idx = 5)
    (hpx : s.px = 16 + 96 * k + nsmbGadPortGx idx) (hpy : s.py = nsmbGadPortY idx)
    (hg : GoodGoombas prob qs s) (hev : GoodEvs prob qs s.activeEvents) :
    ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
      GoodRest prob qs
        ((prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)) s' := by
  have hidx6 : idx < 6 := by rcases hidx with rfl | rfl | rfl <;> omega
  have hdown : nsmbIdxIsDown idx = false := by rcases hidx with rfl | rfl | rfl <;> rfl
  let c := 1 + 6 * k + idx
  let tgt := (prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx idx)
  have hgm : prob.system.gadgets[k] ∈ prob.system.gadgets := List.getElem_mem hk
  have htgt : tgt < maxVertexBound prob := by
    dsimp [tgt]; rw [List.getElem?_eq_getElem hk, Option.getD_some]
    exact lt_maxVertexBound_port prob hgm _
  have hc1 : 1 ≤ c := by dsimp [c]; omega
  have hcC : c < nsmbColsMax prob := by simp only [c, nsmbColsMax_eq]; omega
  have hxeq : 16 * c + 8 = 16 + 96 * k + nsmbGadPortGx idx := by
    dsimp [c]; rcases hidx with rfl | rfl | rfl <;> simp [nsmbGadPortGx] <;> omega
  obtain ⟨s0, hr0, hx0, hy0, hg0, hev0⟩ := nsmb_walkRow0_up game prob qs k idx
    (nsmbGadPortY idx) (15 - nsmbGadPortY idx) hk hidx6 (le_refl _)
    (by rcases hidx with rfl | rfl | rfl <;> simp [nsmbGadPortY])
    s (by rw [hpx, hxeq]) hpy hg hev
  have hy0' : s0.py = 15 := by
    rw [hy0]; rcases hidx with rfl | rfl | rfl <;> simp [nsmbGadPortY]
  have hevCore : ∀ s' : NsmbState, GoodEvs prob qs s'.activeEvents →
      ∀ k' < prob.system.gadgets.length,
        evGad k' 0 ∉ s'.activeEvents ∧ evGad k' 1 ∉ s'.activeEvents ∧
          evGad k' 3 ∉ s'.activeEvents ∧ evGad k' 4 ∉ s'.activeEvents :=
    fun _ h k' hk' => ⟨(h k' hk').1, (h k' hk').2.1, (h k' hk').2.2.1, (h k' hk').2.2.2.1⟩
  have hair16 : nsmbTileAt prob (16 * c + 8) 16 = .air := by
    by_cases ht0 : tgt = 0
    · have h0 := nsmbTileAt_portCol_at_tgt prob k idx 0 hk hidx6 (by omega)
      change nsmbTileAt prob (16 * c + 8) (16 * (tgt + 1) + 0) = _ at h0
      rw [ht0] at h0; simpa using h0
    · have hxov0 : IsXoverCell prob c 0 := by
        left; refine ⟨hc1, by dsimp [c]; omega, ?_⟩
        have hkd : (c - 1) / 6 = k := by dsimp [c]; omega
        have hid : (c - 1) % 6 = idx := by dsimp [c]; omega
        rw [hkd, hid]; omega
      exact nsmbTileAt_xover_vert prob c 0 0 hc1 hcC hxov0 (by omega) (by omega) (by omega)
  have hopen1 : nsmbTileBlocking (compileToNsmb game prob) s0.activeEvents
      (s0.px, s0.py + 1) = false := by
    rw [hx0, hy0']
    exact nsmbTileBlocking_compile_air game prob s0.activeEvents
      (by simp only [nsmbColsMax_eq, c] at hcC ⊢; omega) (by omega) hair16
  have hst1 := nsmb_step_y_up game prob qs s0 hg0 (hevCore s0 hev0) (by omega) hopen1
  rcases hst1 with ⟨hr1, hx1, hy1, hg1, hev1⟩
  let s1 := stepPlayerState (compileToNsmb game prob) s0 (s0.px, s0.py + 1)
  have hx1' : s1.px = 16 * c + 8 := by rw [hx1, hx0]
  have hy1' : s1.py = 16 := by rw [hy1, hy0']
  have hxov : ∀ j < tgt, IsXoverCell prob c (0 + j) := by
    intro j hj; left; refine ⟨hc1, by dsimp [c]; omega, ?_⟩
    have hkd : (c - 1) / 6 = k := by dsimp [c]; omega
    have hid : (c - 1) % 6 = idx := by dsimp [c]; omega
    rw [hkd, hid]; omega
  obtain ⟨s2, hr2, hx2, hy2, hg2, hev2⟩ := nsmb_crossCells_up game prob qs c 0 tgt
    hc1 hcC (by omega) hxov s1 hx1' hy1' hg1 hev1
  obtain ⟨s3, hr3, hx3, hy3, hg3, hev3⟩ := nsmb_walkColRange_up game prob qs c (16 * c + 8)
    (16 * (tgt + 1)) 4 rfl (by simp only [nsmbColsMax_eq, c] at hcC ⊢; omega) (by omega) (by omega)
    (fun j hj => by
      rw [show 16 * (tgt + 1) + j + 1 = 16 * (tgt + 1) + (j + 1) by omega]
      simpa [show j + 1 ≠ 8 by omega, show j + 1 ≤ 7 by omega, show j + 1 ≠ 6 by omega] using
        nsmbTileAt_portCol_at_tgt prob k idx (j + 1) hk hidx6 (by omega))
    s2 hx2 (by rw [hy2]; congr 2; omega) hg2 hev2
  have hopen4 : nsmbTileBlocking (compileToNsmb game prob) s3.activeEvents
      (s3.px, s3.py + 1) = false := by
    rw [hx3, hy3, show 16 * (tgt + 1) + 4 + 1 = 16 * (tgt + 1) + 5 by omega]
    exact nsmbTileBlocking_compile_air game prob s3.activeEvents
      (by simp only [nsmbColsMax_eq, c] at hcC ⊢; omega) (by omega)
      (by simpa using nsmbTileAt_portCol_at_tgt prob k idx 5 hk hidx6 (by omega))
  have hst4 := nsmb_step_y_up game prob qs s3 hg3 (hevCore s3 hev3) (by omega) hopen4
  rcases hst4 with ⟨hr4, hx4, hy4, hg4, hev4⟩
  let s4 := stepPlayerState (compileToNsmb game prob) s3 (s3.px, s3.py + 1)
  have hx4' : s4.px = 16 * c + 8 := by rw [hx4, hx3]
  have hy4' : s4.py = 16 * (tgt + 1) + 5 := by rw [hy4, hy3]
  have hctrl4 : (⟨16 * c + 8, 16 * (tgt + 1) + 5, evPortOW prob k idx, true, true, false⟩ :
      NsmbLocCtrl) ∈ (compileToNsmb game prob).locCtrls := by
    dsimp [c, tgt]
    exact portCtrl_mem game prob k idx hk hidx6 _ (by simp [nsmbOneWayCtrls_eq, hdown])
  have hset4 : evPortOW prob k idx ∈ s4.activeEvents := by
    have hm := mem_stepPlayer_y_ge_16_match game prob s3
      ⟨16 * c + 8, 16 * (tgt + 1) + 5, evPortOW prob k idx, true, true, false⟩
      hctrl4 rfl (by dsimp only; omega) (evPortOW_not_zone game prob k idx)
    have heqp : (s3.px, s3.py + 1) = (16 * c + 8, 16 * (tgt + 1) + 5) := by rw [hx3, hy3]
    dsimp only [s4]; rw [heqp]; exact hm.2 rfl
  have hopen5 : nsmbTileBlocking (compileToNsmb game prob) s4.activeEvents
      (s4.px, s4.py + 1) = false := by
    rw [hx4', hy4', show 16 * (tgt + 1) + 5 + 1 = 16 * (tgt + 1) + 6 by omega]
    exact nsmbTileBlocking_compile_ev game prob s4.activeEvents
      (by simp only [nsmbColsMax_eq, c] at hcC ⊢; omega) (by omega)
      (by simpa using nsmbTileAt_portCol_at_tgt prob k idx 6 hk hidx6 (by omega))
      (by simp [hset4])
  have hst5 := nsmb_step_y_up game prob qs s4 hg4 (hevCore s4 hev4) (by omega) hopen5
  rcases hst5 with ⟨hr5, hx5, hy5, hg5, hev5⟩
  let s5 := stepPlayerState (compileToNsmb game prob) s4 (s4.px, s4.py + 1)
  have hx5' : s5.px = 16 * c + 8 := by rw [hx5, hx4']
  have hy5' : s5.py = 16 * (tgt + 1) + 6 := by rw [hy5, hy4']
  have hopen6 : nsmbTileBlocking (compileToNsmb game prob) s5.activeEvents
      (s5.px, s5.py + 1) = false := by
    rw [hx5', hy5', show 16 * (tgt + 1) + 6 + 1 = 16 * (tgt + 1) + 7 by omega]
    exact nsmbTileBlocking_compile_air game prob s5.activeEvents
      (by simp only [nsmbColsMax_eq, c] at hcC ⊢; omega) (by omega)
      (by simpa using nsmbTileAt_portCol_at_tgt prob k idx 7 hk hidx6 (by omega))
  have hst6 := nsmb_step_y_up game prob qs s5 hg5 (hevCore s5 hev5) (by omega) hopen6
  rcases hst6 with ⟨hr6, hx6, hy6, hg6, hev6⟩
  let s6 := stepPlayerState (compileToNsmb game prob) s5 (s5.px, s5.py + 1)
  have hx6' : s6.px = 16 * c + 8 := by rw [hx6, hx5']
  have hy6' : s6.py = 16 * (tgt + 1) + 7 := by rw [hy6, hy5']
  have hopen7 : nsmbTileBlocking (compileToNsmb game prob) s6.activeEvents
      (s6.px, s6.py + 1) = false := by
    rw [hx6', hy6', show 16 * (tgt + 1) + 7 + 1 = 16 * (tgt + 1) + 8 by omega]
    exact nsmbTileBlocking_compile_air game prob s6.activeEvents
      (by simp only [nsmbColsMax_eq, c] at hcC ⊢; omega) (by omega)
      (by simpa using nsmbTileAt_portCol_at_tgt prob k idx 8 hk hidx6 (by omega))
  have hst7 := nsmb_step_y_up game prob qs s6 hg6 (hevCore s6 hev6) (by omega) hopen7
  rcases hst7 with ⟨hr7, hx7, hy7, hg7, hev7⟩
  let s7 := stepPlayerState (compileToNsmb game prob) s6 (s6.px, s6.py + 1)
  have hx7' : s7.px = 16 * c + 8 := by rw [hx7, hx6']
  have hy7' : s7.py = 16 * (tgt + 1) + 8 := by rw [hy7, hy6']
  have hnotX : ¬ IsXoverCell prob c tgt := by
    rintro (⟨_, _, hlt⟩ | ⟨hge, _, _⟩)
    · dsimp [c] at hlt
      have hkd : (c - 1) / 6 = k := by dsimp [c]; omega
      have hid : (c - 1) % 6 = idx := by dsimp [c]; omega
      rw [hkd, hid] at hlt; omega
    · dsimp [c] at hge; omega
  obtain ⟨s8, hr8, hx8, hy8, hg8, hev8⟩ := nsmb_walkHoriz_fromCol game prob qs s7 c tgt
    hc1 hcC htgt hnotX hx7' hy7' hg7 hev7
  refine ⟨s8, nsmbReaches_trans hr0 (nsmbReaches_trans hr1 (nsmbReaches_trans hr2
    (nsmbReaches_trans hr3 (nsmbReaches_trans hr4 (nsmbReaches_trans hr5
    (nsmbReaches_trans hr6 (nsmbReaches_trans hr7 hr8))))))), ?_⟩
  exact (goodRest_iff_parts prob qs tgt s8).2 ⟨htgt, hx8, hy8, hg8, hev8⟩

end NsmbPortRouting

section NsmbChambers

theorem evGad_not_in_zones_of_lt6 (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (k slot : ℕ) (hslot : slot ≠ 6 ∧ slot ≠ 7 ∧ slot ≠ 8 ∧ slot < 12) :
    ∀ z ∈ (compileToNsmb game prob).zones, z.ev ≠ evGad k slot := by
  intro z hz heq
  obtain ⟨k', _, hzs⟩ := zones_ev_in_slots game prob hz
  rcases hzs with h | h | h <;> rw [h] at heq <;>
    have hij := evGad_inj (by omega) hslot.2.2.2 heq <;> omega

theorem mem_applyLocCtrls_gad_match (k : ℕ) (c : NsmbLocCtrl)
    (hc : c ∈ nsmbGadLocCtrls k) (evs : List ℕ) :
    c.targetEv ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs ↔ c.setTo = true := by
  refine mem_applyLocCtrls_of_unique _ c.onPlayer c.x c.y evs c hc ⟨rfl, rfl, rfl⟩ ?_
  intro c' hc' hp' hx' hy' _
  simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hc'
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only at hp' hx' hy' <;> first | rfl | exact False.elim (Bool.noConfusion hp') | omega

theorem mem_applyLocCtrls_gad_ne_target (k : ℕ) (c : NsmbLocCtrl)
    (hc : c ∈ nsmbGadLocCtrls k) (ev' : ℕ) (hne : ev' ≠ c.targetEv) (evs : List ℕ) :
    ev' ∈ applyLocCtrls (nsmbGadLocCtrls k) c.onPlayer c.x c.y evs ↔ ev' ∈ evs := by
  apply mem_applyLocCtrls_of_ne
  intro c' hc' hp' hx' hy'
  simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hc'
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only at hp' hx' hy' hne <;>
    first | exact hne.symm | exact False.elim (Bool.noConfusion hp') | omega

theorem applyCtrls_gad_preserves_other (game : NsmbGame)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (isPlayer : Bool) (x y k : ℕ)
    (hk : k < prob.system.gadgets.length) (hx0 : 16 + 96 * k ≤ x) (hx1 : x < 16 + 96 * (k + 1))
    (hy : y < 16) (evs : List ℕ) (k' slot : ℕ) (_hk' : k' < prob.system.gadgets.length)
    (hne : k' ≠ k) (hslot : slot < 12) :
    evGad k' slot ∈ applyCtrls (compileToNsmb game prob) isPlayer x y evs ↔
      evGad k' slot ∈ evs := by
  simp only [applyCtrls_eq]
  have hloc := applyLocCtrls_gad_eq game prob isPlayer x y hy k hk hx0 hx1 evs
  rw [hloc]
  have hlocOther : ∀ k₀ s₀ : ℕ, k₀ ≠ k → s₀ < 12 →
      (evGad k₀ s₀ ∈ applyLocCtrls (nsmbGadLocCtrls k) isPlayer x y evs ↔
        evGad k₀ s₀ ∈ evs) := by
    intro k₀ s₀ hkne hs0
    apply mem_applyLocCtrls_of_ne
    intro c hc _ _ _
    simp only [nsmbGadLocCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> intro heq <;>
      (have hij := evGad_inj (by omega) hs0 heq; exact hkne hij.1.symm)
  have hev := applyEvCtrls_gad_eq game prob evs
    (applyLocCtrls (nsmbGadLocCtrls k) isPlayer x y evs) k hk
    (fun k₀ _ hkne s₀ hs0 => hlocOther k₀ s₀ hkne (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
      rcases hs0 with rfl | rfl | rfl | rfl <;> omega))
  rw [hev, mem_applyEvCtrls_of_ne]
  · exact hlocOther k' slot hne hslot
  · intro c hc
    simp only [nsmbGadEvCtrls_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> intro heq <;>
      (have hij := evGad_inj (by omega) hslot heq; exact hne hij.1.symm)

theorem syncZones_gad_other (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (k : ℕ) (gs : List (ℕ × ℕ)) (evs : List ℕ)
    (hotherG : ∀ k' < prob.system.gadgets.length, k' ≠ k →
      gs.count (16 + 96 * k' + 4, 0) = qs[k']?.getD 0)
    (hotherLoc : ∀ p ∈ gs, ∃ k' < prob.system.gadgets.length,
      (k' ≠ k ∧ p = (16 + 96 * k' + 4, 0)) ∨
        (k' = k ∧ 16 + 96 * k ≤ p.1 ∧ p.1 < 16 + 96 * (k + 1)))
    (hevOther : ∀ k' < prob.system.gadgets.length, k' ≠ k →
      evGad k' 0 ∉ evs ∧ evGad k' 1 ∉ evs ∧ evGad k' 3 ∉ evs ∧ evGad k' 4 ∉ evs) :
    ∀ k' < prob.system.gadgets.length, k' ≠ k →
      evGad k' 0 ∉ syncZones (compileToNsmb game prob).zones gs evs ∧
      evGad k' 1 ∉ syncZones (compileToNsmb game prob).zones gs evs ∧
      evGad k' 3 ∉ syncZones (compileToNsmb game prob).zones gs evs ∧
      evGad k' 4 ∉ syncZones (compileToNsmb game prob).zones gs evs ∧
      evGad k' 7 ∉ syncZones (compileToNsmb game prob).zones gs evs ∧
      evGad k' 8 ∉ syncZones (compileToNsmb game prob).zones gs evs ∧
      (evGad k' 6 ∈ syncZones (compileToNsmb game prob).zones gs evs ↔ 0 < qs[k']?.getD 0) := by
  intro k' hk' hne
  have hzmem : ∀ z ∈ (compileToNsmb game prob).zones,
      (z.ev ∈ syncZones (compileToNsmb game prob).zones gs evs ↔ ∃ p ∈ z.tiles, p ∈ gs) :=
    fun z hz => mem_syncZones_of_mem _ _ _ z hz fun z' hz' heq => zones_unique game prob hz' hz heq
  have hnonZ : ∀ s' ∈ [0, 1, 3, 4],
      evGad k' s' ∈ syncZones (compileToNsmb game prob).zones gs evs ↔ evGad k' s' ∈ evs := by
    intro s' hs'
    apply mem_syncZones_of_ne
    apply evGad_not_in_zones_of_lt6 game prob k' s'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl <;> omega
  have hz7 : evGad k' 7 ∉ syncZones (compileToNsmb game prob).zones gs evs := by
    have hm : (⟨evGad k' 7, [(16 + 96 * k' + 2, 1), (16 + 96 * k' + 3, 1),
        (16 + 96 * k' + 4, 1)]⟩ : NsmbZone) ∈ (compileToNsmb game prob).zones := by
      simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
      exact ⟨k', hk', by simp [nsmbGadZones_eq]⟩
    rw [hzmem _ hm]; rintro ⟨p, hpz, hpg⟩
    rcases hotherLoc p hpg with ⟨k₀, _, ⟨_, rfl⟩ | ⟨rfl, hx0, hx1⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
      rcases hpz with h | h | h <;> have h2 := (Prod.mk.inj h).2 <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
      rcases hpz with h | h | h <;> have h1 := (Prod.mk.inj h).1 <;> omega
  have hz8 : evGad k' 8 ∉ syncZones (compileToNsmb game prob).zones gs evs := by
    have hm : (⟨evGad k' 8, [(16 + 96 * k' + 5, 0), (16 + 96 * k' + 6, 0)]⟩ : NsmbZone) ∈
        (compileToNsmb game prob).zones := by
      simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
      exact ⟨k', hk', by simp [nsmbGadZones_eq]⟩
    rw [hzmem _ hm]; rintro ⟨p, hpz, hpg⟩
    rcases hotherLoc p hpg with ⟨k₀, _, ⟨hk0ne, rfl⟩ | ⟨rfl, hx0, hx1⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
      rcases hpz with h | h <;> have h1 := (Prod.mk.inj h).1 <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
      rcases hpz with h | h <;> have h1 := (Prod.mk.inj h).1 <;> omega
  have hz6 : evGad k' 6 ∈ syncZones (compileToNsmb game prob).zones gs evs ↔
      0 < qs[k']?.getD 0 := by
    have hm : (⟨evGad k' 6, [(16 + 96 * k' + 4, 0)]⟩ : NsmbZone) ∈
        (compileToNsmb game prob).zones := by
      simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
      exact ⟨k', hk', by simp [nsmbGadZones_eq]⟩
    rw [hzmem _ hm]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
    rw [← hotherG k' hk' hne, List.count_pos_iff]
  refine ⟨by rw [hnonZ 0 (by simp)]; exact (hevOther k' hk' hne).1,
    by rw [hnonZ 1 (by simp)]; exact (hevOther k' hk' hne).2.1,
    by rw [hnonZ 3 (by simp)]; exact (hevOther k' hk' hne).2.2.1,
    by rw [hnonZ 4 (by simp)]; exact (hevOther k' hk' hne).2.2.2,
    hz7, hz8, hz6⟩

theorem applyCtrls_gad_none_on_k (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (isPlayer : Bool) (x y k : ℕ) (hk : k < prob.system.gadgets.length)
    (hx0 : 16 + 96 * k ≤ x) (hx1 : x < 16 + 96 * (k + 1)) (hy : y < 16)
    (hnone : ∀ c ∈ nsmbGadLocCtrls k, c.onPlayer = isPlayer → c.x = x → c.y = y → False)
    (evs : List ℕ) (slot : ℕ) (_hslot : slot < 12) :
    evGad k slot ∈ applyCtrls (compileToNsmb game prob) isPlayer x y evs ↔ evGad k slot ∈ evs := by
  simp only [applyCtrls_eq]
  rw [applyLocCtrls_gad_eq game prob isPlayer x y hy k hk hx0 hx1 evs,
    applyLocCtrls_eq_of_none _ _ _ _ _ hnone,
    applyEvCtrls_eq_of_no_trigger game prob _ _ (fun _ _ _ _ => Iff.rfl)]

theorem nsmb_gad_player_walk_noCtrl (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs : List ℕ) (k gx y₀ d : ℕ) (hk : k < prob.system.gadgets.length)
    (hy0pos : 0 < y₀) (hy : y₀ < 16) (hbd : gx + d ≤ 88)
    (hair : ∀ j < d, nsmbTileAt prob (16 + 96 * k + gx + j + 1) y₀ = .air)
    (hnoCtrl : ∀ j < d, ∀ c ∈ nsmbGadLocCtrls k,
      c.onPlayer = true → c.x = 16 + 96 * k + gx + j + 1 → c.y = y₀ → False) :
    ∀ s : NsmbState, s.px = 16 + 96 * k + gx → s.py = y₀ →
      GoodGoombas prob qs s → GoodEvs prob qs s.activeEvents →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧
        s'.px = 16 + 96 * k + gx + d ∧ s'.py = y₀ ∧
        GoodGoombas prob qs s' ∧ GoodEvs prob qs s'.activeEvents := by
  induction d generalizing gx with
  | zero =>
    intro s hx hy0 hg hev
    exact ⟨s, nsmbReaches_refl _ s, hx, hy0, hg, hev⟩
  | succ d ih =>
    intro s hx hy0 hg hev
    have hopen : nsmbTileBlocking (compileToNsmb game prob) s.activeEvents
        (s.px + 1, s.py) = false := by
      rw [hx, hy0]
      exact nsmbTileBlocking_compile_air game prob s.activeEvents
        (by simp only [nsmbColsMax_eq]; omega) (by have := lt_maxVertexBound_start prob; omega)
        (hair 0 (Nat.zero_lt_succ _))
    have hfree : (s.px + 1, s.py) ∉ s.goombas := by
      rw [hy0]; exact not_mem_goombas_of_y_pos hg hy0pos
    have hr1 : NsmbReaches (compileToNsmb game prob) s
        (stepPlayerState (compileToNsmb game prob) s (s.px + 1, s.py)) :=
      nsmbReaches_player _ s (s.px + 1, s.py) (mem_playerAdj_right s.px s.py) hopen hfree
    let s1 := stepPlayerState (compileToNsmb game prob) s (s.px + 1, s.py)
    have hx1 : s1.px = 16 + 96 * k + (gx + 1) := by simp only [s1, stepPlayerState_eq]; omega
    have hy1 : s1.py = y₀ := by simp only [s1, stepPlayerState_eq]; exact hy0
    have hev1 : GoodEvs prob qs s1.activeEvents := by
      have hother := syncZones_gad_other game prob qs k s.goombas
        (applyCtrls (compileToNsmb game prob) true (s.px + 1) s.py s.activeEvents)
        (fun k' _ _ => hg.2.1 k' (by omega))
        (fun p hp => by
          rcases hg.2.2 p hp with ⟨k', hk', rfl⟩
          by_cases hkk' : k' = k
          · exact ⟨k', hk', Or.inr ⟨hkk', by omega, by omega⟩⟩
          · exact ⟨k', hk', Or.inl ⟨hkk', rfl⟩⟩)
        (fun k' hk' hkne => by
          have ha : ∀ slot < 12,
              evGad k' slot ∈ applyCtrls (compileToNsmb game prob) true (s.px + 1) s.py
                s.activeEvents →
              evGad k' slot ∈ s.activeEvents :=
            fun slot hs => (applyCtrls_gad_preserves_other game prob true (s.px + 1) s.py k hk
              (by omega) (by omega) (by omega) s.activeEvents k' slot hk' hkne hs).1
          exact ⟨fun h => (hev k' hk').1 (ha 0 (by omega) h),
            fun h => (hev k' hk').2.1 (ha 1 (by omega) h),
            fun h => (hev k' hk').2.2.1 (ha 3 (by omega) h),
            fun h => (hev k' hk').2.2.2.1 (ha 4 (by omega) h)⟩)
      intro k' hk'
      by_cases hkk' : k' = k
      · subst hkk'
        have hzmem : ∀ z ∈ (compileToNsmb game prob).zones,
            (z.ev ∈ s1.activeEvents ↔ ∃ p ∈ z.tiles, p ∈ s.goombas) := fun z hz =>
          mem_syncZones_of_mem _ _ _ z hz fun z' hz' heq => zones_unique game prob hz' hz heq
        have hnonZ : ∀ s' ∈ [0, 1, 3, 4],
            evGad k' s' ∈ s1.activeEvents ↔ evGad k' s' ∈ s.activeEvents := by
          intro s' hs'
          have hlt12 : s' < 12 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
            rcases hs' with rfl | rfl | rfl | rfl <;> omega
          simp only [s1, stepPlayerState_eq]
          rw [mem_syncZones_of_ne _ _ _ _ (evGad_not_in_zones_of_lt6 game prob k' s' (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
            rcases hs' with rfl | rfl | rfl | rfl <;> omega))]
          rw [hx, hy0]
          exact applyCtrls_gad_none_on_k game prob true (16 + 96 * k' + gx + 1) y₀ k' hk'
            (by omega) (by omega) hy (hnoCtrl 0 (Nat.zero_lt_succ _)) s.activeEvents s' hlt12
        have hz7 : evGad k' 7 ∉ s1.activeEvents := by
          have hm : (⟨evGad k' 7, [(16 + 96 * k' + 2, 1), (16 + 96 * k' + 3, 1),
              (16 + 96 * k' + 4, 1)]⟩ : NsmbZone) ∈ (compileToNsmb game prob).zones := by
            simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
            exact ⟨k', hk', by simp [nsmbGadZones_eq]⟩
          rw [hzmem _ hm]; rintro ⟨p, hpz, hpg⟩
          rcases hg.2.2 p hpg with ⟨k₀, _, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
          rcases hpz with h | h | h <;> have h2 := (Prod.mk.inj h).2 <;> omega
        have hz8 : evGad k' 8 ∉ s1.activeEvents := by
          have hm : (⟨evGad k' 8, [(16 + 96 * k' + 5, 0), (16 + 96 * k' + 6, 0)]⟩ : NsmbZone) ∈
              (compileToNsmb game prob).zones := by
            simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
            exact ⟨k', hk', by simp [nsmbGadZones_eq]⟩
          rw [hzmem _ hm]; rintro ⟨p, hpz, hpg⟩
          rcases hg.2.2 p hpg with ⟨k₀, _, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpz
          rcases hpz with h | h <;> have h1 := (Prod.mk.inj h).1 <;> omega
        have hz6 : evGad k' 6 ∈ s1.activeEvents ↔ 0 < qs[k']?.getD 0 := by
          have hm : (⟨evGad k' 6, [(16 + 96 * k' + 4, 0)]⟩ : NsmbZone) ∈
              (compileToNsmb game prob).zones := by
            simp only [compileToNsmb_eq]; simp only [List.mem_flatMap, List.mem_range]
            exact ⟨k', hk', by simp [nsmbGadZones_eq]⟩
          rw [hzmem _ hm]; simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
          rw [← hg.2.1 k' hk', List.count_pos_iff]
        refine ⟨by rw [hnonZ 0 (by simp)]; exact (hev k' hk').1,
          by rw [hnonZ 1 (by simp)]; exact (hev k' hk').2.1,
          by rw [hnonZ 3 (by simp)]; exact (hev k' hk').2.2.1,
          by rw [hnonZ 4 (by simp)]; exact (hev k' hk').2.2.2.1,
          hz7, hz8, hz6⟩
      · exact hother k' hk' hkk'
    have hg1 : GoodGoombas prob qs s1 := hg
    obtain ⟨s', hr2, hx2, hy2, hg2, hev2⟩ := ih (gx + 1) (by omega)
      (fun j hj => by
        rw [show 16 + 96 * k + (gx + 1) + j + 1 = 16 + 96 * k + gx + (j + 1) + 1 by omega]
        exact hair (j + 1) (by omega))
      (fun j hj => by
        rw [show 16 + 96 * k + (gx + 1) + j + 1 = 16 + 96 * k + gx + (j + 1) + 1 by omega]
        exact hnoCtrl (j + 1) (by omega))
      s1 hx1 hy1 hg1 hev1
    exact ⟨s', nsmbReaches_trans hr1 hr2, by omega, hy2, hg2, hev2⟩

end NsmbChambers

end Papers.arxiv_2405_10546
