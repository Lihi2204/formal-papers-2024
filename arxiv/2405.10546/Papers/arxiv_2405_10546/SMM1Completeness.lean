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

public import Papers.arxiv_2405_10546.SMM1Helpers

/-!
# Super Mario Maker 1 Completeness (Section 4.1)

Proves completeness (`compileToSmm1_complete`) of `compileToSmm1` against planar `Inc-DecNZ-PZ`
reachability.
-/

public section

namespace Papers.arxiv_2405_10546

section Smm1Completeness

private theorem smm1_step_simulate (style : SmmNormalStyle)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (qs qs' : List ℕ) (v v' : ℕ) (s : Smm1State)
    (hr : Smm1GoodRest prob qs v s)
    (hst : SystemStep incDecNZPZ (compileToPlanar prob).toReachProblem.system ⟨qs, v⟩ ⟨qs', v'⟩) :
    ∃ s' : Smm1State, Smm1Reaches (compileToSmm1 style prob) s s' ∧
      Smm1GoodRest prob qs' v' s' := by
  let L := compileToPlanar prob
  let lvl := compileToSmm1 style prob
  rcases hr with ⟨hpT, hpCh, hbg, hgs, hcnt, p, hp_mem, hp_id, hs_xy⟩
  rcases s with ⟨spx, spy, sgs, spT, spCh, sbg⟩
  subst hpT hpCh hbg
  have hxy : spx = (smmPtCoord p).1 ∧ spy = (smmPtCoord p).2 := Prod.mk.inj hs_xy
  rcases hxy with ⟨rfl, rfl⟩
  dsimp only at hgs hcnt
  cases hst with
  | wireFwd he =>
    simp only [PlanarLayout.toReachProblem_eq] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨w, hw, hwe⟩
    cases hab : wireEndsOf w with
    | none =>
      simp only [wireEndsOf_eq] at hab
      cases h1 : w.head? <;> cases h2 : w[w.length - 1]? <;>
        simp [h1, h2] at hab hwe
    | some ends =>
      rcases ends with ⟨wa, wb⟩
      have hwe' : (v, v') = (L.ptId wa, L.ptId wb) := by
        simp only [wireEndsOf_eq] at hab
        cases h1 : w.head? <;> cases h2 : w[w.length - 1]? <;> rw [h1, h2] at hab hwe
        · cases hab
        · cases hab
        · cases hab
        · simp only [Option.some.injEq, Prod.mk.injEq] at hab
          rcases hab with ⟨rfl, rfl⟩
          exact List.mem_singleton.1 hwe
      have hv_a := (Prod.mk.inj hwe').1
      have hv_b := (Prod.mk.inj hwe').2
      obtain ⟨hwa, hwb⟩ := mem_points_wire_ends L hw hab
      have hpa : p = wa := ptId_inj_mem L hp_mem hwa (hp_id.trans hv_a)
      subst hpa
      refine ⟨⟨(smmPtCoord wb).1, (smmPtCoord wb).2, sgs, 0, [], none⟩,
        smm1_wire_traverse hw hab hgs,
        rfl, rfl, rfl, hgs, hcnt, wb, hwb, hv_b.symm, rfl⟩
  | wireBwd he =>
    simp only [PlanarLayout.toReachProblem_eq] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨w, hw, hwe⟩
    cases hab : wireEndsOf w with
    | none =>
      simp only [wireEndsOf_eq] at hab
      cases h1 : w.head? <;> cases h2 : w[w.length - 1]? <;>
        simp [h1, h2] at hab hwe
    | some ends =>
      rcases ends with ⟨wa, wb⟩
      have hwe' : (v', v) = (L.ptId wa, L.ptId wb) := by
        simp only [wireEndsOf_eq] at hab
        cases h1 : w.head? <;> cases h2 : w[w.length - 1]? <;> rw [h1, h2] at hab hwe
        · cases hab
        · cases hab
        · cases hab
        · simp only [Option.some.injEq, Prod.mk.injEq] at hab
          rcases hab with ⟨rfl, rfl⟩
          exact List.mem_singleton.1 hwe
      have hv_a := (Prod.mk.inj hwe').1
      have hv_b := (Prod.mk.inj hwe').2
      obtain ⟨hwa, hwb⟩ := mem_points_wire_ends L hw hab
      have hpb : p = wb := ptId_inj_mem L hp_mem hwb (hp_id.trans hv_b)
      subst hpb
      have hv := compileToPlanar_isValid prob
      simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true] at hv
      have hvw := List.all_eq_true.1 hv.1.1.1.2 w hw
      have hsp_rev := smmWirePath_spec (validWire_reverse hvw) (wireEndsOf_reverse hab)
      have hhd : w.head? = some wa := by
        simp only [wireEndsOf_eq] at hab
        cases h1 : w.head? <;> cases h2 : w[w.length - 1]? <;> rw [h1, h2] at hab
        · cases hab
        · cases hab
        · cases hab
        · simp only [Option.some.injEq, Prod.mk.injEq] at hab
          exact congrArg some hab.1
      have ha_rev_air : smm1TileAt (compileToSmm1 style prob) (smmPtCoord p) = .air := by
        have hsp := smmWirePath_spec hvw hab
        have hne : smmWirePath w ≠ [] := by
          simp only [validWire_eq] at hvw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hvw
          match w, hvw.1.1 with
          | _ :: _ :: _, _ => simp [smmWirePath_cons_cons, smmSegPoints_eq, smmScale_eq]
        have hlast_mem : smmPtCoord p ∈ smmPtCoord wa :: smmWirePath w := by
          rw [← hsp.2.2]; exact List.mem_cons_of_mem _ (getLastD_mem_of_ne_nil hne _)
        refine smm1TileAt_air_wirePt hw ?_
        simp only [smm1WireTiles_eq]; rw [hhd]
        exact List.mem_map.2 ⟨smmPtCoord p, hlast_mem, rfl⟩
      have hwalk := smm1_walkAirList (style := style) rfl hgs none (smmWirePath w.reverse)
        (smmPtCoord p) hsp_rev.1 ?_ (fun _ _ _ => by simp [smm1OneWayOk_eq, ha_rev_air])
      · refine ⟨⟨(smmPtCoord wa).1, (smmPtCoord wa).2, sgs, 0, [], none⟩, ?_,
          rfl, rfl, rfl, hgs, hcnt, wa, hwa, hv_a.symm, rfl⟩
        have hlast : smmPtCoord wa = (smmWirePath w.reverse).getLastD (smmPtCoord p) :=
          hsp_rev.2.2.symm
        rw [hlast]
        exact hwalk
      · intro pt hpt
        have hon_rev := hsp_rev.2.1 pt hpt
        have hon : onWireBool w pt = true := onWireBool_reverse hon_rev
        have hout : ∀ bx ∈ L.boxes, inBoxOpenInterior bx pt = false :=
          fun bx hbx => validWire_no_boxOpenInterior hw hon bx hbx
        obtain ⟨hb1, hb2⟩ := smm1TileAt_below_safe_of_outside (style := style) hout
        have hmem_p : pt ∈ smmPtCoord wa :: smmWirePath w :=
          onWireBool_mem_smmWirePath hvw hhd hon
        refine ⟨smm1TileAt_air_wirePt hw (by
          simp only [smm1WireTiles_eq]; rw [hhd]; exact List.mem_map.2 ⟨pt, hmem_p, rfl⟩),
          hb1, hb2, ?_, ?_, by simp⟩
        · intro bx hbx heq
          have hin := hout bx hbx
          rw [inBoxOpenInterior_eq_false] at hin
          apply hin; rw [heq]; simp only [smm1CtrPos_eq, smmScale_eq]; omega
        · intro bx hbx heq
          have hin := hout bx hbx
          rw [inBoxOpenInterior_eq_false] at hin
          apply hin; rw [heq]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega
  | gadget hgk hsk hg =>
    rename_i k g a_loc b_loc q_st r_st
    simp only [PlanarLayout.toReachProblem_eq] at hgk
    have hk : k < L.boxes.length := by
      by_contra hge
      rw [List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgk
      cases hgk
    have hg_eq : ⟨L.boxes[k].init, fun loc => L.ptId (L.boxes[k].portPt loc)⟩ = g := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hk] at hgk
      exact Option.some.inj hgk
    let b := L.boxes[k]
    have hb : b ∈ L.boxes := List.getElem_mem hk
    have hq_eq : q_st = qs[k]?.getD 0 := by rw [hsk]; rfl
    have hpa : p = b.portPt a_loc := ptId_inj_mem L hp_mem (mem_points_port L hb a_loc)
      (hp_id.trans (by subst hg_eq; rfl))
    subst hpa
    let o := smmBoxOrigin b
    have hband1_ground : ∀ dx dy : ℕ, 1 ≤ dx → dx ≤ 30 →
        (∀ e ∈ smm1IncOffsets, (e.1, e.2.1) ≠ (dx, dy)) →
        smm1BoxKindAt dx dy = .ground := fun dx dy _ _ hno =>
      smm1BoxKindAt_eq_ground_of_forall fun e he hp => by
        simp only [smm1BoxOffsets_eq, List.mem_append] at he
        rcases he with (h | h) | h
        · exact hno e h hp
        · have := smm1DecOffsets_mem h; have := Prod.mk.inj hp; omega
        · have := smm1PzOffsets_mem h; have := Prod.mk.inj hp; omega
    have hband2_ground : ∀ dx dy : ℕ, 44 ≤ dx → dx ≤ 79 →
        (∀ e ∈ smm1DecOffsets, (e.1, e.2.1) ≠ (dx, dy)) →
        smm1BoxKindAt dx dy = .ground := fun dx dy _ _ hno =>
      smm1BoxKindAt_eq_ground_of_forall fun e he hp => by
        simp only [smm1BoxOffsets_eq, List.mem_append] at he
        rcases he with (h | h) | h
        · have := smm1IncOffsets_mem h; have := Prod.mk.inj hp; omega
        · exact hno e h hp
        · have := smm1PzOffsets_mem h; have := Prod.mk.inj hp; omega
    have hband3_ground : ∀ dx dy : ℕ, dx = 32 →
        (∀ e ∈ smm1PzOffsets, (e.1, e.2.1) ≠ (dx, dy)) →
        smm1BoxKindAt dx dy = .ground := fun dx dy _ hno =>
      smm1BoxKindAt_eq_ground_of_forall fun e he hp => by
        simp only [smm1BoxOffsets_eq, List.mem_append] at he
        rcases he with (h | h) | h
        · have := smm1IncOffsets_mem h; have := Prod.mk.inj hp; omega
        · have := smm1DecOffsets_mem h; have := Prod.mk.inj hp; omega
        · exact hno e h hp
    have hinc_off_ground : ∀ dx dy : ℕ, 1 ≤ dx → dx ≤ 30 →
        ((dx ≤ 26 ∧ dy ≠ 32 ∧ dy ≠ 64) ∨ 65 ≤ dy) →
        smm1BoxKindAt dx dy = .ground := fun dx dy _ _ hdy =>
      hband1_ground dx dy (by omega) (by omega) fun e he hp => by
        obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
        simp only [smm1IncOffsets_eq, List.mem_append, List.mem_map, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ((⟨_, _, rfl⟩ | h1) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
        · dsimp only at hp2; omega
        · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only at hp1 hp2; omega)
        · dsimp only at hp1 hp2; omega
        · dsimp only at hp2; omega
    have hdec_off_ground : ∀ dx dy : ℕ, 44 ≤ dx → dx ≤ 79 → 65 ≤ dy →
        smm1BoxKindAt dx dy = .ground := fun dx dy _ _ h65 =>
      hband2_ground dx dy (by omega) (by omega) fun e he hp => by
        have := smm1DecOffsets_mem he
        obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
        omega
    have hport_step_out : ∀ (loc : IncDecNZPZLoc) (dx dy : ℕ)
        (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79)
        (hs : (dx, dy, .air) ∈ smm1BoxOffsets)
        (hadj : smmAdj (o.1 + dx, o.2 + dy) (smmPtCoord (b.portPt loc)) = true)
        (gs0 : List (ℕ × ℕ)) (hgs0 : ∀ g ∈ gs0, ∃ bx ∈ L.boxes, g = smm1CtrPos bx),
        smm1StepBool lvl ⟨o.1 + dx, o.2 + dy, gs0, 0, [], none⟩
          ⟨(smmPtCoord (b.portPt loc)).1, (smmPtCoord (b.portPt loc)).2, gs0, 0, [], none⟩ =
          true := by
      intro loc dx dy hdx1 hdx2 hdy1 hdy2 hs hadj gs0 hgs0
      have hair_p : smm1TileAt lvl (smmPtCoord (b.portPt loc)) = .air :=
        smm1TileAt_air_port (style := style) hb loc
      have hbd := smm1TileAt_port_lt_bounds (style := style) hb loc
      have hws := wireLocSound_of_port hb loc (prob := prob)
      have ⟨hb1, hb2⟩ := smm1TileAt_below_safe_of_outside (style := style) hws.1
      have ⟨hcbs, hspks⟩ := smm1TileAt_below_safe_of_air hb1 hb2
      have hng : smmPtCoord (b.portPt loc) ∉ gs0 := fun hm => by
        rcases hgs0 _ hm with ⟨bx, hbx, heq⟩
        have hin := hws.1 bx hbx
        rw [inBoxOpenInterior_eq_false] at hin
        apply hin; rw [heq]; simp only [smm1CtrPos_eq, smmScale_eq]; omega
      have hself_air : smm1TileAt lvl (o.1 + dx, o.2 + dy) = .air := by
        have ht := smm1TileAt_box_eq (style := style) hb hdx1 hdx2 hdy1 hdy2
        rw [smm1BoxKindAt_air_of_mem hs] at ht
        exact ht
      have hdec0 : smm1StepDecFn lvl.decChambers gs0 none (o.2 + dy)
          (smmPtCoord (b.portPt loc)).1 (smmPtCoord (b.portPt loc)).2 = (gs0, none) := by
        simp only [smm1StepDecFn_eq]
        have hf : (lvl.decChambers.find? fun d =>
            d.hx == (smmPtCoord (b.portPt loc)).1 &&
            d.hy == (smmPtCoord (b.portPt loc)).2 &&
            o.2 + dy == (smmPtCoord (b.portPt loc)).2 + 1) = none := by
          rw [List.find?_eq_none]
          intro d hd hp
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          simp only [lvl, compileToSmm1_eq] at hd; rw [List.mem_map] at hd
          rcases hd with ⟨bx, hbx, rfl⟩
          have hin := hws.1 bx hbx
          rw [inBoxOpenInterior_eq_false] at hin
          apply hin; simp only [smmBoxOrigin_eq, smmScale_eq] at hp; omega
        rw [hf]; simp
      refine smm1StepBool_of_cand hadj hbd (by rw [hair_p]; rfl)
        (by rw [hair_p]; exact fun h => by cases h)
        (by rw [hair_p]; rintro (h | h) <;> cases h)
        (by rw [hself_air]; rfl) (by rw [hair_p]; rfl) hng
        (fun h => absurd h hcbs) (fun h => absurd h hspks)
        (by rw [hdec0]; simp [smm1StepIncFn_eq, hair_p])
    have hbox_conds : ∀ dx dy, 1 ≤ dx → dx ≤ 79 → 1 ≤ dy → dy ≤ 79 →
        (dx, dy, .air) ∈ smm1BoxOffsets →
        (smm1BoxKindAt dx (dy + 1) = .air ∨ smm1BoxKindAt dx (dy + 1) = .ground) →
        (smm1BoxKindAt dx (dy + 2) = .air ∨ smm1BoxKindAt dx (dy + 2) = .ground) →
        dy + 1 ≤ 79 → dy + 2 ≤ 79 → (dx ≠ 32 ∨ dy ≠ 40) → (dx ≠ 44 ∨ dy ≠ 48) →
        smm1TileAt lvl (o.1 + dx, o.2 + dy) = .air ∧
        (smm1TileAt lvl (o.1 + dx, o.2 + dy + 1) = .air ∨
          smm1TileAt lvl (o.1 + dx, o.2 + dy + 1) = .ground) ∧
        (smm1TileAt lvl (o.1 + dx, o.2 + dy + 2) = .air ∨
          smm1TileAt lvl (o.1 + dx, o.2 + dy + 2) = .ground) ∧
        (∀ b' ∈ L.boxes, (o.1 + dx, o.2 + dy) ≠ smm1CtrPos b') ∧
        (∀ b' ∈ L.boxes,
          (o.1 + dx, o.2 + dy) ≠ ((smmBoxOrigin b').1 + 44, (smmBoxOrigin b').2 + 48)) :=
      fun dx dy h1 h2 h3 h4 hs hb1 hb2 hd1 hd2 hn1 hn2 =>
        smm1_box_air_conds (style := style) hb h1 h2 h3 h4 hs hb1 hb2 hd1 hd2 hn1 hn2
    cases hg with
    | inc q0 =>
      -- 1. incIn (0,32) -> (1..23, 32)
      have h23 : Smm1Reaches lvl ⟨o.1, o.2 + 32, sgs, 0, [], none⟩
          ⟨o.1 + 23, o.2 + 32, sgs, 0, [], none⟩ := by
        have hp_air := smm1TileAt_air_port (style := style) hb .incIn
        simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq] at hp_air ⊢
        let pts := (List.range 23).map fun j => (o.1 + (j + 1), o.2 + 32)
        have hlast : pts.getLastD (o.1, o.2 + 32) = (o.1 + 23, o.2 + 32) := by
          dsimp [pts]; rw [map_range_getLastD 23 (by omega)]
        have hwalk : Smm1Reaches lvl ⟨o.1, o.2 + 32, sgs, 0, [], none⟩
            ⟨(pts.getLastD (o.1, o.2 + 32)).1, (pts.getLastD (o.1, o.2 + 32)).2,
              sgs, 0, [], none⟩ := by
          refine smm1_walkAirList rfl hgs none pts (o.1, o.2 + 32) ?_ ?_ (fun _ _ _ => ?_)
          · intro i hi
            dsimp [pts] at hi ⊢; simp only [List.length_map, List.length_range] at hi
            cases i with
            | zero =>
              simp only [↓reduceIte, List.getElem!_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range (by omega : 0 < 23), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; left; exact ⟨by omega, rfl⟩
            | succ i' =>
              have hne0 : i' + 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, List.getElem!_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range (by omega : i' < 23),
                List.getElem?_range (by omega : i' + 1 < 23), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; left; exact ⟨by omega, rfl⟩
          · intro pt hpt
            dsimp [pts] at hpt; rw [List.mem_map] at hpt
            rcases hpt with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            have hself : (j + 1, 32, .air) ∈ smm1BoxOffsets := by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1IncOffsets_eq, List.mem_map,
                List.mem_range]
              left; left; left; left; left; exact ⟨j, hj, rfl⟩
            have h33 := hinc_off_ground (j + 1) 33 (by omega) (by omega) (Or.inl (by omega))
            have h34 := hinc_off_ground (j + 1) 34 (by omega) (by omega) (Or.inl (by omega))
            obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := hbox_conds (j + 1) 32 (by omega) (by omega)
              (by omega) (by omega) hself (Or.inr h33) (Or.inr h34)
              (by omega) (by omega) (by omega) (by omega)
            exact ⟨ha1, ha2, ha3, ha4, ha5, by simp⟩
          · have hp' : smm1TileAt lvl (o.1, o.2 + 32) = .air := by
              convert hp_air using 2
              simp only [o, smmBoxOrigin_eq, smmScale_eq]; ext <;> omega
            simp [lvl, smm1OneWayOk_eq, hp']
        rw [hlast] at hwalk; exact hwalk
      -- 2. (23,32) -> (24,32)
      have h24 : smm1StepBool lvl ⟨o.1 + 23, o.2 + 32, sgs, 0, [], none⟩
          ⟨o.1 + 24, o.2 + 32, sgs, 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb (.oneWay .right) .ground .ground rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [o, smm1OneWayOk_eq, oneWayAllows_eq])
          (smm1_not_goomba hb sgs 24 32 hgs (by omega)) (by simp) (by omega)
          (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 23 32 = .air := rfl; rw [this]; simp [smm1OneWayOk_eq]
      -- 3. (24,32) -> (25,32) [triggers pSwitchTrigger]
      let ch := [(o.1 + 25, o.2 + 36)]
      have h25 : smm1StepBool lvl ⟨o.1 + 24, o.2 + 32, sgs, 0, [], none⟩
          ⟨o.1 + 25, o.2 + 32, sgs, 2, ch, none⟩ = true := by
        refine smm1_boxStep_single_tk hb .pSwitchTrigger rfl
          (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs 25 32 hgs (by omega)) ?_ ?_ ?_
        · rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
          have : smm1BoxKindAt 24 32 = .oneWay .right := rfl
          rw [this]; simp [o, smm1OneWayOk_eq, oneWayAllows_eq]
        · have h33 := smm1TileAt_box_eq (style := style) hb (dx := 25) (dy := 33)
            (by omega) (by omega) (by omega) (by omega)
          have hgr : smm1BoxKindAt 25 33 = .ground := rfl
          rw [hgr] at h33; intro hbad; rw [h33] at hbad; simp at hbad
        · have h33 := smm1TileAt_box_eq (style := style) hb (dx := 25) (dy := 33)
            (by omega) (by omega) (by omega) (by omega)
          have hgr : smm1BoxKindAt 25 33 = .ground := rfl
          rw [hgr] at h33; intro hbad; rw [h33] at hbad; simp at hbad
        · have hdec : smm1StepDecFn (compileToSmm1 style prob).decChambers sgs none
              ((smmBoxOrigin b).2 + 32) ((smmBoxOrigin b).1 + 25) ((smmBoxOrigin b).2 + 32) =
              (sgs, none) := by
            simp only [smm1StepDecFn_eq]
            rw [smm1_dec_none hb 25 32 ((smmBoxOrigin b).2 + 32) (by omega)]; simp
          have hfilter : ((compileToSmm1 style prob).incChambers.filter fun c =>
              smmInScreen ((smmBoxOrigin b).1 + 25) ((smmBoxOrigin b).2 + 32) c.cx c.cy) =
              [⟨(smmBoxOrigin b).1 + 25, (smmBoxOrigin b).2 + 36,
                (smmBoxOrigin b).1 + 32, (smmBoxOrigin b).2 + 40⟩] := by
            simp only [compileToSmm1_eq]
            have hnod_ic : (L.boxes.map fun bx =>
                let ox := smmBoxOrigin bx
                Smm1IncChamber.mk (ox.1 + 25) (ox.2 + 36) (ox.1 + 32) (ox.2 + 40)).Nodup := by
              rw [List.nodup_map_iff_inj_on (compileToPlanar_boxes_nodup prob)]
              intro b₁ hb₁ b₂ hb₂ heq
              exact smmBoxOrigin_eq_box hb₁ hb₂ (by
                have hcx := congrArg Smm1IncChamber.cx heq
                have hcy := congrArg Smm1IncChamber.cy heq
                simp only [smmBoxOrigin_eq, smmScale_eq] at hcx hcy ⊢; ext <;> omega)
            refine list_filter_eq_singleton _ _ _ hnod_ic (List.mem_map.2 ⟨b, hb, rfl⟩) ?_
            intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨bx, hbx, rfl⟩
            constructor
            · intro hscr
              by_cases hbb : b = bx
              · subst hbb; rfl
              · exfalso
                have hc1 : inBoxCore b ((smmBoxOrigin b).1 + 25, (smmBoxOrigin b).2 + 32) =
                    true := by
                  rw [inBoxCore_eq_true]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega
                have hc2 : inBoxCore bx ((smmBoxOrigin bx).1 + 25, (smmBoxOrigin bx).2 + 36) =
                    true := by
                  rw [inBoxCore_eq_true]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega
                exact absurd hscr (Bool.eq_false_iff.1
                  (boxes_core_offscreen (prob := prob) hb hbx hbb hc1 hc2))
            · intro heq
              have hcx := congrArg Smm1IncChamber.cx heq
              have hcy := congrArg Smm1IncChamber.cy heq
              have hbe := smmBoxOrigin_eq_box hbx hb (by
                simp only [smmBoxOrigin_eq, smmScale_eq] at hcx hcy ⊢; ext <;> omega)
              subst hbe
              exact decide_eq_true (by simp only [smmScreenRadius_eq]; omega)
          dsimp [o]; rw [hdec]; simp only [smm1StepIncFn_eq]
          simp only [beq_self_eq_true, ↓reduceIte, hfilter, List.foldl_cons, List.foldl_nil,
            List.not_mem_nil, ↓reduceIte]
          refine ⟨trivial, trivial, ?_, trivial⟩
          dsimp [ch, o]
      -- 4. (25,32) -> (26,32)
      have h26 : smm1StepBool lvl ⟨o.1 + 25, o.2 + 32, sgs, 2, ch, none⟩
          ⟨o.1 + 26, o.2 + 32, sgs, 1, ch, none⟩ = true := by
        refine smm1_boxStep_single_tk hb (.oneWay .right) rfl
          (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) ?_
          (by simp [o, smm1OneWayOk_eq, oneWayAllows_eq])
          (smm1_not_goomba hb sgs 26 32 hgs (by omega)) ?_ ?_ ?_
        · rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
          have : smm1BoxKindAt 25 32 = .pSwitchTrigger := rfl
          rw [this]; simp [smm1OneWayOk_eq]
        · have h33 := smm1TileAt_box_eq (style := style) hb (dx := 26) (dy := 33)
            (by omega) (by omega) (by omega) (by omega)
          have hgr : smm1BoxKindAt 26 33 = .ground := rfl
          rw [hgr] at h33; intro hbad; rw [h33] at hbad; simp at hbad
        · have h33 := smm1TileAt_box_eq (style := style) hb (dx := 26) (dy := 33)
            (by omega) (by omega) (by omega) (by omega)
          have hgr : smm1BoxKindAt 26 33 = .ground := rfl
          rw [hgr] at h33; intro hbad; rw [h33] at hbad; simp at hbad
        · simp only [o, smm1StepDecFn_eq]; rw [smm1_dec_none hb 26 32 (o.2 + 32) (by omega)]
          simp only [Option.none_beq_some, Bool.false_eq_true, ↓reduceIte]
          simp only [smm1StepIncFn_eq]
          have hnb : (Smm1TileKind.oneWay .right == .pSwitchTrigger) = false := by
            rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro h; cases h
          simp [hnb]
      -- 5. (26,32) -> (27,32) [coin solid under pTimer=1; drops 1 Goomba onto smm1CtrPos b]
      let sgs' := smm1CtrPos b :: sgs
      have hgs' : ∀ g ∈ sgs', ∃ bx ∈ L.boxes, g = smm1CtrPos bx := fun g hg => by
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨b, hb, rfl⟩
        · exact hgs g hg
      have h27 : smm1StepBool lvl ⟨o.1 + 26, o.2 + 32, sgs, 1, ch, none⟩
          ⟨o.1 + 27, o.2 + 32, sgs', 0, [], none⟩ = true := by
        refine smm1_boxStep_single_tk hb .air rfl
          (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs 27 32 hgs (by omega)) ?_ ?_ ?_
        · rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
          have : smm1BoxKindAt 26 32 = .oneWay .right := rfl
          rw [this]; simp [o, smm1OneWayOk_eq, oneWayAllows_eq]
        · have h33 := smm1TileAt_box_eq (style := style) hb (dx := 27) (dy := 33)
            (by omega) (by omega) (by omega) (by omega)
          have hcn : smm1BoxKindAt 27 33 = .coin := rfl
          rw [hcn] at h33
          rw [show (smmBoxOrigin b).2 + 32 + 1 = o.2 + 33 from by dsimp [o]]
          rw [h33]; intro _
          simp only [smm1TileSolid_eq]
          simp only [Nat.zero_lt_succ]
          exact decide_eq_true (by simp only [smmScreenRadius_eq, o]; omega)
        · have h33 := smm1TileAt_box_eq (style := style) hb (dx := 27) (dy := 33)
            (by omega) (by omega) (by omega) (by omega)
          have hcn : smm1BoxKindAt 27 33 = .coin := rfl
          rw [hcn] at h33
          rw [show (smmBoxOrigin b).2 + 32 + 1 = o.2 + 33 from by dsimp [o]]
          intro hbad; rcases hbad with h1 | ⟨h1, _⟩ <;> rw [h33] at h1 <;> cases h1
        · have hdec : smm1StepDecFn (compileToSmm1 style prob).decChambers sgs none
              ((smmBoxOrigin b).2 + 32) ((smmBoxOrigin b).1 + 27) ((smmBoxOrigin b).2 + 32) =
              (sgs, none) := by
            simp only [smm1StepDecFn_eq]
            rw [smm1_dec_none hb 27 32 ((smmBoxOrigin b).2 + 32) (by omega)]; simp
          have hfilter : ((compileToSmm1 style prob).incChambers.filter fun c =>
              decide ((c.cx, c.cy) ∈ ch) &&
              smmInScreen ((smmBoxOrigin b).1 + 27) ((smmBoxOrigin b).2 + 32) c.cx c.cy) =
              [⟨(smmBoxOrigin b).1 + 25, (smmBoxOrigin b).2 + 36,
                (smmBoxOrigin b).1 + 32, (smmBoxOrigin b).2 + 40⟩] := by
            simp only [compileToSmm1_eq]
            have hnod_ic : (L.boxes.map fun bx =>
                let ox := smmBoxOrigin bx
                Smm1IncChamber.mk (ox.1 + 25) (ox.2 + 36) (ox.1 + 32) (ox.2 + 40)).Nodup := by
              rw [List.nodup_map_iff_inj_on (compileToPlanar_boxes_nodup prob)]
              intro b₁ hb₁ b₂ hb₂ heq
              exact smmBoxOrigin_eq_box hb₁ hb₂ (by
                have hcx := congrArg Smm1IncChamber.cx heq
                have hcy := congrArg Smm1IncChamber.cy heq
                simp only [smmBoxOrigin_eq, smmScale_eq] at hcx hcy ⊢; ext <;> omega)
            refine list_filter_eq_singleton _ _ _ hnod_ic (List.mem_map.2 ⟨b, hb, rfl⟩) ?_
            intro c hc; rw [List.mem_map] at hc; rcases hc with ⟨bx, hbx, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, ch, List.mem_singleton]
            constructor
            · rintro ⟨hmc, _⟩
              have hbe := smmBoxOrigin_eq_box hbx hb (by
                have h1 := (Prod.mk.inj hmc).1; have h2 := (Prod.mk.inj hmc).2
                simp only [o, smmBoxOrigin_eq, smmScale_eq] at h1 h2 ⊢; ext <;> omega)
              subst hbe; rfl
            · intro heq
              have hcx := congrArg Smm1IncChamber.cx heq
              have hcy := congrArg Smm1IncChamber.cy heq
              have hbe := smmBoxOrigin_eq_box hbx hb (by
                simp only [smmBoxOrigin_eq, smmScale_eq] at hcx hcy ⊢; ext <;> omega)
              subst hbe; refine ⟨by dsimp [o], ?_⟩
              exact decide_eq_true (by simp only [smmScreenRadius_eq]; omega)
          dsimp [o]; rw [hdec]; simp only [smm1StepIncFn_eq]
          have hnb : (Smm1TileKind.air == .pSwitchTrigger) = false := by
            rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro h; cases h
          simp only [hnb, Bool.false_eq_true, ↓reduceIte, hfilter,
            List.foldl_cons, List.foldl_nil]
          dsimp [ch, o]
          have hdq : ((smmBoxOrigin b).1 + 25 == (smmBoxOrigin b).1 + 25 &&
              (smmBoxOrigin b).2 + 36 == (smmBoxOrigin b).2 + 36) = true := by simp
          simp only [hdq, List.filter_cons, List.filter_nil, Bool.or_false,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, trivial, trivial, trivial⟩
          simp [sgs', smm1CtrPos_eq, smmBoxOrigin_eq]
      -- 6. (27,32) -> (28,32) -> (29,32) -> (30,32) -> (30,33)
      have h28 : smm1StepBool lvl ⟨o.1 + 27, o.2 + 32, sgs', 0, [], none⟩
          ⟨o.1 + 28, o.2 + 32, sgs', 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb .air .brick .spike rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs' 28 32 hgs' (by omega)) (by simp) (by omega)
          (by simp [smm1TileSolid_eq]) (by rintro (h | ⟨h, _⟩) <;> cases h)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 27 32 = .air := rfl; rw [this]; simp [smm1OneWayOk_eq]
      have h29 : smm1StepBool lvl ⟨o.1 + 28, o.2 + 32, sgs', 0, [], none⟩
          ⟨o.1 + 29, o.2 + 32, sgs', 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb .air .ground .ground rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs' 29 32 hgs' (by omega)) (by simp) (by omega)
          (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 28 32 = .air := rfl; rw [this]; simp [smm1OneWayOk_eq]
      have h30 : smm1StepBool lvl ⟨o.1 + 29, o.2 + 32, sgs', 0, [], none⟩
          ⟨o.1 + 30, o.2 + 32, sgs', 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb .air (.oneWay .down) .air rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs' 30 32 hgs' (by omega)) (by simp) (by omega)
          (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 29 32 = .air := rfl; rw [this]; simp [smm1OneWayOk_eq]
      have h30_33 : smm1StepBool lvl ⟨o.1 + 30, o.2 + 32, sgs', 0, [], none⟩
          ⟨o.1 + 30, o.2 + 33, sgs', 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb (.oneWay .down) .air .air rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [o, smm1OneWayOk_eq, oneWayAllows_eq])
          (smm1_not_goomba hb sgs' 30 33 hgs' (by omega)) (by simp) (by omega)
          (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 30 32 = .air := rfl; rw [this]; simp [smm1OneWayOk_eq]
      -- 7. (30,33) -> (30,34..64)
      have h30_64 : Smm1Reaches lvl ⟨o.1 + 30, o.2 + 33, sgs', 0, [], none⟩
          ⟨o.1 + 30, o.2 + 64, sgs', 0, [], none⟩ := by
        let pts := (List.range 31).map fun j => (o.1 + 30, o.2 + (j + 34))
        have hlast : pts.getLastD (o.1 + 30, o.2 + 33) = (o.1 + 30, o.2 + 64) := by
          dsimp [pts]; rw [map_range_getLastD 31 (by omega)]
        have hwalk : Smm1Reaches lvl ⟨o.1 + 30, o.2 + 33, sgs', 0, [], none⟩
            ⟨(pts.getLastD (o.1 + 30, o.2 + 33)).1, (pts.getLastD (o.1 + 30, o.2 + 33)).2,
              sgs', 0, [], none⟩ := by
          refine smm1_walkAirList rfl hgs' none pts (o.1 + 30, o.2 + 33) ?_ ?_ ?_
          · intro i hi
            dsimp [pts] at hi ⊢; simp only [List.length_map, List.length_range] at hi
            cases i with
            | zero =>
              simp only [↓reduceIte, List.getElem!_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range (by omega : 0 < 31), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; right; left; exact ⟨rfl, by omega⟩
            | succ i' =>
              have hne0 : i' + 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, List.getElem!_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range (by omega : i' < 31),
                List.getElem?_range (by omega : i' + 1 < 31), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; right; left; exact ⟨rfl, by omega⟩
          · intro pt hpt
            dsimp [pts] at hpt; rw [List.mem_map] at hpt
            rcases hpt with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            have hself : (30, j + 34, .air) ∈ smm1BoxOffsets := by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1IncOffsets_eq, List.mem_map,
                List.mem_range]
              left; left; left; right; exact ⟨j, hj, rfl⟩
            have hsub : ∀ y, y = j + 35 ∨ y = j + 36 → y ≤ 79 ∧
                (smm1BoxKindAt 30 y = .air ∨ smm1BoxKindAt 30 y = .ground) := fun y hy => by
              rcases hy with rfl | rfl
              · refine ⟨by omega, ?_⟩
                by_cases hy64 : j + 35 ≤ 64
                · left; apply smm1BoxKindAt_air_of_mem
                  simp only [smm1BoxOffsets_eq, List.mem_append, smm1IncOffsets_eq, List.mem_map,
                    List.mem_range]
                  left; left; left; right; exact ⟨j + 1, by omega, by ext <;> simp⟩
                · right; exact hinc_off_ground 30 (j + 35) (by omega) (by omega)
                    (Or.inr (by omega))
              · refine ⟨by omega, ?_⟩
                by_cases hy64 : j + 36 ≤ 64
                · left; apply smm1BoxKindAt_air_of_mem
                  simp only [smm1BoxOffsets_eq, List.mem_append, smm1IncOffsets_eq, List.mem_map,
                    List.mem_range]
                  left; left; left; right; exact ⟨j + 2, by omega, by ext <;> simp⟩
                · right; exact hinc_off_ground 30 (j + 36) (by omega) (by omega)
                    (Or.inr (by omega))
            obtain ⟨hd1, hb1⟩ := hsub (j + 35) (Or.inl rfl)
            obtain ⟨hd2, hb2⟩ := hsub (j + 36) (Or.inr rfl)
            obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := hbox_conds 30 (j + 34) (by omega) (by omega)
              (by omega) (by omega) hself hb1 hb2 hd1 hd2 (by omega) (by omega)
            exact ⟨ha1, ha2, ha3, ha4, ha5, by simp⟩
          · intro q r hqr
            dsimp [pts] at hqr
            have hq0 : q = (o.1 + 30, o.2 + 34) := by
              have hhd := congrArg List.head? hqr
              simp [List.head?_map, List.head?_range] at hhd
              exact hhd.symm
            subst hq0
            rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
            have : smm1BoxKindAt 30 33 = .oneWay .down := rfl
            rw [this]; simp [o, smm1OneWayOk_eq, oneWayAllows_eq]
        rw [hlast] at hwalk; exact hwalk
      -- 8. (30,64) -> (29..1, 64) -> incOut (0,64)
      have h1_64 : Smm1Reaches lvl ⟨o.1 + 30, o.2 + 64, sgs', 0, [], none⟩
          ⟨o.1 + 1, o.2 + 64, sgs', 0, [], none⟩ := by
        let pts := (List.range 29).map fun j => (o.1 + (29 - j), o.2 + 64)
        have hlast : pts.getLastD (o.1 + 30, o.2 + 64) = (o.1 + 1, o.2 + 64) := by
          dsimp [pts]; rw [map_range_getLastD 29 (by omega)]
        have hwalk : Smm1Reaches lvl ⟨o.1 + 30, o.2 + 64, sgs', 0, [], none⟩
            ⟨(pts.getLastD (o.1 + 30, o.2 + 64)).1, (pts.getLastD (o.1 + 30, o.2 + 64)).2,
              sgs', 0, [], none⟩ := by
          refine smm1_walkAirList rfl hgs' none pts (o.1 + 30, o.2 + 64) ?_ ?_ (fun _ _ _ => ?_)
          · intro i hi
            dsimp [pts] at hi ⊢; simp only [List.length_map, List.length_range] at hi
            cases i with
            | zero =>
              simp only [↓reduceIte, List.getElem!_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range (by omega : 0 < 29), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; left; exact ⟨by omega, rfl⟩
            | succ i' =>
              have hne0 : i' + 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, List.getElem!_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range (by omega : i' < 29),
                List.getElem?_range (by omega : i' + 1 < 29), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; left; exact ⟨by omega, rfl⟩
          · intro pt hpt
            dsimp [pts] at hpt; rw [List.mem_map] at hpt
            rcases hpt with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            have hself : (29 - j, 64, .air) ∈ smm1BoxOffsets := by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1IncOffsets_eq, List.mem_map,
                List.mem_range]
              left; left; right
              refine ⟨28 - j, by omega, by ext <;> simp; omega⟩
            have h65 := hinc_off_ground (29 - j) 65 (by omega) (by omega) (Or.inr (by omega))
            have h66 := hinc_off_ground (29 - j) 66 (by omega) (by omega) (Or.inr (by omega))
            obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := hbox_conds (29 - j) 64 (by omega) (by omega)
              (by omega) (by omega) hself (Or.inr h65) (Or.inr h66)
              (by omega) (by omega) (by omega) (by omega)
            exact ⟨ha1, ha2, ha3, ha4, ha5, by simp⟩
          · rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
            have : smm1BoxKindAt 30 64 = .air := smm1BoxKindAt_air_of_mem (by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1IncOffsets_eq, List.mem_map,
                List.mem_range]
              left; left; left; right; exact ⟨30, by omega, rfl⟩)
            rw [this]; simp [smm1OneWayOk_eq]
        rw [hlast] at hwalk; exact hwalk
      have hout_step := hport_step_out .incOut 1 64 (by omega) (by omega) (by omega) (by omega)
        (by
          simp only [smm1BoxOffsets_eq, List.mem_append, smm1IncOffsets_eq, List.mem_map,
            List.mem_range]
          left; left; right; exact ⟨0, by omega, rfl⟩)
        (by
          rw [smmAdj_eq_true]; right; left
          simp only [o, smmBoxOrigin_eq, PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq]
          exact ⟨trivial, by omega⟩)
        sgs' hgs'
      have hreach : Smm1Reaches lvl ⟨o.1, o.2 + 32, sgs, 0, [], none⟩
          ⟨(smmPtCoord (b.portPt .incOut)).1, (smmPtCoord (b.portPt .incOut)).2,
            sgs', 0, [], none⟩ :=
        smm1Reaches_trans h23 (smm1Reaches_trans (smm1Reaches_step h24)
          (smm1Reaches_trans (smm1Reaches_step h25) (smm1Reaches_trans (smm1Reaches_step h26)
            (smm1Reaches_trans (smm1Reaches_step h27) (smm1Reaches_trans (smm1Reaches_step h28)
              (smm1Reaches_trans (smm1Reaches_step h29) (smm1Reaches_trans (smm1Reaches_step h30)
                (smm1Reaches_trans (smm1Reaches_step h30_33) (smm1Reaches_trans h30_64
                  (smm1Reaches_trans h1_64 (smm1Reaches_step hout_step)))))))))))
      refine ⟨_, hreach,
        rfl, rfl, rfl, hgs', fun j hj => ?_, b.portPt .incOut, mem_points_port L hb .incOut,
        by subst hg_eq; rfl, rfl⟩
      by_cases hjk : j = k
      · subst hjk
        have hkqs : j < qs.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsk; cases hsk
        simp only [sgs', b, L, List.count_cons_self, List.getElem?_set_self hkqs, Option.getD_some]
        rw [hcnt j hj, ← hq_eq]
      · have hne_pos : smm1CtrPos L.boxes[j] ≠ smm1CtrPos b := fun heq => by
          have := (List.Nodup.getElem_inj_iff (compileToPlanar_boxes_nodup prob)).1
            (smm1CtrPos_eq_box (List.getElem_mem hj) hb heq)
          exact hjk this
        simp only [sgs', List.count_cons, beq_iff_eq]
        rw [ite_eq_right (fun h => absurd h (Ne.symm hne_pos)), Nat.add_zero,
          List.getElem?_set_ne (Ne.symm hjk)]
        exact hcnt j hj
    | decNZ q0 =>
      -- 1. decNZIn (80,64) -> (79..44, 64)
      have h44_64 : Smm1Reaches lvl ⟨o.1 + 80, o.2 + 64, sgs, 0, [], none⟩
          ⟨o.1 + 44, o.2 + 64, sgs, 0, [], none⟩ := by
        have hp_air := smm1TileAt_air_port (style := style) hb .decNZIn
        simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq] at hp_air ⊢
        let pts := (List.range 36).map fun j => (o.1 + (79 - j), o.2 + 64)
        have hlast : pts.getLastD (o.1 + 80, o.2 + 64) = (o.1 + 44, o.2 + 64) := by
          dsimp [pts]; rw [map_range_getLastD 36 (by omega)]
        have hwalk : Smm1Reaches lvl ⟨o.1 + 80, o.2 + 64, sgs, 0, [], none⟩
            ⟨(pts.getLastD (o.1 + 80, o.2 + 64)).1, (pts.getLastD (o.1 + 80, o.2 + 64)).2,
              sgs, 0, [], none⟩ := by
          refine smm1_walkAirList rfl hgs none pts (o.1 + 80, o.2 + 64) ?_ ?_ (fun _ _ _ => ?_)
          · intro i hi
            dsimp [pts] at hi ⊢; simp only [List.length_map, List.length_range] at hi
            cases i with
            | zero =>
              simp only [↓reduceIte, List.getElem!_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range (by omega : 0 < 36), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; left; exact ⟨by omega, rfl⟩
            | succ i' =>
              have hne0 : i' + 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, List.getElem!_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range (by omega : i' < 36),
                List.getElem?_range (by omega : i' + 1 < 36), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; left; exact ⟨by omega, rfl⟩
          · intro pt hpt
            dsimp [pts] at hpt; rw [List.mem_map] at hpt
            rcases hpt with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            have hself : (79 - j, 64, .air) ∈ smm1BoxOffsets := by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1DecOffsets_eq, List.mem_map,
                List.mem_range]
              left; right; left; left; left; left; left
              exact ⟨35 - j, by omega, by ext <;> simp; omega⟩
            have h65 := hdec_off_ground (79 - j) 65 (by omega) (by omega) (by omega)
            have h66 := hdec_off_ground (79 - j) 66 (by omega) (by omega) (by omega)
            obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := hbox_conds (79 - j) 64 (by omega) (by omega)
              (by omega) (by omega) hself (Or.inr h65) (Or.inr h66)
              (by omega) (by omega) (by omega) (by omega)
            exact ⟨ha1, ha2, ha3, ha4, ha5, by simp⟩
          · have hp' : smm1TileAt lvl (o.1 + 80, o.2 + 64) = .air := by
              convert hp_air using 2
              simp only [o, smmBoxOrigin_eq, smmScale_eq]; ext <;> omega
            simp [lvl, smm1OneWayOk_eq, hp']
        rw [hlast] at hwalk; exact hwalk
      -- 2. (44,64) -> (44,63..50)
      have h44_50 : Smm1Reaches lvl ⟨o.1 + 44, o.2 + 64, sgs, 0, [], none⟩
          ⟨o.1 + 44, o.2 + 50, sgs, 0, [], none⟩ := by
        let pts := (List.range 14).map fun j => (o.1 + 44, o.2 + (63 - j))
        have hlast : pts.getLastD (o.1 + 44, o.2 + 64) = (o.1 + 44, o.2 + 50) := by
          dsimp [pts]; rw [map_range_getLastD 14 (by omega)]
        have hwalk : Smm1Reaches lvl ⟨o.1 + 44, o.2 + 64, sgs, 0, [], none⟩
            ⟨(pts.getLastD (o.1 + 44, o.2 + 64)).1, (pts.getLastD (o.1 + 44, o.2 + 64)).2,
              sgs, 0, [], none⟩ := by
          refine smm1_walkAirList rfl hgs none pts (o.1 + 44, o.2 + 64) ?_ ?_ (fun _ _ _ => ?_)
          · intro i hi
            dsimp [pts] at hi ⊢; simp only [List.length_map, List.length_range] at hi
            cases i with
            | zero =>
              simp only [↓reduceIte, List.getElem!_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range (by omega : 0 < 14), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; right; right; exact ⟨rfl, by omega⟩
            | succ i' =>
              have hne0 : i' + 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, List.getElem!_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range (by omega : i' < 14),
                List.getElem?_range (by omega : i' + 1 < 14), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; right; right; exact ⟨rfl, by omega⟩
          · intro pt hpt
            dsimp [pts] at hpt; rw [List.mem_map] at hpt
            rcases hpt with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            have hself : (44, 63 - j, .air) ∈ smm1BoxOffsets := by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1DecOffsets_eq, List.mem_map,
                List.mem_range]
              left; right; left; left; left; left; right
              exact ⟨13 - j, by omega, by ext <;> simp; omega⟩
            have hair_y : ∀ y, 50 ≤ y → y ≤ 64 → smm1BoxKindAt 44 y = .air := fun y hy1 hy2 =>
              smm1BoxKindAt_air_of_mem (by
                simp only [smm1BoxOffsets_eq, List.mem_append, smm1DecOffsets_eq, List.mem_map,
                  List.mem_range]
                by_cases hy64 : y = 64
                · subst hy64; left; right; left; left; left; left; left; exact ⟨0, by omega, rfl⟩
                · left; right; left; left; left; left; right
                  exact ⟨y - 50, by omega, by ext <;> simp; omega⟩)
            have hb1 : smm1BoxKindAt 44 (63 - j + 1) = .air ∨
                smm1BoxKindAt 44 (63 - j + 1) = .ground :=
              Or.inl (hair_y _ (by omega) (by omega))
            have hb2 : smm1BoxKindAt 44 (63 - j + 2) = .air ∨
                smm1BoxKindAt 44 (63 - j + 2) = .ground :=
              if hy : 63 - j + 2 ≤ 64 then Or.inl (hair_y _ (by omega) hy)
              else Or.inr (hdec_off_ground 44 (63 - j + 2) (by omega) (by omega) (by omega))
            obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := hbox_conds 44 (63 - j) (by omega) (by omega)
              (by omega) (by omega) hself hb1 hb2 (by omega) (by omega) (by omega) (by omega)
            exact ⟨ha1, ha2, ha3, ha4, ha5, by simp⟩
          · rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
            have : smm1BoxKindAt 44 64 = .air := smm1BoxKindAt_air_of_mem (by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1DecOffsets_eq, List.mem_map,
                List.mem_range]
              left; right; left; left; left; left; left; exact ⟨0, by omega, rfl⟩)
            rw [this]; simp [smm1OneWayOk_eq]
        rw [hlast] at hwalk; exact hwalk
      -- 3. (44,50) -> (44,49) [.oneWay .up]
      have h49 : smm1StepBool lvl ⟨o.1 + 44, o.2 + 50, sgs, 0, [], none⟩
          ⟨o.1 + 44, o.2 + 49, sgs, 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb (.oneWay .up) .air .air rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [smmAdj_eq_true]; right; right; right; dsimp [o]; exact ⟨rfl, by omega⟩)
          (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [o, smm1OneWayOk_eq, oneWayAllows_eq])
          (smm1_not_goomba hb sgs 44 49 hgs (by omega)) (by simp) (by omega)
          (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 44 50 = .air := smm1BoxKindAt_air_of_mem (by
          simp only [smm1BoxOffsets_eq, List.mem_append, smm1DecOffsets_eq, List.mem_map,
            List.mem_range]
          left; right; left; left; left; left; right; exact ⟨0, by omega, rfl⟩)
        rw [this]; simp [smm1OneWayOk_eq]
      -- 4. (44,49) -> (44,48) [decChamber, erases smm1CtrPos b, sets bg = some (o.1+48, o.2+33)]
      let sgs' := sgs.erase (smm1CtrPos b)
      have hgs' : ∀ g ∈ sgs', ∃ bx ∈ L.boxes, g = smm1CtrPos bx := fun g hg =>
        hgs g (List.mem_of_mem_erase hg)
      let bg := some (o.1 + 48, o.2 + 33)
      have hctr_mem : smm1CtrPos b ∈ sgs := by
        rw [← List.count_pos_iff, hcnt k hk, ← hq_eq]; omega
      have h48 : smm1StepBool lvl ⟨o.1 + 44, o.2 + 49, sgs, 0, [], none⟩
          ⟨o.1 + 44, o.2 + 48, sgs', 0, [], bg⟩ = true := by
        refine smm1_boxStep_single_tk hb .air rfl
          (by omega) (by omega) (by omega) (by omega)
          (by rw [smmAdj_eq_true]; right; right; right; dsimp [o]; exact ⟨rfl, by omega⟩)
          (by simp [smm1TileSolid_eq]) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs 44 48 hgs (by omega)) ?_ ?_ ?_
        · rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
          have : smm1BoxKindAt 44 49 = .oneWay .up := rfl
          rw [this]; simp [o, smm1OneWayOk_eq, oneWayAllows_eq]
        · have h49t := smm1TileAt_box_eq (style := style) hb (dx := 44) (dy := 49)
            (by omega) (by omega) (by omega) (by omega)
          have h49k : smm1BoxKindAt 44 49 = .oneWay .up := rfl
          rw [h49k] at h49t
          rw [show (smmBoxOrigin b).2 + 48 + 1 = o.2 + 49 from by dsimp [o]]
          intro hbad; rw [h49t] at hbad; simp at hbad
        · have h49t := smm1TileAt_box_eq (style := style) hb (dx := 44) (dy := 49)
            (by omega) (by omega) (by omega) (by omega)
          have h49k : smm1BoxKindAt 44 49 = .oneWay .up := rfl
          rw [h49k] at h49t
          rw [show (smmBoxOrigin b).2 + 48 + 1 = o.2 + 49 from by dsimp [o]]
          intro hbad; rcases hbad with h1 | ⟨h1, _⟩ <;> rw [h49t] at h1 <;> cases h1
        · have hf_dec : ((compileToSmm1 style prob).decChambers.find? fun d =>
              d.hx == (smmBoxOrigin b).1 + 44 && d.hy == (smmBoxOrigin b).2 + 48 &&
              (smmBoxOrigin b).2 + 49 == (smmBoxOrigin b).2 + 48 + 1) =
              some ⟨(smmBoxOrigin b).1 + 44, (smmBoxOrigin b).2 + 48,
                (smmBoxOrigin b).1 + 32, (smmBoxOrigin b).2 + 40,
                (smmBoxOrigin b).1 + 48, (smmBoxOrigin b).2 + 33⟩ := by
            simp only [compileToSmm1_eq]
            refine list_find_eq_some _ _ _ (List.mem_map.2 ⟨b, hb, rfl⟩) ?_
            intro d hd; rw [List.mem_map] at hd; rcases hd with ⟨bx, hbx, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq]
            constructor
            · rintro ⟨⟨h1, h2⟩, _⟩
              have := smmBoxOrigin_eq_box hbx hb (by
                simp only [smmBoxOrigin_eq, smmScale_eq] at h1 h2 ⊢; ext <;> omega)
              subst this; rfl
            · intro heq
              have h1 := congrArg Smm1DecChamber.hx heq
              have h2 := congrArg Smm1DecChamber.hy heq
              have := smmBoxOrigin_eq_box hbx hb (by
                simp only [smmBoxOrigin_eq, smmScale_eq] at h1 h2 ⊢; ext <;> omega)
              subst this; exact ⟨⟨rfl, rfl⟩, trivial⟩
          simp only [smm1StepDecFn_eq, o]
          rw [hf_dec]; dsimp only
          have hctr_eq : ((smmBoxOrigin b).1 + 32, (smmBoxOrigin b).2 + 40) = smm1CtrPos b := by
            simp only [smmBoxOrigin_eq, smm1CtrPos_eq]
          rw [hctr_eq]; simp only [hctr_mem, ↓reduceIte, smm1StepIncFn_eq]
          have hnb : (Smm1TileKind.air == .pSwitchTrigger) = false := by
            rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro h; cases h
          have h01 : ((0 : ℕ) == 1) = false := rfl
          simp only [hnb, h01, Bool.false_eq_true, ↓reduceIte, Nat.zero_sub]
          exact ⟨rfl, trivial, trivial, by dsimp [bg, o]⟩
      -- 5. (44,48) -> (45,48) -> (46,48) -> (46,47..32) -> (47,32) -> (48,32) [bounce]
      have h45_48 : smm1StepBool lvl ⟨o.1 + 44, o.2 + 48, sgs', 0, [], bg⟩
          ⟨o.1 + 45, o.2 + 48, sgs', 0, [], bg⟩ = true := by
        refine smm1_boxStep_plain_tk hb (.oneWay .right) .ground .ground rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [o, smm1OneWayOk_eq, oneWayAllows_eq])
          (smm1_not_goomba hb sgs' 45 48 hgs' (by omega))
          (by dsimp [bg, o]; intro h; have := Prod.mk.inj (Option.some.inj h); omega)
          (by omega) (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 44 48 = .air := rfl; rw [this]; simp [smm1OneWayOk_eq]
      have h46_48 : smm1StepBool lvl ⟨o.1 + 45, o.2 + 48, sgs', 0, [], bg⟩
          ⟨o.1 + 46, o.2 + 48, sgs', 0, [], bg⟩ = true := by
        refine smm1_boxStep_plain_tk hb .air .ground .ground rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs' 46 48 hgs' (by omega))
          (by dsimp [bg, o]; intro h; have := Prod.mk.inj (Option.some.inj h); omega)
          (by omega) (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 45 48 = .oneWay .right := rfl
        rw [this]; simp [o, smm1OneWayOk_eq, oneWayAllows_eq]
      have h46_32 : Smm1Reaches lvl ⟨o.1 + 46, o.2 + 48, sgs', 0, [], bg⟩
          ⟨o.1 + 46, o.2 + 32, sgs', 0, [], bg⟩ := by
        let pts := (List.range 16).map fun j => (o.1 + 46, o.2 + (47 - j))
        have hlast : pts.getLastD (o.1 + 46, o.2 + 48) = (o.1 + 46, o.2 + 32) := by
          dsimp [pts]; rw [map_range_getLastD 16 (by omega)]
        have hwalk : Smm1Reaches lvl ⟨o.1 + 46, o.2 + 48, sgs', 0, [], bg⟩
            ⟨(pts.getLastD (o.1 + 46, o.2 + 48)).1, (pts.getLastD (o.1 + 46, o.2 + 48)).2,
              sgs', 0, [], bg⟩ := by
          refine smm1_walkAirList rfl hgs' bg pts (o.1 + 46, o.2 + 48) ?_ ?_ (fun _ _ _ => ?_)
          · intro i hi
            dsimp [pts] at hi ⊢; simp only [List.length_map, List.length_range] at hi
            cases i with
            | zero =>
              simp only [↓reduceIte, List.getElem!_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range (by omega : 0 < 16), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; right; right; exact ⟨rfl, by omega⟩
            | succ i' =>
              have hne0 : i' + 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, List.getElem!_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range (by omega : i' < 16),
                List.getElem?_range (by omega : i' + 1 < 16), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; right; right; exact ⟨rfl, by omega⟩
          · intro pt hpt
            dsimp [pts] at hpt; rw [List.mem_map] at hpt
            rcases hpt with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            have hself : (46, 47 - j, .air) ∈ smm1BoxOffsets := by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1DecOffsets_eq, List.mem_map,
                List.mem_range]
              left; right; left; left; right
              exact ⟨15 - j, by omega, by ext <;> simp; omega⟩
            have h46_g : ∀ y, 49 ≤ y → y ≤ 63 → smm1BoxKindAt 46 y = .ground := fun y hy1 hy2 =>
              hband2_ground 46 y (by omega) (by omega) fun e he hp => by
                obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
                simp only [smm1DecOffsets_eq, List.mem_append, List.mem_map, List.mem_range,
                  List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | h1) | ⟨_, _, rfl⟩) | h2) |
                  ⟨_, _, rfl⟩
                · dsimp only at hp2; omega
                · dsimp only at hp1; omega
                · rcases h1 with rfl | rfl | rfl | rfl <;> (dsimp only at hp1 hp2; omega)
                · dsimp only at hp2; omega
                · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
                    (dsimp only at hp1 hp2; omega)
                · dsimp only at hp2; omega
            have hsub : ∀ y, y = 47 - j + 1 ∨ y = 47 - j + 2 →
                smm1BoxKindAt 46 y = .air ∨ smm1BoxKindAt 46 y = .ground := fun y hy => by
              by_cases hy48 : y ≤ 48
              · left; apply smm1BoxKindAt_air_of_mem
                simp only [smm1BoxOffsets_eq, List.mem_append, smm1DecOffsets_eq, List.mem_map,
                  List.mem_range]
                left; right; left; left; right
                exact ⟨y - 32, by omega, by ext <;> simp; omega⟩
              · right; exact h46_g y (by omega) (by omega)
            obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := hbox_conds 46 (47 - j) (by omega) (by omega)
              (by omega) (by omega) hself (hsub _ (Or.inl rfl)) (hsub _ (Or.inr rfl))
              (by omega) (by omega) (by omega) (by omega)
            exact ⟨ha1, ha2, ha3, ha4, ha5,
              by dsimp [bg, o]; intro h; have := Prod.mk.inj (Option.some.inj h); omega⟩
          · rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
            have : smm1BoxKindAt 46 48 = .air := smm1BoxKindAt_air_of_mem (by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1DecOffsets_eq, List.mem_map,
                List.mem_range]
              left; right; left; left; right; exact ⟨16, by omega, rfl⟩)
            rw [this]; simp [smm1OneWayOk_eq]
        rw [hlast] at hwalk; exact hwalk
      have h47_32 : smm1StepBool lvl ⟨o.1 + 46, o.2 + 32, sgs', 0, [], bg⟩
          ⟨o.1 + 47, o.2 + 32, sgs', 0, [], bg⟩ = true := by
        refine smm1_boxStep_plain_tk hb .air .ground .ground rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs' 47 32 hgs' (by omega))
          (by dsimp [bg, o]; intro h; have := Prod.mk.inj (Option.some.inj h); omega)
          (by omega) (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 46 32 = .air := rfl; rw [this]; simp [smm1OneWayOk_eq]
      have h48_32 : smm1StepBool lvl ⟨o.1 + 47, o.2 + 32, sgs', 0, [], bg⟩
          ⟨o.1 + 48, o.2 + 32, sgs', 0, [], none⟩ = true := by
        refine smm1_boxStep_single_tk hb .air rfl
          (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs' 48 32 hgs' (by omega)) ?_ ?_ ?_
        · rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
          have : smm1BoxKindAt 47 32 = .air := rfl; rw [this]; simp [smm1OneWayOk_eq]
        · have h33 := smm1TileAt_box_eq (style := style) hb (dx := 48) (dy := 33)
            (by omega) (by omega) (by omega) (by omega)
          have hair33 : smm1BoxKindAt 48 33 = .air := rfl
          rw [hair33] at h33
          rw [show (smmBoxOrigin b).2 + 32 + 1 = o.2 + 33 from by dsimp [o]]
          intro hbad; rw [h33] at hbad; simp at hbad
        · intro _; dsimp [bg, o]
        · simp only [smm1StepDecFn_eq, bg, o, smm1StepIncFn_eq]
          have hnb : (Smm1TileKind.air == .pSwitchTrigger) = false := by
            rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro h; cases h
          simp [hnb]
      -- 6. (48,32) -> (49,32) -> (50,32) [.oneWay .right] -> (51..79, 32) -> decNZOut (80,32)
      have h49_32 : smm1StepBool lvl ⟨o.1 + 48, o.2 + 32, sgs', 0, [], none⟩
          ⟨o.1 + 49, o.2 + 32, sgs', 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb .air .ground .ground rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs' 49 32 hgs' (by omega)) (by simp) (by omega)
          (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 48 32 = .air := rfl; rw [this]; simp [smm1OneWayOk_eq]
      have h50_32 : smm1StepBool lvl ⟨o.1 + 49, o.2 + 32, sgs', 0, [], none⟩
          ⟨o.1 + 50, o.2 + 32, sgs', 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb (.oneWay .right) .ground .ground rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp [o, smmAdj_eq]) (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [o, smm1OneWayOk_eq, oneWayAllows_eq])
          (smm1_not_goomba hb sgs' 50 32 hgs' (by omega)) (by simp) (by omega)
          (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 49 32 = .air := rfl; rw [this]; simp [smm1OneWayOk_eq]
      have h79_32 : Smm1Reaches lvl ⟨o.1 + 50, o.2 + 32, sgs', 0, [], none⟩
          ⟨o.1 + 79, o.2 + 32, sgs', 0, [], none⟩ := by
        let pts := (List.range 29).map fun j => (o.1 + (j + 51), o.2 + 32)
        have hlast : pts.getLastD (o.1 + 50, o.2 + 32) = (o.1 + 79, o.2 + 32) := by
          dsimp [pts]; rw [map_range_getLastD 29 (by omega)]
        have hwalk : Smm1Reaches lvl ⟨o.1 + 50, o.2 + 32, sgs', 0, [], none⟩
            ⟨(pts.getLastD (o.1 + 50, o.2 + 32)).1, (pts.getLastD (o.1 + 50, o.2 + 32)).2,
              sgs', 0, [], none⟩ := by
          refine smm1_walkAirList rfl hgs' none pts (o.1 + 50, o.2 + 32) ?_ ?_ ?_
          · intro i hi
            dsimp [pts] at hi ⊢; simp only [List.length_map, List.length_range] at hi
            cases i with
            | zero =>
              simp only [↓reduceIte, List.getElem!_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range (by omega : 0 < 29), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; left; exact ⟨by omega, rfl⟩
            | succ i' =>
              have hne0 : i' + 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, List.getElem!_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range (by omega : i' < 29),
                List.getElem?_range (by omega : i' + 1 < 29), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; left; exact ⟨by omega, rfl⟩
          · intro pt hpt
            dsimp [pts] at hpt; rw [List.mem_map] at hpt
            rcases hpt with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            have hself : (j + 51, 32, .air) ∈ smm1BoxOffsets := by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1DecOffsets_eq, List.mem_map,
                List.mem_range]
              left; right; right; exact ⟨j, hj, rfl⟩
            have h51_g : ∀ y, y = 33 ∨ y = 34 → smm1BoxKindAt (j + 51) y = .ground := fun y hy =>
              hband2_ground (j + 51) y (by omega) (by omega) fun e he hp => by
                obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
                rcases hy with rfl | rfl <;>
                · simp only [smm1DecOffsets_eq, List.mem_append, List.mem_map, List.mem_range,
                    List.mem_cons, List.not_mem_nil, or_false] at he
                  rcases he with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | h1) | ⟨_, _, rfl⟩) | h2) |
                    ⟨_, _, rfl⟩
                  · dsimp only at hp2; omega
                  · dsimp only at hp1; omega
                  · rcases h1 with rfl | rfl | rfl | rfl <;> (dsimp only at hp1; omega)
                  · dsimp only at hp1; omega
                  · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
                      (dsimp only at hp1 hp2; omega)
                  · dsimp only at hp2; omega
            obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := hbox_conds (j + 51) 32 (by omega) (by omega)
              (by omega) (by omega) hself (Or.inr (h51_g 33 (Or.inl rfl)))
              (Or.inr (h51_g 34 (Or.inr rfl))) (by omega) (by omega) (by omega) (by omega)
            exact ⟨ha1, ha2, ha3, ha4, ha5, by simp⟩
          · intro q r hqr
            dsimp [pts] at hqr
            have hq0 : q = (o.1 + 51, o.2 + 32) := by
              have hhd := congrArg List.head? hqr
              simp [List.head?_map, List.head?_range] at hhd
              exact hhd.symm
            subst hq0
            rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
            have : smm1BoxKindAt 50 32 = .oneWay .right := rfl
            rw [this]; simp [o, smm1OneWayOk_eq, oneWayAllows_eq]
        rw [hlast] at hwalk; exact hwalk
      have hout_step := hport_step_out .decNZOut 79 32 (by omega) (by omega) (by omega) (by omega)
        (by
          simp only [smm1BoxOffsets_eq, List.mem_append, smm1DecOffsets_eq, List.mem_map,
            List.mem_range]
          left; right; right; exact ⟨28, by omega, rfl⟩)
        (by
          rw [smmAdj_eq_true]; left
          simp only [o, smmBoxOrigin_eq, PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq]
          exact ⟨by omega, by omega⟩)
        sgs' hgs'
      have hreach : Smm1Reaches lvl ⟨o.1 + 80, o.2 + 64, sgs, 0, [], none⟩
          ⟨(smmPtCoord (b.portPt .decNZOut)).1, (smmPtCoord (b.portPt .decNZOut)).2,
            sgs', 0, [], none⟩ :=
        smm1Reaches_trans h44_64 (smm1Reaches_trans h44_50 (smm1Reaches_trans
          (smm1Reaches_step h49) (smm1Reaches_trans (smm1Reaches_step h48)
            (smm1Reaches_trans (smm1Reaches_step h45_48) (smm1Reaches_trans
              (smm1Reaches_step h46_48) (smm1Reaches_trans h46_32 (smm1Reaches_trans
                (smm1Reaches_step h47_32) (smm1Reaches_trans (smm1Reaches_step h48_32)
                  (smm1Reaches_trans (smm1Reaches_step h49_32) (smm1Reaches_trans
                    (smm1Reaches_step h50_32) (smm1Reaches_trans h79_32
                      (smm1Reaches_step hout_step))))))))))))
      have hreach' : Smm1Reaches lvl
          ⟨(smmPtCoord (b.portPt .decNZIn)).1, (smmPtCoord (b.portPt .decNZIn)).2,
            sgs, 0, [], none⟩
          ⟨(smmPtCoord (b.portPt .decNZOut)).1, (smmPtCoord (b.portPt .decNZOut)).2,
            sgs', 0, [], none⟩ := by
        convert hreach using 2 <;>
          (simp only [o, smmBoxOrigin_eq, PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq]; omega)
      refine ⟨_, hreach',
        rfl, rfl, rfl, hgs', fun j hj => ?_, b.portPt .decNZOut, mem_points_port L hb .decNZOut,
        by subst hg_eq; rfl, rfl⟩
      · by_cases hjk : j = k
        · subst hjk
          have hkqs : j < qs.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsk; cases hsk
          simp only [sgs', b]
          rw [List.count_erase_self, List.getElem?_set_self hkqs, Option.getD_some, hcnt j hj,
            ← hq_eq]
          omega
        · have hne_pos : smm1CtrPos L.boxes[j] ≠ smm1CtrPos b := fun heq => by
            have := (List.Nodup.getElem_inj_iff (compileToPlanar_boxes_nodup prob)).1
              (smm1CtrPos_eq_box (List.getElem_mem hj) hb heq)
            exact hjk this
          simp only [sgs', List.getElem?_set_ne (Ne.symm hjk)]
          rw [List.count_erase_of_ne (by simpa [L, b] using hne_pos)]
          exact hcnt j hj
    | pz =>
      -- 1. pzIn (32,80) -> (32,79..42) -> (32,41) [.trackPlatform] -> (32,40) [ctr] -> (32,39)
      -- [.oneWay .up] -> (32,38..1) -> pzOut (32,0)
      have h32_42 : Smm1Reaches lvl ⟨o.1 + 32, o.2 + 80, sgs, 0, [], none⟩
          ⟨o.1 + 32, o.2 + 42, sgs, 0, [], none⟩ := by
        have hp_air := smm1TileAt_air_port (style := style) hb .pzIn
        simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq] at hp_air ⊢
        let pts := (List.range 38).map fun j => (o.1 + 32, o.2 + (79 - j))
        have hlast : pts.getLastD (o.1 + 32, o.2 + 80) = (o.1 + 32, o.2 + 42) := by
          dsimp [pts]; rw [map_range_getLastD 38 (by omega)]
        have hwalk : Smm1Reaches lvl ⟨o.1 + 32, o.2 + 80, sgs, 0, [], none⟩
            ⟨(pts.getLastD (o.1 + 32, o.2 + 80)).1, (pts.getLastD (o.1 + 32, o.2 + 80)).2,
              sgs, 0, [], none⟩ := by
          refine smm1_walkAirList rfl hgs none pts (o.1 + 32, o.2 + 80) ?_ ?_ (fun _ _ _ => ?_)
          · intro i hi
            dsimp [pts] at hi ⊢; simp only [List.length_map, List.length_range] at hi
            cases i with
            | zero =>
              simp only [↓reduceIte, List.getElem!_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range (by omega : 0 < 38), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; right; right; exact ⟨rfl, by omega⟩
            | succ i' =>
              have hne0 : i' + 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, List.getElem!_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range (by omega : i' < 38),
                List.getElem?_range (by omega : i' + 1 < 38), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; right; right; exact ⟨rfl, by omega⟩
          · intro pt hpt
            dsimp [pts] at hpt; rw [List.mem_map] at hpt
            rcases hpt with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            have hself : (32, 79 - j, .air) ∈ smm1BoxOffsets := by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1PzOffsets_eq, List.mem_map,
                List.mem_range]
              right; left; left; exact ⟨37 - j, by omega, by ext <;> simp; omega⟩
            have ha_self := smm1TileAt_box (style := style) hb hself
            have hb_safe :
                (smm1TileAt lvl (o.1 + 32, o.2 + (79 - j) + 1) = .air ∨
                  smm1TileAt lvl (o.1 + 32, o.2 + (79 - j) + 1) = .ground) ∧
                (smm1TileAt lvl (o.1 + 32, o.2 + (79 - j) + 2) = .air ∨
                  smm1TileAt lvl (o.1 + 32, o.2 + (79 - j) + 2) = .ground) := by
              have hws := wireLocSound_of_port hb .pzIn (prob := prob)
              obtain ⟨ho1, ho2⟩ := smm1TileAt_below_safe_of_outside (style := style) hws.1
              have hport : smmPtCoord (b.portPt .pzIn) = (o.1 + 32, o.2 + 80) := by
                simp only [o, smmBoxOrigin_eq, PlanarBox.portPt_eq, smmPtCoord_eq,
                  smmScale_eq]; ext <;> omega
              have hair_p := hport ▸ smm1TileAt_air_port (style := style) hb .pzIn
              have hlt : ∀ d, d < 38 →
                  smm1TileAt lvl (o.1 + 32, o.2 + (79 - d)) = .air := fun d hd => by
                rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
                apply smm1BoxKindAt_air_of_mem
                simp only [smm1BoxOffsets_eq, List.mem_append, smm1PzOffsets_eq, List.mem_map,
                  List.mem_range]
                right; left; left; exact ⟨37 - d, by omega, by ext <;> simp; omega⟩
              cases j with
              | zero =>
                refine ⟨Or.inl hair_p, ?_⟩
                rw [hport] at ho1; simpa using ho1
              | succ j' =>
                cases j' with
                | zero =>
                  refine ⟨Or.inl (hlt 0 (by omega)), Or.inl hair_p⟩
                | succ j'' =>
                  refine ⟨Or.inl ?_, Or.inl ?_⟩
                  · rw [show o.2 + (79 - (j'' + 2)) + 1 = o.2 + (79 - (j'' + 1)) from by omega]
                    exact hlt (j'' + 1) (by omega)
                  · rw [show o.2 + (79 - (j'' + 2)) + 2 = o.2 + (79 - j'') from by omega]
                    exact hlt j'' (by omega)
            refine ⟨ha_self, hb_safe.1, hb_safe.2, ?_, ?_, by simp⟩
            · intro bx hbx heq
              exact absurd (List.mem_singleton.2 heq)
                (smm1_not_goomba hb [smm1CtrPos bx] 32 (79 - j)
                  (fun g hg => ⟨bx, hbx, List.mem_singleton.1 hg⟩) (by right; omega))
            · intro bx hbx heq
              have ho1 : inBoxOpenInterior b (o.1 + 32, o.2 + (79 - j)) = true := by
                rw [inBoxOpenInterior_eq, decide_eq_true_eq]
                simp only [o, smmBoxOrigin_eq, smmScale_eq]; omega
              have ho2 : inBoxOpenInterior bx (o.1 + 32, o.2 + (79 - j)) = true := by
                rw [heq, inBoxOpenInterior_eq, decide_eq_true_eq]
                simp only [smmBoxOrigin_eq, smmScale_eq]; omega
              by_cases hbb : b = bx
              · subst hbb; simp only [o, smmBoxOrigin_eq] at heq; have := Prod.mk.inj heq; omega
              · exact inBoxClosed_disjoint hb hbx hbb
                  (inBoxOpenInterior_implies_closed ho1) (inBoxOpenInterior_implies_closed ho2)
          · have hp' : smm1TileAt lvl (o.1 + 32, o.2 + 80) = .air := by
              convert hp_air using 2
              simp only [o, smmBoxOrigin_eq, smmScale_eq]; ext <;> omega
            simp [lvl, smm1OneWayOk_eq, hp']
        rw [hlast] at hwalk; exact hwalk
      have h32_41 : smm1StepBool lvl ⟨o.1 + 32, o.2 + 42, sgs, 0, [], none⟩
          ⟨o.1 + 32, o.2 + 41, sgs, 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb .trackPlatform .air .air rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [smmAdj_eq_true]; right; right; right; dsimp [o]; exact ⟨rfl, by omega⟩)
          (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by intro _; dsimp [o]; omega) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs 32 41 hgs (by omega)) (by simp) (by omega)
          (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 32 42 = .air := smm1BoxKindAt_air_of_mem (by
          simp only [smm1BoxOffsets_eq, List.mem_append, smm1PzOffsets_eq, List.mem_map,
            List.mem_range]
          right; left; left; exact ⟨0, by omega, rfl⟩)
        rw [this]; simp [smm1OneWayOk_eq]
      have hnot_ctr : smm1CtrPos b ∉ sgs := by
        rw [← List.count_eq_zero, hcnt k hk, ← hq_eq]
      have h32_40 : smm1StepBool lvl ⟨o.1 + 32, o.2 + 41, sgs, 0, [], none⟩
          ⟨o.1 + 32, o.2 + 40, sgs, 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb .air .trackPlatform .air rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [smmAdj_eq_true]; right; right; right; dsimp [o]; exact ⟨rfl, by omega⟩)
          (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq]) (by simpa [o, smmBoxOrigin_eq, smm1CtrPos_eq] using hnot_ctr)
          (by simp) (by omega) (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 32 41 = .trackPlatform := rfl; rw [this]; simp [smm1OneWayOk_eq]
      have h32_39 : smm1StepBool lvl ⟨o.1 + 32, o.2 + 40, sgs, 0, [], none⟩
          ⟨o.1 + 32, o.2 + 39, sgs, 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb (.oneWay .up) .air .trackPlatform rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [smmAdj_eq_true]; right; right; right; dsimp [o]; exact ⟨rfl, by omega⟩)
          (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [o, smm1OneWayOk_eq, oneWayAllows_eq])
          (smm1_not_goomba hb sgs 32 39 hgs (by omega)) (by simp) (by omega)
          (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 32 40 = .air := rfl; rw [this]; simp [smm1OneWayOk_eq]
      have h32_38 : smm1StepBool lvl ⟨o.1 + 32, o.2 + 39, sgs, 0, [], none⟩
          ⟨o.1 + 32, o.2 + 38, sgs, 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb .air (.oneWay .up) .air rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [smmAdj_eq_true]; right; right; right; dsimp [o]; exact ⟨rfl, by omega⟩)
          (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs 32 38 hgs (by omega)) (by simp) (by omega)
          (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 32 39 = .oneWay .up := rfl
        rw [this]; simp [o, smm1OneWayOk_eq, oneWayAllows_eq]
      have h32_37 : smm1StepBool lvl ⟨o.1 + 32, o.2 + 38, sgs, 0, [], none⟩
          ⟨o.1 + 32, o.2 + 37, sgs, 0, [], none⟩ = true := by
        refine smm1_boxStep_plain_tk hb .air .air (.oneWay .up) rfl rfl rfl
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rw [smmAdj_eq_true]; right; right; right; dsimp [o]; exact ⟨rfl, by omega⟩)
          (by simp [smm1TileSolid_eq]) (by simp) (by simp) (by simp) ?_
          (by simp [smm1OneWayOk_eq])
          (smm1_not_goomba hb sgs 32 37 hgs (by omega)) (by simp) (by omega)
          (by simp) (by simp)
        rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
        have : smm1BoxKindAt 32 38 = .air := smm1BoxKindAt_air_of_mem (by
          simp only [smm1BoxOffsets_eq, List.mem_append, smm1PzOffsets_eq, List.mem_map,
            List.mem_range]
          right; right; exact ⟨37, by omega, rfl⟩)
        rw [this]; simp [smm1OneWayOk_eq]
      have h32_1 : Smm1Reaches lvl ⟨o.1 + 32, o.2 + 37, sgs, 0, [], none⟩
          ⟨o.1 + 32, o.2 + 1, sgs, 0, [], none⟩ := by
        let pts := (List.range 36).map fun j => (o.1 + 32, o.2 + (36 - j))
        have hlast : pts.getLastD (o.1 + 32, o.2 + 37) = (o.1 + 32, o.2 + 1) := by
          dsimp [pts]; rw [map_range_getLastD 36 (by omega)]
        have hwalk : Smm1Reaches lvl ⟨o.1 + 32, o.2 + 37, sgs, 0, [], none⟩
            ⟨(pts.getLastD (o.1 + 32, o.2 + 37)).1, (pts.getLastD (o.1 + 32, o.2 + 37)).2,
              sgs, 0, [], none⟩ := by
          refine smm1_walkAirList rfl hgs none pts (o.1 + 32, o.2 + 37) ?_ ?_ (fun _ _ _ => ?_)
          · intro i hi
            dsimp [pts] at hi ⊢; simp only [List.length_map, List.length_range] at hi
            cases i with
            | zero =>
              simp only [↓reduceIte, List.getElem!_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range (by omega : 0 < 36), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; right; right; exact ⟨rfl, by omega⟩
            | succ i' =>
              have hne0 : i' + 1 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, List.getElem!_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range (by omega : i' < 36),
                List.getElem?_range (by omega : i' + 1 < 36), Option.map_some, Option.getD_some]
              rw [smmAdj_eq_true]; right; right; right; exact ⟨rfl, by omega⟩
          · intro pt hpt
            dsimp [pts] at hpt; rw [List.mem_map] at hpt
            rcases hpt with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
            have hself : (32, 36 - j, .air) ∈ smm1BoxOffsets := by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1PzOffsets_eq, List.mem_map,
                List.mem_range]
              right; right; exact ⟨35 - j, by omega, by ext <;> simp; omega⟩
            have hair_y : ∀ y, 1 ≤ y → y ≤ 38 → smm1BoxKindAt 32 y = .air := fun y hy1 hy2 =>
              smm1BoxKindAt_air_of_mem (by
                simp only [smm1BoxOffsets_eq, List.mem_append, smm1PzOffsets_eq, List.mem_map,
                  List.mem_range]
                right; right; exact ⟨y - 1, by omega, by ext <;> simp; omega⟩)
            have ha1 := smm1TileAt_box (style := style) hb hself
            have hb1 : smm1TileAt lvl (o.1 + 32, o.2 + (36 - j) + 1) = .air ∨
                smm1TileAt lvl (o.1 + 32, o.2 + (36 - j) + 1) = .ground := by
              rw [show o.2 + (36 - j) + 1 = o.2 + (36 - j + 1) from by omega,
                smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
              left; exact hair_y _ (by omega) (by omega)
            have hb2 : smm1TileAt lvl (o.1 + 32, o.2 + (36 - j) + 2) = .air ∨
                smm1TileAt lvl (o.1 + 32, o.2 + (36 - j) + 2) = .ground := by
              rw [show o.2 + (36 - j) + 2 = o.2 + (36 - j + 2) from by omega,
                smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
              left; exact hair_y _ (by omega) (by omega)
            obtain ⟨_, _, _, hnctr, hndec⟩ := hbox_conds 32 (36 - j) (by omega) (by omega)
              (by omega) (by omega) hself
              (Or.inl (hair_y _ (by omega) (by omega)))
              (Or.inl (hair_y _ (by omega) (by omega)))
              (by omega) (by omega) (by omega) (by omega)
            exact ⟨ha1, hb1, hb2, hnctr, hndec, by simp⟩
          · rw [smm1TileAt_box_eq hb (by omega) (by omega) (by omega) (by omega)]
            have : smm1BoxKindAt 32 37 = .air := smm1BoxKindAt_air_of_mem (by
              simp only [smm1BoxOffsets_eq, List.mem_append, smm1PzOffsets_eq, List.mem_map,
                List.mem_range]
              right; right; exact ⟨36, by omega, rfl⟩)
            rw [this]; simp [smm1OneWayOk_eq]
        rw [hlast] at hwalk; exact hwalk
      have hout_step := hport_step_out .pzOut 32 1 (by omega) (by omega) (by omega) (by omega)
        (by
          simp only [smm1BoxOffsets_eq, List.mem_append, smm1PzOffsets_eq, List.mem_map,
            List.mem_range]
          right; right; exact ⟨0, by omega, rfl⟩)
        (by
          rw [smmAdj_eq_true]; right; right; right
          simp only [o, smmBoxOrigin_eq, PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq]
          exact ⟨by omega, trivial⟩)
        sgs hgs
      have hreach : Smm1Reaches lvl ⟨o.1 + 32, o.2 + 80, sgs, 0, [], none⟩
          ⟨(smmPtCoord (b.portPt .pzOut)).1, (smmPtCoord (b.portPt .pzOut)).2,
            sgs, 0, [], none⟩ :=
        smm1Reaches_trans h32_42 (smm1Reaches_trans (smm1Reaches_step h32_41)
          (smm1Reaches_trans (smm1Reaches_step h32_40) (smm1Reaches_trans
            (smm1Reaches_step h32_39) (smm1Reaches_trans (smm1Reaches_step h32_38)
              (smm1Reaches_trans (smm1Reaches_step h32_37) (smm1Reaches_trans h32_1
                (smm1Reaches_step hout_step)))))))
      have hreach' : Smm1Reaches lvl
          ⟨(smmPtCoord (b.portPt .pzIn)).1, (smmPtCoord (b.portPt .pzIn)).2,
            sgs, 0, [], none⟩
          ⟨(smmPtCoord (b.portPt .pzOut)).1, (smmPtCoord (b.portPt .pzOut)).2,
            sgs, 0, [], none⟩ := by
        convert hreach using 2 <;>
          (simp only [o, smmBoxOrigin_eq, PlanarBox.portPt_eq, smmPtCoord_eq, smmScale_eq]; omega)
      have hset : qs.set k 0 = qs := by
        refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
        by_cases hjk : j = k
        · subst hjk
          have hj_get : qs[j] = 0 := by
            rw [List.getElem?_eq_getElem hj2] at hsk
            exact Option.some.inj hsk
          simp [hj_get]
        · exact List.getElem_set_ne (Ne.symm hjk) hj1
      refine ⟨_, hreach',
        rfl, rfl, rfl, hgs, fun j hj => ?_, b.portPt .pzOut, mem_points_port L hb .pzOut,
        by subst hg_eq; rfl, rfl⟩
      · rw [hset]; exact hcnt j hj

private theorem smm1_trace_simulate (style : SmmNormalStyle)
    (prob : ReachProblem ℕ IncDecNZPZLoc) (cfg₁ cfg₂ : SysConfig ℕ)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system cfg₁ cfg₂)
    (s₁ : Smm1State) (hr : Smm1GoodRest prob cfg₁.states cfg₁.loc s₁) :
    ∃ s₂ : Smm1State, Smm1Reaches (compileToSmm1 style prob) s₁ s₂ ∧
      Smm1GoodRest prob cfg₂.states cfg₂.loc s₂ := by
  induction hreach generalizing s₁ with
  | refl => exact ⟨s₁, smm1Reaches_refl _ _, hr⟩
  | tail _ hstep ih =>
    obtain ⟨sm, hrm, hgm⟩ := ih s₁ hr
    obtain ⟨s₂, hr2, hg2⟩ := smm1_step_simulate style prob _ _ _ _ sm hgm hstep
    exact ⟨s₂, smm1Reaches_trans hrm hr2, hg2⟩

/-- Forward correctness (completeness) of the SMM1 compilation:
any valid `Inc-DecNZ-PZ` planarity solution yields a valid SMM1 goal-reaching trace. -/
theorem compileToSmm1_complete (style : SmmNormalStyle) (prob : ReachProblem ℕ IncDecNZPZLoc) :
    PlanarIncDecNZPZReach (compileToPlanar prob) →
    Smm1Reachable style (compileToSmm1 style prob) := by
  rintro ⟨_, qs_end, hreach⟩
  let L := compileToPlanar prob
  let lvl := compileToSmm1 style prob
  have hinit : Smm1GoodRest prob (L.boxes.map PlanarBox.init) L.toReachProblem.start
      (smm1InitState lvl) := by
    refine ⟨rfl, rfl, rfl, fun g hg => ?_, fun k hk => ?_, L.startPt, mem_points_start L, rfl, rfl⟩
    · simp only [smm1InitState_eq, lvl, compileToSmm1_eq] at hg
      rw [List.mem_flatMap] at hg
      rcases hg with ⟨b, hb, hrep⟩
      exact ⟨b, hb, List.eq_of_mem_replicate hrep⟩
    · simp only [List.getElem?_map]
      rw [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
      exact count_flatMap_replicate_ctrPos L.boxes (compileToPlanar_boxes_nodup prob)
        (fun b₁ h₁ b₂ h₂ => smm1CtrPos_eq_box h₁ h₂) k hk
  have hinit_cfg : L.toReachProblem.system.initConfig L.toReachProblem.start =
      ⟨L.boxes.map PlanarBox.init, L.toReachProblem.start⟩ := by
    simp only [System.initConfig_eq, PlanarLayout.toReachProblem_eq]
    rw [List.map_map]; rfl
  rw [hinit_cfg] at hreach
  obtain ⟨s_end, hre, hg_end⟩ := smm1_trace_simulate style prob _ _ hreach (smm1InitState lvl) hinit
  rcases hre with ⟨tr, htr, hlast⟩
  rcases hg_end with ⟨_, _, _, _, _, p, hp_mem, hp_id, hxy⟩
  have hpg : p = L.goalPt := ptId_inj_mem L hp_mem (mem_points_goal L) hp_id
  subst hpg
  refine ⟨rfl, tr, htr, ?_, ?_⟩
  · have := (Prod.mk.inj hxy).1; rw [hlast]; exact this
  · have := (Prod.mk.inj hxy).2; rw [hlast]; exact this

end Smm1Completeness

end Papers.arxiv_2405_10546


