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

public import Papers.arxiv_2405_10546.SMM3DWCompleteness
public import Papers.arxiv_2405_10546.SMM3DWSoundness

/-!
# Super Mario Maker 2 (3D World Style) RE-Completeness (Section 4.3, Theorem 4.3)

Proves soundness (`compileToSmm3dw_sound`) of `compileToSmm3dw` against planar `Inc-DecNZ-PZ`
reachability, combines it with `compileToSmm3dw_complete`, and derives **Theorem 4.3**
(`smm3dwReachable_reComplete`).
-/

public section

namespace Papers.arxiv_2405_10546

section Smm3dwSoundness

private theorem smm3dwSound_inside_dec_mid
    {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ} {s s' : Smm3dwState}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    (hin : inBoxOpenInterior b (s.px, s.py) = true)
    (hv : v = (compileToPlanar prob).ptId (b.portPt .decNZOut))
    (hon : s.onState = true) (hshT : s.snowballTimer = 0) (hshCh : s.pipeChamber = [])
    (hcg : s.clearSnowball = some ((smmBoxOrigin b).1 + 48, (smmBoxOrigin b).2 + 33))
    (hpos :
      (s.py - (smmBoxOrigin b).2 = 48 ∧ 44 ≤ s.px - (smmBoxOrigin b).1 ∧
        s.px - (smmBoxOrigin b).1 ≤ 46) ∨
      (s.px - (smmBoxOrigin b).1 = 46 ∧ 32 ≤ s.py - (smmBoxOrigin b).2 ∧
        s.py - (smmBoxOrigin b).2 ≤ 47) ∨
      (s.px - (smmBoxOrigin b).1 = 47 ∧ s.py - (smmBoxOrigin b).2 = 32))
    (hqlen : qs.length = (compileToPlanar prob).boxes.length)
    (hcnt : ∀ k, ∀ hk : k < (compileToPlanar prob).boxes.length,
      s.koopas.count (smm3dwCtrPos (compileToPlanar prob).boxes[k]) = qs[k]?.getD 0)
    (hg_boxes : ∀ g ∈ s.koopas, ∃ b ∈ (compileToPlanar prob).boxes, g = smm3dwCtrPos b)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
      ((compileToPlanar prob).toReachProblem.system.initConfig
        (compileToPlanar prob).toReachProblem.start) ⟨qs, v⟩)
    (hst : smm3dwStepBool (compileToSmm3dw prob) s s' = true) :
    Smm3dwSoundInv prob s' := by
  let lvl := compileToSmm3dw prob
  obtain ⟨hadj, _, _, hsol, hns, hsemi, how1, how2, hng, hspks, hres⟩ :=
    smm3dwStepBool_unpack hst
  obtain ⟨dx, dy, hdx1, hdx2, hdy1, hdy2, hsx, hsy, hdx_eq, hdy_eq⟩ := inBoxOpenInterior_coords hin
  rw [hdx_eq, hdy_eq] at hpos
  have hdx_ge44 : 44 ≤ dx := by rcases hpos with h | h | h <;> omega
  have hdx_le47 : dx ≤ 47 := by rcases hpos with h | h | h <;> omega
  have hdy_ge32 : 32 ≤ dy := by rcases hpos with h | h | h <;> omega
  have hdy_le48 : dy ≤ 48 := by rcases hpos with h | h | h <;> omega
  obtain ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx'_eq, hdy'_eq, hadj', ho'⟩ :=
    inBoxOpenInterior_step_of_adj hsx hsy hadj hdx1 hdx2 hdy1 hdy2
      ⟨by omega, by omega, by omega, by omega⟩
  have hng_s' : smm3dwTileAt lvl (s'.px, s'.py) ≠ .ground := fun h => by
    rw [h, smm3dwTileSolid_eq] at hsol; cases hsol
  have hkng : smm3dwBoxKindAt dx' dy' ≠ .ground := by
    rw [← smm3dwTileAt_box_eq hb h1 h2 h3 h4, ← hpx', ← hpy']; exact hng_s'
  have hge43 : 43 ≤ dx' := by rcases hadj' with ha | ha | ha | ha <;> omega
  have hle48 : dx' ≤ 48 := by rcases hadj' with ha | ha | ha | ha <;> omega
  have hm := mem_smm3dwDecOffsets_cases (smm3dwDecOffsets_of_ge43 hge43 hkng)
  have hstep_mid : ∀ {tk'} (hnosw : tk' ≠ .onOffSwitch) (hdne : dx' ≠ 48),
      smm3dwTileAt lvl (s'.px, s'.py) = tk' →
      s'.koopas = s.koopas ∧ s'.onState = true ∧ s'.snowballTimer = 0 ∧
      s'.pipeChamber = [] ∧
        s'.clearSnowball = some ((smmBoxOrigin b).1 + 48, (smmBoxOrigin b).2 + 33) := by
    intro tk' hnosw hdne htk'
    dsimp only at hres
    rw [hpx', hpy', hon, hshT, hshCh, hcg] at hres
    rw [← hpx', ← hpy', htk', smm3dw_inside_zero_inc _ _ true _ _ _ hnosw] at hres
    simp only [smm3dwStepDecFn_eq] at hres
    have hnbg : (some ((smmBoxOrigin b).1 + 48, (smmBoxOrigin b).2 + 33) ==
        some (s'.px, s'.py + 1)) = false := by
      rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; intro h
      have h1' := (Prod.mk.inj (Option.some.inj h)).1; rw [hpx'] at h1'; omega
    have hfd : ((compileToSmm3dw prob).decChambers.find? fun d =>
        d.hx == s'.px && d.hy == s'.py && s.py == s'.py + 1) = none := by
      rw [List.find?_eq_none]
      intro d hd hpred; simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      simp only [compileToSmm3dw_eq] at hd; rw [List.mem_map] at hd
      rcases hd with ⟨bx, hbx, rfl⟩
      have ho1 : inBoxOpenInterior b (s'.px, s'.py) = true := ho'
      have ho2 : inBoxOpenInterior bx (s'.px, s'.py) = true := by
        rw [← hpred.1.1, ← hpred.1.2, inBoxOpenInterior_eq, decide_eq_true_eq]
        simp only [smmBoxOrigin_eq, smmScale_eq]; omega
      have hbe : b = bx := by
        by_contra hne; exact inBoxClosed_disjoint hb hbx hne
          (inBoxOpenInterior_implies_closed ho1) (inBoxOpenInterior_implies_closed ho2)
      subst hbe
      dsimp only at hpred; rw [hpx', hpy', hsy] at hpred; omega
    simp only [hnbg, Bool.false_eq_true, ↓reduceIte, hfd] at hres; exact hres
  rcases hm with h | h | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
      ⟨rfl, ha1, ha2, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | h | h | h | h | h
  · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
  · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
  · exfalso; rw [hpx', hpy', smm3dwTileAt_box_eq hb h1 h2 h3 h4] at how2
    have hk49 : smm3dwBoxKindAt 44 49 = .clearPipe .up :=
      smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    rw [hk49] at how2; simp only [smm3dwPipeOk_eq, oneWayAllows_eq] at how2
    rw [decide_eq_true_eq] at how2; omega
  · exfalso
    have h45 : dx = 45 ∧ dy = 48 := by
      rcases hpos with h1p | h1p | h1p <;> rcases hadj' with ha | ha | ha | ha <;> omega
    have hk45 : smm3dwBoxKindAt 45 48 = .clearPipe .right :=
      smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    have hcur : smm3dwTileAt lvl (s.px, s.py) = .clearPipe .right := by
      dsimp [lvl]
      rw [hsx, hsy, h45.1, h45.2,
        smm3dwTileAt_box_eq hb (by omega) (by omega) (by omega) (by omega), hk45]
    rw [hcur] at how1; simp only [smm3dwPipeOk_eq, oneWayAllows_eq] at how1
    rw [decide_eq_true_eq] at how1; omega
  · exfalso; rw [hpx', hpy', smm3dwTileAt_box_eq hb h1 h2 h3 h4] at hsol
    have hk47 : smm3dwBoxKindAt 44 47 = .pBlock false :=
      smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    rw [hk47] at hsol; simp [smm3dwTileSolid_eq] at hsol
  · have h44 : dx = 44 ∧ dy = 48 := by
      by_contra hne
      have h46 : dx = 46 ∧ dy = 48 := by
        rcases hpos with h1p | h1p | h1p <;> rcases hadj' with ha | ha | ha | ha <;> omega
      rw [hpx', hpy', smm3dwTileAt_box_eq hb h1 h2 h3 h4] at how2
      have hk45 : smm3dwBoxKindAt 45 48 = .clearPipe .right :=
        smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
      rw [hk45] at how2; simp only [smm3dwPipeOk_eq, oneWayAllows_eq] at how2
      rw [decide_eq_true_eq] at how2; omega
    have hk45 : smm3dwBoxKindAt 45 48 = .clearPipe .right :=
      smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := hstep_mid (tk' := .clearPipe .right)
      (by intro h; cases h) (by omega)
      (by dsimp [lvl]; rw [hpx', hpy', smm3dwTileAt_box_eq hb h1 h2 h3 h4, hk45])
    refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
      hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
        Or.inl ⟨hdy'_eq, by rw [hdx'_eq]; omega, by rw [hdx'_eq]; omega⟩⟩)))⟩⟩
  · have hk_air : smm3dwBoxKindAt 46 dy' = .air := smm3dwBoxKindAt_air_of_mem (by
      simp only [smm3dwBoxOffsets_eq, List.mem_append, smm3dwDecOffsets_eq, List.mem_map,
        List.mem_range]
      left; right; left; left; right; exact ⟨dy' - 32, by omega, by ext <;> simp; omega⟩)
    obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := hstep_mid (tk' := .air)
      (by intro h; cases h) (by omega)
      (by dsimp [lvl]; rw [hpx', hpy', smm3dwTileAt_box_eq hb h1 h2 h3 h4, hk_air])
    refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
      hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
        if hy48 : dy' = 48 then Or.inl ⟨by rw [hdy'_eq]; omega, by rw [hdx'_eq]; omega,
          by rw [hdx'_eq]⟩
        else Or.inr (Or.inl ⟨hdx'_eq, by rw [hdy'_eq]; omega,
          by rw [hdy'_eq]; omega⟩)⟩)))⟩⟩
  · have hk47 : smm3dwBoxKindAt 47 32 = .air :=
      smm3dwBoxKindAt_air_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := hstep_mid (tk' := .air)
      (by intro h; cases h) (by omega)
      (by dsimp [lvl]; rw [hpx', hpy', smm3dwTileAt_box_eq hb h1 h2 h3 h4, hk47])
    refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
      hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hon', hshT', hshCh', hcg',
        Or.inr (Or.inr ⟨hdx'_eq, hdy'_eq⟩)⟩)))⟩⟩
  · dsimp only at hres
    rw [hpx', hpy', hon, hshT, hshCh, hcg] at hres
    have hk48 : smm3dwBoxKindAt 48 32 = .air :=
      smm3dwBoxKindAt_air_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    have htk48 : smm3dwTileAt lvl ((smmBoxOrigin b).1 + 48, (smmBoxOrigin b).2 + 32) =
      .air := by
      dsimp [lvl]; rw [smm3dwTileAt_box_eq hb h1 h2 h3 h4, hk48]
    rw [htk48, smm3dw_inside_zero_inc _ _ true _ _ _ (by intro h; cases h)] at hres
    simp only [smm3dwStepDecFn_eq] at hres
    have hbgeq : (some ((smmBoxOrigin b).1 + 48, (smmBoxOrigin b).2 + 33) ==
        some ((smmBoxOrigin b).1 + 48, (smmBoxOrigin b).2 + 32 + 1)) = true := by simp
    simp only [hbgeq, ↓reduceIte] at hres
    rcases hres with ⟨hgs', hon', hshT', hshCh', hcg'⟩
    refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
      hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hon', hshT',
        hshCh', hcg', hdy'_eq, by rw [hdx'_eq], by rw [hdx'_eq]; omega⟩))))⟩⟩
  all_goals (exfalso; rcases hadj' with ha | ha | ha | ha <;> omega)

private theorem smm3dwSound_inside_dec_post
    {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ} {s s' : Smm3dwState}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    (hin : inBoxOpenInterior b (s.px, s.py) = true)
    (hv : v = (compileToPlanar prob).ptId (b.portPt .decNZOut))
    (hon : s.onState = true) (hshT : s.snowballTimer = 0)
    (hshCh : s.pipeChamber = []) (hcg : s.clearSnowball = none)
    (hdy32 : s.py - (smmBoxOrigin b).2 = 32)
    (hdx_l : 48 ≤ s.px - (smmBoxOrigin b).1)
    (hdx_r : s.px - (smmBoxOrigin b).1 ≤ 79)
    (hqlen : qs.length = (compileToPlanar prob).boxes.length)
    (hcnt : ∀ k, ∀ hk : k < (compileToPlanar prob).boxes.length,
      s.koopas.count (smm3dwCtrPos (compileToPlanar prob).boxes[k]) = qs[k]?.getD 0)
    (hg_boxes : ∀ g ∈ s.koopas, ∃ b ∈ (compileToPlanar prob).boxes, g = smm3dwCtrPos b)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
      ((compileToPlanar prob).toReachProblem.system.initConfig
        (compileToPlanar prob).toReachProblem.start) ⟨qs, v⟩)
    (hst : smm3dwStepBool (compileToSmm3dw prob) s s' = true) :
    Smm3dwSoundInv prob s' := by
  let lvl := compileToSmm3dw prob
  obtain ⟨hadj, _, _, hsol, hns, hsemi, how1, how2, hng, hspks, hres⟩ :=
    smm3dwStepBool_unpack hst
  obtain ⟨dx, dy, hdx1, hdx2, hdy1, hdy2, hsx, hsy, hdx_eq, hdy_eq⟩ := inBoxOpenInterior_coords hin
  rw [hdx_eq] at hdx_l hdx_r; rw [hdy_eq] at hdy32
  have hng_s' : smm3dwTileAt lvl (s'.px, s'.py) ≠ .ground := fun h => by
    rw [h, smm3dwTileSolid_eq] at hsol; cases hsol
  by_cases ho' : inBoxOpenInterior b (s'.px, s'.py) = true
  · obtain ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx'_eq, hdy'_eq⟩ := inBoxOpenInterior_coords ho'
    have hadj' : (dx + 1 = dx' ∧ 32 = dy') ∨ (dx' + 1 = dx ∧ 32 = dy') ∨
        (dx = dx' ∧ 32 + 1 = dy') ∨ (dx = dx' ∧ dy' + 1 = 32) := by
      rw [smmAdj_eq_true, hsx, hsy, hdy32, hpx', hpy'] at hadj; omega
    have hkng : smm3dwBoxKindAt dx' dy' ≠ .ground := by
      rw [← smm3dwTileAt_box_eq hb h1 h2 h3 h4, ← hpx', ← hpy']; exact hng_s'
    have hge43 : 43 ≤ dx' := by rcases hadj' with ha | ha | ha | ha <;> omega
    have hm := mem_smm3dwDecOffsets_cases (smm3dwDecOffsets_of_ge43 hge43 hkng)
    rcases hm with h | h | h | h | h | h | h | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
        h | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨h1d, h2d, rfl, _⟩
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · have hk47 : smm3dwBoxKindAt 47 32 = .air :=
        smm3dwBoxKindAt_air_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
        hst hsy 47 32 h1 h2 h3 h4 hpx' hpy' (by rw [hk47]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, v, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hon', hshT',
          hshCh', hcg', Or.inr (Or.inr ⟨hdx'_eq, hdy'_eq⟩)⟩)))))⟩⟩
    · have hk48 : smm3dwBoxKindAt 48 32 = .air :=
        smm3dwBoxKindAt_air_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
        hst hsy 48 32 h1 h2 h3 h4 hpx' hpy' (by rw [hk48]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hon', hshT',
          hshCh', hcg', hdy'_eq, by rw [hdx'_eq], by rw [hdx'_eq]; omega⟩))))⟩⟩
    · exfalso
      have hk34 : smm3dwBoxKindAt 48 34 = .spikeEnemy :=
        smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
      have h34 : smm3dwTileAt lvl (s'.px, s'.py + 1) = .spikeEnemy := by
        rw [hpx', hpy', show (smmBoxOrigin b).2 + 33 + 1 = (smmBoxOrigin b).2 + 34 from rfl,
          smm3dwTileAt_box_eq hb (by omega) (by omega) (by omega) (by omega), hk34]
      have hbad := hspks (Or.inl h34); rw [hcg] at hbad; cases hbad
    · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
    · by_cases hdx50 : dx = 50
      · exfalso
        have hk50 : smm3dwBoxKindAt 50 32 = .clearPipe .right :=
          smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
        have hcur : smm3dwTileAt lvl (s.px, s.py) = .clearPipe .right := by
          dsimp [lvl]; rw [hsx, hsy, hdx50, hdy32,
            smm3dwTileAt_box_eq hb (by omega) (by omega) (by omega) (by omega), hk50]
        rw [hcur] at how1; simp only [smm3dwPipeOk_eq, oneWayAllows_eq] at how1
        rw [decide_eq_true_eq] at how1; omega
      · have hk49 : smm3dwBoxKindAt 49 32 = .air :=
          smm3dwBoxKindAt_air_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
        obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
          hst hsy 49 32 h1 h2 h3 h4 hpx' hpy' (by rw [hk49]; intro h; cases h)
          hon hshT hshCh hcg (by left; omega)
        refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
          hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hon', hshT',
            hshCh', hcg', hdy'_eq, by rw [hdx'_eq]; omega, by rw [hdx'_eq]; omega⟩))))⟩⟩
    · by_cases hdx51 : dx = 51
      · exfalso
        rw [hpx', hpy', smm3dwTileAt_box_eq hb h1 h2 h3 h4] at how2
        have hk50 : smm3dwBoxKindAt 50 32 = .clearPipe .right :=
          smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
        rw [hk50] at how2; simp only [smm3dwPipeOk_eq, oneWayAllows_eq] at how2
        rw [decide_eq_true_eq] at how2; omega
      · have hk50 : smm3dwBoxKindAt 50 32 = .clearPipe .right :=
          smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
        obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
          hst hsy 50 32 h1 h2 h3 h4 hpx' hpy' (by rw [hk50]; intro h; cases h)
          hon hshT hshCh hcg (by left; omega)
        refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
          hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hon', hshT',
            hshCh', hcg', hdy'_eq, by rw [hdx'_eq]; omega, by rw [hdx'_eq]; omega⟩))))⟩⟩
    · have hk_air : smm3dwBoxKindAt dx' 32 = .air := smm3dwBoxKindAt_air_of_mem (by
        simp only [smm3dwBoxOffsets_eq, List.mem_append, smm3dwDecOffsets_eq, List.mem_map,
          List.mem_range]
        left; right; right; exact ⟨dx' - 51, by omega, by ext <;> simp; omega⟩)
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
        hst hsy dx' 32 h1 h2 h3 h4 hpx' hpy' (by rw [hk_air]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hon', hshT',
          hshCh', hcg', hdy'_eq, by rw [hdx'_eq]; omega, by rw [hdx'_eq]; omega⟩))))⟩⟩
  · have hbot : inBoxOpenInterior b (s'.px, s'.py) = false := by
      cases h : inBoxOpenInterior b (s'.px, s'.py) <;> [rfl; exact absurd h ho']
    rw [inBoxOpenInterior_eq_false] at hbot
    rw [smmAdj_eq_true, hsx, hsy, hdy32] at hadj
    have hpt' : (s'.px, s'.py) = smmPtCoord (b.portPt .decNZOut) := by
      simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmBoxOrigin_eq, smmScale_eq] at hbot hadj ⊢
      ext <;> omega
    exact smm3dw_inside_exit_case hb hqlen hcnt hg_boxes hreach hst .decNZOut hv hpt' hon hshT
      hshCh hcg

private theorem smm3dwSound_inside_dec_dead
    {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ} {s s' : Smm3dwState}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    (hin : inBoxOpenInterior b (s.px, s.py) = true)
    (hon : s.onState = true) (hshT : s.snowballTimer = 0)
    (hshCh : s.pipeChamber = []) (hcg : s.clearSnowball = none)
    (hpos :
      (s.py - (smmBoxOrigin b).2 = 48 ∧ 44 ≤ s.px - (smmBoxOrigin b).1 ∧
        s.px - (smmBoxOrigin b).1 ≤ 46) ∨
      (s.px - (smmBoxOrigin b).1 = 46 ∧ 32 ≤ s.py - (smmBoxOrigin b).2 ∧
        s.py - (smmBoxOrigin b).2 ≤ 47) ∨
      (s.px - (smmBoxOrigin b).1 = 47 ∧ s.py - (smmBoxOrigin b).2 = 32))
    (hqlen : qs.length = (compileToPlanar prob).boxes.length)
    (hcnt : ∀ k, ∀ hk : k < (compileToPlanar prob).boxes.length,
      s.koopas.count (smm3dwCtrPos (compileToPlanar prob).boxes[k]) = qs[k]?.getD 0)
    (hg_boxes : ∀ g ∈ s.koopas, ∃ b ∈ (compileToPlanar prob).boxes, g = smm3dwCtrPos b)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
      ((compileToPlanar prob).toReachProblem.system.initConfig
        (compileToPlanar prob).toReachProblem.start) ⟨qs, v⟩)
    (hst : smm3dwStepBool (compileToSmm3dw prob) s s' = true) :
    Smm3dwSoundInv prob s' := by
  let lvl := compileToSmm3dw prob
  obtain ⟨hadj, _, _, hsol, hns, hsemi, how1, how2, hng, hspks, hres⟩ :=
    smm3dwStepBool_unpack hst
  obtain ⟨dx, dy, hdx1, hdx2, hdy1, hdy2, hsx, hsy, hdx_eq, hdy_eq⟩ := inBoxOpenInterior_coords hin
  rw [hdx_eq, hdy_eq] at hpos
  have hdx_ge44 : 44 ≤ dx := by rcases hpos with h | h | h <;> omega
  have hdx_le47 : dx ≤ 47 := by rcases hpos with h | h | h <;> omega
  have hdy_ge32 : 32 ≤ dy := by rcases hpos with h | h | h <;> omega
  have hdy_le48 : dy ≤ 48 := by rcases hpos with h | h | h <;> omega
  obtain ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx'_eq, hdy'_eq, hadj', ho'⟩ :=
    inBoxOpenInterior_step_of_adj hsx hsy hadj hdx1 hdx2 hdy1 hdy2
      ⟨by omega, by omega, by omega, by omega⟩
  have hng_s' : smm3dwTileAt lvl (s'.px, s'.py) ≠ .ground := fun h => by
    rw [h, smm3dwTileSolid_eq] at hsol; cases hsol
  have hkng : smm3dwBoxKindAt dx' dy' ≠ .ground := by
    rw [← smm3dwTileAt_box_eq hb h1 h2 h3 h4, ← hpx', ← hpy']; exact hng_s'
  have hge43 : 43 ≤ dx' := by rcases hadj' with ha | ha | ha | ha <;> omega
  have hle48 : dx' ≤ 48 := by rcases hadj' with ha | ha | ha | ha <;> omega
  have hm := mem_smm3dwDecOffsets_cases (smm3dwDecOffsets_of_ge43 hge43 hkng)
  rcases hm with h | h | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
      ⟨rfl, ha1, ha2, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | h | h | h | h | h
  · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
  · exfalso; rcases hadj' with ha | ha | ha | ha <;> omega
  · exfalso; rw [hpx', hpy', smm3dwTileAt_box_eq hb h1 h2 h3 h4] at how2
    have hk49 : smm3dwBoxKindAt 44 49 = .clearPipe .up :=
      smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    rw [hk49] at how2; simp only [smm3dwPipeOk_eq, oneWayAllows_eq] at how2
    rw [decide_eq_true_eq] at how2; omega
  · exfalso
    have h45 : dx = 45 ∧ dy = 48 := by
      rcases hpos with h1p | h1p | h1p <;> rcases hadj' with ha | ha | ha | ha <;> omega
    have hk45 : smm3dwBoxKindAt 45 48 = .clearPipe .right :=
      smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    have hcur : smm3dwTileAt lvl (s.px, s.py) = .clearPipe .right := by
      dsimp [lvl]
      rw [hsx, hsy, h45.1, h45.2,
        smm3dwTileAt_box_eq hb (by omega) (by omega) (by omega) (by omega), hk45]
    rw [hcur] at how1; simp only [smm3dwPipeOk_eq, oneWayAllows_eq] at how1
    rw [decide_eq_true_eq] at how1; omega
  · exfalso; rw [hpx', hpy', smm3dwTileAt_box_eq hb h1 h2 h3 h4] at hsol
    have hk47 : smm3dwBoxKindAt 44 47 = .pBlock false :=
      smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    rw [hk47] at hsol; simp [smm3dwTileSolid_eq] at hsol
  · have h44 : dx = 44 ∧ dy = 48 := by
      by_contra hne
      have h46 : dx = 46 ∧ dy = 48 := by
        rcases hpos with h1p | h1p | h1p <;> rcases hadj' with ha | ha | ha | ha <;> omega
      rw [hpx', hpy', smm3dwTileAt_box_eq hb h1 h2 h3 h4] at how2
      have hk45 : smm3dwBoxKindAt 45 48 = .clearPipe .right :=
        smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
      rw [hk45] at how2; simp only [smm3dwPipeOk_eq, oneWayAllows_eq] at how2
      rw [decide_eq_true_eq] at how2; omega
    have hk45 : smm3dwBoxKindAt 45 48 = .clearPipe .right :=
      smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
      hst hsy 45 48 h1 h2 h3 h4 hpx' hpy' (by rw [hk45]; intro h; cases h)
      hon hshT hshCh hcg (by left; omega)
    refine ⟨qs, v, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
      hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hon', hshT',
        hshCh', hcg', Or.inl ⟨hdy'_eq, by rw [hdx'_eq]; omega, by rw [hdx'_eq]; omega⟩⟩)))))⟩⟩
  · have hk_air : smm3dwBoxKindAt 46 dy' = .air := smm3dwBoxKindAt_air_of_mem (by
      simp only [smm3dwBoxOffsets_eq, List.mem_append, smm3dwDecOffsets_eq, List.mem_map,
        List.mem_range]
      left; right; left; left; right; exact ⟨dy' - 32, by omega, by ext <;> simp; omega⟩)
    obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
      hst hsy 46 dy' h1 h2 h3 h4 hpx' hpy' (by rw [hk_air]; intro h; cases h)
      hon hshT hshCh hcg (by left; omega)
    refine ⟨qs, v, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
      hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hon', hshT',
        hshCh', hcg',
        if hy48 : dy' = 48 then Or.inl ⟨by rw [hdy'_eq]; omega, by rw [hdx'_eq]; omega,
          by rw [hdx'_eq]⟩
        else Or.inr (Or.inl ⟨hdx'_eq, by rw [hdy'_eq]; omega,
          by rw [hdy'_eq]; omega⟩)⟩)))))⟩⟩
  · have hk47 : smm3dwBoxKindAt 47 32 = .air :=
      smm3dwBoxKindAt_air_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
      hst hsy 47 32 h1 h2 h3 h4 hpx' hpy' (by rw [hk47]; intro h; cases h)
      hon hshT hshCh hcg (by left; omega)
    refine ⟨qs, v, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
      hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hon', hshT',
        hshCh', hcg', Or.inr (Or.inr ⟨hdx'_eq, hdy'_eq⟩)⟩)))))⟩⟩
  · exfalso
    have hk33 : smm3dwBoxKindAt 48 33 = .air :=
      smm3dwBoxKindAt_air_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    have hk34 : smm3dwBoxKindAt 48 34 = .spikeEnemy :=
      smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwDecOffsets_eq])
    have h33 : smm3dwTileAt lvl (s'.px, s'.py + 1) = .air := by
      rw [hpx', hpy', show (smmBoxOrigin b).2 + 32 + 1 = (smmBoxOrigin b).2 + 33 from rfl,
        smm3dwTileAt_box_eq hb (by omega) (by omega) (by omega) (by omega), hk33]
    have h34 : smm3dwTileAt lvl (s'.px, s'.py + 2) = .spikeEnemy := by
      rw [hpx', hpy', show (smmBoxOrigin b).2 + 32 + 2 = (smmBoxOrigin b).2 + 34 from rfl,
        smm3dwTileAt_box_eq hb (by omega) (by omega) (by omega) (by omega), hk34]
    have hbad := hspks (Or.inr ⟨h33, h34⟩); rw [hcg] at hbad; cases hbad
  all_goals (exfalso; rcases hadj' with ha | ha | ha | ha <;> omega)

private theorem smm3dwSound_inside_pz_pre
    {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ} {s s' : Smm3dwState}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    (hin : inBoxOpenInterior b (s.px, s.py) = true)
    (hv : v = (compileToPlanar prob).ptId (b.portPt .pzIn))
    (hon : s.onState = true) (hshT : s.snowballTimer = 0)
    (hshCh : s.pipeChamber = []) (hcg : s.clearSnowball = none)
    (hdx32 : s.px - (smmBoxOrigin b).1 = 32)
    (hdy_l : 40 ≤ s.py - (smmBoxOrigin b).2)
    (hdy_r : s.py - (smmBoxOrigin b).2 ≤ 79)
    (hctr40 : s.py - (smmBoxOrigin b).2 = 40 → smm3dwCtrPos b ∉ s.koopas)
    (hqlen : qs.length = (compileToPlanar prob).boxes.length)
    (hcnt : ∀ k, ∀ hk : k < (compileToPlanar prob).boxes.length,
      s.koopas.count (smm3dwCtrPos (compileToPlanar prob).boxes[k]) = qs[k]?.getD 0)
    (hg_boxes : ∀ g ∈ s.koopas, ∃ b ∈ (compileToPlanar prob).boxes, g = smm3dwCtrPos b)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
      ((compileToPlanar prob).toReachProblem.system.initConfig
        (compileToPlanar prob).toReachProblem.start) ⟨qs, v⟩)
    (hst : smm3dwStepBool (compileToSmm3dw prob) s s' = true) :
    Smm3dwSoundInv prob s' := by
  let L := compileToPlanar prob
  let lvl := compileToSmm3dw prob
  obtain ⟨hadj, _, _, hsol, hns, hsemi, how1, how2, hng, hspks, hres⟩ :=
    smm3dwStepBool_unpack hst
  obtain ⟨dx, dy, hdx1, hdx2, hdy1, hdy2, hsx, hsy, hdx_eq, hdy_eq⟩ := inBoxOpenInterior_coords hin
  rw [hdx_eq] at hdx32; subst hdx32; rw [hdy_eq] at hdy_l hdy_r hctr40
  have hng_s' : smm3dwTileAt lvl (s'.px, s'.py) ≠ .ground := fun h => by
    rw [h, smm3dwTileSolid_eq] at hsol; cases hsol
  by_cases ho' : inBoxOpenInterior b (s'.px, s'.py) = true
  · obtain ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx'_eq, hdy'_eq⟩ := inBoxOpenInterior_coords ho'
    have hadj' : (32 + 1 = dx' ∧ dy = dy') ∨ (dx' + 1 = 32 ∧ dy = dy') ∨
        (32 = dx' ∧ dy + 1 = dy') ∨ (32 = dx' ∧ dy' + 1 = dy) := by
      rw [smmAdj_eq_true, hsx, hsy, hpx', hpy'] at hadj; omega
    have hkng : smm3dwBoxKindAt dx' dy' ≠ .ground := by
      rw [← smm3dwTileAt_box_eq hb h1 h2 h3 h4, ← hpx', ← hpy']; exact hng_s'
    have hdx'_band : 31 ≤ dx' ∧ dx' ≤ 33 := by rcases hadj' with ha | ha | ha | ha <;> omega
    have hdy'_ge39 : 39 ≤ dy' := by rcases hadj' with ha | ha | ha | ha <;> omega
    have hm := mem_smm3dwPzOffsets_cases
      (smm3dwPzOffsets_of_band hdx'_band.1 hdx'_band.2 hkng)
    rcases hm with ⟨rfl, ha1, ha2, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | h
    · have hk_air : smm3dwBoxKindAt 32 dy' = .air := smm3dwBoxKindAt_air_of_mem (by
        simp only [smm3dwBoxOffsets_eq, List.mem_append, smm3dwPzOffsets_eq, List.mem_map,
          List.mem_range]
        right; left; left; exact ⟨dy' - 42, by omega, by ext <;> simp; omega⟩)
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
        hst hsy 32 dy' h1 h2 h3 h4 hpx' hpy' (by rw [hk_air]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv,
          hon', hshT', hshCh', hcg', hdx'_eq, by rw [hdy'_eq]; omega, by rw [hdy'_eq]; omega,
          fun hbad => by rw [hdy'_eq] at hbad; omega⟩))))))⟩⟩
    · by_cases hdy40 : dy = 40
      · exfalso
        have hk41 : smm3dwBoxKindAt 32 41 = .cloudBlock :=
          smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwPzOffsets_eq])
        have htk41 : smm3dwTileAt lvl (s'.px, s'.py) = .cloudBlock := by
          rw [hpx', hpy', smm3dwTileAt_box_eq hb h1 h2 h3 h4, hk41]
        have hbad := hsemi htk41; rw [hpy', hsy, hdy40] at hbad; exact hbad rfl
      · have hk41 : smm3dwBoxKindAt 32 41 = .cloudBlock :=
          smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwPzOffsets_eq])
        obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
          hst hsy 32 41 h1 h2 h3 h4 hpx' hpy' (by rw [hk41]; intro h; cases h)
          hon hshT hshCh hcg (by left; omega)
        refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
          hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv,
            hon', hshT', hshCh', hcg', hdx'_eq, by rw [hdy'_eq]; omega, by rw [hdy'_eq]; omega,
            fun hbad => by rw [hdy'_eq] at hbad; omega⟩))))))⟩⟩
    · have hnc : smm3dwCtrPos b ∉ s.koopas := by
        simpa [hpx', hpy', smmBoxOrigin_eq, smm3dwCtrPos_eq] using hng
      have hk40 : smm3dwBoxKindAt 32 40 = .air :=
        smm3dwBoxKindAt_air_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwPzOffsets_eq])
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
        hst hsy 32 40 h1 h2 h3 h4 hpx' hpy' (by rw [hk40]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv,
          hon', hshT', hshCh', hcg', hdx'_eq, by rw [hdy'_eq], by rw [hdy'_eq]; omega,
          fun _ => hgs' ▸ hnc⟩))))))⟩⟩
    · have hdy40 : dy = 40 := by rcases hadj' with ha | ha | ha | ha <;> omega
      have hnc : smm3dwCtrPos b ∉ s.koopas := hctr40 hdy40
      have hk39 : smm3dwBoxKindAt 32 39 = .clearPipe .up :=
        smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwPzOffsets_eq])
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
        hst hsy 32 39 h1 h2 h3 h4 hpx' hpy' (by rw [hk39]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      obtain ⟨k, hk, hbk⟩ := List.mem_iff_getElem.1 hb
      have hkqs : k < qs.length := hqlen.symm ▸ hk
      have hcnt0 : qs[k]?.getD 0 = 0 := by
        rw [← hcnt k hk, hbk, List.count_eq_zero]; exact hnc
      have hqs_k : qs[k]? = some 0 := by
        rw [List.getElem?_eq_getElem hkqs] at hcnt0 ⊢; simpa using hcnt0
      have hg_k : L.toReachProblem.system.gadgets[k]? =
          some ⟨b.init, fun loc => L.ptId (b.portPt loc)⟩ := by
        simp only [L, PlanarLayout.toReachProblem_eq]
        rw [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, hbk]
      have hset : qs.set k 0 = qs := by
        refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
        by_cases hjk : j = k
        · subst hjk
          rw [List.getElem_set_self (by simpa using hj1)]
          have hqs_k' := hqs_k
          rw [List.getElem?_eq_getElem hj2, Option.some.injEq] at hqs_k'
          exact hqs_k'.symm
        · exact List.getElem_set_ne (Ne.symm hjk) hj1
      have hstep_sys : SystemStep incDecNZPZ L.toReachProblem.system
          ⟨qs, L.ptId (b.portPt .pzIn)⟩ ⟨qs, L.ptId (b.portPt .pzOut)⟩ := by
        have hs' := SystemStep.gadget hg_k hqs_k incDecNZPZ.pz
        rw [hset] at hs'; exact hs'
      refine ⟨qs, L.ptId (b.portPt .pzOut), hqlen, hgs' ▸ hg_boxes,
        fun j hj => by rw [hgs']; exact hcnt j hj,
        Relation.ReflTransGen.tail hreach (hv ▸ hstep_sys), Or.inr ⟨b, hb, ho', ?_⟩⟩
      right; right; right; right; right; right; right
      exact ⟨rfl, hon', hshT', hshCh', hcg', hdx'_eq, by rw [hdy'_eq]; omega,
        by rw [hdy'_eq]⟩
    · exfalso; omega
  · have hbot : inBoxOpenInterior b (s'.px, s'.py) = false := by
      cases h : inBoxOpenInterior b (s'.px, s'.py) <;> [rfl; exact absurd h ho']
    rw [inBoxOpenInterior_eq_false] at hbot
    rw [smmAdj_eq_true, hsx, hsy] at hadj
    have hpt' : (s'.px, s'.py) = smmPtCoord (b.portPt .pzIn) := by
      simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmBoxOrigin_eq, smmScale_eq] at hbot hadj ⊢
      ext <;> omega
    exact smm3dw_inside_exit_case hb hqlen hcnt hg_boxes hreach hst .pzIn hv hpt' hon hshT
      hshCh hcg

private theorem smm3dwSound_inside_pz_post
    {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ} {s s' : Smm3dwState}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    (hin : inBoxOpenInterior b (s.px, s.py) = true)
    (hv : v = (compileToPlanar prob).ptId (b.portPt .pzOut))
    (hon : s.onState = true) (hshT : s.snowballTimer = 0)
    (hshCh : s.pipeChamber = []) (hcg : s.clearSnowball = none)
    (hdx32 : s.px - (smmBoxOrigin b).1 = 32)
    (hdy_l : 1 ≤ s.py - (smmBoxOrigin b).2)
    (hdy_r : s.py - (smmBoxOrigin b).2 ≤ 39)
    (hqlen : qs.length = (compileToPlanar prob).boxes.length)
    (hcnt : ∀ k, ∀ hk : k < (compileToPlanar prob).boxes.length,
      s.koopas.count (smm3dwCtrPos (compileToPlanar prob).boxes[k]) = qs[k]?.getD 0)
    (hg_boxes : ∀ g ∈ s.koopas, ∃ b ∈ (compileToPlanar prob).boxes, g = smm3dwCtrPos b)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
      ((compileToPlanar prob).toReachProblem.system.initConfig
        (compileToPlanar prob).toReachProblem.start) ⟨qs, v⟩)
    (hst : smm3dwStepBool (compileToSmm3dw prob) s s' = true) :
    Smm3dwSoundInv prob s' := by
  let lvl := compileToSmm3dw prob
  obtain ⟨hadj, _, _, hsol, hns, hsemi, how1, how2, hng, hspks, hres⟩ :=
    smm3dwStepBool_unpack hst
  obtain ⟨dx, dy, hdx1, hdx2, hdy1, hdy2, hsx, hsy, hdx_eq, hdy_eq⟩ := inBoxOpenInterior_coords hin
  rw [hdx_eq] at hdx32; subst hdx32; rw [hdy_eq] at hdy_l hdy_r
  have hng_s' : smm3dwTileAt lvl (s'.px, s'.py) ≠ .ground := fun h => by
    rw [h, smm3dwTileSolid_eq] at hsol; cases hsol
  by_cases ho' : inBoxOpenInterior b (s'.px, s'.py) = true
  · obtain ⟨dx', dy', h1, h2, h3, h4, hpx', hpy', hdx'_eq, hdy'_eq⟩ := inBoxOpenInterior_coords ho'
    have hadj' : (32 + 1 = dx' ∧ dy = dy') ∨ (dx' + 1 = 32 ∧ dy = dy') ∨
        (32 = dx' ∧ dy + 1 = dy') ∨ (32 = dx' ∧ dy' + 1 = dy) := by
      rw [smmAdj_eq_true, hsx, hsy, hpx', hpy'] at hadj; omega
    have hkng : smm3dwBoxKindAt dx' dy' ≠ .ground := by
      rw [← smm3dwTileAt_box_eq hb h1 h2 h3 h4, ← hpx', ← hpy']; exact hng_s'
    have hdx'_band : 31 ≤ dx' ∧ dx' ≤ 33 := by rcases hadj' with ha | ha | ha | ha <;> omega
    have hdy'_le40 : dy' ≤ 40 := by rcases hadj' with ha | ha | ha | ha <;> omega
    have hm := mem_smm3dwPzOffsets_cases
      (smm3dwPzOffsets_of_band hdx'_band.1 hdx'_band.2 hkng)
    rcases hm with ⟨rfl, ha1, ha2, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
        ⟨rfl, ha1, ha2, _⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso
      have hk39 : smm3dwBoxKindAt 32 39 = .clearPipe .up :=
        smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwPzOffsets_eq])
      have hcur : smm3dwTileAt lvl (s.px, s.py) = .clearPipe .up := by
        rw [hsx, hsy, smm3dwTileAt_box_eq hb (by omega) (by omega) hdy1 hdy2]
        have h39 : dy = 39 := by rcases hadj' with ha | ha | ha | ha <;> omega
        rw [h39, hk39]
      rw [hcur] at how1; simp only [smm3dwPipeOk_eq, oneWayAllows_eq] at how1
      rw [decide_eq_true_eq] at how1; omega
    · by_cases hdy38 : dy = 38
      · exfalso
        rw [hpx', hpy', smm3dwTileAt_box_eq hb h1 h2 h3 h4] at how2
        have hk39 : smm3dwBoxKindAt 32 39 = .clearPipe .up :=
          smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwPzOffsets_eq])
        rw [hk39] at how2; simp only [smm3dwPipeOk_eq, oneWayAllows_eq] at how2
        rw [decide_eq_true_eq] at how2; omega
      · have hk39 : smm3dwBoxKindAt 32 39 = .clearPipe .up :=
          smm3dwBoxKindAt_of_mem (by simp [smm3dwBoxOffsets_eq, smm3dwPzOffsets_eq])
        obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
          hst hsy 32 39 h1 h2 h3 h4 hpx' hpy' (by rw [hk39]; intro h; cases h)
          hon hshT hshCh hcg (by left; omega)
        refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
          hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv,
            hon', hshT', hshCh', hcg', hdx'_eq, by rw [hdy'_eq]; omega,
            by rw [hdy'_eq]⟩))))))⟩⟩
    · have hk_air : smm3dwBoxKindAt 32 dy' = .air := smm3dwBoxKindAt_air_of_mem (by
        simp only [smm3dwBoxOffsets_eq, List.mem_append, smm3dwPzOffsets_eq, List.mem_map,
          List.mem_range]
        right; right; exact ⟨dy' - 1, by omega, by ext <;> simp; omega⟩)
      obtain ⟨hgs', hon', hshT', hshCh', hcg'⟩ := smm3dw_inside_plain hb
        hst hsy 32 dy' h1 h2 h3 h4 hpx' hpy' (by rw [hk_air]; intro h; cases h)
        hon hshT hshCh hcg (by left; omega)
      refine ⟨qs, _, hqlen, hgs' ▸ hg_boxes, fun k hk => by rw [hgs']; exact hcnt k hk,
        hreach, Or.inr ⟨b, hb, ho', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hv,
          hon', hshT', hshCh', hcg', hdx'_eq, by rw [hdy'_eq]; omega,
          by rw [hdy'_eq]; omega⟩))))))⟩⟩
  · have hbot : inBoxOpenInterior b (s'.px, s'.py) = false := by
      cases h : inBoxOpenInterior b (s'.px, s'.py) <;> [rfl; exact absurd h ho']
    rw [inBoxOpenInterior_eq_false] at hbot
    rw [smmAdj_eq_true, hsx, hsy] at hadj
    have hpt' : (s'.px, s'.py) = smmPtCoord (b.portPt .pzOut) := by
      simp only [PlanarBox.portPt_eq, smmPtCoord_eq, smmBoxOrigin_eq, smmScale_eq] at hbot hadj ⊢
      ext <;> omega
    exact smm3dw_inside_exit_case hb hqlen hcnt hg_boxes hreach hst .pzOut hv hpt' hon hshT
      hshCh hcg

private theorem smm3dwSound_inside_step
    {prob : ReachProblem ℕ IncDecNZPZLoc} {qs : List ℕ} {v : ℕ} {s s' : Smm3dwState}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes)
    (hin : inBoxOpenInterior b (s.px, s.py) = true)
    (hst_b : Smm3dwBoxState prob v s b)
    (hqlen : qs.length = (compileToPlanar prob).boxes.length)
    (hcnt : ∀ k, ∀ hk : k < (compileToPlanar prob).boxes.length,
      s.koopas.count (smm3dwCtrPos (compileToPlanar prob).boxes[k]) = qs[k]?.getD 0)
    (hg_boxes : ∀ g ∈ s.koopas, ∃ b ∈ (compileToPlanar prob).boxes, g = smm3dwCtrPos b)
    (hreach : SysReaches incDecNZPZ (compileToPlanar prob).toReachProblem.system
      ((compileToPlanar prob).toReachProblem.system.initConfig
        (compileToPlanar prob).toReachProblem.start) ⟨qs, v⟩)
    (hst : smm3dwStepBool (compileToSmm3dw prob) s s' = true) :
    Smm3dwSoundInv prob s' := by
  rcases hst_b with ⟨hv, hcg, (⟨hdy, hdx1, hdx2, hon, hshT, hshCh⟩ | hpos)⟩ |
      ⟨hv, hon, hshT, hshCh, hcg, hpos⟩ | ⟨hv, hon, hshT, hshCh, hcg, hpos⟩ |
      ⟨hv, hon, hshT, hshCh, hcg, hpos⟩ | ⟨hv, hon, hshT, hshCh, hcg, hdy, hdx1, hdx2⟩ |
      ⟨hon, hshT, hshCh, hcg, hpos⟩ | ⟨hv, hon, hshT, hshCh, hcg, hdx, hdy1, hdy2, hctr⟩ |
      ⟨hv, hon, hshT, hshCh, hcg, hdx, hdy1, hdy2⟩
  · exact smm3dwSound_inside_inc_pre_t0 hb hin hv hcg hdy hdx1 hdx2 hon hshT hshCh hqlen
      hcnt hg_boxes hreach hst
  · exact smm3dwSound_inside_inc_pre_pos hb hin hv hcg hpos hqlen hcnt hg_boxes hreach hst
  · exact smm3dwSound_inside_inc_post hb hin hv hon hshT hshCh hcg hpos hqlen hcnt hg_boxes
      hreach hst
  · exact smm3dwSound_inside_dec_pre hb hin hv hon hshT hshCh hcg hpos hqlen hcnt hg_boxes
      hreach hst
  · exact smm3dwSound_inside_dec_mid hb hin hv hon hshT hshCh hcg hpos hqlen hcnt hg_boxes
      hreach hst
  · exact smm3dwSound_inside_dec_post hb hin hv hon hshT hshCh hcg hdy hdx1 hdx2 hqlen hcnt
      hg_boxes hreach hst
  · exact smm3dwSound_inside_dec_dead hb hin hon hshT hshCh hcg hpos hqlen hcnt hg_boxes
      hreach hst
  · exact smm3dwSound_inside_pz_pre hb hin hv hon hshT hshCh hcg hdx hdy1 hdy2 hctr hqlen
      hcnt hg_boxes hreach hst
  · exact smm3dwSound_inside_pz_post hb hin hv hon hshT hshCh hcg hdx hdy1 hdy2 hqlen hcnt
      hg_boxes hreach hst

private theorem smm3dwSoundInv_step
    {prob : ReachProblem ℕ IncDecNZPZLoc} {s s' : Smm3dwState}
    (hinv : Smm3dwSoundInv prob s)
    (hst : smm3dwStepBool (compileToSmm3dw prob) s s' = true) :
    Smm3dwSoundInv prob s' := by
  rcases hinv with ⟨qs, v, hqlen, hg_boxes, hcnt, hreach, (⟨hout, hws, hon, hshT, hshCh, hcg⟩ |
      ⟨b, hb, hin, hbox⟩)⟩
  · exact smm3dwSound_outside_step hqlen hcnt hg_boxes hreach hout hws hon hshT hshCh hcg hst
  · exact smm3dwSound_inside_step hb hin hbox hqlen hcnt hg_boxes hreach hst

theorem smm3dwSoundInv_trace
    {prob : ReachProblem ℕ IncDecNZPZLoc} (tr : List Smm3dwState) (s : Smm3dwState)
    (hinv : Smm3dwSoundInv prob s)
    (hv : validSmm3dwTrace (compileToSmm3dw prob) s tr = true) :
    Smm3dwSoundInv prob (tr.getLastD s) := by
  induction tr generalizing s with
  | nil => exact hinv
  | cons a rest ih =>
    simp only [validSmm3dwTrace_cons, Bool.and_eq_true] at hv
    have ha := smm3dwSoundInv_step hinv hv.1
    have hlast : (a :: rest).getLastD s = rest.getLastD a := by cases rest <;> rfl
    rw [hlast]
    exact ih a ha hv.2

/-- Backward correctness (soundness) of `compileToSmm3dw`: any valid SMM2 3D World
goal-reaching trace yields a valid solution to `(compileToPlanar prob).toReachProblem`. -/
theorem compileToSmm3dw_sound
    (prob : ReachProblem ℕ IncDecNZPZLoc) :
    Smm3dwReachable (compileToSmm3dw prob) →
    PlanarIncDecNZPZReach (compileToPlanar prob) := by
  rintro ⟨tr, hv, hx, hy⟩
  let L := compileToPlanar prob
  have hinv := smm3dwSoundInv_trace (prob := prob) tr
    (smm3dwInitState (compileToSmm3dw prob))
    (smm3dwSoundInv_init prob) hv
  rcases hinv with ⟨qs, v, _, _, _, hreach, hloc⟩
  simp only [compileToSmm3dw_eq] at hx hy
  have hpt : ((tr.getLastD (smm3dwInitState (compileToSmm3dw prob))).px,
      (tr.getLastD (smm3dwInitState (compileToSmm3dw prob))).py) =
      smmPtCoord L.goalPt := Prod.ext hx hy
  rcases hloc with ⟨_, hws, _, _, _, _⟩ | ⟨b, hb, hin, _⟩
  · have hgoal := wireLocSound_goal (qs := qs) (hpt ▸ hws)
    exact ⟨compileToPlanar_isValid prob, qs, Relation.ReflTransGen.trans hreach hgoal⟩
  · exfalso
    have hvL := compileToPlanar_isValid prob
    simp only [PlanarLayout.isValid_eq] at hvL
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hvL
    have hnb := hvL.2 b hb
    rw [hpt, inBoxOpenInterior_eq, decide_eq_true_eq] at hin
    simp only [L, smmPtCoord_eq, smmScale_eq] at hin
    simp only [PlanarBox.containsBlocked_eq, PlanarBox.portPt_eq] at hnb
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
      decide_eq_true_eq, Prod.ext_iff] at hnb
    rcases hnb with h | h | h | h | h | h | h <;> omega

/-- **Theorem 4.3 (`arXiv:2405.10546`):**
Reachability in *Super Mario Maker 2* in the *Super Mario 3D World* style (`Smm3dwReachable`) is
RE-complete. -/
theorem smm3dwReachable_reComplete : REComplete Smm3dwReachable :=
  REComplete.of_reducible
    incDecNZPZReach_reComplete
    ⟨compileToSmm3dw, primrec_compileToSmm3dw.to_comp, fun prob =>
      (compileToPlanar_iff prob).trans
        ⟨compileToSmm3dw_complete prob, compileToSmm3dw_sound prob⟩⟩
    smm3dwReachable_rePred

end Smm3dwSoundness

end Papers.arxiv_2405_10546
