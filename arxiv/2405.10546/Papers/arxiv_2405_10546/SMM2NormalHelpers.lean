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

public import Papers.arxiv_2405_10546.SMM2NormalCompiler
public import Papers.arxiv_2405_10546.SMM1Helpers

/-!
# Super Mario Maker 2 (Normal Styles) Helper Lemmas (Section 4.2)

Shared reachability, tile-lookup, and corridor-stepping helpers for SMM2 Normal completeness and
soundness.
-/

public section

namespace Papers.arxiv_2405_10546

section Smm2NormalHelpers

/-- Existence of a valid `Smm2NormalLevel` execution trace from `s₀` ending at `s₁`. -/
@[expose] def Smm2NormalReaches (lvl : Smm2NormalLevel)
    (s₀ s₁ : Smm2NormalState) : Prop :=
  ∃ tr : List Smm2NormalState,
    validSmm2NormalTrace lvl s₀ tr = true ∧ tr.getLastD s₀ = s₁

theorem smm2NormalReaches_refl (lvl : Smm2NormalLevel) (s : Smm2NormalState) :
    Smm2NormalReaches lvl s s :=
  ⟨[], rfl, rfl⟩

theorem smm2NormalReaches_step {lvl : Smm2NormalLevel} {s₀ s₁ : Smm2NormalState}
    (h : smm2NormalStepBool lvl s₀ s₁ = true) : Smm2NormalReaches lvl s₀ s₁ :=
  ⟨[s₁], by simp [validSmm2NormalTrace_cons, validSmm2NormalTrace_nil, h], rfl⟩

private theorem validSmm2NormalTrace_append (lvl : Smm2NormalLevel)
    (s₀ : Smm2NormalState) (tr₁ tr₂ : List Smm2NormalState)
    (h₁ : validSmm2NormalTrace lvl s₀ tr₁ = true)
    (h₂ : validSmm2NormalTrace lvl (tr₁.getLastD s₀) tr₂ = true) :
    validSmm2NormalTrace lvl s₀ (tr₁ ++ tr₂) = true ∧
      (tr₁ ++ tr₂).getLastD s₀ = tr₂.getLastD (tr₁.getLastD s₀) := by
  induction tr₁ generalizing s₀ with
  | nil => simpa using h₂
  | cons a rest ih =>
    rw [validSmm2NormalTrace_cons, Bool.and_eq_true] at h₁
    have hl_eq : (a :: rest).getLastD s₀ = rest.getLastD a := by cases rest <;> rfl
    rw [hl_eq] at h₂
    obtain ⟨hv, hl⟩ := ih a h₁.2 h₂
    have hlast_app : ((a :: rest) ++ tr₂).getLastD s₀ = (rest ++ tr₂).getLastD a := by
      rw [List.cons_append]; cases rest ++ tr₂ <;> rfl
    exact ⟨by simp [validSmm2NormalTrace_cons, h₁.1, hv], by rw [hlast_app, hl, hl_eq]⟩

theorem smm2NormalReaches_trans {lvl : Smm2NormalLevel} {s₀ s₁ s₂ : Smm2NormalState}
    (h₁ : Smm2NormalReaches lvl s₀ s₁) (h₂ : Smm2NormalReaches lvl s₁ s₂) :
    Smm2NormalReaches lvl s₀ s₂ := by
  rcases h₁ with ⟨tr₁, hv₁, hl₁⟩
  rcases h₂ with ⟨tr₂, hv₂, hl₂⟩
  subst hl₁
  obtain ⟨hv, hl⟩ := validSmm2NormalTrace_append lvl s₀ tr₁ tr₂ hv₁ hv₂
  exact ⟨tr₁ ++ tr₂, hv, by rw [hl, hl₂]⟩

theorem smm2NormalCtrPos_inj {b₁ b₂ : PlanarBox}
    (h : smm2NormalCtrPos b₁ = smm2NormalCtrPos b₂) :
    b₁.x = b₂.x ∧ b₁.y = b₂.y := by
  simp only [smm2NormalCtrPos_eq, smmScale_eq] at h
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  omega

theorem smm2NormalCtrPos_eq_box {prob : ReachProblem ℕ IncDecNZPZLoc}
    {b₁ b₂ : PlanarBox} (hb₁ : b₁ ∈ (compileToPlanar prob).boxes)
    (hb₂ : b₂ ∈ (compileToPlanar prob).boxes)
    (h : smm2NormalCtrPos b₁ = smm2NormalCtrPos b₂) : b₁ = b₂ := by
  by_contra hne
  have hd := compileToPlanar_box_disjoint hb₁ hb₂ hne
  rw [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd
  have hxy := smm2NormalCtrPos_inj h
  omega

theorem smm2NormalStepBool_of_cand {lvl : Smm2NormalLevel}
    {s s' : Smm2NormalState} {n : ℕ × ℕ}
    (hadj : smmAdj (s.px, s.py) n = true)
    (hbd : n.1 < lvl.width ∧ n.2 < lvl.height)
    (hsolid : smm2NormalTileSolid s.onState (smm2NormalTileAt lvl n) = false)
    (hns : smm2NormalTileAt lvl n ≠ .spike)
    (hsemi : (smm2NormalTileAt lvl n = .semisolid ∨
        smm2NormalTileAt lvl n = .trackPlatform) → n.2 ≠ s.py + 1)
    (how1 : smm2NormalOneWayOk (smm2NormalTileAt lvl (s.px, s.py)) s.px s.py n.1 n.2 = true)
    (how2 : smm2NormalOneWayOk (smm2NormalTileAt lvl n) s.px s.py n.1 n.2 = true)
    (hng : n ∉ s.goombas)
    (hspks : (smm2NormalTileAt lvl (n.1, n.2 + 1) = .spike ∨
        (smm2NormalTileAt lvl (n.1, n.2 + 1) = .air ∧
          smm2NormalTileAt lvl (n.1, n.2 + 2) = .spike)) →
      s.clownGoomba = some (n.1, n.2 + 1))
    (hstate :
      let decRes := smm2NormalStepDecFn lvl.decChambers s.goombas s.clownGoomba s.py n.1 n.2
      let incRes := smm2NormalStepIncFn lvl.incChambers (smm2NormalTileAt lvl n)
        s.onState s.shellTimer s.shellChamber decRes.1 n.1 n.2
      s'.px = n.1 ∧ s'.py = n.2 ∧ s'.goombas = incRes.2.2.2 ∧
      s'.onState = incRes.1 ∧ s'.shellTimer = incRes.2.1 ∧
      s'.shellChamber = incRes.2.2.1 ∧ s'.clownGoomba = decRes.2) :
    smm2NormalStepBool lvl s s' = true := by
  rw [smm2NormalStepBool_eq]
  rw [List.any_eq_true]
  have hmem : n ∈ [(s.px + 1, s.py), (s.px, s.py + 1), (s.px - 1, s.py), (s.px, s.py - 1)] := by
    rw [smmAdj_eq_true] at hadj
    simp only [List.mem_cons, Prod.ext_iff, List.not_mem_nil, or_false]
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; right; left; omega
    · right; left; omega
    · right; right; right; omega
  refine ⟨n, hmem, ?_⟩
  have hsemib : (!decide (smm2NormalTileAt lvl n = .semisolid ∨
        smm2NormalTileAt lvl n = .trackPlatform) ||
      decide (n.2 ≠ s.py + 1)) = true := by
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases h : smm2NormalTileAt lvl n = .semisolid ∨
        smm2NormalTileAt lvl n = .trackPlatform
    · exact Or.inr (hsemi h)
    · exact Or.inl h
  have hspksb : (!decide (smm2NormalTileAt lvl (n.1, n.2 + 1) = .spike ∨
      (smm2NormalTileAt lvl (n.1, n.2 + 1) = .air ∧
        smm2NormalTileAt lvl (n.1, n.2 + 2) = .spike)) ||
      decide (s.clownGoomba = some (n.1, n.2 + 1))) = true := by
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases h : smm2NormalTileAt lvl (n.1, n.2 + 1) = .spike ∨
        (smm2NormalTileAt lvl (n.1, n.2 + 1) = .air ∧
          smm2NormalTileAt lvl (n.1, n.2 + 2) = .spike)
    · exact Or.inr (hspks h)
    · exact Or.inl h
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  · exact hadj
  · exact decide_eq_true hbd
  · simp [hsolid]
  · exact decide_eq_true hns
  · exact hsemib
  · exact how1
  · exact how2
  · simp [hng]
  · exact hspksb
  · exact decide_eq_true hstate

theorem smm2NormalBoxOffsets_nonAir_inCore {e : ℕ × ℕ × Smm2NormalTileKind}
    (he : e ∈ smm2NormalBoxOffsets) (hne : e.2.2 ≠ .air) :
    24 ≤ e.1 ∧ e.1 ≤ 50 ∧ 32 ≤ e.2.1 ∧ e.2.1 ≤ 49 := by
  simp only [smm2NormalBoxOffsets_eq, List.mem_append] at he
  rcases he with (h | h) | h
  · simp only [smm2NormalIncOffsets_eq, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((⟨_, _, rfl⟩ | hlit) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
    · exact absurd rfl hne
    · rcases hlit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (first | exact absurd rfl hne | (dsimp only; omega))
    · exact absurd rfl hne
    · exact absurd rfl hne
  · simp only [smm2NormalDecOffsets_eq, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | h1) | ⟨_, _, rfl⟩) | h2) | ⟨_, _, rfl⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
    · rcases h1 with rfl | rfl | rfl | rfl
      all_goals (dsimp only; omega)
    · exact absurd rfl hne
    · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (first | exact absurd rfl hne | (dsimp only; omega))
    · exact absurd rfl hne
  · simp only [smm2NormalPzOffsets_eq, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((⟨_, _, rfl⟩ | h1) | ⟨_, _, rfl⟩)
    · exact absurd rfl hne
    · rcases h1 with rfl | rfl | rfl
      all_goals (first | exact absurd rfl hne | (dsimp only; omega))
    · exact absurd rfl hne

theorem smm2NormalTileAt_outside_air_or_ground {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (hout : ∀ b ∈ (compileToPlanar prob).boxes, inBoxOpenInterior b pt = false) :
    smm2NormalTileAt (compileToSmm2Normal style prob) pt = .air ∨
      smm2NormalTileAt (compileToSmm2Normal style prob) pt = .ground := by
  by_cases hg : smm2NormalTileAt (compileToSmm2Normal style prob) pt = .ground
  · exact Or.inr hg
  · left
    rcases smm2NormalTileAt_not_ground_cases hg with ⟨b, hb, e, he, hpt⟩ | hrest
    · exfalso
      have hopen := smm2NormalBoxTiles_inOpen (b := b)
        (t := ⟨(smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1, e.2.2⟩)
        (by simp only [smm2NormalBoxTiles_eq]; exact List.mem_map.2 ⟨e, he, rfl⟩)
      dsimp only at hopen
      rw [← (Prod.mk.inj hpt).1, ← (Prod.mk.inj hpt).2, hout b hb] at hopen
      cases hopen
    · rcases hrest with rfl | rfl | ⟨b, hb, loc, rfl⟩ | ⟨w, hw, hon⟩
      · exact @smm2NormalTileAt_air_terminal style prob ⟨_, _, .air⟩
          (by simp [smm2NormalTerminalTiles_eq, smmPtCoord_eq])
      · exact @smm2NormalTileAt_air_terminal style prob ⟨_, _, .air⟩
          (by simp [smm2NormalTerminalTiles_eq, smmPtCoord_eq])
      · refine @smm2NormalTileAt_air_terminal style prob ⟨_, _, .air⟩ ?_
        simp only [smm2NormalTerminalTiles_eq]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
          List.mem_map, or_assoc]
        right; right
        refine ⟨b, hb, b.portPt loc, ?_, rfl⟩
        cases loc <;> simp
      · have hv := compileToPlanar_isValid prob
        simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true] at hv
        have hvw := List.all_eq_true.1 hv.1.1.1.2 w hw
        cases hhd : w.head? with
        | none =>
          simp only [validWire_eq] at hvw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hvw
          cases w <;> simp at hvw hhd
        | some hd =>
          have hmem := onWireBool_mem_smmWirePath hvw hhd hon
          exact smm2NormalTileAt_air_wirePt hw (pt := pt) (by
            simp only [smm2NormalWireTiles_eq]; rw [hhd]; exact List.mem_map.2 ⟨pt, hmem, rfl⟩)

theorem smm2NormalTileAt_nonAir_nonGround_core {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (hneA : smm2NormalTileAt (compileToSmm2Normal style prob) pt ≠ .air)
    (hneG : smm2NormalTileAt (compileToSmm2Normal style prob) pt ≠ .ground) :
    ∃ b ∈ (compileToPlanar prob).boxes, ∃ e ∈ smm2NormalBoxOffsets,
      pt = ((smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1) ∧
      smm2NormalTileAt (compileToSmm2Normal style prob) pt = e.2.2 ∧
      24 ≤ e.1 ∧ e.1 ≤ 50 ∧ 32 ≤ e.2.1 ∧ e.2.1 ≤ 49 := by
  rcases smm2NormalTileAt_not_ground_cases hneG with ⟨b, hb, e, he, hpt⟩ | hrest
  · have htk := smm2NormalTileAt_box (style := style) hb he
    rw [← hpt] at htk
    have hcore := smm2NormalBoxOffsets_nonAir_inCore he (by rw [← htk]; exact hneA)
    exact ⟨b, hb, e, he, hpt, htk, hcore⟩
  · exfalso
    apply hneA
    rcases hrest with rfl | rfl | ⟨b, hb, loc, rfl⟩ | ⟨w, hw, hon⟩
    · exact @smm2NormalTileAt_air_terminal style prob ⟨_, _, .air⟩
        (by simp [smm2NormalTerminalTiles_eq, smmPtCoord_eq])
    · exact @smm2NormalTileAt_air_terminal style prob ⟨_, _, .air⟩
        (by simp [smm2NormalTerminalTiles_eq, smmPtCoord_eq])
    · refine @smm2NormalTileAt_air_terminal style prob ⟨_, _, .air⟩ ?_
      simp only [smm2NormalTerminalTiles_eq]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_map, or_assoc]
      right; right
      refine ⟨b, hb, b.portPt loc, ?_, rfl⟩
      cases loc <;> simp
    · have hv := compileToPlanar_isValid prob
      simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true] at hv
      have hvw := List.all_eq_true.1 hv.1.1.1.2 w hw
      cases hhd : w.head? with
      | none =>
        simp only [validWire_eq] at hvw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hvw
        cases w <;> simp at hvw hhd
      | some hd =>
        exact smm2NormalTileAt_air_wirePt hw (pt := pt) (by
          simp only [smm2NormalWireTiles_eq]; rw [hhd]
          exact List.mem_map.2 ⟨pt, onWireBool_mem_smmWirePath hvw hhd hon, rfl⟩)

theorem smm2NormalTileAt_below_safe_of_outside {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (hout : ∀ b ∈ (compileToPlanar prob).boxes, inBoxOpenInterior b pt = false) :
    (smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 1) = .air ∨
      smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 1) = .ground) ∧
    (smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 2) = .air ∨
      smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 2) = .ground) := by
  constructor <;>
  · by_contra hbad
    rw [not_or] at hbad
    obtain ⟨b, hb, e, _, hpt, _, hcore⟩ :=
      smm2NormalTileAt_nonAir_nonGround_core (style := style) hbad.1 hbad.2
    have hnb := hout b hb
    rw [inBoxOpenInterior_eq_false] at hnb
    have hpt1 := (Prod.mk.inj hpt).1
    have hpt2 := (Prod.mk.inj hpt).2
    simp only [smmBoxOrigin_eq, smmScale_eq] at hpt1 hpt2
    apply hnb
    omega

theorem smm2NormalTileAt_below_safe_of_air {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (h1 : smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 1) = .air ∨
      smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 1) = .ground)
    (h2 : smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 2) = .air ∨
      smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 2) = .ground) :
    let tkB := smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 1)
    let tkB2 := smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 2)
    ¬ (tkB = .spike ∨ (tkB = .air ∧ tkB2 = .spike)) := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

/-- Direct coordinate lookup helper for any offset inside `[1..79] × [1..79]`. -/
@[expose] def smm2NormalBoxKindAt (dx dy : ℕ) : Smm2NormalTileKind :=
  ((smm2NormalBoxOffsets.find? fun e => e.1 == dx && e.2.1 == dy).map (·.2.2)).getD .ground

/-- Unfolding equation for `smm2NormalBoxKindAt`. -/
theorem smm2NormalBoxKindAt_eq (dx dy : ℕ) :
    smm2NormalBoxKindAt dx dy =
      ((smm2NormalBoxOffsets.find? fun e => e.1 == dx && e.2.1 == dy).map
        (·.2.2)).getD .ground := rfl

theorem smm2NormalTileAt_box_eq {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) {dx dy : ℕ}
    (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79) :
    smm2NormalTileAt (compileToSmm2Normal style prob)
      ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = smm2NormalBoxKindAt dx dy := by
  dsimp [smm2NormalBoxKindAt]
  cases hf : smm2NormalBoxOffsets.find? fun e => e.1 == dx && e.2.1 == dy with
  | some e =>
    have he_mem := List.mem_of_find?_eq_some hf
    have he_pred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
    have htk := smm2NormalTileAt_box (style := style) hb he_mem
    simpa [he_pred.1, he_pred.2] using htk
  | none =>
    simp only [Option.map_none, Option.getD_none]
    by_contra hng
    have hopen : inBoxOpenInterior b ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) =
        true := by
      rw [inBoxOpenInterior_eq, decide_eq_true_eq]
      simp only [smmBoxOrigin_eq, smmScale_eq]; omega
    rcases smm2NormalTileAt_not_ground_cases hng with ⟨b', hb', e, he, hpt⟩ | hrest
    · have hopen' : inBoxOpenInterior b' ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) =
          true := by
        exact smm2NormalBoxTiles_inOpen (b := b') (t := ⟨(smmBoxOrigin b).1 + dx,
          (smmBoxOrigin b).2 + dy, e.2.2⟩) (by
          simp only [smm2NormalBoxTiles_eq]; exact List.mem_map.2 ⟨e, he, by
            simp only [Smm2NormalTile.mk.injEq, and_true]
            exact ⟨(Prod.mk.inj hpt).1.symm, (Prod.mk.inj hpt).2.symm⟩⟩)
      have hbeq : b = b' := by
        by_contra hne
        exact inBoxClosed_disjoint hb hb' hne
          (inBoxOpenInterior_implies_closed hopen) (inBoxOpenInterior_implies_closed hopen')
      subst hbeq
      have he1 : e.1 = dx := by have := (Prod.mk.inj hpt).1; omega
      have he2 : e.2.1 = dy := by have := (Prod.mk.inj hpt).2; omega
      have hbad := List.find?_eq_none.1 hf e he
      simp [he1, he2] at hbad
    · exfalso
      rcases hrest with hst | hgl | ⟨b', hb', loc, hloc⟩ | ⟨w, hw, hon⟩
      · have hno := (wireLocSound_init prob).1 b hb
        rw [← hst, hopen] at hno; cases hno
      · have hv := compileToPlanar_isValid prob
        simp only [PlanarLayout.isValid_eq] at hv
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hv
        have hnb := hv.2 b hb
        rw [inBoxOpenInterior_eq, decide_eq_true_eq] at hopen
        simp only [smmPtCoord_eq, smmScale_eq] at hgl hopen
        have hgl1 := (Prod.mk.inj hgl).1
        have hgl2 := (Prod.mk.inj hgl).2
        simp only [PlanarBox.containsBlocked_eq, PlanarBox.portPt_eq] at hnb
        simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
          decide_eq_true_eq, Prod.ext_iff] at hnb
        rcases hnb with h | h <;> omega
      · have hws := wireLocSound_of_port hb' loc (prob := prob)
        have hno := hws.1 b hb
        rw [← hloc, hopen] at hno; cases hno
      · have hno := validWire_no_boxOpenInterior hw hon b hb
        rw [hopen] at hno; cases hno

theorem smm2NormalTileAt_air_port {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) (loc : IncDecNZPZLoc) :
    smm2NormalTileAt (compileToSmm2Normal style prob) (smmPtCoord (b.portPt loc)) = .air := by
  refine @smm2NormalTileAt_air_terminal style prob ⟨_, _, .air⟩ ?_
  simp only [smm2NormalTerminalTiles_eq]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_map, or_assoc]
  right; right
  exact ⟨b, hb, b.portPt loc, by cases loc <;> simp, rfl⟩

theorem smm2NormalTileAt_box_lt_bounds {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) {dx dy : ℕ}
    (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79)
    (hne : smm2NormalBoxKindAt dx dy ≠ .ground) :
    (smmBoxOrigin b).1 + dx < (compileToSmm2Normal style prob).width ∧
    (smmBoxOrigin b).2 + dy < (compileToSmm2Normal style prob).height := by
  refine compileToSmm2Normal_tileAt_not_ground_bounds (style := style) (prob := prob)
    (pt := ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy)) ?_
  rw [smm2NormalTileAt_box_eq hb hdx1 hdx2 hdy1 hdy2]
  exact hne

theorem smm2NormalTileAt_port_lt_bounds {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) (loc : IncDecNZPZLoc) :
    (smmPtCoord (b.portPt loc)).1 < (compileToSmm2Normal style prob).width ∧
    (smmPtCoord (b.portPt loc)).2 < (compileToSmm2Normal style prob).height :=
  compileToSmm2Normal_tileAt_not_ground_bounds (style := style) (prob := prob)
    (pt := smmPtCoord (b.portPt loc))
    (by rw [smm2NormalTileAt_air_port hb loc]; intro h; cases h)

theorem smm2NormalBoxKindAt_of_mem {dx dy : ℕ} {tk : Smm2NormalTileKind}
    (hmem : (dx, dy, tk) ∈ smm2NormalBoxOffsets) :
    smm2NormalBoxKindAt dx dy = tk := by
  dsimp [smm2NormalBoxKindAt]
  have hf : (smm2NormalBoxOffsets.find? fun e => e.1 == dx && e.2.1 == dy) =
      some (dx, dy, tk) := by
    cases hf0 : smm2NormalBoxOffsets.find? fun e => e.1 == dx && e.2.1 == dy with
    | none =>
      have hbad := List.find?_eq_none.1 hf0 (dx, dy, tk) hmem
      simp at hbad
    | some e =>
      have he_mem := List.mem_of_find?_eq_some hf0
      have he_pred := List.find?_some hf0
      simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
      have hsame : e = (dx, dy, tk) := by
        have hi1 := List.idxOf_lt_length_of_mem hmem
        have hi2 := List.idxOf_lt_length_of_mem he_mem
        have heq : smm2NormalBoxOffsets.idxOf e =
            smm2NormalBoxOffsets.idxOf (dx, dy, tk) := by
          have h1 : (smm2NormalBoxOffsets.map fun t => (t.1,
            t.2.1))[smm2NormalBoxOffsets.idxOf e]? =
              some (dx, dy) := by
            rw [List.getElem?_map, List.getElem?_eq_getElem hi2, List.getElem_idxOf hi2]
            simp [he_pred.1, he_pred.2]
          have h2 :
              (smm2NormalBoxOffsets.map fun t =>
                (t.1, t.2.1))[smm2NormalBoxOffsets.idxOf (dx, dy, tk)]? =
              some (dx, dy) := by
            rw [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem_idxOf hi1]
            rfl
          have hidx := List.nodup_iff_getElem?_ne_getElem?.1 smm2NormalBoxOffsets_nodup
          by_contra hne
          rcases Nat.lt_trichotomy (smm2NormalBoxOffsets.idxOf e)
              (smm2NormalBoxOffsets.idxOf (dx, dy, tk)) with hlt | heq' | hlt
          · exact hidx _ _ hlt (by simp; omega) (h1.trans h2.symm)
          · exact hne heq'
          · exact hidx _ _ hlt (by simp; omega) (h2.trans h1.symm)
        calc e = smm2NormalBoxOffsets[smm2NormalBoxOffsets.idxOf e] :=
              (List.getElem_idxOf hi2).symm
          _ = smm2NormalBoxOffsets[smm2NormalBoxOffsets.idxOf (dx, dy, tk)] := by simp only [heq]
          _ = (dx, dy, tk) := List.getElem_idxOf hi1
      rw [hsame]
  rw [hf]; rfl

theorem smm2NormalBoxKindAt_air_of_mem {dx dy : ℕ}
    (hmem : (dx, dy, .air) ∈ smm2NormalBoxOffsets) :
    smm2NormalBoxKindAt dx dy = .air :=
  smm2NormalBoxKindAt_of_mem hmem

/-- Good resting invariant for completeness on `compileToSmm2Normal style prob`. -/
@[expose] def Smm2NormalGoodRest (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (v : ℕ)
    (s : Smm2NormalState) : Prop :=
  let L := compileToPlanar prob
  s.onState = true ∧
  s.shellTimer = 0 ∧
  s.shellChamber = [] ∧
  s.clownGoomba = none ∧
  (∀ g ∈ s.goombas, ∃ b ∈ L.boxes, g = smm2NormalCtrPos b) ∧
  (∀ k, ∀ hk : k < L.boxes.length,
    s.goombas.count (smm2NormalCtrPos L.boxes[k]) = qs[k]?.getD 0) ∧
  ∃ p ∈ L.points, L.ptId p = v ∧ (s.px, s.py) = smmPtCoord p

theorem smm2Normal_walkAirList {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {lvl : Smm2NormalLevel}
    (hlvl : lvl = compileToSmm2Normal style prob)
    {gs : List (ℕ × ℕ)}
    (hgs : ∀ g ∈ gs, ∃ b ∈ (compileToPlanar prob).boxes, g = smm2NormalCtrPos b)
    (cg : Option (ℕ × ℕ)) (pts : List (ℕ × ℕ)) (p₀ : ℕ × ℕ)
    (hadj : ∀ i < pts.length, smmAdj (if i = 0 then p₀ else pts[i - 1]!) pts[i]! = true)
    (hair : ∀ pt ∈ pts, smm2NormalTileAt lvl pt = .air ∧
      (smm2NormalTileAt lvl (pt.1, pt.2 + 1) = .air ∨
        smm2NormalTileAt lvl (pt.1, pt.2 + 1) = .ground) ∧
      (smm2NormalTileAt lvl (pt.1, pt.2 + 2) = .air ∨
        smm2NormalTileAt lvl (pt.1, pt.2 + 2) = .ground) ∧
      (∀ b ∈ (compileToPlanar prob).boxes, pt ≠ smm2NormalCtrPos b) ∧
      (∀ b ∈ (compileToPlanar prob).boxes,
        pt ≠ ((smmBoxOrigin b).1 + 44, (smmBoxOrigin b).2 + 48)) ∧
      cg ≠ some (pt.1, pt.2 + 1))
    (hp₀_ow : ∀ p rest, pts = p :: rest →
      smm2NormalOneWayOk (smm2NormalTileAt lvl p₀) p₀.1 p₀.2 p.1 p.2 = true) :
    Smm2NormalReaches lvl
      ⟨p₀.1, p₀.2, gs, true, 0, [], cg⟩
      ⟨(pts.getLastD p₀).1, (pts.getLastD p₀).2, gs, true, 0, [], cg⟩ := by
  subst hlvl
  induction pts generalizing p₀ with
  | nil => exact smm2NormalReaches_refl _ _
  | cons p rest ih =>
    have hadj0 : smmAdj p₀ p = true := hadj 0 (by simp)
    obtain ⟨hp_air, hp_b1, hp_b2, hp_nctr, hp_ndec, hp_nbg⟩ := hair p (by simp)
    have hbd := compileToSmm2Normal_tileAt_not_ground_bounds (style := style) (prob := prob)
      (pt := p) (by rw [hp_air]; intro h; cases h)
    have hng : p ∉ gs := fun hm => by
      rcases hgs p hm with ⟨b, hb, rfl⟩
      exact hp_nctr b hb rfl
    have hspks := smm2NormalTileAt_below_safe_of_air hp_b1 hp_b2
    have hdec0 :
        smm2NormalStepDecFn (compileToSmm2Normal style prob).decChambers gs cg p₀.2 p.1 p.2 =
          (gs, cg) := by
      simp only [smm2NormalStepDecFn_eq]
      have hnbg : (cg == some (p.1, p.2 + 1)) = false := by
        cases h : cg == some (p.1, p.2 + 1)
        · rfl
        · exfalso; rw [beq_iff_eq] at h; exact hp_nbg h
      rw [hnbg]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hf : ((compileToSmm2Normal style prob).decChambers.find? fun d =>
          d.hx == p.1 && d.hy == p.2 && p₀.2 == p.2 + 1) = none := by
        rw [List.find?_eq_none]
        intro d hd hpred
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        simp only [compileToSmm2Normal_eq] at hd
        rw [List.mem_map] at hd
        rcases hd with ⟨b, hb, rfl⟩
        exact hp_ndec b hb (Prod.ext hpred.1.1.symm hpred.1.2.symm)
      rw [hf]
    have hstep : smm2NormalStepBool (compileToSmm2Normal style prob)
        ⟨p₀.1, p₀.2, gs, true, 0, [], cg⟩ ⟨p.1, p.2, gs, true, 0, [], cg⟩ = true := by
      refine smm2NormalStepBool_of_cand hadj0 hbd ?_ ?_ ?_ (hp₀_ow p rest rfl) ?_ hng ?_ ?_
      · simp [smm2NormalTileSolid_eq, hp_air]
      · simp [hp_air]
      · simp [hp_air]
      · simp [smm2NormalOneWayOk_eq, hp_air]
      · exact fun h => absurd h hspks
      · simp [hdec0, smm2NormalStepIncFn_eq, hp_air]
    have htail := ih p
      (fun i hi => by
        cases i with
        | zero => simpa using hadj 1 (by simp at hi ⊢; omega)
        | succ j => simpa [Nat.add_sub_cancel] using hadj (j + 2) (by simp at hi ⊢; omega))
      (fun pt hpt => hair pt (by simp [hpt]))
      (fun q r _ => by simp [smm2NormalOneWayOk_eq, hp_air])
    have hlast : (p :: rest).getLastD p₀ = rest.getLastD p := by cases rest <;> rfl
    rw [hlast]
    exact smm2NormalReaches_trans (smm2NormalReaches_step hstep) htail

theorem smm2Normal_box_air_conds {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) {dx dy : ℕ}
    (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79)
    (hself : (dx, dy, .air) ∈ smm2NormalBoxOffsets)
    (hb1 : smm2NormalBoxKindAt dx (dy + 1) = .air ∨ smm2NormalBoxKindAt dx (dy + 1) = .ground)
    (hb2 : smm2NormalBoxKindAt dx (dy + 2) = .air ∨ smm2NormalBoxKindAt dx (dy + 2) = .ground)
    (hdy_b1 : dy + 1 ≤ 79) (hdy_b2 : dy + 2 ≤ 79)
    (hnctr : dx ≠ 32 ∨ dy ≠ 40) (hndec : dx ≠ 44 ∨ dy ≠ 48) :
    let pt := ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy)
    smm2NormalTileAt (compileToSmm2Normal style prob) pt = .air ∧
    (smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 1) = .air ∨
      smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 1) = .ground) ∧
    (smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 2) = .air ∨
      smm2NormalTileAt (compileToSmm2Normal style prob) (pt.1, pt.2 + 2) = .ground) ∧
    (∀ b' ∈ (compileToPlanar prob).boxes, pt ≠ smm2NormalCtrPos b') ∧
    (∀ b' ∈ (compileToPlanar prob).boxes,
      pt ≠ ((smmBoxOrigin b').1 + 44, (smmBoxOrigin b').2 + 48)) := by
  have hopen : inBoxOpenInterior b ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
    rw [inBoxOpenInterior_eq, decide_eq_true_eq]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega
  refine ⟨smm2NormalTileAt_box hb hself, ?_, ?_, ?_, ?_⟩
  · have h1 := smm2NormalTileAt_box_eq (style := style) hb hdx1 hdx2 (by omega) hdy_b1
    simpa [Nat.add_assoc] using h1 ▸ hb1
  · have h2 := smm2NormalTileAt_box_eq (style := style) hb hdx1 hdx2 (by omega) hdy_b2
    simpa [Nat.add_assoc] using h2 ▸ hb2
  · intro b' hb' heq
    have hc := inBoxOpenInterior_implies_closed hopen
    have hc' : inBoxClosed b' ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
      rw [heq, inBoxClosed_eq_true]; simp only [smm2NormalCtrPos_eq, smmScale_eq]; omega
    by_cases hbb : b = b'
    · subst hbb; simp only [smm2NormalCtrPos_eq, smmBoxOrigin_eq] at heq; have :=
      Prod.mk.inj heq; omega
    · exact inBoxClosed_disjoint hb hb' hbb hc hc'
  · intro b' hb' heq
    have hc := inBoxOpenInterior_implies_closed hopen
    have hc' : inBoxClosed b' ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
      rw [heq, inBoxClosed_eq_true]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega
    by_cases hbb : b = b'
    · subst hbb; simp only [smmBoxOrigin_eq] at heq; have := Prod.mk.inj heq; omega
    · exact inBoxClosed_disjoint hb hb' hbb hc hc'

theorem smm2Normal_boxStep_single {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes)
    {s₀ s₁ : Smm2NormalState} {dx dy : ℕ}
    (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79)
    (hadj : smmAdj (s₀.px, s₀.py) ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true)
    (hsolid : smm2NormalTileSolid s₀.onState (smm2NormalBoxKindAt dx dy) = false)
    (hns : smm2NormalBoxKindAt dx dy ≠ .spike)
    (hsemi : (smm2NormalBoxKindAt dx dy = .semisolid ∨
        smm2NormalBoxKindAt dx dy = .trackPlatform) →
      (smmBoxOrigin b).2 + dy ≠ s₀.py + 1)
    (how1 : smm2NormalOneWayOk (smm2NormalTileAt (compileToSmm2Normal style prob) (s₀.px, s₀.py))
      s₀.px s₀.py ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy) = true)
    (how2 : smm2NormalOneWayOk (smm2NormalBoxKindAt dx dy)
      s₀.px s₀.py ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy) = true)
    (hng : ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) ∉ s₀.goombas)
    (hspks : (smm2NormalTileAt (compileToSmm2Normal style prob)
        ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1) = .spike ∨
      (smm2NormalTileAt (compileToSmm2Normal style prob)
          ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1) = .air ∧
        smm2NormalTileAt (compileToSmm2Normal style prob)
          ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 2) = .spike)) →
      s₀.clownGoomba = some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1))
    (hstate :
      let nx := (smmBoxOrigin b).1 + dx
      let ny := (smmBoxOrigin b).2 + dy
      let decRes := smm2NormalStepDecFn (compileToSmm2Normal style prob).decChambers
        s₀.goombas s₀.clownGoomba s₀.py nx ny
      let incRes := smm2NormalStepIncFn (compileToSmm2Normal style prob).incChambers
        (smm2NormalBoxKindAt dx dy) s₀.onState s₀.shellTimer s₀.shellChamber decRes.1 nx ny
      s₁.px = nx ∧ s₁.py = ny ∧ s₁.goombas = incRes.2.2.2 ∧
      s₁.onState = incRes.1 ∧ s₁.shellTimer = incRes.2.1 ∧
      s₁.shellChamber = incRes.2.2.1 ∧ s₁.clownGoomba = decRes.2) :
    smm2NormalStepBool (compileToSmm2Normal style prob) s₀ s₁ = true := by
  have htk := smm2NormalTileAt_box_eq (style := style) hb hdx1 hdx2 hdy1 hdy2
  have hlt := compileToSmm2Normal_tileAt_not_ground_bounds (style := style) (prob := prob) (by
    rw [htk]; intro hbad
    have : smm2NormalTileSolid s₀.onState .ground = false := hbad ▸ hsolid
    simp [smm2NormalTileSolid_eq] at this)
  refine smm2NormalStepBool_of_cand hadj hlt (htk ▸ hsolid) (htk ▸ hns) ?_ how1 ?_ hng hspks ?_
  · rw [htk]; exact hsemi
  · rw [htk]; exact how2
  · rw [htk]; exact hstate

theorem smm2Normal_not_goomba {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) (gs0 : List (ℕ × ℕ)) (dx dy : ℕ)
    (hgs0 : ∀ g ∈ gs0, ∃ bx ∈ (compileToPlanar prob).boxes, g = smm2NormalCtrPos bx)
    (hne : dx ≠ 32 ∨ dy ≠ 40)
    (hdx1 : 1 ≤ dx := by omega) (hdx2 : dx ≤ 79 := by omega)
    (hdy1 : 1 ≤ dy := by omega) (hdy2 : dy ≤ 79 := by omega) :
    ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) ∉ gs0 := by
  intro hm
  rcases hgs0 _ hm with ⟨bx, hbx, heq⟩
  have ho : inBoxOpenInterior b ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
    rw [inBoxOpenInterior_eq, decide_eq_true_eq]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega
  have hox : inBoxOpenInterior bx ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
    rw [heq, inBoxOpenInterior_eq, decide_eq_true_eq]; simp only [smm2NormalCtrPos_eq,
      smmScale_eq]; omega
  have hbb : b = bx := by
    by_contra hnb
    exact inBoxClosed_disjoint hb hbx hnb
      (inBoxOpenInterior_implies_closed ho) (inBoxOpenInterior_implies_closed hox)
  subst hbb; simp only [smmBoxOrigin_eq, smm2NormalCtrPos_eq, smmScale_eq] at heq
  have := Prod.mk.inj heq; omega

theorem smm2Normal_dec_none {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) (dx dy py : ℕ)
    (hcond : dx ≠ 44 ∨ dy ≠ 48 ∨ py ≠ (smmBoxOrigin b).2 + dy + 1)
    (hdx1 : 1 ≤ dx := by omega) (hdx2 : dx ≤ 79 := by omega)
    (hdy1 : 1 ≤ dy := by omega) (hdy2 : dy ≤ 79 := by omega) :
    ((compileToSmm2Normal style prob).decChambers.find? fun d =>
      d.hx == (smmBoxOrigin b).1 + dx && d.hy == (smmBoxOrigin b).2 + dy &&
      py == (smmBoxOrigin b).2 + dy + 1) = none := by
  rw [List.find?_eq_none]
  intro d hd hpred
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  simp only [compileToSmm2Normal_eq] at hd; rw [List.mem_map] at hd
  rcases hd with ⟨bx, hbx, rfl⟩
  have ho : inBoxOpenInterior b ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
    rw [inBoxOpenInterior_eq, decide_eq_true_eq]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega
  have hox : inBoxOpenInterior bx ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
    rw [← hpred.1.1, ← hpred.1.2, inBoxOpenInterior_eq, decide_eq_true_eq]
    simp only [smmBoxOrigin_eq, smmScale_eq]; omega
  have hbb : b = bx := by
    by_contra hnb
    exact inBoxClosed_disjoint hb hbx hnb
      (inBoxOpenInterior_implies_closed ho) (inBoxOpenInterior_implies_closed hox)
  subst hbb; simp only [smmBoxOrigin_eq, smmScale_eq] at hpred hcond; omega

theorem smm2Normal_boxStep_plain_tk {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes)
    (tk tk1 tk2 : Smm2NormalTileKind)
    {px₀ py₀ dx dy : ℕ} {gs : List (ℕ × ℕ)} {cg : Option (ℕ × ℕ)}
    (htk : smm2NormalBoxKindAt dx dy = tk)
    (htk1 : smm2NormalBoxKindAt dx (dy + 1) = tk1)
    (htk2 : smm2NormalBoxKindAt dx (dy + 2) = tk2)
    (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79)
    (hdy_b1 : dy + 1 ≤ 79) (hdy_b2 : dy + 2 ≤ 79)
    (hadj : smmAdj (px₀, py₀) ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true)
    (hsolid : smm2NormalTileSolid true tk = false)
    (hns : tk ≠ .spike) (hnos : tk ≠ .onOffSwitch)
    (hsemi : (tk = .semisolid ∨ tk = .trackPlatform) → (smmBoxOrigin b).2 + dy ≠ py₀ + 1)
    (how1 : smm2NormalOneWayOk (smm2NormalTileAt (compileToSmm2Normal style prob) (px₀, py₀))
      px₀ py₀ ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy) = true)
    (how2 : smm2NormalOneWayOk tk px₀ py₀ ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy) =
      true)
    (hng : ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) ∉ gs)
    (hnbg : cg ≠ some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1))
    (hndec : dx ≠ 44 ∨ dy ≠ 48 ∨ py₀ ≠ (smmBoxOrigin b).2 + dy + 1)
    (hspks : (tk1 = .spike ∨ (tk1 = .air ∧ tk2 = .spike)) →
      cg = some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1)) :
    smm2NormalStepBool (compileToSmm2Normal style prob) ⟨px₀, py₀, gs, true, 0, [], cg⟩
      ⟨(smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy, gs, true, 0, [], cg⟩ = true := by
  have hb1 := smm2NormalTileAt_box_eq (style := style) hb hdx1 hdx2 (by omega) hdy_b1
  have hb2 := smm2NormalTileAt_box_eq (style := style) hb hdx1 hdx2 (by omega) hdy_b2
  rw [← Nat.add_assoc] at hb1 hb2
  refine smm2Normal_boxStep_single hb hdx1 hdx2 hdy1 hdy2 hadj (htk ▸ hsolid) (htk ▸ hns)
    (htk ▸ hsemi) how1 (htk ▸ how2) hng (by simpa [hb1, hb2, htk1, htk2] using hspks) ?_
  have hnbg_f : (cg == some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1)) = false := by
    cases h : cg == some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1)
    · rfl
    · exfalso; rw [beq_iff_eq] at h; exact hnbg h
  have hf_dec := smm2Normal_dec_none (style := style) hb dx dy py₀ hndec hdx1 hdx2 hdy1 hdy2
  have hnos_b : (smm2NormalBoxKindAt dx dy == .onOffSwitch) = false := by
    cases h : smm2NormalBoxKindAt dx dy == .onOffSwitch
    · rfl
    · exfalso; rw [beq_iff_eq] at h; exact hnos (htk.symm.trans h)
  simp [smm2NormalStepDecFn_eq, hnbg_f, hf_dec, smm2NormalStepIncFn_eq, hnos_b]

theorem smm2Normal_wire_traverse {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {w : List (ℕ × ℕ)}
    (hw : w ∈ (compileToPlanar prob).wires) {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b))
    {gs : List (ℕ × ℕ)}
    (hgs : ∀ g ∈ gs, ∃ bx ∈ (compileToPlanar prob).boxes, g = smm2NormalCtrPos bx) :
    Smm2NormalReaches (compileToSmm2Normal style prob)
      ⟨(smmPtCoord a).1, (smmPtCoord a).2, gs, true, 0, [], none⟩
      ⟨(smmPtCoord b).1, (smmPtCoord b).2, gs, true, 0, [], none⟩ := by
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true] at hv
  have hvw := List.all_eq_true.1 hv.1.1.1.2 w hw
  have hsp := smmWirePath_spec hvw hab
  have ha_air : smm2NormalTileAt (compileToSmm2Normal style prob) (smmPtCoord a) = .air := by
    cases hhd : w.head? with
    | none =>
      simp only [wireEndsOf_eq] at hab; rw [hhd] at hab; cases hab
    | some hd =>
      simp only [wireEndsOf_eq] at hab; rw [hhd] at hab
      cases htl : w[w.length - 1]? <;> rw [htl] at hab
      · cases hab
      · simp only [Option.some.injEq, Prod.mk.injEq] at hab
        exact smm2NormalTileAt_air_wirePt hw
          (by simp only [smm2NormalWireTiles_eq]; rw [hhd]; simp [hab.1])
  have hwalk := smm2Normal_walkAirList (style := style) rfl hgs none (smmWirePath w)
    (smmPtCoord a) hsp.1 ?_ (fun _ _ _ => by simp [smm2NormalOneWayOk_eq, ha_air])
  · have hlast : smmPtCoord b = (smmWirePath w).getLastD (smmPtCoord a) := hsp.2.2.symm
    rw [hlast]
    exact hwalk
  · intro pt hpt
    have hon := hsp.2.1 pt hpt
    have hout : ∀ bx ∈ (compileToPlanar prob).boxes, inBoxOpenInterior bx pt = false :=
      fun bx hbx => validWire_no_boxOpenInterior hw hon bx hbx
    obtain ⟨hb1, hb2⟩ := smm2NormalTileAt_below_safe_of_outside (style := style) hout
    refine ⟨?_, hb1, hb2, ?_, ?_, by simp⟩
    · cases hhd : w.head? with
      | none =>
        simp only [wireEndsOf_eq] at hab; rw [hhd] at hab; cases hab
      | some hd =>
        exact smm2NormalTileAt_air_wirePt hw (by
          simp only [smm2NormalWireTiles_eq]; rw [hhd]
          exact List.mem_map.2 ⟨pt, by simp [hpt], rfl⟩)
    · intro bx hbx heq
      have hin := hout bx hbx
      rw [inBoxOpenInterior_eq_false] at hin
      apply hin
      rw [heq]; simp only [smm2NormalCtrPos_eq, smmScale_eq]; omega
    · intro bx hbx heq
      have hin := hout bx hbx
      rw [inBoxOpenInterior_eq_false] at hin
      apply hin
      rw [heq]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega

end Smm2NormalHelpers

end Papers.arxiv_2405_10546
