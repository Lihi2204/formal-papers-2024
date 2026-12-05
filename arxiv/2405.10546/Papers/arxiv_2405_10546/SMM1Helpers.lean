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

public import Papers.arxiv_2405_10546.SMM1Compiler

/-!
# Super Mario Maker 1 Helper Lemmas (Section 4.1)

Shared reachability, tile-lookup, and corridor-stepping helpers for SMM1 completeness and
soundness.
-/

public section

namespace Papers.arxiv_2405_10546

section Smm1Helpers

/-- Existence of a valid `Smm1Level` execution trace from `s₀` ending at `s₁`. -/
@[expose] def Smm1Reaches (lvl : Smm1Level) (s₀ s₁ : Smm1State) : Prop :=
  ∃ tr : List Smm1State, validSmm1Trace lvl s₀ tr = true ∧ tr.getLastD s₀ = s₁

theorem smm1Reaches_refl (lvl : Smm1Level) (s : Smm1State) : Smm1Reaches lvl s s :=
  ⟨[], rfl, rfl⟩

theorem smm1Reaches_step {lvl : Smm1Level} {s₀ s₁ : Smm1State}
    (h : smm1StepBool lvl s₀ s₁ = true) : Smm1Reaches lvl s₀ s₁ :=
  ⟨[s₁], by simp [validSmm1Trace_cons, validSmm1Trace_nil, h], rfl⟩

private theorem validSmm1Trace_append (lvl : Smm1Level) (s₀ : Smm1State)
    (tr₁ tr₂ : List Smm1State)
    (h₁ : validSmm1Trace lvl s₀ tr₁ = true)
    (h₂ : validSmm1Trace lvl (tr₁.getLastD s₀) tr₂ = true) :
    validSmm1Trace lvl s₀ (tr₁ ++ tr₂) = true ∧
      (tr₁ ++ tr₂).getLastD s₀ = tr₂.getLastD (tr₁.getLastD s₀) := by
  induction tr₁ generalizing s₀ with
  | nil => simpa using h₂
  | cons a rest ih =>
    rw [validSmm1Trace_cons, Bool.and_eq_true] at h₁
    have hl_eq : (a :: rest).getLastD s₀ = rest.getLastD a := by cases rest <;> rfl
    rw [hl_eq] at h₂
    obtain ⟨hv, hl⟩ := ih a h₁.2 h₂
    have hlast_app : ((a :: rest) ++ tr₂).getLastD s₀ = (rest ++ tr₂).getLastD a := by
      rw [List.cons_append]; cases rest ++ tr₂ <;> rfl
    exact ⟨by simp [validSmm1Trace_cons, h₁.1, hv], by rw [hlast_app, hl, hl_eq]⟩

theorem smm1Reaches_trans {lvl : Smm1Level} {s₀ s₁ s₂ : Smm1State}
    (h₁ : Smm1Reaches lvl s₀ s₁) (h₂ : Smm1Reaches lvl s₁ s₂) : Smm1Reaches lvl s₀ s₂ := by
  rcases h₁ with ⟨tr₁, hv₁, hl₁⟩
  rcases h₂ with ⟨tr₂, hv₂, hl₂⟩
  subst hl₁
  obtain ⟨hv, hl⟩ := validSmm1Trace_append lvl s₀ tr₁ tr₂ hv₁ hv₂
  exact ⟨tr₁ ++ tr₂, hv, by rw [hl, hl₂]⟩

private theorem allBoxPairs_disj_symm :
    ∀ bs : List PlanarBox, allBoxPairs bs = true →
      ∀ b₁ ∈ bs, ∀ b₂ ∈ bs, b₁ ≠ b₂ → b₁.disjoint b₂ = true
  | [], _, _, h, _, _, _ => by cases h
  | x :: xs, h, b₁, hb₁, b₂, hb₂, hne => by
    simp only [allBoxPairs_cons, Bool.and_eq_true, List.all_eq_true] at h
    simp only [List.mem_cons] at hb₁ hb₂
    rcases hb₁ with rfl | hb₁ <;> rcases hb₂ with rfl | hb₂
    · exact absurd rfl hne
    · exact h.1 b₂ hb₂
    · have hd := h.1 b₁ hb₁
      rw [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd ⊢; omega
    · exact allBoxPairs_disj_symm xs h.2 b₁ hb₁ b₂ hb₂ hne

theorem compileToPlanar_boxes_nodup (prob : ReachProblem ℕ IncDecNZPZLoc) :
    (compileToPlanar prob).boxes.Nodup := by
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv
  simp only [Bool.and_eq_true] at hv
  have go : ∀ bs : List PlanarBox, allBoxPairs bs = true → bs.Nodup := by
    intro bs h
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [allBoxPairs_cons, Bool.and_eq_true, List.all_eq_true] at h
      refine List.nodup_cons.2 ⟨fun hb => ?_, ih h.2⟩
      have hd := h.1 b hb
      rw [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd
      omega
  exact go _ hv.1.1.1.1

theorem compileToPlanar_box_disjoint {prob : ReachProblem ℕ IncDecNZPZLoc}
    {b₁ b₂ : PlanarBox} (hb₁ : b₁ ∈ (compileToPlanar prob).boxes)
    (hb₂ : b₂ ∈ (compileToPlanar prob).boxes) (hne : b₁ ≠ b₂) :
    b₁.disjoint b₂ = true := by
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv
  simp only [Bool.and_eq_true] at hv
  exact allBoxPairs_disj_symm _ hv.1.1.1.1 b₁ hb₁ b₂ hb₂ hne

theorem smmBoxOrigin_inj {b₁ b₂ : PlanarBox}
    (h : smmBoxOrigin b₁ = smmBoxOrigin b₂) : b₁.x = b₂.x ∧ b₁.y = b₂.y := by
  simp only [smmBoxOrigin_eq, smmScale_eq] at h
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  omega

theorem smmBoxOrigin_eq_box {prob : ReachProblem ℕ IncDecNZPZLoc}
    {b₁ b₂ : PlanarBox} (hb₁ : b₁ ∈ (compileToPlanar prob).boxes)
    (hb₂ : b₂ ∈ (compileToPlanar prob).boxes)
    (h : smmBoxOrigin b₁ = smmBoxOrigin b₂) : b₁ = b₂ := by
  by_contra hne
  have hd := compileToPlanar_box_disjoint hb₁ hb₂ hne
  rw [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd
  have hxy := smmBoxOrigin_inj h
  omega

theorem smm1CtrPos_inj {b₁ b₂ : PlanarBox} (h : smm1CtrPos b₁ = smm1CtrPos b₂) :
    b₁.x = b₂.x ∧ b₁.y = b₂.y := by
  simp only [smm1CtrPos_eq, smmScale_eq] at h
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  omega

theorem smm1CtrPos_eq_box {prob : ReachProblem ℕ IncDecNZPZLoc}
    {b₁ b₂ : PlanarBox} (hb₁ : b₁ ∈ (compileToPlanar prob).boxes)
    (hb₂ : b₂ ∈ (compileToPlanar prob).boxes)
    (h : smm1CtrPos b₁ = smm1CtrPos b₂) : b₁ = b₂ := by
  by_contra hne
  have hd := compileToPlanar_box_disjoint hb₁ hb₂ hne
  rw [PlanarBox.disjoint_eq, decide_eq_true_eq] at hd
  have hxy := smm1CtrPos_inj h
  omega

theorem list_filter_eq_singleton {α : Type*} (l : List α) (p : α → Bool) (a : α)
    (hnod : l.Nodup) (ha : a ∈ l) (hp : ∀ x ∈ l, p x = true ↔ x = a) :
    l.filter p = [a] := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.nodup_cons] at hnod
    simp only [List.mem_cons] at ha
    rw [List.filter_cons]
    rcases ha with rfl | ha
    · have hpt : p a = true := (hp a (by simp)).2 rfl
      rw [hpt]; simp only [↓reduceIte]
      have hnil : bs.filter p = [] := List.filter_eq_nil_iff.2 fun x hx hpx => by
        have hxb := (hp x (by simp [hx])).1 hpx
        subst hxb
        exact hnod.1 hx
      rw [hnil]
    · have hne : b ≠ a := fun heq => hnod.1 (heq ▸ ha)
      have hpf : p b = false := by
        cases hb : p b
        · rfl
        · exact absurd ((hp b (by simp)).1 hb) hne
      rw [hpf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnod.2 ha fun x hx => hp x (by simp [hx])

theorem list_find_eq_some {α : Type*} (l : List α) (p : α → Bool) (a : α)
    (ha : a ∈ l) (hp : ∀ x ∈ l, p x = true ↔ x = a) :
    l.find? p = some a := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.mem_cons] at ha
    rw [List.find?_cons]
    by_cases heq : b = a
    · subst heq
      rw [(hp b (by simp)).2 rfl]
    · have hpf : p b = false := by
        cases hb : p b
        · rfl
        · exact absurd ((hp b (by simp)).1 hb) heq
      rw [hpf]
      exact ih (ha.resolve_left (Ne.symm heq)) fun x hx => hp x (by simp [hx])

theorem smm1StepBool_of_cand {lvl : Smm1Level} {s s' : Smm1State} {n : ℕ × ℕ}
    (hadj : smmAdj (s.px, s.py) n = true)
    (hbd : n.1 < lvl.width ∧ n.2 < lvl.height)
    (hsolid : smm1TileSolid s.px s.py s.pTimer n (smm1TileAt lvl n) = false)
    (hns : smm1TileAt lvl n ≠ .spike)
    (hsemi : (smm1TileAt lvl n = .semisolid ∨ smm1TileAt lvl n = .trackPlatform) →
      n.2 ≠ s.py + 1)
    (how1 : smm1OneWayOk (smm1TileAt lvl (s.px, s.py)) s.px s.py n.1 n.2 = true)
    (how2 : smm1OneWayOk (smm1TileAt lvl n) s.px s.py n.1 n.2 = true)
    (hng : n ∉ s.goombas)
    (hcbs : (smm1TileAt lvl (n.1, n.2 + 1) = .coin ∨
        smm1TileAt lvl (n.1, n.2 + 1) = .brick) →
      smm1TileSolid s.px s.py s.pTimer (n.1, n.2 + 1)
        (smm1TileAt lvl (n.1, n.2 + 1)) = true)
    (hspks : (smm1TileAt lvl (n.1, n.2 + 1) = .spike ∨
        (smm1TileAt lvl (n.1, n.2 + 1) = .air ∧
          smm1TileAt lvl (n.1, n.2 + 2) = .spike)) →
      s.bouncedGoomba = some (n.1, n.2 + 1))
    (hstate :
      let decRes := smm1StepDecFn lvl.decChambers s.goombas s.bouncedGoomba s.py n.1 n.2
      let incRes := smm1StepIncFn lvl.incChambers (smm1TileAt lvl n) s.pTimer s.pChamber
        decRes.1 n.1 n.2
      s'.px = n.1 ∧ s'.py = n.2 ∧ s'.goombas = incRes.2.2 ∧
      s'.pTimer = incRes.1 ∧ s'.pChamber = incRes.2.1 ∧ s'.bouncedGoomba = decRes.2) :
    smm1StepBool lvl s s' = true := by
  rw [smm1StepBool_eq]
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
  have hsemib : (!decide (smm1TileAt lvl n = .semisolid ∨ smm1TileAt lvl n = .trackPlatform) ||
      decide (n.2 ≠ s.py + 1)) = true := by
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases h : smm1TileAt lvl n = .semisolid ∨ smm1TileAt lvl n = .trackPlatform
    · exact Or.inr (hsemi h)
    · exact Or.inl h
  have hcbsb : (!decide (smm1TileAt lvl (n.1, n.2 + 1) = .coin ∨
      smm1TileAt lvl (n.1, n.2 + 1) = .brick) ||
      smm1TileSolid s.px s.py s.pTimer (n.1, n.2 + 1)
        (smm1TileAt lvl (n.1, n.2 + 1))) = true := by
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases h : smm1TileAt lvl (n.1, n.2 + 1) = .coin ∨
        smm1TileAt lvl (n.1, n.2 + 1) = .brick
    · exact Or.inr (hcbs h)
    · exact Or.inl h
  have hspksb : (!decide (smm1TileAt lvl (n.1, n.2 + 1) = .spike ∨
      (smm1TileAt lvl (n.1, n.2 + 1) = .air ∧ smm1TileAt lvl (n.1, n.2 + 2) = .spike)) ||
      decide (s.bouncedGoomba = some (n.1, n.2 + 1))) = true := by
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases h : smm1TileAt lvl (n.1, n.2 + 1) = .spike ∨
        (smm1TileAt lvl (n.1, n.2 + 1) = .air ∧ smm1TileAt lvl (n.1, n.2 + 2) = .spike)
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
  · exact hcbsb
  · exact hspksb
  · exact decide_eq_true hstate

theorem smm1BoxOffsets_nonAir_inCore {e : ℕ × ℕ × Smm1TileKind}
    (he : e ∈ smm1BoxOffsets) (hne : e.2.2 ≠ .air) :
    24 ≤ e.1 ∧ e.1 ≤ 50 ∧ 32 ≤ e.2.1 ∧ e.2.1 ≤ 49 := by
  simp only [smm1BoxOffsets_eq, List.mem_append] at he
  rcases he with (h | h) | h
  · simp only [smm1IncOffsets_eq, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((⟨_, _, rfl⟩ | hlit) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
    · exact absurd rfl hne
    · rcases hlit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (first | exact absurd rfl hne | (dsimp only; omega))
    · exact absurd rfl hne
    · exact absurd rfl hne
  · simp only [smm1DecOffsets_eq, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | h1) | ⟨_, _, rfl⟩) | h2) | ⟨_, _, rfl⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
    · rcases h1 with rfl | rfl | rfl | rfl
      all_goals (first | exact absurd rfl hne | (dsimp only; omega))
    · exact absurd rfl hne
    · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals (first | exact absurd rfl hne | (dsimp only; omega))
    · exact absurd rfl hne
  · simp only [smm1PzOffsets_eq, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((⟨_, _, rfl⟩ | h1) | ⟨_, _, rfl⟩)
    · exact absurd rfl hne
    · rcases h1 with rfl | rfl | rfl
      all_goals (first | exact absurd rfl hne | (dsimp only; omega))
    · exact absurd rfl hne

theorem onWireBool_mem_smmWirePath {boxes : List PlanarBox} {w : List (ℕ × ℕ)}
    {hd pt : ℕ × ℕ} (hw : validWire boxes w = true) (hhd : w.head? = some hd)
    (hon : onWireBool w pt = true) : pt ∈ smmPtCoord hd :: smmWirePath w := by
  simp only [onWireBool_eq] at hon
  simp only [List.any_eq_true, List.mem_range] at hon
  rcases hon with ⟨i, hi, hseg⟩
  cases h1 : w[i]? with
  | none => rw [h1] at hseg; cases hseg
  | some a =>
    cases h2 : w[i + 1]? with
    | none => rw [h1, h2] at hseg; cases hseg
    | some b =>
      rw [h1, h2] at hseg
      have hvw : ∀ l : List (ℕ × ℕ), ∀ k < l.length - 1, ∀ a b,
          l[k]? = some a → l[k + 1]? = some b →
          (∀ j < l.length - 1, match l[j]?, l[j + 1]? with
            | some x, some y => gridAdj x y = true | _, _ => False) →
          ∀ x, l.head? = some x → ∀ p, onSegBool a b p = true →
          p ∈ smmPtCoord x :: smmWirePath l := by
        intro l
        induction l with
        | nil => intro k hk; simp at hk
        | cons u tl ih =>
          intro k hk a b ha hb hadj x hx p hp
          simp only [List.head?_cons, Option.some.injEq] at hx
          subst hx
          cases tl with
          | nil => simp at hk
          | cons v rest =>
            cases k with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq,
                List.getElem?_cons_succ] at ha hb
              subst ha hb
              rw [onSegBool_eq_true] at hp
              have hguv : gridAdj u v = true := by
                have := hadj 0 (by simp); simpa using this
              simp only [gridAdj_eq] at hguv; rw [decide_eq_true_eq] at hguv
              by_cases hpu : p = smmPtCoord u
              · simp [hpu]
              · refine List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl ?_))
                simp only [smmSegPoints_eq, smmScale_eq]
                rw [List.mem_map]
                simp only [smmPtCoord_eq, smmScale_eq] at hpu
                rw [Prod.ext_iff] at hpu
                rcases hguv with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
                  rcases hp.2 with ⟨hx, hpx, hmin, hmax⟩ | ⟨hy, hpy, hmin, hmax⟩
                · omega
                · refine ⟨p.1 - (16 * u.1 + 9), List.mem_range.2 (by omega), ?_⟩
                  simp only [smmSegStepFn_eq, smmScale_eq]; simp only [h1', ↓reduceIte]
                  ext <;> omega
                · omega
                · refine ⟨16 * u.1 + 7 - p.1, List.mem_range.2 (by omega), ?_⟩
                  simp only [smmSegStepFn_eq, smmScale_eq]
                  simp only [show ¬(u.1 + 1 = v.1) by omega, h1', ↓reduceIte]
                  ext <;> omega
                · refine ⟨p.2 - (16 * u.2 + 9), List.mem_range.2 (by omega), ?_⟩
                  simp only [smmSegStepFn_eq, smmScale_eq]
                  simp only [show ¬(u.1 + 1 = v.1) by omega,
                    show ¬(v.1 + 1 = u.1) by omega, h2', ↓reduceIte]
                  ext <;> omega
                · omega
                · refine ⟨16 * u.2 + 7 - p.2, List.mem_range.2 (by omega), ?_⟩
                  simp only [smmSegStepFn_eq, smmScale_eq]
                  simp only [show ¬(u.1 + 1 = v.1) by omega,
                    show ¬(v.1 + 1 = u.1) by omega,
                    show ¬(u.2 + 1 = v.2) by omega, ↓reduceIte]
                  ext <;> omega
                · omega
            | succ k' =>
              simp only [List.getElem?_cons_succ] at ha hb
              have hadj' : ∀ j < (v :: rest).length - 1,
                  match (v :: rest)[j]?, (v :: rest)[j + 1]? with
                  | some y₁, some y₂ => gridAdj y₁ y₂ = true | _, _ => False :=
                fun j hj => hadj (j + 1) (by simp at hj ⊢; omega)
              have ih_res := ih k' (by simp at hk ⊢; omega) a b ha hb hadj' v rfl p hp
              rcases List.mem_cons.1 ih_res with rfl | hrest
              · refine List.mem_cons_of_mem _ (List.mem_append.2 (Or.inl ?_))
                have hguv : gridAdj u v = true := by
                  have := hadj 0 (by simp); simpa using this
                simp only [gridAdj_eq] at hguv; rw [decide_eq_true_eq] at hguv
                simp only [smmSegPoints_eq, smmScale_eq]
                refine List.mem_map.2 ⟨15, List.mem_range.2 (by omega), ?_⟩
                simp only [smmSegStepFn_eq, smmPtCoord_eq, smmScale_eq]
                rcases hguv with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                · simp only [h1', ↓reduceIte]; ext <;> omega
                · simp only [show ¬(u.1 + 1 = v.1) by omega, h1', ↓reduceIte]; ext <;> omega
                · simp only [show ¬(u.1 + 1 = v.1) by omega,
                    show ¬(v.1 + 1 = u.1) by omega, h2', ↓reduceIte]; ext <;> omega
                · simp only [show ¬(u.1 + 1 = v.1) by omega,
                    show ¬(v.1 + 1 = u.1) by omega,
                    show ¬(u.2 + 1 = v.2) by omega, ↓reduceIte]; ext <;> omega
              · exact List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr hrest))
      simp only [validWire_eq] at hw
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hw
      refine hvw w i hi a b h1 h2 (fun j hj => ?_) hd hhd pt hseg
      have hj' := hw.1.2 j hj
      cases h1w : w[j]? <;> cases h2w : w[j + 1]? <;> simp only [h1w, h2w] at hj' ⊢
      · cases hj'
      · cases hj'
      · cases hj'
      · exact hj'

theorem smm1TileAt_outside_air_or_ground {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (hout : ∀ b ∈ (compileToPlanar prob).boxes, inBoxOpenInterior b pt = false) :
    smm1TileAt (compileToSmm1 style prob) pt = .air ∨
      smm1TileAt (compileToSmm1 style prob) pt = .ground := by
  by_cases hg : smm1TileAt (compileToSmm1 style prob) pt = .ground
  · exact Or.inr hg
  · left
    rcases smm1TileAt_not_ground_cases hg with ⟨b, hb, e, he, hpt⟩ | hrest
    · exfalso
      have hopen := smm1BoxTiles_inOpen (b := b)
        (t := ⟨(smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1, e.2.2⟩)
        (by simp only [smm1BoxTiles_eq]; exact List.mem_map.2 ⟨e, he, rfl⟩)
      dsimp only at hopen
      rw [← (Prod.mk.inj hpt).1, ← (Prod.mk.inj hpt).2, hout b hb] at hopen
      cases hopen
    · rcases hrest with rfl | rfl | ⟨b, hb, loc, rfl⟩ | ⟨w, hw, hon⟩
      · exact @smm1TileAt_air_terminal style prob ⟨_, _, .air⟩
          (by simp [smm1TerminalTiles_eq, smmPtCoord_eq])
      · exact @smm1TileAt_air_terminal style prob ⟨_, _, .air⟩
          (by simp [smm1TerminalTiles_eq, smmPtCoord_eq])
      · refine @smm1TileAt_air_terminal style prob ⟨_, _, .air⟩ ?_
        simp only [smm1TerminalTiles_eq]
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
          exact smm1TileAt_air_wirePt hw (pt := pt) (by
            simp only [smm1WireTiles_eq]; rw [hhd]; exact List.mem_map.2 ⟨pt, hmem, rfl⟩)

theorem smm1TileAt_nonAir_nonGround_core {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (hneA : smm1TileAt (compileToSmm1 style prob) pt ≠ .air)
    (hneG : smm1TileAt (compileToSmm1 style prob) pt ≠ .ground) :
    ∃ b ∈ (compileToPlanar prob).boxes, ∃ e ∈ smm1BoxOffsets,
      pt = ((smmBoxOrigin b).1 + e.1, (smmBoxOrigin b).2 + e.2.1) ∧
      smm1TileAt (compileToSmm1 style prob) pt = e.2.2 ∧
      24 ≤ e.1 ∧ e.1 ≤ 50 ∧ 32 ≤ e.2.1 ∧ e.2.1 ≤ 49 := by
  rcases smm1TileAt_not_ground_cases hneG with ⟨b, hb, e, he, hpt⟩ | hrest
  · have htk := smm1TileAt_box (style := style) hb he
    rw [← hpt] at htk
    have hcore := smm1BoxOffsets_nonAir_inCore he (by rw [← htk]; exact hneA)
    exact ⟨b, hb, e, he, hpt, htk, hcore⟩
  · exfalso
    apply hneA
    rcases hrest with rfl | rfl | ⟨b, hb, loc, rfl⟩ | ⟨w, hw, hon⟩
    · exact @smm1TileAt_air_terminal style prob ⟨_, _, .air⟩
        (by simp [smm1TerminalTiles_eq, smmPtCoord_eq])
    · exact @smm1TileAt_air_terminal style prob ⟨_, _, .air⟩
        (by simp [smm1TerminalTiles_eq, smmPtCoord_eq])
    · refine @smm1TileAt_air_terminal style prob ⟨_, _, .air⟩ ?_
      simp only [smm1TerminalTiles_eq]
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
        exact smm1TileAt_air_wirePt hw (pt := pt) (by
          simp only [smm1WireTiles_eq]; rw [hhd]
          exact List.mem_map.2 ⟨pt, onWireBool_mem_smmWirePath hvw hhd hon, rfl⟩)

theorem smm1TileAt_below_safe_of_outside {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (hout : ∀ b ∈ (compileToPlanar prob).boxes, inBoxOpenInterior b pt = false) :
    (smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 1) = .air ∨
      smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 1) = .ground) ∧
    (smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 2) = .air ∨
      smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 2) = .ground) := by
  constructor <;>
  · by_contra hbad
    rw [not_or] at hbad
    obtain ⟨b, hb, e, _, hpt, _, hcore⟩ :=
      smm1TileAt_nonAir_nonGround_core (style := style) hbad.1 hbad.2
    have hnb := hout b hb
    rw [inBoxOpenInterior_eq_false] at hnb
    have hpt1 := (Prod.mk.inj hpt).1
    have hpt2 := (Prod.mk.inj hpt).2
    simp only [smmBoxOrigin_eq, smmScale_eq] at hpt1 hpt2
    apply hnb
    omega

theorem smm1TileAt_below_safe_of_air {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {pt : ℕ × ℕ}
    (h1 : smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 1) = .air ∨
      smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 1) = .ground)
    (h2 : smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 2) = .air ∨
      smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 2) = .ground) :
    (let tkB := smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 1)
     ¬ (tkB = .coin ∨ tkB = .brick)) ∧
    (let tkB := smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 1)
     let tkB2 := smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 2)
     ¬ (tkB = .spike ∨ (tkB = .air ∧ tkB2 = .spike))) := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

/-- Direct coordinate lookup helper for any offset inside `[1..79] × [1..79]`. -/
@[expose] def smm1BoxKindAt (dx dy : ℕ) : Smm1TileKind :=
  ((smm1BoxOffsets.find? fun e => e.1 == dx && e.2.1 == dy).map (·.2.2)).getD .ground

/-- Unfolding equation for `smm1BoxKindAt`. -/
theorem smm1BoxKindAt_eq (dx dy : ℕ) :
    smm1BoxKindAt dx dy =
      ((smm1BoxOffsets.find? fun e => e.1 == dx && e.2.1 == dy).map (·.2.2)).getD .ground := rfl

theorem smm1TileAt_box_eq {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) {dx dy : ℕ}
    (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79) :
    smm1TileAt (compileToSmm1 style prob)
      ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = smm1BoxKindAt dx dy := by
  dsimp [smm1BoxKindAt]
  cases hf : smm1BoxOffsets.find? fun e => e.1 == dx && e.2.1 == dy with
  | some e =>
    have he_mem := List.mem_of_find?_eq_some hf
    have he_pred := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at he_pred
    have htk := smm1TileAt_box (style := style) hb he_mem
    simpa [he_pred.1, he_pred.2] using htk
  | none =>
    simp only [Option.map_none, Option.getD_none]
    by_contra hng
    have hopen : inBoxOpenInterior b ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
      rw [inBoxOpenInterior_eq, decide_eq_true_eq]
      simp only [smmBoxOrigin_eq, smmScale_eq]
      omega
    rcases smm1TileAt_not_ground_cases hng with ⟨b', hb', e, he, hpt⟩ | hrest
    · have hopen' : inBoxOpenInterior b' ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) =
          true := by
        exact smm1BoxTiles_inOpen (b := b') (t := ⟨(smmBoxOrigin b).1 + dx,
          (smmBoxOrigin b).2 + dy, e.2.2⟩) (by
          simp only [smm1BoxTiles_eq]; exact List.mem_map.2 ⟨e, he, by
            simp only [Smm1Tile.mk.injEq, and_true]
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

theorem smm1TileAt_air_port {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) (loc : IncDecNZPZLoc) :
    smm1TileAt (compileToSmm1 style prob) (smmPtCoord (b.portPt loc)) = .air := by
  refine @smm1TileAt_air_terminal style prob ⟨_, _, .air⟩ ?_
  simp only [smm1TerminalTiles_eq]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_map, or_assoc]
  right; right
  exact ⟨b, hb, b.portPt loc, by cases loc <;> simp, rfl⟩

theorem smm1TileAt_box_lt_bounds {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) {dx dy : ℕ}
    (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79)
    (hne : smm1BoxKindAt dx dy ≠ .ground) :
    (smmBoxOrigin b).1 + dx < (compileToSmm1 style prob).width ∧
    (smmBoxOrigin b).2 + dy < (compileToSmm1 style prob).height := by
  refine compileToSmm1_tileAt_not_ground_bounds (style := style) (prob := prob)
    (pt := ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy)) ?_
  rw [smm1TileAt_box_eq hb hdx1 hdx2 hdy1 hdy2]
  exact hne

theorem smm1TileAt_port_lt_bounds {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) (loc : IncDecNZPZLoc) :
    (smmPtCoord (b.portPt loc)).1 < (compileToSmm1 style prob).width ∧
    (smmPtCoord (b.portPt loc)).2 < (compileToSmm1 style prob).height :=
  compileToSmm1_tileAt_not_ground_bounds (style := style) (prob := prob)
    (pt := smmPtCoord (b.portPt loc)) (by rw [smm1TileAt_air_port hb loc]; intro h; cases h)

theorem smm1BoxKindAt_eq_ground_of_forall {dx dy : ℕ}
    (h : ∀ e ∈ smm1BoxOffsets, (e.1, e.2.1) ≠ (dx, dy)) :
    smm1BoxKindAt dx dy = .ground := by
  dsimp [smm1BoxKindAt]
  have hf : (smm1BoxOffsets.find? fun e => e.1 == dx && e.2.1 == dy) = none := by
    rw [List.find?_eq_none]
    intro e he hpred
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    exact h e he (Prod.ext hpred.1 hpred.2)
  rw [hf]; rfl

theorem smm1BoxKindAt_of_mem {dx dy : ℕ} {tk : Smm1TileKind}
    (hmem : (dx, dy, tk) ∈ smm1BoxOffsets) :
    smm1BoxKindAt dx dy = tk := by
  dsimp [smm1BoxKindAt]
  have hf : (smm1BoxOffsets.find? fun e => e.1 == dx && e.2.1 == dy) =
      some (dx, dy, tk) := by
    cases hf0 : smm1BoxOffsets.find? fun e => e.1 == dx && e.2.1 == dy with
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
        have heq : smm1BoxOffsets.idxOf e = smm1BoxOffsets.idxOf (dx, dy, tk) := by
          have h1 : (smm1BoxOffsets.map fun t => (t.1, t.2.1))[smm1BoxOffsets.idxOf e]? =
              some (dx, dy) := by
            rw [List.getElem?_map, List.getElem?_eq_getElem hi2, List.getElem_idxOf hi2]
            simp [he_pred.1, he_pred.2]
          have h2 :
              (smm1BoxOffsets.map fun t => (t.1, t.2.1))[smm1BoxOffsets.idxOf (dx, dy, tk)]? =
              some (dx, dy) := by
            rw [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem_idxOf hi1]
            rfl
          have hidx := List.nodup_iff_getElem?_ne_getElem?.1 smm1BoxOffsets_nodup
          by_contra hne
          rcases Nat.lt_trichotomy (smm1BoxOffsets.idxOf e)
              (smm1BoxOffsets.idxOf (dx, dy, tk)) with hlt | heq' | hlt
          · exact hidx _ _ hlt (by simp; omega) (h1.trans h2.symm)
          · exact hne heq'
          · exact hidx _ _ hlt (by simp; omega) (h2.trans h1.symm)
        calc e = smm1BoxOffsets[smm1BoxOffsets.idxOf e] := (List.getElem_idxOf hi2).symm
          _ = smm1BoxOffsets[smm1BoxOffsets.idxOf (dx, dy, tk)] := by simp only [heq]
          _ = (dx, dy, tk) := List.getElem_idxOf hi1
      rw [hsame]
  rw [hf]; rfl

theorem smm1BoxKindAt_air_of_mem {dx dy : ℕ} (hmem : (dx, dy, .air) ∈ smm1BoxOffsets) :
    smm1BoxKindAt dx dy = .air :=
  smm1BoxKindAt_of_mem hmem

end Smm1Helpers

section Smm1Completeness

/-- Good resting invariant for completeness: simulation of `(compileToPlanar prob).toReachProblem`
on `compileToSmm1 style prob` at any vertex `v` and register vector `qs`. -/
@[expose] def Smm1GoodRest (prob : ReachProblem ℕ IncDecNZPZLoc) (qs : List ℕ) (v : ℕ)
    (s : Smm1State) : Prop :=
  let L := compileToPlanar prob
  s.pTimer = 0 ∧
  s.pChamber = [] ∧
  s.bouncedGoomba = none ∧
  (∀ g ∈ s.goombas, ∃ b ∈ L.boxes, g = smm1CtrPos b) ∧
  (∀ k, ∀ hk : k < L.boxes.length, s.goombas.count (smm1CtrPos L.boxes[k]) = qs[k]?.getD 0) ∧
  ∃ p ∈ L.points, L.ptId p = v ∧ (s.px, s.py) = smmPtCoord p

theorem smm1_walkAirList {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {lvl : Smm1Level}
    (hlvl : lvl = compileToSmm1 style prob)
    {gs : List (ℕ × ℕ)} (hgs : ∀ g ∈ gs, ∃ b ∈ (compileToPlanar prob).boxes, g = smm1CtrPos b)
    (bg : Option (ℕ × ℕ)) (pts : List (ℕ × ℕ)) (p₀ : ℕ × ℕ)
    (hadj : ∀ i < pts.length, smmAdj (if i = 0 then p₀ else pts[i - 1]!) pts[i]! = true)
    (hair : ∀ pt ∈ pts, smm1TileAt lvl pt = .air ∧
      (smm1TileAt lvl (pt.1, pt.2 + 1) = .air ∨ smm1TileAt lvl (pt.1, pt.2 + 1) = .ground) ∧
      (smm1TileAt lvl (pt.1, pt.2 + 2) = .air ∨ smm1TileAt lvl (pt.1, pt.2 + 2) = .ground) ∧
      (∀ b ∈ (compileToPlanar prob).boxes, pt ≠ smm1CtrPos b) ∧
      (∀ b ∈ (compileToPlanar prob).boxes,
        pt ≠ ((smmBoxOrigin b).1 + 44, (smmBoxOrigin b).2 + 48)) ∧
      bg ≠ some (pt.1, pt.2 + 1))
    (hp₀_ow : ∀ p rest, pts = p :: rest →
      smm1OneWayOk (smm1TileAt lvl p₀) p₀.1 p₀.2 p.1 p.2 = true) :
    Smm1Reaches lvl
      ⟨p₀.1, p₀.2, gs, 0, [], bg⟩
      ⟨(pts.getLastD p₀).1, (pts.getLastD p₀).2, gs, 0, [], bg⟩ := by
  subst hlvl
  induction pts generalizing p₀ with
  | nil => exact smm1Reaches_refl _ _
  | cons p rest ih =>
    have hadj0 : smmAdj p₀ p = true := hadj 0 (by simp)
    obtain ⟨hp_air, hp_b1, hp_b2, hp_nctr, hp_ndec, hp_nbg⟩ := hair p (by simp)
    have hbd := compileToSmm1_tileAt_not_ground_bounds (style := style) (prob := prob)
      (pt := p) (by rw [hp_air]; intro h; cases h)
    have hng : p ∉ gs := fun hm => by
      rcases hgs p hm with ⟨b, hb, rfl⟩
      exact hp_nctr b hb rfl
    have ⟨hcbs, hspks⟩ := smm1TileAt_below_safe_of_air hp_b1 hp_b2
    have hdec0 : smm1StepDecFn (compileToSmm1 style prob).decChambers gs bg p₀.2 p.1 p.2 =
        (gs, bg) := by
      simp only [smm1StepDecFn_eq]
      have hnbg : (bg == some (p.1, p.2 + 1)) = false := by
        cases h : bg == some (p.1, p.2 + 1)
        · rfl
        · exfalso; rw [beq_iff_eq] at h; exact hp_nbg h
      rw [hnbg]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hf : ((compileToSmm1 style prob).decChambers.find? fun d =>
          d.hx == p.1 && d.hy == p.2 && p₀.2 == p.2 + 1) = none := by
        rw [List.find?_eq_none]
        intro d hd hpred
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        simp only [compileToSmm1_eq] at hd
        rw [List.mem_map] at hd
        rcases hd with ⟨b, hb, rfl⟩
        exact hp_ndec b hb (Prod.ext hpred.1.1.symm hpred.1.2.symm)
      rw [hf]
    have hstep : smm1StepBool (compileToSmm1 style prob)
        ⟨p₀.1, p₀.2, gs, 0, [], bg⟩ ⟨p.1, p.2, gs, 0, [], bg⟩ = true := by
      refine smm1StepBool_of_cand hadj0 hbd ?_ ?_ ?_ (hp₀_ow p rest rfl) ?_ hng ?_ ?_ ?_
      · simp [smm1TileSolid_eq, hp_air]
      · simp [hp_air]
      · simp [hp_air]
      · simp [smm1OneWayOk_eq, hp_air]
      · exact fun h => absurd h hcbs
      · exact fun h => absurd h hspks
      · simp [hdec0, smm1StepIncFn_eq, hp_air]
    have htail := ih p
      (fun i hi => by
        cases i with
        | zero => simpa using hadj 1 (by simp at hi ⊢; omega)
        | succ j => simpa [Nat.add_sub_cancel] using hadj (j + 2) (by simp at hi ⊢; omega))
      (fun pt hpt => hair pt (by simp [hpt]))
      (fun q r _ => by simp [smm1OneWayOk_eq, hp_air])
    have hlast : (p :: rest).getLastD p₀ = rest.getLastD p := by cases rest <;> rfl
    rw [hlast]
    exact smm1Reaches_trans (smm1Reaches_step hstep) htail

theorem smm1_box_air_conds {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) {dx dy : ℕ}
    (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79)
    (hself : (dx, dy, .air) ∈ smm1BoxOffsets)
    (hb1 : smm1BoxKindAt dx (dy + 1) = .air ∨ smm1BoxKindAt dx (dy + 1) = .ground)
    (hb2 : smm1BoxKindAt dx (dy + 2) = .air ∨ smm1BoxKindAt dx (dy + 2) = .ground)
    (hdy_b1 : dy + 1 ≤ 79) (hdy_b2 : dy + 2 ≤ 79)
    (hnctr : dx ≠ 32 ∨ dy ≠ 40) (hndec : dx ≠ 44 ∨ dy ≠ 48) :
    let pt := ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy)
    smm1TileAt (compileToSmm1 style prob) pt = .air ∧
    (smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 1) = .air ∨
      smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 1) = .ground) ∧
    (smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 2) = .air ∨
      smm1TileAt (compileToSmm1 style prob) (pt.1, pt.2 + 2) = .ground) ∧
    (∀ b' ∈ (compileToPlanar prob).boxes, pt ≠ smm1CtrPos b') ∧
    (∀ b' ∈ (compileToPlanar prob).boxes,
      pt ≠ ((smmBoxOrigin b').1 + 44, (smmBoxOrigin b').2 + 48)) := by
  have hopen : inBoxOpenInterior b ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
    rw [inBoxOpenInterior_eq, decide_eq_true_eq]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega
  refine ⟨smm1TileAt_box hb hself, ?_, ?_, ?_, ?_⟩
  · have h1 := smm1TileAt_box_eq (style := style) hb hdx1 hdx2 (by omega) hdy_b1
    simpa [Nat.add_assoc] using h1 ▸ hb1
  · have h2 := smm1TileAt_box_eq (style := style) hb hdx1 hdx2 (by omega) hdy_b2
    simpa [Nat.add_assoc] using h2 ▸ hb2
  · intro b' hb' heq
    have hc := inBoxOpenInterior_implies_closed hopen
    have hc' : inBoxClosed b' ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
      rw [heq, inBoxClosed_eq_true]; simp only [smm1CtrPos_eq, smmScale_eq]; omega
    by_cases hbb : b = b'
    · subst hbb; simp only [smm1CtrPos_eq, smmBoxOrigin_eq] at heq; have := Prod.mk.inj heq; omega
    · exact inBoxClosed_disjoint hb hb' hbb hc hc'
  · intro b' hb' heq
    have hc := inBoxOpenInterior_implies_closed hopen
    have hc' : inBoxClosed b' ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
      rw [heq, inBoxClosed_eq_true]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega
    by_cases hbb : b = b'
    · subst hbb; simp only [smmBoxOrigin_eq] at heq; have := Prod.mk.inj heq; omega
    · exact inBoxClosed_disjoint hb hb' hbb hc hc'

theorem smm1_boxStep_single {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes)
    {s₀ s₁ : Smm1State} {dx dy : ℕ}
    (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79)
    (hadj : smmAdj (s₀.px, s₀.py) ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true)
    (hsolid : smm1TileSolid s₀.px s₀.py s₀.pTimer
      ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) (smm1BoxKindAt dx dy) = false)
    (hns : smm1BoxKindAt dx dy ≠ .spike)
    (hsemi : (smm1BoxKindAt dx dy = .semisolid ∨ smm1BoxKindAt dx dy = .trackPlatform) →
      (smmBoxOrigin b).2 + dy ≠ s₀.py + 1)
    (how1 : smm1OneWayOk (smm1TileAt (compileToSmm1 style prob) (s₀.px, s₀.py))
      s₀.px s₀.py ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy) = true)
    (how2 : smm1OneWayOk (smm1BoxKindAt dx dy)
      s₀.px s₀.py ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy) = true)
    (hng : ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) ∉ s₀.goombas)
    (hcbs : (smm1TileAt (compileToSmm1 style prob)
        ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1) = .coin ∨
      smm1TileAt (compileToSmm1 style prob)
        ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1) = .brick) →
      smm1TileSolid s₀.px s₀.py s₀.pTimer
        ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1)
        (smm1TileAt (compileToSmm1 style prob)
          ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1)) = true)
    (hspks : (smm1TileAt (compileToSmm1 style prob)
        ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1) = .spike ∨
      (smm1TileAt (compileToSmm1 style prob)
          ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1) = .air ∧
        smm1TileAt (compileToSmm1 style prob)
          ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 2) = .spike)) →
      s₀.bouncedGoomba = some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1))
    (hstate :
      let nx := (smmBoxOrigin b).1 + dx
      let ny := (smmBoxOrigin b).2 + dy
      let decRes := smm1StepDecFn (compileToSmm1 style prob).decChambers
        s₀.goombas s₀.bouncedGoomba s₀.py nx ny
      let incRes := smm1StepIncFn (compileToSmm1 style prob).incChambers
        (smm1BoxKindAt dx dy) s₀.pTimer s₀.pChamber decRes.1 nx ny
      s₁.px = nx ∧ s₁.py = ny ∧ s₁.goombas = incRes.2.2 ∧
      s₁.pTimer = incRes.1 ∧ s₁.pChamber = incRes.2.1 ∧ s₁.bouncedGoomba = decRes.2) :
    smm1StepBool (compileToSmm1 style prob) s₀ s₁ = true := by
  have htk := smm1TileAt_box_eq (style := style) hb hdx1 hdx2 hdy1 hdy2
  have hlt := compileToSmm1_tileAt_not_ground_bounds (style := style) (prob := prob) (by
    rw [htk]; intro hbad
    have : smm1TileSolid s₀.px s₀.py s₀.pTimer
        ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) .ground = false := hbad ▸ hsolid
    simp [smm1TileSolid_eq] at this)
  refine smm1StepBool_of_cand hadj hlt (htk ▸ hsolid) (htk ▸ hns) ?_ how1 ?_ hng hcbs hspks ?_
  · rw [htk]; exact hsemi
  · rw [htk]; exact how2
  · rw [htk]; exact hstate

theorem smm1_boxStep_plain {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes)
    {px₀ py₀ : ℕ} {gs : List (ℕ × ℕ)} {bg : Option (ℕ × ℕ)} {dx dy : ℕ}
    (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79)
    (hdy_b1 : dy + 1 ≤ 79) (hdy_b2 : dy + 2 ≤ 79)
    (hadj : smmAdj (px₀, py₀) ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true)
    (hsolid : smm1TileSolid px₀ py₀ 0
      ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) (smm1BoxKindAt dx dy) = false)
    (hns : smm1BoxKindAt dx dy ≠ .spike)
    (hnps : smm1BoxKindAt dx dy ≠ .pSwitchTrigger)
    (hsemi : (smm1BoxKindAt dx dy = .semisolid ∨ smm1BoxKindAt dx dy = .trackPlatform) →
      (smmBoxOrigin b).2 + dy ≠ py₀ + 1)
    (how1 : smm1OneWayOk (smm1TileAt (compileToSmm1 style prob) (px₀, py₀))
      px₀ py₀ ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy) = true)
    (how2 : smm1OneWayOk (smm1BoxKindAt dx dy)
      px₀ py₀ ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy) = true)
    (hng : ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) ∉ gs)
    (hnbg : bg ≠ some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1))
    (hndec : dx ≠ 44 ∨ dy ≠ 48 ∨ py₀ ≠ (smmBoxOrigin b).2 + dy + 1)
    (hcbs : (smm1BoxKindAt dx (dy + 1) = .coin ∨ smm1BoxKindAt dx (dy + 1) = .brick) →
      smm1TileSolid px₀ py₀ 0
        ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1)
        (smm1BoxKindAt dx (dy + 1)) = true)
    (hspks : (smm1BoxKindAt dx (dy + 1) = .spike ∨
        (smm1BoxKindAt dx (dy + 1) = .air ∧ smm1BoxKindAt dx (dy + 2) = .spike)) →
      bg = some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1)) :
    smm1StepBool (compileToSmm1 style prob) ⟨px₀, py₀, gs, 0, [], bg⟩
      ⟨(smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy, gs, 0, [], bg⟩ = true := by
  have hb1 := smm1TileAt_box_eq (style := style) hb hdx1 hdx2 (by omega) hdy_b1
  have hb2 := smm1TileAt_box_eq (style := style) hb hdx1 hdx2 (by omega) hdy_b2
  rw [← Nat.add_assoc] at hb1 hb2
  refine smm1_boxStep_single hb hdx1 hdx2 hdy1 hdy2 hadj hsolid hns hsemi how1 how2 hng
    (by simpa [hb1] using hcbs) (by simpa [hb1, hb2] using hspks) ?_
  have hnbg_f : (bg == some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1)) = false := by
    cases h : bg == some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1)
    · rfl
    · exfalso; rw [beq_iff_eq] at h; exact hnbg h
  have hf_dec : ((compileToSmm1 style prob).decChambers.find? fun d =>
      d.hx == (smmBoxOrigin b).1 + dx && d.hy == (smmBoxOrigin b).2 + dy &&
      py₀ == (smmBoxOrigin b).2 + dy + 1) = none := by
    rw [List.find?_eq_none]
    intro d hd hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    simp only [compileToSmm1_eq] at hd; rw [List.mem_map] at hd
    rcases hd with ⟨bx, hbx, rfl⟩
    have hopen : inBoxOpenInterior b ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
      rw [inBoxOpenInterior_eq, decide_eq_true_eq]
      simp only [smmBoxOrigin_eq, smmScale_eq]; omega
    have hopenx : inBoxOpenInterior bx ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) =
        true := by
      rw [← hp.1.1, ← hp.1.2, inBoxOpenInterior_eq, decide_eq_true_eq]
      simp only [smmBoxOrigin_eq, smmScale_eq]; omega
    have hbeq : b = bx := by
      by_contra hne
      exact inBoxClosed_disjoint hb hbx hne
        (inBoxOpenInterior_implies_closed hopen) (inBoxOpenInterior_implies_closed hopenx)
    subst hbeq; simp only [smmBoxOrigin_eq] at hp hndec; omega
  have hnps_b : (smm1BoxKindAt dx dy == .pSwitchTrigger) = false := by
    cases h : smm1BoxKindAt dx dy == .pSwitchTrigger
    · rfl
    · exfalso; rw [beq_iff_eq] at h; exact hnps h
  simp [smm1StepDecFn_eq, hnbg_f, hf_dec, smm1StepIncFn_eq, hnps_b]

theorem smm1_wire_traverse {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {w : List (ℕ × ℕ)}
    (hw : w ∈ (compileToPlanar prob).wires) {a b : ℕ × ℕ} (hab : wireEndsOf w = some (a, b))
    {gs : List (ℕ × ℕ)} (hgs : ∀ g ∈ gs, ∃ bx ∈ (compileToPlanar prob).boxes, g = smm1CtrPos bx) :
    Smm1Reaches (compileToSmm1 style prob)
      ⟨(smmPtCoord a).1, (smmPtCoord a).2, gs, 0, [], none⟩
      ⟨(smmPtCoord b).1, (smmPtCoord b).2, gs, 0, [], none⟩ := by
  have hv := compileToPlanar_isValid prob
  simp only [PlanarLayout.isValid_eq] at hv; simp only [Bool.and_eq_true] at hv
  have hvw := List.all_eq_true.1 hv.1.1.1.2 w hw
  have hsp := smmWirePath_spec hvw hab
  have ha_air : smm1TileAt (compileToSmm1 style prob) (smmPtCoord a) = .air := by
    cases hhd : w.head? with
    | none =>
      simp only [wireEndsOf_eq] at hab; rw [hhd] at hab; cases hab
    | some hd =>
      simp only [wireEndsOf_eq] at hab; rw [hhd] at hab
      cases htl : w[w.length - 1]? <;> rw [htl] at hab
      · cases hab
      · simp only [Option.some.injEq, Prod.mk.injEq] at hab
        exact smm1TileAt_air_wirePt hw (by simp only [smm1WireTiles_eq]; rw [hhd]; simp [hab.1])
  have hwalk := smm1_walkAirList (style := style) rfl hgs none (smmWirePath w) (smmPtCoord a)
    hsp.1 ?_ (fun _ _ _ => by simp [smm1OneWayOk_eq, ha_air])
  · have hlast : smmPtCoord b = (smmWirePath w).getLastD (smmPtCoord a) := hsp.2.2.symm
    rw [hlast]
    exact hwalk
  · intro pt hpt
    have hon := hsp.2.1 pt hpt
    have hout : ∀ bx ∈ (compileToPlanar prob).boxes, inBoxOpenInterior bx pt = false :=
      fun bx hbx => validWire_no_boxOpenInterior hw hon bx hbx
    obtain ⟨hb1, hb2⟩ := smm1TileAt_below_safe_of_outside (style := style) hout
    refine ⟨?_, hb1, hb2, ?_, ?_, by simp⟩
    · cases hhd : w.head? with
      | none =>
        simp only [wireEndsOf_eq] at hab; rw [hhd] at hab; cases hab
      | some hd =>
        exact smm1TileAt_air_wirePt hw (by
          simp only [smm1WireTiles_eq]; rw [hhd]; exact List.mem_map.2 ⟨pt, by simp [hpt], rfl⟩)
    · intro bx hbx heq
      have hin := hout bx hbx
      rw [inBoxOpenInterior_eq_false] at hin
      apply hin
      rw [heq]; simp only [smm1CtrPos_eq, smmScale_eq]; omega
    · intro bx hbx heq
      have hin := hout bx hbx
      rw [inBoxOpenInterior_eq_false] at hin
      apply hin
      rw [heq]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega


theorem getLastD_mem_of_ne_nil {α : Type} {l : List α} (hne : l ≠ []) (d : α) :
    l.getLastD d ∈ l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil a t),
      List.getLast_mem]

theorem getLastD_append_singleton {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l generalizing d with
  | nil => rfl
  | cons a t ih =>
    have hl : (a :: (t ++ [x])).getLastD d = (t ++ [x]).getLastD a := by
      cases h : t ++ [x] <;> [cases t <;> simp at h; rfl]
    rw [List.cons_append, hl]
    exact ih a

theorem map_range_getLastD {α : Type} (n : ℕ) (hn : 0 < n) (f : ℕ → α) (d : α) :
    ((List.range n).map f).getLastD d = f (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [List.range_succ, List.map_append, List.map_singleton, getLastD_append_singleton]
    rfl

theorem smm1_not_goomba {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes) (gs0 : List (ℕ × ℕ)) (dx dy : ℕ)
    (hgs0 : ∀ g ∈ gs0, ∃ bx ∈ (compileToPlanar prob).boxes, g = smm1CtrPos bx)
    (hne : dx ≠ 32 ∨ dy ≠ 40)
    (hdx1 : 1 ≤ dx := by omega) (hdx2 : dx ≤ 79 := by omega)
    (hdy1 : 1 ≤ dy := by omega) (hdy2 : dy ≤ 79 := by omega) :
    ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) ∉ gs0 := by
  intro hm
  rcases hgs0 _ hm with ⟨bx, hbx, heq⟩
  have ho : inBoxOpenInterior b ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
    rw [inBoxOpenInterior_eq, decide_eq_true_eq]; simp only [smmBoxOrigin_eq, smmScale_eq]; omega
  have hox : inBoxOpenInterior bx ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true := by
    rw [heq, inBoxOpenInterior_eq, decide_eq_true_eq]; simp only [smm1CtrPos_eq, smmScale_eq]; omega
  have hbb : b = bx := by
    by_contra hnb
    exact inBoxClosed_disjoint hb hbx hnb
      (inBoxOpenInterior_implies_closed ho) (inBoxOpenInterior_implies_closed hox)
  subst hbb; simp only [smmBoxOrigin_eq, smm1CtrPos_eq, smmScale_eq] at heq; have :=
    Prod.mk.inj heq; omega

theorem smm1_dec_none {style : SmmNormalStyle} {prob : ReachProblem ℕ IncDecNZPZLoc}
    {b : PlanarBox} (hb : b ∈ (compileToPlanar prob).boxes) (dx dy py : ℕ)
    (hcond : dx ≠ 44 ∨ dy ≠ 48 ∨ py ≠ (smmBoxOrigin b).2 + dy + 1)
    (hdx1 : 1 ≤ dx := by omega) (hdx2 : dx ≤ 79 := by omega)
    (hdy1 : 1 ≤ dy := by omega) (hdy2 : dy ≤ 79 := by omega) :
    ((compileToSmm1 style prob).decChambers.find? fun d =>
      d.hx == (smmBoxOrigin b).1 + dx && d.hy == (smmBoxOrigin b).2 + dy &&
      py == (smmBoxOrigin b).2 + dy + 1) = none := by
  rw [List.find?_eq_none]
  intro d hd hpred
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  simp only [compileToSmm1_eq] at hd; rw [List.mem_map] at hd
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

theorem smm1_boxStep_plain_tk {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes)
    (tk tk1 tk2 : Smm1TileKind)
    {px₀ py₀ dx dy : ℕ} {gs : List (ℕ × ℕ)} {bg : Option (ℕ × ℕ)}
    (htk : smm1BoxKindAt dx dy = tk)
    (htk1 : smm1BoxKindAt dx (dy + 1) = tk1)
    (htk2 : smm1BoxKindAt dx (dy + 2) = tk2)
    (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79)
    (hdy_b1 : dy + 1 ≤ 79) (hdy_b2 : dy + 2 ≤ 79)
    (hadj : smmAdj (px₀, py₀) ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true)
    (hsolid : smm1TileSolid px₀ py₀ 0 ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) tk = false)
    (hns : tk ≠ .spike) (hnps : tk ≠ .pSwitchTrigger)
    (hsemi : (tk = .semisolid ∨ tk = .trackPlatform) → (smmBoxOrigin b).2 + dy ≠ py₀ + 1)
    (how1 : smm1OneWayOk (smm1TileAt (compileToSmm1 style prob) (px₀, py₀))
      px₀ py₀ ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy) = true)
    (how2 : smm1OneWayOk tk px₀ py₀ ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy) = true)
    (hng : ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) ∉ gs)
    (hnbg : bg ≠ some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1))
    (hndec : dx ≠ 44 ∨ dy ≠ 48 ∨ py₀ ≠ (smmBoxOrigin b).2 + dy + 1)
    (hcbs : (tk1 = .coin ∨ tk1 = .brick) →
      smm1TileSolid px₀ py₀ 0 ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1) tk1 = true)
    (hspks : (tk1 = .spike ∨ (tk1 = .air ∧ tk2 = .spike)) →
      bg = some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1)) :
    smm1StepBool (compileToSmm1 style prob) ⟨px₀, py₀, gs, 0, [], bg⟩
      ⟨(smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy, gs, 0, [], bg⟩ = true :=
  smm1_boxStep_plain hb hdx1 hdx2 hdy1 hdy2 hdy_b1 hdy_b2 hadj
    (htk ▸ hsolid) (htk ▸ hns) (htk ▸ hnps) (htk ▸ hsemi) how1 (htk ▸ how2) hng hnbg hndec
    (htk1 ▸ hcbs) (htk1 ▸ htk2 ▸ hspks)

theorem smm1_boxStep_single_tk {style : SmmNormalStyle}
    {prob : ReachProblem ℕ IncDecNZPZLoc} {b : PlanarBox}
    (hb : b ∈ (compileToPlanar prob).boxes)
    (tk : Smm1TileKind)
    {px₀ py₀ dx dy pt₀ pt₁ : ℕ} {gs gs' : List (ℕ × ℕ)} {pch pch' : List (ℕ × ℕ)}
    {bg bg' : Option (ℕ × ℕ)}
    (htk : smm1BoxKindAt dx dy = tk)
    (hdx1 : 1 ≤ dx) (hdx2 : dx ≤ 79) (hdy1 : 1 ≤ dy) (hdy2 : dy ≤ 79)
    (hadj : smmAdj (px₀, py₀) ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) = true)
    (hsolid : smm1TileSolid px₀ py₀ pt₀
      ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) tk = false)
    (hns : tk ≠ .spike)
    (hsemi : (tk = .semisolid ∨ tk = .trackPlatform) → (smmBoxOrigin b).2 + dy ≠ py₀ + 1)
    (how1 : smm1OneWayOk (smm1TileAt (compileToSmm1 style prob) (px₀, py₀))
      px₀ py₀ ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy) = true)
    (how2 : smm1OneWayOk tk px₀ py₀ ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy) = true)
    (hng : ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy) ∉ gs)
    (hcbs : (smm1TileAt (compileToSmm1 style prob)
        ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1) = .coin ∨
      smm1TileAt (compileToSmm1 style prob)
        ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1) = .brick) →
      smm1TileSolid px₀ py₀ pt₀ ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1)
        (smm1TileAt (compileToSmm1 style prob)
          ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1)) = true)
    (hspks : (smm1TileAt (compileToSmm1 style prob)
        ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1) = .spike ∨
      (smm1TileAt (compileToSmm1 style prob)
          ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1) = .air ∧
        smm1TileAt (compileToSmm1 style prob)
          ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 2) = .spike)) →
      bg = some ((smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy + 1))
    (hstate :
      let decRes := smm1StepDecFn (compileToSmm1 style prob).decChambers gs bg py₀
        ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy)
      let incRes := smm1StepIncFn (compileToSmm1 style prob).incChambers tk
        pt₀ pch decRes.1 ((smmBoxOrigin b).1 + dx) ((smmBoxOrigin b).2 + dy)
      gs' = incRes.2.2 ∧ pt₁ = incRes.1 ∧ pch' = incRes.2.1 ∧ bg' = decRes.2) :
    smm1StepBool (compileToSmm1 style prob) ⟨px₀, py₀, gs, pt₀, pch, bg⟩
      ⟨(smmBoxOrigin b).1 + dx, (smmBoxOrigin b).2 + dy, gs', pt₁, pch', bg'⟩ = true :=
  smm1_boxStep_single hb hdx1 hdx2 hdy1 hdy2 hadj (htk ▸ hsolid) (htk ▸ hns) (htk ▸ hsemi)
    how1 (htk ▸ how2) hng hcbs hspks
    (htk ▸ ⟨rfl, rfl, hstate.1, hstate.2.1, hstate.2.2.1, hstate.2.2.2⟩)

theorem count_flatMap_replicate_ctrPos :
    ∀ (bs : List PlanarBox), bs.Nodup →
      (∀ b₁ ∈ bs, ∀ b₂ ∈ bs, smm1CtrPos b₁ = smm1CtrPos b₂ → b₁ = b₂) →
      ∀ (k : ℕ) (_hk : k < bs.length),
      (bs.flatMap fun b => List.replicate b.init (smm1CtrPos b)).count (smm1CtrPos bs[k]) =
        bs[k].init := by
  intro bs
  induction bs with
  | nil => intro _ _ k hk; simp at hk
  | cons b rest ih =>
    intro hnd hinj k hk
    simp only [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.count_append]
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, List.count_replicate, beq_self_eq_true, ↓reduceIte]
      have h0 : (rest.flatMap fun bx => List.replicate bx.init (smm1CtrPos bx)).count
          (smm1CtrPos b) = 0 := by
        rw [List.count_eq_zero]
        intro hm
        rw [List.mem_flatMap] at hm
        rcases hm with ⟨bx, hbx, hrep⟩
        have heq := List.eq_of_mem_replicate hrep
        have hbb := hinj bx (by simp [hbx]) b (by simp) heq.symm
        subst hbb
        exact hnd.1 hbx
      omega
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      simp only [List.getElem_cons_succ]
      have hne : smm1CtrPos b ≠ smm1CtrPos rest[k'] := fun heq => by
        have hbb := hinj b (by simp) rest[k'] (by simp [List.getElem_mem]) heq
        subst hbb
        exact hnd.1 (List.getElem_mem hk')
      have hc0 : (List.replicate b.init (smm1CtrPos b)).count (smm1CtrPos rest[k']) = 0 := by
        simp [List.count_replicate, hne]
      rw [hc0, Nat.zero_add]
      exact ih hnd.2 (fun b₁ h₁ b₂ h₂ => hinj b₁ (by simp [h₁]) b₂ (by simp [h₂])) k' hk'

end Smm1Completeness

end Papers.arxiv_2405_10546
