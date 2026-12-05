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

public import Papers.arxiv_2405_10546.IntervalTheorem
public import Papers.arxiv_2405_10546.NSMBDec
public import Papers.arxiv_2405_10546.NSMBSoundness

/-!
# New Super Mario Bros. Series RE-Completeness (Section 3, Theorem 3.1)

This module proves completeness (`compileToNsmb_complete`) of `compileToNsmb` by simulating each
`SystemStep` of `incDecNZPZInterval 1 2 1 2` on `GoodRest` states, combines it with
`compileToNsmb_sound`, and derives **Theorem 3.1** (`nsmbReachable_reComplete`).
-/

public section

namespace Papers.arxiv_2405_10546

section NsmbMainTheorem

private theorem list_set_getElem?_self {α : Type*} (l : List α) {k : ℕ} {a : α}
    (h : l[k]? = some a) : l.set k a = l := by
  have hk : k < l.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  have ha : l[k] = a := by
    rw [List.getElem?_eq_getElem hk] at h
    exact Option.some.inj h
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  by_cases hik : i = k
  · subst hik; simp [ha]
  · simp [List.getElem_set_ne (Ne.symm hik)]

/-- Any single step of an `Inc[1,2]-DecNZ[1,2]-PZ` system can be simulated by a valid trace
preserving `GoodRest` in `compileToNsmb game prob`. -/
theorem nsmb_step_simulate (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc)
    (qs qs' : List ℕ) (v v' : ℕ) (s : NsmbState)
    (hr : GoodRest prob qs v s)
    (hst : SystemStep (incDecNZPZInterval 1 2 1 2) prob.system ⟨qs, v⟩ ⟨qs', v'⟩) :
    ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob) s s' ∧ GoodRest prob qs' v' s' := by
  cases hst with
  | wireFwd he =>
    obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.1 he
    exact nsmb_traverseEdge game prob qs s m _ _ hm (Or.inl ⟨hmeq ▸ rfl, hmeq ▸ rfl⟩) hr
  | wireBwd he =>
    obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.1 he
    exact nsmb_traverseEdge game prob qs s m _ _ hm (Or.inr ⟨hmeq ▸ rfl, hmeq ▸ rfl⟩) hr
  | gadget hgk hsk hg =>
    rename_i k g a b q r
    have hk : k < prob.system.gadgets.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgk
      cases hgk
    have hgeq : prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩ = g := by rw [hgk]; rfl
    have hqeq : qs[k]?.getD 0 = q := by rw [hsk]; rfl
    cases hg with
    | inc q' i hia hib =>
      have hi12 : i = 1 ∨ i = 2 := by omega
      have hr0 : GoodRest prob qs
          ((prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx 0)) s := by
        simpa [hgeq, nsmbPortOfIdx_eq] using hr
      obtain ⟨s1, hr1, hx1, hy1, hg1, hev1⟩ := nsmb_traversePortDown game prob qs s k 0 hk
        (Or.inl rfl) hr0
      simp only [nsmbGadPortGx_eq, nsmbGadPortY_eq] at hx1 hy1
      obtain ⟨s2, hr2, hx2, hy2, hg2, hev2⟩ := nsmb_traverseInc game prob qs s1 k i hk hi12
        hx1 hy1 hg1 hev1
      obtain ⟨s3, hr3, hr3_rest⟩ := nsmb_traversePortUp game prob (qs.set k (q + i)) s2 k 1 hk
        (Or.inl rfl) (by simpa [nsmbGadPortGx_eq] using hx2) (by simpa [nsmbGadPortY_eq] using hy2)
        (by simpa [hqeq] using hg2) (by simpa [hqeq] using hev2)
      refine ⟨s3, nsmbReaches_trans hr1 (nsmbReaches_trans hr2 hr3), ?_⟩
      simpa [hgeq, nsmbPortOfIdx_eq] using hr3_rest
    | decNZ q' i hic hid hiq =>
      have hi12 : i = 1 ∨ i = 2 := by omega
      have hle : i ≤ qs[k]?.getD 0 := by rw [hqeq]; exact hiq
      have hr4 : GoodRest prob qs
          ((prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx 4)) s := by
        simpa [hgeq, nsmbPortOfIdx_eq] using hr
      obtain ⟨s1, hr1, hx1, hy1, hg1, hev1⟩ := nsmb_traversePortDown game prob qs s k 4 hk
        (Or.inr (Or.inr rfl)) hr4
      simp only [nsmbGadPortGx_eq, nsmbGadPortY_eq] at hx1 hy1
      obtain ⟨s2, hr2, hx2, hy2, hg2, hev2⟩ := nsmb_traverseDecNZ game prob qs s1 k i hk hi12
        hle hx1 hy1 hg1 hev1
      obtain ⟨s3, hr3, hr3_rest⟩ := nsmb_traversePortUp game prob (qs.set k (q - i)) s2 k 5 hk
        (Or.inr (Or.inr rfl)) (by simpa [nsmbGadPortGx_eq] using hx2)
        (by simpa [nsmbGadPortY_eq] using hy2) (by simpa [hqeq] using hg2)
        (by simpa [hqeq] using hev2)
      refine ⟨s3, nsmbReaches_trans hr1 (nsmbReaches_trans hr2 hr3), ?_⟩
      simpa [hgeq, nsmbPortOfIdx_eq] using hr3_rest
    | pz =>
      have hz : qs[k]?.getD 0 = 0 := hqeq
      have hset0 : qs.set k 0 = qs := list_set_getElem?_self qs hsk
      have hr2p : GoodRest prob qs
          ((prob.system.gadgets[k]?.getD ⟨0, fun _ => 0⟩).port (nsmbPortOfIdx 2)) s := by
        simpa [hgeq, nsmbPortOfIdx_eq] using hr
      obtain ⟨s1, hr1, hx1, hy1, hg1, hev1⟩ := nsmb_traversePortDown game prob qs s k 2 hk
        (Or.inr (Or.inl rfl)) hr2p
      simp only [nsmbGadPortGx_eq, nsmbGadPortY_eq] at hx1 hy1
      obtain ⟨s2, hr2, hx2, hy2, hg2, hev2⟩ := nsmb_traversePZ game prob qs s1 k hk hz
        hx1 hy1 hg1 hev1
      obtain ⟨s3, hr3, hr3_rest⟩ := nsmb_traversePortUp game prob qs s2 k 3 hk
        (Or.inr (Or.inl rfl)) (by simpa [nsmbGadPortGx_eq] using hx2)
        (by simpa [nsmbGadPortY_eq] using hy2) hg2 hev2
      refine ⟨s3, nsmbReaches_trans hr1 (nsmbReaches_trans hr2 hr3), ?_⟩
      simpa [hgeq, nsmbPortOfIdx_eq, hset0] using hr3_rest

/-- Completeness of `compileToNsmb`: if the input `Inc[1,2]-DecNZ[1,2]-PZ` problem is reachable,
then the compiled NSMB level is goal-reachable. -/
theorem compileToNsmb_complete (game : NsmbGame) (prob : ReachProblem ℕ IncDecNZPZLoc) :
    GadgetReach (incDecNZPZInterval 1 2 1 2) prob →
    NsmbReachable game (compileToNsmb game prob) := by
  rintro ⟨qs, hre⟩
  suffices h : ∀ c : SysConfig ℕ,
      SysReaches (incDecNZPZInterval 1 2 1 2) prob.system
        (prob.system.initConfig prob.start) c →
      ∃ s' : NsmbState, NsmbReaches (compileToNsmb game prob)
        (nsmbInitState (compileToNsmb game prob)) s' ∧
        GoodRest prob c.states c.loc s' by
    obtain ⟨s', ⟨tr, hval, hlast⟩, hrest⟩ := h ⟨qs, prob.goal⟩ hre
    refine ⟨rfl, tr, hval, ?_⟩
    rw [hlast]
    exact ⟨hrest.2.2.1, hrest.2.2.2.1⟩
  intro c hc
  induction hc with
  | refl =>
    exact ⟨nsmbInitState (compileToNsmb game prob), nsmbReaches_refl _ _, goodRest_init game prob⟩
  | @tail c₁ c₂ _ hstep ih =>
    rcases ih with ⟨s₁, hr₁, hrest₁⟩
    rcases c₁ with ⟨qs₁, v₁⟩
    rcases c₂ with ⟨qs₂, v₂⟩
    obtain ⟨s₂, hr₂, hrest₂⟩ := nsmb_step_simulate game prob qs₁ qs₂ v₁ v₂ s₁ hrest₁ hstep
    exact ⟨s₂, nsmbReaches_trans hr₁ hr₂, hrest₂⟩

/-- **Theorem 3.1 (`arXiv:2405.10546`)**: For every game in the
*New Super Mario Bros.* series (`NsmbGame`: NSMB DS, NSMB Wii, NSMB U, NSMB 2), level
reachability (`NsmbReachable game`) is RE-complete. -/
theorem nsmbReachable_reComplete (game : NsmbGame) : REComplete (NsmbReachable game) :=
  REComplete.of_reducible
    (incDecNZPZIntervalReach_reComplete 1 2 1 2 (by decide) (by decide) (by decide) (by decide))
    ⟨compileToNsmb game, (primrec_compileToNsmb game).to_comp, fun prob =>
      ⟨compileToNsmb_complete game prob, compileToNsmb_sound game prob⟩⟩
    (nsmbReachable_rePred game)

end NsmbMainTheorem

end Papers.arxiv_2405_10546
