module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cashous Bortner, John Gilliana, Dev Patel,
   Zaia Tamras, "Graph-Based Proofs of Indistinguishability of Linear Compartmental Models",
   arXiv:2412.01135, https://arxiv.org/abs/2412.01135. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01135.PathParams

/-!
# Incoming-Forest Classifications and Elementary-Symmetric Sums for Skeletal Path Models

Combinatorial incoming-forest partitions and subset elementary-symmetric productivity identities for
single-leak and return-cycle skeletal path models from Cashous Bortner, John Gilliana, Dev Patel,
and Zaia Tamras, *Graph-Based Proofs of Indistinguishability of Linear Compartmental Models*
(`arXiv:2412.01135`, submitted 2024-12-02).

## Main declarations

- `Papers.arxiv_2412_01135.LinearCompartmentalModel.isForest_restrictGraph_pathLeakModel`,
  `LinearCompartmentalModel.isIncomingForest_pathLeakModel_iff`,
  `LinearCompartmentalModel.sum_incomingForests_pathLeakModel`,
  `LinearCompartmentalModel.incomingForests_card_pathLeakModel_eq_empty`,
  `LinearCompartmentalModel.sum_incomingForests_card_pathLeakModel_eq_zero`,
  `LinearCompartmentalModel.associatedGraphStar_pathLeakModel_eq`,
  `LinearCompartmentalModel.sum_incomingForestsPath_pathLeakModel`,
  `LinearCompartmentalModel.sum_incomingForestsPath_pathLeakModel_pred`,
  `LinearCompartmentalModel.incomingForestsPath_pathLeakModel_eq_empty_of_lt`,
  `LinearCompartmentalModel.sum_incomingForestsPath_pathLeakModel_eq_zero_of_lt`
- `Papers.arxiv_2412_01135.LinearCompartmentalModel.outdeg_le_one_pathCycleModel`,
  `LinearCompartmentalModel.isIncomingForest_pathCycleModel_iff`,
  `LinearCompartmentalModel.sum_incomingForests_pathCycleModel`,
  `LinearCompartmentalModel.incomingForests_card_pathCycleModel_eq_empty`,
  `LinearCompartmentalModel.sum_incomingForests_card_pathCycleModel_eq_zero`,
  `LinearCompartmentalModel.associatedGraphStar_pathCycleModel_adj`,
  `LinearCompartmentalModel.sum_incomingForestsPath_pathCycleModel`,
  `LinearCompartmentalModel.sum_incomingForestsPath_pathCycleModel_pred`,
  `LinearCompartmentalModel.incomingForestsPath_pathCycleModel_eq_empty_of_lt`,
  `LinearCompartmentalModel.sum_incomingForestsPath_pathCycleModel_eq_zero_of_lt`

## Source correspondence

- `indist-ug.tex`:
  - Proposition 3.1: `isIncomingForest_pathLeakModel_iff`,
    `sum_incomingForests_pathLeakModel`, `sum_incomingForestsPath_pathLeakModel`.
  - Proposition 3.3: `isIncomingForest_pathCycleModel_iff`,
    `sum_incomingForests_pathCycleModel`, `sum_incomingForestsPath_pathCycleModel`.

## Formalization Notes

- None in these incoming-forest classifications.
-/

public section

open scoped BigOperators Graph

namespace Papers.arxiv_2412_01135

namespace LinearCompartmentalModel

/-! ### Pair-Exclusion Productivity Sum and Shared Cut-Bridge / Path Lemmas -/

section SharedForestTools

private theorem sum_incomingForests_eq_elemSymmOn_sub_of_pair {V : Type*} [Fintype V]
    [DecidableEq V] (M : LinearCompartmentalModel V) (R : Type*) [CommRing R] {p₁ p₂ : M.Param}
    (hp : p₁ ≠ p₂)
    (hchar : ∀ F ⊆ arcFinset M.associatedGraph, IsIncomingForest F ↔
      ¬ ((M.associatedArcEquivParam.symm p₁).1 ∈ F ∧ (M.associatedArcEquivParam.symm p₂).1 ∈ F))
    (k : ℕ) :
    ∑ F ∈ incomingForests M.associatedGraph k, productivity (M.associatedEdgeWeight R) F =
      elemSymmOn R (k : ℤ) Finset.univ - (MvPolynomial.X p₁ * MvPolynomial.X p₂) *
        elemSymmOn R ((k : ℤ) - 2) (Finset.univ \ {p₁, p₂}) := by
  set e₁ := M.associatedArcEquivParam.symm p₁; set e₂ := M.associatedArcEquivParam.symm p₂
  rw [elemSymmOn_sub_mul_sdiff_pair R (Nat.cast_nonneg k) (Finset.mem_univ p₁)
    (Finset.mem_univ p₂) hp, Int.toNat_natCast]
  have hdom : incomingForests M.associatedGraph k =
      ((arcFinset M.associatedGraph).powersetCard k).filter
        (fun F ↦ ¬ (e₁.1 ∈ F ∧ e₂.1 ∈ F)) := by
    ext F; simp only [mem_incomingForests, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨hsub, hF, hc⟩ ↦ ⟨⟨hsub, hc⟩, (hchar F hsub).mp hF⟩,
      fun ⟨⟨hsub, hc⟩, hnot⟩ ↦ ⟨hsub, (hchar F hsub).mpr hnot, hc⟩⟩
  let emb : M.Param ↪ Option V × Option V := ⟨fun p ↦ (M.associatedArcEquivParam.symm p).1,
    fun a b hab ↦ M.associatedArcEquivParam.symm.injective (Subtype.ext hab)⟩
  rw [hdom]; symm
  refine Finset.sum_bij (fun T _ ↦ T.map emb) ?_ (fun _ _ _ _ h ↦ Finset.map_inj.mp h) ?_ ?_
  · intro T hT; obtain ⟨hTpow, hTnot⟩ := Finset.mem_filter.mp hT
    have hTcard := (Finset.mem_powersetCard.mp hTpow).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun e he ↦ ?_, by simp [hTcard]⟩,
      fun ⟨h1, h2⟩ ↦ hTnot ⟨?_, ?_⟩⟩
    · obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp he; exact (M.associatedArcEquivParam.symm p).2
    · obtain ⟨q, hq, hqe⟩ := Finset.mem_map.mp h1
      exact M.associatedArcEquivParam.symm.injective (Subtype.ext hqe) ▸ hq
    · obtain ⟨q, hq, hqe⟩ := Finset.mem_map.mp h2
      exact M.associatedArcEquivParam.symm.injective (Subtype.ext hqe) ▸ hq
  · intro F hF; obtain ⟨hFpow, hFnot⟩ := Finset.mem_filter.mp hF
    obtain ⟨hFsub, hFcard⟩ := Finset.mem_powersetCard.mp hFpow
    let T : Finset M.Param := Finset.univ.filter (fun p ↦ emb p ∈ F)
    have hmapT : T.map emb = F := by
      ext e; simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, hmem, heq⟩ ↦ heq ▸ hmem, fun heF ↦ ?_⟩
      have hval : emb (M.associatedArcEquivParam ⟨e, hFsub heF⟩) = e :=
        congrArg Subtype.val (M.associatedArcEquivParam.symm_apply_apply ⟨e, hFsub heF⟩)
      exact ⟨M.associatedArcEquivParam ⟨e, hFsub heF⟩, hval.symm ▸ heF, hval⟩
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      fun ⟨hp1, hp2⟩ ↦ hFnot ?_⟩, hmapT⟩
    · rw [← Finset.card_map emb, hmapT, hFcard]
    · rw [← hmapT]; exact ⟨Finset.mem_map.mpr ⟨p₁, hp1, rfl⟩, Finset.mem_map.mpr ⟨p₂, hp2, rfl⟩⟩
  · intro T _; rw [productivity_def, Finset.prod_map]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    change MvPolynomial.X p = M.associatedEdgeWeight R (M.associatedArcEquivParam.symm p).1
    rw [M.associatedEdgeWeight_arc_eq_X, Equiv.apply_symm_apply]

private theorem isForest_restrictGraph_of_cuts {α : Type*} {F : Finset (α × α)}
    (hcuts : ∀ e ∈ F, ∃ side : α → Bool,
      side e.1 ≠ side e.2 ∧ ∀ f ∈ F, f ≠ e → side f.1 = side f.2) :
    ((pairMultigraph α).restrictGraph F).IsForest := by
  set G := (pairMultigraph α).restrictGraph F
  refine Graph.isForest_iff_forall_isBridge.mpr fun e heG ↦ ?_
  have heF : e ∈ F := by simpa [G] using heG
  have hlink : G.IsLink e e.1 e.2 :=
    ((pairMultigraph α).restrictGraph_isLink F e e.1 e.2).mpr
      ⟨heF, .inl ⟨pairMultigraph_src α e, pairMultigraph_tgt α e⟩⟩
  rw [hlink.isBridge_iff_forall_walk_mem_edges]
  intro p; by_contra he_not; obtain ⟨side, hne, hsame⟩ := hcuts e heF
  have hwalk : ∀ {u v : α} (w : G.Walk u v), e ∉ w.edges → side u = side v := fun w ↦ by
    induction w with
    | nil => exact fun _ ↦ rfl
    | @cons x y z f hf tail ih =>
      intro hnot; simp only [Graph.Walk.edges_cons, List.mem_cons, not_or] at hnot
      obtain ⟨hfF, hends⟩ := ((pairMultigraph α).restrictGraph_isLink F f x y).mp hf
      have hfe : f ≠ e := fun h ↦ hnot.1 h.symm
      have hxy : side x = side y := by
        simp only [pairMultigraph_src, pairMultigraph_tgt] at hends
        rcases hends with ⟨hsrc, htgt⟩ | ⟨hsrc, htgt⟩
        · rw [← hsrc, ← htgt]; exact hsame f hfF hfe
        · rw [← hsrc, ← htgt]; exact (hsame f hfF hfe).symm
      exact hxy.trans (ih hnot.2)
  exact hne (hwalk p he_not)

private def liftedPathArcs (n : ℕ) : Finset (Option (Fin n) × Option (Fin n)) :=
  Finset.univ.map ⟨fun m : Fin (n - 1) ↦ (some ⟨m.val, by omega⟩, some ⟨m.val + 1, by omega⟩),
    fun _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val (Option.some.inj (Prod.mk.inj hab).1))⟩

private lemma card_liftedPathArcs (n : ℕ) : (liftedPathArcs n).card = n - 1 := by
  simp [liftedPathArcs]

private lemma mem_liftedPathArcs {n : ℕ} {e : Option (Fin n) × Option (Fin n)} :
    e ∈ liftedPathArcs n ↔
      ∃ u v : Fin n, e = (some u, some v) ∧ (Digraph.orientedPath n).Adj u v := by
  simp only [liftedPathArcs, Finset.mem_map, Finset.mem_univ, true_and, Digraph.orientedPath_adj]
  refine ⟨fun ⟨m, hm⟩ ↦ hm ▸ ⟨⟨m.val, by omega⟩, ⟨m.val + 1, by omega⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨u, v, rfl, huv⟩; refine ⟨⟨u.val, by omega⟩, ?_⟩
  change (some ⟨u.val, _⟩, some ⟨u.val + 1, _⟩) = (some u, some v)
  simp only [Prod.mk.injEq, Option.some.injEq, Fin.eta, true_and]; exact Fin.ext huv

private lemma reachesIn_liftedPathArcs (n : ℕ) (hn : 0 < n) :
    (pairMultigraph (Option (Fin n))).ReachesIn (liftedPathArcs n)
      (some ⟨0, hn⟩) (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  have hstep : ∀ (d : ℕ) (hd : d < n),
      (pairMultigraph (Option (Fin n))).ReachesIn (liftedPathArcs n)
        (some ⟨0, hn⟩) (some ⟨d, hd⟩) := fun d ↦ by
    induction d with
    | zero => exact fun _ ↦ DirectedMultigraph.ReachesIn.refl _ _ _
    | succ d ih =>
      intro hd
      have hmem : ((some ⟨d, by omega⟩, some ⟨d + 1, hd⟩) :
          Option (Fin n) × Option (Fin n)) ∈ liftedPathArcs n :=
        mem_liftedPathArcs.mpr ⟨⟨d, by omega⟩, ⟨d + 1, hd⟩, rfl, rfl⟩
      have hsingle : (pairMultigraph (Option (Fin n))).ReachesIn (liftedPathArcs n)
          (some ⟨d, by omega⟩) (some ⟨d + 1, hd⟩) := by
        simpa [pairMultigraph_src, pairMultigraph_tgt] using
          DirectedMultigraph.ReachesIn.single (G := pairMultigraph (Option (Fin n))) hmem
      exact (ih (by omega)).trans hsingle
  exact hstep (n - 1) (Nat.sub_lt hn zero_lt_one)

private lemma liftedPathArcs_subset_of_reachesIn {n : ℕ} (hn : 0 < n)
    {F : Finset (Option (Fin n) × Option (Fin n))}
    (hsub : ∀ e ∈ F, e ∈ liftedPathArcs n ∨ ∃ j : Fin n, e = (some j, none))
    (hreach : (pairMultigraph (Option (Fin n))).ReachesIn F
      (some ⟨0, hn⟩) (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) : liftedPathArcs n ⊆ F := by
  intro e he; obtain ⟨u, v, rfl, huv⟩ := mem_liftedPathArcs.mp he
  have huv_val : u.val + 1 = v.val := by simpa [Digraph.orientedPath_adj] using huv
  by_contra hnot; let S : Option (Fin n) → Prop | some w => w.val ≤ u.val | none => True
  have hinv : ∀ {x y : Option (Fin n)}, Relation.ReflTransGen (fun a b ↦ ∃ f ∈ F,
      (pairMultigraph (Option (Fin n))).src f = a ∧
      (pairMultigraph (Option (Fin n))).tgt f = b) x y → S x → S y := fun hxy ↦ by
    induction hxy with
    | refl => exact id
    | @tail b c _ hbc ih =>
      intro hSx; have hSb := ih hSx; obtain ⟨f, hfF, hfsrc, hftgt⟩ := hbc
      simp only [pairMultigraph_src, pairMultigraph_tgt] at hfsrc hftgt
      rw [← hfsrc] at hSb; rw [← hftgt]
      rcases hsub f hfF with hpath | ⟨_, hfn⟩
      · obtain ⟨a, w, rfl, haw⟩ := mem_liftedPathArcs.mp hpath
        have haw_val : a.val + 1 = w.val := by simpa [Digraph.orientedPath_adj] using haw
        have hle : a.val ≤ u.val := hSb
        have hne : a.val ≠ u.val := fun heq ↦
          hnot ((Fin.ext heq : a = u) ▸ (Fin.ext (by omega) : w = v) ▸ hfF)
        change w.val ≤ u.val; omega
      · rw [hfn]; trivial
  have hend : n - 1 ≤ u.val :=
    hinv ((DirectedMultigraph.reachesIn_def _ F _ _).mp hreach) (Nat.zero_le u.val)
  omega

private lemma incomingForestsPath_eq_ite_liftedPathArcs {n : ℕ} (hn : 0 < n)
    {D : Digraph (Option (Fin n))} (hpath_sub : liftedPathArcs n ⊆ arcFinset D)
    (hpath_forest : IsIncomingForest (liftedPathArcs n))
    (harc : ∀ F ⊆ arcFinset D, IsIncomingForest F →
      (pairMultigraph (Option (Fin n))).ReachesIn F
        (some ⟨0, hn⟩) (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) → F = liftedPathArcs n) (k : ℕ) :
    incomingForestsPath D k (some ⟨0, hn⟩) (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) =
      if k = n - 1 then {liftedPathArcs n} else ∅ := by
  ext F; simp only [mem_incomingForestsPath, mem_incomingForests]
  have huniq : (F ⊆ arcFinset D ∧ IsIncomingForest F ∧ F.card = k) ∧
      (pairMultigraph (Option (Fin n))).ReachesIn F
        (some ⟨0, hn⟩) (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ↔
      F = liftedPathArcs n ∧ k = n - 1 := by
    refine ⟨fun ⟨⟨hsub, hF, hc⟩, hr⟩ ↦ ?_, ?_⟩
    · have hFeq := harc F hsub hF hr; exact ⟨hFeq, by rw [← hc, hFeq, card_liftedPathArcs]⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨hpath_sub, hpath_forest, card_liftedPathArcs n⟩, reachesIn_liftedPathArcs n hn⟩
  rw [huniq]; by_cases hk : k = n - 1 <;> simp [hk]

end SharedForestTools

/-! ### Incoming-Forest Partition & Productivity Sums for `pathLeakModel` -/

section PathLeakForests

private lemma outdeg_pathLeakModel_of_no_conflict {n : ℕ} {hn : 0 < n} {i : Fin n}
    {F : Finset (Option (Fin n) × Option (Fin n))}
    (hF : F ⊆ arcFinset (pathLeakModel n hn i).associatedGraph)
    (hno : ∀ v : Fin n, ¬ ((some i, none) ∈ F ∧ (some i, some v) ∈ F))
    {x y₁ y₂ : Option (Fin n)} (h₁ : (x, y₁) ∈ F) (h₂ : (x, y₂) ∈ F) : y₁ = y₂ := by
  have ha₁ := mem_arcFinset.mp (hF h₁); have ha₂ := mem_arcFinset.mp (hF h₂)
  rcases x with _ | u
  · simp at ha₁
  · rcases y₁ with _ | v₁ <;> rcases y₂ with _ | v₂
    · rfl
    · have hu : u = i := by simpa using ha₁
      subst hu; exact (hno v₂ ⟨h₁, h₂⟩).elim
    · have hu : u = i := by simpa using ha₂
      subst hu; exact (hno v₁ ⟨h₂, h₁⟩).elim
    · have hv₁ : u.val + 1 = v₁.val := by simpa [Digraph.orientedPath_adj] using ha₁
      have hv₂ : u.val + 1 = v₂.val := by simpa [Digraph.orientedPath_adj] using ha₂
      exact congrArg some (Fin.ext (hv₁.symm.trans hv₂))

/-- The underlying undirected multigraph of `(pathLeakModel n hn i).associatedGraph` is a forest.
-/
theorem isForest_restrictGraph_pathLeakModel (n : ℕ) (hn : 0 < n) (i : Fin n) :
    ((pairMultigraph (Option (Fin n))).restrictGraph
      (arcFinset (pathLeakModel n hn i).associatedGraph)).IsForest := by
  refine isForest_restrictGraph_of_cuts fun e he ↦ ?_
  have hadj := mem_arcFinset.mp he; rcases e with ⟨_ | u, _ | v⟩
  · simp at hadj
  · simp at hadj
  · have hu : u = i := by simpa using hadj
    subst hu; refine ⟨fun | some _ => false | none => true, by simp, ?_⟩
    rintro ⟨_ | a, _ | b⟩ hf hfe
    · simp at hf
    · simp at hf
    · have ha : a = u := by simpa using mem_arcFinset.mp hf
      exact (hfe (by simp [ha])).elim
    · rfl
  · have huv : u.val + 1 = v.val := by simpa [Digraph.orientedPath_adj] using hadj
    refine ⟨fun | some w => decide (w.val ≤ u.val) | none => decide (i.val ≤ u.val),
      by simp [← huv], ?_⟩
    rintro ⟨_ | a, _ | b⟩ hf hfe
    · simp at hf
    · simp at hf
    · have ha : a = i := by simpa using mem_arcFinset.mp hf
      subst ha; rfl
    · have hab : a.val + 1 = b.val := by
        simpa [Digraph.orientedPath_adj] using mem_arcFinset.mp hf
      have hne : a.val ≠ u.val := fun heq ↦
        hfe (Prod.ext (congrArg some (Fin.ext heq)) (congrArg some (Fin.ext (by omega))))
      simp only [decide_eq_decide]; omega

/-- For `i.val + 1 < n`, `F ⊆ arcFinset (pathLeakModel n hn i).associatedGraph` is an incoming
forest iff it avoids containing both `(some i, none)` and `(some i, some ⟨i.val + 1, hi⟩)`. -/
theorem isIncomingForest_pathLeakModel_iff {n : ℕ} (hn : 0 < n) {i : Fin n} (hi : i.val + 1 < n)
    {F : Finset (Option (Fin n) × Option (Fin n))}
    (hF : F ⊆ arcFinset (pathLeakModel n hn i).associatedGraph) :
    IsIncomingForest F ↔
      ¬ ((some i, none) ∈ F ∧ (some i, some ⟨i.val + 1, hi⟩) ∈ F) := by
  rw [isIncomingForest_iff]
  constructor
  · rintro ⟨_, hout⟩ ⟨h1, h2⟩
    have h := hout (some i) none (some ⟨i.val + 1, hi⟩) h1 h2; nomatch h
  · intro hnot
    have hle : (pairMultigraph (Option (Fin n))).restrictGraph F ≤
        (pairMultigraph (Option (Fin n))).restrictGraph
          (arcFinset (pathLeakModel n hn i).associatedGraph) :=
      ⟨by simp, fun e x y hlink ↦ by
        obtain ⟨he, hends⟩ := ((pairMultigraph _).restrictGraph_isLink F e x y).mp hlink
        exact ((pairMultigraph _).restrictGraph_isLink _ e x y).mpr ⟨hF he, hends⟩⟩
    refine ⟨(isForest_restrictGraph_pathLeakModel n hn i).anti hle,
      fun x y₁ y₂ h₁ h₂ ↦ outdeg_pathLeakModel_of_no_conflict hF (fun v ⟨hl, he⟩ ↦ hnot ⟨hl, ?_⟩)
        h₁ h₂⟩
    have hv : i.val + 1 = v.val := by
      simpa [Digraph.orientedPath_adj] using mem_arcFinset.mp (hF he)
    exact (Fin.ext hv.symm : v = ⟨i.val + 1, hi⟩) ▸ he

/-- `(n - j)`-edge incoming-forest productivity sum for `pathLeakModel n hn i` (`i.val + 1 < n`,
`j ≤ n`). -/
theorem sum_incomingForests_pathLeakModel (n : ℕ) (hn : 0 < n) (i : Fin n) (hi : i.val + 1 < n)
    (R : Type*) [CommRing R] {j : ℕ} (hj : j ≤ n) :
    ∑ F ∈ incomingForests (pathLeakModel n hn i).associatedGraph (n - j),
      productivity ((pathLeakModel n hn i).associatedEdgeWeight R) F =
      elemSymmOn R ((n : ℤ) - j) Finset.univ -
        (MvPolynomial.X (pathLeakRateParam n hn i) *
          MvPolynomial.X (pathNextEdgeParam n hn i hi)) *
          elemSymmOn R ((n : ℤ) - j - 2)
            (Finset.univ \ {pathLeakRateParam n hn i, pathNextEdgeParam n hn i hi}) := by
  have hp_ne : pathLeakRateParam n hn i ≠ pathNextEdgeParam n hn i hi := by
    intro h; have hcoe := congrArg Subtype.val h; simp at hcoe
  rw [← Nat.cast_sub hj]
  refine sum_incomingForests_eq_elemSymmOn_sub_of_pair (pathLeakModel n hn i) R hp_ne
    (fun F hF ↦ ?_) (n - j)
  rw [pathLeakRateParam_def, pathNextEdgeParam_def, associatedArcEquivParam_symm_leak_apply,
    associatedArcEquivParam_symm_edge_apply]
  exact isIncomingForest_pathLeakModel_iff hn hi hF

/-- For `i.val + 1 < n`, `(pathLeakModel n hn i).associatedGraph` has no incoming forests of size
`n`. -/
theorem incomingForests_card_pathLeakModel_eq_empty (n : ℕ) (hn : 0 < n) (i : Fin n)
    (hi : i.val + 1 < n) : incomingForests (pathLeakModel n hn i).associatedGraph n = ∅ := by
  ext F; simp only [mem_incomingForests, Finset.notMem_empty, iff_false, not_and]
  intro hsub hF hcard
  have hcard_arc : (arcFinset (pathLeakModel n hn i).associatedGraph).card = n := by
    rw [card_arcFinset_associatedGraph, card_param_pathLeakModel]
  have hFeq : F = arcFinset (pathLeakModel n hn i).associatedGraph :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine (isIncomingForest_pathLeakModel_iff hn hi hsub).mp hF ?_
  rw [hFeq]; exact ⟨mem_arcFinset.mpr (by simp),
    mem_arcFinset.mpr (by simp [Digraph.orientedPath_adj])⟩

/-- At `j = 0` (`n` edges), the incoming-forest sum for `pathLeakModel n hn i` (`i.val + 1 < n`)
vanishes. -/
theorem sum_incomingForests_card_pathLeakModel_eq_zero (n : ℕ) (hn : 0 < n) (i : Fin n)
    (hi : i.val + 1 < n) (R : Type*) [CommRing R] :
    ∑ F ∈ incomingForests (pathLeakModel n hn i).associatedGraph n,
      productivity ((pathLeakModel n hn i).associatedEdgeWeight R) F = 0 := by
  rw [incomingForests_card_pathLeakModel_eq_empty n hn i hi, Finset.sum_empty]

/-- For `i.val + 1 < n`, `associatedGraphStar` of `pathLeakModel n hn i` equals `associatedGraph`.
-/
theorem associatedGraphStar_pathLeakModel_eq (n : ℕ) (hn : 0 < n) (i : Fin n)
    (hi : i.val + 1 < n) :
    (pathLeakModel n hn i).associatedGraphStar = (pathLeakModel n hn i).associatedGraph := by
  refine associatedGraphStar_eq_associatedGraph fun v hv y hadj ↦ ?_
  have hv_eq : v = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by simpa using hv
  subst hv_eq; rcases y with _ | w
  · have hleak : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = i := by simpa using hadj
    have hval : n - 1 = i.val := by simpa using congrArg Fin.val hleak
    omega
  · have hpath : n - 1 + 1 = w.val := by simpa [Digraph.orientedPath_adj] using hadj
    omega

private theorem incomingForestsPath_pathLeakModel_eq {n : ℕ} (hn : 0 < n) {i : Fin n}
    (hi : i.val + 1 < n) (k : ℕ) :
    incomingForestsPath (pathLeakModel n hn i).associatedGraphStar k
      (some ⟨0, hn⟩) (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) =
      if k = n - 1 then {liftedPathArcs n} else ∅ := by
  rw [associatedGraphStar_pathLeakModel_eq n hn i hi]
  have hsub₀ : liftedPathArcs n ⊆ arcFinset (pathLeakModel n hn i).associatedGraph := fun e he ↦ by
    obtain ⟨u, v, rfl, huv⟩ := mem_liftedPathArcs.mp he
    exact mem_arcFinset.mpr (by simpa using huv)
  refine incomingForestsPath_eq_ite_liftedPathArcs hn hsub₀
    ((isIncomingForest_pathLeakModel_iff hn hi hsub₀).mpr fun ⟨h1, _⟩ ↦ by
      obtain ⟨_, _, hnone, _⟩ := mem_liftedPathArcs.mp h1; have h := (Prod.mk.inj hnone).2
      nomatch h) (fun F hsub hF hr ↦ ?_) k
  have hcl : ∀ e ∈ F, e ∈ liftedPathArcs n ∨ ∃ j : Fin n, e = (some j, none) := fun e he ↦ by
    have hadj := mem_arcFinset.mp (hsub he); rcases e with ⟨_ | u, _ | v⟩
    · simp at hadj
    · simp at hadj
    · exact .inr ⟨u, rfl⟩
    · exact .inl (mem_liftedPathArcs.mpr ⟨u, v, rfl, by simpa using hadj⟩)
  have hsup := liftedPathArcs_subset_of_reachesIn hn hcl hr
  refine Finset.Subset.antisymm (fun e he ↦ (hcl e he).elim id fun ⟨j, hj_eq⟩ ↦ ?_) hsup
  subst hj_eq
  have hj : j = i := by simpa using mem_arcFinset.mp (hsub he)
  subst hj
  exact ((isIncomingForest_pathLeakModel_iff hn hi hsub).mp hF
    ⟨he, hsup (mem_liftedPathArcs.mpr ⟨j, ⟨j.val + 1, hi⟩, rfl, rfl⟩)⟩).elim

/-- For `i.val + 1 < n`, the `(1 ↝ n)`-path incoming-forest sum of `pathLeakModel n hn i` equals
`∏ m, X (pathLeakEdgeParam n hn i m)` at `k = n - 1` and `0` otherwise. -/
theorem sum_incomingForestsPath_pathLeakModel (n : ℕ) (hn : 0 < n) (i : Fin n)
    (hi : i.val + 1 < n) (R : Type*) [CommRing R] (k : ℕ) :
    ∑ F ∈ incomingForestsPath (pathLeakModel n hn i).associatedGraphStar k
      (some ⟨0, hn⟩) (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩),
      productivity ((pathLeakModel n hn i).associatedEdgeWeight R) F =
      if k = n - 1 then ∏ m : Fin (n - 1), MvPolynomial.X (pathLeakEdgeParam n hn i m) else 0 := by
  rw [incomingForestsPath_pathLeakModel_eq hn hi k]; split_ifs with hk
  · rw [Finset.sum_singleton, productivity_def, liftedPathArcs, Finset.prod_map]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    change (pathLeakModel n hn i).associatedEdgeWeight R
      (some ⟨m.val, by omega⟩, some ⟨m.val + 1, by omega⟩) = _
    have hadj : (pathLeakModel n hn i).graph.Adj ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ := by
      simp [Digraph.orientedPath_adj]
    simp [pathLeakEdgeParam_def,
      (pathLeakModel n hn i).associatedEdgeWeight_some_some_of_adj R hadj]
  · exact Finset.sum_empty

/-- Specialization of `sum_incomingForestsPath_pathLeakModel` at `k = n - 1`. -/
theorem sum_incomingForestsPath_pathLeakModel_pred (n : ℕ) (hn : 0 < n) (i : Fin n)
    (hi : i.val + 1 < n) (R : Type*) [CommRing R] :
    ∑ F ∈ incomingForestsPath (pathLeakModel n hn i).associatedGraphStar (n - 1)
      (some ⟨0, hn⟩) (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩),
      productivity ((pathLeakModel n hn i).associatedEdgeWeight R) F =
      ∏ m : Fin (n - 1), MvPolynomial.X (pathLeakEdgeParam n hn i m) := by
  simpa using sum_incomingForestsPath_pathLeakModel n hn i hi R (n - 1)

/-- For `k < n - 1` and `i.val + 1 < n`, `incomingForestsPath` of `pathLeakModel n hn i` is empty.
-/
theorem incomingForestsPath_pathLeakModel_eq_empty_of_lt (n : ℕ) (hn : 0 < n) (i : Fin n)
    (hi : i.val + 1 < n) {k : ℕ} (hk : k < n - 1) :
    incomingForestsPath (pathLeakModel n hn i).associatedGraphStar k
      (some ⟨0, hn⟩) (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) = ∅ := by
  rw [incomingForestsPath_pathLeakModel_eq hn hi k, ite_eq_right_iff]; intro h; omega

/-- For `k < n - 1` and `i.val + 1 < n`, the `(1 ↝ n)`-path incoming-forest sum vanishes. -/
theorem sum_incomingForestsPath_pathLeakModel_eq_zero_of_lt (n : ℕ) (hn : 0 < n) (i : Fin n)
    (hi : i.val + 1 < n) (R : Type*) [CommRing R] {k : ℕ} (hk : k < n - 1) :
    ∑ F ∈ incomingForestsPath (pathLeakModel n hn i).associatedGraphStar k
      (some ⟨0, hn⟩) (some ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩),
      productivity ((pathLeakModel n hn i).associatedEdgeWeight R) F = 0 := by
  rw [incomingForestsPath_pathLeakModel_eq_empty_of_lt n hn i hi hk, Finset.sum_empty]

end PathLeakForests

/-! ### Incoming-Forest Partition & Productivity Sums for `pathCycleModel` -/

section PathCycleForests

private lemma cycleArc_some_some {n : ℕ} {hn : 2 ≤ n} {e : Option (Fin n) × Option (Fin n)}
    (he : e ∈ arcFinset (pathCycleModel n hn).associatedGraph) :
    ∃ u v : Fin n, e = (some u, some v) ∧ (pathReturnGraph n hn).Adj u v := by
  have hadj := mem_arcFinset.mp he; rcases e with ⟨_ | u, _ | v⟩
  · simp at hadj
  · simp at hadj
  · simp at hadj
  · exact ⟨u, v, rfl, by simpa using hadj⟩

/-- Every vertex of `(pathCycleModel n hn).associatedGraph` has out-degree at most `1`. -/
theorem outdeg_le_one_pathCycleModel {n : ℕ} (hn : 2 ≤ n) {u v₁ v₂ : Option (Fin n)}
    (h₁ : (u, v₁) ∈ arcFinset (pathCycleModel n hn).associatedGraph)
    (h₂ : (u, v₂) ∈ arcFinset (pathCycleModel n hn).associatedGraph) : v₁ = v₂ := by
  obtain ⟨x, y₁, he₁, ha₁⟩ := cycleArc_some_some h₁
  obtain ⟨x', y₂, he₂, ha₂⟩ := cycleArc_some_some h₂
  have hxx : x = x' := Option.some.inj ((Prod.mk.inj he₁).1.symm.trans (Prod.mk.inj he₂).1)
  cases hxx; rw [(Prod.mk.inj he₁).2, (Prod.mk.inj he₂).2]
  rcases (pathReturnGraph_adj n hn x y₁).mp ha₁ with hp₁ | ⟨hx₁, hy₁⟩ <;>
      rcases (pathReturnGraph_adj n hn x y₂).mp ha₂ with hp₂ | ⟨hx₂, hy₂⟩
  · have h1 : x.val + 1 = y₁.val := by simpa [Digraph.orientedPath_adj] using hp₁
    have h2 : x.val + 1 = y₂.val := by simpa [Digraph.orientedPath_adj] using hp₂
    exact congrArg some (Fin.ext (h1.symm.trans h2))
  · have h1 : x.val + 1 = y₁.val := by simpa [Digraph.orientedPath_adj] using hp₁
    have hx : x.val = n - 1 := by simpa using congrArg Fin.val hx₂
    omega
  · have h2 : x.val + 1 = y₂.val := by simpa [Digraph.orientedPath_adj] using hp₂
    have hx : x.val = n - 1 := by simpa using congrArg Fin.val hx₁
    omega
  · exact congrArg some (hy₁.trans hy₂.symm)

/-- For `2 ≤ n`, `F ⊆ arcFinset (pathCycleModel n hn).associatedGraph` is an incoming forest iff
it does not contain both antiparallel cycle arcs `n - 2 → n - 1` and `n - 1 → n - 2`. -/
theorem isIncomingForest_pathCycleModel_iff {n : ℕ} (hn : 2 ≤ n)
    {F : Finset (Option (Fin n) × Option (Fin n))}
    (hF : F ⊆ arcFinset (pathCycleModel n hn).associatedGraph) :
    IsIncomingForest F ↔
      ¬ ((some ⟨n - 2, by omega⟩, some ⟨n - 1, by omega⟩) ∈ F ∧
         (some ⟨n - 1, by omega⟩, some ⟨n - 2, by omega⟩) ∈ F) := by
  refine ⟨fun h ⟨h1, h2⟩ ↦ h.not_antiparallel h1 h2, fun hnot ↦ ?_⟩
  rw [isIncomingForest_iff]
  refine ⟨isForest_restrictGraph_of_cuts fun e he ↦ ?_,
    fun u v₁ v₂ h₁ h₂ ↦ outdeg_le_one_pathCycleModel hn (hF h₁) (hF h₂)⟩
  obtain ⟨u, v, rfl, hadj⟩ := cycleArc_some_some (hF he)
  rcases (pathReturnGraph_adj n hn u v).mp hadj with hpath | ⟨rfl, rfl⟩
  · have huv : u.val + 1 = v.val := by simpa [Digraph.orientedPath_adj] using hpath
    refine ⟨fun | some w => decide (w.val ≤ u.val) | none => false, by simp [← huv],
      fun f hf hfe ↦ ?_⟩
    obtain ⟨a, b, rfl, hab_adj⟩ := cycleArc_some_some (hF hf)
    rcases (pathReturnGraph_adj n hn a b).mp hab_adj with hab_p | ⟨rfl, rfl⟩
    · have hab : a.val + 1 = b.val := by simpa [Digraph.orientedPath_adj] using hab_p
      have hne : a.val ≠ u.val := fun heq ↦
        hfe (Prod.ext (congrArg some (Fin.ext heq)) (congrArg some (Fin.ext (by omega))))
      simp only [decide_eq_decide]; omega
    · have hne : u.val ≠ n - 2 := fun heq ↦
        hnot ⟨(Fin.ext heq : u = ⟨n - 2, by omega⟩) ▸
          (Fin.ext (by dsimp; omega) : v = ⟨n - 1, by omega⟩) ▸ he, hf⟩
      change decide (n - 1 ≤ u.val) = decide (n - 2 ≤ u.val)
      simp only [decide_eq_decide]; omega
  · refine ⟨fun | some w => decide (w.val ≤ n - 2) | none => false, ?_, fun f hf hfe ↦ ?_⟩
    · change decide (n - 1 ≤ n - 2) ≠ decide (n - 2 ≤ n - 2)
      simp only [ne_eq, decide_eq_decide]; omega
    · obtain ⟨a, b, rfl, hab_adj⟩ := cycleArc_some_some (hF hf)
      rcases (pathReturnGraph_adj n hn a b).mp hab_adj with hab_p | ⟨rfl, rfl⟩
      · have hab : a.val + 1 = b.val := by simpa [Digraph.orientedPath_adj] using hab_p
        have hne : a.val ≠ n - 2 := fun heq ↦
          hnot ⟨(Fin.ext heq : a = ⟨n - 2, by omega⟩) ▸
            (Fin.ext (by dsimp; omega) : b = ⟨n - 1, by omega⟩) ▸ hf, he⟩
        simp only [decide_eq_decide]; omega
      · exact (hfe rfl).elim

/-- `(n - j)`-edge incoming-forest productivity sum for `pathCycleModel n hn` (`2 ≤ n`, `j ≤ n`).
-/
theorem sum_incomingForests_pathCycleModel (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R]
    {j : ℕ} (hj : j ≤ n) :
    ∑ F ∈ incomingForests (pathCycleModel n hn).associatedGraph (n - j),
      productivity ((pathCycleModel n hn).associatedEdgeWeight R) F =
      elemSymmOn R ((n : ℤ) - j) Finset.univ -
        (MvPolynomial.X (pathLastForwardParam n hn) *
          MvPolynomial.X (pathReturnEdgeParam n hn)) *
          elemSymmOn R ((n : ℤ) - j - 2)
            (Finset.univ \ {pathLastForwardParam n hn, pathReturnEdgeParam n hn}) := by
  have hp_ne : pathLastForwardParam n hn ≠ pathReturnEdgeParam n hn := fun h ↦ by
    have hcoe : (pathLastForwardParam n hn).1 = (pathReturnEdgeParam n hn).1 :=
      congrArg Subtype.val h
    rw [pathLastForwardParam_coe, pathReturnEdgeParam_coe] at hcoe
    have hval := congrArg (fun p : RateParam (Fin n) ↦ match p with
      | .edge u _ => u.val | .leak u => u.val) hcoe
    dsimp at hval; omega
  rw [← Nat.cast_sub hj]
  refine sum_incomingForests_eq_elemSymmOn_sub_of_pair (pathCycleModel n hn) R hp_ne
    (fun F hF ↦ ?_) (n - j)
  rw [pathLastForwardParam_def, pathReturnEdgeParam_def, associatedArcEquivParam_symm_edge_apply,
    associatedArcEquivParam_symm_edge_apply]
  exact isIncomingForest_pathCycleModel_iff hn hF

/-- `(pathCycleModel n hn).associatedGraph` has no incoming forests of size `n`. -/
theorem incomingForests_card_pathCycleModel_eq_empty (n : ℕ) (hn : 2 ≤ n) :
    incomingForests (pathCycleModel n hn).associatedGraph n = ∅ := by
  ext F; simp only [mem_incomingForests, Finset.notMem_empty, iff_false, not_and]
  intro hsub hF hcard
  have hcard_arc : (arcFinset (pathCycleModel n hn).associatedGraph).card = n := by
    rw [card_arcFinset_associatedGraph, card_param_pathCycleModel]
  have hFeq : F = arcFinset (pathCycleModel n hn).associatedGraph :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine (isIncomingForest_pathCycleModel_iff hn hsub).mp hF ?_
  rw [hFeq]; exact ⟨mem_arcFinset.mpr (by simp [Digraph.orientedPath_adj]; omega),
    mem_arcFinset.mpr (by simp)⟩

/-- At `j = 0` (`n` edges), the incoming-forest sum for `pathCycleModel n hn` vanishes. -/
theorem sum_incomingForests_card_pathCycleModel_eq_zero (n : ℕ) (hn : 2 ≤ n)
    (R : Type*) [CommRing R] :
    ∑ F ∈ incomingForests (pathCycleModel n hn).associatedGraph n,
      productivity ((pathCycleModel n hn).associatedEdgeWeight R) F = 0 := by
  rw [incomingForests_card_pathCycleModel_eq_empty n hn, Finset.sum_empty]

/-- Output truncation on `pathCycleModel n hn` deletes `n - 1 → n - 2`, leaving the lifted
directed path `Digraph.orientedPath n`. -/
theorem associatedGraphStar_pathCycleModel_adj (n : ℕ) (hn : 2 ≤ n) (x y : Option (Fin n)) :
    (pathCycleModel n hn).associatedGraphStar.Adj x y ↔
      ∃ u v : Fin n, x = some u ∧ y = some v ∧ (Digraph.orientedPath n).Adj u v := by
  rcases x with _ | u <;> rcases y with _ | v
  · simp
  · simp
  · simp
  · simp only [associatedGraphStar_adj, associatedGraph_adj_some_some, pathCycleModel_graph,
      pathReturnGraph_adj, pathCycleModel_outputs, Finset.mem_singleton, forall_eq]
    refine ⟨fun ⟨hp, hne⟩ ↦ hp.elim (fun h ↦ ⟨u, v, rfl, rfl, h⟩)
      (fun ⟨hu, _⟩ ↦ (hne (congrArg some hu)).elim), fun ⟨u', v', hu', hv', hpath⟩ ↦ ?_⟩
    cases Option.some.inj hu'; cases Option.some.inj hv'
    refine ⟨.inl hpath, fun hu ↦ ?_⟩
    have hu_val : u.val = n - 1 := by simpa using congrArg Fin.val (Option.some.inj hu)
    have hv_val : u.val + 1 = v.val := by simpa [Digraph.orientedPath_adj] using hpath
    omega

private theorem incomingForestsPath_pathCycleModel_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    incomingForestsPath (pathCycleModel n hn).associatedGraphStar k
      (some ⟨0, by omega⟩) (some ⟨n - 1, by omega⟩) =
      if k = n - 1 then {liftedPathArcs n} else ∅ := by
  have harc : arcFinset (pathCycleModel n hn).associatedGraphStar = liftedPathArcs n := by
    ext e; rw [mem_arcFinset, associatedGraphStar_pathCycleModel_adj, mem_liftedPathArcs]
    exact ⟨fun ⟨u, v, h1, h2, hp⟩ ↦ ⟨u, v, Prod.ext h1 h2, hp⟩,
      fun ⟨u, v, he, hp⟩ ↦ ⟨u, v, (Prod.mk.inj he).1, (Prod.mk.inj he).2, hp⟩⟩
  have hpath_sub : liftedPathArcs n ⊆ arcFinset (pathCycleModel n hn).associatedGraph := fun e he ↦
    let ⟨_, _, heq, huv⟩ := mem_liftedPathArcs.mp he
    heq ▸ mem_arcFinset.mpr ((associatedGraph_adj_some_some _ _ _).mpr (by
      rw [pathCycleModel_graph, pathReturnGraph_adj]; exact .inl huv))
  refine incomingForestsPath_eq_ite_liftedPathArcs (by omega) (harc ▸ Finset.Subset.rfl)
    ((isIncomingForest_pathCycleModel_iff hn hpath_sub).mpr fun ⟨_, hret⟩ ↦ by
      obtain ⟨u, v, heq, huv⟩ := mem_liftedPathArcs.mp hret
      have hu := Option.some.inj (Prod.mk.inj heq).1
      have hv := Option.some.inj (Prod.mk.inj heq).2
      subst hu hv; have : n - 1 + 1 = n - 2 := by simpa [Digraph.orientedPath_adj] using huv
      omega)
    (fun F hsub _ hr ↦ Finset.Subset.antisymm (harc ▸ hsub)
      (liftedPathArcs_subset_of_reachesIn (by omega) (fun e he ↦ .inl (harc ▸ hsub he)) hr)) k

/-- For `2 ≤ n`, the `(1 ↝ n)`-path incoming-forest sum of `pathCycleModel n hn` equals
`∏ m, X (pathCycleEdgeParam n hn m)` at `k = n - 1` and `0` otherwise. -/
theorem sum_incomingForestsPath_pathCycleModel (n : ℕ) (hn : 2 ≤ n) (R : Type*) [CommRing R]
    (k : ℕ) :
    ∑ F ∈ incomingForestsPath (pathCycleModel n hn).associatedGraphStar k
      (some ⟨0, by omega⟩) (some ⟨n - 1, by omega⟩),
      productivity ((pathCycleModel n hn).associatedEdgeWeight R) F =
      if k = n - 1 then ∏ m : Fin (n - 1), MvPolynomial.X (pathCycleEdgeParam n hn m) else 0 := by
  rw [incomingForestsPath_pathCycleModel_eq hn k]; split_ifs with hk
  · rw [Finset.sum_singleton, productivity_def, liftedPathArcs, Finset.prod_map]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    change (pathCycleModel n hn).associatedEdgeWeight R
      (some ⟨m.val, by omega⟩, some ⟨m.val + 1, by omega⟩) = _
    have hadj : (pathCycleModel n hn).graph.Adj ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ := by
      simp [Digraph.orientedPath_adj]
    simp [pathCycleEdgeParam_def,
      (pathCycleModel n hn).associatedEdgeWeight_some_some_of_adj R hadj]
  · exact Finset.sum_empty

/-- Specialization of `sum_incomingForestsPath_pathCycleModel` at `k = n - 1`. -/
theorem sum_incomingForestsPath_pathCycleModel_pred (n : ℕ) (hn : 2 ≤ n)
    (R : Type*) [CommRing R] :
    ∑ F ∈ incomingForestsPath (pathCycleModel n hn).associatedGraphStar (n - 1)
      (some ⟨0, by omega⟩) (some ⟨n - 1, by omega⟩),
      productivity ((pathCycleModel n hn).associatedEdgeWeight R) F =
      ∏ m : Fin (n - 1), MvPolynomial.X (pathCycleEdgeParam n hn m) := by
  simpa using sum_incomingForestsPath_pathCycleModel n hn R (n - 1)

/-- For `k < n - 1`, `incomingForestsPath` of `pathCycleModel n hn` is empty. -/
theorem incomingForestsPath_pathCycleModel_eq_empty_of_lt (n : ℕ) (hn : 2 ≤ n)
    {k : ℕ} (hk : k < n - 1) :
    incomingForestsPath (pathCycleModel n hn).associatedGraphStar k
      (some ⟨0, by omega⟩) (some ⟨n - 1, by omega⟩) = ∅ := by
  rw [incomingForestsPath_pathCycleModel_eq hn k, ite_eq_right_iff]; intro h; omega

/-- For `k < n - 1`, the `(1 ↝ n)`-path incoming-forest sum of `pathCycleModel n hn` vanishes. -/
theorem sum_incomingForestsPath_pathCycleModel_eq_zero_of_lt (n : ℕ) (hn : 2 ≤ n)
    (R : Type*) [CommRing R] {k : ℕ} (hk : k < n - 1) :
    ∑ F ∈ incomingForestsPath (pathCycleModel n hn).associatedGraphStar k
      (some ⟨0, by omega⟩) (some ⟨n - 1, by omega⟩),
      productivity ((pathCycleModel n hn).associatedEdgeWeight R) F = 0 := by
  rw [incomingForestsPath_pathCycleModel_eq_empty_of_lt n hn hk, Finset.sum_empty]

end PathCycleForests

end LinearCompartmentalModel

end Papers.arxiv_2412_01135
