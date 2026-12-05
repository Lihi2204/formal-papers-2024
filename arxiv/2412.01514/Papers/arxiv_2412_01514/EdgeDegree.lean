module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Hamann, Karl Heuer, "An End Degree
   for Digraphs", arXiv:2412.01514, https://arxiv.org/abs/2412.01514, DOI:
   https://doi.org/10.1002/jgt.70084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01514.EndDegree

/-!
# Edge-Degrees of Ends (`\label{thm:EdgeDegree}`)

Formalization of Theorem `\label{thm:EdgeDegree}` (Theorem 6.1) and the attainment of
`Digraph.End.arcInDegree` and `Digraph.End.arcOutDegree` from Section 6 (`\label{sec:edge deg}`,
lines 986–1004) of Matthias Hamann and Karl Heuer, *"An end degree for digraphs"*
(`arXiv:2412.01514v2`). The vertex-splitting counterexample (`\label{thm:ExEdgeDisj}`) is in
`Papers.«arxiv-2412.01514».EdgeDisjointCounterexample`.

## Main declarations

- `thm_edgeDegree_rays`, `thm_edgeDegree_rays_countable`, `arcInDegree_attained`, and
  `arcInDegree_eq_top_iff`: arc-disjoint ray compactness and attainment of
  `Digraph.End.arcInDegree`.
- `thm_edgeDegree_antiRays`, `thm_edgeDegree_antiRays_countable`, `arcOutDegree_attained`, and
  `arcOutDegree_eq_top_iff`: arc-disjoint anti-ray compactness and attainment of
  `Digraph.End.arcOutDegree`.

-/

public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

/-! ### 1. Walk Shortcutting and Cross-File API Helpers -/

section WalkShortcutting

private lemma extendFinInjToEquiv_apply_castSucc {n : ℕ} (σ : Fin n → Fin (n + 1))
    (hσ : Function.Injective σ) (i : Fin n) :
    extendFinInjToEquiv σ hσ i.castSucc = σ i := by
  change Fin.lastCases _ σ i.castSucc = σ i; exact Fin.lastCases_castSucc i

private lemma concatParamRay_apply {V : Type*} {D : Digraph V}
    (r : ParamRay D) (a : ℕ) (p : ParamDipath D) (q : ParamRay D) (b : ℕ)
    (hp_start : p.startVertex = r a) (hp_end : p.endVertex = q b)
    (hdisj_rp : (r.toSubgraph.rayInit (r a)).verts ∩ p.toSubgraph.verts = {r a})
    (hdisj_pq : p.toSubgraph.verts ∩ (q.toSubgraph.rayTail (q b)).verts = {q b})
    (hdisj_rq : Disjoint (r.toSubgraph.rayInit (r a)).verts
      (q.toSubgraph.rayTail (q b)).verts) (n : ℕ) :
    concatParamRay r a p q b hp_start hp_end hdisj_rp hdisj_pq hdisj_rq n =
      if h1 : n ≤ a then r n
      else if h2 : n ≤ a + p.len then p.toFun ⟨n - a, by omega⟩
      else q (b + (n - (a + p.len))) := rfl

private lemma list_arrowWalk_length {V : Type*} {D : Digraph V} {a b : V}
    (w : TauCeti.ArrowWalk D.AdjHom a b) : w.vertices.length = w.length + 1 := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons,
    List.length_map, TauCeti.ArrowWalk.length_arrows]

private lemma exists_paramDipath_of_isChain {V : Type*} {D : Digraph V} {l : List V}
    (hne : l ≠ []) (hchain : l.IsChain D.Adj) :
    ∃ p : ParamDipath D,
      some p.startVertex = l.head? ∧ some p.endVertex = l.getLast? ∧
      (∀ i : Fin (p.len + 1), p.toFun i ∈ l) := by
  let a := l.head hne; let b := l.getLast hne
  have hchain' : l.IsChain (fun u v ↦ Nonempty (D.AdjHom u v)) := hchain.imp fun _ _ h ↦ ⟨⟨h⟩⟩
  obtain ⟨(w : TauCeti.ArrowWalk D.AdjHom a b), hw⟩ :=
    TauCeti.ArrowWalk.exists_vertices_eq_of_isChain hchain'
      (List.head?_eq_some_head hne) (List.getLast?_eq_some_getLast hne)
  obtain ⟨a', ha', b', hb', q, hq, hqsub, -⟩ :=
    TauCeti.ArrowWalk.exists_isPath_interior_notMem w (Set.mem_singleton a) (Set.mem_singleton b)
  subst ha' hb'
  let p : ParamDipath D :=
    { len := q.length
      toFun := fun i ↦ q.vertices[i.1]'(by rw [list_arrowWalk_length]; exact i.2)
      injective' := fun i j hij ↦
        Fin.ext ((List.Nodup.getElem_inj_iff ((TauCeti.ArrowWalk.isPath_def _).mp hq)).mp hij)
      adj' := fun i ↦ (List.isChain_iff_getElem.mp q.isChain_vertices i.1
        (by rw [list_arrowWalk_length]; exact Nat.succ_lt_succ i.2)).some.down }
  have hqne : q.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ a b q
  refine ⟨p, ?_, ?_, fun i ↦ hw ▸ hqsub (List.getElem_mem _)⟩
  · have hhd := @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ a b q
    rw [List.head?_eq_some_head hqne, Option.some_inj, List.head_eq_getElem] at hhd
    rw [List.head?_eq_some_head hne]; exact congrArg some hhd
  · have hgl := Option.some.inj
      ((List.getLast?_eq_some_getLast hqne).symm.trans q.vertices_getLast?)
    rw [List.getLast_eq_getElem] at hgl
    have hlen : q.vertices.length - 1 = q.length := by rw [list_arrowWalk_length]; omega
    rw [List.getLast?_eq_some_getLast hne]; refine congrArg some ?_
    simp only [p, paramDipath_endVertex_eq, Fin.val_last, ← hlen]; exact hgl

private lemma encard_iSup_le_of_map {α β : Type*} (S₁ : Set α) (S₂ : Set β)
    (R₁ : α → α → Prop) (R₂ : β → β → Prop)
    (f : α → β) (hf_mem : ∀ x ∈ S₁, f x ∈ S₂) (hf_irrefl : ∀ x ∈ S₁, ¬R₂ (f x) (f x))
    (hf_disj : ∀ ⦃x y⦄, x ∈ S₁ → y ∈ S₁ → x ≠ y → R₁ x y → R₂ (f x) (f y)) :
    (⨆ (ℱ : Set α) (_ : ℱ ⊆ S₁) (_ : ℱ.Pairwise R₁), ℱ.encard) ≤
      ⨆ (ℱ' : Set β) (_ : ℱ' ⊆ S₂) (_ : ℱ'.Pairwise R₂), ℱ'.encard := by
  refine iSup₂_le fun ℱ hℱ ↦ iSup_le fun hdisj ↦ ?_
  have hinj : Set.InjOn f ℱ := fun x hx y hy heq ↦ by
    by_contra hne; have hxS : x ∈ S₁ := hℱ hx; have hyS : y ∈ S₁ := hℱ hy
    exact hf_irrefl y hyS (heq ▸ hf_disj (x := x) (y := y) hxS hyS hne (hdisj hx hy hne))
  rw [← Set.InjOn.encard_image hinj]
  refine le_iSup₂_of_le (f '' ℱ) (by rintro _ ⟨x, hx, rfl⟩; exact hf_mem x (hℱ hx))
    (le_iSup_of_le ?_ le_rfl)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  exact hf_disj (x := x) (y := y) (hℱ hx) (hℱ hy) (fun h ↦ hne (congrArg f h))
    (hdisj hx hy (fun h ↦ hne (congrArg f h)))

private def finSupSubgraph {V : Type*} {D : Digraph V} :
    ∀ {n : ℕ}, (Fin n → Subgraph D) → Subgraph D
  | 0, _ => ⊥
  | _ + 1, H => finSupSubgraph (fun i ↦ H i.castSucc) ⊔ H (Fin.last _)

private lemma finSupSubgraph_le {V : Type*} {D : Digraph V} {n : ℕ}
    (H : Fin n → Subgraph D) (i : Fin n) : H i ≤ finSupSubgraph H := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => exact le_sup_right
    | cast j => exact le_trans (ih (fun i ↦ H i.castSucc) j) le_sup_left

private lemma finSupSubgraph_verts {V : Type*} {D : Digraph V} {n : ℕ}
    (H : Fin n → Subgraph D) : (finSupSubgraph H).verts = ⋃ i, (H i).verts := by
  induction n with
  | zero => ext v; simp [finSupSubgraph]
  | succ n ih =>
    ext v; simp only [finSupSubgraph, Subgraph.verts_sup, Set.mem_union, ih, Set.mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, hi⟩ | hlast); exacts [⟨i.castSucc, hi⟩, ⟨Fin.last n, hlast⟩]
    · rintro ⟨i, hi⟩
      cases i using Fin.lastCases with | last => exact .inr hi | cast j => exact .inl ⟨j, hi⟩

private lemma finSupSubgraph_adj {V : Type*} {D : Digraph V} {n : ℕ}
    (H : Fin n → Subgraph D) {u v : V} (h : (finSupSubgraph H).Adj u v) :
    ∃ i, (H i).Adj u v := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rcases h with h1 | h2
    · obtain ⟨i, hi⟩ := ih _ h1; exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last n, h2⟩

end WalkShortcutting

/-! ### 2. Edge-Degree Compactness and Attainment (`\label{thm:EdgeDegree}`) -/

section ArcMenger
variable {W : Type*}

private abbrev ArcOf (H : Digraph W) := {e : W × W // H.Adj e.1 e.2}

private def arcMengerDigraph (H : Digraph W) (K : ℕ) : Digraph ((W × Fin K) ⊕ ArcOf H) where
  Adj x y := match x, y with
    | .inl (u, _), .inr e => e.1.1 = u
    | .inr e, .inl (v, _) => e.1.2 = v
    | _, _ => False

private lemma arcMenger_project_dipath {H : Digraph W} {K : ℕ} {A B : Set (W × Fin K)}
    (p' : ParamDipath (arcMengerDigraph H K))
    (hs : p'.startVertex ∈ Sum.inl '' A) (he : p'.endVertex ∈ Sum.inl '' B) :
    ∃ (a₀ : W × Fin K) (b₁ : W × Fin K) (p : ParamDipath H),
      a₀ ∈ A ∧ b₁ ∈ B ∧ p'.startVertex = .inl a₀ ∧ p'.endVertex = .inl b₁ ∧
      p.startVertex = a₀.1 ∧ p.endVertex = b₁.1 ∧
      ∀ u v : W, p.toSubgraph.Adj u v →
        ∃ e : ArcOf H, e.1 = (u, v) ∧ Sum.inr e ∈ p'.toSubgraph.verts := by
  let R_arc (u v : W) : Prop := ∃ e : ArcOf H, e.1 = (u, v) ∧ Sum.inr e ∈ p'.toSubgraph.verts
  let D_arc : Digraph W := { Adj := R_arc }
  rcases hs with ⟨a₀, ha₀A, hs_eq⟩; rcases he with ⟨b₁, hb₁B, he_eq⟩
  have h0 : p'.toFun 0 = .inl a₀ := hs_eq.symm
  have hl : p'.toFun ⟨p'.len, Nat.lt_succ_self _⟩ = .inl b₁ := he_eq.symm
  have hex : ∀ (m : ℕ) (hm : m ≤ p'.len), ∃ l : List W,
      l ≠ [] ∧
      l.head? = (match p'.toFun 0 with | .inl (u, _) => some u | .inr e => some e.1.1) ∧
      l.getLast? = (match p'.toFun ⟨m, by omega⟩ with
        | .inl (u, _) => some u | .inr e => some e.1.1) ∧
      l.IsChain R_arc ∧
      (∀ e : ArcOf H, p'.toFun ⟨m, by omega⟩ = .inr e → Sum.inr e ∈ p'.toSubgraph.verts) := by
    intro m; induction m with
    | zero =>
      intro _; rcases a₀ with ⟨u₀, r₀⟩; have h0' : p'.toFun ⟨0, by omega⟩ = .inl (u₀, r₀) := h0
      refine ⟨[u₀], List.cons_ne_nil _ _,
        by rw [h0]; rfl, by rw [h0']; rfl, List.isChain_singleton _, fun e he0 ↦ ?_⟩
      rw [h0'] at he0; cases he0
    | succ m ih =>
      intro hm; obtain ⟨l, hl_ne, hl_hd, hl_tl, hl_ch, hl_inr⟩ := ih (by omega)
      have hlt_m1 : m + 1 < p'.len + 1 := by omega
      have hadj := p'.adj' ⟨m, by omega⟩
      cases hcurr : p'.toFun ⟨m, by omega⟩ with
      | inl ur =>
        rcases ur with ⟨u, r⟩; cases hnext : p'.toFun ⟨m + 1, hlt_m1⟩ with
        | inl vr' => dsimp [arcMengerDigraph] at hadj; rw [hcurr, hnext] at hadj; exact hadj.elim
        | inr e =>
          dsimp [arcMengerDigraph] at hadj; rw [hcurr, hnext] at hadj
          refine ⟨l, hl_ne, hl_hd, ?_, hl_ch, fun e' he' ↦ ?_⟩
          · rw [hl_tl, hcurr]; dsimp; exact congrArg some hadj.symm
          · cases he'; exact ⟨⟨m + 1, hlt_m1⟩, hnext⟩
      | inr e =>
        cases hnext : p'.toFun ⟨m + 1, hlt_m1⟩ with
        | inr e' => dsimp [arcMengerDigraph] at hadj; rw [hcurr, hnext] at hadj; exact hadj.elim
        | inl vr' =>
          rcases vr' with ⟨v, r'⟩
          dsimp [arcMengerDigraph] at hadj; rw [hcurr, hnext] at hadj
          refine ⟨l ++ [v], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
            by rw [List.head?_append_of_ne_nil _ hl_ne]; exact hl_hd,
            by simp [List.getLast?_append], ?_, fun e' he' ↦ by cases he'⟩
          rw [List.isChain_append]; refine ⟨hl_ch, List.isChain_singleton _, fun a ha b hb ↦ ?_⟩
          have hb' : v = b := by simpa using hb
          subst hb'; rw [hl_tl, hcurr, Option.mem_def, Option.some.injEq] at ha; subst ha
          exact ⟨e, Prod.ext rfl hadj, hl_inr e hcurr⟩
  obtain ⟨l, hl_ne, hl_hd, hl_tl, hl_ch, _⟩ := hex p'.len le_rfl
  obtain ⟨p_arc, hp_hd, hp_tl, _⟩ := exists_paramDipath_of_isChain (D := D_arc) hl_ne hl_ch
  let p : ParamDipath H :=
    { len := p_arc.len, toFun := p_arc.toFun, injective' := p_arc.injective',
      adj' := fun i ↦ by
        rcases p_arc.adj' i with ⟨e, he_eq', _⟩
        rw [← (Prod.mk.inj he_eq').1, ← (Prod.mk.inj he_eq').2]; exact e.2 }
  rw [h0] at hl_hd; rw [hl] at hl_tl
  exact ⟨a₀, b₁, p, ha₀A, hb₁B, hs_eq.symm, he_eq.symm,
    Option.some.inj (hp_hd.trans hl_hd), Option.some.inj (hp_tl.trans hl_tl),
    fun _ _ ⟨i, hu, hv⟩ ↦ by subst hu; subst hv; exact p_arc.adj' i⟩

private lemma arcMenger_of_separator_bound {K : ℕ} {H : Digraph W} {A B : Set (W × Fin K)} {k : ℕ}
    (hsep_min : ∀ S' : Set ((W × Fin K) ⊕ ArcOf H),
      SeparatesVertices (arcMengerDigraph H K) (Sum.inl '' A) (Sum.inl '' B) S' →
      (k : ℕ∞) ≤ S'.encard) :
    ∃ (a : Fin k → W × Fin K) (b : Fin k → W × Fin K) (P : Fin k → ParamDipath H),
      (∀ i, a i ∈ A ∧ b i ∈ B ∧ (P i).startVertex = (a i).1 ∧ (P i).endVertex = (b i).1) ∧
      Pairwise (fun i j ↦ a i ≠ a j) ∧ Pairwise (fun i j ↦ b i ≠ b j) ∧
      Pairwise fun i j ↦ (P i).toSubgraph.ArcDisjoint (P j).toSubgraph := by
  obtain ⟨P', hP', hdisj'⟩ := (exists_disjoint_abDipaths_iff_forall_le_encard_separator
    (arcMengerDigraph H K) (Sum.inl '' A) (Sum.inl '' B) k).mpr hsep_min
  choose p' hp'_eq hp'_s hp'_e _ using hP'
  choose a b p ha hb hs' he' hs he harc using
    fun i ↦ arcMenger_project_dipath (p' i) (hp'_s i) (hp'_e i)
  refine ⟨a, b, p, fun i ↦ ⟨ha i, hb i, hs i, he i⟩, fun i j hne heq ↦ ?_,
    fun i j hne heq ↦ ?_, fun i j hne u v ⟨huv₁, huv₂⟩ ↦ ?_⟩
  · have hmem₁ : (p' i).startVertex ∈ (P' i).verts := by rw [← hp'_eq i]; exact ⟨0, rfl⟩
    have hmem₂ : (p' j).startVertex ∈ (P' j).verts := by rw [← hp'_eq j]; exact ⟨0, rfl⟩
    rw [hs' i] at hmem₁; rw [hs' j, ← heq] at hmem₂
    exact Set.disjoint_left.mp (hdisj' hne) hmem₁ hmem₂
  · have hmem₁ : (p' i).endVertex ∈ (P' i).verts := by
      rw [← hp'_eq i]; exact ⟨Fin.last (p' i).len, rfl⟩
    have hmem₂ : (p' j).endVertex ∈ (P' j).verts := by
      rw [← hp'_eq j]; exact ⟨Fin.last (p' j).len, rfl⟩
    rw [he' i] at hmem₁; rw [he' j, ← heq] at hmem₂
    exact Set.disjoint_left.mp (hdisj' hne) hmem₁ hmem₂
  · obtain ⟨e₁, he₁, hmem₁⟩ := harc i u v huv₁; obtain ⟨e₂, he₂, hmem₂⟩ := harc j u v huv₂
    have he_eq : e₁ = e₂ := Subtype.ext (he₁.trans he₂.symm)
    subst he_eq; rw [hp'_eq i] at hmem₁; rw [hp'_eq j] at hmem₂
    exact Set.disjoint_left.mp (hdisj' hne) hmem₁ hmem₂

end ArcMenger

section EdgeDegreeRaysAndAntiRays
variable {V : Type*} {D : Digraph V}

private lemma paramDipath_suffix (p : ParamDipath D) (idx₀ : Fin (p.len + 1)) :
    ∃ q : ParamDipath D,
      q.startVertex = p.toFun idx₀ ∧ q.endVertex = p.endVertex ∧
      q.toSubgraph ≤ p.toSubgraph := by
  let q : ParamDipath D :=
    { len := p.len - idx₀.1
      toFun := fun k ↦ p.toFun ⟨idx₀.1 + k.1, by have := idx₀.2; have := k.2; omega⟩
      injective' := fun k₁ k₂ h ↦ by
        have hval : idx₀.1 + k₁.1 = idx₀.1 + k₂.1 := congrArg Fin.val (p.injective' h)
        exact Fin.ext (by omega)
      adj' := fun k ↦ by
        let j : Fin p.len := ⟨idx₀.1 + k.1, by have := idx₀.2; have := k.2; omega⟩
        rw [(rfl : (⟨idx₀.1 + k.castSucc.1, by have := idx₀.2; have := k.2; omega⟩ :
            Fin (p.len + 1)) = j.castSucc),
          (Fin.ext (by dsimp [j, Fin.succ]; omega) :
            (⟨idx₀.1 + k.succ.1, by have := idx₀.2; have := k.2; omega⟩ :
              Fin (p.len + 1)) = j.succ)]; exact p.adj' j }
  refine ⟨q, rfl, ?_, ⟨?_, ?_⟩⟩
  · rw [paramDipath_endVertex_eq, paramDipath_endVertex_eq]
    dsimp only [q]; congr 1; ext; exact Nat.add_sub_of_le (Nat.le_of_lt_succ idx₀.2)
  · rintro _ ⟨(k : Fin (q.len + 1)), rfl⟩
    dsimp only [q] at k ⊢; exact ⟨⟨idx₀.1 + k.1, by have := idx₀.2; have := k.2; omega⟩, rfl⟩
  · rintro _ _ ⟨(k : Fin q.len), rfl, rfl⟩
    dsimp only [q] at k ⊢
    exact ⟨⟨idx₀.1 + k.1, by have := idx₀.2; have := k.2; omega⟩, rfl, rfl⟩

private lemma paramDipath_prefix (p : ParamDipath D) (idx₁ : Fin (p.len + 1)) :
    ∃ q : ParamDipath D,
      q.len = idx₁.1 ∧
      (∀ (k : Fin (q.len + 1)) (hk : k.1 < p.len + 1), q.toFun k = p.toFun ⟨k.1, hk⟩) ∧
      q.startVertex = p.startVertex ∧ q.endVertex = p.toFun idx₁ ∧
      q.toSubgraph ≤ p.toSubgraph := by
  let q : ParamDipath D :=
    { len := idx₁.1
      toFun := fun k ↦ p.toFun ⟨k.1, by have := idx₁.2; have := k.2; omega⟩
      injective' := fun k₁ k₂ h ↦ by
        have := congrArg Fin.val (p.injective' h); exact Fin.ext this
      adj' := fun k ↦ p.adj' ⟨k.1, by have := idx₁.2; have := k.2; omega⟩ }
  refine ⟨q, rfl, fun _ _ ↦ rfl, rfl, rfl, ⟨?_, ?_⟩⟩
  · rintro _ ⟨(k : Fin (q.len + 1)), rfl⟩
    dsimp only [q] at k ⊢; exact ⟨⟨k.1, by have := idx₁.2; have := k.2; omega⟩, rfl⟩
  · rintro _ _ ⟨(k : Fin q.len), rfl, rfl⟩
    dsimp only [q] at k ⊢; exact ⟨⟨k.1, by have := idx₁.2; have := k.2; omega⟩, rfl, rfl⟩

private lemma arcDisjoint_of_subsingleton_inter_verts {H₁ H₂ : Subgraph D}
    (hR : ∀ u, ¬H₂.Adj u u)
    (hsub : ∀ u v, u ∈ H₁.verts ∩ H₂.verts → v ∈ H₁.verts ∩ H₂.verts → u = v) :
    H₁.ArcDisjoint H₂ := fun u v ⟨h1, h2⟩ ↦
  hR u (hsub u v ⟨(H₁.adj_verts h1).1, (H₂.adj_verts h2).1⟩
    ⟨(H₁.adj_verts h1).2, (H₂.adj_verts h2).2⟩ ▸ h2)

private structure EdgeStage (D : Digraph V) (ω : D.End) (R₀ : Subgraph D) (m : ℕ) where
  r : Fin (m + 1) → ParamRay D
  a : Fin (m + 1) → ℕ
  P_to : Fin (m + 1) → ParamDipath D
  P_from : Fin (m + 1) → ParamDipath D
  P_history : Set V
  hr_mem : ∀ i : Fin (m + 1), (r i).toSubgraph ∈ ω.rays
  hr_disj : Pairwise fun i j : Fin (m + 1) ↦ ((r i).toSubgraph).ArcDisjoint ((r j).toSubgraph)
  hP_to : ∀ i : Fin (m + 1),
    (P_to i).toSubgraph.IsABDipath R₀.verts ((r i).toSubgraph.rayInit (r i (a i))).verts
  hP_from : ∀ i : Fin (m + 1),
    (P_from i).toSubgraph.IsABDipath ((r i).toSubgraph.rayInit (r i (a i))).verts R₀.verts
  hP_sub : ∀ i : Fin (m + 1),
    (P_to i).toSubgraph.verts ⊆ P_history ∧ (P_from i).toSubgraph.verts ⊆ P_history
  hP_hist_fin : P_history.Finite

private noncomputable def baseEdgeStage (ω : D.End) (R₀ : Subgraph D) (hR₀ : R₀ ∈ ω.rays) :
    EdgeStage D ω R₀ 0 :=
  let r₀ : ParamRay D := (paramRayEquiv D).symm ⟨R₀, hR₀.1⟩
  have hr₀_eq : r₀.toSubgraph = R₀ :=
    congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R₀, hR₀.1⟩)
  have hdom : RayDominates D R₀ R₀ := end_rays_dominate hR₀ hR₀
  let ex_to := exists_abDipath_disjoint hdom Set.finite_empty
  let ex_from := exists_abDipath_disjoint hdom Set.finite_empty
  let p_to := Classical.choose ex_to; let p_from := Classical.choose ex_from
  have hU_fin : (p_to.toSubgraph.verts ∪ p_from.toSubgraph.verts).Finite :=
    (Classical.choose_spec ex_to).1.isDipath.verts_finite.union
      (Classical.choose_spec ex_from).1.isDipath.verts_finite
  let ex_a := exists_paramRay_index_gt_finite r₀ _ hU_fin 0; let a₀ := Classical.choose ex_a
  have hpair := rayInit_restrict_pair r₀ a₀
    (by rw [hr₀_eq]; exact (Classical.choose_spec ex_to).1)
    (by rw [hr₀_eq]; exact (Classical.choose_spec ex_from).1) (Classical.choose_spec ex_a).2
  { r := fun _ ↦ r₀, a := fun _ ↦ a₀, P_to := fun _ ↦ p_to, P_from := fun _ ↦ p_from,
    P_history := p_to.toSubgraph.verts ∪ p_from.toSubgraph.verts,
    hr_mem := fun _ ↦ by rw [hr₀_eq]; exact hR₀,
    hr_disj := fun i j hij ↦ (hij (Fin.ext (by omega))).elim,
    hP_to := fun _ ↦ hpair.1, hP_from := fun _ ↦ hpair.2,
    hP_sub := fun _ ↦ ⟨Set.subset_union_left, Set.subset_union_right⟩, hP_hist_fin := hU_fin }

private lemma exists_stepEdgeStage {ω : D.End} {R₀ : Subgraph D} (hR₀ : R₀ ∈ ω.rays)
    (hall : ∀ n : ℕ, ∃ R : Fin n → Subgraph D,
      (∀ i, R i ∈ ω.rays) ∧ Pairwise fun i j ↦ (R i).ArcDisjoint (R j))
    {m : ℕ} (s : EdgeStage D ω R₀ m) :
    ∃ s' : EdgeStage D ω R₀ (m + 1),
      (∀ i : Fin (m + 1), s.a i < s'.a i.castSucc) ∧
      (∀ i : Fin (m + 1), ∀ t ≤ s.a i, s'.r i.castSucc t = s.r i t) ∧
      (∀ i : Fin (m + 1),
        Disjoint (s'.P_to i.castSucc).toSubgraph.verts s.P_history ∧
        Disjoint (s'.P_from i.castSucc).toSubgraph.verts s.P_history) ∧
      s.P_history ⊆ s'.P_history := by
  classical
  let X_seg : Fin (m + 1) → Subgraph D := fun i ↦ (s.r i).toSubgraph.rayInit (s.r i (s.a i))
  let X : Set V := ⋃ i : Fin (m + 1), (X_seg i).verts
  have hX_fin : X.Finite := Set.finite_iUnion fun i ↦ paramRay_rayInit_verts_finite (s.r i) (s.a i)
  choose b hb_gt hb_out using fun i : Fin (m + 1) ↦
    exists_paramRay_index_gt_finite (s.r i) X hX_fin (s.a i)
  let X_b : Set V := ⋃ i : Fin (m + 1), ((s.r i).toSubgraph.rayInit (s.r i (b i))).verts
  have hXb_fin : X_b.Finite := Set.finite_iUnion fun i ↦ paramRay_rayInit_verts_finite (s.r i) (b i)
  obtain ⟨Q_raw, hQ_raw_mem, hQ_raw_disj⟩ := hall (m + 2)
  have hex_tail : ∀ j : Fin (m + 2), ∃ q : ParamRay D,
      q.toSubgraph ∈ ω.rays ∧ q.toSubgraph ≤ Q_raw j ∧ Disjoint q.toSubgraph.verts X_b := by
    intro j
    let q₀ : ParamRay D := (paramRayEquiv D).symm ⟨Q_raw j, (hQ_raw_mem j).1⟩
    have hq₀_eq : q₀.toSubgraph = Q_raw j :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨Q_raw j, (hQ_raw_mem j).1⟩)
    obtain ⟨k, _, hk⟩ := exists_paramRay_index_gt_finite q₀ X_b hXb_fin 0
    let qt : ParamRay D :=
      { toFun := fun n ↦ q₀ (n + k),
        injective' := fun _ _ h ↦ Nat.add_right_cancel (q₀.injective' h),
        adj' := fun n ↦ by simpa [Nat.add_right_comm] using q₀.adj' (n + k) }
    have hqt_eq : qt.toSubgraph = (Q_raw j).rayTail (q₀ k) := by
      rw [← hq₀_eq, ParamRay.rayTail_eq]
    have hq₀_mem : q₀.toSubgraph ∈ ω.rays := by
      rcases hQ_raw_mem j with ⟨_, _, h_mk⟩
      refine ⟨q₀.isRay_toSubgraph, .inl q₀.isRay_toSubgraph, ?_⟩
      rw [← h_mk]; exact congrArg (Quotient.mk (raySetoid D)) (Subtype.ext hq₀_eq)
    refine ⟨qt, ?_, by rw [hqt_eq]; exact (Q_raw j).rayTail_le (q₀ k), ?_⟩
    · rw [hqt_eq, ← hq₀_eq]; exact rayTail_mem_rays hq₀_mem k
    · rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ hvX; have := hk (n + k) hvX; omega
  choose Q hQ_mem hQ_le hQ_disjXb using hex_tail
  have hQ_disj : Pairwise fun j₁ j₂ : Fin (m + 2) ↦
      ((Q j₁).toSubgraph).ArcDisjoint ((Q j₂).toSubgraph) :=
    fun j₁ j₂ hne u v ⟨h1, h2⟩ ↦ hQ_raw_disj hne u v ⟨(hQ_le j₁).2 h1, (hQ_le j₂).2 h2⟩
  let R_tail : Fin (m + 1) → ParamRay D := fun i ↦
    { toFun := fun n ↦ s.r i (n + b i),
      injective' := fun _ _ h ↦ Nat.add_right_cancel ((s.r i).injective' h),
      adj' := fun n ↦ by simpa [Nat.add_right_comm] using (s.r i).adj' (n + b i) }
  have hR_tail_eq : ∀ i, (R_tail i).toSubgraph = (s.r i).toSubgraph.rayTail (s.r i (b i)) :=
    fun i ↦ (ParamRay.rayTail_eq (s.r i) (b i)).symm
  have hR_tail_mem : ∀ i, (R_tail i).toSubgraph ∈ ω.rays := fun i ↦ by
    rw [hR_tail_eq]; exact rayTail_mem_rays (s.hr_mem i) (b i)
  have hR_tail_disj : Pairwise fun i₁ i₂ : Fin (m + 1) ↦
      ((R_tail i₁).toSubgraph).ArcDisjoint ((R_tail i₂).toSubgraph) :=
    fun i₁ i₂ hne u v ⟨h1, h2⟩ ↦ by
      rw [hR_tail_eq] at h1 h2
      exact s.hr_disj hne u v ⟨((s.r i₁).toSubgraph.rayTail_le _).2 h1,
        ((s.r i₂).toSubgraph.rayTail_le _).2 h2⟩
  have hex_Pijk : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)), ∃ P : Fin (m + 1) → ParamDipath D,
      (∀ k, (P k).toSubgraph.IsABDipath
        (R_tail i).toSubgraph.verts (Q j).toSubgraph.verts) ∧
      (Pairwise fun k₁ k₂ ↦ ((P k₁).toSubgraph).ArcDisjoint ((P k₂).toSubgraph)) ∧
      (∀ k, Disjoint (P k).toSubgraph.verts X_b) := fun i j ↦ by
    obtain ⟨P, hP_ab, hP_vd, hP_av⟩ :=
      exists_fin_abDipath_disjoint (end_rays_dominate (hR_tail_mem i) (hQ_mem j)) hXb_fin (m + 1)
    exact ⟨P, hP_ab, fun _ _ hne ↦ (hP_vd hne).arcDisjoint, hP_av⟩
  choose P_ijk hP_ijk_ab hP_ijk_disj hP_ijk_avoid using hex_Pijk
  let B_P : Set V := ⋃ (i : Fin (m + 1)) (j : Fin (m + 2)) (k : Fin (m + 1)),
    (P_ijk i j k).toSubgraph.verts
  have hB_P_fin : B_P.Finite :=
    Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ Set.finite_iUnion fun k ↦
      ((hP_ijk_ab i j k).isDipath).verts_finite
  have hex_h : ∀ i : Fin (m + 1), ∃ h : ℕ, b i ≤ h ∧ ∀ t : ℕ, s.r i t ∈ B_P → t < h := fun i ↦ by
    obtain ⟨h, hgt, ht⟩ := exists_paramRay_index_gt_finite (s.r i) B_P hB_P_fin (b i)
    exact ⟨h, le_of_lt hgt, ht⟩
  choose h_idx hh_ge hh_gt using hex_h
  let B_all : Set V := B_P ∪ ⋃ i : Fin (m + 1),
    ((s.r i).toSubgraph.segment (s.r i (b i)) (s.r i (h_idx i))).verts
  have hB_all_fin : B_all.Finite := hB_P_fin.union
    (Set.finite_iUnion fun i ↦ paramRay_segment_verts_finite (s.r i) (b i) (h_idx i))
  have hex_y_seq : ∀ (n : ℕ) (hn : n ≤ m + 2), ∃ y : Fin n → ℕ,
      (∀ (ℓ : Fin n) (t : ℕ), Q ⟨ℓ.1, by omega⟩ t ∈ B_all → t < y ℓ) ∧
      ∀ (ℓ₁ ℓ₂ : Fin n), ℓ₁.1 < ℓ₂.1 → ∀ t : ℕ,
        Q ⟨ℓ₂.1, by omega⟩ t ∈
          ((Q ⟨ℓ₁.1, by omega⟩).toSubgraph.rayInit (Q ⟨ℓ₁.1, by omega⟩ (y ℓ₁))).verts →
        t < y ℓ₂ := by
    intro n; induction n with
    | zero => intro _; exact ⟨Fin.elim0, fun ℓ ↦ ℓ.elim0, fun ℓ ↦ ℓ.elim0⟩
    | succ n ih =>
      intro hn; obtain ⟨y_p, hy_B, hy_lt⟩ := ih (by omega)
      let U_n : Set V := B_all ∪ ⋃ ℓ : Fin n,
        ((Q ⟨ℓ.1, by omega⟩).toSubgraph.rayInit (Q ⟨ℓ.1, by omega⟩ (y_p ℓ))).verts
      have hU_n_fin : U_n.Finite := hB_all_fin.union
        (Set.finite_iUnion fun ℓ ↦ paramRay_rayInit_verts_finite (Q ⟨ℓ.1, by omega⟩) (y_p ℓ))
      obtain ⟨y_last, _, hy_last⟩ :=
        exists_paramRay_index_gt_finite (Q ⟨n, by omega⟩) U_n hU_n_fin 0
      refine ⟨Fin.lastCases y_last y_p, fun ℓ t ht ↦ ?_, fun ℓ₁ ℓ₂ hlt t ht ↦ ?_⟩
      · cases ℓ using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; exact hy_last t (.inl ht)
        | cast ℓ' => simp only [Fin.lastCases_castSucc]; exact hy_B ℓ' t ht
      · cases ℓ₂ using Fin.lastCases with
        | last => cases ℓ₁ using Fin.lastCases with
          | last => simp at hlt
          | cast ℓ₁' =>
            simp only [Fin.lastCases_castSucc] at ht
            simp only [Fin.lastCases_last]; exact hy_last t (.inr (Set.mem_iUnion.mpr ⟨ℓ₁', ht⟩))
        | cast ℓ₂' => cases ℓ₁ using Fin.lastCases with
          | last => simp at hlt; omega
          | cast ℓ₁' =>
            simp only [Fin.lastCases_castSucc] at ht ⊢; exact hy_lt ℓ₁' ℓ₂' hlt t ht
  obtain ⟨y_idx, hy_gt, hy_seq_lt⟩ := hex_y_seq (m + 2) le_rfl
  let seg_R : Fin (m + 1) → Subgraph D := fun i ↦
    (s.r i).toSubgraph.segment (s.r i (b i)) (s.r i (h_idx i))
  let init_Q : Fin (m + 2) → Subgraph D := fun j ↦ (Q j).toSubgraph.rayInit (Q j (y_idx j))
  let D' : Subgraph D :=
    finSupSubgraph seg_R ⊔
    finSupSubgraph (fun i : Fin (m + 1) ↦
      finSupSubgraph fun j : Fin (m + 2) ↦
        finSupSubgraph fun k : Fin (m + 1) ↦ (P_ijk i j k).toSubgraph) ⊔
    finSupSubgraph init_Q
  have hD'_verts : D'.verts =
      (⋃ i : Fin (m + 1), (seg_R i).verts) ∪ B_P ∪ (⋃ j : Fin (m + 2), (init_Q j).verts) := by
    simp only [D', B_P, Subgraph.verts_sup, finSupSubgraph_verts]
  have hD'_fin : D'.verts.Finite := by
    rw [hD'_verts]
    exact ((Set.finite_iUnion fun i ↦ paramRay_segment_verts_finite (s.r i) (b i) (h_idx i)).union
      hB_P_fin).union (Set.finite_iUnion fun j ↦ paramRay_rayInit_verts_finite (Q j) (y_idx j))
  have hD'_disj_X : Disjoint D'.verts X := by
    rw [hD'_verts, Set.disjoint_union_left, Set.disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Set.disjoint_iUnion_left]; intro i; rw [Set.disjoint_left]; intro v hv hvX
      rw [paramRay_segment_verts] at hv; rcases hv with ⟨t, hbt, _, rfl⟩
      have := hb_out i t hvX; omega
    · rw [Set.disjoint_iUnion_left]; intro i; rw [Set.disjoint_iUnion_left]; intro j
      rw [Set.disjoint_iUnion_left]; intro k
      refine (hP_ijk_avoid i j k).mono_right fun v hv ↦ ?_
      rcases Set.mem_iUnion.mp hv with ⟨i', hvi'⟩; rw [paramRay_rayInit_verts] at hvi'
      rcases hvi' with ⟨t, hta, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i', by
        rw [paramRay_rayInit_verts]; exact ⟨t, hta.trans (le_of_lt (hb_gt i')), rfl⟩⟩
    · rw [Set.disjoint_iUnion_left]; intro j
      refine ((hQ_disjXb j).mono_left (paramRay_rayInit_le (Q j) _).1).mono_right fun v hv ↦ ?_
      rcases Set.mem_iUnion.mp hv with ⟨i', hvi'⟩; rw [paramRay_rayInit_verts] at hvi'
      rcases hvi' with ⟨t, hta, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i', by
        rw [paramRay_rayInit_verts]; exact ⟨t, hta.trans (le_of_lt (hb_gt i')), rfl⟩⟩
  let D'_graph : Digraph V := { Adj := D'.Adj }
  let X_copy : Set (V × Fin (m + 2)) := Set.range fun i : Fin (m + 1) ↦ (s.r i (b i), i.castSucc)
  let Y_copy : Set (V × Fin (m + 2)) := Set.range fun j : Fin (m + 2) ↦ (Q j (y_idx j), j)
  have hD'_arcMenger : ∀ S' : Set ((V × Fin (m + 2)) ⊕ ArcOf D'_graph),
      SeparatesVertices (arcMengerDigraph D'_graph (m + 2))
        (Sum.inl '' X_copy) (Sum.inl '' Y_copy) S' →
      ((m + 1 : ℕ) : ℕ∞) ≤ S'.encard := by
    intro S' hsep; by_contra hlt
    have hlt' : S'.encard < m + 1 := not_le.mp hlt
    obtain ⟨Sf, hSf⟩ := (Set.encard_lt_top_iff.mp (lt_of_lt_of_le hlt' le_top)).exists_finset_coe
    have hSf_lt : Sf.card < m + 1 :=
      Nat.cast_lt.mp (by rw [← Set.encard_coe_eq_coe_finsetCard, hSf]; exact hlt')
    have hex_copy : ∀ w : V, ∃ r : Fin (m + 2), Sum.inl (w, r) ∉ S' := fun w ↦ by
      by_contra hall_w; push Not at hall_w
      let φ : Fin (m + 2) → Sf := fun r ↦ ⟨Sum.inl (w, r), Finset.mem_coe.mp (hSf ▸ hall_w r)⟩
      have hφ_inj : Function.Injective φ := fun r₁ r₂ h ↦
        (Prod.mk.inj (Sum.inl.inj (congrArg Subtype.val h))).2
      have hle := Fintype.card_le_of_injective φ hφ_inj
      simp only [Fintype.card_fin, Fintype.card_coe] at hle; omega
    choose r_copy hr_copy using hex_copy
    have hpigeon_combo : ∀ {n : ℕ} (pt : Fin n → V × Fin (m + 2))
        (A_set : Fin n → Set (V × V)), Function.Injective pt →
        Pairwise (fun a b ↦ Disjoint (A_set a) (A_set b)) → Sf.card < n →
        ∃ a : Fin n, Sum.inl (pt a) ∉ S' ∧
          ∀ e : ArcOf D'_graph, Sum.inr e ∈ S' → e.1 ∉ A_set a := by
      intro n pt A_set hpt hA hlt_n; by_contra hall_a; push Not at hall_a
      have hex_s : ∀ a : Fin n, ∃ s : Sf,
          (s.1 = Sum.inl (pt a)) ∨ (∃ e : ArcOf D'_graph,
            s.1 = Sum.inr e ∧ e.1 ∈ A_set a) := fun a ↦ by
        by_cases hptS : Sum.inl (pt a) ∈ S'
        · exact ⟨⟨Sum.inl (pt a), Finset.mem_coe.mp (hSf ▸ hptS)⟩, .inl rfl⟩
        · obtain ⟨e, heS, heA⟩ := hall_a a hptS
          exact ⟨⟨Sum.inr e, Finset.mem_coe.mp (hSf ▸ heS)⟩, .inr ⟨e, rfl, heA⟩⟩
      choose φ hφ using hex_s
      have hφ_inj : Function.Injective φ := fun a₁ a₂ heq ↦ by
        by_contra hne
        have hv : (φ a₁).1 = (φ a₂).1 := congrArg Subtype.val heq
        rcases hφ a₁ with h1 | ⟨e₁, h1, hm1⟩ <;> rcases hφ a₂ with h2 | ⟨e₂, h2, hm2⟩
        · exact hne (hpt (Sum.inl.inj (h1.symm.trans (hv.trans h2))))
        · rw [h1, h2] at hv; cases hv
        · rw [h1, h2] at hv; cases hv
        · rw [h1, h2] at hv; exact Set.disjoint_left.mp (hA hne) hm1 (Sum.inr.inj hv ▸ hm2)
      have hle := Fintype.card_le_of_injective φ hφ_inj
      simp only [Fintype.card_coe, Fintype.card_fin] at hle; omega
    obtain ⟨i, hi_pt, hiS⟩ := hpigeon_combo (fun i : Fin (m + 1) ↦ (s.r i (b i), i.castSucc))
      (fun i : Fin (m + 1) ↦ {p : V × V | (R_tail i).toSubgraph.Adj p.1 p.2})
      (fun i₁ i₂ h ↦ Fin.castSucc_injective _ (Prod.mk.inj h).2)
      (fun i₁ i₂ hne ↦ Set.disjoint_left.mpr fun p h1 h2 ↦ hR_tail_disj hne p.1 p.2 ⟨h1, h2⟩)
      hSf_lt
    obtain ⟨j, hj_pt, hjS⟩ := hpigeon_combo (fun j : Fin (m + 2) ↦ (Q j (y_idx j), j))
      (fun j : Fin (m + 2) ↦ {p : V × V | (Q j).toSubgraph.Adj p.1 p.2})
      (fun j₁ j₂ h ↦ (Prod.mk.inj h).2)
      (fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun p h1 h2 ↦ hQ_disj hne p.1 p.2 ⟨h1, h2⟩)
      (by have := hSf_lt; omega)
    obtain ⟨k, _, hkS⟩ := hpigeon_combo
      (fun k : Fin (m + 1) ↦ (s.r 0 (b 0), ⟨k.1, by omega⟩))
      (fun k : Fin (m + 1) ↦ {p : V × V | (P_ijk i j k).toSubgraph.Adj p.1 p.2})
      (fun k₁ k₂ h ↦ Fin.ext (by
        have := congrArg Fin.val (Prod.mk.inj h).2; dsimp at this; exact this))
      (fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun p h1 h2 ↦ hP_ijk_disj i j hne p.1 p.2 ⟨h1, h2⟩)
      hSf_lt
    have hxy_ne : s.r i (b i) ≠ Q j (y_idx j) := fun heq ↦ by
      have := hy_gt j (y_idx j) (.inr (Set.mem_iUnion.mpr ⟨i, by
        rw [← heq, paramRay_segment_verts]; exact ⟨b i, le_rfl, hh_ge i, rfl⟩⟩))
      omega
    let r_c (w : V) : Fin (m + 2) :=
      if w = s.r i (b i) then i.castSucc else if w = Q j (y_idx j) then j else r_copy w
    have hr_c : ∀ w : V, Sum.inl (w, r_c w) ∉ S' := fun w ↦ by
      dsimp [r_c]; split_ifs with h1 h2
      · subst h1; exact hi_pt
      · subst h2; exact hj_pt
      · exact hr_copy w
    let p := P_ijk i j k; rcases hP_ijk_ab i j k with ⟨p', hp'_eq, hp'_s, hp'_e, _⟩
    obtain ⟨d_s, hd_s⟩ : p.startVertex ∈ (R_tail i).toSubgraph.verts := by
      rw [paramDipath_startVertex_eq_of_toSubgraph_eq hp'_eq.symm]; exact hp'_s
    have hd_s' : s.r i (b i + d_s) = p.startVertex := by
      simpa [Nat.add_comm] using (hd_s : s.r i (d_s + b i) = p.startVertex)
    have hd_lt_h : b i + d_s ≤ h_idx i := le_of_lt (hh_gt i (b i + d_s)
      (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k,
        by rw [hd_s']; exact ⟨0, rfl⟩⟩⟩⟩))
    obtain ⟨t_e, ht_e⟩ : p.endVertex ∈ (Q j).toSubgraph.verts := by
      rw [paramDipath_endVertex_eq_of_toSubgraph_eq hp'_eq.symm]; exact hp'_e
    have ht_lt_y : t_e ≤ y_idx j := le_of_lt (hy_gt j t_e (Set.mem_union_left _
      (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k,
        by rw [ht_e]; exact ⟨Fin.last p.len, rfl⟩⟩⟩⟩)))
    let M := arcMengerDigraph D'_graph (m + 2)
    have hseg_le : seg_R i ≤ D' :=
      le_trans (finSupSubgraph_le seg_R i) (le_trans le_sup_left le_sup_left)
    have hp_le : p.toSubgraph ≤ D' :=
      le_trans (le_trans (finSupSubgraph_le (fun k' ↦ (P_ijk i j k').toSubgraph) k)
        (le_trans (finSupSubgraph_le (fun j' ↦ finSupSubgraph fun k' ↦
            (P_ijk i j' k').toSubgraph) j)
          (finSupSubgraph_le (fun i' ↦ finSupSubgraph fun j' ↦ finSupSubgraph fun k' ↦
            (P_ijk i' j' k').toSubgraph) i)))
        (le_trans le_sup_right le_sup_left)
    have hinit_le : init_Q j ≤ D' := le_trans (finSupSubgraph_le init_Q j) le_sup_right
    have hlift_rt : ∀ {H_sub : Subgraph D} (hH : H_sub ≤ D')
        (hH_arc : ∀ e : ArcOf D'_graph, Sum.inr e ∈ S' → ¬H_sub.Adj e.1.1 e.1.2)
        {u v : V} (hreach : ReflTransGen H_sub.Adj u v),
        TauCeti.ReachableAvoiding M.AdjHom S'
          (Sum.inl (u, r_c u)) (Sum.inl (v, r_c v)) := by
      intro H_sub hH hH_arc u v hreach
      induction hreach with
      | refl => exact TauCeti.ReachableAvoiding.refl (hr_c _)
      | @tail y z _ hadj ih =>
        let e : ArcOf D'_graph := ⟨(y, z), hH.2 hadj⟩
        have heS : Sum.inr e ∉ S' := fun h ↦ hH_arc e h hadj
        exact (ih.tail (by dsimp [M, arcMengerDigraph]; exact ⟨rfl⟩) heS).tail
          (by dsimp [M, arcMengerDigraph]; exact ⟨rfl⟩) (hr_c _)
    have hseg_sub_le : ∀ {r' : ParamRay D} {a' b' c' : ℕ}, b' ≤ c' →
        r'.toSubgraph.segment (r' a') (r' b') ≤ r'.toSubgraph.segment (r' a') (r' c') := by
      intro r' a' b' c' hbc; refine ⟨fun w hw ↦ ?_, fun u w hadj ↦ ?_⟩
      · simp only [subgraph_segment_eq, Subgraph.verts_inf, induceSubgraph_verts,
          mem_inter_iff, mem_ofPred_eq] at hw ⊢
        exact ⟨hw.1, hw.2.1, hw.2.2.1,
          hw.2.2.2.trans ((paramRay_reflTransGen_iff r' b' c').mpr hbc)⟩
      · simp only [subgraph_segment_eq, Subgraph.adj_inf, induceSubgraph_adj,
          mem_ofPred_eq] at hadj ⊢
        have hrt := (paramRay_reflTransGen_iff r' b' c').mpr hbc
        exact ⟨hadj.1, ⟨hadj.2.1.1, hadj.2.1.2.1, hadj.2.1.2.2.trans hrt⟩,
          ⟨hadj.2.2.1.1, hadj.2.2.1.2.1, hadj.2.2.1.2.2.trans hrt⟩, hadj.2.2.2⟩
    have hwalk1 := hlift_rt (u := s.r i (b i)) (v := p.startVertex) hseg_le
      (fun e heS hadj ↦ by
        simp only [seg_R, subgraph_segment_eq, Subgraph.adj_inf, induceSubgraph_adj,
          ParamRay.toSubgraph_adj, mem_ofPred_eq] at hadj
        rcases hadj with ⟨⟨t, ht1, ht2⟩, ⟨_, hat, _⟩, _, _⟩; rw [← ht1] at hat
        obtain ⟨d, rfl⟩ :=
          Nat.exists_eq_add_of_le ((paramRay_reflTransGen_iff (s.r i) (b i) t).mp hat)
        exact hiS e heS ⟨d, by rw [← ht1]; dsimp [R_tail]; ring_nf,
          by rw [← ht2]; dsimp [R_tail]; ring_nf⟩)
      (by
        rw [← hd_s']; exact reflTransGen_mono_rel (fun _ _ h ↦ (hseg_sub_le hd_lt_h).2 h)
          (paramRay_segment_reflTransGen (s.r i) (Nat.le_add_right (b i) d_s)))
    have hwalk2 := hlift_rt (u := p.startVertex) (v := p.endVertex) hp_le
      (fun e heS hadj ↦ hkS e heS hadj) (paramDipath_reflTransGen p)
    have hwalk3 := hlift_rt (u := p.endVertex) (v := Q j (y_idx j)) hinit_le
      (fun e heS hadj ↦ by
        simp only [init_Q, subgraph_rayInit_eq, Subgraph.adj_inf, induceSubgraph_adj,
          ParamRay.toSubgraph_adj, mem_ofPred_eq] at hadj
        exact hjS e heS hadj.1)
      (by
        rw [← ht_e]
        have hstep_init : ∀ d (hd : t_e + d ≤ y_idx j),
            ReflTransGen (init_Q j).Adj (Q j t_e) (Q j (t_e + d)) := by
          intro d; induction d with
          | zero => intro _; exact .refl
          | succ d ih =>
            intro hd; refine (ih (by omega)).tail ?_
            simp only [init_Q, subgraph_rayInit_eq, Subgraph.adj_inf, induceSubgraph_adj,
              ParamRay.toSubgraph_adj, mem_ofPred_eq]
            exact ⟨⟨t_e + d, rfl, by ring_nf⟩,
              ⟨⟨t_e + d, rfl⟩,
                (paramRay_reflTransGen_iff (Q j) (t_e + d) (y_idx j)).mpr (by omega)⟩,
              ⟨⟨t_e + d + 1, rfl⟩,
                (paramRay_reflTransGen_iff (Q j) (t_e + d + 1) (y_idx j)).mpr hd⟩,
              by simpa [Nat.add_assoc] using (Q j).adj' (t_e + d)⟩
        obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le ht_lt_y
        rw [hd_eq]; exact hstep_init d (by omega))
    have hr_xi : r_c (s.r i (b i)) = i.castSucc := by simp [r_c]
    have hr_yj : r_c (Q j (y_idx j)) = j := by simp [r_c, hxy_ne.symm]
    have hwalk1' : TauCeti.ReachableAvoiding M.AdjHom S'
        (Sum.inl (s.r i (b i), i.castSucc)) (Sum.inl (p.startVertex, r_c p.startVertex)) := by
      convert hwalk1 using 2; exact Prod.ext rfl hr_xi.symm
    have hwalk3' : TauCeti.ReachableAvoiding M.AdjHom S'
        (Sum.inl (p.endVertex, r_c p.endVertex)) (Sum.inl (Q j (y_idx j), j)) := by
      convert hwalk3 using 2; exact Prod.ext rfl hr_yj.symm
    exact (separatesVertices_iff_not_reachableAvoiding M
        (Sum.inl '' X_copy) (Sum.inl '' Y_copy) S').mp
      hsep (Sum.inl (s.r i (b i), i.castSucc)) ⟨(s.r i (b i), i.castSucc), ⟨i, rfl⟩, rfl⟩
      (Sum.inl (Q j (y_idx j), j)) ⟨(Q j (y_idx j), j), ⟨j, rfl⟩, rfl⟩
      ((hwalk1'.trans hwalk2).trans hwalk3')
  obtain ⟨a_m, b_m, pm_sub, hpm_ab, ha_inj, hb_inj, hpm_disj⟩ :=
    arcMenger_of_separator_bound hD'_arcMenger
  let lift_pm (α : Fin (m + 1)) : ParamDipath D :=
    { len := (pm_sub α).len, toFun := (pm_sub α).toFun,
      injective' := (pm_sub α).injective', adj' := fun idx ↦ D'.adj_sub ((pm_sub α).adj' idx) }
  have hlift_sub : ∀ α, (lift_pm α).toSubgraph ≤ D' := fun α ↦
    ⟨by rintro _ ⟨idx, rfl⟩
        by_cases hlen : (pm_sub α).len = 0
        · obtain ⟨i₀, hi₀⟩ := (hpm_ab α).1
          have h0 : (pm_sub α).toFun idx = (a_m α).1 := by
            have hidx0 : idx = 0 := Fin.ext (by
              have := idx.2; dsimp [lift_pm] at this; rw [Fin.val_zero]; omega)
            rw [hidx0]; exact (hpm_ab α).2.2.1
          exact (le_trans (finSupSubgraph_le seg_R i₀) (le_trans le_sup_left le_sup_left)).1
            (by rw [h0, ← hi₀, paramRay_segment_verts]; exact ⟨b i₀, le_rfl, hh_ge i₀, rfl⟩)
        · by_cases hidx : idx.1 < (pm_sub α).len
          · exact (D'.adj_verts ((pm_sub α).adj' ⟨idx.1, hidx⟩)).1
          · let l := (pm_sub α).len - 1
            have hlast : idx = (⟨l, by omega⟩ : Fin (pm_sub α).len).succ :=
              Fin.ext (by have := idx.2; dsimp [lift_pm, l] at this ⊢; omega)
            rw [hlast]; exact (D'.adj_verts ((pm_sub α).adj' ⟨l, by omega⟩)).2,
     by rintro _ _ ⟨idx, rfl, rfl⟩; exact (pm_sub α).adj' idx⟩
  choose start_i hstart_i using fun α : Fin (m + 1) ↦ (hpm_ab α).1
  have hstart_inj : Function.Injective start_i := fun α₁ α₂ heq ↦ by
    by_contra hne
    have h1 : (s.r (start_i α₁) (b (start_i α₁)), (start_i α₁).castSucc) = a_m α₁ := hstart_i α₁
    have h2 : (s.r (start_i α₂) (b (start_i α₂)), (start_i α₂).castSucc) = a_m α₂ := hstart_i α₂
    exact ha_inj hne (h1.symm.trans ((congrArg (fun x ↦ (s.r x (b x), x.castSucc)) heq).trans h2))
  let σ_start : Fin (m + 1) ≃ Fin (m + 1) :=
    Equiv.ofBijective start_i (Finite.injective_iff_bijective.mp hstart_inj)
  let p_raw (i : Fin (m + 1)) : ParamDipath D := lift_pm (σ_start.symm i)
  have hp_raw_start : ∀ i : Fin (m + 1), (p_raw i).startVertex = s.r i (b i) := fun i ↦ by
    have hs1 := (hpm_ab (σ_start.symm i)).2.2.1
    have hs2 : (s.r (start_i (σ_start.symm i)) (b (start_i (σ_start.symm i))),
      (start_i (σ_start.symm i)).castSucc) = a_m (σ_start.symm i) := hstart_i (σ_start.symm i)
    have h_apply : start_i (σ_start.symm i) = i := σ_start.apply_symm_apply i
    rw [h_apply] at hs2; exact hs1.trans (congrArg Prod.fst hs2.symm)
  choose end_j hend_j using fun i : Fin (m + 1) ↦ (hpm_ab (σ_start.symm i)).2.1
  have hend_inj : Function.Injective end_j := fun i₁ i₂ heq ↦ by
    by_contra hne
    have h1 : (Q (end_j i₁) (y_idx (end_j i₁)), end_j i₁) = b_m (σ_start.symm i₁) := hend_j i₁
    have h2 : (Q (end_j i₂) (y_idx (end_j i₂)), end_j i₂) = b_m (σ_start.symm i₂) := hend_j i₂
    exact hb_inj (σ_start.symm.injective.ne hne)
      (h1.symm.trans ((congrArg (fun x ↦ (Q x (y_idx x), x)) heq).trans h2))
  let σ_end : Fin (m + 2) ≃ Fin (m + 2) := extendFinInjToEquiv end_j hend_inj
  let Q' : Fin (m + 2) → ParamRay D := fun j ↦ Q (σ_end j)
  let y' : Fin (m + 2) → ℕ := fun j ↦ y_idx (σ_end j)
  have hp_raw_end : ∀ i : Fin (m + 1),
      (p_raw i).endVertex = Q' i.castSucc (y' i.castSucc) := fun i ↦ by
    have he1 := (hpm_ab (σ_start.symm i)).2.2.2
    have he2 : (Q (end_j i) (y_idx (end_j i)), end_j i) = b_m (σ_start.symm i) := hend_j i
    dsimp [Q', y']
    rw [show σ_end i.castSucc = end_j i from extendFinInjToEquiv_apply_castSucc end_j hend_inj i]
    exact he1.trans (congrArg Prod.fst he2.symm)
  have hex_trim : ∀ i : Fin (m + 1), ∃ d : ℕ × ParamDipath D × ℕ,
      s.a i < d.1 ∧ d.1 ≤ b i ∧ y' i.castSucc ≤ d.2.2 ∧
      d.2.1.startVertex = s.r i d.1 ∧ d.2.1.endVertex = Q' i.castSucc d.2.2 ∧
      d.2.1.toSubgraph ≤ D' ∧ d.2.1.toSubgraph ≤ (p_raw i).toSubgraph ∧
      ((s.r i).toSubgraph.rayInit (s.r i d.1)).verts ∩ d.2.1.toSubgraph.verts = {s.r i d.1} ∧
      d.2.1.toSubgraph.verts ∩
        ((Q' i.castSucc).toSubgraph.rayTail (Q' i.castSucc d.2.2)).verts =
        {Q' i.castSucc d.2.2} := by
    intro i
    have hex_t : ∃ t, s.r i t ∈ (p_raw i).toSubgraph.verts :=
      ⟨b i, by rw [← hp_raw_start i]; exact ⟨0, rfl⟩⟩
    let t₀ := Nat.find hex_t
    have ht₀_mem : s.r i t₀ ∈ (p_raw i).toSubgraph.verts := Nat.find_spec hex_t
    have ht₀_le : t₀ ≤ b i := Nat.find_min' hex_t (by rw [← hp_raw_start i]; exact ⟨0, rfl⟩)
    have ht₀_gt : s.a i < t₀ := by
      by_contra hle; push Not at hle
      exact Set.disjoint_left.mp hD'_disj_X ((hlift_sub (σ_start.symm i)).1 ht₀_mem)
        (Set.mem_iUnion.mpr ⟨i, by rw [paramRay_rayInit_verts]; exact ⟨t₀, hle, rfl⟩⟩)
    rcases ht₀_mem with ⟨idx₀, hidx₀⟩
    obtain ⟨p_tr, hp_tr_s, hp_tr_e, hp_tr_le⟩ := paramDipath_suffix (p_raw i) idx₀
    let Q_tail_i := (Q' i.castSucc).toSubgraph.rayTail (Q' i.castSucc (y' i.castSucc))
    have hex_idx₁ : ∃ k : ℕ, ∃ hk : k < p_tr.len + 1, p_tr.toFun ⟨k, hk⟩ ∈ Q_tail_i.verts :=
      ⟨p_tr.len, Nat.lt_succ_self _, by
        change p_tr.endVertex ∈ Q_tail_i.verts
        rw [hp_tr_e.trans (hp_raw_end i)]; dsimp only [Q_tail_i]; rw [ParamRay.rayTail_eq]
        exact ⟨0, by simp⟩⟩
    let k₁ := Nat.find hex_idx₁; obtain ⟨hk₁_lt, hk₁_mem⟩ := Nat.find_spec hex_idx₁
    obtain ⟨p_fin, hp_fin_len, hp_fin_apply, hp_fin_s, hp_fin_e, hp_fin_le⟩ :=
      paramDipath_prefix p_tr ⟨k₁, hk₁_lt⟩
    have hk₁_mem' : p_tr.toFun ⟨k₁, hk₁_lt⟩ ∈
        ((Q' i.castSucc).toSubgraph.rayTail (Q' i.castSucc (y' i.castSucc))).verts := hk₁_mem
    rw [ParamRay.rayTail_eq] at hk₁_mem'; rcases hk₁_mem' with ⟨d₁, hd₁⟩
    refine ⟨(t₀, p_fin, d₁ + y' i.castSucc), ht₀_gt, ht₀_le, Nat.le_add_left _ _,
      hp_fin_s.trans (hp_tr_s.trans hidx₀), hp_fin_e.trans hd₁.symm,
      (hp_fin_le.trans hp_tr_le).trans (hlift_sub (σ_start.symm i)), hp_fin_le.trans hp_tr_le,
      ?_, ?_⟩
    · ext v; refine ⟨fun ⟨hvR, hvP⟩ ↦ ?_, by
        rintro rfl; exact ⟨by rw [paramRay_rayInit_verts]; exact ⟨t₀, le_rfl, rfl⟩,
          by rw [← hp_fin_s.trans (hp_tr_s.trans hidx₀)]; exact ⟨0, rfl⟩⟩⟩
      rw [paramRay_rayInit_verts] at hvR; rcases hvR with ⟨t, htt₀, rfl⟩
      have ht_ge : t₀ ≤ t := Nat.find_min' hex_t ((hp_fin_le.trans hp_tr_le).1 hvP)
      have hteq : t = t₀ := by omega
      subst hteq; exact Set.mem_singleton _
    · ext v; refine ⟨fun ⟨hvP, hvQ⟩ ↦ ?_, by
        rintro rfl; exact ⟨by rw [← hp_fin_e.trans hd₁.symm]; exact ⟨Fin.last _, rfl⟩,
          by rw [ParamRay.rayTail_eq]; exact ⟨0, by simp⟩⟩⟩
      rcases hvP with ⟨idx_v, rfl⟩
      have hp_len : (t₀, p_fin, d₁ + y' i.castSucc).2.1.len = k₁ := hp_fin_len
      have hidx_lt_k₁ : idx_v.1 < k₁ + 1 := by have := idx_v.2; omega
      have hidx_v_lt : idx_v.1 < p_tr.len + 1 := by omega
      have hmem_base : p_tr.toFun ⟨idx_v.1, hidx_v_lt⟩ ∈ Q_tail_i.verts := by
        dsimp only [Q_tail_i] at hvQ ⊢; rw [ParamRay.rayTail_eq] at hvQ; rw [ParamRay.rayTail_eq]
        rcases hvQ with ⟨d₂, hd₂⟩; refine ⟨d₂ + d₁, ?_⟩
        calc (Q' i.castSucc).toFun (d₂ + d₁ + y' i.castSucc)
            = (Q' i.castSucc).toFun (d₂ + (d₁ + y' i.castSucc)) := by congr 1; ring
          _ = p_fin.toFun idx_v := hd₂
          _ = p_tr.toFun ⟨idx_v.1, hidx_v_lt⟩ := hp_fin_apply idx_v hidx_v_lt
      have hge : k₁ ≤ idx_v.1 := Nat.find_min' hex_idx₁ ⟨_, hmem_base⟩
      have hkeq : idx_v.1 = k₁ := by omega
      have hveq : p_fin.toFun idx_v = p_fin.endVertex := by
        rw [paramDipath_endVertex_eq]; congr 1; exact Fin.ext (hkeq.trans hp_len.symm)
      rw [hveq, hp_fin_e.trans hd₁.symm]; exact Set.mem_singleton _
  choose trim_d ht_gt ht_le hy_cast_ge hp_tr_s hp_tr_e hp_tr_D' hp_tr_raw hdisj_rp hdisj_pq
    using hex_trim
  let b' (i : Fin (m + 1)) : ℕ := (trim_d i).1
  let p_path (i : Fin (m + 1)) : ParamDipath D := (trim_d i).2.1
  let y'' (i : Fin (m + 1)) : ℕ := (trim_d i).2.2
  have hp_path_disj : Pairwise fun i₁ i₂ : Fin (m + 1) ↦
      (p_path i₁).toSubgraph.ArcDisjoint (p_path i₂).toSubgraph := fun i₁ i₂ hne u v ⟨h1, h2⟩ ↦
    hpm_disj (σ_start.symm.injective.ne hne) u v ⟨(hp_tr_raw i₁).2 h1, (hp_tr_raw i₂).2 h2⟩
  have hdisj_rq : ∀ i : Fin (m + 1),
      Disjoint ((s.r i).toSubgraph.rayInit (s.r i (b' i))).verts
        ((Q' i.castSucc).toSubgraph.rayTail (Q' i.castSucc (y'' i))).verts := fun i ↦
    ((hQ_disjXb (σ_end i.castSucc)).symm.mono
      (fun v hv ↦ by
        rw [paramRay_rayInit_verts] at hv; rcases hv with ⟨t, htb, rfl⟩
        exact Set.mem_iUnion.mpr ⟨i, by
          rw [paramRay_rayInit_verts]; exact ⟨t, htb.trans (ht_le i), rfl⟩⟩)
      (fun v hv ↦ by
        rw [ParamRay.rayTail_eq] at hv; rcases hv with ⟨d, rfl⟩; exact ⟨d + y'' i, rfl⟩))
  let r_ext (i : Fin (m + 1)) : ParamRay D :=
    concatParamRay (s.r i) (b' i) (p_path i) (Q' i.castSucc) (y'' i)
      (hp_tr_s i) (hp_tr_e i) (hdisj_rp i) (hdisj_pq i) (hdisj_rq i)
  let q_last := Q' (Fin.last (m + 1))
  obtain ⟨k_last, _, hk_last⟩ := exists_paramRay_index_gt_finite q_last D'.verts hD'_fin 0
  let r_last : ParamRay D :=
    { toFun := fun n ↦ q_last (n + k_last),
      injective' := fun _ _ h ↦ Nat.add_right_cancel (q_last.injective' h),
      adj' := fun n ↦ by simpa [Nat.add_right_comm] using q_last.adj' (n + k_last) }
  have hr_last_eq : r_last.toSubgraph = q_last.toSubgraph.rayTail (q_last k_last) :=
    (ParamRay.rayTail_eq q_last k_last).symm
  have hr_last_mem : r_last.toSubgraph ∈ ω.rays := by
    rw [hr_last_eq]; exact rayTail_mem_rays (hQ_mem _) k_last
  have hr_last_disj_D' : Disjoint r_last.toSubgraph.verts D'.verts := by
    rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ hvD; have := hk_last (n + k_last) hvD; omega
  let r_next : Fin (m + 2) → ParamRay D := Fin.lastCases r_last r_ext
  have hr_ext_mem : ∀ i : Fin (m + 1), (r_ext i).toSubgraph ∈ ω.rays := fun i ↦ by
    have htail_eq := concatParamRay_rayTail_eq (s.r i) (b' i) (p_path i)
      (Q' i.castSucc) (y'' i) (hp_tr_s i) (hp_tr_e i) (hdisj_rp i) (hdisj_pq i) (hdisj_rq i)
    have htail_mem := rayTail_mem_rays (hQ_mem (σ_end i.castSucc)) (y'' i + 1)
    rw [← htail_eq] at htail_mem
    exact mem_rays_of_rayEquiv htail_mem (r_ext i).isRay_toSubgraph
      (Quotient.exact (End.rayTail_mk (r_ext i).isRay_toSubgraph
        ⟨b' i + (p_path i).len + 1, rfl⟩))
  have hr_ext_sub : ∀ i : Fin (m + 1),
      (r_ext i).toSubgraph ≤
        (s.r i).toSubgraph.rayInit (s.r i (b' i)) ⊔ (p_path i).toSubgraph ⊔
          (Q' i.castSucc).toSubgraph.rayTail (Q' i.castSucc (y'' i)) := by
    intro i; refine ⟨fun v hv ↦ ?_, fun u v ⟨n, hu, hv⟩ ↦ ?_⟩
    · rw [concatParamRay_verts] at hv
      rcases hv with (h1 | h2) | h3; exacts [.inl (.inl h1), .inl (.inr h2), .inr h3]
    · subst hu; subst hv; dsimp only [r_ext]; simp only [concatParamRay_apply]
      by_cases hn1 : n + 1 ≤ b' i
      · simp only [show n ≤ b' i by omega, hn1, ↓reduceDIte]; left; left
        simp only [subgraph_rayInit_eq, Subgraph.adj_inf, induceSubgraph_adj,
          ParamRay.toSubgraph_adj, mem_ofPred_eq]
        exact ⟨⟨n, rfl, rfl⟩,
          ⟨⟨n, rfl⟩, (paramRay_reflTransGen_iff (s.r i) n (b' i)).mpr (by omega)⟩,
          ⟨⟨n + 1, rfl⟩, (paramRay_reflTransGen_iff (s.r i) (n + 1) (b' i)).mpr hn1⟩,
          (s.r i).adj' n⟩
      · by_cases hn0 : n ≤ b' i
        · have hna : n = b' i := by omega
          subst n; by_cases hp0 : (p_path i).len = 0
          · simp only [hp0, Nat.add_zero, le_rfl, hn1, ↓reduceDIte]; right
            have hse : s.r i (b' i) = Q' i.castSucc (y'' i) :=
              (hp_tr_s i).symm.trans ((by
                simp [paramDipath_startVertex_eq, paramDipath_endVertex_eq,
                  (Fin.ext (by simp [hp0]) : Fin.last (p_path i).len = 0)] :
                (p_path i).startVertex = (p_path i).endVertex).trans (hp_tr_e i))
            rw [hse, show y'' i + (b' i + 1 - b' i) = y'' i + 1 by omega, ParamRay.rayTail_eq]
            exact ⟨0, by simp, congrArg _ (Nat.add_comm 1 _)⟩
          · simp only [le_rfl, hn1, show b' i + 1 ≤ b' i + (p_path i).len by omega, ↓reduceDIte]
            left; right; let i0 : Fin (p_path i).len := ⟨0, Nat.pos_of_ne_zero hp0⟩
            rw [← hp_tr_s i, (Fin.ext (by simp [i0]) :
              (⟨b' i + 1 - b' i, by omega⟩ : Fin ((p_path i).len + 1)) = i0.succ)]
            exact ⟨i0, rfl, rfl⟩
        · by_cases hn2 : n + 1 ≤ b' i + (p_path i).len
          · simp only [hn0, show n ≤ b' i + (p_path i).len by omega, hn1, hn2, ↓reduceDIte]
            left; right; let idx : Fin (p_path i).len := ⟨n - b' i, by omega⟩
            exact ⟨idx, rfl, congrArg _ (Fin.ext (by dsimp [idx]; omega))⟩
          · by_cases hn2' : n ≤ b' i + (p_path i).len
            · have hneq : n = b' i + (p_path i).len := by omega
              simp only [hn0, hn2', hn1, hn2, ↓reduceDIte]; right
              have heq_e : (p_path i).toFun ⟨n - b' i, by omega⟩ = Q' i.castSucc (y'' i) := by
                rw [(Fin.ext (by dsimp; omega) :
                  (⟨n - b' i, by omega⟩ : Fin ((p_path i).len + 1)) = Fin.last (p_path i).len)]
                exact hp_tr_e i
              rw [heq_e, show y'' i + (n + 1 - (b' i + (p_path i).len)) = y'' i + 1 by omega,
                ParamRay.rayTail_eq]; exact ⟨0, by simp, congrArg _ (Nat.add_comm 1 _)⟩
            · simp only [hn0, hn2', hn1, hn2, ↓reduceDIte]; right; rw [ParamRay.rayTail_eq]
              refine ⟨n - (b' i + (p_path i).len), by ring_nf, ?_⟩
              rw [show y'' i + (n + 1 - (b' i + (p_path i).len)) =
                n - (b' i + (p_path i).len) + 1 + y'' i by omega]
  have hXinit_le_Xb : ∀ i,
      (s.r i).toSubgraph.rayInit (s.r i (b' i)) ≤
        (s.r i).toSubgraph.rayInit (s.r i (b i)) := fun i ↦ by
    refine ⟨fun w hw ↦ ?_, fun u v hab ↦ ?_⟩
    · rw [paramRay_rayInit_verts] at hw ⊢; rcases hw with ⟨t, ht, rfl⟩
      exact ⟨t, ht.trans (ht_le i), rfl⟩
    · simp only [subgraph_rayInit_eq, Subgraph.adj_inf, induceSubgraph_adj,
        mem_ofPred_eq] at hab ⊢
      have hrt := (paramRay_reflTransGen_iff (s.r i) (b' i) (b i)).mpr (ht_le i)
      exact ⟨hab.1, ⟨hab.2.1.1, hab.2.1.2.trans hrt⟩,
        ⟨hab.2.2.1.1, hab.2.2.1.2.trans hrt⟩, hab.2.2.2⟩
  have hXinit_mem_Xb : ∀ {i u},
      u ∈ ((s.r i).toSubgraph.rayInit (s.r i (b' i))).verts → u ∈ X_b :=
    fun {i _} hu ↦ Set.mem_iUnion.mpr ⟨i, (hXinit_le_Xb i).1 hu⟩
  have hD'_arcDisj_Xinit : ∀ i : Fin (m + 1),
      D'.ArcDisjoint ((s.r i).toSubgraph.rayInit (s.r i (b' i))) := by
    intro i u v ⟨hD_uv, hX_uv⟩; have hXb_uv := (hXinit_le_Xb i).2 hX_uv
    rcases hD_uv with (hseg | hP) | hQ
    · rcases finSupSubgraph_adj seg_R hseg with ⟨i', hi'⟩
      by_cases hii' : i = i'
      · subst hii'
        refine arcDisjoint_of_subsingleton_inter_verts
          (fun w hw ↦ by
            rcases hw.1 with ⟨t, ht1, ht2⟩
            exact absurd ((s.r i).injective' (ht1.trans ht2.symm)) (by omega))
          (fun a b_v ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ ?_) u v ⟨hi', hXb_uv⟩
        rw [paramRay_segment_verts] at ha1 hb1; rw [paramRay_rayInit_verts] at ha2 hb2
        rcases ha1 with ⟨ta1, hba1, _, rfl⟩; rcases ha2 with ⟨ta2, hab2, hta_eq⟩
        rcases hb1 with ⟨tb1, hbb1, _, rfl⟩; rcases hb2 with ⟨tb2, hbb2, htb_eq⟩
        cases (s.r i).injective' hta_eq; cases (s.r i).injective' htb_eq
        have hta1 : ta1 = b i := by omega
        have htb1 : tb1 = b i := by omega
        subst hta1 htb1; rfl
      · exact s.hr_disj hii' u v
          ⟨(paramRay_rayInit_le (s.r i) _).2 hXb_uv, (paramRay_segment_le (s.r i') _ _).2 hi'⟩
    · rcases finSupSubgraph_adj _ hP with ⟨i', hP'⟩
      rcases finSupSubgraph_adj _ hP' with ⟨j', hP''⟩
      rcases finSupSubgraph_adj _ hP'' with ⟨k', hP'''⟩
      exact Set.disjoint_left.mp (hP_ijk_avoid i' j' k')
        ((P_ijk i' j' k').toSubgraph.adj_verts hP''').1
        (hXinit_mem_Xb (((s.r i).toSubgraph.rayInit _).adj_verts hX_uv).1)
    · rcases finSupSubgraph_adj init_Q hQ with ⟨j', hQ'⟩
      exact Set.disjoint_left.mp (hQ_disjXb j')
        ((paramRay_rayInit_le (Q j') _).1 ((init_Q j').adj_verts hQ').1)
        (hXinit_mem_Xb (((s.r i).toSubgraph.rayInit _).adj_verts hX_uv).1)
  have hD'_arcDisj_Qtail : ∀ j : Fin (m + 2),
      D'.ArcDisjoint ((Q j).toSubgraph.rayTail (Q j (y_idx j))) := by
    intro j u v ⟨hD_uv, hQ_uv⟩
    have hv_tail : u ∈ ((Q j).toSubgraph.rayTail (Q j (y_idx j))).verts :=
      ((Q j).toSubgraph.rayTail _).adj_verts hQ_uv |>.1
    rw [ParamRay.rayTail_eq] at hv_tail; rcases hv_tail with ⟨d, rfl⟩
    rcases hD_uv with (hseg | hP) | hinit
    · rcases finSupSubgraph_adj seg_R hseg with ⟨i', hi'⟩
      have := hy_gt j (d + y_idx j) (.inr (Set.mem_iUnion.mpr ⟨i', ((seg_R i').adj_verts hi').1⟩))
      omega
    · rcases finSupSubgraph_adj _ hP with ⟨i', hP'⟩
      rcases finSupSubgraph_adj _ hP' with ⟨j', hP''⟩
      rcases finSupSubgraph_adj _ hP'' with ⟨k', hP'''⟩
      have := hy_gt j (d + y_idx j) (.inl (Set.mem_iUnion.mpr ⟨i', Set.mem_iUnion.mpr ⟨j',
        Set.mem_iUnion.mpr ⟨k', ((P_ijk i' j' k').toSubgraph.adj_verts hP''').1⟩⟩⟩))
      omega
    · rcases finSupSubgraph_adj init_Q hinit with ⟨j', hQ'⟩
      by_cases hjj' : j = j'
      · subst hjj'
        simp only [init_Q, subgraph_rayInit_eq, Subgraph.adj_inf, induceSubgraph_adj,
          ParamRay.toSubgraph_adj, mem_ofPred_eq] at hQ'
        rcases hQ' with ⟨⟨t₁, ht₁, ht₁_v⟩, hu, hv, _⟩
        have ht₁_eq : t₁ = d + y_idx j := (Q j).injective' ht₁; subst ht₁_eq
        have h1 : d + y_idx j ≤ y_idx j := (paramRay_reflTransGen_iff (Q j) _ _).mp hu.2
        have h2 : d + y_idx j + 1 ≤ y_idx j :=
          (paramRay_reflTransGen_iff (Q j) _ _).mp (ht₁_v ▸ hv.2)
        omega
      · exact hQ_disj hjj' _ _
          ⟨((Q j).toSubgraph.rayTail_le _).2 hQ_uv, (paramRay_rayInit_le (Q j') _).2 hQ'⟩
  have hQtail_sub_le : ∀ i : Fin (m + 1),
      (Q' i.castSucc).toSubgraph.rayTail (Q' i.castSucc (y'' i)) ≤
        (Q' i.castSucc).toSubgraph.rayTail (Q' i.castSucc (y' i.castSucc)) := fun i ↦ by
    refine ⟨fun v hv ↦ ?_, fun u v hab ↦ ?_⟩
    · rw [ParamRay.rayTail_eq] at hv; rw [ParamRay.rayTail_eq]; rcases hv with ⟨d, rfl⟩
      exact ⟨d + (y'' i - y' i.castSucc), by
        have := hy_cast_ge i; dsimp [Q', y', y''] at this ⊢; congr 1; omega⟩
    · rw [ParamRay.rayTail_eq] at hab; rw [ParamRay.rayTail_eq]; rcases hab with ⟨d, rfl, rfl⟩
      have hsub : d + (y'' i - y' i.castSucc) + y' i.castSucc = d + y'' i := by
        have := hy_cast_ge i; dsimp [y''] at this ⊢; omega
      exact ⟨d + (y'' i - y' i.castSucc), by dsimp [Q']; rw [hsub],
        by dsimp [Q']; congr 1; omega⟩
  have hr_next_disj : Pairwise fun j₁ j₂ : Fin (m + 2) ↦
      ((r_next j₁).toSubgraph).ArcDisjoint ((r_next j₂).toSubgraph) := by
    have hext_disj : Pairwise fun i₁ i₂ : Fin (m + 1) ↦
        ((r_ext i₁).toSubgraph).ArcDisjoint ((r_ext i₂).toSubgraph) := by
      intro i₁ i₂ hne u v ⟨h1, h2⟩
      have hQ_ne : σ_end i₁.castSucc ≠ σ_end i₂.castSucc :=
        σ_end.injective.ne ((Fin.castSucc_injective (m + 1)).ne hne)
      rcases (hr_ext_sub i₁).2 h1 with (hX₁ | hP₁) | hQ₁ <;>
        rcases (hr_ext_sub i₂).2 h2 with (hX₂ | hP₂) | hQ₂
      · exact s.hr_disj hne u v ⟨(paramRay_rayInit_le _ _).2 hX₁, (paramRay_rayInit_le _ _).2 hX₂⟩
      · exact hD'_arcDisj_Xinit i₁ u v ⟨(hp_tr_D' i₂).2 hP₂, hX₁⟩
      · exact Set.disjoint_left.mp (hQ_disjXb (σ_end i₂.castSucc))
          (((Q' i₂.castSucc).toSubgraph.rayTail_le _).1
            (((Q' i₂.castSucc).toSubgraph.rayTail _).adj_verts hQ₂).1)
          (hXinit_mem_Xb (((s.r i₁).toSubgraph.rayInit _).adj_verts hX₁).1)
      · exact hD'_arcDisj_Xinit i₂ u v ⟨(hp_tr_D' i₁).2 hP₁, hX₂⟩
      · exact hp_path_disj hne u v ⟨hP₁, hP₂⟩
      · exact hD'_arcDisj_Qtail (σ_end i₂.castSucc) u v
          ⟨(hp_tr_D' i₁).2 hP₁, (hQtail_sub_le i₂).2 hQ₂⟩
      · exact Set.disjoint_left.mp (hQ_disjXb (σ_end i₁.castSucc))
          (((Q' i₁.castSucc).toSubgraph.rayTail_le _).1
            (((Q' i₁.castSucc).toSubgraph.rayTail _).adj_verts hQ₁).1)
          (hXinit_mem_Xb (((s.r i₂).toSubgraph.rayInit _).adj_verts hX₂).1)
      · exact hD'_arcDisj_Qtail (σ_end i₁.castSucc) u v
          ⟨(hp_tr_D' i₂).2 hP₂, (hQtail_sub_le i₁).2 hQ₁⟩
      · exact hQ_disj hQ_ne u v
          ⟨((Q' i₁.castSucc).toSubgraph.rayTail_le _).2 hQ₁,
           ((Q' i₂.castSucc).toSubgraph.rayTail_le _).2 hQ₂⟩
    have hlast_ext : ∀ i : Fin (m + 1),
        (r_last.toSubgraph).ArcDisjoint ((r_ext i).toSubgraph) := by
      intro i u v ⟨h1, h2⟩
      have hQ_ne : σ_end (Fin.last (m + 1)) ≠ σ_end i.castSucc :=
        σ_end.injective.ne (Fin.ne_of_val_ne (by have := i.2; simp; omega))
      rcases (hr_ext_sub i).2 h2 with (hX | hP) | hQ
      · exact Set.disjoint_left.mp (hQ_disjXb (σ_end (Fin.last (m + 1))))
          ((hr_last_eq ▸ (q_last.toSubgraph.rayTail_le _).1) (r_last.toSubgraph.adj_verts h1).1)
          (hXinit_mem_Xb (((s.r i).toSubgraph.rayInit _).adj_verts hX).1)
      · exact Set.disjoint_left.mp hr_last_disj_D' (r_last.toSubgraph.adj_verts h1).1
          ((hp_tr_D' i).1 ((p_path i).toSubgraph.adj_verts hP).1)
      · exact hQ_disj hQ_ne u v
          ⟨(hr_last_eq ▸ (q_last.toSubgraph.rayTail_le _).2) h1,
           ((Q' i.castSucc).toSubgraph.rayTail_le _).2 hQ⟩
    intro j₁ j₂ hne
    cases j₁ using Fin.lastCases with
    | last => cases j₂ using Fin.lastCases with
      | last => exact (hne rfl).elim
      | cast i₂ =>
        simp only [r_next, Fin.lastCases_last, Fin.lastCases_castSucc]; exact hlast_ext i₂
    | cast i₁ => cases j₂ using Fin.lastCases with
      | last =>
        simp only [r_next, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact fun u v ⟨h1, h2⟩ ↦ hlast_ext i₁ u v ⟨h2, h1⟩
      | cast i₂ =>
        simp only [r_next, Fin.lastCases_castSucc]
        exact hext_disj fun h ↦ hne (congrArg Fin.castSucc h)
  have hex_next_cast : ∀ i : Fin (m + 1), ∃ d : ParamDipath D × ParamDipath D × ℕ,
      s.a i < d.2.2 ∧ Disjoint d.1.toSubgraph.verts s.P_history ∧
      Disjoint d.2.1.toSubgraph.verts s.P_history ∧
      d.1.toSubgraph.IsABDipath R₀.verts ((r_ext i).toSubgraph.rayInit (r_ext i d.2.2)).verts ∧
      d.2.1.toSubgraph.IsABDipath
        ((r_ext i).toSubgraph.rayInit (r_ext i d.2.2)).verts R₀.verts := by
    intro i
    obtain ⟨p_to, hp_to_ab, hp_to_disj⟩ :=
      exists_abDipath_disjoint (end_rays_dominate hR₀ (hr_ext_mem i)) s.hP_hist_fin
    obtain ⟨p_from, hp_from_ab, hp_from_disj⟩ :=
      exists_abDipath_disjoint (end_rays_dominate (hr_ext_mem i) hR₀) s.hP_hist_fin
    obtain ⟨a_new, ha_gt, ha_bound⟩ := exists_paramRay_index_gt_finite (r_ext i) _
      ((hp_to_ab.isDipath.verts_finite).union (hp_from_ab.isDipath.verts_finite)) (s.a i)
    obtain ⟨h1, h2⟩ := rayInit_restrict_pair (r_ext i) a_new hp_to_ab hp_from_ab ha_bound
    exact ⟨(p_to, p_from, a_new), ha_gt, hp_to_disj, hp_from_disj, h1, h2⟩
  choose d_cast hd_cast_a hd_cast_disj_to hd_cast_disj_from hd_cast_to hd_cast_from
    using hex_next_cast
  obtain ⟨p_to_last, hp_to_last_ab, _⟩ :=
    exists_abDipath_disjoint (end_rays_dominate hR₀ hr_last_mem) s.hP_hist_fin
  obtain ⟨p_from_last, hp_from_last_ab, _⟩ :=
    exists_abDipath_disjoint (end_rays_dominate hr_last_mem hR₀) s.hP_hist_fin
  have hU_last_fin : (p_to_last.toSubgraph.verts ∪ p_from_last.toSubgraph.verts).Finite :=
    (hp_to_last_ab.isDipath.verts_finite).union (hp_from_last_ab.isDipath.verts_finite)
  obtain ⟨a_last, _, ha_last_bound⟩ := exists_paramRay_index_gt_finite r_last _ hU_last_fin 0
  obtain ⟨hp_to_last_init, hp_from_last_init⟩ :=
    rayInit_restrict_pair r_last a_last hp_to_last_ab hp_from_last_ab ha_last_bound
  let a_next : Fin (m + 2) → ℕ := Fin.lastCases a_last (fun i ↦ (d_cast i).2.2)
  let P_to_next : Fin (m + 2) → ParamDipath D := Fin.lastCases p_to_last (fun i ↦ (d_cast i).1)
  let P_from_next : Fin (m + 2) → ParamDipath D :=
    Fin.lastCases p_from_last (fun i ↦ (d_cast i).2.1)
  let P_hist_next : Set V := s.P_history ∪
    ⋃ j : Fin (m + 2), ((P_to_next j).toSubgraph.verts ∪ (P_from_next j).toSubgraph.verts)
  have hfin_j : ∀ j : Fin (m + 2),
      ((P_to_next j).toSubgraph.verts ∪ (P_from_next j).toSubgraph.verts).Finite := fun j ↦ by
    cases j using Fin.lastCases with
    | last => simp only [P_to_next, P_from_next, Fin.lastCases_last]; exact hU_last_fin
    | cast i =>
      simp only [P_to_next, P_from_next, Fin.lastCases_castSucc]
      exact (hd_cast_to i).isDipath.verts_finite.union (hd_cast_from i).isDipath.verts_finite
  refine ⟨
    { r := r_next, a := a_next, P_to := P_to_next, P_from := P_from_next, P_history := P_hist_next,
      hr_mem := fun j ↦ by cases j using Fin.lastCases with
        | last => simp only [r_next, Fin.lastCases_last]; exact hr_last_mem
        | cast i => simp only [r_next, Fin.lastCases_castSucc]; exact hr_ext_mem i,
      hr_disj := hr_next_disj,
      hP_to := fun j ↦ by cases j using Fin.lastCases with
        | last => simp only [r_next, a_next, P_to_next, Fin.lastCases_last]; exact hp_to_last_init
        | cast i =>
          simp only [r_next, a_next, P_to_next, Fin.lastCases_castSucc]; exact hd_cast_to i,
      hP_from := fun j ↦ by cases j using Fin.lastCases with
        | last =>
          simp only [r_next, a_next, P_from_next, Fin.lastCases_last]; exact hp_from_last_init
        | cast i =>
          simp only [r_next, a_next, P_from_next, Fin.lastCases_castSucc]; exact hd_cast_from i,
      hP_sub := fun j ↦
        ⟨fun v hv ↦ Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, Set.mem_union_left _ hv⟩),
         fun v hv ↦ Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, Set.mem_union_right _ hv⟩)⟩,
      hP_hist_fin := s.hP_hist_fin.union (Set.finite_iUnion hfin_j) },
    fun i ↦ by simp only [a_next, Fin.lastCases_castSucc]; exact hd_cast_a i,
    fun i t ht ↦ by
      dsimp only; simp only [r_next, Fin.lastCases_castSucc]
      exact concatParamRay_apply_le _ _ _ _ _ _ _ _ _ _ (ht.trans (le_of_lt (ht_gt i))),
    fun i ↦ by
      simp only [P_to_next, P_from_next, Fin.lastCases_castSucc]
      exact ⟨hd_cast_disj_to i, hd_cast_disj_from i⟩,
    Set.subset_union_left⟩

/-- **Theorem `\label{thm:EdgeDegree}` `\rm (i)` (countable family)**: If an end `ω` of a digraph
`D` contains `n` pairwise arc-disjoint rays for every `n : ℕ`, then `ω` contains a countably
infinite family `R : ℕ → Subgraph D` of pairwise arc-disjoint rays. -/
theorem thm_edgeDegree_rays_countable {V : Type*} {D : Digraph V} {ω : D.End}
    (h : ∀ n : ℕ, ∃ R : Fin n → Subgraph D,
      (∀ i, R i ∈ ω.rays) ∧ Pairwise fun i j ↦ (R i).ArcDisjoint (R j)) :
    ∃ R : ℕ → Subgraph D, (∀ n, R n ∈ ω.rays) ∧ Pairwise fun i j ↦ (R i).ArcDisjoint (R j) := by
  classical
  obtain ⟨R₁, hR₁_mem, _⟩ := h 1; let R₀ : Subgraph D := R₁ 0; have hR₀ : R₀ ∈ ω.rays := hR₁_mem 0
  let stepFn : ∀ m : ℕ, ∀ s : EdgeStage D ω R₀ m,
      {s' : EdgeStage D ω R₀ (m + 1) //
        (∀ i : Fin (m + 1), s.a i < s'.a i.castSucc) ∧
        (∀ i : Fin (m + 1), ∀ t ≤ s.a i, s'.r i.castSucc t = s.r i t) ∧
        (∀ i : Fin (m + 1),
          Disjoint (s'.P_to i.castSucc).toSubgraph.verts s.P_history ∧
          Disjoint (s'.P_from i.castSucc).toSubgraph.verts s.P_history) ∧
        s.P_history ⊆ s'.P_history} := fun _ s ↦
    ⟨Classical.choose (exists_stepEdgeStage hR₀ h s),
      Classical.choose_spec (exists_stepEdgeStage hR₀ h s)⟩
  let seq : ∀ m : ℕ, EdgeStage D ω R₀ m :=
    Nat.rec (baseEdgeStage ω R₀ hR₀) fun m prev ↦ (stepFn m prev).1
  have hseq_a : ∀ m (i : Fin (m + 1)), (seq m).a i < (seq (m + 1)).a i.castSucc :=
    fun m i ↦ (stepFn m (seq m)).2.1 i
  have hseq_r : ∀ m (i : Fin (m + 1)), ∀ t ≤ (seq m).a i,
      (seq (m + 1)).r i.castSucc t = (seq m).r i t := fun m i t ht ↦ (stepFn m (seq m)).2.2.1 i t ht
  have hseq_P_disj : ∀ m (i : Fin (m + 1)),
      Disjoint ((seq (m + 1)).P_to i.castSucc).toSubgraph.verts (seq m).P_history ∧
      Disjoint ((seq (m + 1)).P_from i.castSucc).toSubgraph.verts (seq m).P_history :=
    fun m i ↦ (stepFn m (seq m)).2.2.2.1 i
  have hseq_hist_mono : ∀ m₁ m₂, m₁ ≤ m₂ → (seq m₁).P_history ⊆ (seq m₂).P_history := by
    intro m₁ m₂ hle; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih => exact Set.Subset.trans ih (stepFn (m₁ + d) (seq (m₁ + d))).2.2.2.2
  let idx (k d : ℕ) : Fin (k + d + 1) := ⟨k, by omega⟩
  let r_seq (k : ℕ) : ℕ → ParamRay D := fun d ↦ (seq (k + d)).r (idx k d)
  let a_seq (k : ℕ) : ℕ → ℕ := fun d ↦ (seq (k + d)).a (idx k d)
  have ha_seq_mono : ∀ k d, a_seq k d < a_seq k (d + 1) := fun k d ↦ hseq_a (k + d) (idx k d)
  have hr_seq_coh : ∀ k d, ∀ t ≤ a_seq k d, r_seq k (d + 1) t = r_seq k d t :=
    fun k d t ht ↦ hseq_r (k + d) (idx k d) t ht
  let r_lim (k : ℕ) : ParamRay D := limitParamRay (r_seq k) (a_seq k) (ha_seq_mono k) (hr_seq_coh k)
  have hdom_of_seq : ∀ (k : ℕ) (A_dir B_dir : Subgraph D),
      (∀ n : ℕ, ∃ p : ParamDipath D,
        p.toSubgraph.IsABDipath A_dir.verts B_dir.verts ∧
        p.toSubgraph.verts ⊆ (seq (k + n + 1)).P_history ∧
        Disjoint p.toSubgraph.verts (seq (k + n)).P_history) →
      RayDominates D A_dir B_dir := by
    intro k A_dir B_dir hex; rw [rayDominates_iff_forall_fin]; intro N
    choose P_n hP_n_ab hP_n_sub hP_n_disj using fun n : Fin N ↦ hex n.1
    refine ⟨fun n ↦ (P_n n).toSubgraph, hP_n_ab, fun n₁ n₂ hne_n ↦ ?_⟩
    wlog hlt : n₁ < n₂ generalizing n₁ n₂ with H
    · exact (H n₂ n₁ hne_n.symm (lt_of_le_of_ne (not_lt.mp hlt) hne_n.symm)).symm
    dsimp only; rw [Subgraph.vertexDisjoint_def]
    exact (hP_n_disj n₂).symm.mono_left
      ((hP_n_sub n₁).trans (hseq_hist_mono (k + n₁.1 + 1) (k + n₂.1) (by omega)))
  refine ⟨fun k ↦ (r_lim k).toSubgraph, fun k ↦ ?_, fun k₁ k₂ hne u v ⟨h1, h2⟩ ↦ ?_⟩
  · refine mem_rays_of_rayEquiv hR₀ (r_lim k).isRay_toSubgraph ⟨?_, ?_⟩
    · refine hdom_of_seq k R₀ (r_lim k).toSubgraph fun n ↦ ?_
      have hseg_le :=
        limitParamRay_rayInit_le (r_seq k) (a_seq k) (ha_seq_mono k) (hr_seq_coh k) (n + 1)
      rcases (seq (k + n + 1)).hP_to (idx k (n + 1)) with ⟨q, hq_eq, hq_s, hq_e, _⟩
      obtain ⟨p, hp_ab, hp_le⟩ := exists_abDipath_of_reflTransGen hq_s
        (⟨0, rfl⟩ : q.startVertex ∈ q.toSubgraph.verts) (hseg_le.1 hq_e)
        (paramDipath_reflTransGen q)
      have hp_le' : p.toSubgraph ≤ ((seq (k + n + 1)).P_to (idx k (n + 1))).toSubgraph :=
        hq_eq ▸ hp_le
      exact ⟨p, hp_ab, hp_le'.1.trans ((seq (k + n + 1)).hP_sub (idx k (n + 1))).1,
        (hseq_P_disj (k + n) (idx k n)).1.mono_left hp_le'.1⟩
    · refine hdom_of_seq k (r_lim k).toSubgraph R₀ fun n ↦ ?_
      have hseg_le :=
        limitParamRay_rayInit_le (r_seq k) (a_seq k) (ha_seq_mono k) (hr_seq_coh k) (n + 1)
      rcases (seq (k + n + 1)).hP_from (idx k (n + 1)) with ⟨q, hq_eq, hq_s, hq_e, _⟩
      obtain ⟨p, hp_ab, hp_le⟩ := exists_abDipath_of_reflTransGen (hseg_le.1 hq_s)
        (⟨0, rfl⟩ : q.startVertex ∈ q.toSubgraph.verts) hq_e (paramDipath_reflTransGen q)
      have hp_le' : p.toSubgraph ≤ ((seq (k + n + 1)).P_from (idx k (n + 1))).toSubgraph :=
        hq_eq ▸ hp_le
      exact ⟨p, hp_ab, hp_le'.1.trans ((seq (k + n + 1)).hP_sub (idx k (n + 1))).2,
        (hseq_P_disj (k + n) (idx k n)).2.mono_left hp_le'.1⟩
  · have ha_self : ∀ k d, d ≤ a_seq k d := fun k ↦
      Nat.rec (Nat.zero_le _) fun d ih ↦ Nat.succ_le_of_lt (lt_of_le_of_lt ih (ha_seq_mono k d))
    have h_seq_adj_eq : ∀ {m₁ m₂} (hm : m₁ = m₂) (i₁ : Fin (m₁ + 1)) (i₂ : Fin (m₂ + 1)),
        i₁.1 = i₂.1 → ((seq m₁).r i₁).toSubgraph.Adj = ((seq m₂).r i₂).toSubgraph.Adj := by
      intro m₁ m₂ hm i₁ i₂ hi; subst hm; cases Fin.ext hi; rfl
    have h_lim_adj_seq : ∀ k t m (hkm : k + t + 1 ≤ m),
        ((seq m).r ⟨k, by omega⟩).toSubgraph.Adj (r_lim k t) (r_lim k (t + 1)) := by
      intro k t m hkm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
      have hcoh_it : ∀ d' s (hs : s ≤ t + 1), r_seq k (t + 1 + d') s = r_seq k (t + 1) s :=
        fun d' s hs ↦ by
          induction d' with
          | zero => rfl
          | succ d' ih =>
            have hstep := hr_seq_coh k (t + 1 + d') s
              (hs.trans ((Nat.le_add_right _ d').trans (ha_self k (t + 1 + d'))))
            simpa [Nat.add_assoc] using hstep.trans ih
      rw [h_seq_adj_eq (show k + t + 1 + d = k + (t + 1 + d) by omega)
        ⟨k, by omega⟩ (idx k (t + 1 + d)) rfl]
      refine ⟨t, ?_, hcoh_it d (t + 1) le_rfl⟩
      have h0 := hcoh_it d t (Nat.le_succ t); have h1 := hr_seq_coh k t t (ha_self k t)
      dsimp [r_seq, idx] at h0 h1 ⊢; rw [h0, h1]; rfl
    rcases h1 with ⟨t₁, rfl, rfl⟩; rcases h2 with ⟨t₂, ht2u, ht2v⟩
    let m := max (k₁ + t₁ + 1) (k₂ + t₂ + 1)
    have hadj₁ := h_lim_adj_seq k₁ t₁ m (le_max_left _ _)
    have hadj₂ := h_lim_adj_seq k₂ t₂ m (le_max_right _ _)
    rw [ht2u, ht2v] at hadj₂
    exact (seq m).hr_disj (fun heq ↦ hne (congrArg Fin.val heq) :
      (⟨k₁, by omega⟩ : Fin (m + 1)) ≠ ⟨k₂, by omega⟩) _ _ ⟨hadj₁, hadj₂⟩

/-- **Theorem `\label{thm:EdgeDegree}` `\rm (i)`**: If an end `ω` of a digraph `D` contains `n`
pairwise arc-disjoint rays for every `n : ℕ`, then `ω` contains an infinite family `ℱ ⊆ ω.rays` of
pairwise arc-disjoint rays. -/
theorem thm_edgeDegree_rays {V : Type*} {D : Digraph V} {ω : D.End}
    (h : ∀ n : ℕ, ∃ R : Fin n → Subgraph D,
      (∀ i, R i ∈ ω.rays) ∧ Pairwise fun i j ↦ (R i).ArcDisjoint (R j)) :
    ∃ ℱ : Set (Subgraph D), ℱ ⊆ ω.rays ∧ ℱ.Infinite ∧ ℱ.Pairwise Subgraph.ArcDisjoint := by
  obtain ⟨R, hR_mem, hR_disj⟩ := thm_edgeDegree_rays_countable h
  have hR_inj : Function.Injective R := fun i j heq ↦ by
    by_contra hne; let ri := (paramRayEquiv D).symm ⟨R i, (hR_mem i).1⟩
    have hri : ri.toSubgraph = R i :=
      congrArg Subtype.val ((paramRayEquiv D).apply_symm_apply ⟨R i, (hR_mem i).1⟩)
    have hadj : (R i).Adj (ri 0) (ri 1) := by rw [← hri]; exact ⟨0, rfl, rfl⟩
    exact hR_disj hne _ _ ⟨hadj, heq ▸ hadj⟩
  exact ⟨Set.range R, by rintro _ ⟨n, rfl⟩; exact hR_mem n, Set.infinite_range_of_injective hR_inj,
    by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hR_disj (fun h ↦ hne (congrArg R h))⟩

/-- Attainment of `ω.arcInDegree`: for every end `ω` of a digraph `D`, there exists a family
`ℱ ⊆ ω.rays` of pairwise arc-disjoint rays with `ℱ.encard = ω.arcInDegree`. -/
theorem arcInDegree_attained {V : Type*} {D : Digraph V} (ω : D.End) :
    ∃ ℱ : Set (Subgraph D),
      ℱ ⊆ ω.rays ∧ ℱ.Pairwise Subgraph.ArcDisjoint ∧ ℱ.encard = ω.arcInDegree := by
  by_cases htop : ω.arcInDegree = ⊤
  · have hall : ∀ n : ℕ, ∃ R : Fin n → Subgraph D,
        (∀ i, R i ∈ ω.rays) ∧ Pairwise fun i j ↦ (R i).ArcDisjoint (R j) := by
      intro n; by_contra hno
      have hle : ω.arcInDegree ≤ (n : ℕ∞) := by
        refine iSup₂_le fun ℱ hℱ ↦ iSup_le fun hdisj ↦ ?_
        by_contra hgt
        obtain ⟨S, hS_sub, hS_card⟩ :=
          Set.exists_subset_encard_eq (Order.add_one_le_of_lt (lt_of_not_ge hgt))
        rw [← Nat.cast_add_one] at hS_card
        obtain ⟨Sf, hSf⟩ :=
          (Set.encard_lt_top_iff.mp (hS_card ▸ ENat.natCast_lt_top (n + 1))).exists_finset_coe
        rw [← hSf, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj] at hS_card
        let emb : Fin n ↪ Sf := (Fin.castLEEmb (by omega : n ≤ n + 1)).trans
          (Sf.equivFinOfCardEq hS_card).symm.toEmbedding
        exact hno ⟨fun i ↦ (emb i).1, fun i ↦ hℱ (hS_sub (hSf ▸ (emb i).2)),
          fun i j hne ↦ hdisj (hS_sub (hSf ▸ (emb i).2)) (hS_sub (hSf ▸ (emb j).2))
            (Subtype.coe_ne_coe.mpr (emb.injective.ne hne))⟩
      rw [htop] at hle; exact ENat.top_ne_natCast n (le_antisymm hle le_top)
    obtain ⟨ℱ, hℱ_sub, hℱ_inf, hℱ_disj⟩ := thm_edgeDegree_rays hall
    exact ⟨ℱ, hℱ_sub, hℱ_disj, hℱ_inf.encard_eq.trans htop.symm⟩
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hk_eq : ω.arcInDegree = (k : ℕ∞) := hk.symm
    by_cases hk0 : k = 0
    · exact ⟨∅, Set.empty_subset _, Set.pairwise_empty _, by simp [hk_eq, hk0]⟩
    · have hk_lt : ((k - 1 : ℕ) : ℕ∞) < ω.arcInDegree := by
        rw [hk_eq]; exact_mod_cast (by omega : k - 1 < k)
      by_contra hno
      have hle : ω.arcInDegree ≤ ((k - 1 : ℕ) : ℕ∞) := by
        refine iSup₂_le fun ℱ hℱ ↦ iSup_le fun hdisj ↦ ?_
        by_contra hgt
        have hge : (k : ℕ∞) ≤ ℱ.encard := by
          have := Order.add_one_le_of_lt (lt_of_not_ge hgt)
          rwa [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at this
        obtain ⟨S, hS_sub, hS_card⟩ := Set.exists_subset_encard_eq hge
        exact hno ⟨S, hS_sub.trans hℱ, hdisj.mono hS_sub, hS_card.trans hk_eq.symm⟩
      exact not_le_of_gt hk_lt hle

/-- `ω.arcInDegree = ⊤` if and only if `ω` contains an infinite family of pairwise arc-disjoint
rays. -/
theorem arcInDegree_eq_top_iff {V : Type*} {D : Digraph V} (ω : D.End) :
    ω.arcInDegree = ⊤ ↔
      ∃ ℱ : Set (Subgraph D),
        ℱ ⊆ ω.rays ∧ ℱ.Infinite ∧ ℱ.Pairwise Subgraph.ArcDisjoint := by
  refine ⟨fun h ↦ ?_, fun ⟨ℱ, hℱ_sub, hℱ_inf, hℱ_disj⟩ ↦
    top_unique (hℱ_inf.encard_eq ▸ le_iSup₂_of_le ℱ hℱ_sub (le_iSup_of_le hℱ_disj le_rfl))⟩
  obtain ⟨ℱ, hℱ_sub, hℱ_disj, hℱ_card⟩ := arcInDegree_attained ω
  exact ⟨ℱ, hℱ_sub, Set.encard_eq_top_iff.mp (hℱ_card.trans h), hℱ_disj⟩

private def unreverseSubgraph {V : Type*} {D : Digraph V} (H : Subgraph D.reverse) :
    Subgraph D where
  verts := H.verts; Adj u v := H.Adj v u
  adj_sub h := H.adj_sub h
  tail_vert h := (H.adj_verts h).1
  head_vert h := (H.adj_verts h).2

/-- **Theorem `\label{thm:EdgeDegree}` `\rm (ii)` (countable family)**: If an end `ω` of a digraph
`D` contains `n` pairwise arc-disjoint anti-rays for every `n : ℕ`, then `ω` contains a countably
infinite family `Q : ℕ → Subgraph D` of pairwise arc-disjoint anti-rays. -/
theorem thm_edgeDegree_antiRays_countable {V : Type*} {D : Digraph V} {ω : D.End}
    (h : ∀ n : ℕ, ∃ Q : Fin n → Subgraph D,
      (∀ i, Q i ∈ ω.antiRays) ∧ Pairwise fun i j ↦ (Q i).ArcDisjoint (Q j)) :
    ∃ Q : ℕ → Subgraph D,
      (∀ n, Q n ∈ ω.antiRays) ∧ Pairwise fun i j ↦ (Q i).ArcDisjoint (Q j) := by
  let ω' : D.reverse.End := OrderDual.ofDual (Digraph.End.reverseOrderIso D ω)
  obtain ⟨R, hR_mem, hR_disj⟩ := thm_edgeDegree_rays_countable fun n ↦ by
    obtain ⟨Q, hQ_mem, hQ_disj⟩ := h n
    exact ⟨fun i ↦ (Q i).reverse, fun i ↦ (mem_antiRays_iff_reverse_mem_rays ω (Q i)).mp (hQ_mem i),
      fun i j hne u v ⟨h1, h2⟩ ↦ hQ_disj hne v u ⟨h1, h2⟩⟩
  exact ⟨fun n ↦ unreverseSubgraph (R n),
    fun n ↦ (mem_antiRays_iff_reverse_mem_rays ω (unreverseSubgraph (R n))).mpr (hR_mem n),
    fun i j hne u v ⟨h1, h2⟩ ↦ hR_disj hne v u ⟨h1, h2⟩⟩

/-- **Theorem `\label{thm:EdgeDegree}` `\rm (ii)`**: If an end `ω` of a digraph `D` contains `n`
pairwise arc-disjoint anti-rays for every `n : ℕ`, then `ω` contains an infinite family
`ℱ ⊆ ω.antiRays` of pairwise arc-disjoint anti-rays. -/
theorem thm_edgeDegree_antiRays {V : Type*} {D : Digraph V} {ω : D.End}
    (h : ∀ n : ℕ, ∃ Q : Fin n → Subgraph D,
      (∀ i, Q i ∈ ω.antiRays) ∧ Pairwise fun i j ↦ (Q i).ArcDisjoint (Q j)) :
    ∃ ℱ : Set (Subgraph D), ℱ ⊆ ω.antiRays ∧ ℱ.Infinite ∧ ℱ.Pairwise Subgraph.ArcDisjoint := by
  obtain ⟨Q, hQ_mem, hQ_disj⟩ := thm_edgeDegree_antiRays_countable h
  have hQ_inj : Function.Injective Q := fun i j heq ↦ by
    by_contra hne; let qi := (paramAntiRayEquiv D).symm ⟨Q i, (hQ_mem i).1⟩
    have hqi : qi.toSubgraph = Q i :=
      congrArg Subtype.val ((paramAntiRayEquiv D).apply_symm_apply ⟨Q i, (hQ_mem i).1⟩)
    have hadj : (Q i).Adj (qi 1) (qi 0) := by rw [← hqi]; exact ⟨0, rfl, rfl⟩
    exact hQ_disj hne _ _ ⟨hadj, heq ▸ hadj⟩
  exact ⟨Set.range Q, by rintro _ ⟨n, rfl⟩; exact hQ_mem n, Set.infinite_range_of_injective hQ_inj,
    by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hQ_disj (fun h ↦ hne (congrArg Q h))⟩

/-- Attainment of `ω.arcOutDegree`: for every end `ω` of a digraph `D`, there exists a family
`ℱ ⊆ ω.antiRays` of pairwise arc-disjoint anti-rays with `ℱ.encard = ω.arcOutDegree`. -/
theorem arcOutDegree_attained {V : Type*} {D : Digraph V} (ω : D.End) :
    ∃ ℱ : Set (Subgraph D),
      ℱ ⊆ ω.antiRays ∧ ℱ.Pairwise Subgraph.ArcDisjoint ∧ ℱ.encard = ω.arcOutDegree := by
  let ω' := OrderDual.ofDual (Digraph.End.reverseOrderIso D ω)
  obtain ⟨ℱ', hℱ'_sub, hℱ'_disj, hℱ'_card⟩ := arcInDegree_attained ω'
  have hinj : Set.InjOn unreverseSubgraph ℱ' := fun H₁ _ H₂ _ h ↦
    Subgraph.ext (congrArg (Subgraph.verts (D := D)) h)
      (funext fun u ↦ funext fun v ↦
        propext (iff_of_eq (congrArg (fun G : Subgraph D ↦ G.Adj v u) h)))
  have hsub : unreverseSubgraph '' ℱ' ⊆ ω.antiRays := by
    rintro _ ⟨R, hR, rfl⟩
    exact (mem_antiRays_iff_reverse_mem_rays ω (unreverseSubgraph R)).mpr (hℱ'_sub hR)
  have hdisj : (unreverseSubgraph '' ℱ').Pairwise Subgraph.ArcDisjoint := by
    rintro _ ⟨R₁, hR₁, rfl⟩ _ ⟨R₂, hR₂, rfl⟩ hne u v ⟨h1, h2⟩
    exact hℱ'_disj hR₁ hR₂ (fun h ↦ hne (congrArg unreverseSubgraph h)) v u ⟨h1, h2⟩
  refine ⟨unreverseSubgraph '' ℱ', hsub, hdisj, le_antisymm
    (le_iSup₂_of_le (unreverseSubgraph '' ℱ') hsub (le_iSup_of_le hdisj le_rfl)) ?_⟩
  rw [(Set.InjOn.encard_image hinj).trans hℱ'_card]
  refine encard_iSup_le_of_map ω.antiRays ω'.rays
    Subgraph.ArcDisjoint Subgraph.ArcDisjoint Subgraph.reverse
    (fun Q hQ ↦ (mem_antiRays_iff_reverse_mem_rays ω Q).mp hQ)
    (fun Q hQ hd ↦ by
      let q := (paramAntiRayEquiv D).symm ⟨Q, hQ.1⟩
      have hq : q.toSubgraph = Q :=
        congrArg Subtype.val ((paramAntiRayEquiv D).apply_symm_apply ⟨Q, hQ.1⟩)
      have hadj : Q.reverse.Adj (q 0) (q 1) := by
        change Q.Adj (q 1) (q 0); rw [← hq]; exact ⟨0, rfl, rfl⟩
      exact hd _ _ ⟨hadj, hadj⟩)
    (fun _ _ _ _ _ hd u v ⟨h1, h2⟩ ↦ hd v u ⟨h1, h2⟩)

/-- `ω.arcOutDegree = ⊤` if and only if `ω` contains an infinite family of pairwise arc-disjoint
anti-rays. -/
theorem arcOutDegree_eq_top_iff {V : Type*} {D : Digraph V} (ω : D.End) :
    ω.arcOutDegree = ⊤ ↔
      ∃ ℱ : Set (Subgraph D),
        ℱ ⊆ ω.antiRays ∧ ℱ.Infinite ∧ ℱ.Pairwise Subgraph.ArcDisjoint := by
  refine ⟨fun h ↦ ?_, fun ⟨ℱ, hℱ_sub, hℱ_inf, hℱ_disj⟩ ↦
    top_unique (hℱ_inf.encard_eq ▸ le_iSup₂_of_le ℱ hℱ_sub (le_iSup_of_le hℱ_disj le_rfl))⟩
  obtain ⟨ℱ, hℱ_sub, hℱ_disj, hℱ_card⟩ := arcOutDegree_attained ω
  exact ⟨ℱ, hℱ_sub, Set.encard_eq_top_iff.mp (hℱ_card.trans h), hℱ_disj⟩
end EdgeDegreeRaysAndAntiRays
end Papers.arxiv_2412_01514
