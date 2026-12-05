module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruonan Li, Ruhui Lu, Xueli Su, Shenggui
   Zhang, "The absence of monochromatic triangle implies various properly colored spanning
   trees", arXiv:2403.09082 (v3), https://arxiv.org/abs/2403.09082, DOI:
   https://doi.org/10.1016/j.disc.2026.115131. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09082.Defs

/-!
# Extensible Structures in Mono-$C_3$-Free Complete Graphs (Section 2)

Formalization of Section 2 (`main-submit.tex:131-232`, `arXiv:2403.09082v3`) together with list,
walk, and `pathGraph` copy bridges for `IsPCPathList` and induced `Finset` wrappers.

## Main declarations

- Path-list and shovel API & bridges: `IsPCPathList.color_ne`, `IsPCPathList.cons_of_get`,
  `IsPCPathList.cons_top`, `IsPCPathList.concat`, `IsPCPathList.tail`,
  `IsPCPathList.mem_of_length_eq_card`, `IsPCPathList.map_embedding`,
  `IsPCPathList.exists_walk`, `IsPCPathList.toCopy`, `IsPCPathList.copyIsProperlyColored`,
  `IsPCPathList.hasProperlyColoredCopy`, `Walk.IsPath.isProperlyColored_support`,
  `NiceShovel.symm`, `NiceShovel.distinct`, `NiceShovel.map_embedding`,
  `NiceShovel.mem_univ_of_length_add_two`.
- Lemma 1: `lem_pcp`, `lem_pcp_at_zero`.
- Lemma 2: `lem_star`, `lem_star_on_finset`.
- Lemma 3: `IsMonoTriangleFree.exists_centerEdge`,
  `lem_spanning_nice_shovel`, `lem_spanning_nice_shovel_on_finset`.
- Lemma 4: `lem_merge_triangle_set_le_two`,
  `lem_merge_triangle_nice_shovel`.

## Source correspondence

- `main-submit.tex` (`arXiv:2403.09082v3`), Section 2
  (`lines 168-232`): Lemmas `\ref{Lem:PCp}`, `\ref{Lem:STAR}`, `\ref{Lem:SPANING}`, and
  `\ref{Lem:S AND Y}`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2403_09082

open SimpleGraph Finset

section PathListAndShovelAPI

variable {V W K : Type*} {G : SimpleGraph V}

theorem IsPCPathList.color_ne {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P)
    {i : ℕ} (hi : i + 2 < P.length) :
    ∃ (h₁ : G.Adj (P[i]'(by omega)) (P[i + 1]'(by omega)))
      (h₂ : G.Adj (P[i + 1]'(by omega)) (P[i + 2]'hi)),
      C.get (P[i]'(by omega)) (P[i + 1]'(by omega)) h₁ ≠
        C.get (P[i + 1]'(by omega)) (P[i + 2]'hi) h₂ :=
  (isPCPathList_iff.mp hP).2.2.2 i hi

theorem IsPCPathList.top_color_ne {C : TopEdgeLabeling V K} {P : List V} (hP : IsPCPathList C P)
    {i : ℕ} (hi : i + 2 < P.length) (h₁ : P[i]'(by omega) ≠ P[i + 1]'(by omega))
    (h₂ : P[i + 1]'(by omega) ≠ P[i + 2]'hi) :
    C.get (P[i]'(by omega)) (P[i + 1]'(by omega)) h₁ ≠
      C.get (P[i + 1]'(by omega)) (P[i + 2]'hi) h₂ := by
  obtain ⟨_, _, hne⟩ := hP.color_ne hi; exact hne

theorem IsPCPathList.mem_of_length_eq_card [Fintype V] {C : G.EdgeLabeling K} {P : List V}
    (hP : IsPCPathList C P) (hlen : P.length = Fintype.card V) (w : V) : w ∈ P := by
  classical
  have huniv : P.toFinset = Finset.univ := Finset.eq_univ_of_card _
    (by rw [List.toFinset_card_of_nodup hP.nodup, hlen])
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ w)

theorem IsPCPathList.tail {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P)
    (hP2 : 2 ≤ P.length) : IsPCPathList C P.tail := by
  cases P with | nil => simp at hP2 | cons _ _ => simpa using hP.drop (m := 1) (by omega)

theorem IsPCPathList.head?_eq_some_getElem_zero {C : G.EdgeLabeling K} {P : List V}
    (hP : IsPCPathList C P) : P.head? = some (P[0]'hP.length_pos) := by
  cases P with | nil => exact absurd rfl hP.ne_nil | cons _ _ => rfl

theorem IsPCPathList.getElem_zero_eq_of_head? {C : G.EdgeLabeling K} {P : List V} {u : V}
    (hP : IsPCPathList C P) (hhead : P.head? = some u) : P[0]'hP.length_pos = u := by
  rw [hP.head?_eq_some_getElem_zero] at hhead; exact Option.some.inj hhead

theorem IsPCPathList.cons_of_get {C : TopEdgeLabeling V K} {u v : V} {vs : List V}
    (hu : u ∉ v :: vs) (hP : IsPCPathList C (v :: vs))
    (hcol : ∀ (w : V) (ws : List V), vs = w :: ws →
      ∀ (huv : u ≠ v) (hvw : v ≠ w), C.get u v huv ≠ C.get v w hvw) :
    IsPCPathList C (u :: v :: vs) := by
  have huv : u ≠ v := fun h ↦ hu (by simp [h])
  refine hP.cons hu huv fun w hw ↦ ?_
  cases vs with
  | nil => simp at hw
  | cons w' ws =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    have hvw : v ≠ w := by subst hw; exact hP.adj_getElem (i := 0) (by simp)
    exact ⟨huv, hvw, hcol w ws (by subst hw; rfl) huv hvw⟩

theorem IsPCPathList.cons_top {C : TopEdgeLabeling V K} {u : V} {P : List V}
    (hu : u ∉ P) (hP : IsPCPathList C P)
    (hcol : ∀ (hP2 : 2 ≤ P.length) (hup : u ≠ P[0]'(by omega))
      (hp01 : P[0]'(by omega) ≠ P[1]'(by omega)),
      C.get u (P[0]'(by omega)) hup ≠ C.get (P[0]'(by omega)) (P[1]'(by omega)) hp01) :
    IsPCPathList C (u :: P) := by
  cases P with
  | nil => exact absurd rfl hP.ne_nil
  | cons v vs =>
    refine hP.cons_of_get hu fun w ws hws huv hvw ↦ ?_
    subst hws; exact hcol (by simp) huv hvw

theorem IsPCPathList.concat {C : TopEdgeLabeling V K} {u v : V} {vs : List V}
    (hv : v ∉ vs ++ [u]) (hP : IsPCPathList C (vs ++ [u]))
    (hcol : ∀ (w : V) (ws : List V), vs = ws ++ [w] →
      ∀ (hwu : w ≠ u) (huv : u ≠ v), C.get w u hwu ≠ C.get u v huv) :
    IsPCPathList C (vs ++ [u, v]) := by
  have hr : IsPCPathList C (u :: vs.reverse) := by simpa using hP.reverse
  have hv' : v ∉ u :: vs.reverse := by
    rw [List.mem_append, List.mem_singleton, not_or] at hv; simpa [hv.2] using hv.1
  have hrev : IsPCPathList C (v :: u :: vs.reverse) := by
    refine hr.cons_of_get hv' fun w ws hws hvu huw heq ↦ ?_
    have hvs : vs = ws.reverse ++ [w] := by simpa using congrArg List.reverse hws
    exact hcol w ws.reverse hvs huw.symm hvu.symm
      ((EdgeLabeling.get_comm (C := C) u w huw.symm).trans
        (heq.symm.trans (EdgeLabeling.get_comm (C := C) u v hvu)))
  simpa [List.append_assoc] using hrev.reverse

theorem IsPCPathList.map_embedding {C : TopEdgeLabeling V K} (f : W ↪ V) {P : List W}
    (hP : IsPCPathList (C.pullback f) P) : IsPCPathList C (P.map f) := by
  refine isPCPathList_iff.mpr ⟨by simpa using hP.ne_nil, hP.nodup.map f.injective, ?_,
    fun i hi ↦ ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi; rw [List.length_map] at hi; rw [List.getElem_map, List.getElem_map]
    exact f.injective.ne (hP.adj_getElem hi)
  · rw [List.length_map] at hi
    obtain ⟨h₁, h₂, hne⟩ := hP.color_ne hi
    have hpull {x y : W} (h : x ≠ y) :
        (C.pullback f).get x y h = C.get (f x) (f y) (f.injective.ne h) := by
      rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]; dsimp only [TopEdgeLabeling.pullback]
      rw [EdgeLabeling.pullback_apply]; congr 1
    refine ⟨by rw [List.getElem_map, List.getElem_map]; exact f.injective.ne h₁,
      by rw [List.getElem_map, List.getElem_map]; exact f.injective.ne h₂, fun heq ↦ hne ?_⟩
    rw [hpull h₁, hpull h₂]
    simpa only [List.getElem_map] using heq

private def walkOfCons (G : SimpleGraph V) (u v : V) (vs : List V)
    (hc : (u :: vs).IsChain G.Adj)
    (hv : (u :: vs).getLast (List.cons_ne_nil u vs) = v) : G.Walk u v :=
  match vs with
  | [] => Walk.nil.copy rfl (by simpa using hv)
  | w :: ws => Walk.cons (List.isChain_cons_cons.mp hc).1
      (walkOfCons G w v ws (List.isChain_cons_cons.mp hc).2 (by simpa using hv))

private theorem walkOfCons_support (G : SimpleGraph V) (u v : V) (vs : List V)
    (hc : (u :: vs).IsChain G.Adj)
    (hv : (u :: vs).getLast (List.cons_ne_nil u vs) = v) :
    (walkOfCons G u v vs hc hv).support = u :: vs := by
  induction vs generalizing u with
  | nil =>
    have huv : u = v := by simpa using hv
    subst huv; rfl
  | cons w ws ih =>
    simpa [walkOfCons, Walk.support_cons] using
      ih w (List.isChain_cons_cons.mp hc).2 (by simpa using hv)

private theorem walkOfCons_isProperlyColored {C : G.EdgeLabeling K} (u v : V) (vs : List V)
    (hP : IsPCPathList C (u :: vs))
    (hv : (u :: vs).getLast (List.cons_ne_nil u vs) = v) :
    (walkOfCons G u v vs hP.isChain hv).IsProperlyColored C := by
  induction vs generalizing u with
  | nil =>
    have huv : u = v := by simpa using hv
    subst huv; exact Walk.isProperlyColored_nil C
  | cons w ws ih =>
    rw [walkOfCons, Walk.isProperlyColored_cons]
    refine ⟨fun b hb ↦ ?_, ih w (hP.tail (by simp)) (by simpa using hv)⟩
    cases ws with
    | nil =>
      have hwv : w = v := by simpa using hv
      subst hwv; simp [walkOfCons] at hb
    | cons z zs =>
      simp only [walkOfCons, Walk.firstEdgeColor?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb; obtain ⟨_, _, hne⟩ := hP.color_ne (i := 0) (by simp); exact hne

theorem IsPCPathList.exists_walk {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P) :
    ∃ (u v : V) (w : G.Walk u v), P.head? = some u ∧ P.getLast? = some v ∧
      w.support = P ∧ w.IsPath ∧ w.IsProperlyColored C := by
  cases P with
  | nil => exact absurd rfl hP.ne_nil
  | cons u vs =>
    exact ⟨u, (u :: vs).getLast (List.cons_ne_nil u vs), walkOfCons G u _ vs hP.isChain rfl,
      rfl, List.getLast?_eq_some_getLast (List.cons_ne_nil u vs),
      walkOfCons_support G u _ vs hP.isChain rfl,
      Walk.IsPath.mk' (by rw [walkOfCons_support]; exact hP.nodup),
      walkOfCons_isProperlyColored u _ vs hP rfl⟩

theorem Walk.IsPath.isProperlyColored_support {C : G.EdgeLabeling K} {u v : V}
    {w : G.Walk u v} (hw : w.IsPath) (hpc : w.IsProperlyColored C) :
    IsPCPathList C w.support := by
  refine isPCPathList_iff.mpr
    ⟨w.support_ne_nil, hw.support_nodup, w.isChain_adj_support, fun i hi ↦ ?_⟩
  have hlen : w.support.length = w.length + 1 := w.length_support
  have he : i + 1 < w.edgeList.length := by rw [w.length_edgeList]; omega
  have hcol := (Walk.isProperlyColored_iff_forall_getElem.mp hpc) i he
  have h1 : G.Adj (w.support[i]'(by omega)) (w.support[i + 1]'(by omega)) := by
    simpa [Walk.support_getElem_eq_getVert] using w.adj_getVert_succ (i := i) (by omega)
  have h2 : G.Adj (w.support[i + 1]'(by omega)) (w.support[i + 2]'hi) := by
    simpa [Walk.support_getElem_eq_getVert] using w.adj_getVert_succ (i := i + 1) (by omega)
  refine ⟨h1, h2, fun heq ↦ hcol ?_⟩
  rw [Walk.edgeList_getElem w (by rw [w.length_edgeList]; omega),
    Walk.edgeList_getElem w he]
  simpa [EdgeLabeling.get_eq, Walk.support_getElem_eq_getVert] using heq

/-- Canonical embedding of `pathGraph P.length` into `G` along a PC path list `P`. -/
@[expose] def IsPCPathList.toCopy {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P) :
    Copy (pathGraph P.length) G where
  toHom :=
    { toFun := fun i ↦ P[i.1]'i.2
      map_rel' := by
        intro i j hij
        rw [pathGraph_adj] at hij
        rcases hij with h | h
        · simpa [Fin.ext_iff, h] using hP.adj_getElem (i := i.1) (by omega)
        · simpa [Fin.ext_iff, h] using (hP.adj_getElem (i := j.1) (by omega)).symm }
  injective' i j hij := Fin.ext (hP.nodup.getElem_inj_iff.mp hij)

@[simp]
theorem IsPCPathList.toCopy_apply {C : G.EdgeLabeling K} {P : List V} (hP : IsPCPathList C P)
    (i : Fin P.length) : hP.toCopy i = P[i.1]'i.2 :=
  rfl

private theorem edge_get_congr {C : G.EdgeLabeling K} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (h1 : G.Adj a b) (h2 : G.Adj a' b') :
    C.get a b h1 = C.get a' b' h2 := by subst ha; subst hb; rfl

theorem IsPCPathList.copyIsProperlyColored {C : G.EdgeLabeling K} {P : List V}
    (hP : IsPCPathList C P) : CopyIsProperlyColored hP.toCopy C := by
  rw [copyIsProperlyColored_iff, isProperEdgeColoring_iff_forall_adj]
  have hstep : ∀ {x y z : Fin P.length}, x.1 + 1 = y.1 → y.1 + 1 = z.1 →
      ∀ (hyx : (pathGraph P.length).Adj y x) (hyz : (pathGraph P.length).Adj y z),
        (C.pullback hP.toCopy.toHom).get y x hyx ≠
          (C.pullback hP.toCopy.toHom).get y z hyz := by
    intro x y z hxy hyz hyx hyz' hcol
    have hi : x.1 + 2 < P.length := by omega
    obtain ⟨ha₁, ha₂, hne⟩ := hP.color_ne hi
    have e1 : P[x.1]'(by omega) = hP.toCopy x := rfl
    have e2 : P[x.1 + 1]'(by omega) = hP.toCopy y := by simp [hxy]
    have e3 : P[x.1 + 2]'hi = hP.toCopy z := by
      simp only [IsPCPathList.toCopy_apply]; congr 1; omega
    have h₁' : G.Adj (hP.toCopy y) (hP.toCopy x) := hP.toCopy.toHom.map_adj hyx
    have h₂' : G.Adj (hP.toCopy y) (hP.toCopy z) := hP.toCopy.toHom.map_adj hyz'
    have hg1 := (edge_get_congr (C := C) e1 e2 ha₁ h₁'.symm).trans
      (EdgeLabeling.get_comm (C := C) ..)
    have hg2 := edge_get_congr (C := C) e2 e3 ha₂ h₂'
    exact hne (hg1.trans (hcol.trans hg2.symm))
  intro v w₁ w₂ h₁ h₂ hcol
  rw [pathGraph_adj] at h₁ h₂
  rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2
  · exact Fin.ext (by omega)
  · exact absurd hcol.symm (hstep h2 h1 _ _)
  · exact absurd hcol (hstep h1 h2 _ _)
  · exact Fin.ext (by omega)

theorem IsPCPathList.hasProperlyColoredCopy {C : G.EdgeLabeling K} {P : List V}
    (hP : IsPCPathList C P) : HasProperlyColoredCopy C (pathGraph P.length) :=
  hasProperlyColoredCopy_iff.mpr ⟨hP.toCopy, hP.copyIsProperlyColored⟩

theorem IsCenterEdge.top_ne_left {C : TopEdgeLabeling V K} {u v w : V}
    (h : IsCenterEdge C u v w) (huv : u ≠ v) (hwu : w ≠ u) :
    C.get u v huv ≠ C.get w u hwu := fun heq ↦
  (isCenterEdge_iff.mp h).2.2.2.1 (by rw [heq, EdgeLabeling.get_comm])

theorem IsCenterEdge.top_ne_right {C : TopEdgeLabeling V K} {u v w : V}
    (h : IsCenterEdge C u v w) (huv : u ≠ v) (hwv : w ≠ v) :
    C.get u v huv ≠ C.get w v hwv := fun heq ↦
  (isCenterEdge_iff.mp h).2.2.2.2 (by rw [heq, EdgeLabeling.get_comm])

theorem NiceShovel.isPCPathList {C : G.EdgeLabeling K} {w₁ : V} {rest : List V} {u₂ u₃ : V}
    (hY : NiceShovel C w₁ rest u₂ u₃) : IsPCPathList C (w₁ :: rest) :=
  (niceShovel_iff.mp hY).1

theorem NiceShovel.centerEdge {C : G.EdgeLabeling K} {w₁ : V} {rest : List V} {u₂ u₃ : V}
    (hY : NiceShovel C w₁ rest u₂ u₃) : IsCenterEdge C u₂ u₃ w₁ :=
  (niceShovel_iff.mp hY).2.2.2.1

theorem NiceShovel.symm {C : G.EdgeLabeling K} {w₁ : V} {rest : List V} {u₂ u₃ : V}
    (hY : NiceShovel C w₁ rest u₂ u₃) : NiceShovel C w₁ rest u₃ u₂ := by
  rcases niceShovel_iff.mp hY with ⟨hP, h2, h3, hce, hfirst⟩
  exact niceShovel_iff.mpr ⟨hP, h3, h2, hce.symm, fun w₂ rest' hrest hw₁₂ hwu₃ hwu₂ ↦
    (hfirst w₂ rest' hrest hw₁₂ hwu₂ hwu₃).symm⟩

theorem NiceShovel.distinct {C : G.EdgeLabeling K} {w₁ : V} {rest : List V} {u₂ u₃ : V}
    (hY : NiceShovel C w₁ rest u₂ u₃) :
    u₂ ≠ u₃ ∧ u₂ ∉ w₁ :: rest ∧ u₃ ∉ w₁ :: rest ∧ u₂ ≠ w₁ ∧ u₃ ≠ w₁ := by
  rcases niceShovel_iff.mp hY with ⟨-, h2, h3, hce, -⟩
  exact ⟨hce.distinct.1, h2, h3, hce.distinct.2.1, hce.distinct.2.2⟩

theorem NiceShovel.first_ne_left {C : TopEdgeLabeling V K} {w₁ w₂ u₂ u₃ : V} {rest' : List V}
    (hY : NiceShovel C w₁ (w₂ :: rest') u₂ u₃) (hw₁₂ : w₁ ≠ w₂) (hwu₂ : w₁ ≠ u₂) :
    C.get w₁ w₂ hw₁₂ ≠ C.get w₁ u₂ hwu₂ :=
  ((niceShovel_iff.mp hY).2.2.2.2 w₂ rest' rfl hw₁₂ hwu₂ hY.distinct.2.2.2.2.symm).1

theorem NiceShovel.first_ne_right {C : TopEdgeLabeling V K} {w₁ w₂ u₂ u₃ : V} {rest' : List V}
    (hY : NiceShovel C w₁ (w₂ :: rest') u₂ u₃) (hw₁₂ : w₁ ≠ w₂) (hwu₃ : w₁ ≠ u₃) :
    C.get w₁ w₂ hw₁₂ ≠ C.get w₁ u₃ hwu₃ :=
  ((niceShovel_iff.mp hY).2.2.2.2 w₂ rest' rfl hw₁₂ hY.distinct.2.2.2.1.symm hwu₃).2

theorem NiceShovel.map_embedding {C : TopEdgeLabeling V K} (f : W ↪ V) {w₁ : W}
    {rest : List W} {u₂ u₃ : W} (hY : NiceShovel (C.pullback f) w₁ rest u₂ u₃) :
    NiceShovel C (f w₁) (rest.map f) (f u₂) (f u₃) := by
  rcases niceShovel_iff.mp hY with ⟨hP0, h2, h3, hce, hfirst⟩
  have hP := hP0.map_embedding f
  rw [List.map_cons] at hP
  rcases isCenterEdge_iff.mp hce with ⟨h23, h21, h31, hc1, hc2⟩
  refine niceShovel_iff.mpr ⟨hP, ?_, ?_, isCenterEdge_iff.mpr ?_,
      fun w₂ rest' hrest hw₁₂ _ _ ↦ ?_⟩
  · intro h; obtain ⟨x, hx, hfx⟩ := List.mem_map.mp (show f u₂ ∈ (w₁ :: rest).map f from h)
    exact h2 (f.injective hfx ▸ hx)
  · intro h; obtain ⟨x, hx, hfx⟩ := List.mem_map.mp (show f u₃ ∈ (w₁ :: rest).map f from h)
    exact h3 (f.injective hfx ▸ hx)
  · exact ⟨f.injective.ne h23, f.injective.ne h21, f.injective.ne h31, hc1, hc2⟩
  · cases rest with
    | nil => simp at hrest
    | cons w₂' rest₀ =>
      simp only [List.map_cons, List.cons.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      exact hfirst w₂' rest₀ rfl (fun h ↦ hw₁₂ (congrArg f h)) h21.symm h31.symm

theorem NiceShovel.mem_univ_of_length_add_two [Fintype V] {C : G.EdgeLabeling K}
    {w₁ : V} {rest : List V} {u₂ u₃ : V} (hY : NiceShovel C w₁ rest u₂ u₃)
    (hlen : (w₁ :: rest).length + 2 = Fintype.card V) (z : V) :
    z ∈ w₁ :: rest ∨ z = u₂ ∨ z = u₃ := by
  classical
  have hd := hY.distinct
  let S : Finset V := insert u₂ (insert u₃ (w₁ :: rest).toFinset)
  have hu₃_not : u₃ ∉ (w₁ :: rest).toFinset := by simpa using hd.2.2.1
  have hu₂_not : u₂ ∉ insert u₃ (w₁ :: rest).toFinset :=
    fun h ↦ (Finset.mem_insert.mp h).elim hd.1 (fun h' ↦ hd.2.1 (List.mem_toFinset.mp h'))
  have hcard : S.card = (Finset.univ : Finset V).card := by
    simp only [S, Finset.card_insert_of_notMem hu₂_not, Finset.card_insert_of_notMem hu₃_not,
      List.toFinset_card_of_nodup hY.isPCPathList.nodup, Finset.card_univ]
    exact hlen
  have hz : z ∈ S := (Finset.eq_univ_of_card S hcard) ▸ Finset.mem_univ z
  simp only [S, Finset.mem_insert, List.mem_toFinset] at hz
  exact hz.elim (fun h ↦ .inr (.inl h)) (fun h ↦ h.elim (fun h' ↦ .inr (.inr h')) .inl)

end PathListAndShovelAPI

section LemmaPCp

variable {V K : Type*}

private theorem top_get_congr {C : TopEdgeLabeling V K} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (h1 : a ≠ b) (h2 : a' ≠ b') :
    C.get a b h1 = C.get a' b' h2 := by
  subst ha; subst hb; rfl

private theorem top_get_symm (C : TopEdgeLabeling V K) {u v : V} (h : u ≠ v) :
    C.get u v h = C.get v u h.symm :=
  EdgeLabeling.get_comm v u h

private theorem top_tri_contrad {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) {k : K}
    (h1 : C.get a b hab = k) (h2 : C.get b c hbc = k) (h3 : C.get c a hca = k) : False :=
  hC.ne_third hab hbc hca (h1.trans h2.symm) (h1.trans h3.symm)

private theorem top_tri_ne_of_eq {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (heq : C.get a b hab = C.get a c hac) : C.get b c hbc ≠ C.get a b hab := fun h ↦
  top_tri_contrad hC hab hbc hac.symm rfl h ((top_get_symm C hac).symm.trans heq.symm)

private theorem insertAt_length {P : List V} {v : V} {j : ℕ} (hj : j + 1 < P.length) :
    (P.take (j + 1) ++ v :: P.drop (j + 1)).length = P.length + 1 := by
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

private theorem insertAt_mem {P : List V} {v w : V} {j : ℕ} :
    w ∈ P.take (j + 1) ++ v :: P.drop (j + 1) ↔ w = v ∨ w ∈ P := by
  rw [List.mem_append, List.mem_cons]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ .inr (List.mem_of_mem_take h1))
      (fun h1 ↦ h1.elim .inl (fun h2 ↦ .inr (List.mem_of_mem_drop h2))),
    fun h ↦ h.elim (fun h1 ↦ .inr (.inl h1)) fun h1 ↦ ?_⟩
  rw [← List.take_append_drop (j + 1) P, List.mem_append] at h1
  exact h1.elim .inl (fun h2 ↦ .inr (.inr h2))

private theorem insertAt_nodup {P : List V} (hP : P.Nodup) {v : V} (hv : v ∉ P) (j : ℕ) :
    (P.take (j + 1) ++ v :: P.drop (j + 1)).Nodup := by
  have hsplit : (P.take (j + 1) ++ P.drop (j + 1)).Nodup := by
    simpa [List.take_append_drop] using hP
  rw [List.nodup_append] at hsplit ⊢
  refine ⟨hsplit.1, List.nodup_cons.mpr ⟨fun h ↦ hv (List.mem_of_mem_drop h), hsplit.2.1⟩, ?_⟩
  intro x hx y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact fun h ↦ hv (h ▸ List.mem_of_mem_take hx)
  · exact hsplit.2.2 x hx y hy

private theorem insertAt_getElem_le {P : List V} {v : V} {j k : ℕ} (hj : j + 1 < P.length)
    (hk : k ≤ j) : (P.take (j + 1) ++ v :: P.drop (j + 1))[k]'(by
      rw [insertAt_length hj]; omega) = P[k]'(by omega) := by
  rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]

private theorem insertAt_getElem_succ_j {P : List V} {v : V} {j : ℕ} (hj : j + 1 < P.length) :
    (P.take (j + 1) ++ v :: P.drop (j + 1))[j + 1]'(by
      rw [insertAt_length hj]; omega) = v := by
  rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
  have hlen : (P.take (j + 1)).length = j + 1 := by simp only [List.length_take]; omega
  simp [hlen]

private theorem insertAt_getElem_ge {P : List V} {v : V} {j k : ℕ} (hj : j + 1 < P.length)
    (hk1 : j + 2 ≤ k) (hk2 : k < P.length + 1) : (P.take (j + 1) ++ v :: P.drop (j + 1))[k]'(by
      rw [insertAt_length hj]; exact hk2) = P[k - 1]'(by omega) := by
  rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
  have hlen : (P.take (j + 1)).length = j + 1 := by simp only [List.length_take]; omega
  have hsub : k - (P.take (j + 1)).length = (k - (j + 2)) + 1 := by omega
  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega

private theorem insertAt_getElem_eq_v {P : List V} {v : V} {j m : ℕ} (hj : j + 1 < P.length)
    (hm : m = j + 1) :
    (P.take (j + 1) ++ v :: P.drop (j + 1))[m]'(by rw [insertAt_length hj]; omega) = v := by
  subst hm; exact insertAt_getElem_succ_j hj

private theorem insertAt_getElem_ge' {P : List V} {v : V} {j k m : ℕ} (hj : j + 1 < P.length)
    (hk1 : j + 2 ≤ k) (hk2 : k < P.length + 1) (hm : m = k - 1) :
    (P.take (j + 1) ++ v :: P.drop (j + 1))[k]'(by rw [insertAt_length hj]; exact hk2) =
      P[m]'(by omega) := by
  subst hm; exact insertAt_getElem_ge hj hk1 hk2

/-- **Lemma 1**: if `P` is a PC path of length `≥ 2`, `v ∉ P`, and
`col(v, P[i]) = col(P[i], P[i+1])`, then choosing the largest `j ≥ i` with
`col(v, P[j]) = col(P[j], P[j+1])` inserts `v` between `P[j]` and `P[j+1]` into a PC path. -/
theorem lem_pcp {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {P : List V} (hP : IsPCPathList C P) (_hP2 : 2 ≤ P.length)
    {v : V} (hv : v ∉ P) {i : ℕ} (hi : i + 1 < P.length)
    (hcol : C.get v (P[i]'(by omega)) (fun h ↦ hv (h ▸ List.getElem_mem _)) =
      C.get (P[i]'(by omega)) (P[i + 1]'hi) (hP.adj_getElem hi)) :
    ∃ j : ℕ, ∃ (hj : j + 1 < P.length), i ≤ j ∧
      let Q := P.take (j + 1) ++ v :: P.drop (j + 1)
      IsPCPathList C Q ∧ Q.length = P.length + 1 ∧
      (∀ w, w ∈ Q ↔ w = v ∨ w ∈ P) ∧
      C.get v (P[j]'(by omega)) (fun h ↦ hv (h ▸ List.getElem_mem _)) =
        C.get (P[j]'(by omega)) (P[j + 1]'hj) (hP.adj_getElem hj) := by
  classical
  let S : Finset ℕ := (Finset.range (P.length - 1)).filter fun k ↦
    ∃ (hk : k + 1 < P.length),
      C.get v (P[k]'(by omega)) (fun h ↦ hv (h ▸ List.getElem_mem _)) =
        C.get (P[k]'(by omega)) (P[k + 1]'hk) (hP.adj_getElem hk)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi, hcol⟩
  let j := S.max' ⟨i, hiS⟩
  have hjS : j ∈ S := Finset.max'_mem S ⟨i, hiS⟩
  have hij : i ≤ j := Finset.le_max' S i hiS
  obtain ⟨-, hj, hcolj⟩ := Finset.mem_filter.mp hjS
  let Q := P.take (j + 1) ++ v :: P.drop (j + 1)
  have hQlen : Q.length = P.length + 1 := insertAt_length hj
  have hQnodup : Q.Nodup := insertAt_nodup hP.nodup hv j
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hQchain : Q.IsChain (⊤ : SimpleGraph V).Adj := List.isChain_iff_getElem.mpr
    fun k hk heq ↦ absurd (hQnodup.getElem_inj_iff.mp heq) (by omega)
  refine ⟨j, hj, hij, isPCPathList_iff.mpr ⟨hQne, hQnodup, hQchain, fun k hk ↦ ?_⟩,
    hQlen, fun _ ↦ insertAt_mem, hcolj⟩
  rw [hQlen] at hk
  have ha1 : Q[k]'(by rw [hQlen]; omega) ≠ Q[k + 1]'(by rw [hQlen]; omega) :=
    fun heq ↦ absurd (hQnodup.getElem_inj_iff.mp heq) (by omega)
  have ha2 : Q[k + 1]'(by rw [hQlen]; omega) ≠ Q[k + 2]'(by rw [hQlen]; omega) :=
    fun heq ↦ absurd (hQnodup.getElem_inj_iff.mp heq) (by omega)
  refine ⟨ha1, ha2, fun heq ↦ ?_⟩
  rcases Nat.lt_trichotomy (k + 1) j with hlt | heqj1 | hgt
  · obtain ⟨h1, h2, hne⟩ := hP.color_ne (i := k) (by omega)
    exact hne ((top_get_congr (C := C) (insertAt_getElem_le hj (by omega))
      (insertAt_getElem_le hj (by omega)) ha1 h1).symm.trans
      (heq.trans (top_get_congr (C := C) (insertAt_getElem_le hj (by omega))
        (insertAt_getElem_le hj (by omega)) ha2 h2)))
  · obtain ⟨h1, h2, hne⟩ := hP.color_ne (i := k) (by omega)
    have e1 := top_get_congr (C := C) (insertAt_getElem_le hj (by omega))
      (insertAt_getElem_le hj (by omega)) ha1 h1
    have e2 := top_get_congr (C := C) (insertAt_getElem_le hj (by omega))
      (insertAt_getElem_eq_v hj (by omega)) ha2 (fun h ↦ hv (h.symm ▸ List.getElem_mem _))
    have e3 : C.get (P[k + 1]'(by omega)) v (fun h ↦ hv (h.symm ▸ List.getElem_mem _)) =
        C.get (P[k + 1]'(by omega)) (P[k + 2]'(by omega)) h2 := by
      rw [EdgeLabeling.get_comm]
      exact (top_get_congr (C := C) rfl (by congr 1) _ _).trans
        (hcolj.trans (top_get_congr (C := C) (by congr 1; exact heqj1.symm)
          (by congr 1; omega) _ _))
    exact hne (e1.symm.trans (heq.trans (e2.trans e3)))
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hgt) with hkj | hgt'
    · have hk0 : Q[k]'(by rw [hQlen]; omega) = P[j]'(by omega) :=
        (insertAt_getElem_le hj (by omega)).trans (by subst hkj; rfl)
      have hv_ne1 : v ≠ P[j]'(by omega) := fun h ↦ hv (h ▸ List.getElem_mem _)
      have hv_ne2 : P[j + 1]'hj ≠ v := fun h ↦ hv (h.symm ▸ List.getElem_mem _)
      have heq' := (top_get_congr (C := C) hk0 (insertAt_getElem_eq_v hj (by omega)) ha1
        hv_ne1.symm).symm.trans (heq.trans (top_get_congr (C := C)
          (insertAt_getElem_eq_v hj (by omega)) (insertAt_getElem_ge' hj (by omega) (by omega)
            (by omega)) ha2 hv_ne2.symm))
      exact top_tri_contrad hC hv_ne1 (hP.adj_getElem hj) hv_ne2 hcolj rfl
        ((top_get_symm C hv_ne2).trans
          (heq'.symm.trans ((top_get_symm C hv_ne1.symm).trans hcolj)))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt') with hkj1 | _
      · have hnot : j + 1 ∉ S := fun hm ↦ by
          have hle := Finset.le_max' S (j + 1) hm; change j + 1 ≤ j at hle; omega
        have hj2 : j + 2 < P.length := by omega
        have hv_ne : v ≠ P[j + 1]'hj := fun h ↦ hv (h ▸ List.getElem_mem _)
        refine hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj2,
          (top_get_congr (C := C) (insertAt_getElem_eq_v hj (by omega))
            (insertAt_getElem_ge' hj (by omega) (by omega) (by omega)) ha1 hv_ne).symm.trans
            (heq.trans (top_get_congr (C := C)
              (insertAt_getElem_ge' hj (by omega) (by omega) (by omega))
              (insertAt_getElem_ge' hj (by omega) (by omega) (by omega)) ha2
              (hP.adj_getElem hj2)))⟩)
      · obtain ⟨h1, h2, hne⟩ := hP.color_ne (i := k - 1) (by omega)
        exact hne ((top_get_congr (C := C) (insertAt_getElem_ge hj (by omega) (by omega))
          (insertAt_getElem_ge' hj (by omega) (by omega) (by omega)) ha1 h1).symm.trans
          (heq.trans (top_get_congr (C := C)
            (insertAt_getElem_ge' hj (by omega) (by omega) (by omega))
            (insertAt_getElem_ge' hj (by omega) (by omega) (by omega)) ha2 h2)))

/-- Specialization of `lem_pcp` at index `i = 0`, preserving endpoints and the color of the
first edge whether `v` is inserted at `j = 0` or `j > 0`. -/
theorem lem_pcp_at_zero {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {P : List V} (hP : IsPCPathList C P) (hP2 : 2 ≤ P.length)
    {v : V} (hv : v ∉ P)
    (hcol : C.get v (P[0]'(by omega)) (fun h ↦ hv (h ▸ List.getElem_mem _)) =
      C.get (P[0]'(by omega)) (P[1]'(by omega)) (hP.adj_getElem (i := 0) (by omega))) :
    ∃ Q : List V, IsPCPathList C Q ∧ Q.length = P.length + 1 ∧
      Q.head? = P.head? ∧ Q.getLast? = P.getLast? ∧
      (∀ w, w ∈ Q ↔ w = v ∨ w ∈ P) ∧
      ∀ (hQ2 : 2 ≤ Q.length) (h01 : Q[0]'(by omega) ≠ Q[1]'(by omega))
        (hp01 : P[0]'(by omega) ≠ P[1]'(by omega)),
        C.get (Q[0]'(by omega)) (Q[1]'(by omega)) h01 =
          C.get (P[0]'(by omega)) (P[1]'(by omega)) hp01 := by
  obtain ⟨j, hj, -, hQ, hQlen, hQmem, hcolj⟩ := lem_pcp hC hP hP2 hv (i := 0) (by omega) hcol
  let Q := P.take (j + 1) ++ v :: P.drop (j + 1)
  refine ⟨Q, hQ, hQlen, ?_, ?_, hQmem, fun hQ2 h01 hp01 ↦ ?_⟩
  · rw [List.head?_eq_getElem?, List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by rw [hQlen]; omega), List.getElem?_eq_getElem (by omega)]
    exact congrArg some (insertAt_getElem_le hj (Nat.zero_le j))
  · rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by rw [hQlen]; omega), List.getElem?_eq_getElem (by omega)]
    exact congrArg some ((show Q[Q.length - 1]'(by rw [hQlen]; omega) =
        Q[P.length]'(by rw [hQlen]; omega) by congr 1; dsimp only [Q]; rw [hQlen]; omega).trans
      (insertAt_getElem_ge' hj (by omega) (by omega) rfl))
  · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
    · have h0 := insertAt_getElem_le (P := P) (v := v) hj (le_refl 0)
      have h1 := insertAt_getElem_succ_j (P := P) (v := v) hj
      have hv_ne : v ≠ P[0]'(by omega) := fun h ↦ hv (h ▸ List.getElem_mem _)
      exact (top_get_congr (C := C) h0 h1 h01 hv_ne.symm).trans
        ((top_get_symm C hv_ne.symm).trans hcolj)
    · exact top_get_congr (C := C) (insertAt_getElem_le (P := P) (v := v) hj (Nat.zero_le j))
        (insertAt_getElem_le (P := P) (v := v) hj hjpos) h01 hp01

end LemmaPCp

section LemmaStar

variable {V K : Type*}

private theorem lem_star_extend [Fintype V] {C : TopEdgeLabeling V K}
    (hC : IsMonoTriangleFree C) {v : V} {P : List V} (hP : IsPCPathList C P)
    (hlast : P.getLast? = some v) (hlt : P.length < Fintype.card V) :
    ∃ Q : List V, IsPCPathList C Q ∧ Q.getLast? = some v ∧ Q.length = P.length + 1 := by
  classical
  have hcard : P.toFinset.card < (Finset.univ : Finset V).card := by
    rw [List.toFinset_card_of_nodup hP.nodup, Finset.card_univ]; exact hlt
  obtain ⟨u, huS⟩ := Finset.sdiff_nonempty.mpr fun h ↦ (Finset.card_le_card h).not_gt hcard
  have hu : u ∉ P := fun h ↦ (Finset.mem_sdiff.mp huS).2 (List.mem_toFinset.mpr h)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hP.length_pos) with h1 | h2
  · cases P with
    | nil => simp at h1
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact ⟨[u, v], isPCPathList_pair C (fun h ↦ hu (by simp [h, hlast])), rfl, by simp⟩
      | cons _ _ => simp at h1
  · have hP2 : 2 ≤ P.length := h2
    have h01 : P[0]'(by omega) ≠ P[1]'(by omega) := hP.adj_getElem (i := 0) (by omega)
    have hu0 : u ≠ P[0]'(by omega) := fun h ↦ hu (h ▸ List.getElem_mem _)
    by_cases hcol : C.get u (P[0]'(by omega)) hu0 =
        C.get (P[0]'(by omega)) (P[1]'(by omega)) h01
    · obtain ⟨Q, hQ, hQlen, -, hQlast, -, -⟩ := lem_pcp_at_zero hC hP hP2 hu hcol
      exact ⟨Q, hQ, hQlast.trans hlast, hQlen⟩
    · refine ⟨u :: P, hP.cons_top hu fun _ _ _ ↦ hcol, ?_, by simp⟩
      cases P with | nil => simp at hP2 | cons x xs => rw [List.getLast?_cons_cons]; exact hlast

/-- **Lemma 2**: in any mono-$C_3$-free edge-colored `K_n`, every vertex `v`
is the starting vertex of a properly colored Hamilton path. -/
theorem lem_star [Fintype V] {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C) (v : V) :
    ∃ P : List V, IsPCPathList C P ∧ P.head? = some v ∧ P.length = Fintype.card V := by
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V →
      ∃ R : List V, IsPCPathList C R ∧ R.getLast? = some v ∧ R.length = k := by
    intro k hk1 hkcard
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact ⟨[v], isPCPathList_singleton C v, rfl, rfl⟩
      | succ m =>
        obtain ⟨R, hR, hRlast, hRlen⟩ := ih (by omega) (by omega)
        obtain ⟨Q, hQ, hQlast, hQlen⟩ := lem_star_extend hC hR hRlast (by omega)
        exact ⟨Q, hQ, hQlast, by omega⟩
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨R, hR, hRlast, hRlen⟩ := hstep (Fintype.card V) hpos (le_refl _)
  refine ⟨R.reverse, hR.reverse, ?_, by simp [hRlen]⟩
  rw [List.head?_reverse, hRlast]

/-- Induced `Finset` form of `lem_star`: every `S : Finset V` with `v ∈ S` has a PC Hamilton
path starting at `v` and spanning `S`. -/
theorem lem_star_on_finset {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {S : Finset V} {v : V} (hv : v ∈ S) :
    ∃ P : List V, IsPCPathList C P ∧ P.head? = some v ∧ P.length = S.card ∧
      ∀ w : V, w ∈ P ↔ w ∈ S := by
  classical
  let f : S ↪ V := Function.Embedding.subtype (· ∈ S)
  let C' : TopEdgeLabeling S K := TopEdgeLabeling.pullback C f
  have hC' : IsMonoTriangleFree C' := hC.pullback_hom ⟨f, by simp⟩ f.injective
  obtain ⟨P', hP', hhead', hlen'⟩ := lem_star hC' ⟨v, hv⟩
  let P := P'.map Subtype.val
  have hP : IsPCPathList C P := hP'.map_embedding f
  have hlen : P.length = S.card := by simpa [P, Fintype.card_coe] using hlen'
  refine ⟨P, hP, ?_, hlen, fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
  · cases P' with
    | nil => exact absurd rfl hP'.ne_nil
    | cons x xs => simp only [List.head?_cons, Option.some.injEq] at hhead'; simp [P, hhead']
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw; exact x.2
  · exact List.mem_map.mpr ⟨⟨w, hw⟩, hP'.mem_of_length_eq_card hlen' ⟨w, hw⟩, rfl⟩

end LemmaStar

section LemmaSpanningNiceShovel

variable {V K : Type*}

/-- Every mono-$C_3$-free triangle has a center edge. -/
theorem IsMonoTriangleFree.exists_centerEdge {C : TopEdgeLabeling V K}
    (hC : IsMonoTriangleFree C) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    IsCenterEdge C a b c ∨ IsCenterEdge C b c a ∨ IsCenterEdge C c a b := by
  by_cases h1 : C.get a b hab = C.get b c hbc
  · right; right
    refine isCenterEdge_iff.mpr ⟨hca, hbc.symm, hab, fun heq ↦ ?_, fun heq ↦ ?_⟩
    · exact top_tri_contrad hC hab hbc hca rfl h1.symm
        (heq.trans ((top_get_symm C hbc.symm).trans h1.symm))
    · exact top_tri_contrad hC hab hbc hca rfl h1.symm heq
  · by_cases h2 : C.get a b hab = C.get c a hca
    · right; left
      refine isCenterEdge_iff.mpr ⟨hbc, hab.symm, hca, fun heq ↦ h1 ?_, fun heq ↦ h1 ?_⟩
      · exact (top_get_symm C hab).trans heq.symm
      · exact h2.trans heq.symm
    · left
      refine isCenterEdge_iff.mpr ⟨hab, hca.symm, hbc, fun heq ↦ h2 ?_, h1⟩
      exact heq.trans (top_get_symm C hca.symm)

private theorem niceShovel_pair {C : TopEdgeLabeling V K} {w₁ w₂ u₂ u₃ : V}
    (hw₁₂ : w₁ ≠ w₂) (hu₂w₁ : u₂ ≠ w₁) (hu₃w₁ : u₃ ≠ w₁)
    (hu₂w₂ : u₂ ≠ w₂) (hu₃w₂ : u₃ ≠ w₂) (hce : IsCenterEdge C u₂ u₃ w₁)
    (hneq₂ : C.get w₁ w₂ hw₁₂ ≠ C.get w₁ u₂ hu₂w₁.symm)
    (hneq₃ : C.get w₁ w₂ hw₁₂ ≠ C.get w₁ u₃ hu₃w₁.symm) : NiceShovel C w₁ [w₂] u₂ u₃ :=
  niceShovel_iff.mpr ⟨isPCPathList_pair C hw₁₂, by simp [hu₂w₁, hu₂w₂],
    by simp [hu₃w₁, hu₃w₂], hce, fun w₂' rest' hrest _ _ _ ↦ by
      simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest; exact ⟨hneq₂, hneq₃⟩⟩

private theorem lem_spanning_nice_shovel_three [Fintype V] (h3 : Fintype.card V = 3)
    {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C) :
    ∃ (w₁ : V) (rest : List V) (u₂ u₃ : V),
      NiceShovel C w₁ rest u₂ u₃ ∧ (w₁ :: rest).length + 2 = 3 := by
  let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq h3).symm
  have hnice : ∀ {x y z : V}, IsCenterEdge C y z x →
      NiceShovel C x [] y z ∧ ([x]).length + 2 = 3 := fun hce ↦
    ⟨niceShovel_iff.mpr ⟨isPCPathList_singleton C _, by simp [hce.distinct.2.1],
      by simp [hce.distinct.2.2], hce, fun _ _ h ↦ by simp at h⟩, rfl⟩
  rcases hC.exists_centerEdge (a := e 0) (b := e 1) (c := e 2)
    (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) with h | h | h
  exacts [⟨e 2, [], e 0, e 1, hnice h⟩, ⟨e 0, [], e 1, e 2, hnice h⟩,
    ⟨e 1, [], e 2, e 0, hnice h⟩]

private theorem lem_spanning_nice_shovel_four [Fintype V] (h4 : Fintype.card V = 4)
    {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C) :
    ∃ (w₁ : V) (rest : List V) (u₂ u₃ : V),
      NiceShovel C w₁ rest u₂ u₃ ∧ (w₁ :: rest).length + 2 = 4 := by
  classical
  let e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq h4).symm
  by_cases hrep : ∃ (v a b c : V),
      v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        ∃ (hva : v ≠ a) (hvb : v ≠ b), C.get v a hva = C.get v b hvb
  · obtain ⟨v, a, b, c, hva, hvb, hvc, hab, hbc, hca, _, _, hcol_ab⟩ := hrep
    by_cases hcol_c : C.get v c hvc = C.get v a hva
    · have hcol_bc : C.get v b hvb = C.get v c hvc := hcol_ab.symm.trans hcol_c.symm
      have hmono : ∀ {x y z : V} (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
          (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x),
          C.get v x hvx = C.get v y hvy → C.get v y hvy = C.get v z hvz →
          IsCenterEdge C x y z → NiceShovel C z [v] x y := by
        intro x y z hvx hvy hvz hxy hyz hzx h1 h2 hce
        have hzx_ne := top_tri_ne_of_eq hC hvz hvx hzx (h1.trans h2).symm
        have hzy_ne := top_tri_ne_of_eq hC hvz hvy hyz.symm h2.symm
        exact niceShovel_pair hvz.symm hzx.symm hyz hvx.symm hvy.symm hce
          (fun heq ↦ hzx_ne (heq.symm.trans (top_get_symm C hvz.symm)))
          (fun heq ↦ hzy_ne (heq.symm.trans (top_get_symm C hvz.symm)))
      rcases hC.exists_centerEdge hab hbc hca with h | h | h
      exacts [⟨c, [v], a, b, hmono hva hvb hvc hab hbc hca hcol_ab hcol_bc h, rfl⟩,
        ⟨a, [v], b, c, hmono hvb hvc hva hbc hca hab hcol_bc hcol_c h, rfl⟩,
        ⟨b, [v], c, a, hmono hvc hva hvb hca hab hbc hcol_c hcol_ab h, rfl⟩]
    · have hab_ne : C.get a b hab ≠ C.get v a hva := top_tri_ne_of_eq hC hva hvb hab hcol_ab
      have hce : IsCenterEdge C a b v := isCenterEdge_iff.mpr
        ⟨hab, hva.symm, hvb.symm,
          fun heq ↦ hab_ne (heq.trans (top_get_symm C hva.symm)),
          fun heq ↦ hab_ne ((heq.trans (top_get_symm C hvb.symm)).trans hcol_ab.symm)⟩
      exact ⟨v, [c], a, b, niceShovel_pair hvc hva.symm hvb.symm hca.symm hbc hce
        hcol_c (fun h' ↦ hcol_c (h'.trans hcol_ab.symm)), rfl⟩
  · have hne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j h ↦ e.injective.ne h
    have hneq_all : ∀ {x y z w : V} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
        (hyz : y ≠ z) (hzw : z ≠ w) (hwy : w ≠ y), C.get x y hxy ≠ C.get x z hxz :=
      fun hxy hxz hxw hyz hzw hwy hcol ↦
        hrep ⟨_, _, _, _, hxy, hxz, hxw, hyz, hzw, hwy, hxy, hxz, hcol⟩
    have hce : IsCenterEdge C (e 1) (e 2) (e 0) := isCenterEdge_iff.mpr
      ⟨hne 1 2 (by decide), hne 1 0 (by decide), hne 2 0 (by decide),
        hneq_all (hne 1 2 (by decide)) (hne 1 0 (by decide)) (hne 1 3 (by decide))
          (hne 2 0 (by decide)) (hne 0 3 (by decide)) (hne 3 2 (by decide)),
        fun heq ↦ (hneq_all (hne 2 1 (by decide)) (hne 2 0 (by decide)) (hne 2 3 (by decide))
          (hne 1 0 (by decide)) (hne 0 3 (by decide)) (hne 3 1 (by decide)))
          ((top_get_symm C (hne 2 1 (by decide))).trans heq)⟩
    exact ⟨e 0, [e 3], e 1, e 2, niceShovel_pair (hne 0 3 (by decide)) (hne 1 0 (by decide))
      (hne 2 0 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide)) hce
      (hneq_all (hne 0 3 (by decide)) (hne 0 1 (by decide)) (hne 0 2 (by decide))
        (hne 3 1 (by decide)) (hne 1 2 (by decide)) (hne 2 3 (by decide)))
      (hneq_all (hne 0 3 (by decide)) (hne 0 2 (by decide)) (hne 0 1 (by decide))
        (hne 3 2 (by decide)) (hne 2 1 (by decide)) (hne 1 3 (by decide))), rfl⟩

private theorem reverse_insertAt_eq {P : List V} {x : V} {j : ℕ} (hj : j + 1 < P.length) :
    (P.reverse.take (j + 1) ++ x :: P.reverse.drop (j + 1)).reverse =
      P.take (P.length - 1 - j) ++ x :: P.drop (P.length - 1 - j) := by
  let R := P.reverse
  let Q_R := R.take (j + 1) ++ x :: R.drop (j + 1)
  let m := P.length - 1 - j
  have hRlen : R.length = P.length := List.length_reverse
  have hjR : j + 1 < R.length := by omega
  have hQRlen : Q_R.length = P.length + 1 := by rw [insertAt_length hjR, hRlen]
  have hm_lt : m < P.length := by omega
  have htakelen : (P.take m).length = m := by simp [hm_lt.le]
  have hRHSlen : (P.take m ++ x :: P.drop m).length = P.length + 1 := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]; omega
  have hQ_rev (k : ℕ) (hk : k < P.length + 1) :
      Q_R.reverse[k]'(by rw [List.length_reverse, hQRlen]; exact hk) =
        Q_R[P.length - k]'(by rw [hQRlen]; omega) := by rw [List.getElem_reverse]; congr 1; omega
  refine List.ext_getElem (by rw [List.length_reverse, hQRlen, hRHSlen]) fun k hk1 hk2 ↦ ?_
  rw [List.length_reverse, hQRlen] at hk1; rw [hQ_rev k hk1]
  rcases Nat.lt_trichotomy k m with hlt | rfl | hgt
  · have he2 := insertAt_getElem_ge (P := R) (v := x) hjR (k := P.length - k)
      (by omega) (by omega)
    have he3 : R[P.length - k - 1]'(by omega) = P[k]'(hlt.trans hm_lt) := by
      simp only [R, List.getElem_reverse]; congr 1; omega
    have hR : (P.take m ++ x :: P.drop m)[k]'hk2 = P[k]'(hlt.trans hm_lt) := by
      rw [List.getElem_append_left (by omega), List.getElem_take]
    exact (he2.trans he3).trans hR.symm
  · have he1 : Q_R[P.length - m]'(by rw [hQRlen]; omega) =
        Q_R[j + 1]'(by rw [hQRlen]; omega) := by congr 1; omega
    have hR : (P.take m ++ x :: P.drop m)[m]'hk2 = x := by
      rw [List.getElem_append_right (by omega)]; simp [htakelen]
    exact (he1.trans (insertAt_getElem_succ_j hjR)).trans hR.symm
  · have he2 := insertAt_getElem_le (P := R) (v := x) hjR (k := P.length - k) (by omega)
    have he3 : R[P.length - k]'(by omega) = P[k - 1]'(by omega) := by
      simp only [R, List.getElem_reverse]; congr 1; omega
    have hR : (P.take m ++ x :: P.drop m)[k]'hk2 = P[k - 1]'(by omega) := by
      rw [List.getElem_append_right (by omega)]
      have hsub : k - (P.take m).length = (k - (m + 1)) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
    exact (he2.trans he3).trans hR.symm

private theorem lem_insert_after_head_or_prepend {C : TopEdgeLabeling V K}
    (hC : IsMonoTriangleFree C) {w₁ w₂ x : V} {rest₀ : List V}
    (hP : IsPCPathList C (w₁ :: w₂ :: rest₀)) (hx : x ∉ w₁ :: w₂ :: rest₀) :
    (∃ rest' : List V, IsPCPathList C (w₁ :: w₂ :: rest') ∧
        (w₁ :: w₂ :: rest').length = (w₁ :: w₂ :: rest₀).length + 1 ∧
        ∀ z, z ∈ w₁ :: w₂ :: rest' ↔ z = x ∨ z ∈ w₁ :: w₂ :: rest₀) ∨
      IsPCPathList C (w₁ :: x :: w₂ :: rest₀) := by
  let P := w₁ :: w₂ :: rest₀
  let R := P.reverse
  have hR : IsPCPathList C R := hP.reverse
  have hRlen : R.length = P.length := List.length_reverse
  have hR2 : 2 ≤ R.length := by simp [R, P]
  have hxR : x ∉ R := by rw [List.mem_reverse]; exact hx
  have hr0 : x ≠ R[0]'(by omega) := fun h ↦ hxR (h ▸ List.getElem_mem _)
  have hr01 : R[0]'(by omega) ≠ R[1]'(by omega) := hR.adj_getElem (i := 0) (by omega)
  by_cases hcol : C.get x (R[0]'(by omega)) hr0 =
      C.get (R[0]'(by omega)) (R[1]'(by omega)) hr01
  · obtain ⟨j, hj, -, hQR, hQRlen, hQRmem, -⟩ :=
      lem_pcp hC hR hR2 hxR (i := 0) (by omega) hcol
    let Q := (R.take (j + 1) ++ x :: R.drop (j + 1)).reverse
    have hQ : IsPCPathList C Q := hQR.reverse
    have hQlen : Q.length = P.length + 1 := by rw [List.length_reverse, hQRlen, hRlen]
    have hQmem : ∀ z, z ∈ Q ↔ z = x ∨ z ∈ P := fun z ↦ by
      rw [List.mem_reverse]; exact (hQRmem z).trans (by simp [R])
    have hjP : j + 1 < P.length := by omega
    have hQ_eq := reverse_insertAt_eq (P := P) (x := x) hjP
    change Q = P.take (P.length - 1 - j) ++ x :: P.drop (P.length - 1 - j) at hQ_eq
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjP) with hj_eq | hj_lt
    · have hm1 : P.length - 1 - j = 1 := by omega
      have h1 : P.take 1 ++ x :: P.drop 1 = w₁ :: x :: w₂ :: rest₀ := rfl
      rw [hm1, h1] at hQ_eq
      exact .inr (hQ_eq ▸ hQ)
    · obtain ⟨d, hd⟩ : ∃ d, P.length - 1 - j = d + 2 := ⟨P.length - 3 - j, by omega⟩
      have h2 : P.take (d + 2) ++ x :: P.drop (d + 2) =
          w₁ :: w₂ :: (rest₀.take d ++ x :: rest₀.drop d) := rfl
      rw [hd, h2] at hQ_eq
      exact .inl ⟨_, hQ_eq ▸ hQ, hQ_eq ▸ hQlen, fun z ↦ hQ_eq ▸ hQmem z⟩
  · have hQR : IsPCPathList C (x :: R) := hR.cons_top hxR fun _ _ _ ↦ hcol
    have hQ : IsPCPathList C (w₁ :: w₂ :: (rest₀ ++ [x])) := by
      simpa [P, R] using hQR.reverse
    refine .inl ⟨rest₀ ++ [x], hQ, by simp, fun z ↦ ?_⟩
    rw [List.mem_cons, List.mem_cons, List.mem_append, List.mem_singleton,
      List.mem_cons, List.mem_cons]
    exact ⟨fun h ↦ by rcases h with h | h | h | h <;> simp [h],
      fun h ↦ by rcases h with h | h | h | h <;> simp [h]⟩

private theorem mem_cons_insert_not {x y a : V} {bs : List V}
    (hx : x ≠ y) (ha : x ∉ a :: bs) : x ∉ a :: y :: bs := fun h ↦
  (List.mem_cons.mp h).elim (fun h1 ↦ ha (h1 ▸ List.mem_cons_self ..))
    fun h1 ↦ (List.mem_cons.mp h1).elim hx (fun h2 ↦ ha (List.mem_cons_of_mem _ h2))

private theorem niceShovel_prepend_apex {C : TopEdgeLabeling V K}
    {x y z w₁ w₂ : V} {rest₀ : List V}
    (hce : IsCenterEdge C y z x) (hP : IsPCPathList C (w₁ :: w₂ :: rest₀))
    (hx : x ∉ w₁ :: w₂ :: rest₀) (hy : y ∉ w₁ :: w₂ :: rest₀) (hz : z ∉ w₁ :: w₂ :: rest₀)
    (hxw : ∀ (hx₁ : x ≠ w₁) (hw₁₂ : w₁ ≠ w₂), C.get x w₁ hx₁ ≠ C.get w₁ w₂ hw₁₂)
    (hxy : ∀ (hx₁ : x ≠ w₁) (hxy' : x ≠ y), C.get x w₁ hx₁ ≠ C.get x y hxy')
    (hxz : ∀ (hx₁ : x ≠ w₁) (hxz' : x ≠ z), C.get x w₁ hx₁ ≠ C.get x z hxz') :
    NiceShovel C x (w₁ :: w₂ :: rest₀) y z := by
  have hP' : IsPCPathList C (x :: w₁ :: w₂ :: rest₀) := hP.cons_top hx fun _ _ _ ↦ hxw _ _
  refine niceShovel_iff.mpr ⟨hP', ?_, ?_, hce, fun w' rest' hrest hw₁' hwy hwz ↦ ?_⟩
  · simp [hce.distinct.2.1, hy]
  · simp [hce.distinct.2.2, hz]
  · simp only [List.cons.injEq] at hrest
    obtain ⟨rfl, rfl⟩ := hrest
    exact ⟨hxy hw₁' hwy, hxz hw₁' hwz⟩

private theorem lem_extend_nice_shovel_wlog {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {w₁ w₂ : V} {rest₀ : List V} {u₂ u₃ v : V}
    (hY : NiceShovel C w₁ (w₂ :: rest₀) u₂ u₃)
    (hv : v ∉ w₁ :: w₂ :: rest₀) (hvu₂ : v ≠ u₂) (hvu₃ : v ≠ u₃)
    (hcase : (∀ (hvw₁ : v ≠ w₁) (hwu₂ : w₁ ≠ u₂) (hwu₃ : w₁ ≠ u₃),
        C.get v w₁ hvw₁ ≠ C.get w₁ u₂ hwu₂ ∧ C.get v w₁ hvw₁ ≠ C.get w₁ u₃ hwu₃) ∨
      (∃ (hvw₁ : v ≠ w₁) (hwu₂ : w₁ ≠ u₂), C.get v w₁ hvw₁ = C.get w₁ u₂ hwu₂)) :
    ∃ (w₁' : V) (rest' : List V) (u₂' u₃' : V),
      NiceShovel C w₁' rest' u₂' u₃' ∧
        (w₁' :: rest').length = (w₁ :: w₂ :: rest₀).length + 1 := by
  classical
  have hP := hY.isPCPathList
  have hd := hY.distinct
  have hvw₁ : v ≠ w₁ := fun h ↦ hv (by simp [h])
  have hw₁₂ : w₁ ≠ w₂ := hP.adj_getElem (i := 0) (by simp)
  rcases hcase with hnot | ⟨_, _, hα⟩
  · rcases lem_insert_after_head_or_prepend hC hP hv with ⟨rest', hQ, hQlen, hQmem⟩ | hQ
    · refine ⟨w₁, w₂ :: rest', u₂, u₃, niceShovel_iff.mpr ⟨hQ, ?_, ?_, hY.centerEdge, ?_⟩, hQlen⟩
      · intro h; exact (hQmem u₂).mp h |>.elim (fun h' ↦ hvu₂ h'.symm) hd.2.1
      · intro h; exact (hQmem u₃).mp h |>.elim (fun h' ↦ hvu₃ h'.symm) hd.2.2.1
      · intro w₂' rest'' hrest hw₁' hwu₂ hwu₃
        simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest
        exact ⟨hY.first_ne_left hw₁' hwu₂, hY.first_ne_right hw₁' hwu₃⟩
    · refine ⟨w₁, v :: w₂ :: rest₀, u₂, u₃, niceShovel_iff.mpr ⟨hQ,
          mem_cons_insert_not hvu₂.symm hd.2.1, mem_cons_insert_not hvu₃.symm hd.2.2.1,
          hY.centerEdge, fun w₂' rest' hrest hw₁' hwu₂ hwu₃ ↦ ?_⟩, by simp⟩
      simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest
      have hpair := hnot hw₁'.symm hwu₂ hwu₃
      exact ⟨fun h ↦ hpair.1 ((top_get_symm C hw₁'.symm).trans h),
        fun h ↦ hpair.2 ((top_get_symm C hw₁'.symm).trans h)⟩
  · have hwu₂ : w₁ ≠ u₂ := hd.2.2.2.1.symm
    have hwu₃ : w₁ ≠ u₃ := hd.2.2.2.2.symm
    have hvu₂_ne : C.get u₂ v hvu₂.symm ≠ C.get w₁ u₂ hwu₂ :=
      top_tri_ne_of_eq hC hwu₂ hvw₁.symm hvu₂.symm (hα.symm.trans (top_get_symm C hvw₁))
    have hce_v : IsCenterEdge C u₂ v w₁ := isCenterEdge_iff.mpr
      ⟨hvu₂.symm, hwu₂.symm, hvw₁,
        fun heq ↦ hvu₂_ne (heq.trans (top_get_symm C hwu₂.symm)),
        fun heq ↦ hvu₂_ne (heq.trans hα)⟩
    rcases lem_insert_after_head_or_prepend hC hP hd.2.2.1 with ⟨rest', hQ, hQlen, hQmem⟩ | hQ
    · refine ⟨w₁, w₂ :: rest', u₂, v, niceShovel_iff.mpr ⟨hQ, ?_, ?_, hce_v, ?_⟩, hQlen⟩
      · intro h; exact (hQmem u₂).mp h |>.elim (fun h' ↦ hd.1 h') hd.2.1
      · intro h; exact (hQmem v).mp h |>.elim (fun h' ↦ hvu₃ h') hv
      · intro w₂' rest'' hrest hw₁' hwu₂' _
        simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest
        have hne2 := hY.first_ne_left hw₁' hwu₂'
        exact ⟨hne2, fun heq ↦ hne2 (heq.trans ((top_get_symm C hvw₁.symm).trans hα))⟩
    · by_cases hu₃w₁ : C.get w₁ u₃ hwu₃ = C.get w₁ u₂ hwu₂
      · have hw₁₂_ne : C.get w₁ u₂ hwu₂ ≠ C.get w₁ w₂ hw₁₂ := (hY.first_ne_left hw₁₂ hwu₂).symm
        have hu₂₃_ne : C.get u₂ u₃ hd.1 ≠ C.get w₁ u₂ hwu₂ :=
          top_tri_ne_of_eq hC hwu₂ hwu₃ hd.1 hu₃w₁.symm
        have hu₃v_ne : C.get u₃ v hvu₃.symm ≠ C.get w₁ u₃ hwu₃ :=
          top_tri_ne_of_eq hC hwu₃ hvw₁.symm hvu₃.symm
            ((hu₃w₁.trans hα.symm).trans (top_get_symm C hvw₁))
        rcases hC.exists_centerEdge hvu₂ hd.1 hvu₃.symm with hce' | hce' | hce'
        · refine ⟨u₃, w₁ :: w₂ :: rest₀, v, u₂,
            niceShovel_prepend_apex hce' hP hd.2.2.1 hv hd.2.1
              (fun _ _ heq ↦ hw₁₂_ne (hu₃w₁.symm.trans ((top_get_symm C _).trans heq)))
              (fun _ _ heq ↦ hu₃v_ne (heq.symm.trans (top_get_symm C _)))
              (fun _ _ heq ↦ hu₂₃_ne ((top_get_symm C _).trans
                (heq.symm.trans ((top_get_symm C _).trans hu₃w₁)))), by simp⟩
        · refine ⟨v, w₁ :: w₂ :: rest₀, u₃, u₂,
            niceShovel_prepend_apex hce'.symm hP hv hd.2.2.1 hd.2.1
              (fun _ _ heq ↦ hw₁₂_ne (hα.symm.trans heq))
              (fun _ _ heq ↦ hu₃v_ne ((top_get_symm C _).trans
                (heq.symm.trans (hα.trans hu₃w₁.symm))))
              (fun _ _ heq ↦ hvu₂_ne ((top_get_symm C _).trans (heq.symm.trans hα))),
            by simp⟩
        · refine ⟨u₂, w₁ :: w₂ :: rest₀, v, u₃,
            niceShovel_prepend_apex hce'.symm hP hd.2.1 hv hd.2.2.1
              (fun _ _ heq ↦ hw₁₂_ne ((top_get_symm C _).trans heq))
              (fun _ _ heq ↦ hvu₂_ne (heq.symm.trans (top_get_symm C _)))
              (fun _ _ heq ↦ hu₂₃_ne (heq.symm.trans (top_get_symm C _))), by simp⟩
      · refine ⟨w₁, u₃ :: w₂ :: rest₀, u₂, v, niceShovel_iff.mpr ⟨hQ,
            mem_cons_insert_not hd.1 hd.2.1, mem_cons_insert_not hvu₃ hv,
            hce_v, fun w₂' rest' hrest hw₁' _ _ ↦ ?_⟩, by simp⟩
        simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest
        exact ⟨hu₃w₁, fun heq ↦ hu₃w₁ (heq.trans ((top_get_symm C hvw₁.symm).trans hα))⟩

private theorem lem_extend_nice_shovel {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {w₁ : V} {rest : List V} {u₂ u₃ v : V}
    (hY : NiceShovel C w₁ rest u₂ u₃) (hrest : rest ≠ [])
    (hv : v ∉ w₁ :: rest) (hvu₂ : v ≠ u₂) (hvu₃ : v ≠ u₃) :
    ∃ (w₁' : V) (rest' : List V) (u₂' u₃' : V),
      NiceShovel C w₁' rest' u₂' u₃' ∧ (w₁' :: rest').length = (w₁ :: rest).length + 1 := by
  classical
  cases rest with
  | nil => exact absurd rfl hrest
  | cons w₂ rest₀ =>
    have hd := hY.distinct
    have hvw₁ : v ≠ w₁ := fun h ↦ hv (by simp [h])
    by_cases h2 : C.get v w₁ hvw₁ = C.get w₁ u₂ hd.2.2.2.1.symm
    · exact lem_extend_nice_shovel_wlog hC hY hv hvu₂ hvu₃ (.inr ⟨hvw₁, hd.2.2.2.1.symm, h2⟩)
    · by_cases h3 : C.get v w₁ hvw₁ = C.get w₁ u₃ hd.2.2.2.2.symm
      · exact lem_extend_nice_shovel_wlog hC hY.symm hv hvu₃ hvu₂
          (.inr ⟨hvw₁, hd.2.2.2.2.symm, h3⟩)
      · exact lem_extend_nice_shovel_wlog hC hY hv hvu₂ hvu₃ (.inl fun _ _ _ ↦ ⟨h2, h3⟩)

/-- **Lemma 3**: every mono-$C_3$-free edge-colored `K_n` with `n ≥ 3`
contains a spanning nice `(n - 2)`-shovel. -/
theorem lem_spanning_nice_shovel [Fintype V] (hn : 3 ≤ Fintype.card V)
    {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C) :
    ∃ (w₁ : V) (rest : List V) (u₂ u₃ : V),
      NiceShovel C w₁ rest u₂ u₃ ∧ (w₁ :: rest).length + 2 = Fintype.card V := by
  classical
  rcases eq_or_lt_of_le hn with h3 | h4le
  · obtain ⟨w₁, rest, u₂, u₃, hY, hlen⟩ := lem_spanning_nice_shovel_three h3.symm hC
    exact ⟨w₁, rest, u₂, u₃, hY, by omega⟩
  · have hstep : ∀ m : ℕ, 4 ≤ m → m ≤ Fintype.card V →
        ∃ (w₁ : V) (rest : List V) (u₂ u₃ : V),
          NiceShovel C w₁ rest u₂ u₃ ∧ (w₁ :: rest).length + 2 = m := by
      intro m hm4 hmcard
      induction m with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hm4 with h4 | _
        · have hk4 : k + 1 = 4 := h4.symm
          obtain ⟨S, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
            (by simpa [Finset.card_univ] using (hk4 ▸ hmcard))
          let f : S ↪ V := Function.Embedding.subtype (· ∈ S)
          let C' : TopEdgeLabeling S K := TopEdgeLabeling.pullback C f
          have hC' : IsMonoTriangleFree C' := hC.pullback_hom ⟨f, by simp⟩ f.injective
          obtain ⟨w₁', rest', u₂', u₃', hY', hlen'⟩ :=
            lem_spanning_nice_shovel_four (by simpa [Fintype.card_coe, hk4] using hScard) hC'
          refine ⟨w₁'.1, rest'.map Subtype.val, u₂'.1, u₃'.1, hY'.map_embedding f, ?_⟩
          simpa [hk4] using hlen'
        · obtain ⟨w₁, rest, u₂, u₃, hY, hlen⟩ := ih (by omega) (by omega)
          have hrest : rest ≠ [] := fun hnil ↦ by rw [hnil, List.length_singleton] at hlen; omega
          have hd := hY.distinct
          let U : Finset V := insert u₂ (insert u₃ (w₁ :: rest).toFinset)
          have hu₃ : u₃ ∉ (w₁ :: rest).toFinset := by simpa using hd.2.2.1
          have hu₂ : u₂ ∉ insert u₃ (w₁ :: rest).toFinset := fun h ↦
            (Finset.mem_insert.mp h).elim hd.1 (fun h' ↦ hd.2.1 (List.mem_toFinset.mp h'))
          have hUcard : U.card < (Finset.univ : Finset V).card := by
            simp only [U, Finset.card_insert_of_notMem hu₂, Finset.card_insert_of_notMem hu₃,
              List.toFinset_card_of_nodup hY.isPCPathList.nodup, Finset.card_univ]
            omega
          obtain ⟨v, hvU⟩ := Finset.sdiff_nonempty.mpr
            fun h ↦ (Finset.card_le_card h).not_gt hUcard
          have hv' : v ∉ U := (Finset.mem_sdiff.mp hvU).2
          obtain ⟨w₁', rest', u₂', u₃', hY', hlen'⟩ := lem_extend_nice_shovel hC hY hrest
            (fun h ↦ hv' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (List.mem_toFinset.mpr h))))
            (fun h ↦ hv' (by simp [U, h])) (fun h ↦ hv' (by simp [U, h]))
          exact ⟨w₁', rest', u₂', u₃', hY', by omega⟩
    exact hstep (Fintype.card V) h4le (le_refl _)

/-- Induced `Finset` form of `lem_spanning_nice_shovel`: every `S : Finset V` with `3 ≤ S.card`
contains a nice shovel spanning `S`. -/
theorem lem_spanning_nice_shovel_on_finset {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {S : Finset V} (hS : 3 ≤ S.card) :
    ∃ (w₁ : V) (rest : List V) (u₂ u₃ : V),
      NiceShovel C w₁ rest u₂ u₃ ∧ (w₁ :: rest).length + 2 = S.card ∧
      ∀ z : V, z ∈ S ↔ z ∈ w₁ :: rest ∨ z = u₂ ∨ z = u₃ := by
  classical
  let f : S ↪ V := Function.Embedding.subtype (· ∈ S)
  let C' : TopEdgeLabeling S K := TopEdgeLabeling.pullback C f
  have hC' : IsMonoTriangleFree C' := hC.pullback_hom ⟨f, by simp⟩ f.injective
  obtain ⟨w₁', rest', u₂', u₃', hY', hlen'⟩ :=
    lem_spanning_nice_shovel (by simpa [Fintype.card_coe] using hS) hC'
  have hY : NiceShovel C w₁'.1 (rest'.map Subtype.val) u₂'.1 u₃'.1 := hY'.map_embedding f
  have hlen : (w₁'.1 :: rest'.map Subtype.val).length + 2 = S.card := by
    simpa [Fintype.card_coe] using hlen'
  refine ⟨w₁'.1, rest'.map Subtype.val, u₂'.1, u₃'.1, hY, hlen, fun z ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
  · rcases hY'.mem_univ_of_length_add_two hlen' ⟨z, hz⟩ with h | h | h
    · rcases List.mem_cons.mp h with h1 | h1
      · exact .inl ((congrArg Subtype.val h1) ▸ List.mem_cons_self ..)
      · exact .inl (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h1, rfl⟩))
    · exact .inr (.inl (congrArg Subtype.val h))
    · exact .inr (.inr (congrArg Subtype.val h))
  · rintro (h | rfl | rfl)
    · rcases List.mem_cons.mp h with rfl | h
      · exact w₁'.2
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp h; exact x.2
    · exact u₂'.2
    · exact u₃'.2

end LemmaSpanningNiceShovel

section LemmaMergeTriangleShovel

variable {V K : Type*}

private theorem nodup_four {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ([a, b, c, d] : List V).Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

private theorem nodup_five {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : ([a, b, c, d, e] : List V).Nodup := by
  simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde]

private theorem isPCPathList_three_of_centerEdge {C : TopEdgeLabeling V K} {u₁ u₂ u₃ : V}
    (hS : IsCenterEdge C u₂ u₃ u₁) : IsPCPathList C [u₁, u₂, u₃] := by
  have hd := hS.distinct
  refine (isPCPathList_pair C hd.1).cons_top (by simp [hd.2.1.symm, hd.2.2.symm]) ?_
  intro _ _ _; exact (hS.top_ne_left _ _).symm

private theorem isPCPathList_four_of_ne {C : TopEdgeLabeling V K} {a b c d : V}
    (hnodup : ([a, b, c, d] : List V).Nodup)
    (h1 : ∀ (hab : a ≠ b) (hbc : b ≠ c), C.get a b hab ≠ C.get b c hbc)
    (h2 : ∀ (hbc : b ≠ c) (hcd : c ≠ d), C.get b c hbc ≠ C.get c d hcd) :
    IsPCPathList C [a, b, c, d] := by
  have hcd : c ≠ d := fun h ↦ by simp [h] at hnodup
  have ha : a ∉ [b, c, d] := (List.nodup_cons.mp hnodup).1
  have hb : b ∉ [c, d] := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
  exact ((isPCPathList_pair C hcd).cons_top hb fun _ _ _ ↦ h2 _ _).cons_top ha fun _ _ _ ↦ h1 _ _

private theorem isPCPathList_five_of_ne {C : TopEdgeLabeling V K} {a b c d e : V}
    (hnodup : ([a, b, c, d, e] : List V).Nodup)
    (h1 : ∀ (hab : a ≠ b) (hbc : b ≠ c), C.get a b hab ≠ C.get b c hbc)
    (h2 : ∀ (hbc : b ≠ c) (hcd : c ≠ d), C.get b c hbc ≠ C.get c d hcd)
    (h3 : ∀ (hcd : c ≠ d) (hde : d ≠ e), C.get c d hcd ≠ C.get d e hde) :
    IsPCPathList C [a, b, c, d, e] :=
  (isPCPathList_four_of_ne (List.nodup_cons.mp hnodup).2 h2 h3).cons_top
    (List.nodup_cons.mp hnodup).1 fun _ _ _ ↦ h1 _ _

private theorem or6_swap23 {A B C D : Prop} : (A ∨ C ∨ B ∨ D) ↔ (A ∨ B ∨ C ∨ D) :=
  or_congr_right or_left_comm

private theorem or5_s45 {A B C D E : Prop} : (A ∨ B ∨ C ∨ E ∨ D) ↔ (A ∨ B ∨ C ∨ D ∨ E) :=
  or_congr_right (or_congr_right (or_congr_right or_comm))

private theorem or5_s34 {A B C D E : Prop} : (A ∨ B ∨ D ∨ C ∨ E) ↔ (A ∨ B ∨ C ∨ D ∨ E) :=
  or_congr_right (or_congr_right or_left_comm)

private theorem or5_c234 {A B C D E : Prop} : (A ∨ C ∨ D ∨ B ∨ E) ↔ (A ∨ B ∨ C ∨ D ∨ E) :=
  ⟨fun h ↦ by rcases h with h | h | h | h | h <;> simp [h],
   fun h ↦ by rcases h with h | h | h | h | h <;> simp [h]⟩

private theorem mem5_of_iff {a b c d e a' b' c' d' e' : V} (z : V)
    (h : (z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e) ↔
      (z = a' ∨ z = b' ∨ z = c' ∨ z = d' ∨ z = e')) :
    z ∈ [a, b, c, d, e] ↔ z = a' ∨ z = b' ∨ z = c' ∨ z = d' ∨ z = e' := by
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using h

private theorem lem_merge_triangle_two_wlog {C : TopEdgeLabeling V K}
    (hC : IsMonoTriangleFree C) {u₁ u₂ u₃ y₁ y₂ : V} (hS : IsCenterEdge C u₂ u₃ u₁)
    (hy₁ : y₁ ≠ u₁ ∧ y₁ ≠ u₂ ∧ y₁ ≠ u₃) (hy₂ : y₂ ≠ u₁ ∧ y₂ ≠ u₂ ∧ y₂ ≠ u₃)
    (hy12 : y₁ ≠ y₂)
    (hy₁_ne : C.get u₃ y₁ hy₁.2.2.symm ≠ C.get u₂ u₃ hS.distinct.1) :
    ∃ P : List V, IsPCPathList C P ∧ P.head? = some u₁ ∧ P.length = 5 ∧
      (∀ z : V, z ∈ P ↔ z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z = y₁ ∨ z = y₂) ∧
      ∀ (h1 : 1 < P.length) (h01 : u₁ ≠ P[1]'h1) (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃),
        C.get u₁ (P[1]'h1) h01 = C.get u₁ u₂ hu₁₂ ∨
          C.get u₁ (P[1]'h1) h01 = C.get u₁ u₃ hu₁₃ := by
  have hd := hS.distinct
  have h12_23 : ∀ (a : u₁ ≠ u₂) (b : u₂ ≠ u₃), C.get u₁ u₂ a ≠ C.get u₂ u₃ b :=
    fun a b heq ↦ hS.top_ne_left b a heq.symm
  have h13_32 : ∀ (a : u₁ ≠ u₃) (b : u₃ ≠ u₂), C.get u₁ u₃ a ≠ C.get u₃ u₂ b :=
    fun a b heq ↦ hS.symm.top_ne_left b a heq.symm
  by_cases hc1 : C.get u₃ y₁ hy₁.2.2.symm ≠ C.get y₁ y₂ hy12
  · have hnd := nodup_five hd.2.1.symm hd.2.2.symm hy₁.1.symm hy₂.1.symm
      hd.1 hy₁.2.1.symm hy₂.2.1.symm hy₁.2.2.symm hy₂.2.2.symm hy12
    refine ⟨[u₁, u₂, u₃, y₁, y₂], isPCPathList_five_of_ne hnd h12_23
      (fun _ _ heq ↦ hy₁_ne heq.symm) (fun _ _ ↦ hc1), rfl, rfl,
      fun _ ↦ by simp, fun _ h01 hu₁₂ _ ↦ .inl (top_get_congr rfl rfl h01 hu₁₂)⟩
  · push Not at hc1
    have hu₃y₂_ne_y₁ : C.get u₃ y₂ hy₂.2.2.symm ≠ C.get u₃ y₁ hy₁.2.2.symm := fun heq ↦
      top_tri_ne_of_eq hC hy₁.2.2 hy12 hy₂.2.2.symm ((top_get_symm C hy₁.2.2).trans hc1)
        (heq.trans (top_get_symm C hy₁.2.2.symm))
    by_cases hc2 : C.get u₃ y₂ hy₂.2.2.symm ≠ C.get u₂ u₃ hd.1
    · have hnd := nodup_five hd.2.1.symm hd.2.2.symm hy₂.1.symm hy₁.1.symm
        hd.1 hy₂.2.1.symm hy₁.2.1.symm hy₂.2.2.symm hy₁.2.2.symm hy12.symm
      refine ⟨[u₁, u₂, u₃, y₂, y₁], isPCPathList_five_of_ne hnd h12_23
        (fun _ _ heq ↦ hc2 heq.symm)
        (fun _ _ heq ↦ hu₃y₂_ne_y₁ (heq.trans ((top_get_symm C hy12.symm).trans hc1.symm))),
        rfl, rfl, fun z ↦ mem5_of_iff z or5_s45,
        fun _ h01 hu₁₂ _ ↦ .inl (top_get_congr rfl rfl h01 hu₁₂)⟩
    · push Not at hc2
      have hu₂y₂_ne_23 : C.get u₂ y₂ hy₂.2.1.symm ≠ C.get u₂ u₃ hd.1 := fun heq ↦
        top_tri_ne_of_eq hC hd.1.symm hy₂.2.2.symm hy₂.2.1.symm
          ((top_get_symm C hd.1.symm).trans hc2.symm) (heq.trans (top_get_symm C hd.1))
      by_cases hc3 : C.get u₂ y₂ hy₂.2.1.symm ≠ C.get y₂ y₁ hy12.symm
      · have hnd := nodup_five hd.2.2.symm hd.2.1.symm hy₂.1.symm hy₁.1.symm
          hd.1.symm hy₂.2.2.symm hy₁.2.2.symm hy₂.2.1.symm hy₁.2.1.symm hy12.symm
        refine ⟨[u₁, u₃, u₂, y₂, y₁], isPCPathList_five_of_ne hnd h13_32
          (fun _ _ heq ↦ hu₂y₂_ne_23 (heq.symm.trans (top_get_symm C _))) (fun _ _ ↦ hc3),
          rfl, rfl, fun z ↦ mem5_of_iff z (or6_swap23.trans or5_s45),
          fun _ h01 _ hu₁₃ ↦ .inr (top_get_congr rfl rfl h01 hu₁₃)⟩
      · push Not at hc3
        have hu₂y₁_ne_b : C.get u₂ y₁ hy₁.2.1.symm ≠ C.get u₃ y₁ hy₁.2.2.symm := fun heq ↦
          top_tri_ne_of_eq hC hy₂.2.1 hy12.symm hy₁.2.1.symm
            ((top_get_symm C hy₂.2.1).trans hc3)
            (heq.trans (hc1.trans ((top_get_symm C hy12).trans
              (hc3.symm.trans (top_get_symm C hy₂.2.1.symm)))))
        by_cases hc4 : C.get u₁ u₂ hd.2.1.symm ≠ C.get u₂ y₁ hy₁.2.1.symm
        · have hnd := nodup_five hd.2.1.symm hy₁.1.symm hd.2.2.symm hy₂.1.symm
            hy₁.2.1.symm hd.1 hy₂.2.1.symm hy₁.2.2 hy12 hy₂.2.2.symm
          refine ⟨[u₁, u₂, y₁, u₃, y₂], isPCPathList_five_of_ne hnd (fun _ _ ↦ hc4)
            (fun _ _ heq ↦ hu₂y₁_ne_b (heq.trans (top_get_symm C _)))
            (fun _ _ heq ↦ hy₁_ne ((top_get_symm C hy₁.2.2.symm).trans (heq.trans hc2))),
            rfl, rfl, fun z ↦ mem5_of_iff z or5_s34,
            fun _ h01 hu₁₂ _ ↦ .inl (top_get_congr rfl rfl h01 hu₁₂)⟩
        · push Not at hc4
          by_cases hc5 : C.get u₁ u₃ hd.2.2.symm ≠ C.get u₃ y₁ hy₁.2.2.symm
          · have hnd := nodup_five hd.2.2.symm hy₁.1.symm hd.2.1.symm hy₂.1.symm
              hy₁.2.2.symm hd.1.symm hy₂.2.2.symm hy₁.2.1 hy12 hy₂.2.1.symm
            refine ⟨[u₁, u₃, y₁, u₂, y₂], isPCPathList_five_of_ne hnd (fun _ _ ↦ hc5)
              (fun _ _ heq ↦ hu₂y₁_ne_b ((top_get_symm C _).trans heq.symm))
              (fun _ _ heq ↦ hu₂y₁_ne_b ((top_get_symm C _).trans
                (heq.trans (hc3.trans ((top_get_symm C _).trans hc1.symm))))), rfl, rfl,
              fun z ↦ mem5_of_iff z or5_c234,
              fun _ h01 _ hu₁₃ ↦ .inr (top_get_congr rfl rfl h01 hu₁₃)⟩
          · have hc32_2y1 : C.get u₃ u₂ hd.1.symm ≠ C.get u₂ y₁ hy₁.2.1.symm := fun heq ↦
              h12_23 hd.2.1.symm hd.1 (hc4.trans (heq.symm.trans (top_get_symm C hd.1.symm)))
            have hnd := nodup_five hd.2.2.symm hd.2.1.symm hy₁.1.symm hy₂.1.symm
              hd.1.symm hy₁.2.2.symm hy₂.2.2.symm hy₁.2.1.symm hy₂.2.1.symm hy12
            refine ⟨[u₁, u₃, u₂, y₁, y₂], isPCPathList_five_of_ne hnd h13_32 (fun _ _ ↦ hc32_2y1)
              (fun _ _ heq ↦ hu₂y₁_ne_b (heq.trans hc1.symm)), rfl, rfl,
              fun z ↦ mem5_of_iff z or6_swap23,
              fun _ h01 _ hu₁₃ ↦ .inr (top_get_congr rfl rfl h01 hu₁₃)⟩

/-- **Lemma 4, Part 1** (`\label{Lem:S AND Y}` for `|Y| ≤ 2`): given a triangle `{u₁, u₂, u₃}`
with center edge `u₂ u₃` and a disjoint vertex set `Y` of cardinality at most `2`, there exists a
PC path starting at `u₁`, covering `{u₁, u₂, u₃} ∪ Y`, whose first edge color lies in
`{col(u₁ u₂), col(u₁ u₃)}`. -/
theorem lem_merge_triangle_set_le_two {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {u₁ u₂ u₃ : V} (hS : IsCenterEdge C u₂ u₃ u₁) {Y : Finset V}
    (hdisj : u₁ ∉ Y ∧ u₂ ∉ Y ∧ u₃ ∉ Y) (hY : Y.card ≤ 2) :
    ∃ P : List V, IsPCPathList C P ∧ P.head? = some u₁ ∧ P.length = 3 + Y.card ∧
      (∀ z : V, z ∈ P ↔ z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z ∈ Y) ∧
      ∀ (h1 : 1 < P.length) (h01 : u₁ ≠ P[1]'h1) (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃),
        C.get u₁ (P[1]'h1) h01 = C.get u₁ u₂ hu₁₂ ∨
          C.get u₁ (P[1]'h1) h01 = C.get u₁ u₃ hu₁₃ := by
  classical
  have hd := hS.distinct
  rcases Nat.lt_trichotomy Y.card 1 with h0 | h1 | h2
  · have hcard0 : Y.card = 0 := by omega
    rw [Finset.card_eq_zero] at hcard0; subst hcard0
    exact ⟨[u₁, u₂, u₃], isPCPathList_three_of_centerEdge hS, rfl, rfl,
      fun z ↦ by simp, fun _ _ _ _ ↦ .inl rfl⟩
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1
    have hy : y ≠ u₁ ∧ y ≠ u₂ ∧ y ≠ u₃ :=
      ⟨fun h ↦ hdisj.1 (by simp [h]), fun h ↦ hdisj.2.1 (by simp [h]),
        fun h ↦ hdisj.2.2 (by simp [h])⟩
    by_cases hc : C.get u₃ y hy.2.2.symm ≠ C.get u₂ u₃ hd.1
    · have hnd := nodup_four hd.2.1.symm hd.2.2.symm hy.1.symm hd.1 hy.2.1.symm hy.2.2.symm
      refine ⟨[u₁, u₂, u₃, y], isPCPathList_four_of_ne hnd
          (fun a b heq ↦ hS.top_ne_left b a heq.symm) (fun a b heq ↦ hc heq.symm),
        rfl, rfl, fun z ↦ by simp, fun _ _ _ _ ↦ .inl rfl⟩
    · push Not at hc
      have hc2 : C.get u₂ y hy.2.1.symm ≠ C.get u₃ u₂ hd.1.symm :=
        top_tri_ne_of_eq hC hd.1.symm hy.2.2.symm hy.2.1.symm
          ((top_get_symm C hd.1.symm).trans hc.symm)
      have hnd := nodup_four hd.2.2.symm hd.2.1.symm hy.1.symm hd.1.symm hy.2.2.symm hy.2.1.symm
      refine ⟨[u₁, u₃, u₂, y], isPCPathList_four_of_ne hnd
          (fun a b heq ↦ hS.symm.top_ne_left b a heq.symm) (fun a b heq ↦ hc2 heq.symm),
        rfl, rfl, fun _ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_singleton]
          exact or6_swap23,
        fun _ _ _ _ ↦ .inr rfl⟩
  · have hcard2 : Y.card = 2 := by omega
    obtain ⟨y₁, y₂, hy12, rfl⟩ := Finset.card_eq_two.mp hcard2
    have hy₁ : y₁ ≠ u₁ ∧ y₁ ≠ u₂ ∧ y₁ ≠ u₃ :=
      ⟨fun h ↦ hdisj.1 (by simp [h]), fun h ↦ hdisj.2.1 (by simp [h]),
        fun h ↦ hdisj.2.2 (by simp [h])⟩
    have hy₂ : y₂ ≠ u₁ ∧ y₂ ≠ u₂ ∧ y₂ ≠ u₃ :=
      ⟨fun h ↦ hdisj.1 (by simp [h]), fun h ↦ hdisj.2.1 (by simp [h]),
        fun h ↦ hdisj.2.2 (by simp [h])⟩
    by_cases hc : C.get u₃ y₁ hy₁.2.2.symm ≠ C.get u₂ u₃ hd.1
    · obtain ⟨P, hP, hhead, hlen, hmem, hcol⟩ :=
        lem_merge_triangle_two_wlog hC hS hy₁ hy₂ hy12 hc
      exact ⟨P, hP, hhead, by simpa [Finset.card_pair hy12] using hlen,
        fun z ↦ by simpa [Finset.mem_insert, Finset.mem_singleton] using hmem z, hcol⟩
    · push Not at hc
      have hc2 : C.get u₂ y₁ hy₁.2.1.symm ≠ C.get u₃ u₂ hd.1.symm :=
        top_tri_ne_of_eq hC hd.1.symm hy₁.2.2.symm hy₁.2.1.symm
          ((top_get_symm C hd.1.symm).trans hc.symm)
      obtain ⟨P, hP, hhead, hlen, hmem, hcol⟩ :=
        lem_merge_triangle_two_wlog hC hS.symm ⟨hy₁.1, hy₁.2.2, hy₁.2.1⟩
          ⟨hy₂.1, hy₂.2.2, hy₂.2.1⟩ hy12 hc2
      exact ⟨P, hP, hhead, by simpa [Finset.card_pair hy12] using hlen,
        fun z ↦ by rw [hmem, Finset.mem_insert, Finset.mem_singleton]; exact or6_swap23,
        fun h1 h01 hu₁₂ hu₁₃ ↦ (hcol h1 h01 hu₁₃ hu₁₂).symm⟩

private theorem isPCPathList_prepend_five_shovel {C : TopEdgeLabeling V K}
    {v₁ : V} {rest : List V} {v₂ v₃ a₁ a₂ a₃ a₄ a₅ : V}
    (hY : NiceShovel C v₁ rest v₂ v₃) (ha₅ : a₅ = v₂ ∨ a₅ = v₃)
    (hnd : ([a₁, a₂, a₃, a₄, a₅] : List V).Nodup)
    (ha₁ : a₁ ∉ v₁ :: rest) (ha₂ : a₂ ∉ v₁ :: rest) (ha₃ : a₃ ∉ v₁ :: rest)
    (ha₄ : a₄ ∉ v₁ :: rest) (ha₅_mem : a₅ ∉ v₁ :: rest)
    (h1 : ∀ (h12 : a₁ ≠ a₂) (h23 : a₂ ≠ a₃), C.get a₁ a₂ h12 ≠ C.get a₂ a₃ h23)
    (h2 : ∀ (h23 : a₂ ≠ a₃) (h34 : a₃ ≠ a₄), C.get a₂ a₃ h23 ≠ C.get a₃ a₄ h34)
    (h3 : ∀ (h34 : a₃ ≠ a₄) (h45 : a₄ ≠ a₅), C.get a₃ a₄ h34 ≠ C.get a₄ a₅ h45)
    (h4 : ∀ (h45 : a₄ ≠ a₅) (h5v : a₅ ≠ v₁), C.get a₄ a₅ h45 ≠ C.get a₅ v₁ h5v) :
    IsPCPathList C (a₁ :: a₂ :: a₃ :: a₄ :: a₅ :: v₁ :: rest) := by
  have p5 : IsPCPathList C (a₅ :: v₁ :: rest) := by
    refine hY.isPCPathList.cons_of_get ha₅_mem fun w ws hws ha₅v hv₁w ↦ ?_
    subst hws
    rcases ha₅ with rfl | rfl
    · exact fun heq ↦ hY.first_ne_left hv₁w ha₅v.symm (heq.symm.trans (top_get_symm C ha₅v))
    · exact fun heq ↦ hY.first_ne_right hv₁w ha₅v.symm (heq.symm.trans (top_get_symm C ha₅v))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true] at hnd
  obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ := hnd
  have p4 := p5.cons_top (by simp [h45, ha₄]) fun _ _ _ ↦ h4 _ _
  have p3 := p4.cons_top (by simp [h34, h35, ha₃]) fun _ _ _ ↦ h3 _ _
  have p2 := p3.cons_top (by simp [h23, h24, h25, ha₂]) fun _ _ _ ↦ h2 _ _
  exact p2.cons_top (by simp [h12, h13, h14, h15, ha₁]) fun _ _ _ ↦ h1 _ _

private theorem mem_six_rest_iff (a b c d e f : V) (R : List V) (z : V) :
    z ∈ a :: b :: c :: d :: e :: f :: R ↔
      ((z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = f) ∨ z ∈ R) := by
  simp only [List.mem_cons]
  exact ⟨fun h ↦ by rcases h with h | h | h | h | h | h | h <;> simp [h],
         fun h ↦ by rcases h with (h | h | h | h | h | h) | h <;> simp [h]⟩

private theorem mem_shovel_rhs {A B C D E F R : Prop} :
    ((A ∨ B ∨ C ∨ D ∨ E ∨ F) ∨ R) ↔ (A ∨ B ∨ C ∨ (D ∨ R) ∨ E ∨ F) :=
  ⟨fun h ↦ by rcases h with (h | h | h | h | h | h) | h <;> simp [h],
   fun h ↦ by rcases h with h | h | h | (h | h) | h | h <;> simp [h]⟩

private theorem mem_shovel_of_perm {a b c d e f u₁ u₂ u₃ v₁ v₂ v₃ : V} {R : List V} {z : V}
    (h : (z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = f) ↔
      (z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z = v₁ ∨ z = v₂ ∨ z = v₃)) :
    z ∈ a :: b :: c :: d :: e :: f :: R ↔
      z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z ∈ v₁ :: R ∨ z = v₂ ∨ z = v₃ := by
  rw [mem_six_rest_iff, List.mem_cons]; exact (or_congr_left h).trans mem_shovel_rhs

private theorem or6_s456 {A B C D E F : Prop} :
    (A ∨ B ∨ C ∨ E ∨ F ∨ D) ↔ (A ∨ B ∨ C ∨ D ∨ E ∨ F) :=
  ⟨fun h ↦ by rcases h with h | h | h | h | h | h <;> simp [h],
   fun h ↦ by rcases h with h | h | h | h | h | h <;> simp [h]⟩

private theorem or6_b1 {A B C D E F : Prop} :
    (A ∨ B ∨ F ∨ C ∨ E ∨ D) ↔ (A ∨ B ∨ C ∨ D ∨ E ∨ F) :=
  ⟨fun h ↦ by rcases h with h | h | h | h | h | h <;> simp [h],
   fun h ↦ by rcases h with h | h | h | h | h | h <;> simp [h]⟩

private theorem or6_b2 {A B C D E F : Prop} :
    (A ∨ B ∨ E ∨ C ∨ F ∨ D) ↔ (A ∨ B ∨ C ∨ D ∨ E ∨ F) :=
  ⟨fun h ↦ by rcases h with h | h | h | h | h | h <;> simp [h],
   fun h ↦ by rcases h with h | h | h | h | h | h <;> simp [h]⟩

private theorem or6_swap56 {A B C D E F : Prop} :
    (A ∨ B ∨ C ∨ D ∨ F ∨ E) ↔ (A ∨ B ∨ C ∨ D ∨ E ∨ F) :=
  or_congr_right (or_congr_right (or_congr_right (or_congr_right or_comm)))

private theorem lem_merge_shovel_cross_distinct {C : TopEdgeLabeling V K}
    {u₁ u₂ u₃ v₁ v₂ v₃ : V} {rest : List V}
    (hS : IsCenterEdge C u₂ u₃ u₁) (hY : NiceShovel C v₁ rest v₂ v₃)
    (hdisj : ∀ z, z = u₁ ∨ z = u₂ ∨ z = u₃ → z ∉ v₁ :: rest ∧ z ≠ v₂ ∧ z ≠ v₃)
    (hcross1 : ∀ (h32 : u₃ ≠ v₂) (h23 : u₂ ≠ u₃), C.get u₃ v₂ h32 ≠ C.get u₂ u₃ h23)
    (hcross2 : ∀ (h32 : u₃ ≠ v₂) (hv23 : v₂ ≠ v₃), C.get u₃ v₂ h32 ≠ C.get v₂ v₃ hv23) :
    ∃ P : List V, IsPCPathList C P ∧ P.head? = some u₁ ∧
      P.length = 3 + (v₁ :: rest).length + 2 ∧
      (∀ z : V, z ∈ P ↔
        z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z ∈ v₁ :: rest ∨ z = v₂ ∨ z = v₃) ∧
      ∀ (h1 : 1 < P.length) (h01 : u₁ ≠ P[1]'h1) (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃),
        C.get u₁ (P[1]'h1) h01 = C.get u₁ u₂ hu₁₂ ∨
          C.get u₁ (P[1]'h1) h01 = C.get u₁ u₃ hu₁₃ := by
  have hdS := hS.distinct; have hdY := hY.distinct
  have hu1 := hdisj u₁ (.inl rfl); have hu2 := hdisj u₂ (.inr (.inl rfl))
  have hu3 := hdisj u₃ (.inr (.inr rfl))
  have hnd := nodup_five hdS.2.1.symm hdS.2.2.symm hu1.2.1 hu1.2.2
    hdS.1 hu2.2.1 hu2.2.2 hu3.2.1 hu3.2.2 hdY.1
  have hP := isPCPathList_prepend_five_shovel hY (.inr rfl) hnd
    hu1.1 hu2.1 hu3.1 hdY.2.1 hdY.2.2.1
    (fun _ _ heq ↦ hS.top_ne_left _ _ heq.symm)
    (fun _ _ heq ↦ hcross1 _ _ heq.symm) (fun _ _ ↦ hcross2 _ _)
    (fun _ _ heq ↦ hY.centerEdge.top_ne_right _ _ (heq.trans (top_get_symm C _)))
  exact ⟨u₁ :: u₂ :: u₃ :: v₂ :: v₃ :: v₁ :: rest, hP, rfl, by simp; omega,
    fun _ ↦ mem_shovel_of_perm or6_s456, fun _ _ _ _ ↦ .inl rfl⟩

private theorem lem_merge_shovel_bicolor_aux {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {u₁ u₂ u₃ v₁ v₂ v₃ : V} {rest : List V}
    (hS : IsCenterEdge C u₂ u₃ u₁) (hY : NiceShovel C v₁ rest v₂ v₃)
    (hdisj : ∀ z, z = u₁ ∨ z = u₂ ∨ z = u₃ → z ∉ v₁ :: rest ∧ z ≠ v₂ ∧ z ≠ v₃)
    (hc12 : C.get u₂ u₃ hS.distinct.1 ≠ C.get v₂ v₃ hY.distinct.1)
    (h22 : C.get u₂ v₂ (hdisj u₂ (.inr (.inl rfl))).2.1 = C.get u₂ u₃ hS.distinct.1)
    (h32 : C.get u₃ v₂ (hdisj u₃ (.inr (.inr rfl))).2.1 = C.get v₂ v₃ hY.distinct.1)
    (h33 : C.get u₃ v₃ (hdisj u₃ (.inr (.inr rfl))).2.2 = C.get u₂ u₃ hS.distinct.1)
    (h23 : C.get u₂ v₃ (hdisj u₂ (.inr (.inl rfl))).2.2 = C.get v₂ v₃ hY.distinct.1) :
    ∃ P : List V, IsPCPathList C P ∧ P.head? = some u₁ ∧
      P.length = 3 + (v₁ :: rest).length + 2 ∧
      (∀ z : V, z ∈ P ↔
        z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z ∈ v₁ :: rest ∨ z = v₂ ∨ z = v₃) ∧
      ∀ (h1 : 1 < P.length) (h01 : u₁ ≠ P[1]'h1) (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃),
        C.get u₁ (P[1]'h1) h01 = C.get u₁ u₂ hu₁₂ ∨
          C.get u₁ (P[1]'h1) h01 = C.get u₁ u₃ hu₁₃ := by
  have hdS := hS.distinct; have hdY := hY.distinct
  have hu1 := hdisj u₁ (.inl rfl); have hu2 := hdisj u₂ (.inr (.inl rfl))
  have hu3 := hdisj u₃ (.inr (.inr rfl))
  by_cases hc_u12 : C.get u₁ u₂ hdS.2.1.symm ≠ C.get v₂ v₃ hdY.1
  · have hnd := nodup_five hdS.2.1.symm hu1.2.2 hdS.2.2.symm hu1.2.1
      hu2.2.2 hdS.1 hu2.2.1 hu3.2.2.symm hdY.1.symm hu3.2.1
    have hP := isPCPathList_prepend_five_shovel hY (.inl rfl) hnd
      hu1.1 hu2.1 hdY.2.2.1 hu3.1 hdY.2.1
      (fun _ _ heq ↦ hc_u12 (heq.trans h23))
      (fun _ _ heq ↦ hc12.symm ((h23.symm.trans heq).trans ((top_get_symm C _).trans h33)))
      (fun _ _ heq ↦ hc12 (((h33.symm.trans (top_get_symm C _)).trans heq).trans h32))
      (fun _ _ heq ↦ hY.centerEdge.top_ne_left _ _
        (h32.symm.trans (heq.trans (top_get_symm C _))))
    exact ⟨u₁ :: u₂ :: v₃ :: u₃ :: v₂ :: v₁ :: rest, hP, rfl, by simp; omega,
      fun _ ↦ mem_shovel_of_perm or6_b1, fun _ _ _ _ ↦ .inl rfl⟩
  · by_cases hc_v13 : C.get v₁ v₃ hdY.2.2.2.2.symm ≠ C.get u₂ u₃ hdS.1
    · have hnd := nodup_five hdS.2.1.symm hu1.2.1 hdS.2.2.symm hu1.2.2
        hu2.2.1 hdS.1 hu2.2.2 hu3.2.1.symm hdY.1 hu3.2.2
      have hP := isPCPathList_prepend_five_shovel hY (.inr rfl) hnd
        hu1.1 hu2.1 hdY.2.1 hu3.1 hdY.2.2.1
        (fun _ _ heq ↦ hS.top_ne_left _ _ (heq.trans h22).symm)
        (fun _ _ heq ↦ hc12 ((h22.symm.trans heq).trans ((top_get_symm C _).trans h32)))
        (fun _ _ heq ↦ hc12.symm (((h32.symm.trans (top_get_symm C _)).trans heq).trans h33))
        (fun _ _ heq ↦ hc_v13 ((top_get_symm C _).trans (heq.symm.trans h33)))
      exact ⟨u₁ :: u₂ :: v₂ :: u₃ :: v₃ :: v₁ :: rest, hP, rfl, by simp; omega,
        fun _ ↦ mem_shovel_of_perm or6_b2, fun _ _ _ _ ↦ .inl rfl⟩
    · push Not at hc_v13
      let P₁ := v₃ :: v₁ :: rest
      have hP₁ : IsPCPathList C P₁ := by
        refine hY.isPCPathList.cons_top hdY.2.2.1 fun hlen hv₃ h01 heq ↦ ?_
        cases rest with
        | nil => simp at hlen
        | cons w₂ rest' =>
          exact hY.first_ne_right h01 hv₃.symm (heq.symm.trans (top_get_symm C hv₃))
      have hP₁_len : 2 ≤ P₁.length := by simp [P₁]
      have hu₃P₁ : u₃ ∉ P₁ := by simp [P₁, hu3.2.2, hu3.1]
      have hcol_0 : C.get u₃ (P₁[0]'(by omega)) (fun h ↦ hu₃P₁ (h ▸ List.getElem_mem _)) =
          C.get (P₁[0]'(by omega)) (P₁[1]'(by omega)) (hP₁.adj_getElem (i := 0) (by omega)) :=
        h33.trans (hc_v13.symm.trans (top_get_symm C hdY.2.2.2.2.symm))
      obtain ⟨Q, hQ, hQlen, hQhead, -, hQmem, hQ01⟩ := lem_pcp_at_zero hC hP₁ hP₁_len hu₃P₁ hcol_0
      have hQlen' : Q.length = (v₁ :: rest).length + 2 := by simpa [P₁] using hQlen
      have hQ2 : 2 ≤ Q.length := by omega
      have hQ0 : Q[0]'(by omega) = v₃ := hQ.getElem_zero_eq_of_head? (hQhead.trans rfl)
      have hv3q1 : v₃ ≠ Q[1]'(by omega) := by rw [← hQ0]; exact hQ.adj_getElem (i := 0) (by omega)
      have hx12_col : C.get v₃ (Q[1]'(by omega)) hv3q1 = C.get u₂ u₃ hdS.1 := by
        have h := hQ01 hQ2 (hQ.adj_getElem (i := 0) (by omega)) hdY.2.2.2.2
        exact (top_get_congr hQ0.symm rfl _ _).trans
          (h.trans ((top_get_symm C hdY.2.2.2.2).trans hc_v13))
      have hmem_Q : ∀ z, z ∈ Q ↔ z = u₃ ∨ z = v₃ ∨ z ∈ v₁ :: rest := fun z ↦ by
        simpa [P₁, or_assoc] using hQmem z
      have hv₂_not : v₂ ∉ Q := fun h ↦
        ((hmem_Q v₂).mp h).elim (fun h' ↦ hu3.2.1 h'.symm) fun h' ↦ h'.elim hdY.1 hdY.2.1
      have h_2Q : IsPCPathList C (v₂ :: Q) := by
        refine hQ.cons_top hv₂_not fun _ _ _ heq ↦ ?_
        have hv₂q0 : v₂ ≠ Q[0]'(by omega) := fun h ↦ hdY.1 (h.trans hQ0)
        have e1 := top_get_congr (C := C) rfl hQ0 hv₂q0 hdY.1
        have e2 := top_get_congr (C := C) hQ0 rfl (hQ.adj_getElem (i := 0) (by omega)) hv3q1
        exact hc12 (hx12_col.symm.trans (e2.symm.trans (heq.symm.trans e1)))
      have hu₂_not : u₂ ∉ v₂ :: Q := fun h ↦ (List.mem_cons.mp h).elim hu2.2.1 fun h' ↦
        ((hmem_Q u₂).mp h').elim hdS.1 (fun h'' ↦ h''.elim hu2.2.2 hu2.1)
      have h_u2Q : IsPCPathList C (u₂ :: v₂ :: Q) :=
        h_2Q.cons_top hu₂_not fun _ _ _ heq ↦
          hc12 (h22.symm.trans (heq.trans (top_get_congr rfl hQ0 _ hdY.1)))
      have hu₁_not : u₁ ∉ u₂ :: v₂ :: Q := fun h ↦ (List.mem_cons.mp h).elim hdS.2.1.symm
        fun h' ↦ (List.mem_cons.mp h').elim hu1.2.1 fun h'' ↦
          ((hmem_Q u₁).mp h'').elim hdS.2.2.symm (fun h3 ↦ h3.elim hu1.2.2 hu1.1)
      have h_full : IsPCPathList C (u₁ :: u₂ :: v₂ :: Q) :=
        h_u2Q.cons_top hu₁_not fun _ _ _ heq ↦
          hS.top_ne_left hdS.1 hdS.2.1.symm (heq.trans h22).symm
      refine ⟨u₁ :: u₂ :: v₂ :: Q, h_full, rfl, by simp [hQlen']; omega,
        fun z ↦ ?_, fun _ _ _ _ ↦ .inl rfl⟩
      rw [List.mem_cons, List.mem_cons, List.mem_cons, hmem_Q z]; exact or6_b2

/-- **Lemma 4, Part 2** (`\label{Lem:S AND Y}` for a nice shovel `Y`): given a triangle
`{u₁, u₂, u₃}` with center edge `u₂ u₃` and a vertex-disjoint nice shovel
`NiceShovel C v₁ rest v₂ v₃`, there exists a PC path starting at `u₁`, covering
`{u₁, u₂, u₃} ∪ V(Y)`, whose first edge color lies in `{col(u₁ u₂), col(u₁ u₃)}`. -/
theorem lem_merge_triangle_nice_shovel {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {u₁ u₂ u₃ v₁ v₂ v₃ : V} {rest : List V}
    (hS : IsCenterEdge C u₂ u₃ u₁) (hY : NiceShovel C v₁ rest v₂ v₃)
    (hdisj : ∀ z, z = u₁ ∨ z = u₂ ∨ z = u₃ → z ∉ v₁ :: rest ∧ z ≠ v₂ ∧ z ≠ v₃) :
    ∃ P : List V, IsPCPathList C P ∧ P.head? = some u₁ ∧
      P.length = 3 + (v₁ :: rest).length + 2 ∧
      (∀ z : V, z ∈ P ↔
        z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z ∈ v₁ :: rest ∨ z = v₂ ∨ z = v₃) ∧
      ∀ (h1 : 1 < P.length) (h01 : u₁ ≠ P[1]'h1) (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃),
        C.get u₁ (P[1]'h1) h01 = C.get u₁ u₂ hu₁₂ ∨
          C.get u₁ (P[1]'h1) h01 = C.get u₁ u₃ hu₁₃ := by
  have hdS := hS.distinct; have hdY := hY.distinct
  have hu2 := hdisj u₂ (.inr (.inl rfl)); have hu3 := hdisj u₃ (.inr (.inr rfl))
  by_cases h_32 : C.get u₃ v₂ hu3.2.1 ≠ C.get u₂ u₃ hdS.1 ∧
      C.get u₃ v₂ hu3.2.1 ≠ C.get v₂ v₃ hdY.1
  · exact lem_merge_shovel_cross_distinct hS hY hdisj (fun _ _ ↦ h_32.1) (fun _ _ ↦ h_32.2)
  · by_cases h_22 : C.get u₂ v₂ hu2.2.1 ≠ C.get u₃ u₂ hdS.1.symm ∧
        C.get u₂ v₂ hu2.2.1 ≠ C.get v₂ v₃ hdY.1
    · obtain ⟨P, hP, hhead, hlen, hmem, hcol⟩ :=
        lem_merge_shovel_cross_distinct hS.symm hY
          (fun z hz ↦ hdisj z (by rcases hz with rfl | rfl | rfl <;> simp))
          (fun _ _ ↦ h_22.1) (fun _ _ ↦ h_22.2)
      exact ⟨P, hP, hhead, hlen, fun z ↦ (hmem z).trans or6_swap23,
        fun h1 h01 hu₁₂ hu₁₃ ↦ (hcol h1 h01 hu₁₃ hu₁₂).symm⟩
    · by_cases h_33 : C.get u₃ v₃ hu3.2.2 ≠ C.get u₂ u₃ hdS.1 ∧
          C.get u₃ v₃ hu3.2.2 ≠ C.get v₃ v₂ hdY.1.symm
      · obtain ⟨P, hP, hhead, hlen, hmem, hcol⟩ :=
          lem_merge_shovel_cross_distinct hS hY.symm
            (fun z hz ↦ by have h := hdisj z hz; exact ⟨h.1, h.2.2, h.2.1⟩)
            (fun _ _ ↦ h_33.1) (fun _ _ ↦ h_33.2)
        exact ⟨P, hP, hhead, hlen, fun z ↦ (hmem z).trans or6_swap56, hcol⟩
      · by_cases h_23 : C.get u₂ v₃ hu2.2.2 ≠ C.get u₃ u₂ hdS.1.symm ∧
            C.get u₂ v₃ hu2.2.2 ≠ C.get v₃ v₂ hdY.1.symm
        · obtain ⟨P, hP, hhead, hlen, hmem, hcol⟩ :=
            lem_merge_shovel_cross_distinct hS.symm hY.symm
              (fun z hz ↦ by
                have h := hdisj z (by rcases hz with rfl | rfl | rfl <;> simp)
                exact ⟨h.1, h.2.2, h.2.1⟩)
              (fun _ _ ↦ h_23.1) (fun _ _ ↦ h_23.2)
          exact ⟨P, hP, hhead, hlen, fun z ↦ (hmem z).trans (or6_swap23.trans or6_swap56),
            fun h1 h01 hu₁₂ hu₁₃ ↦ (hcol h1 h01 hu₁₃ hu₁₂).symm⟩
        · have hm32 : C.get u₃ v₂ hu3.2.1 = C.get u₂ u₃ hdS.1 ∨
              C.get u₃ v₂ hu3.2.1 = C.get v₂ v₃ hdY.1 :=
            by_contra fun h ↦ h_32 ⟨fun e ↦ h (.inl e), fun e ↦ h (.inr e)⟩
          have hm22 : C.get u₂ v₂ hu2.2.1 = C.get u₂ u₃ hdS.1 ∨
              C.get u₂ v₂ hu2.2.1 = C.get v₂ v₃ hdY.1 :=
            by_contra fun h ↦
              h_22 ⟨fun e ↦ h (.inl (e.trans (top_get_symm C _))), fun e ↦ h (.inr e)⟩
          have hm33 : C.get u₃ v₃ hu3.2.2 = C.get u₂ u₃ hdS.1 ∨
              C.get u₃ v₃ hu3.2.2 = C.get v₂ v₃ hdY.1 :=
            by_contra fun h ↦
              h_33 ⟨fun e ↦ h (.inl e), fun e ↦ h (.inr (e.trans (top_get_symm C _)))⟩
          have hm23 : C.get u₂ v₃ hu2.2.2 = C.get u₂ u₃ hdS.1 ∨
              C.get u₂ v₃ hu2.2.2 = C.get v₂ v₃ hdY.1 :=
            by_contra fun h ↦ h_23
              ⟨fun e ↦ h (.inl (e.trans (top_get_symm C _))),
               fun e ↦ h (.inr (e.trans (top_get_symm C _)))⟩
          have hc12 : C.get u₂ u₃ hdS.1 ≠ C.get v₂ v₃ hdY.1 := fun heq ↦
            top_tri_contrad hC hdS.1 hu3.2.1 hu2.2.1.symm rfl
              (hm32.elim id (·.trans heq.symm))
              ((top_get_symm C _).trans (hm22.elim id (·.trans heq.symm)))
          rcases hm22 with h22 | h22
          · have h32 : C.get u₃ v₂ hu3.2.1 = C.get v₂ v₃ hdY.1 :=
              hm32.resolve_left fun h ↦
                top_tri_contrad hC hdS.1 hu3.2.1 hu2.2.1.symm rfl h ((top_get_symm C _).trans h22)
            have h33 : C.get u₃ v₃ hu3.2.2 = C.get u₂ u₃ hdS.1 :=
              hm33.resolve_right fun h ↦
                top_tri_contrad hC hdY.1 hu3.2.2.symm hu3.2.1 rfl ((top_get_symm C _).trans h) h32
            have h23 : C.get u₂ v₃ hu2.2.2 = C.get v₂ v₃ hdY.1 :=
              hm23.resolve_left fun h ↦
                top_tri_contrad hC hdS.1 hu3.2.2 hu2.2.2.symm rfl h33 ((top_get_symm C _).trans h)
            exact lem_merge_shovel_bicolor_aux hC hS hY hdisj hc12 h22 h32 h33 h23
          · have h23' : C.get u₂ v₃ hu2.2.2 = C.get u₂ u₃ hdS.1 :=
              hm23.resolve_right fun h ↦
                top_tri_contrad hC hu2.2.1 hdY.1 hu2.2.2.symm h22 rfl ((top_get_symm C _).trans h)
            have h33' : C.get u₃ v₃ hu3.2.2 = C.get v₂ v₃ hdY.1 :=
              hm33.resolve_left fun h ↦ top_tri_contrad hC hdS.1 hu3.2.2 hu2.2.2.symm rfl h
                ((top_get_symm C _).trans h23')
            have h32' : C.get u₃ v₂ hu3.2.1 = C.get u₂ u₃ hdS.1 :=
              hm32.resolve_right fun h ↦ top_tri_contrad hC hdY.1 hu3.2.2.symm hu3.2.1 rfl
                ((top_get_symm C _).trans h33') h
            obtain ⟨P, hP, hhead, hlen, hmem, hcol⟩ :=
              lem_merge_shovel_bicolor_aux hC hS hY.symm
                (fun z hz ↦ by have h := hdisj z hz; exact ⟨h.1, h.2.2, h.2.1⟩)
                (fun heq ↦ hc12 (heq.trans (top_get_symm C _)))
                h23' (h33'.trans (top_get_symm C _)) h32' (h22.trans (top_get_symm C _))
            exact ⟨P, hP, hhead, hlen, fun z ↦ (hmem z).trans or6_swap56, hcol⟩

end LemmaMergeTriangleShovel

end Papers.arxiv_2403_09082
