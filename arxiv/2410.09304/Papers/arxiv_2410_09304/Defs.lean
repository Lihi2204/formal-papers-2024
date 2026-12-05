module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, A. N. M Salman,
   Pritta Etriana Putri, "The Locating Rainbow Connection Number of the Edge Corona of a Graph
   with a Complete Graph", arXiv:2410.09304, https://arxiv.org/abs/2410.09304v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.MutualVisibility
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

/-!
# Foundations for Locating Rainbow Connection Numbers and Edge Coronas

Foundational definitions and structural lemmas for Ariestha Widyastuty Bustan, A. N. M. Salman,
and Pritta Etriana Putri, *The Locating Rainbow Connection Number of the Edge Corona of a Graph
with a Complete Graph* (`arXiv:2410.09304v1`), under standard Lean axioms.

## Main declarations

* **Rainbow vertex paths, colorings, and `rvc`**: `IsRainbowVertexWalk`,
  `IsRainbowVertexColoring`, `HasRainbowVertexColoring`, `rvc`, `Connected.rvc_le_iff`,
  `Connected.le_rvc_iff`, `Connected.one_le_rvc`, `Iso.rvc_eq`, `rvc_top`.
* **Rainbow codes, locating rainbow colorings, and `rvcl`**: `colorEDist`, `colorDist`,
  `rainbowCode`, `IsLocatingRainbowColoring`, `HasLocatingRainbowColoring`,
  `hasLocatingRainbowColoring_iff_exists_surjective`, `rvcl`, `Connected.rvcl_le_iff`,
  `Connected.le_rvcl_iff`, `Connected.one_le_rvcl`, `Connected.rvcl_le_card`, `Iso.rvcl_eq`,
  `rvcl_top`.
* **Preliminary bounds and complete-graph characterization**: `rvc_le_rvcl`,
  `card_cutVertices_le_rvc`, `fintypeCard_cutVertices_le_rvc`, `ne_color_of_edist_eq`,
  `ne_color_of_dist_eq`, `rvcl_eq_card_iff_eq_top`, `rvcl_eq_card_iff_nonempty_iso_completeGraph`,
  `le_rvcl_of_clique_equidistant`, `le_rvcl_of_disjoint_clique_equidistant`.
* **Edge corona $G \diamond H$**: `edgeCorona`, `coreEmbedding`, `flareEmbedding`,
  `edgeCoronaCongr`, `card_vert_edgeCorona`, `edgeCorona_preconnected`, `edgeCorona_connected`,
  `exists_core_isPath_mem_internalVertices`, `IsRainbowVertexColoring.core`,
  `isRainbowVertexColoring_edgeCorona_of_injective_inl`, `edist_edgeCorona_inr_eq_of_notMem_flare`,
  `dist_edgeCorona_pendantFlare_eq`, `edgeCoronaCompleteOfCardTwoIso`.

## Source correspondence

All references correspond to compiled `advance.tex`
(`arXiv:2410.09304v1`):
* Section 1, lines 34--44: `IsRainbowVertexWalk`--`rvcl`, `rvc_le_rvcl`.
* Section 1, Lemmas 1--2 & Theorem 3 (`\label{cutvertex}`,
  lines 48--61): `card_cutVertices_le_rvc`, `ne_color_of_dist_eq`, `rvcl_eq_card_iff_eq_top`,
  `rvcl_eq_card_iff_nonempty_iso_completeGraph`.
* Section 2 & Lemma 5 (`\label{lemadjacent}`, lines 65, 92--95): `edgeCorona`,
  `le_rvcl_of_clique_equidistant`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2410_09304

/-! ### 1. Rainbow Vertex Walks, Colorings, and Rainbow Vertex Connection Number -/

section RainbowVertexColoring

variable {V V' α β : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

private lemma list_sublist_tail_of_cons_sublist_cons {γ : Type*} {a : γ} {l₁ l₂ : List γ}
    (h : List.Sublist (a :: l₁) (a :: l₂)) : List.Sublist l₁ l₂ := by
  cases h with
  | cons _ h' => exact (List.sublist_cons_self a l₁).trans h'
  | cons_cons _ h' => exact h'

private lemma list_sublist_dropLast_of_snoc_sublist_snoc {γ : Type*} {b : γ} {l₁ l₂ : List γ}
    (h : List.Sublist (l₁ ++ [b]) (l₂ ++ [b])) : List.Sublist l₁ l₂ := by
  have hrev : List.Sublist (b :: l₁.reverse) (b :: l₂.reverse) := by
    simpa [List.reverse_append] using h.reverse
  simpa using (list_sublist_tail_of_cons_sublist_cons hrev).reverse

private lemma walk_support_eq_endpoints_internalVertices {u v : V} {p : G.Walk u v}
    (hp : ¬ p.Nil) : p.support = u :: (p.internalVertices ++ [v]) := by
  cases p with
  | nil => exact (hp Walk.Nil.nil).elim
  | cons _ q =>
    simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]; congr 1
    exact (List.dropLast_append_getLast (Walk.support_ne_nil q)).symm.trans
      (by rw [q.getLast_support])

private lemma walk_mem_internalVertices_iff_of_isPath {u v x : V} {p : G.Walk u v}
    (hp : p.IsPath) : x ∈ p.internalVertices ↔ x ∈ p.support ∧ x ≠ u ∧ x ≠ v := by
  cases p with
  | nil => simp
  | @cons _ _ w h q =>
    have hsup := walk_support_eq_endpoints_internalVertices (p := Walk.cons h q) Walk.not_nil_cons
    have hnodup : (u :: ((Walk.cons h q).internalVertices ++ [v])).Nodup := hsup ▸ hp.support_nodup
    rw [List.nodup_cons] at hnodup; have hnodup2 := List.nodup_append.mp hnodup.2
    refine ⟨fun hx ↦ ⟨hsup ▸ List.mem_cons_of_mem u (List.mem_append_left [v] hx), ?_, ?_⟩,
      fun ⟨hx, hxu, hxv⟩ ↦ ?_⟩
    · rintro rfl; exact hnodup.1 (List.mem_append_left [v] hx)
    · rintro rfl; exact hnodup2.2.2 x hx x (List.mem_singleton.mpr rfl) rfl
    · rw [hsup, List.mem_cons, List.mem_append, List.mem_singleton] at hx
      exact (hx.resolve_left hxu).resolve_right hxv

/-- The internal vertices of `p.bypass` form a sublist of `p.internalVertices`. -/
theorem internalVertices_bypass_sublist [DecidableEq V] {u v : V} (p : G.Walk u v) :
    List.Sublist p.bypass.internalVertices p.internalVertices := by
  by_cases hnil : p.bypass.Nil
  · cases hbp : p.bypass with | nil => simp | cons _ _ => rw [hbp] at hnil; cases hnil
  · have hp_not_nil : ¬ p.Nil := fun hp ↦ by
      cases p with | nil => exact hnil Walk.Nil.nil | cons _ _ => cases hp
    have hsub : List.Sublist (u :: (p.bypass.internalVertices ++ [v]))
        (u :: (p.internalVertices ++ [v])) := by
      simpa only [← walk_support_eq_endpoints_internalVertices hnil,
        ← walk_support_eq_endpoints_internalVertices hp_not_nil] using
        p.support_bypass_sublist_support
    exact list_sublist_dropLast_of_snoc_sublist_snoc (list_sublist_tail_of_cons_sublist_cons hsub)

/-- A walk `p` in `G` is a **rainbow vertex walk** under `c` if its internal vertices have distinct
colors. -/
def IsRainbowVertexWalk {u v : V} (p : G.Walk u v) (c : V → α) : Prop :=
  (p.internalVertices.map c).Nodup
lemma isRainbowVertexWalk_def {u v : V} (p : G.Walk u v) (c : V → α) :
    IsRainbowVertexWalk p c = (p.internalVertices.map c).Nodup := rfl
@[grind =] theorem isRainbowVertexWalk_iff {u v : V} {p : G.Walk u v} {c : V → α} :
    IsRainbowVertexWalk p c ↔ (p.internalVertices.map c).Nodup := Iff.rfl
@[simp] theorem isRainbowVertexWalk_nil {u : V} (c : V → α) :
    IsRainbowVertexWalk (Walk.nil : G.Walk u u) c := by simp [IsRainbowVertexWalk]
@[simp] theorem isRainbowVertexWalk_cons_nil {u v : V} (h : G.Adj u v) (c : V → α) :
    IsRainbowVertexWalk (Walk.cons h Walk.nil) c := by simp [IsRainbowVertexWalk]
/-- Every single-edge walk `h.toWalk` is a rainbow vertex walk. -/
theorem isRainbowVertexWalk_toWalk {u v : V} (h : G.Adj u v) (c : V → α) :
    IsRainbowVertexWalk h.toWalk c := by simp [IsRainbowVertexWalk]
@[simp] theorem isRainbowVertexWalk_cons_cons_nil {u v w : V} (h₁ : G.Adj u v) (h₂ : G.Adj v w)
    (c : V → α) :
    IsRainbowVertexWalk (Walk.cons h₁ (Walk.cons h₂ Walk.nil)) c := by simp [IsRainbowVertexWalk]

/-- Any walk of length at most `2` is a rainbow vertex walk. -/
theorem isRainbowVertexWalk_of_length_le_two {u v : V} {p : G.Walk u v}
    (hp : p.length ≤ 2) (c : V → α) : IsRainbowVertexWalk p c := by
  cases p with
  | nil => simp
  | cons _ q =>
    cases q with
    | nil => simp
    | cons _ r => cases r with | nil => simp | cons _ _ => simp at hp

@[simp] theorem isRainbowVertexWalk_reverse {u v : V} {p : G.Walk u v} {c : V → α} :
    IsRainbowVertexWalk p.reverse c ↔ IsRainbowVertexWalk p c := by
  rw [isRainbowVertexWalk_iff, isRainbowVertexWalk_iff, Walk.internalVertices_reverse,
    List.map_reverse, List.nodup_reverse]
@[simp] theorem isRainbowVertexWalk_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u')
    (hv : v = v') (c : V → α) :
    IsRainbowVertexWalk (p.copy hu hv) c ↔ IsRainbowVertexWalk p c := by subst hu; subst hv; rfl

/-- Bypassing repeated vertices preserves `IsRainbowVertexWalk`. -/
theorem IsRainbowVertexWalk.bypass [DecidableEq V] {u v : V} {p : G.Walk u v} {c : V → α}
    (hp : IsRainbowVertexWalk p c) : IsRainbowVertexWalk p.bypass c :=
  ((internalVertices_bypass_sublist p).map c).nodup hp

/-- Converting a rainbow vertex walk via `Walk.toPath` yields a rainbow vertex path. -/
theorem IsRainbowVertexWalk.toPath [DecidableEq V] {u v : V} {p : G.Walk u v} {c : V → α}
    (hp : IsRainbowVertexWalk p c) : IsRainbowVertexWalk (p.toPath : G.Walk u v) c := hp.bypass

/-- Post-composing a coloring with an injective map preserves `IsRainbowVertexWalk`. -/
theorem IsRainbowVertexWalk.comp_injective {u v : V} {p : G.Walk u v} {c : V → α} {f : α → β}
    (hf : Function.Injective f) (hp : IsRainbowVertexWalk p c) : IsRainbowVertexWalk p (f ∘ c) := by
  rw [isRainbowVertexWalk_iff, ← List.map_map]; exact hp.map hf

/-- Mapping a walk along a graph homomorphism pulls back `IsRainbowVertexWalk`. -/
@[simp] theorem isRainbowVertexWalk_map (f : G →g G') {u v : V} (p : G.Walk u v) (c : V' → α) :
    IsRainbowVertexWalk (p.map f) c ↔ IsRainbowVertexWalk p (c ∘ f) := by
  simp [IsRainbowVertexWalk, Walk.internalVertices_map, List.map_map]

/-- If `c` is injective on `p.internalVertices` and `p` is a path, then `p` is rainbow. -/
theorem Walk.IsPath.isRainbowVertexWalk_of_injOn {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {c : V → α} (hc : Set.InjOn c {x | x ∈ p.internalVertices}) : IsRainbowVertexWalk p c :=
  (List.nodup_map_iff_inj_on (hp.support_nodup.tail.sublist (List.dropLast_sublist _))).mpr
    fun _ hx _ hy hxy ↦ hc hx hy hxy

/-- A coloring `c : V → α` of `G` is a **rainbow vertex coloring** if every pair of vertices is
joined by a simple rainbow vertex path. -/
def IsRainbowVertexColoring (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ IsRainbowVertexWalk p c
lemma isRainbowVertexColoring_def (G : SimpleGraph V) (c : V → α) :
    IsRainbowVertexColoring G c =
      ∀ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ IsRainbowVertexWalk p c := rfl
@[simp, grind =] theorem isRainbowVertexColoring_iff {c : V → α} :
    IsRainbowVertexColoring G c ↔
      ∀ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ IsRainbowVertexWalk p c := Iff.rfl

/-- Requiring rainbow vertex paths is equivalent to requiring rainbow vertex walks. -/
theorem isRainbowVertexColoring_iff_exists_walk {c : V → α} :
    IsRainbowVertexColoring G c ↔ ∀ u v : V, ∃ p : G.Walk u v, IsRainbowVertexWalk p c := by
  classical
  exact ⟨fun h u v ↦ let ⟨p, _, hp⟩ := h u v; ⟨p, hp⟩,
    fun h u v ↦ let ⟨p, hp⟩ := h u v; ⟨p.bypass, p.bypass_isPath, hp.bypass⟩⟩

/-- `IsRainbowVertexColoring` need only be checked on distinct non-adjacent vertex pairs. -/
theorem isRainbowVertexColoring_iff_of_ne_of_not_adj {c : V → α} :
    IsRainbowVertexColoring G c ↔
      ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ p : G.Walk u v, p.IsPath ∧ IsRainbowVertexWalk p c := by
  classical
  refine ⟨fun h u v _ _ ↦ h u v, fun h u v ↦ ?_⟩
  exact if huv : u = v then huv ▸ ⟨Walk.nil, Walk.IsPath.nil, isRainbowVertexWalk_nil c⟩
    else if hadj : G.Adj u v then
      ⟨hadj.toWalk, Walk.IsPath.of_adj hadj, isRainbowVertexWalk_toWalk hadj c⟩
    else h u v huv hadj

/-- Every graph admitting a rainbow vertex coloring is preconnected. -/
theorem IsRainbowVertexColoring.preconnected {c : V → α} (hc : IsRainbowVertexColoring G c) :
    G.Preconnected := fun u v ↦ let ⟨p, _, _⟩ := hc u v; p.reachable

/-- Every nonempty graph admitting a rainbow vertex coloring is connected. -/
theorem IsRainbowVertexColoring.connected [Nonempty V] {c : V → α}
    (hc : IsRainbowVertexColoring G c) : G.Connected := ⟨hc.preconnected⟩

/-- Post-composing a rainbow vertex coloring with an injective map preserves the property. -/
theorem IsRainbowVertexColoring.comp_injective {c : V → α} {f : α → β}
    (hf : Function.Injective f) (hc : IsRainbowVertexColoring G c) :
    IsRainbowVertexColoring G (f ∘ c) :=
  fun u v ↦ let ⟨p, hp, hr⟩ := hc u v; ⟨p, hp, hr.comp_injective hf⟩

/-- Every injective coloring of a preconnected graph is a rainbow vertex coloring. -/
theorem Preconnected.isRainbowVertexColoring_of_injective (hG : G.Preconnected) {c : V → α}
    (hc : Function.Injective c) : IsRainbowVertexColoring G c := by
  classical
  exact fun u v ↦ let ⟨p⟩ := hG u v
    ⟨p.bypass, p.bypass_isPath, Walk.IsPath.isRainbowVertexWalk_of_injOn p.bypass_isPath hc.injOn⟩

/-- Graph isomorphisms preserve and reflect rainbow vertex colorings. -/
theorem Iso.isRainbowVertexColoring_comp_iff (e : G ≃g G') {c : V' → α} :
    IsRainbowVertexColoring G (c ∘ e) ↔ IsRainbowVertexColoring G' c := by
  refine ⟨fun h u' v' ↦ ?_, fun h u v ↦ ?_⟩
  · obtain ⟨p, hp, hr⟩ := h (e.symm u') (e.symm v')
    refine ⟨(p.map e.toHom).copy (e.apply_symm_apply u') (e.apply_symm_apply v'),
      (Walk.isPath_copy _ _ _).mpr (hp.map e.injective), ?_⟩
    rwa [isRainbowVertexWalk_copy, isRainbowVertexWalk_map]
  · obtain ⟨p, hp, hr⟩ := h (e u) (e v)
    have hcomp : (c ∘ e) ∘ e.symm.toHom = c := by ext x; simp
    refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v),
      (Walk.isPath_copy _ _ _).mpr (hp.map e.symm.injective), ?_⟩
    rwa [isRainbowVertexWalk_copy, isRainbowVertexWalk_map, hcomp]

/-- `G` admits a **rainbow vertex `k`-coloring** (`k ≥ 1`) via `c : V → Fin k`. -/
def HasRainbowVertexColoring (G : SimpleGraph V) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ c : V → Fin k, IsRainbowVertexColoring G c
lemma hasRainbowVertexColoring_def (G : SimpleGraph V) (k : ℕ) :
    HasRainbowVertexColoring G k = (1 ≤ k ∧ ∃ c : V → Fin k, IsRainbowVertexColoring G c) := rfl
@[simp, grind =] theorem hasRainbowVertexColoring_iff {k : ℕ} :
    HasRainbowVertexColoring G k ↔ 1 ≤ k ∧ ∃ c : V → Fin k, IsRainbowVertexColoring G c := Iff.rfl

/-- `HasRainbowVertexColoring` is upward closed in `k`. -/
theorem HasRainbowVertexColoring.mono {k l : ℕ} (hkl : k ≤ l)
    (h : HasRainbowVertexColoring G k) : HasRainbowVertexColoring G l :=
  let ⟨hk, c, hc⟩ := h
  ⟨hk.trans hkl, Fin.castLE hkl ∘ c, hc.comp_injective (Fin.castLE_injective hkl)⟩

/-- Graph isomorphisms preserve `HasRainbowVertexColoring`. -/
theorem Iso.hasRainbowVertexColoring_iff (e : G ≃g G') {k : ℕ} :
    HasRainbowVertexColoring G k ↔ HasRainbowVertexColoring G' k := by
  refine ⟨fun ⟨hk, c, hc⟩ ↦ ⟨hk, c ∘ e.symm, ?_⟩, fun ⟨hk, c, hc⟩ ↦ ⟨hk, c ∘ e, ?_⟩⟩
  · rwa [← Iso.isRainbowVertexColoring_comp_iff e.symm] at hc
  · rwa [Iso.isRainbowVertexColoring_comp_iff e]

/-- Every finite connected graph admits a rainbow vertex coloring with `Nat.card V` colors. -/
theorem Connected.hasRainbowVertexColoring_natCard [Finite V] (hG : G.Connected) :
    HasRainbowVertexColoring G (Nat.card V) := by
  have : Nonempty V := hG.nonempty; let e := Finite.equivFin V
  exact ⟨Nat.card_pos, e, Preconnected.isRainbowVertexColoring_of_injective hG.preconnected
    e.injective⟩

/-- Every finite connected graph admits a rainbow vertex coloring with `Fintype.card V` colors. -/
theorem Connected.hasRainbowVertexColoring_card [Fintype V] (hG : G.Connected) :
    HasRainbowVertexColoring G (Fintype.card V) := by
  simpa [Nat.card_eq_fintype_card] using Connected.hasRainbowVertexColoring_natCard hG

/-- The **rainbow vertex connection number** $\mathrm{rvc}(G)$ of $G$. -/
noncomputable def rvc (G : SimpleGraph V) : ℕ := sInf {k : ℕ | HasRainbowVertexColoring G k}
lemma rvc_def (G : SimpleGraph V) : rvc G = sInf {k : ℕ | HasRainbowVertexColoring G k} := rfl

/-- Any valid rainbow vertex `k`-coloring bounds `rvc G` from above. -/
theorem rvc_le_of_hasRainbowVertexColoring {k : ℕ} (h : HasRainbowVertexColoring G k) :
    rvc G ≤ k := Nat.sInf_le h

/-- A finite connected graph achieves a rainbow vertex coloring with `rvc G` colors. -/
theorem Connected.hasRainbowVertexColoring_rvc [Finite V] (hG : G.Connected) :
    HasRainbowVertexColoring G (rvc G) :=
  Nat.sInf_mem (s := {k : ℕ | HasRainbowVertexColoring G k})
    ⟨Nat.card V, Connected.hasRainbowVertexColoring_natCard hG⟩

/-- On a finite connected graph, `1 ≤ rvc G`. -/
theorem Connected.one_le_rvc [Finite V] (hG : G.Connected) : 1 ≤ rvc G :=
  (Connected.hasRainbowVertexColoring_rvc hG).1

/-- On a finite connected graph, `rvc G ≤ k` iff `G` admits a rainbow vertex `k`-coloring. -/
theorem Connected.rvc_le_iff [Finite V] (hG : G.Connected) {k : ℕ} :
    rvc G ≤ k ↔ HasRainbowVertexColoring G k :=
  ⟨fun h ↦ (Connected.hasRainbowVertexColoring_rvc hG).mono h, rvc_le_of_hasRainbowVertexColoring⟩

/-- Lower bound characterization `k ≤ rvc G` on a finite connected graph. -/
theorem Connected.le_rvc_iff [Finite V] (hG : G.Connected) {k : ℕ} :
    k ≤ rvc G ↔ ∀ m : ℕ, HasRainbowVertexColoring G m → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans (rvc_le_of_hasRainbowVertexColoring hm),
    fun h ↦ h (rvc G) (Connected.hasRainbowVertexColoring_rvc hG)⟩

/-- On a finite connected graph, `rvc G ≤ Fintype.card V`. -/
theorem Connected.rvc_le_card [Fintype V] (hG : G.Connected) : rvc G ≤ Fintype.card V :=
  rvc_le_of_hasRainbowVertexColoring (Connected.hasRainbowVertexColoring_card hG)

/-- Graph isomorphisms preserve `rvc`. -/
theorem Iso.rvc_eq (e : G ≃g G') : rvc G = rvc G' := by
  simp_rw [rvc_def, Iso.hasRainbowVertexColoring_iff e]

/-- Every preconnected graph of extended diameter at most `2` has a `1`-color rainbow coloring. -/
theorem hasRainbowVertexColoring_one_of_ediam_le_two (hG : G.Preconnected) (hd : G.ediam ≤ 2) :
    HasRainbowVertexColoring G 1 := by
  refine ⟨le_rfl, fun _ ↦ 0, isRainbowVertexColoring_iff_exists_walk.mpr fun u v ↦ ?_⟩
  obtain ⟨p, hp⟩ := (hG u v).exists_walk_length_eq_edist
  exact ⟨p, isRainbowVertexWalk_of_length_le_two
    (Nat.cast_le.mp (hp.trans_le (edist_le_ediam.trans hd))) _⟩

/-- Every finite connected graph of extended diameter at most `2` satisfies `rvc G = 1`. -/
theorem rvc_eq_one_of_ediam_le_two [Finite V] (hG : G.Connected) (hd : G.ediam ≤ 2) :
    rvc G = 1 :=
  le_antisymm (rvc_le_of_hasRainbowVertexColoring
    (hasRainbowVertexColoring_one_of_ediam_le_two hG.preconnected hd)) (Connected.one_le_rvc hG)

/-- Every finite nonempty complete graph has `rvc = 1`. -/
@[simp] theorem rvc_top [Finite V] [Nonempty V] : rvc (⊤ : SimpleGraph V) = 1 := by
  refine rvc_eq_one_of_ediam_le_two connected_top (ediam_le_iff.mpr fun u v ↦ ?_)
  by_cases huv : u = v <;> simp [huv, edist_top_of_ne]

end RainbowVertexColoring

/-! ### 2. Rainbow Codes, Locating Rainbow Colorings, and `rvcl(G)` -/

section LocatingRainbowColoring

variable {V V' α β : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Extended shortest-path distance in `G` from `v` to the color class `c ⁻¹' {i}`. -/
noncomputable def colorEDist (G : SimpleGraph V) (c : V → α) (v : V) (i : α) : ℕ∞ :=
  ⨅ w ∈ c ⁻¹' {i}, G.edist v w
lemma colorEDist_def (G : SimpleGraph V) (c : V → α) (v : V) (i : α) :
    colorEDist G c v i = ⨅ w ∈ c ⁻¹' {i}, G.edist v w := rfl

/-- Natural-number shortest-path distance $d(v, R_i)$ from `v` to color class `c ⁻¹' {i}`. -/
noncomputable def colorDist (G : SimpleGraph V) (c : V → α) (v : V) (i : α) : ℕ :=
  sInf (G.dist v '' (c ⁻¹' {i}))
lemma colorDist_def (G : SimpleGraph V) (c : V → α) (v : V) (i : α) :
    colorDist G c v i = sInf (G.dist v '' (c ⁻¹' {i})) := rfl

/-- Upper bound `colorEDist G c v (c w) ≤ G.edist v w`. -/
theorem colorEDist_le_edist (G : SimpleGraph V) (c : V → α) (v w : V) :
    colorEDist G c v (c w) ≤ G.edist v w := iInf₂_le w (Set.mem_preimage.mpr rfl)

/-- Upper bound `colorEDist G c v i ≤ G.edist v w` when `c w = i`. -/
theorem colorEDist_le_edist_of_eq {c : V → α} {v w : V} {i : α} (hw : c w = i) :
    colorEDist G c v i ≤ G.edist v w := hw ▸ colorEDist_le_edist G c v w

/-- Lower bound characterization `k ≤ colorEDist G c v i`. -/
theorem le_colorEDist_iff {c : V → α} {v : V} {i : α} {k : ℕ∞} :
    k ≤ colorEDist G c v i ↔ ∀ w : V, c w = i → k ≤ G.edist v w := le_iInf₂_iff
@[simp] theorem colorEDist_self (G : SimpleGraph V) (c : V → α) (v : V) :
    colorEDist G c v (c v) = 0 :=
  le_antisymm ((colorEDist_le_edist G c v v).trans_eq edist_self) bot_le

/-- `colorEDist G c v i = 0` if and only if `c v = i`. -/
@[simp] theorem colorEDist_eq_zero_iff {c : V → α} {v : V} {i : α} :
    colorEDist G c v i = 0 ↔ c v = i := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ colorEDist_self G c v⟩; by_contra hne
  have h1 : (1 : ℕ∞) ≤ colorEDist G c v i := le_colorEDist_iff.mpr fun w hw ↦
    Order.one_le_iff_pos.mpr (G.edist_pos_of_ne fun hvw ↦ hne (hvw ▸ hw))
  rw [h] at h1; exact absurd h1 (by decide)

/-- If `c v ≠ i`, then `1 ≤ colorEDist G c v i`. -/
theorem one_le_colorEDist_of_ne {c : V → α} {v : V} {i : α} (h : c v ≠ i) :
    1 ≤ colorEDist G c v i := Order.one_le_iff_ne_zero.mpr (colorEDist_eq_zero_iff.not.mpr h)

/-- For `c v ≠ i`, `colorEDist G c v i = 1` iff `v` is adjacent to some vertex of color `i`. -/
theorem colorEDist_eq_one_iff_exists_adj {c : V → α} {v : V} {i : α} (hne : c v ≠ i) :
    colorEDist G c v i = 1 ↔ ∃ w : V, c w = i ∧ G.Adj v w := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hadj⟩ ↦ le_antisymm
    ((colorEDist_le_edist_of_eq hw).trans_eq (edist_eq_one_iff_adj.mpr hadj))
    (one_le_colorEDist_of_ne hne)⟩
  by_contra! hall
  have h2 : (2 : ℕ∞) ≤ colorEDist G c v i := le_colorEDist_iff.mpr fun w hw ↦ by
    have hvw : v ≠ w := fun hvw ↦ hne (hvw ▸ hw)
    exact Order.add_one_le_of_lt (lt_of_le_of_ne
      (Order.one_le_iff_ne_zero.mpr (edist_eq_zero_iff.not.mpr hvw))
      (Ne.symm (edist_eq_one_iff_adj.not.mpr (hall w hw))))
  rw [h] at h2; exact absurd h2 (by decide)

/-- On a connected graph and nonempty color class `c ⁻¹' {i}`, `(colorDist G c v i : ℕ∞)` equals
`colorEDist G c v i`. -/
theorem Connected.coe_colorDist_eq_colorEDist (hG : G.Connected) {c : V → α} (v : V) {i : α}
    (hi : (c ⁻¹' {i}).Nonempty) : (colorDist G c v i : ℕ∞) = colorEDist G c v i := by
  have hmem : colorDist G c v i ∈ G.dist v '' (c ⁻¹' {i}) :=
    Nat.sInf_mem (Set.Nonempty.image (G.dist v) hi)
  obtain ⟨w₁, hw₁, hmin⟩ := hmem
  refine le_antisymm (le_colorEDist_iff.mpr fun w hw ↦ ?_) ?_
  · exact (Nat.cast_le.mpr (Nat.sInf_le (s := G.dist v '' (c ⁻¹' {i})) ⟨w, hw, rfl⟩)).trans_eq
      (hG v w).coe_dist_eq_edist
  · rw [← hmin, (hG v w₁).coe_dist_eq_edist]; exact colorEDist_le_edist_of_eq hw₁

/-- The **rainbow code** of `v` in `G` with respect to `c : V → α`. -/
noncomputable def rainbowCode (G : SimpleGraph V) (c : V → α) (v : V) : α → ℕ∞ := colorEDist G c v
lemma rainbowCode_def (G : SimpleGraph V) (c : V → α) (v : V) :
    rainbowCode G c v = colorEDist G c v := rfl
@[simp, grind =] theorem rainbowCode_apply (G : SimpleGraph V) (c : V → α) (v : V) (i : α) :
    rainbowCode G c v i = colorEDist G c v i := rfl

/-- Two vertices with the same rainbow code necessarily have the same color. -/
theorem eq_color_of_rainbowCode_eq {c : V → α} {u v : V}
    (h : rainbowCode G c u = rainbowCode G c v) : c u = c v :=
  (colorEDist_eq_zero_iff.mp ((congrFun h (c u)).symm.trans (colorEDist_self G c u))).symm

/-- On a connected graph with surjective `c`, `rainbowCode` equality is equivalent to `colorDist`
equality across all color classes. -/
theorem Connected.rainbowCode_eq_iff_colorDist_eq (hG : G.Connected) {c : V → α}
    (hsurj : Function.Surjective c) {u v : V} :
    rainbowCode G c u = rainbowCode G c v ↔ colorDist G c u = colorDist G c v := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩ <;> obtain ⟨w, hw⟩ := hsurj i
  · exact Nat.cast_injective <| (Connected.coe_colorDist_eq_colorEDist hG u ⟨w, hw⟩).trans <|
      (congrFun h i).trans (Connected.coe_colorDist_eq_colorEDist hG v ⟨w, hw⟩).symm
  · rw [rainbowCode_apply, rainbowCode_apply, ← Connected.coe_colorDist_eq_colorEDist hG u ⟨w, hw⟩,
      ← Connected.coe_colorDist_eq_colorEDist hG v ⟨w, hw⟩, congrFun h i]

/-- A coloring `c : V → α` of `G` is a **locating rainbow coloring** if `c` is a rainbow vertex
coloring and `rainbowCode G c` is injective. -/
def IsLocatingRainbowColoring (G : SimpleGraph V) (c : V → α) : Prop :=
  IsRainbowVertexColoring G c ∧ Function.Injective (rainbowCode G c)
lemma isLocatingRainbowColoring_def (G : SimpleGraph V) (c : V → α) :
    IsLocatingRainbowColoring G c =
      (IsRainbowVertexColoring G c ∧ Function.Injective (rainbowCode G c)) := rfl
@[simp, grind =] theorem isLocatingRainbowColoring_iff {c : V → α} :
    IsLocatingRainbowColoring G c ↔
      IsRainbowVertexColoring G c ∧ Function.Injective (rainbowCode G c) := Iff.rfl

/-- Every locating rainbow coloring is a rainbow vertex coloring. -/
theorem IsLocatingRainbowColoring.isRainbowVertexColoring {c : V → α}
    (hc : IsLocatingRainbowColoring G c) : IsRainbowVertexColoring G c := hc.1

/-- Under a locating rainbow coloring, distinct vertices have distinct rainbow codes. -/
theorem IsLocatingRainbowColoring.rainbowCode_injective {c : V → α}
    (hc : IsLocatingRainbowColoring G c) : Function.Injective (rainbowCode G c) := hc.2

/-- Every injective coloring on a preconnected graph is a locating rainbow coloring. -/
theorem Preconnected.isLocatingRainbowColoring_of_injective (hG : G.Preconnected) {c : V → α}
    (hc : Function.Injective c) : IsLocatingRainbowColoring G c :=
  ⟨Preconnected.isRainbowVertexColoring_of_injective hG hc,
    fun _ _ h ↦ hc (eq_color_of_rainbowCode_eq h)⟩

/-- Post-composing a locating rainbow coloring with an injective map preserves the property. -/
theorem IsLocatingRainbowColoring.comp_injective {c : V → α} {f : α → β}
    (hf : Function.Injective f) (hc : IsLocatingRainbowColoring G c) :
    IsLocatingRainbowColoring G (f ∘ c) := by
  refine ⟨hc.1.comp_injective hf, fun u v huv ↦ hc.2 (funext fun i ↦ ?_)⟩
  have hpre : (f ∘ c) ⁻¹' {f i} = c ⁻¹' {i} := by ext w; simp [hf.eq_iff]
  simpa [rainbowCode_apply, colorEDist, hpre] using congrFun huv (f i)

/-- Graph isomorphisms preserve and reflect locating rainbow colorings. -/
theorem Iso.isLocatingRainbowColoring_comp_iff (e : G ≃g G') {c : V' → α} :
    IsLocatingRainbowColoring G (c ∘ e) ↔ IsLocatingRainbowColoring G' c := by
  have hcode : ∀ v : V, rainbowCode G (c ∘ e) v = rainbowCode G' c (e v) := fun v ↦ by
    ext i; simp only [rainbowCode_apply, colorEDist]
    refine le_antisymm (le_iInf₂ fun w' hw' ↦ ?_)
      (le_iInf₂ fun w hw ↦ (iInf₂_le (e w) hw).trans_eq (e.edist_eq v w))
    have hmem : e.symm w' ∈ (c ∘ e) ⁻¹' {i} := by
      simpa [Set.mem_preimage, Set.mem_singleton_iff, e.apply_symm_apply] using hw'
    exact (iInf₂_le (e.symm w') hmem).trans_eq (by rw [← e.edist_eq, e.apply_symm_apply])
  refine ⟨fun ⟨hr, hloc⟩ ↦ ⟨(Iso.isRainbowVertexColoring_comp_iff e).mp hr, fun u' v' h ↦ ?_⟩,
    fun ⟨hr, hloc⟩ ↦ ⟨(Iso.isRainbowVertexColoring_comp_iff e).mpr hr, fun u v h ↦
      e.injective (hloc ((hcode u).symm.trans (h.trans (hcode v))))⟩⟩
  have h' : rainbowCode G (c ∘ e) (e.symm u') = rainbowCode G (c ∘ e) (e.symm v') := by
    rw [hcode, hcode, e.apply_symm_apply, e.apply_symm_apply, h]
  simpa using congrArg e (hloc h')

private lemma isLocatingRainbowColoring_update_unused [DecidableEq V]
    {c : V → α} (hc : IsLocatingRainbowColoring G c) {u₀ : V} {i₀ : α}
    (hunused : ∀ x : V, c x ≠ i₀) :
    IsLocatingRainbowColoring G (Function.update c u₀ i₀) := by
  let c' := Function.update c u₀ i₀
  refine ⟨fun x y ↦ ?_, fun x y hxy ↦ ?_⟩
  · obtain ⟨p, hp, hr⟩ := hc.1 x y
    have hnodup_int : p.internalVertices.Nodup :=
      hp.support_nodup.tail.sublist (List.dropLast_sublist _)
    rw [isRainbowVertexWalk_iff, List.nodup_map_iff_inj_on hnodup_int] at hr
    refine ⟨p, hp, (List.nodup_map_iff_inj_on hnodup_int).mpr fun a ha b hb hab ↦ ?_⟩
    by_cases hau : a = u₀ <;> by_cases hbu : b = u₀
    · exact hau.trans hbu.symm
    · subst hau; exact (hunused b ((Function.update_of_ne hbu i₀ c).symm.trans
        (hab.symm.trans (Function.update_self a i₀ c)))).elim
    · subst hbu; exact (hunused a ((Function.update_of_ne hau i₀ c).symm.trans
        (hab.trans (Function.update_self b i₀ c)))).elim
    · exact hr a ha b hb ((Function.update_of_ne hau i₀ c).symm.trans
        (hab.trans (Function.update_of_ne hbu i₀ c)))
  · by_contra hne
    have hex : ∃ j : α, colorEDist G c x j ≠ colorEDist G c y j := by
      by_contra! hall; exact hne (hc.2 (funext hall))
    obtain ⟨j, hj⟩ := hex
    have hpre_i₀ : c' ⁻¹' {i₀} = {u₀} := by ext w; by_cases hw : w = u₀ <;> simp [c', hw, hunused]
    have hdist_i₀ : ∀ z : V, colorEDist G c' z i₀ = G.edist z u₀ := fun z ↦ by
      simp [colorEDist, hpre_i₀]
    by_cases hju : j = c u₀
    · subst j
      have hsplit : ∀ z : V, colorEDist G c z (c u₀) =
          min (G.edist z u₀) (colorEDist G c' z (c u₀)) := fun z ↦ by
        refine le_antisymm (le_min (colorEDist_le_edist G c z u₀) (le_colorEDist_iff.mpr
          fun w hw ↦ ?_)) (le_colorEDist_iff.mpr fun w hw ↦ ?_)
        · have hwu : w ≠ u₀ := by
            rintro rfl; exact hunused w (hw.symm.trans (Function.update_self w i₀ c))
          exact colorEDist_le_edist_of_eq ((Function.update_of_ne hwu i₀ c).symm.trans hw)
        · exact if hwu : w = u₀ then hwu ▸ min_le_left _ _ else (min_le_right _ _).trans
            (colorEDist_le_edist_of_eq ((Function.update_of_ne hwu i₀ c).trans hw))
      have h1 : G.edist x u₀ = G.edist y u₀ := by
        have hx0 := congrFun hxy i₀
        rwa [rainbowCode_apply, rainbowCode_apply, hdist_i₀ x, hdist_i₀ y] at hx0
      rw [hsplit x, hsplit y, h1, show colorEDist G c' x (c u₀) = colorEDist G c' y (c u₀) from
        congrFun hxy (c u₀)] at hj
      exact hj rfl
    · have hj_ne_i₀ : j ≠ i₀ := by
        rintro rfl; have hemp : c ⁻¹' {j} = ∅ := by ext w; simp [hunused w]
        exact hj (by simp [colorEDist, hemp])
      have hpre_j : c' ⁻¹' {j} = c ⁻¹' {j} := by
        ext w; by_cases hw : w = u₀ <;> simp [c', hw, Ne.symm hj_ne_i₀, Ne.symm hju]
      have hxj := congrFun hxy j
      rw [rainbowCode_apply, rainbowCode_apply, colorEDist_def, colorEDist_def, hpre_j] at hxj
      exact hj hxj

/-- `G` admits a **locating rainbow `k`-coloring** (`k ≥ 1`) via `c : V → Fin k`. -/
def HasLocatingRainbowColoring (G : SimpleGraph V) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ c : V → Fin k, IsLocatingRainbowColoring G c
lemma hasLocatingRainbowColoring_def (G : SimpleGraph V) (k : ℕ) :
    HasLocatingRainbowColoring G k =
      (1 ≤ k ∧ ∃ c : V → Fin k, IsLocatingRainbowColoring G c) := rfl
@[simp, grind =] theorem hasLocatingRainbowColoring_iff {k : ℕ} :
    HasLocatingRainbowColoring G k ↔
      1 ≤ k ∧ ∃ c : V → Fin k, IsLocatingRainbowColoring G c := Iff.rfl

/-- Every locating rainbow `k`-coloring is a rainbow vertex `k`-coloring. -/
theorem HasLocatingRainbowColoring.hasRainbowVertexColoring {k : ℕ}
    (h : HasLocatingRainbowColoring G k) : HasRainbowVertexColoring G k :=
  let ⟨hk, c, hc⟩ := h; ⟨hk, c, hc.1⟩

/-- `HasLocatingRainbowColoring` is upward closed in `k`. -/
theorem HasLocatingRainbowColoring.mono {k l : ℕ} (hkl : k ≤ l)
    (h : HasLocatingRainbowColoring G k) : HasLocatingRainbowColoring G l :=
  let ⟨hk, c, hc⟩ := h
  ⟨hk.trans hkl, Fin.castLE hkl ∘ c, hc.comp_injective (Fin.castLE_injective hkl)⟩

/-- On a finite graph with `k ≤ Fintype.card V`, admitting a locating rainbow `k`-coloring is
equivalent to admitting a surjective locating rainbow `k`-coloring. -/
theorem hasLocatingRainbowColoring_iff_exists_surjective [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    HasLocatingRainbowColoring G k ↔
      1 ≤ k ∧ ∃ c : V → Fin k, Function.Surjective c ∧ IsLocatingRainbowColoring G c := by
  classical
  refine ⟨fun ⟨hk1, c, hc⟩ ↦ ⟨hk1, ?_⟩, fun ⟨hk1, c, _, hc⟩ ↦ ⟨hk1, c, hc⟩⟩
  suffices ∀ m : ℕ, ∀ c : V → Fin k, k - (Finset.univ.image c).card ≤ m →
      IsLocatingRainbowColoring G c →
      ∃ c' : V → Fin k, Function.Surjective c' ∧ IsLocatingRainbowColoring G c' from
    this (k - (Finset.univ.image c).card) c le_rfl hc
  intro m; induction m with
  | zero =>
    intro c hm hc
    have hcard_le := (Finset.card_le_univ (Finset.univ.image c)).trans_eq (Fintype.card_fin k)
    have huniv : Finset.univ.image c = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp; omega)
    exact ⟨c, fun i ↦ Finset.mem_image.mp (huniv ▸ Finset.mem_univ i) |>.imp fun _ h ↦ h.2, hc⟩
  | succ m ih =>
    intro c hm hc
    by_cases hsurj : Function.Surjective c
    · exact ⟨c, hsurj, hc⟩
    · simp only [Function.Surjective, not_forall, not_exists] at hsurj
      obtain ⟨i₀, hi₀⟩ := hsurj
      have hlt : (Finset.univ.image c).card < k := by
        simpa using Finset.card_lt_card
          (Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr
            ⟨i₀, Finset.mem_univ i₀, fun hmem ↦
              let ⟨x, _, hx⟩ := Finset.mem_image.mp hmem; hi₀ x hx⟩)
      have hnot_inj : ¬ Function.Injective c := fun hinj ↦ by
        have := Finset.card_image_of_injective Finset.univ hinj |>.trans Finset.card_univ; omega
      simp only [Function.Injective, not_forall, exists_prop] at hnot_inj
      obtain ⟨u₀, v₀, hcol, huv⟩ := hnot_inj
      let c₁ := Function.update c u₀ i₀
      have him_eq : Finset.univ.image c₁ = insert i₀ (Finset.univ.image c) := by
        ext j; simp only [c₁, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hj ↦ ?_⟩
        · by_cases hxu : x = u₀
          · subst hxu; exact Or.inl (by simpa using hx.symm)
          · exact Or.inr ⟨x, by simpa [hxu] using hx⟩
        · rcases hj with rfl | ⟨x, rfl⟩
          · exact ⟨u₀, by simp⟩
          · exact if hxu : x = u₀ then ⟨v₀, (Function.update_of_ne (Ne.symm huv) i₀ c).trans
              (hxu ▸ hcol.symm)⟩ else ⟨x, Function.update_of_ne hxu i₀ c⟩
      have hi₀_not : i₀ ∉ Finset.univ.image c := fun hmem ↦
        let ⟨x, _, hx⟩ := Finset.mem_image.mp hmem; hi₀ x hx
      have hcard₁ : (Finset.univ.image c₁).card = (Finset.univ.image c).card + 1 := by
        rw [him_eq, Finset.card_insert_of_notMem hi₀_not]
      exact ih c₁ (by omega) (isLocatingRainbowColoring_update_unused hc hi₀)

/-- Graph isomorphisms preserve `HasLocatingRainbowColoring`. -/
theorem Iso.hasLocatingRainbowColoring_iff (e : G ≃g G') {k : ℕ} :
    HasLocatingRainbowColoring G k ↔ HasLocatingRainbowColoring G' k := by
  refine ⟨fun ⟨hk, c, hc⟩ ↦ ⟨hk, c ∘ e.symm, ?_⟩, fun ⟨hk, c, hc⟩ ↦ ⟨hk, c ∘ e, ?_⟩⟩
  · rwa [← Iso.isLocatingRainbowColoring_comp_iff e.symm] at hc
  · rwa [Iso.isLocatingRainbowColoring_comp_iff e]

/-- Every finite connected graph admits a locating rainbow coloring with `Nat.card V` colors. -/
theorem Connected.hasLocatingRainbowColoring_natCard [Finite V] (hG : G.Connected) :
    HasLocatingRainbowColoring G (Nat.card V) := by
  have : Nonempty V := hG.nonempty; let e := Finite.equivFin V
  exact ⟨Nat.card_pos, e,
    Preconnected.isLocatingRainbowColoring_of_injective hG.preconnected e.injective⟩

/-- Every finite connected graph admits a locating rainbow coloring with `Fintype.card V` colors. -/
theorem Connected.hasLocatingRainbowColoring_card [Fintype V] (hG : G.Connected) :
    HasLocatingRainbowColoring G (Fintype.card V) := by
  simpa [Nat.card_eq_fintype_card] using Connected.hasLocatingRainbowColoring_natCard hG

/-- The **locating rainbow connection number** $\mathrm{rvcl}(G)$ of $G$. -/
noncomputable def rvcl (G : SimpleGraph V) : ℕ := sInf {k : ℕ | HasLocatingRainbowColoring G k}
lemma rvcl_def (G : SimpleGraph V) : rvcl G = sInf {k : ℕ | HasLocatingRainbowColoring G k} := rfl

/-- Any valid locating rainbow `k`-coloring bounds `rvcl G` from above. -/
theorem rvcl_le_of_hasLocatingRainbowColoring {k : ℕ} (h : HasLocatingRainbowColoring G k) :
    rvcl G ≤ k := Nat.sInf_le h

/-- A finite connected graph achieves a locating rainbow coloring with `rvcl G` colors. -/
theorem Connected.hasLocatingRainbowColoring_rvcl [Finite V] (hG : G.Connected) :
    HasLocatingRainbowColoring G (rvcl G) :=
  Nat.sInf_mem (s := {k : ℕ | HasLocatingRainbowColoring G k})
    ⟨Nat.card V, Connected.hasLocatingRainbowColoring_natCard hG⟩

/-- On a finite connected graph, `1 ≤ rvcl G`. -/
theorem Connected.one_le_rvcl [Finite V] (hG : G.Connected) : 1 ≤ rvcl G :=
  (Connected.hasLocatingRainbowColoring_rvcl hG).1

/-- On a finite connected graph, `rvcl G ≤ k` iff `G` admits a locating rainbow `k`-coloring. -/
theorem Connected.rvcl_le_iff [Finite V] (hG : G.Connected) {k : ℕ} :
    rvcl G ≤ k ↔ HasLocatingRainbowColoring G k :=
  ⟨fun h ↦ (Connected.hasLocatingRainbowColoring_rvcl hG).mono h,
    rvcl_le_of_hasLocatingRainbowColoring⟩

/-- Lower bound characterization `k ≤ rvcl G` on a finite connected graph. -/
theorem Connected.le_rvcl_iff [Finite V] (hG : G.Connected) {k : ℕ} :
    k ≤ rvcl G ↔ ∀ m : ℕ, HasLocatingRainbowColoring G m → k ≤ m :=
  ⟨fun hk _ hm ↦ hk.trans (rvcl_le_of_hasLocatingRainbowColoring hm),
    fun h ↦ h (rvcl G) (Connected.hasLocatingRainbowColoring_rvcl hG)⟩

/-- On a finite connected graph, `rvcl G ≤ Fintype.card V`. -/
theorem Connected.rvcl_le_card [Fintype V] (hG : G.Connected) : rvcl G ≤ Fintype.card V :=
  rvcl_le_of_hasLocatingRainbowColoring (Connected.hasLocatingRainbowColoring_card hG)

/-- Graph isomorphisms preserve `rvcl`. -/
theorem Iso.rvcl_eq (e : G ≃g G') : rvcl G = rvcl G' := by
  simp_rw [rvcl_def, Iso.hasLocatingRainbowColoring_iff e]

end LocatingRainbowColoring

/-! ### 3. Preliminary Bounds, Twins, Complete Graph Characterization, and Equidistant Cliques -/

section PreliminaryBounds

variable {V α : Type*} {G : SimpleGraph V}

/-- Every finite connected graph satisfies `rvc G ≤ rvcl G`. -/
theorem rvc_le_rvcl [Finite V] (hG : G.Connected) : rvc G ≤ rvcl G :=
  rvc_le_of_hasRainbowVertexColoring
    (Connected.hasLocatingRainbowColoring_rvcl hG).hasRainbowVertexColoring

/-- Any rainbow vertex coloring of `G` assigns distinct colors to distinct cut vertices. -/
theorem IsRainbowVertexColoring.injOn_cutVertices {c : V → α}
    (hc : IsRainbowVertexColoring G c) : Set.InjOn c {v : V | G.IsCutVertex v} := by
  classical
  intro v₁ hv₁ v₂ hv₂ hc_eq; by_contra hne
  have hG : G.Preconnected := hc.preconnected
  obtain ⟨a₁, b₁, ha₁, hb₁, _, hsep₁⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv₁
  have hex_x : ∃ x : V, x ≠ v₁ ∧ ∀ q : G.Walk x v₂, v₁ ∈ q.support := by
    by_contra! hall; obtain ⟨q₁, hq₁⟩ := hall a₁ ha₁; obtain ⟨q₂, hq₂⟩ := hall b₁ hb₁
    have hmem := hsep₁ (q₁.append q₂.reverse)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
    exact hmem.elim hq₁ hq₂
  obtain ⟨x, hx_ne_v₁, hx_sep⟩ := hex_x
  obtain ⟨a₂, b₂, ha₂, hb₂, _, hsep₂⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv₂
  have hex_y : ∃ y : V, y ≠ v₂ ∧ ∀ q : G.Walk v₁ y, v₂ ∈ q.support := by
    by_contra! hall; obtain ⟨q₁, hq₁⟩ := hall a₂ ha₂; obtain ⟨q₂, hq₂⟩ := hall b₂ hb₂
    have hmem := hsep₂ (q₁.reverse.append q₂)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
    exact hmem.elim hq₁ hq₂
  obtain ⟨y, hy_ne_v₂, hy_sep⟩ := hex_y
  obtain ⟨r₀⟩ := hG y v₂
  let r := r₀.takeUntil v₂ r₀.end_mem_support
  have hr_avoid_v₁ : v₁ ∉ r.support := fun hv₁_mem ↦ by
    have hv₂_end : v₂ ∈ (r.dropUntil v₁ hv₁_mem).support := Walk.end_mem_support _
    have hv₂_in_tail : v₂ ∈ (r.dropUntil v₁ hv₁_mem).support.tail := by
      cases hdrop : r.dropUntil v₁ hv₁_mem with
      | nil => exact (hne rfl).elim
      | cons _ _ =>
        rw [hdrop, Walk.support_cons, List.mem_cons] at hv₂_end
        exact hv₂_end.resolve_left (Ne.symm hne)
    have hv₂_in_take : v₂ ∈ (r.takeUntil v₁ hv₁_mem).support := by
      simpa using hy_sep (r.takeUntil v₁ hv₁_mem).reverse
    have hsup_eq : r.support =
        (r.takeUntil v₁ hv₁_mem).support ++ (r.dropUntil v₁ hv₁_mem).support.tail := by
      simpa only [Walk.support_append] using congrArg Walk.support (r.take_spec hv₁_mem).symm
    have hcount : r.support.count v₂ = 1 := r₀.count_support_takeUntil_eq_one r₀.end_mem_support
    have := List.count_pos_iff.mpr hv₂_in_take; have := List.count_pos_iff.mpr hv₂_in_tail
    rw [hsup_eq, List.count_append] at hcount; omega
  obtain ⟨p, hp, hrp⟩ := hc x y
  have hv₁_in_p : v₁ ∈ p.support := by
    by_contra hv₁_not; have hwalk := hx_sep (p.append r)
    rw [Walk.mem_support_append_iff] at hwalk; exact hwalk.elim hv₁_not hr_avoid_v₁
  have hv₂_in_p := p.support_dropUntil_subset_support hv₁_in_p (hy_sep (p.dropUntil v₁ hv₁_in_p))
  have hx_ne_v₂ : x ≠ v₂ := by
    rintro rfl; exact hx_ne_v₁ (Walk.mem_support_nil_iff.mp (hx_sep Walk.nil)).symm
  have hy_ne_v₁ : y ≠ v₁ := by
    rintro rfl; exact hy_ne_v₂ (Walk.mem_support_nil_iff.mp (hy_sep Walk.nil)).symm
  exact hne ((List.nodup_map_iff_inj_on
    (hp.support_nodup.tail.sublist (List.dropLast_sublist _))).mp hrp v₁
    ((walk_mem_internalVertices_iff_of_isPath hp).mpr ⟨hv₁_in_p, hx_ne_v₁.symm, hy_ne_v₁.symm⟩) v₂
    ((walk_mem_internalVertices_iff_of_isPath hp).mpr ⟨hv₂_in_p, hx_ne_v₂.symm, hy_ne_v₂.symm⟩)
    hc_eq)

/-- Cut-vertex lower bound: `rvc G` is at least the number of cut vertices in `G`. -/
theorem card_cutVertices_le_rvc [Finite V] (hG : G.Connected) :
    {v : V | G.IsCutVertex v}.ncard ≤ rvc G := by
  obtain ⟨_, c, hc⟩ := Connected.hasRainbowVertexColoring_rvc hG
  exact hc.injOn_cutVertices.ncard_image.symm.trans_le
    ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (by simp [Set.ncard_univ]))

/-- Subtype-cardinality form of the cut-vertex lower bound on `rvc G`. -/
theorem fintypeCard_cutVertices_le_rvc [Finite V] (hG : G.Connected)
    [Fintype {v : V | G.IsCutVertex v}] :
    Fintype.card {v : V | G.IsCutVertex v} ≤ rvc G := by
  rw [← Nat.card_eq_fintype_card, _root_.Nat.card_coe_set_eq]
  exact card_cutVertices_le_rvc hG

/-- Distinct vertices `w ≠ z` with equal extended distances to all other vertices receive distinct
colors under any locating rainbow coloring. -/
theorem ne_color_of_edist_eq {c : V → α} (hc : IsLocatingRainbowColoring G c) {w z : V}
    (hwz : w ≠ z) (hd : ∀ y : V, y ≠ w → y ≠ z → G.edist w y = G.edist z y) :
    c w ≠ c z := fun hcol ↦ hwz <| hc.2 <| funext fun i ↦ by
  simp only [rainbowCode_apply]
  by_cases hi : c w = i
  · rw [colorEDist_eq_zero_iff.mpr hi, colorEDist_eq_zero_iff.mpr (hcol.symm.trans hi)]
  · have hiz : c z ≠ i := fun h ↦ hi (hcol.trans h)
    refine le_antisymm (le_colorEDist_iff.mpr fun y hy ↦ ?_) (le_colorEDist_iff.mpr fun y hy ↦ ?_)
    · rw [← hd y (fun h ↦ hi (h ▸ hy)) (fun h ↦ hiz (h ▸ hy))]; exact colorEDist_le_edist_of_eq hy
    · rw [hd y (fun h ↦ hi (h ▸ hy)) (fun h ↦ hiz (h ▸ hy))]; exact colorEDist_le_edist_of_eq hy

/-- Connected `dist` form of `ne_color_of_edist_eq`. -/
theorem ne_color_of_dist_eq (hG : G.Connected) {c : V → α} (hc : IsLocatingRainbowColoring G c)
    {w z : V} (hwz : w ≠ z) (hd : ∀ y : V, y ≠ w → y ≠ z → G.dist w y = G.dist z y) :
    c w ≠ c z :=
  ne_color_of_edist_eq hc hwz fun y hyw hyz ↦ by
    rw [← (hG w y).coe_dist_eq_edist, ← (hG z y).coe_dist_eq_edist, hd y hyw hyz]

/-- Every finite nonempty complete graph has `rvcl = Fintype.card V`. -/
@[simp] theorem rvcl_top [Fintype V] [Nonempty V] :
    rvcl (⊤ : SimpleGraph V) = Fintype.card V := by
  refine le_antisymm (Connected.rvcl_le_card connected_top)
    ((Connected.le_rvcl_iff connected_top).mpr fun m ⟨_, c, hc⟩ ↦ ?_)
  simpa using Fintype.card_le_of_injective c fun w z hcol ↦ by_contra fun hwz ↦
    ne_color_of_edist_eq hc hwz (fun y hyw hyz ↦ by
      rw [edist_top_of_ne hyw.symm, edist_top_of_ne hyz.symm]) hcol

private lemma exists_nonCutVertex_induced_p3 [Finite V] (hG : G.Connected) (hne_top : G ≠ ⊤) :
    ∃ u v w : V, ¬ G.IsCutVertex u ∧ G.Adj u v ∧ G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w := by
  classical
  cases nonempty_fintype V; have : Nonempty V := hG.nonempty
  have hex_nonadj : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra! hall
    exact hne_top (SimpleGraph.ext <| funext₂ fun x y ↦ propext ⟨G.ne_of_adj, hall x y⟩)
  obtain ⟨a, b, hab_ne, hab_nadj⟩ := hex_nonadj
  have hab_dist : 2 ≤ G.dist a b := hG.one_lt_dist_of_ne_of_not_adj hab_ne hab_nadj
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (G.dist a) Finset.univ_nonempty
  have hau_dist : 2 ≤ G.dist a u := hab_dist.trans (hu_max b (Finset.mem_univ b))
  have hu_not_cut : ¬ G.IsCutVertex u := by
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    rintro ⟨x, y, hxu, hyu, _, hsep⟩
    have hreach_avoid : ∀ z : V, z ≠ u → ∃ p : G.Walk a z, u ∉ p.support := fun z hzu ↦ by
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a z
      refine ⟨p, fun hu_mem ↦ ?_⟩
      have hdrop_pos : 0 < (p.dropUntil u hu_mem).length :=
        Walk.not_nil_iff_lt_length.mp fun hnil ↦ hzu (Walk.Nil.eq hnil).symm
      have hlen_eq : (p.takeUntil u hu_mem).length + (p.dropUntil u hu_mem).length = p.length := by
        simpa only [Walk.length_append] using congrArg Walk.length (p.take_spec hu_mem)
      have := dist_le (p.takeUntil u hu_mem); have := hu_max z (Finset.mem_univ z); omega
    obtain ⟨px, hpx⟩ := hreach_avoid x hxu; obtain ⟨py, hpy⟩ := hreach_avoid y hyu
    have hmem := hsep (px.reverse.append py)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
    exact hmem.elim hpx hpy
  have hua_dist : 2 ≤ G.dist u a := by rwa [SimpleGraph.dist_comm]
  obtain ⟨q, hq_len⟩ := hG.exists_walk_length_eq_dist u a
  have hq_path : q.IsPath := q.isPath_of_length_eq_dist hq_len
  cases q with
  | nil => rw [SimpleGraph.dist_self] at hua_dist; omega
  | @cons _ v _ huv q₁ =>
    cases q₁ with
    | nil => simp [Walk.length_cons] at hq_len; omega
    | @cons _ w _ hvw q₂ =>
      refine ⟨u, v, w, hu_not_cut, huv, hvw, fun h ↦ ?_, fun huw ↦ ?_⟩
      · have hnodup := hq_path.support_nodup; subst h; simp [Walk.support_cons] at hnodup
      · have hd_le := dist_le (Walk.cons huw q₂)
        simp only [Walk.length_cons] at hq_len hd_le; omega

/-- Every finite connected incomplete graph `G ≠ ⊤` of order `n ≥ 3` has `rvcl G ≤ n - 1`. -/
theorem rvcl_le_card_sub_one_of_ne_top [Fintype V] (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) (hne_top : G ≠ ⊤) : rvcl G ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨u, v, w, hu_not_cut, huv, hvw, hwu, hnadj_uw⟩ :=
    exists_nonCutVertex_induced_p3 hG hne_top
  have hvu : v ≠ u := G.ne_of_adj huv.symm; have hwv : w ≠ v := G.ne_of_adj hvw.symm
  let S : Finset V := (Finset.univ.erase u).erase v
  have hcard_S : S.card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
  let eS : S ≃ Fin (Fintype.card V - 2) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hcard_S])
  let zeroCol : Fin (Fintype.card V - 1) := ⟨0, by omega⟩
  let shiftCol : Fin (Fintype.card V - 2) → Fin (Fintype.card V - 1) := fun i ↦ ⟨i.1 + 1, by omega⟩
  let c : V → Fin (Fintype.card V - 1) := fun x ↦
    if hx : x ∈ S then shiftCol (eS ⟨x, hx⟩) else zeroCol
  have hmem_S_iff : ∀ x : V, x ∈ S ↔ x ≠ v ∧ x ≠ u := fun x ↦ by simp [S, Finset.mem_erase]
  have hc_ne_zero : ∀ x (hx : x ∈ S), c x ≠ zeroCol := fun x hx ↦ by
    simp [c, hx, shiftCol, zeroCol, Fin.ext_iff]
  have hinj_compl_u : Set.InjOn c {x : V | x ≠ u} := fun x hx y hy hxy ↦ by
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · simp only [c, hxS, hyS, dite_true, shiftCol, Fin.ext_iff, add_left_inj] at hxy
      exact congrArg Subtype.val (eS.injective (Fin.ext hxy))
    · exact (hc_ne_zero x hxS (hxy.trans (by simp [c, hyS]))).elim
    · exact (hc_ne_zero y hyS (hxy.symm.trans (by simp [c, hxS]))).elim
    · exact (by_contra fun hnv ↦ hxS ((hmem_S_iff x).mpr ⟨hnv, hx⟩)).trans
        (by_contra fun hnv ↦ hyS ((hmem_S_iff y).mpr ⟨hnv, hy⟩)).symm
  refine rvcl_le_of_hasLocatingRainbowColoring ⟨by omega, c, fun x y ↦ ?_, fun x y hcode ↦ ?_⟩
  · by_cases hxu : x = u
    · subst hxu; obtain ⟨p₀⟩ := hG x y
      exact ⟨p₀.bypass, p₀.bypass_isPath, Walk.IsPath.isRainbowVertexWalk_of_injOn
        p₀.bypass_isPath (hinj_compl_u.mono fun z hz ↦
          ((walk_mem_internalVertices_iff_of_isPath p₀.bypass_isPath).mp hz).2.1)⟩
    · by_cases hyu : y = u
      · subst hyu; obtain ⟨p₀⟩ := hG x y
        exact ⟨p₀.bypass, p₀.bypass_isPath, Walk.IsPath.isRainbowVertexWalk_of_injOn
          p₀.bypass_isPath (hinj_compl_u.mono fun z hz ↦
            ((walk_mem_internalVertices_iff_of_isPath p₀.bypass_isPath).mp hz).2.2)⟩
      · obtain ⟨p₀, hp₀⟩ :=
          (hG x y).exists_walk_notMem_support_of_not_isCutVertex hu_not_cut hxu hyu
        have hsub : {z : V | z ∈ p₀.bypass.internalVertices} ⊆ {z : V | z ≠ u} := fun z hz hzu ↦ by
          subst hzu; exact hp₀ (p₀.support_bypass_subset_support
            ((walk_mem_internalVertices_iff_of_isPath p₀.bypass_isPath).mp hz).1)
        exact ⟨p₀.bypass, p₀.bypass_isPath,
          Walk.IsPath.isRainbowVertexWalk_of_injOn p₀.bypass_isPath (hinj_compl_u.mono hsub)⟩
  · have hcol : c x = c y := eq_color_of_rainbowCode_eq hcode
    by_cases hxS : x ∈ S
    · have hyS : y ∈ S := by_contra fun hyS ↦ hc_ne_zero x hxS (hcol.trans (by simp [c, hyS]))
      exact hinj_compl_u ((hmem_S_iff x).mp hxS).2 ((hmem_S_iff y).mp hyS).2 hcol
    · have hyS : y ∉ S := fun hyS ↦ hc_ne_zero y hyS (hcol.symm.trans (by simp [c, hxS]))
      have hwS : w ∈ S := (hmem_S_iff w).mpr ⟨hwv, hwu⟩
      have hpre_w : c ⁻¹' {c w} = {w} := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun hzw ↦ ?_, fun hzw ↦ hzw ▸ rfl⟩
        have hzS : z ∈ S := by_contra fun hzS ↦ hc_ne_zero w hwS (hzw.symm.trans (by simp [c, hzS]))
        exact hinj_compl_u ((hmem_S_iff z).mp hzS).2 hwu hzw
      have heq_w : G.edist x w = G.edist y w := by
        simpa [rainbowCode_apply, colorEDist, hpre_w] using congrFun hcode (c w)
      have hvw_edist : G.edist v w = 1 := edist_eq_one_iff_adj.mpr hvw
      have huw_ne : G.edist u w ≠ 1 := edist_eq_one_iff_adj.not.mpr hnadj_uw
      have hor : ∀ z ∉ S, z = u ∨ z = v := fun z hz ↦
        if hzu : z = u then Or.inl hzu else Or.inr (by_contra fun hzv ↦ hz ((hmem_S_iff z).mpr
          ⟨hzv, hzu⟩))
      rcases hor x hxS with rfl | rfl <;> rcases hor y hyS with rfl | rfl
      · rfl
      · exact (huw_ne (heq_w.trans hvw_edist)).elim
      · exact (huw_ne (heq_w.symm.trans hvw_edist)).elim
      · rfl

/-- For a connected graph `G` of order `n ≥ 3`, `rvcl G = n` iff `G = ⊤`. -/
theorem rvcl_eq_card_iff_eq_top [Fintype V] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    rvcl G = Fintype.card V ↔ G = ⊤ := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ rvcl_top⟩
  have := rvcl_le_card_sub_one_of_ne_top hG hn hne; omega

/-- For a connected graph `G` of order `n ≥ 3`, `rvcl G = n` iff `G` is isomorphic to
`completeGraph (Fin n)`. -/
theorem rvcl_eq_card_iff_nonempty_iso_completeGraph [Fintype V] (hG : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    rvcl G = Fintype.card V ↔ Nonempty (G ≃g completeGraph (Fin (Fintype.card V))) := by
  rw [rvcl_eq_card_iff_eq_top hG hn]
  refine ⟨fun h ↦ h ▸ ⟨Iso.completeGraph (Fintype.equivFin V)⟩, fun ⟨e⟩ ↦ ?_⟩
  ext x y; simp only [top_adj]; exact ⟨G.ne_of_adj, fun hxy ↦ e.map_adj_iff.mp (e.injective.ne hxy)⟩

/-- Lower bound `t + 1 ≤ rvcl G` from two distinct equidistant cliques `A ≠ B` of size `t`. -/
theorem le_rvcl_of_clique_equidistant [Finite V] (hG : G.Connected) {A B : Set V} (hAB : A ≠ B)
    (hA_clique : G.IsClique A) (hB_clique : G.IsClique B)
    (hA_eq : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∉ A, G.dist x z = G.dist y z)
    (hB_eq : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∉ B, G.dist x z = G.dist y z)
    {t : ℕ} (hA_card : A.ncard = t) (hB_card : B.ncard = t) : t + 1 ≤ rvcl G := by
  classical
  cases nonempty_fintype V
  have ht_pos : 1 ≤ t := by
    by_contra ht0; have ht_zero : t = 0 := by omega
    exact hAB (((Set.ncard_eq_zero (s := A)).mp (hA_card.trans ht_zero)).trans
      ((Set.ncard_eq_zero (s := B)).mp (hB_card.trans ht_zero)).symm)
  by_contra! hlt
  obtain ⟨_, c, hc⟩ := (Connected.rvcl_le_iff hG).mp (by omega : rvcl G ≤ t)
  have hcode_clique : ∀ S : Set V, G.IsClique S →
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∉ S, G.dist x z = G.dist y z) → S.ncard = t →
      Function.Bijective (fun x : S ↦ c x.1) ∧
        ∀ x ∈ S, ∀ i : Fin t, rainbowCode G c x i = if c x = i then 0 else 1 := by
    intro S hS_cl hS_eq hS_card
    have hinj_S : Function.Injective (fun x : S ↦ c x.1) := fun ⟨x, hx⟩ ⟨y, hy⟩ hcol ↦
      by_contra fun hxy ↦ ne_color_of_dist_eq hG hc (fun h ↦ hxy (Subtype.ext h))
        (fun z hzx hzy ↦ if hzS : z ∈ S then
          (dist_eq_one_iff_adj.mpr (hS_cl hx hzS hzx.symm)).trans
            (dist_eq_one_iff_adj.mpr (hS_cl hy hzS hzy.symm)).symm
        else hS_eq x hx y hy z hzS) hcol
    have hcard_coe : Fintype.card S = Fintype.card (Fin t) := by
      rw [Fintype.card_fin, ← hS_card, Set.ncard_eq_toFinset_card' S]; simp
    have hbij_S := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_S, hcard_coe⟩
    refine ⟨hbij_S, fun x hx i ↦ ?_⟩
    by_cases hxi : c x = i
    · simp [hxi]
    · simp only [hxi, ite_false, rainbowCode_apply]
      obtain ⟨⟨w, hw⟩, hcw⟩ := hbij_S.2 i
      exact (colorEDist_eq_one_iff_exists_adj hxi).mpr ⟨w, hcw, hS_cl hx hw fun h ↦ hxi (h ▸ hcw)⟩
  obtain ⟨_, hcodeA⟩ := hcode_clique A hA_clique hA_eq hA_card
  obtain ⟨hbijB, hcodeB⟩ := hcode_clique B hB_clique hB_eq hB_card
  obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp fun hsub : A ⊆ B ↦
    hAB (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite B))
  obtain ⟨⟨y, hyB⟩, hcy⟩ := hbijB.2 (c x); change c y = c x at hcy
  exact (fun h : x = y ↦ hxB (h ▸ hyB))
    (hc.2 (funext fun i ↦ by rw [hcodeA x hxA i, hcodeB y hyB i, hcy]))

/-- Disjoint-set corollary of `le_rvcl_of_clique_equidistant` (valid for all `t : ℕ`). -/
theorem le_rvcl_of_disjoint_clique_equidistant [Finite V] (hG : G.Connected) {A B : Set V}
    (hdisj : Disjoint A B) (hA_clique : G.IsClique A) (hB_clique : G.IsClique B)
    (hA_eq : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∉ A, G.dist x z = G.dist y z)
    (hB_eq : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∉ B, G.dist x z = G.dist y z)
    {t : ℕ} (hA_card : A.ncard = t) (hB_card : B.ncard = t) : t + 1 ≤ rvcl G := by
  by_cases ht : t = 0
  · subst ht; simpa using Connected.one_le_rvcl hG
  · obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := A) (by omega)
    exact le_rvcl_of_clique_equidistant hG (by rintro rfl; exact hdisj.le_bot ⟨hx, hx⟩)
      hA_clique hB_clique hA_eq hB_eq hA_card hB_card

end PreliminaryBounds

/-! ### 4. Edge Corona $G \diamond H$ and Its Structural API -/

section EdgeCorona

variable {V V' W W' α : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {H : SimpleGraph W} {H' : SimpleGraph W'}

/-- The **edge corona** `edgeCorona G H` ($G \diamond H$) on `V ⊕ (G.edgeSet × W)`. -/
def edgeCorona (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V ⊕ (G.edgeSet × W)) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr p => u ∈ p.1.1
    | .inr p, .inl u => u ∈ p.1.1
    | .inr p, .inr q => p.1 = q.1 ∧ H.Adj p.2 q.2
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inl _, .inr _ => id
    | .inr _, .inl _ => id
    | .inr _, .inr _ => fun ⟨he, hw⟩ ↦ ⟨he.symm, H.adj_symm hw⟩
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inr p => fun ⟨_, hw⟩ ↦ H.loopless.irrefl p.2 hw

/-- Definitional unfolding of adjacency in `edgeCorona`. -/
lemma edgeCorona_def (G : SimpleGraph V) (H : SimpleGraph W) :
    (edgeCorona G H).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr p => u ∈ p.1.1
      | .inr p, .inl u => u ∈ p.1.1
      | .inr p, .inr q => p.1 = q.1 ∧ H.Adj p.2 q.2 := rfl

@[simp, grind =] theorem edgeCorona_adj_inl_inl {u v : V} :
    (edgeCorona G H).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl
@[simp, grind =] theorem edgeCorona_adj_inl_inr {u : V} {p : G.edgeSet × W} :
    (edgeCorona G H).Adj (.inl u) (.inr p) ↔ u ∈ p.1.1 := Iff.rfl
@[simp, grind =] theorem edgeCorona_adj_inr_inl {p : G.edgeSet × W} {u : V} :
    (edgeCorona G H).Adj (.inr p) (.inl u) ↔ u ∈ p.1.1 := Iff.rfl
@[simp, grind =] theorem edgeCorona_adj_inr_inr {p q : G.edgeSet × W} :
    (edgeCorona G H).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ H.Adj p.2 q.2 := Iff.rfl

/-- Decidability of adjacency in `edgeCorona G H`. -/
instance instDecidableRelEdgeCoronaAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (edgeCorona G H).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl u, .inr p => inferInstanceAs <| Decidable (u ∈ p.1.1)
  | .inr p, .inl u => inferInstanceAs <| Decidable (u ∈ p.1.1)
  | .inr p, .inr q => inferInstanceAs <| Decidable (p.1 = q.1 ∧ H.Adj p.2 q.2)

/-- Canonical induced graph embedding of `G` into `edgeCorona G H`. -/
def coreEmbedding (G : SimpleGraph V) (H : SimpleGraph W) : G ↪g edgeCorona G H where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp] theorem coreEmbedding_apply (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    coreEmbedding G H u = .inl u := rfl

/-- Canonical induced graph embedding of the flare copy of `H` indexed by `e : G.edgeSet`. -/
def flareEmbedding (G : SimpleGraph V) (H : SimpleGraph W) (e : G.edgeSet) :
    H ↪g edgeCorona G H where
  toFun := Sum.inr ∘ Prod.mk e
  inj' := Sum.inr_injective.comp (Prod.mk_right_injective e)
  map_rel_iff' {_ _} := by simp [Function.Embedding.coeFn_mk]

@[simp] theorem flareEmbedding_apply (G : SimpleGraph V) (H : SimpleGraph W) (e : G.edgeSet)
    (w : W) : flareEmbedding G H e w = .inr (e, w) := rfl

/-- Congruence isomorphism `edgeCorona G H ≃g edgeCorona G' H'`. -/
def edgeCoronaCongr (f₁ : G ≃g G') (f₂ : H ≃g H') :
    edgeCorona G H ≃g edgeCorona G' H' where
  toEquiv := f₁.toEquiv.sumCongr (f₁.mapEdgeSet.prodCongr f₂.toEquiv)
  map_rel_iff' {x y} := by
    cases x with
    | inl u =>
      cases y with
      | inl v => exact f₁.map_adj_iff
      | inr p =>
        rcases p with ⟨⟨e, he⟩, w⟩; induction e using Sym2.ind with
        | _ a b => simp [Iso.mapEdgeSet, Hom.mapEdgeSet, f₁.injective.eq_iff]
    | inr p =>
      rcases p with ⟨⟨e₁, he₁⟩, w₁⟩; cases y with
      | inl u =>
        induction e₁ using Sym2.ind with
        | _ a b => simp [Iso.mapEdgeSet, Hom.mapEdgeSet, f₁.injective.eq_iff]
      | inr q =>
        rcases q with ⟨e₂, w₂⟩
        change (f₁.mapEdgeSet ⟨e₁, he₁⟩ = f₁.mapEdgeSet e₂ ∧ H'.Adj (f₂ w₁) (f₂ w₂)) ↔
          (⟨e₁, he₁⟩ = e₂ ∧ H.Adj w₁ w₂)
        rw [f₁.mapEdgeSet.injective.eq_iff, f₂.map_adj_iff]

@[simp] theorem edgeCoronaCongr_apply_inl (f₁ : G ≃g G') (f₂ : H ≃g H') (u : V) :
    edgeCoronaCongr f₁ f₂ (.inl u) = .inl (f₁ u) := rfl
@[simp] theorem edgeCoronaCongr_apply_inr (f₁ : G ≃g G') (f₂ : H ≃g H') (e : G.edgeSet) (w : W) :
    edgeCoronaCongr f₁ f₂ (.inr (e, w)) = .inr (f₁.mapEdgeSet e, f₂ w) := rfl

/-- Vertex count of `edgeCorona G H` in terms of `G.edgeFinset.card`. -/
theorem card_vert_edgeCorona [Fintype V] [Fintype W] [Fintype G.edgeSet] :
    Fintype.card (V ⊕ (G.edgeSet × W)) =
      Fintype.card V + G.edgeFinset.card * Fintype.card W := by
  rw [Fintype.card_sum, Fintype.card_prod, edgeFinset_card]

/-- Vertex count of `edgeCorona G H` in terms of `G.edgeSet.ncard`. -/
theorem card_vert_edgeCorona_ncard [Fintype V] [Fintype W] :
    Nat.card (V ⊕ (G.edgeSet × W)) =
      Fintype.card V + G.edgeSet.ncard * Fintype.card W := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
    Set.ncard_eq_toFinset_card' G.edgeSet]; simp

private lemma exists_mem_edge (e : G.edgeSet) : ∃ u : V, u ∈ e.1 := by
  rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

private lemma eq_or_adj_of_mem_edge {e : G.edgeSet} {u v : V} (hu : u ∈ e.1) (hv : v ∈ e.1) :
    u = v ∨ G.Adj u v := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he; simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hab
    · exact Or.inr hab.symm
    · exact Or.inl rfl

/-- If `G` is preconnected, then `edgeCorona G H` is preconnected for every graph `H`. -/
theorem edgeCorona_preconnected (hG : G.Preconnected) (H : SimpleGraph W) :
    (edgeCorona G H).Preconnected := by
  have hreach_core : ∀ x : V ⊕ (G.edgeSet × W),
      ∃ u : V, (edgeCorona G H).Reachable x (.inl u) := by
    rintro (u | ⟨e, w⟩)
    · exact ⟨u, Reachable.refl _⟩
    · obtain ⟨u, hu⟩ := exists_mem_edge e; exact ⟨u, Adj.reachable (edgeCorona_adj_inr_inl.mpr hu)⟩
  intro x y; obtain ⟨u, hx⟩ := hreach_core x; obtain ⟨v, hy⟩ := hreach_core y; obtain ⟨p⟩ := hG u v
  exact hx.trans ((p.map (coreEmbedding G H).toHom).reachable.trans hy.symm)

/-- If `G` is connected, then `edgeCorona G H` is connected for every graph `H`. -/
theorem edgeCorona_connected (hG : G.Connected) (H : SimpleGraph W) :
    (edgeCorona G H).Connected := by
  have : Nonempty V := hG.nonempty
  have : Nonempty (V ⊕ (G.edgeSet × W)) := ⟨.inl (Classical.arbitrary V)⟩
  exact ⟨edgeCorona_preconnected hG.preconnected H⟩

private noncomputable def coreProj (G : SimpleGraph V) :
    V ⊕ (G.edgeSet × W) → V
  | .inl u => u
  | .inr p => (exists_mem_edge p.1).choose

private lemma coreProj_inr_mem (p : G.edgeSet × W) : coreProj G (.inr p) ∈ p.1.1 :=
  (exists_mem_edge p.1).choose_spec

private lemma coreProj_eq_or_adj {x y : V ⊕ (G.edgeSet × W)}
    (hxy : (edgeCorona G H).Adj x y) :
    coreProj G x = coreProj G y ∨ G.Adj (coreProj G x) (coreProj G y) := by
  cases x with
  | inl u =>
    cases y with
    | inl v => exact Or.inr (edgeCorona_adj_inl_inl.mp hxy)
    | inr p => exact eq_or_adj_of_mem_edge (edgeCorona_adj_inl_inr.mp hxy) (coreProj_inr_mem p)
  | inr p =>
    cases y with
    | inl v => exact eq_or_adj_of_mem_edge (coreProj_inr_mem p) (edgeCorona_adj_inr_inl.mp hxy)
    | inr q => exact Or.inl (by simp [coreProj, (edgeCorona_adj_inr_inr.mp hxy).1])

private noncomputable def retractCoreWalk :
    ∀ {x y : V ⊕ (G.edgeSet × W)}, (edgeCorona G H).Walk x y →
      G.Walk (coreProj G x) (coreProj G y)
  | _, _, .nil => .nil
  | _, _, .cons h q => by
    classical
    exact if heq : coreProj G _ = coreProj G _ then (retractCoreWalk q).copy heq.symm rfl
      else .cons ((coreProj_eq_or_adj h).resolve_left heq) (retractCoreWalk q)

private lemma support_retractCoreWalk_subset :
    ∀ {x y : V ⊕ (G.edgeSet × W)} (p : (edgeCorona G H).Walk x y) {z : V},
      z ∈ (retractCoreWalk p).support → ∃ w ∈ p.support, coreProj G w = z
  | x, _, .nil, z, hz => by
    rw [retractCoreWalk, Walk.mem_support_nil_iff] at hz
    exact ⟨x, Walk.start_mem_support _, hz.symm⟩
  | x, _, .cons h q, z, hz => by
    simp only [retractCoreWalk] at hz; split_ifs at hz with heq
    · rw [Walk.support_copy] at hz
      obtain ⟨w, hw, hwz⟩ := support_retractCoreWalk_subset q hz
      exact ⟨w, List.mem_cons_of_mem x hw, hwz⟩
    · rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨x, Walk.start_mem_support _, rfl⟩
      · obtain ⟨w, hw, hwz⟩ := support_retractCoreWalk_subset q hz
        exact ⟨w, List.mem_cons_of_mem x hw, hwz⟩

private lemma exit_flare_walk {e : G.edgeSet} {x y : V ⊕ (G.edgeSet × W)}
    (q : (edgeCorona G H).Walk x y) (hx : ∃ w', x = .inr (e, w')) (hy : ∃ v, y = .inl v) :
    ∃ b ∈ e.1, .inl b ∈ q.support := by
  induction q with
  | nil => rcases hx with ⟨_, rfl⟩; rcases hy with ⟨_, hy⟩; cases hy
  | @cons _ t _ hxt q' ih =>
    rcases hx with ⟨_, rfl⟩; cases t with
    | inl b =>
      exact ⟨b, edgeCorona_adj_inr_inl.mp hxt, List.mem_cons_of_mem _ (Walk.start_mem_support q')⟩
    | inr p' =>
      rcases p' with ⟨e', w'⟩; have he : e = e' := (edgeCorona_adj_inr_inr.mp hxt).1; subst he
      obtain ⟨b, hb, hmem⟩ := ih ⟨w', rfl⟩ hy; exact ⟨b, hb, List.mem_cons_of_mem _ hmem⟩

private lemma mem_support_inl_of_mem_flare_of_isPath {u v : V}
    {p : (edgeCorona G H).Walk (.inl u) (.inl v)} (hp : p.IsPath)
    {e : G.edgeSet} {w : W} (hmem : .inr (e, w) ∈ p.support) {a : V} (ha : a ∈ e.1) :
    .inl a ∈ p.support := by
  classical
  obtain ⟨q, r, _, _, hqr⟩ := hp.mem_support_iff_exists_append.mp hmem
  obtain ⟨b₁, hb₁, hb₁_rev⟩ := exit_flare_walk q.reverse ⟨w, rfl⟩ ⟨u, rfl⟩
  rw [Walk.support_reverse, List.mem_reverse] at hb₁_rev
  obtain ⟨b₂, hb₂, hb₂_r⟩ := exit_flare_walk r ⟨w, rfl⟩ ⟨v, rfl⟩
  have hb_ne : b₁ ≠ b₂ := fun hbeq ↦ by
    subst hbeq; exact (hqr ▸ hp).ne_of_mem_support_of_append Sum.inl_ne_inr hb₁_rev hb₂_r rfl
  have ha_eq : a = b₁ ∨ a = b₂ := by
    rcases e with ⟨e₀, _⟩; induction e₀ using Sym2.ind with
    | _ c d =>
      simp only [Sym2.mem_iff] at ha hb₁ hb₂
      rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
      · exact (hb_ne rfl).elim
      · exact ha
      · exact ha.symm
      · exact (hb_ne rfl).elim
  rw [hqr, Walk.mem_support_append_iff]
  exact ha_eq.elim (fun h ↦ Or.inl (h ▸ hb₁_rev)) (fun h ↦ Or.inr (h ▸ hb₂_r))

/-- **Core path retraction**: every simple path in `edgeCorona G H` between `.inl u` and `.inl v`
retracts to a simple path in `G` whose internal vertices appear via `Sum.inl`. -/
theorem exists_core_isPath_mem_internalVertices {u v : V}
    {p : (edgeCorona G H).Walk (.inl u) (.inl v)} (hp : p.IsPath) :
    ∃ q : G.Walk u v, q.IsPath ∧ ∀ z ∈ q.internalVertices, .inl z ∈ p.internalVertices := by
  classical
  let q₀ : G.Walk u v := retractCoreWalk p
  refine ⟨q₀.bypass, q₀.bypass_isPath, fun z hz ↦ ?_⟩
  have ⟨hz_sup, hzu, hzv⟩ := (walk_mem_internalVertices_iff_of_isPath q₀.bypass_isPath).mp hz
  obtain ⟨w, hw_sup, hw_proj⟩ :=
    support_retractCoreWalk_subset p (q₀.support_bypass_subset_support hz_sup)
  have hinl_sup : .inl z ∈ p.support := by
    cases w with
    | inl z' => change z' = z at hw_proj; exact hw_proj ▸ hw_sup
    | inr ew =>
      exact mem_support_inl_of_mem_flare_of_isPath (e := ew.1) (w := ew.2) hp hw_sup
        (hw_proj ▸ coreProj_inr_mem ew)
  exact (walk_mem_internalVertices_iff_of_isPath hp).mpr
    ⟨hinl_sup, fun h ↦ hzu (Sum.inl.inj h), fun h ↦ hzv (Sum.inl.inj h)⟩

/-- Core rainbow restriction: if `c` is a rainbow vertex coloring of `edgeCorona G H`, then
`c ∘ Sum.inl` is a rainbow vertex coloring of `G`. -/
theorem IsRainbowVertexColoring.core {c : V ⊕ (G.edgeSet × W) → α}
    (hc : IsRainbowVertexColoring (edgeCorona G H) c) :
    IsRainbowVertexColoring G (c ∘ Sum.inl) := fun u v ↦ by
  obtain ⟨p, hp, hrp⟩ := hc (.inl u) (.inl v)
  obtain ⟨q, hq, hsub⟩ := exists_core_isPath_mem_internalVertices hp
  have hinj_p := (List.nodup_map_iff_inj_on
    (hp.support_nodup.tail.sublist (List.dropLast_sublist _))).mp hrp
  exact ⟨q, hq, Walk.IsPath.isRainbowVertexWalk_of_injOn hq fun x hx y hy hxy ↦
    Sum.inl.inj (hinj_p (.inl x) (hsub x hx) (.inl y) (hsub y hy) hxy)⟩

private def embedCoreWalk : ∀ {u v : V}, G.Walk u v → (edgeCorona G H).Walk (.inl u) (.inl v)
  | _, _, .nil => .nil
  | _, _, .cons h q => .cons (edgeCorona_adj_inl_inl.mpr h) (embedCoreWalk q)

private lemma mem_range_inl_of_mem_embedCoreWalk :
    ∀ {u v : V} (q : G.Walk u v) {z : V ⊕ (G.edgeSet × W)},
      z ∈ (embedCoreWalk (H := H) q).support →
      z ∈ Set.range (Sum.inl : V → V ⊕ (G.edgeSet × W))
  | u, _, .nil, z, hz => by rw [embedCoreWalk, Walk.mem_support_nil_iff] at hz; exact ⟨u, hz.symm⟩
  | u, _, .cons _ q, z, hz => by
    rw [embedCoreWalk, Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ ⟨u, h.symm⟩) (mem_range_inl_of_mem_embedCoreWalk q)

/-- Core rainbow lifting: if `G` is preconnected and `c ∘ Sum.inl` is injective on `V`, then `c` is
a rainbow vertex coloring of `edgeCorona G H`. -/
theorem isRainbowVertexColoring_edgeCorona_of_injective_inl
    (hG : G.Preconnected) {c : V ⊕ (G.edgeSet × W) → α}
    (hinj : Function.Injective (c ∘ Sum.inl)) :
    IsRainbowVertexColoring (edgeCorona G H) c := by
  classical
  have hinj_core : Set.InjOn c (Set.range (Sum.inl : V → V ⊕ (G.edgeSet × W))) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab; exact congrArg Sum.inl (hinj hab)
  rw [isRainbowVertexColoring_iff_of_ne_of_not_adj]
  intro x y _ _
  suffices ∃ p : (edgeCorona G H).Walk x y, p.IsPath ∧
      ∀ z ∈ p.internalVertices, z ∈ Set.range (Sum.inl : V → V ⊕ (G.edgeSet × W)) by
    obtain ⟨p, hp_path, hp⟩ := this
    exact ⟨p, hp_path, Walk.IsPath.isRainbowVertexWalk_of_injOn hp_path (hinj_core.mono hp)⟩
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      obtain ⟨q⟩ := hG u v; let p₀ := embedCoreWalk (H := H) q
      exact ⟨p₀.bypass, p₀.bypass_isPath, fun z hz ↦ mem_range_inl_of_mem_embedCoreWalk q
        (p₀.support_bypass_subset_support
          ((walk_mem_internalVertices_iff_of_isPath p₀.bypass_isPath).mp hz).1)⟩
    | inr ew =>
      obtain ⟨a, ha⟩ := exists_mem_edge ew.1; obtain ⟨q⟩ := hG u a
      let p₀ := (embedCoreWalk (H := H) q).concat (edgeCorona_adj_inl_inr.mpr ha)
      refine ⟨p₀.bypass, p₀.bypass_isPath, fun z hz ↦ ?_⟩
      have ⟨hz_sup, _, hzy⟩ := (walk_mem_internalVertices_iff_of_isPath p₀.bypass_isPath).mp hz
      have hsup := p₀.support_bypass_subset_support hz_sup
      dsimp only [p₀] at hsup; rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hsup
      exact mem_range_inl_of_mem_embedCoreWalk q (hsup.resolve_right hzy)
  | inr ew₁ =>
    cases y with
    | inl v =>
      obtain ⟨a, ha⟩ := exists_mem_edge ew₁.1; obtain ⟨q⟩ := hG a v
      let p₀ := Walk.cons (edgeCorona_adj_inr_inl.mpr ha) (embedCoreWalk (H := H) q)
      refine ⟨p₀.bypass, p₀.bypass_isPath, fun z hz ↦ ?_⟩
      have ⟨hz_sup, hzx, _⟩ := (walk_mem_internalVertices_iff_of_isPath p₀.bypass_isPath).mp hz
      have hsup := p₀.support_bypass_subset_support hz_sup
      dsimp only [p₀] at hsup; rw [Walk.support_cons, List.mem_cons] at hsup
      exact mem_range_inl_of_mem_embedCoreWalk q (hsup.resolve_left hzx)
    | inr ew₂ =>
      obtain ⟨a₁, ha₁⟩ := exists_mem_edge ew₁.1; obtain ⟨a₂, ha₂⟩ := exists_mem_edge ew₂.1
      obtain ⟨q⟩ := hG a₁ a₂
      let p₀ := Walk.cons (edgeCorona_adj_inr_inl.mpr ha₁)
        ((embedCoreWalk (H := H) q).concat (edgeCorona_adj_inl_inr.mpr ha₂))
      refine ⟨p₀.bypass, p₀.bypass_isPath, fun z hz ↦ ?_⟩
      have ⟨hz_sup, hzx, hzy⟩ := (walk_mem_internalVertices_iff_of_isPath p₀.bypass_isPath).mp hz
      have hsup := p₀.support_bypass_subset_support hz_sup
      dsimp only [p₀] at hsup; rw [Walk.support_cons, List.mem_cons] at hsup
      have hsup2 := hsup.resolve_left hzx
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hsup2
      exact mem_range_inl_of_mem_embedCoreWalk q (hsup2.resolve_right hzy)

private lemma shortcut_flare_walk {e : G.edgeSet} (a : W) {x z : V ⊕ (G.edgeSet × W)}
    (q : (edgeCorona G H).Walk x z) (hz : ∀ w : W, z ≠ .inr (e, w))
    (hx : ∃ w : W, x = .inr (e, w)) :
    ∃ r : (edgeCorona G H).Walk (.inr (e, a)) z, r.length ≤ q.length := by
  induction q with
  | nil => rcases hx with ⟨w, rfl⟩; exact (hz w rfl).elim
  | @cons _ y _ hxy q' ih =>
    rcases hx with ⟨_, rfl⟩; cases y with
    | inl u =>
      exact ⟨Walk.cons (edgeCorona_adj_inr_inl.mpr ((edgeCorona_adj_inr_inl (H := H)).mp hxy)) q',
        by simp⟩
    | inr ew' =>
      rcases ew' with ⟨e', w'⟩; have he : e = e' := (edgeCorona_adj_inr_inr.mp hxy).1; subst he
      obtain ⟨r, hr⟩ := ih hz ⟨w', rfl⟩; exact ⟨r, hr.trans (Nat.le_succ _)⟩

/-- Vertices in the same flare `{e} × W` have equal extended distances to every vertex outside
`{e} × W` in `edgeCorona G H`. -/
theorem edist_edgeCorona_inr_eq_of_notMem_flare (e : G.edgeSet) (w₁ w₂ : W)
    {z : V ⊕ (G.edgeSet × W)} (hz : ∀ w : W, z ≠ .inr (e, w)) :
    (edgeCorona G H).edist (.inr (e, w₁)) z = (edgeCorona G H).edist (.inr (e, w₂)) z := by
  suffices ∀ a b : W,
      (edgeCorona G H).edist (.inr (e, a)) z ≤ (edgeCorona G H).edist (.inr (e, b)) z from
    le_antisymm (this w₁ w₂) (this w₂ w₁)
  intro a b; refine le_iInf fun p ↦ ?_
  obtain ⟨r, hr⟩ := shortcut_flare_walk a p hz ⟨b, rfl⟩
  exact (edist_le r).trans (Nat.cast_le.mpr hr)

/-- Connected `dist` version of `edist_edgeCorona_inr_eq_of_notMem_flare`. -/
theorem dist_edgeCorona_inr_eq_of_notMem_flare (hG : G.Connected) (e : G.edgeSet) (w₁ w₂ : W)
    {z : V ⊕ (G.edgeSet × W)} (hz : ∀ w : W, z ≠ .inr (e, w)) :
    (edgeCorona G H).dist (.inr (e, w₁)) z = (edgeCorona G H).dist (.inr (e, w₂)) z := by
  have hconn := edgeCorona_connected hG H
  exact Nat.cast_injective <| ((hconn _ z).coe_dist_eq_edist).trans <|
    (edist_edgeCorona_inr_eq_of_notMem_flare e w₁ w₂ hz).trans ((hconn _ z).coe_dist_eq_edist).symm

/-- Each flare `Set.range (flareEmbedding G (completeGraph W) e)` is a clique in
`edgeCorona G (completeGraph W)`. -/
theorem isClique_flare_completeGraph (G : SimpleGraph V) (W : Type*) (e : G.edgeSet) :
    (edgeCorona G (completeGraph W)).IsClique
      (Set.range (flareEmbedding G (completeGraph W) e)) := by
  rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne
  exact edgeCorona_adj_inr_inr.mpr ⟨rfl, fun h ↦ hne (congrArg _ h)⟩

/-- Closed pendant-flare set associated with a directed edge `huv : G.Adj u v`. -/
def pendantFlareSet (G : SimpleGraph V) (W : Type*) {u v : V} (huv : G.Adj u v) :
    Set (V ⊕ (G.edgeSet × W)) :=
  insert (.inl u)
    (Set.range (flareEmbedding G (completeGraph W) ⟨s(u, v), G.mem_edgeSet.mpr huv⟩))

/-- `pendantFlareSet G W huv` is a clique in `edgeCorona G (completeGraph W)`. -/
theorem isClique_pendantFlareSet {u v : V} (huv : G.Adj u v) :
    (edgeCorona G (completeGraph W)).IsClique (pendantFlareSet G W huv) := by
  rintro x (rfl | ⟨w₁, rfl⟩) y (rfl | ⟨w₂, rfl⟩) hne
  · exact (hne rfl).elim
  · exact edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left u v)
  · exact edgeCorona_adj_inr_inl.mpr (Sym2.mem_mk_left u v)
  · exact edgeCorona_adj_inr_inr.mpr ⟨rfl, fun h ↦ hne (congrArg _ h)⟩

/-- Cardinality of `pendantFlareSet G W huv`. -/
theorem ncard_pendantFlareSet [Fintype W] {u v : V} (huv : G.Adj u v) :
    (pendantFlareSet G W huv).ncard = Fintype.card W + 1 := by
  have hnot_mem : (.inl u : V ⊕ (G.edgeSet × W)) ∉
      Set.range (flareEmbedding G (completeGraph W) ⟨s(u, v), G.mem_edgeSet.mpr huv⟩) := by
    rintro ⟨w, hw⟩; cases hw
  rw [pendantFlareSet, Set.ncard_insert_of_notMem hnot_mem (Set.toFinite _),
    Set.ncard_range_of_injective (flareEmbedding G (completeGraph W) _).injective,
    Nat.card_eq_fintype_card, add_comm]

private lemma shortcut_pendantFlare_walk {u v : V} (huv : G.Adj u v)
    {a₀ s z : V ⊕ (G.edgeSet × W)}
    (hexit : ∀ a ∈ pendantFlareSet G W huv, ∀ b ∉ pendantFlareSet G W huv,
      (edgeCorona G (completeGraph W)).Adj a b → b = .inl v)
    (hv_adj : (edgeCorona G (completeGraph W)).Adj a₀ (.inl v))
    (q : (edgeCorona G (completeGraph W)).Walk s z)
    (hz : z ∉ pendantFlareSet G W huv) (hs : s ∈ pendantFlareSet G W huv) :
    ∃ r : (edgeCorona G (completeGraph W)).Walk a₀ z, r.length ≤ q.length := by
  induction q with
  | nil => exact (hz hs).elim
  | @cons s' t _ hst q' ih =>
    by_cases ht : t ∈ pendantFlareSet G W huv
    · obtain ⟨r, hr⟩ := ih hz ht; exact ⟨r, hr.trans (Nat.le_succ _)⟩
    · have htv := hexit s' hs t ht hst; subst htv; exact ⟨Walk.cons hv_adj q', by simp⟩

/-- If `u` is a leaf of `G` with unique neighbor `v`, then all vertices in `pendantFlareSet G W huv`
have equal extended distances to every vertex outside `pendantFlareSet G W huv`. -/
theorem edist_edgeCorona_pendantFlare_eq {u v : V} (hu : G.IsLeaf u) (huv : G.Adj u v)
    {x y z : V ⊕ (G.edgeSet × W)} (hx : x ∈ pendantFlareSet G W huv)
    (hy : y ∈ pendantFlareSet G W huv) (hz : z ∉ pendantFlareSet G W huv) :
    (edgeCorona G (completeGraph W)).edist x z =
      (edgeCorona G (completeGraph W)).edist y z := by
  let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
  have hexit : ∀ a ∈ pendantFlareSet G W huv, ∀ b ∉ pendantFlareSet G W huv,
      (edgeCorona G (completeGraph W)).Adj a b → b = .inl v := by
    rintro a (rfl | ⟨w, rfl⟩) b hb hadj
    · cases b with
      | inl b' => exact congrArg Sum.inl (hu.eq_of_adj (edgeCorona_adj_inl_inl.mp hadj) huv)
      | inr ew' =>
        rcases ew' with ⟨e', w'⟩; exfalso
        obtain ⟨b', hb'⟩ := Sym2.mem_iff_exists.mp (edgeCorona_adj_inl_inr.mp hadj)
        have hb'_eq : b' = v := hu.eq_of_adj (G.mem_edgeSet.mp (hb' ▸ e'.2)) huv
        have he_eq : e' = e := Subtype.ext (hb'.trans (congrArg (s(u, ·)) hb'_eq))
        subst he_eq; exact hb (Or.inr ⟨w', rfl⟩)
    · cases b with
      | inl b' =>
        rcases Sym2.mem_iff.mp (edgeCorona_adj_inr_inl.mp hadj) with rfl | rfl
        · exact (hb (Or.inl rfl)).elim
        · rfl
      | inr ew' =>
        rcases ew' with ⟨e', w'⟩; have he_eq : e = e' := (edgeCorona_adj_inr_inr.mp hadj).1
        subst he_eq; exact (hb (Or.inr ⟨w', rfl⟩)).elim
  have hv_adj : ∀ a ∈ pendantFlareSet G W huv,
      (edgeCorona G (completeGraph W)).Adj a (.inl v) := by
    rintro a (rfl | ⟨w, rfl⟩)
    · exact edgeCorona_adj_inl_inl.mpr huv
    · exact edgeCorona_adj_inr_inl.mpr (Sym2.mem_mk_right u v)
  suffices ∀ a ∈ pendantFlareSet G W huv, ∀ b ∈ pendantFlareSet G W huv,
      (edgeCorona G (completeGraph W)).edist a z ≤
        (edgeCorona G (completeGraph W)).edist b z from
    le_antisymm (this x hx y hy) (this y hy x hx)
  intro a ha b hb; refine le_iInf fun p ↦ ?_
  obtain ⟨r, hr⟩ := shortcut_pendantFlare_walk huv hexit (hv_adj a ha) p hz hb
  exact (edist_le r).trans (Nat.cast_le.mpr hr)

/-- Connected `dist` version of `edist_edgeCorona_pendantFlare_eq`. -/
theorem dist_edgeCorona_pendantFlare_eq (hG : G.Connected) {u v : V} (hu : G.IsLeaf u)
    (huv : G.Adj u v) {x y z : V ⊕ (G.edgeSet × W)} (hx : x ∈ pendantFlareSet G W huv)
    (hy : y ∈ pendantFlareSet G W huv) (hz : z ∉ pendantFlareSet G W huv) :
    (edgeCorona G (completeGraph W)).dist x z =
      (edgeCorona G (completeGraph W)).dist y z := by
  have hconn := edgeCorona_connected hG (completeGraph W)
  exact Nat.cast_injective <| ((hconn x z).coe_dist_eq_edist).trans <|
    (edist_edgeCorona_pendantFlare_eq hu huv hx hy hz).trans ((hconn y z).coe_dist_eq_edist).symm

private lemma mem_all_edge_of_card_eq_two [Fintype V] (hm : Fintype.card V = 2)
    (e : G.edgeSet) (u : V) : u ∈ e.1 := by
  classical
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with
  | _ a b =>
    have huniv : ({a, b} : Finset V) = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by rw [Finset.card_univ, hm,
        Finset.card_pair (G.ne_of_adj (G.mem_edgeSet.mp he))])
    have hu_mem : u ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ u
    rw [Finset.mem_insert, Finset.mem_singleton] at hu_mem; exact Sym2.mem_iff.mpr hu_mem

private lemma subsingleton_edgeSet_of_card_eq_two [Fintype V] (hm : Fintype.card V = 2) :
    Subsingleton G.edgeSet :=
  ⟨fun e₁ e₂ ↦ Subtype.ext (Sym2.ext fun u ↦
    ⟨fun _ ↦ mem_all_edge_of_card_eq_two hm e₂ u, fun _ ↦ mem_all_edge_of_card_eq_two hm e₁ u⟩)⟩

/-- When `G` is a connected graph of order `2`, `edgeCorona G (completeGraph W) = ⊤`. -/
theorem edgeCorona_completeGraph_eq_top_of_card_eq_two [Fintype V] (hG : G.Connected)
    (hm : Fintype.card V = 2) (W : Type*) : edgeCorona G (completeGraph W) = ⊤ := by
  classical
  have hall_adj : ∀ u v : V, u ≠ v → G.Adj u v := fun u v huv ↦ by
    obtain ⟨p⟩ := hG u v; have hle := p.bypass_isPath.support_nodup.length_le_card.trans hm.le
    cases hq : p.bypass with
    | nil => exact (huv rfl).elim
    | @cons _ a _ hua q₁ =>
      cases hq₁ : q₁ with
      | nil => exact hua
      | cons _ q₂ =>
        rw [hq, hq₁, Walk.support_cons, Walk.support_cons] at hle
        have := List.length_pos_iff.mpr (Walk.support_ne_nil q₂)
        simp only [List.length_cons] at hle; omega
  have := subsingleton_edgeSet_of_card_eq_two (G := G) hm
  ext x y; simp only [top_adj]; refine ⟨(edgeCorona G (completeGraph W)).ne_of_adj, fun hxy ↦ ?_⟩
  cases x with
  | inl u =>
    cases y with
    | inl v => exact edgeCorona_adj_inl_inl.mpr (hall_adj u v fun h ↦ hxy (congrArg Sum.inl h))
    | inr ew => exact edgeCorona_adj_inl_inr.mpr (mem_all_edge_of_card_eq_two hm ew.1 u)
  | inr ew₁ =>
    cases y with
    | inl v => exact edgeCorona_adj_inr_inl.mpr (mem_all_edge_of_card_eq_two hm ew₁.1 v)
    | inr ew₂ =>
      have he : ew₁.1 = ew₂.1 := Subsingleton.elim _ _
      refine edgeCorona_adj_inr_inr.mpr ⟨he, fun hw ↦ hxy ?_⟩
      cases ew₁; cases ew₂; simp only at he hw; subst he; subst hw; rfl

/-- Vertex count `Nat.card` of `edgeCorona G H` when `G` is a connected graph of order `2`. -/
theorem natCard_vert_edgeCorona_of_card_eq_two [Fintype V] [Fintype W]
    (hG : G.Connected) (hm : Fintype.card V = 2) :
    Nat.card (V ⊕ (G.edgeSet × W)) = Fintype.card W + 2 := by
  classical
  obtain ⟨u, v, huv_ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨p⟩ := hG u v
  have hex_edge : Nonempty G.edgeSet := by
    cases p with
    | nil => exact (huv_ne rfl).elim
    | @cons _ a _ hua _ => exact ⟨⟨s(u, a), G.mem_edgeSet.mpr hua⟩⟩
  have := subsingleton_edgeSet_of_card_eq_two (G := G) hm
  have hcard_edge : Fintype.card G.edgeSet = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨hex_edge.some, fun e ↦ Subsingleton.elim e _⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, hm, hcard_edge, one_mul,
    add_comm]

/-- Isomorphism `edgeCorona G (completeGraph W) ≃g completeGraph (Fin (Fintype.card W + 2))` when
`G` is a connected graph of order `2`. -/
noncomputable def edgeCoronaCompleteOfCardTwoIso [Fintype V] [Fintype W] (hG : G.Connected)
    (hm : Fintype.card V = 2) :
    edgeCorona G (completeGraph W) ≃g completeGraph (Fin (Fintype.card W + 2)) :=
  let eqv : V ⊕ (G.edgeSet × W) ≃ Fin (Fintype.card W + 2) :=
    Finite.equivFinOfCardEq (natCard_vert_edgeCorona_of_card_eq_two hG hm)
  { toEquiv := eqv
    map_rel_iff' := fun {x y} ↦ by
      rw [edgeCorona_completeGraph_eq_top_of_card_eq_two hG hm W]; simp [eqv.injective.eq_iff] }

end EdgeCorona

end Papers.arxiv_2410_09304
