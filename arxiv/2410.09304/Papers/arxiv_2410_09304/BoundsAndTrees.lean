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

public import Papers.arxiv_2410_09304.Defs
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# General Bounds and Tree Theorems for Edge Coronas

Formalization of Section 2.1 (General Lower and Upper Bounds) and Section 2.2 (Edge Corona of Trees
with Complete Graphs) from Ariestha Widyastuty Bustan, A. N. M. Salman, and Pritta Etriana Putri,
*The Locating Rainbow Connection Number of the Edge Corona of a Graph with a Complete Graph*
(`arXiv:2410.09304v1`), under standard Lean axioms.

## Main declarations

* `rvc_le_rvc_edgeCorona`: monotonicity $\mathrm{rvc}(G) \le \mathrm{rvc}(G \diamond H)$.
* `rvc_le_rvcl_edgeCorona`: lower bound $\mathrm{rvc}(G) \le \mathrm{rvcl}(G \diamond H)$.
* `le_rvcl_edgeCorona_completeGraph`: clique lower bound
  $n + 1 \le \mathrm{rvcl}(G \diamond K_n)$ for connected $G$ of order $m \ge 2$ and $n \ge 2$.
* `rvcl_edgeCorona_completeGraph_bounds`: general bounds
  $\max\{\mathrm{rvc}(G), n + 1\} \le \mathrm{rvcl}(G \diamond K_n) \le m + n + |E(G)| - 1$.
* `rvc_edgeCorona_isTree`: exact rainbow vertex connection number
  $\mathrm{rvc}(T \diamond H) = \mathrm{rvc}(T)$ for finite trees $T$.
* `rvcl_edgeCorona_isTree_completeGraph_bounds`: tree bounds
  $\max\{\mathrm{rvc}(T), n + 2\} \le \mathrm{rvcl}(T \diamond K_n) \le 2m + n - 2$.

## Source correspondence

All references correspond to compiled `advance.tex`
(`arXiv:2410.09304v1`):
* Section 2.1, Theorem 4 (`\label{Lemmarvc}`, lines 71--77): `rvc_le_rvc_edgeCorona`.
* Section 2.1, Equation (2) (`\label{eq2}`, lines 86--88): `rvc_le_rvcl_edgeCorona`.
* Section 2.1, Lemma 6 (`\label{batasbawah}`, lines 102--108): `le_rvcl_edgeCorona_completeGraph`.
* Section 2.1, Theorem 7 (`\label{batasumum}`, lines 115--121):
  `rvcl_edgeCorona_completeGraph_bounds`.
* Section 2.2, Theorem 8 (`\label{teotree}`, lines 158--164): `rvc_edgeCorona_isTree`.
* Section 2.2, Lemma 9 (`\label{lemmabatasumumpohon}`, lines 189--195):
  `rvcl_edgeCorona_isTree_completeGraph_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2410_09304

/-! ### 1. General Lower and Upper Bounds -/

section GeneralBounds

/-- Monotonicity of `rvc` under edge corona: `rvc G ≤ rvc (edgeCorona G H)` for finite `G`, `H`. -/
theorem rvc_le_rvc_edgeCorona {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    rvc G ≤ rvc (edgeCorona G H) := by
  rcases isEmpty_or_nonempty V with hemp | hne
  · have hemp' : IsEmpty (V ⊕ (G.edgeSet × W)) :=
      ⟨fun x ↦ x.elim hemp.false fun ew ↦ by
        rcases ew with ⟨⟨e, _⟩, _⟩
        induction e using Sym2.ind with | _ a _ => exact hemp.false a⟩
    have heq : {k : ℕ | HasRainbowVertexColoring G k} =
        {k : ℕ | HasRainbowVertexColoring (edgeCorona G H) k} := by
      ext k; simp only [Set.mem_ofPred_eq, hasRainbowVertexColoring_iff]
      refine and_congr_right fun hk ↦ ?_
      have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
      exact ⟨fun _ ↦ ⟨fun x ↦ hemp'.elim x, fun x ↦ hemp'.elim x⟩,
        fun _ ↦ ⟨fun x ↦ hemp.elim x, fun x ↦ hemp.elim x⟩⟩
    rw [rvc_def, rvc_def, heq]
  · by_cases hG : G.Connected
    · exact (Connected.le_rvc_iff (edgeCorona_connected hG H)).mpr fun m ⟨hm1, c, hc⟩ ↦
        rvc_le_of_hasRainbowVertexColoring ⟨hm1, c ∘ Sum.inl, hc.core⟩
    · have hemp_set : {k : ℕ | HasRainbowVertexColoring G k} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun k ⟨_, _, hc⟩ ↦ hG ⟨hc.preconnected⟩
      rw [rvc_def, hemp_set, Nat.sInf_empty]
      exact Nat.zero_le _

/-- Lower bound `rvc G ≤ rvcl (edgeCorona G H)` for finite connected `G` and finite `H`. -/
theorem rvc_le_rvcl_edgeCorona {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) :
    rvc G ≤ rvcl (edgeCorona G H) :=
  (rvc_le_rvc_edgeCorona G H).trans (rvc_le_rvcl (edgeCorona_connected hG H))

/-- Clique lower bound `Fintype.card W + 1 ≤ rvcl (edgeCorona G (completeGraph W))` for finite
connected `G` of order `≥ 2` and finite `W` of order `≥ 2`. -/
theorem le_rvcl_edgeCorona_completeGraph {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} (hG : G.Connected)
    (hm : 2 ≤ Fintype.card V) (hn : 2 ≤ Fintype.card W) :
    Fintype.card W + 1 ≤ rvcl (edgeCorona G (completeGraph W)) := by
  classical
  by_cases hm2 : Fintype.card V = 2
  · have hiso := edgeCoronaCompleteOfCardTwoIso (W := W) hG hm2
    rw [Iso.rvcl_eq hiso, rvcl_top, Fintype.card_fin]
    omega
  · have hm3 : 3 ≤ Fintype.card V := by omega
    have hcard_e := hG.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_e
    obtain ⟨e₁, e₂, he12⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card G.edgeSet)
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    let w₀ : W := Classical.arbitrary W
    let A := Set.range (flareEmbedding G (completeGraph W) e₁)
    let B := Set.range (flareEmbedding G (completeGraph W) e₂)
    have hAB : A ≠ B := fun h ↦ by
      have hmem : (.inr (e₁, w₀) : V ⊕ (G.edgeSet × W)) ∈ B := h ▸ ⟨w₀, rfl⟩
      rcases hmem with ⟨w', hw'⟩
      exact he12 (congrArg Prod.fst (Sum.inr.inj hw'.symm))
    refine le_rvcl_of_clique_equidistant (edgeCorona_connected hG (completeGraph W)) hAB
      (isClique_flare_completeGraph G W e₁) (isClique_flare_completeGraph G W e₂)
      ?_ ?_ ?_ ?_
    · rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ z hz
      exact dist_edgeCorona_inr_eq_of_notMem_flare hG e₁ w₁ w₂ fun w hzw ↦ hz ⟨w, hzw.symm⟩
    · rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ z hz
      exact dist_edgeCorona_inr_eq_of_notMem_flare hG e₂ w₁ w₂ fun w hzw ↦ hz ⟨w, hzw.symm⟩
    · rw [Set.ncard_range_of_injective (flareEmbedding G (completeGraph W) e₁).injective,
        Nat.card_eq_fintype_card]
    · rw [Set.ncard_range_of_injective (flareEmbedding G (completeGraph W) e₂).injective,
        Nat.card_eq_fintype_card]

private lemma two_le_edist_edgeCorona_inr_of_ne {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {e₁ e₂ : G.edgeSet} (he : e₁ ≠ e₂) (w₁ w₂ : W) :
    (2 : ℕ∞) ≤ (edgeCorona G H).edist (.inr (e₁, w₁)) (.inr (e₂, w₂)) := by
  have hne : (.inr (e₁, w₁) : V ⊕ (G.edgeSet × W)) ≠ .inr (e₂, w₂) :=
    fun h ↦ he (congrArg Prod.fst (Sum.inr.inj h))
  have hnadj : ¬ (edgeCorona G H).Adj (.inr (e₁, w₁)) (.inr (e₂, w₂)) :=
    fun h ↦ he (edgeCorona_adj_inr_inr.mp h).1
  exact Order.add_one_le_of_lt (lt_of_le_of_ne
    (Order.one_le_iff_ne_zero.mpr (edist_eq_zero_iff.not.mpr hne))
    (Ne.symm (edist_eq_one_iff_adj.not.mpr hnadj)))

private lemma edist_edgeCorona_inr_same_flare_le_one {V W : Type*} {G : SimpleGraph V}
    (e : G.edgeSet) (w₁ w₂ : W) :
    (edgeCorona G (completeGraph W)).edist (.inr (e, w₁)) (.inr (e, w₂)) ≤ 1 := by
  by_cases hw : w₁ = w₂
  · subst hw; simp
  · have hadj : (completeGraph W).Adj w₁ w₂ := hw
    exact (edist_eq_one_iff_adj.mpr
      ((edgeCorona_adj_inr_inr (p := (e, w₁)) (q := (e, w₂))).mpr ⟨rfl, hadj⟩)).le

/-- General lower and upper bounds on `rvcl (edgeCorona G (completeGraph W))` for finite
connected `G` of order `≥ 2` and finite `W` of order `≥ 2`. -/
theorem rvcl_edgeCorona_completeGraph_bounds {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hm : 2 ≤ Fintype.card V) (hn : 2 ≤ Fintype.card W) :
    max (rvc G) (Fintype.card W + 1) ≤ rvcl (edgeCorona G (completeGraph W)) ∧
      rvcl (edgeCorona G (completeGraph W)) ≤
        Fintype.card V + Fintype.card W + G.edgeFinset.card - 1 := by
  refine ⟨max_le (rvc_le_rvcl_edgeCorona hG (completeGraph W))
    (le_rvcl_edgeCorona_completeGraph hG hm hn), ?_⟩
  let m := Fintype.card V
  let n := Fintype.card W
  let E := Fintype.card G.edgeSet
  have hcard_e := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_e
  have hE_pos : 1 ≤ E := by omega
  let K := m + n + E - 1
  let idxV : V ≃ Fin m := Fintype.equivFin V
  let idxE : G.edgeSet ≃ Fin E := Fintype.equivFin G.edgeSet
  let idxW : W ≃ Fin n := Fintype.equivFin W
  let c : V ⊕ (G.edgeSet × W) → Fin K := fun x ↦ match x with
    | .inl u => ⟨(idxV u).1, by omega⟩
    | .inr (e, w) => ⟨m + (idxE e).1 + (idxW w).1, by omega⟩
  have hinj_inl : Function.Injective (c ∘ Sum.inl) := fun u v huv ↦ by
    have h1 : (idxV u).1 = (idxV v).1 := congrArg (fun x : Fin K ↦ x.1) huv
    exact idxV.injective (Fin.ext h1)
  have hrvp : IsRainbowVertexColoring (edgeCorona G (completeGraph W)) c :=
    isRainbowVertexColoring_edgeCorona_of_injective_inl hG.preconnected hinj_inl
  have hloc : Function.Injective (rainbowCode (edgeCorona G (completeGraph W)) c) := by
    intro x y hcode
    have hcol : c x = c y := eq_color_of_rainbowCode_eq hcode
    cases x with
    | inl u =>
      cases y with
      | inl v => exact congrArg Sum.inl (hinj_inl hcol)
      | inr ew =>
        have hval : (idxV u).1 = m + (idxE ew.1).1 + (idxW ew.2).1 := congrArg Fin.val hcol
        have := (idxV u).2
        omega
    | inr ew₁ =>
      cases y with
      | inl v =>
        have hval : m + (idxE ew₁.1).1 + (idxW ew₁.2).1 = (idxV v).1 := congrArg Fin.val hcol
        have := (idxV v).2
        omega
      | inr ew₂ =>
        rcases ew₁ with ⟨e₁, w₁⟩; rcases ew₂ with ⟨e₂, w₂⟩
        have hsum : (idxE e₁).1 + (idxW w₁).1 = (idxE e₂).1 + (idxW w₂).1 := by
          have hval : m + (idxE e₁).1 + (idxW w₁).1 = m + (idxE e₂).1 + (idxW w₂).1 :=
            congrArg Fin.val hcol
          omega
        by_cases he : e₁ = e₂
        · subst he
          have hw_eq : w₁ = w₂ := idxW.injective (Fin.ext (by omega))
          subst hw_eq; rfl
        · exfalso
          have hpq_ne : (idxE e₁).1 ≠ (idxE e₂).1 :=
            fun h ↦ he (idxE.injective (Fin.ext h))
          suffices hlt_imp : ∀ (a b : G.edgeSet) (wa wb : W),
              (idxE a).1 < (idxE b).1 →
              rainbowCode (edgeCorona G (completeGraph W)) c (.inr (a, wa)) ≠
                rainbowCode (edgeCorona G (completeGraph W)) c (.inr (b, wb)) by
            rcases lt_or_gt_of_ne hpq_ne with hlt | hgt
            · exact hlt_imp e₁ e₂ w₁ w₂ hlt hcode
            · exact hlt_imp e₂ e₁ w₂ w₁ hgt hcode.symm
          intro a b wa wb hab hcode'
          let q := (idxE b).1
          let colQ : Fin K := ⟨m + q + (n - 1), by omega⟩
          let wTop : W := idxW.symm ⟨n - 1, by omega⟩
          have hc_top : c (.inr (b, wTop)) = colQ := by
            ext; simp [c, colQ, wTop, q]
          have hle_one : rainbowCode (edgeCorona G (completeGraph W)) c (.inr (b, wb)) colQ ≤ 1 :=
            (colorEDist_le_edist_of_eq hc_top).trans
              (edist_edgeCorona_inr_same_flare_le_one b wb wTop)
          have hge_two :
              (2 : ℕ∞) ≤ rainbowCode (edgeCorona G (completeGraph W)) c (.inr (a, wa)) colQ := by
            refine le_colorEDist_iff.mpr fun z hz ↦ ?_
            cases z with
            | inl u =>
              have hval : (idxV u).1 = m + q + (n - 1) := congrArg Fin.val hz
              have := (idxV u).2
              omega
            | inr ew₃ =>
              rcases ew₃ with ⟨e₃, w₃⟩
              have hval : m + (idxE e₃).1 + (idxW w₃).1 = m + q + (n - 1) := congrArg Fin.val hz
              have := (idxW w₃).2
              have hae₃ : a ≠ e₃ := fun h ↦ by subst h; omega
              exact two_le_edist_edgeCorona_inr_of_ne hae₃ wa w₃
          have heq_entry := congrFun hcode' colQ
          rw [heq_entry] at hge_two
          exact not_le_of_gt (by decide : (1 : ℕ∞) < 2) (hge_two.trans hle_one)
  rw [edgeFinset_card]
  exact rvcl_le_of_hasLocatingRainbowColoring ⟨by omega, c, hrvp, hloc⟩

end GeneralBounds

/-! ### 2. Edge Corona of Trees -/

section TreeBounds

private lemma exists_edge_mem {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ u : V, u ∈ e.1 := by
  rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

private lemma IsTree.isCutVertex_of_isNonLeaf {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {v : V} (hv : T.IsNonLeaf v) : T.IsCutVertex v := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := hv
  have hva : T.Adj v a := ha
  have hvb : T.Adj v b := hb
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨a, b, T.ne_of_adj hva.symm, T.ne_of_adj hvb.symm, hT.connected a b, fun p ↦ ?_⟩
  let p₀ : T.Walk a b := Walk.cons hva.symm (Walk.cons hvb Walk.nil)
  have hp₀ : p₀.IsPath :=
    Walk.IsPath.cons (Walk.IsPath.of_adj hvb) (by simp [hab, (T.ne_of_adj hva).symm])
  have heq : p.bypass = p₀ :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path a b).elim ⟨p.bypass, p.bypass_isPath⟩
      ⟨p₀, hp₀⟩)
  exact p.support_bypass_subset_support (heq ▸ by simp [p₀])

private lemma IsTree.isNonLeaf_of_adj_of_notMem_support {V : Type*} {T : SimpleGraph V}
    {u v w : V} {q : T.Walk u v}
    (huv : u ≠ v) (huw : T.Adj u w) (hw : w ∉ q.support) : T.IsNonLeaf u := by
  cases q with
  | nil => exact (huv rfl).elim
  | @cons _ s _ hus q' =>
    refine ⟨s, hus, w, huw, fun h_eq ↦ hw ?_⟩
    subst h_eq
    exact List.mem_cons_of_mem u (Walk.start_mem_support q')

private lemma ne_endpoints_of_mem_internalVertices {V : Type*} {G : SimpleGraph V}
    {u v z : V} {p : G.Walk u v} (hp : p.IsPath) (hz : z ∈ p.internalVertices) :
    z ≠ u ∧ z ≠ v := by
  refine ⟨?_, ?_⟩
  · cases p with
    | nil => simp at hz
    | cons _ _ =>
      have hnodup := hp.support_nodup
      rw [Walk.internalVertices_def, Walk.support_cons, List.tail_cons] at hz
      rw [Walk.support_cons, List.nodup_cons] at hnodup
      rintro rfl; exact hnodup.1 (List.dropLast_subset _ hz)
  · have hrev : z ∈ p.reverse.internalVertices := by
      rw [Walk.internalVertices_reverse]; exact List.mem_reverse.mpr hz
    cases hp_rev : p.reverse with
    | nil => rw [hp_rev] at hrev; simp at hrev
    | cons _ _ =>
      have hnodup := hp_rev ▸ hp.reverse.support_nodup
      rw [hp_rev, Walk.internalVertices_def, Walk.support_cons, List.tail_cons] at hrev
      rw [Walk.support_cons, List.nodup_cons] at hnodup
      rintro rfl; exact hnodup.1 (List.dropLast_subset _ hrev)

/-- Any internal vertex of a simple path is a non-leaf vertex. -/
theorem isNonLeaf_of_mem_internalVertices {V : Type*} {G : SimpleGraph V}
    {u v z : V} {q : G.Walk u v} (hq : q.IsPath) (hz : z ∈ q.internalVertices) :
    G.IsNonLeaf z := by
  classical
  have hz_sup : z ∈ q.support := List.tail_subset _ (List.dropLast_subset _ hz)
  obtain ⟨hzu, hzv⟩ := ne_endpoints_of_mem_internalVertices hq hz
  let q₁ := q.takeUntil z hz_sup
  let q₂ := q.dropUntil z hz_sup
  have hnil₁ : ¬ q₁.Nil := fun h ↦ hzu (Walk.Nil.eq h).symm
  have hnil₂ : ¬ q₂.Nil := fun h ↦ hzv (Walk.Nil.eq h)
  refine ⟨q₁.penultimate, (q₁.adj_penultimate hnil₁).symm, q₂.snd, q₂.adj_snd hnil₂, fun h_eq ↦ ?_⟩
  have hnodup := hq.support_nodup
  rw [← q.take_spec hz_sup, Walk.support_append, List.nodup_append] at hnodup
  have hmem₁ : q₁.penultimate ∈ q₁.support := Walk.getVert_mem_support q₁ (q₁.length - 1)
  have hmem₂ : q₂.snd ∈ q₂.support.tail := q₂.snd_mem_tail_support hnil₂
  exact hnodup.2.2 _ hmem₁ _ hmem₂ h_eq

/-- Every cut vertex of a graph is a non-leaf vertex. -/
theorem isNonLeaf_of_isCutVertex {V : Type*} {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) : G.IsNonLeaf v := by
  classical
  obtain ⟨a, b, hav, hbv, hab, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  obtain ⟨q, hq⟩ := hab.exists_isPath
  have hv_sup : v ∈ q.support := hall q
  have hv_int : v ∈ q.internalVertices := by
    cases q with
    | nil =>
      rw [Walk.mem_support_nil_iff] at hv_sup
      exact (hav hv_sup.symm).elim
    | @cons _ w _ haw q' =>
      rw [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
      rw [Walk.support_cons, List.mem_cons] at hv_sup
      exact List.mem_dropLast_of_mem_of_ne_getLast (hv_sup.resolve_left (Ne.symm hav))
        (by rw [q'.getLast_support]; exact Ne.symm hbv)
  exact isNonLeaf_of_mem_internalVertices hq hv_int

private lemma exists_tree_path_avoiding_right {V : Type*} {T : SimpleGraph V}
    {u₁ a₂ b₂ : V} (hab₂ : T.Adj a₂ b₂) (q : T.Walk u₁ a₂) (hq : q.IsPath) :
    ∃ u₂ : V, (u₂ = a₂ ∨ u₂ = b₂) ∧ ∃ r : T.Walk u₁ u₂, r.IsPath ∧
      r.support ⊆ q.support ∧
      ∀ v₂ : V, (v₂ = a₂ ∨ v₂ = b₂) → v₂ ≠ u₂ → v₂ ∉ r.support := by
  classical
  by_cases hb₂ : b₂ ∈ q.support
  · refine ⟨b₂, Or.inr rfl, q.takeUntil b₂ hb₂, hq.takeUntil hb₂,
      q.support_takeUntil_subset_support hb₂, fun v₂ hv₂ hne hv₂_mem ↦ ?_⟩
    rcases hv₂ with rfl | rfl
    · have hnodup := hq.support_nodup
      rw [← q.take_spec hb₂, Walk.support_append, List.nodup_append] at hnodup
      have htail : v₂ ∈ (q.dropUntil b₂ hb₂).support.tail := by
        have hend : v₂ ∈ (q.dropUntil b₂ hb₂).support := Walk.end_mem_support _
        cases hdrop : q.dropUntil b₂ hb₂ with
        | nil =>
          rw [hdrop, Walk.mem_support_nil_iff] at hend
          exact absurd hend (T.ne_of_adj hab₂.symm)
        | cons _ _ =>
          rw [hdrop, Walk.support_cons, List.mem_cons] at hend
          exact hend.resolve_left (T.ne_of_adj hab₂)
      exact hnodup.2.2 v₂ hv₂_mem v₂ htail rfl
    · exact hne rfl
  · refine ⟨a₂, Or.inl rfl, q, hq, List.Subset.refl _, fun v₂ hv₂ hne hv₂_mem ↦ ?_⟩
    rcases hv₂ with rfl | rfl
    · exact hne rfl
    · exact hb₂ hv₂_mem

private lemma exists_tree_path_avoiding_endpoints {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (a₁ b₁ a₂ b₂ : V) (hab₁ : T.Adj a₁ b₁) (hab₂ : T.Adj a₂ b₂) :
    ∃ u₁ u₂ : V, (u₁ = a₁ ∨ u₁ = b₁) ∧ (u₂ = a₂ ∨ u₂ = b₂) ∧
      ∃ q : T.Walk u₁ u₂, q.IsPath ∧
        (∀ v₁ : V, (v₁ = a₁ ∨ v₁ = b₁) → v₁ ≠ u₁ → v₁ ∉ q.support) ∧
        (∀ v₂ : V, (v₂ = a₂ ∨ v₂ = b₂) → v₂ ≠ u₂ → v₂ ∉ q.support) := by
  classical
  obtain ⟨q₀, hq₀⟩ := hT.connected.exists_isPath a₁ a₂
  by_cases hb₁ : b₁ ∈ q₀.support
  · let q₁ := q₀.dropUntil b₁ hb₁
    have hq₁ : q₁.IsPath := hq₀.dropUntil hb₁
    have ha₁_not : a₁ ∉ q₁.support := fun ha₁ ↦ by
      have hnodup := hq₀.support_nodup
      rw [← q₀.take_spec hb₁, Walk.support_append, List.nodup_append] at hnodup
      have htail : a₁ ∈ q₁.support.tail := by
        cases hq₁_eq : q₁ with
        | nil =>
          rw [hq₁_eq, Walk.mem_support_nil_iff] at ha₁
          exact absurd ha₁.symm (T.ne_of_adj hab₁.symm)
        | cons _ _ =>
          rw [hq₁_eq, Walk.support_cons, List.mem_cons] at ha₁
          exact ha₁.resolve_left (T.ne_of_adj hab₁)
      exact hnodup.2.2 a₁ (Walk.start_mem_support _) a₁ htail rfl
    obtain ⟨u₂, hu₂_eq, r, hr, hr_sub, havoid₂⟩ := exists_tree_path_avoiding_right hab₂ q₁ hq₁
    refine ⟨b₁, u₂, Or.inr rfl, hu₂_eq, r, hr, fun v₁ hv₁ hne hv₁_mem ↦ ?_, havoid₂⟩
    rcases hv₁ with rfl | rfl
    · exact ha₁_not (hr_sub hv₁_mem)
    · exact hne rfl
  · obtain ⟨u₂, hu₂_eq, r, hr, hr_sub, havoid₂⟩ := exists_tree_path_avoiding_right hab₂ q₀ hq₀
    refine ⟨a₁, u₂, Or.inl rfl, hu₂_eq, r, hr, fun v₁ hv₁ hne hv₁_mem ↦ ?_, havoid₂⟩
    rcases hv₁ with rfl | rfl
    · exact hne rfl
    · exact hb₁ (hr_sub hv₁_mem)

private def coreEmbedWalk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {u v : V}, G.Walk u v → (edgeCorona G H).Walk (.inl u) (.inl v)
  | _, _, .nil => .nil
  | _, _, .cons h q => .cons (edgeCorona_adj_inl_inl.mpr h) (coreEmbedWalk q)

private lemma coreEmbedWalk_isPath {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {u v : V} {q : G.Walk u v} (hq : q.IsPath) : (coreEmbedWalk (H := H) q).IsPath := by
  have hmap : coreEmbedWalk (H := H) q = q.map (coreEmbedding G H).toHom := by
    induction q with
    | nil => rfl
    | cons _ q ih =>
      simp only [coreEmbedWalk, Walk.map_cons]
      exact congrArg (Walk.cons _) (ih (Walk.IsPath.of_cons hq))
  rw [hmap]
  exact hq.map Sum.inl_injective

private lemma mem_internalVertices_coreEmbedWalk_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {u v : V} (q : G.Walk u v) (z : V ⊕ (G.edgeSet × W)) :
    z ∈ (coreEmbedWalk (H := H) q).internalVertices ↔
      ∃ w ∈ q.internalVertices, z = .inl w := by
  induction q with
  | nil => simp [coreEmbedWalk]
  | cons _ q ih =>
    cases q with
    | nil => simp [coreEmbedWalk]
    | cons _ _ =>
      simp only [coreEmbedWalk, Walk.internalVertices_def, Walk.support_cons, List.tail_cons,
        List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _), List.mem_cons] at ih ⊢
      constructor
      · rintro (rfl | hz)
        · exact ⟨_, Or.inl rfl, rfl⟩
        · obtain ⟨w, hw, rfl⟩ := ih.mp hz
          exact ⟨w, Or.inr hw, rfl⟩
      · rintro ⟨w, rfl | hw, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr ⟨w, hw, rfl⟩)

private lemma mem_support_coreEmbedWalk_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {u v : V} (q : G.Walk u v) (z : V ⊕ (G.edgeSet × W)) :
    z ∈ (coreEmbedWalk (H := H) q).support ↔ ∃ w ∈ q.support, z = .inl w := by
  induction q with
  | nil =>
    simp only [coreEmbedWalk, Walk.mem_support_nil_iff]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hw, h⟩ ↦ hw ▸ h⟩
  | cons _ q ih =>
    simp only [coreEmbedWalk, Walk.support_cons, List.mem_cons]
    constructor
    · rintro (rfl | hz)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := ih.mp hz
        exact ⟨w, Or.inr hw, rfl⟩
    · rintro ⟨w, rfl | hw, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr ⟨w, hw, rfl⟩)

private lemma isPath_coreEmbedWalk_concat_inr {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {u c : V} {q : G.Walk u c} (hq : q.IsPath)
    {ew : G.edgeSet × W} (hadj : (edgeCorona G H).Adj (.inl c) (.inr ew)) :
    ((coreEmbedWalk (H := H) q).concat hadj).IsPath := by
  revert hadj
  induction q with
  | nil => intro hadj; exact Walk.IsPath.of_adj hadj
  | cons h q' ih =>
    intro hadj
    rw [coreEmbedWalk, Walk.concat_cons]
    refine (Walk.cons_isPath_iff _ _).mpr ⟨ih (Walk.IsPath.of_cons hq) hadj, fun hmem ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | h_eq
    · obtain ⟨w, hw, h_inl⟩ := (mem_support_coreEmbedWalk_iff q' _).mp hmem
      have hnodup := hq.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnodup
      exact hnodup.1 ((Sum.inl.inj h_inl) ▸ hw)
    · cases h_eq

private lemma exists_edgeCorona_inl_inr_isPath_cutVertices {V W : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (H : SimpleGraph W) {u c d : V} (hcd : T.Adj c d)
    (e : T.edgeSet) (hc_mem : c ∈ e.1) (w : W)
    (q : T.Walk u c) (hq : q.IsPath) (huc : u ≠ c) (hd_not : d ∉ q.support) :
    ∃ p : (edgeCorona T H).Walk (.inl u) (.inr (e, w)), p.IsPath ∧
      ∀ z ∈ p.internalVertices, ∃ v : V, z = .inl v ∧ T.IsCutVertex v := by
  have hadj : (edgeCorona T H).Adj (.inl c) (.inr (e, w)) := edgeCorona_adj_inl_inr.mpr hc_mem
  let p := (coreEmbedWalk (H := H) q).concat hadj
  have hp : p.IsPath := isPath_coreEmbedWalk_concat_inr hq hadj
  refine ⟨p, hp, fun z hz ↦ ?_⟩
  obtain ⟨hzu_sum, hzend_sum⟩ := ne_endpoints_of_mem_internalVertices hp hz
  have hsup : z ∈ (coreEmbedWalk (H := H) q).support := by
    have hmem : z ∈ p.support := List.tail_subset _ (List.dropLast_subset _ hz)
    dsimp only [p] at hmem
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
    exact hmem.resolve_right hzend_sum
  obtain ⟨v, hv_sup, rfl⟩ := (mem_support_coreEmbedWalk_iff q z).mp hsup
  have hvu : v ≠ u := fun h ↦ hzu_sum (congrArg Sum.inl h)
  refine ⟨v, rfl, IsTree.isCutVertex_of_isNonLeaf hT ?_⟩
  by_cases hvc : v = c
  · subst hvc
    have hd_rev : d ∉ q.reverse.support := by simpa [Walk.support_reverse] using hd_not
    exact IsTree.isNonLeaf_of_adj_of_notMem_support huc.symm hcd hd_rev
  · have hv_int : v ∈ q.internalVertices := by
      cases q with
      | nil => exact (huc rfl).elim
      | @cons _ a _ hua q' =>
        rw [Walk.support_cons, List.mem_cons] at hv_sup
        have hv_q' : v ∈ q'.support := hv_sup.resolve_left hvu
        rw [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
        exact List.mem_dropLast_of_mem_of_ne_getLast hv_q'
          (by rw [q'.getLast_support]; exact hvc)
    exact isNonLeaf_of_mem_internalVertices hq hv_int

private lemma exists_edgeCorona_inl_inr_path {V W : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (H : SimpleGraph W) (u : V) (ew : T.edgeSet × W) :
    ∃ p : (edgeCorona T H).Walk (.inl u) (.inr ew), p.IsPath ∧
      (p.length ≤ 2 ∨ ∀ z ∈ p.internalVertices, ∃ v : V, z = .inl v ∧ T.IsCutVertex v) := by
  classical
  rcases ew with ⟨⟨e, he⟩, w⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : T.Adj a b := T.mem_edgeSet.mp he
    let edgeAB : T.edgeSet := ⟨s(a, b), he⟩
    by_cases hu_mem : u ∈ s(a, b)
    · have hadj : (edgeCorona T H).Adj (.inl u) (.inr (edgeAB, w)) :=
        edgeCorona_adj_inl_inr.mpr hu_mem
      exact ⟨hadj.toWalk, Walk.IsPath.of_adj hadj, Or.inl (by simp)⟩
    · have hua : u ≠ a := fun h ↦ hu_mem (h ▸ Sym2.mem_mk_left a b)
      have hub : u ≠ b := fun h ↦ hu_mem (h ▸ Sym2.mem_mk_right a b)
      obtain ⟨q₀, hq₀⟩ := hT.connected.exists_isPath u a
      by_cases hb : b ∈ q₀.support
      · have ha_not : a ∉ (q₀.takeUntil b hb).support := fun ha_mem ↦ by
          have hnodup := hq₀.support_nodup
          rw [← q₀.take_spec hb, Walk.support_append, List.nodup_append] at hnodup
          have htail : a ∈ (q₀.dropUntil b hb).support.tail := by
            have hend : a ∈ (q₀.dropUntil b hb).support := Walk.end_mem_support _
            cases hdrop : q₀.dropUntil b hb with
            | nil =>
              rw [hdrop, Walk.mem_support_nil_iff] at hend
              exact absurd hend (T.ne_of_adj hab.symm)
            | cons _ _ =>
              rw [hdrop, Walk.support_cons, List.mem_cons] at hend
              exact hend.resolve_left (T.ne_of_adj hab)
          exact hnodup.2.2 a ha_mem a htail rfl
        obtain ⟨p, hp, hcut⟩ := exists_edgeCorona_inl_inr_isPath_cutVertices hT H hab.symm
          edgeAB (Sym2.mem_mk_right a b) w (q₀.takeUntil b hb) (hq₀.takeUntil hb) hub ha_not
        exact ⟨p, hp, Or.inr hcut⟩
      · obtain ⟨p, hp, hcut⟩ := exists_edgeCorona_inl_inr_isPath_cutVertices hT H hab
          edgeAB (Sym2.mem_mk_left a b) w q₀ hq₀ hua hb
        exact ⟨p, hp, Or.inr hcut⟩

/-- Every pair of vertices in `edgeCorona T H` (for a tree `T`) is joined by a simple path
that either has length at most `2` or has every internal vertex in the core as a cut vertex of
`T`. -/
theorem exists_edgeCorona_isPath_cutVertices_or_length_le_two_of_isTree
    {V W : Type*} {T : SimpleGraph V} (hT : T.IsTree) (H : SimpleGraph W)
    (x y : V ⊕ (T.edgeSet × W)) :
    ∃ p : (edgeCorona T H).Walk x y, p.IsPath ∧
      (p.length ≤ 2 ∨ ∀ z ∈ p.internalVertices, ∃ v : V, z = .inl v ∧ T.IsCutVertex v) := by
  classical
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      obtain ⟨q, hq⟩ := hT.connected.exists_isPath u v
      refine ⟨coreEmbedWalk q, coreEmbedWalk_isPath hq, Or.inr fun z hz ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := (mem_internalVertices_coreEmbedWalk_iff q z).mp hz
      exact ⟨w, rfl,
        IsTree.isCutVertex_of_isNonLeaf hT (isNonLeaf_of_mem_internalVertices hq hw)⟩
    | inr ew => exact exists_edgeCorona_inl_inr_path hT H u ew
  | inr ew₁ =>
    cases y with
    | inl v =>
      obtain ⟨p, hp, hcase⟩ := exists_edgeCorona_inl_inr_path hT H v ew₁
      refine ⟨p.reverse, hp.reverse, hcase.imp (fun h ↦ by simpa using h) fun hcut z hz ↦ ?_⟩
      rw [Walk.internalVertices_reverse, List.mem_reverse] at hz
      exact hcut z hz
    | inr ew₂ =>
      rcases ew₁ with ⟨e₁, w₁⟩; rcases ew₂ with ⟨e₂, w₂⟩
      by_cases he : e₁ = e₂
      · subst he
        by_cases hw : w₁ = w₂
        · subst hw; exact ⟨Walk.nil, Walk.IsPath.nil, Or.inl (by simp)⟩
        · by_cases hadjH : H.Adj w₁ w₂
          · have hadj : (edgeCorona T H).Adj (.inr (e₁, w₁)) (.inr (e₁, w₂)) :=
              edgeCorona_adj_inr_inr.mpr ⟨rfl, hadjH⟩
            exact ⟨hadj.toWalk, Walk.IsPath.of_adj hadj, Or.inl (by simp)⟩
          · obtain ⟨a, ha⟩ := exists_edge_mem e₁
            have h1 : (edgeCorona T H).Adj (.inr (e₁, w₁)) (.inl a) :=
              edgeCorona_adj_inr_inl.mpr ha
            have h2 : (edgeCorona T H).Adj (.inl a) (.inr (e₁, w₂)) :=
              edgeCorona_adj_inl_inr.mpr ha
            refine ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
              (Walk.cons_isPath_iff h1 _).mpr ⟨Walk.IsPath.of_adj h2, ?_⟩, Or.inl (by simp)⟩
            simp [hw]
      · rcases e₁ with ⟨s₁, he₁⟩; rcases e₂ with ⟨s₂, he₂⟩
        induction s₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction s₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have hab₁ : T.Adj a₁ b₁ := T.mem_edgeSet.mp he₁
            have hab₂ : T.Adj a₂ b₂ := T.mem_edgeSet.mp he₂
            obtain ⟨u₁, u₂, hu₁_eq, hu₂_eq, q, hq, havoid₁, havoid₂⟩ :=
              exists_tree_path_avoiding_endpoints hT a₁ b₁ a₂ b₂ hab₁ hab₂
            have h1 : (edgeCorona T H).Adj (.inr (⟨s(a₁, b₁), he₁⟩, w₁)) (.inl u₁) :=
              edgeCorona_adj_inr_inl.mpr (Sym2.mem_iff.mpr hu₁_eq)
            have h2 : (edgeCorona T H).Adj (.inl u₂) (.inr (⟨s(a₂, b₂), he₂⟩, w₂)) :=
              edgeCorona_adj_inl_inr.mpr (Sym2.mem_iff.mpr hu₂_eq)
            by_cases hu12 : u₁ = u₂
            · subst hu12
              refine ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
                (Walk.cons_isPath_iff h1 _).mpr ⟨Walk.IsPath.of_adj h2, ?_⟩, Or.inl (by simp)⟩
              simp [he]
            · let p := Walk.cons h1 ((coreEmbedWalk (H := H) q).concat h2)
              have hp_tail : ((coreEmbedWalk (H := H) q).concat h2).IsPath :=
                isPath_coreEmbedWalk_concat_inr hq h2
              have hp : p.IsPath := by
                refine (Walk.cons_isPath_iff h1 _).mpr ⟨hp_tail, fun hmem ↦ ?_⟩
                rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
                rcases hmem with hmem | h_eq
                · obtain ⟨_, _, h_inl⟩ := (mem_support_coreEmbedWalk_iff q _).mp hmem
                  cases h_inl
                · exact he (congrArg Prod.fst (Sum.inr.inj h_eq))
              refine ⟨p, hp, Or.inr fun z hz ↦ ?_⟩
              obtain ⟨hx_ne, hy_ne⟩ := ne_endpoints_of_mem_internalVertices hp hz
              have hsup : z ∈ (coreEmbedWalk (H := H) q).support := by
                have hmem : z ∈ p.support := List.tail_subset _ (List.dropLast_subset _ hz)
                dsimp only [p] at hmem
                rw [Walk.support_cons, List.mem_cons, Walk.support_concat,
                  List.mem_append, List.mem_singleton] at hmem
                rcases hmem with h_start | hmem | h_end
                · exact (hx_ne h_start).elim
                · exact hmem
                · exact (hy_ne h_end).elim
              obtain ⟨v, hv_sup, rfl⟩ := (mem_support_coreEmbedWalk_iff q z).mp hsup
              refine ⟨v, rfl, IsTree.isCutVertex_of_isNonLeaf hT ?_⟩
              by_cases hvu₁ : v = u₁
              · cases hvu₁
                let d₁ := if u₁ = a₁ then b₁ else a₁
                have hd₁_eq : d₁ = a₁ ∨ d₁ = b₁ := by
                  dsimp only [d₁]; split_ifs <;> simp
                have hd₁_ne : d₁ ≠ u₁ := by
                  dsimp only [d₁]; split_ifs with h
                  · rw [h]; exact T.ne_of_adj hab₁.symm
                  · rw [hu₁_eq.resolve_left h]; exact T.ne_of_adj hab₁
                have hvd₁ : T.Adj u₁ d₁ := by
                  rcases hu₁_eq with hu₁a | hu₁b
                  · simp [d₁, hu₁a, hab₁]
                  · have hba : b₁ ≠ a₁ := T.ne_of_adj hab₁.symm
                    simp [d₁, hu₁b, hba, hab₁.symm]
                exact IsTree.isNonLeaf_of_adj_of_notMem_support hu12 hvd₁
                  (havoid₁ d₁ hd₁_eq hd₁_ne)
              · by_cases hvu₂ : v = u₂
                · cases hvu₂
                  let d₂ := if u₂ = a₂ then b₂ else a₂
                  have hd₂_eq : d₂ = a₂ ∨ d₂ = b₂ := by
                    dsimp only [d₂]; split_ifs <;> simp
                  have hd₂_ne : d₂ ≠ u₂ := by
                    dsimp only [d₂]; split_ifs with h
                    · rw [h]; exact T.ne_of_adj hab₂.symm
                    · rw [hu₂_eq.resolve_left h]; exact T.ne_of_adj hab₂
                  have hvd₂ : T.Adj u₂ d₂ := by
                    rcases hu₂_eq with hu₂a | hu₂b
                    · simp [d₂, hu₂a, hab₂]
                    · have hba : b₂ ≠ a₂ := T.ne_of_adj hab₂.symm
                      simp [d₂, hu₂b, hba, hab₂.symm]
                  have hd₂_rev : d₂ ∉ q.reverse.support := by
                    simpa [Walk.support_reverse] using havoid₂ d₂ hd₂_eq hd₂_ne
                  exact IsTree.isNonLeaf_of_adj_of_notMem_support (Ne.symm hu12) hvd₂ hd₂_rev
                · have hv_int : v ∈ q.internalVertices := by
                    cases q with
                    | nil => exact (hu12 rfl).elim
                    | @cons _ a _ hua q' =>
                      rw [Walk.support_cons, List.mem_cons] at hv_sup
                      have hv_q' : v ∈ q'.support := hv_sup.resolve_left hvu₁
                      rw [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
                      exact List.mem_dropLast_of_mem_of_ne_getLast hv_q'
                        (by rw [q'.getLast_support]; exact hvu₂)
                  exact isNonLeaf_of_mem_internalVertices hq hv_int

/-- For a finite tree `T` and any finite graph `H`, the rainbow vertex connection number of
`edgeCorona T H` equals `rvc T`. -/
theorem rvc_edgeCorona_isTree {V W : Type*} [Finite V] [Finite W] {T : SimpleGraph V}
    (hT : T.IsTree) (H : SimpleGraph W) :
    rvc (edgeCorona T H) = rvc T := by
  refine le_antisymm ?_ (rvc_le_rvc_edgeCorona T H)
  obtain ⟨hk1, cT, hcT⟩ := Connected.hasRainbowVertexColoring_rvc hT.connected
  let v₀ : V := hT.connected.nonempty.some
  let c : V ⊕ (T.edgeSet × W) → Fin (rvc T) := fun x ↦ match x with
    | .inl u => cT u
    | .inr _ => cT v₀
  refine rvc_le_of_hasRainbowVertexColoring ⟨hk1, c, fun x y ↦ ?_⟩
  obtain ⟨p, hp, hcase⟩ :=
    exists_edgeCorona_isPath_cutVertices_or_length_le_two_of_isTree hT H x y
  rcases hcase with hlen | hcut
  · exact ⟨p, hp, isRainbowVertexWalk_of_length_le_two hlen c⟩
  · refine ⟨p, hp, Walk.IsPath.isRainbowVertexWalk_of_injOn hp fun z₁ hz₁ z₂ hz₂ hcol ↦ ?_⟩
    obtain ⟨v₁, rfl, hv₁⟩ := hcut z₁ hz₁
    obtain ⟨v₂, rfl, hv₂⟩ := hcut z₂ hz₂
    exact congrArg Sum.inl (hcT.injOn_cutVertices hv₁ hv₂ hcol)

private lemma isLeaf_start_of_longest_isPath {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath)
    (hmax : ∀ (a b : V) (q : T.Walk a b), q.IsPath → q.length ≤ p.length)
    (hnil : ¬ p.Nil) : T.IsLeaf u := by
  classical
  cases hpeq : p with
  | nil => exact (hnil (hpeq ▸ Walk.Nil.nil)).elim
  | @cons _ u' _ huu' q =>
    refine ⟨u', huu', fun w huw ↦ ?_⟩
    have hw_sup : w ∈ p.support := by
      by_contra hw_not
      have hle := hmax w v (Walk.cons huw.symm p)
        ((Walk.cons_isPath_iff huw.symm p).mpr ⟨hp, hw_not⟩)
      rw [Walk.length_cons] at hle
      omega
    rw [hpeq, Walk.support_cons, List.mem_cons] at hw_sup
    have hw_q : w ∈ q.support := hw_sup.resolve_left (T.ne_of_adj huw.symm)
    have hq_path : q.IsPath := Walk.IsPath.of_cons (hpeq ▸ hp)
    have hu_not_q : u ∉ q.support := by
      have hnodup := (hpeq ▸ hp).support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    let p₁ : T.Walk u w := Walk.cons huu' (q.takeUntil w hw_q)
    have hp₁ : p₁.IsPath := (Walk.cons_isPath_iff huu' (q.takeUntil w hw_q)).mpr
      ⟨hq_path.takeUntil hw_q,
        fun hu_mem ↦ hu_not_q (q.support_takeUntil_subset_support hw_q hu_mem)⟩
    have heq : (⟨p₁, hp₁⟩ : {r : T.Walk u w // r.IsPath}) =
        ⟨huw.toWalk, Walk.IsPath.of_adj huw⟩ :=
      (hT.isAcyclic.subsingleton_path u w).elim _ _
    have h_snd : p₁.snd = huw.toWalk.snd := congrArg (fun s ↦ s.1.snd) heq
    simp only [p₁, Adj.toWalk, Walk.snd_cons] at h_snd
    exact h_snd.symm

/-- For a finite tree `T` of order `m ≥ 2` and a finite complete graph of order `n ≥ 2`,
`max (rvc T) (n + 2) ≤ rvcl (edgeCorona T (completeGraph W)) ≤ 2 * m + n - 2`. -/
theorem rvcl_edgeCorona_isTree_completeGraph_bounds {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} (hT : T.IsTree) (hm : 2 ≤ Fintype.card V) (hn : 2 ≤ Fintype.card W) :
    max (rvc T) (Fintype.card W + 2) ≤ rvcl (edgeCorona T (completeGraph W)) ∧
      rvcl (edgeCorona T (completeGraph W)) ≤ 2 * Fintype.card V + Fintype.card W - 2 := by
  classical
  refine ⟨max_le (rvc_le_rvcl_edgeCorona hT.connected (completeGraph W)) ?_, ?_⟩
  · by_cases hm2 : Fintype.card V = 2
    · have hiso := edgeCoronaCompleteOfCardTwoIso (W := W) hT.connected hm2
      rw [Iso.rvcl_eq hiso, rvcl_top, Fintype.card_fin]
    · have hm3 : 3 ≤ Fintype.card V := by omega
      have : Nonempty V := hT.connected.nonempty
      obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length T
      have hp_len : 2 ≤ p.length := by
        by_contra! hlt
        have hsupp : ∀ x : V, x ∈ p.support := fun x ↦ by
          by_contra hx
          obtain ⟨d, -, ha, hb⟩ := ((hT.connected.preconnected u x).some).exists_boundary_dart
            {y | y ∈ p.support} (Walk.start_mem_support p) hx
          have huv_cases : d.toProd.1 = u ∨ d.toProd.1 = v := by
            cases p with
            | nil => exact Or.inl (Walk.mem_support_nil_iff.mp ha)
            | @cons _ w _ _ q =>
              cases q with
              | nil =>
                rw [Set.mem_ofPred_eq, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.mem_singleton] at ha
                exact ha
              | cons _ _ => simp [Walk.length_cons] at hlt
          rcases huv_cases with hdu | hdv
          · have hle := hmax d.toProd.2 v (Walk.cons (hdu ▸ d.adj.symm) p)
              ((Walk.cons_isPath_iff (hdu ▸ d.adj.symm) p).mpr ⟨hp, hb⟩)
            rw [Walk.length_cons] at hle; omega
          · have hle := hmax d.toProd.2 u (Walk.cons (hdv ▸ d.adj.symm) p.reverse)
              ((Walk.cons_isPath_iff (hdv ▸ d.adj.symm) p.reverse).mpr
                ⟨hp.reverse, by simpa [Walk.support_reverse] using hb⟩)
            rw [Walk.length_cons, Walk.length_reverse] at hle; omega
        have hcard_le : Fintype.card V ≤ p.support.length := by
          have hsub : (Finset.univ : Finset V) ⊆ p.support.toFinset :=
            fun x _ ↦ List.mem_toFinset.mpr (hsupp x)
          exact (Finset.card_le_card hsub).trans
            ((List.toFinset_card_le p.support).trans_eq (by simp))
        rw [p.length_support] at hcard_le
        omega
      have hnil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
      have hnil_rev : ¬ p.reverse.Nil := Walk.not_nil_iff_lt_length.mpr (by
        rw [Walk.length_reverse]; omega)
      have huv : u ≠ v := fun h ↦ by
        subst h
        cases p with
        | nil => exact hnil Walk.Nil.nil
        | cons _ _ =>
          have hnodup := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1 (Walk.end_mem_support _)
      have hu_leaf : T.IsLeaf u := isLeaf_start_of_longest_isPath hT hp hmax hnil
      have hv_leaf : T.IsLeaf v := isLeaf_start_of_longest_isPath hT hp.reverse
        (fun a b q hq ↦ by rw [Walk.length_reverse]; exact hmax a b q hq) hnil_rev
      have huu' : T.Adj u p.snd := p.adj_snd hnil
      have hvv' : T.Adj v p.reverse.snd := p.reverse.adj_snd hnil_rev
      have hAB : pendantFlareSet T W huu' ≠ pendantFlareSet T W hvv' := fun h ↦ by
        have hmem : (.inl u : V ⊕ (T.edgeSet × W)) ∈ pendantFlareSet T W hvv' :=
          h ▸ Or.inl rfl
        rcases hmem with h_eq | ⟨_, h_inr⟩
        · exact huv (Sum.inl.inj h_eq)
        · cases h_inr
      have hge := le_rvcl_of_clique_equidistant
        (edgeCorona_connected hT.connected (completeGraph W)) hAB
        (isClique_pendantFlareSet huu') (isClique_pendantFlareSet hvv')
        (fun _ hx _ hy z hz ↦ dist_edgeCorona_pendantFlare_eq hT.connected hu_leaf huu' hx hy hz)
        (fun _ hx _ hy z hz ↦ dist_edgeCorona_pendantFlare_eq hT.connected hv_leaf hvv' hx hy hz)
        (ncard_pendantFlareSet huu') (ncard_pendantFlareSet hvv')
      omega
  · have hub := (rvcl_edgeCorona_completeGraph_bounds hT.connected hm hn).2
    have hcard_e := hT.card_edgeFinset
    omega

end TreeBounds

end Papers.arxiv_2410_09304
