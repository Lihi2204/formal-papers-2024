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

/-!
# Rainbow and Locating Rainbow Connection Numbers of Edge Coronas of Complete Graphs

Formalization of Section 2.4 of Ariestha Widyastuty Bustan, A. N. M. Salman, and
Pritta Etriana Putri, *The Locating Rainbow Connection Number of the Edge Corona of a Graph
with a Complete Graph* (`arXiv:2410.09304v1`), under standard Lean axioms.

## Main declarations

* **Theorem 13 (`rvc_edgeCorona_completeGraph`, `rvc_edgeCorona_completeGraphFin`)**: for
  $m \ge 3$, $n \ge 2$, and any graph $H$ of order $n$,
  $\mathrm{rvc}(K_m \diamond H) = \lceil m / 3 \rceil = (m + 2) / 3$.
* **Theorem 14 (`rvcl_edgeCorona_completeGraph_completeGraph`,
  `rvcl_edgeCorona_completeGraphFin`)**: for $3 \le m \le n$,
  $\mathrm{rvcl}(K_m \diamond K_n) = n + 1$ when $n \ge |E(K_m)| - 1$ and $n + 2$ when
  $n < |E(K_m)| - 1$.

## Source correspondence

All references correspond to compiled `advance.tex`
(`arXiv:2410.09304v1`):
* Section 2.4, Theorem 13 (lines 548--573): `rvc_edgeCorona_completeGraph`,
  `rvc_edgeCorona_completeGraphFin`.
* Section 2.4, Theorem 14 (lines 576--628): `rvcl_edgeCorona_completeGraph_completeGraph`,
  `rvcl_edgeCorona_completeGraphFin`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2410_09304

/-! ### 1. Complete-Graph Edge Corona Helpers -/

section Helpers

private lemma exists_three_distinct {V : Type*} [Fintype V]
    (hm : 3 ≤ Fintype.card V) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have h1 : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨a, _⟩ := h1
  have h2 : ((Finset.univ : Finset V).erase a).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      omega)
  obtain ⟨b, hb⟩ := h2
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have h3 : (((Finset.univ : Finset V).erase a).erase b).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ]
      omega)
  obtain ⟨c, hc⟩ := h3
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  exact ⟨a, b, c, hba.symm, hca.symm, hcb.symm⟩

private lemma exists_four_distinct_of_four_le {V : Type*} {S : Finset V}
    (hS : 4 ≤ S.card) :
    ∃ u₁ u₂ u₃ u₄ : V, u₁ ∈ S ∧ u₂ ∈ S ∧ u₃ ∈ S ∧ u₄ ∈ S ∧
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₁ ≠ u₄ ∧ u₂ ≠ u₃ ∧ u₂ ≠ u₄ ∧ u₃ ≠ u₄ := by
  classical
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h2 : 0 < (S.erase u₁).card := by rw [Finset.card_erase_of_mem hu₁]; omega
  obtain ⟨u₂, hu₂'⟩ := Finset.card_pos.mp h2
  obtain ⟨hu₂₁, hu₂⟩ := Finset.mem_erase.mp hu₂'
  have h3 : 0 < ((S.erase u₁).erase u₂).card := by
    rw [Finset.card_erase_of_mem hu₂', Finset.card_erase_of_mem hu₁]; omega
  obtain ⟨u₃, hu₃'⟩ := Finset.card_pos.mp h3
  obtain ⟨hu₃₂, hu₃''⟩ := Finset.mem_erase.mp hu₃'
  obtain ⟨hu₃₁, hu₃⟩ := Finset.mem_erase.mp hu₃''
  have h4 : 0 < (((S.erase u₁).erase u₂).erase u₃).card := by
    rw [Finset.card_erase_of_mem hu₃', Finset.card_erase_of_mem hu₂',
      Finset.card_erase_of_mem hu₁]
    omega
  obtain ⟨u₄, hu₄'⟩ := Finset.card_pos.mp h4
  obtain ⟨hu₄₃, hu₄''⟩ := Finset.mem_erase.mp hu₄'
  obtain ⟨hu₄₂, hu₄'''⟩ := Finset.mem_erase.mp hu₄''
  obtain ⟨hu₄₁, hu₄⟩ := Finset.mem_erase.mp hu₄'''
  exact ⟨u₁, u₂, u₃, u₄, hu₁, hu₂, hu₃, hu₄,
    hu₂₁.symm, hu₃₁.symm, hu₄₁.symm, hu₃₂.symm, hu₄₂.symm, hu₄₃.symm⟩

private lemma exit_flare_walk_ne {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {e : G.edgeSet} {x y : V ⊕ (G.edgeSet × W)}
    (q : (edgeCorona G H).Walk x y) (hx : ∃ w', x = .inr (e, w'))
    (hy : ∀ w', y ≠ .inr (e, w')) :
    ∃ b ∈ e.1, .inl b ∈ q.support := by
  induction q with
  | nil => rcases hx with ⟨w', rfl⟩; exact (hy w' rfl).elim
  | @cons _ t _ hxt q' ih =>
    rcases hx with ⟨_, rfl⟩; cases t with
    | inl b =>
      exact ⟨b, edgeCorona_adj_inr_inl.mp hxt,
        List.mem_cons_of_mem _ (Walk.start_mem_support q')⟩
    | inr p' =>
      rcases p' with ⟨e', w'⟩; have he : e = e' := (edgeCorona_adj_inr_inr.mp hxt).1; subst he
      obtain ⟨b, hb, hmem⟩ := ih ⟨w', rfl⟩ hy; exact ⟨b, hb, List.mem_cons_of_mem _ hmem⟩

private lemma mem_internalVertices_of_ne_endpoints {V : Type*} {G : SimpleGraph V}
    {x y z : V} {p : G.Walk x y} (hz : z ∈ p.support) (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∈ p.internalVertices := by
  cases p with
  | nil => rw [Walk.mem_support_nil_iff] at hz; exact (hzx hz).elim
  | @cons _ w _ hxw q =>
    simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
    rw [Walk.support_cons, List.mem_cons] at hz
    have hmem_tail : z ∈ q.support := hz.resolve_left hzx
    have hdrop := List.dropLast_append_getLast (Walk.support_ne_nil q)
    rw [q.getLast_support] at hdrop
    rw [← hdrop, List.mem_append, List.mem_singleton] at hmem_tail
    exact hmem_tail.resolve_right hzy

private lemma card_edgeFinset_completeGraph_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 3 ≤ Fintype.card V) :
    3 ≤ (completeGraph V).edgeFinset.card ∧
      Fintype.card V ≤ (completeGraph V).edgeFinset.card := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right]
  have h1 : 6 ≤ Fintype.card V * (Fintype.card V - 1) :=
    Nat.mul_le_mul hm (Nat.sub_le_sub_right hm 1)
  have h2 : 2 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨by omega, by omega⟩

private lemma exists_edgeMinMax {m : ℕ} (e : (completeGraph (Fin m)).edgeSet) :
    ∃ p : Fin m × Fin m, p.1 < p.2 ∧ e.1 = s(p.1, p.2) := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := (completeGraph (Fin m)).ne_of_adj he
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(a, b), h, rfl⟩
    · exact ⟨(b, a), h, Sym2.eq_swap⟩

private noncomputable def edgeMinMax {m : ℕ} (e : (completeGraph (Fin m)).edgeSet) :
    { p : Fin m × Fin m // p.1 < p.2 } :=
  ⟨Classical.choose (exists_edgeMinMax e), (Classical.choose_spec (exists_edgeMinMax e)).1⟩

private lemma edgeMinMax_spec {m : ℕ} (e : (completeGraph (Fin m)).edgeSet) :
    (edgeMinMax e).1.1 < (edgeMinMax e).1.2 ∧ e.1 = s((edgeMinMax e).1.1, (edgeMinMax e).1.2) :=
  Classical.choose_spec (exists_edgeMinMax e)

private lemma edgeMinMax_injective {m : ℕ} :
    Function.Injective (edgeMinMax (m := m)) := by
  intro e₁ e₂ h
  have h1 := (edgeMinMax_spec e₁).2
  have h2 := (edgeMinMax_spec e₂).2
  rw [h] at h1
  exact Subtype.ext (h1.trans h2.symm)

private lemma exists_mem_edge {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    ∃ u : V, u ∈ e.1 := by
  rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

end Helpers

/-! ### 2. Rainbow Vertex Connection Number of $K_m \diamond H$ (Theorem 13) -/

section CompleteCoreRvc

private lemma le_rvc_edgeCorona_completeGraph {V W : Type*} [Fintype V] [Fintype W]
    (hm : 3 ≤ Fintype.card V) (hn : 2 ≤ Fintype.card W) (H : SimpleGraph W) :
    (Fintype.card V + 2) / 3 ≤ rvc (edgeCorona (completeGraph V) H) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hconn : (edgeCorona (completeGraph V) H).Connected := edgeCorona_connected connected_top H
  by_contra! hlt
  set s := rvc (edgeCorona (completeGraph V) H)
  obtain ⟨_, c, hc⟩ := Connected.hasRainbowVertexColoring_rvc hconn
  have hex_fiber : ∃ α : Fin s,
      4 ≤ (Finset.univ.filter (fun u : V ↦ c (.inl u) = α)).card := by
    have hsum : ∑ β ∈ (Finset.univ : Finset (Fin s)),
        (Finset.univ.filter (fun u : V ↦ c (.inl u) = β)).card = Fintype.card V := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun u : V ↦ c (.inl u))
        (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ]
    by_contra! hall
    have hle : ∑ β ∈ (Finset.univ : Finset (Fin s)),
        (Finset.univ.filter (fun u : V ↦ c (.inl u) = β)).card ≤
        ∑ _β ∈ (Finset.univ : Finset (Fin s)), 3 :=
      Finset.sum_le_sum fun β _ ↦ Nat.lt_succ_iff.mp (hall β)
    simp at hle; omega
  obtain ⟨α, hα_card⟩ := hex_fiber
  obtain ⟨u₁, u₂, u₃, u₄, hu₁, hu₂, hu₃, hu₄, h12, h13, h14, h23, h24, h34⟩ :=
    exists_four_distinct_of_four_le hα_card
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂ hu₃ hu₄
  let e₁ : (completeGraph V).edgeSet := ⟨s(u₁, u₂), by simp [h12]⟩
  let e₂ : (completeGraph V).edgeSet := ⟨s(u₃, u₄), by simp [h34]⟩
  have he12 : e₁ ≠ e₂ := fun heq ↦ by
    have hmem : u₁ ∈ e₂.1 := (congrArg Subtype.val heq) ▸ Sym2.mem_mk_left u₁ u₂
    simp only [e₂, Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · exact h13 rfl
    · exact h14 rfl
  let w₀ : W := Classical.arbitrary W
  obtain ⟨p, hp, hr⟩ := hc (.inr (e₁, w₀)) (.inr (e₂, w₀))
  obtain ⟨a, ha_mem, ha_sup⟩ :=
    exit_flare_walk_ne p ⟨w₀, rfl⟩ fun w' h ↦ he12 (Prod.ext_iff.mp (Sum.inr.inj h)).1.symm
  obtain ⟨b, hb_mem, hb_rev⟩ :=
    exit_flare_walk_ne p.reverse ⟨w₀, rfl⟩ fun w' h ↦ he12 (Prod.ext_iff.mp (Sum.inr.inj h)).1
  rw [Walk.support_reverse, List.mem_reverse] at hb_rev
  have ha_int := mem_internalVertices_of_ne_endpoints ha_sup Sum.inl_ne_inr Sum.inl_ne_inr
  have hb_int := mem_internalVertices_of_ne_endpoints hb_rev Sum.inl_ne_inr Sum.inl_ne_inr
  have hca : c (.inl a) = α := by
    simp only [e₁, Sym2.mem_iff] at ha_mem; rcases ha_mem with rfl | rfl <;> assumption
  have hcb : c (.inl b) = α := by
    simp only [e₂, Sym2.mem_iff] at hb_mem; rcases hb_mem with rfl | rfl <;> assumption
  have hab_ne : a ≠ b := by
    simp only [e₁, e₂, Sym2.mem_iff] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl <;> assumption
  have hnodup_int : p.internalVertices.Nodup :=
    hp.support_nodup.tail.sublist (List.dropLast_sublist _)
  rw [isRainbowVertexWalk_iff, List.nodup_map_iff_inj_on hnodup_int] at hr
  exact hab_ne (Sum.inl.inj (hr (.inl a) ha_int (.inl b) hb_int (hca.trans hcb.symm)))

private lemma rvc_edgeCorona_completeGraph_le {V W : Type*} [Fintype V]
    (hm : 3 ≤ Fintype.card V) (H : SimpleGraph W) :
    rvc (edgeCorona (completeGraph V) H) ≤ (Fintype.card V + 2) / 3 := by
  classical
  set m := Fintype.card V
  set k := (m + 2) / 3
  have hk_pos : 1 ≤ k := by omega
  let idxV : V ≃ Fin m := Fintype.equivFin V
  let c : V ⊕ ((completeGraph V).edgeSet × W) → Fin k := fun x ↦ match x with
    | .inl u => ⟨(idxV u).1 / 3, by omega⟩
    | .inr _ => ⟨0, by omega⟩
  have hfiber_card : ∀ q : Fin k,
      (Finset.univ.filter (fun u : V ↦ c (.inl u) = q)).card ≤ 3 := by
    intro q
    have hle := Finset.card_le_card_of_injOn (f := fun u : V ↦ (idxV u).1)
      (s := Finset.univ.filter (fun u : V ↦ c (.inl u) = q))
      (t := Finset.Ico (3 * q.1) (3 * q.1 + 3))
      (fun u hu ↦ by
        have hcu : c (.inl u) = q := (Finset.mem_filter.mp hu).2
        dsimp only [c] at hcu; rw [Fin.ext_iff] at hcu; dsimp only at hcu ⊢
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun u _ v _ huv ↦ idxV.injective (Fin.ext huv))
    simpa [Nat.card_Ico] using hle
  refine rvc_le_of_hasRainbowVertexColoring ⟨hk_pos, c, ?_⟩
  rw [isRainbowVertexColoring_iff_of_ne_of_not_adj]
  intro x y hxy hnadj
  have step_inl_inr : ∀ (u : V) (e : (completeGraph V).edgeSet) (w : W),
      u ∉ e.1 → ∃ p : (edgeCorona (completeGraph V) H).Walk (.inl u) (.inr (e, w)),
        p.IsPath ∧ IsRainbowVertexWalk p c := by
    intro u e w hu_not
    rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with
    | _ a b =>
      have hua : u ≠ a := fun h ↦ hu_not (h ▸ Sym2.mem_mk_left a b)
      let p : (edgeCorona (completeGraph V) H).Walk (.inl u)
          (.inr (⟨s(a, b), he₀⟩, w)) :=
        Walk.cons (edgeCorona_adj_inl_inl.mpr hua)
          (Walk.cons (edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left a b)) Walk.nil)
      refine ⟨p, (Walk.IsPath.nil.cons (by simp)).cons (by simp [hua]),
        isRainbowVertexWalk_of_length_le_two (by simp [p]) c⟩
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      exact (hnadj (edgeCorona_adj_inl_inl.mpr fun h ↦ hxy (congrArg Sum.inl h))).elim
    | inr ew =>
      exact step_inl_inr u ew.1 ew.2 (fun h ↦ hnadj (edgeCorona_adj_inl_inr.mpr h))
  | inr ew =>
    cases y with
    | inl v =>
      obtain ⟨p, hp, hr⟩ :=
        step_inl_inr v ew.1 ew.2 (fun h ↦ hnadj (edgeCorona_adj_inr_inl.mpr h))
      exact ⟨p.reverse, hp.reverse, isRainbowVertexWalk_reverse.mpr hr⟩
    | inr ew₂ =>
      rcases ew with ⟨e₁, w₁⟩; rcases ew₂ with ⟨e₂, w₂⟩
      by_cases hshare : ∃ a : V, a ∈ e₁.1 ∧ a ∈ e₂.1
      · obtain ⟨a, ha₁, ha₂⟩ := hshare
        let p : (edgeCorona (completeGraph V) H).Walk (.inr (e₁, w₁)) (.inr (e₂, w₂)) :=
          Walk.cons (edgeCorona_adj_inr_inl.mpr ha₁)
            (Walk.cons (edgeCorona_adj_inl_inr.mpr ha₂) Walk.nil)
        refine ⟨p, (Walk.IsPath.nil.cons (by simp)).cons (by simp [hxy]),
          isRainbowVertexWalk_of_length_le_two (by simp [p]) c⟩
      · push Not at hshare
        rcases e₁ with ⟨e₁₀, he₁₀⟩; rcases e₂ with ⟨e₂₀, he₂₀⟩
        induction e₁₀ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂₀ using Sym2.ind with
          | _ a₂ b₂ =>
            have hab₁ : a₁ ≠ b₁ := (completeGraph V).ne_of_adj he₁₀
            have hab₂ : a₂ ≠ b₂ := (completeGraph V).ne_of_adj he₂₀
            have ha₁₂ : a₁ ≠ a₂ := fun h ↦ hshare a₁ (Sym2.mem_mk_left a₁ b₁)
              (h ▸ Sym2.mem_mk_left a₂ b₂)
            have ha₁b₂ : a₁ ≠ b₂ := fun h ↦ hshare a₁ (Sym2.mem_mk_left a₁ b₁)
              (h ▸ Sym2.mem_mk_right a₂ b₂)
            have hb₁a₂ : b₁ ≠ a₂ := fun h ↦ hshare b₁ (Sym2.mem_mk_right a₁ b₁)
              (h ▸ Sym2.mem_mk_left a₂ b₂)
            have hb₁b₂ : b₁ ≠ b₂ := fun h ↦ hshare b₁ (Sym2.mem_mk_right a₁ b₁)
              (h ▸ Sym2.mem_mk_right a₂ b₂)
            have hex_diff : ∃ a b : V, a ∈ s(a₁, b₁) ∧ b ∈ s(a₂, b₂) ∧
                c (.inl a) ≠ c (.inl b) := by
              by_cases h1 : c (.inl a₁) ≠ c (.inl a₂)
              · exact ⟨a₁, a₂, Sym2.mem_mk_left a₁ b₁, Sym2.mem_mk_left a₂ b₂, h1⟩
              · by_cases h2 : c (.inl a₁) ≠ c (.inl b₂)
                · exact ⟨a₁, b₂, Sym2.mem_mk_left a₁ b₁, Sym2.mem_mk_right a₂ b₂, h2⟩
                · by_cases h3 : c (.inl b₁) ≠ c (.inl a₂)
                  · exact ⟨b₁, a₂, Sym2.mem_mk_right a₁ b₁, Sym2.mem_mk_left a₂ b₂, h3⟩
                  · exfalso; push Not at h1 h2 h3
                    set q := c (.inl a₁)
                    have hsub : ({a₁, b₁, a₂, b₂} : Finset V) ⊆
                        Finset.univ.filter (fun u : V ↦ c (.inl u) = q) := by
                      intro u hu
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      rcases hu with rfl | rfl | rfl | rfl
                      · rfl
                      · exact h3.trans h1.symm
                      · exact h1.symm
                      · exact h2.symm
                    have hcard4 : ({a₁, b₁, a₂, b₂} : Finset V).card = 4 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                        Finset.card_pair hab₂] <;> simp [hab₁, ha₁₂, ha₁b₂, hb₁a₂, hb₁b₂]
                    have := (Finset.card_le_card hsub).trans (hfiber_card q)
                    omega
            obtain ⟨a, b, ha_mem, hb_mem, hcab⟩ := hex_diff
            have hab_ne : a ≠ b := fun h ↦ hshare a ha_mem (h ▸ hb_mem)
            let p : (edgeCorona (completeGraph V) H).Walk
                (.inr (⟨s(a₁, b₁), he₁₀⟩, w₁)) (.inr (⟨s(a₂, b₂), he₂₀⟩, w₂)) :=
              Walk.cons (edgeCorona_adj_inr_inl.mpr ha_mem)
                (Walk.cons (edgeCorona_adj_inl_inl.mpr hab_ne)
                  (Walk.cons (edgeCorona_adj_inl_inr.mpr hb_mem) Walk.nil))
            refine ⟨p,
              ((Walk.IsPath.nil.cons (by simp)).cons (by simp [hab_ne])).cons
                (by simp [hxy]), ?_⟩
            rw [isRainbowVertexWalk_iff, Walk.internalVertices_def]
            simp [p, hcab]

/-- For `m = Fintype.card V ≥ 3`, `n = Fintype.card W ≥ 2`, and any graph `H` on `W`,
`rvc (edgeCorona (completeGraph V) H) = (Fintype.card V + 2) / 3`. -/
theorem rvc_edgeCorona_completeGraph {V W : Type*} [Fintype V] [Fintype W]
    (hm : 3 ≤ Fintype.card V) (hn : 2 ≤ Fintype.card W) (H : SimpleGraph W) :
    rvc (edgeCorona (completeGraph V) H) = (Fintype.card V + 2) / 3 :=
  le_antisymm (rvc_edgeCorona_completeGraph_le hm H) (le_rvc_edgeCorona_completeGraph hm hn H)

/-- Fin-indexed specialization of `rvc_edgeCorona_completeGraph`. -/
theorem rvc_edgeCorona_completeGraphFin {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (H : SimpleGraph (Fin n)) :
    rvc (edgeCorona (completeGraph (Fin m)) H) = (m + 2) / 3 := by
  simpa using rvc_edgeCorona_completeGraph (V := Fin m) (W := Fin n) (by simpa) (by simpa) H

end CompleteCoreRvc

/-! ### 3. Locating Rainbow Connection Number of $K_m \diamond K_n$ (Theorem 14) -/

section CompleteCoreRvcl

private lemma card_add_one_le_rvcl_edgeCorona_completeGraph {V W : Type*} [Fintype V] [Fintype W]
    (hm : 3 ≤ Fintype.card V) :
    Fintype.card W + 1 ≤ rvcl (edgeCorona (completeGraph V) (completeGraph W)) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u₀, u₁, u₂, h01, h02, h12⟩ := exists_three_distinct hm
  let e₁ : (completeGraph V).edgeSet := ⟨s(u₀, u₁), by simp [h01]⟩
  let e₂ : (completeGraph V).edgeSet := ⟨s(u₀, u₂), by simp [h02]⟩
  have he12 : e₁ ≠ e₂ := fun h ↦ by
    have hmem : u₁ ∈ e₂.1 := (congrArg Subtype.val h) ▸ Sym2.mem_mk_right u₀ u₁
    simp only [e₂, Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · exact h01 rfl
    · exact h12 rfl
  let A := Set.range (flareEmbedding (completeGraph V) (completeGraph W) e₁)
  let B := Set.range (flareEmbedding (completeGraph V) (completeGraph W) e₂)
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
    simp only [flareEmbedding_apply] at hw₂
    exact he12 (Prod.ext_iff.mp (Sum.inr.inj hw₂)).1.symm
  have hA_card : A.ncard = Fintype.card W := by
    rw [Set.ncard_range_of_injective (flareEmbedding _ _ e₁).injective, Nat.card_eq_fintype_card]
  have hB_card : B.ncard = Fintype.card W := by
    rw [Set.ncard_range_of_injective (flareEmbedding _ _ e₂).injective, Nat.card_eq_fintype_card]
  refine le_rvcl_of_disjoint_clique_equidistant (edgeCorona_connected connected_top _) hdisj
    (isClique_flare_completeGraph (completeGraph V) W e₁)
    (isClique_flare_completeGraph (completeGraph V) W e₂) ?_ ?_ hA_card hB_card
  · rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ z hz
    exact dist_edgeCorona_inr_eq_of_notMem_flare connected_top e₁ w₁ w₂
      fun w h ↦ hz ⟨w, h.symm⟩
  · rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ z hz
    exact dist_edgeCorona_inr_eq_of_notMem_flare connected_top e₂ w₁ w₂
      fun w h ↦ hz ⟨w, h.symm⟩

private lemma exists_branch1_omitColor {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hE : (completeGraph (Fin m)).edgeFinset.card - 1 ≤ n) :
    ∃ b : (completeGraph (Fin m)).edgeSet → Fin (n + 1),
      Function.Injective b ∧
        ∀ (e : (completeGraph (Fin m)).edgeSet) (u : Fin m),
          u ∈ e.1 → (⟨u.1, by omega⟩ : Fin (n + 1)) ≠ b e := by
  classical
  have ⟨hE3, hmE⟩ := card_edgeFinset_completeGraph_bounds (V := Fin m) (by simpa)
  rw [Fintype.card_fin] at hmE
  by_cases hm3 : m = 3
  · subst hm3
    let b : (completeGraph (Fin 3)).edgeSet → Fin (n + 1) := fun e ↦
      let p := (edgeMinMax e).1
      if p.1.1 = 0 ∧ p.2.1 = 1 then ⟨2, by omega⟩
      else if p.1.1 = 1 ∧ p.2.1 = 2 then ⟨0, by omega⟩
      else ⟨1, by omega⟩
    have hb_spec : ∀ e : (completeGraph (Fin 3)).edgeSet,
        ((edgeMinMax e).1.1.1 = 0 ∧ (edgeMinMax e).1.2.1 = 1 ∧ b e = ⟨2, by omega⟩) ∨
        ((edgeMinMax e).1.1.1 = 1 ∧ (edgeMinMax e).1.2.1 = 2 ∧ b e = ⟨0, by omega⟩) ∨
        ((edgeMinMax e).1.1.1 = 0 ∧ (edgeMinMax e).1.2.1 = 2 ∧ b e = ⟨1, by omega⟩) := by
      intro e
      have hlt := (edgeMinMax_spec e).1
      have h1 : (edgeMinMax e).1.1.1 < 3 := (edgeMinMax e).1.1.2
      have h2 : (edgeMinMax e).1.2.1 < 3 := (edgeMinMax e).1.2.2
      have h12 : (edgeMinMax e).1.1.1 < (edgeMinMax e).1.2.1 := hlt
      dsimp only [b]
      split_ifs with c1 c2
      · exact Or.inl ⟨c1.1, c1.2, rfl⟩
      · exact Or.inr (Or.inl ⟨c2.1, c2.2, rfl⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)
    refine ⟨b, fun e₁ e₂ hbeq ↦ edgeMinMax_injective (Subtype.ext (Prod.ext ?_ ?_)), ?_⟩
    · rcases hb_spec e₁ with ⟨h1, _, hb1⟩ | ⟨h1, _, hb1⟩ | ⟨h1, _, hb1⟩ <;>
        rcases hb_spec e₂ with ⟨h2, _, hb2⟩ | ⟨h2, _, hb2⟩ | ⟨h2, _, hb2⟩ <;>
        rw [hb1, hb2] at hbeq <;> simp only [Fin.ext_iff] at hbeq <;> ext <;> omega
    · rcases hb_spec e₁ with ⟨_, h1, hb1⟩ | ⟨_, h1, hb1⟩ | ⟨_, h1, hb1⟩ <;>
        rcases hb_spec e₂ with ⟨_, h2, hb2⟩ | ⟨_, h2, hb2⟩ | ⟨_, h2, hb2⟩ <;>
        rw [hb1, hb2] at hbeq <;> simp only [Fin.ext_iff] at hbeq <;> ext <;> omega
    · intro e u hu
      have heq := (edgeMinMax_spec e).2
      rw [heq, Sym2.mem_iff] at hu
      rcases hb_spec e with ⟨ha, hb, hbe⟩ | ⟨ha, hb, hbe⟩ | ⟨ha, hb, hbe⟩ <;>
        rcases hu with rfl | rfl <;>
        intro h <;> have h' := congrArg Fin.val h <;> rw [hbe] at h' <;> dsimp at h' <;> omega
  · have hm4 : 4 ≤ m := by omega
    let specialEdge : Fin m → (completeGraph (Fin m)).edgeSet := fun k ↦
      if hk0 : k.1 = 0 then ⟨s(⟨1, by omega⟩, ⟨2, by omega⟩), by simp⟩
      else if hk1 : k.1 = 1 then
        ⟨s(⟨0, by omega⟩, ⟨m - 1, by omega⟩), by simp [Fin.ext_iff]; omega⟩
      else ⟨s(⟨0, by omega⟩, ⟨k.1 - 1, by omega⟩), by simp [Fin.ext_iff]; omega⟩
    have hsp_notMem : ∀ (k : Fin m), k ∉ (specialEdge k).1 := by
      intro k hk
      dsimp only [specialEdge] at hk
      split_ifs at hk with hk0 hk1 <;> simp only [Sym2.mem_iff, Fin.ext_iff] at hk <;> omega
    have hsp_inj : Function.Injective specialEdge := by
      intro k₁ k₂ h
      have h1 := congrArg Subtype.val h
      dsimp only [specialEdge] at h1
      split_ifs at h1 with c10 c11 c20 c21 c20' c21' <;>
        simp only [Sym2.eq_iff, Fin.ext_iff] at h1 <;> ext <;> omega
    let P : (completeGraph (Fin m)).edgeSet → Prop := fun e ↦ e ∈ Set.range specialEdge
    have hcard_P : Fintype.card { e // P e } = m :=
      (Fintype.card_of_bijective (f := fun k : Fin m ↦ (⟨specialEdge k, ⟨k, rfl⟩⟩ : { e // P e }))
        ⟨fun k₁ k₂ h ↦ hsp_inj (congrArg Subtype.val h),
          fun ⟨e, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩).symm.trans (Fintype.card_fin m)
    have hcard_notP :
        Fintype.card { e // ¬ P e } = (completeGraph (Fin m)).edgeFinset.card - m := by
      have hsum := Fintype.card_subtype_compl P
      rw [hcard_P, ← edgeFinset_card] at hsum
      omega
    let remEquiv : { e // ¬ P e } ≃ Fin ((completeGraph (Fin m)).edgeFinset.card - m) :=
      Fintype.equivFinOfCardEq hcard_notP
    let b : (completeGraph (Fin m)).edgeSet → Fin (n + 1) := fun e ↦
      if h : P e then ⟨(Classical.choose h).1, by have := (Classical.choose h).2; omega⟩
      else ⟨m + (remEquiv ⟨e, h⟩).1, by omega⟩
    refine ⟨b, fun e₁ e₂ hbeq ↦ ?_, fun e u hu ↦ ?_⟩
    · dsimp only [b] at hbeq
      split_ifs at hbeq with h1 h2 h2
      · simp only [Fin.ext_iff] at hbeq
        have hk : Classical.choose h1 = Classical.choose h2 := Fin.ext hbeq
        exact (Classical.choose_spec h1).symm.trans (hk ▸ Classical.choose_spec h2)
      · simp only [Fin.ext_iff] at hbeq; have := (Classical.choose h1).2; omega
      · simp only [Fin.ext_iff] at hbeq; have := (Classical.choose h2).2; omega
      · simp only [Fin.ext_iff] at hbeq
        exact congrArg Subtype.val (remEquiv.injective (Fin.ext (add_left_cancel hbeq)))
    · dsimp only [b]
      split_ifs with h
      · intro hcol; simp only [Fin.ext_iff] at hcol
        have hku : Classical.choose h = u := Fin.ext hcol.symm
        have heq_e : specialEdge (Classical.choose h) = e := Classical.choose_spec h
        refine hsp_notMem (Classical.choose h) ?_
        rw [heq_e, hku]
        exact hu
      · intro hcol; have h' := congrArg Fin.val hcol; dsimp at h'; omega

private lemma rvcl_edgeCorona_completeGraph_le_add_one {V W : Type*} [Fintype V] [Fintype W]
    [Fintype (completeGraph V).edgeSet]
    (hm : 3 ≤ Fintype.card V) (hn : 2 ≤ Fintype.card W) (hmn : Fintype.card V ≤ Fintype.card W)
    (hE : (completeGraph V).edgeFinset.card - 1 ≤ Fintype.card W) :
    rvcl (edgeCorona (completeGraph V) (completeGraph W)) ≤ Fintype.card W + 1 := by
  classical
  set m := Fintype.card V
  set n := Fintype.card W
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hE_fin : (completeGraph (Fin m)).edgeFinset.card - 1 ≤ n := by
    have heq : (completeGraph V).edgeFinset.card = (completeGraph (Fin m)).edgeFinset.card :=
      (Iso.completeGraph (Fintype.equivFin V)).card_edgeFinset_eq
    omega
  rw [Iso.rvcl_eq (edgeCoronaCongr (Iso.completeGraph (Fintype.equivFin V))
    (Iso.completeGraph (Fintype.equivFin W)))]
  obtain ⟨b, hb_inj, hb_not_end⟩ := exists_branch1_omitColor hm hmn hE_fin
  let G := edgeCorona (completeGraph (Fin m)) (completeGraph (Fin n))
  let c : Fin m ⊕ ((completeGraph (Fin m)).edgeSet × Fin n) → Fin (n + 1) :=
    fun x ↦ match x with
    | .inl i => ⟨i.1, by omega⟩
    | .inr (e, w) => Fin.succAbove (b e) w
  have hinj_inl : Function.Injective (c ∘ Sum.inl) := fun i j h ↦ Fin.ext (Fin.mk.inj h)
  have hrvp : IsRainbowVertexColoring G c :=
    isRainbowVertexColoring_edgeCorona_of_injective_inl connected_top.preconnected hinj_inl
  have hcode_inr : ∀ (e : (completeGraph (Fin m)).edgeSet) (w : Fin n) (α : Fin (n + 1)),
      rainbowCode G c (.inr (e, w)) α =
        if α = c (.inr (e, w)) then 0 else if α = b e then 2 else 1 := by
    intro e w α
    rw [rainbowCode_apply]
    split_ifs with h0 h2
    · rw [h0, colorEDist_self]
    · subst h2
      have hge2 : (2 : ℕ∞) ≤ colorEDist G c (.inr (e, w)) (b e) := by
        have hne0 : c (.inr (e, w)) ≠ b e := Fin.succAbove_ne (b e) w
        have hne1 : colorEDist G c (.inr (e, w)) (b e) ≠ 1 := by
          rw [ne_eq, colorEDist_eq_one_iff_exists_adj hne0]
          rintro ⟨y, hcy, hadj⟩
          cases y with
          | inl u => exact hb_not_end e u (edgeCorona_adj_inr_inl.mp hadj) hcy
          | inr ew' =>
            rcases ew' with ⟨e', w'⟩
            have heq : e' = e := (edgeCorona_adj_inr_inr.mp hadj).1.symm
            rw [heq] at hcy
            exact Fin.succAbove_ne (b e) w' hcy
        have h1 := one_le_colorEDist_of_ne (G := G) hne0
        exact Order.add_one_le_of_lt (lt_of_le_of_ne h1 hne1.symm)
      have hle2 : colorEDist G c (.inr (e, w)) (b e) ≤ 2 := by
        obtain ⟨u, v₀, k, huv₀, huk, hv₀k⟩ :=
          exists_three_distinct (by simpa : 3 ≤ Fintype.card (Fin m))
        rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with
        | _ i j =>
          have hij : i ≠ j := (completeGraph (Fin m)).ne_of_adj he₀
          have hex_k : ∃ r : Fin m, r ≠ i ∧ r ≠ j := by
            by_cases hiu : i = u
            · by_cases hjv : j = v₀
              · exact ⟨k, hiu ▸ huk.symm, hjv ▸ hv₀k.symm⟩
              · exact ⟨v₀, hiu ▸ huv₀.symm, Ne.symm hjv⟩
            · by_cases hju : j = u
              · by_cases hiv : i = v₀
                · exact ⟨k, hiv ▸ hv₀k.symm, hju ▸ huk.symm⟩
                · exact ⟨v₀, Ne.symm hiv, hju ▸ huv₀.symm⟩
              · exact ⟨u, Ne.symm hiu, Ne.symm hju⟩
          obtain ⟨r, hri, hrj⟩ := hex_k
          let e' : (completeGraph (Fin m)).edgeSet := ⟨s(i, r), by simp [hri.symm]⟩
          have hee' : (⟨s(i, j), he₀⟩ : (completeGraph (Fin m)).edgeSet) ≠ e' := fun h ↦ by
            have hmem : r ∈ e'.1 := Sym2.mem_mk_right i r
            rw [← congrArg Subtype.val h] at hmem
            simp only [Sym2.mem_iff] at hmem
            rcases hmem with h1 | h2
            · exact hri h1
            · exact hrj h2
          obtain ⟨w', hw'⟩ := Fin.exists_succAbove_eq (hb_inj.ne hee')
          have hcw' : c (.inr (e', w')) = b ⟨s(i, j), he₀⟩ := hw'
          let p : G.Walk (.inr (⟨s(i, j), he₀⟩, w)) (.inr (e', w')) :=
            Walk.cons (edgeCorona_adj_inr_inl.mpr (Sym2.mem_mk_left i j))
              (Walk.cons (edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left i r)) Walk.nil)
          exact (colorEDist_le_edist_of_eq hcw').trans
            ((edist_le (G := G) p).trans_eq
              (by simp only [p, Walk.length_cons, Walk.length_nil]; rfl))
      exact le_antisymm hle2 hge2
    · obtain ⟨w', hw'⟩ := Fin.exists_succAbove_eq h2
      have hww' : w ≠ w' := fun h ↦ h0 (by simp [c, h, hw'])
      exact (colorEDist_eq_one_iff_exists_adj (Ne.symm h0)).mpr
        ⟨.inr (e, w'), hw', edgeCorona_adj_inr_inr.mpr ⟨rfl, hww'⟩⟩
  have hcode_inl : ∀ (u : Fin m) (α : Fin (n + 1)),
      rainbowCode G c (.inl u) α = if α = c (.inl u) then 0 else 1 := by
    intro u α
    rw [rainbowCode_apply]
    split_ifs with h0
    · rw [h0, colorEDist_self]
    · obtain ⟨a, b₀, d, hab₀, had, hb₀d⟩ :=
        exists_three_distinct (by simpa : 3 ≤ Fintype.card (Fin m))
      have hex_two : ∃ v₁ v₂ : Fin m, v₁ ≠ u ∧ v₂ ≠ u ∧ v₁ ≠ v₂ := by
        by_cases hau : a = u
        · exact ⟨b₀, d, hau ▸ hab₀.symm, hau ▸ had.symm, hb₀d⟩
        · by_cases hb₀u : b₀ = u
          · exact ⟨a, d, hau, hb₀u ▸ hb₀d.symm, had⟩
          · exact ⟨a, b₀, hau, hb₀u, hab₀⟩
      obtain ⟨v₁, v₂, hv₁u, hv₂u, hv₁₂⟩ := hex_two
      let e₁ : (completeGraph (Fin m)).edgeSet := ⟨s(u, v₁), by simp [hv₁u.symm]⟩
      let e₂ : (completeGraph (Fin m)).edgeSet := ⟨s(u, v₂), by simp [hv₂u.symm]⟩
      have he12 : e₁ ≠ e₂ := fun h ↦ by
        have hmem : v₁ ∈ e₂.1 := (congrArg Subtype.val h) ▸ Sym2.mem_mk_right u v₁
        simp only [e₂, Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl
        · exact hv₁u rfl
        · exact hv₁₂ rfl
      have hne_or : α ≠ b e₁ ∨ α ≠ b e₂ := by
        by_cases h1 : α = b e₁
        · exact Or.inr (fun h2 ↦ he12 (hb_inj (h1.symm.trans h2)))
        · exact Or.inl h1
      rcases hne_or with hne1 | hne2
      · obtain ⟨w₁, hw₁⟩ := Fin.exists_succAbove_eq hne1
        exact (colorEDist_eq_one_iff_exists_adj (Ne.symm h0)).mpr
          ⟨.inr (e₁, w₁), hw₁, edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left u v₁)⟩
      · obtain ⟨w₂, hw₂⟩ := Fin.exists_succAbove_eq hne2
        exact (colorEDist_eq_one_iff_exists_adj (Ne.symm h0)).mpr
          ⟨.inr (e₂, w₂), hw₂, edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left u v₂)⟩
  refine rvcl_le_of_hasLocatingRainbowColoring ⟨by omega, c, hrvp, fun x y hxy ↦ ?_⟩
  cases x with
  | inl u₁ =>
    cases y with
    | inl u₂ =>
      exact congrArg Sum.inl (hinj_inl (eq_color_of_rainbowCode_eq (G := G) (c := c) hxy))
    | inr ew =>
      rcases ew with ⟨e, w⟩
      have h2 := congrFun hxy (b e)
      have hne_be : b e ≠ c (.inr (e, w)) := (Fin.succAbove_ne (b e) w).symm
      rw [hcode_inl, hcode_inr] at h2
      simp only [hne_be, ↓reduceIte] at h2
      split_ifs at h2 <;> norm_num at h2
  | inr ew =>
    cases y with
    | inl u₂ =>
      rcases ew with ⟨e, w⟩
      have h2 := congrFun hxy (b e)
      have hne_be : b e ≠ c (.inr (e, w)) := (Fin.succAbove_ne (b e) w).symm
      rw [hcode_inr, hcode_inl] at h2
      simp only [hne_be, ↓reduceIte] at h2
      split_ifs at h2 <;> norm_num at h2
    | inr ew₂ =>
      rcases ew with ⟨e₁, w₁⟩; rcases ew₂ with ⟨e₂, w₂⟩
      have hcol : c (.inr (e₁, w₁)) = c (.inr (e₂, w₂)) :=
        eq_color_of_rainbowCode_eq (G := G) (c := c) hxy
      have hbe : b e₁ = b e₂ := by
        have h2 := congrFun hxy (b e₁)
        rw [hcode_inr, hcode_inr] at h2
        have hne1 : b e₁ ≠ c (.inr (e₁, w₁)) := (Fin.succAbove_ne (b e₁) w₁).symm
        have hne2 : b e₁ ≠ c (.inr (e₂, w₂)) := hcol ▸ hne1
        simp only [hne1, hne2, ↓reduceIte] at h2
        split_ifs at h2 with heq
        · exact heq
        · simp at h2
      have he : e₁ = e₂ := hb_inj hbe
      subst he
      exact congrArg (Sum.inr ∘ Prod.mk e₁) ((Fin.strictMono_succAbove (b e₁)).injective hcol)

private lemma add_two_le_rvcl_edgeCorona_completeGraph {V W : Type*} [Fintype V] [Fintype W]
    [Fintype (completeGraph V).edgeSet]
    (hm : 3 ≤ Fintype.card V) (hn : 2 ≤ Fintype.card W)
    (hE : ¬ ((completeGraph V).edgeFinset.card - 1 ≤ Fintype.card W)) :
    Fintype.card W + 2 ≤ rvcl (edgeCorona (completeGraph V) (completeGraph W)) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let G := edgeCorona (completeGraph V) (completeGraph W)
  have hconn : G.Connected := edgeCorona_connected connected_top _
  by_contra! hlt
  have hge : Fintype.card W + 1 ≤ rvcl G := card_add_one_le_rvcl_edgeCorona_completeGraph hm
  have hrvcl_eq : rvcl G = Fintype.card W + 1 := by
    change rvcl G < Fintype.card W + 2 at hlt; omega
  obtain ⟨_, c₀, hc₀⟩ := Connected.hasLocatingRainbowColoring_rvcl hconn
  let c : V ⊕ ((completeGraph V).edgeSet × W) → Fin (Fintype.card W + 1) :=
    fun x ↦ ⟨(c₀ x).1, by omega⟩
  have hc : IsLocatingRainbowColoring G c := by
    change IsLocatingRainbowColoring G
      ((fun a : Fin (rvcl G) ↦ (⟨a.1, by omega⟩ : Fin (Fintype.card W + 1))) ∘ c₀)
    exact hc₀.comp_injective fun a b h ↦ Fin.ext (Fin.mk.inj h)
  have hflare_inj : ∀ e : (completeGraph V).edgeSet,
      Function.Injective (fun w : W ↦ c (.inr (e, w))) := fun e w₁ w₂ hcol ↦ by_contra fun hw ↦
    ne_color_of_dist_eq hconn hc (fun h ↦ hw (Prod.ext_iff.mp (Sum.inr.inj h)).2)
      (fun z hz₁ hz₂ ↦ by
        by_cases hmem : ∃ w : W, z = .inr (e, w)
        · obtain ⟨w, rfl⟩ := hmem
          have hw1 : w₁ ≠ w := fun h ↦ hz₁ (congrArg (fun a ↦ Sum.inr (e, a)) h.symm)
          have hw2 : w₂ ≠ w := fun h ↦ hz₂ (congrArg (fun a ↦ Sum.inr (e, a)) h.symm)
          have hd1 : G.dist (.inr (e, w₁)) (.inr (e, w)) = 1 :=
            G.dist_eq_one_iff_adj.mpr
              (edgeCorona_adj_inr_inr (p := (e, w₁)) (q := (e, w)).mpr ⟨rfl, hw1⟩)
          have hd2 : G.dist (.inr (e, w₂)) (.inr (e, w)) = 1 :=
            G.dist_eq_one_iff_adj.mpr
              (edgeCorona_adj_inr_inr (p := (e, w₂)) (q := (e, w)).mpr ⟨rfl, hw2⟩)
          exact hd1.trans hd2.symm
        · push Not at hmem
          exact dist_edgeCorona_inr_eq_of_notMem_flare connected_top e w₁ w₂ hmem)
      hcol
  let flareColors : (completeGraph V).edgeSet → Finset (Fin (Fintype.card W + 1)) := fun e ↦
    Finset.univ.image (fun w : W ↦ c (.inr (e, w)))
  have hflare_card : ∀ e, (flareColors e).card = Fintype.card W := fun e ↦ by
    rw [Finset.card_image_of_injective _ (hflare_inj e), Finset.card_univ]
  have hex_omit : ∀ e, ∃ μ : Fin (Fintype.card W + 1), μ ∉ flareColors e := fun e ↦ by
    have hpos : 0 < (Finset.univ \ flareColors e).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hflare_card e]
      omega
    obtain ⟨μ, hμ⟩ := Finset.card_pos.mp hpos
    exact ⟨μ, (Finset.mem_sdiff.mp hμ).2⟩
  let b : (completeGraph V).edgeSet → Fin (Fintype.card W + 1) := fun e ↦
    Classical.choose (hex_omit e)
  have hb_notMem : ∀ e, b e ∉ flareColors e := fun e ↦ Classical.choose_spec (hex_omit e)
  have hb_ne_flare : ∀ e (w : W), c (.inr (e, w)) ≠ b e := fun e w h ↦
    hb_notMem e (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, h⟩)
  have hb_surj_compl : ∀ e (α : Fin (Fintype.card W + 1)),
      α ≠ b e → ∃ w : W, c (.inr (e, w)) = α := by
    intro e α hα
    by_contra! hnone
    have hsub : insert α (insert (b e) (flareColors e)) ⊆ Finset.univ := Finset.subset_univ _
    have hnot : α ∉ insert (b e) (flareColors e) := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨hα, fun hm ↦ ?_⟩
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm; exact hnone w hw
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem (hb_notMem e),
      hflare_card e, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hnot_inj_b : ¬ Function.Injective b := fun hinj ↦ by
    have hcard := Fintype.card_le_of_injective b hinj
    rw [← edgeFinset_card, Fintype.card_fin] at hcard
    omega
  simp only [Function.Injective, not_forall, exists_prop] at hnot_inj_b
  obtain ⟨e₁, e₂, hbeq, he12⟩ := hnot_inj_b
  set μ := b e₁
  have hcode_flare_ne_mu : ∀ (e : (completeGraph V).edgeSet) (w : W)
      (α : Fin (Fintype.card W + 1)),
      b e = μ → α ≠ μ →
      rainbowCode G c (.inr (e, w)) α = if α = c (.inr (e, w)) then 0 else 1 := by
    intro e w α hbe hα
    rw [rainbowCode_apply]
    split_ifs with h0
    · rw [h0, colorEDist_self]
    · obtain ⟨w', hw'⟩ := hb_surj_compl e α (hbe ▸ hα)
      have hww' : w ≠ w' := fun h ↦ h0 (by simp [h, hw'])
      exact (colorEDist_eq_one_iff_exists_adj (Ne.symm h0)).mpr
        ⟨.inr (e, w'), hw', edgeCorona_adj_inr_inr.mpr ⟨rfl, hww'⟩⟩
  have hno_end : ∀ (e : (completeGraph V).edgeSet), b e = μ → ∀ u ∈ e.1, c (.inl u) ≠ μ := by
    intro e hbe u hu hcu
    rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with
    | _ a d =>
      have had : a ≠ d := (completeGraph V).ne_of_adj he₀
      suffices ∀ x y : V, ∀ hxy : x ≠ y,
          (⟨s(x, y), by simp [hxy]⟩ : (completeGraph V).edgeSet) = ⟨s(a, d), he₀⟩ →
          c (.inl x) ≠ μ by
        simp only [Sym2.mem_iff] at hu
        rcases hu with hua | hud
        · rw [hua] at hcu; exact this a d had rfl hcu
        · rw [hud] at hcu; exact this d a had.symm (Subtype.ext Sym2.eq_swap) hcu
      intro x y hxy he_eq hcx
      let e' : (completeGraph V).edgeSet := ⟨s(x, y), by simp [hxy]⟩
      have hbe' : b e' = μ := by dsimp only [e']; rw [he_eq]; exact hbe
      have hcy : c (.inl y) ≠ μ := fun hcy ↦ by
        have hsame : (.inl x : V ⊕ ((completeGraph V).edgeSet × W)) = .inl y :=
          hc.2 (funext fun α ↦ by
            rw [rainbowCode_apply, rainbowCode_apply]
            by_cases hα : α = μ
            · subst hα; rw [colorEDist_eq_zero_iff.mpr hcx, colorEDist_eq_zero_iff.mpr hcy]
            · obtain ⟨w, hw⟩ := hb_surj_compl e' α (hbe' ▸ hα)
              have h1 := (colorEDist_eq_one_iff_exists_adj (G := G) (hcx ▸ Ne.symm hα)).mpr
                ⟨.inr (e', w), hw, edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left x y)⟩
              have h2 := (colorEDist_eq_one_iff_exists_adj (G := G) (hcy ▸ Ne.symm hα)).mpr
                ⟨.inr (e', w), hw, edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_right x y)⟩
              exact h1.trans h2.symm)
        exact hxy (Sum.inl.inj hsame)
      obtain ⟨w₀, hw₀⟩ := hb_surj_compl e' (c (.inl y)) (hbe' ▸ hcy)
      have hsame : (.inl y : V ⊕ ((completeGraph V).edgeSet × W)) = .inr (e', w₀) := by
        refine hc.2 (funext fun α ↦ ?_)
        by_cases hαy : α = c (.inl y)
        · subst hαy
          rw [rainbowCode_apply, rainbowCode_apply, colorEDist_self, ← hw₀, colorEDist_self]
        · by_cases hαμ : α = μ
          · subst hαμ
            have h1 : rainbowCode G c (.inl y) μ = 1 :=
              (colorEDist_eq_one_iff_exists_adj hcy).mpr
                ⟨.inl x, hcx, edgeCorona_adj_inl_inl.mpr hxy.symm⟩
            have h2 : rainbowCode G c (.inr (e', w₀)) μ = 1 :=
              (colorEDist_eq_one_iff_exists_adj (hw₀.symm ▸ hcy)).mpr
                ⟨.inl x, hcx, edgeCorona_adj_inr_inl.mpr (Sym2.mem_mk_left x y)⟩
            exact h1.trans h2.symm
          · obtain ⟨w, hw⟩ := hb_surj_compl e' α (hbe' ▸ hαμ)
            have h1 : rainbowCode G c (.inl y) α = 1 :=
              (colorEDist_eq_one_iff_exists_adj (Ne.symm hαy)).mpr
                ⟨.inr (e', w), hw, edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_right x y)⟩
            have hne : α ≠ c (.inr (e', w₀)) := hw₀.symm ▸ hαy
            rw [hcode_flare_ne_mu e' w₀ α hbe' hαμ, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
            exact h1
      exact Sum.inl_ne_inr hsame
  have hex_mu : ∃ z, c z = μ := by
    by_contra! hnone
    let w₁ : W := Classical.arbitrary W
    obtain ⟨w₂, hw₂⟩ := hb_surj_compl e₂ (c (.inr (e₁, w₁))) (hbeq ▸ hb_ne_flare e₁ w₁)
    have hemp : c ⁻¹' {μ} = ∅ := by ext z; simp [hnone z]
    have hsame : (.inr (e₁, w₁) : V ⊕ ((completeGraph V).edgeSet × W)) = .inr (e₂, w₂) :=
      hc.2 <| funext fun α ↦ by
        by_cases hα : α = μ
        · subst hα; simp [rainbowCode_apply, colorEDist_def, hemp]
        · rw [hcode_flare_ne_mu e₁ w₁ α rfl hα, hcode_flare_ne_mu e₂ w₂ α hbeq.symm hα, hw₂]
    exact he12 (Prod.ext_iff.mp (Sum.inr.inj hsame)).1
  have hdist_23 : ∀ (e : (completeGraph V).edgeSet) (w : W), b e = μ →
      colorEDist G c (.inr (e, w)) μ = 2 ∨ colorEDist G c (.inr (e, w)) μ = 3 := by
    intro e w hbe
    have hne0 : c (.inr (e, w)) ≠ μ := hbe ▸ hb_ne_flare e w
    have hge2 : (2 : ℕ∞) ≤ colorEDist G c (.inr (e, w)) μ := by
      have hne1 : colorEDist G c (.inr (e, w)) μ ≠ 1 := by
        rw [ne_eq, colorEDist_eq_one_iff_exists_adj hne0]
        rintro ⟨y, hcy, hadj⟩
        cases y with
        | inl u => exact hno_end e hbe u (edgeCorona_adj_inr_inl.mp hadj) hcy
        | inr ew' =>
          rcases ew' with ⟨e', w'⟩
          have heq : e' = e := (edgeCorona_adj_inr_inr.mp hadj).1.symm
          rw [heq] at hcy
          exact hb_ne_flare e w' (hcy.trans hbe.symm)
      exact Order.add_one_le_of_lt (lt_of_le_of_ne (one_le_colorEDist_of_ne hne0) hne1.symm)
    have hle3 : colorEDist G c (.inr (e, w)) μ ≤ 3 := by
      obtain ⟨z₀, hcz₀⟩ := hex_mu
      obtain ⟨u, hu⟩ := exists_mem_edge e
      have hud : G.edist (.inl u) z₀ ≤ 2 := by
        cases z₀ with
        | inl v =>
          by_cases huv : u = v
          · subst huv; simp
          · exact ((edist_eq_one_iff_adj (G := G)).mpr (edgeCorona_adj_inl_inl.mpr huv)).le.trans
              (by norm_num)
        | inr ew' =>
          obtain ⟨v, hv⟩ := exists_mem_edge ew'.1
          by_cases huv : u = v
          · subst huv
            exact ((edist_eq_one_iff_adj (G := G)).mpr (edgeCorona_adj_inl_inr.mpr hv)).le.trans
              (by norm_num)
          · let p : G.Walk (.inl u) (.inr ew') :=
              Walk.cons (edgeCorona_adj_inl_inl.mpr huv)
                (Walk.cons (edgeCorona_adj_inl_inr.mpr hv) Walk.nil)
            exact (edist_le (G := G) p).trans_eq (by simp [p])
      have hstep : G.edist (.inr (e, w)) z₀ ≤ 3 :=
        G.edist_triangle.trans
          (add_le_add ((edist_eq_one_iff_adj (G := G)).mpr
            (edgeCorona_adj_inr_inl.mpr hu)).le hud)
      exact (colorEDist_le_edist_of_eq hcz₀).trans hstep
    cases hd : colorEDist G c (.inr (e, w)) μ with
    | top => rw [hd] at hle3; simp at hle3
    | coe k =>
      rw [hd] at hge2 hle3; norm_cast at hge2 hle3
      rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> simp
  have hdist_eq_two : ∀ (e : (completeGraph V).edgeSet) (w : W), b e = μ →
      colorEDist G c (.inr (e, w)) μ = 2 := by
    intro e w₀ hbe
    by_contra hne2
    have hd3 : colorEDist G c (.inr (e, w₀)) μ = 3 := (hdist_23 e w₀ hbe).resolve_left hne2
    have hno_core : ∀ x : V, c (.inl x) ≠ μ := fun x hcx ↦ by
      obtain ⟨u, hu⟩ := exists_mem_edge e
      have hud : G.edist (.inl u) (.inl x) ≤ 1 := by
        by_cases hux : u = x
        · subst hux; simp
        · exact ((edist_eq_one_iff_adj (G := G)).mpr (edgeCorona_adj_inl_inl.mpr hux)).le
      have hle2 : colorEDist G c (.inr (e, w₀)) μ ≤ 2 :=
        (colorEDist_le_edist_of_eq hcx).trans
          (G.edist_triangle.trans
            (add_le_add ((edist_eq_one_iff_adj (G := G)).mpr
              (edgeCorona_adj_inr_inl.mpr hu)).le hud))
      rw [hd3] at hle2; norm_num at hle2
    have hinc_omit : ∀ (f : (completeGraph V).edgeSet) (u : V),
        u ∈ e.1 → u ∈ f.1 → b f = μ := by
      intro f u hue huf
      by_contra hbf
      obtain ⟨wf, hwf⟩ := hb_surj_compl f μ (Ne.symm hbf)
      let p : G.Walk (.inr (e, w₀)) (.inr (f, wf)) :=
        Walk.cons (edgeCorona_adj_inr_inl.mpr hue)
          (Walk.cons (edgeCorona_adj_inl_inr.mpr huf) Walk.nil)
      have hle2 : colorEDist G c (.inr (e, w₀)) μ ≤ 2 :=
        (colorEDist_le_edist_of_eq hwf).trans ((edist_le (G := G) p).trans_eq (by simp [p]))
      rw [hd3] at hle2; norm_num at hle2
    rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (completeGraph V).ne_of_adj he₀
      obtain ⟨a, b', d, hab, had, hbd⟩ := exists_three_distinct hm
      have hex_z : ∃ z : V, z ≠ u ∧ z ≠ v := by
        by_cases hau : a = u
        · by_cases hbv : b' = v
          · exact ⟨d, hau ▸ had.symm, hbv ▸ hbd.symm⟩
          · exact ⟨b', hau ▸ hab.symm, hbv⟩
        · by_cases hav : a = v
          · by_cases hbu : b' = u
            · exact ⟨d, hbu ▸ hbd.symm, hav ▸ had.symm⟩
            · exact ⟨b', hbu, hav ▸ hab.symm⟩
          · exact ⟨a, hau, hav⟩
      obtain ⟨z, hzu, hzv⟩ := hex_z
      let f₁ : (completeGraph V).edgeSet := ⟨s(u, v), he₀⟩
      let f₂ : (completeGraph V).edgeSet := ⟨s(u, z), by simp [hzu.symm]⟩
      let f₃ : (completeGraph V).edgeSet := ⟨s(v, z), by simp [hzv.symm]⟩
      have hf12 : f₁ ≠ f₂ := fun h ↦ by
        have hm' : z ∈ s(u, v) := by
          rw [show s(u, v) = s(u, z) from congrArg Subtype.val h]; exact Sym2.mem_mk_right u z
        simp only [Sym2.mem_iff] at hm'; rcases hm' with rfl | rfl <;> contradiction
      have hf13 : f₁ ≠ f₃ := fun h ↦ by
        have hm' : z ∈ s(u, v) := by
          rw [show s(u, v) = s(v, z) from congrArg Subtype.val h]; exact Sym2.mem_mk_right v z
        simp only [Sym2.mem_iff] at hm'; rcases hm' with rfl | rfl <;> contradiction
      have hf23 : f₂ ≠ f₃ := fun h ↦ by
        have hm' : u ∈ s(v, z) := by
          rw [show s(v, z) = s(u, z) from (congrArg Subtype.val h).symm]
          exact Sym2.mem_mk_left u z
        simp only [Sym2.mem_iff] at hm'; rcases hm' with rfl | rfl <;> contradiction
      have hbf1 : b f₁ = μ := hbe
      have hbf2 : b f₂ = μ := hinc_omit f₂ u (Sym2.mem_mk_left u v) (Sym2.mem_mk_left u z)
      have hbf3 : b f₃ = μ := hinc_omit f₃ v (Sym2.mem_mk_right u v) (Sym2.mem_mk_left v z)
      let w₁ : W := Classical.arbitrary W
      have hd1 := hdist_23 f₁ w₁ hbf1
      have hd2 := hdist_23 f₂ w₁ hbf2
      have hd3' := hdist_23 f₃ w₁ hbf3
      have hex_pair : ∃ fa fb : (completeGraph V).edgeSet, fa ≠ fb ∧ b fa = μ ∧ b fb = μ ∧
          colorEDist G c (.inr (fa, w₁)) μ = colorEDist G c (.inr (fb, w₁)) μ := by
        rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2 <;> rcases hd3' with h3 | h3
        · exact ⟨f₁, f₂, hf12, hbf1, hbf2, h1.trans h2.symm⟩
        · exact ⟨f₁, f₂, hf12, hbf1, hbf2, h1.trans h2.symm⟩
        · exact ⟨f₁, f₃, hf13, hbf1, hbf3, h1.trans h3.symm⟩
        · exact ⟨f₂, f₃, hf23, hbf2, hbf3, h2.trans h3.symm⟩
        · exact ⟨f₂, f₃, hf23, hbf2, hbf3, h2.trans h3.symm⟩
        · exact ⟨f₁, f₃, hf13, hbf1, hbf3, h1.trans h3.symm⟩
        · exact ⟨f₁, f₂, hf12, hbf1, hbf2, h1.trans h2.symm⟩
        · exact ⟨f₁, f₂, hf12, hbf1, hbf2, h1.trans h2.symm⟩
      obtain ⟨fa, fb, hfab, hbfa, hbfb, hdeq⟩ := hex_pair
      obtain ⟨w₂, hw₂⟩ := hb_surj_compl fb (c (.inr (fa, w₁))) (hbfb ▸ hbfa ▸ hb_ne_flare fa w₁)
      have hshift : colorEDist G c (.inr (fb, w₂)) μ = colorEDist G c (.inr (fb, w₁)) μ := by
        simp only [colorEDist_def]
        congr 1; ext y; congr 1; ext hy
        exact edist_edgeCorona_inr_eq_of_notMem_flare fb w₂ w₁
          fun w h ↦ hb_ne_flare fb w
            ((congrArg c h).symm.trans ((Set.mem_singleton_iff.mp hy).trans hbfb.symm))
      have hsame : (.inr (fa, w₁) : V ⊕ ((completeGraph V).edgeSet × W)) = .inr (fb, w₂) :=
        hc.2 <| funext fun α ↦ by
          by_cases hα : α = μ
          · subst hα; rw [rainbowCode_apply, rainbowCode_apply, hshift, hdeq]
          · rw [hcode_flare_ne_mu fa w₁ α hbfa hα, hcode_flare_ne_mu fb w₂ α hbfb hα, hw₂]
      exact hfab (Prod.ext_iff.mp (Sum.inr.inj hsame)).1
  let w₁ : W := Classical.arbitrary W
  obtain ⟨w₂, hw₂⟩ := hb_surj_compl e₂ (c (.inr (e₁, w₁))) (hbeq ▸ hb_ne_flare e₁ w₁)
  have hsame : (.inr (e₁, w₁) : V ⊕ ((completeGraph V).edgeSet × W)) = .inr (e₂, w₂) :=
    hc.2 <| funext fun α ↦ by
      by_cases hα : α = μ
      · subst hα
        rw [rainbowCode_apply, rainbowCode_apply, hdist_eq_two e₁ w₁ rfl,
          hdist_eq_two e₂ w₂ hbeq.symm]
      · rw [hcode_flare_ne_mu e₁ w₁ α rfl hα, hcode_flare_ne_mu e₂ w₂ α hbeq.symm hα, hw₂]
  exact he12 (Prod.ext_iff.mp (Sum.inr.inj hsame)).1

private def skipTwoColors {n : ℕ} (a b : Fin (n + 2)) (hab : a < b) (w : Fin n) :
    Fin (n + 2) :=
  Fin.succAbove b (Fin.succAbove ⟨a.1, by omega⟩ w)

private lemma skipTwoColors_injective {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) :
    Function.Injective (skipTwoColors a b hab) :=
  (Fin.strictMono_succAbove b).injective.comp (Fin.strictMono_succAbove ⟨a.1, by omega⟩).injective

private lemma skipTwoColors_castSucc_eq {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) :
    Fin.succAbove b ⟨a.1, by omega⟩ = a := by
  have hlt : (⟨a.1, by omega⟩ : Fin (n + 1)).castSucc < b := hab
  exact (Fin.succAbove_of_castSucc_lt b ⟨a.1, by omega⟩ hlt).trans (Fin.ext rfl)

private lemma skipTwoColors_ne_left {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (w : Fin n) :
    skipTwoColors a b hab w ≠ a := by
  have hne : Fin.succAbove ⟨a.1, by omega⟩ w ≠ ⟨a.1, by omega⟩ := Fin.succAbove_ne _ w
  intro h
  exact hne
    ((Fin.strictMono_succAbove b).injective (h.trans (skipTwoColors_castSucc_eq hab).symm))

private lemma skipTwoColors_ne_right {n : ℕ} {a b : Fin (n + 2)} (hab : a < b) (w : Fin n) :
    skipTwoColors a b hab w ≠ b :=
  Fin.succAbove_ne b _

private lemma exists_skipTwoColors_eq {n : ℕ} {a b α : Fin (n + 2)} (hab : a < b)
    (ha : α ≠ a) (hb : α ≠ b) : ∃ w : Fin n, skipTwoColors a b hab w = α := by
  obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hb
  have hya : y ≠ ⟨a.1, by omega⟩ := fun h ↦ ha (hy.symm.trans (h ▸ skipTwoColors_castSucc_eq hab))
  obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq hya
  exact ⟨w, by simp [skipTwoColors, hw, hy]⟩

private lemma rvcl_edgeCorona_completeGraph_le_add_two {V W : Type*} [Fintype V] [Fintype W]
    (hm : 3 ≤ Fintype.card V) (hn : 2 ≤ Fintype.card W) (hmn : Fintype.card V ≤ Fintype.card W) :
    rvcl (edgeCorona (completeGraph V) (completeGraph W)) ≤ Fintype.card W + 2 := by
  classical
  set m := Fintype.card V
  set n := Fintype.card W
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Iso.rvcl_eq (edgeCoronaCongr (Iso.completeGraph (Fintype.equivFin V))
    (Iso.completeGraph (Fintype.equivFin W)))]
  let G := edgeCorona (completeGraph (Fin m)) (completeGraph (Fin n))
  let p₁ : (completeGraph (Fin m)).edgeSet → Fin (n + 2) := fun e ↦
    let ij := (edgeMinMax e).1
    if ij.1.1 + 1 < ij.2.1 then ⟨ij.1.1 + 1, by omega⟩
    else ⟨(ij.1.1 + 2) % m, by have := Nat.mod_lt (ij.1.1 + 2) (by omega : 0 < m); omega⟩
  let p₂ : (completeGraph (Fin m)).edgeSet → Fin (n + 2) := fun e ↦
    let ij := (edgeMinMax e).1
    if ij.1.1 + 1 < ij.2.1 then ⟨ij.2.1 + 1, by omega⟩ else ⟨n + 1, by omega⟩
  have hp_lt : ∀ e, p₁ e < p₂ e := fun e ↦ by
    have hlt := (edgeMinMax_spec e).1
    have hm' : 3 ≤ m := hm
    have hmn' : m ≤ n := hmn
    have hmod_lt : ((edgeMinMax e).1.1.1 + 2) % m < m := Nat.mod_lt _ (by omega)
    dsimp only [p₁, p₂]
    split_ifs <;> simp only [Fin.lt_def] <;> omega
  have hp_not_end : ∀ (e : (completeGraph (Fin m)).edgeSet) (u : Fin m),
      u ∈ e.1 → (⟨u.1, by omega⟩ : Fin (n + 2)) ≠ p₁ e ∧
        (⟨u.1, by omega⟩ : Fin (n + 2)) ≠ p₂ e := by
    intro e u hu
    obtain ⟨hlt, heq⟩ := edgeMinMax_spec e
    rw [heq, Sym2.mem_iff] at hu
    dsimp only [p₁, p₂]
    split_ifs with hgap
    · rcases hu with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> intro h <;>
        have h' := congrArg Fin.val h <;> simp at h' <;> omega
    · have hj : (edgeMinMax e).1.2.1 = (edgeMinMax e).1.1.1 + 1 := by omega
      have hmod_ne : (edgeMinMax e).1.1.1 ≠ ((edgeMinMax e).1.1.1 + 2) % m ∧
          (edgeMinMax e).1.2.1 ≠ ((edgeMinMax e).1.1.1 + 2) % m := by
        by_cases hwrap : (edgeMinMax e).1.1.1 + 2 < m
        · rw [Nat.mod_eq_of_lt hwrap]; omega
        · have heq_m : (edgeMinMax e).1.1.1 + 2 = m := by have := (edgeMinMax e).1.2.2; omega
          rw [heq_m, Nat.mod_self]; omega
      rcases hu with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> intro h <;>
        have h' := congrArg Fin.val h <;> dsimp only at h' <;> omega
  have hp_pair_inj : ∀ e₁ e₂ : (completeGraph (Fin m)).edgeSet,
      ({p₁ e₁, p₂ e₁} : Finset (Fin (n + 2))) = {p₁ e₂, p₂ e₂} → e₁ = e₂ := by
    intro e₁ e₂ hset
    have hlt1 := hp_lt e₁; have hlt2 := hp_lt e₂
    have hp12 : p₁ e₁ = p₁ e₂ ∧ p₂ e₁ = p₂ e₂ := by
      have hm1 : p₁ e₁ ∈ ({p₁ e₂, p₂ e₂} : Finset _) := hset ▸ Finset.mem_insert_self _ _
      have hm2 : p₂ e₁ ∈ ({p₁ e₂, p₂ e₂} : Finset _) :=
        hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exfalso; rw [h1, h2] at hlt1; exact lt_irrefl _ hlt1
      · exact ⟨h1, h2⟩
      · exfalso; rw [h1, h2] at hlt1; exact lt_asymm hlt1 hlt2
      · exfalso; rw [h1, h2] at hlt1; exact lt_irrefl _ hlt1
    have h1 := hp12.1; have h2 := hp12.2
    have he1 := (edgeMinMax_spec e₁).1; have he2 := (edgeMinMax_spec e₂).1
    dsimp only [p₁] at h1; dsimp only [p₂] at h2
    split_ifs at h1 h2 with g1 g2 g2
    · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2; dsimp only at h1' h2'
      exact edgeMinMax_injective (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
    · have h2' := congrArg Fin.val h2; dsimp only at h2'; have := (edgeMinMax e₁).1.2.2; omega
    · have h2' := congrArg Fin.val h2; dsimp only at h2'; have := (edgeMinMax e₂).1.2.2; omega
    · have h1' := congrArg Fin.val h1; dsimp only at h1'
      have hb1 := (edgeMinMax e₁).1.2.2
      have hb2 := (edgeMinMax e₂).1.2.2
      have hi1_eq_i2 : (edgeMinMax e₁).1.1.1 = (edgeMinMax e₂).1.1.1 := by
        by_cases hw1 : (edgeMinMax e₁).1.1.1 + 2 < m <;>
          by_cases hw2 : (edgeMinMax e₂).1.1.1 + 2 < m
        · rw [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2] at h1'; omega
        · have hs2 : (edgeMinMax e₂).1.1.1 + 2 = ((edgeMinMax e₂).1.1.1 + 2 - m) + m := by omega
          rw [Nat.mod_eq_of_lt hw1, hs2, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at h1'
          omega
        · have hs1 : (edgeMinMax e₁).1.1.1 + 2 = ((edgeMinMax e₁).1.1.1 + 2 - m) + m := by omega
          rw [hs1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt hw2] at h1'
          omega
        · have hs1 : (edgeMinMax e₁).1.1.1 + 2 = ((edgeMinMax e₁).1.1.1 + 2 - m) + m := by omega
          have hs2 : (edgeMinMax e₂).1.1.1 + 2 = ((edgeMinMax e₂).1.1.1 + 2 - m) + m := by omega
          rw [hs1, hs2, Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1'
          omega
      have hieq : (edgeMinMax e₁).1.1 = (edgeMinMax e₂).1.1 := Fin.ext hi1_eq_i2
      have hjeq : (edgeMinMax e₁).1.2 = (edgeMinMax e₂).1.2 := Fin.ext (by omega)
      exact edgeMinMax_injective (Subtype.ext (Prod.ext hieq hjeq))
  have edgeMinMax_mk : ∀ {a b : Fin m} (hab : a < b),
      (edgeMinMax ⟨s(a, b), by simp [hab.ne]⟩).1 = (a, b) := by
    intro a b hab
    let e₀ : (completeGraph (Fin m)).edgeSet := ⟨s(a, b), by simp [hab.ne]⟩
    have hspec := edgeMinMax_spec e₀
    have hm1 : (edgeMinMax e₀).1.1 ∈ s(a, b) := by
      have h := hspec.2; dsimp only [e₀] at h; rw [h]; exact Sym2.mem_mk_left _ _
    have hm2 : (edgeMinMax e₀).1.2 ∈ s(a, b) := by
      have h := hspec.2; dsimp only [e₀] at h; rw [h]; exact Sym2.mem_mk_right _ _
    have hlt' := hspec.1
    rcases Sym2.mem_iff.mp hm1 with h1 | h1 <;> rcases Sym2.mem_iff.mp hm2 with h2 | h2
    · rw [h1, h2] at hlt'; exact (lt_irrefl _ hlt').elim
    · exact Prod.ext h1 h2
    · rw [h1, h2] at hlt'; exact (lt_asymm hab hlt').elim
    · rw [h1, h2] at hlt'; exact (lt_irrefl _ hlt').elim
  have hp_of_eq : ∀ {e' : (completeGraph (Fin m)).edgeSet} {a b : Fin m},
      (edgeMinMax e').1 = (a, b) → a.1 + 1 < b.1 →
      ({p₁ e', p₂ e'} : Finset (Fin (n + 2))) = {⟨a.1 + 1, by omega⟩, ⟨b.1 + 1, by omega⟩} := by
    intro e' a b hmm hlt'
    have hp1' : p₁ e' = ⟨a.1 + 1, by omega⟩ := by
      simp only [p₁, hmm, hlt', ↓reduceIte]
    have hp2' : p₂ e' = ⟨b.1 + 1, by omega⟩ := by
      simp only [p₂, hmm, hlt', ↓reduceIte]
    rw [hp1', hp2']
  have hex_disj_inc : ∀ e : (completeGraph (Fin m)).edgeSet,
      ∃ (u : Fin m) (e' : (completeGraph (Fin m)).edgeSet),
        u ∈ e.1 ∧ u ∈ e'.1 ∧ Disjoint ({p₁ e, p₂ e} : Finset (Fin (n + 2))) {p₁ e', p₂ e'} := by
    intro e
    have hm' : 3 ≤ m := hm
    have hmn' : m ≤ n := hmn
    obtain ⟨hlt, heq⟩ := edgeMinMax_spec e
    set i := (edgeMinMax e).1.1; set j := (edgeMinMax e).1.2
    have hj_lt : j.1 < m := j.2
    by_cases hgap : i.1 + 1 < j.1
    · have hlt' : i < (⟨i.1 + 1, by omega⟩ : Fin m) := by simp [Fin.lt_def]
      let e' : (completeGraph (Fin m)).edgeSet := ⟨s(i, ⟨i.1 + 1, by omega⟩), by simp [hlt'.ne]⟩
      have he'mm : (edgeMinMax e').1 = (i, ⟨i.1 + 1, by omega⟩) := edgeMinMax_mk hlt'
      refine ⟨i, e', heq ▸ Sym2.mem_mk_left i j, Sym2.mem_mk_left _ _, ?_⟩
      rw [Finset.disjoint_left]
      intro α hα1 hα2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα1 hα2
      have hgap_mm : (edgeMinMax e).1.1.1 + 1 < (edgeMinMax e).1.2.1 := hgap
      simp only [p₁, p₂, hgap_mm, he'mm, Nat.lt_irrefl, ↓reduceIte] at hα1 hα2
      have hmod_eq : (i.1 + 2) % m = i.1 + 2 := Nat.mod_eq_of_lt (by omega)
      rcases hα1 with rfl | rfl <;> rcases hα2 with h2 | h2 <;>
        have h2' := congrArg Fin.val h2 <;> simp at h2' <;> omega
    · have hj : j.1 = i.1 + 1 := by omega
      have hgap_mm : ¬ ((edgeMinMax e).1.1.1 + 1 < (edgeMinMax e).1.2.1) := hgap
      have hex_k : ∃ (u k : Fin m), u ∈ s(i, j) ∧ k ≠ u ∧
          (u.1 < k.1 → u.1 + 1 < k.1 ∧
            Disjoint ({p₁ e, p₂ e} : Finset (Fin (n + 2)))
              {⟨u.1 + 1, by omega⟩, ⟨k.1 + 1, by omega⟩}) ∧
          (k.1 < u.1 → k.1 + 1 < u.1 ∧
            Disjoint ({p₁ e, p₂ e} : Finset (Fin (n + 2)))
              {⟨k.1 + 1, by omega⟩, ⟨u.1 + 1, by omega⟩}) := by
        by_cases hi0 : i.1 = 0
        · refine ⟨i, ⟨2, by omega⟩, Sym2.mem_mk_left i j,
            by intro h; have := congrArg Fin.val h; simp at this; omega,
            fun _ ↦ ⟨by dsimp; omega, ?_⟩, fun h ↦ by dsimp at h; omega⟩
          rw [Finset.disjoint_left]; intro α hα1 hα2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hα1 hα2
          dsimp only [p₁, p₂] at hα1; simp only [hgap_mm, ↓reduceIte] at hα1
          have hmod : (i.1 + 2) % m = 2 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
          rcases hα1 with rfl | rfl <;> rcases hα2 with h2 | h2 <;>
            have h2' := congrArg Fin.val h2 <;> dsimp only at h2' <;>
            (try rw [hmod] at h2') <;> omega
        · by_cases hi1 : i.1 = 1
          · by_cases hm3 : m = 3
            · refine ⟨j, ⟨0, by omega⟩, Sym2.mem_mk_right i j,
                by intro h; have := congrArg Fin.val h; simp at this; omega,
                fun h ↦ by dsimp at h; omega, fun _ ↦ ⟨by dsimp; omega, ?_⟩⟩
              rw [Finset.disjoint_left]; intro α hα1 hα2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hα1 hα2
              dsimp only [p₁, p₂] at hα1; simp only [hgap_mm, ↓reduceIte] at hα1
              have hmod : (i.1 + 2) % m = 0 := by rw [hi1, hm3]
              rcases hα1 with rfl | rfl <;> rcases hα2 with h2 | h2 <;>
                have h2' := congrArg Fin.val h2 <;> dsimp only at h2' <;>
                (try rw [hmod] at h2') <;> omega
            · refine ⟨i, ⟨3, by omega⟩, Sym2.mem_mk_left i j,
                by intro h; have := congrArg Fin.val h; simp at this; omega,
                fun _ ↦ ⟨by dsimp; omega, ?_⟩, fun h ↦ by dsimp at h; omega⟩
              rw [Finset.disjoint_left]; intro α hα1 hα2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hα1 hα2
              dsimp only [p₁, p₂] at hα1; simp only [hgap_mm, ↓reduceIte] at hα1
              have hmod : (i.1 + 2) % m = 3 := by rw [hi1]; exact Nat.mod_eq_of_lt (by omega)
              rcases hα1 with rfl | rfl <;> rcases hα2 with h2 | h2 <;>
                have h2' := congrArg Fin.val h2 <;> dsimp only at h2' <;>
                (try rw [hmod] at h2') <;> omega
          · refine ⟨i, ⟨0, by omega⟩, Sym2.mem_mk_left i j,
              by intro h; have := congrArg Fin.val h; simp at this; omega,
              fun h ↦ by dsimp at h; omega, fun _ ↦ ⟨by dsimp; omega, ?_⟩⟩
            rw [Finset.disjoint_left]; intro α hα1 hα2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hα1 hα2
            dsimp only [p₁, p₂] at hα1; simp only [hgap_mm, ↓reduceIte] at hα1
            have hmod_cases : (i.1 + 2) % m = 0 ∨ (i.1 + 2) % m = i.1 + 2 := by
              by_cases hwrap : i.1 + 2 < m
              · exact Or.inr (Nat.mod_eq_of_lt hwrap)
              · have heqm : i.1 + 2 = m := by omega
                exact Or.inl (by rw [heqm, Nat.mod_self])
            rcases hα1 with rfl | rfl <;> rcases hα2 with h2 | h2 <;>
              have h2' := congrArg Fin.val h2 <;> dsimp only at h2' <;>
              (rcases hmod_cases with hmod | hmod <;> try rw [hmod] at h2') <;> omega
      obtain ⟨u, k, hu_mem, hku, hfwd, hbwd⟩ := hex_k
      let e' : (completeGraph (Fin m)).edgeSet := ⟨s(u, k), by simp [hku.symm]⟩
      refine ⟨u, e', heq ▸ hu_mem, Sym2.mem_mk_left u k, ?_⟩
      rcases lt_or_gt_of_ne hku with hlt' | hgt'
      · obtain ⟨hg', hdisj⟩ := hbwd hlt'
        have he'_eq : e' = ⟨s(k, u), by simp [hlt'.ne]⟩ := Subtype.ext Sym2.eq_swap
        have he'mm : (edgeMinMax e').1 = (k, u) := he'_eq ▸ edgeMinMax_mk hlt'
        rwa [hp_of_eq he'mm hg']
      · obtain ⟨hg', hdisj⟩ := hfwd hgt'
        have he'mm : (edgeMinMax e').1 = (u, k) := edgeMinMax_mk hgt'
        rwa [hp_of_eq he'mm hg']
  let c : Fin m ⊕ ((completeGraph (Fin m)).edgeSet × Fin n) → Fin (n + 2) :=
    fun x ↦ match x with
    | .inl i => ⟨i.1, by omega⟩
    | .inr (e, w) => skipTwoColors (p₁ e) (p₂ e) (hp_lt e) w
  have hinj_inl : Function.Injective (c ∘ Sum.inl) := fun i j h ↦ Fin.ext (Fin.mk.inj h)
  have hrvp : IsRainbowVertexColoring G c :=
    isRainbowVertexColoring_edgeCorona_of_injective_inl connected_top.preconnected hinj_inl
  have hcode_inr : ∀ (e : (completeGraph (Fin m)).edgeSet) (w : Fin n) (α : Fin (n + 2)),
      rainbowCode G c (.inr (e, w)) α =
        if α = c (.inr (e, w)) then 0
        else if α ∈ ({p₁ e, p₂ e} : Finset (Fin (n + 2))) then 2 else 1 := by
    intro e w α
    rw [rainbowCode_apply]
    split_ifs with h0 h2
    · rw [h0, colorEDist_self]
    · have hne0 : c (.inr (e, w)) ≠ α := Ne.symm h0
      have hge2 : (2 : ℕ∞) ≤ colorEDist G c (.inr (e, w)) α := by
        have hne1 : colorEDist G c (.inr (e, w)) α ≠ 1 := by
          rw [ne_eq, colorEDist_eq_one_iff_exists_adj hne0]
          rintro ⟨y, hcy, hadj⟩
          cases y with
          | inl u =>
            obtain ⟨hn1, hn2⟩ := hp_not_end e u (edgeCorona_adj_inr_inl.mp hadj)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl
            · exact hn1 hcy
            · exact hn2 hcy
          | inr ew' =>
            rcases ew' with ⟨e', w'⟩
            have heq : e' = e := (edgeCorona_adj_inr_inr.mp hadj).1.symm
            rw [heq] at hcy
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with rfl | rfl
            · exact skipTwoColors_ne_left (hp_lt e) w' hcy
            · exact skipTwoColors_ne_right (hp_lt e) w' hcy
        exact Order.add_one_le_of_lt (lt_of_le_of_ne (one_le_colorEDist_of_ne hne0) hne1.symm)
      have hle2 : colorEDist G c (.inr (e, w)) α ≤ 2 := by
        obtain ⟨u, e', hue, hue', hdisj⟩ := hex_disj_inc e
        have hnot_mem : α ∉ ({p₁ e', p₂ e'} : Finset (Fin (n + 2))) :=
          Finset.disjoint_left.mp hdisj h2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_mem
        obtain ⟨w', hw'⟩ := exists_skipTwoColors_eq (hp_lt e') hnot_mem.1 hnot_mem.2
        have hcw' : c (.inr (e', w')) = α := hw'
        let p : G.Walk (.inr (e, w)) (.inr (e', w')) :=
          Walk.cons (edgeCorona_adj_inr_inl.mpr hue)
            (Walk.cons (edgeCorona_adj_inl_inr.mpr hue') Walk.nil)
        exact (colorEDist_le_edist_of_eq hcw').trans
          ((edist_le (G := G) p).trans_eq
            (by simp only [p, Walk.length_cons, Walk.length_nil]; rfl))
      exact le_antisymm hle2 hge2
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
      obtain ⟨w', hw'⟩ := exists_skipTwoColors_eq (hp_lt e) h2.1 h2.2
      have hww' : w ≠ w' := fun h ↦ h0 (by simp [c, h, hw'])
      exact (colorEDist_eq_one_iff_exists_adj (Ne.symm h0)).mpr
        ⟨.inr (e, w'), hw', edgeCorona_adj_inr_inr.mpr ⟨rfl, hww'⟩⟩
  have hcode_inl_two_subsingleton : ∀ (u : Fin m),
      ({α : Fin (n + 2) | rainbowCode G c (.inl u) α = 2}).Subsingleton := by
    intro u
    obtain ⟨a, b, d, hab, had, hbd⟩ :=
      exists_three_distinct (by simpa : 3 ≤ Fintype.card (Fin m))
    have hex_two : ∃ v₁ v₂ : Fin m, v₁ ≠ u ∧ v₂ ≠ u ∧ v₁ ≠ v₂ := by
      by_cases hau : a = u
      · exact ⟨b, d, hau ▸ hab.symm, hau ▸ had.symm, hbd⟩
      · by_cases hbu : b = u
        · exact ⟨a, d, hau, hbu ▸ hbd.symm, had⟩
        · exact ⟨a, b, hau, hbu, hab⟩
    obtain ⟨v₁, v₂, hv₁u, hv₂u, hv₁₂⟩ := hex_two
    let e₁ : (completeGraph (Fin m)).edgeSet := ⟨s(u, v₁), by simp [hv₁u.symm]⟩
    let e₂ : (completeGraph (Fin m)).edgeSet := ⟨s(u, v₂), by simp [hv₂u.symm]⟩
    have he12 : e₁ ≠ e₂ := fun h ↦ by
      have hmem : v₁ ∈ e₂.1 := (congrArg Subtype.val h) ▸ Sym2.mem_mk_right u v₁
      simp only [e₂, Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl
      · exact hv₁u rfl
      · exact hv₁₂ rfl
    have hle1 : ∀ α : Fin (n + 2),
        α ∉ ({p₁ e₁, p₂ e₁} : Finset (Fin (n + 2))) ∩ {p₁ e₂, p₂ e₂} →
        rainbowCode G c (.inl u) α ≤ 1 := by
      intro α hα
      by_cases h0 : α = c (.inl u)
      · rw [h0, rainbowCode_apply, colorEDist_self]; exact bot_le
      · rw [Finset.mem_inter, not_and_or] at hα
        rcases hα with hnot1 | hnot2
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot1
          obtain ⟨w₁, hw₁⟩ := exists_skipTwoColors_eq (hp_lt e₁) hnot1.1 hnot1.2
          have hcw₁ : c (.inr (e₁, w₁)) = α := hw₁
          exact (colorEDist_le_edist_of_eq hcw₁).trans
            ((edist_le (G := G)
              (Walk.cons (edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left u v₁)) Walk.nil)).trans_eq
              (by simp only [Walk.length_cons, Walk.length_nil]; rfl))
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot2
          obtain ⟨w₂, hw₂⟩ := exists_skipTwoColors_eq (hp_lt e₂) hnot2.1 hnot2.2
          have hcw₂ : c (.inr (e₂, w₂)) = α := hw₂
          exact (colorEDist_le_edist_of_eq hcw₂).trans
            ((edist_le (G := G)
              (Walk.cons (edgeCorona_adj_inl_inr.mpr (Sym2.mem_mk_left u v₂)) Walk.nil)).trans_eq
              (by simp only [Walk.length_cons, Walk.length_nil]; rfl))
    have hcard_inter :
        (({p₁ e₁, p₂ e₁} : Finset (Fin (n + 2))) ∩ {p₁ e₂, p₂ e₂}).card ≤ 1 := by
      have hc1 : ({p₁ e₁, p₂ e₁} : Finset (Fin (n + 2))).card = 2 :=
        Finset.card_pair (hp_lt e₁).ne
      have hne_set : ({p₁ e₁, p₂ e₁} : Finset (Fin (n + 2))) ≠ {p₁ e₂, p₂ e₂} :=
        fun h ↦ he12 (hp_pair_inj e₁ e₂ h)
      have hss : (({p₁ e₁, p₂ e₁} : Finset (Fin (n + 2))) ∩ {p₁ e₂, p₂ e₂}) ⊂
          {p₁ e₁, p₂ e₁} := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, fun h ↦ hne_set ?_⟩
        have hsub : ({p₁ e₁, p₂ e₁} : Finset (Fin (n + 2))) ⊆ {p₁ e₂, p₂ e₂} :=
          h ▸ Finset.inter_subset_right
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hc1, Finset.card_pair (hp_lt e₂).ne])
      have := Finset.card_lt_card hss
      omega
    intro α₁ hα₁ α₂ hα₂
    have hm1 : α₁ ∈ ({p₁ e₁, p₂ e₁} : Finset (Fin (n + 2))) ∩ {p₁ e₂, p₂ e₂} := by
      by_contra hnot; have := hle1 α₁ hnot; rw [hα₁] at this; norm_num at this
    have hm2 : α₂ ∈ ({p₁ e₁, p₂ e₁} : Finset (Fin (n + 2))) ∩ {p₁ e₂, p₂ e₂} := by
      by_contra hnot; have := hle1 α₂ hnot; rw [hα₂] at this; norm_num at this
    exact Finset.card_le_one.mp hcard_inter α₁ hm1 α₂ hm2
  refine rvcl_le_of_hasLocatingRainbowColoring ⟨by omega, c, hrvp, fun x y hxy ↦ ?_⟩
  cases x with
  | inl u₁ =>
    cases y with
    | inl u₂ =>
      exact congrArg Sum.inl (hinj_inl (eq_color_of_rainbowCode_eq (G := G) (c := c) hxy))
    | inr ew =>
      rcases ew with ⟨e, w⟩
      have hne1 : p₁ e ≠ c (.inr (e, w)) := (skipTwoColors_ne_left (hp_lt e) w).symm
      have hne2 : p₂ e ≠ c (.inr (e, w)) := (skipTwoColors_ne_right (hp_lt e) w).symm
      have h1 : rainbowCode G c (.inl u₁) (p₁ e) = 2 := by
        rw [hxy, hcode_inr]; simp only [hne1, Finset.mem_insert, true_or, ↓reduceIte]
      have h2 : rainbowCode G c (.inl u₁) (p₂ e) = 2 := by
        rw [hxy, hcode_inr]; simp only [hne2, Finset.mem_insert, Finset.mem_singleton, or_true,
          ↓reduceIte]
      exact ((hp_lt e).ne (hcode_inl_two_subsingleton u₁ h1 h2)).elim
  | inr ew =>
    cases y with
    | inl u₂ =>
      rcases ew with ⟨e, w⟩
      have hne1 : p₁ e ≠ c (.inr (e, w)) := (skipTwoColors_ne_left (hp_lt e) w).symm
      have hne2 : p₂ e ≠ c (.inr (e, w)) := (skipTwoColors_ne_right (hp_lt e) w).symm
      have h1 : rainbowCode G c (.inl u₂) (p₁ e) = 2 := by
        rw [← hxy, hcode_inr]; simp only [hne1, Finset.mem_insert, true_or, ↓reduceIte]
      have h2 : rainbowCode G c (.inl u₂) (p₂ e) = 2 := by
        rw [← hxy, hcode_inr]; simp only [hne2, Finset.mem_insert, Finset.mem_singleton, or_true,
          ↓reduceIte]
      exact ((hp_lt e).ne (hcode_inl_two_subsingleton u₂ h1 h2)).elim
    | inr ew₂ =>
      rcases ew with ⟨e₁, w₁⟩; rcases ew₂ with ⟨e₂, w₂⟩
      have hcol : c (.inr (e₁, w₁)) = c (.inr (e₂, w₂)) :=
        eq_color_of_rainbowCode_eq (G := G) (c := c) hxy
      have hset : ({p₁ e₁, p₂ e₁} : Finset (Fin (n + 2))) = {p₁ e₂, p₂ e₂} := by
        ext α
        by_cases h0 : α = c (.inr (e₁, w₁))
        · subst h0
          have ha1 : c (.inr (e₁, w₁)) ∉ ({p₁ e₁, p₂ e₁} : Finset (Fin (n + 2))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨skipTwoColors_ne_left (hp_lt e₁) w₁, skipTwoColors_ne_right (hp_lt e₁) w₁⟩
          have ha2 : c (.inr (e₁, w₁)) ∉ ({p₁ e₂, p₂ e₂} : Finset (Fin (n + 2))) := by
            rw [hcol]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨skipTwoColors_ne_left (hp_lt e₂) w₂, skipTwoColors_ne_right (hp_lt e₂) w₂⟩
          exact iff_of_false ha1 ha2
        · have h0' : α ≠ c (.inr (e₂, w₂)) := hcol ▸ h0
          have hα := congrFun hxy α
          rw [hcode_inr, hcode_inr] at hα
          simp only [h0, h0', ↓reduceIte] at hα
          by_cases h1 : α ∈ ({p₁ e₁, p₂ e₁} : Finset (Fin (n + 2))) <;>
            by_cases h2 : α ∈ ({p₁ e₂, p₂ e₂} : Finset (Fin (n + 2))) <;>
            simp only [h1, h2, ↓reduceIte] at hα
          · exact iff_of_true h1 h2
          · norm_num at hα
          · norm_num at hα
          · exact iff_of_false h1 h2
      have he : e₁ = e₂ := hp_pair_inj e₁ e₂ hset
      subst he
      exact congrArg (Sum.inr ∘ Prod.mk e₁) (skipTwoColors_injective (hp_lt e₁) hcol)

/-- For `3 ≤ m = Fintype.card V ≤ n = Fintype.card W`,
`rvcl (edgeCorona (completeGraph V) (completeGraph W)) = n + 1` if `|E(K_m)| - 1 ≤ n` and `n + 2`
otherwise. -/
theorem rvcl_edgeCorona_completeGraph_completeGraph {V W : Type*} [Fintype V] [Fintype W]
    (hm : 3 ≤ Fintype.card V) (hn : 2 ≤ Fintype.card W) (hmn : Fintype.card V ≤ Fintype.card W) :
    rvcl (edgeCorona (completeGraph V) (completeGraph W)) =
      if (completeGraph V).edgeSet.ncard - 1 ≤ Fintype.card W then Fintype.card W + 1
      else Fintype.card W + 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card' (completeGraph V).edgeSet, Set.toFinset_card,
    ← edgeFinset_card]
  split_ifs with hE
  · exact le_antisymm (rvcl_edgeCorona_completeGraph_le_add_one hm hn hmn hE)
      (card_add_one_le_rvcl_edgeCorona_completeGraph hm)
  · exact le_antisymm (rvcl_edgeCorona_completeGraph_le_add_two hm hn hmn)
      (add_two_le_rvcl_edgeCorona_completeGraph hm hn hE)

/-- Fin-indexed specialization of `rvcl_edgeCorona_completeGraph_completeGraph`. -/
theorem rvcl_edgeCorona_completeGraphFin {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) (hmn : m ≤ n) :
    rvcl (edgeCorona (completeGraph (Fin m)) (completeGraph (Fin n))) =
      if (completeGraph (Fin m)).edgeFinset.card - 1 ≤ n then n + 1 else n + 2 := by
  have hncard : (completeGraph (Fin m)).edgeSet.ncard =
      (completeGraph (Fin m)).edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card' (completeGraph (Fin m)).edgeSet, Set.toFinset_card,
      ← edgeFinset_card]
  rw [← hncard]
  simpa using rvcl_edgeCorona_completeGraph_completeGraph (V := Fin m) (W := Fin n)
    (by simpa) (by simpa) (by simpa)

end CompleteCoreRvcl

end Papers.arxiv_2410_09304
