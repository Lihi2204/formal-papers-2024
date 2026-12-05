module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dian Kastika Syofyan, Suhadi Wido Saputro, Edy Tri Baskoro, and Ira Apni Purwasih,
"On the locating-chromatic number of corona product of graphs", arXiv:2408.06746 (2024-08-13),
https://arxiv.org/abs/2408.06746. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_06746.TreeClassification

import Mathlib.Analysis.Real.Sqrt

/-!
# Locating-Chromatic Numbers of Coronas of Trees and Stars with Empty Graphs

Formalization of the main classification and star-corona theorems in Section 3 of Dian Kastika
Syofyan, Suhadi Wido Saputro, Edy Tri Baskoro, and Ira Apni Purwasih, *On the locating-chromatic
number of corona product of graphs* (`locating_corona.tex`,
`arXiv:2408.06746`):

1. **Exact dichotomy for `T_n ⊙ K̄_1` with `χ_L(T_n) = 3` (L277–310)**:
   `tree_corona_compl_top_fin_one_of_locatingChromaticNumber_eq_three`, proving in Lean under
   standard Lean axioms that `χ_L(T ⊙ K̄_1) = 3` when `T` is a subgraph of `P_6` or `G_3`, and
   `4` otherwise.
2. **Star corona formula (L313–358) and Erratum 3 counterexample (L321)**:
   `star_corona_compl_top_fin_one_eq` proving `χ_L(S_n ⊙ K̄_1) = ⌈√n⌉ + 1` for `4 ≤ n`, together
   with `erratum3_star_corona_l321_counterexample` refuting the L321 neighborhood-pigeonhole step
   on `S_5 ⊙ K̄_1`.

## Main declarations

- `Papers.arxiv_2408_06746.tree_corona_compl_top_fin_one_of_locatingChromaticNumber_eq_three`
- `Papers.arxiv_2408_06746.star_corona_compl_top_fin_one_eq`
- `Papers.arxiv_2408_06746.erratum3_star_corona_l321_counterexample`

## Source correspondence

- Section 3, Theorem (L277–310):
  `tree_corona_compl_top_fin_one_of_locatingChromaticNumber_eq_three`.
- Section 3, Theorem (L313–358): `star_corona_compl_top_fin_one_eq`.

## Formalization Notes

Documents and bypasses the L321 neighborhood-pigeonhole discrepancy via a direct pair-injection
bound on star leaves (`erratum3_star_corona_l321_counterexample`); see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_06746

open SimpleGraph

/-! ### 1. Exact Dichotomy for `T_n ⊙ K̄_1` with `χ_L(T_n) = 3` (L277–310) -/

section TreeDichotomyTheorem

private lemma isSubgraphOf_iso_right {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {H' : SimpleGraph U} (h : IsSubgraphOf G H) (e : H ≃g H') : IsSubgraphOf G H' := by
  obtain ⟨f, hinj, hadj⟩ := h
  exact ⟨e ∘ f, e.injective.comp hinj, fun u v huv ↦ e.map_adj_iff.mpr (hadj huv)⟩

private def iso_corona_bot_unit {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.corona (⊥ : SimpleGraph Unit) ≃g H.corona (⊥ : SimpleGraph Unit) :=
  Iso.coronaCongr e Iso.refl

private lemma not_isSubgraphOf_S113_disj :
    ¬ (IsSubgraphOf treeS113 (pathGraph 6) ∨ IsSubgraphOf treeS113 treeG3) :=
  not_or.mpr ⟨not_isSubgraphOf_treeS113_pathGraph, not_isSubgraphOf_treeS113_treeG3⟩

private lemma not_isSubgraphOf_D22_disj :
    ¬ (IsSubgraphOf treeD22 (pathGraph 6) ∨ IsSubgraphOf treeD22 treeG3) :=
  not_or.mpr ⟨not_isSubgraphOf_treeD22_pathGraph, not_isSubgraphOf_treeD22_treeG3⟩

/-- **Dichotomy for `T_n ⊙ K̄_1` when `χ_L(T_n) = 3` (`locating_corona.tex` L277–310)**:
for any finite tree `T` on `2 ≤ Nat.card V` vertices with `T.locatingChromaticNumber = 3`,
`χ_L(T ⊙ K̄_1) = 3` if `T` is isomorphic to a subgraph of `P_6` or `G_3 = S(1,2,2)`, and `4`
otherwise. -/
theorem tree_corona_compl_top_fin_one_of_locatingChromaticNumber_eq_three
    {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (_hn : 2 ≤ Nat.card V)
    (hchi : T.locatingChromaticNumber = 3) :
    ((IsSubgraphOf T (pathGraph 6) ∨ IsSubgraphOf T treeG3) →
        (T.corona (⊤ : SimpleGraph (Fin 1))ᶜ).locatingChromaticNumber = 3) ∧
      (¬ (IsSubgraphOf T (pathGraph 6) ∨ IsSubgraphOf T treeG3) →
        (T.corona (⊤ : SimpleGraph (Fin 1))ᶜ).locatingChromaticNumber = 4) := by
  classical
  have h3card : 3 ≤ Nat.card V := by
    by_contra! hlt
    have h2 : Nat.card V = 2 := by omega
    have := (hT.connected.locatingChromaticNumber_eq_two_iff _hn).mpr h2
    omega
  let n : ℕ := Nat.card V
  let ev : V ≃ Fin n := Finite.equivFin V
  let T' : SimpleGraph (Fin n) := T.comap ev.symm
  have hiso : T ≃g T' :=
    { toEquiv := ev
      map_rel_iff' := fun {a b} ↦ by simp [T'] }
  have hT' : T'.IsTree := (hiso.isTree_iff).mp hT
  have hchi' : T'.locatingChromaticNumber = 3 := hiso.locatingChromaticNumber_eq.symm.trans hchi
  have hsub_iff : (IsSubgraphOf T (pathGraph 6) ∨ IsSubgraphOf T treeG3) ↔
      (IsSubgraphOf T' (pathGraph 6) ∨ IsSubgraphOf T' treeG3) :=
    or_congr ⟨fun h ↦ isSubgraphOf_iso_left hiso.symm h, fun h ↦ isSubgraphOf_iso_left hiso h⟩
      ⟨fun h ↦ isSubgraphOf_iso_left hiso.symm h, fun h ↦ isSubgraphOf_iso_left hiso h⟩
  have hcor_eq : (T.corona (⊤ : SimpleGraph (Fin 1))ᶜ).locatingChromaticNumber =
      (T'.corona (⊥ : SimpleGraph Unit)).locatingChromaticNumber := by
    rw [locatingChromaticNumber_corona_compl_top_fin_one_eq]
    exact (iso_corona_bot_unit hiso).locatingChromaticNumber_eq
  rw [hcor_eq, hsub_iff]
  have hge3 : 3 ≤ (T'.corona (⊥ : SimpleGraph Unit)).locatingChromaticNumber := by
    have hconn : (T'.corona (⊥ : SimpleGraph Unit)).Connected :=
      hT'.connected.corona (⊥ : SimpleGraph Unit)
    refine hconn.three_le_locatingChromaticNumber_of_three_le_card ?_
    rw [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hle4 : (T'.corona (⊥ : SimpleGraph Unit)).locatingChromaticNumber ≤ 4 := by
    have hbd := (tree_corona_compl_top_bounds hT'
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) (by decide : 1 ≤ 1)).2
    rw [hchi', locatingChromaticNumber_corona_compl_top_fin_one_eq] at hbd
    exact hbd
  have hno_iso : ∀ u : Fin n, ∃ v : Fin n, T'.Adj u v := fun u ↦ by
    have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    obtain ⟨v, huv⟩ := exists_ne u
    obtain ⟨q⟩ := hT'.connected.preconnected u v
    cases q with
    | nil => exact absurd rfl huv
    | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
  by_cases hloc3 : (T'.corona (⊥ : SimpleGraph Unit)).LocatingColorable 3
  · have hn6 : n ≤ 6 := by
      simpa [Nat.card_eq_fintype_card] using
        card_le_six_of_locatingColorable_corona_bot_unit hno_iso hloc3
    have hchi3 : (T'.corona (⊥ : SimpleGraph Unit)).locatingChromaticNumber = 3 :=
      le_antisymm (locatingChromaticNumber_le hloc3) hge3
    have hsub_true : IsSubgraphOf T' (pathGraph 6) ∨ IsSubgraphOf T' treeG3 := by
      rcases tree_classified_iso h3card hn6 hT' hchi' with
        ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, h5⟩ | ⟨_, h6⟩
      · exact Or.inl (isSubgraphOf_iso_left e (isSubgraphOf_pathGraph_le (by decide)))
      · exact Or.inl (isSubgraphOf_iso_left e (isSubgraphOf_pathGraph_le (by decide)))
      · rcases h5 with h5 | h5
        · obtain ⟨e⟩ := h5
          exact Or.inl (isSubgraphOf_iso_left e (isSubgraphOf_pathGraph_le (by decide)))
        · obtain ⟨e⟩ := h5
          exact Or.inr (isSubgraphOf_iso_left e isSubgraphOf_treeS112)
      · rcases h6 with h6 | h6 | h6 | h6
        · obtain ⟨e⟩ := h6
          exact Or.inl (isSubgraphOf_iso_left e (isSubgraphOf_refl _))
        · obtain ⟨e⟩ := h6
          exact Or.inr (isSubgraphOf_iso_left e (isSubgraphOf_refl _))
        · obtain ⟨e⟩ := h6
          exact absurd ((iso_corona_bot_unit e).locatingColorable_iff 3 |>.mp hloc3)
            not_locatingColorable_treeS113_corona
        · obtain ⟨e⟩ := h6
          exact absurd ((iso_corona_bot_unit e).locatingColorable_iff 3 |>.mp hloc3)
            not_locatingColorable_treeD22_corona
    exact ⟨fun _ ↦ hchi3, fun hnot ↦ absurd hsub_true hnot⟩
  · have hge4 : 4 ≤ (T'.corona (⊥ : SimpleGraph Unit)).locatingChromaticNumber := by
      rw [le_locatingChromaticNumber_iff]
      intro l hl hlocl
      exact hloc3 (hlocl.mono (Nat.lt_succ_iff.mp hl))
    have hchi4 : (T'.corona (⊥ : SimpleGraph Unit)).locatingChromaticNumber = 4 :=
      le_antisymm hle4 hge4
    have hsub_false : ¬ (IsSubgraphOf T' (pathGraph 6) ∨ IsSubgraphOf T' treeG3) := by
      intro hsub
      have hn6 : n ≤ 6 := by
        rcases hsub with ⟨f, hinj, _⟩ | ⟨f, hinj, _⟩ <;>
          simpa using Fintype.card_le_of_injective f hinj
      rcases tree_classified_iso h3card hn6 hT' hchi' with
        ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, h5⟩ | ⟨_, h6⟩
      · exact hloc3 ((iso_corona_bot_unit e).locatingColorable_iff 3 |>.mpr
          locatingColorable_pathGraph_three_corona)
      · exact hloc3 ((iso_corona_bot_unit e).locatingColorable_iff 3 |>.mpr
          locatingColorable_pathGraph_four_corona)
      · rcases h5 with h5 | h5
        · obtain ⟨e⟩ := h5
          exact hloc3 ((iso_corona_bot_unit e).locatingColorable_iff 3 |>.mpr
            locatingColorable_pathGraph_five_corona)
        · obtain ⟨e⟩ := h5
          exact hloc3 ((iso_corona_bot_unit e).locatingColorable_iff 3 |>.mpr
            locatingColorable_treeS112_corona)
      · rcases h6 with h6 | h6 | h6 | h6
        · obtain ⟨e⟩ := h6
          exact hloc3 ((iso_corona_bot_unit e).locatingColorable_iff 3 |>.mpr
            locatingColorable_pathGraph_six_corona)
        · obtain ⟨e⟩ := h6
          exact hloc3 ((iso_corona_bot_unit e).locatingColorable_iff 3 |>.mpr
            locatingColorable_treeG3_corona)
        · obtain ⟨e⟩ := h6
          exact not_isSubgraphOf_S113_disj
            (hsub.imp (isSubgraphOf_iso_left e.symm) (isSubgraphOf_iso_left e.symm))
        · obtain ⟨e⟩ := h6
          exact not_isSubgraphOf_D22_disj
            (hsub.imp (isSubgraphOf_iso_left e.symm) (isSubgraphOf_iso_left e.symm))
    exact ⟨fun hsub ↦ absurd hsub hsub_false, fun _ ↦ hchi4⟩

end TreeDichotomyTheorem

/-! ### 2. Star Corona Formula (L313–358) and Erratum 3 (L321) -/

section StarCorona

private lemma star_corona_card_le_sq_sub_one {n l : ℕ} (r : Fin n)
    (hloc : ((starGraph r).corona (⊥ : SimpleGraph Unit)).LocatingColorable l) :
    n ≤ (l - 1) ^ 2 := by
  classical
  let H := (starGraph r).corona (⊥ : SimpleGraph Unit)
  obtain ⟨c, hc⟩ := hloc
  have hl_pos : 1 ≤ l := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ c (.inl r))
  let a0 := c (.inl r)
  let b0 := c (.inr (r, ()))
  have hab0 : a0 ≠ b0 :=
    hc.isProperColoring (corona_adj_inl_inr.mpr rfl : H.Adj (.inl r) (.inr (r, ())))
  let S := {p : Fin l × Fin l // p.1 ≠ a0 ∧ p.2 ≠ p.1 ∧ p ≠ (b0, a0)}
  let f : {i : Fin n // i ≠ r} → S := fun ⟨i, hir⟩ ↦
    ⟨(c (.inl i), c (.inr (i, ()))),
      (hc.isProperColoring (corona_adj_inl_inl.mpr (starGraph_center_adj hir.symm))).symm,
      (hc.isProperColoring (corona_adj_inl_inr.mpr rfl : H.Adj (.inl i) (.inr (i, ())))).symm,
      fun heq ↦ by
        have hci : c (.inl i) = b0 := congrArg Prod.fst heq
        have hci' : c (.inr (i, ())) = a0 := congrArg Prod.snd heq
        apply (Sum.inr_ne_inl : (.inr (r, ()) : Fin n ⊕ (Fin n × Unit)) ≠ .inl i)
        refine hc.injective_colorCode (funext fun x ↦ ?_)
        by_cases hx0 : x = a0
        · subst hx0
          have hL : H.colorClassEDist c (.inr (r, ())) a0 = 1 :=
            colorClassEDist_eq_one_of_adj (G := H) (u := .inl r)
              (corona_adj_inr_inl.mpr rfl) rfl hab0.symm
          have hR : H.colorClassEDist c (.inl i) a0 = 1 :=
            colorClassEDist_eq_one_of_adj (G := H) (u := .inl r)
              (corona_adj_inl_inl.mpr (starGraph_center_adj' hir.symm)) rfl
              (by rw [hci]; exact hab0.symm)
          rw [colorCode_apply, colorCode_apply, hL, hR]
        · by_cases hx1 : x = b0
          · subst hx1
            have hci_eq : c (.inl i) = c (.inr (r, ())) := hci
            rw [colorCode_apply, colorCode_apply]
            change H.colorClassEDist c (.inr (r, ())) (c (.inr (r, ()))) =
              H.colorClassEDist c (.inl i) (c (.inr (r, ())))
            rw [colorClassEDist_self, ← hci_eq, colorClassEDist_self]
          · rw [colorCode_apply, colorCode_apply, colorClassEDist_def, colorClassEDist_def]
            congr 1; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq]
            have hed : ∀ z, c z = x →
                H.edist (.inr (r, ())) z = H.edist (.inl i) z := fun z hzx ↦ by
              rcases z with w | ⟨w, ⟨⟩⟩
              · have hwr : w ≠ r := fun h ↦ hx0 (by rw [← hzx, h])
                have hwi : w ≠ i := fun h ↦ hx1 (by rw [← hzx, h, hci])
                rw [edist_corona_fiber_base, edist_corona_base_base]
                have hd1 : (starGraph r).edist r w = 1 :=
                  edist_eq_one_iff_adj.mpr (starGraph_center_adj hwr.symm)
                have hd2 : (starGraph r).edist i w = 2 := by
                  refine le_antisymm ?_ ?_
                  · calc (starGraph r).edist i w
                        ≤ (starGraph r).edist i r + (starGraph r).edist r w :=
                          (starGraph r).edist_triangle
                      _ = 1 + 1 := by
                          rw [edist_eq_one_iff_adj.mpr (starGraph_center_adj' hir.symm), hd1]
                      _ = 2 := by rfl
                  · refine Order.add_one_le_of_lt (lt_of_le_of_ne
                      (Order.one_le_iff_pos.mpr (edist_pos_of_ne hwi.symm)) fun h1 ↦ ?_)
                    have hadj := edist_eq_one_iff_adj.mp h1.symm
                    rw [starGraph_adj] at hadj
                    exact hadj.2.elim (fun h ↦ hir h) (fun h ↦ hwr h)
                rw [hd1, hd2]; rfl
              · have hwr : w ≠ r := fun h ↦ hx1 (by rw [← hzx, h])
                have hwi : w ≠ i := fun h ↦ hx0 (by rw [← hzx, h, hci'])
                rw [edist_corona_inr_inr_of_ne_fst _ _ hwr.symm, edist_corona_base_fiber]
                have hd1 : (starGraph r).edist r w = 1 :=
                  edist_eq_one_iff_adj.mpr (starGraph_center_adj hwr.symm)
                have hd2 : (starGraph r).edist i w = 2 := by
                  refine le_antisymm ?_ ?_
                  · calc (starGraph r).edist i w
                        ≤ (starGraph r).edist i r + (starGraph r).edist r w :=
                          (starGraph r).edist_triangle
                      _ = 1 + 1 := by
                          rw [edist_eq_one_iff_adj.mpr (starGraph_center_adj' hir.symm), hd1]
                      _ = 2 := by rfl
                  · refine Order.add_one_le_of_lt (lt_of_le_of_ne
                      (Order.one_le_iff_pos.mpr (edist_pos_of_ne hwi.symm)) fun h1 ↦ ?_)
                    have hadj := edist_eq_one_iff_adj.mp h1.symm
                    rw [starGraph_adj] at hadj
                    exact hadj.2.elim (fun h ↦ hir h) (fun h ↦ hwr h)
                rw [hd1, hd2]; rfl
            exact ⟨fun ⟨z, hzx, hd⟩ ↦ ⟨z, hzx, (hed z hzx).symm.trans hd⟩,
              fun ⟨z, hzx, hd⟩ ↦ ⟨z, hzx, (hed z hzx).trans hd⟩⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨i, hir⟩ ⟨j, hjr⟩ hij
    by_contra hne
    have hij_ne : i ≠ j := fun h ↦ hne (Subtype.ext h)
    have hci : c (.inl i) = c (.inl j) := congrArg (fun x ↦ x.1.1) hij
    have hci' : c (.inr (i, ())) = c (.inr (j, ())) := congrArg (fun x ↦ x.1.2) hij
    let σ : Fin n ≃ Fin n := Equiv.swap i j
    have hσr : σ r = r := Equiv.swap_apply_of_ne_of_ne hir.symm hjr.symm
    let eσ : starGraph r ≃g starGraph r :=
      { toEquiv := σ
        map_rel_iff' := fun {a b} ↦ by
          simp only [starGraph_adj]
          exact and_congr σ.injective.ne_iff
            (or_congr ⟨fun h ↦ σ.injective (h.trans hσr.symm), fun h ↦ h ▸ hσr⟩
              ⟨fun h ↦ σ.injective (h.trans hσr.symm), fun h ↦ h ▸ hσr⟩) }
    let eH : H ≃g H := Iso.coronaCongr eσ Iso.refl
    have hce : c ∘ eH = c := by
      funext x
      rcases x with w | ⟨w, ⟨⟩⟩
      · change c (.inl (σ w)) = c (.inl w)
        by_cases hwi : w = i
        · subst hwi; simp [σ, hci]
        · by_cases hwj : w = j
          · subst hwj; simp [σ, hci]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hwi hwj]
      · change c (.inr (σ w, ())) = c (.inr (w, ()))
        by_cases hwi : w = i
        · subst hwi; simp [σ, hci']
        · by_cases hwj : w = j
          · subst hwj; simp [σ, hci']
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hwi hwj]
    have heHi : eH (.inl i) = .inl j := by rw [Iso.coronaCongr_apply_inl]; simp [eσ, σ]
    have hcode : H.colorCode c (.inl i) = H.colorCode c (.inl j) := by
      have hcomp := eH.colorCode_comp c (.inl i)
      rwa [hce, heHi] at hcomp
    exact hij_ne (Sum.inl.inj (hc.injective_colorCode hcode))
  have hle_card := Fintype.card_le_of_injective f hf_inj
  have hcard_dom : Fintype.card {i : Fin n // i ≠ r} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hcard_S : Fintype.card S = (l - 1) ^ 2 - 1 := by
    let T0 := {p : Fin l × Fin l // p.1 ≠ a0 ∧ p.2 ≠ p.1}
    have hcard_T0 : Fintype.card T0 = (l - 1) ^ 2 := by
      let e0 : T0 ≃ Σ x : {x : Fin l // x ≠ a0}, {y : Fin l // y ≠ x.1} :=
        { toFun := fun ⟨⟨x, y⟩, hx, hy⟩ ↦ ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
          invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨(x, y), hx, hy⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e0, Fintype.card_sigma]
      have h1 : ∀ x : {x : Fin l // x ≠ a0},
          Fintype.card {y : Fin l // y ≠ x.1} = l - 1 := fun x ↦ by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin, smul_eq_mul, sq]
    let pba : T0 := ⟨(b0, a0), hab0.symm, hab0⟩
    have hS_iso : S ≃ {q : T0 // q ≠ pba} :=
      { toFun := fun ⟨p, h1, h2, h3⟩ ↦ ⟨⟨p, h1, h2⟩, fun h ↦ h3 (congrArg Subtype.val h)⟩
        invFun := fun ⟨⟨p, h1, h2⟩, h3⟩ ↦ ⟨p, h1, h2, fun h ↦ h3 (Subtype.ext h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr hS_iso, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard_T0]
  rw [hcard_dom, hcard_S] at hle_card
  have h1sq : 1 ≤ (l - 1) ^ 2 := by
    by_contra! hlt0
    have hz : (l - 1) ^ 2 = 0 := Nat.lt_one_iff.mp hlt0
    have hl1 : l = 1 := by
      have : l - 1 = 0 := (Nat.pow_eq_zero.mp hz).1
      omega
    subst hl1
    exact hab0 (Subsingleton.elim a0 b0)
  omega

private lemma ceil_sqrt_props {n : ℕ} (hn : 4 ≤ n) :
    let k := Nat.ceil (Real.sqrt n)
    2 ≤ k ∧ n ≤ k ^ 2 ∧ (k - 1) ^ 2 < n := by
  intro k
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt n := by
    rw [Real.lt_sqrt (by norm_num)]
    exact_mod_cast (by omega : 1 ^ 2 < n)
  have hk_ge2 : 2 ≤ k := by
    have hk_gt1 : 1 < k := Nat.one_lt_cast.mp (lt_of_lt_of_le hsqrt_gt1 (Nat.le_ceil _))
    omega
  have hle_sq : n ≤ k ^ 2 := by
    have hle_r : (n : ℝ) ≤ (k : ℝ) ^ 2 := by
      calc (n : ℝ) = (Real.sqrt n) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
        _ ≤ (k : ℝ) ^ 2 := by
            gcongr
            exact Nat.le_ceil _
    exact_mod_cast hle_r
  have hlt_sq : (k - 1) ^ 2 < n := by
    have hlt_r : ((k - 1 : ℕ) : ℝ) < Real.sqrt n := by
      have hk1 : (k : ℝ) - 1 < Real.sqrt n := by
        linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg n)]
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hsq : ((k - 1 : ℕ) : ℝ) ^ 2 < (n : ℝ) := by
      calc ((k - 1 : ℕ) : ℝ) ^ 2
          < (Real.sqrt n) ^ 2 := by gcongr
        _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
    exact_mod_cast hsq
  exact ⟨hk_ge2, hle_sq, hlt_sq⟩

private lemma star_corona_upper {n : ℕ} (hn : 4 ≤ n) (r : Fin n) :
    ((starGraph r).corona (⊥ : SimpleGraph Unit)).LocatingColorable
      (Nat.ceil (Real.sqrt n) + 1) := by
  let k := Nat.ceil (Real.sqrt n)
  obtain ⟨hk2, hle_sq, _⟩ := ceil_sqrt_props hn
  let idx : Fin n → ℕ := fun i ↦ if i.val < r.val then i.val else i.val - 1
  have hidx_lt : ∀ i : Fin n, i ≠ r → idx i < n - 1 := fun i hir ↦ by
    dsimp only [idx]
    have hi := i.isLt; have hr := r.isLt
    have hne := Fin.val_ne_of_ne hir
    split_ifs <;> omega
  have hidx_inj : ∀ i j : Fin n, i ≠ r → j ≠ r → idx i = idx j → i = j := fun i j hi hj heq ↦ by
    dsimp only [idx] at heq
    have hni := Fin.val_ne_of_ne hi; have hnj := Fin.val_ne_of_ne hj
    split_ifs at heq with h1 h2 <;> exact Fin.ext (by omega)
  have hk_pos : 0 < k := by omega
  have hq_lt : ∀ i : Fin n, i ≠ r → idx i / k < k := fun i hir ↦ by
    have h1 := hidx_lt i hir
    have h2 : idx i < k * k := by
      calc idx i < n - 1 := h1
        _ ≤ k ^ 2 := Nat.le_trans (Nat.sub_le n 1) hle_sq
        _ = k * k := sq k
    exact Nat.div_lt_of_lt_mul h2
  have hrem_lt : ∀ i : Fin n, i ≠ r → idx i % k < k := fun i _ ↦ Nat.mod_lt _ hk_pos
  let c : Fin n ⊕ (Fin n × Unit) → Fin (k + 1)
    | .inl i => if hi : i = r then ⟨0, by omega⟩ else ⟨idx i / k + 1, by
        have := hq_lt i hi; omega⟩
    | .inr (i, ()) => if hi : i = r then ⟨k, by omega⟩ else
        let q1 := idx i / k + 1
        let s := k - idx i % k
        ⟨if q1 < s then s else s - 1, by
          have hs := hrem_lt i hi
          split_ifs <;> omega⟩
  have hc_r : c (.inl r) = ⟨0, by omega⟩ := by simp [c]
  have hc_r' : c (.inr (r, ())) = ⟨k, by omega⟩ := by simp [c]
  have hc_inl : ∀ {i} (hi : i ≠ r), c (.inl i) = ⟨idx i / k + 1, by
      have := hq_lt i hi; omega⟩ := fun hi ↦ by dsimp [c]; exact dite_eq_right (fun h ↦ absurd h hi)
  have hc_inr : ∀ {i} (hi : i ≠ r),
      c (.inr (i, ())) = ⟨if idx i / k + 1 < k - idx i % k then k - idx i % k
        else k - idx i % k - 1, by have := hrem_lt i hi; split_ifs <;> omega⟩ :=
    fun hi ↦ by dsimp [c]; exact dite_eq_right (fun h ↦ absurd h hi)
  have hc_inl_ne_zero : ∀ {i}, i ≠ r → c (.inl i) ≠ ⟨0, by omega⟩ := fun {i} hi h ↦ by
    rw [hc_inl hi] at h
    exact Nat.succ_ne_zero _ (Fin.mk.inj h)
  have hc_pair_inj : ∀ {i j : Fin n}, i ≠ r → j ≠ r →
      c (.inl i) = c (.inl j) → c (.inr (i, ())) = c (.inr (j, ())) → i = j := by
    intro i j hi hj h1 h2
    rw [hc_inl hi, hc_inl hj] at h1
    have hq : idx i / k = idx j / k := by have hv1 := Fin.mk.inj h1; omega
    rw [hc_inr hi, hc_inr hj, hq] at h2
    have hr1 := hrem_lt i hi; have hr2 := hrem_lt j hj
    have hrem : idx i % k = idx j % k := by
      have hv2 := Fin.mk.inj h2
      split_ifs at hv2 with ha hb <;> omega
    exact hidx_inj i j hi hj
      (by rw [← Nat.div_add_mod (idx i) k, ← Nat.div_add_mod (idx j) k, hq, hrem])
  have hj0 : ∃ j₀ : Fin n, j₀ ≠ r ∧ c (.inl j₀) = ⟨1, by omega⟩ := by
    let j₀ : Fin n := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hjr : j₀ ≠ r := by
      dsimp only [j₀]
      split_ifs with h0
      · exact Fin.ne_of_val_ne (by simp only; omega)
      · exact Fin.ne_of_val_ne (by simp only; omega)
    have hidx0 : idx j₀ = 0 := by
      dsimp only [idx, j₀]
      split_ifs with h0 <;> simp_all
    refine ⟨j₀, hjr, ?_⟩
    rw [hc_inl hjr]
    simp only [hidx0, Nat.zero_div, Nat.zero_add]
  have hprop : ((starGraph r).corona (⊥ : SimpleGraph Unit)).IsProperColoring c := by
    rintro (u | ⟨u, ⟨⟩⟩) (v | ⟨v, ⟨⟩⟩) hadj
    · rw [corona_adj_inl_inl, starGraph_adj] at hadj
      rcases hadj with ⟨hne, rfl | rfl⟩
      · intro h; rw [hc_r] at h; exact hc_inl_ne_zero hne.symm h.symm
      · intro h; rw [hc_r] at h; exact hc_inl_ne_zero hne h
    · obtain rfl : u = v := corona_adj_inl_inr.mp hadj
      by_cases hur : u = r
      · rw [hur, hc_r, hc_r']; intro h; have := congrArg Fin.val h; simp at this; omega
      · have hr_u := hrem_lt u hur
        have hq_u := hq_lt u hur
        rw [hc_inl hur, hc_inr hur]
        intro h; have hv := Fin.mk.inj h
        split_ifs at hv <;> omega
    · obtain rfl : u = v := corona_adj_inr_inl.mp hadj
      by_cases hur : u = r
      · rw [hur, hc_r', hc_r]; intro h; have := congrArg Fin.val h; simp at this; omega
      · have hr_u := hrem_lt u hur
        have hq_u := hq_lt u hur
        rw [hc_inr hur, hc_inl hur]
        intro h; have hv := Fin.mk.inj h
        split_ifs at hv <;> omega
    · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hadj; simp at hbot
  refine ⟨c, isLocatingColoring_of_adj_color hprop fun u v huv hce ↦ ?_⟩
  rcases u with u | ⟨u, ⟨⟩⟩ <;> rcases v with v | ⟨v, ⟨⟩⟩
  · by_cases hur : u = r
    · rw [hur, hc_r] at hce
      by_cases hvr : v = r
      · rw [hur, hvr] at huv; exact absurd rfl huv
      · exact absurd hce (hc_inl_ne_zero hvr).symm
    · by_cases hvr : v = r
      · rw [hvr, hc_r] at hce
        exact absurd hce.symm (hc_inl_ne_zero hur).symm
      · have hne_uv : u ≠ v := fun h ↦ huv (congrArg Sum.inl h)
        have hne_leaf : c (.inr (u, ())) ≠ c (.inr (v, ())) := fun h ↦
          hne_uv (hc_pair_inj hur hvr hce h)
        by_cases h0u : c (.inr (u, ())) = ⟨0, by omega⟩
        · have h0v : c (.inr (v, ())) ≠ ⟨0, by omega⟩ := fun h ↦ hne_leaf (h0u.trans h.symm)
          refine ⟨c (.inr (v, ())), ?_, Or.inr ⟨⟨.inr (v, ()), corona_adj_inl_inr.mpr rfl, rfl⟩,
            fun w hwu ↦ ?_⟩⟩
          · exact (hce ▸ hprop (corona_adj_inl_inr.mpr rfl :
              ((starGraph r).corona (⊥ : SimpleGraph Unit)).Adj (.inl v) (.inr (v, ())))).symm
          · rcases w with z | ⟨z, ⟨⟩⟩
            · rw [corona_adj_inl_inl, starGraph_adj] at hwu
              obtain rfl : z = r := hwu.2.resolve_left hur
              rw [hc_r]; exact h0v.symm
            · obtain rfl : z = u := (corona_adj_inl_inr.mp hwu).symm
              rw [h0u]; exact h0v.symm
        · refine ⟨c (.inr (u, ())), ?_, Or.inl ⟨⟨.inr (u, ()), corona_adj_inl_inr.mpr rfl, rfl⟩,
            fun w hwv ↦ ?_⟩⟩
          · exact (hprop (corona_adj_inl_inr.mpr rfl :
              ((starGraph r).corona (⊥ : SimpleGraph Unit)).Adj (.inl u) (.inr (u, ())))).symm
          · rcases w with z | ⟨z, ⟨⟩⟩
            · rw [corona_adj_inl_inl, starGraph_adj] at hwv
              obtain rfl : z = r := hwv.2.resolve_left hvr
              rw [hc_r]; exact Ne.symm h0u
            · obtain rfl : z = v := (corona_adj_inl_inr.mp hwv).symm
              exact hne_leaf.symm
  · by_cases hur : u = r
    · by_cases hvr : v = r
      · rw [hur, hvr] at hce
        exact absurd (corona_adj_inl_inr.mpr rfl :
          ((starGraph r).corona (⊥ : SimpleGraph Unit)).Adj (.inl r) (.inr (r, ())))
          (fun hadj ↦ hprop hadj hce)
      · obtain ⟨j₀, hj₀r, hj₀c⟩ := hj0
        have h1ne_k : (⟨1, by omega⟩ : Fin (k + 1)) ≠ ⟨k, by omega⟩ :=
          Fin.ne_of_val_ne (by simp only; omega)
        by_cases h1 : c (.inl v) = ⟨1, by omega⟩
        · refine ⟨⟨k, by omega⟩, by rw [hur, hc_r]; exact Fin.ne_of_val_ne (by simp; omega),
            Or.inl ⟨⟨.inr (r, ()),
              by rw [hur]; exact (corona_adj_inl_inr.mpr rfl :
                ((starGraph r).corona (⊥ : SimpleGraph Unit)).Adj (.inl r) (.inr (r, ()))), hc_r'⟩,
              fun w hwv ↦ ?_⟩⟩
          rcases w with z | ⟨z, ⟨⟩⟩
          · obtain rfl : z = v := (corona_adj_inr_inl.mp hwv).symm
            rw [h1]; exact h1ne_k
          · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hwv; simp at hbot
        · refine ⟨⟨1, by omega⟩, by rw [hur, hc_r]; exact Fin.ne_of_val_ne (by simp),
            Or.inl ⟨⟨.inl j₀,
              by rw [hur]; exact corona_adj_inl_inl.mpr (starGraph_center_adj hj₀r.symm), hj₀c⟩,
              fun w hwv ↦ ?_⟩⟩
          rcases w with z | ⟨z, ⟨⟩⟩
          · obtain rfl : z = v := (corona_adj_inr_inl.mp hwv).symm
            exact h1
          · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hwv; simp at hbot
    · by_cases hvr : v = r
      · have hcu_eq_k : c (.inl u) = ⟨k, by omega⟩ := by rw [hce, hvr, hc_r']
        have hq_eq : idx u / k + 1 = k := by
          rw [hc_inl hur] at hcu_eq_k
          exact Fin.mk.inj hcu_eq_k
        have hrem_lt' : idx u % k ≤ k - 2 := by
          have h1 := hidx_lt u hur
          have hdm := Nat.div_add_mod (idx u) k
          have hdiv_eq : idx u / k = k - 1 := by omega
          rw [hdiv_eq] at hdm
          have hsq'' : k * (k - 1) + k = k ^ 2 := by
            rw [sq, Nat.mul_sub_left_distrib, mul_one]
            exact Nat.sub_add_cancel (Nat.le_mul_self k)
          have h1' : idx u + 1 < k ^ 2 :=
            lt_of_le_of_lt h1 (lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hle_sq)
          rw [← hdm, ← hsq''] at h1'
          omega
        have hcu'_ne_0 : c (.inr (u, ())) ≠ ⟨0, by omega⟩ := by
          rw [hc_inr hur]
          intro h; have hv := Fin.mk.inj h
          split_ifs at hv <;> omega
        refine ⟨c (.inr (u, ())), ?_, Or.inl ⟨⟨.inr (u, ()), corona_adj_inl_inr.mpr rfl, rfl⟩,
          fun w hwr ↦ ?_⟩⟩
        · exact (hprop (corona_adj_inl_inr.mpr rfl :
            ((starGraph r).corona (⊥ : SimpleGraph Unit)).Adj (.inl u) (.inr (u, ())))).symm
        · rcases w with z | ⟨z, ⟨⟩⟩
          · obtain rfl : z = v := (corona_adj_inr_inl.mp hwr).symm
            rw [hvr, hc_r]; exact Ne.symm hcu'_ne_0
          · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hwr; simp at hbot
      · refine ⟨⟨0, by omega⟩, (hc_inl_ne_zero hur).symm,
          Or.inl ⟨⟨.inl r, corona_adj_inl_inl.mpr (starGraph_center_adj' (Ne.symm hur)), hc_r⟩,
            fun w hwv ↦ ?_⟩⟩
        rcases w with z | ⟨z, ⟨⟩⟩
        · obtain rfl : z = v := (corona_adj_inr_inl.mp hwv).symm
          exact hc_inl_ne_zero hvr
        · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hwv; simp at hbot
  · by_cases hvr : v = r
    · by_cases hur : u = r
      · rw [hur, hvr] at hce
        exact absurd (corona_adj_inr_inl.mpr rfl :
          ((starGraph r).corona (⊥ : SimpleGraph Unit)).Adj (.inr (r, ())) (.inl r))
          (fun hadj ↦ hprop hadj hce)
      · obtain ⟨j₀, hj₀r, hj₀c⟩ := hj0
        have h1ne_k : (⟨1, by omega⟩ : Fin (k + 1)) ≠ ⟨k, by omega⟩ :=
          Fin.ne_of_val_ne (by simp only; omega)
        by_cases h1 : c (.inl u) = ⟨1, by omega⟩
        · refine ⟨⟨k, by omega⟩,
            by rw [hce, hvr, hc_r]; exact Fin.ne_of_val_ne (by simp; omega),
            Or.inr ⟨⟨.inr (r, ()),
              by rw [hvr]; exact (corona_adj_inl_inr.mpr rfl :
                ((starGraph r).corona (⊥ : SimpleGraph Unit)).Adj (.inl r) (.inr (r, ()))), hc_r'⟩,
              fun w hwu ↦ ?_⟩⟩
          rcases w with z | ⟨z, ⟨⟩⟩
          · obtain rfl : z = u := (corona_adj_inr_inl.mp hwu).symm
            rw [h1]; exact h1ne_k
          · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hwu; simp at hbot
        · refine ⟨⟨1, by omega⟩,
            by rw [hce, hvr, hc_r]; exact Fin.ne_of_val_ne (by simp),
            Or.inr ⟨⟨.inl j₀,
              by rw [hvr]; exact corona_adj_inl_inl.mpr (starGraph_center_adj hj₀r.symm), hj₀c⟩,
              fun w hwu ↦ ?_⟩⟩
          rcases w with z | ⟨z, ⟨⟩⟩
          · obtain rfl : z = u := (corona_adj_inr_inl.mp hwu).symm
            exact h1
          · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hwu; simp at hbot
    · by_cases hur : u = r
      · have hcv_eq_k : c (.inl v) = ⟨k, by omega⟩ := by rw [← hce, hur, hc_r']
        have hq_eq : idx v / k + 1 = k := by
          rw [hc_inl hvr] at hcv_eq_k
          exact Fin.mk.inj hcv_eq_k
        have hrem_lt' : idx v % k ≤ k - 2 := by
          have h1 := hidx_lt v hvr
          have hdm := Nat.div_add_mod (idx v) k
          have hdiv_eq : idx v / k = k - 1 := by omega
          rw [hdiv_eq] at hdm
          have hsq'' : k * (k - 1) + k = k ^ 2 := by
            rw [sq, Nat.mul_sub_left_distrib, mul_one]
            exact Nat.sub_add_cancel (Nat.le_mul_self k)
          have h1' : idx v + 1 < k ^ 2 :=
            lt_of_le_of_lt h1 (lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hle_sq)
          rw [← hdm, ← hsq''] at h1'
          omega
        have hcv'_ne_0 : c (.inr (v, ())) ≠ ⟨0, by omega⟩ := by
          rw [hc_inr hvr]
          intro h; have hv := Fin.mk.inj h
          split_ifs at hv <;> omega
        refine ⟨c (.inr (v, ())), ?_, Or.inr ⟨⟨.inr (v, ()), corona_adj_inl_inr.mpr rfl, rfl⟩,
          fun w hwr ↦ ?_⟩⟩
        · exact hce ▸ (hprop (corona_adj_inl_inr.mpr rfl :
            ((starGraph r).corona (⊥ : SimpleGraph Unit)).Adj (.inl v) (.inr (v, ())))).symm
        · rcases w with z | ⟨z, ⟨⟩⟩
          · obtain rfl : z = u := (corona_adj_inr_inl.mp hwr).symm
            rw [hur, hc_r]; exact Ne.symm hcv'_ne_0
          · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hwr; simp at hbot
      · refine ⟨⟨0, by omega⟩, by rw [hce]; exact (hc_inl_ne_zero hvr).symm,
          Or.inr ⟨⟨.inl r, corona_adj_inl_inl.mpr (starGraph_center_adj' (Ne.symm hvr)), hc_r⟩,
            fun w hwu ↦ ?_⟩⟩
        rcases w with z | ⟨z, ⟨⟩⟩
        · obtain rfl : z = u := (corona_adj_inr_inl.mp hwu).symm
          exact hc_inl_ne_zero hur
        · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hwu; simp at hbot
  · by_cases hur : u = r
    · by_cases hvr : v = r
      · rw [hur, hvr] at huv; exact absurd rfl huv
      · refine ⟨⟨0, by omega⟩,
          by rw [hur, hc_r']; exact Fin.ne_of_val_ne (by simp; omega),
          Or.inl ⟨⟨.inl r,
            by rw [hur]; exact (corona_adj_inr_inl.mpr rfl :
              ((starGraph r).corona (⊥ : SimpleGraph Unit)).Adj (.inr (r, ())) (.inl r)), hc_r⟩,
            fun w hwv ↦ ?_⟩⟩
        rcases w with z | ⟨z, ⟨⟩⟩
        · obtain rfl : z = v := (corona_adj_inr_inl.mp hwv).symm
          exact hc_inl_ne_zero hvr
        · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hwv; simp at hbot
    · by_cases hvr : v = r
      · refine ⟨⟨0, by omega⟩,
          by rw [hce, hvr, hc_r']; exact Fin.ne_of_val_ne (by simp; omega),
          Or.inr ⟨⟨.inl r,
            by rw [hvr]; exact (corona_adj_inr_inl.mpr rfl :
              ((starGraph r).corona (⊥ : SimpleGraph Unit)).Adj (.inr (r, ())) (.inl r)), hc_r⟩,
            fun w hwu ↦ ?_⟩⟩
        rcases w with z | ⟨z, ⟨⟩⟩
        · obtain rfl : z = u := (corona_adj_inr_inl.mp hwu).symm
          exact hc_inl_ne_zero hur
        · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hwu; simp at hbot
      · have hne_uv : u ≠ v := fun h ↦ huv (congrArg (fun x ↦ Sum.inr (x, ())) h)
        have hne_base : c (.inl u) ≠ c (.inl v) := fun h ↦
          hne_uv (hc_pair_inj hur hvr h hce)
        refine ⟨c (.inl u), ?_, Or.inl ⟨⟨.inl u, corona_adj_inr_inl.mpr rfl, rfl⟩,
          fun w hwv ↦ ?_⟩⟩
        · exact (hprop (corona_adj_inr_inl.mpr rfl :
            ((starGraph r).corona (⊥ : SimpleGraph Unit)).Adj (.inr (u, ())) (.inl u))).symm
        · rcases w with z | ⟨z, ⟨⟩⟩
          · obtain rfl : z = v := (corona_adj_inr_inl.mp hwv).symm
            exact hne_base.symm
          · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hwv; simp at hbot

/-- **Exact locating-chromatic number of star corona (`locating_corona.tex` L313–358)**:
for every `4 ≤ n` and center `r : Fin n`, `χ_L(S_n ⊙ K̄_1) = ⌈√n⌉ + 1`. -/
theorem star_corona_compl_top_fin_one_eq {n : ℕ} (hn : 4 ≤ n) (r : Fin n) :
    ((starGraph r).corona (⊤ : SimpleGraph (Fin 1))ᶜ).locatingChromaticNumber =
      Nat.ceil (Real.sqrt n) + 1 := by
  rw [locatingChromaticNumber_corona_compl_top_fin_one_eq]
  let k := Nat.ceil (Real.sqrt n)
  obtain ⟨hk2, _, hlt_sq⟩ := ceil_sqrt_props hn
  refine le_antisymm (locatingChromaticNumber_le (star_corona_upper hn r)) ?_
  rw [le_locatingChromaticNumber_iff]
  intro l hl hloc
  have hnsq := star_corona_card_le_sq_sub_one r hloc
  have hsq_le : (l - 1) ^ 2 ≤ (k - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact absurd hlt_sq (Nat.not_lt.mpr (hnsq.trans hsq_le))

/-- **Counterexample to proof step of star corona lower bound (`locating_corona.tex` L321)**:
on `S_5 ⊙ K̄_1` (`n = 5`, `k = ⌈√5⌉ = 3`), the proper `3`-coloring `c (.inl 0) = 0`,
`c (.inr (0, ())) = 1`, `c (.inl 1) = c (.inl 2) = 1`, `c (.inl 3) = c (.inl 4) = 2` assigns each
color to at most `2 < 3` star leaves `x_i` (`i ≠ 0`), and every monochromatic `3`-subset of
`N(.inl 0)` necessarily contains the center's corona leaf `.inr (0, ())` (`y`), refuting L321's
claim that one may assume without loss of generality that `k` star leaves `x_1, …, x_k` share
a color. -/
theorem erratum3_star_corona_l321_counterexample :
    let H := (starGraph (0 : Fin 5)).corona (⊥ : SimpleGraph Unit)
    let c : Fin 5 ⊕ (Fin 5 × Unit) → Fin 3
      | .inl 0 => 0
      | .inl 1 => 1 | .inl 2 => 1
      | .inl 3 => 2 | .inl 4 => 2
      | .inr (0, ()) => 1
      | .inr (1, ()) => 0 | .inr (2, ()) => 2
      | .inr (3, ()) => 0 | .inr (4, ()) => 1
    H.IsProperColoring c ∧
      (∀ a : Fin 3, (Finset.univ.filter fun i : Fin 5 ↦ i ≠ 0 ∧ c (.inl i) = a).card < 3) ∧
      ∀ a : Fin 3, 3 ≤ (Finset.univ.filter fun w ↦ H.Adj (.inl 0) w ∧ c w = a).card →
        c (.inr (0, ())) = a := by
  refine ⟨fun u v huv ↦ ?_, fun a ↦ ?_, fun a ha ↦ ?_⟩
  · revert u v huv; decide
  · fin_cases a <;> decide
  · fin_cases a <;> revert ha <;> decide

end StarCorona

end Papers.arxiv_2408_06746
