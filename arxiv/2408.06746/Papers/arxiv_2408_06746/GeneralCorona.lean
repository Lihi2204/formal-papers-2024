module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dian Kastika Syofyan, Suhadi Wido Saputro, Edy Tri Baskoro, and Ira Apni Purwasih,
"On the locating-chromatic number of corona product of graphs", arXiv:2408.06746 (2024-08-13),
https://arxiv.org/abs/2408.06746. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_06746.Basic

import Mathlib.Algebra.BigOperators.Finprod

/-!
# General Bounds on the Locating-Chromatic Number of Corona Products

Formalization of the general lower and upper bounds in Section 2 of Dian Kastika Syofyan,
Suhadi Wido Saputro, Edy Tri Baskoro, and Ira Apni Purwasih, *On the locating-chromatic number
of corona product of graphs* (`locating_corona.tex`,
`arXiv:2408.06746`):

1. **Component-join color lower bound**:
   `join_locatingChromaticNumber_sub_one_le` and `iSup_join_locatingChromaticNumber_le_corona`.
2. **General upper bound and combined bounds**:
   `corona_locatingChromaticNumber_le_add_finsum` and `corona_locatingChromaticNumber_bounds`,
   generalizing the paper statements by dropping the unused `G.Connected` and `2 ≤ Nat.card V`
   assumptions (and repairing the Case 2 monochromatic argument at `locating_corona.tex` L149,
   with counterexample `erratum1_teo1atas_l149_counterexample`).

## Main declarations

- `Papers.arxiv_2408_06746.join_locatingChromaticNumber_sub_one_le`
- `Papers.arxiv_2408_06746.iSup_join_locatingChromaticNumber_le_corona`
- `Papers.arxiv_2408_06746.corona_locatingChromaticNumber_le_add_finsum`
- `Papers.arxiv_2408_06746.corona_locatingChromaticNumber_bounds`
- `Papers.arxiv_2408_06746.erratum1_teo1atas_l149_counterexample`

## Source correspondence

- Section 2, Lemma (`\label{join}`, L100–106): `join_locatingChromaticNumber_sub_one_le`.
- Section 2, Lemma (`\label{teo1bawah}`, L110–121):
  `iSup_join_locatingChromaticNumber_le_corona`.
- Section 2, Lemma (`\label{teo1atas}`, L123–152):
  `corona_locatingChromaticNumber_le_add_finsum`.
- Section 2, Theorem (`\label{teo1}`, L156–158): `corona_locatingChromaticNumber_bounds`.

## Formalization Notes

Documents and repairs the Case 2 proof-step discrepancy in Lemma `\label{teo1atas}`
(`locating_corona.tex` L149); see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2408_06746

open SimpleGraph

/-! ### 1. Component-Join Lower Bound -/

section LowerBound

variable {V W α : Type*}

private def componentJoinEmb {H : SimpleGraph W} (C : H.ConnectedComponent)
    (u : V) : C ⊕ Unit → V ⊕ (V × W)
  | .inl x => .inr (u, x.1)
  | .inr () => .inl u

private lemma componentJoinEmb_injective {H : SimpleGraph W}
    (C : H.ConnectedComponent) (u : V) : Function.Injective (componentJoinEmb C u) := by
  rintro (x | ⟨⟩) (y | ⟨⟩) h
  · simp only [componentJoinEmb, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
    exact congrArg Sum.inl (Subtype.ext h)
  · simp [componentJoinEmb] at h
  · simp [componentJoinEmb] at h
  · rfl

private lemma componentJoinEmb_adj_iff {H : SimpleGraph W} (G : SimpleGraph V)
    (C : H.ConnectedComponent) (u : V) (p q : C ⊕ Unit) :
    (G.corona H).Adj (componentJoinEmb C u p) (componentJoinEmb C u q) ↔
      (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).Adj p q := by
  rcases p with x | ⟨⟩ <;> rcases q with y | ⟨⟩
  · simp [componentJoinEmb, C.toSimpleGraph_adj]
  · simp [componentJoinEmb]
  · simp [componentJoinEmb]
  · simp [componentJoinEmb]

private lemma componentJoin_colorClassEDist_eq_of_notMem {G : SimpleGraph V} {H : SimpleGraph W}
    (C : H.ConnectedComponent) (u : V) {c : V ⊕ (V × W) → α} {x y : C} {a : α}
    (hmem : ¬ ∃ z : C, c (.inr (u, z.1)) = a) :
    (G.corona H).colorClassEDist c (.inr (u, x.1)) a =
      (G.corona H).colorClassEDist c (.inr (u, y.1)) a := by
  have heq_ed : ∀ v, c v = a →
      (G.corona H).edist (.inr (u, x.1)) v = (G.corona H).edist (.inr (u, y.1)) v := by
    rintro (w | ⟨w, w'⟩) hcv
    · rw [edist_corona_fiber_base, edist_corona_fiber_base]
    · by_cases hwu : w = u
      · subst hwu
        have hwC : w' ∉ C.supp := fun hw' ↦ hmem ⟨⟨w', hw'⟩, hcv⟩
        have htx : H.edist x.1 w' = ⊤ := edist_eq_top_of_not_reachable fun hr ↦
          hwC ((C.mem_supp_iff w').mpr
            (((C.mem_supp_iff x.1).mp x.2).symm.trans (ConnectedComponent.eq.mpr hr)).symm)
        have hty : H.edist y.1 w' = ⊤ := edist_eq_top_of_not_reachable fun hr ↦
          hwC ((C.mem_supp_iff w').mpr
            (((C.mem_supp_iff y.1).mp y.2).symm.trans (ConnectedComponent.eq.mpr hr)).symm)
        rw [edist_corona_inr_inr_same_fst, edist_corona_inr_inr_same_fst,
          edist_join_inl_inl, edist_join_inl_inl, htx, hty]
      · rw [edist_corona_inr_inr_of_ne_fst G H (Ne.symm hwu),
          edist_corona_inr_inr_of_ne_fst G H (Ne.symm hwu)]
  rw [colorClassEDist_def, colorClassEDist_def]
  congr 1
  ext d
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hv, hd⟩ ↦ ⟨v, hv, (heq_ed v hv).symm.trans hd⟩,
    fun ⟨v, hv, hd⟩ ↦ ⟨v, hv, (heq_ed v hv).trans hd⟩⟩

private lemma componentJoin_colorClassEDist_two {G : SimpleGraph V} {H : SimpleGraph W}
    (C : H.ConnectedComponent) (u : V) {c : V ⊕ (V × W) → α} {x : C} {a : α}
    (ha_self : a ≠ c (.inr (u, x.1))) (ha_u : a ≠ c (.inl u))
    (hz : ∃ z : C, c (.inr (u, z.1)) = a)
    (hQ2 : (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).colorClassEDist
      (c ∘ componentJoinEmb C u) (.inl x) a = 2) :
    (G.corona H).colorClassEDist c (.inr (u, x.1)) a = 2 := by
  let Q := C.toSimpleGraph.join (⊤ : SimpleGraph Unit)
  obtain ⟨z, hz⟩ := hz
  have hno_nbr : ∀ v, (G.corona H).Adj (.inr (u, x.1)) v → c v ≠ a := by
    rintro (w | ⟨w, w'⟩) hvw hcw
    · obtain rfl : u = w := corona_adj_inr_inl.mp hvw
      exact ha_u hcw.symm
    · obtain ⟨rfl, hadj⟩ := corona_adj_inr_inr.mp hvw
      have hwC : w' ∈ C.supp := C.mem_supp_of_adj_mem_supp x.2 hadj
      have hadjQ : Q.Adj (.inl x) (.inl ⟨w', hwC⟩) := by
        rw [join_adj_inl, C.toSimpleGraph_adj]
        exact hadj
      have hcw' : (c ∘ componentJoinEmb C u) (.inl ⟨w', hwC⟩) = a := hcw
      have hle1 : Q.colorClassEDist (c ∘ componentJoinEmb C u) (.inl x) a ≤ 1 :=
        (colorClassEDist_le_edist (G := Q) hcw').trans_eq (edist_eq_one_iff_adj.mpr hadjQ)
      rw [hQ2] at hle1
      exact absurd hle1 (by decide)
  have hge2 : 2 ≤ (G.corona H).colorClassEDist c (.inr (u, x.1)) a :=
    Order.add_one_le_of_lt (one_lt_colorClassEDist_of_not_adj ha_self.symm hno_nbr)
  have hle2 : (G.corona H).colorClassEDist c (.inr (u, x.1)) a ≤ 2 := by
    calc (G.corona H).colorClassEDist c (.inr (u, x.1)) a
        ≤ (G.corona H).edist (.inr (u, x.1)) (.inr (u, z.1)) := colorClassEDist_le_edist hz
      _ = min (H.edist x.1 z.1) 2 := by
          rw [edist_corona_inr_inr_same_fst, edist_join_inl_inl]
      _ ≤ 2 := min_le_right _ _
  exact le_antisymm hle2 hge2

private lemma isLocatingColoring_componentJoin {G : SimpleGraph V} {H : SimpleGraph W}
    (C : H.ConnectedComponent) (u : V) {c : V ⊕ (V × W) → α}
    (hc : (G.corona H).IsLocatingColoring c) :
    (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).IsLocatingColoring
      (c ∘ componentJoinEmb C u) := by
  let Q := C.toSimpleGraph.join (⊤ : SimpleGraph Unit)
  let ι := componentJoinEmb C u
  refine ⟨fun p q hpq ↦ hc.isProperColoring ((componentJoinEmb_adj_iff G C u p q).mpr hpq), ?_⟩
  intro p q hpq
  by_contra hpq_ne
  have hce : c (ι p) = c (ι q) := by
    have h0 := congrFun hpq ((c ∘ ι) p)
    rw [colorCode_apply, colorCode_apply, colorClassEDist_self, eq_comm,
      colorClassEDist_eq_zero_iff] at h0
    exact h0.symm
  rcases p with x | ⟨⟩ <;> rcases q with y | ⟨⟩
  · dsimp [ι, componentJoinEmb] at hce
    obtain ⟨a, ha⟩ := hc.exists_colorClassEDist_ne ((componentJoinEmb_injective C u).ne hpq_ne)
    dsimp [ι, componentJoinEmb] at ha
    apply ha
    have ha_self : a ≠ c (.inr (u, x.1)) := fun h ↦ by
      subst h; apply ha; rw [colorClassEDist_self, hce, colorClassEDist_self]
    have ha_u : a ≠ c (.inl u) := fun h ↦ by
      subst h; apply ha
      have hx_adj : (G.corona H).Adj (.inr (u, x.1)) (.inl u) := corona_adj_inr_inl.mpr rfl
      have hy_adj : (G.corona H).Adj (.inr (u, y.1)) (.inl u) := corona_adj_inr_inl.mpr rfl
      rw [colorClassEDist_eq_one_of_adj hx_adj rfl ha_self.symm,
        colorClassEDist_eq_one_of_adj hy_adj rfl (hce ▸ ha_self.symm)]
    by_cases hmem : ∃ z : C, c (.inr (u, z.1)) = a
    · obtain ⟨z, hz⟩ := hmem
      have hz' : (c ∘ ι) (.inl z) = a := hz
      have hQx_le : Q.colorClassEDist (c ∘ ι) (.inl x) a ≤ 2 :=
        (colorClassEDist_le_edist (G := Q) hz').trans
          ((edist_join_inl_inl _ _ x z).trans_le (min_le_right _ _))
      have hQx_ge : 1 ≤ Q.colorClassEDist (c ∘ ι) (.inl x) a :=
        one_le_colorClassEDist_of_ne ha_self.symm
      have hQy_eq := congrFun hpq a
      rw [colorCode_apply, colorCode_apply] at hQy_eq
      rcases eq_or_lt_of_le hQx_ge with h1 | hgt1
      · have hex_adj : ∀ (s : C), c (ι (.inl s)) ≠ a →
            Q.colorClassEDist (c ∘ ι) (.inl s) a = 1 →
            (G.corona H).colorClassEDist c (.inr (u, s.1)) a = 1 := fun s hsne hs1 ↦ by
          obtain ⟨z', hz'⟩ : ∃ z' : C, Q.Adj (.inl s) (.inl z') ∧ c (ι (.inl z')) = a := by
            by_contra hnone
            push Not at hnone
            have hgt : 1 < Q.colorClassEDist (c ∘ ι) (.inl s) a := by
              refine one_lt_colorClassEDist_of_not_adj hsne ?_
              rintro (w | ⟨⟩) hsw
              · exact hnone w hsw
              · exact ha_u.symm
            exact hgt.ne' hs1
          exact colorClassEDist_eq_one_of_adj
            ((componentJoinEmb_adj_iff G C u _ _).mpr hz'.1) hz'.2 hsne
        exact (hex_adj x ha_self.symm h1.symm).trans
          (hex_adj y (hce ▸ ha_self.symm) (hQy_eq.symm.trans h1.symm)).symm
      · have h2x : Q.colorClassEDist (c ∘ ι) (.inl x) a = 2 :=
          le_antisymm hQx_le (Order.add_one_le_of_lt hgt1)
        exact (componentJoin_colorClassEDist_two C u ha_self ha_u ⟨z, hz⟩ h2x).trans
          (componentJoin_colorClassEDist_two C u (hce ▸ ha_self) ha_u ⟨z, hz⟩
            (hQy_eq.symm.trans h2x)).symm
    · exact componentJoin_colorClassEDist_eq_of_notMem C u hmem
  · have hadj : (G.corona H).Adj (.inr (u, x.1)) (.inl u) := corona_adj_inr_inl.mpr rfl
    exact hc.isProperColoring hadj hce
  · have hadj : (G.corona H).Adj (.inl u) (.inr (u, y.1)) := corona_adj_inl_inr.mpr rfl
    exact hc.isProperColoring hadj hce
  · exact hpq_ne rfl

/-- **Component-join color lower bound**: for any locating coloring `c` of
`G.corona H`, any vertex `u : V`, and any finite connected component `C` of `H`, the number of
distinct colors used in the copy of `C` attached to `u` is at least
`χ_L(C + K_1) - 1`. (Generalized without requiring `G.Connected` or `2 ≤ Nat.card V`.) -/
theorem join_locatingChromaticNumber_sub_one_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (C : H.ConnectedComponent) (u : V) {c : V ⊕ (V × W) → α}
    (hc : (G.corona H).IsLocatingColoring c) :
    (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber - 1 ≤
      {a | ∃ w ∈ C.supp, c (.inr (u, w)) = a}.ncard := by
  classical
  let Q := C.toSimpleGraph.join (⊤ : SimpleGraph Unit)
  let S : Set α := {a | ∃ w ∈ C.supp, c (.inr (u, w)) = a}
  have hSfin : S.Finite := by
    have : S = (fun w : C ↦ c (.inr (u, w.1))) '' Set.univ := by
      ext a
      exact ⟨fun ⟨w, hw, ha⟩ ↦ ⟨⟨w, hw⟩, Set.mem_univ _, ha⟩,
        fun ⟨w, _, ha⟩ ↦ ⟨w.1, w.2, ha⟩⟩
    rw [this]
    exact Set.finite_univ.image _
  have hnot : c (.inl u) ∉ hSfin.toFinset := by
    intro hmem
    obtain ⟨w, _, hw⟩ := hSfin.mem_toFinset.mp hmem
    have hadj : (G.corona H).Adj (.inl u) (.inr (u, w)) := corona_adj_inl_inr.mpr rfl
    exact hc.isProperColoring hadj hw.symm
  let T : Finset α := insert (c (.inl u)) hSfin.toFinset
  let e : T ≃ Fin T.card := T.equivFin
  let f : C ⊕ Unit → Fin T.card
    | .inl x => e ⟨c (.inr (u, x.1)),
        Finset.mem_insert_of_mem (hSfin.mem_toFinset.mpr ⟨x.1, x.2, rfl⟩)⟩
    | .inr () => e ⟨c (.inl u), Finset.mem_insert_self _ _⟩
  have hQloc : Q.IsLocatingColoring f := by
    let g : T → α := Subtype.val
    have hg : Function.Injective g := Subtype.val_injective
    have hcomp : g ∘ e.symm ∘ f = c ∘ componentJoinEmb C u := by
      ext (x | ⟨⟩) <;> simp [g, f, componentJoinEmb]
    exact (isLocatingColoring_comp_iff_of_injective (hg.comp e.symm.injective)).mp
      (hcomp ▸ isLocatingColoring_componentJoin C u hc)
  have hle : Q.locatingChromaticNumber ≤ T.card := locatingChromaticNumber_le ⟨f, hQloc⟩
  have hTcard : T.card = S.ncard + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Set.ncard_eq_toFinset_card _ hSfin]
  rw [hTcard] at hle
  exact Nat.sub_le_of_le_add hle

/-- **General lower bound**: for finite graphs `G` and `H` with `V` nonempty,
`χ_L(G ⊙ H) ≥ sup_C χ_L(C + K_1)` over connected components `C` of `H`. (Generalized without
requiring `G.Connected`, `2 ≤ Nat.card V`, or `Nonempty W`.) -/
theorem iSup_join_locatingChromaticNumber_le_corona [Finite V] [Finite W] [Nonempty V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ⨆ C : H.ConnectedComponent,
        (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber ≤
      (G.corona H).locatingChromaticNumber := by
  by_cases hne : Nonempty H.ConnectedComponent
  · have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk
      Quot.mk_surjective
    refine ciSup_le fun C ↦ ?_
    obtain ⟨u⟩ := ‹Nonempty V›
    obtain ⟨c, hc⟩ := (G.corona H).locatingChromaticNumber_spec
    have hjoin := join_locatingChromaticNumber_sub_one_le C u hc
    let Q := C.toSimpleGraph.join (⊤ : SimpleGraph Unit)
    have hQpos : 1 ≤ Q.locatingChromaticNumber :=
      one_le_locatingChromaticNumber_of_nonempty Q
    have hnot : c (.inl u) ∉ {a | ∃ w ∈ C.supp, c (.inr (u, w)) = a} := by
      rintro ⟨w, _, hw⟩
      have hadj : (G.corona H).Adj (.inl u) (.inr (u, w)) := corona_adj_inl_inr.mpr rfl
      exact hc.isProperColoring hadj hw.symm
    have hcard : {a | ∃ w ∈ C.supp, c (.inr (u, w)) = a}.ncard + 1 ≤
        (G.corona H).locatingChromaticNumber := by
      rw [← Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
      calc (insert (c (.inl u)) {a | ∃ w ∈ C.supp, c (.inr (u, w)) = a}).ncard
          ≤ (Set.univ : Set (Fin (G.corona H).locatingChromaticNumber)).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _)
        _ = (G.corona H).locatingChromaticNumber := by rw [Set.ncard_univ, Nat.card_fin]
    omega
  · have hempty : IsEmpty H.ConnectedComponent := not_nonempty_iff.mp hne
    rw [iSup_of_empty', csSup_empty]
    exact bot_le

end LowerBound

/-! ### 2. General Upper Bound and Combined Bounds -/

section UpperBound

variable {V W : Type*}

private lemma sInf_image_add_one (S : Set ℕ∞) : sInf ((· + 1) '' S) = sInf S + 1 := by
  refine le_antisymm ?_ ?_
  · by_cases htop : sInf S = ⊤
    · simp [htop]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      have hmem : (n : ℕ∞) ∈ S := by
        by_contra hnot
        have hle : ((n : ℕ∞) + 1) ≤ sInf S := by
          refine le_sInf fun x hx ↦ ?_
          have hle_x : (n : ℕ∞) ≤ x := hn.symm ▸ sInf_le hx
          have hlt_x : (n : ℕ∞) < x := lt_of_le_of_ne hle_x (fun heq ↦ hnot (heq ▸ hx))
          exact Order.add_one_le_of_lt hlt_x
        rw [← hn] at hle
        have : (n : ℕ) + 1 ≤ n := by exact_mod_cast hle
        omega
      exact sInf_le ⟨(n : ℕ∞), hmem, rfl⟩
  · exact le_sInf fun d ⟨x, hx, hxd⟩ ↦ hxd ▸ add_le_add (sInf_le hx) le_rfl

private lemma enat_add_one_inj {a b : ℕ∞} (h : a + 1 = b + 1) : a = b := by
  rcases eq_or_ne a ⊤ with rfl | ha <;> rcases eq_or_ne b ⊤ with rfl | hb
  · rfl
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hb
    rw [top_add, ← Nat.cast_succ] at h
    exact absurd h (ENat.top_ne_natCast _)
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    rw [top_add, ← Nat.cast_succ] at h
    exact absurd h.symm (ENat.top_ne_natCast _)
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hb
    norm_cast at h ⊢
    omega

private lemma block_offset_add_le {k : ℕ} (l : ℕ) (block : Fin k → ℕ) (t : Fin k) :
    l + (∑ j ∈ Finset.univ.filter (· < t), block j) + block t ≤ l + ∑ j : Fin k, block j := by
  rw [add_assoc]
  refine Nat.add_le_add_left ?_ l
  have hdisj : Disjoint (Finset.univ.filter (· < t)) {t} := by simp
  rw [← Finset.sum_singleton block t, ← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma block_offset_mono {k : ℕ} (l : ℕ) (block : Fin k → ℕ) {t₁ t₂ : Fin k}
    (hlt : t₁ < t₂) :
    l + (∑ j ∈ Finset.univ.filter (· < t₁), block j) + block t₁ ≤
      l + ∑ j ∈ Finset.univ.filter (· < t₂), block j := by
  rw [add_assoc]
  refine Nat.add_le_add_left ?_ l
  have hsub : insert t₁ (Finset.univ.filter (· < t₁)) ⊆ Finset.univ.filter (· < t₂) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.elim (fun h ↦ h ▸ hlt) (fun hj1 ↦ hj1.trans hlt)
  have hnot : t₁ ∉ Finset.univ.filter (· < t₁) := by simp
  calc (∑ j ∈ Finset.univ.filter (· < t₁), block j) + block t₁
      = ∑ j ∈ insert t₁ (Finset.univ.filter (· < t₁)), block j := by
          rw [Finset.sum_insert hnot, add_comm]
    _ ≤ ∑ j ∈ Finset.univ.filter (· < t₂), block j := Finset.sum_le_sum_of_subset hsub

private lemma corona_sum_upper_aux [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).locatingChromaticNumber ≤
      G.locatingChromaticNumber +
        ∑ᶠ C : H.ConnectedComponent,
          ((C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber - 1) := by
  classical
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk
    Quot.mk_surjective
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let k := Fintype.card H.ConnectedComponent
  let eC : H.ConnectedComponent ≃ Fin k := Fintype.equivFin _
  let l := G.locatingChromaticNumber
  obtain ⟨f, hf⟩ := G.locatingChromaticNumber_spec
  let m : H.ConnectedComponent → ℕ := fun C ↦
    (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber
  have hm_two : ∀ C : H.ConnectedComponent, 2 ≤ m C := fun C ↦ by
    have : Nonempty C := C.nonempty_supp.to_subtype
    have : Nontrivial (C ⊕ Unit) := ⟨⟨.inl (Classical.arbitrary C), .inr (), Sum.inl_ne_inr⟩⟩
    exact two_le_locatingChromaticNumber_of_nontrivial _
  have hcC_ex : ∀ C : H.ConnectedComponent,
      ∃ cC : C ⊕ Unit → Fin (m C),
        (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).IsLocatingColoring cC ∧
        cC (.inr ()) = ⟨m C - 1, Nat.sub_lt (by have := hm_two C; omega) zero_lt_one⟩ := by
    intro C
    obtain ⟨c0, hc0⟩ := (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber_spec
    let topCol : Fin (m C) := ⟨m C - 1, Nat.sub_lt (by have := hm_two C; omega) zero_lt_one⟩
    let σ := Equiv.swap (c0 (.inr ())) topCol
    exact ⟨σ ∘ c0, hc0.comp_injective σ.injective, Equiv.swap_apply_left _ _⟩
  choose cC hcC hcC_top using hcC_ex
  have hcC_lt : ∀ (C : H.ConnectedComponent) (x : C), (cC C (.inl x)).val < m C - 1 := by
    intro C x
    have hne : cC C (.inl x) ≠ cC C (.inr ()) := (hcC C).isProperColoring (join_adj_inl_inr x ())
    rw [hcC_top C] at hne
    have hval := Fin.val_ne_of_ne hne
    have hlt := (cC C (.inl x)).isLt
    dsimp at hval
    omega
  let block : Fin k → ℕ := fun t ↦ m (eC.symm t) - 1
  let offset : Fin k → ℕ := fun t ↦ l + ∑ j ∈ Finset.univ.filter (· < t), block j
  let M : ℕ := l + ∑ t : Fin k, block t
  have hM_eq : M = l + ∑ᶠ C : H.ConnectedComponent, (m C - 1) := by
    rw [finsum_eq_sum_of_fintype]
    exact congrArg (l + ·) (Fintype.sum_equiv eC.symm block (fun C ↦ m C - 1) fun _ ↦ rfl)
  have hoff_ge : ∀ t : Fin k, l ≤ offset t := fun _ ↦ Nat.le_add_right _ _
  have hoff_add_le : ∀ t : Fin k, offset t + block t ≤ M := fun t ↦ block_offset_add_le l block t
  have hoff_mono : ∀ {t₁ t₂ : Fin k}, t₁ < t₂ → offset t₁ + block t₁ ≤ offset t₂ :=
    fun hlt ↦ block_offset_mono l block hlt
  have hcC_congr : ∀ {C₁ C₂ : H.ConnectedComponent} (h12 : C₁ = C₂) {w : W}
      (h₁ : w ∈ C₁.supp) (h₂ : w ∈ C₂.supp),
      (cC C₁ (.inl ⟨w, h₁⟩)).val = (cC C₂ (.inl ⟨w, h₂⟩)).val := by
    rintro C₁ _ rfl w h₁ h₂
    rfl
  let col : V ⊕ (V × W) → Fin M
    | .inl u => ⟨(f u).val, (f u).isLt.trans_le (Nat.le_add_right _ _)⟩
    | .inr (u, w) =>
      let C := H.connectedComponentMk w
      let t := eC C
      have hlt : (cC C (.inl ⟨w, rfl⟩)).val < block t := by
        simpa [block, t] using hcC_lt C ⟨w, rfl⟩
      ⟨offset t + (cC C (.inl ⟨w, rfl⟩)).val, (Nat.add_lt_add_left hlt _).trans_le (hoff_add_le t)⟩
  have hcol_prop : (G.corona H).IsProperColoring col := by
    rintro (u | ⟨u, w₁⟩) (v | ⟨v, w₂⟩) hadj heq
    · exact hf.isProperColoring (corona_adj_inl_inl.mp hadj)
        (Fin.ext (by simpa [col] using congrArg Fin.val heq))
    · have h1 : (col (.inl u)).val < l := (f u).isLt
      have h2 : l ≤ (col (.inr (v, w₂))).val := (hoff_ge _).trans (Nat.le_add_right _ _)
      have hval := congrArg Fin.val heq
      omega
    · have h1 : l ≤ (col (.inr (u, w₁))).val := (hoff_ge _).trans (Nat.le_add_right _ _)
      have h2 : (col (.inl v)).val < l := (f v).isLt
      have hval := congrArg Fin.val heq
      omega
    · obtain ⟨rfl, hadjH⟩ := corona_adj_inr_inr.mp hadj
      let C := H.connectedComponentMk w₁
      have hCeq : H.connectedComponentMk w₂ = C := (ConnectedComponent.eq.mpr hadjH.reachable).symm
      have hval := congrArg Fin.val heq
      dsimp only [col] at hval
      have h1 : offset (eC (H.connectedComponentMk w₂)) = offset (eC C) :=
        congrArg (fun x ↦ offset (eC x)) hCeq
      have hval_sub : (cC C (.inl ⟨w₁, (C.mem_supp_iff w₁).mpr rfl⟩)).val =
          (cC C (.inl ⟨w₂, (C.mem_supp_iff w₂).mpr hCeq⟩)).val := by
        have h2 := hcC_congr hCeq (w := w₂) ((H.connectedComponentMk w₂).mem_supp_iff w₂ |>.mpr rfl)
          ((C.mem_supp_iff w₂).mpr hCeq)
        change offset (eC C) + _ = offset (eC (H.connectedComponentMk w₂)) + _ at hval
        rw [h1, h2] at hval
        exact Nat.add_left_cancel hval
      have hadjC : (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).Adj
          (.inl ⟨w₁, (C.mem_supp_iff w₁).mpr rfl⟩)
          (.inl ⟨w₂, (C.mem_supp_iff w₂).mpr hCeq⟩) := by
        rw [join_adj_inl, C.toSimpleGraph_adj]; exact hadjH
      exact (hcC C).isProperColoring hadjC (Fin.ext hval_sub)
  have hcol_loc : (G.corona H).IsLocatingColoring col := by
    refine ⟨hcol_prop, fun x y hxy ↦ ?_⟩
    by_contra hne
    have hce : col x = col y := by
      have h0 := congrFun hxy (col x)
      rw [colorCode_apply, colorCode_apply, colorClassEDist_self, eq_comm,
        colorClassEDist_eq_zero_iff] at h0
      exact h0.symm
    have hval := congrArg Fin.val hce
    rcases x with u | ⟨u, a⟩ <;> rcases y with v | ⟨v, b⟩
    · obtain ⟨β, hβ⟩ := hf.exists_colorClassEDist_ne (fun h ↦ hne (congrArg Sum.inl h))
      let γ : Fin M := ⟨β.val, β.isLt.trans_le (Nat.le_add_right _ _)⟩
      have hset : ∀ z : V, (G.corona H).colorClassEDist col (.inl z) γ =
          G.colorClassEDist f z β := fun z ↦ by
        rw [colorClassEDist_def, colorClassEDist_def]
        congr 1; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq]
        refine ⟨?_, ?_⟩
        · rintro ⟨w | ⟨w, w'⟩, hcw, rfl⟩
          · refine ⟨w, Fin.ext ?_, (edist_corona_base_base G H z w).symm⟩
            simpa [col, γ] using congrArg Fin.val hcw
          · have h1 : l ≤ (col (.inr (w, w'))).val := (hoff_ge _).trans (Nat.le_add_right _ _)
            have h2 : γ.val < l := β.isLt
            have h3 := congrArg Fin.val hcw
            omega
        · rintro ⟨w, hfw, rfl⟩
          exact ⟨.inl w, Fin.ext (by simpa [col, γ] using congrArg Fin.val hfw),
            edist_corona_base_base G H z w⟩
      have hcon := congrFun hxy γ
      rw [colorCode_apply, colorCode_apply, hset u, hset v] at hcon
      exact hβ hcon
    · have h1 : (col (.inl u)).val < l := (f u).isLt
      have h2 : l ≤ (col (.inr (v, b))).val := (hoff_ge _).trans (Nat.le_add_right _ _)
      omega
    · have h1 : l ≤ (col (.inr (u, a))).val := (hoff_ge _).trans (Nat.le_add_right _ _)
      have h2 : (col (.inl v)).val < l := (f v).isLt
      omega
    · let Ca := H.connectedComponentMk a
      let Cb := H.connectedComponentMk b
      have hCa_eq : Ca = Cb := by
        by_contra hCne
        rcases lt_or_gt_of_ne (eC.injective.ne hCne) with hlt | hlt
        · have hb : (col (.inr (u, a))).val < offset (eC Cb) :=
            (Nat.add_lt_add_left (by simpa [block] using hcC_lt Ca ⟨a, rfl⟩) _).trans_le
              (hoff_mono hlt)
          have hg : offset (eC Cb) ≤ (col (.inr (v, b))).val := Nat.le_add_right _ _
          omega
        · have hb : (col (.inr (v, b))).val < offset (eC Ca) :=
            (Nat.add_lt_add_left (by simpa [block] using hcC_lt Cb ⟨b, rfl⟩) _).trans_le
              (hoff_mono hlt)
          have hg : offset (eC Ca) ≤ (col (.inr (u, a))).val := Nat.le_add_right _ _
          omega
      by_cases huv : u = v
      · subst huv
        have hab : a ≠ b := fun h ↦ hne (by subst h; rfl)
        let C := Ca
        let xa : C := ⟨a, rfl⟩
        let yb : C := ⟨b, (C.mem_supp_iff b).mpr hCa_eq.symm⟩
        let Q := C.toSimpleGraph.join (⊤ : SimpleGraph Unit)
        obtain ⟨δ, hδ⟩ := (hcC C).exists_colorClassEDist_ne (u := .inl xa) (v := .inl yb)
          (fun h ↦ hab (congrArg Subtype.val (Sum.inl.inj h)))
        have hδ_lt : δ.val < m C - 1 := by
          by_contra hge
          have hδ_top : δ = cC C (.inr ()) := by
            refine Fin.ext ?_
            rw [hcC_top C]
            have hlt := δ.isLt
            change δ.val = m C - 1
            omega
          apply hδ
          rw [hδ_top,
            colorClassEDist_eq_one_of_adj (join_adj_inl_inr xa ()) rfl
              ((hcC C).isProperColoring (join_adj_inl_inr xa ())),
            colorClassEDist_eq_one_of_adj (join_adj_inl_inr yb ()) rfl
              ((hcC C).isProperColoring (join_adj_inl_inr yb ()))]
        have hmem_δ : ∃ z : C, cC C (.inl z) = δ := by
          by_contra hnone; push Not at hnone
          have hnot_range : δ ∉ Set.range (cC C) := by
            rintro ⟨z | ⟨⟩, hz⟩
            · exact hnone z hz
            · rw [hcC_top C] at hz
              have hval_hz : (⟨m C - 1, Nat.sub_lt (by have := hm_two C; omega) zero_lt_one⟩ :
                Fin (m C)).val = δ.val := congrArg Fin.val hz
              change m C - 1 = δ.val at hval_hz
              omega
          apply hδ
          rw [colorClassEDist_eq_top_of_notMem_range hnot_range,
            colorClassEDist_eq_top_of_notMem_range hnot_range]
        obtain ⟨z₀, hz₀⟩ := hmem_δ
        let γ : Fin M := ⟨offset (eC C) + δ.val,
          (Nat.add_lt_add_left (by simpa [block] using hδ_lt) _).trans_le (hoff_add_le (eC C))⟩
        have hcol_eq_γ : ∀ (w : V) (s : W), col (.inr (w, s)) = γ →
            ∃ hs : s ∈ C.supp, cC C (.inl ⟨s, hs⟩) = δ := by
          intro w s hcs
          have hvs := congrArg Fin.val hcs; dsimp only [col, γ] at hvs
          have hCs : H.connectedComponentMk s = C := by
            by_contra hCne
            rcases lt_or_gt_of_ne (eC.injective.ne hCne) with hlt | hlt
            · have hb : (col (.inr (w, s))).val < offset (eC C) :=
                (Nat.add_lt_add_left (by simpa [block] using hcC_lt _ ⟨s, rfl⟩) _).trans_le
                  (hoff_mono hlt)
              have hg : offset (eC C) ≤ γ.val := Nat.le_add_right _ _
              omega
            · have hb : γ.val < offset (eC (H.connectedComponentMk s)) :=
                (Nat.add_lt_add_left (by simpa [block] using hδ_lt) _).trans_le (hoff_mono hlt)
              have hg : offset (eC (H.connectedComponentMk s)) ≤ (col (.inr (w, s))).val :=
                Nat.le_add_right _ _
              omega
          have hsupp : s ∈ C.supp := (C.mem_supp_iff s).mpr hCs
          refine ⟨hsupp, Fin.ext ?_⟩
          have h1 : eC (H.connectedComponentMk s) = eC C := congrArg eC hCs
          rw [h1] at hvs
          have h2 := hcC_congr hCs (w := s) rfl hsupp
          omega
        have hcol_of_C : ∀ (w : V) (s : C), cC C (.inl s) = δ → col (.inr (w, s.1)) = γ := by
          intro w s hs; apply Fin.ext; dsimp only [col, γ]
          have hCs : H.connectedComponentMk s.1 = C := (C.mem_supp_iff s.1).mp s.2
          have h1 : eC (H.connectedComponentMk s.1) = eC C := congrArg eC hCs
          have h2 := hcC_congr hCs (w := s.1) rfl s.2
          rw [h1, h2, hs]
        have hceC : cC C (.inl xa) = cC C (.inl yb) := Fin.ext (by
          have h1 : offset (eC Cb) = offset (eC Ca) := congrArg (fun x ↦ offset (eC x)) hCa_eq.symm
          dsimp only [col] at hval
          have h2 := hcC_congr hCa_eq.symm (w := b) rfl ((C.mem_supp_iff b).mpr hCa_eq.symm)
          change offset (eC Ca) + (cC Ca (.inl xa)).val =
            offset (eC Cb) + (cC Cb (.inl ⟨b, rfl⟩)).val at hval
          rw [h1, h2] at hval
          exact Nat.add_left_cancel hval)
        have hδ_ne_self : cC C (.inl xa) ≠ δ := fun h ↦ by
          subst h; apply hδ; rw [colorClassEDist_self, hceC, colorClassEDist_self]
        have hQx_le : Q.colorClassEDist (cC C) (.inl xa) δ ≤ 2 :=
          (colorClassEDist_le_edist hz₀).trans
            ((edist_join_inl_inl _ _ xa z₀).trans_le (min_le_right _ _))
        have hQy_le : Q.colorClassEDist (cC C) (.inl yb) δ ≤ 2 :=
          (colorClassEDist_le_edist hz₀).trans
            ((edist_join_inl_inl _ _ yb z₀).trans_le (min_le_right _ _))
        have hQ1 : ∀ s : C, cC C (.inl s) ≠ δ →
            (Q.colorClassEDist (cC C) (.inl s) δ = 1 ↔
              (G.corona H).colorClassEDist col (.inr (u, s.1)) γ = 1) := by
          intro s hsne
          refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
          · obtain ⟨z', hz'⟩ : ∃ z' : C, Q.Adj (.inl s) (.inl z') ∧ cC C (.inl z') = δ := by
              by_contra hnone; push Not at hnone
              have hgt : 1 < Q.colorClassEDist (cC C) (.inl s) δ := by
                refine one_lt_colorClassEDist_of_not_adj hsne ?_
                rintro (w | ⟨⟩) hsw hcw
                · exact hnone w hsw hcw
                · rw [hcC_top C] at hcw
                  have hval_hcw : (⟨m C - 1, Nat.sub_lt (by have := hm_two C; omega) zero_lt_one⟩ :
                    Fin (m C)).val = δ.val := congrArg Fin.val hcw
                  change m C - 1 = δ.val at hval_hcw
                  omega
              exact hgt.ne' h1
            have hadjG : (G.corona H).Adj (.inr (u, s.1)) (.inr (u, z'.1)) :=
              corona_adj_inr_inr.mpr
                ⟨rfl, (C.toSimpleGraph_adj s.2 z'.2).mp (join_adj_inl.mp hz'.1)⟩
            exact colorClassEDist_eq_one_of_adj hadjG
              (hcol_of_C u z' hz'.2) (fun hc0 ↦ hsne (hcol_eq_γ u s.1 hc0).2)
          · obtain ⟨v', hv'⟩ :
                ∃ v' : V ⊕ (V × W), (G.corona H).Adj (.inr (u, s.1)) v' ∧ col v' = γ := by
              by_contra hnone; push Not at hnone
              exact (one_lt_colorClassEDist_of_not_adj
                (fun hc0 ↦ hsne (hcol_eq_γ u s.1 hc0).2) hnone).ne' h1
            rcases v' with w | ⟨w, w'⟩
            · have hcw : (col (.inl w)).val < l := (f w).isLt
              have hg : l ≤ γ.val := (hoff_ge _).trans (Nat.le_add_right _ _)
              have h3 := congrArg Fin.val hv'.2
              omega
            · obtain ⟨rfl, hadjH⟩ := corona_adj_inr_inr.mp hv'.1
              have hmemC : w' ∈ C.supp := C.mem_supp_of_adj_mem_supp s.2 hadjH
              obtain ⟨_, hδv⟩ := hcol_eq_γ u w' hv'.2
              have hadjQ : Q.Adj (.inl s) (.inl ⟨w', hmemC⟩) := by
                rw [join_adj_inl, C.toSimpleGraph_adj]; exact hadjH
              exact colorClassEDist_eq_one_of_adj hadjQ hδv hsne
        have hcon := congrFun hxy γ
        rw [colorCode_apply, colorCode_apply] at hcon
        rcases eq_or_lt_of_le (one_le_colorClassEDist_of_ne (G := Q) hδ_ne_self) with h1x | hgtx <;>
          rcases eq_or_lt_of_le (one_le_colorClassEDist_of_ne (G := Q) (hceC ▸ hδ_ne_self))
            with h1y | hgty
        · exact hδ (h1x.symm.trans h1y)
        · have hGx1 : (G.corona H).colorClassEDist col (.inr (u, a)) γ = 1 :=
            (hQ1 xa hδ_ne_self).mp h1x.symm
          rw [hGx1] at hcon
          have := (hQ1 yb (hceC ▸ hδ_ne_self)).mpr hcon.symm
          rw [this] at hgty
          exact absurd hgty (lt_irrefl 1)
        · have hGy1 : (G.corona H).colorClassEDist col (.inr (u, b)) γ = 1 :=
            (hQ1 yb (hceC ▸ hδ_ne_self)).mp h1y.symm
          rw [hGy1] at hcon
          have := (hQ1 xa hδ_ne_self).mpr hcon
          rw [this] at hgtx
          exact absurd hgtx (lt_irrefl 1)
        · exact hδ ((le_antisymm hQx_le (Order.add_one_le_of_lt hgtx)).trans
            (le_antisymm hQy_le (Order.add_one_le_of_lt hgty)).symm)
      · obtain ⟨β, hβ⟩ := hf.exists_colorClassEDist_ne huv
        let γ : Fin M := ⟨β.val, β.isLt.trans_le (Nat.le_add_right _ _)⟩
        have hset : ∀ (z : V) (w : W),
            (G.corona H).colorClassEDist col (.inr (z, w)) γ = G.colorClassEDist f z β + 1 := by
          intro z w
          rw [colorClassEDist_def, colorClassEDist_def, ← sInf_image_add_one]
          congr 1; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq]
          refine ⟨?_, ?_⟩
          · rintro ⟨v' | ⟨v', w'⟩, hcv, rfl⟩
            · exact ⟨G.edist z v',
                ⟨v', Fin.ext (by simpa [col, γ] using congrArg Fin.val hcv), rfl⟩,
                (edist_corona_fiber_base G H z w v').symm⟩
            · have h1 : l ≤ (col (.inr (v', w'))).val := (hoff_ge _).trans (Nat.le_add_right _ _)
              have h2 : γ.val < l := β.isLt
              have h3 := congrArg Fin.val hcv
              omega
          · rintro ⟨e, ⟨v', hfv', rfl⟩, rfl⟩
            exact ⟨.inl v', Fin.ext (by simpa [col, γ] using congrArg Fin.val hfv'),
              edist_corona_fiber_base G H z w v'⟩
        have hcon := congrFun hxy γ
        rw [colorCode_apply, colorCode_apply, hset u a, hset v b] at hcon
        exact hβ (enat_add_one_inj hcon)
  calc (G.corona H).locatingChromaticNumber
      ≤ M := locatingChromaticNumber_le ⟨col, hcol_loc⟩
    _ = l + ∑ᶠ C : H.ConnectedComponent, (m C - 1) := hM_eq

/-- **General upper bound**: for finite graphs `G` and `H`,
`χ_L(G ⊙ H) ≤ χ_L(G) + ∑ᶠ C, (χ_L(C + K_1) - 1)` over the connected components `C` of `H`.
(Generalized without requiring `G.Connected`, `2 ≤ Nat.card V`, or `Nonempty W`.) -/
theorem corona_locatingChromaticNumber_le_add_finsum [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.corona H).locatingChromaticNumber ≤
      G.locatingChromaticNumber +
        ∑ᶠ C : H.ConnectedComponent,
          ((C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber - 1) := by
  by_cases hV : Nonempty V
  · exact corona_sum_upper_aux G H
  · have : IsEmpty (V ⊕ (V × W)) := ⟨fun x ↦ hV ⟨x.elim id Prod.fst⟩⟩
    have hcard0 : Nat.card (V ⊕ (V × W)) = 0 := Nat.card_of_isEmpty
    have hle := (G.corona H).locatingChromaticNumber_le_natCard
    rw [hcard0] at hle
    exact hle.trans (Nat.zero_le _)

/-- **Combined general bounds**: for finite graphs `G` and `H` with `V` nonempty,
`sup_C χ_L(C + K_1) ≤ χ_L(G ⊙ H) ≤ χ_L(G) + ∑ᶠ C, (χ_L(C + K_1) - 1)`. (Generalized without
requiring `G.Connected`, `2 ≤ Nat.card V`, or `Nonempty W`.) -/
theorem corona_locatingChromaticNumber_bounds [Finite V] [Finite W] [Nonempty V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (⨆ C : H.ConnectedComponent,
        (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber) ≤
      (G.corona H).locatingChromaticNumber ∧
    (G.corona H).locatingChromaticNumber ≤
      G.locatingChromaticNumber +
        ∑ᶠ C : H.ConnectedComponent,
          ((C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber - 1) :=
  ⟨iSup_join_locatingChromaticNumber_le_corona G H,
    corona_locatingChromaticNumber_le_add_finsum G H⟩

end UpperBound

/-! ### 3. Section 2 Erratum 1 Counterexample -/

section ErratumOne

/-- **Counterexample to proof step of Lemma `\label{teo1atas}` (`locating_corona.tex` L149)**:
on `P_2 ⊙ K_1`, the construction of L131–138 assigns the exact same color `2` (0-indexed) to
`.inr (0, ())` and `.inr (1, ())`, refuting L149's claim that `c x = c y` for
`x = (u, a)` and `y = (v, b)` implies `u = v`. -/
theorem erratum1_teo1atas_l149_counterexample :
    let f : Fin 2 → Fin 2 := id
    let c1 : Unit ⊕ Unit → Fin 2
      | .inl () => 0
      | .inr () => 1
    let c : Fin 2 ⊕ (Fin 2 × Unit) → Fin 3
      | .inl u => ⟨(f u).val, Nat.lt_succ_of_lt (f u).isLt⟩
      | .inr (_, ()) => ⟨(c1 (.inl ())).val + 2, by decide⟩
    (pathGraph 2).IsLocatingColoring f ∧
    ((⊤ : SimpleGraph Unit).join (⊤ : SimpleGraph Unit)).IsLocatingColoring c1 ∧
    c (.inr (0, ())) = c (.inr (1, ())) ∧ (0 : Fin 2) ≠ 1 := by
  refine ⟨isLocatingColoring_of_injective (pathGraph 2) Function.injective_id,
    isLocatingColoring_of_injective _ ?_, rfl, by decide⟩
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all

end ErratumOne

end Papers.arxiv_2408_06746
