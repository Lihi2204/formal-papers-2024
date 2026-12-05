module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reimbay Reimbayev, "The Lower Bound for
   Number of Hexagons in Strongly Regular Graphs with Parameters $\lambda=1$ and $\mu=2$",
   arXiv:2409.10620 (v1), https://arxiv.org/abs/2409.10620. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10620.RelationsPart1

import Mathlib.Tactic.FinCases

/-!
# Proposition 5 Relations, Part 2: Six-Vertex Motif Classification

This module proves isomorphism invariance of `localRelSetCard` (`Iso.localRelSetCard_eq`,
`localRelSetCard_induce_eq`) and verifies across the 6-vertex graphs satisfying
`IsUpperTriQuad` that each local motif count matches the Proposition 5 coefficient on
`fig6Graph 0 .. 13` and vanishes elsewhere (`IsUpperTriQuad.localRelSetCard_eq_sum_fig6`).

## Main declarations

- `Iso.localRelSetCard_eq`: isomorphism invariance of `localRelSetCard`.
- `localRelSetCard_induce_eq`: restriction of `localRelSetCard` to an induced subgraph.
- `isTriSub_iff_all_adj`: adjacency characterization of induced triangles.
- `localRelExpCoeff`, `localRelExpCoeff_def`: Proposition 5 coefficients of `fig6Graph 0 .. 13`
  for each relation.
- `IsUpperTriQuad.localRelSetCard_eq_sum_fig6`: per-6-vertex-graph motif expansion.

## Source correspondence

- `lower_bound_for_hexagons.tex` (`arXiv:2409.10620v1`):
  - Proposition 5 (`\label{relations}`, lines 302--333):
    `IsUpperTriQuad.localRelSetCard_eq_sum_fig6`.
-/

public section

namespace Papers.arxiv_2409_10620

open SimpleGraph

section IsoInvariance

private noncomputable def comapInduceIso {U V : Type*} (e : U ↪ V) (G : SimpleGraph V)
    (A : Finset U) :
    (G.comap e).induce (A : Set U) ≃g G.induce ((A.map e : Finset V) : Set V) where
  toFun x := ⟨e x.1, by simp⟩
  invFun y :=
    let hy := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
    ⟨hy.choose, hy.choose_spec.1⟩
  left_inv x := Subtype.ext (e.injective (Finset.mem_map.mp (Finset.mem_coe.mp
    (by simp : e x.1 ∈ ((A.map e : Finset V) : Set V)))).choose_spec.2)
  right_inv y := Subtype.ext (Finset.mem_map.mp (Finset.mem_coe.mp y.2)).choose_spec.2
  map_rel_iff' := Iff.rfl

private lemma isTriSub_map_emb {U V : Type*} (e : U ↪ V) {G : SimpleGraph V} {T : Finset U} :
    isTriSub G (T.map e) ↔ isTriSub (G.comap e) T := by
  rw [isTriSub_iff_iso_cycleThree, isTriSub_iff_iso_cycleThree, Finset.card_map,
    and_congr_right_iff]
  intro _
  let φ := comapInduceIso e G T
  exact ⟨fun ⟨ψ⟩ ↦ ⟨ψ.trans φ.symm⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans φ⟩⟩

private lemma deg_two_map_emb {U V : Type*} (e : U ↪ V) {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.comap e).Adj] {C : Finset U} :
    (∀ u ∈ C.map e, ((C.map e).filter fun v ↦ G.Adj u v).card = 2) ↔
      (∀ u ∈ C, (C.filter fun v ↦ (G.comap e).Adj u v).card = 2) := by
  have hfilt : ∀ u : U, ((C.map e).filter fun v ↦ G.Adj (e u) v) =
      (C.filter fun v ↦ (G.comap e).Adj u v).map e := fun u ↦ by
    ext v; simp only [Finset.mem_filter, Finset.mem_map]
    exact ⟨by rintro ⟨⟨w, hw, rfl⟩, hadj⟩; exact ⟨w, ⟨hw, hadj⟩, rfl⟩,
      by rintro ⟨w, ⟨hw, hadj⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, hadj⟩⟩
  refine ⟨fun h u hu ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [← Finset.card_map e, ← hfilt u]; exact h (e u) (Finset.mem_map_of_mem e hu)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv; rw [hfilt u, Finset.card_map]; exact h u hu

private lemma isQuadSub_map_emb {U V : Type*} (e : U ↪ V) {G : SimpleGraph V} {Q : Finset U} :
    isQuadSub G (Q.map e) ↔ isQuadSub (G.comap e) Q := by
  classical
  rw [isQuadSub_iff_deg_two, isQuadSub_iff_deg_two, Finset.card_map, deg_two_map_emb]

private lemma isPentSub_map_emb {U V : Type*} (e : U ↪ V) {G : SimpleGraph V} {P : Finset U} :
    isPentSub G (P.map e) ↔ isPentSub (G.comap e) P := by
  classical
  rw [isPentSub_iff_deg_two, isPentSub_iff_deg_two, Finset.card_map, deg_two_map_emb]

private lemma map_sdiff_univ {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    (e : U ↪ V) (A : Finset U) :
    Finset.univ.map e \ A.map e = (Finset.univ \ A).map e := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, rfl⟩, hnot⟩
    exact ⟨x, fun hx ↦ hnot ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, fun ⟨y, hy, hyEq⟩ ↦ hx (e.injective hyEq ▸ hy)⟩

private lemma mem_powersetCard_map_univ {U V : Type*} [Fintype U]
    (e : U ↪ V) {k : ℕ} {A' : Finset V} (hA' : A' ∈ (Finset.univ.map e).powersetCard k) :
    ∃ A ∈ (Finset.univ : Finset U).powersetCard k, A.map e = A' := by
  classical
  rw [Finset.mem_powersetCard] at hA'
  have hEq : (Finset.univ.filter fun u ↦ e u ∈ A').map e = A' := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (hA'.1 hv)
      exact ⟨u, hv, rfl⟩
  exact ⟨Finset.univ.filter fun u ↦ e u ∈ A', Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, by rw [← Finset.card_map e, hEq, hA'.2]⟩, hEq⟩

private lemma filter_map_univ_powersetCard {U V : Type*} [Fintype U]
    (e : U ↪ V) (k : ℕ) (P : Finset V → Prop) :
    let := Classical.decPred P
    ((Finset.univ.map e).powersetCard k).filter P =
      ((Finset.univ.powersetCard k).filter fun A ↦ P (A.map e)).map
        ⟨Finset.map e, Finset.map_injective e⟩ := by
  classical
  ext A'
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hmem, hP⟩
    obtain ⟨A, hAp, rfl⟩ := mem_powersetCard_map_univ e (Finset.mem_powersetCard.mpr hmem)
    exact ⟨A, ⟨Finset.mem_powersetCard.mp hAp, hP⟩, rfl⟩
  · rintro ⟨A, ⟨⟨_, hc⟩, hP⟩, rfl⟩
    exact ⟨⟨Finset.map_subset_map.mpr (Finset.subset_univ _), by rw [Finset.card_map, hc]⟩, hP⟩

private lemma powersetCard_map_emb {α β : Type*} (f : α ↪ β) (s : Finset α) (k : ℕ) :
    (s.map f).powersetCard k =
      (s.powersetCard k).map ⟨Finset.map f, Finset.map_injective f⟩ := by
  classical
  ext t
  simp only [Finset.mem_powersetCard, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hsub, hc⟩
    have himg : (s.filter fun a ↦ f a ∈ t).map f = t := by
      ext b
      simp only [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
      · intro hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (hsub hb)
        exact ⟨a, ⟨ha, hb⟩, rfl⟩
    exact ⟨s.filter (fun a ↦ f a ∈ t),
      ⟨Finset.filter_subset _ _, by rw [← Finset.card_map f, himg, hc]⟩, himg⟩
  · rintro ⟨u, ⟨hus, huc⟩, rfl⟩
    exact ⟨Finset.map_subset_map.mpr hus, by rw [Finset.card_map, huc]⟩

private lemma localRelSetCard_comap_eq {U V : Type*} [Fintype U]
    (e : U ↪ V) (G : SimpleGraph V) (r : Fin 7) :
    localRelSetCard r (G.comap e) Finset.univ = localRelSetCard r G (Finset.univ.map e) := by
  classical
  rw [localRelSetCard_def, localRelSetCard_def]
  fin_cases r <;> dsimp only
  · refine Finset.card_bij (fun (p : Finset U × U) _ ↦ (p.1.map e, e p.2)) ?_ ?_ ?_
    · rintro ⟨Q, b⟩ hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Prod.mk.injEq] at hp ⊢
      obtain ⟨Q₀, ⟨hc4, hQ₀⟩, b₀, ⟨hbQ, a, ⟨haQ, haadj⟩, c, ⟨hcQ, hcadj⟩, hac,
        u, hu, v, hv, huv, hua, hub, hvb, hvc⟩, rfl, rfl⟩ := hp
      refine ⟨Q₀.map e, ⟨⟨Finset.map_subset_map.mpr (Finset.subset_univ _),
        by rw [Finset.card_map, hc4]⟩, (isQuadSub_map_emb e).mpr hQ₀⟩, e b₀,
        ⟨Finset.mem_map_of_mem e hbQ, e a, ⟨Finset.mem_map_of_mem e haQ, haadj⟩,
          e c, ⟨Finset.mem_map_of_mem e hcQ, hcadj⟩, e.injective.ne hac,
          e u, by rw [map_sdiff_univ]; exact Finset.mem_map_of_mem e hu,
          e v, by rw [map_sdiff_univ]; exact Finset.mem_map_of_mem e hv,
          e.injective.ne huv, hua, hub, hvb, hvc⟩, rfl, rfl⟩
    · rintro ⟨Q₁, b₁⟩ _ ⟨Q₂, b₂⟩ _ hEq
      exact Prod.ext (Finset.map_injective e (Prod.mk.inj hEq).1)
        (e.injective (Prod.mk.inj hEq).2)
    · rintro ⟨Q', b'⟩ hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hp
      obtain ⟨Q₁, ⟨hQ₁p, hQ₁⟩, b₁, ⟨hb₁, a', ⟨ha'Q, ha'adj⟩, c', ⟨hc'Q, hc'adj⟩, hac,
        u', hu', v', hv', huv, hua, hub, hvb, hvc⟩, rfl, rfl⟩ := hp
      obtain ⟨Q₀, hQ₀p, rfl⟩ := mem_powersetCard_map_univ e hQ₁p
      obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_map.mp hb₁
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha'Q
      obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hc'Q
      rw [map_sdiff_univ] at hu' hv'
      obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_map.mp hu'
      obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_map.mp hv'
      refine ⟨(Q₀, b₀), ?_, rfl⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Prod.mk.injEq]
      exact ⟨Q₀, ⟨(Finset.mem_powersetCard.mp hQ₀p).2, (isQuadSub_map_emb e).mp hQ₁⟩, b₀,
        ⟨hb₀, a₀, ⟨ha₀, ha'adj⟩, c₀, ⟨hc₀, hc'adj⟩, fun h ↦ hac (congrArg e h),
          u₀, hu₀, v₀, hv₀, fun h ↦ huv (congrArg e h), hua, hub, hvb, hvc⟩, rfl, rfl⟩
  · refine Finset.card_bij (fun (p : Finset U × Sym2 U) _ ↦ (p.1.map e, p.2.map e)) ?_ ?_ ?_
    · rintro ⟨P, ed⟩ hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Prod.mk.injEq] at hp ⊢
      obtain ⟨P₀, ⟨hc5, hP₀⟩, ed₀, ⟨hed₀, hnd, hspec⟩, rfl, rfl⟩ := hp
      induction ed₀ using Sym2.ind with | _ x y =>
      rw [Finset.mem_sym2_iff] at hed₀; rw [Sym2.mk_isDiag_iff] at hnd
      refine ⟨P₀.map e, ⟨⟨Finset.map_subset_map.mpr (Finset.subset_univ _),
        by rw [Finset.card_map, hc5]⟩, (isPentSub_map_emb e).mpr hP₀⟩,
        s(e x, e y), ⟨Finset.mem_sym2_iff.mpr fun v hv ↦ ?_,
          Sym2.mk_isDiag_iff.not.mpr (e.injective.ne hnd), fun a' b' hab' ↦ ?_⟩, rfl, rfl⟩
      · rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact Finset.mem_map_of_mem e (hed₀ x (Sym2.mem_mk_left x y))
        · exact Finset.mem_map_of_mem e (hed₀ y (Sym2.mem_mk_right x y))
      · rw [map_sdiff_univ]
        rcases Sym2.eq_iff.mp hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨hxy, z, hz, hzx, hzy⟩ := hspec x y rfl
          exact ⟨hxy, e z, Finset.mem_map_of_mem e hz, hzx, hzy⟩
        · obtain ⟨hyx, z, hz, hzy, hzx⟩ := hspec y x Sym2.eq_swap
          exact ⟨hyx, e z, Finset.mem_map_of_mem e hz, hzy, hzx⟩
    · rintro ⟨P₁, ed₁⟩ _ ⟨P₂, ed₂⟩ _ hEq
      exact Prod.ext (Finset.map_injective e (Prod.mk.inj hEq).1)
        (Sym2.map.injective e.injective (Prod.mk.inj hEq).2)
    · rintro ⟨P', ed'⟩ hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hp
      obtain ⟨P₁, ⟨hP₁p, hP₁⟩, ed₁, ⟨hed₁, hnd, hspec⟩, rfl, rfl⟩ := hp
      obtain ⟨P₀, hP₀p, rfl⟩ := mem_powersetCard_map_univ e hP₁p
      induction ed₁ using Sym2.ind with | _ x' y' =>
      rw [Finset.mem_sym2_iff] at hed₁
      obtain ⟨x, hx, hxEq⟩ := Finset.mem_map.mp (hed₁ x' (Sym2.mem_mk_left x' y'))
      obtain ⟨y, hy, hyEq⟩ := Finset.mem_map.mp (hed₁ y' (Sym2.mem_mk_right x' y'))
      subst hxEq hyEq; rw [Sym2.mk_isDiag_iff] at hnd
      refine ⟨(P₀, s(x, y)), ?_, rfl⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Prod.mk.injEq]
      refine ⟨P₀, ⟨(Finset.mem_powersetCard.mp hP₀p).2, (isPentSub_map_emb e).mp hP₁⟩,
        s(x, y), ⟨Finset.mem_sym2_iff.mpr fun u hu ↦ ?_,
          Sym2.mk_isDiag_iff.not.mpr fun h ↦ hnd (congrArg e h), fun a b hab ↦ ?_⟩, rfl, rfl⟩
      · rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
      · obtain ⟨hadj, z', hz', hza, hzb⟩ := hspec (e a) (e b) (congrArg (Sym2.map e) hab)
        rw [map_sdiff_univ] at hz'
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hz'
        exact ⟨hadj, z, hz, hza, hzb⟩
  · refine Finset.card_bij (fun (p : Finset U × U × U) _ ↦ (p.1.map e, e p.2.1, e p.2.2)) ?_ ?_ ?_
    · rintro ⟨T, a, d⟩ hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Prod.mk.injEq] at hp ⊢
      obtain ⟨T₀, ⟨hc3, hT₀⟩, a₀, ha₀, d₀, ⟨hd₀, had, b, hb, c, hc, hbc, x, hx, y, hy, hxy,
        hxb, hxd, hyc, hyd⟩, rfl, rfl, rfl⟩ := hp
      rw [Finset.mem_erase] at hb hc hx hy
      refine ⟨T₀.map e, ⟨⟨Finset.map_subset_map.mpr (Finset.subset_univ _),
        by rw [Finset.card_map, hc3]⟩, (isTriSub_map_emb e).mpr hT₀⟩, e a₀,
        Finset.mem_map_of_mem e ha₀, e d₀,
        ⟨by rw [map_sdiff_univ]; exact Finset.mem_map_of_mem e hd₀, had,
          e b, Finset.mem_erase.mpr ⟨e.injective.ne hb.1, Finset.mem_map_of_mem e hb.2⟩,
          e c, Finset.mem_erase.mpr ⟨e.injective.ne hc.1, Finset.mem_map_of_mem e hc.2⟩,
          e.injective.ne hbc,
          e x, Finset.mem_erase.mpr ⟨e.injective.ne hx.1,
            by rw [map_sdiff_univ]; exact Finset.mem_map_of_mem e hx.2⟩,
          e y, Finset.mem_erase.mpr ⟨e.injective.ne hy.1,
            by rw [map_sdiff_univ]; exact Finset.mem_map_of_mem e hy.2⟩,
          e.injective.ne hxy, hxb, hxd, hyc, hyd⟩, rfl, rfl, rfl⟩
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (Finset.map_injective e (Prod.mk.inj hEq).1)
        (Prod.ext (e.injective (Prod.mk.inj (Prod.mk.inj hEq).2).1)
          (e.injective (Prod.mk.inj (Prod.mk.inj hEq).2).2))
    · rintro ⟨T', a', d'⟩ hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hp
      obtain ⟨T₁, ⟨hT₁p, hT₁⟩, a₁, ha₁, d₁, ⟨hd₁, had, b', hb', c', hc', hbc, x', hx', y', hy',
        hxy, hxb, hxd, hyc, hyd⟩, rfl, rfl, rfl⟩ := hp
      obtain ⟨T₀, hT₀p, rfl⟩ := mem_powersetCard_map_univ e hT₁p
      obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha₁
      rw [map_sdiff_univ] at hd₁ hx' hy'
      obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_map.mp hd₁
      rw [Finset.mem_erase] at hb' hc' hx' hy'
      obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_map.mp hb'.2
      obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hc'.2
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx'.2
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_map.mp hy'.2
      refine ⟨(T₀, a₀, d₀), ?_, rfl⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Prod.mk.injEq]
      exact ⟨T₀, ⟨(Finset.mem_powersetCard.mp hT₀p).2, (isTriSub_map_emb e).mp hT₁⟩, a₀, ha₀,
        d₀, ⟨hd₀, had,
          b₀, Finset.mem_erase.mpr ⟨fun h ↦ hb'.1 (congrArg e h), hb₀⟩,
          c₀, Finset.mem_erase.mpr ⟨fun h ↦ hc'.1 (congrArg e h), hc₀⟩,
          fun h ↦ hbc (congrArg e h),
          x₀, Finset.mem_erase.mpr ⟨fun h ↦ hx'.1 (congrArg e h), hx₀⟩,
          y₀, Finset.mem_erase.mpr ⟨fun h ↦ hy'.1 (congrArg e h), hy₀⟩,
          fun h ↦ hxy (congrArg e h), hxb, hxd, hyc, hyd⟩, rfl, rfl, rfl⟩
  · let fE : Sym2 U ↪ Sym2 V := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
    refine Finset.card_bij (fun (p : Finset U × Finset (Sym2 U)) _ ↦ (p.1.map e, p.2.map fE))
      ?_ ?_ ?_
    · rintro ⟨Q, op⟩ hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Prod.mk.injEq] at hp ⊢
      obtain ⟨Q₀, ⟨hc4, hQ₀⟩, op₀, ⟨⟨hop_sub, hop_c⟩, a, ha, b, hb, c, hc, d, hd,
        hab, hac, had, hbc, hbd, hcd, hadj1, hadj2, hadj3, hadj4, rfl,
        u, hu, v, hv, huv, hua, hub, hvc, hvd⟩, rfl, rfl⟩ := hp
      refine ⟨Q₀.map e, ⟨⟨Finset.map_subset_map.mpr (Finset.subset_univ _),
        by rw [Finset.card_map, hc4]⟩, (isQuadSub_map_emb e).mpr hQ₀⟩,
        ({s(a, b), s(c, d)} : Finset (Sym2 U)).map fE, ⟨⟨fun ed hed ↦ ?_,
          by rw [Finset.card_map]; simp [Finset.card_pair (show s(a, b) ≠ s(c, d) from fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction)]⟩,
          e a, Finset.mem_map_of_mem e ha, e b, Finset.mem_map_of_mem e hb,
          e c, Finset.mem_map_of_mem e hc, e d, Finset.mem_map_of_mem e hd,
          e.injective.ne hab, e.injective.ne hac, e.injective.ne had,
          e.injective.ne hbc, e.injective.ne hbd, e.injective.ne hcd,
          hadj1, hadj2, hadj3, hadj4, by ext z; simp [fE],
          e u, by rw [map_sdiff_univ]; exact Finset.mem_map_of_mem e hu,
          e v, by rw [map_sdiff_univ]; exact Finset.mem_map_of_mem e hv,
          e.injective.ne huv, hua, hub, hvc, hvd⟩, rfl, rfl⟩
      obtain ⟨ed₀, hed₀, rfl⟩ := Finset.mem_map.mp hed
      induction ed₀ using Sym2.ind with | _ x y =>
      have hxy := Finset.mem_sym2_iff.mp (hop_sub hed₀)
      rw [Finset.mem_sym2_iff]; rintro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Finset.mem_map_of_mem e (hxy x (Sym2.mem_mk_left x y))
      · exact Finset.mem_map_of_mem e (hxy y (Sym2.mem_mk_right x y))
    · rintro ⟨Q₁, op₁⟩ _ ⟨Q₂, op₂⟩ _ hEq
      exact Prod.ext (Finset.map_injective e (Prod.mk.inj hEq).1)
        (Finset.map_injective fE (Prod.mk.inj hEq).2)
    · rintro ⟨Q', op'⟩ hp
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard,
        Prod.mk.injEq] at hp
      obtain ⟨Q₁, ⟨hQ₁p, hQ₁⟩, op₁, ⟨⟨hop_sub, _⟩, a', ha', b', hb', c', hc', d', hd',
        hab, hac, had, hbc, hbd, hcd, hadj1, hadj2, hadj3, hadj4, rfl,
        u', hu', v', hv', huv, hua, hub, hvc, hvd⟩, rfl, rfl⟩ := hp
      obtain ⟨Q₀, hQ₀p, rfl⟩ := mem_powersetCard_map_univ e (Finset.mem_powersetCard.mpr hQ₁p)
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha'; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hb'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hc'; obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hd'
      rw [map_sdiff_univ] at hu' hv'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hu'; obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
      have hpair_ne : s(a, b) ≠ s(c, d) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hac (congrArg e h1)
        · exact had (congrArg e h1)
      refine ⟨(Q₀, {s(a, b), s(c, d)}), ?_, Prod.ext rfl (by ext z; simp [fE])⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Prod.mk.injEq]
      refine ⟨Q₀, ⟨(Finset.mem_powersetCard.mp hQ₀p).2, (isQuadSub_map_emb e).mp hQ₁⟩,
        {s(a, b), s(c, d)}, ⟨⟨fun ed hed ↦ ?_, Finset.card_pair hpair_ne⟩,
          a, ha, b, hb, c, hc, d, hd,
          fun h ↦ hab (congrArg e h), fun h ↦ hac (congrArg e h), fun h ↦ had (congrArg e h),
          fun h ↦ hbc (congrArg e h), fun h ↦ hbd (congrArg e h), fun h ↦ hcd (congrArg e h),
          hadj1, hadj2, hadj3, hadj4, rfl, u, hu, v, hv, fun h ↦ huv (congrArg e h),
          hua, hub, hvc, hvd⟩, rfl, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hed
      rcases hed with rfl | rfl <;> rw [Finset.mem_sym2_iff] <;>
        (intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption)
  · rw [filter_map_univ_powersetCard e 4 (isQuadSub G)]
    simp only [isQuadSub_map_emb]
    rw [powersetCard_map_emb, Finset.filter_map, Finset.card_map]
    congr 1; ext P
    simp only [Finset.mem_filter, Function.Embedding.coeFn_mk, Function.comp_def, Finset.mem_map,
      and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨Q₁, hQ₁, Q₂, hQ₂, hne, hcard, x, hx, y, hy, hxy, hadj⟩
      refine ⟨Q₁.map e, ⟨Q₁, hQ₁, rfl⟩, Q₂.map e, ⟨Q₂, hQ₂, rfl⟩,
        (Finset.map_injective e).ne hne, by rw [← Finset.map_inter, Finset.card_map, hcard],
        e x, by rw [← Finset.map_inter]; exact Finset.mem_map_of_mem e hx,
        e y, by rw [← Finset.map_inter]; exact Finset.mem_map_of_mem e hy,
        e.injective.ne hxy, hadj⟩
    · rintro ⟨_, ⟨Q₁, hQ₁, rfl⟩, _, ⟨Q₂, hQ₂, rfl⟩, hne, hcard, x', hx', y', hy', hxy, hadj⟩
      rw [← Finset.map_inter, Finset.card_map] at hcard
      rw [← Finset.map_inter] at hx' hy'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hy'
      exact ⟨Q₁, hQ₁, Q₂, hQ₂, fun h ↦ hne (congrArg (Finset.map e) h), hcard, x, hx, y, hy,
        fun h ↦ hxy (congrArg e h), hadj⟩
  · rw [filter_map_univ_powersetCard e 3 (isTriSub G)]
    simp only [isTriSub_map_emb]
    rw [powersetCard_map_emb, Finset.filter_map, Finset.card_map]
    congr 1; ext P
    simp only [Finset.mem_filter, Function.Embedding.coeFn_mk, Function.comp_def, Finset.mem_map,
      and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨T₁, hT₁, T₂, hT₂, hne, hdisj⟩
      exact ⟨T₁.map e, ⟨T₁, hT₁, rfl⟩, T₂.map e, ⟨T₂, hT₂, rfl⟩,
        (Finset.map_injective e).ne hne, (Finset.disjoint_map e).mpr hdisj⟩
    · rintro ⟨_, ⟨T₁, hT₁, rfl⟩, _, ⟨T₂, hT₂, rfl⟩, hne, hdisj⟩
      exact ⟨T₁, hT₁, T₂, hT₂, fun h ↦ hne (congrArg (Finset.map e) h),
        (Finset.disjoint_map e).mp hdisj⟩
  · rw [filter_map_univ_powersetCard e 4 (isQuadSub G)]
    simp only [isQuadSub_map_emb]
    rw [Finset.filter_map, Finset.card_map]
    congr 1; ext Q
    simp only [Finset.mem_filter, Function.Embedding.coeFn_mk, Function.comp_def, map_sdiff_univ,
      Finset.mem_map, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨u, hu, v, hv, huv, hadj⟩
      exact ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, e.injective.ne huv, hadj⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv, hadj⟩
      exact ⟨u, hu, v, hv, fun h ↦ huv (congrArg e h), hadj⟩

/-- Graph isomorphisms preserve `localRelSetCard` on `Finset.univ`. -/
theorem Iso.localRelSetCard_eq {U W : Type*} [Fintype U] [Fintype W]
    {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} (φ : H₁ ≃g H₂) (r : Fin 7) :
    localRelSetCard r H₁ Finset.univ = localRelSetCard r H₂ Finset.univ := by
  have h1 : H₁ = H₂.comap φ.toEquiv.toEmbedding := by
    ext x y; exact φ.map_adj_iff.symm
  have h2 : Finset.univ.map φ.toEquiv.toEmbedding = (Finset.univ : Finset W) := by
    ext w
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨φ.symm w, φ.apply_symm_apply w⟩
  rw [h1, localRelSetCard_comap_eq, h2]

/-- Restricting `localRelSetCard r G S` to `G.induce (S : Set V)` on `Finset.univ` preserves
the motif count. -/
theorem localRelSetCard_induce_eq {V : Type*} (G : SimpleGraph V) (S : Finset V) (r : Fin 7) :
    localRelSetCard r (G.induce (S : Set V)) Finset.univ = localRelSetCard r G S := by
  let eS : S ↪ V := Function.Embedding.subtype fun x ↦ x ∈ S
  have heS : Finset.univ.map eS = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, eS, Function.Embedding.coe_subtype]
    exact ⟨by rintro ⟨⟨y, hy⟩, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hcomap : G.induce (S : Set V) = G.comap eS := rfl
  rw [hcomap, localRelSetCard_comap_eq, heS]

end IsoInvariance

section MotifVerification

private structure Edges6R where
  (b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool)
  deriving DecidableEq

private def Edges6R.adj (e : Edges6R) (i j : Fin 6) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => e.b01 | 0, 2 | 2, 0 => e.b02 | 0, 3 | 3, 0 => e.b03
  | 0, 4 | 4, 0 => e.b04 | 0, 5 | 5, 0 => e.b05 | 1, 2 | 2, 1 => e.b12
  | 1, 3 | 3, 1 => e.b13 | 1, 4 | 4, 1 => e.b14 | 1, 5 | 5, 1 => e.b15
  | 2, 3 | 3, 2 => e.b23 | 2, 4 | 4, 2 => e.b24 | 2, 5 | 5, 2 => e.b25
  | 3, 4 | 4, 3 => e.b34 | 3, 5 | 5, 3 => e.b35 | 4, 5 | 5, 4 => e.b45
  | _, _ => false

private lemma Edges6R.adj_symm (e : Edges6R) (i j : Fin 6) : e.adj i j = e.adj j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma Edges6R.adj_self (e : Edges6R) (i : Fin 6) : e.adj i i = false := by
  fin_cases i <;> rfl

private def Edges6R.toGraph (e : Edges6R) : SimpleGraph (Fin 6) where
  Adj i j := e.adj i j = true
  symm := ⟨fun i j h ↦ (e.adj_symm i j).symm.trans h⟩
  loopless := ⟨fun i h ↦ by rw [e.adj_self] at h; exact Bool.false_ne_true h⟩

private instance instDecidableRelEdges6RAdj (e : Edges6R) : DecidableRel e.toGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (e.adj i j = true))

private def Edges6R.ofGraph (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] : Edges6R :=
  ⟨decide (H.Adj 0 1), decide (H.Adj 0 2), decide (H.Adj 0 3), decide (H.Adj 0 4),
   decide (H.Adj 0 5), decide (H.Adj 1 2), decide (H.Adj 1 3), decide (H.Adj 1 4),
   decide (H.Adj 1 5), decide (H.Adj 2 3), decide (H.Adj 2 4), decide (H.Adj 2 5),
   decide (H.Adj 3 4), decide (H.Adj 3 5), decide (H.Adj 4 5)⟩

private lemma Edges6R.adj_ofGraph (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (i j : Fin 6) : (Edges6R.ofGraph H).adj i j = decide (H.Adj i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact (decide_eq_false (H.loopless.irrefl _)).symm
    | exact decide_eq_decide.mpr (H.adj_comm _ _)

private lemma Edges6R.toGraph_ofGraph (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] :
    (Edges6R.ofGraph H).toGraph = H := by
  ext i j
  change (Edges6R.ofGraph H).adj i j = true ↔ H.Adj i j
  rw [Edges6R.adj_ofGraph, decide_eq_true_eq]

private def b2nR (b : Bool) : Nat := if b then 1 else 0

private def pairOk4R (eab c0 c1 c2 c3 : Bool) : Bool :=
  if eab then
    !(c0 && c1) && !(c0 && c2) && !(c0 && c3) && !(c1 && c2) && !(c1 && c3) && !(c2 && c3)
  else
    !(c0 && c1 && c2) && !(c0 && c1 && c3) && !(c0 && c2 && c3) && !(c1 && c2 && c3)

private def isUpperTriQuadER (e : Edges6R) : Bool :=
  pairOk4R e.b01 (e.b02 && e.b12) (e.b03 && e.b13) (e.b04 && e.b14) (e.b05 && e.b15) &&
  pairOk4R e.b02 (e.b01 && e.b12) (e.b03 && e.b23) (e.b04 && e.b24) (e.b05 && e.b25) &&
  pairOk4R e.b03 (e.b01 && e.b13) (e.b02 && e.b23) (e.b04 && e.b34) (e.b05 && e.b35) &&
  pairOk4R e.b04 (e.b01 && e.b14) (e.b02 && e.b24) (e.b03 && e.b34) (e.b05 && e.b45) &&
  pairOk4R e.b05 (e.b01 && e.b15) (e.b02 && e.b25) (e.b03 && e.b35) (e.b04 && e.b45) &&
  pairOk4R e.b12 (e.b01 && e.b02) (e.b13 && e.b23) (e.b14 && e.b24) (e.b15 && e.b25) &&
  pairOk4R e.b13 (e.b01 && e.b03) (e.b12 && e.b23) (e.b14 && e.b34) (e.b15 && e.b35) &&
  pairOk4R e.b14 (e.b01 && e.b04) (e.b12 && e.b24) (e.b13 && e.b34) (e.b15 && e.b45) &&
  pairOk4R e.b15 (e.b01 && e.b05) (e.b12 && e.b25) (e.b13 && e.b35) (e.b14 && e.b45) &&
  pairOk4R e.b23 (e.b02 && e.b03) (e.b12 && e.b13) (e.b24 && e.b34) (e.b25 && e.b35) &&
  pairOk4R e.b24 (e.b02 && e.b04) (e.b12 && e.b14) (e.b23 && e.b34) (e.b25 && e.b45) &&
  pairOk4R e.b25 (e.b02 && e.b05) (e.b12 && e.b15) (e.b23 && e.b35) (e.b24 && e.b45) &&
  pairOk4R e.b34 (e.b03 && e.b04) (e.b13 && e.b14) (e.b23 && e.b24) (e.b35 && e.b45) &&
  pairOk4R e.b35 (e.b03 && e.b05) (e.b13 && e.b15) (e.b23 && e.b25) (e.b34 && e.b45) &&
  pairOk4R e.b45 (e.b04 && e.b05) (e.b14 && e.b15) (e.b24 && e.b25) (e.b34 && e.b35)

private lemma pairOk4R_of_b2n (eab c0 c1 c2 c3 : Bool)
    (h : b2nR c0 + b2nR c1 + b2nR c2 + b2nR c3 ≤ if eab then 1 else 2) :
    pairOk4R eab c0 c1 c2 c3 = true := by
  cases eab <;> cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp_all [pairOk4R, b2nR]

private lemma card_commonNeighbors_toGraphR (e : Edges6R) (i j : Fin 6) :
    Fintype.card (e.toGraph.commonNeighbors i j) =
      ∑ l : Fin 6, b2nR (e.adj i l && e.adj j l) := by
  rw [Fintype.card_of_subtype
    (Finset.univ.filter fun l : Fin 6 ↦ e.toGraph.Adj i l ∧ e.toGraph.Adj j l)
    (fun l ↦ by simp [SimpleGraph.mem_commonNeighbors])]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h1 : e.adj i l = true <;> by_cases h2 : e.adj j l = true <;>
    simp [Edges6R.toGraph, h1, h2, b2nR]

private lemma pairOk4R_of_utq (e : Edges6R) (h : IsUpperTriQuad e.toGraph)
    (i j a b c d : Fin 6) (hij : i < j)
    (hset : ({a, b, c, d} : Finset (Fin 6)) = Finset.univ \ {i, j})
    (hc4 : ({a, b, c, d} : Finset (Fin 6)).card = 4) :
    pairOk4R (e.adj i j) (e.adj i a && e.adj j a) (e.adj i b && e.adj j b)
      (e.adj i c && e.adj j c) (e.adj i d && e.adj j d) = true := by
  rw [isUpperTriQuad_iff] at h
  have hle : (∑ l : Fin 6, b2nR (e.adj i l && e.adj j l)) ≤ if e.adj i j then 1 else 2 := by
    rw [← card_commonNeighbors_toGraphR]
    cases he : e.adj i j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact h.2 (ne_of_lt hij) (by simp [Edges6R.toGraph, he])
    · simp only [↓reduceIte]
      exact h.1 (by simp [Edges6R.toGraph, he])
  have hdisj : Disjoint ({i, j} : Finset (Fin 6)) {a, b, c, d} := by
    rw [hset]; exact disjoint_sdiff_self_right
  have hunion : ({i, j} : Finset (Fin 6)) ∪ {a, b, c, d} = Finset.univ := by
    rw [hset, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hsum : (∑ l : Fin 6, b2nR (e.adj i l && e.adj j l)) =
      b2nR (e.adj i a && e.adj j a) + b2nR (e.adj i b && e.adj j b) +
      b2nR (e.adj i c && e.adj j c) + b2nR (e.adj i d && e.adj j d) := by
    rw [← hunion, Finset.sum_union hdisj]
    have h0 : ∑ l ∈ ({i, j} : Finset (Fin 6)), b2nR (e.adj i l && e.adj j l) = 0 := by
      rw [Finset.sum_pair (ne_of_lt hij), e.adj_self i, e.adj_self j]
      simp [b2nR]
    rw [h0, zero_add]
    have h3 : ∀ {p q r : Fin 6}, ({a, b, c, d} : Finset (Fin 6)) = {p, q, r} → False := fun hEq ↦ by
      have hle := hEq ▸ (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      omega
    have hab : a ≠ b := fun h ↦ h3 (p := a) (q := c) (r := d) (by subst h; ext; simp)
    have hac : a ≠ c := fun h ↦ h3 (p := b) (q := a) (r := d) (by subst h; ext; simp)
    have had : a ≠ d := fun h ↦ h3 (p := b) (q := c) (r := a) (by subst h; ext; simp)
    have hbc : b ≠ c := fun h ↦ h3 (p := a) (q := b) (r := d) (by subst h; ext; simp)
    have hbd : b ≠ d := fun h ↦ h3 (p := a) (q := c) (r := b) (by subst h; ext; simp)
    have hcd : c ≠ d := fun h ↦ h3 (p := a) (q := b) (r := c) (by subst h; ext; simp)
    rw [Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]
    ring
  rw [hsum] at hle
  exact pairOk4R_of_b2n _ _ _ _ _ hle

private lemma isUpperTriQuad_imp_isUpperTriQuadER {e : Edges6R} (h : IsUpperTriQuad e.toGraph) :
    isUpperTriQuadER e = true := by
  simp only [isUpperTriQuadER, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
    pairOk4R_of_utq e h 0 1 2 3 4 5 (by decide) (by decide) (by decide),
    pairOk4R_of_utq e h 0 2 1 3 4 5 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 0 3 1 2 4 5 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 0 4 1 2 3 5 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 0 5 1 2 3 4 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 1 2 0 3 4 5 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 1 3 0 2 4 5 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 1 4 0 2 3 5 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 1 5 0 2 3 4 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 2 3 0 1 4 5 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 2 4 0 1 3 5 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 2 5 0 1 3 4 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 3 4 0 1 2 5 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 3 5 0 1 2 4 (by decide) (by decide) (by decide)⟩,
    pairOk4R_of_utq e h 4 5 0 1 2 3 (by decide) (by decide) (by decide)⟩

private def Edges6R.deg (e : Edges6R) (i : Fin 6) : Nat :=
  b2nR (e.adj i 0) + b2nR (e.adj i 1) + b2nR (e.adj i 2) +
  b2nR (e.adj i 3) + b2nR (e.adj i 4) + b2nR (e.adj i 5)

private def degHistR (d0 d1 d2 d3 d4 d5 k : Nat) : Nat :=
  b2nR (d0 == k) + b2nR (d1 == k) + b2nR (d2 == k) +
  b2nR (d3 == k) + b2nR (d4 == k) + b2nR (d5 == k)

private structure TargetSpecR where
  idx : Fin 14
  (h1 h2 h3 h4 t0 t1 t2 t3 t4 t5 : Nat)
  e0 : Edges6R
  deriving DecidableEq

private def targets13R : List TargetSpecR :=
  [⟨0, 0,0,6,0, 3,3,3,3,3,3,
    ⟨true,true,true,false,false,true,false,true,false,false,false,true,true,true,true⟩⟩,
   ⟨1, 0,3,2,1, 3,4,3,2,2,2,
    ⟨true,false,true,true,false,true,false,true,true,true,false,true,false,false,false⟩⟩,
   ⟨2, 0,2,4,0, 3,3,3,3,2,2,
    ⟨true,false,true,true,false,true,false,true,false,true,false,true,false,true,false⟩⟩,
   ⟨3, 0,2,4,0, 3,3,3,2,3,2,
    ⟨true,true,false,true,false,true,false,false,true,true,false,false,true,false,true⟩⟩,
   ⟨4, 0,4,2,0, 2,2,3,3,2,2,
    ⟨true,true,false,false,false,true,false,false,false,true,false,false,true,true,true⟩⟩,
   ⟨5, 1,2,3,0, 2,2,3,3,3,1,
    ⟨true,false,true,false,false,true,false,false,false,true,true,false,true,false,true⟩⟩,
   ⟨6, 0,5,0,1, 2,2,4,2,2,2,
    ⟨true,false,true,false,false,true,false,false,false,true,true,true,false,false,true⟩⟩,
   ⟨7, 0,4,2,0, 3,3,2,2,2,2,
    ⟨true,false,false,true,true,true,false,false,true,true,false,false,true,false,false⟩⟩,
   ⟨8, 0,4,2,0, 2,2,3,3,2,2,
    ⟨true,false,true,false,false,true,false,false,false,true,true,false,false,true,true⟩⟩,
   ⟨9, 0,4,2,0, 3,2,3,2,2,2,
    ⟨true,false,true,true,false,true,false,false,false,true,false,true,false,false,true⟩⟩,
   ⟨10, 1,4,1,0, 2,2,3,2,2,1,
    ⟨true,false,true,false,false,true,false,false,false,true,true,false,false,false,true⟩⟩,
   ⟨12, 2,4,0,0, 1,1,2,2,2,2,
    ⟨true,false,false,false,false,false,false,false,false,true,false,true,true,false,true⟩⟩,
   ⟨13, 0,6,0,0, 2,2,2,2,2,2,
    ⟨true,true,false,false,false,true,false,false,false,false,false,false,true,true,true⟩⟩]

private lemma targets13R_e0_eq :
    targets13R.map (fun s ↦ (s.idx, s.e0)) =
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] : List (Fin 14)).map
        (fun idx ↦ (idx, Edges6R.ofGraph (fig6Graph idx))) := by
  decide

private def fin6ListR : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private def hasIsoSpecR (s : TargetSpecR) (e : Edges6R) (d0 d1 d2 d3 d4 d5 : Nat) : Bool :=
  s.h1 == degHistR d0 d1 d2 d3 d4 d5 1 && s.h2 == degHistR d0 d1 d2 d3 d4 d5 2 &&
  s.h3 == degHistR d0 d1 d2 d3 d4 d5 3 && s.h4 == degHistR d0 d1 d2 d3 d4 d5 4 &&
  let e0 := s.e0
  let dv : Fin 6 → Nat := fun i ↦ match i.val with
    | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4 | _ => d5
  fin6ListR.any fun p0 ↦ dv p0 == s.t0 &&
    fin6ListR.any fun p1 ↦ p1 != p0 && dv p1 == s.t1 && e0.adj 0 1 == e.adj p0 p1 &&
      fin6ListR.any fun p2 ↦ p2 != p0 && p2 != p1 && dv p2 == s.t2 &&
        e0.adj 0 2 == e.adj p0 p2 && e0.adj 1 2 == e.adj p1 p2 &&
        fin6ListR.any fun p3 ↦ p3 != p0 && p3 != p1 && p3 != p2 && dv p3 == s.t3 &&
          e0.adj 0 3 == e.adj p0 p3 && e0.adj 1 3 == e.adj p1 p3 &&
          e0.adj 2 3 == e.adj p2 p3 &&
          fin6ListR.any fun p4 ↦ p4 != p0 && p4 != p1 && p4 != p2 && p4 != p3 &&
            dv p4 == s.t4 && e0.adj 0 4 == e.adj p0 p4 && e0.adj 1 4 == e.adj p1 p4 &&
            e0.adj 2 4 == e.adj p2 p4 && e0.adj 3 4 == e.adj p3 p4 &&
            fin6ListR.any fun p5 ↦ p5 != p0 && p5 != p1 && p5 != p2 && p5 != p3 &&
              p5 != p4 && e0.adj 0 5 == e.adj p0 p5 && e0.adj 1 5 == e.adj p1 p5 &&
              e0.adj 2 5 == e.adj p2 p5 && e0.adj 3 5 == e.adj p3 p5 &&
              e0.adj 4 5 == e.adj p4 p5

private def hasIso13 (e : Edges6R) : Bool :=
  targets13R.any fun s ↦
    hasIsoSpecR s e (e.deg 0) (e.deg 1) (e.deg 2) (e.deg 3) (e.deg 4) (e.deg 5)

private def checkTplR (e : Edges6R) : Bool :=
  if !isUpperTriQuadER e then true else hasIso13 e

private def forAllBR (f : Bool → Bool) : Bool := f false && f true

private lemma forAllBR_true {f : Bool → Bool} (h : forAllBR f = true) (b : Bool) : f b = true := by
  rw [forAllBR, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private lemma checkR0_all :
    (forAllBR fun b05 ↦ forAllBR fun b24 ↦ forAllBR fun b34 ↦ forAllBR fun b35 ↦
      forAllBR fun b45 ↦ checkTplR
        ⟨true, false, true, true, b05, true, false, true, true, true, b24, true,
          b34, b35, b45⟩) = true := by decide

private lemma checkR1_all :
    (forAllBR fun b25 ↦ forAllBR fun b35 ↦ forAllBR fun b45 ↦ checkTplR
      ⟨true, false, false, true, true, true, false, false, true, true, false, b25,
        true, b35, b45⟩) = true := by decide

private lemma checkR2_all :
    (forAllBR fun b04 ↦ forAllBR fun b05 ↦ forAllBR fun b13 ↦ forAllBR fun b15 ↦
      forAllBR fun b23 ↦ forAllBR fun b24 ↦ forAllBR fun b45 ↦ checkTplR
        ⟨true, true, true, b04, b05, true, b13, true, b15, b23, b24, true,
          true, true, b45⟩) = true := by decide

private lemma checkR3_all :
    (forAllBR fun b05 ↦ forAllBR fun b15 ↦ forAllBR fun b24 ↦ forAllBR fun b34 ↦
      forAllBR fun b45 ↦ checkTplR
        ⟨true, false, true, true, b05, true, false, true, b15, true, b24, true,
          b34, true, b45⟩) = true := by decide

private lemma checkR4_all :
    (forAllBR fun b24 ↦ forAllBR fun b25 ↦ forAllBR fun b34 ↦ forAllBR fun b35 ↦ checkTplR
      ⟨true, true, false, true, false, false, true, false, true, true,
        b24, b25, b34, b35, true⟩) = true := by decide

private lemma checkR5_all :
    (forAllBR fun b03 ↦ forAllBR fun b04 ↦ forAllBR fun b05 ↦ forAllBR fun b13 ↦
      forAllBR fun b14 ↦ forAllBR fun b15 ↦ forAllBR fun b23 ↦ forAllBR fun b24 ↦
      forAllBR fun b25 ↦ checkTplR
        ⟨true, true, b03, b04, b05, true, b13, b14, b15, b23, b24, b25,
          true, true, true⟩) = true := by decide

private lemma checkR6_all :
    (forAllBR fun b04 ↦ forAllBR fun b05 ↦ forAllBR fun b14 ↦ forAllBR fun b15 ↦
      forAllBR fun b24 ↦ forAllBR fun b25 ↦ forAllBR fun b34 ↦ forAllBR fun b35 ↦ checkTplR
        ⟨true, false, true, b04, b05, true, false, b14, b15, true,
          b24, b25, b34, b35, true⟩) = true := by decide

private lemma hasIso13_imp_exists_iso {e : Edges6R} (h : hasIso13 e = true) :
    ∃ idx : Fin 14, Nonempty (fig6Graph idx ≃g e.toGraph) := by
  unfold hasIso13 at h
  rw [List.any_eq_true] at h
  obtain ⟨s, hs_mem, hiso⟩ := h
  have hmap_mem : (s.idx, s.e0) ∈
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] : List (Fin 14)).map
        (fun idx ↦ (idx, Edges6R.ofGraph (fig6Graph idx))) :=
    targets13R_e0_eq ▸ List.mem_map_of_mem hs_mem
  obtain ⟨idx, _, hpair⟩ := List.mem_map.mp hmap_mem
  obtain ⟨hidx, he0⟩ := Prod.mk.inj hpair
  unfold hasIsoSpecR at hiso
  simp only [Bool.and_eq_true] at hiso
  obtain ⟨_, hp0_any⟩ := hiso
  rw [List.any_eq_true] at hp0_any; obtain ⟨p0, _, h0⟩ := hp0_any
  rw [Bool.and_eq_true] at h0; obtain ⟨_, h0'⟩ := h0
  rw [List.any_eq_true] at h0'; obtain ⟨p1, _, h1⟩ := h0'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h1
  obtain ⟨⟨⟨hp10, _⟩, ha01⟩, h1'⟩ := h1
  rw [List.any_eq_true] at h1'; obtain ⟨p2, _, h2⟩ := h1'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h2
  obtain ⟨⟨⟨⟨⟨hp20, hp21⟩, _⟩, ha02⟩, ha12⟩, h2'⟩ := h2
  rw [List.any_eq_true] at h2'; obtain ⟨p3, _, h3⟩ := h2'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h3
  obtain ⟨⟨⟨⟨⟨⟨⟨hp30, hp31⟩, hp32⟩, _⟩, ha03⟩, ha13⟩, ha23⟩, h3'⟩ := h3
  rw [List.any_eq_true] at h3'; obtain ⟨p4, _, h4⟩ := h3'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h4
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp40, hp41⟩, hp42⟩, hp43⟩, _⟩, ha04⟩, ha14⟩, ha24⟩, ha34⟩, h4'⟩ := h4
  rw [List.any_eq_true] at h4'; obtain ⟨p5, _, h5⟩ := h4'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h5
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp50, hp51⟩, hp52⟩, hp53⟩, hp54⟩, ha05⟩, ha15⟩, ha25⟩, ha35⟩, ha45⟩ := h5
  rw [← he0] at ha01 ha02 ha03 ha04 ha05 ha12 ha13 ha14 ha15 ha23 ha24 ha25 ha34 ha35 ha45
  let f : Fin 6 → Fin 6 := ![p0, p1, p2, p3, p4, p5]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [f, hp10, hp10.symm, hp20, hp20.symm, hp21, hp21.symm, hp30, hp30.symm,
        hp31, hp31.symm, hp32, hp32.symm, hp40, hp40.symm, hp41, hp41.symm,
        hp42, hp42.symm, hp43, hp43.symm, hp50, hp50.symm, hp51, hp51.symm,
        hp52, hp52.symm, hp53, hp53.symm, hp54, hp54.symm] at hij ⊢
  let eqv : Fin 6 ≃ Fin 6 := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  have hadj_eq : ∀ i j : Fin 6,
      e.adj (f i) (f j) = (Edges6R.ofGraph (fig6Graph idx)).adj i j := by
    have hsymm : ∀ a b : Fin 6,
        e.adj (f a) (f b) = (Edges6R.ofGraph (fig6Graph idx)).adj a b →
        e.adj (f b) (f a) = (Edges6R.ofGraph (fig6Graph idx)).adj b a := fun a b h ↦ by
      rw [Edges6R.adj_symm e, Edges6R.adj_symm (Edges6R.ofGraph (fig6Graph idx)), h]
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | rw [Edges6R.adj_self, Edges6R.adj_self]
      | exact ha01.symm | exact ha02.symm | exact ha03.symm | exact ha04.symm | exact ha05.symm
      | exact ha12.symm | exact ha13.symm | exact ha14.symm | exact ha15.symm
      | exact ha23.symm | exact ha24.symm | exact ha25.symm
      | exact ha34.symm | exact ha35.symm | exact ha45.symm
      | exact hsymm _ _ ha01.symm | exact hsymm _ _ ha02.symm | exact hsymm _ _ ha03.symm
      | exact hsymm _ _ ha04.symm | exact hsymm _ _ ha05.symm | exact hsymm _ _ ha12.symm
      | exact hsymm _ _ ha13.symm | exact hsymm _ _ ha14.symm | exact hsymm _ _ ha15.symm
      | exact hsymm _ _ ha23.symm | exact hsymm _ _ ha24.symm | exact hsymm _ _ ha25.symm
      | exact hsymm _ _ ha34.symm | exact hsymm _ _ ha35.symm | exact hsymm _ _ ha45.symm
  have hm0 : (Edges6R.ofGraph (fig6Graph idx)).toGraph = fig6Graph idx :=
    Edges6R.toGraph_ofGraph (fig6Graph idx)
  refine ⟨idx, ⟨{ toEquiv := eqv, map_rel_iff' := fun {i j} ↦ ?_ }⟩⟩
  change e.adj (f i) (f j) = true ↔ (fig6Graph idx).Adj i j
  rw [← hm0]
  change e.adj (f i) (f j) = true ↔ (Edges6R.ofGraph (fig6Graph idx)).adj i j = true
  rw [hadj_eq i j]

/-- Characterization of `isTriSub` by pairwise adjacency of all three vertices. -/
theorem isTriSub_iff_all_adj {V : Type*} {G : SimpleGraph V} {T : Finset V} :
    isTriSub G T ↔ T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v := by
  rw [isTriSub_def]

/-- Expected motif coefficient of `fig6Graph idx` for local double-counting relation `r`. -/
@[expose]
def localRelExpCoeff (r : Fin 7) (idx : Fin 14) : ℕ :=
  match r.val, idx.val with
  | 0, 1 => 1
  | 1, 3 | 1, 7 => 1
  | 2, 0 => 6 | 2, 3 => 1
  | 3, 0 => 3 | 3, 2 => 1
  | 4, 0 => 3 | 4, 3 => 1 | 4, 8 => 1
  | 5, 0 | 5, 2 | 5, 4 | 5, 13 => 1
  | 6, 0 => 3 | 6, 3 => 2 | 6, 8 => 2 | 6, 5 | 6, 6 | 6, 9 | 6, 10 | 6, 12 => 1
  | _, _ => 0

/-- Definitional unfolding of `localRelExpCoeff`. -/
theorem localRelExpCoeff_def (r : Fin 7) (idx : Fin 14) :
    localRelExpCoeff r idx =
      match r.val, idx.val with
      | 0, 1 => 1
      | 1, 3 | 1, 7 => 1
      | 2, 0 => 6 | 2, 3 => 1
      | 3, 0 => 3 | 3, 2 => 1
      | 4, 0 => 3 | 4, 3 => 1 | 4, 8 => 1
      | 5, 0 | 5, 2 | 5, 4 | 5, 13 => 1
      | 6, 0 => 3 | 6, 3 => 2 | 6, 8 => 2 | 6, 5 | 6, 6 | 6, 9 | 6, 10 | 6, 12 => 1
      | _, _ => 0 :=
  rfl

private def isTriB (e : Edges6R) (T : Finset (Fin 6)) : Bool :=
  decide (T.card = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → e.adj u v = true)

private def isQuadB (e : Edges6R) (Q : Finset (Fin 6)) : Bool :=
  decide (Q.card = 4 ∧ ∀ u ∈ Q, (Q.filter fun v ↦ e.adj u v = true).card = 2)

private def isPentB (e : Edges6R) (P : Finset (Fin 6)) : Bool :=
  decide (P.card = 5 ∧ ∀ u ∈ P, (P.filter fun v ↦ e.adj u v = true).card = 2)

private lemma isTriB_iff (e : Edges6R) (T : Finset (Fin 6)) :
    isTriB e T = true ↔ isTriSub e.toGraph T := by
  rw [isTriSub_iff_all_adj, isTriB, decide_eq_true_eq]; rfl

private lemma isQuadB_iff (e : Edges6R) (Q : Finset (Fin 6)) :
    isQuadB e Q = true ↔ isQuadSub e.toGraph Q := by
  rw [isQuadSub_iff_deg_two, isQuadB, decide_eq_true_eq]; rfl

private lemma isPentB_iff (e : Edges6R) (P : Finset (Fin 6)) :
    isPentB e P = true ↔ isPentSub e.toGraph P := by
  rw [isPentSub_iff_deg_two, isPentB, decide_eq_true_eq]; rfl

private def rel0E (e : Edges6R) : ℕ :=
  ∑ Q ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
    if isQuadB e Q then
      (Q.filter fun b ↦
        let nbrs := Q.filter fun x ↦ e.adj b x = true
        let rest := Finset.univ \ Q
        decide (∃ a ∈ nbrs, ∃ c ∈ nbrs, a ≠ c ∧
          ∃ u ∈ rest, ∃ v ∈ rest, u ≠ v ∧
            e.adj u a = true ∧ e.adj u b = true ∧
            e.adj v b = true ∧ e.adj v c = true)).card
    else 0

private def rel1E (e : Edges6R) : ℕ :=
  ∑ P ∈ (Finset.univ : Finset (Fin 6)).powersetCard 5,
    if isPentB e P then
      (P.sym2.filter fun ed ↦ decide (¬ ed.IsDiag) &&
        decide (∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ ed = s(a, b) ∧ e.adj a b = true ∧
          ∃ z ∈ Finset.univ \ P, e.adj z a = true ∧ e.adj z b = true)).card
    else 0

private def rel2E (e : Edges6R) : ℕ :=
  ∑ T ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
    if isTriB e T then
      ∑ a ∈ T, ((Finset.univ \ T).filter fun d ↦
        e.adj a d &&
        decide (∃ b ∈ T.erase a, ∃ c ∈ T.erase a, b ≠ c ∧
          ∃ x ∈ (Finset.univ \ T).erase d, ∃ y ∈ (Finset.univ \ T).erase d, x ≠ y ∧
            e.adj x b = true ∧ e.adj x d = true ∧
            e.adj y c = true ∧ e.adj y d = true)).card
    else 0

private def rel3E (e : Edges6R) : ℕ :=
  ∑ Q ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
    if isQuadB e Q then
      ((Q.sym2.powersetCard 2).filter fun op ↦
        let rest := Finset.univ \ Q
        decide (∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ e.adj a b = true ∧
          ∃ c ∈ Q, c ≠ a ∧ c ≠ b ∧ e.adj b c = true ∧
          ∃ d ∈ Q, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ e.adj c d = true ∧ e.adj d a = true ∧
          op = {s(a, b), s(c, d)} ∧
          ∃ u ∈ rest, ∃ v ∈ rest, u ≠ v ∧
            e.adj u a = true ∧ e.adj u b = true ∧
            e.adj v c = true ∧ e.adj v d = true)).card
    else 0

private def rel4E (e : Edges6R) : ℕ :=
  ((((Finset.univ : Finset (Fin 6)).powersetCard 4).filter
      (fun Q ↦ isQuadB e Q = true)).powersetCard 2).filter
    (fun P ↦ decide (∃ Q₁ ∈ P, ∃ Q₂ ∈ P, Q₁ ≠ Q₂ ∧ (Q₁ ∩ Q₂).card = 2 ∧
      ∃ x ∈ Q₁ ∩ Q₂, ∃ y ∈ Q₁ ∩ Q₂, x ≠ y ∧ e.adj x y = true)) |>.card

private def rel5E (e : Edges6R) : ℕ :=
  ((((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
      (fun T ↦ isTriB e T = true)).powersetCard 2).filter
    (fun P ↦ decide (∃ T₁ ∈ P, ∃ T₂ ∈ P, T₁ ≠ T₂ ∧ ∀ x ∈ T₁, x ∉ T₂)) |>.card

private def rel6E (e : Edges6R) : ℕ :=
  (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter fun Q ↦
    isQuadB e Q &&
    decide (∃ u ∈ Finset.univ \ Q, ∃ v ∈ Finset.univ \ Q,
      u ≠ v ∧ e.adj u v = true)).card

private def relCountE (r : Fin 7) (e : Edges6R) : ℕ :=
  match r.val with
  | 0 => rel0E e | 1 => rel1E e | 2 => rel2E e | 3 => rel3E e
  | 4 => rel4E e | 5 => rel5E e | _ => rel6E e

private lemma relCountE_fig6Graph (idx : Fin 14) (r : Fin 7) :
    relCountE r (Edges6R.ofGraph (fig6Graph idx)) = localRelExpCoeff r idx := by
  fin_cases idx <;> fin_cases r <;> decide

private lemma card_biUnion_inst {α β : Type*} {dec : DecidableEq β}
    (s : Finset α) (f : α → Finset β) (h : (s : Set α).PairwiseDisjoint f) :
    (@Finset.biUnion _ _ dec s f).card = ∑ a ∈ s, (f a).card := by
  convert Finset.card_biUnion h

private lemma card_image_inst {α β : Type*} {dec : DecidableEq β}
    {s : Finset α} {f : α → β} (hf : Function.Injective f) :
    (@Finset.image _ _ dec f s).card = s.card := by
  convert Finset.card_image_of_injective s hf

private lemma pairwiseDisjoint_of_key {α β δ : Type*} {dec : DecidableEq δ}
    (s : Set α) (f : α → Finset β) (g : (x : α) → β → δ) (k : δ → α)
    (hk : ∀ x b, k (g x b) = x) :
    s.PairwiseDisjoint (fun x ↦ @Finset.image _ _ dec (g x) (f x)) := by
  intro x₁ _ x₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [Finset.mem_image] at h1 h2
  obtain ⟨b₁, _, rfl⟩ := h1
  obtain ⟨b₂, _, hEq⟩ := h2
  exact hne ((hk x₁ b₁).symm.trans ((congrArg k hEq.symm).trans (hk x₂ b₂)))

private lemma localRelSetCard_toGraph (e : Edges6R) (r : Fin 7) :
    localRelSetCard r e.toGraph Finset.univ = relCountE r e := by
  rw [localRelSetCard_def]
  fin_cases r
  · dsimp only [relCountE, rel0E]
    rw [card_biUnion_inst _ _ (pairwiseDisjoint_of_key _ _ _ Prod.fst fun _ _ ↦ rfl),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    by_cases hQ : isQuadSub e.toGraph Q
    · simp only [hQ, (isQuadB_iff e Q).mpr hQ, ↓reduceIte]
      rw [card_image_inst (fun _ _ h ↦ (Prod.mk.inj h).2)]
      congr 1; ext b; simp only [Finset.mem_filter, decide_eq_true_eq]; congr!
    · simp [hQ, Bool.eq_false_iff.mpr fun h ↦ hQ ((isQuadB_iff e Q).mp h)]
  · dsimp only [relCountE, rel1E]
    rw [card_biUnion_inst _ _ (pairwiseDisjoint_of_key _ _ _ Prod.fst fun _ _ ↦ rfl),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases hP : isPentSub e.toGraph P
    · simp only [hP, (isPentB_iff e P).mpr hP, ↓reduceIte]
      rw [card_image_inst (fun _ _ h ↦ (Prod.mk.inj h).2)]
      congr 1; ext ed
      simp only [Finset.mem_filter, Finset.mem_sym2_iff, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hed, hnd, hspec⟩
        refine ⟨hed, hnd, ?_⟩
        induction ed using Sym2.ind with | _ a₀ b₀ =>
        obtain ⟨hab, z, hz, hza, hzb⟩ := hspec a₀ b₀ rfl
        exact ⟨a₀, hed a₀ (Sym2.mem_mk_left _ _), b₀, hed b₀ (Sym2.mem_mk_right _ _),
          Sym2.mk_isDiag_iff.not.mp hnd, rfl, hab, z, by convert hz, hza, hzb⟩
      · rintro ⟨hed, hnd, a₀, ha₀, b₀, hb₀, _, hEq₀, hab, z, hz, hza, hzb⟩
        refine ⟨hed, hnd, fun a b hEq ↦ ?_⟩
        have hab' : e.toGraph.Adj a₀ b₀ := hab
        rcases Sym2.eq_iff.mp (hEq₀.symm.trans hEq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hab', z, by convert hz, hza, hzb⟩
        · exact ⟨hab'.symm, z, by convert hz, hzb, hza⟩
    · simp [hP, Bool.eq_false_iff.mpr fun h ↦ hP ((isPentB_iff e P).mp h)]
  · dsimp only [relCountE, rel2E]
    rw [card_biUnion_inst]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases hT : isTriSub e.toGraph T
      · simp only [hT, (isTriB_iff e T).mpr hT, ↓reduceIte]
        rw [card_biUnion_inst _ _
          (pairwiseDisjoint_of_key _ _ _ (fun p ↦ p.2.1) fun _ _ ↦ rfl)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [card_image_inst (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)]
        congr 1; ext d; simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq]; congr!
      · simp [hT, Bool.eq_false_iff.mpr fun h ↦ hT ((isTriB_iff e T).mp h)]
    · intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, hEq⟩ := h2
      exact hne (Prod.mk.inj hEq).1.symm
  · dsimp only [relCountE, rel3E]
    rw [card_biUnion_inst _ _ (pairwiseDisjoint_of_key _ _ _ Prod.fst fun _ _ ↦ rfl),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    by_cases hQ : isQuadSub e.toGraph Q
    · simp only [hQ, (isQuadB_iff e Q).mpr hQ, ↓reduceIte]
      rw [card_image_inst (fun _ _ h ↦ (Prod.mk.inj h).2)]
      congr 1; ext op
      simp only [Finset.mem_filter, decide_eq_true_eq]
      refine and_congr Iff.rfl ⟨fun ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd,
          h1, h2, h3, h4, hop, u, hu, v, hv, huv, hua, hub, hvc, hvd⟩ ↦
        ⟨a, ha, b, hb, hab, h1, c, hc, hac.symm, hbc.symm, h2, d, hd, had.symm, hbd.symm,
          hcd.symm, h3, h4, by convert hop, u, by convert hu, v, by convert hv, huv,
          hua, hub, hvc, hvd⟩,
        fun ⟨a, ha, b, hb, hab, h1, c, hc, hca, hcb, h2, d, hd, hda, hdb, hdc, h3, h4,
          hop, u, hu, v, hv, huv, hua, hub, hvc, hvd⟩ ↦
        ⟨a, ha, b, hb, c, hc, d, hd, hab, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm,
          h1, h2, h3, h4, by convert hop, u, by convert hu, v, by convert hv, huv,
          hua, hub, hvc, hvd⟩⟩
    · simp [hQ, Bool.eq_false_iff.mpr fun h ↦ hQ ((isQuadB_iff e Q).mp h)]
  · dsimp only [relCountE, rel4E]
    congr 1; ext P
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
      decide_eq_true_eq, isQuadB_iff]
    congr!
  · dsimp only [relCountE, rel5E]
    congr 1; ext P
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
      decide_eq_true_eq, Finset.disjoint_left, isTriB_iff]
  · dsimp only [relCountE, rel6E]
    congr 1; ext Q
    simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq, isQuadB_iff, and_assoc]
    congr!

private lemma localRelSetCard_fig6Graph (idx : Fin 14) (r : Fin 7) :
    localRelSetCard r (fig6Graph idx) Finset.univ = localRelExpCoeff r idx := by
  rw [← Edges6R.toGraph_ofGraph (fig6Graph idx), localRelSetCard_toGraph, relCountE_fig6Graph]

private lemma inj_vec6 {v₀ v₁ v₂ v₃ v₄ v₅ : Fin 6}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅) :
    Function.Injective ![v₀, v₁, v₂, v₃, v₄, v₅] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [h01, h01.symm, h02, h02.symm, h03, h03.symm, h04, h04.symm, h05, h05.symm,
      h12, h12.symm, h13, h13.symm, h14, h14.symm, h15, h15.symm,
      h23, h23.symm, h24, h24.symm, h25, h25.symm,
      h34, h34.symm, h35, h35.symm, h45, h45.symm] at hij ⊢

private lemma check_tpl_of_perm {e : Edges6R} (hutq : IsUpperTriQuad e.toGraph)
    (v₀ v₁ v₂ v₃ v₄ v₅ : Fin 6) (hinj : Function.Injective ![v₀, v₁, v₂, v₃, v₄, v₅])
    (hcheck : checkTplR
      ⟨decide (e.toGraph.Adj v₀ v₁), decide (e.toGraph.Adj v₀ v₂),
       decide (e.toGraph.Adj v₀ v₃), decide (e.toGraph.Adj v₀ v₄),
       decide (e.toGraph.Adj v₀ v₅), decide (e.toGraph.Adj v₁ v₂),
       decide (e.toGraph.Adj v₁ v₃), decide (e.toGraph.Adj v₁ v₄),
       decide (e.toGraph.Adj v₁ v₅), decide (e.toGraph.Adj v₂ v₃),
       decide (e.toGraph.Adj v₂ v₄), decide (e.toGraph.Adj v₂ v₅),
       decide (e.toGraph.Adj v₃ v₄), decide (e.toGraph.Adj v₃ v₅),
       decide (e.toGraph.Adj v₄ v₅)⟩ = true) :
    ∃ idx : Fin 14, Nonempty (fig6Graph idx ≃g e.toGraph) := by
  let σ : Fin 6 ≃ Fin 6 := Equiv.ofBijective ![v₀, v₁, v₂, v₃, v₄, v₅]
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  let e' := Edges6R.ofGraph (e.toGraph.comap σ.toEmbedding)
  have he' : e' =
      ⟨decide (e.toGraph.Adj v₀ v₁), decide (e.toGraph.Adj v₀ v₂),
       decide (e.toGraph.Adj v₀ v₃), decide (e.toGraph.Adj v₀ v₄),
       decide (e.toGraph.Adj v₀ v₅), decide (e.toGraph.Adj v₁ v₂),
       decide (e.toGraph.Adj v₁ v₃), decide (e.toGraph.Adj v₁ v₄),
       decide (e.toGraph.Adj v₁ v₅), decide (e.toGraph.Adj v₂ v₃),
       decide (e.toGraph.Adj v₂ v₄), decide (e.toGraph.Adj v₂ v₅),
       decide (e.toGraph.Adj v₃ v₄), decide (e.toGraph.Adj v₃ v₅),
       decide (e.toGraph.Adj v₄ v₅)⟩ := by
    simp only [e', Edges6R.ofGraph, comap_adj, Function.Embedding.coeFn_mk]; rfl
  have hσIso : e'.toGraph ≃g e.toGraph :=
    { toEquiv := σ
      map_rel_iff' := fun {i j} ↦ by
        change e.toGraph.Adj (σ i) (σ j) ↔ e'.adj i j = true
        rw [Edges6R.adj_ofGraph, decide_eq_true_eq]; rfl }
  have her := isUpperTriQuad_imp_isUpperTriQuadER ((Iso.isUpperTriQuad_iff hσIso).mpr hutq)
  have hiso13 : hasIso13 e' = true := by
    rw [← he'] at hcheck; unfold checkTplR at hcheck
    simp only [her, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck; exact hcheck
  obtain ⟨idx, ⟨ψ⟩⟩ := hasIso13_imp_exists_iso hiso13
  exact ⟨idx, ⟨ψ.trans hσIso⟩⟩

private lemma quad_order_from_adj_pair {V : Type*} {G : SimpleGraph V}
    {Q : Finset V} (hQ : isQuadSub G Q) {a b c : V}
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hac : a ≠ c) (hba : G.Adj b a) (hbc : G.Adj b c) :
    ∃ d ∈ Q, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ G.Adj a d ∧ G.Adj c d ∧ ¬ G.Adj b d ∧ ¬ G.Adj a c := by
  classical
  rw [isQuadSub_iff_deg_two] at hQ; rcases hQ with ⟨hc4, hdeg⟩
  have hQ_sub : ({a, b, c} : Finset V) ⊆ Q := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hrem_card : (Q \ {a, b, c}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hQ_sub, hc4,
      Finset.card_insert_of_notMem (by simp [hba.ne.symm, hac]), Finset.card_pair hbc.ne]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hd_mem : d ∈ Q \ {a, b, c} := hd_eq ▸ Finset.mem_singleton_self d
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd_mem
  push Not at hd_mem; obtain ⟨hdQ, hda, hdb, hdc⟩ := hd_mem
  have hQ_eq : Q = {a, b, c, d} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by
    rw [hc4, Finset.card_insert_of_notMem (by simp [hba.ne.symm, hac, hda.symm]),
      Finset.card_insert_of_notMem (by simp [hbc.ne, hdb.symm]),
      Finset.card_pair hdc.symm])).symm
  have hnb_b : Q.filter (G.Adj b ·) = {a, c} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨‹_›, ‹_›⟩)
    (by rw [hdeg b hb, Finset.card_pair hac])).symm
  have hnb_bd : ¬ G.Adj b d := fun hadj ↦ by
    have : d ∈ ({a, c} : Finset V) := hnb_b ▸ Finset.mem_filter.mpr ⟨hdQ, hadj⟩
    simp [hda, hdc] at this
  have hnb_d : Q.filter (G.Adj d ·) = {a, c} := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    rw [Finset.mem_filter] at hx; have hxQ := hx.1; rw [hQ_eq] at hxQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ ⊢
    rcases hxQ with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hx.2.symm hnb_bd
    · exact Or.inr rfl
    · exact absurd hx.2 G.irrefl) (by rw [hdeg d hdQ, Finset.card_pair hac])
  have had : G.Adj a d := (Finset.mem_filter.mp (hnb_d.symm ▸ Finset.mem_insert_self a {c})).2.symm
  have hcd : G.Adj c d := (Finset.mem_filter.mp (hnb_d.symm ▸
    Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).2.symm
  have hnb_a : Q.filter (G.Adj a ·) = {b, d} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hb, hba.symm⟩
    · exact Finset.mem_filter.mpr ⟨hdQ, had⟩) (by rw [hdeg a ha, Finset.card_pair hdb.symm])).symm
  have hnac : ¬ G.Adj a c := fun hadj ↦ by
    have : c ∈ ({b, d} : Finset V) := hnb_a ▸ Finset.mem_filter.mpr ⟨hc, hadj⟩
    simp [hbc.ne.symm, hdc.symm] at this
  exact ⟨d, hdQ, hda, hdb, hdc, had, hcd, hnb_bd, hnac⟩

private lemma quad_order_from_edge {V : Type*} {G : SimpleGraph V}
    {Q : Finset V} (hQ : isQuadSub G Q) {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) (hxy : G.Adj x y) :
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ a ≠ b ∧
      G.Adj x a ∧ G.Adj y b ∧ G.Adj a b ∧ ¬ G.Adj x b ∧ ¬ G.Adj y a := by
  classical
  have hQ' := hQ; rw [isQuadSub_iff_deg_two] at hQ'
  have hc1 : ((Q.filter (G.Adj x ·)).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hy, hxy⟩), hQ'.2 x hx]
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
  have ha_mem : a ∈ (Q.filter (G.Adj x ·)).erase y := ha_eq ▸ Finset.mem_singleton_self a
  rw [Finset.mem_erase, Finset.mem_filter] at ha_mem
  obtain ⟨hay, haQ, hxa⟩ := ha_mem
  obtain ⟨b, hbQ, hby, hbx, hba, h1, h2, h3, h4⟩ :=
    quad_order_from_adj_pair hQ hy hx haQ hay.symm hxy hxa
  exact ⟨a, haQ, b, hbQ, hxa.ne.symm, hay, hbx, hby, hba.symm, hxa, h1, h2, h3, h4⟩

private lemma pent_order_from_adj {V : Type*} {G : SimpleGraph V}
    {P : Finset V} (hP : isPentSub G P) {v₀ v₁ : V} (hv0 : v₀ ∈ P) (hv1 : v₁ ∈ P)
    (h01 : G.Adj v₀ v₁) :
    ∃ v₂ ∈ P, ∃ v₃ ∈ P, ∃ v₄ ∈ P,
      v₂ ≠ v₀ ∧ v₂ ≠ v₁ ∧ v₃ ≠ v₀ ∧ v₃ ≠ v₁ ∧ v₃ ≠ v₂ ∧
      v₄ ≠ v₀ ∧ v₄ ≠ v₁ ∧ v₄ ≠ v₂ ∧ v₄ ≠ v₃ ∧
      G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₀ v₄ ∧
      ¬ G.Adj v₀ v₂ ∧ ¬ G.Adj v₀ v₃ ∧ ¬ G.Adj v₁ v₃ ∧ ¬ G.Adj v₁ v₄ ∧ ¬ G.Adj v₂ v₄ := by
  classical
  rw [isPentSub_iff_deg_two] at hP; rcases hP with ⟨hc5, hdeg⟩
  obtain ⟨v₄, hv4_eq⟩ := Finset.card_eq_one.mp (show ((P.filter (G.Adj v₀ ·)).erase v₁).card = 1
    by rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv1, h01⟩), hdeg v₀ hv0])
  have hv4_mem : v₄ ∈ (P.filter (G.Adj v₀ ·)).erase v₁ := hv4_eq ▸ Finset.mem_singleton_self v₄
  rw [Finset.mem_erase, Finset.mem_filter] at hv4_mem; obtain ⟨h41, hv4, h04⟩ := hv4_mem
  obtain ⟨v₂, hv2_eq⟩ := Finset.card_eq_one.mp (show ((P.filter (G.Adj v₁ ·)).erase v₀).card = 1
    by rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv0, h01.symm⟩), hdeg v₁ hv1])
  have hv2_mem : v₂ ∈ (P.filter (G.Adj v₁ ·)).erase v₀ := hv2_eq ▸ Finset.mem_singleton_self v₂
  rw [Finset.mem_erase, Finset.mem_filter] at hv2_mem; obtain ⟨h20, hv2, h12⟩ := hv2_mem
  have hnb0 : P.filter (G.Adj v₀ ·) = {v₁, v₄} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨‹_›, ‹_›⟩)
    (by rw [hdeg v₀ hv0, Finset.card_pair h41.symm])).symm
  have hnb1 : P.filter (G.Adj v₁ ·) = {v₀, v₂} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hv0, h01.symm⟩
    · exact Finset.mem_filter.mpr ⟨hv2, h12⟩)
    (by rw [hdeg v₁ hv1, Finset.card_pair h20.symm])).symm
  have h24 : v₂ ≠ v₄ := by
    rintro rfl
    have hrem2 : (P \ {v₀, v₁, v₂}).card = 2 := by
      rw [Finset.card_sdiff_of_subset (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption), hc5,
        Finset.card_insert_of_notMem (by simp [h01.ne, h04.ne]), Finset.card_pair h12.ne]
    obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp (by omega : 0 < (P \ {v₀, v₁, v₂}).card)
    have hx' := hx_mem
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx'
    push Not at hx'; obtain ⟨hxP, hx0, hx1, hx2⟩ := hx'
    have hnb2 : P.filter (G.Adj v₂ ·) = {v₀, v₁} := (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hv0, h04.symm⟩
      · exact Finset.mem_filter.mpr ⟨hv1, h12.symm⟩)
      (by rw [hdeg v₂ hv2, Finset.card_pair h01.ne])).symm
    have hx_sub : P.filter (G.Adj x ·) ⊆ (P \ {v₀, v₁, v₂}).erase x := by
      intro z hz; rw [Finset.mem_filter] at hz
      refine Finset.mem_erase.mpr ⟨hz.2.ne.symm, Finset.mem_sdiff.mpr ⟨hz.1, fun hmem ↦ ?_⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · have : x ∈ ({v₁, v₂} : Finset V) := hnb0 ▸ Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩
        simp [hx1, hx2] at this
      · have : x ∈ ({v₀, v₂} : Finset V) := hnb1 ▸ Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩
        simp [hx0, hx2] at this
      · have : x ∈ ({v₀, v₁} : Finset V) := hnb2 ▸ Finset.mem_filter.mpr ⟨hxP, hz.2.symm⟩
        simp [hx0, hx1] at this
    have hle1 : (P.filter (G.Adj x ·)).card ≤ 1 := (Finset.card_le_card hx_sub).trans
      (by rw [Finset.card_erase_of_mem hx_mem, hrem2])
    have := hdeg x hxP; omega
  have hrem1 : (P \ {v₀, v₁, v₂, v₄}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption), hc5,
      Finset.card_insert_of_notMem (by simp [h01.ne, h20.symm, h04.ne]),
      Finset.card_insert_of_notMem (by simp [h12.ne, h41.symm]), Finset.card_pair h24]
  obtain ⟨v₃, hv3_eq⟩ := Finset.card_eq_one.mp hrem1
  have hv3_mem : v₃ ∈ P \ {v₀, v₁, v₂, v₄} := hv3_eq ▸ Finset.mem_singleton_self v₃
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at hv3_mem
  push Not at hv3_mem; obtain ⟨hv3, h30, h31, h32, h34⟩ := hv3_mem
  have hP_eq : P = {v₀, v₁, v₂, v₃, v₄} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption) (by
    rw [hc5, Finset.card_insert_of_notMem (by simp [h01.ne, h20.symm, h30.symm, h04.ne]),
      Finset.card_insert_of_notMem (by simp [h12.ne, h31.symm, h41.symm]),
      Finset.card_insert_of_notMem (by simp [h32.symm, h24]), Finset.card_pair h34])).symm
  have hno : ∀ {x a b : V}, P.filter (G.Adj x ·) = {a, b} →
      ∀ {y}, y ∈ P → y ≠ a → y ≠ b → ¬ G.Adj x y := fun {x a b} hf {y} hy ha hb had ↦ by
    have : y ∈ ({a, b} : Finset V) := hf ▸ Finset.mem_filter.mpr ⟨hy, had⟩; simp [ha, hb] at this
  have hna02 := hno hnb0 hv2 h12.ne.symm h24
  have hna03 := hno hnb0 hv3 h31 h34
  have hna13 := hno hnb1 hv3 h30 h32
  have hna14 := hno hnb1 hv4 h04.ne.symm h24.symm
  have hnb3 : P.filter (G.Adj v₃ ·) = {v₂, v₄} := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    rw [Finset.mem_filter] at hx; have hxP := hx.1; rw [hP_eq] at hxP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxP ⊢
    rcases hxP with rfl | rfl | rfl | rfl | rfl
    · exact absurd hx.2.symm hna03
    · exact absurd hx.2.symm hna13
    · exact Or.inl rfl
    · exact absurd hx.2 G.irrefl
    · exact Or.inr rfl) (by rw [hdeg v₃ hv3, Finset.card_pair h24])
  have h23 : G.Adj v₂ v₃ := (Finset.mem_filter.mp (hnb3.symm ▸
    Finset.mem_insert_self v₂ {v₄})).2.symm
  have h34_adj : G.Adj v₃ v₄ :=
    (Finset.mem_filter.mp (hnb3.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₄))).2
  have hnb2 : P.filter (G.Adj v₂ ·) = {v₁, v₃} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hv1, h12.symm⟩
    · exact Finset.mem_filter.mpr ⟨hv3, h23⟩)
    (by rw [hdeg v₂ hv2, Finset.card_pair h31.symm])).symm
  have hna24 := hno hnb2 hv4 h41 h34.symm
  exact ⟨v₂, hv2, v₃, hv3, v₄, hv4, h20, h12.ne.symm, h30, h31, h32, h04.ne.symm,
    h41, h24.symm, h34.symm, h12, h23, h34_adj, h04, hna02, hna03, hna13, hna14, hna24⟩

private lemma sdiff_ne {α : Type*} [DecidableEq α] {A S : Finset α} {x y : α}
    (hx : x ∈ A) (hy : y ∈ S \ A) : x ≠ y := fun h ↦ (Finset.mem_sdiff.mp hy).2 (h ▸ hx)

private lemma exists_pos_of_sum_pos {α : Type*} {s : Finset α} {f : α → ℕ}
    (h : 0 < ∑ x ∈ s, f x) : ∃ x ∈ s, 0 < f x := by
  by_contra hnot; push Not at hnot
  have hz : ∑ x ∈ s, f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ Nat.eq_zero_of_le_zero (hnot x hx)
  omega

private lemma decide_adj_of_eq {e : Edges6R} {x y : Fin 6} (h : e.adj x y = true) :
    decide (e.toGraph.Adj x y) = true :=
  decide_eq_true (show e.toGraph.Adj x y from h)

private lemma decide_adj_symm_of_eq {e : Edges6R} {x y : Fin 6} (h : e.adj x y = true) :
    decide (e.toGraph.Adj y x) = true :=
  decide_eq_true (show e.toGraph.Adj y x from (e.adj_symm y x).trans h)

private lemma exists_iso_fig6_of_localRelSetCard_pos {e : Edges6R}
    (hutq : IsUpperTriQuad e.toGraph) (r : Fin 7)
    (hpos : 0 < localRelSetCard r e.toGraph Finset.univ) :
    ∃ idx : Fin 14, Nonempty (fig6Graph idx ≃g e.toGraph) := by
  rw [localRelSetCard_toGraph] at hpos
  fin_cases r
  · dsimp only [relCountE, rel0E] at hpos
    obtain ⟨Q, _, hQ_pos⟩ := exists_pos_of_sum_pos hpos
    split_ifs at hQ_pos with hQB
    · rw [isQuadB_iff] at hQB
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hQ_pos
      rw [Finset.mem_filter, decide_eq_true_eq] at hb
      obtain ⟨hbQ, a, ha, c, hc, hac, u, hu, v, hv, huv, hua, hub, hvb, hvc⟩ := hb
      rw [Finset.mem_filter] at ha hc
      obtain ⟨d, hdQ, hda, hdb, hdc, had, hcd, hnb_bd, hnac⟩ :=
        quad_order_from_adj_pair hQB ha.1 hbQ hc.1 hac ha.2 hc.2
      have hne : Function.Injective ![a, b, c, d, u, v] :=
        inj_vec6 (e.toGraph.ne_of_adj ha.2).symm hac hda.symm
          (sdiff_ne ha.1 hu) (sdiff_ne ha.1 hv)
          (e.toGraph.ne_of_adj hc.2) hdb.symm (sdiff_ne hbQ hu) (sdiff_ne hbQ hv)
          hdc.symm (sdiff_ne hc.1 hu) (sdiff_ne hc.1 hv) (sdiff_ne hdQ hu) (sdiff_ne hdQ hv) huv
      refine check_tpl_of_perm hutq a b c d u v hne ?_
      simp only [decide_adj_symm_of_eq ha.2, decide_eq_false hnac, decide_eq_true had,
        decide_adj_symm_of_eq hua, decide_adj_of_eq hc.2, decide_eq_false hnb_bd,
        decide_adj_symm_of_eq hub, decide_adj_symm_of_eq hvb, decide_eq_true hcd,
        decide_adj_symm_of_eq hvc]
      exact forAllBR_true (forAllBR_true (forAllBR_true (forAllBR_true
        (forAllBR_true checkR0_all _) _) _) _) _
    · omega
  · dsimp only [relCountE, rel1E] at hpos
    obtain ⟨P, _, hP_pos⟩ := exists_pos_of_sum_pos hpos
    split_ifs at hP_pos with hPB
    · rw [isPentB_iff] at hPB
      obtain ⟨ed, hed⟩ := Finset.card_pos.mp hP_pos
      rw [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hed
      obtain ⟨_, _, v₀, hv0, v₁, hv1, _, _, h01, z, hz, hz0, hz1⟩ := hed
      obtain ⟨v₂, hv2, v₃, hv3, v₄, hv4, h20, h21, h30, h31, h32, h40, h41, h42, h43,
        h12, h23, h34, h04, hna02, hna03, hna13, hna14, hna24⟩ :=
        pent_order_from_adj hPB hv0 hv1 h01
      have hne : Function.Injective ![v₀, v₁, v₂, v₃, v₄, z] :=
        inj_vec6 (e.toGraph.ne_of_adj h01) h20.symm h30.symm h40.symm (sdiff_ne hv0 hz)
          h21.symm h31.symm h41.symm (sdiff_ne hv1 hz) h32.symm h42.symm (sdiff_ne hv2 hz)
          h43.symm (sdiff_ne hv3 hz) (sdiff_ne hv4 hz)
      refine check_tpl_of_perm hutq v₀ v₁ v₂ v₃ v₄ z hne ?_
      simp only [decide_adj_of_eq h01, decide_eq_false hna02, decide_eq_false hna03,
        decide_eq_true h04, decide_adj_symm_of_eq hz0, decide_eq_true h12,
        decide_eq_false hna13, decide_eq_false hna14, decide_adj_symm_of_eq hz1,
        decide_eq_true h23, decide_eq_false hna24, decide_eq_true h34]
      exact forAllBR_true (forAllBR_true (forAllBR_true checkR1_all _) _) _
    · omega
  · dsimp only [relCountE, rel2E] at hpos
    obtain ⟨T, _, hT_pos⟩ := exists_pos_of_sum_pos hpos
    split_ifs at hT_pos with hTB
    · rw [isTriB_iff, isTriSub_iff_all_adj] at hTB
      obtain ⟨a, ha, ha_pos⟩ := exists_pos_of_sum_pos hT_pos
      obtain ⟨d, hd⟩ := Finset.card_pos.mp ha_pos
      rw [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨hd_sd, had, b, hb, c, hc, hbc, x, hx, y, hy, hxy, hxb, hxd, hyc, hyd⟩ := hd
      rw [Finset.mem_erase] at hb hc hx hy
      have hne : Function.Injective ![a, b, c, d, x, y] :=
        inj_vec6 hb.1.symm hc.1.symm (sdiff_ne ha hd_sd) (sdiff_ne ha hx.2) (sdiff_ne ha hy.2)
          hbc (sdiff_ne hb.2 hd_sd) (sdiff_ne hb.2 hx.2) (sdiff_ne hb.2 hy.2)
          (sdiff_ne hc.2 hd_sd) (sdiff_ne hc.2 hx.2) (sdiff_ne hc.2 hy.2) hx.1.symm hy.1.symm hxy
      refine check_tpl_of_perm hutq a b c d x y hne ?_
      simp only [decide_eq_true (hTB.2 a ha b hb.2 hb.1.symm),
        decide_eq_true (hTB.2 a ha c hc.2 hc.1.symm), decide_adj_of_eq had,
        decide_eq_true (hTB.2 b hb.2 c hc.2 hbc), decide_adj_symm_of_eq hxb,
        decide_adj_symm_of_eq hyc, decide_adj_symm_of_eq hxd, decide_adj_symm_of_eq hyd]
      exact forAllBR_true (forAllBR_true (forAllBR_true (forAllBR_true (forAllBR_true
        (forAllBR_true (forAllBR_true checkR2_all _) _) _) _) _) _) _
    · omega
  · dsimp only [relCountE, rel3E] at hpos
    obtain ⟨Q, _, hQ_pos⟩ := exists_pos_of_sum_pos hpos
    split_ifs at hQ_pos with hQB
    · rw [isQuadB_iff] at hQB
      obtain ⟨op, hop⟩ := Finset.card_pos.mp hQ_pos
      rw [Finset.mem_filter, decide_eq_true_eq] at hop
      obtain ⟨_, a, ha, b, hb, hab, h1, c, hc, hca, hcb, h2,
        d, hd, hda, hdb, hdc, h3, h4, _, u, hu, v, hv, huv, hua, hub, hvc, hvd⟩ := hop
      obtain ⟨d', hd'Q, hd'a, hd'b, hd'c, had', hcd', hnb_bd', hnac⟩ :=
        quad_order_from_adj_pair hQB ha hb hc hca.symm ((e.adj_symm b a).trans h1) h2
      have hd_eq : d = d' := by
        have hQB' := hQB; rw [isQuadSub_iff_deg_two] at hQB'
        have hrem1 : (Q \ {a, b, c}).card = 1 := by
          rw [Finset.card_sdiff_of_subset (fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption), hQB'.1,
            Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hcb.symm]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrem1
        have h1d : d ∈ Q \ {a, b, c} := Finset.mem_sdiff.mpr ⟨hd, by simp [hda, hdb, hdc]⟩
        have h2d : d' ∈ Q \ {a, b, c} := Finset.mem_sdiff.mpr ⟨hd'Q, by simp [hd'a, hd'b, hd'c]⟩
        rw [hz, Finset.mem_singleton] at h1d h2d; exact h1d.trans h2d.symm
      subst hd_eq
      have hne : Function.Injective ![a, b, c, d, u, v] :=
        inj_vec6 hab hca.symm hda.symm (sdiff_ne ha hu) (sdiff_ne ha hv)
          hcb.symm hdb.symm (sdiff_ne hb hu) (sdiff_ne hb hv)
          hdc.symm (sdiff_ne hc hu) (sdiff_ne hc hv) (sdiff_ne hd hu) (sdiff_ne hd hv) huv
      refine check_tpl_of_perm hutq a b c d u v hne ?_
      simp only [decide_adj_of_eq h1, decide_eq_false hnac, decide_adj_symm_of_eq h4,
        decide_adj_symm_of_eq hua, decide_adj_of_eq h2, decide_eq_false hnb_bd',
        decide_adj_symm_of_eq hub, decide_adj_of_eq h3, decide_adj_symm_of_eq hvc,
        decide_adj_symm_of_eq hvd]
      exact forAllBR_true (forAllBR_true (forAllBR_true (forAllBR_true
        (forAllBR_true checkR3_all _) _) _) _) _
    · omega
  · dsimp only [relCountE, rel4E] at hpos
    obtain ⟨P, hP⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_powersetCard, decide_eq_true_eq] at hP
    obtain ⟨⟨hPsub, _⟩, Q₁, hQ1P, Q₂, hQ2P, _, hc2, x, hx, y, hy, hxy, hadj⟩ := hP
    have hadj' : e.toGraph.Adj x y := hadj
    have hQ1f := Finset.mem_filter.mp (hPsub hQ1P)
    have hQ2f := Finset.mem_filter.mp (hPsub hQ2P)
    rw [isQuadB_iff] at hQ1f hQ2f; rw [Finset.mem_inter] at hx hy
    have hQ12 : Q₁ ∩ Q₂ = {x, y} := (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr hx
      · exact Finset.mem_inter.mpr hy)
      (by rw [hc2, Finset.card_pair hxy])).symm
    obtain ⟨a, ha, b, hb, hax, hay, hbx, hby, hab, hxa, hyb, hab_adj, hna_xb, hna_ya⟩ :=
      quad_order_from_edge hQ1f.2 hx.1 hy.1 hadj'
    obtain ⟨c, hc, d, hd, hcx, hcy, hdx, hdy, hcd, hxc, hyd, hcd_adj, hna_xd, hna_yc⟩ :=
      quad_order_from_edge hQ2f.2 hx.2 hy.2 hadj'
    have hdisj : ∀ p ∈ ({a, b} : Finset (Fin 6)), ∀ q ∈ ({c, d} : Finset (Fin 6)), p ≠ q := by
      rintro p hp q hq rfl
      have hp1 : p ∈ Q₁ := by
        rcases (by simpa using hp : p = a ∨ p = b) with rfl | rfl <;> assumption
      have hp2 : p ∈ Q₂ := by
        rcases (by simpa using hq : p = c ∨ p = d) with rfl | rfl <;> assumption
      have hpin : p ∈ ({x, y} : Finset (Fin 6)) := hQ12 ▸ Finset.mem_inter.mpr ⟨hp1, hp2⟩
      rcases (by simpa using hp : p = a ∨ p = b) with rfl | rfl <;>
        rcases (by simpa using hpin : p = x ∨ p = y) with rfl | rfl <;> contradiction
    have hne : Function.Injective ![x, y, a, b, c, d] :=
      inj_vec6 hxy hax.symm hbx.symm hcx.symm hdx.symm hay.symm hby.symm hcy.symm hdy.symm
        hab (hdisj a (by simp) c (by simp)) (hdisj a (by simp) d (by simp))
        (hdisj b (by simp) c (by simp)) (hdisj b (by simp) d (by simp)) hcd
    refine check_tpl_of_perm hutq x y a b c d hne ?_
    simp only [decide_eq_true hadj', decide_eq_true hxa, decide_eq_false hna_xb,
      decide_eq_true hxc, decide_eq_false hna_xd, decide_eq_false hna_ya,
      decide_eq_true hyb, decide_eq_false hna_yc, decide_eq_true hyd,
      decide_eq_true hab_adj, decide_eq_true hcd_adj]
    exact forAllBR_true (forAllBR_true (forAllBR_true (forAllBR_true checkR4_all _) _) _) _
  · dsimp only [relCountE, rel5E] at hpos
    obtain ⟨P, hP⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_powersetCard, decide_eq_true_eq] at hP
    obtain ⟨⟨hPsub, _⟩, T₁, hT1P, T₂, hT2P, _, hdisj⟩ := hP
    have hT1f := Finset.mem_filter.mp (hPsub hT1P)
    have hT2f := Finset.mem_filter.mp (hPsub hT2P)
    rw [isTriB_iff, isTriSub_iff_all_adj] at hT1f hT2f
    obtain ⟨v₀, v₁, v₂, h01, h02, h12, hT1eq⟩ := Finset.card_eq_three.mp hT1f.2.1
    obtain ⟨v₃, v₄, v₅, h34, h35, h45, hT2eq⟩ := Finset.card_eq_three.mp hT2f.2.1
    have h1 : ∀ i ∈ T₁, ∀ j ∈ T₂, i ≠ j := fun i hi j hj hEq ↦ hdisj i hi (hEq ▸ hj)
    have ⟨hv0, hv1, hv2⟩ : v₀ ∈ T₁ ∧ v₁ ∈ T₁ ∧ v₂ ∈ T₁ := by rw [hT1eq]; simp
    have ⟨hv3, hv4, hv5⟩ : v₃ ∈ T₂ ∧ v₄ ∈ T₂ ∧ v₅ ∈ T₂ := by rw [hT2eq]; simp
    have hne : Function.Injective ![v₀, v₁, v₂, v₃, v₄, v₅] :=
      inj_vec6 h01 h02 (h1 _ hv0 _ hv3) (h1 _ hv0 _ hv4) (h1 _ hv0 _ hv5)
        h12 (h1 _ hv1 _ hv3) (h1 _ hv1 _ hv4) (h1 _ hv1 _ hv5)
        (h1 _ hv2 _ hv3) (h1 _ hv2 _ hv4) (h1 _ hv2 _ hv5) h34 h35 h45
    refine check_tpl_of_perm hutq v₀ v₁ v₂ v₃ v₄ v₅ hne ?_
    simp only [decide_eq_true (hT1f.2.2 v₀ hv0 v₁ hv1 h01),
      decide_eq_true (hT1f.2.2 v₀ hv0 v₂ hv2 h02), decide_eq_true (hT1f.2.2 v₁ hv1 v₂ hv2 h12),
      decide_eq_true (hT2f.2.2 v₃ hv3 v₄ hv4 h34), decide_eq_true (hT2f.2.2 v₃ hv3 v₅ hv5 h35),
      decide_eq_true (hT2f.2.2 v₄ hv4 v₅ hv5 h45)]
    exact forAllBR_true (forAllBR_true (forAllBR_true (forAllBR_true (forAllBR_true (forAllBR_true
      (forAllBR_true (forAllBR_true (forAllBR_true checkR5_all _) _) _) _) _) _) _) _) _
  · dsimp only [relCountE, rel6E] at hpos
    obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Bool.and_eq_true, isQuadB_iff, decide_eq_true_eq] at hQ
    obtain ⟨_, hQsub, u, hu, v, hv, huv, hadj⟩ := hQ
    have hadj' : e.toGraph.Adj u v := hadj
    have hQ' := hQsub; rw [isQuadSub_iff_deg_two] at hQ'
    obtain ⟨v₀, hv0⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    obtain ⟨v₁, v₃, h13, hnb0⟩ := Finset.card_eq_two.mp (hQ'.2 v₀ hv0)
    have hv1f : v₁ ∈ Q ∧ e.toGraph.Adj v₀ v₁ := Finset.mem_filter.mp (hnb0 ▸ by simp)
    have hv3f : v₃ ∈ Q ∧ e.toGraph.Adj v₀ v₃ := Finset.mem_filter.mp (hnb0 ▸ by simp)
    obtain ⟨v₂, hv2, h21, h20, h23, h12, h32, hna_02, hna_13⟩ :=
      quad_order_from_adj_pair hQsub hv1f.1 hv0 hv3f.1 h13 hv1f.2 hv3f.2
    have hne : Function.Injective ![v₀, v₁, v₂, v₃, u, v] :=
      inj_vec6 hv1f.2.ne h20.symm hv3f.2.ne (sdiff_ne hv0 hu) (sdiff_ne hv0 hv)
        h21.symm h13 (sdiff_ne hv1f.1 hu) (sdiff_ne hv1f.1 hv)
        h23 (sdiff_ne hv2 hu) (sdiff_ne hv2 hv) (sdiff_ne hv3f.1 hu) (sdiff_ne hv3f.1 hv) huv
    refine check_tpl_of_perm hutq v₀ v₁ v₂ v₃ u v hne ?_
    simp only [decide_eq_true hv1f.2, decide_eq_false hna_02, decide_eq_true hv3f.2,
      decide_eq_true h12, decide_eq_false hna_13, decide_eq_true h32.symm,
      decide_eq_true hadj']
    exact forAllBR_true (forAllBR_true (forAllBR_true (forAllBR_true (forAllBR_true
      (forAllBR_true (forAllBR_true (forAllBR_true checkR6_all _) _) _) _) _) _) _) _

/-- For any six-vertex graph `H` satisfying `IsUpperTriQuad H`, `localRelSetCard r H Finset.univ`
equals the linear combination of `localRelExpCoeff r idx` over `fig6Graph idx` isomorphisms. -/
theorem IsUpperTriQuad.localRelSetCard_eq_sum_fig6 (H : SimpleGraph (Fin 6))
    [inst : DecidableRel H.Adj]
    [DecidablePred fun idx : Fin 14 ↦ Nonempty (fig6Graph idx ≃g H)]
    (hH : IsUpperTriQuad H) (r : Fin 7) :
    localRelSetCard r H Finset.univ =
      ∑ idx : Fin 14,
        if Nonempty (fig6Graph idx ≃g H) then localRelExpCoeff r idx else 0 := by
  classical
  by_cases hex : ∃ idx₀ : Fin 14, Nonempty (fig6Graph idx₀ ≃g H)
  · obtain ⟨idx₀, ⟨φ⟩⟩ := hex
    rw [(Iso.localRelSetCard_eq φ r).symm, localRelSetCard_fig6Graph, Finset.sum_eq_single idx₀]
    · simp [Nonempty.intro φ]
    · intro idx _ hne
      exact ite_eq_right_iff.mpr fun ⟨ψ⟩ ↦
        False.elim ((fig6Graph_not_iso hne).false (ψ.trans φ.symm))
    · intro hmem; exact absurd (Finset.mem_univ idx₀) hmem
  · have hzero : localRelSetCard r H Finset.univ = 0 := by
      by_contra hpos
      have hpos' : 0 < localRelSetCard r H Finset.univ := Nat.pos_of_ne_zero hpos
      have hGe : (Edges6R.ofGraph H).toGraph = H := Edges6R.toGraph_ofGraph H
      generalize Edges6R.ofGraph H = e at hGe; subst hGe
      have hinst : inst = instDecidableRelEdges6RAdj e := Subsingleton.elim _ _; subst hinst
      obtain ⟨idx, hiso⟩ := exists_iso_fig6_of_localRelSetCard_pos hH r hpos'
      exact hex ⟨idx, hiso⟩
    rw [hzero]
    exact (Finset.sum_eq_zero fun idx _ ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (hex ⟨idx, h⟩)).symm

end MotifVerification

end Papers.arxiv_2409_10620
