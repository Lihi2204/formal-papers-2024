module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.MaximalUnion

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Light Component Classification, `P₂`/`P₃` Surgeries, and `maximalUnion` Alignment

Light connected component classification (`4 * e(c) < 3 * |c|`), finite-family component truncation,
bounded-edit local-optimality surgeries inside joins `K_k + Y`, and alignment to `maximalUnion
(pathGraph ν)` supporting Byrne, Desai, and Tait (`arXiv:2401.07266`, `main2.tex`, Sections 2.1 and
2.4).

## Main declarations

- `Papers.«arxiv-2401.07266».nonempty_iso_pathGraph_of_light_component`,
  `Papers.«arxiv-2401.07266».nonempty_iso_pathGraph_of_light_connectedComponent`,
  `Papers.«arxiv-2401.07266».card_filter_connectedComponentMk_mem`
- `Papers.«arxiv-2401.07266».familyFree_join_sigmaGraph_iff_forall`,
  `Papers.«arxiv-2401.07266».familyFree_join_maximalUnion_of_sigmaGraph`,
  `Papers.«arxiv-2401.07266».ncard_components_iso_le_familyMaxOrder`
- `Papers.«arxiv-2401.07266».card_isolated_le_one_of_add_edge`,
  `Papers.«arxiv-2401.07266».ncard_lt_three_verts_le_five_of_local_opt`,
  `Papers.«arxiv-2401.07266».exists_iso_edgeEditDist_maximalUnion_le`

## Source correspondence

Corresponds to `main2.tex` (`\label{matching argument 1}`, Section
2.1, lines 228–235, and Section 2.4, lines 487–492).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph

/-! ### 1. Light Connected Components and Finite-Family Truncation -/

/-- Every finite connected simple graph `H` satisfying `4 * e(H) < 3 * |V(H)|` has order `1`, `2`,
or `3`, satisfies `e(H) + 1 = |V(H)|`, and is isomorphic to `pathGraph |V(H)|`. -/
theorem nonempty_iso_pathGraph_of_light_component {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hconn : H.Connected)
    (hlight : 4 * H.edgeFinset.card < 3 * Fintype.card W) :
    1 ≤ Fintype.card W ∧ Fintype.card W ≤ 3 ∧ H.edgeFinset.card + 1 = Fintype.card W ∧
      Nonempty (H ≃g pathGraph (Fintype.card W)) := by
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hconn.nonempty
  have hve : Fintype.card W ≤ H.edgeFinset.card + 1 := by
    simpa [Nat.card_eq_fintype_card, ← H.edgeFinset_card] using
      hconn.card_vert_le_card_edgeSet_add_one
  have htree : H.IsTree := isTree_iff_connected_and_card.mpr ⟨hconn, by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← H.edgeFinset_card]; omega⟩
  exact ⟨hpos, by omega, by omega, htree.nonempty_iso_pathGraph_of_degree_le_two fun x ↦ by
    have := H.degree_lt_card_verts x; omega⟩

private lemma connectedComponent_card_pos {U : Type*} [Finite U] {Y : SimpleGraph U}
    (c : Y.ConnectedComponent) : 1 ≤ Nat.card c := by
  have := c.nonempty_supp.to_subtype; exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'

/-- Component-level version of `nonempty_iso_pathGraph_of_light_component`. -/
theorem nonempty_iso_pathGraph_of_light_connectedComponent {U : Type*} [Finite U]
    {Y : SimpleGraph U} (c : Y.ConnectedComponent)
    (hlight : 4 * c.toSimpleGraph.edgeSet.ncard < 3 * Nat.card c) :
    Nat.card c ∈ ({1, 2, 3} : Set ℕ) ∧ c.toSimpleGraph.edgeSet.ncard + 1 = Nat.card c ∧
      Nonempty (c.toSimpleGraph ≃g pathGraph (Nat.card c)) := by
  classical
  have := Fintype.ofFinite c
  rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hlight ⊢
  obtain ⟨_, _, heq, hiso⟩ := nonempty_iso_pathGraph_of_light_component c.connected_toSimpleGraph
    hlight
  exact ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega, heq, hiso⟩

/-- Vertex count of the union of a finset `S` of connected components of `Y`. -/
theorem card_filter_connectedComponentMk_mem {U : Type*} [Fintype U] {Y : SimpleGraph U}
    [DecidableEq Y.ConnectedComponent] (S : Finset Y.ConnectedComponent) :
    (Finset.univ.filter fun u : U ↦ Y.connectedComponentMk u ∈ S).card = ∑ c ∈ S, Nat.card c := by
  classical
  rw [show (Finset.univ.filter fun u : U ↦ Y.connectedComponentMk u ∈ S) =
      S.biUnion (fun c ↦ Finset.univ.filter fun u : U ↦ Y.connectedComponentMk u = c) by ext; simp,
    Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr
      fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have := Fintype.ofFinite c; rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (Finset.univ.filter fun u : U ↦ Y.connectedComponentMk u = c)
    fun u ↦ by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ u)]
      exact (ConnectedComponent.mem_supp_iff c u).symm).symm

private lemma join_isContained_right {U V : Type*} (k : ℕ) {G : SimpleGraph U} {H : SimpleGraph V}
    (h : G ⊑ H) : (⊤ : SimpleGraph (Fin k)).join G ⊑ (⊤ : SimpleGraph (Fin k)).join H := by
  obtain ⟨c⟩ := h
  refine ⟨⟨⟨Sum.map id c, fun {x y} hxy ↦ ?_⟩, Function.injective_id.sumMap c.injective⟩⟩
  rcases x with a | b <;> rcases y with a' | b'
  exacts [hxy, join_adj_inl_inr _ _, join_adj_inr_inl _ _,
    join_adj_inr.mpr (c.toHom.map_adj (join_adj_inr.mp hxy))]

/-- For any finite forbidden family `ℱ` (`M = familyMaxOrder ℱ hfin`) and pattern graph `P`,
`K_k + ((M + 1) · P)` is `ℱ`-free if and only if `K_k + (t · P)` is `ℱ`-free for every `t : ℕ`. -/
theorem familyFree_join_sigmaGraph_iff_forall {k ν : ℕ} {P : SimpleGraph (Fin ν)}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hfin : ℱ.Finite) :
    FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join
      (sigmaGraph fun _ : Fin (familyMaxOrder ℱ hfin + 1) ↦ P)) ↔
      ∀ t : ℕ, FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join (sigmaGraph fun _ : Fin t ↦ P)) := by
  refine ⟨fun hM t ↦ ?_, fun hall ↦ hall _⟩
  classical
  rw [familyFree_iff]; intro F hF ⟨f⟩
  have hFM : F.1 ≤ familyMaxOrder ℱ hfin := fst_le_familyMaxOrder hfin hF
  let fib : Fin F.1 → Finset (Fin t) := fun w ↦ match f w with | .inl _ => ∅ | .inr ⟨b, _⟩ => {b}
  let used : Finset (Fin t) := Finset.univ.biUnion fib
  have hused_le : used.card ≤ familyMaxOrder ℱ hfin + 1 := by
    have h1 : used.card ≤ ∑ w : Fin F.1, (fib w).card := Finset.card_biUnion_le
    have h2 : ∑ w : Fin F.1, (fib w).card ≤ ∑ _w : Fin F.1, 1 :=
      Finset.sum_le_sum fun w _ ↦ by dsimp [fib]; cases f w <;> simp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    omega
  let embB : used ↪ Fin (familyMaxOrder ℱ hfin + 1) :=
    used.equivFin.toEmbedding.trans (Fin.castLEEmb hused_le)
  let bOf : Fin t → Fin (familyMaxOrder ℱ hfin + 1) := fun b ↦
    if hb : b ∈ used then embB ⟨b, hb⟩ else 0
  have hbOf_mem : ∀ (w : Fin F.1) (b : Fin t) (c : Fin ν), f w = .inr ⟨b, c⟩ →
      ∃ hb : b ∈ used, bOf b = embB ⟨b, hb⟩ := fun w b _ hfw ↦
    have hb : b ∈ used := Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, by simp [fib, hfw]⟩
    ⟨hb, by simp [bOf, hb]⟩
  let gfun : Fin F.1 → Fin k ⊕ (Σ _ : Fin (familyMaxOrder ℱ hfin + 1), Fin ν) := fun w ↦
    match f w with | .inl a => .inl a | .inr ⟨b, c⟩ => .inr ⟨bOf b, c⟩
  refine hM F hF ⟨⟨⟨gfun, fun {w₁ w₂} h12 ↦ ?_⟩, fun w₁ w₂ hgw ↦ ?_⟩⟩
  · have hadj := f.toHom.map_adj h12; simp only [Copy.toHom_apply] at hadj; dsimp only [gfun]
    cases hf1 : f w₁ <;> cases hf2 : f w₂
    · rw [hf1, hf2] at hadj; exact hadj
    · exact join_adj_inl_inr _ _
    · exact join_adj_inr_inl _ _
    · rename_i p₁ p₂; rcases p₁ with ⟨b₁, c₁⟩; rcases p₂ with ⟨b₂, c₂⟩
      rw [hf1, hf2, join_adj_inr, sigmaGraph_adj_mk] at hadj; obtain ⟨rfl, hadj'⟩ := hadj
      exact join_adj_inr.mpr ((sigmaGraph_adj_mk_mk (fun _ ↦ P) c₁ c₂).mpr hadj')
  · change gfun w₁ = gfun w₂ at hgw; dsimp only [gfun] at hgw
    cases hf1 : f w₁ <;> cases hf2 : f w₂ <;> rw [hf1, hf2] at hgw
    · exact f.injective (hf1.trans (congrArg Sum.inl (Sum.inl.inj hgw)) |>.trans hf2.symm)
    · nomatch hgw
    · nomatch hgw
    · rename_i p₁ p₂; rcases p₁ with ⟨b₁, c₁⟩; rcases p₂ with ⟨b₂, c₂⟩
      rw [Sum.inr.injEq, Sigma.mk.inj_iff] at hgw
      obtain ⟨hb₁, he1⟩ := hbOf_mem w₁ b₁ c₁ hf1; obtain ⟨hb₂, he2⟩ := hbOf_mem w₂ b₂ c₂ hf2
      rw [he1, he2] at hgw; obtain rfl : b₁ = b₂ := congrArg Subtype.val (embB.injective hgw.1)
      obtain rfl : c₁ = c₂ := eq_of_heq hgw.2; exact f.injective (hf1.trans hf2.symm)

/-- If `K_k + ((M + 1) · P)` is `ℱ`-free (`1 ≤ ν`), then `K_k + maximalUnion P m` is `ℱ`-free for
every `m : ℕ`. -/
theorem familyFree_join_maximalUnion_of_sigmaGraph {k ν : ℕ} (hν : 1 ≤ ν)
    {P : SimpleGraph (Fin ν)} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hfin : ℱ.Finite)
    (hM : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join
      (sigmaGraph fun _ : Fin (familyMaxOrder ℱ hfin + 1) ↦ P))) (m : ℕ) :
    FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join (maximalUnion P m)) := by
  have hall := (familyFree_join_sigmaGraph_iff_forall hfin).mp hM (m / ν + m % ν)
  have hsum : (sigmaGraph fun _ : Fin (m / ν) ↦ P) ⊕g (⊥ : SimpleGraph (Fin (m % ν))) ⊑
      sigmaGraph (fun _ : Fin (m / ν + m % ν) ↦ P) :=
    ⟨⟨⟨fun | .inl ⟨b, c⟩ => ⟨Fin.castAdd (m % ν) b, c⟩
           | .inr s => ⟨Fin.natAdd (m / ν) s, ⟨0, hν⟩⟩,
      fun {x y} hxy ↦ by
        rcases x with ⟨b₁, c₁⟩ | s₁ <;> rcases y with ⟨b₂, c₂⟩ | s₂ <;>
          [(rw [sum_adj_inl, sigmaGraph_adj_mk] at hxy; obtain ⟨rfl, hadj⟩ := hxy;
            exact (sigmaGraph_adj_mk_mk (fun _ ↦ P) c₁ c₂).mpr hadj);
           nomatch hxy; nomatch hxy; nomatch hxy]⟩,
      fun x y heq ↦ by
        rcases x with ⟨b₁, c₁⟩ | s₁ <;> rcases y with ⟨b₂, c₂⟩ | s₂
        · obtain rfl : b₁ = b₂ := (Fin.castAdd_injective _ _) (congrArg Sigma.fst heq)
          obtain rfl : c₁ = c₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2; rfl
        · have hv : (Fin.castAdd (m % ν) b₁).val = (Fin.natAdd (m / ν) s₂).val :=
            congrArg (fun z ↦ z.1.val) heq
          rw [Fin.val_castAdd, Fin.val_natAdd] at hv; have := b₁.isLt; omega
        · have hv : (Fin.natAdd (m / ν) s₁).val = (Fin.castAdd (m % ν) b₂).val :=
            congrArg (fun z ↦ z.1.val) heq
          rw [Fin.val_castAdd, Fin.val_natAdd] at hv; have := b₂.isLt; omega
        · exact congrArg Sum.inr ((Fin.natAdd_injective _ _) (congrArg Sigma.fst heq))⟩⟩
  exact hall.of_isContained (join_isContained_right k
    (IsContained.trans ⟨(maximalUnionIsoSumSigma hν P m).toCopy⟩ hsum))

private lemma exists_disjoint_copies_of_ncard_components {U W : Type*} [Finite U]
    {Y : SimpleGraph U} {P : SimpleGraph W} {q : ℕ}
    (hq : q ≤ { c : Y.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g P) }.ncard) :
    ∃ copies : Fin q → P.Copy Y,
      Pairwise fun i j ↦ Disjoint (Set.range (copies i)) (Set.range (copies j)) := by
  classical
  have := Fintype.ofFinite U
  let Cgood := Finset.univ.filter fun c : Y.ConnectedComponent ↦ Nonempty (c.toSimpleGraph ≃g P)
  have hcard : q ≤ Cgood.card := by
    rwa [← Set.ncard_coe_finset Cgood, show (Cgood : Set Y.ConnectedComponent) =
      { c : Y.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g P) } by ext; simp [Cgood]]
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  let eqS : Fin q ≃ S := (S.equivFinOfCardEq hS_card).symm
  let isoS : ∀ i : Fin q, P ≃g (eqS i).1.toSimpleGraph :=
    fun i ↦ (Classical.choice (Finset.mem_filter.mp (hS_sub (eqS i).2)).2).symm
  refine ⟨fun i ↦ ⟨⟨fun w ↦ (isoS i w).1, fun {_ _} hadj ↦ (isoS i).toHom.map_adj hadj⟩,
      fun _ _ heq ↦ (isoS i).injective (Subtype.ext heq)⟩, fun i j hij ↦ Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩; change (isoS j w₂).1 = (isoS i w₁).1 at hw₂
  have hc₁ := (ConnectedComponent.mem_supp_iff _ _).mp (isoS i w₁).2
  have hc₂ := (ConnectedComponent.mem_supp_iff _ _).mp (isoS j w₂).2
  exact hij (eqS.injective (Subtype.ext (by rw [← hc₁, ← hc₂, hw₂])))

/-- If `K_k + ((M + 1) · P)` is not `ℱ`-free, then any `Y` with `K_k + Y` `ℱ`-free has at most `M`
connected components isomorphic to `P`. -/
theorem ncard_components_iso_le_familyMaxOrder {U : Type*} [Finite U] {k ν : ℕ}
    {P : SimpleGraph (Fin ν)} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hfin : ℱ.Finite)
    {Y : SimpleGraph U} (hfree : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y))
    (hnot : ¬ FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join
      (sigmaGraph fun _ : Fin (familyMaxOrder ℱ hfin + 1) ↦ P))) :
    { c : Y.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g P) }.ncard ≤
      familyMaxOrder ℱ hfin := by
  by_contra! hgt; obtain ⟨copies, hdisj⟩ :=
    exists_disjoint_copies_of_ncard_components (Nat.succ_le_of_lt hgt)
  refine hnot (hfree.of_isContained (join_isContained_right k
    ⟨⟨⟨fun ⟨i, w⟩ ↦ copies i w, fun {x y} hxy ↦ by
        rcases x with ⟨i, w₁⟩; rcases y with ⟨_, w₂⟩
        obtain ⟨rfl, hadj⟩ := (sigmaGraph_adj_mk (fun _ ↦ P) w₁ w₂).mp hxy
        exact (copies i).toHom.map_adj hadj⟩,
      fun ⟨i, w₁⟩ ⟨j, w₂⟩ heq ↦ by
        by_cases hij : i = j
        · subst hij; exact congrArg (Sigma.mk i) ((copies i).injective heq)
        · exact (Set.disjoint_left.mp (hdisj hij) ⟨w₁, rfl⟩ ⟨w₂, heq.symm⟩).elim⟩⟩))

/-! ### 2. `P₂` Isolated-Vertex Saturation and `P₃` `≤ 3`-Edit Local-Optimality Surgeries -/

private lemma induce_two_isContained_pathGraph_two {U : Type*} (H : SimpleGraph U) {a b : U}
    (hab : a ≠ b) : H.induce ({a, b} : Set U) ⊑ pathGraph 2 := by
  classical
  let f : ({a, b} : Set U) → Fin 2 := fun x ↦ if x.1 = a then 0 else 1
  have hf_a : ∀ h : a ∈ ({a, b} : Set U), f ⟨a, h⟩ = 0 := fun _ ↦ by simp [f]
  have hf_b : ∀ h : b ∈ ({a, b} : Set U), f ⟨b, h⟩ = 1 := fun _ ↦ by simp [f, hab.symm]
  let g : Fin 2 → U | 0 => a | 1 => b
  have hgf : ∀ x : ({a, b} : Set U), g (f x) = x.1 := by
    rintro ⟨z, rfl | rfl⟩; exacts [by rw [hf_a (.inl rfl)], by rw [hf_b (.inr rfl)]]
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, fun x y heq ↦ Subtype.ext (by
      change f x = f y at heq; rw [← hgf x, ← hgf y, heq])⟩⟩
  have hne : x.1 ≠ y.1 := H.ne_of_adj hxy
  rcases x with ⟨x, rfl | rfl⟩ <;> rcases y with ⟨y, rfl | rfl⟩ <;> [exact (hne rfl).elim;
    (rw [hf_a (.inl rfl), hf_b (.inr rfl)]; decide);
    (rw [hf_b (.inr rfl), hf_a (.inl rfl)]; decide); exact (hne rfl).elim]

private lemma induce_three_isContained_pathGraph_three {U : Type*} (H : SimpleGraph U) {a b d : U}
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) (hnad : ¬ H.Adj a d) :
    H.induce ({a, b, d} : Set U) ⊑ pathGraph 3 := by
  classical
  let S : Set U := {a, b, d}; let g : Fin 3 → U | 0 => a | 1 => b | 2 => d
  let f : S → Fin 3 := fun x ↦ if x.1 = a then 0 else if x.1 = b then 1 else 2
  have hf_a : ∀ h : a ∈ S, f ⟨a, h⟩ = 0 := fun _ ↦ by simp [f]
  have hf_b : ∀ h : b ∈ S, f ⟨b, h⟩ = 1 := fun _ ↦ by simp [f, hab.symm]
  have hf_d : ∀ h : d ∈ S, f ⟨d, h⟩ = 2 := fun _ ↦ by simp [f, had.symm, hbd.symm]
  have hgf : ∀ x : S, g (f x) = x.1 := by
    rintro ⟨z, rfl | rfl | rfl⟩
    exacts [by rw [hf_a (.inl rfl)], by rw [hf_b (.inr (.inl rfl))], by rw [hf_d (.inr (.inr rfl))]]
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, fun x y heq ↦ Subtype.ext (by
      change f x = f y at heq; rw [← hgf x, ← hgf y, heq])⟩⟩
  have hne : x.1 ≠ y.1 := H.ne_of_adj hxy
  rcases x with ⟨x, rfl | rfl | rfl⟩ <;> rcases y with ⟨y, rfl | rfl | rfl⟩ <;>
    [exact (hne rfl).elim; (rw [hf_a (.inl rfl), hf_b (.inr (.inl rfl))]; decide);
     exact (hnad hxy).elim; (rw [hf_b (.inr (.inl rfl)), hf_a (.inl rfl)]; decide);
     exact (hne rfl).elim; (rw [hf_b (.inr (.inl rfl)), hf_d (.inr (.inr rfl))]; decide);
     exact (hnad hxy.symm).elim; (rw [hf_d (.inr (.inr rfl)), hf_b (.inr (.inl rfl))]; decide);
     exact (hne rfl).elim]

private lemma induce_six_isContained_two_pathGraph_three {U : Type*} (H : SimpleGraph U)
    {a₁ a₂ b₁ b₂ d₁ d₂ : U} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (hd : d₁ ≠ d₂)
    (hdisj_ab : Disjoint ({a₁, a₂} : Set U) {b₁, b₂})
    (hdisj_bd : Disjoint ({b₁, b₂} : Set U) {d₁, d₂})
    (hdisj_ad : Disjoint ({a₁, a₂} : Set U) {d₁, d₂})
    (hedges : ∀ u v : U, H.Adj u v → u ∈ ({a₁, a₂, b₁, b₂, d₁, d₂} : Set U) →
      v ∈ ({a₁, a₂, b₁, b₂, d₁, d₂} : Set U) →
        (u = a₁ ∧ v = a₂) ∨ (u = a₂ ∧ v = a₁) ∨ (u = a₂ ∧ v = b₁) ∨ (u = b₁ ∧ v = a₂) ∨
        (u = b₂ ∧ v = d₁) ∨ (u = d₁ ∧ v = b₂) ∨ (u = d₁ ∧ v = d₂) ∨ (u = d₂ ∧ v = d₁)) :
    H.induce ({a₁, a₂, b₁, b₂, d₁, d₂} : Set U) ⊑ pathGraph 3 ⊕g pathGraph 3 := by
  classical
  let S : Set U := {a₁, a₂, b₁, b₂, d₁, d₂}
  have hne_ab : ∀ x ∈ ({a₁, a₂} : Set U), ∀ y ∈ ({b₁, b₂} : Set U), x ≠ y :=
    fun x hx y hy h ↦ Set.disjoint_left.mp hdisj_ab hx (h ▸ hy)
  have hne_bd : ∀ x ∈ ({b₁, b₂} : Set U), ∀ y ∈ ({d₁, d₂} : Set U), x ≠ y :=
    fun x hx y hy h ↦ Set.disjoint_left.mp hdisj_bd hx (h ▸ hy)
  have hne_ad : ∀ x ∈ ({a₁, a₂} : Set U), ∀ y ∈ ({d₁, d₂} : Set U), x ≠ y :=
    fun x hx y hy h ↦ Set.disjoint_left.mp hdisj_ad hx (h ▸ hy)
  let f : S → Fin 3 ⊕ Fin 3 := fun x ↦
    if x.1 = a₁ then .inl 0 else if x.1 = a₂ then .inl 1 else if x.1 = b₁ then .inl 2
    else if x.1 = b₂ then .inr 0 else if x.1 = d₁ then .inr 1 else .inr 2
  have hf_a₁ : ∀ h : a₁ ∈ S, f ⟨a₁, h⟩ = .inl 0 := fun _ ↦ by simp [f]
  have hf_a₂ : ∀ h : a₂ ∈ S, f ⟨a₂, h⟩ = .inl 1 := fun _ ↦ by simp [f, ha.symm]
  have hf_b₁ : ∀ h : b₁ ∈ S, f ⟨b₁, h⟩ = .inl 2 := fun _ ↦ by
    simp [f, (hne_ab a₁ (.inl rfl) b₁ (.inl rfl)).symm, (hne_ab a₂ (.inr rfl) b₁ (.inl rfl)).symm]
  have hf_b₂ : ∀ h : b₂ ∈ S, f ⟨b₂, h⟩ = .inr 0 := fun _ ↦ by
    simp [f, (hne_ab a₁ (.inl rfl) b₂ (.inr rfl)).symm,
      (hne_ab a₂ (.inr rfl) b₂ (.inr rfl)).symm, hb.symm]
  have hf_d₁ : ∀ h : d₁ ∈ S, f ⟨d₁, h⟩ = .inr 1 := fun _ ↦ by
    simp [f, (hne_ad a₁ (.inl rfl) d₁ (.inl rfl)).symm, (hne_ad a₂ (.inr rfl) d₁ (.inl rfl)).symm,
      (hne_bd b₁ (.inl rfl) d₁ (.inl rfl)).symm, (hne_bd b₂ (.inr rfl) d₁ (.inl rfl)).symm]
  have hf_d₂ : ∀ h : d₂ ∈ S, f ⟨d₂, h⟩ = .inr 2 := fun _ ↦ by
    simp [f, (hne_ad a₁ (.inl rfl) d₂ (.inr rfl)).symm, (hne_ad a₂ (.inr rfl) d₂ (.inr rfl)).symm,
      (hne_bd b₁ (.inl rfl) d₂ (.inr rfl)).symm, (hne_bd b₂ (.inr rfl) d₂ (.inr rfl)).symm, hd.symm]
  let g : Fin 3 ⊕ Fin 3 → U
    | .inl 0 => a₁ | .inl 1 => a₂ | .inl 2 => b₁ | .inr 0 => b₂ | .inr 1 => d₁ | .inr 2 => d₂
  have hgf : ∀ x : S, g (f x) = x.1 := by
    rintro ⟨z, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;> [rw [hf_a₁ (by simp [S])];
      rw [hf_a₂ (by simp [S])]; rw [hf_b₁ (by simp [S])]; rw [hf_b₂ (by simp [S])];
      rw [hf_d₁ (by simp [S])]; rw [hf_d₂ (by simp [S])]]
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, fun x y heq ↦ Subtype.ext (by
      change f x = f y at heq; rw [← hgf x, ← hgf y, heq])⟩⟩
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  rcases hedges x y hxy hx hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    [(rw [hf_a₁ hx, hf_a₂ hy, sum_adj_inl]; decide); (rw [hf_a₂ hx, hf_a₁ hy, sum_adj_inl]; decide);
     (rw [hf_a₂ hx, hf_b₁ hy, sum_adj_inl]; decide); (rw [hf_b₁ hx, hf_a₂ hy, sum_adj_inl]; decide);
     (rw [hf_b₂ hx, hf_d₁ hy, sum_adj_inr]; decide); (rw [hf_d₁ hx, hf_b₂ hy, sum_adj_inr]; decide);
     (rw [hf_d₁ hx, hf_d₂ hy, sum_adj_inr]; decide); (rw [hf_d₂ hx, hf_d₁ hy, sum_adj_inr]; decide)]

/-- **Isolated-vertex saturation lemma (`P₂` case)**: if `K_k + Y` is `ℱ`-free, adjoining any single
non-edge inside `Y` destroys `ℱ`-freeness of `K_k + Y`, and `Y` has strictly more than
`familyMaxOrder ℱ hfin` connected components isomorphic to `pathGraph 2`, then `Y` has at most `1`
isolated vertex. -/
theorem card_isolated_le_one_of_add_edge {U : Type*} [Fintype U] {k : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hfin : ℱ.Finite) {Y : SimpleGraph U}
    [DecidableRel Y.Adj] (hfree : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y))
    (hp2 : familyMaxOrder ℱ hfin <
      { c : Y.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g pathGraph 2) }.ncard)
    (hadd : ∀ u v : U, u ≠ v → ¬ Y.Adj u v →
      ¬ FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join (Y ⊔ SimpleGraph.edge u v))) :
    (Finset.univ.filter fun u : U ↦ Y.degree u = 0).card ≤ 1 := by
  classical
  by_contra! hgt; obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp hgt
  have hno : ∀ {u : U}, u ∈ Finset.univ.filter (fun x : U ↦ Y.degree x = 0) → ∀ v, ¬ Y.Adj u v :=
    fun {u} hu v hv ↦ by
      have hd := (Finset.mem_filter.mp hu).2
      have hpos := Finset.card_pos.mpr ⟨v, (mem_neighborFinset Y u v).mpr hv⟩
      rw [card_neighborFinset_eq_degree] at hpos; omega
  obtain ⟨copies, hdisj⟩ := exists_disjoint_copies_of_ncard_components (Nat.succ_le_of_lt hp2)
  have hnot := hadd u₁ u₂ hne12 (hno hu₁ u₂)
  rw [familyFree_iff] at hnot; push Not at hnot; obtain ⟨F₀, hF₀, ⟨f⟩⟩ := hnot
  refine hfree F₀ hF₀ (isContained_join_of_replace_copies f (fun u hu v hv hadj ↦ ?_)
    (fun u hu v hv hadj ↦ ?_) (by simpa using Nat.lt_succ_of_le (fst_le_familyMaxOrder hfin hF₀))
    copies hdisj (induce_two_isContained_pathGraph_two (Y ⊔ SimpleGraph.edge u₁ u₂) hne12))
  · rcases hadj with hy | he
    · rcases hu with rfl | rfl <;> [exact hno hu₁ v hy; exact hno hu₂ v hy]
    · rw [edge_adj] at he; rcases he.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hv
  · rcases hadj with hy | he
    · exact hy
    · rw [edge_adj] at he; rcases he.1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [simp at hu; simp at hv]

private lemma mem_supp_of_adj {U : Type*} {Y : SimpleGraph U} {c : Y.ConnectedComponent}
    {u v : U} (hu : u ∈ c.supp) (huv : Y.Adj u v) : v ∈ c.supp := by
  rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff c u).mp hu]
  exact ConnectedComponent.eq.mpr huv.symm.reachable

private lemma exists_isolated_of_card_eq_one {U : Type*} [Finite U] {Y : SimpleGraph U}
    {c : Y.ConnectedComponent} (hc : Nat.card c = 1) :
    ∃ a : U, c.supp = {a} ∧ ∀ v : U, ¬ Y.Adj a v := by
  obtain ⟨a, ha⟩ := c.nonempty_supp
  have hsupp : c.supp = {a} := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ ha⟩; have := Fintype.ofFinite c
    have hsub := Fintype.card_le_one_iff_subsingleton.mp (Nat.card_eq_fintype_card.symm.trans hc).le
    exact congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨a, ha⟩)
  exact ⟨a, hsupp, fun v hadj ↦ Y.loopless.irrefl a
    ((Set.mem_singleton_iff.mp (hsupp ▸ mem_supp_of_adj ha hadj)) ▸ hadj)⟩

private lemma exists_edge_of_card_eq_two {U : Type*} [Finite U] {Y : SimpleGraph U}
    {c : Y.ConnectedComponent} (hc : Nat.card c = 2) :
    ∃ a b : U, a ≠ b ∧ c.supp = {a, b} ∧ Y.Adj a b ∧
      ∀ u ∈ c.supp, ∀ v ∉ c.supp, ¬ Y.Adj u v := by
  classical
  have := Fintype.ofFinite c
  have hcard : Fintype.card c = 2 := Nat.card_eq_fintype_card.symm.trans hc
  obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ : Finset c).card by rw [Finset.card_univ, hcard]; decide)
  have hsupp : c.supp = {x.1, y.1} := by
    ext u; refine ⟨fun hu ↦ ?_, fun hu ↦ by rcases hu with rfl | rfl; exacts [x.2, y.2]⟩
    have huniv : ({x, y} : Finset c) = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by rw [Finset.card_univ, hcard, Finset.card_pair hxy])
    rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ (⟨u, hu⟩ : c)) with h1 | h2
    exacts [Or.inl (congrArg Subtype.val h1),
      Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h2))]
  obtain ⟨w⟩ := c.connected_toSimpleGraph x y
  have hadj : Y.Adj x.1 y.1 := by
    cases w with
    | nil => exact (hxy rfl).elim
    | @cons _ z _ hadj' _ =>
      rcases (hsupp ▸ z.2 : z.1 ∈ ({x.1, y.1} : Set U)) with hzx | hzy
      exacts [(c.toSimpleGraph.loopless.irrefl x (Subtype.ext hzx ▸ hadj')).elim, hzy ▸ hadj']
  exact ⟨x.1, y.1, fun h ↦ hxy (Subtype.ext h), hsupp, hadj,
    fun _ hu _ hv huv ↦ hv (mem_supp_of_adj hu huv)⟩

private lemma pair_copies_sum {U W : Type*} {Y : SimpleGraph U} {P : SimpleGraph W} {q : ℕ}
    (copies : Fin (2 * q) → P.Copy Y)
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (copies i)) (Set.range (copies j))) :
    ∃ pairs : Fin q → (P ⊕g P).Copy Y,
      Pairwise fun i j ↦ Disjoint (Set.range (pairs i)) (Set.range (pairs j)) := by
  let iL : Fin q → Fin (2 * q) := fun i ↦ ⟨2 * i.val, by omega⟩
  let iR : Fin q → Fin (2 * q) := fun i ↦ ⟨2 * i.val + 1, by omega⟩
  have hLR_ne : ∀ i : Fin q, iL i ≠ iR i := fun i h ↦ by
    have hv := congrArg Fin.val h; dsimp only [iL, iR] at hv; omega
  let pairs : Fin q → (P ⊕g P).Copy Y := fun i ↦
    ⟨⟨Sum.elim (copies (iL i)) (copies (iR i)), fun {x y} hxy ↦ by
        rcases x with a | b <;> rcases y with a' | b' <;>
          [exact (copies (iL i)).toHom.map_adj (sum_adj_inl.mp hxy); nomatch hxy; nomatch hxy;
           exact (copies (iR i)).toHom.map_adj (sum_adj_inr.mp hxy)]⟩,
      fun x y heq ↦ by
        rcases x with a | b <;> rcases y with a' | b'
        · exact congrArg Sum.inl ((copies (iL i)).injective heq)
        · exact (Set.disjoint_left.mp (hdisj (hLR_ne i)) ⟨a, rfl⟩ ⟨b', heq.symm⟩).elim
        · exact (Set.disjoint_left.mp (hdisj (hLR_ne i)) ⟨a', rfl⟩ ⟨b, heq⟩).elim
        · exact congrArg Sum.inr ((copies (iR i)).injective heq)⟩
  refine ⟨pairs, fun i j hij ↦ Set.disjoint_left.mpr ?_⟩
  have hij_ne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  change Sum.elim (copies (iL j)) (copies (iR j)) y =
    Sum.elim (copies (iL i)) (copies (iR i)) x at hy
  have hd : ∀ {r s : Fin (2 * q)}, r.val ≠ s.val →
      Disjoint (Set.range (copies r)) (Set.range (copies s)) := fun h ↦ hdisj fun e ↦ h (by rw [e])
  rcases x with a | b <;> rcases y with a' | b'
  exacts [Set.disjoint_left.mp (hd (by dsimp [iL]; omega)) ⟨a, rfl⟩ ⟨a', hy⟩,
    Set.disjoint_left.mp (hd (by dsimp [iL, iR]; omega)) ⟨a, rfl⟩ ⟨b', hy⟩,
    Set.disjoint_left.mp (hd (by dsimp [iL, iR]; omega)) ⟨b, rfl⟩ ⟨a', hy⟩,
    Set.disjoint_left.mp (hd (by dsimp [iR]; omega)) ⟨b, rfl⟩ ⟨b', hy⟩]

private lemma adj_sup_edge_iff {U : Type*} [DecidableEq U] {G : SimpleGraph U} {E : Finset (Sym2 U)}
    (hG : ∀ u v : U, G.Adj u v ↔ s(u, v) ∈ E) {a b : U} (hab : a ≠ b) (u v : U) :
    (G ⊔ SimpleGraph.edge a b).Adj u v ↔ s(u, v) ∈ insert s(a, b) E := by
  simp only [sup_adj, edge_adj, Finset.mem_insert, hG, Sym2.eq_iff]
  exact ⟨fun | .inl hg => Or.inr hg | .inr ⟨h1, _⟩ => Or.inl h1,
    fun | .inl h1 =>
          Or.inr ⟨h1, by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]⟩
        | .inr hg => Or.inl hg⟩

private lemma not_familyFree_of_opaque_edit {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {Y Y' : SimpleGraph U} [DecidableRel Y.Adj]
    (hloc : ∀ Z : SimpleGraph U, ∀ [DecidableRel Z.Adj], edgeEditDist Y Z ≤ 3 →
      Y.edgeFinset.card < Z.edgeFinset.card → ¬ FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Z))
    {E' D : Finset (Sym2 U)} (hE' : ∀ u v : U, Y'.Adj u v ↔ s(u, v) ∈ E')
    (hD_card : D.card ≤ 3) (hD_sub : symmDiff Y.edgeFinset E' ⊆ D)
    (hcard : Y.edgeFinset.card < E'.card) :
    ¬ FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y') := by
  classical
  have heF : Y'.edgeFinset = E' := by
    ext e; induction e using Sym2.ind with | _ u v => rw [mem_edgeFinset, mem_edgeSet, hE']
  refine @hloc Y' (Classical.decRel Y'.Adj) ?_ (heF.symm ▸ hcard)
  rw [edgeEditDist_def, heF]; exact (Finset.card_le_card hD_sub).trans hD_card

/-- **Small-component local-optimality lemma (`P₃` case)**: if `K_k + Y` is `ℱ`-free, every graph
`Y'` within `edgeEditDist Y Y' ≤ 3` having `Y.edgeFinset.card < Y'.edgeFinset.card` destroys
`ℱ`-freeness of `K_k + Y'`, and `Y` has at least `2 * (familyMaxOrder ℱ hfin + 1)` connected
components isomorphic to `pathGraph 3`, then all connected components of `Y` of order `< 3` span at
most `5` vertices in total. -/
theorem ncard_lt_three_verts_le_five_of_local_opt {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hfin : ℱ.Finite) {Y : SimpleGraph U}
    [DecidableRel Y.Adj] (hfree : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y))
    (hp3 : 2 * (familyMaxOrder ℱ hfin + 1) ≤
      { c : Y.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g pathGraph 3) }.ncard)
    (hloc : ∀ Y' : SimpleGraph U, ∀ [DecidableRel Y'.Adj], edgeEditDist Y Y' ≤ 3 →
      Y.edgeFinset.card < Y'.edgeFinset.card →
        ¬ FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y')) :
    { u : U | Nat.card (Y.connectedComponentMk u) < 3 }.ncard ≤ 5 := by
  classical
  let C₁ : Finset Y.ConnectedComponent := Finset.univ.filter fun c ↦ Nat.card c = 1
  let C₂ : Finset Y.ConnectedComponent := Finset.univ.filter fun c ↦ Nat.card c = 2
  let Wlt : Finset U := Finset.univ.filter fun u ↦ Nat.card (Y.connectedComponentMk u) < 3
  have hWlt_card : Wlt.card = C₁.card + 2 * C₂.card := by
    let W₁ := Finset.univ.filter fun u : U ↦ Y.connectedComponentMk u ∈ C₁
    let W₂ := Finset.univ.filter fun u : U ↦ Y.connectedComponentMk u ∈ C₂
    have hdisj12 : Disjoint W₁ W₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : Wlt = W₁ ∪ W₂ := by
      ext u; simp only [Wlt, W₁, W₂, C₁, C₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]; have := connectedComponent_card_pos (Y.connectedComponentMk u); omega
    have h1 : W₁.card = C₁.card := by
      rw [card_filter_connectedComponentMk_mem C₁, show (∑ c ∈ C₁, Nat.card c) = ∑ _c ∈ C₁, 1 from
        Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2, Finset.sum_const, smul_eq_mul,
        mul_one]
    have h2 : W₂.card = 2 * C₂.card := by
      rw [card_filter_connectedComponentMk_mem C₂, show (∑ c ∈ C₂, Nat.card c) = ∑ _c ∈ C₂, 2 from
        Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2, Finset.sum_const, smul_eq_mul,
        mul_comm]
    rw [hunion, Finset.card_union_of_disjoint hdisj12, h1, h2]
  rw [show { u : U | Nat.card (Y.connectedComponentMk u) < 3 }.ncard = Wlt.card by
    rw [← Set.ncard_coe_finset Wlt]; congr 1; ext; simp [Wlt], hWlt_card]
  by_contra! hgt
  obtain ⟨copies3, hdisj3⟩ := exists_disjoint_copies_of_ncard_components hp3
  obtain ⟨pairs3, hdisj_pairs⟩ := pair_copies_sum copies3 hdisj3
  let copiesM : Fin (familyMaxOrder ℱ hfin + 1) → (pathGraph 3).Copy Y :=
    fun i ↦ copies3 ⟨i.val, by omega⟩
  have hdisjM : Pairwise fun i j ↦ Disjoint (Set.range (copiesM i)) (Set.range (copiesM j)) :=
    fun _ _ hij ↦ hdisj3 fun h ↦ hij (Fin.ext (Fin.mk.inj_iff.mp h))
  have hY_mem : ∀ u v : U, Y.Adj u v ↔ s(u, v) ∈ Y.edgeFinset :=
    fun u v ↦ by rw [mem_edgeFinset, mem_edgeSet]
  rcases (by omega : 3 ≤ C₁.card ∨ (1 ≤ C₁.card ∧ 1 ≤ C₂.card) ∨ 3 ≤ C₂.card) with
    h3_1 | ⟨h1_1, h1_2⟩ | h3_2
  · obtain ⟨T₁, hT₁_sub, hT₁_card⟩ := Finset.exists_subset_card_eq h3_1
    let eqT : Fin 3 ≃ T₁ := (T₁.equivFinOfCardEq hT₁_card).symm
    have hT₁_one : ∀ i : Fin 3, Nat.card (eqT i).1 = 1 :=
      fun i ↦ (Finset.mem_filter.mp (hT₁_sub (eqT i).2)).2
    obtain ⟨a, ha_supp, ha_iso⟩ := exists_isolated_of_card_eq_one (hT₁_one 0)
    obtain ⟨b, hb_supp, hb_iso⟩ := exists_isolated_of_card_eq_one (hT₁_one 1)
    obtain ⟨d, hd_supp, hd_iso⟩ := exists_isolated_of_card_eq_one (hT₁_one 2)
    have hne_c : ∀ i j : Fin 3, i ≠ j → (eqT i).1 ≠ (eqT j).1 :=
      fun i j h hEq ↦ h (eqT.injective (Subtype.ext hEq))
    have hab : a ≠ b := fun h ↦
      hne_c 0 1 (by decide) (ConnectedComponent.supp_injective (ha_supp.trans (h ▸ hb_supp.symm)))
    have hbd : b ≠ d := fun h ↦
      hne_c 1 2 (by decide) (ConnectedComponent.supp_injective (hb_supp.trans (h ▸ hd_supp.symm)))
    have had : a ≠ d := fun h ↦
      hne_c 0 2 (by decide) (ConnectedComponent.supp_injective (ha_supp.trans (h ▸ hd_supp.symm)))
    let E' : Finset (Sym2 U) := insert s(b, d) (insert s(a, b) Y.edgeFinset)
    have hab_not : s(a, b) ∉ Y.edgeFinset := by rw [mem_edgeFinset, mem_edgeSet]; exact ha_iso b
    have hbd_not : s(b, d) ∉ insert s(a, b) Y.edgeFinset := by
      rw [Finset.mem_insert, mem_edgeFinset, mem_edgeSet, Sym2.eq_iff]
      rintro ((⟨h1, _⟩ | ⟨_, h2⟩) | hbd'); exacts [hab.symm h1, had.symm h2, hb_iso d hbd']
    have hnot := not_familyFree_of_opaque_edit
      (Y' := Y ⊔ SimpleGraph.edge a b ⊔ SimpleGraph.edge b d)
      hloc (E' := E') (D := {s(a, b), s(b, d)}) (adj_sup_edge_iff (adj_sup_edge_iff hY_mem hab) hbd)
      ((Finset.card_insert_le _ _).trans (by simp))
      (fun e he ↦ by
        simp only [E', Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto)
      (by rw [Finset.card_insert_of_notMem hbd_not, Finset.card_insert_of_notMem hab_not]; omega)
    rw [familyFree_iff] at hnot; push Not at hnot; obtain ⟨F₀, hF₀, ⟨f⟩⟩ := hnot
    have hnad : ¬ (Y ⊔ SimpleGraph.edge a b ⊔ SimpleGraph.edge b d).Adj a d := by
      rintro ((hy | he1) | he2)
      · exact ha_iso d hy
      · rw [edge_adj] at he1; rcases he1.1 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hbd h.symm; exact hab h]
      · rw [edge_adj] at he2; rcases he2.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hab h; exact had h]
    refine hfree F₀ hF₀ (isContained_join_of_replace_copies f (fun u hu v hv hadj ↦ ?_)
      (fun u hu v hv hadj ↦ ?_) (by simpa using Nat.lt_succ_of_le (fst_le_familyMaxOrder hfin hF₀))
      copiesM hdisjM (induce_three_isContained_pathGraph_three _ hab hbd had hnad))
    · rcases hadj with (hy | he1) | he2
      · rcases hu with rfl | rfl | rfl <;> [exact ha_iso v hy; exact hb_iso v hy; exact hd_iso v hy]
      · rw [edge_adj] at he1; rcases he1.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hv
      · rw [edge_adj] at he2; rcases he2.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hv
    · rcases hadj with (hy | he1) | he2
      · exact hy
      · rw [edge_adj] at he1; rcases he1.1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [simp at hu; simp at hv]
      · rw [edge_adj] at he2; rcases he2.1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [simp at hu; simp at hv]
  · obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp h1_1; obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp h1_2
    obtain ⟨a, ha_supp, ha_iso⟩ := exists_isolated_of_card_eq_one (Finset.mem_filter.mp hc₁).2
    obtain ⟨b, d, hbd, hbd_supp, _, hbd_cross⟩ :=
      exists_edge_of_card_eq_two (Finset.mem_filter.mp hc₂).2
    have ha_not_c2 : a ∉ c₂.supp := fun h ↦ by
      have hc_eq : c₁ = c₂ := by
        rw [← (ConnectedComponent.mem_supp_iff c₁ a).mp (ha_supp ▸ Set.mem_singleton a),
            ← (ConnectedComponent.mem_supp_iff c₂ a).mp h]
      have := (Finset.mem_filter.mp hc₁).2; have := (Finset.mem_filter.mp hc₂).2
      subst hc_eq; omega
    have hab : a ≠ b := fun h ↦ ha_not_c2 (h ▸ hbd_supp ▸ Or.inl rfl)
    have had : a ≠ d := fun h ↦ ha_not_c2 (h ▸ hbd_supp ▸ Or.inr rfl)
    have hab_not : s(a, b) ∉ Y.edgeFinset := by rw [mem_edgeFinset, mem_edgeSet]; exact ha_iso b
    have hnot := not_familyFree_of_opaque_edit (Y' := Y ⊔ SimpleGraph.edge a b)
      hloc (E' := insert s(a, b) Y.edgeFinset) (D := {s(a, b)}) (adj_sup_edge_iff hY_mem hab)
      (by simp) (fun e he ↦ by
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto)
      (by rw [Finset.card_insert_of_notMem hab_not]; omega)
    rw [familyFree_iff] at hnot; push Not at hnot; obtain ⟨F₀, hF₀, ⟨f⟩⟩ := hnot
    have hnad : ¬ (Y ⊔ SimpleGraph.edge a b).Adj a d := by
      rintro (hy | he1); · exact ha_iso d hy
      rw [edge_adj] at he1; rcases he1.1 with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hbd h.symm; exact hab h]
    refine hfree F₀ hF₀ (isContained_join_of_replace_copies f (fun u hu v hv hadj ↦ ?_)
      (fun u hu v hv hadj ↦ ?_) (by simpa using Nat.lt_succ_of_le (fst_le_familyMaxOrder hfin hF₀))
      copiesM hdisjM (induce_three_isContained_pathGraph_three _ hab hbd had hnad))
    · rcases hadj with hy | he1
      · rcases hu with rfl | rfl | rfl
        · exact ha_iso v hy
        · exact hbd_cross u (hbd_supp ▸ Or.inl rfl) v (fun hvc ↦ hv (Or.inr (hbd_supp ▸ hvc))) hy
        · exact hbd_cross u (hbd_supp ▸ Or.inr rfl) v (fun hvc ↦ hv (Or.inr (hbd_supp ▸ hvc))) hy
      · rw [edge_adj] at he1; rcases he1.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hv
    · rcases hadj with hy | he1
      · exact hy
      · rw [edge_adj] at he1; rcases he1.1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [simp at hu; simp at hv]
  · obtain ⟨T₂, hT₂_sub, hT₂_card⟩ := Finset.exists_subset_card_eq h3_2
    let eqT : Fin 3 ≃ T₂ := (T₂.equivFinOfCardEq hT₂_card).symm
    have hT₂_two : ∀ i : Fin 3, Nat.card (eqT i).1 = 2 :=
      fun i ↦ (Finset.mem_filter.mp (hT₂_sub (eqT i).2)).2
    obtain ⟨a₁, a₂, ha12, ha_supp, _, ha_cross⟩ := exists_edge_of_card_eq_two (hT₂_two 0)
    obtain ⟨b₁, b₂, hb12, hb_supp, hb_adj, hb_cross⟩ := exists_edge_of_card_eq_two (hT₂_two 1)
    obtain ⟨d₁, d₂, hd12, hd_supp, _, _⟩ := exists_edge_of_card_eq_two (hT₂_two 2)
    have hdisj_supp : ∀ i j : Fin 3, i ≠ j → Disjoint (eqT i).1.supp (eqT j).1.supp :=
      fun i j hij ↦ Set.disjoint_left.mpr fun u hui huj ↦ hij <| eqT.injective <| Subtype.ext <| by
        rw [← (ConnectedComponent.mem_supp_iff _ u).mp hui,
            ← (ConnectedComponent.mem_supp_iff _ u).mp huj]
    have hdisj_ab := ha_supp ▸ hb_supp ▸ hdisj_supp 0 1 (by decide)
    have hdisj_bd := hb_supp ▸ hd_supp ▸ hdisj_supp 1 2 (by decide)
    have hdisj_ad := ha_supp ▸ hd_supp ▸ hdisj_supp 0 2 (by decide)
    have ha₂b₁ : a₂ ≠ b₁ := fun h ↦ Set.disjoint_left.mp hdisj_ab (Or.inr rfl) (h ▸ Or.inl rfl)
    have hb₂d₁ : b₂ ≠ d₁ := fun h ↦ Set.disjoint_left.mp hdisj_bd (Or.inr rfl) (h ▸ Or.inl rfl)
    let E' : Finset (Sym2 U) := insert s(b₂, d₁) (insert s(a₂, b₁) (Y.edgeFinset.erase s(b₁, b₂)))
    have hb_mem : s(b₁, b₂) ∈ Y.edgeFinset := Y.mem_edgeFinset.mpr hb_adj
    have ha₂b₁_not : s(a₂, b₁) ∉ Y.edgeFinset.erase s(b₁, b₂) := fun h ↦
      ha_cross a₂ (ha_supp ▸ Or.inr rfl) b₁
        (fun hb ↦ Set.disjoint_left.mp hdisj_ab (ha_supp ▸ hb) (Or.inl rfl))
        (Y.mem_edgeFinset.mp (Finset.mem_of_mem_erase h))
    have hb₂d₁_not : s(b₂, d₁) ∉ insert s(a₂, b₁) (Y.edgeFinset.erase s(b₁, b₂)) := by
      rw [Finset.mem_insert, Sym2.eq_iff]; rintro ((⟨h1, _⟩ | ⟨_, h2⟩) | h)
      · exact Set.disjoint_left.mp hdisj_ab (Or.inr rfl) (h1 ▸ Or.inr rfl)
      · exact Set.disjoint_left.mp hdisj_ad (h2 ▸ Or.inr rfl) (Or.inl rfl)
      · exact hb_cross b₂ (hb_supp ▸ Or.inr rfl) d₁
          (fun hd ↦ Set.disjoint_left.mp hdisj_bd (hb_supp ▸ hd) (Or.inl rfl))
          (Y.mem_edgeFinset.mp (Finset.mem_of_mem_erase h))
    have hdel_mem : ∀ u v : U, (Y.deleteEdges {s(b₁, b₂)}).Adj u v ↔
        s(u, v) ∈ Y.edgeFinset.erase s(b₁, b₂) := fun u v ↦ by
      rw [deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase, mem_edgeFinset, mem_edgeSet,
        and_comm]
    have hnot := not_familyFree_of_opaque_edit
      (Y' := Y.deleteEdges {s(b₁, b₂)} ⊔ SimpleGraph.edge a₂ b₁ ⊔ SimpleGraph.edge b₂ d₁) hloc
      (E' := E') (D := {s(b₁, b₂), s(a₂, b₁), s(b₂, d₁)})
      (adj_sup_edge_iff (adj_sup_edge_iff hdel_mem ha₂b₁) hb₂d₁)
      ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1))
      (fun e he ↦ by
        simp only [E', Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_singleton] at he ⊢; tauto)
      (by rw [Finset.card_insert_of_notMem hb₂d₁_not, Finset.card_insert_of_notMem ha₂b₁_not,
            Finset.card_erase_of_mem hb_mem]
          have := Finset.card_pos.mpr ⟨s(b₁, b₂), hb_mem⟩; omega)
    rw [familyFree_iff] at hnot; push Not at hnot; obtain ⟨F₀, hF₀, ⟨f⟩⟩ := hnot
    have ha_pair : ∀ {x y : U}, x ∈ ({a₁, a₂} : Set U) → Y.Adj x y → y ∈ ({a₁, a₂} : Set U) :=
      fun hx hxy ↦ ha_supp ▸ mem_supp_of_adj (ha_supp.symm ▸ hx) hxy
    have hb_pair : ∀ {x y : U}, x ∈ ({b₁, b₂} : Set U) → Y.Adj x y → y ∈ ({b₁, b₂} : Set U) :=
      fun hx hxy ↦ hb_supp ▸ mem_supp_of_adj (hb_supp.symm ▸ hx) hxy
    have hd_pair : ∀ {x y : U}, x ∈ ({d₁, d₂} : Set U) → Y.Adj x y → y ∈ ({d₁, d₂} : Set U) :=
      fun hx hxy ↦ hd_supp ▸ mem_supp_of_adj (hd_supp.symm ▸ hx) hxy
    have hedges : ∀ u v : U, (Y.deleteEdges {s(b₁, b₂)} ⊔ SimpleGraph.edge a₂ b₁ ⊔
        SimpleGraph.edge b₂ d₁).Adj u v → u ∈ ({a₁, a₂, b₁, b₂, d₁, d₂} : Set U) →
        v ∈ ({a₁, a₂, b₁, b₂, d₁, d₂} : Set U) →
          (u = a₁ ∧ v = a₂) ∨ (u = a₂ ∧ v = a₁) ∨ (u = a₂ ∧ v = b₁) ∨ (u = b₁ ∧ v = a₂) ∨
          (u = b₂ ∧ v = d₁) ∨ (u = d₁ ∧ v = b₂) ∨ (u = d₁ ∧ v = d₂) ∨ (u = d₂ ∧ v = d₁) := by
      intro u v huv hu _
      rcases huv with (hd_del | he1) | he2
      · rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hd_del
        have hne_uv : u ≠ v := Y.ne_of_adj hd_del.1
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · rcases ha_pair (.inl rfl) hd_del.1 with rfl | rfl <;>
            [exact (hne_uv rfl).elim; exact .inl ⟨rfl, rfl⟩]
        · rcases ha_pair (.inr rfl) hd_del.1 with rfl | rfl <;>
            [exact .inr (.inl ⟨rfl, rfl⟩); exact (hne_uv rfl).elim]
        · rcases hb_pair (.inl rfl) hd_del.1 with rfl | rfl <;>
            [exact (hne_uv rfl).elim; exact (hd_del.2 (.inl ⟨rfl, rfl⟩)).elim]
        · rcases hb_pair (.inr rfl) hd_del.1 with rfl | rfl <;>
            [exact (hd_del.2 (.inr ⟨rfl, rfl⟩)).elim; exact (hne_uv rfl).elim]
        · rcases hd_pair (.inl rfl) hd_del.1 with rfl | rfl <;> [exact (hne_uv rfl).elim;
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))]
        · rcases hd_pair (.inr rfl) hd_del.1 with rfl | rfl <;>
            [exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))));
             exact (hne_uv rfl).elim]
      · rw [edge_adj] at he1
        rcases he1.1 with h | h <;> [exact .inr (.inr (.inl h)); exact .inr (.inr (.inr (.inl h)))]
      · rw [edge_adj] at he2; rcases he2.1 with h | h <;>
          [exact .inr (.inr (.inr (.inr (.inl h))));
           exact .inr (.inr (.inr (.inr (.inr (.inl h)))))]
    refine hfree F₀ hF₀ (isContained_join_of_replace_copies f (fun u hu v hv hadj ↦ ?_)
      (fun u hu v hv hadj ↦ ?_) (by simpa using Nat.lt_succ_of_le (fst_le_familyMaxOrder hfin hF₀))
      pairs3 hdisj_pairs
      (induce_six_isContained_two_pathGraph_three _ ha12 hb12 hd12 hdisj_ab hdisj_bd hdisj_ad
        hedges))
    · rcases hadj with (hd_del | he1) | he2
      · have hy := (deleteEdges_adj.mp hd_del).1
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          [rcases ha_pair (.inl rfl) hy with rfl | rfl <;> simp at hv;
           rcases ha_pair (.inr rfl) hy with rfl | rfl <;> simp at hv;
           rcases hb_pair (.inl rfl) hy with rfl | rfl <;> simp at hv;
           rcases hb_pair (.inr rfl) hy with rfl | rfl <;> simp at hv;
           rcases hd_pair (.inl rfl) hy with rfl | rfl <;> simp at hv;
           rcases hd_pair (.inr rfl) hy with rfl | rfl <;> simp at hv]
      · rw [edge_adj] at he1; rcases he1.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hv
      · rw [edge_adj] at he2; rcases he2.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hv
    · rcases hadj with (hd_del | he1) | he2
      · exact (deleteEdges_adj.mp hd_del).1
      · rw [edge_adj] at he1; rcases he1.1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [simp at hu; simp at hv]
      · rw [edge_adj] at he2; rcases he2.1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [simp at hu; simp at hv]

/-! ### 3. Remainder-to-`maximalUnion` Edit Alignment -/

/-- If all vertices of `Y` outside connected components isomorphic to `pathGraph ν` (`1 ≤ ν`) span
at most `R` vertices, then `Y` is isomorphic to a graph `Y'` on `Fin (Fintype.card U)` satisfying
`edgeEditDist Y' (maximalUnion (pathGraph ν) (Fintype.card U)) ≤ R * R`. -/
theorem exists_iso_edgeEditDist_maximalUnion_le {U : Type*} [Fintype U] {ν R : ℕ} (hν : 1 ≤ ν)
    (Y : SimpleGraph U)
    (hrem : { u : U | ¬ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph ν) }.ncard ≤
      R) :
    ∃ Y' : SimpleGraph (Fin (Fintype.card U)), ∃ _ : DecidableRel Y'.Adj,
      Nonempty (Y ≃g Y') ∧
        edgeEditDist Y' (maximalUnion (pathGraph ν) (Fintype.card U)) ≤ R * R := by
  classical
  let Cgood := Finset.univ.filter fun c : Y.ConnectedComponent ↦
    Nonempty (c.toSimpleGraph ≃g pathGraph ν)
  let t : ℕ := Cgood.card; let eqC : Fin t ≃ Cgood := Cgood.equivFin.symm
  let isoC : ∀ b : Fin t, (eqC b).1.toSimpleGraph ≃g pathGraph ν :=
    fun b ↦ Classical.choice (Finset.mem_filter.mp (eqC b).2).2
  let f : Fin t × Fin ν → U := fun p ↦ ((isoC p.1).symm p.2).1
  have hf_cc : ∀ p : Fin t × Fin ν, Y.connectedComponentMk (f p) = (eqC p.1).1 :=
    fun p ↦ (ConnectedComponent.mem_supp_iff _ _).mp ((isoC p.1).symm p.2).2
  have hf_inj : Function.Injective f := fun ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ heq ↦ by
    have hcc : (eqC b₁).1 = (eqC b₂).1 := by rw [← hf_cc (b₁, c₁), ← hf_cc (b₂, c₂), heq]
    obtain rfl : b₁ = b₂ := eqC.injective (Subtype.ext hcc)
    obtain rfl : c₁ = c₂ := (isoC b₁).symm.injective (Subtype.ext heq); rfl
  let Wgood : Finset U := Finset.univ.image f
  have hWgood_mem : ∀ u : U, u ∈ Wgood ↔ Y.connectedComponentMk u ∈ Cgood := by
    intro u; simp only [Wgood, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ (hf_cc p).symm ▸ (eqC p.1).2, fun hu ↦ ?_⟩
    let b : Fin t := eqC.symm ⟨Y.connectedComponentMk u, hu⟩
    have humem : u ∈ (eqC b).1.supp := by
      rw [show (eqC b).1 = Y.connectedComponentMk u from congrArg Subtype.val
        (eqC.apply_symm_apply _)]; exact ConnectedComponent.connectedComponentMk_mem
    exact ⟨(b, isoC b ⟨u, humem⟩), congrArg Subtype.val ((isoC b).symm_apply_apply ⟨u, humem⟩)⟩
  have hWgood_card : Wgood.card = ν * t := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  let Wrem : Finset U := Finset.univ \ Wgood; let r : ℕ := Wrem.card; let m : ℕ := Fintype.card U
  have hm_eq : ν * t + r = m := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Wgood)
    rw [Finset.card_univ, hWgood_card] at h; dsimp [r, Wrem, m] at h ⊢; omega
  have hWrem_le : r ≤ R := by
    dsimp [r]; rwa [← Set.ncard_coe_finset Wrem, show (Wrem : Set U) =
      { u : U | ¬ Nonempty ((Y.connectedComponentMk u).toSimpleGraph ≃g pathGraph ν) } by
        ext u; simp [Wrem, hWgood_mem, Cgood]]
  let eqR : Fin r ≃ Wrem := Wrem.equivFin.symm
  let g : Fin m → U := fun i ↦ if hi : i.val < ν * t then
      f (⟨i.val / ν, (Nat.div_lt_iff_lt_mul hν).mpr (by rw [mul_comm]; exact hi)⟩,
         ⟨i.val % ν, Nat.mod_lt _ hν⟩)
    else (eqR ⟨i.val - ν * t, by omega⟩).1
  have hg_mem : ∀ {i : Fin m}, i.val < ν * t → g i ∈ Wgood := fun {i} hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  have hg_notMem : ∀ {i : Fin m}, ¬ i.val < ν * t → g i ∉ Wgood := fun {i} hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (Finset.mem_sdiff.mp (eqR ⟨i.val - ν * t, by omega⟩).2).2
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    by_cases hi : i.val < ν * t <;> by_cases hj : j.val < ν * t
    · simp only [g, hi, hj, ↓reduceDIte] at hij; have hp := hf_inj hij
      have hdiv : i.val / ν = j.val / ν := congrArg (fun p ↦ p.1.val) hp
      have hmod : i.val % ν = j.val % ν := congrArg (fun p ↦ p.2.val) hp
      ext; rw [← Nat.div_add_mod i.val ν, ← Nat.div_add_mod j.val ν, hdiv, hmod]
    · exact (hg_notMem hj (hij ▸ hg_mem hi)).elim
    · exact (hg_notMem hi (hij.symm ▸ hg_mem hj)).elim
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      have hv := congrArg Fin.val (eqR.injective (Subtype.ext hij)); dsimp only at hv; ext; omega
  let eqU : Fin m ≃ U := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, Fintype.card_fin m⟩)
  let Y' : SimpleGraph (Fin m) := Y.comap eqU
  have ht_le : t ≤ m / ν := (Nat.le_div_iff_mul_le hν).mpr (by rw [mul_comm]; omega)
  have hadj_good : ∀ (i j : Fin m), i.val < ν * t →
      (Y'.Adj i j ↔ (maximalUnion (pathGraph ν) m).Adj i j) := by
    intro i j hi; change Y.Adj (g i) (g j) ↔ (maximalUnion (pathGraph ν) m).Adj i j
    have hi_div : i.val / ν < t := (Nat.div_lt_iff_lt_mul hν).mpr (by rw [mul_comm]; exact hi)
    by_cases hj : j.val < ν * t
    · have hj_div : j.val / ν < t := (Nat.div_lt_iff_lt_mul hν).mpr (by rw [mul_comm]; exact hj)
      dsimp only [g]; simp only [hi, hj, ↓reduceDIte]
      set bi : Fin t := ⟨i.val / ν, hi_div⟩; set ci : Fin ν := ⟨i.val % ν, Nat.mod_lt _ hν⟩
      set bj : Fin t := ⟨j.val / ν, hj_div⟩; set cj : Fin ν := ⟨j.val % ν, Nat.mod_lt _ hν⟩
      by_cases hbij : i.val / ν = j.val / ν
      · have hadj_iso : Y.Adj (f (bi, ci)) (f (bi, cj)) ↔ (pathGraph ν).Adj ci cj :=
          (isoC bi).symm.map_rel_iff
        rw [← show bi = bj from Fin.ext hbij, hadj_iso, maximalUnion_adj]
        exact ⟨fun hp ↦ ⟨hν, hbij, hi_div.trans_le ht_le, hp⟩, fun ⟨_, _, _, hp⟩ ↦ hp⟩
      · refine ⟨fun hadj ↦ ?_, fun ⟨_, hdiv, _⟩ ↦ absurd hdiv hbij⟩
        have hcc : (eqC bi).1 = (eqC bj).1 := by
          rw [← hf_cc (bi, ci), ← hf_cc (bj, cj), ConnectedComponent.eq]; exact hadj.reachable
        exact absurd (congrArg Fin.val (eqC.injective (Subtype.ext hcc))) hbij
    · have hgi : Y.connectedComponentMk (g i) ∈ Cgood := (hWgood_mem _).mp (hg_mem hi)
      have hgj : Y.connectedComponentMk (g j) ∉ Cgood := mt (hWgood_mem _).mpr (hg_notMem hj)
      refine ⟨fun hadj ↦ (hgj (ConnectedComponent.eq.mpr hadj.reachable ▸ hgi)).elim,
        fun ⟨_, hdiv, _⟩ ↦ ?_⟩
      have := (Nat.le_div_iff_mul_le hν).mpr (by rw [mul_comm]; omega : t * ν ≤ j.val); omega
  refine ⟨Y', inferInstance, ⟨(Iso.comap eqU Y).symm⟩, ?_⟩
  let Srem : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ ν * t ≤ i.val
  have hSrem_card : Srem.card = r := (Finset.card_bij
    (fun (i : Fin m) hi ↦ (⟨i.val - ν * t, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin r))
    (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2
      have hv := congrArg Fin.val h; dsimp only at hv; ext; omega)
    (fun s _ ↦ ⟨⟨ν * t + s.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only; omega⟩, by ext; dsimp only; omega⟩)).trans (Fintype.card_fin r)
  rw [edgeEditDist_def]
  have hsub : symmDiff Y'.edgeFinset (maximalUnion (pathGraph ν) m).edgeFinset ⊆
      (Srem ×ˢ Srem).image fun p ↦ s(p.1, p.2) := by
    intro e he; induction e using Sym2.ind with | _ i j =>
    by_cases hi : i.val < ν * t
    · have := hadj_good i j hi
      simp only [Finset.mem_symmDiff, mem_edgeFinset, mem_edgeSet] at he; tauto
    · by_cases hj : j.val < ν * t
      · have := hadj_good j i hj; have := Y'.adj_comm i j
        have := (maximalUnion (pathGraph ν) m).adj_comm i j
        simp only [Finset.mem_symmDiff, mem_edgeFinset, mem_edgeSet] at he; tauto
      · exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.le_of_not_lt hi⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.le_of_not_lt hj⟩⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    (by rw [Finset.card_product, hSrem_card]; exact Nat.mul_le_mul hWrem_le hWrem_le))

end Papers.arxiv_2401_07266
