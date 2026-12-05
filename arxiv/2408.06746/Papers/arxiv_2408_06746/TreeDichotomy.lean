module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dian Kastika Syofyan, Suhadi Wido Saputro, Edy Tri Baskoro, and Ira Apni Purwasih,
"On the locating-chromatic number of corona product of graphs", arXiv:2408.06746 (2024-08-13),
https://arxiv.org/abs/2408.06746. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_06746.CoronaFamilies

/-!
# Tree Corona Bounds and Small-Tree `T ⊙ K̄_1` Decision Infrastructure

Supporting module for Section 3 of Dian Kastika Syofyan, Suhadi Wido Saputro, Edy Tri Baskoro,
and Ira Apni Purwasih, *On the locating-chromatic number of corona product of graphs*
(`locating_corona.tex`, `arXiv:2408.06746`):

1. **General bounds and lower tightness for `T_n ⊙ K̄_m` (`\label{teo3}`, L257–265)**:
   `tree_corona_compl_top_bounds` and `tree_corona_compl_top_eq_add_one`.
2. **Order bound and explicit `3`-colorability witnesses for `T ⊙ K̄_1` (L277–310)**:
   defines `IsSubgraphOf` and `treeG3` (`S(1,2,2)` on `Fin 6`), proves `Nat.card V ≤ 6` whenever
   `(G.corona ⊥).LocatingColorable 3` (`G` without isolated vertices), establishes locating
   `3`-colorings for `P_3..P_6`, `S(1,1,2)`, and `G_3`, and rules out `S(1,1,3)` and `D(2,2)`.

## Main declarations

- `Papers.arxiv_2408_06746.tree_corona_compl_top_bounds`
- `Papers.arxiv_2408_06746.tree_corona_compl_top_eq_add_one`
- `Papers.arxiv_2408_06746.IsSubgraphOf`
- `Papers.arxiv_2408_06746.treeG3`
-/

@[expose] public section

namespace Papers.arxiv_2408_06746

open SimpleGraph

/-! ### 1. General Bounds and Lower Tightness for `T_n ⊙ K̄_m` -/

section TreeBounds

private lemma compl_top_component_join_eq_two (m : ℕ)
    (C : ((⊤ : SimpleGraph (Fin m))ᶜ).ConnectedComponent) :
    (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber = 2 := by
  classical
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hsub : Subsingleton C := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    have hr := ConnectedComponent.eq.mp (((C.mem_supp_iff a).mp ha).trans
      ((C.mem_supp_iff b).mp hb).symm)
    obtain ⟨p⟩ := hr
    cases p with
    | nil => rfl
    | @cons _ w _ hadj _ => simp at hadj⟩
  have hcard : Nat.card (C ⊕ Unit) = 2 := by
    have : Unique C := ⟨⟨⟨x, hx⟩⟩, fun y ↦ Subsingleton.elim y ⟨x, hx⟩⟩
    rw [Nat.card_sum, Nat.card_unique, Nat.card_unique]
  have hle : (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber ≤ 2 :=
    (locatingChromaticNumber_le_natCard _).trans_eq hcard
  have hnt : Nontrivial (C ⊕ Unit) := ⟨⟨.inl ⟨x, hx⟩, .inr (), Sum.inl_ne_inr⟩⟩
  have hge : 2 ≤ (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber :=
    two_le_locatingChromaticNumber_of_nontrivial _
  omega

/-- **Bounds for tree corona with empty graphs (`\label{teo3}`, L257–259)**: for any finite tree
`T` on `2 ≤ Nat.card V` vertices and `1 ≤ m`,
`m + 1 ≤ χ_L(T ⊙ K̄_m) ≤ χ_L(T) + m`. -/
theorem tree_corona_compl_top_bounds {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (_hn : 2 ≤ Nat.card V) {m : ℕ} (_hm : 1 ≤ m) :
    m + 1 ≤ (T.corona (⊤ : SimpleGraph (Fin m))ᶜ).locatingChromaticNumber ∧
      (T.corona (⊤ : SimpleGraph (Fin m))ᶜ).locatingChromaticNumber ≤
        T.locatingChromaticNumber + m := by
  classical
  let H : SimpleGraph (Fin m) := (⊤ : SimpleGraph (Fin m))ᶜ
  refine ⟨?_, ?_⟩
  · obtain ⟨u⟩ := hT.connected.nonempty
    have hconn : (T.corona H).Connected := hT.connected.corona H
    have hleaves : {Sum.inr (u, j) | j : Fin m} ⊆ (T.corona H).leafNeighbors (.inl u) := by
      rintro _ ⟨j, rfl⟩
      refine ⟨corona_adj_inl_inr.mpr rfl, isLeaf_iff.mpr ⟨.inl u, corona_adj_inr_inl.mpr rfl, ?_⟩⟩
      rintro (w | ⟨w, w'⟩) hw
      · exact congrArg Sum.inl (corona_adj_inr_inl.mp hw).symm
      · obtain ⟨_, hadjH⟩ := corona_adj_inr_inr.mp hw
        simp [H] at hadjH
    have hm_le : m ≤ ((T.corona H).leafNeighbors (.inl u)).ncard := by
      calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
        _ = (Set.range fun j : Fin m ↦ (Sum.inr (u, j) : V ⊕ (V × Fin m))).ncard := by
            rw [Set.ncard_range_of_injective (fun a b h ↦
              (Prod.mk.inj (Sum.inr.inj h)).2), Nat.card_eq_fintype_card]
        _ ≤ ((T.corona H).leafNeighbors (.inl u)).ncard :=
            Set.ncard_le_ncard (by simpa [Set.range] using hleaves)
    exact add_one_le_locatingChromaticNumber_of_le_ncard_leafNeighbors hconn hm_le
  · have hupp := corona_locatingChromaticNumber_le_add_finsum T H
    have hbij : Function.Bijective H.connectedComponentMk := by
      refine ⟨fun a b hab ↦ ?_, Quot.mk_surjective⟩
      obtain ⟨p⟩ := ConnectedComponent.eq.mp hab
      cases p with
      | nil => rfl
      | @cons _ w _ hadj _ => simp [H] at hadj
    have hcardC : Nat.card H.ConnectedComponent = m := by
      rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]
    have hsum : (∑ᶠ C : H.ConnectedComponent,
        ((C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber - 1)) = m := by
      have : Fintype H.ConnectedComponent := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype]
      have hconst : ∀ C : H.ConnectedComponent,
          (C.toSimpleGraph.join (⊤ : SimpleGraph Unit)).locatingChromaticNumber - 1 = 1 :=
        fun C ↦ by rw [compl_top_component_join_eq_two m C]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        ← Nat.card_eq_fintype_card]
      exact hcardC
    rwa [hsum] at hupp

/-- **Exact locating-chromatic number of `T_n ⊙ K̄_m` for small trees (L263–265)**: for any finite
tree `T` with `2 ≤ Nat.card V ≤ m + 1` and `2 ≤ m`, `χ_L(T ⊙ K̄_m) = m + 1`. -/
theorem tree_corona_compl_top_eq_add_one {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (_hn : 2 ≤ Nat.card V) {m : ℕ} (hm : 2 ≤ m) (hnm : Nat.card V ≤ m + 1) :
    (T.corona (⊤ : SimpleGraph (Fin m))ᶜ).locatingChromaticNumber = m + 1 :=
  locatingChromaticNumber_corona_compl_top_eq_add_one hT.connected hm hnm

end TreeBounds

/-! ### 2. Small-Tree Templates, Containment, and Order Bound -/

section SmallTreeTemplates

/-- Graph containment (`G` is a subgraph of `H`): there exists an injective graph homomorphism from
`G` to `H`. -/
def IsSubgraphOf {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : V → W, Function.Injective f ∧ ∀ ⦃u v : V⦄, G.Adj u v → H.Adj (f u) (f v)

/-- Constructs a `SimpleGraph (Fin n)` from a symmetric irreflexive `Bool` adjacency predicate. -/
def boolSymGraph {n : ℕ} (r : Fin n → Fin n → Bool)
    (hsym : ∀ u v, r u v = r v u) (hirr : ∀ u, r u u = false) : SimpleGraph (Fin n) where
  Adj u v := r u v = true
  symm := ⟨fun _ _ h ↦ (hsym _ _).symm.trans h⟩
  loopless := ⟨fun u h ↦ by simp [hirr u] at h⟩

/-- Decidability of adjacency in `boolSymGraph`. -/
instance instDecidableRelBoolSymGraphAdj {n : ℕ} (r : Fin n → Fin n → Bool)
    (hsym : ∀ u v, r u v = r v u) (hirr : ∀ u, r u u = false) :
    DecidableRel (boolSymGraph r hsym hirr).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (r u v = true))

/-- Symmetric irreflexive `Bool` adjacency matrix generated from a list of edge pairs. -/
def adjPairs {n : ℕ} (es : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  (es.any fun e ↦ (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) && (u != v)

lemma adjPairs_symm {n : ℕ} (es : List (Fin n × Fin n)) (u v : Fin n) :
    adjPairs es u v = adjPairs es v u := by
  have hne : (u != v) = (v != u) := Bool.eq_iff_iff.mpr (by simp [ne_comm])
  simp only [adjPairs, hne]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, by simp_all [Bool.or_comm]⟩,
    fun ⟨e, he, h⟩ ↦ ⟨e, he, by simp_all [Bool.or_comm]⟩⟩

lemma adjPairs_irr {n : ℕ} (es : List (Fin n × Fin n)) (u : Fin n) :
    adjPairs es u u = false := by
  simp [adjPairs]

/-- The `6`-vertex spider tree `G_3 = S(1,2,2)` (edges `0-1, 0-2, 0-3, 1-4, 2-5`) appearing in
Figure `\ref{gbr03}` (`locating_corona.tex` L278–297). -/
def treeG3 : SimpleGraph (Fin 6) :=
  boolSymGraph (adjPairs [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5)])
    (adjPairs_symm _) (adjPairs_irr _)

/-- The `5`-vertex spider tree `S(1,1,2)` (edges `0-1, 0-2, 0-3, 1-4`). -/
def treeS112 : SimpleGraph (Fin 5) :=
  boolSymGraph (adjPairs [(0, 1), (0, 2), (0, 3), (1, 4)])
    (adjPairs_symm _) (adjPairs_irr _)

/-- The `6`-vertex spider tree `S(1,1,3)` (edges `0-1, 0-2, 0-3, 1-4, 4-5`). -/
def treeS113 : SimpleGraph (Fin 6) :=
  boolSymGraph (adjPairs [(0, 1), (0, 2), (0, 3), (1, 4), (4, 5)])
    (adjPairs_symm _) (adjPairs_irr _)

/-- The `6`-vertex double star `D(2,2)` (edges `0-1, 0-2, 0-3, 3-4, 3-5`). -/
def treeD22 : SimpleGraph (Fin 6) :=
  boolSymGraph (adjPairs [(0, 1), (0, 2), (0, 3), (3, 4), (3, 5)])
    (adjPairs_symm _) (adjPairs_irr _)

/-- Decidability of adjacency in `treeG3`. -/
instance instDecidableRelTreeG3Adj : DecidableRel treeG3.Adj :=
  inferInstanceAs (DecidableRel (boolSymGraph _ _ _).Adj)

/-- Decidability of adjacency in `treeS112`. -/
instance instDecidableRelTreeS112Adj : DecidableRel treeS112.Adj :=
  inferInstanceAs (DecidableRel (boolSymGraph _ _ _).Adj)

/-- Decidability of adjacency in `treeS113`. -/
instance instDecidableRelTreeS113Adj : DecidableRel treeS113.Adj :=
  inferInstanceAs (DecidableRel (boolSymGraph _ _ _).Adj)

/-- Decidability of adjacency in `treeD22`. -/
instance instDecidableRelTreeD22Adj : DecidableRel treeD22.Adj :=
  inferInstanceAs (DecidableRel (boolSymGraph _ _ _).Adj)

lemma isSubgraphOf_iso_left {V W U : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {H : SimpleGraph U} (e : G ≃g G') (h : IsSubgraphOf G' H) : IsSubgraphOf G H := by
  obtain ⟨f, hinj, hadj⟩ := h
  exact ⟨f ∘ e, hinj.comp e.injective, fun u v huv ↦ hadj (e.map_adj_iff.mpr huv)⟩

lemma isSubgraphOf_pathGraph_le {m n : ℕ} (hmn : m ≤ n) :
    IsSubgraphOf (pathGraph m) (pathGraph n) :=
  ⟨fun i ↦ ⟨i.val, i.isLt.trans_le hmn⟩,
    fun _ _ h ↦ Fin.ext (Fin.mk.inj h), fun _ _ h ↦ by
      rw [pathGraph_adj] at h ⊢; exact h⟩

lemma isSubgraphOf_treeS112 : IsSubgraphOf treeS112 treeG3 := by
  refine ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h), ?_⟩
  decide

lemma isSubgraphOf_refl {V : Type*} (G : SimpleGraph V) : IsSubgraphOf G G :=
  ⟨id, Function.injective_id, fun _ _ h ↦ h⟩

lemma not_isSubgraphOf_treeS113_pathGraph : ¬ IsSubgraphOf treeS113 (pathGraph 6) := by
  rintro ⟨f, hinj, hadj⟩
  have h1 : (pathGraph 6).Adj (f 0) (f 1) := hadj (by decide)
  have h2 : (pathGraph 6).Adj (f 0) (f 2) := hadj (by decide)
  have h3 : (pathGraph 6).Adj (f 0) (f 3) := hadj (by decide)
  rw [pathGraph_adj] at h1 h2 h3
  have h12 := Fin.val_ne_of_ne (hinj.ne (by decide : (1 : Fin 6) ≠ 2))
  have h13 := Fin.val_ne_of_ne (hinj.ne (by decide : (1 : Fin 6) ≠ 3))
  have h23 := Fin.val_ne_of_ne (hinj.ne (by decide : (2 : Fin 6) ≠ 3))
  omega

lemma not_isSubgraphOf_treeD22_pathGraph : ¬ IsSubgraphOf treeD22 (pathGraph 6) := by
  rintro ⟨f, hinj, hadj⟩
  have h1 : (pathGraph 6).Adj (f 0) (f 1) := hadj (by decide)
  have h2 : (pathGraph 6).Adj (f 0) (f 2) := hadj (by decide)
  have h3 : (pathGraph 6).Adj (f 0) (f 3) := hadj (by decide)
  rw [pathGraph_adj] at h1 h2 h3
  have h12 := Fin.val_ne_of_ne (hinj.ne (by decide : (1 : Fin 6) ≠ 2))
  have h13 := Fin.val_ne_of_ne (hinj.ne (by decide : (1 : Fin 6) ≠ 3))
  have h23 := Fin.val_ne_of_ne (hinj.ne (by decide : (2 : Fin 6) ≠ 3))
  omega

private lemma treeG3_deg3_eq_zero (u : Fin 6)
    (hu : ∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      treeG3.Adj u a ∧ treeG3.Adj u b ∧ treeG3.Adj u c) : u = 0 := by
  revert u hu
  decide

lemma not_isSubgraphOf_treeS113_treeG3 : ¬ IsSubgraphOf treeS113 treeG3 := by
  rintro ⟨f, hinj, hadj⟩
  have hf0 : f 0 = 0 := treeG3_deg3_eq_zero (f 0) ⟨f 1, f 2, f 3,
    hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    hadj (by decide), hadj (by decide), hadj (by decide)⟩
  have h01 : treeG3.Adj 0 (f 1) := hf0 ▸ hadj (by decide)
  have h14 : treeG3.Adj (f 1) (f 4) := hadj (by decide)
  have h45 : treeG3.Adj (f 4) (f 5) := hadj (by decide)
  have hne01 : f 1 ≠ 0 := hf0 ▸ hinj.ne (by decide)
  have hne04 : f 4 ≠ 0 := hf0 ▸ hinj.ne (by decide)
  have hne05 : f 5 ≠ 0 := hf0 ▸ hinj.ne (by decide)
  have hne14 : f 1 ≠ f 4 := hinj.ne (by decide)
  have hne15 : f 1 ≠ f 5 := hinj.ne (by decide)
  have hne45 : f 4 ≠ f 5 := hinj.ne (by decide)
  revert h01 h14 h45 hne01 hne04 hne05 hne14 hne15 hne45
  generalize f 1 = a; generalize f 4 = b; generalize f 5 = c
  decide +revert

lemma not_isSubgraphOf_treeD22_treeG3 : ¬ IsSubgraphOf treeD22 treeG3 := by
  rintro ⟨f, hinj, hadj⟩
  have hf0 : f 0 = 0 := treeG3_deg3_eq_zero (f 0) ⟨f 1, f 2, f 3,
    hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    hadj (by decide), hadj (by decide), hadj (by decide)⟩
  have hf3 : f 3 = 0 := treeG3_deg3_eq_zero (f 3) ⟨f 0, f 4, f 5,
    hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    hadj (by decide), hadj (by decide), hadj (by decide)⟩
  exact absurd (hf0.trans hf3.symm) (hinj.ne (by decide))

private lemma sInf_image_add_one' (S : Set ℕ∞) : sInf ((· + 1) '' S) = sInf S + 1 := by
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

private lemma edist_corona_inr_unit_eq_add_one {V : Type*} (G : SimpleGraph V) (v : V)
    {q : V ⊕ (V × Unit)} (hq : q ≠ .inr (v, ())) :
    (G.corona (⊥ : SimpleGraph Unit)).edist (.inr (v, ())) q =
      (G.corona (⊥ : SimpleGraph Unit)).edist (.inl v) q + 1 := by
  let H := G.corona (⊥ : SimpleGraph Unit)
  refine le_antisymm ?_ (le_iInf fun p ↦ ?_)
  · calc H.edist (.inr (v, ())) q
        ≤ H.edist (.inr (v, ())) (.inl v) + H.edist (.inl v) q := H.edist_triangle
      _ = 1 + H.edist (.inl v) q := by
          rw [edist_eq_one_iff_adj.mpr (corona_adj_inr_inl.mpr rfl)]
      _ = H.edist (.inl v) q + 1 := add_comm _ _
  · cases p with
    | nil => exact absurd rfl hq
    | @cons _ y _ hvy p' =>
      have hy : y = .inl v := by
        rcases y with y | ⟨y, ⟨⟩⟩
        · exact congrArg Sum.inl (corona_adj_inr_inl.mp hvy).symm
        · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hvy; simp at hbot
      subst hy
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      exact add_le_add (edist_le p') le_rfl

private lemma colorClassEDist_corona_inr_unit_eq_add_one {V α : Type*} (G : SimpleGraph V)
    {c : V ⊕ (V × Unit) → α} (v : V) {a : α} (hne : c (.inr (v, ())) ≠ a) :
    (G.corona (⊥ : SimpleGraph Unit)).colorClassEDist c (.inr (v, ())) a =
      (G.corona (⊥ : SimpleGraph Unit)).colorClassEDist c (.inl v) a + 1 := by
  let H := G.corona (⊥ : SimpleGraph Unit)
  rw [colorClassEDist_def, colorClassEDist_def, ← sInf_image_add_one']
  congr 1; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hcq, rfl⟩
    have hq : q ≠ .inr (v, ()) := fun h ↦ hne (h ▸ hcq)
    exact ⟨H.edist (.inl v) q, ⟨q, hcq, rfl⟩, (edist_corona_inr_unit_eq_add_one G v hq).symm⟩
  · rintro ⟨_, ⟨q, hcq, rfl⟩, rfl⟩
    have hq : q ≠ .inr (v, ()) := fun h ↦ hne (h ▸ hcq)
    exact ⟨q, hcq, edist_corona_inr_unit_eq_add_one G v hq⟩

private lemma enat_sInf_mem {S : Set ℕ∞} (htop : sInf S ≠ ⊤) :
    sInf S ∈ S := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hn]
  by_contra hnot
  have hle : ((n : ℕ∞) + 1) ≤ sInf S := by
    refine le_sInf fun x hx ↦ ?_
    have hle_x : (n : ℕ∞) ≤ x := hn.symm ▸ sInf_le hx
    have hlt_x : (n : ℕ∞) < x := lt_of_le_of_ne hle_x (fun heq ↦ hnot (heq ▸ hx))
    exact Order.add_one_le_of_lt hlt_x
  rw [← hn] at hle
  have : (n : ℕ) + 1 ≤ n := by exact_mod_cast hle
  omega

private lemma edist_corona_bot_unit_le_two {V : Type*} {G : SimpleGraph V}
    (hG_no_iso : ∀ u : V, ∃ v : V, G.Adj u v) {c : V ⊕ (V × Unit) → Fin 3}
    (hc : (G.corona (⊥ : SimpleGraph Unit)).IsLocatingColoring c) (u : V) :
    ∀ a : Fin 3, (G.corona (⊥ : SimpleGraph Unit)).colorClassEDist c (.inl u) a ≤ 2 := by
  let H := G.corona (⊥ : SimpleGraph Unit)
  intro a
  by_cases ha0 : a = c (.inl u)
  · subst ha0; simp
  by_cases ha1 : a = c (.inr (u, ()))
  · subst ha1
    have h1 : H.colorClassEDist c (.inl u) (c (.inr (u, ()))) = 1 :=
      colorClassEDist_eq_one_of_adj (G := H) (u := .inr (u, ()))
        (corona_adj_inl_inr.mpr rfl) rfl (fun h ↦ ha0 h.symm)
    exact h1.le.trans (by decide)
  by_contra! hgt2
  have hle_three : (3 : ℕ∞) ≤ H.colorClassEDist c (.inl u) a := Order.add_one_le_of_lt hgt2
  have hcase_top_or_fin :
      (H.colorClassEDist c (.inl u) a = ⊤) ∨
        ∃ d : ℕ, 3 ≤ d ∧ H.colorClassEDist c (.inl u) a = d := by
    cases h : H.colorClassEDist c (.inl u) a with
    | top => exact Or.inl rfl
    | coe d => rw [h] at hle_three; exact Or.inr ⟨d, Nat.cast_le.mp hle_three, rfl⟩
  have hleaf_eq : ∀ v : V, G.Adj u v →
      c (.inl v) = c (.inr (u, ())) ∧ c (.inr (v, ())) = c (.inl u) := by
    intro v huv
    have huvH : H.Adj (.inl u) (.inl v) := corona_adj_inl_inl.mpr huv
    have hcv_ne_u : c (.inl v) ≠ c (.inl u) := (hc.isProperColoring huvH).symm
    have hcv_ne_a : c (.inl v) ≠ a := fun hca ↦
      absurd (hle_three.trans ((colorClassEDist_le_edist hca).trans_eq
        (edist_eq_one_iff_adj.mpr huvH))) (by decide)
    have h0u_ne : c (.inl u) ≠ c (.inr (u, ())) :=
      hc.isProperColoring (corona_adj_inl_inr.mpr rfl)
    have hcv_eq : c (.inl v) = c (.inr (u, ())) := by
      have := (c (.inl v)).isLt; have := (c (.inl u)).isLt
      have := (c (.inr (u, ()))).isLt; have := a.isLt
      have h1 := Fin.val_ne_of_ne hcv_ne_u; have h2 := Fin.val_ne_of_ne hcv_ne_a
      have h3 := Fin.val_ne_of_ne ha0; have h4 := Fin.val_ne_of_ne ha1
      have h5 := Fin.val_ne_of_ne h0u_ne
      exact Fin.ext (by omega)
    have hvv' : H.Adj (.inl v) (.inr (v, ())) := corona_adj_inl_inr.mpr rfl
    have hcv'_ne_v : c (.inr (v, ())) ≠ c (.inl v) := (hc.isProperColoring hvv').symm
    have hcv'_ne_a : c (.inr (v, ())) ≠ a := fun hca ↦ by
      have hle2 : H.colorClassEDist c (.inl u) a ≤ 2 := by
        calc H.colorClassEDist c (.inl u) a
            ≤ H.edist (.inl u) (.inr (v, ())) := colorClassEDist_le_edist hca
          _ ≤ H.edist (.inl u) (.inl v) + H.edist (.inl v) (.inr (v, ())) := H.edist_triangle
          _ = 1 + 1 := by rw [edist_eq_one_iff_adj.mpr huvH, edist_eq_one_iff_adj.mpr hvv']
          _ = 2 := by rfl
      exact hgt2.not_ge hle2
    have hcv'_eq : c (.inr (v, ())) = c (.inl u) := by
      have := (c (.inr (v, ()))).isLt; have := (c (.inl u)).isLt
      have := (c (.inr (u, ()))).isLt; have := a.isLt
      have h1 := Fin.val_ne_of_ne (hcv_eq ▸ hcv'_ne_v : c (.inr (v, ())) ≠ c (.inr (u, ())))
      have h2 := Fin.val_ne_of_ne hcv'_ne_a
      have h3 := Fin.val_ne_of_ne ha0; have h4 := Fin.val_ne_of_ne ha1
      have h5 := Fin.val_ne_of_ne h0u_ne
      exact Fin.ext (by omega)
    exact ⟨hcv_eq, hcv'_eq⟩
  have hnot_eq : ∀ v : V, G.Adj u v →
      H.colorClassEDist c (.inl u) a ≠ H.colorClassEDist c (.inr (v, ())) a := by
    intro v huv heq_a
    obtain ⟨hcv_eq, hcv'_eq⟩ := hleaf_eq v huv
    apply (Sum.inl_ne_inr : (.inl u : V ⊕ (V × Unit)) ≠ .inr (v, ()))
    refine hc.injective_colorCode (funext fun b ↦ ?_)
    have hcas : b = c (.inl u) ∨ b = c (.inr (u, ())) ∨ b = a := by
      have := b.isLt; have := (c (.inl u)).isLt
      have := (c (.inr (u, ()))).isLt; have := a.isLt
      have h1 := Fin.val_ne_of_ne ha0; have h2 := Fin.val_ne_of_ne ha1
      have h3 : (c (.inl u)).val ≠ (c (.inr (u, ()))).val :=
        Fin.val_ne_of_ne (hc.isProperColoring (corona_adj_inl_inr.mpr rfl))
      have h4 : b.val = (c (.inl u)).val ∨ b.val = (c (.inr (u, ()))).val ∨ b.val = a.val := by
        omega
      exact h4.imp Fin.ext (Or.imp Fin.ext Fin.ext)
    rcases hcas with rfl | rfl | rfl
    · rw [colorCode_apply, colorCode_apply, colorClassEDist_self, ← hcv'_eq, colorClassEDist_self]
    · have h0u : c (.inl u) ≠ c (.inr (u, ())) :=
        hc.isProperColoring (corona_adj_inl_inr.mpr rfl)
      have hL : H.colorClassEDist c (.inl u) (c (.inr (u, ()))) = 1 :=
        colorClassEDist_eq_one_of_adj (G := H) (u := .inr (u, ()))
          (corona_adj_inl_inr.mpr rfl) rfl h0u
      have hR : H.colorClassEDist c (.inr (v, ())) (c (.inr (u, ()))) = 1 :=
        colorClassEDist_eq_one_of_adj (G := H) (u := .inl v)
          (corona_adj_inr_inl.mpr rfl) hcv_eq (by rw [hcv'_eq]; exact h0u)
      rw [colorCode_apply, colorCode_apply, hL, hR]
    · rw [colorCode_apply, colorCode_apply, heq_a]
  rcases hcase_top_or_fin with htop | ⟨d, hd3, hd_eq⟩
  · obtain ⟨v, huv⟩ := hG_no_iso u
    have htop_v : H.colorClassEDist c (.inr (v, ())) a = ⊤ := by
      by_contra hntop
      have hntop' : H.colorClassEDist c (.inr (v, ())) a < ⊤ := lt_top_iff_ne_top.mpr hntop
      rw [colorClassEDist_def] at hntop
      obtain ⟨z, hcz, hzeq⟩ := enat_sInf_mem hntop
      have hz_lt : H.edist (.inr (v, ())) z < ⊤ := hzeq ▸ hntop'
      have hreach : H.Reachable (.inl u) z :=
        (Adj.reachable (corona_adj_inl_inl.mpr huv)).trans <|
          (Adj.reachable (corona_adj_inl_inr.mpr rfl)).trans
            (edist_ne_top_iff_reachable.mp hz_lt.ne)
      have hlt : H.colorClassEDist c (.inl u) a < ⊤ :=
        (colorClassEDist_le_edist hcz).trans_lt
          (lt_top_iff_ne_top.mpr (edist_ne_top_iff_reachable.mpr hreach))
      rw [htop] at hlt
      exact lt_irrefl (⊤ : ℕ∞) hlt
    exact hnot_eq v huv (htop.trans htop_v.symm)
  · have hmem : (d : ℕ∞) ∈ H.edist (.inl u) '' {z | c z = a} := by
      rw [← hd_eq, colorClassEDist_def]
      exact enat_sInf_mem (by rw [← colorClassEDist_def, hd_eq]; exact ENat.natCast_ne_top _)
    obtain ⟨z, hcz, hed⟩ := hmem
    obtain ⟨p, hp_len⟩ := exists_walk_of_edist_eq_coe hed
    cases p with
    | nil => rw [Walk.length_nil] at hp_len; omega
    | @cons _ w _ huw p' =>
      have hw_inl : ∃ v : V, w = Sum.inl v ∧ G.Adj u v := by
        rcases w with v | ⟨u', ⟨⟩⟩
        · exact ⟨v, rfl, corona_adj_inl_inl.mp huw⟩
        · obtain rfl : u = u' := corona_adj_inl_inr.mp huw
          exfalso
          cases p' with
          | nil => exact ha1 hcz.symm
          | @cons _ y _ hwy p'' =>
            have hy : y = Sum.inl u := by
              rcases y with y | ⟨y, ⟨⟩⟩
              · exact congrArg Sum.inl (corona_adj_inr_inl.mp hwy).symm
              · obtain ⟨_, hbot⟩ := corona_adj_inr_inr.mp hwy; simp at hbot
            subst hy
            have hed' : (d : ℕ∞) ≤ (p''.length : ℕ∞) := hed ▸ edist_le p''
            simp only [Walk.length_cons, Nat.cast_le] at hp_len hed'
            omega
      obtain ⟨v, rfl, huv⟩ := hw_inl
      have hv_le : H.colorClassEDist c (.inl v) a ≤ ((d - 1 : ℕ) : ℕ∞) := by
        calc H.colorClassEDist c (.inl v) a
            ≤ H.edist (.inl v) z := colorClassEDist_le_edist hcz
          _ ≤ p'.length := edist_le p'
          _ = ((d - 1 : ℕ) : ℕ∞) := by
              simp only [Walk.length_cons] at hp_len
              exact congrArg Nat.cast (by omega)
      have hv_ge : ((d - 1 : ℕ) : ℕ∞) ≤ H.colorClassEDist c (.inl v) a := by
        refine le_sInf ?_
        rintro _ ⟨q, hcq, rfl⟩
        have htri : (d : ℕ∞) ≤ 1 + H.edist (.inl v) q := by
          calc (d : ℕ∞) = H.colorClassEDist c (.inl u) a := hd_eq.symm
            _ ≤ H.edist (.inl u) q := colorClassEDist_le_edist hcq
            _ ≤ H.edist (.inl u) (.inl v) + H.edist (.inl v) q := H.edist_triangle
            _ = 1 + H.edist (.inl v) q := by
                rw [edist_eq_one_iff_adj.mpr (corona_adj_inl_inl.mpr huv)]
        cases hqv : H.edist (.inl v) q with
        | top => simp
        | coe m =>
          rw [hqv] at htri
          have : d ≤ 1 + m := by exact_mod_cast htri
          exact_mod_cast (by omega : d - 1 ≤ m)
      have hv_eq : H.colorClassEDist c (.inl v) a = ((d - 1 : ℕ) : ℕ∞) :=
        le_antisymm hv_le hv_ge
      have hv'_eq : H.colorClassEDist c (.inr (v, ())) a = (d : ℕ∞) := by
        rw [colorClassEDist_corona_inr_unit_eq_add_one G v (by
          rw [(hleaf_eq v huv).2]; exact Ne.symm ha0), hv_eq]
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)
      exact hnot_eq v huv (hd_eq.trans hv'_eq.symm)

lemma card_le_six_of_locatingColorable_corona_bot_unit {V : Type*}
    {G : SimpleGraph V} (hG : ∀ u : V, ∃ v : V, G.Adj u v)
    (hloc : (G.corona (⊥ : SimpleGraph Unit)).LocatingColorable 3) : Nat.card V ≤ 6 := by
  classical
  let H := G.corona (⊥ : SimpleGraph Unit)
  obtain ⟨c, hc⟩ := hloc
  let gamma : V → Fin 3 := fun u ↦
    ⟨3 - (c (.inl u)).val - (c (.inr (u, ()))).val, by
      have ha := (c (.inl u)).isLt
      have hb := (c (.inr (u, ()))).isLt
      have hne := Fin.val_ne_of_ne (hc.isProperColoring
        (corona_adj_inl_inr.mpr rfl : H.Adj (.inl u) (.inr (u, ()))))
      omega⟩
  have hgamma_ne1 : ∀ u, gamma u ≠ c (.inl u) := fun u h ↦ by
    have hne := hc.isProperColoring (corona_adj_inl_inr.mpr rfl : H.Adj (.inl u) (.inr (u, ())))
    have hv := congrArg Fin.val h; dsimp [gamma] at hv
    have ha := (c (.inl u)).isLt; have hb := (c (.inr (u, ()))).isLt
    have hvn := Fin.val_ne_of_ne hne
    omega
  have hgamma_ne2 : ∀ u, gamma u ≠ c (.inr (u, ())) := fun u h ↦ by
    have hne := hc.isProperColoring (corona_adj_inl_inr.mpr rfl : H.Adj (.inl u) (.inr (u, ())))
    have hv := congrArg Fin.val h; dsimp [gamma] at hv
    have ha := (c (.inl u)).isLt; have hb := (c (.inr (u, ()))).isLt
    have hvn := Fin.val_ne_of_ne hne
    omega
  let witness : V → V ⊕ (V × Unit) := fun u ↦
    if H.colorClassEDist c (.inl u) (gamma u) = 1 then .inr (u, ()) else .inl u
  have hwit_inj : Function.Injective witness := fun u v huv ↦ by
    dsimp only [witness] at huv
    split_ifs at huv <;> simp_all
  let phi : V → {p : Fin 3 × Fin 3 // p.1 ≠ p.2} := fun u ↦
    if H.colorClassEDist c (.inl u) (gamma u) = 1 then
      ⟨(c (.inr (u, ())), c (.inl u)),
        (hc.isProperColoring (corona_adj_inl_inr.mpr rfl)).symm⟩
    else
      ⟨(c (.inl u), c (.inr (u, ()))),
        hc.isProperColoring (corona_adj_inl_inr.mpr rfl)⟩
  have hphi_inj : Function.Injective phi := fun u v huv ↦ by
    apply hwit_inj
    refine hc.injective_colorCode (funext fun a ↦ ?_)
    have hpair : (phi u).1 = (phi v).1 := congrArg Subtype.val huv
    have h0_1 : ∀ w, H.colorClassEDist c (witness w) (phi w).1.1 = 0 := fun w ↦ by
      dsimp only [witness, phi]
      split_ifs <;> simp [colorClassEDist_self]
    have h1_1 : ∀ w, H.colorClassEDist c (witness w) (phi w).1.2 = 1 := fun w ↦ by
      dsimp only [witness, phi]
      split_ifs with hw
      · exact colorClassEDist_eq_one_of_adj (corona_adj_inr_inl.mpr rfl) rfl
          (hc.isProperColoring (corona_adj_inl_inr.mpr rfl)).symm
      · exact colorClassEDist_eq_one_of_adj (corona_adj_inl_inr.mpr rfl) rfl
          (hc.isProperColoring (corona_adj_inl_inr.mpr rfl))
    have h2_1 : ∀ w, H.colorClassEDist c (witness w) (gamma w) = 2 := fun w ↦ by
      dsimp only [witness]
      split_ifs with hw
      · rw [colorClassEDist_corona_inr_unit_eq_add_one G w (hgamma_ne2 w).symm, hw]; rfl
      · have hle2 := edist_corona_bot_unit_le_two hG hc w (gamma w)
        have hge1 := one_le_colorClassEDist_of_ne (G := H) (hgamma_ne1 w).symm
        rcases eq_or_lt_of_le hge1 with h1 | hgt1
        · exact absurd h1.symm hw
        · exact le_antisymm hle2 (Order.add_one_le_of_lt hgt1)
    have hsum_w : ∀ w, (phi w).1.1.val + (phi w).1.2.val + (gamma w).val = 3 := fun w ↦ by
      dsimp only [phi, gamma]
      have ha := (c (.inl w)).isLt; have hb := (c (.inr (w, ()))).isLt
      have hvn := Fin.val_ne_of_ne
        (hc.isProperColoring (corona_adj_inl_inr.mpr rfl : H.Adj (.inl w) (.inr (w, ()))))
      split_ifs <;> dsimp <;> omega
    have hgamma_eq : gamma u = gamma v := by
      have hphi1 := congrArg (fun p : Fin 3 × Fin 3 ↦ p.1.val) hpair
      have hphi2 := congrArg (fun p : Fin 3 × Fin 3 ↦ p.2.val) hpair
      have hu3 := hsum_w u; have hv3 := hsum_w v
      exact Fin.ext (by omega)
    have hcas : a = (phi u).1.1 ∨ a = (phi u).1.2 ∨ a = gamma u := by
      have ha := a.isLt; have h1 := (phi u).1.1.isLt; have h2 := (phi u).1.2.isLt
      have h3 := (gamma u).isLt
      have hne12 : (phi u).1.1.val ≠ (phi u).1.2.val := Fin.val_ne_of_ne (phi u).2
      have hsum := hsum_w u
      have h4 : a.val = (phi u).1.1.val ∨ a.val = (phi u).1.2.val ∨ a.val = (gamma u).val := by
        omega
      exact h4.imp Fin.ext (Or.imp Fin.ext Fin.ext)
    rcases hcas with rfl | rfl | rfl
    · rw [colorCode_apply, colorCode_apply, h0_1 u, hpair, h0_1 v]
    · rw [colorCode_apply, colorCode_apply, h1_1 u, hpair, h1_1 v]
    · rw [colorCode_apply, colorCode_apply, h2_1 u, hgamma_eq, h2_1 v]
  have hle := Nat.card_le_card_of_injective phi hphi_inj
  have hcardP : Nat.card {p : Fin 3 × Fin 3 // p.1 ≠ p.2} = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  exact hle.trans_eq hcardP

/-! #### Bounded-Distance Verification for Small `T ⊙ K_1` -/

private def d3Code {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Fin 3) (x : V) (a : Fin 3) : Fin 5 :=
  if c x = a then 0
  else if ∃ y : V, G.Adj x y ∧ c y = a then 1
  else if ∃ y z : V, G.Adj x y ∧ G.Adj y z ∧ c z = a then 2
  else if ∃ y z w : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj z w ∧ c w = a then 3
  else 4

private lemma colorClassEDist_eq_d3Code_of_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Fin 3} (x : V) (a : Fin 3)
    (hle : (d3Code G c x a).val ≤ 3) :
    G.colorClassEDist c x a = ((d3Code G c x a).val : ℕ∞) := by
  revert hle
  dsimp only [d3Code]
  split_ifs with h0 h1 h2 h3 <;> intro hle
  · subst h0; simp
  · obtain ⟨y, hxy, hya⟩ := h1
    exact colorClassEDist_eq_one_of_adj hxy hya h0
  · obtain ⟨y, z, hxy, hyz, hza⟩ := h2
    have hgt1 : 1 < G.colorClassEDist c x a :=
      one_lt_colorClassEDist_of_not_adj h0 fun w hw hwa ↦ h1 ⟨w, hw, hwa⟩
    have hle2 : G.colorClassEDist c x a ≤ 2 :=
      (colorClassEDist_le_edist hza).trans (G.edist_triangle.trans (by
        rw [edist_eq_one_iff_adj.mpr hxy, edist_eq_one_iff_adj.mpr hyz]; rfl))
    exact le_antisymm hle2 (Order.add_one_le_of_lt hgt1)
  · obtain ⟨y, z, w, hxy, hyz, hzw, hwa⟩ := h3
    have hge3 : (3 : ℕ∞) ≤ G.colorClassEDist c x a := by
      refine le_sInf ?_
      rintro _ ⟨q, hqa, rfl⟩
      by_contra! hlt3
      have hle2 : G.edist x q ≤ 2 := by
        cases hq : G.edist x q with
        | top => rw [hq] at hlt3; exact absurd hlt3 (by decide)
        | coe d =>
          rw [hq] at hlt3
          have : d < 3 := by exact_mod_cast hlt3
          exact_mod_cast (by omega : d ≤ 2)
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (by
        intro htop; rw [htop] at hle2; exact absurd hle2 (by decide))
      have hlen : p.length ≤ 2 := by exact_mod_cast hp.symm ▸ hle2
      cases p with
      | nil => exact h0 hqa
      | cons hxy' p' =>
        cases p' with
        | nil => exact h1 ⟨_, hxy', hqa⟩
        | cons hyz' p'' =>
          cases p'' with
          | nil => exact h2 ⟨_, _, hxy', hyz', hqa⟩
          | cons _ _ => simp only [Walk.length_cons] at hlen; omega
    have hle3 : G.colorClassEDist c x a ≤ 3 := by
      calc G.colorClassEDist c x a
          ≤ G.edist x w := colorClassEDist_le_edist hwa
        _ ≤ G.edist x y + (G.edist y z + G.edist z w) :=
            G.edist_triangle.trans (add_le_add le_rfl G.edist_triangle)
        _ = 1 + (1 + 1) := by
            rw [edist_eq_one_iff_adj.mpr hxy, edist_eq_one_iff_adj.mpr hyz,
              edist_eq_one_iff_adj.mpr hzw]
        _ = 3 := by rfl
    exact le_antisymm hle3 hge3
  · exfalso; exact absurd hle (by decide)

private lemma locatingColorable_corona_bot_of_d3Code {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (c : Fin n ⊕ (Fin n × Unit) → Fin 3)
    (hprop : (G.corona (⊥ : SimpleGraph Unit)).IsProperColoring c)
    (hbound : ∀ x a, (d3Code (G.corona (⊥ : SimpleGraph Unit)) c x a).val ≤ 3)
    (hinj : ∀ x y, x ≠ y →
      d3Code (G.corona (⊥ : SimpleGraph Unit)) c x ≠
        d3Code (G.corona (⊥ : SimpleGraph Unit)) c y) :
    (G.corona (⊥ : SimpleGraph Unit)).LocatingColorable 3 := by
  refine ⟨c, hprop, fun x y hxy ↦ by_contra fun hne ↦ hinj x y hne (funext fun a ↦ Fin.ext ?_)⟩
  have hcon := congrFun hxy a
  rw [colorCode_apply, colorCode_apply, colorClassEDist_eq_d3Code_of_le x a (hbound x a),
    colorClassEDist_eq_d3Code_of_le y a (hbound y a)] at hcon
  exact_mod_cast hcon

lemma locatingColorable_pathGraph_three_corona :
    ((pathGraph 3).corona (⊥ : SimpleGraph Unit)).LocatingColorable 3 := by
  let c : Fin 3 ⊕ (Fin 3 × Unit) → Fin 3
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 0
    | .inr (0, ()) => 1 | .inr (1, ()) => 2 | .inr (2, ()) => 2
  exact locatingColorable_corona_bot_of_d3Code c (fun x y h ↦ by revert x y h; decide)
    (by decide) (by decide)

lemma locatingColorable_pathGraph_four_corona :
    ((pathGraph 4).corona (⊥ : SimpleGraph Unit)).LocatingColorable 3 := by
  let c : Fin 4 ⊕ (Fin 4 × Unit) → Fin 3
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 0 | .inl 3 => 1
    | .inr (0, ()) => 1 | .inr (1, ()) => 2 | .inr (2, ()) => 2 | .inr (3, ()) => 0
  exact locatingColorable_corona_bot_of_d3Code c (fun x y h ↦ by revert x y h; decide)
    (by decide) (by decide)

lemma locatingColorable_pathGraph_five_corona :
    ((pathGraph 5).corona (⊥ : SimpleGraph Unit)).LocatingColorable 3 := by
  let c : Fin 5 ⊕ (Fin 5 × Unit) → Fin 3
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 0 | .inl 3 => 1 | .inl 4 => 2
    | .inr (0, ()) => 2 | .inr (1, ()) => 0 | .inr (2, ()) => 1 | .inr (3, ()) => 2
    | .inr (4, ()) => 0
  exact locatingColorable_corona_bot_of_d3Code c (fun x y h ↦ by revert x y h; decide)
    (by decide) (by decide)

lemma locatingColorable_treeS112_corona :
    (treeS112.corona (⊥ : SimpleGraph Unit)).LocatingColorable 3 := by
  let c : Fin 5 ⊕ (Fin 5 × Unit) → Fin 3
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 1 | .inl 3 => 2 | .inl 4 => 0
    | .inr (0, ()) => 2 | .inr (1, ()) => 2 | .inr (2, ()) => 0 | .inr (3, ()) => 1
    | .inr (4, ()) => 1
  exact locatingColorable_corona_bot_of_d3Code c (fun x y h ↦ by revert x y h; decide)
    (by decide) (by decide)

lemma locatingColorable_pathGraph_six_corona :
    ((pathGraph 6).corona (⊥ : SimpleGraph Unit)).LocatingColorable 3 := by
  let c : Fin 6 ⊕ (Fin 6 × Unit) → Fin 3
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 0 | .inl 3 => 1 | .inl 4 => 2 | .inl 5 => 0
    | .inr (0, ()) => 2 | .inr (1, ()) => 0 | .inr (2, ()) => 1 | .inr (3, ()) => 2
    | .inr (4, ()) => 1 | .inr (5, ()) => 2
  exact locatingColorable_corona_bot_of_d3Code c (fun x y h ↦ by revert x y h; decide)
    (by decide) (by decide)

lemma locatingColorable_treeG3_corona :
    (treeG3.corona (⊥ : SimpleGraph Unit)).LocatingColorable 3 := by
  let c : Fin 6 ⊕ (Fin 6 × Unit) → Fin 3
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 1 | .inl 4 => 0 | .inl 5 => 0
    | .inr (0, ()) => 2 | .inr (1, ()) => 2 | .inr (2, ()) => 1 | .inr (3, ()) => 0
    | .inr (4, ()) => 1 | .inr (5, ()) => 2
  exact locatingColorable_corona_bot_of_d3Code c (fun x y h ↦ by revert x y h; decide)
    (by decide) (by decide)

private lemma exists_perm_fin3_eq_zero_one {a b : Fin 3} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 3), σ a = 0 ∧ σ b = 1 := by
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | exact ⟨Equiv.refl _, rfl, rfl⟩
    | exact ⟨Equiv.swap 1 2, by decide, by decide⟩
    | exact ⟨Equiv.swap 0 1, by decide, by decide⟩
    | exact ⟨Equiv.swap 0 2, by decide, by decide⟩
    | exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), by decide, by decide⟩
    | exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 2), by decide, by decide⟩

private def tuple6Bit (b : Bool × Bool × Bool × Bool × Bool × Bool) : Fin 6 → Bool
  | 0 => b.1 | 1 => b.2.1 | 2 => b.2.2.1 | 3 => b.2.2.2.1 | 4 => b.2.2.2.2.1 | 5 => b.2.2.2.2.2

private def leafColOf (cBase : Fin 6 → Fin 3)
    (b : Bool × Bool × Bool × Bool × Bool × Bool) (u : Fin 6) : Fin 3 :=
  let bit := tuple6Bit b u
  if cBase u = 0 then (if bit then 1 else 2)
  else if cBase u = 1 then (if bit then 0 else 2)
  else (if bit then 0 else 1)

private def mkCoronaCol6 (cBase : Fin 6 → Fin 3)
    (b : Bool × Bool × Bool × Bool × Bool × Bool) : Fin 6 ⊕ (Fin 6 × Unit) → Fin 3
  | .inl u => cBase u
  | .inr (u, ()) => leafColOf cBase b u

private lemma exists_mkCoronaCol6 {G : SimpleGraph (Fin 6)}
    {c : Fin 6 ⊕ (Fin 6 × Unit) → Fin 3}
    (hprop : (G.corona (⊥ : SimpleGraph Unit)).IsProperColoring c) :
    ∃ b : Bool × Bool × Bool × Bool × Bool × Bool,
      ∀ x, c x = mkCoronaCol6 (fun u ↦ c (.inl u)) b x := by
  let f : Fin 6 → Bool := fun u ↦
    if c (.inl u) = 0 then decide (c (.inr (u, ())) = 1)
    else decide (c (.inr (u, ())) = 0)
  have hbit : ∀ u : Fin 6, tuple6Bit (f 0, f 1, f 2, f 3, f 4, f 5) u = f u := by
    intro u; fin_cases u <;> rfl
  have h_cases : ∀ a b : Fin 3, a ≠ b →
      b = (if a = 0 then (if decide (b = 1) then 1 else 2)
        else if a = 1 then (if decide (b = 0) then 0 else 2)
        else (if decide (b = 0) then 0 else 1)) := by
    decide
  refine ⟨(f 0, f 1, f 2, f 3, f 4, f 5), fun x ↦ ?_⟩
  rcases x with u | ⟨u, ⟨⟩⟩
  · rfl
  · have hne := hprop (corona_adj_inl_inr.mpr rfl :
      (G.corona (⊥ : SimpleGraph Unit)).Adj (.inl u) (.inr (u, ())))
    dsimp only [mkCoronaCol6, leafColOf]
    rw [hbit u]
    dsimp only [f]
    by_cases h0 : c (.inl u) = 0
    · simpa [h0] using h_cases (c (.inl u)) (c (.inr (u, ()))) hne
    · simpa [h0] using h_cases (c (.inl u)) (c (.inr (u, ()))) hne

private def fastCodeFin6 (nbrs : Fin 6 → List (Fin 6)) (cBase leaf : Fin 6 → Fin 3)
    (v : Fin 6) (k : Fin 3) : Fin 4 :=
  if cBase v = k then 0
  else if leaf v = k then 1
  else if (nbrs v).any fun w ↦ cBase w == k then 1
  else 2

private def fastLeafCodeFin6 (nbrs : Fin 6 → List (Fin 6)) (cBase leaf : Fin 6 → Fin 3)
    (v : Fin 6) (k : Fin 3) : Fin 4 :=
  if leaf v = k then 0
  else if cBase v = k then 1
  else (fastCodeFin6 nbrs cBase leaf v k) + 1

private def fastCoronaVec6 (nbrs : Fin 6 → List (Fin 6)) (cBase : Fin 6 → Fin 3)
    (b : Bool × Bool × Bool × Bool × Bool × Bool) (x : Fin 6 ⊕ (Fin 6 × Unit)) :
    Fin 4 × Fin 4 × Fin 4 :=
  let leaf := leafColOf cBase b
  match x with
  | .inl v => (fastCodeFin6 nbrs cBase leaf v 0, fastCodeFin6 nbrs cBase leaf v 1,
      fastCodeFin6 nbrs cBase leaf v 2)
  | .inr (v, ()) => (fastLeafCodeFin6 nbrs cBase leaf v 0,
      fastLeafCodeFin6 nbrs cBase leaf v 1, fastLeafCodeFin6 nbrs cBase leaf v 2)

private lemma fastCodeFin6_eq_colorClassEDist {G : SimpleGraph (Fin 6)}
    (nbrs : Fin 6 → List (Fin 6))
    (hnbrs : ∀ v w : Fin 6, w ∈ nbrs v ↔ G.Adj v w)
    (hG : ∀ u : Fin 6, ∃ v : Fin 6, G.Adj u v)
    {c : Fin 6 ⊕ (Fin 6 × Unit) → Fin 3}
    (hc : (G.corona (⊥ : SimpleGraph Unit)).IsLocatingColoring c)
    (v : Fin 6) (k : Fin 3) :
    ((fastCodeFin6 nbrs (fun u ↦ c (.inl u)) (fun u ↦ c (.inr (u, ()))) v k).val : ℕ∞) =
      (G.corona (⊥ : SimpleGraph Unit)).colorClassEDist c (.inl v) k := by
  let H := G.corona (⊥ : SimpleGraph Unit)
  have hle2 : H.colorClassEDist c (.inl v) k ≤ 2 := edist_corona_bot_unit_le_two hG hc v k
  have hiff1 : (c (.inr (v, ())) = k ∨
      ((nbrs v).any fun w ↦ c (.inl w) == k) = true) ↔
      ∃ y, H.Adj (.inl v) y ∧ c y = k := by
    simp only [List.any_eq_true, beq_iff_eq, hnbrs]
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨w, hvw, hwk⟩)
      · exact ⟨.inr (v, ()), corona_adj_inl_inr.mpr rfl, h⟩
      · exact ⟨.inl w, corona_adj_inl_inl.mpr hvw, hwk⟩
    · rintro ⟨w | ⟨u, ⟨⟩⟩, hvw, hwk⟩
      · exact Or.inr ⟨w, corona_adj_inl_inl.mp hvw, hwk⟩
      · obtain rfl : v = u := corona_adj_inl_inr.mp hvw
        exact Or.inl hwk
  dsimp only [fastCodeFin6]
  by_cases h0 : c (.inl v) = k
  · simp only [h0, ↓reduceIte]
    rw [← h0, colorClassEDist_self]; rfl
  · simp only [h0, ↓reduceIte]
    by_cases h1a : c (.inr (v, ())) = k
    · simp only [h1a, ↓reduceIte]
      exact (colorClassEDist_eq_one_of_adj (G := H) (u := .inr (v, ()))
        (corona_adj_inl_inr.mpr rfl) h1a h0).symm
    · simp only [h1a, ↓reduceIte]
      by_cases h1b : ((nbrs v).any fun w ↦ c (.inl w) == k) = true
      · simp only [h1b, ↓reduceIte]
        obtain ⟨y, hvy, hyk⟩ := hiff1.mp (Or.inr h1b)
        exact (colorClassEDist_eq_one_of_adj hvy hyk h0).symm
      · simp only [h1b]
        have hgt1 : 1 < H.colorClassEDist c (.inl v) k :=
          one_lt_colorClassEDist_of_not_adj h0 fun y hy hyk ↦ by
            rcases hiff1.mpr ⟨y, hy, hyk⟩ with h | h
            · exact h1a h
            · exact h1b h
        exact (le_antisymm hle2 (Order.add_one_le_of_lt hgt1)).symm

private lemma fastCoronaVec6_eq {G : SimpleGraph (Fin 6)}
    (nbrs : Fin 6 → List (Fin 6))
    (hnbrs : ∀ v w : Fin 6, w ∈ nbrs v ↔ G.Adj v w)
    (hG : ∀ u : Fin 6, ∃ v : Fin 6, G.Adj u v)
    {c : Fin 6 ⊕ (Fin 6 × Unit) → Fin 3}
    (hc : (G.corona (⊥ : SimpleGraph Unit)).IsLocatingColoring c)
    (b : Bool × Bool × Bool × Bool × Bool × Bool)
    (hb : ∀ x, c x = mkCoronaCol6 (fun u ↦ c (.inl u)) b x)
    (x : Fin 6 ⊕ (Fin 6 × Unit)) :
    let v := fastCoronaVec6 nbrs (fun u ↦ c (.inl u)) b x
    ((v.1.val : ℕ∞), (v.2.1.val : ℕ∞), (v.2.2.val : ℕ∞)) =
      ((G.corona (⊥ : SimpleGraph Unit)).colorCode c x 0,
       (G.corona (⊥ : SimpleGraph Unit)).colorCode c x 1,
       (G.corona (⊥ : SimpleGraph Unit)).colorCode c x 2) := by
  let H := G.corona (⊥ : SimpleGraph Unit)
  have hleaf : leafColOf (fun u ↦ c (.inl u)) b = fun u ↦ c (.inr (u, ())) :=
    funext fun u ↦ (hb (.inr (u, ()))).symm
  have hfc : ∀ u k, ((fastCodeFin6 nbrs (fun u ↦ c (.inl u))
      (leafColOf (fun u ↦ c (.inl u)) b) u k).val : ℕ∞) =
      H.colorCode c (.inl u) k := fun u k ↦ by
    rw [hleaf, colorCode_apply]
    exact fastCodeFin6_eq_colorClassEDist nbrs hnbrs hG hc u k
  have hfl : ∀ u k, ((fastLeafCodeFin6 nbrs (fun u ↦ c (.inl u))
      (leafColOf (fun u ↦ c (.inl u)) b) u k).val : ℕ∞) =
      H.colorCode c (.inr (u, ())) k := fun u k ↦ by
    dsimp only [fastLeafCodeFin6]
    rw [hleaf]
    by_cases hk : c (.inr (u, ())) = k
    · simp only [hk, ↓reduceIte, colorCode_apply]
      rw [← hk, colorClassEDist_self]; rfl
    · simp only [hk, ↓reduceIte]
      by_cases h0 : c (.inl u) = k
      · simp only [h0, ↓reduceIte, colorCode_apply]
        exact (colorClassEDist_eq_one_of_adj (G := H) (u := .inl u)
          (corona_adj_inr_inl.mpr rfl) h0 hk).symm
      · simp only [h0, ↓reduceIte, colorCode_apply]
        rw [show H.colorClassEDist c (.inr (u, ())) k =
            H.colorClassEDist c (.inl u) k + 1 from
          colorClassEDist_corona_inr_unit_eq_add_one G u hk]
        have hlt3 : (fastCodeFin6 nbrs (fun u ↦ c (.inl u))
            (fun u ↦ c (.inr (u, ()))) u k).val + 1 < 4 := by
          dsimp only [fastCodeFin6]; split_ifs <;> decide
        have hval : (fastCodeFin6 nbrs (fun u ↦ c (.inl u))
            (fun u ↦ c (.inr (u, ()))) u k + 1).val =
            (fastCodeFin6 nbrs (fun u ↦ c (.inl u))
              (fun u ↦ c (.inr (u, ()))) u k).val + 1 :=
          Fin.val_add_one_of_lt' hlt3
        rw [hval, Nat.cast_add, Nat.cast_one]
        congr 1
        exact fastCodeFin6_eq_colorClassEDist nbrs hnbrs hG hc u k
  rcases x with u | ⟨u, ⟨⟩⟩
  · dsimp only [fastCoronaVec6]
    exact Prod.ext (hfc u 0) (Prod.ext (hfc u 1) (hfc u 2))
  · dsimp only [fastCoronaVec6]
    exact Prod.ext (hfl u 0) (Prod.ext (hfl u 1) (hfl u 2))

private lemma not_locatingColorable_of_fast6 {G : SimpleGraph (Fin 6)}
    (nbrs : Fin 6 → List (Fin 6))
    (hnbrs : ∀ v w : Fin 6, w ∈ nbrs v ↔ G.Adj v w)
    (hG : ∀ u : Fin 6, ∃ v : Fin 6, G.Adj u v) (h01 : G.Adj 0 1)
    (hcheck : ∀ cBase : Fin 6 → Fin 3,
      cBase 0 = 0 → cBase 1 = 1 → G.IsProperColoring cBase →
      ∀ b : Bool × Bool × Bool × Bool × Bool × Bool,
        ∃ x y : Fin 6 ⊕ (Fin 6 × Unit), x ≠ y ∧
          fastCoronaVec6 nbrs cBase b x = fastCoronaVec6 nbrs cBase b y) :
    ¬ (G.corona (⊥ : SimpleGraph Unit)).LocatingColorable 3 := by
  let H := G.corona (⊥ : SimpleGraph Unit)
  rintro ⟨c, hc⟩
  have hc01 : c (.inl 0) ≠ c (.inl 1) := hc.isProperColoring (corona_adj_inl_inl.mpr h01)
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_fin3_eq_zero_one hc01
  have hc' : H.IsLocatingColoring (σ ∘ c) := hc.comp_injective σ.injective
  obtain ⟨b, hb⟩ := exists_mkCoronaCol6 hc'.isProperColoring
  have hprop_base : G.IsProperColoring (fun u ↦ (σ ∘ c) (.inl u)) :=
    fun u v huv ↦ hc'.isProperColoring (corona_adj_inl_inl.mpr huv)
  obtain ⟨x, y, hxy, heq⟩ := hcheck (fun u ↦ (σ ∘ c) (.inl u)) hσ0 hσ1 hprop_base b
  apply hxy
  refine hc'.injective_colorCode (funext fun a ↦ ?_)
  have hx := fastCoronaVec6_eq nbrs hnbrs hG hc' b hb x
  have hy := fastCoronaVec6_eq nbrs hnbrs hG hc' b hb y
  have heq' : ((fastCoronaVec6 nbrs (fun u ↦ (σ ∘ c) (.inl u)) b x).1.val,
      (fastCoronaVec6 nbrs (fun u ↦ (σ ∘ c) (.inl u)) b x).2.1.val,
      (fastCoronaVec6 nbrs (fun u ↦ (σ ∘ c) (.inl u)) b x).2.2.val) =
      ((fastCoronaVec6 nbrs (fun u ↦ (σ ∘ c) (.inl u)) b y).1.val,
      (fastCoronaVec6 nbrs (fun u ↦ (σ ∘ c) (.inl u)) b y).2.1.val,
      (fastCoronaVec6 nbrs (fun u ↦ (σ ∘ c) (.inl u)) b y).2.2.val) := by
    rw [heq]
  have hcode : (H.colorCode (σ ∘ c) x 0, H.colorCode (σ ∘ c) x 1, H.colorCode (σ ∘ c) x 2) =
      (H.colorCode (σ ∘ c) y 0, H.colorCode (σ ∘ c) y 1, H.colorCode (σ ∘ c) y 2) := by
    rw [← hx, ← hy]
    exact Prod.ext (congrArg (Nat.cast : ℕ → ℕ∞) (congrArg Prod.fst heq'))
      (Prod.ext (congrArg (Nat.cast : ℕ → ℕ∞) (congrArg (fun p ↦ p.2.1) heq'))
        (congrArg (Nat.cast : ℕ → ℕ∞) (congrArg (fun p ↦ p.2.2) heq')))
  fin_cases a
  · exact congrArg Prod.fst hcode
  · exact congrArg (fun p ↦ p.2.1) hcode
  · exact congrArg (fun p ↦ p.2.2) hcode

private def baseList6 (c2 c3 c4 c5 : Fin 3) : Fin 6 → Fin 3
  | 0 => 0 | 1 => 1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5

private lemma baseList6_eq {f : Fin 6 → Fin 3} (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    f = baseList6 (f 2) (f 3) (f 4) (f 5) := by
  ext i; fin_cases i <;> simp [baseList6, hf0, hf1]

private def nbrsS113 : Fin 6 → List (Fin 6)
  | 0 => [1, 2, 3] | 1 => [0, 4] | 2 => [0] | 3 => [0] | 4 => [1, 5] | 5 => [4]

private def nbrsD22 : Fin 6 → List (Fin 6)
  | 0 => [1, 2, 3] | 1 => [0] | 2 => [0] | 3 => [0, 4, 5] | 4 => [3] | 5 => [3]

lemma not_locatingColorable_treeS113_corona :
    ¬ (treeS113.corona (⊥ : SimpleGraph Unit)).LocatingColorable 3 := by
  refine not_locatingColorable_of_fast6 nbrsS113 (by decide) (by decide) (by decide)
    fun cBase hc0 hc1 hprop b ↦ ?_
  have h2 : cBase 2 = 1 ∨ cBase 2 = 2 := by
    have hne : (0 : Fin 3) ≠ cBase 2 := hc0 ▸ hprop (by decide : treeS113.Adj 0 2)
    have hlt := (cBase 2).isLt; have hvn := Fin.val_ne_of_ne hne
    rcases (by omega : (cBase 2).val = 1 ∨ (cBase 2).val = 2) with h | h <;>
      [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
  have h3 : cBase 3 = 1 ∨ cBase 3 = 2 := by
    have hne : (0 : Fin 3) ≠ cBase 3 := hc0 ▸ hprop (by decide : treeS113.Adj 0 3)
    have hlt := (cBase 3).isLt; have hvn := Fin.val_ne_of_ne hne
    rcases (by omega : (cBase 3).val = 1 ∨ (cBase 3).val = 2) with h | h <;>
      [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
  have h4 : cBase 4 = 0 ∨ cBase 4 = 2 := by
    have hne : (1 : Fin 3) ≠ cBase 4 := hc1 ▸ hprop (by decide : treeS113.Adj 1 4)
    have hlt := (cBase 4).isLt; have hvn := Fin.val_ne_of_ne hne
    rcases (by omega : (cBase 4).val = 0 ∨ (cBase 4).val = 2) with h | h <;>
      [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
  have h5ne : cBase 4 ≠ cBase 5 := hprop (by decide : treeS113.Adj 4 5)
  have h5 : cBase 5 = 0 ∨ cBase 5 = 1 ∨ cBase 5 = 2 := by
    have hlt := (cBase 5).isLt
    rcases (by omega : (cBase 5).val = 0 ∨ (cBase 5).val = 1 ∨ (cBase 5).val = 2) with
      h | h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
        exact Or.inr (Or.inr (Fin.ext h))]
  rw [baseList6_eq hc0 hc1]
  rcases h2 with h2v | h2v <;> rcases h3 with h3v | h3v <;> rcases h4 with h4v | h4v <;>
    rcases h5 with h5v | h5v | h5v <;>
    first
    | exact absurd (h4v.trans h5v.symm) h5ne
    | (rw [h2v, h3v, h4v, h5v]; revert b; decide)

lemma not_locatingColorable_treeD22_corona :
    ¬ (treeD22.corona (⊥ : SimpleGraph Unit)).LocatingColorable 3 := by
  refine not_locatingColorable_of_fast6 nbrsD22 (by decide) (by decide) (by decide)
    fun cBase hc0 hc1 hprop b ↦ ?_
  have h2 : cBase 2 = 1 ∨ cBase 2 = 2 := by
    have hne : (0 : Fin 3) ≠ cBase 2 := hc0 ▸ hprop (by decide : treeD22.Adj 0 2)
    have hlt := (cBase 2).isLt; have hvn := Fin.val_ne_of_ne hne
    rcases (by omega : (cBase 2).val = 1 ∨ (cBase 2).val = 2) with h | h <;>
      [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
  have h3 : cBase 3 = 1 ∨ cBase 3 = 2 := by
    have hne : (0 : Fin 3) ≠ cBase 3 := hc0 ▸ hprop (by decide : treeD22.Adj 0 3)
    have hlt := (cBase 3).isLt; have hvn := Fin.val_ne_of_ne hne
    rcases (by omega : (cBase 3).val = 1 ∨ (cBase 3).val = 2) with h | h <;>
      [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
  have h4ne : cBase 3 ≠ cBase 4 := hprop (by decide : treeD22.Adj 3 4)
  have h5ne : cBase 3 ≠ cBase 5 := hprop (by decide : treeD22.Adj 3 5)
  have h4 : cBase 4 = 0 ∨ cBase 4 = 1 ∨ cBase 4 = 2 := by
    have hlt := (cBase 4).isLt
    rcases (by omega : (cBase 4).val = 0 ∨ (cBase 4).val = 1 ∨ (cBase 4).val = 2) with
      h | h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
        exact Or.inr (Or.inr (Fin.ext h))]
  have h5 : cBase 5 = 0 ∨ cBase 5 = 1 ∨ cBase 5 = 2 := by
    have hlt := (cBase 5).isLt
    rcases (by omega : (cBase 5).val = 0 ∨ (cBase 5).val = 1 ∨ (cBase 5).val = 2) with
      h | h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
        exact Or.inr (Or.inr (Fin.ext h))]
  rw [baseList6_eq hc0 hc1]
  rcases h2 with h2v | h2v <;> rcases h3 with h3v | h3v <;>
    rcases h4 with h4v | h4v | h4v <;> rcases h5 with h5v | h5v | h5v <;>
    first
    | exact absurd (h3v.trans h4v.symm) h4ne
    | exact absurd (h3v.trans h5v.symm) h5ne
    | (rw [h2v, h3v, h4v, h5v]; revert b; decide)

end SmallTreeTemplates

end Papers.arxiv_2408_06746
