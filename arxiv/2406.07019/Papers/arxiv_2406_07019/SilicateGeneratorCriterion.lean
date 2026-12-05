module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Prabhu, T. Jenifer Janany, "Edge Metric
   Dimension of Silicate Networks", arXiv:2406.07019 (v1), https://arxiv.org/abs/2406.07019.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07019.SilicateResolving

/-!
# Repaired Edge-Resolving Sufficiency Criterion on Silicate Networks

Formalizes the repaired edge-resolving sufficiency criterion (Section 3, label `ubd`) from
Prabhu--Janany (`arXiv:2406.07019v1`) on `edgeTetrahedronNetwork H`, together with structural
classification lemmas for tetrahedra and twin tetrahedra in `edgeTetrahedronNetwork H`.

## Main declarations

* `exists_adjacent_edges_of_isTwinTetrahedron`: twin-tetrahedron characterization in
  `edgeTetrahedronNetwork H` for `K_4`-free base graphs `H`.
* `two_le_degree_of_mem_edge_of_ne`: base vertices shared by two distinct edges have degree at
  least `2`.
* `isTypeI_or_isTypeII_tetrahedronFinset`: every tetrahedron replacing a non-isolated edge of `H`
  is Type I or Type II.
* `isEdgeMetricGenerator_of_cubic_conditions`: repaired sufficiency criterion showing that if `H`
  is locally finite, triangle-free (`H.CliqueFree 3`), and has no isolated edges, then any set
  `S` satisfying the twin-tetrahedron, Type I, and Type II cubic-vertex conditions is an edge
  metric generator of `edgeTetrahedronNetwork H`.

## Source correspondence

* `silicate_arxiv.tex` (`arXiv:2406.07019v1`):
  * Section 3, Lemma 2 (label `ubd`, repaired): `isEdgeMetricGenerator_of_cubic_conditions`.
    The unguarded statement in `silicate_arxiv.tex` fails for `CC_3` (base graph `cycleGraph 3`,
    which contains a triangle) and for `CS_1` (base graph `pathGraph 2`, an isolated edge with `4`
    cubic vertices); `isEdgeMetricGenerator_of_cubic_conditions` adds `H.CliqueFree 3` and the
    hypothesis that every edge of `H` shares an endpoint with another edge of `H`. See
    `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2406_07019

open SimpleGraph

public section

/-! ### 1. Tetrahedron and Twin-Tetrahedron Classification on `edgeTetrahedronNetwork H` -/

section Classification

variable {W : Type*} {H : SimpleGraph W}

/-- Every twin tetrahedron in `edgeTetrahedronNetwork H` (when `H.CliqueFree 4`) arises from
two distinct edges of `H` sharing a base vertex `w`. -/
theorem exists_adjacent_edges_of_isTwinTetrahedron (hcf : H.CliqueFree 4)
    {T₁ T₂ : Finset (EdgeTetrahedronVertex H)} {v₀ : EdgeTetrahedronVertex H}
    (hTwin : IsTwinTetrahedron (edgeTetrahedronNetwork H) T₁ T₂ v₀) :
    ∃ (e₁ e₂ : H.edgeSet) (w : W), e₁ ≠ e₂ ∧ v₀ = .inl w ∧ w ∈ e₁.1 ∧ w ∈ e₂.1 ∧
      T₁ = tetrahedronFinset H e₁ ∧ T₂ = tetrahedronFinset H e₂ := by
  obtain ⟨hT1, hT2, hInter⟩ := (isTwinTetrahedron_def _ T₁ T₂ v₀).mp hTwin
  obtain ⟨e₁, rfl⟩ := exists_edge_eq_tetrahedronFinset_of_isTetrahedron hcf hT1
  obtain ⟨e₂, rfl⟩ := exists_edge_eq_tetrahedronFinset_of_isTetrahedron hcf hT2
  have hne : e₁ ≠ e₂ := by
    rintro rfl
    have h1 : ((tetrahedronFinset H e₁ : Set (EdgeTetrahedronVertex H)) ∩
        (tetrahedronFinset H e₁ : Set (EdgeTetrahedronVertex H))).ncard = 1 := by
      rw [hInter, Set.ncard_singleton]
    have h4 : ((tetrahedronFinset H e₁ : Set (EdgeTetrahedronVertex H)) ∩
        (tetrahedronFinset H e₁ : Set (EdgeTetrahedronVertex H))).ncard = 4 := by
      rw [Set.inter_self, Set.ncard_coe_finset, card_tetrahedronFinset]
    omega
  have hv₀_mem : v₀ ∈ (tetrahedronFinset H e₁ : Set _) ∩ tetrahedronFinset H e₂ :=
    hInter ▸ Set.mem_singleton v₀
  rcases (mem_tetrahedronFinset H).mp hv₀_mem.1 with ⟨w, rfl, hw1⟩ | ⟨i, rfl⟩
  · rcases (mem_tetrahedronFinset H).mp hv₀_mem.2 with ⟨w', hw', hw2⟩ | ⟨j, hj⟩
    · cases hw'
      exact ⟨e₁, e₂, w, hne, rfl, hw1, hw2, rfl, rfl⟩
    · simp at hj
  · exfalso
    rcases (mem_tetrahedronFinset H).mp hv₀_mem.2 with ⟨w', hw', _⟩ | ⟨j, hj⟩
    · simp at hw'
    · exact hne (Prod.mk.inj (Sum.inr.inj hj)).1

variable [H.LocallyFinite]

/-- Every base vertex sharing an edge `e` with another edge `e' ≠ e` has `H`-degree at least
`2`. -/
theorem two_le_degree_of_mem_edge_of_ne {e e' : H.edgeSet} (hne : e' ≠ e) {v : W}
    (hv : v ∈ e.1) (hv' : v ∈ e'.1) : 2 ≤ H.degree v := by
  classical
  let w := Sym2.Mem.other hv
  let w' := Sym2.Mem.other hv'
  have hw_eq : s(v, w) = e.1 := Sym2.other_spec hv
  have hw'_eq : s(v, w') = e'.1 := Sym2.other_spec hv'
  have hadj : H.Adj v w := by have h := e.2; rwa [← hw_eq] at h
  have hadj' : H.Adj v w' := by have h := e'.2; rwa [← hw'_eq] at h
  have hww' : w ≠ w' := fun h ↦ hne (Subtype.ext (hw'_eq.symm.trans (h ▸ hw_eq)))
  have hsub : ({w, w'} : Finset W) ⊆ H.neighborFinset v := by
    intro x hx
    rw [mem_neighborFinset]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hadj
    · rw [Finset.mem_singleton.mp hx']; exact hadj'
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_pair hww', card_neighborFinset_eq_degree] at hcard

private lemma isTypeITetrahedron_of_degree_one {u v : W} (huv : H.Adj u v)
    (hdu : H.degree u = 1) (hdv : H.degree v ≠ 1) :
    IsTypeITetrahedron (edgeTetrahedronNetwork H) (tetrahedronFinset H ⟨s(u, v), huv⟩) := by
  classical
  let G := edgeTetrahedronNetwork H
  let e : H.edgeSet := ⟨s(u, v), huv⟩
  let T := tetrahedronFinset H e
  rw [isTypeITetrahedron_def]
  refine ⟨isTetrahedron_tetrahedronFinset H e, ?_⟩
  have hC : cubicSet G (T : Set _) = {.inl u, .inr (e, 0), .inr (e, 1)} := by
    ext x
    rw [mem_cubicSet, Finset.mem_coe, mem_tetrahedronFinset]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, rfl, ha⟩ | ⟨i, rfl⟩, hxc⟩
      · rcases Sym2.mem_iff.mp ha with rfl | rfl
        · exact Or.inl rfl
        · exfalso; rw [isCubicVertex_inl_edgeTetrahedronNetwork_iff] at hxc; exact hdv hxc
      · fin_cases i
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl ⟨u, rfl, Sym2.mem_mk_left u v⟩,
          (isCubicVertex_inl_edgeTetrahedronNetwork_iff H u).mpr hdu⟩
      · exact ⟨Or.inr ⟨0, rfl⟩, isCubicVertex_inr_edgeTetrahedronNetwork H _⟩
      · exact ⟨Or.inr ⟨1, rfl⟩, isCubicVertex_inr_edgeTetrahedronNetwork H _⟩
  rw [hC, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
    Set.ncard_singleton]

/-- If an edge `e = s(u, v)` of `H` shares a vertex with another edge of `H`, then its
tetrahedron `tetrahedronFinset H e` is either Type I or Type II in `edgeTetrahedronNetwork H`. -/
theorem isTypeI_or_isTypeII_tetrahedronFinset {u v : W} (huv : H.Adj u v)
    (hadj : ∃ e' : H.edgeSet, e' ≠ ⟨s(u, v), huv⟩ ∧ ∃ w : W, w ∈ s(u, v) ∧ w ∈ e'.1) :
    IsTypeITetrahedron (edgeTetrahedronNetwork H) (tetrahedronFinset H ⟨s(u, v), huv⟩) ∨
      IsTypeIITetrahedron (edgeTetrahedronNetwork H) (tetrahedronFinset H ⟨s(u, v), huv⟩) := by
  classical
  let G := edgeTetrahedronNetwork H
  let e : H.edgeSet := ⟨s(u, v), huv⟩
  let T := tetrahedronFinset H e
  obtain ⟨e', he', w, hw, hw'⟩ := hadj
  have hnotBoth : ¬ (H.degree u = 1 ∧ H.degree v = 1) := by
    rintro ⟨hdu, hdv⟩
    have hdeg := two_le_degree_of_mem_edge_of_ne he' hw hw'
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> omega
  by_cases hdu : H.degree u = 1
  · exact Or.inl (isTypeITetrahedron_of_degree_one huv hdu (fun h ↦ hnotBoth ⟨hdu, h⟩))
  · by_cases hdv : H.degree v = 1
    · have hres := isTypeITetrahedron_of_degree_one huv.symm hdv hdu
      exact Or.inl (by simpa [e, Sym2.eq_swap] using hres)
    · right
      rw [isTypeIITetrahedron_def]
      refine ⟨isTetrahedron_tetrahedronFinset H e, ?_⟩
      have hC : cubicSet G (T : Set _) = {.inr (e, 0), .inr (e, 1)} := by
        ext x
        rw [mem_cubicSet, Finset.mem_coe, mem_tetrahedronFinset]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨a, rfl, ha⟩ | ⟨i, rfl⟩, hxc⟩
          · rw [isCubicVertex_inl_edgeTetrahedronNetwork_iff] at hxc
            rcases Sym2.mem_iff.mp ha with rfl | rfl <;> contradiction
          · fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
        · rintro (rfl | rfl)
          · exact ⟨Or.inr ⟨0, rfl⟩, isCubicVertex_inr_edgeTetrahedronNetwork H _⟩
          · exact ⟨Or.inr ⟨1, rfl⟩, isCubicVertex_inr_edgeTetrahedronNetwork H _⟩
      rw [hC, Set.ncard_insert_of_notMem (by simp), Set.ncard_singleton]

end Classification

/-! ### 2. Repaired Edge-Resolving Sufficiency Criterion -/

section RepairedLemmaTwo

variable {W : Type*} {H : SimpleGraph W}

private lemma le_one_of_not_two_le {x : ℕ∞} (hx : ¬ 2 ≤ x) : x ≤ 1 := by
  cases x with
  | top => exact absurd le_top hx
  | coe n => exact Nat.cast_le.mpr (by have : ¬ 2 ≤ n := fun h ↦ hx (Nat.cast_le.mpr h); omega)

private lemma exists_edge_mem_edgeSet_of_network_edge {f : (edgeTetrahedronNetwork H).edgeSet} :
    ∃ e : H.edgeSet, ∀ x ∈ f.1, x ∈ tetrahedronFinset H e := by
  rcases f with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ x y =>
    rcases x with u | ⟨e₁, i⟩ <;> rcases y with v | ⟨e₂, j⟩
    · have huv : H.Adj u v := (edgeTetrahedronNetwork_adj_inl_inl H u v).mp hs
      refine ⟨⟨s(u, v), huv⟩, fun z hz ↦ (mem_tetrahedronFinset H).mpr ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact Or.inl ⟨_, rfl, by simp⟩
    · have hu : u ∈ e₂.1 := (edgeTetrahedronNetwork_adj_inl_inr H u (e₂, j)).mp hs
      refine ⟨e₂, fun z hz ↦ (mem_tetrahedronFinset H).mpr ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Or.inl ⟨_, rfl, hu⟩
      · exact Or.inr ⟨j, rfl⟩
    · have hv : v ∈ e₁.1 := (edgeTetrahedronNetwork_adj_inr_inl H (e₁, i) v).mp hs
      refine ⟨e₁, fun z hz ↦ (mem_tetrahedronFinset H).mpr ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl ⟨_, rfl, hv⟩
    · obtain ⟨heq, -⟩ := (edgeTetrahedronNetwork_adj_inr_inr H (e₁, i) (e₂, j)).mp hs
      subst heq
      refine ⟨e₁, fun z hz ↦ (mem_tetrahedronFinset H).mpr ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩

private lemma sym2_eq_of_mem_three_of_four {α : Type*} {T : Finset α}
    (hT : T.card = 4) {a b c : α} (haT : a ∈ T) (hbT : b ∈ T) (hcT : c ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {f₁ f₂ : Sym2 α}
    (hf₁_diag : ¬ f₁.IsDiag) (hf₂_diag : ¬ f₂.IsDiag)
    (hf₁_sub : ∀ x ∈ f₁, x ∈ T) (hf₂_sub : ∀ x ∈ f₂, x ∈ T)
    (ha : a ∈ f₁ ↔ a ∈ f₂) (hb : b ∈ f₁ ↔ b ∈ f₂) (hc : c ∈ f₁ ↔ c ∈ f₂) : f₁ = f₂ := by
  classical
  have hsub3 : ({a, b, c} : Finset α) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hcard1 : (T \ {a, b, c}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub3, hT, hcard3]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard1
  have hd_not : d ∉ ({a, b, c} : Finset α) :=
    (Finset.mem_sdiff.mp (hd_eq ▸ Finset.mem_singleton_self d)).2
  have hT_mem : ∀ x ∈ T, x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x hxT
    by_cases hx3 : x ∈ ({a, b, c} : Finset α)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
      rcases hx3 with rfl | rfl | rfl <;> tauto
    · have : x ∈ T \ {a, b, c} := Finset.mem_sdiff.mpr ⟨hxT, hx3⟩
      rw [hd_eq, Finset.mem_singleton] at this
      exact Or.inr (Or.inr (Or.inr this))
  have hinter_eq : f₁.toFinset ∩ {a, b, c} = f₂.toFinset ∩ {a, b, c} := by
    ext x
    simp only [Finset.mem_inter, Sym2.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro ⟨hx, rfl | rfl | rfl⟩
    · exact ⟨ha.mp hx, Or.inl rfl⟩
    · exact ⟨hb.mp hx, Or.inr (Or.inl rfl)⟩
    · exact ⟨hc.mp hx, Or.inr (Or.inr rfl)⟩
    · exact ⟨ha.mpr hx, Or.inl rfl⟩
    · exact ⟨hb.mpr hx, Or.inr (Or.inl rfl)⟩
    · exact ⟨hc.mpr hx, Or.inr (Or.inr rfl)⟩
  have hd_iff : d ∈ f₁ ↔ d ∈ f₂ := by
    have hsplit : ∀ f : Sym2 α, (∀ x ∈ f, x ∈ T) →
        f.toFinset = (f.toFinset ∩ {a, b, c}) ∪ (if d ∈ f then {d} else ∅) := by
      intro f hsub
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Sym2.mem_toFinset]
      constructor
      · intro hxf
        rcases hT_mem x (hsub x hxf) with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨hxf, by simp⟩
        · exact Or.inl ⟨hxf, by simp⟩
        · exact Or.inl ⟨hxf, by simp⟩
        · exact Or.inr (by simp [hxf])
      · rintro (⟨hxf, _⟩ | hxd)
        · exact hxf
        · split_ifs at hxd with hd <;> simp_all
    have hc1 := Sym2.card_toFinset_of_not_isDiag f₁ hf₁_diag
    have hc2 := Sym2.card_toFinset_of_not_isDiag f₂ hf₂_diag
    have hdisj : ∀ f : Sym2 α,
        Disjoint (f.toFinset ∩ {a, b, c}) (if d ∈ f then {d} else ∅) := by
      intro f
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hx3 := (Finset.mem_inter.mp hx1).2
      split_ifs at hx2 with hd
      · rw [Finset.mem_singleton.mp hx2] at hx3; exact hd_not hx3
      · simp at hx2
    rw [hsplit f₁ hf₁_sub, Finset.card_union_of_disjoint (hdisj f₁)] at hc1
    rw [hsplit f₂ hf₂_sub, Finset.card_union_of_disjoint (hdisj f₂)] at hc2
    by_cases h1 : d ∈ f₁ <;> by_cases h2 : d ∈ f₂
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · simp only [h1, ↓reduceIte, Finset.card_singleton, h2, Finset.card_empty, add_zero,
        hinter_eq] at hc1 hc2; omega
    · simp only [h1, ↓reduceIte, Finset.card_empty, add_zero, h2, Finset.card_singleton,
        hinter_eq] at hc1 hc2; omega
    · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
  have hmem_eq : ∀ x : α, x ∈ f₁ ↔ x ∈ f₂ := fun x ↦ by
    constructor <;> intro hxf
    · rcases hT_mem x (hf₁_sub x hxf) with rfl | rfl | rfl | rfl
      · exact ha.mp hxf
      · exact hb.mp hxf
      · exact hc.mp hxf
      · exact hd_iff.mp hxf
    · rcases hT_mem x (hf₂_sub x hxf) with rfl | rfl | rfl | rfl
      · exact ha.mpr hxf
      · exact hb.mpr hxf
      · exact hc.mpr hxf
      · exact hd_iff.mpr hxf
  induction f₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction f₂ using Sym2.ind with
    | _ x₂ y₂ =>
      have hne1 : x₁ ≠ y₁ := hf₁_diag
      have hx1 : x₁ = x₂ ∨ x₁ = y₂ := Sym2.mem_iff.mp ((hmem_eq x₁).mp (by simp))
      have hy1 : y₁ = x₂ ∨ y₁ = y₂ := Sym2.mem_iff.mp ((hmem_eq y₁).mp (by simp))
      rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
      · exact absurd rfl hne1
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne1

private lemma edgeEDist_le_one_of_mem_tetrahedron {e : H.edgeSet}
    {p : EdgeTetrahedronVertex H} (hp : p ∈ tetrahedronFinset H e)
    {f : (edgeTetrahedronNetwork H).edgeSet} (hf : ∀ x ∈ f.1, x ∈ tetrahedronFinset H e) :
    (edgeTetrahedronNetwork H).edgeEDist p f.1 ≤ 1 := by
  rcases f with ⟨fs, hfs⟩
  induction fs using Sym2.ind with
  | _ a b =>
    have hpa : (edgeTetrahedronNetwork H).edist p a ≤ 1 := by
      by_cases h : p = a
      · simp [h]
      · exact (edist_eq_one_iff_adj.mpr
          ((isNClique_tetrahedronFinset H e).isClique hp (hf a (by simp)) h)).le
    rw [edgeEDist_mk]
    exact min_le_of_left_le hpa

private lemma exists_mem_edge_edist_le_one {G : SimpleGraph (EdgeTetrahedronVertex H)}
    {p : EdgeTetrahedronVertex H} {f : G.edgeSet} (hle : G.edgeEDist p f.1 ≤ 1) :
    ∃ z ∈ f.1, G.edist p z ≤ 1 := by
  rcases f with ⟨fs, hfs⟩
  induction fs using Sym2.ind with
  | _ c d =>
    rw [edgeEDist_mk] at hle
    rcases min_le_iff.mp hle with hc | hd
    · exact ⟨c, by simp, hc⟩
    · exact ⟨d, by simp, hd⟩

variable [H.LocallyFinite]

private lemma exists_cubic_mem_of_conditions {S : Set (EdgeTetrahedronVertex H)}
    (hadj : ∀ e : H.edgeSet, ∃ e' : H.edgeSet, e' ≠ e ∧ ∃ w : W, w ∈ e.1 ∧ w ∈ e'.1)
    (h2 : ∀ T, IsTypeITetrahedron (edgeTetrahedronNetwork H) T →
      2 ≤ (S ∩ cubicSet (edgeTetrahedronNetwork H) (T : Set _)).ncard)
    (h3 : ∀ T, IsTypeIITetrahedron (edgeTetrahedronNetwork H) T →
      1 ≤ (S ∩ cubicSet (edgeTetrahedronNetwork H) (T : Set _)).ncard)
    (e : H.edgeSet) :
    ∃ r : EdgeTetrahedronVertex H, r ∈ S ∧ r ∈ cubicSet (edgeTetrahedronNetwork H)
      (tetrahedronFinset H e : Set _) := by
  classical
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    have hpos : 1 ≤ (S ∩ cubicSet (edgeTetrahedronNetwork H)
        (tetrahedronFinset H ⟨s(u, v), he₀⟩ : Set _)).ncard := by
      rcases isTypeI_or_isTypeII_tetrahedronFinset he₀ (hadj ⟨s(u, v), he₀⟩) with hI | hII
      · exact le_trans (by omega) (h2 _ hI)
      · exact h3 _ hII
    have hfin : (S ∩ cubicSet (edgeTetrahedronNetwork H)
        (tetrahedronFinset H ⟨s(u, v), he₀⟩ : Set _)).Finite :=
      (tetrahedronFinset H _).finite_toSet.subset fun _ hx ↦
        ((mem_cubicSet (edgeTetrahedronNetwork H)).mp hx.2).1
    obtain ⟨r, hr⟩ := (Set.ncard_pos hfin).mp (by omega)
    exact ⟨r, hr.1, hr.2⟩

private lemma exists_other_edge_of_two_le_degree {w : W} (hdeg : 2 ≤ H.degree w)
    (e : H.edgeSet) : ∃ e' : H.edgeSet, e' ≠ e ∧ w ∈ e'.1 := by
  classical
  have h1 : 1 < (H.neighborFinset w).card := by rwa [card_neighborFinset_eq_degree]
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  rw [mem_neighborFinset] at ha hb
  let ea : H.edgeSet := ⟨s(w, a), ha⟩
  let eb : H.edgeSet := ⟨s(w, b), hb⟩
  have heab : ea ≠ eb := by
    intro h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact hab h2
    · exact hb.ne h2
  by_cases hca : ea = e
  · exact ⟨eb, fun h ↦ heab (hca.trans h.symm), by simp [eb]⟩
  · exact ⟨ea, hca, by simp [ea]⟩

private lemma exists_cubic_mem_edgeEDist_eq_one_iff
    (hadj : ∀ e : H.edgeSet, ∃ e' : H.edgeSet, e' ≠ e ∧ ∃ w : W, w ∈ e.1 ∧ w ∈ e'.1)
    {S : Set (EdgeTetrahedronVertex H)}
    (h2 : ∀ T, IsTypeITetrahedron (edgeTetrahedronNetwork H) T →
      2 ≤ (S ∩ cubicSet (edgeTetrahedronNetwork H) (T : Set _)).ncard)
    (h3 : ∀ T, IsTypeIITetrahedron (edgeTetrahedronNetwork H) T →
      1 ≤ (S ∩ cubicSet (edgeTetrahedronNetwork H) (T : Set _)).ncard)
    (e : H.edgeSet) {w : W} (hw : w ∈ e.1)
    (hw_nc : ¬ IsCubicVertex (edgeTetrahedronNetwork H) (.inl w)) :
    ∃ s ∈ S, ∀ f : (edgeTetrahedronNetwork H).edgeSet,
      (∀ x ∈ f.1, x ∈ tetrahedronFinset H e) →
        ((edgeTetrahedronNetwork H).edgeEDist s f.1 = 1 ↔
          (.inl w : EdgeTetrahedronVertex H) ∈ f.1) := by
  classical
  let G := edgeTetrahedronNetwork H
  have hdeg_pos : 1 ≤ H.degree w := by
    let u := Sym2.Mem.other hw
    have hu_eq : s(w, u) = e.1 := Sym2.other_spec hw
    have hadj_wu : H.Adj w u := by have h := e.2; rwa [← hu_eq] at h
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset H w u).mpr hadj_wu⟩
  have hdeg_ne1 : H.degree w ≠ 1 :=
    mt (isCubicVertex_inl_edgeTetrahedronNetwork_iff H w).mpr hw_nc
  have hdeg2 : 2 ≤ H.degree w := by omega
  obtain ⟨e', he', hw'⟩ := exists_other_edge_of_two_le_degree hdeg2 e
  obtain ⟨s, hsS, hsC⟩ := exists_cubic_mem_of_conditions hadj h2 h3 e'
  have hsp := (mem_cubicSet G).mp hsC
  have hTw := isTwinTetrahedron_of_adjacent_edges H he'.symm hw hw'
  have hInter := ((isTwinTetrahedron_def G _ _ _).mp hTw).2.2
  have hs_dist_w : G.edist s (.inl w) = 1 := by
    have hs_ne : s ≠ .inl w := fun h ↦ hw_nc (h ▸ hsp.2)
    exact edist_eq_one_iff_adj.mpr (((isTetrahedron_def G _).mp
      (isTetrahedron_tetrahedronFinset H e')).isClique hsp.1
        ((mem_tetrahedronFinset H).mpr (Or.inl ⟨w, rfl, hw'⟩)) hs_ne)
  have hs_ge2 : ∀ z ∈ tetrahedronFinset H e, z ≠ .inl w → 2 ≤ G.edist s z := by
    intro z hzT hzw
    have hz_not : z ∉ tetrahedronFinset H e' := by
      intro hze
      have hmem : z ∈ (tetrahedronFinset H e : Set _) ∩ tetrahedronFinset H e' := ⟨hzT, hze⟩
      rw [hInter, Set.mem_singleton_iff] at hmem
      exact hzw hmem
    have hne_sz : s ≠ z := fun h ↦ hz_not (h ▸ hsp.1)
    have hnadj : ¬ G.Adj s z := fun hadj' ↦ hz_not
      (mem_of_adj_of_isTetrahedron_of_isCubicVertex
        (isTetrahedron_tetrahedronFinset H e') hsp.1 hsp.2 hadj').1
    by_contra hlt
    rcases edist_le_one_iff_adj_or_eq.mp (le_one_of_not_two_le hlt) with h | h
    · exact hnadj h
    · exact hne_sz h
  refine ⟨s, hsS, fun f hfT ↦ ?_⟩
  rcases f with ⟨fs, hfs⟩
  induction fs using Sym2.ind with
  | _ x y =>
    have hne_xy : x ≠ y := hfs.ne
    have hxT := hfT x (by simp)
    have hyT := hfT y (by simp)
    rw [edgeEDist_mk, Sym2.mem_iff]
    by_cases hxw : x = .inl w
    · subst hxw
      have hge := hs_ge2 y hyT hne_xy.symm
      rw [hs_dist_w, min_eq_left (le_trans (by decide) hge)]
      simp
    · by_cases hyw : y = .inl w
      · subst hyw
        have hge := hs_ge2 x hxT hxw
        rw [hs_dist_w, min_eq_right (le_trans (by decide) hge)]
        simp
      · have hmin : (2 : ℕ∞) ≤ min (G.edist s x) (G.edist s y) :=
          le_min (hs_ge2 x hxT hxw) (hs_ge2 y hyT hyw)
        constructor
        · intro h1; exfalso; rw [h1] at hmin; exact absurd hmin (by decide)
        · rintro (rfl | rfl) <;> contradiction

omit [H.LocallyFinite] in
private lemma not_mem_other_of_adjacent_edges {e₁ e₂ e' : H.edgeSet} (hne : e₁ ≠ e₂)
    {v₀ w₁ : W} (hv2 : v₀ ∈ e₂.1) (hw₁_eq : s(v₀, w₁) = e₁.1)
    (hcf : H.CliqueFree 3) (he' : e' ≠ e₁) (hw1' : w₁ ∈ e'.1)
    {z₂ : EdgeTetrahedronVertex H} (hz₂T : z₂ ∈ tetrahedronFinset H e₂) (hz₂ne : z₂ ≠ .inl v₀) :
    z₂ ∉ tetrahedronFinset H e' := by
  intro hz₂_in_T'
  have hadj_e1 : H.Adj v₀ w₁ := by have h := e₁.2; rwa [← hw₁_eq] at h
  have hw₁_ne : w₁ ≠ v₀ := hadj_e1.ne.symm
  rcases (mem_tetrahedronFinset H).mp hz₂T with ⟨w₂, rfl, hw₂⟩ | ⟨j, rfl⟩
  · have hw₂_ne : w₂ ≠ v₀ := fun h ↦ hz₂ne (congrArg Sum.inl h)
    have he2_eq : s(v₀, w₂) = e₂.1 := ((Sym2.mem_and_mem_iff hw₂_ne.symm).mp ⟨hv2, hw₂⟩).symm
    have hw12 : w₁ ≠ w₂ := fun h ↦ hne (Subtype.ext (hw₁_eq.symm.trans (h ▸ he2_eq)))
    have hadj_v₀w₂ : H.Adj v₀ w₂ := by have h := e₂.2; rwa [← he2_eq] at h
    rcases (mem_tetrahedronFinset H).mp hz₂_in_T' with ⟨u, hu, hu'⟩ | ⟨i, hi⟩
    · cases hu
      have he'_eq : s(w₁, w₂) = e'.1 := ((Sym2.mem_and_mem_iff hw12).mp ⟨hw1', hu'⟩).symm
      have hadj_w₁w₂ : H.Adj w₁ w₂ := by have h := e'.2; rwa [← he'_eq] at h
      classical
      exact hcf {v₀, w₁, w₂} (is3Clique_triple_iff.mpr ⟨hadj_e1, hadj_v₀w₂, hadj_w₁w₂⟩)
    · simp at hi
  · rcases (mem_tetrahedronFinset H).mp hz₂_in_T' with ⟨u, hu, _⟩ | ⟨i, hi⟩
    · simp at hu
    · have heq : e₂ = e' := (Prod.mk.inj (Sum.inr.inj hi)).1
      subst heq
      have he2_eq : s(v₀, w₁) = e₂.1 := ((Sym2.mem_and_mem_iff hw₁_ne.symm).mp ⟨hv2, hw1'⟩).symm
      exact hne (Subtype.ext (hw₁_eq.symm.trans he2_eq))

private lemma not_adj_of_cubic_mem_other {e₁ e₂ : H.edgeSet} (hne : e₁ ≠ e₂)
    {v₀ w₁ : W} (hv1 : v₀ ∈ e₁.1) (hv2 : v₀ ∈ e₂.1) (hw₁_eq : s(v₀, w₁) = e₁.1)
    (hcf : H.CliqueFree 3) {e' : H.edgeSet} (he' : e' ≠ e₁) (hw1' : w₁ ∈ e'.1)
    {r : EdgeTetrahedronVertex H} (hrT' : r ∈ tetrahedronFinset H e')
    (hrc : IsCubicVertex (edgeTetrahedronNetwork H) r)
    {z₂ : EdgeTetrahedronVertex H} (hz₂T : z₂ ∈ tetrahedronFinset H e₂) (hz₂ne : z₂ ≠ .inl v₀) :
    (edgeTetrahedronNetwork H).edist r (.inl v₀) ≥ 2 ∧
      (edgeTetrahedronNetwork H).edist r z₂ ≥ 2 := by
  let G := edgeTetrahedronNetwork H
  have hTe' : IsTetrahedron G (tetrahedronFinset H e') := isTetrahedron_tetrahedronFinset H e'
  have hadj_e1 : H.Adj v₀ w₁ := by have h := e₁.2; rwa [← hw₁_eq] at h
  have hw₁_ne : w₁ ≠ v₀ := hadj_e1.ne.symm
  have hr_ne_v₀ : r ≠ .inl v₀ := by
    intro h; subst h
    have hdeg2 := two_le_degree_of_mem_edge_of_ne hne.symm hv1 hv2
    rw [isCubicVertex_inl_edgeTetrahedronNetwork_iff] at hrc
    omega
  have hr_not_adj_v₀ : ¬ G.Adj r (.inl v₀) := by
    intro hadj
    have hv₀_mem := (mem_of_adj_of_isTetrahedron_of_isCubicVertex hTe' hrT' hrc hadj).1
    rcases (mem_tetrahedronFinset H).mp hv₀_mem with ⟨u, hu, hu'⟩ | ⟨i, hi⟩
    · cases hu
      have hsub : s(v₀, w₁) = e'.1 := ((Sym2.mem_and_mem_iff hw₁_ne.symm).mp ⟨hu', hw1'⟩).symm
      exact he' (Subtype.ext (hw₁_eq.symm.trans hsub).symm)
    · simp at hi
  have hz₂_not_in_T' : z₂ ∉ tetrahedronFinset H e' :=
    not_mem_other_of_adjacent_edges hne hv2 hw₁_eq hcf he' hw1' hz₂T hz₂ne
  have hr_ne_z₂ : r ≠ z₂ := fun h ↦ hz₂_not_in_T' (h ▸ hrT')
  have hr_not_adj_z₂ : ¬ G.Adj r z₂ := fun hadj ↦
    hz₂_not_in_T' (mem_of_adj_of_isTetrahedron_of_isCubicVertex hTe' hrT' hrc hadj).1
  refine ⟨?_, ?_⟩
  · by_contra hlt
    rcases edist_le_one_iff_adj_or_eq.mp (le_one_of_not_two_le hlt) with h | h
    · exact hr_not_adj_v₀ h
    · exact hr_ne_v₀ h
  · by_contra hlt
    rcases edist_le_one_iff_adj_or_eq.mp (le_one_of_not_two_le hlt) with h | h
    · exact hr_not_adj_z₂ h
    · exact hr_ne_z₂ h

private lemma mem_inter_of_adjacent_edges_eq {S : Set (EdgeTetrahedronVertex H)}
    (hadj : ∀ e : H.edgeSet, ∃ e' : H.edgeSet, e' ≠ e ∧ ∃ w : W, w ∈ e.1 ∧ w ∈ e'.1)
    (h2 : ∀ T, IsTypeITetrahedron (edgeTetrahedronNetwork H) T →
      2 ≤ (S ∩ cubicSet (edgeTetrahedronNetwork H) (T : Set _)).ncard)
    (h3 : ∀ T, IsTypeIITetrahedron (edgeTetrahedronNetwork H) T →
      1 ≤ (S ∩ cubicSet (edgeTetrahedronNetwork H) (T : Set _)).ncard)
    {e₁ e₂ : H.edgeSet} (hne : e₁ ≠ e₂) {v₀ : W} (hv1 : v₀ ∈ e₁.1) (hv2 : v₀ ∈ e₂.1)
    {f₁ f₂ : (edgeTetrahedronNetwork H).edgeSet}
    (hf₁ : ∀ x ∈ f₁.1, x ∈ tetrahedronFinset H e₁)
    (hf₂ : ∀ x ∈ f₂.1, x ∈ tetrahedronFinset H e₂)
    (heq : ∀ s ∈ S, (edgeTetrahedronNetwork H).edgeEDist s f₁.1 =
      (edgeTetrahedronNetwork H).edgeEDist s f₂.1) :
    (.inl v₀ : EdgeTetrahedronVertex H) ∈ f₂.1 := by
  let G := edgeTetrahedronNetwork H
  have hTwin := isTwinTetrahedron_of_adjacent_edges H hne hv1 hv2
  have hInter := ((isTwinTetrahedron_def G _ _ _).mp hTwin).2.2
  obtain ⟨p, hpS, hpC⟩ := exists_cubic_mem_of_conditions hadj h2 h3 e₁
  have hpp := (mem_cubicSet G).mp hpC
  have hp_f1 := edgeEDist_le_one_of_mem_tetrahedron hpp.1 hf₁
  have hpeq : G.edgeEDist p f₁.1 = G.edgeEDist p f₂.1 := heq p hpS
  obtain ⟨z, hz_mem, hz_le⟩ := exists_mem_edge_edist_le_one (hpeq ▸ hp_f1)
  have hzT1 : z ∈ tetrahedronFinset H e₁ := by
    rcases edist_le_one_iff_adj_or_eq.mp hz_le with hadj_pz | rfl
    · exact (mem_of_adj_of_isTetrahedron_of_isCubicVertex
        (isTetrahedron_tetrahedronFinset H e₁) hpp.1 hpp.2 hadj_pz).1
    · exact hpp.1
  have hz_inter : z ∈ (tetrahedronFinset H e₁ : Set _) ∩ tetrahedronFinset H e₂ :=
    ⟨hzT1, hf₂ z hz_mem⟩
  rw [hInter, Set.mem_singleton_iff] at hz_inter
  rwa [← hz_inter]

private lemma case2b_aux (hcf : H.CliqueFree 3)
    (hadj : ∀ e : H.edgeSet, ∃ e' : H.edgeSet, e' ≠ e ∧ ∃ w : W, w ∈ e.1 ∧ w ∈ e'.1)
    {S : Set (EdgeTetrahedronVertex H)}
    (h2 : ∀ T, IsTypeITetrahedron (edgeTetrahedronNetwork H) T →
      2 ≤ (S ∩ cubicSet (edgeTetrahedronNetwork H) (T : Set _)).ncard)
    (h3 : ∀ T, IsTypeIITetrahedron (edgeTetrahedronNetwork H) T →
      1 ≤ (S ∩ cubicSet (edgeTetrahedronNetwork H) (T : Set _)).ncard)
    {e₁ e₂ : H.edgeSet} (hne : e₁ ≠ e₂) {v₀ : W} (hv1 : v₀ ∈ e₁.1) (hv2 : v₀ ∈ e₂.1)
    {z₁ z₂ : EdgeTetrahedronVertex H}
    (hz₁T : z₁ ∈ tetrahedronFinset H e₁) (hz₁ne : z₁ ≠ .inl v₀)
    (hz₁nc : ¬ IsCubicVertex (edgeTetrahedronNetwork H) z₁)
    (hz₂T : z₂ ∈ tetrahedronFinset H e₂) (hz₂ne : z₂ ≠ .inl v₀)
    (heq : ∀ s ∈ S, (edgeTetrahedronNetwork H).edgeEDist s s(.inl v₀, z₁) =
      (edgeTetrahedronNetwork H).edgeEDist s s(.inl v₀, z₂)) : False := by
  let G := edgeTetrahedronNetwork H
  have h1_noninl : ∃ w₁ : W, z₁ = .inl w₁ ∧ w₁ ∈ e₁.1 := by
    rcases (mem_tetrahedronFinset H).mp hz₁T with ⟨w₁, hw₁, hw₁e⟩ | ⟨i, rfl⟩
    · exact ⟨w₁, hw₁, hw₁e⟩
    · exact absurd (isCubicVertex_inr_edgeTetrahedronNetwork H _) hz₁nc
  obtain ⟨w₁, rfl, hw₁e⟩ := h1_noninl
  have hw₁_ne : w₁ ≠ v₀ := fun h ↦ hz₁ne (congrArg Sum.inl h)
  have hw₁_eq : s(v₀, w₁) = e₁.1 := ((Sym2.mem_and_mem_iff hw₁_ne.symm).mp ⟨hv1, hw₁e⟩).symm
  have hdeg_pos : 1 ≤ H.degree w₁ := by
    have hadj1 : H.Adj w₁ v₀ := by have h := e₁.2; rw [← hw₁_eq] at h; exact h.symm
    classical
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v₀, (mem_neighborFinset H w₁ v₀).mpr hadj1⟩
  have hdeg_ne1 : H.degree w₁ ≠ 1 :=
    mt (isCubicVertex_inl_edgeTetrahedronNetwork_iff H w₁).mpr hz₁nc
  have hdeg2 : 2 ≤ H.degree w₁ := by omega
  obtain ⟨e', he', hw1'⟩ := exists_other_edge_of_two_le_degree hdeg2 e₁
  obtain ⟨r, hrS, hrC⟩ := exists_cubic_mem_of_conditions hadj h2 h3 e'
  have hrp := (mem_cubicSet G).mp hrC
  have hr_ne_w1 : r ≠ .inl w₁ := fun h ↦ hz₁nc (h ▸ hrp.2)
  have hadj_r_w1 : G.Adj r (.inl w₁) :=
    ((isTetrahedron_def G _).mp (isTetrahedron_tetrahedronFinset H e')).isClique hrp.1
      ((mem_tetrahedronFinset H).mpr (Or.inl ⟨w₁, rfl, hw1'⟩)) hr_ne_w1
  have hr_f1 : G.edgeEDist r s(.inl v₀, .inl w₁) ≤ 1 := by
    rw [edgeEDist_mk]
    exact min_le_of_right_le (edist_eq_one_iff_adj.mpr hadj_r_w1).le
  obtain ⟨hdv₀, hdz₂⟩ :=
    not_adj_of_cubic_mem_other hne hv1 hv2 hw₁_eq hcf he' hw1' hrp.1 hrp.2 hz₂T hz₂ne
  have hr_f2 : 2 ≤ G.edgeEDist r s(.inl v₀, z₂) := by rw [edgeEDist_mk]; exact le_min hdv₀ hdz₂
  have heqr : G.edgeEDist r s(.inl v₀, .inl w₁) = G.edgeEDist r s(.inl v₀, z₂) := heq r hrS
  rw [heqr] at hr_f1
  exact absurd (hr_f2.trans hr_f1) (by decide)

/-- Repaired sufficiency criterion for edge resolving sets on `edgeTetrahedronNetwork H`:
whenever `H` is locally finite, triangle-free (`H.CliqueFree 3`), and has no isolated edges
(every edge shares an endpoint with another edge), any vertex set `S` satisfying the three
cubic-set conditions (twin tetrahedron `|C \ S| ≤ 1`, Type I `|S ∩ C| ≥ 2`, Type II `|S ∩ C| ≥ 1`)
is an edge resolving set of `edgeTetrahedronNetwork H`. -/
theorem isEdgeMetricGenerator_of_cubic_conditions (hcf : H.CliqueFree 3)
    (hadj : ∀ e : H.edgeSet, ∃ e' : H.edgeSet, e' ≠ e ∧ ∃ w : W, w ∈ e.1 ∧ w ∈ e'.1)
    {S : Set (EdgeTetrahedronVertex H)}
    (h1 : ∀ T₁ T₂ v₀, IsTwinTetrahedron (edgeTetrahedronNetwork H) T₁ T₂ v₀ →
      (cubicSet (edgeTetrahedronNetwork H) ((T₁ : Set _) ∪ T₂) \ S).ncard ≤ 1)
    (h2 : ∀ T, IsTypeITetrahedron (edgeTetrahedronNetwork H) T →
      2 ≤ (S ∩ cubicSet (edgeTetrahedronNetwork H) (T : Set _)).ncard)
    (h3 : ∀ T, IsTypeIITetrahedron (edgeTetrahedronNetwork H) T →
      1 ≤ (S ∩ cubicSet (edgeTetrahedronNetwork H) (T : Set _)).ncard) :
    (edgeTetrahedronNetwork H).IsEdgeMetricGenerator S := by
  classical
  let G := edgeTetrahedronNetwork H
  intro f₁ f₂ hfne
  by_contra hnone; push Not at hnone
  obtain ⟨e₁, hf₁⟩ := exists_edge_mem_edgeSet_of_network_edge (f := f₁)
  obtain ⟨e₂, hf₂⟩ := exists_edge_mem_edgeSet_of_network_edge (f := f₂)
  by_cases heq : e₁ = e₂
  · subst heq
    let T := tetrahedronFinset H e₁
    rcases e₁ with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ u v =>
      let e : H.edgeSet := ⟨s(u, v), he₀⟩
      rcases isTypeI_or_isTypeII_tetrahedronFinset he₀ (hadj e) with hI | hII
      · have hI' := (isTypeITetrahedron_def G T).mp hI
        have hC_sub : cubicSet G (T : Set _) ⊆ (T : Set _) :=
          fun _ hx ↦ ((mem_cubicSet G).mp hx).1
        have hv₀_ex : ∃ w₀ ∈ e.1, ¬ IsCubicVertex G (.inl w₀) := by
          by_contra hnot; push Not at hnot
          have hCT : cubicSet G (T : Set _) = (T : Set _) := by
            refine Set.Subset.antisymm hC_sub fun x hx ↦ (mem_cubicSet G).mpr ⟨hx, ?_⟩
            rcases (mem_tetrahedronFinset H).mp (Finset.mem_coe.mp hx) with
              ⟨w, rfl, hw⟩ | ⟨i, rfl⟩
            · exact hnot w hw
            · exact isCubicVertex_inr_edgeTetrahedronNetwork H _
          have hcard : (cubicSet G (T : Set _)).ncard = 4 := by
            rw [hCT, Set.ncard_coe_finset, card_tetrahedronFinset]
          have h3' := hI'.2
          omega
        obtain ⟨w₀, hw₀, hv₀nc⟩ := hv₀_ex
        have hv₀T : (.inl w₀ : EdgeTetrahedronVertex H) ∈ T :=
          (mem_tetrahedronFinset H).mpr (Or.inl ⟨w₀, rfl, hw₀⟩)
        obtain ⟨s, hsS, hs_iff⟩ := exists_cubic_mem_edgeEDist_eq_one_iff hadj h2 h3 e hw₀ hv₀nc
        have hS_fin : (S ∩ cubicSet G (T : Set _)).Finite :=
          T.finite_toSet.subset fun _ hx ↦ hC_sub hx.2
        have h2c : 1 < (S ∩ cubicSet G (T : Set _)).ncard := lt_of_lt_of_le (by omega) (h2 T hI)
        obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ := (Set.one_lt_ncard hS_fin).mp h2c
        have hc₁p := (mem_cubicSet G).mp hc₁.2
        have hc₂p := (mem_cubicSet G).mp hc₂.2
        have h_eq := sym2_eq_of_mem_three_of_four (card_tetrahedronFinset H _)
          hv₀T hc₁p.1 hc₂p.1 (fun h ↦ hv₀nc (h ▸ hc₁p.2)) (fun h ↦ hv₀nc (h ▸ hc₂p.2)) hc₁₂
          (G.not_isDiag_of_mem_edgeSet f₁.2) (G.not_isDiag_of_mem_edgeSet f₂.2) hf₁ hf₂
          (by rw [← hs_iff f₁ hf₁, ← hs_iff f₂ hf₂, hnone s hsS])
          (by rw [← G.edgeEDist_eq_zero_iff (v := c₁) (e := f₁.1),
                  ← G.edgeEDist_eq_zero_iff (v := c₁) (e := f₂.1), hnone c₁ hc₁.1])
          (by rw [← G.edgeEDist_eq_zero_iff (v := c₂) (e := f₁.1),
                  ← G.edgeEDist_eq_zero_iff (v := c₂) (e := f₂.1), hnone c₂ hc₂.1])
        exact hfne (Subtype.ext h_eq)
      · have hII' := (isTypeIITetrahedron_def G T).mp hII
        have hC_sub : cubicSet G (T : Set _) ⊆ (T : Set _) :=
          fun _ hx ↦ ((mem_cubicSet G).mp hx).1
        have h_nc : ∀ w ∈ e.1, ¬ IsCubicVertex G (.inl w) := by
          intro w hw hcw
          have hsub : ({.inl w, .inr (e, 0), .inr (e, 1)} : Set (EdgeTetrahedronVertex H)) ⊆
              cubicSet G (T : Set _) := by
            intro x hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl
            · exact (mem_cubicSet G).mpr
                ⟨(mem_tetrahedronFinset H).mpr (Or.inl ⟨w, rfl, hw⟩), hcw⟩
            · exact (mem_cubicSet G).mpr ⟨(mem_tetrahedronFinset H).mpr (Or.inr ⟨0, rfl⟩),
                isCubicVertex_inr_edgeTetrahedronNetwork H _⟩
            · exact (mem_cubicSet G).mpr ⟨(mem_tetrahedronFinset H).mpr (Or.inr ⟨1, rfl⟩),
                isCubicVertex_inr_edgeTetrahedronNetwork H _⟩
          have hcard := Set.ncard_le_ncard hsub (T.finite_toSet.subset hC_sub)
          rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
            Set.ncard_singleton] at hcard
          have h2' := hII'.2
          omega
        have hu_mem : u ∈ e.1 := Sym2.mem_mk_left u v
        have hv_mem : v ∈ e.1 := Sym2.mem_mk_right u v
        have hu_nc : ¬ IsCubicVertex G (.inl u) := h_nc u hu_mem
        have hv_nc : ¬ IsCubicVertex G (.inl v) := h_nc v hv_mem
        obtain ⟨s, hsS, hs_iff⟩ :=
          exists_cubic_mem_edgeEDist_eq_one_iff hadj h2 h3 e hu_mem hu_nc
        obtain ⟨t, htS, ht_iff⟩ :=
          exists_cubic_mem_edgeEDist_eq_one_iff hadj h2 h3 e hv_mem hv_nc
        obtain ⟨c, hcS, hcC⟩ := exists_cubic_mem_of_conditions hadj h2 h3 e
        have hcp := (mem_cubicSet G).mp hcC
        have huT : (.inl u : EdgeTetrahedronVertex H) ∈ T :=
          (mem_tetrahedronFinset H).mpr (Or.inl ⟨u, rfl, hu_mem⟩)
        have hvT : (.inl v : EdgeTetrahedronVertex H) ∈ T :=
          (mem_tetrahedronFinset H).mpr (Or.inl ⟨v, rfl, hv_mem⟩)
        have h_eq := sym2_eq_of_mem_three_of_four (card_tetrahedronFinset H _)
          huT hvT hcp.1 (fun h ↦ he₀.ne (Sum.inl_injective h))
          (fun h ↦ hu_nc (h ▸ hcp.2)) (fun h ↦ hv_nc (h ▸ hcp.2))
          (G.not_isDiag_of_mem_edgeSet f₁.2) (G.not_isDiag_of_mem_edgeSet f₂.2) hf₁ hf₂
          (by rw [← hs_iff f₁ hf₁, ← hs_iff f₂ hf₂, hnone s hsS])
          (by rw [← ht_iff f₁ hf₁, ← ht_iff f₂ hf₂, hnone t htS])
          (by rw [← G.edgeEDist_eq_zero_iff (v := c) (e := f₁.1),
                  ← G.edgeEDist_eq_zero_iff (v := c) (e := f₂.1), hnone c hcS])
        exact hfne (Subtype.ext h_eq)
  · let T₁ := tetrahedronFinset H e₁
    let T₂ := tetrahedronFinset H e₂
    by_cases hshare : ∃ v₀ : W, v₀ ∈ e₁.1 ∧ v₀ ∈ e₂.1
    · obtain ⟨v₀, hv1, hv2⟩ := hshare
      have hTwin := isTwinTetrahedron_of_adjacent_edges H heq hv1 hv2
      have hInter := ((isTwinTetrahedron_def G T₁ T₂ (.inl v₀)).mp hTwin).2.2
      have hv₀_f2 : (.inl v₀ : EdgeTetrahedronVertex H) ∈ f₂.1 :=
        mem_inter_of_adjacent_edges_eq hadj h2 h3 heq hv1 hv2 hf₁ hf₂ hnone
      have hv₀_f1 : (.inl v₀ : EdgeTetrahedronVertex H) ∈ f₁.1 :=
        mem_inter_of_adjacent_edges_eq hadj h2 h3 (Ne.symm heq) hv2 hv1 hf₂ hf₁
          (fun s hs ↦ (hnone s hs).symm)
      let z₁ := Sym2.Mem.other hv₀_f1
      let z₂ := Sym2.Mem.other hv₀_f2
      have hz₁_eq : s(.inl v₀, z₁) = f₁.1 := Sym2.other_spec hv₀_f1
      have hz₂_eq : s(.inl v₀, z₂) = f₂.1 := Sym2.other_spec hv₀_f2
      have hz₁_adj : G.Adj (.inl v₀) z₁ := by have h := f₁.2; rwa [← hz₁_eq] at h
      have hz₂_adj : G.Adj (.inl v₀) z₂ := by have h := f₂.2; rwa [← hz₂_eq] at h
      have hz₁ne : z₁ ≠ .inl v₀ := hz₁_adj.ne.symm
      have hz₂ne : z₂ ≠ .inl v₀ := hz₂_adj.ne.symm
      have hz₁T : z₁ ∈ T₁ := hf₁ z₁ (by rw [← hz₁_eq]; simp)
      have hz₂T : z₂ ∈ T₂ := hf₂ z₂ (by rw [← hz₂_eq]; simp)
      have hz₁_not_S : z₁ ∉ S := fun hz1S ↦ by
        have hd := hnone z₁ hz1S
        rw [(G.edgeEDist_eq_zero_iff).mpr (by rw [← hz₁_eq]; simp)] at hd
        have hmem : z₁ ∈ (T₁ : Set _) ∩ T₂ :=
          ⟨hz₁T, hf₂ z₁ ((G.edgeEDist_eq_zero_iff).mp hd.symm)⟩
        rw [hInter, Set.mem_singleton_iff] at hmem
        exact hz₁ne hmem
      have hz₂_not_S : z₂ ∉ S := fun hz2S ↦ by
        have hd := hnone z₂ hz2S
        have hz2_0 : G.edgeEDist z₂ f₂.1 = 0 :=
          (G.edgeEDist_eq_zero_iff).mpr (by rw [← hz₂_eq]; simp)
        rw [hz2_0] at hd
        have hmem : z₂ ∈ (T₁ : Set _) ∩ T₂ :=
          ⟨hf₁ z₂ ((G.edgeEDist_eq_zero_iff).mp hd), hz₂T⟩
        rw [hInter, Set.mem_singleton_iff] at hmem
        exact hz₂ne hmem
      have hz₁₂ : z₁ ≠ z₂ := fun h ↦ hfne (Subtype.ext (hz₁_eq.symm.trans (h ▸ hz₂_eq)))
      have hnotBoth : ¬ IsCubicVertex G z₁ ∨ ¬ IsCubicVertex G z₂ := by
        by_contra hboth; push Not at hboth
        have hsub : ({z₁, z₂} : Set (EdgeTetrahedronVertex H)) ⊆
            cubicSet G ((T₁ : Set _) ∪ T₂) \ S := by
          rintro x (rfl | hx')
          · exact ⟨(mem_cubicSet G).mpr ⟨Or.inl hz₁T, hboth.1⟩, hz₁_not_S⟩
          · rw [Set.mem_singleton_iff.mp hx']
            exact ⟨(mem_cubicSet G).mpr ⟨Or.inr hz₂T, hboth.2⟩, hz₂_not_S⟩
        have hfin : (cubicSet G ((T₁ : Set _) ∪ T₂) \ S).Finite :=
          ((T₁ : Set _) ∪ T₂).toFinite.subset fun _ hx ↦ ((mem_cubicSet G).mp hx.1).1
        have hcard := Set.ncard_le_ncard hsub hfin
        rw [Set.ncard_pair hz₁₂] at hcard
        have h1' : (cubicSet G ((T₁ : Set _) ∪ T₂) \ S).ncard ≤ 1 := h1 T₁ T₂ (.inl v₀) hTwin
        omega
      rcases hnotBoth with hz₁nc | hz₂nc
      · exact case2b_aux hcf hadj h2 h3 heq hv1 hv2 hz₁T hz₁ne hz₁nc hz₂T hz₂ne
          (fun s hs ↦ by simpa [hz₁_eq, hz₂_eq] using hnone s hs)
      · exact case2b_aux hcf hadj h2 h3 (Ne.symm heq) hv2 hv1 hz₂T hz₂ne hz₂nc hz₁T hz₁ne
          (fun s hs ↦ by simpa [hz₁_eq, hz₂_eq] using (hnone s hs).symm)
    · push Not at hshare
      have hdisj :
          (T₁ : Set (EdgeTetrahedronVertex H)) ∩ (T₂ : Set (EdgeTetrahedronVertex H)) = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz1 hz2
        rcases (mem_tetrahedronFinset H).mp hz1 with ⟨w, rfl, hw1⟩ | ⟨i, rfl⟩
        · rcases (mem_tetrahedronFinset H).mp hz2 with ⟨w', hw', hw2⟩ | ⟨j, hj⟩
          · cases hw'; exact hshare w hw1 hw2
          · simp at hj
        · rcases (mem_tetrahedronFinset H).mp hz2 with ⟨w', hw', _⟩ | ⟨j, hj⟩
          · simp at hw'
          · exact heq (Prod.mk.inj (Sum.inr.inj hj)).1
      obtain ⟨x₁, hx₁S, hx₁C⟩ := exists_cubic_mem_of_conditions hadj h2 h3 e₁
      have hx₁p := (mem_cubicSet G).mp hx₁C
      have hx₁_f1 := edgeEDist_le_one_of_mem_tetrahedron hx₁p.1 hf₁
      have hx₁eq : G.edgeEDist x₁ f₁.1 = G.edgeEDist x₁ f₂.1 := hnone x₁ hx₁S
      obtain ⟨y, hy_mem, hy_le⟩ := exists_mem_edge_edist_le_one (hx₁eq ▸ hx₁_f1)
      have hyT1 : y ∈ T₁ := by
        rcases edist_le_one_iff_adj_or_eq.mp hy_le with hadj_xy | rfl
        · exact (mem_of_adj_of_isTetrahedron_of_isCubicVertex
            (isTetrahedron_tetrahedronFinset H e₁) hx₁p.1 hx₁p.2 hadj_xy).1
        · exact hx₁p.1
      have hy_inter : y ∈ (T₁ : Set _) ∩ T₂ := ⟨hyT1, hf₂ y hy_mem⟩
      rw [hdisj] at hy_inter
      exact hy_inter

end RepairedLemmaTwo

end

end Papers.arxiv_2406_07019
