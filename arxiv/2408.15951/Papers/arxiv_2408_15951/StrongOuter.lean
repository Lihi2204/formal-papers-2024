module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, Sandi Klavžar, Dorota
   Kuziak, Jing Tian, "General position problems in strong and lexicographic products of
   graphs", arXiv:2408.15951v1, https://arxiv.org/abs/2408.15951v1, DOI:
   https://doi.org/10.1007/s40314-025-03547-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15951.Defs
public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity

import Papers.arxiv_2408_15951.OuterGeneralPosition
import PaperLib.Combinatorics.SpectralGraph.ShannonPower

/-!
# Total and Outer General Position Numbers of Strong Products (`arXiv:2408.15951v1`, Section 4.1)

This module formalizes the first half of the strong-product theory from Dokyeesun, Klavžar,
Kuziak, and Tian (2024), *"General position problems in strong and lexicographic products of
graphs"*:

1. **Simplicial vertices and total general position** (Lemma 4.1, Corollary 4.2): exact product
   characterizations `(G ⊠ H).simplicialVerts = G.simplicialVerts ×ˢ H.simplicialVerts`
   (`simplicialVerts_strongProd`) and
   `(G ⊠ H).totalGeneralPositionNumber = G.simplicialNumber * H.simplicialNumber`
   (`totalGeneralPositionNumber_strongProd`, `totalGeneralPositionNumber_strongProd_eq_mul`).
2. **Mutually maximally distant pairs in strong products** (Lemma 4.3): full characterization of
   `(G ⊠ H).IsMutuallyMaximallyDistant` for distinct pairs on connected graphs and for all pairs on
   connected nontrivial graphs.
3. **Outer general position bounds and exact evaluations** (Theorem 4.4): lower and upper bounds
   `G.outerGeneralPositionNumber * H.outerGeneralPositionNumber ≤`
   `(G ⊠ H).outerGeneralPositionNumber ≤`
   `strongResolvingBoundaryNum G * strongResolvingBoundaryNum H`, block-graph sharpness, and the
   strict separation `4 < 5 < 25` on `cycleGraph 5 ⊠ cycleGraph 5`.
4. **Diameter-two twin-free strong powers** (Proposition 4.5): preservation of true-twin-freeness
   and diameter `2` under strong products and strong powers, yielding
   `(G.strongPow k).outerGeneralPositionNumber = (G.strongPow k).indepNum` for `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2408_15951

open SimpleGraph
open scoped SimpleGraph

/-! ### 1. Simplicial Vertices and Total General Position of Strong Products -/

section SimplicialAndTotalGP

private lemma isClique_closedNeighborSet_iff {V : Type*} (G : SimpleGraph V) (v : V) :
    G.IsClique (G.closedNeighborSet v) ↔ G.IsSimplicial v := by
  rw [isSimplicial_iff]
  refine ⟨fun h ↦ h.subset (G.neighborSet_subset_closedNeighborSet v), fun h x hx y hy hxy ↦ ?_⟩
  rw [mem_closedNeighborSet] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact (hxy rfl).elim
  · exact hy
  · exact hx.symm
  · exact h hx hy hxy

/-- Simplicial vertices of a strong product factor as the Cartesian product of the factor
simplicial vertex sets. -/
theorem simplicialVerts_strongProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).simplicialVerts = G.simplicialVerts ×ˢ H.simplicialVerts := by
  ext ⟨g, h⟩
  simp only [mem_simplicialVerts_iff, Set.mem_prod, ← isClique_closedNeighborSet_iff,
    closedNeighborSet_strongProd]
  constructor
  · intro hcl
    refine ⟨fun x₁ hx₁ x₂ hx₂ hxne ↦ ?_, fun y₁ hy₁ y₂ hy₂ hyne ↦ ?_⟩
    · exact strongProd_adj_left.mp (hcl (Set.mk_mem_prod hx₁ (H.self_mem_closedNeighborSet h))
        (Set.mk_mem_prod hx₂ (H.self_mem_closedNeighborSet h))
        (fun heq ↦ hxne (congrArg Prod.fst heq)))
    · exact strongProd_adj_right.mp (hcl (Set.mk_mem_prod (G.self_mem_closedNeighborSet g) hy₁)
        (Set.mk_mem_prod (G.self_mem_closedNeighborSet g) hy₂)
        (fun heq ↦ hyne (congrArg Prod.snd heq)))
  · rintro ⟨hg, hh⟩ ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩ hne
    rw [strongProd_adj]
    refine ⟨hne, ?_, ?_⟩
    · by_cases ha : a₁ = a₂
      · exact Or.inl ha
      · exact Or.inr (hg ha₁ ha₂ ha)
    · by_cases hb : b₁ = b₂
      · exact Or.inl hb
      · exact Or.inr (hh hb₁ hb₂ hb)

/-- The simplicial number is multiplicative under the strong product of graphs. -/
theorem simplicialNumber_strongProd {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).simplicialNumber = G.simplicialNumber * H.simplicialNumber := by
  rw [simplicialNumber_def, simplicialNumber_def, simplicialNumber_def,
    simplicialVerts_strongProd, Set.ncard_prod]

/-- The total general position number of a strong product equals the product of the simplicial
numbers of its factors. -/
theorem totalGeneralPositionNumber_strongProd {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).totalGeneralPositionNumber = G.simplicialNumber * H.simplicialNumber := by
  rw [totalGeneralPositionNumber_eq_simplicialNumber, simplicialNumber_strongProd]

/-- The total general position number is multiplicative under the strong product of graphs. -/
theorem totalGeneralPositionNumber_strongProd_eq_mul {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊠ H).totalGeneralPositionNumber =
      G.totalGeneralPositionNumber * H.totalGeneralPositionNumber := by
  rw [totalGeneralPositionNumber_strongProd, totalGeneralPositionNumber_eq_simplicialNumber,
    totalGeneralPositionNumber_eq_simplicialNumber]

end SimplicialAndTotalGP

/-! ### 2. Mutually Maximally Distant Vertices in Strong Products -/

section MutuallyMaximallyDistantStrongProd

private lemma isMaximallyDistant_strongProd_of_dist_lt_left {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    {g g' : V} {h h' : W} (hlt : H.dist h h' < G.dist g g') :
    (G ⊠ H).IsMaximallyDistant (g, h) (g', h') ↔ G.IsMaximallyDistant g g' := by
  have hGH : (G ⊠ H).Connected := hG.strongProd hH
  rw [isMaximallyDistant_iff_dist (hGH (g, h) (g', h')), isMaximallyDistant_iff_dist (hG g g')]
  rw [dist_strongProd hG hH, max_eq_left hlt.le]
  constructor
  · intro hmax a ha
    have hle := hmax (a, h) ((mem_neighborSet (G ⊠ H) (g, h) (a, h)).mpr
      (strongProd_adj_left.mpr ((mem_neighborSet G g a).mp ha)))
    rw [dist_strongProd hG hH] at hle
    dsimp only at hle
    exact (le_max_left _ _).trans hle
  · intro hmax ⟨a, b⟩ hab
    rw [mem_neighborSet, strongProd_adj] at hab
    rw [dist_strongProd hG hH]
    dsimp only
    refine max_le ?_ ?_
    · rcases hab.2.1 with rfl | ha
      · rw [SimpleGraph.dist_comm]
      · exact hmax a ((mem_neighborSet G g a).mpr ha)
    · have htri : H.dist h' b ≤ H.dist h' h + H.dist h b := hH.dist_triangle
      have hhb : H.dist h b ≤ 1 := by
        rcases hab.2.2 with rfl | hb
        · simp
        · rw [dist_eq_one_iff_adj.mpr hb]
      rw [SimpleGraph.dist_comm (G := H) (u := h') (v := h)] at htri
      omega

private lemma isMaximallyDistant_strongProd_of_dist_lt_right {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    {g g' : V} {h h' : W} (hlt : G.dist g g' < H.dist h h') :
    (G ⊠ H).IsMaximallyDistant (g, h) (g', h') ↔ H.IsMaximallyDistant h h' := by
  rw [← (Iso.strongProdComm (G := G) (H := H)).isMaximallyDistant_iff (g, h) (g', h')]
  exact isMaximallyDistant_strongProd_of_dist_lt_left hH hG hlt

private lemma isMaximallyDistant_strongProd_of_dist_eq {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    {g g' : V} {h h' : W} (heq : G.dist g g' = H.dist h h') :
    (G ⊠ H).IsMaximallyDistant (g, h) (g', h') ↔
      G.IsMaximallyDistant g g' ∧ H.IsMaximallyDistant h h' := by
  have hGH : (G ⊠ H).Connected := hG.strongProd hH
  rw [isMaximallyDistant_iff_dist (hGH (g, h) (g', h')),
    isMaximallyDistant_iff_dist (hG g g'), isMaximallyDistant_iff_dist (hH h h'),
    dist_strongProd hG hH, heq, max_self]
  constructor
  · intro hmax
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hle := hmax (a, h) ((mem_neighborSet (G ⊠ H) (g, h) (a, h)).mpr
        (strongProd_adj_left.mpr ((mem_neighborSet G g a).mp ha)))
      rw [dist_strongProd hG hH] at hle
      dsimp only at hle
      exact (le_max_left _ _).trans hle
    · have hle := hmax (g, b) ((mem_neighborSet (G ⊠ H) (g, h) (g, b)).mpr
        (strongProd_adj_right.mpr ((mem_neighborSet H h b).mp hb)))
      rw [dist_strongProd hG hH] at hle
      dsimp only at hle
      exact (le_max_right _ _).trans hle
  · rintro ⟨h1, h2⟩ ⟨a, b⟩ hab
    rw [mem_neighborSet, strongProd_adj] at hab
    rw [dist_strongProd hG hH]
    dsimp only
    refine max_le ?_ ?_
    · rcases hab.2.1 with rfl | ha
      · rw [SimpleGraph.dist_comm, heq]
      · exact h1 a ((mem_neighborSet G g a).mpr ha)
    · rcases hab.2.2 with rfl | hb
      · rw [SimpleGraph.dist_comm]
      · exact h2 b ((mem_neighborSet H h b).mpr hb)

/-- Characterization of mutually maximally distant distinct pairs in the strong product of
connected graphs. -/
theorem isMutuallyMaximallyDistant_strongProd_iff_of_ne {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    {g g' : V} {h h' : W} (hne : (g, h) ≠ (g', h')) :
    (G ⊠ H).IsMutuallyMaximallyDistant (g, h) (g', h') ↔
      (G.IsMutuallyMaximallyDistant g g' ∧ H.IsMutuallyMaximallyDistant h h') ∨
        (G.IsMutuallyMaximallyDistant g g' ∧ h = h') ∨
        (H.IsMutuallyMaximallyDistant h h' ∧ g = g') ∨
        (G.IsMutuallyMaximallyDistant g g' ∧ H.dist h h' < G.dist g g') ∨
        (H.IsMutuallyMaximallyDistant h h' ∧ G.dist g g' < H.dist h h') := by
  rw [isMutuallyMaximallyDistant_iff]
  rcases lt_trichotomy (G.dist g g') (H.dist h h') with hlt | heq | hgt
  · have hlt' : G.dist g' g < H.dist h' h := by
      rwa [SimpleGraph.dist_comm (G := G) (u := g') (v := g),
        SimpleGraph.dist_comm (G := H) (u := h') (v := h)]
    have hne_h : h ≠ h' := fun e ↦ by simp [e] at hlt
    rw [isMaximallyDistant_strongProd_of_dist_lt_right hG hH hlt,
      isMaximallyDistant_strongProd_of_dist_lt_right hG hH hlt']
    have hnot : ¬ H.dist h h' < G.dist g g' := by omega
    rw [← isMutuallyMaximallyDistant_iff]
    tauto
  · have hpos : 0 < G.dist g g' ∧ 0 < H.dist h h' := by
      rcases ne_or_eq g g' with hg | rfl
      · have hgpos : 0 < G.dist g g' := hG.pos_dist_of_ne hg
        exact ⟨hgpos, heq ▸ hgpos⟩
      · have hh : h ≠ h' := fun e ↦ hne (Prod.ext rfl e)
        have hhpos : 0 < H.dist h h' := hH.pos_dist_of_ne hh
        exact ⟨heq ▸ hhpos, hhpos⟩
    have hne_g : g ≠ g' := fun e ↦ by simp [e] at hpos
    have hne_h : h ≠ h' := fun e ↦ by simp [e] at hpos
    have heq' : G.dist g' g = H.dist h' h := by
      rw [SimpleGraph.dist_comm (G := G) (u := g') (v := g),
        SimpleGraph.dist_comm (G := H) (u := h') (v := h), heq]
    rw [isMaximallyDistant_strongProd_of_dist_eq hG hH heq,
      isMaximallyDistant_strongProd_of_dist_eq hG hH heq']
    have hnl : ¬ H.dist h h' < G.dist g g' := by omega
    have hnr : ¬ G.dist g g' < H.dist h h' := by omega
    simp only [isMutuallyMaximallyDistant_iff, hne_g, hne_h, hnl, hnr, and_false, false_or]
    tauto
  · have hgt' : H.dist h' h < G.dist g' g := by
      rwa [SimpleGraph.dist_comm (G := H) (u := h') (v := h),
        SimpleGraph.dist_comm (G := G) (u := g') (v := g)]
    have hne_g : g ≠ g' := fun e ↦ by simp [e] at hgt
    rw [isMaximallyDistant_strongProd_of_dist_lt_left hG hH hgt,
      isMaximallyDistant_strongProd_of_dist_lt_left hG hH hgt']
    have hnot : ¬ G.dist g g' < H.dist h h' := by omega
    rw [← isMutuallyMaximallyDistant_iff]
    tauto

/-- Characterization of mutually maximally distant pairs in the strong product of connected
graphs on nontrivial vertex types. -/
theorem isMutuallyMaximallyDistant_strongProd_iff {V W : Type*} [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (g g' : V) (h h' : W) :
    (G ⊠ H).IsMutuallyMaximallyDistant (g, h) (g', h') ↔
      (G.IsMutuallyMaximallyDistant g g' ∧ H.IsMutuallyMaximallyDistant h h') ∨
        (G.IsMutuallyMaximallyDistant g g' ∧ h = h') ∨
        (H.IsMutuallyMaximallyDistant h h' ∧ g = g') ∨
        (G.IsMutuallyMaximallyDistant g g' ∧ H.dist h h' < G.dist g g') ∨
        (H.IsMutuallyMaximallyDistant h h' ∧ G.dist g g' < H.dist h h') := by
  by_cases heq : (g, h) = (g', h')
  · cases heq
    have hGH : (G ⊠ H).Connected := hG.strongProd hH
    have hng : ¬ G.IsMutuallyMaximallyDistant g g :=
      (hG.strongResolvingGraph_adj_iff g g).not.mp (G.strongResolvingGraph.loopless.irrefl g)
    have hnh : ¬ H.IsMutuallyMaximallyDistant h h :=
      (hH.strongResolvingGraph_adj_iff h h).not.mp (H.strongResolvingGraph.loopless.irrefl h)
    have hngh : ¬ (G ⊠ H).IsMutuallyMaximallyDistant (g, h) (g, h) :=
      (hGH.strongResolvingGraph_adj_iff (g, h) (g, h)).not.mp
        ((G ⊠ H).strongResolvingGraph.loopless.irrefl (g, h))
    simp only [hng, hnh, hngh, false_and, and_false, or_self]
  · exact isMutuallyMaximallyDistant_strongProd_iff_of_ne hG hH heq

end MutuallyMaximallyDistantStrongProd

/-! ### 3. Outer General Position Bounds and $C_5 \boxtimes C_5$ -/

section OuterGeneralPositionStrongProd

private lemma isTrueTwin_strongProd_aux {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ u v : V, ¬ G.IsTrueTwin u v) (hH : ∀ u v : W, ¬ H.IsTrueTwin u v)
    (p q : V × W) : ¬ (G ⊠ H).IsTrueTwin p q := by
  intro ht
  rw [isTrueTwin_iff_insert_neighborSet_eq, ← closedNeighborSet_def, ← closedNeighborSet_def,
    closedNeighborSet_strongProd, closedNeighborSet_strongProd] at ht
  rcases ht with ⟨hpq, heq⟩
  have hmem := Set.ext_iff.mp heq
  have hp1 : p.1 ∈ G.closedNeighborSet q.1 := ((hmem (p.1, p.2)).mp
    ⟨G.self_mem_closedNeighborSet p.1, H.self_mem_closedNeighborSet p.2⟩).1
  have hp2 : p.2 ∈ H.closedNeighborSet q.2 := ((hmem (p.1, p.2)).mp
    ⟨G.self_mem_closedNeighborSet p.1, H.self_mem_closedNeighborSet p.2⟩).2
  have hq1 : q.1 ∈ G.closedNeighborSet p.1 := ((hmem (q.1, q.2)).mpr
    ⟨G.self_mem_closedNeighborSet q.1, H.self_mem_closedNeighborSet q.2⟩).1
  have hq2 : q.2 ∈ H.closedNeighborSet p.2 := ((hmem (q.1, q.2)).mpr
    ⟨G.self_mem_closedNeighborSet q.1, H.self_mem_closedNeighborSet q.2⟩).2
  have h1 : G.closedNeighborSet p.1 = G.closedNeighborSet q.1 := Set.ext fun x ↦
    ⟨fun hx ↦ ((hmem (x, q.2)).mp ⟨hx, hq2⟩).1, fun hx ↦ ((hmem (x, p.2)).mpr ⟨hx, hp2⟩).1⟩
  have h2 : H.closedNeighborSet p.2 = H.closedNeighborSet q.2 := Set.ext fun y ↦
    ⟨fun hy ↦ ((hmem (q.1, y)).mp ⟨hq1, hy⟩).2, fun hy ↦ ((hmem (p.1, y)).mpr ⟨hp1, hy⟩).2⟩
  by_cases hg : p.1 = q.1
  · have hh : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hg h)
    rw [closedNeighborSet_def, closedNeighborSet_def] at h2
    exact hH p.2 q.2 (isTrueTwin_iff_insert_neighborSet_eq.mpr ⟨hh, h2⟩)
  · rw [closedNeighborSet_def, closedNeighborSet_def] at h1
    exact hG p.1 q.1 (isTrueTwin_iff_insert_neighborSet_eq.mpr ⟨hg, h1⟩)

private lemma thm_strong_upper_of_notMem_right {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) {S : Set (V × W)}
    (hS : (G ⊠ H).IsOuterGeneralPositionSet S) (h2 : 2 ≤ S.ncard)
    (hex : ∃ g h, (g, h) ∈ S ∧ h ∉ strongResolvingBoundary H) :
    S.ncard < strongResolvingBoundaryNum G * strongResolvingBoundaryNum H := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype W := Fintype.ofFinite W
  obtain ⟨g, h, hghS, hnh⟩ := hex
  have hnoH : ∀ h' : W, ¬ H.IsMutuallyMaximallyDistant h h' := fun h' hm ↦
    hnh ((mem_strongResolvingBoundary_iff_of_connected hH h).mpr ⟨h', hm⟩)
  have hGH : (G ⊠ H).Connected := hG.strongProd hH
  have hpair : S.Pairwise (G ⊠ H).IsMutuallyMaximallyDistant :=
    (hGH.isOuterGeneralPositionSet_iff_pairwise_isMutuallyMaximallyDistant h2).mp hS
  have hfiber_g : ∀ h' : W, (g, h') ∈ S → h' = h := by
    intro h' hh'S; by_contra hne
    have hm := hpair hghS hh'S fun e ↦ hne (congrArg Prod.snd e).symm
    rw [isMutuallyMaximallyDistant_strongProd_iff hG hH] at hm
    rcases hm with ⟨_, hm⟩ | ⟨_, e⟩ | ⟨hm, _⟩ | ⟨_, hlt⟩ | ⟨hm, _⟩
    · exact hnoH h' hm
    · exact hne e.symm
    · exact hnoH h' hm
    · simp at hlt
    · exact hnoH h' hm
  have hmmd_g : ∀ g' h', (g', h') ∈ S → g' ≠ g → G.IsMutuallyMaximallyDistant g g' := by
    intro g' h' hg'S hgne
    have hm := hpair hghS hg'S fun e ↦ hgne (congrArg Prod.fst e).symm
    rw [isMutuallyMaximallyDistant_strongProd_iff hG hH] at hm
    rcases hm with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
    · exact hm
    · exact hm
    · exact (hnoH h' hm).elim
    · exact hm
    · exact (hnoH h' hm).elim
  have hg_mem : g ∈ strongResolvingBoundary G := by
    have hsub : (S \ {(g, h)}).ncard ≠ 0 := by rw [Set.ncard_sdiff_singleton_of_mem hghS]; omega
    obtain ⟨p, hpS, hpne⟩ := Set.nonempty_of_ncard_ne_zero hsub
    have hpg : p.1 ≠ g := fun e ↦ hpne (Prod.ext e (hfiber_g p.2 (e ▸ hpS)))
    exact (mem_strongResolvingBoundary_iff G g).mpr ⟨p.1, hpg, hmmd_g p.1 p.2 hpS hpg⟩
  let Sf : Finset (V × W) := S.toFinset
  let Bf : Finset V := (strongResolvingBoundary G).toFinset
  let Pf : Finset V := Bf.erase g
  have hPf_card : Pf.card = strongResolvingBoundaryNum G - 1 := by
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr hg_mem), strongResolvingBoundaryNum_def,
      ← Set.ncard_coe_finset Bf, Set.coe_toFinset]
  have hfib_card : ∀ g' : V,
      (Sf.filter fun p : V × W ↦ p.1 = g').card ≤ strongResolvingBoundaryNum H := by
    intro g'
    let Ff : Finset W := (Sf.filter fun p : V × W ↦ p.1 = g').image Prod.snd
    have hFcard : Ff.card = (Sf.filter fun p : V × W ↦ p.1 = g').card := by
      refine Finset.card_image_of_injOn ?_
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h₁ h₂
      exact Prod.ext (h₁.2.trans h₂.2.symm) heq
    have hFcl : H.strongResolvingGraph.IsClique (Ff : Set W) := by
      intro b₁ hb₁ b₂ hb₂ hbne
      simp only [Ff, Finset.coe_image, Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
        at hb₁ hb₂
      obtain ⟨⟨a₁, b₁'⟩, ⟨h₁S, ha₁⟩, rfl⟩ := hb₁
      obtain ⟨⟨a₂, b₂'⟩, ⟨h₂S, ha₂⟩, rfl⟩ := hb₂
      dsimp only at ha₁ ha₂ hbne
      rw [ha₁] at h₁S; rw [ha₂] at h₂S
      have hne : (g', b₁') ≠ (g', b₂') := fun e ↦ hbne (Prod.mk.inj e).2
      have hm := hpair (Set.mem_toFinset.mp h₁S) (Set.mem_toFinset.mp h₂S) hne
      rw [isMutuallyMaximallyDistant_strongProd_iff hG hH] at hm
      refine (hH.strongResolvingGraph_adj_iff b₁' b₂').mpr ?_
      rcases hm with ⟨_, hm⟩ | ⟨_, e⟩ | ⟨hm, _⟩ | ⟨_, hlt⟩ | ⟨hm, _⟩
      · exact hm
      · exact (hbne e).elim
      · exact hm
      · simp at hlt
      · exact hm
    have hFogp : H.IsOuterGeneralPositionSet (Ff : Set W) :=
      (hH.isOuterGeneralPositionSet_iff_isClique_strongResolvingGraph _).mpr hFcl
    rw [← hFcard]
    exact (hFogp.card_le_outerGeneralPositionNumber).trans
      (outerGeneralPositionNumber_le_strongResolvingBoundaryNum hH)
  have hSf_sub :
      Sf ⊆ insert (g, h) (Pf.biUnion fun g' ↦ Sf.filter fun p : V × W ↦ p.1 = g') := by
    rintro ⟨a, b⟩ hab
    simp only [Finset.mem_insert, Finset.mem_biUnion, Pf, Finset.mem_erase, Finset.mem_filter]
    by_cases ha : a = g
    · exact Or.inl (Prod.ext ha (hfiber_g b (ha ▸ Set.mem_toFinset.mp hab)))
    · refine Or.inr ⟨a, ⟨ha, Set.mem_toFinset.mpr ?_⟩, hab, rfl⟩
      exact (mem_strongResolvingBoundary_iff G a).mpr
        ⟨g, Ne.symm ha, (hmmd_g a b (Set.mem_toFinset.mp hab) ha).symm⟩
  have hSf_card : Sf.card ≤ 1 + Pf.card * strongResolvingBoundaryNum H := by
    calc Sf.card
      _ ≤ (insert (g, h) (Pf.biUnion fun g' ↦ Sf.filter fun p : V × W ↦ p.1 = g')).card :=
          Finset.card_le_card hSf_sub
      _ ≤ 1 + (Pf.biUnion fun g' ↦ Sf.filter fun p : V × W ↦ p.1 = g').card := by
          have := Finset.card_insert_le (g, h)
            (Pf.biUnion fun g' ↦ Sf.filter fun p : V × W ↦ p.1 = g'); omega
      _ ≤ 1 + ∑ g' ∈ Pf, (Sf.filter fun p : V × W ↦ p.1 = g').card :=
          Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ _g' ∈ Pf, strongResolvingBoundaryNum H :=
          Nat.add_le_add_left (Finset.sum_le_sum fun g' _ ↦ hfib_card g') 1
      _ = 1 + Pf.card * strongResolvingBoundaryNum H := by simp
  have hbG_pos : 1 ≤ strongResolvingBoundaryNum G := by
    have : ({g} : Set V).ncard ≤ strongResolvingBoundaryNum G := by
      rw [strongResolvingBoundaryNum_def]
      exact Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hg_mem) (Set.toFinite _)
    simpa using this
  have hbH_ge2 : 2 ≤ strongResolvingBoundaryNum H :=
    (hH.two_le_outerGeneralPositionNumber).trans
      (outerGeneralPositionNumber_le_strongResolvingBoundaryNum hH)
  have hS_card : S.ncard = Sf.card := by rw [← Set.coe_toFinset S, Set.ncard_coe_finset]
  have hbound : 1 + (strongResolvingBoundaryNum G - 1) * strongResolvingBoundaryNum H <
      strongResolvingBoundaryNum G * strongResolvingBoundaryNum H := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hbG_pos; rw [hm, Nat.add_sub_cancel]; nlinarith
  calc S.ncard
    _ = Sf.card := hS_card
    _ ≤ 1 + Pf.card * strongResolvingBoundaryNum H := hSf_card
    _ = 1 + (strongResolvingBoundaryNum G - 1) * strongResolvingBoundaryNum H := by rw [hPf_card]
    _ < strongResolvingBoundaryNum G * strongResolvingBoundaryNum H := hbound

/-- Lower and upper bounds on `(G ⊠ H).outerGeneralPositionNumber` for finite connected
graphs on nontrivial vertex types. -/
theorem thm_strong_bounds {V W : Type*} [Finite V] [Finite W] [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    G.outerGeneralPositionNumber * H.outerGeneralPositionNumber ≤
        (G ⊠ H).outerGeneralPositionNumber ∧
      (G ⊠ H).outerGeneralPositionNumber ≤
        strongResolvingBoundaryNum G * strongResolvingBoundaryNum H := by
  have hGH : (G ⊠ H).Connected := hG.strongProd hH
  refine ⟨?_, ?_⟩
  · obtain ⟨X, hX, hXc⟩ := G.exists_isOuterGeneralPositionSet_ncard_eq
    obtain ⟨Y, hY, hYc⟩ := H.exists_isOuterGeneralPositionSet_ncard_eq
    have hXcl : G.strongResolvingGraph.IsClique X :=
      (hG.isOuterGeneralPositionSet_iff_isClique_strongResolvingGraph X).mp hX
    have hYcl : H.strongResolvingGraph.IsClique Y :=
      (hH.isOuterGeneralPositionSet_iff_isClique_strongResolvingGraph Y).mp hY
    have hXYcl : (G ⊠ H).strongResolvingGraph.IsClique (X ×ˢ Y) := by
      rintro ⟨g, h⟩ hgh ⟨g', h'⟩ hg'h' hne
      rw [Set.mem_prod] at hgh hg'h'
      refine (hGH.strongResolvingGraph_adj_iff (g, h) (g', h')).mpr ?_
      rw [isMutuallyMaximallyDistant_strongProd_iff hG hH]
      by_cases hg : g = g'
      · have hh : h ≠ h' := fun e ↦ hne (Prod.ext hg e)
        have hh_mmd : H.IsMutuallyMaximallyDistant h h' :=
          (hH.strongResolvingGraph_adj_iff h h').mp (hYcl hgh.2 hg'h'.2 hh)
        exact Or.inr (Or.inr (Or.inl ⟨hh_mmd, hg⟩))
      · have hg_mmd : G.IsMutuallyMaximallyDistant g g' :=
          (hG.strongResolvingGraph_adj_iff g g').mp (hXcl hgh.1 hg'h'.1 hg)
        by_cases hh : h = h'
        · exact Or.inr (Or.inl ⟨hg_mmd, hh⟩)
        · have hh_mmd : H.IsMutuallyMaximallyDistant h h' :=
            (hH.strongResolvingGraph_adj_iff h h').mp (hYcl hgh.2 hg'h'.2 hh)
          exact Or.inl ⟨hg_mmd, hh_mmd⟩
    have hXYogp : (G ⊠ H).IsOuterGeneralPositionSet (X ×ˢ Y) :=
      (hGH.isOuterGeneralPositionSet_iff_isClique_strongResolvingGraph (X ×ˢ Y)).mpr hXYcl
    rw [← hXc, ← hYc, ← Set.ncard_prod]
    exact hXYogp.ncard_le_outerGeneralPositionNumber
  · obtain ⟨S, hS, hSc⟩ := (G ⊠ H).exists_isOuterGeneralPositionSet_ncard_eq
    have h2 : 2 ≤ S.ncard := hSc ▸ hGH.two_le_outerGeneralPositionNumber
    rw [← hSc]
    by_cases hexR : ∃ g h, (g, h) ∈ S ∧ h ∉ strongResolvingBoundary H
    · exact (thm_strong_upper_of_notMem_right hG hH hS h2 hexR).le
    · by_cases hexL : ∃ g h, (g, h) ∈ S ∧ g ∉ strongResolvingBoundary G
      · let e := Iso.strongProdComm (G := G) (H := H)
        let S' : Set (W × V) := e '' S
        have hS' : (H ⊠ G).IsOuterGeneralPositionSet S' :=
          e.isOuterGeneralPositionSet_image_iff.mpr hS
        have hS'card : S'.ncard = S.ncard := Set.ncard_image_of_injective S e.injective
        obtain ⟨g, h, hghS, hng⟩ := hexL
        have hexR' : ∃ h' g', (h', g') ∈ S' ∧ g' ∉ strongResolvingBoundary G :=
          ⟨h, g, ⟨(g, h), hghS, rfl⟩, hng⟩
        have hlt := thm_strong_upper_of_notMem_right hH hG hS' (hS'card.symm ▸ h2) hexR'
        rw [hS'card, mul_comm] at hlt
        exact hlt.le
      · push Not at hexR hexL
        have hsub : S ⊆ strongResolvingBoundary G ×ˢ strongResolvingBoundary H := by
          rintro ⟨g, h⟩ hgh
          exact ⟨hexL g h hgh, hexR g h hgh⟩
        calc S.ncard
          _ ≤ (strongResolvingBoundary G ×ˢ strongResolvingBoundary H).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = strongResolvingBoundaryNum G * strongResolvingBoundaryNum H := by
              rw [Set.ncard_prod, strongResolvingBoundaryNum_def, strongResolvingBoundaryNum_def]

/-- When both factors are finite connected block graphs on nontrivial vertex types, the lower
and upper bounds for `(G ⊠ H).outerGeneralPositionNumber` coincide. -/
theorem thm_strong_eq_of_isBlockGraph {V W : Type*} [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected)
    (hBG : PaperLib.SimpleGraph.IsBlockGraph G) (hBH : PaperLib.SimpleGraph.IsBlockGraph H) :
    G.outerGeneralPositionNumber * H.outerGeneralPositionNumber =
        (G ⊠ H).outerGeneralPositionNumber ∧
      (G ⊠ H).outerGeneralPositionNumber =
        strongResolvingBoundaryNum G * strongResolvingBoundaryNum H := by
  obtain ⟨hle, hge⟩ := thm_strong_bounds hG hH
  have hGvar := SimpleGraph.IsBlockGraph.variety_eq_simplicialNumber hG hBG
  have hHvar := SimpleGraph.IsBlockGraph.variety_eq_simplicialNumber hH hBH
  have hGs : G.outerGeneralPositionNumber = G.simplicialNumber :=
    hGvar.2.1.trans (hGvar.2.2.1.trans hGvar.2.2.2)
  have hHs : H.outerGeneralPositionNumber = H.simplicialNumber :=
    hHvar.2.1.trans (hHvar.2.2.1.trans hHvar.2.2.2)
  have hGb : strongResolvingBoundaryNum G = G.simplicialNumber :=
    strongResolvingBoundaryNum_eq_simplicialNumber_of_isBlockGraph hG hBG
  have hHb : strongResolvingBoundaryNum H = H.simplicialNumber :=
    strongResolvingBoundaryNum_eq_simplicialNumber_of_isBlockGraph hH hBH
  have heq : G.outerGeneralPositionNumber * H.outerGeneralPositionNumber =
      strongResolvingBoundaryNum G * strongResolvingBoundaryNum H := by
    rw [hGs, hHs, hGb, hHb]
  omega

/-- Diameter of the strong product of finite connected graphs equals the maximum of the factor
diameters. -/
theorem diam_strongProd {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) :
    (G ⊠ H).diam = max G.diam H.diam := by
  have hGH : (G ⊠ H).Connected := hG.strongProd hH
  have _ : Nonempty V := hG.nonempty
  have _ : Nonempty W := hH.nonempty
  have _ : Nonempty (V × W) := hGH.nonempty
  have hed : (G ⊠ H).ediam ≤ (max G.diam H.diam : ℕ) := by
    rw [ediam_le_iff]
    intro p q
    rw [← (hGH p q).coe_dist_eq_edist, Nat.cast_le, dist_strongProd hG hH]
    exact max_le
      ((dist_le_diam (connected_iff_ediam_ne_top.mp hG)).trans (le_max_left _ _))
      ((dist_le_diam (connected_iff_ediam_ne_top.mp hH)).trans (le_max_right _ _))
  have hle : (G ⊠ H).diam ≤ max G.diam H.diam := by
    rw [← natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hGH)] at hed
    exact Nat.cast_le.mp hed
  obtain ⟨g₁, g₂, hg⟩ := G.exists_dist_eq_diam
  obtain ⟨h₁, h₂, hh⟩ := H.exists_dist_eq_diam
  have hge : max G.diam H.diam ≤ (G ⊠ H).diam := by
    rw [← hg, ← hh, ← dist_strongProd hG hH (g₁, h₁) (g₂, h₂)]
    exact dist_le_diam (connected_iff_ediam_ne_top.mp hGH)
  exact le_antisymm hle hge

private lemma connected_cycleFive : (cycleGraph 5).Connected :=
  connected_cycleGraph_add_one (n := 4)

private lemma edist_cycleFive_le_two (u v : Fin 5) : (cycleGraph 5).edist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  by_cases hadj : (cycleGraph 5).Adj u v
  · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
  have hex : ∃ w : Fin 5, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj w v := by
    revert u v huv hadj
    decide
  obtain ⟨w, h1, h2⟩ := hex
  exact edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))

private lemma diam_cycleFive : (cycleGraph 5).diam = 2 := by
  have hle : (cycleGraph 5).ediam ≤ 2 := ediam_le_of_edist_le edist_cycleFive_le_two
  have hed2 : (cycleGraph 5).edist 0 2 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩
  have hge : 2 ≤ (cycleGraph 5).ediam := hed2 ▸ edist_le_ediam
  have hed : (cycleGraph 5).ediam = 2 := le_antisymm hle hge
  rw [diam, hed]
  rfl

private lemma not_isTrueTwin_cycleFive (u v : Fin 5) : ¬ (cycleGraph 5).IsTrueTwin u v := by
  revert u v
  decide

/-- The `5`-cycle has outer general position number `2`. -/
theorem outerGeneralPositionNumber_cycleFive :
    (cycleGraph 5).outerGeneralPositionNumber = 2 := by
  rw [prop_outer_diam_2_no_trueTwin connected_cycleFive diam_cycleFive not_isTrueTwin_cycleFive,
    indepNum_cycleGraph_five]

/-- Every vertex of `cycleGraph 5` belongs to its strong resolving boundary, so
`strongResolvingBoundaryNum (cycleGraph 5) = 5`. -/
theorem strongResolvingBoundaryNum_cycleFive :
    strongResolvingBoundaryNum (cycleGraph 5) = 5 := by
  have huniv : strongResolvingBoundary (cycleGraph 5) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun u ↦ ?_
    have hdist : (cycleGraph 5).dist u (u + 2) = 2 := by
      have hed : (cycleGraph 5).edist u (u + 2) = 2 := by
        refine edist_eq_two_iff.mpr ⟨by fin_cases u <;> decide, by fin_cases u <;> decide, ?_⟩
        exact ⟨u + 1, by rw [mem_commonNeighbors]; fin_cases u <;> decide⟩
      rw [SimpleGraph.dist, hed]
      rfl
    have hmmd : (cycleGraph 5).IsMutuallyMaximallyDistant u (u + 2) :=
      isMutuallyMaximallyDistant_of_dist_eq_diam connected_cycleFive
        (hdist.trans diam_cycleFive.symm)
    exact (mem_strongResolvingBoundary_iff_of_connected connected_cycleFive u).mpr
      ⟨u + 2, hmmd⟩
  rw [strongResolvingBoundaryNum_def, huniv, Set.ncard_univ, Nat.card_fin]

/-- Exact evaluation on the strong product of two `5`-cycles:
`(cycleGraph 5 ⊠ cycleGraph 5).outerGeneralPositionNumber = 5`. -/
theorem outerGeneralPositionNumber_cycleFive_strongProd :
    (cycleGraph 5 ⊠ cycleGraph 5).outerGeneralPositionNumber = 5 := by
  have hconn : (cycleGraph 5 ⊠ cycleGraph 5).Connected :=
    connected_cycleFive.strongProd connected_cycleFive
  have hdiam : (cycleGraph 5 ⊠ cycleGraph 5).diam = 2 := by
    rw [diam_strongProd connected_cycleFive connected_cycleFive, diam_cycleFive, max_self]
  have htw : ∀ p q : Fin 5 × Fin 5, ¬ (cycleGraph 5 ⊠ cycleGraph 5).IsTrueTwin p q :=
    isTrueTwin_strongProd_aux not_isTrueTwin_cycleFive not_isTrueTwin_cycleFive
  have hiso : (cycleGraph 5).strongPow 2 ≃g cycleGraph 5 ⊠ cycleGraph 5 :=
    (Iso.strongPowSucc (cycleGraph 5) 1).trans
      (Iso.strongProdCongr Iso.refl (Iso.strongPowOne (cycleGraph 5)))
  rw [prop_outer_diam_2_no_trueTwin hconn hdiam htw, ← indepNum_eq_of_iso hiso,
    indepNum_strongPow_two_cycleGraph_five]

/-- Strict separation `4 < 5 < 25` for `cycleGraph 5 ⊠ cycleGraph 5` between the product lower
and upper bounds. -/
theorem outerGeneralPositionNumber_cycleFive_strongProd_strict :
    (cycleGraph 5).outerGeneralPositionNumber * (cycleGraph 5).outerGeneralPositionNumber <
        (cycleGraph 5 ⊠ cycleGraph 5).outerGeneralPositionNumber ∧
      (cycleGraph 5 ⊠ cycleGraph 5).outerGeneralPositionNumber <
        strongResolvingBoundaryNum (cycleGraph 5) * strongResolvingBoundaryNum (cycleGraph 5) := by
  rw [outerGeneralPositionNumber_cycleFive, outerGeneralPositionNumber_cycleFive_strongProd,
    strongResolvingBoundaryNum_cycleFive]
  decide

end OuterGeneralPositionStrongProd

/-! ### 4. Strong Powers of Diameter-Two True-Twin-Free Graphs -/

section StrongPowers

/-- Strong products preserve absence of true twins. -/
theorem not_isTrueTwin_strongProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ u v : V, ¬ G.IsTrueTwin u v) (hH : ∀ u v : W, ¬ H.IsTrueTwin u v)
    (p q : V × W) : ¬ (G ⊠ H).IsTrueTwin p q :=
  isTrueTwin_strongProd_aux hG hH p q

/-- Positive strong powers preserve absence of true twins. -/
theorem not_isTrueTwin_strongPow {V : Type*} {G : SimpleGraph V}
    (htw : ∀ u v : V, ¬ G.IsTrueTwin u v) {k : ℕ} (hk : 1 ≤ k) :
    ∀ u v : Fin k → V, ¬ (G.strongPow k).IsTrueTwin u v := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro u v ht
    exact htw _ _ ((Iso.strongPowOne G).isTrueTwin_iff.mpr ht)
  | succ m hm ih =>
    intro u v ht
    exact not_isTrueTwin_strongProd htw ih _ _ ((Iso.strongPowSucc G m).isTrueTwin_iff.mpr ht)

private lemma diam_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.diam = H.diam := by
  have hed : G.ediam = H.ediam := by
    rw [ediam_def, ediam_def]
    refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun q ↦ ?_)
    · rw [← e.edist_eq p.1 p.2]
      exact le_iSup (fun r : W × W ↦ H.edist r.1 r.2) (e p.1, e p.2)
    · have hq : H.edist q.1 q.2 = G.edist (e.symm q.1) (e.symm q.2) := by simp
      rw [hq]
      exact le_iSup (fun r : V × V ↦ G.edist r.1 r.2) (e.symm q.1, e.symm q.2)
  rw [diam, diam, hed]

private lemma connected_strongPow {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {k : ℕ}
    (hk : 1 ≤ k) : (G.strongPow k).Connected := by
  induction k, hk using Nat.le_induction with
  | base => exact (Iso.strongPowOne G).connected_iff.mpr hG
  | succ m _ ih => exact (Iso.strongPowSucc G m).connected_iff.mpr (hG.strongProd ih)

/-- Positive strong powers of a finite connected graph preserve its diameter. -/
theorem diam_strongPow {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {k : ℕ} (hk : 1 ≤ k) : (G.strongPow k).diam = G.diam := by
  induction k, hk using Nat.le_induction with
  | base => exact diam_eq_of_iso (Iso.strongPowOne G)
  | succ m hm ih =>
    rw [diam_eq_of_iso (Iso.strongPowSucc G m),
      diam_strongProd hG (connected_strongPow hG hm), ih, max_self]

/-- For every finite connected diameter-`2` graph without true twins and every `k ≥ 1`, the
outer general position number of `G.strongPow k` equals its independence number. -/
theorem prop_strong_trees {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hd : G.diam = 2) (htw : ∀ u v : V, ¬ G.IsTrueTwin u v)
    {k : ℕ} (hk : 1 ≤ k) :
    (G.strongPow k).outerGeneralPositionNumber = (G.strongPow k).indepNum := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hconn : (G.strongPow k).Connected := connected_strongPow hG hk
  have hdiam : (G.strongPow k).diam = 2 := (diam_strongPow hG hk).trans hd
  exact prop_outer_diam_2_no_trueTwin hconn hdiam (not_isTrueTwin_strongPow htw hk)

end StrongPowers

end Papers.arxiv_2408_15951
