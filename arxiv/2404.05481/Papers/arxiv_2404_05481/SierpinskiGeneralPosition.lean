/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Tian, Sandi Klavžar, "General position
   sets, colinear sets, and Sierpiński product graphs", arXiv:2404.05481,
   https://arxiv.org/abs/2404.05481, DOI: https://doi.org/10.1007/s00026-024-00732-z. Original
   paper copyright (c) 2024 Jing Tian, Sandi Klavžar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SierpinskiProduct
public import Papers.arxiv_2404_05481.ColinearSets

/-!
# Sierpiński General Position Numbers and Arbitrary Factor Bounds

This module formalizes the Sierpiński general position numbers from Section 2 and all results of
Section 4 of Jing Tian and Sandi Klavžar, *General position sets, colinear sets, and Sierpiński
product graphs* (`main.tex`, `arXiv:2404.05481`; *Ann. Combin.* 29
(2025), 837–852). For graphs $G$ and $H$, we define the Sierpiński general position number
$\mathrm{gp}_{\mathrm{S}}(G, H)$ and the lower Sierpiński general position number
$\underline{\mathrm{gp}}_{\mathrm{S}}(G, H)$, establish the cross-fiber exclusion lemma for
$K_2 \otimes_f H$, prove general lower and upper bounds together with the colinearity
characterization of the upper bound $\mathrm{gp}_{\mathrm{S}}(G, H) = n(G)\mathrm{gp}(H)$, deduce
the tree formula $\mathrm{gp}_{\mathrm{S}}(G, T) = n(G)\ell(T)$, and determine exact formulas for
$\underline{\mathrm{gp}}_{\mathrm{S}}(K_2, H)$ and $\mathrm{gp}_{\mathrm{S}}(K_2, H)$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2404_05481`:

- **Sierpiński general position numbers**:
  `sierpinskiGpNum`, `lowerSierpinskiGpNum`, `sierpinskiGpNum_def`, `lowerSierpinskiGpNum_def`,
  `exists_eq_sierpinskiGpNum`, `exists_eq_lowerSierpinskiGpNum`,
  `generalPositionNumber_sierpinskiProduct_le_sierpinskiGpNum`,
  `lowerSierpinskiGpNum_le_generalPositionNumber_sierpinskiProduct`,
  `lowerSierpinskiGpNum_le_sierpinskiGpNum`, `iso_sierpinskiGpNum_eq`,
  `iso_lowerSierpinskiGpNum_eq`.
- **Cross-fiber exclusion in $K_2 \otimes_f H$**:
  `isGeneralPositionSet_sierpinskiProduct_top_fin_two_disjoint`,
  `isGeneralPositionSet_sierpinskiProduct_top_fin_two_disjoint_zero_one`.
- **General bounds, extremal characterization, and tree formula**:
  `connected_generalPositionNumber_le_lowerSierpinskiGpNum`,
  `sierpinskiGpNum_le_card_mul_generalPositionNumber`, `connected_sierpinskiGpNum_bounds`,
  `connected_sierpinskiGpNum_eq_card_mul_iff`, `isTree_sierpinskiGpNum_eq`.
- **Formulas with $K_2$ as the first factor**:
  `connected_lowerSierpinskiGpNum_top_fin_two`, `connected_sierpinskiGpNum_top_fin_two`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{sec:preliminaries}`, lines 270–274): `sierpinskiGpNum`
  ($\mathrm{gp}_{\mathrm{S}}(G, H)$), `lowerSierpinskiGpNum`
  ($\underline{\mathrm{gp}}_{\mathrm{S}}(G, H)$), `sierpinskiGpNum_def`,
  `lowerSierpinskiGpNum_def`, `exists_eq_sierpinskiGpNum`, `exists_eq_lowerSierpinskiGpNum`,
  `generalPositionNumber_sierpinskiProduct_le_sierpinskiGpNum`,
  `lowerSierpinskiGpNum_le_generalPositionNumber_sierpinskiProduct`,
  `lowerSierpinskiGpNum_le_sierpinskiGpNum`, `iso_sierpinskiGpNum_eq`,
  `iso_lowerSierpinskiGpNum_eq`.
- Section 4 (`\label{sec:arbitrary}`, lines 578–646):
  - Lemma 4.1 (`\label{lem:useful}`, lines 585–592):
    `isGeneralPositionSet_sierpinskiProduct_top_fin_two_disjoint`,
    `isGeneralPositionSet_sierpinskiProduct_top_fin_two_disjoint_zero_one`.
  - Theorem 4.2 (`\label{thm:S-bounds}`, lines 594–612):
    `connected_generalPositionNumber_le_lowerSierpinskiGpNum`,
    `sierpinskiGpNum_le_card_mul_generalPositionNumber`, `connected_sierpinskiGpNum_bounds`,
    `connected_sierpinskiGpNum_eq_card_mul_iff`.
  - Corollary 4.3 (lines 614–620): `isTree_sierpinskiGpNum_eq`.
  - Theorem 4.4 (`\label{thm:K2-H}`, lines 622–646):
    `connected_lowerSierpinskiGpNum_top_fin_two`, `connected_sierpinskiGpNum_top_fin_two`.

## Formalization Notes

- In `main.tex` (`arXiv:2404.05481`), the forward proof of the
  equality characterization in Theorem 4.2 (`\label{thm:S-bounds}`, lines 606–607) takes an
  arbitrary linking function $f \in H^G$ to obtain a general position set $X$ of $G \otimes_f H$
  meeting every fiber $gH$ in $\mathrm{gp}(H)$ vertices (whereas
  $\mathrm{gp}_{\mathrm{S}}(G, H) = n(G)\mathrm{gp}(H)$ guarantees such a set only for a
  maximizing function $f \in H^G$), and then invokes Lemma 4.1 along an
  arbitrary edge $g g' \in E(G)$ to exclude $(g, f(g')) \in X$ and deduce
  $\xi_{gH}((g, f(g'))) = \mathrm{gp}(H)$. Lemma 4.1 is proved specifically for $K_2 \otimes_f H$,
  where every cross-fiber walk must traverse the single connecting edge; in $G \otimes_f H$ for a
  general connected graph $G$, shortest cross-fiber walks between $gH$ and $g'H$ can bypass a given
  connecting edge $(g, f(g'))(g', f(g))$ through other neighbors of $g'$. The theorem statement
  itself holds as stated (`connected_sierpinskiGpNum_eq_card_mul_iff`): choosing $f \in H^G$
  attaining $\mathrm{gp}_{\mathrm{S}}(G, H)$, fixing any $g' \in V(G)$ and $y_0 \in X_{g'}$, and
  selecting a neighbor $g^* \in N_G(g')$ maximizing
  $\Phi(k) = d_H(f(k), f(g')) - d_H(f(k), y_0)$ ensures via the connecting-edge parity lower bounds
  (`Walk.sierpinski_length_ge_of_odd_connectCount` and
  `Walk.sierpinski_length_ge_of_even_pos_connectCount`) that every walk from $g^* H$ to $(g', y_0)$
  has length at least $d_H(h, f(g')) + 1 + d_H(f(g^*), y_0)$, forcing $X_{g^*}$ to be an
  $f(g')$-colinear set in $H$ of cardinality $\mathrm{gp}(H)$.
-/

@[expose] public section

namespace Papers.arxiv_2404_05481

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Sierpiński General Position Numbers -/

section SierpinskiGpNum

variable {V W V' W' : Type*}

/-- The *Sierpiński general position number* `sierpinskiGpNum G H`
($\mathrm{gp}_{\mathrm{S}}(G, H)$) is the supremum of
`(G.sierpinskiProduct H f).generalPositionNumber` over all linking functions `f : V → W`. -/
noncomputable def sierpinskiGpNum (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  sSup (Set.range fun f : V → W ↦ (G.sierpinskiProduct H f).generalPositionNumber)

/-- The *lower Sierpiński general position number* `lowerSierpinskiGpNum G H`
($\underline{\mathrm{gp}}_{\mathrm{S}}(G, H)$) is the infimum of
`(G.sierpinskiProduct H f).generalPositionNumber` over all linking functions `f : V → W`. -/
noncomputable def lowerSierpinskiGpNum (G : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  sInf (Set.range fun f : V → W ↦ (G.sierpinskiProduct H f).generalPositionNumber)

/-- Definitional unfolding of `sierpinskiGpNum`. -/
theorem sierpinskiGpNum_def (G : SimpleGraph V) (H : SimpleGraph W) :
    sierpinskiGpNum G H =
      sSup (Set.range fun f : V → W ↦ (G.sierpinskiProduct H f).generalPositionNumber) := rfl

/-- Definitional unfolding of `lowerSierpinskiGpNum`. -/
theorem lowerSierpinskiGpNum_def (G : SimpleGraph V) (H : SimpleGraph W) :
    lowerSierpinskiGpNum G H =
      sInf (Set.range fun f : V → W ↦ (G.sierpinskiProduct H f).generalPositionNumber) := rfl

private lemma range_generalPositionNumber_sierpinskiProduct_bddAbove [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    BddAbove (Set.range fun f : V → W ↦ (G.sierpinskiProduct H f).generalPositionNumber) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V * H.generalPositionNumber, by
    rintro _ ⟨f, rfl⟩; exact sierpinskiProduct_generalPositionNumber_le G H f⟩

/-- For finite graphs `G` and `H` with `W` nonempty, some linking function `f : V → W` achieves
`sierpinskiGpNum G H`. -/
theorem exists_eq_sierpinskiGpNum [Finite V] [Finite W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ∃ f : V → W, (G.sierpinskiProduct H f).generalPositionNumber = sierpinskiGpNum G H :=
  Nat.sSup_mem (Set.range_nonempty _) (range_generalPositionNumber_sierpinskiProduct_bddAbove G H)

/-- When the fiber vertex type `W` is nonempty, some linking function `f : V → W` achieves
`lowerSierpinskiGpNum G H`. -/
theorem exists_eq_lowerSierpinskiGpNum [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ∃ f : V → W, (G.sierpinskiProduct H f).generalPositionNumber = lowerSierpinskiGpNum G H :=
  Nat.sInf_mem (Set.range_nonempty _)

/-- On finite vertex types, `(G.sierpinskiProduct H f).generalPositionNumber` is bounded above by
`sierpinskiGpNum G H` for every linking function `f : V → W`. -/
theorem generalPositionNumber_sierpinskiProduct_le_sierpinskiGpNum [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    (G.sierpinskiProduct H f).generalPositionNumber ≤ sierpinskiGpNum G H :=
  le_csSup (range_generalPositionNumber_sierpinskiProduct_bddAbove G H) ⟨f, rfl⟩

/-- `lowerSierpinskiGpNum G H` is a lower bound on `(G.sierpinskiProduct H f).generalPositionNumber`
for every linking function `f : V → W`. -/
theorem lowerSierpinskiGpNum_le_generalPositionNumber_sierpinskiProduct
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    lowerSierpinskiGpNum G H ≤ (G.sierpinskiProduct H f).generalPositionNumber :=
  csInf_le (OrderBot.bddBelow _) ⟨f, rfl⟩

/-- On finite vertex types with `W` nonempty,
`lowerSierpinskiGpNum G H ≤ sierpinskiGpNum G H`. -/
theorem lowerSierpinskiGpNum_le_sierpinskiGpNum [Finite V] [Finite W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    lowerSierpinskiGpNum G H ≤ sierpinskiGpNum G H := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  exact (lowerSierpinskiGpNum_le_generalPositionNumber_sierpinskiProduct G H fun _ ↦ w₀).trans
    (generalPositionNumber_sierpinskiProduct_le_sierpinskiGpNum G H fun _ ↦ w₀)

private lemma iso_range_generalPositionNumber_sierpinskiProduct_eq {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (eG : G ≃g G') (eH : H ≃g H') :
    (Set.range fun f : V → W ↦ (G.sierpinskiProduct H f).generalPositionNumber) =
      Set.range fun f' : V' → W' ↦ (G'.sierpinskiProduct H' f').generalPositionNumber := by
  ext k
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨eH ∘ f ∘ eG.symm, ?_⟩, fun ⟨f', hf'⟩ ↦ ⟨eH.symm ∘ f' ∘ eG, ?_⟩⟩
  · exact (Iso.sierpinskiProductMap eG eH f).generalPositionNumber_eq.symm.trans hf
  · exact (Iso.sierpinskiProductMap eG.symm eH.symm f').generalPositionNumber_eq.symm.trans hf'

/-- Graph isomorphisms on both factors preserve the Sierpiński general position number. -/
theorem iso_sierpinskiGpNum_eq {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') :
    sierpinskiGpNum G H = sierpinskiGpNum G' H' := by
  rw [sierpinskiGpNum_def, sierpinskiGpNum_def,
    iso_range_generalPositionNumber_sierpinskiProduct_eq eG eH]

/-- Graph isomorphisms on both factors preserve the lower Sierpiński general position number. -/
theorem iso_lowerSierpinskiGpNum_eq {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') :
    lowerSierpinskiGpNum G H = lowerSierpinskiGpNum G' H' := by
  rw [lowerSierpinskiGpNum_def, lowerSierpinskiGpNum_def,
    iso_range_generalPositionNumber_sierpinskiProduct_eq eG eH]

end SierpinskiGpNum

/-! ### 2. Cross-Fiber Exclusion in `K₂ ⊗_f H` -/

section TopFinTwoExclusion

variable {W : Type*} {H : SimpleGraph W}

private lemma exists_mem_ne_of_two_le_encard {α : Type*} {s : Set α} (hs : 2 ≤ s.encard) (u : α) :
    ∃ v ∈ s, v ≠ u := by
  by_contra! hall
  have hle : s.encard ≤ ({u} : Set α).encard :=
    Set.encard_le_encard fun v hv ↦ Set.mem_singleton_iff.mpr (hall v hv)
  rw [Set.encard_singleton] at hle
  exact absurd (hs.trans hle) (by decide)

/-- Cross-fiber exclusion in $K_2 \otimes_f H$: if `H` is connected and `X` is a general position
set of `((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f)` containing `(i, f j)` together with at
least two vertices in fiber `i` (`i ≠ j`), then `X` contains no vertex of fiber `j`. -/
theorem isGeneralPositionSet_sierpinskiProduct_top_fin_two_disjoint (hH : H.Connected)
    {f : Fin 2 → W} {X : Set (Fin 2 × W)}
    (hX : ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).IsGeneralPositionSet X)
    {i j : Fin 2} (hij : i ≠ j) (hcard : 2 ≤ {h : W | (i, h) ∈ X}.encard)
    (hmem : (i, f j) ∈ X) :
    ∀ y : W, (j, y) ∉ X := by
  obtain ⟨v, hv, hvf⟩ := exists_mem_ne_of_two_le_encard hcard (f j)
  intro y hy
  refine isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hX hv hmem hy ?_
  rw [isGeodesicBetween_def]
  refine ⟨fun h ↦ hvf (Prod.mk.inj h).2, fun h ↦ hij (Prod.mk.inj h).1,
    fun h ↦ hij (Prod.mk.inj h).1,
    (reachable_sierpinskiProduct_top_fin_two_iff H f hij v y).mpr ⟨hH v (f j), hH (f i) y⟩, ?_⟩
  rw [sierpinskiProduct_edist_fiber, edist_sierpinskiProduct_top_fin_two H f hij (f j) y,
    edist_sierpinskiProduct_top_fin_two H f hij v y, edist_self, zero_add, add_assoc]

/-- Finset specialization of `isGeneralPositionSet_sierpinskiProduct_top_fin_two_disjoint` for
fibers `0` and `1`: if `X` is a general position finset of `K₂ ⊗_f H` containing `(0, f 1)` and at
least two vertices in fiber `0`, then fiber `1` is disjoint from `X`. -/
theorem isGeneralPositionSet_sierpinskiProduct_top_fin_two_disjoint_zero_one (hH : H.Connected)
    {f : Fin 2 → W} {X : Finset (Fin 2 × W)}
    (hX : ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).IsGeneralPositionSet
      (X : Set (Fin 2 × W)))
    (hcard : 2 ≤ (X.filter fun p ↦ p.1 = 0).card) (hmem : (0, f 1) ∈ X) :
    X.filter (fun p ↦ p.1 = 1) = ∅ := by
  have h1lt : 1 < (X.filter fun p ↦ p.1 = 0).card := by omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩ := Finset.one_lt_card.mp h1lt
  obtain ⟨hp₁X, hp₁0⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨hp₂X, hp₂0⟩ := Finset.mem_filter.mp hp₂
  have hne2 : p₁.2 ≠ p₂.2 := fun h ↦ hp_ne (Prod.ext (hp₁0.trans hp₂0.symm) h)
  have hsub : ({p₁.2, p₂.2} : Set W) ⊆ {h : W | ((0 : Fin 2), h) ∈ (X : Set (Fin 2 × W))} := by
    rintro w (rfl | rfl)
    · simpa [← hp₁0] using hp₁X
    · simpa [← hp₂0] using hp₂X
  have henc : 2 ≤ {h : W | ((0 : Fin 2), h) ∈ (X : Set (Fin 2 × W))}.encard := by
    rw [← Set.encard_pair hne2]
    exact Set.encard_le_encard hsub
  have hdisj := isGeneralPositionSet_sierpinskiProduct_top_fin_two_disjoint hH hX
    (by decide : (0 : Fin 2) ≠ 1) henc hmem
  refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨hpX, hp1⟩ := Finset.mem_filter.mp hp
  exact hdisj p.2 (by simpa [← hp1] using hpX)

end TopFinTwoExclusion

/-! ### 3. Shared Fiber-Slice and Constant-Link Helpers -/

section FiberSliceHelpers

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma isGeneralPositionSet_fiberSlice {f : V → W} {X : Set (V × W)}
    (hX : (G.sierpinskiProduct H f).IsGeneralPositionSet X) (g : V) :
    H.IsGeneralPositionSet {h : W | (g, h) ∈ X} := by
  rw [isGeneralPositionSet_iff_forall_not_isGeodesicBetween] at hX ⊢
  intro a b c ha hb hc hbet
  rw [isGeodesicBetween_def] at hbet
  rcases hbet with ⟨hab, hbc, hac, hrac, hed⟩
  refine hX ha hb hc ((isGeodesicBetween_def _ _ _ _).mpr
    ⟨fun h ↦ hab (Prod.mk.inj h).2, fun h ↦ hbc (Prod.mk.inj h).2,
      fun h ↦ hac (Prod.mk.inj h).2, hrac.map (G.sierpinskiFiberHom H f g), ?_⟩)
  simpa [sierpinskiProduct_edist_fiber] using hed

private lemma isColinearSet_fiberSlice_of_dist_eq (hG : G.Connected) (hH : H.Connected)
    {f : V → W} {X : Set (V × W)} (hX : (G.sierpinskiProduct H f).IsGeneralPositionSet X)
    {g g' : V} (hne : g ≠ g') {y₀ : W} (hy₀ : (g', y₀) ∈ X)
    (hcard : 2 ≤ {h : W | (g, h) ∈ X}.encard) {u : W} {c : ℕ}
    (hdist : ∀ h : W, (G.sierpinskiProduct H f).dist (g, h) (g', y₀) = H.dist h u + 1 + c) :
    IsColinearSet H u {h : W | (g, h) ∈ X} := by
  have hP : (G.sierpinskiProduct H f).Connected := hG.sierpinskiProduct hH f
  rw [connected_isColinearSet_iff_dist hH]
  refine ⟨isGeneralPositionSet_fiberSlice hX g, ?_, ?_⟩
  · intro hu
    obtain ⟨v, hv, hvu⟩ := exists_mem_ne_of_two_le_encard hcard u
    refine isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hX hv hu hy₀ ?_
    rw [isGeodesicBetween_iff_dist]
    refine ⟨fun h ↦ hvu (Prod.mk.inj h).2, fun h ↦ hne (Prod.mk.inj h).1,
      fun h ↦ hne (Prod.mk.inj h).1, hP _ _, hP _ _, ?_⟩
    rw [sierpinskiProduct_dist_fiber, hdist u, hdist v, dist_self, zero_add, add_assoc]
  · intro x y hx hy hxy hd
    refine isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hX hx hy hy₀ ?_
    rw [isGeodesicBetween_iff_dist]
    refine ⟨fun h ↦ hxy (Prod.mk.inj h).2, fun h ↦ hne (Prod.mk.inj h).1,
      fun h ↦ hne (Prod.mk.inj h).1, hP _ _, hP _ _, ?_⟩
    have hd_x := hdist x
    have hd_y := hdist y
    rw [sierpinskiProduct_dist_fiber]
    omega

private lemma card_eq_sum_fiberSlice [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (X : Finset (V × W)) :
    X.card = ∑ g : V, (Finset.univ.filter fun h : W ↦ (g, h) ∈ X).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := X) (t := Finset.univ)
    (fun p _ ↦ Finset.mem_univ p.1)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  refine Finset.card_bij (fun p _ ↦ p.2)
    (fun p hp ↦ by
      obtain ⟨hpX, hpg⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.2, by simpa [← hpg] using hpX⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext
      ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq)
    (fun h hh ↦ ⟨(g, h), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).2, rfl⟩, rfl⟩)

private lemma dist_sierpinskiProduct_const_of_ne (hG : G.Connected) (hH : H.Connected) (u : W)
    {g g' : V} (hne : g ≠ g') (h y : W) :
    (G.sierpinskiProduct H (fun _ ↦ u)).dist (g, h) (g', y) =
      H.dist h u + G.dist g g' + H.dist u y := by
  have hP : (G.sierpinskiProduct H (fun _ ↦ u)).Connected := hG.sierpinskiProduct hH (fun _ ↦ u)
  apply le_antisymm
  · obtain ⟨q, hq⟩ := (hG g g').exists_walk_length_eq_dist
    let constHom : G →g G.sierpinskiProduct H (fun _ ↦ u) :=
      { toFun := fun v ↦ (v, u)
        map_rel' := fun hadj ↦ (sierpinskiProduct_adj_connect G H (fun _ ↦ u) _ _).mpr hadj }
    have hmid : (G.sierpinskiProduct H (fun _ ↦ u)).dist (g, u) (g', u) ≤ G.dist g g' := by
      calc (G.sierpinskiProduct H (fun _ ↦ u)).dist (g, u) (g', u)
          ≤ (q.map constHom).length := dist_le (q.map constHom)
        _ = G.dist g g' := by rw [Walk.length_map, hq]
    have htri₁ := (hP (g, h) (g, u)).dist_triangle_left (g', y)
    have htri₂ := (hP (g, u) (g', u)).dist_triangle_left (g', y)
    rw [sierpinskiProduct_dist_fiber] at htri₁
    rw [sierpinskiProduct_dist_fiber] at htri₂
    omega
  · obtain ⟨p, hp⟩ := (hP (g, h) (g', y)).exists_walk_length_eq_dist
    have hproj : G.dist g g' ≤ p.sierpinskiConnectCount := by
      rw [← p.length_projSierpinskiLeft]
      exact dist_le p.projSierpinskiLeft
    rcases Nat.eq_zero_or_pos p.sierpinskiConnectCount with h0 | hpos
    · exact (hne (Walk.eq_fst_of_sierpinskiConnectCount_eq_zero h0)).elim
    · rcases Nat.even_or_odd p.sierpinskiConnectCount with hev | hodd
      · obtain ⟨_, -, -, -, -, hle⟩ := Walk.sierpinski_length_ge_of_even_pos_connectCount p hev hpos
        rw [dist_self] at hle
        omega
      · obtain ⟨-, -, hle⟩ := Walk.sierpinski_length_ge_of_odd_connectCount p hodd
        omega

private lemma isGeneralPositionSet_univ_prod_of_isColinearSet (hG : G.Connected) (hH : H.Connected)
    {u : W} {S : Set W} (hS : IsColinearSet H u S) :
    (G.sierpinskiProduct H (fun _ ↦ u)).IsGeneralPositionSet (Set.univ ×ˢ S) := by
  rw [isGeneralPositionSet_iff_forall_not_isGeodesicBetween]
  rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ⟨g₃, h₃⟩ ⟨-, hh₁⟩ ⟨-, hh₂⟩ ⟨-, hh₃⟩ hbet
  dsimp only at hh₁ hh₂ hh₃
  obtain ⟨hxy, hyz, hxz, -, -, hd⟩ := isGeodesicBetween_iff_dist.mp hbet
  obtain ⟨hS_gp, huS, hS_col⟩ := (connected_isColinearSet_iff_dist hH).mp hS
  by_cases hg₁₂ : g₁ = g₂
  · subst hg₁₂
    have hh₁₂ : h₁ ≠ h₂ := fun h ↦ hxy (congrArg (Prod.mk g₁) h)
    rw [sierpinskiProduct_dist_fiber] at hd
    by_cases hg₁₃ : g₁ = g₃
    · subst hg₁₃
      have hh₂₃ : h₂ ≠ h₃ := fun h ↦ hyz (congrArg (Prod.mk g₁) h)
      have hh₁₃ : h₁ ≠ h₃ := fun h ↦ hxz (congrArg (Prod.mk g₁) h)
      rw [sierpinskiProduct_dist_fiber, sierpinskiProduct_dist_fiber] at hd
      exact isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hS_gp hh₁ hh₂ hh₃
        (isGeodesicBetween_iff_dist.mpr ⟨hh₁₂, hh₂₃, hh₁₃, hH h₁ h₂, hH h₂ h₃, hd⟩)
    · rw [dist_sierpinskiProduct_const_of_ne hG hH u hg₁₃ h₂ h₃,
        dist_sierpinskiProduct_const_of_ne hG hH u hg₁₃ h₁ h₃] at hd
      exact hS_col hh₁ hh₂ hh₁₂ (by omega)
  · by_cases hg₂₃ : g₂ = g₃
    · subst hg₂₃
      have hh₂₃ : h₂ ≠ h₃ := fun h ↦ hyz (congrArg (Prod.mk g₂) h)
      rw [dist_sierpinskiProduct_const_of_ne hG hH u hg₁₂ h₁ h₂, sierpinskiProduct_dist_fiber,
        dist_sierpinskiProduct_const_of_ne hG hH u hg₁₂ h₁ h₃] at hd
      rw [dist_comm (u := u) (v := h₂), dist_comm (u := u) (v := h₃),
        dist_comm (u := h₂) (v := h₃)] at hd
      exact hS_col hh₃ hh₂ hh₂₃.symm (by omega)
    · rw [dist_sierpinskiProduct_const_of_ne hG hH u hg₁₂ h₁ h₂,
        dist_sierpinskiProduct_const_of_ne hG hH u hg₂₃ h₂ h₃] at hd
      have hh₂u : h₂ ≠ u := fun h ↦ huS (h ▸ hh₂)
      have hpos : 0 < H.dist h₂ u := (hH h₂ u).pos_dist_of_ne hh₂u
      rw [dist_comm (u := u) (v := h₂)] at hd
      by_cases hg₁₃ : g₁ = g₃
      · subst hg₁₃
        rw [sierpinskiProduct_dist_fiber] at hd
        have htri : H.dist h₁ h₃ ≤ H.dist h₁ u + H.dist u h₃ := (hH h₁ u).dist_triangle_left h₃
        omega
      · rw [dist_sierpinskiProduct_const_of_ne hG hH u hg₁₃ h₁ h₃] at hd
        have htri : G.dist g₁ g₃ ≤ G.dist g₁ g₂ + G.dist g₂ g₃ := (hG g₁ g₂).dist_triangle_left g₃
        omega

end FiberSliceHelpers

/-! ### 4. Bounds for Arbitrary Graphs, Extremal Characterization, and Trees -/

section ArbitraryBounds

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- For connected finite graphs `G` and `H`,
`H.generalPositionNumber ≤ lowerSierpinskiGpNum G H`. -/
theorem connected_generalPositionNumber_le_lowerSierpinskiGpNum [Finite V] [Finite W]
    (hG : G.Connected) (hH : H.Connected) :
    H.generalPositionNumber ≤ lowerSierpinskiGpNum G H := by
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  exact le_csInf (Set.range_nonempty _)
    (by rintro _ ⟨f, rfl⟩; exact generalPositionNumber_le_sierpinskiProduct G H f)

/-- For finite graphs `G` and `H`,
`sierpinskiGpNum G H ≤ Fintype.card V * H.generalPositionNumber`. -/
theorem sierpinskiGpNum_le_card_mul_generalPositionNumber [Fintype V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    sierpinskiGpNum G H ≤ Fintype.card V * H.generalPositionNumber := by
  rcases isEmpty_or_nonempty (V → W) with hE | hNE
  · rw [sierpinskiGpNum_def, Set.range_eq_empty, csSup_empty, bot_eq_zero]
    exact Nat.zero_le _
  · exact csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨f, rfl⟩; exact sierpinskiProduct_generalPositionNumber_le G H f)

/-- Complete inequality chain
`H.generalPositionNumber ≤ lowerSierpinskiGpNum G H ≤ sierpinskiGpNum G H ≤`
`Fintype.card V * H.generalPositionNumber` for finite connected graphs `G` and `H`. -/
theorem connected_sierpinskiGpNum_bounds [Fintype V] [Finite W]
    (hG : G.Connected) (hH : H.Connected) :
    H.generalPositionNumber ≤ lowerSierpinskiGpNum G H ∧
      lowerSierpinskiGpNum G H ≤ sierpinskiGpNum G H ∧
      sierpinskiGpNum G H ≤ Fintype.card V * H.generalPositionNumber := by
  have : Nonempty W := hH.nonempty
  exact ⟨connected_generalPositionNumber_le_lowerSierpinskiGpNum hG hH,
    lowerSierpinskiGpNum_le_sierpinskiGpNum G H,
    sierpinskiGpNum_le_card_mul_generalPositionNumber G H⟩

private lemma neighborFinset_nonempty_of_connected [Fintype V] [DecidableRel G.Adj] [Nontrivial V]
    (hG : G.Connected) (g' : V) : (G.neighborFinset g').Nonempty := by
  obtain ⟨g₁, hg₁⟩ := exists_ne g'
  obtain ⟨p⟩ := hG g' g₁
  cases p with
  | nil => exact (hg₁ rfl).elim
  | @cons _ w _ hadj _ => exact ⟨w, (mem_neighborFinset G g' w).mpr hadj⟩

/-- For finite connected graphs `G` and `H` each of order at least `2`,
`sierpinskiGpNum G H = Fintype.card V * H.generalPositionNumber` holds if and only if
`H.generalPositionNumber = maxColinearNum H`. -/
theorem connected_sierpinskiGpNum_eq_card_mul_iff [Fintype V] [Finite W]
    (hG : G.Connected) (hH : H.Connected) (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Nat.card W) :
    sierpinskiGpNum G H = Fintype.card V * H.generalPositionNumber ↔
      H.generalPositionNumber = maxColinearNum H := by
  classical
  have : Nonempty W := hH.nonempty
  have : Fintype W := Fintype.ofFinite W
  have hW_card : 2 ≤ Fintype.card W := by rwa [Fintype.card_eq_nat_card]
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro hs
    refine le_antisymm ?_ (maxColinearNum_le_generalPositionNumber H)
    obtain ⟨f, hf⟩ := exists_eq_sierpinskiGpNum G H
    obtain ⟨X, hX, hX_card⟩ :=
      (G.sierpinskiProduct H f).exists_finset_isGeneralPositionSet_card_eq
    let slice : V → Finset W := fun g ↦ Finset.univ.filter fun h : W ↦ (g, h) ∈ X
    have hslice_coe : ∀ g : V, (slice g : Set W) = {h : W | (g, h) ∈ (X : Set (V × W))} := by
      intro g; ext h; simp [slice]
    have hslice_le : ∀ g : V, (slice g).card ≤ H.generalPositionNumber := fun g ↦ by
      have hgp : H.IsGeneralPositionSet (slice g : Set W) := by
        rw [hslice_coe g]
        exact isGeneralPositionSet_fiberSlice hX g
      exact hgp.card_le_generalPositionNumber
    have hsum_eq : ∑ g : V, (slice g).card = ∑ _g : V, H.generalPositionNumber := by
      calc ∑ g : V, (slice g).card = X.card := (card_eq_sum_fiberSlice X).symm
        _ = (G.sierpinskiProduct H f).generalPositionNumber := hX_card
        _ = Fintype.card V * H.generalPositionNumber := hf.trans hs
        _ = ∑ _g : V, H.generalPositionNumber := by simp [Finset.sum_const, smul_eq_mul]
    have hslice_eq : ∀ g : V, (slice g).card = H.generalPositionNumber := fun g ↦ by
      by_contra hne
      have hlt : (slice g).card < H.generalPositionNumber := lt_of_le_of_ne (hslice_le g) hne
      have hsum_lt : ∑ x : V, (slice x).card < ∑ _x : V, H.generalPositionNumber :=
        Finset.sum_lt_sum (fun x _ ↦ hslice_le x) ⟨g, Finset.mem_univ g, hlt⟩
      exact hsum_lt.ne hsum_eq
    have h2gp : 2 ≤ H.generalPositionNumber := H.two_le_generalPositionNumber
    obtain ⟨g'⟩ := hG.nonempty
    obtain ⟨y₀, hy₀_mem⟩ := Finset.card_pos.mp (by rw [hslice_eq g']; omega)
    have hy₀ : (g', y₀) ∈ (X : Set (V × W)) := by
      simpa [slice] using hy₀_mem
    let Φ : V → ℤ := fun k ↦ (H.dist (f k) (f g') : ℤ) - (H.dist (f k) y₀ : ℤ)
    obtain ⟨gstar, hgstar_nb, hgstar_max⟩ :=
      Finset.exists_max_image (G.neighborFinset g') Φ (neighborFinset_nonempty_of_connected hG g')
    have hadj_star : G.Adj gstar g' := ((mem_neighborFinset G g' gstar).mp hgstar_nb).symm
    have hP : (G.sierpinskiProduct H f).Connected := hG.sierpinskiProduct hH f
    have hdist_star : ∀ h : W, (G.sierpinskiProduct H f).dist (gstar, h) (g', y₀) =
        H.dist h (f g') + 1 + H.dist (f gstar) y₀ := fun h ↦ by
      apply le_antisymm
      · apply Nat.cast_le (α := ℕ∞).mp
        rw [(hP _ _).coe_dist_eq_edist]
        refine (edist_sierpinskiProduct_le_of_adj hadj_star h y₀).trans_eq ?_
        rw [← (hH h (f g')).coe_dist_eq_edist, ← (hH (f gstar) y₀).coe_dist_eq_edist]
        push_cast; rfl
      · obtain ⟨p, hp⟩ := (hP (gstar, h) (g', y₀)).exists_walk_length_eq_dist
        rcases Nat.eq_zero_or_pos p.sierpinskiConnectCount with h0 | hpos
        · exact (hadj_star.ne (Walk.eq_fst_of_sierpinskiConnectCount_eq_zero h0)).elim
        · rcases Nat.even_or_odd p.sierpinskiConnectCount with hev | hodd
          · obtain ⟨k, hadj_kg', -, -, -, hle⟩ :=
              Walk.sierpinski_length_ge_of_even_pos_connectCount p hev hpos
            obtain ⟨m, hm⟩ := hev
            have hr2 : 2 ≤ p.sierpinskiConnectCount := by omega
            have htri : H.dist h (f g') ≤ H.dist h (f k) + H.dist (f k) (f g') :=
              (hH h (f k)).dist_triangle_left (f g')
            have hphi : Φ k ≤ Φ gstar :=
              hgstar_max k ((mem_neighborFinset G g' k).mpr hadj_kg'.symm)
            dsimp only [Φ] at hphi
            omega
          · obtain ⟨-, -, hle⟩ := Walk.sierpinski_length_ge_of_odd_connectCount p hodd
            have hr1 : 1 ≤ p.sierpinskiConnectCount := Nat.succ_le_of_lt hodd.pos
            omega
    have henc_star : 2 ≤ {h : W | (gstar, h) ∈ (X : Set (V × W))}.encard := by
      rw [← hslice_coe gstar, Set.encard_coe_eq_coe_finsetCard, hslice_eq gstar]
      exact Nat.ofNat_le_cast.mpr h2gp
    have hcol_star : IsColinearSet H (f g') (slice gstar : Set W) := by
      rw [hslice_coe gstar]
      exact isColinearSet_fiberSlice_of_dist_eq hG hH hX hadj_star.ne hy₀ henc_star hdist_star
    calc H.generalPositionNumber = (slice gstar).card := (hslice_eq gstar).symm
      _ ≤ colinearNum H (f g') := hcol_star.card_le_colinearNum
      _ ≤ maxColinearNum H := colinearNum_le_maxColinearNum H (f g')
  · intro hEq
    refine le_antisymm (sierpinskiGpNum_le_card_mul_generalPositionNumber G H) ?_
    obtain ⟨u, hu⟩ := exists_maxColinearNum H
    obtain ⟨S, hS, hS_card⟩ := exists_finset_isColinearSet_card_eq H u
    let X : Finset (V × W) := Finset.univ ×ˢ S
    have hX_gp : (G.sierpinskiProduct H (fun _ ↦ u)).IsGeneralPositionSet (X : Set (V × W)) := by
      simpa [X, Finset.coe_product] using
        isGeneralPositionSet_univ_prod_of_isColinearSet hG hH hS
    calc Fintype.card V * H.generalPositionNumber = Fintype.card V * S.card := by
          rw [hS_card, hu, hEq]
      _ = X.card := by simp [X]
      _ ≤ (G.sierpinskiProduct H (fun _ ↦ u)).generalPositionNumber :=
        hX_gp.card_le_generalPositionNumber
      _ ≤ sierpinskiGpNum G H :=
        generalPositionNumber_sierpinskiProduct_le_sierpinskiGpNum G H (fun _ ↦ u)

/-- For any finite connected graph `G` of order at least `2` and any finite tree `T` of order at
least `3`, `sierpinskiGpNum G T = Fintype.card V * T.leaves.card`. -/
theorem isTree_sierpinskiGpNum_eq {T : SimpleGraph W} [Fintype V] [Fintype W] [DecidableRel T.Adj]
    (hG : G.Connected) (hV : 2 ≤ Fintype.card V) (hT : T.IsTree) (hW : 3 ≤ Fintype.card W) :
    sierpinskiGpNum G T = Fintype.card V * T.leaves.card := by
  have hW2 : 2 ≤ Nat.card W := by rw [← Fintype.card_eq_nat_card]; omega
  have hgp : T.generalPositionNumber = T.leaves.card :=
    hT.generalPositionNumber_eq_card_leaves (by omega)
  have hxi : maxColinearNum T = T.leaves.card := isTree_maxColinearNum_eq hT hW
  rw [← hgp]
  exact (connected_sierpinskiGpNum_eq_card_mul_iff hG hT.connected hV hW2).mpr (hgp.trans hxi.symm)

end ArbitraryBounds

/-! ### 5. Exact Formulas with `K₂` as the First Factor -/

section TopFinTwoFormulas

variable {W : Type*} {H : SimpleGraph W}

private lemma connected_top_fin_two : (⊤ : SimpleGraph (Fin 2)).Connected where
  preconnected a b := by
    by_cases h : a = b
    · subst h; exact Reachable.refl a
    · exact Adj.reachable h

private lemma colinearNum_add_le_generalPositionNumber_sierpinskiProduct_top_fin_two [Finite W]
    (hH : H.Connected) (f : Fin 2 → W) :
    colinearNum H (f 1) + colinearNum H (f 0) ≤
      ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).generalPositionNumber := by
  classical
  obtain ⟨S₀, hS₀, hcard₀⟩ := exists_finset_isColinearSet_card_eq H (f 1)
  obtain ⟨S₁, hS₁, hcard₁⟩ := exists_finset_isColinearSet_card_eq H (f 0)
  let X₀ : Finset (Fin 2 × W) := ({0} : Finset (Fin 2)) ×ˢ S₀
  let X₁ : Finset (Fin 2 × W) := ({1} : Finset (Fin 2)) ×ˢ S₁
  have hdisj : Disjoint X₀ X₁ := by
    refine Finset.disjoint_left.mpr fun p hp₀ hp₁ ↦ ?_
    have h0 : p.1 = 0 := Finset.mem_singleton.mp (Finset.mem_product.mp hp₀).1
    have h1 : p.1 = 1 := Finset.mem_singleton.mp (Finset.mem_product.mp hp₁).1
    exact absurd (h0.symm.trans h1) (by decide)
  have hcol : ∀ i : Fin 2,
      IsColinearSet H (f (1 - i)) {h : W | (i, h) ∈ ((X₀ ∪ X₁ : Finset _) : Set _)} := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      have hset0 : {h : W | ((0 : Fin 2), h) ∈ ((X₀ ∪ X₁ : Finset _) : Set _)} =
          (S₀ : Set W) := by ext h; simp [X₀, X₁]
      have hf0 : (1 : Fin 2) - 0 = 1 := rfl
      rw [hf0, hset0]
      exact hS₀
    · have hi1 : i = 1 := by omega
      subst hi1
      have hset1 : {h : W | ((1 : Fin 2), h) ∈ ((X₀ ∪ X₁ : Finset _) : Set _)} =
          (S₁ : Set W) := by ext h; simp [X₀, X₁]
      have hf1 : (1 : Fin 2) - 1 = 0 := rfl
      rw [hf1, hset1]
      exact hS₁
  have hgp : ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).IsGeneralPositionSet
      ((X₀ ∪ X₁ : Finset (Fin 2 × W)) : Set (Fin 2 × W)) := by
    rw [isGeneralPositionSet_iff_forall_not_isGeodesicBetween]
    rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ⟨g₃, h₃⟩ hx hy hz hbet
    obtain ⟨hxy, hyz, hxz, -, -, hd⟩ := isGeodesicBetween_iff_dist.mp hbet
    by_cases hg₁₂ : g₁ = g₂
    · subst hg₁₂
      have hh₁₂ : h₁ ≠ h₂ := fun h ↦ hxy (congrArg (Prod.mk g₁) h)
      rw [sierpinskiProduct_dist_fiber] at hd
      by_cases hg₁₃ : g₁ = g₃
      · subst hg₁₃
        have hh₂₃ : h₂ ≠ h₃ := fun h ↦ hyz (congrArg (Prod.mk g₁) h)
        have hh₁₃ : h₁ ≠ h₃ := fun h ↦ hxz (congrArg (Prod.mk g₁) h)
        rw [sierpinskiProduct_dist_fiber, sierpinskiProduct_dist_fiber] at hd
        exact isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp
          (hcol g₁).isGeneralPositionSet hx hy hz
          (isGeodesicBetween_iff_dist.mpr ⟨hh₁₂, hh₂₃, hh₁₃, hH h₁ h₂, hH h₂ h₃, hd⟩)
      · have hg₃_eq : g₃ = 1 - g₁ := by omega
        rw [hH.dist_sierpinskiProduct_top_fin_two f hg₁₃ h₂ h₃,
          hH.dist_sierpinskiProduct_top_fin_two f hg₁₃ h₁ h₃, hg₃_eq] at hd
        exact ((connected_isColinearSet_iff_dist hH).mp (hcol g₁)).2.2 hx hy hh₁₂ (by omega)
    · by_cases hg₂₃ : g₂ = g₃
      · subst hg₂₃
        have hh₂₃ : h₂ ≠ h₃ := fun h ↦ hyz (congrArg (Prod.mk g₂) h)
        have hg₁_eq : g₁ = 1 - g₂ := by omega
        rw [hH.dist_sierpinskiProduct_top_fin_two f hg₁₂ h₁ h₂, sierpinskiProduct_dist_fiber,
          hH.dist_sierpinskiProduct_top_fin_two f hg₁₂ h₁ h₃, hg₁_eq] at hd
        rw [dist_comm (u := f (1 - g₂)) (v := h₂), dist_comm (u := f (1 - g₂)) (v := h₃),
          dist_comm (u := h₂) (v := h₃)] at hd
        exact ((connected_isColinearSet_iff_dist hH).mp (hcol g₂)).2.2 hz hy hh₂₃.symm (by omega)
      · have hg₁₃ : g₁ = g₃ := by omega
        subst hg₁₃
        rw [hH.dist_sierpinskiProduct_top_fin_two f hg₁₂ h₁ h₂,
          hH.dist_sierpinskiProduct_top_fin_two f hg₂₃ h₂ h₃,
          sierpinskiProduct_dist_fiber] at hd
        have htri : H.dist h₁ h₃ ≤ H.dist h₁ (f g₂) + H.dist (f g₂) h₃ :=
          (hH h₁ (f g₂)).dist_triangle_left h₃
        omega
  calc colinearNum H (f 1) + colinearNum H (f 0) = S₀.card + S₁.card := by rw [hcard₀, hcard₁]
    _ = X₀.card + X₁.card := by simp [X₀, X₁]
    _ = (X₀ ∪ X₁).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).generalPositionNumber :=
      hgp.card_le_generalPositionNumber

private lemma generalPositionNumber_sierpinskiProduct_top_fin_two_le [Finite W] [Nontrivial W]
    (hH : H.Connected) (f : Fin 2 → W) :
    ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).generalPositionNumber ≤
      max H.generalPositionNumber (colinearNum H (f 1) + colinearNum H (f 0)) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨X, hX, hX_card⟩ :=
    ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).exists_finset_isGeneralPositionSet_card_eq
  let slice : Fin 2 → Finset W := fun i ↦ Finset.univ.filter fun h : W ↦ (i, h) ∈ X
  have hslice_coe : ∀ i : Fin 2,
      (slice i : Set W) = {h : W | (i, h) ∈ (X : Set (Fin 2 × W))} := by
    intro i; ext h; simp [slice]
  have hslice_gp : ∀ i : Fin 2, (slice i).card ≤ H.generalPositionNumber := fun i ↦ by
    have hgp : H.IsGeneralPositionSet (slice i : Set W) := by
      rw [hslice_coe i]
      exact isGeneralPositionSet_fiberSlice hX i
    exact hgp.card_le_generalPositionNumber
  have hcard_sum : X.card = (slice 0).card + (slice 1).card := by
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [card_eq_sum_fiberSlice X, huniv, Finset.sum_pair (by decide)]
  rw [← hX_card, hcard_sum]
  by_cases h0 : (slice 0).Nonempty
  · by_cases h1 : (slice 1).Nonempty
    · have hbound : ∀ (i j : Fin 2), i ≠ j → (slice j).Nonempty →
          (slice i).card ≤ colinearNum H (f j) := by
        intro i j hij ⟨yⱼ, hyⱼ⟩
        by_cases hle1 : (slice i).card ≤ 1
        · exact hle1.trans (one_le_colinearNum H (f j))
        · rw [not_le] at hle1
          have hyⱼX : (j, yⱼ) ∈ (X : Set (Fin 2 × W)) := by simpa [slice] using hyⱼ
          have henc : 2 ≤ {h : W | (i, h) ∈ (X : Set (Fin 2 × W))}.encard := by
            rw [← hslice_coe i, Set.encard_coe_eq_coe_finsetCard]
            exact Nat.ofNat_le_cast.mpr hle1
          have hcol : IsColinearSet H (f j) (slice i : Set W) := by
            rw [hslice_coe i]
            exact isColinearSet_fiberSlice_of_dist_eq connected_top_fin_two hH hX hij hyⱼX henc
              fun h ↦ hH.dist_sierpinskiProduct_top_fin_two f hij h yⱼ
          exact hcol.card_le_colinearNum
      exact (add_le_add (hbound 0 1 (by decide) h1) (hbound 1 0 (by decide) h0)).trans
        (le_max_right _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.card_empty, add_zero]
      exact (hslice_gp 0).trans (le_max_left _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.card_empty, zero_add]
    exact (hslice_gp 1).trans (le_max_left _ _)

/-- Exact formula for the lower Sierpiński general position number with $K_2$ as the first factor:
for any finite connected graph `H` on at least `2` vertices,
`lowerSierpinskiGpNum (⊤ : SimpleGraph (Fin 2)) H = 2 * minColinearNum H`. -/
theorem connected_lowerSierpinskiGpNum_top_fin_two [Finite W]
    (hH : H.Connected) (hW : 2 ≤ Nat.card W) :
    lowerSierpinskiGpNum (⊤ : SimpleGraph (Fin 2)) H = 2 * minColinearNum H := by
  classical
  have : Nonempty W := hH.nonempty
  have : Fintype W := Fintype.ofFinite W
  have : Nontrivial W :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_eq_nat_card]; omega)
  apply le_antisymm
  · obtain ⟨u, hu⟩ := exists_minColinearNum H
    refine (lowerSierpinskiGpNum_le_generalPositionNumber_sierpinskiProduct _ H (fun _ ↦ u)).trans
      ?_
    refine (generalPositionNumber_sierpinskiProduct_top_fin_two_le hH (fun _ ↦ u)).trans ?_
    exact max_le (connected_generalPositionNumber_le_two_mul_minColinearNum hH) (by omega)
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨f, rfl⟩
    dsimp only
    have h0 := minColinearNum_le_colinearNum H (f 0)
    have h1 := minColinearNum_le_colinearNum H (f 1)
    have hadd :=
      colinearNum_add_le_generalPositionNumber_sierpinskiProduct_top_fin_two hH f
    omega

/-- Exact formula for the Sierpiński general position number with $K_2$ as the first factor:
for any finite connected graph `H` on at least `2` vertices,
`sierpinskiGpNum (⊤ : SimpleGraph (Fin 2)) H = 2 * maxColinearNum H`. -/
theorem connected_sierpinskiGpNum_top_fin_two [Finite W]
    (hH : H.Connected) (hW : 2 ≤ Nat.card W) :
    sierpinskiGpNum (⊤ : SimpleGraph (Fin 2)) H = 2 * maxColinearNum H := by
  classical
  have : Nonempty W := hH.nonempty
  have : Fintype W := Fintype.ofFinite W
  have : Nontrivial W :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_eq_nat_card]; omega)
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨f, rfl⟩
    refine (generalPositionNumber_sierpinskiProduct_top_fin_two_le hH f).trans ?_
    have hgp : H.generalPositionNumber ≤ 2 * maxColinearNum H := by
      have h1 := connected_generalPositionNumber_le_two_mul_minColinearNum hH
      have h2 := minColinearNum_le_maxColinearNum H
      omega
    have h0 := colinearNum_le_maxColinearNum H (f 0)
    have h1 := colinearNum_le_maxColinearNum H (f 1)
    exact max_le hgp (by omega)
  · obtain ⟨u, hu⟩ := exists_maxColinearNum H
    have hadd :=
      colinearNum_add_le_generalPositionNumber_sierpinskiProduct_top_fin_two hH (fun _ ↦ u)
    have hle :=
      generalPositionNumber_sierpinskiProduct_le_sierpinskiGpNum (⊤ : SimpleGraph (Fin 2)) H
        (fun _ ↦ u)
    omega

end TopFinTwoFormulas

end Papers.arxiv_2404_05481
