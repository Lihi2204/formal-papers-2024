/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Meike Weiß and Alice C. Niemeyer, "Strong Embeddings of 3-Connected Cubic Planar Graphs on
Surfaces of non-negative Euler Characteristic", arXiv:2407.17972 (Discrete Mathematics &
Theoretical Computer Science, vol. 28:3, 2026, dmtcs:16872, DOI: 10.46298/dmtcs.16872),
https://arxiv.org/abs/2407.17972. Original paper copyright (c) 2024-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SurfaceEmbedding.PetrieLaplacian
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2407_17972.TargetInvariants

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-!
# $\mathbb{F}_2$-Laplacian Ranks and Planarity Bounds for Enami Target Families

Establishes planarity consequences for subgraphs of Wagner-planar graphs, column-space
characterizations of the $\mathbb{F}_2$ graph Laplacian `laplacianZMod2`, and the forward
$\mathbb{F}_2$-Laplacian rank and degree-parity invariants of Enami's projective-plane, torus,
and Klein-bottle target families (`arXiv:2407.17972`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.17972».Subgraph.isWagnerPlanar_coe`,
  `Papers.«arxiv-2407.17972».card_clique_le_four`,
  `Papers.«arxiv-2407.17972».not_biclique_three_three`.
* `Papers.«arxiv-2407.17972».lapCol`,
  `Papers.«arxiv-2407.17972».lapCol_apply`,
  `Papers.«arxiv-2407.17972».lapCol_symm`,
  `Papers.«arxiv-2407.17972».sum_lapCol`,
  `Papers.«arxiv-2407.17972».range_laplacianZMod2_eq_span_lapCol`.
* `Papers.«arxiv-2407.17972».finrank_range_laplacianZMod2_completeGraph_fin2`,
  `Papers.«arxiv-2407.17972».finrank_range_laplacianZMod2_completeGraph_fin4`,
  `Papers.«arxiv-2407.17972».finrank_range_laplacianZMod2_completeTripartiteGraph_222`,
  `Papers.«arxiv-2407.17972».finrank_range_laplacianZMod2_completeBipartiteGraph_two_even`,
  `Papers.«arxiv-2407.17972».finrank_range_laplacianZMod2_completeTripartiteGraph_11_odd`,
  `Papers.«arxiv-2407.17972».finrank_range_laplacianZMod2_completeBipartiteGraph_two_odd`,
  `Papers.«arxiv-2407.17972».finrank_range_laplacianZMod2_completeTripartiteGraph_11_even`,
  `Papers.«arxiv-2407.17972».finrank_range_laplacianZMod2_kleinA1`–`kleinA6`.
* `Papers.«arxiv-2407.17972».Subgraph.IsEnamiProjective.exists_odd_degree`,
  `Papers.«arxiv-2407.17972».Subgraph.IsEnamiProjective.finrank_range_laplacianZMod2`,
  `Papers.«arxiv-2407.17972».Subgraph.IsEnamiTorus.even_degree`,
  `Papers.«arxiv-2407.17972».Subgraph.IsEnamiTorus.finrank_range_laplacianZMod2`,
  `Papers.«arxiv-2407.17972».Subgraph.IsEnamiKleinBottle.exists_odd_degree`,
  `Papers.«arxiv-2407.17972».Subgraph.IsEnamiKleinBottle.finrank_range_laplacianZMod2`.

## Source correspondence

* `Strong_Graph_Embeddings.tex`: `\label{theorem:enami}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph

/-- Local decidable adjacency instance on `completeBipartiteGraph`. -/
local instance instDecidableRelCompleteBipartiteGraphAdjRank (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := fun _ _ ↦ by
  dsimp only [completeBipartiteGraph]; infer_instance

/-! ### 1. Planarity of Subgraphs and Forbidden Clique / Biclique Subsets -/

/-- Every subgraph `H` of a Wagner-planar graph `K` has Wagner-planar coercion `H.coe`. -/
theorem Subgraph.isWagnerPlanar_coe {W : Type*} {K : SimpleGraph W}
    (hplan : K.IsWagnerPlanar) (H : K.Subgraph) : H.coe.IsWagnerPlanar :=
  hplan.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ H.adj_sub h)

/-- Any clique finset in a Wagner-planar graph has cardinality at most `4`. -/
theorem card_clique_le_four {V₀ : Type*} {G₀ : SimpleGraph V₀}
    (hplan : G₀.IsWagnerPlanar) {S : Finset V₀}
    (hclq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G₀.Adj u v) : S.card ≤ 4 := by
  by_contra h5
  have hle : 5 ≤ S.card := by omega
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let f : Fin 5 → V₀ := fun i ↦ (eS (Fin.castLE hle i)).1
  have hf : Function.Injective f := fun i j hij ↦
    Fin.castLE_injective hle (eS.injective (Subtype.ext hij))
  have hadj : ∀ ⦃i j : Fin 5⦄, (completeGraph (Fin 5)).Adj i j → G₀.Adj (f i) (f j) :=
    fun i j hij ↦ hclq (f i) (eS _).2 (f j) (eS _).2 (hf.ne hij)
  exact hplan.not_isMinor_completeGraph_fin5 (IsMinor.of_injective_of_adj hf hadj)

/-- Disjoint vertex finsets `A` and `B` with all cross-edges present in a Wagner-planar graph
cannot both have cardinality at least `3`. -/
theorem not_biclique_three_three {V₀ : Type*} {G₀ : SimpleGraph V₀}
    (hplan : G₀.IsWagnerPlanar) {A B : Finset V₀} (hdisj : Disjoint A B)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, G₀.Adj a b) : ¬ (3 ≤ A.card ∧ 3 ≤ B.card) := by
  rintro ⟨hA, hB⟩
  let eA : Fin A.card ≃ A := A.equivFin.symm
  let eB : Fin B.card ≃ B := B.equivFin.symm
  let fA : Fin 3 → V₀ := fun i ↦ (eA (Fin.castLE hA i)).1
  let fB : Fin 3 → V₀ := fun j ↦ (eB (Fin.castLE hB j)).1
  have hfA : Function.Injective fA := fun i j h ↦
    Fin.castLE_injective hA (eA.injective (Subtype.ext h))
  have hfB : Function.Injective fB := fun i j h ↦
    Fin.castLE_injective hB (eB.injective (Subtype.ext h))
  have hmemA : ∀ i, fA i ∈ A := fun i ↦ (eA _).2
  have hmemB : ∀ j, fB j ∈ B := fun j ↦ (eB _).2
  let f : Fin 3 ⊕ Fin 3 → V₀ := Sum.elim fA fB
  have hf : Function.Injective f := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hfA h)
    · have h' : fA i = fB j := h
      exact False.elim (Finset.disjoint_left.mp hdisj (hmemA i) (h' ▸ hmemB j))
    · have h' : fB i = fA j := h
      exact False.elim (Finset.disjoint_left.mp hdisj (h' ▸ hmemA j) (hmemB i))
    · exact congrArg Sum.inr (hfB h)
  have hadj : ∀ ⦃u v : Fin 3 ⊕ Fin 3⦄,
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v → G₀.Adj (f u) (f v) := by
    rintro (i | i) (j | j) huv
    · simp at huv
    · exact hcross (fA i) (hmemA i) (fB j) (hmemB j)
    · exact (hcross (fA j) (hmemA j) (fB i) (hmemB i)).symm
    · simp at huv
  exact hplan.not_isMinor_completeBipartiteGraph_fin3 (IsMinor.of_injective_of_adj hf hadj)

/-! ### 2. $\mathbb{F}_2$-Laplacian Columns, Span, and `ZMod 2` Helpers -/

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  revert x y h; decide

private lemma zmod2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma natCast_zmod2_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma natCast_zmod2_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  rw [← Nat.not_even_iff_odd, ← natCast_zmod2_eq_zero_iff]
  rcases zmod2_zero_or_one (n : ZMod 2) with h | h <;> simp [h]

/-- The `u`-th column of the $\mathbb{F}_2$ graph Laplacian `laplacianZMod2 G`. -/
def lapCol {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (u : W) : W → ZMod 2 :=
  laplacianZMod2 G (Pi.single u 1)

/-- Unapplied unfolding equation for `lapCol`. -/
theorem lapCol_def {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (u : W) :
    lapCol G u = laplacianZMod2 G (Pi.single u 1) := by rfl

/-- Every column `lapCol G u` lies in the range of `laplacianZMod2 G`. -/
theorem lapCol_mem_range_laplacianZMod2 {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (u : W) :
    lapCol G u ∈ LinearMap.range (laplacianZMod2 G) := by
  exact ⟨Pi.single u 1, rfl⟩

/-- Entrywise formula for `lapCol G u v` in terms of vertex degree and adjacency. -/
theorem lapCol_apply {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (u v : W) :
    lapCol G u v = if v = u then (G.degree u : ZMod 2) else if G.Adj u v then 1 else 0 := by
  rw [lapCol_def, laplacianZMod2_apply]
  by_cases hvu : v = u
  · subst hvu
    have hsum : ∑ w ∈ G.neighborFinset v, (Pi.single v (1 : ZMod 2)) w = 0 :=
      Finset.sum_eq_zero fun w hw ↦ Pi.single_eq_of_ne
        (G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm 1
    simp [hsum]
  · by_cases hadj : G.Adj u v
    · have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ w ∈ (G.neighborFinset v).erase u, (Pi.single u (1 : ZMod 2)) w = 0 :=
        Finset.sum_eq_zero fun w hw ↦ Pi.single_eq_of_ne (Finset.ne_of_mem_erase hw) 1
      simp [hvu, hadj, hrest]
    · have hsum : ∑ w ∈ G.neighborFinset v, (Pi.single u (1 : ZMod 2)) w = 0 := by
        refine Finset.sum_eq_zero fun w hw ↦ Pi.single_eq_of_ne (fun hwu ↦ hadj ?_) 1
        subst hwu; exact ((G.mem_neighborFinset v w).mp hw).symm
      simp [hvu, hadj, hsum]

/-- Symmetry of the $\mathbb{F}_2$ Laplacian entries: `lapCol G u v = lapCol G v u`. -/
theorem lapCol_symm {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (u v : W) : lapCol G u v = lapCol G v u := by
  rw [lapCol_apply, lapCol_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv, G.adj_comm]

/-- In a graph without isolated vertices, every $\mathbb{F}_2$ Laplacian column is nonzero. -/
theorem lapCol_ne_zero_of_no_isolated {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hni : ∀ u : W, ∃ v : W, G.Adj u v) (u : W) :
    lapCol G u ≠ 0 := by
  obtain ⟨v, huv⟩ := hni u
  intro h0
  have hv : lapCol G u v = 0 := congrFun h0 v
  simp [lapCol_apply, huv.ne.symm, huv] at hv

/-- The entries of any $\mathbb{F}_2$ Laplacian column `lapCol G u` sum to `0`. -/
theorem sum_lapCol {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (u : W) : ∑ v : W, lapCol G u v = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hdiag : lapCol G u u = (G.degree u : ZMod 2) := by simp [lapCol_apply]
  have hoff : ∑ v ∈ Finset.univ.erase u, lapCol G u v = (G.degree u : ZMod 2) := by
    have h1 : ∀ v ∈ Finset.univ.erase u,
        lapCol G u v = if v ∈ G.neighborFinset u then 1 else 0 := by
      intro v hv
      simp [lapCol_apply, Finset.ne_of_mem_erase hv, G.mem_neighborFinset]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hfilt : (Finset.univ.erase u).filter (· ∈ G.neighborFinset u) = G.neighborFinset u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        G.mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne.symm, h⟩⟩
    rw [hfilt, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_one]
  rw [hdiag, hoff, zmod2_add_self]

/-- The range of `laplacianZMod2 G` is the `ZMod 2`-span of its columns `lapCol G u`. -/
theorem range_laplacianZMod2_eq_span_lapCol {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    LinearMap.range (laplacianZMod2 G) = Submodule.span (ZMod 2) (Set.range (lapCol G)) := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    have hf : f = ∑ u : W, f u • Pi.single u (1 : ZMod 2) := by
      ext v; simp [Pi.single_apply]
    rw [hf, map_sum]
    refine Submodule.sum_mem _ fun u _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    exact ⟨Pi.single u 1, rfl⟩

private def lapEntry {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (u v : W) : ZMod 2 :=
  if v = u then (G.degree u : ZMod 2) else if G.Adj u v then 1 else 0

private lemma lapCol_eq_lapEntry {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (u : W) : lapCol G u = lapEntry G u :=
  funext (lapCol_apply G u)

private lemma finrank_range_laplacianZMod2_eq_one_of_const_one {W : Type*} [Fintype W]
    [DecidableEq W] [Nonempty W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (hcol : ∀ u v : W, lapEntry G u v = 1) :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 G)) = 1 := by
  rw [range_laplacianZMod2_eq_span_lapCol]
  have hrng : Set.range (lapCol G) = {(fun _ : W ↦ (1 : ZMod 2))} := by
    ext f; simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩; ext v; rw [lapCol_eq_lapEntry]; exact hcol u v
    · rintro rfl
      obtain ⟨u₀⟩ := ‹Nonempty W›
      exact ⟨u₀, funext fun v ↦ (lapCol_apply G u₀ v).trans (hcol u₀ v)⟩
  rw [hrng, finrank_span_singleton]
  obtain ⟨u₀⟩ := ‹Nonempty W›
  intro h0
  exact one_ne_zero (congrFun h0 u₀)

private lemma linearIndependent_two_zmod2 {W : Type*} {α β : W → ZMod 2}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hne : α ≠ β) :
    LinearIndependent (ZMod 2) ![α, β] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  fin_cases i
  · rcases zmod2_zero_or_one (c 0) with h0 | h0 <;> rcases zmod2_zero_or_one (c 1) with h1 | h1
    · exact h0
    · rw [h0, h1, zero_smul, zero_add, one_smul] at hc; exact False.elim (hβ hc)
    · rw [h0, h1, one_smul, zero_smul, add_zero] at hc; exact False.elim (hα hc)
    · rw [h0, h1, one_smul, one_smul] at hc
      exact False.elim (hne (funext fun w ↦ zmod2_eq_of_add_eq_zero (congrFun hc w)))
  · rcases zmod2_zero_or_one (c 0) with h0 | h0 <;> rcases zmod2_zero_or_one (c 1) with h1 | h1
    · exact h1
    · rw [h0, h1, zero_smul, zero_add, one_smul] at hc; exact False.elim (hβ hc)
    · rw [h0, h1, one_smul, zero_smul, add_zero] at hc; exact False.elim (hα hc)
    · rw [h0, h1, one_smul, one_smul] at hc
      exact False.elim (hne (funext fun w ↦ zmod2_eq_of_add_eq_zero (congrFun hc w)))

private lemma finrank_range_laplacianZMod2_eq_two_of_two_cols {W : Type*} [Fintype W]
    [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj] (u₀ v₀ : W)
    (hu₀ : lapCol G u₀ ≠ 0) (hv₀ : lapCol G v₀ ≠ 0) (hne : lapCol G u₀ ≠ lapCol G v₀)
    (hspan : ∀ w : W, lapCol G w = lapCol G u₀ ∨ lapCol G w = lapCol G v₀ ∨
      lapCol G w = lapCol G u₀ + lapCol G v₀) :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 G)) = 2 := by
  rw [range_laplacianZMod2_eq_span_lapCol]
  have hsub : Submodule.span (ZMod 2) (Set.range (lapCol G)) =
      Submodule.span (ZMod 2) (Set.range ![lapCol G u₀, lapCol G v₀]) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      rcases hspan w with hw | hw | hw
      · rw [hw]; exact Submodule.subset_span ⟨0, rfl⟩
      · rw [hw]; exact Submodule.subset_span ⟨1, rfl⟩
      · rw [hw]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> [exact Submodule.subset_span ⟨u₀, rfl⟩;
        exact Submodule.subset_span ⟨v₀, rfl⟩]
  rw [hsub, finrank_span_eq_card (linearIndependent_two_zmod2 hu₀ hv₀ hne), Fintype.card_fin]

private lemma finrank_range_laplacianZMod2_eq_two_of_lapEntry {W : Type*} [Fintype W]
    [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj] (u₀ v₀ : W)
    (h : (∃ x : W, lapEntry G u₀ x ≠ 0) ∧ (∃ x : W, lapEntry G v₀ x ≠ 0) ∧
      (∃ x : W, lapEntry G u₀ x ≠ lapEntry G v₀ x) ∧
      ∀ w : W, (∀ x : W, lapEntry G w x = lapEntry G u₀ x) ∨
        (∀ x : W, lapEntry G w x = lapEntry G v₀ x) ∨
        (∀ x : W, lapEntry G w x = lapEntry G u₀ x + lapEntry G v₀ x)) :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 G)) = 2 := by
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, ⟨x₃, hx₃⟩, hspan⟩ := h
  refine finrank_range_laplacianZMod2_eq_two_of_two_cols u₀ v₀
    (fun h0 ↦ hx₁ (by simpa [lapCol_eq_lapEntry] using congrFun h0 x₁))
    (fun h0 ↦ hx₂ (by simpa [lapCol_eq_lapEntry] using congrFun h0 x₂))
    (fun heq ↦ hx₃ (by simpa [lapCol_eq_lapEntry] using congrFun heq x₃))
    fun w ↦ ?_
  simp only [lapCol_eq_lapEntry]
  rcases hspan w with hw | hw | hw
  · exact Or.inl (funext hw)
  · exact Or.inr (Or.inl (funext hw))
  · exact Or.inr (Or.inr (funext hw))

/-! ### 3. Forward Direction: $\mathbb{F}_2$-Laplacian Ranks and Parities of Target Families -/

/-- The complete graph $K_2$ has $\mathbb{F}_2$-Laplacian rank `1`. -/
theorem finrank_range_laplacianZMod2_completeGraph_fin2 :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 (completeGraph (Fin 2)))) = 1 :=
  finrank_range_laplacianZMod2_eq_one_of_const_one (by decide)

/-- The complete graph $K_4$ has $\mathbb{F}_2$-Laplacian rank `1`. -/
theorem finrank_range_laplacianZMod2_completeGraph_fin4 :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 (completeGraph (Fin 4)))) = 1 :=
  finrank_range_laplacianZMod2_eq_one_of_const_one (by decide)

/-- The octahedral graph $K_{2,2,2}$ has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem finrank_range_laplacianZMod2_completeTripartiteGraph_222 :
    Module.finrank (ZMod 2)
      (LinearMap.range (laplacianZMod2 (completeTripartiteGraph 2 2 2))) = 2 :=
  finrank_range_laplacianZMod2_eq_two_of_lapEntry (.inl 0) (.inr (.inl 0)) (by decide)

/-- The complete bipartite graph $K_{2,2m}$ (`1 ≤ m`) has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem finrank_range_laplacianZMod2_completeBipartiteGraph_two_even {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank (ZMod 2)
      (LinearMap.range (laplacianZMod2 (completeBipartiteGraph (Fin 2) (Fin (2 * m))))) = 2 := by
  let b₀ : Fin (2 * m) := ⟨0, by omega⟩
  have heven : ((2 * m : ℕ) : ZMod 2) = 0 := (natCast_zmod2_eq_zero_iff _).mpr ⟨m, by ring⟩
  have hcolL : ∀ (a : Fin 2) (x : Fin 2 ⊕ Fin (2 * m)),
      lapCol (completeBipartiteGraph (Fin 2) (Fin (2 * m))) (.inl a) x =
        match x with | .inl _ => 0 | .inr _ => 1 := by
    intro a x; rw [lapCol_apply]
    rcases x with a' | b'
    · by_cases h : a' = a <;> simp [h, heven]
    · simp
  have hcolR : ∀ (b : Fin (2 * m)) (x : Fin 2 ⊕ Fin (2 * m)),
      lapCol (completeBipartiteGraph (Fin 2) (Fin (2 * m))) (.inr b) x =
        match x with | .inl _ => 1 | .inr _ => 0 := by
    intro b x; rw [lapCol_apply]
    rcases x with a' | b'
    · simp
    · by_cases h : b' = b <;> simp [h, CharTwo.two_eq_zero]
  refine finrank_range_laplacianZMod2_eq_two_of_two_cols (.inl 0) (.inr b₀)
    (fun h ↦ by simpa [hcolL] using congrFun h (.inr b₀))
    (fun h ↦ by simpa [hcolR] using congrFun h (.inl 0))
    (fun h ↦ by simpa [hcolL, hcolR] using congrFun h (.inl 0))
    fun w ↦ ?_
  rcases w with a | b
  · left; ext x; rw [hcolL, hcolL]
  · right; left; ext x; rw [hcolR, hcolR]

/-- The complete tripartite graph $K_{1,1,2m-1}$ (`1 ≤ m`) has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem finrank_range_laplacianZMod2_completeTripartiteGraph_11_odd {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank (ZMod 2)
      (LinearMap.range (laplacianZMod2 (completeTripartiteGraph 1 1 (2 * m - 1)))) = 2 := by
  have heven : ((1 + (2 * m - 1) : ℕ) : ZMod 2) = 0 :=
    (natCast_zmod2_eq_zero_iff _).mpr ⟨m, by omega⟩
  have hcol1 : ∀ x : Fin 1 ⊕ Fin 1 ⊕ Fin (2 * m - 1),
      lapCol (completeTripartiteGraph 1 1 (2 * m - 1)) (.inl 0) x =
        match x with | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 1 := by
    intro x; rw [lapCol_apply]
    rcases x with a | b | c
    · rw [Subsingleton.elim a 0]; simp [heven]
    · simp
    · simp
  have hcol2 : ∀ x : Fin 1 ⊕ Fin 1 ⊕ Fin (2 * m - 1),
      lapCol (completeTripartiteGraph 1 1 (2 * m - 1)) (.inr (.inl 0)) x =
        match x with | .inl _ => 1 | .inr (.inl _) => 0 | .inr (.inr _) => 1 := by
    intro x; rw [lapCol_apply]
    rcases x with a | b | c
    · simp
    · rw [Subsingleton.elim b 0]; simp [heven]
    · simp
  have hcol3 : ∀ (c : Fin (2 * m - 1)) (x : Fin 1 ⊕ Fin 1 ⊕ Fin (2 * m - 1)),
      lapCol (completeTripartiteGraph 1 1 (2 * m - 1)) (.inr (.inr c)) x =
        match x with | .inl _ => 1 | .inr (.inl _) => 1 | .inr (.inr _) => 0 := by
    intro c x; rw [lapCol_apply]
    rcases x with a | b | c'
    · simp
    · simp
    · by_cases h : c' = c <;> simp [h, CharTwo.two_eq_zero]
  refine finrank_range_laplacianZMod2_eq_two_of_two_cols (.inl 0) (.inr (.inl 0))
    (fun h ↦ by simpa [hcol1] using congrFun h (.inr (.inl 0)))
    (fun h ↦ by simpa [hcol2] using congrFun h (.inl 0))
    (fun h ↦ by simpa [hcol1, hcol2] using congrFun h (.inl 0))
    fun w ↦ ?_
  rcases w with a | b | c
  · rw [Subsingleton.elim a 0]; left; rfl
  · rw [Subsingleton.elim b 0]; right; left; rfl
  · right; right; ext x; simp only [Pi.add_apply, hcol3, hcol1, hcol2]
    rcases x with _ | _ | _ <;> dsimp only <;> decide

/-- The complete bipartite graph $K_{2,2m-1}$ (`1 ≤ m`) has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem finrank_range_laplacianZMod2_completeBipartiteGraph_two_odd {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank (ZMod 2) (LinearMap.range
      (laplacianZMod2 (completeBipartiteGraph (Fin 2) (Fin (2 * m - 1))))) = 2 := by
  have hodd : ((2 * m - 1 : ℕ) : ZMod 2) = 1 :=
    (natCast_zmod2_eq_one_iff _).mpr ⟨m - 1, by omega⟩
  have hcolL : ∀ (a : Fin 2) (x : Fin 2 ⊕ Fin (2 * m - 1)),
      lapCol (completeBipartiteGraph (Fin 2) (Fin (2 * m - 1))) (.inl a) x =
        match x with | .inl a' => if a' = a then 1 else 0 | .inr _ => 1 := by
    intro a x; rw [lapCol_apply]
    rcases x with a' | b'
    · by_cases h : a' = a <;> simp [h, hodd]
    · simp
  have hcolR : ∀ (b : Fin (2 * m - 1)) (x : Fin 2 ⊕ Fin (2 * m - 1)),
      lapCol (completeBipartiteGraph (Fin 2) (Fin (2 * m - 1))) (.inr b) x =
        match x with | .inl _ => 1 | .inr _ => 0 := by
    intro b x; rw [lapCol_apply]
    rcases x with a' | b'
    · simp
    · by_cases h : b' = b <;> simp [h, CharTwo.two_eq_zero]
  refine finrank_range_laplacianZMod2_eq_two_of_two_cols (.inl 0) (.inl 1)
    (fun h ↦ by simpa [hcolL] using congrFun h (.inl 0))
    (fun h ↦ by simpa [hcolL] using congrFun h (.inl 1))
    (fun h ↦ by simpa [hcolL] using congrFun h (.inl 0))
    fun w ↦ ?_
  rcases w with a | b
  · fin_cases a <;> [left; (right; left)] <;> rfl
  · right; right; ext x; simp only [Pi.add_apply, hcolR, hcolL]
    rcases x with a' | _
    · dsimp only; revert a'; decide
    · dsimp only; decide

/-- The complete tripartite graph $K_{1,1,2m}$ (`1 ≤ m`) has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem finrank_range_laplacianZMod2_completeTripartiteGraph_11_even {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank (ZMod 2)
      (LinearMap.range (laplacianZMod2 (completeTripartiteGraph 1 1 (2 * m)))) = 2 := by
  let c₀ : Fin (2 * m) := ⟨0, by omega⟩
  have hodd : ((1 + 2 * m : ℕ) : ZMod 2) = 1 :=
    (natCast_zmod2_eq_one_iff _).mpr ⟨m, by omega⟩
  have hcol1 : ∀ x : Fin 1 ⊕ Fin 1 ⊕ Fin (2 * m),
      lapCol (completeTripartiteGraph 1 1 (2 * m)) (.inl 0) x = 1 := by
    intro x; rw [lapCol_apply]
    rcases x with a | b | c
    · rw [Subsingleton.elim a 0]; simp [hodd]
    · simp
    · simp
  have hcol2 : ∀ x : Fin 1 ⊕ Fin 1 ⊕ Fin (2 * m),
      lapCol (completeTripartiteGraph 1 1 (2 * m)) (.inr (.inl 0)) x = 1 := by
    intro x; rw [lapCol_apply]
    rcases x with a | b | c
    · simp
    · rw [Subsingleton.elim b 0]; simp [hodd]
    · simp
  have hcol3 : ∀ (c : Fin (2 * m)) (x : Fin 1 ⊕ Fin 1 ⊕ Fin (2 * m)),
      lapCol (completeTripartiteGraph 1 1 (2 * m)) (.inr (.inr c)) x =
        match x with | .inl _ => 1 | .inr (.inl _) => 1 | .inr (.inr _) => 0 := by
    intro c x; rw [lapCol_apply]
    rcases x with a | b | c'
    · simp
    · simp
    · by_cases h : c' = c <;> simp [h, CharTwo.two_eq_zero]
  refine finrank_range_laplacianZMod2_eq_two_of_two_cols (.inl 0) (.inr (.inr c₀))
    (fun h ↦ by simpa [hcol1] using congrFun h (.inl 0))
    (fun h ↦ by simpa [hcol3] using congrFun h (.inl 0))
    (fun h ↦ by simpa [hcol1, hcol3] using congrFun h (.inr (.inr c₀)))
    fun w ↦ ?_
  rcases w with a | b | c
  · rw [Subsingleton.elim a 0]; left; rfl
  · rw [Subsingleton.elim b 0]; left; ext x; rw [hcol2, hcol1]
  · right; left; ext x; rw [hcol3, hcol3]

/-- Graph `kleinA1` has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem finrank_range_laplacianZMod2_kleinA1 :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 kleinA1)) = 2 :=
  finrank_range_laplacianZMod2_eq_two_of_lapEntry 0 2 (by decide)

/-- Graph `kleinA2` has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem finrank_range_laplacianZMod2_kleinA2 :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 kleinA2)) = 2 :=
  finrank_range_laplacianZMod2_eq_two_of_lapEntry 0 2 (by decide)

/-- Graph `kleinA3` has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem finrank_range_laplacianZMod2_kleinA3 :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 kleinA3)) = 2 :=
  finrank_range_laplacianZMod2_eq_two_of_lapEntry 0 4 (by decide)

/-- Graph `kleinA4` has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem finrank_range_laplacianZMod2_kleinA4 :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 kleinA4)) = 2 :=
  finrank_range_laplacianZMod2_eq_two_of_lapEntry 0 4 (by decide)

/-- Graph `kleinA5` has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem finrank_range_laplacianZMod2_kleinA5 :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 kleinA5)) = 2 :=
  finrank_range_laplacianZMod2_eq_two_of_lapEntry 0 4 (by decide)

/-- Graph `kleinA6` has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem finrank_range_laplacianZMod2_kleinA6 :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 kleinA6)) = 2 :=
  finrank_range_laplacianZMod2_eq_two_of_lapEntry 0 4 (by decide)

/-- Every subgraph in Enami's projective-plane family has an odd-degree vertex. -/
theorem Subgraph.IsEnamiProjective.exists_odd_degree {W : Type*} {K : SimpleGraph W}
    {H : K.Subgraph} [Fintype H.verts] [DecidableRel H.coe.Adj]
    (h : Subgraph.IsEnamiProjective H) : ∃ v : H.verts, Odd (H.coe.degree v) := by
  rw [Subgraph.isEnamiProjective_iff] at h
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · obtain ⟨u, hu⟩ := completeGraph_fin2_exists_odd_degree
    exact ⟨e.symm u, by rwa [e.symm.degree_eq]⟩
  · obtain ⟨u, hu⟩ := completeGraph_fin4_exists_odd_degree
    exact ⟨e.symm u, by rwa [e.symm.degree_eq]⟩

/-- Every subgraph in Enami's projective-plane family has $\mathbb{F}_2$-Laplacian rank `1`. -/
theorem Subgraph.IsEnamiProjective.finrank_range_laplacianZMod2 {W : Type*} {K : SimpleGraph W}
    {H : K.Subgraph} [Fintype H.verts] [DecidableEq H.verts] [DecidableRel H.coe.Adj]
    (h : Subgraph.IsEnamiProjective H) :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 H.coe)) = 1 := by
  rw [Subgraph.isEnamiProjective_iff] at h
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact (e.finrank_range_laplacianZMod2).trans finrank_range_laplacianZMod2_completeGraph_fin2
  · exact (e.finrank_range_laplacianZMod2).trans finrank_range_laplacianZMod2_completeGraph_fin4

/-- Every vertex of a subgraph in Enami's torus family has even degree. -/
theorem Subgraph.IsEnamiTorus.even_degree {W : Type*} {K : SimpleGraph W}
    {H : K.Subgraph} [Fintype H.verts] [DecidableRel H.coe.Adj]
    (h : Subgraph.IsEnamiTorus H) (v : H.verts) : Even (H.coe.degree v) := by
  rw [Subgraph.isEnamiTorus_iff] at h
  rcases h with ⟨⟨e⟩⟩ | ⟨m, _, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · rw [← e.degree_eq]; exact completeTripartiteGraph_222_even_degree (e v)
  · rw [← e.degree_eq]; exact completeBipartiteGraph_two_even_even_degree m (e v)
  · rw [← e.degree_eq]; exact completeTripartiteGraph_11_odd_even_degree hm (e v)

/-- Every subgraph in Enami's torus family has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem Subgraph.IsEnamiTorus.finrank_range_laplacianZMod2 {W : Type*} {K : SimpleGraph W}
    {H : K.Subgraph} [Fintype H.verts] [DecidableEq H.verts] [DecidableRel H.coe.Adj]
    (h : Subgraph.IsEnamiTorus H) :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 H.coe)) = 2 := by
  rw [Subgraph.isEnamiTorus_iff] at h
  rcases h with ⟨⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · exact (e.finrank_range_laplacianZMod2).trans
      finrank_range_laplacianZMod2_completeTripartiteGraph_222
  · exact (e.finrank_range_laplacianZMod2).trans
      (finrank_range_laplacianZMod2_completeBipartiteGraph_two_even hm)
  · exact (e.finrank_range_laplacianZMod2).trans
      (finrank_range_laplacianZMod2_completeTripartiteGraph_11_odd hm)

/-- Every subgraph in Enami's Klein-bottle family has an odd-degree vertex. -/
theorem Subgraph.IsEnamiKleinBottle.exists_odd_degree {W : Type*} {K : SimpleGraph W}
    {H : K.Subgraph} [Fintype H.verts] [DecidableRel H.coe.Adj]
    (h : Subgraph.IsEnamiKleinBottle H) : ∃ v : H.verts, Odd (H.coe.degree v) := by
  rw [Subgraph.isEnamiKleinBottle_iff] at h
  rcases h with ⟨m, hm, ⟨e⟩⟩ | ⟨m, _, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · obtain ⟨u, hu⟩ := completeBipartiteGraph_two_odd_exists_odd_degree hm
    exact ⟨e.symm u, by simpa [e.symm.degree_eq] using hu⟩
  · obtain ⟨u, hu⟩ := completeTripartiteGraph_11_even_exists_odd_degree m
    exact ⟨e.symm u, by simpa [e.symm.degree_eq] using hu⟩
  · obtain ⟨u, hu⟩ := kleinA1_exists_odd_degree
    exact ⟨e.symm u, by simpa [e.symm.degree_eq] using hu⟩
  · obtain ⟨u, hu⟩ := kleinA2_exists_odd_degree
    exact ⟨e.symm u, by simpa [e.symm.degree_eq] using hu⟩
  · obtain ⟨u, hu⟩ := kleinA3_exists_odd_degree
    exact ⟨e.symm u, by simpa [e.symm.degree_eq] using hu⟩
  · obtain ⟨u, hu⟩ := kleinA4_exists_odd_degree
    exact ⟨e.symm u, by simpa [e.symm.degree_eq] using hu⟩
  · obtain ⟨u, hu⟩ := kleinA5_exists_odd_degree
    exact ⟨e.symm u, by simpa [e.symm.degree_eq] using hu⟩
  · obtain ⟨u, hu⟩ := kleinA6_exists_odd_degree
    exact ⟨e.symm u, by simpa [e.symm.degree_eq] using hu⟩

/-- Every subgraph in Enami's Klein-bottle family has $\mathbb{F}_2$-Laplacian rank `2`. -/
theorem Subgraph.IsEnamiKleinBottle.finrank_range_laplacianZMod2 {W : Type*} {K : SimpleGraph W}
    {H : K.Subgraph} [Fintype H.verts] [DecidableEq H.verts] [DecidableRel H.coe.Adj]
    (h : Subgraph.IsEnamiKleinBottle H) :
    Module.finrank (ZMod 2) (LinearMap.range (laplacianZMod2 H.coe)) = 2 := by
  rw [Subgraph.isEnamiKleinBottle_iff] at h
  rcases h with ⟨m, hm, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact (e.finrank_range_laplacianZMod2).trans
      (finrank_range_laplacianZMod2_completeBipartiteGraph_two_odd hm)
  · exact (e.finrank_range_laplacianZMod2).trans
      (finrank_range_laplacianZMod2_completeTripartiteGraph_11_even hm)
  · exact (e.finrank_range_laplacianZMod2).trans finrank_range_laplacianZMod2_kleinA1
  · exact (e.finrank_range_laplacianZMod2).trans finrank_range_laplacianZMod2_kleinA2
  · exact (e.finrank_range_laplacianZMod2).trans finrank_range_laplacianZMod2_kleinA3
  · exact (e.finrank_range_laplacianZMod2).trans finrank_range_laplacianZMod2_kleinA4
  · exact (e.finrank_range_laplacianZMod2).trans finrank_range_laplacianZMod2_kleinA5
  · exact (e.finrank_range_laplacianZMod2).trans finrank_range_laplacianZMod2_kleinA6

end Papers.arxiv_2407_17972
