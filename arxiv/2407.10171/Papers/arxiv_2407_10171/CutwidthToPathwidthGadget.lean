module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Qubit-count optimization
   using ZX-calculus", arXiv:2407.10171, https://arxiv.org/abs/2407.10171. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Papers.arxiv_2407_10171.GraphWidths

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Cutwidth-to-Pathwidth Gadget Construction

This module isolates the combinatorial gadget `cwHatGraph` used in the unconditional polynomial-time
reduction `Cutwidth ≤_p Pathwidth` (supporting Theorem 6 of Vivien Vandaele,
*"Qubit-count optimization using ZX-calculus"*, `arXiv:2407.10171`).

Given a simple graph `G` on `Fin n` with `m` undirected edges (`k < m`), setting `W = 2m + 1` and
`B = W + m + k`, `cwHatGraph` builds a graph on `2B + nW` vertices consisting of two end cliques
`L, R` of size `B` (hosting edge endpoints `e_L, e_R` plus dummies) and `n` vertex cliques `C_v`
of size `W` completely joined to `e_L, e_R` for every incident edge `e`. We prove the exact
equivalence `(cwHatGraph E).HasPathwidthLe (B - 1) ↔ cutwidth G ≤ k`.

## Main definitions

* `Papers.arxiv_2407_10171.cwHatGraph`: the `(2B + nW)`-vertex reduction graph `G_hat`.

## Main results

* `Papers.arxiv_2407_10171.exists_bag_containing_clique`: Helly property for cliques in a
  path-decomposition.
* `Papers.arxiv_2407_10171.cwHatGraph_hasPathwidthLe_iff`: exact equivalence
  `(cwHatGraph E).HasPathwidthLe (B - 1) ↔ cutwidth G ≤ k`.
-/

public section

namespace Papers.arxiv_2407_10171

/-- **Helly property for cliques in a path-decomposition**: every nonempty finite clique `K` is
contained in some single bag `X t`. -/
theorem exists_bag_containing_clique {V : Type*} {G : SimpleGraph V}
    {ℓ : ℕ} {X : Fin ℓ → Set V} (hPD : G.IsPathDecomposition X)
    {K : Finset V} (hKne : K.Nonempty)
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) :
    ∃ t : Fin ℓ, (K : Set V) ⊆ X t := by
  classical
  let bagsOf : V → Finset (Fin ℓ) := fun v ↦ Finset.univ.filter fun i : Fin ℓ ↦ v ∈ X i
  have hne : ∀ v : V, (bagsOf v).Nonempty := fun v ↦ by
    obtain ⟨i, hi⟩ := hPD.exists_mem_of_vertex v
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let first : V → Fin ℓ := fun v ↦ (bagsOf v).min' (hne v)
  have hfirst_mem : ∀ v : V, v ∈ X (first v) := fun v ↦
    (Finset.mem_filter.mp (Finset.min'_mem (bagsOf v) (hne v))).2
  have hfirst_le : ∀ {v : V} {i : Fin ℓ}, v ∈ X i → first v ≤ i := fun hi ↦
    Finset.min'_le (bagsOf _) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  obtain ⟨u₀, hu₀K, hu₀_max⟩ := Finset.exists_max_image K first hKne
  refine ⟨first u₀, fun u hu ↦ ?_⟩
  have huK : u ∈ K := hu
  by_cases heq : u = u₀
  · subst heq; exact hfirst_mem u
  · obtain ⟨j, huj, hu₀j⟩ := hPD.exists_bag_of_adj (hK u huK u₀ hu₀K heq)
    exact hPD.inter_subset_of_le (hu₀_max u huK) (hfirst_le hu₀j) ⟨hfirst_mem u, huj⟩

/-- Abstract `G_hat` graph on `Fin (2 * B + n * W)` associated with an edge list
`E : Fin m → Fin n × Fin n` of distinct unordered edges (`(E e).1 < (E e).2`). -/
def cwHatGraph {n m W B : ℕ} (_hB : m ≤ B) (E : Fin m → Fin n × Fin n) :
    SimpleGraph (Fin (2 * B + n * W)) where
  Adj a b :=
    a ≠ b ∧
    ((a.1 < B ∧ b.1 < B) ∨
     (B ≤ a.1 ∧ a.1 < 2 * B ∧ B ≤ b.1 ∧ b.1 < 2 * B) ∨
     (∃ v : Fin n, 2 * B + v.1 * W ≤ a.1 ∧ a.1 < 2 * B + (v.1 + 1) * W ∧
        2 * B + v.1 * W ≤ b.1 ∧ b.1 < 2 * B + (v.1 + 1) * W) ∨
     (∃ e : Fin m, (a.1 = e.1 ∨ a.1 = B + e.1) ∧
        ((2 * B + (E e).1.1 * W ≤ b.1 ∧ b.1 < 2 * B + ((E e).1.1 + 1) * W) ∨
         (2 * B + (E e).2.1 * W ≤ b.1 ∧ b.1 < 2 * B + ((E e).2.1 + 1) * W))) ∨
     (∃ e : Fin m, (b.1 = e.1 ∨ b.1 = B + e.1) ∧
        ((2 * B + (E e).1.1 * W ≤ a.1 ∧ a.1 < 2 * B + ((E e).1.1 + 1) * W) ∨
         (2 * B + (E e).2.1 * W ≤ a.1 ∧ a.1 < 2 * B + ((E e).2.1 + 1) * W))))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨v, h1, h2, h3, h4⟩ | h4 | h5
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h3, h4, h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨v, h3, h4, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `cwHatGraph`. -/
theorem cwHatGraph_adj_iff {n m W B : ℕ} (hB : m ≤ B) (E : Fin m → Fin n × Fin n)
    (a b : Fin (2 * B + n * W)) :
    (cwHatGraph hB E).Adj a b ↔
      a ≠ b ∧
      ((a.1 < B ∧ b.1 < B) ∨
       (B ≤ a.1 ∧ a.1 < 2 * B ∧ B ≤ b.1 ∧ b.1 < 2 * B) ∨
       (∃ v : Fin n, 2 * B + v.1 * W ≤ a.1 ∧ a.1 < 2 * B + (v.1 + 1) * W ∧
          2 * B + v.1 * W ≤ b.1 ∧ b.1 < 2 * B + (v.1 + 1) * W) ∨
       (∃ e : Fin m, (a.1 = e.1 ∨ a.1 = B + e.1) ∧
          ((2 * B + (E e).1.1 * W ≤ b.1 ∧ b.1 < 2 * B + ((E e).1.1 + 1) * W) ∨
           (2 * B + (E e).2.1 * W ≤ b.1 ∧ b.1 < 2 * B + ((E e).2.1 + 1) * W))) ∨
       (∃ e : Fin m, (b.1 = e.1 ∨ b.1 = B + e.1) ∧
          ((2 * B + (E e).1.1 * W ≤ a.1 ∧ a.1 < 2 * B + ((E e).1.1 + 1) * W) ∨
           (2 * B + (E e).2.1 * W ≤ a.1 ∧ a.1 < 2 * B + ((E e).2.1 + 1) * W)))) :=
  Iff.rfl

private theorem cutwidthAt_eq_edge_filter_card {n m : ℕ} (G : SimpleGraph (Fin n))
    (E : Fin m → Fin n × Fin n)
    (hE_lt : ∀ e : Fin m, (E e).1 < (E e).2)
    (hE_inj : Function.Injective E)
    (hE_adj : ∀ u v : Fin n, u < v → (G.Adj u v ↔ ∃ e : Fin m, E e = (u, v)))
    (f : VertexOrdering (Fin n)) (v : Fin n) :
    cutwidthAt G f v =
      (Finset.univ.filter fun e : Fin m ↦
        (f (E e).1 ≤ f v ∧ f v < f (E e).2) ∨ (f (E e).2 ≤ f v ∧ f v < f (E e).1)).card := by
  classical
  rw [cutwidthAt_eq_card]
  refine Finset.card_bij
    (fun p hp ↦
      if hlt : p.1 < p.2 then
        Classical.choose ((hE_adj p.1 p.2 hlt).mp (Finset.mem_filter.mp hp).2.2.2)
      else
        Classical.choose ((hE_adj p.2 p.1 (lt_of_le_of_ne (not_lt.mp hlt)
          (G.ne_of_adj (Finset.mem_filter.mp hp).2.2.2).symm)).mp
            (Finset.mem_filter.mp hp).2.2.2.symm)) ?_ ?_ ?_
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : p.1 < p.2
    · simp only [hlt, ↓reduceDIte]
      have hspec := Classical.choose_spec ((hE_adj p.1 p.2 hlt).mp hp'.2.2)
      rw [hspec]; exact Or.inl ⟨hp'.1, hp'.2.1⟩
    · simp only [hlt, ↓reduceDIte]
      have hgt : p.2 < p.1 := lt_of_le_of_ne (not_lt.mp hlt) (G.ne_of_adj hp'.2.2).symm
      have hspec := Classical.choose_spec ((hE_adj p.2 p.1 hgt).mp hp'.2.2.symm)
      rw [hspec]; exact Or.inr ⟨hp'.1, hp'.2.1⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' := (Finset.mem_filter.mp hp₁).2
    have hp₂' := (Finset.mem_filter.mp hp₂).2
    split_ifs at heq with h1 h2 h2
    · have hs1 := Classical.choose_spec ((hE_adj p₁.1 p₁.2 h1).mp hp₁'.2.2)
      have hs2 := Classical.choose_spec ((hE_adj p₂.1 p₂.2 h2).mp hp₂'.2.2)
      rw [heq] at hs1; exact hs1.symm.trans hs2
    · have hs1 := Classical.choose_spec ((hE_adj p₁.1 p₁.2 h1).mp hp₁'.2.2)
      have hgt2 : p₂.2 < p₂.1 := lt_of_le_of_ne (not_lt.mp h2) (G.ne_of_adj hp₂'.2.2).symm
      have hs2 := Classical.choose_spec ((hE_adj p₂.2 p₂.1 hgt2).mp hp₂'.2.2.symm)
      rw [heq] at hs1
      have hpair : (p₁.1, p₁.2) = (p₂.2, p₂.1) := hs1.symm.trans hs2
      rw [Prod.mk.injEq] at hpair
      have h1a := hp₁'.1
      have h2b := hp₂'.2.1
      rw [hpair.1] at h1a
      exact absurd h1a (not_le_of_gt h2b)
    · have hgt1 : p₁.2 < p₁.1 := lt_of_le_of_ne (not_lt.mp h1) (G.ne_of_adj hp₁'.2.2).symm
      have hs1 := Classical.choose_spec ((hE_adj p₁.2 p₁.1 hgt1).mp hp₁'.2.2.symm)
      have hs2 := Classical.choose_spec ((hE_adj p₂.1 p₂.2 h2).mp hp₂'.2.2)
      rw [heq] at hs1
      have hpair : (p₁.2, p₁.1) = (p₂.1, p₂.2) := hs1.symm.trans hs2
      rw [Prod.mk.injEq] at hpair
      have h2a := hp₂'.1
      have h1b := hp₁'.2.1
      rw [← hpair.1] at h2a
      exact absurd h2a (not_le_of_gt h1b)
    · have hgt1 : p₁.2 < p₁.1 := lt_of_le_of_ne (not_lt.mp h1) (G.ne_of_adj hp₁'.2.2).symm
      have hgt2 : p₂.2 < p₂.1 := lt_of_le_of_ne (not_lt.mp h2) (G.ne_of_adj hp₂'.2.2).symm
      have hs1 := Classical.choose_spec ((hE_adj p₁.2 p₁.1 hgt1).mp hp₁'.2.2.symm)
      have hs2 := Classical.choose_spec ((hE_adj p₂.2 p₂.1 hgt2).mp hp₂'.2.2.symm)
      rw [heq] at hs1
      have hpair := hs1.symm.trans hs2
      rw [Prod.mk.injEq] at hpair
      exact Prod.ext hpair.2 hpair.1
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    have hadj : G.Adj (E e).1 (E e).2 := (hE_adj _ _ (hE_lt e)).mpr ⟨e, rfl⟩
    rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨((E e).1, (E e).2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hadj⟩, ?_⟩
      simp only [hE_lt e, ↓reduceDIte]
      exact hE_inj (Classical.choose_spec ((hE_adj _ _ (hE_lt e)).mp hadj))
    · refine ⟨((E e).2, (E e).1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hadj.symm⟩, ?_⟩
      have hnot : ¬ (E e).2 < (E e).1 := not_lt_of_gt (hE_lt e)
      simp only [hnot, ↓reduceDIte]
      exact hE_inj (Classical.choose_spec ((hE_adj _ _ (hE_lt e)).mp hadj))

private theorem card_fin_range_lt {N B : ℕ} (hB : B ≤ N) :
    (Finset.univ.filter fun a : Fin N ↦ a.1 < B).card = B := by
  have hbij : (Finset.univ.filter fun a : Fin N ↦ a.1 < B).card = (Finset.range B).card := by
    refine Finset.card_bij (fun a _ ↦ a.1) ?_ ?_ ?_
    · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    · intro _ _ _ _ heq; exact Fin.ext heq
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩
  rw [hbij, Finset.card_range]

private theorem card_fin_range_Ico {N base len : ℕ} (hle : base + len ≤ N) :
    (Finset.univ.filter fun a : Fin N ↦ base ≤ a.1 ∧ a.1 < base + len).card = len := by
  have hbij : (Finset.univ.filter fun a : Fin N ↦ base ≤ a.1 ∧ a.1 < base + len).card =
      (Finset.range len).card := by
    refine Finset.card_bij (fun a _ ↦ a.1 - base) ?_ ?_ ?_
    · intro a ha; have h := (Finset.mem_filter.mp ha).2; exact Finset.mem_range.mpr (by omega)
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := (Finset.mem_filter.mp ha₁).2; have h2 := (Finset.mem_filter.mp ha₂).2
      exact Fin.ext (by omega)
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      exact ⟨⟨base + r, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
        by dsimp only; omega⟩
  rw [hbij, Finset.card_range]

private theorem cwHatGraph_hasPathwidthLe_forward {n m k : ℕ} (G : SimpleGraph (Fin n))
    (E : Fin m → Fin n × Fin n) (hkm : k < m)
    (hE_lt : ∀ e : Fin m, (E e).1 < (E e).2)
    (hE_inj : Function.Injective E)
    (hE_adj : ∀ u v : Fin n, u < v → (G.Adj u v ↔ ∃ e : Fin m, E e = (u, v))) :
    let W := 2 * m + 1
    let B := W + m + k
    (cwHatGraph (W := W) (B := B) (by omega) E).HasPathwidthLe (B - 1) → cutwidth G ≤ k := by
  classical
  intro W B
  let H := cwHatGraph (W := W) (B := B) (by omega) E
  let N := 2 * B + n * W
  have hB_pos : 1 ≤ B := by omega
  have hW_pos : 1 ≤ W := by omega
  have hB_lt_2W : B < 2 * W := by omega
  rintro ⟨ℓ, X₀, hPD₀, hbags₀⟩
  have hℓ_pos : 1 ≤ ℓ := hPD₀.one_le
  let Lset : Finset (Fin N) := Finset.univ.filter fun a ↦ a.1 < B
  let Rset : Finset (Fin N) := Finset.univ.filter fun a ↦ B ≤ a.1 ∧ a.1 < 2 * B
  let Cset : Fin n → Finset (Fin N) := fun v ↦
    Finset.univ.filter fun a ↦ 2 * B + v.1 * W ≤ a.1 ∧ a.1 < 2 * B + (v.1 + 1) * W
  have hL_card : Lset.card = B := card_fin_range_lt (by omega)
  have hR_card : Rset.card = B := by
    have h := card_fin_range_Ico (N := N) (base := B) (len := B) (by omega)
    simpa [Rset, two_mul] using h
  have hC_card : ∀ v : Fin n, (Cset v).card = W := fun v ↦ by
    have hv1 : (v.1 + 1) * W ≤ n * W := Nat.mul_le_mul_right W v.isLt
    have h1 : (v.1 + 1) * W = v.1 * W + W := by ring
    have h := card_fin_range_Ico (N := N) (base := 2 * B + v.1 * W) (len := W) (by omega)
    simpa [Cset, h1, Nat.add_assoc] using h
  have hL_clique : ∀ u ∈ Lset, ∀ v ∈ Lset, u ≠ v → H.Adj u v := fun u hu v hv hne ↦
    ⟨hne, Or.inl ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩⟩
  have hR_clique : ∀ u ∈ Rset, ∀ v ∈ Rset, u ≠ v → H.Adj u v := fun u hu v hv hne ↦
    ⟨hne, Or.inr (Or.inl ⟨(Finset.mem_filter.mp hu).2.1, (Finset.mem_filter.mp hu).2.2,
      (Finset.mem_filter.mp hv).2.1, (Finset.mem_filter.mp hv).2.2⟩)⟩
  have hC_clique : ∀ w : Fin n, ∀ u ∈ Cset w, ∀ v ∈ Cset w, u ≠ v → H.Adj u v :=
    fun w u hu v hv hne ↦ ⟨hne, Or.inr (Or.inr (Or.inl ⟨w, (Finset.mem_filter.mp hu).2.1,
      (Finset.mem_filter.mp hu).2.2, (Finset.mem_filter.mp hv).2.1,
      (Finset.mem_filter.mp hv).2.2⟩))⟩
  obtain ⟨a₀, ha₀⟩ := exists_bag_containing_clique hPD₀
    (Finset.card_pos.mp (by omega)) hL_clique
  obtain ⟨b₀, hb₀⟩ := exists_bag_containing_clique hPD₀
    (Finset.card_pos.mp (by omega)) hR_clique
  have ha₀_eq : X₀ a₀ = (Lset : Set (Fin N)) :=
    (Set.eq_of_subset_of_ncard_le ha₀
      (by rw [Set.ncard_coe_finset, hL_card]; have := (hbags₀ a₀).2; omega)
      (hbags₀ a₀).1).symm
  have hb₀_eq : X₀ b₀ = (Rset : Set (Fin N)) :=
    (Set.eq_of_subset_of_ncard_le hb₀
      (by rw [Set.ncard_coe_finset, hR_card]; have := (hbags₀ b₀).2; omega)
      (hbags₀ b₀).1).symm
  have hab₀ : a₀ ≠ b₀ := by
    intro heq
    have h0 : (⟨0, by omega⟩ : Fin N) ∈ X₀ a₀ :=
      ha₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    rw [heq, hb₀_eq] at h0
    have h0' := (Finset.mem_filter.mp h0).2; dsimp only at h0'; omega
  have horient : ∃ (X : Fin ℓ → Set (Fin N)) (a b : Fin ℓ),
      H.IsPathDecompositionOfWidthLe X (B - 1) ∧ X a = (Lset : Set (Fin N)) ∧
      X b = (Rset : Set (Fin N)) ∧ a < b := by
    rcases lt_or_gt_of_ne hab₀ with hlt | hgt
    · exact ⟨X₀, a₀, b₀, ⟨hPD₀, hbags₀⟩, ha₀_eq, hb₀_eq, hlt⟩
    · let rev : Fin ℓ → Fin ℓ := fun i ↦ ⟨ℓ - 1 - i.1, by omega⟩
      have hrev_inv : ∀ i, rev (rev i) = i := fun i ↦ Fin.ext (by dsimp [rev]; omega)
      let Xr : Fin ℓ → Set (Fin N) := fun i ↦ X₀ (rev i)
      refine ⟨Xr, rev a₀, rev b₀, ⟨⟨hℓ_pos, ?_, ?_, ?_⟩, fun i ↦ hbags₀ (rev i)⟩,
        by simp [Xr, hrev_inv, ha₀_eq], by simp [Xr, hrev_inv, hb₀_eq],
        Fin.lt_def.mpr (by dsimp [rev]; have := Fin.lt_def.mp hgt; omega)⟩
      · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Xr]
        obtain ⟨i, hi⟩ := hPD₀.exists_mem_of_vertex z
        exact ⟨rev i, by rwa [hrev_inv]⟩
      · intro u v hadj
        obtain ⟨i, hu, hv⟩ := hPD₀.exists_bag_of_adj hadj
        exact ⟨rev i, by simpa [Xr, hrev_inv] using hu, by simpa [Xr, hrev_inv] using hv⟩
      · intro i j l hij hjl
        have h1 : rev l ≤ rev j :=
          Fin.le_def.mpr (by dsimp [rev]; have := Fin.le_def.mp hjl; omega)
        have h2 : rev j ≤ rev i :=
          Fin.le_def.mpr (by dsimp [rev]; have := Fin.le_def.mp hij; omega)
        intro z ⟨hz1, hz2⟩
        exact hPD₀.inter_subset_of_le h1 h2 ⟨hz2, hz1⟩
  obtain ⟨X, a, b, ⟨hPD, hbags⟩, hXa, hXb, hab⟩ := horient
  let Iv : Fin n → Finset (Fin ℓ) := fun v ↦
    Finset.univ.filter fun t : Fin ℓ ↦ (Cset v : Set (Fin N)) ⊆ X t
  have hIv_ne : ∀ v : Fin n, (Iv v).Nonempty := fun v ↦ by
    obtain ⟨t, ht⟩ := exists_bag_containing_clique hPD
      (Finset.card_pos.mp (by rw [hC_card v]; omega)) (hC_clique v)
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let lv : Fin n → Fin ℓ := fun v ↦ (Iv v).min' (hIv_ne v)
  let rv : Fin n → Fin ℓ := fun v ↦ (Iv v).max' (hIv_ne v)
  have hlv_mem : ∀ v, (Cset v : Set (Fin N)) ⊆ X (lv v) := fun v ↦
    (Finset.mem_filter.mp (Finset.min'_mem (Iv v) (hIv_ne v))).2
  have hrv_mem : ∀ v, (Cset v : Set (Fin N)) ⊆ X (rv v) := fun v ↦
    (Finset.mem_filter.mp (Finset.max'_mem (Iv v) (hIv_ne v))).2
  have hIv_le : ∀ {v t}, (Cset v : Set (Fin N)) ⊆ X t → lv v ≤ t ∧ t ≤ rv v := fun {v t} ht ↦
    ⟨Finset.min'_le (Iv v) t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩),
     Finset.le_max' (Iv v) t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)⟩
  have hIv_convex : ∀ {v t}, lv v ≤ t → t ≤ rv v → (Cset v : Set (Fin N)) ⊆ X t :=
    fun h1 h2 z hz ↦ hPD.inter_subset_of_le h1 h2 ⟨hlv_mem _ hz, hrv_mem _ hz⟩
  have hIv_disj : ∀ {u v : Fin n}, u ≠ v → ∀ t, ¬ ((Cset u : Set (Fin N)) ⊆ X t ∧
      (Cset v : Set (Fin N)) ⊆ X t) := by
    intro u v huv t ⟨hu, hv⟩
    have hdisj : Disjoint (Cset u) (Cset v) := by
      rw [Finset.disjoint_left]; intro z hzu hzv
      have h1 := (Finset.mem_filter.mp hzu).2; have h2 := (Finset.mem_filter.mp hzv).2
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have : (u.1 + 1) * W ≤ v.1 * W := Nat.mul_le_mul_right W hlt; omega
      · have : (v.1 + 1) * W ≤ u.1 * W := Nat.mul_le_mul_right W hgt; omega
    have hsub : ((Cset u ∪ Cset v : Finset (Fin N)) : Set (Fin N)) ⊆ X t := by
      rw [Finset.coe_union]; exact Set.union_subset hu hv
    have hcard := Set.ncard_le_ncard hsub (hbags t).1
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hC_card u, hC_card v] at hcard
    have := (hbags t).2; omega
  have hIv_sep : ∀ {u v : Fin n}, lv u < lv v → rv u < lv v := by
    intro u v hlt
    have huv : u ≠ v := fun h ↦ lt_irrefl _ (h ▸ hlt)
    by_contra hge
    exact hIv_disj huv (lv v) ⟨hIv_convex hlt.le (not_lt.mp hge), hlv_mem v⟩
  have hlv_inj : Function.Injective lv := by
    intro u v heq
    by_contra huv
    exact hIv_disj huv (lv u) ⟨hlv_mem u, heq ▸ hlv_mem v⟩
  have hedge_meet : ∀ (e : Fin m) (u : Fin n), (u = (E e).1 ∨ u = (E e).2) →
      (∃ t₁ : Fin ℓ, lv u ≤ t₁ ∧ t₁ ≤ rv u ∧ (⟨e.1, by omega⟩ : Fin N) ∈ X t₁) ∧
      (∃ t₂ : Fin ℓ, lv u ≤ t₂ ∧ t₂ ≤ rv u ∧ (⟨B + e.1, by omega⟩ : Fin N) ∈ X t₂) ∧
      a < lv u ∧ rv u < b := by
    intro e u hu
    let eL : Fin N := ⟨e.1, by omega⟩
    let eR : Fin N := ⟨B + e.1, by omega⟩
    have heL_adj : ∀ z ∈ Cset u, H.Adj eL z := fun z hz ↦ by
      have hz' := (Finset.mem_filter.mp hz).2
      refine ⟨fun heq ↦ by have hval := congrArg Fin.val heq; dsimp [eL] at hval; omega,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨e, Or.inl rfl, ?_⟩)))⟩
      rcases hu with rfl | rfl
      · exact Or.inl hz'
      · exact Or.inr hz'
    have heR_adj : ∀ z ∈ Cset u, H.Adj eR z := fun z hz ↦ by
      have hz' := (Finset.mem_filter.mp hz).2
      refine ⟨fun heq ↦ by have hval := congrArg Fin.val heq; dsimp [eR] at hval; omega,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨e, Or.inr rfl, ?_⟩)))⟩
      rcases hu with rfl | rfl
      · exact Or.inl hz'
      · exact Or.inr hz'
    obtain ⟨t₁, ht₁⟩ := exists_bag_containing_clique hPD
      (Finset.insert_nonempty eL (Cset u)) fun x hx y hy hne ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact absurd rfl hne
        · exact heL_adj y hy'
        · exact (heL_adj x hx').symm
        · exact hC_clique u x hx' y hy' hne
    obtain ⟨t₂, ht₂⟩ := exists_bag_containing_clique hPD
      (Finset.insert_nonempty eR (Cset u)) fun x hx y hy hne ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact absurd rfl hne
        · exact heR_adj y hy'
        · exact (heR_adj x hx').symm
        · exact hC_clique u x hx' y hy' hne
    have ht₁_C : (Cset u : Set (Fin N)) ⊆ X t₁ := fun z hz ↦ ht₁ (Finset.mem_insert_of_mem hz)
    have ht₂_C : (Cset u : Set (Fin N)) ⊆ X t₂ := fun z hz ↦ ht₂ (Finset.mem_insert_of_mem hz)
    have ht₁_eL : eL ∈ X t₁ := ht₁ (Finset.mem_insert_self _ _)
    have ht₂_eR : eR ∈ X t₂ := ht₂ (Finset.mem_insert_self _ _)
    have h1 := hIv_le ht₁_C
    have h2 := hIv_le ht₂_C
    have ha_lt_t₂ : a < t₂ := by
      by_contra hle
      have hmem_a : eR ∈ X a := hPD.inter_subset_of_le (not_lt.mp hle) hab.le
        ⟨ht₂_eR, hXb.symm ▸ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp [eR]; omega, by dsimp [eR]; omega⟩)⟩
      rw [hXa] at hmem_a
      have := (Finset.mem_filter.mp hmem_a).2; dsimp [eR] at this; omega
    have ht₁_lt_b : t₁ < b := by
      by_contra hle
      have hmem_b : eL ∈ X b := hPD.inter_subset_of_le hab.le (not_lt.mp hle)
        ⟨hXa.symm ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [eL]; omega⟩), ht₁_eL⟩
      rw [hXb] at hmem_b
      have := (Finset.mem_filter.mp hmem_b).2; dsimp [eL] at this; omega
    have ha_lt_lv : a < lv u := by
      by_contra hle
      have hCa : (Cset u : Set (Fin N)) ⊆ X a :=
        hIv_convex (not_lt.mp hle) (ha_lt_t₂.le.trans h2.2)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hC_card u]; omega : 0 < (Cset u).card)
      have hza : z ∈ X a := hCa hz
      rw [hXa] at hza
      have := (Finset.mem_filter.mp hz).2; have := (Finset.mem_filter.mp hza).2; omega
    have hrv_lt_b : rv u < b := by
      by_contra hle
      have hCb : (Cset u : Set (Fin N)) ⊆ X b :=
        hIv_convex (h1.1.trans ht₁_lt_b.le) (not_lt.mp hle)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hC_card u]; omega : 0 < (Cset u).card)
      have hzb : z ∈ X b := hCb hz
      rw [hXb] at hzb
      have := (Finset.mem_filter.mp hz).2; have := (Finset.mem_filter.mp hzb).2; omega
    exact ⟨⟨t₁, h1.1, h1.2, ht₁_eL⟩, ⟨t₂, h2.1, h2.2, ht₂_eR⟩, ha_lt_lv, hrv_lt_b⟩
  obtain ⟨f, hf_mono⟩ := exists_vertexOrdering_monotone (fun u : Fin n ↦ (lv u).1)
  have hf_lt_iff : ∀ u v : Fin n, f u < f v ↔ lv u < lv v := by
    intro u v
    constructor
    · intro hlt
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
      · exact not_lt_of_gt hlt (hf_mono v u (Fin.lt_def.mp hgt))
      · exact lt_irrefl _ ((hlv_inj heq) ▸ hlt)
    · exact fun hlt ↦ hf_mono u v (Fin.lt_def.mp hlt)
  refine (cutwidth_le_cutwidthOfOrdering G f).trans ?_
  rw [cutwidthOfOrdering_le_iff]
  intro v
  rw [cutwidthAt_eq_edge_filter_card G E hE_lt hE_inj hE_adj f v]
  let Ccut : Finset (Fin m) := Finset.univ.filter fun e : Fin m ↦
    (f (E e).1 ≤ f v ∧ f v < f (E e).2) ∨ (f (E e).2 ≤ f v ∧ f v < f (E e).1)
  change Ccut.card ≤ k
  by_cases hCempty : Ccut = ∅
  · simp [hCempty]
  · let Sleft : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦
      f u ≤ f v ∧ ∃ e : Fin m, u = (E e).1 ∨ u = (E e).2
    have hSleft_ne : Sleft.Nonempty := by
      obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hCempty
      rcases (Finset.mem_filter.mp he₀).2 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨(E e₀).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, e₀, Or.inl rfl⟩⟩
      · exact ⟨(E e₀).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, e₀, Or.inr rfl⟩⟩
    obtain ⟨uStar, huStar_mem, huStar_max⟩ := Finset.exists_max_image Sleft f hSleft_ne
    obtain ⟨huStar_le, eStar, heStar⟩ := (Finset.mem_filter.mp huStar_mem).2
    have ⟨_, _, ha_uStar, hrv_uStar_lt_b⟩ := hedge_meet eStar uStar heStar
    let t := rv uStar
    have hat : a < t := ha_uStar.trans_le (hIv_le (hlv_mem uStar)).2
    have htb : t < b := hrv_uStar_lt_b
    have heR_in : ∀ e : Fin m, (f (E e).1 ≤ f v ∨ f (E e).2 ≤ f v) →
        (⟨B + e.1, by omega⟩ : Fin N) ∈ X t := by
      intro e hx
      have hex : ∃ x : Fin n, (x = (E e).1 ∨ x = (E e).2) ∧ f x ≤ f v := by
        rcases hx with h | h
        · exact ⟨(E e).1, Or.inl rfl, h⟩
        · exact ⟨(E e).2, Or.inr rfl, h⟩
      obtain ⟨x, hxe, hxv⟩ := hex
      obtain ⟨_, ⟨t₂, _, ht₂_le, ht₂_eR⟩, _, _⟩ := hedge_meet e x hxe
      have hx_le_uStar : f x ≤ f uStar :=
        huStar_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, e, hxe⟩)
      have hrx_le_t : rv x ≤ t := by
        rcases lt_or_eq_of_le hx_le_uStar with hlt | heq
        · exact (hIv_sep ((hf_lt_iff x uStar).mp hlt)).le.trans (hIv_le (hlv_mem uStar)).2
        · rw [f.injective heq]
      exact hPD.inter_subset_of_le (ht₂_le.trans hrx_le_t) htb.le
        ⟨ht₂_eR, hXb.symm ▸ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)⟩
    have heL_in : ∀ e : Fin m, (f v < f (E e).1 ∨ f v < f (E e).2) →
        (⟨e.1, by omega⟩ : Fin N) ∈ X t := by
      intro e hx
      have hex : ∃ x : Fin n, (x = (E e).1 ∨ x = (E e).2) ∧ f v < f x := by
        rcases hx with h | h
        · exact ⟨(E e).1, Or.inl rfl, h⟩
        · exact ⟨(E e).2, Or.inr rfl, h⟩
      obtain ⟨x, hxe, hvx⟩ := hex
      obtain ⟨⟨t₁, ht₁_ge, _, ht₁_eL⟩, _, _, _⟩ := hedge_meet e x hxe
      have huStar_lt_x : f uStar < f x := lt_of_le_of_lt huStar_le hvx
      have ht_le_t₁ : t ≤ t₁ := (hIv_sep ((hf_lt_iff uStar x).mp huStar_lt_x)).le.trans ht₁_ge
      exact hPD.inter_subset_of_le hat.le ht_le_t₁
        ⟨hXa.symm ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩), ht₁_eL⟩
    let EL : Finset (Fin N) :=
      (Finset.univ.filter fun e : Fin m ↦ f v < f (E e).1 ∨ f v < f (E e).2).image
        fun e ↦ ⟨e.1, by omega⟩
    let ER : Finset (Fin N) :=
      (Finset.univ.filter fun e : Fin m ↦ f (E e).1 ≤ f v ∨ f (E e).2 ≤ f v).image
        fun e ↦ ⟨B + e.1, by omega⟩
    have hsub_Xt : ((Cset uStar ∪ (EL ∪ ER) : Finset (Fin N)) : Set (Fin N)) ⊆ X t := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union] at hz
      rcases hz with hC | hL | hR
      · exact hrv_mem uStar hC
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hL
        exact heL_in e (Finset.mem_filter.mp he).2
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hR
        exact heR_in e (Finset.mem_filter.mp he).2
    have hdisj_LR : Disjoint EL ER := by
      rw [Finset.disjoint_left]; intro z hzL hzR
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp hzL
      obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp hzR
      have hval := congrArg Fin.val heq; dsimp only at hval; omega
    have hdisj_C : Disjoint (Cset uStar) (EL ∪ ER) := by
      rw [Finset.disjoint_left]; intro z hzC hzLR
      have h1 := (Finset.mem_filter.mp hzC).2
      rcases Finset.mem_union.mp hzLR with hzL | hzR
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hzL; dsimp only at h1; omega
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hzR; dsimp only at h1; omega
    have hEL_card : EL.card =
        (Finset.univ.filter fun e : Fin m ↦ f v < f (E e).1 ∨ f v < f (E e).2).card :=
      Finset.card_image_of_injective _ fun e₁ e₂ h ↦
        Fin.ext (congrArg (fun x : Fin N ↦ x.val) h)
    have hER_card : ER.card =
        (Finset.univ.filter fun e : Fin m ↦ f (E e).1 ≤ f v ∨ f (E e).2 ≤ f v).card :=
      Finset.card_image_of_injective _ fun e₁ e₂ h ↦
        Fin.ext (by have hval := congrArg (fun x : Fin N ↦ x.val) h; dsimp only at hval; omega)
    have hsum_LR : EL.card + ER.card = m + Ccut.card := by
      rw [hEL_card, hER_card]
      let A := Finset.univ.filter fun e : Fin m ↦ f v < f (E e).1 ∨ f v < f (E e).2
      let D := Finset.univ.filter fun e : Fin m ↦ f (E e).1 ≤ f v ∨ f (E e).2 ≤ f v
      have hunion : A ∪ D = Finset.univ := by
        ext e; simp only [A, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        rcases le_or_gt (f (E e).1) (f v) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inl h)
      have hinter : A ∩ D = Ccut := by
        ext e; simp only [A, D, Ccut, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩
          · exact absurd h2 (not_le_of_gt h1)
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
          · exact absurd h2 (not_le_of_gt h1)
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨Or.inr h2, Or.inl h1⟩
          · exact ⟨Or.inl h2, Or.inr h1⟩
      have h := Finset.card_union_add_card_inter A D
      rw [hunion, hinter, Finset.card_univ, Fintype.card_fin] at h
      change A.card + D.card = m + Ccut.card
      omega
    have hcard_le := Set.ncard_le_ncard hsub_Xt (hbags t).1
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj_C,
      Finset.card_union_of_disjoint hdisj_LR, hC_card uStar, hsum_LR] at hcard_le
    have := (hbags t).2; omega

private theorem cwHatGraph_hasPathwidthLe_backward {n m k : ℕ} (G : SimpleGraph (Fin n))
    (E : Fin m → Fin n × Fin n) (hkm : k < m)
    (hE_lt : ∀ e : Fin m, (E e).1 < (E e).2)
    (hE_inj : Function.Injective E)
    (hE_adj : ∀ u v : Fin n, u < v → (G.Adj u v ↔ ∃ e : Fin m, E e = (u, v))) :
    let W := 2 * m + 1
    let B := W + m + k
    cutwidth G ≤ k → (cwHatGraph (W := W) (B := B) (by omega) E).HasPathwidthLe (B - 1) := by
  classical
  intro W B hcw
  let H := cwHatGraph (W := W) (B := B) (by omega) E
  let N := 2 * B + n * W
  have hB_pos : 1 ≤ B := by omega
  have hW_pos : 1 ≤ W := by omega
  have hcard_n : Fintype.card (Fin n) = n := Fintype.card_fin n
  obtain ⟨f, hf⟩ := cutwidth_le_iff.mp hcw
  let bagOf : Fin (2 * n + 2) → Set (Fin N) := fun t ↦
    if t.1 = 0 then {z | z.1 < B}
    else if t.1 = 2 * n + 1 then {z | B ≤ z.1 ∧ z.1 < 2 * B}
    else
      let i := (t.1 - 1) / 2
      let isEven := (t.1 - 1) % 2 = 1
      {z | (∃ (hi : i < n), let v := f.symm ⟨i, by omega⟩;
              2 * B + v.1 * W ≤ z.1 ∧ z.1 < 2 * B + (v.1 + 1) * W) ∨
           (∃ e : Fin m, z.1 = e.1 ∧
              if isEven then (i < (f (E e).1).1 ∨ i < (f (E e).2).1)
              else (i ≤ (f (E e).1).1 ∨ i ≤ (f (E e).2).1)) ∨
           (∃ e : Fin m, z.1 = B + e.1 ∧
              if isEven then ((f (E e).1).1 ≤ i ∨ (f (E e).2).1 ≤ i)
              else ((f (E e).1).1 < i ∨ (f (E e).2).1 < i))}
  let lo : Fin N → ℕ := fun z ↦
    if z.1 < B then 0
    else if z.1 < 2 * B then
      if hR : z.1 - B < m then
        let e : Fin m := ⟨z.1 - B, hR⟩
        2 * min (f (E e).1).1 (f (E e).2).1 + 2
      else 2 * n + 1
    else
      let v := (z.1 - 2 * B) / W
      if hv : v < n then 2 * (f ⟨v, hv⟩).1 + 1 else 2 * n + 1
  let hi : Fin N → ℕ := fun z ↦
    if hL : z.1 < m then
      let e : Fin m := ⟨z.1, hL⟩
      2 * max (f (E e).1).1 (f (E e).2).1 + 1
    else if z.1 < B then 0
    else if z.1 < 2 * B then 2 * n + 1
    else
      let v := (z.1 - 2 * B) / W
      if hv : v < n then 2 * (f ⟨v, hv⟩).1 + 2 else 0
  have hmem_bag_iff : ∀ (z : Fin N) (t : Fin (2 * n + 2)),
      z ∈ bagOf t ↔ lo z ≤ t.1 ∧ t.1 ≤ hi z := by
    intro z t
    by_cases hL : z.1 < B
    · by_cases hem : z.1 < m
      · let e : Fin m := ⟨z.1, hem⟩
        have hlo : lo z = 0 := by simp [lo, hL]
        have hhi : hi z = 2 * max (f (E e).1).1 (f (E e).2).1 + 1 := by simp [hi, hem, e]
        rw [hlo, hhi]
        by_cases ht0 : t.1 = 0
        · simp only [bagOf, ht0, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨fun _ ↦ by omega, fun _ ↦ hL⟩
        · by_cases htn : t.1 = 2 * n + 1
          · simp only [bagOf, htn, show 2 * n + 1 ≠ 0 by omega, ↓reduceIte, Set.mem_ofPred_eq]
            have h1 := (f (E e).1).isLt; have h2 := (f (E e).2).isLt
            constructor <;> omega
          · simp only [bagOf, ht0, htn, ↓reduceIte, Set.mem_ofPred_eq]
            constructor
            · rintro (⟨hi', hv1, _⟩ | ⟨e', he', hc⟩ | ⟨e', he', _⟩)
              · omega
              · have heeq : e' = e := Fin.ext he'.symm
                subst heeq
                split_ifs at hc with hev <;> omega
              · omega
            · rintro ⟨_, hle⟩
              right; left; refine ⟨e, rfl, ?_⟩
              split_ifs with hev <;> omega
      · have hlo : lo z = 0 := by simp [lo, hL]
        have hhi : hi z = 0 := by simp [hi, hem, hL]
        rw [hlo, hhi]
        by_cases ht0 : t.1 = 0
        · simp only [bagOf, ht0, ↓reduceIte, Set.mem_ofPred_eq]
          exact ⟨fun _ ↦ by omega, fun _ ↦ hL⟩
        · by_cases htn : t.1 = 2 * n + 1
          · simp only [bagOf, htn, show 2 * n + 1 ≠ 0 by omega, ↓reduceIte, Set.mem_ofPred_eq]
            omega
          · simp only [bagOf, ht0, htn, ↓reduceIte, Set.mem_ofPred_eq]
            constructor
            · rintro (⟨_, _, _⟩ | ⟨e', he', _⟩ | ⟨e', he', _⟩) <;> omega
            · omega
    · by_cases hR : z.1 < 2 * B
      · by_cases hem : z.1 - B < m
        · let e : Fin m := ⟨z.1 - B, hem⟩
          have hlo : lo z = 2 * min (f (E e).1).1 (f (E e).2).1 + 2 := by
            simp [lo, hL, hR, hem, e]
          have hhi : hi z = 2 * n + 1 := by simp [hi, show ¬ z.1 < m by omega, hL, hR]
          rw [hlo, hhi]
          by_cases ht0 : t.1 = 0
          · simp only [bagOf, ht0, ↓reduceIte, Set.mem_ofPred_eq]; omega
          · by_cases htn : t.1 = 2 * n + 1
            · simp only [bagOf, htn, show 2 * n + 1 ≠ 0 by omega, ↓reduceIte, Set.mem_ofPred_eq]
              have h1 := (f (E e).1).isLt; have h2 := (f (E e).2).isLt
              constructor <;> omega
            · simp only [bagOf, ht0, htn, ↓reduceIte, Set.mem_ofPred_eq]
              constructor
              · rintro (⟨_, _, _⟩ | ⟨e', he', _⟩ | ⟨e', he', hc⟩)
                · omega
                · omega
                · have heeq : e' = e := Fin.ext (by dsimp [e]; omega)
                  subst heeq
                  split_ifs at hc with hev <;> omega
              · rintro ⟨hle, _⟩
                right; right; refine ⟨e, by dsimp [e]; omega, ?_⟩
                split_ifs with hev <;> omega
        · have hlo : lo z = 2 * n + 1 := by simp [lo, hL, hR, hem]
          have hhi : hi z = 2 * n + 1 := by simp [hi, show ¬ z.1 < m by omega, hL, hR]
          rw [hlo, hhi]
          by_cases ht0 : t.1 = 0
          · simp only [bagOf, ht0, ↓reduceIte, Set.mem_ofPred_eq]; omega
          · by_cases htn : t.1 = 2 * n + 1
            · simp only [bagOf, htn, show 2 * n + 1 ≠ 0 by omega, ↓reduceIte, Set.mem_ofPred_eq]
              omega
            · simp only [bagOf, ht0, htn, ↓reduceIte, Set.mem_ofPred_eq]
              constructor
              · rintro (⟨_, _, _⟩ | ⟨e', he', _⟩ | ⟨e', he', _⟩) <;> omega
              · omega
      · have hvlt : (z.1 - 2 * B) / W < n :=
          (Nat.div_lt_iff_lt_mul hW_pos).mpr (by have := z.isLt; omega)
        let v : Fin n := ⟨(z.1 - 2 * B) / W, hvlt⟩
        have hv_rng : 2 * B + v.1 * W ≤ z.1 ∧ z.1 < 2 * B + (v.1 + 1) * W := by
          have hdm := Nat.div_add_mod (z.1 - 2 * B) W
          have hmod := Nat.mod_lt (z.1 - 2 * B) hW_pos
          have hv_val : v.1 = (z.1 - 2 * B) / W := rfl
          rw [← hv_val] at hdm
          have h1 : (v.1 + 1) * W = v.1 * W + W := by ring
          have h2 : W * v.1 = v.1 * W := Nat.mul_comm W v.1
          omega
        have hlo : lo z = 2 * (f v).1 + 1 := by simp [lo, hL, hR, hvlt, v]
        have hhi : hi z = 2 * (f v).1 + 2 := by
          simp [hi, show ¬ z.1 < m by omega, hL, hR, hvlt, v]
        rw [hlo, hhi]
        by_cases ht0 : t.1 = 0
        · simp only [bagOf, ht0, ↓reduceIte, Set.mem_ofPred_eq]; omega
        · by_cases htn : t.1 = 2 * n + 1
          · simp only [bagOf, htn, show 2 * n + 1 ≠ 0 by omega, ↓reduceIte, Set.mem_ofPred_eq]
            have := (f v).isLt; omega
          · simp only [bagOf, ht0, htn, ↓reduceIte, Set.mem_ofPred_eq]
            constructor
            · rintro (⟨hi', h1, h2⟩ | ⟨e', he', _⟩ | ⟨e', he', _⟩)
              · have hv_eq : f.symm ⟨(t.1 - 1) / 2, by omega⟩ = v := by
                  by_contra hne
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have : ((f.symm ⟨(t.1 - 1) / 2, by omega⟩).1 + 1) * W ≤ v.1 * W :=
                      Nat.mul_le_mul_right W hlt
                    omega
                  · have : (v.1 + 1) * W ≤ (f.symm ⟨(t.1 - 1) / 2, by omega⟩).1 * W :=
                      Nat.mul_le_mul_right W hgt
                    omega
                have hfv : (f v).1 = (t.1 - 1) / 2 := by
                  rw [← hv_eq, Equiv.apply_symm_apply]
                omega
              · omega
              · omega
            · rintro ⟨h1, h2⟩
              left
              have hi' : (t.1 - 1) / 2 < n := by have := (f v).isLt; omega
              have hfv : (⟨(t.1 - 1) / 2, by omega⟩ : Fin (Fintype.card (Fin n))) = f v :=
                Fin.ext (by dsimp only; omega)
              refine ⟨hi', ?_⟩
              rw [hfv, Equiv.symm_apply_apply]
              exact hv_rng
  refine ⟨2 * n + 2, bagOf, ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hlo_le : lo z ≤ hi z ∧ hi z < 2 * n + 2 := by
      by_cases hL : z.1 < B
      · by_cases hem : z.1 < m
        · simp only [lo, hi, hL, hem, ↓reduceIte, ↓reduceDIte]
          have h1 := (f (E ⟨z.1, hem⟩).1).isLt; have h2 := (f (E ⟨z.1, hem⟩).2).isLt; omega
        · simp only [lo, hi, hL, hem, ↓reduceIte, ↓reduceDIte]; omega
      · by_cases hR : z.1 < 2 * B
        · by_cases hem : z.1 - B < m
          · simp only [lo, hi, hL, hR, hem, show ¬ z.1 < m by omega, ↓reduceIte, ↓reduceDIte]
            have h1 := (f (E ⟨z.1 - B, hem⟩).1).isLt
            have h2 := (f (E ⟨z.1 - B, hem⟩).2).isLt; omega
          · simp only [lo, hi, hL, hR, hem, show ¬ z.1 < m by omega, ↓reduceIte, ↓reduceDIte]
            omega
        · have hvlt : (z.1 - 2 * B) / W < n :=
            (Nat.div_lt_iff_lt_mul hW_pos).mpr (by have := z.isLt; omega)
          simp only [lo, hi, hL, hR, hvlt, show ¬ z.1 < m by omega, ↓reduceIte, ↓reduceDIte]
          have := (f ⟨(z.1 - 2 * B) / W, hvlt⟩).isLt; omega
    exact ⟨⟨lo z, by omega⟩, (hmem_bag_iff z _).mpr ⟨le_rfl, hlo_le.1⟩⟩
  · intro x y ⟨_, hadj⟩
    rcases hadj with ⟨hx, hy⟩ | ⟨hx1, hx2, hy1, hy2⟩ | ⟨v, hx1, hx2, hy1, hy2⟩ |
      ⟨e, he, hcv⟩ | ⟨e, he, hcv⟩
    · exact ⟨⟨0, by omega⟩, by simp only [bagOf, ↓reduceIte]; exact hx,
        by simp only [bagOf, ↓reduceIte]; exact hy⟩
    · refine ⟨⟨2 * n + 1, by omega⟩, ?_, ?_⟩
      · simp only [bagOf, show 2 * n + 1 ≠ 0 by omega, ↓reduceIte]
        exact ⟨hx1, hx2⟩
      · simp only [bagOf, show 2 * n + 1 ≠ 0 by omega, ↓reduceIte]
        exact ⟨hy1, hy2⟩
    · let t : Fin (2 * n + 2) := ⟨2 * (f v).1 + 1, by have := (f v).isLt; omega⟩
      have hdivx : (x.1 - 2 * B) / W = v.1 := by
        have h1 : (v.1 + 1) * W = v.1 * W + W := by ring
        have h2 : x.1 - 2 * B = W * v.1 + (x.1 - 2 * B - v.1 * W) := by
          have := Nat.mul_comm W v.1; omega
        rw [h2, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hdivy : (y.1 - 2 * B) / W = v.1 := by
        have h1 : (v.1 + 1) * W = v.1 * W + W := by ring
        have h2 : y.1 - 2 * B = W * v.1 + (y.1 - 2 * B - v.1 * W) := by
          have := Nat.mul_comm W v.1; omega
        rw [h2, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      refine ⟨t, (hmem_bag_iff x t).mpr ?_, (hmem_bag_iff y t).mpr ?_⟩
      · simp [lo, hi, t, show ¬ x.1 < m by omega, show ¬ x.1 < B by omega,
          show ¬ x.1 < 2 * B by omega, hdivx, v.isLt]
      · simp [lo, hi, t, show ¬ y.1 < m by omega, show ¬ y.1 < B by omega,
          show ¬ y.1 < 2 * B by omega, hdivy, v.isLt]
    · have hcv' : ∃ v : Fin n, (v = (E e).1 ∨ v = (E e).2) ∧
          2 * B + v.1 * W ≤ y.1 ∧ y.1 < 2 * B + (v.1 + 1) * W := by
        rcases hcv with h | h
        · exact ⟨(E e).1, Or.inl rfl, h⟩
        · exact ⟨(E e).2, Or.inr rfl, h⟩
      obtain ⟨v, hve, hy1, hy2⟩ := hcv'
      have hdivy : (y.1 - 2 * B) / W = v.1 := by
        have h1 : (v.1 + 1) * W = v.1 * W + W := by ring
        have h2 : y.1 - 2 * B = W * v.1 + (y.1 - 2 * B - v.1 * W) := by
          have := Nat.mul_comm W v.1; omega
        rw [h2, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rcases he with hxL | hxR
      · let t : Fin (2 * n + 2) := ⟨2 * (f v).1 + 1, by have := (f v).isLt; omega⟩
        refine ⟨t, (hmem_bag_iff x t).mpr ?_, (hmem_bag_iff y t).mpr ?_⟩
        · simp only [lo, hi, t, hxL, e.isLt, show e.1 < B by omega, ↓reduceIte, ↓reduceDIte,
            Fin.eta, Nat.zero_le, true_and]
          rcases hve with rfl | rfl <;> omega
        · simp [lo, hi, t, show ¬ y.1 < m by omega, show ¬ y.1 < B by omega,
            show ¬ y.1 < 2 * B by omega, hdivy, v.isLt]
      · let t : Fin (2 * n + 2) := ⟨2 * (f v).1 + 2, by have := (f v).isLt; omega⟩
        refine ⟨t, (hmem_bag_iff x t).mpr ?_, (hmem_bag_iff y t).mpr ?_⟩
        · have hsub : x.1 - B = e.1 := by omega
          simp only [lo, hi, t, show ¬ x.1 < m by omega, show ¬ x.1 < B by omega,
            show x.1 < 2 * B by omega, hsub, e.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
          have := (f v).isLt
          rcases hve with rfl | rfl <;> omega
        · simp [lo, hi, t, show ¬ y.1 < m by omega, show ¬ y.1 < B by omega,
            show ¬ y.1 < 2 * B by omega, hdivy, v.isLt]
    · have hcv' : ∃ v : Fin n, (v = (E e).1 ∨ v = (E e).2) ∧
          2 * B + v.1 * W ≤ x.1 ∧ x.1 < 2 * B + (v.1 + 1) * W := by
        rcases hcv with h | h
        · exact ⟨(E e).1, Or.inl rfl, h⟩
        · exact ⟨(E e).2, Or.inr rfl, h⟩
      obtain ⟨v, hve, hx1, hx2⟩ := hcv'
      have hdivx : (x.1 - 2 * B) / W = v.1 := by
        have h1 : (v.1 + 1) * W = v.1 * W + W := by ring
        have h2 : x.1 - 2 * B = W * v.1 + (x.1 - 2 * B - v.1 * W) := by
          have := Nat.mul_comm W v.1; omega
        rw [h2, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      rcases he with hyL | hyR
      · let t : Fin (2 * n + 2) := ⟨2 * (f v).1 + 1, by have := (f v).isLt; omega⟩
        refine ⟨t, (hmem_bag_iff x t).mpr ?_, (hmem_bag_iff y t).mpr ?_⟩
        · simp [lo, hi, t, show ¬ x.1 < m by omega, show ¬ x.1 < B by omega,
            show ¬ x.1 < 2 * B by omega, hdivx, v.isLt]
        · simp only [lo, hi, t, hyL, e.isLt, show e.1 < B by omega, ↓reduceIte, ↓reduceDIte,
            Fin.eta, Nat.zero_le, true_and]
          rcases hve with rfl | rfl <;> omega
      · let t : Fin (2 * n + 2) := ⟨2 * (f v).1 + 2, by have := (f v).isLt; omega⟩
        refine ⟨t, (hmem_bag_iff x t).mpr ?_, (hmem_bag_iff y t).mpr ?_⟩
        · simp [lo, hi, t, show ¬ x.1 < m by omega, show ¬ x.1 < B by omega,
            show ¬ x.1 < 2 * B by omega, hdivx, v.isLt]
        · have hsub : y.1 - B = e.1 := by omega
          simp only [lo, hi, t, show ¬ y.1 < m by omega, show ¬ y.1 < B by omega,
            show y.1 < 2 * B by omega, hsub, e.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
          have := (f v).isLt
          rcases hve with rfl | rfl <;> omega
  · intro t₁ t₂ t₃ h12 h23 z ⟨hz1, hz3⟩
    rw [hmem_bag_iff] at hz1 hz3 ⊢
    exact ⟨hz1.1.trans (Fin.le_def.mp h12), (Fin.le_def.mp h23).trans hz3.2⟩
  · intro t
    refine ⟨Set.toFinite _, ?_⟩
    rw [show B - 1 + 1 = B by omega]
    by_cases ht0 : t.1 = 0
    · have hEq : bagOf t = ((Finset.univ.filter fun z : Fin N ↦ z.1 < B) : Set (Fin N)) := by
        ext z; simp only [bagOf, ht0, ↓reduceIte, Set.mem_ofPred_eq, Finset.mem_coe,
          Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hEq, Set.ncard_coe_finset, card_fin_range_lt (by omega)]
    · by_cases htn : t.1 = 2 * n + 1
      · have hEq : bagOf t =
            ((Finset.univ.filter fun z : Fin N ↦ B ≤ z.1 ∧ z.1 < 2 * B) : Set (Fin N)) := by
          ext z; simp only [bagOf, htn, show 2 * n + 1 ≠ 0 by omega, ↓reduceIte, Set.mem_ofPred_eq,
            Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hEq, Set.ncard_coe_finset]
        have h := card_fin_range_Ico (N := N) (base := B) (len := B) (by omega)
        have h' : (Finset.univ.filter fun z : Fin N ↦ B ≤ z.1 ∧ z.1 < 2 * B).card = B := by
          simpa [two_mul] using h
        exact h'.le
      · let i := (t.1 - 1) / 2
        have hi_lt : i < n := by omega
        let v : Fin n := f.symm ⟨i, by omega⟩
        let Cv : Finset (Fin N) :=
          Finset.univ.filter fun z ↦ 2 * B + v.1 * W ≤ z.1 ∧ z.1 < 2 * B + (v.1 + 1) * W
        have hCv_card : Cv.card = W := by
          have hv1 : (v.1 + 1) * W ≤ n * W := Nat.mul_le_mul_right W v.isLt
          have h1 : (v.1 + 1) * W = v.1 * W + W := by ring
          have h := card_fin_range_Ico (N := N) (base := 2 * B + v.1 * W) (len := W) (by omega)
          simpa [Cv, h1, Nat.add_assoc] using h
        let AL : Finset (Fin m) := Finset.univ.filter fun e : Fin m ↦
          if (t.1 - 1) % 2 = 1 then i < (f (E e).1).1 ∨ i < (f (E e).2).1
          else i ≤ (f (E e).1).1 ∨ i ≤ (f (E e).2).1
        let AR : Finset (Fin m) := Finset.univ.filter fun e : Fin m ↦
          if (t.1 - 1) % 2 = 1 then (f (E e).1).1 ≤ i ∨ (f (E e).2).1 ≤ i
          else (f (E e).1).1 < i ∨ (f (E e).2).1 < i
        let EL : Finset (Fin N) := AL.image fun e ↦ ⟨e.1, by omega⟩
        let ER : Finset (Fin N) := AR.image fun e ↦ ⟨B + e.1, by omega⟩
        have hbag_sub : bagOf t ⊆ ((Cv ∪ (EL ∪ ER) : Finset (Fin N)) : Set (Fin N)) := by
          intro z hz
          simp only [bagOf, ht0, htn, ↓reduceIte, Set.mem_ofPred_eq] at hz
          rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union]
          rcases hz with ⟨_, h1, h2⟩ | ⟨e, he, hc⟩ | ⟨e, he, hc⟩
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
          · exact Or.inr (Or.inl (Finset.mem_image.mpr
              ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Fin.ext he.symm⟩))
          · exact Or.inr (Or.inr (Finset.mem_image.mpr
              ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Fin.ext he.symm⟩))
        have hinter_le : (AL ∩ AR).card ≤ k := by
          by_cases hev : (t.1 - 1) % 2 = 1
          · have hsub : AL ∩ AR ⊆ Finset.univ.filter fun e : Fin m ↦
                (f (E e).1 ≤ f v ∧ f v < f (E e).2) ∨ (f (E e).2 ≤ f v ∧ f v < f (E e).1) := by
              intro e he
              obtain ⟨hL, hR⟩ := Finset.mem_inter.mp he
              have hL' := (Finset.mem_filter.mp hL).2
              have hR' := (Finset.mem_filter.mp hR).2
              simp only [hev, ↓reduceIte] at hL' hR'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hfv : (f v).1 = i := by simp [v]
              rcases hL' with h1 | h1 <;> rcases hR' with h2 | h2
              · omega
              · exact Or.inr ⟨Fin.le_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
              · exact Or.inl ⟨Fin.le_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
              · omega
            calc (AL ∩ AR).card ≤ _ := Finset.card_le_card hsub
              _ = cutwidthAt G f v :=
                (cutwidthAt_eq_edge_filter_card G E hE_lt hE_inj hE_adj f v).symm
              _ ≤ cutwidthOfOrdering G f := cutwidthAt_le_cutwidthOfOrdering G f v
              _ ≤ k := hf
          · by_cases hi0 : i = 0
            · have hemp : AL ∩ AR = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro e he
                have hR' := (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2
                simp only [hev, ↓reduceIte, hi0] at hR'
                omega
              rw [hemp, Finset.card_empty]; exact Nat.zero_le k
            · let v' : Fin n := f.symm ⟨i - 1, by omega⟩
              have hsub : AL ∩ AR ⊆ Finset.univ.filter fun e : Fin m ↦
                  (f (E e).1 ≤ f v' ∧ f v' < f (E e).2) ∨
                    (f (E e).2 ≤ f v' ∧ f v' < f (E e).1) := by
                intro e he
                obtain ⟨hL, hR⟩ := Finset.mem_inter.mp he
                have hL' := (Finset.mem_filter.mp hL).2
                have hR' := (Finset.mem_filter.mp hR).2
                simp only [hev, ↓reduceIte] at hL' hR'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                have hfv' : (f v').1 = i - 1 := by simp [v']
                rcases hL' with h1 | h1 <;> rcases hR' with h2 | h2
                · omega
                · exact Or.inr ⟨Fin.le_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
                · exact Or.inl ⟨Fin.le_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
                · omega
              calc (AL ∩ AR).card ≤ _ := Finset.card_le_card hsub
                _ = cutwidthAt G f v' :=
                  (cutwidthAt_eq_edge_filter_card G E hE_lt hE_inj hE_adj f v').symm
                _ ≤ cutwidthOfOrdering G f := cutwidthAt_le_cutwidthOfOrdering G f v'
                _ ≤ k := hf
        have hsum_le : AL.card + AR.card ≤ m + k := by
          have h := Finset.card_union_add_card_inter AL AR
          have hu : (AL ∪ AR).card ≤ m := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (AL ∪ AR)
          omega
        have hcard_le := Set.ncard_le_ncard hbag_sub (Set.toFinite _)
        rw [Set.ncard_coe_finset] at hcard_le
        have hu_le : (Cv ∪ (EL ∪ ER)).card ≤ Cv.card + (EL.card + ER.card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
        have hEL_le : EL.card ≤ AL.card := Finset.card_image_le
        have hER_le : ER.card ≤ AR.card := Finset.card_image_le
        omega

/-- Core combinatorial equivalence for `Cutwidth ≤_p Pathwidth`:
when `E : Fin m → Fin n × Fin n` lists the undirected edges of `G : SimpleGraph (Fin n)` with
`k < m`, `W = 2 * m + 1`, `B = W + m + k`, we have
`(cwHatGraph E).HasPathwidthLe (B - 1) ↔ cutwidth G ≤ k`. -/
theorem cwHatGraph_hasPathwidthLe_iff {n m k : ℕ} (G : SimpleGraph (Fin n))
    (E : Fin m → Fin n × Fin n) (hkm : k < m)
    (hE_lt : ∀ e : Fin m, (E e).1 < (E e).2)
    (hE_inj : Function.Injective E)
    (hE_adj : ∀ u v : Fin n, u < v → (G.Adj u v ↔ ∃ e : Fin m, E e = (u, v))) :
    let W := 2 * m + 1
    let B := W + m + k
    (cwHatGraph (W := W) (B := B) (by omega) E).HasPathwidthLe (B - 1) ↔ cutwidth G ≤ k :=
  ⟨cwHatGraph_hasPathwidthLe_forward G E hkm hE_lt hE_inj hE_adj,
   cwHatGraph_hasPathwidthLe_backward G E hkm hE_lt hE_inj hE_adj⟩

end Papers.arxiv_2407_10171
