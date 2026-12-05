module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Chakraborty, Remco van der Hofstad,
   Frank den Hollander, "Tame sparse exponential random graphs", arXiv:2406.17390,
   https://arxiv.org/abs/2406.17390, DOI: https://doi.org/10.3150/25-bej1926. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17390.TriangleLowerBound

import Mathlib.Data.Fintype.Perm

/-!
# Residue-Class and Unified Lower Bounds for Triangle Vertex Counts

Completes the Harris-inequality lower bounds for `(erdosRenyiMeasure (Fin n) p).real` on the events
`{G | triangleVertexCount G = q}` and `{G | q ≤ triangleVertexCount G}` using only standard Lean
axioms:

1. **Case `q = 3k + 1`** (`erdosRenyiMeasure_triangleVertexCount_eq_three_mul_add_one_ge`): `k - 1`
   vertex-disjoint triangles plus a diamond.
2. **Case `q = 3k + 2`** (`erdosRenyiMeasure_triangleVertexCount_eq_three_mul_add_two_ge`): `k - 1`
   vertex-disjoint triangles plus a bowtie.
3. **Unified lower bounds** (`erdosRenyiMeasure_triangleVertexCount_eq_ge_unified`,
   `erdosRenyiMeasure_triangleVertexCount_ge_unified`) valid for all `3 ≤ q ≤ n` and arbitrary
   `p : unitInterval`.
-/

public section

namespace Papers.arxiv_2406_17390

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped BigOperators ENNReal NNReal

private lemma pair_eq_of_mem_pair_of_decide_eq {α : Type*} [DecidableEq α]
    {x y a₁ b₁ a₂ b₂ : α} (hxy : x ≠ y)
    (ha₁ : a₁ = x ∨ a₁ = y) (hb₁ : b₁ = x ∨ b₁ = y) (hne₁ : a₁ ≠ b₁)
    (ha₂ : a₂ = x ∨ a₂ = y) (hb₂ : b₂ = x ∨ b₂ = y) (hne₂ : a₂ ≠ b₂)
    (hdec : decide (a₁ = x) = decide (a₂ = x)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hiff : a₁ = x ↔ a₂ = x := by
    have := congrArg (· = true) hdec
    simpa using this
  rcases ha₁ with h1 | h1
  · have h2 : a₂ = x := hiff.mp h1
    have hb1 : b₁ = y := hb₁.resolve_left (by rw [← h1]; exact hne₁.symm)
    have hb2 : b₂ = y := hb₂.resolve_left (by rw [← h2]; exact hne₂.symm)
    exact ⟨h1.trans h2.symm, hb1.trans hb2.symm⟩
  · have h1x : a₁ ≠ x := by rw [h1]; exact hxy.symm
    have h2x : a₂ ≠ x := fun h ↦ h1x (hiff.mpr h)
    have h2 : a₂ = y := ha₂.resolve_left h2x
    have hb1 : b₁ = x := hb₁.resolve_right (by rw [← h1]; exact hne₁.symm)
    have hb2 : b₂ = x := hb₂.resolve_right (by rw [← h2]; exact hne₂.symm)
    exact ⟨h1.trans h2.symm, hb1.trans hb2.symm⟩

/-! ### 1. Case `q = 3k + 1`: Disjoint Triangles Plus a Diamond -/

section CaseOneModThree

/-- Pattern graph on `Fin (3 * m + 4)` consisting of `m` vertex-disjoint triangles on
`{0, ..., 3m - 1}` and a diamond (`K_4` minus the edge `{3m+2, 3m+3}`) on `{3m, ..., 3m+3}`. -/
private def diamondPlusTrianglesGraph (m : ℕ) : SimpleGraph (Fin (3 * m + 4)) where
  Adj u v :=
    (u.1 < 3 * m ∧ v.1 < 3 * m ∧ u.1 / 3 = v.1 / 3 ∧ u ≠ v) ∨
    (3 * m ≤ u.1 ∧ 3 * m ≤ v.1 ∧ u ≠ v ∧
      ¬((u.1 = 3 * m + 2 ∧ v.1 = 3 * m + 3) ∨ (u.1 = 3 * m + 3 ∧ v.1 = 3 * m + 2)))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hu, hv, hd, hne⟩ | ⟨hu, hv, hne, hnot⟩
    · exact Or.inl ⟨hv, hu, hd.symm, hne.symm⟩
    · exact Or.inr ⟨hv, hu, hne.symm, by tauto⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, _, hne⟩ | ⟨_, _, hne, _⟩ <;> exact hne rfl⟩

private lemma edgeCount_diamondPlusTrianglesGraph (m : ℕ) :
    edgeCount (diamondPlusTrianglesGraph m) = 3 * m + 5 := by
  classical
  rw [edgeCount_eq_card_ordered_pairs]
  let E_all := Finset.univ.filter fun x : Fin (3 * m + 4) × Fin (3 * m + 4) ↦
    x.1 < x.2 ∧ (diamondPlusTrianglesGraph m).Adj x.1 x.2
  let E_tri := E_all.filter fun x ↦ x.1.1 < 3 * m
  let E_dia := E_all.filter fun x ↦ 3 * m ≤ x.1.1
  have hpart : E_all = E_tri ∪ E_dia := by
    ext x
    simp only [E_tri, E_dia, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; by_cases h : x.1.1 < 3 * m <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩]
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint E_tri E_dia := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hcard_tri : E_tri.card = 3 * m := by
    refine Eq.trans ?_ (card_ordered_pairs_disjointTriangles m)
    symm
    refine Finset.card_bij
      (fun x _ ↦ (⟨x.1.1, by omega⟩, ⟨x.2.1, by omega⟩)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at huv
      simp only [E_tri, E_all, Finset.mem_filter, Finset.mem_univ, true_and,
        diamondPlusTrianglesGraph, Fin.lt_def]
      exact ⟨⟨huv.1, Or.inl ⟨u.2, v.2, huv.2.1, fun h ↦ huv.2.2 (Fin.ext (Fin.mk.inj h))⟩⟩, u.2⟩
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · rintro ⟨u, v⟩ huv
      simp only [E_tri, E_all, Finset.mem_filter, Finset.mem_univ, true_and,
        diamondPlusTrianglesGraph, Fin.lt_def] at huv
      rcases huv.1.2 with ⟨hu, hv, hd, hne⟩ | ⟨hu, _, _, _⟩
      · refine ⟨(⟨u.1, hu⟩, ⟨v.1, hv⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨huv.1.1, hd, fun h ↦ hne (Fin.ext (Fin.mk.inj h))⟩
      · omega
  have hcard_dia : E_dia.card = 5 := by
    let p0 : Fin (3 * m + 4) := ⟨3 * m, by omega⟩
    let p1 : Fin (3 * m + 4) := ⟨3 * m + 1, by omega⟩
    let p2 : Fin (3 * m + 4) := ⟨3 * m + 2, by omega⟩
    let p3 : Fin (3 * m + 4) := ⟨3 * m + 3, by omega⟩
    have hEq : E_dia = {(p0, p1), (p0, p2), (p0, p3), (p1, p2), (p1, p3)} := by
      ext ⟨u, v⟩
      simp only [E_dia, E_all, Finset.mem_filter, Finset.mem_univ, true_and,
        diamondPlusTrianglesGraph, Fin.lt_def, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Fin.ext_iff, p0, p1, p2, p3]
      constructor
      · rintro ⟨⟨hlt, h1 | h2⟩, hu⟩
        · omega
        · omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          refine ⟨⟨by omega, Or.inr ⟨by omega, by omega, by simp [Fin.ext_iff]; omega, by omega⟩⟩,
            by omega⟩
    rw [hEq]
    repeat rw [Finset.card_insert_of_notMem]
    · rfl
    all_goals simp [p0, p1, p2, p3, Fin.ext_iff]
  change E_all.card = 3 * m + 5
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_tri, hcard_dia]

private lemma diamondPlusTrianglesGraph_hub (m : ℕ)
    (σ : diamondPlusTrianglesGraph m ≃g diamondPlusTrianglesGraph m)
    (u : Fin (3 * m + 4))
    (hu : u = ⟨3 * m, by omega⟩ ∨ u = ⟨3 * m + 1, by omega⟩) :
    σ u = ⟨3 * m, by omega⟩ ∨ σ u = ⟨3 * m + 1, by omega⟩ := by
  let P := diamondPlusTrianglesGraph m
  let p0 : Fin (3 * m + 4) := ⟨3 * m, by omega⟩
  let p1 : Fin (3 * m + 4) := ⟨3 * m + 1, by omega⟩
  let p2 : Fin (3 * m + 4) := ⟨3 * m + 2, by omega⟩
  let p3 : Fin (3 * m + 4) := ⟨3 * m + 3, by omega⟩
  have hdeg3 : ∃ a b c : Fin (3 * m + 4),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P.Adj u a ∧ P.Adj u b ∧ P.Adj u c := by
    rcases hu with rfl | rfl
    · exact ⟨p1, p2, p3, by simp [p1, p2, Fin.ext_iff], by simp [p1, p3, Fin.ext_iff],
        by simp [p2, p3, Fin.ext_iff],
        Or.inr ⟨by simp, by simp [p1], by simp [p1, Fin.ext_iff], by simp [p1]⟩,
        Or.inr ⟨by simp, by simp [p2], by simp [p2, Fin.ext_iff], by simp [p2]⟩,
        Or.inr ⟨by simp, by simp [p3], by simp [p3, Fin.ext_iff], by simp [p3]⟩⟩
    · exact ⟨p0, p2, p3, by simp [p0, p2, Fin.ext_iff], by simp [p0, p3, Fin.ext_iff],
        by simp [p2, p3, Fin.ext_iff],
        Or.inr ⟨by simp, by simp [p0], by simp [p0, Fin.ext_iff], by simp [p0]⟩,
        Or.inr ⟨by simp, by simp [p2], by simp [p2, Fin.ext_iff], by simp [p2]⟩,
        Or.inr ⟨by simp, by simp [p3], by simp [p3, Fin.ext_iff], by simp [p3]⟩⟩
  rcases hdeg3 with ⟨a, b, c, hab, hac, hbc, hua, hub, huc⟩
  have ha := σ.map_adj_iff.mpr hua
  have hb := σ.map_adj_iff.mpr hub
  have hc := σ.map_adj_iff.mpr huc
  have hab' : (σ a).1 ≠ (σ b).1 := fun h ↦ hab (σ.injective (Fin.ext h))
  have hac' : (σ a).1 ≠ (σ c).1 := fun h ↦ hac (σ.injective (Fin.ext h))
  have hbc' : (σ b).1 ≠ (σ c).1 := fun h ↦ hbc (σ.injective (Fin.ext h))
  by_contra hnot
  push Not at hnot
  have hnot0 : (σ u).1 ≠ 3 * m := fun h ↦ hnot.1 (Fin.ext h)
  have hnot1 : (σ u).1 ≠ 3 * m + 1 := fun h ↦ hnot.2 (Fin.ext h)
  rcases ha with ⟨hu1, ha1, hda, hnea⟩ | ⟨hu1, ha1, hnea, hna⟩
  · rcases hb with ⟨_, hb1, hdb, hneb⟩ | ⟨hu2, _, _, _⟩
    · rcases hc with ⟨_, hc1, hdc, hnec⟩ | ⟨hu3, _, _, _⟩
      · have : (σ u).1 ≠ (σ a).1 := fun h ↦ hnea (Fin.ext h)
        have : (σ u).1 ≠ (σ b).1 := fun h ↦ hneb (Fin.ext h)
        have : (σ u).1 ≠ (σ c).1 := fun h ↦ hnec (Fin.ext h)
        omega
      · omega
    · omega
  · rcases hb with ⟨hu2, _, _, _⟩ | ⟨_, hb1, hneb, hnb⟩
    · omega
    · rcases hc with ⟨hu3, _, _, _⟩ | ⟨_, hc1, hnec, hnc⟩
      · omega
      · have h1a : (σ u).1 ≠ (σ a).1 := fun h ↦ hnea (Fin.ext h)
        have h1b : (σ u).1 ≠ (σ b).1 := fun h ↦ hneb (Fin.ext h)
        have h1c : (σ u).1 ≠ (σ c).1 := fun h ↦ hnec (Fin.ext h)
        have hu23 : (σ u).1 = 3 * m + 2 ∨ (σ u).1 = 3 * m + 3 := by omega
        rcases hu23 with h | h
        · have : (σ a).1 ≤ 3 * m + 1 := by omega
          have : (σ b).1 ≤ 3 * m + 1 := by omega
          have : (σ c).1 ≤ 3 * m + 1 := by omega
          omega
        · have : (σ a).1 ≤ 3 * m + 1 := by omega
          have : (σ b).1 ≤ 3 * m + 1 := by omega
          have : (σ c).1 ≤ 3 * m + 1 := by omega
          omega

private lemma diamondPlusTrianglesGraph_aut_encode (m : ℕ) :
    ∃ enc : (diamondPlusTrianglesGraph m ≃g diamondPlusTrianglesGraph m) →
        Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 3)) × Bool × Bool,
      Function.Injective enc := by
  let P := diamondPlusTrianglesGraph m
  let p0 : Fin (3 * m + 4) := ⟨3 * m, by omega⟩
  let p1 : Fin (3 * m + 4) := ⟨3 * m + 1, by omega⟩
  let p2 : Fin (3 * m + 4) := ⟨3 * m + 2, by omega⟩
  let p3 : Fin (3 * m + 4) := ⟨3 * m + 3, by omega⟩
  have hhub : ∀ (σ : P ≃g P) (u : Fin (3 * m + 4)),
      (u = p0 ∨ u = p1) → (σ u = p0 ∨ σ u = p1) := diamondPlusTrianglesGraph_hub m
  have hp01 : p0 ≠ p1 := fun h ↦ by have := Fin.mk.inj h; omega
  have houter : ∀ (σ : P ≃g P) (u : Fin (3 * m + 4)),
      (u = p2 ∨ u = p3) → (σ u = p2 ∨ σ u = p3) := by
    intro σ u hu
    have hadj : P.Adj p0 u := by
      rcases hu with rfl | rfl <;>
        exact Or.inr ⟨by simp [p0], by simp [p2, p3], by simp [p0, p2, p3, Fin.ext_iff],
          by simp [p0, p2, p3]⟩
    have hadj' := σ.map_adj_iff.mpr hadj
    have h0 := hhub σ p0 (Or.inl rfl)
    have h1 := hhub σ p1 (Or.inr rfl)
    have hne0 : σ u ≠ σ p0 := fun h ↦ by
      have := congrArg Fin.val (σ.injective h)
      rcases hu with rfl | rfl <;> dsimp [p0, p2, p3] at this <;> omega
    have hne1 : σ u ≠ σ p1 := fun h ↦ by
      have := congrArg Fin.val (σ.injective h)
      rcases hu with rfl | rfl <;> dsimp [p1, p2, p3] at this <;> omega
    have hge : 3 * m ≤ (σ u).1 := by
      rcases hadj' with ⟨h, _, _, _⟩ | ⟨_, hv, _, _⟩
      · rcases h0 with h0 | h0 <;> simp [h0, p0, p1] at h
      · exact hv
    have hne_p0 : (σ u).1 ≠ 3 * m := by
      intro hval
      have hEq : σ u = p0 := Fin.ext hval
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) hp01
      · exact hne0 (hEq.trans h0.symm)
      · exact hne1 (hEq.trans h1.symm)
      · exact absurd (σ.injective (h0.trans h1.symm)) hp01
    have hne_p1 : (σ u).1 ≠ 3 * m + 1 := by
      intro hval
      have hEq : σ u = p1 := Fin.ext hval
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) hp01
      · exact hne1 (hEq.trans h1.symm)
      · exact hne0 (hEq.trans h0.symm)
      · exact absurd (σ.injective (h0.trans h1.symm)) hp01
    simp only [Fin.ext_iff, p2, p3]
    omega
  have hlt_tri : ∀ (σ : P ≃g P) (u : Fin (3 * m + 4)), u.1 < 3 * m → (σ u).1 < 3 * m := by
    intro σ u hu
    by_contra hge
    push Not at hge
    have hmem : σ u = p0 ∨ σ u = p1 ∨ σ u = p2 ∨ σ u = p3 := by
      simp only [Fin.ext_iff, p0, p1, p2, p3]; omega
    have h0 := hhub σ p0 (Or.inl rfl)
    have h1 := hhub σ p1 (Or.inr rfl)
    have h2 := houter σ p2 (Or.inl rfl)
    have h3 := houter σ p3 (Or.inr rfl)
    have hne_i : ∀ w : Fin (3 * m + 4), 3 * m ≤ w.1 → σ u ≠ σ w := fun w hw h ↦ by
      have := congrArg Fin.val (σ.injective h); omega
    have h01 : σ p0 ≠ σ p1 := fun h ↦ by
      have := congrArg Fin.val (σ.injective h); simp [p0, p1] at this
    have h23 : σ p2 ≠ σ p3 := fun h ↦ by
      have := congrArg Fin.val (σ.injective h); simp [p2, p3] at this
    rcases hmem with h | h | h | h
    · rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact h01 (h0.trans h1.symm)
      · exact hne_i p0 (by simp [p0]) (h.trans h0.symm)
      · exact hne_i p1 (by simp [p1]) (h.trans h1.symm)
      · exact h01 (h0.trans h1.symm)
    · rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact h01 (h0.trans h1.symm)
      · exact hne_i p1 (by simp [p1]) (h.trans h1.symm)
      · exact hne_i p0 (by simp [p0]) (h.trans h0.symm)
      · exact h01 (h0.trans h1.symm)
    · rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · exact h23 (h2.trans h3.symm)
      · exact hne_i p2 (by simp [p2]) (h.trans h2.symm)
      · exact hne_i p3 (by simp [p3]) (h.trans h3.symm)
      · exact h23 (h2.trans h3.symm)
    · rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · exact h23 (h2.trans h3.symm)
      · exact hne_i p3 (by simp [p3]) (h.trans h3.symm)
      · exact hne_i p2 (by simp [p2]) (h.trans h2.symm)
      · exact h23 (h2.trans h3.symm)
  have hblock : ∀ (σ : P ≃g P) (u v : Fin (3 * m + 4)),
      u.1 < 3 * m → v.1 < 3 * m → u.1 / 3 = v.1 / 3 → (σ u).1 / 3 = (σ v).1 / 3 := by
    intro σ u v hu hv huv
    by_cases hEq : u = v
    · rw [hEq]
    · have hadj := σ.map_adj_iff.mpr (Or.inl ⟨hu, hv, huv, hEq⟩)
      rcases hadj with ⟨_, _, hd, _⟩ | ⟨hge, _, _, _⟩
      · exact hd
      · have := hlt_tri σ u hu; omega
  let τfn : (P ≃g P) → Fin m → Fin m :=
    fun σ i ↦ ⟨(σ ⟨3 * i.1, by omega⟩).1 / 3, by
      have := hlt_tri σ ⟨3 * i.1, by omega⟩ (by dsimp; omega); omega⟩
  have hτ_inj : ∀ σ, Function.Injective (τfn σ) := by
    intro σ i j hij
    have hdiv : (σ ⟨3 * i.1, by omega⟩).1 / 3 = (σ ⟨3 * j.1, by omega⟩).1 / 3 :=
      congrArg Fin.val hij
    by_cases hEq : i = j
    · exact hEq
    · exfalso
      have hne : σ ⟨3 * i.1, by omega⟩ ≠ σ ⟨3 * j.1, by omega⟩ :=
        fun h ↦ hEq (Fin.ext (by have := congrArg Fin.val (σ.injective h); simp at this; omega))
      have hadj := σ.map_adj_iff.mp (Or.inl ⟨hlt_tri σ _ (by dsimp; omega),
        hlt_tri σ _ (by dsimp; omega), hdiv, hne⟩)
      rcases hadj with ⟨_, _, hd, _⟩ | ⟨hge, _, _, _⟩
      · simp at hd; exact hEq (Fin.ext (by omega))
      · simp at hge; omega
  let ρfn : (P ≃g P) → Fin m → Fin 3 → Fin 3 :=
    fun σ i r ↦ ⟨(σ ⟨3 * i.1 + r.1, by omega⟩).1 % 3, by omega⟩
  have hρ_inj : ∀ σ i, Function.Injective (ρfn σ i) := by
    intro σ i r₁ r₂ h
    have hmod : (σ ⟨3 * i.1 + r₁.1, by omega⟩).1 % 3 = (σ ⟨3 * i.1 + r₂.1, by omega⟩).1 % 3 :=
      congrArg Fin.val h
    have hdiv : (σ ⟨3 * i.1 + r₁.1, by omega⟩).1 / 3 = (σ ⟨3 * i.1 + r₂.1, by omega⟩).1 / 3 :=
      hblock σ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    have heq : σ ⟨3 * i.1 + r₁.1, by omega⟩ = σ ⟨3 * i.1 + r₂.1, by omega⟩ := Fin.ext (by omega)
    have := congrArg Fin.val (σ.injective heq)
    simp at this
    exact Fin.ext (by omega)
  refine ⟨fun σ ↦ (Equiv.ofBijective (τfn σ) (Finite.injective_iff_bijective.mp (hτ_inj σ)),
      fun i ↦ Equiv.ofBijective (ρfn σ i) (Finite.injective_iff_bijective.mp (hρ_inj σ i)),
      decide (σ p0 = p0), decide (σ p2 = p2)), ?_⟩
  intro σ₁ σ₂ hEq
  rcases Prod.mk.inj hEq with ⟨hτ, hEq2⟩
  rcases Prod.mk.inj hEq2 with ⟨hρ, hEq3⟩
  rcases Prod.mk.inj hEq3 with ⟨hb0, hb2⟩
  ext u
  by_cases hu : u.1 < 3 * m
  · let i : Fin m := ⟨u.1 / 3, by omega⟩
    let r : Fin 3 := ⟨u.1 % 3, by omega⟩
    have hu_eq : u = ⟨3 * i.1 + r.1, by omega⟩ := Fin.ext (by simp [i, r]; omega)
    have hτi : (σ₁ ⟨3 * i.1, by omega⟩).1 / 3 = (σ₂ ⟨3 * i.1, by omega⟩).1 / 3 :=
      congrArg Fin.val (Equiv.congr_fun hτ i)
    have hdiv1 : (σ₁ u).1 / 3 = (σ₁ ⟨3 * i.1, by omega⟩).1 / 3 :=
      hblock σ₁ u ⟨3 * i.1, by omega⟩ hu (by dsimp; omega) (by simp [i])
    have hdiv2 : (σ₂ u).1 / 3 = (σ₂ ⟨3 * i.1, by omega⟩).1 / 3 :=
      hblock σ₂ u ⟨3 * i.1, by omega⟩ hu (by dsimp; omega) (by simp [i])
    have hρir : (σ₁ ⟨3 * i.1 + r.1, by omega⟩).1 % 3 = (σ₂ ⟨3 * i.1 + r.1, by omega⟩).1 % 3 :=
      congrArg Fin.val (Equiv.congr_fun (congrFun hρ i) r)
    rw [← hu_eq] at hρir
    omega
  · have hmem : u = p0 ∨ u = p1 ∨ u = p2 ∨ u = p3 := by
      simp only [Fin.ext_iff, p0, p1, p2, p3]; omega
    have h01 : σ₁ p0 = σ₂ p0 ∧ σ₁ p1 = σ₂ p1 :=
      pair_eq_of_mem_pair_of_decide_eq (by simp [p0, p1, Fin.ext_iff])
        (hhub σ₁ p0 (Or.inl rfl)) (hhub σ₁ p1 (Or.inr rfl))
        (fun h ↦ by have := congrArg Fin.val (σ₁.injective h); simp [p0, p1] at this)
        (hhub σ₂ p0 (Or.inl rfl)) (hhub σ₂ p1 (Or.inr rfl))
        (fun h ↦ by have := congrArg Fin.val (σ₂.injective h); simp [p0, p1] at this) hb0
    have h23 : σ₁ p2 = σ₂ p2 ∧ σ₁ p3 = σ₂ p3 :=
      pair_eq_of_mem_pair_of_decide_eq (by simp [p2, p3, Fin.ext_iff])
        (houter σ₁ p2 (Or.inl rfl)) (houter σ₁ p3 (Or.inr rfl))
        (fun h ↦ by have := congrArg Fin.val (σ₁.injective h); simp [p2, p3] at this)
        (houter σ₂ p2 (Or.inl rfl)) (houter σ₂ p3 (Or.inr rfl))
        (fun h ↦ by have := congrArg Fin.val (σ₂.injective h); simp [p2, p3] at this) hb2
    rcases hmem with rfl | rfl | rfl | rfl
    · exact congrArg Fin.val h01.1
    · exact congrArg Fin.val h01.2
    · exact congrArg Fin.val h23.1
    · exact congrArg Fin.val h23.2

private lemma diamondPlusTrianglesGraph_edge_in_triangle (m : ℕ) :
    ∀ u v : Fin (3 * m + 4), (diamondPlusTrianglesGraph m).Adj u v →
      ∃ w : Fin (3 * m + 4),
        (diamondPlusTrianglesGraph m).Adj u w ∧ (diamondPlusTrianglesGraph m).Adj v w := by
  intro u v huv
  rcases huv with ⟨hu, hv, hd, hne⟩ | ⟨hu, hv, hne, hnot⟩
  · have hne' : u.1 ≠ v.1 := Fin.val_ne_of_ne hne
    refine ⟨⟨3 * (u.1 / 3) + (3 - u.1 % 3 - v.1 % 3), by omega⟩, ?_, ?_⟩
    · exact Or.inl ⟨hu, by dsimp; omega, by dsimp; omega, fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact Or.inl ⟨hv, by dsimp; omega, by dsimp; omega, fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega⟩
  · have hne' : u.1 ≠ v.1 := Fin.val_ne_of_ne hne
    by_cases hu0 : u.1 = 3 * m
    · by_cases hv1 : v.1 = 3 * m + 1
      · exact ⟨⟨3 * m + 2, by omega⟩,
          Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩,
          Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩⟩
      · exact ⟨⟨3 * m + 1, by omega⟩,
          Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩,
          Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩⟩
    · by_cases hv0 : v.1 = 3 * m
      · by_cases hu1 : u.1 = 3 * m + 1
        · exact ⟨⟨3 * m + 2, by omega⟩,
            Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩,
            Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩⟩
        · exact ⟨⟨3 * m + 1, by omega⟩,
            Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩,
            Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩⟩
      · exact ⟨⟨3 * m, by omega⟩,
          Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩,
          Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩⟩

private lemma diamondPlusTrianglesGraph_vtx_in_triangle (m : ℕ) :
    ∀ u : Fin (3 * m + 4), inTriangle (diamondPlusTrianglesGraph m) u := by
  intro u
  by_cases hu : u.1 < 3 * m
  · let b := 3 * (u.1 / 3)
    by_cases hmod0 : u.1 % 3 = 0
    · exact ⟨⟨b + 1, by omega⟩, ⟨b + 2, by omega⟩,
        Or.inl ⟨hu, by dsimp [b]; omega, by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
        Or.inl ⟨hu, by dsimp [b]; omega, by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
        Or.inl ⟨by dsimp [b]; omega, by dsimp [b]; omega, by dsimp [b]; omega,
          by simp [Fin.ext_iff, b]⟩⟩
    · by_cases hmod1 : u.1 % 3 = 1
      · exact ⟨⟨b, by omega⟩, ⟨b + 2, by omega⟩,
          Or.inl ⟨hu, by dsimp [b]; omega, by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
          Or.inl ⟨hu, by dsimp [b]; omega, by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
          Or.inl ⟨by dsimp [b]; omega, by dsimp [b]; omega, by dsimp [b]; omega,
            by simp [Fin.ext_iff, b]⟩⟩
      · exact ⟨⟨b, by omega⟩, ⟨b + 1, by omega⟩,
          Or.inl ⟨hu, by dsimp [b]; omega, by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
          Or.inl ⟨hu, by dsimp [b]; omega, by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
          Or.inl ⟨by dsimp [b]; omega, by dsimp [b]; omega, by dsimp [b]; omega,
            by simp [Fin.ext_iff, b]⟩⟩
  · by_cases h0 : u.1 = 3 * m
    · exact ⟨⟨3 * m + 1, by omega⟩, ⟨3 * m + 2, by omega⟩,
        Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩,
        Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩,
        Or.inr ⟨by dsimp; omega, by dsimp; omega, by simp [Fin.ext_iff], by dsimp; omega⟩⟩
    · by_cases h1 : u.1 = 3 * m + 1
      · exact ⟨⟨3 * m, by omega⟩, ⟨3 * m + 2, by omega⟩,
          Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩,
          Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩,
          Or.inr ⟨by dsimp; omega, by dsimp; omega, by simp [Fin.ext_iff], by dsimp; omega⟩⟩
      · exact ⟨⟨3 * m, by omega⟩, ⟨3 * m + 1, by omega⟩,
          Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩,
          Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega, by dsimp; omega⟩,
          Or.inr ⟨by dsimp; omega, by dsimp; omega, by simp [Fin.ext_iff], by dsimp; omega⟩⟩

private lemma diamondPlusTrianglesGraph_missingOne_le (m : ℕ) :
    (missingTriangles (diamondPlusTrianglesGraph m) 1).card ≤ 2 := by
  let p0 : Fin (3 * m + 4) := ⟨3 * m, by omega⟩
  let p1 : Fin (3 * m + 4) := ⟨3 * m + 1, by omega⟩
  let p2 : Fin (3 * m + 4) := ⟨3 * m + 2, by omega⟩
  let p3 : Fin (3 * m + 4) := ⟨3 * m + 3, by omega⟩
  have hsub : missingTriangles (diamondPlusTrianglesGraph m) 1 ⊆
      {{p0, p2, p3}, {p1, p2, p3}} := by
    intro s hs
    rcases mem_missingTriangles_iff.mp hs with ⟨hs3, _, hmiss1⟩
    obtain ⟨a, b, c, rfl, hab, hac, hbc, h1, h2, hnot⟩ :=
      exists_wedge_of_card_missingOne hs3 hmiss1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h1 with ⟨ha, hb, hd1, _⟩ | ⟨ha, hb, _, _⟩
    · rcases h2 with ⟨_, hc, hd2, _⟩ | ⟨hb', _, _, _⟩
      · exact absurd (Or.inl ⟨ha, hc, hd1.trans hd2, hac⟩) hnot
      · omega
    · rcases h2 with ⟨hb', _, _, _⟩ | ⟨_, hc, _, _⟩
      · omega
      · have hac_pair : (a = p2 ∧ c = p3) ∨ (a = p3 ∧ c = p2) := by
          by_contra hnp
          apply hnot
          refine Or.inr ⟨ha, hc, hac, ?_⟩
          rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
          · exact hnp (Or.inl ⟨Fin.ext h1', Fin.ext h2'⟩)
          · exact hnp (Or.inr ⟨Fin.ext h1', Fin.ext h2'⟩)
        have hb_hub : b = p0 ∨ b = p1 := by
          have hab' : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
          have hbc' : b.1 ≠ c.1 := Fin.val_ne_of_ne hbc
          simp only [Fin.ext_iff, p0, p1, p2, p3] at hac_pair ⊢
          omega
        rcases hac_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb_hub with rfl | rfl
        · left; exact Finset.insert_comm p2 p0 {p3}
        · right; exact Finset.insert_comm p2 p1 {p3}
        · left; rw [Finset.insert_comm, Finset.pair_comm]
        · right; rw [Finset.insert_comm, Finset.pair_comm]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Lower bound for `(erdosRenyiMeasure (Fin n) p).real {G | triangleVertexCount G = 3 * k + 1}`
(`k ≥ 1`) from `k - 1` vertex-disjoint triangles plus a diamond. -/
theorem erdosRenyiMeasure_triangleVertexCount_eq_three_mul_add_one_ge (n k : ℕ) (hk1 : 1 ≤ k)
    (_hk : 3 * k + 1 ≤ n) (p : unitInterval) :
    (n.descFactorial (3 * k + 1) : ℝ) /
      ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * 4) *
      (p : ℝ) ^ (3 * k + 2) * (1 - (p : ℝ)) ^ 2 *
      (1 - (p : ℝ) ^ 2) ^ (n * (3 * k + 2)) * (1 - (p : ℝ) ^ 3) ^ (n.choose 3) ≤
    (erdosRenyiMeasure (Fin n) p).real
      {G : SimpleGraph (Fin n) | triangleVertexCount G = 3 * k + 1} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hq : 3 * (m + 1) + 1 = 3 * m + 4 := by omega
  have he : 3 * (m + 1) + 2 = 3 * m + 5 := by omega
  have hm : m + 1 - 1 = m := by omega
  rw [hq, he, hm]
  have hD : 0 < 6 ^ m * m.factorial * 4 :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) m) (Nat.factorial_pos m)) (by decide)
  obtain ⟨enc, henc⟩ := diamondPlusTrianglesGraph_aut_encode m
  have hα : Fintype.card (Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 3)) × Bool × Bool) ≤
      6 ^ m * m.factorial * 4 := by
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_bool]
    have h3 : (3 : ℕ).factorial = 6 := by decide
    rw [h3]
    linarith [mul_comm (m.factorial) (6 ^ m)]
  have hmain := erdosRenyiMeasure_triangleVertexCount_eq_ge_of_pattern
    (n := n) (D := 6 ^ m * m.factorial * 4) (k₁ := 2) (diamondPlusTrianglesGraph m) p hD
    (diamondPlusTrianglesGraph_edge_in_triangle m)
    (diamondPlusTrianglesGraph_vtx_in_triangle m)
    enc henc hα (diamondPlusTrianglesGraph_missingOne_le m)
  rw [edgeCount_diamondPlusTrianglesGraph m] at hmain
  simpa [Nat.cast_mul, Nat.cast_pow] using hmain

end CaseOneModThree

/-! ### 2. Case `q = 3k + 2`: Disjoint Triangles Plus a Bowtie -/

section CaseTwoModThree

/-- Pattern graph on `Fin (3 * m + 5)` consisting of `m` vertex-disjoint triangles on
`{0, ..., 3m - 1}` and a bowtie (center `3m`, wings `{3m+1, 3m+2}` and `{3m+3, 3m+4}`) on
`{3m, ..., 3m+4}`. -/
private def bowtiePlusTrianglesGraph (m : ℕ) : SimpleGraph (Fin (3 * m + 5)) where
  Adj u v :=
    (u.1 < 3 * m ∧ v.1 < 3 * m ∧ u.1 / 3 = v.1 / 3 ∧ u ≠ v) ∨
    (3 * m ≤ u.1 ∧ 3 * m ≤ v.1 ∧ u ≠ v ∧
      (u.1 = 3 * m ∨ v.1 = 3 * m ∨
        (u.1 ≤ 3 * m + 2 ∧ v.1 ≤ 3 * m + 2) ∨
        (3 * m + 3 ≤ u.1 ∧ 3 * m + 3 ≤ v.1)))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hu, hv, hd, hne⟩ | ⟨hu, hv, hne, hwing⟩
    · exact Or.inl ⟨hv, hu, hd.symm, hne.symm⟩
    · exact Or.inr ⟨hv, hu, hne.symm, by tauto⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, _, hne⟩ | ⟨_, _, hne, _⟩ <;> exact hne rfl⟩

private def bowVtx (m : ℕ) (k : Fin 5) : Fin (3 * m + 5) := ⟨3 * m + k.1, by omega⟩

private lemma edgeCount_bowtiePlusTrianglesGraph (m : ℕ) :
    edgeCount (bowtiePlusTrianglesGraph m) = 3 * m + 6 := by
  classical
  rw [edgeCount_eq_card_ordered_pairs]
  let E_all := Finset.univ.filter fun x : Fin (3 * m + 5) × Fin (3 * m + 5) ↦
    x.1 < x.2 ∧ (bowtiePlusTrianglesGraph m).Adj x.1 x.2
  let E_tri := E_all.filter fun x ↦ x.1.1 < 3 * m
  let E_bow := E_all.filter fun x ↦ 3 * m ≤ x.1.1
  have hpart : E_all = E_tri ∪ E_bow := by
    ext x
    simp only [E_tri, E_bow, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; by_cases h : x.1.1 < 3 * m <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩]
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint E_tri E_bow := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hcard_tri : E_tri.card = 3 * m := by
    refine Eq.trans ?_ (card_ordered_pairs_disjointTriangles m)
    symm
    refine Finset.card_bij
      (fun x _ ↦ (⟨x.1.1, by omega⟩, ⟨x.2.1, by omega⟩)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at huv
      simp only [E_tri, E_all, Finset.mem_filter, Finset.mem_univ, true_and,
        bowtiePlusTrianglesGraph, Fin.lt_def]
      exact ⟨⟨huv.1, Or.inl ⟨u.2, v.2, huv.2.1, fun h ↦ huv.2.2 (Fin.ext (Fin.mk.inj h))⟩⟩, u.2⟩
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    · rintro ⟨u, v⟩ huv
      simp only [E_tri, E_all, Finset.mem_filter, Finset.mem_univ, true_and,
        bowtiePlusTrianglesGraph, Fin.lt_def] at huv
      rcases huv.1.2 with ⟨hu, hv, hd, hne⟩ | ⟨hu, _, _, _⟩
      · refine ⟨(⟨u.1, hu⟩, ⟨v.1, hv⟩), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨huv.1.1, hd, fun h ↦ hne (Fin.ext (Fin.mk.inj h))⟩
      · omega
  have hcard_bow : E_bow.card = 6 := by
    have hEq : E_bow = {(bowVtx m 0, bowVtx m 1), (bowVtx m 0, bowVtx m 2),
        (bowVtx m 1, bowVtx m 2), (bowVtx m 0, bowVtx m 3), (bowVtx m 0, bowVtx m 4),
        (bowVtx m 3, bowVtx m 4)} := by
      ext ⟨u, v⟩
      simp only [E_bow, E_all, Finset.mem_filter, Finset.mem_univ, true_and,
        bowtiePlusTrianglesGraph, Fin.lt_def, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Fin.ext_iff, bowVtx]
      constructor
      · rintro ⟨⟨hlt, h1 | h2⟩, hu⟩
        · omega
        · omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          refine ⟨⟨by omega, Or.inr ⟨by omega, by omega, by simp [Fin.ext_iff]; omega, by omega⟩⟩,
            by omega⟩
    rw [hEq]
    repeat rw [Finset.card_insert_of_notMem]
    · rfl
    all_goals simp [bowVtx, Fin.ext_iff]
  change E_all.card = 3 * m + 6
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_tri, hcard_bow]

private lemma bowtiePlusTrianglesGraph_fix0 (m : ℕ)
    (σ : bowtiePlusTrianglesGraph m ≃g bowtiePlusTrianglesGraph m) :
    σ (bowVtx m 0) = bowVtx m 0 := by
  let P := bowtiePlusTrianglesGraph m
  have h1 := σ.map_adj_iff.mpr (Or.inr ⟨by simp [bowVtx], by simp [bowVtx],
    by simp [bowVtx, Fin.ext_iff], Or.inl (by simp [bowVtx])⟩ : P.Adj (bowVtx m 0) (bowVtx m 1))
  have h2 := σ.map_adj_iff.mpr (Or.inr ⟨by simp [bowVtx], by simp [bowVtx],
    by simp [bowVtx, Fin.ext_iff], Or.inl (by simp [bowVtx])⟩ : P.Adj (bowVtx m 0) (bowVtx m 2))
  have h3 := σ.map_adj_iff.mpr (Or.inr ⟨by simp [bowVtx], by simp [bowVtx],
    by simp [bowVtx, Fin.ext_iff], Or.inl (by simp [bowVtx])⟩ : P.Adj (bowVtx m 0) (bowVtx m 3))
  have h4 := σ.map_adj_iff.mpr (Or.inr ⟨by simp [bowVtx], by simp [bowVtx],
    by simp [bowVtx, Fin.ext_iff], Or.inl (by simp [bowVtx])⟩ : P.Adj (bowVtx m 0) (bowVtx m 4))
  have h12 : (σ (bowVtx m 1)).1 ≠ (σ (bowVtx m 2)).1 := fun h ↦ by
    have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [bowVtx] at this
  have h13 : (σ (bowVtx m 1)).1 ≠ (σ (bowVtx m 3)).1 := fun h ↦ by
    have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [bowVtx] at this
  have h14 : (σ (bowVtx m 1)).1 ≠ (σ (bowVtx m 4)).1 := fun h ↦ by
    have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [bowVtx] at this
  have h23 : (σ (bowVtx m 2)).1 ≠ (σ (bowVtx m 3)).1 := fun h ↦ by
    have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [bowVtx] at this
  have h24 : (σ (bowVtx m 2)).1 ≠ (σ (bowVtx m 4)).1 := fun h ↦ by
    have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [bowVtx] at this
  have h34 : (σ (bowVtx m 3)).1 ≠ (σ (bowVtx m 4)).1 := fun h ↦ by
    have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [bowVtx] at this
  have h0val : (σ (bowVtx m 0)).1 = 3 * m := by
    rcases h1 with ⟨hu1, ha1, hd1, hne1⟩ | ⟨hu1, ha1, hne1, hw1⟩
    · rcases h2 with ⟨_, ha2, hd2, hne2⟩ | ⟨hu2, _, _, _⟩
      · rcases h3 with ⟨_, ha3, hd3, hne3⟩ | ⟨hu3, _, _, _⟩
        · have : (σ (bowVtx m 0)).1 ≠ (σ (bowVtx m 1)).1 := fun h ↦ hne1 (Fin.ext h)
          have : (σ (bowVtx m 0)).1 ≠ (σ (bowVtx m 2)).1 := fun h ↦ hne2 (Fin.ext h)
          have : (σ (bowVtx m 0)).1 ≠ (σ (bowVtx m 3)).1 := fun h ↦ hne3 (Fin.ext h)
          omega
        · omega
      · omega
    · rcases h2 with ⟨hu2, _, _, _⟩ | ⟨_, ha2, hne2, hw2⟩
      · omega
      · rcases h3 with ⟨hu3, _, _, _⟩ | ⟨_, ha3, hne3, hw3⟩
        · omega
        · rcases h4 with ⟨hu4, _, _, _⟩ | ⟨_, ha4, hne4, hw4⟩
          · omega
          · have hn1 : (σ (bowVtx m 0)).1 ≠ (σ (bowVtx m 1)).1 := fun h ↦ hne1 (Fin.ext h)
            have hn2 : (σ (bowVtx m 0)).1 ≠ (σ (bowVtx m 2)).1 := fun h ↦ hne2 (Fin.ext h)
            have hn3 : (σ (bowVtx m 0)).1 ≠ (σ (bowVtx m 3)).1 := fun h ↦ hne3 (Fin.ext h)
            have hn4 : (σ (bowVtx m 0)).1 ≠ (σ (bowVtx m 4)).1 := fun h ↦ hne4 (Fin.ext h)
            have hcases : (σ (bowVtx m 0)).1 = 3 * m ∨ (σ (bowVtx m 0)).1 = 3 * m + 1 ∨
                (σ (bowVtx m 0)).1 = 3 * m + 2 ∨ (σ (bowVtx m 0)).1 = 3 * m + 3 ∨
                (σ (bowVtx m 0)).1 = 3 * m + 4 := by omega
            rcases hcases with h | h | h | h | h
            · exact h
            · have : (σ (bowVtx m 1)).1 ≤ 3 * m + 2 := by omega
              have : (σ (bowVtx m 2)).1 ≤ 3 * m + 2 := by omega
              have : (σ (bowVtx m 3)).1 ≤ 3 * m + 2 := by omega
              have : (σ (bowVtx m 4)).1 ≤ 3 * m + 2 := by omega
              omega
            · have : (σ (bowVtx m 1)).1 ≤ 3 * m + 2 := by omega
              have : (σ (bowVtx m 2)).1 ≤ 3 * m + 2 := by omega
              have : (σ (bowVtx m 3)).1 ≤ 3 * m + 2 := by omega
              have : (σ (bowVtx m 4)).1 ≤ 3 * m + 2 := by omega
              omega
            · have : (σ (bowVtx m 1)).1 = 3 * m ∨ (σ (bowVtx m 1)).1 = 3 * m + 4 := by omega
              have : (σ (bowVtx m 2)).1 = 3 * m ∨ (σ (bowVtx m 2)).1 = 3 * m + 4 := by omega
              have : (σ (bowVtx m 3)).1 = 3 * m ∨ (σ (bowVtx m 3)).1 = 3 * m + 4 := by omega
              have : (σ (bowVtx m 4)).1 = 3 * m ∨ (σ (bowVtx m 4)).1 = 3 * m + 4 := by omega
              omega
            · have : (σ (bowVtx m 1)).1 = 3 * m ∨ (σ (bowVtx m 1)).1 = 3 * m + 3 := by omega
              have : (σ (bowVtx m 2)).1 = 3 * m ∨ (σ (bowVtx m 2)).1 = 3 * m + 3 := by omega
              have : (σ (bowVtx m 3)).1 = 3 * m ∨ (σ (bowVtx m 3)).1 = 3 * m + 3 := by omega
              have : (σ (bowVtx m 4)).1 = 3 * m ∨ (σ (bowVtx m 4)).1 = 3 * m + 3 := by omega
              omega
  exact Fin.ext (by simpa [bowVtx] using h0val)

private lemma bowtiePlusTrianglesGraph_aut_encode (m : ℕ) :
    ∃ enc : (bowtiePlusTrianglesGraph m ≃g bowtiePlusTrianglesGraph m) →
        Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 3)) × Fin 4 × Bool,
      Function.Injective enc := by
  let P := bowtiePlusTrianglesGraph m
  have hfix0 : ∀ σ : P ≃g P, σ (bowVtx m 0) = bowVtx m 0 := bowtiePlusTrianglesGraph_fix0 m
  have hwing_mem : ∀ (σ : P ≃g P) (u : Fin (3 * m + 5)),
      3 * m + 1 ≤ u.1 → 3 * m + 1 ≤ (σ u).1 := by
    intro σ u hu
    have hadj : P.Adj (bowVtx m 0) u :=
      Or.inr ⟨by simp [bowVtx], by omega, by simp [bowVtx, Fin.ext_iff]; omega,
        Or.inl (by simp [bowVtx])⟩
    have hadj' := σ.map_adj_iff.mpr hadj
    rw [hfix0 σ] at hadj'
    rcases hadj' with ⟨h, _, _, _⟩ | ⟨_, hv, hne, _⟩
    · simp [bowVtx] at h
    · have : (σ u).1 ≠ 3 * m := fun h ↦ hne (Fin.ext (by simp [bowVtx, h]))
      omega
  have hlt_tri : ∀ (σ : P ≃g P) (u : Fin (3 * m + 5)), u.1 < 3 * m → (σ u).1 < 3 * m := by
    intro σ u hu
    by_contra hge
    push Not at hge
    have hne : ∀ w : Fin (3 * m + 5), 3 * m ≤ w.1 → σ u ≠ σ w := fun w hw h ↦ by
      have := congrArg Fin.val (σ.injective h); omega
    have h0 : (σ u).1 ≠ 3 * m := fun h ↦
      hne (bowVtx m 0) (by simp [bowVtx]) (Fin.ext (by rw [hfix0 σ]; simpa [bowVtx] using h))
    have h1 := hwing_mem σ (bowVtx m 1) (by simp [bowVtx])
    have h2 := hwing_mem σ (bowVtx m 2) (by simp [bowVtx])
    have h3 := hwing_mem σ (bowVtx m 3) (by simp [bowVtx])
    have h4 := hwing_mem σ (bowVtx m 4) (by simp [bowVtx])
    have hu1 : (σ u).1 ≠ (σ (bowVtx m 1)).1 := fun h ↦
      hne (bowVtx m 1) (by simp [bowVtx]) (Fin.ext h)
    have hu2 : (σ u).1 ≠ (σ (bowVtx m 2)).1 := fun h ↦
      hne (bowVtx m 2) (by simp [bowVtx]) (Fin.ext h)
    have hu3 : (σ u).1 ≠ (σ (bowVtx m 3)).1 := fun h ↦
      hne (bowVtx m 3) (by simp [bowVtx]) (Fin.ext h)
    have hu4 : (σ u).1 ≠ (σ (bowVtx m 4)).1 := fun h ↦
      hne (bowVtx m 4) (by simp [bowVtx]) (Fin.ext h)
    have h12 : (σ (bowVtx m 1)).1 ≠ (σ (bowVtx m 2)).1 := fun h ↦ by
      have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [bowVtx] at this
    have h13 : (σ (bowVtx m 1)).1 ≠ (σ (bowVtx m 3)).1 := fun h ↦ by
      have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [bowVtx] at this
    have h14 : (σ (bowVtx m 1)).1 ≠ (σ (bowVtx m 4)).1 := fun h ↦ by
      have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [bowVtx] at this
    have h23 : (σ (bowVtx m 2)).1 ≠ (σ (bowVtx m 3)).1 := fun h ↦ by
      have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [bowVtx] at this
    have h24 : (σ (bowVtx m 2)).1 ≠ (σ (bowVtx m 4)).1 := fun h ↦ by
      have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [bowVtx] at this
    have h34 : (σ (bowVtx m 3)).1 ≠ (σ (bowVtx m 4)).1 := fun h ↦ by
      have := congrArg Fin.val (σ.injective (Fin.ext h)); simp [bowVtx] at this
    omega
  have hblock : ∀ (σ : P ≃g P) (u v : Fin (3 * m + 5)),
      u.1 < 3 * m → v.1 < 3 * m → u.1 / 3 = v.1 / 3 → (σ u).1 / 3 = (σ v).1 / 3 := by
    intro σ u v hu hv huv
    by_cases hEq : u = v
    · rw [hEq]
    · have hadj := σ.map_adj_iff.mpr (Or.inl ⟨hu, hv, huv, hEq⟩)
      rcases hadj with ⟨_, _, hd, _⟩ | ⟨hge, _, _, _⟩
      · exact hd
      · have := hlt_tri σ u hu; omega
  let τfn : (P ≃g P) → Fin m → Fin m :=
    fun σ i ↦ ⟨(σ ⟨3 * i.1, by omega⟩).1 / 3, by
      have := hlt_tri σ ⟨3 * i.1, by omega⟩ (by dsimp; omega); omega⟩
  have hτ_inj : ∀ σ, Function.Injective (τfn σ) := by
    intro σ i j hij
    have hdiv : (σ ⟨3 * i.1, by omega⟩).1 / 3 = (σ ⟨3 * j.1, by omega⟩).1 / 3 :=
      congrArg Fin.val hij
    by_cases hEq : i = j
    · exact hEq
    · exfalso
      have hne : σ ⟨3 * i.1, by omega⟩ ≠ σ ⟨3 * j.1, by omega⟩ :=
        fun h ↦ hEq (Fin.ext (by have := congrArg Fin.val (σ.injective h); simp at this; omega))
      have hadj := σ.map_adj_iff.mp (Or.inl ⟨hlt_tri σ _ (by dsimp; omega),
        hlt_tri σ _ (by dsimp; omega), hdiv, hne⟩)
      rcases hadj with ⟨_, _, hd, _⟩ | ⟨hge, _, _, _⟩
      · simp at hd; exact hEq (Fin.ext (by omega))
      · simp at hge; omega
  let ρfn : (P ≃g P) → Fin m → Fin 3 → Fin 3 :=
    fun σ i r ↦ ⟨(σ ⟨3 * i.1 + r.1, by omega⟩).1 % 3, by omega⟩
  have hρ_inj : ∀ σ i, Function.Injective (ρfn σ i) := by
    intro σ i r₁ r₂ h
    have hmod : (σ ⟨3 * i.1 + r₁.1, by omega⟩).1 % 3 = (σ ⟨3 * i.1 + r₂.1, by omega⟩).1 % 3 :=
      congrArg Fin.val h
    have hdiv : (σ ⟨3 * i.1 + r₁.1, by omega⟩).1 / 3 = (σ ⟨3 * i.1 + r₂.1, by omega⟩).1 / 3 :=
      hblock σ _ _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    have heq : σ ⟨3 * i.1 + r₁.1, by omega⟩ = σ ⟨3 * i.1 + r₂.1, by omega⟩ := Fin.ext (by omega)
    have := congrArg Fin.val (σ.injective heq)
    simp at this
    exact Fin.ext (by omega)
  let c1fn : (P ≃g P) → Fin 4 := fun σ ↦
    ⟨(σ (bowVtx m 1)).1 - (3 * m + 1), by
      have := hwing_mem σ (bowVtx m 1) (by simp [bowVtx]); omega⟩
  let b2fn : (P ≃g P) → Bool := fun σ ↦
    decide ((σ (bowVtx m 3)).1 = 3 * m + 1 ∨ (σ (bowVtx m 3)).1 = 3 * m + 3)
  refine ⟨fun σ ↦ (Equiv.ofBijective (τfn σ) (Finite.injective_iff_bijective.mp (hτ_inj σ)),
      fun i ↦ Equiv.ofBijective (ρfn σ i) (Finite.injective_iff_bijective.mp (hρ_inj σ i)),
      c1fn σ, b2fn σ), ?_⟩
  intro σ₁ σ₂ hEq
  rcases Prod.mk.inj hEq with ⟨hτ, hEq2⟩
  rcases Prod.mk.inj hEq2 with ⟨hρ, hEq3⟩
  rcases Prod.mk.inj hEq3 with ⟨hc1, hb2⟩
  have hp1_eq : (σ₁ (bowVtx m 1)).1 = (σ₂ (bowVtx m 1)).1 := by
    have h := congrArg Fin.val hc1
    simp only [c1fn] at h
    have h1 := hwing_mem σ₁ (bowVtx m 1) (by simp [bowVtx])
    have h2 := hwing_mem σ₂ (bowVtx m 1) (by simp [bowVtx])
    omega
  have hpartner : ∀ (σ : P ≃g P) (a b : Fin (3 * m + 5)),
      3 * m + 1 ≤ a.1 → 3 * m + 1 ≤ b.1 → P.Adj a b →
      ((σ a).1 = 3 * m + 1 ∧ (σ b).1 = 3 * m + 2) ∨
      ((σ a).1 = 3 * m + 2 ∧ (σ b).1 = 3 * m + 1) ∨
      ((σ a).1 = 3 * m + 3 ∧ (σ b).1 = 3 * m + 4) ∨
      ((σ a).1 = 3 * m + 4 ∧ (σ b).1 = 3 * m + 3) := by
    intro σ a b ha hb hab
    have h1 := hwing_mem σ a ha
    have h2 := hwing_mem σ b hb
    have hadj := σ.map_adj_iff.mpr hab
    rcases hadj with ⟨h, _, _, _⟩ | ⟨_, _, hne, hw⟩
    · omega
    · have : (σ a).1 ≠ (σ b).1 := fun h ↦ hne (Fin.ext h)
      omega
  have hadj12 : P.Adj (bowVtx m 1) (bowVtx m 2) := Or.inr ⟨by simp [bowVtx], by simp [bowVtx],
    by simp [bowVtx, Fin.ext_iff], Or.inr (Or.inr (Or.inl ⟨by simp [bowVtx], by simp [bowVtx]⟩))⟩
  have hadj34 : P.Adj (bowVtx m 3) (bowVtx m 4) := Or.inr ⟨by simp [bowVtx], by simp [bowVtx],
    by simp [bowVtx, Fin.ext_iff], Or.inr (Or.inr (Or.inr ⟨by simp [bowVtx], by simp [bowVtx]⟩))⟩
  have h12_1 := hpartner σ₁ (bowVtx m 1) (bowVtx m 2) (by simp [bowVtx]) (by simp [bowVtx]) hadj12
  have h12_2 := hpartner σ₂ (bowVtx m 1) (bowVtx m 2) (by simp [bowVtx]) (by simp [bowVtx]) hadj12
  have h34_1 := hpartner σ₁ (bowVtx m 3) (bowVtx m 4) (by simp [bowVtx]) (by simp [bowVtx]) hadj34
  have h34_2 := hpartner σ₂ (bowVtx m 3) (bowVtx m 4) (by simp [bowVtx]) (by simp [bowVtx]) hadj34
  have hdisj1 : (σ₁ (bowVtx m 3)).1 ≠ (σ₁ (bowVtx m 1)).1 ∧
      (σ₁ (bowVtx m 3)).1 ≠ (σ₁ (bowVtx m 2)).1 :=
    ⟨fun h ↦ by have := congrArg Fin.val (σ₁.injective (Fin.ext h)); simp [bowVtx] at this,
     fun h ↦ by have := congrArg Fin.val (σ₁.injective (Fin.ext h)); simp [bowVtx] at this⟩
  have hdisj2 : (σ₂ (bowVtx m 3)).1 ≠ (σ₂ (bowVtx m 1)).1 ∧
      (σ₂ (bowVtx m 3)).1 ≠ (σ₂ (bowVtx m 2)).1 :=
    ⟨fun h ↦ by have := congrArg Fin.val (σ₂.injective (Fin.ext h)); simp [bowVtx] at this,
     fun h ↦ by have := congrArg Fin.val (σ₂.injective (Fin.ext h)); simp [bowVtx] at this⟩
  have hb2_iff : ((σ₁ (bowVtx m 3)).1 = 3 * m + 1 ∨ (σ₁ (bowVtx m 3)).1 = 3 * m + 3) ↔
      ((σ₂ (bowVtx m 3)).1 = 3 * m + 1 ∨ (σ₂ (bowVtx m 3)).1 = 3 * m + 3) := by
    have := congrArg (· = true) hb2
    simpa [b2fn] using this
  have hbow_eq : (σ₁ (bowVtx m 2)).1 = (σ₂ (bowVtx m 2)).1 ∧
      (σ₁ (bowVtx m 3)).1 = (σ₂ (bowVtx m 3)).1 ∧
      (σ₁ (bowVtx m 4)).1 = (σ₂ (bowVtx m 4)).1 := by
    rcases h12_1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp2 : (σ₂ (bowVtx m 2)).1 = 3 * m + 2 := by
        rcases h12_2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have h31 : ((σ₁ (bowVtx m 3)).1 = 3 * m + 3 ∧ (σ₁ (bowVtx m 4)).1 = 3 * m + 4) ∨
          ((σ₁ (bowVtx m 3)).1 = 3 * m + 4 ∧ (σ₁ (bowVtx m 4)).1 = 3 * m + 3) := by
        rcases h34_1 with ⟨a, _⟩ | ⟨a, _⟩ | h | h <;>
          first | exact Or.inl h | exact Or.inr h | omega
      have h32 : ((σ₂ (bowVtx m 3)).1 = 3 * m + 3 ∧ (σ₂ (bowVtx m 4)).1 = 3 * m + 4) ∨
          ((σ₂ (bowVtx m 3)).1 = 3 * m + 4 ∧ (σ₂ (bowVtx m 4)).1 = 3 * m + 3) := by
        rcases h34_2 with ⟨a, _⟩ | ⟨a, _⟩ | h | h <;>
          first | exact Or.inl h | exact Or.inr h | omega
      rcases h31 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h32 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> omega
    · have hp2 : (σ₂ (bowVtx m 2)).1 = 3 * m + 1 := by
        rcases h12_2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have h31 : ((σ₁ (bowVtx m 3)).1 = 3 * m + 3 ∧ (σ₁ (bowVtx m 4)).1 = 3 * m + 4) ∨
          ((σ₁ (bowVtx m 3)).1 = 3 * m + 4 ∧ (σ₁ (bowVtx m 4)).1 = 3 * m + 3) := by
        rcases h34_1 with ⟨a, _⟩ | ⟨a, _⟩ | h | h <;>
          first | exact Or.inl h | exact Or.inr h | omega
      have h32 : ((σ₂ (bowVtx m 3)).1 = 3 * m + 3 ∧ (σ₂ (bowVtx m 4)).1 = 3 * m + 4) ∨
          ((σ₂ (bowVtx m 3)).1 = 3 * m + 4 ∧ (σ₂ (bowVtx m 4)).1 = 3 * m + 3) := by
        rcases h34_2 with ⟨a, _⟩ | ⟨a, _⟩ | h | h <;>
          first | exact Or.inl h | exact Or.inr h | omega
      rcases h31 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h32 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> omega
    · have hp2 : (σ₂ (bowVtx m 2)).1 = 3 * m + 4 := by
        rcases h12_2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have h31 : ((σ₁ (bowVtx m 3)).1 = 3 * m + 1 ∧ (σ₁ (bowVtx m 4)).1 = 3 * m + 2) ∨
          ((σ₁ (bowVtx m 3)).1 = 3 * m + 2 ∧ (σ₁ (bowVtx m 4)).1 = 3 * m + 1) := by
        rcases h34_1 with h | h | ⟨a, _⟩ | ⟨a, _⟩ <;>
          first | exact Or.inl h | exact Or.inr h | omega
      have h32 : ((σ₂ (bowVtx m 3)).1 = 3 * m + 1 ∧ (σ₂ (bowVtx m 4)).1 = 3 * m + 2) ∨
          ((σ₂ (bowVtx m 3)).1 = 3 * m + 2 ∧ (σ₂ (bowVtx m 4)).1 = 3 * m + 1) := by
        rcases h34_2 with h | h | ⟨a, _⟩ | ⟨a, _⟩ <;>
          first | exact Or.inl h | exact Or.inr h | omega
      rcases h31 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h32 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> omega
    · have hp2 : (σ₂ (bowVtx m 2)).1 = 3 * m + 3 := by
        rcases h12_2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
      have h31 : ((σ₁ (bowVtx m 3)).1 = 3 * m + 1 ∧ (σ₁ (bowVtx m 4)).1 = 3 * m + 2) ∨
          ((σ₁ (bowVtx m 3)).1 = 3 * m + 2 ∧ (σ₁ (bowVtx m 4)).1 = 3 * m + 1) := by
        rcases h34_1 with h | h | ⟨a, _⟩ | ⟨a, _⟩ <;>
          first | exact Or.inl h | exact Or.inr h | omega
      have h32 : ((σ₂ (bowVtx m 3)).1 = 3 * m + 1 ∧ (σ₂ (bowVtx m 4)).1 = 3 * m + 2) ∨
          ((σ₂ (bowVtx m 3)).1 = 3 * m + 2 ∧ (σ₂ (bowVtx m 4)).1 = 3 * m + 1) := by
        rcases h34_2 with h | h | ⟨a, _⟩ | ⟨a, _⟩ <;>
          first | exact Or.inl h | exact Or.inr h | omega
      rcases h31 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h32 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> omega
  ext u
  by_cases hu : u.1 < 3 * m
  · let i : Fin m := ⟨u.1 / 3, by omega⟩
    let r : Fin 3 := ⟨u.1 % 3, by omega⟩
    have hu_eq : u = ⟨3 * i.1 + r.1, by omega⟩ := Fin.ext (by simp [i, r]; omega)
    have hτi : (σ₁ ⟨3 * i.1, by omega⟩).1 / 3 = (σ₂ ⟨3 * i.1, by omega⟩).1 / 3 :=
      congrArg Fin.val (Equiv.congr_fun hτ i)
    have hdiv1 : (σ₁ u).1 / 3 = (σ₁ ⟨3 * i.1, by omega⟩).1 / 3 :=
      hblock σ₁ u ⟨3 * i.1, by omega⟩ hu (by dsimp; omega) (by simp [i])
    have hdiv2 : (σ₂ u).1 / 3 = (σ₂ ⟨3 * i.1, by omega⟩).1 / 3 :=
      hblock σ₂ u ⟨3 * i.1, by omega⟩ hu (by dsimp; omega) (by simp [i])
    have hρir : (σ₁ ⟨3 * i.1 + r.1, by omega⟩).1 % 3 = (σ₂ ⟨3 * i.1 + r.1, by omega⟩).1 % 3 :=
      congrArg Fin.val (Equiv.congr_fun (congrFun hρ i) r)
    rw [← hu_eq] at hρir
    omega
  · have hmem : u = bowVtx m 0 ∨ u = bowVtx m 1 ∨ u = bowVtx m 2 ∨ u = bowVtx m 3 ∨
        u = bowVtx m 4 := by
      simp only [Fin.ext_iff, bowVtx]; omega
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · rw [hfix0 σ₁, hfix0 σ₂]
    · exact hp1_eq
    · exact hbow_eq.1
    · exact hbow_eq.2.1
    · exact hbow_eq.2.2

private lemma bowtiePlusTrianglesGraph_edge_in_triangle (m : ℕ) :
    ∀ u v : Fin (3 * m + 5), (bowtiePlusTrianglesGraph m).Adj u v →
      ∃ w : Fin (3 * m + 5),
        (bowtiePlusTrianglesGraph m).Adj u w ∧ (bowtiePlusTrianglesGraph m).Adj v w := by
  intro u v huv
  rcases huv with ⟨hu, hv, hd, hne⟩ | ⟨hu, hv, hne, hwing⟩
  · have hne' : u.1 ≠ v.1 := Fin.val_ne_of_ne hne
    refine ⟨⟨3 * (u.1 / 3) + (3 - u.1 % 3 - v.1 % 3), by omega⟩, ?_, ?_⟩
    · exact Or.inl ⟨hu, by dsimp; omega, by dsimp; omega, fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact Or.inl ⟨hv, by dsimp; omega, by dsimp; omega, fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega⟩
  · have hne' : u.1 ≠ v.1 := Fin.val_ne_of_ne hne
    by_cases hle2 : u.1 ≤ 3 * m + 2 ∧ v.1 ≤ 3 * m + 2
    · by_cases hu0 : u.1 = 3 * m
      · by_cases hv1 : v.1 = 3 * m + 1
        · exact ⟨⟨3 * m + 2, by omega⟩,
            Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inl hu0⟩,
            Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega,
              Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp; omega⟩))⟩⟩
        · exact ⟨⟨3 * m + 1, by omega⟩,
            Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inl hu0⟩,
            Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega,
              Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp; omega⟩))⟩⟩
      · by_cases hv0 : v.1 = 3 * m
        · by_cases hu1 : u.1 = 3 * m + 1
          · exact ⟨⟨3 * m + 2, by omega⟩,
              Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega,
                Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp; omega⟩))⟩,
              Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inl hv0⟩⟩
          · exact ⟨⟨3 * m + 1, by omega⟩,
              Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega,
                Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp; omega⟩))⟩,
              Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inl hv0⟩⟩
        · exact ⟨⟨3 * m, by omega⟩,
            Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inr (Or.inl rfl)⟩,
            Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inr (Or.inl rfl)⟩⟩
    · by_cases hu0 : u.1 = 3 * m
      · by_cases hv3 : v.1 = 3 * m + 3
        · exact ⟨⟨3 * m + 4, by omega⟩,
            Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inl hu0⟩,
            Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega,
              Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp; omega⟩))⟩⟩
        · exact ⟨⟨3 * m + 3, by omega⟩,
            Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inl hu0⟩,
            Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega,
              Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp; omega⟩))⟩⟩
      · by_cases hv0 : v.1 = 3 * m
        · by_cases hu3 : u.1 = 3 * m + 3
          · exact ⟨⟨3 * m + 4, by omega⟩,
              Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega,
                Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp; omega⟩))⟩,
              Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inl hv0⟩⟩
          · exact ⟨⟨3 * m + 3, by omega⟩,
              Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega,
                Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp; omega⟩))⟩,
              Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inl hv0⟩⟩
        · exact ⟨⟨3 * m, by omega⟩,
            Or.inr ⟨hu, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inr (Or.inl rfl)⟩,
            Or.inr ⟨hv, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inr (Or.inl rfl)⟩⟩

private lemma bowtiePlusTrianglesGraph_vtx_in_triangle (m : ℕ) :
    ∀ u : Fin (3 * m + 5), inTriangle (bowtiePlusTrianglesGraph m) u := by
  intro u
  by_cases hu : u.1 < 3 * m
  · let b := 3 * (u.1 / 3)
    by_cases hmod0 : u.1 % 3 = 0
    · exact ⟨⟨b + 1, by omega⟩, ⟨b + 2, by omega⟩,
        Or.inl ⟨hu, by dsimp [b]; omega, by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
        Or.inl ⟨hu, by dsimp [b]; omega, by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
        Or.inl ⟨by dsimp [b]; omega, by dsimp [b]; omega, by dsimp [b]; omega,
          by simp [Fin.ext_iff, b]⟩⟩
    · by_cases hmod1 : u.1 % 3 = 1
      · exact ⟨⟨b, by omega⟩, ⟨b + 2, by omega⟩,
          Or.inl ⟨hu, by dsimp [b]; omega, by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
          Or.inl ⟨hu, by dsimp [b]; omega, by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
          Or.inl ⟨by dsimp [b]; omega, by dsimp [b]; omega, by dsimp [b]; omega,
            by simp [Fin.ext_iff, b]⟩⟩
      · exact ⟨⟨b, by omega⟩, ⟨b + 1, by omega⟩,
          Or.inl ⟨hu, by dsimp [b]; omega, by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
          Or.inl ⟨hu, by dsimp [b]; omega, by dsimp [b]; omega, by simp [Fin.ext_iff, b]; omega⟩,
          Or.inl ⟨by dsimp [b]; omega, by dsimp [b]; omega, by dsimp [b]; omega,
            by simp [Fin.ext_iff, b]⟩⟩
  · by_cases h0 : u.1 = 3 * m
    · exact ⟨⟨3 * m + 1, by omega⟩, ⟨3 * m + 2, by omega⟩,
        Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inl h0⟩,
        Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inl h0⟩,
        Or.inr ⟨by dsimp; omega, by dsimp; omega, by simp [Fin.ext_iff],
          Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))⟩⟩
    · by_cases h1 : u.1 = 3 * m + 1
      · exact ⟨⟨3 * m, by omega⟩, ⟨3 * m + 2, by omega⟩,
          Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega, Or.inr (Or.inl rfl)⟩,
          Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega,
            Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp; omega⟩))⟩,
          Or.inr ⟨by dsimp; omega, by dsimp; omega, by simp [Fin.ext_iff], Or.inl rfl⟩⟩
      · by_cases h2 : u.1 = 3 * m + 2
        · exact ⟨⟨3 * m, by omega⟩, ⟨3 * m + 1, by omega⟩,
            Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega,
              Or.inr (Or.inl rfl)⟩,
            Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega,
              Or.inr (Or.inr (Or.inl ⟨by omega, by dsimp; omega⟩))⟩,
            Or.inr ⟨by dsimp; omega, by dsimp; omega, by simp [Fin.ext_iff], Or.inl rfl⟩⟩
        · by_cases h3 : u.1 = 3 * m + 3
          · exact ⟨⟨3 * m, by omega⟩, ⟨3 * m + 4, by omega⟩,
              Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega,
                Or.inr (Or.inl rfl)⟩,
              Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega,
                Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp; omega⟩))⟩,
              Or.inr ⟨by dsimp; omega, by dsimp; omega, by simp [Fin.ext_iff], Or.inl rfl⟩⟩
          · exact ⟨⟨3 * m, by omega⟩, ⟨3 * m + 3, by omega⟩,
              Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega,
                Or.inr (Or.inl rfl)⟩,
              Or.inr ⟨by omega, by dsimp; omega, by simp [Fin.ext_iff]; omega,
                Or.inr (Or.inr (Or.inr ⟨by omega, by dsimp; omega⟩))⟩,
              Or.inr ⟨by dsimp; omega, by dsimp; omega, by simp [Fin.ext_iff], Or.inl rfl⟩⟩

private lemma bowtiePlusTrianglesGraph_missingOne_le (m : ℕ) :
    (missingTriangles (bowtiePlusTrianglesGraph m) 1).card ≤ 4 := by
  let T4 : Finset (Finset (Fin (3 * m + 5))) :=
    {{bowVtx m 0, bowVtx m 1, bowVtx m 3}, {bowVtx m 0, bowVtx m 1, bowVtx m 4},
     {bowVtx m 0, bowVtx m 2, bowVtx m 3}, {bowVtx m 0, bowVtx m 2, bowVtx m 4}}
  have hsub : missingTriangles (bowtiePlusTrianglesGraph m) 1 ⊆ T4 := by
    intro s hs
    rcases mem_missingTriangles_iff.mp hs with ⟨hs3, _, hmiss1⟩
    obtain ⟨a, b, c, rfl, hab, hac, hbc, h1, h2, hnot⟩ :=
      exists_wedge_of_card_missingOne hs3 hmiss1
    rcases h1 with ⟨ha, hb, hd1, _⟩ | ⟨ha, hb, _, hw1⟩
    · rcases h2 with ⟨_, hc, hd2, _⟩ | ⟨hb', _, _, _⟩
      · exact absurd (Or.inl ⟨ha, hc, hd1.trans hd2, hac⟩) hnot
      · omega
    · rcases h2 with ⟨hb', _, _, _⟩ | ⟨_, hc, _, hw2⟩
      · omega
      · have hnotw : ¬(a.1 = 3 * m ∨ c.1 = 3 * m ∨
            (a.1 ≤ 3 * m + 2 ∧ c.1 ≤ 3 * m + 2) ∨
            (3 * m + 3 ≤ a.1 ∧ 3 * m + 3 ≤ c.1)) :=
          fun h ↦ hnot (Or.inr ⟨ha, hc, hac, h⟩)
        have hb0 : b = bowVtx m 0 := Fin.ext (by dsimp [bowVtx]; omega)
        have ha_cases : a = bowVtx m 1 ∨ a = bowVtx m 2 ∨ a = bowVtx m 3 ∨ a = bowVtx m 4 := by
          simp only [Fin.ext_iff, bowVtx]
          omega
        have hc_cases : c = bowVtx m 1 ∨ c = bowVtx m 2 ∨ c = bowVtx m 3 ∨ c = bowVtx m 4 := by
          simp only [Fin.ext_iff, bowVtx]
          omega
        rw [hb0]
        simp only [T4, Finset.mem_insert, Finset.mem_singleton]
        rcases ha_cases with rfl | rfl | rfl | rfl <;>
          rcases hc_cases with rfl | rfl | rfl | rfl
        · exfalso; exact hnotw (by dsimp [bowVtx]; omega)
        · exfalso; exact hnotw (by dsimp [bowVtx]; omega)
        · left; exact Finset.insert_comm (bowVtx m 1) (bowVtx m 0) {bowVtx m 3}
        · right; left; exact Finset.insert_comm (bowVtx m 1) (bowVtx m 0) {bowVtx m 4}
        · exfalso; exact hnotw (by dsimp [bowVtx]; omega)
        · exfalso; exact hnotw (by dsimp [bowVtx]; omega)
        · right; right; left; exact Finset.insert_comm (bowVtx m 2) (bowVtx m 0) {bowVtx m 3}
        · right; right; right; exact Finset.insert_comm (bowVtx m 2) (bowVtx m 0) {bowVtx m 4}
        · left; rw [Finset.insert_comm, Finset.pair_comm]
        · right; right; left; rw [Finset.insert_comm, Finset.pair_comm]
        · exfalso; exact hnotw (by dsimp [bowVtx]; omega)
        · exfalso; exact hnotw (by dsimp [bowVtx]; omega)
        · right; left; rw [Finset.insert_comm, Finset.pair_comm]
        · right; right; right; rw [Finset.insert_comm, Finset.pair_comm]
        · exfalso; exact hnotw (by dsimp [bowVtx]; omega)
        · exfalso; exact hnotw (by dsimp [bowVtx]; omega)
  calc
    _ ≤ T4.card := Finset.card_le_card hsub
    _ ≤ 4 := by
      dsimp [T4]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)

/-- Lower bound for `(erdosRenyiMeasure (Fin n) p).real {G | triangleVertexCount G = 3 * k + 2}`
(`k ≥ 1`) from `k - 1` vertex-disjoint triangles plus a bowtie. -/
theorem erdosRenyiMeasure_triangleVertexCount_eq_three_mul_add_two_ge (n k : ℕ) (hk1 : 1 ≤ k)
    (_hk : 3 * k + 2 ≤ n) (p : unitInterval) :
    (n.descFactorial (3 * k + 2) : ℝ) /
      ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * 8) *
      (p : ℝ) ^ (3 * k + 3) * (1 - (p : ℝ)) ^ 4 *
      (1 - (p : ℝ) ^ 2) ^ (n * (3 * k + 3)) * (1 - (p : ℝ) ^ 3) ^ (n.choose 3) ≤
    (erdosRenyiMeasure (Fin n) p).real
      {G : SimpleGraph (Fin n) | triangleVertexCount G = 3 * k + 2} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hq : 3 * (m + 1) + 2 = 3 * m + 5 := by omega
  have he : 3 * (m + 1) + 3 = 3 * m + 6 := by omega
  have hm : m + 1 - 1 = m := by omega
  rw [hq, he, hm]
  have hD : 0 < 6 ^ m * m.factorial * 8 :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) m) (Nat.factorial_pos m)) (by decide)
  obtain ⟨enc, henc⟩ := bowtiePlusTrianglesGraph_aut_encode m
  have hα : Fintype.card (Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin 3)) × Fin 4 × Bool) ≤
      6 ^ m * m.factorial * 8 := by
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_bool]
    have h3 : (3 : ℕ).factorial = 6 := by decide
    rw [h3]
    linarith [mul_comm (m.factorial) (6 ^ m)]
  have hmain := erdosRenyiMeasure_triangleVertexCount_eq_ge_of_pattern
    (n := n) (D := 6 ^ m * m.factorial * 8) (k₁ := 4) (bowtiePlusTrianglesGraph m) p hD
    (bowtiePlusTrianglesGraph_edge_in_triangle m)
    (bowtiePlusTrianglesGraph_vtx_in_triangle m)
    enc henc hα (bowtiePlusTrianglesGraph_missingOne_le m)
  rw [edgeCount_bowtiePlusTrianglesGraph m] at hmain
  simpa [Nat.cast_mul, Nat.cast_pow] using hmain

end CaseTwoModThree

/-! ### 3. Unified Lower Bound Corollaries -/

section UnifiedLowerBound

/-- Unified lower bound for `(erdosRenyiMeasure (Fin n) p).real {G | triangleVertexCount G = q}`
valid for all `3 ≤ q ≤ n` and arbitrary `p : unitInterval`. -/
theorem erdosRenyiMeasure_triangleVertexCount_eq_ge_unified (n q : ℕ) (hq3 : 3 ≤ q) (hqn : q ≤ n)
    (p : unitInterval) :
    (1 / 2 : ℝ) * ((n.descFactorial q : ℝ) / ((6 : ℝ) ^ (q / 3) * ((q / 3).factorial : ℝ))) *
      (p : ℝ) ^ (q + 1) * (1 - (p : ℝ)) ^ 4 *
      (1 - (p : ℝ) ^ 2) ^ (n * (q + 1)) * (1 - (p : ℝ) ^ 3) ^ (n.choose 3) ≤
    (erdosRenyiMeasure (Fin n) p).real
      {G : SimpleGraph (Fin n) | triangleVertexCount G = q} := by
  obtain ⟨k, hk_def⟩ : ∃ k, q / 3 = k := ⟨q / 3, rfl⟩
  rw [hk_def]
  have hk1 : 1 ≤ k := by omega
  have hden_pos : (0 : ℝ) < (6 : ℝ) ^ k * (k.factorial : ℝ) :=
    mul_pos (pow_pos (by norm_num) k) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have h01_1 : 0 ≤ 1 - (p : ℝ) ∧ 1 - (p : ℝ) ≤ 1 := ⟨sub_nonneg.mpr p.2.2, sub_le_self 1 hp0⟩
  have h01_2 : 0 ≤ 1 - (p : ℝ) ^ 2 ∧ 1 - (p : ℝ) ^ 2 ≤ 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ hp0 p.2.2), sub_le_self 1 (pow_nonneg hp0 2)⟩
  have h01_3 : 0 ≤ 1 - (p : ℝ) ^ 3 := sub_nonneg.mpr (pow_le_one₀ hp0 p.2.2)
  have hfac_eq : (6 : ℝ) ^ k * (k.factorial : ℝ) =
      6 * (k : ℝ) * ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ)) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk1
    rw [hm, show m + 1 - 1 = m by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    ring
  have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hq : q = 3 * k := by omega
    rw [hq]
    have hbase := erdosRenyiMeasure_triangleVertexCount_eq_three_mul_ge n k (by omega) p
    refine le_trans ?_ hbase
    have hp_le : (p : ℝ) ^ (3 * k + 1) ≤ (p : ℝ) ^ (3 * k) :=
      pow_le_pow_of_le_one hp0 p.2.2 (Nat.le_succ _)
    have h1_le : (1 - (p : ℝ)) ^ 4 ≤ 1 := pow_le_one₀ h01_1.1 h01_1.2
    have h2_le : (1 - (p : ℝ) ^ 2) ^ (n * (3 * k + 1)) ≤ (1 - (p : ℝ) ^ 2) ^ (n * (3 * k)) :=
      pow_le_pow_of_le_one h01_2.1 h01_2.2 (Nat.mul_le_mul_left n (Nat.le_succ _))
    have hcomb : 0 ≤ (n.descFactorial (3 * k) : ℝ) / ((6 : ℝ) ^ k * (k.factorial : ℝ)) :=
      div_nonneg (Nat.cast_nonneg _) hden_pos.le
    have h1p0 : 0 ≤ 1 - (p : ℝ) := h01_1.1
    have h2p0 : 0 ≤ 1 - (p : ℝ) ^ 2 := h01_2.1
    calc
      (1 / 2 : ℝ) * ((n.descFactorial (3 * k) : ℝ) / ((6 : ℝ) ^ k * (k.factorial : ℝ))) *
          (p : ℝ) ^ (3 * k + 1) * (1 - (p : ℝ)) ^ 4 *
          (1 - (p : ℝ) ^ 2) ^ (n * (3 * k + 1)) * (1 - (p : ℝ) ^ 3) ^ (n.choose 3)
        ≤ 1 * ((n.descFactorial (3 * k) : ℝ) / ((6 : ℝ) ^ k * (k.factorial : ℝ))) *
          (p : ℝ) ^ (3 * k) * 1 *
          (1 - (p : ℝ) ^ 2) ^ (n * (3 * k)) * (1 - (p : ℝ) ^ 3) ^ (n.choose 3) := by
          gcongr
          norm_num
      _ = (n.descFactorial (3 * k) : ℝ) / ((6 : ℝ) ^ k * (k.factorial : ℝ)) *
          (p : ℝ) ^ (3 * k) * (1 - (p : ℝ) ^ 2) ^ (n * (3 * k)) *
          (1 - (p : ℝ) ^ 3) ^ (n.choose 3) := by ring
  · have hq : q = 3 * k + 1 := by omega
    rw [hq]
    have hbase :=
      erdosRenyiMeasure_triangleVertexCount_eq_three_mul_add_one_ge n k hk1 (by omega) p
    refine le_trans ?_ hbase
    have hsub_pos : (0 : ℝ) < (6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) :=
      mul_pos (pow_pos (by norm_num) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hpref : (1 / 2 : ℝ) *
        ((n.descFactorial (3 * k + 1) : ℝ) / ((6 : ℝ) ^ k * (k.factorial : ℝ))) ≤
        (n.descFactorial (3 * k + 1) : ℝ) /
          ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * 4) := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [hfac_eq]
      have h1 : (1 / 2 : ℝ) * ((n.descFactorial (3 * k + 1) : ℝ) /
          (6 * (k : ℝ) * ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ)))) =
          ((n.descFactorial (3 * k + 1) : ℝ) / ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ))) *
            (1 / (12 * (k : ℝ))) := by ring
      have h2 : (n.descFactorial (3 * k + 1) : ℝ) /
          ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * 4) =
          ((n.descFactorial (3 * k + 1) : ℝ) / ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ))) *
            (1 / 4) := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hsub_pos.le)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1_le : (1 - (p : ℝ)) ^ 4 ≤ (1 - (p : ℝ)) ^ 2 :=
      pow_le_pow_of_le_one h01_1.1 h01_1.2 (by decide)
    have h1p0 : 0 ≤ 1 - (p : ℝ) := h01_1.1
    have h2p0 : 0 ≤ 1 - (p : ℝ) ^ 2 := h01_2.1
    have h3k2 : 3 * k + 1 + 1 = 3 * k + 2 := by omega
    rw [h3k2]
    gcongr
  · have hq : q = 3 * k + 2 := by omega
    rw [hq]
    have hbase :=
      erdosRenyiMeasure_triangleVertexCount_eq_three_mul_add_two_ge n k hk1 (by omega) p
    refine le_trans ?_ hbase
    have hsub_pos : (0 : ℝ) < (6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) :=
      mul_pos (pow_pos (by norm_num) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hpref : (1 / 2 : ℝ) *
        ((n.descFactorial (3 * k + 2) : ℝ) / ((6 : ℝ) ^ k * (k.factorial : ℝ))) ≤
        (n.descFactorial (3 * k + 2) : ℝ) /
          ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * 8) := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      rw [hfac_eq]
      have h1 : (1 / 2 : ℝ) * ((n.descFactorial (3 * k + 2) : ℝ) /
          (6 * (k : ℝ) * ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ)))) =
          ((n.descFactorial (3 * k + 2) : ℝ) / ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ))) *
            (1 / (12 * (k : ℝ))) := by ring
      have h2 : (n.descFactorial (3 * k + 2) : ℝ) /
          ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * 8) =
          ((n.descFactorial (3 * k + 2) : ℝ) / ((6 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ))) *
            (1 / 8) := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hsub_pos.le)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1p0 : 0 ≤ 1 - (p : ℝ) := h01_1.1
    have h2p0 : 0 ≤ 1 - (p : ℝ) ^ 2 := h01_2.1
    have h3k3 : 3 * k + 2 + 1 = 3 * k + 3 := by omega
    rw [h3k3]
    gcongr

/-- Unified lower bound for `(erdosRenyiMeasure (Fin n) p).real {G | q ≤ triangleVertexCount G}`
valid for all `3 ≤ q ≤ n` and arbitrary `p : unitInterval`. -/
theorem erdosRenyiMeasure_triangleVertexCount_ge_unified (n q : ℕ) (hq3 : 3 ≤ q) (hqn : q ≤ n)
    (p : unitInterval) :
    (1 / 2 : ℝ) * ((n.descFactorial q : ℝ) / ((6 : ℝ) ^ (q / 3) * ((q / 3).factorial : ℝ))) *
      (p : ℝ) ^ (q + 1) * (1 - (p : ℝ)) ^ 4 *
      (1 - (p : ℝ) ^ 2) ^ (n * (q + 1)) * (1 - (p : ℝ) ^ 3) ^ (n.choose 3) ≤
    (erdosRenyiMeasure (Fin n) p).real
      {G : SimpleGraph (Fin n) | q ≤ triangleVertexCount G} :=
  (erdosRenyiMeasure_triangleVertexCount_eq_ge_unified n q hq3 hqn p).trans
    (measureReal_mono fun _ hG ↦ le_of_eq hG.symm)

end UnifiedLowerBound

end Papers.arxiv_2406_17390
