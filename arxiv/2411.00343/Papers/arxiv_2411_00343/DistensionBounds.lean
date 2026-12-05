module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Distel, Kevin Hendrey, Nikolai Karol,
   David R. Wood, Jung Hon Yip, "Treewidth 2 in the Planar Graph Product Structure Theorem",
   arXiv:2411.00343 (arXiv:2411.00343v3), https://arxiv.org/abs/2411.00343v3, DOI:
   https://doi.org/10.46298/dmtcs.14785. Original paper copyright (c) 2025 Marc Distel, Kevin
   Hendrey, Nikolai Karol, David R. Wood, Jung Hon Yip, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2411_00343.PartitionDefs
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth

import PaperLib.Combinatorics.GraphMinor.TreeAttachment

/-!
# Treewidth and Pathwidth Bounds for Graph Distensions and Fans

This module formalizes Lemma 12 and the preceding width
analysis for fans and iterated distensions from Section 4 of `arXiv:2411.00343v3`:

1. **Treewidth and pathwidth under distension**: for any finite graph $G$ and any distension
   $\widehat{G}$ of $G$,
   $$\mathrm{tw}(\widehat{G}) \le \max\{\mathrm{tw}(G), 3\}
     \quad\text{and}\quad
     \mathrm{pw}(\widehat{G}) \le \mathrm{pw}(G) + 2.$$
2. **Width bounds for fans and iterated distensions**: every finite fan $F$ satisfies
   $\mathrm{tw}(F) \le \mathrm{pw}(F) \le 2$, so any distension $G$ of a distension $J$ of $F$
   satisfies $\mathrm{tw}(G) \le 3$ and $\mathrm{pw}(G) \le 6$.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 4 (`main.tex:314-331`):
  - Fan and iterated-distension width remarks (`main.tex:314`): `pathwidth_le_one_of_isPathGraph`,
    `IsFanWithCenter.pathwidth_le_two`, `IsFanWithCenter.treewidth_le_two`,
    `IsFan.pathwidth_le_two`, `IsFan.treewidth_le_two`,
    `treewidth_and_pathwidth_of_iterated_distension_of_isFan`,
    `treewidth_and_pathwidth_iterated_tDistension_fanGraph`.
  - `\label{TreewidthPathwidthBounds}` (Lemma 12, `main.tex:316-331`):
    `treewidth_distension_le`, `pathwidth_distension_le`, `IsDistension.treewidth_le`,
    `IsDistension.pathwidth_le`, `IsDistension.treewidth_and_pathwidth_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_00343

open SimpleGraph

/-! ### 1. One-Edge Path Attachment and Width Step Lemmas -/

/-- Auxiliary graph obtained from `H` by attaching an `m`-vertex path complete to `{v₀, w₀}`. -/
private def attachEdgePath {U : Type*} (H : SimpleGraph U) (v₀ w₀ : U) (m : ℕ) :
    SimpleGraph (U ⊕ Fin m) where
  Adj
    | .inl x, .inl y => H.Adj x y
    | .inl x, .inr _ => x = v₀ ∨ x = w₀
    | .inr _, .inl y => y = v₀ ∨ y = w₀
    | .inr i, .inr j => (pathGraph m).Adj i j
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | i) h
    · exact H.loopless.irrefl x h
    · exact (pathGraph m).loopless.irrefl i h⟩

/-- Bag family on `Fin r ⊕ Fin m` extending `X` by bags along the attached `m`-vertex path. -/
private def attachTreeBag {U : Type*} {r m : ℕ} (X : Fin r → Set U) (v₀ w₀ : U) :
    Fin r ⊕ Fin m → Set (U ⊕ Fin m)
  | .inl x => Sum.inl '' X x
  | .inr j =>
      insert (.inl v₀) (insert (.inl w₀) (insert (.inr j)
        (if h : j.val + 1 < m then {.inr ⟨j.val + 1, h⟩} else ∅)))

private theorem mem_attachTreeBag_inl_inl {U : Type*} {r m : ℕ} {X : Fin r → Set U}
    {v₀ w₀ u : U} {x : Fin r} :
    Sum.inl u ∈ attachTreeBag (m := m) X v₀ w₀ (.inl x) ↔ u ∈ X x := by
  simp [attachTreeBag]

private theorem mem_attachTreeBag_inl_inr {U : Type*} {r m : ℕ} {X : Fin r → Set U}
    {v₀ w₀ u : U} {j : Fin m} :
    Sum.inl u ∈ attachTreeBag X v₀ w₀ (.inr j) ↔ u = v₀ ∨ u = w₀ := by
  dsimp [attachTreeBag]
  split_ifs <;> simp

private theorem mem_attachTreeBag_inr_inl {U : Type*} {r m : ℕ} {X : Fin r → Set U}
    {v₀ w₀ : U} {i : Fin m} {x : Fin r} :
    Sum.inr i ∉ attachTreeBag X v₀ w₀ (.inl x) := by
  simp [attachTreeBag]

private theorem mem_attachTreeBag_inr_inr {U : Type*} {r m : ℕ} {X : Fin r → Set U}
    {v₀ w₀ : U} {i j : Fin m} :
    Sum.inr i ∈ attachTreeBag X v₀ w₀ (.inr j) ↔ i.val = j.val ∨ i.val = j.val + 1 := by
  dsimp [attachTreeBag]
  split_ifs with hlt
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, reduceCtorEq, false_or,
      Fin.ext_iff]
  · simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, Sum.inr.injEq, reduceCtorEq, or_false,
      false_or, Fin.ext_iff]
    exact ⟨Or.inl, fun h ↦ h.elim id (fun h2 ↦ absurd (h2 ▸ i.isLt) hlt)⟩

private theorem finite_and_ncard_attachTreeBag_inr {U : Type*} {r m : ℕ} (X : Fin r → Set U)
    (v₀ w₀ : U) (j : Fin m) :
    (attachTreeBag X v₀ w₀ (.inr j)).Finite ∧ (attachTreeBag X v₀ w₀ (.inr j)).ncard ≤ 4 := by
  dsimp [attachTreeBag]
  split_ifs with hlt
  · refine ⟨Set.toFinite _, ?_⟩
    have h1 := Set.ncard_insert_le (Sum.inl v₀ : U ⊕ Fin m)
      (insert (.inl w₀) (insert (.inr j) {.inr ⟨j.val + 1, hlt⟩}))
    have h2 := Set.ncard_insert_le (Sum.inl w₀ : U ⊕ Fin m)
      (insert (.inr j) {.inr ⟨j.val + 1, hlt⟩})
    have h3 := Set.ncard_insert_le (Sum.inr j : U ⊕ Fin m) {.inr ⟨j.val + 1, hlt⟩}
    rw [Set.ncard_singleton] at h3
    omega
  · refine ⟨Set.toFinite _, ?_⟩
    have h1 := Set.ncard_insert_le (Sum.inl v₀ : U ⊕ Fin m) (insert (.inl w₀) (insert (.inr j) ∅))
    have h2 := Set.ncard_insert_le (Sum.inl w₀ : U ⊕ Fin m) (insert (.inr j) ∅)
    have h3 := Set.ncard_insert_le (Sum.inr j : U ⊕ Fin m) ∅
    rw [Set.ncard_empty] at h3
    omega

/-- Attaching an `m`-vertex path across an existing edge `v₀ w₀` of `H` preserves
`HasTreewidthLe K` whenever `3 ≤ K` and `1 ≤ m`. -/
private theorem hasTreewidthLe_attachEdgePath {U : Type*} {H : SimpleGraph U} {v₀ w₀ : U}
    (hvw : H.Adj v₀ w₀) {m K : ℕ} (hm : 1 ≤ m) (hK : 3 ≤ K) (hH : H.HasTreewidthLe K) :
    (attachEdgePath H v₀ w₀ m).HasTreewidthLe K := by
  obtain ⟨r, T, X, hTD, hbags⟩ := hH
  obtain ⟨x₀, hv₀, hw₀⟩ := hTD.exists_bag_of_adj hvw
  let j₀ : Fin m := ⟨0, hm⟩
  apply HasTreewidthLe.of_finite (T := attachTree T (pathGraph m) x₀ j₀)
    (X := attachTreeBag X v₀ w₀)
  refine ⟨⟨isTree_attachTree hTD.isTree (isTree_pathGraph.mpr (by omega)) x₀ j₀, ?_, ?_, ?_⟩, ?_⟩
  · ext (u | i)
    · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨x, hx⟩ := hTD.exists_mem_of_vertex u
      exact ⟨.inl x, mem_attachTreeBag_inl_inl.mpr hx⟩
    · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨.inr i, mem_attachTreeBag_inr_inr.mpr (Or.inl rfl)⟩
  · rintro (u₁ | i₁) (u₂ | i₂) hadj
    · obtain ⟨x, hx₁, hx₂⟩ := hTD.exists_bag_of_adj hadj
      exact ⟨.inl x, mem_attachTreeBag_inl_inl.mpr hx₁, mem_attachTreeBag_inl_inl.mpr hx₂⟩
    · exact ⟨.inr i₂, mem_attachTreeBag_inl_inr.mpr hadj,
        mem_attachTreeBag_inr_inr.mpr (Or.inl rfl)⟩
    · exact ⟨.inr i₁, mem_attachTreeBag_inr_inr.mpr (Or.inl rfl),
        mem_attachTreeBag_inl_inr.mpr hadj⟩
    · rcases pathGraph_adj.mp hadj with h12 | h21
      · exact ⟨.inr i₁, mem_attachTreeBag_inr_inr.mpr (Or.inl rfl),
          mem_attachTreeBag_inr_inr.mpr (Or.inr h12.symm)⟩
      · exact ⟨.inr i₂, mem_attachTreeBag_inr_inr.mpr (Or.inr h21.symm),
          mem_attachTreeBag_inr_inr.mpr (Or.inl rfl)⟩
  · rintro (u | i)
    · rw [preconnected_induce_attachTree_iff]
      have hL : Sum.inl ⁻¹' {z : Fin r ⊕ Fin m | Sum.inl u ∈ attachTreeBag X v₀ w₀ z} =
          {x : Fin r | u ∈ X x} := by
        ext x; simp [attachTreeBag]
      have hR : Sum.inr ⁻¹' {z : Fin r ⊕ Fin m | Sum.inl u ∈ attachTreeBag X v₀ w₀ z} =
          {j : Fin m | u = v₀ ∨ u = w₀} :=
        Set.ext fun _ ↦ mem_attachTreeBag_inl_inr (X := X)
      rw [hL, hR]
      refine ⟨hTD.preconnected_fiber u, ?_, fun _ ⟨_, huv⟩ ↦ ?_⟩
      · rw [preconnected_induce_pathGraph_iff]
        exact fun _ _ _ _ _ ha _ ↦ ha
      · exact ⟨(mem_attachTreeBag_inl_inl (v₀ := v₀) (w₀ := w₀)).mpr
          (huv.elim (· ▸ hv₀) (· ▸ hw₀)), (mem_attachTreeBag_inl_inr (X := X)).mpr huv⟩
    · rw [preconnected_induce_attachTree_iff]
      have hL : Sum.inl ⁻¹' {z : Fin r ⊕ Fin m | Sum.inr i ∈ attachTreeBag X v₀ w₀ z} = ∅ := by
        ext x; simp [mem_attachTreeBag_inr_inl]
      rw [hL]
      refine ⟨Preconnected.of_subsingleton, ?_, fun ⟨_, hx⟩ _ ↦ hx.elim⟩
      rw [preconnected_induce_pathGraph_iff]
      intro a b c hab hbc ha hc
      have ha' := (mem_attachTreeBag_inr_inr (X := X) (v₀ := v₀) (w₀ := w₀)).mp ha
      have hc' := (mem_attachTreeBag_inr_inr (X := X) (v₀ := v₀) (w₀ := w₀)).mp hc
      have hab' := Fin.le_def.mp hab
      have hbc' := Fin.le_def.mp hbc
      exact (mem_attachTreeBag_inr_inr (X := X) (v₀ := v₀) (w₀ := w₀)).mpr (by omega)
  · rintro (x | j)
    · exact ⟨(hbags x).1.image Sum.inl,
        (Set.ncard_image_of_injective _ Sum.inl_injective).symm ▸ (hbags x).2⟩
    · obtain ⟨hfin, hle⟩ := finite_and_ncard_attachTreeBag_inr X v₀ w₀ j
      exact ⟨hfin, hle.trans (by omega)⟩

/-- Inductive invariant for the pathwidth bound: a path decomposition of `H` of width at most
`k + 2` in which every edge of the base graph `G` is still covered by a bag of size at most
`k + 1`. -/
private def HasAnchoredPathDecomp {V U : Type*} (G : SimpleGraph V) (H : SimpleGraph U)
    (base : V → U) (k : ℕ) : Prop :=
  ∃ (L : ℕ) (X : Fin L → Set U),
    H.IsPathDecomposition X ∧
    (∀ idx : Fin L, (X idx).Finite ∧ (X idx).ncard ≤ k + 3) ∧
    (∀ u w : V, G.Adj u w →
      ∃ idx : Fin L, base u ∈ X idx ∧ base w ∈ X idx ∧ (X idx).ncard ≤ k + 1)

private theorem hasAnchoredPathDecomp_self {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hG : G.HasPathwidthLe k) : HasAnchoredPathDecomp G G id k := by
  obtain ⟨L, X, hPD, hbags⟩ := hG
  refine ⟨L, X, hPD, fun idx ↦ ⟨(hbags idx).1, (hbags idx).2.trans (by omega)⟩,
    fun u w hadj ↦ ?_⟩
  obtain ⟨idx, hu, hw⟩ := hPD.exists_bag_of_adj hadj
  exact ⟨idx, hu, hw, (hbags idx).2⟩

private theorem HasAnchoredPathDecomp.hasPathwidthLe {V U : Type*} {G : SimpleGraph V}
    {H : SimpleGraph U} {base : V → U} {k : ℕ} (h : HasAnchoredPathDecomp G H base k) :
    H.HasPathwidthLe (k + 2) := by
  obtain ⟨L, X, hPD, hbags, _⟩ := h
  exact ⟨L, X, hPD, hbags⟩

private theorem HasAnchoredPathDecomp.of_iso {V U₁ U₂ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} {base₁ : V → U₁} {base₂ : V → U₂} {k : ℕ}
    (h : HasAnchoredPathDecomp G H₁ base₁ k) (φ : H₁ ≃g H₂) (hbase : ∀ v, φ (base₁ v) = base₂ v) :
    HasAnchoredPathDecomp G H₂ base₂ k := by
  obtain ⟨L, X, hPD, hbags, hanc⟩ := h
  refine ⟨L, fun idx ↦ φ '' X idx, ⟨hPD.one_le, ?_, ?_, ?_⟩, ?_, ?_⟩
  · ext y; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨idx, hidx⟩ := hPD.exists_mem_of_vertex (φ.symm y)
    exact ⟨idx, φ.symm y, hidx, φ.apply_symm_apply y⟩
  · intro x y hadj
    obtain ⟨idx, hx, hy⟩ := hPD.exists_bag_of_adj (φ.symm.map_adj_iff.mpr hadj)
    exact ⟨idx, ⟨φ.symm x, hx, φ.apply_symm_apply x⟩, ⟨φ.symm y, hy, φ.apply_symm_apply y⟩⟩
  · rintro a b c hab hbc _ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
    have hx_eq : x₁ = x₂ := φ.injective heq.symm
    exact ⟨x₁, hPD.inter_subset_of_le hab hbc ⟨hx₁, hx_eq ▸ hx₂⟩, rfl⟩
  · intro idx
    exact ⟨(hbags idx).1.image φ,
      (Set.ncard_image_of_injective _ φ.injective).symm ▸ (hbags idx).2⟩
  · intro u w hadj
    obtain ⟨idx, hu, hw, hcard⟩ := hanc u w hadj
    exact ⟨idx, ⟨base₁ u, hu, hbase u⟩, ⟨base₁ w, hw, hbase w⟩,
      (Set.ncard_image_of_injective _ φ.injective).symm ▸ hcard⟩

/-- Monotone projection from `Fin (L + m)` onto `Fin L` collapsing the `m` spliced indices
`i₀ + 1, ..., i₀ + m` onto `i₀`. -/
private def spliceProj {L m : ℕ} (i₀ : Fin L) (idx : Fin (L + m)) : Fin L :=
  if h₁ : idx.val ≤ i₀.val then ⟨idx.val, lt_of_le_of_lt h₁ i₀.isLt⟩
  else if h₂ : idx.val ≤ i₀.val + m then i₀
  else ⟨idx.val - m, by omega⟩

private theorem spliceProj_mono {L m : ℕ} (i₀ : Fin L) : Monotone (spliceProj (m := m) i₀) := by
  intro a b hab
  have hab' := Fin.le_def.mp hab
  dsimp [spliceProj]
  split_ifs with ha1 hb1 hb2 ha2 hb1' hb2' <;> simp only [Fin.le_def] <;> omega

/-- Bag sequence on `Fin (L + m)` splicing `m` path-covering extensions of `X i₀` right after
index `i₀`. -/
private def spliceBag {U : Type*} {L m : ℕ} (X : Fin L → Set U) (i₀ : Fin L)
    (idx : Fin (L + m)) : Set (U ⊕ Fin m) :=
  if h : i₀.val < idx.val ∧ idx.val ≤ i₀.val + m then
    let j : Fin m := ⟨idx.val - (i₀.val + 1), by omega⟩
    (Sum.inl '' X i₀) ∪ insert (.inr j)
      (if hj : j.val + 1 < m then {.inr ⟨j.val + 1, hj⟩} else ∅)
  else
    Sum.inl '' X (spliceProj i₀ idx)

private theorem mem_spliceBag_inl {U : Type*} {L m : ℕ} {X : Fin L → Set U} {i₀ : Fin L}
    {idx : Fin (L + m)} {u : U} :
    Sum.inl u ∈ spliceBag (m := m) X i₀ idx ↔ u ∈ X (spliceProj i₀ idx) := by
  dsimp [spliceBag]
  split_ifs with h hj
  · have hproj : spliceProj (m := m) i₀ idx = i₀ := by
      dsimp [spliceProj]; split_ifs <;> omega
    rw [hproj]
    simp
  · have hproj : spliceProj (m := m) i₀ idx = i₀ := by
      dsimp [spliceProj]; split_ifs <;> omega
    rw [hproj]
    simp
  · simp

private theorem mem_spliceBag_inr {U : Type*} {L m : ℕ} {X : Fin L → Set U} {i₀ : Fin L}
    {idx : Fin (L + m)} {i : Fin m} :
    Sum.inr i ∈ spliceBag X i₀ idx ↔
      (0 < i.val ∧ idx.val = i₀.val + i.val) ∨ idx.val = i₀.val + i.val + 1 := by
  dsimp [spliceBag]
  split_ifs with h hj
  · simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
      Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, false_or, Fin.ext_iff]
    omega
  · simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
      Set.mem_insert_iff, Set.mem_empty_iff_false, Sum.inr.injEq, or_false, false_or, Fin.ext_iff]
    have hi : i.val < m := i.isLt
    omega
  · simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
    have hi : i.val < m := i.isLt
    omega

/-- Splicing an `m`-vertex path across `base v` and `base w` preserves `HasAnchoredPathDecomp`. -/
private theorem HasAnchoredPathDecomp.attachEdgePath_step {V U : Type*} {G : SimpleGraph V}
    {H : SimpleGraph U} {base : V → U} {k : ℕ} (h : HasAnchoredPathDecomp G H base k)
    {v w : V} (hvw : G.Adj v w) {m : ℕ} (hm : 1 ≤ m) :
    HasAnchoredPathDecomp G (attachEdgePath H (base v) (base w) m) (Sum.inl ∘ base) k := by
  obtain ⟨L, X, hPD, hbags, hanc⟩ := h
  obtain ⟨i₀, hv₀, hw₀, hi₀_card⟩ := hanc v w hvw
  let liftIdx : Fin L → Fin (L + m) := fun r ↦
    if r ≤ i₀ then ⟨r.val, by omega⟩ else ⟨r.val + m, by omega⟩
  have hlift_not_mid (r : Fin L) :
      ¬(i₀.val < (liftIdx r).val ∧ (liftIdx r).val ≤ i₀.val + m) := by
    by_cases hr : r ≤ i₀
    · have hr' := Fin.le_def.mp hr
      simp only [liftIdx, hr, ↓reduceIte]; omega
    · have hr' : ¬r.val ≤ i₀.val := fun h ↦ hr (Fin.le_def.mpr h)
      simp only [liftIdx, hr, ↓reduceIte]; omega
  have hlift_proj (r : Fin L) : spliceProj (m := m) i₀ (liftIdx r) = r := by
    apply Fin.ext
    by_cases hr : r ≤ i₀
    · have hr' := Fin.le_def.mp hr
      simp only [liftIdx, spliceProj, hr, hr', ↓reduceIte, ↓reduceDIte]
    · have hr' : ¬r.val ≤ i₀.val := fun h ↦ hr (Fin.le_def.mpr h)
      have hnot1 : ¬(r.val + m ≤ i₀.val) := by omega
      have hnot2 : ¬(r.val + m ≤ i₀.val + m) := by omega
      simp only [liftIdx, spliceProj, hr, ↓reduceIte, hnot1, hnot2, ↓reduceDIte]
      omega
  have hlift_bag (r : Fin L) : spliceBag (m := m) X i₀ (liftIdx r) = Sum.inl '' X r := by
    dsimp [spliceBag]
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h (hlift_not_mid r), hlift_proj r]
  let X' : Fin (L + m) → Set (U ⊕ Fin m) := spliceBag X i₀
  have hLpos := hPD.one_le
  have hi₀_lt : i₀.val < L := i₀.isLt
  refine ⟨L + m, X', ⟨by omega, ?_, ?_, ?_⟩, ?_, ?_⟩
  · ext (u | i)
    · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨r, hr⟩ := hPD.exists_mem_of_vertex u
      exact ⟨liftIdx r, mem_spliceBag_inl.mpr ((hlift_proj r).symm ▸ hr)⟩
    · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hi : i.val < m := i.isLt
      exact ⟨⟨i₀.val + i.val + 1, by omega⟩, mem_spliceBag_inr.mpr (Or.inr rfl)⟩
  · rintro (u₁ | i₁) (u₂ | i₂) hadj
    · obtain ⟨r, hu₁, hu₂⟩ := hPD.exists_bag_of_adj hadj
      exact ⟨liftIdx r, mem_spliceBag_inl.mpr ((hlift_proj r).symm ▸ hu₁),
        mem_spliceBag_inl.mpr ((hlift_proj r).symm ▸ hu₂)⟩
    · have hi₂ : i₂.val < m := i₂.isLt
      let idx : Fin (L + m) := ⟨i₀.val + i₂.val + 1, by omega⟩
      have hproj : spliceProj (m := m) i₀ idx = i₀ := by
        dsimp [spliceProj, idx]; split_ifs <;> omega
      exact ⟨idx, mem_spliceBag_inl.mpr (hproj.symm ▸ hadj.elim (· ▸ hv₀) (· ▸ hw₀)),
        mem_spliceBag_inr.mpr (Or.inr rfl)⟩
    · have hi₁ : i₁.val < m := i₁.isLt
      let idx : Fin (L + m) := ⟨i₀.val + i₁.val + 1, by omega⟩
      have hproj : spliceProj (m := m) i₀ idx = i₀ := by
        dsimp [spliceProj, idx]; split_ifs <;> omega
      exact ⟨idx, mem_spliceBag_inr.mpr (Or.inr rfl),
        mem_spliceBag_inl.mpr (hproj.symm ▸ hadj.elim (· ▸ hv₀) (· ▸ hw₀))⟩
    · rcases pathGraph_adj.mp hadj with h12 | h21
      · have hi₂ : i₂.val < m := i₂.isLt
        exact ⟨⟨i₀.val + i₁.val + 1, by omega⟩, mem_spliceBag_inr.mpr (Or.inr rfl),
          mem_spliceBag_inr.mpr (Or.inl ⟨by omega, by dsimp; omega⟩)⟩
      · have hi₁ : i₁.val < m := i₁.isLt
        exact ⟨⟨i₀.val + i₂.val + 1, by omega⟩,
          mem_spliceBag_inr.mpr (Or.inl ⟨by omega, by dsimp; omega⟩),
          mem_spliceBag_inr.mpr (Or.inr rfl)⟩
  · rintro a b c hab hbc (u | i) ⟨ha, hc⟩
    · exact mem_spliceBag_inl.mpr (hPD.inter_subset_of_le (spliceProj_mono i₀ hab)
        (spliceProj_mono i₀ hbc) ⟨mem_spliceBag_inl.mp ha, mem_spliceBag_inl.mp hc⟩)
    · have ha' := mem_spliceBag_inr.mp ha
      have hc' := mem_spliceBag_inr.mp hc
      have hab' := Fin.le_def.mp hab
      have hbc' := Fin.le_def.mp hbc
      exact mem_spliceBag_inr.mpr (by omega)
  · intro idx
    dsimp [X', spliceBag]
    split_ifs with h hj
    · have hfin_base : (Sum.inl '' X i₀ : Set (U ⊕ Fin m)).Finite := (hbags i₀).1.image Sum.inl
      refine ⟨hfin_base.union (Set.toFinite _), ?_⟩
      have hcard_base : (Sum.inl '' X i₀ : Set (U ⊕ Fin m)).ncard = (X i₀).ncard :=
        Set.ncard_image_of_injective _ Sum.inl_injective
      have h1 := Set.ncard_insert_le
        (Sum.inr (⟨idx.val - (i₀.val + 1), by omega⟩ : Fin m) : U ⊕ Fin m)
        {.inr ⟨idx.val - (i₀.val + 1) + 1, hj⟩}
      rw [Set.ncard_singleton] at h1
      exact (Set.ncard_union_le (Sum.inl '' X i₀) _).trans (by omega)
    · have hfin_base : (Sum.inl '' X i₀ : Set (U ⊕ Fin m)).Finite := (hbags i₀).1.image Sum.inl
      refine ⟨hfin_base.union (Set.toFinite _), ?_⟩
      have hcard_base : (Sum.inl '' X i₀ : Set (U ⊕ Fin m)).ncard = (X i₀).ncard :=
        Set.ncard_image_of_injective _ Sum.inl_injective
      have h1 := Set.ncard_insert_le
        (Sum.inr (⟨idx.val - (i₀.val + 1), by omega⟩ : Fin m) : U ⊕ Fin m) ∅
      rw [Set.ncard_empty] at h1
      exact (Set.ncard_union_le (Sum.inl '' X i₀) _).trans (by omega)
    · exact ⟨(hbags (spliceProj i₀ idx)).1.image Sum.inl,
        (Set.ncard_image_of_injective _ Sum.inl_injective).symm ▸ (hbags (spliceProj i₀ idx)).2⟩
  · intro u₁ u₂ hadj
    obtain ⟨r, hu₁, hu₂, hcard⟩ := hanc u₁ u₂ hadj
    refine ⟨liftIdx r, ?_, ?_, ?_⟩
    · change Sum.inl (base u₁) ∈ spliceBag X i₀ (liftIdx r)
      rw [hlift_bag r]
      exact ⟨base u₁, hu₁, rfl⟩
    · change Sum.inl (base u₂) ∈ spliceBag X i₀ (liftIdx r)
      rw [hlift_bag r]
      exact ⟨base u₂, hu₂, rfl⟩
    · change (spliceBag X i₀ (liftIdx r)).ncard ≤ k + 1
      rw [hlift_bag r, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hcard

/-! ### 2. Partial Distension over Edge Subsets and Explicit Distension Bounds -/

/-- Partial distension of `G` adding edge paths only for edges in `S : Finset G.edgeSet`. -/
private def partialDistension {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    (S : Finset G.edgeSet) : SimpleGraph (V ⊕ (Σ e : S, Fin (t e.1))) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr ⟨e, i⟩, .inr ⟨e', j⟩ => e = e' ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | .inl v, .inr ⟨e, _⟩ => v ∈ (e.1 : Sym2 V)
    | .inr ⟨e, _⟩, .inl v => v ∈ (e.1 : Sym2 V)
  symm := ⟨by
    rintro (u | ⟨e, i⟩) (v | ⟨e', j⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (u | ⟨e, i⟩) h
    · exact G.loopless.irrefl u h
    · omega⟩

private def partialDistensionEmptyIso {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ) :
    G ≃g partialDistension G t ∅ where
  toFun := Sum.inl
  invFun
    | .inl v => v
    | .inr ⟨⟨_, he⟩, _⟩ => False.elim (Finset.notMem_empty _ he)
  left_inv _ := rfl
  right_inv
    | .inl _ => rfl
    | .inr ⟨⟨_, he⟩, _⟩ => False.elim (Finset.notMem_empty _ he)
  map_rel_iff' := Iff.rfl

private def insertVertexEquiv {V : Type*} {G : SimpleGraph V} (t : G.edgeSet → ℕ)
    [DecidableEq G.edgeSet] {S : Finset G.edgeSet} {e₀ : G.edgeSet} (he₀ : e₀ ∉ S) :
    (V ⊕ (Σ e : S, Fin (t e.1))) ⊕ Fin (t e₀) ≃
      V ⊕ (Σ e : ↥(insert e₀ S), Fin (t e.1)) where
  toFun
    | .inl (.inl u) => .inl u
    | .inl (.inr ⟨⟨e, he⟩, i⟩) => .inr ⟨⟨e, Finset.mem_insert_of_mem he⟩, i⟩
    | .inr i => .inr ⟨⟨e₀, Finset.mem_insert_self e₀ S⟩, i⟩
  invFun
    | .inl u => .inl (.inl u)
    | .inr ⟨⟨e, he⟩, i⟩ =>
        if h : e = e₀ then .inr (Fin.cast (congrArg t h) i)
        else .inl (.inr ⟨⟨e, (Finset.mem_insert.mp he).resolve_left h⟩, i⟩)
  left_inv := by
    rintro ((u | ⟨⟨e, he⟩, i⟩) | i)
    · rfl
    · have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ he)
      simp [hne]
    · simp
  right_inv := by
    rintro (u | ⟨⟨e, he⟩, i⟩)
    · rfl
    · by_cases h : e = e₀
      · subst h; simp
      · simp [h]

private def partialDistensionInsertIso {V : Type*} (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    [DecidableEq G.edgeSet] {S : Finset G.edgeSet} {e₀ : G.edgeSet} (he₀ : e₀ ∉ S) {v w : V}
    (hvw : (e₀ : Sym2 V) = s(v, w)) :
    attachEdgePath (partialDistension G t S) (.inl v) (.inl w) (t e₀) ≃g
      partialDistension G t (insert e₀ S) where
  toEquiv := insertVertexEquiv t he₀
  map_rel_iff' := by
    rintro ((u₁ | ⟨⟨e₁, he₁⟩, i₁⟩) | i₁) ((u₂ | ⟨⟨e₂, he₂⟩, i₂⟩) | i₂)
    · exact Iff.rfl
    · exact Iff.rfl
    · simp [partialDistension, attachEdgePath, insertVertexEquiv, hvw]
    · exact Iff.rfl
    · simp [partialDistension, attachEdgePath, insertVertexEquiv]
    · have hne : e₁ ≠ e₀ := fun h ↦ he₀ (h ▸ he₁)
      simp [partialDistension, attachEdgePath, insertVertexEquiv, hne]
    · simp [partialDistension, attachEdgePath, insertVertexEquiv, hvw]
    · have hne : e₀ ≠ e₂ := fun h ↦ he₀ (h ▸ he₂)
      simp [partialDistension, attachEdgePath, insertVertexEquiv, hne]
    · simp [partialDistension, attachEdgePath, insertVertexEquiv, pathGraph_adj]

private def partialDistensionUnivIso {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (t : G.edgeSet → ℕ) :
    partialDistension G t Finset.univ ≃g distension G t where
  toFun
    | .inl u => .inl u
    | .inr ⟨e, i⟩ => .inr ⟨e.1, i⟩
  invFun
    | .inl u => .inl u
    | .inr ⟨e, i⟩ => .inr ⟨⟨e, Finset.mem_univ e⟩, i⟩
  left_inv
    | .inl _ => rfl
    | .inr ⟨⟨_, _⟩, _⟩ => rfl
  right_inv
    | .inl _ => rfl
    | .inr ⟨_, _⟩ => rfl
  map_rel_iff' := by
    rintro (u₁ | ⟨⟨e₁, he₁⟩, i₁⟩) (u₂ | ⟨⟨e₂, he₂⟩, i₂⟩)
    · exact distension_adj_inl_inl
    · exact distension_adj_inl_inr
    · exact distension_adj_inr_inl
    · exact distension_adj_inr_inr.trans ⟨fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨congrArg Subtype.val h1, h2⟩⟩

private theorem hasTreewidthLe_partialDistension {V : Type*} {G : SimpleGraph V}
    {t : G.edgeSet → ℕ} (ht : ∀ e, 1 ≤ t e) {K : ℕ} (hK : 3 ≤ K) (hG : G.HasTreewidthLe K)
    (S : Finset G.edgeSet) : (partialDistension G t S).HasTreewidthLe K := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (partialDistensionEmptyIso G t).hasTreewidthLe_iff.mp hG
  | @insert e₀ S he₀ ih =>
    obtain ⟨v, w, hvw_eq⟩ : ∃ v w : V, (e₀ : Sym2 V) = s(v, w) :=
      Sym2.ind (fun v w ↦ ⟨v, w, rfl⟩) (e₀ : Sym2 V)
    have hvw : G.Adj v w := G.mem_edgeSet.mp (hvw_eq ▸ e₀.2)
    have hadj_S : (partialDistension G t S).Adj (.inl v) (.inl w) := hvw
    have hstep := hasTreewidthLe_attachEdgePath hadj_S (ht e₀) hK ih
    exact (partialDistensionInsertIso G t he₀ hvw_eq).hasTreewidthLe_iff.mp hstep

private theorem hasAnchoredPathDecomp_partialDistension {V : Type*} {G : SimpleGraph V}
    {t : G.edgeSet → ℕ} (ht : ∀ e, 1 ≤ t e) {k : ℕ} (hG : G.HasPathwidthLe k)
    (S : Finset G.edgeSet) : HasAnchoredPathDecomp G (partialDistension G t S) Sum.inl k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact (hasAnchoredPathDecomp_self hG).of_iso (partialDistensionEmptyIso G t) (fun _ ↦ rfl)
  | @insert e₀ S he₀ ih =>
    obtain ⟨v, w, hvw_eq⟩ : ∃ v w : V, (e₀ : Sym2 V) = s(v, w) :=
      Sym2.ind (fun v w ↦ ⟨v, w, rfl⟩) (e₀ : Sym2 V)
    have hvw : G.Adj v w := G.mem_edgeSet.mp (hvw_eq ▸ e₀.2)
    have hstep := ih.attachEdgePath_step hvw (ht e₀)
    exact hstep.of_iso (partialDistensionInsertIso G t he₀ hvw_eq) (fun _ ↦ rfl)

/-- Treewidth bound for an explicit `distension G t` with positive path lengths:
`(distension G t).treewidth ≤ max G.treewidth 3`. -/
theorem treewidth_distension_le {V : Type*} [Finite V] (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    (ht : ∀ e, 1 ≤ t e) : (distension G t).treewidth ≤ max G.treewidth 3 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [treewidth_le_iff]
  have hG : G.HasTreewidthLe (max G.treewidth 3) :=
    G.hasTreewidthLe_treewidth.mono (le_max_left _ _)
  have hpart := hasTreewidthLe_partialDistension ht (le_max_right _ _) hG Finset.univ
  exact (partialDistensionUnivIso G t).hasTreewidthLe_iff.mp hpart

/-- Pathwidth bound for an explicit `distension G t` with positive path lengths:
`(distension G t).pathwidth ≤ G.pathwidth + 2`. -/
theorem pathwidth_distension_le {V : Type*} [Finite V] (G : SimpleGraph V) (t : G.edgeSet → ℕ)
    (ht : ∀ e, 1 ≤ t e) : (distension G t).pathwidth ≤ G.pathwidth + 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [pathwidth_le_iff]
  have hpart := (hasAnchoredPathDecomp_partialDistension ht G.hasPathwidthLe_pathwidth
    Finset.univ).hasPathwidthLe
  exact (partialDistensionUnivIso G t).hasPathwidthLe_iff.mp hpart

/-! ### 3. Treewidth and Pathwidth Bounds for Arbitrary Distensions -/

/-- For any finite graph `G` and any distension `G_hat` of `G`,
`G_hat.treewidth ≤ max G.treewidth 3`. -/
theorem IsDistension.treewidth_le {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G_hat : SimpleGraph W} (h : IsDistension G G_hat) :
    G_hat.treewidth ≤ max G.treewidth 3 := by
  obtain ⟨t, ht, ⟨φ⟩⟩ := isDistension_iff_exists_iso_distension.mp h
  rw [φ.treewidth_eq]
  exact treewidth_distension_le G t ht

/-- For any finite graph `G` and any distension `G_hat` of `G`,
`G_hat.pathwidth ≤ G.pathwidth + 2`. -/
theorem IsDistension.pathwidth_le {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G_hat : SimpleGraph W} (h : IsDistension G G_hat) :
    G_hat.pathwidth ≤ G.pathwidth + 2 := by
  obtain ⟨t, ht, ⟨φ⟩⟩ := isDistension_iff_exists_iso_distension.mp h
  rw [φ.pathwidth_eq]
  exact pathwidth_distension_le G t ht

/-- Combined treewidth and pathwidth bounds for any distension `G_hat` of a finite graph `G`:
`G_hat.treewidth ≤ max G.treewidth 3 ∧ G_hat.pathwidth ≤ G.pathwidth + 2`. -/
theorem IsDistension.treewidth_and_pathwidth_bounds {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G_hat : SimpleGraph W} (h : IsDistension G G_hat) :
    G_hat.treewidth ≤ max G.treewidth 3 ∧ G_hat.pathwidth ≤ G.pathwidth + 2 :=
  ⟨h.treewidth_le, h.pathwidth_le⟩

/-! ### 4. Fan Width Bounds and Iterated-Distension Corollaries -/

/-- Every finite path graph has pathwidth at most `1`. -/
theorem pathwidth_le_one_of_isPathGraph {V : Type*} [Finite V] {P : SimpleGraph V}
    (hP : P.IsPathGraph) : P.pathwidth ≤ 1 := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := isPathGraph_iff.mp hP
  rw [φ.pathwidth_eq]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ((pathGraph 1).pathwidth_le_natCard_sub_one).trans (by simp)
  · rw [pathwidth_pathGraph_of_two_le hn2]

/-- Every finite fan with centre `v` has pathwidth at most `2`. -/
theorem IsFanWithCenter.pathwidth_le_two {V : Type*} [Finite V] {F : SimpleGraph V} {v : V}
    (hF : IsFanWithCenter F v) : F.pathwidth ≤ 2 := by
  have hdel := F.pathwidth_le_induce_compl_singleton_add_one v
  have hpath := pathwidth_le_one_of_isPathGraph (isFanWithCenter_iff.mp hF).2
  omega

/-- Every finite fan with centre `v` has treewidth at most `2`. -/
theorem IsFanWithCenter.treewidth_le_two {V : Type*} [Finite V] {F : SimpleGraph V} {v : V}
    (hF : IsFanWithCenter F v) : F.treewidth ≤ 2 :=
  F.treewidth_le_pathwidth.trans hF.pathwidth_le_two

/-- Every finite fan has pathwidth at most `2`. -/
theorem IsFan.pathwidth_le_two {V : Type*} [Finite V] {F : SimpleGraph V} (hF : IsFan F) :
    F.pathwidth ≤ 2 := by
  obtain ⟨v, hv⟩ := isFan_iff.mp hF
  exact hv.pathwidth_le_two

/-- Every finite fan has treewidth at most `2`. -/
theorem IsFan.treewidth_le_two {V : Type*} [Finite V] {F : SimpleGraph V} (hF : IsFan F) :
    F.treewidth ≤ 2 :=
  F.treewidth_le_pathwidth.trans hF.pathwidth_le_two

/-- If `F` is a finite fan, `J` is a distension of `F`, and `G` is a distension of `J`, then
`G.treewidth ≤ 3` and `G.pathwidth ≤ 6`. -/
theorem treewidth_and_pathwidth_of_iterated_distension_of_isFan
    {U V W : Type*} [Finite U] [Finite V] [Finite W]
    {F : SimpleGraph U} {J : SimpleGraph V} {G : SimpleGraph W}
    (hF : IsFan F) (hJ : IsDistension F J) (hG : IsDistension J G) :
    G.treewidth ≤ 3 ∧ G.pathwidth ≤ 6 := by
  have hF_tw : F.treewidth ≤ 2 := hF.treewidth_le_two
  have hF_pw : F.pathwidth ≤ 2 := hF.pathwidth_le_two
  have hJ_tw : J.treewidth ≤ max F.treewidth 3 := hJ.treewidth_le
  have hJ_pw : J.pathwidth ≤ F.pathwidth + 2 := hJ.pathwidth_le
  have hG_tw : G.treewidth ≤ max J.treewidth 3 := hG.treewidth_le
  have hG_pw : G.pathwidth ≤ J.pathwidth + 2 := hG.pathwidth_le
  omega

/-- Concrete instantiation of the iterated-distension width bounds on `tDistension (tDistension
(fanGraph m) t) t` for any `1 ≤ m` and `1 ≤ t`. -/
theorem treewidth_and_pathwidth_iterated_tDistension_fanGraph {m t : ℕ} (hm : 1 ≤ m)
    (ht : 1 ≤ t) :
    (tDistension (tDistension (fanGraph m) t) t).treewidth ≤ 3 ∧
      (tDistension (tDistension (fanGraph m) t) t).pathwidth ≤ 6 :=
  treewidth_and_pathwidth_of_iterated_distension_of_isFan (isFan_fanGraph hm)
    (isDistension_distension (fanGraph m) _ (fun _ ↦ ht))
    (isDistension_distension (tDistension (fanGraph m) t) _ (fun _ ↦ ht))

end Papers.arxiv_2411_00343
