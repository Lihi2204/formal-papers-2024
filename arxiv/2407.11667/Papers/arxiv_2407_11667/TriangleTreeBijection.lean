module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_11667.TriangleTrees
public import Papers.arxiv_2407_11667.WalkTreeBijection

import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Canonical Triangle Normalization and Maximal Triangle-Tree Gluing Bijection

This module provides canonical normalization and kernel uniqueness for `TriDiagram`
(`mkCanonicalTriDiagram`, `triDiagram_eq_of_vmap_ker`) and constructs the explicit edge-rooted
maximal triangle-tree bijection `maxTriTreeRootedEquiv` under standard Lean axioms
(`arXiv:2407.11667`, Section 5.2 and Section 7.3).

## Main declarations

- `Papers.«arxiv-2407.11667».mkCanonicalTriDiagram`,
  `Papers.«arxiv-2407.11667».triDiagram_eq_of_vmap_ker`: canonical normalization of proper triangle
  realizations and kernel uniqueness for `TriDiagram`.
- `Papers.«arxiv-2407.11667».TriDiagram.incGraph`,
  `Papers.«arxiv-2407.11667».maxTriTreeRootedEquiv`: triangle-edge incidence graph and rooted
  maximal triangle-tree bijection with decorated rooted forests on `Fin k` of edge color count `2`.

## Source correspondence

`LTWT-06-26.tex`:
- Section 5.2 `(5.10)–(5.14)` and Section 7.3 `(2.27)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_11667

open Function
open scoped BigOperators

/-! ### 1. Canonical Normalization and Kernel Uniqueness for `TriDiagram` -/

section CanonicalTri

private def triIdxEquiv (k : ℕ) : Fin k × Fin 3 ≃ Fin (3 * k) where
  toFun p := ⟨3 * p.1.1 + p.2.1, by omega⟩
  invFun i := (⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv i := Fin.ext (by dsimp; omega)

private lemma triIdxEquiv_lt_iff {k : ℕ} (p₁ p₂ : Fin k × Fin 3) :
    triIdxEquiv k p₁ < triIdxEquiv k p₂ ↔ 3 * p₁.1.1 + p₁.2.1 < 3 * p₂.1.1 + p₂.2.1 := Iff.rfl

/-- Canonical normalization of any family of `k` proper triangles `raw : Fin k → Fin 3 → α` into a
`TriDiagram k`. -/
noncomputable def mkCanonicalTriDiagram {k : ℕ} {α : Type*} (raw : Fin k → Fin 3 → α)
    (hproper : ∀ (j : Fin k) (a b : Fin 3), a ≠ b → raw j a ≠ raw j b) : TriDiagram k := by
  classical
  let g : Fin (3 * k) → α := fun i ↦ raw ((triIdxEquiv k).symm i).1 ((triIdxEquiv k).symm i).2
  exact
    { V := (canonicalDecomposition g).1
      vmap := fun j a ↦ (canonicalDecomposition g).2.1 (triIdxEquiv k (j, a))
      surj := fun v ↦ by
        obtain ⟨i, rfl⟩ := canonicalDecomposition_surjective g v
        exact ⟨((triIdxEquiv k).symm i).1, ((triIdxEquiv k).symm i).2, by
          simp only [Prod.mk.eta, Equiv.apply_symm_apply]⟩
      canonical := fun j a v hv ↦ by
        obtain ⟨i', hi', rfl⟩ := isCanonicalSeq_iff.mp (canonicalDecomposition_isCanonicalSeq g)
          (triIdxEquiv k (j, a)) v hv
        refine ⟨((triIdxEquiv k).symm i').1, ((triIdxEquiv k).symm i').2, ?_, ?_⟩
        · change triIdxEquiv k (((triIdxEquiv k).symm i').1, ((triIdxEquiv k).symm i').2) <
              triIdxEquiv k (j, a)
          rw [Prod.mk.eta, Equiv.apply_symm_apply]; exact hi'
        · simp only [Prod.mk.eta, Equiv.apply_symm_apply]
      proper := fun j a b hab heq ↦ by
        have hs := congrFun (canonicalDecomposition_comp g)
        have h1 := hs (triIdxEquiv k (j, a))
        have h2 := hs (triIdxEquiv k (j, b))
        dsimp [g, Function.comp] at h1 h2
        rw [Equiv.symm_apply_apply] at h1 h2
        exact hproper j a b hab
          (h1.symm.trans ((congrArg (canonicalDecomposition g).2.2 heq).trans h2)) }

/-- Vertex-equality characterization for `mkCanonicalTriDiagram`. -/
theorem mkCanonicalTriDiagram_vmap_eq_iff {k : ℕ} {α : Type*} (raw : Fin k → Fin 3 → α)
    (hproper : ∀ (j : Fin k) (a b : Fin 3), a ≠ b → raw j a ≠ raw j b)
    (j₁ : Fin k) (a₁ : Fin 3) (j₂ : Fin k) (a₂ : Fin 3) :
    (mkCanonicalTriDiagram raw hproper).vmap j₁ a₁ =
      (mkCanonicalTriDiagram raw hproper).vmap j₂ a₂ ↔ raw j₁ a₁ = raw j₂ a₂ := by
  classical
  let g : Fin (3 * k) → α := fun i ↦ raw ((triIdxEquiv k).symm i).1 ((triIdxEquiv k).symm i).2
  have hs := congrFun (canonicalDecomposition_comp g)
  have h1 : (canonicalDecomposition g).2.2
      ((mkCanonicalTriDiagram raw hproper).vmap j₁ a₁) = raw j₁ a₁ := by
    simpa [mkCanonicalTriDiagram, g] using hs (triIdxEquiv k (j₁, a₁))
  have h2 : (canonicalDecomposition g).2.2
      ((mkCanonicalTriDiagram raw hproper).vmap j₂ a₂) = raw j₂ a₂ := by
    simpa [mkCanonicalTriDiagram, g] using hs (triIdxEquiv k (j₂, a₂))
  exact (canonicalDecomposition g).2.2.injective.eq_iff.symm.trans (by rw [h1, h2])

/-- Equivalence between `Fin (mkCanonicalTriDiagram raw hproper).V` and `α` when `raw` is
surjective. -/
noncomputable def mkCanonicalTriDiagramEquiv {k : ℕ} {α : Type*} (raw : Fin k → Fin 3 → α)
    (hproper : ∀ (j : Fin k) (a b : Fin 3), a ≠ b → raw j a ≠ raw j b)
    (hsurj : ∀ x : α, ∃ j a, raw j a = x) :
    Fin (mkCanonicalTriDiagram raw hproper).V ≃ α := by
  classical
  let g : Fin (3 * k) → α := fun i ↦ raw ((triIdxEquiv k).symm i).1 ((triIdxEquiv k).symm i).2
  let sEmb := (canonicalDecomposition g).2.2
  have hs := congrFun (canonicalDecomposition_comp g)
  exact Equiv.ofBijective sEmb ⟨sEmb.injective, fun x ↦ by
    obtain ⟨j, a, rfl⟩ := hsurj x
    refine ⟨(mkCanonicalTriDiagram raw hproper).vmap j a, ?_⟩
    simpa [mkCanonicalTriDiagram, g] using hs (triIdxEquiv k (j, a))⟩

/-- Action of `mkCanonicalTriDiagramEquiv` on `(mkCanonicalTriDiagram raw hproper).vmap j a`. -/
theorem mkCanonicalTriDiagramEquiv_vmap {k : ℕ} {α : Type*} (raw : Fin k → Fin 3 → α)
    (hproper : ∀ (j : Fin k) (a b : Fin 3), a ≠ b → raw j a ≠ raw j b)
    (hsurj : ∀ x : α, ∃ j a, raw j a = x) (j : Fin k) (a : Fin 3) :
    mkCanonicalTriDiagramEquiv raw hproper hsurj
      ((mkCanonicalTriDiagram raw hproper).vmap j a) = raw j a := by
  classical
  let g : Fin (3 * k) → α := fun i ↦ raw ((triIdxEquiv k).symm i).1 ((triIdxEquiv k).symm i).2
  change (canonicalDecomposition g).2.2 ((mkCanonicalTriDiagram raw hproper).vmap j a) = raw j a
  simpa [mkCanonicalTriDiagram, g] using
    congrFun (canonicalDecomposition_comp g) (triIdxEquiv k (j, a))

/-- Two `TriDiagram k` values with the same vertex-equality kernel are equal. -/
theorem triDiagram_eq_of_vmap_ker {k : ℕ} {D₁ D₂ : TriDiagram k}
    (hker : ∀ j₁ a₁ j₂ a₂, D₁.vmap j₁ a₁ = D₁.vmap j₂ a₂ ↔ D₂.vmap j₁ a₁ = D₂.vmap j₂ a₂) :
    D₁ = D₂ := by
  let f₁ : Fin (3 * k) → Fin D₁.V :=
    fun i ↦ D₁.vmap ((triIdxEquiv k).symm i).1 ((triIdxEquiv k).symm i).2
  let f₂ : Fin (3 * k) → Fin D₂.V :=
    fun i ↦ D₂.vmap ((triIdxEquiv k).symm i).1 ((triIdxEquiv k).symm i).2
  have hsurj₁ : Function.Surjective f₁ := fun v ↦
    let ⟨j, a, h⟩ := D₁.surj v; ⟨triIdxEquiv k (j, a), by simpa [f₁] using h⟩
  have hsurj₂ : Function.Surjective f₂ := fun v ↦
    let ⟨j, a, h⟩ := D₂.surj v; ⟨triIdxEquiv k (j, a), by simpa [f₂] using h⟩
  have hcan₁ : IsCanonicalSeq f₁ := isCanonicalSeq_iff.mpr fun i v hv ↦ by
    obtain ⟨j', a', hlt, heq⟩ := D₁.canonical _ _ v hv
    exact ⟨triIdxEquiv k (j', a'), by
      rwa [← (triIdxEquiv k).apply_symm_apply i, triIdxEquiv_lt_iff], by simpa [f₁] using heq⟩
  have hcan₂ : IsCanonicalSeq f₂ := isCanonicalSeq_iff.mpr fun i v hv ↦ by
    obtain ⟨j', a', hlt, heq⟩ := D₂.canonical _ _ v hv
    exact ⟨triIdxEquiv k (j', a'), by
      rwa [← (triIdxEquiv k).apply_symm_apply i, triIdxEquiv_lt_iff], by simpa [f₂] using heq⟩
  let s₂ : Fin D₂.V ↪ Fin D₁.V :=
    ⟨fun v ↦ f₁ (hsurj₂ v).choose, fun v₁ v₂ h ↦ by
      rw [← (hsurj₂ v₁).choose_spec, ← (hsurj₂ v₂).choose_spec]
      exact (hker _ _ _ _).mp h⟩
  have hcomp₂ : s₂ ∘ f₂ = f₁ := funext fun i ↦
    (hker _ _ _ _).mpr ((hsurj₂ (f₂ i)).choose_spec)
  have heq := canonicalDecomposition_unique hsurj₁ hcan₁
    (rfl : (Function.Embedding.refl (Fin D₁.V)) ∘ f₁ = f₁) hsurj₂ hcan₂ hcomp₂
  have hV : D₁.V = D₂.V := congrArg Sigma.fst heq
  have hf_val : ∀ i : Fin (3 * k), (f₁ i).1 = (f₂ i).1 := by
    have hgen : ∀ (dec₁ dec₂ : Σ V : ℕ, (Fin (3 * k) → Fin V) × (Fin V ↪ Fin D₁.V)),
        dec₁ = dec₂ → ∀ i, (dec₁.2.1 i).1 = (dec₂.2.1 i).1 := by rintro _ _ rfl _; rfl
    exact hgen ⟨D₁.V, f₁, .refl _⟩ ⟨D₂.V, f₂, s₂⟩ heq
  exact TriDiagram.ext hV fun j a ↦ by simpa [f₁, f₂] using hf_val (triIdxEquiv k (j, a))

end CanonicalTri

/-! ### 2. Edge-Rooted Maximal Triangle-Tree Bijection (`maxTriTreeRootedEquiv`) -/

section MaxTriTreeBijection

private abbrev GluedTriVertex (k : ℕ) : Type := Bool ⊕ Fin k

private lemma card_gluedTriVertex (k : ℕ) : Fintype.card (GluedTriVertex k) = k + 2 := by
  simp only [GluedTriVertex, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; omega

private def nonAttachCorner (a : Fin 3) (c : Fin 2) : Fin 3 :=
  if c = 0 then a + 1 else a + 2

private def nonAttachCornerEquiv (a : Fin 3) : Fin 2 ≃ {b : Fin 3 // b ≠ a} where
  toFun c := ⟨nonAttachCorner a c, by fin_cases a <;> fin_cases c <;> decide⟩
  invFun b := if b.1 = a + 1 then 0 else 1
  left_inv c := by fin_cases a <;> fin_cases c <;> decide
  right_inv b := by
    rcases b with ⟨b, hb⟩; apply Subtype.ext
    fin_cases a <;> fin_cases b <;> decide +revert

private lemma fin3_ne_add_one (b : Fin 3) : b ≠ b + 1 := by
  fin_cases b <;> decide

private def triCorner {k : ℕ} (j : Fin k) (a : Fin 3)
    (ab : GluedTriVertex k × GluedTriVertex k) (b : Fin 3) : GluedTriVertex k :=
  if b = a then ab.1 else if b = a + 1 then ab.2 else Sum.inr j

private lemma triCorner_self {k : ℕ} (j : Fin k) (a : Fin 3)
    (ab : GluedTriVertex k × GluedTriVertex k) :
    triCorner j a ab a = ab.1 := by simp [triCorner]

private lemma triCorner_add_one {k : ℕ} (j : Fin k) (a : Fin 3)
    (ab : GluedTriVertex k × GluedTriVertex k) :
    triCorner j a ab (a + 1) = ab.2 := by
  have h : a + 1 ≠ a := by fin_cases a <;> decide
  simp [triCorner, h]

private lemma triCorner_add_two {k : ℕ} (j : Fin k) (a : Fin 3)
    (ab : GluedTriVertex k × GluedTriVertex k) :
    triCorner j a ab (a + 2) = Sum.inr j := by
  have h1 : a + 2 ≠ a := by fin_cases a <;> decide
  have h2 : a + 2 ≠ a + 1 := by fin_cases a <;> decide
  simp [triCorner, h1, h2]

private lemma fin3_eq_or_add (a b : Fin 3) : b = a ∨ b = a + 1 ∨ b = a + 2 := by
  fin_cases a <;> fin_cases b <;> decide

private noncomputable def triForestDepth {k : ℕ}
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (j : Fin k) : ℕ :=
  H.graph.dist j (H.isRootedForest.rootOf j)

private lemma triForestDepth_eq_zero_of_mem_roots {k : ℕ}
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) {j : Fin k} (hj : j ∈ H.roots) :
    triForestDepth H j = 0 := by
  dsimp [triForestDepth]; rw [H.isRootedForest.rootOf_eq_of_mem_roots hj, SimpleGraph.dist_self]

private lemma triForestDepth_parent_add_one {k : ℕ}
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) {j : Fin k} (hj : j ∉ H.roots) :
    triForestDepth H (H.isRootedForest.forestParent j) + 1 = triForestDepth H j := by
  dsimp [triForestDepth]
  rw [← H.isRootedForest.rootOf_eq_of_adj (H.isRootedForest.adj_forestParent_of_notMem_roots hj)]
  exact H.isRootedForest.dist_forestParent_add_one hj

private noncomputable def triAttachPairAux {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    ℕ → Fin k → GluedTriVertex k × GluedTriVertex k
  | 0, j =>
      if hjm : j = minRoot hk H then (Sum.inl false, Sum.inl true)
      else if orient ⟨j, hjm⟩ then (Sum.inl true, Sum.inl false)
      else (Sum.inl false, Sum.inl true)
  | n + 1, j =>
      if hjr : j ∈ H.roots then
        if hjm : j = minRoot hk H then (Sum.inl false, Sum.inl true)
        else if orient ⟨j, hjm⟩ then (Sum.inl true, Sum.inl false)
        else (Sum.inl false, Sum.inl true)
      else
        let p := H.isRootedForest.forestParent j
        let c := H.parentEdgeLabel ⟨j, hjr⟩
        let bp := nonAttachCorner (rc p) c
        let ab_p := triAttachPairAux hk H rc orient n p
        let u := triCorner p (rc p) ab_p bp
        let v := triCorner p (rc p) ab_p (bp + 1)
        if hjm : j = minRoot hk H then (u, v)
        else if orient ⟨j, hjm⟩ then (v, u) else (u, v)

private lemma triAttachPairAux_stabilizes {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    ∀ {n₁ n₂ : ℕ} (j : Fin k), triForestDepth H j ≤ n₁ → triForestDepth H j ≤ n₂ →
      triAttachPairAux hk H rc orient n₁ j = triAttachPairAux hk H rc orient n₂ j := by
  classical
  intro n₁; induction n₁ with
  | zero =>
    intro n₂ j h1 _
    have hjr : j ∈ H.roots := by by_contra hjr; have := triForestDepth_parent_add_one H hjr; omega
    cases n₂ with
    | zero => rfl
    | succ _ => dsimp [triAttachPairAux]; simp only [hjr, ↓reduceDIte]
  | succ m₁ ih =>
    intro n₂ j h1 h2
    by_cases hjr : j ∈ H.roots
    · cases n₂ <;> { dsimp [triAttachPairAux]; simp only [hjr, ↓reduceDIte] }
    · have hdp := triForestDepth_parent_add_one H hjr
      cases n₂ with
      | zero => omega
      | succ m₂ =>
        dsimp [triAttachPairAux]; simp only [hjr, ↓reduceDIte]
        rw [ih (n₂ := m₂) (H.isRootedForest.forestParent j) (by omega) (by omega)]

private noncomputable def triAttachPair {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) :
    GluedTriVertex k × GluedTriVertex k :=
  triAttachPairAux hk H rc orient (triForestDepth H j) j

private lemma triAttachPair_of_mem_roots {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) {j : Fin k} (hj : j ∈ H.roots) :
    triAttachPair hk H rc orient j =
      (if hjm : j = minRoot hk H then (Sum.inl false, Sum.inl true)
       else if orient ⟨j, hjm⟩ then (Sum.inl true, Sum.inl false)
       else (Sum.inl false, Sum.inl true)) := by
  dsimp [triAttachPair]; rw [triForestDepth_eq_zero_of_mem_roots H hj]; rfl

private lemma triAttachPair_of_notMem_roots {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) {j : Fin k} (hj : j ∉ H.roots) :
    triAttachPair hk H rc orient j =
      (let p := H.isRootedForest.forestParent j
       let c := H.parentEdgeLabel ⟨j, hj⟩
       let bp := nonAttachCorner (rc p) c
       let ab_p := triAttachPair hk H rc orient p
       let u := triCorner p (rc p) ab_p bp
       let v := triCorner p (rc p) ab_p (bp + 1)
       if hjm : j = minRoot hk H then (u, v)
       else if orient ⟨j, hjm⟩ then (v, u) else (u, v)) := by
  classical
  have hdp := triForestDepth_parent_add_one H hj
  have heq : triForestDepth H j = triForestDepth H (H.isRootedForest.forestParent j) + 1 :=
    hdp.symm
  dsimp [triAttachPair]; conv_lhs => rw [heq]
  dsimp [triAttachPairAux]; simp only [hj, ↓reduceDIte]

private noncomputable def triVertLevel {k : ℕ}
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) : GluedTriVertex k → ℕ
  | Sum.inl _ => 0
  | Sum.inr j => triForestDepth H j + 1

private lemma triVertLevel_inr {k : ℕ}
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (j : Fin k) :
    triVertLevel H (Sum.inr j) = triForestDepth H j + 1 := rfl

private lemma triAttachPair_spec {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) :
    let ab := triAttachPair hk H rc orient j
    ab.1 ≠ ab.2 ∧ triVertLevel H ab.1 ≤ triForestDepth H j ∧
      triVertLevel H ab.2 ≤ triForestDepth H j := by
  suffices ∀ d (j : Fin k), triForestDepth H j = d →
      (triAttachPair hk H rc orient j).1 ≠ (triAttachPair hk H rc orient j).2 ∧
      triVertLevel H (triAttachPair hk H rc orient j).1 ≤ d ∧
      triVertLevel H (triAttachPair hk H rc orient j).2 ≤ d from this _ j rfl
  intro d; induction d with
  | zero =>
    intro j hd
    have hj : j ∈ H.roots := by by_contra hjr; have := triForestDepth_parent_add_one H hjr; omega
    rw [triAttachPair_of_mem_roots hk H rc orient hj]
    split_ifs <;> simp [triVertLevel]
  | succ d ih =>
    intro j hd
    by_cases hj : j ∈ H.roots
    · exfalso; have := triForestDepth_eq_zero_of_mem_roots H hj; omega
    · set p := H.isRootedForest.forestParent j
      have hdp : triForestDepth H p = d := by
        have := triForestDepth_parent_add_one H hj; dsimp only [p]; omega
      obtain ⟨hne_p, h1_p, h2_p⟩ := ih p hdp
      let c := H.parentEdgeLabel ⟨j, hj⟩
      let bp := nonAttachCorner (rc p) c
      let ab_p := triAttachPair hk H rc orient p
      have hbp_uv : (triCorner p (rc p) ab_p bp ≠ triCorner p (rc p) ab_p (bp + 1)) ∧
          triVertLevel H (triCorner p (rc p) ab_p bp) ≤ d + 1 ∧
          triVertLevel H (triCorner p (rc p) ab_p (bp + 1)) ≤ d + 1 := by
        have hadd12 : ∀ a : Fin 3, a + 1 + 1 = a + 2 := fun a ↦ by fin_cases a <;> decide
        have hadd21 : ∀ a : Fin 3, a + 2 + 1 = a := fun a ↦ by fin_cases a <;> decide
        have hc01 : c = 0 ∨ c = 1 := by generalize c = x; fin_cases x <;> decide
        rcases hc01 with hc0 | hc1
        · dsimp [bp, nonAttachCorner]
          simp only [hc0, ↓reduceIte, hadd12, triCorner_add_one, triCorner_add_two]
          dsimp only [ab_p]
          refine ⟨fun h ↦ ?_, by omega, by rw [triVertLevel_inr]; omega⟩
          have hl := congrArg (triVertLevel H) h; rw [triVertLevel_inr] at hl; omega
        · dsimp [bp, nonAttachCorner]
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [hc1, h10, ↓reduceIte, hadd21, triCorner_add_two, triCorner_self]
          dsimp only [ab_p]
          refine ⟨fun h ↦ ?_, by rw [triVertLevel_inr]; omega, by omega⟩
          have hl := congrArg (triVertLevel H) h; rw [triVertLevel_inr] at hl; omega
      rw [triAttachPair_of_notMem_roots hk H rc orient hj]
      dsimp only
      split_ifs
      · exact hbp_uv
      · exact ⟨hbp_uv.1.symm, hbp_uv.2.2, hbp_uv.2.1⟩
      · exact hbp_uv

private noncomputable def gluedTriRaw {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) (b : Fin 3) :
    GluedTriVertex k :=
  triCorner j (rc j) (triAttachPair hk H rc orient j) b

private lemma gluedTriRaw_proper {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) (a b : Fin 3) (hab : a ≠ b) :
    gluedTriRaw hk H rc orient j a ≠ gluedTriRaw hk H rc orient j b := by
  have hspec := triAttachPair_spec hk H rc orient j
  dsimp only at hspec
  obtain ⟨hne, h1, h2⟩ := hspec
  dsimp [gluedTriRaw]
  rcases fin3_eq_or_add (rc j) a with rfl | rfl | rfl <;>
    rcases fin3_eq_or_add (rc j) b with rfl | rfl | rfl
  · exact absurd rfl hab
  · rw [triCorner_self, triCorner_add_one]; exact hne
  · rw [triCorner_self, triCorner_add_two]; intro h
    have hl := congrArg (triVertLevel H) h; rw [triVertLevel_inr] at hl; omega
  · rw [triCorner_add_one, triCorner_self]; exact hne.symm
  · exact absurd rfl hab
  · rw [triCorner_add_one, triCorner_add_two]; intro h
    have hl := congrArg (triVertLevel H) h; rw [triVertLevel_inr] at hl; omega
  · rw [triCorner_add_two, triCorner_self]; intro h
    have hl := congrArg (triVertLevel H) h; rw [triVertLevel_inr] at hl; omega
  · rw [triCorner_add_two, triCorner_add_one]; intro h
    have hl := congrArg (triVertLevel H) h; rw [triVertLevel_inr] at hl; omega
  · exact absurd rfl hab

private lemma gluedTriRaw_surj {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (x : GluedTriVertex k) :
    ∃ (j : Fin k) (b : Fin 3), gluedTriRaw hk H rc orient j b = x := by
  let j₀ := minRoot hk H
  have hj₀ : triAttachPair hk H rc orient j₀ = (Sum.inl false, Sum.inl true) := by
    rw [triAttachPair_of_mem_roots hk H rc orient (minRoot_mem_roots hk H)]; simp
  rcases x with b0 | j
  · cases b0
    · exact ⟨j₀, rc j₀, by dsimp [gluedTriRaw]; rw [triCorner_self, hj₀]⟩
    · exact ⟨j₀, rc j₀ + 1, by dsimp [gluedTriRaw]; rw [triCorner_add_one, hj₀]⟩
  · exact ⟨j, rc j + 2, by dsimp [gluedTriRaw]; rw [triCorner_add_two]⟩

private noncomputable def gluedTriDiagram {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) : TriDiagram k :=
  mkCanonicalTriDiagram (gluedTriRaw hk H rc orient) (gluedTriRaw_proper hk H rc orient)

private noncomputable def gluedTriDiagramEquiv {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    Fin (gluedTriDiagram hk H rc orient).V ≃ GluedTriVertex k :=
  mkCanonicalTriDiagramEquiv (gluedTriRaw hk H rc orient) (gluedTriRaw_proper hk H rc orient)
    (gluedTriRaw_surj hk H rc orient)

private lemma gluedTriDiagramEquiv_vmap {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) (b : Fin 3) :
    gluedTriDiagramEquiv hk H rc orient ((gluedTriDiagram hk H rc orient).vmap j b) =
      gluedTriRaw hk H rc orient j b :=
  mkCanonicalTriDiagramEquiv_vmap _ _ _ j b

private noncomputable def triCornerSym {k : ℕ}
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (j : Fin k) (b : Fin 3) : (Fin k × Fin 2) ⊕ Unit := by
  classical
  exact
    if hb : b = rc j then
      if hj : j ∈ H.roots then Sum.inr ()
      else Sum.inl (H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj⟩)
    else Sum.inl (j, (nonAttachCornerEquiv (rc j)).symm ⟨b, hb⟩)

private noncomputable def gluedTriSymEdge {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    (Fin k × Fin 2) ⊕ Unit → (gluedTriDiagram hk H rc orient).graph.edgeFinset
  | Sum.inr () =>
      let D := gluedTriDiagram hk H rc orient
      let j₀ := minRoot hk H
      ⟨s(D.vmap j₀ (rc j₀), D.vmap j₀ (rc j₀ + 1)),
        (D.mem_edgeFinset_iff _).mpr ⟨j₀, (D.mem_triEdges j₀ _).mpr ⟨rc j₀, rfl⟩⟩⟩
  | Sum.inl (p, c) =>
      let D := gluedTriDiagram hk H rc orient
      let bp := nonAttachCorner (rc p) c
      ⟨s(D.vmap p bp, D.vmap p (bp + 1)),
        (D.mem_edgeFinset_iff _).mpr ⟨p, (D.mem_triEdges p _).mpr ⟨bp, rfl⟩⟩⟩

private lemma gluedTriCorner_edge_eq_symEdge {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) (b : Fin 3) :
    let D := gluedTriDiagram hk H rc orient
    s(D.vmap j b, D.vmap j (b + 1)) =
      (gluedTriSymEdge hk H rc orient (triCornerSym H rc j b)).1 := by
  classical
  let D := gluedTriDiagram hk H rc orient
  let sEqv := gluedTriDiagramEquiv hk H rc orient
  apply Sym2.map.injective sEqv.injective
  dsimp only [triCornerSym]
  by_cases hb : b = rc j
  · subst hb; simp only [↓reduceDIte]
    by_cases hj : j ∈ H.roots
    · simp only [hj, ↓reduceDIte, gluedTriSymEdge, Sym2.map_mk]
      change s(gluedTriDiagramEquiv hk H rc orient
            ((gluedTriDiagram hk H rc orient).vmap j (rc j)),
          gluedTriDiagramEquiv hk H rc orient
            ((gluedTriDiagram hk H rc orient).vmap j (rc j + 1))) =
        s(gluedTriDiagramEquiv hk H rc orient
            ((gluedTriDiagram hk H rc orient).vmap (minRoot hk H) (rc (minRoot hk H))),
          gluedTriDiagramEquiv hk H rc orient
            ((gluedTriDiagram hk H rc orient).vmap (minRoot hk H) (rc (minRoot hk H) + 1)))
      rw [gluedTriDiagramEquiv_vmap, gluedTriDiagramEquiv_vmap,
        gluedTriDiagramEquiv_vmap, gluedTriDiagramEquiv_vmap]
      unfold gluedTriRaw
      rw [triCorner_self, triCorner_add_one, triCorner_self, triCorner_add_one,
        triAttachPair_of_mem_roots hk H rc orient hj,
        triAttachPair_of_mem_roots hk H rc orient (minRoot_mem_roots hk H)]
      simp only [↓reduceDIte]
      split_ifs <;> simp [Sym2.eq_swap]
    · simp only [hj, ↓reduceDIte, gluedTriSymEdge, Sym2.map_mk]
      let p := H.isRootedForest.forestParent j
      let bp := nonAttachCorner (rc p) (H.parentEdgeLabel ⟨j, hj⟩)
      change s(gluedTriDiagramEquiv hk H rc orient
            ((gluedTriDiagram hk H rc orient).vmap j (rc j)),
          gluedTriDiagramEquiv hk H rc orient
            ((gluedTriDiagram hk H rc orient).vmap j (rc j + 1))) =
        s(gluedTriDiagramEquiv hk H rc orient ((gluedTriDiagram hk H rc orient).vmap p bp),
          gluedTriDiagramEquiv hk H rc orient
            ((gluedTriDiagram hk H rc orient).vmap p (bp + 1)))
      rw [gluedTriDiagramEquiv_vmap, gluedTriDiagramEquiv_vmap,
        gluedTriDiagramEquiv_vmap, gluedTriDiagramEquiv_vmap]
      unfold gluedTriRaw
      rw [triCorner_self, triCorner_add_one, triAttachPair_of_notMem_roots hk H rc orient hj]
      dsimp only [p, bp]
      split_ifs <;> simp [Sym2.eq_swap]
  · simp only [hb, ↓reduceDIte, gluedTriSymEdge, Sym2.map_mk]
    have hbp : nonAttachCorner (rc j) ((nonAttachCornerEquiv (rc j)).symm ⟨b, hb⟩) = b :=
      congrArg Subtype.val ((nonAttachCornerEquiv (rc j)).apply_symm_apply ⟨b, hb⟩)
    rw [hbp]

private lemma gluedTriSymEdge_injective {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    Function.Injective (gluedTriSymEdge hk H rc orient) := by
  let sEqv := gluedTriDiagramEquiv hk H rc orient
  let rawSym : (Fin k × Fin 2) ⊕ Unit → Sym2 (GluedTriVertex k) :=
    fun a ↦ (gluedTriSymEdge hk H rc orient a).1.map sEqv
  have hraw_inr : rawSym (Sum.inr ()) = s(Sum.inl false, Sum.inl true) := by
    change s(gluedTriDiagramEquiv hk H rc orient
          ((gluedTriDiagram hk H rc orient).vmap (minRoot hk H) (rc (minRoot hk H))),
        gluedTriDiagramEquiv hk H rc orient
          ((gluedTriDiagram hk H rc orient).vmap (minRoot hk H) (rc (minRoot hk H) + 1))) = _
    rw [gluedTriDiagramEquiv_vmap, gluedTriDiagramEquiv_vmap]
    unfold gluedTriRaw
    rw [triCorner_self, triCorner_add_one,
      triAttachPair_of_mem_roots hk H rc orient (minRoot_mem_roots hk H)]
    simp
  have hraw_inl : ∀ (p : Fin k) (c : Fin 2),
      rawSym (Sum.inl (p, c)) =
        s(Sum.inr p, if c = 0 then (triAttachPair hk H rc orient p).2
                     else (triAttachPair hk H rc orient p).1) := fun p c ↦ by
    have hadd12 : ∀ a : Fin 3, a + 1 + 1 = a + 2 := fun a ↦ by fin_cases a <;> decide
    have hadd21 : ∀ a : Fin 3, a + 2 + 1 = a := fun a ↦ by fin_cases a <;> decide
    change s(gluedTriDiagramEquiv hk H rc orient
          ((gluedTriDiagram hk H rc orient).vmap p (nonAttachCorner (rc p) c)),
        gluedTriDiagramEquiv hk H rc orient
          ((gluedTriDiagram hk H rc orient).vmap p (nonAttachCorner (rc p) c + 1))) = _
    rw [gluedTriDiagramEquiv_vmap, gluedTriDiagramEquiv_vmap]
    unfold gluedTriRaw
    fin_cases c
    · dsimp [nonAttachCorner]
      simp only [hadd12, triCorner_add_one, triCorner_add_two]
      exact Sym2.eq_swap
    · dsimp [nonAttachCorner]
      simp only [hadd21, triCorner_add_two, triCorner_self]
  intro a₁ a₂ h
  have hr : rawSym a₁ = rawSym a₂ := congrArg (fun e ↦ e.1.map sEqv) h
  rcases a₁ with ⟨p₁, c₁⟩ | ⟨⟩ <;> rcases a₂ with ⟨p₂, c₂⟩ | ⟨⟩
  · rw [hraw_inl, hraw_inl] at hr
    have hsp₁ := triAttachPair_spec hk H rc orient p₁
    have hsp₂ := triAttachPair_spec hk H rc orient p₂
    dsimp only at hsp₁ hsp₂
    obtain ⟨hne₁, hl1₁, hl2₁⟩ := hsp₁
    obtain ⟨_, hl1₂, hl2₂⟩ := hsp₂
    set w₁ := if c₁ = 0 then (triAttachPair hk H rc orient p₁).2
      else (triAttachPair hk H rc orient p₁).1
    set w₂ := if c₂ = 0 then (triAttachPair hk H rc orient p₂).2
      else (triAttachPair hk H rc orient p₂).1
    have hw₁ : triVertLevel H w₁ ≤ triForestDepth H p₁ := by dsimp [w₁]; split_ifs <;> assumption
    have hw₂ : triVertLevel H w₂ ≤ triForestDepth H p₂ := by dsimp [w₂]; split_ifs <;> assumption
    rcases Sym2.eq_iff.mp hr with ⟨hp, hw⟩ | ⟨hcross₁, hcross₂⟩
    · injection hp with hp_eq; subst hp_eq
      congr 2
      dsimp [w₁, w₂] at hw
      fin_cases c₁ <;> fin_cases c₂
      · rfl
      · exact absurd (by simpa using hw.symm) hne₁
      · exact absurd (by simpa using hw) hne₁
      · rfl
    · have hc₁ := congrArg (triVertLevel H) hcross₁
      have hc₂ := congrArg (triVertLevel H) hcross₂
      rw [triVertLevel_inr] at hc₁ hc₂; omega
  · rw [hraw_inl, hraw_inr] at hr
    rcases Sym2.eq_iff.mp hr with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact nomatch hc
  · rw [hraw_inr, hraw_inl] at hr
    rcases Sym2.eq_iff.mp hr with ⟨hc, _⟩ | ⟨_, hc⟩ <;> exact nomatch hc
  · rfl

private noncomputable def gluedTriEdgeEquivSym {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    ((Fin k × Fin 2) ⊕ Unit) ≃ (gluedTriDiagram hk H rc orient).graph.edgeFinset :=
  Equiv.ofBijective (gluedTriSymEdge hk H rc orient)
    ⟨gluedTriSymEdge_injective hk H rc orient, fun ⟨e, he⟩ ↦ by
      let D := gluedTriDiagram hk H rc orient
      obtain ⟨j, hj⟩ := (D.mem_edgeFinset_iff e).mp he
      obtain ⟨b, rfl⟩ := (D.mem_triEdges j e).mp hj
      exact ⟨triCornerSym H rc j b,
        Subtype.ext (gluedTriCorner_edge_eq_symEdge hk H rc orient j b).symm⟩⟩

private lemma corner_eq_gluedTriEdgeEquivSym_iff {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) (b : Fin 3)
    (a : (Fin k × Fin 2) ⊕ Unit) :
    s((gluedTriDiagram hk H rc orient).vmap j b,
      (gluedTriDiagram hk H rc orient).vmap j (b + 1)) =
      (gluedTriEdgeEquivSym hk H rc orient a).1 ↔
      triCornerSym H rc j b = a := by
  rw [gluedTriCorner_edge_eq_symEdge hk H rc orient j b]
  change (gluedTriEdgeEquivSym hk H rc orient (triCornerSym H rc j b)).1 =
      (gluedTriEdgeEquivSym hk H rc orient a).1 ↔ _
  rw [Subtype.val_inj, (gluedTriEdgeEquivSym hk H rc orient).injective.eq_iff]

private lemma gluedTriDiagram_isMaxTriTree {k : ℕ} (hk : 1 ≤ k)
    (H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (rc : Fin k → Fin 3)
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    (gluedTriDiagram hk H rc orient).IsMaxTriTree := by
  let D := gluedTriDiagram hk H rc orient
  have hV : D.V = k + 2 := by
    have hc := Fintype.card_congr (gluedTriDiagramEquiv hk H rc orient)
    rwa [Fintype.card_fin, card_gluedTriVertex] at hc
  let j₀ := minRoot hk H
  have hj₀ : j₀ ∈ H.roots := minRoot_mem_roots hk H
  let e₀ := (gluedTriEdgeEquivSym hk H rc orient (Sum.inr ())).1
  have hroot_mem : ∀ {j : Fin k}, j ∈ H.roots → e₀ ∈ D.triEdges j := fun {j} hj ↦ by
    have heq : s(D.vmap j (rc j), D.vmap j (rc j + 1)) = e₀ :=
      (corner_eq_gluedTriEdgeEquivSym_iff hk H rc orient j (rc j) (Sum.inr ())).mpr
        (by simp [triCornerSym, hj])
    exact heq ▸ (D.mem_triEdges j _).mpr ⟨rc j, rfl⟩
  have hreach_j₀ : ∀ d (j : Fin k), triForestDepth H j = d → D.stepGraph.Reachable j₀ j := by
    intro d; induction d with
    | zero =>
      intro j hd
      have hj : j ∈ H.roots := by
        by_contra hjr; have := triForestDepth_parent_add_one H hjr; omega
      rcases eq_or_ne j₀ j with rfl | hne
      · exact .rfl
      · exact SimpleGraph.Adj.reachable ((D.stepGraph_adj_iff j₀ j).mpr
          ⟨hne, Finset.not_disjoint_iff.mpr ⟨e₀, hroot_mem hj₀, hroot_mem hj⟩⟩)
    | succ d ih =>
      intro j hd
      by_cases hj : j ∈ H.roots
      · exfalso; have := triForestDepth_eq_zero_of_mem_roots H hj; omega
      · set p := H.isRootedForest.forestParent j
        have hdp : triForestDepth H p = d := by
          have := triForestDepth_parent_add_one H hj; dsimp only [p]; omega
        have hpj : p ≠ j := (H.isRootedForest.adj_forestParent_of_notMem_roots hj).ne.symm
        let c := H.parentEdgeLabel ⟨j, hj⟩
        let bp := nonAttachCorner (rc p) c
        let ep := (gluedTriEdgeEquivSym hk H rc orient (Sum.inl (p, c))).1
        have hj_ep : s(D.vmap j (rc j), D.vmap j (rc j + 1)) = ep :=
          (corner_eq_gluedTriEdgeEquivSym_iff hk H rc orient j (rc j) (Sum.inl (p, c))).mpr
            (by simp [triCornerSym, hj, p, c])
        have hp_ep : s(D.vmap p bp, D.vmap p (bp + 1)) = ep := rfl
        have hadj : D.stepGraph.Adj p j := (D.stepGraph_adj_iff p j).mpr
          ⟨hpj, Finset.not_disjoint_iff.mpr
            ⟨ep, hp_ep ▸ (D.mem_triEdges p _).mpr ⟨bp, rfl⟩,
              hj_ep ▸ (D.mem_triEdges j _).mpr ⟨rc j, rfl⟩⟩⟩
        exact (ih p hdp).trans hadj.reachable
  refine D.isMaxTriTree_iff.mpr ⟨?_, hV⟩
  rw [D.isEConnected_def]
  exact { preconnected := fun j₁ j₂ ↦ (hreach_j₀ _ j₁ rfl).symm.trans (hreach_j₀ _ j₂ rfl)
          nonempty := ⟨j₀⟩ }

private noncomputable def mkGluedMaxTriTree {k : ℕ} (hk : 1 ≤ k)
    (code : Σ H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3),
      (Fin k → Fin 3) × ({j : Fin k // j ≠ minRoot hk H} → Bool)) :
    Σ D : {D : TriDiagram k // D.IsMaxTriTree}, D.1.graph.edgeFinset :=
  ⟨⟨gluedTriDiagram hk code.1 code.2.1 code.2.2,
    gluedTriDiagram_isMaxTriTree hk code.1 code.2.1 code.2.2⟩,
    gluedTriEdgeEquivSym hk code.1 code.2.1 code.2.2 (Sum.inr ())⟩

/-- Triangle-edge bipartite incidence graph on `Fin k ⊕ D.graph.edgeFinset`. -/
def TriDiagram.incGraph {k : ℕ} (D : TriDiagram k) :
    SimpleGraph (Fin k ⊕ D.graph.edgeFinset) where
  Adj x y := match x, y with
    | Sum.inl j, Sum.inr e => e.1 ∈ D.triEdges j
    | Sum.inr e, Sum.inl j => e.1 ∈ D.triEdges j
    | _, _ => False
  symm := ⟨by rintro (j₁ | e₁) (j₂ | e₂) h <;> exact h⟩
  loopless := ⟨by rintro (j | e) h <;> exact h⟩

private lemma TriDiagram.IsMaxTriTree.incGraph_isTree {k : ℕ} {D : TriDiagram k}
    (hD : D.IsMaxTriTree) : D.incGraph.IsTree := by
  let clEqv := Equiv.ofBijective D.clusterOf hD.clusterOf_bijective
  let iso : D.incGraph ≃g D.clusterEdgeGraph :=
    { toEquiv := clEqv.sumCongr (Equiv.refl _)
      map_rel_iff' := fun {x y} ↦ by
        rcases x with j₁ | e₁ <;> rcases y with j₂ | e₂
        · simp [TriDiagram.incGraph]
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
            D.clusterEdgeGraph_adj_inl_inr]
          change e₂.1 ∈ D.clusterEdges (D.clusterOf j₁) ↔ e₂.1 ∈ D.triEdges j₁
          rw [D.clusterEdges_clusterOf]
        · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.refl_apply,
            D.clusterEdgeGraph_adj_inr_inl]
          change e₁.1 ∈ D.clusterEdges (D.clusterOf j₂) ↔ e₁.1 ∈ D.triEdges j₂
          rw [D.clusterEdges_clusterOf]
        · simp [TriDiagram.incGraph] }
  exact (SimpleGraph.Iso.isTree_iff iso).mpr hD.isSuperTriangleTree.clusterEdgeGraph_isTree

private noncomputable def triCornerEdgeEquiv {k : ℕ} (D : TriDiagram k) (j : Fin k) :
    Fin 3 ≃ D.triEdges j :=
  let f : Fin 3 → D.triEdges j := fun b ↦
    ⟨s(D.vmap j b, D.vmap j (b + 1)), (D.mem_triEdges j _).mpr ⟨b, rfl⟩⟩
  Equiv.ofBijective f (by
    classical
    exact (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨fun ⟨e, he⟩ ↦ let ⟨b, hb⟩ := (D.mem_triEdges j e).mp he; ⟨b, Subtype.ext hb.symm⟩,
       by rw [Fintype.card_fin, Fintype.card_coe, D.card_triEdges]⟩)

private lemma triCornerEdgeEquiv_apply_val {k : ℕ} (D : TriDiagram k) (j : Fin k) (b : Fin 3) :
    (triCornerEdgeEquiv D j b).1 = s(D.vmap j b, D.vmap j (b + 1)) := rfl

private lemma exists_triAttachEdge {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ : D.1.graph.edgeFinset) (j : Fin k) :
    ∃ e : D.1.graph.edgeFinset,
      D.2.incGraph_isTree.rootParent (Sum.inr e₀) (Sum.inl j) = Sum.inr e ∧
        e.1 ∈ D.1.triEdges j := by
  let hInc := D.2.incGraph_isTree
  have hadj := hInc.adj_rootParent_of_ne (r := Sum.inr e₀) (v := Sum.inl j) (by simp)
  rcases hp : hInc.rootParent (Sum.inr e₀) (Sum.inl j) with j' | e
  · rw [hp] at hadj; exact False.elim hadj
  · rw [hp] at hadj; exact ⟨e, rfl, hadj⟩

private noncomputable def triAttachEdge {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ : D.1.graph.edgeFinset) (j : Fin k) : D.1.graph.edgeFinset :=
  (exists_triAttachEdge D e₀ j).choose

private lemma triAttachEdge_spec {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ : D.1.graph.edgeFinset) (j : Fin k) :
    D.2.incGraph_isTree.rootParent (Sum.inr e₀) (Sum.inl j) =
        Sum.inr (triAttachEdge D e₀ j) ∧
      (triAttachEdge D e₀ j).1 ∈ D.1.triEdges j :=
  (exists_triAttachEdge D e₀ j).choose_spec

private lemma exists_parentTriOfEdge {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ e : D.1.graph.edgeFinset) (hne : e ≠ e₀) :
    ∃ p : Fin k,
      D.2.incGraph_isTree.rootParent (Sum.inr e₀) (Sum.inr e) = Sum.inl p ∧
        e.1 ∈ D.1.triEdges p ∧ e ≠ triAttachEdge D e₀ p ∧
        D.1.incGraph.dist (Sum.inl p) (Sum.inr e₀) + 1 =
          D.1.incGraph.dist (Sum.inr e) (Sum.inr e₀) := by
  let hInc := D.2.incGraph_isTree
  have hne_sum : (Sum.inr e : Fin k ⊕ D.1.graph.edgeFinset) ≠ Sum.inr e₀ :=
    fun h ↦ hne (Sum.inr.inj h)
  have hadj := hInc.adj_rootParent_of_ne hne_sum
  have hdist := hInc.dist_rootParent_add_one hne_sum
  rcases hp : hInc.rootParent (Sum.inr e₀) (Sum.inr e) with p₀ | e'
  · rw [hp] at hadj hdist
    obtain ⟨hp_att, _⟩ := triAttachEdge_spec D e₀ p₀
    have hdist_p := hInc.dist_rootParent_add_one (r := Sum.inr e₀) (v := Sum.inl p₀) (by simp)
    rw [hp_att] at hdist_p
    refine ⟨p₀, rfl, hadj, fun heq ↦ ?_, hdist⟩
    rw [← heq] at hdist_p; omega
  · rw [hp] at hadj; exact False.elim hadj

private noncomputable def parentTriOfEdge {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ e : D.1.graph.edgeFinset) (hne : e ≠ e₀) : Fin k :=
  (exists_parentTriOfEdge D e₀ e hne).choose

private lemma parentTriOfEdge_spec {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ e : D.1.graph.edgeFinset) (hne : e ≠ e₀) :
    let p := parentTriOfEdge D e₀ e hne
    D.2.incGraph_isTree.rootParent (Sum.inr e₀) (Sum.inr e) = Sum.inl p ∧
      e.1 ∈ D.1.triEdges p ∧ e ≠ triAttachEdge D e₀ p ∧
      D.1.incGraph.dist (Sum.inl p) (Sum.inr e₀) + 1 =
        D.1.incGraph.dist (Sum.inr e) (Sum.inr e₀) :=
  (exists_parentTriOfEdge D e₀ e hne).choose_spec

private noncomputable def extractedTriRootCorner {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ : D.1.graph.edgeFinset) (j : Fin k) : Fin 3 :=
  (triCornerEdgeEquiv D.1 j).symm ⟨(triAttachEdge D e₀ j).1, (triAttachEdge_spec D e₀ j).2⟩

private noncomputable def extractedTriRoots {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ : D.1.graph.edgeFinset) : Set (Fin k) :=
  {j : Fin k | triAttachEdge D e₀ j = e₀}

private noncomputable def extractedTriOptParent {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ : D.1.graph.edgeFinset) : Option (Fin k) → Option (Fin k)
  | none => none
  | some j =>
      if hj : triAttachEdge D e₀ j = e₀ then none
      else some (parentTriOfEdge D e₀ (triAttachEdge D e₀ j) hj)

private lemma extractedTriOptParent_reach {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ : D.1.graph.edgeFinset) (x : Option (Fin k)) :
    ∃ m, (extractedTriOptParent D e₀)^[m] x = none := by
  rcases x with _ | j
  · exact ⟨0, rfl⟩
  · suffices ∀ d (j : Fin k), D.1.incGraph.dist (Sum.inl j) (Sum.inr e₀) ≤ d →
        ∃ m, (extractedTriOptParent D e₀)^[m] (some j) = none from this _ j le_rfl
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hle
      by_cases hj : triAttachEdge D e₀ j = e₀
      · exact ⟨1, by simp [extractedTriOptParent, hj]⟩
      · let hInc := D.2.incGraph_isTree
        obtain ⟨hp_att, _⟩ := triAttachEdge_spec D e₀ j
        have hd1 := hInc.dist_rootParent_add_one (r := Sum.inr e₀) (v := Sum.inl j) (by simp)
        rw [hp_att] at hd1
        obtain ⟨_, _, _, hd2⟩ := parentTriOfEdge_spec D e₀ (triAttachEdge D e₀ j) hj
        obtain ⟨m, hm⟩ := ih _ (by omega)
          (parentTriOfEdge D e₀ (triAttachEdge D e₀ j) hj) le_rfl
        exact ⟨m + 1, by rw [Function.iterate_succ_apply]; simp [extractedTriOptParent, hj, hm]⟩

private noncomputable def extractedTriForestGraph {k : ℕ}
    (D : {D : TriDiagram k // D.IsMaxTriTree}) (e₀ : D.1.graph.edgeFinset) : SimpleGraph (Fin k) :=
  (SimpleGraph.graphOfParentMap (extractedTriOptParent D e₀)).comap Option.some

private lemma extractedTriIsRootedForest {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ : D.1.graph.edgeFinset) :
    (extractedTriForestGraph D e₀).IsRootedForest (extractedTriRoots D e₀) := by
  have hTOpt : (SimpleGraph.graphOfParentMap (extractedTriOptParent D e₀)).IsTree :=
    SimpleGraph.isTree_graphOfParentMap rfl (extractedTriOptParent_reach D e₀)
  have hroots_eq : {j : Fin k |
      (SimpleGraph.graphOfParentMap (extractedTriOptParent D e₀)).Adj none (some j)} =
      extractedTriRoots D e₀ := by
    ext j; simp only [SimpleGraph.graphOfParentMap_adj, ne_eq, reduceCtorEq, not_false_eq_true,
      true_and, false_or, extractedTriRoots, Set.mem_ofPred_eq, extractedTriOptParent]
    split_ifs with hj <;> simp [hj]
  exact hroots_eq ▸ SimpleGraph.isRootedForest_of_optionTree hTOpt

private lemma tri_walk_map_concat_snd_eq {V : Type*} {G : SimpleGraph V}
    {T : SimpleGraph (Option V)} (hom : G →g T) (h_hom : ∀ x, hom x = some x) {a b : V}
    (p : G.Walk a b) (hne : a ≠ b) (hadj : T.Adj (hom b) none) :
    ((p.map hom).concat hadj).snd = some p.snd := by
  cases p with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [h_hom]

private lemma extractedTriForestParent_eq {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ : D.1.graph.edgeFinset) {j : Fin k} (hj : j ∉ extractedTriRoots D e₀) :
    (extractedTriIsRootedForest D e₀).forestParent j =
      parentTriOfEdge D e₀ (triAttachEdge D e₀ j) hj := by
  have hj_att : triAttachEdge D e₀ j ≠ e₀ := hj
  let qOpt := extractedTriOptParent D e₀
  let TOpt := SimpleGraph.graphOfParentMap qOpt
  have hTOpt : TOpt.IsTree :=
    SimpleGraph.isTree_graphOfParentMap rfl (extractedTriOptParent_reach D e₀)
  have hq_rootParent : hTOpt.rootParent none = qOpt :=
    congrArg Subtype.val
      ((SimpleGraph.rootedTreeEquivParentMap (r := (none : Option (Fin k)))).right_inv
        ⟨qOpt, rfl, extractedTriOptParent_reach D e₀⟩)
  let hF := extractedTriIsRootedForest D e₀
  let r₀ := hF.rootOf j
  let pF := (hF.reachable_rootOf j).exists_path_of_dist.choose
  have hpF_path := (hF.reachable_rootOf j).exists_path_of_dist.choose_spec.1
  let hom : extractedTriForestGraph D e₀ →g TOpt := ⟨Option.some, fun h ↦ h⟩
  have hadj_rn : TOpt.Adj (some r₀) none := by
    have hr₀ : triAttachEdge D e₀ r₀ = e₀ := hF.rootOf_mem_roots j
    simp [TOpt, SimpleGraph.graphOfParentMap_adj, qOpt, extractedTriOptParent, hr₀]
  have hnone_not : none ∉ (pF.map hom).support := fun hm ↦ by
    rw [SimpleGraph.Walk.support_map] at hm
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hm; exact Option.some_ne_none z hz
  let pT : TOpt.Walk (some j) none := (pF.map hom).concat hadj_rn
  have hpT_path : pT.IsPath := (hpF_path.map (Option.some_injective _)).concat hnone_not hadj_rn
  let pOpt := (hTOpt.connected (some j) none).exists_path_of_dist.choose
  have hpOpt_path := (hTOpt.connected (some j) none).exists_path_of_dist.choose_spec.1
  have hp_same : pOpt = pT := Subtype.ext_iff.mp
    (hTOpt.isAcyclic.subsingleton_path (some j) none |>.elim ⟨pOpt, hpOpt_path⟩ ⟨pT, hpT_path⟩)
  have hne_r : j ≠ r₀ := fun h ↦ hj (h ▸ hF.rootOf_mem_roots j)
  have hsnd_T : pT.snd = some (hF.forestParent j) :=
    tri_walk_map_concat_snd_eq hom (fun _ ↦ rfl) pF hne_r hadj_rn
  have hsnd_Opt : pOpt.snd = qOpt (some j) := congrFun hq_rootParent (some j)
  have hq_val : qOpt (some j) =
      some (parentTriOfEdge D e₀ (triAttachEdge D e₀ j) hj_att) := by
    dsimp [qOpt, extractedTriOptParent]; simp only [hj_att, ↓reduceDIte]
  exact Option.some_injective _ (hsnd_T.symm.trans
    ((congrArg SimpleGraph.Walk.snd hp_same).symm.trans (hsnd_Opt.trans hq_val)))

private noncomputable def extractedTriForest {k : ℕ} (D : {D : TriDiagram k // D.IsMaxTriTree})
    (e₀ : D.1.graph.edgeFinset) : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3) where
  graph := extractedTriForestGraph D e₀
  roots := extractedTriRoots D e₀
  isRootedForest := extractedTriIsRootedForest D e₀
  parentEdgeLabel := fun ⟨j, hj⟩ ↦
    let p := parentTriOfEdge D e₀ (triAttachEdge D e₀ j) hj
    let hspec := parentTriOfEdge_spec D e₀ (triAttachEdge D e₀ j) hj
    let bp : Fin 3 := (triCornerEdgeEquiv D.1 p).symm ⟨(triAttachEdge D e₀ j).1, hspec.2.1⟩
    have hbp_ne : bp ≠ extractedTriRootCorner D e₀ p := fun heq ↦ hspec.2.2.1 <| Subtype.ext <| by
      have h1 := congrArg Subtype.val ((triCornerEdgeEquiv D.1 p).apply_symm_apply
        ⟨(triAttachEdge D e₀ j).1, hspec.2.1⟩)
      have h2 := congrArg Subtype.val ((triCornerEdgeEquiv D.1 p).apply_symm_apply
        ⟨(triAttachEdge D e₀ p).1, (triAttachEdge_spec D e₀ p).2⟩)
      exact h1.symm.trans ((congrArg (fun x ↦ ((triCornerEdgeEquiv D.1 p) x).1) heq).trans h2)
    (nonAttachCornerEquiv (extractedTriRootCorner D e₀ p)).symm ⟨bp, hbp_ne⟩

private noncomputable def extractTriForestOfRooted {k : ℕ} (hk : 1 ≤ k)
    (D : {D : TriDiagram k // D.IsMaxTriTree}) (e₀ : D.1.graph.edgeFinset) :
    Σ H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3),
      (Fin k → Fin 3) × ({j : Fin k // j ≠ minRoot hk H} → Bool) := by
  classical
  let H := extractedTriForest D e₀
  let rc := extractedTriRootCorner D e₀
  let j₀ := minRoot hk H
  exact ⟨H, rc, fun ⟨j, _⟩ ↦
    if hj : j ∈ H.roots then
      decide (D.1.vmap j (rc j) = D.1.vmap j₀ (rc j₀ + 1))
    else
      let p := H.isRootedForest.forestParent j
      let c := H.parentEdgeLabel ⟨j, hj⟩
      let bp := nonAttachCorner (rc p) c
      decide (D.1.vmap j (rc j) = D.1.vmap p (bp + 1))⟩

private lemma extractTriForestOfRooted_mkGluedMaxTriTree {k : ℕ} (hk : 1 ≤ k)
    (code : Σ H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3),
      (Fin k → Fin 3) × ({j : Fin k // j ≠ minRoot hk H} → Bool)) :
    extractTriForestOfRooted hk (mkGluedMaxTriTree hk code).1
      (mkGluedMaxTriTree hk code).2 = code := by
  classical
  rcases code with ⟨H, rc, orient⟩
  let D : {Dx : TriDiagram k // Dx.IsMaxTriTree} :=
    ⟨gluedTriDiagram hk H rc orient, gluedTriDiagram_isMaxTriTree hk H rc orient⟩
  let edgeEqv := gluedTriEdgeEquivSym hk H rc orient
  let e₀ : D.1.graph.edgeFinset := edgeEqv (Sum.inr ())
  have hmk_eq : mkGluedMaxTriTree hk ⟨H, rc, orient⟩ = ⟨D, e₀⟩ := rfl
  rw [hmk_eq]
  let sEquiv : Fin D.1.V ≃ GluedTriVertex k := gluedTriDiagramEquiv hk H rc orient
  have hvmap_s : ∀ j b, sEquiv (D.1.vmap j b) = gluedTriRaw hk H rc orient j b :=
    gluedTriDiagramEquiv_vmap hk H rc orient
  let qInc : Fin k ⊕ D.1.graph.edgeFinset → Fin k ⊕ D.1.graph.edgeFinset
    | Sum.inl j =>
        if hj : j ∈ H.roots then Sum.inr e₀
        else Sum.inr (edgeEqv (Sum.inl (H.isRootedForest.forestParent j,
          H.parentEdgeLabel ⟨j, hj⟩)))
    | Sum.inr e =>
        match edgeEqv.symm e with
        | Sum.inr () => Sum.inr e₀
        | Sum.inl (p, _) => Sum.inl p
  have hqInc_reach : ∀ x, ∃ m, qInc^[m] x = Sum.inr e₀ := by
    suffices ∀ d (j : Fin k), triForestDepth H j ≤ d → ∃ m, qInc^[m] (Sum.inl j) = Sum.inr e₀ by
      rintro (j | e)
      · exact this _ j le_rfl
      · rcases hsym : edgeEqv.symm e with ⟨p, c⟩ | ⟨⟩
        · obtain ⟨m, hm⟩ := this _ p le_rfl
          exact ⟨m + 1, by rw [Function.iterate_succ_apply]; dsimp [qInc]; rw [hsym, hm]⟩
        · exact ⟨1, by dsimp [qInc]; rw [hsym]⟩
    intro d; induction d with
    | zero =>
      intro j hd
      have hj : j ∈ H.roots := by
        by_contra hjr; have := triForestDepth_parent_add_one H hjr; omega
      exact ⟨1, by dsimp [qInc]; simp [hj]⟩
    | succ d ih =>
      intro j hd
      by_cases hj : j ∈ H.roots
      · exact ⟨1, by dsimp [qInc]; simp [hj]⟩
      · have hdp := triForestDepth_parent_add_one H hj
        obtain ⟨m, hm⟩ := ih (H.isRootedForest.forestParent j) (by omega)
        refine ⟨m + 2, ?_⟩
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        dsimp [qInc]; simp only [hj, ↓reduceDIte, Equiv.symm_apply_apply]; exact hm
  have hInc_eq_q : D.1.incGraph = SimpleGraph.graphOfParentMap qInc := by
    ext x y; rw [SimpleGraph.graphOfParentMap_adj]
    rcases x with j₁ | e₁ <;> rcases y with j₂ | e₂
    · simp only [TriDiagram.incGraph, false_iff, not_and]; intro _ h
      rcases h with h | h <;> (dsimp [qInc] at h; split_ifs at h)
    · change e₂.1 ∈ D.1.triEdges j₁ ↔
        Sum.inl j₁ ≠ Sum.inr e₂ ∧ (qInc (Sum.inl j₁) = Sum.inr e₂ ∨ qInc (Sum.inr e₂) = Sum.inl j₁)
      rw [and_iff_right (Sum.inl_ne_inr : (Sum.inl j₁ : Fin k ⊕ D.1.graph.edgeFinset) ≠ Sum.inr e₂)]
      obtain ⟨a₂, rfl⟩ := edgeEqv.surjective e₂
      rw [D.1.mem_triEdges]
      have hcorner₂ (b : Fin 3) : (edgeEqv a₂).1 = s(D.1.vmap j₁ b, D.1.vmap j₁ (b + 1)) ↔
          triCornerSym H rc j₁ b = a₂ :=
        eq_comm.trans (corner_eq_gluedTriEdgeEquivSym_iff hk H rc orient j₁ b a₂)
      simp_rw [hcorner₂]
      dsimp [qInc]; rw [Equiv.symm_apply_apply]
      constructor
      · rintro ⟨b, rfl⟩; dsimp [triCornerSym]
        by_cases hb : b = rc j₁
        · subst hb; simp only [↓reduceDIte]; left; split_ifs <;> rfl
        · simp only [hb, ↓reduceDIte]; right; trivial
      · rintro (h | h)
        · refine ⟨rc j₁, ?_⟩; dsimp [triCornerSym]; simp only [↓reduceDIte]
          by_cases hj : j₁ ∈ H.roots <;> simp only [hj, ↓reduceDIte] at h ⊢
          · exact edgeEqv.injective (Sum.inr.inj h)
          · exact edgeEqv.injective (Sum.inr.inj h)
        · rcases a₂ with ⟨p, c⟩ | ⟨⟩
          · injection h with hp; subst hp
            refine ⟨nonAttachCorner (rc p) c, ?_⟩
            have hb : nonAttachCorner (rc p) c ≠ rc p := (nonAttachCornerEquiv (rc p) c).2
            dsimp [triCornerSym]; simp only [hb, ↓reduceDIte]
            congr 1; congr 1
            exact (nonAttachCornerEquiv (rc p)).symm_apply_apply c
          · exact nomatch h
    · change e₁.1 ∈ D.1.triEdges j₂ ↔
        Sum.inr e₁ ≠ Sum.inl j₂ ∧ (qInc (Sum.inr e₁) = Sum.inl j₂ ∨ qInc (Sum.inl j₂) = Sum.inr e₁)
      rw [and_iff_right (Sum.inr_ne_inl : (Sum.inr e₁ : Fin k ⊕ D.1.graph.edgeFinset) ≠ Sum.inl j₂)]
      obtain ⟨a₁, rfl⟩ := edgeEqv.surjective e₁
      rw [D.1.mem_triEdges]
      have hcorner₁ (b : Fin 3) : (edgeEqv a₁).1 = s(D.1.vmap j₂ b, D.1.vmap j₂ (b + 1)) ↔
          triCornerSym H rc j₂ b = a₁ :=
        eq_comm.trans (corner_eq_gluedTriEdgeEquivSym_iff hk H rc orient j₂ b a₁)
      simp_rw [hcorner₁]
      dsimp [qInc]; rw [Equiv.symm_apply_apply]
      constructor
      · rintro ⟨b, rfl⟩; dsimp [triCornerSym]
        by_cases hb : b = rc j₂
        · subst hb; simp only [↓reduceDIte]; right; split_ifs <;> rfl
        · simp only [hb, ↓reduceDIte]; left; trivial
      · rintro (h | h)
        · rcases a₁ with ⟨p, c⟩ | ⟨⟩
          · injection h with hp; subst hp
            refine ⟨nonAttachCorner (rc p) c, ?_⟩
            have hb : nonAttachCorner (rc p) c ≠ rc p := (nonAttachCornerEquiv (rc p) c).2
            dsimp [triCornerSym]; simp only [hb, ↓reduceDIte]
            congr 1; congr 1
            exact (nonAttachCornerEquiv (rc p)).symm_apply_apply c
          · exact nomatch h
        · refine ⟨rc j₂, ?_⟩; dsimp [triCornerSym]; simp only [↓reduceDIte]
          by_cases hj : j₂ ∈ H.roots <;> simp only [hj, ↓reduceDIte] at h ⊢
          · exact edgeEqv.injective (Sum.inr.inj h)
          · exact edgeEqv.injective (Sum.inr.inj h)
    · simp only [TriDiagram.incGraph, false_iff, not_and]
      rintro hne (h | h)
      · dsimp [qInc] at h
        rcases hs : edgeEqv.symm e₁ with ⟨p, c⟩ | ⟨⟩ <;> rw [hs] at h
        · exact nomatch h
        · injection h with he; subst he
          have he₁ : e₁ = e₀ := edgeEqv.symm.injective (hs.trans (edgeEqv.symm_apply_apply _).symm)
          exact hne (congrArg Sum.inr he₁)
      · dsimp [qInc] at h
        rcases hs : edgeEqv.symm e₂ with ⟨p, c⟩ | ⟨⟩ <;> rw [hs] at h
        · exact nomatch h
        · injection h with he; subst he
          have he₂ : e₂ = e₀ := edgeEqv.symm.injective (hs.trans (edgeEqv.symm_apply_apply _).symm)
          exact hne (congrArg Sum.inr he₂.symm)
  have hrootParent_eq : D.2.incGraph_isTree.rootParent (Sum.inr e₀) = qInc := by
    have hfixed : qInc (Sum.inr e₀) = Sum.inr e₀ := by
      dsimp [qInc, e₀]; rw [Equiv.symm_apply_apply]
    have h1 : ∀ (G : SimpleGraph (Fin k ⊕ D.1.graph.edgeFinset)) (hT : G.IsTree),
        G = SimpleGraph.graphOfParentMap qInc → hT.rootParent (Sum.inr e₀) = qInc := by
      rintro _ hT rfl
      exact congrArg Subtype.val ((SimpleGraph.rootedTreeEquivParentMap (r := Sum.inr e₀)).right_inv
        ⟨qInc, hfixed, hqInc_reach⟩)
    exact h1 D.1.incGraph D.2.incGraph_isTree hInc_eq_q
  have hatt_eq : ∀ j : Fin k, triAttachEdge D e₀ j =
      if hj : j ∈ H.roots then e₀
      else edgeEqv (Sum.inl (H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj⟩)) :=
    fun j ↦ by
      have hspec := (triAttachEdge_spec D e₀ j).1
      rw [congrFun hrootParent_eq] at hspec
      dsimp [qInc] at hspec
      split_ifs at hspec ⊢ with hj <;> exact (Sum.inr.inj hspec).symm
  have hroots_ext : extractedTriRoots D e₀ = H.roots := by
    ext j; simp only [extractedTriRoots, Set.mem_ofPred_eq, hatt_eq]
    by_cases hj : j ∈ H.roots
    · simp [hj]
    · simp only [hj, ↓reduceDIte, iff_false]; intro h
      exact absurd (edgeEqv.injective h) (by simp)
  have hparent_ext : ∀ {j : Fin k} (hj : j ∉ extractedTriRoots D e₀),
      parentTriOfEdge D e₀ (triAttachEdge D e₀ j) hj = H.isRootedForest.forestParent j :=
    fun {j} hj ↦ by
      have hj_not : j ∉ H.roots := hroots_ext ▸ hj
      have hspec := (parentTriOfEdge_spec D e₀ (triAttachEdge D e₀ j) hj).1
      rw [congrFun hrootParent_eq] at hspec
      have hatt_j : triAttachEdge D e₀ j =
          edgeEqv (Sum.inl (H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj_not⟩)) := by
        rw [hatt_eq j]; simp [hj_not]
      conv_lhs at hspec => rw [hatt_j]
      dsimp [qInc] at hspec; rw [edgeEqv.symm_apply_apply] at hspec
      exact (Sum.inl.inj hspec).symm
  have hgraph_ext : (extractedTriForest D e₀).graph = H.graph := by
    have h1 : H.graph = SimpleGraph.graphOfParentMap
        (fun j : Fin k ↦ if j ∈ H.roots then j else H.isRootedForest.forestParent j) := by
      ext u v; rw [SimpleGraph.graphOfParentMap_adj]; constructor
      · intro huv; refine ⟨H.graph.ne_of_adj huv, ?_⟩
        let x := H.isRootedForest.edgeEquivNonRoot ⟨s(u, v), huv⟩
        have hx : s(u, v) = s(x.1, H.isRootedForest.forestParent x.1) := by
          have hs := H.isRootedForest.edgeEquivNonRoot_symm_apply x
          rwa [Equiv.symm_apply_apply] at hs
        rcases Sym2.eq_iff.mp hx with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · left; rw [hu, hv]; simp [x.2]
        · right; rw [hu, hv]; simp [x.2]
      · rintro ⟨hne, h | h⟩
        · by_cases hur : u ∈ H.roots
          · simp only [hur, ↓reduceIte] at h; exact absurd h hne
          · simp only [hur, ↓reduceIte] at h; rw [← h]
            exact H.isRootedForest.adj_forestParent_of_notMem_roots hur
        · by_cases hvr : v ∈ H.roots
          · simp only [hvr, ↓reduceIte] at h; exact absurd h.symm hne
          · simp only [hvr, ↓reduceIte] at h; rw [← h]
            exact (H.isRootedForest.adj_forestParent_of_notMem_roots hvr).symm
    ext u v
    rw [h1, SimpleGraph.graphOfParentMap_adj]
    dsimp [extractedTriForest, extractedTriForestGraph, SimpleGraph.comap]
    rw [SimpleGraph.graphOfParentMap_adj]
    simp only [ne_eq, Option.some.injEq]
    refine and_congr_right fun huv_ne ↦ ?_
    have hq_u : extractedTriOptParent D e₀ (some u) = some v ↔
        (if u ∈ H.roots then u else H.isRootedForest.forestParent u) = v := by
      dsimp [extractedTriOptParent]
      by_cases hur : u ∈ H.roots
      · have hau : triAttachEdge D e₀ u = e₀ := by rw [hatt_eq u]; simp [hur]
        simp [hau, hur, huv_ne]
      · have hau : triAttachEdge D e₀ u ≠ e₀ := fun h ↦ hur (hroots_ext ▸ h)
        simp [hau, hur, hparent_ext hau]
    have hq_v : extractedTriOptParent D e₀ (some v) = some u ↔
        (if v ∈ H.roots then v else H.isRootedForest.forestParent v) = u := by
      dsimp [extractedTriOptParent]
      by_cases hvr : v ∈ H.roots
      · have hav : triAttachEdge D e₀ v = e₀ := by rw [hatt_eq v]; simp [hvr]
        simp [hav, hvr, Ne.symm huv_ne]
      · have hav : triAttachEdge D e₀ v ≠ e₀ := fun h ↦ hvr (hroots_ext ▸ h)
        simp [hav, hvr, hparent_ext hav]
    exact or_congr hq_u hq_v
  have hrc_ext : extractedTriRootCorner D e₀ = rc := by
    funext j; dsimp [extractedTriRootCorner]
    apply (triCornerEdgeEquiv D.1 j).injective
    rw [Equiv.apply_symm_apply]; apply Subtype.ext
    change (triAttachEdge D e₀ j).1 = s(D.1.vmap j (rc j), D.1.vmap j (rc j + 1))
    rw [hatt_eq j]; symm
    split_ifs with hj
    · exact (corner_eq_gluedTriEdgeEquivSym_iff hk H rc orient j (rc j) (Sum.inr ())).mpr
        (by simp [triCornerSym, hj])
    · exact (corner_eq_gluedTriEdgeEquivSym_iff hk H rc orient j (rc j)
        (Sum.inl (H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj⟩))).mpr
        (by simp [triCornerSym, hj])
  have hH_ext : extractedTriForest D e₀ = H := by
    have hroots_ext' : (extractedTriForest D e₀).roots = H.roots := hroots_ext
    refine HeteroDecoratedRootedForest.ext hgraph_ext hroots_ext' ?_
    refine heq_of_cast_eq
      (congrArg (fun R : Set (Fin k) ↦ {v : Fin k // v ∉ R} → Fin 2) hroots_ext') ?_
    funext ⟨j, hj⟩
    have hcast_val : ∀ (R₁ R₂ : Set (Fin k)) (_ : R₁ = R₂)
        (f₁ : {v : Fin k // v ∉ R₁} → Fin 2)
        (heq_t : ({v : Fin k // v ∉ R₁} → Fin 2) = ({v : Fin k // v ∉ R₂} → Fin 2))
        (hj₁ : j ∉ R₁) (hj₂ : j ∉ R₂),
        cast heq_t f₁ ⟨j, hj₂⟩ = f₁ ⟨j, hj₁⟩ := by rintro _ _ rfl _ _ _ _; rfl
    have hj' : j ∉ (extractedTriForest D e₀).roots := hroots_ext' ▸ hj
    rw [hcast_val _ _ hroots_ext' _ _ hj' hj]
    dsimp [extractedTriForest]
    let p := parentTriOfEdge D e₀ (triAttachEdge D e₀ j) hj'
    have hp_eq : p = H.isRootedForest.forestParent j := hparent_ext hj'
    let hspec := parentTriOfEdge_spec D e₀ (triAttachEdge D e₀ j) hj'
    let bp : Fin 3 := (triCornerEdgeEquiv D.1 p).symm ⟨(triAttachEdge D e₀ j).1, hspec.2.1⟩
    have hbp_eq : bp = nonAttachCorner (rc p) (H.parentEdgeLabel ⟨j, hj⟩) := by
      have hatt_j : triAttachEdge D e₀ j =
          edgeEqv (Sum.inl (H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj⟩)) := by
        rw [hatt_eq j]; simp [hj]
      have hstep_eq : s(D.1.vmap p bp, D.1.vmap p (bp + 1)) =
          (edgeEqv (Sum.inl (H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj⟩))).1 := by
        rw [← triCornerEdgeEquiv_apply_val D.1 p bp]
        exact (congrArg Subtype.val ((triCornerEdgeEquiv D.1 p).apply_symm_apply _)).trans
          (congrArg Subtype.val hatt_j)
      have h1 : s(D.1.vmap p bp, D.1.vmap p (bp + 1)) =
          (edgeEqv (Sum.inl (p, H.parentEdgeLabel ⟨j, hj⟩))).1 := by
        simpa [hp_eq] using hstep_eq
      exact (triCornerEdgeEquiv D.1 p).injective (Subtype.ext h1)
    have hrc_p : extractedTriRootCorner D e₀ p = rc p := congrFun hrc_ext p
    have hsub : ∀ (a₁ a₂ : Fin 3) (ha : a₁ = a₂) (b₁ : {b : Fin 3 // b ≠ a₁}),
        (nonAttachCornerEquiv a₁).symm b₁ =
          (nonAttachCornerEquiv a₂).symm ⟨b₁.1, ha ▸ b₁.2⟩ := by
      rintro _ _ rfl _; rfl
    rw [hsub _ (rc p) hrc_p]
    exact ((nonAttachCornerEquiv (rc p)).symm_apply_eq).mpr (Subtype.ext hbp_eq)
  dsimp only [extractTriForestOfRooted]
  refine Sigma.ext hH_ext (heq_of_cast_eq (by dsimp only; rw [hH_ext]) ?_)
  have hpair : ∀ (Hx : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)) (hh : H = Hx)
      (rcx : Fin k → Fin 3) (_ : rc = rcx),
      cast (by rw [← hh])
        (rcx, fun x : {j : Fin k // j ≠ minRoot hk Hx} ↦
          if hj : x.1 ∈ Hx.roots then
            decide (D.1.vmap x.1 (rcx x.1) = D.1.vmap (minRoot hk Hx) (rcx (minRoot hk Hx) + 1))
          else
            let p := Hx.isRootedForest.forestParent x.1
            let c := Hx.parentEdgeLabel ⟨x.1, hj⟩
            let bp := nonAttachCorner (rcx p) c
            decide (D.1.vmap x.1 (rcx x.1) = D.1.vmap p (bp + 1))) =
        (rc, orient) := by
    intro Hx hh rcx hrc; subst hh; subst hrc
    dsimp only [cast_eq]
    refine Prod.ext rfl (funext fun ⟨j, hjm⟩ ↦ ?_)
    by_cases hj : j ∈ H.roots
    · simp only [hj, ↓reduceDIte]
      suffices (D.1.vmap j (rc j) = D.1.vmap (minRoot hk H) (rc (minRoot hk H) + 1)) ↔
          orient ⟨j, hjm⟩ = true by
        cases hb : orient ⟨j, hjm⟩
        · exact decide_eq_false (by rw [this, hb]; decide)
        · exact decide_eq_true (this.mpr hb)
      rw [← sEquiv.injective.eq_iff, hvmap_s, hvmap_s]; dsimp [gluedTriRaw]
      rw [triCorner_self, triCorner_add_one,
        triAttachPair_of_mem_roots hk H rc orient hj,
        triAttachPair_of_mem_roots hk H rc orient (minRoot_mem_roots hk H)]
      simp only [hjm, ↓reduceDIte]; cases orient ⟨j, hjm⟩ <;> simp
    · simp only [hj, ↓reduceDIte]
      let p := H.isRootedForest.forestParent j
      let c := H.parentEdgeLabel ⟨j, hj⟩
      let bp := nonAttachCorner (rc p) c
      suffices (D.1.vmap j (rc j) = D.1.vmap p (bp + 1)) ↔ orient ⟨j, hjm⟩ = true by
        cases hb : orient ⟨j, hjm⟩
        · exact decide_eq_false (by rw [this, hb]; decide)
        · exact decide_eq_true (this.mpr hb)
      rw [← sEquiv.injective.eq_iff, hvmap_s, hvmap_s]; dsimp [gluedTriRaw]
      rw [triCorner_self, triAttachPair_of_notMem_roots hk H rc orient hj]
      simp only [hjm, ↓reduceDIte]
      have hbp_ne : bp ≠ bp + 1 := fin3_ne_add_one bp
      have huv_ne : gluedTriRaw hk H rc orient p bp ≠ gluedTriRaw hk H rc orient p (bp + 1) :=
        gluedTriRaw_proper hk H rc orient p bp (bp + 1) hbp_ne
      dsimp [gluedTriRaw] at huv_ne
      cases orient ⟨j, hjm⟩
      · simp only [Bool.false_eq_true, iff_false]; exact huv_ne
      · simp only [iff_true]; exact rfl
  exact hpair (extractedTriForest D e₀) hH_ext.symm (extractedTriRootCorner D e₀) hrc_ext.symm

private lemma mkGluedMaxTriTree_extractTriForestOfRooted {k : ℕ} (hk : 1 ≤ k)
    (de : Σ D : {D : TriDiagram k // D.IsMaxTriTree}, D.1.graph.edgeFinset) :
    mkGluedMaxTriTree hk (extractTriForestOfRooted hk de.1 de.2) = de := by
  classical
  rcases de with ⟨D, e₀⟩
  let H := extractedTriForest D e₀
  let rc := extractedTriRootCorner D e₀
  let orient : {j : Fin k // j ≠ minRoot hk H} → Bool := fun ⟨j, _⟩ ↦
    if hj : j ∈ H.roots then
      decide (D.1.vmap j (rc j) = D.1.vmap (minRoot hk H) (rc (minRoot hk H) + 1))
    else
      let p := H.isRootedForest.forestParent j
      let c := H.parentEdgeLabel ⟨j, hj⟩
      let bp := nonAttachCorner (rc p) c
      decide (D.1.vmap j (rc j) = D.1.vmap p (bp + 1))
  have hcode_eq : extractTriForestOfRooted hk D e₀ = ⟨H, rc, orient⟩ := rfl
  rw [hcode_eq]
  let φ : GluedTriVertex k → Fin D.1.V
    | Sum.inl false => D.1.vmap (minRoot hk H) (rc (minRoot hk H))
    | Sum.inl true => D.1.vmap (minRoot hk H) (rc (minRoot hk H) + 1)
    | Sum.inr j => D.1.vmap j (rc j + 2)
  have hatt_edge : ∀ j : Fin k,
      s(D.1.vmap j (rc j), D.1.vmap j (rc j + 1)) = (triAttachEdge D e₀ j).1 := fun j ↦ by
    rw [← triCornerEdgeEquiv_apply_val D.1 j (rc j)]
    exact congrArg Subtype.val ((triCornerEdgeEquiv D.1 j).apply_symm_apply
      ⟨(triAttachEdge D e₀ j).1, (triAttachEdge_spec D e₀ j).2⟩)
  have hφ_vmap : ∀ (j : Fin k) (b : Fin 3),
      φ (gluedTriRaw hk H rc orient j b) = D.1.vmap j b := by
    suffices ∀ d (j : Fin k), triForestDepth H j = d → ∀ b : Fin 3,
        φ (gluedTriRaw hk H rc orient j b) = D.1.vmap j b from fun j b ↦ this _ j rfl b
    intro d; induction d with
    | zero =>
      intro j hd
      have hj : j ∈ H.roots := by
        by_contra hjr; have := triForestDepth_parent_add_one H hjr; omega
      have hatt_j : (triAttachEdge D e₀ j).1 = e₀.1 := congrArg Subtype.val hj
      have hatt_j₀ : (triAttachEdge D e₀ (minRoot hk H)).1 = e₀.1 :=
        congrArg Subtype.val (minRoot_mem_roots hk H)
      have hsym_eq : s(D.1.vmap j (rc j), D.1.vmap j (rc j + 1)) =
          s(D.1.vmap (minRoot hk H) (rc (minRoot hk H)),
            D.1.vmap (minRoot hk H) (rc (minRoot hk H) + 1)) :=
        (hatt_edge j).trans (hatt_j.trans (hatt_j₀.symm.trans (hatt_edge _).symm))
      have hab_φ : φ (triAttachPair hk H rc orient j).1 = D.1.vmap j (rc j) ∧
          φ (triAttachPair hk H rc orient j).2 = D.1.vmap j (rc j + 1) := by
        rw [triAttachPair_of_mem_roots hk H rc orient hj]
        by_cases hjm : j = minRoot hk H
        · subst hjm; simp only [↓reduceDIte]; exact ⟨rfl, rfl⟩
        · simp only [hjm, ↓reduceDIte]
          have hor_j : orient ⟨j, hjm⟩ = decide (D.1.vmap j (rc j) =
              D.1.vmap (minRoot hk H) (rc (minRoot hk H) + 1)) := by
            dsimp [orient]; simp only [hj, ↓reduceDIte]
          rcases Sym2.eq_iff.mp hsym_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hne : D.1.vmap j (rc j) ≠ D.1.vmap (minRoot hk H) (rc (minRoot hk H) + 1) :=
              ha ▸ D.1.proper (minRoot hk H) _ _
                (by generalize rc (minRoot hk H) = x; fin_cases x <;> decide)
            rw [hor_j, decide_eq_false hne]; exact ⟨ha.symm, hb.symm⟩
          · rw [hor_j, decide_eq_true ha]; exact ⟨ha.symm, hb.symm⟩
      intro b; dsimp [gluedTriRaw]
      rcases fin3_eq_or_add (rc j) b with rfl | rfl | rfl
      · rw [triCorner_self, hab_φ.1]
      · rw [triCorner_add_one, hab_φ.2]
      · rw [triCorner_add_two]
    | succ d ih =>
      intro j hd
      by_cases hj : j ∈ H.roots
      · exfalso; have := triForestDepth_eq_zero_of_mem_roots H hj; omega
      · set p := H.isRootedForest.forestParent j
        let c := H.parentEdgeLabel ⟨j, hj⟩
        let bp := nonAttachCorner (rc p) c
        have hdp : triForestDepth H p = d := by
          have := triForestDepth_parent_add_one H hj; dsimp only [p]; omega
        have hih_p := ih p hdp
        have hsym_eq : s(D.1.vmap j (rc j), D.1.vmap j (rc j + 1)) =
            s(D.1.vmap p bp, D.1.vmap p (bp + 1)) := by
          rw [hatt_edge j]
          let p0 := parentTriOfEdge D e₀ (triAttachEdge D e₀ j) hj
          have hp_eq : p = p0 := extractedTriForestParent_eq D e₀ hj
          let hspec := parentTriOfEdge_spec D e₀ (triAttachEdge D e₀ j) hj
          let bp0 : Fin 3 := (triCornerEdgeEquiv D.1 p0).symm ⟨(triAttachEdge D e₀ j).1, hspec.2.1⟩
          have hbp0_edge :
              s(D.1.vmap p0 bp0, D.1.vmap p0 (bp0 + 1)) = (triAttachEdge D e₀ j).1 := by
            rw [← triCornerEdgeEquiv_apply_val D.1 p0 bp0]
            exact congrArg Subtype.val ((triCornerEdgeEquiv D.1 p0).apply_symm_apply _)
          have hne0 : bp0 ≠ rc p0 := fun hv ↦ hspec.2.2.1 <| Subtype.ext <|
            hbp0_edge.symm.trans ((congrArg (fun x : Fin 3 ↦ s(D.1.vmap p0 x, D.1.vmap p0 (x + 1)))
              hv).trans (hatt_edge p0))
          have hbp_eq : bp = bp0 := by
            have hc_eq : c = (nonAttachCornerEquiv (rc p0)).symm ⟨bp0, hne0⟩ := rfl
            dsimp only [bp]; rw [hc_eq]
            have hgen : ∀ (p₁ p₂ : Fin k) (_ : p₁ = p₂) (b₀ : {b : Fin 3 // b ≠ rc p₂}),
                nonAttachCorner (rc p₁) ((nonAttachCornerEquiv (rc p₂)).symm b₀) = b₀.1 := by
              rintro _ _ rfl b₀
              exact congrArg Subtype.val ((nonAttachCornerEquiv _).apply_symm_apply b₀)
            exact hgen p p0 hp_eq ⟨bp0, hne0⟩
          rw [hbp_eq]
          have hgen2 : ∀ (px : Fin k) (_ : px = p0),
              (triAttachEdge D e₀ j).1 = s(D.1.vmap px bp0, D.1.vmap px (bp0 + 1)) := by
            rintro _ rfl; exact hbp0_edge.symm
          exact hgen2 p hp_eq
        have hjm : j ≠ minRoot hk H := fun heq ↦ hj (heq ▸ minRoot_mem_roots hk H)
        have hor_j : orient ⟨j, hjm⟩ = decide (D.1.vmap j (rc j) = D.1.vmap p (bp + 1)) := by
          dsimp [orient]; simp only [hj, ↓reduceDIte]; rfl
        have hab_φ : φ (triAttachPair hk H rc orient j).1 = D.1.vmap j (rc j) ∧
            φ (triAttachPair hk H rc orient j).2 = D.1.vmap j (rc j + 1) := by
          rw [triAttachPair_of_notMem_roots hk H rc orient hj]
          simp only [hjm, ↓reduceDIte]
          have hu_φ : φ (gluedTriRaw hk H rc orient p bp) = D.1.vmap p bp := hih_p bp
          have hv_φ : φ (gluedTriRaw hk H rc orient p (bp + 1)) = D.1.vmap p (bp + 1) :=
            hih_p (bp + 1)
          dsimp [gluedTriRaw] at hu_φ hv_φ
          rcases Sym2.eq_iff.mp hsym_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hne : D.1.vmap j (rc j) ≠ D.1.vmap p (bp + 1) :=
              ha ▸ D.1.proper p bp (bp + 1) (fin3_ne_add_one bp)
            rw [hor_j, decide_eq_false hne]
            exact ⟨hu_φ.trans ha.symm, hv_φ.trans hb.symm⟩
          · rw [hor_j, decide_eq_true ha]
            exact ⟨hv_φ.trans ha.symm, hu_φ.trans hb.symm⟩
        intro b; dsimp [gluedTriRaw]
        rcases fin3_eq_or_add (rc j) b with rfl | rfl | rfl
        · rw [triCorner_self, hab_φ.1]
        · rw [triCorner_add_one, hab_φ.2]
        · rw [triCorner_add_two]
  have hφ_surj : Function.Surjective φ := fun v ↦
    let ⟨j, b, hv⟩ := D.1.surj v
    ⟨gluedTriRaw hk H rc orient j b, (hφ_vmap j b).trans hv⟩
  have hφ_card : Fintype.card (GluedTriVertex k) = Fintype.card (Fin D.1.V) := by
    rw [card_gluedTriVertex, Fintype.card_fin, (D.1.isMaxTriTree_iff.mp D.2).2]
  have hφ_inj : Function.Injective φ :=
    ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hφ_card⟩).1
  let D' := gluedTriDiagram hk H rc orient
  have hD'_eq : D' = D.1 := triDiagram_eq_of_vmap_ker fun j₁ a₁ j₂ a₂ ↦ by
    unfold D' gluedTriDiagram
    rw [mkCanonicalTriDiagram_vmap_eq_iff, ← hφ_inj.eq_iff, hφ_vmap, hφ_vmap]
  let D_glued : {Dx : TriDiagram k // Dx.IsMaxTriTree} :=
    ⟨D', gluedTriDiagram_isMaxTriTree hk H rc orient⟩
  have hD_sub : D_glued = D := Subtype.ext hD'_eq
  have hsigma_eq : ∀ (D₁ D₂ : {Dx : TriDiagram k // Dx.IsMaxTriTree})
      (_ : D₁ = D₂) (e₁ : D₁.1.graph.edgeFinset) (e₂ : D₂.1.graph.edgeFinset),
      HEq e₁.1 e₂.1 →
      (⟨D₁, e₁⟩ : Σ Dx : {Dx : TriDiagram k // Dx.IsMaxTriTree}, Dx.1.graph.edgeFinset) =
        ⟨D₂, e₂⟩ := by
    rintro _ _ rfl _ _ hh; congr 1; exact Subtype.ext (eq_of_heq hh)
  have hsym_heq : ∀ (Dx₁ Dx₂ : TriDiagram k), Dx₁ = Dx₂ → ∀ j b,
      HEq (s(Dx₁.vmap j b, Dx₁.vmap j (b + 1))) (s(Dx₂.vmap j b, Dx₂.vmap j (b + 1))) := by
    rintro _ _ rfl _ _; rfl
  exact hsigma_eq D_glued D hD_sub _ e₀
    ((hsym_heq D' D.1 hD'_eq (minRoot hk H) (rc (minRoot hk H))).trans
      (heq_of_eq ((hatt_edge (minRoot hk H)).trans
        (congrArg Subtype.val (minRoot_mem_roots hk H)))))

/-- Explicit bijection between edge-rooted maximal triangle trees `(D, e₀)` and tuples
`(H, rc, orient)` consisting of a `HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3)`, an attachment
corner `rc : Fin k → Fin 3`, and `k - 1` relative orientation bits (`1 ≤ k`). -/
noncomputable def maxTriTreeRootedEquiv {k : ℕ} (hk : 1 ≤ k) :
    (Σ D : {D : TriDiagram k // D.IsMaxTriTree}, D.1.graph.edgeFinset) ≃
      (Σ H : HeteroDecoratedRootedForest (fun _ : Fin k ↦ 3),
        (Fin k → Fin 3) × ({j : Fin k // j ≠ minRoot hk H} → Bool)) where
  toFun de := extractTriForestOfRooted hk de.1 de.2
  invFun code := mkGluedMaxTriTree hk code
  left_inv := mkGluedMaxTriTree_extractTriForestOfRooted hk
  right_inv := extractTriForestOfRooted_mkGluedMaxTriTree hk

end MaxTriTreeBijection

end Papers.arxiv_2407_11667
