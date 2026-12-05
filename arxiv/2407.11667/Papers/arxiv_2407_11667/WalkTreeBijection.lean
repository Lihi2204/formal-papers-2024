module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_11667.WalkTrees
public import Papers.arxiv_2407_11667.PruferEnumeration

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Rooted Maximal Walk-Tree Bijection

This module constructs the explicit gluing and incidence-tree extraction equivalence
`heteroMaxWalkTreeRootedEquiv` between edge-rooted maximal heterogeneous walk-tree diagrams
`(D, e₀)` and tuples `(H, rootStep, orient)` consisting of a `HeteroDecoratedRootedForest r`,
an attachment step per walk, and `k - 1` relative orientation bits, together with the edge
multiplicity correspondence `heteroMaxWalkTreeRootedEquiv_prod_mult` under standard Lean axioms
(`arXiv:2407.11667`, Section 7.1–7.2).

## Main declarations

- `Papers.«arxiv-2407.11667».minRoot`,
  `Papers.«arxiv-2407.11667».succAboveSubtypeEquiv`: minimum forest root and order-preserving gap
  equivalence.
- `Papers.«arxiv-2407.11667».heteroMaxWalkTreeRootedEquiv`,
  `Papers.«arxiv-2407.11667».gluedDiagram`,
  `Papers.«arxiv-2407.11667».gluedEdgeEquivSym`,
  `Papers.«arxiv-2407.11667».stepColorSym`,
  `Papers.«arxiv-2407.11667».step_eq_gluedEdgeEquivSym_iff`: rooted maximal walk-tree bijection
  and edge-symbol correspondence.

## Source correspondence

`LTWT-06-26.tex`:
- Section 7.1–7.2: tree-type walk gluing and Prüfer forest correspondence for `(7.2)`, `(7.5)`,
  `(7.6)`, and `(2.18)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_11667

open Function
open scoped BigOperators

/-! ### 1. Minimal Root and Index Gap Equivalence -/

section Helpers

/-- Classical decidability of root membership `j ∈ H.roots` in a decorated rooted forest. -/
noncomputable instance HeteroDecoratedRootedForest.instDecidableMemRoots {k : ℕ} {r : Fin k → ℕ}
    (H : HeteroDecoratedRootedForest r) (j : Fin k) : Decidable (j ∈ H.roots) :=
  Classical.propDecidable _

private lemma roots_nonempty {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (H : HeteroDecoratedRootedForest r) : ∃ j : Fin k, j ∈ H.roots :=
  ⟨H.isRootedForest.rootOf ⟨0, hk⟩, H.isRootedForest.rootOf_mem_roots ⟨0, hk⟩⟩

/-- Canonical minimum root of a `HeteroDecoratedRootedForest r` (`1 ≤ k`). -/
noncomputable def minRoot {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (H : HeteroDecoratedRootedForest r) : Fin k := by
  classical
  have hne : (Finset.univ.filter (fun j : Fin k ↦ j ∈ H.roots)).Nonempty := by
    obtain ⟨j, hj⟩ := roots_nonempty hk H
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  exact (Finset.univ.filter (fun j : Fin k ↦ j ∈ H.roots)).min' hne

/-- `minRoot hk H` belongs to `H.roots`. -/
@[simp]
theorem minRoot_mem_roots {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (H : HeteroDecoratedRootedForest r) : minRoot hk H ∈ H.roots := by
  classical
  have hne : (Finset.univ.filter (fun j : Fin k ↦ j ∈ H.roots)).Nonempty := by
    obtain ⟨j, hj⟩ := roots_nonempty hk H
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- Every root of `H` is at least `minRoot hk H`. -/
theorem minRoot_le {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (H : HeteroDecoratedRootedForest r) {j : Fin k} (hj : j ∈ H.roots) :
    minRoot hk H ≤ j := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- Cardinality of orientation-bit functions `{j : Fin k // j ≠ minRoot hk H} → Bool` (`1 ≤ k`). -/
theorem card_ne_minRoot_bool {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (H : HeteroDecoratedRootedForest r) :
    Fintype.card ({j : Fin k // j ≠ minRoot hk H} → Bool) = 2 ^ (k - 1) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_unique]

/-- Order-preserving gap equivalence `Fin (m - 1) ≃ {t : Fin m // t ≠ s}` (`1 ≤ m`). -/
def succAboveSubtypeEquiv (m : ℕ) (_hm : 1 ≤ m) (s : Fin m) :
    Fin (m - 1) ≃ {t : Fin m // t ≠ s} where
  toFun c :=
    ⟨⟨if c.1 < s.1 then c.1 else c.1 + 1, by split_ifs <;> omega⟩, fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only at hv; split_ifs at hv <;> omega⟩
  invFun t := ⟨if t.1.1 < s.1 then t.1.1 else t.1.1 - 1, by
    have hne : t.1.1 ≠ s.1 := Fin.val_ne_of_ne t.2; split_ifs <;> omega⟩
  left_inv _ := by ext; dsimp only; split_ifs <;> omega
  right_inv t := by
    ext; have hne : t.1.1 ≠ s.1 := Fin.val_ne_of_ne t.2; dsimp only; split_ifs <;> omega

end Helpers

/-! ### 2. Glued Walk-Tree Construction and Rooted Maximal Walk-Tree Bijection -/

section MaxWalkTreeBijection

private abbrev GluedVertex {k : ℕ} (r : Fin k → ℕ) : Type :=
  Bool ⊕ (Σ j : Fin k, Fin (r j - 1))

private lemma card_gluedVertex {k : ℕ} (_hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i) :
    Fintype.card (GluedVertex r) = (∑ j : Fin k, r j) - k + 2 := by
  simp only [GluedVertex, Fintype.card_sum, Fintype.card_bool, Fintype.card_sigma,
    Fintype.card_fin]
  have hsum : (∑ j : Fin k, (r j - 1)) + k = ∑ j : Fin k, r j := by
    rw [← Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) ↦ Nat.sub_add_cancel (hr j)),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  omega

private def chainVert {k : ℕ} {r : Fin k → ℕ} (j : Fin k) (s : Fin (r j))
    (ab : GluedVertex r × GluedVertex r) (t : Fin (r j + 1)) : GluedVertex r :=
  if _ht : t.1 < s.1 then Sum.inr ⟨j, ⟨t.1, by have := s.2; omega⟩⟩
  else if _heq0 : t.1 = s.1 then ab.1
  else if _heq1 : t.1 = s.1 + 1 then ab.2
  else Sum.inr ⟨j, ⟨t.1 - 2, by have := t.2; have := s.2; omega⟩⟩

private lemma chainVert_castSucc_eq {k : ℕ} {r : Fin k → ℕ} (j : Fin k) (s : Fin (r j))
    (ab : GluedVertex r × GluedVertex r) :
    chainVert j s ab s.castSucc = ab.1 := by simp [chainVert]

private lemma chainVert_succ_eq {k : ℕ} {r : Fin k → ℕ} (j : Fin k) (s : Fin (r j))
    (ab : GluedVertex r × GluedVertex r) :
    chainVert j s ab s.succ = ab.2 := by
  have h1 : ¬ (s.1 + 1 < s.1) := by omega
  simp [chainVert, Fin.val_succ, h1]

private noncomputable def attachPairAux {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    ℕ → Fin k → GluedVertex r × GluedVertex r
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
        let tp := (succAboveSubtypeEquiv (r p) (hr p) (rootStep p) c).1
        let ab_p := attachPairAux hk hr H rootStep orient n p
        let u := chainVert p (rootStep p) ab_p tp.castSucc
        let v := chainVert p (rootStep p) ab_p tp.succ
        if hjm : j = minRoot hk H then (u, v)
        else if orient ⟨j, hjm⟩ then (v, u) else (u, v)

private noncomputable def forestDepth {k : ℕ} {r : Fin k → ℕ}
    (H : HeteroDecoratedRootedForest r) (j : Fin k) : ℕ :=
  H.graph.dist j (H.isRootedForest.rootOf j)

private lemma forestDepth_eq_zero_of_mem_roots {k : ℕ} {r : Fin k → ℕ}
    (H : HeteroDecoratedRootedForest r) {j : Fin k} (hj : j ∈ H.roots) :
    forestDepth H j = 0 := by
  dsimp [forestDepth]; rw [H.isRootedForest.rootOf_eq_of_mem_roots hj, SimpleGraph.dist_self]

private lemma forestDepth_parent_add_one {k : ℕ} {r : Fin k → ℕ}
    (H : HeteroDecoratedRootedForest r) {j : Fin k} (hj : j ∉ H.roots) :
    forestDepth H (H.isRootedForest.forestParent j) + 1 = forestDepth H j := by
  dsimp [forestDepth]
  rw [← H.isRootedForest.rootOf_eq_of_adj (H.isRootedForest.adj_forestParent_of_notMem_roots hj)]
  exact H.isRootedForest.dist_forestParent_add_one hj

private lemma attachPairAux_stabilizes {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    ∀ {n₁ n₂ : ℕ} (j : Fin k), forestDepth H j ≤ n₁ → forestDepth H j ≤ n₂ →
      attachPairAux hk hr H rootStep orient n₁ j =
        attachPairAux hk hr H rootStep orient n₂ j := by
  classical
  intro n₁; induction n₁ with
  | zero =>
    intro n₂ j h1 _
    have hjr : j ∈ H.roots := by by_contra hjr; have := forestDepth_parent_add_one H hjr; omega
    cases n₂ with
    | zero => rfl
    | succ _ => dsimp [attachPairAux]; simp only [hjr, ↓reduceDIte]
  | succ m₁ ih =>
    intro n₂ j h1 h2
    by_cases hjr : j ∈ H.roots
    · cases n₂ <;> { dsimp [attachPairAux]; simp only [hjr, ↓reduceDIte] }
    · have hdp := forestDepth_parent_add_one H hjr
      cases n₂ with
      | zero => omega
      | succ m₂ =>
        dsimp [attachPairAux]; simp only [hjr, ↓reduceDIte]
        rw [ih (n₂ := m₂) (H.isRootedForest.forestParent j) (by omega) (by omega)]

private noncomputable def attachPair {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) :
    GluedVertex r × GluedVertex r :=
  attachPairAux hk hr H rootStep orient (forestDepth H j) j

private lemma attachPair_of_mem_roots {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) {j : Fin k} (hj : j ∈ H.roots) :
    attachPair hk hr H rootStep orient j =
      (if hjm : j = minRoot hk H then (Sum.inl false, Sum.inl true)
       else if orient ⟨j, hjm⟩ then (Sum.inl true, Sum.inl false)
       else (Sum.inl false, Sum.inl true)) := by
  dsimp [attachPair]; rw [forestDepth_eq_zero_of_mem_roots H hj]; rfl

private lemma attachPair_of_notMem_roots {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) {j : Fin k} (hj : j ∉ H.roots) :
    let p := H.isRootedForest.forestParent j
    let c := H.parentEdgeLabel ⟨j, hj⟩
    let tp := (succAboveSubtypeEquiv (r p) (hr p) (rootStep p) c).1
    let ab_p := attachPair hk hr H rootStep orient p
    let u := chainVert p (rootStep p) ab_p tp.castSucc
    let v := chainVert p (rootStep p) ab_p tp.succ
    attachPair hk hr H rootStep orient j =
      if hjm : j = minRoot hk H then (u, v)
      else if orient ⟨j, hjm⟩ then (v, u) else (u, v) := by
  classical
  intro p c tp ab_p u v
  have hdp : forestDepth H p + 1 = forestDepth H j := forestDepth_parent_add_one H hj
  have hstab : attachPair hk hr H rootStep orient j =
      attachPairAux hk hr H rootStep orient (forestDepth H p + 1) j :=
    attachPairAux_stabilizes hk hr H rootStep orient j le_rfl (by omega)
  rw [hstab]; dsimp only [attachPairAux]; simp only [hj, ↓reduceDIte]; rfl

private noncomputable def vLevel {k : ℕ} {r : Fin k → ℕ}
    (H : HeteroDecoratedRootedForest r) : GluedVertex r → ℕ
  | Sum.inl _ => 0
  | Sum.inr jc => forestDepth H jc.1 + 1

private lemma chainVert_injective_and_vLevel {k : ℕ} {r : Fin k → ℕ}
    (H : HeteroDecoratedRootedForest r) (j : Fin k) (s : Fin (r j))
    (ab : GluedVertex r × GluedVertex r) (hne : ab.1 ≠ ab.2)
    (h1 : vLevel H ab.1 ≤ forestDepth H j) (h2 : vLevel H ab.2 ≤ forestDepth H j) :
    Function.Injective (chainVert j s ab) ∧
      ∀ t : Fin (r j + 1), vLevel H (chainVert j s ab t) ≤ forestDepth H j + 1 := by
  have hnot_inr : ∀ (x : GluedVertex r), vLevel H x ≤ forestDepth H j →
      ∀ c : Fin (r j - 1), x ≠ Sum.inr ⟨j, c⟩ := fun x hx c heq ↦ by
    rw [heq] at hx; dsimp [vLevel] at hx; omega
  refine ⟨fun t₁ t₂ heq ↦ ?_, fun t ↦ ?_⟩
  · dsimp [chainVert] at heq
    split_ifs at heq <;> first
      | exact Fin.ext (by omega)
      | exact absurd heq hne
      | exact absurd heq.symm hne
      | exact absurd heq (hnot_inr _ h1 _)
      | exact absurd heq.symm (hnot_inr _ h1 _)
      | exact absurd heq (hnot_inr _ h2 _)
      | exact absurd heq.symm (hnot_inr _ h2 _)
      | (injection heq with hs; injection hs with _ hc
         have hv := congrArg Fin.val hc; dsimp only at hv; omega)
  · dsimp [chainVert]; split_ifs <;> first | (dsimp [vLevel]; omega) | omega

private lemma attachPair_spec {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) :
    (attachPair hk hr H rootStep orient j).1 ≠ (attachPair hk hr H rootStep orient j).2 ∧
      vLevel H (attachPair hk hr H rootStep orient j).1 ≤ forestDepth H j ∧
      vLevel H (attachPair hk hr H rootStep orient j).2 ≤ forestDepth H j := by
  suffices ∀ d (j : Fin k), forestDepth H j = d →
      (attachPair hk hr H rootStep orient j).1 ≠ (attachPair hk hr H rootStep orient j).2 ∧
        vLevel H (attachPair hk hr H rootStep orient j).1 ≤ d ∧
        vLevel H (attachPair hk hr H rootStep orient j).2 ≤ d from this _ j rfl
  intro d; induction d with
  | zero =>
    intro j hd
    have hjr : j ∈ H.roots := by by_contra hjr; have := forestDepth_parent_add_one H hjr; omega
    rw [attachPair_of_mem_roots hk hr H rootStep orient hjr]; split_ifs <;> simp [vLevel]
  | succ d ih =>
    intro j hd
    by_cases hjr : j ∈ H.roots
    · exfalso; have := forestDepth_eq_zero_of_mem_roots H hjr; omega
    · have hdp : forestDepth H (H.isRootedForest.forestParent j) = d := by
        have := forestDepth_parent_add_one H hjr; omega
      obtain ⟨hne_p, h1_p, h2_p⟩ := ih (H.isRootedForest.forestParent j) hdp
      obtain ⟨hinj_p, hlev_p⟩ := chainVert_injective_and_vLevel H
        (H.isRootedForest.forestParent j) (rootStep _) _ hne_p
        (by rw [hdp]; exact h1_p) (by rw [hdp]; exact h2_p)
      rw [attachPair_of_notMem_roots hk hr H rootStep orient hjr]
      set p := H.isRootedForest.forestParent j
      set c := H.parentEdgeLabel ⟨j, hjr⟩
      set tp := (succAboveSubtypeEquiv (r p) (hr p) (rootStep p) c).1
      have huv_ne : chainVert p (rootStep p) (attachPair hk hr H rootStep orient p) tp.castSucc ≠
          chainVert p (rootStep p) (attachPair hk hr H rootStep orient p) tp.succ :=
        fun h ↦ tp.castSucc_lt_succ.ne (hinj_p h)
      have hu_le := (hlev_p tp.castSucc).trans_eq (by rw [hdp])
      have hv_le := (hlev_p tp.succ).trans_eq (by rw [hdp])
      split_ifs
      · exact ⟨huv_ne, hu_le, hv_le⟩
      · exact ⟨huv_ne.symm, hv_le, hu_le⟩
      · exact ⟨huv_ne, hu_le, hv_le⟩

private noncomputable def gluedVmap {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) (t : Fin (r j + 1)) :
    GluedVertex r :=
  chainVert j (rootStep j) (attachPair hk hr H rootStep orient j) t

private lemma gluedVmap_injective {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) :
    Function.Injective (gluedVmap hk hr H rootStep orient j) := by
  obtain ⟨hne, h1, h2⟩ := attachPair_spec hk hr H rootStep orient j
  exact (chainVert_injective_and_vLevel H j (rootStep j) _ hne h1 h2).1

private lemma gluedVmap_surjective {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    Function.Surjective (fun p : (j : Fin k) × Fin (r j + 1) ↦
      gluedVmap hk hr H rootStep orient p.1 p.2) := by
  rintro (b | ⟨j, c⟩)
  · let j₀ := minRoot hk H
    have hab : attachPair hk hr H rootStep orient j₀ = (Sum.inl false, Sum.inl true) := by
      rw [attachPair_of_mem_roots hk hr H rootStep orient (minRoot_mem_roots hk H)]; simp
    cases b with
    | false =>
      exact ⟨⟨j₀, (rootStep j₀).castSucc⟩, by dsimp [gluedVmap]; rw [chainVert_castSucc_eq, hab]⟩
    | true =>
      exact ⟨⟨j₀, (rootStep j₀).succ⟩, by dsimp [gluedVmap]; rw [chainVert_succ_eq, hab]⟩
  · by_cases hlt : c.1 < (rootStep j).1
    · refine ⟨⟨j, ⟨c.1, by have := c.2; omega⟩⟩, ?_⟩
      dsimp [gluedVmap, chainVert]; simp only [hlt, ↓reduceDIte]
    · refine ⟨⟨j, ⟨c.1 + 2, by have := c.2; omega⟩⟩, ?_⟩
      have h1 : ¬ (c.1 + 2 < (rootStep j).1) := by omega
      have h2 : c.1 + 2 ≠ (rootStep j).1 := by omega
      have h3 : c.1 + 2 ≠ (rootStep j).1 + 1 := by omega
      dsimp [gluedVmap, chainVert]; simp only [h1, h2, h3, ↓reduceDIte]
      exact congrArg (fun x : Fin (r j - 1) ↦ (Sum.inr ⟨j, x⟩ : GluedVertex r)) (Fin.ext rfl)

private noncomputable def gluedSymEdge {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    HeteroColorSymbol r → Sym2 (GluedVertex r)
  | Sum.inr () => s(Sum.inl false, Sum.inl true)
  | Sum.inl ⟨j, c⟩ =>
      let t := (succAboveSubtypeEquiv (r j) (hr j) (rootStep j) c).1
      s(gluedVmap hk hr H rootStep orient j t.castSucc,
        gluedVmap hk hr H rootStep orient j t.succ)

/-- Color-symbol classification of step `(j, t)` in a glued maximal walk-tree diagram. -/
noncomputable def stepColorSym {k : ℕ} {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (j : Fin k) (t : Fin (r j)) : HeteroColorSymbol r :=
  if ht : t = rootStep j then
    if hjr : j ∈ H.roots then Sum.inr ()
    else Sum.inl ⟨H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hjr⟩⟩
  else
    Sum.inl ⟨j, (succAboveSubtypeEquiv (r j) (hr j) (rootStep j)).symm ⟨t, ht⟩⟩

/-- Definitional unfolding of `stepColorSym`. -/
theorem stepColorSym_def {k : ℕ} {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (j : Fin k) (t : Fin (r j)) :
    stepColorSym hr H rootStep j t =
      if ht : t = rootStep j then
        if hjr : j ∈ H.roots then Sum.inr ()
        else Sum.inl ⟨H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hjr⟩⟩
      else
        Sum.inl ⟨j, (succAboveSubtypeEquiv (r j) (hr j) (rootStep j)).symm ⟨t, ht⟩⟩ := by
  unfold stepColorSym; rfl

private lemma sym2_pair_ite_swap {α : Type*} (b : Bool) (x y : α) :
    (s((if b then (y, x) else (x, y)).1, (if b then (y, x) else (x, y)).2) : Sym2 α) =
      s(x, y) := by cases b <;> simp [Sym2.eq_swap]

private lemma gluedStep_eq_gluedSymEdge {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) (t : Fin (r j)) :
    s(gluedVmap hk hr H rootStep orient j t.castSucc,
      gluedVmap hk hr H rootStep orient j t.succ) =
      gluedSymEdge hk hr H rootStep orient (stepColorSym hr H rootStep j t) := by
  classical
  dsimp [stepColorSym]
  by_cases ht : t = rootStep j
  · subst ht; simp only [↓reduceDIte]; dsimp [gluedVmap]
    rw [chainVert_castSucc_eq, chainVert_succ_eq]
    by_cases hjr : j ∈ H.roots
    · simp only [hjr, ↓reduceDIte, gluedSymEdge]
      rw [attachPair_of_mem_roots hk hr H rootStep orient hjr]
      by_cases hjm : j = minRoot hk H
      · simp [hjm]
      · simp only [hjm, ↓reduceDIte]; exact sym2_pair_ite_swap _ _ _
    · simp only [hjr, ↓reduceDIte, gluedSymEdge, gluedVmap]
      rw [attachPair_of_notMem_roots hk hr H rootStep orient hjr]
      by_cases hjm : j = minRoot hk H
      · simp [hjm]
      · simp only [hjm, ↓reduceDIte]; exact sym2_pair_ite_swap _ _ _
  · simp only [ht, ↓reduceDIte, gluedSymEdge, Equiv.apply_symm_apply]

private lemma mem_gluedSymEdge_inl_spec {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) (c : Fin (r j - 1)) :
    (Sum.inr ⟨j, c⟩ : GluedVertex r) ∈ gluedSymEdge hk hr H rootStep orient (Sum.inl ⟨j, c⟩) ∧
      ∀ x ∈ gluedSymEdge hk hr H rootStep orient (Sum.inl ⟨j, c⟩),
        (∃ c' : Fin (r j - 1), x = Sum.inr ⟨j, c'⟩) ∨ vLevel H x ≤ forestDepth H j := by
  dsimp [gluedSymEdge]
  set t := (succAboveSubtypeEquiv (r j) (hr j) (rootStep j) c).1
  obtain ⟨_, h1, h2⟩ := attachPair_spec hk hr H rootStep orient j
  have hv_ep : ∀ u : Fin (r j + 1),
      (∃ c' : Fin (r j - 1), gluedVmap hk hr H rootStep orient j u = Sum.inr ⟨j, c'⟩) ∨
        vLevel H (gluedVmap hk hr H rootStep orient j u) ≤ forestDepth H j := fun u ↦ by
    dsimp [gluedVmap, chainVert]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr h1
    · exact Or.inr h2
    · exact Or.inl ⟨_, rfl⟩
  refine ⟨?_, fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ hv_ep t.castSucc) (· ▸ hv_ep t.succ)⟩
  by_cases hlt : c.1 < (rootStep j).1
  · have ht_val : t.1 = c.1 := by simp [t, succAboveSubtypeEquiv, hlt]
    rw [Sym2.mem_iff]; left; dsimp [gluedVmap, chainVert]
    have hlt' : t.1 < (rootStep j).1 := by omega
    simp only [hlt', ↓reduceDIte]
    exact congrArg (fun x : Fin (r j - 1) ↦ (Sum.inr ⟨j, x⟩ : GluedVertex r)) (Fin.ext ht_val.symm)
  · have ht_val : t.1 = c.1 + 1 := by simp [t, succAboveSubtypeEquiv, hlt]
    rw [Sym2.mem_iff]; right; dsimp [gluedVmap, chainVert]
    have h1' : ¬ (t.1 + 1 < (rootStep j).1) := by omega
    have h2' : t.1 + 1 ≠ (rootStep j).1 := by omega
    have h3' : t.1 + 1 ≠ (rootStep j).1 + 1 := by omega
    simp only [h1', h2', h3', ↓reduceDIte]
    exact congrArg (fun x : Fin (r j - 1) ↦ (Sum.inr ⟨j, x⟩ : GluedVertex r))
      (Fin.ext (by dsimp only; omega))

private lemma gluedSymEdge_injective {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    Function.Injective (gluedSymEdge hk hr H rootStep orient) := by
  rintro (⟨j₁, c₁⟩ | ⟨⟩) (⟨j₂, c₂⟩ | ⟨⟩) heq
  · by_cases hj : j₁ = j₂
    · subst hj; dsimp [gluedSymEdge] at heq
      set t₁ := (succAboveSubtypeEquiv (r j₁) (hr j₁) (rootStep j₁) c₁).1
      set t₂ := (succAboveSubtypeEquiv (r j₁) (hr j₁) (rootStep j₁) c₂).1
      have hinj := gluedVmap_injective hk hr H rootStep orient j₁
      have ht_eq : t₁ = t₂ := by
        rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
        · exact Fin.ext (by simpa using congrArg Fin.val (hinj ha))
        · have h1 := congrArg Fin.val (hinj ha); have h2 := congrArg Fin.val (hinj hb)
          simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
      have hc_eq :=
        (succAboveSubtypeEquiv (r j₁) (hr j₁) (rootStep j₁)).injective (Subtype.ext ht_eq)
      subst hc_eq; rfl
    · exfalso
      obtain ⟨hm₁, hsp₁⟩ := mem_gluedSymEdge_inl_spec hk hr H rootStep orient j₁ c₁
      obtain ⟨hm₂, hsp₂⟩ := mem_gluedSymEdge_inl_spec hk hr H rootStep orient j₂ c₂
      rw [heq] at hm₁; rw [← heq] at hm₂
      have hd12 : forestDepth H j₁ + 1 ≤ forestDepth H j₂ := by
        rcases hsp₂ _ hm₁ with ⟨_, hc'⟩ | hle
        · injection hc' with hs; exact absurd (congrArg Sigma.fst hs) hj
        · simpa [vLevel] using hle
      have hd21 : forestDepth H j₂ + 1 ≤ forestDepth H j₁ := by
        rcases hsp₁ _ hm₂ with ⟨_, hc'⟩ | hle
        · injection hc' with hs; exact absurd (congrArg Sigma.fst hs) (Ne.symm hj)
        · simpa [vLevel] using hle
      omega
  · exfalso; obtain ⟨hm, _⟩ := mem_gluedSymEdge_inl_spec hk hr H rootStep orient j₁ c₁
    rw [heq] at hm; dsimp [gluedSymEdge] at hm; rcases Sym2.mem_iff.mp hm with h | h <;> cases h
  · exfalso; obtain ⟨hm, _⟩ := mem_gluedSymEdge_inl_spec hk hr H rootStep orient j₂ c₂
    rw [← heq] at hm; dsimp [gluedSymEdge] at hm; rcases Sym2.mem_iff.mp hm with h | h <;> cases h
  · rfl

private noncomputable def gluedFlatSeq {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    Fin (∑ j : Fin k, (r j + 1)) → GluedVertex r := fun i ↦
  let p := (finSigmaFinEquiv (n := fun j : Fin k ↦ r j + 1)).symm i
  gluedVmap hk hr H rootStep orient p.1 p.2

private lemma gluedFlatSeq_surjective {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (H : HeteroDecoratedRootedForest r) (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    Function.Surjective (gluedFlatSeq hk hr H rootStep orient) := fun x ↦ by
  obtain ⟨p, hp⟩ := gluedVmap_surjective hk hr H rootStep orient x
  exact ⟨finSigmaFinEquiv (n := fun j : Fin k ↦ r j + 1) p, by
    dsimp [gluedFlatSeq]; rw [Equiv.symm_apply_apply]; exact hp⟩

/-- Glued normalized heterogeneous walk-tree diagram built from `(H, rootStep, orient)`. -/
noncomputable def gluedDiagram {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (H : HeteroDecoratedRootedForest r)
    (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) : HeteroWalkDiagram r where
  V := (canonicalDecomposition (gluedFlatSeq hk hr H rootStep orient)).1
  vmap j t := (canonicalDecomposition (gluedFlatSeq hk hr H rootStep orient)).2.1
    (finSigmaFinEquiv (n := fun i : Fin k ↦ r i + 1) ⟨j, t⟩)
  surj v := by
    obtain ⟨i, rfl⟩ := canonicalDecomposition_surjective
      (gluedFlatSeq hk hr H rootStep orient) v
    exact ⟨(finSigmaFinEquiv (n := fun j : Fin k ↦ r j + 1)).symm i, by
      simp only [Sigma.eta, Equiv.apply_symm_apply]⟩
  canonical := by
    have heq : (fun i : Fin (∑ j : Fin k, (r j + 1)) ↦
        (canonicalDecomposition (gluedFlatSeq hk hr H rootStep orient)).2.1
          (finSigmaFinEquiv (n := fun j : Fin k ↦ r j + 1)
            ⟨((finSigmaFinEquiv (n := fun j : Fin k ↦ r j + 1)).symm i).1,
             ((finSigmaFinEquiv (n := fun j : Fin k ↦ r j + 1)).symm i).2⟩)) =
        (canonicalDecomposition (gluedFlatSeq hk hr H rootStep orient)).2.1 := by
      funext i; simp only [Sigma.eta, Equiv.apply_symm_apply]
    rw [heq]; exact canonicalDecomposition_isCanonicalSeq _
  loopless j t h := by
    let g := gluedFlatSeq hk hr H rootStep orient
    have hs_comp := congrFun (canonicalDecomposition_comp g)
    have h1 := hs_comp (finSigmaFinEquiv (n := fun i : Fin k ↦ r i + 1) ⟨j, t.castSucc⟩)
    have h2 := hs_comp (finSigmaFinEquiv (n := fun i : Fin k ↦ r i + 1) ⟨j, t.succ⟩)
    dsimp [g, gluedFlatSeq, Function.comp] at h1 h2
    rw [Equiv.symm_apply_apply] at h1 h2
    exact t.castSucc_lt_succ.ne <| gluedVmap_injective hk hr H rootStep orient j <|
      h1.symm.trans ((congrArg (canonicalDecomposition g).2.2 h).trans h2)

private noncomputable def gluedDiagramEquiv {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (H : HeteroDecoratedRootedForest r)
    (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    Fin (gluedDiagram hk hr H rootStep orient).V ≃ GluedVertex r :=
  let g := gluedFlatSeq hk hr H rootStep orient
  let sEmb := (canonicalDecomposition g).2.2
  have hs_comp : ∀ i, sEmb ((canonicalDecomposition g).2.1 i) = g i :=
    congrFun (canonicalDecomposition_comp g)
  Equiv.ofBijective sEmb ⟨sEmb.injective, fun x ↦
    let ⟨i, hi⟩ := gluedFlatSeq_surjective hk hr H rootStep orient x
    ⟨(canonicalDecomposition g).2.1 i, (hs_comp i).trans hi⟩⟩

private lemma gluedDiagramEquiv_vmap {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (H : HeteroDecoratedRootedForest r)
    (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (j : Fin k) (t : Fin (r j + 1)) :
    gluedDiagramEquiv hk hr H rootStep orient
      ((gluedDiagram hk hr H rootStep orient).vmap j t) =
      gluedVmap hk hr H rootStep orient j t := by
  classical
  let g := gluedFlatSeq hk hr H rootStep orient
  have h := congrFun (canonicalDecomposition_comp g)
    (finSigmaFinEquiv (n := fun i : Fin k ↦ r i + 1) ⟨j, t⟩)
  dsimp [Function.comp] at h
  exact h.trans (by dsimp [g, gluedFlatSeq]; rw [Equiv.symm_apply_apply])

private lemma mem_walkEdges_step {k : ℕ} {r : Fin k → ℕ} (D : HeteroWalkDiagram r)
    (j : Fin k) (t : Fin (r j)) :
    s(D.vmap j t.castSucc, D.vmap j t.succ) ∈ D.walkEdges j := by
  rw [D.walkEdges_def]; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩

private noncomputable def gluedSymToEdge {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (H : HeteroDecoratedRootedForest r)
    (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    HeteroColorSymbol r → (gluedDiagram hk hr H rootStep orient).graph.edgeFinset
  | Sum.inr () =>
      let D := gluedDiagram hk hr H rootStep orient
      let j₀ := minRoot hk H
      ⟨s(D.vmap j₀ (rootStep j₀).castSucc, D.vmap j₀ (rootStep j₀).succ),
        D.walkEdges_subset_edgeFinset j₀ (mem_walkEdges_step D j₀ (rootStep j₀))⟩
  | Sum.inl ⟨j, c⟩ =>
      let D := gluedDiagram hk hr H rootStep orient
      let t := (succAboveSubtypeEquiv (r j) (hr j) (rootStep j) c).1
      ⟨s(D.vmap j t.castSucc, D.vmap j t.succ),
        D.walkEdges_subset_edgeFinset j (mem_walkEdges_step D j t)⟩

private lemma gluedSymToEdge_map {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (H : HeteroDecoratedRootedForest r)
    (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (sym : HeteroColorSymbol r) :
    ((gluedSymToEdge hk hr H rootStep orient sym).1).map
      (gluedDiagramEquiv hk hr H rootStep orient) =
      gluedSymEdge hk hr H rootStep orient sym := by
  rcases sym with ⟨j, c⟩ | ⟨⟩
  · dsimp [gluedSymToEdge, gluedSymEdge]
    rw [gluedDiagramEquiv_vmap, gluedDiagramEquiv_vmap]
  · dsimp [gluedSymToEdge]
    rw [gluedDiagramEquiv_vmap, gluedDiagramEquiv_vmap,
      gluedStep_eq_gluedSymEdge hk hr H rootStep orient (minRoot hk H)]
    simp [stepColorSym, minRoot_mem_roots hk H]

/-- Bijection between `HeteroColorSymbol r` and the edges of `gluedDiagram`. -/
noncomputable def gluedEdgeEquivSym {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (H : HeteroDecoratedRootedForest r)
    (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    HeteroColorSymbol r ≃ (gluedDiagram hk hr H rootStep orient).graph.edgeFinset :=
  Equiv.ofBijective (gluedSymToEdge hk hr H rootStep orient) (by
    classical
    refine ⟨fun s₁ s₂ h ↦ ?_, fun e ↦ ?_⟩
    · apply gluedSymEdge_injective hk hr H rootStep orient
      rw [← gluedSymToEdge_map hk hr H rootStep orient s₁,
        ← gluedSymToEdge_map hk hr H rootStep orient s₂, congrArg Subtype.val h]
    · let D := gluedDiagram hk hr H rootStep orient
      have he_mem : e.1 ∈ Finset.univ.biUnion D.walkEdges :=
        D.edgeFinset_eq_biUnion_walkEdges ▸ e.2
      obtain ⟨j, _, hje⟩ := Finset.mem_biUnion.mp he_mem
      rw [D.walkEdges_def, Finset.mem_image] at hje
      obtain ⟨t, _, he_eq⟩ := hje
      refine ⟨stepColorSym hr H rootStep j t, Subtype.ext ?_⟩
      apply Sym2.map.injective (gluedDiagramEquiv hk hr H rootStep orient).injective
      rw [gluedSymToEdge_map, ← he_eq, Sym2.map_mk, gluedDiagramEquiv_vmap,
        gluedDiagramEquiv_vmap, gluedStep_eq_gluedSymEdge hk hr H rootStep orient j t])

private lemma gluedEdgeEquivSym_apply_val {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (H : HeteroDecoratedRootedForest r)
    (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) (sym : HeteroColorSymbol r) :
    (gluedEdgeEquivSym hk hr H rootStep orient sym).1 =
      (gluedSymToEdge hk hr H rootStep orient sym).1 := rfl

/-- Characterization of when walk step `(j, t)` traverses `gluedEdgeEquivSym ... sym`. -/
theorem step_eq_gluedEdgeEquivSym_iff {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (H : HeteroDecoratedRootedForest r)
    (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool)
    (j : Fin k) (t : Fin (r j)) (sym : HeteroColorSymbol r) :
    s((gluedDiagram hk hr H rootStep orient).vmap j t.castSucc,
      (gluedDiagram hk hr H rootStep orient).vmap j t.succ) =
      (gluedEdgeEquivSym hk hr H rootStep orient sym).1 ↔
      stepColorSym hr H rootStep j t = sym := by
  rw [gluedEdgeEquivSym_apply_val,
    ← (Sym2.map.injective (gluedDiagramEquiv hk hr H rootStep orient).injective).eq_iff,
    Sym2.map_mk, gluedDiagramEquiv_vmap, gluedDiagramEquiv_vmap,
    gluedStep_eq_gluedSymEdge hk hr H rootStep orient j t, gluedSymToEdge_map,
    (gluedSymEdge_injective hk hr H rootStep orient).eq_iff]

private lemma gluedDiagram_isMaxTreeDiagram {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (H : HeteroDecoratedRootedForest r)
    (rootStep : ∀ j : Fin k, Fin (r j))
    (orient : {j : Fin k // j ≠ minRoot hk H} → Bool) :
    (gluedDiagram hk hr H rootStep orient).IsMaxTreeDiagram := by
  classical
  let D := gluedDiagram hk hr H rootStep orient
  have hV_eq : D.V = (∑ j : Fin k, r j) - k + 2 := by
    have hc := Fintype.card_congr (gluedDiagramEquiv hk hr H rootStep orient)
    rwa [Fintype.card_fin, card_gluedVertex hk hr] at hc
  let j₀ := minRoot hk H
  have hj₀ : j₀ ∈ H.roots := minRoot_mem_roots hk H
  let e₀ := (gluedEdgeEquivSym hk hr H rootStep orient (Sum.inr ())).1
  have hroot_mem_walk : ∀ {j : Fin k}, j ∈ H.roots → e₀ ∈ D.walkEdges j := fun {j} hj ↦ by
    have heq : s(D.vmap j (rootStep j).castSucc, D.vmap j (rootStep j).succ) = e₀ :=
      (step_eq_gluedEdgeEquivSym_iff hk hr H rootStep orient j (rootStep j) (Sum.inr ())).mpr
        (by simp [stepColorSym, hj])
    exact heq ▸ mem_walkEdges_step D j (rootStep j)
  have hreach_j₀ : ∀ d (j : Fin k), forestDepth H j = d → D.stepGraph.Reachable j₀ j := by
    intro d; induction d with
    | zero =>
      intro j hd
      have hj : j ∈ H.roots := by by_contra hjr; have := forestDepth_parent_add_one H hjr; omega
      by_cases hjj : j₀ = j
      · subst hjj; exact .rfl
      · exact SimpleGraph.Adj.reachable ((D.stepGraph_adj_iff j₀ j).mpr
          ⟨hjj, Finset.not_disjoint_iff.mpr ⟨e₀, hroot_mem_walk hj₀, hroot_mem_walk hj⟩⟩)
    | succ d ih =>
      intro j hd
      by_cases hj : j ∈ H.roots
      · exfalso; have := forestDepth_eq_zero_of_mem_roots H hj; omega
      · set p := H.isRootedForest.forestParent j
        have hdp : forestDepth H p = d := by
          have := forestDepth_parent_add_one H hj; dsimp only [p]; omega
        have hpj : p ≠ j := (H.isRootedForest.adj_forestParent_of_notMem_roots hj).ne.symm
        let c := H.parentEdgeLabel ⟨j, hj⟩
        let tp := (succAboveSubtypeEquiv (r p) (hr p) (rootStep p) c).1
        let ep := (gluedEdgeEquivSym hk hr H rootStep orient (Sum.inl ⟨p, c⟩)).1
        have hj_ep : s(D.vmap j (rootStep j).castSucc, D.vmap j (rootStep j).succ) = ep :=
          (step_eq_gluedEdgeEquivSym_iff hk hr H rootStep orient j (rootStep j)
            (Sum.inl ⟨p, c⟩)).mpr (by simp [stepColorSym, hj, p, c])
        have hp_ep : s(D.vmap p tp.castSucc, D.vmap p tp.succ) = ep :=
          (gluedEdgeEquivSym_apply_val hk hr H rootStep orient (Sum.inl ⟨p, c⟩)).symm
        have hadj : D.stepGraph.Adj p j := (D.stepGraph_adj_iff p j).mpr
          ⟨hpj, Finset.not_disjoint_iff.mpr
            ⟨ep, hp_ep ▸ mem_walkEdges_step D p tp, hj_ep ▸ mem_walkEdges_step D j (rootStep j)⟩⟩
        exact (ih p hdp).trans hadj.reachable
  refine (D.isMaxTreeDiagram_iff hk).mpr ⟨D.isEConnected_iff.mpr
    { preconnected := fun j₁ j₂ ↦ (hreach_j₀ _ j₁ rfl).symm.trans (hreach_j₀ _ j₂ rfl)
      nonempty := ⟨j₀⟩ }, hV_eq⟩

private noncomputable def mkGluedMaxWalkTree {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i)
    (code : Σ H : HeteroDecoratedRootedForest r,
      (∀ j : Fin k, Fin (r j)) × ({j : Fin k // j ≠ minRoot hk H} → Bool)) :
    Σ D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram}, D.1.graph.edgeFinset :=
  ⟨⟨gluedDiagram hk hr code.1 code.2.1 code.2.2,
    gluedDiagram_isMaxTreeDiagram hk hr code.1 code.2.1 code.2.2⟩,
    gluedEdgeEquivSym hk hr code.1 code.2.1 code.2.2 (Sum.inr ())⟩

private noncomputable def walkStepEquiv {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {D : HeteroWalkDiagram r} (hD : D.IsMaxTreeDiagram) (j : Fin k) :
    Fin (r j) ≃ D.walkEdges j :=
  let f : Fin (r j) → D.walkEdges j := fun t ↦
    ⟨s(D.vmap j t.castSucc, D.vmap j t.succ), mem_walkEdges_step D j t⟩
  Equiv.ofBijective f (by
    classical
    have hsurj : Function.Surjective f := fun ⟨e, he⟩ ↦ by
      rw [D.walkEdges_def, Finset.mem_image] at he; obtain ⟨t, _, rfl⟩ := he; exact ⟨t, rfl⟩
    have hcard : Fintype.card (Fin (r j)) = Fintype.card (D.walkEdges j) := by
      rw [Fintype.card_fin, Fintype.card_coe, (hD.incGraph_isTree_and_card_walkEdges hk hr).2 j]
    exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩)

private lemma walkStepEquiv_apply_val {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    {D : HeteroWalkDiagram r} (hD : D.IsMaxTreeDiagram) (j : Fin k) (t : Fin (r j)) :
    (walkStepEquiv hk hr hD j t).1 = s(D.vmap j t.castSucc, D.vmap j t.succ) := rfl

private lemma exists_attachEdgeOfRooted {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ : D.1.graph.edgeFinset) (j : Fin k) :
    ∃ e : D.1.graph.edgeFinset,
      ((D.2.incGraph_isTree_and_card_walkEdges hk hr).1).rootParent (Sum.inr e₀) (Sum.inl j) =
        Sum.inr e ∧ e.1 ∈ D.1.walkEdges j := by
  let hInc := (D.2.incGraph_isTree_and_card_walkEdges hk hr).1
  have hadj := hInc.adj_rootParent_of_ne (r := Sum.inr e₀) (v := Sum.inl j) (by simp)
  rcases hp : hInc.rootParent (Sum.inr e₀) (Sum.inl j) with j' | e
  · rw [hp] at hadj; exact absurd hadj (D.1.not_incGraph_adj_inl_inl j j')
  · rw [hp] at hadj; exact ⟨e, rfl, (D.1.incGraph_adj_inl_inr j e).mp hadj⟩

private noncomputable def attachEdgeOfRooted {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ : D.1.graph.edgeFinset) (j : Fin k) : D.1.graph.edgeFinset :=
  (exists_attachEdgeOfRooted hk hr D e₀ j).choose

private lemma attachEdgeOfRooted_spec {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram}) (e₀ : D.1.graph.edgeFinset)
    (j : Fin k) :
    ((D.2.incGraph_isTree_and_card_walkEdges hk hr).1).rootParent (Sum.inr e₀) (Sum.inl j) =
        Sum.inr (attachEdgeOfRooted hk hr D e₀ j) ∧
      (attachEdgeOfRooted hk hr D e₀ j).1 ∈ D.1.walkEdges j :=
  (exists_attachEdgeOfRooted hk hr D e₀ j).choose_spec

private lemma exists_parentWalkOfEdge {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ e : D.1.graph.edgeFinset) (hne : e ≠ e₀) :
    ∃ p : Fin k,
      ((D.2.incGraph_isTree_and_card_walkEdges hk hr).1).rootParent (Sum.inr e₀) (Sum.inr e) =
        Sum.inl p ∧
      e.1 ∈ D.1.walkEdges p ∧ e ≠ attachEdgeOfRooted hk hr D e₀ p ∧
      D.1.incGraph.dist (Sum.inl p) (Sum.inr e₀) + 1 =
        D.1.incGraph.dist (Sum.inr e) (Sum.inr e₀) := by
  let hInc := (D.2.incGraph_isTree_and_card_walkEdges hk hr).1
  have hne_sum : (Sum.inr e : Fin k ⊕ D.1.graph.edgeFinset) ≠ Sum.inr e₀ :=
    fun h ↦ hne (Sum.inr.inj h)
  have hadj := hInc.adj_rootParent_of_ne hne_sum
  have hdist := hInc.dist_rootParent_add_one hne_sum
  rcases hp : hInc.rootParent (Sum.inr e₀) (Sum.inr e) with p₀ | e'
  · rw [hp] at hadj hdist
    obtain ⟨hp_att, _⟩ := attachEdgeOfRooted_spec hk hr D e₀ p₀
    have hdist_p := hInc.dist_rootParent_add_one (r := Sum.inr e₀) (v := Sum.inl p₀) (by simp)
    rw [hp_att] at hdist_p
    refine ⟨p₀, rfl, (D.1.incGraph_adj_inr_inl e p₀).mp hadj, fun heq ↦ ?_, hdist⟩
    rw [← heq] at hdist_p; omega
  · rw [hp] at hadj; exact absurd hadj (D.1.not_incGraph_adj_inr_inr e e')

private noncomputable def parentWalkOfEdge {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ e : D.1.graph.edgeFinset) (hne : e ≠ e₀) : Fin k :=
  (exists_parentWalkOfEdge hk hr D e₀ e hne).choose

private lemma parentWalkOfEdge_spec {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ} (hr : ∀ i, 1 ≤ r i)
    (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram}) (e₀ e : D.1.graph.edgeFinset)
    (hne : e ≠ e₀) :
    let p := parentWalkOfEdge hk hr D e₀ e hne
    ((D.2.incGraph_isTree_and_card_walkEdges hk hr).1).rootParent (Sum.inr e₀) (Sum.inr e) =
        Sum.inl p ∧
      e.1 ∈ D.1.walkEdges p ∧ e ≠ attachEdgeOfRooted hk hr D e₀ p ∧
      D.1.incGraph.dist (Sum.inl p) (Sum.inr e₀) + 1 =
        D.1.incGraph.dist (Sum.inr e) (Sum.inr e₀) :=
  (exists_parentWalkOfEdge hk hr D e₀ e hne).choose_spec

private noncomputable def extractedRootStep {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ : D.1.graph.edgeFinset) (j : Fin k) : Fin (r j) :=
  (walkStepEquiv hk hr D.2 j).symm
    ⟨(attachEdgeOfRooted hk hr D e₀ j).1, (attachEdgeOfRooted_spec hk hr D e₀ j).2⟩

private noncomputable def extractedRoots {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ : D.1.graph.edgeFinset) : Set (Fin k) :=
  {j : Fin k | attachEdgeOfRooted hk hr D e₀ j = e₀}

private noncomputable def extractedOptionParent {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ : D.1.graph.edgeFinset) : Option (Fin k) → Option (Fin k)
  | none => none
  | some j =>
      if hj : attachEdgeOfRooted hk hr D e₀ j = e₀ then none
      else some (parentWalkOfEdge hk hr D e₀ (attachEdgeOfRooted hk hr D e₀ j) hj)

private lemma extractedOptionParent_reach {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ : D.1.graph.edgeFinset) (x : Option (Fin k)) :
    ∃ m, (extractedOptionParent hk hr D e₀)^[m] x = none := by
  rcases x with _ | j
  · exact ⟨0, rfl⟩
  · suffices ∀ d (j : Fin k), D.1.incGraph.dist (Sum.inl j) (Sum.inr e₀) ≤ d →
        ∃ m, (extractedOptionParent hk hr D e₀)^[m] (some j) = none from this _ j le_rfl
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hle
      by_cases hj : attachEdgeOfRooted hk hr D e₀ j = e₀
      · exact ⟨1, by simp [extractedOptionParent, hj]⟩
      · let hInc := (D.2.incGraph_isTree_and_card_walkEdges hk hr).1
        obtain ⟨hp_att, _⟩ := attachEdgeOfRooted_spec hk hr D e₀ j
        have hd1 := hInc.dist_rootParent_add_one (r := Sum.inr e₀) (v := Sum.inl j) (by simp)
        rw [hp_att] at hd1
        obtain ⟨_, _, _, hd2⟩ := parentWalkOfEdge_spec hk hr D e₀
          (attachEdgeOfRooted hk hr D e₀ j) hj
        obtain ⟨m, hm⟩ := ih _ (by omega)
          (parentWalkOfEdge hk hr D e₀ (attachEdgeOfRooted hk hr D e₀ j) hj) le_rfl
        exact ⟨m + 1, by rw [Function.iterate_succ_apply]; simp [extractedOptionParent, hj, hm]⟩

private noncomputable def extractedForestGraph {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ : D.1.graph.edgeFinset) : SimpleGraph (Fin k) :=
  (SimpleGraph.graphOfParentMap (extractedOptionParent hk hr D e₀)).comap Option.some

private lemma extractedIsRootedForest {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ : D.1.graph.edgeFinset) :
    (extractedForestGraph hk hr D e₀).IsRootedForest (extractedRoots hk hr D e₀) := by
  have hTOpt : (SimpleGraph.graphOfParentMap (extractedOptionParent hk hr D e₀)).IsTree :=
    SimpleGraph.isTree_graphOfParentMap rfl (extractedOptionParent_reach hk hr D e₀)
  have hroots_eq : {j : Fin k |
      (SimpleGraph.graphOfParentMap (extractedOptionParent hk hr D e₀)).Adj none (some j)} =
      extractedRoots hk hr D e₀ := by
    ext j; simp only [SimpleGraph.graphOfParentMap_adj, ne_eq, reduceCtorEq, not_false_eq_true,
      true_and, false_or, extractedRoots, Set.mem_ofPred_eq, extractedOptionParent]
    split_ifs with hj <;> simp [hj]
  exact hroots_eq ▸ SimpleGraph.isRootedForest_of_optionTree hTOpt

private lemma walk_map_concat_snd_eq {V : Type*} {G : SimpleGraph V} {T : SimpleGraph (Option V)}
    (hom : G →g T) (h_hom : ∀ x, hom x = some x) {a b : V} (p : G.Walk a b) (hne : a ≠ b)
    (hadj : T.Adj (hom b) none) : ((p.map hom).concat hadj).snd = some p.snd := by
  cases p with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [h_hom]

private lemma extractedForestParent_eq {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ : D.1.graph.edgeFinset) {j : Fin k} (hj : j ∉ extractedRoots hk hr D e₀) :
    (extractedIsRootedForest hk hr D e₀).forestParent j =
      parentWalkOfEdge hk hr D e₀ (attachEdgeOfRooted hk hr D e₀ j) hj := by
  have hj_att : attachEdgeOfRooted hk hr D e₀ j ≠ e₀ := hj
  let qOpt := extractedOptionParent hk hr D e₀
  let TOpt := SimpleGraph.graphOfParentMap qOpt
  have hTOpt : TOpt.IsTree :=
    SimpleGraph.isTree_graphOfParentMap rfl (extractedOptionParent_reach hk hr D e₀)
  have hq_rootParent : hTOpt.rootParent none = qOpt :=
    congrArg Subtype.val
      ((SimpleGraph.rootedTreeEquivParentMap (r := (none : Option (Fin k)))).right_inv
        ⟨qOpt, rfl, extractedOptionParent_reach hk hr D e₀⟩)
  let hF := extractedIsRootedForest hk hr D e₀
  let r₀ := hF.rootOf j
  let pF := (hF.reachable_rootOf j).exists_path_of_dist.choose
  have hpF_path := (hF.reachable_rootOf j).exists_path_of_dist.choose_spec.1
  let hom : extractedForestGraph hk hr D e₀ →g TOpt := ⟨Option.some, fun h ↦ h⟩
  have hadj_rn : TOpt.Adj (some r₀) none := by
    have hr₀ : attachEdgeOfRooted hk hr D e₀ r₀ = e₀ := hF.rootOf_mem_roots j
    simp [TOpt, SimpleGraph.graphOfParentMap_adj, qOpt, extractedOptionParent, hr₀]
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
    walk_map_concat_snd_eq hom (fun _ ↦ rfl) pF hne_r hadj_rn
  have hsnd_Opt : pOpt.snd = qOpt (some j) := congrFun hq_rootParent (some j)
  have hq_val : qOpt (some j) =
      some (parentWalkOfEdge hk hr D e₀ (attachEdgeOfRooted hk hr D e₀ j) hj_att) := by
    dsimp [qOpt, extractedOptionParent]; simp only [hj_att, ↓reduceDIte]
  exact Option.some_injective _ (hsnd_T.symm.trans
    ((congrArg SimpleGraph.Walk.snd hp_same).symm.trans (hsnd_Opt.trans hq_val)))

private noncomputable def extractedForest {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ : D.1.graph.edgeFinset) : HeteroDecoratedRootedForest r where
  graph := extractedForestGraph hk hr D e₀
  roots := extractedRoots hk hr D e₀
  isRootedForest := extractedIsRootedForest hk hr D e₀
  parentEdgeLabel := fun ⟨j, hj⟩ ↦
    let p := parentWalkOfEdge hk hr D e₀ (attachEdgeOfRooted hk hr D e₀ j) hj
    let hspec := parentWalkOfEdge_spec hk hr D e₀ (attachEdgeOfRooted hk hr D e₀ j) hj
    let tp : Fin (r p) := (walkStepEquiv hk hr D.2 p).symm
      ⟨(attachEdgeOfRooted hk hr D e₀ j).1, hspec.2.1⟩
    have htp_ne : tp ≠ extractedRootStep hk hr D e₀ p := fun heq ↦ hspec.2.2.1 <| Subtype.ext <| by
      have h1 := congrArg Subtype.val ((walkStepEquiv hk hr D.2 p).apply_symm_apply
        ⟨(attachEdgeOfRooted hk hr D e₀ j).1, hspec.2.1⟩)
      have h2 := congrArg Subtype.val ((walkStepEquiv hk hr D.2 p).apply_symm_apply
        ⟨(attachEdgeOfRooted hk hr D e₀ p).1, (attachEdgeOfRooted_spec hk hr D e₀ p).2⟩)
      exact h1.symm.trans ((congrArg (fun x ↦ ((walkStepEquiv hk hr D.2 p) x).1) heq).trans h2)
    Fin.cast (by rw [extractedForestParent_eq hk hr D e₀ hj])
      ((succAboveSubtypeEquiv (r p) (hr p) (extractedRootStep hk hr D e₀ p)).symm ⟨tp, htp_ne⟩)

private noncomputable def extractForestOfRooted {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram})
    (e₀ : D.1.graph.edgeFinset) :
    Σ H : HeteroDecoratedRootedForest r,
      (∀ j : Fin k, Fin (r j)) × ({j : Fin k // j ≠ minRoot hk H} → Bool) := by
  classical
  let H := extractedForest hk hr D e₀
  let rootStep := extractedRootStep hk hr D e₀
  let j₀ := minRoot hk H
  exact ⟨H, rootStep, fun ⟨j, _⟩ ↦
    if hj : j ∈ H.roots then
      decide (D.1.vmap j (rootStep j).castSucc = D.1.vmap j₀ (rootStep j₀).succ)
    else
      let p := H.isRootedForest.forestParent j
      let c := H.parentEdgeLabel ⟨j, hj⟩
      let tp := (succAboveSubtypeEquiv (r p) (hr p) (rootStep p) c).1
      decide (D.1.vmap j (rootStep j).castSucc = D.1.vmap p tp.succ)⟩

private lemma extractForestOfRooted_mkGluedMaxWalkTree {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i)
    (code : Σ H : HeteroDecoratedRootedForest r,
      (∀ j : Fin k, Fin (r j)) × ({j : Fin k // j ≠ minRoot hk H} → Bool)) :
    extractForestOfRooted hk hr (mkGluedMaxWalkTree hk hr code).1
      (mkGluedMaxWalkTree hk hr code).2 = code := by
  classical
  rcases code with ⟨H, rootStep, orient⟩
  let D : {Dx : HeteroWalkDiagram r // Dx.IsMaxTreeDiagram} :=
    ⟨gluedDiagram hk hr H rootStep orient, gluedDiagram_isMaxTreeDiagram hk hr H rootStep orient⟩
  let edgeEqv := gluedEdgeEquivSym hk hr H rootStep orient
  let e₀ : D.1.graph.edgeFinset := edgeEqv (Sum.inr ())
  have hmk_eq : mkGluedMaxWalkTree hk hr ⟨H, rootStep, orient⟩ = ⟨D, e₀⟩ := rfl
  rw [hmk_eq]
  let sEquiv : Fin D.1.V ≃ GluedVertex r := gluedDiagramEquiv hk hr H rootStep orient
  have hvmap_s : ∀ j t, sEquiv (D.1.vmap j t) = gluedVmap hk hr H rootStep orient j t :=
    gluedDiagramEquiv_vmap hk hr H rootStep orient
  let qInc : Fin k ⊕ D.1.graph.edgeFinset → Fin k ⊕ D.1.graph.edgeFinset
    | Sum.inl j =>
        if hj : j ∈ H.roots then Sum.inr e₀
        else Sum.inr (edgeEqv (Sum.inl ⟨H.isRootedForest.forestParent j,
          H.parentEdgeLabel ⟨j, hj⟩⟩))
    | Sum.inr e =>
        match edgeEqv.symm e with
        | Sum.inr () => Sum.inr e₀
        | Sum.inl ⟨p, _⟩ => Sum.inl p
  have hwalk_sym : ∀ (j : Fin k) (e : D.1.graph.edgeFinset),
      e.1 ∈ D.1.walkEdges j ↔
        (if hj : j ∈ H.roots then e = e₀
         else e = edgeEqv (Sum.inl ⟨H.isRootedForest.forestParent j,
           H.parentEdgeLabel ⟨j, hj⟩⟩)) ∨
          ∃ c : Fin (r j - 1), e = edgeEqv (Sum.inl ⟨j, c⟩) := fun j e ↦ by
    rw [D.1.walkEdges_def, Finset.mem_image]
    constructor
    · rintro ⟨t, _, he_eq⟩
      have hsym : stepColorSym hr H rootStep j t = edgeEqv.symm e :=
        (step_eq_gluedEdgeEquivSym_iff hk hr H rootStep orient j t (edgeEqv.symm e)).mp
          (he_eq.trans (congrArg Subtype.val (edgeEqv.apply_symm_apply e)).symm)
      dsimp [stepColorSym] at hsym
      by_cases ht : t = rootStep j
      · left; simp only [ht, ↓reduceDIte] at hsym
        split_ifs at hsym ⊢ with hj <;>
          exact (edgeEqv.apply_symm_apply e).symm.trans (congrArg edgeEqv hsym.symm)
      · right; simp only [ht, ↓reduceDIte] at hsym
        exact ⟨_, (edgeEqv.apply_symm_apply e).symm.trans (congrArg edgeEqv hsym.symm)⟩
    · rintro (hatt | ⟨c, rfl⟩)
      · have hsym_eq : stepColorSym hr H rootStep j (rootStep j) = edgeEqv.symm e := by
          dsimp [stepColorSym]; simp only [↓reduceDIte]
          split_ifs at hatt ⊢ with hj <;> subst hatt <;> exact (edgeEqv.symm_apply_apply _).symm
        exact ⟨rootStep j, Finset.mem_univ _,
          ((step_eq_gluedEdgeEquivSym_iff hk hr H rootStep orient j (rootStep j)
            (edgeEqv.symm e)).mpr hsym_eq).trans
            (congrArg Subtype.val (edgeEqv.apply_symm_apply e))⟩
      · let t := (succAboveSubtypeEquiv (r j) (hr j) (rootStep j) c).1
        exact ⟨t, Finset.mem_univ _, (gluedEdgeEquivSym_apply_val hk hr H rootStep orient
          (Sum.inl ⟨j, c⟩)).symm⟩
  have hInc_inl_inr : ∀ (j : Fin k) (e : D.1.graph.edgeFinset),
      D.1.incGraph.Adj (Sum.inl j) (Sum.inr e) ↔
        (SimpleGraph.graphOfParentMap qInc).Adj (Sum.inl j) (Sum.inr e) := fun j e ↦ by
    rw [SimpleGraph.graphOfParentMap_adj, D.1.incGraph_adj_inl_inr, hwalk_sym]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]; dsimp [qInc]
    refine ⟨fun h ↦ h.elim (fun hatt ↦ Or.inl (by split_ifs at hatt ⊢ with hj <;> rw [hatt]))
      (fun ⟨c, he⟩ ↦ Or.inr (by rw [he, edgeEqv.symm_apply_apply])), ?_⟩
    rintro (hq | hq)
    · left; split_ifs at hq ⊢ with hj <;> exact (Sum.inr.inj hq).symm
    · right; rcases hsym : edgeEqv.symm e with ⟨p, c⟩ | ⟨⟩
      · rw [hsym] at hq; injection hq with hp; subst hp
        exact ⟨c, (edgeEqv.apply_symm_apply e).symm.trans (congrArg edgeEqv hsym)⟩
      · rw [hsym] at hq; cases hq
  have hInc_eq : D.1.incGraph = SimpleGraph.graphOfParentMap qInc := by
    ext x y
    rcases x with j | e <;> rcases y with j' | e'
    · rw [SimpleGraph.graphOfParentMap_adj]
      simp only [D.1.not_incGraph_adj_inl_inl, false_iff, not_and]
      intro _; dsimp [qInc]; split_ifs <;> simp
    · exact hInc_inl_inr j e'
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (SimpleGraph.graphOfParentMap qInc)]
      exact hInc_inl_inr j' e
    · rw [SimpleGraph.graphOfParentMap_adj]
      simp only [D.1.not_incGraph_adj_inr_inr, false_iff, not_and]
      intro hne; dsimp [qInc]
      rcases h1 : edgeEqv.symm e with ⟨p₁, c₁⟩ | ⟨⟩ <;>
        rcases h2 : edgeEqv.symm e' with ⟨p₂, c₂⟩ | ⟨⟩
      · simp
      · simp only [reduceCtorEq, false_or, Sum.inr.injEq]; intro he₀_eq; subst he₀_eq
        exact hne (congrArg Sum.inr
          ((edgeEqv.apply_symm_apply e').symm.trans (congrArg edgeEqv h2)).symm)
      · simp only [reduceCtorEq, or_false, Sum.inr.injEq]; intro he₀_eq; subst he₀_eq
        exact hne (congrArg Sum.inr
          ((edgeEqv.apply_symm_apply e).symm.trans (congrArg edgeEqv h1)))
      · exfalso; apply hne; congr 1
        rw [← edgeEqv.apply_symm_apply e, ← edgeEqv.apply_symm_apply e', h1, h2]
  have hqInc_fix : qInc (Sum.inr e₀) = Sum.inr e₀ := by
    dsimp [qInc, e₀]; rw [edgeEqv.symm_apply_apply]
  have hqInc_reach : ∀ x, ∃ m, qInc^[m] x = Sum.inr e₀ := by
    have hinl : ∀ d (j : Fin k), forestDepth H j ≤ d →
        ∃ m, qInc^[m] (Sum.inl j) = Sum.inr e₀ := by
      intro d; induction d with
      | zero =>
        intro j hd
        have hj : j ∈ H.roots := by by_contra hjr; have := forestDepth_parent_add_one H hjr; omega
        exact ⟨1, by simp [qInc, hj]⟩
      | succ d ih =>
        intro j hd
        by_cases hj : j ∈ H.roots
        · exact ⟨1, by simp [qInc, hj]⟩
        · have hdp := forestDepth_parent_add_one H hj
          obtain ⟨m, hm⟩ := ih (H.isRootedForest.forestParent j) (by omega)
          refine ⟨m + 2, ?_⟩
          rw [Function.iterate_add_apply]
          change qInc^[m] (qInc (qInc (Sum.inl j))) = Sum.inr e₀
          have hstep1 : qInc (Sum.inl j) = Sum.inr (edgeEqv
              (Sum.inl ⟨H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj⟩⟩)) := by
            simp [qInc, hj]
          have hstep2 : qInc (Sum.inr (edgeEqv
              (Sum.inl ⟨H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj⟩⟩))) =
              Sum.inl (H.isRootedForest.forestParent j) := by
            dsimp [qInc]; rw [edgeEqv.symm_apply_apply]
          rw [hstep1, hstep2, hm]
    rintro (j | e)
    · exact hinl _ j le_rfl
    · rcases hsym : edgeEqv.symm e with ⟨p, c⟩ | ⟨⟩
      · obtain ⟨m, hm⟩ := hinl _ p le_rfl
        exact ⟨m + 1, by rw [Function.iterate_succ_apply]; dsimp [qInc]; rw [hsym, hm]⟩
      · exact ⟨1, by dsimp [qInc]; rw [hsym]⟩
  let hInc := (D.2.incGraph_isTree_and_card_walkEdges hk hr).1
  have hrootParent_eq : hInc.rootParent (Sum.inr e₀) = qInc := by
    have h1 := (SimpleGraph.rootedTreeEquivParentMap (Sum.inr e₀)).right_inv
      ⟨qInc, hqInc_fix, hqInc_reach⟩
    have h2 : (⟨D.1.incGraph, hInc⟩ : {T // T.IsTree}) =
        (SimpleGraph.rootedTreeEquivParentMap (Sum.inr e₀)).symm ⟨qInc, hqInc_fix, hqInc_reach⟩ :=
      Subtype.ext hInc_eq
    exact congrArg Subtype.val
      ((congrArg (SimpleGraph.rootedTreeEquivParentMap (Sum.inr e₀)) h2).trans h1)
  have hatt_eq : ∀ j : Fin k, attachEdgeOfRooted hk hr D e₀ j =
      if hj : j ∈ H.roots then e₀
      else edgeEqv (Sum.inl ⟨H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj⟩⟩) :=
    fun j ↦ by
      have hspec := (attachEdgeOfRooted_spec hk hr D e₀ j).1
      rw [congrFun hrootParent_eq (Sum.inl j)] at hspec
      dsimp [qInc] at hspec
      split_ifs at hspec ⊢ with hj <;> exact (Sum.inr.inj hspec).symm
  have hroots_ext : (extractedForest hk hr D e₀).roots = H.roots := by
    ext j; dsimp [extractedForest, extractedRoots]; rw [hatt_eq j]
    split_ifs with hj
    · simp [hj]
    · simp only [hj, iff_false]; intro heq
      have h := edgeEqv.injective heq
      cases h
  have hparent_ext : ∀ {j : Fin k} (hj : j ∉ extractedRoots hk hr D e₀),
      parentWalkOfEdge hk hr D e₀ (attachEdgeOfRooted hk hr D e₀ j) hj =
        H.isRootedForest.forestParent j := fun {j} hj ↦ by
    have hj_not : j ∉ H.roots := hroots_ext ▸ hj
    have hspec := (parentWalkOfEdge_spec hk hr D e₀ (attachEdgeOfRooted hk hr D e₀ j) hj).1
    rw [congrFun hrootParent_eq] at hspec
    have hatt_j : attachEdgeOfRooted hk hr D e₀ j =
        edgeEqv (Sum.inl ⟨H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj_not⟩⟩) := by
      rw [hatt_eq j]; simp [hj_not]
    conv_lhs at hspec => rw [hatt_j]
    dsimp [qInc] at hspec
    rw [edgeEqv.symm_apply_apply] at hspec
    exact (Sum.inl.inj hspec).symm
  have hgraph_ext : (extractedForest hk hr D e₀).graph = H.graph := by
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
    dsimp [extractedForest, extractedForestGraph, SimpleGraph.comap]
    rw [SimpleGraph.graphOfParentMap_adj]
    simp only [ne_eq, Option.some.injEq]
    refine and_congr_right fun huv_ne ↦ ?_
    have hq_u : extractedOptionParent hk hr D e₀ (some u) = some v ↔
        (if u ∈ H.roots then u else H.isRootedForest.forestParent u) = v := by
      dsimp [extractedOptionParent]
      by_cases hur : u ∈ H.roots
      · have hau : attachEdgeOfRooted hk hr D e₀ u = e₀ := by rw [hatt_eq u]; simp [hur]
        simp [hau, hur, huv_ne]
      · have hau : attachEdgeOfRooted hk hr D e₀ u ≠ e₀ := fun h ↦ hur (hroots_ext ▸ h)
        simp [hau, hur, hparent_ext hau]
    have hq_v : extractedOptionParent hk hr D e₀ (some v) = some u ↔
        (if v ∈ H.roots then v else H.isRootedForest.forestParent v) = u := by
      dsimp [extractedOptionParent]
      by_cases hvr : v ∈ H.roots
      · have hav : attachEdgeOfRooted hk hr D e₀ v = e₀ := by rw [hatt_eq v]; simp [hvr]
        simp [hav, hvr, Ne.symm huv_ne]
      · have hav : attachEdgeOfRooted hk hr D e₀ v ≠ e₀ := fun h ↦ hvr (hroots_ext ▸ h)
        simp [hav, hvr, hparent_ext hav]
    exact or_congr hq_u hq_v
  have hrootStep_ext : extractedRootStep hk hr D e₀ = rootStep := by
    funext j; dsimp [extractedRootStep]
    apply (walkStepEquiv hk hr D.2 j).injective
    rw [Equiv.apply_symm_apply]; apply Subtype.ext
    change (attachEdgeOfRooted hk hr D e₀ j).1 =
      s(D.1.vmap j (rootStep j).castSucc, D.1.vmap j (rootStep j).succ)
    rw [hatt_eq j]; symm
    split_ifs with hj
    · exact (step_eq_gluedEdgeEquivSym_iff hk hr H rootStep orient j (rootStep j)
        (Sum.inr ())).mpr (by simp [stepColorSym, hj])
    · exact (step_eq_gluedEdgeEquivSym_iff hk hr H rootStep orient j (rootStep j)
        (Sum.inl ⟨H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj⟩⟩)).mpr
        (by simp [stepColorSym, hj])
  have hH_ext : extractedForest hk hr D e₀ = H := by
    refine HeteroDecoratedRootedForest.ext hgraph_ext hroots_ext ?_
    refine heq_of_cast_eq ?_ ?_
    · have hfn : ∀ (G₁ G₂ : SimpleGraph (Fin k)) (_ : G₁ = G₂)
          (R₁ R₂ : Set (Fin k)) (_ : R₁ = R₂)
          (hF₁ : G₁.IsRootedForest R₁) (hF₂ : G₂.IsRootedForest R₂),
          ((v : {v : Fin k // v ∉ R₁}) → Fin (r (hF₁.forestParent v.1) - 1)) =
          ((v : {v : Fin k // v ∉ R₂}) → Fin (r (hF₂.forestParent v.1) - 1)) := by
        rintro _ _ rfl _ _ rfl _ _; rfl
      exact hfn _ _ hgraph_ext _ _ hroots_ext _ _
    · funext ⟨j, hj⟩
      have hcast_val : ∀ (G₁ G₂ : SimpleGraph (Fin k)) (_ : G₁ = G₂)
          (R₁ R₂ : Set (Fin k)) (_ : R₁ = R₂)
          (hF₁ : G₁.IsRootedForest R₁) (hF₂ : G₂.IsRootedForest R₂)
          (f₁ : ∀ v : {v : Fin k // v ∉ R₁}, Fin (r (hF₁.forestParent v.1) - 1))
          (heq_t : ((v : {v : Fin k // v ∉ R₁}) → Fin (r (hF₁.forestParent v.1) - 1)) =
            ((v : {v : Fin k // v ∉ R₂}) → Fin (r (hF₂.forestParent v.1) - 1)))
          (hj₁ : j ∉ R₁) (hj₂ : j ∉ R₂),
          (cast heq_t f₁ ⟨j, hj₂⟩).1 = (f₁ ⟨j, hj₁⟩).1 := by
        rintro _ _ rfl _ _ rfl _ _ _ _ _ _; rfl
      have hj' : j ∉ extractedRoots hk hr D e₀ := by
        change j ∉ (extractedForest hk hr D e₀).roots; rwa [hroots_ext]
      apply Fin.ext
      rw [hcast_val _ _ hgraph_ext _ _ hroots_ext _ _ _ _ hj' hj]
      dsimp [extractedForest]
      let p := parentWalkOfEdge hk hr D e₀ (attachEdgeOfRooted hk hr D e₀ j) hj'
      have hp_eq : p = H.isRootedForest.forestParent j := hparent_ext hj'
      let hspec := parentWalkOfEdge_spec hk hr D e₀ (attachEdgeOfRooted hk hr D e₀ j) hj'
      let tp : Fin (r p) := (walkStepEquiv hk hr D.2 p).symm
        ⟨(attachEdgeOfRooted hk hr D e₀ j).1, hspec.2.1⟩
      have htp_val : tp.1 = ((succAboveSubtypeEquiv (r (H.isRootedForest.forestParent j))
          (hr _) (rootStep _) (H.parentEdgeLabel ⟨j, hj⟩)).1).1 := by
        have hatt_j : attachEdgeOfRooted hk hr D e₀ j =
            edgeEqv (Sum.inl ⟨H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj⟩⟩) := by
          rw [hatt_eq j]; simp [hj]
        have hstep_eq : s(D.1.vmap p tp.castSucc, D.1.vmap p tp.succ) =
            (edgeEqv (Sum.inl ⟨H.isRootedForest.forestParent j, H.parentEdgeLabel ⟨j, hj⟩⟩)).1 := by
          rw [← walkStepEquiv_apply_val hk hr D.2 p tp]
          exact (congrArg Subtype.val ((walkStepEquiv hk hr D.2 p).apply_symm_apply _)).trans
            (congrArg Subtype.val hatt_j)
        let qx := H.isRootedForest.forestParent j
        have hgen : ∀ (px : Fin k) (_ : px = qx) (tpx : Fin (r px)),
            s(D.1.vmap px tpx.castSucc, D.1.vmap px tpx.succ) =
              (edgeEqv (Sum.inl ⟨qx, H.parentEdgeLabel ⟨j, hj⟩⟩)).1 →
            tpx.1 = ((succAboveSubtypeEquiv (r qx) (hr qx) (rootStep qx)
              (H.parentEdgeLabel ⟨j, hj⟩)).1).1 := by
          rintro _ rfl tpx heq_s
          have ht_eq : tpx = (succAboveSubtypeEquiv (r qx) (hr qx) (rootStep qx)
              (H.parentEdgeLabel ⟨j, hj⟩)).1 :=
            (walkStepEquiv hk hr D.2 qx).injective (Subtype.ext (by
              rw [walkStepEquiv_apply_val, walkStepEquiv_apply_val, heq_s,
                gluedEdgeEquivSym_apply_val]; rfl))
          exact congrArg Fin.val ht_eq
        exact hgen p hp_eq tp hstep_eq
      have hrs_val : (extractedRootStep hk hr D e₀ p).1 =
          (rootStep (H.isRootedForest.forestParent j)).1 := by rw [hrootStep_ext, hp_eq]
      dsimp only [p, tp] at htp_val hrs_val
      dsimp [succAboveSubtypeEquiv] at htp_val ⊢
      rw [hrs_val]; split_ifs at htp_val ⊢ <;> omega
  dsimp only [extractForestOfRooted]
  refine Sigma.ext hH_ext (heq_of_cast_eq (by dsimp only; rw [hH_ext]) ?_)
  have hpair : ∀ (Hx : HeteroDecoratedRootedForest r) (hh : H = Hx)
      (rsx : ∀ j : Fin k, Fin (r j)) (_ : rootStep = rsx),
      cast (by rw [← hh])
        (rsx, fun x : {j : Fin k // j ≠ minRoot hk Hx} ↦
          if hj : x.1 ∈ Hx.roots then
            decide (D.1.vmap x.1 (rsx x.1).castSucc =
              D.1.vmap (minRoot hk Hx) (rsx (minRoot hk Hx)).succ)
          else
            let p := Hx.isRootedForest.forestParent x.1
            let c := Hx.parentEdgeLabel ⟨x.1, hj⟩
            let tp := (succAboveSubtypeEquiv (r p) (hr p) (rsx p) c).1
            decide (D.1.vmap x.1 (rsx x.1).castSucc = D.1.vmap p tp.succ)) =
        (rootStep, orient) := by
    intro Hx hh rsx hrs; subst hh; subst hrs
    dsimp only [cast_eq]
    refine Prod.ext rfl (funext fun ⟨j, hjm⟩ ↦ ?_)
    by_cases hj : j ∈ H.roots
    · simp only [hj, ↓reduceDIte]
      suffices (D.1.vmap j (rootStep j).castSucc =
          D.1.vmap (minRoot hk H) (rootStep (minRoot hk H)).succ) ↔ orient ⟨j, hjm⟩ = true by
        cases hb : orient ⟨j, hjm⟩
        · exact decide_eq_false (by rw [this, hb]; decide)
        · exact decide_eq_true (this.mpr hb)
      rw [← sEquiv.injective.eq_iff, hvmap_s, hvmap_s]; dsimp [gluedVmap]
      rw [chainVert_castSucc_eq, chainVert_succ_eq,
        attachPair_of_mem_roots hk hr H rootStep orient hj,
        attachPair_of_mem_roots hk hr H rootStep orient (minRoot_mem_roots hk H)]
      simp only [hjm, ↓reduceDIte]; cases orient ⟨j, hjm⟩ <;> simp
    · simp only [hj, ↓reduceDIte]
      let p := H.isRootedForest.forestParent j
      let c := H.parentEdgeLabel ⟨j, hj⟩
      let tp := (succAboveSubtypeEquiv (r p) (hr p) (rootStep p) c).1
      suffices (D.1.vmap j (rootStep j).castSucc = D.1.vmap p tp.succ) ↔ orient ⟨j, hjm⟩ = true by
        cases hb : orient ⟨j, hjm⟩
        · exact decide_eq_false (by rw [this, hb]; decide)
        · exact decide_eq_true (this.mpr hb)
      rw [← sEquiv.injective.eq_iff, hvmap_s, hvmap_s]; dsimp [gluedVmap]
      rw [chainVert_castSucc_eq, attachPair_of_notMem_roots hk hr H rootStep orient hj]
      simp only [hjm, ↓reduceDIte]
      obtain ⟨hne_p, h1_p, h2_p⟩ := attachPair_spec hk hr H rootStep orient p
      have hinj_p := (chainVert_injective_and_vLevel H p (rootStep p) _ hne_p h1_p h2_p).1
      have huv_ne : chainVert p (rootStep p) (attachPair hk hr H rootStep orient p) tp.castSucc ≠
          chainVert p (rootStep p) (attachPair hk hr H rootStep orient p) tp.succ :=
        fun h ↦ tp.castSucc_lt_succ.ne (hinj_p h)
      cases orient ⟨j, hjm⟩
      · simp only [Bool.false_eq_true, iff_false]; exact huv_ne
      · simp only [iff_true]; exact rfl
  exact hpair (extractedForest hk hr D e₀) hH_ext.symm
    (extractedRootStep hk hr D e₀) hrootStep_ext.symm

private lemma mkGluedMaxWalkTree_extractForestOfRooted {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i)
    (de : Σ D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram}, D.1.graph.edgeFinset) :
    mkGluedMaxWalkTree hk hr (extractForestOfRooted hk hr de.1 de.2) = de := by
  classical
  rcases de with ⟨D, e₀⟩
  let H := extractedForest hk hr D e₀
  let rootStep := extractedRootStep hk hr D e₀
  let orient : {j : Fin k // j ≠ minRoot hk H} → Bool := fun ⟨j, _⟩ ↦
    if hj : j ∈ H.roots then
      decide (D.1.vmap j (rootStep j).castSucc =
        D.1.vmap (minRoot hk H) (rootStep (minRoot hk H)).succ)
    else
      let p := H.isRootedForest.forestParent j
      let c := H.parentEdgeLabel ⟨j, hj⟩
      let tp := (succAboveSubtypeEquiv (r p) (hr p) (rootStep p) c).1
      decide (D.1.vmap j (rootStep j).castSucc = D.1.vmap p tp.succ)
  have hcode_eq : extractForestOfRooted hk hr D e₀ = ⟨H, rootStep, orient⟩ := rfl
  rw [hcode_eq]
  let φ : GluedVertex r → Fin D.1.V
    | Sum.inl false => D.1.vmap (minRoot hk H) (rootStep (minRoot hk H)).castSucc
    | Sum.inl true => D.1.vmap (minRoot hk H) (rootStep (minRoot hk H)).succ
    | Sum.inr ⟨j, c⟩ =>
        if c.1 < (rootStep j).1 then D.1.vmap j ⟨c.1, by have := c.2; omega⟩
        else D.1.vmap j ⟨c.1 + 2, by have := c.2; omega⟩
  have hatt_edge : ∀ j : Fin k,
      s(D.1.vmap j (rootStep j).castSucc, D.1.vmap j (rootStep j).succ) =
        (attachEdgeOfRooted hk hr D e₀ j).1 := fun j ↦ by
    rw [← walkStepEquiv_apply_val hk hr D.2 j (rootStep j)]
    exact congrArg Subtype.val ((walkStepEquiv hk hr D.2 j).apply_symm_apply
      ⟨(attachEdgeOfRooted hk hr D e₀ j).1, (attachEdgeOfRooted_spec hk hr D e₀ j).2⟩)
  have hφ_vmap : ∀ (j : Fin k) (t : Fin (r j + 1)),
      φ (gluedVmap hk hr H rootStep orient j t) = D.1.vmap j t := by
    suffices ∀ d (j : Fin k), forestDepth H j = d → ∀ t : Fin (r j + 1),
        φ (gluedVmap hk hr H rootStep orient j t) = D.1.vmap j t from fun j t ↦ this _ j rfl t
    intro d; induction d with
    | zero =>
      intro j hd
      have hj : j ∈ H.roots := by by_contra hjr; have := forestDepth_parent_add_one H hjr; omega
      have hatt_j : (attachEdgeOfRooted hk hr D e₀ j).1 = e₀.1 := congrArg Subtype.val hj
      have hatt_j₀ : (attachEdgeOfRooted hk hr D e₀ (minRoot hk H)).1 = e₀.1 :=
        congrArg Subtype.val (minRoot_mem_roots hk H)
      have hsym_eq : s(D.1.vmap j (rootStep j).castSucc, D.1.vmap j (rootStep j).succ) =
          s(D.1.vmap (minRoot hk H) (rootStep (minRoot hk H)).castSucc,
            D.1.vmap (minRoot hk H) (rootStep (minRoot hk H)).succ) :=
        (hatt_edge j).trans (hatt_j.trans (hatt_j₀.symm.trans (hatt_edge _).symm))
      have hab_φ : φ (attachPair hk hr H rootStep orient j).1 =
            D.1.vmap j (rootStep j).castSucc ∧
          φ (attachPair hk hr H rootStep orient j).2 =
            D.1.vmap j (rootStep j).succ := by
        rw [attachPair_of_mem_roots hk hr H rootStep orient hj]
        by_cases hjm : j = minRoot hk H
        · subst hjm; simp only [↓reduceDIte]; exact ⟨rfl, rfl⟩
        · simp only [hjm, ↓reduceDIte]
          have hor_j : orient ⟨j, hjm⟩ = decide (D.1.vmap j (rootStep j).castSucc =
              D.1.vmap (minRoot hk H) (rootStep (minRoot hk H)).succ) := by
            dsimp [orient]; simp only [hj, ↓reduceDIte]
          rcases Sym2.eq_iff.mp hsym_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hne : D.1.vmap j (rootStep j).castSucc ≠
                D.1.vmap (minRoot hk H) (rootStep (minRoot hk H)).succ :=
              ha ▸ D.1.loopless (minRoot hk H) (rootStep (minRoot hk H))
            rw [hor_j, decide_eq_false hne]; exact ⟨ha.symm, hb.symm⟩
          · rw [hor_j, decide_eq_true ha]; exact ⟨ha.symm, hb.symm⟩
      intro t; dsimp [gluedVmap, chainVert]
      split_ifs with h1 h2 h3
      · dsimp [φ]; simp only [h1, ↓reduceIte]
      · rw [hab_φ.1]; congr 1; exact Fin.ext h2.symm
      · rw [hab_φ.2]; congr 1; exact Fin.ext h3.symm
      · dsimp [φ]; have hnot : ¬ (t.1 - 2 < (rootStep j).1) := by omega
        simp only [hnot, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
    | succ d ih =>
      intro j hd
      by_cases hj : j ∈ H.roots
      · exfalso; have := forestDepth_eq_zero_of_mem_roots H hj; omega
      · set p := H.isRootedForest.forestParent j
        let c := H.parentEdgeLabel ⟨j, hj⟩
        let tp := (succAboveSubtypeEquiv (r p) (hr p) (rootStep p) c).1
        have hdp : forestDepth H p = d := by
          have := forestDepth_parent_add_one H hj; dsimp only [p]; omega
        have hih_p := ih p hdp
        have hsym_eq : s(D.1.vmap j (rootStep j).castSucc, D.1.vmap j (rootStep j).succ) =
            s(D.1.vmap p tp.castSucc, D.1.vmap p tp.succ) := by
          rw [hatt_edge j]
          let p0 := parentWalkOfEdge hk hr D e₀ (attachEdgeOfRooted hk hr D e₀ j) hj
          have hp_eq : p = p0 := extractedForestParent_eq hk hr D e₀ hj
          let hspec := parentWalkOfEdge_spec hk hr D e₀ (attachEdgeOfRooted hk hr D e₀ j) hj
          let tp0 : Fin (r p0) := (walkStepEquiv hk hr D.2 p0).symm
            ⟨(attachEdgeOfRooted hk hr D e₀ j).1, hspec.2.1⟩
          have htp0_edge : s(D.1.vmap p0 tp0.castSucc, D.1.vmap p0 tp0.succ) =
              (attachEdgeOfRooted hk hr D e₀ j).1 := by
            rw [← walkStepEquiv_apply_val hk hr D.2 p0 tp0]
            exact congrArg Subtype.val ((walkStepEquiv hk hr D.2 p0).apply_symm_apply _)
          have htp_eq : tp.1 = tp0.1 := by
            have hne0 : tp0 ≠ rootStep p0 := fun hv ↦ hspec.2.2.1 <| Subtype.ext <|
              htp0_edge.symm.trans ((congrArg (fun x : Fin (r p0) ↦
                s(D.1.vmap p0 x.castSucc, D.1.vmap p0 x.succ)) hv).trans (hatt_edge p0))
            have hc_val : c.1 = (((succAboveSubtypeEquiv (r p0) (hr p0) (rootStep p0)).symm
                ⟨tp0, hne0⟩).1) := by dsimp [c, H, extractedForest]
            have hrs_p : (rootStep p).1 = (rootStep p0).1 := by rw [hp_eq]
            dsimp [tp, succAboveSubtypeEquiv] at hc_val ⊢
            have hne0' : tp0.1 ≠ (rootStep p0).1 := Fin.val_ne_of_ne hne0
            rw [hc_val, hrs_p]; split_ifs <;> omega
          have hgen : ∀ (px : Fin k) (_ : px = p0) (tpx : Fin (r px)), tpx.1 = tp0.1 →
              (attachEdgeOfRooted hk hr D e₀ j).1 =
                s(D.1.vmap px tpx.castSucc, D.1.vmap px tpx.succ) :=
            by rintro _ rfl tpx hval; rw [Fin.ext hval, htp0_edge]
          exact hgen p hp_eq tp htp_eq
        have hjm : j ≠ minRoot hk H := fun heq ↦ hj (heq ▸ minRoot_mem_roots hk H)
        have hor_j : orient ⟨j, hjm⟩ =
            decide (D.1.vmap j (rootStep j).castSucc = D.1.vmap p tp.succ) := by
          dsimp [orient]; simp only [hj, ↓reduceDIte]; rfl
        have hab_φ : φ (attachPair hk hr H rootStep orient j).1 =
              D.1.vmap j (rootStep j).castSucc ∧
            φ (attachPair hk hr H rootStep orient j).2 =
              D.1.vmap j (rootStep j).succ := by
          rw [attachPair_of_notMem_roots hk hr H rootStep orient hj]
          simp only [hjm, ↓reduceDIte]
          have hu_φ : φ (gluedVmap hk hr H rootStep orient p tp.castSucc) =
              D.1.vmap p tp.castSucc := hih_p tp.castSucc
          have hv_φ : φ (gluedVmap hk hr H rootStep orient p tp.succ) =
              D.1.vmap p tp.succ := hih_p tp.succ
          dsimp [gluedVmap] at hu_φ hv_φ
          rcases Sym2.eq_iff.mp hsym_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have hne : D.1.vmap j (rootStep j).castSucc ≠ D.1.vmap p tp.succ :=
              ha ▸ D.1.loopless p tp
            rw [hor_j, decide_eq_false hne]
            exact ⟨hu_φ.trans ha.symm, hv_φ.trans hb.symm⟩
          · rw [hor_j, decide_eq_true ha]
            exact ⟨hv_φ.trans ha.symm, hu_φ.trans hb.symm⟩
        intro t; dsimp [gluedVmap, chainVert]
        split_ifs with h1 h2 h3
        · dsimp [φ]; simp only [h1, ↓reduceIte]
        · rw [hab_φ.1]; congr 1; exact Fin.ext h2.symm
        · rw [hab_φ.2]; congr 1; exact Fin.ext h3.symm
        · dsimp [φ]; have hnot : ¬ (t.1 - 2 < (rootStep j).1) := by omega
          simp only [hnot, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hφ_surj : Function.Surjective φ := fun v ↦
    let ⟨⟨j, t⟩, hv⟩ := D.1.surj v
    ⟨gluedVmap hk hr H rootStep orient j t, (hφ_vmap j t).trans hv⟩
  have hφ_card : Fintype.card (GluedVertex r) = Fintype.card (Fin D.1.V) := by
    rw [card_gluedVertex hk hr, Fintype.card_fin, ((D.1.isMaxTreeDiagram_iff hk).mp D.2).2]
  let φEquiv : GluedVertex r ≃ Fin D.1.V :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hφ_card⟩)
  let g := gluedFlatSeq hk hr H rootStep orient
  let fD : Fin (∑ j : Fin k, (r j + 1)) → Fin D.1.V := fun i ↦
    let p := (finSigmaFinEquiv (n := fun j : Fin k ↦ r j + 1)).symm i
    D.1.vmap p.1 p.2
  have hfD_surj : Function.Surjective fD := fun v ↦
    let ⟨p, hp⟩ := D.1.surj v
    ⟨finSigmaFinEquiv (n := fun j : Fin k ↦ r j + 1) p, by
      dsimp [fD]; rw [Equiv.symm_apply_apply]; exact hp⟩
  have hcomp_D : φEquiv.symm.toEmbedding ∘ fD = g := funext fun i ↦
    φEquiv.injective (by
      change φ (φEquiv.symm (fD i)) = φ (g i)
      rw [show φ (φEquiv.symm (fD i)) = φEquiv (φEquiv.symm (fD i)) from rfl,
        Equiv.apply_symm_apply]
      exact (hφ_vmap _ _).symm)
  have hdec_eq : canonicalDecomposition g = ⟨D.1.V, fD, φEquiv.symm.toEmbedding⟩ :=
    canonicalDecomposition_unique
      (canonicalDecomposition_surjective g) (canonicalDecomposition_isCanonicalSeq g)
      (canonicalDecomposition_comp g) hfD_surj D.1.canonical hcomp_D
  let D' := gluedDiagram hk hr H rootStep orient
  have hV_res : D'.V = D.1.V := congrArg Sigma.fst hdec_eq
  have hvmap_res : HEq D'.vmap D.1.vmap := by
    have hgen : ∀ (dec : Σ V : ℕ, (Fin (∑ j : Fin k, (r j + 1)) → Fin V) ×
        (Fin V ↪ GluedVertex r)), dec = ⟨D.1.V, fD, φEquiv.symm.toEmbedding⟩ →
        HEq (fun (j : Fin k) (t : Fin (r j + 1)) ↦
          dec.2.1 (finSigmaFinEquiv (n := fun i : Fin k ↦ r i + 1) ⟨j, t⟩)) D.1.vmap := by
      rintro _ rfl; refine heq_of_eq (funext fun j ↦ funext fun t ↦ ?_)
      dsimp [fD]; rw [Equiv.symm_apply_apply]
    exact hgen (canonicalDecomposition g) hdec_eq
  have hD'_eq : D' = D.1 := HeteroWalkDiagram.ext hV_res hvmap_res
  let D_glued : {Dx : HeteroWalkDiagram r // Dx.IsMaxTreeDiagram} :=
    ⟨D', gluedDiagram_isMaxTreeDiagram hk hr H rootStep orient⟩
  have hD_sub : D_glued = D := Subtype.ext hD'_eq
  have hsigma_eq : ∀ (D₁ D₂ : {Dx : HeteroWalkDiagram r // Dx.IsMaxTreeDiagram})
      (_ : D₁ = D₂) (e₁ : D₁.1.graph.edgeFinset) (e₂ : D₂.1.graph.edgeFinset),
      HEq e₁.1 e₂.1 →
      (⟨D₁, e₁⟩ : Σ Dx : {Dx : HeteroWalkDiagram r // Dx.IsMaxTreeDiagram},
        Dx.1.graph.edgeFinset) = ⟨D₂, e₂⟩ := by
    rintro _ _ rfl _ _ hh; congr 1; exact Subtype.ext (eq_of_heq hh)
  have hsym_heq : ∀ (Dx₁ Dx₂ : HeteroWalkDiagram r), Dx₁ = Dx₂ → ∀ j (t : Fin (r j)),
      HEq (s(Dx₁.vmap j t.castSucc, Dx₁.vmap j t.succ))
          (s(Dx₂.vmap j t.castSucc, Dx₂.vmap j t.succ)) := by rintro _ _ rfl _ _; rfl
  exact hsigma_eq D_glued D hD_sub _ e₀
    ((heq_of_eq (gluedEdgeEquivSym_apply_val hk hr H rootStep orient (Sum.inr ()))).trans
      ((hsym_heq D' D.1 hD'_eq _ _).trans
        (heq_of_eq ((hatt_edge (minRoot hk H)).trans
          (congrArg Subtype.val (minRoot_mem_roots hk H))))))

/-- Explicit bijection between rooted maximal heterogeneous walk-tree diagrams `(D, e₀)` and
tuples `(H, rootStep, orient)` consisting of a `HeteroDecoratedRootedForest r`, an attachment step
per walk, and `k - 1` relative orientation bits (`1 ≤ k`, `∀ i, 1 ≤ r i`). -/
noncomputable def heteroMaxWalkTreeRootedEquiv {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i) :
    (Σ D : {D : HeteroWalkDiagram r // D.IsMaxTreeDiagram}, D.1.graph.edgeFinset) ≃
      (Σ H : HeteroDecoratedRootedForest r,
        (∀ j : Fin k, Fin (r j)) × ({j : Fin k // j ≠ minRoot hk H} → Bool)) where
  toFun de := extractForestOfRooted hk hr de.1 de.2
  invFun code := mkGluedMaxWalkTree hk hr code
  left_inv := mkGluedMaxWalkTree_extractForestOfRooted hk hr
  right_inv := extractForestOfRooted_mkGluedMaxWalkTree hk hr

/-- Underlying diagram of `(heteroMaxWalkTreeRootedEquiv hk hr).symm code`. -/
theorem heteroMaxWalkTreeRootedEquiv_symm_fst {k : ℕ} (hk : 1 ≤ k) {r : Fin k → ℕ}
    (hr : ∀ i, 1 ≤ r i)
    (code : Σ H : HeteroDecoratedRootedForest r,
      (∀ j : Fin k, Fin (r j)) × ({j : Fin k // j ≠ minRoot hk H} → Bool)) :
    (((heteroMaxWalkTreeRootedEquiv hk hr).symm code).1.1) =
      gluedDiagram hk hr code.1 code.2.1 code.2.2 := by
  unfold heteroMaxWalkTreeRootedEquiv mkGluedMaxWalkTree; rfl

end MaxWalkTreeBijection

end Papers.arxiv_2407_11667
