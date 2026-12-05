module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.UnifiedCycleSpectrum

import PaperLib.Combinatorics.SimpleGraph.Spectrum
import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum

/-!
# Unified Path Baseline, Structure, and Counting Parameters (Section 7)

Formalizes the path-graph spectral baseline, the structured representation `UnifiedPath H` of a
unified path, its equivalence with `IsUnifiedPath H`, and the component-counting parameters for
Theorem 7.2 of R. Vishnupriya and R. Rajkumar, "New matrices for spectral hypergraph theory, I"
(`arXiv:2411.07214v1`):

1. **Graph path baseline (`Part1.tex`, lines 599--600)**: `roots_charpoly_pathGraph_eq_map_Icc`
   and `unifiedSpectrum_ofSimpleGraph_pathGraph` establish the eigenvalues
   $2 \cos(\pi k / (n + 2))$ ($k = 1, \dots, n + 1$) of a path graph $P_{n+1}$.
2. **Structured unified paths (`UnifiedPath H`)**: encodes a path arrangement
   $S_0, S_1, \dots, S_n$ ($n \ge 2$), simplicity `isSimple_of_unifiedPath`, and equivalence
   `nonempty_unifiedPath_iff_isUnifiedPath` with `IsUnifiedPath H`.
3. **Counting parameters (`Part1.tex`, lines 688--725)**: `pathInteriorK2Count` ($t_1$),
   `pathK2Count` ($t$) with four-way piecewise formula `pathK2Count_eq_piecewise`, and
   `pathP3Count` ($t'$) with partition-sum identities `add_two_mul_pathP3Count_eq` and
   `two_mul_pathP3Count_eq`.

All results are proved in Lean with standard axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 7 (`\label{sec7}`,
  lines 599--601, 688--725).

## Formalization Notes

None for the baseline, structure, and counting parameter identities; see `UnifiedPathSpectrum.lean`
for Section 7 Theorem 7.2 and Corollary 7.2 notes.
-/

public section

open scoped Finset BigOperators Polynomial Matrix

namespace Papers.arxiv_2411_07214

/-! ### 1. Graph Path Baseline (`Part1.tex`, lines 599--600) -/

section PathGraphBaseline

/-- Multiset of roots of the real adjacency characteristic polynomial of
`SimpleGraph.pathGraph (n + 1)`, consisting of `2 cos(π k / (n + 2))` for
`k ∈ Finset.Icc 1 (n + 1)`. -/
theorem roots_charpoly_pathGraph_eq_map_Icc (n : ℕ) :
    ((SimpleGraph.pathGraph (n + 1)).adjMatrix ℝ).charpoly.roots =
      Multiset.map (fun k : ℕ ↦ 2 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 2)))
        (Finset.Icc 1 (n + 1)).val := by
  have hchar : ((SimpleGraph.pathGraph (n + 1)).adjMatrix ℝ).charpoly =
      ∏ i : Fin (n + 1),
        (Polynomial.X - Polynomial.C (SimpleGraph.pathAdjEigenvalue (n + 1) i)) := by
    rw [SimpleGraph.charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly,
      SimpleGraph.signedAdjCharpoly_pathGraph_real_eq_neg_one_pow_mul_prod,
      Fintype.card_fin, ← mul_assoc, ← mul_pow]
    simp
  have hne : (∏ i : Fin (n + 1),
      (Polynomial.X - Polynomial.C (SimpleGraph.pathAdjEigenvalue (n + 1) i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have hroots : ((SimpleGraph.pathGraph (n + 1)).adjMatrix ℝ).charpoly.roots =
      Multiset.map (SimpleGraph.pathAdjEigenvalue (n + 1)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ hne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [hroots]
  let f : Fin (n + 1) → ℕ := fun i ↦ i.val + 1
  have hf_mem : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      f i ∈ Finset.Icc 1 (n + 1) := by
    intro i _; dsimp [f]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hf_inj : ∀ i₁ ∈ (Finset.univ : Finset (Fin (n + 1))),
      ∀ i₂ ∈ (Finset.univ : Finset (Fin (n + 1))), f i₁ = f i₂ → i₁ = i₂ := by
    intro i₁ _ i₂ _ h; ext; dsimp [f] at h; omega
  have hf_surj : ∀ k ∈ Finset.Icc 1 (n + 1),
      ∃ i ∈ (Finset.univ : Finset (Fin (n + 1))), f i = k := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp [f]; omega⟩
  have himg : Finset.Icc 1 (n + 1) = Finset.univ.image f := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hk ↦ let ⟨i, _, hi⟩ := hf_surj k hk; ⟨i, hi⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ hf_mem i (Finset.mem_univ i)⟩
  rw [himg, Finset.image_val_of_injOn (fun a ha b hb h ↦ hf_inj a ha b hb h), Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  dsimp [Function.comp_def, f]
  rw [SimpleGraph.pathAdjEigenvalue_apply]
  congr 2; push_cast; ring

/-- For any length `n`, the unified spectrum of the path graph
`ofSimpleGraph (SimpleGraph.pathGraph (n + 1))` consists of `2 * Real.cos (Real.pi * k / (n + 2))`
for `k ∈ Finset.Icc 1 (n + 1)` (`Part1.tex`, lines 599--600). -/
theorem unifiedSpectrum_ofSimpleGraph_pathGraph (n : ℕ) :
    unifiedSpectrum (ofSimpleGraph (SimpleGraph.pathGraph (n + 1))) =
      Multiset.map (fun k : ℕ ↦ 2 * Real.cos (Real.pi * (k : ℝ) / ((n : ℝ) + 2)))
        (Finset.Icc 1 (n + 1)).val := by
  rw [← roots_unifiedCharpoly_eq_unifiedSpectrum, unifiedCharpoly_ofSimpleGraph ℝ]
  rw [Subsingleton.elim (Classical.decEq (Fin (n + 1))) inferInstance]
  exact roots_charpoly_pathGraph_eq_map_Icc n

end PathGraphBaseline

/-! ### 2. Structured Unified Paths and Equivalence with `IsUnifiedPath` -/

section UnifiedPathStructure

/-- Structured representation of a unified path `S₀, S₁, ..., Sₙ` of length `n ≥ 2`, with
`edges i` joining `parts i.castSucc` and `parts i.succ`. -/
structure UnifiedPath {V E : Type*} (H : MultiHypergraph V E) where
  /-- Length `n ≥ 2` (number of hyperedges) of the unified path. -/
  n : ℕ
  /-- Minimum path length `2 ≤ n`. -/
  two_le_n : 2 ≤ n
  /-- Pairwise disjoint nonempty vertex parts `S₀, ..., Sₙ`. -/
  parts : Fin (n + 1) → Finset V
  /-- Every part `parts i` is nonempty. -/
  parts_nonempty : ∀ i : Fin (n + 1), (parts i).Nonempty
  /-- Distinct parts are pairwise disjoint. -/
  parts_pairwise_disjoint : Pairwise fun i j ↦ Disjoint (parts i) (parts j)
  /-- Sequential enumeration of all active edges of `H`. -/
  edges : Fin n → E
  /-- Distinct indices map to distinct hyperedges. -/
  edges_injective : Function.Injective edges
  /-- Every `edges i` is an active edge of `H`. -/
  edges_mem : ∀ i : Fin n, edges i ∈ H.edges
  /-- Every active edge of `H` occurs as `edges i`. -/
  edges_cover : ∀ e ∈ H.edges, ∃ i : Fin n, edges i = e
  /-- Edge `edges i` has incidence set `S_i ∪ S_{i+1}`. -/
  inc_edges : ∀ i : Fin n,
    H.inc (edges i) =
      let _ := Classical.decEq V
      parts i.castSucc ∪ parts i.succ
  /-- Every vertex of `H` belongs to some active edge. -/
  verts_covered : ∀ v ∈ H.verts, ∃ e ∈ H.edges, v ∈ H.inc e

variable {V E : Type*} {H : MultiHypergraph V E}

/-- Edge incidence expansion for `P : UnifiedPath H` using any `[DecidableEq V]` instance. -/
lemma pathInc (P : UnifiedPath H) [DecidableEq V] (i : Fin P.n) :
    H.inc (P.edges i) = P.parts i.castSucc ∪ P.parts i.succ := by
  have h := P.inc_edges i
  rwa [Subsingleton.elim (Classical.decEq V) inferInstance] at h

/-- A nonempty subset of `P.parts j` contained in `P.parts a ∪ P.parts b` forces `j = a` or
`j = b`. -/
lemma path_subset_parts_union_imp (P : UnifiedPath H) [DecidableEq V] {S : Finset V}
    (hSne : S.Nonempty) {j a b : Fin (P.n + 1)} (hSj : S ⊆ P.parts j)
    (hSub : S ⊆ P.parts a ∪ P.parts b) :
    j = a ∨ j = b := by
  obtain ⟨x, hx⟩ := hSne
  rcases Finset.mem_union.mp (hSub hx) with hxa | hxb
  · left; by_contra hne
    exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hne) (hSj hx) hxa
  · right; by_contra hne
    exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hne) (hSj hx) hxb

/-- Equality of consecutive part pairs `{i, i + 1}` and `{m, m + 1}` forces `i = m`. -/
lemma path_pair_eq_imp {n : ℕ} {i m : Fin n}
    (h1 : i.castSucc = m.castSucc ∨ i.castSucc = m.succ)
    (h2 : i.succ = m.castSucc ∨ i.succ = m.succ) : i = m := by
  rcases h1 with h | h <;> rcases h2 with h' | h' <;>
    have hv1 := congrArg Fin.val h <;> have hv2 := congrArg Fin.val h' <;>
    simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2 <;>
    ext <;> omega

/-- Every multi-hypergraph admitting a `UnifiedPath` is simple (`IsLoopless` and
`HasNoMultipleEdges`). -/
theorem isSimple_of_unifiedPath (P : UnifiedPath H) : IsSimple H := by
  classical
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := P.edges_cover e he
    have hne : i.castSucc ≠ i.succ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    rw [pathInc P i, Finset.card_union_of_disjoint (P.parts_pairwise_disjoint hne)]
    exact Nat.add_le_add (Finset.card_pos.mpr (P.parts_nonempty _))
      (Finset.card_pos.mpr (P.parts_nonempty _))
  · obtain ⟨i₁, rfl⟩ := P.edges_cover e₁ he₁
    obtain ⟨i₂, rfl⟩ := P.edges_cover e₂ he₂
    have h1 := path_subset_parts_union_imp P (P.parts_nonempty i₁.castSucc) le_rfl (by
      rw [← pathInc P i₂, ← heq, pathInc P i₁]; exact Finset.subset_union_left)
    have h2 := path_subset_parts_union_imp P (P.parts_nonempty i₁.succ) le_rfl (by
      rw [← pathInc P i₂, ← heq, pathInc P i₁]; exact Finset.subset_union_right)
    rw [path_pair_eq_imp h1 h2]

/-- Every vertex part `P.parts k` of a unified path belongs to `unifiedIndex H`. -/
lemma mem_unifiedIndex_of_unifiedPath (P : UnifiedPath H) (k : Fin (P.n + 1)) :
    P.parts k ∈ unifiedIndex H := by
  classical
  by_cases hlast : k.val < P.n
  · let i : Fin P.n := ⟨k.val, hlast⟩
    refine mem_unifiedIndex_iff.mpr (Or.inr ⟨P.edges i, P.edges_mem i, P.parts_nonempty k, ?_⟩)
    have hinc := pathInc P i
    have hk : k = i.castSucc := Fin.ext rfl
    have hne : i.castSucc ≠ i.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hk ▸ hinc ▸ Finset.subset_union_left, fun heq ↦ ?_⟩
    obtain ⟨x, hx⟩ := P.parts_nonempty i.succ
    have hx' : x ∈ P.parts i.castSucc := hk ▸ (heq ▸ hinc ▸ Finset.subset_union_right hx)
    exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hne) hx' hx
  · have hkn : k.val = P.n := by omega
    have hn_pos : 0 < P.n := by have := P.two_le_n; omega
    let i : Fin P.n := ⟨P.n - 1, by omega⟩
    refine mem_unifiedIndex_iff.mpr (Or.inr ⟨P.edges i, P.edges_mem i, P.parts_nonempty k, ?_⟩)
    have hinc := pathInc P i
    have hk : k = i.succ := Fin.ext (by simp [i]; omega)
    have hne : i.castSucc ≠ i.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hk ▸ hinc ▸ Finset.subset_union_right, fun heq ↦ ?_⟩
    obtain ⟨x, hx⟩ := P.parts_nonempty i.castSucc
    have hx' : x ∈ P.parts i.succ := hk ▸ (heq ▸ hinc ▸ Finset.subset_union_left hx)
    exact Finset.disjoint_left.mp (P.parts_pairwise_disjoint hne) hx hx'

/-- View `P.parts k` as an element of `unifiedIndex H`. -/
def pathPartIdx (P : UnifiedPath H) (k : Fin (P.n + 1)) : unifiedIndex H :=
  ⟨P.parts k, mem_unifiedIndex_of_unifiedPath P k⟩

/-- Definitional expansion of `pathPartIdx`. -/
lemma pathPartIdx_def (P : UnifiedPath H) (k : Fin (P.n + 1)) :
    pathPartIdx P k = ⟨P.parts k, mem_unifiedIndex_of_unifiedPath P k⟩ := by rfl

/-- Underlying vertex finset of `pathPartIdx P k`. -/
@[simp]
lemma pathPartIdx_coe (P : UnifiedPath H) (k : Fin (P.n + 1)) :
    (pathPartIdx P k).1 = P.parts k := by rfl

private lemma pathPartIdx_eq_of_val_eq (P : UnifiedPath H) {a b : Fin (P.n + 1)}
    (h : a.val = b.val) : pathPartIdx P a = pathPartIdx P b := by
  have : a = b := Fin.ext h
  subst this; rfl

private def pathCastWalk {A A' B B' : unifiedIndex H} (hA : A = A') (hB : B = B')
    (w : ExactWalk H A B) : ExactWalk H A' B' := hA ▸ hB ▸ w

private lemma pathCastWalk_parts {A A' B B' : unifiedIndex H} (hA : A = A') (hB : B = B')
    (w : ExactWalk H A B) : (pathCastWalk hA hB w).parts = w.parts := by
  subst hA; subst hB; rfl

private lemma pathCastWalk_edgeList {A A' B B' : unifiedIndex H} (hA : A = A') (hB : B = B')
    (w : ExactWalk H A B) : (pathCastWalk hA hB w).edgeList = w.edgeList := by
  subst hA; subst hB; rfl

private def pathWalkAux (P : UnifiedPath H) :
    ∀ (m : ℕ) (hm : m ≤ P.n),
      ExactWalk H (pathPartIdx P ⟨P.n - m, by omega⟩) (pathPartIdx P ⟨P.n, Nat.lt_succ_self P.n⟩)
  | 0, _ =>
    pathCastWalk (pathPartIdx_eq_of_val_eq P (by simp)) rfl ExactWalk.nil
  | m + 1, hm => by
    classical
    let k := P.n - (m + 1)
    let i : Fin P.n := ⟨k, by omega⟩
    have hnext : pathPartIdx P i.succ = pathPartIdx P ⟨P.n - m, by omega⟩ :=
      pathPartIdx_eq_of_val_eq P (by simp [i, k]; omega)
    have hdisj : Disjoint (pathPartIdx P i.castSucc).1 (pathPartIdx P ⟨P.n - m, by omega⟩).1 := by
      rw [← hnext]
      exact P.parts_pairwise_disjoint fun h ↦ by have := congrArg Fin.val h; simp at this
    have hunion : (let _ := Classical.decEq V
        (pathPartIdx P i.castSucc).1 ∪ (pathPartIdx P ⟨P.n - m, by omega⟩).1) =
        H.inc (P.edges i) := by
      rw [Subsingleton.elim (Classical.decEq V) inferInstance, ← hnext]
      exact (pathInc P i).symm
    exact ExactWalk.cons (P.edges i) (P.edges_mem i) hdisj hunion (pathWalkAux P m (by omega))

private lemma pathWalkAux_parts (P : UnifiedPath H) :
    ∀ (m : ℕ) (hm : m ≤ P.n),
      (pathWalkAux P m hm).parts =
        List.ofFn fun j : Fin (m + 1) ↦ pathPartIdx P ⟨P.n - m + j.val, by omega⟩
  | 0, hm => by
    rw [pathWalkAux, pathCastWalk_parts, ExactWalk.parts_nil, List.ofFn_succ, List.ofFn_zero]
    simp
  | m + 1, hm => by
    rw [pathWalkAux, ExactWalk.parts_cons, pathWalkAux_parts P m (by omega)]
    conv_rhs => rw [List.ofFn_succ]
    refine congrArg₂ (· :: ·) (pathPartIdx_eq_of_val_eq P (by simp)) ?_
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    simp only [List.getElem_ofFn, Fin.val_succ]
    exact pathPartIdx_eq_of_val_eq P (by simp only; omega)

private lemma pathWalkAux_edgeList (P : UnifiedPath H) :
    ∀ (m : ℕ) (hm : m ≤ P.n),
      (pathWalkAux P m hm).edgeList =
        List.ofFn fun j : Fin m ↦ P.edges ⟨P.n - m + j.val, by omega⟩
  | 0, hm => by
    rw [pathWalkAux, pathCastWalk_edgeList, ExactWalk.edgeList_nil, List.ofFn_zero]
  | m + 1, hm => by
    rw [pathWalkAux, ExactWalk.edgeList_cons, pathWalkAux_edgeList P m (by omega), List.ofFn_succ]
    congr 1
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    simp only [List.getElem_ofFn, Fin.val_succ]
    congr 1; ext; dsimp; omega

private lemma isUnifiedPath_of_unifiedPath (P : UnifiedPath H) : IsUnifiedPath H := by
  classical
  let w : ExactWalk H (pathPartIdx P ⟨0, by omega⟩) (pathPartIdx P ⟨P.n, Nat.lt_succ_self P.n⟩) :=
    pathCastWalk (pathPartIdx_eq_of_val_eq P (by simp)) rfl
      (pathWalkAux P P.n le_rfl)
  have hparts : w.parts = List.ofFn fun j : Fin (P.n + 1) ↦ pathPartIdx P j := by
    rw [pathCastWalk_parts, pathWalkAux_parts]
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    simp only [List.getElem_ofFn, Nat.sub_self, Nat.zero_add]
  have hedges : w.edgeList = List.ofFn fun j : Fin P.n ↦ P.edges j := by
    rw [pathCastWalk_edgeList, pathWalkAux_edgeList]
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    simp only [List.getElem_ofFn, Nat.sub_self, Nat.zero_add]
  have hpw : w.parts.Pairwise (fun A B ↦ Disjoint A.1 B.1) := by
    rw [hparts, List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_ofFn] at ha hb
    simp only [List.getElem_ofFn]
    exact P.parts_pairwise_disjoint (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
  have hnd_p : w.parts.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    refine hpw.imp fun {A B} hdisj heq ↦ ?_
    subst heq
    obtain ⟨x, hx⟩ := nonempty_of_mem_unifiedIndex A.2
    exact Finset.disjoint_left.mp hdisj hx hx
  have hnd_e : w.edgeList.Nodup := by
    rw [hedges, List.nodup_ofFn]
    exact P.edges_injective
  have hcov : ∀ e, e ∈ w.edgeList ↔ e ∈ H.edges := by
    intro e; rw [hedges, List.mem_ofFn]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ P.edges_mem j, fun he ↦ by
      obtain ⟨j, rfl⟩ := P.edges_cover e he
      exact ⟨j, rfl⟩⟩
  have hlen : 2 ≤ w.length := by
    rw [← w.length_edgeList, hedges, List.length_ofFn]; exact P.two_le_n
  exact ⟨pathPartIdx P ⟨0, by omega⟩, pathPartIdx P ⟨P.n, Nat.lt_succ_self P.n⟩, w,
    hlen, hnd_p, hpw, hnd_e, hcov, P.verts_covered⟩

/-- A hypergraph `H` admits a structured `UnifiedPath H` if and only if `IsUnifiedPath H` holds
(`Part1.tex`, lines 313, 689). -/
theorem nonempty_unifiedPath_iff_isUnifiedPath {H : MultiHypergraph V E} :
    Nonempty (UnifiedPath H) ↔ IsUnifiedPath H := by
  classical
  refine ⟨fun ⟨P⟩ ↦ isUnifiedPath_of_unifiedPath P, fun hH ↦ ?_⟩
  rcases hH with ⟨S, S', w, hlen, _, hpw, hnd, hedges, hverts⟩
  refine ⟨{
    n := w.length
    two_le_n := hlen
    parts := fun i ↦ (w.parts[i.val]'(by rw [ExactWalk.length_parts]; exact i.isLt)).1
    parts_nonempty := fun i ↦
      nonempty_of_mem_unifiedIndex
        (w.parts[i.val]'(by rw [ExactWalk.length_parts]; exact i.isLt)).2
    parts_pairwise_disjoint := fun i j hij ↦ by
      have hi : i.val < w.parts.length := by rw [ExactWalk.length_parts]; exact i.isLt
      have hj : j.val < w.parts.length := by rw [ExactWalk.length_parts]; exact j.isLt
      rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpw i.val j.val hi hj hlt
      · exact (List.pairwise_iff_getElem.mp hpw j.val i.val hj hi hgt).symm
    edges := fun i ↦ w.edgeList[i.val]'(by rw [ExactWalk.length_edgeList]; exact i.isLt)
    edges_injective := fun i j hij ↦ Fin.ext <|
      (hnd.getElem_inj_iff
        (hi := by rw [ExactWalk.length_edgeList]; exact i.isLt)
        (hj := by rw [ExactWalk.length_edgeList]; exact j.isLt)).mp hij
    edges_mem := fun i ↦ (hedges _).mp (List.getElem_mem _)
    edges_cover := fun e he ↦ by
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem ((hedges e).mpr he)
      rw [ExactWalk.length_edgeList] at hk
      exact ⟨⟨k, hk⟩, hkx⟩
    inc_edges := fun i ↦ by
      obtain ⟨A, B, hA, hB, _, hun⟩ := step_disjoint_union_of_exactWalk w i.isLt
      rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hun ⊢
      rw [← hun, hA, hB]; rfl
    verts_covered := hverts }⟩

end UnifiedPathStructure

/-! ### 3. Counting Parameters and Partition-Sum Identities -/

section PathParameters

variable {V E : Type*} {H : MultiHypergraph V E}

/-- Number `t₁` of interior $K_2$ components arising from complementary mixed pairs along the
edges of a unified path `P` (`Part1.tex`, Eq. `(t1)`). -/
noncomputable def pathInteriorK2Count (P : UnifiedPath H) : ℕ :=
  ∑ i : Fin P.n, #(mixedComplPairs (P.parts i.castSucc) (P.parts i.succ))

/-- Definitional expansion of `pathInteriorK2Count`. -/
lemma pathInteriorK2Count_def (P : UnifiedPath H) :
    pathInteriorK2Count P =
      ∑ i : Fin P.n, #(mixedComplPairs (P.parts i.castSucc) (P.parts i.succ)) := by rfl

/-- Total number `t` of $K_2$ components in `assocGraph H` for a unified path `P` (`Part1.tex`,
lines 692--697). -/
noncomputable def pathK2Count (P : UnifiedPath H) : ℕ :=
  pathInteriorK2Count P + (2 ^ #(P.parts 0) - 2) +
    (2 ^ #(P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) - 2)

/-- Definitional expansion of `pathK2Count`. -/
lemma pathK2Count_def (P : UnifiedPath H) :
    pathK2Count P =
      pathInteriorK2Count P + (2 ^ #(P.parts 0) - 2) +
        (2 ^ #(P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) - 2) := by rfl

/-- Four-way piecewise formula for `pathK2Count P` matching `Part1.tex`, lines 692--697. -/
theorem pathK2Count_eq_piecewise (P : UnifiedPath H) :
    pathK2Count P =
      if #(P.parts 0) = 1 ∧ #(P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) = 1 then
        pathInteriorK2Count P
      else if #(P.parts 0) = 1 ∧ 1 < #(P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) then
        pathInteriorK2Count P + 2 ^ #(P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) - 2
      else if #(P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) = 1 ∧ 1 < #(P.parts 0) then
        pathInteriorK2Count P + 2 ^ #(P.parts 0) - 2
      else
        pathInteriorK2Count P + 2 ^ #(P.parts 0) +
          2 ^ #(P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) - 4 := by
  have h0_pos : 1 ≤ #(P.parts 0) := Finset.card_pos.mpr (P.parts_nonempty 0)
  have hn_pos : 1 ≤ #(P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) :=
    Finset.card_pos.mpr (P.parts_nonempty ⟨P.n, Nat.lt_succ_self P.n⟩)
  have hpow0 : 2 ≤ 2 ^ #(P.parts 0) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h0_pos
  have hpown : 2 ≤ 2 ^ #(P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn_pos
  rw [pathK2Count_def]
  split_ifs with h1 h2 h3
  · simp [h1.1, h1.2]
  · simp [h2.1]; omega
  · simp [h3.1]; omega
  · have h0_gt : 1 < #(P.parts 0) := by omega
    have hn_gt : 1 < #(P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) := by omega
    have h4_0 : 4 ≤ 2 ^ #(P.parts 0) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h0_gt
    have h4_n : 4 ≤ 2 ^ #(P.parts ⟨P.n, Nat.lt_succ_self P.n⟩) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn_gt
    omega

/-- Total number `t'` of $P_3$ components in `assocGraph H` for a unified path `P` (sum over
interior parts `S₁, ..., S_{n-1}`). -/
noncomputable def pathP3Count (P : UnifiedPath H) : ℕ :=
  ∑ i : Fin (P.n - 1), #(properNonemptySubsets (P.parts ⟨i.val + 1, by omega⟩))

/-- Definitional expansion of `pathP3Count`. -/
lemma pathP3Count_def (P : UnifiedPath H) :
    pathP3Count P =
      ∑ i : Fin (P.n - 1), #(properNonemptySubsets (P.parts ⟨i.val + 1, by omega⟩)) := by rfl

/-- Additive partition-count conservation identity `n + t + 2 * t' = ∑ e ∈ H.edges, |τ(e)|`. -/
theorem add_two_mul_pathP3Count_eq (P : UnifiedPath H) :
    P.n + pathK2Count P + 2 * pathP3Count P = ∑ e ∈ H.edges, #(twoPartitions (H.inc e)) := by
  classical
  have hn2 := P.two_le_n
  have hstep : ∀ i : Fin P.n,
      1 + #(properNonemptySubsets (P.parts i.castSucc)) +
          #(properNonemptySubsets (P.parts i.succ)) +
          #(mixedComplPairs (P.parts i.castSucc) (P.parts i.succ)) =
        #(twoPartitions (H.inc (P.edges i))) := by
    intro i
    have hne : i.castSucc ≠ i.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
    have h := two_mul_add_one_add_card_mixedComplPairs
      (P.parts_nonempty i.castSucc) (P.parts_nonempty i.succ) (P.parts_pairwise_disjoint hne)
    rw [pathInc P i]
    convert h
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hstep i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hsum
  have hcast :
      ∑ i : Fin P.n, #(properNonemptySubsets (P.parts i.castSucc)) =
        #(properNonemptySubsets (P.parts 0)) + pathP3Count P := by
    have hre : P.n = (P.n - 1) + 1 := by omega
    let e : Fin ((P.n - 1) + 1) ≃ Fin P.n := finCongr hre.symm
    rw [← Equiv.sum_comp e (fun i : Fin P.n ↦ #(properNonemptySubsets (P.parts i.castSucc))),
      Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact congrArg (fun k ↦ #(properNonemptySubsets (P.parts k))) (Fin.ext (by simp [e]))
    · rw [pathP3Count_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact congrArg (fun k ↦ #(properNonemptySubsets (P.parts k))) (Fin.ext (by simp [e]))
  have hsucc :
      ∑ i : Fin P.n, #(properNonemptySubsets (P.parts i.succ)) =
        pathP3Count P + #(properNonemptySubsets (P.parts ⟨P.n, Nat.lt_succ_self P.n⟩)) := by
    have hre : P.n = (P.n - 1) + 1 := by omega
    let e : Fin ((P.n - 1) + 1) ≃ Fin P.n := finCongr hre.symm
    rw [← Equiv.sum_comp e (fun i : Fin P.n ↦ #(properNonemptySubsets (P.parts i.succ))),
      Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [pathP3Count_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact congrArg (fun k ↦ #(properNonemptySubsets (P.parts k))) (Fin.ext (by simp [e]))
    · exact congrArg (fun k ↦ #(properNonemptySubsets (P.parts k)))
        (Fin.ext (by simp [e]; omega))
  have hedge : ∑ i : Fin P.n, #(twoPartitions (H.inc (P.edges i))) =
      ∑ e ∈ H.edges, #(twoPartitions (H.inc e)) :=
    Finset.sum_bij (fun i _ ↦ P.edges i) (fun i _ ↦ P.edges_mem i)
      (fun _ _ _ _ h ↦ P.edges_injective h)
      (fun e he ↦ let ⟨i, hi⟩ := P.edges_cover e he; ⟨i, Finset.mem_univ i, hi⟩)
      (fun _ _ ↦ rfl)
  rw [hcast, hsucc, hedge, ← pathInteriorK2Count_def] at hsum
  rw [pathK2Count_def, card_properNonemptySubsets (P.parts_nonempty 0),
    card_properNonemptySubsets (P.parts_nonempty ⟨P.n, Nat.lt_succ_self P.n⟩)] at *
  omega

/-- Unconditional identity `2 * t' = (∑ e ∈ H.edges, #(twoPartitions (H.inc e))) - n - t`
(`Part1.tex`, Theorem 7.2(iii)). -/
theorem two_mul_pathP3Count_eq (P : UnifiedPath H) :
    2 * pathP3Count P =
      (∑ e ∈ H.edges, #(twoPartitions (H.inc e))) - P.n - pathK2Count P := by
  have h := add_two_mul_pathP3Count_eq P
  omega

end PathParameters

end Papers.arxiv_2411_07214
