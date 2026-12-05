/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   spectral Lovász-Simonovits theorem", arXiv:2408.01709, https://arxiv.org/abs/2408.01709.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01709.Defs
public import Papers.arxiv_2408_01709.ExtremalGraphs
public import Papers.arxiv_2408_01709.TriangleBounds
public import Papers.arxiv_2408_01709.SpectralCounting
public import Papers.arxiv_2408_01709.ExtremalStar
public import Papers.arxiv_2408_01709.ExtremalSplit

import Mathlib.Analysis.Real.Sqrt

/-!
# Spectral Lovász–Simonovits Uniqueness and Main Theorem 2.3 for `arxiv-2408.01709`

Completes Section 5 and establishes Theorem 2.3 (`spectral_lovasz_simonovits_star`) of Li–Feng–Peng:
- Empty-part and odd-order extremal characterizations (`extremal_iso_starTuranGraph_of_empty_part`,
  `extremal_iso_starTuranGraph_odd`);
- Lemma 5.5 (`extremal_even_single_star`) and the even-order extremal characterization
  (`extremal_iso_starTuranGraph_even`);
- Unified extremal characterization (`extremal_iso_starTuranGraph`) and the equivalent spectral
  upper bound (`adjSpectralRadius_le_starTuranGraph_of_triangleCount_le`);
- Theorem 2.3 (`spectral_lovasz_simonovits_star`): if `1 ≤ q ≤ √n / 11` and
  `λ(G) ≥ λ(T_{n,2,q})`, then `t(G) ≥ q * ⌊n / 2⌋`, with equality if and only if `G ≃g T_{n,2,q}`;
- Concrete non-vacuity witnesses for Theorems 2.2 and 2.3.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_01709

open SimpleGraph Finset

/-! ### 1. Private Helpers -/

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sq_bound_of_le_sqrt_div_eleven {n q : ℕ}
    (hqn : (q : ℝ) ≤ Real.sqrt (n : ℝ) / 11) :
    121 * q ^ 2 ≤ n := by
  have h1 : 11 * (q : ℝ) ≤ Real.sqrt (n : ℝ) := by linarith
  have h2 : (11 * (q : ℝ)) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at h2
  have h3 : ((121 * q ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
  exact_mod_cast h3

omit [Fintype V] [DecidableEq V] in
private lemma not_adj_of_induce_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} (h0 : (G.induce (A : Set V)).edgeFinset.card = 0) :
    ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := fun u hu v hv huv ↦ by
  classical
  have hpos : 0 < (G.induce (A : Set V)).edgeFinset.card :=
    Finset.card_pos.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (G.induce (A : Set V)).mem_edgeFinset.mpr huv⟩
  omega

private lemma adjSpectralRadius_pullback_le_max {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} (hmax : IsMaxSpectralWithTriangles G q)
    (H : SimpleGraph (Fin (Fintype.card V))) [DecidableRel H.Adj]
    (htri : H.triangleCount ≤ q * (Fintype.card V / 2)) :
    H.adjSpectralRadius ≤ G.adjSpectralRadius := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let M : SimpleGraph V :=
    { Adj := fun u v ↦ H.Adj (e u) (e v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ H.loopless.irrefl (e u) h⟩ }
  let iso : M ≃g H := ⟨e, Iff.rfl⟩
  rw [← SimpleGraph.Iso.adjSpectralRadius_eq iso]
  exact ((isMaxSpectralWithTriangles_def G q).mp hmax).2 M
    (by rw [SimpleGraph.triangleCount_congr iso]; exact htri)

private lemma adjSpectralRadius_matching_le_star {n q : ℕ} (hq1 : 1 ≤ q)
    (hq : 2 * q ≤ (n + 1) / 2) :
    (matchingTuranGraph n q).adjSpectralRadius ≤ (starTuranGraph n q).adjSpectralRadius := by
  rcases eq_or_lt_of_le hq1 with rfl | hq2
  · exact SimpleGraph.adjSpectralRadius_mono (matchingTuranGraph_one_eq_starTuranGraph n).le
  · exact (adjSpectralRadius_matchingTuranGraph_lt_starTuranGraph hq2 hq).le

private lemma exists_maxSpectralWithTriangles (q : ℕ) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), IsMaxSpectralWithTriangles G q := by
  classical
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter fun H : SimpleGraph V ↦ H.triangleCount ≤ q * (Fintype.card V / 2)
  have hbot : (⊥ : SimpleGraph V) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcongr : @SimpleGraph.triangleCount V ⊥ _ _ (Classical.decRel _) =
        (⊥ : SimpleGraph V).triangleCount := by
      congr 1
    rw [hcongr, SimpleGraph.triangleCount_bot]
    exact Nat.zero_le _
  obtain ⟨G, hGS, hGmax⟩ := Finset.exists_max_image S (fun H ↦ H.adjSpectralRadius) ⟨⊥, hbot⟩
  refine ⟨G, Classical.decRel G.Adj, (isMaxSpectralWithTriangles_def G q).mpr ⟨?_, ?_⟩⟩
  · exact (Finset.mem_filter.mp hGS).2
  · intro G' dG' htri'
    have hmem : G' ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcongr : @SimpleGraph.triangleCount V G' _ _ (Classical.decRel G'.Adj) =
          @SimpleGraph.triangleCount V G' _ _ dG' := by
        congr 1
      rw [hcongr]
      exact htri'
    have hle := hGmax G' hmem
    rwa [SimpleGraph.adjSpectralRadius_congr dG' (Classical.decRel G'.Adj)]

end Helpers

/-! ### 2. Empty-Part, Odd-Order, and Even-Order Extremal Characterizations -/

section ParityCharacterizations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When all `q` internal edges lie in the larger partite set `T` of a complete-between balanced
bipartition `(S, T)`, a spectrally extremal graph `G` is isomorphic to `T_{n,2,q}`. -/
theorem extremal_iso_starTuranGraph_of_empty_part (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hmax : IsMaxSpectralWithTriangles G q)
    {S T : Finset V} (hST : IsBipartition S T)
    (hScard : S.card = Fintype.card V / 2)
    (hTcard : T.card = (Fintype.card V + 1) / 2)
    (hcomp : G.cutEdgeCount S T = S.card * T.card)
    (hS0 : (G.induce (S : Set V)).edgeFinset.card = 0)
    (hTq : (G.induce (T : Set V)).edgeFinset.card = q)
    (htfT : (G.induce (T : Set V)).CliqueFree 3)
    (htri : G.triangleCount = q * (Fintype.card V / 2)) :
    Nonempty (G ≃g starTuranGraph (Fintype.card V) q) := by
  set n : ℕ := Fintype.card V
  have htfS : (G.induce (S : Set V)).CliqueFree 3 := by
    intro s ⟨hcl, hcard⟩; rw [Finset.card_eq_three] at hcard
    obtain ⟨u, v, _, huv, _, _, rfl⟩ := hcard
    exact not_adj_of_induce_zero hS0 u.1 u.2 v.1 v.2 (hcl (by simp) (by simp) huv)
  have hcompTS : G.cutEdgeCount T S = T.card * S.card := by
    rw [G.cutEdgeCount_comm T S, hcomp, mul_comm]
  rcases extremal_part_isStar_or_isC4 G hq1 hqn hmax hST.symm
      (by omega) (by omega) hcompTS (by omega) htfT htfS htri with hstar | hc4
  · exact iso_starTuranGraph_of_isStarOn hST hScard hTcard hcomp hS0 hTq hstar
  · exfalso
    have hq4 : q = 4 := by rw [← hTq, hc4.card_edgeFinset_induce]
    subst hq4
    have hn121 : 121 * 4 ^ 2 ≤ n := sq_bound_of_le_sqrt_div_eleven hqn
    obtain ⟨iso⟩ := iso_c4TuranGraph_of_isC4On hST hScard hTcard hcomp hS0 hc4
    have hsrG : G.adjSpectralRadius = (c4TuranGraph n).adjSpectralRadius :=
      SimpleGraph.Iso.adjSpectralRadius_eq iso
    have hlt := adjSpectralRadius_c4TuranGraph_lt_starTuranGraph_four (by omega : 9 ≤ n)
    have hle := adjSpectralRadius_pullback_le_max hmax (starTuranGraph n 4)
      (triangleCount_starTuranGraph (by omega : 4 + 1 ≤ (n + 1) / 2)).le
    linarith

/-- Odd-order extremal characterization: if `n = |V|` is odd, `1 ≤ q ≤ √n / 11`, and `G` maximizes
the adjacency spectral radius among all simple graphs on `V` with at most `q * ⌊n / 2⌋` triangles,
then `G` is isomorphic to `T_{n,2,q}`. -/
theorem extremal_iso_starTuranGraph_odd (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : Odd (Fintype.card V))
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hmax : IsMaxSpectralWithTriangles G q) :
    Nonempty (G ≃g starTuranGraph (Fintype.card V) q) := by
  have hn121 : 121 * q ^ 2 ≤ Fintype.card V := sq_bound_of_le_sqrt_div_eleven hqn
  have hq_sq : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have hlam := adjSpectralRadius_pullback_le_max hmax (matchingTuranGraph (Fintype.card V) q)
    (triangleCount_matchingTuranGraph (by omega : 2 * q ≤ (Fintype.card V + 1) / 2)).le
  obtain ⟨htri, S, T, hST, hScard, hTcard, hcomp, hind, _, htfT, hoddS⟩ :=
    structure_of_spectral_ge_matching_of_triangleCount_le G hq1 hqn hlam
      ((isMaxSpectralWithTriangles_def G q).mp hmax).1
  have hS0 : (G.induce (S : Set V)).edgeFinset.card = 0 := hoddS hodd
  have hTq : (G.induce (T : Set V)).edgeFinset.card = q := by omega
  exact extremal_iso_starTuranGraph_of_empty_part G hq1 hqn hmax hST hScard hTcard hcomp
    hS0 hTq htfT htri

/-- Lemma 5.5 (even-order single-star structure): if `|V|` is even, `1 ≤ q ≤ √|V| / 11`, `G`
maximizes `λ(G)` among graphs with at most `q * (|V| / 2)` triangles, and `(S, T)` is a balanced
complete-between bipartition with `e(S) + e(T) = q` and triangle-free parts, then exactly one of
`G[S]` and `G[T]` is nonempty and that part is a star with `q` edges. -/
theorem extremal_even_single_star (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hmax : IsMaxSpectralWithTriangles G q)
    {S T : Finset V} (hST : IsBipartition S T)
    (hS : S.card = Fintype.card V / 2) (hT : T.card = Fintype.card V / 2)
    (hcomp : G.cutEdgeCount S T = S.card * T.card)
    (hind : (G.induce (S : Set V)).edgeFinset.card +
      (G.induce (T : Set V)).edgeFinset.card = q)
    (htfS : (G.induce (S : Set V)).CliqueFree 3)
    (htfT : (G.induce (T : Set V)).CliqueFree 3)
    (htri : G.triangleCount = q * (Fintype.card V / 2)) :
    ((G.induce (S : Set V)).edgeFinset.card = 0 ∧
        (G.induce (T : Set V)).edgeFinset.card = q ∧ IsStarOn G T) ∨
      ((G.induce (T : Set V)).edgeFinset.card = 0 ∧
        (G.induce (S : Set V)).edgeFinset.card = q ∧ IsStarOn G S) := by
  set n : ℕ := Fintype.card V
  have hsum : S.card + T.card = n := hST.card_add_card
  have hTcard' : T.card = (n + 1) / 2 := by omega
  have hScard' : S.card = (n + 1) / 2 := by omega
  have hcompTS : G.cutEdgeCount T S = T.card * S.card := by
    rw [G.cutEdgeCount_comm T S, hcomp, mul_comm]
  have hn121 : 121 * q ^ 2 ≤ n := sq_bound_of_le_sqrt_div_eleven hqn
  rcases extremal_even_one_part_empty G hqn ((isMaxSpectralWithTriangles_def G q).mp hmax).2
      hST hS hT hcomp hind with hS0 | hT0
  · left
    have hTq : (G.induce (T : Set V)).edgeFinset.card = q := by omega
    refine ⟨hS0, hTq, ?_⟩
    rcases extremal_part_isStar_or_isC4 G hq1 hqn hmax hST.symm
        (by omega) (by omega) hcompTS (by omega) htfT htfS htri with hstar | hc4
    · exact hstar
    · exfalso
      have hq4 : q = 4 := by rw [← hTq, hc4.card_edgeFinset_induce]
      subst hq4
      obtain ⟨iso⟩ := iso_c4TuranGraph_of_isC4On hST hS hTcard' hcomp hS0 hc4
      have hsrG : G.adjSpectralRadius = (c4TuranGraph n).adjSpectralRadius :=
        SimpleGraph.Iso.adjSpectralRadius_eq iso
      have hlt := adjSpectralRadius_c4TuranGraph_lt_starTuranGraph_four (by omega : 9 ≤ n)
      have hle := adjSpectralRadius_pullback_le_max hmax (starTuranGraph n 4)
        (triangleCount_starTuranGraph (by omega : 4 + 1 ≤ (n + 1) / 2)).le
      linarith
  · right
    have hSq : (G.induce (S : Set V)).edgeFinset.card = q := by omega
    refine ⟨hT0, hSq, ?_⟩
    rcases extremal_part_isStar_or_isC4 G hq1 hqn hmax hST
        (by omega) (by omega) hcomp hind htfS htfT htri with hstar | hc4
    · exact hstar
    · exfalso
      have hq4 : q = 4 := by rw [← hSq, hc4.card_edgeFinset_induce]
      subst hq4
      obtain ⟨iso⟩ := iso_c4TuranGraph_of_isC4On hST.symm hT hScard' hcompTS hT0 hc4
      have hsrG : G.adjSpectralRadius = (c4TuranGraph n).adjSpectralRadius :=
        SimpleGraph.Iso.adjSpectralRadius_eq iso
      have hlt := adjSpectralRadius_c4TuranGraph_lt_starTuranGraph_four (by omega : 9 ≤ n)
      have hle := adjSpectralRadius_pullback_le_max hmax (starTuranGraph n 4)
        (triangleCount_starTuranGraph (by omega : 4 + 1 ≤ (n + 1) / 2)).le
      linarith

/-- Even-order extremal characterization: if `n = |V|` is even, `1 ≤ q ≤ √n / 11`, and `G`
maximizes the adjacency spectral radius among all simple graphs on `V` with at most `q * (n / 2)`
triangles, then `G` is isomorphic to `T_{n,2,q}`. -/
theorem extremal_iso_starTuranGraph_even (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : Even (Fintype.card V))
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hmax : IsMaxSpectralWithTriangles G q) :
    Nonempty (G ≃g starTuranGraph (Fintype.card V) q) := by
  set n : ℕ := Fintype.card V
  have hn121 : 121 * q ^ 2 ≤ n := sq_bound_of_le_sqrt_div_eleven hqn
  have hq_sq : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have hlam := adjSpectralRadius_pullback_le_max hmax (matchingTuranGraph n q)
    (triangleCount_matchingTuranGraph (by omega : 2 * q ≤ (n + 1) / 2)).le
  obtain ⟨htri, S, T, hST, hScard, hTcard, hcomp, hind, htfS, htfT, _⟩ :=
    structure_of_spectral_ge_matching_of_triangleCount_le G hq1 hqn hlam
      ((isMaxSpectralWithTriangles_def G q).mp hmax).1
  obtain ⟨k, hk⟩ := heven
  have hT_half : T.card = n / 2 := by omega
  rcases extremal_even_single_star G hq1 hqn hmax hST hScard hT_half hcomp hind htfS htfT htri with
      ⟨hS0, hTq, hstarT⟩ | ⟨hT0, hSq, hstarS⟩
  · exact iso_starTuranGraph_of_isStarOn hST hScard hTcard hcomp hS0 hTq hstarT
  · have hcompTS : G.cutEdgeCount T S = T.card * S.card := by
      rw [G.cutEdgeCount_comm T S, hcomp, mul_comm]
    exact iso_starTuranGraph_of_isStarOn hST.symm hT_half (by omega) hcompTS hT0 hSq hstarS

/-- Unified extremal characterization (Section 5): if `1 ≤ q ≤ √|V| / 11` and `G` maximizes
`λ(G)` among all simple graphs on `V` with at most `q * ⌊|V| / 2⌋` triangles, then `G` is
isomorphic to `T_{|V|,2,q}`. -/
theorem extremal_iso_starTuranGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hmax : IsMaxSpectralWithTriangles G q) :
    Nonempty (G ≃g starTuranGraph (Fintype.card V) q) := by
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · exact extremal_iso_starTuranGraph_even G heven hq1 hqn hmax
  · exact extremal_iso_starTuranGraph_odd G hodd hq1 hqn hmax

end ParityCharacterizations

/-! ### 3. Theorem 2.3: Spectral Lovász–Simonovits Theorem with Equality -/

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Equivalent extremal formulation of Theorem 2.3: if `1 ≤ q ≤ √|V| / 11` and `G` has at most
`q * ⌊|V| / 2⌋` triangles, then `λ(G) ≤ λ(T_{|V|,2,q})`, with equality if and only if
`G ≃g T_{|V|,2,q}`. -/
theorem adjSpectralRadius_le_starTuranGraph_of_triangleCount_le (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (hq1 : 1 ≤ q)
    (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (htri : G.triangleCount ≤ q * (Fintype.card V / 2)) :
    G.adjSpectralRadius ≤ (starTuranGraph (Fintype.card V) q).adjSpectralRadius ∧
      (G.adjSpectralRadius = (starTuranGraph (Fintype.card V) q).adjSpectralRadius ↔
        Nonempty (G ≃g starTuranGraph (Fintype.card V) q)) := by
  obtain ⟨G₀, dG₀, hmax₀⟩ := exists_maxSpectralWithTriangles (V := V) q
  obtain ⟨iso₀⟩ := extremal_iso_starTuranGraph G₀ hq1 hqn hmax₀
  have hsr₀ : G₀.adjSpectralRadius = (starTuranGraph (Fintype.card V) q).adjSpectralRadius :=
    SimpleGraph.Iso.adjSpectralRadius_eq iso₀
  have hmax₀_le := ((isMaxSpectralWithTriangles_def G₀ q).mp hmax₀).2
  have hle : G.adjSpectralRadius ≤ (starTuranGraph (Fintype.card V) q).adjSpectralRadius := by
    rw [← hsr₀]; exact hmax₀_le G htri
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨iso⟩ ↦ SimpleGraph.Iso.adjSpectralRadius_eq iso⟩⟩
  have hmaxG : IsMaxSpectralWithTriangles G q := by
    refine (isMaxSpectralWithTriangles_def G q).mpr ⟨htri, fun G' _ htri' ↦ ?_⟩
    rw [heq, ← hsr₀]
    exact hmax₀_le G' htri'
  exact extremal_iso_starTuranGraph G hq1 hqn hmaxG

/-- Theorem 2.3 (Spectral Lovász–Simonovits theorem, Li–Feng–Peng): if `1 ≤ q ≤ √|V| / 11` and
`G` is a simple graph on `V` with `λ(G) ≥ λ(T_{|V|,2,q})`, then `G` contains at least
`q * ⌊|V| / 2⌋` triangles, with equality if and only if `G ≃g T_{|V|,2,q}`. -/
theorem spectral_lovasz_simonovits_star (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq1 : 1 ≤ q) (hqn : (q : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) / 11)
    (hlam : (starTuranGraph (Fintype.card V) q).adjSpectralRadius ≤ G.adjSpectralRadius) :
    q * (Fintype.card V / 2) ≤ G.triangleCount ∧
      (G.triangleCount = q * (Fintype.card V / 2) ↔
        Nonempty (G ≃g starTuranGraph (Fintype.card V) q)) := by
  have hn121 : 121 * q ^ 2 ≤ Fintype.card V := sq_bound_of_le_sqrt_div_eleven hqn
  have hq_sq : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have hmatch_le : (matchingTuranGraph (Fintype.card V) q).adjSpectralRadius ≤
      (starTuranGraph (Fintype.card V) q).adjSpectralRadius :=
    adjSpectralRadius_matching_le_star hq1 (by omega)
  have hcnt : q * (Fintype.card V / 2) ≤ G.triangleCount :=
    spectral_lovasz_simonovits_matching G hq1 hqn (hmatch_le.trans hlam)
  refine ⟨hcnt, ⟨fun heq ↦ ?_, fun ⟨iso⟩ ↦ ?_⟩⟩
  · have hbound := adjSpectralRadius_le_starTuranGraph_of_triangleCount_le G hq1 hqn heq.le
    exact hbound.2.mp (le_antisymm hbound.1 hlam)
  · rw [SimpleGraph.triangleCount_congr iso]
    exact triangleCount_starTuranGraph (by omega : q + 1 ≤ (Fintype.card V + 1) / 2)

end MainTheorem

/-! ### 4. Non-Vacuity Witnesses for Theorems 2.2 and 2.3 -/

section NonVacuity

/-- Concrete non-vacuity witness for Theorem 2.2 (`spectral_lovasz_simonovits_matching`) at
`n = 484, q = 2` using `matchingTuranGraph 484 2`. -/
theorem spectral_lovasz_simonovits_matching_nonvacuous :
    1 ≤ (2 : ℕ) ∧
    ((2 : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card (Fin 484) : ℝ) / 11 ∧
    (matchingTuranGraph (Fintype.card (Fin 484)) 2).adjSpectralRadius ≤
      (matchingTuranGraph 484 2).adjSpectralRadius := by
  refine ⟨by omega, ?_, by rw [Fintype.card_fin]⟩
  rw [Fintype.card_fin]
  have hsqrt : Real.sqrt ((484 : ℕ) : ℝ) = 22 := by
    rw [show ((484 : ℕ) : ℝ) = 22 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- Concrete non-vacuity witness for Theorem 2.3 (`spectral_lovasz_simonovits_star`) at
`n = 484, q = 2` using `starTuranGraph 484 2`, which jointly satisfies all hypotheses and attains
the exact equality `t(T_{484,2,2}) = 2 * ⌊484 / 2⌋ = 484`. -/
theorem spectral_lovasz_simonovits_star_nonvacuous :
    1 ≤ (2 : ℕ) ∧
    ((2 : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card (Fin 484) : ℝ) / 11 ∧
    (starTuranGraph (Fintype.card (Fin 484)) 2).adjSpectralRadius ≤
      (starTuranGraph 484 2).adjSpectralRadius ∧
    (starTuranGraph 484 2).triangleCount = 2 * (Fintype.card (Fin 484) / 2) := by
  refine ⟨by omega, ?_, by rw [Fintype.card_fin], ?_⟩
  · rw [Fintype.card_fin]
    have hsqrt : Real.sqrt ((484 : ℕ) : ℝ) = 22 := by
      rw [show ((484 : ℕ) : ℝ) = 22 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  · rw [Fintype.card_fin]
    exact triangleCount_starTuranGraph (by omega)

end NonVacuity

end Papers.arxiv_2408_01709
