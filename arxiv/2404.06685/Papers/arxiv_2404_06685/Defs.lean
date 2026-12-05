module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Fan, Xiaofeng Gu, Huiqiu Lin,
   "Spectral expansion properties of pseudorandom bipartite graphs", arXiv:2404.06685 (v1),
   https://arxiv.org/abs/2404.06685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarLaman
public import PaperLib.Combinatorics.SpectralGraph.BiregularMixing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Foundational Cut and Counting Helpers for `arXiv:2404.06685v1`

This module collects reusable algebraic, ceiling-arithmetic, and bipartite cut decomposition
lemmas used across the formalization of Fan--Gu--Lin (`arXiv:2404.06685v1`,
*Spectral expansion properties of pseudorandom bipartite graphs*).

## Main declarations

- **Ceiling and quadratic bounds**:
  `Papers.arxiv_2404_06685.nat_ceil_div_two_le_iff`,
  `Papers.arxiv_2404_06685.lt_nat_ceil_div_two_iff`,
  `Papers.arxiv_2404_06685.nat_ceil_div_two_pos`,
  `Papers.arxiv_2404_06685.ceil_add_one_div_two_le_iff`,
  `Papers.arxiv_2404_06685.ceil_sub_one_div_two_le_half`,
  `Papers.arxiv_2404_06685.ceil_sub_two_le_ceil_sub_one`,
  `Papers.arxiv_2404_06685.ceil_sub_two_div_two_le_sub_one_half`,
  `Papers.arxiv_2404_06685.mul_sub_le_mul_sub_of_le`.
- **Bipartite edge-count bounds & cut identities**:
  `Papers.arxiv_2404_06685.bipartiteEdgeCount_le_card_mul`,
  `Papers.arxiv_2404_06685.bipartiteEdgeCount_le_left_mul`,
  `Papers.arxiv_2404_06685.bipartiteEdgeCount_le_right_mul`,
  `Papers.arxiv_2404_06685.card_edgeBoundaryFinset_eq_bipartiteEdgeCount`,
  `Papers.arxiv_2404_06685.card_edgeBoundaryFinset_add_two_mul_bipartiteEdgeCount`,
  `Papers.arxiv_2404_06685.card_edgeFinsetOn_eq_bipartiteEdgeCount`.
- **Biregular cut lower bounds via bipartite expander mixing**:
  `Papers.arxiv_2404_06685.biregular_cut_ge_eml`,
  `Papers.arxiv_2404_06685.biregular_cut_ge_min`,
  `Papers.arxiv_2404_06685.biregular_cut_ge_ratio`.

## Source correspondence

Supports the proofs in Section 3 (`\label{sect:main}` proofs) of
`main.tex` (lines 207--602).

## Formalization Notes

None in this foundational module (see `README.md#formalization-notes` for Lemma 3.1).
-/

public section

namespace Papers.arxiv_2404_06685

open SimpleGraph Finset

section CeilingAndQuadratic

/-- Integer characterization of `Nat.ceil ((m : ℝ) / 2) ≤ s` for `m : ℤ` and `s : ℕ`. -/
theorem nat_ceil_div_two_le_iff {m : ℤ} {s : ℕ} :
    Nat.ceil ((m : ℝ) / 2) ≤ s ↔ m ≤ 2 * (s : ℤ) := by
  rw [Nat.ceil_le]
  constructor
  · intro h
    have hR : (m : ℝ) ≤ 2 * ((s : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  · intro h
    have hR : (m : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast h
    linarith

/-- Strict lower bound characterization `s < Nat.ceil ((m : ℝ) / 2) ↔ 2 * (s : ℤ) < m`. -/
theorem lt_nat_ceil_div_two_iff {m : ℤ} {s : ℕ} :
    s < Nat.ceil ((m : ℝ) / 2) ↔ 2 * (s : ℤ) < m := by
  rw [← not_le, nat_ceil_div_two_le_iff, not_le]

/-- Positivity of `Nat.ceil ((m : ℝ) / 2)` when `0 < m`. -/
theorem nat_ceil_div_two_pos {m : ℤ} (hm : 0 < m) : 0 < Nat.ceil ((m : ℝ) / 2) := by
  rw [lt_nat_ceil_div_two_iff]
  omega

/-- Specialization of `nat_ceil_div_two_le_iff` to `Nat.ceil (((b : ℝ) + 1) / 2) ≤ s`. -/
theorem ceil_add_one_div_two_le_iff {b s : ℕ} :
    Nat.ceil (((b : ℝ) + 1) / 2) ≤ s ↔ b + 1 ≤ 2 * s := by
  have hm : ((b : ℝ) + 1) / 2 = (((b : ℤ) + 1 : ℤ) : ℝ) / 2 := by push_cast; ring
  rw [hm, nat_ceil_div_two_le_iff]
  omega

/-- For any `a : ℕ`, `2 * Nat.ceil (((a : ℝ) - 1) / 2) ≤ a`. -/
theorem ceil_sub_one_div_two_le_half {a : ℕ} :
    2 * Nat.ceil (((a : ℝ) - 1) / 2) ≤ a := by
  by_cases ha : a = 0
  · subst ha
    have h0 : Nat.ceil ((((0 : ℕ) : ℝ) - 1) / 2) = 0 := Nat.ceil_eq_zero.mpr (by norm_num)
    rw [h0]
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
    have hle : Nat.ceil (((a : ℝ) - 1) / 2) ≤ a / 2 := by
      have hm : ((a : ℝ) - 1) / 2 = (((a : ℤ) - 1 : ℤ) : ℝ) / 2 := by push_cast; ring
      rw [hm, nat_ceil_div_two_le_iff]
      omega
    omega

/-- Monotonicity of half-ceiling between `(a - 2) / 2` and `(a - 1) / 2`. -/
theorem ceil_sub_two_le_ceil_sub_one {a : ℕ} :
    Nat.ceil (((a : ℝ) - 2) / 2) ≤ Nat.ceil (((a : ℝ) - 1) / 2) :=
  Nat.ceil_mono (by linarith)

/-- For `2 ≤ a`, `2 * Nat.ceil (((a : ℝ) - 2) / 2) ≤ a - 1`. -/
theorem ceil_sub_two_div_two_le_sub_one_half {a : ℕ} (ha : 2 ≤ a) :
    2 * Nat.ceil (((a : ℝ) - 2) / 2) ≤ a - 1 := by
  have hle : Nat.ceil (((a : ℝ) - 2) / 2) ≤ (a - 1) / 2 := by
    have hm : ((a : ℝ) - 2) / 2 = (((a : ℤ) - 2 : ℤ) : ℝ) / 2 := by push_cast; ring
    rw [hm, nat_ceil_div_two_le_iff]
    omega
  omega

/-- Concave quadratic minimization on an interval `[m, x - m]`: if `m ≤ s` and `s + m ≤ x`, then
`m * (x - m) ≤ s * (x - s)`. -/
theorem mul_sub_le_mul_sub_of_le {m s x : ℕ} (hm : m ≤ s) (hxm : s + m ≤ x) :
    m * (x - m) ≤ s * (x - s) := by
  zify [hm, (show m ≤ x by omega), (show s ≤ x by omega)]
  nlinarith

end CeilingAndQuadratic

section BipartiteEdgeCountBasic

variable {V : Type*}

private lemma bipartiteEdgeCount_union_left [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S₁ S₂ T : Finset V} (hdisj : Disjoint S₁ S₂) :
    G.bipartiteEdgeCount (S₁ ∪ S₂) T = G.bipartiteEdgeCount S₁ T + G.bipartiteEdgeCount S₂ T := by
  simp only [bipartiteEdgeCount_eq_sum_left, Finset.sum_union hdisj]

private lemma bipartiteEdgeCount_union_right [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T₁ T₂ : Finset V} (hdisj : Disjoint T₁ T₂) :
    G.bipartiteEdgeCount S (T₁ ∪ T₂) = G.bipartiteEdgeCount S T₁ + G.bipartiteEdgeCount S T₂ := by
  rw [G.bipartiteEdgeCount_comm, bipartiteEdgeCount_union_left hdisj,
    G.bipartiteEdgeCount_comm T₁ S, G.bipartiteEdgeCount_comm T₂ S]

/-- Trivial rectangular upper bound `G.bipartiteEdgeCount S T ≤ S.card * T.card`. -/
theorem bipartiteEdgeCount_le_card_mul (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    G.bipartiteEdgeCount S T ≤ S.card * T.card := by
  rw [bipartiteEdgeCount_def, ← Finset.card_product S T]
  exact Finset.card_filter_le (S ×ˢ T) _

private lemma bipartiteEdgeCount_indep_left {G : SimpleGraph V} [DecidableRel G.Adj]
    {X S₁ S₂ : Finset V} (hind : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (h1 : S₁ ⊆ X) (h2 : S₂ ⊆ X) :
    G.bipartiteEdgeCount S₁ S₂ = 0 := by
  rw [bipartiteEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  rw [Finset.mem_product] at hp
  exact hind p.1 (h1 hp.1) p.2 (h2 hp.2)

private lemma card_sdiff_inter_eq [DecidableEq V] {U A : Finset V} :
    (U \ (A ∩ U)).card = U.card - (A ∩ U).card := by
  rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]

end BipartiteEdgeCountBasic

section BipartiteCutDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Left-degree upper bound on `bipartiteEdgeCount` in an `(a, b)`-biregular graph: for `S ⊆ X`
and `T ⊆ Y`, `G.bipartiteEdgeCount S T ≤ a * S.card`. -/
theorem bipartiteEdgeCount_le_left_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y S T : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b)
    (hS : S ⊆ X) (hT : T ⊆ Y) :
    G.bipartiteEdgeCount S T ≤ a * S.card := by
  have hunion : T ∪ (Y \ T) = Y := Finset.union_sdiff_of_subset hT
  have hdisj : Disjoint T (Y \ T) := Finset.disjoint_sdiff
  have hsplit := bipartiteEdgeCount_union_right (G := G) (S := S) hdisj
  rw [hunion, h.bipartiteEdgeCount_subset_right hS] at hsplit
  omega

/-- Right-degree upper bound on `bipartiteEdgeCount` in an `(a, b)`-biregular graph: for `S ⊆ X`
and `T ⊆ Y`, `G.bipartiteEdgeCount S T ≤ b * T.card`. -/
theorem bipartiteEdgeCount_le_right_mul {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y S T : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b)
    (hS : S ⊆ X) (hT : T ⊆ Y) :
    G.bipartiteEdgeCount S T ≤ b * T.card := by
  rw [bipartiteEdgeCount_comm]
  exact bipartiteEdgeCount_le_left_mul h.symm hT hS

/-- Exact bipartite cut decomposition: for any `(a, b)`-biregular graph with bipartition `(X, Y)`
and any vertex subset `A`, `(G.edgeBoundaryFinset A).card =`
`G.bipartiteEdgeCount (A ∩ X) (Y \ (A ∩ Y)) + G.bipartiteEdgeCount (X \ (A ∩ X)) (A ∩ Y)`. -/
theorem card_edgeBoundaryFinset_eq_bipartiteEdgeCount {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) (A : Finset V) :
    (G.edgeBoundaryFinset A).card =
      G.bipartiteEdgeCount (A ∩ X) (Y \ (A ∩ Y)) +
        G.bipartiteEdgeCount (X \ (A ∩ X)) (A ∩ Y) := by
  let S := A ∩ X
  let T := A ∩ Y
  let S' := X \ S
  let T' := Y \ T
  have hA_eq : A = S ∪ T := by
    ext v
    simp only [S, T, Finset.mem_union, Finset.mem_inter]
    have hv : v ∈ X ∪ Y := h.union_eq_univ ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv with hvX | hvY <;> tauto
  have hAc_eq : Aᶜ = S' ∪ T' := by
    ext v
    simp only [S', T', S, T, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_inter]
    have hv : v ∈ X ∪ Y := h.union_eq_univ ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv with hvX | hvY
    · have hvY : v ∉ Y := Finset.disjoint_left.mp h.disjoint hvX
      tauto
    · have hvX : v ∉ X := Finset.disjoint_right.mp h.disjoint hvY
      tauto
  have hdisjA : Disjoint S T := h.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
  have hdisjAc : Disjoint S' T' := h.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
  have hS : S ⊆ X := Finset.inter_subset_right
  have hS' : S' ⊆ X := Finset.sdiff_subset
  have hT : T ⊆ Y := Finset.inter_subset_right
  have hT' : T' ⊆ Y := Finset.sdiff_subset
  have hSS : G.bipartiteEdgeCount S S' = 0 := bipartiteEdgeCount_indep_left h.indep_left hS hS'
  have hTT : G.bipartiteEdgeCount T T' = 0 := bipartiteEdgeCount_indep_left h.indep_right hT hT'
  have h_sum_Ac : (G.edgeBoundaryFinset A).card = G.bipartiteEdgeCount A Aᶜ := by
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, bipartiteEdgeCount_eq_sum_left]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1
    ext v
    simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter, Finset.mem_compl]
    exact and_comm
  rw [h_sum_Ac, hAc_eq]
  conv_lhs => rw [hA_eq]
  rw [bipartiteEdgeCount_union_left hdisjA,
    bipartiteEdgeCount_union_right hdisjAc, bipartiteEdgeCount_union_right hdisjAc,
    hSS, hTT, zero_add, add_zero, G.bipartiteEdgeCount_comm T S']

/-- Degree-counting cut identity in an `(a, b)`-biregular graph:
`(G.edgeBoundaryFinset A).card + 2 * G.bipartiteEdgeCount (A ∩ X) (A ∩ Y) =`
`a * (A ∩ X).card + b * (A ∩ Y).card`. -/
theorem card_edgeBoundaryFinset_add_two_mul_bipartiteEdgeCount {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b)
    (A : Finset V) :
    (G.edgeBoundaryFinset A).card + 2 * G.bipartiteEdgeCount (A ∩ X) (A ∩ Y) =
      a * (A ∩ X).card + b * (A ∩ Y).card := by
  let S := A ∩ X
  let T := A ∩ Y
  have hS : S ⊆ X := Finset.inter_subset_right
  have hT : T ⊆ Y := Finset.inter_subset_right
  have hSY : G.bipartiteEdgeCount S T + G.bipartiteEdgeCount S (Y \ T) = a * S.card := by
    have hun : T ∪ (Y \ T) = Y := Finset.union_sdiff_of_subset hT
    rw [← bipartiteEdgeCount_union_right (G := G) (S := S) Finset.disjoint_sdiff, hun,
      h.bipartiteEdgeCount_subset_right hS]
  have hXT : G.bipartiteEdgeCount S T + G.bipartiteEdgeCount (X \ S) T = b * T.card := by
    have hun : S ∪ (X \ S) = X := Finset.union_sdiff_of_subset hS
    rw [← bipartiteEdgeCount_union_left (G := G) (T := T) Finset.disjoint_sdiff, hun,
      h.bipartiteEdgeCount_left_subset hT]
  rw [card_edgeBoundaryFinset_eq_bipartiteEdgeCount h A]
  change G.bipartiteEdgeCount S (Y \ T) + G.bipartiteEdgeCount (X \ S) T +
      2 * G.bipartiteEdgeCount S T = a * S.card + b * T.card
  omega

/-- Induced edge-count identity inside an `(a, b)`-biregular graph: for any `C : Finset V`,
`(G.edgeFinsetOn C).card = G.bipartiteEdgeCount (C ∩ X) (C ∩ Y)`. -/
theorem card_edgeFinsetOn_eq_bipartiteEdgeCount {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b) (C : Finset V) :
    (G.edgeFinsetOn C).card = G.bipartiteEdgeCount (C ∩ X) (C ∩ Y) := by
  rw [bipartiteEdgeCount_def]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun e he ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hp
    exact edgeFinsetOn_mk_mem.mpr ⟨hp.2, hp.1.1.1, hp.1.2.1⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Finset.disjoint_left.mp h.disjoint hp₁.1.1.2 (h1 ▸ hp₂.1.2.2))
  · induction e using Sym2.ind with
    | _ u v =>
      rw [edgeFinsetOn_mk_mem] at he
      rcases h.isBipartiteWith.mem_of_adj he.1 with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      · refine ⟨(u, v), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
        exact ⟨⟨⟨he.2.1, huX⟩, ⟨he.2.2, hvY⟩⟩, he.1⟩
      · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
        exact ⟨⟨⟨he.2.2, hvX⟩, ⟨he.2.1, huY⟩⟩, he.1.symm⟩

end BipartiteCutDecomposition

section BiregularCutLowerBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sqrt_prod_cut_eq {s x t y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs0 : 0 ≤ s) (hsx : s ≤ x) (ht0 : 0 ≤ t) (hty : t ≤ y) :
    Real.sqrt (s * (y - t) * (1 - s / x) * (1 - (y - t) / y)) =
      Real.sqrt (s * (x - s) * t * (y - t)) / Real.sqrt (x * y) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := hy.ne'
  have h1 : s * (y - t) * (1 - s / x) * (1 - (y - t) / y) =
      (s * (x - s) * t * (y - t)) / (x * y) := by
    field_simp
    ring
  rw [h1, Real.sqrt_div (mul_nonneg (mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hsx)) ht0)
    (sub_nonneg.mpr hty))]

private lemma am_gm_cut_real {s x t y : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ x - s)
    (ht : 0 ≤ t) (ht' : 0 ≤ y - t) :
    2 * Real.sqrt (s * (x - s) * t * (y - t)) ≤ s * (y - t) + (x - s) * t := by
  have hprod : s * (x - s) * t * (y - t) = (s * (y - t)) * ((x - s) * t) := by ring
  rw [hprod]
  have hsum_nn : 0 ≤ (s * (y - t) + (x - s) * t) / 2 := by
    linarith [mul_nonneg hs ht', mul_nonneg hs' ht]
  have hsq : Real.sqrt ((s * (y - t)) * ((x - s) * t)) ≤ (s * (y - t) + (x - s) * t) / 2 :=
    Real.sqrt_le_iff.mpr ⟨hsum_nn, by nlinarith [sq_nonneg (s * (y - t) - (x - s) * t)]⟩
  linarith

/-- Biregular cut lower bound via the Bipartite Expander Mixing Lemma:
when `A ∩ X`, `X \ (A ∩ X)`, `A ∩ Y`, and `Y \ (A ∩ Y)` are all nonempty (which automatically
forces `4 ≤ Fintype.card V`),
`(G.edgeBoundaryFinset A).card ≥ 2 * (√(ab) - λ₂) / √(|X| |Y|) * √(s(x - s)t(y - t))`. -/
theorem biregular_cut_ge_eml {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {a b : ℕ} (h : G.IsBiregularWith X Y a b)
    (hcard : 1 < Fintype.card V) (A : Finset V)
    (hS_pos : 1 ≤ (A ∩ X).card) (hS'_pos : 1 ≤ (X \ (A ∩ X)).card)
    (hT_pos : 1 ≤ (A ∩ Y).card) (hT'_pos : 1 ≤ (Y \ (A ∩ Y)).card) :
    2 * (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) /
        Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        Real.sqrt (((A ∩ X).card : ℝ) * ((X.card : ℝ) - (A ∩ X).card) *
          ((A ∩ Y).card : ℝ) * ((Y.card : ℝ) - (A ∩ Y).card)) ≤
      (G.edgeBoundaryFinset A).card := by
  let S := A ∩ X
  let T := A ∩ Y
  let S' := X \ S
  let T' := Y \ T
  have hS : S ⊆ X := Finset.inter_subset_right
  have hT : T ⊆ Y := Finset.inter_subset_right
  have hS' : S' ⊆ X := Finset.sdiff_subset
  have hT' : T' ⊆ Y := Finset.sdiff_subset
  have hSx : S.card ≤ X.card := Finset.card_le_card hS
  have hTy : T.card ≤ Y.card := Finset.card_le_card hT
  have hS'_card : (S'.card : ℝ) = (X.card : ℝ) - (S.card : ℝ) := by
    have hs : S'.card = X.card - S.card := card_sdiff_inter_eq
    rw [hs, Nat.cast_sub hSx]
  have hT'_card : (T'.card : ℝ) = (Y.card : ℝ) - (T.card : ℝ) := by
    have ht : T'.card = Y.card - T.card := card_sdiff_inter_eq
    rw [ht, Nat.cast_sub hTy]
  have hX2 : 2 ≤ X.card := by
    have hsumX : S.card + S'.card = X.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS]
    dsimp only [S, S'] at hS_pos hS'_pos hsumX
    omega
  have hY2 : 2 ≤ Y.card := by
    have hsumY : T.card + T'.card = Y.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hT]
    dsimp only [T, T'] at hT_pos hT'_pos hsumY
    omega
  have hV4 : 4 ≤ Fintype.card V := by
    have hV : X.card + Y.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint h.disjoint, h.union_eq_univ, Finset.card_univ]
    omega
  have hV3 : 3 ≤ Fintype.card V := by omega
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by positivity
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by positivity
  have hmix1 := abs_le.mp (h.bipartite_expander_mixing hV3 hS hT')
  have hmix2 := abs_le.mp (h.bipartite_expander_mixing hV3 hS' hT)
  have h1 : Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        (S.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ)) -
      G.adjEigenvalues ⟨1, hcard⟩ / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        Real.sqrt (((S.card : ℝ) * ((X.card : ℝ) - (S.card : ℝ)) *
          (T.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ)))) ≤
      (G.bipartiteEdgeCount S T' : ℝ) := by
    have hlow := neg_le_sub_iff_le_add'.mp hmix1.1
    rw [hT'_card] at hlow
    have hsq := sqrt_prod_cut_eq hXpos hYpos (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hSx) (Nat.cast_nonneg _) (Nat.cast_le.mpr hTy)
    linarith [show G.adjEigenvalues ⟨1, by omega⟩ * Real.sqrt ((S.card : ℝ) *
        ((Y.card : ℝ) - (T.card : ℝ)) * (1 - (S.card : ℝ) / (X.card : ℝ)) *
        (1 - ((Y.card : ℝ) - (T.card : ℝ)) / (Y.card : ℝ))) =
      G.adjEigenvalues ⟨1, hcard⟩ / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        Real.sqrt (((S.card : ℝ) * ((X.card : ℝ) - (S.card : ℝ)) *
          (T.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ)))) by rw [hsq]; ring]
  have h2 : Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        ((X.card : ℝ) - (S.card : ℝ)) * (T.card : ℝ) -
      G.adjEigenvalues ⟨1, hcard⟩ / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        Real.sqrt (((S.card : ℝ) * ((X.card : ℝ) - (S.card : ℝ)) *
          (T.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ)))) ≤
      (G.bipartiteEdgeCount S' T : ℝ) := by
    have hlow := neg_le_sub_iff_le_add'.mp hmix2.1
    rw [hS'_card] at hlow
    have hsq2 :
        Real.sqrt (((X.card : ℝ) - (S.card : ℝ)) * (T.card : ℝ) *
          (1 - ((X.card : ℝ) - (S.card : ℝ)) / (X.card : ℝ)) *
          (1 - (T.card : ℝ) / (Y.card : ℝ))) =
        Real.sqrt (((S.card : ℝ) * ((X.card : ℝ) - (S.card : ℝ)) *
          (T.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ)))) /
          Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) := by
      have hx0 : (X.card : ℝ) ≠ 0 := hXpos.ne'
      have hy0 : (Y.card : ℝ) ≠ 0 := hYpos.ne'
      have hid : ((X.card : ℝ) - (S.card : ℝ)) * (T.card : ℝ) *
          (1 - ((X.card : ℝ) - (S.card : ℝ)) / (X.card : ℝ)) *
          (1 - (T.card : ℝ) / (Y.card : ℝ)) =
          ((S.card : ℝ) * ((X.card : ℝ) - (S.card : ℝ)) *
            (T.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ))) / ((X.card : ℝ) * (Y.card : ℝ)) := by
        field_simp
        ring
      have hnn : 0 ≤ (S.card : ℝ) * ((X.card : ℝ) - (S.card : ℝ)) *
          (T.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (sub_nonneg.mpr (Nat.cast_le.mpr hSx))) (Nat.cast_nonneg _))
          (sub_nonneg.mpr (Nat.cast_le.mpr hTy))
      rw [hid, Real.sqrt_div hnn]
    linarith [show G.adjEigenvalues ⟨1, by omega⟩ *
        Real.sqrt (((X.card : ℝ) - (S.card : ℝ)) * (T.card : ℝ) *
          (1 - ((X.card : ℝ) - (S.card : ℝ)) / (X.card : ℝ)) *
          (1 - (T.card : ℝ) / (Y.card : ℝ))) =
      G.adjEigenvalues ⟨1, hcard⟩ / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        Real.sqrt (((S.card : ℝ) * ((X.card : ℝ) - (S.card : ℝ)) *
          (T.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ)))) by rw [hsq2]; ring]
  have ham : 2 * Real.sqrt (((S.card : ℝ) * ((X.card : ℝ) - (S.card : ℝ)) *
        (T.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ)))) ≤
      (S.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ)) +
        ((X.card : ℝ) - (S.card : ℝ)) * (T.card : ℝ) :=
    am_gm_cut_real (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hSx))
      (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hTy))
  have hcoef_nn : 0 ≤ Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsum : (G.edgeBoundaryFinset A).card =
      G.bipartiteEdgeCount S T' + G.bipartiteEdgeCount S' T :=
    card_edgeBoundaryFinset_eq_bipartiteEdgeCount h A
  have hsumR : ((G.edgeBoundaryFinset A).card : ℝ) =
      (G.bipartiteEdgeCount S T' : ℝ) + (G.bipartiteEdgeCount S' T : ℝ) := by
    exact_mod_cast hsum
  have hmul_am := mul_le_mul_of_nonneg_left ham hcoef_nn
  linarith [show 2 * (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) /
        Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        Real.sqrt (((S.card : ℝ) * ((X.card : ℝ) - (S.card : ℝ)) *
          (T.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ)))) =
      Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        (2 * Real.sqrt (((S.card : ℝ) * ((X.card : ℝ) - (S.card : ℝ)) *
          (T.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ))))) -
      2 * (G.adjEigenvalues ⟨1, hcard⟩ / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        Real.sqrt (((S.card : ℝ) * ((X.card : ℝ) - (S.card : ℝ)) *
          (T.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ))))) by ring,
    show Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        ((S.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ)) +
          ((X.card : ℝ) - (S.card : ℝ)) * (T.card : ℝ)) =
      Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        (S.card : ℝ) * ((Y.card : ℝ) - (T.card : ℝ)) +
      Real.sqrt ((a : ℝ) * (b : ℝ)) / Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        ((X.card : ℝ) - (S.card : ℝ)) * (T.card : ℝ) by ring]

/-- Minimized biregular cut lower bound: when `m₁ ≤ |A ∩ X|`, `m₁ ≤ |X \ (A ∩ X)|`,
`m₂ ≤ |A ∩ Y|`, `m₂ ≤ |Y \ (A ∩ Y)|` with `1 ≤ m₁, m₂` and `λ₂ ≤ √(ab)`,
`(G.edgeBoundaryFinset A).card ≥ 2 * (√(ab) - λ₂) / √(|X| |Y|) * √(m₁(|X| - m₁)m₂(|Y| - m₂))`.
-/
theorem biregular_cut_ge_min {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {a b m₁ m₂ : ℕ} (h : G.IsBiregularWith X Y a b)
    (hcard : 1 < Fintype.card V) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hgap : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)))
    (A : Finset V) (h1 : m₁ ≤ (A ∩ X).card) (h2 : m₁ ≤ (X \ (A ∩ X)).card)
    (h3 : m₂ ≤ (A ∩ Y).card) (h4 : m₂ ≤ (Y \ (A ∩ Y)).card) :
    2 * (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) /
        Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        Real.sqrt ((m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) *
          (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ))) ≤
      (G.edgeBoundaryFinset A).card := by
  have hS : (A ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
  have hT : (A ∩ Y).card ≤ Y.card := Finset.card_le_card Finset.inter_subset_right
  have hS'_eq : (X \ (A ∩ X)).card = X.card - (A ∩ X).card := card_sdiff_inter_eq
  have hT'_eq : (Y \ (A ∩ Y)).card = Y.card - (A ∩ Y).card := card_sdiff_inter_eq
  have hm₁x : m₁ ≤ X.card := by omega
  have hm₂y : m₂ ≤ Y.card := by omega
  have hXquad : m₁ * (X.card - m₁) ≤ (A ∩ X).card * (X.card - (A ∩ X).card) :=
    mul_sub_le_mul_sub_of_le h1 (by omega)
  have hYquad : m₂ * (Y.card - m₂) ≤ (A ∩ Y).card * (Y.card - (A ∩ Y).card) :=
    mul_sub_le_mul_sub_of_le h3 (by omega)
  have hprod : (m₁ * (X.card - m₁)) * (m₂ * (Y.card - m₂)) ≤
      ((A ∩ X).card * (X.card - (A ∩ X).card)) * ((A ∩ Y).card * (Y.card - (A ∩ Y).card)) :=
    Nat.mul_le_mul hXquad hYquad
  have hprodR : (m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) * (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ)) ≤
      ((A ∩ X).card : ℝ) * ((X.card : ℝ) - (A ∩ X).card) *
        ((A ∩ Y).card : ℝ) * ((Y.card : ℝ) - (A ∩ Y).card) := by
    have hcast : ((m₁ * (X.card - m₁)) * (m₂ * (Y.card - m₂)) : ℝ) ≤
        (((A ∩ X).card * (X.card - (A ∩ X).card)) *
          ((A ∩ Y).card * (Y.card - (A ∩ Y).card)) : ℝ) := by exact_mod_cast hprod
    linarith
  have hsqrt : Real.sqrt ((m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) *
        (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ))) ≤
      Real.sqrt (((A ∩ X).card : ℝ) * ((X.card : ℝ) - (A ∩ X).card) *
        ((A ∩ Y).card : ℝ) * ((Y.card : ℝ) - (A ∩ Y).card)) :=
    Real.sqrt_le_sqrt hprodR
  have hbase := biregular_cut_ge_eml h hcard A (by omega) (by omega) (by omega) (by omega)
  have hcoef : 0 ≤ 2 * (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) /
      Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) := by
    exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hgap)) (Real.sqrt_nonneg _)
  exact (mul_le_mul_of_nonneg_left hsqrt hcoef).trans hbase

/-- Ratio simplification of `biregular_cut_ge_min`: if `p * m₁ ≤ X.card` and `p * m₂ ≤ Y.card`
with `1 ≤ p`, then
`2 * ((p - 1) / p) * (√(ab) - λ₂) * √(m₁ * m₂) ≤ (G.edgeBoundaryFinset A).card`. -/
theorem biregular_cut_ge_ratio {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} {a b m₁ m₂ p : ℕ} (h : G.IsBiregularWith X Y a b)
    (hcard : 1 < Fintype.card V) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hp : 1 ≤ p)
    (hpx : p * m₁ ≤ X.card) (hpy : p * m₂ ≤ Y.card)
    (hgap : G.adjEigenvalues ⟨1, hcard⟩ ≤ Real.sqrt ((a : ℝ) * (b : ℝ)))
    (A : Finset V) (h1 : m₁ ≤ (A ∩ X).card) (h2 : m₁ ≤ (X \ (A ∩ X)).card)
    (h3 : m₂ ≤ (A ∩ Y).card) (h4 : m₂ ≤ (Y \ (A ∩ Y)).card) :
    2 * (((p : ℝ) - 1) / (p : ℝ)) *
        (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) *
        Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) ≤
      (G.edgeBoundaryFinset A).card := by
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by
    have : 1 ≤ X.card := le_trans hm₁ (le_trans (Nat.le_mul_of_pos_left m₁ hp) hpx)
    exact Nat.cast_pos.mpr this
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := by
    have : 1 ≤ Y.card := le_trans hm₂ (le_trans (Nat.le_mul_of_pos_left m₂ hp) hpy)
    exact Nat.cast_pos.mpr this
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hrx : ((p : ℝ) - 1) / (p : ℝ) ≤ 1 - (m₁ : ℝ) / (X.card : ℝ) := by
    have hpxR : (p : ℝ) * (m₁ : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hpx
    rw [sub_div, div_self hppos.ne', sub_le_sub_iff_left]
    exact (div_le_div_iff₀ hXpos hppos).mpr (by nlinarith)
  have hry : ((p : ℝ) - 1) / (p : ℝ) ≤ 1 - (m₂ : ℝ) / (Y.card : ℝ) := by
    have hpyR : (p : ℝ) * (m₂ : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hpy
    rw [sub_div, div_self hppos.ne', sub_le_sub_iff_left]
    exact (div_le_div_iff₀ hYpos hppos).mpr (by nlinarith)
  have hp1 : (0 : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact div_nonneg (sub_nonneg.mpr this) hppos.le
  have hmul : (((p : ℝ) - 1) / (p : ℝ)) ^ 2 ≤
      (1 - (m₁ : ℝ) / (X.card : ℝ)) * (1 - (m₂ : ℝ) / (Y.card : ℝ)) := by
    rw [sq]
    exact mul_le_mul hrx hry hp1 (le_trans hp1 hrx)
  have hprod : (((p : ℝ) - 1) / (p : ℝ)) ^ 2 * ((m₁ : ℝ) * (m₂ : ℝ)) ≤
      (m₁ : ℝ) * (1 - (m₁ : ℝ) / (X.card : ℝ)) * (m₂ : ℝ) * (1 - (m₂ : ℝ) / (Y.card : ℝ)) := by
    have h1 :=
      mul_le_mul_of_nonneg_right hmul (mul_nonneg (Nat.cast_nonneg m₁) (Nat.cast_nonneg m₂))
    linarith [show (m₁ : ℝ) * (1 - (m₁ : ℝ) / (X.card : ℝ)) * (m₂ : ℝ) *
        (1 - (m₂ : ℝ) / (Y.card : ℝ)) =
      ((1 - (m₁ : ℝ) / (X.card : ℝ)) * (1 - (m₂ : ℝ) / (Y.card : ℝ))) * ((m₁ : ℝ) * (m₂ : ℝ)) by
        ring]
  have hsqrt_le : ((p : ℝ) - 1) / (p : ℝ) * Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) ≤
      Real.sqrt ((m₁ : ℝ) * (1 - (m₁ : ℝ) / (X.card : ℝ)) *
        (m₂ : ℝ) * (1 - (m₂ : ℝ) / (Y.card : ℝ))) := by
    have heq : ((p : ℝ) - 1) / (p : ℝ) * Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) =
        Real.sqrt ((((p : ℝ) - 1) / (p : ℝ)) ^ 2 * ((m₁ : ℝ) * (m₂ : ℝ))) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp1]
    rw [heq]
    exact Real.sqrt_le_sqrt hprod
  have hsqrt_div :
      Real.sqrt ((m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) * (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ))) /
        Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) =
      Real.sqrt ((m₁ : ℝ) * (1 - (m₁ : ℝ) / (X.card : ℝ)) *
        (m₂ : ℝ) * (1 - (m₂ : ℝ) / (Y.card : ℝ))) := by
    have hx0 : (X.card : ℝ) ≠ 0 := hXpos.ne'
    have hy0 : (Y.card : ℝ) ≠ 0 := hYpos.ne'
    have hid : (m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) * (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ)) /
        ((X.card : ℝ) * (Y.card : ℝ)) =
        (m₁ : ℝ) * (1 - (m₁ : ℝ) / (X.card : ℝ)) * (m₂ : ℝ) * (1 - (m₂ : ℝ) / (Y.card : ℝ)) := by
      field_simp
    have hnn : 0 ≤ (m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) *
        (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ)) := by
      have hxle : (m₁ : ℝ) ≤ (X.card : ℝ) := by
        exact_mod_cast le_trans (Nat.le_mul_of_pos_left m₁ hp) hpx
      have hyle : (m₂ : ℝ) ≤ (Y.card : ℝ) := by
        exact_mod_cast le_trans (Nat.le_mul_of_pos_left m₂ hp) hpy
      positivity
    rw [← Real.sqrt_div hnn, hid]
  have hmin := biregular_cut_ge_min h hcard hm₁ hm₂ hgap A h1 h2 h3 h4
  have hgap_nn : 0 ≤ 2 * (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) :=
    mul_nonneg zero_le_two (sub_nonneg.mpr hgap)
  have hmul_gap := mul_le_mul_of_nonneg_left hsqrt_le hgap_nn
  have heq1 : 2 * (((p : ℝ) - 1) / (p : ℝ)) *
        (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) *
        Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) =
      2 * (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) *
        (((p : ℝ) - 1) / (p : ℝ) * Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ))) := by ring
  have heq2 : 2 * (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) *
        Real.sqrt ((m₁ : ℝ) * (1 - (m₁ : ℝ) / (X.card : ℝ)) *
          (m₂ : ℝ) * (1 - (m₂ : ℝ) / (Y.card : ℝ))) =
      2 * (Real.sqrt ((a : ℝ) * (b : ℝ)) - G.adjEigenvalues ⟨1, hcard⟩) /
        Real.sqrt ((X.card : ℝ) * (Y.card : ℝ)) *
        Real.sqrt ((m₁ : ℝ) * ((X.card : ℝ) - (m₁ : ℝ)) *
          (m₂ : ℝ) * ((Y.card : ℝ) - (m₂ : ℝ))) := by
    rw [← hsqrt_div]
    ring
  rw [heq1]
  exact hmul_gap.trans (heq2 ▸ hmin)

end BiregularCutLowerBounds

end Papers.arxiv_2404_06685
