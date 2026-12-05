module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour, "A
   counterexample to the coarse Menger conjecture", arXiv:2401.06685,
   https://arxiv.org/abs/2401.06685. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoarseMenger.Basic
public import Papers.arxiv_2401_06685.DisjointPaths
public import Papers.arxiv_2401_06685.ZSubdivision

import Mathlib.Tactic.FinCases

/-!
# The Coarse Menger Counterexample Graphs (`arxiv-2401.06685`, Section 2)

This module constructs the subdivided binary-tree counterexample graphs `SimpleGraph.counterGraphAt`
and `SimpleGraph.counterGraph` of Nguyen, Scott, and Seymour (`arxiv-2401.06685`, Section 2), and
proves both halves of the counterexample theorem (`\label{countereasy}` and
`\label{construction}`):

1. **Construction and maximum degree `3`**:
   defines `SimpleGraph.CounterVertexAt`, `SimpleGraph.counterGraphAt`, `SimpleGraph.counterSAt`,
   `SimpleGraph.counterTAt` for arbitrary binary-tree depth `k` and subdivision length `m`, together
   with the canonical radius-`ℓ` specialization `SimpleGraph.counterDepth ℓ = 2 * ℓ + 3`,
   `SimpleGraph.counterSubdivLen ℓ = 2 * ℓ + 1`, `SimpleGraph.CounterVertex`,
   `SimpleGraph.counterGraph`, `SimpleGraph.counterS`, and `SimpleGraph.counterT`. Every vertex
   has degree at most `3`, and `Sum.inl (rawA1 k hk)` achieves degree `3`.
2. **Failure of `2`-ball separation (`\label{countereasy}`)**:
   proves `SimpleGraph.counterGraphAt_not_hasCoarseSeparatorCardLe` and
   `SimpleGraph.counterGraphAt_exists_path_edist_gt` in full source generality (`2 * ℓ + 3 ≤ k` and
   `2 * ℓ + 1 ≤ m` for `1 ≤ ℓ`): for any `X` with `|X| ≤ 2`, some simple `S`–`T` path lies at
   distance strictly greater than `ℓ` from `X`.
3. **Failure of three distance-`3` separated paths (`\label{construction}`)**:
   combines `SimpleGraph.exists_contractPath_of_isPath`,
   `SimpleGraph.rawCounterGraph_disjoint_paths_or_nonZ_shortWalk`,
   `SimpleGraph.HasNonZShortWalk.exists_nonZ_adj_or_two_step`, and
   `SimpleGraph.zSubdiv_edist_le_two_of_nonZ` to prove
   `SimpleGraph.counterGraphAt_not_hasDistSeparatedPaths_three`, yielding
   `SimpleGraph.counterGraph_not_hasCoarseMengerProp` and
   `SimpleGraph.exists_counterexample_construction` (a finite graph of maximum degree `3`).
4. **Non-vacuity and sharpness witnesses**:
   exhibits `2` `S`–`T` paths at distance at least `3` (`k = 3` sharpness) and a `3`-vertex
   `0`-coarse separator (`m = 2` sharpness) on `SimpleGraph.counterGraph`.

## Main declarations

* `SimpleGraph.CounterVertexAt`, `SimpleGraph.counterGraphAt`, `SimpleGraph.counterGraphAt_def`,
  `SimpleGraph.counterGraphAt_adj_iff`, `SimpleGraph.counterSAt`, `SimpleGraph.counterSAt_def`,
  `SimpleGraph.mem_counterSAt_iff`, `SimpleGraph.counterTAt`, `SimpleGraph.counterTAt_def`,
  `SimpleGraph.mem_counterTAt_iff`.
* `SimpleGraph.counterDepth`, `SimpleGraph.counterDepth_def`, `SimpleGraph.counterSubdivLen`,
  `SimpleGraph.counterSubdivLen_def`, `SimpleGraph.CounterVertex`, `SimpleGraph.counterGraph`,
  `SimpleGraph.counterGraph_def`, `SimpleGraph.counterS`, `SimpleGraph.counterS_def`,
  `SimpleGraph.mem_counterS_iff`, `SimpleGraph.counterT`, `SimpleGraph.counterT_def`,
  `SimpleGraph.mem_counterT_iff`, `SimpleGraph.inl_rawRoot_mem_counterS`,
  `SimpleGraph.inl_rawRoot_mem_counterT`, `SimpleGraph.counterS_encard_le_three`.
* `SimpleGraph.counterGraphAt_maxDegree_le_three`, `SimpleGraph.counterGraphAt_deg_a1`,
  `SimpleGraph.counterGraph_maxDegree_le_three`, `SimpleGraph.counterGraph_exists_deg_three`.
* `SimpleGraph.counterGraphAt_not_hasCoarseSeparatorCardLe`,
  `SimpleGraph.counterGraphAt_exists_path_edist_gt`,
  `SimpleGraph.counterGraph_not_hasCoarseSeparatorCardLe`.
* `SimpleGraph.counterGraphAt_not_hasDistSeparatedPaths_three`,
  `SimpleGraph.counterGraph_not_hasDistSeparatedPaths_three`,
  `SimpleGraph.counterGraph_not_hasCoarseMengerProp`,
  `SimpleGraph.exists_counterexample_construction`.
* `SimpleGraph.counterGraph_witness_two_paths`,
  `SimpleGraph.counterGraph_witness_three_separator`.

## Source correspondence

Corresponds to Section 1 Theorem `\label{construction}` (lines 124–131) and Section 2 Theorem
`\label{countereasy}` and its deduction from `\label{counterbetter}` (lines 298–316 and
508–510) of `main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06685

open SimpleGraph

/-! ### 1. Subdivided Counterexample Graph, Terminal Sets, and Degree Bounds -/

section CounterexampleDef

/-- Vertex type of the `m`-subdivided depth-`k` counterexample graph. -/
abbrev CounterVertexAt (k m : ℕ) : Type :=
  ZSubdivVertex (rawCounterGraph k) (rawCounterZ k) m

/-- The `m`-subdivided depth-`k` counterexample graph obtained by replacing every `Z`-incident edge
of `rawCounterGraph k` by a path of length `m`. -/
def counterGraphAt (k m : ℕ) : SimpleGraph (CounterVertexAt k m) :=
  zSubdiv (rawCounterGraph k) (rawCounterZ k) m

lemma counterGraphAt_def (k m : ℕ) :
    counterGraphAt k m = zSubdiv (rawCounterGraph k) (rawCounterZ k) m := rfl

@[simp, grind =] lemma counterGraphAt_adj_iff (k m : ℕ) {x y : CounterVertexAt k m} :
    (counterGraphAt k m).Adj x y ↔ (zSubdiv (rawCounterGraph k) (rawCounterZ k) m).Adj x y :=
  Iff.rfl

/-- Left terminal set `S = {r, s₁, s₂}` inside `counterGraphAt k m` (`2 ≤ k`). -/
def counterSAt (k m : ℕ) (hk : 2 ≤ k) : Set (CounterVertexAt k m) :=
  {Sum.inl (rawRoot k hk), Sum.inl (rawS1 k), Sum.inl (rawS2 k)}

lemma counterSAt_def (k m : ℕ) (hk : 2 ≤ k) :
    counterSAt k m hk = {Sum.inl (rawRoot k hk), Sum.inl (rawS1 k), Sum.inl (rawS2 k)} := rfl

@[simp, grind =] lemma mem_counterSAt_iff {k m : ℕ} (hk : 2 ≤ k) {w : CounterVertexAt k m} :
    w ∈ counterSAt k m hk ↔
      w = Sum.inl (rawRoot k hk) ∨ w = Sum.inl (rawS1 k) ∨ w = Sum.inl (rawS2 k) := by
  simp only [counterSAt_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Right terminal set `T = {r, t₁, t₂}` inside `counterGraphAt k m` (`2 ≤ k`). -/
def counterTAt (k m : ℕ) (hk : 2 ≤ k) : Set (CounterVertexAt k m) :=
  {Sum.inl (rawRoot k hk), Sum.inl (rawT1 k), Sum.inl (rawT2 k)}

lemma counterTAt_def (k m : ℕ) (hk : 2 ≤ k) :
    counterTAt k m hk = {Sum.inl (rawRoot k hk), Sum.inl (rawT1 k), Sum.inl (rawT2 k)} := rfl

@[simp, grind =] lemma mem_counterTAt_iff {k m : ℕ} (hk : 2 ≤ k) {w : CounterVertexAt k m} :
    w ∈ counterTAt k m hk ↔
      w = Sum.inl (rawRoot k hk) ∨ w = Sum.inl (rawT1 k) ∨ w = Sum.inl (rawT2 k) := by
  simp only [counterTAt_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Canonical binary-tree depth `2 * ℓ + 3` for the radius-`ℓ` counterexample graph. -/
def counterDepth (ℓ : ℕ) : ℕ := 2 * ℓ + 3

lemma counterDepth_def (ℓ : ℕ) : counterDepth ℓ = 2 * ℓ + 3 := rfl

lemma two_le_counterDepth (ℓ : ℕ) : 2 ≤ counterDepth ℓ := by
  rw [counterDepth_def]; omega

lemma three_le_counterDepth (ℓ : ℕ) : 3 ≤ counterDepth ℓ := by
  rw [counterDepth_def]; omega

/-- Canonical dotted-path length `2 * ℓ + 1` for the radius-`ℓ` counterexample graph. -/
def counterSubdivLen (ℓ : ℕ) : ℕ := 2 * ℓ + 1

lemma counterSubdivLen_def (ℓ : ℕ) : counterSubdivLen ℓ = 2 * ℓ + 1 := rfl

/-- Vertex type of the canonical radius-`ℓ` counterexample graph `counterGraph ℓ`. -/
abbrev CounterVertex (ℓ : ℕ) : Type :=
  CounterVertexAt (counterDepth ℓ) (counterSubdivLen ℓ)

/-- Canonical radius-`ℓ` counterexample graph of Nguyen, Scott, and Seymour
(`counterGraphAt (2 * ℓ + 3) (2 * ℓ + 1)`). -/
def counterGraph (ℓ : ℕ) : SimpleGraph (CounterVertex ℓ) :=
  counterGraphAt (counterDepth ℓ) (counterSubdivLen ℓ)

lemma counterGraph_def (ℓ : ℕ) :
    counterGraph ℓ = counterGraphAt (counterDepth ℓ) (counterSubdivLen ℓ) := rfl

/-- Canonical left terminal set `S = {r, s₁, s₂}` of `counterGraph ℓ`. -/
def counterS (ℓ : ℕ) : Set (CounterVertex ℓ) :=
  counterSAt (counterDepth ℓ) (counterSubdivLen ℓ) (two_le_counterDepth ℓ)

lemma counterS_def (ℓ : ℕ) :
    counterS ℓ = counterSAt (counterDepth ℓ) (counterSubdivLen ℓ) (two_le_counterDepth ℓ) := rfl

@[simp, grind =] lemma mem_counterS_iff {ℓ : ℕ} {w : CounterVertex ℓ} :
    w ∈ counterS ℓ ↔
      w = Sum.inl (rawRoot (counterDepth ℓ) (two_le_counterDepth ℓ)) ∨
        w = Sum.inl (rawS1 (counterDepth ℓ)) ∨ w = Sum.inl (rawS2 (counterDepth ℓ)) := by
  rw [counterS_def, mem_counterSAt_iff]

/-- Canonical right terminal set `T = {r, t₁, t₂}` of `counterGraph ℓ`. -/
def counterT (ℓ : ℕ) : Set (CounterVertex ℓ) :=
  counterTAt (counterDepth ℓ) (counterSubdivLen ℓ) (two_le_counterDepth ℓ)

lemma counterT_def (ℓ : ℕ) :
    counterT ℓ = counterTAt (counterDepth ℓ) (counterSubdivLen ℓ) (two_le_counterDepth ℓ) := rfl

@[simp, grind =] lemma mem_counterT_iff {ℓ : ℕ} {w : CounterVertex ℓ} :
    w ∈ counterT ℓ ↔
      w = Sum.inl (rawRoot (counterDepth ℓ) (two_le_counterDepth ℓ)) ∨
        w = Sum.inl (rawT1 (counterDepth ℓ)) ∨ w = Sum.inl (rawT2 (counterDepth ℓ)) := by
  rw [counterT_def, mem_counterTAt_iff]

lemma inl_rawRoot_mem_counterS (ℓ : ℕ) :
    Sum.inl (rawRoot (counterDepth ℓ) (two_le_counterDepth ℓ)) ∈ counterS ℓ := by
  rw [mem_counterS_iff]; exact Or.inl rfl

lemma inl_rawRoot_mem_counterT (ℓ : ℕ) :
    Sum.inl (rawRoot (counterDepth ℓ) (two_le_counterDepth ℓ)) ∈ counterT ℓ := by
  rw [mem_counterT_iff]; exact Or.inl rfl

lemma counterS_encard_le_three (ℓ : ℕ) : (counterS ℓ).encard ≤ 3 := by
  rw [counterS_def, counterSAt_def]
  calc ({Sum.inl (rawRoot (counterDepth ℓ) (two_le_counterDepth ℓ)),
          Sum.inl (rawS1 (counterDepth ℓ)),
          Sum.inl (rawS2 (counterDepth ℓ))} : Set (CounterVertex ℓ)).encard
      ≤ ({Sum.inl (rawS1 (counterDepth ℓ)),
          Sum.inl (rawS2 (counterDepth ℓ))} : Set (CounterVertex ℓ)).encard + 1 :=
        Set.encard_insert_le _ _
    _ ≤ ({Sum.inl (rawS2 (counterDepth ℓ))} : Set (CounterVertex ℓ)).encard + 1 + 1 :=
        add_le_add (Set.encard_insert_le _ _) le_rfl
    _ = 3 := by rw [Set.encard_singleton]; rfl

/-- Every vertex of `counterGraphAt k m` has extended degree at most `3`. -/
theorem counterGraphAt_maxDegree_le_three (k m : ℕ) (x : CounterVertexAt k m) :
    ((counterGraphAt k m).neighborSet x).encard ≤ 3 :=
  zSubdiv_maxDegree_le (rawCounterGraph k) (rawCounterZ k) m
    (rawCounterGraph_neighborSet_encard_le_three k) (by decide) x

/-- For `3 ≤ k` and `2 ≤ m`, the vertex `Sum.inl (rawA1 k hk)` has degree exactly `3` in
`counterGraphAt k m`. -/
theorem counterGraphAt_deg_a1 {k m : ℕ} (hk : 3 ≤ k) (hm : 2 ≤ m) :
    ((counterGraphAt k m).neighborSet (Sum.inl (rawA1 k hk))).encard = 3 := by
  rw [counterGraphAt_def, zSubdiv_neighborSet_inl_encard (rawCounterGraph k) (rawCounterZ k) hm]
  exact rawCounterGraph_deg_a1 hk

/-- Every vertex of `counterGraph ℓ` has extended degree at most `3`. -/
theorem counterGraph_maxDegree_le_three (ℓ : ℕ) (x : CounterVertex ℓ) :
    ((counterGraph ℓ).neighborSet x).encard ≤ 3 :=
  counterGraphAt_maxDegree_le_three (counterDepth ℓ) (counterSubdivLen ℓ) x

/-- For `1 ≤ ℓ`, `counterGraph ℓ` attains maximum degree `3` at `Sum.inl (rawA1 ...)`. -/
theorem counterGraph_exists_deg_three {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ x : CounterVertex ℓ, ((counterGraph ℓ).neighborSet x).encard = 3 :=
  ⟨Sum.inl (rawA1 (counterDepth ℓ) (three_le_counterDepth ℓ)), by
    rw [counterGraph_def]
    exact counterGraphAt_deg_a1 (three_le_counterDepth ℓ)
      (by rw [counterSubdivLen_def]; omega)⟩

end CounterexampleDef

/-! ### 2. Failure of `2`-Ball Separation (`\label{countereasy}`) -/

section CounterEasy

private def rawMChain (k a : ℕ) :
    ∀ (n : ℕ) (han : a + n < 2 ^ (k - 1) + 2),
      (rawCounterGraph k).Walk (Sum.inr ⟨a, by omega⟩) (Sum.inr ⟨a + n, han⟩)
  | 0, _ => Walk.nil
  | n + 1, han =>
    Walk.concat (rawMChain k a n (by omega)) (rawCounterGraph_adj_inr_inr.mpr (Or.inl rfl))

private lemma rawMChain_mem_Z (k a : ℕ) :
    ∀ (n : ℕ) (han : a + n < 2 ^ (k - 1) + 2) {w : RawCounterVertex k},
      w ∈ (rawMChain k a n han).support → w ∈ rawCounterZ k
  | 0, han, w, hw => by
    simp only [rawMChain, Walk.support_nil, List.mem_singleton] at hw
    rw [hw]; exact inr_mem_rawCounterZ _
  | n + 1, han, w, hw => by
    dsimp only [rawMChain] at hw
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw' | rfl
    · exact rawMChain_mem_Z k a n (by omega) hw'
    · exact inr_mem_rawCounterZ _

private lemma rawBottomPath (k : ℕ) :
    ∃ M : (rawCounterGraph k).Walk (rawS1 k) (rawT2 k),
      M.IsPath ∧ ∀ w ∈ M.support, w ∈ rawCounterZ k := by
  classical
  let M₀ : (rawCounterGraph k).Walk (rawS1 k) (rawT2 k) :=
    (rawMChain k 0 (2 ^ (k - 1) + 1) (by omega)).copy (rawS1_def k).symm
      (by rw [rawT2_def]; exact congrArg Sum.inr (Fin.ext (by simp)))
  refine ⟨M₀.toPath, M₀.toPath.isPath, fun w hw ↦ ?_⟩
  have hw₀ : w ∈ M₀.support := M₀.support_toPath_subset_support hw
  rw [Walk.support_copy] at hw₀
  exact rawMChain_mem_Z k 0 (2 ^ (k - 1) + 1) (by omega) hw₀

private lemma zSubdivLiftWalk_edist_root_ge {k m ℓ : ℕ} (hk : 2 * ℓ + 3 ≤ k) (hm : 1 ≤ m)
    {s₀ t₀ : RawCounterVertex k} {p₀ : (rawCounterGraph k).Walk s₀ t₀}
    (hp₀ : ∀ u ∈ p₀.support, u ∈ rawCounterZ k ∨
      ∃ j : Fin (2 ^ (k - 2)), u = Sum.inl ⟨⟨k - 2, by omega⟩, j⟩)
    {w : CounterVertexAt k m}
    (hw : w ∈ (zSubdivLiftWalk (rawCounterGraph k) (rawCounterZ k) m hm p₀).support) :
    ((2 * ℓ + 1 : ℕ) : ℕ∞) ≤ (counterGraphAt k m).edist (Sum.inl (rawRoot k (by omega))) w := by
  have hk2 : 2 ≤ k := by omega
  have hsub := zSubdivLiftWalk_support_subset hm p₀ hw
  have hbase : ∀ u ∈ p₀.support,
      ((2 * ℓ + 1 : ℕ) : ℕ∞) ≤
        (counterGraphAt k m).edist (Sum.inl (rawRoot k hk2)) (Sum.inl u) := fun u hu ↦ by
    have hraw := rawCounterGraph_edist_root_ge_sub_two hk2 (hp₀ u hu)
    have hsubdiv :=
      edist_le_zSubdiv_edist (G := rawCounterGraph k) (Z := rawCounterZ k) hm (rawRoot k hk2) u
    exact ((Nat.cast_le.mpr (by omega : 2 * ℓ + 1 ≤ k - 2)).trans hraw).trans hsubdiv
  rcases hsub with ⟨u, hu, rfl⟩ | ⟨e, i, rfl, he⟩
  · exact hbase u hu
  · obtain ⟨u, hu_end, hed⟩ :=
      zSubdiv_exists_end_edist_lt_inr (G := rawCounterGraph k) (rawRoot k hk2) e i
    have he' : s(e.fst, e.snd) ∈ p₀.edges := by rwa [e.mk_fst_snd]
    have hu_sup : u ∈ p₀.support := by
      rcases hu_end with rfl | rfl
      · exact p₀.fst_mem_support_of_mem_edges he'
      · exact p₀.snd_mem_support_of_mem_edges he'
    have hle : ((2 * ℓ + 1 : ℕ) : ℕ∞) ≤
        (counterGraphAt k m).edist (Sum.inl (rawRoot k hk2)) (Sum.inl u) + 1 :=
      (hbase u hu_sup).trans (le_add_right le_rfl)
    exact hle.trans hed

private lemma edist_gt_of_edist_le_and_root_ge {V : Type*} {G : SimpleGraph V} {x r w : V} {ℓ : ℕ}
    (hxr : G.edist x r ≤ ℓ) (hrw : ((2 * ℓ + 1 : ℕ) : ℕ∞) ≤ G.edist r w) :
    (ℓ : ℕ∞) < G.edist x w := by
  by_contra hle; push Not at hle
  have htri : ((2 * ℓ + 1 : ℕ) : ℕ∞) ≤ ((2 * ℓ : ℕ) : ℕ∞) := calc
    ((2 * ℓ + 1 : ℕ) : ℕ∞) ≤ G.edist r w := hrw
    _ ≤ G.edist r x + G.edist x w := G.edist_triangle
    _ = G.edist x r + G.edist x w := by rw [edist_comm]
    _ ≤ (ℓ : ℕ∞) + (ℓ : ℕ∞) := add_le_add hxr hle
    _ = ((2 * ℓ : ℕ) : ℕ∞) := by rw [← Nat.cast_add, Nat.two_mul]
  have hnat := Nat.cast_le.mp htri; omega

private lemma exists_mem_Z_bypass_edist_gt {k m ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hm : 2 * ℓ + 1 ≤ m)
    {s₁ t₁ : RawCounterVertex k} {M : (rawCounterGraph k).Walk s₁ t₁}
    (hM : ∀ z ∈ M.support, z ∈ rawCounterZ k)
    {x₂ w₀ : CounterVertexAt k m}
    (hw₀ : w₀ ∈ (zSubdivLiftWalk (rawCounterGraph k) (rawCounterZ k) m (by omega) M).support)
    (hx₂w₀ : (counterGraphAt k m).edist x₂ w₀ ≤ ℓ) :
    ∃ v ∈ rawCounterZ k,
      ∀ {s₀ t₀ : RawCounterVertex k} (p₀ : (rawCounterGraph k).Walk s₀ t₀),
        v ∉ p₀.support →
        ∀ w ∈ (zSubdivLiftWalk (rawCounterGraph k) (rawCounterZ k) m (by omega) p₀).support,
          (ℓ : ℕ∞) < (counterGraphAt k m).edist x₂ w := by
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  by_cases hnear : ∃ z ∈ rawCounterZ k, (counterGraphAt k m).edist x₂ (Sum.inl z) ≤ ℓ
  · obtain ⟨z, hz, hxz⟩ := hnear
    refine ⟨z, hz, fun p₀ hz_not w hw ↦ ?_⟩
    have hw_not_star : w ∉ dottedStar (rawCounterGraph k) (rawCounterZ k) m z := by
      rw [mem_dottedStar_iff]
      rintro (rfl | ⟨e, i, rfl, hze⟩)
      · rcases zSubdivLiftWalk_support_subset hm1 p₀ hw with ⟨u, hu, hu_eq⟩ | ⟨_, _, h, _⟩
        · exact hz_not (Sum.inl.inj hu_eq ▸ hu)
        · cases h
      · rcases zSubdivLiftWalk_support_subset hm1 p₀ hw with ⟨_, _, h⟩ | ⟨e', i', h', he'⟩
        · cases h
        · have hee' : e = e' := (Prod.mk.inj (Sum.inr.inj h')).1
          subst hee'
          have he'' : s(e.fst, e.snd) ∈ p₀.edges := by rwa [e.mk_fst_snd]
          rw [e.mem_iff] at hze
          rcases hze with rfl | rfl
          · exact hz_not (p₀.fst_mem_support_of_mem_edges he'')
          · exact hz_not (p₀.snd_mem_support_of_mem_edges he'')
    have hge_m :=
      zSubdiv_edist_ge_of_mem_Z_of_notMem_dottedStar (G := rawCounterGraph k) hm2 hz hw_not_star
    exact edist_gt_of_edist_le_and_root_ge hxz
      ((Nat.cast_le.mpr hm).trans hge_m)
  · push Not at hnear
    have hw₀_form : (∃ z ∈ rawCounterZ k, w₀ = Sum.inl z) ∨
        ∃ (e : ZSubdivEdge (rawCounterGraph k) (rawCounterZ k)) (i : Fin (m - 1)),
          w₀ = Sum.inr (e, i) ∧ e.fst ∈ rawCounterZ k ∧ e.snd ∈ rawCounterZ k := by
      rcases zSubdivLiftWalk_support_subset hm1 M hw₀ with ⟨z, hz, rfl⟩ | ⟨e, i, rfl, he⟩
      · exact Or.inl ⟨z, hM z hz, rfl⟩
      · have he' : s(e.fst, e.snd) ∈ M.edges := by rwa [e.mk_fst_snd]
        exact Or.inr ⟨e, i, rfl, hM _ (M.fst_mem_support_of_mem_edges he'),
          hM _ (M.snd_mem_support_of_mem_edges he')⟩
    have hx₂_form : (∃ z ∈ rawCounterZ k, x₂ = Sum.inl z) ∨
        ∃ (e : ZSubdivEdge (rawCounterGraph k) (rawCounterZ k)) (i : Fin (m - 1)),
          x₂ = Sum.inr (e, i) ∧ e.fst ∈ rawCounterZ k ∧ e.snd ∈ rawCounterZ k := by
      by_contra hnot
      obtain ⟨z, hz, hxz⟩ :=
        zSubdiv_exists_mem_Z_edist_le_of_notMem (G := rawCounterGraph k) hnot hw₀_form
      exact absurd (hxz.trans hx₂w₀) (not_le_of_gt (hnear z hz))
    have hx₂_inr : ∃ (e : ZSubdivEdge (rawCounterGraph k) (rawCounterZ k)) (i : Fin (m - 1)),
        x₂ = Sum.inr (e, i) ∧ e.fst ∈ rawCounterZ k ∧ e.snd ∈ rawCounterZ k := by
      rcases hx₂_form with ⟨z, hz, rfl⟩ | h
      · exact False.elim (not_lt_of_ge (by simp) (hnear z hz))
      · exact h
    obtain ⟨e, i, rfl, he1, he2⟩ := hx₂_inr
    refine ⟨e.fst, he1, fun p₀ hnot w hw ↦ ?_⟩
    have hw_ne : ∀ j : Fin (m - 1), w ≠ Sum.inr (e, j) := by
      intro j hj
      subst hj
      rcases zSubdivLiftWalk_support_subset hm1 p₀ hw with ⟨_, _, h⟩ | ⟨e', _, h', he'⟩
      · cases h
      · have hee' : e = e' := (Prod.mk.inj (Sum.inr.inj h')).1
        subst hee'
        exact hnot (p₀.fst_mem_support_of_mem_edges (by rwa [e.mk_fst_snd]))
    obtain ⟨u, hu_end, hed⟩ := zSubdiv_exists_end_edist_le_of_inr (G := rawCounterGraph k) e i hw_ne
    have huZ : u ∈ rawCounterZ k := hu_end.elim (· ▸ he1) (· ▸ he2)
    exact lt_of_lt_of_le (hnear u huZ) hed

/-- For `1 ≤ ℓ`, `2 * ℓ + 3 ≤ k`, and `2 * ℓ + 1 ≤ m`, no set of at most `2` vertices forms an
`ℓ`-coarse separator between `counterSAt` and `counterTAt` in `counterGraphAt k m`. -/
theorem counterGraphAt_not_hasCoarseSeparatorCardLe {k m ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hk : 2 * ℓ + 3 ≤ k) (hm : 2 * ℓ + 1 ≤ m) :
    ¬ (counterGraphAt k m).HasCoarseSeparatorCardLe
        (counterSAt k m (by omega)) (counterTAt k m (by omega)) 2 ℓ := by
  intro hsep
  obtain ⟨X, hXcard, hXsep⟩ := hasCoarseSeparatorCardLe_iff_exists_finset.mp hsep
  have hk2 : 2 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  let r : CounterVertexAt k m := Sum.inl (rawRoot k hk2)
  have hrS : r ∈ counterSAt k m hk2 := by rw [mem_counterSAt_iff]; exact Or.inl rfl
  have hrT : r ∈ counterTAt k m hk2 := by rw [mem_counterTAt_iff]; exact Or.inl rfl
  obtain ⟨x₁, hx₁, hx₁r⟩ := hXsep r hrS r hrT Walk.nil Walk.IsPath.nil
  have hx₁r' : (counterGraphAt k m).edist x₁ r ≤ ℓ := by simpa using hx₁r
  obtain ⟨M, hM_path, hM_Z⟩ := rawBottomPath k
  let M_lift := zSubdivLiftWalk (rawCounterGraph k) (rawCounterZ k) m hm1 M
  have hM_S : Sum.inl (rawS1 k) ∈ counterSAt k m hk2 := by
    rw [mem_counterSAt_iff]; exact Or.inr (Or.inl rfl)
  have hM_T : Sum.inl (rawT2 k) ∈ counterTAt k m hk2 := by
    rw [mem_counterTAt_iff]; exact Or.inr (Or.inr rfl)
  obtain ⟨x₂, hx₂, w₀, hw₀, hx₂w₀⟩ :=
    hXsep _ hM_S _ hM_T M_lift (zSubdivLiftWalk_isPath hm1 hM_path)
  have hx₁_w₀ : (ℓ : ℕ∞) < (counterGraphAt k m).edist x₁ w₀ :=
    edist_gt_of_edist_le_and_root_ge hx₁r'
      (zSubdivLiftWalk_edist_root_ge hk hm1 (fun u hu ↦ Or.inl (hM_Z u hu)) hw₀)
  have hx₁_ne_x₂ : x₁ ≠ x₂ := fun heq ↦ absurd (heq ▸ hx₂w₀) (not_le_of_gt hx₁_w₀)
  obtain ⟨v, hv, hbypass_gt⟩ := exists_mem_Z_bypass_edist_gt hℓ hm hM_Z hw₀ hx₂w₀
  obtain ⟨s₀, hs₀, t₀, ht₀, p₀, hp₀_path, hv_not, hp₀_depth⟩ :=
    rawCounterGraph_exists_bypass_walk hk2 hv
  let p := zSubdivLiftWalk (rawCounterGraph k) (rawCounterZ k) m hm1 p₀
  have hp_S : Sum.inl s₀ ∈ counterSAt k m hk2 := by
    rw [mem_counterSAt_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs₀
    rcases hs₀ with rfl | rfl <;> simp
  have hp_T : Sum.inl t₀ ∈ counterTAt k m hk2 := by
    rw [mem_counterTAt_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht₀
    rcases ht₀ with rfl | rfl <;> simp
  obtain ⟨x, hx, w, hw, hxw⟩ := hXsep _ hp_S _ hp_T p (zSubdivLiftWalk_isPath hm1 hp₀_path)
  have hpair_eq : ({x₁, x₂} : Finset (CounterVertexAt k m)) = X :=
    Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by rcases Finset.mem_insert.mp hy with rfl | hy' <;>
        [exact hx₁; exact (Finset.mem_singleton.mp hy') ▸ hx₂])
      (by rw [Finset.card_pair hx₁_ne_x₂]; exact hXcard)
  rw [← hpair_eq] at hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact absurd hxw (not_le_of_gt
      (edist_gt_of_edist_le_and_root_ge hx₁r' (zSubdivLiftWalk_edist_root_ge hk hm1 hp₀_depth hw)))
  · rw [Finset.mem_singleton] at hx'; subst hx'
    exact absurd hxw (not_le_of_gt (hbypass_gt p₀ hv_not w hw))

/-- Path-witness form of `counterGraphAt_not_hasCoarseSeparatorCardLe`: for `1 ≤ ℓ`,
`2 * ℓ + 3 ≤ k`, `2 * ℓ + 1 ≤ m`, and any `X` with `X.encard ≤ 2`, there exists a simple `S`–`T`
path in `counterGraphAt k m` whose support has extended set distance strictly greater than `ℓ` from
`X`. -/
theorem counterGraphAt_exists_path_edist_gt {k m ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hk : 2 * ℓ + 3 ≤ k) (hm : 2 * ℓ + 1 ≤ m)
    {X : Set (CounterVertexAt k m)} (hX : X.encard ≤ 2) :
    ∃ u ∈ counterSAt k m (by omega), ∃ v ∈ counterTAt k m (by omega),
      ∃ p : (counterGraphAt k m).Walk u v, p.IsPath ∧
        (ℓ : ℕ∞) < (counterGraphAt k m).edistSets X {w | w ∈ p.support} := by
  by_contra hno
  push Not at hno
  refine counterGraphAt_not_hasCoarseSeparatorCardLe hℓ hk hm ⟨X, hX, fun u hu v hv p hp ↦ ?_⟩
  have hle : (counterGraphAt k m).edistSets X {w | w ∈ p.support} ≤ ℓ := hno u hu v hv p hp
  have hnot_add : ¬ ((ℓ + 1 : ℕ) : ℕ∞) ≤ (counterGraphAt k m).edistSets X {w | w ∈ p.support} :=
    fun h ↦ absurd (h.trans hle) (by norm_cast; omega)
  rw [le_edistSets_iff] at hnot_add
  push Not at hnot_add
  obtain ⟨x, hx, w, hw, hlt⟩ := hnot_add
  refine ⟨x, hx, w, hw, ?_⟩
  cases hxw : (counterGraphAt k m).edist x w with
  | top => exact False.elim (not_lt_of_ge (hxw ▸ le_top) hlt)
  | coe d =>
    rw [hxw] at hlt
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))

/-- For `1 ≤ ℓ`, no set of at most `2` vertices is an `ℓ`-coarse separator between `counterS ℓ`
and `counterT ℓ` in `counterGraph ℓ`. -/
theorem counterGraph_not_hasCoarseSeparatorCardLe {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬ (counterGraph ℓ).HasCoarseSeparatorCardLe (counterS ℓ) (counterT ℓ) 2 ℓ := by
  rw [counterGraph_def, counterS_def, counterT_def]
  exact counterGraphAt_not_hasCoarseSeparatorCardLe hℓ
    (by rw [counterDepth_def]) (by rw [counterSubdivLen_def])

end CounterEasy

/-! ### 3. Three Distance-`3` Paths Impossibility and Construction (`\label{construction}`) -/

section DisjointThreeAndConstruction

/-- For `2 ≤ k` and `2 ≤ m`, `counterGraphAt k m` does not admit `3` paths between `counterSAt`
and `counterTAt` pairwise at extended distance at least `3`. -/
theorem counterGraphAt_not_hasDistSeparatedPaths_three {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) :
    ¬ (counterGraphAt k m).HasDistSeparatedPaths
        (counterSAt k m hk) (counterTAt k m hk) 3 3 := by
  rw [counterGraphAt_def]
  rintro ⟨a, b, P, ha, hb, hP, hpair⟩
  let r : CounterVertexAt k m := Sum.inl (rawRoot k hk)
  have hnot_both : ∀ {i j : Fin 3}, i ≠ j →
      ¬ (r ∈ (P i).support ∧ r ∈ (P j).support) := fun {i j} hij ⟨hi, hj⟩ ↦ by
    have h3 := le_edistSets_iff.mp (hpair hij) r hi r hj
    rw [edist_self] at h3
    exact absurd h3 (by decide)
  obtain ⟨i₀, j₀, hij, hi₀_not, hj₀_not⟩ :
      ∃ i₀ j₀ : Fin 3, i₀ ≠ j₀ ∧ r ∉ (P i₀).support ∧ r ∉ (P j₀).support := by
    by_cases h0 : r ∈ (P 0).support
    · exact ⟨1, 2, by decide, fun h1 ↦ hnot_both (by decide : (0 : Fin 3) ≠ 1) ⟨h0, h1⟩,
        fun h2 ↦ hnot_both (by decide : (0 : Fin 3) ≠ 2) ⟨h0, h2⟩⟩
    · by_cases h1 : r ∈ (P 1).support
      · exact ⟨0, 2, by decide, h0, fun h2 ↦ hnot_both (by decide : (1 : Fin 3) ≠ 2) ⟨h1, h2⟩⟩
      · exact ⟨0, 1, by decide, h0, h1⟩
  have hS_split : ∀ {i : Fin 3}, r ∉ (P i).support →
      ∃ u ∈ ({rawS1 k, rawS2 k} : Set (RawCounterVertex k)), a i = Sum.inl u := fun {i} hnot ↦ by
    have hai := ha i
    rw [mem_counterSAt_iff] at hai
    rcases hai with h | h | h
    · exact False.elim (hnot (by dsimp only [r]; rw [← h]; exact (P i).start_mem_support))
    · exact ⟨rawS1 k, Or.inl rfl, h⟩
    · exact ⟨rawS2 k, Or.inr rfl, h⟩
  have hT_split : ∀ {i : Fin 3}, r ∉ (P i).support →
      ∃ v ∈ ({rawT1 k, rawT2 k} : Set (RawCounterVertex k)), b i = Sum.inl v := fun {i} hnot ↦ by
    have hbi := hb i
    rw [mem_counterTAt_iff] at hbi
    rcases hbi with h | h | h
    · exact False.elim (hnot (by dsimp only [r]; rw [← h]; exact (P i).end_mem_support))
    · exact ⟨rawT1 k, Or.inl rfl, h⟩
    · exact ⟨rawT2 k, Or.inr rfl, h⟩
  obtain ⟨u₁, hu₁, hau₁⟩ := hS_split hi₀_not
  obtain ⟨v₁, hv₁, hbv₁⟩ := hT_split hi₀_not
  obtain ⟨u₂, hu₂, hau₂⟩ := hS_split hj₀_not
  obtain ⟨v₂, hv₂, hbv₂⟩ := hT_split hj₀_not
  let P_copy : (zSubdiv (rawCounterGraph k) (rawCounterZ k) m).Walk (Sum.inl u₁) (Sum.inl v₁) :=
    (P i₀).copy hau₁ hbv₁
  let Q_copy : (zSubdiv (rawCounterGraph k) (rawCounterZ k) m).Walk (Sum.inl u₂) (Sum.inl v₂) :=
    (P j₀).copy hau₂ hbv₂
  have hP_copy : P_copy.IsPath := (Walk.isPath_copy (P i₀) hau₁ hbv₁).mpr (hP i₀)
  have hQ_copy : Q_copy.IsPath := (Walk.isPath_copy (P j₀) hau₂ hbv₂).mpr (hP j₀)
  obtain ⟨P', hP'_path, _, hP'_sup⟩ :=
    exists_contractPath_of_isPath (G := rawCounterGraph k) hm hP_copy
  obtain ⟨Q', hQ'_path, _, hQ'_sup⟩ :=
    exists_contractPath_of_isPath (G := rawCounterGraph k) hm hQ_copy
  have hP'_mem : ∀ {w : RawCounterVertex k}, w ∈ P'.support → Sum.inl w ∈ (P i₀).support :=
    fun {w} hw ↦ by
      have hw' := (hP'_sup w).mp hw
      dsimp only [P_copy] at hw'
      rw [Walk.support_copy] at hw'
      exact hw'
  have hQ'_mem : ∀ {w : RawCounterVertex k}, w ∈ Q'.support → Sum.inl w ∈ (P j₀).support :=
    fun {w} hw ↦ by
      have hw' := (hQ'_sup w).mp hw
      dsimp only [Q_copy] at hw'
      rw [Walk.support_copy] at hw'
      exact hw'
  have hdisj : P'.support.Disjoint Q'.support := by
    rw [List.disjoint_left]
    intro w hwP hwQ
    have h3 := le_edistSets_iff.mp (hpair hij) (Sum.inl w) (hP'_mem hwP) (Sum.inl w) (hQ'_mem hwQ)
    rw [edist_self] at h3
    exact absurd h3 (by decide)
  have hrootP : rawRoot k hk ∉ P'.support := fun hmem ↦ hi₀_not (hP'_mem hmem)
  have hrootQ : rawRoot k hk ∉ Q'.support := fun hmem ↦ hj₀_not (hQ'_mem hmem)
  rcases rawCounterGraph_disjoint_paths_or_nonZ_shortWalk hk hu₁ hv₁ hu₂ hv₂
      P' Q' hP'_path hQ'_path hdisj with
      hshort | ⟨hu1_eq, hv1_eq, heq⟩ | ⟨hu2_eq, hv2_eq, heq⟩
  · obtain ⟨p, hp, q, hq, hstep⟩ := hshort.exists_nonZ_adj_or_two_step hdisj
    have hle2 : (zSubdiv (rawCounterGraph k) (rawCounterZ k) m).edist (Sum.inl p) (Sum.inl q) ≤ 2 :=
      zSubdiv_edist_le_two_of_nonZ (G := rawCounterGraph k) (by omega : 1 ≤ m) (Or.inr hstep)
    have hge3 := le_edistSets_iff.mp (hpair hij) (Sum.inl p) (hP'_mem hp) (Sum.inl q) (hQ'_mem hq)
    exact absurd (hge3.trans hle2) (by decide)
  · have hmem : rawRoot k hk ∈ P'.support := by
      rw [← Walk.support_copy P' hu1_eq hv1_eq, heq]
      exact rawRoot_mem_rawTreeSpine_support hk
    exact hrootP hmem
  · have hmem : rawRoot k hk ∈ Q'.support := by
      rw [← Walk.support_copy Q' hu2_eq hv2_eq, heq]
      exact rawRoot_mem_rawTreeSpine_support hk
    exact hrootQ hmem

/-- For `1 ≤ ℓ`, `counterGraph ℓ` does not contain `3` paths between `counterS ℓ` and `counterT ℓ`
pairwise at distance at least `3`. -/
theorem counterGraph_not_hasDistSeparatedPaths_three {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬ (counterGraph ℓ).HasDistSeparatedPaths (counterS ℓ) (counterT ℓ) 3 3 := by
  rw [counterGraph_def, counterS_def, counterT_def]
  exact counterGraphAt_not_hasDistSeparatedPaths_three (two_le_counterDepth ℓ)
    (by rw [counterSubdivLen_def]; omega)

/-- For every `1 ≤ ℓ`, `counterGraph ℓ` fails
`HasCoarseMengerProp (counterS ℓ) (counterT ℓ) 3 3 2 ℓ`. -/
theorem counterGraph_not_hasCoarseMengerProp {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ¬ (counterGraph ℓ).HasCoarseMengerProp (counterS ℓ) (counterT ℓ) 3 3 2 ℓ := by
  rintro (hp | hs)
  · exact counterGraph_not_hasDistSeparatedPaths_three hℓ hp
  · exact counterGraph_not_hasCoarseSeparatorCardLe hℓ hs

/-- **Counterexample construction**: for every `1 ≤ ℓ`, there exists a finite simple graph `G` of
maximum degree `3` and vertex subsets `S, T ⊆ V` such that `G` admits neither `3` `S`–`T` paths
pairwise at distance at least `3` nor an `ℓ`-coarse `S`–`T` separator of size at most `2`. -/
theorem exists_counterexample_construction {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (V : Type), Finite V ∧ ∃ (G : SimpleGraph V) (S T : Set V),
      (∀ x : V, (G.neighborSet x).encard ≤ 3) ∧
      (∃ x : V, (G.neighborSet x).encard = 3) ∧
      ¬ G.HasDistSeparatedPaths S T 3 3 ∧
      ¬ G.HasCoarseSeparatorCardLe S T 2 ℓ :=
  ⟨CounterVertex ℓ, inferInstance, counterGraph ℓ, counterS ℓ, counterT ℓ,
    counterGraph_maxDegree_le_three ℓ, counterGraph_exists_deg_three hℓ,
    counterGraph_not_hasDistSeparatedPaths_three hℓ,
    counterGraph_not_hasCoarseSeparatorCardLe hℓ⟩

end DisjointThreeAndConstruction

/-! ### 4. Non-Vacuity and Threshold-Sharpness Witnesses -/

section Witnesses

/-- Positive `2`-path sharpness witness on `counterGraph 1`: although `3` paths at distance `3` do
not exist, `counterGraph 1` does contain `2` `counterS 1`–`counterT 1` paths at distance at least
`3` (the root vertex path and the lifted bottom path along `Z`). -/
theorem counterGraph_witness_two_paths :
    Nontrivial (CounterVertex 1) ∧
      (counterGraph 1).HasDistSeparatedPaths (counterS 1) (counterT 1) 2 3 := by
  have hk := two_le_counterDepth 1
  have hm1 : 1 ≤ counterSubdivLen 1 := by rw [counterSubdivLen_def]; omega
  have hnt : Nontrivial (CounterVertex 1) :=
    ⟨⟨Sum.inl (rawS1 (counterDepth 1)), Sum.inl (rawS2 (counterDepth 1)),
      fun h ↦ rawS1_ne_rawS2 _ (Sum.inl.inj h)⟩⟩
  obtain ⟨M, hM_path, hM_Z⟩ := rawBottomPath (counterDepth 1)
  let M_lift : (counterGraph 1).Walk
      (Sum.inl (rawS1 (counterDepth 1))) (Sum.inl (rawT2 (counterDepth 1))) :=
    zSubdivLiftWalk (rawCounterGraph (counterDepth 1)) (rawCounterZ (counterDepth 1))
      (counterSubdivLen 1) hm1 M
  let a : Fin 2 → CounterVertex 1 :=
    fun i ↦ if i = 0 then Sum.inl (rawRoot (counterDepth 1) hk)
      else Sum.inl (rawS1 (counterDepth 1))
  let b : Fin 2 → CounterVertex 1 :=
    fun i ↦ if i = 0 then Sum.inl (rawRoot (counterDepth 1) hk)
      else Sum.inl (rawT2 (counterDepth 1))
  let P : ∀ i : Fin 2, (counterGraph 1).Walk (a i) (b i)
    | ⟨0, _⟩ => Walk.nil
    | ⟨1, _⟩ => M_lift
  refine ⟨hnt, a, b, P, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact inl_rawRoot_mem_counterS 1
    · rw [mem_counterS_iff]; exact Or.inr (Or.inl rfl)
  · fin_cases i
    · exact inl_rawRoot_mem_counterT 1
    · rw [mem_counterT_iff]; exact Or.inr (Or.inr rfl)
  · fin_cases i
    · exact Walk.IsPath.nil
    · exact zSubdivLiftWalk_isPath hm1 hM_path
  · dsimp only; rw [le_edistSets_iff]; intro x hx y hy
    have hge : ∀ {w : CounterVertex 1}, w ∈ M_lift.support →
        (3 : ℕ∞) ≤ (counterGraph 1).edist (Sum.inl (rawRoot (counterDepth 1) hk)) w := by
      intro w hw
      rw [counterGraph_def]
      exact zSubdivLiftWalk_edist_root_ge (ℓ := 1) (by rw [counterDepth_def]) hm1
        (fun u hu ↦ Or.inl (hM_Z u hu)) hw
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have hxr : x = Sum.inl (rawRoot (counterDepth 1) hk) := by simpa [P, a, b] using hx
      have hyM : y ∈ M_lift.support := by simpa [P, a, b] using hy
      exact hxr ▸ hge hyM
    · have hxM : x ∈ M_lift.support := by simpa [P, a, b] using hx
      have hyr : y = Sum.inl (rawRoot (counterDepth 1) hk) := by simpa [P, a, b] using hy
      rw [hyr, edist_comm]
      exact hge hxM
    · exact absurd rfl hij

/-- Positive `3`-separator sharpness witness on `counterGraph ℓ`: although `2` balls of radius `ℓ`
cannot separate `counterS ℓ` from `counterT ℓ`, the `3`-element set `counterS ℓ` is a `0`-coarse
(hence `ℓ`-coarse) separator. -/
theorem counterGraph_witness_three_separator (ℓ : ℕ) :
    (counterGraph ℓ).HasCoarseSeparatorCardLe (counterS ℓ) (counterT ℓ) 3 0 ∧
      (counterGraph ℓ).HasCoarseSeparatorCardLe (counterS ℓ) (counterT ℓ) 3 ℓ := by
  have h0 : (counterGraph ℓ).HasCoarseSeparatorCardLe (counterS ℓ) (counterT ℓ) 3 0 :=
    ⟨counterS ℓ, counterS_encard_le_three ℓ,
      isCoarseSeparator_zero_iff.mpr fun u hu _ _ p _ ↦ ⟨u, p.start_mem_support, hu⟩⟩
  exact ⟨h0, h0.mono (le_refl 3) (Nat.zero_le ℓ)⟩

end Witnesses

end Papers.arxiv_2401_06685
