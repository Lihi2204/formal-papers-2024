module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cedric Chauve, Caroline Colijn, Louxin
   Zhang, "A Vector Representation for Phylogenetic Trees", arXiv:2405.07110 (v1),
   https://arxiv.org/abs/2405.07110. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2405_07110.HopDistance
public import Papers.arxiv_2405_07110.HopSpaceProperties
public import Papers.arxiv_2405_07110.PhylogeneticTree
public import Papers.arxiv_2405_07110.TreeBijection
public import Papers.arxiv_2405_07110.TreeDecodingPaths
public import Papers.arxiv_2405_07110.TreeRepresentation

/-!
# Common Forest, Diameter, Metric Space, and Generalized mHOP Distance

This module formalizes Proposition 2, Proposition 3, and Definition 6 of Chauve,
Colijn, and Zhang, *A Vector Representation for Phylogenetic Trees* (`arXiv:2405.07110v1`), under
standard Lean axioms:

1. **Common forest characterization (`Proposition 2`)**:
   `longestCommonSublist`, `lcsVector`, `prop_HOP_forest`, `prop_HOP_forest_link`, and Figure 2
   verification (`fig2_hopSim_and_lcsVector`, `fig2_common_forest`).
2. **LIS reduction, sharp diameter `n - 2`, and `MetricSpace` (`Proposition 3`)**:
   - `lcsLen_eq_lisLen_positionSeq`, `patienceSteps_le`, `hopSim_eq_sum_lisLen`, and
     `total_patienceSteps_le` (`Proposition 3(1)`);
   - `hopDist_le_sub_two`, `hopDist_lt_of_pos`, and sharpness `hopDist_diamLeft_diamRight`
     (`Proposition 3(2)`);
   - `instMetricSpaceTreeRepresentation : MetricSpace (TreeRepresentation n)` (`Proposition 3(3)`).
3. **Generalized mHOP distance (`Definition 6`)**:
   `mHOPDist n T₁ T₂` minimized over all taxon relabelings `σ : Equiv.Perm (Fin n)`.

## Source correspondence

- `results.tex` (`\label{ssec:HOP_dist}`, lines 285–338):
  - `\label{prop:HOP_forest}`: `lcsVector`, `prop_HOP_forest`, `prop_HOP_forest_link`.
  - `\label{prop:HOP_properties2}`(1)–(3): `lcsLen_eq_lisLen_positionSeq`, `patienceSteps_le`,
    `hopSim_eq_sum_lisLen`, `total_patienceSteps_le`, `hopDist_le_sub_two`,
    `hopDist_diamLeft_diamRight`, `instMetricSpaceTreeRepresentation`.
  - `\label{def:HOP_generalized}`: `mHOPDist`.

## Formalization Notes

In `results.tex` lines 175 and 306 (`\label{prop:HOP_properties2}`(2)), the HOP tree space
diameter on `n` taxa is stated as `n`. Because `v₁ = 1` and the first occurrence of `2` precedes
the second occurrence of `1` for every `2 ≤ n`, `[1, 2]` is a common sublist of `segment u 1`
and `segment v 1`, forcing `hopSim u v ≥ 2` and `hopDist u v ≤ n - 2 < n` for all `1 ≤ n`.
-/

@[expose] public section

namespace Papers.arxiv_2405_07110

/-! ### 4. Common Forest Characterization (Proposition 2) -/

section CommonForest

/-- Constructive longest common sublist `LCS(a, b)` matching `lcsLen a b`. -/
def longestCommonSublist : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x = y then x :: longestCommonSublist xs ys
    else if lcsLen (x :: xs) ys ≤ lcsLen xs (y :: ys) then longestCommonSublist xs (y :: ys)
    else longestCommonSublist (x :: xs) ys
theorem longestCommonSublist_sublist_left :
    ∀ a b : List ℕ, List.Sublist (longestCommonSublist a b) a
  | [], _ => by simp [longestCommonSublist]
  | _ :: _, [] => by simp [longestCommonSublist]
  | x :: xs, y :: ys => by
    simp only [longestCommonSublist]; split_ifs
    · exact (longestCommonSublist_sublist_left xs ys).cons_cons x
    · exact List.sublist_cons_of_sublist x (longestCommonSublist_sublist_left xs (y :: ys))
    · exact longestCommonSublist_sublist_left (x :: xs) ys
theorem longestCommonSublist_sublist_right :
    ∀ a b : List ℕ, List.Sublist (longestCommonSublist a b) b
  | [], _ => by simp [longestCommonSublist]
  | _ :: _, [] => by simp [longestCommonSublist]
  | x :: xs, y :: ys => by
    simp only [longestCommonSublist]; split_ifs with hxy
    · subst hxy; exact (longestCommonSublist_sublist_right xs ys).cons_cons x
    · exact longestCommonSublist_sublist_right xs (y :: ys)
    · exact List.sublist_cons_of_sublist y (longestCommonSublist_sublist_right (x :: xs) ys)
theorem length_longestCommonSublist : ∀ a b : List ℕ, (longestCommonSublist a b).length = lcsLen a b
  | [], _ => by simp [longestCommonSublist]
  | _ :: _, [] => by simp [longestCommonSublist]
  | x :: xs, y :: ys => by
    simp only [longestCommonSublist, lcsLen_cons_cons]; split_ifs with hxy hle
    · simp [length_longestCommonSublist xs ys, Nat.add_comm]
    · rw [Nat.max_eq_left hle]; exact length_longestCommonSublist xs (y :: ys)
    · rw [Nat.max_eq_right (by omega)]; exact length_longestCommonSublist (x :: xs) ys

/-- Spliced common subsequence vector `v_{LCS}` (`Proposition 2`,
`results.tex` lines 285–289). -/
def lcsVector (n : ℕ) (u v : List ℕ) : List ℕ :=
  if n = 0 then [] else (List.range' 1 (n - 1)).flatMap
    (fun i ↦ longestCommonSublist (segmentList u i) (segmentList v i) ++ [i]) ++ [n]

/-- **Proposition 2 (`\label{prop:HOP_forest}`, `results.tex` lines 285–295)**:
for `u v : TreeRepresentation n` with decoded trees `T₁ := decode u` and `T₂ := decode v`,
each segment `LCS(u_i, v_i)` (`1 ≤ i ≤ max 1 (n - 1)`) of `lcsVector n u.1 v.1` defines a
common directed path `P_i` shared by `T₁` and `T₂`:
1. Every `x ∈ longestCommonSublist (segment u i) (segment v i)` satisfies `1 ≤ x ≤ n` and labels
   the shared internal vertex `⟨n + x - 1, _⟩ = T₁.nodeOfLabel x = T₂.nodeOfLabel x`, which lies
   on both `T₁.ltsPath i` and `T₂.ltsPath i` above leaf `⟨i - 1, _⟩` in both `T₁` and `T₂`;
2. Every ordered pair `List.Sublist [x, y] (longestCommonSublist (segment u i) (segment v i))`
   preserves ancestor order along `P_i` in both trees:
   `T₁.IsAncestor ⟨n + x - 1, _⟩ ⟨n + y - 1, _⟩` and
   `T₂.IsAncestor ⟨n + x - 1, _⟩ ⟨n + y - 1, _⟩`. -/
theorem prop_HOP_forest {n : ℕ} (u v : TreeRepresentation n) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ max 1 (n - 1)) :
    (∀ x ∈ longestCommonSublist (segment u i) (segment v i),
      ∃ (hx1 : 1 ≤ x) (hxn : x ≤ n),
        (decode u).nodeOfLabel x = ⟨n + x - 1, by omega⟩ ∧
        (decode v).nodeOfLabel x = ⟨n + x - 1, by omega⟩ ∧
        ⟨n + x - 1, by omega⟩ ∈ (decode u).ltsPath i ∧
        ⟨n + x - 1, by omega⟩ ∈ (decode v).ltsPath i ∧
        (decode u).IsAncestor ⟨n + x - 1, by omega⟩ ⟨i - 1, by omega⟩ ∧
        (decode v).IsAncestor ⟨n + x - 1, by omega⟩ ⟨i - 1, by omega⟩) ∧
    (∀ x y, List.Sublist [x, y] (longestCommonSublist (segment u i) (segment v i)) →
      ∃ (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n),
        (decode u).IsAncestor ⟨n + x - 1, by omega⟩ ⟨n + y - 1, by omega⟩ ∧
        (decode v).IsAncestor ⟨n + x - 1, by omega⟩ ⟨n + y - 1, by omega⟩) := by
  obtain ⟨hu1, hu2⟩ :=
    decode_segment_sublist_props u hi1 hi2 (longestCommonSublist_sublist_left _ _)
  obtain ⟨hv1, hv2⟩ :=
    decode_segment_sublist_props v hi1 hi2 (longestCommonSublist_sublist_right _ _)
  refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · obtain ⟨hx1, hxn, hnol_u, hpath_u, hanc_u⟩ := hu1 x hx
    obtain ⟨_, _, hnol_v, hpath_v, hanc_v⟩ := hv1 x hx
    exact ⟨hx1, hxn, hnol_u, hnol_v, hpath_u, hpath_v, hanc_u, hanc_v⟩
  · obtain ⟨hx1, hxn, hy1, hyn, hanc_u⟩ := hu2 x y hxy
    obtain ⟨_, _, _, _, hanc_v⟩ := hv2 x y hxy
    exact ⟨hx1, hxn, hy1, hyn, hanc_u, hanc_v⟩

/-- **Proposition 2 (inter-path connection, `results.tex` lines 292–294)**:
when the first occurrence of taxon `i` (`2 ≤ i ≤ n`) appears in the `k`-th common segment
`longestCommonSublist (segment u k) (segment v k)` of `lcsVector n u.1 v.1`
(`1 ≤ k ≤ max 1 (n - 1)`), the vertex `⟨n + i - 1, _⟩` lies on path `P_k` in both `decode u`
and `decode v` and coincides with the starting vertex `(decode u).nodeOfLabel i` and
`(decode v).nodeOfLabel i` of path `P_i` in both trees, so it is a common ancestor in both trees
of leaf `⟨k - 1, _⟩`, of leaf `⟨i - 1, _⟩`, and of every vertex along `P_i`. -/
theorem prop_HOP_forest_link {n : ℕ} (u v : TreeRepresentation n) {i k : ℕ}
    (hi2 : 2 ≤ i) (hin : i ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ max 1 (n - 1))
    (hi_mem : i ∈ longestCommonSublist (segment u k) (segment v k)) :
    (decode u).nodeOfLabel i = ⟨n + i - 1, by omega⟩ ∧
    (decode v).nodeOfLabel i = ⟨n + i - 1, by omega⟩ ∧
    ⟨n + i - 1, by omega⟩ ∈ (decode u).ltsPath k ∧
    ⟨n + i - 1, by omega⟩ ∈ (decode v).ltsPath k ∧
    (decode u).IsAncestor ⟨n + i - 1, by omega⟩ ⟨k - 1, by omega⟩ ∧
    (decode v).IsAncestor ⟨n + i - 1, by omega⟩ ⟨k - 1, by omega⟩ ∧
    (∀ w ∈ (decode u).ltsPath i, (decode u).IsAncestor ⟨n + i - 1, by omega⟩ w) ∧
    (∀ w ∈ (decode v).ltsPath i, (decode v).IsAncestor ⟨n + i - 1, by omega⟩ w) := by
  obtain ⟨h1, _⟩ := prop_HOP_forest u v hk1 hk2
  obtain ⟨_, _, hnol_u, hnol_v, hpath_u, hpath_v, hanc_u, hanc_v⟩ := h1 i hi_mem
  refine ⟨hnol_u, hnol_v, hpath_u, hpath_v, hanc_u, hanc_v, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have ha := (isAncestor_of_mem_ltsPath (decode u) (by omega) hin hw).1
    rwa [hnol_u] at ha
  · have ha := (isAncestor_of_mem_ltsPath (decode v) (by omega) hin hw).1
    rwa [hnol_v] at ha

/-- Left vector from Figure 2 (`results.tex` lines 290–298). -/
def fig2U : List ℕ := [1, 3, 2, 1, 2, 4, 3, 4]

/-- Right vector from Figure 2 (`results.tex` lines 290–298). -/
def fig2V : List ℕ := [1, 2, 3, 1, 4, 2, 3, 4]
private theorem isTreeRepresentation_of_range' {n : ℕ} {v : List ℕ} (hlen : v.length = 2 * n)
    (hcnt : ∀ i ∈ List.range' 1 n, v.count i = 2) (hhead : v[0]? = some 1)
    (h1 : ∀ i ∈ List.range' 2 (n - 1), firstIdx v i < secondIdx v (i - 1))
    (h2 : ∀ i ∈ List.range' 2 (n - 1), secondIdx v (i - 1) < secondIdx v i) :
    IsTreeRepresentation n v :=
  ⟨hlen, fun i hi1 hin ↦ hcnt i (List.mem_range'_1.mpr ⟨hi1, by omega⟩), hhead,
   fun i hi2 hin ↦ h1 i (List.mem_range'_1.mpr ⟨hi2, by omega⟩),
   fun i hi2 hin ↦ h2 i (List.mem_range'_1.mpr ⟨hi2, by omega⟩)⟩
private theorem sum_Icc_eq_sum_range' (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 m, f i = ((List.range' 1 m).map f).sum := by
  induction m with | zero => simp | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih, List.range'_concat, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, show 1 + 1 * m = m + 1 by omega]
    omega
theorem fig2_isTreeRepresentation :
    IsTreeRepresentation 4 fig2U ∧ IsTreeRepresentation 4 fig2V :=
  ⟨isTreeRepresentation_of_range' (by decide) (by decide) (by decide) (by decide) (by decide),
   isTreeRepresentation_of_range' (by decide) (by decide) (by decide) (by decide) (by decide)⟩
theorem fig2_hopSim_and_lcsVector :
    hopSimList 4 fig2U fig2V = 2 ∧ lcsVector 4 fig2U fig2V = [1, 2, 1, 2, 3, 4] ∧
    List.Sublist (lcsVector 4 fig2U fig2V) fig2U ∧
    List.Sublist (lcsVector 4 fig2U fig2V) fig2V := by
  have hu1 : segmentList fig2U 1 = [1, 3, 2] := rfl
  have hv1 : segmentList fig2V 1 = [1, 2, 3] := rfl
  have hu2 : segmentList fig2U 2 = [] := rfl
  have hv2 : segmentList fig2V 2 = [4] := rfl
  have hu3 : segmentList fig2U 3 = [4] := rfl
  have hv3 : segmentList fig2V 3 = [] := rfl
  have hr1 : List.range' 1 (max 1 (4 - 1)) = [1, 2, 3] := rfl
  have hr2 : List.range' 1 (4 - 1) = [1, 2, 3] := rfl
  have h1 : hopSimList 4 fig2U fig2V = 2 := by
    rw [hopSimList_def, sum_Icc_eq_sum_range', hr1]
    simp only [List.map_cons, List.map_nil, hu1, hv1, hu2, hv2, hu3, hv3]
    simp [lcsLen_cons_cons]
  have h2 : lcsVector 4 fig2U fig2V = [1, 2, 1, 2, 3, 4] := by
    simp only [lcsVector, show (4 : ℕ) ≠ 0 by decide, ↓reduceIte, hr2,
      List.flatMap_cons, List.flatMap_nil, hu1, hv1, hu2, hv2, hu3, hv3]
    simp [longestCommonSublist, lcsLen_cons_cons]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2]; decide
  · rw [h2]; decide

/-- Concrete common-forest witness on Figure 2 (`results.tex` lines 297–300): internal vertex `5`
(labeled `2`, appearing in `LCS(u_1, v_1) = [1, 2]`) lies on `ltsPath 1` as the starting vertex of
`ltsPath 2` and is a common ancestor of leaf `0` (taxon `1`) and leaf `1` (taxon `2`) in both
decoded trees `decode fig2U` and `decode fig2V`. -/
theorem fig2_common_forest :
    let u : TreeRepresentation 4 := ⟨fig2U, fig2_isTreeRepresentation.1⟩
    let v : TreeRepresentation 4 := ⟨fig2V, fig2_isTreeRepresentation.2⟩
    (decode u).nodeOfLabel 2 = ⟨5, by omega⟩ ∧
    (decode v).nodeOfLabel 2 = ⟨5, by omega⟩ ∧
    (⟨5, by omega⟩ : Fin 8) ∈ (decode u).ltsPath 1 ∧
    (⟨5, by omega⟩ : Fin 8) ∈ (decode v).ltsPath 1 ∧
    (decode u).IsAncestor ⟨5, by omega⟩ ⟨0, by omega⟩ ∧
    (decode v).IsAncestor ⟨5, by omega⟩ ⟨0, by omega⟩ ∧
    (decode u).IsAncestor ⟨5, by omega⟩ ⟨1, by omega⟩ ∧
    (decode v).IsAncestor ⟨5, by omega⟩ ⟨1, by omega⟩ := by
  intro u v
  have h2 : 2 ∈ longestCommonSublist (segment u 1) (segment v 1) := by
    have hu1 : segment u 1 = [1, 3, 2] := rfl
    have hv1 : segment v 1 = [1, 2, 3] := rfl
    rw [hu1, hv1]; simp [longestCommonSublist, lcsLen_cons_cons]
  obtain ⟨hnol_u, hnol_v, hpath_u, hpath_v, hanc_u1, hanc_v1, hanc_u2, hanc_v2⟩ :=
    prop_HOP_forest_link u v (by decide) (by decide) le_rfl (by decide) h2
  refine ⟨hnol_u, hnol_v, hpath_u, hpath_v, hanc_u1, hanc_v1, ?_, ?_⟩
  · have hm : (decode u).nodeOfLabel 2 ∈ (decode u).ltsPath 2 := by
      dsimp [PhylogeneticTree.ltsPath_def]; split_ifs <;> simp
    have ha := (isAncestor_of_mem_ltsPath (decode u) (by decide) (by decide) hm).2
    rwa [hnol_u] at ha
  · have hm : (decode v).nodeOfLabel 2 ∈ (decode v).ltsPath 2 := by
      dsimp [PhylogeneticTree.ltsPath_def]; split_ifs <;> simp
    have ha := (isAncestor_of_mem_ltsPath (decode v) (by decide) (by decide) hm).2
    rwa [hnol_v] at ha

end CommonForest

/-! ### 5. Metric, Algorithmic, and Diameter Properties (Proposition 3) -/

section HopProperties2

/-- Maximum length of a strictly increasing sublist of `s` with all entries `≥ bound`. -/
def maxIncSubseqLen (bound : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps =>
    if bound ≤ p then max (1 + maxIncSubseqLen (p + 1) ps) (maxIncSubseqLen bound ps)
    else maxIncSubseqLen bound ps

/-- Longest increasing subsequence length `|LIS(s)|` of `s : List ℕ`. -/
def lisLen (s : List ℕ) : ℕ := maxIncSubseqLen 0 s

/-- Position sequence `π(a, b)` mapping each element of `b` occurring in `a` to its index in `a`
(`Proposition 3(1)`, `results.tex` line 303). -/
def positionSeq (a b : List ℕ) : List ℕ :=
  (b.filter (fun x ↦ decide (x ∈ a))).map (fun x ↦ a.idxOf x)
private theorem le_maxIncSubseqLen : ∀ (s q : List ℕ) (bound : ℕ),
    List.Sublist q s → q.Pairwise (· < ·) → (∀ x ∈ q, bound ≤ x) →
    q.length ≤ maxIncSubseqLen bound s
  | [], _, _, hsub, _, _ => by cases hsub; simp [maxIncSubseqLen]
  | p :: ps, q, bound, hsub, hp, hbd => by
    simp only [maxIncSubseqLen]; cases hsub with
    | cons _ hsub' =>
      have hle := le_maxIncSubseqLen ps q bound hsub' hp hbd; split_ifs <;> omega
    | cons_cons _ hsub' =>
      have hp' := List.pairwise_cons.mp hp; have hbp : bound ≤ p := hbd p (List.mem_cons_self ..)
      simp only [hbp, ↓reduceIte, List.length_cons]
      have hle := le_maxIncSubseqLen ps _ (p + 1) hsub' hp'.2
        (fun x hx ↦ Nat.succ_le_of_lt (hp'.1 x hx))
      rw [Nat.add_comm 1]; exact Nat.le_trans (Nat.succ_le_succ hle) (Nat.le_max_left _ _)
private theorem exists_sublist_maxIncSubseqLen : ∀ (s : List ℕ) (bound : ℕ),
    ∃ q : List ℕ, List.Sublist q s ∧ q.Pairwise (· < ·) ∧
      (∀ x ∈ q, bound ≤ x) ∧ q.length = maxIncSubseqLen bound s
  | [], _ => ⟨[], List.nil_sublist _, List.Pairwise.nil, by simp, rfl⟩
  | p :: ps, bound => by
    simp only [maxIncSubseqLen]
    obtain ⟨q₂, hs₂, hp₂, hb₂, hl₂⟩ := exists_sublist_maxIncSubseqLen ps bound
    split_ifs with hbp
    · obtain ⟨q₁, hs₁, hp₁, hb₁, hl₁⟩ := exists_sublist_maxIncSubseqLen ps (p + 1)
      by_cases hle : maxIncSubseqLen (p + 1) ps + 1 ≤ maxIncSubseqLen bound ps
      · rw [Nat.max_eq_right (by omega)]
        exact ⟨q₂, List.sublist_cons_of_sublist p hs₂, hp₂, hb₂, hl₂⟩
      · rw [Nat.max_eq_left (by omega)]
        refine ⟨p :: q₁, hs₁.cons_cons p, List.pairwise_cons.mpr
          ⟨fun x hx ↦ Nat.lt_of_succ_le (hb₁ x hx), hp₁⟩, ?_, by simp [hl₁, Nat.add_comm]⟩
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hbp
        · exact Nat.le_trans (by omega) (hb₁ x hx')
    · exact ⟨q₂, List.sublist_cons_of_sublist p hs₂, hp₂, hb₂, hl₂⟩

/-- **Proposition 3(1) (`\label{prop:HOP_properties2}`, `results.tex` line 303)**:
for duplicate-free segments `a, b`, `|LCS(a, b)| = |LIS(π(a, b))|`. -/
theorem lcsLen_eq_lisLen_positionSeq {a b : List ℕ} (ha : a.Nodup) (hb : b.Nodup) :
    lcsLen a b = lisLen (positionSeq a b) := by
  refine Nat.le_antisymm ?_ ?_
  · obtain ⟨c, hca, hcb, hcl⟩ := exists_sublist_lcsLen a b
    have hcf : List.Sublist c (b.filter (fun x ↦ decide (x ∈ a))) := by
      have hf := hcb.filter (fun x ↦ decide (x ∈ a))
      rwa [List.filter_eq_self.mpr (fun x hx ↦ decide_eq_true (hca.subset hx))] at hf
    have hpw : (c.map (fun x ↦ a.idxOf x)).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij
      simp only [List.length_map] at hi hj; simp only [List.getElem_map]
      have hlt_c : c.idxOf c[i] < c.idxOf c[j] := by
        rw [(hca.nodup ha).idxOf_getElem, (hca.nodup ha).idxOf_getElem]; exact hij
      exact sublist_idxOf_lt hca ha (List.getElem_mem hi) (List.getElem_mem hj) hlt_c
    rw [← hcl, ← List.length_map (f := fun x ↦ a.idxOf x)]
    exact le_maxIncSubseqLen (positionSeq a b) _ 0 (hcf.map _) hpw (fun _ _ ↦ Nat.zero_le _)
  · obtain ⟨q, hqs, hpq, _, hql⟩ := exists_sublist_maxIncSubseqLen (positionSeq a b) 0
    obtain ⟨c, hcf, rfl⟩ := List.sublist_map_iff.mp hqs
    have hcb : List.Sublist c b := List.Sublist.trans hcf List.filter_sublist
    have hca : List.Sublist c a := by
      refine sublist_of_nodup_mem_of_idxOf_lt (hcb.nodup hb)
        (fun x hx ↦ decide_eq_true_eq.mp (List.mem_filter.mp (hcf.subset hx)).2)
        (fun x y hx hy hlt ↦ ?_)
      have hget := List.pairwise_iff_getElem.mp hpq (c.idxOf x) (c.idxOf y)
        (by simp [List.idxOf_lt_length_of_mem hx]) (by simp [List.idxOf_lt_length_of_mem hy]) hlt
      simpa using hget
    dsimp [lisLen]; rw [← hql, List.length_map]; exact le_lcsLen_of_sublist hca hcb

/-- Auxiliary comparison counter for patience sorting maintaining `k` pile tops. -/
def patienceStepsAux : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, _ :: xs => Nat.clog 2 (k + 1) + patienceStepsAux (k + 1) xs

/-- Total binary-search comparisons performed by patience sorting on `s`
(`Proposition 3(1)`, `results.tex` line 304). -/
def patienceSteps (s : List ℕ) : ℕ := patienceStepsAux 0 s
theorem patienceSteps_le (s : List ℕ) :
    patienceSteps s ≤ s.length * (Nat.clog 2 (s.length + 1) + 1) := by
  suffices h : ∀ k t, patienceStepsAux k t ≤ t.length * (Nat.clog 2 (k + t.length + 1) + 1) by
    simpa [patienceSteps] using h 0 s
  intro k t; induction t generalizing k with
  | nil => simp [patienceStepsAux]
  | cons x xs ih =>
    simp only [patienceStepsAux, List.length_cons]
    have h1 := Nat.clog_mono_right 2 (show k + 1 ≤ k + (xs.length + 1) + 1 by omega)
    have h2 := ih (k + 1); have h3 : k + 1 + xs.length + 1 = k + (xs.length + 1) + 1 := by omega
    rw [h3] at h2; nlinarith

/-- **Proposition 3(1) (`\label{prop:HOP_properties2}`, `results.tex` lines 304, 311)**:
HOP similarity equals the sum of LIS lengths of the per-segment position sequences. -/
theorem hopSim_eq_sum_lisLen {n : ℕ} (u v : TreeRepresentation n) :
    hopSim u v =
      ∑ i ∈ Finset.Icc 1 (max 1 (n - 1)), lisLen (positionSeq (segment u i) (segment v i)) := by
  change ∑ i ∈ Finset.Icc 1 (max 1 (n - 1)), lcsLen (segment u i) (segment v i) = _
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
  exact lcsLen_eq_lisLen_positionSeq (segment_nodup u hi1 hi2) (segment_nodup v hi1 hi2)

/-- **Proposition 3(1) total comparison bound (`results.tex` lines 304, 311)**:
patience sorting across all `max 1 (n - 1)` segments performs at most `n * (clog 2 (n + 1) + 1)`
binary-search comparisons. -/
theorem total_patienceSteps_le {n : ℕ} (u v : TreeRepresentation n) :
    ∑ i ∈ Finset.Icc 1 (max 1 (n - 1)), patienceSteps (positionSeq (segment u i) (segment v i)) ≤
      n * (Nat.clog 2 (n + 1) + 1) := by
  have hsum_v := sum_segment_length_eq v
  have hterm : ∀ i ∈ Finset.Icc 1 (max 1 (n - 1)),
      patienceSteps (positionSeq (segment u i) (segment v i)) ≤
        (segment v i).length * (Nat.clog 2 (n + 1) + 1) := by
    intro i hi
    set s := positionSeq (segment u i) (segment v i)
    have hslen : s.length ≤ (segment v i).length := by
      dsimp [s, positionSeq]; rw [List.length_map]; exact List.length_filter_le _ _
    have hvlen : (segment v i).length ≤ n :=
      (Finset.single_le_sum (f := fun j ↦ (segment v j).length)
        (fun _ _ ↦ Nat.zero_le _) hi).trans_eq hsum_v
    have hclog : Nat.clog 2 (s.length + 1) + 1 ≤ Nat.clog 2 (n + 1) + 1 := by
      have := Nat.clog_mono_right 2 (show s.length + 1 ≤ n + 1 by omega); omega
    exact Nat.le_trans (patienceSteps_le s) (Nat.mul_le_mul hslen hclog)
  have hmul : ∀ (S : Finset ℕ) (f : ℕ → ℕ) (c : ℕ),
      (∑ i ∈ S, f i * c) = (∑ i ∈ S, f i) * c := by
    intro S f c; classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih => simp [Finset.sum_insert ha, ih, Nat.add_mul]
  calc
    ∑ i ∈ Finset.Icc 1 (max 1 (n - 1)), patienceSteps (positionSeq (segment u i) (segment v i))
      ≤ ∑ i ∈ Finset.Icc 1 (max 1 (n - 1)), (segment v i).length * (Nat.clog 2 (n + 1) + 1) :=
      Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.Icc 1 (max 1 (n - 1)), (segment v i).length) * (Nat.clog 2 (n + 1) + 1) :=
      hmul _ _ _
    _ = n * (Nat.clog 2 (n + 1) + 1) := by rw [hsum_v]

/-- **Proposition 3(2) lower similarity bound**: for `2 ≤ n`, `Sim_HOP(u, v) ≥ 2` since `[1, 2]`
is a common sublist of `u_1` and `v_1`. -/
theorem two_le_hopSim {n : ℕ} (hn : 2 ≤ n) (u v : TreeRepresentation n) : 2 ≤ hopSim u v := by
  have h1 : 1 ∈ Finset.Icc 1 (max 1 (n - 1)) := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 _⟩
  have hle : lcsLen (segment u 1) (segment v 1) ≤ hopSim u v :=
    Finset.single_le_sum (f := fun i ↦ lcsLen (segment u i) (segment v i))
      (fun _ _ ↦ Nat.zero_le _) h1
  have h2 :=
    le_lcsLen_of_sublist (one_two_sublist_segment_one hn u) (one_two_sublist_segment_one hn v)
  simp only [List.length_cons, List.length_nil] at h2; omega

/-- **Proposition 3(2) sharp diameter upper bound**: for `2 ≤ n`, `d_HOP(u, v) ≤ n - 2`. -/
theorem hopDist_le_sub_two {n : ℕ} (hn : 2 ≤ n) (u v : TreeRepresentation n) :
    hopDist u v ≤ n - 2 := by rw [hopDist_eq_sub_hopSim]; have := two_le_hopSim hn u v; omega
theorem hopDist_le_sub_one {n : ℕ} (u v : TreeRepresentation n) : hopDist u v ≤ n - 1 := by
  by_cases hn2 : 2 ≤ n
  · have := hopDist_le_sub_two hn2 u v; omega
  · have hn := u.pos_of_nonempty; have hn1 : n = 1 := by omega
    subst hn1; have hle := Finset.single_le_sum (f := fun i ↦ lcsLen (segment u i) (segment v i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 0⟩)
    have h1m := le_lcsLen_of_sublist (List.singleton_sublist.mpr (one_mem_segment_one u))
      (List.singleton_sublist.mpr (one_mem_segment_one v))
    simp only [List.length_singleton] at h1m
    rw [hopDist_eq_sub_hopSim]
    have hsim_eq : hopSim u v = lcsLen (segment u 1) (segment v 1) := by
      rw [hopSim_def, hopSimList_def, show max 1 (1 - 1) = 1 by decide,
        Finset.Icc_self, Finset.sum_singleton]
      simp only [segment_def]
    omega

/-- Disproof of the stated diameter `n` in `results.tex` lines 175, 306: for every `1 ≤ n`,
`d_HOP(u, v) < n`. -/
theorem hopDist_lt_of_pos {n : ℕ} (hn : 1 ≤ n) (u v : TreeRepresentation n) :
    hopDist u v < n := by have := hopDist_le_sub_one u v; omega

/-- Left antipodal vector `[1, 2, ..., n, 1, 2, ..., n]` realizing diameter `n - 2` (`2 ≤ n`). -/
def diamLeftVec (n : ℕ) : List ℕ := List.range' 1 n ++ List.range' 1 n

/-- Right antipodal vector `[1, 2, 1, 3, 2, ..., n, n - 1, n]` realizing diameter `n - 2`
(`2 ≤ n`). -/
def diamRightVec (n : ℕ) : List ℕ :=
  [1, 2, 1] ++ (List.range' 2 (n - 2)).flatMap (fun i ↦ [i + 1, i]) ++ [n]
private theorem flatMap_pair_length (a m : ℕ) :
    ((List.range' a m).flatMap (fun i ↦ [i + 1, i])).length = 2 * m := by
  induction m generalizing a with | zero => simp | succ m ih => simp [List.range'_succ, ih]; omega
private theorem flatMap_pair_count (a m x : ℕ) :
    ((List.range' a m).flatMap (fun i ↦ [i + 1, i])).count x =
      (if a ≤ x ∧ x < a + m then 1 else 0) + (if a + 1 ≤ x ∧ x ≤ a + m then 1 else 0) := by
  induction m generalizing a with | zero => simp; split_ifs <;> omega | succ m ih =>
    simp only [List.range'_succ, List.flatMap_cons, List.count_append, List.count_cons,
      List.count_nil, beq_iff_eq, ih]; split_ifs <;> omega
private theorem flatMap_pair_getElem : ∀ (a m k : ℕ) (hk : k < m),
    ((List.range' a m).flatMap (fun i ↦ [i + 1, i]))[2 * k]'(by rw [flatMap_pair_length]; omega) =
      a + k + 1 ∧
    ((List.range' a m).flatMap (fun i ↦ [i + 1, i]))[2 * k + 1]'(by
      rw [flatMap_pair_length]; omega) = a + k
  | _, 0, _, hk => by omega
  | a, m + 1, 0, _ => by simp [List.range'_succ]
  | a, m + 1, k + 1, hk => by
    simp only [List.range'_succ, List.flatMap_cons, List.cons_append, List.nil_append,
      show 2 * (k + 1) = (2 * k) + 2 by omega, List.getElem_cons_succ]
    obtain ⟨ih1, ih2⟩ := flatMap_pair_getElem (a + 1) m k (by omega); exact ⟨by omega, by omega⟩
private theorem diamLeft_spec {n : ℕ} (hn : 2 ≤ n) :
    IsTreeRepresentation n (diamLeftVec n) ∧
      (∀ i, 1 ≤ i → i ≤ n → firstIdx (diamLeftVec n) i = i - 1 ∧
        secondIdx (diamLeftVec n) i = n + i - 1) := by
  have hlen : (diamLeftVec n).length = 2 * n := by simp [diamLeftVec]; omega
  refine isTreeRepresentation_of_idx (diamLeftVec n) (fun i ↦ i - 1) (fun i ↦ n + i - 1)
    hlen ?_ ?_ ?_ (fun i _ _ ↦ by omega) (fun i _ _ ↦ by omega)
  · intro i hi1 hin; have hm : i ∈ List.range' 1 n := by rw [List.mem_range'_1]; omega
    simp [diamLeftVec, List.count_append, List.count_eq_one_of_mem List.nodup_range' hm]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp [diamLeftVec, List.range'_succ]
  · intro i hi1 hin
    have hi_lt : i - 1 < (List.range' 1 n).length := by simp; omega
    have hni_ge : (List.range' 1 n).length ≤ n + i - 1 := by simp; omega
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · simp only [diamLeftVec, List.getElem_append_left hi_lt, List.getElem_range']; omega
    · simp only [diamLeftVec, List.getElem_append_right hni_ge, List.length_range',
        List.getElem_range']; omega
theorem isTreeRepresentation_diamLeftVec {n : ℕ} (hn : 2 ≤ n) :
    IsTreeRepresentation n (diamLeftVec n) := (diamLeft_spec hn).1
private theorem diamRight_spec {n : ℕ} (hn : 2 ≤ n) :
    IsTreeRepresentation n (diamRightVec n) ∧
      (∀ i, 1 ≤ i → i ≤ n →
        firstIdx (diamRightVec n) i = (if i ≤ 1 then 0 else 2 * i - 3) ∧
        secondIdx (diamRightVec n) i =
          (if i ≤ 1 then 2 else if i < n then 2 * i else 2 * n - 1)) := by
  have _ := hn
  set mid := (List.range' 2 (n - 2)).flatMap (fun i ↦ [i + 1, i])
  have hmlen : mid.length = 2 * n - 4 := by dsimp [mid]; rw [flatMap_pair_length]; omega
  have hpre_len : ([1, 2, 1] ++ mid).length = 2 * n - 1 := by simp [hmlen]; omega
  have hv_eq : diamRightVec n = ([1, 2, 1] ++ mid) ++ [n] := rfl
  have hvlen : (diamRightVec n).length = 2 * n := by simp [hv_eq, hmlen]; omega
  have h2m : 2 + (n - 2) = n := by omega
  have hmid_fst : ∀ k, 2 ≤ k → k ≤ n → 3 ≤ n →
      ∀ hk : 2 * k - 3 < ([1, 2, 1] ++ mid).length, ([1, 2, 1] ++ mid)[2 * k - 3]'hk = k := by
    intro k hk2 hkn hn3 hk; by_cases hk2' : k = 2
    · subst k; simp
    · obtain ⟨hg1, _⟩ := flatMap_pair_getElem 2 (n - 2) (k - 3) (by omega)
      simp only [show 2 * k - 3 = 3 + 2 * (k - 3) by omega]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
      exact hg1.trans (by omega)
  refine isTreeRepresentation_of_idx (diamRightVec n)
    (fun i ↦ if i ≤ 1 then 0 else 2 * i - 3)
    (fun i ↦ if i ≤ 1 then 2 else if i < n then 2 * i else 2 * n - 1)
    hvlen ?_ (by simp [hv_eq]) ?_
    (fun i _ _ ↦ by split_ifs <;> omega) (fun i _ _ ↦ by split_ifs <;> omega)
  · intro i hi1 hin
    have hn2_sub : n - 2 + 2 = n := by omega
    simp only [hv_eq, List.count_append, List.count_cons, List.count_nil, mid, flatMap_pair_count,
      h2m, beq_iff_eq]; split_ifs <;> omega
  · intro i hi1 hin
    have hfi : (if i ≤ 1 then 0 else 2 * i - 3) < (diamRightVec n).length := by
      rw [hvlen]; split_ifs <;> omega
    have hsi : (if i ≤ 1 then 2 else if i < n then 2 * i else 2 * n - 1) <
        (diamRightVec n).length := by
      rw [hvlen]; split_ifs <;> omega
    refine ⟨hfi, hsi, ?_⟩
    by_cases hi1' : i ≤ 1
    · have : i = 1 := by omega
      subst i; simp only [le_rfl, ↓reduceIte]
      exact ⟨by omega, by simp [hv_eq], by simp [hv_eq]⟩
    · by_cases hin' : i < n
      · simp only [hi1', hin', ↓reduceIte]
        obtain ⟨_, hg2⟩ := flatMap_pair_getElem 2 (n - 2) (i - 2) (by omega)
        refine ⟨by omega, ?_, ?_⟩
        · simp only [hv_eq]; rw [List.getElem_append_left (by simp [hmlen]; omega)]
          exact hmid_fst i (by omega) hin (by omega) _
        · simp only [hv_eq]; rw [List.getElem_append_left (by simp [hmlen]; omega)]
          simp only [show 2 * i = 3 + (2 * (i - 2) + 1) by omega]
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
          dsimp [mid]; rw [hg2]; omega
      · have : i = n := by omega
        subst i; simp only [hi1', lt_irrefl, ↓reduceIte]; refine ⟨by omega, ?_, ?_⟩
        · by_cases hn2 : n = 2
          · subst n; simp [hv_eq]
          · simp only [hv_eq]; rw [List.getElem_append_left (by simp [hmlen]; omega)]
            exact hmid_fst n (by omega) le_rfl (by omega) _
        · simp only [hv_eq]; rw [List.getElem_append_right (by simp [hmlen]; omega)]; simp [hmlen]
theorem isTreeRepresentation_diamRightVec {n : ℕ} (hn : 2 ≤ n) :
    IsTreeRepresentation n (diamRightVec n) := (diamRight_spec hn).1

/-- Left antipodal tree representation realizing diameter `n - 2` (`2 ≤ n`). -/
def diamLeft (n : ℕ) (hn : 2 ≤ n) : TreeRepresentation n :=
  ⟨diamLeftVec n, isTreeRepresentation_diamLeftVec hn⟩

/-- Right antipodal tree representation realizing diameter `n - 2` (`2 ≤ n`). -/
def diamRight (n : ℕ) (hn : 2 ≤ n) : TreeRepresentation n :=
  ⟨diamRightVec n, isTreeRepresentation_diamRightVec hn⟩

/-- **Proposition 3(2) sharpness**: `d_HOP(diamLeft n, diamRight n) = n - 2` for all `2 ≤ n`. -/
theorem hopDist_diamLeft_diamRight {n : ℕ} (hn : 2 ≤ n) :
    hopDist (diamLeft n hn) (diamRight n hn) = n - 2 := by
  refine Nat.le_antisymm (hopDist_le_sub_two hn _ _) ?_
  rw [hopDist_eq_sub_hopSim]; suffices hsim : hopSim (diamLeft n hn) (diamRight n hn) ≤ 2 by omega
  rw [hopSim_of_two_le hn]
  have hseg_r1 : segment (diamRight n hn) 1 = [1, 2] := by
    have hs1 := ((diamRight_spec hn).2 1 le_rfl (by omega)).2
    simp only [le_rfl, ↓reduceIte] at hs1
    rw [segment_def, segmentList_def]; dsimp only [diamRight]; simp only [hs1]; rfl
  have hseg_l_nil : ∀ i, 2 ≤ i → i ≤ n - 1 → segment (diamLeft n hn) i = [] := fun i hi2 hin1 ↦ by
    have hs1 := ((diamLeft_spec hn).2 (i - 1) (by omega) (by omega)).2
    have hsi := ((diamLeft_spec hn).2 i (by omega) (by omega)).2
    have hnot1 : ¬(i ≤ 1) := by omega
    rw [segment_def, segmentList_def]; dsimp only [diamLeft]
    simp only [hnot1, ↓reduceIte, hs1, hsi]
    exact List.take_eq_nil_iff.mpr (Or.inl (by omega))
  have hsplit : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hrest : ∑ i ∈ Finset.Icc 2 (n - 1),
      lcsLen (segment (diamLeft n hn) i) (segment (diamRight n hn) i) = 0 :=
    Finset.sum_eq_zero (fun i hi ↦ by
      have hi' := Finset.mem_Icc.mp hi; rw [hseg_l_nil i hi'.1 hi'.2]; simp)
  rw [hrest, Nat.add_zero, hseg_r1]; exact lcsLen_le_right _ [1, 2]
theorem hopDist_self {n : ℕ} (u : TreeRepresentation n) : hopDist u u = 0 :=
  Nat.eq_zero_of_le_zero (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ (IsHopChain.refl u))
theorem hopDist_comm {n : ℕ} (u v : TreeRepresentation n) : hopDist u v = hopDist v u := by
  rw [hopDist_eq_sub_hopSim, hopDist_eq_sub_hopSim]; dsimp [hopSim_def, hopSimList_def]
  congr 1; exact Finset.sum_congr rfl (fun i _ ↦ lcsLen_comm _ _)
theorem hopDist_triangle {n : ℕ} (u w v : TreeRepresentation n) :
    hopDist u v ≤ hopDist u w + hopDist w v :=
  csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩
    ((hopDist_eq_sub_hopSim u w ▸ isHopChain_sub_hopSim u w).trans
      (hopDist_eq_sub_hopSim w v ▸ isHopChain_sub_hopSim w v))
theorem eq_of_hopDist_eq_zero {n : ℕ} {u v : TreeRepresentation n} (h : hopDist u v = 0) :
    u = v := by
  rw [hopDist_eq_sub_hopSim] at h
  exact eq_of_hopSim_eq_numTaxa (Nat.le_antisymm (hopSim_le_numTaxa u v) (by omega))

/-- **Proposition 3(3) (`\label{prop:HOP_properties2}`, `results.tex` line 308)**:
the HOP distance defines a metric space on `TreeRepresentation n`. -/
noncomputable instance instMetricSpaceTreeRepresentation (n : ℕ) :
    MetricSpace (TreeRepresentation n) where
  dist u v := (hopDist u v : ℝ)
  dist_self u := by simp [hopDist_self]
  dist_comm u v := by simp [hopDist_comm]
  dist_triangle u w v := by exact_mod_cast hopDist_triangle u w v
  edist_dist u v := by simp [ENNReal.ofReal_eq_coe_nnreal]
  eq_of_dist_eq_zero h := eq_of_hopDist_eq_zero (by exact_mod_cast h)

private theorem erase_eq_eraseIdx_of_idxOf : ∀ (l : List ℕ) {x j : ℕ},
    l.idxOf x = j → l.erase x = l.eraseIdx j
  | [], _, _, hj => by simp at hj; simp [← hj]
  | a :: t, x, j, hj => by
    simp only [List.idxOf_cons] at hj
    by_cases hax : a = x
    · subst hax; simp only [beq_self_eq_true, ↓reduceIte] at hj; subst hj; simp
    · have hbeq : (a == x) = false := beq_eq_false_iff_ne.mpr hax
      rw [hbeq] at hj; dsimp at hj; subst hj
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.eraseIdx_cons_succ,
        erase_eq_eraseIdx_of_idxOf t rfl]

private theorem insertIdx_eq_take_drop : ∀ (l : List ℕ) (p x : ℕ),
    p ≤ l.length → l.insertIdx p x = l.take p ++ [x] ++ l.drop p
  | l, 0, x, _ => by simp
  | [], _ + 1, _, hp => by simp at hp
  | a :: t, p + 1, x, hp => by
    simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rw [insertIdx_eq_take_drop t p x (by simp at hp; omega)]

/-- Adjacency in `hopGraph n` coincides with `u ≠ v ∧ HopStep u v`. -/
theorem hopAdj_iff_ne_and_hopStep {n : ℕ} (u v : TreeRepresentation n) :
    (hopGraph n).Adj u v ↔ u ≠ v ∧ HopStep u v := by
  rw [hopGraph_def]; dsimp only; rw [hopAdj_def, hopStep_def]
  refine ⟨fun ⟨hne, j, k, hval, hv⟩ ↦ ⟨hne, ?_⟩,
    fun ⟨hne, x, hx2, hxn, p, hp1, hps, hv⟩ ↦ ⟨hne, ?_⟩⟩
  · obtain ⟨hj, hj1, hocc, hk1, hk2⟩ := isValidHop_iff.mp hval
    set x := u.1[j]'hj
    obtain ⟨hx1, hxn⟩ := (u.mem_iff).mp (List.getElem_mem hj)
    have hfj : firstIdx u.1 x = j := by
      rw [occAt_def, List.getElem?_eq_getElem hj] at hocc; dsimp only at hocc
      split_ifs at hocc with hf hs <;> simp at hocc; exact hf
    have hx2 : 2 ≤ x := by
      by_contra hlt; have hx1_eq : x = 1 := by omega
      have hf1 := u.firstIdx_one; rw [← hx1_eq, hfj] at hf1; omega
    have hj_lt : j < secondIdx u.1 (x - 1) := by
      rw [← hfj]; exact u.firstIdx_lt_secondIdx_pred hx2 hxn
    set p := hopTargetPos j k
    have hp_bounds : 1 ≤ p ∧ p < secondIdx u.1 (x - 1) := by
      dsimp only [p]; rw [hopTargetPos_def]; split_ifs <;> omega
    refine ⟨x, hx2, hxn, p, hp_bounds.1, hp_bounds.2, ?_⟩
    have hs_lt : secondIdx u.1 (x - 1) < u.1.length :=
      secondIdx_lt_length_of_two_le_count (by rw [u.count_eq_two (by omega) (by omega)])
    have hp_lt : p < u.1.length := Nat.lt_trans hp_bounds.2 hs_lt
    have hv1 : v.1 = hopMove u.1 j k := by
      rw [← hv, TreeRepresentation.hop_def]
    rw [hv1, hopMove_eq_of_lt hj, erase_eq_eraseIdx_of_idxOf u.1 (firstIdx_def u.1 x ▸ hfj),
      insertIdx_eq_take_drop _ _ _ (by rw [List.length_eraseIdx_of_lt hj]; omega)]
  · have hx_mem : x ∈ u.1 := (u.mem_iff).mpr ⟨by omega, hxn⟩
    set j := firstIdx u.1 x
    have hj : j < u.1.length := firstIdx_lt_length hx_mem
    have hget_j : u.1[j]'hj = x := getElem_firstIdx hx_mem
    have hj1 : 1 ≤ j := by
      by_contra hj0; have hj_eq : j = 0 := by omega
      have h0 := u.getElem_zero
      have hget0 : u.1[0]'(by rw [u.length_eq]; have := u.pos_of_nonempty; omega) = x := by
        simpa only [hj_eq] using hget_j
      omega
    have hocc : occAt u.1 j = 1 := occAt_firstIdx hx_mem
    set k := if p ≤ j then p else p + 1
    have hp_eq : hopTargetPos j k = p := by
      dsimp only [k]; rw [hopTargetPos_def]; split_ifs <;> omega
    have hval : IsValidHop u.1 j k := by
      rw [isValidHop_iff]
      refine ⟨hj, hj1, hocc, ?_, ?_⟩
      · dsimp only [k]; split_ifs <;> omega
      · rw [hget_j]; dsimp only [k]; split_ifs <;> omega
    refine ⟨j, k, hval, TreeRepresentation.ext ?_⟩
    have hs_lt : secondIdx u.1 (x - 1) < u.1.length :=
      secondIdx_lt_length_of_two_le_count (by rw [u.count_eq_two (by omega) (by omega)])
    have hp_lt : p < u.1.length := Nat.lt_trans hps hs_lt
    change hopMove u.1 j k = v.1
    rw [hopMove_eq_of_lt hj, hp_eq, hget_j, hv,
      erase_eq_eraseIdx_of_idxOf u.1 (x := x) (j := j) rfl,
      insertIdx_eq_take_drop _ _ _ (by rw [List.length_eraseIdx_of_lt hj]; omega)]

/-- `hopDist u v` agrees with the shortest-path distance `(hopGraph n).dist u v`
(`results.tex` lines 246, 254). -/
theorem hopDist_eq_hopGraph_dist {n : ℕ} (u v : TreeRepresentation n) :
    hopDist u v = (hopGraph n).dist u v := by
  have hconn := hopGraph_connected u.pos_of_nonempty
  let rec hwalk_chain : ∀ {a b : TreeRepresentation n} (w : (hopGraph n).Walk a b),
      IsHopChain w.length a b
    | _, _, .nil => IsHopChain.refl _
    | _, _, .cons hadj w' =>
      IsHopChain.step ((hopAdj_iff_ne_and_hopStep _ _).mp hadj).2 (hwalk_chain w')
  obtain ⟨w_min, hw_min⟩ := hconn.exists_walk_length_eq_dist u v
  have hchain_min : IsHopChain ((hopGraph n).dist u v) u v := hw_min ▸ hwalk_chain w_min
  rw [hopDist_def]
  refine Nat.le_antisymm (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ hchain_min) ?_
  refine le_csInf ⟨(hopGraph n).dist u v, hchain_min⟩ (fun k hk ↦ ?_)
  clear w_min hw_min hchain_min
  induction hk with
  | refl a => simp
  | step hs _ ih =>
    rename_i m u' w' v' _
    have hih : (hopGraph n).dist w' v' ≤ m := ih
    by_cases huw : u' = w'
    · subst huw; omega
    · have hadj : (hopGraph n).Adj u' w' := (hopAdj_iff_ne_and_hopStep u' w').mpr ⟨huw, hs⟩
      have htri := hconn.dist_triangle (u := u') (v := w') (w := v')
      have h1 : (hopGraph n).dist u' w' ≤ 1 := SimpleGraph.dist_le hadj.toWalk
      omega

end HopProperties2

/-! ### 6. Generalized mHOP Distance (Definition 6) -/

section GeneralizedHopDistance

/-- List-level HOP distance `d_HOP(u, v)` agreeing with `hopDist` on `TreeRepresentation n`. -/
def hopDistList (n : ℕ) (u v : List ℕ) : ℕ := if u = v then 0 else n - hopSimList n u v
theorem hopDist_eq_hopDistList {n : ℕ} (u v : TreeRepresentation n) :
    hopDist u v = hopDistList n u.1 v.1 := by
  dsimp [hopDistList]; split_ifs with huv
  · have : u = v := TreeRepresentation.ext huv; subst this; exact hopDist_self u
  · exact hopDist_eq_sub_hopSim u v

/-- Generalized HOP distance `d_{mHOP}(T_1, T_2)` (`Definition 6`,
`results.tex` lines 334–337), minimized over all taxon relabelings `σ : Equiv.Perm (Fin n)`. -/
noncomputable def mHOPDist (n : ℕ) (T₁ T₂ : PhylogeneticTree n) : ℕ :=
  sInf {d : ℕ | ∃ σ : Equiv.Perm (Fin n),
    d = hopDistList n (PhylogeneticTree.relabelTaxa σ T₁).encodeVec
      (PhylogeneticTree.relabelTaxa σ T₂).encodeVec}
theorem mHOPDist_self (n : ℕ) (T : PhylogeneticTree n) : mHOPDist n T T = 0 :=
  Nat.eq_zero_of_le_zero
    (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨Equiv.refl _, by simp [hopDistList]⟩)
theorem mHOPDist_comm (n : ℕ) (T₁ T₂ : PhylogeneticTree n) :
    mHOPDist n T₁ T₂ = mHOPDist n T₂ T₁ := by
  have hcomm : ∀ u v, hopDistList n u v = hopDistList n v u := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; rfl
    · have hvu : v ≠ u := Ne.symm huv
      simp only [hopDistList, hopSimList_def, huv, hvu, ↓reduceIte]
      congr 1; exact Finset.sum_congr rfl (fun i _ ↦ lcsLen_comm _ _)
  refine congrArg sInf (Set.ext fun d ↦ ?_); simp [hcomm]
theorem mHOPDist_le_numTaxa (n : ℕ) (T₁ T₂ : PhylogeneticTree n) : mHOPDist n T₁ T₂ ≤ n :=
  Nat.le_trans (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨Equiv.refl _, rfl⟩)
    (by dsimp [hopDistList]; split_ifs <;> omega)

end GeneralizedHopDistance
end Papers.arxiv_2405_07110
