module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyam Guragain, Ravi Srivastava, "$k$-edge
   geodetic graphs", arXiv:2408.05519, https://arxiv.org/abs/2408.05519. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2408_05519.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Path and Cycle Families for $k$-Edge Geodeticity (`arXiv:2408.05519`)

Exact edge geodetic dimensions and maximum geodesic generator numbers for paths, even cycles, and
odd cycles, built using standard Lean axioms on `Papers.arxiv_2408_05519.Defs`.

## Main declarations

* `pathGraph_dist_eq`: exact distance formula `|(u : ℤ) - v|` in `pathGraph m`.
* `isExactEdgeGeodetic_pathGraph_add_one`, `geodesicGenNum_pathGraph_add_one`,
  `maxGeodesicGenNum_pathGraph_add_one`: `pathGraph (n + 1)` is $[n]$-edge geodetic with
  $|\mathrm{gen}(P_{n+1})| = 1$ for $n \ge 1$.
* `isExactEdgeGeodetic_pathGraph`, `geodesicGenNum_pathGraph`, `maxGeodesicGenNum_pathGraph`:
  $n$-vertex path corollaries for `n ≥ 2`.
* `cycleGraph_dist_eq`: exact distance formula in `cycleGraph (m + 2)`.
* `isExactEdgeGeodetic_cycleGraph_two_mul`, `geodesicGenNum_cycleGraph_two_mul`,
  `maxGeodesicGenNum_cycleGraph_two_mul`: $C_{2n}$ is $[n]$-edge geodetic with
  $|\mathrm{gen}(C_{2n})| = 2$ for $n \ge 2$.
* `isExactEdgeGeodetic_cycleGraph_two`, `geodesicGenNum_cycleGraph_two`,
  `maxGeodesicGenNum_cycleGraph_two`: the degenerate `cycleGraph 2` ($K_2$) case.
* `isExactEdgeGeodetic_cycleGraph_two_mul_add_one`,
  `geodesicGenNum_cycleGraph_two_mul_add_one`, `maxGeodesicGenNum_cycleGraph_two_mul_add_one`:
  $C_{2n+1}$ is $[n]$-edge geodetic with $|\mathrm{gen}(C_{2n+1})| = 3$ for $n \ge 1$.

## Source correspondence

* `main.tex` (`arXiv:2408.05519`):
  * Lines 99–101 ($C_{2n}$ is $[n]$-edge geodetic with $|\mathrm{gen}(C_{2n})| = 2$).
  * Lines 102–104 (path $P_n$ has exact edge geodetic dimension with generator number `1`).
  * Lines 105–107 ($C_{2n+1}$ is $[n]$-edge geodetic with $|\mathrm{gen}(C_{2n+1})| = 3$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_05519

open SimpleGraph

/-! ### 1. Path Graphs `pathGraph (n + 1)` and `pathGraph n` -/

section Paths

private lemma natAbs_sub_le_length_pathGraph {m : ℕ} {u v : Fin m}
    (w : (pathGraph m).Walk u v) : Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    rw [pathGraph_adj] at hab
    have hstep : Int.natAbs ((a : ℤ) - (b : ℤ)) = 1 := by
      rcases hab with h | h <;> omega
    have htri : Int.natAbs ((a : ℤ) - (c : ℤ)) ≤
        Int.natAbs ((a : ℤ) - (b : ℤ)) + Int.natAbs ((b : ℤ) - (c : ℤ)) := by
      omega
    rw [Walk.length_cons]
    omega

private def pathAscWalk (m a k : ℕ) (h : a + k < m) :
    (pathGraph m).Walk ⟨a, by omega⟩ ⟨a + k, h⟩ :=
  match k with
  | 0 => Walk.nil
  | k + 1 =>
    have h1 : a + 1 < m := by omega
    have hadj : (pathGraph m).Adj ⟨a, by omega⟩ ⟨a + 1, h1⟩ := by
      rw [pathGraph_adj]
      left
      rfl
    Walk.cons hadj ((pathAscWalk m (a + 1) k (by omega)).copy rfl (by ext; simp; omega))

private lemma length_pathAscWalk (m a k : ℕ) (h : a + k < m) :
    (pathAscWalk m a k h).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [pathAscWalk, Walk.length_cons, Walk.length_copy]
    exact congrArg Nat.succ (ih (a + 1) (by omega))

private lemma mem_edges_pathAscWalk_of_lt {m a k i : ℕ} (h : a + k < m) (hi : a ≤ i)
    (hik : i < a + k) :
    s((⟨i, by omega⟩ : Fin m), ⟨i + 1, by omega⟩) ∈ (pathAscWalk m a k h).edges := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    simp only [pathAscWalk, Walk.edges_cons, List.mem_cons]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · left
      rfl
    · right
      have hmem := ih (a := a + 1) (by omega) hlt (by omega)
      simpa [Walk.edges_copy] using hmem

/-- Exact distance in `pathGraph m`: `(pathGraph m).dist u v = Int.natAbs ((u : ℤ) - (v : ℤ))`. -/
theorem pathGraph_dist_eq {m : ℕ} (u v : Fin m) :
    (pathGraph m).dist u v = Int.natAbs ((u : ℤ) - (v : ℤ)) := by
  apply le_antisymm
  · rcases le_total u.val v.val with huv | hvu
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le huv
      have hbd : u.val + k < m := by omega
      have hle : (pathGraph m).dist u v ≤ (pathAscWalk m u.val k hbd).length := by
        convert dist_le (pathAscWalk m u.val k hbd) using 2
        exact Fin.ext hk
      rw [length_pathAscWalk] at hle
      omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hvu
      have hbd : v.val + k < m := by omega
      have hle : (pathGraph m).dist v u ≤ (pathAscWalk m v.val k hbd).length := by
        convert dist_le (pathAscWalk m v.val k hbd) using 2
        exact Fin.ext hk
      rw [length_pathAscWalk, dist_comm] at hle
      omega
  · obtain ⟨w, hw⟩ := (preconnected_pathGraph m u v).exists_walk_length_eq_dist
    exact (natAbs_sub_le_length_pathGraph w).trans_eq hw

private lemma pathAscWalk_full_isKGeodesic (n : ℕ) :
    IsKGeodesic (pathAscWalk (n + 1) 0 n (by omega)) n := by
  rw [isKGeodesic_iff]
  refine ⟨?_, length_pathAscWalk (n + 1) 0 n (by omega)⟩
  rw [Walk.isGeodesic_iff, length_pathAscWalk, pathGraph_dist_eq]
  simp

private lemma mem_edges_pathAscWalk_full (n : ℕ) {e : Sym2 (Fin (n + 1))}
    (he : e ∈ (pathGraph (n + 1)).edgeSet) :
    e ∈ (pathAscWalk (n + 1) 0 n (by omega)).edges := by
  induction e using Sym2.ind with | _ u v =>
  have huv : (pathGraph (n + 1)).Adj u v := (pathGraph (n + 1)).mem_edgeSet.mp he
  rw [pathGraph_adj] at huv
  rcases huv with h | h
  · have hmem := mem_edges_pathAscWalk_of_lt (m := n + 1) (a := 0) (k := n) (i := u.val)
      (by omega) (Nat.zero_le _) (by omega)
    convert hmem using 1
    ext x
    simp [Fin.ext_iff, h]
  · have hmem := mem_edges_pathAscWalk_of_lt (m := n + 1) (a := 0) (k := n) (i := v.val)
      (by omega) (Nat.zero_le _) (by omega)
    rw [Sym2.eq_swap]
    convert hmem using 1
    ext x
    simp [Fin.ext_iff, h]

/-- For `1 ≤ n`, the length-`n` path `pathGraph (n + 1)` is $[n]$-edge geodetic. -/
theorem isExactEdgeGeodetic_pathGraph_add_one {n : ℕ} (hn : 1 ≤ n) :
    IsExactEdgeGeodetic (pathGraph (n + 1)) n := by
  rw [isExactEdgeGeodetic_iff, isEdgeGeodetic_iff]
  refine ⟨fun e he ↦ ⟨_, _, pathAscWalk (n + 1) 0 n (by omega),
    pathAscWalk_full_isKGeodesic n, mem_edges_pathAscWalk_full n he⟩, ?_⟩
  have hadj : (pathGraph (n + 1)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [pathGraph_adj]
    left
    rfl
  exact not_isEdgeGeodetic_of_card_le ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), hadj⟩
    (by simp)

/-- For `1 ≤ n`, the $n$-geodesic generator number of `pathGraph (n + 1)` is `1`. -/
theorem geodesicGenNum_pathGraph_add_one {n : ℕ} (hn : 1 ≤ n) :
    geodesicGenNum (pathGraph (n + 1)) n = 1 := by
  refine le_antisymm ?_ ?_
  · let p := pathAscWalk (n + 1) 0 n (by omega)
    have hcov : IsKGeodesicEdgeCover (pathGraph (n + 1)) n ({p.toSubgraph} : Finset _) := by
      rw [isKGeodesicEdgeCover_iff]
      refine ⟨fun H hH ↦ ?_, fun e he ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_singleton] at hH
        subst hH
        rw [isKGeodesicSubgraph_iff]
        exact ⟨_, _, p, pathAscWalk_full_isKGeodesic n, rfl⟩
      · exact ⟨p.toSubgraph, by simp,
          p.mem_edges_toSubgraph.mpr (mem_edges_pathAscWalk_full n he)⟩
    simpa using geodesicGenNum_le_of_isKGeodesicEdgeCover hcov
  · obtain ⟨S, hScover, hScard⟩ :=
      (isExactEdgeGeodetic_pathGraph_add_one hn).isEdgeGeodetic.exists_finset_isKGeodesicEdgeCover
    have hadj : (pathGraph (n + 1)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [pathGraph_adj]; left; rfl
    obtain ⟨H, hHS, -⟩ :=
      ((isKGeodesicEdgeCover_iff _ _ _).mp hScover).2 s(⟨0, by omega⟩, ⟨1, by omega⟩) hadj
    rw [← hScard]
    exact Finset.card_pos.mpr ⟨H, hHS⟩

/-- For `1 ≤ n`, the maximum geodesic generator number of `pathGraph (n + 1)` is `1`. -/
theorem maxGeodesicGenNum_pathGraph_add_one {n : ℕ} (hn : 1 ≤ n) :
    maxGeodesicGenNum (pathGraph (n + 1)) = 1 := by
  rw [(isExactEdgeGeodetic_pathGraph_add_one hn).maxGeodesicGenNum_eq,
    geodesicGenNum_pathGraph_add_one hn]

/-- For `2 ≤ n`, the `n`-vertex path `pathGraph n` is $[n - 1]$-edge geodetic. -/
theorem isExactEdgeGeodetic_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    IsExactEdgeGeodetic (pathGraph n) (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact isExactEdgeGeodetic_pathGraph_add_one (by omega)

/-- For `2 ≤ n`, the `(n - 1)`-geodesic generator number of `pathGraph n` is `1`. -/
theorem geodesicGenNum_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    geodesicGenNum (pathGraph n) (n - 1) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact geodesicGenNum_pathGraph_add_one (by omega)

/-- For `2 ≤ n`, the maximum geodesic generator number of `pathGraph n` is `1`. -/
theorem maxGeodesicGenNum_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    maxGeodesicGenNum (pathGraph n) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact maxGeodesicGenNum_pathGraph_add_one (by omega)

end Paths

/-! ### 2. Cycle Graphs `cycleGraph (2 * n)` and `cycleGraph (2 * n + 1)` -/

section Cycles

private def cycDist (m : ℕ) (u v : Fin m) : ℕ :=
  min (u - v).val (v - u).val

private lemma cycDist_triangle {m : ℕ} (a b c : Fin (m + 1)) :
    cycDist (m + 1) a c ≤ cycDist (m + 1) a b + cycDist (m + 1) b c := by
  simp only [cycDist]
  have h1 : (a - c).val ≤ (a - b).val + (b - c).val := by
    have heq : a - c = (a - b) + (b - c) := by abel
    rw [heq, Fin.val_add]
    exact Nat.mod_le _ _
  have h2 : (c - a).val ≤ (c - b).val + (b - a).val := by
    have heq : c - a = (c - b) + (b - a) := by abel
    rw [heq, Fin.val_add]
    exact Nat.mod_le _ _
  have h3 : min (a - c).val (c - a).val ≤ (a - b).val + (c - b).val := by
    have heq : a - c = (a - b) - (c - b) := by abel
    have heq' : c - a = (c - b) - (a - b) := by abel
    rcases le_total (a - b).val (c - b).val with hle | hle
    · refine (min_le_right _ _).trans ?_
      rw [heq', Fin.sub_val_of_le hle]
      omega
    · refine (min_le_left _ _).trans ?_
      rw [heq, Fin.sub_val_of_le hle]
      omega
  have h4 : min (a - c).val (c - a).val ≤ (b - a).val + (b - c).val := by
    have heq : a - c = (b - c) - (b - a) := by abel
    have heq' : c - a = (b - a) - (b - c) := by abel
    rcases le_total (b - a).val (b - c).val with hle | hle
    · refine (min_le_left _ _).trans ?_
      rw [heq, Fin.sub_val_of_le hle]
      omega
    · refine (min_le_right _ _).trans ?_
      rw [heq', Fin.sub_val_of_le hle]
      omega
  omega

private lemma cycDist_le_length_cycleGraph {m : ℕ} {u v : Fin (m + 1)}
    (w : (cycleGraph (m + 1)).Walk u v) : cycDist (m + 1) u v ≤ w.length := by
  induction w with
  | nil => simp [cycDist]
  | @cons a b c hab _ ih =>
    rw [cycleGraph_adj'] at hab
    have hstep : cycDist (m + 1) a b ≤ 1 := by
      simp only [cycDist]
      rcases hab with h | h <;> omega
    have htri := cycDist_triangle a b c
    rw [Walk.length_cons]
    omega

private def cycleWalk (m : ℕ) (u : Fin (m + 2)) (k : ℕ) :
    (cycleGraph (m + 2)).Walk u (u + ⟨k % (m + 2), Nat.mod_lt k (by omega)⟩) :=
  match k with
  | 0 => Walk.nil.copy rfl (by ext; simp)
  | k + 1 =>
    have hadj : (cycleGraph (m + 2)).Adj u (u + 1) := by
      rw [cycleGraph_adj]
      right
      abel_nf
    have heq : u + 1 + ⟨k % (m + 2), Nat.mod_lt k (by omega)⟩ =
        u + ⟨(k + 1) % (m + 2), Nat.mod_lt (k + 1) (by omega)⟩ := by
      ext
      simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1
      omega
    Walk.cons hadj ((cycleWalk m (u + 1) k).copy rfl heq)

private lemma length_cycleWalk (m : ℕ) (u : Fin (m + 2)) (k : ℕ) :
    (cycleWalk m u k).length = k := by
  induction k generalizing u with
  | zero => simp [cycleWalk]
  | succ k ih =>
    simp only [cycleWalk, Walk.length_cons, Walk.length_copy]
    exact congrArg Nat.succ (ih _)

private lemma mem_edges_cycleWalk (m : ℕ) (u : Fin (m + 2)) (k i : ℕ) (hik : i < k) :
    s(u + ⟨i % (m + 2), Nat.mod_lt i (by omega)⟩,
      u + ⟨(i + 1) % (m + 2), Nat.mod_lt (i + 1) (by omega)⟩) ∈ (cycleWalk m u k).edges := by
  induction k generalizing u i with
  | zero => omega
  | succ k ih =>
    simp only [cycleWalk, Walk.edges_cons, List.mem_cons]
    cases i with
    | zero =>
      left
      have h0 : (⟨0 % (m + 2), Nat.mod_lt 0 (by omega)⟩ : Fin (m + 2)) = 0 := by ext; simp
      have h1 : (⟨(0 + 1) % (m + 2), Nat.mod_lt (0 + 1) (by omega)⟩ : Fin (m + 2)) = 1 := by
        ext; simp [Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
      rw [h0, h1, add_zero]
    | succ i =>
      right
      rw [Walk.edges_copy]
      have hmem := ih (u + 1) i (by omega)
      have h1 : u + 1 + ⟨i % (m + 2), Nat.mod_lt i (by omega)⟩ =
          u + ⟨(i + 1) % (m + 2), Nat.mod_lt (i + 1) (by omega)⟩ := by
        ext
        simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
        congr 1
        omega
      have h2 : u + 1 + ⟨(i + 1) % (m + 2), Nat.mod_lt (i + 1) (by omega)⟩ =
          u + ⟨(i + 1 + 1) % (m + 2), Nat.mod_lt (i + 1 + 1) (by omega)⟩ := by
        ext
        simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod]
        congr 1
        omega
      simpa [h1, h2] using hmem

private lemma cycDist_add_cast {m : ℕ} (u : Fin (m + 2)) {k : ℕ} (hk : 2 * k ≤ m + 2) :
    cycDist (m + 2) u (u + ⟨k % (m + 2), Nat.mod_lt k (by omega)⟩) = k := by
  have hk_lt : k < m + 2 := by omega
  have hcast : (⟨k % (m + 2), Nat.mod_lt k (by omega)⟩ : Fin (m + 2)) = ⟨k, hk_lt⟩ := by
    ext; simp [Nat.mod_eq_of_lt hk_lt]
  rw [hcast]
  simp only [cycDist]
  have h1 : u + ⟨k, hk_lt⟩ - u = ⟨k, hk_lt⟩ := by abel
  have h2 : u - (u + ⟨k, hk_lt⟩) = -⟨k, hk_lt⟩ := by abel
  rw [h2, h1]
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hneg : (-⟨k, hk_lt⟩ : Fin (m + 2)).val = (m + 2) - k := by
      rw [Fin.val_neg]
      simp [hk0]
    rw [hneg]
    dsimp
    omega

private lemma fin_sub_add_swap {m : ℕ} (u v : Fin (m + 1)) :
    (u - v).val + (v - u).val = if u = v then 0 else m + 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · have hne : (v - u).val ≠ 0 := by
      intro hz
      apply huv
      exact (eq_of_sub_eq_zero (Fin.ext hz)).symm
    have hneg : u - v = -(v - u) := by abel
    have hvu0 : v - u ≠ 0 := fun hz ↦ huv (eq_of_sub_eq_zero hz).symm
    rw [ite_eq_right_iff.mpr fun h ↦ (huv h).elim, hneg, Fin.val_neg,
      ite_eq_right_iff.mpr fun h ↦ (hvu0 h).elim]
    omega

/-- Exact distance in `cycleGraph (m + 2)`:
`(cycleGraph (m + 2)).dist u v = min (u - v).val (v - u).val`. -/
theorem cycleGraph_dist_eq {m : ℕ} (u v : Fin (m + 2)) :
    (cycleGraph (m + 2)).dist u v = min (u - v).val (v - u).val := by
  apply le_antisymm
  · have hsum := fin_sub_add_swap u v
    have hadd_sub : ∀ x y : Fin (m + 2),
        x + ⟨(y - x).val % (m + 2), Nat.mod_lt _ (by omega)⟩ = y := by
      intro x y
      have hk : (y - x).val % (m + 2) = (y - x).val := Nat.mod_eq_of_lt (y - x).isLt
      have hcast :
          (⟨(y - x).val % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = y - x :=
        Fin.ext hk
      rw [hcast, add_sub_cancel]
    rcases le_or_gt (v - u).val ((m + 2) / 2) with hle | hgt
    · have hd : (cycleGraph (m + 2)).dist u v ≤ (cycleWalk m u (v - u).val).length := by
        convert dist_le (cycleWalk m u (v - u).val) using 2
        exact (hadd_sub u v).symm
      rw [length_cycleWalk] at hd
      split_ifs at hsum with huv
      · subst huv; simp
      · omega
    · have hle : (u - v).val ≤ (m + 2) / 2 := by
        split_ifs at hsum with huv
        · subst huv; simp at hgt
        · omega
      have hd : (cycleGraph (m + 2)).dist v u ≤ (cycleWalk m v (u - v).val).length := by
        convert dist_le (cycleWalk m v (u - v).val) using 2
        exact (hadd_sub v u).symm
      rw [length_cycleWalk, dist_comm] at hd
      omega
  · obtain ⟨w, hw⟩ := (preconnected_cycleGraph (n := m + 2) u v).exists_walk_length_eq_dist
    exact (cycDist_le_length_cycleGraph w).trans_eq hw

private lemma cycleGraph_dist_le_half {m : ℕ} (u v : Fin (m + 2)) :
    (cycleGraph (m + 2)).dist u v ≤ (m + 2) / 2 := by
  rw [cycleGraph_dist_eq]
  have hsum := fin_sub_add_swap u v
  split_ifs at hsum <;> omega

private lemma cycleWalk_isKGeodesic {m : ℕ} (u : Fin (m + 2)) {k : ℕ} (hk : 2 * k ≤ m + 2) :
    IsKGeodesic (cycleWalk m u k) k := by
  rw [isKGeodesic_iff]
  refine ⟨?_, length_cycleWalk m u k⟩
  rw [Walk.isGeodesic_iff, length_cycleWalk, cycleGraph_dist_eq]
  exact (cycDist_add_cast u hk).symm

private lemma cycleGraph_isEdgeGeodetic_of_two_mul_le {m k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : 2 * k ≤ m + 2) : IsEdgeGeodetic (cycleGraph (m + 2)) k := by
  rw [isEdgeGeodetic_iff]
  intro e he
  induction e using Sym2.ind with | _ u v =>
  have huv : (cycleGraph (m + 2)).Adj u v := (cycleGraph (m + 2)).mem_edgeSet.mp he
  rw [cycleGraph_adj] at huv
  rcases huv with h | h
  · have hu : u = v + 1 := by
      calc u = v + (u - v) := (add_sub_cancel v u).symm
        _ = v + 1 := by rw [h]
    refine ⟨_, _, cycleWalk m v k, cycleWalk_isKGeodesic v hk2, ?_⟩
    have hmem := mem_edges_cycleWalk m v k 0 hk1
    have h0 : (⟨0 % (m + 2), Nat.mod_lt 0 (by omega)⟩ : Fin (m + 2)) = 0 := by ext; simp
    have h1 : (⟨(0 + 1) % (m + 2), Nat.mod_lt (0 + 1) (by omega)⟩ : Fin (m + 2)) = 1 := by
      ext; simp [Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
    rw [h0, h1, add_zero] at hmem
    rwa [hu, Sym2.eq_swap]
  · have hv : v = u + 1 := by
      calc v = u + (v - u) := (add_sub_cancel u v).symm
        _ = u + 1 := by rw [h]
    refine ⟨_, _, cycleWalk m u k, cycleWalk_isKGeodesic u hk2, ?_⟩
    have hmem := mem_edges_cycleWalk m u k 0 hk1
    have h0 : (⟨0 % (m + 2), Nat.mod_lt 0 (by omega)⟩ : Fin (m + 2)) = 0 := by ext; simp
    have h1 : (⟨(0 + 1) % (m + 2), Nat.mod_lt (0 + 1) (by omega)⟩ : Fin (m + 2)) = 1 := by
      ext; simp [Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
    rw [h0, h1, add_zero] at hmem
    rwa [hv]

private lemma not_isEdgeGeodetic_cycleGraph_succ_half (m : ℕ) :
    ¬ IsEdgeGeodetic (cycleGraph (m + 2)) ((m + 2) / 2 + 1) := by
  intro hge
  rw [isEdgeGeodetic_iff] at hge
  have hadj : (cycleGraph (m + 2)).Adj 0 1 := by
    rw [cycleGraph_adj]
    right
    simp
  obtain ⟨u, v, p, hp, -⟩ := hge s(0, 1) hadj
  have hd : (cycleGraph (m + 2)).dist u v = (m + 2) / 2 + 1 := hp.dist_eq
  have hle := cycleGraph_dist_le_half u v
  omega

private lemma card_edgeFinset_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).edgeFinset.card = m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsum := (cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (k + 3), (cycleGraph (k + 3)).degree v = 2 :=
    fun v ↦ cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
  omega

private def cycleGraphCongr {a b : ℕ} (h : a = b) : cycleGraph a ≃g cycleGraph b :=
  h ▸ Iso.refl

/-- For `2 ≤ n`, the even cycle `cycleGraph (2 * n)` is $[n]$-edge geodetic. -/
theorem isExactEdgeGeodetic_cycleGraph_two_mul {n : ℕ} (hn : 2 ≤ n) :
    IsExactEdgeGeodetic (cycleGraph (2 * n)) n := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 2 := ⟨2 * n - 2, by omega⟩
  rw [iso_isExactEdgeGeodetic_iff (cycleGraphCongr hm), isExactEdgeGeodetic_iff]
  refine ⟨cycleGraph_isEdgeGeodetic_of_two_mul_le (by omega) (by omega), ?_⟩
  have hnot := not_isEdgeGeodetic_cycleGraph_succ_half m
  have hdiv : (m + 2) / 2 = n := by omega
  rwa [hdiv] at hnot

/-- For `2 ≤ n`, the $n$-geodesic generator number of `cycleGraph (2 * n)` is `2`. -/
theorem geodesicGenNum_cycleGraph_two_mul {n : ℕ} (hn : 2 ≤ n) :
    geodesicGenNum (cycleGraph (2 * n)) n = 2 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 2 := ⟨2 * n - 2, by omega⟩
  rw [iso_geodesicGenNum_eq (cycleGraphCongr hm)]
  have hn_lt : n < m + 2 := by omega
  refine le_antisymm ?_ ?_
  · let p₁ := cycleWalk m 0 n
    let p₂ := cycleWalk m ⟨n, hn_lt⟩ n
    have hp₁ : IsKGeodesic p₁ n := cycleWalk_isKGeodesic 0 (by omega)
    have hp₂ : IsKGeodesic p₂ n := cycleWalk_isKGeodesic ⟨n, hn_lt⟩ (by omega)
    have hcov : IsKGeodesicEdgeCover (cycleGraph (m + 2)) n
        ({p₁.toSubgraph, p₂.toSubgraph} : Finset _) := by
      rw [isKGeodesicEdgeCover_iff]
      refine ⟨fun H hH ↦ ?_, fun e he ↦ ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hH
        rw [isKGeodesicSubgraph_iff]
        rcases hH with rfl | rfl
        · exact ⟨_, _, p₁, hp₁, rfl⟩
        · exact ⟨_, _, p₂, hp₂, rfl⟩
      · induction e using Sym2.ind with | _ u v =>
        have huv : (cycleGraph (m + 2)).Adj u v := (cycleGraph (m + 2)).mem_edgeSet.mp he
        rw [cycleGraph_adj] at huv
        suffices hstep : ∀ a : Fin (m + 2),
            s(a, a + 1) ∈ p₁.edges ∨ s(a, a + 1) ∈ p₂.edges by
          rcases huv with h | h
          · have hu : u = v + 1 := by
              calc u = v + (u - v) := (add_sub_cancel v u).symm
                _ = v + 1 := by rw [h]
            rw [hu, Sym2.eq_swap]
            rcases hstep v with hmem | hmem
            · exact ⟨p₁.toSubgraph, by simp, p₁.mem_edges_toSubgraph.mpr hmem⟩
            · exact ⟨p₂.toSubgraph, by simp, p₂.mem_edges_toSubgraph.mpr hmem⟩
          · have hv : v = u + 1 := by
              calc v = u + (v - u) := (add_sub_cancel u v).symm
                _ = u + 1 := by rw [h]
            rw [hv]
            rcases hstep u with hmem | hmem
            · exact ⟨p₁.toSubgraph, by simp, p₁.mem_edges_toSubgraph.mpr hmem⟩
            · exact ⟨p₂.toSubgraph, by simp, p₂.mem_edges_toSubgraph.mpr hmem⟩
        intro a
        by_cases ha : a.val < n
        · left
          have hmem := mem_edges_cycleWalk m 0 n a.val ha
          have h1 : (0 : Fin (m + 2)) + ⟨a.val % (m + 2), Nat.mod_lt _ (by omega)⟩ = a := by
            ext; simp [Nat.mod_eq_of_lt (show a.val < m + 2 by omega)]
          have h2 : (0 : Fin (m + 2)) +
              ⟨(a.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ = a + 1 := by
            ext
            rw [Fin.val_add, Fin.val_add]
            simp [Nat.mod_eq_of_lt (show a.val + 1 < m + 2 by omega),
              Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
          simpa [h1, h2] using hmem
        · right
          have hmem := mem_edges_cycleWalk m ⟨n, hn_lt⟩ n (a.val - n) (by omega)
          have h1 : (⟨n, hn_lt⟩ : Fin (m + 2)) +
              ⟨(a.val - n) % (m + 2), Nat.mod_lt _ (by omega)⟩ = a := by
            ext
            rw [Fin.val_add]
            dsimp
            rw [Nat.mod_eq_of_lt (show a.val - n < m + 2 by omega),
              show n + (a.val - n) = a.val by omega, Nat.mod_eq_of_lt a.isLt]
          have h2 : (⟨n, hn_lt⟩ : Fin (m + 2)) +
              ⟨(a.val - n + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ = a + 1 := by
            ext
            rw [Fin.val_add, Fin.val_add]
            dsimp
            rw [Nat.mod_eq_of_lt (show 1 < m + 2 by omega),
              Nat.mod_eq_of_lt (show a.val - n + 1 < m + 2 by omega)]
            congr 1
            omega
          simpa [h1, h2] using hmem
    exact (geodesicGenNum_le_of_isKGeodesicEdgeCover hcov).trans Finset.card_le_two
  · rw [← iso_geodesicGenNum_eq (cycleGraphCongr hm)]
    have hlb := ceil_div_le_geodesicGenNum (G := cycleGraph (2 * n)) (k := n)
      (by omega) (isExactEdgeGeodetic_cycleGraph_two_mul hn).isEdgeGeodetic
    rw [card_edgeFinset_cycleGraph (by omega)] at hlb
    have hdiv : (2 * n + n - 1) / n = 2 := by
      have : 2 * n + n - 1 = n * 2 + (n - 1) := by omega
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
    omega

/-- For `2 ≤ n`, the maximum geodesic generator number of `cycleGraph (2 * n)` is `2`. -/
theorem maxGeodesicGenNum_cycleGraph_two_mul {n : ℕ} (hn : 2 ≤ n) :
    maxGeodesicGenNum (cycleGraph (2 * n)) = 2 := by
  rw [(isExactEdgeGeodetic_cycleGraph_two_mul hn).maxGeodesicGenNum_eq,
    geodesicGenNum_cycleGraph_two_mul hn]

/-- Degenerate `n = 1` case for even cycles: `cycleGraph 2` ($K_2$) is $[1]$-edge geodetic. -/
theorem isExactEdgeGeodetic_cycleGraph_two : IsExactEdgeGeodetic (cycleGraph 2) 1 := by
  rw [isExactEdgeGeodetic_iff]
  refine ⟨isEdgeGeodetic_one (cycleGraph 2), ?_⟩
  exact not_isEdgeGeodetic_of_card_le ⟨s(0, 1), by decide⟩ (by simp)

/-- For `cycleGraph 2`, the $1$-geodesic generator number is `1`. -/
theorem geodesicGenNum_cycleGraph_two : geodesicGenNum (cycleGraph 2) 1 = 1 := by
  rw [geodesicGenNum_one_eq_card_edgeFinset]
  classical
  have iso : cycleGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) :=
    ⟨Equiv.refl _, by simp [cycleGraph_two_eq_top]⟩
  rw [Iso.card_edgeFinset_eq iso, card_edgeFinset_top_eq_card_choose_two]
  decide

/-- For `cycleGraph 2`, the maximum geodesic generator number is `1`. -/
theorem maxGeodesicGenNum_cycleGraph_two : maxGeodesicGenNum (cycleGraph 2) = 1 := by
  rw [isExactEdgeGeodetic_cycleGraph_two.maxGeodesicGenNum_eq, geodesicGenNum_cycleGraph_two]

/-- For `1 ≤ n`, the odd cycle `cycleGraph (2 * n + 1)` is $[n]$-edge geodetic. -/
theorem isExactEdgeGeodetic_cycleGraph_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    IsExactEdgeGeodetic (cycleGraph (2 * n + 1)) n := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n + 1 = m + 2 := ⟨2 * n - 1, by omega⟩
  rw [iso_isExactEdgeGeodetic_iff (cycleGraphCongr hm), isExactEdgeGeodetic_iff]
  refine ⟨cycleGraph_isEdgeGeodetic_of_two_mul_le hn (by omega), ?_⟩
  have hnot := not_isEdgeGeodetic_cycleGraph_succ_half m
  have hdiv : (m + 2) / 2 = n := by omega
  rwa [hdiv] at hnot

/-- For `1 ≤ n`, the $n$-geodesic generator number of `cycleGraph (2 * n + 1)` is `3`. -/
theorem geodesicGenNum_cycleGraph_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    geodesicGenNum (cycleGraph (2 * n + 1)) n = 3 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, 2 * n + 1 = m + 2 := ⟨2 * n - 1, by omega⟩
  rw [iso_geodesicGenNum_eq (cycleGraphCongr hm)]
  have hn_lt : n < m + 2 := by omega
  have hn1_lt : n + 1 < m + 2 := by omega
  refine le_antisymm ?_ ?_
  · let p₁ := cycleWalk m 0 n
    let p₂ := cycleWalk m ⟨n, hn_lt⟩ n
    let p₃ := cycleWalk m ⟨n + 1, hn1_lt⟩ n
    have hp₁ : IsKGeodesic p₁ n := cycleWalk_isKGeodesic 0 (by omega)
    have hp₂ : IsKGeodesic p₂ n := cycleWalk_isKGeodesic ⟨n, hn_lt⟩ (by omega)
    have hp₃ : IsKGeodesic p₃ n := cycleWalk_isKGeodesic ⟨n + 1, hn1_lt⟩ (by omega)
    have hcov : IsKGeodesicEdgeCover (cycleGraph (m + 2)) n
        ({p₁.toSubgraph, p₂.toSubgraph, p₃.toSubgraph} : Finset _) := by
      rw [isKGeodesicEdgeCover_iff]
      refine ⟨fun H hH ↦ ?_, fun e he ↦ ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hH
        rw [isKGeodesicSubgraph_iff]
        rcases hH with rfl | rfl | rfl
        · exact ⟨_, _, p₁, hp₁, rfl⟩
        · exact ⟨_, _, p₂, hp₂, rfl⟩
        · exact ⟨_, _, p₃, hp₃, rfl⟩
      · induction e using Sym2.ind with | _ u v =>
        have huv : (cycleGraph (m + 2)).Adj u v := (cycleGraph (m + 2)).mem_edgeSet.mp he
        rw [cycleGraph_adj] at huv
        suffices hstep : ∀ a : Fin (m + 2),
            s(a, a + 1) ∈ p₁.edges ∨ s(a, a + 1) ∈ p₂.edges ∨ s(a, a + 1) ∈ p₃.edges by
          rcases huv with h | h
          · have hu : u = v + 1 := by
              calc u = v + (u - v) := (add_sub_cancel v u).symm
                _ = v + 1 := by rw [h]
            rw [hu, Sym2.eq_swap]
            rcases hstep v with hmem | hmem | hmem
            · exact ⟨p₁.toSubgraph, by simp, p₁.mem_edges_toSubgraph.mpr hmem⟩
            · exact ⟨p₂.toSubgraph, by simp, p₂.mem_edges_toSubgraph.mpr hmem⟩
            · exact ⟨p₃.toSubgraph, by simp, p₃.mem_edges_toSubgraph.mpr hmem⟩
          · have hv : v = u + 1 := by
              calc v = u + (v - u) := (add_sub_cancel u v).symm
                _ = u + 1 := by rw [h]
            rw [hv]
            rcases hstep u with hmem | hmem | hmem
            · exact ⟨p₁.toSubgraph, by simp, p₁.mem_edges_toSubgraph.mpr hmem⟩
            · exact ⟨p₂.toSubgraph, by simp, p₂.mem_edges_toSubgraph.mpr hmem⟩
            · exact ⟨p₃.toSubgraph, by simp, p₃.mem_edges_toSubgraph.mpr hmem⟩
        intro a
        by_cases ha1 : a.val < n
        · left
          have hmem := mem_edges_cycleWalk m 0 n a.val ha1
          have h1 : (0 : Fin (m + 2)) + ⟨a.val % (m + 2), Nat.mod_lt _ (by omega)⟩ = a := by
            ext; simp [Nat.mod_eq_of_lt (show a.val < m + 2 by omega)]
          have h2 : (0 : Fin (m + 2)) +
              ⟨(a.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ = a + 1 := by
            ext
            rw [Fin.val_add, Fin.val_add]
            simp [Nat.mod_eq_of_lt (show a.val + 1 < m + 2 by omega),
              Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
          simpa [h1, h2] using hmem
        · by_cases ha2 : a.val < 2 * n
          · right; left
            have hmem := mem_edges_cycleWalk m ⟨n, hn_lt⟩ n (a.val - n) (by omega)
            have h1 : (⟨n, hn_lt⟩ : Fin (m + 2)) +
                ⟨(a.val - n) % (m + 2), Nat.mod_lt _ (by omega)⟩ = a := by
              ext
              rw [Fin.val_add]
              dsimp
              rw [Nat.mod_eq_of_lt (show a.val - n < m + 2 by omega),
                show n + (a.val - n) = a.val by omega, Nat.mod_eq_of_lt a.isLt]
            have h2 : (⟨n, hn_lt⟩ : Fin (m + 2)) +
                ⟨(a.val - n + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ = a + 1 := by
              ext
              rw [Fin.val_add, Fin.val_add]
              dsimp
              rw [Nat.mod_eq_of_lt (show 1 < m + 2 by omega),
                Nat.mod_eq_of_lt (show a.val - n + 1 < m + 2 by omega)]
              congr 1
              omega
            simpa [h1, h2] using hmem
          · right; right
            have ha_lt : a.val < m + 2 := a.isLt
            have ha_eq : a.val = 2 * n := by omega
            have hmem := mem_edges_cycleWalk m ⟨n + 1, hn1_lt⟩ n (n - 1) (by omega)
            have h1 : (⟨n + 1, hn1_lt⟩ : Fin (m + 2)) +
                ⟨(n - 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ = a := by
              ext
              rw [Fin.val_add]
              dsimp
              rw [Nat.mod_eq_of_lt (show n - 1 < m + 2 by omega),
                show n + 1 + (n - 1) = 2 * n by omega, ha_eq,
                Nat.mod_eq_of_lt (show 2 * n < m + 2 by omega)]
            have h2 : (⟨n + 1, hn1_lt⟩ : Fin (m + 2)) +
                ⟨(n - 1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ = a + 1 := by
              ext
              rw [Fin.val_add, Fin.val_add]
              dsimp
              rw [Nat.mod_eq_of_lt (show 1 < m + 2 by omega),
                Nat.mod_eq_of_lt (show n - 1 + 1 < m + 2 by omega),
                show n + 1 + (n - 1 + 1) = m + 2 by omega, Nat.mod_self,
                show a.val + 1 = m + 2 by omega, Nat.mod_self]
            simpa [h1, h2] using hmem
    exact (geodesicGenNum_le_of_isKGeodesicEdgeCover hcov).trans Finset.card_le_three
  · rw [← iso_geodesicGenNum_eq (cycleGraphCongr hm)]
    have hlb := ceil_div_le_geodesicGenNum (G := cycleGraph (2 * n + 1)) (k := n)
      hn (isExactEdgeGeodetic_cycleGraph_two_mul_add_one hn).isEdgeGeodetic
    rw [card_edgeFinset_cycleGraph (by omega)] at hlb
    have hdiv : (2 * n + 1 + n - 1) / n = 3 := by
      have : 2 * n + 1 + n - 1 = 3 * n := by omega
      rw [this, Nat.mul_div_left 3 hn]
    omega

/-- For `1 ≤ n`, the maximum geodesic generator number of `cycleGraph (2 * n + 1)` is `3`. -/
theorem maxGeodesicGenNum_cycleGraph_two_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    maxGeodesicGenNum (cycleGraph (2 * n + 1)) = 3 := by
  rw [(isExactEdgeGeodetic_cycleGraph_two_mul_add_one hn).maxGeodesicGenNum_eq,
    geodesicGenNum_cycleGraph_two_mul_add_one hn]

end Cycles

end Papers.arxiv_2408_05519
