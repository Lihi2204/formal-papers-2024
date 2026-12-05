module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v1),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Papers.arxiv_2411_08355.Algorithm

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# r-Hop Neighborhoods, Resource Utilization, and Regular-Graph Diameter Bounds

This module formalizes `r`-hop graph neighborhoods `rHopBall`, the cycle-graph cardinality formula,
per-round computational complexity bounds for Localized Predictive Control (LPC) versus ACORD, and
regular-graph diameter bounds and counterexamples from:

* Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed Online
  Convex Optimization*, arXiv:2411.08355v1.

## Main declarations

* **`r`-hop neighborhoods and cycle-graph formula**: `rHopBall`, `rHopBall_def`, `mem_rHopBall`,
  `self_mem_rHopBall`, `rHopBall_zero`, `rHopBall_one`, `rHopBall_mono`,
  `dist_add_one_le_card_of_reachable`, `rHopBall_eq_reachable_of_pred_le`, `rHopBall_eq_of_le`,
  `isRegularOfDegree_cycleGraph`, `card_rHopBall_cycleGraph`.
* **Resource utilization comparison**: `lpcRoundOps`, `lpcRoundOps_def`, `acordRoundOps`,
  `acordRoundOps_def`, `lpc_vs_acord_resource_comparison`,
  `lpc_acord_ratio_cycleGraph_counterexample`.
* **Diameter bounds and regular-graph counterexample**: `cycleGraph_diam_eq_div`,
  `completeGraph_dist_le_one`, `petersenGraph`, `circulantTen`,
  `petersen_vs_circulant_diam_counterexample`.

## Source correspondence

From `main.tex` (`arXiv:2411.08355v1`):

* Section `\ref{sec:lpc_comparison}` (`main.tex:301, 314-326`) and Appendix
  `\ref{proof: resource_comp}` (`main.tex:1968-1975`): `rHopBall`, `card_rHopBall_cycleGraph`,
  `lpcRoundOps`, `acordRoundOps`, `lpc_vs_acord_resource_comparison`,
  `lpc_acord_ratio_cycleGraph_counterexample`.
* Section `\ref{sec:num_exp}`, Remark `\ref{rem: D_and_r}` (`main.tex:384-386`):
  `cycleGraph_diam_eq_div`, `completeGraph_dist_le_one`, `petersenGraph`, `circulantTen`,
  `petersen_vs_circulant_diam_counterexample`.

## Formalization Notes

* In Corollary `\ref{corr: resource_utlization}` (`main.tex:316-318`, `1970-1974`), the paper
  claims LPC is `\Omega(|\mathcal{N}^r(\mathcal{D})|^3 k^3 / \mathcal{D})` times more expensive
  than ACORD; the actual ratio includes the factor `1 / \log(N \mathcal{D}^2 T^4)` coming from
  ACORD's `\Theta(\mathcal{D} \log(N \mathcal{D}^2 T^4))` iteration bound
  (`lpc_acord_ratio_cycleGraph_counterexample` shows that on `cycleGraph N` with `D = 2, r = 1,
  k = 1`, this ratio decays to `0` as `N → ∞` or `T → ∞`).
* In Remark `\ref{rem: D_and_r}` (`main.tex:384-386`), diameter `d_max` need not decrease
  monotonically with degree `D` at fixed `N`: `petersen_vs_circulant_diam_counterexample` exhibits
  the `3`-regular connected Petersen graph on `10` vertices (diameter `2`) alongside the
  `4`-regular connected circulant graph `C_10(1, 2)` (diameter `3`).
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2411_08355

/-! ### 1. r-Hop Neighborhoods, Cycle Formula, Resource Utilization, and Diameter Bounds -/

section GraphNeighborhoods

/-- `r`-hop neighborhood `𝓝_i^r = { j : Fin N | G.Reachable i j ∧ G.dist i j ≤ r }`, guarded by
reachability so disconnected vertices at junk distance `0` are excluded. -/
def rHopBall {N : ℕ} (G : SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) : Finset (Fin N) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun j ↦ G.Reachable i j ∧ G.dist i j ≤ r

/-- Definitional unfolding of `rHopBall`. -/
theorem rHopBall_def {N : ℕ} (G : SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) :
    rHopBall G r i =
      let _ := Classical.propDecidable
      Finset.univ.filter fun j ↦ G.Reachable i j ∧ G.dist i j ≤ r := by rfl

/-- Membership characterization of `rHopBall`. -/
@[simp, grind =]
theorem mem_rHopBall {N : ℕ} {G : SimpleGraph (Fin N)} {r : ℕ} {i j : Fin N} :
    j ∈ rHopBall G r i ↔ G.Reachable i j ∧ G.dist i j ≤ r := by
  classical
  simp only [rHopBall_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every vertex lies in its own `r`-hop ball. -/
theorem self_mem_rHopBall {N : ℕ} (G : SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) :
    i ∈ rHopBall G r i :=
  mem_rHopBall.2 ⟨SimpleGraph.Reachable.refl i, by simp⟩

/-- The `0`-hop neighborhood of `i` is the singleton `{i}`. -/
@[simp]
theorem rHopBall_zero {N : ℕ} (G : SimpleGraph (Fin N)) (i : Fin N) : rHopBall G 0 i = {i} := by
  ext j; simp only [mem_rHopBall, Finset.mem_singleton, Nat.le_zero]
  exact ⟨fun ⟨hr, hd⟩ ↦ (hr.dist_eq_zero_iff.1 hd).symm,
    fun h ↦ h ▸ ⟨SimpleGraph.Reachable.refl j, by simp⟩⟩

/-- The `1`-hop neighborhood of `i` consists of `i` together with its immediate neighbors. -/
theorem rHopBall_one {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (i : Fin N) :
    rHopBall G 1 i = insert i (G.neighborFinset i) := by
  ext j; simp only [mem_rHopBall, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  refine ⟨fun ⟨hr, hd⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Nat.lt_or_eq_of_le hd with hlt | h1
    · exact Or.inl ((hr.dist_eq_zero_iff.1 (Nat.lt_one_iff.1 hlt)).symm)
    · exact Or.inr (SimpleGraph.dist_eq_one_iff_adj.1 h1)
  · rcases h with rfl | hadj
    · exact ⟨SimpleGraph.Reachable.refl j, by simp⟩
    · exact ⟨hadj.reachable, (SimpleGraph.dist_eq_one_iff_adj.2 hadj).le⟩

/-- Monotonicity of `rHopBall` in the hop radius `r`. -/
theorem rHopBall_mono {N : ℕ} (G : SimpleGraph (Fin N)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (i : Fin N) :
    rHopBall G r₁ i ⊆ rHopBall G r₂ i := fun _ hj ↦
  let ⟨hreach, hd⟩ := mem_rHopBall.1 hj
  mem_rHopBall.2 ⟨hreach, hd.trans hr⟩

/-- Any reachable pair in `Fin N` satisfies `G.dist i j + 1 ≤ N`. -/
theorem dist_add_one_le_card_of_reachable {N : ℕ} {G : SimpleGraph (Fin N)} {i j : Fin N}
    (hreach : G.Reachable i j) : G.dist i j + 1 ≤ N := by
  obtain ⟨p, hp, hlen⟩ := hreach.exists_path_of_dist
  simpa only [hlen, Fintype.card_fin] using Nat.succ_le_of_lt hp.length_lt

/-- For `N - 1 ≤ r`, `rHopBall G r i` equals the full connected component of `i`. -/
theorem rHopBall_eq_reachable_of_pred_le {N : ℕ} (G : SimpleGraph (Fin N)) {r : ℕ}
    (hr : N - 1 ≤ r) (i : Fin N) :
    rHopBall G r i =
      let _ := Classical.propDecidable
      Finset.univ.filter fun j ↦ G.Reachable i j := by
  ext j; classical
  simp only [mem_rHopBall, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ h.1, fun hreach ↦ ⟨hreach, ?_⟩⟩
  have hd := dist_add_one_le_card_of_reachable hreach; omega

/-- Saturation of `rHopBall` once `N ≤ r`: `rHopBall G (r - 1) i = rHopBall G r i`. -/
theorem rHopBall_eq_of_le {N : ℕ} (G : SimpleGraph (Fin N)) {r : ℕ} (hr : N ≤ r) (i : Fin N) :
    rHopBall G (r - 1) i = rHopBall G r i := by
  rw [rHopBall_eq_reachable_of_pred_le G (by omega) i,
    rHopBall_eq_reachable_of_pred_le G (by omega) i]

/-- For `N ≥ 3`, `SimpleGraph.cycleGraph N` is `2`-regular. -/
theorem isRegularOfDegree_cycleGraph {N : ℕ} (hN : 3 ≤ N)
    [DecidableRel (SimpleGraph.cycleGraph N).Adj] :
    (SimpleGraph.cycleGraph N).IsRegularOfDegree 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  intro v; convert SimpleGraph.cycleGraph_degree_three_le (n := k) (v := v)

private lemma cycleGraph_walk_step_add {N : ℕ} (hN : 2 ≤ N) (i : Fin N) (k : ℕ) :
    ∃ p : (SimpleGraph.cycleGraph N).Walk i (i + ⟨k % N, Nat.mod_lt k (by omega)⟩),
      p.length = k := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  induction k with
  | zero =>
    have hz : (⟨0 % (m + 2), Nat.mod_lt 0 (by omega)⟩ : Fin (m + 2)) = 0 := by ext; simp
    rw [hz, add_zero]; exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    rcases ih with ⟨p, hp⟩
    let u : Fin (m + 2) := i + ⟨k % (m + 2), Nat.mod_lt k (by omega)⟩
    let v : Fin (m + 2) := i + ⟨(k + 1) % (m + 2), Nat.mod_lt (k + 1) (by omega)⟩
    have hv_eq : v = u + 1 := by
      have h1 : (⟨(k + 1) % (m + 2), Nat.mod_lt (k + 1) (by omega)⟩ : Fin (m + 2)) =
          (⟨k % (m + 2), Nat.mod_lt k (by omega)⟩ : Fin (m + 2)) + 1 := by
        ext; rw [Fin.val_add, show (1 : Fin (m + 2)).val = 1 by simp]; dsimp only
        rw [Nat.mod_add_mod]
      dsimp only [u, v]; rw [h1, add_assoc]
    have hadj : (SimpleGraph.cycleGraph (m + 2)).Adj u v := by
      rw [SimpleGraph.cycleGraph_adj, hv_eq]; exact Or.inr (add_sub_cancel_left u 1)
    exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat, hp]⟩

private lemma cycleGraph_walk_step_sub {N : ℕ} (hN : 2 ≤ N) (i : Fin N) (k : ℕ) :
    ∃ p : (SimpleGraph.cycleGraph N).Walk i (i - ⟨k % N, Nat.mod_lt k (by omega)⟩),
      p.length = k := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  obtain ⟨p, hp⟩ := cycleGraph_walk_step_add hN (i - ⟨k % (m + 2), Nat.mod_lt k (by omega)⟩) k
  exact ⟨(p.copy rfl (sub_add_cancel _ _)).reverse, by simp [hp]⟩

private lemma fin_val_neg_of_pos {n : ℕ} [NeZero n] {x : Fin n} (hx : 0 < x.val) :
    (-x).val = n - x.val := by
  rw [Fin.val_neg]
  exact ite_eq_right_iff.2 fun h ↦ absurd (by subst h; simp at hx : False) id

private lemma cycleGraph_walk_min_diff_le {N : ℕ} (hN : 2 ≤ N) :
    ∀ {u v : Fin N} (p : (SimpleGraph.cycleGraph N).Walk u v),
      min (v - u).val (u - v).val ≤ p.length := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have h1v : (1 : Fin (m + 2)).val = 1 := by simp
  have h1 : ∀ a : Fin (m + 2),
      (a + 1).val = if a.val + 1 < m + 2 then a.val + 1 else 0 := fun a ↦ by
    rw [Fin.val_add, h1v]; split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [show a.val + 1 = m + 2 by omega, Nat.mod_self]
  have h2 : ∀ a : Fin (m + 2),
      (a - 1).val = if a.val = 0 then m + 1 else a.val - 1 := fun a ↦ by
    have ha : a - 1 = a + ⟨m + 1, by omega⟩ := by
      ext; rw [Fin.val_sub, Fin.val_add, h1v, show m + 2 - 1 = m + 1 by omega, Nat.add_comm]
    rw [ha, Fin.val_add]; dsimp only; split_ifs with ha0
    · rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show a.val + (m + 1) = (a.val - 1) + (m + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hstep : ∀ (u x : Fin (m + 2)),
      min (x - (u + 1)).val ((u + 1) - x).val ≤ min (x - u).val (u - x).val + 1 := by
    intro u x
    rw [add_sub_right_comm u 1 x, sub_add_eq_sub_sub x u 1, h1 (u - x), h2 (x - u)]
    by_cases hxu : x = u
    · subst hxu; simp [show (0 : ℕ) + 1 < m + 2 by omega]
    · have hne0 : x - u ≠ 0 := sub_ne_zero.2 hxu
      have hx0 : 0 < (x - u).val := Nat.pos_of_ne_zero fun hz ↦ hne0 (Fin.ext hz)
      have hneg := fin_val_neg_of_pos hx0
      rw [show u - x = -(x - u) from (neg_sub x u).symm, hneg]
      simp only [hx0.ne', ↓reduceIte]
      split_ifs with hlt <;> omega
  have hstep_sub : ∀ (u x : Fin (m + 2)),
      min (x - u).val (u - x).val ≤ min (x - (u + 1)).val ((u + 1) - x).val + 1 := fun u x ↦ by
    have h1' := hstep (-(u + 1)) (-x)
    have e1 : -(u + 1) + 1 = -u := by abel
    have e2 : -x - -u = u - x := by abel
    have e3 : -u - -x = x - u := by abel
    have e4 : -x - -(u + 1) = (u + 1) - x := by abel
    have e5 : -(u + 1) - -x = x - (u + 1) := by abel
    rw [e1, e2, e3, e4, e5] at h1'; omega
  intro u v p
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.cycleGraph_adj] at hadj; rw [SimpleGraph.Walk.length_cons]
    have hmin_le : min (c - a).val (a - c).val ≤ min (c - b).val (b - c).val + 1 := by
      rcases hadj with h | h
      · have hab : a = b + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 b)
        subst hab; exact hstep b c
      · have hba : b = a + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 a)
        subst hba; exact hstep_sub a c
    omega

private lemma cycleGraph_dist_eq {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    (SimpleGraph.cycleGraph N).dist i j = min (j - i).val (i - j).val := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  refine le_antisymm (le_min_iff.2 ⟨?_, ?_⟩) ?_
  · obtain ⟨p, hp⟩ := cycleGraph_walk_step_add hN i (j - i).val
    have hend : i + ⟨(j - i).val % (m + 2), Nat.mod_lt _ (by omega)⟩ = j := by
      ext; rw [Fin.val_add]; dsimp only; rw [Nat.mod_eq_of_lt (j - i).isLt]
      exact congrArg Fin.val (add_sub_cancel i j)
    exact (SimpleGraph.dist_le (p.copy rfl hend)).trans_eq (by simp [hp])
  · obtain ⟨p, hp⟩ := cycleGraph_walk_step_sub hN i (i - j).val
    have hend : i - ⟨(i - j).val % (m + 2), Nat.mod_lt _ (by omega)⟩ = j := by
      have hfin : (⟨(i - j).val % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = i - j := by
        ext; exact Nat.mod_eq_of_lt (i - j).isLt
      rw [hfin, sub_sub_cancel]
    exact (SimpleGraph.dist_le (p.copy rfl hend)).trans_eq (by simp [hp])
  · obtain ⟨p, hp⟩ := (SimpleGraph.connected_cycleGraph_add_one i j).exists_walk_length_eq_dist
    exact (cycleGraph_walk_min_diff_le hN p).trans_eq hp

/-- On the cycle graph `cycleGraph N` (`3 ≤ N`), every `r`-hop neighborhood has exact cardinality
`min N (2 * r + 1)`. -/
theorem card_rHopBall_cycleGraph {N : ℕ} (hN : 3 ≤ N) (r : ℕ) (i : Fin N) :
    (rHopBall (SimpleGraph.cycleGraph N) r i).card = min N (2 * r + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected :=
    SimpleGraph.connected_cycleGraph_add_one
  have hball_eq : rHopBall (SimpleGraph.cycleGraph (m + 3)) r i =
      Finset.univ.filter fun j : Fin (m + 3) ↦ min (j - i).val (i - j).val ≤ r := by
    ext j; simp only [mem_rHopBall, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [cycleGraph_dist_eq (by omega)]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hconn i j, h⟩⟩
  have hcard_e : (Finset.univ.filter fun j : Fin (m + 3) ↦ min (j - i).val (i - j).val ≤ r).card =
      (Finset.univ.filter fun k : Fin (m + 3) ↦ min k.val ((-k).val) ≤ r).card := by
    refine Finset.card_bij (fun j _ ↦ j - i) (fun j hj ↦ by simpa [neg_sub] using hj)
      (fun _ _ _ _ h ↦ sub_left_inj.1 h) (fun k hk ↦ ⟨i + k, ?_, add_sub_cancel_left i k⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_left] at hk ⊢
    simpa only [sub_add_cancel_left] using hk
  rw [hball_eq, hcard_e]
  by_cases hr : m + 3 ≤ 2 * r + 1
  · have huniv : (Finset.univ.filter fun k : Fin (m + 3) ↦ min k.val (-k).val ≤ r) =
        Finset.univ := by
      rw [Finset.filter_eq_self]; intro k _
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
        have hneg := fin_val_neg_of_pos hpos; omega
    rw [huniv, Finset.card_univ, Fintype.card_fin, min_eq_left hr]
  · have h2r : 2 * r + 1 < m + 3 := not_le.1 hr
    let f : ℕ → Fin (m + 3) := fun t ↦ ⟨(t + (m + 3 - r)) % (m + 3), Nat.mod_lt _ (by omega)⟩
    have hf_val : ∀ t, t < 2 * r + 1 →
        (f t).val = if t < r then t + (m + 3 - r) else t - r := fun t ht ↦ by
      dsimp only [f]; split_ifs with htr
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show t + (m + 3 - r) = (t - r) + (m + 3) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hfilt : (Finset.univ.filter fun k : Fin (m + 3) ↦ min k.val (-k).val ≤ r) =
        (Finset.range (2 * r + 1)).image f := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range]
      refine ⟨fun hk ↦ ?_, fun ⟨t, ht, htk⟩ ↦ ?_⟩
      · by_cases hk0 : k = 0
        · refine ⟨r, by omega, ?_⟩
          ext; subst hk0; rw [hf_val r (by omega), ite_eq_right_iff.2 (by omega)]; simp
        · have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
          have hneg := fin_val_neg_of_pos hpos
          rcases le_or_gt k.val r with hkr | hkr
          · refine ⟨k.val + r, by omega, ?_⟩
            ext; rw [hf_val (k.val + r) (by omega), ite_eq_right_iff.2 (by omega)]; omega
          · refine ⟨r - (m + 3 - k.val), by omega, ?_⟩
            ext; rw [hf_val _ (by omega), ite_eq_left_iff.2 (by omega)]; omega
      · subst htk; by_cases htr : t < r
        · have hpos : 0 < (f t).val := by rw [hf_val t ht, ite_eq_left_iff.2 (by omega)]; omega
          rw [fin_val_neg_of_pos hpos, hf_val t ht, ite_eq_left_iff.2 (by omega)]; omega
        · exact min_le_of_left_le (by rw [hf_val t ht, ite_eq_right_iff.2 (by omega)]; omega)
    rw [hfilt, Finset.card_image_of_injOn, Finset.card_range, min_eq_right h2r.le]
    intro a ha b hb hab
    have ha' : a < 2 * r + 1 := Finset.mem_range.1 ha
    have hb' : b < 2 * r + 1 := Finset.mem_range.1 hb
    have hv := congrArg Fin.val hab
    rw [hf_val a ha', hf_val b hb'] at hv
    split_ifs at hv <;> omega

/-- Total arithmetic operations per round for LPC (`∑ i, (|𝓝_i^r| * k * d)^3`) arising from
solving a `(|𝓝_i^r| * k * d) × (|𝓝_i^r| * k * d)` linear system at each agent `i`. -/
def lpcRoundOps (N : ℕ) (G : SimpleGraph (Fin N)) (r k d : ℕ) : ℝ :=
  ∑ i : Fin N, (((rHopBall G r i).card * k * d : ℕ) : ℝ) ^ 3

/-- Definitional unfolding of `lpcRoundOps`. -/
theorem lpcRoundOps_def (N : ℕ) (G : SimpleGraph (Fin N)) (r k d : ℕ) :
    lpcRoundOps N G r k d = ∑ i : Fin N, (((rHopBall G r i).card * k * d : ℕ) : ℝ) ^ 3 := by rfl

/-- Total arithmetic operations per round for ACORD (`N * K * d^3`), corresponding to `K`
inner iterations inverting `d × d` local systems across `N` agents. -/
def acordRoundOps (N d K : ℕ) : ℝ := (N : ℝ) * (K : ℝ) * (d : ℝ) ^ 3

/-- Definitional unfolding of `acordRoundOps`. -/
theorem acordRoundOps_def (N d K : ℕ) :
    acordRoundOps N d K = (N : ℝ) * (K : ℝ) * (d : ℝ) ^ 3 := by rfl

/-- Complexity comparison between LPC and ACORD on `D`-regular graphs (`2 ≤ D`):
1. If `G` is `D`-regular with `1 ≤ r`, then every `r`-hop ball has size at least `D + 1`, giving
   `D < D ^ 3 < (D + 1) ^ 3 ≤ |𝓝_i^r| ^ 3`;
2. If every `r`-hop ball has uniform size `ballSize` and `0 < K ≤ c₂ * D * log(N * D^2 * T^4)`,
   then `lpcRoundOps N G r k d / acordRoundOps N d K ≥
     (1 / c₂) * ((ballSize ^ 3 * k ^ 3) / (D * log(N * D^2 * T^4)))`. -/
theorem lpc_vs_acord_resource_comparison {N D r k d T K ballSize : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hd : G.IsRegularOfDegree D)
    (hD : 2 ≤ D) (hr : 1 ≤ r) (hk : 1 ≤ k) (hd_pos : 1 ≤ d) (hT : 1 ≤ T)
    (hball : ∀ i : Fin N, (rHopBall G r i).card = ballSize) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hK_pos : 0 < K) (hK_le : (K : ℝ) ≤ c₂ * ((D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 *
      (T : ℝ) ^ 4))) :
    (D : ℝ) < (D : ℝ) ^ 3 ∧ (D : ℝ) ^ 3 < ((D : ℝ) + 1) ^ 3 ∧
      ((D : ℝ) + 1) ^ 3 ≤ (ballSize : ℝ) ^ 3 ∧
      (1 / c₂) * (((ballSize : ℝ) ^ 3 * (k : ℝ) ^ 3) /
          ((D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 * (T : ℝ) ^ 4))) ≤
        lpcRoundOps N G r k d / acordRoundOps N d K := by
  have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := Nat.ofNat_le_cast.2 hD
  have hball_ge : D + 1 ≤ ballSize := by
    let i0 : Fin N := 0
    have hcard1 : (rHopBall G 1 i0).card = D + 1 := by
      rw [rHopBall_one G i0, Finset.card_insert_of_notMem
        ((G.mem_neighborFinset i0 i0).not.2 (G.loopless.irrefl i0)),
        G.card_neighborFinset_eq_degree i0, hd.degree_eq i0]
    exact hball i0 ▸ hcard1 ▸ Finset.card_le_card (rHopBall_mono G hr i0)
  have hball_ge_r : (D : ℝ) + 1 ≤ (ballSize : ℝ) := by exact_mod_cast hball_ge
  refine ⟨by nlinarith, by nlinarith, pow_le_pow_left₀ (by positivity) hball_ge_r 3, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd_pos
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK_pos
  have hlpc_eq : lpcRoundOps N G r k d =
      (N : ℝ) * ((ballSize : ℝ) ^ 3 * (k : ℝ) ^ 3) * (d : ℝ) ^ 3 := by
    rw [lpcRoundOps_def]; simp_rw [hball]; push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hden_pos : 0 < (D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 * (T : ℝ) ^ 4) := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) ^ 4 := one_le_pow₀ (Nat.one_le_cast.2 hT)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.2 (NeZero.pos N)
    have hD4 : (4 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    have hND4 : (4 : ℝ) ≤ (N : ℝ) * (D : ℝ) ^ 2 := by nlinarith
    exact mul_pos (by positivity) (Real.log_pos (by nlinarith))
  have hfrac : (1 / c₂) * (((ballSize : ℝ) ^ 3 * (k : ℝ) ^ 3) /
      ((D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 * (T : ℝ) ^ 4))) =
      ((ballSize : ℝ) ^ 3 * (k : ℝ) ^ 3) /
        (c₂ * ((D : ℝ) * Real.log ((N : ℝ) * (D : ℝ) ^ 2 * (T : ℝ) ^ 4))) := by ring
  have hrhs : (N : ℝ) * ((ballSize : ℝ) ^ 3 * (k : ℝ) ^ 3) * (d : ℝ) ^ 3 /
      ((N : ℝ) * (K : ℝ) * (d : ℝ) ^ 3) = ((ballSize : ℝ) ^ 3 * (k : ℝ) ^ 3) / (K : ℝ) := by
    field_simp [hN_pos.ne', hd_pos_r.ne', hK_pos_r.ne']
  rw [hlpc_eq, acordRoundOps_def, hfrac, hrhs, div_le_div_iff₀ (mul_pos hc₂ hden_pos) hK_pos_r]
  exact mul_le_mul_of_nonneg_left hK_le (by positivity)

/-- Exact counterexample for the claimed resource-utilization ratio on the cycle graph
`cycleGraph N` (`D = 2, r = 1, k = 1`): for every `N ≥ 3` and vertex `i : Fin N`,
`|(rHopBall (cycleGraph N) 1 i)| = 3`, so `lpcRoundOps N (cycleGraph N) 1 1 d /
acordRoundOps N d K = 27 / K`; whenever `K ≥ c₁ * 2 * log(4 * N * T^4)` (as in ACORD's
`Θ(D log(N D^2 T^4))` bound), the ratio is at most `27 / (c₁ * 2 * log(4 * N * T^4))` and
decays to `0` as `N → ∞` or `T → ∞` rather than staying bounded below by a positive constant. -/
theorem lpc_acord_ratio_cycleGraph_counterexample :
    (∀ (N d K : ℕ), 3 ≤ N → 1 ≤ d → 1 ≤ K →
      lpcRoundOps N (SimpleGraph.cycleGraph N) 1 1 d / acordRoundOps N d K = 27 / (K : ℝ)) ∧
    (∀ (N d T : ℕ) {c₁ : ℝ}, 3 ≤ N → 1 ≤ d → 1 ≤ T → 0 < c₁ →
      ∀ K : ℕ, c₁ * (2 : ℝ) * Real.log (4 * (N : ℝ) * (T : ℝ) ^ 4) ≤ (K : ℝ) →
        lpcRoundOps N (SimpleGraph.cycleGraph N) 1 1 d / acordRoundOps N d K ≤
          27 / (c₁ * (2 : ℝ) * Real.log (4 * (N : ℝ) * (T : ℝ) ^ 4))) ∧
    (∀ (d T : ℕ) {c₁ : ℝ}, 1 ≤ d → 1 ≤ T → 0 < c₁ →
      Tendsto (fun N : ℕ ↦
        lpcRoundOps N (SimpleGraph.cycleGraph N) 1 1 d /
          acordRoundOps N d ⌈c₁ * (2 : ℝ) * Real.log (4 * (N : ℝ) * (T : ℝ) ^ 4)⌉₊)
        atTop (𝓝 0)) ∧
    (∀ (N d : ℕ) {c₁ : ℝ}, 3 ≤ N → 1 ≤ d → 0 < c₁ →
      Tendsto (fun T : ℕ ↦
        lpcRoundOps N (SimpleGraph.cycleGraph N) 1 1 d /
          acordRoundOps N d ⌈c₁ * (2 : ℝ) * Real.log (4 * (N : ℝ) * (T : ℝ) ^ 4)⌉₊)
        atTop (𝓝 0)) := by
  have hratio : ∀ (N d K : ℕ), 3 ≤ N → 1 ≤ d → 1 ≤ K →
      lpcRoundOps N (SimpleGraph.cycleGraph N) 1 1 d / acordRoundOps N d K = 27 / (K : ℝ) := by
    intro N d K hN hd hK
    have hcard : ∀ i : Fin N, (rHopBall (SimpleGraph.cycleGraph N) 1 i).card = 3 := fun i ↦ by
      rw [card_rHopBall_cycleGraph hN 1 i, min_eq_right (by omega)]
    have hlpc : lpcRoundOps N (SimpleGraph.cycleGraph N) 1 1 d =
        (N : ℝ) * (27 * (d : ℝ) ^ 3) := by
      rw [lpcRoundOps_def]; simp_rw [hcard]; push_cast
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    rw [hlpc, acordRoundOps_def]
    field_simp [hN_pos.ne', hd_pos.ne', hK_pos.ne']
  have hle : ∀ (N d T : ℕ) {c₁ : ℝ}, 3 ≤ N → 1 ≤ d → 1 ≤ T → 0 < c₁ →
      ∀ K : ℕ, c₁ * (2 : ℝ) * Real.log (4 * (N : ℝ) * (T : ℝ) ^ 4) ≤ (K : ℝ) →
        lpcRoundOps N (SimpleGraph.cycleGraph N) 1 1 d / acordRoundOps N d K ≤
          27 / (c₁ * (2 : ℝ) * Real.log (4 * (N : ℝ) * (T : ℝ) ^ 4)) := by
    intro N d T c₁ hN hd hT hc₁ K hK_ge
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.2 hN
    have hT1 : (1 : ℝ) ≤ (T : ℝ) ^ 4 := one_le_pow₀ (Nat.one_le_cast.2 hT)
    have hlog_pos : 0 < Real.log (4 * (N : ℝ) * (T : ℝ) ^ 4) := Real.log_pos (by nlinarith)
    have hden_pos : 0 < c₁ * (2 : ℝ) * Real.log (4 * (N : ℝ) * (T : ℝ) ^ 4) := by positivity
    have hK_pos : 1 ≤ K := Nat.cast_pos.1 (hden_pos.trans_le hK_ge)
    rw [hratio N d K hN hd hK_pos]
    exact div_le_div_of_nonneg_left (by norm_num) hden_pos hK_ge
  refine ⟨hratio, hle, fun d T c₁ hd hT hc₁ ↦ ?_, fun N d c₁ hN hd hc₁ ↦ ?_⟩
  · have hlim_top : Tendsto (fun N : ℕ ↦ 27 / (c₁ * (2 : ℝ) *
        Real.log (4 * (N : ℝ) * (T : ℝ) ^ 4))) atTop (𝓝 0) := by
      have hT4 : 0 < (T : ℝ) ^ 4 := by exact_mod_cast pow_pos hT 4
      have harg : Tendsto (fun N : ℕ ↦ 4 * (N : ℝ) * (T : ℝ) ^ 4) atTop atTop :=
        (tendsto_const_nhds.pos_mul_atTop (by norm_num)
          tendsto_natCast_atTop_atTop).atTop_mul_const hT4
      exact tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.pos_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp harg))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with N _
      exact div_nonneg (by rw [lpcRoundOps_def]; positivity) (by rw [acordRoundOps_def]; positivity)
    · filter_upwards [eventually_ge_atTop 3] with N hN
      exact hle N d T hN hd hT hc₁ _ (Nat.le_ceil _)
  · have hlim_top : Tendsto (fun T : ℕ ↦ 27 / (c₁ * (2 : ℝ) *
        Real.log (4 * (N : ℝ) * (T : ℝ) ^ 4))) atTop (𝓝 0) := by
      have hN_pos : (0 : ℝ) < 4 * (N : ℝ) := by exact_mod_cast (by omega : 0 < 4 * N)
      have hpow : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ 4) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
      have harg : Tendsto (fun T : ℕ ↦ 4 * (N : ℝ) * (T : ℝ) ^ 4) atTop atTop :=
        tendsto_const_nhds.pos_mul_atTop hN_pos hpow
      exact tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.pos_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp harg))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with T _
      exact div_nonneg (by rw [lpcRoundOps_def]; positivity) (by rw [acordRoundOps_def]; positivity)
    · filter_upwards [eventually_ge_atTop 1] with T hT
      exact hle N d T hN hd hT hc₁ _ (Nat.le_ceil _)

/-- On the cycle graph `cycleGraph N` (`3 ≤ N`), every pairwise distance is at most `N / 2` and
the maximum `N / 2` is attained by `0` and `⟨N / 2, _⟩`. -/
theorem cycleGraph_diam_eq_div {N : ℕ} (hN : 3 ≤ N) :
    (∀ i j : Fin N, (SimpleGraph.cycleGraph N).dist i j ≤ N / 2) ∧
      ∃ i j : Fin N, (SimpleGraph.cycleGraph N).dist i j = N / 2 := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨fun i j ↦ ?_, ⟨0, ⟨N / 2, by omega⟩, ?_⟩⟩
  · rw [cycleGraph_dist_eq (by omega)]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j - i ≠ 0 := sub_ne_zero.2 (Ne.symm hij)
      have hpos : 0 < (j - i).val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
      rw [show i - j = -(j - i) from (neg_sub j i).symm, fin_val_neg_of_pos hpos]; omega
  · rw [cycleGraph_dist_eq (by omega), sub_zero, zero_sub,
      fin_val_neg_of_pos (show 0 < (⟨N / 2, by omega⟩ : Fin N).val by dsimp only; omega)]
    dsimp only; omega

/-- On the complete graph `⊤ : SimpleGraph (Fin N)` (`2 ≤ N`), every pairwise distance is at most
`1` and `dist 0 1 = 1`. -/
theorem completeGraph_dist_le_one {N : ℕ} (hN : 2 ≤ N) :
    (∀ i j : Fin N, (⊤ : SimpleGraph (Fin N)).dist i j ≤ 1) ∧
      (⊤ : SimpleGraph (Fin N)).dist ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
  refine ⟨fun i j ↦ ?_, SimpleGraph.dist_top_of_ne (fun h ↦ by cases h)⟩
  by_cases hij : i = j
  · subst hij; simp
  · rw [SimpleGraph.dist_top_of_ne hij]

/-- The `3`-regular Petersen graph on `10` vertices, represented explicitly as a
`SimpleGraph (Fin 10)`. Vertices `0..4` form the outer `5`-cycle, `5..9` form the inner `5`-star
(`j ↔ j + 2 mod 5`), and spokes connect `k` to `k + 5` for `0 ≤ k < 5`. -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
    (5 ≤ u.val ∧ 5 ≤ v.val ∧ ((u.val - 5 + 2) % 5 = v.val - 5 ∨
      (v.val - 5 + 2) % 5 = u.val - 5)) ∨
    (u.val < 5 ∧ v.val = u.val + 5) ∨
    (v.val < 5 ∧ u.val = v.val + 5)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, h | h⟩ | ⟨hu, hv, h | h⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Or.inl ⟨hv, hu, Or.inr h⟩
    · exact Or.inl ⟨hv, hu, Or.inl h⟩
    · exact Or.inr (Or.inl ⟨hv, hu, Or.inr h⟩)
    · exact Or.inr (Or.inl ⟨hv, hu, Or.inl h⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hu, hv⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hv, hu⟩))⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

instance instDecidableRelPetersenAdj : DecidableRel petersenGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
    (5 ≤ u.val ∧ 5 ≤ v.val ∧ ((u.val - 5 + 2) % 5 = v.val - 5 ∨
      (v.val - 5 + 2) % 5 = u.val - 5)) ∨
    (u.val < 5 ∧ v.val = u.val + 5) ∨
    (v.val < 5 ∧ u.val = v.val + 5)))

/-- The `4`-regular circulant graph `C_10(1, 2)` on `10` vertices, where `u` and `v` are adjacent
iff their circular distance is `1` or `2`. -/
def circulantTen : SimpleGraph (Fin 10) where
  Adj u v := u ≠ v ∧ ((v - u).val ∈ ({1, 2} : Finset ℕ) ∨ (u - v).val ∈ ({1, 2} : Finset ℕ))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelCirculantTenAdj : DecidableRel circulantTen.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (u ≠ v ∧ ((v - u).val ∈ ({1, 2} : Finset ℕ) ∨ (u - v).val ∈ ({1, 2} : Finset ℕ))))

private lemma circulantTen_min_diff_step : ∀ d : Fin 10,
    min d.val (-d).val ≤ min (d - 1).val (1 - d).val + 2 ∧
      min d.val (-d).val ≤ min (d - 2).val (2 - d).val + 2 ∧
      min (d - 1).val (1 - d).val ≤ min d.val (-d).val + 2 ∧
      min (d - 2).val (2 - d).val ≤ min d.val (-d).val + 2 := by
  decide

private lemma circulantTen_walk_dist_bound :
    ∀ {u v : Fin 10} (p : circulantTen.Walk u v), min (v - u).val (u - v).val ≤ 2 * p.length := by
  have hmin_step : ∀ a b c : Fin 10, circulantTen.Adj a b →
      min (c - a).val (a - c).val ≤ min (c - b).val (b - c).val + 2 := by
    intro a b c hab
    have hdiff : b = a + 1 ∨ b = a + 2 ∨ a = b + 1 ∨ a = b + 2 := by
      rcases hab.2 with h | h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h
      · rcases h with h | h
        · left; exact (eq_add_of_sub_eq (Fin.ext (by simp [h]))).trans (add_comm 1 a)
        · right; left; exact (eq_add_of_sub_eq (Fin.ext (by simp [h]))).trans (add_comm 2 a)
      · rcases h with h | h
        · right; right; left
          exact (eq_add_of_sub_eq (Fin.ext (by simp [h]))).trans (add_comm 1 b)
        · right; right; right
          exact (eq_add_of_sub_eq (Fin.ext (by simp [h]))).trans (add_comm 2 b)
    rcases hdiff with rfl | rfl | rfl | rfl
    · simpa only [neg_sub, show c - (a + 1) = (c - a) - 1 by abel,
        show (a + 1) - c = 1 - (c - a) by abel] using (circulantTen_min_diff_step (c - a)).1
    · simpa only [neg_sub, show c - (a + 2) = (c - a) - 2 by abel,
        show (a + 2) - c = 2 - (c - a) by abel] using (circulantTen_min_diff_step (c - a)).2.1
    · simpa only [neg_sub, show (b + 1) - c = 1 - (c - b) by abel,
        show c - (b + 1) = (c - b) - 1 by abel] using (circulantTen_min_diff_step (c - b)).2.2.1
    · simpa only [neg_sub, show (b + 2) - c = 2 - (c - b) by abel,
        show c - (b + 2) = (c - b) - 2 by abel] using (circulantTen_min_diff_step (c - b)).2.2.2
  intro u v p
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [SimpleGraph.Walk.length_cons]; have h1 := hmin_step a b c hadj; omega

private def petersenMid (u v : Fin 10) : Fin 10 :=
  if _ : u.val < 5 ∧ v.val < 5 then
    if (u.val + 2) % 5 = v.val then
      ⟨(u.val + 1) % 5, by have := Nat.mod_lt (u.val + 1) (by decide : 0 < 5); omega⟩
    else ⟨(v.val + 1) % 5, by have := Nat.mod_lt (v.val + 1) (by decide : 0 < 5); omega⟩
  else if _ : 5 ≤ u.val ∧ 5 ≤ v.val then
    if (u.val - 5 + 4) % 5 = v.val - 5 then
      ⟨(u.val - 5 + 2) % 5 + 5, by have := Nat.mod_lt (u.val - 5 + 2) (by decide : 0 < 5); omega⟩
    else
      ⟨(v.val - 5 + 2) % 5 + 5, by have := Nat.mod_lt (v.val - 5 + 2) (by decide : 0 < 5); omega⟩
  else if hu : u.val < 5 then
    if (u.val + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = u.val then ⟨v.val - 5, by omega⟩
    else ⟨u.val + 5, by omega⟩
  else
    if (v.val + 1) % 5 = u.val - 5 ∨ (u.val - 5 + 1) % 5 = v.val then ⟨u.val - 5, by omega⟩
    else ⟨v.val + 5, by have := v.isLt; omega⟩

private lemma petersenMid_adj : ∀ u v : Fin 10,
    u ≠ v → ¬ petersenGraph.Adj u v →
      petersenGraph.Adj u (petersenMid u v) ∧ petersenGraph.Adj (petersenMid u v) v := by
  decide

/-- Explicit finite-graph counterexample showing that diameter does not necessarily decrease
with degree at fixed `N`: on `10` vertices, the `3`-regular connected Petersen graph has diameter
`≤ 2`, whereas the `4`-regular connected circulant graph `C_10(1, 2)` has diameter `≥ 3`
(`dist 0 5 = 3`). -/
theorem petersen_vs_circulant_diam_counterexample :
    petersenGraph.IsRegularOfDegree 3 ∧ petersenGraph.Connected ∧
      (∀ u v : Fin 10, petersenGraph.dist u v ≤ 2) ∧
    circulantTen.IsRegularOfDegree 4 ∧ circulantTen.Connected ∧
      circulantTen.dist 0 5 = 3 := by
  have hp_reg : petersenGraph.IsRegularOfDegree 3 := by
    change ∀ v : Fin 10, petersenGraph.degree v = 3; decide
  have hp_dist : ∀ u v : Fin 10, petersenGraph.Reachable u v ∧ petersenGraph.dist u v ≤ 2 := by
    intro u v; by_cases huv : u = v
    · subst huv; exact ⟨SimpleGraph.Reachable.refl u, by simp⟩
    · by_cases hadj : petersenGraph.Adj u v
      · exact ⟨hadj.reachable, by rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj]; decide⟩
      · obtain ⟨h1, h2⟩ := petersenMid_adj u v huv hadj
        exact ⟨h1.reachable.trans h2.reachable,
          SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))⟩
  have hp_conn : petersenGraph.Connected := ⟨fun u v ↦ (hp_dist u v).1⟩
  have hc_reg : circulantTen.IsRegularOfDegree 4 := by
    change ∀ v : Fin 10, circulantTen.degree v = 4; decide
  have hc_step : ∀ u : Fin 10, circulantTen.Adj u (u + 1) := by decide
  have hc_conn : circulantTen.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    suffices hreach : ∀ k : ℕ, circulantTen.Reachable u (u + Fin.ofNat 10 k) by
      have hk := hreach (v - u).val
      have hcast : Fin.ofNat 10 (v - u).val = v - u := by ext; exact Nat.mod_eq_of_lt (v - u).isLt
      rwa [hcast, add_sub_cancel] at hk
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hadd : Fin.ofNat 10 (k + 1) = Fin.ofNat 10 k + 1 := by
        ext; change (k + 1) % 10 = ((k % 10) + 1 % 10) % 10
        rw [Nat.mod_eq_of_lt (by decide : 1 < 10), Nat.mod_add_mod]
      rw [hadd, ← add_assoc]; exact ih.trans (hc_step _).reachable
  have hc_05 : circulantTen.dist 0 5 = 3 := by
    refine le_antisymm ?_ ?_
    · have ha : circulantTen.Adj 0 2 := by decide
      have hb : circulantTen.Adj 2 4 := by decide
      have hc : circulantTen.Adj 4 5 := by decide
      exact SimpleGraph.dist_le (ha.toWalk.append (hb.toWalk.append hc.toWalk))
    · obtain ⟨p, hp⟩ := (hc_conn 0 5).exists_walk_length_eq_dist
      have hmin := circulantTen_walk_dist_bound p
      have h5 : min ((5 : Fin 10) - 0).val ((0 : Fin 10) - 5).val = 5 := by decide
      omega
  exact ⟨hp_reg, hp_conn, fun u v ↦ (hp_dist u v).2, hc_reg, hc_conn, hc_05⟩

end GraphNeighborhoods

end Papers.arxiv_2411_08355

end
