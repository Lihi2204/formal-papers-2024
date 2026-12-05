module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Afshari, M. Afshari, "Eccentricity and
   algebraic connectivity of graphs", arXiv:2407.02535, https://arxiv.org/abs/2407.02535, DOI:
   https://doi.org/10.1016/j.disc.2025.114663. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02535.Defs

import Mathlib.Data.Finset.Sort

/-!
# Prefix-Cut Sums, Laplacian Prefix Identities, and Distance-Power Cut Bounds

This module formalizes the prefix-cut infrastructure and the distance-layer combinatorial bound
on prefix cuts of graph distance powers $G^{(\ell)}$ ($\ell \ge 3$) under standard Lean axioms
for B. Afshari and M. Afshari, *Eccentricity and Algebraic Connectivity of Graphs*
(`arXiv:2407.02535`,
`Eccentricity_and_algebraic_connectivity_of_graphs.tex`).

## Main declarations

* **Prefix sets and cut sums**: `prefixSet`, `complSet`, `prefixCutPairs`, `prefixCutSum`,
  `card_prefixSet`, `card_complSet`, `prefixCutSum_nonneg`, `prefixCutSum_smul`.
* **Laplacian prefix-sum identity**: `sum_prefixSet_lapMatrix_mulVec`.
* **Distance-power prefix-cut bounds**: `prefixCutSum_graphPower_le_of_three_le`,
  `prefixCutSum_graphPower_le_gamma`.

## Source correspondence

* `Eccentricity_and_algebraic_connectivity_of_graphs.tex`:
  - Cut sets $E_k$ and prefix set $S$ (lines 142–150): `prefixSet`, `complSet`, `prefixCutPairs`,
    `prefixCutSum`; prefix Laplacian identity (lines 265–269): `sum_prefixSet_lapMatrix_mulVec`.
  - Distance-layer bound $(\ell - 2) k (n - k) + n \le \gamma$ (`\label{e1}`, lines 146–260):
    `prefixCutSum_graphPower_le_of_three_le`, `prefixCutSum_graphPower_le_gamma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_02535

open SimpleGraph
open scoped Finset Matrix

/-! ### 1. Prefix Sets, Cut Pairs, Cut Sums, and Laplacian Prefix Identity -/

/-- The initial segment $\{i \in \mathrm{Fin}\;n \mid i < k\}$ of `Fin n`. -/
def prefixSet (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < k

/-- Definitional unfolding of `prefixSet`. -/
theorem prefixSet_def (n k : ℕ) :
    prefixSet n k = Finset.univ.filter fun i : Fin n ↦ i.val < k := by rfl

/-- Membership characterization for `prefixSet`. -/
@[simp] theorem mem_prefixSet {n k : ℕ} {i : Fin n} : i ∈ prefixSet n k ↔ i.val < k := by
  simp [prefixSet]

/-- For $k \le n$, `prefixSet n k` has cardinality $k$. -/
theorem card_prefixSet {n k : ℕ} (hk : k ≤ n) : #(prefixSet n k) = k := by
  have himg : (prefixSet n k).image Fin.val = Finset.range k := by
    ext m; simp only [Finset.mem_image, mem_prefixSet, Finset.mem_range]
    exact ⟨fun ⟨i, hi, hm⟩ ↦ hm ▸ hi, fun hm ↦ ⟨⟨m, hm.trans_le hk⟩, hm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- The complementary terminal segment $\{j \in \mathrm{Fin}\;n \mid k \le j\}$ of `Fin n`. -/
def complSet (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ k ≤ j.val

/-- Definitional unfolding of `complSet`. -/
theorem complSet_def (n k : ℕ) :
    complSet n k = Finset.univ.filter fun j : Fin n ↦ k ≤ j.val := by rfl

/-- Membership characterization for `complSet`. -/
@[simp] theorem mem_complSet {n k : ℕ} {j : Fin n} : j ∈ complSet n k ↔ k ≤ j.val := by
  simp [complSet]

/-- `complSet n k` is the set difference `Finset.univ \ prefixSet n k`. -/
theorem complSet_eq_sdiff (n k : ℕ) : complSet n k = Finset.univ \ prefixSet n k := by ext; simp

/-- For $k \le n$, `complSet n k` has cardinality $n - k$. -/
theorem card_complSet {n k : ℕ} (hk : k ≤ n) : #(complSet n k) = n - k := by
  have hdisj : Disjoint (prefixSet n k) (complSet n k) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [mem_prefixSet, mem_complSet] at h1 h2; omega
  have hunion : prefixSet n k ∪ complSet n k = Finset.univ := by ext; simp; omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_prefixSet hk] at hcard; omega

/-- Directed edges $(i, j)$ of $H$ from `prefixSet n k` ($i < k$) to `complSet n k` ($k \le j$). -/
def prefixCutPairs {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k : ℕ) :
    Finset (Fin n × Fin n) :=
  (prefixSet n k ×ˢ complSet n k).filter fun p ↦ H.Adj p.1 p.2

/-- Definitional unfolding of `prefixCutPairs`. -/
theorem prefixCutPairs_def {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k : ℕ) :
    prefixCutPairs H k = (prefixSet n k ×ˢ complSet n k).filter fun p ↦ H.Adj p.1 p.2 := by rfl

/-- Membership characterization for `prefixCutPairs`. -/
@[simp] theorem mem_prefixCutPairs {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {k : ℕ}
    {p : Fin n × Fin n} :
    p ∈ prefixCutPairs H k ↔ p.1.val < k ∧ k ≤ p.2.val ∧ H.Adj p.1 p.2 := by
  simp [prefixCutPairs, and_assoc]

/-- Sum $\sum_{(i, j) \in E_k(H)} (x_i - x_j)$ of differences across the $k$-th prefix cut. -/
noncomputable def prefixCutSum {n : ℕ} (H : SimpleGraph (Fin n)) (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  let _ := Classical.decRel H.Adj; ∑ p ∈ prefixCutPairs H k, (x p.1 - x p.2)

/-- Definitional unfolding of `prefixCutSum` given decidable adjacency. -/
theorem prefixCutSum_def {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (x : Fin n → ℝ)
    (k : ℕ) : prefixCutSum H x k = ∑ p ∈ prefixCutPairs H k, (x p.1 - x p.2) := by
  unfold prefixCutSum; congr!

/-- When $x$ is antitone, `prefixCutSum H x k` is nonnegative. -/
theorem prefixCutSum_nonneg {n : ℕ} (H : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : Antitone x) (k : ℕ) : 0 ≤ prefixCutSum H x k := by
  classical
  rw [prefixCutSum_def]; refine Finset.sum_nonneg fun p hp ↦ ?_
  rw [mem_prefixCutPairs] at hp; exact sub_nonneg.mpr (hx (Fin.le_def.mpr (hp.1.le.trans hp.2.1)))

/-- Scalar homogeneity of `prefixCutSum` in the vertex vector $x$. -/
@[simp] theorem prefixCutSum_smul {n : ℕ} (H : SimpleGraph (Fin n)) (c : ℝ) (x : Fin n → ℝ)
    (k : ℕ) : prefixCutSum H (c • x) k = c * prefixCutSum H x k := by
  classical
  simp only [prefixCutSum_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Summing $(L(H) x)_i$ over `prefixSet n k` cancels internal edges and gives `prefixCutSum`. -/
theorem sum_prefixSet_lapMatrix_mulVec {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (x : Fin n → ℝ) (k : ℕ) :
    ∑ i ∈ prefixSet n k, (H.lapMatrix ℝ *ᵥ x) i = prefixCutSum H x k := by
  rw [prefixCutSum_def]
  have hsplit : ∀ i ∈ prefixSet n k, (H.lapMatrix ℝ *ᵥ x) i =
      (∑ j ∈ (H.neighborFinset i).filter (· ∈ prefixSet n k), (x i - x j)) +
        ∑ j ∈ (H.neighborFinset i).filter (· ∉ prefixSet n k), (x i - x j) := fun i _ ↦ by
    rw [lapMatrix_mulVec_apply',
      ← Finset.sum_filter_add_sum_filter_not (H.neighborFinset i) (· ∈ prefixSet n k)]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hint : ∑ i ∈ prefixSet n k,
      ∑ j ∈ (H.neighborFinset i).filter (· ∈ prefixSet n k), (x i - x j) =
      ∑ p ∈ (prefixSet n k ×ˢ prefixSet n k).filter (fun p ↦ H.Adj p.1 p.2), (x p.1 - x p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl
  have hint0 : ∑ p ∈ (prefixSet n k ×ˢ prefixSet n k).filter (fun p ↦ H.Adj p.1 p.2),
      (x p.1 - x p.2) = 0 := Finset.sum_involution (fun p _ ↦ p.swap) (fun p _ ↦ by simp)
    (fun p _ hne hswap ↦ hne (by simp [(Prod.ext_iff.mp hswap.symm).1]))
    (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩) (fun p _ ↦ Prod.swap_swap p)
  have hext : ∑ i ∈ prefixSet n k,
      ∑ j ∈ (H.neighborFinset i).filter (· ∉ prefixSet n k), (x i - x j) =
      ∑ p ∈ prefixCutPairs H k, (x p.1 - x p.2) := by
    rw [prefixCutPairs_def, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl
  rw [hint, hint0, zero_add, hext]

/-! ### 2. Cut Subsets, Walk Difference Bounds, and Order-Reversal Symmetry -/

private def CutBounded {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q < n → prefixCutSum G x q ≤ 1
private lemma sum_subset_cut_le_one {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x) {q : ℕ} (hq1 : 1 ≤ q) (hqn : q < n)
    {E : Finset (Fin n × Fin n)} (hE : E ⊆ prefixCutPairs G q) :
    ∑ e ∈ E, (x e.1 - x e.2) ≤ 1 := by
  refine (le_of_le_of_eq (Finset.sum_le_sum_of_subset_of_nonneg hE fun e he _ ↦ ?_)
    (prefixCutSum_def G x q).symm).trans (hcut q hq1 hqn)
  rw [mem_prefixCutPairs] at he; exact sub_nonneg.mpr (hx (Fin.le_def.mpr (he.1.le.trans he.2.1)))
private lemma adj_sub_le_one {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → ℝ}
    (hx : Antitone x) (hcut : CutBounded G x) {u v : Fin n} (hadj : G.Adj u v) :
    x u - x v ≤ 1 := by
  classical
  by_cases huv : u < v
  · have hlt : u.val < v.val := huv
    have hvn : v.val < n := v.isLt
    simpa using sum_subset_cut_le_one hx hcut (by omega) (by omega)
      (Finset.singleton_subset_iff.mpr ((mem_prefixCutPairs (k := u.val + 1)
        (p := (u, v))).mpr ⟨by dsimp only; omega, by dsimp only; omega, hadj⟩))
  · linarith [hx (le_of_not_gt huv)]
private lemma walk_sub_le_length {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → ℝ}
    (hx : Antitone x) (hcut : CutBounded G x) {a b : Fin n} (w : G.Walk a b) :
    x a - x b ≤ w.length := by
  induction w with
  | nil => simp
  | cons hadj _ ih =>
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; linarith [adj_sub_le_one hx hcut hadj]
private lemma sub_le_dist {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) {x : Fin n → ℝ}
    (hx : Antitone x) (hcut : CutBounded G x) (a b : Fin n) : x a - x b ≤ G.dist a b :=
  let ⟨w, hw⟩ := hG.exists_walk_length_eq_dist a b
  (walk_sub_le_length hx hcut w).trans_eq (by exact_mod_cast hw)
private lemma dist_le_one_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (hadj : G.Adj a b) : G.dist a b ≤ 1 := (G.dist_le hadj.toWalk).trans_eq (by simp)
private lemma exists_cut_edge_of_walk {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {q : ℕ} {a b : Fin n} (w : G.Walk a b) (ha : a.val < q) (hb : q ≤ b.val) :
    ∃ u v : Fin n, u.val < q ∧ q ≤ v.val ∧ G.Adj u v ∧
      G.dist a u + 1 + G.dist v b ≤ w.length := by
  induction w with
  | nil => omega
  | @cons a c b hadj w' ih =>
    by_cases hc : q ≤ c.val
    · refine ⟨a, c, ha, hc, hadj, ?_⟩
      simp only [dist_self, zero_add, Walk.length_cons]; have := G.dist_le w'; omega
    · obtain ⟨u, v, hu, hv, huv, hlen⟩ := ih (Nat.lt_of_not_le hc) hb
      have := hG.dist_triangle (u := a) (v := c) (w := u); have := dist_le_one_of_adj hadj
      refine ⟨u, v, hu, hv, huv, ?_⟩; simp only [Walk.length_cons]; omega
private def revGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) := G.comap Fin.revPerm
private def revIso {n : ℕ} (G : SimpleGraph (Fin n)) : revGraph G ≃g G :=
  { toEquiv := Fin.revPerm, map_rel_iff' := Iff.rfl }
private lemma revGraph_adj {n : ℕ} {G : SimpleGraph (Fin n)} {i j : Fin n} :
    (revGraph G).Adj i j ↔ G.Adj i.rev j.rev := Iff.rfl
private lemma revGraph_revGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    revGraph (revGraph G) = G := by ext a b; simp [revGraph_adj]
private lemma revGraph_connected {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    (revGraph G).Connected :=
  have := hG.nonempty
  ⟨fun i j ↦ let ⟨w⟩ := hG i.rev j.rev
    ⟨(w.map (revIso G).symm.toHom).copy (Fin.rev_rev i) (Fin.rev_rev j)⟩⟩
private lemma revGraph_dist {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (revGraph G).dist i j = G.dist i.rev j.rev := ((revIso G).dist_eq i j).symm
private def revVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ -x i.rev
private lemma antitone_revVec {n : ℕ} {x : Fin n → ℝ} (hx : Antitone x) : Antitone (revVec x) :=
  fun _ _ hij ↦ neg_le_neg (hx (Fin.rev_le_rev.mpr hij))
private lemma prefixCutSum_revGraph {n : ℕ} (H : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    {q : ℕ} (hq : q ≤ n) : prefixCutSum (revGraph H) (revVec x) (n - q) = prefixCutSum H x q := by
  classical
  simp only [prefixCutSum_def]
  refine Finset.sum_bij (fun p _ ↦ (p.2.rev, p.1.rev)) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ by simp only [Prod.ext_iff, Fin.rev_inj] at h; exact Prod.ext h.2 h.1)
    (fun p hp ↦ ⟨(p.2.rev, p.1.rev), ?_, by simp⟩)
    (fun _ _ ↦ by simp [revVec, sub_eq_add_neg, add_comm])
  · rw [mem_prefixCutPairs] at hp ⊢; dsimp only
    have := hp.1; have := hp.2.1; have := p.1.isLt; have := p.2.isLt
    simp only [Fin.val_rev]; exact ⟨by omega, by omega, (revGraph_adj.mp hp.2.2).symm⟩
  · rw [mem_prefixCutPairs] at hp ⊢; dsimp only
    have := hp.1; have := hp.2.1; have := p.1.isLt; have := p.2.isLt
    have hadj : (revGraph H).Adj p.2.rev p.1.rev := by
      rw [revGraph_adj, Fin.rev_rev, Fin.rev_rev]; exact hp.2.2.symm
    simp only [Fin.val_rev]; exact ⟨by omega, by omega, hadj⟩
private lemma revGraph_hcut {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → ℝ}
    (hcut : CutBounded G x) : CutBounded (revGraph G) (revVec x) := fun q hq1 hqn ↦ by
  rw [show q = n - (n - q) by omega, prefixCutSum_revGraph G x (by omega)]
  exact hcut (n - q) (by omega) (by omega)

/-! ### 3. Distance Layers, Predecessors, Contiguity, and Anchor Vertices -/

private lemma prefixSet_nonempty {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (prefixSet n k).Nonempty := ⟨⟨0, by omega⟩, by simp; omega⟩
private lemma complSet_nonempty {n k : ℕ} (hkn : k < n) :
    (complSet n k).Nonempty := ⟨⟨k, hkn⟩, by simp⟩
private noncomputable def distToCompl {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (u : Fin n) : ℕ :=
  if h : (complSet n k).Nonempty then ((complSet n k).image (G.dist u)).min' (h.image _) else 0
private noncomputable def distToPrefix {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (w : Fin n) : ℕ :=
  if h : (prefixSet n k).Nonempty then ((prefixSet n k).image (G.dist w)).min' (h.image _) else 0
private noncomputable def layerA {n : ℕ} (G : SimpleGraph (Fin n)) (k r : ℕ) : Finset (Fin n) :=
  (prefixSet n k).filter fun u ↦ distToCompl G k u = r
private noncomputable def layerB {n : ℕ} (G : SimpleGraph (Fin n)) (k rp : ℕ) : Finset (Fin n) :=
  (complSet n k).filter fun w ↦ distToPrefix G k w = rp
private noncomputable def layerPairCutSum {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ)
    (k l r rp : ℕ) : ℝ :=
  ∑ p ∈ (layerA G k r ×ˢ layerB G k rp).filter (fun p ↦ G.dist p.1 p.2 ≤ l), (x p.1 - x p.2)
private lemma exists_mem_complSet_dist_eq {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (hkn : k < n) (u : Fin n) : ∃ w ∈ complSet n k, G.dist u w = distToCompl G k u := by
  have hne := complSet_nonempty hkn
  exact Finset.mem_image.mp (by simp only [distToCompl, hne, ↓reduceDIte]; exact Finset.min'_mem ..)
private lemma distToCompl_le {n : ℕ} (G : SimpleGraph (Fin n)) {k : ℕ} {w : Fin n}
    (hw : w ∈ complSet n k) (u : Fin n) : distToCompl G k u ≤ G.dist u w := by
  have hne : (complSet n k).Nonempty := ⟨w, hw⟩
  simp only [distToCompl, hne, ↓reduceDIte]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
private lemma distToPrefix_le {n : ℕ} (G : SimpleGraph (Fin n)) {k : ℕ} {u : Fin n}
    (hu : u ∈ prefixSet n k) (w : Fin n) : distToPrefix G k w ≤ G.dist w u := by
  have hne : (prefixSet n k).Nonempty := ⟨u, hu⟩; simp only [distToPrefix, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)
private lemma one_le_distToCompl {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {k : ℕ} (hkn : k < n) {u : Fin n} (hu : u ∈ prefixSet n k) : 1 ≤ distToCompl G k u := by
  obtain ⟨w, hw, hdist⟩ := exists_mem_complSet_dist_eq G k hkn u
  rw [← hdist]; refine hG.pos_dist_of_ne fun heq ↦ ?_
  rw [heq] at hu; simp only [mem_prefixSet, mem_complSet] at hu hw; omega
private lemma mem_complSet_rev {n k : ℕ} (hk : k ≤ n) {u : Fin n} :
    u.rev ∈ complSet n (n - k) ↔ u ∈ prefixSet n k := by
  simp only [mem_complSet, mem_prefixSet, Fin.val_rev]; have := u.isLt; omega
private lemma mem_prefixSet_rev {n k : ℕ} (hk : k ≤ n) {w : Fin n} :
    w.rev ∈ prefixSet n (n - k) ↔ w ∈ complSet n k := by
  simp only [mem_prefixSet, mem_complSet, Fin.val_rev]; have := w.isLt; omega
private lemma distToPrefix_eq_rev {n : ℕ} (G : SimpleGraph (Fin n)) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) (w : Fin n) : distToPrefix G k w = distToCompl (revGraph G) (n - k) w.rev := by
  have h1 := prefixSet_nonempty hk1 hkn
  have h2 : (complSet n (n - k)).Nonempty := complSet_nonempty (by omega)
  have himg : (prefixSet n k).image (G.dist w) =
      (complSet n (n - k)).image ((revGraph G).dist w.rev) := by
    ext d; simp only [Finset.mem_image]
    exact ⟨fun ⟨u, hu, hd⟩ ↦ ⟨u.rev, (mem_complSet_rev hkn.le).mpr hu, by
        rw [revGraph_dist, Fin.rev_rev, Fin.rev_rev, hd]⟩,
      fun ⟨v, hv, hd⟩ ↦ ⟨v.rev, (mem_complSet_rev hkn.le).mp (by simpa using hv), by
        rwa [revGraph_dist, Fin.rev_rev] at hd⟩⟩
  simp [distToPrefix, h1, distToCompl, h2, himg]
private lemma mem_layerB_iff_rev {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {rp : ℕ} {w : Fin n} :
    w ∈ layerB G k rp ↔ w.rev ∈ layerA (revGraph G) (n - k) rp := by
  simp [layerB, layerA, mem_prefixSet_rev hkn.le, distToPrefix_eq_rev G hk1 hkn]
private lemma mem_layerA_iff_rev {n : ℕ} {G : SimpleGraph (Fin n)} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {r : ℕ} {u : Fin n} :
    u ∈ layerA G k r ↔ u.rev ∈ layerB (revGraph G) (n - k) r := by
  have h := @mem_layerB_iff_rev n (revGraph G) (n - k) (by omega) (by omega) r u.rev
  rw [Fin.rev_rev, show n - (n - k) = k by omega, revGraph_revGraph] at h; exact h.symm
private lemma card_layerB_eq_rev {n : ℕ} (G : SimpleGraph (Fin n)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (rp : ℕ) : #(layerB G k rp) = #(layerA (revGraph G) (n - k) rp) :=
  Finset.card_bij (fun w _ ↦ w.rev) (fun _ hw ↦ (mem_layerB_iff_rev hk1 hkn).mp hw)
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
    (fun v hv ↦ ⟨v.rev, (mem_layerB_iff_rev hk1 hkn).mpr (by simpa using hv), Fin.rev_rev v⟩)
private lemma layerPairCutSum_rev {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (l r rp : ℕ) :
    layerPairCutSum G x k l r rp = layerPairCutSum (revGraph G) (revVec x) (n - k) l rp r := by
  simp only [layerPairCutSum]
  refine Finset.sum_bij (fun p _ ↦ (p.2.rev, p.1.rev)) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ by simp only [Prod.ext_iff, Fin.rev_inj] at h; exact Prod.ext h.2 h.1)
    (fun p hp ↦ ⟨(p.2.rev, p.1.rev), ?_, by simp⟩)
    (fun _ _ ↦ by simp [revVec, sub_eq_add_neg, add_comm])
  · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨(mem_layerB_iff_rev hk1 hkn).mp hp.1.2, (mem_layerA_iff_rev hk1 hkn).mp hp.1.1⟩,
      by rw [revGraph_dist, Fin.rev_rev, Fin.rev_rev, dist_comm]; exact hp.2⟩
  · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨(mem_layerA_iff_rev hk1 hkn).mpr (by simpa using hp.1.2),
      (mem_layerB_iff_rev hk1 hkn).mpr (by simpa using hp.1.1)⟩, ?_⟩
    have hd := hp.2; rwa [revGraph_dist, dist_comm] at hd
private lemma exists_adj_mem_layerA_pred {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {k r : ℕ} (hkn : k < n) (hr : 2 ≤ r) {u : Fin n} (hu : u ∈ layerA G k r) :
    ∃ v ∈ layerA G k (r - 1), G.Adj u v := by
  simp only [layerA, Finset.mem_filter] at hu
  obtain ⟨w, hw, hdist⟩ := exists_mem_complSet_dist_eq G k hkn u; rw [hu.2] at hdist
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w; rw [hdist] at hp
  match p with
  | .nil => simp at hp; omega
  | .cons (v := v) hadj p' =>
    simp only [Walk.length_cons] at hp
    have hvn : ¬ k ≤ v.val := fun hvk ↦ by
      have := distToCompl_le G (mem_complSet.mpr hvk) u; have := dist_le_one_of_adj hadj; omega
    have hle : distToCompl G k v ≤ r - 1 := by
      have := distToCompl_le G hw v; have := G.dist_le p'; omega
    have hge : r - 1 ≤ distToCompl G k v := by
      obtain ⟨w', hw', _⟩ := exists_mem_complSet_dist_eq G k hkn v
      have : r ≤ G.dist u w' := hu.2 ▸ distToCompl_le G hw' u
      have := hG.dist_triangle (u := u) (v := v) (w := w'); have := dist_le_one_of_adj hadj; omega
    exact ⟨v, Finset.mem_filter.mpr ⟨mem_prefixSet.mpr (Nat.lt_of_not_ge hvn),
      le_antisymm hle hge⟩, hadj⟩
private noncomputable def maxLayerA {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  if h : (prefixSet n k).Nonempty then ((prefixSet n k).image (distToCompl G k)).max' (h.image _)
  else 0
private noncomputable def maxLayerB {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  maxLayerA (revGraph G) (n - k)
private lemma distToCompl_le_maxLayerA {n : ℕ} (G : SimpleGraph (Fin n)) {k : ℕ}
    {u : Fin n} (hu : u ∈ prefixSet n k) : distToCompl G k u ≤ maxLayerA G k := by
  have hne : (prefixSet n k).Nonempty := ⟨u, hu⟩
  simp only [maxLayerA, hne, ↓reduceDIte]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hu)
private lemma distToPrefix_le_maxLayerB {n : ℕ} (G : SimpleGraph (Fin n)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {w : Fin n} (hw : w ∈ complSet n k) :
    distToPrefix G k w ≤ maxLayerB G k :=
  distToPrefix_eq_rev G hk1 hkn w ▸
    distToCompl_le_maxLayerA (revGraph G) ((mem_prefixSet_rev hkn.le).mpr hw)
private lemma one_le_maxLayerA {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) : 1 ≤ maxLayerA G k :=
  let ⟨_, hu⟩ := prefixSet_nonempty hk1 hkn
  (one_le_distToCompl hG hkn hu).trans (distToCompl_le_maxLayerA G hu)
private lemma one_le_maxLayerB {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {k : ℕ} (_hk1 : 1 ≤ k) (hkn : k < n) : 1 ≤ maxLayerB G k :=
  one_le_maxLayerA (revGraph_connected hG) (by omega) (by omega)
private lemma layerA_nonempty {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) {k r : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hr1 : 1 ≤ r) (hrR : r ≤ maxLayerA G k) :
    (layerA G k r).Nonempty := by
  suffices ∀ d : ℕ, d ≤ maxLayerA G k - 1 → (layerA G k (maxLayerA G k - d)).Nonempty by
    simpa [Nat.sub_sub_self hrR] using this (maxLayerA G k - r) (by omega)
  intro d hd; induction d with
  | zero =>
    have hne := prefixSet_nonempty hk1 hkn
    have hmem : maxLayerA G k ∈ (prefixSet n k).image (distToCompl G k) := by
      simp only [maxLayerA, hne, ↓reduceDIte]; exact Finset.max'_mem _ _
    obtain ⟨u, hu, hdu⟩ := Finset.mem_image.mp hmem
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hdu⟩⟩
  | succ d ih =>
    obtain ⟨u, hu⟩ := ih (by omega)
    obtain ⟨v, hv, _⟩ := exists_adj_mem_layerA_pred hG hkn (by omega) hu
    exact ⟨v, (show maxLayerA G k - d - 1 = maxLayerA G k - (d + 1) by omega) ▸ hv⟩
private lemma layerB_nonempty {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) {k rp : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hr1 : 1 ≤ rp) (hrR : rp ≤ maxLayerB G k) :
    (layerB G k rp).Nonempty := by
  rw [← Finset.card_pos, card_layerB_eq_rev G hk1 hkn, Finset.card_pos]
  exact layerA_nonempty (revGraph_connected hG) (by omega) (by omega) hr1 hrR
private lemma sum_card_layerA {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {k : ℕ} (hkn : k < n) : ∑ r ∈ Finset.Icc 1 (maxLayerA G k), #(layerA G k r) = k := by
  have hbi : (Finset.Icc 1 (maxLayerA G k)).biUnion (layerA G k) = prefixSet n k := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_Icc, layerA, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hu, _⟩ ↦ hu, fun hu ↦ ⟨distToCompl G k u,
      ⟨one_le_distToCompl hG hkn hu, distToCompl_le_maxLayerA G hu⟩, hu, rfl⟩⟩
  have hdisj : (Finset.Icc 1 (maxLayerA G k) : Set ℕ).PairwiseDisjoint (layerA G k) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hu1 hu2 ↦
      hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
  rw [← Finset.card_biUnion hdisj, hbi, card_prefixSet hkn.le]
private lemma sum_card_layerB {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∑ rp ∈ Finset.Icc 1 (maxLayerB G k), #(layerB G k rp) = n - k := by
  rw [← sum_card_layerA (revGraph_connected hG) (k := n - k) (by omega), maxLayerB]
  exact Finset.sum_congr rfl fun rp _ ↦ card_layerB_eq_rev G hk1 hkn rp
private lemma prefixCutSum_graphPower_eq_sum_layerPairCutSum {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (x : Fin n → ℝ) {k l : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    prefixCutSum (G.graphPower l) x k =
      ∑ rc ∈ (Finset.Icc 1 (min (maxLayerA G k) l) ×ˢ
          Finset.Icc 1 (min (maxLayerB G k) l)).filter (fun rc ↦ rc.1 + rc.2 ≤ l + 1),
        layerPairCutSum G x k l rc.1 rc.2 := by
  classical
  rw [prefixCutSum_def]
  let idxSet : Finset (ℕ × ℕ) := (Finset.Icc 1 (min (maxLayerA G k) l) ×ˢ
    Finset.Icc 1 (min (maxLayerB G k) l)).filter (fun rc ↦ rc.1 + rc.2 ≤ l + 1)
  let cellSet : ℕ × ℕ → Finset (Fin n × Fin n) := fun rc ↦
    (layerA G k rc.1 ×ˢ layerB G k rc.2).filter (fun p ↦ G.dist p.1 p.2 ≤ l)
  have hbi : idxSet.biUnion cellSet = prefixCutPairs (G.graphPower l) k := by
    ext p; simp only [idxSet, cellSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, mem_prefixCutPairs, graphPower_adj]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, _⟩, _, ⟨hp1, hp2⟩, hdist⟩
      simp only [layerA, layerB, Finset.mem_filter, mem_prefixSet, mem_complSet] at hp1 hp2
      rw [← Reachable.coe_dist_eq_edist (hG p.1 p.2)]
      exact ⟨hp1.1, hp2.1, fun h ↦ by rw [h] at hp1; omega, by exact_mod_cast hdist⟩
    · rintro ⟨hp1, hp2, _, hedist⟩
      rw [← Reachable.coe_dist_eq_edist (hG p.1 p.2)] at hedist
      have hdist : G.dist p.1 p.2 ≤ l := by exact_mod_cast hedist
      have hp1_mem : p.1 ∈ prefixSet n k := mem_prefixSet.mpr hp1
      have hp2_mem : p.2 ∈ complSet n k := mem_complSet.mpr hp2
      obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist p.1 p.2
      obtain ⟨u, v, hu, hv, huv, hlen⟩ := exists_cut_edge_of_walk hG w hp1 hp2
      have hr_le : distToCompl G k p.1 ≤ G.dist p.1 u + 1 := by
        have := distToCompl_le G (mem_complSet.mpr hv) p.1
        have := hG.dist_triangle (u := p.1) (v := u) (w := v)
        have := dist_le_one_of_adj huv; omega
      have hrp_le : distToPrefix G k p.2 ≤ 1 + G.dist v p.2 := by
        have h1 := distToPrefix_le G (mem_prefixSet.mpr hu) p.2; rw [dist_comm] at h1
        have := hG.dist_triangle (u := u) (v := v) (w := p.2)
        have := dist_le_one_of_adj huv; omega
      have hrp1 : 1 ≤ distToPrefix G k p.2 := distToPrefix_eq_rev G hk1 hkn p.2 ▸
        one_le_distToCompl (revGraph_connected hG) (by omega)
          ((mem_prefixSet_rev hkn.le).mpr hp2_mem)
      exact ⟨(distToCompl G k p.1, distToPrefix G k p.2),
        ⟨⟨⟨one_le_distToCompl hG hkn hp1_mem, le_min (distToCompl_le_maxLayerA G hp1_mem)
          (by omega)⟩, ⟨hrp1, le_min (distToPrefix_le_maxLayerB G hk1 hkn hp2_mem) (by omega)⟩⟩,
         by omega⟩, by simp only [layerA, layerB, Finset.mem_filter]; exact
          ⟨⟨⟨hp1_mem, trivial⟩, ⟨hp2_mem, trivial⟩⟩, hdist⟩⟩
  have hdisj : (idxSet : Set (ℕ × ℕ)).PairwiseDisjoint cellSet :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp1 hp2 ↦ by
      simp only [cellSet, layerA, layerB, Finset.mem_filter, Finset.mem_product] at hp1 hp2
      exact hne (Prod.ext (hp1.1.1.2.symm.trans hp2.1.1.2) (hp1.1.2.2.symm.trans hp2.1.2.2))
  rw [← hbi, Finset.sum_biUnion hdisj]; rfl
private lemma exists_adj_layerB_one_of_layerA_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {k : ℕ} (hkn : k < n) {u : Fin n} (hu : u ∈ layerA G k 1) :
    ∃ w ∈ layerB G k 1, G.Adj u w := by
  simp only [layerA, Finset.mem_filter] at hu
  obtain ⟨w, hw, hdw⟩ := exists_mem_complSet_dist_eq G k hkn u
  have hadj : G.Adj u w := dist_eq_one_iff_adj.mp (hdw.trans hu.2)
  have hk1 : 1 ≤ k := by have := mem_prefixSet.mp hu.1; omega
  have hw1 : 1 ≤ distToPrefix G k w := distToPrefix_eq_rev G hk1 hkn w ▸
    one_le_distToCompl (revGraph_connected hG) (by omega) ((mem_prefixSet_rev hkn.le).mpr hw)
  exact ⟨w, Finset.mem_filter.mpr ⟨hw, le_antisymm
    ((distToPrefix_le G hu.1 w).trans (dist_le_one_of_adj hadj.symm)) hw1⟩, hadj⟩
private lemma exists_adj_layerA_one_of_layerB_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {w : Fin n}
    (hw : w ∈ layerB G k 1) : ∃ u ∈ layerA G k 1, G.Adj u w := by
  obtain ⟨v, hv, hadj⟩ := exists_adj_layerB_one_of_layerA_one (revGraph_connected hG)
    (k := n - k) (by omega) ((mem_layerB_iff_rev hk1 hkn).mp hw)
  have hu : v.rev ∈ layerA G k 1 := by
    have h := (mem_layerB_iff_rev (G := revGraph G) (k := n - k) (by omega) (by omega)).mp hv
    rwa [revGraph_revGraph, show n - (n - k) = k by omega] at h
  have hadj' := revGraph_adj.mp hadj; rw [Fin.rev_rev] at hadj'; exact ⟨v.rev, hu, hadj'.symm⟩
private noncomputable def anchorA {n : ℕ} (G : SimpleGraph (Fin n)) (k r : ℕ) (hn : 0 < n) :
    Fin n := if h : (layerA G k r).Nonempty then (layerA G k r).min' h else ⟨0, hn⟩
private noncomputable def anchorB {n : ℕ} (G : SimpleGraph (Fin n)) (k rp : ℕ) (hn : 0 < n) :
    Fin n := (anchorA (revGraph G) (n - k) rp hn).rev
private lemma anchorA_mem {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {k r : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hr1 : 1 ≤ r) (hrR : r ≤ maxLayerA G k) :
    anchorA G k r (by omega) ∈ layerA G k r := by
  have hne := layerA_nonempty hG hk1 hkn hr1 hrR
  simp only [anchorA, hne, ↓reduceDIte]; exact Finset.min'_mem _ hne
private lemma anchorA_le {n : ℕ} (G : SimpleGraph (Fin n)) {k r : ℕ} (hn : 0 < n)
    {u : Fin n} (hu : u ∈ layerA G k r) : anchorA G k r hn ≤ u := by
  have hne : (layerA G k r).Nonempty := ⟨u, hu⟩
  simp only [anchorA, hne, ↓reduceDIte]; exact Finset.min'_le _ _ hu
private lemma anchorB_mem {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {k rp : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hr1 : 1 ≤ rp) (hrR : rp ≤ maxLayerB G k) :
    anchorB G k rp (by omega) ∈ layerB G k rp := by
  rw [anchorB, mem_layerB_iff_rev hk1 hkn, Fin.rev_rev]
  exact anchorA_mem (revGraph_connected hG) (by omega) (by omega) hr1 hrR
private lemma le_anchorB {n : ℕ} (G : SimpleGraph (Fin n)) {k rp : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {w : Fin n} (hw : w ∈ layerB G k rp) :
    w ≤ anchorB G k rp (by omega) := by
  rw [anchorB, ← Fin.rev_le_rev, Fin.rev_rev]
  exact anchorA_le (revGraph G) (by omega) ((mem_layerB_iff_rev hk1 hkn).mp hw)
private lemma anchor_one_sub_le_one {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) : x (anchorA G k 1 (by omega)) - x (anchorB G k 1 (by omega)) ≤ 1 := by
  classical
  let s1 := anchorA G k 1 (by omega); let t1 := anchorB G k 1 (by omega)
  have hs1 := anchorA_mem hG hk1 hkn le_rfl (one_le_maxLayerA hG hk1 hkn)
  have ht1 := anchorB_mem hG hk1 hkn le_rfl (one_le_maxLayerB hG hk1 hkn)
  obtain ⟨w1, hw1, hadj1⟩ := exists_adj_layerB_one_of_layerA_one hG hkn hs1
  obtain ⟨u2, hu2, hadj2⟩ := exists_adj_layerA_one_of_layerB_one hG hk1 hkn ht1
  have he1 : (s1, w1) ∈ prefixCutPairs G k := mem_prefixCutPairs.mpr
    ⟨mem_prefixSet.mp (Finset.mem_filter.mp hs1).1,
     mem_complSet.mp (Finset.mem_filter.mp hw1).1, hadj1⟩
  have he2 : (u2, t1) ∈ prefixCutPairs G k := mem_prefixCutPairs.mpr
    ⟨mem_prefixSet.mp (Finset.mem_filter.mp hu2).1,
     mem_complSet.mp (Finset.mem_filter.mp ht1).1, hadj2⟩
  have huw : x w1 ≤ x u2 := hx (Fin.le_def.mpr
    ((mem_prefixSet.mp (Finset.mem_filter.mp hu2).1).le.trans
      (mem_complSet.mp (Finset.mem_filter.mp hw1).1)))
  change x s1 - x t1 ≤ 1; by_cases heq : (s1, w1) = (u2, t1)
  · rw [← (Prod.mk.inj heq).2]
    simpa using sum_subset_cut_le_one hx hcut hk1 hkn (Finset.singleton_subset_iff.mpr he1)
  · have hsub : ({(s1, w1), (u2, t1)} : Finset (Fin n × Fin n)) ⊆ prefixCutPairs G k := by
      intro e he; rcases Finset.mem_insert.mp he with rfl | h
      · exact he1
      · exact Finset.mem_singleton.mp h ▸ he2
    have hsum := sum_subset_cut_le_one hx hcut hk1 hkn hsub
    rw [Finset.sum_pair heq] at hsum; linarith
private lemma anchorA_sub_one_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x) {k r : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) (hr1 : 1 ≤ r) (hrR : r ≤ maxLayerA G k) :
    x (anchorA G k r (by omega)) - x (anchorA G k 1 (by omega)) ≤ (r - 1 : ℕ) := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hprev := ih (by omega) (by omega)
      obtain ⟨v, hv, hadj⟩ := exists_adj_mem_layerA_pred hG hkn (by omega)
        (anchorA_mem hG hk1 hkn hr1 hrR)
      have hv' : v ∈ layerA G k m := by simpa using hv
      have hcast : (((m + 1 - 1 : ℕ) : ℝ)) = ((m - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show m + 1 - 1 = (m - 1) + 1 by omega)
      linarith [adj_sub_le_one hx hcut hadj, hx (anchorA_le G (by omega) hv')]
private lemma anchorB_one_sub_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x) {k rp : ℕ} (_hk1 : 1 ≤ k)
    (hkn : k < n) (hr1 : 1 ≤ rp) (hrR : rp ≤ maxLayerB G k) :
    x (anchorB G k 1 (by omega)) - x (anchorB G k rp (by omega)) ≤ (rp - 1 : ℕ) := by
  have h := anchorA_sub_one_le (revGraph_connected hG) (antitone_revVec hx)
    (revGraph_hcut hcut) (k := n - k) (r := rp) (by omega) (by omega) hr1 hrR
  simp only [anchorB, revVec] at h ⊢; linarith
private lemma sum_layerA_sub_anchorA_pred_le_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x) {k r : ℕ}
    (_hk1 : 1 ≤ k) (hkn : k < n) (hr2 : 2 ≤ r) (_hrR : r ≤ maxLayerA G k) :
    ∑ i ∈ layerA G k r, (x i - x (anchorA G k (r - 1) (by omega))) ≤ 1 := by
  classical
  let s := anchorA G k (r - 1) (by omega); let F := (layerA G k r).filter (· < s)
  rw [← Finset.sum_filter_add_sum_filter_not (layerA G k r) (· < s)]
  have hnonpos : ∑ i ∈ (layerA G k r).filter (¬ · < s), (x i - x s) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ sub_nonpos.mpr (hx (le_of_not_gt (Finset.mem_filter.mp hi).2))
  have hlt1 : ∑ i ∈ F, (x i - x s) ≤ 1 := by
    by_cases hF : F.Nonempty
    · obtain ⟨i0, hi0⟩ := hF
      have hi0_lt : i0.val < s.val := (Finset.mem_filter.mp hi0).2
      have hchoose : ∀ i : Fin n, i ∈ F → ∃ v ∈ layerA G k (r - 1), G.Adj i v :=
        fun i hi ↦ exists_adj_mem_layerA_pred hG hkn hr2 (Finset.mem_filter.mp hi).1
      let fn : Fin n → Fin n := fun i ↦ if hi : i ∈ F then (hchoose i hi).choose else i
      have hfn_spec : ∀ i ∈ F, fn i ∈ layerA G k (r - 1) ∧ G.Adj i (fn i) := fun i hi ↦ by
        simp only [fn, hi, ↓reduceDIte]; exact (hchoose i hi).choose_spec
      have himg_sub : F.image (fun i ↦ (i, fn i)) ⊆ prefixCutPairs G s.val := by
        intro e he; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
        exact mem_prefixCutPairs.mpr ⟨(Finset.mem_filter.mp hi).2,
          anchorA_le G (by omega) (hfn_spec i hi).1, (hfn_spec i hi).2⟩
      exact (Finset.sum_le_sum fun i hi ↦ by
        linarith [hx (anchorA_le G (by omega) (hfn_spec i hi).1)]).trans
        ((Finset.sum_image (f := fun e : Fin n × Fin n ↦ x e.1 - x e.2)
          (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)).symm.trans_le
          (sum_subset_cut_le_one hx hcut (by omega) s.isLt himg_sub))
    · simp [Finset.not_nonempty_iff_eq_empty.mp hF]
  change (∑ i ∈ F, (x i - x s)) + ∑ i ∈ (layerA G k r).filter (¬ · < s), (x i - x s) ≤ 1
  linarith
private lemma sum_anchorB_pred_sub_layerB_le_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x) {k rp : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hr2 : 2 ≤ rp) (hrR : rp ≤ maxLayerB G k) :
    ∑ j ∈ layerB G k rp, (x (anchorB G k (rp - 1) (by omega)) - x j) ≤ 1 := by
  refine le_of_eq_of_le (Finset.sum_bij (fun j _ ↦ j.rev)
    (fun _ hj ↦ (mem_layerB_iff_rev hk1 hkn).mp hj) (fun _ _ _ _ heq ↦ Fin.rev_inj.mp heq)
    (fun i hi ↦ ⟨i.rev, (mem_layerB_iff_rev hk1 hkn).mpr (by simpa using hi), Fin.rev_rev i⟩)
    (fun _ _ ↦ by simp [anchorB, revVec, sub_eq_add_neg, add_comm]))
    (sum_layerA_sub_anchorA_pred_le_one (revGraph_connected hG) (antitone_revVec hx)
      (revGraph_hcut hcut) (k := n - k) (r := rp) (by omega) (by omega) hr2 hrR)

/-! ### 4. Distance-Layer Cell Bounds -/

private lemma layerPairCutSum_le_prod {n : ℕ} (G : SimpleGraph (Fin n)) {x : Fin n → ℝ}
    (hx : Antitone x) (k l r rp : ℕ) :
    layerPairCutSum G x k l r rp ≤ ∑ p ∈ layerA G k r ×ˢ layerB G k rp, (x p.1 - x p.2) := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦ ?_
  simp only [Finset.mem_product, layerA, layerB, Finset.mem_filter, mem_prefixSet,
    mem_complSet] at hp
  exact sub_nonneg.mpr (hx (Fin.le_def.mpr (hp.1.1.le.trans hp.2.1)))
private lemma cell_ge_two_ge_two_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x) {k l r rp : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) (hr2 : 2 ≤ r) (hrR : r ≤ maxLayerA G k) (hrp2 : 2 ≤ rp)
    (hrpR : rp ≤ maxLayerB G k) :
    layerPairCutSum G x k l r rp ≤ ((r + rp - 3 : ℕ) : ℝ) * #(layerA G k r) * #(layerB G k rp) +
      #(layerA G k r) + #(layerB G k rp) := by
  set s := anchorA G k (r - 1) (by omega); set t := anchorB G k (rp - 1) (by omega)
  have hst : x s - x t ≤ ((r + rp - 3 : ℕ) : ℝ) := by
    have h1 := anchorA_sub_one_le hG hx hcut hk1 hkn (r := r - 1) (by omega) (by omega)
    have h2 := anchor_one_sub_le_one hG hx hcut hk1 hkn
    have h3 := anchorB_one_sub_le hG hx hcut hk1 hkn (rp := rp - 1) (by omega) (by omega)
    have hcast : (((r - 1 - 1 : ℕ) : ℝ)) + 1 + ((rp - 1 - 1 : ℕ) : ℝ) = ((r + rp - 3 : ℕ) : ℝ) :=
      by exact_mod_cast (show (r - 1 - 1) + 1 + (rp - 1 - 1) = r + rp - 3 by omega)
    linarith
  have hA := sum_layerA_sub_anchorA_pred_le_one hG hx hcut hk1 hkn hr2 hrR
  have hB := sum_anchorB_pred_sub_layerB_le_one hG hx hcut hk1 hkn hrp2 hrpR
  refine (layerPairCutSum_le_prod G hx k l r rp).trans ?_
  have heq : ∀ p : Fin n × Fin n,
      x p.1 - x p.2 = (x s - x t) + (x p.1 - x s) + (x t - x p.2) := fun _ ↦ by ring
  simp_rw [heq, Finset.sum_add_distrib]
  simp only [Finset.sum_product, Finset.sum_const, Finset.card_product, Nat.cast_mul, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hab := mul_le_mul_of_nonneg_left hst
    (mul_nonneg (Nat.cast_nonneg #(layerA G k r)) (Nat.cast_nonneg #(layerB G k rp)))
  have := Nat.cast_nonneg (α := ℝ) #(layerA G k r)
  have := Nat.cast_nonneg (α := ℝ) #(layerB G k rp); nlinarith
private lemma cell_ge_two_one_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x) {k l r : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) (hr2 : 2 ≤ r) (hrR : r ≤ maxLayerA G k) :
    layerPairCutSum G x k l r 1 ≤
      ((r - 1 : ℕ) : ℝ) * #(layerA G k r) * #(layerB G k 1) + #(layerB G k 1) := by
  set s := anchorA G k (r - 1) (by omega); set t1 := anchorB G k 1 (by omega)
  have hst1 : x s - x t1 ≤ ((r - 1 : ℕ) : ℝ) := by
    have h1 := anchorA_sub_one_le hG hx hcut hk1 hkn (r := r - 1) (by omega) (by omega)
    have h2 := anchor_one_sub_le_one hG hx hcut hk1 hkn
    have hcast : (((r - 1 - 1 : ℕ) : ℝ)) + 1 = ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (r - 1 - 1) + 1 = r - 1 by omega)
    linarith
  have hA := sum_layerA_sub_anchorA_pred_le_one hG hx hcut hk1 hkn hr2 hrR
  refine (layerPairCutSum_le_prod G hx k l r 1).trans ?_; rw [Finset.sum_product_right]
  refine (Finset.sum_le_sum (g := fun _ ↦ ((r - 1 : ℕ) : ℝ) * #(layerA G k r) + 1) fun j hj ↦
    ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hjt1 : x t1 ≤ x j := hx (le_anchorB G hk1 hkn hj)
  have hstep : ∑ i ∈ layerA G k r, (x i - x j) ≤
      ∑ i ∈ layerA G k r, (((r - 1 : ℕ) : ℝ) + (x i - x s)) :=
    Finset.sum_le_sum fun i _ ↦ by linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hstep; linarith
private lemma card_layerB_rev_symm {n : ℕ} (G : SimpleGraph (Fin n)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (r : ℕ) : #(layerB (revGraph G) (n - k) r) = #(layerA G k r) := by
  rw [card_layerB_eq_rev (revGraph G) (by omega) (by omega), revGraph_revGraph,
    show n - (n - k) = k by omega]
private lemma cell_one_ge_two_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x) {k l rp : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) (hrp2 : 2 ≤ rp) (hrpR : rp ≤ maxLayerB G k) :
    layerPairCutSum G x k l 1 rp ≤
      ((rp - 1 : ℕ) : ℝ) * #(layerA G k 1) * #(layerB G k rp) + #(layerA G k 1) := by
  rw [layerPairCutSum_rev G x hk1 hkn]
  have h := cell_ge_two_one_le (revGraph_connected hG) (antitone_revVec hx)
    (revGraph_hcut hcut) (k := n - k) (l := l) (r := rp) (by omega) (by omega) hrp2 hrpR
  rw [← card_layerB_eq_rev G hk1 hkn rp, card_layerB_rev_symm G hk1 hkn 1] at h; linarith
private lemma cell_one_one_le_one_of_card_layerA_eq_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x)
    {k l : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (ha1 : #(layerA G k 1) = 1) :
    layerPairCutSum G x k l 1 1 ≤ 1 := by
  classical
  obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp ha1
  refine (layerPairCutSum_le_prod G hx k l 1 1).trans ?_
  rw [hu0, Finset.singleton_product, Finset.sum_map]
  have himg_sub : (layerB G k 1).image (fun j ↦ (u0, j)) ⊆ prefixCutPairs G k := by
    intro e he; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u, hu, hadj⟩ := exists_adj_layerA_one_of_layerB_one hG hk1 hkn hj
    have hu_eq : u = u0 := Finset.mem_singleton.mp (hu0 ▸ hu); subst hu_eq
    have hu0_mem : u ∈ layerA G k 1 := hu0 ▸ Finset.mem_singleton_self u
    exact mem_prefixCutPairs.mpr ⟨mem_prefixSet.mp (Finset.mem_filter.mp hu0_mem).1,
      mem_complSet.mp (Finset.mem_filter.mp hj).1, hadj⟩
  exact (Finset.sum_image (f := fun e : Fin n × Fin n ↦ x e.1 - x e.2)
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)).symm.trans_le
    (sum_subset_cut_le_one hx hcut hk1 hkn himg_sub)
private lemma cell_one_one_le_one_of_card_one {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x)
    {k l : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (h1 : #(layerA G k 1) = 1 ∨ #(layerB G k 1) = 1) :
    layerPairCutSum G x k l 1 1 ≤ 1 := by
  rcases h1 with ha1 | hb1
  · exact cell_one_one_le_one_of_card_layerA_eq_one hG hx hcut hk1 hkn ha1
  · rw [layerPairCutSum_rev G x hk1 hkn]; rw [card_layerB_eq_rev G hk1 hkn 1] at hb1
    exact cell_one_one_le_one_of_card_layerA_eq_one (revGraph_connected hG)
      (antitone_revVec hx) (revGraph_hcut hcut) (by omega) (by omega) hb1
private lemma sum_Ico_sub_consecutive (f : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v) :
    ∑ c ∈ Finset.Ico u v, (f c - f (c + 1)) = f u - f v := by
  induction v with
  | zero => simp [Nat.le_zero.mp huv]
  | succ v ih =>
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]; ring
private lemma cell_one_one_le_max {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x)
    {k l : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    layerPairCutSum G x k l 1 1 ≤ max #(layerA G k 1) #(layerB G k 1) := by
  classical
  set A1 := layerA G k 1; set B1 := layerB G k 1; set a1 := #A1; set b1 := #B1
  have ha1_pos : 1 ≤ a1 := Finset.card_pos.mpr
    (layerA_nonempty hG hk1 hkn le_rfl (one_le_maxLayerA hG hk1 hkn))
  have hb1_pos : 1 ≤ b1 := Finset.card_pos.mpr
    (layerB_nonempty hG hk1 hkn le_rfl (one_le_maxLayerB hG hk1 hkn))
  have hdisjAB : Disjoint A1 B1 := Finset.disjoint_left.mpr fun u huA huB ↦ by
    have := mem_prefixSet.mp (Finset.mem_filter.mp huA).1
    have := mem_complSet.mp (Finset.mem_filter.mp huB).1; omega
  set U := A1 ∪ B1; set q := #U
  have hq_eq : q = a1 + b1 := Finset.card_union_of_disjoint hdisjAB
  let z : Fin q ↪o Fin n := U.orderEmbOfFin rfl
  have hz_mem : ∀ idx : Fin q, z idx ∈ U := fun idx ↦ U.orderEmbOfFin_mem rfl idx
  have hIA_sub : (prefixSet q a1).image z ⊆ A1 := by
    intro v hv; obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hv; by_contra hnotA
    have hzB : z idx ∈ B1 := (Finset.mem_union.mp (hz_mem idx)).resolve_left hnotA
    have hsubB : (insert idx (complSet q a1)).image z ⊆ B1 := by
      intro w hw; obtain ⟨idx', hidx', rfl⟩ := Finset.mem_image.mp hw
      rcases Finset.mem_insert.mp hidx' with rfl | hcompl
      · exact hzB
      · have hle := Fin.le_def.mpr ((mem_prefixSet.mp hidx).le.trans (mem_complSet.mp hcompl))
        have hval := (mem_complSet.mp (Finset.mem_filter.mp hzB).1).trans (z.monotone hle)
        exact (Finset.mem_union.mp (hz_mem idx')).resolve_left fun hA' ↦
          not_lt_of_ge hval (mem_prefixSet.mp (Finset.mem_filter.mp hA').1)
    have hnotC : idx ∉ complSet q a1 := by rw [mem_complSet]; have := mem_prefixSet.mp hidx; omega
    have hcard := Finset.card_le_card hsubB; rw [Finset.card_image_of_injective _ z.injective,
      Finset.card_insert_of_notMem hnotC, card_complSet (by omega)] at hcard; omega
  have hIA_eq : (prefixSet q a1).image z = A1 := Finset.eq_of_subset_of_card_le hIA_sub
    (by rw [Finset.card_image_of_injective _ z.injective, card_prefixSet (by omega)])
  have hIB_sub : (complSet q a1).image z ⊆ B1 := by
    intro w hw; obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hw
    refine (Finset.mem_union.mp (hz_mem idx)).resolve_left fun hA ↦ ?_
    obtain ⟨idxA, hidxA, heq⟩ := Finset.mem_image.mp (hIA_eq.symm ▸ hA); cases z.injective heq
    have := mem_prefixSet.mp hidxA; have := mem_complSet.mp hidx; omega
  have hIB_eq : (complSet q a1).image z = B1 := Finset.eq_of_subset_of_card_le hIB_sub
    (by rw [Finset.card_image_of_injective _ z.injective, card_complSet (by omega)]; omega)
  let zNat : ℕ → Fin n := fun c ↦ if hc : c < q then z ⟨c, hc⟩ else ⟨0, by omega⟩
  let f : ℕ → ℝ := fun c ↦ x (zNat c)
  have hf_nonneg : ∀ c : ℕ, c < q - 1 → 0 ≤ f c - f (c + 1) := fun c hc ↦ by
    have hc1 : c < q := by omega
    have hc2 : c + 1 < q := by omega
    simpa only [f, zNat, hc1, hc2, ↓reduceDIte, sub_nonneg] using
      hx (z.monotone (Fin.mk_le_mk.mpr (by omega)))
  have hzA_mem : ∀ m : ℕ, m < a1 → zNat m ∈ A1 := fun m hm ↦ by
    have hmq : m < q := by omega
    simpa only [zNat, hmq, ↓reduceDIte, ← hIA_eq] using
      Finset.mem_image.mpr ⟨⟨m, hmq⟩, mem_prefixSet.mpr hm, rfl⟩
  have hzB_mem : ∀ m : ℕ, a1 ≤ m → m < q → zNat m ∈ B1 := fun m ha hm ↦ by
    simpa only [zNat, hm, ↓reduceDIte, ← hIB_eq] using
      Finset.mem_image.mpr ⟨⟨m, hm⟩, mem_complSet.mpr ha, rfl⟩
  let Ec : ℕ → Finset (Fin n × Fin n) := fun c ↦
    (prefixCutPairs G k).filter fun e ↦ e.1 ≤ zNat c ∧ zNat (c + 1) ≤ e.2
  have hEc_card : ∀ c ∈ Finset.range (q - 1), min (c + 1) (q - 1 - c) ≤ #(Ec c) := by
    intro c hc; have hcq : c < q - 1 := Finset.mem_range.mp hc
    have hcq1 : c < q := by omega
    have hcq2 : c + 1 < q := by omega
    by_cases hca : c + 1 ≤ a1
    · have hch : ∀ m < c + 1, ∃ w ∈ B1, G.Adj (zNat m) w := fun m hm ↦
        exists_adj_layerB_one_of_layerA_one hG hkn (hzA_mem m (hm.trans_le hca))
      let wm : ℕ → Fin n := fun m ↦ if hm : m < c + 1 then (hch m hm).choose else ⟨0, by omega⟩
      have hsub : (Finset.range (c + 1)).image (fun m ↦ (zNat m, wm m)) ⊆ Ec c := by
        intro e he; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
        have hmc : m < c + 1 := Finset.mem_range.mp hm
        have hspec : wm m ∈ B1 ∧ G.Adj (zNat m) (wm m) := by
          simp only [wm, hmc, ↓reduceDIte]; exact (hch m hmc).choose_spec
        have hmq : m < q := by omega
        obtain ⟨idxB, hidxB, hw_eq⟩ := Finset.mem_image.mp (hIB_eq ▸ hspec.1)
        refine Finset.mem_filter.mpr ⟨mem_prefixCutPairs.mpr
          ⟨mem_prefixSet.mp (Finset.mem_filter.mp (hzA_mem m (hmc.trans_le hca))).1,
           mem_complSet.mp (Finset.mem_filter.mp hspec.1).1, hspec.2⟩, ?_, ?_⟩
        · simp only [zNat, hmq, hcq1, ↓reduceDIte]; exact z.monotone (Fin.mk_le_mk.mpr (by omega))
        · simp only [zNat, hcq2, ↓reduceDIte, ← hw_eq]; have := mem_complSet.mp hidxB
          exact z.monotone (Fin.le_def.mpr (by dsimp only; omega))
      have hinj : Set.InjOn (fun m : ℕ ↦ (zNat m, wm m)) (Finset.range (c + 1)) :=
        fun m1 hm1 m2 hm2 h ↦ by
          have h1 : m1 < q := by have := Finset.mem_range.mp hm1; omega
          have h2 : m2 < q := by have := Finset.mem_range.mp hm2; omega
          have hzeq := (Prod.mk.inj h).1; simp only [zNat, h1, h2, ↓reduceDIte] at hzeq
          exact Fin.mk.inj_iff.mp (z.injective hzeq)
      have hcard := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
      rw [Finset.card_range] at hcard; omega
    · have hch : ∀ m ∈ Finset.Ico (c + 1) q, ∃ u ∈ A1, G.Adj u (zNat m) := fun m hm ↦
        exists_adj_layerA_one_of_layerB_one hG hk1 hkn
          (hzB_mem m (by have := (Finset.mem_Ico.mp hm).1; omega) (Finset.mem_Ico.mp hm).2)
      let um : ℕ → Fin n := fun m ↦
        if hm : m ∈ Finset.Ico (c + 1) q then (hch m hm).choose else ⟨0, by omega⟩
      have hsub : (Finset.Ico (c + 1) q).image (fun m ↦ (um m, zNat m)) ⊆ Ec c := by
        intro e he; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
        have hspec : um m ∈ A1 ∧ G.Adj (um m) (zNat m) := by
          simp only [um, hm, ↓reduceDIte]; exact (hch m hm).choose_spec
        have hmq : m < q := (Finset.mem_Ico.mp hm).2; have hcm := (Finset.mem_Ico.mp hm).1
        obtain ⟨idxA, hidxA, hu_eq⟩ := Finset.mem_image.mp (hIA_eq ▸ hspec.1)
        refine Finset.mem_filter.mpr ⟨mem_prefixCutPairs.mpr
          ⟨mem_prefixSet.mp (Finset.mem_filter.mp hspec.1).1,
           mem_complSet.mp (Finset.mem_filter.mp (hzB_mem m (by omega) hmq)).1, hspec.2⟩, ?_, ?_⟩
        · simp only [zNat, hcq1, ↓reduceDIte, ← hu_eq]; have := mem_prefixSet.mp hidxA
          exact z.monotone (Fin.le_def.mpr (by dsimp only; omega))
        · simp only [zNat, hcq2, hmq, ↓reduceDIte]; exact z.monotone (Fin.mk_le_mk.mpr hcm)
      have hinj : Set.InjOn (fun m : ℕ ↦ (um m, zNat m)) (Finset.Ico (c + 1) q) :=
        fun m1 hm1 m2 hm2 heq ↦ by
          have h1 := (Finset.mem_Ico.mp hm1).2; have h2 := (Finset.mem_Ico.mp hm2).2
          have hzeq := (Prod.mk.inj heq).2; simp only [zNat, h1, h2, ↓reduceDIte] at hzeq
          exact Fin.mk.inj_iff.mp (z.injective hzeq)
      have hcard := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
      rw [Nat.card_Ico] at hcard; omega
  refine (layerPairCutSum_le_prod G hx k l 1 1).trans ?_
  have hprod_eq : ∑ p ∈ A1 ×ˢ B1, (x p.1 - x p.2) =
      ∑ idxA ∈ prefixSet q a1, ∑ idxB ∈ complSet q a1, (f idxA.val - f idxB.val) := by
    rw [← hIA_eq, ← hIB_eq, Finset.sum_product, Finset.sum_image (fun _ _ _ _ h ↦ z.injective h)]
    exact Finset.sum_congr rfl fun idxA _ ↦ (Finset.sum_image (fun _ _ _ _ h ↦
      z.injective h)).trans (Finset.sum_congr rfl fun idxB _ ↦ by
        simp [f, zNat, idxA.isLt, idxB.isLt])
  have htele : ∑ idxA ∈ prefixSet q a1, ∑ idxB ∈ complSet q a1, (f idxA.val - f idxB.val) =
      ∑ c ∈ Finset.range (q - 1),
        ((min a1 (c + 1) * min b1 (q - 1 - c) : ℕ) : ℝ) * (f c - f (c + 1)) := by
    have hstep : ∀ idxA ∈ prefixSet q a1, ∀ idxB ∈ complSet q a1,
        f idxA.val - f idxB.val = ∑ c ∈ Finset.range (q - 1),
          if idxA.val ≤ c ∧ c + 1 ≤ idxB.val then f c - f (c + 1) else 0 := fun idxA hA idxB hB ↦ by
      rw [← sum_Ico_sub_consecutive f ((mem_prefixSet.mp hA).le.trans (mem_complSet.mp hB)),
        ← Finset.sum_filter]
      exact Finset.sum_congr (by
        ext c; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
        have := idxB.isLt; omega) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl fun idxA hA ↦ Finset.sum_congr rfl (hstep idxA hA)]
    simp_rw [Finset.sum_comm (s := complSet q a1)]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcq : c < q - 1 := Finset.mem_range.mp hc
    have hinner : ∀ idxA : Fin q, (∑ idxB ∈ complSet q a1,
        if idxA.val ≤ c ∧ c + 1 ≤ idxB.val then f c - f (c + 1) else 0) = if idxA.val ≤ c then
          (#((complSet q a1).filter (fun idxB ↦ c + 1 ≤ idxB.val)) : ℝ) * (f c - f (c + 1))
        else 0 := fun idxA ↦ by
      by_cases hA : idxA.val ≤ c <;>
        simp only [hA, true_and, false_and, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul]
    simp only [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, ← mul_assoc]
    have hcA : (prefixSet q a1).filter (fun idxA ↦ idxA.val ≤ c) = prefixSet q (min a1 (c + 1)) :=
      by ext idx; simp only [Finset.mem_filter, mem_prefixSet]; omega
    have hcB : (complSet q a1).filter (fun idxB ↦ c + 1 ≤ idxB.val) = complSet q (max a1 (c + 1)) :=
      by ext idx; simp only [Finset.mem_filter, mem_complSet]; omega
    rw [hcA, hcB, card_prefixSet (by omega), card_complSet (by omega),
      show q - max a1 (c + 1) = min b1 (q - 1 - c) by omega, Nat.cast_mul]
  have hmul_le : ∀ c : ℕ, min a1 (c + 1) * min b1 (q - 1 - c) ≤
      max a1 b1 * min (c + 1) (q - 1 - c) := fun c ↦ by
    by_cases h : c + 1 ≤ q - 1 - c
    · rw [Nat.min_eq_left h]; exact (Nat.mul_le_mul (Nat.min_le_right _ _)
        (Nat.min_le_left _ _)).trans ((Nat.mul_le_mul_left _ (le_max_right _ _)).trans_eq
          (Nat.mul_comm _ _))
    · rw [Nat.min_eq_right (le_of_not_ge h)]; exact (Nat.mul_le_mul (Nat.min_le_left _ _)
        (Nat.min_le_right _ _)).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hsum_gaps : ∑ c ∈ Finset.range (q - 1),
      ((min (c + 1) (q - 1 - c) : ℕ) : ℝ) * (f c - f (c + 1)) ≤ 1 := by
    calc ∑ c ∈ Finset.range (q - 1), ((min (c + 1) (q - 1 - c) : ℕ) : ℝ) * (f c - f (c + 1))
        ≤ ∑ c ∈ Finset.range (q - 1), (#(Ec c) : ℝ) * (f c - f (c + 1)) :=
          Finset.sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hEc_card c hc)) (hf_nonneg c (Finset.mem_range.mp hc))
      _ = ∑ c ∈ Finset.range (q - 1), ∑ _e ∈ Ec c, (f c - f (c + 1)) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ e ∈ prefixCutPairs G k,
            ∑ c ∈ (Finset.range (q - 1)).filter (fun c ↦ e.1 ≤ zNat c ∧ zNat (c + 1) ≤ e.2),
              (f c - f (c + 1)) := by simp_rw [Ec, Finset.sum_filter]; rw [Finset.sum_comm]
      _ ≤ ∑ e ∈ prefixCutPairs G k, (x e.1 - x e.2) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          set Ce := (Finset.range (q - 1)).filter fun c ↦ e.1 ≤ zNat c ∧ zNat (c + 1) ≤ e.2
          by_cases hCe : Ce.Nonempty
          · set c0 := Ce.min' hCe; set c1 := Ce.max' hCe
            have hc0_mem := Finset.min'_mem Ce hCe; have hc1_mem := Finset.max'_mem Ce hCe
            have hc1_lt := Finset.mem_range.mp (Finset.mem_filter.mp hc1_mem).1
            have hstep_le := Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Ico c0 (c1 + 1))
              (fun c hc ↦ Finset.mem_Ico.mpr ⟨Finset.min'_le Ce c hc,
                Nat.lt_succ_of_le (Finset.le_max' Ce c hc)⟩) fun c hc _ ↦
              hf_nonneg c (by have := (Finset.mem_Ico.mp hc).2; omega)
            rw [sum_Ico_sub_consecutive f (Nat.le_succ_of_le (Finset.min'_le Ce c1 hc1_mem))]
              at hstep_le; dsimp only [f] at hstep_le
            linarith [hx (Finset.mem_filter.mp hc0_mem).2.1, hx (Finset.mem_filter.mp hc1_mem).2.2]
          · rw [Finset.not_nonempty_iff_eq_empty.mp hCe, Finset.sum_empty]
            rw [mem_prefixCutPairs] at he
            exact sub_nonneg.mpr (hx (Fin.le_def.mpr (he.1.le.trans he.2.1)))
      _ ≤ 1 := sum_subset_cut_le_one hx hcut hk1 hkn Finset.Subset.rfl
  rw [hprod_eq, htele]
  refine (Finset.sum_le_sum (g := fun c ↦ ((max a1 b1 : ℕ) : ℝ) *
      (((min (c + 1) (q - 1 - c) : ℕ) : ℝ) * (f c - f (c + 1)))) fun c hc ↦ ?_).trans ?_
  · rw [← mul_assoc, ← Nat.cast_mul]; exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hmul_le c)) (hf_nonneg c (Finset.mem_range.mp hc))
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum_gaps (Nat.cast_nonneg _)).trans_eq (mul_one _)
private lemma walk_unsnoc {V : Type*} {H : SimpleGraph V} {a b : V} (p : H.Walk a b)
    (hp : 1 ≤ p.length) : ∃ (c : V) (w : H.Walk a c), H.Adj c b ∧ w.length = p.length - 1 := by
  induction p with
  | nil => simp at hp
  | cons hadj p' ih => cases p' with
    | nil => exact ⟨_, .nil, hadj, rfl⟩
    | cons _ _ =>
      obtain ⟨c, w', hc, hlen⟩ := ih (by simp)
      exact ⟨c, .cons hadj w', hc, by simp only [Walk.length_cons] at hlen ⊢; omega⟩
private lemma exists_cell_l_one_midpoints {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {k l : ℕ} (hkn : k < n) (hl : 3 ≤ l) {i j : Fin n}
    (hi : i ∈ layerA G k l) (hj : j ∈ layerB G k 1) (hd : G.dist i j ≤ l) :
    ∃ u1 u2 : Fin n, G.Adj i u1 ∧ G.Adj u2 j ∧ u1 ∈ prefixSet n k ∧ u2 ∈ layerA G k 1 ∧
      (∃ w : G.Walk u1 u2, w.length = l - 2) ∧
      ∀ a : Fin n, G.dist a u2 ≤ l - 2 → a ∉ layerA G k l := by
  simp only [layerA, layerB, Finset.mem_filter] at hi hj
  have hd_eq : G.dist i j = l := le_antisymm hd (hi.2 ▸ distToCompl_le G hj.1 i)
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist i j; rw [hd_eq] at hw
  match w with
  | .nil => simp at hw; omega
  | .cons (v := u1) hadj1 w' =>
    simp only [Walk.length_cons] at hw
    obtain ⟨u2, w_mid, hadj2, hw_len⟩ := walk_unsnoc w' (by omega)
    have hw_mid_len : w_mid.length = l - 2 := by omega
    have hu1_pref : u1 ∈ prefixSet n k := by
      by_contra hnot; have := dist_le_one_of_adj hadj1
      have := hi.2 ▸ distToCompl_le G (mem_complSet.mpr (not_lt.mp (mt mem_prefixSet.mpr hnot))) i
      omega
    have hu2_pref : u2 ∈ prefixSet n k := by
      by_contra hnot
      have := hi.2 ▸ distToCompl_le G (mem_complSet.mpr (not_lt.mp (mt mem_prefixSet.mpr hnot))) i
      have : G.dist i u2 ≤ l - 1 := (G.dist_le (Walk.cons hadj1 w_mid)).trans_eq
        (by rw [Walk.length_cons, hw_mid_len]; omega)
      omega
    have hu2_A1 : u2 ∈ layerA G k 1 := Finset.mem_filter.mpr ⟨hu2_pref,
      le_antisymm ((distToCompl_le G hj.1 u2).trans (dist_le_one_of_adj hadj2))
        (one_le_distToCompl hG hkn hu2_pref)⟩
    refine ⟨u1, u2, hadj1, hadj2, hu1_pref, hu2_A1, ⟨w_mid, hw_mid_len⟩, fun a ha ha_mem ↦ ?_⟩
    have : l ≤ G.dist a j := (Finset.mem_filter.mp ha_mem).2 ▸ distToCompl_le G hj.1 a
    have := hG.dist_triangle (u := a) (v := u2) (w := j); have := dist_le_one_of_adj hadj2; omega
private lemma cell_l_one_col_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x) {k l : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) (hl : 3 ≤ l) {j : Fin n} (hj : j ∈ layerB G k 1) (p1 p2 : Fin n → Fin n)
    {I : Finset (Fin n)} (hI_sub : I ⊆ layerA G k l)
    (hp_spec : ∀ i ∈ I, G.Adj i (p1 i) ∧ G.Adj (p2 i) j ∧ p1 i ∈ prefixSet n k ∧
      p2 i ∈ layerA G k 1 ∧ (∃ w : G.Walk (p1 i) (p2 i), w.length = l - 2) ∧
      ∀ a : Fin n, G.dist a (p2 i) ≤ l - 2 → a ∉ layerA G k l) :
    ∑ i ∈ I, (x i - x (p2 i)) ≤ ((l - 2 : ℕ) : ℝ) * #(layerA G k l) + 1 := by
  classical
  have hu12_le : ∀ i ∈ I, x (p1 i) - x (p2 i) ≤ ((l - 2 : ℕ) : ℝ) := fun i hi ↦
    let ⟨_, _, _, _, ⟨w, hw⟩, _⟩ := hp_spec i hi
    (walk_sub_le_length hx hcut w).trans_eq (by exact_mod_cast hw)
  set Ilt := I.filter fun i ↦ i < p1 i; set Ige := I.filter fun i ↦ ¬ i < p1 i
  have hIge : ∑ i ∈ Ige, (x i - x (p2 i)) ≤ ((l - 2 : ℕ) : ℝ) * #Ige :=
    (Finset.sum_le_sum (g := fun _ ↦ ((l - 2 : ℕ) : ℝ)) fun i hi ↦ by
      linarith [hx (le_of_not_gt (Finset.mem_filter.mp hi).2),
        hu12_le i (Finset.mem_filter.mp hi).1]).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hcut_sub : ∀ (J : Finset (Fin n)) (hJ : J.Nonempty), J ⊆ Ilt →
      ((J.filter (· < (J.image p1).min' (hJ.image p1))).image (fun i ↦ (i, p1 i))) ⊆
        prefixCutPairs G ((J.image p1).min' (hJ.image p1)).val := by
    intro J hJ hJsub e he; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    have hiJ : i ∈ J := (Finset.mem_filter.mp hi).1
    exact mem_prefixCutPairs.mpr ⟨(Finset.mem_filter.mp hi).2,
      Finset.min'_le _ _ (Finset.mem_image_of_mem p1 hiJ),
      (hp_spec i (Finset.mem_filter.mp (hJsub hiJ)).1).1⟩
  have hind : ∀ (m : ℕ) (J : Finset (Fin n)) (hJ : J.Nonempty), #J = m → J ⊆ Ilt →
      ∑ i ∈ J, (x i - x (p2 i)) ≤ ((l - 2 : ℕ) : ℝ) * #J +
        ∑ i ∈ J.filter (· < (J.image p1).min' (hJ.image p1)), (x i - x (p1 i)) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro J hJ hm hJsub; set sJ := (J.image p1).min' (hJ.image p1)
      obtain ⟨i0, hi0J, hi0_sJ : p1 i0 = sJ⟩ :=
        Finset.mem_image.mp (Finset.min'_mem _ (hJ.image p1))
      have hi0_lt : i0 < sJ := hi0_sJ ▸ (Finset.mem_filter.mp (hJsub hi0J)).2
      set J1 := J.filter (· < sJ); set J2 := J.filter (¬ · < sJ)
      have hi0_J1 : i0 ∈ J1 := Finset.mem_filter.mpr ⟨hi0J, hi0_lt⟩
      have hcardJ : #J1 + #J2 = #J := Finset.card_filter_add_card_filter_not (s := J) (· < sJ)
      have hcastJ : (#J1 : ℝ) + #J2 = #J := by exact_mod_cast hcardJ
      have hmulJ : ((l - 2 : ℕ) : ℝ) * #J1 + ((l - 2 : ℕ) : ℝ) * #J2 = ((l - 2 : ℕ) : ℝ) * #J := by
        rw [← hcastJ]; ring
      have hJ2_lt : #J2 < m := by have : 1 ≤ #J1 := Finset.card_pos.mpr ⟨i0, hi0_J1⟩; omega
      have hsumJ : ∑ i ∈ J, (x i - x (p2 i)) =
          (∑ i ∈ J1, (x i - x (p2 i))) + ∑ i ∈ J2, (x i - x (p2 i)) :=
        (Finset.sum_filter_add_sum_filter_not J (· < sJ) (fun i ↦ x i - x (p2 i))).symm
      have hJ1_bound : ∑ i ∈ J1, (x i - x (p2 i)) ≤
          ((l - 2 : ℕ) : ℝ) * #J1 + ∑ i ∈ J1, (x i - x (p1 i)) := by
        have hstep : ∑ i ∈ J1, (x i - x (p2 i)) ≤
            ∑ i ∈ J1, (((l - 2 : ℕ) : ℝ) + (x i - x (p1 i))) := Finset.sum_le_sum fun i hi ↦ by
          linarith [hu12_le i (Finset.mem_filter.mp (hJsub (Finset.mem_filter.mp hi).1)).1]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hstep; linarith
      by_cases hJ2 : J2.Nonempty
      · set sJ2 := (J2.image p1).min' (hJ2.image p1)
        obtain ⟨i2, hi2J2, hi2_sJ2 : p1 i2 = sJ2⟩ :=
          Finset.mem_image.mp (Finset.min'_mem _ (hJ2.image p1))
        have hsJ_lt_sJ2 : sJ < sJ2 := (le_of_not_gt (Finset.mem_filter.mp hi2J2).2).trans_lt
          (hi2_sJ2 ▸ (Finset.mem_filter.mp (hJsub (Finset.mem_filter.mp hi2J2).1)).2)
        have hsJ2_pos : 1 ≤ sJ2.val := by have : i0.val < sJ2.val := hi0_lt.trans hsJ_lt_sJ2; omega
        have hsJ2_pref : sJ2 ∈ prefixSet n k := hi2_sJ2 ▸
          (hp_spec i2 (Finset.mem_filter.mp (hJsub (Finset.mem_filter.mp hi2J2).1)).1).2.2.1
        set F2 := (J2.filter (· < sJ2)).image (fun i ↦ (i, p1 i))
        have hF2_sub := hcut_sub J2 hJ2 ((Finset.filter_subset _ J).trans hJsub)
        have hPhi2_eq : ∑ e ∈ F2, (x e.1 - x e.2) =
            ∑ i ∈ J2.filter (· < sJ2), (x i - x (p1 i)) :=
          Finset.sum_image (f := fun e : Fin n × Fin n ↦ x e.1 - x e.2)
            (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
        by_cases hbr : sJ2 ≤ p2 i0
        · obtain ⟨_, _, _, _, ⟨w0, hw0⟩, hnoAl⟩ := hp_spec i0 (Finset.mem_filter.mp (hJsub hi0J)).1
          obtain ⟨a, b, ha, hb, hab, hlen⟩ := exists_cut_edge_of_walk hG w0
            (hi0_sJ.symm ▸ hsJ_lt_sJ2) hbr
          have hab_notF2 : (a, b) ∉ F2 := by
            intro hmem; obtain ⟨ia, hia, heq⟩ := Finset.mem_image.mp hmem
            have ha_Al : a ∈ layerA G k l := (Prod.mk.inj heq).1 ▸ hI_sub
              (Finset.mem_filter.mp (hJsub (Finset.mem_filter.mp (Finset.mem_filter.mp hia).1).1)).1
            have := hG.dist_triangle (u := a) (v := b) (w := p2 i0)
            have := dist_le_one_of_adj hab; exact hnoAl a (by omega) ha_Al
          have hcut_ins := sum_subset_cut_le_one hx hcut hsJ2_pos sJ2.isLt
            (Finset.insert_subset_iff.mpr ⟨mem_prefixCutPairs (p := (a, b)).mpr ⟨ha, hb, hab⟩,
              hF2_sub⟩)
          rw [Finset.sum_insert hab_notF2, hPhi2_eq] at hcut_ins; dsimp only at hcut_ins
          have hi0_better : x i0 - x (p2 i0) ≤
              ((l - 2 : ℕ) : ℝ) + (x i0 - x (p1 i0)) - 1 + (x a - x b) := by
            have hcast : ((G.dist (p1 i0) a + G.dist b (p2 i0) + 1 : ℕ) : ℝ) ≤ ((l - 2 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (by omega)
            push_cast at hcast
            linarith [sub_le_dist hG hx hcut (p1 i0) a, sub_le_dist hG hx hcut b (p2 i0)]
          have hJ1_better : ∑ i ∈ J1, (x i - x (p2 i)) ≤
              ((l - 2 : ℕ) : ℝ) * #J1 + (∑ i ∈ J1, (x i - x (p1 i))) - 1 + (x a - x b) := by
            rw [← Finset.add_sum_erase J1 _ hi0_J1,
              ← Finset.add_sum_erase J1 (fun i ↦ x i - x (p1 i)) hi0_J1]
            have hs : ∑ i ∈ J1.erase i0, (x i - x (p2 i)) ≤
                ∑ i ∈ J1.erase i0, (((l - 2 : ℕ) : ℝ) + (x i - x (p1 i))) :=
              Finset.sum_le_sum fun i hi ↦ by linarith [hu12_le i (Finset.mem_filter.mp
                (hJsub (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1)).1]
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
            have hce : (#(J1.erase i0) : ℝ) + 1 = #J1 := by
              exact_mod_cast Finset.card_erase_add_one hi0_J1
            have : ((l - 2 : ℕ) : ℝ) * #(J1.erase i0) + ((l - 2 : ℕ) : ℝ) =
              ((l - 2 : ℕ) : ℝ) * #J1 := by rw [← hce]; ring
            linarith
          have hIH2 := ih #J2 hJ2_lt J2 hJ2 rfl ((Finset.filter_subset _ J).trans hJsub)
          rw [hsumJ]; linarith
        · have hu2_lt_sJ2 : p2 i0 < sJ2 := lt_of_not_ge hbr
          obtain ⟨_, hadj2_0, _, hu2_0_A1, _, _⟩ := hp_spec i0 (Finset.mem_filter.mp (hJsub hi0J)).1
          set eta := x (p2 i0) - x j
          have heta_le1 : eta ≤ 1 := by
            simpa [eta] using sum_subset_cut_le_one hx hcut hk1 hkn (Finset.singleton_subset_iff.mpr
              ((mem_prefixCutPairs (p := (p2 i0, j))).mpr
                ⟨mem_prefixSet.mp (Finset.mem_filter.mp hu2_0_A1).1,
                 mem_complSet.mp (Finset.mem_filter.mp hj).1, hadj2_0⟩))
          have he0_mem : (p2 i0, j) ∈ prefixCutPairs G sJ2.val := mem_prefixCutPairs.mpr
            ⟨hu2_lt_sJ2, (mem_prefixSet.mp hsJ2_pref).le.trans
              (mem_complSet.mp (Finset.mem_filter.mp hj).1), hadj2_0⟩
          have he0_notF2 : (p2 i0, j) ∉ F2 := by
            intro hmem; obtain ⟨ia, hia, heq⟩ := Finset.mem_image.mp hmem
            have hAl : p2 i0 ∈ layerA G k l := (Prod.mk.inj heq).1 ▸ hI_sub
              (Finset.mem_filter.mp (hJsub (Finset.mem_filter.mp (Finset.mem_filter.mp hia).1).1)).1
            have := (Finset.mem_filter.mp hu2_0_A1).2; have := (Finset.mem_filter.mp hAl).2; omega
          have hcut_ins := sum_subset_cut_le_one hx hcut hsJ2_pos sJ2.isLt
            (Finset.insert_subset_iff.mpr ⟨he0_mem, hF2_sub⟩)
          rw [Finset.sum_insert he0_notF2, hPhi2_eq] at hcut_ins; dsimp only at hcut_ins
          have hJ2_direct : ∑ i ∈ J2, (x i - x (p2 i)) ≤ ((l - 2 : ℕ) : ℝ) * #J2 := by
            have hs : ∑ i ∈ J2, (x i - x (p2 i)) ≤
                ∑ i ∈ J2, ((if i < sJ2 then x i - x (p1 i) else 0) + eta) :=
              Finset.sum_le_sum fun i hiJ2 ↦ by
                have hu2_pref := (hp_spec i (Finset.mem_filter.mp
                  (hJsub (Finset.mem_filter.mp hiJ2).1)).1).2.2.2.1
                have hu2_le_j := Fin.le_def.mpr ((mem_prefixSet.mp
                  (Finset.mem_filter.mp hu2_pref).1).le.trans
                  (mem_complSet.mp (Finset.mem_filter.mp hj).1))
                split_ifs with hlt
                · linarith [hx (Finset.min'_le _ _ (Finset.mem_image_of_mem p1 hiJ2)),
                    hx hu2_lt_sJ2.le, hx hu2_le_j]
                · linarith [hx (le_of_not_gt hlt), hx hu2_lt_sJ2.le, hx hu2_le_j]
            rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul] at hs
            have hJ2_ge1 : (1 : ℝ) ≤ #J2 := by exact_mod_cast Finset.card_pos.mpr hJ2
            have hl_ge1 : (1 : ℝ) ≤ ((l - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l - 2 by omega)
            nlinarith
          rw [hsumJ]; linarith
      · have hJ2_emp := Finset.not_nonempty_iff_eq_empty.mp hJ2
        rw [hJ2_emp, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hmulJ
        rw [hsumJ, hJ2_emp, Finset.sum_empty, add_zero]; linarith
  have hIlt : ∑ i ∈ Ilt, (x i - x (p2 i)) ≤ ((l - 2 : ℕ) : ℝ) * #Ilt + 1 := by
    by_cases hne : Ilt.Nonempty
    · have hmain := hind #Ilt Ilt hne rfl Finset.Subset.rfl
      set sI := (Ilt.image p1).min' (hne.image p1)
      obtain ⟨i0, hi0, hi0_sI : p1 i0 = sI⟩ :=
        Finset.mem_image.mp (Finset.min'_mem _ (hne.image p1))
      have hsI_pos : 1 ≤ sI.val := by
        have : i0.val < sI.val := hi0_sI ▸ (Finset.mem_filter.mp hi0).2; omega
      have htail : ∑ i ∈ Ilt.filter (· < sI), (x i - x (p1 i)) ≤ 1 :=
        (Finset.sum_image (f := fun e : Fin n × Fin n ↦ x e.1 - x e.2)
          (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)).symm.trans_le
          (sum_subset_cut_le_one hx hcut hsI_pos sI.isLt (hcut_sub Ilt hne Finset.Subset.rfl))
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Finset.card_empty]; norm_num
  have hIsplit := (Finset.sum_filter_add_sum_filter_not I (fun i ↦ i < p1 i)
    (fun i ↦ x i - x (p2 i))).symm
  have hIcard : (#Ilt : ℝ) + #Ige = #I := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := I) (fun i ↦ i < p1 i)
  have := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hI_sub)
  have := Nat.cast_nonneg (α := ℝ) (l - 2); nlinarith
private lemma cell_l_one_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x)
    {k l : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hl : 3 ≤ l) :
    layerPairCutSum G x k l l 1 ≤ ((l - 2 : ℕ) : ℝ) * #(layerA G k l) * #(layerB G k 1) +
      #(layerA G k l) + #(layerB G k 1) := by
  classical
  set P := (layerA G k l ×ˢ layerB G k 1).filter fun p ↦ G.dist p.1 p.2 ≤ l
  have hmid : ∀ i j : Fin n, ∃ u1 u2 : Fin n, (i, j) ∈ P →
      G.Adj i u1 ∧ G.Adj u2 j ∧ u1 ∈ prefixSet n k ∧ u2 ∈ layerA G k 1 ∧
        (∃ w : G.Walk u1 u2, w.length = l - 2) ∧
        ∀ a : Fin n, G.dist a u2 ≤ l - 2 → a ∉ layerA G k l := fun i j ↦ by
    by_cases hp : (i, j) ∈ P
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨u1, u2, h⟩ :=
        exists_cell_l_one_midpoints hG hkn hl hp1 hp2 (Finset.mem_filter.mp hp).2
      exact ⟨u1, u2, fun _ ↦ h⟩
    · exact ⟨i, i, fun h ↦ absurd h hp⟩
  let p1_fn : Fin n → Fin n → Fin n := fun i j ↦ (hmid i j).choose
  let p2_fn : Fin n → Fin n → Fin n := fun i j ↦ (hmid i j).choose_spec.choose
  have hp_spec : ∀ i j : Fin n, (i, j) ∈ P →
      G.Adj i (p1_fn i j) ∧ G.Adj (p2_fn i j) j ∧ p1_fn i j ∈ prefixSet n k ∧
      p2_fn i j ∈ layerA G k 1 ∧ (∃ w : G.Walk (p1_fn i j) (p2_fn i j), w.length = l - 2) ∧
      ∀ a : Fin n, G.dist a (p2_fn i j) ≤ l - 2 → a ∉ layerA G k l :=
    fun i j hp ↦ (hmid i j).choose_spec.choose_spec hp
  have hsplit : ∑ p ∈ P, (x p.1 - x p.2) =
      (∑ p ∈ P, (x p.1 - x (p2_fn p.1 p.2))) + ∑ p ∈ P, (x (p2_fn p.1 p.2) - x p.2) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpart2 : ∑ p ∈ P, (x (p2_fn p.1 p.2) - x p.2) ≤ #(layerA G k l) := by
    simp only [P, Finset.sum_filter, Finset.sum_product]; simp_rw [← Finset.sum_filter (M := ℝ)]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i hi ↦ ?_).trans_eq (by simp)
    let Bi := (layerB G k 1).filter fun j ↦ G.dist i j ≤ l
    have hsub : Bi.image (fun j ↦ (p2_fn i j, j)) ⊆ prefixCutPairs G k := by
      intro e he; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨_, hadj2, _, hu2_A1, _, _⟩ := hp_spec i j (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hi, (Finset.mem_filter.mp hj).1⟩, (Finset.mem_filter.mp hj).2⟩)
      exact mem_prefixCutPairs.mpr ⟨mem_prefixSet.mp (Finset.mem_filter.mp hu2_A1).1,
        mem_complSet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1, hadj2⟩
    exact (Finset.sum_image (f := fun e : Fin n × Fin n ↦ x e.1 - x e.2)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)).symm.trans_le
      (sum_subset_cut_le_one hx hcut hk1 hkn hsub)
  have hpart1 : ∑ p ∈ P, (x p.1 - x (p2_fn p.1 p.2)) ≤
      ((l - 2 : ℕ) : ℝ) * #(layerA G k l) * #(layerB G k 1) + #(layerB G k 1) := by
    simp only [P, Finset.sum_filter, Finset.sum_product_right]
    simp_rw [← Finset.sum_filter (M := ℝ)]
    refine (Finset.sum_le_sum (g := fun _ ↦ ((l - 2 : ℕ) : ℝ) * #(layerA G k l) + 1) fun j hj ↦
      cell_l_one_col_le hG hx hcut hk1 hkn hl hj (fun i ↦ p1_fn i j) (fun i ↦ p2_fn i j)
        (Finset.filter_subset _ _) fun i hi ↦ hp_spec i j (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).1, hj⟩,
           (Finset.mem_filter.mp hi).2⟩)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  change ∑ p ∈ P, (x p.1 - x p.2) ≤ _; linarith
private lemma cell_one_l_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x)
    {k l : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hl : 3 ≤ l) :
    layerPairCutSum G x k l 1 l ≤ ((l - 2 : ℕ) : ℝ) * #(layerA G k 1) * #(layerB G k l) +
      #(layerA G k 1) + #(layerB G k l) := by
  rw [layerPairCutSum_rev G x hk1 hkn]
  have h := cell_l_one_le (revGraph_connected hG) (antitone_revVec hx)
    (revGraph_hcut hcut) (k := n - k) (l := l) (by omega) (by omega) hl
  rw [← card_layerB_eq_rev G hk1 hkn l, card_layerB_rev_symm G hk1 hkn 1] at h; linarith

/-! ### 5. Algebraic Assembly and Main Distance-Power Cut Bounds -/

private def idxSet (l R Rp : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 R ×ˢ Finset.Icc 1 Rp).filter fun rc ↦ rc.1 + rc.2 ≤ l + 1
private def cellBound (l a1 b1 r rp ar brp : ℕ) : ℕ :=
  if r = 1 ∧ rp = 1 then (if a1 = 1 ∨ b1 = 1 then 1 else max a1 b1)
  else if rp = 1 then (if r < l then (r - 1) * ar * b1 + b1 else (l - 2) * ar * brp + ar + brp)
  else if r = 1 then (if rp < l then (rp - 1) * a1 * brp + a1 else (l - 2) * ar * brp + ar + brp)
  else (r + rp - 3) * ar * brp + ar + brp
private lemma cellBound_symm (l a1 b1 r rp ar brp : ℕ) :
    cellBound l b1 a1 rp r brp ar = cellBound l a1 b1 r rp ar brp := by
  unfold cellBound; by_cases hr : r = 1 <;> by_cases hrp : rp = 1
  · subst hr hrp; simp [or_comm, Nat.max_comm]
  · simp only [hr, hrp, and_false, false_and, ↓reduceIte]; split_ifs <;> ring
  · simp only [hr, hrp, and_false, false_and, ↓reduceIte]; split_ifs <;> ring
  · simp only [hr, hrp, and_false, ↓reduceIte, Nat.add_comm rp r]; ring
private lemma layerPairCutSum_le_cellBound {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {x : Fin n → ℝ} (hx : Antitone x) (hcut : CutBounded G x) {k l : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) (hl : 3 ≤ l) {rc : ℕ × ℕ}
    (hrc : rc ∈ idxSet l (min (maxLayerA G k) l) (min (maxLayerB G k) l)) :
    layerPairCutSum G x k l rc.1 rc.2 ≤ (cellBound l #(layerA G k 1) #(layerB G k 1) rc.1 rc.2
      #(layerA G k rc.1) #(layerB G k rc.2) : ℝ) := by
  rcases rc with ⟨r, rp⟩
  simp only [idxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, le_min_iff] at hrc
  rcases hrc with ⟨⟨⟨hr1, hrA, hrl⟩, ⟨hrp1, hrpB, hrpl⟩⟩, _⟩; unfold cellBound; dsimp only
  by_cases h11 : r = 1 ∧ rp = 1
  · rcases h11 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]; split_ifs with hcard
    · exact_mod_cast cell_one_one_le_one_of_card_one hG hx hcut hk1 hkn hcard
    · exact_mod_cast cell_one_one_le_max hG hx hcut hk1 hkn
  · simp only [h11, ↓reduceIte]; by_cases hrp : rp = 1
    · subst hrp; simp only [↓reduceIte]; split_ifs with hlt
      · push_cast; exact cell_ge_two_one_le hG hx hcut hk1 hkn (by omega) hrA
      · obtain rfl : r = l := by omega
        push_cast; exact cell_l_one_le hG hx hcut hk1 hkn hl
    · simp only [hrp, ↓reduceIte]; by_cases hr : r = 1
      · subst hr; simp only [↓reduceIte]; split_ifs with hlt
        · push_cast; exact cell_one_ge_two_le hG hx hcut hk1 hkn (by omega) hrpB
        · obtain rfl : rp = l := by omega
          push_cast; exact cell_one_l_le hG hx hcut hk1 hkn hl
      · simp only [hr, ↓reduceIte]; push_cast
        exact cell_ge_two_ge_two_le hG hx hcut hk1 hkn (by omega) hrA (by omega) hrpB
private lemma sum_idxSet_base11_le {l R Rp : ℕ} (hl : 3 ≤ l) (hR1 : 1 ≤ R) (hRl : R ≤ l)
    (hRp1 : 1 ≤ Rp) (hRpl : Rp ≤ l) :
    ∑ rc ∈ idxSet l R Rp, (rc.1 + rc.2 - 1) ≤ (l - 2) * R * Rp + R + Rp := by
  induction l generalizing R Rp with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m = 2
    · subst hm2; interval_cases R <;> interval_cases Rp <;> decide
    · have hm3 : 3 ≤ m := by omega
      set R' := min R m; set Rp' := min Rp m
      set D := (idxSet (m + 1) R Rp).filter fun rc ↦ rc.1 + rc.2 = m + 2
      have hrest : (idxSet (m + 1) R Rp).filter (fun rc ↦ ¬ rc.1 + rc.2 = m + 2) =
          idxSet m R' Rp' := by
        ext rc; simp only [idxSet, R', Rp', Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      rw [← Finset.sum_filter_add_sum_filter_not (idxSet (m + 1) R Rp)
        (fun rc ↦ rc.1 + rc.2 = m + 2), hrest]
      have hDsum : ∑ rc ∈ D, (rc.1 + rc.2 - 1) = #D * (m + 1) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ m + 1) fun rc hrc ↦ by
          have := (Finset.mem_filter.mp hrc).2; omega, Finset.sum_const, smul_eq_mul]
      have hDle : #D * (m + 1) ≤ R * Rp := by
        by_cases hsum : m + 2 ≤ R + Rp
        · have hsub : D.image Prod.fst ⊆ Finset.Icc (m + 2 - Rp) R := fun r hr ↦ by
            obtain ⟨rc, hrc, rfl⟩ := Finset.mem_image.mp hr
            simp only [D, idxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hrc ⊢
            omega
          have hinj : Set.InjOn Prod.fst (D : Set (ℕ × ℕ)) := fun a ha b hb heq ↦ by
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            exact Prod.ext heq (by omega)
          have hc : #D ≤ R + Rp - (m + 1) := by
            have h1 := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
            rw [Nat.card_Icc] at h1; omega
          refine (Nat.mul_le_mul_right (m + 1) hc).trans ?_
          zify [show m + 1 ≤ R + Rp by omega]; nlinarith
        · have hDemp : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun rc hrc ↦ by
            simp only [D, idxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hrc
            omega
          simp [hDemp]
      have hih : ∑ rc ∈ idxSet m R' Rp', (rc.1 + rc.2 - 1) ≤ (m - 2) * R * Rp + R + Rp :=
        (ih hm3 (by omega) (by omega) (by omega) (by omega)).trans
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left (m - 2)
            (Nat.min_le_left R m)) (Nat.min_le_left Rp m)) (Nat.min_le_left R m))
            (Nat.min_le_left Rp m))
      have hstep : (m - 2) * R * Rp + R * Rp = (m + 1 - 2) * R * Rp := by
        rw [show m + 1 - 2 = (m - 2) + 1 by omega, Nat.add_one_mul, Nat.add_mul]
      rw [hDsum]; omega
private lemma sum_cellBound_ones_le {l R Rp : ℕ} (hl : 3 ≤ l) (hR1 : 1 ≤ R) (hRl : R ≤ l)
    (hRp1 : 1 ≤ Rp) (hRpl : Rp ≤ l) :
    ∑ rc ∈ idxSet l R Rp, cellBound l 1 1 rc.1 rc.2 1 1 ≤
      (l - 2) * (∑ _r ∈ Finset.Icc 1 R, 1) * (∑ _rp ∈ Finset.Icc 1 Rp, 1) +
        (∑ _r ∈ Finset.Icc 1 R, 1) + (∑ _rp ∈ Finset.Icc 1 Rp, 1) := by
  have hpt : ∀ rc ∈ idxSet l R Rp, cellBound l 1 1 rc.1 rc.2 1 1 = rc.1 + rc.2 - 1 := by
    rintro ⟨r, rp⟩ hrc
    simp only [idxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hrc
    unfold cellBound; dsimp only; by_cases hr1 : r = 1 <;> by_cases hrp1 : rp = 1
    · subst hr1 hrp1; simp
    · subst hr1; simp only [hrp1, and_false, ↓reduceIte]; split_ifs <;> omega
    · subst hrp1; simp only [hr1, false_and, ↓reduceIte]; split_ifs <;> omega
    · simp only [hr1, hrp1, false_and, ↓reduceIte]; omega
  simp only [Finset.sum_congr rfl hpt, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
    show R + 1 - 1 = R by omega, show Rp + 1 - 1 = Rp by omega]
  exact sum_idxSet_base11_le hl hR1 hRl hRp1 hRpl
private lemma sum_idxSet_row {l R Rp r0 : ℕ} (hr0 : r0 ∈ Finset.Icc 1 R) (hr0l : r0 ≤ l)
    (f : ℕ → ℕ) : ∑ rc ∈ idxSet l R Rp, (if rc.1 = r0 then f rc.2 else 0) =
      ∑ rp ∈ Finset.Icc 1 (min Rp (l + 1 - r0)), f rp := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun rc _ ↦ rc.2)
    (fun rc hrc ↦ by
      simp only [idxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, le_min_iff] at hrc ⊢
      exact ⟨hrc.1.1.2.1, hrc.1.1.2.2, by have := hrc.2; have := hrc.1.2; omega⟩)
    (fun c1 hc1 c2 hc2 h ↦ Prod.ext
      ((Finset.mem_filter.mp hc1).2.trans (Finset.mem_filter.mp hc2).2.symm) h)
    (fun rp hrp ↦ ⟨(r0, rp), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hr0, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hrp).1,
        (Finset.mem_Icc.mp hrp).2.trans (Nat.min_le_left _ _)⟩⟩,
       by have := (Finset.mem_Icc.mp hrp).2.trans (Nat.min_le_right _ _); dsimp only; omega⟩,
      rfl⟩, rfl⟩)
    (fun _ _ ↦ rfl)
private lemma sum_cellBound_step_a {l R Rp : ℕ} (hl : 3 ≤ l) (_hR1 : 1 ≤ R) (hRl : R ≤ l)
    (hRp1 : 1 ≤ Rp) (hRpl : Rp ≤ l) (a b : ℕ → ℕ) (ha1 : 1 ≤ a 1)
    (hb : ∀ rp ∈ Finset.Icc 1 Rp, 1 ≤ b rp) {r0 : ℕ} (hr0 : r0 ∈ Finset.Icc 1 R)
    (hprev : ∑ rc ∈ idxSet l R Rp, cellBound l (a 1) (b 1) rc.1 rc.2 (a rc.1) (b rc.2) ≤
      (l - 2) * (∑ r ∈ Finset.Icc 1 R, a r) * (∑ rp ∈ Finset.Icc 1 Rp, b rp) +
        (∑ r ∈ Finset.Icc 1 R, a r) + (∑ rp ∈ Finset.Icc 1 Rp, b rp)) :
    let a' := Function.update a r0 (a r0 + 1)
    ∑ rc ∈ idxSet l R Rp, cellBound l (a' 1) (b 1) rc.1 rc.2 (a' rc.1) (b rc.2) ≤
      (l - 2) * (∑ r ∈ Finset.Icc 1 R, a' r) * (∑ rp ∈ Finset.Icc 1 Rp, b rp) +
        (∑ r ∈ Finset.Icc 1 R, a' r) + (∑ rp ∈ Finset.Icc 1 Rp, b rp) := by
  intro a'
  have hb1 : 1 ≤ b 1 := hb 1 (Finset.mem_Icc.mpr ⟨le_rfl, hRp1⟩)
  have hSA' : ∑ r ∈ Finset.Icc 1 R, a' r = (∑ r ∈ Finset.Icc 1 R, a r) + 1 := by
    rw [← Finset.add_sum_erase _ _ hr0, ← Finset.add_sum_erase _ a hr0]; dsimp only [a']
    rw [Function.update_self, Finset.sum_congr rfl fun r hr ↦
      Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _]; omega
  have hIcc1 : ∀ v : ℕ, 1 ≤ v → Finset.Icc 1 v = insert 1 (Finset.Icc 2 v) := fun v hv ↦ by
    ext rp; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  by_cases hr01 : r0 = 1
  · subst hr01
    let δ1 : ℕ → ℕ := fun rp ↦
      if rp = 1 then (l - 2) * (b 1 - 1) else (l - 2) * b rp + if l - 1 ≤ rp then 1 else 0
    have hpt1 : ∀ rc ∈ idxSet l R Rp, cellBound l (a' 1) (b 1) rc.1 rc.2 (a' rc.1) (b rc.2) ≤
        cellBound l (a 1) (b 1) rc.1 rc.2 (a rc.1) (b rc.2) + if rc.1 = 1 then δ1 rc.2 else 0 := by
      rintro ⟨r, rp⟩ hrc
      simp only [idxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hrc
      dsimp only [a']; by_cases hr : r = 1
      · subst hr; rw [Function.update_self]; simp only [↓reduceIte, δ1]
        by_cases hrp1 : rp = 1
        · subst hrp1; simp only [↓reduceIte, cellBound, and_self, show a 1 + 1 ≠ 1 by omega,
            false_or]
          by_cases hb1_eq : b 1 = 1
          · simp [hb1_eq]
          · have hd_ge : b 1 - 1 ≤ (l - 2) * (b 1 - 1) := Nat.le_mul_of_pos_left _ (by omega)
            simp only [hb1_eq, or_false, ↓reduceIte]; split_ifs <;> omega
        · have hbrp : 1 ≤ b rp := hb rp (Finset.mem_Icc.mpr ⟨hrc.1.2.1, hrc.1.2.2⟩)
          simp only [↓reduceIte, cellBound, hrp1, and_false]; by_cases hlt : rp < l
          · simp only [hlt, ↓reduceIte]
            have hadd : (rp - 1) * (a 1 + 1) * b rp + (a 1 + 1) =
                ((rp - 1) * a 1 * b rp + a 1) + ((rp - 1) * b rp + 1) := by ring
            rw [hadd]; refine Nat.add_le_add_left ?_ _; by_cases hge : l - 1 ≤ rp
            · simp only [hge, ↓reduceIte, show rp - 1 = l - 2 by omega, le_rfl]
            · simp only [hge, ↓reduceIte, add_zero]
              have hmul : (rp - 1 + 1) * b rp ≤ (l - 2) * b rp := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at hmul; omega
          · simp only [hlt, ↓reduceIte, show l - 1 ≤ rp by omega]; exact le_of_eq (by ring)
      · rw [Function.update_of_ne hr]; simp [hr, cellBound]
    have hrow1 : ∑ rc ∈ idxSet l R Rp, (if rc.1 = 1 then δ1 rc.2 else 0) =
        ∑ rp ∈ Finset.Icc 1 Rp, δ1 rp := by
      rw [sum_idxSet_row hr0 (by omega), Nat.min_eq_left (by omega)]
    have hδ1_le : ∑ rp ∈ Finset.Icc 1 Rp, δ1 rp ≤ (l - 2) * (∑ rp ∈ Finset.Icc 1 Rp, b rp) + 1 := by
      rw [hIcc1 Rp hRp1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Nat.mul_add,
        Finset.mul_sum]
      have h2 : ∑ rp ∈ Finset.Icc 2 Rp, δ1 rp = (∑ rp ∈ Finset.Icc 2 Rp, (l - 2) * b rp) +
          #((Finset.Icc 2 Rp).filter (fun rp ↦ l - 1 ≤ rp)) := by
        have hc : ∀ rp ∈ Finset.Icc 2 Rp,
            δ1 rp = (l - 2) * b rp + if l - 1 ≤ rp then 1 else 0 := fun rp hrp ↦ by
          simp only [δ1, show rp ≠ 1 by have := (Finset.mem_Icc.mp hrp).1; omega, ↓reduceIte]
        rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_ite,
          Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : #((Finset.Icc 2 Rp).filter (fun rp ↦ l - 1 ≤ rp)) ≤ 2 :=
        (Finset.card_le_card (t := {l - 1, l}) fun rp hrp ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
            at hrp ⊢; omega).trans (Finset.card_insert_le _ _)
      have : (l - 2) * (b 1 - 1) + (l - 2) = (l - 2) * b 1 := by
        rw [← Nat.mul_succ, show (b 1 - 1).succ = b 1 by omega]
      simp only [δ1, ↓reduceIte, h2]; omega
    exact ((Finset.sum_le_sum hpt1).trans_eq (Finset.sum_add_distrib.trans
      (congrArg _ hrow1))).trans ((Nat.add_le_add hprev hδ1_le).trans_eq (by rw [hSA']; ring))
  · have hr0_ge2 : 2 ≤ r0 := by have := (Finset.mem_Icc.mp hr0).1; omega
    have hr0_lel : r0 ≤ l := (Finset.mem_Icc.mp hr0).2.trans hRl
    let δ : ℕ → ℕ := fun rp ↦
      if rp = 1 then (if r0 < l then (r0 - 1) * b 1 else (l - 2) * b 1 + 1)
      else (r0 + rp - 3) * b rp + 1
    have hpt : ∀ rc ∈ idxSet l R Rp, cellBound l (a' 1) (b 1) rc.1 rc.2 (a' rc.1) (b rc.2) =
        cellBound l (a 1) (b 1) rc.1 rc.2 (a rc.1) (b rc.2) + if rc.1 = r0 then δ rc.2 else 0 := by
      rintro ⟨r, rp⟩ _; dsimp only [a']; rw [Function.update_of_ne (Ne.symm hr01)]
      by_cases hr : r = r0
      · subst hr; rw [Function.update_self]; by_cases hrp1 : rp = 1
        · subst hrp1; simp only [↓reduceIte, cellBound, hr01, false_and, δ]; split_ifs <;> ring
        · simp only [↓reduceIte, cellBound, hr01, hrp1, false_and, δ]; ring
      · rw [Function.update_of_ne hr]; simp [hr]
    set u := min Rp (l + 1 - r0)
    have hu1 : 1 ≤ u := by simp only [u, le_min_iff]; omega
    have hδ_le : ∑ rp ∈ Finset.Icc 1 u, δ rp ≤ (l - 2) * (∑ rp ∈ Finset.Icc 1 u, b rp) + 1 := by
      rw [hIcc1 u hu1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Nat.mul_add,
        Finset.mul_sum]
      have h2 : ∑ rp ∈ Finset.Icc 2 u, δ rp =
          (∑ rp ∈ Finset.Icc 2 u, (r0 + rp - 3) * b rp) + (u - 1) := by
        have hc : ∀ rp ∈ Finset.Icc 2 u, δ rp = (r0 + rp - 3) * b rp + 1 := fun rp hrp ↦ by
          simp only [δ, show rp ≠ 1 by have := (Finset.mem_Icc.mp hrp).1; omega, ↓reduceIte]
        rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          smul_eq_mul, mul_one, show u + 1 - 2 = u - 1 by omega]
      have h2_le : ∑ rp ∈ Finset.Icc 2 u, (r0 + rp - 3) * b rp ≤
          ∑ rp ∈ Finset.Icc 2 u, (l - 2) * b rp :=
        Finset.sum_le_sum fun rp hrp ↦ Nat.mul_le_mul_right _ (by
          have := (Finset.mem_Icc.mp hrp).2; have : u ≤ l + 1 - r0 := Nat.min_le_right _ _; omega)
      have h1_le : δ 1 + (u - 1) ≤ (l - 2) * b 1 + 1 := by
        rcases eq_or_lt_of_le hu1 with h_eq | hu2
        · rw [← h_eq]; simp only [Nat.sub_self, add_zero, δ, ↓reduceIte]; split_ifs with hlt
          · exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_succ _)
          · exact le_rfl
        · have hr0_lt : r0 < l := by have : u ≤ l + 1 - r0 := Nat.min_le_right _ _; omega
          simp only [δ, ↓reduceIte, hr0_lt]; set d := (l - 2) - (r0 - 1)
          have hu_le : u - 1 ≤ d + 1 := by have : u ≤ l + 1 - r0 := Nat.min_le_right _ _; omega
          have hdb := Nat.le_mul_of_pos_right d hb1
          have hmul : (r0 - 1) * b 1 + d * b 1 = (l - 2) * b 1 := by
            rw [← Nat.add_mul, show (r0 - 1) + d = l - 2 by omega]
          omega
      rw [h2]; omega
    have hδ_SB := hδ_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (l - 2)
      (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (Nat.min_le_left _ _)))) 1)
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, sum_idxSet_row hr0 hr0_lel, hSA']
    exact (Nat.add_le_add hprev hδ_SB).trans_eq (by ring)
private lemma sum_cellBound_ind_a {l R Rp : ℕ} (hl : 3 ≤ l) (hR1 : 1 ≤ R) (hRl : R ≤ l)
    (hRp1 : 1 ≤ Rp) (hRpl : Rp ≤ l) (b : ℕ → ℕ) (hb : ∀ rp ∈ Finset.Icc 1 Rp, 1 ≤ b rp) (m : ℕ)
    (a : ℕ → ℕ) (ha : ∀ r ∈ Finset.Icc 1 R, 1 ≤ a r) (hm : ∑ r ∈ Finset.Icc 1 R, (a r - 1) = m)
    (hbase : ∑ rc ∈ idxSet l R Rp, cellBound l 1 (b 1) rc.1 rc.2 1 (b rc.2) ≤
      (l - 2) * (∑ _r ∈ Finset.Icc 1 R, 1) * (∑ rp ∈ Finset.Icc 1 Rp, b rp) +
        (∑ _r ∈ Finset.Icc 1 R, 1) + (∑ rp ∈ Finset.Icc 1 Rp, b rp)) :
    ∑ rc ∈ idxSet l R Rp, cellBound l (a 1) (b 1) rc.1 rc.2 (a rc.1) (b rc.2) ≤
      (l - 2) * (∑ r ∈ Finset.Icc 1 R, a r) * (∑ rp ∈ Finset.Icc 1 Rp, b rp) +
        (∑ r ∈ Finset.Icc 1 R, a r) + (∑ rp ∈ Finset.Icc 1 Rp, b rp) := by
  induction m generalizing a with
  | zero =>
    have ha_eq : ∀ r ∈ Finset.Icc 1 R, a r = 1 := fun r hr ↦ by
      have := Finset.sum_eq_zero_iff.mp hm r hr; have := ha r hr; omega
    have ha1_eq : a 1 = 1 := ha_eq 1 (Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩)
    rw [Finset.sum_congr rfl (fun rc hrc ↦ by
      rw [ha1_eq, ha_eq rc.1 (Finset.mem_product.mp (Finset.mem_filter.mp hrc).1).1]),
      Finset.sum_congr rfl ha_eq]; exact hbase
  | succ m ih =>
    obtain ⟨r0, hr0, hr0_ne⟩ : ∃ r0 ∈ Finset.Icc 1 R, a r0 - 1 ≠ 0 := by
      by_contra h; push Not at h; rw [Finset.sum_eq_zero h] at hm; omega
    let ap := Function.update a r0 (a r0 - 1)
    have hap_pos : ∀ r ∈ Finset.Icc 1 R, 1 ≤ ap r := fun r hr ↦ by
      by_cases h : r = r0
      · subst h; simp only [ap, Function.update_self]; omega
      · simpa only [ap, Function.update_of_ne h] using ha r hr
    have hap_sum : ∑ r ∈ Finset.Icc 1 R, (ap r - 1) = m := by
      rw [← Finset.add_sum_erase _ _ hr0] at hm ⊢; simp only [ap, Function.update_self]
      rw [Finset.sum_congr rfl fun r hr ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]]; omega
    have hstep := sum_cellBound_step_a hl hR1 hRl hRp1 hRpl ap b
      (hap_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩)) hb hr0 (ih ap hap_pos hap_sum)
    have hupd : Function.update ap r0 (ap r0 + 1) = a := by
      ext r; by_cases h : r = r0
      · subst h; simp only [ap, Function.update_self]; omega
      · simp [ap, h]
    simpa only [hupd] using hstep
private lemma sum_cellBound_le {l R Rp : ℕ} (hl : 3 ≤ l) (hR1 : 1 ≤ R) (hRl : R ≤ l)
    (hRp1 : 1 ≤ Rp) (hRpl : Rp ≤ l) (a b : ℕ → ℕ) (ha : ∀ r ∈ Finset.Icc 1 R, 1 ≤ a r)
    (hb : ∀ rp ∈ Finset.Icc 1 Rp, 1 ≤ b rp) :
    ∑ rc ∈ idxSet l R Rp, cellBound l (a 1) (b 1) rc.1 rc.2 (a rc.1) (b rc.2) ≤
      (l - 2) * (∑ r ∈ Finset.Icc 1 R, a r) * (∑ rp ∈ Finset.Icc 1 Rp, b rp) +
        (∑ r ∈ Finset.Icc 1 R, a r) + (∑ rp ∈ Finset.Icc 1 Rp, b rp) := by
  have h_b_1 := sum_cellBound_ind_a hl hRp1 hRpl hR1 hRl (fun _ ↦ 1) (fun _ _ ↦ le_rfl) _ b hb
    rfl (sum_cellBound_ones_le hl hRp1 hRpl hR1 hRl)
  refine sum_cellBound_ind_a hl hR1 hRl hRp1 hRpl b hb _ a ha rfl ?_
  exact (Finset.sum_bij (fun rc _ ↦ rc.swap) (fun rc hrc ↦ by
      simp only [idxSet, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
        Prod.snd_swap] at hrc ⊢; exact ⟨⟨hrc.1.2, hrc.1.1⟩, by omega⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun rc hrc ↦ ⟨rc.swap, by
      simp only [idxSet, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
        Prod.snd_swap] at hrc ⊢; exact ⟨⟨hrc.1.2, hrc.1.1⟩, by omega⟩, Prod.swap_swap rc⟩)
    (fun rc _ ↦ (cellBound_symm l 1 (b 1) rc.1 rc.2 1 (b rc.2)).symm)).trans_le
    (h_b_1.trans_eq (by ring))

/-- For any connected graph $G$ on `Fin n`, antitone vector $x : \mathrm{Fin}\;n \to \mathbb{R}$
whose non-trivial prefix-cut sums in $G$ are at most $1$, cut index $1 \le k < n$, and exponent
$\ell \ge 3$, the $k$-th prefix-cut sum of the $\ell$-th distance power $G^{(\ell)}$ is at most
$(\ell - 2) k (n - k) + n$. -/
theorem prefixCutSum_graphPower_le_of_three_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {x : Fin n → ℝ} (hx : Antitone x)
    (hcut : ∀ q : ℕ, 1 ≤ q → q < n → prefixCutSum G x q ≤ 1)
    {k l : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hl : 3 ≤ l) :
    prefixCutSum (G.graphPower l) x k ≤
      ((l : ℝ) - 2) * (k : ℝ) * ((n : ℝ) - (k : ℝ)) + (n : ℝ) := by
  set R := min (maxLayerA G k) l; set Rp := min (maxLayerB G k) l
  have hR1 : 1 ≤ R := le_min (one_le_maxLayerA hG hk1 hkn) (by omega)
  have hRp1 : 1 ≤ Rp := le_min (one_le_maxLayerB hG hk1 hkn) (by omega)
  let a : ℕ → ℕ := fun r ↦ #(layerA G k r); let b : ℕ → ℕ := fun rp ↦ #(layerB G k rp)
  have ha : ∀ r ∈ Finset.Icc 1 R, 1 ≤ a r := fun r hr ↦ Finset.card_pos.mpr
    (layerA_nonempty hG hk1 hkn (Finset.mem_Icc.mp hr).1
      ((Finset.mem_Icc.mp hr).2.trans (Nat.min_le_left _ _)))
  have hb : ∀ rp ∈ Finset.Icc 1 Rp, 1 ≤ b rp := fun rp hrp ↦ Finset.card_pos.mpr
    (layerB_nonempty hG hk1 hkn (Finset.mem_Icc.mp hrp).1
      ((Finset.mem_Icc.mp hrp).2.trans (Nat.min_le_left _ _)))
  have hSA_le : ∑ r ∈ Finset.Icc 1 R, a r ≤ k :=
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (Nat.min_le_left _ _))).trans_eq
      (sum_card_layerA hG hkn)
  have hSB_le : ∑ rp ∈ Finset.Icc 1 Rp, b rp ≤ n - k :=
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (Nat.min_le_left _ _))).trans_eq
      (sum_card_layerB hG hk1 hkn)
  have hnat : ∑ rc ∈ idxSet l R Rp, cellBound l (a 1) (b 1) rc.1 rc.2 (a rc.1) (b rc.2) ≤
      (l - 2) * k * (n - k) + n := by
    refine (sum_cellBound_le hl hR1 (Nat.min_le_right _ _) hRp1 (Nat.min_le_right _ _)
      a b ha hb).trans ?_
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (l - 2) hSA_le) hSB_le; omega
  rw [prefixCutSum_graphPower_eq_sum_layerPairCutSum hG x hk1 hkn]
  change ∑ rc ∈ idxSet l R Rp, layerPairCutSum G x k l rc.1 rc.2 ≤ _
  refine (Finset.sum_le_sum fun rc hrc ↦
    layerPairCutSum_le_cellBound hG hx hcut hk1 hkn hl hrc).trans ?_
  rw [← Nat.cast_sum]; refine (Nat.cast_le.mpr hnat).trans_eq ?_
  push_cast [Nat.cast_sub (show 2 ≤ l by omega), Nat.cast_sub hkn.le]; ring

/-- Uniform $k$-independent upper bound on the $k$-th prefix-cut sum of $G^{(\ell)}$ ($\ell \ge 3$),
obtained from `prefixCutSum_graphPower_le_of_three_le` via $4 k (n - k) \le n^2$. -/
theorem prefixCutSum_graphPower_le_gamma {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {x : Fin n → ℝ} (hx : Antitone x)
    (hcut : ∀ q : ℕ, 1 ≤ q → q < n → prefixCutSum G x q ≤ 1)
    {k l : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hl : 3 ≤ l) :
    prefixCutSum (G.graphPower l) x k ≤
      ((l : ℝ) - 2 + 4 / (n : ℝ)) * (n : ℝ) ^ 2 / 4 := by
  refine (prefixCutSum_graphPower_le_of_three_le hG hx hcut hk1 hkn hl).trans ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl2 : (0 : ℝ) ≤ (l : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ l by omega))
  have hsq : 0 ≤ ((l : ℝ) - 2) * (2 * (k : ℝ) - (n : ℝ)) ^ 2 := mul_nonneg hl2 (sq_nonneg _)
  have hdiv : (4 / (n : ℝ)) * (n : ℝ) ^ 2 = 4 * (n : ℝ) := by field_simp
  linarith

end Papers.arxiv_2407_02535
