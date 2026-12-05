module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Bovier, Lisa Hartung, Frank den
   Hollander, "Self-repellent branching random walk", arXiv:2407.15533,
   https://arxiv.org/abs/2407.15533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_15533.Defs

/-!
# Self-Repellent Branching Random Walk: Subtree-Swap Monotonicity and Tree Dirichlet Problem

Subtree-swap monotonicity for the spread-out variational functional and the tree Dirichlet /
flow-conservation representation on the deterministic binary branching tree (`arXiv:2407.15533`,
`explosion-arxiv.tex`, Section 2.1). Formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_15533.swapSubtrees`: subtree-transposition operator swapping descendants of
  two length-`n` prefixes `u` and `v`.
* `Papers.arxiv_2407_15533.spreadCost_swapSubtrees_lt`: strict decrease of `spreadCost` under
  swapping two generation-`n` subtrees whose parent and child values cross.
* `Papers.arxiv_2407_15533.treeIncr`, `Papers.arxiv_2407_15533.IsTreeHarmonic`,
  `Papers.arxiv_2407_15533.IsFlowHarmonic`,
  `Papers.arxiv_2407_15533.isTreeHarmonic_iff_isFlowHarmonic`: parent-to-child increments, the
  tree Dirichlet problem, and its equivalence with increment flow conservation
  (`\label{lisa.101}`–`\label{lisa.102}`).
* `Papers.arxiv_2407_15533.descendantBoundarySum`,
  `Papers.arxiv_2407_15533.descendantBoundarySum_eq_of_isFlowHarmonic`,
  `Papers.arxiv_2407_15533.descendantBoundarySum_eq_of_isTreeHarmonic`: generation-`M`
  descendant boundary sum $S(\mathbf{z}^{(n)})$ and its exact linear identity in terms of
  ancestral increments and values.
* `Papers.arxiv_2407_15533.spreadCost_eq_add_of_isTreeHarmonic`,
  `Papers.arxiv_2407_15533.isTreeHarmonic_unique`,
  `Papers.arxiv_2407_15533.monotone_on_binGen_of_spreadCost_min`: Dirichlet energy orthogonality,
  uniqueness of harmonic extensions, and preservation of lexicographic monotonicity across all
  generations.

## Source correspondence

Corresponds to Section 2.1 (`\label{sec:repr}`, lines 542–637 of `explosion-arxiv.tex`):
* Boundary conditions and Dirichlet problem: `IsTreeHarmonic`.
* Increments and flow conservation:
  `treeIncr`, `IsFlowHarmonic`, `isTreeHarmonic_iff_isFlowHarmonic`.
* Descendant boundary sum: `descendantBoundarySum`.
* Subtree-swap monotonicity (`\label{monotone.1}`, lines 574–611): `swapSubtrees`,
  `spreadCost_swapSubtrees_lt`, `monotone_on_binGen_of_spreadCost_min`.
* Descendant sum identity (`\label{lisa.103}`, lines 613–637):
  `descendantBoundarySum_eq_of_isFlowHarmonic`, `descendantBoundarySum_eq_of_isTreeHarmonic`.

## Formalization Notes

In `explosion-arxiv.tex` line 617 (equation `\label{lisa.104}` of Lemma `\label{lisa.103}`), the
source drops the $j = n$ summand $2^{M-n} a(\mathbf{z}^{(n)})$ at line 633 and writes
$(2^{M-n} - 1) a(\mathbf{z}^{(n)})$ instead of $(2^{M-n+1} - 1) a(\mathbf{z}^{(n)})$. Theorem
`descendantBoundarySum_eq_of_isFlowHarmonic` proves the exact identity with $(2^{M-n+1} - 1)$.
-/

public section

namespace Papers.arxiv_2407_15533

/-! ### Subtree-swap operator and monotonicity of spread-out cost -/

/-- Swap the subtrees rooted at two generation-`n` vertices `u` and `v`: words with length-`n`
prefix `u` evaluate `h` with prefix replaced by `v`, words with prefix `v` evaluate `h` with prefix
replaced by `u`, and all other words keep their value under `h`. -/
def swapSubtrees (h : List Bool → ℝ) (n : ℕ) (u v : List Bool) : List Bool → ℝ :=
  fun w ↦
    if n ≤ w.length ∧ w.take n = u then h (v ++ w.drop n)
    else if n ≤ w.length ∧ w.take n = v then h (u ++ w.drop n)
    else h w

/-- Unfolding identity for `swapSubtrees`. -/
theorem swapSubtrees_def (h : List Bool → ℝ) (n : ℕ) (u v : List Bool) :
    swapSubtrees h n u v = fun w ↦
      if n ≤ w.length ∧ w.take n = u then h (v ++ w.drop n)
      else if n ≤ w.length ∧ w.take n = v then h (u ++ w.drop n)
      else h w := by rfl

/-- Pointwise evaluation identity for `swapSubtrees`. -/
@[simp, grind =]
theorem swapSubtrees_apply (h : List Bool → ℝ) (n : ℕ) (u v w : List Bool) :
    swapSubtrees h n u v w =
      if n ≤ w.length ∧ w.take n = u then h (v ++ w.drop n)
      else if n ≤ w.length ∧ w.take n = v then h (u ++ w.drop n)
      else h w := by rfl

/-- Words of length strictly less than `n` are unchanged by `swapSubtrees h n u v`. -/
theorem swapSubtrees_of_length_lt (h : List Bool → ℝ) {n : ℕ} (u v : List Bool)
    {w : List Bool} (hw : w.length < n) :
    swapSubtrees h n u v w = h w := by
  simp [Nat.not_le.mpr hw]

/-- For `1 ≤ n`, the root `[]` is unchanged by `swapSubtrees h n u v`. -/
theorem swapSubtrees_nil (h : List Bool → ℝ) {n : ℕ} (u v : List Bool) (hn : 1 ≤ n) :
    swapSubtrees h n u v [] = h [] :=
  swapSubtrees_of_length_lt h u v (by simp; omega)

/-- Evaluating `swapSubtrees h n u v` on a word of length at least `n` with prefix `u`. -/
theorem swapSubtrees_take_left (h : List Bool → ℝ) {n : ℕ} (u v : List Bool)
    {w : List Bool} (hn : n ≤ w.length) (hw : w.take n = u) :
    swapSubtrees h n u v w = h (v ++ w.drop n) := by
  simp [hn, hw]

/-- Evaluating `swapSubtrees h n u v` on a word of length at least `n` with prefix `v`. -/
theorem swapSubtrees_take_right (h : List Bool → ℝ) {n : ℕ} (u v : List Bool)
    {w : List Bool} (hn : n ≤ w.length) (hw : w.take n = v) :
    swapSubtrees h n u v w = h (u ++ w.drop n) := by
  rw [swapSubtrees_apply]
  split_ifs with h1 h2
  · obtain ⟨_, hwu⟩ := h1
    have huv : u = v := hwu.symm.trans hw
    subst huv
    rfl
  · rfl
  · exact False.elim (h2 ⟨hn, hw⟩)

private lemma take_dropLast_of_le {w : List Bool} {n : ℕ} (hn : n + 1 ≤ w.length) :
    w.dropLast.take n = w.take n := by
  rw [List.dropLast_eq_take, List.take_take]
  congr 1
  omega

private lemma append_drop_dropLast_eq {u w : List Bool} {n : ℕ} (hn : n + 1 ≤ w.length) :
    u ++ w.dropLast.drop n = (u ++ w.drop n).dropLast := by
  have hne : w.drop n ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp at hlen
    omega
  rw [List.dropLast_append_of_ne_nil hne]
  congr 1
  rw [List.dropLast_eq_take, List.dropLast_eq_take, List.drop_take]
  simp only [List.length_drop]
  congr 1
  omega

private def swapPrefixWord (n : ℕ) (u v w : List Bool) : List Bool :=
  if w.take n = u then v ++ w.drop n
  else if w.take n = v then u ++ w.drop n
  else w

private lemma swapPrefixWord_mem_binGen {n k : ℕ} {u v w : List Bool}
    (hu : u.length = n) (hv : v.length = n) (hnk : n ≤ k) (hw : w ∈ binGen k) :
    swapPrefixWord n u v w ∈ binGen k := by
  rw [mem_binGen_iff] at hw ⊢
  dsimp only [swapPrefixWord]
  split_ifs <;> simp [hu, hv, hw, hnk]

private lemma swapPrefixWord_involutive {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) (w : List Bool) :
    swapPrefixWord n u v (swapPrefixWord n u v w) = w := by
  by_cases h1 : w.take n = u
  · have hstep : swapPrefixWord n u v w = v ++ w.drop n := by simp [swapPrefixWord, h1]
    have ht : (v ++ w.drop n).take n = v := by simp [hv]
    have hd : (v ++ w.drop n).drop n = w.drop n := by simp [hv]
    rw [hstep]
    simp only [swapPrefixWord, ht, hd, ← h1]
    split_ifs with hvu
    · rw [hvu, List.take_append_drop]
    · exact List.take_append_drop n w
  · by_cases h2 : w.take n = v
    · have hstep : swapPrefixWord n u v w = u ++ w.drop n := by simp [swapPrefixWord, h2]
      have ht : (u ++ w.drop n).take n = u := by simp [hu]
      have hd : (u ++ w.drop n).drop n = w.drop n := by simp [hu]
      rw [hstep]
      simp [swapPrefixWord, ht, hd, ← h2]
    · have hstep : swapPrefixWord n u v w = w := by simp [swapPrefixWord, h1, h2]
      rw [hstep, hstep]

private lemma swapSubtrees_incr_sq_eq_swapPrefixWord (h : List Bool → ℝ) {n k : ℕ}
    {u v w : List Bool} (hnk : n + 1 ≤ k) (hw : w ∈ binGen k) :
    (swapSubtrees h n u v w - swapSubtrees h n u v w.dropLast) ^ 2 =
      (h (swapPrefixWord n u v w) - h (swapPrefixWord n u v w).dropLast) ^ 2 := by
  have hwlen : w.length = k := mem_binGen_iff.mp hw
  have hnw : n ≤ w.length := by omega
  have hnd : n ≤ w.dropLast.length := by rw [List.length_dropLast]; omega
  have htake_d : w.dropLast.take n = w.take n := take_dropLast_of_le (by omega)
  dsimp only [swapPrefixWord]
  split_ifs with h1 h2
  · rw [swapSubtrees_take_left h u v hnw h1,
      swapSubtrees_take_left h u v hnd (htake_d.trans h1),
      append_drop_dropLast_eq (by omega)]
  · rw [swapSubtrees_take_right h u v hnw h2,
      swapSubtrees_take_right h u v hnd (htake_d.trans h2),
      append_drop_dropLast_eq (by omega)]
  · have h3 : swapSubtrees h n u v w = h w := by simp [h1, h2]
    have h4 : swapSubtrees h n u v w.dropLast = h w.dropLast := by simp [htake_d, h1, h2]
    rw [h3, h4]

private lemma sum_binGen_swapSubtrees_eq_of_gt (h : List Bool → ℝ) {n k : ℕ}
    {u v : List Bool} (hu : u.length = n) (hv : v.length = n) (hnk : n + 1 ≤ k) :
    ∑ w ∈ binGen k, (swapSubtrees h n u v w - swapSubtrees h n u v w.dropLast) ^ 2 =
      ∑ w ∈ binGen k, (h w - h w.dropLast) ^ 2 := by
  calc
    ∑ w ∈ binGen k, (swapSubtrees h n u v w - swapSubtrees h n u v w.dropLast) ^ 2
      = ∑ w ∈ binGen k, (h (swapPrefixWord n u v w) - h (swapPrefixWord n u v w).dropLast) ^ 2 :=
        Finset.sum_congr rfl fun w hw ↦ swapSubtrees_incr_sq_eq_swapPrefixWord h hnk hw
    _ = ∑ w ∈ binGen k, (h w - h w.dropLast) ^ 2 := by
        refine Finset.sum_bij (fun w _ ↦ swapPrefixWord n u v w)
          (fun w hw ↦ swapPrefixWord_mem_binGen hu hv (by omega) hw)
          (fun w₁ _ w₂ _ heq ↦ ?_)
          (fun w hw ↦ ⟨swapPrefixWord n u v w,
            swapPrefixWord_mem_binGen hu hv (by omega) hw,
            swapPrefixWord_involutive hu hv w⟩)
          (fun _ _ ↦ rfl)
        have h1 := congrArg (swapPrefixWord n u v) heq
        rwa [swapPrefixWord_involutive hu hv, swapPrefixWord_involutive hu hv] at h1

private lemma sum_binGen_swapSubtrees_eq_of_lt (h : List Bool → ℝ) {n k : ℕ}
    (u v : List Bool) (hkn : k < n) :
    ∑ w ∈ binGen k, (swapSubtrees h n u v w - swapSubtrees h n u v w.dropLast) ^ 2 =
      ∑ w ∈ binGen k, (h w - h w.dropLast) ^ 2 := by
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwlen : w.length = k := mem_binGen_iff.mp hw
  rw [swapSubtrees_of_length_lt h u v (by omega),
    swapSubtrees_of_length_lt h u v (by rw [List.length_dropLast]; omega)]

private lemma sum_binGen_swapSubtrees_at_eq (h : List Bool → ℝ) {n : ℕ}
    {u v : List Bool} (hn : 1 ≤ n) (hu : u ∈ binGen n) (hv : v ∈ binGen n) (huv : u ≠ v) :
    ∑ w ∈ binGen n, (swapSubtrees h n u v w - swapSubtrees h n u v w.dropLast) ^ 2 =
      (∑ w ∈ binGen n, (h w - h w.dropLast) ^ 2) +
        2 * (h u.dropLast - h v.dropLast) * (h u - h v) := by
  have hulen : u.length = n := mem_binGen_iff.mp hu
  have hvlen : v.length = n := mem_binGen_iff.mp hv
  let f : List Bool → ℝ := fun w ↦ (swapSubtrees h n u v w - swapSubtrees h n u v w.dropLast) ^ 2
  let g : List Bool → ℝ := fun w ↦ (h w - h w.dropLast) ^ 2
  have hv_mem : v ∈ (binGen n).erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hsum_f : ∑ w ∈ binGen n, f w =
      f u + (f v + ∑ w ∈ ((binGen n).erase u).erase v, f w) := by
    rw [← Finset.add_sum_erase _ f hu, ← Finset.add_sum_erase _ f hv_mem]
  have hsum_g : ∑ w ∈ binGen n, g w =
      g u + (g v + ∑ w ∈ ((binGen n).erase u).erase v, g w) := by
    rw [← Finset.add_sum_erase _ g hu, ← Finset.add_sum_erase _ g hv_mem]
  have hrest : ∑ w ∈ ((binGen n).erase u).erase v, f w =
      ∑ w ∈ ((binGen n).erase u).erase v, g w := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hw_gen : w ∈ binGen n := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    have hwlen : w.length = n := mem_binGen_iff.mp hw_gen
    have htake : w.take n = w := List.take_of_length_le hwlen.le
    have h1 : swapSubtrees h n u v w = h w := by simp [htake, hwu, hwv]
    have h2 : swapSubtrees h n u v w.dropLast = h w.dropLast :=
      swapSubtrees_of_length_lt h u v (by rw [List.length_dropLast]; omega)
    dsimp only [f, g]
    rw [h1, h2]
  have hfu : f u = (h v - h u.dropLast) ^ 2 := by
    have h1 : swapSubtrees h n u v u = h v := by
      rw [swapSubtrees_take_left h u v hulen.ge (List.take_of_length_le hulen.le),
        List.drop_of_length_le hulen.le, List.append_nil]
    have h2 : swapSubtrees h n u v u.dropLast = h u.dropLast :=
      swapSubtrees_of_length_lt h u v (by rw [List.length_dropLast]; omega)
    dsimp only [f]
    rw [h1, h2]
  have hfv : f v = (h u - h v.dropLast) ^ 2 := by
    have h1 : swapSubtrees h n u v v = h u := by
      rw [swapSubtrees_take_right h u v hvlen.ge (List.take_of_length_le hvlen.le),
        List.drop_of_length_le hvlen.le, List.append_nil]
    have h2 : swapSubtrees h n u v v.dropLast = h v.dropLast :=
      swapSubtrees_of_length_lt h u v (by rw [List.length_dropLast]; omega)
    dsimp only [f]
    rw [h1, h2]
  rw [hsum_f, hsum_g, hrest, hfu, hfv]
  dsimp only [g]
  ring

/-- Subtree-swap monotonicity: if two generation-`N` particles `z` and `y`
satisfy $h(\mathbf{z}^{(n-1)}) < h(\mathbf{y}^{(n-1)})$ and
$h(\mathbf{z}^{(n)}) > h(\mathbf{y}^{(n)})$ at some generation $1 \le n \le N$, then swapping the
subtrees rooted at $\mathbf{z}^{(n)}$ and $\mathbf{y}^{(n)}$ strictly decreases `spreadCost`. -/
theorem spreadCost_swapSubtrees_lt (h : List Bool → ℝ) {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {z y : List Bool} (hz : z ∈ binGen N) (hy : y ∈ binGen N)
    (hprev : h (z.take (n - 1)) < h (y.take (n - 1)))
    (hcurr : h (y.take n) < h (z.take n)) :
    spreadCost (swapSubtrees h n (z.take n) (y.take n)) N < spreadCost h N := by
  let u := z.take n
  let v := y.take n
  have hu : u ∈ binGen n := take_mem_binGen hz hnN
  have hv : v ∈ binGen n := take_mem_binGen hy hnN
  have hulen : u.length = n := mem_binGen_iff.mp hu
  have hvlen : v.length = n := mem_binGen_iff.mp hv
  have hudrop : u.dropLast = z.take (n - 1) := by
    rw [List.dropLast_eq_take, hulen, List.take_take]
    congr 1
    omega
  have hvdrop : v.dropLast = y.take (n - 1) := by
    rw [List.dropLast_eq_take, hvlen, List.take_take]
    congr 1
    omega
  have huv : u ≠ v := by
    intro heq
    have hdrop_eq := congrArg List.dropLast heq
    rw [hudrop, hvdrop] at hdrop_eq
    linarith [congrArg h hdrop_eq]
  rw [spreadCost_eq_half_sum_incr, spreadCost_eq_half_sum_incr]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  have hsplit : Finset.Icc 1 N =
      insert n (Finset.Icc 1 (n - 1) ∪ Finset.Icc (n + 1) N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
    omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) ∪ Finset.Icc (n + 1) N := by
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (n - 1)) (Finset.Icc (n + 1) N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
    Finset.sum_union hdisj, Finset.sum_union hdisj]
  have hlt_sum :
      ∑ k ∈ Finset.Icc 1 (n - 1),
        ∑ w ∈ binGen k, (swapSubtrees h n u v w - swapSubtrees h n u v w.dropLast) ^ 2 =
      ∑ k ∈ Finset.Icc 1 (n - 1), ∑ w ∈ binGen k, (h w - h w.dropLast) ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦
      sum_binGen_swapSubtrees_eq_of_lt h u v (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hgt_sum :
      ∑ k ∈ Finset.Icc (n + 1) N,
        ∑ w ∈ binGen k, (swapSubtrees h n u v w - swapSubtrees h n u v w.dropLast) ^ 2 =
      ∑ k ∈ Finset.Icc (n + 1) N, ∑ w ∈ binGen k, (h w - h w.dropLast) ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦
      sum_binGen_swapSubtrees_eq_of_gt h hulen hvlen (Finset.mem_Icc.mp hk).1
  rw [hlt_sum, hgt_sum, sum_binGen_swapSubtrees_at_eq h hn1 hu hv huv, hudrop, hvdrop]
  have hneg : 2 * (h (z.take (n - 1)) - h (y.take (n - 1))) * (h u - h v) < 0 := by
    have h1 : h (z.take (n - 1)) - h (y.take (n - 1)) < 0 := sub_neg.mpr hprev
    have h2 : 0 < h u - h v := sub_pos.mpr hcurr
    nlinarith
  linarith

/-! ### Tree Dirichlet problem, flow conservation, and descendant boundary sum -/

/-- Parent-to-child increment $a(z) = h(z) - h(z^-)$ of a configuration `h`. -/
def treeIncr (h : List Bool → ℝ) (z : List Bool) : ℝ :=
  h z - h z.dropLast

/-- Unfolding identity for `treeIncr`. -/
theorem treeIncr_def (h : List Bool → ℝ) (z : List Bool) :
    treeIncr h z = h z - h z.dropLast := by rfl

/-- Pointwise evaluation identity for `treeIncr`. -/
@[simp, grind =]
theorem treeIncr_apply (h : List Bool → ℝ) (z : List Bool) :
    treeIncr h z = h z - h z.dropLast := by rfl

/-- At the root `[]`, `treeIncr` vanishes. -/
theorem treeIncr_nil (h : List Bool → ℝ) : treeIncr h [] = 0 := by
  simp

/-- Partial telescoping sum of `treeIncr h` along prefixes of `z` up to `n ≤ z.length`. -/
theorem sum_treeIncr_take_eq_of_le (h : List Bool → ℝ) {z : List Bool} {n : ℕ} (hn : n ≤ z.length) :
    ∑ j ∈ Finset.Icc 1 n, treeIncr h (z.take j) = h (z.take n) - h [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hdrop : (z.take (n + 1)).dropLast = z.take n := by
      rw [List.dropLast_eq_take, List.length_take_of_le hn, List.take_take]
      congr 1
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih (by omega), treeIncr_apply, hdrop]
    ring

/-- Telescoping sum of `treeIncr h` along all non-root prefixes of a word `z` of length `n`. -/
theorem sum_treeIncr_take_eq (h : List Bool → ℝ) {z : List Bool} {n : ℕ} (hz : z.length = n) :
    ∑ j ∈ Finset.Icc 1 n, treeIncr h (z.take j) = h z - h [] := by
  have h1 := sum_treeIncr_take_eq_of_le h (z := z) (n := n) (by omega)
  have htake : z.take n = z := by rw [← hz, List.take_length]
  rwa [htake] at h1

/-- Tree Dirichlet problem on $\mathbb{T}^{(M)}$ with boundary data `u`:
$h(\emptyset) = 0$, $h(z) = u(z)$ for $z \in \mathbb{T}^{(M)}$, and
$h(z0) + h(z1) + h(z^-) = 3 h(z)$ for all $z \in \mathbb{T}^{(n)}$ with $1 \le n < M$. -/
def IsTreeHarmonic (h : List Bool → ℝ) (M : ℕ) (u : List Bool → ℝ) : Prop :=
  h [] = 0 ∧ (∀ z ∈ binGen M, h z = u z) ∧
    (∀ n ∈ Finset.Icc 1 (M - 1), ∀ z ∈ binGen n,
      h (z ++ [false]) + h (z ++ [true]) + h z.dropLast = 3 * h z)

/-- Unfolding identity for `IsTreeHarmonic`. -/
theorem isTreeHarmonic_def (h : List Bool → ℝ) (M : ℕ) (u : List Bool → ℝ) :
    IsTreeHarmonic h M u =
      (h [] = 0 ∧ (∀ z ∈ binGen M, h z = u z) ∧
        (∀ n ∈ Finset.Icc 1 (M - 1), ∀ z ∈ binGen n,
          h (z ++ [false]) + h (z ++ [true]) + h z.dropLast = 3 * h z)) := by rfl

/-- Logical characterization of `IsTreeHarmonic`. -/
@[simp, grind =]
theorem isTreeHarmonic_iff {h : List Bool → ℝ} {M : ℕ} {u : List Bool → ℝ} :
    IsTreeHarmonic h M u ↔
      h [] = 0 ∧ (∀ z ∈ binGen M, h z = u z) ∧
        (∀ n ∈ Finset.Icc 1 (M - 1), ∀ z ∈ binGen n,
          h (z ++ [false]) + h (z ++ [true]) + h z.dropLast = 3 * h z) := by rfl

/-- Increment-flow formulation of the tree Dirichlet problem
(`\label{lisa.101}`–`\label{lisa.102}`):
$a(\emptyset) = 0$, $\sum_{j=1}^M a(z^{(j)}) = u(z)$ for $z \in \mathbb{T}^{(M)}$, and
$a(z) = a(z0) + a(z1)$ for all $z \in \mathbb{T}^{(n)}$ with $1 \le n < M$. -/
def IsFlowHarmonic (a : List Bool → ℝ) (M : ℕ) (u : List Bool → ℝ) : Prop :=
  a [] = 0 ∧ (∀ z ∈ binGen M, ∑ j ∈ Finset.Icc 1 M, a (z.take j) = u z) ∧
    (∀ n ∈ Finset.Icc 1 (M - 1), ∀ z ∈ binGen n,
      a z = a (z ++ [false]) + a (z ++ [true]))

/-- Unfolding identity for `IsFlowHarmonic`. -/
theorem isFlowHarmonic_def (a : List Bool → ℝ) (M : ℕ) (u : List Bool → ℝ) :
    IsFlowHarmonic a M u =
      (a [] = 0 ∧ (∀ z ∈ binGen M, ∑ j ∈ Finset.Icc 1 M, a (z.take j) = u z) ∧
        (∀ n ∈ Finset.Icc 1 (M - 1), ∀ z ∈ binGen n,
          a z = a (z ++ [false]) + a (z ++ [true]))) := by rfl

/-- Logical characterization of `IsFlowHarmonic`. -/
@[simp, grind =]
theorem isFlowHarmonic_iff {a : List Bool → ℝ} {M : ℕ} {u : List Bool → ℝ} :
    IsFlowHarmonic a M u ↔
      a [] = 0 ∧ (∀ z ∈ binGen M, ∑ j ∈ Finset.Icc 1 M, a (z.take j) = u z) ∧
        (∀ n ∈ Finset.Icc 1 (M - 1), ∀ z ∈ binGen n,
          a z = a (z ++ [false]) + a (z ++ [true])) := by rfl

/-- Equivalence between the tree Dirichlet problem for `h` and flow conservation for its
increments `treeIncr h` (`\label{diri.1}`–`\label{lisa.102}`). -/
theorem isTreeHarmonic_iff_isFlowHarmonic (h : List Bool → ℝ) (M : ℕ) (u : List Bool → ℝ) :
    IsTreeHarmonic h M u ↔ h [] = 0 ∧ IsFlowHarmonic (treeIncr h) M u := by
  constructor
  · rintro ⟨h0, hM, hharm⟩
    refine ⟨h0, treeIncr_nil h, fun z hz ↦ ?_, fun n hn z hz ↦ ?_⟩
    · rw [sum_treeIncr_take_eq h (mem_binGen_iff.mp hz), h0, sub_zero]
      exact hM z hz
    · have hrec := hharm n hn z hz
      simp only [treeIncr_apply, List.dropLast_concat]
      linarith
  · rintro ⟨h0, _, hM, hflow⟩
    refine ⟨h0, fun z hz ↦ ?_, fun n hn z hz ↦ ?_⟩
    · have hsum := hM z hz
      rw [sum_treeIncr_take_eq h (mem_binGen_iff.mp hz), h0, sub_zero] at hsum
      exact hsum
    · have hrec := hflow n hn z hz
      simp only [treeIncr_apply, List.dropLast_concat] at hrec
      linarith

/-- Sum of boundary values $S(z) = \sum_{y \in \mathbb{T}^{(M - |z|)}} u(z y)$ over all
generation-`M` descendants of `z`. -/
def descendantBoundarySum (u : List Bool → ℝ) (M : ℕ) (z : List Bool) : ℝ :=
  ∑ y ∈ binGen (M - z.length), u (z ++ y)

/-- Unfolding identity for `descendantBoundarySum`. -/
theorem descendantBoundarySum_def (u : List Bool → ℝ) (M : ℕ) (z : List Bool) :
    descendantBoundarySum u M z = ∑ y ∈ binGen (M - z.length), u (z ++ y) := by rfl

/-- Pointwise evaluation identity for `descendantBoundarySum`. -/
@[simp, grind =]
theorem descendantBoundarySum_apply (u : List Bool → ℝ) (M : ℕ) (z : List Bool) :
    descendantBoundarySum u M z = ∑ y ∈ binGen (M - z.length), u (z ++ y) := by rfl

/-- At generation `M` (`z.length = M`), `descendantBoundarySum u M z` reduces to `u z`. -/
theorem descendantBoundarySum_of_length_eq (u : List Bool → ℝ) {M : ℕ} {z : List Bool}
    (hz : z.length = M) :
    descendantBoundarySum u M z = u z := by
  simp [hz]

private lemma sum_binGen_append_eq_of_isFlowHarmonic {a u : List Bool → ℝ} {M n : ℕ}
    (ha : IsFlowHarmonic a M u) (hn : 1 ≤ n) {z : List Bool} (hz : z ∈ binGen n) :
    ∀ k : ℕ, n + k ≤ M → ∑ y ∈ binGen k, a (z ++ y) = a z := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hnk
    rw [sum_binGen_succ_append]
    have hstep : ∑ y ∈ binGen k, (a (z ++ (y ++ [false])) + a (z ++ (y ++ [true]))) =
        ∑ y ∈ binGen k, a (z ++ y) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hzy : z ++ y ∈ binGen (n + k) := append_mem_binGen hz hy
      have hmem : n + k ∈ Finset.Icc 1 (M - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← List.append_assoc, ← List.append_assoc, ← ha.2.2 (n + k) hmem (z ++ y) hzy]
    rw [hstep, ih (by omega)]

private lemma geom_sum_two_pow_sub (m : ℕ) :
    ∑ r ∈ Finset.range m, (2 : ℝ) ^ r = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    ring

/-- Descendant boundary sum representation in flow variables: for any
flow-harmonic `a` on $\mathbb{T}^{(M)}$ with boundary data `u`, $1 \le n \le M$, and
$z \in \mathbb{T}^{(n)}$,
$$S(z) = 2^{M - n} \sum_{j=1}^{n-1} a(z^{(j)}) + (2^{M - n + 1} - 1) a(z).$$ -/
theorem descendantBoundarySum_eq_of_isFlowHarmonic {a u : List Bool → ℝ} {M n : ℕ}
    (ha : IsFlowHarmonic a M u) (hn1 : 1 ≤ n) (hnM : n ≤ M) {z : List Bool} (hz : z ∈ binGen n) :
    descendantBoundarySum u M z =
      (2 : ℝ) ^ (M - n) * (∑ j ∈ Finset.Icc 1 (n - 1), a (z.take j)) +
        ((2 : ℝ) ^ (M - n + 1) - 1) * a z := by
  have hzlen : z.length = n := mem_binGen_iff.mp hz
  rw [descendantBoundarySum_def, hzlen]
  have hIcc : Finset.Icc 1 M = Finset.Icc 1 n ∪ Finset.Icc (n + 1) M := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) M) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hrewrite : ∑ y ∈ binGen (M - n), u (z ++ y) =
      (∑ y ∈ binGen (M - n), ∑ j ∈ Finset.Icc 1 n, a (z.take j)) +
        ∑ j ∈ Finset.Icc (n + 1) M, ∑ y ∈ binGen (M - n), a ((z ++ y).take j) := by
    have h1 : ∀ y ∈ binGen (M - n), u (z ++ y) =
        (∑ j ∈ Finset.Icc 1 n, a (z.take j)) +
          ∑ j ∈ Finset.Icc (n + 1) M, a ((z ++ y).take j) := by
      intro y hy
      have hzy : z ++ y ∈ binGen M := by
        have hlen : n + (M - n) = M := by omega
        simpa [hlen] using append_mem_binGen hz hy
      rw [← ha.2.1 (z ++ y) hzy, hIcc, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ z.length := by have := (Finset.mem_Icc.mp hj).2; omega
      rw [List.take_append_of_le_length hjle]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [hrewrite]
  have hpart1 : ∑ y ∈ binGen (M - n), ∑ j ∈ Finset.Icc 1 n, a (z.take j) =
      (2 : ℝ) ^ (M - n) * ((∑ j ∈ Finset.Icc 1 (n - 1), a (z.take j)) + a z) := by
    rw [Finset.sum_const, card_binGen, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    have hIcc' : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc', Finset.sum_insert (by simp; omega), ← hzlen, List.take_length, add_comm]
  have hinner2 : ∀ j ∈ Finset.Icc (n + 1) M,
      ∑ y ∈ binGen (M - n), a ((z ++ y).take j) = (2 : ℝ) ^ (M - j) * a z := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hsplit_len : M - n = (j - n) + (M - j) := by omega
    rw [hsplit_len, sum_binGen_append_split]
    have hterm : ∀ y₁ ∈ binGen (j - n),
        ∑ y₂ ∈ binGen (M - j), a ((z ++ (y₁ ++ y₂)).take j) = (2 : ℝ) ^ (M - j) * a (z ++ y₁) := by
      intro y₁ hy₁
      have hy₁len : y₁.length = j - n := mem_binGen_iff.mp hy₁
      have hcongr : ∑ y₂ ∈ binGen (M - j), a ((z ++ (y₁ ++ y₂)).take j) =
          ∑ _y₂ ∈ binGen (M - j), a (z ++ y₁) :=
        Finset.sum_congr rfl fun y₂ _ ↦ by
          have hlen_zy₁ : (z ++ y₁).length = j := by simp [hzlen, hy₁len]; omega
          rw [← List.append_assoc, List.take_append, hlen_zy₁, Nat.sub_self,
            List.take_zero, List.append_nil, ← hlen_zy₁, List.take_length]
      rw [hcongr, Finset.sum_const, card_binGen, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_binGen_append_eq_of_isFlowHarmonic ha hn1 hz (j - n) (by omega)]
  have hpart2 : ∑ j ∈ Finset.Icc (n + 1) M, ∑ y ∈ binGen (M - n), a ((z ++ y).take j) =
      ((2 : ℝ) ^ (M - n) - 1) * a z := by
    rw [Finset.sum_congr rfl hinner2, ← Finset.sum_mul]
    congr 1
    have hbij : ∑ j ∈ Finset.Icc (n + 1) M, (2 : ℝ) ^ (M - j) =
        ∑ r ∈ Finset.range (M - n), (2 : ℝ) ^ r := by
      refine Finset.sum_bij (fun j _ ↦ M - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have h1 := Finset.mem_Icc.mp hj₁
          have h2 := Finset.mem_Icc.mp hj₂
          omega)
        (fun r hr ↦ ⟨M - r, Finset.mem_Icc.mpr
          ⟨by have := Finset.mem_range.mp hr; omega, by omega⟩,
          by have := Finset.mem_range.mp hr; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, geom_sum_two_pow_sub]
  rw [hpart1, hpart2, pow_succ']
  ring

/-- Descendant boundary sum representation in configuration values: for any
tree-harmonic `h` on $\mathbb{T}^{(M)}$ with boundary data `u`, $1 \le n \le M$, and
$z \in \mathbb{T}^{(n)}$,
$$S(z) = (2^{M - n + 1} - 1) h(z) - (2^{M - n} - 1) h(z^-).$$ -/
theorem descendantBoundarySum_eq_of_isTreeHarmonic {h u : List Bool → ℝ} {M n : ℕ}
    (hh : IsTreeHarmonic h M u) (hn1 : 1 ≤ n) (hnM : n ≤ M) {z : List Bool} (hz : z ∈ binGen n) :
    descendantBoundarySum u M z =
      ((2 : ℝ) ^ (M - n + 1) - 1) * h z - ((2 : ℝ) ^ (M - n) - 1) * h z.dropLast := by
  have hzlen : z.length = n := mem_binGen_iff.mp hz
  obtain ⟨h0, hflow⟩ := (isTreeHarmonic_iff_isFlowHarmonic h M u).mp hh
  rw [descendantBoundarySum_eq_of_isFlowHarmonic hflow hn1 hnM hz,
    sum_treeIncr_take_eq_of_le h (by omega), h0, sub_zero, treeIncr_apply]
  have hdrop : z.take (n - 1) = z.dropLast := by
    rw [List.dropLast_eq_take, hzlen]
  rw [hdrop, pow_succ']
  ring

/-! ### Dirichlet energy orthogonality, uniqueness, and monotonicity -/

private lemma cross_term_eq_zero_of_isTreeHarmonic {hDir g u : List Bool → ℝ} {M : ℕ}
    (hh : IsTreeHarmonic hDir M u) (hg0 : g [] = 0) (hgM : ∀ z ∈ binGen M, g z = u z) :
    ∑ n ∈ Finset.Icc 1 M, ∑ z ∈ binGen n,
      (hDir z - hDir z.dropLast) * (g z - hDir z - (g z.dropLast - hDir z.dropLast)) = 0 := by
  cases M with
  | zero => simp
  | succ M =>
    let a : List Bool → ℝ := treeIncr hDir
    let φ : List Bool → ℝ := fun z ↦ g z - hDir z
    obtain ⟨_, hflow⟩ := (isTreeHarmonic_iff_isFlowHarmonic hDir (M + 1) u).mp hh
    obtain ⟨hh0, hhM, _⟩ := hh
    have hφ0 : φ [] = 0 := by simp [φ, hg0, hh0]
    have hφM : ∀ z ∈ binGen (M + 1), φ z = 0 := fun z hz ↦ by
      simp [φ, hgM z hz, hhM z hz]
    have hstep : ∀ k ∈ Finset.Icc 1 M,
        ∑ w ∈ binGen (k + 1), a w * φ w.dropLast = ∑ z ∈ binGen k, a z * φ z := by
      intro k hk
      rw [sum_binGen_succ_append]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      simp only [List.dropLast_concat]
      rw [← add_mul, ← hflow.2.2 k hk z hz]
    have hsplit_sum :
        (∑ n ∈ Finset.Icc 1 (M + 1), ∑ z ∈ binGen n, a z * (φ z - φ z.dropLast)) =
          (∑ n ∈ Finset.Icc 1 (M + 1), ∑ z ∈ binGen n, a z * φ z) -
            ∑ n ∈ Finset.Icc 1 (M + 1), ∑ z ∈ binGen n, a z * φ z.dropLast := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    have hterm1 : ∑ n ∈ Finset.Icc 1 (M + 1), ∑ z ∈ binGen n, a z * φ z =
        ∑ k ∈ Finset.Icc 1 M, ∑ z ∈ binGen k, a z * φ z := by
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hlast : ∑ z ∈ binGen (M + 1), a z * φ z = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by simp [hφM z hz]
      rw [hlast, zero_add]
    have hterm2 : ∑ n ∈ Finset.Icc 1 (M + 1), ∑ z ∈ binGen n, a z * φ z.dropLast =
        ∑ k ∈ Finset.Icc 1 M, ∑ z ∈ binGen k, a z * φ z := by
      have hIcc : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hfirst : ∑ z ∈ binGen 1, a z * φ z.dropLast = 0 := by
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        have hlen : z.length = 1 := mem_binGen_iff.mp hz
        have hnil : z.dropLast = [] := List.length_eq_zero_iff.mp (by simp [hlen])
        simp [hnil, hφ0]
      rw [hfirst, zero_add]
      have hshift : ∑ n ∈ Finset.Icc 2 (M + 1), ∑ z ∈ binGen n, a z * φ z.dropLast =
          ∑ k ∈ Finset.Icc 1 M, ∑ w ∈ binGen (k + 1), a w * φ w.dropLast := by
        refine Finset.sum_bij (fun n _ ↦ n - 1)
          (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hn; omega,
            by have := Finset.mem_Icc.mp hn; omega⟩)
          (fun n₁ hn₁ n₂ hn₂ heq ↦ by
            have h1 := Finset.mem_Icc.mp hn₁
            have h2 := Finset.mem_Icc.mp hn₂
            omega)
          (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr
            ⟨by have := Finset.mem_Icc.mp hk; omega, by have := Finset.mem_Icc.mp hk; omega⟩,
            by omega⟩)
          (fun n hn ↦ by
            have h1 : n - 1 + 1 = n := by have := Finset.mem_Icc.mp hn; omega
            rw [h1])
      rw [hshift]
      exact Finset.sum_congr rfl hstep
    have heq_a : ∑ n ∈ Finset.Icc 1 (M + 1), ∑ z ∈ binGen n,
        (hDir z - hDir z.dropLast) * (g z - hDir z - (g z.dropLast - hDir z.dropLast)) =
        ∑ n ∈ Finset.Icc 1 (M + 1), ∑ z ∈ binGen n, a z * (φ z - φ z.dropLast) := rfl
    rw [heq_a, hsplit_sum, hterm1, hterm2, sub_self]

/-- Dirichlet energy orthogonality: if `hDir` solves the tree Dirichlet problem on
$\mathbb{T}^{(M)}$ with boundary data `u` and `g` satisfies the same boundary conditions
($g(\emptyset) = 0$ and $g = u$ on $\mathbb{T}^{(M)}$), then
$$S_{\mathrm{spr}}(g, \mathbb{T}^{(M)}) = S_{\mathrm{spr}}(h_{\mathrm{Dir}}, \mathbb{T}^{(M)}) +
  S_{\mathrm{spr}}(g - h_{\mathrm{Dir}}, \mathbb{T}^{(M)}).$$ -/
theorem spreadCost_eq_add_of_isTreeHarmonic {hDir g u : List Bool → ℝ} {M : ℕ}
    (hh : IsTreeHarmonic hDir M u) (hg0 : g [] = 0) (hgM : ∀ z ∈ binGen M, g z = u z) :
    spreadCost g M = spreadCost hDir M + spreadCost (fun z ↦ g z - hDir z) M := by
  rw [spreadCost_eq_half_sum_incr, spreadCost_eq_half_sum_incr, spreadCost_eq_half_sum_incr]
  have hcross := cross_term_eq_zero_of_isTreeHarmonic hh hg0 hgM
  have hexpand :
      (∑ n ∈ Finset.Icc 1 M, ∑ z ∈ binGen n, (g z - g z.dropLast) ^ 2) =
        (∑ n ∈ Finset.Icc 1 M, ∑ z ∈ binGen n, (hDir z - hDir z.dropLast) ^ 2) +
          (∑ n ∈ Finset.Icc 1 M, ∑ z ∈ binGen n,
            (g z - hDir z - (g z.dropLast - hDir z.dropLast)) ^ 2) +
          2 * ∑ n ∈ Finset.Icc 1 M, ∑ z ∈ binGen n,
            (hDir z - hDir z.dropLast) * (g z - hDir z - (g z.dropLast - hDir z.dropLast)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hexpand, hcross]
  ring

/-- The tree Dirichlet solution minimizes `spreadCost · M` among all configurations sharing its
root and generation-`M` boundary values. -/
theorem spreadCost_le_of_isTreeHarmonic {hDir g u : List Bool → ℝ} {M : ℕ}
    (hh : IsTreeHarmonic hDir M u) (hg0 : g [] = 0) (hgM : ∀ z ∈ binGen M, g z = u z) :
    spreadCost hDir M ≤ spreadCost g M := by
  rw [spreadCost_eq_add_of_isTreeHarmonic hh hg0 hgM]
  exact le_add_of_nonneg_right (spreadCost_nonneg _ M)

/-- Uniqueness of the tree Dirichlet solution: any two solutions `hDir` and `hDir'` of
`IsTreeHarmonic · M u` agree on every word of length at most `M`. -/
theorem isTreeHarmonic_unique {hDir hDir' u : List Bool → ℝ} {M : ℕ}
    (hh : IsTreeHarmonic hDir M u) (hh' : IsTreeHarmonic hDir' M u) :
    ∀ z : List Bool, z.length ≤ M → hDir' z = hDir z := by
  let φ : List Bool → ℝ := fun z ↦ hDir' z - hDir z
  have horth := spreadCost_eq_add_of_isTreeHarmonic hh hh'.1 hh'.2.1
  have hle := spreadCost_le_of_isTreeHarmonic hh' hh.1 hh.2.1
  have hφ_cost : spreadCost φ M = 0 :=
    le_antisymm (by linarith) (spreadCost_nonneg φ M)
  have hφ_zero : ∀ k ≤ M, ∀ z ∈ binGen k, φ z = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ z hz
      rw [binGen_zero, Finset.mem_singleton] at hz
      subst hz
      simp [φ, hh.1, hh'.1]
    | succ k ih =>
      intro hk z hz
      have hdrop : z.dropLast ∈ binGen k := dropLast_mem_binGen hz
      have hne : z ≠ [] := by
        intro hnil
        rw [mem_binGen_iff, hnil] at hz
        simp at hz
      have hsplit : z.dropLast ++ [z.getLast hne] = z := List.dropLast_append_getLast hne
      have hsq_le : (φ z - φ z.dropLast) ^ 2 ≤ 2 * genSpreadCost φ k := by
        simpa [hsplit] using sq_sub_append_bool_le_two_mul_genSpreadCost φ hdrop (z.getLast hne)
      have hgen_le : genSpreadCost φ k ≤ spreadCost φ M := by
        rw [spreadCost_def]
        exact Finset.single_le_sum (fun m _ ↦ genSpreadCost_nonneg φ m) (Finset.mem_range.mpr hk)
      have hsq_zero : (φ z - φ z.dropLast) ^ 2 = 0 :=
        le_antisymm (by linarith [genSpreadCost_nonneg φ k]) (sq_nonneg _)
      have heq : φ z = φ z.dropLast := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
      rw [heq]
      exact ih (by omega) z.dropLast hdrop
  intro z hz
  have h0 := hφ_zero z.length hz z (mem_binGen_iff.mpr rfl)
  exact sub_eq_zero.mp h0

private lemma isTreeHarmonic_sub_root_of_spreadCost_min {h : List Bool → ℝ} {N : ℕ}
    (hmin : ∀ g : List Bool → ℝ, g [] = h [] → (∀ w ∈ binGen N, g w = h w) →
      spreadCost h N ≤ spreadCost g N) :
    IsTreeHarmonic (fun z ↦ h z - h []) N (fun z ↦ h z - h []) := by
  refine ⟨sub_self _, fun _ _ ↦ rfl, fun n hn z hz ↦ ?_⟩
  simp only [Finset.mem_Icc] at hn
  have hzlen : z.length = n := mem_binGen_iff.mp hz
  have hz_ne_nil : z ≠ [] := by
    intro hnil
    rw [hnil] at hzlen
    simp at hzlen
    omega
  have hz_not_N : z ∉ binGen N := by
    rw [mem_binGen_iff]
    omega
  let δ : ℝ := h (z ++ [false]) + h (z ++ [true]) + h z.dropLast - 3 * h z
  have hquad : ∀ t : ℝ, 0 ≤ 3 * t ^ 2 - 2 * t * δ := by
    intro t
    let g : List Bool → ℝ := fun w ↦ h w + if w = z then t else 0
    have hg0 : g [] = h [] := by simp [g, hz_ne_nil.symm]
    have hgN : ∀ w ∈ binGen N, g w = h w := by
      intro w hw
      have hwz : w ≠ z := fun heq ↦ hz_not_N (heq ▸ hw)
      simp [g, hwz]
    have hle := hmin g hg0 hgN
    have hdiff : spreadCost g N - spreadCost h N = (1 / 2 : ℝ) * (3 * t ^ 2 - 2 * t * δ) := by
      rw [spreadCost_eq_half_sum_incr, spreadCost_eq_half_sum_incr, ← mul_sub]
      congr 1
      have hsplit : Finset.Icc 1 N =
          insert n (insert (n + 1) ((Finset.Icc 1 N).erase n |>.erase (n + 1))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_erase]
        omega
      have hn1 : n ∉ insert (n + 1) ((Finset.Icc 1 N).erase n |>.erase (n + 1)) := by
        simp
      have hn2 : n + 1 ∉ ((Finset.Icc 1 N).erase n |>.erase (n + 1)) := by
        simp
      rw [hsplit, Finset.sum_insert hn1, Finset.sum_insert hn2,
        Finset.sum_insert hn1, Finset.sum_insert hn2]
      have hrest_k :
          ∑ k ∈ ((Finset.Icc 1 N).erase n |>.erase (n + 1)),
            ∑ w ∈ binGen k, (g w - g w.dropLast) ^ 2 =
          ∑ k ∈ ((Finset.Icc 1 N).erase n |>.erase (n + 1)),
            ∑ w ∈ binGen k, (h w - h w.dropLast) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun w hw ↦ ?_
        have hkn1 : k ≠ n + 1 := (Finset.mem_erase.mp hk).1
        have hkn : k ≠ n := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hwlen : w.length = k := mem_binGen_iff.mp hw
        have hwz : w ≠ z := fun heq ↦ hkn (by rw [← hwlen, heq, hzlen])
        have hwdz : w.dropLast ≠ z := fun heq ↦ hkn1 (by
          have h1 := congrArg List.length heq
          rw [List.length_dropLast, hwlen, hzlen] at h1
          omega)
        simp [g, hwz, hwdz]
      have hgen_n :
          (∑ w ∈ binGen n, (g w - g w.dropLast) ^ 2) -
            (∑ w ∈ binGen n, (h w - h w.dropLast) ^ 2) =
          (h z + t - h z.dropLast) ^ 2 - (h z - h z.dropLast) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ hz, ← Finset.add_sum_erase _ _ hz]
        have hrest_n :
            ∑ w ∈ (binGen n).erase z, (g w - g w.dropLast) ^ 2 =
              ∑ w ∈ (binGen n).erase z, (h w - h w.dropLast) ^ 2 := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hwz : w ≠ z := (Finset.mem_erase.mp hw).1
          have hwlen : w.length = n := mem_binGen_iff.mp (Finset.mem_erase.mp hw).2
          have hwdz : w.dropLast ≠ z := fun heq ↦ by
            have h1 := congrArg List.length heq
            rw [List.length_dropLast, hwlen, hzlen] at h1
            omega
          simp [g, hwz, hwdz]
        have hdz : z.dropLast ≠ z := fun heq ↦ by
          have h1 := congrArg List.length heq
          rw [List.length_dropLast, hzlen] at h1
          omega
        rw [hrest_n]
        simp only [g, ↓reduceIte, hdz, add_zero]
        ring
      have hzf : z ++ [false] ∈ binGen (n + 1) := by
        rw [mem_binGen_iff, List.length_append, List.length_singleton, hzlen]
      have hzt : z ++ [true] ∈ binGen (n + 1) := by
        rw [mem_binGen_iff, List.length_append, List.length_singleton, hzlen]
      have hzft : z ++ [false] ≠ z ++ [true] := by simp
      have hzt_mem : z ++ [true] ∈ (binGen (n + 1)).erase (z ++ [false]) :=
        Finset.mem_erase.mpr ⟨hzft.symm, hzt⟩
      have hgen_n1 :
          (∑ w ∈ binGen (n + 1), (g w - g w.dropLast) ^ 2) -
            (∑ w ∈ binGen (n + 1), (h w - h w.dropLast) ^ 2) =
          (h (z ++ [false]) - (h z + t)) ^ 2 + (h (z ++ [true]) - (h z + t)) ^ 2 -
            ((h (z ++ [false]) - h z) ^ 2 + (h (z ++ [true]) - h z) ^ 2) := by
        rw [← Finset.add_sum_erase _ _ hzf, ← Finset.add_sum_erase _ _ hzt_mem,
          ← Finset.add_sum_erase _ _ hzf, ← Finset.add_sum_erase _ _ hzt_mem]
        have hrest_n1 :
            ∑ w ∈ ((binGen (n + 1)).erase (z ++ [false])).erase (z ++ [true]),
              (g w - g w.dropLast) ^ 2 =
            ∑ w ∈ ((binGen (n + 1)).erase (z ++ [false])).erase (z ++ [true]),
              (h w - h w.dropLast) ^ 2 := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hwt : w ≠ z ++ [true] := (Finset.mem_erase.mp hw).1
          have hwf : w ≠ z ++ [false] := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          have hwlen : w.length = n + 1 :=
            mem_binGen_iff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
          have hwz : w ≠ z := fun heq ↦ by rw [heq, hzlen] at hwlen; omega
          have hwdz : w.dropLast ≠ z := by
            intro heq
            have hne : w ≠ [] := by intro hnil; rw [hnil] at hwlen; simp at hwlen
            have hlast := w.dropLast_append_getLast hne
            rw [heq] at hlast
            cases hb : w.getLast hne <;> rw [hb] at hlast
            · exact hwf hlast.symm
            · exact hwt hlast.symm
          simp [g, hwz, hwdz]
        have hzf_ne : z ++ [false] ≠ z := by
          intro heq
          have h1 := congrArg List.length heq
          simp at h1
        have hzt_ne : z ++ [true] ≠ z := by
          intro heq
          have h1 := congrArg List.length heq
          simp at h1
        rw [hrest_n1]
        simp only [g, hzf_ne, hzt_ne, ↓reduceIte, add_zero, List.dropLast_concat]
        ring
      rw [hrest_k]
      have h1 := hgen_n
      have h2 := hgen_n1
      dsimp only [δ]
      linarith
    linarith
  have hδ0 : δ = 0 := by
    by_contra hne
    have h1 := hquad (δ / 3)
    have h2 : 3 * (δ / 3) ^ 2 - 2 * (δ / 3) * δ = -(δ ^ 2 / 3) := by ring
    have hpos : 0 < δ ^ 2 := sq_pos_of_ne_zero hne
    linarith
  dsimp only [δ] at hδ0
  linarith

private lemma binVal_dropLast_le_of_le {u v : List Bool} {k : ℕ}
    (hu : u ∈ binGen (k + 1)) (hv : v ∈ binGen (k + 1)) (hval : binVal u ≤ binVal v) :
    binVal u.dropLast ≤ binVal v.dropLast := by
  have hulen : u.length = k + 1 := mem_binGen_iff.mp hu
  have hvlen : v.length = k + 1 := mem_binGen_iff.mp hv
  have hune : u ≠ [] := by intro hnil; rw [hnil] at hulen; simp at hulen
  have hvne : v ≠ [] := by intro hnil; rw [hnil] at hvlen; simp at hvlen
  have hu_split : u.dropLast ++ [u.getLast hune] = u := List.dropLast_append_getLast hune
  have hv_split : v.dropLast ++ [v.getLast hvne] = v := List.dropLast_append_getLast hvne
  rw [← hu_split, binVal_append_bool, ← hv_split, binVal_append_bool] at hval
  cases hb1 : u.getLast hune <;> cases hb2 : v.getLast hvne <;> simp_all <;> omega

/-- Monotonicity propagation along the binary tree (Section 2.1, lines 606–611): if `h` minimizes
`spreadCost · N` among all configurations agreeing with `h` at `[]` and on `binGen N`, and `h` is
monotone with respect to `binVal` (equivalently lexicographic order, via `binVal_lt_iff_lex`) on
`binGen N`, then `h` is monotone with respect to `binVal` on `binGen k` for every `k ≤ N`. -/
theorem monotone_on_binGen_of_spreadCost_min {h : List Bool → ℝ} {N : ℕ}
    (hmin : ∀ g : List Bool → ℝ, g [] = h [] → (∀ w ∈ binGen N, g w = h w) →
      spreadCost h N ≤ spreadCost g N)
    (hmonoN : ∀ z ∈ binGen N, ∀ y ∈ binGen N, binVal z ≤ binVal y → h z ≤ h y) :
    ∀ k ≤ N, ∀ u ∈ binGen k, ∀ v ∈ binGen k, binVal u ≤ binVal v → h u ≤ h v := by
  have hharm := isTreeHarmonic_sub_root_of_spreadCost_min hmin
  intro k
  induction k with
  | zero =>
    intro _ u hu v hv _
    rw [binGen_zero, Finset.mem_singleton] at hu hv
    subst hu hv
    exact le_rfl
  | succ k ih =>
    intro hk u hu v hv hval
    have hcoeff_pos : (0 : ℝ) < (2 : ℝ) ^ (N - (k + 1) + 1) - 1 := by
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (N - (k + 1)) :=
        one_le_pow₀ (by norm_num)
      rw [pow_succ']
      linarith
    have hcoeff_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (N - (k + 1)) - 1 := by
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (N - (k + 1)) :=
        one_le_pow₀ (by norm_num)
      linarith
    have hSu : descendantBoundarySum (fun z ↦ h z - h []) N u =
        ((2 : ℝ) ^ (N - (k + 1) + 1) - 1) * (h u - h []) -
          ((2 : ℝ) ^ (N - (k + 1)) - 1) * (h u.dropLast - h []) :=
      descendantBoundarySum_eq_of_isTreeHarmonic hharm (by omega) hk hu
    have hSv : descendantBoundarySum (fun z ↦ h z - h []) N v =
        ((2 : ℝ) ^ (N - (k + 1) + 1) - 1) * (h v - h []) -
          ((2 : ℝ) ^ (N - (k + 1)) - 1) * (h v.dropLast - h []) :=
      descendantBoundarySum_eq_of_isTreeHarmonic hharm (by omega) hk hv
    have hS_le : descendantBoundarySum (fun z ↦ h z - h []) N u ≤
        descendantBoundarySum (fun z ↦ h z - h []) N v := by
      have hulen : u.length = k + 1 := mem_binGen_iff.mp hu
      have hvlen : v.length = k + 1 := mem_binGen_iff.mp hv
      rw [descendantBoundarySum_def, descendantBoundarySum_def, hulen, hvlen]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have hwlen : w.length = N - (k + 1) := mem_binGen_iff.mp hw
      have huw : u ++ w ∈ binGen N := by
        have hlen : k + 1 + (N - (k + 1)) = N := by omega
        simpa [hlen] using append_mem_binGen hu hw
      have hvw : v ++ w ∈ binGen N := by
        have hlen : k + 1 + (N - (k + 1)) = N := by omega
        simpa [hlen] using append_mem_binGen hv hw
      have hval_ext : binVal (u ++ w) ≤ binVal (v ++ w) := by
        rw [binVal_append, binVal_append, hwlen]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hval) _
      linarith [hmonoN (u ++ w) huw (v ++ w) hvw hval_ext]
    have hdrop_le : h u.dropLast ≤ h v.dropLast :=
      ih (by omega) u.dropLast (dropLast_mem_binGen hu) v.dropLast (dropLast_mem_binGen hv)
        (binVal_dropLast_le_of_le hu hv hval)
    have hmul_le : ((2 : ℝ) ^ (N - (k + 1) + 1) - 1) * (h u - h []) ≤
        ((2 : ℝ) ^ (N - (k + 1) + 1) - 1) * (h v - h []) := by
      nlinarith
    have hsub_le : h u - h [] ≤ h v - h [] :=
      le_of_mul_le_mul_left hmul_le hcoeff_pos
    linarith

/-! ### Concrete non-vacuity checks -/

/-- The identically zero configuration solves the tree Dirichlet problem with zero boundary data at
every horizon `M`. -/
theorem isTreeHarmonic_zero (M : ℕ) : IsTreeHarmonic (fun _ ↦ 0) M (fun _ ↦ 0) := by
  refine ⟨rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ by norm_num⟩

/-- Non-degeneracy witness: at horizon `M = 1` with boundary data `u [false] = -1`, `u [true] = 1`,
the configuration sending `[false] ↦ -1`, `[true] ↦ 1`, and `0` elsewhere solves `IsTreeHarmonic`,
has descendant boundary sum `-1` at `[false]`, and strictly separates `[false]` and `[true]`. -/
theorem exists_isTreeHarmonic_one_strict_mono :
    let u : List Bool → ℝ := fun z ↦
      if z = [false] then -1 else if z = [true] then 1 else 0
    ∃ h : List Bool → ℝ, IsTreeHarmonic h 1 u ∧
      descendantBoundarySum u 1 [false] = -1 ∧ h [false] < h [true] := by
  intro u
  refine ⟨u, ⟨by simp [u], fun _ _ ↦ rfl, fun n hn _ _ ↦ by simp at hn⟩, ?_, ?_⟩
  · rw [descendantBoundarySum_of_length_eq u (z := [false]) (by simp)]
    simp [u]
  · norm_num [u]

end Papers.arxiv_2407_15533
