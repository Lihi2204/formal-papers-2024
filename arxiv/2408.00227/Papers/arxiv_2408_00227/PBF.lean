module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Z. Wan, "Finding a Shortest $M$-link
   Path in a Monge Directed Acyclic Graph", arXiv:2408.00227, https://arxiv.org/abs/2408.00227.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00227.Defs
public import Papers.arxiv_2408_00227.LinearDP
public import Papers.arxiv_2408_00227.SMAWK

import Mathlib.Tactic.Ring

/-!
# Parsimonious Bellman-Ford (`PBF`, Section 2, Table 1)

This module implements and verifies the Parsimonious Bellman-Ford subroutine **`PBF(s, m, n)`**
of Joy Z. Wan (`arXiv:2408.00227`, Section 2, Table 1, lines 335–383).

Given a Monge DAG $G_s$ on $[s : N]$ and $1 \le m$, $s + m < n \le N$, `pbf G m n` computes:
* $f_s(m, j)$ for all $j \in [s + m : n]$, and
* $f_s(m + 1, j)$ for all $j \in [s + m + 1 : n]$,

in exact $\Theta(m(n - s + 1 - m))$ time (both lower and upper bounds proved) and
$O(n - s + 1 - m)$ working space via $m$ calls to `smawkColMin`.
-/

namespace Papers.arxiv_2408_00227

open Cslib.Algorithms.Lean

public section

variable {s N : ℕ}

/-- Iterative loop of Parsimonious Bellman-Ford advancing the dynamic-programming layer from
`k` links to `m` links (Table 1, lines 370–376). -/
noncomputable def pbfLoop (G : MongeDAG s N) (m n k : ℕ) (f : Array ℝ) : CostM (Array ℝ) :=
  if hk : k < m then do
    let W := n - s + 1 - m
    let rows := rangeList (s + k) (s + k + W - 1)
    let cols := rangeArray (s + k + 1) (s + k + W)
    let idx ← CostM.withLiveSpace f.size
      (smawkColMin .first (fun i j ↦ shiftedGet f (s + k) i + G.c i j) rows cols)
    let fNext : Array ℝ := Array.ofFn (fun t : Fin W ↦
      let i := if ht : t.val < idx.size then idx[t.val] else s + k
      shiftedGet f (s + k) i + G.c i (s + k + 1 + t.val))
    CostM.tickBoth W (f.size + fNext.size)
    pbfLoop G m n (k + 1) fNext
  else do
    pure f
termination_by m - k

/-- Parsimonious Bellman-Ford subroutine **`PBF(s, m, n)`** (Section 2, Table 1, lines 335–383).
For $1 \le m$ and $s + m < n \le N$, returns `(f, fBar)` where:
* `f` has size $n - s + 1 - m$ and `f[j - (s + m)] = f_s(m, j)` for $j \in [s + m : n]$;
* `fBar` has size $n - s - m$ and `fBar[j - (s + m + 1)] = f_s(m + 1, j)` for
  $j \in [s + m + 1 : n]$. -/
noncomputable def pbf (G : MongeDAG s N) (m n : ℕ) : CostM (Array ℝ × Array ℝ) := do
  let W := n - s + 1 - m
  let f1 : Array ℝ := Array.ofFn (fun t : Fin W ↦ G.c s (s + 1 + t.val))
  CostM.tickBoth W W
  let fm ← pbfLoop G m n 1 f1
  let rows := rangeList (s + m) (n - 1)
  let cols := rangeArray (s + m + 1) n
  let idxBar ← CostM.withLiveSpace fm.size
    (smawkColMin .first (fun i j ↦ shiftedGet fm (s + m) i + G.c i j) rows cols)
  let fBar : Array ℝ := Array.ofFn (fun t : Fin (n - s - m) ↦
    let i := if ht : t.val < idxBar.size then idxBar[t.val] else s + m
    shiftedGet fm (s + m) i + G.c i (s + m + 1 + t.val))
  CostM.tickBoth (n - s - m) (fm.size + fBar.size)
  pure (fm, fBar)

private theorem pbfLoop_spec (G : MongeDAG s N) {m n : ℕ}
    (hm : 1 ≤ m) (hsmn : s + m < n) (hnN : n ≤ N)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (f : Array ℝ)
    (hfsz : f.size = n - s + 1 - m)
    (hfval : ∀ (t : ℕ) (ht : t < n - s + 1 - m),
      f[t]'(by rw [hfsz]; omega) = G.minLinkLen k (s + k + t)) :
    let W := n - s + 1 - m
    let out := pbfLoop G m n k f
    (∃ hsz : out.ret.size = W,
      ∀ (t : ℕ) (ht : t < W), out.ret[t]'(by rw [hsz]; omega) = G.minLinkLen m (s + m + t)) ∧
    (m - k) * W ≤ out.time.steps ∧
    out.time.steps ≤ (m - k) * (24 * W) ∧
    out.time.space ≤ 20 * W + 4 := by
  suffices ∀ (rem k : ℕ) (f : Array ℝ),
      m - k = rem → 1 ≤ k → k ≤ m → (hfsz : f.size = n - s + 1 - m) →
      (∀ (t : ℕ) (ht : t < n - s + 1 - m),
        f[t]'(by rw [hfsz]; omega) = G.minLinkLen k (s + k + t)) →
      let W := n - s + 1 - m
      let out := pbfLoop G m n k f
      (∃ hsz : out.ret.size = W,
        ∀ (t : ℕ) (ht : t < W), out.ret[t]'(by rw [hsz]; omega) = G.minLinkLen m (s + m + t)) ∧
      (m - k) * W ≤ out.time.steps ∧
      out.time.steps ≤ (m - k) * (24 * W) ∧
      out.time.space ≤ 20 * W + 4 by
    exact this (m - k) k f rfl hk1 hkm hfsz hfval
  intro rem
  induction rem with
  | zero =>
    intro k f hrem hk1 hkm hfsz hfval
    have hkeq : k = m := by omega
    subst hkeq
    have hret : (pbfLoop G k n k f).ret = f := by unfold pbfLoop; simp
    have hst : (pbfLoop G k n k f).time.steps = 0 := by unfold pbfLoop; simp
    have hsp : (pbfLoop G k n k f).time.space = 0 := by unfold pbfLoop; simp
    refine ⟨⟨by rw [hret]; exact hfsz, fun t ht ↦ by simp only [hret]; exact hfval t ht⟩,
      by rw [hst]; simp, by rw [hst]; simp, by rw [hsp]; omega⟩
  | succ rem ih =>
    intro k f hrem hk1 hkm hfsz hfval
    have hklt : k < m := by omega
    let W := n - s + 1 - m
    have hW2 : 2 ≤ W := by omega
    let rows := rangeList (s + k) (s + k + W - 1)
    let cols := rangeArray (s + k + 1) (s + k + W)
    have hrows_len : rows.length = W := by
      rw [rangeList_length_of_le (by omega)]; omega
    have hcols_sz : cols.size = W := by
      rw [rangeArray_size_of_le (by omega)]; omega
    have hM := isUpperMonge_of_mongeDAG G (shiftedGet f (s + k)) rows cols
      (fun i hi ↦ by have := mem_rangeList_iff.mp hi; omega)
      (fun j hj ↦ by have := mem_rangeArray_toList_iff.mp hj; omega)
    have hvalid : ∀ j ∈ cols.toList, ∃ i ∈ rows, i < j := by
      intro j hj
      have hj' := mem_rangeArray_toList_iff.mp hj
      exact ⟨s + k, mem_rangeList_iff.mpr ⟨le_rfl, by omega⟩, by omega⟩
    have hsm_spec := smawkColMin_spec .first (fun i j ↦ shiftedGet f (s + k) i + G.c i j)
      rows cols hM (rangeList_pairwise_lt _ _) (rangeArray_pairwise_lt _ _) hvalid
    have hsm_st := smawkColMin_steps_le .first (fun i j ↦ shiftedGet f (s + k) i + G.c i j)
      rows cols hM (rangeList_pairwise_lt _ _) (rangeArray_pairwise_lt _ _) hvalid
    have hsm_sp := smawkColMin_space_le .first (fun i j ↦ shiftedGet f (s + k) i + G.c i j)
      rows cols hM (rangeList_pairwise_lt _ _) (rangeArray_pairwise_lt _ _) hvalid
    obtain ⟨idx, hidx_eq⟩ :
        ∃ a, (smawkColMin .first (fun i j ↦ shiftedGet f (s + k) i + G.c i j) rows cols).ret = a :=
      ⟨_, rfl⟩
    dsimp only at hsm_spec
    simp only [hidx_eq] at hsm_spec
    have hidx_sz : idx.size = W := by rw [hsm_spec.1, hcols_sz]
    let fNext : Array ℝ := Array.ofFn (fun t : Fin W ↦
      let i := if ht : t.val < idx.size then idx[t.val] else s + k
      shiftedGet f (s + k) i + G.c i (s + k + 1 + t.val))
    have hfNext_sz : fNext.size = W := by simp [fNext]
    have hfNext_val : ∀ (t : ℕ) (ht : t < W),
        fNext[t]'(by rw [hfNext_sz]; omega) = G.minLinkLen (k + 1) (s + (k + 1) + t) := by
      intro t ht
      have ht1 : t < cols.size := by omega
      have ht2 : t < idx.size := by omega
      have hopt := isOptRow_iff.mp (hsm_spec.2 t ht1)
      have hcolEq : cols[t]'ht1 = s + k + 1 + t := rangeArray_getElem ht1
      have hj_eq : s + (k + 1) + t = s + k + 1 + t := by omega
      have hi_mem := mem_rangeList_iff.mp hopt.1
      have hi_lt : idx[t]'ht2 < s + k + 1 + t := hcolEq ▸ hopt.2.1
      have hget : fNext[t]'(by rw [hfNext_sz]; omega) =
          shiftedGet f (s + k) (idx[t]'ht2) + G.c (idx[t]'ht2) (s + k + 1 + t) := by
        simp [fNext, ht2]
      rw [hget, hj_eq, G.minLinkLen_succ_eq_min hk1 (by omega) (by omega)]
      apply le_antisymm
      · rw [Finset.le_inf'_iff]
        intro u hu
        rcases Finset.mem_Icc.mp hu with ⟨hu1, hu2⟩
        have hle := hopt.2.2.1 u (mem_rangeList_iff.mpr ⟨hu1, by omega⟩) (by rw [hcolEq]; omega)
        rw [hcolEq] at hle
        have hfu : shiftedGet f (s + k) u = G.minLinkLen k u := by
          rw [shiftedGet_eq (by omega)]
          simpa [Nat.add_sub_cancel' hu1] using hfval (u - (s + k)) (by omega)
        rwa [hfu] at hle
      · have hfi : shiftedGet f (s + k) (idx[t]'ht2) = G.minLinkLen k (idx[t]'ht2) := by
          rw [shiftedGet_eq (by omega)]
          simpa [Nat.add_sub_cancel' hi_mem.1] using hfval (idx[t]'ht2 - (s + k)) (by omega)
        rw [hfi]
        exact Finset.inf'_le (f := fun u ↦ G.minLinkLen k u + G.c u (s + k + 1 + t))
          (Finset.mem_Icc.mpr ⟨hi_mem.1, by omega⟩)
    have hrec := ih (k + 1) fNext (by omega) (by omega) (by omega) hfNext_sz hfNext_val
    dsimp only at hrec
    have hret : (pbfLoop G m n k f).ret = (pbfLoop G m n (k + 1) fNext).ret := by
      conv_lhs => unfold pbfLoop
      simp only [hklt, dite_true, TimeM.ret_bind, CostM.ret_withLiveSpace, hidx_eq,
        W, rows, cols, fNext]
    have hst : (pbfLoop G m n k f).time.steps =
        (smawkColMin .first (fun i j ↦ shiftedGet f (s + k) i + G.c i j) rows cols).time.steps +
        (W + (pbfLoop G m n (k + 1) fNext).time.steps) := by
      conv_lhs => unfold pbfLoop
      simp only [hklt, dite_true, CostM.steps_bind, CostM.steps_withLiveSpace,
        CostM.steps_tickBoth, CostM.ret_withLiveSpace, hidx_eq, W, rows, cols, fNext]
    have hsp : (pbfLoop G m n k f).time.space =
        max (f.size + (smawkColMin .first
            (fun i j ↦ shiftedGet f (s + k) i + G.c i j) rows cols).time.space)
          (max (f.size + fNext.size) (pbfLoop G m n (k + 1) fNext).time.space) := by
      conv_lhs => unfold pbfLoop
      simp only [hklt, dite_true, CostM.space_bind, CostM.space_withLiveSpace,
        CostM.space_tickBoth, CostM.ret_withLiveSpace, hidx_eq, W, rows, cols, fNext]
    refine ⟨⟨by rw [hret]; exact hrec.1.1, fun t ht ↦ ?_⟩, ?_, ?_, ?_⟩
    · simp only [hret]
      exact hrec.1.2 t ht
    · rw [hst]
      have hmul : (m - k) * (n - s + 1 - m) =
          (n - s + 1 - m) + (m - (k + 1)) * (n - s + 1 - m) := by
        have h1 : m - k = 1 + (m - (k + 1)) := by omega
        rw [h1, Nat.add_mul, Nat.one_mul]
      omega
    · rw [hst]
      have hmul : (m - k) * (24 * (n - s + 1 - m)) =
          24 * (n - s + 1 - m) + (m - (k + 1)) * (24 * (n - s + 1 - m)) := by
        have h1 : m - k = 1 + (m - (k + 1)) := by omega
        rw [h1, Nat.add_mul, Nat.one_mul]
      omega
    · rw [hsp]; omega

/-- Correctness and exact $\Theta(m(n - s + 1 - m))$ time, $O(n - s + 1 - m)$ space complexity
of Parsimonious Bellman-Ford `pbf` (Section 2, Table 1, lines 335–383). -/
theorem pbf_spec (G : MongeDAG s N) {m n : ℕ} (hm : 1 ≤ m) (hsmn : s + m < n) (hnN : n ≤ N) :
    let W := n - s + 1 - m
    let out := pbf G m n
    (∃ hsz1 : out.ret.1.size = W,
      ∀ (j : ℕ) (hj1 : s + m ≤ j) (hj2 : j ≤ n),
        out.ret.1[j - (s + m)]'(by rw [hsz1]; omega) = G.minLinkLen m j) ∧
    (∃ hsz2 : out.ret.2.size = n - s - m,
      ∀ (j : ℕ) (hj1 : s + m + 1 ≤ j) (hj2 : j ≤ n),
        out.ret.2[j - (s + m + 1)]'(by rw [hsz2]; omega) = G.minLinkLen (m + 1) j) ∧
    m * W ≤ out.time.steps ∧
    out.time.steps ≤ 24 * m * W ∧
    out.time.space ≤ 20 * W + 4 := by
  let W := n - s + 1 - m
  have hW2 : 2 ≤ W := by omega
  let f1 : Array ℝ := Array.ofFn (fun t : Fin W ↦ G.c s (s + 1 + t.val))
  have hf1_sz : f1.size = W := by simp [f1]
  have hf1_val : ∀ (t : ℕ) (ht : t < W),
      f1[t]'(by rw [hf1_sz]; omega) = G.minLinkLen 1 (s + 1 + t) := by
    intro t ht
    simp only [f1, Array.getElem_ofFn]
    exact (G.minLinkLen_one (by omega) (by omega)).symm
  have hloop := pbfLoop_spec G hm hsmn hnN 1 le_rfl hm f1 hf1_sz hf1_val
  obtain ⟨fm, hfm_eq⟩ : ∃ a, (pbfLoop G m n 1 f1).ret = a := ⟨_, rfl⟩
  dsimp only at hloop
  simp only [hfm_eq] at hloop
  have hfm_sz : fm.size = W := hloop.1.1
  let rows := rangeList (s + m) (n - 1)
  let cols := rangeArray (s + m + 1) n
  have hrows_len : rows.length = W - 1 := by
    rw [rangeList_length_of_le (by omega)]; omega
  have hcols_sz : cols.size = W - 1 := by
    rw [rangeArray_size_of_le (by omega)]; omega
  have hM := isUpperMonge_of_mongeDAG G (shiftedGet fm (s + m)) rows cols
    (fun i hi ↦ by have := mem_rangeList_iff.mp hi; omega)
    (fun j hj ↦ by have := mem_rangeArray_toList_iff.mp hj; omega)
  have hvalid : ∀ j ∈ cols.toList, ∃ i ∈ rows, i < j := by
    intro j hj
    have hj' := mem_rangeArray_toList_iff.mp hj
    exact ⟨s + m, mem_rangeList_iff.mpr ⟨le_rfl, by omega⟩, by omega⟩
  have hsm_spec := smawkColMin_spec .first (fun i j ↦ shiftedGet fm (s + m) i + G.c i j)
    rows cols hM (rangeList_pairwise_lt _ _) (rangeArray_pairwise_lt _ _) hvalid
  have hsm_st := smawkColMin_steps_le .first (fun i j ↦ shiftedGet fm (s + m) i + G.c i j)
    rows cols hM (rangeList_pairwise_lt _ _) (rangeArray_pairwise_lt _ _) hvalid
  have hsm_sp := smawkColMin_space_le .first (fun i j ↦ shiftedGet fm (s + m) i + G.c i j)
    rows cols hM (rangeList_pairwise_lt _ _) (rangeArray_pairwise_lt _ _) hvalid
  obtain ⟨idxBar, hidxBar_eq⟩ :
      ∃ a, (smawkColMin .first (fun i j ↦ shiftedGet fm (s + m) i + G.c i j) rows cols).ret = a :=
    ⟨_, rfl⟩
  dsimp only at hsm_spec
  simp only [hidxBar_eq] at hsm_spec
  have hidxBar_sz : idxBar.size = W - 1 := by rw [hsm_spec.1, hcols_sz]
  let fBar : Array ℝ := Array.ofFn (fun t : Fin (n - s - m) ↦
    let i := if ht : t.val < idxBar.size then idxBar[t.val] else s + m
    shiftedGet fm (s + m) i + G.c i (s + m + 1 + t.val))
  have hfBar_sz : fBar.size = n - s - m := by simp [fBar]
  have hret : (pbf G m n).ret = (fm, fBar) := by
    simp only [pbf, TimeM.ret_bind, CostM.ret_withLiveSpace, TimeM.ret_pure,
      hfm_eq, hidxBar_eq, W, f1, rows, cols, fBar]
  have hst : (pbf G m n).time.steps =
      W + ((pbfLoop G m n 1 f1).time.steps +
      ((smawkColMin .first (fun i j ↦ shiftedGet fm (s + m) i + G.c i j) rows cols).time.steps +
      ((n - s - m) + 0))) := by
    simp only [pbf, CostM.steps_bind, CostM.steps_withLiveSpace, CostM.steps_tickBoth,
      CostM.steps_pure, CostM.ret_withLiveSpace, hfm_eq, hidxBar_eq, W, f1, rows, cols]
  have hsp : (pbf G m n).time.space =
      max W (max (pbfLoop G m n 1 f1).time.space
        (max (fm.size + (smawkColMin .first
            (fun i j ↦ shiftedGet fm (s + m) i + G.c i j) rows cols).time.space)
          (max (fm.size + fBar.size) 0))) := by
    simp only [pbf, CostM.space_bind, CostM.space_withLiveSpace, CostM.space_tickBoth,
      CostM.space_pure, CostM.ret_withLiveSpace, hfm_eq, hidxBar_eq, W, f1, rows, cols, fBar]
  refine ⟨⟨by rw [hret]; exact hfm_sz, ?_⟩, ⟨by rw [hret]; exact hfBar_sz, ?_⟩, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    simp only [hret]
    simpa [Nat.add_sub_cancel' hj1] using hloop.1.2 (j - (s + m)) (by omega)
  · intro j hj1 hj2
    simp only [hret]
    set t := j - (s + m + 1)
    have ht1 : t < cols.size := by omega
    have ht2 : t < idxBar.size := by omega
    have hopt := isOptRow_iff.mp (hsm_spec.2 t ht1)
    have hcolEq : cols[t]'ht1 = j := by rw [rangeArray_getElem ht1]; omega
    have hi_mem := mem_rangeList_iff.mp hopt.1
    have hi_lt : idxBar[t]'ht2 < j := hcolEq ▸ hopt.2.1
    have hget : fBar[t]'(by rw [hfBar_sz]; omega) =
        shiftedGet fm (s + m) (idxBar[t]'ht2) + G.c (idxBar[t]'ht2) j := by
      have hj_eq : s + m + 1 + t = j := by omega
      simp [fBar, ht2, hj_eq]
    rw [hget, G.minLinkLen_succ_eq_min hm (by omega) (by omega : j ≤ N)]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro u hu
      rcases Finset.mem_Icc.mp hu with ⟨hu1, hu2⟩
      have hle := hopt.2.2.1 u (mem_rangeList_iff.mpr ⟨hu1, by omega⟩) (by rw [hcolEq]; omega)
      rw [hcolEq] at hle
      have hfu : shiftedGet fm (s + m) u = G.minLinkLen m u := by
        rw [shiftedGet_eq (by omega)]
        simpa [Nat.add_sub_cancel' hu1] using hloop.1.2 (u - (s + m)) (by omega)
      rwa [hfu] at hle
    · have hfi : shiftedGet fm (s + m) (idxBar[t]'ht2) = G.minLinkLen m (idxBar[t]'ht2) := by
        rw [shiftedGet_eq (by omega)]
        simpa [Nat.add_sub_cancel' hi_mem.1] using hloop.1.2 (idxBar[t]'ht2 - (s + m)) (by omega)
      rw [hfi]
      exact Finset.inf'_le (f := fun u ↦ G.minLinkLen m u + G.c u j)
        (Finset.mem_Icc.mpr ⟨hi_mem.1, by omega⟩)
  · rw [hst]
    have hmul : m * (n - s + 1 - m) = (n - s + 1 - m) + (m - 1) * (n - s + 1 - m) := by
      symm
      calc (n - s + 1 - m) + (m - 1) * (n - s + 1 - m)
          = 1 * (n - s + 1 - m) + (m - 1) * (n - s + 1 - m) := by rw [Nat.one_mul]
        _ = (1 + (m - 1)) * (n - s + 1 - m) := by rw [← Nat.add_mul]
        _ = m * (n - s + 1 - m) := by rw [show 1 + (m - 1) = m by omega]
    omega
  · rw [hst]
    have hmul : 24 * m * (n - s + 1 - m) =
        24 * (n - s + 1 - m) + (m - 1) * (24 * (n - s + 1 - m)) := by
      symm
      calc 24 * (n - s + 1 - m) + (m - 1) * (24 * (n - s + 1 - m))
          = 1 * (24 * (n - s + 1 - m)) + (m - 1) * (24 * (n - s + 1 - m)) := by rw [Nat.one_mul]
        _ = (1 + (m - 1)) * (24 * (n - s + 1 - m)) := by rw [← Nat.add_mul]
        _ = m * (24 * (n - s + 1 - m)) := by rw [show 1 + (m - 1) = m by omega]
        _ = 24 * m * (n - s + 1 - m) := by ring
    omega
  · rw [hsp]; omega

end

end Papers.arxiv_2408_00227
