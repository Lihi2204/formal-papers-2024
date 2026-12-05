module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09893.WaveletMatrix

import Mathlib.Tactic.Ring

/-!
# Heap-Shaped Dynamic RMQ and 5-Sided Orthogonal Range Queries (`arXiv:2403.09893`, §5)

This module gives the exact mathematical specification and correctness proofs for the dynamic RMQ
tree and 5-sided orthogonal range witness query of Section 5 (`main.tex:482–556`) of Zsuzsanna
Lipták, Francesco Masillo, and Gonzalo Navarro, *"BAT-LZ Out of Hell"* (`arXiv:2403.09893`):

1. **Heap-Shaped Dynamic RMQ Tree:** complete binary heap tree on `M = 2 ^ L` leaves (`1..2M-1`),
   storing 1 direction bit per internal node (`IsValidHeapBits`), supporting `O(log n)` downward
   navigation (`navigateHeap`), arbitrary leaf updates (`updateHeapBits`), and bottom-up canonical
   range decomposition (`segRangeNodes`) into at most `2 * (L + 1)` maximal heap nodes.
2. **5-Sided Dynamic Orthogonal Range Witness Query (`query5Sided`):** combining `wmRangeDecomp`,
   `segRangeNodes`, `navigateHeap`, and `wmTrackDown` solves 5-sided queries
   `[x1, x2) × [y1, y2) × [ℓ, ∞)` with exact witness recovery of `S[j]`.

## Main definitions

* `segSubtreeRange`, `segSubtreeMax`: leaf interval and maximum value of any heap node.
* `IsValidHeapBits`, `navigateHeap`, `updateHeapBits`, `segRangeNodes`: 1-bit heap-shaped dynamic
  RMQ tree and bottom-up canonical range decomposition.
* `query5Sided`: pure 5-sided dynamic orthogonal range witness query on the Wavelet Matrix +
  1-bit heap RMQ representation.

## Main results

* `segSubtreeMax_le_iff`, `le_segSubtreeMax`, `segSubtreeMax_leaf`, `segSubtreeMax_internal`:
  algebraic laws for heap subtree maxima.
* `navigateHeap_spec`, `updateHeapBits_valid`, `segRangeNodes_spec`: exactness of 1-bit heap RMQ
  navigation, arbitrary leaf updates, and canonical range decomposition.
* `query5Sided_spec`: end-to-end correctness of 5-sided orthogonal range emptiness and witness
  recovery (`main.tex:530–549`).
-/

public section

namespace Papers.arxiv_2403_09893

/-! ## Heap-Shaped Dynamic RMQ Tree (§5, `main.tex:493–556`) -/

/-- Leaf interval `[lo, hi)` (inside `[0, 2^L)`) covered by node `node` in a complete binary heap
tree of size `M = 2 ^ L` (`1 ≤ node < 2 * M`). -/
@[expose] def segSubtreeRange (L node : ℕ) : ℕ × ℕ :=
  let d := Nat.log 2 node
  let span := 2 ^ (L - d)
  let offset := node - 2 ^ d
  (offset * span, (offset + 1) * span)

/-- Explicit `(lo, hi)` expansion of `segSubtreeRange`. -/
theorem segSubtreeRange_eq_pair (L node : ℕ) :
    segSubtreeRange L node =
      ((node - 2 ^ Nat.log 2 node) * 2 ^ (L - Nat.log 2 node),
        (node - 2 ^ Nat.log 2 node + 1) * 2 ^ (L - Nat.log 2 node)) := rfl

/-- Maximum of `val` over the leaf interval of `node`. -/
@[expose] def segSubtreeMax (L : ℕ) (val : ℕ → ℕ) (node : ℕ) : ℕ :=
  let r := segSubtreeRange L node
  ((List.range (r.2 - r.1)).map (fun k => val (r.1 + k))).foldl max 0

/-- Congruence for `segSubtreeMax` when two value functions agree on `segSubtreeRange L node`. -/
theorem segSubtreeMax_congr {L : ℕ} {v₁ v₂ : ℕ → ℕ} {node : ℕ}
    (h : ∀ k, (segSubtreeRange L node).1 ≤ k → k < (segSubtreeRange L node).2 → v₁ k = v₂ k) :
    segSubtreeMax L v₁ node = segSubtreeMax L v₂ node := by
  simp only [segSubtreeMax]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact h _ (Nat.le_add_right _ _) (by omega)

/-- **1-bit heap invariant (`main.tex:498–502`):** at every internal node `1 ≤ p < 2^L`, bit `false`
(`0`) indicates the left child `2*p` attains the subtree maximum, and bit `true` (`1`) indicates
the right child `2*p + 1` attains the subtree maximum. -/
@[expose] def IsValidHeapBits (L : ℕ) (val : ℕ → ℕ) (bits : ℕ → Bool) : Prop :=
  ∀ p, 1 ≤ p → p < 2 ^ L →
    if bits p then
      segSubtreeMax L val (2 * p) ≤ segSubtreeMax L val (2 * p + 1)
    else
      segSubtreeMax L val (2 * p + 1) ≤ segSubtreeMax L val (2 * p)

/-- Navigate down from `node` to a leaf by following the 1-bit heap pointers `bits`
(`p ↦ 2*p + (bits p).toNat`, `main.tex:499–502`), returning the leaf index `pos = leaf - 2^L`. -/
@[expose] def navigateHeap (L : ℕ) (bits : ℕ → Bool) (node : ℕ) : ℕ :=
  go node (L - Nat.log 2 node)
where
  /-- Helper taking `rem` downward steps. -/
  go (p : ℕ) : ℕ → ℕ
    | 0 => p - 2 ^ L
    | rem + 1 => go (2 * p + (bits p).toNat) rem

/-- Bottom-up ancestor update of the 1-bit heap array `bits` after an arbitrary update to leaf
`pos < 2^L` (`main.tex:508–527, 543–545`). -/
@[expose] def updateHeapBits (L : ℕ) (val : ℕ → ℕ) (bits : ℕ → Bool) (pos : ℕ) : ℕ → Bool :=
  go (2 ^ L + pos) L bits
where
  /-- Helper walking `rem` steps up from `cur` toward root `1`. -/
  go (cur : ℕ) : ℕ → (ℕ → Bool) → (ℕ → Bool)
    | 0, b => b
    | rem + 1, b =>
      let par := cur / 2
      let leftMax := segSubtreeMax L val (2 * par)
      let rightMax := segSubtreeMax L val (2 * par + 1)
      let bit := decide (leftMax < rightMax)
      go par rem (Function.update b par bit)

/-- Bottom-up canonical segment-tree decomposition of `[sp, ep) ⊆ [0, 2^L)` into at most
`2 * (L + 1)` maximal heap nodes (`main.tex:537–539`). -/
@[expose] def segRangeNodes (L sp ep : ℕ) : List ℕ :=
  go (2 ^ L + sp) (2 ^ L + ep) (L + 1) []
where
  /-- Iterative bottom-up scan emitting maximal nodes covering `[l, r)`. -/
  go (l r : ℕ) : ℕ → List ℕ → List ℕ
    | 0, acc => acc
    | rem + 1, acc =>
      if l < r then
        let l1 := if l % 2 = 1 then l + 1 else l
        let acc1 := if l % 2 = 1 then l :: acc else acc
        let r1 := if r % 2 = 1 then r - 1 else r
        let acc2 := if r % 2 = 1 then (r - 1) :: acc1 else acc1
        go (l1 / 2) (r1 / 2) rem acc2
      else
        acc

private theorem foldl_max_le_iff (xs : List ℕ) (init M : ℕ) :
    xs.foldl max init ≤ M ↔ init ≤ M ∧ ∀ x ∈ xs, x ≤ M := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Characterization of an upper bound on `segSubtreeMax`. -/
theorem segSubtreeMax_le_iff (L : ℕ) (val : ℕ → ℕ) (node M : ℕ) :
    segSubtreeMax L val node ≤ M ↔
      ∀ pos, (segSubtreeRange L node).1 ≤ pos → pos < (segSubtreeRange L node).2 → val pos ≤ M := by
  simp only [segSubtreeMax, foldl_max_le_iff, Nat.zero_le, true_and, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h pos h1 h2
    have hk := h (pos - (segSubtreeRange L node).1) (by omega)
    rwa [show (segSubtreeRange L node).1 + (pos - (segSubtreeRange L node).1) = pos by omega] at hk
  · intro h k hk
    exact h _ (Nat.le_add_right _ _) (by omega)

/-- Every leaf inside a heap node's range is bounded above by `segSubtreeMax`. -/
theorem le_segSubtreeMax (L : ℕ) (val : ℕ → ℕ) (node pos : ℕ)
    (h1 : (segSubtreeRange L node).1 ≤ pos) (h2 : pos < (segSubtreeRange L node).2) :
    val pos ≤ segSubtreeMax L val node :=
  (segSubtreeMax_le_iff L val node _).mp le_rfl pos h1 h2

private theorem log_two_mul {p : ℕ} (hp : 0 < p) : Nat.log 2 (2 * p) = Nat.log 2 p + 1 := by
  rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]

private theorem log_two_mul_add_one {p : ℕ} (hp : 0 < p) :
    Nat.log 2 (2 * p + 1) = Nat.log 2 p + 1 := by
  apply le_antisymm
  · apply Nat.lt_succ_iff.mp
    apply Nat.log_lt_of_lt_pow (by omega)
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by decide) p
    rw [Nat.pow_succ]
    omega
  · apply Nat.le_log_of_pow_le (by decide)
    have hle := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
    rw [Nat.pow_succ]
    omega

/-- Leaf node `2 ^ L + pos` covers the singleton interval `[pos, pos + 1)`. -/
theorem segSubtreeRange_leaf (L pos : ℕ) (hpos : pos < 2 ^ L) :
    segSubtreeRange L (2 ^ L + pos) = (pos, pos + 1) := by
  have hpow_pos : 0 < 2 ^ L := Nat.two_pow_pos L
  have hlog : Nat.log 2 (2 ^ L + pos) = L := by
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply Nat.log_lt_of_lt_pow (by omega)
      rw [Nat.pow_succ]; omega
    · apply Nat.le_log_of_pow_le (by decide); omega
  simp [segSubtreeRange, hlog]

/-- At a leaf node `2 ^ L + pos`, `segSubtreeMax` equals `val pos`. -/
theorem segSubtreeMax_leaf (L : ℕ) (val : ℕ → ℕ) {pos : ℕ} (hpos : pos < 2 ^ L) :
    segSubtreeMax L val (2 ^ L + pos) = val pos := by
  simp [segSubtreeMax, segSubtreeRange_leaf L pos hpos]

/-- Children of internal node `1 ≤ p < 2^L` bisect `segSubtreeRange L p`. -/
theorem segSubtreeRange_children (L p : ℕ) (hp1 : 1 ≤ p) (hp2 : p < 2 ^ L) :
    let r := segSubtreeRange L p
    let mid := r.1 + 2 ^ (L - Nat.log 2 p - 1)
    segSubtreeRange L (2 * p) = (r.1, mid) ∧
    segSubtreeRange L (2 * p + 1) = (mid, r.2) ∧
    mid = (r.1 + r.2) / 2 ∧
    r.2 = r.1 + 2 ^ (L - Nat.log 2 p) := by
  have hdp : Nat.log 2 p < L := Nat.log_lt_of_lt_pow (by omega) hp2
  have hlog0 : Nat.log 2 (2 * p) = Nat.log 2 p + 1 := log_two_mul (by omega)
  have hlog1 : Nat.log 2 (2 * p + 1) = Nat.log 2 p + 1 := log_two_mul_add_one (by omega)
  have hle : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hpow : 2 ^ (L - Nat.log 2 p) = 2 * 2 ^ (L - Nat.log 2 p - 1) := by
    have h1 : L - Nat.log 2 p = (L - Nat.log 2 p - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.pow_succ]
    ring
  have hsub1 : L - (Nat.log 2 p + 1) = L - Nat.log 2 p - 1 := by omega
  simp only [segSubtreeRange, hlog0, hlog1, hsub1]
  have hoff0 : 2 * p - 2 ^ (Nat.log 2 p + 1) = 2 * (p - 2 ^ Nat.log 2 p) := by
    rw [Nat.pow_succ]; omega
  have hoff1 : 2 * p + 1 - 2 ^ (Nat.log 2 p + 1) = 2 * (p - 2 ^ Nat.log 2 p) + 1 := by
    rw [Nat.pow_succ]; omega
  rw [hoff0, hoff1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> dsimp only <;> rw [hpow] <;> ring
  · ext <;> dsimp only <;> rw [hpow] <;> ring
  · rw [hpow]
    set a := p - 2 ^ Nat.log 2 p
    set s := 2 ^ (L - Nat.log 2 p - 1)
    have hsum : a * (2 * s) + (a + 1) * (2 * s) = 2 * (a * (2 * s) + s) := by ring
    rw [hsum, Nat.mul_div_cancel_left _ (by decide)]
  · rw [hpow]; ring

/-- At an internal node `1 ≤ p < 2^L`, `segSubtreeMax` is the max of its two children. -/
theorem segSubtreeMax_internal (L : ℕ) (val : ℕ → ℕ) {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < 2 ^ L) :
    segSubtreeMax L val p =
      max (segSubtreeMax L val (2 * p)) (segSubtreeMax L val (2 * p + 1)) := by
  obtain ⟨hc0, hc1, _, hspan⟩ := segSubtreeRange_children L p hp1 hp2
  apply le_antisymm
  · rw [segSubtreeMax_le_iff]
    intro pos hlo hhi
    by_cases hleft : pos < (segSubtreeRange L p).1 + 2 ^ (L - Nat.log 2 p - 1)
    · exact le_trans (le_segSubtreeMax L val (2 * p) pos (by rw [hc0]; exact hlo)
        (by rw [hc0]; exact hleft)) (le_max_left _ _)
    · exact le_trans (le_segSubtreeMax L val (2 * p + 1) pos (by rw [hc1]; omega)
        (by rw [hc1]; exact hhi)) (le_max_right _ _)
  · rw [max_le_iff]
    constructor
    · rw [segSubtreeMax_le_iff]
      intro pos h1 h2
      rw [hc0] at h1 h2
      have hdp : Nat.log 2 p < L := Nat.log_lt_of_lt_pow (by omega) hp2
      have hpow : 2 ^ (L - Nat.log 2 p - 1) ≤ 2 ^ (L - Nat.log 2 p) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact le_segSubtreeMax L val p pos h1 (by omega)
    · rw [segSubtreeMax_le_iff]
      intro pos h1 h2
      rw [hc1] at h1 h2
      exact le_segSubtreeMax L val p pos (by omega) h2

/-- **1-bit heap navigation exactness (`main.tex:498–502`):** following the direction bits from any
valid node `1 ≤ node < 2 * 2^L` lands at a leaf `pos ∈ segSubtreeRange L node` achieving
`val pos = segSubtreeMax L val node`. -/
theorem navigateHeap_spec (L : ℕ) (val : ℕ → ℕ) (bits : ℕ → Bool)
    (hvalid : IsValidHeapBits L val bits) {node : ℕ} (h1 : 1 ≤ node) (h2 : node < 2 * 2 ^ L) :
    let pos := navigateHeap L bits node
    (segSubtreeRange L node).1 ≤ pos ∧ pos < (segSubtreeRange L node).2 ∧
    val pos = segSubtreeMax L val node := by
  have hgo : ∀ (rem p : ℕ), 1 ≤ p → p < 2 * 2 ^ L → L - Nat.log 2 p = rem →
      let pos := navigateHeap.go L bits p rem
      (segSubtreeRange L p).1 ≤ pos ∧ pos < (segSubtreeRange L p).2 ∧
      val pos = segSubtreeMax L val p := by
    intro rem
    induction rem with
    | zero =>
      intro p hp1 hp2 hrem
      have hge : 2 ^ L ≤ p := by
        by_contra hlt
        have hlog : Nat.log 2 p < L := Nat.log_lt_of_lt_pow (by omega) (by omega)
        omega
      have hp_eq : p = 2 ^ L + (p - 2 ^ L) := by omega
      have hpos_lt : p - 2 ^ L < 2 ^ L := by omega
      simp only [navigateHeap.go]
      rw [hp_eq, segSubtreeRange_leaf L _ hpos_lt, segSubtreeMax_leaf L val hpos_lt,
        Nat.add_sub_cancel_left]
      exact ⟨le_rfl, Nat.lt_succ_self _, rfl⟩
    | succ rem ih =>
      intro p hp1 hp2 hrem
      have hp_lt : p < 2 ^ L := by
        by_contra hge
        have hlog : L ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by omega)
        omega
      have hdp : Nat.log 2 p < L := Nat.log_lt_of_lt_pow (by omega) hp_lt
      have hb := hvalid p hp1 hp_lt
      obtain ⟨hc0, hc1, _, hspan⟩ := segSubtreeRange_children L p hp1 hp_lt
      have hmax := segSubtreeMax_internal L val hp1 hp_lt
      simp only [navigateHeap.go]
      cases hbp : bits p
      · simp only [Bool.toNat_false, Nat.add_zero]
        simp only [hbp, Bool.false_eq_true, ↓reduceIte] at hb
        have hlog0 : Nat.log 2 (2 * p) = Nat.log 2 p + 1 := log_two_mul (by omega)
        obtain ⟨hlo, hhi, hval⟩ := ih (2 * p) (by omega) (by omega) (by omega)
        rw [hc0] at hlo hhi
        have hpow : 2 ^ (L - Nat.log 2 p - 1) ≤ 2 ^ (L - Nat.log 2 p) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact ⟨hlo, by omega, by rw [hval, hmax, max_eq_left hb]⟩
      · simp only [Bool.toNat_true]
        simp only [hbp, ↓reduceIte] at hb
        have hlog1 : Nat.log 2 (2 * p + 1) = Nat.log 2 p + 1 := log_two_mul_add_one (by omega)
        obtain ⟨hlo, hhi, hval⟩ := ih (2 * p + 1) (by omega) (by omega) (by omega)
        rw [hc1] at hlo hhi
        exact ⟨by omega, hhi, by rw [hval, hmax, max_eq_right hb]⟩
  exact hgo (L - Nat.log 2 node) node h1 h2 rfl

private theorem segSubtreeRange_mem_iff_div (L node pos : ℕ)
    (h1 : 1 ≤ node) (h2 : node < 2 * 2 ^ L) :
    ((segSubtreeRange L node).1 ≤ pos ∧ pos < (segSubtreeRange L node).2) ↔
      (2 ^ L + pos) / 2 ^ (L - Nat.log 2 node) = node := by
  have hd : Nat.log 2 node ≤ L := by
    apply Nat.lt_succ_iff.mp
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [Nat.pow_succ]; omega
  have hle : 2 ^ Nat.log 2 node ≤ node := Nat.pow_log_le_self 2 (by omega)
  have hspan_pos : 0 < 2 ^ (L - Nat.log 2 node) := Nat.two_pow_pos _
  have hpow_split : 2 ^ L = 2 ^ Nat.log 2 node * 2 ^ (L - Nat.log 2 node) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  simp only [segSubtreeRange]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hmul1 : node * 2 ^ (L - Nat.log 2 node) ≤ 2 ^ L + pos := by
      have : (node - 2 ^ Nat.log 2 node) * 2 ^ (L - Nat.log 2 node) +
          2 ^ Nat.log 2 node * 2 ^ (L - Nat.log 2 node) =
          node * 2 ^ (L - Nat.log 2 node) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle]
      rw [hpow_split]; omega
    have hmul2 : 2 ^ L + pos < (node + 1) * 2 ^ (L - Nat.log 2 node) := by
      have : (node - 2 ^ Nat.log 2 node + 1) * 2 ^ (L - Nat.log 2 node) +
          2 ^ Nat.log 2 node * 2 ^ (L - Nat.log 2 node) =
          (node + 1) * 2 ^ (L - Nat.log 2 node) := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [hpow_split]; omega
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))
      (Nat.le_div_iff_mul_le hspan_pos |>.mpr hmul1)
  · intro heq
    have hdm := Nat.div_add_mod (2 ^ L + pos) (2 ^ (L - Nat.log 2 node))
    have hlt := Nat.mod_lt (2 ^ L + pos) hspan_pos
    rw [heq, Nat.mul_comm] at hdm
    have hge_pow : 2 ^ L ≤ node * 2 ^ (L - Nat.log 2 node) := by
      rw [hpow_split]; exact Nat.mul_le_mul_right _ hle
    have hmul1 : (node - 2 ^ Nat.log 2 node) * 2 ^ (L - Nat.log 2 node) =
        node * 2 ^ (L - Nat.log 2 node) - 2 ^ L := by
      rw [Nat.sub_mul, ← hpow_split]
    have hmul2 : (node - 2 ^ Nat.log 2 node + 1) * 2 ^ (L - Nat.log 2 node) =
        node * 2 ^ (L - Nat.log 2 node) + 2 ^ (L - Nat.log 2 node) - 2 ^ L := by
      rw [Nat.add_mul, Nat.one_mul, Nat.sub_mul, ← hpow_split]
      omega
    rw [hmul1, hmul2]
    omega

/-- **Arbitrary leaf update exactness (`main.tex:508–527, 543–545`):** if `bits` is valid for
`val` and `val'` differs from `val` only at `pos < 2^L`, then `updateHeapBits L val' bits pos`
is valid for `val'`. -/
theorem updateHeapBits_valid (L : ℕ) (val val' : ℕ → ℕ) (bits : ℕ → Bool)
    (hvalid : IsValidHeapBits L val bits) (pos : ℕ)
    (hdiff : ∀ j, j ≠ pos → val' j = val j) :
    IsValidHeapBits L val' (updateHeapBits L val' bits pos) := by
  have hgo : ∀ (rem cur : ℕ) (b : ℕ → Bool),
      cur = (2 ^ L + pos) / 2 ^ (L - rem) → rem ≤ L →
      (∀ p, 1 ≤ p → p < 2 ^ L →
        (p ∈ (List.range (L - rem)).map (fun k => (2 ^ L + pos) / 2 ^ (k + 1)) ∨
          ¬((segSubtreeRange L p).1 ≤ pos ∧ pos < (segSubtreeRange L p).2)) →
        if b p then segSubtreeMax L val' (2 * p) ≤ segSubtreeMax L val' (2 * p + 1)
        else segSubtreeMax L val' (2 * p + 1) ≤ segSubtreeMax L val' (2 * p)) →
      IsValidHeapBits L val' (updateHeapBits.go L val' cur rem b) := by
    intro rem
    induction rem with
    | zero =>
      intro cur b _ _ hinv p hp1 hp2
      simp only [updateHeapBits.go]
      by_cases hin : (segSubtreeRange L p).1 ≤ pos ∧ pos < (segSubtreeRange L p).2
      · apply hinv p hp1 hp2 (Or.inl ?_)
        have hdiv := (segSubtreeRange_mem_iff_div L p pos hp1 (by omega)).mp hin
        have hdp : Nat.log 2 p < L := Nat.log_lt_of_lt_pow (by omega) hp2
        simp only [Nat.sub_zero, List.mem_map, List.mem_range]
        refine ⟨L - Nat.log 2 p - 1, by omega, ?_⟩
        rw [show L - Nat.log 2 p - 1 + 1 = L - Nat.log 2 p by omega, hdiv]
      · exact hinv p hp1 hp2 (Or.inr hin)
    | succ rem ih =>
      intro cur b hcur hrem hinv
      simp only [updateHeapBits.go]
      set par := cur / 2
      have hpar_eq : par = (2 ^ L + pos) / 2 ^ (L - rem) := by
        simp only [par, hcur, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        congr 2; omega
      apply ih par (Function.update b par (decide (segSubtreeMax L val' (2 * par) <
          segSubtreeMax L val' (2 * par + 1)))) hpar_eq (by omega)
      intro p hp1 hp2 hcase
      by_cases hpp : p = par
      · subst hpp
        simp only [Function.update_self]
        split_ifs with hlt
        · exact le_of_lt (of_decide_eq_true hlt)
        · exact Nat.le_of_not_lt (of_decide_eq_false (Bool.eq_false_iff.mpr hlt))
      · simp only [Function.update_of_ne hpp]
        apply hinv p hp1 hp2
        rcases hcase with hmem | hnot
        · left
          simp only [List.mem_map, List.mem_range] at hmem ⊢
          obtain ⟨k, hk, rfl⟩ := hmem
          by_cases htop : k = L - (rem + 1)
          · subst htop
            have heq : (2 ^ L + pos) / 2 ^ (L - (rem + 1) + 1) = par := by
              rw [hpar_eq]; congr 2; omega
            exact absurd heq hpp
          · exact ⟨k, by omega, rfl⟩
        · exact Or.inr hnot
  apply hgo L (2 ^ L + pos) bits (by simp) le_rfl
  intro p hp1 hp2 hcase
  rcases hcase with hmem | hnot
  · simp at hmem
  · have hsame : ∀ q, 1 ≤ q → q < 2 * 2 ^ L →
        ¬((segSubtreeRange L q).1 ≤ pos ∧ pos < (segSubtreeRange L q).2) →
        segSubtreeMax L val' q = segSubtreeMax L val q := by
      intro q _ _ hnq
      simp only [segSubtreeMax]
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      exact hdiff _ (by omega)
    obtain ⟨hc0, hc1, _, hspan⟩ := segSubtreeRange_children L p hp1 hp2
    have hdp : Nat.log 2 p < L := Nat.log_lt_of_lt_pow (by omega) hp2
    have hpow : 2 ^ (L - Nat.log 2 p - 1) ≤ 2 ^ (L - Nat.log 2 p) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hn0 : ¬((segSubtreeRange L (2 * p)).1 ≤ pos ∧ pos < (segSubtreeRange L (2 * p)).2) := by
      rw [hc0]; omega
    have hn1 : ¬((segSubtreeRange L (2 * p + 1)).1 ≤ pos ∧
        pos < (segSubtreeRange L (2 * p + 1)).2) := by
      rw [hc1]; omega
    rw [hsame (2 * p) (by omega) (by omega) hn0, hsame (2 * p + 1) (by omega) (by omega) hn1]
    exact hvalid p hp1 hp2

/-- **Segment-tree canonical range decomposition (`main.tex:537–539`):** for `sp ≤ ep ≤ 2^L`,
`segRangeNodes L sp ep` returns at most `2 * (L + 1)` valid heap nodes whose leaf intervals
partition `[sp, ep)`. -/
theorem segRangeNodes_spec (L : ℕ) {sp ep : ℕ} (hsp : sp ≤ ep) (hep : ep ≤ 2 ^ L) :
    (segRangeNodes L sp ep).length ≤ 2 * (L + 1) ∧
    (∀ node ∈ segRangeNodes L sp ep, 1 ≤ node ∧ node < 2 * 2 ^ L) ∧
    (∀ pos, (sp ≤ pos ∧ pos < ep) ↔
      ∃ node ∈ segRangeNodes L sp ep,
        (segSubtreeRange L node).1 ≤ pos ∧ pos < (segSubtreeRange L node).2) := by
  have hgo : ∀ (rem d l r : ℕ) (acc : List ℕ),
      rem = d + 1 → d ≤ L → 2 ^ d ≤ l → l ≤ r → r ≤ 2 ^ (d + 1) →
      (∀ node ∈ acc, 1 ≤ node ∧ node < 2 * 2 ^ L) →
      (∀ pos, (sp ≤ pos ∧ pos < ep) ↔
        ((l - 2 ^ d) * 2 ^ (L - d) ≤ pos ∧ pos < (r - 2 ^ d) * 2 ^ (L - d)) ∨
        ∃ node ∈ acc, (segSubtreeRange L node).1 ≤ pos ∧ pos < (segSubtreeRange L node).2) →
      (segRangeNodes.go l r rem acc).length ≤ acc.length + 2 * rem ∧
      (∀ node ∈ segRangeNodes.go l r rem acc, 1 ≤ node ∧ node < 2 * 2 ^ L) ∧
      (∀ pos, (sp ≤ pos ∧ pos < ep) ↔
        ∃ node ∈ segRangeNodes.go l r rem acc,
          (segSubtreeRange L node).1 ≤ pos ∧ pos < (segSubtreeRange L node).2) := by
    intro rem
    induction rem with
    | zero => intro d _ _ _ _ hrem; omega
    | succ rem ih =>
      intro d l r acc hrem hd hl1 hlr hr2 hacc_valid hacc_cov
      simp only [segRangeNodes.go]
      by_cases hlt : l < r
      · rw [ite_eq_left hlt]
        have hnode_range : ∀ x, 2 ^ d ≤ x → x < 2 ^ (d + 1) →
            segSubtreeRange L x = ((x - 2 ^ d) * 2 ^ (L - d), (x - 2 ^ d + 1) * 2 ^ (L - d)) ∧
            1 ≤ x ∧ x < 2 * 2 ^ L := by
          intro x hx1 hx2
          have hpow_d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
          have hlogx : Nat.log 2 x = d := by
            apply le_antisymm
            · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hx2)
            · exact Nat.le_log_of_pow_le (by decide) hx1
          have hx_hi : x < 2 * 2 ^ L := by
            have : 2 ^ (d + 1) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.pow_succ] at this; omega
          exact ⟨by simp [segSubtreeRange, hlogx], by omega, hx_hi⟩
        set l1 := if l % 2 = 1 then l + 1 else l
        set acc1 := if l % 2 = 1 then l :: acc else acc
        set r1 := if r % 2 = 1 then r - 1 else r
        set acc2 := if r % 2 = 1 then (r - 1) :: acc1 else acc1
        have hl1_even : l1 % 2 = 0 := by simp only [l1]; split_ifs <;> omega
        have hr1_even : r1 % 2 = 0 := by simp only [r1]; split_ifs <;> omega
        have hl1_le_r1 : l1 ≤ r1 := by simp only [l1, r1]; split_ifs <;> omega
        have hacc1_valid : ∀ node ∈ acc1, 1 ≤ node ∧ node < 2 * 2 ^ L := by
          simp only [acc1]; split_ifs
          · intro node hn; rcases List.mem_cons.mp hn with rfl | hn
            · exact (hnode_range node hl1 (by omega)).2
            · exact hacc_valid node hn
          · exact hacc_valid
        have hacc2_valid : ∀ node ∈ acc2, 1 ≤ node ∧ node < 2 * 2 ^ L := by
          simp only [acc2]; split_ifs
          · intro node hn; rcases List.mem_cons.mp hn with rfl | hn
            · exact (hnode_range (r - 1) (by omega) (by omega)).2
            · exact hacc1_valid node hn
          · exact hacc1_valid
        have hacc2_len : acc2.length ≤ acc.length + 2 := by
          simp only [acc2, acc1]; split_ifs <;> simp
        have hcov2 : ∀ pos, (sp ≤ pos ∧ pos < ep) ↔
            ((l1 - 2 ^ d) * 2 ^ (L - d) ≤ pos ∧ pos < (r1 - 2 ^ d) * 2 ^ (L - d)) ∨
            ∃ node ∈ acc2, (segSubtreeRange L node).1 ≤ pos ∧ pos < (segSubtreeRange L node).2 := by
          intro pos
          rw [hacc_cov pos]
          have hstep1 :
              ((l - 2 ^ d) * 2 ^ (L - d) ≤ pos ∧ pos < (r - 2 ^ d) * 2 ^ (L - d)) ∨
                (∃ node ∈ acc, (segSubtreeRange L node).1 ≤ pos ∧
                  pos < (segSubtreeRange L node).2) ↔
              ((l1 - 2 ^ d) * 2 ^ (L - d) ≤ pos ∧ pos < (r - 2 ^ d) * 2 ^ (L - d)) ∨
                (∃ node ∈ acc1, (segSubtreeRange L node).1 ≤ pos ∧
                  pos < (segSubtreeRange L node).2) := by
            simp only [l1, acc1]; split_ifs with hl_odd
            · have hrl := (hnode_range l hl1 (by omega)).1
              have hsub : l + 1 - 2 ^ d = l - 2 ^ d + 1 := by omega
              have hmul_le : (l - 2 ^ d + 1) * 2 ^ (L - d) ≤ (r - 2 ^ d) * 2 ^ (L - d) :=
                Nat.mul_le_mul_right _ (by omega)
              have hmul_lo : (l - 2 ^ d) * 2 ^ (L - d) ≤ (l - 2 ^ d + 1) * 2 ^ (L - d) :=
                Nat.mul_le_mul_right _ (by omega)
              simp only [List.mem_cons, exists_eq_or_imp, hrl, hsub]
              have harith : ((l - 2 ^ d) * 2 ^ (L - d) ≤ pos ∧ pos < (r - 2 ^ d) * 2 ^ (L - d)) ↔
                  ((l - 2 ^ d + 1) * 2 ^ (L - d) ≤ pos ∧ pos < (r - 2 ^ d) * 2 ^ (L - d)) ∨
                  ((l - 2 ^ d) * 2 ^ (L - d) ≤ pos ∧ pos < (l - 2 ^ d + 1) * 2 ^ (L - d)) := by
                omega
              rw [harith, or_assoc]
            · rfl
          rw [hstep1]
          simp only [r1, acc2]; split_ifs with hr_odd
          · have hrr := (hnode_range (r - 1) (by omega) (by omega)).1
            have hsub : r - 1 - 2 ^ d + 1 = r - 2 ^ d := by omega
            have hl1_le_rm1 : l1 ≤ r - 1 := by
              simp only [r1, hr_odd, ↓reduceIte] at hl1_le_r1; exact hl1_le_r1
            have hmul_le : (l1 - 2 ^ d) * 2 ^ (L - d) ≤ (r - 1 - 2 ^ d) * 2 ^ (L - d) :=
              Nat.mul_le_mul_right _ (by omega)
            have hmul_hi : (r - 1 - 2 ^ d) * 2 ^ (L - d) ≤ (r - 2 ^ d) * 2 ^ (L - d) :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [List.mem_cons, exists_eq_or_imp, hrr, hsub]
            have harith : ((l1 - 2 ^ d) * 2 ^ (L - d) ≤ pos ∧ pos < (r - 2 ^ d) * 2 ^ (L - d)) ↔
                ((l1 - 2 ^ d) * 2 ^ (L - d) ≤ pos ∧ pos < (r - 1 - 2 ^ d) * 2 ^ (L - d)) ∨
                ((r - 1 - 2 ^ d) * 2 ^ (L - d) ≤ pos ∧ pos < (r - 2 ^ d) * 2 ^ (L - d)) := by
              omega
            rw [harith, or_assoc]
          · rfl
        cases hd_eq : d with
        | zero =>
          have hl1_eq : l1 = 2 := by simp only [l1]; rw [hd_eq] at hl1 hr2; split_ifs <;> omega
          have hr1_eq : r1 = 2 := by simp only [r1]; rw [hd_eq] at hl1 hr2; split_ifs <;> omega
          have hrem0 : rem = 0 := by omega
          subst hrem0
          simp only [segRangeNodes.go]
          refine ⟨by omega, hacc2_valid, fun pos => ?_⟩
          rw [hcov2 pos, hl1_eq, hr1_eq]
          have hfalse : ¬((2 - 2 ^ d) * 2 ^ (L - d) ≤ pos ∧ pos < (2 - 2 ^ d) * 2 ^ (L - d)) := by
            omega
          simp [hfalse]
        | succ d' =>
          have hpow_d : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [Nat.pow_succ]; ring
          have hpow_L : 2 ^ (L - d') = 2 * 2 ^ (L - (d' + 1)) := by
            have : L - d' = (L - (d' + 1)) + 1 := by omega
            conv_lhs => rw [this, Nat.pow_succ]
            ring
          have hl1_ge : 2 ^ d' ≤ l1 / 2 := by
            have : 2 ^ (d' + 1) ≤ l1 := by simp only [l1]; rw [hd_eq] at hl1; split_ifs <;> omega
            omega
          have hr1_le : r1 / 2 ≤ 2 ^ (d' + 1) := by
            have h1 : r1 ≤ r := by simp only [r1]; split_ifs <;> omega
            have h2 : r ≤ 2 ^ (d' + 2) := by simpa [hd_eq] using hr2
            have h3 : 2 ^ (d' + 2) = 2 * 2 ^ (d' + 1) := by rw [Nat.pow_succ]; ring
            omega
          have hmul_l : (l1 / 2 - 2 ^ d') * 2 ^ (L - d') =
              (l1 - 2 ^ (d' + 1)) * 2 ^ (L - (d' + 1)) := by
            have h1 : (l1 / 2 - 2 ^ d') * 2 ^ (L - d') =
                2 * (l1 / 2 - 2 ^ d') * 2 ^ (L - (d' + 1)) := by rw [hpow_L]; ring
            rw [h1, Nat.mul_sub, ← hpow_d, show 2 * (l1 / 2) = l1 by omega]
          have hmul_r : (r1 / 2 - 2 ^ d') * 2 ^ (L - d') =
              (r1 - 2 ^ (d' + 1)) * 2 ^ (L - (d' + 1)) := by
            have h1 : (r1 / 2 - 2 ^ d') * 2 ^ (L - d') =
                2 * (r1 / 2 - 2 ^ d') * 2 ^ (L - (d' + 1)) := by rw [hpow_L]; ring
            rw [h1, Nat.mul_sub, ← hpow_d, show 2 * (r1 / 2) = r1 by omega]
          obtain ⟨hlen, hval, hcov⟩ := ih d' (l1 / 2) (r1 / 2) acc2 (by omega) (by omega)
            hl1_ge (Nat.div_le_div_right hl1_le_r1) hr1_le hacc2_valid (fun pos => by
              rw [hcov2 pos, hd_eq, hmul_l, hmul_r])
          exact ⟨by omega, hval, hcov⟩
      · rw [ite_eq_right hlt]
        have heq : l = r := by omega
        refine ⟨by omega, hacc_valid, fun pos => ?_⟩
        rw [hacc_cov pos, heq]
        simp
  have hinit := hgo (L + 1) L (2 ^ L + sp) (2 ^ L + ep) [] rfl le_rfl (by omega) (by omega)
    (by rw [Nat.pow_succ]; omega) (fun _ h => by cases h) (fun pos => by simp)
  simpa [segRangeNodes] using hinit

/-! ## 5-Sided Dynamic Orthogonal Range Witness Query (§5, `main.tex:530–549`) -/

/-- Pure 5-sided dynamic orthogonal range witness query on a Wavelet Matrix `S` with dynamic
3rd-coordinate array `D` (shifted by `+1` on valid leaves `< n`, `0` on dummy leaves `≥ n`),
using the 1-bit heap arrays `H l` at levels `l ∈ [0, L]`: decides whether there exists
`j ∈ [x1, x2)` with `S[j] ∈ [y1, y2)` and `D[j] ≥ ℓ`, and returns `some S[j]` if so. -/
@[expose] def query5Sided (L : ℕ) (S : List ℕ) (Dbot : ℕ → ℕ) (H : ℕ → ℕ → Bool)
    (x1 x2 y1 y2 ℓ : ℕ) : Option ℕ :=
  let ranges := wmRangeDecomp L S x1 x2 y1 y2
  ranges.findSome? fun r =>
    (segRangeNodes L r.sp r.ep).findSome? fun node =>
      let pos := navigateHeap L (H r.level) node
      if pos < S.length then
        let (botPos, lowBits) := wmTrackDown L S r.level pos
        if ℓ ≤ Dbot botPos then
          some (r.yPrefix * 2 ^ (L - r.level) + lowBits)
        else none
      else none

/-- **5-sided dynamic orthogonal range query correctness (`main.tex:530–549`):**
assuming `H l` satisfies
`IsValidHeapBits L (fun pos => if pos < S.length then Dbot (track l pos) + 1 else 0)`
at every level `l ≤ L`, and `Dbot botPos = D col` where `(col, _) = (wmLevel L S L)[botPos]`:
1. `query5Sided` returns `some s` iff there exists `j ∈ [x1, x2)` with `S[j] ∈ [y1, y2)` and
   `ℓ ≤ D j`;
2. whenever `query5Sided` returns `some s`, there exists `j ∈ [x1, x2)` with `S[j] = s`,
   `y1 ≤ s < y2`, and `ℓ ≤ D j`. -/
theorem query5Sided_spec (L : ℕ) (hL : 0 < L) (S : List ℕ) (hS : ∀ y ∈ S, y < 2 ^ L)
    (hn : S.length ≤ 2 ^ L) (D Dbot : ℕ → ℕ) (H : ℕ → ℕ → Bool)
    (hDbot : ∀ (bpos : ℕ) (hb : bpos < S.length),
      Dbot bpos = D ((wmLevel L S L)[bpos]'(by rw [length_wmLevel]; exact hb)).1)
    (hH : ∀ l ≤ L, IsValidHeapBits L (fun pos =>
      if pos < S.length then Dbot (wmTrackDown L S l pos).1 + 1 else 0) (H l))
    {x1 x2 y1 y2 ℓ : ℕ} (hx1 : x1 ≤ x2) (hx2 : x2 ≤ S.length) (hy2 : y2 ≤ 2 ^ L) :
    (∀ s, query5Sided L S Dbot H x1 x2 y1 y2 ℓ = some s →
      ∃ (j : ℕ) (hj : j < S.length), x1 ≤ j ∧ j < x2 ∧ S[j] = s ∧ y1 ≤ s ∧ s < y2 ∧ ℓ ≤ D j) ∧
    ((∃ (j : ℕ) (hj : j < S.length), x1 ≤ j ∧ j < x2 ∧ y1 ≤ S[j] ∧ S[j] < y2 ∧ ℓ ≤ D j) →
      ∃ s, query5Sided L S Dbot H x1 x2 y1 y2 ℓ = some s) := by
  obtain ⟨hval, _, hcov⟩ := wmRangeDecomp_spec L hL S hS hx1 hx2 hy2
  constructor
  · intro s hs
    unfold query5Sided at hs
    rw [List.findSome?_eq_some_iff] at hs
    obtain ⟨l₁, r, l₂, hr_eq, hnode_some, _⟩ := hs
    have hr_mem : r ∈ wmRangeDecomp L S x1 x2 y1 y2 := by rw [hr_eq]; simp
    have hrv := hval r hr_mem
    obtain ⟨_, hnodes_valid, hnodes_cov⟩ :=
      segRangeNodes_spec L hrv.sp_le_ep (hrv.ep_le.trans hn)
    rw [List.findSome?_eq_some_iff] at hnode_some
    obtain ⟨m₁, node, m₂, hnode_eq, hres, _⟩ := hnode_some
    have hnode_mem : node ∈ segRangeNodes L r.sp r.ep := by rw [hnode_eq]; simp
    obtain ⟨hn1, hn2⟩ := hnodes_valid node hnode_mem
    set pos := navigateHeap L (H r.level) node
    obtain ⟨hpos_lo, hpos_hi, _⟩ :=
      navigateHeap_spec L _ (H r.level) (hH r.level hrv.level_le) hn1 hn2
    obtain ⟨hr_sp, hr_ep⟩ := (hnodes_cov pos).mpr ⟨node, hnode_mem, hpos_lo, hpos_hi⟩
    have hpos_lt : pos < S.length := lt_of_lt_of_le hr_ep hrv.ep_le
    simp only [hpos_lt, ↓reduceIte] at hres
    split_ifs at hres with hD_ge
    simp only [Option.some.injEq] at hres
    have hpos_lvl : pos < (wmLevel L S r.level).length := by
      rw [length_wmLevel]; exact hpos_lt
    set p := (wmLevel L S r.level)[pos]'hpos_lvl
    have hp_mem : p ∈ ((wmLevel L S r.level).drop r.sp).take (r.ep - r.sp) :=
      (wm_mem_slice_iff _ hrv.sp_le_ep (by rw [length_wmLevel]; exact hrv.ep_le) p).mpr
        ⟨pos, hr_sp, hr_ep, List.getElem?_eq_getElem hpos_lvl⟩
    rw [hrv.slice_eq, List.mem_filter] at hp_mem
    have hp0_mem := (wm_mem_slice_iff _ hx1 (by rw [length_wmLevel]; exact hx2) p).mp hp_mem.1
    obtain ⟨j, hj1, hj2, hj_get⟩ := hp0_mem
    have hj_lt : j < S.length := lt_of_lt_of_le hj2 hx2
    have hj_lvl : j < (wmLevel L S 0).length := by rw [length_wmLevel]; exact hj_lt
    rw [List.getElem?_eq_getElem hj_lvl, Option.some.injEq] at hj_get
    have hp_eq : p = (j, S[j]) := by
      rw [← hj_get]; exact wmLevel_zero_getElem L S hj_lt
    have hpref : S[j] / 2 ^ (L - r.level) = r.yPrefix := by
      have hdec := of_decide_eq_true hp_mem.2
      rw [hp_eq] at hdec; exact hdec
    obtain ⟨hbot_lt, hbot_get, hlow⟩ := wmTrackDown_spec L S hrv.level_le hpos_lt
    have hs_eq : S[j] = s := by
      rw [← hres, ← hpref, hlow]
      have h2 : p.2 = S[j] := congrArg Prod.snd hp_eq
      rw [h2, Nat.mul_comm, Nat.div_add_mod]
    have hD_eq : Dbot (wmTrackDown L S r.level pos).1 = D j := by
      rw [hDbot _ hbot_lt, hbot_get]
      exact congrArg (fun q => D q.1) hp_eq
    have hget_opt : (wmLevel L S r.level)[pos]? = some (j, S[j]) := by
      rw [List.getElem?_eq_getElem hpos_lvl]; exact congrArg some hp_eq
    obtain ⟨_, _, hy1, hy2'⟩ :=
      (hcov j hj_lt).mpr ⟨r, hr_mem, pos, hr_sp, hr_ep, hget_opt, hpref⟩
    exact ⟨j, hj_lt, hj1, hj2, hs_eq, hs_eq ▸ hy1, hs_eq ▸ hy2', hD_eq ▸ hD_ge⟩
  · rintro ⟨j, hj_lt, hj1, hj2, hy1, hy2', hD_ge⟩
    obtain ⟨r, hr_mem, pos₀, hr_sp, hr_ep, hget₀, _⟩ :=
      (hcov j hj_lt).mp ⟨hj1, hj2, hy1, hy2'⟩
    have hrv := hval r hr_mem
    obtain ⟨_, hnodes_valid, hnodes_cov⟩ :=
      segRangeNodes_spec L hrv.sp_le_ep (hrv.ep_le.trans hn)
    obtain ⟨node, hnode_mem, hn_lo, hn_hi⟩ := (hnodes_cov pos₀).mp ⟨hr_sp, hr_ep⟩
    obtain ⟨hn1, hn2⟩ := hnodes_valid node hnode_mem
    set val := fun pos => if pos < S.length then Dbot (wmTrackDown L S r.level pos).1 + 1 else 0
    set pos := navigateHeap L (H r.level) node
    obtain ⟨_, _, hnav_max⟩ := navigateHeap_spec L val (H r.level) (hH r.level hrv.level_le) hn1 hn2
    have hpos₀_lt : pos₀ < S.length := lt_of_lt_of_le hr_ep hrv.ep_le
    have hpos₀_lvl : pos₀ < (wmLevel L S r.level).length := by
      rw [length_wmLevel]; exact hpos₀_lt
    rw [List.getElem?_eq_getElem hpos₀_lvl, Option.some.injEq] at hget₀
    obtain ⟨hbot₀_lt, hbot₀_get, _⟩ := wmTrackDown_spec L S hrv.level_le hpos₀_lt
    have hval₀ : val pos₀ = D j + 1 := by
      simp only [val, hpos₀_lt, ↓reduceIte, hDbot _ hbot₀_lt, hbot₀_get, hget₀]
    have hle : D j + 1 ≤ val pos := by
      rw [← hval₀, hnav_max]
      exact le_segSubtreeMax L val node pos₀ hn_lo hn_hi
    have hpos_lt : pos < S.length := by
      by_contra hge
      have h0 : val pos = 0 := by simp [val, hge]
      omega
    have hD_pos : ℓ ≤ Dbot (wmTrackDown L S r.level pos).1 := by
      have hv : val pos = Dbot (wmTrackDown L S r.level pos).1 + 1 := by simp [val, hpos_lt]
      omega
    have hinner_isSome : ((segRangeNodes L r.sp r.ep).findSome? fun nd =>
        let p := navigateHeap L (H r.level) nd
        if p < S.length then
          let (botPos, lowBits) := wmTrackDown L S r.level p
          if ℓ ≤ Dbot botPos then some (r.yPrefix * 2 ^ (L - r.level) + lowBits) else none
        else none).isSome := by
      rw [List.findSome?_isSome_iff]
      refine ⟨node, hnode_mem, ?_⟩
      simp [pos, hpos_lt, hD_pos]
    have houter_isSome : (query5Sided L S Dbot H x1 x2 y1 y2 ℓ).isSome := by
      unfold query5Sided
      rw [List.findSome?_isSome_iff]
      exact ⟨r, hr_mem, hinner_isSome⟩
    exact Option.isSome_iff_exists.mp houter_isSome

end Papers.arxiv_2403_09893
