module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scala, "Techniques for
   Authenticating Quantile Digests", arXiv:2401.10118, https://arxiv.org/abs/2401.10118.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.MasterTheorem
public import Papers.arxiv_2401_10118.Defs

import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compression Algorithms for Quantile Digests (`arXiv:2401.10118`, Section 2)

This module formalizes Section 2 (`sec:compressionIssues`) of Alessandro Scala, *Techniques for
Authenticating Quantile Digests* (`arXiv:2401.10118`), including:

- Single-pass bottom-up compression (`singlePassCompress`, `fromFrequencies`) and
  **Theorem 1** (`the:constructionInvariant`), together with **Example 1** showing that
  single-pass compression of `Q₁ + Q₂` can produce a structure that is not a valid q-digest
  for any compression parameter `k`.
- **Algorithm 1** (`alg:recursiveCompress`, `recursiveCompress`), **Theorem 2**
  (`the:recCompressionCorrectness`), and its `O(σ²)` worst-case complexity bound via the
  Master Theorem (`CslibFrontier.Foundations.Data.Nat.MasterTheorem`).
- **Algorithm 2** (`alg:iterativeCompress`, `iterativeCompress`), **Theorem 3**
  (`the:iterCompressCorrectness`), termination via a depth potential, the `|Q| log σ + 1`
  iteration bound, and the `≤ 2` iteration bound on leaf frequency inputs.

## Main definitions

- `Papers.arxiv_2401_10118.QTree.singlePassCompress`, `QTree.fromFrequencies`
- `Papers.arxiv_2401_10118.QTree.recursiveCompressAt`, `QTree.recursiveCompress`,
  `QTree.qMergeRec` (`alg:recursiveCompress`, `def:qmerge`)
- `Papers.arxiv_2401_10118.QTree.recursiveCompressCalls`, `recCompressWorstCase`
- `Papers.arxiv_2401_10118.QTree.depthPotential`, `QTree.iterativeCompressAux`,
  `QTree.iterativeCompress`, `QTree.iterativeCompressSteps`, `QTree.qMergeIter`
  (`alg:iterativeCompress`, `def:qmerge`)

## Main results

- `Papers.arxiv_2401_10118.QTree.fromFrequencies_constructionInvariant`
  (`the:constructionInvariant`) and `QTree.fromFrequencies_isQDigest`
- `Papers.arxiv_2401_10118.example1_not_isQDigest_forall_k` (Example 1, L303–365)
- `Papers.arxiv_2401_10118.QTree.recursiveCompress_satisfiesProp2`
  (`the:recCompressionCorrectness`) and `QTree.qMergeRec_isQDigest`
- `Papers.arxiv_2401_10118.QTree.recCompress_master_theorem` and
  `QTree.recursiveCompressCalls_le_sq`
- `Papers.arxiv_2401_10118.QTree.iterativeCompress_satisfiesProp2`
  (`the:iterCompressCorrectness`), `QTree.qMergeIter_isQDigest`,
  `QTree.iterativeCompressSteps_le`, and `QTree.iterativeCompressSteps_of_isLeafOnly`
-/

public section

namespace Papers.arxiv_2401_10118

namespace QTree

variable {σ : ℕ}

/-! ### Original single-pass bottom-up compression and Theorem 1 -/

/-- Auxiliary single-pass bottom-up compression visiting internal nodes `m, m - 1, ..., 1`
and returning `(q', merged)` where `merged = true` iff at least one bucket merge occurred. -/
@[expose] def singlePassCompressAux (lim : ℕ) : ℕ → QTree σ → QTree σ × Bool
  | 0, q => (q, false)
  | m + 1, q =>
    let b := m + 1
    if b < σ ∧ (0 < q.count (leftChild b) ∨ 0 < q.count (rightChild b)) ∧ q.delta b ≤ lim then
      let res := singlePassCompressAux lim m (q.mergeAt b)
      (res.1, true)
    else
      singlePassCompressAux lim m q

/-- One bottom-up pass of the original Shrivastava et al. `Compress` algorithm on `q` with
threshold `lim = ⌊n / k⌋`, returning `(q', merged)`. -/
@[expose] def singlePassCompress (lim : ℕ) (q : QTree σ) : QTree σ × Bool :=
  singlePassCompressAux lim (σ - 1) q

/-- Construct a q-digest from a leaf frequency assignment using a single bottom-up pass of
`Compress` (`sec:compressionIssues`, L279–291). -/
@[expose] def fromFrequencies (k : ℕ) (q : QTree σ) : QTree σ :=
  (singlePassCompress (q.totalCount / k) q).1

/-- `singlePassCompressAux` preserves the total count `n`. -/
theorem totalCount_singlePassCompressAux (lim : ℕ) :
    ∀ m (q : QTree σ), (singlePassCompressAux lim m q).1.totalCount = q.totalCount
  | 0, _ => rfl
  | m + 1, q => by
    simp only [singlePassCompressAux]
    split_ifs
    · rw [totalCount_singlePassCompressAux lim m (q.mergeAt (m + 1)), totalCount_mergeAt]
    · exact totalCount_singlePassCompressAux lim m q

/-- `singlePassCompress` preserves the total count `n`. -/
theorem totalCount_singlePassCompress (lim : ℕ) (q : QTree σ) :
    (singlePassCompress lim q).1.totalCount = q.totalCount :=
  totalCount_singlePassCompressAux lim (σ - 1) q

/-- `fromFrequencies` preserves the total count `n`. -/
theorem totalCount_fromFrequencies (k : ℕ) (q : QTree σ) :
    (fromFrequencies k q).totalCount = q.totalCount :=
  totalCount_singlePassCompress _ q

/-- `singlePassCompressAux` preserves an upper bound `lim` on all internal node counts. -/
theorem count_le_singlePassCompressAux (lim : ℕ) :
    ∀ m (q : QTree σ), (∀ i, IsInternal σ i → q.count i ≤ lim) →
      ∀ i, IsInternal σ i → (singlePassCompressAux lim m q).1.count i ≤ lim
  | 0, _, h, i, hi => h i hi
  | m + 1, q, h, i, hi => by
    simp only [singlePassCompressAux]
    split_ifs with hcond
    · exact count_le_singlePassCompressAux lim m (q.mergeAt (m + 1))
        (count_le_of_mergeAt h hcond.2.2) i hi
    · exact count_le_singlePassCompressAux lim m q h i hi

/-- `singlePassCompress` preserves Property 1. -/
theorem satisfiesProp1_singlePassCompress {q : QTree σ} {k : ℕ} (h1 : q.SatisfiesProp1 k) :
    (singlePassCompress (q.totalCount / k) q).1.SatisfiesProp1 k := by
  rw [satisfiesProp1_iff_forall_internal] at h1 ⊢
  rw [totalCount_singlePassCompress]
  exact count_le_singlePassCompressAux _ (σ - 1) q h1

/-- If `singlePassCompressAux` reports `merged = false`, then the tree is unchanged and every
internal node `1 ≤ b ≤ m` with a non-empty child satisfies `lim < q.delta b`. -/
theorem singlePassCompressAux_of_false (lim : ℕ) :
    ∀ m (q : QTree σ), (singlePassCompressAux lim m q).2 = false →
      (singlePassCompressAux lim m q).1 = q ∧
      ∀ b, 1 ≤ b → b ≤ m → b < σ →
        (0 < q.count (leftChild b) ∨ 0 < q.count (rightChild b)) → lim < q.delta b
  | 0, q, _ => ⟨rfl, fun _ h1 h2 _ _ ↦ by omega⟩
  | m + 1, q, hfalse => by
    simp only [singlePassCompressAux] at hfalse ⊢
    by_cases hcond : m + 1 < σ ∧
        (0 < q.count (leftChild (m + 1)) ∨ 0 < q.count (rightChild (m + 1))) ∧
        q.delta (m + 1) ≤ lim
    · simp only [hcond, and_self, ↓reduceIte] at hfalse
      exact Bool.noConfusion hfalse
    · simp only [hcond, ↓reduceIte] at hfalse ⊢
      obtain ⟨heq, hall⟩ := singlePassCompressAux_of_false lim m q hfalse
      refine ⟨heq, fun b hb1 hbm hbs hch ↦ ?_⟩
      by_cases htop : b = m + 1
      · subst htop
        by_contra hle
        exact hcond ⟨hbs, hch, Nat.le_of_not_lt hle⟩
      · exact hall b hb1 (by omega) hbs hch

/-- If `singlePassCompress` performs no merges, then `q` is unchanged and satisfies Property 2
at threshold `lim`. -/
theorem singlePassCompress_of_false {lim : ℕ} {q : QTree σ}
    (hfalse : (singlePassCompress lim q).2 = false) :
    (singlePassCompress lim q).1 = q ∧
      ∀ b, IsInternal σ b →
        (0 < q.count (leftChild b) ∨ 0 < q.count (rightChild b)) → lim < q.delta b := by
  obtain ⟨heq, hall⟩ := singlePassCompressAux_of_false lim (σ - 1) q hfalse
  refine ⟨heq, fun b hb hch ↦ hall b hb.1 (by have := hb.2; omega) hb.2 hch⟩

/-- Loop invariant for `singlePassCompressAux` starting from a leaf-only tree. -/
private theorem singlePassCompressAux_leaf_inv (lim : ℕ) :
    ∀ m (q : QTree σ), m < σ →
      (∀ i, 1 ≤ i → i ≤ m → q.count i = 0) →
      (∀ u, m < u → u < σ →
        (0 < q.count u → q.count (leftChild u) = 0 ∧ q.count (rightChild u) = 0) ∧
        ((0 < q.count (leftChild u) ∨ 0 < q.count (rightChild u)) → lim < q.delta u) ∧
        q.count u ≤ lim) →
      let q' := (singlePassCompressAux lim m q).1
      ∀ u, IsInternal σ u →
        (0 < q'.count u → q'.count (leftChild u) = 0 ∧ q'.count (rightChild u) = 0) ∧
        ((0 < q'.count (leftChild u) ∨ 0 < q'.count (rightChild u)) → lim < q'.delta u) ∧
        q'.count u ≤ lim
  | 0, q, _, _, hinv => fun u hu ↦ hinv u hu.1 hu.2
  | m + 1, q, hm, hzero, hinv => by
    simp only [singlePassCompressAux]
    split_ifs with hcond
    · refine singlePassCompressAux_leaf_inv lim m (q.mergeAt (m + 1)) (by omega) ?_ ?_
      · intro i hi1 him
        rw [count_mergeAt_other q (by omega) (by simp only [leftChild_eq]; omega)
          (by simp only [rightChild_eq]; omega)]
        exact hzero i hi1 (by omega)
      · intro u hu hus
        have hb : IsInternal σ (m + 1) := ⟨by omega, hm⟩
        by_cases huEq : u = m + 1
        · subst huEq
          refine ⟨fun _ ↦ ⟨count_mergeAt_leftChild q hb, count_mergeAt_rightChild q hb⟩, ?_, ?_⟩
          · rw [count_mergeAt_leftChild q hb, count_mergeAt_rightChild q hb]
            intro h; omega
          · rw [count_mergeAt_self q hb]
            exact hcond.2.2
        · have huGt : m + 1 < u := by omega
          obtain ⟨hI1, hI2, hI3⟩ := hinv u huGt hus
          have hL_ne_b : leftChild u ≠ m + 1 := by simp only [leftChild_eq]; omega
          have hL_ne_Lb : leftChild u ≠ leftChild (m + 1) := by simp only [leftChild_eq]; omega
          have hL_ne_Rb : leftChild u ≠ rightChild (m + 1) := by
            simp only [leftChild_eq, rightChild_eq]; omega
          have hR_ne_b : rightChild u ≠ m + 1 := by simp only [rightChild_eq]; omega
          have hR_ne_Lb : rightChild u ≠ leftChild (m + 1) := by
            simp only [leftChild_eq, rightChild_eq]; omega
          have hR_ne_Rb : rightChild u ≠ rightChild (m + 1) := by
            simp only [rightChild_eq]; omega
          have hcL : (q.mergeAt (m + 1)).count (leftChild u) = q.count (leftChild u) :=
            count_mergeAt_other q hL_ne_b hL_ne_Lb hL_ne_Rb
          have hcR : (q.mergeAt (m + 1)).count (rightChild u) = q.count (rightChild u) :=
            count_mergeAt_other q hR_ne_b hR_ne_Lb hR_ne_Rb
          have hcU_le : (q.mergeAt (m + 1)).count u ≤ q.count u := by
            by_cases huL : u = leftChild (m + 1)
            · subst huL; rw [count_mergeAt_leftChild q hb]; exact Nat.zero_le _
            · by_cases huR : u = rightChild (m + 1)
              · subst huR; rw [count_mergeAt_rightChild q hb]; exact Nat.zero_le _
              · rw [count_mergeAt_other q huEq huL huR]
          refine ⟨?_, ?_, le_trans hcU_le hI3⟩
          · intro hpos
            rw [hcL, hcR]
            exact hI1 (lt_of_lt_of_le hpos hcU_le)
          · intro hch
            rw [hcL, hcR] at hch
            have hqU0 : q.count u = 0 := by
              by_contra hne
              have ⟨h0L, h0R⟩ := hI1 (Nat.pos_of_ne_zero hne)
              omega
            have hmU0 : (q.mergeAt (m + 1)).count u = 0 := Nat.eq_zero_of_le_zero (hqU0 ▸ hcU_le)
            have hδeq : (q.mergeAt (m + 1)).delta u = q.delta u := by
              simp only [delta_eq_add, hcL, hcR, hmU0, hqU0]
            rw [hδeq]
            exact hI2 hch
    · refine singlePassCompressAux_leaf_inv lim m q (by omega) ?_ ?_
      · intro i hi1 him
        exact hzero i hi1 (by omega)
      · intro u hu hus
        by_cases huEq : u = m + 1
        · subst huEq
          have hq0 : q.count (m + 1) = 0 := hzero (m + 1) (by omega) (le_refl _)
          refine ⟨fun h ↦ by omega, ?_, by omega⟩
          intro hch
          by_contra hle
          exact hcond ⟨hm, hch, Nat.le_of_not_lt hle⟩
        · exact hinv u (by omega) hus

/-- **Theorem 1** (`the:constructionInvariant`, L281–291):
if `Q` is constructed by single-pass bottom-up compression of a leaf frequency distribution,
then `Q` satisfies the construction invariant (`∀ b ∈ Q, b.left ∉ Q ∧ b.right ∉ Q`). -/
theorem fromFrequencies_constructionInvariant {q : QTree σ} (hq : q.IsLeafOnly) (k : ℕ) :
    (fromFrequencies k q).ConstructionInvariant := by
  by_cases hσ : σ = 0
  · subst hσ
    intro b hb
    have hnode := (fromFrequencies k q).isNode_of_mem_buckets hb
    rcases hnode with ⟨h1, h2⟩; omega
  · have hinv := singlePassCompressAux_leaf_inv (q.totalCount / k) (σ - 1) q (by omega)
      (fun i _ hi ↦ hq i (by omega)) (fun u hu1 hu2 ↦ by omega)
    intro b hb
    have hnode := (fromFrequencies k q).isNode_of_mem_buckets hb
    by_cases hlt : b < σ
    · have hpos := ((fromFrequencies k q).mem_buckets_iff).mp hb
      have ⟨hL0, hR0⟩ := (hinv b ⟨hnode.1, hlt⟩).1 hpos
      refine ⟨?_, ?_⟩
      · rw [mem_buckets_iff]; change ¬ 0 < (singlePassCompressAux _ _ _).1.count (leftChild b)
        omega
      · rw [mem_buckets_iff]; change ¬ 0 < (singlePassCompressAux _ _ _).1.count (rightChild b)
        omega
    · have hL0 : (fromFrequencies k q).count (leftChild b) = 0 :=
        (fromFrequencies k q).count_eq_zero_of_not_isNode (by
          simp only [isNode_iff, leftChild_eq]; omega)
      have hR0 : (fromFrequencies k q).count (rightChild b) = 0 :=
        (fromFrequencies k q).count_eq_zero_of_not_isNode (by
          simp only [isNode_iff, rightChild_eq]; omega)
      exact ⟨by rw [mem_buckets_iff]; omega, by rw [mem_buckets_iff]; omega⟩

/-- Single-pass bottom-up compression of a leaf frequency distribution produces a valid
q-digest (`sec:compressionIssues`, L275 & L299). -/
theorem fromFrequencies_isQDigest {q : QTree σ} (hq : q.IsLeafOnly) (k : ℕ) :
    (fromFrequencies k q).IsQDigest k := by
  by_cases hσ : σ = 0
  · subst hσ
    refine ⟨?_, ?_⟩
    · intro b hb _
      have hnode := (fromFrequencies k q).isNode_of_mem_buckets hb
      rcases hnode with ⟨h1, h2⟩; omega
    · intro b hb _
      have hnode := (fromFrequencies k q).isNode_of_mem_buckets hb
      rcases hnode with ⟨h1, h2⟩; omega
  · have hinv := singlePassCompressAux_leaf_inv (q.totalCount / k) (σ - 1) q (by omega)
      (fun i _ hi ↦ hq i (by omega)) (fun u hu1 hu2 ↦ by omega)
    constructor
    · rw [satisfiesProp1_iff_forall_internal, totalCount_fromFrequencies]
      exact fun u hu ↦ (hinv u hu).2.2
    · rw [satisfiesProp2_iff_forall_internal, totalCount_fromFrequencies]
      exact fun u hu hch ↦ (hinv u hu).2.1 hch

/-! ### Algorithm 1: Recursive Compression and Theorem 2 -/

/-- **Algorithm 1** (`alg:recursiveCompress`, L447–466): recursive compression of the subtree
rooted at node `b` with merge threshold `lim = ⌊n / k⌋`. -/
@[expose] def recursiveCompressAt (lim : ℕ) (q : QTree σ) (b : ℕ) : QTree σ :=
  if 1 ≤ b ∧ b < σ then
    let qL := recursiveCompressAt lim q (leftChild b)
    let q₁ := recursiveCompressAt lim qL (rightChild b)
    if q₁.delta b ≤ lim then
      let q₂ := q₁.mergeAt b
      let q₃ := recursiveCompressAt lim q₂ (leftChild b)
      recursiveCompressAt lim q₃ (rightChild b)
    else
      q₁
  else
    q
termination_by 2 * σ - b
decreasing_by
  all_goals simp only [leftChild_eq, rightChild_eq]; omega

/-- Recursive compression of a q-digest tree `q` with parameter `k`, invoking
`recursiveCompressAt` at the root `1` with threshold `⌊n / k⌋`. -/
@[expose] def recursiveCompress (k : ℕ) (q : QTree σ) : QTree σ :=
  recursiveCompressAt (q.totalCount / k) q 1

/-- Q-Digest merge (`Definition 4`, `def:qmerge`) implemented with `RecursiveCompress`. -/
@[expose] def qMergeRec (k : ℕ) (q₁ q₂ : QTree σ) : QTree σ :=
  recursiveCompress k (q₁.add q₂)

private theorem recursiveCompressAt_of_isInternal (lim : ℕ) (q : QTree σ) {b : ℕ}
    (hb : IsInternal σ b) :
    recursiveCompressAt lim q b =
      if (recursiveCompressAt lim (recursiveCompressAt lim q (leftChild b))
          (rightChild b)).delta b ≤ lim then
        recursiveCompressAt lim
          (recursiveCompressAt lim
            ((recursiveCompressAt lim (recursiveCompressAt lim q (leftChild b))
              (rightChild b)).mergeAt b)
            (leftChild b))
          (rightChild b)
      else
        recursiveCompressAt lim (recursiveCompressAt lim q (leftChild b)) (rightChild b) := by
  rw [recursiveCompressAt]
  rw [isInternal_iff] at hb
  simp only [hb, and_self, ↓reduceIte]

private theorem recursiveCompressAt_of_not_isInternal (lim : ℕ) (q : QTree σ) {b : ℕ}
    (hb : ¬ IsInternal σ b) :
    recursiveCompressAt lim q b = q := by
  rw [recursiveCompressAt]
  rw [isInternal_iff] at hb
  simp only [hb, ↓reduceIte]

/-- `recursiveCompressAt lim q b` modifies only nodes in the subtree rooted at `b`. -/
theorem count_recursiveCompressAt_of_not_inSubtree (lim : ℕ) (q : QTree σ) (b : ℕ) :
    ∀ i, ¬ InSubtree σ b i → (recursiveCompressAt lim q b).count i = q.count i := by
  induction b using WellFounded.induction (measure (fun x ↦ 2 * σ - x)).wf generalizing q with
  | h b ih =>
    intro i hi
    by_cases hb : IsInternal σ b
    · have hbnode : IsNode σ b := ⟨hb.1, by rcases hb with ⟨h1, h2⟩; omega⟩
      have hnotL : ¬ InSubtree σ (leftChild b) i := fun hL ↦
        hi ((inSubtree_iff_eq_or_children hbnode).mpr (Or.inr (Or.inl hL)))
      have hnotR : ¬ InSubtree σ (rightChild b) i := fun hR ↦
        hi ((inSubtree_iff_eq_or_children hbnode).mpr (Or.inr (Or.inr hR)))
      have hdecL : 2 * σ - leftChild b < 2 * σ - b := by
        rcases hb with ⟨h1, h2⟩; simp only [leftChild_eq]; omega
      have hdecR : 2 * σ - rightChild b < 2 * σ - b := by
        rcases hb with ⟨h1, h2⟩; simp only [rightChild_eq]; omega
      rw [recursiveCompressAt_of_isInternal lim q hb]
      split_ifs
      · rw [ih (rightChild b) hdecR _ i hnotR,
          ih (leftChild b) hdecL _ i hnotL,
          count_mergeAt_of_not_inSubtree _ hb hi,
          ih (rightChild b) hdecR _ i hnotR,
          ih (leftChild b) hdecL _ i hnotL]
      · rw [ih (rightChild b) hdecR _ i hnotR, ih (leftChild b) hdecL _ i hnotL]
    · rw [recursiveCompressAt_of_not_isInternal lim q hb]

/-- `recursiveCompressAt` preserves the total count `n`. -/
theorem totalCount_recursiveCompressAt (lim : ℕ) (q : QTree σ) (b : ℕ) :
    (recursiveCompressAt lim q b).totalCount = q.totalCount := by
  induction b using WellFounded.induction (measure (fun x ↦ 2 * σ - x)).wf generalizing q with
  | h b ih =>
    by_cases hb : IsInternal σ b
    · have hdecL : 2 * σ - leftChild b < 2 * σ - b := by
        rcases hb with ⟨h1, h2⟩; simp only [leftChild_eq]; omega
      have hdecR : 2 * σ - rightChild b < 2 * σ - b := by
        rcases hb with ⟨h1, h2⟩; simp only [rightChild_eq]; omega
      rw [recursiveCompressAt_of_isInternal lim q hb]
      split_ifs
      · rw [ih (rightChild b) hdecR, ih (leftChild b) hdecL, totalCount_mergeAt,
          ih (rightChild b) hdecR, ih (leftChild b) hdecL]
      · rw [ih (rightChild b) hdecR, ih (leftChild b) hdecL]
    · rw [recursiveCompressAt_of_not_isInternal lim q hb]

/-- `recursiveCompress` preserves the total count `n`. -/
theorem totalCount_recursiveCompress (k : ℕ) (q : QTree σ) :
    (recursiveCompress k q).totalCount = q.totalCount :=
  totalCount_recursiveCompressAt _ q 1

/-- `recursiveCompressAt` preserves an upper bound `lim` on all internal nodes. -/
theorem count_le_recursiveCompressAt (lim : ℕ) (q : QTree σ) (b : ℕ)
    (h1 : ∀ i, IsInternal σ i → q.count i ≤ lim) :
    ∀ i, IsInternal σ i → (recursiveCompressAt lim q b).count i ≤ lim := by
  induction b using WellFounded.induction (measure (fun x ↦ 2 * σ - x)).wf generalizing q with
  | h b ih =>
    intro i hi
    by_cases hb : IsInternal σ b
    · have hdecL : 2 * σ - leftChild b < 2 * σ - b := by
        rcases hb with ⟨h1b, h2b⟩; simp only [leftChild_eq]; omega
      have hdecR : 2 * σ - rightChild b < 2 * σ - b := by
        rcases hb with ⟨h1b, h2b⟩; simp only [rightChild_eq]; omega
      rw [recursiveCompressAt_of_isInternal lim q hb]
      have hL := ih (leftChild b) hdecL q h1
      have hR := ih (rightChild b) hdecR _ hL
      split_ifs with hδ
      · have hM := count_le_of_mergeAt hR hδ
        have hL2 := ih (leftChild b) hdecL _ hM
        exact ih (rightChild b) hdecR _ hL2 i hi
      · exact hR i hi
    · rw [recursiveCompressAt_of_not_isInternal lim q hb]
      exact h1 i hi

/-- `recursiveCompress` preserves Property 1. -/
theorem satisfiesProp1_recursiveCompress {q : QTree σ} {k : ℕ} (h1 : q.SatisfiesProp1 k) :
    (recursiveCompress k q).SatisfiesProp1 k := by
  rw [satisfiesProp1_iff_forall_internal] at h1 ⊢
  rw [totalCount_recursiveCompress]
  exact count_le_recursiveCompressAt _ q 1 h1

/-- Stability (idempotence) lemma for `recursiveCompressAt`: if every strict descendant `x`
of `b` with `q.count x > 0` already satisfies `lim < q.nabla x`, then
`recursiveCompressAt lim q b = q`. -/
theorem recursiveCompressAt_eq_self (lim : ℕ) (q : QTree σ) (b : ℕ)
    (hprop2 : ∀ x, InSubtree σ b x → x ≠ b → 0 < q.count x → lim < q.nabla x) :
    recursiveCompressAt lim q b = q := by
  induction b using WellFounded.induction (measure (fun x ↦ 2 * σ - x)).wf with
  | h b ih =>
    by_cases hb : IsInternal σ b
    · have hbnode : IsNode σ b := ⟨hb.1, by rcases hb with ⟨h1, h2⟩; omega⟩
      have hdecL : 2 * σ - leftChild b < 2 * σ - b := by
        rcases hb with ⟨h1, h2⟩; simp only [leftChild_eq]; omega
      have hdecR : 2 * σ - rightChild b < 2 * σ - b := by
        rcases hb with ⟨h1, h2⟩; simp only [rightChild_eq]; omega
      have hsubL : ∀ x, InSubtree σ (leftChild b) x → x ≠ leftChild b →
          0 < q.count x → lim < q.nabla x := fun x hx _ hpos ↦
        hprop2 x ((inSubtree_iff_eq_or_children hbnode).mpr (Or.inr (Or.inl hx)))
          (fun hEq ↦ not_inSubtree_leftChild_self hb.1 (hEq ▸ hx)) hpos
      have hsubR : ∀ x, InSubtree σ (rightChild b) x → x ≠ rightChild b →
          0 < q.count x → lim < q.nabla x := fun x hx _ hpos ↦
        hprop2 x ((inSubtree_iff_eq_or_children hbnode).mpr (Or.inr (Or.inr hx)))
          (fun hEq ↦ not_inSubtree_rightChild_self hb.1 (hEq ▸ hx)) hpos
      have hqL : recursiveCompressAt lim q (leftChild b) = q := ih (leftChild b) hdecL hsubL
      have hqR : recursiveCompressAt lim q (rightChild b) = q := ih (rightChild b) hdecR hsubR
      rw [recursiveCompressAt_of_isInternal lim q hb, hqL, hqR]
      split_ifs with hδ
      · have hcL0 : q.count (leftChild b) = 0 := by
          by_contra hne
          have hlt := hprop2 (leftChild b)
            ((inSubtree_iff_eq_or_children hbnode).mpr
              (Or.inr (Or.inl (inSubtree_self (isNode_leftChild hb)))))
            (by simp only [leftChild_eq]; have := hb.1; omega) (Nat.pos_of_ne_zero hne)
          rw [q.nabla_leftChild hb.1] at hlt
          omega
        have hcR0 : q.count (rightChild b) = 0 := by
          by_contra hne
          have hlt := hprop2 (rightChild b)
            ((inSubtree_iff_eq_or_children hbnode).mpr
              (Or.inr (Or.inr (inSubtree_self (isNode_rightChild hb)))))
            (by simp only [rightChild_eq]; have := hb.1; omega) (Nat.pos_of_ne_zero hne)
          rw [q.nabla_rightChild hb.1] at hlt
          omega
        have hmerge : q.mergeAt b = q := by
          ext i
          by_cases hEq : i = b
          · subst hEq; rw [count_mergeAt_self q hb]; simp only [delta_eq_add, hcL0, hcR0]; omega
          · by_cases hL : i = leftChild b
            · subst hL; rw [count_mergeAt_leftChild q hb, hcL0]
            · by_cases hR : i = rightChild b
              · subst hR; rw [count_mergeAt_rightChild q hb, hcR0]
              · exact count_mergeAt_other q hEq hL hR
        rw [hmerge, hqL, hqR]
      · rfl
    · rw [recursiveCompressAt_of_not_isInternal lim q hb]

/-- Helper: if a tree agrees with `q` on a subtree `r` (`r ≥ 1`), then `nabla` agrees on every
strict descendant of `r`. -/
private theorem nabla_eq_of_eq_on_subtree {q₁ q₂ : QTree σ} {r x : ℕ}
    (hr : 1 ≤ r) (hx : InSubtree σ r x) (hne : x ≠ r)
    (heq : ∀ y, InSubtree σ r y → q₁.count y = q₂.count y) :
    q₁.nabla x = q₂.nabla x := by
  have hx1 : x ≠ 1 := by
    have := hx.le
    by_cases hr1 : r = 1
    · subst hr1; exact hne
    · omega
  rw [q₁.nabla_of_ne_one hx1, q₂.nabla_of_ne_one hx1,
    heq x hx, heq (parent x) (inSubtree_parent_of_ne hr hx hne),
    heq (sibling x) (inSubtree_sibling_of_ne hr hx hne)]

/-- Helper for the inductive step of `recursiveCompressAt`: if a subtree rooted at `c`
already satisfies Property 2 on all strict descendants of `c` in `q₁`, and `q₂` zeroes `c`
while agreeing with `q₁` on all strict descendants of `c`, then after recompressing `q₂` at `c`,
either `c` stays `0`, or `c` satisfies `lim < q₁.count c + q'.count c`. -/
private theorem recompress_child_bound {lim c : ℕ} {q₁ q₂ : QTree σ}
    (hc1 : 1 ≤ c)
    (hprop_q1 : ∀ x, InSubtree σ c x → x ≠ c → 0 < q₁.count x → lim < q₁.nabla x)
    (hq2_c : q₂.count c = 0)
    (hq2_strict : ∀ x, InSubtree σ c x → x ≠ c → q₂.count x = q₁.count x) :
    0 < (recursiveCompressAt lim q₂ c).count c →
      lim < q₁.count c + (recursiveCompressAt lim q₂ c).count c := by
  intro hpos
  by_cases hcInt : IsInternal σ c
  · have hcnode : IsNode σ c := ⟨hc1, by rcases hcInt with ⟨_, h2⟩; omega⟩
    have hLnode : IsNode σ (leftChild c) := isNode_leftChild hcInt
    have hRnode : IsNode σ (rightChild c) := isNode_rightChild hcInt
    have hL_in : ∀ x, InSubtree σ (leftChild c) x → InSubtree σ c x ∧ x ≠ c := fun x hx ↦
      ⟨(inSubtree_iff_eq_or_children hcnode).mpr (Or.inr (Or.inl hx)),
        fun hEq ↦ not_inSubtree_leftChild_self hc1 (hEq ▸ hx)⟩
    have hR_in : ∀ x, InSubtree σ (rightChild c) x → InSubtree σ c x ∧ x ≠ c := fun x hx ↦
      ⟨(inSubtree_iff_eq_or_children hcnode).mpr (Or.inr (Or.inr hx)),
        fun hEq ↦ not_inSubtree_rightChild_self hc1 (hEq ▸ hx)⟩
    have hstabL : recursiveCompressAt lim q₂ (leftChild c) = q₂ := by
      refine recursiveCompressAt_eq_self lim q₂ (leftChild c) fun x hx hne hpx ↦ ?_
      have hx_c := hL_in x hx
      have heq_sub : ∀ y, InSubtree σ (leftChild c) y → q₂.count y = q₁.count y := fun y hy ↦
        hq2_strict y (hL_in y hy).1 (hL_in y hy).2
      rw [nabla_eq_of_eq_on_subtree (by simp only [leftChild_eq]; omega) hx hne heq_sub]
      rw [hq2_strict x hx_c.1 hx_c.2] at hpx
      exact hprop_q1 x hx_c.1 hx_c.2 hpx
    have hstabR : recursiveCompressAt lim q₂ (rightChild c) = q₂ := by
      refine recursiveCompressAt_eq_self lim q₂ (rightChild c) fun x hx hne hpx ↦ ?_
      have hx_c := hR_in x hx
      have heq_sub : ∀ y, InSubtree σ (rightChild c) y → q₂.count y = q₁.count y := fun y hy ↦
        hq2_strict y (hR_in y hy).1 (hR_in y hy).2
      rw [nabla_eq_of_eq_on_subtree (by simp only [rightChild_eq]; omega) hx hne heq_sub]
      rw [hq2_strict x hx_c.1 hx_c.2] at hpx
      exact hprop_q1 x hx_c.1 hx_c.2 hpx
    rw [recursiveCompressAt_of_isInternal lim q₂ hcInt, hstabL, hstabR] at hpos ⊢
    split_ifs at hpos ⊢ with hδ
    · have hcnt :
          (recursiveCompressAt lim
            (recursiveCompressAt lim (q₂.mergeAt c) (leftChild c)) (rightChild c)).count c =
            q₁.count (leftChild c) + q₁.count (rightChild c) := by
        rw [count_recursiveCompressAt_of_not_inSubtree _ _ _ _ (not_inSubtree_rightChild_self hc1),
          count_recursiveCompressAt_of_not_inSubtree _ _ _ _ (not_inSubtree_leftChild_self hc1),
          count_mergeAt_self q₂ hcInt, delta_eq_add, hq2_c,
          hq2_strict (leftChild c) (hL_in _ (inSubtree_self hLnode)).1
            (hL_in _ (inSubtree_self hLnode)).2,
          hq2_strict (rightChild c) (hR_in _ (inSubtree_self hRnode)).1
            (hR_in _ (inSubtree_self hRnode)).2]
        omega
      rw [hcnt] at hpos ⊢
      by_cases hLpos : 0 < q₁.count (leftChild c)
      · have hlt := hprop_q1 (leftChild c) (hL_in _ (inSubtree_self hLnode)).1
          (hL_in _ (inSubtree_self hLnode)).2 hLpos
        rw [q₁.nabla_leftChild hc1, delta_eq_add] at hlt
        omega
      · have hRpos : 0 < q₁.count (rightChild c) := by omega
        have hlt := hprop_q1 (rightChild c) (hR_in _ (inSubtree_self hRnode)).1
          (hR_in _ (inSubtree_self hRnode)).2 hRpos
        rw [q₁.nabla_rightChild hc1, delta_eq_add] at hlt
        omega
    · omega
  · rw [recursiveCompressAt_of_not_isInternal lim q₂ hcInt, hq2_c] at hpos
    omega

/-- **Theorem 2 (Inductive Form)** (`the:recCompressionCorrectness`, L482–519):
after `recursiveCompressAt lim q b`, every strict descendant `x` of `b` with positive count
satisfies `lim < nabla x`. -/
theorem recursiveCompressAt_prop2 (lim : ℕ) (q : QTree σ) (b : ℕ) (hb1 : 1 ≤ b) :
    ∀ x, InSubtree σ b x → x ≠ b →
      0 < (recursiveCompressAt lim q b).count x → lim < (recursiveCompressAt lim q b).nabla x := by
  induction b using WellFounded.induction (measure (fun x ↦ 2 * σ - x)).wf generalizing q with
  | h b ih =>
    intro x hx hne hpos
    by_cases hbInt : IsInternal σ b
    · have hbnode : IsNode σ b := ⟨hbInt.1, by rcases hbInt with ⟨_, h2⟩; omega⟩
      have hL1 : 1 ≤ leftChild b := by simp only [leftChild_eq]; omega
      have hR1 : 1 ≤ rightChild b := by simp only [rightChild_eq]; omega
      have hdecL : 2 * σ - leftChild b < 2 * σ - b := by
        rcases hbInt with ⟨h1, h2⟩; simp only [leftChild_eq]; omega
      have hdecR : 2 * σ - rightChild b < 2 * σ - b := by
        rcases hbInt with ⟨h1, h2⟩; simp only [rightChild_eq]; omega
      set qL := recursiveCompressAt lim q (leftChild b)
      set q₁ := recursiveCompressAt lim qL (rightChild b)
      have hL_prop : ∀ y, InSubtree σ (leftChild b) y → y ≠ leftChild b →
          0 < q₁.count y → lim < q₁.nabla y := by
        intro y hy hyne hypos
        have heq_sub : ∀ z, InSubtree σ (leftChild b) z → q₁.count z = qL.count z := fun z hz ↦
          count_recursiveCompressAt_of_not_inSubtree lim qL (rightChild b) z
            (fun hR ↦ not_inSubtree_left_and_right hb1 hz hR)
        rw [nabla_eq_of_eq_on_subtree hL1 hy hyne heq_sub]
        rw [heq_sub y hy] at hypos
        exact ih (leftChild b) hdecL q hL1 y hy hyne hypos
      have hR_prop : ∀ y, InSubtree σ (rightChild b) y → y ≠ rightChild b →
          0 < q₁.count y → lim < q₁.nabla y :=
        ih (rightChild b) hdecR qL hR1
      rw [recursiveCompressAt_of_isInternal lim q hbInt] at hpos ⊢
      change (if q₁.delta b ≤ lim then
          recursiveCompressAt lim
            (recursiveCompressAt lim (q₁.mergeAt b) (leftChild b)) (rightChild b)
        else q₁).count x > 0 at hpos
      change lim < (if q₁.delta b ≤ lim then
          recursiveCompressAt lim
            (recursiveCompressAt lim (q₁.mergeAt b) (leftChild b)) (rightChild b)
        else q₁).nabla x
      split_ifs at hpos ⊢ with hδ
      · set q₂ := q₁.mergeAt b
        set q₃ := recursiveCompressAt lim q₂ (leftChild b)
        set q₄ := recursiveCompressAt lim q₃ (rightChild b)
        have h4_eq_3_on_L : ∀ z, InSubtree σ (leftChild b) z → q₄.count z = q₃.count z :=
          fun z hz ↦ count_recursiveCompressAt_of_not_inSubtree lim q₃ (rightChild b) z
            (fun hR ↦ not_inSubtree_left_and_right hb1 hz hR)
        have h3_eq_2_on_R : ∀ z, InSubtree σ (rightChild b) z → q₃.count z = q₂.count z :=
          fun z hz ↦ count_recursiveCompressAt_of_not_inSubtree lim q₂ (leftChild b) z
            (fun hL ↦ not_inSubtree_left_and_right hb1 hL hz)
        have h4_b : q₄.count b = q₁.delta b := by
          rw [count_recursiveCompressAt_of_not_inSubtree lim q₃ (rightChild b) b
              (not_inSubtree_rightChild_self hb1),
            count_recursiveCompressAt_of_not_inSubtree lim q₂ (leftChild b) b
              (not_inSubtree_leftChild_self hb1),
            count_mergeAt_self q₁ hbInt]
        rcases (inSubtree_iff_eq_or_children hbnode).mp hx with rfl | hxL | hxR
        · exact absurd rfl hne
        · by_cases hxEqL : x = leftChild b
          · subst hxEqL
            rw [q₄.nabla_leftChild hb1, delta_eq_add, h4_b]
            have hq2_strict : ∀ y, InSubtree σ (leftChild b) y → y ≠ leftChild b →
                q₂.count y = q₁.count y := fun y hy hyne ↦
              count_mergeAt_other q₁
                (fun hEq ↦ not_inSubtree_leftChild_self hb1 (hEq ▸ hy))
                hyne
                (fun hEq ↦ not_inSubtree_left_and_right hb1 hy
                  (hEq.symm ▸ inSubtree_self (isNode_rightChild hbInt)))
            have h4L : q₄.count (leftChild b) = q₃.count (leftChild b) :=
              h4_eq_3_on_L (leftChild b) (inSubtree_self (isNode_leftChild hbInt))
            have hpos3 : 0 < q₃.count (leftChild b) := by
              rw [← h4L]; exact hpos
            have hbound : lim < q₁.count (leftChild b) + q₃.count (leftChild b) :=
              recompress_child_bound hL1 hL_prop
                (count_mergeAt_leftChild q₁ hbInt) hq2_strict hpos3
            rw [h4L]
            simp only [delta_eq_add]
            omega
          · rw [nabla_eq_of_eq_on_subtree hL1 hxL hxEqL h4_eq_3_on_L]
            rw [h4_eq_3_on_L x hxL] at hpos
            exact ih (leftChild b) hdecL q₂ hL1 x hxL hxEqL hpos
        · by_cases hxEqR : x = rightChild b
          · subst hxEqR
            rw [q₄.nabla_rightChild hb1, delta_eq_add, h4_b]
            have hq3_strict : ∀ y, InSubtree σ (rightChild b) y → y ≠ rightChild b →
                q₃.count y = q₁.count y := fun y hy hyne ↦ by
              rw [h3_eq_2_on_R y hy]
              exact count_mergeAt_other q₁
                (fun hEq ↦ not_inSubtree_rightChild_self hb1 (hEq ▸ hy))
                (fun hEq ↦ not_inSubtree_left_and_right hb1
                  (hEq.symm ▸ inSubtree_self (isNode_leftChild hbInt)) hy)
                hyne
            have hq3_R : q₃.count (rightChild b) = 0 := by
              rw [h3_eq_2_on_R (rightChild b) (inSubtree_self (isNode_rightChild hbInt)),
                count_mergeAt_rightChild q₁ hbInt]
            have hbound : lim < q₁.count (rightChild b) + q₄.count (rightChild b) :=
              recompress_child_bound hR1 hR_prop hq3_R hq3_strict hpos
            simp only [delta_eq_add]
            omega
          · exact ih (rightChild b) hdecR q₃ hR1 x hxR hxEqR hpos
      · rcases (inSubtree_iff_eq_or_children hbnode).mp hx with rfl | hxL | hxR
        · exact absurd rfl hne
        · by_cases hxEqL : x = leftChild b
          · subst hxEqL; rw [q₁.nabla_leftChild hb1]; omega
          · exact hL_prop x hxL hxEqL hpos
        · by_cases hxEqR : x = rightChild b
          · subst hxEqR; rw [q₁.nabla_rightChild hb1]; omega
          · exact hR_prop x hxR hxEqR hpos
    · have hleaf : IsLeaf σ b := ⟨by rw [isInternal_iff] at hbInt; omega,
        le_trans hx.le hx.isNode.2⟩
      exact absurd (eq_of_inSubtree_of_isLeaf hleaf hx) hne

/-- **Theorem 2** (`the:recCompressionCorrectness`, L482–519):
`RecursiveCompress` restores Property 2 on all non-root buckets of any `QTree σ`. -/
theorem recursiveCompress_satisfiesProp2 (k : ℕ) (q : QTree σ) :
    (recursiveCompress k q).SatisfiesProp2 k := by
  intro b hb hne
  rw [totalCount_recursiveCompress]
  exact recursiveCompressAt_prop2 (q.totalCount / k) q 1 (le_refl 1) b
    (inSubtree_root_iff.mpr ((recursiveCompress k q).isNode_of_mem_buckets hb))
    hne ((recursiveCompress k q).mem_buckets_iff.mp hb)

/-- If `q` satisfies Property 1, then `recursiveCompress k q` is a valid q-digest. -/
theorem recursiveCompress_isQDigest {q : QTree σ} {k : ℕ} (h1 : q.SatisfiesProp1 k) :
    (recursiveCompress k q).IsQDigest k :=
  ⟨satisfiesProp1_recursiveCompress h1, recursiveCompress_satisfiesProp2 k q⟩

/-- Merging two valid q-digests via `RecursiveCompress` (`Definition 4`, `def:qmerge`) produces
a valid q-digest with total count `n₁ + n₂`. -/
theorem qMergeRec_isQDigest {q₁ q₂ : QTree σ} {k : ℕ}
    (h₁ : q₁.IsQDigest k) (h₂ : q₂.IsQDigest k) :
    (qMergeRec k q₁ q₂).IsQDigest k ∧
      (qMergeRec k q₁ q₂).totalCount = q₁.totalCount + q₂.totalCount :=
  ⟨recursiveCompress_isQDigest (satisfiesProp1_add h₁.1 h₂.1),
    (totalCount_recursiveCompress k _).trans (totalCount_add q₁ q₂)⟩

/-! ### Complexity of `RecursiveCompress` via the Master Theorem (L468–475) -/

/-- Exact number of recursive calls executed by `recursiveCompressAt lim q b`. -/
@[expose] def recursiveCompressCalls (lim : ℕ) (q : QTree σ) (b : ℕ) : ℕ :=
  if 1 ≤ b ∧ b < σ then
    let qL := recursiveCompressAt lim q (leftChild b)
    let q₁ := recursiveCompressAt lim qL (rightChild b)
    let c₁ := recursiveCompressCalls lim q (leftChild b) +
      recursiveCompressCalls lim qL (rightChild b)
    if q₁.delta b ≤ lim then
      let q₂ := q₁.mergeAt b
      let q₃ := recursiveCompressAt lim q₂ (leftChild b)
      1 + c₁ + recursiveCompressCalls lim q₂ (leftChild b) +
        recursiveCompressCalls lim q₃ (rightChild b)
    else
      1 + c₁
  else
    1
termination_by 2 * σ - b
decreasing_by
  all_goals simp only [leftChild_eq, rightChild_eq]; omega

/-- Worst-case call recurrence for `RecursiveCompress` on a tree with `m` leaves:
`T(m) = 1` for `m ≤ 1`, and `T(m) = 4 T(⌈m / 2⌉) + 1` for `m > 1` (L473). -/
@[expose] def recCompressWorstCase (m : ℕ) : ℕ :=
  if m ≤ 1 then 1
  else 4 * recCompressWorstCase ((m + 1) / 2) + 1
termination_by m
decreasing_by omega

/-- `recCompressWorstCase` is monotone. -/
theorem recCompressWorstCase_mono : Monotone recCompressWorstCase := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    conv_lhs => rw [recCompressWorstCase]
    conv_rhs => rw [recCompressWorstCase]
    split_ifs with ha hb
    · exact le_refl 1
    · omega
    · omega
    · have hstep : (a + 1) / 2 ≤ (b + 1) / 2 := by omega
      have hlt : (b + 1) / 2 < b := by omega
      have hrec := ih ((b + 1) / 2) hlt hstep
      omega

/-- `recCompressWorstCase` satisfies `Nat.DivideConquerBound` with `a = 4, b = 2, n₀ = 1, T₀ = 1`
and constant overhead `f(n) = 1 · n^0` (`CslibFrontier.Foundations.Data.Nat.MasterTheorem`). -/
theorem recCompressWorstCase_divideConquerBound :
    Nat.DivideConquerBound recCompressWorstCase 4 2 1 1 (fun n ↦ 1 * n ^ 0) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    rw [recCompressWorstCase]
    simp only [hn, ↓reduceIte, le_refl]
  · intro n hn S hS
    rw [recCompressWorstCase]
    have hnot : ¬ n ≤ 1 := by omega
    simp only [hnot, ↓reduceIte]
    have hle : recCompressWorstCase ((n + 1) / 2) ≤ S :=
      hS ((n + 1) / 2) (by omega)
    simp only [pow_zero, mul_one]
    omega

/-- **Master Theorem Case 1** (`sec:compressionIssues`, L471–475), applied via
`CslibFrontier.Foundations.Data.Nat.MasterTheorem`: any divide-and-conquer recurrence
`T(σ) ≤ 4 T(⌈σ / 2⌉) + c` satisfies `T(σ) = O(σ²)`, explicitly
`3 · T(σ) ≤ 4 · (3 T₀ + c) · σ²` for all `σ ≥ 1`. -/
theorem recCompress_master_theorem {T : ℕ → ℕ} {T₀ c : ℕ}
    (h : Nat.DivideConquerBound T 4 2 1 T₀ (fun n ↦ c * n ^ 0)) {σ : ℕ} (hσ : 1 ≤ σ) :
    3 * T σ ≤ 4 * (3 * T₀ + c) * σ ^ 2 := by
  have h1 := h.sub_mul_le_pow_clog (by decide) (by decide) (by decide) σ
  simp only [pow_zero, mul_one] at h1
  have hclog : 2 ^ Nat.clog 2 σ ≤ 2 * σ := Nat.pow_clog_le_mul (by decide) (by omega)
  have h4pow : 4 ^ Nat.clog 2 σ = (2 ^ Nat.clog 2 σ) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm, pow_mul]
  have hsq : 4 ^ Nat.clog 2 σ ≤ 4 * σ ^ 2 := by
    rw [h4pow]
    calc (2 ^ Nat.clog 2 σ) ^ 2 ≤ (2 * σ) ^ 2 := Nat.pow_le_pow_left hclog 2
      _ = 4 * σ ^ 2 := by ring
  calc 3 * T σ ≤ (3 * T₀ + c) * 4 ^ Nat.clog 2 σ := h1
    _ ≤ (3 * T₀ + c) * (4 * σ ^ 2) := Nat.mul_le_mul_left _ hsq
    _ = 4 * (3 * T₀ + c) * σ ^ 2 := by ring

/-- Exact power-of-two Master Theorem bound: for `σ = 2^h`,
`3 · T(2^h) ≤ (3 T₀ + c) · (2^h)²`. -/
theorem recCompress_master_theorem_pow {T : ℕ → ℕ} {T₀ c : ℕ}
    (h : Nat.DivideConquerBound T 4 2 1 T₀ (fun n ↦ c * n ^ 0)) (hgt : ℕ) :
    3 * T (2 ^ hgt) ≤ (3 * T₀ + c) * (2 ^ hgt) ^ 2 := by
  have h1 := h.sub_mul_le_pow (by decide) hgt (2 ^ hgt) (by simp)
  simp only [pow_zero, mul_one] at h1
  have h4 : 4 ^ hgt = (2 ^ hgt) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm, pow_mul]
  rwa [h4] at h1

/-- On a perfect binary tree of height `h` (`σ = 2^h`), the actual recursive call count at any
node `b` of depth `h - k` (`k ≤ h`) is bounded by `recCompressWorstCase (2 ^ k)`. -/
theorem recursiveCompressCalls_le_worstCase (lim : ℕ) {h : ℕ} :
    ∀ (k : ℕ) (q : QTree (2 ^ h)) (b : ℕ), 1 ≤ b → 2 ^ (h - k) ≤ b → b < 2 ^ (h - k + 1) →
      k ≤ h → recursiveCompressCalls lim q b ≤ recCompressWorstCase (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro q b _ hlo _ _
    simp only [Nat.sub_zero, pow_zero] at hlo ⊢
    rw [recursiveCompressCalls, recCompressWorstCase]
    have hnot : ¬ (1 ≤ b ∧ b < 2 ^ h) := by omega
    simp only [hnot, ↓reduceIte, le_refl]
  | succ k ih =>
    intro q b hb1 hlo hhi hkh
    have hlt : b < 2 ^ h := by
      have hpow : 2 ^ (h - (k + 1) + 1) ≤ 2 ^ h :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsub_eq : h - (k + 1) + 1 = h - k := by omega
    have hLlo : 2 ^ (h - k) ≤ leftChild b := by
      simp only [leftChild_eq]
      rw [← hsub_eq, pow_succ']
      omega
    have hLhi : leftChild b < 2 ^ (h - k + 1) := by
      simp only [leftChild_eq]
      rw [pow_succ', ← hsub_eq]
      omega
    have hRlo : 2 ^ (h - k) ≤ rightChild b := by
      simp only [rightChild_eq]
      rw [← hsub_eq, pow_succ']
      omega
    have hRhi : rightChild b < 2 ^ (h - k + 1) := by
      simp only [rightChild_eq]
      rw [pow_succ', ← hsub_eq]
      omega
    have hL1 : 1 ≤ leftChild b := by simp only [leftChild_eq]; omega
    have hR1 : 1 ≤ rightChild b := by simp only [rightChild_eq]; omega
    have hstep : recCompressWorstCase (2 ^ (k + 1)) = 4 * recCompressWorstCase (2 ^ k) + 1 := by
      rw [recCompressWorstCase]
      have hgt1 : ¬ 2 ^ (k + 1) ≤ 1 := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        rw [pow_succ']; omega
      simp only [hgt1, ↓reduceIte]
      have hdiv : (2 ^ (k + 1) + 1) / 2 = 2 ^ k := by rw [pow_succ']; omega
      rw [hdiv]
    rw [recursiveCompressCalls, hstep]
    have hcond : 1 ≤ b ∧ b < 2 ^ h := ⟨hb1, hlt⟩
    simp only [hcond, and_self, ↓reduceIte]
    set qL := recursiveCompressAt lim q (leftChild b)
    set q₁ := recursiveCompressAt lim qL (rightChild b)
    have h1 := ih q (leftChild b) hL1 hLlo hLhi (by omega)
    have h2 := ih qL (rightChild b) hR1 hRlo hRhi (by omega)
    split_ifs
    · set q₂ := q₁.mergeAt b
      set q₃ := recursiveCompressAt lim q₂ (leftChild b)
      have h3 := ih q₂ (leftChild b) hL1 hLlo hLhi (by omega)
      have h4 := ih q₃ (rightChild b) hR1 hRlo hRhi (by omega)
      omega
    · omega

/-- Quadratic worst-case call bound for `RecursiveCompress` (`sec:compressionIssues`, L473):
on any q-digest tree over `[1, 2^h]`, `RecursiveCompress` satisfies
`3 · calls ≤ 4 · (2^h)²` (hence `O(σ²)`). -/
theorem recursiveCompressCalls_le_sq (lim : ℕ) {h : ℕ} (q : QTree (2 ^ h)) :
    3 * recursiveCompressCalls lim q 1 ≤ 4 * (2 ^ h) ^ 2 := by
  have hwc := recursiveCompressCalls_le_worstCase lim h q 1 (le_refl 1)
    (by simp) (by simp) (le_refl h)
  have hmt := recCompress_master_theorem_pow recCompressWorstCase_divideConquerBound h
  omega

/-! ### Algorithm 2: Iterative Compression and Theorem 3 -/

/-- Depth potential `Ψ(Q) = ∑_{b ∈ Q} ⌊log₂ b⌋`, strictly decreasing on every bucket merge. -/
@[expose] def depthPotential (q : QTree σ) : ℕ :=
  ∑ b ∈ q.buckets, Nat.log 2 b

/-- Every node `b ∈ [1, 2σ - 1]` has `Nat.log 2 b ≤ Nat.log 2 (2σ - 1)`, so
`depthPotential q ≤ |Q| · ⌊log₂ (2σ - 1)⌋`. -/
theorem depthPotential_le_size_mul_log (q : QTree σ) :
    q.depthPotential ≤ q.size * Nat.log 2 (2 * σ - 1) := by
  calc q.depthPotential
      = ∑ b ∈ q.buckets, Nat.log 2 b := rfl
    _ ≤ ∑ _b ∈ q.buckets, Nat.log 2 (2 * σ - 1) := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        exact Nat.log_mono_right (q.isNode_of_mem_buckets hb).2
    _ = q.size * Nat.log 2 (2 * σ - 1) := by
        simp [size_eq_card_buckets]

/-- Merging a non-empty child into its internal parent `b` strictly decreases `depthPotential`. -/
theorem depthPotential_mergeAt_lt {q : QTree σ} {b : ℕ} (hb : IsInternal σ b)
    (hch : 0 < q.count (leftChild b) ∨ 0 < q.count (rightChild b)) :
    (q.mergeAt b).depthPotential < q.depthPotential := by
  have hb1 : 1 ≤ b := hb.1
  have hlogL : Nat.log 2 (leftChild b) = Nat.log 2 b + 1 := by
    simp only [leftChild_eq]
    rw [Nat.log_of_one_lt_of_le (by decide) (by omega), show 2 * b / 2 = b by omega]
  have hlogR : Nat.log 2 (rightChild b) = Nat.log 2 b + 1 := by
    simp only [rightChild_eq]
    rw [Nat.log_of_one_lt_of_le (by decide) (by omega), show (2 * b + 1) / 2 = b by omega]
  let S : Finset ℕ := {b, leftChild b, rightChild b}
  have hsplit (t : QTree σ) :
      t.depthPotential =
        (∑ i ∈ t.buckets ∩ S, Nat.log 2 i) + ∑ i ∈ t.buckets \ S, Nat.log 2 i := by
    unfold depthPotential
    have hdisj : Disjoint (t.buckets ∩ S) (t.buckets \ S) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hunion : t.buckets ∩ S ∪ t.buckets \ S = t.buckets := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsplit (q.mergeAt b), hsplit q]
  have hdiff_eq : (q.mergeAt b).buckets \ S = q.buckets \ S := by
    ext i
    simp only [Finset.mem_sdiff, mem_buckets_iff, S, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor <;> rintro ⟨hpos, h1, h2, h3⟩
    · rw [count_mergeAt_other q h1 h2 h3] at hpos; exact ⟨hpos, h1, h2, h3⟩
    · rw [count_mergeAt_other q h1 h2 h3]; exact ⟨hpos, h1, h2, h3⟩
  rw [hdiff_eq]
  refine Nat.add_lt_add_right ?_ _
  have hm_sub : (q.mergeAt b).buckets ∩ S ⊆ {b} := by
    intro i hi
    simp only [Finset.mem_inter, mem_buckets_iff, S, Finset.mem_insert,
      Finset.mem_singleton] at hi ⊢
    rcases hi.2 with rfl | rfl | rfl
    · rfl
    · rw [count_mergeAt_leftChild q hb] at hi; omega
    · rw [count_mergeAt_rightChild q hb] at hi; omega
  have hle_lhs : ∑ i ∈ (q.mergeAt b).buckets ∩ S, Nat.log 2 i ≤ Nat.log 2 b := by
    calc ∑ i ∈ (q.mergeAt b).buckets ∩ S, Nat.log 2 i
        ≤ ∑ i ∈ ({b} : Finset ℕ), Nat.log 2 i :=
          Finset.sum_le_sum_of_subset_of_nonneg hm_sub (fun _ _ _ ↦ Nat.zero_le _)
      _ = Nat.log 2 b := Finset.sum_singleton _ _
  have hge_rhs : Nat.log 2 b + 1 ≤ ∑ i ∈ q.buckets ∩ S, Nat.log 2 i := by
    rcases hch with hL | hR
    · have hmem : leftChild b ∈ q.buckets ∩ S := by
        simp [S, mem_buckets_iff, hL]
      calc Nat.log 2 b + 1 = Nat.log 2 (leftChild b) := hlogL.symm
        _ ≤ ∑ i ∈ q.buckets ∩ S, Nat.log 2 i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    · have hmem : rightChild b ∈ q.buckets ∩ S := by
        simp [S, mem_buckets_iff, hR]
      calc Nat.log 2 b + 1 = Nat.log 2 (rightChild b) := hlogR.symm
        _ ≤ ∑ i ∈ q.buckets ∩ S, Nat.log 2 i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  omega

/-- `singlePassCompressAux` never increases `depthPotential`, and strictly decreases it when
at least one merge occurs. -/
theorem depthPotential_singlePassCompressAux (lim : ℕ) :
    ∀ m (q : QTree σ),
      (singlePassCompressAux lim m q).1.depthPotential ≤ q.depthPotential ∧
      ((singlePassCompressAux lim m q).2 = true →
        (singlePassCompressAux lim m q).1.depthPotential < q.depthPotential)
  | 0, _ => ⟨le_refl _, fun h ↦ Bool.noConfusion h⟩
  | m + 1, q => by
    simp only [singlePassCompressAux]
    split_ifs with hcond
    · have hlt := depthPotential_mergeAt_lt ⟨by omega, hcond.1⟩ hcond.2.1
      have hrec := (depthPotential_singlePassCompressAux lim m (q.mergeAt (m + 1))).1
      exact ⟨le_trans hrec hlt.le, fun _ ↦ lt_of_le_of_lt hrec hlt⟩
    · exact depthPotential_singlePassCompressAux lim m q

/-- If `singlePassCompress` performs at least one merge, `depthPotential` strictly decreases. -/
theorem depthPotential_singlePassCompress_lt {lim : ℕ} {q : QTree σ}
    (h : (singlePassCompress lim q).2 = true) :
    (singlePassCompress lim q).1.depthPotential < q.depthPotential :=
  (depthPotential_singlePassCompressAux lim (σ - 1) q).2 h

/-- **Algorithm 2** (`alg:iterativeCompress`, L525–535): repeatedly runs `singlePassCompress`
until a pass performs no merges, returning `(q', numPasses)`. Termination is guaranteed by
the strict decrease of `depthPotential`. -/
@[expose] def iterativeCompressAux (lim : ℕ) (q : QTree σ) : QTree σ × ℕ :=
  let res := singlePassCompress lim q
  if h : res.2 = true then
    let recRes := iterativeCompressAux lim res.1
    (recRes.1, recRes.2 + 1)
  else
    (res.1, 1)
termination_by q.depthPotential
decreasing_by exact depthPotential_singlePassCompress_lt h

/-- Iterative compression of `q` with parameter `k` (`Algorithm 2`, `alg:iterativeCompress`). -/
@[expose] def iterativeCompress (k : ℕ) (q : QTree σ) : QTree σ :=
  (iterativeCompressAux (q.totalCount / k) q).1

/-- Number of `Compress` passes executed by `IterativeCompress` on `q` with parameter `k`. -/
@[expose] def iterativeCompressSteps (k : ℕ) (q : QTree σ) : ℕ :=
  (iterativeCompressAux (q.totalCount / k) q).2

/-- Q-Digest merge (`Definition 4`, `def:qmerge`) implemented with `IterativeCompress`. -/
@[expose] def qMergeIter (k : ℕ) (q₁ q₂ : QTree σ) : QTree σ :=
  iterativeCompress k (q₁.add q₂)

/-- `iterativeCompressAux` preserves the total count `n`. -/
theorem totalCount_iterativeCompressAux (lim : ℕ) (q : QTree σ) :
    (iterativeCompressAux lim q).1.totalCount = q.totalCount := by
  induction hpot : q.depthPotential using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    rw [iterativeCompressAux]
    split_ifs with h
    · have hlt : (singlePassCompress lim q).1.depthPotential < p :=
        hpot ▸ depthPotential_singlePassCompress_lt h
      rw [ih _ hlt (singlePassCompress lim q).1 rfl, totalCount_singlePassCompress]
    · exact totalCount_singlePassCompress lim q

/-- `iterativeCompress` preserves the total count `n`. -/
theorem totalCount_iterativeCompress (k : ℕ) (q : QTree σ) :
    (iterativeCompress k q).totalCount = q.totalCount :=
  totalCount_iterativeCompressAux _ q

/-- `iterativeCompressAux` preserves an upper bound `lim` on all internal nodes. -/
theorem count_le_iterativeCompressAux (lim : ℕ) (q : QTree σ)
    (h1 : ∀ i, IsInternal σ i → q.count i ≤ lim) :
    ∀ i, IsInternal σ i → (iterativeCompressAux lim q).1.count i ≤ lim := by
  induction hpot : q.depthPotential using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    intro i hi
    rw [iterativeCompressAux]
    split_ifs with h
    · have hlt : (singlePassCompress lim q).1.depthPotential < p :=
        hpot ▸ depthPotential_singlePassCompress_lt h
      exact ih _ hlt (singlePassCompress lim q).1
        (count_le_singlePassCompressAux lim (σ - 1) q h1) rfl i hi
    · exact count_le_singlePassCompressAux lim (σ - 1) q h1 i hi

/-- `iterativeCompress` preserves Property 1. -/
theorem satisfiesProp1_iterativeCompress {q : QTree σ} {k : ℕ} (h1 : q.SatisfiesProp1 k) :
    (iterativeCompress k q).SatisfiesProp1 k := by
  rw [satisfiesProp1_iff_forall_internal] at h1 ⊢
  rw [totalCount_iterativeCompress]
  exact count_le_iterativeCompressAux _ q h1

/-- **Theorem 3** (`the:iterCompressCorrectness`, L545–555):
`IterativeCompress` restores Property 2 on all non-root buckets of any `QTree σ`. -/
theorem iterativeCompress_satisfiesProp2 (k : ℕ) (q : QTree σ) :
    (iterativeCompress k q).SatisfiesProp2 k := by
  rw [satisfiesProp2_iff_forall_internal, totalCount_iterativeCompress]
  unfold iterativeCompress
  generalize hlim : q.totalCount / k = lim
  clear hlim
  induction hpot : q.depthPotential using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    rw [iterativeCompressAux]
    split_ifs with h
    · have hlt : (singlePassCompress lim q).1.depthPotential < p :=
        hpot ▸ depthPotential_singlePassCompress_lt h
      exact ih _ hlt (singlePassCompress lim q).1 rfl
    · have hfalse : (singlePassCompress lim q).2 = false := Bool.eq_false_iff.mpr h
      obtain ⟨heq, hall⟩ := singlePassCompress_of_false hfalse
      rw [heq]
      exact hall

/-- If `q` satisfies Property 1, then `iterativeCompress k q` is a valid q-digest. -/
theorem iterativeCompress_isQDigest {q : QTree σ} {k : ℕ} (h1 : q.SatisfiesProp1 k) :
    (iterativeCompress k q).IsQDigest k :=
  ⟨satisfiesProp1_iterativeCompress h1, iterativeCompress_satisfiesProp2 k q⟩

/-- Merging two valid q-digests via `IterativeCompress` (`Definition 4`, `def:qmerge`) produces
a valid q-digest with total count `n₁ + n₂`. -/
theorem qMergeIter_isQDigest {q₁ q₂ : QTree σ} {k : ℕ}
    (h₁ : q₁.IsQDigest k) (h₂ : q₂.IsQDigest k) :
    (qMergeIter k q₁ q₂).IsQDigest k ∧
      (qMergeIter k q₁ q₂).totalCount = q₁.totalCount + q₂.totalCount :=
  ⟨iterativeCompress_isQDigest (satisfiesProp1_add h₁.1 h₂.1),
    (totalCount_iterativeCompress k _).trans (totalCount_add q₁ q₂)⟩

/-- Iteration count bound in terms of `depthPotential`:
`(iterativeCompressAux lim q).2 ≤ q.depthPotential + 1`. -/
theorem iterativeCompressAux_steps_le_potential (lim : ℕ) (q : QTree σ) :
    (iterativeCompressAux lim q).2 ≤ q.depthPotential + 1 := by
  induction hpot : q.depthPotential using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    rw [iterativeCompressAux]
    split_ifs with h
    · have hlt : (singlePassCompress lim q).1.depthPotential < p :=
        hpot ▸ depthPotential_singlePassCompress_lt h
      have hrec := ih _ hlt (singlePassCompress lim q).1 rfl
      dsimp only
      omega
    · omega

/-- **Iteration Complexity Bound** (`sec:compressionIssues`, L538–540):
`IterativeCompress` executes at most `|Q| · ⌊log₂(2σ - 1)⌋ + 1` passes of `Compress`. -/
theorem iterativeCompressSteps_le (k : ℕ) (q : QTree σ) :
    iterativeCompressSteps k q ≤ q.size * Nat.log 2 (2 * σ - 1) + 1 :=
  le_trans (iterativeCompressAux_steps_le_potential _ q)
    (Nat.add_le_add_right (depthPotential_le_size_mul_log q) 1)

/-- If a tree already satisfies Property 2 at threshold `lim`, `singlePassCompress` performs
no merges. -/
theorem singlePassCompress_false_of_prop2 {lim : ℕ} {q : QTree σ}
    (h2 : ∀ b, IsInternal σ b →
      (0 < q.count (leftChild b) ∨ 0 < q.count (rightChild b)) → lim < q.delta b) :
    (singlePassCompress lim q).2 = false := by
  have aux : ∀ m, (singlePassCompressAux lim m q).2 = false := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [singlePassCompressAux]
      split_ifs with hcond
      · have hlt := h2 (m + 1) ⟨by omega, hcond.1⟩ hcond.2.1
        omega
      · exact ih
  exact aux (σ - 1)

/-- **Two-Pass Bound on Frequency Inputs** (`sec:compressionIssues`, L542):
when `IterativeCompress` is run on a leaf frequency distribution `q`, it terminates in at most
`2` passes (the first pass restores Property 2, and the second pass detects no merges). -/
theorem iterativeCompressSteps_of_isLeafOnly {q : QTree σ} (hq : q.IsLeafOnly) (k : ℕ) :
    iterativeCompressSteps k q ≤ 2 := by
  unfold iterativeCompressSteps
  rw [iterativeCompressAux]
  split_ifs with h
  · have hq1 := (fromFrequencies_isQDigest hq k).2
    rw [satisfiesProp2_iff_forall_internal, totalCount_fromFrequencies] at hq1
    have hfalse : (singlePassCompress (q.totalCount / k)
        (singlePassCompress (q.totalCount / k) q).1).2 = false :=
      singlePassCompress_false_of_prop2 hq1
    rw [iterativeCompressAux]
    simp only [hfalse, Bool.false_eq_true, ↓reduceDIte, le_refl]
  · omega

end QTree

/-! ### Example 1 (`sec:compressionIssues`, L303–365) -/

/-- Frequency distribution `S₁` of Example 1 (`σ = 8`, `n₁ = 38`, L306). -/
@[expose] def example1S1 : QTree 8 :=
  QTree.ofList 8 [(8, 1), (9, 2), (10, 3), (11, 4), (12, 6), (13, 6), (14, 7), (15, 9)]

/-- Frequency distribution `S₂` of Example 1 (`σ = 8`, `n₂ = 36`, L307). -/
@[expose] def example1S2 : QTree 8 :=
  QTree.ofList 8 [(8, 8), (9, 7), (10, 6), (11, 5), (12, 4), (13, 3), (14, 2), (15, 1)]

/-- Compressed q-digest `Q₁` of Example 1 (L311). -/
@[expose] def example1Q1 : QTree 8 :=
  QTree.ofList 8 [(4, 3), (5, 7), (12, 6), (13, 6), (14, 7), (15, 9)]

/-- Compressed q-digest `Q₂` of Example 1 (L312). -/
@[expose] def example1Q2 : QTree 8 :=
  QTree.ofList 8 [(6, 7), (7, 3), (8, 8), (9, 7), (10, 6), (11, 5)]

/-- Result of running original single-pass `Compress` on `Q₁ + Q₂` in Example 1 (L315–316). -/
@[expose] def example1Merged : QTree 8 :=
  QTree.ofList 8 [(1, 10), (4, 18), (5, 18), (12, 6), (13, 6), (14, 7), (15, 9)]

/-- Helper: two `QTree σ` values are equal if their counts agree on `1 ≤ i ≤ 2σ - 1`. -/
private theorem qtree_ext_Icc {σ : ℕ} {q₁ q₂ : QTree σ}
    (h : ∀ i ∈ Finset.Icc 1 (2 * σ - 1), q₁.count i = q₂.count i) : q₁ = q₂ := by
  ext i
  by_cases hi : IsNode σ i
  · exact h i (Finset.mem_Icc.mpr hi)
  · rw [q₁.count_eq_zero_of_not_isNode hi, q₂.count_eq_zero_of_not_isNode hi]

/-- `Q₁` and `Q₂` in Example 1 match single-pass compression of `S₁` and `S₂` with `k = 4`,
and both are valid q-digests (`n₁ = 38`, `n₂ = 36`). -/
theorem example1_inputs_valid :
    QTree.fromFrequencies 4 example1S1 = example1Q1 ∧
    QTree.fromFrequencies 4 example1S2 = example1Q2 ∧
    example1Q1.IsQDigest 4 ∧ example1Q2.IsQDigest 4 ∧
    example1Q1.totalCount = 38 ∧ example1Q2.totalCount = 36 := by
  refine ⟨qtree_ext_Icc (by decide), qtree_ext_Icc (by decide),
    by decide, by decide, by decide, by decide⟩

/-- Running original single-pass `Compress` on `Q₁ + Q₂` produces `example1Merged`, which
violates Property 2 at node `15` (`∇(15) = 16 ≤ 18 = ⌊74 / 4⌋`) (L315–328). -/
theorem example1_singlePass_violates_prop2 :
    (QTree.singlePassCompress ((example1Q1.add example1Q2).totalCount / 4)
      (example1Q1.add example1Q2)).1 = example1Merged ∧
    example1Merged.totalCount = 74 ∧
    example1Merged.nabla 15 = 16 ∧
    ¬ example1Merged.IsQDigest 4 := by
  refine ⟨qtree_ext_Icc (by decide), by decide, by decide, by decide⟩

/-- **Example 1 Impossibility** (L330–342): there is *no* compression parameter `k : ℕ`
for which `example1Merged` satisfies both q-digest properties (node `4` requires
`18 ≤ ⌊74 / k⌋`, while node `13` requires `⌊74 / k⌋ < 12`). -/
theorem example1_not_isQDigest_forall_k (k : ℕ) : ¬ example1Merged.IsQDigest k := by
  rintro ⟨h1, h2⟩
  have htot : example1Merged.totalCount = 74 := by decide
  have h4_mem : 4 ∈ example1Merged.buckets := by decide
  have h13_mem : 13 ∈ example1Merged.buckets := by decide
  have h4_cnt : example1Merged.count 4 = 18 := by decide
  have h13_nab : example1Merged.nabla 13 = 12 := by decide
  have hle : 18 ≤ 74 / k := by
    have := h1 4 h4_mem (by decide)
    rwa [h4_cnt, htot] at this
  have hlt : 74 / k < 12 := by
    have := h2 13 h13_mem (by decide)
    rwa [h13_nab, htot] at this
  omega

/-- The sum `Q₁ + Q₂` in Example 1 violates the construction invariant (L301). -/
theorem example1_sum_not_constructionInvariant :
    ¬ (example1Q1.add example1Q2).ConstructionInvariant := by
  decide

/-- Both `RecursiveCompress` and `IterativeCompress` restore a valid q-digest on `Q₁ + Q₂`
from Example 1. -/
theorem example1_fixed_by_new_algorithms :
    (QTree.qMergeRec 4 example1Q1 example1Q2).IsQDigest 4 ∧
    (QTree.qMergeIter 4 example1Q1 example1Q2).IsQDigest 4 :=
  ⟨(QTree.qMergeRec_isQDigest (by decide) (by decide)).1,
   (QTree.qMergeIter_isQDigest (by decide) (by decide)).1⟩

end Papers.arxiv_2401_10118
