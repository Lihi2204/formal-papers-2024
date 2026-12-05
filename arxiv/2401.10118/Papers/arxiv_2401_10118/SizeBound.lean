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

public import Papers.arxiv_2401_10118.Compression

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Q-Digest Size Bounds and Extensions (`arXiv:2401.10118`, Sections 3, 6.3, 7.1)

This module formalizes Section 3 (`sec:sizeBoundIssues`) and structural results from Sections 2.2.1,
6.3 (`sec:cumulativeDigests`), and 7.1.1 (`subs:digestRecompression`) of Alessandro Scala,
*Techniques for Authenticating Quantile Digests* (`arXiv:2401.10118`).

## Main definitions

- `Papers.arxiv_2401_10118.counterexampleSum3n` (`fig:qdigestSummationBigger3n`): valid q-digest
  with `σ = 4, k = 2, n = 8` whose `∑_{b ∈ Q} ∇_Q(b) = 25 > 24 = 3n`.
- `Papers.arxiv_2401_10118.counterexampleSize3k` (`fig:qdigestNumberNodesBigger3k`): valid
  q-digest with `σ = 64, k = 4, n = 22` and `|Q| = 13 > 12 = 3k`.
- `Papers.arxiv_2401_10118.cumulativeDigestRec`, `cumulativeDigestIter` (`sec:cumulativeDigests`):
  recursively merged cumulative q-digest sequence `Q^c_i = Q^c_{i-1} ⊕ Q_i`.

## Main results

- `Papers.arxiv_2401_10118.counterexampleSum3n_spec` & `exists_sum_nabla_gt_three_mul`:
  refutation of Inequality `eq:upperBoundPaper` (`∑_{b ∈ Q} ∇_Q(b) ≤ 3n`).
- `Papers.arxiv_2401_10118.counterexampleSize3k_spec` & `shrivastava_size_bound_false`:
  refutation of the original Shrivastava et al. size bound Lemma (`|Q| < 3k`).
- `Papers.arxiv_2401_10118.QTree.sum_nabla_le_four_mul` (`eq:newBound4n`):
  `∑_{b ∈ Q} ∇_Q(b) ≤ 4n`.
- `Papers.arxiv_2401_10118.QTree.size_le_four_mul_add_one` (**Theorem 4**, `the:sizeBound`):
  every valid q-digest with `k ≥ 1` has `|Q| ≤ 4k + 1` (and sharply `|Q| ≤ 4k`).
- `Papers.arxiv_2401_10118.QTree.size_le_two_mul_add_one_of_constructionInvariant`
  (**Corollary 2**, L668–676): under the construction invariant, `|Q| ≤ 2k + 1` (sharply `≤ 2k`).
- `Papers.arxiv_2401_10118.QTree.iterativeCompressSteps_add_le_pow`: `O(k log σ)` iteration
  bound for `IterativeCompress` on `Q₁ + Q₂` (Section 2.2.1, L538–540).
- `Papers.arxiv_2401_10118.QTree.recompress_rec_isQDigest_of_le` &
  `QTree.recompress_prop1_fails_of_gt` (`subs:digestRecompression`, L980–986).
- `Papers.arxiv_2401_10118.cumulativeDigestRec_isQDigest` (`sec:cumulativeDigests`, L957–967).
-/

public section

namespace Papers.arxiv_2401_10118

/-! ### Refutation of Shrivastava et al. Inequality (`eq:upperBoundPaper`) and Size Bound -/

/-- Counterexample q-digest for `fig:qdigestSummationBigger3n` (L609–617):
`σ = 4, k = 2, n = 8`, buckets `{(1,1), (2,4), (3,1), (4,1), (5,1)}`. -/
@[expose] def counterexampleSum3n : QTree 4 :=
  QTree.ofList 4 [(1, 1), (2, 4), (3, 1), (4, 1), (5, 1)]

/-- Verification of `fig:qdigestSummationBigger3n` (L609–617): `counterexampleSum3n` is a valid
q-digest with `k = 2, n = 8`, yet `∑_{b ∈ Q} ∇_Q(b) = 25 > 24 = 3n`. -/
theorem counterexampleSum3n_spec :
    counterexampleSum3n.IsQDigest 2 ∧
    counterexampleSum3n.totalCount = 8 ∧
    (∑ b ∈ counterexampleSum3n.buckets, counterexampleSum3n.nabla b) = 25 ∧
    3 * counterexampleSum3n.totalCount <
      ∑ b ∈ counterexampleSum3n.buckets, counterexampleSum3n.nabla b := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Refutation of Inequality `eq:upperBoundPaper` (L581): there exists a valid q-digest with
`∑_{b ∈ Q} ∇_Q(b) > 3n`. -/
theorem exists_sum_nabla_gt_three_mul :
    ∃ (σ k : ℕ) (q : QTree σ), 0 < k ∧ q.IsQDigest k ∧
      3 * q.totalCount < ∑ b ∈ q.buckets, q.nabla b :=
  ⟨4, 2, counterexampleSum3n, by decide, counterexampleSum3n_spec.1, counterexampleSum3n_spec.2.2.2⟩

/-- Counterexample q-digest for `fig:qdigestNumberNodesBigger3k` (L619–626):
`σ = 64, k = 4, n = 22`, with `13 > 12 = 3k` buckets. -/
@[expose] def counterexampleSize3k : QTree 64 where
  count
    | 1 | 3 | 4 | 5 | 9 | 16 | 17 | 33 | 64 | 65 => 1
    | 2 | 8 | 32 => 4
    | _ => 0
  support_subset i hi := by
    match i with
    | 1 | 2 | 3 | 4 | 5 | 8 | 9 | 16 | 17 | 32 | 33 | 64 | 65 => exact ⟨by decide, by decide⟩
    | 0 | 6 | 7 | 10 | 11 | 12 | 13 | 14 | 15 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26
    | 27 | 28 | 29 | 30 | 31 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46
    | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63
    | n + 66 => exact absurd rfl hi

private theorem counterexampleSize3k_buckets :
    counterexampleSize3k.buckets = {1, 2, 3, 4, 5, 8, 9, 16, 17, 32, 33, 64, 65} := by
  ext i
  rw [QTree.mem_buckets_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  match i with
  | 1 | 2 | 3 | 4 | 5 | 8 | 9 | 16 | 17 | 32 | 33 | 64 | 65 => decide
  | 0 | 6 | 7 | 10 | 11 | 12 | 13 | 14 | 15 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26
  | 27 | 28 | 29 | 30 | 31 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46
  | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63
  | n + 66 => simp [counterexampleSize3k]

/-- Verification of `fig:qdigestNumberNodesBigger3k` (L619–626): `counterexampleSize3k` is a
valid q-digest with `σ = 64, k = 4, n = 22`, `⌊n/k⌋ = 5`, and `|Q| = 13 > 12 = 3k`. -/
theorem counterexampleSize3k_spec :
    counterexampleSize3k.IsQDigest 4 ∧
    counterexampleSize3k.totalCount = 22 ∧
    counterexampleSize3k.size = 13 ∧
    3 * 4 < counterexampleSize3k.size := by
  have htot : counterexampleSize3k.totalCount = 22 := by
    rw [QTree.totalCount_eq_sum_buckets, counterexampleSize3k_buckets]
    decide
  have hsz : counterexampleSize3k.size = 13 := by
    rw [QTree.size_eq_card_buckets, counterexampleSize3k_buckets]
    decide
  refine ⟨⟨?_, ?_⟩, htot, hsz, by omega⟩
  · intro b hb _
    rw [counterexampleSize3k_buckets] at hb
    rw [htot]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · intro b hb hne
    rw [counterexampleSize3k_buckets] at hb
    rw [htot]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    all_goals decide

/-- Refutation of the recalled Shrivastava et al. Size Bound Lemma (`|Q| < 3k`, L563–565 &
L605): not every valid q-digest with compression parameter `k > 0` satisfies `|Q| < 3k`. -/
theorem shrivastava_size_bound_false :
    ¬ (∀ (σ k : ℕ) (q : QTree σ), 0 < k → q.IsQDigest k → q.size < 3 * k) := by
  intro h
  have hlt := h 64 4 counterexampleSize3k (by decide) counterexampleSize3k_spec.1
  have hgt := counterexampleSize3k_spec.2.2.2
  omega

namespace QTree

variable {σ : ℕ}

/-! ### Upper and lower bounds on `∑ ∇_Q(v)` -/

/-- The sum of `q.count (sibling b)` over all non-root buckets is at most `q.totalCount`. -/
theorem sum_count_sibling_nonroot_le (q : QTree σ) :
    ∑ b ∈ q.buckets.erase 1, q.count (sibling b) ≤ q.totalCount := by
  have hinj : Set.InjOn sibling (q.buckets.erase 1 : Set ℕ) := by
    intro a ha b hb hEq
    have ha' : a ∈ q.buckets ∧ a ≠ 1 := by
      have := Finset.mem_erase.mp ha; exact ⟨this.2, this.1⟩
    have hb' : b ∈ q.buckets ∧ b ≠ 1 := by
      have := Finset.mem_erase.mp hb; exact ⟨this.2, this.1⟩
    have ha2 : 2 ≤ a := by have := (q.isNode_of_mem_buckets ha'.1).1; omega
    have hb2 : 2 ≤ b := by have := (q.isNode_of_mem_buckets hb'.1).1; omega
    have := congrArg sibling hEq
    rwa [sibling_sibling ha2, sibling_sibling hb2] at this
  have hsub : (q.buckets.erase 1).image sibling ⊆ Finset.Icc 1 (2 * σ - 1) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨b, hb, rfl⟩
    have hb' := Finset.mem_erase.mp hb
    exact Finset.mem_Icc.mpr (isNode_sibling (q.isNode_of_mem_buckets hb'.2) hb'.1)
  calc ∑ b ∈ q.buckets.erase 1, q.count (sibling b)
      = ∑ u ∈ (q.buckets.erase 1).image sibling, q.count u :=
        (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
    _ ≤ ∑ u ∈ Finset.Icc 1 (2 * σ - 1), q.count u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
    _ = q.totalCount := rfl

/-- The sum of `q.count (parent b)` over all non-root buckets is at most `2 * q.totalCount`
(each parent node appears at most twice: once for its left child and once for its right child). -/
theorem sum_count_parent_nonroot_le (q : QTree σ) :
    ∑ b ∈ q.buckets.erase 1, q.count (parent b) ≤ 2 * q.totalCount := by
  let S := q.buckets.erase 1
  let Seven := S.filter (fun b ↦ b % 2 = 0)
  let Sodd := S.filter (fun b ↦ b % 2 ≠ 0)
  have hunion : Seven ∪ Sodd = S := by
    ext b
    simp only [Seven, Sodd, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint Seven Sodd := by
    rw [Finset.disjoint_left]
    intro b hbE hbO
    simp only [Seven, Sodd, Finset.mem_filter] at hbE hbO
    exact hbO.2 hbE.2
  have hsplit :
      ∑ b ∈ S, q.count (parent b) =
        (∑ b ∈ Seven, q.count (parent b)) + ∑ b ∈ Sodd, q.count (parent b) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hsub (T : Finset ℕ) (hTS : T ⊆ S) : T.image parent ⊆ Finset.Icc 1 (2 * σ - 1) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨b, hb, rfl⟩
    have hb' := Finset.mem_erase.mp (hTS hb)
    have hpar := isInternal_parent (q.isNode_of_mem_buckets hb'.2) hb'.1
    exact Finset.mem_Icc.mpr ⟨hpar.1, by rcases hpar with ⟨h1, h2⟩; omega⟩
  have heven : ∑ b ∈ Seven, q.count (parent b) ≤ q.totalCount := by
    have hinj : Set.InjOn parent (Seven : Set ℕ) := by
      intro a ha b hb hEq
      simp only [Seven, Finset.mem_coe, Finset.mem_filter] at ha hb
      simp only [parent_eq] at hEq
      omega
    calc ∑ b ∈ Seven, q.count (parent b)
        = ∑ u ∈ Seven.image parent, q.count u :=
          (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
      _ ≤ ∑ u ∈ Finset.Icc 1 (2 * σ - 1), q.count u :=
          Finset.sum_le_sum_of_subset_of_nonneg (hsub Seven (Finset.filter_subset _ _))
            (fun _ _ _ ↦ Nat.zero_le _)
      _ = q.totalCount := rfl
  have hodd : ∑ b ∈ Sodd, q.count (parent b) ≤ q.totalCount := by
    have hinj : Set.InjOn parent (Sodd : Set ℕ) := by
      intro a ha b hb hEq
      simp only [Sodd, Finset.mem_coe, Finset.mem_filter] at ha hb
      simp only [parent_eq] at hEq
      omega
    calc ∑ b ∈ Sodd, q.count (parent b)
        = ∑ u ∈ Sodd.image parent, q.count u :=
          (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
      _ ≤ ∑ u ∈ Finset.Icc 1 (2 * σ - 1), q.count u :=
          Finset.sum_le_sum_of_subset_of_nonneg (hsub Sodd (Finset.filter_subset _ _))
            (fun _ _ _ ↦ Nat.zero_le _)
      _ = q.totalCount := rfl
  change ∑ b ∈ S, q.count (parent b) ≤ 2 * q.totalCount
  omega

/-- **Inequality `eq:newBound4n`** (L649–654):
`∑_{v ∈ Q \ {root}} ∇_Q(v) ≤ ∑_{v ∈ Q} ∇_Q(v) ≤ 4n`. -/
theorem sum_nabla_le_four_mul (q : QTree σ) :
    ∑ b ∈ q.buckets, q.nabla b ≤ 4 * q.totalCount := by
  have hnonroot :
      ∑ b ∈ q.buckets.erase 1, q.nabla b =
        (∑ b ∈ q.buckets.erase 1, q.count b) +
        (∑ b ∈ q.buckets.erase 1, q.count (parent b)) +
        (∑ b ∈ q.buckets.erase 1, q.count (sibling b)) := by
    have hcongr :
        ∑ b ∈ q.buckets.erase 1, q.nabla b =
          ∑ b ∈ q.buckets.erase 1, (q.count b + q.count (parent b) + q.count (sibling b)) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      exact q.nabla_of_ne_one (Finset.mem_erase.mp hb).1
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hpart_self :
      (if 1 ∈ q.buckets then q.count 1 else 0) + ∑ b ∈ q.buckets.erase 1, q.count b =
        q.totalCount := by
    rw [totalCount_eq_sum_buckets]
    split_ifs with h1
    · exact Finset.add_sum_erase q.buckets q.count h1
    · rw [zero_add, Finset.erase_eq_of_notMem h1]
  have hpart_nabla :
      ∑ b ∈ q.buckets, q.nabla b =
        (if 1 ∈ q.buckets then q.count 1 else 0) + ∑ b ∈ q.buckets.erase 1, q.nabla b := by
    split_ifs with h1
    · rw [← q.nabla_one]
      exact (Finset.add_sum_erase q.buckets q.nabla h1).symm
    · rw [zero_add, Finset.erase_eq_of_notMem h1]
  have hsib := q.sum_count_sibling_nonroot_le
  have hpar := q.sum_count_parent_nonroot_le
  omega

/-- Upper bound `∑_{v ∈ Q \ {root}} ∇_Q(v) ≤ 4n` (L649–654). -/
theorem sum_nabla_nonroot_le_four_mul (q : QTree σ) :
    ∑ b ∈ q.buckets.erase 1, q.nabla b ≤ 4 * q.totalCount := by
  have hle : ∑ b ∈ q.buckets.erase 1, q.nabla b ≤ ∑ b ∈ q.buckets, q.nabla b :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 1 q.buckets)
      (fun _ _ _ ↦ Nat.zero_le _)
  exact le_trans hle q.sum_nabla_le_four_mul

/-- Under the construction invariant (`eq:constructionInvariant`), no bucket has a bucket parent,
so `∑_{v ∈ Q \ {root}} ∇_Q(v) ≤ 2n` (L672). -/
theorem sum_nabla_nonroot_le_two_mul_of_constructionInvariant {q : QTree σ}
    (hinv : q.ConstructionInvariant) :
    ∑ b ∈ q.buckets.erase 1, q.nabla b ≤ 2 * q.totalCount := by
  have hcongr :
      ∑ b ∈ q.buckets.erase 1, q.nabla b =
        ∑ b ∈ q.buckets.erase 1, (q.count b + q.count (sibling b)) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb' := Finset.mem_erase.mp hb
    rw [q.nabla_of_ne_one hb'.1, count_parent_eq_zero_of_constructionInvariant hinv hb'.2, add_zero]
  rw [hcongr, Finset.sum_add_distrib]
  have hself : ∑ b ∈ q.buckets.erase 1, q.count b ≤ q.totalCount := by
    rw [totalCount_eq_sum_buckets]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 1 q.buckets)
      (fun _ _ _ ↦ Nat.zero_le _)
  have hsib := q.sum_count_sibling_nonroot_le
  omega

/-- Lower bound (`eq:newBoundInequality`, L635–645): under Property 2 and `k > 0`,
`(|Q \ {root}|) · (n + 1) ≤ k · ∑_{v ∈ Q \ {root}} ∇_Q(v)`. -/
theorem card_nonroot_mul_le_sum_nabla {q : QTree σ} {k : ℕ}
    (h2 : q.SatisfiesProp2 k) (hk : 0 < k) :
    (q.buckets.erase 1).card * (q.totalCount + 1) ≤
      k * ∑ b ∈ q.buckets.erase 1, q.nabla b := by
  rw [Finset.mul_sum]
  calc (q.buckets.erase 1).card * (q.totalCount + 1)
      = ∑ _b ∈ q.buckets.erase 1, (q.totalCount + 1) := by simp
    _ ≤ ∑ b ∈ q.buckets.erase 1, k * q.nabla b := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        have hb' := Finset.mem_erase.mp hb
        have hgt : q.totalCount / k < q.nabla b := h2 b hb'.2 hb'.1
        have hmod : q.totalCount = k * (q.totalCount / k) + q.totalCount % k :=
          (Nat.div_add_mod q.totalCount k).symm
        have hrem : q.totalCount % k < k := Nat.mod_lt q.totalCount hk
        have hmul : k * (q.totalCount / k + 1) ≤ k * q.nabla b :=
          Nat.mul_le_mul_left k hgt
        rw [Nat.mul_add, mul_one] at hmul
        omega

/-! ### Theorem 4 (`the:sizeBound`) and Corollary 2 -/

/-- General size bound template: if `∑_{v ∈ Q \ {root}} ∇_Q(v) ≤ C · n`, Property 2 holds,
and `k > 0`, then `|Q| ≤ C · k` (when `1 ≤ C`). -/
private theorem size_le_of_sum_nabla_le {q : QTree σ} {k C : ℕ}
    (h2 : q.SatisfiesProp2 k) (hk : 0 < k) (hC : 1 ≤ C)
    (hsum : ∑ b ∈ q.buckets.erase 1, q.nabla b ≤ C * q.totalCount) :
    q.size ≤ C * k := by
  have hcard_le : q.size ≤ (q.buckets.erase 1).card + 1 := by
    unfold size
    by_cases h1 : 1 ∈ q.buckets
    · have := Finset.card_erase_add_one h1
      omega
    · rw [Finset.erase_eq_of_notMem h1]
      omega
  rcases Nat.eq_zero_or_pos (q.buckets.erase 1).card with h0 | hpos
  · have : 1 ≤ C * k := Nat.one_le_iff_ne_zero.mpr (by nlinarith)
    omega
  · obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    have hnpos : 0 < q.totalCount :=
      q.totalCount_pos_of_mem_buckets (Finset.mem_erase.mp hb).2
    have hlo := card_nonroot_mul_le_sum_nabla h2 hk
    have hhi : k * ∑ b ∈ q.buckets.erase 1, q.nabla b ≤ C * k * q.totalCount := by
      calc k * ∑ b ∈ q.buckets.erase 1, q.nabla b
          ≤ k * (C * q.totalCount) := Nat.mul_le_mul_left k hsum
        _ = C * k * q.totalCount := by ring
    have hstrict : (q.buckets.erase 1).card * q.totalCount < C * k * q.totalCount := by
      have : (q.buckets.erase 1).card * (q.totalCount + 1) =
          (q.buckets.erase 1).card * q.totalCount + (q.buckets.erase 1).card := by ring
      omega
    have hlt : (q.buckets.erase 1).card < C * k := Nat.lt_of_mul_lt_mul_right hstrict
    omega

/-- Sharp form of **Theorem 4**: every valid q-digest with `k ≥ 1` has `|Q| ≤ 4k`. -/
theorem size_le_four_mul {q : QTree σ} {k : ℕ} (hk : 0 < k) (hq : q.IsQDigest k) :
    q.size ≤ 4 * k :=
  size_le_of_sum_nabla_le hq.2 hk (by decide) q.sum_nabla_nonroot_le_four_mul

/-- **Theorem 4** (`the:sizeBound`, L630–666):
every q-digest `Q` with compression parameter `k ≥ 1` has size `|Q| ≤ 4k + 1`. -/
theorem size_le_four_mul_add_one {q : QTree σ} {k : ℕ} (hk : 0 < k) (hq : q.IsQDigest k) :
    q.size ≤ 4 * k + 1 :=
  le_trans (size_le_four_mul hk hq) (Nat.le_succ _)

/-- Sharp form of **Corollary 2**: under the construction invariant, `|Q| ≤ 2k`. -/
theorem size_le_two_mul_of_constructionInvariant {q : QTree σ} {k : ℕ}
    (hk : 0 < k) (hq : q.IsQDigest k) (hinv : q.ConstructionInvariant) :
    q.size ≤ 2 * k :=
  size_le_of_sum_nabla_le hq.2 hk (by decide)
    (sum_nabla_nonroot_le_two_mul_of_constructionInvariant hinv)

/-- **Corollary 2** (L668–676):
if the construction invariant holds for a q-digest `Q` with parameter `k ≥ 1`, then
`|Q| ≤ 2k + 1`. -/
theorem size_le_two_mul_add_one_of_constructionInvariant {q : QTree σ} {k : ℕ}
    (hk : 0 < k) (hq : q.IsQDigest k) (hinv : q.ConstructionInvariant) :
    q.size ≤ 2 * k + 1 :=
  le_trans (size_le_two_mul_of_constructionInvariant hk hq hinv) (Nat.le_succ _)

/-! ### `O(k log σ)` Iteration Bound for `IterativeCompress` on `Q₁ + Q₂` (L538–540) -/

/-- For a power-of-two domain `σ = 2^h`, `⌊log₂(2σ - 1)⌋ = h`. -/
theorem log_two_mul_pow_sub_one (h : ℕ) : Nat.log 2 (2 * 2 ^ h - 1) = h := by
  have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
  refine le_antisymm ?_ ?_
  · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ']; omega))
  · exact Nat.le_log_of_pow_le (by decide) (by omega)

/-- **Merge Iteration Complexity** (`sec:compressionIssues`, L538–540):
when `IterativeCompress` is applied to `Q₁ + Q₂` for two valid q-digests with `k ≥ 1`,
it terminates in at most `8k · ⌊log₂(2σ - 1)⌋ + 1` passes. -/
theorem iterativeCompressSteps_add_le {q₁ q₂ : QTree σ} {k : ℕ}
    (hk : 0 < k) (h₁ : q₁.IsQDigest k) (h₂ : q₂.IsQDigest k) :
    iterativeCompressSteps k (q₁.add q₂) ≤ 8 * k * Nat.log 2 (2 * σ - 1) + 1 := by
  have hsz : (q₁.add q₂).size ≤ 8 * k := by
    calc (q₁.add q₂).size ≤ q₁.size + q₂.size := size_add_le q₁ q₂
      _ ≤ 4 * k + 4 * k := Nat.add_le_add (size_le_four_mul hk h₁) (size_le_four_mul hk h₂)
      _ = 8 * k := by ring
  calc iterativeCompressSteps k (q₁.add q₂)
      ≤ (q₁.add q₂).size * Nat.log 2 (2 * σ - 1) + 1 := iterativeCompressSteps_le k (q₁.add q₂)
    _ ≤ 8 * k * Nat.log 2 (2 * σ - 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hsz) 1

/-- Power-of-two specialization: for `σ = 2^h`, `IterativeCompress` on `Q₁ + Q₂` executes at
most `8kh + 1 = O(k log σ)` passes. -/
theorem iterativeCompressSteps_add_le_pow {h k : ℕ} {q₁ q₂ : QTree (2 ^ h)}
    (hk : 0 < k) (h₁ : q₁.IsQDigest k) (h₂ : q₂.IsQDigest k) :
    iterativeCompressSteps k (q₁.add q₂) ≤ 8 * k * h + 1 := by
  simpa [log_two_mul_pow_sub_one] using iterativeCompressSteps_add_le hk h₁ h₂

/-! ### Recompression (`subs:digestRecompression`, L980–986) -/

/-- Decreasing the compression parameter (`0 < k' ≤ k`) preserves Property 1 (`L985`), because
`⌊n / k⌋ ≤ ⌊n / k'⌋`. -/
theorem satisfiesProp1_of_le {q : QTree σ} {k k' : ℕ}
    (h1 : q.SatisfiesProp1 k) (hk' : 0 < k') (hle : k' ≤ k) :
    q.SatisfiesProp1 k' := by
  intro b hb hlt
  exact le_trans (h1 b hb hlt) (Nat.div_le_div_left hle hk')

/-- Recompressing a valid q-digest with a smaller compression parameter `0 < k' ≤ k` using
`RecursiveCompress` yields a valid q-digest with parameter `k'` (L985). -/
theorem recompress_rec_isQDigest_of_le {q : QTree σ} {k k' : ℕ}
    (hq : q.IsQDigest k) (hk' : 0 < k') (hle : k' ≤ k) :
    (recursiveCompress k' q).IsQDigest k' :=
  recursiveCompress_isQDigest (satisfiesProp1_of_le hq.1 hk' hle)

/-- Recompressing a valid q-digest with a smaller compression parameter `0 < k' ≤ k` using
`IterativeCompress` yields a valid q-digest with parameter `k'` (L985). -/
theorem recompress_iter_isQDigest_of_le {q : QTree σ} {k k' : ℕ}
    (hq : q.IsQDigest k) (hk' : 0 < k') (hle : k' ≤ k) :
    (iterativeCompress k' q).IsQDigest k' :=
  iterativeCompress_isQDigest (satisfiesProp1_of_le hq.1 hk' hle)

/-- Increasing the compression parameter (`k' > k`) can invalidate Property 1 (L983):
`counterexampleSum3n` is a valid q-digest for `k = 2`, but fails Property 1 for `k' = 3`
(`count 2 = 4 > 2 = ⌊8 / 3⌋`). -/
theorem recompress_prop1_fails_of_gt :
    counterexampleSum3n.IsQDigest 2 ∧ ¬ counterexampleSum3n.SatisfiesProp1 3 := by
  exact ⟨by decide, by decide⟩

end QTree

/-! ### Cumulative Digests (`sec:cumulativeDigests`, L957–967) -/

/-- Cumulative q-digest sequence `Q^c_0 = Q_0`, `Q^c_{i+1} = Q^c_i ⊕ Q_{i+1}` built using
`RecursiveCompress` (`sec:cumulativeDigests`, L960–966). -/
@[expose] def cumulativeDigestRec {σ : ℕ} (k : ℕ) (seq : ℕ → QTree σ) : ℕ → QTree σ
  | 0 => seq 0
  | i + 1 => QTree.qMergeRec k (cumulativeDigestRec k seq i) (seq (i + 1))

/-- Cumulative q-digest sequence `Q^c_0 = Q_0`, `Q^c_{i+1} = Q^c_i ⊕ Q_{i+1}` built using
`IterativeCompress` (`sec:cumulativeDigests`, L960–966). -/
@[expose] def cumulativeDigestIter {σ : ℕ} (k : ℕ) (seq : ℕ → QTree σ) : ℕ → QTree σ
  | 0 => seq 0
  | i + 1 => QTree.qMergeIter k (cumulativeDigestIter k seq i) (seq (i + 1))

/-- Every prefix `Q^c_i` of a cumulative digest (via `RecursiveCompress`) of valid q-digests is
a valid q-digest with total count `∑_{j ≤ i} n_{Q_j}` and size `≤ 4k + 1`. -/
theorem cumulativeDigestRec_isQDigest {σ k : ℕ} (hk : 0 < k) {seq : ℕ → QTree σ}
    (hseq : ∀ j, (seq j).IsQDigest k) (i : ℕ) :
    (cumulativeDigestRec k seq i).IsQDigest k ∧
    (cumulativeDigestRec k seq i).totalCount = ∑ j ∈ Finset.range (i + 1), (seq j).totalCount ∧
    (cumulativeDigestRec k seq i).size ≤ 4 * k + 1 := by
  induction i with
  | zero =>
    refine ⟨hseq 0, by simp [cumulativeDigestRec], QTree.size_le_four_mul_add_one hk (hseq 0)⟩
  | succ i ih =>
    have hmerge := QTree.qMergeRec_isQDigest ih.1 (hseq (i + 1))
    refine ⟨hmerge.1, ?_, QTree.size_le_four_mul_add_one hk hmerge.1⟩
    rw [cumulativeDigestRec, hmerge.2, ih.2.1, ← Finset.sum_range_succ]

/-- Every prefix `Q^c_i` of a cumulative digest (via `IterativeCompress`) of valid q-digests is
a valid q-digest with total count `∑_{j ≤ i} n_{Q_j}` and size `≤ 4k + 1`. -/
theorem cumulativeDigestIter_isQDigest {σ k : ℕ} (hk : 0 < k) {seq : ℕ → QTree σ}
    (hseq : ∀ j, (seq j).IsQDigest k) (i : ℕ) :
    (cumulativeDigestIter k seq i).IsQDigest k ∧
    (cumulativeDigestIter k seq i).totalCount = ∑ j ∈ Finset.range (i + 1), (seq j).totalCount ∧
    (cumulativeDigestIter k seq i).size ≤ 4 * k + 1 := by
  induction i with
  | zero =>
    refine ⟨hseq 0, by simp [cumulativeDigestIter], QTree.size_le_four_mul_add_one hk (hseq 0)⟩
  | succ i ih =>
    have hmerge := QTree.qMergeIter_isQDigest ih.1 (hseq (i + 1))
    refine ⟨hmerge.1, ?_, QTree.size_le_four_mul_add_one hk hmerge.1⟩
    rw [cumulativeDigestIter, hmerge.2, ih.2.1, ← Finset.sum_range_succ]

end Papers.arxiv_2401_10118
