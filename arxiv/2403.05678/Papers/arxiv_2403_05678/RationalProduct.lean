module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Allouche, Yining Hu, Claude
   Morin, "Ellipsephic harmonic series revisited", arXiv:2403.05678,
   https://arxiv.org/abs/2403.05678. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2403_05678.DigitSumRemark
public import Papers.arxiv_2403_05678.Reduction

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Reduction Tree, Rational Function $b_w(n)$, Theorem 3, and Main Limit

This file constructs the reduction tree $T$ and the genuine rational function
$b_w \in \mathrm{RatFunc}\,\mathbb{Q}$ from Proposition 1 and iterated applications of Lemma 2,
proving Theorem 3, Remark 1 (base $B = 2$), the
main ellipsephic harmonic series limit Equation `\label{awB}`
($\lim_{k \to \infty} \sum_{n \ge 1,\, a_{w,B}(n) = k} \frac{1}{n} = B^{|w|} \log B$), Farhi's
base-$10$ single-digit theorem, and the binary $a_{1,2} = s_2$ specialization of Allouche, Hu,
and Morin (`arXiv:2403.05678`).

## Main declarations

- `Papers.arxiv_2403_05678.redLeaves`: signed leaves $(\sigma, s, t)$ of the reduction tree $T$.
- `Papers.arxiv_2403_05678.leafLogSum`: signed sum $\sum \sigma L_B(B^s n + t)$ over leaves.
- `Papers.arxiv_2403_05678.bwRatFunc`: rational function $b_w \in \mathrm{RatFunc}\,\mathbb{Q}$.
- `Papers.arxiv_2403_05678.bwRatFunc_eval_pos`,
  `Papers.arxiv_2403_05678.logb_bwRatFunc_eq_leafLogSum`,
  `Papers.arxiv_2403_05678.isBigO_log_bwRatFunc`: positivity, logarithmic evaluation, and
  asymptotic expansion `\label{eq:bworder}`.
- `Papers.arxiv_2403_05678.theorem_general_of_not_isAllZero`,
  `Papers.arxiv_2403_05678.theorem_general_of_isAllZero_singleton`,
  `Papers.arxiv_2403_05678.theorem_general_of_isAllZero_pos`,
  `Papers.arxiv_2403_05678.theorem_general`,
  `Papers.arxiv_2403_05678.theorem_general_binary`: Theorem 3 and
  Remark 1.
- `Papers.arxiv_2403_05678.tendsto_blockHarmonicSum`,
  `Papers.arxiv_2403_05678.tendsto_tsum_inv_of_blockCount_eq`: main theorem Equation
  `\label{awB}`.
- `Papers.arxiv_2403_05678.tendsto_blockHarmonicSum_farhi`,
  `Papers.arxiv_2403_05678.blockCount_two_one_eq_digitSum`,
  `Papers.arxiv_2403_05678.tendsto_blockHarmonicSum_two_one`: Farhi's theorem and the
  binary $a_{1,2} = s_2$ identity.

## Source correspondence

- Theorem 3, `\label{eq:bworder}` (`main.tex`,
  lines 278–323): `redLeaves`, `bwRatFunc`, `isBigO_log_bwRatFunc`, `theorem_general`.
- Remark 1 (`main.tex`, lines 325–328): `theorem_general_binary`.
- Equation `\label{awB}` (`main.tex`, lines 142–144): `tendsto_blockHarmonicSum`,
  `tendsto_tsum_inv_of_blockCount_eq`.
- Farhi's theorem and $a_{1,2} = s_2$ (`main.tex`, lines 120–124, 134–139):
  `tendsto_blockHarmonicSum_farhi`, `blockCount_two_one_eq_digitSum`,
  `tendsto_blockHarmonicSum_two_one`.

## Formalization Notes

- Theorem 3: for $w = 0^p$ with $p \ge 2$ summed over $n \ge 1$, the
  identity $\sum_{n \ge 1,\, a_{w,B}(n) = k} \log_B(b_w(n)) = -1$ holds for all $k \ge 1$ (which
  suffices for `\label{awB}`), whereas at $k = 0$ no positive rational function can satisfy it
  (proved in `Papers/arxiv_2403_05678/Errata.lean`); the leaf-sum identity over $n \ge 0$
  (`tsum_leafLogSum_root`) holds for all $k \ge 0$ and all nonempty words $w$.
-/

public section

namespace Papers.arxiv_2403_05678

section ReductionTree

open Asymptotics Finset Filter
open scoped Topology

/-- Signed leaves `(σ, s, t)` (with `σ ∈ {1, -1}`) of the reduction tree `T` in Theorem 3
(`main.tex` lines 293–303), obtained by iterating Lemma 2 from `(r, b)`. -/
def redLeaves (B : ℕ) (w : List ℕ) : ℕ → List ℕ → List (ℤ × ℕ × ℕ)
  | 0, b => [(1, b.length, wordVal B b)]
  | r + 1, b =>
    if b.take (r + 1) <:+ w then
      redLeaves B w r b.tail ++
        ((List.range B).filter (· ≠ b.headD 0)).flatMap fun j ↦
          (redLeaves B w r (j :: b.tail)).map fun (σ, s, t) ↦ (-σ, s, t)
    else
      redLeaves B w r b

@[simp] lemma redLeaves_zero (B : ℕ) (w b : List ℕ) :
    redLeaves B w 0 b = [(1, b.length, wordVal B b)] := by rfl

lemma redLeaves_succ (B : ℕ) (w : List ℕ) (r : ℕ) (b : List ℕ) :
    redLeaves B w (r + 1) b =
      if b.take (r + 1) <:+ w then
        redLeaves B w r b.tail ++
          ((List.range B).filter (· ≠ b.headD 0)).flatMap fun j ↦
            (redLeaves B w r (j :: b.tail)).map fun (σ, s, t) ↦ (-σ, s, t)
      else
        redLeaves B w r b := by rfl

/-- Signed sum $\sum_{(\sigma, s, t) \in L} \sigma L_B(B^s n + t)$ over a list of leaves. -/
noncomputable def leafLogSum (B : ℕ) (leaves : List (ℤ × ℕ × ℕ)) (n : ℕ) : ℝ :=
  (leaves.map fun (σ, s, t) ↦ (σ : ℝ) * logRatio B (B ^ s * n + t)).sum

lemma leafLogSum_def (B : ℕ) (leaves : List (ℤ × ℕ × ℕ)) (n : ℕ) :
    leafLogSum B leaves n =
      (leaves.map fun (σ, s, t) ↦ (σ : ℝ) * logRatio B (B ^ s * n + t)).sum := by rfl

@[simp] lemma leafLogSum_nil (B n : ℕ) : leafLogSum B [] n = 0 := by
  simp [leafLogSum_def]

@[simp] lemma leafLogSum_cons (B : ℕ) (leaf : ℤ × ℕ × ℕ) (leaves : List (ℤ × ℕ × ℕ)) (n : ℕ) :
    leafLogSum B (leaf :: leaves) n =
      (leaf.1 : ℝ) * logRatio B (B ^ leaf.2.1 * n + leaf.2.2) + leafLogSum B leaves n := by
  simp [leafLogSum_def]

lemma leafLogSum_append (B : ℕ) (L₁ L₂ : List (ℤ × ℕ × ℕ)) (n : ℕ) :
    leafLogSum B (L₁ ++ L₂) n = leafLogSum B L₁ n + leafLogSum B L₂ n := by
  simp [leafLogSum_def]

lemma leafLogSum_neg (B : ℕ) (L : List (ℤ × ℕ × ℕ)) (n : ℕ) :
    leafLogSum B (L.map fun (σ, s, t) ↦ (-σ, s, t)) n = -leafLogSum B L n := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, leafLogSum_cons, Int.cast_neg, neg_mul, ih]
    ring

lemma leafLogSum_flatMap (B : ℕ) (xs : List ℕ) (f : ℕ → List (ℤ × ℕ × ℕ)) (n : ℕ) :
    leafLogSum B (xs.flatMap f) n = (xs.map fun x ↦ leafLogSum B (f x) n).sum := by
  induction xs with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, leafLogSum_append, ih]

lemma redLeaves_mem_sign (B : ℕ) (w : List ℕ) :
    ∀ (r : ℕ) (b : List ℕ) (leaf : ℤ × ℕ × ℕ),
      leaf ∈ redLeaves B w r b → leaf.1 = 1 ∨ leaf.1 = -1
  | 0, b, leaf, hmem => by
    simp only [redLeaves_zero, List.mem_singleton] at hmem
    subst hmem; left; rfl
  | r + 1, b, leaf, hmem => by
    rw [redLeaves_succ] at hmem
    split_ifs at hmem
    · rcases List.mem_append.mp hmem with h1 | h2
      · exact redLeaves_mem_sign B w r b.tail leaf h1
      · rcases List.mem_flatMap.mp h2 with ⟨j, _, hj⟩
        rcases List.mem_map.mp hj with ⟨leaf', hleaf', rfl⟩
        rcases redLeaves_mem_sign B w r (j :: b.tail) leaf' hleaf' with h1 | h1
        · right; simp [h1]
        · left; simp [h1]
    · exact redLeaves_mem_sign B w r b leaf hmem

lemma redLeaves_mem_exp_pos (B : ℕ) (w : List ℕ) :
    ∀ (r : ℕ) (b : List ℕ), r < b.length →
      ∀ leaf ∈ redLeaves B w r b, 1 ≤ leaf.2.1
  | 0, b, hr, leaf, hmem => by
    simp only [redLeaves_zero, List.mem_singleton] at hmem
    subst hmem; exact hr
  | r + 1, b, hr, leaf, hmem => by
    rw [redLeaves_succ] at hmem
    split_ifs at hmem
    · rcases List.mem_append.mp hmem with h1 | h2
      · exact redLeaves_mem_exp_pos B w r b.tail (by simp; omega) leaf h1
      · rcases List.mem_flatMap.mp h2 with ⟨j, _, hj⟩
        rcases List.mem_map.mp hj with ⟨leaf', hleaf', rfl⟩
        exact redLeaves_mem_exp_pos B w r (j :: b.tail) (by simp; omega) leaf' hleaf'
    · exact redLeaves_mem_exp_pos B w r b (by omega) leaf hmem

/-- Trailing-nonzero invariant: for $w \neq 0^p$, every leaf $(\sigma, s, t)$ of the reduction
tree satisfies $t \ge 1$ (so $B^s n + t \ge 1$ even at $n = 0$). -/
theorem redLeaves_mem_const_pos {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} :
    ∀ (r : ℕ) (b : List ℕ), r < b.length → ¬ isAllZero b → b.tail <:+ w →
      ∀ leaf ∈ redLeaves B w r b, 1 ≤ leaf.2.2
  | 0, b, _, hnz, _, leaf, hmem => by
    simp only [redLeaves_zero, List.mem_singleton] at hmem
    subst hmem
    exact (wordVal_pos_iff (by omega : 1 ≤ B)).mpr hnz
  | r + 1, b, hr, hnz, htail_suf, leaf, hmem => by
    rw [redLeaves_succ] at hmem
    split_ifs at hmem with hsuf
    · have htail_nz : ¬ isAllZero b.tail := by
        intro htail_z
        have hlen_le : (b.take (r + 1)).length ≤ b.tail.length := by
          rw [List.length_take, List.length_tail]; omega
        have htake_sub : b.take (r + 1) <:+ b.tail := by
          rcases hsuf with ⟨p₁, hp₁⟩
          rcases htail_suf with ⟨p₂, hp₂⟩
          have hdrop1 : w.drop (w.length - (b.take (r + 1)).length) = b.take (r + 1) := by
            rw [← hp₁, List.length_append, Nat.add_sub_cancel, List.drop_left]
          have hdrop2 : w.drop (w.length - b.tail.length) = b.tail := by
            rw [← hp₂, List.length_append, Nat.add_sub_cancel, List.drop_left]
          have hsub : b.tail.drop (b.tail.length - (b.take (r + 1)).length) = b.take (r + 1) := by
            nth_rw 2 [← hdrop2]
            rw [List.drop_drop]
            have hle_w : b.tail.length ≤ w.length := by rw [← hp₂, List.length_append]; omega
            have hidx : w.length - b.tail.length + (b.tail.length - (b.take (r + 1)).length) =
                w.length - (b.take (r + 1)).length := by omega
            rw [hidx, hdrop1]
          rw [← hsub]
          exact List.drop_suffix _ _
        cases b with
        | nil => simp at hr
        | cons a t =>
          have ha_mem : a ∈ (a :: t).take (r + 1) := by simp
          have ha0 : a = 0 := isAllZero_iff.mp htail_z a (htake_sub.subset ha_mem)
          exact hnz (isAllZero_cons.mpr ⟨ha0, htail_z⟩)
      rcases List.mem_append.mp hmem with h1 | h2
      · exact redLeaves_mem_const_pos hB r b.tail (by simp; omega) htail_nz
          ((List.tail_suffix b.tail).trans htail_suf) leaf h1
      · rcases List.mem_flatMap.mp h2 with ⟨j, _, hj⟩
        rcases List.mem_map.mp hj with ⟨leaf', hleaf', rfl⟩
        have hjb_nz : ¬ isAllZero (j :: b.tail) := fun hz ↦ htail_nz (isAllZero_cons.mp hz).2
        exact redLeaves_mem_const_pos hB r (j :: b.tail) (by simp; omega) hjb_nz htail_suf
          leaf' hleaf'
    · exact redLeaves_mem_const_pos hB r b (by omega) hnz htail_suf leaf hmem

private lemma summable_leafLogSum {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} (hw : IsBaseWord B w)
    (L : List (ℤ × ℕ × ℕ)) (k : ℕ) :
    Summable (fun n : ℕ ↦ if blockCount B w n = k then leafLogSum B L n else 0) := by
  induction L with
  | nil => simp [summable_zero]
  | cons leaf ls ih =>
    have h1 : Summable (fun n : ℕ ↦
        if blockCount B w n = k then (leaf.1 : ℝ) * logRatio B (B ^ leaf.2.1 * n + leaf.2.2)
        else 0) := by
      have hbase := summable_logRatio_affine_of_blockCount_eq hB hw (a := 1) (c := B ^ leaf.2.1)
        le_rfl (Nat.pow_pos (by omega)) 0 leaf.2.2 k
      refine (hbase.mul_left (leaf.1 : ℝ)).congr fun n ↦ ?_
      simp only [one_mul, add_zero]
      split_ifs <;> ring
    refine (h1.add ih).congr fun n ↦ ?_
    split_ifs <;> simp [leafLogSum_cons]

private lemma list_sum_filter_range_eq_finset {B c : ℕ} (f : ℕ → ℝ) :
    (((List.range B).filter (· ≠ c)).map f).sum = ∑ j ∈ (range B).erase c, f j := by
  have hnodup : ((List.range B).filter (· ≠ c)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.sum_toFinset _ hnodup]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, mem_erase,
    mem_range]
  tauto

/-- Tree reduction identity (`main.tex` lines 291–303): iterating Lemma 2 from `(r, b)`
expresses the node sum over $n \ge 0$ as the leaf sum over $a_{w,B}(n) = k$. -/
theorem tsum_redLeaves_eq {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} (hw : IsBaseWord B w) (k : ℕ) :
    ∀ (r : ℕ) (b : List ℕ), r < b.length → r ≤ w.length → (∀ d ∈ b, d < B) →
      (∑' n : ℕ, if blockCount B w (B ^ r * n + wordVal B (b.take r)) = k
        then logRatio B (B ^ b.length * n + wordVal B b) else 0) =
      ∑' n : ℕ, if blockCount B w n = k then leafLogSum B (redLeaves B w r b) n else 0
  | 0, b, _, _, _ => by
    refine tsum_congr fun n ↦ ?_
    simp [redLeaves_zero]
  | r + 1, b, hr, hrw, hb => by
    rw [redLeaves_succ]
    split_ifs with hsuf
    · have hstep := lemma_reduce_suffix_nat hB hw hb (by omega : 1 ≤ r + 1) hr.le hsuf k
      simp only [Nat.add_sub_cancel] at hstep
      have hih_tail := tsum_redLeaves_eq hB hw k r b.tail (by simp; omega) (by omega)
        (fun d hd ↦ hb d (List.mem_of_mem_tail hd))
      have hlen_tail : b.tail.length = b.length - 1 := by simp
      rw [hlen_tail] at hih_tail
      have hih_erase : ∀ j ∈ (range B).erase (b.headD 0),
          (∑' n : ℕ,
            if blockCount B w (B ^ r * n + wordVal B ((j :: b.tail).take r)) = k
            then logRatio B (B ^ b.length * n + wordVal B (j :: b.tail)) else 0) =
          ∑' n : ℕ, if blockCount B w n = k
            then leafLogSum B (redLeaves B w r (j :: b.tail)) n else 0 := by
        intro j hj
        have hj_lt : j < B := mem_range.mp (mem_erase.mp hj).2
        have hjb_len : (j :: b.tail).length = b.length := by simp [hlen_tail]; omega
        have hjb_dig : ∀ d ∈ j :: b.tail, d < B := by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hj_lt
          · exact hb d (List.mem_of_mem_tail hd')
        have h := tsum_redLeaves_eq hB hw k r (j :: b.tail) (by rw [hjb_len]; omega) (by omega)
          hjb_dig
        rwa [hjb_len] at h
      rw [hstep, hih_tail, sum_congr rfl hih_erase]
      have hsum_tail := summable_leafLogSum hB hw (redLeaves B w r b.tail) k
      have hsum_j : ∀ j ∈ (range B).erase (b.headD 0),
          Summable (fun n : ℕ ↦
            if blockCount B w n = k then leafLogSum B (redLeaves B w r (j :: b.tail)) n else 0) :=
        fun j _ ↦ summable_leafLogSum hB hw (redLeaves B w r (j :: b.tail)) k
      rw [← Summable.tsum_finsetSum hsum_j, ← hsum_tail.tsum_sub (summable_sum hsum_j)]
      refine tsum_congr fun n ↦ ?_
      by_cases hbc : blockCount B w n = k
      · simp only [hbc, ↓reduceIte, leafLogSum_append, leafLogSum_flatMap, leafLogSum_neg]
        rw [list_sum_filter_range_eq_finset, sum_neg_distrib, sub_eq_add_neg]
      · simp [hbc]
    · have hstep := lemma_reduce_not_suffix hB hw hb (by omega : 1 ≤ r + 1) hr.le hrw hsuf
        (fun _ ↦ True) k
      simp only [true_and, Nat.add_sub_cancel] at hstep
      rw [hstep]
      exact tsum_redLeaves_eq hB hw k r b (by omega) (by omega) hb

/-- Root leaf-sum identity: for every $B \ge 2$, every nonempty base-$B$ word $w$, and every
$k \ge 0$, the leaf sum over $n \ge 0$ with $a_{w,B}(n) = k$ equals $-1$. -/
theorem tsum_leafLogSum_root {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} (hw : IsBaseWord B w) (k : ℕ) :
    (∑' n : ℕ, if blockCount B w n = k
      then leafLogSum B (redLeaves B w (w.length - 1) w) n else 0) = -1 := by
  have htake : w.take (w.length - 1) = w.dropLast := (List.dropLast_eq_take).symm
  have hred := tsum_redLeaves_eq hB hw k (w.length - 1) w (by have := hw.length_pos; omega)
    (Nat.sub_le _ _) hw.forall_lt_base
  rw [htake] at hred
  rw [← hred, prop_minus1_nat hB hw k]

/-- First-order coefficient invariant (`main.tex` lines 310–318): the signed sum of $B^{-s}$
over the leaves of the reduction tree starting at `(r, b)` equals $B^{-|b|}$. -/
theorem redLeaves_leadCoeff {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} :
    ∀ (r : ℕ) (b : List ℕ), r < b.length → (∀ d ∈ b, d < B) →
      ((redLeaves B w r b).map fun (σ, s, _) ↦ (σ : ℝ) / ((B : ℝ) ^ s)).sum =
        1 / ((B : ℝ) ^ b.length)
  | 0, b, _, _ => by simp [redLeaves_zero]
  | r + 1, b, hr, hb => by
    rw [redLeaves_succ]
    split_ifs with hsuf
    · have hB0 : (B : ℝ) ≠ 0 := by positivity
      have hb_ne : b ≠ [] := fun h ↦ by subst h; simp at hr
      have hb1_lt : b.headD 0 < B := by
        cases b with
        | nil => exact absurd rfl hb_ne
        | cons a t => exact hb a List.mem_cons_self
      have hlen_tail : b.tail.length = b.length - 1 := by simp
      have hih_tail := redLeaves_leadCoeff (w := w) hB r b.tail (by simp; omega)
        (fun d hd ↦ hb d (List.mem_of_mem_tail hd))
      have hmap_append : ∀ L₁ L₂ : List (ℤ × ℕ × ℕ),
          ((L₁ ++ L₂).map fun (σ, s, _) ↦ (σ : ℝ) / ((B : ℝ) ^ s)).sum =
            (L₁.map fun (σ, s, _) ↦ (σ : ℝ) / ((B : ℝ) ^ s)).sum +
            (L₂.map fun (σ, s, _) ↦ (σ : ℝ) / ((B : ℝ) ^ s)).sum := fun L₁ L₂ ↦ by simp
      have hmap_neg : ∀ L : List (ℤ × ℕ × ℕ),
          ((L.map fun (σ, s, t) ↦ (-σ, s, t)).map fun (σ, s, _) ↦ (σ : ℝ) / ((B : ℝ) ^ s)).sum =
            -(L.map fun (σ, s, _) ↦ (σ : ℝ) / ((B : ℝ) ^ s)).sum := fun L ↦ by
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, Int.cast_neg, neg_div, ih]
          ring
      have hmap_flat : ∀ (xs : List ℕ) (f : ℕ → List (ℤ × ℕ × ℕ)),
          ((xs.flatMap f).map fun (σ, s, _) ↦ (σ : ℝ) / ((B : ℝ) ^ s)).sum =
            (xs.map fun j ↦ ((f j).map fun (σ, s, _) ↦ (σ : ℝ) / ((B : ℝ) ^ s)).sum).sum := by
        intro xs f
        induction xs with
        | nil => simp
        | cons a t ih => simp [List.flatMap_cons, ih]
      rw [hmap_append, hih_tail, hmap_flat, list_sum_filter_range_eq_finset]
      have hterm : ∀ j ∈ (range B).erase (b.headD 0),
          (((redLeaves B w r (j :: b.tail)).map fun (σ, s, t) ↦ (-σ, s, t)).map
              fun (σ, s, _) ↦ (σ : ℝ) / ((B : ℝ) ^ s)).sum = -(1 / ((B : ℝ) ^ b.length)) := by
        intro j hj
        have hj_lt : j < B := mem_range.mp (mem_erase.mp hj).2
        have hjb_len : (j :: b.tail).length = b.length := by simp [hlen_tail]; omega
        have hjb_dig : ∀ d ∈ j :: b.tail, d < B := by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hj_lt
          · exact hb d (List.mem_of_mem_tail hd')
        rw [hmap_neg, redLeaves_leadCoeff (w := w) hB r (j :: b.tail) (by rw [hjb_len]; omega)
          hjb_dig, hjb_len]
      rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (mem_range.mpr hb1_lt), card_range,
        nsmul_eq_mul, hlen_tail, Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
      have hpow : (B : ℝ) ^ b.length = (B : ℝ) * (B : ℝ) ^ (b.length - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b.length)]
      rw [hpow]; field_simp [hB0]; ring
    · exact redLeaves_leadCoeff (w := w) hB r b (by omega) hb

end ReductionTree

section RationalFunction

open Asymptotics Finset Filter
open scoped Topology

/-- Single leaf rational factor $\left(\frac{B^s X + t}{B^s X + t + 1}\right)^\sigma$
in `RatFunc ℚ`. -/
noncomputable def leafRatFunc (B : ℕ) (leaf : ℤ × ℕ × ℕ) : RatFunc ℚ :=
  let a : RatFunc ℚ := RatFunc.C ((B ^ leaf.2.1 : ℕ) : ℚ)
  let t : RatFunc ℚ := RatFunc.C (leaf.2.2 : ℚ)
  if 0 ≤ leaf.1 then (a * RatFunc.X + t) / (a * RatFunc.X + (t + 1))
  else (a * RatFunc.X + (t + 1)) / (a * RatFunc.X + t)

lemma leafRatFunc_def (B : ℕ) (leaf : ℤ × ℕ × ℕ) :
    leafRatFunc B leaf =
      let a : RatFunc ℚ := RatFunc.C ((B ^ leaf.2.1 : ℕ) : ℚ)
      let t : RatFunc ℚ := RatFunc.C (leaf.2.2 : ℚ)
      if 0 ≤ leaf.1 then (a * RatFunc.X + t) / (a * RatFunc.X + (t + 1))
      else (a * RatFunc.X + (t + 1)) / (a * RatFunc.X + t) := by rfl

/-- The genuine rational function $b_w \in \mathrm{RatFunc}\,\mathbb{Q}$ of Theorem 3,
defined as the product of the rational factors over the leaves of the reduction tree. -/
noncomputable def bwRatFunc (B : ℕ) (w : List ℕ) : RatFunc ℚ :=
  ((redLeaves B w (w.length - 1) w).map (leafRatFunc B)).prod

lemma bwRatFunc_def (B : ℕ) (w : List ℕ) :
    bwRatFunc B w = ((redLeaves B w (w.length - 1) w).map (leafRatFunc B)).prod := by rfl

private lemma eval_ratFunc_div_poly {p q : Polynomial ℚ} {x : ℝ}
    (hq : q.eval₂ (Rat.castHom ℝ) x ≠ 0) :
    let r : RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) q
    r.denom.eval₂ (Rat.castHom ℝ) x ≠ 0 ∧
      RatFunc.eval (Rat.castHom ℝ) x r = p.eval₂ (Rat.castHom ℝ) x / q.eval₂ (Rat.castHom ℝ) x := by
  intro r
  have hq0 : q ≠ 0 := fun h ↦ hq (by simp [h])
  have hdvd : r.denom ∣ q := (RatFunc.denom_dvd hq0).mpr ⟨p, rfl⟩
  have hden_ne : r.denom.eval₂ (Rat.castHom ℝ) x ≠ 0 :=
    fun h0 ↦ hq (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hdvd h0)
  refine ⟨hden_ne, ?_⟩
  have hmul : r.num * q = p * r.denom := by
    have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.num * q) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (p * r.denom) := by
      have hq_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ) q ≠ 0 :=
        RatFunc.algebraMap_ne_zero hq0
      have hnum_den : algebraMap (Polynomial ℚ) (RatFunc ℚ) r.num =
          r * algebraMap (Polynomial ℚ) (RatFunc ℚ) r.denom := by
        nth_rw 2 [← RatFunc.num_div_denom r]
        rw [div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))]
      rw [map_mul, map_mul, hnum_den]
      dsimp [r]
      field_simp [hq_ne]
    exact IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) h1
  have heval_mul := congrArg (Polynomial.eval₂ (Rat.castHom ℝ) x) hmul
  simp only [Polynomial.eval₂_mul] at heval_mul
  rw [RatFunc.eval, div_eq_div_iff hden_ne hq]
  exact heval_mul

private lemma eval_linear_rat {a t : ℕ} {x : ℝ} :
    (Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (t : ℚ)).eval₂ (Rat.castHom ℝ) x =
      (a : ℝ) * x + (t : ℝ) := by
  simp [Polynomial.eval₂_add, Polynomial.eval₂_mul]

private lemma leafRatFunc_eval {B : ℕ} {leaf : ℤ × ℕ × ℕ}
    (hsign : leaf.1 = 1 ∨ leaf.1 = -1) {n : ℕ} (hpos : 1 ≤ B ^ leaf.2.1 * n + leaf.2.2) :
    (leafRatFunc B leaf).denom.eval₂ (Rat.castHom ℝ) (n : ℝ) ≠ 0 ∧
      0 < RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (leafRatFunc B leaf) ∧
      Real.logb (B : ℝ) (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (leafRatFunc B leaf)) =
        (leaf.1 : ℝ) * logRatio B (B ^ leaf.2.1 * n + leaf.2.2) := by
  set a := B ^ leaf.2.1
  set t := leaf.2.2
  let p : Polynomial ℚ := Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C (t : ℚ)
  let q : Polynomial ℚ := Polynomial.C (a : ℚ) * Polynomial.X + Polynomial.C ((t + 1 : ℕ) : ℚ)
  have hp_val : p.eval₂ (Rat.castHom ℝ) (n : ℝ) = ((a * n + t : ℕ) : ℝ) := by
    dsimp [p]; rw [eval_linear_rat]; push_cast; ring
  have hq_val : q.eval₂ (Rat.castHom ℝ) (n : ℝ) = ((a * n + t : ℕ) : ℝ) + 1 := by
    dsimp [q]; rw [eval_linear_rat]; push_cast; ring
  have hp_pos : (0 : ℝ) < p.eval₂ (Rat.castHom ℝ) (n : ℝ) := by rw [hp_val]; positivity
  have hq_pos : (0 : ℝ) < q.eval₂ (Rat.castHom ℝ) (n : ℝ) := by rw [hq_val]; positivity
  have hp_alg : algebraMap (Polynomial ℚ) (RatFunc ℚ) p =
      RatFunc.C (a : ℚ) * RatFunc.X + RatFunc.C (t : ℚ) := by
    simp [p, map_add, map_mul]
  have hq_alg : algebraMap (Polynomial ℚ) (RatFunc ℚ) q =
      RatFunc.C (a : ℚ) * RatFunc.X + (RatFunc.C (t : ℚ) + 1) := by
    simp [q, map_add, map_mul]
  rcases hsign with h1 | h1
  · have hleaf : leafRatFunc B leaf =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) q := by
      rw [leafRatFunc_def, hp_alg, hq_alg]; simp [a, t, h1]
    rw [hleaf]
    obtain ⟨hden, heval⟩ := eval_ratFunc_div_poly hq_pos.ne'
    refine ⟨hden, by rw [heval]; exact div_pos hp_pos hq_pos, ?_⟩
    rw [heval, hp_val, hq_val, h1, Int.cast_one, one_mul, logRatio_of_pos B hpos]
  · have hleaf : leafRatFunc B leaf =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) q / algebraMap (Polynomial ℚ) (RatFunc ℚ) p := by
      rw [leafRatFunc_def, hp_alg, hq_alg]; simp [a, t, h1]
    rw [hleaf]
    obtain ⟨hden, heval⟩ := eval_ratFunc_div_poly hp_pos.ne'
    refine ⟨hden, by rw [heval]; exact div_pos hq_pos hp_pos, ?_⟩
    rw [heval, hp_val, hq_val, h1, Int.cast_neg, Int.cast_one, neg_one_mul, logRatio_of_pos B hpos,
      ← Real.logb_inv, inv_div]

private lemma list_prod_leafRatFunc_eval {B : ℕ} (L : List (ℤ × ℕ × ℕ)) {n : ℕ}
    (hsign : ∀ leaf ∈ L, leaf.1 = 1 ∨ leaf.1 = -1)
    (hpos : ∀ leaf ∈ L, 1 ≤ B ^ leaf.2.1 * n + leaf.2.2) :
    (L.map (leafRatFunc B)).prod.denom.eval₂ (Rat.castHom ℝ) (n : ℝ) ≠ 0 ∧
      0 < RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (L.map (leafRatFunc B)).prod ∧
      Real.logb (B : ℝ) (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (L.map (leafRatFunc B)).prod) =
        leafLogSum B L n := by
  induction L with
  | nil => simp
  | cons leaf ls ih =>
    have hhead := leafRatFunc_eval (hsign leaf List.mem_cons_self)
      (hpos leaf List.mem_cons_self)
    have htail := ih (fun x hx ↦ hsign x (List.mem_cons_of_mem leaf hx))
      (fun x hx ↦ hpos x (List.mem_cons_of_mem leaf hx))
    rw [List.map_cons, List.prod_cons]
    have hden_mul : (leafRatFunc B leaf * (ls.map (leafRatFunc B)).prod).denom.eval₂
        (Rat.castHom ℝ) (n : ℝ) ≠ 0 := by
      intro h0
      have hdvd := RatFunc.denom_mul_dvd (leafRatFunc B leaf) (ls.map (leafRatFunc B)).prod
      have hmul0 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hdvd h0
      rw [Polynomial.eval₂_mul] at hmul0
      rcases mul_eq_zero.mp hmul0 with h1 | h2
      · exact hhead.1 h1
      · exact htail.1 h2
    have heval_mul := RatFunc.eval_mul (Rat.castHom ℝ) (n : ℝ) hhead.1 htail.1
    refine ⟨hden_mul, by rw [heval_mul]; exact mul_pos hhead.2.1 htail.2.1, ?_⟩
    rw [heval_mul, Real.logb_mul hhead.2.1.ne' htail.2.1.ne', hhead.2.2, htail.2.2,
      leafLogSum_cons]

/-- Positivity of `bwRatFunc B w` evaluated at every `n ≥ 1` (and at `n = 0` when $w \neq 0^j$). -/
theorem bwRatFunc_eval_pos {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} (hw : IsBaseWord B w) {n : ℕ}
    (hn : ¬ isAllZero w ∨ 1 ≤ n) :
    0 < RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc B w) := by
  rw [bwRatFunc_def]
  have hres := list_prod_leafRatFunc_eval (B := B) (redLeaves B w (w.length - 1) w) (n := n)
    (fun leaf hmem ↦ redLeaves_mem_sign B w (w.length - 1) w leaf hmem)
    (fun leaf hmem ↦ by
      rcases hn with hnz | hn1
      · have ht := redLeaves_mem_const_pos hB (w.length - 1) w (by have := hw.length_pos; omega)
          hnz (List.tail_suffix w) leaf hmem
        omega
      · have hs := redLeaves_mem_exp_pos B w (w.length - 1) w (by have := hw.length_pos; omega)
          leaf hmem
        have hpow : 1 ≤ B ^ leaf.2.1 := Nat.pow_pos (by omega)
        have : 1 ≤ B ^ leaf.2.1 * n := Nat.mul_pos hpow hn1
        omega)
  exact hres.2.1

/-- On its positivity domain (`1 ≤ n`, or all `n` when $w \neq 0^j$),
$\log_B(b_w(n))$ equals the signed leaf sum `leafLogSum`. -/
theorem logb_bwRatFunc_eq_leafLogSum {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} (hw : IsBaseWord B w)
    {n : ℕ} (hn : ¬ isAllZero w ∨ 1 ≤ n) :
    Real.logb (B : ℝ) (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc B w)) =
      leafLogSum B (redLeaves B w (w.length - 1) w) n := by
  rw [bwRatFunc_def]
  have hres := list_prod_leafRatFunc_eval (B := B) (redLeaves B w (w.length - 1) w) (n := n)
    (fun leaf hmem ↦ redLeaves_mem_sign B w (w.length - 1) w leaf hmem)
    (fun leaf hmem ↦ by
      rcases hn with hnz | hn1
      · have ht := redLeaves_mem_const_pos hB (w.length - 1) w (by have := hw.length_pos; omega)
          hnz (List.tail_suffix w) leaf hmem
        omega
      · have hs := redLeaves_mem_exp_pos B w (w.length - 1) w (by have := hw.length_pos; omega)
          leaf hmem
        have hpow : 1 ≤ B ^ leaf.2.1 := Nat.pow_pos (by omega)
        have : 1 ≤ B ^ leaf.2.1 * n := Nat.mul_pos hpow hn1
        omega)
  exact hres.2.2

/-- Equation `\label{eq:bworder}` (`main.tex` line 286): for every $B \ge 2$ and valid word $w$,
$\log(b_w(n)) = -\frac{1}{B^{|w|} n} + \mathcal{O}(1/n^2)$ as $n \to \infty$. -/
theorem isBigO_log_bwRatFunc {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} (hw : IsBaseWord B w) :
    (fun n : ℕ ↦ Real.log (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc B w)) -
      (-1 / ((B : ℝ) ^ w.length * (n : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) := by
  have hlogB : Real.log (B : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < B by omega))).ne'
  set L := redLeaves B w (w.length - 1) w
  have hlead : (L.map fun (σ, s, _) ↦ (σ : ℝ) / ((B : ℝ) ^ s)).sum = 1 / ((B : ℝ) ^ w.length) :=
    redLeaves_leadCoeff hB (w.length - 1) w (by have := hw.length_pos; omega) hw.forall_lt_base
  have hleaf_bigO : ∀ M : List (ℤ × ℕ × ℕ),
      (fun n : ℕ ↦ Real.log (B : ℝ) * leafLogSum B M n -
        -((M.map fun (σ, s, _) ↦ (σ : ℝ) / ((B : ℝ) ^ s)).sum) / (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) := by
    intro M
    induction M with
    | nil =>
      simp only [leafLogSum_nil, mul_zero, List.map_nil, List.sum_nil, neg_zero, zero_div, sub_zero]
      exact isBigO_zero (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) atTop
    | cons leaf ls ih =>
      have h1 := (isBigO_log_mul_logRatio_linear hB (Nat.pow_pos (by omega : 0 < B)) leaf.2.2
        (a := B ^ leaf.2.1)).const_mul_left (leaf.1 : ℝ)
      have hadd := h1.add ih
      refine hadd.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
      simp only [leafLogSum_cons, List.map_cons, List.sum_cons, mul_add, Nat.cast_pow]
      ring
  have hL_bigO := hleaf_bigO L
  rw [hlead] at hL_bigO
  refine hL_bigO.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) EventuallyEq.rfl
  have hlog_eq : Real.log (B : ℝ) * leafLogSum B L n =
      Real.log (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc B w)) := by
    rw [← logb_bwRatFunc_eq_leafLogSum hB hw (Or.inr hn), Real.logb, mul_div_cancel₀ _ hlogB]
  dsimp only
  rw [hlog_eq]
  ring

end RationalFunction

section MainTheorems

open Asymptotics Finset Filter
open scoped Topology

/-- Theorem 3 for $w \neq 0^j$: for every $k \ge 0$,
$\sum_{n \ge 0,\, a_{w,B}(n) = k} \log_B(b_w(n)) = -1$. -/
theorem theorem_general_of_not_isAllZero {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (hnz : ¬ isAllZero w) (k : ℕ) :
    (∑' n : ℕ, if blockCount B w n = k
      then Real.logb (B : ℝ) (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc B w)) else 0) =
      -1 := by
  rw [← tsum_leafLogSum_root hB hw k]
  refine tsum_congr fun n ↦ ?_
  rw [logb_bwRatFunc_eq_leafLogSum hB hw (Or.inl hnz)]

/-- Theorem 3 for $w = [0]$: for every $k \ge 0$,
$\sum_{n \ge 1,\, a_{[0],B}(n) = k} \log_B(b_{[0]}(n)) = -1$. -/
theorem theorem_general_of_isAllZero_singleton {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (hz : isAllZero w) (hlen : w.length = 1) (k : ℕ) :
    (∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k
      then Real.logb (B : ℝ) (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc B w)) else 0) =
      -1 := by
  have hvw0 : wordVal B w = 0 := (wordVal_eq_zero_iff (by omega)).mpr hz
  rw [← tsum_leafLogSum_root hB hw k]
  refine tsum_congr fun n ↦ ?_
  rcases eq_zero_or_pos n with rfl | hn
  · have hleaf0 : leafLogSum B (redLeaves B w (w.length - 1) w) 0 = 0 := by
      simp [hlen, hvw0]
    simp [hleaf0]
  · have hn1 : 1 ≤ n := hn
    simp [hn1, logb_bwRatFunc_eq_leafLogSum hB hw (Or.inr hn1)]

/-- Theorem 3 for $w = 0^j$ and $k \ge 1$:
$\sum_{n \ge 1,\, a_{w,B}(n) = k} \log_B(b_w(n)) = -1$. -/
theorem theorem_general_of_isAllZero_pos {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k
      then Real.logb (B : ℝ) (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc B w)) else 0) =
      -1 := by
  rw [← tsum_leafLogSum_root hB hw k]
  refine tsum_congr fun n ↦ ?_
  rcases eq_zero_or_pos n with rfl | hn
  · have hk0 : (0 : ℕ) ≠ k := by omega
    simp [hk0]
  · have hn1 : 1 ≤ n := hn
    simp [hn1, logb_bwRatFunc_eq_leafLogSum hB hw (Or.inr hn1)]

/-- Theorem 3 (`\label{thm:general}`, `main.tex` lines 278–288), repaired
for the $w = 0^p$ ($p \ge 2$), $k = 0$ boundary case: for every $B \ge 2$ and valid word $w$,
there exists $b_w \in \mathrm{RatFunc}\,\mathbb{Q}$ positive on the summation domain such that
$\sum_{n,\, a_{w,B}(n) = k} \log_B(b_w(n)) = -1$ for all $k \ge 0$ (when $w \neq 0^p$ or
$|w| = 1$) and for all $k \ge 1$ (when $w = 0^p$, $|w| \ge 2$), and
$\log(b_w(n)) = -\frac{1}{B^{|w|} n} + \mathcal{O}(1/n^2)$. -/
theorem theorem_general {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} (hw : IsBaseWord B w) :
    ∃ b : RatFunc ℚ,
      (∀ n : ℕ, (if isAllZero w then 1 ≤ n else True) →
        0 < RatFunc.eval (Rat.castHom ℝ) (n : ℝ) b) ∧
      (∀ k : ℕ, (isAllZero w → 2 ≤ w.length → 1 ≤ k) →
        (∑' n : ℕ, if (if isAllZero w then 1 ≤ n else True) ∧ blockCount B w n = k
          then Real.logb (B : ℝ) (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) b) else 0) = -1) ∧
      (fun n : ℕ ↦ Real.log (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) b) -
        (-1 / ((B : ℝ) ^ w.length * (n : ℝ)))) =O[atTop]
        (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) := by
  refine ⟨bwRatFunc B w, ?_, ?_, isBigO_log_bwRatFunc hB hw⟩
  · intro n hn
    by_cases hz : isAllZero w
    · simp only [hz, ↓reduceIte] at hn
      exact bwRatFunc_eval_pos hB hw (Or.inr hn)
    · exact bwRatFunc_eval_pos hB hw (Or.inl hz)
  · intro k hk
    by_cases hz : isAllZero w
    · simp only [hz, ↓reduceIte]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hw.length_pos) with h1 | hgt
      · exact theorem_general_of_isAllZero_singleton hB hw hz h1.symm k
      · exact theorem_general_of_isAllZero_pos hB hw (hk hz (by omega))
    · simp only [hz, ↓reduceIte, true_and]
      exact theorem_general_of_not_isAllZero hB hw hz k

/-- Remark 1 (`main.tex` lines 325–328): specialization of Theorem 3 to base $B = 2$
(generalizing Allouche–Shallit 1989). -/
theorem theorem_general_binary {w : List ℕ} (hw : IsBaseWord 2 w) :
    ∃ b : RatFunc ℚ,
      (∀ n : ℕ, (if isAllZero w then 1 ≤ n else True) →
        0 < RatFunc.eval (Rat.castHom ℝ) (n : ℝ) b) ∧
      (∀ k : ℕ, (isAllZero w → 2 ≤ w.length → 1 ≤ k) →
        (∑' n : ℕ, if (if isAllZero w then 1 ≤ n else True) ∧ blockCount 2 w n = k
          then Real.logb 2 (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) b) else 0) = -1) ∧
      (fun n : ℕ ↦ Real.log (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) b) -
        (-1 / ((2 : ℝ) ^ w.length * (n : ℝ)))) =O[atTop]
        (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) := by
  simpa using theorem_general (B := 2) (by decide) hw

/-- Main Theorem — Equation `\label{awB}` (`main.tex` lines 142–144): for every base $B \ge 2$
and every nonempty digit word $w$ over $\{0, \dots, B - 1\}$,
$\lim_{k \to \infty} \sum_{n \ge 1,\, a_{w,B}(n) = k} \frac{1}{n} = B^{|w|} \log B$. -/
theorem tendsto_blockHarmonicSum {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} (hw : IsBaseWord B w) :
    Tendsto (blockHarmonicSum B w) atTop (𝓝 ((B : ℝ) ^ w.length * Real.log (B : ℝ))) := by
  let f : ℕ → ℝ := fun n ↦ -Real.log (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc B w))
  have hbigO : (fun n : ℕ ↦ f n - 1 / ((B : ℝ) ^ w.length * (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) := by
    refine (isBigO_log_bwRatFunc hB hw).neg_left.congr' (Eventually.of_forall fun n ↦ ?_)
      EventuallyEq.rfl
    dsimp [f]; ring
  have hlogB : Real.log (B : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < B by omega))).ne'
  have hlim : Tendsto (fun k : ℕ ↦ ∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k then f n else 0)
      atTop (𝓝 (Real.log (B : ℝ))) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hsum := theorem_general_of_isAllZero_pos hB hw hk
    have hmul : (∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k then f n else 0) =
        -(Real.log (B : ℝ) * ∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k
          then Real.logb (B : ℝ)
            (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc B w)) else 0) := by
      rw [← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun n ↦ ?_
      split_ifs
      · dsimp [f]; rw [Real.logb, mul_div_cancel₀ _ hlogB]
      · simp
    dsimp only
    rw [hmul, hsum]; ring
  exact tendsto_blockHarmonicSum_of_tendsto_fiberSum hB hw hbigO hlim

/-- Unfolded `tsum` form of the main theorem Equation `\label{awB}` (`main.tex` lines 142–144). -/
theorem tendsto_tsum_inv_of_blockCount_eq {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) :
    Tendsto (fun k : ℕ ↦ ∑' n : ℕ, if 1 ≤ n ∧ blockCount B w n = k then (n : ℝ)⁻¹ else 0)
      atTop (𝓝 ((B : ℝ) ^ w.length * Real.log (B : ℝ))) := by
  simpa only [← blockHarmonicSum_def] using tendsto_blockHarmonicSum hB hw

/-- Farhi's theorem (`main.tex` lines 120–124): for any decimal digit $j \in \{0, \dots, 9\}$,
$\lim_{k \to \infty} \sum_{n \ge 1,\, a_{[j], 10}(n) = k} \frac{1}{n} = 10 \log 10$. -/
theorem tendsto_blockHarmonicSum_farhi {j : ℕ} (hj : j < 10) :
    Tendsto (blockHarmonicSum 10 [j]) atTop (𝓝 (10 * Real.log 10)) := by
  have hw : IsBaseWord 10 [j] := isBaseWord_iff.mpr ⟨by simp, by simpa using hj⟩
  simpa using tendsto_blockHarmonicSum (B := 10) (by decide) hw

/-- In base $2$, counting occurrences of the digit $1$ equals the binary digit sum $s_2(n)$. -/
theorem blockCount_two_one_eq_digitSum (n : ℕ) : blockCount 2 [1] n = digitSum 2 n := by
  have hw : ([1] : List ℕ) ≠ [] := by simp
  rw [blockCount_eq_subwordCount_of_head_ne_zero hw (by simp), digitSum_def]
  have hsub : ∀ l : List ℕ, (∀ d ∈ l, d < 2) → subwordCount [1] l = l.sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      have ha : a < 2 := hl a List.mem_cons_self
      have ht : ∀ d ∈ t, d < 2 := fun d hd ↦ hl d (List.mem_cons_of_mem a hd)
      rw [subwordCount_cons, List.sum_cons, ih ht]
      have hpref : [1] <+: a :: t ↔ a = 1 := by
        constructor
        · rintro ⟨r, hr⟩; simp only [List.singleton_append, List.cons.injEq] at hr; exact hr.1.symm
        · rintro rfl; exact ⟨t, rfl⟩
      split_ifs with h
      · rw [hpref.mp h]
      · have hne : a ≠ 1 := mt hpref.mpr h
        have ha0 : a = 0 := by omega
        simp [ha0]
  rw [hsub (msbDigits 2 n) (fun d hd ↦ msbDigits_mem_lt (by decide) hd), msbDigits_def,
    List.sum_reverse]

/-- Binary specialization chain (`main.tex` lines 134–139):
$\sum_{n \ge 1,\, a_{1,2}(n) = k} \frac{1}{n} = \sum_{n \ge 1,\, s_2(n) = k} \frac{1}{n}
\to 2 \log 2$ as $k \to \infty$. -/
theorem tendsto_blockHarmonicSum_two_one :
    blockHarmonicSum 2 [1] = digitSumHarmonicSum 2 ∧
      Tendsto (blockHarmonicSum 2 [1]) atTop (𝓝 (2 * Real.log 2)) := by
  have heq : blockHarmonicSum 2 [1] = digitSumHarmonicSum 2 := by
    funext k
    rw [blockHarmonicSum_def, digitSumHarmonicSum_def]
    exact tsum_congr fun n ↦ by rw [blockCount_two_one_eq_digitSum]
  refine ⟨heq, heq ▸ tendsto_digitSumHarmonicSum_two⟩

end MainTheorems

end Papers.arxiv_2403_05678
