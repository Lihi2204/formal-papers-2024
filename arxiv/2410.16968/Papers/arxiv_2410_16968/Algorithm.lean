module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Golan, Arseny M. Shur, "Expected
   Density of Random Minimizers", arXiv:2410.16968, https://arxiv.org/abs/2410.16968. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2410_16968.Defs
public import Papers.arxiv_2410_16968.GeneralCase

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Weiner Suffix-Tree State, Rollback, and Digit-Encoding Primitives

Formalizes the data structures, one-step resource bounds, and $\sigma$-ary integer-encoding
primitives from Section 2 of Shay Golan and Arseny M. Shur, *Expected
Density of Random Minimizers* (`arXiv:2410.16968v2`, `CC BY 4.0`), under standard Lean axioms.
(Global DFS correctness and $O(k \sigma^{w+k})$ time / $O(w+k)$ space bounds for
`\label{t:compute_rand}` are completed in `Papers.arxiv_2410_16968.WeinerTraversal`.)

## Main declarations

- **Reversal & single-character descent**: `WordLen.reverse`, `WordLen.snoc`, `WordLen.cons`,
  `snocWK`, `distinctKMers_reverse`, `hasUniqueSuffixKMer_iff_distinctKMers_succ`,
  `distinctKMers_snocWK_eq_succ_iff`.
- **$\sigma$-ary integer encoding & $O(1)$ rolling shift**: `digitsVal`, `ofDigitsWord`,
  `wordLenDigitEquiv`, `rollingShift_kmerAt`.
- **Truncated Weiner suffix tree & $O(1)$ undo**: `TruncNode`, `TruncSuffixState`, `UndoFrame`,
  `initTruncState`, `walkUpHardLink`, `matchDown`, `descendWeiner`, `ascendWeiner`, `dfsNode`,
  `dfsPrefixTree`, `computeRandStats`, `computeRandDensity`, `ascendWeiner_steps`,
  `descend_ascend_resource_bounds`, `computeRandDensity_benchmark_stats_2_2_2`.

## Source correspondence

Corresponds to Section 2 (`\label{s:general}`, lines 199–243) of
`arxiv.tex` (`arXiv:2410.16968v2`):
- Truncated Weiner suffix-tree construction, $O(k)$ descent, and $O(1)$ rollback in the proof of
  `\label{t:compute_rand}`: `TruncSuffixState`, `descendWeiner`, `ascendWeiner`, `dfsPrefixTree`,
  `computeRandDensity`, `descend_ascend_resource_bounds`.
- Unlabelled Remark (lines 237–243, $\sigma$-ary integer encoding and $O(1)$ rolling-window
  update): `wordLenDigitEquiv`, `rollingShift_kmerAt`.

## Formalization Notes

None for Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2410_16968

section ReversalAndDescent

/-- Reversal of a fixed-length word `u : WordLen σ m`. -/
def WordLen.reverse {σ m : ℕ} (u : WordLen σ m) : WordLen σ m :=
  ⟨u.1.reverse, by simp [u.2]⟩

/-- Underlying list of `u.reverse`. -/
@[simp, grind =]
theorem WordLen.reverse_val {σ m : ℕ} (u : WordLen σ m) : u.reverse.1 = u.1.reverse := rfl

/-- Double reversal is the identity on `WordLen σ m`. -/
@[simp]
theorem WordLen.reverse_reverse {σ m : ℕ} (u : WordLen σ m) : u.reverse.reverse = u :=
  WordLen.ext (List.reverse_reverse u.1)

/-- Appending one character `a : Fin σ` to the right of `u : WordLen σ m`. -/
def WordLen.snoc {σ m : ℕ} (u : WordLen σ m) (a : Fin σ) : WordLen σ (m + 1) :=
  ⟨u.1 ++ [a], by simp [u.2]⟩

/-- Underlying list of `u.snoc a`. -/
@[simp, grind =]
theorem WordLen.snoc_val {σ m : ℕ} (u : WordLen σ m) (a : Fin σ) :
    (u.snoc a).1 = u.1 ++ [a] := rfl

/-- Prepending one character `a : Fin σ` to the left of `u : WordLen σ m`. -/
def WordLen.cons {σ m : ℕ} (a : Fin σ) (u : WordLen σ m) : WordLen σ (m + 1) :=
  ⟨a :: u.1, by simp [u.2]⟩

/-- Underlying list of `WordLen.cons a u`. -/
@[simp, grind =]
theorem WordLen.cons_val {σ m : ℕ} (a : Fin σ) (u : WordLen σ m) :
    (WordLen.cons a u).1 = a :: u.1 := rfl

/-- Reversing `u.snoc a` equals prepending `a` to `u.reverse`. -/
@[simp]
theorem WordLen.reverse_snoc {σ m : ℕ} (u : WordLen σ m) (a : Fin σ) :
    (u.snoc a).reverse = WordLen.cons a u.reverse := by
  ext1; simp

/-- Appending `a : Fin σ` to a `(w + k - 1)`-word `u` to form a `(w + k)`-word when `1 ≤ k`. -/
def snocWK {σ k w : ℕ} (hk : 1 ≤ k) (u : WordLen σ (w + k - 1)) (a : Fin σ) :
    WordLen σ (w + k) :=
  ⟨u.1 ++ [a], by simp [u.2]; omega⟩

/-- Underlying list of `snocWK hk u a`. -/
@[simp, grind =]
theorem snocWK_val {σ k w : ℕ} (hk : 1 ≤ k) (u : WordLen σ (w + k - 1)) (a : Fin σ) :
    (snocWK hk u a).1 = u.1 ++ [a] := rfl

/-- Reversal of `snocWK hk u a` prepends `a` to `u.1.reverse`. -/
theorem reverse_val_snocWK {σ k w : ℕ} (hk : 1 ≤ k) (u : WordLen σ (w + k - 1)) (a : Fin σ) :
    (snocWK hk u a).reverse.1 = a :: u.1.reverse := by simp

/-- Subword set of a reversed list equals the image of the subword set under `List.reverse`. -/
theorem subwordSet_reverse {α : Type*} [DecidableEq α] (k : ℕ) (l : List α) :
    l.reverse.subwordSet k = (l.subwordSet k).image List.reverse := by
  ext x
  simp only [List.mem_subwordSet, Finset.mem_image]
  constructor
  · rintro ⟨hinf, hlen⟩
    exact ⟨x.reverse, ⟨List.reverse_infix.mp (by simpa using hinf), by simp [hlen]⟩,
      List.reverse_reverse x⟩
  · rintro ⟨y, ⟨hinf, hlen⟩, rfl⟩
    exact ⟨List.reverse_infix.mpr hinf, by simp [hlen]⟩

/-- Reversing a word preserves `distinctKMers`: $\mathrm{kmers}(\overleftarrow{u}) =
\mathrm{kmers}(u)$. -/
theorem distinctKMers_reverse (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (hk : k ≤ m) :
    distinctKMers k u.reverse hk = distinctKMers k u hk := by
  rw [distinctKMers_eq_subwordComplexity, distinctKMers_eq_subwordComplexity,
    List.subwordComplexity_def, List.subwordComplexity_def, WordLen.reverse_val,
    subwordSet_reverse, Finset.card_image_of_injective _ List.reverse_injective]

private lemma kmerAt_snocWK_of_lt {σ k w : ℕ} (hk : 1 ≤ k) (u : WordLen σ (w + k - 1))
    (a : Fin σ) {j : ℕ} (hj : j < w) :
    kmerAt k (snocWK hk u a) j (by omega) = kmerAt k u j (by omega) := by
  ext1
  simp only [val_kmerAt, sliceAt_def, snocWK_val]
  have hdrop : k ≤ (u.1.drop j).length := by simp [u.2]; omega
  rw [List.drop_append_of_le_length (by rw [u.2]; omega), List.take_append_of_le_length hdrop]

private lemma kmerAt_snocWK_last_reverse {σ k w : ℕ} (hk : 1 ≤ k) (u : WordLen σ (w + k - 1))
    (a : Fin σ) :
    (kmerAt k (snocWK hk u a) w (by omega)).1.reverse = (a :: u.1.reverse).take k := by
  simp only [val_kmerAt, sliceAt_def, snocWK_val]
  have hu : u.1.length = w + k - 1 := u.2
  have htake : ((u.1 ++ [a]).drop w).take k = u.1.drop w ++ [a] := by
    rw [List.drop_append_of_le_length (by omega)]
    exact List.take_of_length_le (by simp [hu]; omega)
  rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
  have hk_eq : k = (k - 1) + 1 := by omega
  conv_rhs => arg 1; rw [hk_eq]
  rw [List.take_succ_cons, List.take_reverse, hu]
  simp; omega

private lemma kmerFinset_snocWK {σ k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w)
    (u : WordLen σ (w + k - 1)) (a : Fin σ) :
    kmerFinset k (snocWK hk u a) =
      insert (kmerAt k (snocWK hk u a) w) (kmerFinset k u (by omega)) := by
  ext x
  rw [mem_kmerFinset_add, Finset.mem_insert, mem_kmerFinset]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hlt : j.1 < w
    · exact Or.inr ⟨⟨j.1, by omega⟩, (kmerAt_snocWK_of_lt hk u a hlt).symm⟩
    · have hjw : j.1 = w := by have := j.isLt; omega
      exact Or.inl (by ext1; simp [hjw])
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨⟨w, by omega⟩, rfl⟩
    · have hjw : j.1 < w := by have := j.isLt; omega
      exact ⟨⟨j.1, by omega⟩, kmerAt_snocWK_of_lt hk u a hjw⟩

/-- Descent equivalence for `hasUniqueSuffixKMer`: appending `a` to `u : WordLen σ (w + k - 1)`
produces a word with a unique $k$-suffix iff the distinct $k$-mer count increases by $1$. -/
theorem hasUniqueSuffixKMer_iff_distinctKMers_succ {σ k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w)
    (u : WordLen σ (w + k - 1)) (a : Fin σ) :
    hasUniqueSuffixKMer k w (snocWK hk u a) ↔
      distinctKMers k (snocWK hk u a) = distinctKMers k u (by omega) + 1 := by
  have hnot : hasUniqueSuffixKMer k w (snocWK hk u a) ↔
      kmerAt k (snocWK hk u a) w ∉ kmerFinset k u (by omega) := by
    rw [hasUniqueSuffixKMer_iff_forall, mem_kmerFinset]
    constructor
    · rintro h ⟨j, hj⟩
      have hj' : j.1 < w := by have := j.isLt; omega
      have h1 := h ⟨j.1, hj'⟩
      rw [kmerAt_snocWK_of_lt hk u a hj'] at h1
      exact h1 hj
    · intro h j
      rw [kmerAt_snocWK_of_lt hk u a j.isLt]
      exact fun hj ↦ h ⟨⟨j.1, by have := j.isLt; omega⟩, hj⟩
  rw [hnot, distinctKMers_def, kmerFinset_snocWK hk hw u a, distinctKMers_def]
  by_cases hmem : kmerAt k (snocWK hk u a) w ∈ kmerFinset k u (by omega)
  · simp [Finset.insert_eq_of_mem hmem, hmem]
  · simp [Finset.card_insert_of_notMem hmem, hmem]

/-- Reversed-prefix characterization of `distinctKMers` increase on descent: the $k$-mer count
increases by $1$ iff `(a :: u.1.reverse).take k` does not occur as a factor of `u.1.reverse`. -/
theorem distinctKMers_snocWK_eq_succ_iff {σ k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w)
    (u : WordLen σ (w + k - 1)) (a : Fin σ) :
    distinctKMers k (snocWK hk u a) = distinctKMers k u (by omega) + 1 ↔
      (a :: u.1.reverse).take k ∉ u.1.reverse.subwordSet k := by
  rw [← hasUniqueSuffixKMer_iff_distinctKMers_succ hk hw u a, hasUniqueSuffixKMer_iff_forall]
  have hmem :
      (∃ j : Fin w, kmerAt k (snocWK hk u a) j.1 (by have := j.isLt; omega) =
        kmerAt k (snocWK hk u a) w) ↔
      (a :: u.1.reverse).take k ∈ u.1.reverse.subwordSet k := by
    rw [subwordSet_reverse, Finset.mem_image]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨(kmerAt k u j.1 (by have := j.isLt; omega)).1, ?_, ?_⟩
      · rw [List.mem_subwordSet]
        have hlen : (kmerAt k u j.1 (by have := j.isLt; omega)).1.length = k := by
          simp [u.2]; have := j.isLt; omega
        refine ⟨?_, hlen⟩
        rw [val_kmerAt, sliceAt_def]
        exact (List.take_prefix k (u.1.drop j.1)).isInfix.trans (List.drop_suffix j.1 u.1).isInfix
      · rw [← kmerAt_snocWK_of_lt hk u a j.isLt, hj, kmerAt_snocWK_last_reverse]
    · rintro ⟨y, hy, hyrev⟩
      rw [List.mem_subwordSet_iff_exists_take_drop] at hy
      rcases hy with ⟨i, hi, rfl⟩
      have hu : u.1.length = w + k - 1 := u.2
      refine ⟨⟨i, by omega⟩, ?_⟩
      ext1
      rw [kmerAt_snocWK_of_lt hk u a (by omega), val_kmerAt, sliceAt_def]
      apply List.reverse_injective
      rw [hyrev, kmerAt_snocWK_last_reverse]
  rw [← not_iff_not] at hmem
  simpa using hmem

end ReversalAndDescent

section DigitEncodingRemark

/-- Base-$\sigma$ big-endian Horner value of a list of $\sigma$-ary digits. -/
def digitsVal (σ : ℕ) (l : List (Fin σ)) : ℕ :=
  l.foldl (fun acc d ↦ acc * σ + d.1) 0

private lemma foldl_digitsVal_eq (σ : ℕ) (l : List (Fin σ)) (init : ℕ) :
    l.foldl (fun acc d ↦ acc * σ + d.1) init = init * σ ^ l.length + digitsVal σ l := by
  induction l generalizing init with
  | nil => simp [digitsVal]
  | cons d ds ih =>
    simp only [digitsVal, List.foldl_cons, List.length_cons, zero_mul, zero_add] at ih ⊢
    rw [ih (init * σ + d.1), ih d.1]; ring

/-- Prepending a digit `d` shifts the base-$\sigma$ value by $d \cdot \sigma^{|l|}$. -/
theorem digitsVal_cons (σ : ℕ) (d : Fin σ) (l : List (Fin σ)) :
    digitsVal σ (d :: l) = d.1 * σ ^ l.length + digitsVal σ l := by
  simp only [digitsVal, List.foldl_cons, zero_mul, zero_add]
  exact foldl_digitsVal_eq σ l d.1

/-- Appending a digit `a` to the right updates `digitsVal` via `acc * σ + a`. -/
@[simp]
theorem digitsVal_append_singleton (σ : ℕ) (l : List (Fin σ)) (a : Fin σ) :
    digitsVal σ (l ++ [a]) = digitsVal σ l * σ + a.1 := by
  simp [digitsVal]

/-- Every list of `m` $\sigma$-ary digits has `digitsVal σ l < σ ^ m`. -/
theorem digitsVal_lt {σ : ℕ} (l : List (Fin σ)) : digitsVal σ l < σ ^ l.length := by
  induction l with
  | nil => simp [digitsVal]
  | cons d ds ih =>
    rw [digitsVal_cons, List.length_cons, pow_succ']
    calc d.1 * σ ^ ds.length + digitsVal σ ds
        < d.1 * σ ^ ds.length + σ ^ ds.length := Nat.add_lt_add_left ih _
      _ = (d.1 + 1) * σ ^ ds.length := by ring
      _ ≤ σ * σ ^ ds.length := Nat.mul_le_mul_right _ d.isLt

/-- Decoding a base-$\sigma$ integer in `Fin (σ ^ m)` back to `WordLen σ m`. -/
def ofDigitsWord {σ : ℕ} (hσ : 1 ≤ σ) : (m : ℕ) → Fin (σ ^ m) → WordLen σ m
  | 0, _ => WordLen.nil
  | m + 1, n =>
    let q : Fin (σ ^ m) := ⟨n.1 / σ, (Nat.div_lt_iff_lt_mul hσ).mpr (by
      simpa [pow_succ] using n.isLt)⟩
    (ofDigitsWord hσ m q).snoc ⟨n.1 % σ, Nat.mod_lt n.1 hσ⟩

/-- Round-trip identity `digitsVal σ (ofDigitsWord hσ m n).1 = n.1`. -/
theorem digitsVal_ofDigitsWord {σ : ℕ} (hσ : 1 ≤ σ) (m : ℕ) (n : Fin (σ ^ m)) :
    digitsVal σ (ofDigitsWord hσ m n).1 = n.1 := by
  induction m with
  | zero =>
    have hn : n.1 = 0 := by have := n.isLt; simp at this; omega
    have hnil : (WordLen.nil (σ := σ)).1 = [] :=
      List.eq_nil_of_length_eq_zero (WordLen.nil (σ := σ)).2
    simp [ofDigitsWord, hnil, digitsVal, hn]
  | succ m ih =>
    simp only [ofDigitsWord, WordLen.snoc_val, digitsVal_append_singleton, ih]
    exact Nat.div_add_mod' n.1 σ

/-- Round-trip inverse identity for `ofDigitsWord` on `WordLen σ m`. -/
theorem ofDigitsWord_digitsVal {σ : ℕ} (hσ : 1 ≤ σ) (m : ℕ) (u : WordLen σ m) :
    ofDigitsWord hσ m ⟨digitsVal σ u.1, by simpa [u.2] using digitsVal_lt u.1⟩ = u := by
  induction m with
  | zero => exact (WordLen.eq_nil u).symm
  | succ m ih =>
    have hne : u.1 ≠ [] := by intro h; have := u.2; simp [h] at this
    let pre : WordLen σ m := ⟨u.1.dropLast, by simp [u.2]⟩
    let last : Fin σ := u.1.getLast hne
    have hsplit : u.1 = pre.1 ++ [last] := (List.dropLast_append_getLast hne).symm
    have hval : digitsVal σ u.1 = digitsVal σ pre.1 * σ + last.1 := by
      rw [hsplit, digitsVal_append_singleton]
    have hq : (digitsVal σ u.1) / σ = digitsVal σ pre.1 := by
      rw [hval, mul_comm (digitsVal σ pre.1) σ, Nat.mul_add_div hσ, Nat.div_eq_of_lt last.isLt,
        add_zero]
    have hr : (digitsVal σ u.1) % σ = last.1 := by
      rw [hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt last.isLt]
    ext1
    simp only [ofDigitsWord, WordLen.snoc_val]
    have hq' : ofDigitsWord hσ m ⟨digitsVal σ u.1 / σ,
        (Nat.div_lt_iff_lt_mul hσ).mpr (by
          simpa [pow_succ, u.2] using digitsVal_lt u.1)⟩ = pre := by
      convert ih pre using 2; exact Fin.ext hq
    rw [hq', show (⟨digitsVal σ u.1 % σ, Nat.mod_lt _ hσ⟩ : Fin σ) = last from Fin.ext hr,
      ← hsplit]

/-- Canonical $\sigma$-ary integer encoding `WordLen σ m ≃ Fin (σ ^ m)` (Remark in Section 2). -/
def wordLenDigitEquiv {σ m : ℕ} (hσ : 1 ≤ σ) : WordLen σ m ≃ Fin (σ ^ m) where
  toFun u := ⟨digitsVal σ u.1, by simpa [u.2] using digitsVal_lt u.1⟩
  invFun n := ofDigitsWord hσ m n
  left_inv u := ofDigitsWord_digitsVal hσ m u
  right_inv n := Fin.ext (digitsVal_ofDigitsWord hσ m n)

/-- Evaluation of `wordLenDigitEquiv` under appending a character on the right. -/
theorem wordLenDigitEquiv_snoc {σ m : ℕ} (hσ : 1 ≤ σ) (u : WordLen σ m) (a : Fin σ) :
    (wordLenDigitEquiv hσ (u.snoc a)).1 = (wordLenDigitEquiv hσ u).1 * σ + a.1 := by
  simp [wordLenDigitEquiv]

/-- $O(1)$ rolling-window integer shift identity for the $k$-suffix on DFS descent (Remark):
extending `u : WordLen σ (w + k - 1)` by `a : Fin σ` updates the $\sigma$-ary encoding of the
final $k$-mer via `(prev * σ + a) % σ ^ k`. -/
theorem rollingShift_kmerAt {σ k w : ℕ} (hσ : 1 ≤ σ) (hk : 1 ≤ k) (hw : 1 ≤ w)
    (u : WordLen σ (w + k - 1)) (a : Fin σ) :
    (wordLenDigitEquiv hσ (kmerAt k (snocWK hk u a) w (by omega))).1 =
      ((wordLenDigitEquiv hσ (kmerAt k u (w - 1) (by omega))).1 * σ + a.1) % σ ^ k := by
  let prev := (kmerAt k u (w - 1) (by omega)).1
  let next := (kmerAt k (snocWK hk u a) w (by omega)).1
  have hprev_len : prev.length = k := (kmerAt k u (w - 1) (by omega)).2
  have hnext_len : next.length = k := (kmerAt k (snocWK hk u a) w (by omega)).2
  have hprev_ne : prev ≠ [] := by intro h; rw [h] at hprev_len; simp at hprev_len; omega
  have hmid : prev.tail = u.1.drop w := by
    simp only [prev, ← List.drop_one, val_kmerAt, sliceAt_def, List.drop_take, List.drop_drop]
    have hlen : (u.1.drop w).length = k - 1 := by simp [u.2]; omega
    rw [show w - 1 + 1 = w by omega]; exact List.take_of_length_le hlen.le
  have hnext_eq : next = prev.tail ++ [a] := by
    rw [hmid]; simp only [next, val_kmerAt, sliceAt_def, snocWK_val]
    rw [List.drop_append_of_le_length (by rw [u.2]; omega)]
    exact List.take_of_length_le (by simp [u.2]; omega)
  have hlt : digitsVal σ next < σ ^ k := by simpa [hnext_len] using digitsVal_lt next
  have hstep : digitsVal σ prev * σ + a.1 =
      (prev.head hprev_ne).1 * σ ^ k + digitsVal σ next := by
    conv_lhs => rw [← List.cons_head_tail hprev_ne, digitsVal_cons]
    rw [hnext_eq, digitsVal_append_singleton, show prev.tail.length = k - 1 by simp [hprev_len],
      add_mul, mul_assoc, ← pow_succ, show k - 1 + 1 = k by omega]
    ring
  change digitsVal σ next = (digitsVal σ prev * σ + a.1) % σ ^ k
  rw [hstep, add_comm ((prev.head hprev_ne).1 * σ ^ k), mul_comm ((prev.head hprev_ne).1),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

end DigitEncodingRemark

section TruncSuffixTree

/-- Explicit node in the truncated compressed suffix tree of $\overleftarrow{x}\$$ (depth $\le k$).
Characters in `Fin σ` are embedded via `Fin.castSucc`, and `Fin.last σ` encodes `$`. -/
structure TruncNode (σ : ℕ) where
  /-- String depth ($\le k$) of the explicit node. -/
  depth : ℕ
  /-- Prefix length witnessing an occurrence of this node's path label in `chars`. -/
  pos : ℕ
  /-- Parent node index (`none` for the root `0`). -/
  parent : Option ℕ
  /-- First character on the incoming edge from `parent` (`Fin.last σ` for `$`). -/
  firstChar : Fin (σ + 1)
  /-- Child pointers indexed by the first edge character in `Fin σ ⊕ {$}`. -/
  children : Vector (Option ℕ) (σ + 1)
  /-- Cached Weiner hard-link pointers indexed by `a : Fin σ`. -/
  hardLink : Vector (Option ℕ) σ
  deriving DecidableEq

/-- Active truncated Weiner suffix-tree state during the prefix-tree DFS. -/
structure TruncSuffixState (σ : ℕ) where
  /-- Characters along the active prefix-tree path $x$. -/
  chars : Array (Fin σ)
  /-- Arena of explicit nodes in the truncated suffix tree of $\overleftarrow{x}\$$. -/
  nodes : Array (TruncNode σ)
  /-- Node index representing the truncated prefix of the longest suffix $\overleftarrow{x}\$$. -/
  lastLeaf : ℕ
  /-- Number of distinct $k$-mers occurring in the current prefix $x$. -/
  kmersCount : ℕ
  deriving DecidableEq

/-- Constant-size $O(1)$ undo frame recorded per prefix-tree edge on the DFS stack. -/
inductive UndoFrame (σ : ℕ) where
  | hitLeaf (oldLastLeaf oldKmers : ℕ) (a : Fin σ) (hlSet : Option ℕ)
  | attachLeaf (oldLastLeaf oldKmers oldNC : ℕ) (a : Fin σ) (pCur : ℕ)
      (nlFc : Fin (σ + 1)) (hlSet : Option ℕ)
  | splitLeaf (oldLastLeaf oldKmers oldNC : ℕ) (a : Fin σ) (pCur q : ℕ)
      (oldQFc : Fin (σ + 1)) (hlSet : Option ℕ)
  deriving DecidableEq

/-- Character at offset `d` in the suffix `(chars.take pos).reverse ++ [$]`. -/
def suffixCharAt {σ : ℕ} (chars : Array (Fin σ)) (pos d : ℕ) : Fin (σ + 1) :=
  if d < pos && pos ≤ chars.size then
    match chars[pos - 1 - d]? with
    | some c => c.castSucc
    | none => Fin.last σ
  else
    Fin.last σ

/-- Construct an unlinked `TruncNode` at string depth `depth` and witness position `pos`. -/
def mkTruncNode (σ depth pos : ℕ) (parent : Option ℕ) (fc : Fin (σ + 1)) : TruncNode σ :=
  { depth := depth, pos := pos, parent := parent, firstChar := fc,
    children := Vector.replicate (σ + 1) none, hardLink := Vector.replicate σ none }

/-- Initial truncated suffix tree for the empty string `ε` (root `0` and `$`-leaf `1`). -/
def initTruncState (σ : ℕ) : TruncSuffixState σ :=
  let root0 := mkTruncNode σ 0 0 none (Fin.last σ)
  let root := { root0 with children := root0.children.set (Fin.last σ) (some 1) }
  { chars := #[], nodes := #[root, mkTruncNode σ 1 0 (some 0) (Fin.last σ)],
    lastLeaf := 1, kmersCount := 0 }

/-- Bounded upward ancestor scan for the deepest ancestor with `hardLink[a] ≠ none`, returning
the target node (or `0` for root) and the actual number of ancestors inspected (`≤ fuel`). -/
def walkUpHardLink {σ : ℕ} (nodes : Array (TruncNode σ)) (a : Fin σ) :
    Option ℕ → ℕ → ℕ × ℕ
  | none, _ => (0, 0)
  | some _, 0 => (0, 0)
  | some idx, fuel + 1 =>
    match nodes[idx]? with
    | some nd =>
      match nd.hardLink.get a with
      | some target => (target, 1)
      | none =>
        let (t, s) := walkUpHardLink nodes a nd.parent fuel
        (t, s + 1)
    | none => (0, 1)

/-- Outcome of matching a new length-`newDepth` prefix downward from an explicit node. -/
inductive MatchOutcome (σ : ℕ) where
  | hitLeaf (leafIdx : ℕ)
  | attach (parentIdx : ℕ)
  | splitEdge (parentIdx childIdx splitDepth : ℕ)

/-- Unified downward matching loop from `pCur` (with active edge state `edgeOpt`) up to
`newDepth ≤ k`, decrementing `fuel` on every node hop and character comparison. -/
def matchDown {σ : ℕ} (chars : Array (Fin σ)) (nodes : Array (TruncNode σ))
    (newPos newDepth pCur : ℕ) : Option (ℕ × ℕ) → ℕ → MatchOutcome σ × ℕ
  | _, 0 => (.hitLeaf pCur, 0)
  | none, fuel + 1 =>
    match nodes[pCur]? with
    | some pNd =>
      if pNd.depth < newDepth then
        let c := suffixCharAt chars newPos pNd.depth
        match pNd.children.get c with
        | none => (.attach pCur, 1)
        | some q =>
          let (res, s) := matchDown chars nodes newPos newDepth pCur (some (q, pNd.depth + 1)) fuel
          (res, s + 1)
      else (.hitLeaf pCur, 1)
    | none => (.hitLeaf pCur, 1)
  | some (q, d), fuel + 1 =>
    match nodes[q]? with
    | some qNd =>
      if d < qNd.depth && d < newDepth then
        if suffixCharAt chars newPos d != suffixCharAt chars qNd.pos d then
          (.splitEdge pCur q d, 1)
        else
          let (res, s) := matchDown chars nodes newPos newDepth pCur (some (q, d + 1)) fuel
          (res, s + 1)
      else if newDepth ≤ qNd.depth then
        (.hitLeaf q, 1)
      else
        let (res, s) := matchDown chars nodes newPos newDepth q none fuel
        (res, s + 1)
    | none => (.attach pCur, 1)

/-- Update `children[c]` of node `idx` in `nodes`. -/
def setNodeChild {σ : ℕ} (nodes : Array (TruncNode σ)) (idx : ℕ) (c : Fin (σ + 1))
    (val : Option ℕ) : Array (TruncNode σ) :=
  nodes.modify idx fun nd ↦ { nd with children := nd.children.set c val }

/-- Update `hardLink[a]` of node `idx` in `nodes`. -/
def setNodeHardLink {σ : ℕ} (nodes : Array (TruncNode σ)) (idx : ℕ) (a : Fin σ)
    (val : Option ℕ) : Array (TruncNode σ) :=
  nodes.modify idx fun nd ↦ { nd with hardLink := nd.hardLink.set a val }

/-- Conditionally cache `hardLink[a] := some target` on `candOpt` if it lies in `< oldNC` with
`hardLink[a] = none` and `cond` holds. -/
def cacheHardLink {σ : ℕ} (nodes : Array (TruncNode σ)) (oldNC : ℕ) (candOpt : Option ℕ)
    (cond : TruncNode σ → Bool) (a : Fin σ) (target : ℕ) :
    Array (TruncNode σ) × Option ℕ :=
  match candOpt with
  | some uIdx =>
    if uIdx < oldNC then
      match nodes[uIdx]? with
      | some uNd =>
        if cond uNd && uNd.hardLink.get a == none then
          (setNodeHardLink nodes uIdx a (some target), some uIdx)
        else (nodes, none)
      | none => (nodes, none)
    else (nodes, none)
  | none => (nodes, none)

/-- Truncated Weiner descent step along `a : Fin σ`, returning `(nextState, undoFrame, steps)`. -/
def descendWeiner {σ : ℕ} (k : ℕ) (st : TruncSuffixState σ) (a : Fin σ) :
    TruncSuffixState σ × UndoFrame σ × ℕ :=
  let chars := st.chars.push a
  let nodes0 := st.nodes
  let oldLL := st.lastLeaf
  let oldKmers := st.kmersCount
  let oldNC := nodes0.size
  let newPos := chars.size
  let newDepth := min (newPos + 1) k
  match nodes0[oldLL]? with
  | some oldNd =>
    let oldDepth := oldNd.depth
    let startOpt := if oldDepth == k then oldNd.parent else some oldLL
    let (pStart, s1) := walkUpHardLink nodes0 a startOpt k
    let pStart' := if pStart < oldNC then pStart else 0
    let (outcome, s2) := matchDown chars nodes0 newPos newDepth pStart' none (2 * k + 1)
    let newKmers := if oldDepth == k then oldKmers + 1 else oldKmers
    match outcome with
    | .hitLeaf z =>
      let (nodes1, hlSet) := cacheHardLink nodes0 oldNC startOpt (fun nd ↦ nd.depth + 1 == k) a z
      ({ chars := chars, nodes := nodes1, lastLeaf := z, kmersCount := oldKmers },
        .hitLeaf oldLL oldKmers a hlSet, s1 + s2 + 1)
    | .attach pCur =>
      match nodes0[pCur]? with
      | some pNd =>
        let nlIdx := oldNC
        let nlFc := suffixCharAt chars newPos pNd.depth
        let nl := mkTruncNode σ newDepth newPos (some pCur) nlFc
        let nodes1 := setNodeChild (nodes0.push nl) pCur nlFc (some nlIdx)
        let (nodes2, hlSet) := cacheHardLink nodes1 oldNC startOpt
          (fun nd ↦ (oldDepth < k) || (nd.depth + 1 == k)) a nlIdx
        ({ chars := chars, nodes := nodes2, lastLeaf := nlIdx, kmersCount := newKmers },
          .attachLeaf oldLL oldKmers oldNC a pCur nlFc hlSet, s1 + s2 + 1)
      | none =>
        ({ chars := chars, nodes := nodes0, lastLeaf := oldLL, kmersCount := oldKmers },
          .hitLeaf oldLL oldKmers a none, s1 + s2 + 1)
    | .splitEdge pCur q dSplit =>
      if pCur < oldNC && q < oldNC && pCur != q then
        match nodes0[q]? with
        | some qNd =>
          let splitIdx := oldNC
          let nlIdx := oldNC + 1
          let oldQFc := qNd.firstChar
          let qNewFc := suffixCharAt chars qNd.pos dSplit
          let nlFc := suffixCharAt chars newPos dSplit
          let au0 := mkTruncNode σ dSplit qNd.pos (some pCur) oldQFc
          let au1 :=
            { au0 with children := (au0.children.set qNewFc (some q)).set nlFc (some nlIdx) }
          let nl := mkTruncNode σ newDepth newPos (some splitIdx) nlFc
          let nodes1 := setNodeChild ((nodes0.push au1).push nl) pCur oldQFc (some splitIdx)
          let nodes2 := nodes1.modify q fun nd ↦
            { nd with parent := some splitIdx, firstChar := qNewFc }
          let (nodes3, hlSet) := cacheHardLink nodes2 oldNC startOpt
            (fun nd ↦ (oldDepth < k) || (nd.depth + 1 == k)) a nlIdx
          ({ chars := chars, nodes := nodes3, lastLeaf := nlIdx, kmersCount := newKmers },
            .splitLeaf oldLL oldKmers oldNC a pCur q oldQFc hlSet, s1 + s2 + 1)
        | none =>
          ({ chars := chars, nodes := nodes0, lastLeaf := oldLL, kmersCount := oldKmers },
            .hitLeaf oldLL oldKmers a none, s1 + s2 + 1)
      else
        ({ chars := chars, nodes := nodes0, lastLeaf := oldLL, kmersCount := oldKmers },
          .hitLeaf oldLL oldKmers a none, s1 + s2 + 1)
  | none =>
    ({ chars := chars, nodes := nodes0, lastLeaf := oldLL, kmersCount := oldKmers },
      .hitLeaf oldLL oldKmers a none, 1)

/-- Constant-time ($O(1)$, $1$-step) rollback of `TruncSuffixState` upon ascending in the DFS. -/
def ascendWeiner {σ : ℕ} (st : TruncSuffixState σ) (frame : UndoFrame σ) :
    TruncSuffixState σ × ℕ :=
  match frame with
  | .hitLeaf oldLL oldKmers a hlSet =>
    let nodes1 := match hlSet with
      | some uIdx => setNodeHardLink st.nodes uIdx a none
      | none => st.nodes
    ({ chars := st.chars.pop, nodes := nodes1, lastLeaf := oldLL, kmersCount := oldKmers }, 1)
  | .attachLeaf oldLL oldKmers _ a pCur nlFc hlSet =>
    let nodes0 := st.nodes.pop
    let nodes1 := match hlSet with
      | some uIdx => setNodeHardLink nodes0 uIdx a none
      | none => nodes0
    let nodes2 := setNodeChild nodes1 pCur nlFc none
    ({ chars := st.chars.pop, nodes := nodes2, lastLeaf := oldLL, kmersCount := oldKmers }, 1)
  | .splitLeaf oldLL oldKmers _ a pCur q oldQFc hlSet =>
    let nodes0 := st.nodes.pop.pop
    let nodes1 := match hlSet with
      | some uIdx => setNodeHardLink nodes0 uIdx a none
      | none => nodes0
    let nodes2 := setNodeChild nodes1 pCur oldQFc (some q)
    let nodes3 := nodes2.modify q fun nd ↦ { nd with parent := some pCur, firstChar := oldQFc }
    ({ chars := st.chars.pop, nodes := nodes3, lastLeaf := oldLL, kmersCount := oldKmers }, 1)

/-- Output and resource accounting of the prefix-tree DFS, accumulating the exact rational sum
`probNum / probDen` of gamechanger probabilities alongside `totalTime` and `maxSpace`. -/
structure DfsResult where
  /-- Numerator of the accumulated rational sum of leaf gamechanger probabilities. -/
  probNum : ℕ
  /-- Positive denominator of the accumulated rational sum of leaf gamechanger probabilities. -/
  probDen : ℕ
  /-- Total elementary operations executed during the DFS traversal. -/
  totalTime : ℕ
  /-- Peak space (`stack.length + nodes.size`) observed across all visited states. -/
  maxSpace : ℕ
  deriving DecidableEq

/-- Recursive prefix-tree DFS of remaining depth `rem` over alphabet `Fin σ`. -/
def dfsNode {σ : ℕ} (k : ℕ) :
    ℕ → TruncSuffixState σ → List (UndoFrame σ) → DfsResult → TruncSuffixState σ × DfsResult
  | 0, st, _, acc => (st, acc)
  | rem + 1, st, stack, acc =>
    (List.finRange σ).foldl
      (fun (cur : TruncSuffixState σ × DfsResult) a ↦
        let st0 := cur.1
        let acc0 := cur.2
        let prevKmers := st0.kmersCount
        let (st1, frame, dSteps) := descendWeiner k st0 a
        let stack1 := frame :: stack
        let sp1 := stack1.length + st1.nodes.size
        let (st2, subAcc) :=
          if rem == 0 then
            let num := if st1.kmersCount == prevKmers + 1 then 2 else 1
            let den := st1.kmersCount
            (st1, { probNum := acc0.probNum * den + num * acc0.probDen
                    probDen := acc0.probDen * den
                    totalTime := acc0.totalTime + dSteps + 1
                    maxSpace := max acc0.maxSpace sp1 })
          else
            dfsNode k rem st1 stack1
              { acc0 with
                totalTime := acc0.totalTime + dSteps
                maxSpace := max acc0.maxSpace sp1 }
        let (stBack, aSteps) := ascendWeiner st2 frame
        (stBack, { subAcc with totalTime := subAcc.totalTime + aSteps }))
      (st, acc)

/-- Execute the prefix-tree DFS of depth `w + k` over `Fin σ` using the truncated Weiner suffix
tree and $O(1)$ undo stack. -/
def dfsPrefixTree (σ k w : ℕ) : DfsResult :=
  let init := initTruncState σ
  let initAcc : DfsResult :=
    { probNum := 0, probDen := 1, totalTime := 1, maxSpace := init.nodes.size }
  (dfsNode k (w + k) init [] initAcc).2

/-- Full algorithm output `(density, totalTime, maxSpace)` for $\mathcal{DR}_\sigma(k, w)$. -/
def computeRandStats (σ k w : ℕ) : ℚ × ℕ × ℕ :=
  let res := dfsPrefixTree σ k w
  ((res.probNum : ℚ) / ((res.probDen : ℚ) * (σ : ℚ) ^ (w + k)), res.totalTime, res.maxSpace)

/-- Expected density $\mathcal{DR}_\sigma(k, w)$ computed by the truncated Weiner prefix-tree DFS
(`t:compute_rand`). -/
def computeRandDensity (σ k w : ℕ) : ℚ :=
  (computeRandStats σ k w).1

/-- Definitional unfolding of `suffixCharAt`. -/
theorem suffixCharAt_def {σ : ℕ} (chars : Array (Fin σ)) (pos d : ℕ) :
    suffixCharAt chars pos d =
      if d < pos && pos ≤ chars.size then
        match chars[pos - 1 - d]? with
        | some c => c.castSucc
        | none => Fin.last σ
      else Fin.last σ := by
  rfl

/-- On an empty character array at `pos = 0`, `suffixCharAt` returns the sentinel `$`. -/
@[simp]
theorem suffixCharAt_empty {σ : ℕ} (d : ℕ) :
    suffixCharAt (#[] : Array (Fin σ)) 0 d = Fin.last σ := by
  rfl

/-- Evaluation of `suffixCharAt` at an in-bounds offset `d < pos ≤ chars.size`. -/
theorem suffixCharAt_eq_of_lt_le {σ : ℕ} (chars : Array (Fin σ)) {pos d : ℕ}
    (hd : d < pos) (hpos : pos ≤ chars.size) :
    suffixCharAt chars pos d = (chars[pos - 1 - d]'(by omega)).castSucc := by
  have hcond : (d < pos && pos ≤ chars.size) = true := by simp [hd, hpos]
  have hget : chars[pos - 1 - d]? = some (chars[pos - 1 - d]'(by omega)) :=
    Array.getElem?_eq_getElem (by omega)
  simp [suffixCharAt, hcond, hget]

/-- Evaluation of `suffixCharAt` at an offset `pos ≤ d` (returns `$`). -/
theorem suffixCharAt_eq_last_of_le {σ : ℕ} (chars : Array (Fin σ)) {pos d : ℕ} (hd : pos ≤ d) :
    suffixCharAt chars pos d = Fin.last σ := by
  have hlt : ¬ d < pos := by omega
  simp [suffixCharAt, hlt]

/-- `depth` field of `mkTruncNode`. -/
@[simp]
theorem mkTruncNode_depth (σ depth pos : ℕ) (parent : Option ℕ) (fc : Fin (σ + 1)) :
    (mkTruncNode σ depth pos parent fc).depth = depth := rfl

/-- `pos` field of `mkTruncNode`. -/
@[simp]
theorem mkTruncNode_pos (σ depth pos : ℕ) (parent : Option ℕ) (fc : Fin (σ + 1)) :
    (mkTruncNode σ depth pos parent fc).pos = pos := rfl

/-- `parent` field of `mkTruncNode`. -/
@[simp]
theorem mkTruncNode_parent (σ depth pos : ℕ) (parent : Option ℕ) (fc : Fin (σ + 1)) :
    (mkTruncNode σ depth pos parent fc).parent = parent := rfl

/-- `firstChar` field of `mkTruncNode`. -/
@[simp]
theorem mkTruncNode_firstChar (σ depth pos : ℕ) (parent : Option ℕ) (fc : Fin (σ + 1)) :
    (mkTruncNode σ depth pos parent fc).firstChar = fc := rfl

/-- `children` field of `mkTruncNode`. -/
@[simp]
theorem mkTruncNode_children (σ depth pos : ℕ) (parent : Option ℕ) (fc : Fin (σ + 1)) :
    (mkTruncNode σ depth pos parent fc).children = Vector.replicate (σ + 1) none := rfl

/-- `hardLink` field of `mkTruncNode`. -/
@[simp]
theorem mkTruncNode_hardLink (σ depth pos : ℕ) (parent : Option ℕ) (fc : Fin (σ + 1)) :
    (mkTruncNode σ depth pos parent fc).hardLink = Vector.replicate σ none := rfl

/-- `chars` field of `initTruncState`. -/
@[simp]
theorem initTruncState_chars (σ : ℕ) : (initTruncState σ).chars = #[] := rfl

/-- `nodes.size` of `initTruncState` equals `2`. -/
@[simp]
theorem initTruncState_nodes_size (σ : ℕ) : (initTruncState σ).nodes.size = 2 := rfl

/-- `lastLeaf` index of `initTruncState` equals `1`. -/
@[simp]
theorem initTruncState_lastLeaf (σ : ℕ) : (initTruncState σ).lastLeaf = 1 := rfl

/-- `kmersCount` of `initTruncState` equals `0`. -/
@[simp]
theorem initTruncState_kmersCount (σ : ℕ) : (initTruncState σ).kmersCount = 0 := rfl

/-- Root node `0` in `initTruncState σ`. -/
theorem initTruncState_nodes_getElem_zero {σ : ℕ} (h : 0 < (initTruncState σ).nodes.size) :
    (initTruncState σ).nodes[0]'h =
      { mkTruncNode σ 0 0 none (Fin.last σ) with
        children := (Vector.replicate (σ + 1) none).set (Fin.last σ) (some 1) } := rfl

/-- Initial `$`-leaf node `1` in `initTruncState σ`. -/
theorem initTruncState_nodes_getElem_one {σ : ℕ} (h : 1 < (initTruncState σ).nodes.size) :
    (initTruncState σ).nodes[1]'h = mkTruncNode σ 1 0 (some 0) (Fin.last σ) := rfl

/-- Explicit two-element array representation of `(initTruncState σ).nodes`. -/
theorem initTruncState_nodes_eq (σ : ℕ) :
    (initTruncState σ).nodes =
      #[{ mkTruncNode σ 0 0 none (Fin.last σ) with
            children := (Vector.replicate (σ + 1) none).set (Fin.last σ) (some 1) },
        mkTruncNode σ 1 0 (some 0) (Fin.last σ)] := rfl

/-- Base equation `walkUpHardLink nodes a none fuel = (0, 0)`. -/
@[simp]
theorem walkUpHardLink_none {σ : ℕ} (nodes : Array (TruncNode σ)) (a : Fin σ) (fuel : ℕ) :
    walkUpHardLink nodes a none fuel = (0, 0) := by
  cases fuel <;> rfl

/-- Zero-fuel equation `walkUpHardLink nodes a opt 0 = (0, 0)`. -/
@[simp]
theorem walkUpHardLink_zero {σ : ℕ} (nodes : Array (TruncNode σ)) (a : Fin σ)
    (opt : Option ℕ) : walkUpHardLink nodes a opt 0 = (0, 0) := by
  cases opt <;> rfl

/-- Step equation for `walkUpHardLink nodes a (some idx) (fuel + 1)`. -/
theorem walkUpHardLink_some_succ {σ : ℕ} (nodes : Array (TruncNode σ)) (a : Fin σ)
    (idx fuel : ℕ) :
    walkUpHardLink nodes a (some idx) (fuel + 1) =
      match nodes[idx]? with
      | some nd =>
        match nd.hardLink.get a with
        | some target => (target, 1)
        | none =>
          let (t, s) := walkUpHardLink nodes a nd.parent fuel
          (t, s + 1)
      | none => (0, 1) := by
  rfl

/-- Zero-fuel equation for `matchDown`. -/
@[simp]
theorem matchDown_zero {σ : ℕ} (chars : Array (Fin σ)) (nodes : Array (TruncNode σ))
    (newPos newDepth pCur : ℕ) (edgeOpt : Option (ℕ × ℕ)) :
    matchDown chars nodes newPos newDepth pCur edgeOpt 0 = (.hitLeaf pCur, 0) := by
  rfl

/-- Node-level step equation for `matchDown` when `edgeOpt = none`. -/
theorem matchDown_none_succ {σ : ℕ} (chars : Array (Fin σ)) (nodes : Array (TruncNode σ))
    (newPos newDepth pCur fuel : ℕ) :
    matchDown chars nodes newPos newDepth pCur none (fuel + 1) =
      match nodes[pCur]? with
      | some pNd =>
        if pNd.depth < newDepth then
          let c := suffixCharAt chars newPos pNd.depth
          match pNd.children.get c with
          | none => (.attach pCur, 1)
          | some q =>
            let (res, s) :=
              matchDown chars nodes newPos newDepth pCur (some (q, pNd.depth + 1)) fuel
            (res, s + 1)
        else (.hitLeaf pCur, 1)
      | none => (.hitLeaf pCur, 1) := by
  rfl

/-- Edge-level step equation for `matchDown` when `edgeOpt = some (q, d)`. -/
theorem matchDown_some_succ {σ : ℕ} (chars : Array (Fin σ)) (nodes : Array (TruncNode σ))
    (newPos newDepth pCur q d fuel : ℕ) :
    matchDown chars nodes newPos newDepth pCur (some (q, d)) (fuel + 1) =
      match nodes[q]? with
      | some qNd =>
        if d < qNd.depth && d < newDepth then
          if suffixCharAt chars newPos d != suffixCharAt chars qNd.pos d then
            (.splitEdge pCur q d, 1)
          else
            let (res, s) := matchDown chars nodes newPos newDepth pCur (some (q, d + 1)) fuel
            (res, s + 1)
        else if newDepth ≤ qNd.depth then
          (.hitLeaf q, 1)
        else
          let (res, s) := matchDown chars nodes newPos newDepth q none fuel
          (res, s + 1)
      | none => (.attach pCur, 1) := by
  rfl

/-- Element access on `setNodeChild`. -/
theorem getElem_setNodeChild {σ : ℕ} (nodes : Array (TruncNode σ)) (idx : ℕ)
    (c : Fin (σ + 1)) (val : Option ℕ) (i : ℕ) (hi : i < (setNodeChild nodes idx c val).size) :
    (setNodeChild nodes idx c val)[i]'hi =
      if idx = i then
        { nodes[i]'(by simpa [setNodeChild] using hi) with
          children := (nodes[i]'(by simpa [setNodeChild] using hi)).children.set c val }
      else nodes[i]'(by simpa [setNodeChild] using hi) := by
  simp [setNodeChild, Array.getElem_modify]

/-- Element access on `setNodeHardLink`. -/
theorem getElem_setNodeHardLink {σ : ℕ} (nodes : Array (TruncNode σ)) (idx : ℕ)
    (a : Fin σ) (val : Option ℕ) (i : ℕ) (hi : i < (setNodeHardLink nodes idx a val).size) :
    (setNodeHardLink nodes idx a val)[i]'hi =
      if idx = i then
        { nodes[i]'(by simpa [setNodeHardLink] using hi) with
          hardLink := (nodes[i]'(by simpa [setNodeHardLink] using hi)).hardLink.set a val }
      else nodes[i]'(by simpa [setNodeHardLink] using hi) := by
  simp [setNodeHardLink, Array.getElem_modify]

/-- Evaluation of `cacheHardLink` when the candidate node is `some uIdx`. -/
theorem cacheHardLink_some {σ : ℕ} (nodes : Array (TruncNode σ)) (oldNC uIdx : ℕ)
    (cond : TruncNode σ → Bool) (a : Fin σ) (target : ℕ) :
    cacheHardLink nodes oldNC (some uIdx) cond a target =
      if uIdx < oldNC then
        match nodes[uIdx]? with
        | some uNd =>
          if cond uNd && uNd.hardLink.get a == none then
            (setNodeHardLink nodes uIdx a (some target), some uIdx)
          else (nodes, none)
        | none => (nodes, none)
      else (nodes, none) := by
  rfl

/-- Definitional unfolding of `descendWeiner`. -/
theorem descendWeiner_def {σ : ℕ} (k : ℕ) (st : TruncSuffixState σ) (a : Fin σ) :
    descendWeiner k st a =
      let chars := st.chars.push a
      let nodes0 := st.nodes
      let oldLL := st.lastLeaf
      let oldKmers := st.kmersCount
      let oldNC := nodes0.size
      let newPos := chars.size
      let newDepth := min (newPos + 1) k
      match nodes0[oldLL]? with
      | some oldNd =>
        let oldDepth := oldNd.depth
        let startOpt := if oldDepth == k then oldNd.parent else some oldLL
        let (pStart, s1) := walkUpHardLink nodes0 a startOpt k
        let pStart' := if pStart < oldNC then pStart else 0
        let (outcome, s2) := matchDown chars nodes0 newPos newDepth pStart' none (2 * k + 1)
        let newKmers := if oldDepth == k then oldKmers + 1 else oldKmers
        match outcome with
        | .hitLeaf z =>
          let (nodes1, hlSet) :=
            cacheHardLink nodes0 oldNC startOpt (fun nd ↦ nd.depth + 1 == k) a z
          ({ chars := chars, nodes := nodes1, lastLeaf := z, kmersCount := oldKmers },
            .hitLeaf oldLL oldKmers a hlSet, s1 + s2 + 1)
        | .attach pCur =>
          match nodes0[pCur]? with
          | some pNd =>
            let nlIdx := oldNC
            let nlFc := suffixCharAt chars newPos pNd.depth
            let nl := mkTruncNode σ newDepth newPos (some pCur) nlFc
            let nodes1 := setNodeChild (nodes0.push nl) pCur nlFc (some nlIdx)
            let (nodes2, hlSet) := cacheHardLink nodes1 oldNC startOpt
              (fun nd ↦ (oldDepth < k) || (nd.depth + 1 == k)) a nlIdx
            ({ chars := chars, nodes := nodes2, lastLeaf := nlIdx, kmersCount := newKmers },
              .attachLeaf oldLL oldKmers oldNC a pCur nlFc hlSet, s1 + s2 + 1)
          | none =>
            ({ chars := chars, nodes := nodes0, lastLeaf := oldLL, kmersCount := oldKmers },
              .hitLeaf oldLL oldKmers a none, s1 + s2 + 1)
        | .splitEdge pCur q dSplit =>
          if pCur < oldNC && q < oldNC && pCur != q then
            match nodes0[q]? with
            | some qNd =>
              let splitIdx := oldNC
              let nlIdx := oldNC + 1
              let oldQFc := qNd.firstChar
              let qNewFc := suffixCharAt chars qNd.pos dSplit
              let nlFc := suffixCharAt chars newPos dSplit
              let au0 := mkTruncNode σ dSplit qNd.pos (some pCur) oldQFc
              let au1 :=
                { au0 with
                  children := (au0.children.set qNewFc (some q)).set nlFc (some nlIdx) }
              let nl := mkTruncNode σ newDepth newPos (some splitIdx) nlFc
              let nodes1 := setNodeChild ((nodes0.push au1).push nl) pCur oldQFc (some splitIdx)
              let nodes2 := nodes1.modify q fun nd ↦
                { nd with parent := some splitIdx, firstChar := qNewFc }
              let (nodes3, hlSet) := cacheHardLink nodes2 oldNC startOpt
                (fun nd ↦ (oldDepth < k) || (nd.depth + 1 == k)) a nlIdx
              ({ chars := chars, nodes := nodes3, lastLeaf := nlIdx, kmersCount := newKmers },
                .splitLeaf oldLL oldKmers oldNC a pCur q oldQFc hlSet, s1 + s2 + 1)
            | none =>
              ({ chars := chars, nodes := nodes0, lastLeaf := oldLL, kmersCount := oldKmers },
                .hitLeaf oldLL oldKmers a none, s1 + s2 + 1)
          else
            ({ chars := chars, nodes := nodes0, lastLeaf := oldLL, kmersCount := oldKmers },
              .hitLeaf oldLL oldKmers a none, s1 + s2 + 1)
      | none =>
        ({ chars := chars, nodes := nodes0, lastLeaf := oldLL, kmersCount := oldKmers },
          .hitLeaf oldLL oldKmers a none, 1) := by
  rfl

/-- Evaluation of `ascendWeiner` on a `hitLeaf` undo frame. -/
theorem ascendWeiner_hitLeaf {σ : ℕ} (st : TruncSuffixState σ) (oldLL oldKmers : ℕ)
    (a : Fin σ) (hlSet : Option ℕ) :
    ascendWeiner st (.hitLeaf oldLL oldKmers a hlSet) =
      let nodes1 := match hlSet with
        | some uIdx => setNodeHardLink st.nodes uIdx a none
        | none => st.nodes
      ({ chars := st.chars.pop, nodes := nodes1, lastLeaf := oldLL,
         kmersCount := oldKmers }, 1) := by
  rfl

/-- Evaluation of `ascendWeiner` on an `attachLeaf` undo frame. -/
theorem ascendWeiner_attachLeaf {σ : ℕ} (st : TruncSuffixState σ)
    (oldLL oldKmers oldNC : ℕ) (a : Fin σ) (pCur : ℕ) (nlFc : Fin (σ + 1))
    (hlSet : Option ℕ) :
    ascendWeiner st (.attachLeaf oldLL oldKmers oldNC a pCur nlFc hlSet) =
      let nodes0 := st.nodes.pop
      let nodes1 := match hlSet with
        | some uIdx => setNodeHardLink nodes0 uIdx a none
        | none => nodes0
      let nodes2 := setNodeChild nodes1 pCur nlFc none
      ({ chars := st.chars.pop, nodes := nodes2, lastLeaf := oldLL,
         kmersCount := oldKmers }, 1) := by
  rfl

/-- Evaluation of `ascendWeiner` on a `splitLeaf` undo frame. -/
theorem ascendWeiner_splitLeaf {σ : ℕ} (st : TruncSuffixState σ)
    (oldLL oldKmers oldNC : ℕ) (a : Fin σ) (pCur q : ℕ) (oldQFc : Fin (σ + 1))
    (hlSet : Option ℕ) :
    ascendWeiner st (.splitLeaf oldLL oldKmers oldNC a pCur q oldQFc hlSet) =
      let nodes0 := st.nodes.pop.pop
      let nodes1 := match hlSet with
        | some uIdx => setNodeHardLink nodes0 uIdx a none
        | none => nodes0
      let nodes2 := setNodeChild nodes1 pCur oldQFc (some q)
      let nodes3 := nodes2.modify q fun nd ↦ { nd with parent := some pCur, firstChar := oldQFc }
      ({ chars := st.chars.pop, nodes := nodes3, lastLeaf := oldLL,
         kmersCount := oldKmers }, 1) := by
  rfl

/-- Base case `dfsNode k 0 st stack acc = (st, acc)`. -/
@[simp]
theorem dfsNode_zero {σ : ℕ} (k : ℕ) (st : TruncSuffixState σ)
    (stack : List (UndoFrame σ)) (acc : DfsResult) :
    dfsNode k 0 st stack acc = (st, acc) := by
  rfl

/-- Single-branch `foldl` transition step of `dfsNode k (rem + 1)`. -/
def dfsFoldStep {σ : ℕ} (k rem : ℕ) (stack : List (UndoFrame σ))
    (cur : TruncSuffixState σ × DfsResult) (a : Fin σ) : TruncSuffixState σ × DfsResult :=
  let st0 := cur.1
  let acc0 := cur.2
  let prevKmers := st0.kmersCount
  let (st1, frame, dSteps) := descendWeiner k st0 a
  let stack1 := frame :: stack
  let sp1 := stack1.length + st1.nodes.size
  let (st2, subAcc) :=
    if rem == 0 then
      let num := if st1.kmersCount == prevKmers + 1 then 2 else 1
      let den := st1.kmersCount
      (st1, { probNum := acc0.probNum * den + num * acc0.probDen
              probDen := acc0.probDen * den
              totalTime := acc0.totalTime + dSteps + 1
              maxSpace := max acc0.maxSpace sp1 })
    else
      dfsNode k rem st1 stack1
        { acc0 with
          totalTime := acc0.totalTime + dSteps
          maxSpace := max acc0.maxSpace sp1 }
  let (stBack, aSteps) := ascendWeiner st2 frame
  (stBack, { subAcc with totalTime := subAcc.totalTime + aSteps })

/-- Definitional unfolding of `dfsFoldStep`. -/
theorem dfsFoldStep_def {σ : ℕ} (k rem : ℕ) (stack : List (UndoFrame σ))
    (cur : TruncSuffixState σ × DfsResult) (a : Fin σ) :
    dfsFoldStep k rem stack cur a =
      let st0 := cur.1
      let acc0 := cur.2
      let prevKmers := st0.kmersCount
      let (st1, frame, dSteps) := descendWeiner k st0 a
      let stack1 := frame :: stack
      let sp1 := stack1.length + st1.nodes.size
      let (st2, subAcc) :=
        if rem == 0 then
          let num := if st1.kmersCount == prevKmers + 1 then 2 else 1
          let den := st1.kmersCount
          (st1, { probNum := acc0.probNum * den + num * acc0.probDen
                  probDen := acc0.probDen * den
                  totalTime := acc0.totalTime + dSteps + 1
                  maxSpace := max acc0.maxSpace sp1 })
        else
          dfsNode k rem st1 stack1
            { acc0 with
              totalTime := acc0.totalTime + dSteps
              maxSpace := max acc0.maxSpace sp1 }
      let (stBack, aSteps) := ascendWeiner st2 frame
      (stBack, { subAcc with totalTime := subAcc.totalTime + aSteps }) := by
  rfl

/-- Recursive step equation expressing `dfsNode k (rem + 1)` as a `foldl` of `dfsFoldStep`. -/
theorem dfsNode_succ_eq_foldl {σ : ℕ} (k rem : ℕ) (st : TruncSuffixState σ)
    (stack : List (UndoFrame σ)) (acc : DfsResult) :
    dfsNode k (rem + 1) st stack acc =
      (List.finRange σ).foldl (dfsFoldStep k rem stack) (st, acc) :=
  rfl

/-- Definitional unfolding of `dfsPrefixTree`. -/
theorem dfsPrefixTree_def (σ k w : ℕ) :
    dfsPrefixTree σ k w =
      let init := initTruncState σ
      let initAcc : DfsResult :=
        { probNum := 0, probDen := 1, totalTime := 1, maxSpace := init.nodes.size }
      (dfsNode k (w + k) init [] initAcc).2 := by
  rfl

/-- Definitional unfolding of `computeRandStats`. -/
theorem computeRandStats_def (σ k w : ℕ) :
    computeRandStats σ k w =
      let res := dfsPrefixTree σ k w
      ((res.probNum : ℚ) / ((res.probDen : ℚ) * (σ : ℚ) ^ (w + k)),
        res.totalTime, res.maxSpace) := by
  rfl

/-- Definitional unfolding of `computeRandDensity`. -/
theorem computeRandDensity_def (σ k w : ℕ) :
    computeRandDensity σ k w = (computeRandStats σ k w).1 := by
  rfl

private lemma walkUpHardLink_steps_le {σ : ℕ} (nodes : Array (TruncNode σ)) (a : Fin σ) :
    (opt : Option ℕ) → (fuel : ℕ) → (walkUpHardLink nodes a opt fuel).2 ≤ fuel
  | none, fuel => by simp
  | some _, 0 => by simp
  | some idx, fuel + 1 => by
    simp only [walkUpHardLink]
    cases h : nodes[idx]? with
    | none => dsimp only; omega
    | some nd =>
      dsimp only
      cases hh : nd.hardLink.get a with
      | some _ => dsimp only; omega
      | none =>
        dsimp only
        have ih := walkUpHardLink_steps_le nodes a nd.parent fuel
        omega

private lemma matchDown_steps_le {σ : ℕ} (chars : Array (Fin σ)) (nodes : Array (TruncNode σ))
    (newPos newDepth : ℕ) :
    (pCur : ℕ) → (edgeOpt : Option (ℕ × ℕ)) → (fuel : ℕ) →
      (matchDown chars nodes newPos newDepth pCur edgeOpt fuel).2 ≤ fuel
  | _, _, 0 => by simp
  | pCur, none, fuel + 1 => by
    simp only [matchDown]
    cases h : nodes[pCur]? with
    | none => dsimp only; omega
    | some pNd =>
      dsimp only
      split_ifs
      · cases hc : pNd.children.get (suffixCharAt chars newPos pNd.depth) with
        | none => dsimp only; omega
        | some q =>
          dsimp only
          have ih := matchDown_steps_le chars nodes newPos newDepth pCur
            (some (q, pNd.depth + 1)) fuel
          omega
      · omega
  | pCur, some (q, d), fuel + 1 => by
    simp only [matchDown]
    cases h : nodes[q]? with
    | none => dsimp only; omega
    | some qNd =>
      dsimp only
      split_ifs
      · omega
      · have ih := matchDown_steps_le chars nodes newPos newDepth pCur (some (q, d + 1)) fuel
        omega
      · omega
      · have ih := matchDown_steps_le chars nodes newPos newDepth q none fuel
        omega

/-- `setNodeChild` preserves the number of explicit suffix-tree nodes. -/
@[simp]
theorem size_setNodeChild {σ : ℕ} (nodes : Array (TruncNode σ)) (idx : ℕ) (c : Fin (σ + 1))
    (val : Option ℕ) : (setNodeChild nodes idx c val).size = nodes.size := by
  simp [setNodeChild]

/-- `setNodeHardLink` preserves the number of explicit suffix-tree nodes. -/
@[simp]
theorem size_setNodeHardLink {σ : ℕ} (nodes : Array (TruncNode σ)) (idx : ℕ) (a : Fin σ)
    (val : Option ℕ) : (setNodeHardLink nodes idx a val).size = nodes.size := by
  simp [setNodeHardLink]

/-- `cacheHardLink` preserves the number of explicit suffix-tree nodes. -/
@[simp]
theorem size_cacheHardLink {σ : ℕ} (nodes : Array (TruncNode σ)) (oldNC : ℕ)
    (candOpt : Option ℕ) (cond : TruncNode σ → Bool) (a : Fin σ) (target : ℕ) :
    (cacheHardLink nodes oldNC candOpt cond a target).1.size = nodes.size := by
  cases candOpt with
  | none => rfl
  | some uIdx =>
    simp only [cacheHardLink]
    split_ifs with h1
    · cases nodes[uIdx]? with
      | none => rfl
      | some uNd =>
        dsimp only
        split_ifs <;> simp
    · rfl

/-- Every `ascendWeiner` rollback executes in a single $O(1)$ elementary step. -/
@[simp]
theorem ascendWeiner_steps {σ : ℕ} (st : TruncSuffixState σ) (frame : UndoFrame σ) :
    (ascendWeiner st frame).2 = 1 := by
  cases frame <;> rfl

/-- Per-step time and node-count bounds for `descendWeiner` and `ascendWeiner`:
each descent takes at most $3k + 2$ operations, creates at most $2$ explicit suffix-tree nodes,
and is inverted in $1$ operation with exact node-size restoration by `ascendWeiner`. -/
theorem descend_ascend_resource_bounds {σ : ℕ} (k : ℕ) (st : TruncSuffixState σ) (a : Fin σ) :
    let res := descendWeiner k st a
    res.2.2 ≤ 3 * k + 2 ∧
      res.1.nodes.size ≤ st.nodes.size + 2 ∧
      ∀ st2 : TruncSuffixState σ, st2.nodes.size = res.1.nodes.size →
        (ascendWeiner st2 res.2.1).2 = 1 ∧
        (ascendWeiner st2 res.2.1).1.nodes.size = st.nodes.size := by
  dsimp only [descendWeiner]
  cases hnd : st.nodes[st.lastLeaf]? with
  | none =>
    dsimp only
    refine ⟨by omega, by omega, fun st2 hsz ↦ ⟨rfl, ?_⟩⟩
    simp [ascendWeiner, hsz]
  | some oldNd =>
    dsimp only
    have h1 : (walkUpHardLink st.nodes a
        (if oldNd.depth == k then oldNd.parent else some st.lastLeaf) k).2 ≤ k :=
      walkUpHardLink_steps_le st.nodes a _ k
    rcases hw : walkUpHardLink st.nodes a
        (if oldNd.depth == k then oldNd.parent else some st.lastLeaf) k with ⟨pStart, s1⟩
    rw [hw] at h1
    dsimp only at h1 ⊢
    have h2 : (matchDown (st.chars.push a) st.nodes (st.chars.push a).size
        (min ((st.chars.push a).size + 1) k)
        (if pStart < st.nodes.size then pStart else 0) none (2 * k + 1)).2 ≤ 2 * k + 1 :=
      matchDown_steps_le _ _ _ _ _ none (2 * k + 1)
    rcases hm : matchDown (st.chars.push a) st.nodes (st.chars.push a).size
        (min ((st.chars.push a).size + 1) k)
        (if pStart < st.nodes.size then pStart else 0) none (2 * k + 1) with ⟨outcome, s2⟩
    rw [hm] at h2
    dsimp only at h2 ⊢
    cases outcome with
    | hitLeaf z =>
      dsimp only
      refine ⟨by omega, by simp, fun st2 hsz2 ↦ ⟨rfl, ?_⟩⟩
      simp only [ascendWeiner]
      cases (cacheHardLink _ _ _ _ _ _).2 <;> simp [hsz2]
    | attach pCur =>
      dsimp only
      cases hp : st.nodes[pCur]? with
      | none =>
        dsimp only
        refine ⟨by omega, by omega, fun st2 hsz2 ↦ ⟨rfl, ?_⟩⟩
        simp [ascendWeiner, hsz2]
      | some pNd =>
        dsimp only
        refine ⟨by omega, by simp, fun st2 hsz2 ↦ ⟨rfl, ?_⟩⟩
        simp only [ascendWeiner]
        cases (cacheHardLink _ _ _ _ _ _).2 <;> simp [Array.size_pop, hsz2]
    | splitEdge pCur q dSplit =>
      dsimp only
      by_cases hcond : (decide (pCur < st.nodes.size) && decide (q < st.nodes.size) &&
          pCur != q) = true
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
        cases hq : st.nodes[q]? with
        | none =>
          dsimp only
          refine ⟨by omega, by omega, fun st2 hsz2 ↦ ⟨rfl, ?_⟩⟩
          simp [ascendWeiner, hsz2]
        | some qNd =>
          dsimp only
          refine ⟨by omega, by simp, fun st2 hsz2 ↦ ⟨rfl, ?_⟩⟩
          simp only [ascendWeiner]
          cases (cacheHardLink _ _ _ _ _ _).2 <;> simp [Array.size_pop, hsz2]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        dsimp only
        refine ⟨by omega, by omega, fun st2 hsz2 ↦ ⟨rfl, ?_⟩⟩
        simp [ascendWeiner, hsz2]

/-- Concrete benchmark check at $\sigma = 2, k = 2, w = 2$:
verifies exact `probNum / probDen` (`34 / 3`, so density `(34 / 3) / 16 = 17 / 24`),
`totalTime ≤ 250`, and `maxSpace = 12`. -/
theorem computeRandDensity_benchmark_stats_2_2_2 :
    let res := dfsPrefixTree 2 2 2
    computeRandDensity 2 2 2 = 17 / 24 ∧
      res.totalTime ≤ 250 ∧ res.maxSpace = 12 := by
  have hdec :
      let res := dfsPrefixTree 2 2 2
      res.probNum * 3 = 34 * res.probDen ∧ res.probDen ≠ 0 ∧
        res.totalTime ≤ 250 ∧ res.maxSpace = 12 := by
    decide
  rcases hdec with ⟨hnum, hden, htime, hsp⟩
  refine ⟨?_, htime, hsp⟩
  simp only [computeRandDensity, computeRandStats]
  have hdenQ : ((dfsPrefixTree 2 2 2).probDen : ℚ) ≠ 0 := by exact_mod_cast hden
  have hnumQ : ((dfsPrefixTree 2 2 2).probNum : ℚ) * 3 =
      34 * ((dfsPrefixTree 2 2 2).probDen : ℚ) := by exact_mod_cast hnum
  norm_num
  field_simp
  linarith

end TruncSuffixTree

end Papers.arxiv_2410_16968
