module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Lecroq, Francesco Pio Marino,
   "Efficient Computation of Periods and Covers Using Sampling", arXiv:2407.18216,
   https://arxiv.org/abs/2407.18216. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18216.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Computing Periods and Longest Borders from `CDS` Representations

This module formalizes Section 4 (`\ref{sect-period}`) of Thierry Lecroq and Francesco Pio
Marino, *Efficient Computation of Periods and Covers Using Sampling* (`arXiv:2407.18216`,
`main.tex:1044-1231`), together with the worked examples from
Sections 3–4 (`main.tex:860, 923-945, 1103-1121, 1138-1158`) and compiling witnesses for the
formalization notes on Lemma 3 (`main.tex:1125-1131`) and Figure 4 (`main.tex:1198`).

## Main definitions

* `IsBinaryOn`: predicate stating that every character of a string belongs to `{a, b}`.
* `borderCDSLoop`, `borderCDS`, `periodCDS`: general-alphabet `CDS` border and period algorithms
  (corrected Figure 4, `main.tex:1160-1208`).
* `borderCDSBinary`, `periodCDSBinary`: verification-free binary-alphabet `CDS` border and period
  algorithms (`main.tex:1136`).
* `borderCDSLiteralBuggy`: literal transcription of the early-return loop in Figure 4
  (`main.tex:1198`) used solely to witness the formalization note.

## Main results

* `lemma_sum_right` (Lemma 1, `main.tex:1056`) and `lemma_sum_left` (Lemma 2, `main.tex:1076`):
  rightward and leftward telescoping sums of $\bar{x}$ land on occurrences of the pivot `a`.
* `obs_period_window_sum` (Observation 1, `main.tex:1094`): every length-$\mathrm{per}(\bar{x})$
  window in $\bar{x}$ has constant sum.
* `cds_border_of_isProperBorderLen`: over any alphabet, every non-empty proper border of `x`
  corresponds to a proper border `i` of $\bar{x}$ with $\bar{x}[i] > k$.
* `isProperBorderLen_of_cds_binary`: over a binary alphabet, every proper border `i` of $\bar{x}$
  with $\bar{x}[i] > k$ yields a proper border of `x`.
* `minPeriod_eq_sum_cds_of_same_endpoints` (`main.tex:1101`): for binary `x` of length `≥ 2`
  with `x[0] = x[m - 1] = a`, $\mathrm{per}(x) = \sum_{i=0}^{\mathrm{per}(\bar{x})-1} \bar{x}[i]$.
* `isBorder_auav_iff` and `longestBorder_auav`: repaired characterization for Lemma 3
  (`main.tex:1125-1131`), accompanied by counterexamples to the literal wording.
* `borderCDS_spec`, `periodCDS_spec`, `borderCDSBinary_spec`, `periodCDSBinary_spec`, and
  iteration/comparison bounds (`borderCDSSteps_le`).
-/

public section

namespace Papers.arxiv_2407_18216

open Cslib.Algorithms.Lean.KMP

/-! ## Telescoping `CDS` Sums (Lemmas 1 and 2) -/

/-- Private in-bounds indexing helper for `List.getD`. -/
private theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ}
    (hi : i < l.length) : l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Interval sum of `cds P x` over `Finset.Icc i k` telescopes to `δ(k + 1) - δ(i)`. -/
theorem sum_Icc_cds {α : Type*} {P : α → Bool} {x : List α} {i k : ℕ}
    (hik : i ≤ k) (hk : k < (cds P x).length) :
    (∑ j ∈ Finset.Icc i k, (cds P x).getD j 0) =
      (posSample P x)[k + 1]'(by rw [length_cds] at hk; omega) -
        (posSample P x)[i]'(by rw [length_cds] at hk; omega) := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [Finset.Icc_self, Finset.sum_singleton, getD_eq_getElem_of_lt _ _ hk, getElem_cds hk]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hik with rfl | hlt
    · rw [Finset.Icc_self, Finset.sum_singleton, getD_eq_getElem_of_lt _ _ hk, getElem_cds hk]
    · have hik' : i ≤ k := by omega
      have hk' : k < (cds P x).length := by omega
      have hIcc : Finset.Icc i (k + 1) = insert (k + 1) (Finset.Icc i k) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc i k := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnotmem, ih hik' hk', getD_eq_getElem_of_lt _ _ hk,
        getElem_cds hk]
      have h1 := posSample_mono (by omega : i ≤ k + 1)
        (by rw [length_cds] at hk; omega : k + 1 < (posSample P x).length)
      have h2 := posSample_strictMono (Nat.lt_add_one (k + 1))
        (by rw [length_cds] at hk; omega : k + 2 < (posSample P x).length)
      omega

/-- Range sum of `cds P x` over `Finset.range r` equals `δ(r) - δ(0)`. -/
theorem sum_range_cds {α : Type*} {P : α → Bool} {x : List α} {r : ℕ}
    (hr : r < (posSample P x).length) :
    (∑ j ∈ Finset.range r, (cds P x).getD j 0) =
      (posSample P x)[r]'hr - (posSample P x)[0]'(by omega) := by
  induction r with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.sub_self]
  | succ r ih =>
    have hrcds : r < (cds P x).length := by rw [length_cds]; omega
    rw [Finset.sum_range_succ, ih (by omega), getD_eq_getElem_of_lt _ _ hrcds, getElem_cds hrcds]
    have h0r := posSample_mono (Nat.zero_le r) (by omega : r < (posSample P x).length)
    have hrr := posSample_strictMono (Nat.lt_add_one r) hr
    omega

/-- Range sum of `cdsChar a x` equals `prefixSums (cdsChar a x)` entry `r - 1` when `1 ≤ r`. -/
theorem sum_range_cdsChar_eq_posSampleChar {α : Type*} [DecidableEq α] {a : α} {x : List α}
    (hx : 0 < x.length) (h0 : x[0]'hx = a) {r : ℕ}
    (hr : r < (posSampleChar a x).length) :
    (∑ j ∈ Finset.range r, (cdsChar a x).getD j 0) = (posSampleChar a x)[r]'hr := by
  have hsum : (∑ j ∈ Finset.range r, (cdsChar a x).getD j 0) =
      (posSampleChar a x)[r]'hr - (posSampleChar a x)[0]'(by omega) := sum_range_cds hr
  rw [hsum, (posSampleChar_head_zero hx h0).2 (by omega), Nat.sub_zero]

/-- Rightward telescoping position identity for Lemma 1 (`main.tex:1056`):
`δ(i) + ∑_{j=i}^k x̄[j] = δ(k + 1)` for `i ≤ k < |x̄|`. -/
theorem posSampleChar_add_sum_Icc_cds {α : Type*} [DecidableEq α] {a : α} {x : List α}
    {i k : ℕ} (hik : i ≤ k) (hk : k < (cdsChar a x).length) :
    (posSampleChar a x)[i]'(by
      have hlen := length_cdsChar a x; omega) + ∑ j ∈ Finset.Icc i k, (cdsChar a x).getD j 0 =
      (posSampleChar a x)[k + 1]'(by
        have hlen := length_cdsChar a x; omega) := by
  have hlen := length_cdsChar a x
  have hsum : (∑ j ∈ Finset.Icc i k, (cdsChar a x).getD j 0) =
      (posSampleChar a x)[k + 1]'(by omega) - (posSampleChar a x)[i]'(by omega) :=
    sum_Icc_cds hik hk
  have hmono : (posSampleChar a x)[i]'(by omega) ≤ (posSampleChar a x)[k + 1]'(by omega) :=
    posSampleChar_mono (by omega) (by omega)
  omega

/-- Lemma 1 (`\label{lemma-sum-right}`, `main.tex:1056-1072`): for `i ≤ k < |x̄|`,
`x[δ(i) + ∑_{j=i}^k x̄[j]] = a`. -/
theorem lemma_sum_right {α : Type*} [DecidableEq α] {a : α} {x : List α}
    {i k : ℕ} (hik : i ≤ k) (hk : k < (cdsChar a x).length) :
    x[(posSampleChar a x)[i]'(by
        have hlen : (cdsChar a x).length = (posSampleChar a x).length - 1 := length_cds _ _
        omega) + ∑ j ∈ Finset.Icc i k, (cdsChar a x).getD j 0]'(by
        rw [posSampleChar_add_sum_Icc_cds hik hk]
        exact posSample_getElem_lt _) = a := by
  have heq := posSampleChar_add_sum_Icc_cds hik hk
  simp only [heq]
  exact getElem_posSampleChar_eq _

/-- Leftward telescoping position identity for Lemma 2 (`main.tex:1076`):
`δ(i) - ∑_{j=k}^{i-1} x̄[j] = δ(k)` for `k < i < |ẋ|`. -/
theorem posSampleChar_sub_sum_Icc_cds {α : Type*} [DecidableEq α] {a : α} {x : List α}
    {i k : ℕ} (hki : k < i) (hi : i < (posSampleChar a x).length) :
    (posSampleChar a x)[i]'hi - ∑ j ∈ Finset.Icc k (i - 1), (cdsChar a x).getD j 0 =
      (posSampleChar a x)[k]'(Nat.lt_trans hki hi) := by
  have hlen : (cdsChar a x).length = (posSampleChar a x).length - 1 := length_cds _ _
  have him1 : i - 1 < (cdsChar a x).length := by omega
  have hsum : (∑ j ∈ Finset.Icc k (i - 1), (cdsChar a x).getD j 0) =
      (posSampleChar a x)[i - 1 + 1]'(by omega) - (posSampleChar a x)[k]'(Nat.lt_trans hki hi) :=
    sum_Icc_cds (by omega) him1
  have hidx : (posSampleChar a x)[i - 1 + 1]'(by omega) = (posSampleChar a x)[i]'hi := by
    congr 1; omega
  have hmono : (posSampleChar a x)[k]'(Nat.lt_trans hki hi) ≤ (posSampleChar a x)[i]'hi :=
    posSample_mono (Nat.le_of_lt hki) hi
  omega

/-- Lemma 2 (`\label{lemma-sum-left}`, `main.tex:1076-1092`): for `0 ≤ k < i < |ẋ|` (in particular
for `0 ≤ i ≤ m̄ - 1` and `0 ≤ k ≤ i - 1`), `x[δ(i) - ∑_{j=k}^{i-1} x̄[j]] = a`. -/
theorem lemma_sum_left {α : Type*} [DecidableEq α] {a : α} {x : List α}
    {i k : ℕ} (hki : k < i) (hi : i < (posSampleChar a x).length) :
    x[(posSampleChar a x)[i]'hi - ∑ j ∈ Finset.Icc k (i - 1), (cdsChar a x).getD j 0]'(by
        rw [posSampleChar_sub_sum_Icc_cds hki hi]
        exact posSample_getElem_lt _) = a := by
  have heq := posSampleChar_sub_sum_Icc_cds hki hi
  simp only [heq]
  exact getElem_posSampleChar_eq _

/-! ## Constant Window Sums for Periodic Lists (Observation 1) -/

/-- General window-sum invariance: if `l : List ℕ` has period `p` (`p ≤ l.length`), then every
contiguous window of length `p` has the same sum as the first `p` elements. -/
theorem sum_window_eq_of_isPeriod {l : List ℕ} {p j : ℕ}
    (hper : IsPeriod l p) (hp : p ≤ l.length) (hj : j ≤ l.length - p) :
    (∑ i ∈ Finset.range p, l.getD (j + i) 0) = ∑ i ∈ Finset.range p, l.getD i 0 := by
  induction j with
  | zero =>
    simp only [Nat.zero_add]
  | succ j ih =>
    have hjp : j + p < l.length := by omega
    have hstep : (∑ i ∈ Finset.range p, l.getD (j + 1 + i) 0) =
        ∑ i ∈ Finset.range p, l.getD (j + i) 0 := by
      have h1 := Finset.sum_range_succ (fun i => l.getD (j + i) 0) p
      have h2 := Finset.sum_range_succ' (fun i => l.getD (j + i) 0) p
      have hshift : (∑ i ∈ Finset.range p, l.getD (j + (i + 1)) 0) =
          ∑ i ∈ Finset.range p, l.getD (j + 1 + i) 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; omega
      have hper_eq : l.getD j 0 = l.getD (j + p) 0 := by
        rw [getD_eq_getElem_of_lt _ _ (by omega), getD_eq_getElem_of_lt _ _ hjp]
        exact hper j hjp
      have h12 : (∑ i ∈ Finset.range p, l.getD (j + i) 0) + l.getD (j + p) 0 =
          (∑ i ∈ Finset.range p, l.getD (j + 1 + i) 0) + l.getD j 0 := by
        rw [← h1, h2, hshift]
        simp only [Nat.add_zero]
      omega
    rw [hstep, ih (by omega)]

/-- Observation 1 (`\label{obs1}`, `main.tex:1094-1099`): letting
`k = ∑_{i=0}^{per(x̄)-1} x̄[i]`, every window `∑_{i=0}^{per(x̄)-1} x̄[j + i]` for
`0 ≤ j ≤ m̄ - per(x̄)` (in particular `1 ≤ j ≤ m̄ - per(x̄)`) equals `k`. -/
theorem obs_period_window_sum {α : Type*} [DecidableEq α] {a : α} {x : List α}
    (hcds : cdsChar a x ≠ []) {j : ℕ}
    (hj : j ≤ (cdsChar a x).length - minPeriod (cdsChar a x)) :
    (∑ i ∈ Finset.range (minPeriod (cdsChar a x)), (cdsChar a x).getD (j + i) 0) =
      ∑ i ∈ Finset.range (minPeriod (cdsChar a x)), (cdsChar a x).getD i 0 := by
  have hpos : 0 < (cdsChar a x).length := List.length_pos_iff.mpr hcds
  have hper : IsPeriod (cdsChar a x) (minPeriod (cdsChar a x)) := isPeriod_minPeriod hpos
  have hle : minPeriod (cdsChar a x) ≤ (cdsChar a x).length := Nat.sub_le _ _
  exact sum_window_eq_of_isPeriod hper hle hj

/-- Difference identity from Observation 1: if `p` is a period of `cds P x` (`1 ≤ p ≤ |cds P x|`),
then for every `t ≤ |cds P x| - p`, `δ(t + p) - δ(t) = δ(p) - δ(0)`. -/
theorem posSample_shift_of_isPeriod_cds {α : Type*} {P : α → Bool} {x : List α} {p t : ℕ}
    (hper : IsPeriod (cds P x) p) (hp1 : 1 ≤ p) (hplen : p ≤ (cds P x).length)
    (ht : t ≤ (cds P x).length - p) :
    (posSample P x)[t + p]'(by rw [length_cds] at hplen ht; omega) -
        (posSample P x)[t]'(by rw [length_cds] at hplen ht; omega) =
      (posSample P x)[p]'(by rw [length_cds] at hplen; omega) -
        (posSample P x)[0]'(by rw [length_cds] at hplen; omega) := by
  have hwin := sum_window_eq_of_isPeriod hper hplen ht
  have hleft : (∑ i ∈ Finset.range p, (cds P x).getD (t + i) 0) =
      ∑ j ∈ Finset.Icc t (t + p - 1), (cds P x).getD j 0 := by
    refine Finset.sum_nbij (fun i => t + i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨j - t, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro _ _
      rfl
  rw [hleft, sum_Icc_cds (by omega) (by omega),
    sum_range_cds (by rw [length_cds] at hplen; omega)] at hwin
  have hidx : (posSample P x)[t + p - 1 + 1]'(by rw [length_cds] at hplen ht; omega) =
      (posSample P x)[t + p]'(by rw [length_cds] at hplen ht; omega) := by
    congr 1; omega
  omega

/-! ## Forward Necessity (Arbitrary Alphabet) and Binary Sufficiency -/

/-- A string `x` is binary over `{a, b}` if every character in `x` is either `a` or `b`. -/
@[expose] def IsBinaryOn {α : Type*} (a b : α) (x : List α) : Prop :=
  ∀ c ∈ x, c = a ∨ c = b

/-- Computable decidability of `IsBinaryOn a b x`. -/
instance instDecidableIsBinaryOn {α : Type*} [DecidableEq α] (a b : α) (x : List α) :
    Decidable (IsBinaryOn a b x) :=
  inferInstanceAs (Decidable (∀ c ∈ x, c = a ∨ c = b))

/-- If the pivot `a = x[0]` occurs only once in `x` (so `cdsChar a x = []`), then `x` has no
non-empty proper border (`maxBorderLen x = 0`, `minPeriod x = x.length`). -/
theorem maxBorderLen_eq_zero_of_cdsChar_nil {α : Type*} [DecidableEq α] {x : List α}
    (hx : 0 < x.length) (hcds : cdsChar (x[0]'hx) x = []) :
    maxBorderLen x = 0 ∧ minPeriod x = x.length := by
  have hlen : (cdsChar (x[0]'hx) x).length = (posSampleChar (x[0]'hx) x).length - 1 :=
    length_cds _ _
  rw [hcds, List.length_nil] at hlen
  have h0pos : 0 < (posSampleChar (x[0]'hx) x).length := (posSampleChar_head_zero hx rfl).1
  have hps_len : (posSampleChar (x[0]'hx) x).length = 1 := by omega
  have hmb : maxBorderLen x = 0 := by
    by_contra hne
    have hpb : IsProperBorderLen x (maxBorderLen x) := isProperBorderLen_maxBorderLen hx
    have hper : IsPeriod x (x.length - maxBorderLen x) := (isProperBorderLen_iff_isPeriod.mp hpb).2
    have hp_lt : x.length - maxBorderLen x < x.length := by have := hpb.1; omega
    have hxp : x[x.length - maxBorderLen x]'hp_lt = x[0]'hx := by
      have := hper 0 (by omega)
      simpa only [Nat.zero_add] using this.symm
    have hmem : x.length - maxBorderLen x ∈ posSampleChar (x[0]'hx) x :=
      mem_posSampleChar_iff.mpr ⟨hp_lt, hxp⟩
    obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem
    have hr0 : r = 0 := by omega
    subst hr0
    have hzero := (posSampleChar_head_zero hx rfl).2 h0pos
    have hmb_lt : maxBorderLen x < x.length := hpb.1
    omega
  have hsum : minPeriod x + maxBorderLen x = x.length := minPeriod_add_maxBorderLen x
  exact ⟨hmb, by omega⟩

/-- Key shift lemma for arbitrary alphabets: if `x[0] = a` and `p = δ(q)` (`1 ≤ q ≤ m̄`) is a
period of `x`, then `δ(t + q) = δ(t) + p` for every `t ≤ m̄ - q`. -/
private theorem posSampleChar_add_eq_of_isPeriod {α : Type*} [DecidableEq α] {a : α} {x : List α}
    (hx : 0 < x.length) (h0 : x[0]'hx = a) {p q : ℕ}
    (hq : q < (posSampleChar a x).length)
    (hp_eq : p = (posSampleChar a x)[q]'hq) (hper : IsPeriod x p) :
    ∀ t (ht : t + q < (posSampleChar a x).length),
      (posSampleChar a x)[t + q]'ht = (posSampleChar a x)[t]'(by omega) + p := by
  intro t
  induction t with
  | zero =>
    intro ht
    have hidx : (posSampleChar a x)[0 + q]'ht = (posSampleChar a x)[q]'hq := by
      congr 1; exact Nat.zero_add q
    rw [hidx, (posSampleChar_head_zero hx h0).2 (by omega), Nat.zero_add, hp_eq]
  | succ t ih =>
    intro ht
    have htq : t + q < (posSampleChar a x).length := by omega
    have hprev := ih htq
    have hlt_s : (posSampleChar a x)[t + q]'htq < (posSampleChar a x)[t + 1 + q]'ht :=
      posSampleChar_strictMono (by omega) ht
    have hs_lt_x : (posSampleChar a x)[t + 1 + q]'ht < x.length := posSampleChar_getElem_lt ht
    -- Step 1: Show `δ(t + 1) + p ≤ δ(t + 1 + q)`.
    have hr_lt_x : (posSampleChar a x)[t + 1 + q]'ht - p < x.length := by omega
    have hxr : x[(posSampleChar a x)[t + 1 + q]'ht - p]'hr_lt_x = a := by
      have hadd :
          (posSampleChar a x)[t + 1 + q]'ht - p + p = (posSampleChar a x)[t + 1 + q]'ht := by
        omega
      have heq := hper ((posSampleChar a x)[t + 1 + q]'ht - p) (by omega)
      have hxs : x[(posSampleChar a x)[t + 1 + q]'ht]'hs_lt_x = a := getElem_posSampleChar_eq ht
      simpa only [hadd, hxs] using heq
    have hr_mem : (posSampleChar a x)[t + 1 + q]'ht - p ∈ posSampleChar a x :=
      mem_posSampleChar_iff.mpr ⟨hr_lt_x, hxr⟩
    obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hr_mem
    have htr : t < r := by
      by_contra hle
      have hmono : (posSampleChar a x)[r]'hr ≤ (posSampleChar a x)[t]'(by omega) :=
        posSampleChar_mono (Nat.le_of_not_lt hle) (by omega)
      omega
    have hle1 : (posSampleChar a x)[t + 1]'(by omega) ≤ (posSampleChar a x)[r]'hr :=
      posSampleChar_mono (by omega) hr
    have hge : (posSampleChar a x)[t + 1]'(by omega) + p ≤ (posSampleChar a x)[t + 1 + q]'ht := by
      omega
    -- Step 2: Show `δ(t + 1 + q) ≤ δ(t + 1) + p`.
    have hlt2 : (posSampleChar a x)[t + 1]'(by omega) + p < x.length := by omega
    have hx_next : x[(posSampleChar a x)[t + 1]'(by omega) + p]'hlt2 = a := by
      have := hper ((posSampleChar a x)[t + 1]'(by omega)) hlt2
      rw [← this]
      exact getElem_posSampleChar_eq (by omega)
    have hmem2 : (posSampleChar a x)[t + 1]'(by omega) + p ∈ posSampleChar a x :=
      mem_posSampleChar_iff.mpr ⟨hlt2, hx_next⟩
    obtain ⟨u, hu, hueq⟩ := List.getElem_of_mem hmem2
    have htqu : t + q < u := by
      by_contra hle
      have hmono : (posSampleChar a x)[u]'hu ≤ (posSampleChar a x)[t + q]'htq :=
        posSampleChar_mono (Nat.le_of_not_lt hle) htq
      have hst : (posSampleChar a x)[t]'(by omega) < (posSampleChar a x)[t + 1]'(by omega) :=
        posSampleChar_strictMono (Nat.lt_add_one t) (by omega)
      omega
    have hle2 : (posSampleChar a x)[t + 1 + q]'ht ≤ (posSampleChar a x)[u]'hu :=
      posSampleChar_mono (by omega) hu
    omega

/-- General-alphabet necessity theorem: if `x[0] = a` and `b` is a non-empty proper border length
of `x`, then `cdsChar a x` is non-empty and there exists `i < (cdsChar a x).length` such that:
1. `i` is a proper border length of `cdsChar a x`,
2. `trailingNonPivot a x < (cdsChar a x)[i]`,
3. `x.length - b = (posSampleChar a x)[(cdsChar a x).length - i]`. -/
theorem cds_border_of_isProperBorderLen {α : Type*} [DecidableEq α] {a : α} {x : List α} {b : ℕ}
    (hx : 0 < x.length) (h0 : x[0]'hx = a) (hb0 : 0 < b) (hb : IsProperBorderLen x b) :
    ∃ (i : ℕ) (hi : i < (cdsChar a x).length),
      IsProperBorderLen (cdsChar a x) i ∧
      trailingNonPivot a x < (cdsChar a x)[i]'hi ∧
      x.length - b = (posSampleChar a x)[(cdsChar a x).length - i]'(by
        have hlen : (cdsChar a x).length = (posSampleChar a x).length - 1 := length_cds _ _
        omega) := by
  have hper : IsPeriod x (x.length - b) := (isProperBorderLen_iff_isPeriod.mp hb).2
  have hp_lt : x.length - b < x.length := by have := hb.1; omega
  have hxp : x[x.length - b]'hp_lt = a := by
    have := hper 0 (by omega)
    simpa only [Nat.zero_add, h0] using this.symm
  have hmem : x.length - b ∈ posSampleChar a x := mem_posSampleChar_iff.mpr ⟨hp_lt, hxp⟩
  obtain ⟨q, hq, hq_eq⟩ := List.getElem_of_mem hmem
  have hps_pos : 0 < (posSampleChar a x).length := Nat.zero_lt_of_lt hq
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq0' : q = 0 := by omega
    subst hq0'
    have hzero := (posSampleChar_head_zero hx h0).2 hps_pos
    have := hb.1
    omega
  have hlen : (cdsChar a x).length = (posSampleChar a x).length - 1 := length_cds _ _
  have hi : (cdsChar a x).length - q < (cdsChar a x).length := by omega
  have hshift := posSampleChar_add_eq_of_isPeriod hx h0 hq hq_eq.symm hper
  refine ⟨(cdsChar a x).length - q, hi, ?_, ?_, ?_⟩
  · -- Step 1: `q` is a period of `cdsChar a x`, so `m̄ - q` is a proper border length.
    refine isProperBorderLen_iff_isPeriod.mpr ⟨hi, ?_⟩
    have hsub : (cdsChar a x).length - ((cdsChar a x).length - q) = q := by omega
    rw [hsub]
    intro t ht
    rw [getElem_cdsChar (by omega : t < (cdsChar a x).length), getElem_cdsChar ht]
    have h1 := hshift t (by omega)
    have h2 := hshift (t + 1) (by omega)
    have hidx : (posSampleChar a x)[t + 1 + q]'(by omega) =
        (posSampleChar a x)[t + q + 1]'(by omega) := by congr 1; omega
    omega
  · -- Step 2: `trailingNonPivot a x < (cdsChar a x)[m̄ - q]`.
    rw [trailingNonPivot_eq_sub_last hps_pos, getElem_cdsChar hi]
    have hlast_shift := hshift ((cdsChar a x).length - q) (by omega)
    have hidx : (posSampleChar a x)[(cdsChar a x).length - q + q]'(by omega) =
        (posSampleChar a x)[(posSampleChar a x).length - 1]'(by omega) := by
      congr 1; omega
    by_contra hle
    have hlt_x : (posSampleChar a x)[(cdsChar a x).length - q + 1]'(by omega) +
        (x.length - b) < x.length := by
      have hlast_lt : (posSampleChar a x)[(posSampleChar a x).length - 1]'(by omega) < x.length :=
        posSampleChar_getElem_lt _
      omega
    have hxa : x[(posSampleChar a x)[(cdsChar a x).length - q + 1]'(by omega) +
        (x.length - b)]'hlt_x = a := by
      have := hper ((posSampleChar a x)[(cdsChar a x).length - q + 1]'(by omega)) hlt_x
      rw [← this]
      exact getElem_posSampleChar_eq _
    have hgt_last : (posSampleChar a x)[(posSampleChar a x).length - 1]'(by omega) <
        (posSampleChar a x)[(cdsChar a x).length - q + 1]'(by omega) + (x.length - b) := by
      have hst := posSampleChar_strictMono (Nat.lt_add_one ((cdsChar a x).length - q))
        (by omega : (cdsChar a x).length - q + 1 < (posSampleChar a x).length)
      omega
    exact getElem_ne_of_gt_last_posSampleChar hps_pos hlt_x hgt_last hxa
  · -- Step 3: `x.length - b = δ(m̄ - (m̄ - q)) = δ(q)`.
    rw [← hq_eq]
    congr 1; omega

/-- Binary-alphabet sufficiency theorem: for a binary string `x` over `{a, b_char}` with `x[0] = a`,
every proper border length `i` of `cdsChar a x` satisfying `trailingNonPivot a x < (cdsChar a x)[i]`
yields a valid non-empty proper border length `x.length - δ(m̄ - i)` of `x`. -/
theorem isProperBorderLen_of_cds_binary {α : Type*} [DecidableEq α] {a b_char : α} {x : List α}
    (hbin : IsBinaryOn a b_char x) (hx : 0 < x.length) (h0 : x[0]'hx = a)
    {i : ℕ} (hi : i < (cdsChar a x).length) (hpb : IsProperBorderLen (cdsChar a x) i)
    (hk : trailingNonPivot a x < (cdsChar a x)[i]'hi) :
    let q := (cdsChar a x).length - i
    let p := (posSampleChar a x)[q]'(by
      have hlen := length_cdsChar a x
      omega)
    0 < x.length - p ∧ IsProperBorderLen x (x.length - p) := by
  have hlen := length_cdsChar a x
  have hps_pos : 0 < (posSampleChar a x).length := by omega
  set q := (cdsChar a x).length - i
  have hq1 : 1 ≤ q := by omega
  have hqlen : q ≤ (cdsChar a x).length := by omega
  have hq_lt : q < (posSampleChar a x).length := by omega
  set p := (posSampleChar a x)[q]'hq_lt
  have hp_pos : 0 < p := by
    have hst := posSampleChar_strictMono hq1 hq_lt
    have hzero := (posSampleChar_head_zero hx h0).2 hps_pos
    omega
  have hp_lt : p < x.length := posSampleChar_getElem_lt hq_lt
  have hper_cds : IsPeriod (cdsChar a x) q := (isProperBorderLen_iff_isPeriod.mp hpb).2
  have hshift : ∀ t (ht : t ≤ i),
      (posSampleChar a x)[t + q]'(by omega) = (posSampleChar a x)[t]'(by omega) + p := by
    intro t ht
    have hlen_raw : (cds (fun c => decide (c = a)) x).length = (cdsChar a x).length := rfl
    have hdif : (posSampleChar a x)[t + q]'(by omega) - (posSampleChar a x)[t]'(by omega) =
        (posSampleChar a x)[q]'hq_lt - (posSampleChar a x)[0]'hps_pos :=
      posSample_shift_of_isPeriod_cds (P := fun c => decide (c = a)) (x := x)
        hper_cds hq1 (hlen_raw.symm ▸ hqlen) (by omega)
    have hzero := (posSampleChar_head_zero hx h0).2 hps_pos
    have hmono := posSampleChar_mono (by omega : t ≤ t + q)
      (by omega : t + q < (posSampleChar a x).length)
    omega
  -- Key bound: `δ(i + 1) + p ≥ x.length`.
  have hbound : x.length ≤ (posSampleChar a x)[i + 1]'(by omega) + p := by
    rw [trailingNonPivot_eq_sub_last hps_pos, getElem_cdsChar hi] at hk
    have hsi := hshift i le_rfl
    have hidx : (posSampleChar a x)[i + q]'(by omega) =
        (posSampleChar a x)[(posSampleChar a x).length - 1]'(by omega) := by
      congr 1; omega
    have hlast_lt : (posSampleChar a x)[(posSampleChar a x).length - 1]'(by omega) < x.length :=
      posSampleChar_getElem_lt _
    omega
  -- Show `IsPeriod x p` using binary alphabet characterization.
  have hper_x : IsPeriod x p := by
    intro r hrp
    have hr : r < x.length := by omega
    have hiff : x[r]'hr = a ↔ x[r + p]'hrp = a := by
      constructor
      · intro hra
        obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem (mem_posSampleChar_iff.mpr ⟨hr, hra⟩)
        have hti : t ≤ i := by
          by_contra hgt
          have hmono := posSampleChar_mono (by omega : i + 1 ≤ t) ht
          omega
        have hst := hshift t hti
        have heq : r + p = (posSampleChar a x)[t + q]'(by omega) := by omega
        simp only [heq]
        exact getElem_posSampleChar_eq _
      · intro hrpa
        obtain ⟨s, hs, hseq⟩ := List.getElem_of_mem (mem_posSampleChar_iff.mpr ⟨hrp, hrpa⟩)
        have hqs : q ≤ s := by
          by_contra hlt
          have hst := posSampleChar_strictMono (Nat.lt_of_not_ge hlt) hq_lt
          omega
        have hst := hshift (s - q) (by omega)
        have hidx : (posSampleChar a x)[s - q + q]'(by omega) = (posSampleChar a x)[s]'hs := by
          congr 1; omega
        have heq : r = (posSampleChar a x)[s - q]'(by omega) := by omega
        simp only [heq]
        exact getElem_posSampleChar_eq _
    rcases hbin (x[r]'hr) (List.getElem_mem hr) with ha | hb
    · rw [ha, (hiff.mp ha).symm]
    · rcases hbin (x[r + p]'hrp) (List.getElem_mem hrp) with ha' | hb'
      · rw [hiff.mpr ha', ha']
      · rw [hb, hb']
  change 0 < x.length - p ∧ IsProperBorderLen x (x.length - p)
  refine ⟨by omega, isProperBorderLen_iff_isPeriod.mpr ⟨by omega, ?_⟩⟩
  have hsub : x.length - (x.length - p) = p := by omega
  rwa [hsub]

/-- Binary same-endpoint period theorem (`main.tex:1101`): for a binary string `x` over `{a, b}`
of length `m ≥ 2` with `x[0] = x[m - 1] = a`, the minimum period of `x` equals the sum of the
first `per(x̄)` elements of `x̄`. -/
theorem minPeriod_eq_sum_cds_of_same_endpoints {α : Type*} [DecidableEq α] {a b_char : α}
    {x : List α} (hbin : IsBinaryOn a b_char x) (hx2 : 2 ≤ x.length)
    (h0 : x[0]'(by omega) = a) (hlast : x[x.length - 1]'(by omega) = a) :
    minPeriod x =
      ∑ i ∈ Finset.range (minPeriod (cdsChar a x)), (cdsChar a x).getD i 0 := by
  have hx : 0 < x.length := by omega
  have hmemLast : x.length - 1 ∈ posSampleChar a x :=
    mem_posSampleChar_iff.mpr ⟨by omega, hlast⟩
  have hps_ge2 : 2 ≤ (posSampleChar a x).length := by
    obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmemLast
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr0' : r = 0 := by omega
      subst hr0'
      have hzero := (posSampleChar_head_zero hx h0).2 (by omega)
      omega
    omega
  have hlen := length_cdsChar a x
  have hcds_pos : 0 < (cdsChar a x).length := by omega
  set cbar := cdsChar a x
  set pbar := minPeriod cbar
  have hpbar_le : pbar ≤ cbar.length := Nat.sub_le _ _
  have hpbar_pos : 0 < pbar := minPeriod_pos hcds_pos
  have hsum_eq : (∑ i ∈ Finset.range pbar, cbar.getD i 0) =
      (posSampleChar a x)[pbar]'(by omega) :=
    sum_range_cdsChar_eq_posSampleChar hx h0 (by omega)
  rw [hsum_eq]
  have hk0 : trailingNonPivot a x = 0 := trailingNonPivot_eq_zero_of_last hx hlast
  -- Upper bound: `minPeriod x ≤ δ(pbar)`.
  have hle_upper : minPeriod x ≤ (posSampleChar a x)[pbar]'(by omega) := by
    have hibar : maxBorderLen cbar < cbar.length := maxBorderLen_lt_length hcds_pos
    have hpb_bar : IsProperBorderLen cbar (maxBorderLen cbar) :=
      isProperBorderLen_maxBorderLen hcds_pos
    have hk_lt : trailingNonPivot a x < cbar[maxBorderLen cbar]'hibar := by
      rw [hk0]
      exact cdsChar_getElem_pos hibar
    have hres := isProperBorderLen_of_cds_binary hbin hx h0 hibar hpb_bar hk_lt
    have hper_x : IsPeriod x ((posSampleChar a x)[pbar]'(by omega)) := by
      have h1 := (isProperBorderLen_iff_isPeriod.mp hres.2).2
      have hp_lt : (posSampleChar a x)[cbar.length - maxBorderLen cbar]'(by omega) < x.length :=
        posSampleChar_getElem_lt _
      have hidx : (posSampleChar a x)[cbar.length - maxBorderLen cbar]'(by omega) =
          (posSampleChar a x)[pbar]'(by omega) := by congr 1
      have h2 : x.length - (x.length - (posSampleChar a x)[cbar.length - maxBorderLen cbar]'(by
          omega)) = (posSampleChar a x)[pbar]'(by omega) := by omega
      rwa [h2] at h1
    have hp_pos : 0 < (posSampleChar a x)[pbar]'(by omega) := by
      have hst := posSampleChar_strictMono hpbar_pos (by omega : pbar < (posSampleChar a x).length)
      have hzero := (posSampleChar_head_zero hx h0).2 (by omega)
      omega
    exact minPeriod_le_of_isPeriod hp_pos hper_x
  -- Lower bound: `δ(pbar) ≤ minPeriod x`.
  have hle_lower : (posSampleChar a x)[pbar]'(by omega) ≤ minPeriod x := by
    by_cases hmb0 : maxBorderLen x = 0
    · have hsum_x : minPeriod x + maxBorderLen x = x.length := minPeriod_add_maxBorderLen x
      have hlt_x : (posSampleChar a x)[pbar]'(by omega) < x.length := posSampleChar_getElem_lt _
      omega
    · have hpb_x : IsProperBorderLen x (maxBorderLen x) := isProperBorderLen_maxBorderLen hx
      obtain ⟨i, hi, hpb_i, _, heq⟩ :=
        cds_border_of_isProperBorderLen hx h0 (Nat.pos_of_ne_zero hmb0) hpb_x
      have hi_le : i ≤ maxBorderLen cbar := le_maxBorderLen_of_isProperBorderLen hpb_i
      have hsum_bar : pbar + maxBorderLen cbar = cbar.length := minPeriod_add_maxBorderLen cbar
      have hcbar_len : cbar.length = (cdsChar a x).length := rfl
      have hmono := posSampleChar_mono (by omega : pbar ≤ (cdsChar a x).length - i)
        (by omega : (cdsChar a x).length - i < (posSampleChar a x).length)
      have hmin_eq : minPeriod x = x.length - maxBorderLen x := rfl
      omega
  omega

/-! ## Repaired Lemma 3 (`\label{lemma-border}`, `main.tex:1125-1131`) -/

/-- Exact characterization of non-empty proper borders of `x = a u a b^k` (`b ≠ a`),
repairing the literal statement of Lemma 3 (`main.tex:1125-1127`):
a non-empty string `w` is a proper border of `a u a b^k` iff `w = u' b^k` for some non-empty proper
border `u'` of `a u a` followed in `a u a` by `b^k` (i.e. `u' ++ b^k <+: a u a`). -/
theorem isBorder_auav_iff {α : Type*} {a b : α} (hab : a ≠ b) {u : List α} {k : ℕ}
    {w : List α} (hw : w ≠ []) :
    let y := [a] ++ u ++ [a]
    let v := List.replicate k b
    IsBorder w (y ++ v) ↔
      ∃ u', u' ≠ [] ∧ IsBorder u' y ∧ u' ++ v <+: y ∧ w = u' ++ v := by
  intro y v
  constructor
  · rintro ⟨hpref, hsuf, hne⟩
    -- `w` starts with `a` because it is a non-empty prefix of `y ++ v` starting with `a`.
    have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw
    have hw0 : w[0]'hw_pos = a := by
      have hy0 : (y ++ v)[0]'(by simp [y]) = a := by simp [y]
      have := hpref.getElem hw_pos
      simpa only [hy0] using this
    -- `w` cannot have length `≤ k`, otherwise `w` would be a suffix of `v = b^k` and `w[0] = b`.
    have hw_gt_k : k < w.length := by
      by_contra hle
      have hwsuf_v : w <:+ v :=
        List.suffix_of_suffix_length_le hsuf (List.suffix_append y v) (by simp [v]; omega)
      have ha_mem : a ∈ v := hwsuf_v.subset (hw0 ▸ List.getElem_mem hw_pos)
      exact hab (List.eq_of_mem_replicate ha_mem)
    -- Therefore `v` is a suffix of `w`; write `w = u' ++ v`.
    have hv_suf_w : v <:+ w :=
      List.suffix_of_suffix_length_le (List.suffix_append y v) hsuf (by simp [v]; omega)
    obtain ⟨u', hu'⟩ := hv_suf_w
    have hu'_ne : u' ≠ [] := by
      intro hnil
      subst hnil
      have : w.length = k := by rw [← hu']; simp [v]
      omega
    have hu'_suf_y : u' <:+ y := by
      rcases hsuf with ⟨s, hs⟩
      rw [← hu', ← List.append_assoc] at hs
      exact ⟨s, List.append_inj_left' hs rfl⟩
    have hu'_lt : u'.length < y.length := by
      have hlen_le : w.length ≤ (y ++ v).length := hpref.length_le
      have hlen_lt : w.length < (y ++ v).length := by
        rcases Nat.lt_or_eq_of_le hlen_le with hlt | heq
        · exact hlt
        · exact absurd (List.prefix_iff_eq_take.mp hpref |>.trans (heq ▸ List.take_length)) hne
      rw [← hu', List.length_append, List.length_append] at hlen_lt
      omega
    have hu'_pref_y : u' <+: y := by
      have h1 : u' <+: y ++ v := (List.prefix_append u' v).trans (hu'.symm ▸ hpref)
      have h2 : u' = (y ++ v).take u'.length := List.prefix_iff_eq_take.mp h1
      rw [List.take_append_of_le_length (Nat.le_of_lt hu'_lt)] at h2
      exact h2 ▸ List.take_prefix u'.length y
    -- Show `u' ++ v <+: y`: its length must be `< y.length` because `y` ends with `a` while
    -- `v` ends with `b`.
    have huv_le_y : (u' ++ v).length ≤ y.length := by
      by_contra hgt
      have hidx_lt : y.length - 1 < (u' ++ v).length := by omega
      have hget_y : (y ++ v)[y.length - 1]'(by simp [y]) = a := by
        rw [List.getElem_append_left (by simp [y])]
        simp [y]
      have hget_w : (u' ++ v)[y.length - 1]'hidx_lt = b := by
        rw [List.getElem_append_right (by omega)]
        exact List.getElem_replicate _
      have hmatch := (hu'.symm ▸ hpref).getElem hidx_lt
      rw [hget_w, hget_y] at hmatch
      exact hab hmatch.symm
    have huv_pref_y : u' ++ v <+: y := by
      have h2 : u' ++ v = (y ++ v).take (u' ++ v).length :=
        List.prefix_iff_eq_take.mp (hu'.symm ▸ hpref)
      rw [List.take_append_of_le_length huv_le_y] at h2
      exact h2 ▸ List.take_prefix _ y
    refine ⟨u', hu'_ne, ⟨hu'_pref_y, hu'_suf_y, fun heq => ?_⟩, huv_pref_y, hu'.symm⟩
    rw [heq] at hu'_lt
    exact Nat.lt_irrefl _ hu'_lt
  · rintro ⟨u', hu'_ne, ⟨_, hu'_suf, hu'_ne_y⟩, huv_pref, rfl⟩
    refine ⟨huv_pref.trans (List.prefix_append y v), ?_, ?_⟩
    · rcases hu'_suf with ⟨s, hs⟩
      exact ⟨s, by rw [← List.append_assoc, hs]⟩
    · intro heq
      have hlen : (u' ++ v).length = (y ++ v).length := congrArg List.length heq
      rw [List.length_append, List.length_append] at hlen
      have hu'_eq : u' = y := by
        rcases hu'_suf with ⟨s, hs⟩
        have hs0 : s.length = 0 := by
          have := congrArg List.length hs
          rw [List.length_append] at this
          omega
        rw [List.eq_nil_of_length_eq_zero hs0, List.nil_append] at hs
        exact hs
      exact hu'_ne_y hu'_eq

/-- Repaired Lemma 3 (`\label{lemma-border}`, `main.tex:1125-1131`) for `longestBorder (a u a b^k)`:
1. If some non-empty proper border `u'` of `a u a` is followed in `a u a` by `b^k`, then
   `longestBorder (a u a b^k) = u* ++ b^k`, where `u*` is the longest such border of `a u a`.
2. Otherwise, `longestBorder (a u a b^k) = []`. -/
theorem longestBorder_auav {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) {u : List α}
    {k : ℕ} :
    let y := [a] ++ u ++ [a]
    let v := List.replicate k b
    (∃ u', u' ≠ [] ∧ IsBorder u' y ∧ u' ++ v <+: y) →
      ∃ uStar, uStar ≠ [] ∧ IsBorder uStar y ∧ uStar ++ v <+: y ∧
        longestBorder (y ++ v) = uStar ++ v ∧
        ∀ u', u' ≠ [] → IsBorder u' y → u' ++ v <+: y → u'.length ≤ uStar.length := by
  intro y v ⟨u0, hu0_ne, hu0_bor, hu0_pref⟩
  have hxy_ne : y ++ v ≠ [] := by simp [y]
  have hlb_bor : IsBorder (longestBorder (y ++ v)) (y ++ v) := isBorder_longestBorder hxy_ne
  have hu0v_ne : u0 ++ v ≠ [] := List.append_ne_nil_of_left_ne_nil hu0_ne v
  have hu0v_bor : IsBorder (u0 ++ v) (y ++ v) :=
    (isBorder_auav_iff hab hu0v_ne).mpr ⟨u0, hu0_ne, hu0_bor, hu0_pref, rfl⟩
  have hlb_len_pos : 0 < (longestBorder (y ++ v)).length := by
    have hle := length_le_longestBorder hu0v_bor
    have : 0 < (u0 ++ v).length := List.length_pos_iff.mpr hu0v_ne
    omega
  have hlb_ne : longestBorder (y ++ v) ≠ [] := List.ne_nil_of_length_pos hlb_len_pos
  obtain ⟨uStar, huStar_ne, huStar_bor, huStar_pref, hlb_eq⟩ :=
    (isBorder_auav_iff hab hlb_ne).mp hlb_bor
  refine ⟨uStar, huStar_ne, huStar_bor, huStar_pref, hlb_eq, fun u' hu'_ne hu'_bor hu'_pref => ?_⟩
  have hu'v_ne : u' ++ v ≠ [] := List.append_ne_nil_of_left_ne_nil hu'_ne v
  have hu'v_bor : IsBorder (u' ++ v) (y ++ v) :=
    (isBorder_auav_iff hab hu'v_ne).mpr ⟨u', hu'_ne, hu'_bor, hu'_pref, rfl⟩
  have hle := length_le_longestBorder hu'v_bor
  rw [hlb_eq, List.length_append, List.length_append] at hle
  change u'.length + v.length ≤ uStar.length + v.length at hle
  omega

/-- Companion empty-border case of repaired Lemma 3 (`main.tex:1125-1131`): when no non-empty
proper border of `a u a` is followed by `b^k`, `longestBorder (a u a b^k) = []`. -/
theorem longestBorder_auav_eq_nil {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) {u : List α}
    {k : ℕ}
    (hnone : ¬ ∃ u', u' ≠ [] ∧ IsBorder u' ([a] ++ u ++ [a]) ∧
      u' ++ List.replicate k b <+: [a] ++ u ++ [a]) :
    longestBorder ([a] ++ u ++ [a] ++ List.replicate k b) = [] := by
  by_contra hne
  have hxy_ne : [a] ++ u ++ [a] ++ List.replicate k b ≠ [] := by simp
  have hbor := isBorder_longestBorder hxy_ne
  obtain ⟨u', hu'_ne, hu'_bor, hu'_pref, _⟩ := (isBorder_auav_iff hab hne).mp hbor
  exact hnone ⟨u', hu'_ne, hu'_bor, hu'_pref⟩

/-! ## Computable `borderCDS` and `periodCDS` Algorithms (Figure 4, `main.tex:1160-1208`) -/

/-- Core recursive loop for `borderCDS` (`main.tex:1182-1200`, with `return (0, -1)` correctly
placed after the `while` loop per `main.tex:1217`). Parameter `verify` toggles whether candidate
borders are naively checked (`true` for general alphabets, `false` for binary alphabets). -/
@[expose] def borderCDSLoop {α : Type*} [DecidableEq α] (verify : Bool) (x : List α) (m : ℕ)
    (xbar : List ℕ) (mbar k : ℕ) (cumsum : List ℕ) (bor : Array ℕ) (cur : ℕ) : ℕ × ℤ :=
  if hcur : cur = 0 then
    (0, -1)
  else if hidx : cur - 1 < bor.size then
    let i := bor[cur - 1]'hidx
    if _hlt : i < cur then
      if xbar.getD i 0 ≤ k then
        borderCDSLoop verify x m xbar mbar k cumsum bor i
      else
        let pbar := mbar - i
        let p := cumsum.getD (pbar - 1) 0
        let b := m - p
        if !verify || decide (x.take b = (x.take m).drop (m - b)) then
          (b, (i : ℤ))
        else
          borderCDSLoop verify x m xbar mbar k cumsum bor i
    else
      (0, -1)
  else
    (0, -1)
termination_by cur

/-- Number of fallback iterations performed by `borderCDSLoop` (for worst-case step complexity). -/
@[expose] def borderCDSSteps {α : Type*} [DecidableEq α] (verify : Bool) (x : List α) (m : ℕ)
    (xbar : List ℕ) (mbar k : ℕ) (cumsum : List ℕ) (bor : Array ℕ) (cur : ℕ) : ℕ :=
  if hcur : cur = 0 then
    0
  else if hidx : cur - 1 < bor.size then
    let i := bor[cur - 1]'hidx
    if _hlt : i < cur then
      if xbar.getD i 0 ≤ k then
        1 + borderCDSSteps verify x m xbar mbar k cumsum bor i
      else
        let pbar := mbar - i
        let p := cumsum.getD (pbar - 1) 0
        let b := m - p
        if !verify || decide (x.take b = (x.take m).drop (m - b)) then
          1
        else
          1 + borderCDSSteps verify x m xbar mbar k cumsum bor i
    else
      0
  else
    0
termination_by cur

/-- `borderCDSLoop` executes at most `cur` iterations (linear in `m̄ ≤ m`, `main.tex:1136, 1228`).
-/
theorem borderCDSSteps_le {α : Type*} [DecidableEq α] (verify : Bool) (x : List α) (m : ℕ)
    (xbar : List ℕ) (mbar k : ℕ) (cumsum : List ℕ) (bor : Array ℕ) (cur : ℕ) :
    borderCDSSteps verify x m xbar mbar k cumsum bor cur ≤ cur := by
  fun_induction borderCDSSteps verify x m xbar mbar k cumsum bor cur <;> omega

/-- Computes `(b, i)` where `b` is the longest border length of `x` and `i` is the corresponding
border length of `cdsChar x[0] x` (`-1` if `b = 0`), over any alphabet `[DecidableEq α]`
(Figure 4, `main.tex:1182-1200`). -/
@[expose] def borderCDS {α : Type*} [DecidableEq α] (x : List α) : ℕ × ℤ :=
  match x with
  | [] => (0, -1)
  | a :: _ =>
    let xbar := cdsChar a x
    let mbar := xbar.length
    let k := trailingNonPivot a x
    let cumsum := prefixSums xbar
    let bor := computePrefix xbar.toArray
    borderCDSLoop true x x.length xbar mbar k cumsum bor mbar

/-- Computes the minimum period of `x` using `borderCDS` (Figure 4, `main.tex:1164-1177`). -/
@[expose] def periodCDS {α : Type*} [DecidableEq α] (x : List α) : ℕ :=
  x.length - (borderCDS x).1

/-- Verification-free binary-alphabet variant of `borderCDS` (`main.tex:1136`). -/
@[expose] def borderCDSBinary {α : Type*} [DecidableEq α] (x : List α) : ℕ × ℤ :=
  match x with
  | [] => (0, -1)
  | a :: _ =>
    let xbar := cdsChar a x
    let mbar := xbar.length
    let k := trailingNonPivot a x
    let cumsum := prefixSums xbar
    let bor := computePrefix xbar.toArray
    borderCDSLoop false x x.length xbar mbar k cumsum bor mbar

/-- Verification-free binary-alphabet variant of `periodCDS` (`main.tex:1136`). -/
@[expose] def periodCDSBinary {α : Type*} [DecidableEq α] (x : List α) : ℕ :=
  x.length - (borderCDSBinary x).1

/-- Exact specification of `borderCDSLoop` on any prefix `x.take m` (`m ≤ x.length`) whose `CDS`
prefix is `xbar.take mbar` and whose failure table `bor` is `computePrefix xbar.toArray`.
When `cur ≤ mbar`, `borderCDSLoop true` returns the largest valid proper border `i` of
`xbar.take cur` with `k < xbar[i]` and `IsProperBorderLen (x.take m) b` (or `(0, -1)` if none
exists). -/
theorem borderCDSLoop_true_spec {α : Type*} [DecidableEq α] {a : α} {x : List α} {m : ℕ}
    {xbar : List ℕ} {mbar k : ℕ} {cumsum : List ℕ} {bor : Array ℕ} {cur : ℕ}
    (hm : m ≤ x.length) (hm_pos : 0 < m) (h0 : x[0]'(by omega) = a)
    (hmbar_le : mbar ≤ xbar.length)
    (hcur_le : cur ≤ mbar)
    (hxbar_eq : xbar.take mbar = cdsChar a (x.take m))
    (hcumsum_eq : cumsum = prefixSums xbar)
    (hbor_eq : bor = computePrefix xbar.toArray) :
    let res := borderCDSLoop true x m xbar mbar k cumsum bor cur
    (res.1 = 0 ∧ res.2 = -1 ∧
      ∀ i, IsProperBorderLen (xbar.take cur) i →
        i < mbar →
          k < xbar.getD i 0 →
            ¬ IsProperBorderLen (x.take m) (m - cumsum.getD (mbar - i - 1) 0)) ∨
    (∃ i < mbar,
      IsProperBorderLen (xbar.take cur) i ∧
      k < xbar.getD i 0 ∧
      res.1 = m - cumsum.getD (mbar - i - 1) 0 ∧
      res.2 = (i : ℤ) ∧
      0 < res.1 ∧
      IsProperBorderLen (x.take m) res.1 ∧
      ∀ j, IsProperBorderLen (xbar.take cur) j → i < j →
        j < mbar →
          k < xbar.getD j 0 →
            ¬ IsProperBorderLen (x.take m) (m - cumsum.getD (mbar - j - 1) 0)) := by
  subst hcumsum_eq
  subst hbor_eq
  have htake_len : (x.take m).length = m := List.length_take_of_le hm
  have hxbar_ne_of_pos : ∀ c, 0 < c → c ≤ mbar → xbar ≠ [] := fun c hc hcle =>
    List.ne_nil_of_length_pos (by omega)
  -- Helper connecting `(prefixSums xbar).getD (mbar - i - 1) 0` to `δ_{x.take m}(mbar - i) < m`.
  have hcumsum_lt : ∀ i, i < mbar →
      0 < (prefixSums xbar).getD (mbar - i - 1) 0 ∧
        (prefixSums xbar).getD (mbar - i - 1) 0 < m := by
    intro i hi
    have hidx : mbar - i - 1 < (prefixSums xbar).length := by
      rw [length_prefixSums]; omega
    rw [getD_eq_getElem_of_lt _ _ hidx, getElem_prefixSums hidx]
    have htake_eq : xbar.take (mbar - i - 1 + 1) = (cdsChar a (x.take m)).take (mbar - i) := by
      have h1 : mbar - i - 1 + 1 = mbar - i := by omega
      rw [h1, ← hxbar_eq, List.take_take, Nat.min_eq_left (by omega)]
    rw [htake_eq]
    have hlen_cds : (cdsChar a (x.take m)).length = mbar := by
      rw [← hxbar_eq, List.length_take, Nat.min_eq_left hmbar_le]
    have hlen_ps := length_cdsChar a (x.take m)
    have hq_lt : mbar - i < (posSampleChar a (x.take m)).length := by omega
    rw [sum_take_cdsChar hq_lt]
    have hx0' : (x.take m)[0]'(by rw [htake_len]; omega) = a := by
      rw [List.getElem_take]; exact h0
    have hzero := (posSampleChar_head_zero (by rw [htake_len]; omega) hx0').2 (by omega)
    rw [hzero, Nat.sub_zero]
    have hpos_q : 0 < (posSampleChar a (x.take m))[mbar - i]'hq_lt := by
      have hst := posSampleChar_strictMono (by omega : 0 < mbar - i) hq_lt
      omega
    have hlt_q : (posSampleChar a (x.take m))[mbar - i]'hq_lt < m := by
      simpa only [htake_len] using posSampleChar_getElem_lt hq_lt
    exact ⟨hpos_q, hlt_q⟩
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    by_cases hcur0 : cur = 0
    · subst hcur0
      left
      refine ⟨by simp [borderCDSLoop], by simp [borderCDSLoop], fun i hi => ?_⟩
      exact absurd hi (by simpa only [List.take_zero] using not_isProperBorderLen_nil i)
    · have hcur_pos : 0 < cur := Nat.pos_of_ne_zero hcur0
      have hxbar_ne : xbar ≠ [] := hxbar_ne_of_pos cur hcur_pos hcur_le
      have hidx : cur - 1 < (computePrefix xbar.toArray).size := by
        rw [computePrefix_size, List.size_toArray]; omega
      have hi_eq : (computePrefix xbar.toArray)[cur - 1]'hidx = borderLen xbar cur := by
        rw [getElem_computePrefix]
        have hsub : cur - 1 + 1 = cur := by omega
        simp only [hsub]
      set i := (computePrefix xbar.toArray)[cur - 1]'hidx
      have hi_lt_cur : i < cur := by
        rw [hi_eq]; exact borderLen_lt hcur_pos hxbar_ne
      have hi_lt_mbar : i < mbar := Nat.lt_of_lt_of_le hi_lt_cur hcur_le
      have hpb_cur_i : IsProperBorderLen (xbar.take cur) i := by
        rw [hi_eq]
        exact isProperBorderLen_maxBorderLen (by rw [List.length_take_of_le (by omega)]; omega)
      -- Proper borders of `xbar.take cur` are `i` and proper borders of `xbar.take i`.
      have htake_cur_i : (xbar.take cur).take i = xbar.take i := by
        rw [List.take_take, Nat.min_eq_left hi_lt_cur.le]
      have hchain_mem : ∀ j, IsProperBorderLen (xbar.take cur) j ↔
          j = i ∨ IsProperBorderLen (xbar.take i) j := by
        intro j
        constructor
        · intro hj
          have hle : j ≤ i := by
            rw [hi_eq]
            exact le_maxBorderLen_of_isProperBorderLen hj
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (htake_cur_i ▸ hj.to_take hpb_cur_i hlt)
        · rintro (rfl | hj)
          · exact hpb_cur_i
          · exact (htake_cur_i.symm ▸ hj).trans hpb_cur_i
      have hchain_lt : ∀ j, IsProperBorderLen (xbar.take i) j → j < i := by
        intro j hj
        have hlen_t : (xbar.take i).length = i := List.length_take_of_le (by omega)
        exact hlen_t ▸ hj.1
      have hunfold : borderCDSLoop true x m xbar mbar k (prefixSums xbar)
          (computePrefix xbar.toArray) cur =
          if xbar.getD i 0 ≤ k then
            borderCDSLoop true x m xbar mbar k (prefixSums xbar) (computePrefix xbar.toArray) i
          else
            let b := m - (prefixSums xbar).getD (mbar - i - 1) 0
            if decide (x.take b = (x.take m).drop (m - b)) then (b, (i : ℤ))
            else borderCDSLoop true x m xbar mbar k (prefixSums xbar)
              (computePrefix xbar.toArray) i := by
        rw [borderCDSLoop]
        simp only [hcur0, hidx, ↓reduceDIte]
        change (if _hlt : i < cur then _ else _) = _
        simp only [hi_lt_cur, ↓reduceDIte, Bool.not_true, Bool.false_or]
        rfl
      rw [hunfold]
      by_cases hskip : xbar.getD i 0 ≤ k
      · simp only [hskip, ↓reduceIte]
        rcases ih i hi_lt_cur hi_lt_mbar.le with ⟨h1, h2, h3⟩ |
          ⟨i', hi', hmem', hk', h1, h2, hpos', hpb', hmax'⟩
        · left
          refine ⟨h1, h2, fun j hj hjmbar hjk => ?_⟩
          rcases (hchain_mem j).mp hj with rfl | hj'
          · omega
          · exact h3 j hj' hjmbar hjk
        · right
          refine ⟨i', hi', (hchain_mem i').mpr (Or.inr hmem'), hk', h1, h2, hpos', hpb',
            fun j hj hjgt hjmbar hjk => ?_⟩
          rcases (hchain_mem j).mp hj with rfl | hj'
          · omega
          · exact hmax' j hj' hjgt hjmbar hjk
      · simp only [hskip, ↓reduceIte]
        set p := (prefixSums xbar).getD (mbar - i - 1) 0
        set b := m - p
        have hp_bounds := hcumsum_lt i hi_lt_mbar
        have hb_lt_m : b < m := by omega
        have hb_pos : 0 < b := by omega
        have hcheck_iff : (x.take b = (x.take m).drop (m - b)) ↔
            IsProperBorderLen (x.take m) b := by
          change _ ↔ Cslib.Algorithms.Lean.KMP.IsProperBorderLen (x.take m) b
          rw [isProperBorderLen_iff_take_eq_drop, htake_len, List.take_take,
            Nat.min_eq_left hb_lt_m.le]
          exact ⟨fun h => ⟨hb_lt_m, h⟩, And.right⟩
        by_cases hchk : x.take b = (x.take m).drop (m - b)
        · simp only [decide_eq_true hchk, ↓reduceIte]
          right
          refine ⟨i, hi_lt_mbar, (hchain_mem i).mpr (Or.inl rfl), by omega, rfl, rfl, hb_pos,
            hcheck_iff.mp hchk, fun j hj hjgt _ _ => ?_⟩
          rcases (hchain_mem j).mp hj with rfl | hj'
          · omega
          · exact absurd (hchain_lt j hj') (by omega)
        · simp only [decide_eq_false hchk, Bool.false_eq_true, ↓reduceIte]
          have hnot_pb : ¬ IsProperBorderLen (x.take m) b := fun h => hchk (hcheck_iff.mpr h)
          rcases ih i hi_lt_cur hi_lt_mbar.le with ⟨h1, h2, h3⟩ |
            ⟨i', hi', hmem', hk', h1, h2, hpos', hpb', hmax'⟩
          · left
            refine ⟨h1, h2, fun j hj hjmbar hjk => ?_⟩
            rcases (hchain_mem j).mp hj with rfl | hj'
            · exact hnot_pb
            · exact h3 j hj' hjmbar hjk
          · right
            refine ⟨i', hi', (hchain_mem i').mpr (Or.inr hmem'), hk', h1, h2, hpos', hpb',
              fun j hj hjgt hjmbar hjk => ?_⟩
            rcases (hchain_mem j).mp hj with rfl | hj'
            · exact hnot_pb
            · exact hmax' j hj' hjgt hjmbar hjk

/-- Exact specification of `borderCDSLoop true` on a prefix `x.take m` (`m ≤ x.length`):
returns `(maxBorderLen (x.take m), i)` where `i = -1` if `maxBorderLen (x.take m) = 0`, and
otherwise `i ≥ 0` is the corresponding border length of `cdsChar a (x.take m)`. -/
theorem borderCDSLoop_true_eq_maxBorderLen {α : Type*} [DecidableEq α] {a : α} {x : List α}
    {m : ℕ} {xbar : List ℕ} {mbar : ℕ} {cumsum : List ℕ} {bor : Array ℕ}
    (hm : m ≤ x.length) (hm_pos : 0 < m) (h0 : x[0]'(by omega) = a)
    (hmbar_le : mbar ≤ xbar.length)
    (hxbar_eq : xbar.take mbar = cdsChar a (x.take m))
    (hcumsum_eq : cumsum = prefixSums xbar)
    (hbor_eq : bor = computePrefix xbar.toArray) :
    let res := borderCDSLoop true x m xbar mbar (trailingNonPivot a (x.take m)) cumsum bor mbar
    res.1 = maxBorderLen (x.take m) ∧
      (res.1 = 0 → res.2 = -1) ∧
      (0 < res.1 → ∃ (i : ℕ) (hi : i < mbar),
        res.2 = (i : ℤ) ∧
        IsProperBorderLen (cdsChar a (x.take m)) i ∧
        res.1 = m - (posSampleChar a (x.take m))[mbar - i]'(by
          have hlen_cds : (cdsChar a (x.take m)).length = mbar := by
            rw [← hxbar_eq, List.length_take, Nat.min_eq_left hmbar_le]
          have hlen_ps := length_cdsChar a (x.take m)
          omega)) := by
  subst hcumsum_eq
  subst hbor_eq
  have htake_len : (x.take m).length = m := List.length_take_of_le hm
  have hx0' : (x.take m)[0]'(by rw [htake_len]; omega) = a := by
    rw [List.getElem_take]; exact h0
  have hlen_cds : (cdsChar a (x.take m)).length = mbar := by
    rw [← hxbar_eq, List.length_take, Nat.min_eq_left hmbar_le]
  have hlen_ps := length_cdsChar a (x.take m)
  have hcumsum_at : ∀ i (hi : i < mbar),
      (prefixSums xbar).getD (mbar - i - 1) 0 =
        (posSampleChar a (x.take m))[mbar - i]'(by omega) := by
    intro i hi
    have hidx : mbar - i - 1 < (prefixSums xbar).length := by rw [length_prefixSums]; omega
    rw [getD_eq_getElem_of_lt _ _ hidx, getElem_prefixSums hidx]
    have htake_eq : xbar.take (mbar - i - 1 + 1) = (cdsChar a (x.take m)).take (mbar - i) := by
      have h1 : mbar - i - 1 + 1 = mbar - i := by omega
      rw [h1, ← hxbar_eq, List.take_take, Nat.min_eq_left (by omega)]
    rw [htake_eq, sum_take_cdsChar (by omega : mbar - i < (posSampleChar a (x.take m)).length)]
    rw [(posSampleChar_head_zero (by rw [htake_len]; omega) hx0').2 (by omega), Nat.sub_zero]
  have hspec := borderCDSLoop_true_spec (k := trailingNonPivot a (x.take m)) hm hm_pos h0 hmbar_le
    le_rfl hxbar_eq rfl rfl
  rcases hspec with ⟨hres1, hres2, hnone⟩ | ⟨i, hi, hmem, hk, hres1, hres2, hpos, hpb, hmax⟩
  · -- Case 1: loop returned `(0, -1)` — show `maxBorderLen (x.take m) = 0`.
    have hmb0 : maxBorderLen (x.take m) = 0 := by
      by_contra hne
      have hpb_mb : IsProperBorderLen (x.take m) (maxBorderLen (x.take m)) :=
        isProperBorderLen_maxBorderLen (by rw [htake_len]; omega)
      obtain ⟨j, hj, hpb_j, hkj, hjeq⟩ :=
        cds_border_of_isProperBorderLen (by rw [htake_len]; omega) hx0' (Nat.pos_of_ne_zero hne)
          hpb_mb
      have hjmbar : j < mbar := hlen_cds ▸ hj
      have hjmem : IsProperBorderLen (xbar.take mbar) j := hxbar_eq.symm ▸ hpb_j
      have hkj' : trailingNonPivot a (x.take m) < xbar.getD j 0 := by
        rw [getD_eq_getElem_of_lt _ _ (by omega : j < xbar.length)]
        have hget : (cdsChar a (x.take m))[j]'hj = xbar[j]'(by omega) := by
          have := congrArg (fun l => l[j]?) hxbar_eq
          rw [List.getElem?_take_of_lt hjmbar, List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem hj] at this
          exact Option.some.inj this.symm
        rwa [← hget]
      have hnot := hnone j hjmem hjmbar hkj'
      rw [hcumsum_at j hjmbar] at hnot
      have hmb_eq : m - (posSampleChar a (x.take m))[mbar - j]'(by omega) =
          maxBorderLen (x.take m) := by
        have hsub : m - maxBorderLen (x.take m) =
            (posSampleChar a (x.take m))[mbar - j]'(by omega) := by
          simpa only [htake_len, hlen_cds] using hjeq
        have hlt : maxBorderLen (x.take m) < m := by
          have := hpb_mb.1; rw [htake_len] at this; exact this
        omega
      rw [hmb_eq] at hnot
      exact hnot hpb_mb
    exact ⟨by rw [hres1, hmb0], fun _ => hres2, fun h => absurd h (by omega)⟩
  · -- Case 2: loop returned `(b, i)` — show `b = maxBorderLen (x.take m)`.
    have hpb_i : IsProperBorderLen (cdsChar a (x.take m)) i := hxbar_eq ▸ hmem
    have hle_mb : (borderCDSLoop true x m xbar mbar (trailingNonPivot a (x.take m))
        (prefixSums xbar) (computePrefix xbar.toArray) mbar).1 ≤ maxBorderLen (x.take m) :=
      le_maxBorderLen_of_isProperBorderLen hpb
    have hmb_le : maxBorderLen (x.take m) ≤ (borderCDSLoop true x m xbar mbar
        (trailingNonPivot a (x.take m)) (prefixSums xbar) (computePrefix xbar.toArray) mbar).1 := by
      have hmb_pos : 0 < maxBorderLen (x.take m) := Nat.lt_of_lt_of_le hpos hle_mb
      have hpb_mb : IsProperBorderLen (x.take m) (maxBorderLen (x.take m)) :=
        isProperBorderLen_maxBorderLen (by rw [htake_len]; omega)
      obtain ⟨j, hj, hpb_j, hkj, hjeq⟩ :=
        cds_border_of_isProperBorderLen (by rw [htake_len]; omega) hx0' hmb_pos hpb_mb
      have hjmbar : j < mbar := hlen_cds ▸ hj
      have hjmem : IsProperBorderLen (xbar.take mbar) j := hxbar_eq.symm ▸ hpb_j
      have hkj' : trailingNonPivot a (x.take m) < xbar.getD j 0 := by
        rw [getD_eq_getElem_of_lt _ _ (by omega : j < xbar.length)]
        have hget : (cdsChar a (x.take m))[j]'hj = xbar[j]'(by omega) := by
          have := congrArg (fun l => l[j]?) hxbar_eq
          rw [List.getElem?_take_of_lt hjmbar, List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem hj] at this
          exact Option.some.inj this.symm
        rwa [← hget]
      have hji : j ≤ i := by
        by_contra hgt
        have hnot := hmax j hjmem (by omega) hjmbar hkj'
        rw [hcumsum_at j hjmbar] at hnot
        have hmb_eq : m - (posSampleChar a (x.take m))[mbar - j]'(by omega) =
            maxBorderLen (x.take m) := by
          have hsub : m - maxBorderLen (x.take m) =
              (posSampleChar a (x.take m))[mbar - j]'(by omega) := by
            simpa only [htake_len, hlen_cds] using hjeq
          have hlt : maxBorderLen (x.take m) < m := by
            have := hpb_mb.1; rw [htake_len] at this; exact this
          omega
        rw [hmb_eq] at hnot
        exact hnot hpb_mb
      have hmono := posSampleChar_mono (by omega : mbar - i ≤ mbar - j)
        (by omega : mbar - j < (posSampleChar a (x.take m)).length)
      have hsub : m - maxBorderLen (x.take m) =
          (posSampleChar a (x.take m))[mbar - j]'(by omega) := by
        simpa only [htake_len, hlen_cds] using hjeq
      have hlt : maxBorderLen (x.take m) < m := by
        have := hpb_mb.1; rw [htake_len] at this; exact this
      rw [hres1, hcumsum_at i hi]
      omega
    refine ⟨le_antisymm hle_mb hmb_le, fun h => absurd h (by omega), fun _ => ?_⟩
    exact ⟨i, hi, hres2, hpb_i, by rw [hres1, hcumsum_at i hi]⟩

/-- General-alphabet correctness of `borderCDS` (Figure 4, `main.tex:1182-1200`):
for every string `x` over any `[DecidableEq α]`, `(borderCDS x).1 = maxBorderLen x`. -/
theorem borderCDS_eq_maxBorderLen {α : Type*} [DecidableEq α] (x : List α) :
    (borderCDS x).1 = maxBorderLen x := by
  cases x with
  | nil => rfl
  | cons a tl =>
    have hspec := borderCDSLoop_true_eq_maxBorderLen (a := a) (x := a :: tl) (m := (a :: tl).length)
      (xbar := cdsChar a (a :: tl)) (mbar := (cdsChar a (a :: tl)).length)
      (cumsum := prefixSums (cdsChar a (a :: tl)))
      (bor := computePrefix (cdsChar a (a :: tl)).toArray)
      le_rfl (by simp) rfl le_rfl (by rw [List.take_length, List.take_length]) rfl rfl
    simpa only [borderCDS, List.take_length] using hspec.1

/-- General-alphabet correctness of `periodCDS` (Figure 4, `main.tex:1164-1177`):
for every string `x` over any `[DecidableEq α]`, `periodCDS x = minPeriod x`. -/
theorem periodCDS_eq_minPeriod {α : Type*} [DecidableEq α] (x : List α) :
    periodCDS x = minPeriod x := by
  unfold periodCDS
  rw [borderCDS_eq_maxBorderLen x]
  rfl

/-- On binary strings, `borderCDSLoop false` (skipping all character-by-character verification)
produces the exact same result as `borderCDSLoop true` (`main.tex:1136`). -/
theorem borderCDSLoop_false_eq_true_of_binary {α : Type*} [DecidableEq α] {a b_char : α}
    {x : List α} (hbin : IsBinaryOn a b_char x) (hx : 0 < x.length) (h0 : x[0]'hx = a) :
    let xbar := cdsChar a x
    let mbar := xbar.length
    let k := trailingNonPivot a x
    let cumsum := prefixSums xbar
    let bor := computePrefix xbar.toArray
    ∀ cur, cur ≤ mbar →
      (cur = mbar ∨ IsProperBorderLen xbar cur) →
      borderCDSLoop false x x.length xbar mbar k cumsum bor cur =
        borderCDSLoop true x x.length xbar mbar k cumsum bor cur := by
  intro xbar mbar k cumsum bor cur
  induction cur using Nat.strongRecOn with
  | ind cur ih =>
    intro hcur_le hcur_bor
    by_cases hcur0 : cur = 0
    · subst hcur0
      simp only [borderCDSLoop, ↓reduceDIte]
    · have hcur_pos : 0 < cur := Nat.pos_of_ne_zero hcur0
      have hxbar_ne : xbar ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hidx : cur - 1 < bor.size := by
        simp only [bor, computePrefix_size, List.size_toArray]; omega
      have hi_eq : bor[cur - 1]'hidx = borderLen xbar cur := by
        simp only [bor, getElem_computePrefix]
        have hsub : cur - 1 + 1 = cur := by omega
        simp only [hsub]
      set i := bor[cur - 1]'hidx
      have hi_lt_cur : i < cur := by rw [hi_eq]; exact borderLen_lt hcur_pos hxbar_ne
      have hi_lt_mbar : i < mbar := Nat.lt_of_lt_of_le hi_lt_cur hcur_le
      -- Show `IsProperBorderLen xbar i`.
      have hpb_i : IsProperBorderLen xbar i := by
        have hpb_cur : IsProperBorderLen (xbar.take cur) i := by
          rw [hi_eq]
          exact isProperBorderLen_maxBorderLen (by rw [List.length_take_of_le hcur_le]; omega)
        rcases hcur_bor with rfl | hcur_pb
        · simpa only [mbar, List.take_length] using hpb_cur
        · exact hpb_cur.trans hcur_pb
      have hunfold_f : borderCDSLoop false x x.length xbar mbar k cumsum bor cur =
          if xbar.getD i 0 ≤ k then
            borderCDSLoop false x x.length xbar mbar k cumsum bor i
          else
            (x.length - cumsum.getD (mbar - i - 1) 0, (i : ℤ)) := by
        rw [borderCDSLoop]
        simp only [hcur0, hidx, ↓reduceDIte]
        change (if _hlt : i < cur then _ else _) = _
        simp only [hi_lt_cur, ↓reduceDIte, Bool.not_false, Bool.true_or, ↓reduceIte]
        rfl
      have hunfold_t : borderCDSLoop true x x.length xbar mbar k cumsum bor cur =
          if xbar.getD i 0 ≤ k then
            borderCDSLoop true x x.length xbar mbar k cumsum bor i
          else
            let b := x.length - cumsum.getD (mbar - i - 1) 0
            if decide (x.take b = (x.take x.length).drop (x.length - b)) then (b, (i : ℤ))
            else borderCDSLoop true x x.length xbar mbar k cumsum bor i := by
        rw [borderCDSLoop]
        simp only [hcur0, hidx, ↓reduceDIte]
        change (if _hlt : i < cur then _ else _) = _
        simp only [hi_lt_cur, ↓reduceDIte, Bool.not_true, Bool.false_or]
        rfl
      rw [hunfold_f, hunfold_t]
      by_cases hskip : xbar.getD i 0 ≤ k
      · simp only [hskip, ↓reduceIte]
        exact ih i hi_lt_cur hi_lt_mbar.le (Or.inr hpb_i)
      · simp only [hskip, ↓reduceIte]
        have hki : k < xbar[i]'hi_lt_mbar := by
          rw [getD_eq_getElem_of_lt _ _ hi_lt_mbar] at hskip
          omega
        have hres := isProperBorderLen_of_cds_binary hbin hx h0 hi_lt_mbar hpb_i hki
        have hlen_c := length_cdsChar a x
        have hcumsum_eq : cumsum.getD (mbar - i - 1) 0 =
            (posSampleChar a x)[mbar - i]'(by
              have hmbar_def : mbar = (cdsChar a x).length := rfl
              omega) := by
          have hj : mbar - i - 1 < cumsum.length := by
            simp only [cumsum, length_prefixSums]; omega
          rw [getD_eq_getElem_of_lt _ _ hj]
          have hget := getElem_prefixSums_cdsChar hx h0 hj
          have hsub : mbar - i - 1 + 1 = mbar - i := by omega
          simpa only [cumsum, xbar, hsub] using hget
        have hchk : x.take (x.length - cumsum.getD (mbar - i - 1) 0) =
            (x.take x.length).drop (x.length - (x.length - cumsum.getD (mbar - i - 1) 0)) := by
          rw [List.take_length, hcumsum_eq]
          exact (isProperBorderLen_iff_take_eq_drop.mp hres.2).2
        simp only [decide_eq_true hchk, ↓reduceIte]

/-- Binary-alphabet verification-free correctness of `borderCDSBinary` and `periodCDSBinary`
(`main.tex:1136`): on any binary string `x`, `borderCDSBinary` and `periodCDSBinary` compute
`maxBorderLen x` and `minPeriod x` without performing substring verification. -/
theorem borderCDSBinary_eq_maxBorderLen {α : Type*} [DecidableEq α] {a b_char : α} {x : List α}
    (hbin : IsBinaryOn a b_char x) :
    (borderCDSBinary x).1 = maxBorderLen x ∧ periodCDSBinary x = minPeriod x := by
  cases x with
  | nil => exact ⟨rfl, rfl⟩
  | cons c tl =>
    have hx : 0 < (c :: tl).length := by simp
    have hbin' : IsBinaryOn c (if c = a then b_char else a) (c :: tl) := by
      intro y hy
      rcases hbin y hy with hya | hyb
      · split_ifs with hca
        · exact Or.inl (hya.trans hca.symm)
        · exact Or.inr hya
      · split_ifs with hca
        · exact Or.inr hyb
        · have hc : c = a ∨ c = b_char := hbin c List.mem_cons_self
          exact Or.inl (hyb.trans (by
            cases hc with
            | inl h => exact absurd h hca
            | inr h => exact h.symm))
    have heq : borderCDSBinary (c :: tl) = borderCDS (c :: tl) :=
      borderCDSLoop_false_eq_true_of_binary hbin' hx rfl _ le_rfl (Or.inl rfl)
    have hb : (borderCDSBinary (c :: tl)).1 = maxBorderLen (c :: tl) := by
      rw [heq]; exact borderCDS_eq_maxBorderLen (c :: tl)
    exact ⟨hb, by unfold periodCDSBinary; rw [hb]; rfl⟩

/-! ## Worked Paper Examples and Formalization-Notes Counterexamples -/

/-- DNA example (`main.tex:860`): for `x = "agaacgcagtata"` with pivot `'a'`,
`ẋ = [0, 2, 3, 7, 10, 12]` and `x̄ = [2, 1, 4, 3, 2]`. -/
theorem example_dna_cds :
    posSampleChar 'a' "agaacgcagtata".toList = [0, 2, 3, 7, 10, 12] ∧
    cdsChar 'a' "agaacgcagtata".toList = [2, 1, 4, 3, 2] := by
  decide

/-- Figure 1 & Figure 2 example (`main.tex:923-945, 1103-1121`): for `x = "abaababaaba"` with pivot
`'a'`, `border_x = [-1, 0, 0, 1, 1, 2, 3, 2, 3, 4, 5, 6]`, `x̄ = [2, 1, 2, 2, 1, 2]`,
`border_{x̄} = [-1, 0, 0, 1, 1, 2, 3]`, `per(x̄) = 3`, and `per(x) = periodCDS x = 5`. -/
theorem example_abaababaaba_period_cds :
    borderArray "abaababaaba".toList = [-1, 0, 0, 1, 1, 2, 3, 2, 3, 4, 5, 6] ∧
    cdsChar 'a' "abaababaaba".toList = [2, 1, 2, 2, 1, 2] ∧
    borderArray (cdsChar 'a' "abaababaaba".toList) = [-1, 0, 0, 1, 1, 2, 3] ∧
    minPeriod (cdsChar 'a' "abaababaaba".toList) = 3 ∧
    periodCDS "abaababaaba".toList = 5 ∧
    periodCDSBinary "abaababaaba".toList = 5 := by
  have hbin : IsBinaryOn 'a' 'b' "abaababaaba".toList := by decide
  rw [borderArray_eq_cons_map_range, borderArray_eq_cons_map_range, periodCDS_eq_minPeriod,
    (borderCDSBinary_eq_maxBorderLen hbin).2]
  decide

/-- Figure 3 example (`main.tex:1138-1158`): for `x = "abbababbabb"` with pivot `'a'`,
`k = 2`, `x̄ = [3, 2, 3]`, `border_{x̄} = [-1, 0, 0, 1]`, and `per(x) = periodCDS x = 8`. -/
theorem example_abbababbabb_period_cds :
    trailingNonPivot 'a' "abbababbabb".toList = 2 ∧
    cdsChar 'a' "abbababbabb".toList = [3, 2, 3] ∧
    borderArray (cdsChar 'a' "abbababbabb".toList) = [-1, 0, 0, 1] ∧
    periodCDS "abbababbabb".toList = 8 ∧
    periodCDSBinary "abbababbabb".toList = 8 := by
  have hbin : IsBinaryOn 'a' 'b' "abbababbabb".toList := by decide
  rw [borderArray_eq_cons_map_range, periodCDS_eq_minPeriod,
    (borderCDSBinary_eq_maxBorderLen hbin).2]
  decide

/-- Counterexample 1 to the literal wording of Lemma 3 (`main.tex:1125-1127`):
for `x = "abbbabbbabb"` (`aua = "abbbabbba"`, `v = "bb"`, `k = 2`), the longest border
`u' = Border(aua) = "abbba"` is followed in `x` by `v' = "bbb"` (`k' = 3 ≥ k`), yet `u' ++ v'`
is **not** a border of `x`; the true longest border is `u' ++ v = "abbbabb"`. -/
theorem lemma_border_literal_v'_counterexample :
    let aua := "abbbabbba".toList
    let v := "bb".toList
    let x := aua ++ v
    let u' := longestBorder aua
    let v' := "bbb".toList
    u' = "abbba".toList ∧
    u' ++ v' <+: x ∧
    ¬ IsBorder (u' ++ v') x ∧
    longestBorder x = u' ++ v := by
  decide

/-- Counterexample 2 to the literal wording of Lemma 3 (`main.tex:1125-1127`):
on Figure 3's own string `x = "abbababbabb"` (`aua = "abbababba"`, `v = "bb"`, `k = 2`), the
unconditional longest border `Border(aua) = "abba"` is NOT followed by `b^2`, and `longestBorder x`
is `"abb" = "a" ++ "bb"`, using the strictly shorter border `"a"` of `aua`. -/
theorem lemma_border_literal_longest_counterexample :
    let aua := "abbababba".toList
    let v := "bb".toList
    let x := aua ++ v
    longestBorder aua = "abba".toList ∧
    ¬ (longestBorder aua ++ v <+: x) ∧
    longestBorder x = "a".toList ++ v := by
  decide

/-- Boundary counterexample to Lemma 3 (`main.tex:1125-1127`):
for `x = "ababbb"` (`aua = "aba"`, `v = "bbb"`, `k = 3`), no non-empty proper border of `aua` is
followed by `b^3`, and `longestBorder x = []`. -/
theorem lemma_border_empty_counterexample :
    let aua := "aba".toList
    let v := "bbb".toList
    let x := aua ++ v
    (∀ u', u' ≠ [] → IsBorder u' aua → ¬ (u' ++ v <+: aua)) ∧
    longestBorder x = [] := by
  refine ⟨fun u' hu'_ne hu'_bor hpref => ?_, by decide⟩
  have hle := hpref.length_le
  have hpos : 0 < u'.length := List.length_pos_iff.mpr hu'_ne
  simp only [List.length_append] at hle
  have : ("aba".toList).length = 3 := rfl
  have : ("bbb".toList).length = 3 := rfl
  omega

/-- Inner `while i > -1 and x̄[i] ≤ k` fallback loop from Figure 4 (`main.tex:1185-1188`). -/
@[expose] def borderCDSSkipWhile (xbar : List ℕ) (k : ℕ) (bor : Array ℕ) (cur : ℕ) : Option ℕ :=
  if cur = 0 then none
  else if hidx : cur - 1 < bor.size then
    let i := bor[cur - 1]'hidx
    if _hlt : i < cur then
      if xbar.getD i 0 ≤ k then borderCDSSkipWhile xbar k bor i else some i
    else none
  else none
termination_by cur

/-- Literal transcription of Figure 4's `borderCDS` (`main.tex:1182-1200`), where `return (0, -1)`
appears on line 1198 *inside* the outer `while i > -1` loop. -/
@[expose] def borderCDSLiteralBuggy {α : Type*} [DecidableEq α] (x : List α) : ℕ × ℤ :=
  match x with
  | [] => (0, -1)
  | a :: _ =>
    let xbar := cdsChar a x
    let mbar := xbar.length
    let k := trailingNonPivot a x
    let cumsum := prefixSums xbar
    let bor := computePrefix xbar.toArray
    match borderCDSSkipWhile xbar k bor mbar with
    | none => (0, -1)
    | some i =>
      let pbar := mbar - i
      let p := cumsum.getD (pbar - 1) 0
      let b := x.length - p
      if x.take b = x.drop (x.length - b) then (b, (i : ℤ)) else (0, -1)

/-- Counterexample to the literal early `return (0, -1)` inside the `while` loop of Figure 4
(`main.tex:1198`): on the ternary string `x = "abacada"`, the first candidate border fails
verification (`"abaca" ≠ "acada"`), so `borderCDSLiteralBuggy` returns `(0, -1)` and misses the
true longest border `"a"` of length `1`, whereas the corrected `borderCDS` returns `(1, 0)`. -/
theorem borderCDS_literal_early_return_counterexample :
    borderCDSLiteralBuggy "abacada".toList = (0, -1) ∧
    borderCDS "abacada".toList = (1, 0) ∧
    maxBorderLen "abacada".toList = 1 ∧
    periodCDS "abacada".toList = 6 := by
  have hstr : "abacada".toList = ['a', 'b', 'a', 'c', 'a', 'd', 'a'] := rfl
  have hcds : cdsChar 'a' ['a', 'b', 'a', 'c', 'a', 'd', 'a'] = [2, 2, 2] := by decide
  have hk : trailingNonPivot 'a' ['a', 'b', 'a', 'c', 'a', 'd', 'a'] = 0 := by decide
  have hcs : prefixSums [2, 2, 2] = [2, 4, 6] := by
    rw [prefixSums_eq_map_range]; decide
  have hbor : computePrefix ([2, 2, 2] : List ℕ).toArray = #[0, 1, 2] := by
    rw [computePrefix_eq_ofFn]; decide
  have hbug : borderCDSLiteralBuggy ['a', 'b', 'a', 'c', 'a', 'd', 'a'] = (0, -1) := by
    unfold borderCDSLiteralBuggy
    simp only [hcds, hk, hcs, hbor, List.length_cons, List.length_nil]
    rw [borderCDSSkipWhile]
    decide
  have hmb : maxBorderLen ['a', 'b', 'a', 'c', 'a', 'd', 'a'] = 1 := by decide
  have hcorr : borderCDS ['a', 'b', 'a', 'c', 'a', 'd', 'a'] = (1, 0) := by
    have hspec := borderCDSLoop_true_eq_maxBorderLen (a := 'a')
      (x := ['a', 'b', 'a', 'c', 'a', 'd', 'a']) (m := 7) (xbar := [2, 2, 2]) (mbar := 3)
      (cumsum := [2, 4, 6]) (bor := #[0, 1, 2])
      (by decide) (by decide) rfl (by decide) (by decide) hcs.symm hbor.symm
    have hres_eq : borderCDS ['a', 'b', 'a', 'c', 'a', 'd', 'a'] =
        borderCDSLoop true ['a', 'b', 'a', 'c', 'a', 'd', 'a'] 7 [2, 2, 2] 3 0 [2, 4, 6]
          #[0, 1, 2] 3 := by
      unfold borderCDS
      simp only [hcds, hk, hcs, hbor, List.length_cons, List.length_nil]
    have h1 : (borderCDS ['a', 'b', 'a', 'c', 'a', 'd', 'a']).1 = 1 := by
      rw [borderCDS_eq_maxBorderLen, hmb]
    obtain ⟨i, hi, h2, _, heq⟩ := hspec.2.2 (by
      have hk' : trailingNonPivot 'a' (['a', 'b', 'a', 'c', 'a', 'd', 'a'].take 7) = 0 := hk
      rw [hk', ← hres_eq, h1]; omega)
    have hps : posSampleChar 'a' (['a', 'b', 'a', 'c', 'a', 'd', 'a'].take 7) = [0, 2, 4, 6] := by
      decide
    have hi0 : i = 0 := by
      have hk' : trailingNonPivot 'a' (['a', 'b', 'a', 'c', 'a', 'd', 'a'].take 7) = 0 := hk
      rw [hk', ← hres_eq, h1] at heq
      match i, hi with
      | 0, _ => rfl
      | 1, _ => simp only [hps, List.getElem_cons_succ, List.getElem_cons_zero] at heq; omega
      | 2, _ => simp only [hps, List.getElem_cons_succ, List.getElem_cons_zero] at heq; omega
      | _ + 3, h => omega
    have h2' : (borderCDS ['a', 'b', 'a', 'c', 'a', 'd', 'a']).2 = 0 := by
      have hk' : trailingNonPivot 'a' (['a', 'b', 'a', 'c', 'a', 'd', 'a'].take 7) = 0 := hk
      rw [hk', ← hres_eq] at h2
      simpa only [hi0, Int.natCast_zero] using h2
    exact Prod.ext h1 h2'
  refine ⟨hstr ▸ hbug, hstr ▸ hcorr, hstr ▸ hmb, ?_⟩
  rw [periodCDS_eq_minPeriod]; decide

end Papers.arxiv_2407_18216
