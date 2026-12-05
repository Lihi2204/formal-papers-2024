module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Runs in Paperfolding
   Sequences", arXiv:2412.17930, https://arxiv.org/abs/2412.17930, DOI:
   https://doi.org/10.1017/S0004972725100440. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.OverlapFree
public import Mathlib.Data.List.Palindrome
public import Papers.arxiv_2412_17930.EndPositions

/-!
# Factor Properties of Paperfolding Run-Length Sequences

Formalizes the Section 3 factor theorems of Jeffrey Shallit, *Runs in Paperfolding Sequences*
(`arXiv:2412.17930`, `arxiv2.tex`, lines 489–570), via the
difference relation
`2 * infPfRunLen f n = 4 + augPf (assocSeq f) n - augPf (assocSeq f) (n - 1)` from
`Papers.arxiv_2412_17930.EndPositions`:

1. **Avoidance & overlap structure for `infPfWord` and `augPf`**: slice embedding
   `exists_infPfWord_slice_eq_augPf_slice`, avoidance of constant/alternating `4`-blocks
   (`not_infPfWord_const_four`, `not_infPfWord_alt_four`) and even squares
   (`not_infPfWord_even_square`), period `{1, 3}` restriction
   (`infPfWord_overlap_period_one_or_three`), and classification / non-extendability at `p = 1, 3`.
2. **Overlap-freeness** (Theorem 5): `IsOverlap` with `_def`, `_iff`, `isOverlap_iff_exists_period`,
   bridge `isOverlap_iff_isWordOverlap` to `List.IsWordOverlap`, and overlap-freeness for
   infinite and finite run-length sequences (`IsUnfoldingSeq.infPfRunLen_overlapFree`,
   `IsUnfoldingSeq.not_isOverlap_of_mem_oneSidedWordFactors`,
   `IsUnfoldingSeq.isOverlapFreeInf_infPfRunLen`, `IsUnfoldingList.pfRuns_overlapFree`,
   `IsUnfoldingList.isOverlapFreeWord_pfRuns`).
3. **Square characterization** (Theorem 6): only `[2, 2]`, `[1, 2, 3, 1, 2, 3]`, and
   `[3, 2, 1, 3, 2, 1]` occur (`IsUnfoldingSeq.infPfRunLen_square_eq`,
   `IsUnfoldingList.pfRuns_square_eq`, `IsUnfoldingSeq.infPfRunLen_wordSquare_eq`,
   `IsUnfoldingList.pfRuns_wordSquare_eq`).
4. **Presence of all three squares (`|f| ≥ 7`) and sharpness (`|f| = 6`)** (Proposition 7):
   `pfRuns_dropLast_prefix_append`, `IsUnfoldingList.squares_mem_pfRuns_of_seven_le`,
   `IsUnfoldingSeq.squares_mem_infPfRunLen`, and `not_three_two_one_square_pfRuns_len_six`.
5. **Palindrome characterization & attainment** (Theorem 8): every nonempty palindrome lies in
   `{[1], [2], [3], [2, 2], [2, 1, 2], [2, 3, 2], [1, 2, 3, 2, 1], [3, 2, 1, 2, 3]}`
   (`IsUnfoldingSeq.infPfRunLen_palindrome_mem`, `IsUnfoldingSeq.infPfRunLen_palindrome_mem'`,
   `IsUnfoldingList.pfRuns_palindrome_mem`, `IsUnfoldingList.pfRuns_palindrome_mem'`), and all
   eight satisfy `List.Palindrome` (`forall_palindrome_eight`) and occur
   (`exists_pfRuns_palindrome_all_eight`, `exists_infPfRunLen_palindrome_all_eight`).

## Main declarations

- `exists_infPfWord_slice_eq_augPf_slice`, `not_infPfWord_const_four`, `not_infPfWord_alt_four`,
  `not_infPfWord_even_square`, `infPfWord_overlap_period_one_or_three`.
- `IsOverlap`, `isOverlap_def`, `isOverlap_iff`, `isOverlap_iff_exists_period`,
  `isOverlap_iff_isWordOverlap`, `IsUnfoldingSeq.infPfRunLen_overlapFree`,
  `IsUnfoldingSeq.not_isOverlap_of_mem_oneSidedWordFactors`,
  `IsUnfoldingSeq.isOverlapFreeInf_infPfRunLen`, `IsUnfoldingList.pfRuns_overlapFree`,
  `IsUnfoldingList.isOverlapFreeWord_pfRuns`.
- `IsUnfoldingSeq.infPfRunLen_square_eq`, `IsUnfoldingList.pfRuns_square_eq`,
  `IsUnfoldingSeq.infPfRunLen_wordSquare_eq`, `IsUnfoldingList.pfRuns_wordSquare_eq`.
- `pfRuns_dropLast_prefix_append`, `IsUnfoldingList.squares_mem_pfRuns_of_seven_le`,
  `IsUnfoldingSeq.squares_mem_infPfRunLen`, `not_three_two_one_square_pfRuns_len_six`.
- `IsUnfoldingSeq.infPfRunLen_palindrome_mem`, `IsUnfoldingSeq.infPfRunLen_palindrome_mem'`,
  `IsUnfoldingList.pfRuns_palindrome_mem`, `IsUnfoldingList.pfRuns_palindrome_mem'`,
  `forall_palindrome_eight`, `exists_pfRuns_palindrome_all_eight`,
  `exists_infPfRunLen_palindrome_all_eight`.

## Source correspondence

Corresponds to `arxiv2.tex`, Section 3 (`arXiv:2412.17930v2`):
- Theorem 5 (`arxiv2.tex:499-513`): `IsOverlap`, `isOverlap_iff_isWordOverlap`,
  `IsUnfoldingSeq.infPfRunLen_overlapFree`,
  `IsUnfoldingSeq.not_isOverlap_of_mem_oneSidedWordFactors`,
  `IsUnfoldingSeq.isOverlapFreeInf_infPfRunLen`, `IsUnfoldingList.pfRuns_overlapFree`,
  `IsUnfoldingList.isOverlapFreeWord_pfRuns`.
- Theorem 6 (`arxiv2.tex:517-542`): `IsUnfoldingSeq.infPfRunLen_square_eq`,
  `IsUnfoldingList.pfRuns_square_eq`, `IsUnfoldingSeq.infPfRunLen_wordSquare_eq`,
  `IsUnfoldingList.pfRuns_wordSquare_eq`.
- Proposition 7 (`arxiv2.tex:544-548`): `IsUnfoldingList.squares_mem_pfRuns_of_seven_le`,
  `IsUnfoldingSeq.squares_mem_infPfRunLen`, `not_three_two_one_square_pfRuns_len_six`.
- Theorem 8 (`arxiv2.tex:551-569`): `IsUnfoldingSeq.infPfRunLen_palindrome_mem`,
  `IsUnfoldingSeq.infPfRunLen_palindrome_mem'`, `IsUnfoldingList.pfRuns_palindrome_mem`,
  `IsUnfoldingList.pfRuns_palindrome_mem'`, `forall_palindrome_eight`,
  `exists_pfRuns_palindrome_all_eight`, `exists_infPfRunLen_palindrome_all_eight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17930

section PrivateHelpers

private lemma isInfix_of_getElem_eq {α : Type*} {l v : List α} {i : ℕ}
    (hi : i + v.length ≤ l.length)
    (h : ∀ t (ht : t < v.length), l[i + t]'(by omega) = v[t]) :
    v <:+: l := by
  refine ⟨l.take i, l.drop (i + v.length), ?_⟩
  have hmid : (l.drop i).take v.length = v := by
    refine List.ext_getElem (by simp; omega) fun t ht1 ht2 ↦ ?_
    simpa [List.getElem_take, List.getElem_drop] using h t ht2
  conv_rhs =>
    rw [← List.take_append_drop i l, ← List.take_append_drop v.length (l.drop i),
      List.drop_drop, hmid, ← List.append_assoc]

private lemma IsUnfoldingList.mem_oneSidedWordFactors_extendUnfolding_of_isInfix {f : List ℤ}
    (hf : IsUnfoldingList f) (hf2 : 2 ≤ f.length) {u : List ℕ} (hu : u <:+: pfRuns f) :
    u ∈ InfiniteWord.oneSidedWordFactors (fun i ↦ infPfRunLen (extendUnfolding f) (i + 1)) := by
  rcases hu with ⟨s, t, hst⟩
  rw [InfiniteWord.mem_oneSidedWordFactors_iff]
  refine ⟨s.length, List.ext_getElem (by simp) fun r hr1 hr2 ↦ ?_⟩
  rw [InfiniteWord.getElem_infSlice]
  have hlen : (pfRuns f).length = 2 ^ (f.length - 1) :=
    length_pfRuns hf (List.ne_nil_of_length_pos (by omega))
  have hbound : s.length + r < (pfRuns f).length := by rw [← hst]; simp; omega
  have hget : (pfRuns f)[s.length + r]'hbound = u[r]'hr2 := by
    have hq := congrArg (·[s.length + r]?) hst
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      show s.length + r - s.length = r by omega, List.getElem?_append_left hr2,
      List.getElem?_eq_getElem hr2, List.getElem?_eq_getElem hbound] at hq
    exact (Option.some.inj hq).symm
  have hat : pfRunLenAt f (s.length + r + 1) = (pfRuns f)[s.length + r]'hbound := by
    simpa using pfRunLenAt_eq_getElem (f := f) (n := s.length + r + 1) (by omega) (by omega)
  rw [← hget, ← hat, hf.pfRunLenAt_eq_infPfRunLen_extendUnfolding hf2 (by omega) (by omega)]

private lemma IsUnfoldingSeq.two_mul_infPfRunLen_succ {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    (n : ℕ) :
    2 * (infPfRunLen f (n + 1) : ℤ) =
      4 + augPf (Papers.arxiv_2412_17930.assocSeq f) (n + 1) -
        augPf (Papers.arxiv_2412_17930.assocSeq f) n :=
  hf.two_mul_infPfRunLen (Nat.le_add_left 1 n)

private lemma infPfWord_odd_add_two_eq (g : ℕ → ℤ) {n m : ℕ} (hn : n % 2 = 1) (hm : m = n + 2) :
    infPfWord g m = -infPfWord g n := by
  have h := infPfWord_odd_step_two g (n / 2)
  rwa [show 2 * (n / 2) + 1 = n by omega, show 2 * (n / 2) + 3 = m by omega] at h

private lemma infPfWord_even_div_two_eq (g : ℕ → ℤ) {n k : ℕ} (hk : 1 ≤ k) (hn : n = 2 * k) :
    infPfWord g n = infPfWord (fun i ↦ g (i + 1)) k :=
  hn ▸ infPfWord_two_mul g hk

private lemma infPfWord_odd_alt_four (g : ℕ → ℤ) {n : ℕ} (hn : n % 2 = 1) :
    infPfWord g (n + 2) = -infPfWord g n ∧
      infPfWord g (n + 4) = infPfWord g n ∧
      infPfWord g (n + 6) = -infPfWord g n := by
  have h1 := infPfWord_odd_add_two_eq g hn rfl
  have h2 := infPfWord_odd_add_two_eq g (n := n + 2) (m := n + 4) (by omega) (by omega)
  have h3 := infPfWord_odd_add_two_eq g (n := n + 4) (m := n + 6) (by omega) (by omega)
  omega

private lemma list_eq_of_length_one {α : Type*} {u : List α} {a : α}
    (h0 : u.length = 1) (ha : u[0]'(by omega) = a) : u = [a] := by
  refine List.ext_getElem (by simpa using h0) fun i hi _ ↦ ?_
  match i, hi with | 0, _ => exact ha

private lemma list_eq_of_length_two {α : Type*} {u : List α} {a b : α}
    (h0 : u.length = 2) (ha : u[0]'(by omega) = a) (hb : u[1]'(by omega) = b) : u = [a, b] := by
  refine List.ext_getElem (by simpa using h0) fun i hi _ ↦ ?_
  match i, hi with | 0, _ => exact ha | 1, _ => exact hb

private lemma list_eq_of_length_three {α : Type*} {u : List α} {a b c : α}
    (h0 : u.length = 3) (ha : u[0]'(by omega) = a) (hb : u[1]'(by omega) = b)
    (hc : u[2]'(by omega) = c) : u = [a, b, c] := by
  refine List.ext_getElem (by simpa using h0) fun i hi _ ↦ ?_
  match i, hi with | 0, _ => exact ha | 1, _ => exact hb | 2, _ => exact hc

private lemma list_eq_of_length_five {α : Type*} {u : List α} {a b c d e : α}
    (h0 : u.length = 5) (ha : u[0]'(by omega) = a) (hb : u[1]'(by omega) = b)
    (hc : u[2]'(by omega) = c) (hd : u[3]'(by omega) = d) (he : u[4]'(by omega) = e) :
    u = [a, b, c, d, e] := by
  refine List.ext_getElem (by simpa using h0) fun i hi _ ↦ ?_
  match i, hi with
  | 0, _ => exact ha | 1, _ => exact hb | 2, _ => exact hc | 3, _ => exact hd | 4, _ => exact he

end PrivateHelpers

section PaperfoldingAvoidance

/-- Every length-`m` slice of `augPf g` starting at `i` occurs inside `infPfWord g` at some
positive index `j ≥ 1`. -/
theorem exists_infPfWord_slice_eq_augPf_slice {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) (i m : ℕ) :
    ∃ j : ℕ, 1 ≤ j ∧ ∀ t < m, infPfWord g (j + t) = augPf g (i + t) := by
  rcases eq_or_ne i 0 with rfl | hi
  · let q : ℕ := if g (m + 1) = 1 then 1 else 3
    refine ⟨q * 2 ^ (m + 1), ?_, fun t ht ↦ ?_⟩
    · have hq : 1 ≤ q := by dsimp [q]; split_ifs <;> omega
      exact Nat.mul_le_mul hq Nat.one_le_two_pow
    · rcases eq_or_ne t 0 with rfl | ht0
      · rw [Nat.add_zero, Nat.zero_add, augPf_zero]
        dsimp [q]
        split_ifs with h1
        · rw [one_mul, infPfWord_two_pow, h1]
        · rw [infPfWord_three_mul_two_pow, infPfWord_two_pow]
          rcases hg (m + 1) with hpos | hneg
          · exact (h1 hpos).elim
          · rw [hneg]; rfl
      · rw [Nat.zero_add, augPf_of_one_le g (by omega)]
        exact infPfWord_two_pow_mul_add g q (by omega) (lt_trans ht Nat.lt_two_pow_self)
  · refine ⟨i, by omega, fun t _ ↦ (augPf_of_one_le g (by omega)).symm⟩

private lemma not_infPfWord_period_two {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) {j : ℕ} (hj : 1 ≤ j)
    (h0 : infPfWord g (j + 2) = infPfWord g j)
    (h1 : infPfWord g (j + 3) = infPfWord g (j + 1)) : False := by
  rcases Nat.mod_two_eq_zero_or_one j with hj_even | hj_odd
  · have hodd := infPfWord_odd_add_two_eq g (n := j + 1) (m := j + 3) (by omega) (by omega)
    have hmem := hg.infPfWord_mem (n := j + 1) (by omega)
    omega
  · have hodd := infPfWord_odd_add_two_eq g hj_odd rfl
    have hmem := hg.infPfWord_mem hj
    omega

/-- No four consecutive positive-indexed entries of `infPfWord g` are equal. -/
theorem not_infPfWord_const_four {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) {j : ℕ} (hj : 1 ≤ j)
    (h01 : infPfWord g j = infPfWord g (j + 1))
    (h12 : infPfWord g (j + 1) = infPfWord g (j + 2))
    (h23 : infPfWord g (j + 2) = infPfWord g (j + 3)) : False :=
  not_infPfWord_period_two hg hj (h01.trans h12).symm (h12.trans h23).symm

/-- No four consecutive positive-indexed entries of `infPfWord g` strictly alternate in sign. -/
theorem not_infPfWord_alt_four {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) {j : ℕ} (hj : 1 ≤ j)
    (h1 : infPfWord g (j + 1) = -infPfWord g j)
    (h2 : infPfWord g (j + 2) = infPfWord g j)
    (h3 : infPfWord g (j + 3) = -infPfWord g j) : False :=
  not_infPfWord_period_two hg hj h2 (h3.trans h1.symm)

private lemma not_infPfWord_even_alt_four {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) {m : ℕ}
    (hm1 : 1 ≤ m) (hm_even : m % 2 = 0)
    (h1 : infPfWord g (m + 2) = -infPfWord g m)
    (h2 : infPfWord g (m + 4) = infPfWord g m)
    (h3 : infPfWord g (m + 6) = -infPfWord g m) : False := by
  have e0 := infPfWord_even_div_two_eq g (n := m) (k := m / 2) (by omega) (by omega)
  have e1 := infPfWord_even_div_two_eq g (n := m + 2) (k := m / 2 + 1) (by omega) (by omega)
  have e2 := infPfWord_even_div_two_eq g (n := m + 4) (k := m / 2 + 2) (by omega) (by omega)
  have e3 := infPfWord_even_div_two_eq g (n := m + 6) (k := m / 2 + 3) (by omega) (by omega)
  exact not_infPfWord_alt_four hg.tail (j := m / 2) (by omega) (by omega) (by omega) (by omega)

/-- No positive-indexed square of even half-length `2 * q` (`q ≥ 1`) occurs in `infPfWord g`. -/
theorem not_infPfWord_even_square {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) {j q : ℕ}
    (hj : 1 ≤ j) (hq : 1 ≤ q)
    (hsq : ∀ t < 2 * q, infPfWord g (j + t) = infPfWord g (j + 2 * q + t)) : False := by
  induction q using Nat.strong_induction_on generalizing g j with
  | _ q ih =>
    rcases Nat.mod_two_eq_zero_or_one q with hq_even | hq_odd
    · set q' := q / 2
      let d : ℕ := if j % 2 = 0 then 0 else 1
      have hd : d ≤ 1 := by dsimp [d]; split_ifs <;> omega
      have hev : (j + d) % 2 = 0 := by dsimp [d]; split_ifs <;> omega
      refine ih q' (by omega) hg.tail (j := (j + d) / 2) (by omega) (by omega) fun s hs ↦ ?_
      have hstep := hsq (2 * s + d) (by omega)
      have e1 := infPfWord_even_div_two_eq g (n := j + (2 * s + d)) (k := (j + d) / 2 + s)
        (by omega) (by omega)
      have e2 := infPfWord_even_div_two_eq g (n := j + 2 * q + (2 * s + d))
        (k := (j + d) / 2 + 2 * q' + s) (by omega) (by omega)
      omega
    · let d : ℕ := if j % 2 = 1 then 0 else 1
      have hd : d ≤ 1 := by dsimp [d]; split_ifs <;> omega
      have hstep := hsq d (by omega)
      rw [show j + d = 2 * ((j + d) / 2) + 1 by dsimp [d]; split_ifs <;> omega,
        show j + 2 * q + d = 2 * ((j + d) / 2 + q) + 1 by dsimp [d]; split_ifs <;> omega,
        infPfWord_two_mul_add_one_mod, infPfWord_two_mul_add_one_mod] at hstep
      have h0 := hg 0
      split_ifs at hstep <;> omega

private lemma not_infPfWord_overlap_period_ge_seven {g : ℕ → ℤ} (hg : IsUnfoldingSeq g)
    {j p : ℕ} (hj : 1 ≤ j) (hp7 : 7 ≤ p) (hp_odd : p % 2 = 1)
    (hov : ∀ t ≤ p, infPfWord g (j + t) = infPfWord g (j + p + t)) : False := by
  let d : ℕ := if j % 2 = 1 then 0 else 1
  have hd : d ≤ 1 := by dsimp [d]; split_ifs <;> omega
  have hodd : (j + d) % 2 = 1 := by dsimp [d]; split_ifs <;> omega
  obtain ⟨ha1, ha2, ha3⟩ := infPfWord_odd_alt_four g hodd
  have h0 := hov d (by omega)
  have h1 := hov (d + 2) (by omega)
  have h2 := hov (d + 4) (by omega)
  have h3 := hov (d + 6) (by omega)
  rw [show j + d + 2 = j + (d + 2) by omega] at ha1
  rw [show j + d + 4 = j + (d + 4) by omega] at ha2
  rw [show j + d + 6 = j + (d + 6) by omega] at ha3
  refine not_infPfWord_even_alt_four hg (m := j + p + d) (by omega) (by omega) ?_ ?_ ?_ <;>
    simp only [show j + p + d + 2 = j + p + (d + 2) by omega,
      show j + p + d + 4 = j + p + (d + 4) by omega,
      show j + p + d + 6 = j + p + (d + 6) by omega] <;> omega

private lemma not_infPfWord_overlap_period_five {g : ℕ → ℤ} (hg : IsUnfoldingSeq g)
    {j : ℕ} (hj : 1 ≤ j)
    (hov : ∀ t ≤ 5, infPfWord g (j + t) = infPfWord g (j + 5 + t)) : False := by
  have h0 : infPfWord g j = infPfWord g (j + 5) := by simpa using hov 0 (by omega)
  have h1 : infPfWord g (j + 1) = infPfWord g (j + 6) := by
    simpa [show j + 5 + 1 = j + 6 by omega] using hov 1 (by omega)
  have h2 : infPfWord g (j + 2) = infPfWord g (j + 7) := by
    simpa [show j + 5 + 2 = j + 7 by omega] using hov 2 (by omega)
  have h3 : infPfWord g (j + 3) = infPfWord g (j + 8) := by
    simpa [show j + 5 + 3 = j + 8 by omega] using hov 3 (by omega)
  have h4 : infPfWord g (j + 4) = infPfWord g (j + 9) := by
    simpa [show j + 5 + 4 = j + 9 by omega] using hov 4 (by omega)
  have h5 : infPfWord g (j + 5) = infPfWord g (j + 10) := by
    simpa [show j + 5 + 5 = j + 10 by omega] using hov 5 (by omega)
  rcases Nat.mod_two_eq_zero_or_one j with hj_even | hj_odd
  · set r := j / 2
    have e0 := infPfWord_even_div_two_eq g (n := j) (k := r) (by omega) (by omega)
    have e4 := infPfWord_even_div_two_eq g (n := j + 4) (k := r + 2) (by omega) (by omega)
    have e6 := infPfWord_even_div_two_eq g (n := j + 6) (k := r + 3) (by omega) (by omega)
    have e10 := infPfWord_even_div_two_eq g (n := j + 10) (k := r + 5) (by omega) (by omega)
    have ho1 := infPfWord_odd_add_two_eq g (n := j + 1) (m := j + 3) (by omega) (by omega)
    have ho2 := infPfWord_odd_add_two_eq g (n := j + 3) (m := j + 5) (by omega) (by omega)
    have ho3 := infPfWord_odd_add_two_eq g (n := j + 5) (m := j + 7) (by omega) (by omega)
    have ho4 := infPfWord_odd_add_two_eq g (n := j + 7) (m := j + 9) (by omega) (by omega)
    rcases Nat.mod_two_eq_zero_or_one r with hr_even | hr_odd
    · have hod := infPfWord_odd_add_two_eq (fun i ↦ g (i + 1)) (n := r + 3) (m := r + 5)
        (by omega) (by omega)
      have hmem := hg.tail.infPfWord_mem (n := r + 3) (by omega)
      omega
    · have hod := infPfWord_odd_add_two_eq (fun i ↦ g (i + 1)) hr_odd rfl
      have hmem := hg.tail.infPfWord_mem (n := r) (by omega)
      omega
  · have ho0 := infPfWord_odd_add_two_eq g hj_odd rfl
    have ho1 := infPfWord_odd_add_two_eq g (n := j + 6) (m := j + 8) (by omega) (by omega)
    have ho2 := infPfWord_odd_add_two_eq g (n := j + 8) (m := j + 10) (by omega) (by omega)
    refine not_infPfWord_even_alt_four hg (m := j + 1) (by omega) (by omega) ?_ ?_ ?_ <;>
      simp only [show j + 1 + 2 = j + 3 by omega, show j + 1 + 4 = j + 5 by omega,
        show j + 1 + 6 = j + 7 by omega] <;> omega

/-- Any overlap `∀ t ≤ p, infPfWord g (j + t) = infPfWord g (j + p + t)` with `j ≥ 1` and `p ≥ 1`
has period `p = 1` or `p = 3`. -/
theorem infPfWord_overlap_period_one_or_three {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) {j p : ℕ}
    (hj : 1 ≤ j) (hp : 1 ≤ p)
    (hov : ∀ t ≤ p, infPfWord g (j + t) = infPfWord g (j + p + t)) : p = 1 ∨ p = 3 := by
  rcases Nat.mod_two_eq_zero_or_one p with hp_even | hp_odd
  · exfalso
    refine not_infPfWord_even_square hg hj (q := p / 2) (by omega) fun t ht ↦ ?_
    simpa [show 2 * (p / 2) = p by omega] using hov t (by omega)
  · by_cases hp7 : 7 ≤ p
    · exact (not_infPfWord_overlap_period_ge_seven hg hj hp7 hp_odd hov).elim
    · by_cases hp5 : p = 5
      · subst hp5
        exact (not_infPfWord_overlap_period_five hg hj hov).elim
      · omega

/-- A period-`1` overlap in `infPfWord g` (`j ≥ 1`) cannot extend to `infPfWord g (j + 2) =
infPfWord g (j + 3)`. -/
theorem not_infPfWord_overlap_period_one_extend {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) {j : ℕ}
    (hj : 1 ≤ j) (hov : ∀ t ≤ 1, infPfWord g (j + t) = infPfWord g (j + 1 + t))
    (hext : infPfWord g (j + 2) = infPfWord g (j + 3)) : False :=
  not_infPfWord_const_four hg hj (hov 0 (by omega)) (hov 1 (by omega)) hext

/-- Exact classification of period-`3` overlaps in `infPfWord g` (`j ≥ 1`): the starting index `j`
is even, and the seven consecutive values are `[-s, s, s, -s, s, s, -s]` where
`s = infPfWord g (j + 1)`. -/
theorem infPfWord_overlap_period_three_class {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) {j : ℕ}
    (hj : 1 ≤ j) (hov : ∀ t ≤ 3, infPfWord g (j + t) = infPfWord g (j + 3 + t)) :
    j % 2 = 0 ∧
      let s := infPfWord g (j + 1)
      infPfWord g j = -s ∧ infPfWord g (j + 2) = s ∧ infPfWord g (j + 3) = -s ∧
        infPfWord g (j + 4) = s ∧ infPfWord g (j + 5) = s ∧ infPfWord g (j + 6) = -s := by
  have h0 : infPfWord g j = infPfWord g (j + 3) := by simpa using hov 0 (by omega)
  have h1 : infPfWord g (j + 1) = infPfWord g (j + 4) := by
    simpa [show j + 3 + 1 = j + 4 by omega] using hov 1 (by omega)
  have h2 : infPfWord g (j + 2) = infPfWord g (j + 5) := by
    simpa [show j + 3 + 2 = j + 5 by omega] using hov 2 (by omega)
  have h3 : infPfWord g (j + 3) = infPfWord g (j + 6) := by
    simpa [show j + 3 + 3 = j + 6 by omega] using hov 3 (by omega)
  rcases Nat.mod_two_eq_zero_or_one j with hj_even | hj_odd
  · have ho1 := infPfWord_odd_add_two_eq g (n := j + 1) (m := j + 3) (by omega) (by omega)
    have ho2 := infPfWord_odd_add_two_eq g (n := j + 3) (m := j + 5) (by omega) (by omega)
    refine ⟨hj_even, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · exfalso
    obtain ⟨_, _, ha3⟩ := infPfWord_odd_alt_four g hj_odd
    have hmem := hg.infPfWord_mem hj
    omega

/-- A period-`3` overlap in `infPfWord g` (`j ≥ 1`) cannot extend to `infPfWord g (j + 4) =
infPfWord g (j + 7)`. -/
theorem not_infPfWord_overlap_period_three_extend {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) {j : ℕ}
    (hj : 1 ≤ j) (hov : ∀ t ≤ 3, infPfWord g (j + t) = infPfWord g (j + 3 + t))
    (hext : infPfWord g (j + 4) = infPfWord g (j + 7)) : False := by
  obtain ⟨hj_even, _, _, _, h4, h5, _⟩ := infPfWord_overlap_period_three_class hg hj hov
  have ho := infPfWord_odd_add_two_eq g (n := j + 5) (m := j + 7) (by omega) (by omega)
  have hmem := hg.infPfWord_mem (n := j + 1) (by omega)
  omega

/-- Bridge from a run-length square of period `p` in `infPfRunLen f` to a period-`p` overlap
in `augPf (assocSeq f)`. -/
theorem IsUnfoldingSeq.augPf_overlap_of_infPfRunLen_square {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {i p : ℕ} (hi : 1 ≤ i)
    (hsq : ∀ t < p, infPfRunLen f (i + t) = infPfRunLen f (i + p + t)) :
    ∀ t ≤ p, augPf (Papers.arxiv_2412_17930.assocSeq f) (i - 1 + t) =
      augPf (Papers.arxiv_2412_17930.assocSeq f) (i - 1 + p + t) := by
  set g := Papers.arxiv_2412_17930.assocSeq f
  have hg : IsUnfoldingSeq g := hf.assocSeq
  have hdiff : ∀ t ≤ p,
      augPf g (i - 1 + t) - augPf g (i - 1) =
        augPf g (i - 1 + p + t) - augPf g (i - 1 + p) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := hf.two_mul_infPfRunLen_succ (i - 1 + t)
      have h2 := hf.two_mul_infPfRunLen_succ (i - 1 + p + t)
      have hR := hsq t (by omega)
      have hih := ih (by omega)
      rw [show i - 1 + t + 1 = i + t by omega] at h1
      rw [show i - 1 + p + t + 1 = i + p + t by omega] at h2
      change 2 * (infPfRunLen f (i + t) : ℤ) =
        4 + augPf g (i + t) - augPf g (i - 1 + t) at h1
      change 2 * (infPfRunLen f (i + p + t) : ℤ) =
        4 + augPf g (i + p + t) - augPf g (i - 1 + p + t) at h2
      rw [show i - 1 + (t + 1) = i + t by omega, show i - 1 + p + (t + 1) = i + p + t by omega]
      omega
  have hp_eq := hdiff p le_rfl
  have ha := hg.augPf_mem (i - 1)
  have hb := hg.augPf_mem (i - 1 + p)
  have hc := hg.augPf_mem (i - 1 + p + p)
  have hab : augPf g (i - 1) = augPf g (i - 1 + p) := by omega
  intro t ht
  have := hdiff t ht
  omega

end PaperfoldingAvoidance

section OverlapFreeness

/-- A finite list `w : List α` is an overlap if it has the form `a :: x ++ a :: x ++ [a]` for
some letter `a : α` and word `x : List α`. -/
def IsOverlap {α : Type*} (w : List α) : Prop :=
  ∃ (a : α) (x : List α), w = a :: x ++ a :: x ++ [a]

lemma isOverlap_def {α : Type*} (w : List α) :
    IsOverlap w = ∃ (a : α) (x : List α), w = a :: x ++ a :: x ++ [a] := rfl

@[simp, grind =] lemma isOverlap_iff {α : Type*} {w : List α} :
    IsOverlap w ↔ ∃ (a : α) (x : List α), w = a :: x ++ a :: x ++ [a] := Iff.rfl

/-- Characterization of overlaps by period: `w` is an overlap iff `w.length = 2 * p + 1` for some
`p ≥ 1` and `w[t]? = w[p + t]?` for all `t ≤ p`. -/
theorem isOverlap_iff_exists_period {α : Type*} {w : List α} :
    IsOverlap w ↔
      ∃ p : ℕ, 1 ≤ p ∧ w.length = 2 * p + 1 ∧ ∀ t ≤ p, w[t]? = w[p + t]? := by
  constructor
  · rintro ⟨a, x, rfl⟩
    set u := a :: x
    have hu_len : u.length = x.length + 1 := rfl
    have hcat : a :: x ++ a :: x ++ [a] = u ++ (u ++ [a]) := List.append_assoc u u [a]
    refine ⟨u.length, by omega, by rw [hcat]; simp; omega, fun t ht ↦ ?_⟩
    rw [hcat]
    rcases lt_or_eq_of_le ht with hlt | rfl
    · rw [List.getElem?_append_left hlt, List.getElem?_append_right (by omega),
        show u.length + t - u.length = t by omega, List.getElem?_append_left hlt]
    · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_append_left (by omega),
        List.getElem?_append_right (by omega), show u.length + u.length - u.length = u.length by
          omega, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
  · rintro ⟨p, hp, hlen, hper⟩
    set a := w[0]'(by omega)
    set x := (w.take p).tail
    have hax : a :: x = w.take p := by
      refine List.ext_getElem (by simp [x]; omega) fun r hr1 hr2 ↦ ?_
      cases r with
      | zero => simp [a]
      | succ r' => simp [x]
    refine ⟨a, x, List.ext_getElem? fun k ↦ ?_⟩
    rw [List.append_assoc (a :: x) (a :: x) [a], hax]
    have hlen_tp : (w.take p).length = p := by simp; omega
    by_cases hk1 : k < p
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hk1]
    · by_cases hk2 : k < 2 * p
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
          List.getElem?_take_of_lt (by omega), hlen_tp]
        simpa [show p + (k - p) = k by omega] using (hper (k - p) (by omega)).symm
      · by_cases hk3 : k = 2 * p
        · subst hk3
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            hlen_tp, show 2 * p - p - p = 0 by omega, List.getElem?_singleton]
          simp only [↓reduceIte]
          have h0 := hper 0 (by omega)
          have hp' := hper p le_rfl
          rw [List.getElem?_eq_getElem (by omega)] at h0
          simpa [a, show p + p = 2 * p by omega] using (h0.trans hp').symm
        · rw [List.getElem?_eq_none (by omega),
            List.getElem?_eq_none (by simp [hlen_tp]; omega)]

/-- Every infinite paperfolding run-length sequence is overlap-free in index form: there are no
`i ≥ 1` and `p ≥ 1` with `infPfRunLen f (i + t) = infPfRunLen f (i + p + t)` for all `t ≤ p`. -/
theorem IsUnfoldingSeq.infPfRunLen_overlapFree {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) :
    ∀ i p : ℕ, 1 ≤ i → 1 ≤ p → ¬ ∀ t ≤ p, infPfRunLen f (i + t) = infPfRunLen f (i + p + t) := by
  intro i p hi hp hov
  set g := Papers.arxiv_2412_17930.assocSeq f
  have hg : IsUnfoldingSeq g := hf.assocSeq
  have haug : ∀ t ≤ p, augPf g (i - 1 + t) = augPf g (i - 1 + p + t) :=
    hf.augPf_overlap_of_infPfRunLen_square hi fun t ht ↦ hov t ht.le
  have hext_aug : augPf g (i - 1 + (p + 1)) = augPf g (i - 1 + p + (p + 1)) := by
    have h1 := hf.two_mul_infPfRunLen_succ (i - 1 + p)
    have h2 := hf.two_mul_infPfRunLen_succ (i - 1 + p + p)
    have hR := hov p le_rfl
    have hp0 := haug p le_rfl
    rw [show i - 1 + p + 1 = i + p by omega] at h1
    rw [show i - 1 + p + p + 1 = i + p + p by omega] at h2
    change 2 * (infPfRunLen f (i + p) : ℤ) =
      4 + augPf g (i + p) - augPf g (i - 1 + p) at h1
    change 2 * (infPfRunLen f (i + p + p) : ℤ) =
      4 + augPf g (i + p + p) - augPf g (i - 1 + p + p) at h2
    rw [show i - 1 + (p + 1) = i + p by omega, show i - 1 + p + (p + 1) = i + p + p by omega]
    omega
  obtain ⟨j, hj, hslice⟩ := exists_infPfWord_slice_eq_augPf_slice hg (i - 1) (2 * p + 2)
  have hw_ov : ∀ t ≤ p, infPfWord g (j + t) = infPfWord g (j + p + t) := fun t ht ↦ by
    rw [hslice t (by omega), show j + p + t = j + (p + t) by omega, hslice (p + t) (by omega),
      show i - 1 + (p + t) = i - 1 + p + t by omega]
    exact haug t ht
  have hw_ext : infPfWord g (j + (p + 1)) = infPfWord g (j + p + (p + 1)) := by
    rw [hslice (p + 1) (by omega), show j + p + (p + 1) = j + (p + (p + 1)) by omega,
      hslice (p + (p + 1)) (by omega), show i - 1 + (p + (p + 1)) = i - 1 + p + (p + 1) by omega]
    exact hext_aug
  rcases infPfWord_overlap_period_one_or_three hg hj hp hw_ov with rfl | rfl
  · exact not_infPfWord_overlap_period_one_extend hg hj hw_ov hw_ext
  · exact not_infPfWord_overlap_period_three_extend hg hj hw_ov hw_ext

/-- No factor of the infinite paperfolding run-length sequence is an overlap. -/
theorem IsUnfoldingSeq.not_isOverlap_of_mem_oneSidedWordFactors {f : ℕ → ℤ}
    (hf : IsUnfoldingSeq f) {u : List ℕ}
    (hu : u ∈ InfiniteWord.oneSidedWordFactors (fun i ↦ infPfRunLen f (i + 1))) :
    ¬ IsOverlap u := by
  rw [InfiniteWord.mem_oneSidedWordFactors_iff] at hu
  rcases hu with ⟨k, hk⟩
  rw [isOverlap_iff_exists_period]
  rintro ⟨p, hp, hlen, hper⟩
  refine hf.infPfRunLen_overlapFree (k + 1) p (by omega) hp fun t ht ↦ ?_
  have hget : ∀ r < u.length, u[r]? = some (infPfRunLen f (k + 1 + r)) := fun r hr ↦ by
    rw [← hk, List.getElem?_eq_getElem (by simp [hr]), InfiniteWord.getElem_infSlice]
    congr 2; omega
  have h1 := hper t ht
  rw [hget t (by omega), hget (p + t) (by omega)] at h1
  simpa [Nat.add_assoc] using Option.some.inj h1

/-- Every finite paperfolding run-length sequence `pfRuns f` is overlap-free. -/
theorem IsUnfoldingList.pfRuns_overlapFree {f : List ℤ} (hf : IsUnfoldingList f) {u : List ℕ}
    (hu : u <:+: pfRuns f) : ¬ IsOverlap u := by
  by_cases hf2 : 2 ≤ f.length
  · exact hf.isUnfoldingSeq_extendUnfolding.not_isOverlap_of_mem_oneSidedWordFactors
      (hf.mem_oneSidedWordFactors_extendUnfolding_of_isInfix hf2 hu)
  · rw [isOverlap_iff_exists_period]
    rintro ⟨p, hp, hlen, _⟩
    have hle : u.length ≤ (pfRuns f).length := hu.length_le
    rcases f with _ | ⟨a, _ | _⟩ <;> simp_all

/-- `IsOverlap w` agrees with the canonical `List.IsWordOverlap w` predicate. -/
theorem isOverlap_iff_isWordOverlap {α : Type*} {w : List α} :
    IsOverlap w ↔ w.IsWordOverlap := by
  rw [isOverlap_iff, List.isWordOverlap_iff]
  simp only [List.singleton_append, List.append_assoc]

/-- Every infinite paperfolding run-length sequence is overlap-free in the canonical
`List.IsOverlapFreeInf` sense. -/
theorem IsUnfoldingSeq.isOverlapFreeInf_infPfRunLen {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) :
    List.IsOverlapFreeInf (fun i ↦ infPfRunLen f (i + 1)) := by
  rw [List.isOverlapFreeInf_iff]
  intro u hu hov
  rw [List.isFactorOfInf_iff] at hu
  simp only [List.infSlice_eq_ofFn] at hu
  exact hf.not_isOverlap_of_mem_oneSidedWordFactors hu (isOverlap_iff_isWordOverlap.mpr hov)

/-- Every finite paperfolding run-length sequence `pfRuns f` is overlap-free in the canonical
`List.IsOverlapFreeWord` sense. -/
theorem IsUnfoldingList.isOverlapFreeWord_pfRuns {f : List ℤ} (hf : IsUnfoldingList f) :
    (pfRuns f).IsOverlapFreeWord := by
  rw [List.isOverlapFreeWord_iff]
  intro u hu hov
  exact hf.pfRuns_overlapFree hu (isOverlap_iff_isWordOverlap.mpr hov)

end OverlapFreeness

section SquareCharacterization

/-- Every nonempty square `z ++ z` occurring in an infinite paperfolding run-length sequence has
root `z ∈ {[2], [1, 2, 3], [3, 2, 1]}`. -/
theorem IsUnfoldingSeq.infPfRunLen_square_eq {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) {z : List ℕ}
    (hz : z ≠ [])
    (hsq : z ++ z ∈ InfiniteWord.oneSidedWordFactors (fun i ↦ infPfRunLen f (i + 1))) :
    z = [2] ∨ z = [1, 2, 3] ∨ z = [3, 2, 1] := by
  rw [InfiniteWord.mem_oneSidedWordFactors_iff] at hsq
  rcases hsq with ⟨k, hk⟩
  set p := z.length
  have hp : 1 ≤ p := List.length_pos_of_ne_nil hz
  have hget : ∀ r (hr : r < 2 * p), (z ++ z)[r]'(by simp; omega) =
      infPfRunLen f (k + 1 + r) := fun r hr ↦ by
    have h1 := congrArg (·[r]?) hk
    rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by simp; omega), InfiniteWord.getElem_infSlice] at h1
    simpa [show k + r + 1 = k + 1 + r by omega] using (Option.some.inj h1).symm
  have hR_sq : ∀ t < p, infPfRunLen f (k + 1 + t) = infPfRunLen f (k + 1 + p + t) := fun t ht ↦ by
    rw [show k + 1 + p + t = k + 1 + (p + t) by omega,
      ← hget t (by omega), ← hget (p + t) (by omega),
      List.getElem_append_left ht, List.getElem_append_right (by omega)]
    congr 1; omega
  set g := Papers.arxiv_2412_17930.assocSeq f
  have hg : IsUnfoldingSeq g := hf.assocSeq
  have haug := hf.augPf_overlap_of_infPfRunLen_square (i := k + 1) (by omega) hR_sq
  obtain ⟨j, hj, hslice⟩ := exists_infPfWord_slice_eq_augPf_slice hg k (2 * p + 1)
  have hw_ov : ∀ t ≤ p, infPfWord g (j + t) = infPfWord g (j + p + t) := fun t ht ↦ by
    rw [hslice t (by omega), show j + p + t = j + (p + t) by omega, hslice (p + t) (by omega)]
    simpa [Nat.add_assoc] using haug t ht
  have hz_step : ∀ r m (hr : r < p), m = r + 1 →
      2 * (z[r]'hr : ℤ) = 4 + infPfWord g (j + m) - infPfWord g (j + r) := fun r m hr hm ↦ by
    have hz_eq : z[r]'hr = infPfRunLen f (k + r + 1) := by
      rw [show k + r + 1 = k + 1 + r by omega, ← hget r (by omega), List.getElem_append_left hr]
    rw [hz_eq]
    have hR := hf.two_mul_infPfRunLen_succ (k + r)
    change 2 * (infPfRunLen f (k + r + 1) : ℤ) = 4 + augPf g (k + r + 1) - augPf g (k + r) at hR
    rw [hslice m (by omega), hslice r (by omega), show k + m = k + r + 1 by omega]
    exact hR
  rcases infPfWord_overlap_period_one_or_three hg hj hp hw_ov with hp1 | hp3
  · left
    have h0 : infPfWord g j = infPfWord g (j + 1) := by simpa [hp1] using hw_ov 0 (by omega)
    have hR0 := hz_step 0 1 (by omega) rfl; simp only [Nat.add_zero] at hR0
    exact list_eq_of_length_one hp1 (by omega)
  · obtain ⟨_, h0, h2, h3, _, _, _⟩ := infPfWord_overlap_period_three_class hg hj (hp3 ▸ hw_ov)
    have hs_mem := hg.infPfWord_mem (n := j + 1) (by omega)
    have hR0 := hz_step 0 1 (by omega) rfl; simp only [Nat.add_zero] at hR0
    have hR1 := hz_step 1 2 (by omega) rfl
    have hR2 := hz_step 2 3 (by omega) rfl
    rcases hs_mem with hs | hs
    · right; right; exact list_eq_of_length_three hp3 (by omega) (by omega) (by omega)
    · right; left; exact list_eq_of_length_three hp3 (by omega) (by omega) (by omega)

/-- Every nonempty square `z ++ z` occurring in a finite paperfolding run-length sequence `pfRuns f`
has root `z ∈ {[2], [1, 2, 3], [3, 2, 1]}`. -/
theorem IsUnfoldingList.pfRuns_square_eq {f : List ℤ} (hf : IsUnfoldingList f) {z : List ℕ}
    (hz : z ≠ []) (hsq : z ++ z <:+: pfRuns f) :
    z = [2] ∨ z = [1, 2, 3] ∨ z = [3, 2, 1] := by
  by_cases hf2 : 2 ≤ f.length
  · exact hf.isUnfoldingSeq_extendUnfolding.infPfRunLen_square_eq hz
      (hf.mem_oneSidedWordFactors_extendUnfolding_of_isInfix hf2 hsq)
  · exfalso
    have hlen : (z ++ z).length ≤ (pfRuns f).length := hsq.length_le
    have hz_pos : 1 ≤ z.length := List.length_pos_of_ne_nil hz
    rcases f with _ | ⟨a, _ | _⟩ <;> simp_all
    omega

/-- Every `List.IsWordSquare` occurring in an infinite paperfolding run-length sequence is one of
`[2, 2]`, `[1, 2, 3, 1, 2, 3]`, or `[3, 2, 1, 3, 2, 1]`. -/
theorem IsUnfoldingSeq.infPfRunLen_wordSquare_eq {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {u : List ℕ} (hu_sq : u.IsWordSquare)
    (hu_mem : u ∈ InfiniteWord.oneSidedWordFactors (fun i ↦ infPfRunLen f (i + 1))) :
    u = [2, 2] ∨ u = [1, 2, 3, 1, 2, 3] ∨ u = [3, 2, 1, 3, 2, 1] := by
  rw [List.isWordSquare_iff] at hu_sq
  rcases hu_sq with ⟨z, hz_ne, rfl⟩
  rcases hf.infPfRunLen_square_eq hz_ne hu_mem with rfl | rfl | rfl <;> simp

/-- Every `List.IsWordSquare` occurring in a finite paperfolding run-length sequence `pfRuns f` is
one of `[2, 2]`, `[1, 2, 3, 1, 2, 3]`, or `[3, 2, 1, 3, 2, 1]`. -/
theorem IsUnfoldingList.pfRuns_wordSquare_eq {f : List ℤ} (hf : IsUnfoldingList f)
    {u : List ℕ} (hu_sq : u.IsWordSquare) (hu_mem : u <:+: pfRuns f) :
    u = [2, 2] ∨ u = [1, 2, 3, 1, 2, 3] ∨ u = [3, 2, 1, 3, 2, 1] := by
  rw [List.isWordSquare_iff] at hu_sq
  rcases hu_sq with ⟨z, hz_ne, rfl⟩
  rcases hf.pfRuns_square_eq hz_ne hu_mem with rfl | rfl | rfl <;> simp

end SquareCharacterization

section PresenceOfSquares

/-- For any nonempty finite unfolding list `f` and any unfolding list `g`, `(pfRuns f).dropLast`
is a prefix of `pfRuns (f ++ g)`. -/
theorem pfRuns_dropLast_prefix_append {f g : List ℤ} (hf : IsUnfoldingList f)
    (hg : IsUnfoldingList g) (hf_ne : f ≠ []) :
    (pfRuns f).dropLast <+: pfRuns (f ++ g) := by
  have hfg : IsUnfoldingList (f ++ g) := isUnfoldingList_append.mpr ⟨hf, hg⟩
  have htake := pfRuns_take_eq_of_le hfg (k := f.length) (List.length_pos_of_ne_nil hf_ne) (by simp)
  rw [List.take_left] at htake
  have hdl : (pfRuns f).dropLast = (pfRuns f).take (2 ^ (f.length - 1) - 1) := by
    rw [List.dropLast_eq_take, length_pfRuns hf hf_ne]
  rw [hdl, ← htake]
  exact List.take_prefix _ _

/-- For any unfolding list `f` and `1 ≤ k ≤ f.length`, `(pfRuns (f.take k)).dropLast` is a prefix
of `pfRuns f`. -/
theorem pfRuns_take_dropLast_prefix {f : List ℤ} (hf : IsUnfoldingList f) {k : ℕ}
    (hk : 1 ≤ k) (hkf : k ≤ f.length) :
    (pfRuns (f.take k)).dropLast <+: pfRuns f := by
  have hne : f.take k ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have h := pfRuns_dropLast_prefix_append (hf.take k) (hf.drop k) hne
  rwa [List.take_append_drop] at h

private def augPfBitAt (g : Fin 6 → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, idx, n =>
    if n = 0 then true
    else if n % 2 = 1 then
      let b := if h : idx < 6 then g ⟨idx, h⟩ else true
      if (n / 2) % 2 = 0 then b else !b
    else
      augPfBitAt g k (idx + 1) (n / 2)

private def augPfBit (g : Fin 6 → Bool) (n : ℕ) : Bool :=
  augPfBitAt g 6 0 n

private def runLenBit (g : Fin 6 → Bool) (n : ℕ) : ℕ :=
  match augPfBit g (n - 1), augPfBit g n with
  | true, false => 1
  | false, true => 3
  | _, _ => 2

private lemma augPfBitAt_spec {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) :
    ∀ k idx n, k + idx ≤ 6 → n < 2 ^ k →
      augPf (fun i ↦ g (i + idx)) n =
        if augPfBitAt (fun i : Fin 6 ↦ decide (g i = 1)) k idx n then 1 else -1 := by
  intro k
  induction k with
  | zero =>
    intro idx n _ hn
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp [augPfBitAt]
  | succ k ih =>
    intro idx n hk hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [augPfBitAt]
    · rcases Nat.mod_two_eq_zero_or_one n with hn_even | hn_odd
      · have hhalf : n / 2 < 2 ^ k := by rw [Nat.pow_succ'] at hn; omega
        have hstep : augPf (fun i ↦ g (i + idx)) n =
            augPf (fun i ↦ g (i + (idx + 1))) (n / 2) := by
          conv_lhs => rw [show n = 2 * (n / 2) by omega]
          rw [augPf_two_mul (fun i ↦ g (i + idx)) (by omega)]
          have hfn : (fun i ↦ g (i + 1 + idx)) = (fun i ↦ g (i + (idx + 1))) := by
            funext i; congr 1; omega
          rw [hfn]
        rw [hstep, augPfBitAt]
        simp only [hn0, ↓reduceIte, show ¬ n % 2 = 1 by omega]
        exact ih (idx + 1) (n / 2) (by omega) hhalf
      · have hidx : idx < 6 := by omega
        conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega]
        rw [augPf_two_mul_add_one_mod, augPfBitAt]
        simp only [hn0, ↓reduceIte, hn_odd, hidx, Nat.zero_add]
        rcases hg idx with hpos | hneg
        · simp only [hpos, decide_true]; by_cases hm : n / 2 % 2 = 0 <;> simp [hm]
        · simp only [hneg, show (-1 : ℤ) ≠ 1 by decide, decide_false]
          by_cases hm : n / 2 % 2 = 0 <;> simp [hm]

private lemma infPfRunLen_eq_runLenBit {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n < 64) :
    infPfRunLen f n = runLenBit (fun i : Fin 6 ↦ decide (assocSeq f i = 1)) n := by
  have h1 := augPfBitAt_spec hf.assocSeq 6 0 (n - 1) le_rfl (by omega)
  have h2 := augPfBitAt_spec hf.assocSeq 6 0 n le_rfl (by omega)
  have hR := hf.two_mul_infPfRunLen hn1
  have hfn : (fun i ↦ assocSeq f (i + 0)) = assocSeq f := by
    funext i; simp
  rw [hfn] at h1 h2
  dsimp only [runLenBit, augPfBit]
  rw [h1, h2] at hR
  cases hA : augPfBitAt (fun i : Fin 6 ↦ decide (assocSeq f i = 1)) 6 0 (n - 1) <;>
    cases hB : augPfBitAt (fun i : Fin 6 ↦ decide (assocSeq f i = 1)) 6 0 n <;>
    rw [hA, hB] at hR <;> simp at hR ⊢ <;> omega

private lemma toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

private def mkFin6OfNat (c : Fin 64) : Fin 6 → Bool
  | ⟨0, _⟩ => (c.val / 32) % 2 == 1
  | ⟨1, _⟩ => (c.val / 16) % 2 == 1
  | ⟨2, _⟩ => (c.val / 8) % 2 == 1
  | ⟨3, _⟩ => (c.val / 4) % 2 == 1
  | ⟨4, _⟩ => (c.val / 2) % 2 == 1
  | ⟨5, _⟩ => c.val % 2 == 1

private def packFin6 (g : Fin 6 → Bool) : Fin 64 :=
  ⟨32 * (g 0).toNat + 16 * (g 1).toNat + 8 * (g 2).toNat +
    4 * (g 3).toNat + 2 * (g 4).toNat + (g 5).toNat, by
    have h0 := toNat_le_one (g 0); have h1 := toNat_le_one (g 1)
    have h2 := toNat_le_one (g 2); have h3 := toNat_le_one (g 3)
    have h4 := toNat_le_one (g 4); have h5 := toNat_le_one (g 5)
    omega⟩

private lemma mkFin6OfNat_packFin6 (g : Fin 6 → Bool) :
    mkFin6OfNat (packFin6 g) = g := by
  have h0 := toNat_le_one (g 0); have h1 := toNat_le_one (g 1)
  have h2 := toNat_le_one (g 2); have h3 := toNat_le_one (g 3)
  have h4 := toNat_le_one (g 4); have h5 := toNat_le_one (g 5)
  funext ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | _ | _ | i
  · change (((packFin6 g).val / 32) % 2 == 1) = g 0
    dsimp only [packFin6]
    cases g 0
    · rw [beq_eq_false_iff_ne, show false.toNat = 0 from rfl]; omega
    · rw [beq_iff_eq, show true.toNat = 1 from rfl]; omega
  · change (((packFin6 g).val / 16) % 2 == 1) = g 1
    dsimp only [packFin6]
    cases g 1
    · rw [beq_eq_false_iff_ne, show false.toNat = 0 from rfl]; omega
    · rw [beq_iff_eq, show true.toNat = 1 from rfl]; omega
  · change (((packFin6 g).val / 8) % 2 == 1) = g 2
    dsimp only [packFin6]
    cases g 2
    · rw [beq_eq_false_iff_ne, show false.toNat = 0 from rfl]; omega
    · rw [beq_iff_eq, show true.toNat = 1 from rfl]; omega
  · change (((packFin6 g).val / 4) % 2 == 1) = g 3
    dsimp only [packFin6]
    cases g 3
    · rw [beq_eq_false_iff_ne, show false.toNat = 0 from rfl]; omega
    · rw [beq_iff_eq, show true.toNat = 1 from rfl]; omega
  · change (((packFin6 g).val / 2) % 2 == 1) = g 4
    dsimp only [packFin6]
    cases g 4
    · rw [beq_eq_false_iff_ne, show false.toNat = 0 from rfl]; omega
    · rw [beq_iff_eq, show true.toNat = 1 from rfl]; omega
  · change ((packFin6 g).val % 2 == 1) = g 5
    dsimp only [packFin6]
    cases g 5
    · rw [beq_eq_false_iff_ne, show false.toNat = 0 from rfl]; omega
    · rw [beq_iff_eq, show true.toNat = 1 from rfl]; omega
  · omega

private def idx22 : Array ℕ := #[
  8, 8, 8, 8, 6, 6, 6, 6, 8, 8, 8, 8, 6, 6, 6, 6,
  4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def idx123 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 24, 24, 24, 24, 8, 8, 8, 8,
  12, 12, 28, 44, 12, 12, 28, 44, 4, 4, 4, 4, 20, 20, 20, 20,
  6, 6, 6, 6, 22, 22, 22, 22, 14, 14, 30, 46, 14, 14, 30, 46,
  18, 18, 18, 18, 2, 2, 2, 2, 42, 26, 10, 10, 42, 26, 10, 10]

private def idx321 : Array ℕ := #[
  10, 10, 26, 42, 10, 10, 26, 42, 2, 2, 2, 2, 18, 18, 18, 18,
  46, 30, 14, 14, 46, 30, 14, 14, 22, 22, 22, 22, 6, 6, 6, 6,
  20, 20, 20, 20, 4, 4, 4, 4, 44, 28, 12, 12, 44, 28, 12, 12,
  8, 8, 8, 8, 24, 24, 24, 24, 16, 16, 32, 48, 16, 16, 32, 48]

private lemma squares_22_aux :
    ∀ c : Fin 64,
      let m := idx22.getD c.val 0
      let g := mkFin6OfNat c
      m < 62 ∧ runLenBit g (m + 1) = 2 ∧ runLenBit g (m + 2) = 2 := by
  decide

private lemma squares_123_aux :
    ∀ c : Fin 64,
      let m := idx123.getD c.val 0
      let g := mkFin6OfNat c
      m < 58 ∧ runLenBit g (m + 1) = 1 ∧ runLenBit g (m + 2) = 2 ∧
        runLenBit g (m + 3) = 3 ∧ runLenBit g (m + 4) = 1 ∧
        runLenBit g (m + 5) = 2 ∧ runLenBit g (m + 6) = 3 := by
  decide

private lemma squares_321_aux :
    ∀ c : Fin 64,
      let m := idx321.getD c.val 0
      let g := mkFin6OfNat c
      m < 58 ∧ runLenBit g (m + 1) = 3 ∧ runLenBit g (m + 2) = 2 ∧
        runLenBit g (m + 3) = 1 ∧ runLenBit g (m + 4) = 3 ∧
        runLenBit g (m + 5) = 2 ∧ runLenBit g (m + 6) = 1 := by
  decide

private lemma exists_squares_runLenBit (g : Fin 6 → Bool) :
    (∃ i : Fin 62, ∀ t : Fin 2, runLenBit g (i.1 + t.1 + 1) = ([2, 2] : List ℕ)[t.1]) ∧
    (∃ i : Fin 58, ∀ t : Fin 6,
      runLenBit g (i.1 + t.1 + 1) = ([1, 2, 3, 1, 2, 3] : List ℕ)[t.1]) ∧
    (∃ i : Fin 58, ∀ t : Fin 6,
      runLenBit g (i.1 + t.1 + 1) = ([3, 2, 1, 3, 2, 1] : List ℕ)[t.1]) := by
  let c := packFin6 g
  have hmk : mkFin6OfNat c = g := mkFin6OfNat_packFin6 g
  obtain ⟨hm1, ha1, ha2⟩ := squares_22_aux c
  obtain ⟨hm2, hb1, hb2, hb3, hb4, hb5, hb6⟩ := squares_123_aux c
  obtain ⟨hm3, hc1, hc2, hc3, hc4, hc5, hc6⟩ := squares_321_aux c
  rw [hmk] at ha1 ha2 hb1 hb2 hb3 hb4 hb5 hb6 hc1 hc2 hc3 hc4 hc5 hc6
  refine ⟨⟨⟨idx22.getD c.val 0, hm1⟩, fun ⟨t, ht⟩ ↦ ?_⟩,
    ⟨⟨idx123.getD c.val 0, hm2⟩, fun ⟨t, ht⟩ ↦ ?_⟩,
    ⟨⟨idx321.getD c.val 0, hm3⟩, fun ⟨t, ht⟩ ↦ ?_⟩⟩
  · match t, ht with
    | 0, _ => simpa using ha1
    | 1, _ => simpa [Nat.add_assoc] using ha2
  · match t, ht with
    | 0, _ => simpa using hb1
    | 1, _ => simpa [Nat.add_assoc] using hb2
    | 2, _ => simpa [Nat.add_assoc] using hb3
    | 3, _ => simpa [Nat.add_assoc] using hb4
    | 4, _ => simpa [Nat.add_assoc] using hb5
    | 5, _ => simpa [Nat.add_assoc] using hb6
  · match t, ht with
    | 0, _ => simpa using hc1
    | 1, _ => simpa [Nat.add_assoc] using hc2
    | 2, _ => simpa [Nat.add_assoc] using hc3
    | 3, _ => simpa [Nat.add_assoc] using hc4
    | 4, _ => simpa [Nat.add_assoc] using hc5
    | 5, _ => simpa [Nat.add_assoc] using hc6

/-- Every finite paperfolding run-length sequence formed from `7` or more unfolding instructions
contains all three squares `[2, 2]`, `[1, 2, 3, 1, 2, 3]`, and `[3, 2, 1, 3, 2, 1]`. -/
theorem IsUnfoldingList.squares_mem_pfRuns_of_seven_le {f : List ℤ} (hf : IsUnfoldingList f)
    (hf7 : 7 ≤ f.length) :
    [2, 2] <:+: pfRuns f ∧ [1, 2, 3, 1, 2, 3] <:+: pfRuns f ∧ [3, 2, 1, 3, 2, 1] <:+: pfRuns f := by
  set f7 := f.take 7
  have hf7_uf : IsUnfoldingList f7 := hf.take 7
  have hf7_len : f7.length = 7 := by simp [f7, hf7]
  have hpref : (pfRuns f7).dropLast <+: pfRuns f := pfRuns_take_dropLast_prefix hf (by omega) hf7
  set L := (pfRuns f7).dropLast
  have hL_len : L.length = 63 := by
    rw [List.length_dropLast, length_pfRuns hf7_uf (List.ne_nil_of_length_pos (by omega)), hf7_len]
  set F := extendUnfolding f7
  have hF : IsUnfoldingSeq F := hf7_uf.isUnfoldingSeq_extendUnfolding
  set g : Fin 6 → Bool := fun i ↦ decide (Papers.arxiv_2412_17930.assocSeq F i = 1)
  have hL_get : ∀ k (hk : k < 63), L[k]'(by omega) = runLenBit g (k + 1) := fun k hk ↦ by
    have hat : pfRunLenAt f7 (k + 1) = (pfRuns f7)[k]'(by
        rw [length_pfRuns hf7_uf (List.ne_nil_of_length_pos (by omega)), hf7_len]; omega) := by
      simpa using pfRunLenAt_eq_getElem (f := f7) (n := k + 1) (by omega)
        (by rw [length_pfRuns hf7_uf (List.ne_nil_of_length_pos (by omega)), hf7_len]; omega)
    rw [List.getElem_dropLast, ← hat,
      hf7_uf.pfRunLenAt_eq_infPfRunLen_extendUnfolding (by omega) (by omega)
        (by rw [hf7_len]; omega)]
    exact infPfRunLen_eq_runLenBit hF (by omega) (by omega)
  obtain ⟨⟨i1, h1⟩, ⟨i2, h2⟩, ⟨i3, h3⟩⟩ := exists_squares_runLenBit g
  have hmem : ∀ (v : List ℕ) (m : ℕ), m + v.length ≤ 63 →
      (∀ t : Fin v.length, runLenBit g (m + t.1 + 1) = v[t.1]) → v <:+: pfRuns f :=
    fun v m hi hv ↦ (isInfix_of_getElem_eq (i := m) (by omega) fun t ht ↦ by
      rw [hL_get (m + t) (by omega)]; exact hv ⟨t, ht⟩).trans hpref.isInfix
  exact ⟨hmem _ i1.1 (by simp; omega) h1, hmem _ i2.1 (by simp; omega) h2,
    hmem _ i3.1 (by simp; omega) h3⟩

/-- Every infinite paperfolding run-length sequence contains all three squares `[2, 2]`,
`[1, 2, 3, 1, 2, 3]`, and `[3, 2, 1, 3, 2, 1]` as factors. -/
theorem IsUnfoldingSeq.squares_mem_infPfRunLen {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) :
    [2, 2] ∈ InfiniteWord.oneSidedWordFactors (fun i ↦ infPfRunLen f (i + 1)) ∧
    [1, 2, 3, 1, 2, 3] ∈ InfiniteWord.oneSidedWordFactors (fun i ↦ infPfRunLen f (i + 1)) ∧
    [3, 2, 1, 3, 2, 1] ∈ InfiniteWord.oneSidedWordFactors (fun i ↦ infPfRunLen f (i + 1)) := by
  set g : Fin 6 → Bool := fun i ↦ decide (Papers.arxiv_2412_17930.assocSeq f i = 1)
  obtain ⟨⟨i1, h1⟩, ⟨i2, h2⟩, ⟨i3, h3⟩⟩ := exists_squares_runLenBit g
  have hmem : ∀ (v : List ℕ) (m : ℕ), m + v.length ≤ 63 →
      (∀ t : Fin v.length, runLenBit g (m + t.1 + 1) = v[t.1]) →
      v ∈ InfiniteWord.oneSidedWordFactors (fun i ↦ infPfRunLen f (i + 1)) := fun v m hi hv ↦
    ⟨m, List.ext_getElem (by simp) fun t _ ht ↦ by
      rw [InfiniteWord.getElem_infSlice, infPfRunLen_eq_runLenBit hf (by omega) (by omega)]
      exact hv ⟨t, ht⟩⟩
  exact ⟨hmem _ i1.1 (by simp; omega) h1, hmem _ i2.1 (by simp; omega) h2,
    hmem _ i3.1 (by simp; omega) h3⟩

/-- Sharpness at instruction length `6`: `[1, 1, -1, -1, -1, -1]` is a valid length-`6` unfolding
list whose run-length sequence does not contain the square `[3, 2, 1, 3, 2, 1]`. -/
theorem not_three_two_one_square_pfRuns_len_six :
    IsUnfoldingList [1, 1, -1, -1, -1, -1] ∧
      ([1, 1, -1, -1, -1, -1] : List ℤ).length = 6 ∧
      ¬ ([3, 2, 1, 3, 2, 1] <:+: pfRuns [1, 1, -1, -1, -1, -1]) := by
  decide

end PresenceOfSquares

section Palindromes

private lemma not_infPfWord_antipal_ge_seven {g : ℕ → ℤ} (hg : IsUnfoldingSeq g)
    {j L : ℕ} (hj : 1 ≤ j) (hL7 : 7 ≤ L) (hL_odd : L % 2 = 1)
    (hanti : ∀ r ≤ L, infPfWord g (j + (L - r)) = -infPfWord g (j + r)) : False := by
  let d : ℕ := if j % 2 = 0 then 0 else 1
  have hd : d ≤ 1 := by dsimp [d]; split_ifs <;> omega
  have hev : (j + d) % 2 = 0 := by dsimp [d]; split_ifs <;> omega
  obtain ⟨ha1, ha2, ha3⟩ := infPfWord_odd_alt_four g (n := j + (L - (d + 6))) (by omega)
  have h0 := hanti d (by omega)
  have h2 := hanti (d + 2) (by omega)
  have h4 := hanti (d + 4) (by omega)
  have h6 := hanti (d + 6) (by omega)
  rw [show j + (L - (d + 6)) + 2 = j + (L - (d + 4)) by omega] at ha1
  rw [show j + (L - (d + 6)) + 4 = j + (L - (d + 2)) by omega] at ha2
  rw [show j + (L - (d + 6)) + 6 = j + (L - d) by omega] at ha3
  refine not_infPfWord_even_alt_four hg (m := j + d) (by omega) hev ?_ ?_ ?_ <;>
    simp only [show j + d + 2 = j + (d + 2) by omega, show j + d + 4 = j + (d + 4) by omega,
      show j + d + 6 = j + (d + 6) by omega] <;> omega

private lemma infPfWord_antipal_len_three {g : ℕ → ℤ} {j : ℕ}
    (hanti : ∀ r ≤ 3, infPfWord g (j + (3 - r)) = -infPfWord g (j + r)) :
    infPfWord g (j + 1) = infPfWord g j ∧
      infPfWord g (j + 2) = -infPfWord g j ∧
      infPfWord g (j + 3) = -infPfWord g j := by
  have h0 : infPfWord g (j + 3) = -infPfWord g j := by simpa using hanti 0 (by omega)
  have h1 : infPfWord g (j + 2) = -infPfWord g (j + 1) := by simpa using hanti 1 (by omega)
  rcases Nat.mod_two_eq_zero_or_one j with hj_even | hj_odd
  · have ho := infPfWord_odd_add_two_eq g (n := j + 1) (m := j + 3) (by omega) (by omega); omega
  · have ho := infPfWord_odd_add_two_eq g hj_odd rfl; omega

private lemma infPfWord_antipal_len_five {g : ℕ → ℤ} {j : ℕ}
    (hanti : ∀ r ≤ 5, infPfWord g (j + (5 - r)) = -infPfWord g (j + r)) :
    infPfWord g (j + 1) = -infPfWord g j ∧
      infPfWord g (j + 2) = -infPfWord g j ∧
      infPfWord g (j + 3) = infPfWord g j ∧
      infPfWord g (j + 4) = infPfWord g j ∧
      infPfWord g (j + 5) = -infPfWord g j := by
  have h0 : infPfWord g (j + 5) = -infPfWord g j := by simpa using hanti 0 (by omega)
  have h1 : infPfWord g (j + 4) = -infPfWord g (j + 1) := by simpa using hanti 1 (by omega)
  have h2 : infPfWord g (j + 3) = -infPfWord g (j + 2) := by simpa using hanti 2 (by omega)
  rcases Nat.mod_two_eq_zero_or_one j with hj_even | hj_odd
  · have ho1 := infPfWord_odd_add_two_eq g (n := j + 1) (m := j + 3) (by omega) (by omega)
    have ho2 := infPfWord_odd_add_two_eq g (n := j + 3) (m := j + 5) (by omega) (by omega)
    omega
  · have ho1 := infPfWord_odd_add_two_eq g hj_odd rfl
    have ho2 := infPfWord_odd_add_two_eq g (n := j + 2) (m := j + 4) (by omega) (by omega)
    omega

/-- Every nonempty palindrome occurring in an infinite paperfolding run-length sequence belongs to
`{[1], [2], [3], [2, 2], [2, 1, 2], [2, 3, 2], [1, 2, 3, 2, 1], [3, 2, 1, 2, 3]}`. -/
theorem IsUnfoldingSeq.infPfRunLen_palindrome_mem {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {u : List ℕ} (hu_ne : u ≠ []) (hu_pal : u = u.reverse)
    (hu_mem : u ∈ InfiniteWord.oneSidedWordFactors (fun i ↦ infPfRunLen f (i + 1))) :
    u ∈ ({[1], [2], [3], [2, 2], [2, 1, 2], [2, 3, 2],
      [1, 2, 3, 2, 1], [3, 2, 1, 2, 3]} : Set (List ℕ)) := by
  rw [InfiniteWord.mem_oneSidedWordFactors_iff] at hu_mem
  rcases hu_mem with ⟨k, hk⟩
  set L := u.length
  have hL_pos : 1 ≤ L := List.length_pos_of_ne_nil hu_ne
  have hu_get : ∀ t (ht : t < L), u[t]'ht = infPfRunLen f (k + t + 1) := fun t ht ↦ by
    have h1 := congrArg (·[t]?) hk
    rw [List.getElem?_eq_getElem (by simp [L, ht]), List.getElem?_eq_getElem ht,
      InfiniteWord.getElem_infSlice] at h1
    exact (Option.some.inj h1).symm
  have hR_pal : ∀ t < L, infPfRunLen f (k + t + 1) = infPfRunLen f (k + (L - 1 - t) + 1) := by
    intro t ht
    rw [← hu_get t ht, ← hu_get (L - 1 - t) (by omega)]
    have hrev := congrArg (·[t]?) hu_pal
    rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem (by simpa [L] using ht),
      List.getElem_reverse] at hrev
    exact Option.some.inj hrev
  set g := Papers.arxiv_2412_17930.assocSeq f
  have hg : IsUnfoldingSeq g := hf.assocSeq
  have hsum : ∀ t ≤ L, augPf g (k + t) + augPf g (k + (L - t)) = augPf g k + augPf g (k + L) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := hf.two_mul_infPfRunLen_succ (k + t)
      have h2 := hf.two_mul_infPfRunLen_succ (k + (L - 1 - t))
      have hR := hR_pal t (by omega)
      have hih := ih (by omega)
      change 2 * (infPfRunLen f (k + t + 1) : ℤ) =
        4 + augPf g (k + t + 1) - augPf g (k + t) at h1
      change 2 * (infPfRunLen f (k + (L - 1 - t) + 1) : ℤ) =
        4 + augPf g (k + (L - 1 - t) + 1) - augPf g (k + (L - 1 - t)) at h2
      rw [show k + t + 1 = k + (t + 1) by omega] at h1 hR
      rw [show k + (L - 1 - t) + 1 = k + (L - t) by omega] at h2 hR
      rw [show k + (L - 1 - t) = k + (L - (t + 1)) by omega] at h2
      omega
  obtain ⟨j, hj, hslice⟩ := exists_infPfWord_slice_eq_augPf_slice hg k (L + 1)
  have hu_step : ∀ t m (ht : t < L), m = t + 1 →
      2 * (u[t]'ht : ℤ) = 4 + infPfWord g (j + m) - infPfWord g (j + t) := fun t m ht hm ↦ by
    rw [hu_get t ht]
    have hR := hf.two_mul_infPfRunLen_succ (k + t)
    change 2 * (infPfRunLen f (k + t + 1) : ℤ) = 4 + augPf g (k + t + 1) - augPf g (k + t) at hR
    rw [hslice m (by omega), hslice t (by omega), show k + m = k + t + 1 by omega]
    exact hR
  have ha0 := hg.augPf_mem k
  have haL := hg.augPf_mem (k + L)
  by_cases heq : augPf g k = augPf g (k + L)
  · have hconst : ∀ t ≤ L, infPfWord g (j + t) = augPf g k := fun t ht ↦ by
      rw [hslice t (by omega)]
      have hs := hsum t ht
      have hm1 := hg.augPf_mem (k + t); have hm2 := hg.augPf_mem (k + (L - t))
      omega
    have hL_le : L ≤ 2 := by
      by_contra h3
      exact not_infPfWord_const_four hg hj
        ((hconst 0 (by omega)).trans (hconst 1 (by omega)).symm)
        ((hconst 1 (by omega)).trans (hconst 2 (by omega)).symm)
        ((hconst 2 (by omega)).trans (hconst 3 (by omega)).symm)
    rcases (by omega : L = 1 ∨ L = 2) with hL1 | hL2
    · have h0 := hu_step 0 1 (by omega) rfl
      have hc0 := hconst 0 (by omega); have hc1 := hconst 1 (by omega)
      have hu_eq : u = [2] := list_eq_of_length_one hL1 (by omega)
      simp [hu_eq]
    · have h0 := hu_step 0 1 (by omega) rfl; have h1 := hu_step 1 2 (by omega) rfl
      have hc0 := hconst 0 (by omega); have hc1 := hconst 1 (by omega)
      have hc2 := hconst 2 (by omega)
      have hu_eq : u = [2, 2] := list_eq_of_length_two hL2 (by omega) (by omega)
      simp [hu_eq]
  · have hanti : ∀ r ≤ L, infPfWord g (j + (L - r)) = -infPfWord g (j + r) := fun r hr ↦ by
      rw [hslice (L - r) (by omega), hslice r (by omega)]
      have hs := hsum r hr
      omega
    have hL_odd : L % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one L with hL_even | hL_odd
      · exfalso
        have hmid := hanti (L / 2) (by omega)
        rw [show L - L / 2 = L / 2 by omega] at hmid
        have hmem := hg.infPfWord_mem (n := j + L / 2) (by omega)
        omega
      · exact hL_odd
    have hL_lt7 : L < 7 := by
      by_contra h7
      exact not_infPfWord_antipal_ge_seven hg hj (by omega) hL_odd hanti
    have hw0 := hg.infPfWord_mem hj
    rcases (by omega : L = 1 ∨ L = 3 ∨ L = 5) with hL1 | hL3 | hL5
    · have h01 : infPfWord g (j + 1) = -infPfWord g j := by simpa [hL1] using hanti 0 (by omega)
      have hR0 := hu_step 0 1 (by omega) rfl; simp only [Nat.add_zero] at hR0
      rcases hw0 with hpos | hneg
      · simp [list_eq_of_length_one hL1 (a := 1) (by omega)]
      · simp [list_eq_of_length_one hL1 (a := 3) (by omega)]
    · obtain ⟨h1, h2, h3⟩ := infPfWord_antipal_len_three (hL3 ▸ hanti)
      have hR0 := hu_step 0 1 (by omega) rfl; simp only [Nat.add_zero] at hR0
      have hR1 := hu_step 1 2 (by omega) rfl; have hR2 := hu_step 2 3 (by omega) rfl
      rcases hw0 with hpos | hneg
      · simp [list_eq_of_length_three hL3 (a := 2) (b := 1) (c := 2) (by omega) (by omega)
          (by omega)]
      · simp [list_eq_of_length_three hL3 (a := 2) (b := 3) (c := 2) (by omega) (by omega)
          (by omega)]
    · obtain ⟨h1, h2, h3, h4, h5⟩ := infPfWord_antipal_len_five (hL5 ▸ hanti)
      have hR0 := hu_step 0 1 (by omega) rfl; simp only [Nat.add_zero] at hR0
      have hR1 := hu_step 1 2 (by omega) rfl; have hR2 := hu_step 2 3 (by omega) rfl
      have hR3 := hu_step 3 4 (by omega) rfl; have hR4 := hu_step 4 5 (by omega) rfl
      rcases hw0 with hpos | hneg
      · simp [list_eq_of_length_five hL5 (a := 1) (b := 2) (c := 3) (d := 2) (e := 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)]
      · simp [list_eq_of_length_five hL5 (a := 3) (b := 2) (c := 1) (d := 2) (e := 3)
          (by omega) (by omega) (by omega) (by omega) (by omega)]

/-- Every nonempty palindrome occurring in a finite paperfolding run-length sequence `pfRuns f`
belongs to `{[1], [2], [3], [2, 2], [2, 1, 2], [2, 3, 2], [1, 2, 3, 2, 1], [3, 2, 1, 2, 3]}`. -/
theorem IsUnfoldingList.pfRuns_palindrome_mem {f : List ℤ} (hf : IsUnfoldingList f)
    {u : List ℕ} (hu_ne : u ≠ []) (hu_pal : u = u.reverse) (hu_mem : u <:+: pfRuns f) :
    u ∈ ({[1], [2], [3], [2, 2], [2, 1, 2], [2, 3, 2],
      [1, 2, 3, 2, 1], [3, 2, 1, 2, 3]} : Set (List ℕ)) := by
  by_cases hf2 : 2 ≤ f.length
  · exact hf.isUnfoldingSeq_extendUnfolding.infPfRunLen_palindrome_mem hu_ne hu_pal
      (hf.mem_oneSidedWordFactors_extendUnfolding_of_isInfix hf2 hu_mem)
  · rcases f with _ | ⟨a, _ | _⟩
    · simp only [pfRuns_nil] at hu_mem
      exact (hu_ne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu_mem.length_le))).elim
    · simp only [pfRuns_singleton] at hu_mem
      have hlen : u.length = 1 := by
        have h1 : 1 ≤ u.length := List.length_pos_of_ne_nil hu_ne
        have h2 : u.length ≤ 1 := hu_mem.length_le; omega
      rcases u with _ | ⟨x, _ | _⟩
      · exact (hu_ne rfl).elim
      · have hx : x = 1 := by simpa using hu_mem.subset (by simp : x ∈ [x])
        subst hx; simp
      · simp at hlen
    · simp at hf2

/-- Every one of the eight nonempty palindromes occurs in `pfRuns f` for some finite unfolding list
`f` of length at least `2`. -/
theorem exists_pfRuns_palindrome_all_eight :
    ∀ u ∈ ({[1], [2], [3], [2, 2], [2, 1, 2], [2, 3, 2],
      [1, 2, 3, 2, 1], [3, 2, 1, 2, 3]} : Set (List ℕ)),
      ∃ f : List ℤ, IsUnfoldingList f ∧ 2 ≤ f.length ∧ u <:+: pfRuns f := by
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[1, 1, 1, 1, 1], by decide⟩
  · exact ⟨[1, 1, 1, 1, 1], by decide⟩
  · exact ⟨[1, 1, 1, 1, 1], by decide⟩
  · exact ⟨[1, 1, 1, 1, 1], by decide⟩
  · exact ⟨[1, 1, 1, 1, 1], by decide⟩
  · exact ⟨[1, 1, 1, 1, 1], by decide⟩
  · exact ⟨[1, -1, 1, 1], by decide⟩
  · exact ⟨[1, 1, 1, 1, 1], by decide⟩

/-- Every one of the eight nonempty palindromes occurs as a factor of `infPfRunLen f` for some
infinite unfolding sequence `f`. -/
theorem exists_infPfRunLen_palindrome_all_eight :
    ∀ u ∈ ({[1], [2], [3], [2, 2], [2, 1, 2], [2, 3, 2],
      [1, 2, 3, 2, 1], [3, 2, 1, 2, 3]} : Set (List ℕ)),
      ∃ f : ℕ → ℤ, IsUnfoldingSeq f ∧
        u ∈ InfiniteWord.oneSidedWordFactors (fun i ↦ infPfRunLen f (i + 1)) := by
  intro u hu
  obtain ⟨f, hf, hf2, hinf⟩ := exists_pfRuns_palindrome_all_eight u hu
  exact ⟨extendUnfolding f, hf.isUnfoldingSeq_extendUnfolding,
    hf.mem_oneSidedWordFactors_extendUnfolding_of_isInfix hf2 hinf⟩

/-- Every nonempty `List.Palindrome` occurring in an infinite paperfolding run-length sequence
belongs to `{[1], [2], [3], [2, 2], [2, 1, 2], [2, 3, 2], [1, 2, 3, 2, 1], [3, 2, 1, 2, 3]}`. -/
theorem IsUnfoldingSeq.infPfRunLen_palindrome_mem' {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {u : List ℕ} (hu_ne : u ≠ []) (hu_pal : u.Palindrome)
    (hu_mem : u ∈ InfiniteWord.oneSidedWordFactors (fun i ↦ infPfRunLen f (i + 1))) :
    u ∈ ({[1], [2], [3], [2, 2], [2, 1, 2], [2, 3, 2],
      [1, 2, 3, 2, 1], [3, 2, 1, 2, 3]} : Set (List ℕ)) :=
  hf.infPfRunLen_palindrome_mem hu_ne hu_pal.reverse_eq.symm hu_mem

/-- Every nonempty `List.Palindrome` occurring in a finite paperfolding run-length sequence
`pfRuns f` belongs to
`{[1], [2], [3], [2, 2], [2, 1, 2], [2, 3, 2], [1, 2, 3, 2, 1], [3, 2, 1, 2, 3]}`. -/
theorem IsUnfoldingList.pfRuns_palindrome_mem' {f : List ℤ} (hf : IsUnfoldingList f)
    {u : List ℕ} (hu_ne : u ≠ []) (hu_pal : u.Palindrome) (hu_mem : u <:+: pfRuns f) :
    u ∈ ({[1], [2], [3], [2, 2], [2, 1, 2], [2, 3, 2],
      [1, 2, 3, 2, 1], [3, 2, 1, 2, 3]} : Set (List ℕ)) :=
  hf.pfRuns_palindrome_mem hu_ne hu_pal.reverse_eq.symm hu_mem

/-- All eight listed run-length words satisfy `List.Palindrome`. -/
theorem forall_palindrome_eight :
    ∀ u ∈ ({[1], [2], [3], [2, 2], [2, 1, 2], [2, 3, 2],
      [1, 2, 3, 2, 1], [3, 2, 1, 2, 3]} : Set (List ℕ)), u.Palindrome := by
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Palindromes

end Papers.arxiv_2412_17930
